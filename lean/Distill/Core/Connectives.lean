import Lean

/-!
# Distill.Core.Connectives

Splits nested `Or`/`And` propositions into a requested number of parts. The English elaborator
and the Lean→English informalizer both use this one rule, so a case count read back from English
always produces the cases it was generated from.
-/

namespace Distill.Core

open Lean Meta

/-- A proposition viewed as nested applications of one binary connective. -/
inductive ConnTree where
  | leaf (ty : Expr)
  | node (ty : Expr) (left right : ConnTree)
  deriving Inhabited

namespace ConnTree

def ty : ConnTree → Expr
  | leaf ty | node ty _ _ => ty

def leaves : ConnTree → Array Expr
  | leaf ty => #[ty]
  | node _ l r => l.leaves ++ r.leaves

/-- The two sides of `ty` when it is (or unfolds to) an application of `op`. -/
private def sides? (op : Name) (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty := (← instantiateMVars ty).consumeMData
  let ty ← if ty.isAppOfArity op 2 then pure ty else whnf ty
  match ty with
  | .app (.app (.const c _) a) b => return if c == op then some (a, b) else none
  | _ => return none

/-- Split the rightmost part that `op` still applies to. -/
private def splitLast? (op : Name) : ConnTree → MetaM (Option ConnTree)
  | leaf ty => return (← sides? op ty).map fun (a, b) => node ty (leaf a) (leaf b)
  | node ty l r => do
    if let some r' ← splitLast? op r then return some (node ty l r')
    return (← splitLast? op l).map (node ty · r)

/-- Split `ty` into exactly `n` parts, or return `none` if it has fewer than `n`. -/
def ofProp? (op : Name) (ty : Expr) (n : Nat) : MetaM (Option ConnTree) := do
  let mut tree := leaf ty
  for _ in [1:n] do
    let some next ← splitLast? op tree | return none
    tree := next
  return some tree

/-- Split `ty` into the parts that are written with `op`, however many there are. -/
partial def ofVisible (op : Name) (ty : Expr) : ConnTree :=
  match ty.consumeMData with
  | .app (.app (.const c _) a) b => if c == op then node ty (ofVisible op a) (ofVisible op b) else leaf ty
  | _ => leaf ty

/-- Look inside `∃ x₁ ... xₖ, P₁ ∧ ... ∧ Pₙ`, or a proposition that unfolds to one: call `k` with
the parts, after naming the objects in it. Returns `none` if it has another form. -/
partial def withExistsParts? {m α} [Monad m] [MonadControlT MetaM m] [MonadLiftT MetaM m]
    (ty : Expr) (objects : Array Name) (count : Nat)
    (k : Array Expr → ConnTree → m (Option α)) : m (Option α) :=
  go ty 0 #[]
where
  go (ty : Expr) (i : Nat) (vars : Array Expr) : m (Option α) := do
    let some name := objects[i]? | do
      let some tree ← ofProp? ``And ty count | return none
      k vars tree
    let ty ← (instantiateMVars ty : MetaM Expr)
    let ty ← if ty.isAppOfArity ``Exists 2 then pure ty else (whnf ty : MetaM Expr)
    if !ty.isAppOfArity ``Exists 2 then return none
    withLocalDeclD name ty.appFn!.appArg! fun x =>
      go (mkApp ty.appArg! x).headBeta (i + 1) (vars.push x)

/-- Render as an `rcases` pattern body, taking leaf names from `names` in order. -/
def pattern (sep opening closing : String) (tree : ConnTree) (names : Array Name) : String :=
  (go tree 0).1
where
  go : ConnTree → Nat → String × Nat
    | leaf _, i => (toString (names[i]?.getD `h), i + 1)
    | node _ l r, i =>
      let (ls, i) := go l i
      let ls := if l matches node .. then s!"{opening}{ls}{closing}" else ls
      let (rs, i) := go r i
      (s!"{ls}{sep}{rs}", i)

end ConnTree

/-- What `p` says is false: `Q` when `p` is `¬Q`, `a ≠ b`, `x ∉ A`, or unfolds to `Q → False`. -/
def negated? (p : Expr) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  match_expr p with
  | Not q => return some q
  | Ne α a b => return some (mkApp3 (mkConst ``Eq p.getAppFn.constLevels!) α a b)
  | _ =>
    let .forallE _ q body _ ← whnf p | return none
    return if !body.hasLooseBVars && (← whnf body).isConstOf ``False then some q else none

/-- The opposite of `p`, without a double negation. -/
def opposite (p : Expr) : MetaM Expr := return (← negated? p).getD (mkNot p)

/-- The numbers of cases that have a word. Others are written with digits. -/
private def caseCountWords : Array String :=
  #["one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"]

def caseCountWord (n : Nat) : String :=
  if n == 0 then "0" else caseCountWords[n - 1]?.getD (toString n)

def caseCountOfWord? (word : String) : Option Nat :=
  (caseCountWords.findIdx? (· == word)).map (· + 1) <|> word.toNat?

/-- What has to be shown for a claim that is a structure, such as "R is an equivalence relation": its constructor with the parameters, and the
fields. Nothing if a field is an object, or speaks of another field. -/
def partsOfClaim? (claim : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let claim ← whnf claim
  let .const name levels := claim.getAppFn | return none
  let env ← getEnv
  if [``And, ``Iff, ``Exists, ``True, ``Eq].contains name || !isStructure env name then return none
  let make := mkAppN (.const (getStructureCtor env name).name levels) claim.getAppArgs
  let mut type ← inferType make
  let mut fields := #[]
  while type.isForall do
    if type.bindingBody!.hasLooseBVars || !(← isProp type.bindingDomain!) then return none
    fields := fields.push type.bindingDomain!
    type := type.bindingBody!
  return if fields.isEmpty then none else some (make, fields)

/-- `name`, a proof of `∀ x y, R x y → R y x`, as the proof of a field `∀ {x y}, R x y → R y x`: `name _ _`. For Lean these are the same
proposition, but it does not read the one where the other belongs. -/
def writtenForField (field : Expr) (name : String) : MetaM String :=
  forallTelescope field fun xs _ => do
    let hidden ← xs.filterM fun x => return !(← x.fvarId!.getBinderInfo).isExplicit
    return if hidden.isEmpty then name else name ++ String.join (List.replicate hidden.size " _")

/-- Whether one of the two is the negation of the other. -/
def isContrary (a b : Expr) : MetaM Bool := return (← isDefEq a (mkNot b)) || (← isDefEq (mkNot a) b)

/-- Whether `e` says that "not q" implies "not p". -/
def isContrapositive (e p q : Expr) : MetaM Bool := do
  let .forallE _ x y _ ← whnfR e | return false
  return !y.hasLooseBVars && (← isContrary x q) && (← isContrary y p)

/-- Whether `prop` says that something exists, and all that it says of that is known of objects that have names. -/
def isKnownExample (prop : Expr) (known : Array Expr) : MetaM Bool := withNewMCtxDepth <| withReducible do
  let mut body := prop.consumeMData
  let mut witnesses := #[]
  while body.isAppOfArity ``Exists 2 do
    let .lam _ T b _ := body.appArg! | break
    let witness ← mkFreshExprMVar T
    body := (b.instantiate1 witness).consumeMData
    witnesses := witnesses.push witness
  if witnesses.isEmpty then return false
  let rec parts (e : Expr) (depth : Nat) : List Expr := match depth, e.consumeMData.and? with
    | depth + 1, some (p, q) => parts p depth ++ parts q depth
    | _, _ => [e]
  let known := known.toList.flatMap (parts · 8) |>.toArray
  for part in parts body 8 do
    unless ← known.anyM (isDefEq part ·) do return false
  -- "There is an x, and P": that P is known says nothing about an x.
  witnesses.allM fun witness => return !(← instantiateMVars witness).hasExprMVar

end Distill.Core

/-- To show that `p` implies `q`, it is enough to show the contrapositive. -/
theorem Distill.of_contrapositive {p q : Prop} (h : ¬q → ¬p) : p → q := fun hp => Classical.byContradiction fun hq => h hq hp
