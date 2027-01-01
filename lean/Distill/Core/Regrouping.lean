import Lean

/-!
# Parentheses that say something

Lean writes `(a + b) + c` as `a + b + c`, since that is how it reads it. In `(a + b) + c = a + (b + c)` the parentheses are what the
formula is about, and no textbook leaves out half of them. So where an equation has the same things in the same order on both sides, put
together in another way, both sides show how.
-/

namespace Distill.Core

open Lean

/-- `(· + ·)`, `a` and `b` for `a + b` -/
private def operation? (e : Expr) : Option (Expr × Expr × Expr) :=
  match e.consumeMData with
  | .app (.app f a) b => if f.getAppFn.isConst && (!f.getAppArgs.isEmpty || f.isConstOf ``And || f.isConstOf ``Or) then some (f, a, b) else none
  | _ => none

/-- What `f` puts together in `e`, from left to right. -/
private partial def operands (f e : Expr) : Array Expr := match operation? e with
  | some (g, a, b) => if g == f then operands f a ++ operands f b else #[e]
  | none => #[e]

/-- The parts of `e` that `f` makes, without `e`. -/
private partial def partsOf (f e : Expr) : Array Expr := match operation? e with
  | some (g, a, b) => if g == f then #[a, b].flatMap fun x =>
      if (operation? x).any (·.1 == f) then #[x.consumeMData] ++ partsOf f x else #[] else #[]
  | none => #[]

/-- For an equation that is about how things are put together: the parts that need parentheses. -/
def regrouped (e : Expr) : Array Expr :=
  let sides? : Option (Expr × Expr) := match e.getAppFnArgs with
    | (``Eq, #[_, l, r]) => some (l, r)
    | (``Iff, #[l, r]) => some (l, r)
    | _ => none
  match sides?.bind fun (l, r) => (operation? l).map fun (f, _) => (f, l, r) with
  | some (f, l, r) => if (operation? r).any (·.1 == f) && l != r && operands f l == operands f r then partsOf f l ++ partsOf f r else #[]
  | none => #[]

/-- Whether there is such an equation in `e`. -/
def hasRegrouping (e : Expr) : Bool := (e.find? fun e => !(regrouped e).isEmpty).isSome

private def binary? (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx.getNumArgs == 3 && stx[1].isAtom && !stx[0].isAtom && !stx[2].isAtom then some (stx[0], stx[2]) else none

private def withoutParens (stx : Syntax) : Syntax := if stx.isOfKind ``Parser.Term.paren then stx[1] else stx

private partial def withParens (kind : SyntaxNodeKind) (stx : Syntax) : CoreM Syntax := do
  let part (s : Syntax) : CoreM Syntax := do
    let inner := withoutParens s
    if inner.isOfKind kind then `(($(⟨← withParens kind inner⟩))) else return s
  return (stx.setArg 0 (← part stx[0])).setArg 2 (← part stx[2])

private partial def leaves (kind : SyntaxNodeKind) (stx : Syntax) : Array Syntax :=
  let stx := withoutParens stx
  if stx.isOfKind kind && (binary? stx).isSome then leaves kind stx[0] ++ leaves kind stx[2] else #[stx]

/-- The same for what Lean is about to print. -/
partial def showGrouping (stx : Syntax) : CoreM Syntax := do
  match stx with
  | .node info kind args =>
    let stx := Syntax.node info kind (← args.mapM showGrouping)
    if kind != `«term_=_» && kind != `«term_↔_» then return stx
    let (l, r) := (stx[0], stx[2])
    let same (a b : Syntax) := toString a == toString b
    if (binary? l).isNone || !r.isOfKind l.getKind || same l r then return stx
    let (xs, ys) := (leaves l.getKind l, leaves l.getKind r)
    unless xs.size == ys.size && (xs.zip ys).all fun (a, b) => same a b do return stx
    return (stx.setArg 0 (← withParens l.getKind l)).setArg 2 (← withParens l.getKind r)
  | s => return s

end Distill.Core
