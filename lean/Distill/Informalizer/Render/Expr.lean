import Distill.Definitions.Sets
import Distill.Informalizer.Render.Basic
import Distill.Informalizer.Concept

/-!
# Rendering expressions

`math`, `noun` and `prose` write an expression as a formula, as the name of a type's elements, or
as a clause. Each asks the translators of its kind registered for the expression's head constant,
then the built-in ones below, which cover the constructs of the demo levels: sets, `∈`, `⊆`, `∩`, `∪`,
`{x | p x}`, `=`, `∧`, `∨`, `→` and `∀`.

A formula is all or nothing: if one part of an expression has no LaTeX, the whole expression is
shown as Lean code rather than as a mixture.
-/

namespace Distill.Informalizer.Render

open Lean Meta
open Distill.Informalizer.IR (membership?)

/-- `a op b`, with parentheses around an argument that binds less tightly than `lhs` or `rhs`. -/
def infixMath (r : Renderer) (op : String) (prec lhs rhs : Nat) (a b : Expr) :
    RenderM (Option Math) := do
  let some a ← r.math a | return none
  let some b ← r.math b | return none
  return some { tex := s!"{a.at lhs} {op} {b.at rhs}", prec }

/-- A translator for the binary operator `c`, whose operands are its last two arguments. -/
private def binary (c : Name) (arity : Nat) (op : String) (prec lhs rhs : Nat) :
    Name × Translator :=
  (c, .math fun r e => do
    unless e.isAppOfArity c arity do return none
    infixMath r op prec lhs rhs (e.getArg! (arity - 2)) (e.getArg! (arity - 1)))

/-- `∩` or `∪`. A chain of one operator needs no parentheses, but there is no convention for
which of the two binds tighter, so an operand made with the other one gets them. -/
private def setOperator (c : Name) (op : String) (prec : Nat) : Name × Translator :=
  (c, .math fun r e => do
    unless e.isAppOfArity c 4 do return none
    let a := e.getArg! 2
    infixMath r op prec (if a.consumeMData.isAppOf c then prec else 71) 71 a (e.getArg! 3))

/-- `x ∈ S`. The set is the argument before the element. -/
private def mathMem : MathTranslator := fun r e => do
  unless e.isAppOfArity ``Membership.mem 5 do return none
  infixMath r "\\in" 50 51 51 (e.getArg! 4) (e.getArg! 3)

/-- `¬ P`: `x \notin A` for a membership, `\neg P` otherwise. -/
private def mathNot : MathTranslator := fun r e => do
  unless e.isAppOfArity ``Not 1 do return none
  if let some (set, x) := membership? e.appArg! then
    return ← infixMath r "\\notin" 50 51 51 x set
  let some p ← r.math e.appArg! | return none
  return some { tex := s!"\\neg {p.at 40}", prec := 40 }

/-- `{x | p x}`. -/
private def mathSetOf : MathTranslator := fun r e => do
  unless e.isAppOfArity ``Distill.Set.mk 2 do return none
  let .lam n t b bi := e.appArg!.consumeMData | return none
  withLocalDecl n bi t fun x => do
    let some body ← r.math (b.instantiate1 x) | return none
    return some { tex := s!"\\\{{nameTex n} \\mid {body.tex}\\}" }

/-- "a set of sets", or just "a set" when the elements are those of a type the text does not
introduce. -/
private def nounSet : NounTranslator := fun r t => do
  unless t.isAppOfArity ``Distill.Set 1 do return none
  let set : Noun := { singular := "set", plural := "sets" }
  if let .fvar f := t.appArg!.consumeMData then
    if (← read).omitted.contains f then return some set
  let elem ← r.noun t.appArg!
  return some { set with qualifier := s!" of {elem.plural}" ++ elem.qualifier }

/-- `a ∧ (b ∧ c)` as `#[a, b, c]`, and the same for any other connective `c`. -/
private partial def operands (c : Name) (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity c 2 then #[e.appFn!.appArg!] ++ operands c e.appArg! else #[e]

/-- "P, Q and R" for `∧` and "P, Q or R" for `∨`. Only for operands that are plain formulas:
mixing the two in words would not say which binds tighter. -/
private def connective (c : Name) (word : String) : Name × Translator :=
  (c, .prose fun r e => do
    let parts := operands c e
    if parts.size < 2 || parts.any (fun p => p.isAppOf ``And || p.isAppOf ``Or || p.isForall) then
      return none
    let parts ← parts.mapM r.prose
    unless parts.all (·.simple) do return none
    let text := match parts.toList.map (·.text) with
      | [a, b] => a ++ s!" {word} " ++ b
      | texts => Text.intercalate ", " texts.dropLast ++ s!" {word} " ++ texts.getLast!
    return some { text, disjunction := c == ``Or })

/-- The built-in translators, by head constant. Precedences are those of Lean's notations. -/
def translators : List (Name × Translator) := [
  (``Membership.mem, .math mathMem),
  (``Not, .math mathNot),
  (``Distill.Set.mk, .math mathSetOf),
  binary ``HasSubset.Subset 4 "\\subseteq" 50 51 51,
  setOperator ``Inter.inter "\\cap" 70,
  setOperator ``Union.union "\\cup" 65,
  binary ``Eq 3 "=" 50 51 51,
  binary ``And 2 "\\land" 35 36 35,
  binary ``Or 2 "\\lor" 30 31 30,
  (``Distill.Set, .noun nounSet),
  connective ``And "and",
  connective ``Or "or",
  (``Distill.Set, .concept {
    name := "set"
    definition := "a set is a collection of elements, given by the condition for an element to belong to it" }),
  (``Distill.Set.mem, .concept {
    name := "set membership", background := true
    definition := "an element belongs to a set if it satisfies the condition that defines the set" }),
  -- Definitions are worded without letters: they are given in the middle of a proof, whose own
  -- sets may be called `A` and `B`.
  (``Distill.Set.Subset, .concept {
    name := "subset"
    definition := "one set is a subset of another if every element of the first is an element of the second" }),
  (``Distill.Set.Intersection, .concept {
    name := "intersection"
    definition := "the intersection of two sets consists of the elements that belong to both of them" }),
  (``Distill.Set.Union, .concept {
    name := "union"
    definition := "the union of two sets consists of the elements that belong to at least one of them" }),
  (``Distill.Set.ext, .citation
    "extensionality for sets (two sets are equal if each is a subset of the other)"),
  -- From `P` and `Q`, `P ∧ Q`, and back: said without naming a rule.
  (``And.intro, .silent),
  (``And.left, .silent),
  (``And.right, .silent),
  -- Rules of logic every reader knows by name.
  (``rfl, .citation "reflexivity of equality"),
  (``Eq.refl, .citation "reflexivity of equality"),
  (``Eq.symm, .citation "symmetry of equality"),
  (``Eq.trans, .citation "transitivity of equality"),
  (``funext, .citation "function extensionality (two functions are equal if they agree at every argument)"),
  (``True.intro, .citation ("the fact that " ++ Text.code "True" ++ " always holds"))
]

private def translatorsFor : Std.HashMap Name (List Translator) :=
  translators.foldl (init := {}) fun m (c, t) => m.insert c (m.getD c [] ++ [t])

/-- Whether some translator, built in or registered, writes the constant `c` in English. -/
def hasTranslator (c : Name) : CoreM Bool := do
  let env ← getEnv
  return !(translatorAttribute.getValues env c).isEmpty ||
    (findConceptSpec? env c).isSome || translatorsFor.contains c

/-- `p₁ → … → pₙ → q` as `(#[p₁, …, pₙ], q)`, for as long as the `pᵢ` are propositions. -/
private partial def premises (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr × Expr) := do
  match e.consumeMData with
  | .forallE _ a b _ =>
    if !b.hasLooseBVars && (← isProp a) then premises b (acc.push a) else return (acc, e)
  | _ => return (acc, e)

/-- Wraps `t` in math parentheses if its outer precedence `prec` is lower than `needed`. -/
def wrapMathPrec (t : Text) (prec needed : Nat) : Text :=
  if prec < needed then Text.math "(" ++ t ++ Text.math ")" else t

/-- Translates an expression using a registered `distill_concept` (`ConceptSpec`), if any. -/
private def conceptTranslate? (r : Renderer) (kind : Name) (spec : ConceptSpec) (e : Expr) :
    RenderM (Option Dynamic) := do
  if kind == TypeName.typeName Concept then
    return spec.toConcept?.map Dynamic.mk
  if kind == TypeName.typeName Noun then
    return spec.toNoun?.map Dynamic.mk
  if kind == TypeName.typeName Citation then
    return spec.toCitation?.map Dynamic.mk
  if kind == TypeName.typeName Math then
    if let some tex := spec.notationTex? then
      let args := e.getAppArgs
      if spec.notationArity == 2 && args.size ≥ 2 then
        let a := args[args.size - 2]!
        let b := args[args.size - 1]!
        return (← infixMath r tex spec.notationPrec (spec.notationPrec + 1) (spec.notationPrec + 1) a b).map Dynamic.mk
      else if spec.notationArity == 0 && args.isEmpty then
        return some (Dynamic.mk ({ tex, prec := 1024 } : Math))
  return none

mutual

/-- `e` as a phrase of the kind named `kind`, from the first translator of that kind for its head
constant that handles it: the registered ones, most recent first, then the built-in ones. -/

partial def translate? (kind : Name) (e : Expr) : RenderM (Option Dynamic) := do
  let .const c _ := e.consumeMData.getAppFn | return none
  let env ← getEnv
  for t in translatorAttribute.getValues env c do
    if t.kind == kind then
      try
        if let some phrase ← t.run (mkRenderer ()) e then return some phrase
      catch _ => pure ()
  if let some spec := findConceptSpec? env c then
    if let some phrase ← conceptTranslate? (mkRenderer ()) kind spec e then
      return some phrase
  for t in translatorsFor.getD c [] do
    if t.kind == kind then
      try
        if let some phrase ← t.run (mkRenderer ()) e then return some phrase
      catch _ => pure ()
  return none

/-- `e` as a LaTeX formula, if every part of it has one. -/
partial def math (e : Expr) : RenderM (Option Math) := do
  let e := e.consumeMData
  match e with
  | .fvar f =>
    let some decl := (← getLCtx).find? f | return none
    mention e
    return some { tex := nameTex decl.userName }
  | .forallE n a b bi =>
    if !b.hasLooseBVars && (← isProp a) then
      return ← infixMath (mkRenderer ()) "\\to" 25 26 25 a b
    -- Only propositions: `α → β` is a type of functions.
    if (← isProp a) || !(← isProp e) then return none
    -- `\forall x \in S,\ p` for `∀ x, x ∈ S → p`, and `\forall x,\ p` otherwise.
    withLocalDecl n bi a fun x => do
      let body := b.instantiate1 x
      let name := nameTex n
      if let .forallE _ p q _ := body.consumeMData then
        if let some (set, elem) := membership? p then
          if elem == x && !q.hasLooseBVars && !set.containsFVar x.fvarId! then
            let some s ← math set | return none
            let some q ← math q | return none
            return some { tex := s!"\\forall {name} \\in {s.at 51},\\ {q.tex}", prec := 0 }
      let some body ← math body | return none
      return some { tex := s!"\\forall {name},\\ {body.tex}", prec := 0 }
  | _ => (mkRenderer ()).phrase? Math e

/-- What the elements of the type `t` are called. Without a translator they are "elements of
$t$", or "terms of type `t`" if `t` has no formula either. -/
partial def noun (t : Expr) : RenderM Noun := do
  let t := t.consumeMData
  -- The elements of a type the text does not introduce have no name to go by.
  if let .fvar f := t then
    if (← read).plainElements && (← read).omitted.contains f then return { article := "an", singular := "element", plural := "elements" }
  if let .sort u := t then
    if u.isZero then return { singular := "proposition", plural := "propositions" }
    if u.dec.isSome then return { singular := "type", plural := "types" }
  if let some n ← (mkRenderer ()).phrase? Noun t then return n
  match ← math t with
  | some m =>
    return { article := "an", singular := "element", plural := "elements", qualifier := " of " ++ m.text }
  | none =>
    mention t
    return { singular := "term", plural := "terms", qualifier := " of type " ++ (← exprCode t) }

/-- Looks up concept definition + Lean metadata for a hoverable mathematical operator. -/
partial def operatorAtom (conceptDecl : Name) (title : String) : RenderM AtomInfo := do
  let summary? := (← (mkRenderer ()).phrase? Concept (mkConst conceptDecl)).map (·.definition.toMarkup)
  constAtomInfo .definition title conceptDecl summary?

/-- Binary operator in interactive mode, with optional hover atom on the operator symbol. -/
private partial def interactiveInfix (opTex : String) (atom? : Option (Name × String))
    (prec lhs rhs : Nat) (a b : Expr) : RenderM (Option (Text × Nat)) := do
  let some (ta, pa) ← interactiveMath a | return none
  let some (tb, pb) ← interactiveMath b | return none
  let opText ← match atom? with
    | some (decl, title) =>
      let info ← operatorAtom decl title
      pure (Text.atom info (Text.math opTex))
    | none =>
      -- Preserve standard TeX spacing (`\;` for relations, `\:` for binary connectives) when an
      -- operator is rendered as its own KaTeX segment beside interactive operator atoms.
      let spaced :=
        if opTex == "=" || opTex == "\\to" then s!"\\;{opTex}\\;"
        else s!"\\:{opTex}\\:"
      pure (Text.math spaced)
  return some (wrapMathPrec ta pa lhs ++ opText ++ wrapMathPrec tb pb rhs, prec)

/-- Renders `e` as interactive rich math `Text` where mathematical operators (`∈`, `∉`, `⊆`, `∩`, `∪`)
carry IR-originating `Text.atom` metadata for hover definitions. Returns `(text, outerPrec)`. -/
partial def interactiveMath (e : Expr) : RenderM (Option (Text × Nat)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Membership.mem 5 then
    return ← interactiveInfix "\\in" (some (``Distill.Set.mem, "set membership")) 50 51 51
      (e.getArg! 4) (e.getArg! 3)
  if e.isAppOfArity ``Not 1 then
    if let some (set, x) := membership? e.appArg! then
      return ← interactiveInfix "\\notin" (some (``Distill.Set.mem, "set membership")) 50 51 51
        x set
    let some (tp, pp) ← interactiveMath e.appArg! | return none
    return some (Text.math "\\neg " ++ wrapMathPrec tp pp 40, 40)
  if e.isAppOfArity ``HasSubset.Subset 4 then
    return ← interactiveInfix "\\subseteq" (some (``Distill.Set.Subset, "subset")) 50 51 51
      (e.getArg! 2) (e.getArg! 3)
  if e.isAppOfArity ``Inter.inter 4 then
    let a := e.getArg! 2
    let lhs := if a.consumeMData.isAppOf ``Inter.inter then 70 else 71
    return ← interactiveInfix "\\cap" (some (``Distill.Set.Intersection, "intersection")) 70 lhs 71
      a (e.getArg! 3)
  if e.isAppOfArity ``Union.union 4 then
    let a := e.getArg! 2
    let lhs := if a.consumeMData.isAppOf ``Union.union then 65 else 71
    return ← interactiveInfix "\\cup" (some (``Distill.Set.Union, "union")) 65 lhs 71
      a (e.getArg! 3)
  if e.isAppOfArity ``Eq 3 then
    return ← interactiveInfix "=" none 50 51 51 (e.getArg! 1) (e.getArg! 2)
  if e.isAppOfArity ``And 2 then
    return ← interactiveInfix "\\land" none 35 36 35 (e.getArg! 0) (e.getArg! 1)
  if e.isAppOfArity ``Or 2 then
    return ← interactiveInfix "\\lor" none 30 31 30 (e.getArg! 0) (e.getArg! 1)
  match e with
  | .forallE n a b bi =>
    if !b.hasLooseBVars && (← isProp a) then
      return ← interactiveInfix "\\to" none 25 26 25 a b
    if (← isProp a) || !(← isProp e) then return none
    withLocalDecl n bi a fun x => do
      let body := b.instantiate1 x
      let name := nameTex n
      if let .forallE _ p q _ := body.consumeMData then
        if let some (set, elem) := membership? p then
          if elem == x && !q.hasLooseBVars && !set.containsFVar x.fvarId! then
            let some (ts, ps) ← interactiveMath set | return none
            let some (tq, _) ← interactiveMath q | return none
            let opInfo ← operatorAtom ``Distill.Set.mem "set membership"
            return some (Text.math s!"\\forall {name}" ++ Text.atom opInfo (Text.math "\\in") ++
              wrapMathPrec ts ps 51 ++ Text.math ",\\ " ++ tq, 0)
      let some (tb, _) ← interactiveMath body | return none
      return some (Text.math s!"\\forall {name},\\ " ++ tb, 0)
  | _ =>
    if let .const c _ := e.getAppFn then
      if let some spec := findConceptSpec? (← getEnv) c then
        if let some tex := spec.notationTex? then
          let args := e.getAppArgs
          if spec.notationArity == 2 && args.size ≥ 2 then
            return ← interactiveInfix tex (some (c, spec.name))
              spec.notationPrec (spec.notationPrec + 1) (spec.notationPrec + 1)
              args[args.size - 2]! args[args.size - 1]!
    return (← math e).map fun m => (m.text, m.prec)

/-- Renders `e` as interactive math `Text` when `(← read).interactive` is true, else plain `Math.text`. -/
partial def mathText? (e : Expr) : RenderM (Option Text) := do
  if (← read).interactive then
    return (← interactiveMath e).map (·.1)
  else
    return (← math e).map (·.text)

/-- The proposition `e` as a clause: in words if a translator has them, else as a formula, else
as Lean code. -/
partial def prose (e : Expr) : RenderM Prose := do
  let e := e.consumeMData
  if let some p ← (mkRenderer ()).phrase? Prose e then return p
  if e.isForall then
    if let some p ← proseForall e then return p
  match ← mathText? e with
  | some t => return { text := t }
  | none =>
    mention e
    return { text := ← exprCode e }

/-- "if P and Q, then R" for an implication, and "for every set $S$, …" for `∀`. -/
private partial def proseForall (e : Expr) : RenderM (Option Prose) := do
  let (ps, conclusion) ← premises e
  if !ps.isEmpty then
    let ps ← ps.mapM prose
    unless Prose.joinable ps.toList do return none
    return some {
      text := "if " ++ Text.joinAnd (ps.toList.map (·.text)) ++ ", then " ++ (← prose conclusion).text
      simple := false }
  let .forallE _ a _ _ := e | return none
  -- `∀ h : p, q h` has no reading as a sentence.
  if ← isProp a then return none
  some <$> quantified a #[] e

/-- The clause for `∀ xs, body`, where `xs` are of type `a`; first takes the variables that
`body` goes on to bind with the same type, so that they are introduced together. -/
private partial def quantified (a : Expr) (xs : Array Expr) (body : Expr) : RenderM Prose := do
  if let .forallE n a' b bi := body.consumeMData then
    if a' == a && (xs.isEmpty || b.hasLooseBVars) then
      return ← withLocalDecl n bi a fun x => quantified a (xs.push x) (b.instantiate1 x)
  let names ← xs.toList.mapM fun x => return Text.math (nameTex (← x.fvarId!.getUserName))
  -- `∀ x, x ∈ S → p x` is "for every $x \in S$, …".
  if let (#[x], .forallE _ p q _) := (xs, body.consumeMData) then
    if let some (set, elem) := membership? p then
      if elem == x && !q.hasLooseBVars && !set.containsFVar x.fvarId! then
        let name := nameTex (← x.fvarId!.getUserName)
        if (← read).interactive then
          if let some (ts, ps) ← interactiveMath set then
            let opInfo ← operatorAtom ``Distill.Set.mem "set membership"
            return {
              text := "for every " ++ Text.math name ++ Text.atom opInfo (Text.math "\\in") ++
                wrapMathPrec ts ps 51 ++ ", " ++ (← prose q).text
              simple := false }
        else if let some m ← math set then
          return {
            text := "for every " ++ Text.math s!"{name} \\in {m.at 51}" ++ ", " ++ (← prose q).text
            simple := false }
  let n ← noun a
  let subject := match names with
    | [name] => s!"for every {n.singular} " ++ name ++ n.qualifier
    | _ => s!"for all {n.plural} " ++ Text.joinAnd names ++ n.qualifier
  return { text := subject ++ ", " ++ (← prose body).text, simple := false }

private partial def mkRenderer (_ : Unit) : Renderer := { math, noun, prose, translate? }

end

/-- What translators render subexpressions with. -/
def renderer : Renderer := mkRenderer ()

end Distill.Informalizer.Render
