import Lean

/-!
# What a declaration says, for comparison

The document and the Lean that Distill writes for it are two files, each with an environment of its own. To say that
they have the same theorem, what Lean understood is compared, and not how it is printed: `(0 : Int) = 0` and
`(0 : Nat) = 0` are both printed as `0 = 0`.

A `Meaning` is computed from the expression itself. Names of bound variables and of universes are left out, and so
is whether an argument is implicit. What a file declares itself is not the same in another file only because it has
the same name, so its own meaning is part of the meaning of whatever mentions it.
-/

namespace Distill.Core

open Lean

/-- Two independent hashes, so that two meanings are never the same by accident. -/
private structure Meaning where
  a : UInt64
  b : UInt64
  deriving BEq, Hashable, Inhabited

private def Meaning.mix (x y : Meaning) : Meaning :=
  { a := mixHash x.a y.a, b := mixHash (y.b * 0x9E3779B97F4A7C15 + 1) (x.b ^^^ 0x5851F42D4C957F2D) }

private def Meaning.ofString (s : String) : Meaning :=
  -- Both are computed by compiled code. A loop over the letters here takes most of the time of a translation.
  { a := hash s, b := hash ("meaning " ++ s) }

private def Meaning.node (kind : String) (parts : List Meaning) : Meaning :=
  parts.foldl .mix (.ofString s!"{kind} {parts.length}")

private structure MeaningState where
  exprs : Std.HashMap Expr Meaning := {}
  constants : NameMap Meaning := {}

private abbrev MeaningM := StateM MeaningState

private partial def levelMeaning (params : List Name) : Level → Meaning
  | .zero => .ofString "0"
  | .succ l => .node "succ" [levelMeaning params l]
  | .max l r => .node "max" [levelMeaning params l, levelMeaning params r]
  | .imax l r => .node "imax" [levelMeaning params l, levelMeaning params r]
  | .param n => .ofString s!"universe {(params.idxOf? n).getD params.length}"
  | .mvar _ => .ofString "unknown universe"

mutual

private partial def exprMeaning (env : Environment) (params : List Name) (e : Expr) : MeaningM Meaning := do
  if let some known := (← get).exprs[e]? then return known
  let of_ := exprMeaning env params
  let level (l : Level) := levelMeaning params l.normalize
  let m : Meaning ← match e with
    | .mdata _ e => of_ e
    | .bvar i => return .ofString s!"bound {i}"
    | .sort l => return .node "sort" [level l]
    | .const c ls => return .node "constant" ((← constantMeaning env c) :: ls.map level)
    | .app f a => return .node "apply" [← of_ f, ← of_ a]
    | .lam _ t b _ => return .node "fun" [← of_ t, ← of_ b]
    | .forallE _ t b _ => return .node "forall" [← of_ t, ← of_ b]
    | .letE _ t v b _ => return .node "let" [← of_ t, ← of_ v, ← of_ b]
    | .lit (.natVal n) => return .ofString s!"number {n}"
    | .lit (.strVal s) => return .ofString s!"text {s}"
    | .proj s i e => return .node s!"part {i}" [← constantMeaning env s, ← of_ e]
    | .fvar x => return .ofString s!"variable {x.name}"
    | .mvar x => return .ofString s!"unknown {x.name}"
  modify fun s => { s with exprs := s.exprs.insert e m }
  return m

/-- What a constant stands for: its name if it is imported, and otherwise also what the file says that it is. -/
private partial def constantMeaning (env : Environment) (c : Name) : MeaningM Meaning := do
  if let some known := (← get).constants.find? c then return known
  let named := Meaning.ofString (toString c)
  -- A type can be about itself.
  modify fun s => { s with constants := s.constants.insert c named }
  if (env.getModuleIdxFor? c).isSome then return named
  let some info := env.find? c | return named
  -- What was found with other names for the universes does not count here.
  let saved := (← get).exprs
  modify ({ · with exprs := {} })
  let of_ := exprMeaning env info.levelParams
  let mut parts := [← of_ info.type]
  match info with
  | .defnInfo d => parts := parts ++ [← of_ d.value]
  | .opaqueInfo d => parts := parts ++ [← of_ d.value]
  | .inductInfo i => for k in i.ctors do
      if let some k := env.find? k then parts := parts ++ [← of_ k.type]
  | _ => pure ()
  -- The names that Lean makes up can be others in another file.
  let made := if c.isInternal || c.hasMacroScopes then Meaning.node "made" parts else .node "declared" (named :: parts)
  modify fun s => { exprs := saved, constants := s.constants.insert c made }
  return made

end

/-- What a declaration says, as a text that is the same in another file exactly if it says the same there. The type
is given, since an `example` has no name. For a definition, what it stands for belongs to it. Returns nothing if Lean
does not know all of it. -/
def meaningOf? (env : Environment) (declName : Name) (type : Expr) : Option String := do
  guard (!type.hasMVar && !type.hasFVar)
  let act : MeaningM Meaning := do
    match env.find? declName with
    | some info => match info with
      | .thmInfo _ | .axiomInfo _ => exprMeaning env info.levelParams info.type
      | _ => constantMeaning env declName
    | none => exprMeaning env (collectLevelParams {} type).params.toList type
  let (m, _) := act.run {}
  return s!"{m.a}-{m.b}"

end Distill.Core
