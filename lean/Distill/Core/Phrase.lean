import Distill.Core.Context
import Distill.Core.RenderCache
import Distill.Core.Registry

/-!
# Printing formulas, and phrases with formulas in them

A `Phrase` keeps words and formulas apart, and has the same text as Distill source.
-/

namespace Distill.Core

open Lean Meta

/-! ## Printing -/

/-- Whether a variable has a name that Lean made up, which must not be shown. -/
def hasMadeUpName (d : LocalDecl) : Bool :=
  !d.isImplementationDetail && (d.userName.hasMacroScopes ||
    match d.userName with
    | .str .anonymous s => s.isEmpty || s.startsWith "_"
    | n => n.isAnonymous)

/-- Sanitize hygienic/anonymous binder names in a `LocalContext` before pretty-printing so
generated English never leaks `✝` or internal `_` names. -/
def sanitizeLCtx (lctx : LocalContext) : MetaM LocalContext := do
  let mut out := lctx
  let declList := lctx.decls.toList.filterMap id
  let mut used : Std.HashSet String := declList.foldl (init := {}) fun acc d =>
    if !d.isImplementationDetail && !d.userName.hasMacroScopes then
      let r := toString d.userName
      if !r.isEmpty && r != "_" && !r.startsWith "_" then acc.insert r else acc
    else acc
  let vars := #["x", "y", "z", "a", "b", "c", "p", "q", "r", "u", "v", "w"]
  let mut vIdx := 0
  let mut pIdx := 0
  for d in declList do
    if d.isImplementationDetail then continue
    let raw := toString d.userName.eraseMacroScopes
    if d.userName.hasMacroScopes || raw.isEmpty || raw == "_" || raw.startsWith "_" then
      let isP ← try isProp d.type catch _ => pure false
      let mut cand := ""
      repeat
        if isP then
          pIdx := pIdx + 1
          cand := s!"h{pIdx}"
        else
          cand := if vIdx < vars.size then vars[vIdx]! else s!"v{vIdx - vars.size + 1}"
          vIdx := vIdx + 1
        if !used.contains cand then break
      used := used.insert cand
      out := out.setUserName d.fvarId (Name.mkSimple cand)
  return out

/-- What decides how `e` is printed. Two formulas that differ only in the identity of their
variables, such as `x ∈ A` before and after `A` is introduced again, have the same key. -/
private def formulaKey (lctx : LocalContext) (e : Expr) : Expr × Array (Name × Expr) :=
  let decls := (relevantLCtx lctx e).decls.toArray.filterMap id
  let index : Std.HashMap FVarId Nat :=
    decls.zipIdx.foldl (init := {}) fun m (d, i) => m.insert d.fvarId i
  let anonymize (e : Expr) : Expr := if !e.hasFVar then e else e.replace fun
    | .fvar id => index[id]?.map fun i => .fvar ⟨.num `_distill_key i⟩
    | _ => none
  (anonymize e, decls.map fun d => (d.userName, anonymize d.type))

/-- Pretty-print an `Expr` without universe, explicit-arg, or hygienic `✝` noise. -/
def ppExprClean (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let lctx ← getLCtx
  let vars := (collectFVars {} e).fvarIds
  -- Renaming looks at every hypothesis, so only do it for a formula that needs it.
  let rename := vars.any fun id => (lctx.find? id).any hasMadeUpName
  let print : MetaM String := do
    withLCtx (← if rename then sanitizeLCtx lctx else pure (relevantLCtx lctx e)) #[] do
      withOptions (fun o => o.setBool `pp.universes false |>.setBool `pp.explicit false) do
        let e ← Meta.transform e (pre := fun sub => do
          if sub.isApp && sub.getAppFn.isLambda then return .visit sub.headBeta
          if sub.isAppOfArity ``List.Mem 3 then
            try return .done (← mkAppM ``Membership.mem #[sub.appArg!, sub.appFn!.appArg!])
            catch _ => return .continue
          return .continue)
        return (← ppExpr e).pretty
  if rename || e.hasExprMVar then print
  else cached (·.formulas) (formulaKey lctx e) print

/-- Whether `source` means `e` when Lean reads it here. -/
def readsAs (source : String) (e : Expr) : MetaM Bool := withoutModifyingState do
  let .ok stx := Parser.runParserCategory (← getEnv) `term source | return false
  try
    let read ← Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
      instantiateMVars (← Elab.Term.elabTermAndSynthesize stx (some (mkSort .zero)))
    return !read.hasExprMVar && (← isDefEq read e)
  catch _ => return false

/-- Print the claim of a statement so that it can be read back. A claim about an object `x : ℤ` says
enough about its types, but `1 + 1 = 2` alone is about natural numbers. So a claim that is not about
any object gets as many types as Lean needs to read it as the same claim. -/
def ppClaim (e : Expr) : MetaM String := do
  let plain ← ppExprClean e
  let isAboutObject ← (collectFVars {} e).fvarIds.anyM fun id => do
    let type ← id.getType
    return !type.isSort && (← isClass? type).isNone
  if isAboutObject then return plain
  let withTypes (left : Bool) : MetaM String :=
    withOptions (·.setBool `pp.funBinderTypes true) do
      let leftSide := SubExpr.Pos.root.pushAppFn.pushAppArg
      let options := if left then ({} : SubExpr.PosMap Options).insert leftSide
          (({} : Options).setBool `pp.analysis.needsType true) else {}
      return (← PrettyPrinter.ppExprWithInfos e (optsPerPos := options)).fmt.pretty
  if ← readsAs plain e then return plain
  for left in [false, true] do
    let source ← withTypes left
    if ← readsAs source e then return source
  return plain

/-- Normalize a binder `Name` into a clean display name, inventing `h1`/`x` for anonymous or
hygienic names. -/
def cleanBinderName (n : Name) (isPropTy : Bool) (idx : Nat := 0) : String :=
  let raw := toString n.eraseMacroScopes
  if raw.isEmpty || raw == "_" || raw.startsWith "_" || n.hasMacroScopes then
    if isPropTy then s!"h{idx + 1}" else if idx == 0 then "x" else s!"x{idx + 1}"
  else raw

/-! ## Phrases -/

/-- Some English. -/
structure Phrase where
  /-- What the reader sees, with hovers. -/
  text : RichText := #[]
  /-- The same as Distill source. -/
  source : String := ""
  deriving Inhabited

/-- Words that mean nothing by themselves. -/
instance : Coe String Phrase := ⟨fun s => { text := if s.isEmpty then #[] else #[.text s], source := s }⟩

instance : Append Phrase where
  append a b :=
    let text := match a.text.back?, b.text[0]? with
      | some (TextPart.text s), some (TextPart.text t) =>
        a.text.pop.push (TextPart.text (s ++ t)) ++ b.text.extract 1
      | _, _ => a.text ++ b.text
    { text, source := a.source ++ b.source }

/-- A formula or a variable, which is shown as mathematics. -/
def mathPhrase (s : String) : Phrase := { text := if s.isEmpty then #[] else #[.math s], source := s }

/-- The formula `e`, typeset from the expression and not from what Lean prints. -/
def formulaPhrase (e : Expr) (source? : Option String := none) : MetaM Phrase := do
  let source ← source?.getDM (ppExprClean e)
  if source.isEmpty then return {}
  -- Lean cannot say how some things are written. Then the source is what there is.
  let latex? ← try some <$> exprToLatex e catch _ => pure none
  return { text := #[.math source latex?], source }

/-- Fill the slots of a sentence: `say "Since {facts}, {claim}." [("facts", …), ("claim", …)]`. -/
def say (sentence : String) (slots : List (String × Phrase) := []) : Phrase :=
  match sentence.splitOn "{" with
  | [] => ""
  | first :: parts => parts.foldl (init := first) fun out part =>
    match part.splitOn "}" with
    | slot :: rest => out ++ (slots.lookup slot).getD "" ++ ("}".intercalate rest : String)
    | [] => out

/-- "a", "a and b", or "a, b, and c". -/
def listPhrases (ps : List Phrase) : Phrase :=
  match ps with
  | [] => ""
  | [a] => a
  | [a, b] => a ++ " and " ++ b
  | a :: more =>
    more.dropLast.foldl (init := a) (fun (out p : Phrase) => out ++ ", " ++ p) ++ ", and " ++
      more.getLast!

/-- One sentence after another. -/
def joinSentences : List Phrase → Phrase
  | [] => {}
  | first :: more => more.foldl (init := first) fun (out p : Phrase) => out ++ " " ++ p

/-- The phrase on one line, for formulas that Lean prints on several. -/
def Phrase.oneLine (p : Phrase) : Phrase :=
  { text := p.text.map go, source := join p.source }
where
  join (s : String) : String := if !s.contains '\n' then s else
    " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (!·.isEmpty))
  go : TextPart → TextPart
    | .text s => .text s
    | .math s latex? => .math (join s) latex?
    | .code s => .code s
    | .atom info children => .atom info (children.map fun
      | .math s latex? => .math (join s) latex?
      | part => part)

end Distill.Core
