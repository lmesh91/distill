import Distill.Core.Context
import Distill.Core.RenderCache
import Distill.Core.Registry

/-!
# Formulas and phrases

A `Formula` is a piece of mathematics together with what is in scope where it occurs. Distill keeps
formulas as Lean expressions for as long as it reasons about them, and prints them last.

A `Phrase` is some English: the text shown to the reader, and the same words as Distill source.
`say` fills a sentence's slots with phrases.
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

/-- `2 / 3 < 1` is false for natural numbers. If nothing else in a formula says which numbers it is
about, show that at one of them: `(2 : ℝ) / 3 < 1`. -/
private def showNumbers (e : Expr) : Expr :=
  let isNumber (sub : Expr) := sub.isAppOfArity ``OfNat.ofNat 3
  match e.find? isNumber with
  | none => e
  | some number =>
    if (number.getArg! 0).isConstOf ``Nat || (e.find? fun e => e.isFVar || e.isBinding).isSome then e
    else e.replace fun sub =>
      if sub == number then some (.mdata (KVMap.empty.setBool `pp.numericTypes true) sub) else none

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
        return (← ppExpr (showNumbers e)).pretty
  if rename || e.hasExprMVar then print
  else cached (·.formulas) (formulaKey lctx e) print

/-- Normalize a binder `Name` into a clean display name, inventing `h1`/`x` for anonymous or
hygienic names. -/
def cleanBinderName (n : Name) (isPropTy : Bool) (idx : Nat := 0) : String :=
  let raw := toString n.eraseMacroScopes
  if raw.isEmpty || raw == "_" || raw.startsWith "_" || n.hasMacroScopes then
    if isPropTy then s!"h{idx + 1}" else if idx == 0 then "x" else s!"x{idx + 1}"
  else raw

/-- Format a proposition `Expr` using English binders (`for every x, if P then Q`), never raw
`∀ (x : α),`. -/
partial def ppInWords
    (e : Expr) (firstVar? : Option String := none) (idx : Nat := 0) : MetaM String := do
  let finish (vars : Array String) (bodyStr : String) : String :=
    if vars.isEmpty then bodyStr
    else
      let vList :=
        match vars.toList with
        | [a] => a
        | [a, b] => s!"{a} and {b}"
        | xs => String.intercalate ", " xs.dropLast ++ s!", and {xs.getLast!}"
      s!"for every {vList}, {bodyStr}"
  let fmtArrow (cur : Expr) : MetaM String := do
    match cur.consumeMData with
    | .forallE _ dom body _ =>
      if !body.hasLooseBVar 0 && (← try isProp dom catch _ => pure false) then
        return s!"if {← ppExprClean dom} then {← ppExprClean body}"
    | _ => pure ()
    ppExprClean cur
  let rec peelForalls (cur : Expr) (vars : Array String) (k : Nat) : MetaM String := do
    match cur.consumeMData with
    | .forallE bn dom body _ =>
      if body.hasLooseBVar 0 then
        let nm :=
          if k == 0 then firstVar?.getD (cleanBinderName bn false k) else cleanBinderName bn false k
        withLocalDeclD (Name.mkSimple nm) dom fun fv =>
          peelForalls (body.instantiate1 fv) (vars.push nm) (k + 1)
      else return finish vars (← fmtArrow cur)
    | _ => return finish vars (← fmtArrow (← whnf cur))
  peelForalls (← instantiateMVars e) #[] idx

/-! ## Formulas -/

/-- A formula in a proof, with what is in scope there. -/
structure Formula where
  expr : Expr
  lctx : LocalContext := {}
  mctx : MetavarContext := {}
  /-- Say "for every x, if P then Q" instead of `∀ x, P → Q`. -/
  inWords : Bool := false
  deriving Inhabited

/-- `e` without the marks for arguments that Lean can fill in, which are not mathematics. -/
private def withoutDefaults (e : Expr) : Expr :=
  if (e.find? fun e => e.isAutoParam || e.isOptParam).isNone then e
  else e.replace fun e => if e.isAutoParam || e.isOptParam then some e.appFn!.appArg! else none

/-- The formula `e`, where we are now. -/
def Formula.of (e : Expr) (inWords : Bool := false) : MetaM Formula :=
  return { expr := withoutDefaults (← instantiateMVars e), lctx := ← getLCtx, mctx := ← getMCtx, inWords }

/-- Two formulas of one proof are the same if they are the same expression. -/
def Formula.same (a b : Formula) : Bool := a.expr == b.expr

/-- `fs` without the formulas that occur earlier in it. -/
def withoutRepeats (fs : Array Formula) : Array Formula :=
  fs.foldl (init := #[]) fun out f => if out.any f.same then out else out.push f

/-- How the formula reads. Empty if Lean cannot print it. -/
def Formula.print (f : Formula) : MetaM String := do
  -- Printing goes under binders and makes up variables for them. The formula's own variables may
  -- come from another run that made up the same ones, so use names that nothing else uses.
  let names ← getNGen
  setNGen { namePrefix := `_distill_print }
  try
    withMCtx f.mctx <| withLCtx f.lctx #[] <| if f.inWords then ppInWords f.expr else ppExprClean f.expr
  catch _ => return ""
  finally setNGen names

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

/-- The formula as mathematics. -/
def Formula.phrase (f : Formula) : MetaM Phrase := do
  let s ← f.print
  return { text := #[.math s], source := s }

/-- The formula as a fact that the reader already knows, which can be hovered. -/
def Formula.asFact (f : Formula) : MetaM Phrase := do
  let s ← f.print
  let info : AtomInfo := {
    kind := .hypothesis
    title := "hypothesis"
    summary? := some s!"Hypothesis: `${s}$`"
    leanSignature? := some s }
  return { text := #[.atom info #[.math s]], source := s }

/-- Several formulas in words, without repeating any. -/
def formulaPhrases (fs : Array Formula) (phrase : Formula → MetaM Phrase := Formula.phrase) :
    MetaM (List Phrase) := do
  let ps ← fs.toList.mapM phrase
  return ps.foldl (init := []) fun out p =>
    if out.any (·.source == p.source) then out else out ++ [p]

/-- A list of formulas. Two that read the same are said once. -/
def listFormulas (fs : Array Formula) (phrase : Formula → MetaM Phrase := Formula.phrase) :
    MetaM Phrase := do
  return listPhrases (← formulaPhrases fs phrase)

end Distill.Core
