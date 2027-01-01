import Lean
import Distill
import Distill.Library.Sets

open Lean Meta Elab Command Distill Distill.Core Distill.Informalize

namespace Distill.Tests.NoHiddenReasoning

private def endsInSort : Expr → Bool
  | .sort _ => true
  | .forallE _ _ b _ => endsInSort b
  | _ => false

def isCoreLogicConst (env : Environment) (c : Name) : Bool :=
  let s := c.toString
  let short := match c with | .str _ tail => tail | _ => s
  let coreExact : List Name := [
    ``And, ``Or, ``Not, ``False, ``True, ``Iff, ``Exists, ``Eq,
    ``rfl, ``id, ``absurd, ``propext, ``funext, ``congrArg, ``congrFun, ``congr,
    ``of_eq_true, ``eq_true, ``eq_false, ``not_false, ``not_true, ``imp_self,
    ``Membership.mem, ``HasSubset.Subset, ``Union.union, ``Inter.inter,
    ``EmptyCollection.emptyCollection, ``SDiff.sdiff
  ]
  if coreExact.contains c then true
  else if short.startsWith "inst" || short.startsWith "_match_" || short == "mk" || short == "rec" || short == "recOn" || short == "casesOn" || short == "pred" then true
  else
    let corePrefixes := [
      "Lean.", "Init.", "Std.", "Classical.", "Decidable.", "Eq.", "And.", "Or.",
      "Iff.", "Exists.", "Not.", "False.", "True.", "Prop.", "Bool.", "Quot.",
      "Function.", "WellFounded.", "Ne.", "Subtype."
    ]
    if corePrefixes.any (s.startsWith ·) then true
    else
      match env.find? c with
      | some ci =>
        if endsInSort ci.type then true
        else match ci with
          | .thmInfo _ => false
          | .defnInfo _ => (findByDecl? env c).isNone
          | _ => true
      | none => true

/-- Collect all `FVarId`s and constants used in this step's proof term `e`, expanding internal
metavariables assigned within this step (`mctxAfter`) while stopping at any metavariable in
`stopGoals` (`goalsAfter`) so later steps' proofs are never attributed to this step. -/
private def isAuxProofName (c : Name) : Bool :=
  let short := match c with | .str _ tail => tail | _ => c.toString
  short.startsWith "_proof_"

partial def collectStepEvidence (env : Environment) (mctxAfter : MetavarContext) (stopGoals : List MVarId)
    (e : Expr) (fuel : Nat := 128) (fvs : FVarIdSet := {}) (consts : Array Name := #[])
    (seenAux : NameSet := {}) :
    (FVarIdSet × Array Name) :=
  if fuel == 0 then (fvs, consts) else
  match e with
  | .mvar m =>
    if stopGoals.contains m then (fvs, consts)
    else match mctxAfter.eAssignment.find? m with
      | some val => collectStepEvidence env mctxAfter stopGoals val (fuel - 1) fvs consts seenAux
      | none =>
        match mctxAfter.dAssignment.find? m with
        | some da =>
          if stopGoals.contains da.mvarIdPending then (fvs, consts)
          else match mctxAfter.eAssignment.find? da.mvarIdPending with
            | some val => collectStepEvidence env mctxAfter stopGoals val (fuel - 1) fvs consts seenAux
            | none => (fvs, consts)
        | none => (fvs, consts)
  | .fvar fv => (fvs.insert fv, consts)
  | .const c _ =>
    if isAuxProofName c then
      if seenAux.contains c then (fvs, consts)
      else match env.find? c with
        | some ci =>
          let val? := match ci with
            | .thmInfo ti => some ti.value
            | .defnInfo di => some di.value
            | _ => none
          match val? with
          | some val => collectStepEvidence env mctxAfter stopGoals val (fuel - 1) fvs consts (seenAux.insert c)
          | none => (fvs, if consts.contains c then consts else consts.push c)
        | none => (fvs, if consts.contains c then consts else consts.push c)
    else
      (fvs, if consts.contains c then consts else consts.push c)
  | .app (.lam _ _ body _) arg =>
    let (fvs1, c1) := collectStepEvidence env mctxAfter stopGoals arg (fuel - 1) fvs consts seenAux
    collectStepEvidence env mctxAfter stopGoals body (fuel - 1) fvs1 c1 seenAux
  | .app f a =>
    let (fvs1, c1) := collectStepEvidence env mctxAfter stopGoals f (fuel - 1) fvs consts seenAux
    collectStepEvidence env mctxAfter stopGoals a (fuel - 1) fvs1 c1 seenAux
  | .lam _ _ body _ => collectStepEvidence env mctxAfter stopGoals body (fuel - 1) fvs consts seenAux
  | .letE _ _ v b _ =>
    let (fvs1, c1) := collectStepEvidence env mctxAfter stopGoals v (fuel - 1) fvs consts seenAux
    collectStepEvidence env mctxAfter stopGoals b (fuel - 1) fvs1 c1 seenAux
  | .mdata _ inner => collectStepEvidence env mctxAfter stopGoals inner (fuel - 1) fvs consts seenAux
  | .proj _ _ s => collectStepEvidence env mctxAfter stopGoals s (fuel - 1) fvs consts seenAux
  | _ => (fvs, consts)

private def normWs (s : String) : String :=
  String.intercalate " " (s.replace "\n" " " |>.splitOn " " |>.filter (!·.isEmpty))

private def hasSubCI (hay needle : String) : Bool :=
  let h := hay.toLower
  let n := needle.toLower
  !n.isEmpty && (h.splitOn n).length > 1

private def hypAccountedFor (visible : String) (userName : Name) (tyStr : String) : Bool :=
  let vis := normWs visible
  let ty := normWs tyStr
  if hasSubCI vis ty then true
  else if hasSubCI vis (toString userName) then true
  else
    let tyClean := if ty.startsWith "(" && ty.endsWith ")" then (ty.drop 1 |>.dropEnd 1).toString else ty
    if hasSubCI vis tyClean then true
    else
      let variants := [
        tyClean.replace "∧" "and",
        tyClean.replace "∨" "or",
        tyClean.replace "¬" "not ",
        tyClean.replace "∃ " "there exists "
      ] ++ match tyClean.splitOn " → " with
        | [p, q] => [s!"if {p} then {q}", s!"if {p}, then {q}"]
        | _ => []
      -- "Since x ∈ A, x ∈ B, and …" says both parts of `x ∈ A ∧ x ∈ B`.
      let parts := tyClean.splitOn " ∧ "
      let areAllSaid := parts.length > 1 && !["∨", "→", "↔", "∃", "∀", "("].any (hasSubCI tyClean) && parts.all (hasSubCI vis)
      areAllSaid || variants.any (hasSubCI vis ·)

private def constAccountedFor (env : Environment) (visible : String) (c : Name) : Bool :=
  let short := match c with | .str _ tail => tail | _ => c.toString
  if hasSubCI visible c.toString || hasSubCI visible short then true
  else
    let phraseOk := match findByDecl? env c with
      | some e => hasSubCI visible e.phrase
      | none => false
    if phraseOk then true
    else
      let nots := getNotationsForDecl env c
      nots.any fun n => !n.symbol.isEmpty && hasSubCI visible n.symbol

structure HiddenViolation where
  declName : String
  stepIdx : Nat
  stxKind : String := ""
  rawSource : String
  missingHyps : Array String
  missingConsts : Array String
  hasUnavailableDetail : Bool
  deriving Repr

/-- Audit every verified English step in `src` for hidden hypotheses, hidden non-core constants,
or unavailable/failed generated details. -/
def auditSource (env : Environment) (src : String) (fileName : String) :
    IO (Nat × Array HiddenViolation) := do
  let bodyLines := (src.splitOn "\n").filter fun l => !(l.trimAscii.toString.startsWith "import ")
  let cleanSrc := String.intercalate "\n" bodyLines
  let inputCtx := Parser.mkInputContext cleanSrc fileName
  let cmdState := { Command.mkState env {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx {} cmdState
  let trees := s.commandState.infoState.trees.toArray
  let errLines : Array Nat := s.commandState.messages.toList.filter (·.severity == .error) |>.map (·.pos.line) |>.toArray
  let mut verifiedSteps := 0
  let mut violations : Array HiddenViolation := #[]
  for t in trees do
    let decls ← extractTree t
    for d in decls do
      for st in d.steps do
        let stepLine1 := st.span.startLine + 1
        let stepEnd1 := st.span.endLine + 1
        let hasErr := errLines.any fun l => l >= stepLine1 && l <= stepEnd1
        if st.sourceMode == .english && !st.hasSorry && !hasErr then
          verifiedSteps := verifiedSteps + 1
          let hasUnavail := st.generatedChildren.any (·.kind == .explanationUnavailable)
          let visibleDetails := st.generatedChildren.filter (·.kind != .explanationUnavailable) |>.map (·.englishSource?.getD "")
          let visible := st.rawSource ++ " " ++ String.intercalate " " visibleDetails.toList
          let mut missingHyps : Array String := #[]
          let mut missingConsts : Array String := #[]
          if let some pf := st.assignedExpr? then
            let (usedFvs, usedConsts) := collectStepEvidence st.ctx.env st.mctxAfter st.goalsAfter pf
            let ciBefore : ContextInfo := { st.ctx with mctx := st.mctxBefore }
            let lctxBefore : LocalContext := match st.goalsBefore.head? with
              | some g => (st.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
              | none => {}
            let (mHyps, mConsts) ← ciBefore.runMetaM lctxBefore do
              let mut mh : Array String := #[]
              for fv in usedFvs.toList do
                if let some ld := lctxBefore.find? fv then
                  if !ld.isImplementationDetail then
                    if ← isProp ld.type then
                      let tyStr ← Distill.English.ppExprOneLine ld.type
                      if !hypAccountedFor visible ld.userName tyStr then
                        mh := mh.push s!"{ld.userName} : {tyStr}"
              let mut mc : Array String := #[]
              for c in usedConsts do
                if !isCoreLogicConst st.ctx.env c then
                  if !constAccountedFor st.ctx.env visible c then
                    mc := mc.push c.toString
              return (mh, mc)
            missingHyps := mHyps
            missingConsts := mConsts
          if !missingHyps.isEmpty || !missingConsts.isEmpty || hasUnavail then
            violations := violations.push {
              declName := d.declName.toString
              stepIdx := st.idx
              stxKind := st.stxKind.toString
              rawSource := normWs st.rawSource
              missingHyps, missingConsts, hasUnavailableDetail := hasUnavail
            }
  return (verifiedSteps, violations)

end Distill.Tests.NoHiddenReasoning
