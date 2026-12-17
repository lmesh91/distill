import Distill.Bidirectional.Grammar
import Distill.Informalizer.Render

/-!
# Context-Aware English→Lean Formalization, Autocomplete & Source-Preserving Splicing

Lowers parsed English proof steps into concrete Lean 4 tactics using the live `GoalContext`
(hypotheses and target at the cursor) and registered `ConceptSpec`s, generates context-aware
English autocomplete suggestions for the NNG-style typewriter interface, and performs
localized line-preserving edits on Lean source buffers.
-/

namespace Distill.Bidirectional

open Lean Distill.Informalizer

/-! ## Context-Aware Suggestion Type (Autocomplete for English Typewriter) -/

/-- One context-aware English proof step suggestion returned by `Distill.suggestEnglishSteps`. -/
structure EnglishSuggestion where
  id : String
  /-- Short button/dropdown title, e.g. `"Introduce arbitrary element"`. -/
  label : String
  /-- Ready-to-run natural English sentence, e.g. `"Let $x \in A$."`. -/
  english : String
  /-- Corresponding Lean tactic preview, e.g. `"intro x hx"`. -/
  leanPreview : String
  /-- `"introduce" | "derive" | "structure" | "conclude" | "gap"` -/
  category : String
  /-- One-line explanation for users who do not know Lean. -/
  detail : String
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-! ## Helper matchers over `GoalContext` -/

/-- Splits a binary relation `lhs op rhs` at the first top-level occurrence of `op`. -/
private def splitTopBinary (s op : String) : Option (String × String) :=
  match s.splitOn op with
  | [lhs, rhs] =>
    let l := lhs.trimAscii.toString
    let r := rhs.trimAscii.toString
    if l.isEmpty || r.isEmpty then none else some (l, r)
  | _ => none

/-- Normalizes whitespace and outer parens for lightweight formula comparison. -/
private def normFormula (s : String) : String :=
  let s := normalizeMathExpr s
  let s := if s.startsWith "(" && s.endsWith ")" then
    ((s.drop 1).dropEnd 1).trimAscii.toString
  else s
  s.trimAscii.toString

/-- Picks a fresh local hypothesis name not already present in `hyps`. -/
private def freshHypName (base : String) (hyps : Array HypContext) : String := Id.run do
  let used := hyps.map (·.name)
  if !used.contains base then return base
  for idx in [1:20] do
    let cand := s!"{base}{idx}"
    if !used.contains cand then return cand
  return base ++ "'"

/-- Finds a hypothesis whose normalized Lean type equals `prop`. -/
private def findHypByType (hyps : Array HypContext) (prop : String) : Option HypContext :=
  let target := normFormula prop
  hyps.find? fun h => h.isProp && normFormula h.leanType == target

/-- Finds a hypothesis of the form `x ∈ A ∩ B` or `x ∈ A ∧ x ∈ B` and returns `(hyp, x, A, B)`. -/
private def findInterMemHyp (hyps : Array HypContext) : Option (HypContext × String × String × String) := Id.run do
  for h in hyps do
    if !h.isProp then continue
    let t := normFormula h.leanType
    -- Case 1: `x ∈ A ∩ B`
    if let some (x, rhs) := splitTopBinary t "∈" then
      if let some (a, b) := splitTopBinary rhs "∩" then
        return some (h, x, a, b)
    -- Case 2: `x ∈ A ∧ x ∈ B`
    if let some (p, q) := splitTopBinary t "∧" then
      if let (some (x1, a), some (x2, b)) := (splitTopBinary p "∈", splitTopBinary q "∈") then
        if x1 == x2 then
          return some (h, x1, a, b)
  return none

/-- Finds a subset hypothesis `C ⊆ A` and an element membership `x ∈ C` that together imply `x ∈ A`. -/
private def findSubsetApp (hyps : Array HypContext) (wantElem wantSet : String) :
    Option (HypContext × HypContext) := Id.run do
  for hSub in hyps do
    if !hSub.isProp then continue
    if let some (lhs, rhs) := splitTopBinary (normFormula hSub.leanType) "⊆" then
      if normFormula rhs == normFormula wantSet then
        for hMem in hyps do
          if !hMem.isProp then continue
          if let some (x, s) := splitTopBinary (normFormula hMem.leanType) "∈" then
            if normFormula x == normFormula wantElem && normFormula s == normFormula lhs then
              return some (hSub, hMem)
  return none

/-- Finds two subset hypotheses `C ⊆ X` and `C ⊆ Y` matching target `C ⊆ X ∩ Y`. -/
private def findSubsetInterPair (hyps : Array HypContext) (targetLean : String) :
    Option (HypContext × HypContext) := Id.run do
  let some (cSet, rhs) := splitTopBinary (normFormula targetLean) "⊆" | return none
  let some (aSet, bSet) := splitTopBinary rhs "∩" | return none
  let h1? := findHypByType hyps s!"{cSet} ⊆ {aSet}"
  let h2? := findHypByType hyps s!"{cSet} ⊆ {bSet}"
  match h1?, h2? with
  | some h1, some h2 => return some (h1, h2)
  | _, _ => return none

/-! ## Lowering `ParsedStep` → Lean Tactic + `MathIntent` -/

/-- Formalizes a single natural English proof sentence into a `MathIntent` (with concrete Lean
tactic code when unambiguous, candidate interpretations when ambiguous, or actionable guidance
when unresolved) using the live `GoalContext`. -/
private def isValidLeanIdent (s : String) : Bool :=
  let t := s.trimAscii.toString
  match t.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || c == '_') &&
    cs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.' || ch == '\'')

private def hasTheoremInEnv (env? : Option Environment) (shortName : Name) : Bool :=
  match env? with
  | some env =>
    env.contains shortName ||
    env.contains (`Distill ++ shortName) ||
    env.contains (`Distill.Levels.Demo ++ shortName)
  | none => true

def formalizeEnglishStep (surface : String) (goal? : Option GoalContext)
    (nodeId : NodeId := { id := 0 }) (selectedCandidateId? : Option String := none)
    (concepts : Array ConceptSpec := #[]) (env? : Option Environment := none) : MathIntent := Id.run do
  let parsed := parseEnglishStep surface concepts
  let hyps := goal?.map (·.hypotheses) |>.getD #[]
  let target := goal?.map (fun g => normFormula g.targetLean) |>.getD ""

  let mkElaborated (code label expl : String) (isSorry : Bool := false) : MathIntent :=
    let cand : SemanticInterpretation := {
      id := "primary", label, leanCode := code, explanation := expl
    }
    {
      nodeId, surface
      candidates := #[cand]
      selected? := some cand
      elaboration := .elaborated code
      status := {
        origin := .userAuthored
        interpretation := .confirmed
        verification := if isSorry then .partialProof else .unverified
        correspondence := .verified
      }
    }

  match parsed with
  | .ambiguous cands =>
    if let some selId := selectedCandidateId? then
      if let some chosen := cands.find? (·.id == selId) then
        return {
          nodeId, surface
          candidates := cands
          selected? := some chosen
          elaboration := .elaborated chosen.leanCode
          status := {
            origin := .userAuthored
            interpretation := .confirmed
            verification := .unverified
            correspondence := .verified
          }
        }
    return {
      nodeId, surface
      candidates := cands
      selected? := none
      elaboration := .ambiguous
      status := {
        origin := .userAuthored
        interpretation := .unconfirmed
        verification := .unverified
        correspondence := .unknown
      }
    }

  | .unknown hint =>
    return {
      nodeId, surface
      candidates := #[]
      selected? := none
      elaboration := .unresolved hint
      status := {
        origin := .userAuthored
        interpretation := .unconfirmed
        verification := .unverified
        correspondence := .unknown
      }
    }

  | .gap _ =>
    return mkElaborated "sorry" "Proof gap (sorry)" "Leaves this goal open to be proved later" (isSorry := true)

  | .extensionality =>
    return mkElaborated "ext" "Apply set extensionality" "Reduces A = B to proving A ⊆ B and B ⊆ A"

  | .splitConj =>
    return mkElaborated "constructor" "Split conjunction" "Splits P ∧ Q into separate subgoals for P and Q"

  | .chooseSide true =>
    return mkElaborated "left" "Prove left disjunct" "Selects the left side of P ∨ Q"

  | .chooseSide false =>
    return mkElaborated "right" "Prove right disjunct" "Selects the right side of P ∨ Q"

  | .caseSplit hyp =>
    return mkElaborated s!"cases {hyp}" s!"Case analysis on {hyp}" s!"Splits the proof into cases for {hyp}"

  | .introElement vars setExpr? =>
    let vList := " ".intercalate vars.toList
    match setExpr? with
    | some _ =>
      let firstVar := vars[0]?.getD "x"
      let hName := freshHypName s!"h{firstVar}" hyps
      return mkElaborated s!"intro {vList} {hName}"
        s!"Introduce {vList} with membership hypothesis {hName}"
        "Unfolds the subset/universal quantifier and introduces the element and its membership hypothesis"
    | none =>
      return mkElaborated s!"intro {vList}"
        s!"Introduce {vList}"
        "Introduces arbitrary variable(s) into the local context"

  | .assumeProp _ name? =>
    let hName := name?.getD (freshHypName "h" hyps)
    return mkElaborated s!"intro {hName}"
      s!"Assume hypothesis {hName}"
      "Introduces the premise of an implication as a local hypothesis"

  | .byDefinition conceptName prop? =>
    if hasSubstr conceptName "intersection" then
      if let some (h, x, a, b) := findInterMemHyp hyps then
        let hNew := freshHypName "h" hyps
        let propStr := prop?.getD s!"{x} ∈ {a} ∧ {x} ∈ {b}"
        return mkElaborated s!"have {hNew} : {propStr} := {h.name}"
          s!"Expand {h.name} by definition of intersection"
          "Unfolds intersection membership into a conjunction"
    if hasSubstr conceptName "subset" then
      if let some (_, _) := splitTopBinary target "⊆" then
        let hName := freshHypName "hx" hyps
        return mkElaborated s!"intro x {hName}"
          "Expand subset definition"
          "Introduces an arbitrary element x and its membership hypothesis"
    if let some p := prop? then
      let hNew := freshHypName "h" hyps
      return mkElaborated s!"have {hNew} : {p} := by\n    sorry"
        s!"State {p} by definition of {conceptName}"
        "Introduces the unfolded claim (fill in or verify)" (isSorry := true)
    return {
      nodeId, surface
      candidates := #[]
      elaboration := .unresolved s!"Could not determine what to unfold for '{conceptName}' in the current goal. Try specifying the resulting fact, e.g. \"By definition of intersection, x ∈ A and x ∈ B.\""
      status := {}
    }

  | .derive prop name? reason? =>
    let normProp := normFormula prop
    -- 1. If a specific theorem was cited: `inter_subset_left`, `inter_subset_right`
    if let some r := reason? then
      let rLow := r.toLower
      if hasSubstr rLow "inter_subset_left" then
        if let some (lhs, _) := splitTopBinary normProp "⊆" then
          if let some (a, b) := splitTopBinary lhs "∩" then
            let hNew := name?.getD (freshHypName "hA" hyps)
            return mkElaborated s!"have {hNew} : {normProp} := inter_subset_left {a} {b}"
              s!"Apply inter_subset_left to {a} and {b}" "Applies the demo theorem inter_subset_left"
      if hasSubstr rLow "inter_subset_right" then
        if let some (lhs, _) := splitTopBinary normProp "⊆" then
          if let some (a, b) := splitTopBinary lhs "∩" then
            let hNew := name?.getD (freshHypName "hB" hyps)
            return mkElaborated s!"have {hNew} : {normProp} := inter_subset_right {a} {b}"
              s!"Apply inter_subset_right to {a} and {b}" "Applies the demo theorem inter_subset_right"
      if hasSubstr rLow "inter_subset_inter_comm" then
        if let some (lhs, _) := splitTopBinary normProp "⊆" then
          if let some (a, b) := splitTopBinary lhs "∩" then
            if normProp == target && name?.isNone then
              return mkElaborated s!"exact inter_subset_inter_comm {a} {b}"
                s!"Conclude by inter_subset_inter_comm {a} {b}" "Closes the goal directly"
            let hNew := name?.getD (freshHypName "h" hyps)
            return mkElaborated s!"have {hNew} : {normProp} := inter_subset_inter_comm {a} {b}"
              s!"Apply inter_subset_inter_comm to {a} and {b}" "Applies inter_subset_inter_comm"
      if hasSubstr rLow "subset_inter" then
        if let some (h1, h2) := findSubsetInterPair hyps normProp then
          if normProp == target && name?.isNone then
            return mkElaborated s!"exact subset_inter {h1.name} {h2.name}"
              s!"Conclude by subset_inter {h1.name} {h2.name}" "Combines both subset hypotheses to close the goal"
          let hNew := name?.getD (freshHypName "h" hyps)
          return mkElaborated s!"have {hNew} : {normProp} := subset_inter {h1.name} {h2.name}"
            "Apply subset_inter" "Combines both subset hypotheses"

    -- 2. Check if `normProp` is `x ∈ A ∧ x ∈ B` and `hx : x ∈ A ∩ B` is in context
    if let some (hInter, x, a, b) := findInterMemHyp hyps then
      if normProp == normFormula s!"{x} ∈ {a} ∧ {x} ∈ {b}" then
        let hNew := name?.getD (freshHypName "h" hyps)
        return mkElaborated s!"have {hNew} : {normProp} := {hInter.name}"
          s!"Expand {hInter.name} into conjunction" "By definition of intersection"
      if normProp == normFormula s!"{x} ∈ {a}" then
        let hNew := name?.getD (freshHypName "ha" hyps)
        return mkElaborated s!"have {hNew} : {normProp} := {hInter.name}.left"
          s!"Extract left membership from {hInter.name}" "From the left side of the intersection"
      if normProp == normFormula s!"{x} ∈ {b}" then
        let hNew := name?.getD (freshHypName "hb" hyps)
        return mkElaborated s!"have {hNew} : {normProp} := {hInter.name}.right"
          s!"Extract right membership from {hInter.name}" "From the right side of the intersection"

    -- 3. Check if `normProp` is `x ∈ A` derivable from `hSub : C ⊆ A` and `hMem : x ∈ C`
    if let some (x, wantSet) := splitTopBinary normProp "∈" then
      if let some (hSub, hMem) := findSubsetApp hyps x wantSet then
        let hNew := name?.getD (freshHypName s!"h{wantSet.toLower}" hyps)
        return mkElaborated s!"have {hNew} : {normProp} := {hSub.name} {x} {hMem.name}"
          s!"Apply {hSub.name} to {x} and {hMem.name}" "By definition of subset"

    -- 4. Check if `normProp` is `A ∩ B ⊆ A` or `A ∩ B ⊆ B` without explicit theorem name
    if let some (lhs, rhs) := splitTopBinary normProp "⊆" then
      if let some (a, b) := splitTopBinary lhs "∩" then
        if normFormula rhs == normFormula a && hasTheoremInEnv env? `inter_subset_left then
          let hNew := name?.getD (freshHypName "hA" hyps)
          return mkElaborated s!"have {hNew} : {normProp} := inter_subset_left {a} {b}"
            "Apply inter_subset_left" "Intersection is a subset of its left operand"
        if normFormula rhs == normFormula b && hasTheoremInEnv env? `inter_subset_right then
          let hNew := name?.getD (freshHypName "hB" hyps)
          return mkElaborated s!"have {hNew} : {normProp} := inter_subset_right {a} {b}"
            "Apply inter_subset_right" "Intersection is a subset of its right operand"

    -- 5. Direct hypothesis or explicit reason
    if let some h := findHypByType hyps normProp then
      let hNew := name?.getD (freshHypName "h" hyps)
      return mkElaborated s!"have {hNew} : {normProp} := {h.name}"
        s!"Record {normProp} from {h.name}" "Directly from an existing hypothesis"

    if let some r := reason? then
      let rTrim := r.trimAscii.toString
      let hNew := name?.getD (freshHypName "h" hyps)
      if isValidLeanIdent rTrim then
        return mkElaborated s!"have {hNew} : {normProp} := {rTrim}"
          s!"Derive {normProp} using {rTrim}" "Uses the cited justification"
      else if let some h := findHypByType hyps (normFormula rTrim) then
        return mkElaborated s!"have {hNew} : {normProp} := by\n    sorry"
          s!"Introduce intermediate claim {normProp} from {h.name}"
          "Opens a subgoal to justify this step" (isSorry := true)

    -- 6. Honest sub-claim with `sorry` if no deterministic proof term was matched
    let hNew := name?.getD (freshHypName "h" hyps)
    return mkElaborated s!"have {hNew} : {normProp} := by\n    sorry"
      s!"Introduce intermediate claim {normProp}" "Opens a subgoal to justify this claim" (isSorry := true)

  | .conclude prop? reason? =>
    let wantProp := prop?.map normFormula |>.getD target
    -- 1. Reflexivity
    if reason? == some "rfl" then
      return mkElaborated "rfl" "Close by reflexivity" "Both sides are definitionally equal"

    -- 2. Explicit demo theorem citations
    if let some r := reason? then
      let rLow := r.toLower
      if hasSubstr rLow "subset_inter" then
        if let some (h1, h2) := findSubsetInterPair hyps wantProp then
          return mkElaborated s!"exact subset_inter {h1.name} {h2.name}"
            s!"Conclude by subset_inter {h1.name} {h2.name}" "Applies subset_inter to both subset hypotheses"
      if hasSubstr rLow "inter_subset_inter_comm" then
        if let some (lhs, _) := splitTopBinary wantProp "⊆" then
          if let some (a, b) := splitTopBinary lhs "∩" then
            return mkElaborated s!"exact inter_subset_inter_comm {a} {b}"
              s!"Conclude by inter_subset_inter_comm {a} {b}" "Applies the intersection inclusion theorem"
      if hasSubstr rLow "inter_subset_left" then
        if let some (lhs, _) := splitTopBinary wantProp "⊆" then
          if let some (a, b) := splitTopBinary lhs "∩" then
            return mkElaborated s!"exact inter_subset_left {a} {b}"
              s!"Conclude by inter_subset_left {a} {b}" "Applies inter_subset_left"
      if hasSubstr rLow "inter_subset_right" then
        if let some (lhs, _) := splitTopBinary wantProp "⊆" then
          if let some (a, b) := splitTopBinary lhs "∩" then
            return mkElaborated s!"exact inter_subset_right {a} {b}"
              s!"Conclude by inter_subset_right {a} {b}" "Applies inter_subset_right"
      if hasSubstr rLow "subset_rfl" then
        if let some (a, _) := splitTopBinary wantProp "⊆" then
          return mkElaborated s!"exact subset_rfl {a}"
            s!"Conclude by subset_rfl {a}" "Applies reflexivity of subset"
      -- If `r` matches an exact hypothesis name in context
      if let some h := hyps.find? (·.name == r) then
        return mkElaborated s!"exact {h.name}" s!"Conclude by {h.name}" "Closes the goal directly"

    -- 3. Direct hypothesis match for the goal
    if let some h := findHypByType hyps wantProp then
      return mkElaborated s!"exact {h.name}" s!"Conclude by {h.name}" "Matches the goal directly"

    -- 4. Left / right projection from an intersection or conjunction hypothesis
    if let some (hInter, x, a, b) := findInterMemHyp hyps then
      if wantProp == normFormula s!"{x} ∈ {a}" then
        return mkElaborated s!"exact {hInter.name}.left"
          s!"Conclude by {hInter.name}.left" "Left component of the intersection"
      if wantProp == normFormula s!"{x} ∈ {b}" then
        return mkElaborated s!"exact {hInter.name}.right"
          s!"Conclude by {hInter.name}.right" "Right component of the intersection"

    -- 5. Constructing a conjunction / intersection membership `⟨ha, hb⟩`
    if let some (x, rhs) := splitTopBinary wantProp "∈" then
      if let some (a, b) := splitTopBinary rhs "∩" then
        if let (some ha, some hb) := (findHypByType hyps s!"{x} ∈ {a}", findHypByType hyps s!"{x} ∈ {b}") then
          return mkElaborated s!"exact ⟨{ha.name}, {hb.name}⟩"
            s!"Combine {ha.name} and {hb.name}" "Constructs intersection membership from both memberships"
        if let (some (hSubA, hMemA), some (hSubB, hMemB)) := (findSubsetApp hyps x a, findSubsetApp hyps x b) then
          return mkElaborated s!"exact ⟨{hSubA.name} {x} {hMemA.name}, {hSubB.name} {x} {hMemB.name}⟩"
            s!"Apply {hSubA.name} and {hSubB.name}" "Constructs intersection membership from both subset hypotheses"
    if let some (p, q) := splitTopBinary wantProp "∧" then
      if let (some hp, some hq) := (findHypByType hyps p, findHypByType hyps q) then
        return mkElaborated s!"exact ⟨{hp.name}, {hq.name}⟩"
          s!"Combine {hp.name} and {hq.name}" "Constructs conjunction from both proofs"

    -- 6. Applying `subset_inter` automatically if both subset hypotheses exist
    if let some (h1, h2) := findSubsetInterPair hyps wantProp then
      return mkElaborated s!"exact subset_inter {h1.name} {h2.name}"
        s!"Conclude by subset_inter {h1.name} {h2.name}" "Combines both subset hypotheses"

    -- 7. Applying `hSub x hMem` directly
    if let some (x, wantSet) := splitTopBinary wantProp "∈" then
      if let some (hSub, hMem) := findSubsetApp hyps x wantSet then
        return mkElaborated s!"exact {hSub.name} {x} {hMem.name}"
          s!"Apply {hSub.name} to {x} and {hMem.name}" "Directly closes membership goal"

    -- 8. Applying `inter_subset_inter_comm` automatically if target is `A ∩ B ⊆ B ∩ A`
    if let some (lhs, rhs) := splitTopBinary wantProp "⊆" then
      if let (some (a1, b1), some (b2, a2)) := (splitTopBinary lhs "∩", splitTopBinary rhs "∩") then
        if normFormula a1 == normFormula a2 && normFormula b1 == normFormula b2 then
          return mkElaborated s!"exact inter_subset_inter_comm {a1} {b1}"
            s!"Apply inter_subset_inter_comm {a1} {b1}" "Intersection inclusion commutes"

    -- 9. Explicit reason fallback
    if let some r := reason? then
      return mkElaborated s!"exact {r}" s!"Conclude using {r}" "Uses the cited proof term"

    return {
      nodeId, surface
      candidates := #[]
      elaboration := .unresolved "Could not match a closing justification automatically. Try naming a fact or theorem, e.g. \"Hence x ∈ A by hx.\" or \"By subset_inter, C ⊆ A ∩ B.\""
      status := {}
    }

/-! ## Context-Aware English Autocomplete Suggestions -/

/-- Generates ranked, context-aware English proof step suggestions tailored to the live
`GoalContext` (powers the NNG-inspired English typewriter autocomplete). -/
def suggestEnglishSteps (goal? : Option GoalContext) (prefixFilter : String := "")
    (env? : Option Environment := none) :
    Array EnglishSuggestion := Id.run do
  let mut out : Array EnglishSuggestion := #[]
  let some g := goal? | return #[
    { id := "intro-elem", label := "Introduce an element", english := "Let $x \\in A$.",
      leanPreview := "intro x hx", category := "introduce",
      detail := "Start a subset proof by taking an arbitrary element." },
    { id := "ext-sets", label := "Apply set extensionality", english := "By extensionality for sets.",
      leanPreview := "ext", category := "structure",
      detail := "Show two sets are equal by proving both inclusions." },
    { id := "gap-sorry", label := "Leave a proof gap", english := "It remains to show this.",
      leanPreview := "sorry", category := "gap",
      detail := "Insert a placeholder gap to come back to later." }
  ]

  let hyps := g.hypotheses
  let target := normFormula g.targetLean

  -- 1. If target matches an existing hypothesis directly → immediate conclusion!
  if let some h := findHypByType hyps target then
    out := out.push {
      id := s!"exact-{h.name}"
      label := s!"Conclude directly from {h.name}"
      english := s!"Hence {formatCanonicalMath target}."
      leanPreview := s!"exact {h.name}"
      category := "conclude"
      detail := s!"We already know {target} (hypothesis {h.name})."
    }

  -- 2. If target is `A ⊆ B` → suggest `Let x ∈ A.` (and theorem shortcuts!)
  if let some (lhs, rhs) := splitTopBinary target "⊆" then
    out := out.push {
      id := "intro-subset"
      label := s!"Take an arbitrary element of {lhs}"
      english := s!"Let $x \\in {lhs}$."
      leanPreview := s!"intro x {freshHypName "hx" hyps}"
      category := "introduce"
      detail := s!"To prove {lhs} ⊆ {rhs}, show every element of {lhs} belongs to {rhs}."
    }
    -- If target is `C ⊆ A ∩ B` and we already have `C ⊆ A` and `C ⊆ B`
    if hasTheoremInEnv env? `subset_inter then
      if let some (h1, h2) := findSubsetInterPair hyps target then
        out := out.push {
          id := "apply-subset-inter"
          label := "Combine both inclusions (subset_inter)"
          english := s!"Hence {formatCanonicalMath target} by `subset_inter`."
          leanPreview := s!"exact subset_inter {h1.name} {h2.name}"
          category := "conclude"
          detail := s!"Uses {h1.name} and {h2.name} to conclude {target}."
        }
    -- If target is `A ∩ B ⊆ B ∩ A` → suggest in-scope intersection lemmas only
    if let (some (a1, b1), some (b2, a2)) := (splitTopBinary lhs "∩", splitTopBinary rhs "∩") then
      if normFormula a1 == normFormula a2 && normFormula b1 == normFormula b2 then
        if hasTheoremInEnv env? `inter_subset_left then
          out := out.push {
            id := "derive-inter-left"
            label := s!"Note {a1} ∩ {b1} ⊆ {a1}"
            english := s!"By `inter_subset_left`, {formatCanonicalMath s!"{a1} ∩ {b1} ⊆ {a1}"}."
            leanPreview := s!"have {freshHypName "hA" hyps} : {a1} ∩ {b1} ⊆ {a1} := inter_subset_left {a1} {b1}"
            category := "derive"
            detail := "Use the left-intersection inclusion lemma."
          }
        if hasTheoremInEnv env? `inter_subset_right then
          out := out.push {
            id := "derive-inter-right"
            label := s!"Note {a1} ∩ {b1} ⊆ {b1}"
            english := s!"By `inter_subset_right`, {formatCanonicalMath s!"{a1} ∩ {b1} ⊆ {b1}"}."
            leanPreview := s!"have {freshHypName "hB" hyps} : {a1} ∩ {b1} ⊆ {b1} := inter_subset_right {a1} {b1}"
            category := "derive"
            detail := "Use the right-intersection inclusion lemma."
          }
        if hasTheoremInEnv env? `inter_subset_inter_comm then
          out := out.push {
            id := "conclude-inter-comm-sub"
            label := "Apply inter_subset_inter_comm"
            english := s!"Hence {formatCanonicalMath target} by `inter_subset_inter_comm`."
            leanPreview := s!"exact inter_subset_inter_comm {a1} {b1}"
            category := "conclude"
            detail := "Closes the inclusion directly using inter_subset_inter_comm."
          }

  -- 3. If target is `A = B` → suggest extensionality or reflexivity
  if let some (lhs, rhs) := splitTopBinary target "=" then
    if lhs == rhs then
      out := out.push {
        id := "conclude-rfl"
        label := "Conclude by reflexivity"
        english := "This holds by reflexivity."
        leanPreview := "rfl"
        category := "conclude"
        detail := "Both sides are identical."
      }
    else
      out := out.push {
        id := "apply-ext"
        label := "Apply extensionality for sets"
        english := "By extensionality for sets."
        leanPreview := "ext"
        category := "structure"
        detail := s!"Two sets are equal if {lhs} ⊆ {rhs} and {rhs} ⊆ {lhs}."
      }

  -- 4. If target is `x ∈ A ∩ B` and we have `x ∈ A` and `x ∈ B` → combine!
  if let some (x, rhs) := splitTopBinary target "∈" then
    if let some (a, b) := splitTopBinary rhs "∩" then
      if let (some ha, some hb) := (findHypByType hyps s!"{x} ∈ {a}", findHypByType hyps s!"{x} ∈ {b}") then
        out := out.push {
          id := "conclude-pair"
          label := s!"Combine {x} ∈ {a} and {x} ∈ {b}"
          english := s!"Hence {formatCanonicalMath target}."
          leanPreview := s!"exact ⟨{ha.name}, {hb.name}⟩"
          category := "conclude"
          detail := s!"Both memberships hold, so {x} belongs to {a} ∩ {b}."
        }
      else
        -- Suggest deriving missing `x ∈ A` or `x ∈ B` from subset hypotheses
        if (findHypByType hyps s!"{x} ∈ {a}").isNone then
          if let some (hSub, hMem) := findSubsetApp hyps x a then
            out := out.push {
              id := "derive-left-mem"
              label := s!"Derive {x} ∈ {a} from {hSub.name}"
              english := s!"Then {formatCanonicalMath s!"{x} ∈ {a}"}."
              leanPreview := s!"have {freshHypName "ha" hyps} : {x} ∈ {a} := {hSub.name} {x} {hMem.name}"
              category := "derive"
              detail := s!"Apply {hSub.name} to {hMem.name}."
            }
        if (findHypByType hyps s!"{x} ∈ {b}").isNone then
          if let some (hSub, hMem) := findSubsetApp hyps x b then
            out := out.push {
              id := "derive-right-mem"
              label := s!"Derive {x} ∈ {b} from {hSub.name}"
              english := s!"Then {formatCanonicalMath s!"{x} ∈ {b}"}."
              leanPreview := s!"have {freshHypName "hb" hyps} : {x} ∈ {b} := {hSub.name} {x} {hMem.name}"
              category := "derive"
              detail := s!"Apply {hSub.name} to {hMem.name}."
            }

  -- 5. If we have an intersection hypothesis `hx : x ∈ A ∩ B`
  if let some (hInter, x, a, b) := findInterMemHyp hyps then
    if target == normFormula s!"{x} ∈ {a}" then
      out := out.push {
        id := "conclude-inter-left"
        label := s!"Conclude {x} ∈ {a} from intersection"
        english := s!"Hence {formatCanonicalMath s!"{x} ∈ {a}"}."
        leanPreview := s!"exact {hInter.name}.left"
        category := "conclude"
        detail := s!"Since {x} ∈ {a} ∩ {b}, {x} belongs to {a}."
      }
    if target == normFormula s!"{x} ∈ {b}" then
      out := out.push {
        id := "conclude-inter-right"
        label := s!"Conclude {x} ∈ {b} from intersection"
        english := s!"Hence {formatCanonicalMath s!"{x} ∈ {b}"}."
        leanPreview := s!"exact {hInter.name}.right"
        category := "conclude"
        detail := s!"Since {x} ∈ {a} ∩ {b}, {x} belongs to {b}."
      }
    if (findHypByType hyps s!"{x} ∈ {a} ∧ {x} ∈ {b}").isNone then
      out := out.push {
        id := "unfold-inter"
        label := s!"Unfold {x} ∈ {a} ∩ {b}"
        english := s!"By definition of intersection, {formatCanonicalMath s!"{x} ∈ {a} ∧ {x} ∈ {b}"}."
        leanPreview := s!"have {freshHypName "h" hyps} : {x} ∈ {a} ∧ {x} ∈ {b} := {hInter.name}"
        category := "derive"
        detail := "Rewrite intersection membership as a conjunction."
      }

  -- 6. If target is a disjunction `P ∨ Q`
  if let some (_, _) := splitTopBinary target "∨" then
    out := out.push {
      id := "choose-left", label := "Prove the left side", english := "Prove the left side.",
      leanPreview := "left", category := "structure", detail := "Focus on proving the left disjunct."
    }
    out := out.push {
      id := "choose-right", label := "Prove the right side", english := "Prove the right side.",
      leanPreview := "right", category := "structure", detail := "Focus on proving the right disjunct."
    }

  -- 7. Always offer honest gap placeholder at the end
  out := out.push {
    id := "gap-sorry"
    label := "Leave a proof gap (TODO)"
    english := "It remains to show this."
    leanPreview := "sorry"
    category := "gap"
    detail := "Mark this step as unfinished so you can come back to it later."
  }

  let q := prefixFilter.trimAscii.toString.toLower
  if q.isEmpty then return out
  else
    let filtered := out.filter fun s =>
      hasSubstr s.english.toLower q ||
      hasSubstr s.label.toLower q ||
      hasSubstr s.leanPreview.toLower q
    return if filtered.isEmpty then out else filtered

/-! ## Localized Source-Preserving Lean Splicing -/

/-- Computes the leading whitespace indentation of a line. -/
private def leadingIndent (line : String) : String :=
  String.ofList (line.toList.takeWhile (fun c => c == ' ' || c == '\t'))

/-- Strips a trailing `-- ...` line comment from a single Lean line. -/
private def stripLineComment (line : String) : String :=
  match line.splitOn "--" with
  | head :: _ => head.trimAscii.toString
  | [] => ""

/-- Detects whether `line` is a `sorry` placeholder, returning `(bulletPrefix?, bodyIndent)` when so.
For example, `"  · sorry"` returns `some (some "  · ", "    ")` and `"  sorry"` returns `some (none, "  ")`. -/
def detectSorryLine (line : String) : Option (Option String × String) :=
  let ind := leadingIndent line
  let code := stripLineComment line
  if code == "sorry" then
    some (none, if ind.isEmpty then "  " else ind)
  else if code.startsWith "·" then
    let rest := (code.drop 1).trimAscii.toString
    if rest == "sorry" then
      some (some (ind ++ "· "), ind ++ "  ")
    else none
  else if code.startsWith "." then
    let rest := (code.drop 1).trimAscii.toString
    if rest == "sorry" then
      some (some (ind ++ ". "), ind ++ "  ")
    else none
  else none

/-- Splices `tacticCode` into `leanSource` at 0-based `targetLine`, preserving all surrounding
lines, comments, bullet prefixes (`·`), and formatting. -/
def spliceLeanStep (leanSource : String) (targetLine : Nat) (endLine : Nat)
    (tacticCode : String) (mode : String := "insert") : String := Id.run do
  let lines := (leanSource.splitOn "\n").toArray
  if lines.isEmpty then return tacticCode
  let idx := min targetLine (lines.size - 1)
  let endIdx := max idx (min endLine (lines.size - 1))
  let curLine := lines[idx]!
  let ind := leadingIndent curLine
  let trimmed := stripLineComment curLine
  let bulletIndent :=
    if trimmed.startsWith "·" || trimmed.startsWith "." then ind ++ "  "
    else if ind.isEmpty then "  "
    else ind
  let indentWith (firstPrefix : String) (contIndent : String) : Array String :=
    let rawLines := (tacticCode.splitOn "\n").toArray
    rawLines.mapIdx fun i l =>
      if l.trimAscii.toString.isEmpty then ""
      else if i == 0 then firstPrefix ++ l
      else contIndent ++ l
  let before := lines.extract 0 idx
  let after := lines.extract (endIdx + 1) lines.size
  if mode == "delete" then
    return "\n".intercalate (before ++ after).toList
  else if mode == "replace" then
    let replacement :=
      if trimmed.startsWith "·" then indentWith (ind ++ "· ") (ind ++ "  ")
      else if trimmed.startsWith "." then indentWith (ind ++ ". ") (ind ++ "  ")
      else indentWith bulletIndent bulletIndent
    return "\n".intercalate (before ++ replacement ++ after).toList
  else
    -- Insert mode: if the target line is a `sorry` or `· sorry` line, replace `sorry` in place!
    match detectSorryLine curLine with
    | some (some bPrefix, bodyInd) =>
      let replacement := indentWith bPrefix bodyInd
      return "\n".intercalate (before ++ replacement ++ after).toList
    | some (none, bodyInd) =>
      let replacement := indentWith bodyInd bodyInd
      return "\n".intercalate (before ++ replacement ++ after).toList
    | none =>
      let inserted := indentWith bulletIndent bulletIndent
      let upto := lines.extract 0 (idx + 1)
      let rest := lines.extract (idx + 1) lines.size
      return "\n".intercalate (upto ++ inserted ++ rest).toList

end Distill.Bidirectional
