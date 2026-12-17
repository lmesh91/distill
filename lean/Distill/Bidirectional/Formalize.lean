import Distill.Bidirectional.Grammar
import Distill.Informalizer.Render

/-!
# General Goal-Directed English→Lean Formalization & Source-Preserving Splicing

Lowers parsed English proof steps into concrete Lean 4 tactics using a general,
goal-directed proof-term synthesizer over the live `GoalContext` (hypotheses, target,
and environment), rather than brittle theorem-specific special cases.

Key principles:
* **General proof-term synthesis (`findProofTerm`)**: handles direct hypotheses, reflexivity,
  recursive intersection/conjunction elimination (`.left`/`.right`, `∧`↔`∩`), subset modus ponens
  (`hSub x hMem`), recursive conjunction/intersection introduction (`⟨t1, t2⟩`), union/disjunction
  introduction (`Or.inl`/`Or.inr`), and general subset introduction (`fun x hx => ...`, covering
  reflexivity, transitivity, intersection/union monotonicity, etc.).
* **Multi-sentence & compound steps**: splits multi-sentence English inputs (`parseEnglishSteps`)
  and folds them sequentially over a simulated `GoalContext`, while preserving the user's exact
  English wording and recording expandable `detailSteps`.
* **Permission-first safety**: when `allowHoles = false`, Distill never silently inserts an
  unrequested `sorry` or emits unverified identifiers/tactics — instead it sets
  `needsPermission = true` with a clear prompt and explicit candidate options.
-/

namespace Distill.Bidirectional

open Lean Distill.Informalizer

/-! ## Context-Aware Suggestion Type -/

/-- One context-aware English proof step suggestion (used for permission-gated fallbacks). -/
structure EnglishSuggestion where
  id : String
  label : String
  english : String
  leanPreview : String
  category : String
  detail : String
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Full structured outcome of formalizing one English proof step. -/
structure FormalizeOutcome where
  intent : MathIntent
  /-- Human-readable formal detail steps shown when the user expands a step. -/
  detailSteps : Array String := #[]
  /-- True when Distill is asking the user's permission before modifying Lean (e.g. adding a
  `sorry` hole for an unproven claim, or suggesting a rephrasing it understands). -/
  needsPermission : Bool := false
  permissionPrompt? : Option String := none
  deriving Inhabited, Repr

/-! ## Parenthesis-Aware Formula Helpers -/

/-- Strips a single pair of outer parentheses only if the opening `(` at index 0 matches the
closing `)` at the very end of the string (so `(A ∩ B) ⊆ (B ∩ A)` is preserved intact). -/
private def stripOuterBalancedParens (s : String) : String := Id.run do
  let mut cur := s.trimAscii.toString
  for _ in [0:6] do
    let chars := cur.toList.toArray
    if chars.size < 2 || chars[0]! != '(' || chars[chars.size - 1]! != ')' then
      break
    let mut depth : Int := 0
    let mut wrapsAll := true
    for i in [0:chars.size] do
      let c := chars[i]!
      if c == '(' then depth := depth + 1
      else if c == ')' then depth := depth - 1
      if depth == 0 && i + 1 < chars.size then
        wrapsAll := false
        break
    if wrapsAll && depth == 0 then
      cur := ((cur.drop 1).dropEnd 1).trimAscii.toString
    else
      break
  return cur

/-- Normalizes whitespace and balanced outer parens for lightweight formula comparison. -/
private def normFormula (s : String) : String :=
  stripOuterBalancedParens (normalizeMathExpr s)

/-- Splits a binary relation/operator `lhs op rhs` at a top-level (bracket-depth-0) occurrence of
`op`, stripping balanced outer parens first. Uses the last top-level occurrence for left-associative
set operators (`∩`, `∪`) and the first top-level occurrence otherwise. -/
private def splitTopBinary (s op : String) : Option (String × String) := Id.run do
  let cur := stripOuterBalancedParens s
  let chars := cur.toList.toArray
  let opChars := op.toList.toArray
  if opChars.isEmpty || chars.size < opChars.size + 2 then return none
  let preferLast := op == "∩" || op == "∪"
  let mut depth : Int := 0
  let mut matchIdx? : Option Nat := none
  let limit := chars.size - opChars.size + 1
  for i in [0:limit] do
    let c := chars[i]!
    if c == '(' || c == '[' || c == '{' || c == '⟨' then
      depth := depth + 1
    else if c == ')' || c == ']' || c == '}' || c == '⟩' then
      depth := depth - 1
    else if depth == 0 then
      let mut ok := true
      for j in [0:opChars.size] do
        if chars[i + j]! != opChars[j]! then
          ok := false
          break
      if ok then
        matchIdx? := some i
        if !preferLast then break
  match matchIdx? with
  | none => return none
  | some idx =>
    let lhs := (String.ofList (chars.extract 0 idx).toList).trimAscii.toString
    let rhs := (String.ofList (chars.extract (idx + opChars.size) chars.size).toList).trimAscii.toString
    if lhs.isEmpty || rhs.isEmpty then return none
    return some (lhs, rhs)

/-! ## Helper matchers over `GoalContext` -/

/-- Picks a fresh local hypothesis name not already present in `hyps`. -/
private def freshHypName (base : String) (hyps : Array HypContext) : String := Id.run do
  let used := hyps.map (·.name)
  if !used.contains base then return base
  for idx in [1:20] do
    let cand := s!"{base}{idx}"
    if !used.contains cand then return cand
  return base ++ "'"

private def isValidLeanIdent (s : String) : Bool :=
  let t := s.trimAscii.toString
  match t.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || c == '_') &&
    cs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.' || ch == '\'')

private def hasTheoremInEnv (env? : Option Environment) (shortName : Name) : Bool :=
  match env? with
  | some env => env.contains shortName
  | none => false

/-- Resolves a reason string (Lean name or `distill_citation` English phrase) to a theorem name if known. -/
private def resolveCitationName? (reason : String) (concepts : Array ConceptSpec) : Option String :=
  let rLow := reason.trimAscii.toString.toLower
  concepts.findSome? fun c =>
    match c.citation? with
    | some cit =>
      if !cit.isEmpty && (cit.toLower == rLow || hasSubstr rLow cit.toLower) then
        some (c.decl.getString!)
      else none
    | none => none

/-- Finds a hypothesis whose normalized Lean type equals `prop`. -/
private def findHypByType (hyps : Array HypContext) (prop : String) : Option HypContext :=
  let target := normFormula prop
  hyps.find? fun h => h.isProp && normFormula h.leanType == target

/-- Finds a hypothesis of the form `x ∈ A ∩ B` or `x ∈ A ∧ x ∈ B` and returns `(hyp, x, A, B)`. -/
private def findInterMemHyp (hyps : Array HypContext) : Option (HypContext × String × String × String) := Id.run do
  for h in hyps do
    if !h.isProp then continue
    let t := normFormula h.leanType
    if let some (x, rhs) := splitTopBinary t "∈" then
      if let some (a, b) := splitTopBinary rhs "∩" then
        return some (h, x, a, b)
    if let some (p, q) := splitTopBinary t "∧" then
      if let (some (x1, a), some (x2, b)) := (splitTopBinary p "∈", splitTopBinary q "∈") then
        if x1 == x2 then
          return some (h, x1, a, b)
  return none

/-- Finds a disjunction/union hypothesis (`x ∈ A ∪ B` or `P ∨ Q`) matching an optional name or formula. -/
private def findDisjHyp (hyps : Array HypContext) (hint : String := "") : Option HypContext := Id.run do
  let hTrim := hint.trimAscii.toString
  if !hTrim.isEmpty then
    if let some exact := hyps.find? (·.name == hTrim) then
      return some exact
    let hNorm := normFormula hTrim
    if let some byType := hyps.find? (fun h => h.isProp && normFormula h.leanType == hNorm) then
      return some byType
  for h in hyps do
    if !h.isProp then continue
    let t := normFormula h.leanType
    if hasSubstr t "∪" || hasSubstr t "∨" then
      return some h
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

/-- Checks whether a Lean target string accepts a `intro` binder (subset, forall, implication, or negation). -/
private def targetAcceptsIntro (target : String) : Bool :=
  target.isEmpty ||
  (splitTopBinary target "⊆").isSome ||
  hasSubstr target "→" ||
  hasSubstr target "∀" ||
  target.startsWith "¬" ||
  hasSubstr target "∉"

/-- Checks whether a Lean target is a negation (`¬ P` or `x ∉ S`) taking a single hypothesis binder. -/
private def targetIsNegation (target : String) : Bool :=
  target.startsWith "¬" || hasSubstr target "∉"

/-- Recursively projects `.left` / `.right` out of an intersection or conjunction hypothesis
(handling arbitrary nesting like `(A ∩ B) ∩ C` and `x ∈ A ∧ x ∈ B ↔ x ∈ A ∩ B`). -/
private def projectConjTerm (term : String) (ty : String) (want : String) : Nat → Option (String × String)
  | 0 => none
  | depth + 1 => Id.run do
    let t := normFormula ty
    if t == want then
      return some (term, s!"From {term}")
    -- `x ∈ A ∩ B`
    if let some (x, rhs) := splitTopBinary t "∈" then
      if let some (a, b) := splitTopBinary rhs "∩" then
        if want == normFormula s!"{x} ∈ {a} ∧ {x} ∈ {b}" then
          return some (term, s!"By definition of intersection ({term})")
        if let some (tL, _) := projectConjTerm s!"{term}.left" s!"{x} ∈ {a}" want depth then
          return some (tL, s!"By definition of intersection ({tL})")
        if let some (tR, _) := projectConjTerm s!"{term}.right" s!"{x} ∈ {b}" want depth then
          return some (tR, s!"By definition of intersection ({tR})")
    -- `P ∧ Q`
    if let some (p, q) := splitTopBinary t "∧" then
      if let (some (x1, a), some (x2, b)) := (splitTopBinary p "∈", splitTopBinary q "∈") then
        if normFormula x1 == normFormula x2 && want == normFormula s!"{x1} ∈ {a} ∩ {b}" then
          return some (term, s!"By definition of intersection ({term})")
      if let some (tL, _) := projectConjTerm s!"{term}.left" p want depth then
        return some (tL, s!"Left part of conjunction ({tL})")
      if let some (tR, _) := projectConjTerm s!"{term}.right" q want depth then
        return some (tR, s!"Right part of conjunction ({tR})")
    return none

/-! ## General Recursive Proof-Term Synthesizer (`findProofTerm`) -/

/-- Recursively synthesizes a valid Lean proof term `(leanTerm, humanExplanation)` for `wantProp`
from `hyps` using general propositional and set-theory rules (direct hyp, `rfl`, recursive
intersection/conjunction elimination, subset modus ponens, recursive ∧/∩ introduction,
∨/∪ introduction, and general subset introduction `fun x hx => ...`). -/
def findProofTerm (hyps : Array HypContext) (wantProp : String)
    (env? : Option Environment := none) (reason? : Option String := none)
    (concepts : Array ConceptSpec := #[]) : Nat → Option (String × String)
  | 0 => none
  | fuel + 1 => Id.run do
    let w := normFormula wantProp
    if w.isEmpty then return none

    -- 1. Reflexivity (`A = A`)
    if let some (lhs, rhs) := splitTopBinary w "=" then
      if normFormula lhs == normFormula rhs then
        return some ("rfl", "By reflexivity")

    -- 2. Explicit theorem citation or hypothesis name in `reason?` (always verified against `w`!)
    if let some rRaw := reason? then
      let rResolved := (resolveCitationName? rRaw concepts).getD rRaw
      let rLow := rResolved.toLower
      if let some h := hyps.find? (·.name == rResolved) then
        if normFormula h.leanType == w then
          return some (h.name, s!"Directly from hypothesis {h.name}")
      if hasSubstr rLow "subset_inter" then
        if let some (h1, h2) := findSubsetInterPair hyps w then
          if hasTheoremInEnv env? `subset_inter then
            return some (s!"subset_inter {h1.name} {h2.name}", s!"By subset_inter ({h1.name}, {h2.name})")
          return some (s!"fun x hx => ⟨{h1.name} x hx, {h2.name} x hx⟩", s!"By subset_inter ({h1.name}, {h2.name})")
      if hasSubstr rLow "inter_subset_left" then
        if let some (lhs, rhs) := splitTopBinary w "⊆" then
          if let some (a, b) := splitTopBinary lhs "∩" then
            if normFormula rhs == normFormula a then
              if hasTheoremInEnv env? `inter_subset_left then
                return some (s!"inter_subset_left {a} {b}", "By inter_subset_left")
              return some ("fun _ hx => hx.left", "By inter_subset_left")
      if hasSubstr rLow "inter_subset_right" then
        if let some (lhs, rhs) := splitTopBinary w "⊆" then
          if let some (a, b) := splitTopBinary lhs "∩" then
            if normFormula rhs == normFormula b then
              if hasTheoremInEnv env? `inter_subset_right then
                return some (s!"inter_subset_right {a} {b}", "By inter_subset_right")
              return some ("fun _ hx => hx.right", "By inter_subset_right")
      if hasSubstr rLow "inter_subset_inter_comm" then
        if let some (lhs, rhs) := splitTopBinary w "⊆" then
          if let (some (a1, b1), some (b2, a2)) := (splitTopBinary lhs "∩", splitTopBinary rhs "∩") then
            if normFormula a1 == normFormula a2 && normFormula b1 == normFormula b2 then
              if hasTheoremInEnv env? `inter_subset_inter_comm then
                return some (s!"inter_subset_inter_comm {a1} {b1}", "By inter_subset_inter_comm")
              return some ("fun _ hx => ⟨hx.right, hx.left⟩", "By inter_subset_inter_comm")
      if hasSubstr rLow "subset_rfl" then
        if let some (a, b) := splitTopBinary w "⊆" then
          if normFormula a == normFormula b then
            if hasTheoremInEnv env? `subset_rfl then
              return some (s!"subset_rfl {a}", "By reflexivity of subset")
            return some ("fun _ hx => hx", "By reflexivity of subset")

    -- 3. Direct hypothesis match
    if let some h := findHypByType hyps w then
      return some (h.name, s!"From hypothesis {h.name}")

    -- 4. Recursive elimination of intersection / conjunction hypotheses (`h.left`, `h.right`, `h.left.right`, `h`)
    for h in hyps do
      if !h.isProp then continue
      if let some res := projectConjTerm h.name h.leanType w 4 then
        return some res

    -- 5. Subset modus ponens: `hSub : C ⊆ A` and derivable `x ∈ C` → `hSub x <term>`
    if let some (x, wantSet) := splitTopBinary w "∈" then
      for hSub in hyps do
        if !hSub.isProp then continue
        if let some (lhs, rhs) := splitTopBinary (normFormula hSub.leanType) "⊆" then
          if normFormula rhs == normFormula wantSet && normFormula lhs != normFormula wantSet then
            if let some (tMem, _) := findProofTerm hyps s!"{x} ∈ {lhs}" env? none concepts fuel then
              let arg := if tMem.contains ' ' then s!"({tMem})" else tMem
              return some (s!"{hSub.name} {x} {arg}", s!"By definition of subset ({hSub.name})")

    -- 6. Recursive intersection / conjunction introduction: `x ∈ A ∩ B` or `P ∧ Q` → `⟨t1, t2⟩`
    if let some (x, rhs) := splitTopBinary w "∈" then
      if let some (a, b) := splitTopBinary rhs "∩" then
        if let (some (t1, _), some (t2, _)) := (
          findProofTerm hyps s!"{x} ∈ {a}" env? none concepts fuel,
          findProofTerm hyps s!"{x} ∈ {b}" env? none concepts fuel
        ) then
          return some (s!"⟨{t1}, {t2}⟩", s!"By definition of intersection (combining {x} ∈ {a} and {x} ∈ {b})")
    if let some (p, q) := splitTopBinary w "∧" then
      if let (some (t1, _), some (t2, _)) := (
        findProofTerm hyps p env? none concepts fuel,
        findProofTerm hyps q env? none concepts fuel
      ) then
        return some (s!"⟨{t1}, {t2}⟩", s!"Combining both facts")

    -- 7. Recursive union / disjunction introduction: `x ∈ A ∪ B` or `P ∨ Q` → `Or.inl t` / `Or.inr t`
    if let some (x, rhs) := splitTopBinary w "∈" then
      if let some (a, b) := splitTopBinary rhs "∪" then
        if let some (t1, _) := findProofTerm hyps s!"{x} ∈ {a}" env? none concepts fuel then
          let arg := if t1.contains ' ' then s!"({t1})" else t1
          return some (s!"Or.inl {arg}", s!"By definition of union (since {x} ∈ {a})")
        if let some (t2, _) := findProofTerm hyps s!"{x} ∈ {b}" env? none concepts fuel then
          let arg := if t2.contains ' ' then s!"({t2})" else t2
          return some (s!"Or.inr {arg}", s!"By definition of union (since {x} ∈ {b})")
    if let some (p, q) := splitTopBinary w "∨" then
      if let some (t1, _) := findProofTerm hyps p env? none concepts fuel then
        let arg := if t1.contains ' ' then s!"({t1})" else t1
        return some (s!"Or.inl {arg}", s!"Left disjunct holds")
      if let some (t2, _) := findProofTerm hyps q env? none concepts fuel then
        let arg := if t2.contains ' ' then s!"({t2})" else t2
        return some (s!"Or.inr {arg}", s!"Right disjunct holds")

    -- 8. Subset-level combinators + general subset introduction (`fun x hx => ...`)
    if let some (lhs, rhs) := splitTopBinary w "⊆" then
      -- Prefer concise in-scope named lemmas when available
      if normFormula lhs == normFormula rhs then
        if hasTheoremInEnv env? `subset_rfl then
          return some (s!"subset_rfl {lhs}", "By reflexivity of subset")
        return some ("fun _ hx => hx", "Every element of a set belongs to itself")
      if let some (a, b) := splitTopBinary lhs "∩" then
        if normFormula rhs == normFormula a && hasTheoremInEnv env? `inter_subset_left then
          return some (s!"inter_subset_left {a} {b}", "By inter_subset_left")
        if normFormula rhs == normFormula b && hasTheoremInEnv env? `inter_subset_right then
          return some (s!"inter_subset_right {a} {b}", "By inter_subset_right")
      if let some (h1, h2) := findSubsetInterPair hyps w then
        if hasTheoremInEnv env? `subset_inter then
          return some (s!"subset_inter {h1.name} {h2.name}", s!"By subset_inter ({h1.name}, {h2.name})")
      if let (some (a1, b1), some (b2, a2)) := (splitTopBinary lhs "∩", splitTopBinary rhs "∩") then
        if normFormula a1 == normFormula a2 && normFormula b1 == normFormula b2 &&
           hasTheoremInEnv env? `inter_subset_inter_comm then
          return some (s!"inter_subset_inter_comm {a1} {b1}", "By inter_subset_inter_comm")
      -- General fallback: unfold `lhs ⊆ rhs` by introducing a fresh arbitrary element `x ∈ lhs`
      -- and recursively proving `x ∈ rhs`! Automatically handles subset transitivity, union
      -- inclusions (`A ⊆ A ∪ B`), nested intersections (`(A ∩ B) ∩ C ⊆ A`), etc.
      if fuel > 0 then
        let xVar := freshHypName "x" hyps
        let hName := freshHypName s!"h{xVar}" hyps
        let xHyp : HypContext := { name := xVar, leanType := "α", english := .plain xVar, isProp := false }
        let memHyp : HypContext := { name := hName, leanType := s!"{xVar} ∈ {lhs}", english := .plain s!"{xVar} ∈ {lhs}", isProp := true }
        let hyps' := hyps.push xHyp |>.push memHyp
        if let some (body, expl) := findProofTerm hyps' s!"{xVar} ∈ {rhs}" env? none concepts fuel then
          return some (s!"fun {xVar} {hName} => {body}", expl)

    return none

/-! ## Context-Aware Suggestions (used for permission-gated fallbacks) -/

/-- Generates ranked, context-aware English proof step suggestions tailored to the live
`GoalContext`. -/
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
      detail := "Show two sets are equal by proving both inclusions." }
  ]

  let hyps := g.hypotheses
  let target := normFormula g.targetLean

  -- 1. If target is directly provable via `findProofTerm`
  if let some (term, expl) := findProofTerm hyps target env? none #[] 4 then
    let code := if term == "rfl" then "rfl" else s!"exact {term}"
    out := out.push {
      id := "conclude-direct"
      label := s!"Conclude {target}"
      english := s!"Hence {formatCanonicalMath target}."
      leanPreview := code
      category := "conclude"
      detail := expl
    }

  -- 2. If target is `A ⊆ B`
  if let some (lhs, rhs) := splitTopBinary target "⊆" then
    out := out.push {
      id := "intro-subset"
      label := s!"Take an arbitrary element of {lhs}"
      english := s!"Let $x \\in {lhs}$."
      leanPreview := s!"intro x {freshHypName "hx" hyps}"
      category := "introduce"
      detail := s!"Unfold {lhs} ⊆ {rhs} by taking an arbitrary element x ∈ {lhs}."
    }

  -- 3. If target is `A = B`
  if let some (lhs, rhs) := splitTopBinary target "=" then
    if lhs != rhs then
      out := out.push {
        id := "apply-ext"
        label := "Apply extensionality for sets"
        english := "By extensionality for sets."
        leanPreview := "ext"
        category := "structure"
        detail := s!"Show {lhs} ⊆ {rhs} and {rhs} ⊆ {lhs}."
      }

  -- 4. If target is `x ∈ A ∩ B` and one side can be derived
  if let some (x, rhs) := splitTopBinary target "∈" then
    if let some (a, b) := splitTopBinary rhs "∩" then
      if (findHypByType hyps s!"{x} ∈ {a}").isNone then
        if let some (t1, expl) := findProofTerm hyps s!"{x} ∈ {a}" env? none #[] 3 then
          out := out.push {
            id := "derive-left-mem"
            label := s!"Derive {x} ∈ {a}"
            english := s!"Then {formatCanonicalMath s!"{x} ∈ {a}"}."
            leanPreview := s!"have {freshHypName "ha" hyps} : {x} ∈ {a} := {t1}"
            category := "derive"
            detail := expl
          }
      if (findHypByType hyps s!"{x} ∈ {b}").isNone then
        if let some (t2, expl) := findProofTerm hyps s!"{x} ∈ {b}" env? none #[] 3 then
          out := out.push {
            id := "derive-right-mem"
            label := s!"Derive {x} ∈ {b}"
            english := s!"Then {formatCanonicalMath s!"{x} ∈ {b}"}."
            leanPreview := s!"have {freshHypName "hb" hyps} : {x} ∈ {b} := {t2}"
            category := "derive"
            detail := expl
          }

  -- 5. Disjunction hypothesis → case split
  if let some hDisj := findDisjHyp hyps then
    out := out.push {
      id := s!"cases-{hDisj.name}"
      label := s!"Case analysis on {hDisj.name}"
      english := s!"By cases on `{hDisj.name}`."
      leanPreview := s!"cases {hDisj.name}"
      category := "structure"
      detail := s!"Split into cases for {hDisj.leanType}."
    }

  let q := prefixFilter.trimAscii.toString.toLower
  if q.isEmpty then return out
  else
    let filtered := out.filter fun s =>
      hasSubstr s.english.toLower q ||
      hasSubstr s.label.toLower q ||
      hasSubstr s.leanPreview.toLower q
    return if filtered.isEmpty then out else filtered

/-! ## Simulated Goal Progression for Multi-Sentence English Steps -/

/-- Updates a simulated `GoalContext` after applying a single tactic block (`intro`, `have`,
`exact`, `rfl`, `left`, `right`) so subsequent sentences in the same paragraph see the newly
introduced variables and hypotheses. -/
private def simulateGoalAfterCode (goal? : Option GoalContext) (code : String) : Option GoalContext := Id.run do
  let some g := goal? | return none
  let mut hyps := g.hypotheses
  let mut target := normFormula g.targetLean
  for rawLine in code.splitOn "\n" do
    let l := rawLine.trimAscii.toString
    if l.isEmpty || l == "sorry" then continue
    if l.startsWith "intro " then
      let parts := ((l.drop 6).trimAscii.toString.splitOn " ").filter (!·.isEmpty)
      match parts with
      | [xVar, hName] =>
        if let some (lhs, rhs) := splitTopBinary target "⊆" then
          hyps := hyps.push { name := xVar, leanType := "α", english := .plain xVar, isProp := false }
          hyps := hyps.push { name := hName, leanType := s!"{xVar} ∈ {lhs}", english := .plain s!"{xVar} ∈ {lhs}", isProp := true }
          target := s!"{xVar} ∈ {rhs}"
      | [hName] =>
        if let some (lhs, rhs) := splitTopBinary target "→" then
          hyps := hyps.push { name := hName, leanType := lhs, english := .plain lhs, isProp := true }
          target := rhs
        else if let some (xVar, s) := splitTopBinary target "∉" then
          hyps := hyps.push { name := hName, leanType := s!"{xVar} ∈ {s}", english := .plain s!"{xVar} ∈ {s}", isProp := true }
          target := "False"
        else if target.startsWith "¬" then
          let inner := (target.drop 1).trimAscii.toString
          hyps := hyps.push { name := hName, leanType := inner, english := .plain inner, isProp := true }
          target := "False"
      | _ => pure ()
    else if l.startsWith "have " then
      let rest := (l.drop 5).trimAscii.toString
      match rest.splitOn ":" with
      | hPart :: rhsParts =>
        let hName := hPart.trimAscii.toString
        let rhsAll := ":".intercalate rhsParts
        let propStr := match rhsAll.splitOn ":=" with
          | p :: _ => normFormula p
          | [] => normFormula rhsAll
        if !hName.isEmpty && !propStr.isEmpty then
          hyps := hyps.push { name := hName, leanType := propStr, english := .plain propStr, isProp := true }
      | _ => pure ()
    else if l == "left" then
      if let some (x, rhs) := splitTopBinary target "∈" then
        if let some (a, _) := splitTopBinary rhs "∪" then
          target := s!"{x} ∈ {a}"
      else if let some (p, _) := splitTopBinary target "∨" then
        target := p
    else if l == "right" then
      if let some (x, rhs) := splitTopBinary target "∈" then
        if let some (_, b) := splitTopBinary rhs "∪" then
          target := s!"{x} ∈ {b}"
      else if let some (_, q) := splitTopBinary target "∨" then
        target := q
  return some { g with hypotheses := hyps, targetLean := target }

/-! ## Lowering `ParsedStep` → `FormalizeOutcome` (Permission-First) -/

/-- Formalizes a single parsed English step in the live `GoalContext`. -/
private def formalizeSingleParsedStep (surface : String) (parsed : ParsedStep)
    (goal? : Option GoalContext) (nodeId : NodeId := { id := 0 })
    (selectedCandidateId? : Option String := none)
    (concepts : Array ConceptSpec := #[]) (env? : Option Environment := none)
    (allowHoles : Bool := false) : FormalizeOutcome := Id.run do
  let hyps := goal?.map (·.hypotheses) |>.getD #[]
  let target := goal?.map (fun g => normFormula g.targetLean) |>.getD ""

  let mkElaborated (code label expl : String) (details : Array String := #[])
      (isSorry : Bool := false) : FormalizeOutcome :=
    let cand : SemanticInterpretation := {
      id := "primary", label, leanCode := code, explanation := expl
    }
    {
      intent := {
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
      detailSteps := if details.isEmpty then #[expl] else details
      needsPermission := false
      permissionPrompt? := none
    }

  let mkPermissionRequest (prompt : String) (cands : Array SemanticInterpretation) : FormalizeOutcome :=
    if let some selId := selectedCandidateId? then
      if let some chosen := cands.find? (·.id == selId) then
        {
          intent := {
            nodeId, surface
            candidates := cands
            selected? := some chosen
            elaboration := .elaborated chosen.leanCode
            status := {
              origin := .userAuthored
              interpretation := .confirmed
              verification := if hasSubstr chosen.leanCode "sorry" then .partialProof else .unverified
              correspondence := .verified
            }
          }
          detailSteps := #[chosen.explanation]
          needsPermission := false
          permissionPrompt? := none
        }
      else
        {
          intent := { nodeId, surface, candidates := cands, elaboration := .ambiguous, status := {} }
          needsPermission := true
          permissionPrompt? := some prompt
        }
    else
      {
        intent := { nodeId, surface, candidates := cands, elaboration := .ambiguous, status := {} }
        needsPermission := true
        permissionPrompt? := some prompt
      }

  match parsed with
  | .ambiguous cands =>
    return mkPermissionRequest "This step has multiple valid interpretations. Which one did you mean?" cands

  | .unknown _ =>
    let sugs := suggestEnglishSteps goal? "" env?
    let cands : Array SemanticInterpretation := (sugs.extract 0 3).map fun s => {
      id := s.id
      label := s.english
      leanCode := s.leanPreview
      explanation := s.detail
    }
    return mkPermissionRequest
      "I couldn't interpret that phrasing directly. Did you mean one of these, or would you like to reword it?"
      cands

  | .gap _ =>
    return mkElaborated "sorry" "Proof gap (sorry)" "Leaves this goal open to be proved later"
      #["Inserted an explicit proof hole (sorry)"] (isSorry := true)

  | .extensionality =>
    if !target.isEmpty && (splitTopBinary target "=").isNone then
      let sugs := suggestEnglishSteps goal? "" env?
      let cands := (sugs.extract 0 3).map fun s => {
        id := s.id, label := s.english, leanCode := s.leanPreview, explanation := s.detail
      }
      return mkPermissionRequest
        s!"Extensionality applies to an equality goal, but the current goal is `{target}`."
        cands
    let code := if hasSubstr target "=" then "ext\n· sorry\n· sorry" else "ext"
    return mkElaborated code "Apply set extensionality"
      "Applied set extensionality to prove both inclusions"
      #["Applied set extensionality (`ext`), splitting equality into both subset inclusions"]

  | .splitConj =>
    let isConjTarget :=
      target.isEmpty ||
      (splitTopBinary target "∧").isSome ||
      (match splitTopBinary target "∈" with
       | some (_, rhs) => (splitTopBinary rhs "∩").isSome
       | none => false)
    if !isConjTarget then
      let sugs := suggestEnglishSteps goal? "" env?
      let cands := (sugs.extract 0 3).map fun s => {
        id := s.id, label := s.english, leanCode := s.leanPreview, explanation := s.detail
      }
      return mkPermissionRequest
        s!"Splitting a conjunction applies to `P ∧ Q` or `x ∈ A ∩ B`, but the current goal is `{target}`."
        cands
    let code := if hasSubstr target "∧" || hasSubstr target "∩" then "constructor\n· sorry\n· sorry" else "constructor"
    return mkElaborated code "Split conjunction" "Splits P ∧ Q into separate subgoals for P and Q"

  | .chooseSide isLeft =>
    let isDisjTarget :=
      target.isEmpty ||
      (splitTopBinary target "∨").isSome ||
      (match splitTopBinary target "∈" with
       | some (_, rhs) => (splitTopBinary rhs "∪").isSome
       | none => false)
    if !isDisjTarget then
      let sugs := suggestEnglishSteps goal? "" env?
      let cands := (sugs.extract 0 3).map fun s => {
        id := s.id, label := s.english, leanCode := s.leanPreview, explanation := s.detail
      }
      return mkPermissionRequest
        s!"Choosing the {if isLeft then "left" else "right"} side applies to a disjunction/union goal, but the current goal is `{target}`."
        cands
    if isLeft then
      return mkElaborated "left" "Prove left disjunct" "Selected the left side of the disjunction"
    else
      return mkElaborated "right" "Prove right disjunct" "Selected the right side of the disjunction"

  | .caseSplit hypOrProp =>
    match findDisjHyp hyps hypOrProp with
    | some h =>
      let hL := freshHypName "h1" hyps
      let hR := freshHypName "h2" hyps
      let code := s!"cases {h.name} with\n| inl {hL} => sorry\n| inr {hR} => sorry"
      return mkElaborated code s!"Case analysis on {h.name}"
        s!"Split into two cases on {h.name} ({h.leanType})"
        #[s!"Performed case analysis on {h.name} ({h.leanType})"]
    | none =>
      return mkPermissionRequest
        s!"I couldn't find a disjunction hypothesis matching '{hypOrProp}' to split on."
        #[]

  | .introElement vars setExpr? =>
    if !targetAcceptsIntro target then
      let sugs := suggestEnglishSteps goal? "" env?
      let cands := (sugs.extract 0 3).map fun s => {
        id := s.id, label := s.english, leanCode := s.leanPreview, explanation := s.detail
      }
      return mkPermissionRequest
        s!"The current goal (`{target}`) does not expect introducing an element. Did you mean one of these?"
        cands
    let vList := " ".intercalate vars.toList
    match setExpr? with
    | some setE =>
      let firstVar := vars[0]?.getD "x"
      -- If target is a negation (`x ∉ A` / `¬ P`) and `firstVar` is already in scope,
      -- only a single hypothesis binder `intro hx` is needed!
      if targetIsNegation target && hyps.any (·.name == firstVar) then
        let hName := freshHypName s!"h{firstVar}" hyps
        return mkElaborated s!"intro {hName}"
          s!"Assume {firstVar} ∈ {setE}"
          s!"Assumed {firstVar} ∈ {setE} as {hName} to derive a contradiction"
          #[s!"Assumed `{hName} : {firstVar} ∈ {setE}` (`intro {hName}`)"]
      let hName := freshHypName s!"h{firstVar}" hyps
      return mkElaborated s!"intro {vList} {hName}"
        s!"Introduce {vList} ∈ {setE}"
        s!"Unfolded the subset definition and introduced {vList} with {hName} : {firstVar} ∈ {setE}"
        #[s!"Unfolded subset definition (`intro {vList} {hName}`)"]
    | none =>
      return mkElaborated s!"intro {vList}"
        s!"Introduce {vList}"
        s!"Introduced arbitrary {vList}"

  | .assumeProp propStr name? =>
    if !targetAcceptsIntro target then
      let sugs := suggestEnglishSteps goal? "" env?
      let cands := (sugs.extract 0 3).map fun s => {
        id := s.id, label := s.english, leanCode := s.leanPreview, explanation := s.detail
      }
      return mkPermissionRequest
        s!"The current goal (`{target}`) is not an implication or subset, so I cannot introduce an assumption directly."
        cands
    -- If target is a subset `lhs ⊆ rhs` (takes 2 binders: element + membership), extract the
    -- element variable from `propStr` (e.g. `"Assume x ∈ A ∧ x ∈ B"` → `intro x hx`)!
    if let some (lhs, _) := splitTopBinary target "⊆" then
      let pNorm := normFormula propStr
      let elemVar? : Option String :=
        match splitTopBinary pNorm "∈" with
        | some (x, _) => if isValidLeanIdent x then some x else none
        | none =>
          match splitTopBinary pNorm "∧" with
          | some (p1, _) =>
            match splitTopBinary p1 "∈" with
            | some (x, _) => if isValidLeanIdent x then some x else none
            | none => none
          | none => none
      let xVar := elemVar?.getD (freshHypName "x" hyps)
      let hName := name?.getD (freshHypName s!"h{xVar}" hyps)
      return mkElaborated s!"intro {xVar} {hName}"
        s!"Introduce {xVar} ∈ {lhs}"
        s!"Unfolded subset definition, introducing {xVar} with {hName} : {xVar} ∈ {lhs}"
        #[s!"Unfolded subset definition (`intro {xVar} {hName}`)"]
    let hName := name?.getD (freshHypName "h" hyps)
    return mkElaborated s!"intro {hName}"
      s!"Assume hypothesis {hName}"
      "Introduced the premise of an implication as a local hypothesis"

  | .ifThen ant cons conc? =>
    -- General handler for `"If x ∈ S, then Q."` (optionally `", so S ⊆ T."`)
    let antNorm := normFormula ant
    let consNorm := normFormula cons
    if !targetAcceptsIntro target then
      let sugs := suggestEnglishSteps goal? "" env?
      let cands := (sugs.extract 0 3).map fun s => {
        id := s.id, label := s.english, leanCode := s.leanPreview, explanation := s.detail
      }
      return mkPermissionRequest
        s!"The current goal (`{target}`) does not expect an implication/subset introduction."
        cands
    -- 1. Extract introduced variable & membership hypothesis from antecedent `x ∈ S`
    let (introCode, introDetail, hyps', subTarget) : String × String × Array HypContext × String :=
      match splitTopBinary antNorm "∈" with
      | some (xVar, setS) =>
        let hName := freshHypName s!"h{xVar}" hyps
        let xHyp : HypContext := { name := xVar, leanType := "α", english := .plain xVar, isProp := false }
        let memHyp : HypContext := { name := hName, leanType := s!"{xVar} ∈ {setS}", english := .plain s!"{xVar} ∈ {setS}", isProp := true }
        let nextTarget := match splitTopBinary target "⊆" with
          | some (_, rhsT) => s!"{xVar} ∈ {rhsT}"
          | none => target
        (s!"intro {xVar} {hName}",
         s!"Unfolded subset definition, taking arbitrary {xVar} with {hName} : {xVar} ∈ {setS}",
         hyps.push xHyp |>.push memHyp,
         nextTarget)
      | none =>
        let hName := freshHypName "h" hyps
        let pHyp : HypContext := { name := hName, leanType := antNorm, english := .plain antNorm, isProp := true }
        (s!"intro {hName}",
         s!"Assumed {antNorm} as hypothesis {hName}",
         hyps.push pHyp,
         target)
    -- 2. Try to derive `consNorm` in the extended context `hyps'`!
    match findProofTerm hyps' consNorm env? none concepts 4 with
    | some (term, expl) =>
      -- If the user also included a concluding clause (e.g. ", so A ∩ B ⊆ A"), check whether
      -- `consNorm` matches `subTarget` OR directly proves `subTarget` (e.g. `x ∈ A ∧ x ∈ B` ⊢ `x ∈ A ∩ B`)!
      if conc?.isSome then
        if normFormula consNorm == normFormula subTarget then
          let code := s!"{introCode}\nexact {term}"
          return mkElaborated code "Prove implication directly"
            s!"{introDetail}; {expl}"
            #[introDetail, expl]
        let hClaim := freshHypName "h" hyps'
        let hypsWithClaim := hyps'.push { name := hClaim, leanType := consNorm, english := .plain consNorm, isProp := true }
        if let some (closeTerm, closeExpl) := findProofTerm hypsWithClaim subTarget env? none concepts 4 then
          let code := s!"{introCode}\nhave {hClaim} : {consNorm} := {term}\nexact {closeTerm}"
          return mkElaborated code "Prove implication and conclude"
            s!"{introDetail}; {expl}; {closeExpl}"
            #[introDetail, s!"{expl} (`have {hClaim} : {consNorm} := {term}`)", closeExpl]
      -- Otherwise emit `intro` + `have h : consNorm := term` + `sorry` so the proof stays open
      -- for the user's next sentence (e.g. "Therefore A ∩ B ⊆ A because x was arbitrary.").
      let hClaim := freshHypName "h" hyps'
      let code := s!"{introCode}\nhave {hClaim} : {consNorm} := {term}\nsorry"
      return mkElaborated code s!"Introduce and derive {consNorm}"
        s!"{introDetail}; {expl}"
        #[introDetail, s!"{expl} (`have {hClaim} : {consNorm} := {term}`)"]
    | none =>
      -- Couldn't justify `consNorm` automatically: ask permission before adding a `sorry` hole!
      let hClaim := freshHypName "h" hyps'
      let holeCode := s!"{introCode}\nhave {hClaim} : {consNorm} := by\n  sorry\nsorry"
      if allowHoles then
        return mkElaborated holeCode s!"Introduce and claim {consNorm} (with hole)"
          s!"{introDetail}; left proof hole for {consNorm}"
          #[introDetail, s!"Added proof hole (`sorry`) for {consNorm}"] (isSorry := true)
      else
        return mkPermissionRequest
          s!"I understood introducing {antNorm}, but couldn't automatically prove {consNorm}. Add a proof hole (sorry) for it?"
          #[
            { id := "allow-hole", label := s!"Add with proof hole for {consNorm}",
              leanCode := holeCode,
              explanation := s!"Introduces {antNorm} and opens a subgoal (`sorry`) to prove {consNorm}" },
            { id := "intro-only", label := s!"Just introduce {antNorm} first",
              leanCode := s!"{introCode}\nsorry",
              explanation := introDetail }
          ]

  | .byDefinition conceptName prop? =>
    if hasSubstr conceptName "intersection" then
      if let some (h, x, a, b) := findInterMemHyp hyps then
        let hNew := freshHypName "h" hyps
        let propStr := prop?.getD s!"{x} ∈ {a} ∧ {x} ∈ {b}"
        if let some (term, expl) := findProofTerm hyps propStr env? none concepts 4 then
          return mkElaborated s!"have {hNew} : {propStr} := {term}"
            s!"Expand {h.name} by definition of intersection" expl
            #[s!"Unfolded intersection definition: {expl}"]
    if hasSubstr conceptName "subset" then
      if let some (_, _) := splitTopBinary target "⊆" then
        let hName := freshHypName "hx" hyps
        return mkElaborated s!"intro x {hName}"
          "Expand subset definition"
          "Unfolded subset definition by introducing an arbitrary element"
    if let some p := prop? then
      if let some (term, expl) := findProofTerm hyps p env? none concepts 4 then
        let hNew := freshHypName "h" hyps
        return mkElaborated s!"have {hNew} : {p} := {term}" s!"Derive {p} by definition of {conceptName}" expl
      let hNew := freshHypName "h" hyps
      let holeCode := s!"have {hNew} : {p} := by\n  sorry"
      if allowHoles then
        return mkElaborated holeCode s!"State {p} by definition of {conceptName}"
          "Opens a subgoal to justify this claim" (isSorry := true)
      else
        return mkPermissionRequest
          s!"I couldn't automatically verify {p} by definition of {conceptName}. Add a proof hole (sorry) for it?"
          #[{ id := "allow-hole", label := s!"Add {p} with proof hole (sorry)",
              leanCode := holeCode, explanation := "Opens a subgoal (`sorry`) to prove this step" }]
    return mkPermissionRequest
      s!"Could not determine what to unfold for '{conceptName}' in the current goal. Try specifying the resulting fact."
      #[]

  | .derive prop name? reason? =>
    let normProp := normFormula prop
    -- 1. Try general proof-term synthesis!
    if let some (term, expl) := findProofTerm hyps normProp env? reason? concepts 4 then
      let hNew := name?.getD (freshHypName "h" hyps)
      return mkElaborated s!"have {hNew} : {normProp} := {term}"
        s!"Derive {normProp}" expl
        #[s!"{expl} (`have {hNew} : {normProp} := {term}`)"]
    -- 2. If `reason?` is an explicit in-scope hypothesis whose type matches `normProp`
    if let some r := reason? then
      let rTrim := r.trimAscii.toString
      if let some h := hyps.find? (·.name == rTrim) then
        if normFormula h.leanType == normProp then
          let hNew := name?.getD (freshHypName "h" hyps)
          return mkElaborated s!"have {hNew} : {normProp} := {rTrim}"
            s!"Derive {normProp} using {rTrim}" s!"Applied {rTrim}"
    -- 3. Permission-first: don't silently add `sorry` unless `allowHoles = true`!
    let hNew := name?.getD (freshHypName "h" hyps)
    let holeCode := s!"have {hNew} : {normProp} := by\n  sorry"
    if allowHoles then
      return mkElaborated holeCode s!"Introduce claim {normProp} (with hole)"
        "Opens a subgoal to justify this claim"
        #[s!"Added intermediate claim {normProp} with proof hole (`sorry`)"] (isSorry := true)
    else
      return mkPermissionRequest
        s!"I understood your claim ({normProp}), but couldn't justify it automatically from the current facts. Add a proof hole (sorry) to prove it?"
        #[{ id := "allow-hole", label := s!"Add claim {normProp} with proof hole (sorry)",
            leanCode := holeCode, explanation := "Inserts `have ... := by sorry` so you can prove it" }]

  | .conclude prop? reason? byArbitrary =>
    let wantProp := prop?.map normFormula |>.getD target
    -- 1. Verified reflexivity (`A = A` → `rfl`, `A ⊆ A` → `subset_rfl`/`fun _ hx => hx`)
    if reason? == some "rfl" then
      let checkProp := if target.isEmpty then wantProp else target
      if let some (lhs, rhs) := splitTopBinary checkProp "=" then
        if normFormula lhs == normFormula rhs then
          return mkElaborated "rfl" "Close by reflexivity" "Both sides are definitionally equal"
      if let some (lhs, rhs) := splitTopBinary checkProp "⊆" then
        if normFormula lhs == normFormula rhs then
          let term := if hasTheoremInEnv env? `subset_rfl then s!"subset_rfl {lhs}" else "fun _ hx => hx"
          return mkElaborated s!"exact {term}" "Close by reflexivity of subset" "Every set is a subset of itself"
      -- Otherwise fall through to permission-first fallback (do NOT emit `rfl` on `A ⊆ B`!)

    -- 2. Try solving `wantProp` directly via general `findProofTerm`
    if let some (term, expl) := findProofTerm hyps wantProp env? reason? concepts 4 then
      -- Only use `wantProp`'s proof term directly if it matches the live `target` (or target is empty)
      if target.isEmpty || normFormula wantProp == normFormula target then
        let code := if term == "rfl" then "rfl" else s!"exact {term}"
        return mkElaborated code s!"Conclude {wantProp}" expl #[s!"{expl} (`{code}`)"]

    -- 3. Arbitrary-element subset closure!
    --    When the live goal is `x ∈ T` (after `intro x hx`) and the user concludes `S ⊆ T`
    --    (e.g. "Therefore A ∩ B ⊆ A because x was arbitrary." or "Hence A ∩ B ⊆ A."),
    --    try solving the actual live goal `target` (`x ∈ T`)!
    if !target.isEmpty && (byArbitrary || (hasSubstr wantProp "⊆" && hasSubstr target "∈")) then
      if let some (term, expl) := findProofTerm hyps target env? reason? concepts 4 then
        let code := if term == "rfl" then "rfl" else s!"exact {term}"
        return mkElaborated code s!"Conclude {wantProp}"
          s!"Closed the goal {target} ({expl})"
          #[s!"Closed subset proof for arbitrary element (`{code}`)"]

    -- 4. Fallback: try solving live `target` directly if `prop?` was omitted (`"Done"`, `"QED"`)
    if prop?.isNone && !target.isEmpty then
      if let some (term, expl) := findProofTerm hyps target env? reason? concepts 4 then
        let code := if term == "rfl" then "rfl" else s!"exact {term}"
        return mkElaborated code s!"Conclude {target}" expl #[s!"{expl} (`{code}`)"]

    -- 5. Verified explicit Lean hypothesis in `reason?` (matching live `target`)
    if let some r := reason? then
      let rTrim := r.trimAscii.toString
      if isValidLeanIdent rTrim then
        if let some h := hyps.find? (·.name == rTrim) then
          if target.isEmpty || normFormula h.leanType == target then
            return mkElaborated s!"exact {rTrim}" s!"Conclude using {rTrim}" s!"Closed goal using {rTrim}"

    -- 6. Permission-first fallback
    let sugs := suggestEnglishSteps goal? "" env?
    let cands : Array SemanticInterpretation := (sugs.extract 0 3).map fun s => {
      id := s.id, label := s.english, leanCode := s.leanPreview, explanation := s.detail
    }
    return mkPermissionRequest
      s!"I couldn't automatically close the current goal ({if target.isEmpty then wantProp else target}) from the known facts. Did you mean one of these next steps?"
      cands

/-- Formalizes one or more natural English proof sentences into a `FormalizeOutcome` using the live
`GoalContext`. When the input contains multiple sentences (e.g. `"Let x ∈ A ∩ B. Then x ∈ A."`),
folds them sequentially over the simulated `GoalContext`. When `allowHoles = false`, Distill never
silently inserts an unrequested `sorry` hole or guesses on unrecognized text. -/
def formalizeEnglishStepFull (surface : String) (goal? : Option GoalContext)
    (nodeId : NodeId := { id := 0 }) (selectedCandidateId? : Option String := none)
    (concepts : Array ConceptSpec := #[]) (env? : Option Environment := none)
    (allowHoles : Bool := false) : FormalizeOutcome := Id.run do
  -- First try parsing as a single cohesive step (handles compound `"If ..., then ..., so ..."` natively)
  let singleParsed := parseEnglishStep surface concepts
  let sentences := parseEnglishSteps surface concepts
  if sentences.size <= 1 || selectedCandidateId?.isSome then
    return formalizeSingleParsedStep surface singleParsed goal? nodeId selectedCandidateId? concepts env? allowHoles

  -- Multi-sentence fold over simulated `GoalContext`
  let mut curGoal? := goal?
  let mut codeParts : Array String := #[]
  let mut allDetails : Array String := #[]
  let mut anySorry := false
  for i in [0:sentences.size] do
    let sentParsed := sentences[i]!
    let out := formalizeSingleParsedStep surface sentParsed curGoal? nodeId none concepts env? allowHoles
    if out.needsPermission then
      return out
    match out.intent.elaboration with
    | .elaborated code =>
      -- Strip trailing open-goal `sorry` between chained sentences (keep only if final sentence)
      let trimmedCode :=
        if i + 1 < sentences.size && code.endsWith "\nsorry" then
          (code.dropEnd 6).toString
        else code
      if !trimmedCode.trimAscii.toString.isEmpty then
        codeParts := codeParts.push trimmedCode
      allDetails := allDetails ++ out.detailSteps
      if out.intent.status.verification == .partialProof then
        anySorry := true
      curGoal? := simulateGoalAfterCode curGoal? trimmedCode
    | _ =>
      return out

  let combinedCode := "\n".intercalate codeParts.toList
  let cand : SemanticInterpretation := {
    id := "primary"
    label := "Multi-step proof sequence"
    leanCode := combinedCode
    explanation := "; ".intercalate allDetails.toList
  }
  return {
    intent := {
      nodeId, surface
      candidates := #[cand]
      selected? := some cand
      elaboration := .elaborated combinedCode
      status := {
        origin := .userAuthored
        interpretation := .confirmed
        verification := if anySorry then .partialProof else .unverified
        correspondence := .verified
      }
    }
    detailSteps := allDetails
    needsPermission := false
    permissionPrompt? := none
  }

/-- Compatibility wrapper returning just the `MathIntent` (with `allowHoles = false`). -/
def formalizeEnglishStep (surface : String) (goal? : Option GoalContext)
    (nodeId : NodeId := { id := 0 }) (selectedCandidateId? : Option String := none)
    (concepts : Array ConceptSpec := #[]) (env? : Option Environment := none) : MathIntent :=
  (formalizeEnglishStepFull surface goal? nodeId selectedCandidateId? concepts env? false).intent

/-! ## Localized Source-Preserving Lean Splicing -/

/-- Computes the leading whitespace indentation of a line. -/
private def leadingIndent (line : String) : String :=
  String.ofList (line.toList.takeWhile (fun c => c == ' ' || c == '\t'))

/-- Strips a trailing `-- ...` line comment from a single Lean line. -/
private def stripLineComment (line : String) : String :=
  match line.splitOn "--" with
  | head :: _ => head.trimAscii.toString
  | [] => ""

/-- Detects whether `line` is a `sorry` placeholder (`sorry`, `· sorry`, `. sorry`, or
`| <pat> => sorry`), returning `(linePrefix?, bodyIndent)` when so. -/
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
  else if code.startsWith "|" then
    match code.splitOn "=>" with
    | [lhs, rhs] =>
      if rhs.trimAscii.toString == "sorry" then
        some (some (ind ++ lhs.trimAsciiEnd.toString ++ " => "), ind ++ "  ")
      else none
    | _ => none
  else none

/-- Splices `tacticCode` into `leanSource` at 0-based `targetLine..endLine`, preserving all
surrounding lines, comments, bullet prefixes (`·`), match arms (`| pat =>`), and formatting. -/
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
    if trimmed.startsWith "·" || trimmed.startsWith "." || trimmed.startsWith "|" then ind ++ "  "
    else if ind.isEmpty then "  "
    else ind
  let indentWith (firstPrefix : String) (contIndent : String) : Array String :=
    let rawLines := (tacticCode.splitOn "\n").toArray
    -- For match-arm prefixes (`| pat => `) with multi-line tactics, place the body on the next
    -- indented line so Lean parses the full tactic block cleanly.
    if firstPrefix.endsWith "=> " && rawLines.size > 1 then
      let header := firstPrefix.trimAsciiEnd.toString
      let body := rawLines.map fun l =>
        if l.trimAscii.toString.isEmpty then "" else contIndent ++ l
      #[header] ++ body
    else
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
      else if trimmed.startsWith "|" then
        match trimmed.splitOn "=>" with
        | lhs :: _ => indentWith (ind ++ lhs.trimAsciiEnd.toString ++ " => ") (ind ++ "  ")
        | [] => indentWith bulletIndent bulletIndent
      else indentWith bulletIndent bulletIndent
    return "\n".intercalate (before ++ replacement ++ after).toList
  else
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
