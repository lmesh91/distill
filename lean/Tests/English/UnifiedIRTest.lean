import Distill

/-!
# Tests.English.UnifiedIRTest

End-to-end tests for the cutover of `Distill.Translate` to native `Distill.English`:
1. `applyEnglishStepInTrees` (verbatim English tactic elaboration, `$...$` normalization,
   `sorry` preservation on progress, `sorry` removal on closure, plain-English + `rawError?`
   on failure, and post-closure safety).
2. `composeEnglishDeclCore` (theorem, lemma always emitting `theorem`, definition, concept, note).
3. `suggestEnglishInTrees` (context-aware Verbose-Lean suggestions from live `MVarId`).
4. `inspectTreesWithSource` (`schemaVersion := 2`, `authoredOverlays`, and native `Distill.English`
   rendering without untranslated-step fallbacks).
-/

open Lean Elab Distill Distill.English Distill.Bidirectional Distill.Informalizer

namespace Tests.English.UnifiedIRTest

/-- Elaborates a complete `.lean` snippet in the current environment (with `Distill` already
imported) and returns its command `InfoTree`s. -/
private def elabSnippetTrees (src : String) : MetaM (Array InfoTree) := do
  let env ← getEnv
  let inputCtx := Parser.mkInputContext src "<test>"
  let opts := Elab.async.set {} false
  let baseState := Command.mkState env {} opts
  let scope0 := baseState.scopes.head!
  let cmdState := {
    baseState with
    infoState := { enabled := true }
    scopes := {
      scope0 with
      currNamespace := `Tests.English.UnifiedIRTest.Sandbox
      openDecls := [OpenDecl.simple `Distill [], OpenDecl.simple `Distill.English []]
    } :: baseState.scopes.tail!
  }
  let s ← liftM (m := IO) <| IO.processCommands inputCtx {} cmdState
  return s.commandState.infoState.trees.toArray

private def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

#eval show MetaM Unit from do
  -- 1a. applyEnglishStepInTrees: progress step with `$...$` keeps `sorry` for remaining subgoal
  let src1 :=
    "theorem t_prog {α : Type} {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by\n  sorry"
  let trees1 ← elabSnippetTrees src1
  let res1 ← liftM (m := IO) <| applyEnglishStepInTrees trees1 src1 {
    english := "Let $x \\in A$ as hx"
    line := 1
    character := 2
    mode := "insert"
    nodeId := 1
  }
  if res1.needsPermission || !res1.conflicts.isEmpty then
    throwError s!"FAIL 1a: unexpected rejection: {res1.permissionPrompt?} / {res1.rawError?}"
  let some upd1 := res1.updatedLean? | throwError "FAIL 1a: missing updatedLean?"
  if !containsSubstr upd1 "Let x ∈ A as hx" || !containsSubstr upd1 "sorry" then
    throwError s!"FAIL 1a: expected verbatim English tactic + sorry, got:\n{upd1}"

  -- 1b. applyEnglishStepInTrees: goal-closing step removes `sorry`
  let src2 :=
    "theorem t_close {α : Type} {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by\n" ++
    "  Let x ∈ A as hx\n" ++
    "  We have hxB : x ∈ B by hAB, hx\n" ++
    "  sorry"
  let trees2 ← elabSnippetTrees src2
  let res2 ← liftM (m := IO) <| applyEnglishStepInTrees trees2 src2 {
    english := "We conclude $x \\in C$ by hBC, hxB"
    line := 3
    character := 2
    mode := "insert"
    nodeId := 2
  }
  if res2.needsPermission || !res2.conflicts.isEmpty then
    throwError s!"FAIL 1b: unexpected rejection: {res2.permissionPrompt?} / {res2.rawError?}"
  let some upd2 := res2.updatedLean? | throwError "FAIL 1b: missing updatedLean?"
  if !containsSubstr upd2 "We conclude x ∈ C by hBC, hxB" || containsSubstr upd2 "sorry" then
    throwError s!"FAIL 1b: expected sorry removed and verbatim tactic spliced, got:\n{upd2}"

  -- 1c. applyEnglishStepInTrees: invalid step returns plain-English error + rawError?
  let srcUnprov :=
    "theorem t_unprov {α : Type} {A B C : Set α} (hAB : A ⊆ B) : A ⊆ C := by
" ++
    "  Let x ∈ A as hx
" ++
    "  sorry"
  let treesUnprov ← elabSnippetTrees srcUnprov
  let resBad ← liftM (m := IO) <| applyEnglishStepInTrees treesUnprov srcUnprov {
    english := "We conclude x ∈ C by hAB, hx"
    line := 2
    character := 2
    mode := "insert"
    nodeId := 3
  }
  if !resBad.needsPermission || resBad.conflicts.isEmpty then
    throwError "FAIL 1c: invalid step should be rejected"
  if resBad.permissionPrompt?.isNone || resBad.rawError?.isNone then
    throwError s!"FAIL 1c: expected both permissionPrompt? and rawError?, got prompt={resBad.permissionPrompt?} raw={resBad.rawError?}"

  -- 1d. applyEnglishStepInTrees: post-closure safety rejects trailing step on closed proof
  let srcClosed :=
    "theorem t_done {α : Type} {A : Set α} : A ⊆ A := by\n" ++
    "  Let x ∈ A as hx\n" ++
    "  By assumption"
  let treesClosed ← elabSnippetTrees srcClosed
  let resPost ← liftM (m := IO) <| applyEnglishStepInTrees treesClosed srcClosed {
    english := "We have x ∈ A by hx"
    line := 2
    character := 2
    mode := "insert"
    nodeId := 4
  }
  if !resPost.needsPermission || resPost.updatedLean?.isSome then
    throwError "FAIL 1d: post-closure trailing assertion should be rejected"

  IO.println "PASS Test 1: applyEnglishStepInTrees (progress, close, plain+rawError?, post-closure)"

#eval show MetaM Unit from do
  -- 2. composeEnglishDeclCore: theorem, lemma -> theorem, definition, concept, note
  let env ← getEnv
  let cThm := composeEnglishDeclCore .theorem "Inter Comm" "$A \\cap B \\subseteq B \\cap A$" "" none none none (some env)
  if !cThm.leanCode.startsWith "theorem inter_comm" || cThm.error?.isSome then
    throwError s!"FAIL 2a: theorem compose failed: {cThm.leanCode} / {cThm.error?}"

  let cLem := composeEnglishDeclCore .lemma "helper_sub" "$A \\cap B \\subseteq A$" "" none none none (some env)
  if !cLem.leanCode.startsWith "theorem helper_sub" || cLem.error?.isSome then
    throwError s!"FAIL 2b: lemma must emit theorem cleanly: {cLem.leanCode} / {cLem.error?}"

  let cDef := composeEnglishDeclCore .definition "Disjoint" "" "" (some "(A B : Set α)") (some "$\\forall x, \\neg (x \\in A \\land x \\in B)$") (some true) (some env)
  if !cDef.leanCode.startsWith "def Disjoint" || cDef.error?.isSome then
    throwError s!"FAIL 2c: definition compose failed: {cDef.leanCode} / {cDef.error?}"

  let cCon := composeEnglishDeclCore .concept "disjoint" "two sets share no elements" "Disjoint"
  if !containsSubstr cCon.leanCode "distill_concept Disjoint where" then
    throwError s!"FAIL 2d: concept compose failed: {cCon.leanCode}"

  let cNote := composeEnglishDeclCore .note "Section 1" "Basic set identities." ""
  if !containsSubstr cNote.leanCode "/-!" || !containsSubstr cNote.leanCode "Basic set identities." then
    throwError s!"FAIL 2e: note compose failed: {cNote.leanCode}"

  IO.println "PASS Test 2: composeEnglishDeclCore (theorem, lemma->theorem, def, concept, note)"

#eval show MetaM Unit from do
  -- 3. suggestEnglishInTrees: live MVarId context-aware Verbose-Lean suggestions
  let srcSub :=
    "theorem t_sug_sub {α : Type} (A B : Set α) : A ⊆ B := by\n  sorry"
  let treesSub ← elabSnippetTrees srcSub
  let sugSub ← liftM (m := IO) <| suggestEnglishInTrees treesSub srcSub { line := 1, character := 2 }
  if !sugSub.suggestions.any (fun s => containsSubstr s.english "Let x ∈ A") then
    throwError s!"FAIL 3a: expected `Let x ∈ A` suggestion, got: {sugSub.suggestions.map (·.english)}"

  let srcEq :=
    "theorem t_sug_eq {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by\n  sorry"
  let treesEq ← elabSnippetTrees srcEq
  let sugEq ← liftM (m := IO) <| suggestEnglishInTrees treesEq srcEq { line := 1, character := 2 }
  if !sugEq.suggestions.any (fun s => s.english == "By extensionality") then
    throwError s!"FAIL 3b: expected `By extensionality` suggestion, got: {sugEq.suggestions.map (·.english)}"

  let srcOr :=
    "theorem t_sug_or {α : Type} {A B : Set α} {x : α} (hx : x ∈ A ∪ B) : x ∈ B ∪ A := by\n  sorry"
  let treesOr ← elabSnippetTrees srcOr
  let sugOr ← liftM (m := IO) <| suggestEnglishInTrees treesOr srcOr { line := 1, character := 2 }
  if !sugOr.suggestions.any (fun s => s.english == "By cases on hx") then
    throwError s!"FAIL 3c: expected `By cases on hx` suggestion, got: {sugOr.suggestions.map (·.english)}"

  IO.println "PASS Test 3: suggestEnglishInTrees (Let x ∈ A, By extensionality, By cases on hx)"

#eval show MetaM Unit from do
  -- 4. inspectTreesWithSource: schemaVersion := 2, authoredOverlays, native Distill.English rendering
  let srcEng :=
    "theorem t_insp {α : Type} {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by\n" ++
    "  Let x ∈ A as hx\n" ++
    "  We have hxB : x ∈ B by hAB, hx\n" ++
    "  We conclude x ∈ C by hBC, hxB"
  let treesEng ← elabSnippetTrees srcEng
  let ov : AuthoredOverlay := {
    nodeId := "auth:1"
    authoredText := "Since $A \\subseteq B$ and $x \\in A$, we get $x \\in B$."
    leanStartLine := 2
    leanEndLine := 2
    correspondence := "verified"
  }
  let insp ← liftM (m := IO) <| inspectTreesWithSource treesEng (some srcEng) #[ov]
  if insp.schemaVersion != 2 then
    throwError s!"FAIL 4a: expected schemaVersion 2, got {insp.schemaVersion}"
  let some d := insp.declarations.find? (fun d => containsSubstr d.declName "t_insp")
    | throwError "FAIL 4b: declaration t_insp not found in inspection"
  if !d.verification.proofVerified then
    throwError s!"FAIL 4c: expected t_insp proofVerified = true"
  let hasOverlay := d.steps.any (fun s => s.authoredNodeId? == some "auth:1")
  if !hasOverlay then
    throwError "FAIL 4d: authoredOverlay auth:1 was not reconciled into steps"
  for s in d.steps do
    if containsSubstr s.text.toMarkup "not translated into English yet" then
      throwError s!"FAIL 4e: native Distill.English step rendered as untranslated: {s.text.toMarkup}"

  IO.println "PASS Test 4: inspectTreesWithSource (schemaVersion=2, authoredOverlays, native English render)"

end Tests.English.UnifiedIRTest
