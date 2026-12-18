# Bidirectional Distill — Critical Architectural Review (Iteration 2)

**Reviewer:** Agent C (Critical Architectural Reviewer)  
**Target Repository:** `/home/spark/distill-bidirectional` (audited at commit `e2aa55f`)  
**Scope:** `lean/Distill/Bidirectional/{IR,Grammar,Formalize,Invariants}.lean`, `lean/Distill/Translate.lean`, `src/lib/lean/englishDocument.ts`, `src/lib/components/ProofStepNode.svelte`, `src/routes/app/lean/+page.svelte`, and `docs/bidirectional/{ARCHITECTURE,SPECIFICATION}.md`.

---

## Executive Verdict

Iteration 1 (`e45180e`) and Iteration 2 (`e2aa55f`) achieved real engineering milestones: 50/50 adversarial semantic fidelity, a working intuitionistic propositional + set-theory proof-term synthesizer (`findProofTerm`), multi-sentence subgoal routing (`SplitFrame`), strict explicit-justification checking (`justifyWithReason`), and a clean English-only authoring loop.

**However, candidly, the codebase is at a structural inflection point.** Beneath the strong test numbers, two architectural debts have accumulated:

1. **The frontend/grammar layer is growing as a textbook-corpus-tuned phrase-recognition shell rather than a compositional language.** `Grammar.lean` (1,766 lines) and `Formalize.lean` (3,035 lines) manipulate raw `String`s through 60+ `replaceAll` passes, 150+ hardcoded English filler/phrase lists, and precedence-checking string splitters rather than parsing into a typed `Formula` AST. Several concrete semantic bugs (including `isDefEqProp` treating `¬A ∧ B` as equivalent to `¬(A ∧ B)`, `ifThen` silently discarding `by <reason>`, and `rewriteSetminus` corrupting parenthesized LHS expressions) are direct symptoms of string-level manipulation.
2. **The formal bidirectional correspondence layer (`IR.lean` / `Invariants.lean`) is largely disconnected from production.** `reconcileNodeIds`, `DocumentRevision`, and `detectSyncConflict` have zero call sites outside `IR.lean` and `Invariants.lean`. Production correspondence in `+page.svelte` and `ProofStepNode.svelte` relies on a line-number-keyed `userEnglishMap` that silently goes stale on direct Lean edits, allows unflagged `"Reword only"` divergence on verified theorems (violating Spec I-1.2), and strips IR-originating hover atoms from user-authored prose (violating Spec I-1.4).

The right response is **not a rewrite**: `findProofTerm`, `SplitFrame`, `IR.lean`, and `Invariants.lean` are solid foundations. Instead, 6 targeted, incremental refactorings (detailed in §3) can replace the brittle string/phrase layers with compositional abstractions while preserving 100% of passing tests and 50/50 adversarial fidelity.

---

## 1. Phrase-Recognition Heuristics vs. Compositional Language

### What *Is* Genuinely Compositional Today
To avoid over-correction, we should preserve the genuinely compositional parts of the engine:
- **`findProofTerm` (`Formalize.lean:652–990`):** A clean, fuel-bounded recursive intuitionistic proof-term synthesizer covering hypotheses, `rfl`, `True`/`False`, conjunction/intersection projection (`projectConjTerm`), equality substitution, subset/implication/iff modus ponens, invertible disjunction elimination (`h.elim`), introduction rules (`⟨·,·⟩`, `Or.inl`/`Or.inr`, `fun`), and `Set.ext`.
- **`SplitFrame` stack (`Formalize.lean:2435–2910`):** A genuine compositional frame stack for multi-branch `ext`, `constructor`, and `cases` proofs with automatic branch completion and parent-frame collapsing.
- **`IR.lean` & `Invariants.lean`:** Clean, machine-checked algebraic types (`ClaimStatus`, `MathIntent`, `ElaborationState`, `DocumentRevision`, `Conflict`) with zero-`sorry` Lean proofs of core safety invariants.

### Where Iteration 1 & 2 Accumulated Phrase-Recognition Heuristics
Across commits `e45180e` and `e2aa55f`, `Grammar.lean` grew by +1,517 lines and `Formalize.lean` by +2,859 lines. Most of that growth came from accumulating increasingly specific string-matching patterns rather than compositional grammar/AST abstractions:

| Location | Lines | Pattern / Heuristic | Concrete Fragility |
| --- | --- | --- | --- |
| `Grammar.lean` `stripPropFillers` | `56–105` | 60+ hardcoded lead/trail discourse strings (`"the first part yields "`, `", which holds unconditionally"`) | Unbounded list growth; order-sensitive prefix stripping. |
| `Grammar.lean` `rewriteEnglishSetPhrases` | `110–165` | Ad-hoc `splitOn` rewrites for `"the empty set {"`, `"\\setminus"` + `"= {"`, `"the intersection of ... with itself"` | Only handles one occurrence per string; breaks on nested phrases like `"the union of the intersection of A and B and C"`. |
| `Grammar.lean` `expandEnglishMembershipConjunctions` | `170–226` | 20 hardcoded `(mid, conj, op)` triples + bespoke 3-way comma rule (`"A, B, or C"`) | Fails on 4-way lists (`"x ∈ A, B, C, or D"`) or mixed connectives. |
| `Grammar.lean` `rewriteSetminus` | `246–263` | Splits on `"\\setminus"`, grabs `lhsToks.getLast?` by space splitting | **Bug:** `(A ∪ B) \setminus C` becomes `(A ∪ {x | x ∈ B) ∧ x ∉ C}` (malformed parens). Fails if `\setminus` appears twice. |
| `Grammar.lean` `stripProseParens` | `269–296` | Drops any `(...)` starting with `"so "`, `"giving "`, `"by "`, `"which "`, `"false"` | Fragile heuristic over raw characters; cannot distinguish prose remarks from mathematical expressions containing those prefixes. |
| `Grammar.lean` `stripLeadingDiscourse` | `759–815` | 50+ hardcoded prefixes, including corpus-specific phrasing (`"extracting the first condition yields "`, `"swapping the conjuncts gives "`, `"projecting the left component gives "`) | Directly mirrors textbook corpus wording instead of parsing clause structure. |
| `Grammar.lean` `parseEnglishStep` | `817–1302` | 485-line monolithic `if/else` waterfall with 20+ special cases: `isExtPhrase` (`853–882`), vacuous empty-set (`951–953`), `" reduces to "` (`1111–1115`), `"every element satisfies True"` (`1118–1122`), `hasSubstr low " contradicts "` (`1125–1126`), 18 hardcoded `"Since ..., <strategy> gives ..."` patterns (`1229–1247`) | Adding any new domain (functions, topology, algebra) requires editing this monolithic waterfall and risking unintended interaction with earlier branches. |
| `Grammar.lean` `splitCompoundClauses` & `parseEnglishSteps` | `1310–1501` | Bespoke `splitOn` rules (`", in which case "`, `") or "`, `" together yield "`) + manually unrolled 2-level `splitTrailingConclusion` (`conc0`, `conc1`, `conc0Tail`) | Fails on 3+ chained conclusions; duplicates the same 5-string anaphora check (`"the reverse inclusion"`, etc.) 4 times (`1158`, `1452`, `1472`, `1495`). |
| `Formalize.lean` `splitTop*` | `114–280` | 9 separate string-scanning splitters (`splitTopIff` through `splitTopNotMem`) where each re-scans the entire string to verify no lower-precedence operator appears at depth 0 | $O(k \cdot n)$ repeated string re-scanning on every recursive call of `isDefEqProp` and `findProofTerm`; no AST. |
| `Formalize.lean` `justifyWithReason` | `1109–1523` | 415 lines of `if rLow == "..."` for set-theory strategy strings + **8 hardcoded theorem-name substrings** (`subset_inter`, `union_subset`, `inter_subset_left`, `inter_subset_right`, `subset_union_left`, `subset_union_right`, `inter_subset_inter_comm`, `subset_rfl` at `1471–1513`) | Cannot generalize to user-defined theorems or other mathematical domains without inspecting Lean `Environment` types. |
| `Formalize.lean` `isIntermediateDeriveSurface` | `1693–1697` | Raw English prefix check inside the formalizer | Leaks surface syntax into the formalizer AND has a bug when called from `formalizeEnglishStepFull` (see §2f). |

**Bottom line:** The engine's *reasoning core* is compositional, but its *language frontend* and *formula representation* are string-rewriting heuristics. Moving beyond elementary set theory without introducing a real `Formula` AST and compositional clause parser will hit a maintenance wall.

---

## 2. Audit Across the 9 Core Architectural Dimensions

### (a) Mathematical Expressions and Propositions
- **No `Formula` AST:** Propositions and set expressions are passed everywhere as raw `String`s. `normFormula` (`Formalize.lean:106–109`) calls `normalizeMathExpr` (60+ `replaceAll` passes) unless `isAlreadyNormLean` (`Formalize.lean:85–103`) returns `true`.
- **`isAlreadyNormLean` fast-path bug (`Formalize.lean:95`):** `if isLower && prevLower then return false` rejects *every* multi-letter lowercase identifier (`hx`, `h1`, `foo`, `subset_rfl`, `Set`), silently defeating the fast path on almost all real goals.
- **Precedence bug in `isDefEqProp` (`Formalize.lean:358–367`):** `a.startsWith "¬" && b.startsWith "¬"` is checked **before** `splitTopIff`, `splitTopImp`, `splitTopOr`, and `splitTopAnd`. Consequently, `isDefEqProp "¬A ∧ B" "¬(A ∧ B)" 4` strips the leading `¬` from both sides and compares `"A ∧ B"` with `"(A ∧ B)"`, returning **`true`** for logically non-equivalent propositions!
- **Set-builder & operator limitations:**
  - `expandSetBuilder` (`Formalize.lean:312–323`) only handles `{y | body}`; it fails on bounded set-builders `{x ∈ A | P x}` and on set-builders with non-trivial binder syntax.
  - `rewriteSetminus` (`Grammar.lean:246–263`) breaks on parenthesized LHS `(A ∪ B) \setminus C` and multiple `\setminus` occurrences.
  - No expression support for function application `f x`, arithmetic (`+`, `*`, `<`, `≤`), ordered pairs, or arbitrary n-ary predicates.

### (b) Variable Binding and Scope
- **No alpha-equivalence or capture-avoiding substitution:** `substVarToken` (`Formalize.lean:283–309`) is a flat whole-token string replacement with no binder awareness. Substituting `y` for `x` inside `∀ y, x ∈ A → y ∈ B` or `{y | x ∈ A}` causes variable capture.
- **`isDefEqProp` has no `∀`/`∃` cases (`Formalize.lean:342–385`):** Alpha-equivalent formulas like `∀ x, x ∈ A` and `∀ y, y ∈ A` return `false`. Meanwhile, `splitTopSubset`/`splitTopEq` (`Formalize.lean:369, 372`) inject a hardcoded dummy variable `"_e"`, which can collide if `_e` appears in scope.
- **Hardcoded `"α"` element type:** `simulateGoalAfterCode` (`Formalize.lean:1650, 1656`) and `findProofTerm` (`Formalize.lean:941, 952`) assign `leanType := "α"` to every introduced variable, breaking for `∀ A : Set α, ...`, `∀ n : Nat, ...`, or multi-sorted theorems.
- **Multi-binder introductions:** In `introElement` (`Formalize.lean:1869–1926`), domain checking only inspects `vars[0]?`, so `"Let x, y ∈ A."` against `A ⊆ B` validates `x ∈ A` and emits invalid Lean `intro x y hx`.
- **Branch-local scope & shadowing:**
  - `freshHypName` (`Formalize.lean:400–406`) tries `1..19` then returns `base ++ "'"` unconditionally (potential collision at depth ≥ 20).
  - In `formalizeEnglishStepFull` (`Formalize.lean:2709, 2731, 2752, 2773`), `cases` removes the split hypothesis via `cg.hypotheses.filter (fun x => x.name != disjTerm)`. When `disjTerm` is a projection like `hx.right` (from `hx : x ∈ A ∩ (B ∪ C)`), `x.name` is `"hx"`, so `hx` is **not** removed from branch hypotheses, allowing `findDisjTerm` to re-match `hx.right` on subsequent steps.

### (c) Mathematical References
- **Brittle anaphora:**
  - `resolveElemPronoun` (`Formalize.lean:434–441`) only replaces literal `"it ∈"` / `"it ∉"` when there is *exactly one* non-Prop/non-Set variable in `hyps`. It fails for `"it"` in other positions, `"they"`, or multi-element contexts (`x, y`).
  - `"the reverse inclusion"`, `"the backward inclusion"`, `"the forward inclusion"`, `"the converse"`, `"the result"` are hardcoded in 4 places (`Grammar.lean:1158, 1452, 1472, 1495`) and simply erase the target proposition to `none` rather than resolving which inclusion is intended.
- **Hardcoded `"by definition"` disambiguation (`Grammar.lean:930–938`):** Bare `"By definition."` returns two static candidates with hardcoded variable names `x`, `A`, `B`, `hx` (`have h : x ∈ A ∧ x ∈ B := hx` and `intro x hx`) regardless of the actual live `GoalContext`.
- **Lemma/citation resolution:**
  - `resolveCitationName?` (`Formalize.lean:422–430`) uses substring matching (`hasSubstr rLow cit.toLower`), which can mis-match when one citation title is a substring of another.
  - `justifyWithReason` (`Formalize.lean:1471–1513`) hardcodes 8 specific set-theory lemma names; all other environment theorems fall through to a blind tactic wrapper (`Formalize.lean:1520`) without checking their Lean type.
- **Loss of IR-originating symbol/declaration refs (Spec I-1.4):** `ProofStepNode.svelte:183–184` renders `customEnglish` through `parseRichTextParts(customEnglish)` (plain `$...$` splitting), stripping all `AtomInfo` hover links from user-authored steps.

### (d) Assumptions and Conclusions
- **Multi-clause sentences:** `parseEnglishSteps` (`Grammar.lean:1430–1499`) manually unrolls only 2 levels of `splitTrailingConclusion`. A 3-clause sentence (`"Then P, so Q, hence R, therefore S."`) fails to split cleanly.
- **Chained relations:** `normalizeMathExpr` (`Grammar.lean:442–479`) only rewrites 2-step `x ∈ S ⊆ T` and `X = Y ⊆ Z`; it misses `A ⊆ B ⊆ C`, `A = B = C`, `x ∈ A = B`, and `A ⊆ B = C`.
- **`composeLeanDecl` hypothesis splitting bug (`Grammar.lean:1691, 1717, 1725`):** `for part in norm.splitOn "∧"` splits blindly on every `∧`, corrupting hypotheses that contain `∧` inside a set-builder (`{x | x ∈ A ∧ x ∉ B}`) or inside parentheses (`(P ∧ Q) → R`).
- **Trailing summaries vs. false claims:** `isValidWrapUp` (`Formalize.lean:2572–2599`) effectively catches false trailing claims after all goals close, **except** line `2574` (`| .conclude none _ _ => true`) unconditionally accepts any proposition-less conclusion—even one carrying a bogus justification like `"Hence the reverse inclusion by fake_lemma."`.

### (e) Logical Connectives (`∧`, `∨`, `¬`, `→`, `↔`, `∀`, `∃`, `False`, `True`)
- **Well-supported:** `∧`, `∨`, `→`, `↔`, `False`, `True`, and intuitionistic `¬` in `findProofTerm`.
- **Missing or broken connectives:**
  - **`∃` (Existential):** `normalizeMathExpr` (`Grammar.lean:320`) translates `"there exists"` to `∃`, but `Formalize.lean` has **zero** support for `∃`—no `splitTopExists`, no witness introduction (`⟨w, hw⟩`), no `obtain`/`cases` elimination, and no `isDefEqProp` clause.
  - **`∀` (Universal):** Only `∀`-intro (`Formalize.lean:937–943`) and narrow `∀`-negative elimination (`P → False` or `P → Q → False`, `Formalize.lean:788–821`) exist. General `∀`-elimination (`h : ∀ x, P x → Q x` for non-`False` `Q`) is unsupported.
  - **`¬` misclassification:** `targetIsNegation` (`Formalize.lean:592–593`) and `assumeProp` (`Formalize.lean:2030`) check `target.startsWith "¬"` without checking top-level binary connectives, misclassifying `¬A ∨ B` or `¬A ∧ B` as a negation goal.
  - **Classical reasoning:** `"Suppose for contradiction that ..."` (`Grammar.lean:1133–1136`) only works on negation targets (`¬P`); proof by contradiction (`by_contra`) on a positive target `P`, excluded middle (`by_cases`), and double-negation elimination are unsupported.

### (f) Proof Operations and Obligations
- **Limited goal simulation:** `simulateGoalAfterCode` (`Formalize.lean:1639–1689`) only simulates `intro`, `have`, `left`, and `right`. Any future support for `rw`, `obtain`, `suffices`, `apply`, or `by_contra` will desynchronize the simulated `GoalContext` from Lean's real goal state.
- **No `suffices` or explicit `rw` / `calc` steps:** `ParsedStep` (`Grammar.lean:506–534`) has no constructor for backward reasoning (`suffices`) or equational rewriting (`rw`/`calc`). Rewriting only occurs implicitly inside `findProofTerm` (`704–751`) for `x ∈ S` and `A ⊆ B`.
- **5x duplicated `cases`-frame opening:** Identical `cases {disjTerm} with | inl h1 => ... | inr h2 => ...` construction is copy-pasted across `Formalize.lean:1835–1848`, `1857–1863`, `2014–2020`, `2071–2104`, and `2705–2826`.
- **Multi-sentence `isIntermediateDeriveSurface` bug (`Formalize.lean:2842`):** `formalizeEnglishStepFull` passes the entire multi-sentence `surface` string (not the current sentence `sent`) to `formalizeSingleParsedStep`. If a paragraph begins with `"We have ..."`, `isIntermediateDeriveSurface surface` returns `true` for *every* subsequent sentence in the paragraph, silently preventing `allowDeriveClose` from closing the goal on later sentences.

### (g) Explicit and Implicit Justifications
- **Strength:** `justifyWithReason` (`Formalize.lean:1109–1523`) enforces strict validation for reflexivity, intersection/union definitions, named hypotheses, and vague hypothesis references—preventing silent fallthrough to unconstrained search.
- **Concrete loopholes:**
  1. **`ifThen` silently drops justifications (`Grammar.lean:1004, 1025`):** `let (consNoReason, _) := splitReason consNoTrail` discards the parsed `Option String` reason! `"If x ∈ A ∩ B, then x ∈ A by fake_theorem."` silently succeeds without checking `fake_theorem`.
  2. **Unchecked environment theorem emission (`Formalize.lean:1517–1520`):** Any identifier found in `env?` unconditionally returns `.proved "(by first | exact c | ...)"` without verifying that `c` can actually establish `w`. This splices broken Lean code into the user's buffer instead of returning a clean `.unresolved` / permission prompt.
  3. **`transitivity` unconstrained fallback (`Formalize.lean:1419–1420`):** Falls back to `findProofTerm hyps w`, allowing `"by transitivity"` to accept non-transitive subset proofs (e.g. `A ∩ B ⊆ A`).
  4. **Post-closure `.conclude none reason? _` (`Formalize.lean:2574`):** Ignores `reason?` when the proof is already closed.

### (h) Nested Mathematical Discourse
- **Indentation and bullet hierarchy are discarded:** `splitSentencesOutsideMath` (`Grammar.lean:705–756`) splits on `\n` and discards leading indentation and bullet markers (`-`, `*`, `1.`). Nested case analysis relies solely on sequential goal-closing order (`activeIdx := bIdx + 1`), with no syntactic boundary to distinguish staying in a branch vs. closing it.
- **No multi-step local sub-lemmas (`have` frames):** A `.derive` step either closes in a single term via `findProofTerm` or emits `have h : P := by sorry`; there is no `HaveFrame` allowing the user to state a local claim and prove it across the next 2–3 sentences.
- **Multi-level splicing fragility:** `spliceLeanStep` (`Formalize.lean:2982–3033`) computes indentation from only the single target line (`ind ++ "  "`), which can misalign nested `cases` arms inside `·` bullets when replacing a multi-line step mid-branch.

### (i) Correspondence Between Authored Mathematics and Lean Evidence
This is the **most serious architectural gap** relative to `docs/bidirectional/SPECIFICATION.md`:

1. **`IR.lean` correspondence machinery is dead code in production:**
   - `reconcileNodeIds` (`IR.lean:261`), `DocumentRevision` (`IR.lean:40`), and `detectSyncConflict` (`IR.lean:239`) are formally verified in `Invariants.lean` **but never called in `Translate.lean` or `+page.svelte`**.
2. **Line-number-keyed `userEnglishMap` goes silently stale on Lean edits:**
   - `+page.svelte` stores authored English under `"${declName}:${primarySpan.startLine}"` (`ProofStepNode.svelte:154–157`, `+page.svelte:622, 684, 741, 809`).
   - When the user edits Lean directly in CodeMirror (`+page.svelte:1111–1123`), `leanRevision` increments and pending disambiguation is cleared, **but `userEnglishMap` is neither invalidated nor shifted**. Editing line 10 from `exact hx.left` to `exact hx.right` leaves the old English text `"Then x ∈ A."` displayed verbatim under a green `Verified` badge.
   - `shiftUserMaps` (`+page.svelte:302–327`) returns immediately when `delta === 0`, failing to invalidate overwritten 1-line spans unless the caller manually overwrites the exact key.
3. **Unflagged `"Reword only"` violates Spec I-1.2:**
   - `ProofStepNode.svelte:379–388` and `+page.svelte:680–690` (`handleRewordStep`) let a user overwrite the displayed English of any verified Lean step with arbitrary prose (e.g., `"Then 0 = 1."`) **without** marking `correspondence := .disputed` or rendering any visual indicator that the prose is unverified.
4. **Premature `correspondence := .verified` before elaboration (`Formalize.lean:1725`, `Translate.lean:707–724`):**
   - `formalizeSingleParsedStep` stamps `correspondence := .verified` before Lean ever elaborates the spliced tactic, and `applyEnglishStepInTrees` splices without a dry-run elaboration check.
5. **Scope-blind symbol rename (`englishDocument.ts:464–491`):**
   - `renameSymbolInDocument` applies a whole-token regex to every non-`import`/`open` line, including `/-! ... -/` prose comments and `distill_citation` string literals, risking accidental corruption of English exposition.

---

## 3. Evidence-Backed Incremental Refactoring Plan

Following *"Do not rewrite working architecture without evidence that doing so is beneficial"*, these **6 incremental, prioritized refactorings** preserve `findProofTerm`, `SplitFrame`, `IR.lean`, `Invariants.lean`, all existing tests, and 50/50 adversarial fidelity while eliminating the structural fragilities identified above.

### Priority 1: Typed `Formula` AST + Pratt Parser (Eliminates String-Splitting & Soundness Bugs)
- **Target:** New module `lean/Distill/Bidirectional/Formula.lean`, wired into `Grammar.lean` and `Formalize.lean`.
- **Change:**
  - Define an inductive `Formula` (`var`, `app`, `mem`, `notMem`, `subset`, `eq`, `inter`, `union`, `sdiff`, `setBuilder`, `not`, `and`, `or`, `imp`, `iff`, `forall_`, `exists_`, `true_`, `false_`) with a ~150-line tokenizer + Pratt parser (respecting Lean's exact precedence and associativity) and pretty-printer.
  - Implement capture-avoiding substitution `Formula.subst` and alpha-equivalent `Formula.isDefEq` (handling `∀`, `∃`, and `{y | P}` binders cleanly).
  - Keep `normalizeMathExpr` as a thin surface-to-token pre-pass; replace `splitTopIff`..`splitTopNotMem` (`Formalize.lean:114–280`), `rewriteSetminus` (`Grammar.lean:246–263`), and `composeLeanDecl`'s `splitOn "∧"` (`Grammar.lean:1691–1725`) with pattern matching over `Formula`.
- **Direct wins:** Fixes `isDefEqProp "¬A ∧ B" "¬(A ∧ B)"` (`Formalize.lean:358`), `isAlreadyNormLean` (`Formalize.lean:95`), `(A ∪ B) \setminus C` (`Grammar.lean:254`), `targetIsNegation` (`Formalize.lean:593`), and unlocks `∃` and general `∀` cleanly.
- **Verification:** All existing `Basic`, `Adversarial` (50/50), and `CorpusEval` tests pass unchanged; add unit tests for `¬A ∧ B ≠ ¬(A ∧ B)`, alpha-equivalence, capture avoidance, and `(A ∪ B) \setminus C`.

### Priority 2: Wire `NodeId`, `DocumentRevision`, and Honest Correspondence End-to-End
- **Target:** `lean/Distill/Translate.lean`, `src/routes/app/lean/+page.svelte`, `src/lib/components/ProofStepNode.svelte`.
- **Change:**
  - Store `reconcileNodeIds` anchors (or content-hash keys `(declName, normalizedLeanTacticHash, occurrenceIdx)`) alongside `DocumentRevision` so authored English survives line shifts and is **automatically invalidated or marked `correspondence: 'disputed'`** whenever Lean code is edited directly in CodeMirror (`+page.svelte:1111`).
  - Tag `"Reword only"` entries (`+page.svelte:680`) with `correspondence: 'unverified_reword'` and render a subtle visual badge in `ProofStepNode.svelte` (fulfilling Spec I-1.2).
  - Fix `shiftUserMaps` (`+page.svelte:302`) so `delta === 0` still purges entries inside `[startLine, endLine]` on replacement.
- **Direct wins:** Closes the largest Spec violation (I-1.2, I-2.1, I-2.4) and prevents stale/misleading English on verified theorems.
- **Verification:** Add unit tests in `tests/lib/lean/englishDocument.test.ts` and E2E checks verifying that direct Lean edits and `"Reword only"` surface correspondence state honestly.

### Priority 3: Type-Directed Theorem & Justification Resolution via Lean's `Environment`
- **Target:** `lean/Distill/Bidirectional/Formalize.lean` (`justifyWithReason`, lines `1109–1523`) and `lean/Distill/Translate.lean` (`applyEnglishStepInTrees`, lines `707–724`).
- **Change:**
  - Replace the 8 hardcoded theorem-name checks (`Formalize.lean:1471–1513`) and blind `first | exact c | ...` tactic (`1520`) with a generic `Environment` lookup (`env.find? cName`) that inspects the theorem's `ConstantInfo.type` (or performs a lightweight dry-run tactic elaboration in `applyEnglishStepInTrees` against the live `MetavarContext`) before returning `.elaborated`.
  - Fix the 3 justification loopholes: (1) preserve `reason?` in `ParsedStep.ifThen` (`Grammar.lean:1004, 1025`), (2) validate `reason?` in post-closure `.conclude none reason? _` (`Formalize.lean:2574`), and (3) remove the unconstrained `findProofTerm` fallback in `transitivity` (`Formalize.lean:1419`).
  - Make bare `"by definition"` (`Grammar.lean:930–938`) generate candidates dynamically from the live `GoalContext` instead of hardcoded `x, A, B, hx`.
- **Direct wins:** Generalizes theorem citation to arbitrary user-defined and Mathlib/Distill lemmas without touching `Formalize.lean`, and eliminates splicing of broken Lean tactics.

### Priority 4: Compositional Clause Pipeline in `Grammar.lean`
- **Target:** `lean/Distill/Bidirectional/Grammar.lean` (`parseEnglishStep`, `splitCompoundClauses`, `parseEnglishSteps`).
- **Change:**
  - Split the 485-line `parseEnglishStep` waterfall into 3 small stages:
    1. **Recursive clause splitter** replacing 2-level unrolled `parseEnglishSteps` (`1414–1501`) with a bounded loop over a single `ClauseConnector` table (`so`, `hence`, `therefore`, `which means`, `; then`).
    2. **Unified anaphora & discourse table** deduplicating the 4 copies of `"the reverse inclusion"` / `"the converse"` (`1158, 1452, 1472, 1495`) and moving domain-specific phrases (`"universal property of intersection"`, `"empty set"`) into `ConceptSpec` registration rather than hardcoded lists.
    3. **Grammar-typed `ParsedStep`** extended with optional `reason?` on `ifThen`, explicit `suffices`, and `rewrite`.
- **Direct wins:** Cuts ~400 lines of duplicated string plumbing and makes adding new mathematical domains declarative via `distill_concept`.

### Priority 5: Unified `ProofFrame` Engine (Eliminating 5x Duplicated `cases` Logic + Adding `HaveFrame`)
- **Target:** `lean/Distill/Bidirectional/Formalize.lean` (`formalizeSingleParsedStep`, `formalizeEnglishStepFull`, `simulateGoalAfterCode`).
- **Change:**
  - Extract a single `openCasesFrame` helper shared by `.caseSplit`, `.introElement`, `.assumeProp`, and `.ifThen`, removing the 5 copy-pasted `cases ... with` blocks (`1835, 1857, 2014, 2071, 2705`).
  - Fix the `disjTerm` projection removal bug (`Formalize.lean:2709`) so splitting `hx.right` replaces `hx` with its unsplit sibling `hx.left` (matching `findProofTerm` lines `883–907`).
  - Pass per-sentence `sent` (not whole-paragraph `surface`) into `formalizeSingleParsedStep` (`Formalize.lean:2842`), fixing the `isIntermediateDeriveSurface` bug.
  - Generalize `SplitFrame` to `ProofFrame` with a `haveFrame` variant so multi-sentence local sub-lemmas and `suffices` blocks work compositionally.

### Priority 6: Preserve IR Atoms on Authored Steps & Lexer-Safe Document Renaming
- **Target:** `src/lib/components/ProofStepNode.svelte` (`182–188`), `src/lib/lean/englishDocument.ts` (`464–491`).
- **Change:**
  - In `ProofStepNode.svelte`, when displaying `customEnglish`, enrich math tokens with `AtomInfo` from the verified `step.text` (or `semanticTokens` from `Distill.inspect`) so authored English retains hover definitions and theorem links (Spec I-1.4).
  - In `renameSymbolInDocument` (`englishDocument.ts:464`), skip `/-! ... -/`, `/- ... -/`, `-- ...` comments, and `"..."` string literals so renaming a Lean declaration never corrupts English prose or `distill_citation` titles.

---

## Summary Priority Matrix

| # | Refactoring | Primary Risk Addressed | Est. Scope | Breaking Risk |
| --- | --- | --- | --- | --- |
| 1 | `Formula` AST + Pratt parser + capture-avoiding `isDefEq` | `¬A ∧ B ≡ ¬(A ∧ B)` bug, `isAlreadyNormLean` bug, `\setminus` bug, `∃`/`∀` gap | ~400 LOC new, -300 LOC removed | Low (behind same `Formalize` API) |
| 2 | Wire `NodeId`/`DocumentRevision` + honest `"Reword only"` & Lean-edit invalidation | Spec I-1.2/I-2.1/I-2.4 violations; stale English on verified proofs | ~200 LOC across `Translate.lean`, `+page.svelte`, `ProofStepNode.svelte` | Low (additive UI badge + map keying) |
| 3 | Type-directed `Environment` theorem check + close 3 justification loopholes | Hardcoded 8 lemma names; `ifThen` silent reason drop; broken tactic splicing | ~180 LOC in `Formalize.lean` & `Translate.lean` | Low (strictly improves precision) |
| 4 | Compositional clause pipeline + `ConceptSpec`-driven phrases | Monolithic 485-line `parseEnglishStep`; 4x duplicated anaphora; corpus overfitting | ~250 LOC refactor in `Grammar.lean` | Low (validated by 50/50 adversarial + corpus) |
| 5 | Unified `ProofFrame` + `HaveFrame` + fix `surface`/`disjTerm` bugs | 5x duplicated `cases` logic; multi-sentence `isIntermediateDeriveSurface` bug | ~150 LOC refactor in `Formalize.lean` | Low |
| 6 | IR-atom overlay on `customEnglish` + comment/string-safe `renameSymbolInDocument` | Spec I-1.4 violation; prose corruption on symbol rename | ~100 LOC in `ProofStepNode.svelte` & `englishDocument.ts` | Very Low |
