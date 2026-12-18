# Elementary Set Theory Textbook Chapter — End-to-End Browser Acceptance Baseline Report

**Corpus:** `docs/bidirectional/corpus/textbook_chapter.md` (10 sections, unmodified mathematical English)
**Interface:** `/app/lean` in strict **English-only mode** via Playwright (`tests/e2e/textbook_chapter_e2e.mjs`)
**Exported Lean:** `artifacts/browser-evidence/textbook_chapter_exported.lean`
**Machine-readable Telemetry:** `artifacts/browser-evidence/textbook_baseline_report.json`
**Browser Screenshots:** `artifacts/browser-evidence/textbook_01_sec1_2_defs.png` through `textbook_06_final_full_doc.png`

---

## Executive Summary & Exact Counts

| Metric | Count | Rate |
|---|---|---|
| **Passages authored** | **10 / 10** | 100.0% |
| **Definitions authored & compiled cleanly** | **0 / 4** | 0.0% (all 4 created as cards, 0 valid Lean) |
| **Theorem/Proposition statements compiled cleanly** (independent `lake env lean`) | **19 / 33** | 57.6% |
| **Theorem/Proposition proofs completely verified** (zero `sorry`, compiles cleanly in `lake env lean`) | **6 / 33** | 18.2% |
| **Theorems with valid statement, incomplete proof (`sorry`)** | **11 / 33** | 33.3% |
| **Theorems with valid statement, proof-body Lean error** | **2 / 33** | 6.1% (`Prop 4.2`, `Prop 4.3`) |
| **Theorems with statement parse/type error** | **14 / 33** | 42.4% (8 degraded to `Concept` cards with no proof editor) |
| **Clarification / rejection prompts encountered** | **22** | — |
| **Items with Lean jargon leaked in English-only mode** | **45 / 47** | 95.7% |
| **Full-file `lake env lean` on exported `.lean`** | **FAIL (exit 1)** | 33 errors, 11 warnings, 29 `sorry`, 0 `admit`, 0 `axiom` |

### The 6 Completely Verified Theorems (Zero `sorry`, Clean `lake env lean`)
1. **Thm 3.1** (`reflexivity_of_inclusion`) — 4-step incremental proof
2. **Thm 5.1a** (`left_intersection_inclusion`) — 3-step incremental proof
3. **Thm 5.2** (`universal_property_of_intersection`) — whole-paragraph proof
4. **Thm 6.1a** (`left_union_inclusion`) — concise 1-sentence proof
5. **Thm 6.1b** (`right_union_inclusion`) — concise 1-sentence proof
6. **Thm 6.4** (`monotonicity_of_union`) — multi-branch `cases` proof

---

## Top Root-Cause Failure Clusters (Prioritized for Wave 2)

### Cluster 1 — MathLive `smartFence` Parenthesis & Brace Corruption (6 theorems + Section 1 prose)
- **Impact:** Broke **6/6** theorems with parenthesized set expressions (`Thm 7.3`, `7.4`, `8.1`, `8.2`, `9.1`, `9.2`), plus Section 1 prose (`$\neg(x \in A)$`, `$\{x \mid P(x)\}$`).
- **Exact mechanism:** `MathTextInput.svelte` sets `el.smartFence = true`. When a user types `(A \cap B)`, typing `(` auto-inserts `)`. Typing `A` places `A` inside `(A)`, then `\cap` or `)` produces `(A) ∩ B)` — unmatched closing parentheses! Every single theorem containing `(` in a math expression became a Lean syntax error (`unexpected token ')'; expected ':=', 'where' or '|'`), causing Lean to drop the `theorem` and leave only `distill_citation`, which the UI rendered as a read-only **Concept** card with no proof editor.
- **Also observed under fast typing:** Typing `$` followed by LaTeX within `<80ms` races MathLive's shadow-DOM focus transition, scattering characters between the prose span and `<math-field>` and emitting `\text{...}` fragments.

### Cluster 2 — Definition Composer Emits Raw English Prose & Hardcodes `: Prop :=` (4/4 definitions)
- **Impact:** **0/4** definitions (`Def 2.1` Empty Set, `Def 2.2` Universal Set, `Def 2.3` Set Difference, `Def 2.4` Disjoint Sets) compiled.
- **Exact mechanism:**
  1. The `Definition` composer always emits `def <name> : Prop := ...`, even for set-valued definitions (`Set α`) like `∅ := {x | False}`, `U := {x | True}`, and `A \ B := {x | x ∈ A ∧ x ∉ B}`.
  2. Natural-language definition prose (`The empty set ∅ over α is the set with no elements: ∅ := {x | False}.`) is dumped verbatim into Lean (`def empty_set {α : Type} : Prop := The {x | False} over α is the set with no elements: {x | False}\coloneq{x|False}`), causing `Unknown identifier 'The'`, `\coloneq`, and `: ↔` syntax errors.
  3. Downstream impact: Because `emptySet`, `univSet`, `sdiff`, and `Disjoint` were never validly defined or registered as vocabulary/notation, `Prop 2.1`, `2.2`, `2.3`, `2.4`, `10.3`, `10.4a`, `10.4b`, and `10.5` all lacked the defined concepts/notations.

### Cluster 3 — Theorem Statement Parser Gaps on Textbook Quantifiers, Natural Predicates, Set Difference, and Primed Variables (8 theorems)
- **Impact:** Broke **8** theorem statements (`Prop 2.1`, `2.2`, `2.3`, `2.4`, `Thm 10.3`, `10.4a`, `10.4b`, `10.5`).
- **Exact unsupported/misinterpreted constructs:**
  1. **`For every set $A$, ...`** (`Prop 2.1`, `Prop 2.2`) emitted invalid Lean `: ∀ set A, ...` (whereas `For any set $A$, ...` in `Thm 3.1` worked!).
  2. **Natural-language binary predicate `$A$ and $B$ are disjoint`** (`Prop 2.4`, `Thm 10.3`, `10.4a`, `10.5`) was parsed as `(h1 : A) (h2 : B are disjoint)` or `B ∧ A are disjoint` (conjoining `A` and `B` as propositions!).
  3. **Set difference `$A \setminus B$`** inside `⊆` or `=` (`Prop 2.3`, `Thm 10.4b`): expanded inline to `{x | x ∈ A ∧ x ∉ B ⊆ } A` and `{x | x ∈ A ∧ x ∉ B = {x} | False}` — misplacing the closing `}` across the outer binary operator!
  4. **Primed variables `$A', B'$`** (`Thm 10.5`): MathLive serialized `A'` as `A^{\prime}`, which was emitted verbatim into Lean binders `(A B A^{\prime} B^{\prime} : Set α)` -> `unexpected token '^'`.
  5. **Multi-part theorems** (`Thm 5.1`, `Thm 6.1`, `Thm 10.4`): No UI or parser support for numbered multi-part statements (`1. ... 2. ...`); had to be split into `a`/`b` declarations.

### Cluster 4 — Cross-Reference / Theorem-Number Citations & Principle of Extensionality Phrasing (7 theorems)
- **Impact:** Broke proofs of `Thm 4.1`, `Prop 4.2`, `Prop 4.3`, `Thm 5.3`, `Thm 6.3`, `Thm 7.1`, `Thm 7.2`, `Thm 10.1`, `Thm 10.2`.
- **Exact mechanism:**
  1. **Numbered textbook citations** (`by Theorem 5.1`, `by Proposition 2.1`, `by Theorem 3.1`, `by Theorem 5.2`, `by Theorem 6.1`) cannot be resolved because declarations are only registered under their title slug (`left_intersection_inclusion`, `reflexivity_of_inclusion`), not section/theorem numbers or descriptive aliases (`left union inclusion`, `right intersection inclusion`, `universal property of intersection`).
  2. **Extensionality phrasing**: `This follows directly from the Principle of Extensionality applied to the two given inclusions $A \subseteq B$ and $B \subseteq A$` (`Thm 4.1`) was treated as citing an unknown fact instead of invoking `Set.ext`.
  3. **Parenthetical justification inside a compound sentence**: `since $A \subseteq A$ (Theorem 3.1)` or `we have $A \subseteq B \cup A$ (right union inclusion)` caused the parser to include `(Theorem 3.1)` or `(right union inclusion)` inside the mathematical formula!

### Cluster 5 — Proof Step Idioms & Branching / Goal-Switching Gaps (6 theorems)
- **Impact:** Broke proofs of `Thm 3.2`, `Prop 4.2`, `Prop 4.3`, `Thm 5.1b`, `Thm 5.4`, `Thm 6.2`, `Thm 10.1`, `Thm 10.2`.
- **Exact mechanism:**
  1. **`Applying $B \subseteq C$ to $x \in B$, we obtain $x \in C$`** (`Thm 3.2`): parsed `"B ⊆ C to x ∈ B"` as a single cited fact!
  2. **`Extracting the second conjunct gives $x \in B$`** (`Thm 5.1b`): failed to strip the prose lead-in (`Extracting the second conjunct gives`) and tried to prove a claim containing the English words.
  3. **`Combining these, $x \in C \cap D$`** (`Thm 5.4`): treated `"these"` as a lemma/hypothesis name (`I couldn't find or apply 'these'`).
  4. **`Case 1: $x \in A$. ...` / `Case 2: $x \in B$. ...`** (`Thm 6.2`): after `By definition of union, either $x \in A$ or $x \in B$`, the system emitted `have h : x ∈ A ∨ x ∈ B := hx` without opening a `cases` split, so `Case 1: $x \in A$` was rejected as an unproven claim `x ∈ A`!
  5. **Iff (`↔`) proofs without an explicit split step** (`Thm 10.1`, `Thm 10.2`): starting directly with `Suppose $A \subseteq B$...` on a `P ↔ Q` goal was rejected (`The current goal (A ⊆ B ↔ A ∩ B = A) is not an implication or subset`) instead of implicitly opening the `→` branch (`constructor`).
  6. **Malformed `have` emission on prose-heavy steps** (`Prop 4.2`, `Prop 4.3`): `Prop 4.2` emitted `have h1 : Substituting B for A, it suffices to show B ⊆ B ∧ B ⊆ B, of which := ...` (invalid Lean!), and `Prop 4.3` emitted `sorry` *before* `exact h1` (`No goals to be solved`).

### Cluster 6 — Lean Jargon Leakage & UI/Feedback Obstacles (45/47 items)
- **Lean jargon leaked in English-only mode:**
  1. `sorry` rendered verbatim in red pill chips inside Definition and Theorem cards (`empty_set holds when sorry.`, `Then sorry and sorry.`).
  2. Raw Lean compiler errors shown directly in the **Feedback** pane: `Unknown identifier 'The'`, `unexpected token 'with'; expected command`, `failed to synthesize instance`, `Application type mismatch`, `Failed to infer type of binder`.
  3. Raw LaTeX leaked into permission prompts (`definition means \mathrm{True}`).
- **UI & performance obstacles:**
  1. **Silent badge lag**: With 15+ declarations, Lean elaboration takes 1–3 seconds; `Thm 5.1a`, `5.2`, `6.1a`, `6.1b`, `6.4` all verified cleanly in Lean (`0 sorry`), yet the UI badge was still `Incomplete` 350ms after input cleared.
  2. **Degraded Concept cards**: When a theorem statement has a Lean syntax error, the card silently turns into a read-only `Concept` card (`Cited as "by ..."`) with **no proof editor** and **no inline statement error message** on the card itself — the user must hunt through 30–58 errors in the global Feedback pane.
  3. **Scroll jump on `+ Add to document`**: Clicking `+ Add to document` scrolls the document pane back to `top: 0` (top of Section 1!), forcing the user to scroll down past 30+ declarations every time they add a theorem in Sections 5–10.
  4. **Global Feedback pane noise**: Errors from Section 2 definitions (`Unknown identifier 'The'`) stay pinned at the top of the Feedback pane for the entire rest of the chapter (growing to 58 errors), obscuring diagnostics for the current theorem in Section 10.
  5. **Enterprise Chromium download block**: `Export .lean` blob download is blocked by enterprise policy (`localStorage` fallback was required to retrieve the exported `.lean` file in automated testing).

---

## Complete Section-by-Section & Item-by-Item Audit (All 10 Sections)

### Section 1: Introduction and Notation
| Item | Status | Notes |
|---|---|---|
| `Sec1-Prose` | Passage created | MathLive `smartFence` mangled `$\neg(x \in A)$` to `$\neg(x)\in A)$` and `$\{x \mid P(x)\}$` merged with following prose (`\{x\mid P(x)\}.Frommembershipalonewebuildinclusion`). |

### Section 2: Definitions and Basic Properties of Inclusion
| Item | Kind | Statement (Lean) | Proof (Lean) | Exact Failure Reason / Notes |
|---|---|---|---|---|
| `Sec2-Prose` | Passage | Created | — | Clean. |
| `Def 2.1` (`Empty Set`) | Definition | **FAIL** (`STMT_ERROR`) | N/A | Emitted `def empty_set {α : Type} : Prop := The {x | False} over α is the set with no elements: {x | False}\coloneq{x|False}`. Raw English prose + `: Prop` instead of `Set α` + `\coloneq`. Rendered in UI as `empty_set holds when sorry.` |
| `Def 2.2` (`Universal Set`) | Definition | **FAIL** (`STMT_ERROR`) | N/A | Emitted `def universal_set {α : Type} : Prop := The universal set U over α is the set containing α: U\coloneq{x|True} ⊆`. Rendered as `universal_set holds when sorry.` |
| `Def 2.3` (`Set Difference`) | Definition | **FAIL** (`STMT_ERROR`) | N/A | Emitted `def set_difference {α : Type} (A B : Set α) (that : α) : Prop := Given sets A ∧ B, A\setminus B is the set of elements that ∈ A but not to B: A\setminus B\coloneq{x| x ∈ A ∧ x ∉ B}`. Spurious `(that : α)` binder! |
| `Def 2.4` (`Disjoint Sets`) | Definition | **FAIL** (`STMT_ERROR`) | N/A | Emitted `def disjoint_sets {α : Type} (A B : Set α) : Prop := Two sets A ∧ B are disjoint ... \mathrm{Disjoint(A,)}B): ↔ ∀ x,x ∈ A → x ∈ B → False`. Raw prose + MathLive `smartFence` mangled `(A, B)` to `(A,)}B)`. |
| `Prop 2.1` (`Empty Set Is a Subset of Every Set`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** | Statement: `For every set $A$` emitted `: ∀ set A, {x | False} ⊆ A` (`don't know how to synthesize implicit argument α`). Proof rejected: `"The definition of the empty set does not justify False from the current hypotheses."` |
| `Prop 2.2` (`Every Set Is a Subset of the Universe`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** | Statement: `For every set $A$` emitted `: ∀ set A, A ⊆ U` (`Failed to infer type of binder 'set'`). Step 2 rejected: `"I couldn't find or apply 'definition means \mathrm{True}'..."`. Step 3 emitted broken `have h : we conclude x ∈ U := ...`. |
| `Prop 2.3` (`Set Difference Inclusion`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (not created in UI) | Statement: `A \setminus B ⊆ A` expanded to `{x | x ∈ A ∧ x ∉ B ⊆ } A` (`unexpected token '}'`). Card did not render as a theorem. |
| `Prop 2.4` (`Symmetry of Disjointness`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (not created in UI) | Statement: `if $A$ and $B$ are disjoint, then $B$ and $A$ are disjoint` emitted `(h1 : A) (h2 : B are disjoint) : B ∧ A are disjoint`. |

### Section 3: Reflexivity and Transitivity of Inclusion
| Item | Kind | Statement (Lean) | Proof (Lean) | Exact Failure Reason / Notes |
|---|---|---|---|---|
| `Sec3-Prose` | Passage | Created | — | Clean. |
| `Thm 3.1` (`Reflexivity of Inclusion`) | Theorem | **PASS** | **VERIFIED (0 sorry)** | All 4 incremental steps accepted; compiled cleanly in `lake env lean` (`intro x; intro hx; have h : x ∈ A := hx; exact hx`). |
| `Thm 3.2` (`Transitivity of Inclusion`) | Theorem | **PASS** | **FAIL** (`sorry`) | Whole-paragraph proof failed on `"Applying $B \subseteq C$ to $x \in B$, we obtain $x \in C$"` -> Prompt: `"The cited fact (B ⊆ C to x ∈ B) is not established in the current proof context."` |

### Section 4: Equality by Mutual Inclusion
| Item | Kind | Statement (Lean) | Proof (Lean) | Exact Failure Reason / Notes |
|---|---|---|---|---|
| `Sec4-Prose` | Passage | Created | — | Clean. |
| `Thm 4.1` (`Antisymmetry of Inclusion`) | Theorem | **PASS** | **FAIL** (`sorry`) | Concise proof failed -> Prompt: `"The cited fact (the Principle of Extensionality applied to the two given inclusions A ⊆ B ∧ B ⊆ A) is not established in the current proof context."` |
| `Prop 4.2` (`Characterization of Set Equality`) | Theorem | **PASS** | **FAIL** (`STMT_OK_PROOF_ERR`) | Step 1 (`We prove both directions...`) opened `constructor` cleanly! Step 2 emitted broken Lean `have h1 : Substituting B for A, it suffices to show B ⊆ B ∧ B ⊆ B, of which := ...` (`unexpected token ','`). Step 3 rejected because branch 1 wasn't closed (`The current goal (A ⊆ B ∧ B ⊆ A) is not an implication or subset`). |
| `Prop 4.3` (`Characterization of the Empty Set`) | Theorem | **PASS** | **FAIL** (`STMT_OK_PROOF_ERR`) | Step 1 opened `constructor` and proved `have h1 : A ⊆ {x | False} := fun _ hx => h ▸ hx` but left an extra `sorry` before `exact h1` (`No goals to be solved`). Step 2 rejected: `"I couldn't find or apply 'Proposition 2.1' in the current proof context."` |

### Section 5: Properties of Intersections
| Item | Kind | Statement (Lean) | Proof (Lean) | Exact Failure Reason / Notes |
|---|---|---|---|---|
| `Sec5-Prose` | Passage | Created | — | Clean. |
| `Thm 5.1a` (`Left Intersection Inclusion`) | Theorem | **PASS** | **VERIFIED (0 sorry)** | Split from multi-part Thm 5.1. All 3 incremental steps formalized cleanly (`intro x hx; have h : x ∈ A ∧ x ∈ B := hx; have h1 : x ∈ A := hx.left; exact h1`). |
| `Thm 5.1b` (`Right Intersection Inclusion`) | Theorem | **PASS** | **FAIL** (`sorry`) | Steps 1–2 succeeded; Step 3 (`Extracting the second conjunct gives $x \in B$. Hence $A \cap B \subseteq B$.`) rejected: `"I understood your claim (Extracting the second conjunct gives x ∈ B), but couldn't justify it automatically..."` |
| `Thm 5.2` (`Universal Property of Intersection`) | Theorem | **PASS** | **VERIFIED (0 sorry)** | Entire 4-sentence whole-paragraph proof formalized and verified cleanly in one shot! |
| `Thm 5.3` (`Idempotence of Intersection`) | Theorem | **PASS** | **FAIL** (`sorry`) | Concise lemma-based proof rejected: `"Even though A ⊆ A holds, it does not justify the universal property of ∩ (Theorem 5.2) gives A ⊆ A ∩ A."` |
| `Thm 5.4` (`Monotonicity of Intersection`) | Theorem | **PASS** | **FAIL** (`sorry`) | Steps 1–5 all succeeded cleanly (`intro x hx; have h ...; have h3 ...; have h4 ...`), failing only on Step 6 (`Combining these, $x \in C \cap D$, so $A \cap B \subseteq C \cap D$.`) -> Prompt: `"I couldn't find or apply 'these' in the current proof context."` |

### Section 6: Properties of Unions
| Item | Kind | Statement (Lean) | Proof (Lean) | Exact Failure Reason / Notes |
|---|---|---|---|---|
| `Sec6-Prose` | Passage | Created | — | Clean. |
| `Thm 6.1a` (`Left Union Inclusion`) | Theorem | **PASS** | **VERIFIED (0 sorry)** | Split from multi-part Thm 6.1. Concise 1-sentence proof verified cleanly (`intro x hx; have h : x ∈ A ∨ x ∈ B := Or.inl hx; exact h`). |
| `Thm 6.1b` (`Right Union Inclusion`) | Theorem | **PASS** | **VERIFIED (0 sorry)** | Split from multi-part Thm 6.1. Concise 1-sentence proof verified cleanly (`intro x hx; have h : x ∈ A ∨ x ∈ B := Or.inr hx; exact h`). |
| `Thm 6.2` (`Universal Property of Union`) | Theorem | **PASS** | **FAIL** (`sorry`) | Step 1 emitted `intro x hx; have h : x ∈ A ∨ x ∈ B := hx` without splitting cases; Steps 2–3 (`Case 1: $x \in A$...`, `Case 2: $x \in B$...`) rejected as unproven claims `x ∈ A` and `x ∈ B`. |
| `Thm 6.3` (`Idempotence of Union`) | Theorem | **PASS** | **FAIL** (`sorry`) | Concise lemma-based proof rejected: `"The cited fact (A ⊆ A (Theorem 3.1)) is not established in the current proof context."` |
| `Thm 6.4` (`Monotonicity of Union`) | Theorem | **PASS** | **VERIFIED (0 sorry)** | Multi-branch `If $x \in A$, then ...` / `If $x \in B$, then ...` proof formalized and verified cleanly (`cases hx with | inl ... | inr ...`)! |

### Section 7: Commutativity and Associativity
| Item | Kind | Statement (Lean) | Proof (Lean) | Exact Failure Reason / Notes |
|---|---|---|---|---|
| `Sec7-Prose` | Passage | Created | — | Clean. |
| `Thm 7.1` (`Commutativity of Intersection`) | Theorem | **PASS** | **FAIL** (`sorry`) | Lemma-based proof with local universal observation (`for any sets X and Y... by Theorem 5.1`) rejected: `"I couldn't find or apply 'Theorem 5.1' in the current proof context."` |
| `Thm 7.2` (`Commutativity of Union`) | Theorem | **PASS** | **FAIL** (`sorry`) | Whole-paragraph proof rejected: `"I understood your claim (A ⊆ B ∪ A (right ∪ inclusion) ∧ B ⊆ B ∪ A (left ∪ inclusion)), but couldn't justify it automatically..."` |
| `Thm 7.3` (`Associativity of Intersection`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (Concept card) | MathLive `smartFence` produced `(A) ∩ B) ∩ C = A ∩ (B) ∩ C)` -> `unexpected token ')'`. Degraded to Concept card (no proof editor). |
| `Thm 7.4` (`Associativity of Union`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (Concept card) | MathLive `smartFence` produced `(A) ∪ B) ∪ C = A ∪ (B) ∪ C)` -> `unexpected token ')'`. Degraded to Concept card (no proof editor). |

### Section 8: Absorption Laws
| Item | Kind | Statement (Lean) | Proof (Lean) | Exact Failure Reason / Notes |
|---|---|---|---|---|
| `Sec8-Prose` | Passage | Created | — | Clean. |
| `Thm 8.1` (`Intersection Absorption`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (Concept card) | MathLive `smartFence` produced `A ∩ (A) ∪ B) = A` -> `unexpected token ')'`. Degraded to Concept card. |
| `Thm 8.2` (`Union Absorption`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (Concept card) | MathLive `smartFence` produced `A ∪ (A) ∩ B) = A` -> `unexpected token ')'`. Degraded to Concept card. |

### Section 9: Distributive Laws
| Item | Kind | Statement (Lean) | Proof (Lean) | Exact Failure Reason / Notes |
|---|---|---|---|---|
| `Sec9-Prose` | Passage | Created | — | Clean. |
| `Thm 9.1` (`Intersection Distributes over Union`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (Concept card) | MathLive `smartFence` produced `A ∩ (B) ∪ C) = (A) ∩ B) ∪ (A) ∩ C)` -> `unexpected token ')'`. Degraded to Concept card. |
| `Thm 9.2` (`Union Distributes over Intersection`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (Concept card) | MathLive `smartFence` produced `A ∪ (B) ∩ C) = (A) ∪ B) ∩ (A) ∪ C)` -> `unexpected token ')'`. Degraded to Concept card. |

### Section 10: Characterizations of Inclusion and Applications
| Item | Kind | Statement (Lean) | Proof (Lean) | Exact Failure Reason / Notes |
|---|---|---|---|---|
| `Sec10-Prose` | Passage | Created | — | Clean. |
| `Thm 10.1` (`Intersection Characterization of Inclusion`) | Theorem | **PASS** | **FAIL** (`sorry`) | Step 1 rejected (`I couldn't find or apply 'Theorem 5.1'`); Step 2 rejected (`The current goal (A ⊆ B ↔ A ∩ B = A) is not an implication or subset`). |
| `Thm 10.2` (`Union Characterization of Inclusion`) | Theorem | **PASS** | **FAIL** (`sorry`) | Both steps rejected (`The cited fact (B ⊆ B (Theorem 3.1)) is not established in the current proof context.`). |
| `Thm 10.3` (`Disjointness Characterized by Empty Intersection`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (Concept card) | Emitted `(h : only if A ∩ B = {x | False}) : ∀ sets A B, A ∧ B are disjoint ↔ A ∩ B = {x | False}` (`unexpected token 'if'`). Degraded to Concept card. |
| `Thm 10.4a` (`Set Difference Disjointness`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (`sorry`) | Split from multi-part Thm 10.4. Emitted `{x | x ∈ A ∧ x ∉ B} ∧ B are disjoint` (`Application type mismatch`). UI rendered goal as `sorry and sorry`. |
| `Thm 10.4b` (`Set Difference Empty When Subset`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (Concept card) | Split from multi-part Thm 10.4. Emitted `{x | x ∈ A ∧ x ∉ B = {x} | False}` (`unexpected token '}'`). Degraded to Concept card. |
| `Thm 10.5` (`Hereditary Property of Disjointness`) | Theorem | **FAIL** (`STMT_ERROR`) | **FAIL** (not created in UI) | Emitted `(A B A^{\prime} B^{\prime} : Set α) (h1 : A) (h2 : B are disjoint) ... : A^{\prime} ∧ B^{\prime} are disjoint` (`unexpected token '^'`). |

---

## Independent `lake env lean` Verification Result

- **Command:** `cd /home/spark/distill-bidirectional/lean && lake env lean /home/spark/distill-bidirectional/artifacts/browser-evidence/textbook_chapter_exported.lean`
- **Exit code:** `1`
- **Diagnostics:** **33 errors**, **11 warnings**
- **Placeholders:** **29 `sorry`**, **0 `admit`**, **0 `axiom`**
- **File size:** 267 lines, 11,271 bytes
