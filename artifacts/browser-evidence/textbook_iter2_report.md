# Wave 4 Final Live Browser Acceptance & Textbook Chapter Report (Cycle C)

**Date:** 2026-12-17  
**Repository:** `/home/spark/distill-bidirectional`  
**Mode:** Strict English-only (`DISTILL_LOCAL_SANDBOX=1` on `http://127.0.0.2:5179/app/lean`, Lean relay on `ws://127.0.0.1:8089/lean`)  
**Corpus:** Unmodified 10-section Elementary Set Theory chapter (`docs/bidirectional/corpus/textbook_chapter.md` via `tests/e2e/textbook_chapter_e2e.mjs` — zero sentence simplification)  
**Exported Lean Artifacts:**
- `artifacts/browser-evidence/exported_e2e_document.lean` (22-step authoring suite)
- `artifacts/browser-evidence/textbook_chapter_iter2_exported.lean` (10-section textbook chapter + editorial pass)
**Structured JSON Report:** `artifacts/browser-evidence/textbook_iter2_report.json`

## 1. Live Playwright Verification Suite Summary (All 4 Suites)

| Suite | Result | Page Errors | Independent `lake env lean` Check |
| --- | --- | --- | --- |
| `tests/e2e/section4_mathlive.mjs` | **9 / 9 PASS** | 0 | N/A |
| `tests/e2e/mathlive_extended.mjs` | **14 / 14 PASS** | 0 | N/A |
| `tests/e2e/section3_22step_authoring.mjs` | **22 / 22 PASS** | 0 | **EXIT 0** (`exported_e2e_document.lean`, 3,293 chars, 0 errors, 0 `sorry`, 0 `admit`, 0 `axiom`) |
| `tests/e2e/textbook_chapter_e2e.mjs` (Cycle C + Editorial) | **4/4 defs, 33/33 stmts compiled, 15/33 + 1 editorial verified, 5/5 editorial PASS** | 0 | **EXIT 1** (`textbook_chapter_iter2_exported.lean`, 11,564 chars, 2 errors, 20 `sorry`, 0 `admit`, 0 `axiom`) |

## 2. Textbook Chapter Progression: Baseline → Cycle A → Cycle C

| Metric | Baseline | Cycle A | Cycle C (Final) | Baseline → Cycle C Delta |
| --- | --- | --- | --- | --- |
| Passages created | 10 / 10 | 10 / 10 | **10 / 10** | 0 |
| Definitions created in Lean | 4 / 4 | 4 / 4 | **4 / 4** | 0 |
| Definitions compiled (`lake env lean`) | 0 / 4 | 1 / 4 | **4 / 4** (100%) | **+4** |
| Theorem statements created in UI | 30 / 33 | 33 / 33 | **33 / 33** (100%) | **+3** |
| Theorem statements degraded to `Concept` / syntax error | 8 / 33 | 0 / 33 | **0 / 33** (0%) | **-8** |
| Theorem statements compiled (`lake env lean`) | 19 / 33 | 28 / 33 | **33 / 33** (100%; +editorial = 34/34) | **+14** |
| Theorems showing `Verified` badge immediately in UI | 1 / 33 | 8 / 33 | **7 / 33** | **+6** |
| Theorems independently verified (`lake env lean`, 0 `sorry`, 0 errors) | 6 / 33 | 14 / 33 (+1 editorial) | **15 / 33** (+1 editorial = **16 / 34**) | **+9** |
| Independent editorial changes passed | N/A | 4 / 5 | **5 / 5** (100%) | — |
| Items with Lean jargon leaks (out of 47) | 45 / 47 | 7 / 47 | **1 / 47** | **-44** |
| Total clarification prompts | — | 32 | **27** | — |
| UI obstacles encountered | 0 | 0 | **0** | 0 |
| Exported `.lean` `sorry` count | 29 | 22 | **20** | **-9** |
| Exported `.lean` `admit` / `axiom` count | 0 / 0 | 0 / 0 | **0 / 0** | 0 / 0 |
| Full exported file `lake env lean` exit code | 1 | 1 | 1 (2 proof-body errors + 20 `sorry` proofs) | — |

### Independently Verified Textbook Declarations (`lake env lean`, 0 `sorry`, 0 errors)

**Definitions (4 / 4):**
1. `empty_set` (`Def 2.1`)
2. `universal_set` (`Def 2.2`)
3. `set_difference` (`Def 2.3`)
4. `Disjoint` (`Def 2.4`)

**Textbook Theorems (15 / 33) + 1 Editorial Corollary = 16 / 34:**
1. `Prop 2.3` (`set_difference_inclusion`)
2. `Prop 2.4` (`symmetry_of_disjointness`) — *newly verified in Cycle C*
3. `Thm 3.1` (`reflexivity_of_inclusion`)
4. `Thm 3.2` (`transitivity_of_inclusion`)
5. `Thm 4.1` (`antisymmetry_of_inclusion`)
6. `Thm 5.1a` (`left_intersection_inclusion`, renamed to `inter_incl_left` during editorial pass)
7. `Thm 5.1b` (`right_intersection_inclusion`)
8. `Thm 5.2` (`universal_property_of_intersection`)
9. `Thm 5.4` (`monotonicity_of_intersection`)
10. `Thm 6.1a` (`left_union_inclusion`)
11. `Thm 6.1b` (`right_union_inclusion`)
12. `Thm 6.2` (`universal_property_of_union`)
13. `Thm 6.4` (`monotonicity_of_union`)
14. `Thm 7.3` (`associativity_of_intersection`)
15. `Thm 10.4a` (`set_difference_disjointness`) — *newly verified in Cycle C*
16. Editorial corollary `mid_document_corollary` (`A ∩ B ⊆ A ∪ B`)

## 3. Independent Editorial Changes on the Authored Textbook Document (5 / 5 PASS)

Performed strictly in English-only mode after completing all 10 sections:

1. **Edit earlier theorem statement (`Thm 3.1` `reflexivity_of_inclusion` → `$A \subseteq B$`) — PASS:** Triggered invalidation (`Verified` → `Incomplete`) while unrelated theorem `left_intersection_inclusion` remained `Verified`.
2. **Repair edited theorem statement in English (`$A \subseteq A$`) — PASS:** Restored `reflexivity_of_inclusion` to `Verified`.
3. **Rename theorem (`left_intersection_inclusion` → `inter_incl_left`) — PASS:** Declaration renamed cleanly in the UI and exported Lean while preserving `Verified` status.
4. **Insert & prove new mid-document corollary (`Mid Document Corollary`: `For any sets $A$ and $B$, $A \cap B \subseteq A \cup B$.`) — PASS:** Inserted via `+ Insert here`, proved in one English sentence, reached `Verified`, and compiled independently with zero `sorry`.
5. **Delete + Undo/Redo on temporary mid-document passage — PASS:** Inserted, deleted, restored via `Undo`, and removed again via `Redo` (`added=true, deleted=true, restored=true, removedAgain=true`).

## 4. Remaining Diagnostic Details in `textbook_chapter_iter2_exported.lean`

- **2 proof-body Lean errors in the entire 38-declaration file:**
  1. Line 38 (`empty_set_is_a_subset_of_every_set` / `Prop 2.1`): `have h : a contradiction (False) := False.elim hx` → `error(lean.unknownIdentifier): Unknown identifier 'a'` (previously verified in Cycle A; statement itself compiles cleanly).
  2. Line 97 (`characterization_of_the_empty_set` / `Prop 4.3`): `exact h1` following `sorry` → `error: No goals to be solved`.
- **1 remaining Lean jargon leak (down from 45 → 7 → 1):**
  - `Prop 2.2` (`every_set_is_a_subset_of_the_universe`): `Unknown identifier`.
- **20 remaining `sorry` proofs:** Concentrated in prose-heavy multi-sentence universal-property/absorption/distributivity paragraphs, numbered cross-references (`Proposition 4.3`), and implicit `↔` direction-splitting.
