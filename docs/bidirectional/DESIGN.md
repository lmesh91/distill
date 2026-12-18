# Distill Bidirectional Architecture Design

**Status:** Phase 2 & Phase 3 Design Checkpoint (awaiting review before Phase 4 implementation)
**Base Branch:** `lmesh/interactivity` (`6f171e6`) → working branch `lmesh/bidirectional`
**Governing Authority:** [`CONSTITUTION.md`](../../CONSTITUTION.md) and [`SPECIFICATION.md`](SPECIFICATION.md)

---

## 1. Executive Summary

This document specifies a clean-slate rebuild of Distill's bidirectional **English ↔ Lean 4** architecture. The central conclusion of our Phase 1 prior-art investigation is:

> **Nearly all of Distill's formalization, proof-state management, incremental checking, name resolution, and type inference can be implemented by extending Lean 4.36.0 directly—without building a parallel parser, typechecker, or mutable goal-graph database.**

Specifically:
1. **Single Source of Truth:** One valid Lean 4 buffer where `distill theorem ... proof ...` declarations and controlled-English tactics are **native Lean 4 syntax and elaborators** (`@[incremental] CommandElab` + `elab_rules : tactic`). English and Lean tactics coexist freely inside the same `by` / `proof` block.
2. **Unified Derived Semantic Model (Not a Separate Mutable Goal Graph):** Instead of storing authored proofs inside a separate mutable goal graph (which breaks during live typing and duplicates Lean's `MetavarContext`), Lean's `Distill.inspect` RPC projects a **Lean-Anchored `ProofDocument`** on every elaboration: a syntax-anchored `ProofTree` (with persistent structural `DocumentId`s that survive errors) overlaid with a **Goal-DAG & Provenance layer** extracted directly from `InfoTree`, `TacticInfo`, `MetavarContext` (`eAssignment` + `dAssignment`), `FVarAliasInfo`, and `Expr.getUsedConstants`.
3. **Shared Bidirectional Registry (`@[distill_name]`, `@[distill_lemma]`):** A single `SimpleScopedEnvExtension` maps mathematical concepts and theorems bidirectionally between Lean `Name`s and English phrases—powering both English parsing/elaboration (`by the definition of subset`) and Lean→English informalization.
4. **Unified Obsidian-Inspired Frontend:** A single `<DistillDocumentEditor>` built on **CodeMirror 6 Live Preview** + **KaTeX** widgets + **Svelte 5** (already in `package.json`), rendering theorems as textbook callouts and proofs as live-editable prose with inline math, per-step English ↔ Lean switching, collapsible detail layers, definition hover popovers, and a live `ProofContext` panel.
5. **Core Size Budget:** The existing `lean/Distill/` on `lmesh/interactivity` is already 7,409 lines (driven primarily by a 1,386-line `Render.lean` and multi-pass informalizer boilerplate). The rebuilt core targets **~3,500–4,800 lines total** (Lean core + shared TS document model), staying well within the 7,000-line ceiling.

---

## 2. Phase 1 Prior-Art Research Findings

We inspected the actual source code of four foundational systems plus Lean 4's compiler internals (`Lean/Elab/InfoTree`, `Lean/MetavarContext.lean`, `Lean/PrettyPrinter/Delaborator`) and modern mathematical document editors.

### 2.1 Verbose Lean 4 (`PatrickMassot/verbose-lean4`)
- **Mechanisms inspected:** `Verbose/Tactics/Common.lean`, `Verbose/Tactics/Statements.lean`, `Verbose/Tactics/Since.lean`, `Verbose/English/Common.lean`, `Verbose/Infrastructure/{Extension,HelpInfrastructure,Multilingual}.lean`.
- **What works well & should be reused conceptually:**
  - **`expandStxMolecules` (`Common.lean:25–125`):** A ~60-line pure Lean meta-macro that splits multi-word English strings into token groups while marking common English words (`"a"`, `"the"`, `"of"`, `"by"`) as non-reserved (`&"..."`), preventing keyword collisions with math variable names like `a`.
  - **Incremental statement elaboration (`Statements.lean:48–103`):** `@[incremental]` `CommandElab` using `SimpleMacroExpandedSnapshot` and `withNarrowedArgTacticReuse` so English theorem commands retain Lean 4's incremental tactic reuse.
  - **Canonical syntax marking (`TSyntax.mkInfoCanonical`):** Attaches hover info and diagnostics cleanly to the user-authored English tactic span.
  - **Filtered goal diagnostics (`ppGoalFiltered`):** Hides irrelevant local hypotheses when reporting why a justification failed.
  - **`DiscrTree` pattern registries (`HelpInfrastructure.lean`):** $O(\text{depth})$ lookup on `Expr` shapes for extensible rendering/suggestions.
- **What we reject:** Full Mathlib dependency (`linarith`, `ring`, `abel`, `field_simp`, `ProofWidgets`), rigid fixed-arity phrase categories (`facts` capped at 4), `unsafe evalConst` registries, and one-way-only design (no Lean→English informalization).

### 2.2 Natural Lean (`medovina/natural_lean`)
- **Mechanisms inspected:** `Natural/Util.lean`, `Natural/Init.lean`, `Natural/Grammar.lean`, `Natural/Decl.lean`, `Natural/Proof.lean`, `Natural/Prop.lean`.
- **What works well & should be reused conceptually:**
  - **`SimpleScopedEnvExtension` + `checkStackTopEnv` (`Init.lean:15–43`, `Util.lean:129–138`):** Safe, `.olean`-persisted, namespace-scoped lexicon mapping English phrases to `(Category, Name)`—usable both during parsing and in reverse during informalization.
  - **Mathlib-free automation (`Util.lean:570–633`):** Leverages Lean 4's built-in `grind` and `solve_by_elim` instead of importing Mathlib.
  - **Period-safe numeral lexing (`rawNumLitNoAntiquot`):** Prevents `"5."` at the end of an English sentence from lexing as a float literal.
- **What we reject:** Monolithic whole-theorem `elab_top` compilation to term mode (destroys interactive tactic-by-tactic InfoView and incremental checking), closed arithmetic/set `expr` grammar (cannot express arbitrary Lean terms), and heuristic scope-nesting (`infer_blocks`).

### 2.3 Waterproof (`impermeable/waterproof-vscode`, `waterproof-editor`, `rocq-waterproof`)
- **Mechanisms inspected:** `waterproof-editor/src/schema/schema.ts`, `mapping/mapping.ts`, `markup-views/switchable-view/SwitchableView.ts`, `rocq-waterproof/theories/Util/Goals.v`, `rocq-waterproof/src/waterprove.ml`.
- **What works well & should be reused conceptually:**
  - **Mandatory justification check (`rwaterprove` / `must_use` in `waterprove.ml`):** Rejects `"Since H, we have P"` if the synthesized proof term does not actually depend on `H`—preventing misleading or vacuous justifications.
  - **Pedagogy/automation shields:** Bounding automation so steps stay faithful to stated reasoning rather than silently proving unrelated goals.
  - **Block-level render-on-blur / edit-on-focus:** Textbook appearance when reading, raw editing when focused.
- **What we reject:** Hard ProseMirror prose-vs-code cell split with a separate regex parser and `Mapping`/`NodeUpdate` serializer (re-serializing on structural edits churns LSP incremental elaboration and creates dual-buffer sync bugs).

### 2.4 LeanDojo (`lean-dojo/LeanDojo`) & Lean 4 Compiler Internals
- **Mechanisms inspected:** `ExtractData.lean`, `Lean4Repl.lean`, and Lean 4 core (`Lean/Elab/InfoTree/{Types,Util}.lean`, `Lean/MetavarContext.lean`, `Lean/PrettyPrinter/Delaborator/Basic.lean`, `Lean/Util/FoldConsts.lean`).
- **Key findings for Distill's extraction & provenance:**
  - **True Goal DAG requires `eAssignment` + `dAssignment`:** LeanDojo's string-diff approach (`stateBefore != stateAfter`) loses branching parentage. Lean's `MetavarContext` stores both direct assignments (`eAssignment`) and delayed metavariable assignments (`dAssignment`, created by `intro`, `have`, `let`, `cases`). Calling `Lean.Meta.collectMVars` across both gives the exact parent-goal → child-subgoals hyperedge and partial proof term.
  - **Macro pruning via `InfoTree.visitM` `preNode`:** Both outer English tactics and their expanded inner tactics emit `TacticInfo`. Stopping at outermost canonical `TacticInfo` prevents duplicate steps.
  - **Hypothesis lineage via `FVarAliasInfo`:** Tracks cleared/recreated `FVarId`s across `cases` and `match`.
  - **Complete premise provenance via `Expr.getUsedConstants`:** Captures implicit lemmas used inside automation (`grind`, `simp`, `ext`), complementing surface `TermInfo` spans.
  - **Semantic hover atoms via `PrettyPrinter.delabCore`:** Returns `(Term × SubExpr.PosMap Elab.Info)` so rendered math expressions keep exact semantic provenance.
  - **`MVarId`/`FVarId` are strictly ephemeral:** Allocated from `NameGenerator` on every elaboration; any edit above shifts all downstream IDs. Persistent step identities MUST use structural paths (`decl:<name>/s:0/b:1/s:2`) + content anchors.

### 2.5 Frontend Editor Frameworks
We evaluated **CodeMirror 6 (Obsidian Live Preview)** vs. **ProseMirror/TipTap** vs. **Custom Svelte 5 Blocks**:

| Criterion | CodeMirror 6 (Live Preview) | ProseMirror / TipTap | Custom Svelte 5 Blocks |
| :--- | :--- | :--- | :--- |
| **Source of truth** | Single `.lean` text buffer (`EditorState.doc`) | Typed tree + `.lean` serializer + offset map | Reactive `$state` array |
| **Undo/redo & rapid edits** | Native `@codemirror/commands` history; zero desync | Tree history; mid-typing syntax breaks serialization | Must reimplement cross-block history & selection |
| **Lean `(line, col)` alignment** | Exact 1-to-1 with LSP & `InfoTree` | Fragile PM-pos ↔ Lean offset map | Fragile per-block line offset tracking |
| **Per-step English ↔ Lean** | Atomic CM6 `Transaction` replacing step span | Node-type swap + full re-serialization | Brittle on 1-to-many tactic/sentence spans |
| **Bundle / Complexity** | Already in `package.json`; lowest core complexity | +80 KB+ core + Svelte `NodeView` glue | Highest long-term editing maintenance cost |

**Decision:** CodeMirror 6 Live Preview + KaTeX widgets + Svelte 5 host shell.

---

## 3. Phase 2: Backend Architecture Design

### 3.1 Critical Evaluation of the Proposed Goal-Graph Architecture

The initial Architecture Document proposes making a **goal graph** the primary source of truth, with sections choosing whether to base themselves on English or Lean. We evaluated this critically against Lean 4's internals and `CONSTITUTION.md`:

- **Why a mutable Goal Graph should NOT be the primary source of truth:**
  1. *Edits break the graph before Lean elaborates:* While typing, a proof routinely has syntax errors or incomplete steps. `InfoTree` and `MetavarContext` are partial or absent downstream of an error, and `MVarId`s regenerate on every keystroke. Keying authored text to a goal graph risks losing user text or inventing a parallel partial-elaboration engine.
  2. *Dual-source-of-truth synchronization tax:* Persisting a separate goal graph alongside `.lean` source reintroduces the exact serializer/offset-mapping fragility seen in Waterproof, and breaks compatibility with ordinary Lean files (`CONSTITUTION.md` §5, `SPECIFICATION.md` I-6.3).
  3. *Size & complexity overhead:* A separate mutable graph store + bidirectional serializer would add thousands of lines duplicating Lean's own `Syntax` + `MetavarContext`.

- **The Simpler, Stronger Architecture (Preserving Every Goal of the Architecture Document):**
  - **Primary Source of Truth = One Lean 4 Document** containing standard Lean declarations, `distill theorem ... proof ...` declarations, and proofs that freely mix Lean tactics and Distill English tactics.
  - **Unified Derived Semantic Model = `DocumentModel` (`ProofTree` + `GoalDAG` Overlay):** Computed on every elaboration by Lean's `Distill.inspect` RPC:
    - The **`ProofTree`** is anchored to the parsed `Syntax` (tolerant of errors, stable `DocumentId`s).
    - The **`GoalDAG` overlay** is computed from `InfoTree` + `MetavarContext` (`eAssignment`, `dAssignment`, `FVarAliasInfo`, `Expr.getUsedConstants`).
    - Because English tactics *are* Lean tactics executing in `TacticM`, English-originated and Lean-originated steps produce **identical** `ProofStep`, `GoalContext`, `GoalDAG`, and `VerificationSummary` nodes.
    - Switching a step between English and Lean is a localized, undoable text edit on that step's exact `SourceSpan` in the single buffer, immediately re-verified by Lean.

```
┌──────────────────────────────────────────────────────────────────────┐
│                   Single Source of Truth (.lean)                     │
│  • Standard Lean:   theorem foo ... := by intro x; ...               │
│  • Distill English: distill theorem ... proof ...                    │
│  • Mixed proofs:    English tactics + Lean tactics in one block      │
└───────────────────────────────┬──────────────────────────────────────┘
                                │ Lean 4.36.0 Parser + @[incremental] Elab
                                ▼
┌──────────────────────────────────────────────────────────────────────┐
│           Lean 4 Kernel + InfoTree + MetavarContext (TCB)            │
│  • Distill.Core.Registry (@[distill_name], @[distill_lemma])         │
│  • Distill.English (CommandElab + TacticElab + must_use closer)      │
└───────────────────────────────┬──────────────────────────────────────┘
                                │ Distill.Informalize (Extract → Plan → Render)
                                ▼
┌──────────────────────────────────────────────────────────────────────┐
│        Unified DocumentModel (Distill.Rpc / schemaVersion: 2)        │
│  • Declarations + persistent DocumentIds (structural path + hash)    │
│  • ProofTree (Syntax-anchored, error-tolerant, hierarchical)         │
│  • GoalDAG overlay (parent/child goals, hyp lineage, used consts)    │
│  • Dual projections per step: English Text (with IR atoms) + Lean    │
│  • Honest VerificationSummary (formally proved sound in Lean)        │
└───────────────────────────────┬──────────────────────────────────────┘
                                │ LSP / JSON-RPC (relay/server.ts)
                                ▼
┌──────────────────────────────────────────────────────────────────────┐
│     Unified Frontend (<DistillDocumentEditor> CM6 Live Preview)      │
│  • Document (Obsidian Live Preview) | Split | Source modes           │
│  • Per-step English ↔ Lean convert, expand/collapse, AtomHover       │
│  • Live ProofContext panel (goals + hypotheses in English & Lean)    │
└──────────────────────────────────────────────────────────────────────┘
```

### 3.2 Lean-Native Formalization (`Distill.Core` + `Distill.English`)

#### A. Shared Bidirectional Registry (`Distill.Core.Registry`)
A single `SimpleScopedEnvExtension` stores bidirectional concept & theorem metadata, populated by two composable attributes:
1. **`@[distill_name <phrase>]`** (e.g., `@[distill_name subset]`, `@[distill_name subset property of intersection]`, `@[distill_name set]`):
   - Maps `Name ↔ EnglishPhrase` (plus optional plural form, e.g., `set` ↔ `sets`, and kind: `type | definition | theorem`).
   - Supports multi-word unquoted phrases (`syntax (name := distillNameAttr) "distill_name " ident+ : attr`).
   - Used in **formalization** to resolve `"Let A, B, and C be sets."` (`Set _`), `"by the definition of subset"` (`Distill.Set.Subset`), `"by the definition of intersection"` (`Distill.Set.Intersection`), and `"by subset property of intersection"` (`subset_inter`).
   - Used in **informalization** to render definition citations, theorem titles, and hover cards without hardcoding names in the core.
2. **`@[distill_lemma]`**:
   - Registers safe domain-level bridging lemmas (e.g., `Set.ext`, `Set.mem_inter_iff`, `Set.mem_union_iff`, `Set.Subset`) for controlled automation.

#### B. Multi-Word Syntax Helper (`Distill.English.Syntax`)
Reuses Verbose Lean's `expandStxMolecules` pattern (~60 LOC pure Lean macro): splits multi-word English keywords into token sequences while marking non-reserved English words (`"a"`, `"an"`, `"the"`, `"of"`, `"by"`, `"that"`, `"if"`, `"and"`, `"or"`, `"be"`, `"is"`, `"are"`, `"in"`, `"to"`, `"we"`, `"it"`, `"for"`, `"all"`, `"some"`, `"both"`, `"either"`, `"from"`, `"since"`, `"because"`, `"similarly"`, `"then"`, `"let"`, `"suppose"`, `"assume"`) as `&"..."` so user variables (`a`, `b`, `c`, `x`) are never shadowed.

#### C. English Theorem Command (`Distill.English.Statement`)
Implements `@[incremental]` `CommandElab` for `distill theorem`:
- Parses:
  ```lean
  distill theorem <multi-word title>
    <English binder / assumption / conclusion sentences>
  proof
    <tacticSeq>
  ```
- **Binder sentences:** `Let A, B, and C be sets.` (handles 1, 2, or $n$ comma/`and`-separated identifiers; looks up singularized type noun `"set"` in `Registry` → `Set α` with shared implicit universe/element type `{α : Type _}`). Also supports `Let x ∈ A.`, `Let x : T.`, `For all sets A and B, ...`.
- **Assumption sentences:** `Suppose that C ⊆ A and C ⊆ B.` / `Assume that ...` (splits top-level English `and` into separate hypotheses `(h₁ : C ⊆ A) (h₂ : C ⊆ B)` when appropriate, matching standard Lean theorem signatures).
- **Conclusion sentence:** `Then C ⊆ A ∩ B.` (or `We prove that ...`).
- **Desugaring & Registration:** Elaborates directly into a genuine Lean `theorem` with the slugified name (e.g., `subset_property_of_intersection`), automatically registers its `@[distill_name]` title, and wraps the `proof` body in incremental `by ...` tactic elaboration (`SimpleMacroExpandedSnapshot`).

#### D. Verbatim Walkthrough of the Architecture Document Example
Every line of the Architecture Document's example elaborates **verbatim, with zero edits**:

| Verbatim Input Line | Elaboration Mechanism (General, Non-Theorem-Specific) |
| :--- | :--- |
| `@[distill_name subset property of intersection]` | Custom `attr` syntax (`ident+`) → registers `subset_inter ↔ "subset property of intersection"` in `SimpleScopedEnvExtension`. |
| `distill theorem subset property of intersection` | `@[incremental]` `CommandElab` opens theorem header; title words stop at statement starter (`Let`/`Suppose`/`Assume`/`Then`). |
| `  Let A, B, and C be sets.` | Parses binder list `[A, B, C]` + type noun `"sets"` → resolves `"set"` in Registry → `{α : Type _} {A B C : Set α}` (or explicit binders). |
| `  Suppose that C ⊆ A and C ⊆ B.` | Splits English conjunction of propositions → `(h₁ : C ⊆ A) (h₂ : C ⊆ B)`. |
| `  Then C ⊆ A ∩ B.` | Sets theorem target type `C ⊆ A ∩ B`. |
| `proof` | Enters standard Lean `tacticSeq` (accepts any mix of English and Lean tactics). |
| `  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.` | Resolves `"subset"` → `Distill.Set.Subset` (recording `addConstInfo` for hover). Elaborates `if x ∈ C, x ∈ A ∩ B` with auto-generalization of unbound `x` into `∀ x, x ∈ C → x ∈ A ∩ B`. Verifies goal reduction via `unfold Set.Subset` + `isDefEq`, then replaces goal with `∀ x, x ∈ C → x ∈ A ∩ B`. |
| `  Let x ∈ C.` | Matches current goal `∀ x, x ∈ C → ...`; introduces `x` and `hx : x ∈ C` via `intro`, checking `isDefEq` against `x ∈ C`. |
| `  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.` | Resolves each cited fact in `lctx` (`h₁`, `hx`), resolves `"subset"` → `Set.Subset`, proves `x ∈ A` using **only** `{h₁, hx}` + `Set.Subset` (enforcing Waterproof's `must_use` check via `collectFVars` / `getUsedConstants`), and introduces `have : x ∈ A := ...`. |
| `  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.` | Optional discourse prefix `"Similarly,"` + identical justification elaborator using `{h₂, hx}` + `Set.Subset` → introduces `have : x ∈ B := ...`. |
| `  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.` | Shorthand conclusion form `"Since <facts>, <prop> by <reason>."`: resolves `{ha, hb}` + `Set.Intersection`, proves `x ∈ A ∩ B` (checking `must_use`), detects `isDefEq` with current goal, and closes the goal! |

#### E. Composable English Tactic Family (`Distill.English.Tactics`)
A small, orthogonal set of ~10 composable tactic primitives covers the entire set-theory & propositional-logic demo universe (and generalizes cleanly to other domains):
1. **Introduction:** `Let x.`, `Let x : T.`, `Let x ∈ A.`, `Suppose [that] P [and Q].`, `Assume [that] P.`
2. **Goal reduction / unfolding:** `By [the definition of] <name>, it suffices to show [that] <P>.`, `It suffices to show [that] <P>.`, `To show <P>, ...`, `By extensionality, it suffices to show <A ⊆ B> and <B ⊆ A>.`
3. **Forward derivation & closing:** `[Similarly,] (Because | Since) <facts>, [we (have|get|obtain|conclude) [that]] <P> [by <reason>].`, `Therefore <P> [by <reason>].`, `We have <P> [by <reason>].`
4. **Destructuring / Existentials:** `Since <x ∈ A ∩ B>, we have <x ∈ A> and <x ∈ B> [by <reason>].`, `Since <∃ x, P x>, let <x> be such that <P x>.`, `Choose <witness> ...`
5. **Case analysis & splitting:** `We consider two cases:`, `Case <P>:` / `Case 1: <P>.` (structured subgoal blocks), `By cases on <fact>: ...`, `We prove both inclusions:` / `We prove both directions:`
6. **Gaps & Mixing:** `...` / `sorry` / `Todo` (honest partiality) + **any standard Lean tactic** (`intro`, `have`, `exact`, `cases`, `apply`, `ext`, `left`, `right`, `constructor`, `simp`, `rfl`, etc.) seamlessly interleaved.

#### F. Soundness, `must_use`, and Controlled Automation (`Distill.English.Automation`)
- **No silent smuggling:** When a user writes `Because P and Q, we have R by D`, the elaborator builds a **restricted local context** containing only the matched hypotheses for `P` and `Q` (plus required type variables), unfolds only `D` (if a definition) or includes only `D` (if a theorem), and runs a deterministic Mathlib-free closer (`exact` → `apply` → `constructor`/`And.left`/`And.right`/`Or.inl`/`Or.inr` → `simp only [D]` → `grind` on the restricted context).
- **`must_use` audit:** After the closer produces a proof term `pf`, we inspect `pf.collectFVars` and `pf.getUsedConstants` to verify that every explicitly cited fact/definition actually contributed (or emit a clear warning/error if an unrelated or contradictory justification was cited), while never accepting invalid math!
- **Parse vs. Math Error Distinction:** Syntax failures carry structured parse diagnostics; elaboration/typecheck/closer failures carry structured mathematical diagnostics (`Distill.English.Errors`) using `ppGoalFiltered` so the UI and held-out runner cleanly distinguish `FAIL_PARSE` from `FAIL_MATH`.

### 3.3 Principled Informalization (`Distill.Informalize`)

Rather than keeping the 7,409-line legacy `Informalizer` as-is, we streamline it into three clean, separated stages (reusing proven ideas from `Extract`, `IR/Presentation`, and `Invariants` while eliminating the 1,386-line `Render.lean` sprawl):

1. **Stage 1 — `Extract` (`InfoTree` + `MetavarContext` → `ProofGraph`):**
   - Walks `InfoTree` using `visitM` with `preNode` pruning at outermost canonical `TacticInfo` (so a single `Distill.English` tactic is **not** exploded into its internal macro tactics, while a native Lean tactic is extracted cleanly).
   - Builds the Goal DAG via `mctxAfter.eAssignment` + `mctxAfter.dAssignment` + `collectMVars`, tracks hypothesis lineage via `FVarAliasInfo`, and records `Expr.getUsedConstants` for premise provenance.
   - Tags every node with `originLanguage : .english | .lean` and exact `SourceSpan`.
2. **Stage 2 — `Plan` (`ProofGraph` → `ReasoningTree`):**
   - Separates **mathematical reasoning structure** from surface phrasing:
     - Recognizes mathematical actions (`Introduce`, `Assume`, `UnfoldGoal`, `Derive`, `SplitGoals`, `CaseSplit`, `Conclude`, `Gap`, `OpaqueTactic`) from goal transitions, proof terms, and `Registry` definitions—not naive tactic-name string substitution.
     - Groups low-level steps into collapsible detail layers (`expansion?` on `ReasoningStep`), e.g. collapsing an `intro` + `have` + `exact` sub-derivation or unfolding `ext` into expandable sub-steps without changing the underlying verified proof.
     - Preserves honest partiality: arbitrary Lean tactics that cannot be explained cleanly become `OpaqueTactic` nodes showing their verified goal transition (`Before → After`) and used lemmas rather than fabricated prose.
3. **Stage 3 — `Render` (`ReasoningTree` → Dual Targets):**
   - **Target A (Rich UI `Text` with IR-backed `AtomInfo`):** Emits textbook English prose + LaTeX math where every definition, theorem, and symbol carries its `AtomInfo` from `PrettyPrinter.delabCore` / `Registry` (zero regex!).
   - **Target B (Canonical `Distill.English` Source):** Emits valid, elaboratable `Distill.English` tactic syntax for any Lean step (and conversely, extracts canonical Lean tactic syntax from an English step's `TacticInfo` / proof term) — powering both **per-step English ↔ Lean conversion** and **automated round-trip verification**!

### 3.4 Unified Document Model, Identity & Provenance (`Distill.Core.Document` & `Distill.Rpc`)

- **Persistent `DocumentId`:** Deterministic structural path `decl:<declName>/s:<idx>` (with `/b:<branchIdx>/s:<idx>` for nested subgoals), paired with a content hash for edit reconciliation. Path injectivity remains formally proved in Lean (`Invariants.lean`).
- **Per-Step Provenance:** Every `DocumentStep` carries:
  - `id : DocumentId`
  - `originLanguage : "english" | "lean"`
  - `span : RpcSpan` (0-based `{ startLine, startChar, endLine, endChar }`)
  - `englishText : Text` (rich prose + IR atoms)
  - `canonicalEnglish? : Option String` (for `Lean → English` conversion)
  - `canonicalLean? : Option String` (for `English → Lean` conversion)
  - `dependencies : Array StepDependency` (earlier step IDs / hypotheses / constants used)
  - `hasExpansion : Bool` & `children : Array DocumentStep`
  - `status : "verified" | "partial" | "invalid" | "unresolved"`
- **Formal Soundness Invariants (`Distill.Core.Invariants`):** Formally proved in Lean that `VerificationSummary.status == .verified` implies `statementVerified ∧ proofVerified ∧ !hasSorry ∧ !hasGaps ∧ diagnostics.all (·.severity != .error)`.
- **RPC Surface (`Distill.Rpc`, `schemaVersion: 2`):**
  - `Distill.inspect`: Returns `DocumentInspection` (`declarations`, `semanticTokens`, `diagnosticsSummary`).
  - `Distill.goalAt`: On-demand dual-language proof context at `{ line, character }`.
  - `Distill.resolveAtom`: On-demand hover metadata (definition body, theorem statement, docstring, module).
  - `Distill.expandStep`: On-demand sub-step detail expansion by `(decl, stepId)`.
  - `Distill.convertStep`: Returns the exact replacement text (`English → Lean` or `Lean → English`) for a given `(decl, stepId)` so the frontend applies an atomic, undoable edit.

### 3.5 Core Size Budget Plan (< 7,000 LOC)

To stay comfortably under the ~7,000-line core budget (currently exceeded at 7,409 lines on `lmesh/interactivity`), Phase 4 will replace the sprawling legacy `Distill/Informalizer/` with a compact, modular core:

| Module | Responsibility | Target LOC |
| :--- | :--- | ---: |
| `Distill/Core/Registry.lean` | `@[distill_name]`, `@[distill_lemma]`, `SimpleScopedEnvExtension` | ~220 |
| `Distill/Core/Document.lean` + `Invariants.lean` | Unified `DocumentModel`, `Text`/`AtomInfo`, `VerificationSummary` + formal proofs | ~400 |
| `Distill/English/{Syntax,Statement,Tactics,Automation,Errors}.lean` | Multi-word syntax, `distill theorem`, composable tactics, `must_use` closer, plain-English errors | ~1,100 |
| `Distill/Informalize/{Extract,Plan,Render,Expr}.lean` | `InfoTree`/`MetavarContext` extraction, reasoning planner, rich `Text` + canonical English/Lean emitters | ~1,400 |
| `Distill/Rpc.lean` (replaces `Translate.lean`) | `inspect`, `goalAt`, `resolveAtom`, `expandStep`, `convertStep` | ~400 |
| `Distill/Definitions/Sets.lean` + `Levels/Demo.lean` | Demo concepts annotated with `@[distill_name]` / `@[distill_lemma]` | ~180 |
| `src/lib/document/model.ts` | Shared TypeScript document model & edit/conversion helpers | ~250 |
| **Total Core** | **Complete bidirectional Lean + TS core** | **~3,950 LOC** |

This gives **~3,000 lines of headroom** below the 7,000-line budget while supporting full bidirectional formalization, informalization, mixed-language proofs, and provenance.

---

## 4. Phase 3: Unified Frontend Architecture Design

### 4.1 Design Philosophy: One Mathematical Document, Obsidian Live Preview
The current `/app/lean` page on `lmesh/interactivity` feels like two separate tools: a code editor on the left and a read-only translated list on the right. Users cannot edit English directly, cannot toggle individual steps between English and Lean, and see raw Lean line numbers (`L4`) and panel chrome everywhere.

The rebuilt frontend replaces this with **one unified mathematical document editor** modeled on **Obsidian Live Preview**:
- **Default view = Textbook Document (`Document` mode):** Theorems appear as styled mathematical callout cards (`Theorem (subset property of intersection). Let $A$, $B$, and $C$ be sets...`), followed by flowing `Proof.` prose with KaTeX-typeset math.
- **Direct Inline Editing (Cursor-Reveal):** Clicking any statement or proof sentence reveals its editable raw text right in place (with backslash Unicode input `\sub` → `⊆`, `\in` → `∈`, `\cap` → `∩`, `\cup` → `∪` and an unobtrusive symbol palette). Moving the cursor away immediately typesets it back into publication-grade KaTeX math.
- **Identical Capabilities for English and Lean Steps:** Whether a step was authored in English or Lean, hovering/selecting it provides the exact same interactions: inspect proof context, hover definitions/theorems, expand/collapse detail layers, view diagnostics, or convert that single step to the other language.

### 4.2 Technical Implementation on CodeMirror 6 + Svelte 5

We build a single reusable **`<DistillDocumentEditor.svelte>`** component using the CodeMirror 6 packages and KaTeX already in `package.json`:

1. **Single CM6 `EditorView` + `Compartment` Modes (`document` | `split` | `source`):**
   - Switching between **Document** (Live Preview), **Split** (Document + raw Lean source synced on the same `EditorState` or synchronized transaction dispatch), and **Source** (pure code editor) reconfigures a CM6 `Compartment` without destroying editor state or losing undo history.
2. **Obsidian-Style Live Preview Extension (`src/lib/editor/livePreview.ts`):**
   - **`StateField` (block-level decorations):**
     - Styles `distill theorem ...` / `theorem ...` headers as textbook callout boxes (`Decoration.line` + header `WidgetType` with theorem title & verification status dot).
     - Renders collapsed subproofs and hidden detail blocks via `Decoration.replace({ widget })` + `foldService`.
     - Distinguishes mixed-language steps cleanly: English steps render in serif reading typography (`--font-reading`), while Lean tactic steps render as crisp inline monospace blocks (`--font-mono`) inside the same proof flow.
   - **`ViewPlugin` (viewport-scoped inline decorations):**
     - Replaces math expressions (both Lean Unicode like `C ⊆ A ∩ B` and LaTeX) with memoized **`KaTeXWidget`** (`katex.renderToString` via a small `unicodeToLatex` normalizer) whenever the cursor/selection does **not** touch that span.
     - Attaches `AtomHover` triggers to IR-backed semantic spans (from `DocumentInspection`) with **no dotted underlines** under hoverable LaTeX, showing full Lean `def` bodies and theorem statements on hover.
3. **Per-Step Controls (Inline Hover Gutter / Floating Action Bar):**
   - Hovering or focusing a proof step exposes compact, non-intrusive controls:
     - **Toggle Language (`Lean` / `English`):** Calls `Distill.convertStep(decl, stepId, targetLang)` and dispatches an atomic CM6 transaction replacing only that step's span (fully undoable with `Cmd/Ctrl+Z`).
     - **Detail Toggle (`+ Details` / `− Hide`):** Calls `Distill.expandStep(decl, stepId)` and renders the expanded sub-steps as an inline read-only widget (never mutating the verified buffer).
4. **Proof Context Panel (`ProofContext.svelte`, streamlined):**
   - Follows established UI preferences: omits redundant headers and before/after toggles; shows only the active goal card(s) representing the mathematical state **after prior steps and before subsequent ones**, with a compact goal selector when multiple goals exist, and omits diagnostics (which live inline as wavy squiggles + human-readable hover tooltips).
   - Displays hypotheses and target in English (with optional Lean toggle) synchronized to the cursor or selected step.
5. **Error, Partiality & Unresolved States:**
   - Syntax/parse errors vs. mathematical proof errors are styled distinctly (amber for incomplete/`sorry`/gaps, red for invalid mathematics or parse errors) with plain-English explanations first and an expandable raw Lean diagnostic underneath.
   - Revision-monotonic anti-stale guard (`docVersion`) ensures stale RPC responses are always discarded during rapid typing.
6. **Reuse in Levels (`/app/levels/[slug]`) and Standalone Sandbox (`/app/lean`):**
   - `<DistillDocumentEditor>` accepts `lockedLines` / `editableRanges` (preserving `src/lib/levels/lockedLines.ts`) and `mode` props.
   - In `/app/levels/[slug]`, the "Your goal" panel starts collapsed by default in `both`/`split` mode, theorem headers stay locked while the proof body is editable in English, Lean, or mixed mode, and `POST /api/submissions` continues to verify independently via `distill-verifier`.

---

## 5. Frozen Held-Out Test Set & Verification Strategy

During Phase 1, an independent agent (with zero visibility into this design) created the held-out suite in `tests/heldout/` covering the demo concepts in `Sets.lean` and `Demo.lean`:
- **`tests/heldout/ReferenceProofs.lean`:** 44 kernel-checked Lean 4.36.0 theorems (`0 errors, 0 warnings, 0 sorry`).
- **`tests/heldout/cases.json`:** 49 natural textbook English cases:
  - 17 diverse valid theorems (`valid_theorems`),
  - 10 minimal-pair valid/invalid twins (`invalid_pairs` = 20 cases) isolating bad mathematics from unparseable English,
  - 4 multi-style theorems × 3 distinct proof styles (`multi_style` = 12 cases).
- **`tests/heldout/runner.mjs`:** Committed runner classifying outcomes strictly into `PASS`, `FAIL_PARSE`, `FAIL_MATH`, `FALSE_ACCEPT`, or `NOT_IMPLEMENTED`.

After this checkpoint, `tests/heldout/` is **frozen**: cases may be added later but never edited or removed, and English proofs will never be rewritten to fit the grammar.

### Planned Execution After Approval (Phases 4–7)
- **Phase 4 (Vertical Slice):** Implement `Distill.Core`, `Distill.English`, streamlined `Distill.Informalize`, `Distill.Rpc`, and `<DistillDocumentEditor>`, verifying the verbatim `subset property of intersection` example, mixed-language proofs, bidirectional editing, and all 6 `Demo.lean` theorems.
- **Phase 5 (Rigorous & Adversarial Testing):** Formalization, informalization, semantic round-trip (`Lean → En → Lean` and `En → Lean → En`), mixed-language, rapid-edit/undo-redo, browser E2E (Playwright with real screenshots), independent extensibility test, independent adversarial review, and frozen held-out runner evaluation.
- **Phase 6 (Autonomous Refinement):** Multiple critique-and-refactor cycles fixing architectural weaknesses rather than accumulating patches, keeping core size well under 7,000 LOC.
- **Phase 7 (Final Clean Verification & Delivery):** Clean-environment build, full test suites, held-out runner report, browser visual verification, and final report.

---

## 11. Approval Conditions & `DocumentId` Reconciliation Specification

This section records the five binding design constraints adopted at the Phase 3 Design Checkpoint and implemented across Phase 4:

1. **Parsing Spike First (`Distill/English/Syntax.lean`, `Tests/ParsingSpike.lean`)**:
   - All 10 lines of the Architecture Document's `distill theorem subset property of intersection` example parse verbatim before further implementation.
   - Connective keywords (`and`, `if`, `then`, `by`, `Let`, `Suppose`, `Assume`, `Then`, `Because`, `Since`, `Similarly,`, `we`, `have`, `it`, `suffices`) are scoped reserved tokens inside `namespace Distill.English` (`scoped syntax`), eliminating `A and C` function-application collisions and `if`/`then` Lean keyword clashes.
   - Words that can legitimately serve as mathematical variable names (`a`, `the`, `of`, `that`, `to`, `show`, `definition`) remain **non-reserved** (`&"a"`, `&"the"`, etc.) so `theorem var_a_usable {a : α} : a = a` remains valid even with `open Distill.English`.
   - `if P, Q` and `if P, then Q` have dedicated `distill_prop` syntax (`dpIfComma`, `dpIfCommaThen`) with unbound-variable universal auto-generalization (`∀ x, P → Q`).
   - Sentence-final periods are handled by `distillPeriod`, which unwraps `Lean.Parser.Term.completion #[inner, "."]` produced eagerly by Lean's `term` parser while preserving `lhsSize` via `SyntaxStack.pop`/`push`.

2. **Two Views of One Theorem & Duplicate `distill_name` Error (`Tests/VerbatimLean.lean`, `Tests/VerbatimEnglish.lean`, `Tests/VerbatimEquiv.lean`)**:
   - The Lean block and English block from the Architecture Document elaborate verbatim in separate files and their elaborated theorem types are verified definitionally equal (`isDefEq`) with zero `sorryAx`.
   - Within a single file/environment, registering a duplicate `@[distill_name ...]` or `distill theorem <title>` with the same normalized title throws an error (`duplicate distill_name '...'`).

3. **Informalizer Parity Gate Before Deletion**:
   - The legacy `lean/Distill/Informalizer/` remains intact until the new `Distill.Informalize` pipeline passes a committed parity test across all 6 `/app/levels` demo theorems (`subset_rfl`, `inter_subset_left`, `inter_subset_right`, `subset_inter`, `inter_subset_inter_comm`, `inter_comm`). Only after parity passes is `lean/Distill/Informalizer/` deleted.

4. **`must_use` Justification Semantics (`Distill/English/Automation.lean`)**:
   - A cited fact that is absent or not established in the local context is an **error** (`throwErrorAt`).
   - A cited fact that is present in context (and valid) but whose `FVarId` does not appear in the kernel-verified proof term synthesized by the restricted closer emits a **warning** (`logWarningAt`), never silently ignored and never falsely failing a valid proof.

5. **`DocumentId` Reconciliation Across Step Insertions and Deletions (`src/lib/document/reconcile.ts`, `Distill/Core/Document.lean`)**:
   - Problem: Positional step IDs (`decl:step:0`, `decl:step:1`, …) shift whenever a step is inserted above or deleted, causing expanded/collapsed detail state, active selection, and per-step language/provenance metadata to jump to the wrong step.
   - Representation: Every `ProofStepNode` carries a **content-anchored structural signature** `anchorHash = hash(kind, normalizedSourceOrRole, goalTypeFingerprint)` alongside its current `sourceRange` and parent `goalId`. The frontend maintains a stable opaque `DocumentId` (`string`) per logical step across re-elaborations.
   - **3-Pass LCS Reconciliation Algorithm** (`reconcileSteps(prevSteps, nextSteps)`):
     - **Pass 1 — Exact Anchor LCS**: Compute the Longest Common Subsequence (LCS) between `prevSteps` and `nextSteps` matched by exact `(parentGoalAnchor, anchorHash)` (disambiguating repeated identical steps within the same branch by their relative occurrence index inside the LCS). Every matched pair preserves `prev.id` unconditionally.
     - **Pass 2 — Edit-in-Place Pairing (Unmatched Gaps)**: Within each unmatched contiguous gap bounded by Pass-1 anchors (so matches never cross an anchored boundary), pair remaining unmatched `prev` and `next` steps by highest similarity score (`sameParentGoal` + token Jaccard similarity on source text + `sameGoalTypeFingerprint`, threshold `≥ 0.45`). This keeps the same `DocumentId` when the user edits a step in place (e.g. changing a variable name, adding a citation, or converting a step between English and Lean).
     - **Pass 3 — Fresh IDs & Orphan Cleanup**: Any remaining unmatched `next` step (a genuine insertion) receives a fresh monotonically generated `DocumentId` (`step:<decl>:<counter>`) with default UI state (collapsed, active-language inherited from its source). Any remaining unmatched `prev` step (a genuine deletion) has its UI state pruned from the expanded/selected maps.
   - **Guaranteed Invariants**:
     - Inserting a step at index `k` preserves the `DocumentId` and UI expand/collapse state of all steps `0..k-1` and `k..n-1`.
     - Deleting a step at index `k` removes only step `k`'s UI state and preserves the `DocumentId` and UI state of all remaining steps.
     - Editing step `k` in place (or converting step `k` English ↔ Lean) preserves step `k`'s `DocumentId` and UI state.
     - Re-running reconciliation on an unchanged document is an exact identity map.
