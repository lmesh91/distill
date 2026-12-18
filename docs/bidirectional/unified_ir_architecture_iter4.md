# Iteration 4 Unified Presentation IR & Editor Blueprint

**Author**: Agent 4A (UI & Presentation IR Divergence Investigator)  
**Repository**: `/home/spark/distill-bidirectional` (read-only audit)  
**Scope**: End-to-end forensic diagnosis of English → Lean vs. Lean → English presentation divergence, unified Presentation IR & data-flow architecture, `/app/levels` reusability contract, and `/app/lean` editor redesign specification.

---

## Section A: Forensic Root-Cause Diagnosis

> **Note on file inventory**: `src/lib/components/AnnotatedText.svelte` does not exist in this repository. Interactive math, code, and hoverable semantic atoms are rendered by `src/lib/components/RichText.svelte` + `src/lib/components/AtomHover.svelte`, backed by `src/lib/richText/parse.ts`.

### Issue 1: Lean-Originated Steps Have Live Hover Annotations, While English-Authored Steps Lose Hover Info After Formalization

**Lean-originated path (works)**:
1. `Distill.inspect` (`lean/Distill/Translate.lean:258–290, 391–396`) runs `informalizeTree tree (config := { verify := true, interactive := true })` and `renderInteractiveTree` (`lean/Distill/Informalizer/Render.lean:1329–1335`).
2. With `interactive := true`, `Render.lean` emits structured `Text.atom` nodes carrying `AtomInfo` (`kind`, `title`, `leanName?`, `summary?`, `leanSignature?`) for:
   - Set membership & mathematical operators via `Render.interactiveMath` + `Render.operatorAtom` (`Render.lean:133–138, 381–384`),
   - Cited theorems via `citation` (`Render.lean:605–628`),
   - Definitions/concepts via `definitionsText` (`Render.lean:635–663`),
   - Hypotheses via `because` (`Render.lean:713–726`).
3. `RichText.svelte:41` wraps every `segment.kind === 'atom'` in `<AtomHover>`, which lazily resolves full definition/theorem metadata via `Distill.resolveAtom` (`Translate.lean:488–522`, `AtomHover.svelte:73–94`).

**English-authored path (breaks)**:
1. Every English authoring handler in `src/routes/app/lean/+page.svelte` writes the raw authored string into a side-channel `userEnglishMap` keyed by `${declName}:${line}` (`+page.svelte:715, 793, 846, 943, 1049`).
2. When `ProofStepNode.svelte:156–172` renders the step, it discards `step.text` (the Lean-verified `TextPart[]` tree with `AtomInfo` nodes) and substitutes:
   ```ts
   const base = customEnglish
     ? enrichPartsWithAtoms(parseRichTextParts(customEnglish), step.text)
     : step.text;
   ```
3. `parseRichTextParts(customEnglish)` (`src/lib/richText/parse.ts:89–96`) parses `$…$` and `` `…` `` into flat `{ kind: 'text' | 'math' | 'code' }` segments with **zero** `atom` nodes.
4. `enrichPartsWithAtoms(customParts, referenceParts)` (`src/lib/richText/parse.ts:129–159`) fails to recover hover atoms for three concrete reasons:
   - **Prose words are skipped completely**: Lines `144–156` only check `part.kind === 'math' || part.kind === 'code'`. Every `part.kind === 'text'` segment (e.g., *"subset"*, *"intersection"*, *"disjoint"*, *"extensionality"*, theorem citations in prose) falls straight through to `return part` at line `157`.
   - **Math spans require whole-formula exact string equality**: Line `146` looks up `atomMap.get(key)` where `key` is the entire `$…$` formula (e.g., `x \in A \cap B`), whereas `Render.lean` attaches atoms to individual sub-expressions and operators (`\in`, `\cap`, `A \cap B`). Lines `151–155` iterate `atomMap.entries()` but repeat the exact same `key === k` check, never matching sub-tokens or operators inside a formula.
   - **Single-step reference pool**: `referenceParts` is drawn solely from the single `step.text` of the matched `InteractiveStep`, omitting atoms from sibling steps produced by the same authored sentence and omitting symbols/hypotheses present in the live Lean `Environment`/`GoalContext`.

---

### Issue 2: English-Authored Steps Show Separate `+ Details` Bullet-Point Dumps (`detailSteps`) With Redundant Explanations Instead of Unified Expandable Natural-Prose Substeps

**Two incompatible detail mechanisms**:
1. **Lean-originated expansions**:
   - Stored in `ProofStep.expansion? : Option Block` (`lean/Distill/Informalizer/IR/Presentation.lean:260`), serialized as `hasExpansion : Bool` (`Render.lean:1089, 1170–1171`).
   - Loaded on demand via `Distill.expandStep` (`Translate.lean:532–551`, `Render.lean:1378–1386`), returning `Array InteractiveStep` — full hierarchical natural-prose steps with `TextPart[]`, `AtomInfo` hovers, `leanSpans`, and nested `children`.
   - Rendered in `ProofStepNode.svelte:548–585` as `<ol class="step-children detail-expansion">` with recursive `<ProofStepNode>` components, controlled by `ProofView`'s `expandedDetails` map (`ProofView.svelte:132, 364–377`).
2. **English-authored `detailSteps`**:
   - `ApplyEnglishStepResult.detailSteps : Array String` (`Translate.lean:617, 992`) is a flat array of plain strings built in `lean/Distill/Bidirectional/Formalize.lean`.
   - Stored in `userDetailsMap` (`+page.svelte:718, 796, 946, 1052`) keyed by `${declName}:${line}`.
   - Rendered in `ProofStepNode.svelte:534–546` as a completely separate `<ul class="step-children detail-expansion formal-details-list">` of plain `<li class="formal-detail-item">` items parsed via `parseRichTextParts(detail)` (no `AtomInfo` hovers, no `leanSpans`, no Lean highlight sync).
   - Controlled by component-local `let localDetailOpen = $state(false)` (`ProofStepNode.svelte:144`), completely disconnected from `ProofView.svelte:348–357` (`collapseAll()` clears `expandedDetails`, leaving `localDetailOpen` open).
   - If a step has BOTH `step.hasExpansion` and `customDetails.length > 0`, clicking `+ Details` (`ProofStepNode.svelte:413–418`) opens **both** the `<ul>` bullet dump and the `<ol>` recursive `InteractiveStep` list simultaneously (`ProofStepNode.svelte:534–585`).

**Why redundant explanations appear on every English-authored step**:
- `lean/Distill/Bidirectional/Formalize.lean:2145`:
  ```lean
  detailSteps := if details.isEmpty then #[expl] else details
  ```
  Every single `mkElaborated` call forces `detailSteps` to be non-empty by falling back to `#[expl]` (a one-line paraphrase of the tactic itself), even when the tactic is a trivial 1-to-1 step whose displayed English already states the exact same fact.
- The same forced fallback occurs at `Formalize.lean:2167` (`detailSteps := #[chosen.explanation]`), and multi-sentence formalization at `Formalize.lean:4224, 4316` concatenates every `out.detailSteps` into `allDetails` without checking whether the explanation adds any formal detail beyond the authored prose.
- `ProofStepNode.svelte:173` sets `hasAnyDetails = step.hasExpansion || customDetails.length > 0`, causing a `+ Details` button to appear on **every** English-authored step regardless of whether any non-trivial unfolding or multi-tactic derivation occurred.

---

### Issue 3: Duplicated Steps Appear in the UI

All three duplication modes stem from the same architectural flaw: `userEnglishMap` is a **line-keyed string overlay** (`${declName}:${startLine}`) bolted onto a **many-to-many hierarchical `InteractiveStep` tree** produced by `Distill.inspect`.

1. **Multi-tactic / multi-line authored English duplicates across subsequent `InteractiveStep`s**:
   - When a user submits a multi-sentence or compound English step, `applyEnglishStep` (`Translate.lean:946–995`) splices multiple Lean tactic lines (e.g., lines `L`, `L+1`, `L+2`) into the document.
   - `+page.svelte:792–793` (and `714–715`, `942–943`, `1048–1049`) records the **entire** authored English string under a single key: `userEnglishMap.set(`${decl.declName}:${insertedAt}`, english)` (line `L` only).
   - When Lean re-elaborates and `Distill.inspect` (`Translate.lean:258–290`) re-informalizes the proof, it emits separate `InteractiveStep`s for lines `L`, `L+1`, and `L+2`.
   - Step on line `L` matches `userEnglishMap` and renders the **entire** authored paragraph; Steps on lines `L+1` and `L+2` miss `userEnglishMap` and render Lean's re-informalized English for the exact same reasoning — visibly duplicating steps 2 and 3.
2. **Single Lean tactic emitting multiple `InteractiveStep`s (`OriginRelation.partOf`)**:
   - In `Presentation.lean:123–124`, one Lean tactic line (e.g., `intro x hx`, `rcases`, `simp`) legitimately maps to multiple `InteractiveStep`s that share the same `leanSpans[0].startLine === L`.
   - `ProofStepNode.svelte:156–159` computes `lineKey = `${declName}:${primarySpan.startLine}`` and looks up `userEnglishMap.get(lineKey)`.
   - Every `InteractiveStep` sharing `startLine === L` matches the same `lineKey` and renders the **exact same `customEnglish` string verbatim**, duplicating the authored sentence 2×–3× consecutively.
3. **Split branch header sharing `startLine` with its first child step**:
   - `Render.lean:1233–1235, 1283` assigns each `kind: "branch"` step `bNodes := firstNodes branch.body.steps`, giving the branch header the exact same `leanSpans[0].startLine` as its first child step.
   - Authoring the first step of a branch populates `userEnglishMap` at `${declName}:${L}`, which then overrides **both** the branch header and the first child step with identical text.

---

### Issue 4: Stale Presentation State Persists After Editing, Deletion, Insertion, Renaming, Undo/Redo, or Reload

1. **`correspondenceMap` is write-only — never connected to rendering**:
   - `+page.svelte:204` maintains `correspondenceMap: CorrespondenceMap` (with `NodeId`, `DocumentRevision`, `leanRange`, `status`) and updates it on every edit, rename, delete, undo, and persistence event (`+page.svelte:366–376, 720–744, 798–817, 912–939, 1021–1045, 1110–1117, 1180–1192, 1232–1244, 1265, 1303`).
   - However, `correspondenceMap` is **never passed** to `ProofView` or `ProofStepNode` (`+page.svelte:1705–1757`). Only the legacy side-channel maps (`userEnglishMap`, `userDetailsMap`, `userCorrespondenceMap`) reach the UI. All `'stale'` invalidations computed by `reconcileCorrespondenceOnRangeEdit` (`englishDocument.ts:392–400`) and `reconcileCorrespondenceOnRename` (`englishDocument.ts:421–422`) are dead state.
2. **Undo/Redo and Reload drop `userCorrespondenceMap` and leave local UI state stale**:
   - `DocumentSnapshot` (`englishDocument.ts:55–62`) and `PersistedSandboxDocument` (`englishDocument.ts:73–82`) omit `userCorrespondenceMap`.
   - `applySnapshot` (`+page.svelte:258`) and `onMount` (`+page.svelte:1419`) both call `userCorrespondenceMap.clear()`, silently erasing `'unverified_reword'` and `'disputed'` states on undo, redo, or page reload.
   - Component-local state — `ProofStepNode.svelte:140, 142, 144` (`editing`, `insertingPos`, `localDetailOpen`) and `ProofView.svelte:131, 140, 142` (`collapsedIds`, `pinnedDeclId`, `inlineDraftByDecl`) — is never reset on undo/redo, sample switch, or document reload.
3. **`shiftLineKeyedEntries` corrupts `step.id`-keyed entries**:
   - `handleRewordStep` (`+page.svelte:848–850`) stores entries keyed by `step.id` (e.g., `decl:foo/s:0`) when `step.leanSpans[0]` is missing.
   - `shiftLineKeyedEntries` (`englishDocument.ts:835–848`) parses `sep = k.lastIndexOf(':')` and `ln = Number(k.slice(sep + 1))`. Because `decl:foo/s:0` ends in `:0`, it mistakes the step index `0` for Lean line `0`, corrupting or deleting the entry whenever line 0 is edited!
4. **Line-shift boundary bugs on declaration edit and deletion**:
   - **`handleEditDecl` (`+page.svelte:1229–1231`)**: Calls `shiftUserMaps(decl.span.endLine + 1, decl.span.endLine, delta)`. If editing a theorem statement changes the header line count (e.g., 1 line → 2 lines), lines **inside** the theorem's proof body (`startLine..endLine`) shift by `delta`, yet `shiftUserMaps` never shifts them — every authored step inside that theorem immediately misaligns.
   - **`handleDeleteDecl` (`+page.svelte:1258–1264`)**: `deleteDeclRange` (`englishDocument.ts:608–615`) strips surrounding blank lines before `startLine`, so `deleted.removedLines` can exceed `endLine - startLine + 1`, but `+page.svelte:1260–1261` shifts starting at `decl.span.startLine` instead of the actual first removed line.
   - **`renameMapEntries` (`englishDocument.ts:854–863`)**: Only rewrites keys starting with `${oldName}:`, missing `decl:${oldName}/...` step IDs and namespace-qualified names.
5. **Reload hydrates unvalidated line-keyed overlays**:
   - `onMount` (`+page.svelte:1412–1433`) restores `userEnglishMap` and `userDetailsMap` from `localStorage` without verifying any content hash or revision against the freshly elaborated `DocumentInspection`.

---

### Issue 5: Why `/app/lean` Feels Like a Dev/Debug Tool Instead of a Polished Mathematical Writing Environment

1. **Overcrowded 11-control header + marketing subtitle (`+page.svelte:1476–1588`)**: Packs `New document`, `Undo`, `Redo`, `Save`, `Saved`, `Export .lean`, `Project files`, a `<select>` sample dropdown, `Load .lean`, and a 3-way `Both / English / Lean` switcher into a wrapping top bar, plus a two-line `<h1>` + `<p class="muted">` banner that consumes ~110px of vertical height before any mathematics appears.
2. **4-to-5-pane simultaneous bordered IDE grid (`+page.svelte:1606–1832`)**: Default `langMode = 'both'` opens Lean CodeMirror, English `ProofView`, `ProofContext`, and `Diagnostics` simultaneously in heavy bordered `.panel` boxes (`+page.svelte:2018–2027`). Unlike `/app/levels` (`LevelLayout.svelte:47`), the right inspector is **never collapsed by default**, permanently consuming ~35% of viewport width even with 0 diagnostics.
3. **Stacked redundant toolbars**: Page `.top-bar` (`+page.svelte:1476`), `ProofView`'s `.proof-toolbar` (`ProofView.svelte:486–521`: `+ Add to document`, `Expand all`, `Collapse`, `Sync`), and `LeanEditor`'s titlebar stack vertically, squeezing the reading canvas.
4. **Noisy per-block and per-step chrome**:
   - Every declaration header exposes raw Lean identifiers (`<code class="decl-name">`), `Edit proof`, `✎`, `Rename`, `×`, and debug-style pills (`Partial (sorry)`, `Distill concept`) (`ProofView.svelte:626–703, 751–830`).
   - Every step displays `L78` line badges (`ProofStepNode.svelte:494–498`), universal `+ Details` buttons (`407–428`), and 4 hover buttons (`+↑`, `+↓`, `✎`, `×`, `432–492`).
   - Dashed `+ Insert here` slots sit between every declaration (`ProofView.svelte:561–569, 996–1010`), and inline step editing exposes internal terminology (`Apply` vs. `Reword only`, `ProofStepNode.svelte:361–371`).

---

## Section B: Unified Presentation IR & Data Flow Design

### Core Architectural Principle: Single Source of Truth

Eliminate `userEnglishMap`, `userDetailsMap`, and `userCorrespondenceMap` completely. There must be **ONE** unified `InteractiveStep` representation shared by Lean-generated and English-authored steps, with Lean's `DocumentInspection` as the single authoritative source of live spans, semantic hover atoms, verification status, and expandable substeps, reconciled cleanly against a single `AuthoredOverlayStore` keyed by **stable `NodeId` + Lean span range** (never raw `declName:line` strings).

### 1. Unified Lean Presentation IR & RPC Schema (`schemaVersion := 2`)

Extend `InteractiveStep` in `lean/Distill/Informalizer/Render.lean` and `ApplyEnglishStepResult` in `lean/Distill/Translate.lean`:

```lean
/-- Explicit provenance of how a presentation step's displayed prose was produced. -/
inductive StepSourceOrigin where
  | generated  -- Rendered by Lean's Informalizer from verified ProofIR
  | authored   -- Written directly by the user in English and verified against Lean
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Structured hover/semantic annotation anchored to a verified Lean constant, hypothesis,
    variable, or operator occurring in the step's Lean proof span. -/
structure SpanAtom where
  /-- Canonical display/matching tokens (LaTeX command, identifier, or concept phrase). -/
  triggers : Array String
  atom : AtomInfo
  deriving Inhabited, Repr, FromJson, ToJson

/-- Unified interactive proof step (schemaVersion := 2). -/
structure InteractiveStep where
  id : String
  kind : String
  /-- Authoritative rich text with IR-originating `.atom` nodes. -/
  text : Text
  leanSpans : Array RpcSpan
  originRelation : String
  nodeIds : Array Nat
  tactic? : Option String := none
  children : Array InteractiveStep := #[]
  hasExpansion : Bool := false
  /-- Explicit origin: `"generated"` by default from `Distill.inspect`; `"authored"` after
      reconciliation with user-authored spans or via `Distill.annotateAuthored`. -/
  origin : StepSourceOrigin := .generated
  /-- All live InfoTree-verified semantic atoms in scope/used across `leanSpans`
      (operators, definitions, cited theorems, hypotheses, bound variables). -/
  spanAtoms : Array SpanAtom := #[]
  deriving Inhabited, Repr
```

#### New / Updated Lean RPCs (`lean/Distill/Translate.lean`)

1. **`Distill.inspect` (`schemaVersion := 2`)**:
   - Populates `spanAtoms : Array SpanAtom` on every `InteractiveStep` by collecting every `AtomInfo` emitted in `step.text` **plus** all `TermInfo` constants/hypotheses/variables from the `InfoTree` within `step.leanSpans` (reusing `extractSemanticTokens` + `constAtomInfo` + `ConceptSpec.phrases`).
   - Remains 100% backward-compatible with `schemaVersion := 1` clients (new fields have defaults).

2. **`Distill.annotateAuthored` (or optional `authoredOverlays` parameter on `Distill.inspect`)**:
   - **Recommended**: Pass optional `authoredOverlays : Array AuthoredOverlay := #[]` directly into `InspectParams`!
   ```lean
   structure AuthoredOverlay where
     nodeId : String
     leanStartLine : Nat
     leanEndLine : Nat
     authoredText : String
     correspondence : String := "verified" -- "verified" | "unverified_reword" | "disputed"
     deriving Inhabited, Repr, FromJson, ToJson
   ```
   - **Why passing `authoredOverlays` into `Distill.inspect` solves Issues 1, 2, AND 3 in one stroke**:
     - **Zero Duplication (Fixes Issue 3)**: When `Distill.inspect` builds `InteractiveStep[]` for a declaration, any contiguous group of generated `InteractiveStep`s whose `leanSpans` fall inside `[overlay.leanStartLine, overlay.leanEndLine]` (including `OriginRelation.partOf` multi-steps and multi-line tactic sequences) is **collapsed into ONE unified `InteractiveStep`** with:
       - `origin := .authored`
       - `id := overlay.nodeId` (or deterministic structural ID + `authoredNodeId := some overlay.nodeId`)
       - `leanSpans := mergedSpans` (covering the full authored range)
       - `text := annotateAuthoredText overlay.authoredText mergedSpanAtoms env concepts` — **preserving the user's exact authored prose while wrapping every recognized math operator, identifier, hypothesis, concept phrase, and cited theorem in live `Text.atom` nodes!**
       - **Unified Expandable Substeps (Fixes Issue 2)**: If the collapsed group contains ≥ 2 generated `InteractiveStep`s OR any constituent `ProofStep` has `expansion?.isSome`, Lean automatically sets `hasExpansion := true` and stores the underlying Lean-generated natural-prose `InteractiveStep[]` (NOT raw string bullet dumps!) as that step's expansion! If the authored step maps 1-to-1 to a single trivial tactic with no `expansion?` (e.g., `intro x hx`), `hasExpansion := false` — **no redundant `+ Details` button ever appears!**
     - **Split branch safety**: Branch headers (`kind == "branch"`) are never swallowed by a body overlay because overlays only match leaf/body steps (or match by exact span containment, excluding synthetic branch wrappers).

3. **Deprecate `ApplyEnglishStepResult.detailSteps`**:
   - In `lean/Distill/Bidirectional/Formalize.lean:2145, 2167, 3708, 4316`, stop falling back to `#[expl]` when `details.isEmpty`. Return `detailSteps := #[]` (kept empty for wire compatibility) because structured, non-redundant natural-prose expansions now come exclusively from `Distill.expandStep` on the verified `PresentedDecl`!

### 2. Unified TypeScript Types (`src/lib/lean/client.ts` & `src/lib/lean/englishDocument.ts`)

```ts
export type StepOrigin = 'authored' | 'generated';

export type SpanAtom = {
	triggers: string[];
	atom: AtomInfo;
};

export type InteractiveStep = {
	id: string;
	kind: string;
	text: TextPart[];
	leanSpans: RpcSpan[];
	originRelation: string;
	nodeIds: number[];
	tactic?: string | null;
	children: InteractiveStep[];
	hasExpansion: boolean;
	/** Unified provenance: 'authored' (user-written English) vs 'generated' (Lean informalizer). */
	origin: StepOrigin;
	/** Stable authored NodeId when origin === 'authored'. */
	authoredNodeId?: string | null;
	/** Live correspondence state when origin === 'authored'. */
	correspondenceStatus?: 'verified' | 'unverified_reword' | 'disputed' | 'stale' | null;
	/** Live InfoTree atoms covering leanSpans (used for client-side fallback enrichment). */
	spanAtoms?: SpanAtom[];
};

export type AuthoredOverlay = {
	nodeId: string;
	leanStartLine: number;
	leanEndLine: number;
	authoredText: string;
	correspondence: 'verified' | 'unverified_reword' | 'disputed';
};
```

### 3. Unified Data Flow & Elimination of Stale State (Fixes Issue 4)

```
User edits English OR Lean
        │
        ▼
  Single DocumentStore (code + correspondenceMap + documentRevision)
        │  - ONE map (`correspondenceMap` keyed by `NodeId`)
        │  - `userEnglishMap`, `userDetailsMap`, `userCorrespondenceMap` REMOVED
        │  - Every edit reconciles `correspondenceMap` via exact `[startLine, endLine]` + `newLineCount`
        │    (including `handleEditDecl` shifting proof-body lines by `headerDelta`, not `endLine + 1`!)
        │  - Snapshot & localStorage serialize `{ code, title, langMode, documentRevision, correspondenceMap, codeHash }`
        ▼
  LeanEditor sends `Distill.inspect({ authoredOverlays })`
        │  - `authoredOverlays` derived purely from `Object.values(correspondenceMap)`
        │    where `entry.parsedKind === 'step' && entry.status !== 'stale'`
        ▼
  Lean elaborates + collapses authored spans + annotates prose with live InfoTree `AtomInfo`
        │
        ▼
  `DocumentInspection` (schemaVersion 2)
        │  - Single source of truth for `ProofView` & `ProofStepNode`
        │  - Every step (authored OR generated) renders via `<RichText parts={step.text} />`
        │  - ONE expand/collapse mechanism (`step.hasExpansion` → `Distill.expandStep`)
        │  - Zero `localDetailOpen`, zero `customEnglish`, zero `customDetails`
```

**Additional stale-state safeguards**:
- **Content-hash validation on reload**: Persist a lightweight FNV-1a hash of `code` alongside `correspondenceMap` in `localStorage`. On reload, if `correspondenceMap` entries have out-of-bounds `leanRange` or mismatched hash, prune them cleanly rather than overlaying stale text onto wrong lines.
- **Monotonic inspection version guard**: Only accept `Distill.inspect` responses whose `version` matches the latest sent document version; reset `editing` / `insertingPos` in `ProofStepNode` when `step.id` or `documentRevision` changes.
- **Fix `handleEditDecl` header-delta shifting**: Compute `headerDelta = incomingHeaderLines.length - existingHeaderLines.length` in `replaceDeclHeaderOrPassage` (`englishDocument.ts:674–752`) and shift proof-body correspondence entries (`existingHeaderEnd + 1 .. effectiveEnd`) by `headerDelta` while marking them `'stale'` until Lean re-verifies.
- **Fix `handleDeleteDecl` blank-line accounting**: Return `actualRemovedStartLine` and `actualRemovedEndLine` from `deleteDeclRange` (`englishDocument.ts:580–634`) so range reconciliation shifts from the exact removed window.

---

## Section C: `/app/levels` Reusability Contract

Audited all files under `src/routes/app/levels/`:
- `src/routes/app/levels/[slug]/+page.svelte` (563 lines)
- `src/routes/app/levels/[slug]/+page.server.ts` (66 lines)

### Exact Shared Components, Props, Bindings, and Callbacks Used by `/app/levels`

| Component | Exact Props / Bindings / Methods Relied On by `/app/levels/[slug]/+page.svelte` | Compatibility Requirement for Iteration 4 |
|---|---|---|
| **`ProofView.svelte`** (lines 399–421) | `bind:this={proofView}` (calls `proofView.scrollToLeanLine(line)` at line 366), `bind:syncScroll`, `showSyncScroll`, `showContextHover`, `heading`, `inspection`, `fallbackLines`, `translationError`, `activeLine`, `selectedStepId`, `onhoverSpans`, `onselectStep`, `onhoverContext`, `onleaveContext`, `onscrollLine`, `resolveAtom`, `expandStep`, `theoremLevels`. Note: `editableEnglish` is **omitted** (defaults to `false`). | **MUST preserve 100%** of these props, `scrollToLeanLine` export, and read-only (`editableEnglish={false}`) appearance. All new authoring/unified-IR fields (`origin`, `spanAtoms`, etc.) must be optional with safe defaults (`origin = 'generated'`). |
| **`ProofStepNode.svelte`** (used internally by `ProofView`) | Receives `declName`, `step`, `nextStep`, `depth`, `collapsedIds`, `expandedDetails`, `loadingDetails`, `selectedStepId`, `activeLine`, `showContextHover`, `ontoggleTree`, `ontoggleDetail`, `onhoverSpans`, `onselectStep`, `onhoverContext`, `onleaveContext`, `resolveAtom`, `theoremLevels`. | Removing `userEnglishMap`, `userDetailsMap`, `userCorrespondenceMap`, and `localDetailOpen` has **zero impact** on `/app/levels` (it never passed them). Keep `showContextHover` inter-step `⊢` dividers and `hasExpansion` → `ontoggleDetail` intact. |
| **`LeanEditor.svelte`** (lines 346–372) | `bind:this={leanEditor}` (calls `goalAt(line, char)`, `goTo(line, char)`, `scrollToLine(line)`, `resolveAtom(kind, leanName, title)`, `expandStep(decl, stepId)`), `bind:value={code}`, `lockedLines`, `highlightedSpans`, `showContextHover`, `onhoverContext`, `onleaveContext`, `onstatus`, `ondiagnostics`, `oninspection`, `oncursor`, `onscrollline`, `{#snippet titleBar()}`. | **MUST preserve 100%** of props, snippet, and imperative methods. Adding optional `authoredOverlays?: AuthoredOverlay[]` prop (default `[]`) is purely additive and invisible to `/app/levels`. |
| **`ProofContext.svelte`** (lines 377–385) | `goalAt`, `loading`, `status`, `heading`, `resolveAtom`, `theoremLevels`. | **MUST preserve 100%**. |
| **`ProofContextPopover.svelte`** (lines 425–437) | `open`, `anchorRect`, `goalAt`, `loading`, `initialPhase`, `onenter`, `onleave`, `onclose`, `resolveAtom`, `theoremLevels`, plus exported `type ContextHoverRequest`. | **MUST preserve 100%** (and reuse in `/app/lean` when the right inspector drawer is collapsed!). |
| **`LeanResults.svelte`** (lines 389–395) | `status`, `diagnostics`, `onselect(line, character)`. | **MUST preserve 100%**. |
| **`RichText.svelte`** & **`AtomHover.svelte`** (lines 322, 324, 341) | `text` prop (Markdown/LaTeX string), `parts` prop (`TextPart[]`), `resolveAtom`, `theoremLevels`. | **MUST preserve 100%**. |
| **`LevelLayout.svelte`** (lines 300–423) | `title`, `help`, `oninspectorcollapsed`, `onbothvisible`, snippets `toolbar`, `goal`, `brief`, `editor`, `output`, `diagnostics`, `translation`. | **Do not modify** for `/app/lean` redesign; `/app/lean` should use its own dedicated writing-environment shell. |
| **`src/lib/lean/client.ts`** | `DocumentInspection`, `InteractiveDecl`, `InteractiveStep`, `GoalAtResult`, `Diagnostic`, `LineTranslation`, `RpcSpan`, `AtomInfo`, `AtomKind`, `TextPart`. | Keep all existing fields; make new schema-v2 fields (`origin`, `authoredNodeId`, `correspondenceStatus`, `spanAtoms`) backward-compatible with defaults in `normalizeStep()`. |

---

## Section D: Polished `/app/lean` Editor Redesign Spec

### Design Vision: Obsidian / Typora / VS Code-Caliber Mathematical Writing Environment

Transform `/app/lean` from a 4-box debug dashboard into a **calm, single-document mathematical notebook** where prose, typeset LaTeX, live hover definitions, and formal verification feel native — while Lean source, Proof Context, Diagnostics, and Project Files remain 1-click / 1-shortcut away as contextual drawers.

### 1. Layout Architecture

- **Slim Single-Row Command Bar (44px height, replacing the 110px `.top-bar` + `.proof-toolbar`)**:
  - **Left**: Inline editable document title (click to rename, no marketing `<h1>`/`<p>` banner) + subtle file/save status dot (`Saved` / `Saving…`).
  - **Center**: Clean 3-mode view pill: `Write` (default: focused single-document English canvas, max-width `760px` centered) | `Split` (side-by-side Lean + English) | `Lean` (full CodeMirror).
  - **Right**:
    - Compact **Verification Pill** (e.g., `✓ Verified` / `● 2 incomplete` / `✕ 1 error`) — clicking opens/focuses the Diagnostics drawer.
    - Icon toggles for contextual drawers: **Project Files** (`Cmd/Ctrl+B`), **Proof Context & Diagnostics** (`Cmd/Ctrl+I`, **collapsed by default** in `Write` mode, with `ProofContextPopover` active on hover just like `/app/levels`!), and **Document Menu `⋯`** (`New document`, `Load .lean`, `Export .lean`, `Samples ▸`, `Undo / Redo`).
- **Focused Single-Document Canvas (`Write` mode default)**:
  - Generous reading typography (`font-family: var(--font-reading)`, `1.02rem`, `line-height: 1.72`, centered `max-width: 48rem`, ample vertical rhythm).
  - No outer `.panel` box border around the document; the canvas breathes like a clean paper/Obsidian page.
  - Declarations render as clean mathematical blocks (Theorem / Lemma / Definition / Concept / Passage) with subtle left accent bars — **zero** monospace `declName` clutter in `Write` mode (moved to hover tooltip / inspector / `Split` mode), **zero** `L78` line badges in `Write` mode.
  - Floating subtle `+` insert trigger on hover between blocks (or `/` slash-command menu at the end of the document) instead of permanent dashed `+ Insert here` boxes.
- **Contextual Drawers (Collapsed by Default in `Write` Mode)**:
  - **Left Drawer (`ProjectExplorer`)**: Slides open on `Cmd/Ctrl+B` or toolbar icon; overlays on narrow viewports.
  - **Right Drawer (`Inspector`: tabbed `Context` | `Diagnostics` | `Provenance`)**: Collapsed by default in `Write` mode (auto-badge shows error count); opens on `Cmd/Ctrl+I` or clicking the Verification Pill or any error callout. When collapsed, hovering between steps reveals `ProofContextPopover` (reusing `/app/levels`'s exact component).
  - **Bottom / Split Lean Peek**: In `Write` mode, clicking a step's subtle `<>` icon (or pressing `Cmd/Ctrl+\`) smoothly opens the `Split` Lean editor scrolled directly to that step's `leanSpans`.

### 2. Unified Step Interaction & Visual Language

- **Identical first-class treatment for authored and generated steps**:
  - Both render through `<RichText parts={step.text} {resolveAtom} {theoremLevels} />` with live dotted-underline semantic hover atoms (`AtomHover`) on every operator, definition, theorem, and hypothesis.
  - Subtle, non-intrusive origin cue only in Inspector/Provenance (never noisy badges on verified steps). Correspondence pills (`Needs check` / `Unverified wording`) appear **only** when a step is actually `disputed` or `unverified_reword`.
- **Single Expand/Collapse Affordance**:
  - Structural children (`claim`, `split` branches) use the left disclosure chevron (`▸` / `▾`).
  - Hidden formal detail (`step.hasExpansion === true`) uses a single subtle inline disclosure pill (`Show detail` / `Hide detail` — or `⋯`) that expands via `Distill.expandStep` into indented natural-prose `<ProofStepNode>` children with full hover atoms.
  - **Never** shown on trivial 1-to-1 steps.
- **Clean Inline Step Actions**:
  - Clicking a step selects it (syncing Lean & Proof Context); double-clicking (or pressing `Enter` on a selected step) enters inline `MathTextInput` editing cleanly with `Save` (`Enter`) and `Cancel` (`Esc`), moving `Keep wording only (unverified)` into a secondary subtle link rather than a competing primary button.
  - Hovering a step reveals a compact, low-contrast floating action pill (`✎`, `+`, `×`) on the right margin — no `+↑` / `+↓` glyph clutter.

### 3. Keyboard-Driven Authoring

| Shortcut | Action |
|---|---|
| `Cmd/Ctrl + K` | Command palette (Insert Theorem / Lemma / Definition / Concept / Passage, Switch Sample, Export `.lean`) |
| `Cmd/Ctrl + \` | Toggle `Write` ↔ `Split` (Lean + English) |
| `Cmd/Ctrl + I` | Toggle Inspector drawer (`Context` / `Diagnostics`) |
| `Cmd/Ctrl + B` | Toggle Project Files drawer |
| `Cmd/Ctrl + Z` / `Cmd/Ctrl + Shift + Z` | Unified Undo / Redo (restoring `code` + `correspondenceMap` atomically) |
| `Cmd/Ctrl + S` | Save document immediately |
| `Enter` / `Esc` (in `MathTextInput`) | Submit step / cancel inline edit |
| `$` or `Cmd/Ctrl + M` (in `MathTextInput`) | Enter inline typeset MathLive expression |

### 4. Implementation Sequence for Iteration 4 Builders

1. **Lean IR & RPC (`lean/Distill/Informalizer/Render.lean`, `Translate.lean`, `Bidirectional/Formalize.lean`)**:
   - Add `StepSourceOrigin`, `SpanAtom`, `AuthoredOverlay`, and `origin`/`spanAtoms` to `InteractiveStep` (`schemaVersion := 2`).
   - Implement span-range collapsing + InfoTree atom annotation in `inspectTreesWithSource` when `authoredOverlays` are provided; wire collapsed generated steps into `expandStep`.
   - Remove the forced `#[expl]` fallback in `Formalize.lean:2145, 2167`.
2. **Frontend Document Engine (`src/lib/lean/client.ts`, `src/lib/lean/englishDocument.ts`)**:
   - Update `normalizeStep` for `schemaVersion := 2` defaults (keeping `/app/levels` 100% compatible).
   - Remove `userEnglishMap`, `userDetailsMap`, `userCorrespondenceMap` from `DocumentSnapshot`/`PersistedSandboxDocument`; make `correspondenceMap` the single overlay store with content-hash validation and fixed `replaceDeclHeaderOrPassage` / `deleteDeclRange` line-delta reconciliation.
3. **Shared Proof Components (`src/lib/components/ProofView.svelte`, `ProofStepNode.svelte`, `LeanEditor.svelte`)**:
   - Pass `authoredOverlays` into `LeanEditor` → `Distill.inspect`.
   - Remove `customEnglish`, `customDetails`, `localDetailOpen`, and the `<ul>` formal-details dump from `ProofStepNode.svelte`; render all steps and expansions uniformly.
   - Verify `/app/levels/[slug]` passes all props unchanged with zero regressions.
4. **Polished `/app/lean` Shell (`src/routes/app/lean/+page.svelte`)**:
   - Implement the slim command bar, centered `Write` canvas, collapsible Inspector + `ProofContextPopover`, `Split` / `Lean` view modes, and keyboard shortcuts.
