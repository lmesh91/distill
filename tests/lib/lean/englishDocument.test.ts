import assert from 'node:assert/strict';
import { test } from 'node:test';
import {
	BLANK_DEMO_DOCUMENT,
	SANDBOX_STORAGE_KEY,
	UndoRedoManager,
	clearDocumentStorage,
	computeCodeHash,
	createHistory,
	deleteDeclRange,
	deriveAuthoredOverlays,
	insertBlockAtLine,
	insertStepAtLine,
	loadDocumentFromStorage,
	pushHistory,
	reconcileCorrespondenceOnRename,
	redoHistory,
	composeEnglishDefinition,
	composeEnglishStatement,
	normalizeMathToLean,
	renameSymbolInDocument,
	replaceDeclHeaderOrPassage,
	saveDocumentToStorage,
	slugifyTitleToIdent,
	applyProvenanceToCorrespondence,
	composeAuthoritativeDecl,
	createNodeId,
	insertStepAtLineWithCorrespondence,
	nextNodeSequence,
	sanitizeNoticeForEnglishUi,
	undoHistory,
	upsertCorrespondence,
	type CorrespondenceMap,
	type DocumentSnapshot,
	type StorageLike
} from '../../../src/lib/lean/englishDocument.ts';

function makeMockStorage(): StorageLike & { store: Map<string, string> } {
	const store = new Map<string, string>();
	return {
		store,
		getItem(key: string) {
			return store.get(key) ?? null;
		},
		setItem(key: string, value: string) {
			store.set(key, value);
		},
		removeItem(key: string) {
			store.delete(key);
		}
	};
}

test('BLANK_DEMO_DOCUMENT imports Distill and contains an intro passage', () => {
	assert.match(BLANK_DEMO_DOCUMENT, /^import Distill\nopen Distill/);
	assert.match(BLANK_DEMO_DOCUMENT, /\/-!\n# Untitled Document/);
});

test('slugifyTitleToIdent converts English titles and avoids collisions & keywords', () => {
	assert.equal(slugifyTitleToIdent('Reflexivity of inclusion', 'thm'), 'reflexivity_of_inclusion');
	assert.equal(slugifyTitleToIdent('  $A \\cap B$ Commutativity!  ', 'thm'), 'a_b_commutativity');
	assert.equal(slugifyTitleToIdent('', 'my_lemma'), 'my_lemma');
	assert.equal(slugifyTitleToIdent('123 Theorem', 'thm'), 'thm_123_theorem');
	assert.equal(slugifyTitleToIdent('theorem', 'thm'), 'theorem_decl');

	const existing = `
theorem reflexivity_of_inclusion : True := by trivial
theorem reflexivity_of_inclusion_2 : True := by trivial
`;
	assert.equal(
		slugifyTitleToIdent('Reflexivity of inclusion', 'thm', existing),
		'reflexivity_of_inclusion_3'
	);
});

test('insertBlockAtLine inserts at top, middle, and bottom cleanly', () => {
	const base = `import Distill
open Distill

theorem first : True := by
  trivial

theorem second : True := by
  trivial
`;

	// Top (after import/open)
	const atTop = insertBlockAtLine(base, -1, '/-!\nIntro note.\n-/');
	assert.equal(atTop.insertedStartLine, 3);
	assert.equal(
		atTop.code,
		`import Distill
open Distill

/-!
Intro note.
-/

theorem first : True := by
  trivial

theorem second : True := by
  trivial
`
	);

	// Middle (after `first`, which ends on line 4)
	const atMid = insertBlockAtLine(base, 4, 'lemma mid : True := by\n  sorry');
	assert.equal(atMid.insertedStartLine, 6);
	assert.equal(
		atMid.code,
		`import Distill
open Distill

theorem first : True := by
  trivial

lemma mid : True := by
  sorry

theorem second : True := by
  trivial
`
	);

	// Bottom (afterLine === null)
	const atBottom = insertBlockAtLine(base, null, 'theorem third : True := by\n  sorry');
	assert.equal(atBottom.insertedStartLine, 9);
	assert.match(atBottom.code, /theorem second : True := by\n  trivial\n\ntheorem third : True := by\n  sorry\n$/);
});

test('insertBlockAtLine respects attached distill_citation after target declaration', () => {
	const base = `import Distill
open Distill

theorem first : True := by
  trivial
distill_citation first "First theorem"

theorem second : True := by
  trivial
`;
	const res = insertBlockAtLine(base, 4, 'lemma mid : True := by\n  sorry');
	assert.equal(
		res.code,
		`import Distill
open Distill

theorem first : True := by
  trivial
distill_citation first "First theorem"

lemma mid : True := by
  sorry

theorem second : True := by
  trivial
`
	);
});

test('deleteDeclRange removes declaration and attached distill_citation without extra blank lines and reports exact removed window', () => {
	const base = `import Distill
open Distill

theorem first : True := by
  trivial
distill_citation first "First"

theorem second : True := by
  trivial
`;
	let corr: CorrespondenceMap = {};
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_1',
		documentRevision: 1,
		authoredText: 'By trivial.',
		authoredSpan: { start: 0, end: 11 },
		leanRange: { startLine: 4, endLine: 4 },
		parsedKind: 'step',
		status: 'verified',
		declName: 'first'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_2',
		documentRevision: 1,
		authoredText: 'Second trivial.',
		authoredSpan: { start: 0, end: 15 },
		leanRange: { startLine: 8, endLine: 8 },
		parsedKind: 'step',
		status: 'verified',
		declName: 'second'
	});

	const res = deleteDeclRange(base, 3, 4, { correspondence: corr, documentRevision: 1 });
	assert.equal(
		res.code,
		`import Distill
open Distill

theorem second : True := by
  trivial
`
	);
	assert.equal(res.actualRemovedStartLine, 3);
	assert.equal(res.actualRemovedEndLine, 6);
	assert.equal(res.removedLines, 4);
	// `step_1` inside deleted decl is purged; `step_2` shifts from line 8 to exact line 4 (`  trivial`)
	assert.equal(res.correspondence['step_1'], undefined);
	assert.equal(res.correspondence['step_2'].leanRange.startLine, 4);
	assert.equal(res.correspondence['step_2'].leanRange.endLine, 4);
	assert.equal(res.code.split('\n')[4], '  trivial');
});

test('replaceDeclHeaderOrPassage replaces passages/definitions in full', () => {
	const base = `import Distill
open Distill

/-!
Old exposition.
-/

def MySet (α : Type) : Set α := ∅
`;
	const r1 = replaceDeclHeaderOrPassage(base, 'Passage', 3, 5, '/-!\nNew exposition.\n-/');
	assert.match(r1.code, /\/-!\nNew exposition\.-\/|\/-!\nNew exposition\.\n-\//);
	assert.match(r1.code, /def MySet/);

	const r2 = replaceDeclHeaderOrPassage(
		r1.code,
		'Definition',
		7,
		7,
		'def MySet (α : Type) : Set α := Set.univ'
	);
	assert.match(r2.code, /def MySet \(α : Type\) : Set α := Set\.univ/);
});

test('replaceDeclHeaderOrPassage replaces ONLY header for Theorem/Lemma, preserves proof body, and shifts proof-body correspondence by headerDelta', () => {
	const base = `import Distill
open Distill

theorem subset_rfl {α : Type} (A : Set α) : A ⊆ A := by
  intro x hx
  exact hx

theorem dependent {α : Type} (A : Set α) : A ⊆ A := by
  exact subset_rfl A
`;
	// Line 3: theorem subset_rfl ...
	// Line 4:   intro x hx
	// Line 5:   exact hx
	// Line 7: theorem dependent ...
	// Line 8:   exact subset_rfl A
	let corr: CorrespondenceMap = {};
	corr = upsertCorrespondence(corr, {
		nodeId: 'decl_1',
		documentRevision: 1,
		authoredText: 'Every set is a subset of itself.',
		authoredSpan: { start: 0, end: 32 },
		leanRange: { startLine: 3, endLine: 5 },
		parsedKind: 'theorem',
		status: 'verified',
		declName: 'subset_rfl'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_body_1',
		documentRevision: 1,
		authoredText: 'Let $x \\in A$.',
		authoredSpan: { start: 0, end: 14 },
		leanRange: { startLine: 4, endLine: 4 },
		parsedKind: 'step',
		status: 'verified',
		declName: 'subset_rfl'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_body_2',
		documentRevision: 1,
		authoredText: 'Then $x \\in A$ directly.',
		authoredSpan: { start: 0, end: 24 },
		leanRange: { startLine: 5, endLine: 5 },
		parsedKind: 'step',
		status: 'verified',
		declName: 'subset_rfl'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_downstream',
		documentRevision: 1,
		authoredText: 'By reflexivity.',
		authoredSpan: { start: 0, end: 15 },
		leanRange: { startLine: 8, endLine: 8 },
		parsedKind: 'step',
		status: 'verified',
		declName: 'dependent'
	});

	// Multi-line incoming header (2 lines instead of 1 -> headerDelta = +1)
	const newSnippet = `theorem subset_rfl {α : Type} (A B : Set α)
    : A ⊆ B := by
  sorry`;

	const res = replaceDeclHeaderOrPassage(base, 'Theorem', 3, 5, newSnippet, {
		correspondence: corr,
		documentRevision: 1
	});
	assert.equal(
		res.code,
		`import Distill
open Distill

theorem subset_rfl {α : Type} (A B : Set α)
    : A ⊆ B := by
  intro x hx
  exact hx

theorem dependent {α : Type} (A : Set α) : A ⊆ A := by
  exact subset_rfl A
`
	);
	const lines = res.code.split('\n');
	// Proof-body steps shifted by +1 and marked stale (not dropped!)
	assert.equal(res.correspondence['step_body_1'].leanRange.startLine, 5);
	assert.equal(res.correspondence['step_body_1'].leanRange.endLine, 5);
	assert.equal(res.correspondence['step_body_1'].status, 'stale');
	assert.equal(lines[5], '  intro x hx');

	assert.equal(res.correspondence['step_body_2'].leanRange.startLine, 6);
	assert.equal(res.correspondence['step_body_2'].leanRange.endLine, 6);
	assert.equal(res.correspondence['step_body_2'].status, 'stale');
	assert.equal(lines[6], '  exact hx');

	// Downstream step also shifted by +1 and marked stale
	assert.equal(res.correspondence['step_downstream'].leanRange.startLine, 9);
	assert.equal(res.correspondence['step_downstream'].leanRange.endLine, 9);
	assert.equal(res.correspondence['step_downstream'].status, 'stale');
	assert.equal(lines[9], '  exact subset_rfl A');
});

test('renameSymbolInDocument renames whole identifiers, skips substrings & import/open', () => {
	const base = `import Distill
open Distill

def foo (n : Nat) : Nat := n + 1
def foo_bar (n : Nat) : Nat := foo n + foo' n
def foo' (n : Nat) : Nat := foo n
`;
	const res = renameSymbolInDocument(base, 'foo', 'inc');
	assert.equal(res.replacements, 3);
	assert.equal(
		res.code,
		`import Distill
open Distill

def inc (n : Nat) : Nat := n + 1
def foo_bar (n : Nat) : Nat := inc n + foo' n
def foo' (n : Nat) : Nat := inc n
`
	);

	// Does not touch import/open even if symbol matches
	const impRes = renameSymbolInDocument(base, 'Distill', 'Other');
	assert.equal(impRes.replacements, 0);
	assert.equal(impRes.code, base);
});

test('reconcileCorrespondenceOnRename updates declName and symbol references without corrupting nodeIds or LaTeX commands', () => {
	let corr: CorrespondenceMap = {};
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_foo_1',
		documentRevision: 1,
		authoredText: 'Apply foo and \\foo to get foo_bar.',
		authoredSpan: { start: 0, end: 34 },
		leanRange: { startLine: 4, endLine: 4 },
		parsedKind: 'step',
		status: 'verified',
		declName: 'foo'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'decl_ns_2',
		documentRevision: 1,
		authoredText: 'Qualified theorem.',
		authoredSpan: { start: 0, end: 18 },
		leanRange: { startLine: 8, endLine: 9 },
		parsedKind: 'theorem',
		status: 'verified',
		declName: 'MyNs.foo'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_unrelated_3',
		documentRevision: 1,
		authoredText: 'Unrelated step.',
		authoredSpan: { start: 0, end: 15 },
		leanRange: { startLine: 12, endLine: 12 },
		parsedKind: 'step',
		status: 'verified',
		declName: 'other'
	});

	const next = reconcileCorrespondenceOnRename(corr, 'foo', 'bar', 2);
	// nodeIds remain intact
	assert.ok(next['step_foo_1']);
	assert.ok(next['decl_ns_2']);
	assert.ok(next['step_unrelated_3']);
	assert.equal(next['step_foo_1'].nodeId, 'step_foo_1');
	assert.equal(next['step_foo_1'].declName, 'bar');
	// Whole identifier `foo` updated, `\foo` and `foo_bar` untouched
	assert.equal(next['step_foo_1'].authoredText, 'Apply bar and \\foo to get foo_bar.');
	assert.equal(next['step_foo_1'].status, 'stale');
	assert.equal(next['step_foo_1'].documentRevision, 2);
	// Namespace-qualified declName updated cleanly
	assert.equal(next['decl_ns_2'].declName, 'MyNs.bar');
	assert.equal(next['decl_ns_2'].status, 'stale');
	// Unaffected entry preserved verbatim
	assert.equal(next['step_unrelated_3'].status, 'verified');
	assert.equal(next['step_unrelated_3'].documentRevision, 1);
});

test('deriveAuthoredOverlays derives sorted overlays purely from non-stale step correspondence entries', () => {
	let corr: CorrespondenceMap = {};
	corr = upsertCorrespondence(corr, {
		nodeId: 'decl_1',
		documentRevision: 1,
		authoredText: 'Header text should not be a step overlay.',
		authoredSpan: { start: 0, end: 41 },
		leanRange: { startLine: 3, endLine: 6 },
		parsedKind: 'theorem',
		status: 'verified',
		declName: 't'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_late',
		documentRevision: 1,
		authoredText: 'Conclude immediately.',
		authoredSpan: { start: 0, end: 21 },
		leanRange: { startLine: 10, endLine: 10 },
		parsedKind: 'step',
		status: 'unverified_reword',
		declName: 't'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_early',
		documentRevision: 1,
		authoredText: 'Let $x \\in A$.',
		authoredSpan: { start: 0, end: 14 },
		leanRange: { startLine: 4, endLine: 5 },
		parsedKind: 'step',
		status: 'verified',
		declName: 't'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_disputed',
		documentRevision: 1,
		authoredText: 'Disputed wording.',
		authoredSpan: { start: 0, end: 17 },
		leanRange: { startLine: 7, endLine: 7 },
		parsedKind: 'step',
		status: 'disputed',
		declName: 't'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_stale',
		documentRevision: 1,
		authoredText: 'Should be skipped.',
		authoredSpan: { start: 0, end: 18 },
		leanRange: { startLine: 6, endLine: 6 },
		parsedKind: 'step',
		status: 'stale',
		declName: 't'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: 'step_error',
		documentRevision: 1,
		authoredText: 'Should also be skipped.',
		authoredSpan: { start: 0, end: 23 },
		leanRange: { startLine: 8, endLine: 8 },
		parsedKind: 'step',
		status: 'error',
		declName: 't'
	});

	const overlays = deriveAuthoredOverlays(corr);
	assert.deepEqual(overlays, [
		{
			nodeId: 'step_early',
			leanStartLine: 4,
			leanEndLine: 5,
			authoredText: 'Let $x \\in A$.',
			correspondence: 'verified'
		},
		{
			nodeId: 'step_disputed',
			leanStartLine: 7,
			leanEndLine: 7,
			authoredText: 'Disputed wording.',
			correspondence: 'disputed'
		},
		{
			nodeId: 'step_late',
			leanStartLine: 10,
			leanEndLine: 10,
			authoredText: 'Conclude immediately.',
			correspondence: 'unverified_reword'
		}
	]);
});

test('insertStepAtLine inserts before and after normal and bulleted proof lines', () => {
	const normal = `theorem t (P : Prop) (h : P) : P := by
  exact h
`;
	assert.equal(
		insertStepAtLine(normal, 1, 'have h1 : P := h', 'before'),
		`theorem t (P : Prop) (h : P) : P := by
  have h1 : P := h
  exact h
`
	);
	assert.equal(
		insertStepAtLine(normal, 1, 'trivial', 'after'),
		`theorem t (P : Prop) (h : P) : P := by
  exact h
  trivial
`
	);

	const bulleted = `theorem b : True ∧ True := by
  constructor
  · exact trivial
  · exact trivial
`;
	assert.equal(
		insertStepAtLine(bulleted, 2, 'have h : True := trivial', 'before'),
		`theorem b : True ∧ True := by
  constructor
  · have h : True := trivial
    exact trivial
  · exact trivial
`
	);
	assert.equal(
		insertStepAtLine(bulleted, 2, 'done', 'after'),
		`theorem b : True ∧ True := by
  constructor
  · exact trivial
    done
  · exact trivial
`
	);
});

test('pure history functions and UndoRedoManager push, undo, redo, and deduplicate', () => {
	const s0: DocumentSnapshot = {
		code: 'v0',
		title: 'Doc',
		correspondence: {}
	};
	const s1: DocumentSnapshot = {
		code: 'v1',
		title: 'Doc',
		correspondence: {
			step_1: {
				nodeId: 'step_1',
				documentRevision: 1,
				authoredText: 'step 1',
				authoredSpan: { start: 0, end: 6 },
				leanRange: { startLine: 1, endLine: 1 },
				parsedKind: 'step',
				status: 'verified'
			}
		}
	};
	const s2: DocumentSnapshot = {
		code: 'v2',
		title: 'Doc 2',
		correspondence: s1.correspondence
	};

	let h = createHistory(s0, 10);
	h = pushHistory(h, s0); // duplicate no-op
	assert.equal(h.past.length, 0);

	h = pushHistory(h, s1);
	h = pushHistory(h, s2);
	assert.equal(h.present.code, 'v2');
	assert.equal(h.past.length, 2);

	h = undoHistory(h);
	assert.equal(h.present.code, 'v1');
	assert.equal(h.future.length, 1);

	h = redoHistory(h);
	assert.equal(h.present.code, 'v2');
	assert.equal(h.future.length, 0);

	// Class wrapper
	const mgr = new UndoRedoManager(s0);
	assert.equal(mgr.canUndo, false);
	assert.equal(mgr.canRedo, false);
	mgr.push(s1);
	assert.equal(mgr.canUndo, true);
	assert.equal(mgr.undo()?.code, 'v0');
	assert.equal(mgr.canRedo, true);
	assert.equal(mgr.redo()?.code, 'v1');
});

test('saveDocumentToStorage and loadDocumentFromStorage validate codeHash, prune out-of-bounds entries, and handle corrupt JSON safely', () => {
	const mock = makeMockStorage();
	assert.equal(loadDocumentFromStorage(mock), null);

	const corr: CorrespondenceMap = {
		step_ok: {
			nodeId: 'step_ok',
			documentRevision: 1,
			authoredText: 'Let $x \\in A$.',
			authoredSpan: { start: 0, end: 14 },
			leanRange: { startLine: 2, endLine: 3 },
			parsedKind: 'step',
			status: 'verified',
			declName: 'thm'
		}
	};
	const saved = saveDocumentToStorage(
		{
			code: BLANK_DEMO_DOCUMENT,
			title: 'My Notes',
			langMode: 'english',
			correspondence: corr
		},
		mock
	);
	assert.ok(saved);
	assert.equal(saved.codeHash, computeCodeHash(BLANK_DEMO_DOCUMENT));
	assert.ok(saved.savedAt.length > 0);
	assert.ok(mock.store.has(SANDBOX_STORAGE_KEY));

	const loaded = loadDocumentFromStorage(mock);
	assert.deepEqual(loaded, saved);

	// Mismatched codeHash prunes all stale correspondence entries on reload
	const tamperedHash = { ...saved, codeHash: 'deadbeef' };
	mock.setItem(SANDBOX_STORAGE_KEY, JSON.stringify(tamperedHash));
	const loadedMismatch = loadDocumentFromStorage(mock);
	assert.ok(loadedMismatch);
	assert.deepEqual(loadedMismatch.correspondence, {});
	assert.equal(loadedMismatch.codeHash, computeCodeHash(BLANK_DEMO_DOCUMENT));

	// Matching codeHash still prunes out-of-bounds leanRange entries
	const withOob = {
		...saved,
		correspondence: {
			...corr,
			step_oob: {
				nodeId: 'step_oob',
				documentRevision: 1,
				authoredText: 'Out of bounds.',
				authoredSpan: { start: 0, end: 14 },
				leanRange: { startLine: 999, endLine: 1000 },
				parsedKind: 'step',
				status: 'verified'
			}
		}
	};
	mock.setItem(SANDBOX_STORAGE_KEY, JSON.stringify(withOob));
	const loadedOob = loadDocumentFromStorage(mock);
	assert.ok(loadedOob?.correspondence?.['step_ok']);
	assert.equal(loadedOob?.correspondence?.['step_oob'], undefined);

	// Corrupt JSON returns null gracefully
	mock.setItem(SANDBOX_STORAGE_KEY, '{not valid json');
	assert.equal(loadDocumentFromStorage(mock), null);

	clearDocumentStorage(mock);
	assert.equal(mock.store.has(SANDBOX_STORAGE_KEY), false);
});

test('composeEnglishDefinition emits valid Lean defs for empty set, universal set, set difference, and disjoint sets', () => {
	const empty = composeEnglishDefinition(
		'empty_set',
		'The empty set $\\emptyset$ is defined by $\\emptyset := \\{x \\mid \\mathrm{False}\\}$.'
	);
	assert.ok(empty);
	assert.equal(empty.leanCode, 'def empty_set {α : Type} : Set α :=\n  {x | False}');

	const univ = composeEnglishDefinition(
		'universal_set',
		'The universal set $U$ is defined by $U := \\{x \\mid \\mathrm{True}\\}$.'
	);
	assert.ok(univ);
	assert.equal(univ.leanCode, 'def universal_set {α : Type} : Set α :=\n  {x | True}');

	const diff = composeEnglishDefinition(
		'set_diff',
		'The set difference $A \\setminus B$ is defined by $A \\setminus B := \\{x \\mid x \\in A \\land x \\notin B\\}$.'
	);
	assert.ok(diff);
	assert.equal(
		diff.leanCode,
		'def set_diff {α : Type} (A B : Set α) : Set α :=\n  {x | x ∈ A ∧ x ∉ B}'
	);

	const disjoint = composeEnglishDefinition(
		'Disjoint',
		'Two sets $A$ and $B$ are disjoint, written $\\mathrm{Disjoint}(A, B)$, if $A \\cap B \\subseteq \\emptyset$.',
		'',
		empty.leanCode
	);
	assert.ok(disjoint);
	assert.equal(disjoint.defName, 'Disjoint');
	assert.match(disjoint.leanCode, /^def Disjoint \{α : Type\} \(A B : Set α\) : Prop :=/);
	assert.ok(disjoint.leanCode.includes('A ∩ B ⊆ {x | False}') || disjoint.leanCode.includes('A ∩ B ⊆ empty_set'));
});

test('composeEnglishStatement handles universal set quantifiers, Disjoint, set difference, primes, and strips cross-refs', () => {
	const existing = `def empty_set {α : Type} : Set α :=
  {x | False}

def Disjoint {α : Type} (A B : Set α) : Prop :=
  A ∩ B ⊆ empty_set`;

	const s1 = composeEnglishStatement('theorem', 'refl_sub', 'For every set $A$, $A \\subseteq A$.');
	assert.ok(s1);
	assert.equal(s1, 'theorem refl_sub {α : Type} (A : Set α) : A ⊆ A := by\n  sorry');

	const s2 = composeEnglishStatement(
		'theorem',
		'disjoint_sub',
		"For all sets $A, B, A', B'$, if $A$ and $B$ are disjoint, $A' \\subseteq A$, and $B' \\subseteq B$, then $A'$ and $B'$ are disjoint (Theorem 3.1).",
		'',
		existing
	);
	assert.ok(s2);
	assert.ok(!s2.includes('Theorem 3.1'));
	assert.ok(s2.includes("(A B A' B' : Set α)"));
	assert.ok(s2.includes('(h1 : Disjoint A B)'));
	assert.ok(s2.includes("(h2 : A' ⊆ A)"));
	assert.ok(s2.includes("(h3 : B' ⊆ B)"));
	assert.ok(s2.includes(": Disjoint A' B' := by"));

	const s3 = composeEnglishStatement(
		'lemma',
		'diff_sub',
		'For all sets $A, B$, $A \\setminus B \\subseteq A$.'
	);
	assert.ok(s3);
	assert.equal(
		s3,
		'theorem diff_sub {α : Type} (A B : Set α) : {x | x ∈ A ∧ x ∉ B} ⊆ A := by\n  sorry'
	);
});

test('renameSymbolInDocument skips line comments, nested block comments, docstrings, and string literals', () => {
	const doc = `import Distill
-- Keep A untouched in line comment
/-!
Block comment mentioning A and /- nested A -/ still untouched.
-/
/-- Docstring mentioning A untouched. -/
theorem demo {α : Type} (A B : Set α) : A ⊆ A := by
  exact subset_rfl
distill_citation demo "A stays in string literal"`;

	const res = renameSymbolInDocument(doc, 'A', 'X');
	assert.equal(res.replacements, 3);
	assert.ok(res.code.includes('-- Keep A untouched in line comment'));
	assert.ok(res.code.includes('Block comment mentioning A and /- nested A -/ still untouched.'));
	assert.ok(res.code.includes('/-- Docstring mentioning A untouched. -/'));
	assert.ok(res.code.includes('distill_citation demo "A stays in string literal"'));
	assert.ok(res.code.includes('theorem demo {α : Type} (X B : Set α) : X ⊆ X := by'));
});

test('composeEnglishStatement always emits theorem keyword for Lemma cards in pure Lean 4', () => {
	const lem = composeEnglishStatement(
		'lemma',
		'InterSubsetRight',
		'For all sets $A, B$, $A \\cap B \\subseteq B$.',
		'Right Intersection Inclusion'
	);
	assert.ok(lem);
	assert.ok(lem.startsWith('theorem InterSubsetRight '));
	assert.ok(!/^lemma\b/m.test(lem));
	assert.ok(lem.includes('distill_citation InterSubsetRight "Right Intersection Inclusion"'));
});

test('normalizeMathToLean preserves command boundaries when stripping \\mathrm and \\text', () => {
	assert.equal(normalizeMathToLean('\\{x\\mid\\mathrm{False}\\}'), '{x | False}');
	assert.equal(normalizeMathToLean('\\{x\\mid\\mathrm{True}\\}'), '{x | True}');
	assert.equal(normalizeMathToLean('\\{x\\mid\\text{False}\\}'), '{x | False}');
	assert.equal(normalizeMathToLean('x\\in B\\to\\mathrm{False}'), 'x ∈ B → False');
	assert.equal(
		normalizeMathToLean('\\forall x,x\\in A\\to x\\in B\\to\\mathrm{False}'),
		'∀ x, x ∈ A → x ∈ B → False'
	);
});

test('composeEnglishDefinition infers Set α for MathLive set-builders and compiles Disjoint variants', () => {
	const emptyNoSpace = composeEnglishDefinition(
		'empty_set',
		'The empty set $\\emptyset$ is defined by $\\emptyset := \\{x\\mid\\mathrm{False}\\}$.'
	);
	assert.ok(emptyNoSpace);
	assert.equal(emptyNoSpace.leanCode, 'def empty_set {α : Type} : Set α :=\n  {x | False}');

	const univNoSpace = composeEnglishDefinition(
		'universal_set',
		'The universal set $U$ is defined by $U := \\{x\\mid\\mathrm{True}\\}$.'
	);
	assert.ok(univNoSpace);
	assert.equal(univNoSpace.leanCode, 'def universal_set {α : Type} : Set α :=\n  {x | True}');

	const disjointForall = composeEnglishDefinition(
		'Disjoint Sets',
		'Two sets $A$ and $B$ are disjoint, written $\\mathrm{Disjoint}(A, B)$, if $\\forall x,x\\in A\\to x\\in B\\to\\mathrm{False}$.'
	);
	assert.ok(disjointForall);
	assert.equal(disjointForall.defName, 'Disjoint');
	assert.equal(
		disjointForall.leanCode,
		'def Disjoint {α : Type} (A B : Set α) : Prop :=\n  ∀ x, x ∈ A → x ∈ B → False'
	);

	const disjointColiff = composeEnglishDefinition(
		'',
		'$$\\mathrm{Disjoint}(A, B) :\\iff \\forall x,\\; x\\in A\\to x\\in B\\to\\mathrm{False}.$$'
	);
	assert.ok(disjointColiff);
	assert.equal(disjointColiff.defName, 'Disjoint');
	assert.equal(
		disjointColiff.leanCode,
		'def Disjoint {α : Type} (A B : Set α) : Prop :=\n  ∀ x, x ∈ A → x ∈ B → False'
	);
});

test('deleting a prose passage integrates cleanly with UndoRedoManager', () => {
	const base = `import Distill
open Distill

/-!
Temporary editorial passage.
-/

theorem keep_me : True := by
  trivial
`;
	const mgr = new UndoRedoManager({
		code: base,
		title: 'Doc',
		correspondence: {}
	});
	const deleted = deleteDeclRange(base, 3, 5);
	assert.ok(!deleted.code.includes('Temporary editorial passage.'));
	assert.ok(deleted.code.includes('theorem keep_me'));
	mgr.push({
		code: deleted.code,
		title: 'Doc',
		correspondence: deleted.correspondence
	});
	const undone = mgr.undo();
	assert.ok(undone?.code.includes('Temporary editorial passage.'));
	const redone = mgr.redo();
	assert.ok(redone && !redone.code.includes('Temporary editorial passage.'));
});

test('composeAuthoritativeDecl delegates to Lean RPC when connected and propagates leanCode, nodeId, documentRevision, and error', async () => {
	const receivedCalls: unknown[] = [];
	const mockRpc = async (params: unknown) => {
		receivedCalls.push(params);
		return {
			leanCode: 'theorem refl_rpc {α : Type} (A : Set α) : A ⊆ A := by\n  sorry',
			leanName: 'refl_rpc',
			parsedFormula: 'A ⊆ A',
			nodeId: 'decl_1',
			documentRevision: 3
		};
	};

	const okRes = await composeAuthoritativeDecl(
		{
			kind: 'theorem',
			name: 'refl_rpc',
			statement: 'For every set $A$, $A \\subseteq A$.',
			nodeId: 'decl_1',
			documentRevision: 3
		},
		mockRpc
	);
	assert.equal(receivedCalls.length, 1);
	assert.ok(okRes);
	assert.equal(okRes.source, 'lean-rpc');
	assert.equal(okRes.leanName, 'refl_rpc');
	assert.equal(okRes.parsedFormula, 'A ⊆ A');
	assert.equal(okRes.nodeId, 'decl_1');
	assert.equal(okRes.documentRevision, 3);
	assert.match(okRes.leanCode, /theorem refl_rpc/);

	// Authoritative RPC error MUST be propagated verbatim (never overridden by local fallback)
	const errRes = await composeAuthoritativeDecl(
		{
			kind: 'definition',
			name: 'bad_def',
			statement: 'The empty set $\\emptyset$ is defined by $\\emptyset := \\{x \\mid \\mathrm{False}\\}$.',
			nodeId: 'decl_2',
			documentRevision: 4
		},
		async () => ({
			leanCode: '',
			error: 'Ambiguous definition body',
			nodeId: 'decl_2',
			documentRevision: 4
		})
	);
	assert.ok(errRes);
	assert.equal(errRes.source, 'lean-rpc');
	assert.equal(errRes.error, 'Ambiguous definition body');
	assert.equal(errRes.leanCode, '');
	assert.equal(errRes.nodeId, 'decl_2');
	assert.equal(errRes.documentRevision, 4);

	// Offline fallback activates ONLY when RPC is absent or returns null
	const offlineRes = await composeAuthoritativeDecl(
		{
			kind: 'theorem',
			name: 'offline_refl',
			statement: 'For every set $A$, $A \\subseteq A$.',
			nodeId: 'decl_3',
			documentRevision: 5
		},
		null
	);
	assert.ok(offlineRes);
	assert.equal(offlineRes.source, 'offline-fallback');
	assert.equal(offlineRes.nodeId, 'decl_3');
	assert.equal(offlineRes.documentRevision, 5);
	assert.match(offlineRes.leanCode, /theorem offline_refl/);
});

test('sanitizeNoticeForEnglishUi removes raw Lean jargon for English-only mode', () => {
	const t1 = sanitizeNoticeForEnglishUi("tactic 'exact hx' failed");
	assert.ok(!/tactic/i.test(t1));
	const t2 = sanitizeNoticeForEnglishUi("unknown identifier 'foo_bar'");
	assert.match(t2, /foo_bar/);
	assert.ok(!/identifier/i.test(t2));
	const t3 = sanitizeNoticeForEnglishUi('Lean 4 MetaM InfoTree RPC mismatch');
	assert.ok(!/MetaM|InfoTree|RPC|Lean 4/i.test(t3));
});

test('DocumentRevision increments on edit, insert, delete, rename and rolls back/forward on undo/redo', () => {
	const base = `import Distill
open Distill

theorem alpha : True := by
  trivial

theorem beta : True := by
  exact alpha
`;
	const mgr = new UndoRedoManager({
		code: base,
		title: 'Doc',
		documentRevision: 1,
		correspondence: {}
	});
	assert.equal(mgr.revision, 1);
	assert.equal(mgr.current.documentRevision, 1);

	const inserted = insertBlockAtLine(base, 4, 'theorem mid : True := by\n  trivial', {
		correspondence: {},
		documentRevision: mgr.revision
	});
	assert.equal(inserted.documentRevision, 2);
	mgr.push({
		code: inserted.code,
		title: 'Doc',
		documentRevision: inserted.documentRevision,
		correspondence: inserted.correspondence
	});
	assert.equal(mgr.revision, 2);
	assert.equal(mgr.current.documentRevision, 2);

	const renamed = renameSymbolInDocument(inserted.code, 'alpha', 'alpha_new', {
		correspondence: inserted.correspondence,
		documentRevision: mgr.revision
	});
	assert.equal(renamed.documentRevision, 3);
	mgr.push({
		code: renamed.code,
		title: 'Doc',
		documentRevision: renamed.documentRevision,
		correspondence: renamed.correspondence
	});
	assert.equal(mgr.revision, 3);
	assert.equal(mgr.current.documentRevision, 3);

	const deleted = deleteDeclRange(renamed.code, 6, 7, {
		correspondence: renamed.correspondence,
		documentRevision: mgr.revision
	});
	assert.equal(deleted.documentRevision, 4);
	mgr.push({
		code: deleted.code,
		title: 'Doc',
		documentRevision: deleted.documentRevision,
		correspondence: deleted.correspondence
	});
	assert.equal(mgr.revision, 4);
	assert.equal(mgr.current.documentRevision, 4);

	// Undo rolls present.documentRevision back while history.revision advances monotonically
	const u1 = mgr.undo();
	assert.equal(u1?.documentRevision, 3);
	assert.equal(mgr.revision, 5);
	const u2 = mgr.undo();
	assert.equal(u2?.documentRevision, 2);
	assert.equal(mgr.revision, 6);

	// Redo rolls present.documentRevision forward cleanly
	const r1 = mgr.redo();
	assert.equal(r1?.documentRevision, 3);
	assert.equal(mgr.revision, 7);
	const r2 = mgr.redo();
	assert.equal(r2?.documentRevision, 4);
	assert.equal(mgr.revision, 8);
});

test('CorrespondenceMap preserves unaffected NodeIds, invalidates modified/downstream nodes, removes deleted nodes, and persists through storage', () => {
	const base = `import Distill
open Distill

theorem first : True := by
  trivial

theorem second : True := by
  trivial

theorem third : True := by
  exact second
`;
	let corr: CorrespondenceMap = {};
	const n1 = createNodeId('decl', 1);
	const n2 = createNodeId('decl', 2);
	const n3 = createNodeId('step', 3);
	corr = upsertCorrespondence(corr, {
		nodeId: n1,
		documentRevision: 1,
		authoredText: 'First theorem.',
		authoredSpan: { start: 0, end: 14 },
		leanRange: { startLine: 3, endLine: 4 },
		parsedKind: 'theorem',
		status: 'verified',
		declName: 'first'
	});
	corr = upsertCorrespondence(corr, {
		nodeId: n2,
		documentRevision: 1,
		authoredText: 'Second theorem.',
		authoredSpan: { start: 0, end: 15 },
		leanRange: { startLine: 6, endLine: 7 },
		parsedKind: 'theorem',
		status: 'verified',
		declName: 'second'
	});
	corr = applyProvenanceToCorrespondence(
		corr,
		{
			nodeId: n3,
			documentRevision: 1,
			authoredSpanStart: 0,
			authoredSpanEnd: 10,
			parsedKind: 'step',
			leanStartLine: 10,
			leanEndLine: 10,
			verified: true,
			status: 'verified'
		},
		'By second.',
		'third'
	);
	assert.equal(nextNodeSequence(corr), 4);
	assert.equal(corr[n3].status, 'verified');

	// Editing `second` header preserves `first` (unaffected) and marks `second` and downstream `third` stale
	const edited = replaceDeclHeaderOrPassage(
		base,
		'Theorem',
		6,
		7,
		'theorem second : True ∧ True := by\n  sorry',
		{ correspondence: corr, documentRevision: 1 }
	);
	assert.equal(edited.correspondence[n1].status, 'verified');
	assert.equal(edited.correspondence[n2].status, 'stale');
	assert.equal(edited.correspondence[n3].status, 'stale');

	// Deleting `second` removes `n2`, keeps `n1` intact, and shifts `n3` upward
	const deleted = deleteDeclRange(edited.code, 6, 7, {
		correspondence: edited.correspondence,
		documentRevision: edited.documentRevision
	});
	assert.equal(deleted.correspondence[n2], undefined);
	assert.equal(deleted.correspondence[n1].status, 'verified');
	assert.ok(deleted.correspondence[n3]);
	assert.ok(deleted.correspondence[n3].leanRange.startLine < 10);

	// Inserting a step before `n3` shifts `n3` down and marks it stale
	const stepIns = insertStepAtLineWithCorrespondence(
		deleted.code,
		deleted.correspondence[n3].leanRange.startLine,
		'have h : True := trivial',
		'before',
		{ correspondence: deleted.correspondence, documentRevision: deleted.documentRevision }
	);
	assert.equal(stepIns.correspondence[n1].status, 'verified');
	assert.equal(
		stepIns.correspondence[n3].leanRange.startLine,
		deleted.correspondence[n3].leanRange.startLine + 1
	);
	assert.equal(stepIns.correspondence[n3].status, 'stale');

	// Round-trip through saveDocumentToStorage / loadDocumentFromStorage
	const mock = makeMockStorage();
	const saved = saveDocumentToStorage(
		{
			code: stepIns.code,
			title: 'Correspondence Doc',
			langMode: 'english',
			documentRevision: stepIns.documentRevision,
			correspondence: stepIns.correspondence
		},
		mock
	);
	assert.ok(saved);
	const loaded = loadDocumentFromStorage(mock);
	assert.deepEqual(loaded, saved);
	assert.equal(loaded?.documentRevision, stepIns.documentRevision);
	assert.equal(loaded?.correspondence?.[n1]?.status, 'verified');
	assert.equal(loaded?.correspondence?.[n3]?.status, 'stale');
});

test('insertStepAtLine preserves verbatim Verbose-Lean English tactics and multi-line relative indentation', () => {
	const base = 'theorem t (A B : Set α) : A ⊆ B := by\n  Let x ∈ A\n  sorry\n';
	const single = insertStepAtLine(base, 1, 'Assume P', 'after');
	assert.equal(
		single,
		'theorem t (A B : Set α) : A ⊆ B := by\n  Let x ∈ A\n  Assume P\n  sorry\n'
	);

	const multi = insertStepAtLine(base, 1, '  We have P by\n    exact h', 'after');
	assert.equal(
		multi,
		'theorem t (A B : Set α) : A ⊆ B := by\n  Let x ∈ A\n  We have P by\n    exact h\n  sorry\n'
	);
});
