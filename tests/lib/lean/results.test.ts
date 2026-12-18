import assert from 'node:assert/strict';
import { test } from 'node:test';
import type { Diagnostic } from '../../../src/lib/lean/client.ts';
import { summarizeLeanResults, translateDiagnosticForEnglishOnly } from '../../../src/lib/lean/results.ts';

function diagnostic(
	severity: number,
	line: number,
	character: number,
	message: string
): Diagnostic {
	return { severity, message, range: { start: { line, character } } };
}

test('a finished check with no problems is a success', () => {
	assert.deepEqual(summarizeLeanResults('Done', []), {
		tone: 'success',
		headline: 'No errors or warnings',
		errors: 0,
		warnings: 0,
		items: []
	});
});

test('connecting and checking are pending, even if old results are still listed', () => {
	assert.equal(summarizeLeanResults('Connecting…', []).headline, 'Connecting to Lean…');
	const checking = summarizeLeanResults('Checking…', [diagnostic(1, 0, 0, 'old')]);
	assert.equal(checking.tone, 'pending');
	assert.equal(checking.headline, 'Checking your proof…');
});

test('lost connections show the editor status as an offline problem', () => {
	const results = summarizeLeanResults('Disconnected. Is the relay running?', []);
	assert.equal(results.tone, 'offline');
	assert.equal(results.headline, 'Disconnected. Is the relay running?');
	assert.equal(summarizeLeanResults('Lean initialization failed: boom', []).tone, 'offline');
});

test('errors are counted and listed by line, then severity, with 0-based positions kept', () => {
	const results = summarizeLeanResults('Done', [
		diagnostic(2, 4, 2, "declaration uses 'sorry'"),
		diagnostic(1, 4, 10, '  unsolved goals\n⊢ q  '),
		diagnostic(1, 1, 0, 'Type mismatch'),
		diagnostic(3, 0, 0, 'info: checked')
	]);
	assert.equal(results.tone, 'error');
	assert.equal(results.headline, '2 errors, 1 warning');
	assert.deepEqual(
		results.items.map((item) => [item.label, item.line, item.character]),
		[
			['Info', 0, 0],
			['Error', 1, 0],
			['Error', 4, 10],
			['Warning', 4, 2]
		]
	);
	assert.equal(results.items[2].message, 'unsolved goals\n⊢ q');
});

test('a proof that only has warnings is flagged, and a sorry is called out', () => {
	const sorry = summarizeLeanResults('Done', [diagnostic(2, 1, 0, 'declaration uses `sorry`')]);
	assert.equal(sorry.tone, 'warning');
	assert.equal(sorry.headline, '1 warning: the proof still has a sorry');

	const other = summarizeLeanResults('Done', [
		diagnostic(2, 1, 0, 'unused variable `h`'),
		diagnostic(2, 2, 0, 'unused variable `k`')
	]);
	assert.equal(other.headline, '2 warnings');
});

test('translateDiagnosticForEnglishOnly converts raw Lean compiler errors into plain mathematical English', () => {
	assert.match(
		translateDiagnosticForEnglishOnly("Unknown identifier `foo`"),
		/Unrecognized mathematical symbol or name "foo"/
	);
	assert.match(
		translateDiagnosticForEnglishOnly("unexpected token ':='; expected ')'"),
		/syntax issue near ":="/
	);
	assert.match(
		translateDiagnosticForEnglishOnly("Application type mismatch: The argument `x` has type `Nat` but is expected to have type `Set α`"),
		/do not match|type mismatch/i
	);
	assert.match(
		translateDiagnosticForEnglishOnly("unsolved goals\n⊢ A ⊆ B"),
		/proof is not finished yet|incomplete/i
	);
	assert.match(
		translateDiagnosticForEnglishOnly("failed to synthesize\n  HSub (Set α)"),
		/determine the mathematical structure or type/i
	);
	assert.ok(!/sorry/i.test(translateDiagnosticForEnglishOnly("declaration uses 'sorry'")));
});

test('summarizeLeanResults removes sorry jargon in English-only mode and preserves raw Lean in Both/Lean mode', () => {
	const diagnostics = [
		{
			severity: 1 as const,
			message: "Unknown identifier `Disjoint`",
			range: { start: { line: 4, character: 0 }, end: { line: 4, character: 8 } }
		},
		{
			severity: 2 as const,
			message: "declaration uses 'sorry'",
			range: { start: { line: 10, character: 2 }, end: { line: 10, character: 7 } }
		}
	];

	const eng = summarizeLeanResults('Done', diagnostics, true);
	assert.ok(!/sorry/i.test(eng.headline));
	assert.ok(eng.items.every((it) => !/sorry/i.test(it.message)));
	assert.match(eng.items[0].message, /Unrecognized mathematical symbol or name "Disjoint"/);

	const lean = summarizeLeanResults('Done', diagnostics, false);
	assert.equal(lean.items[0].message, "Unknown identifier `Disjoint`");
	assert.equal(lean.items[1].message, "declaration uses 'sorry'");
});

test('summarizeLeanResults prioritizes diagnostics in activeRange above earlier errors', () => {
	const diagnostics = [
		{
			severity: 1 as const,
			message: 'early error',
			range: { start: { line: 2, character: 0 }, end: { line: 2, character: 5 } }
		},
		{
			severity: 1 as const,
			message: 'active theorem error',
			range: { start: { line: 42, character: 2 }, end: { line: 42, character: 9 } }
		}
	];

	const res = summarizeLeanResults('Done', diagnostics, false, { startLine: 40, endLine: 48 });
	assert.equal(res.items[0].line, 42);
	assert.equal(res.items[0].isActive, true);
	assert.equal(res.items[1].line, 2);
	assert.ok(!res.items[1].isActive);
});

test('translateDiagnosticForEnglishOnly sanitizes Or.inl, Or.inr, False.elim, and embedded parser errors', () => {
	const r1 = translateDiagnosticForEnglishOnly('failed to apply Or.inl or Or.inr via False.elim');
	assert.ok(!r1.includes('Or.inl'));
	assert.ok(!r1.includes('Or.inr'));
	assert.ok(!r1.includes('False.elim'));

	const r2 = translateDiagnosticForEnglishOnly("step failed: unexpected token ','; expected 'in'");
	assert.ok(!r2.includes('unexpected token'));
	assert.ok(!r2.includes("expected 'in'"));
});
