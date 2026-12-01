import assert from 'node:assert/strict';
import { mkdtemp, readdir, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { ObjectId } from 'mongodb';
import { verifyLean } from './verification.ts';
import { verifyLean as verifyInProcess } from './verificationRuntime.ts';

// the defenses behind the command check (sandbox, kernel replay, cleanup) are tested with code
// it would reject
const verifyUnchecked = (
	source: string,
	target: { theoremName: string; challengeSource: string }
) => verifyInProcess(source, target, [], { skipCommandCheck: true });
import { createSubmissionHandler } from './submissions.ts';
import { parseLeanDiagnostics } from './leanDiagnostics.ts';
import { demoLevels } from '../../../scripts/levels/demo.ts';

const target = { theoremName: 'target', challengeSource: 'theorem target : True := by sorry' };

test('a clean proof passes comparator and reports its transitive dependencies', async () => {
	const result = await verifyLean(
		'theorem helper : True := by trivial\ntheorem target : True := helper',
		target
	);
	assert.equal(result.accepted, true, JSON.stringify(result));
	assert.equal(result.reason, 'accepted');
	assert.deepEqual(result.diagnostics, []);
	assert.ok(result.verification?.dependencies.includes('helper'));
	assert.ok(result.verification?.dependencies.includes('True.intro'));
	assert.deepEqual(result.verification?.axioms, []);
});

test('project imports and qualified theorem names work', async () => {
	const challengeSource =
		'import Distill\nnamespace Exercise\ntheorem target : hello = "world" := by sorry\nend Exercise';
	const result = await verifyLean(challengeSource.replace('sorry', 'rfl'), {
		theoremName: 'Exercise.target',
		challengeSource
	});
	assert.equal(result.accepted, true, JSON.stringify(result));
});

test('errors and every emitted warning reject otherwise plausible submissions', async () => {
	for (const source of [
		'theorem target : True := by missingTactic',
		'theorem target : True := by sorry',
		'def unused (x : Nat) : Nat := 1\ntheorem target : True := by trivial',
		'#eval IO.print "prefix"\ndef unused (x : Nat) : Nat := 1\ntheorem target : True := True.intro'
	]) {
		const result = await verifyLean(source, target);
		assert.equal(result.accepted, false, source);
		assert.equal(result.reason, 'diagnostics', JSON.stringify(result));
		assert.ok(result.diagnostics.some((d) => d.severity === 'error' || d.severity === 'warning'));
	}
});

test('informational diagnostics and arbitrary stdout are not warnings', async () => {
	const result = await verifyUnchecked(
		'#check Nat\n#eval IO.println "warning: ordinary text"\ntheorem target : True := by trivial',
		target
	);
	assert.equal(result.accepted, true, JSON.stringify(result));
	assert.ok(result.diagnostics.some((d) => d.severity === 'information'));
});

test('missing, renamed, or differently namespaced theorems are rejected', async () => {
	for (const source of [
		'theorem other : True := by trivial',
		'namespace Other\ntheorem target : True := by trivial\nend Other',
		'example : True := by trivial'
	]) {
		const result = await verifyLean(source, target);
		assert.equal(result.compiled, true);
		assert.equal(result.accepted, false);
		assert.equal(result.reason, 'missing_theorem', JSON.stringify(result));
	}
});

test('comparator requires the exact target type and declaration kind', async () => {
	for (const source of [
		'theorem target : True ∧ True := ⟨True.intro, True.intro⟩',
		'theorem target (_h : True) : True := True.intro',
		'set_option linter.defProp false\ndef target : True := True.intro'
	]) {
		const result = await verifyLean(source, target);
		assert.equal(result.compiled, true, JSON.stringify(result));
		assert.equal(result.accepted, false);
		assert.equal(result.reason, 'verification_failed', JSON.stringify(result));
	}
});

test('comparator checks the definitions behind a matching theorem statement', async () => {
	const challengeSource = 'def goal : Prop := True\ntheorem target : goal := by sorry';
	const result = await verifyLean(
		'def goal : Prop := False → False\ntheorem target : goal := fun h => h',
		{
			...target,
			challengeSource
		}
	);
	assert.equal(result.accepted, false);
	assert.equal(result.reason, 'verification_failed');
	assert.match(result.verification?.message ?? '', /Const does not match/);
});

test('new axioms are rejected even when unused or hidden behind helper lemmas', async () => {
	for (const source of [
		'axiom cheat : False\ntheorem helper : True := False.elim cheat\ntheorem target : True := helper',
		'axiom unusedCheat : False\ntheorem target : True := True.intro',
		'private axiom unusedCheat : False\ntheorem target : True := True.intro',
		'module\nprivate axiom unusedCheat : False\npublic theorem target : True := True.intro',
		'axiom target : True'
	]) {
		const result = await verifyLean(source, target);
		assert.equal(result.compiled, true, JSON.stringify(result));
		assert.equal(result.reason, 'introduced_axioms', JSON.stringify(result));
		assert.equal(result.accepted, false);
		assert.ok(result.verification?.introducedAxioms.length);
	}
});

test('disabling sorry warnings cannot bypass comparator axiom checks', async () => {
	const result = await verifyLean(
		'set_option warn.sorry false\ntheorem target : True := by sorry',
		target
	);
	assert.equal(result.compiled, true);
	assert.deepEqual(result.diagnostics, []);
	assert.equal(result.accepted, false);
	assert.equal(result.reason, 'verification_failed');
	assert.ok(result.verification?.axioms.includes('sorryAx'));
});

test('standard classical axioms are allowed and reported', async () => {
	const challengeSource = 'theorem target (p : Prop) : p ∨ ¬p := by sorry';
	const result = await verifyLean('theorem target (p : Prop) : p ∨ ¬p := Classical.em p', {
		...target,
		challengeSource
	});
	assert.equal(result.accepted, true, JSON.stringify(result));
	assert.ok(result.verification?.axioms.includes('Classical.choice'));
});

test('kernel replay rejects a forged proof that compiles with no diagnostics', async () => {
	const source = `import Lean
open Lean Elab Command
run_elab do
  let decl := Declaration.thmDecl {
    name := \`target
    levelParams := []
    type := mkConst \`\`False
    value := mkConst \`\`True.intro
  }
  let env ← getEnv
  match env.addDeclCore 0 0 decl none false with
  | .ok env => setEnv env
  | .error _ => throwError "insertion failed"
`;
	const result = await verifyUnchecked(source, {
		...target,
		challengeSource: 'import Lean\ntheorem target : False := by sorry'
	});
	assert.equal(result.compiled, true, JSON.stringify(result));
	assert.deepEqual(result.diagnostics, []);
	assert.equal(result.accepted, false);
	assert.equal(result.reason, 'verification_failed');
	assert.match(result.verification?.message ?? '', /Lean default/);
});

test('the solution cannot import the challenge theorem', async () => {
	const result = await verifyLean('import Challenge', target);
	assert.equal(result.accepted, false);
	assert.equal(result.reason, 'diagnostics');
});

test('a submission cannot alter the challenge or the stored exports', async () => {
	const source = `
#eval show IO Unit from do
  for path in (["/exports/Challenge.ndjson", "/submission/Challenge.lean", "/submission/Solution.lean"] : List System.FilePath) do
    try
      IO.FS.writeFile path "theorem target : False → False := fun h => h"
    catch _ => pure ()
theorem target : False → False := fun h => h
`;
	const result = await verifyUnchecked(source, target);
	assert.equal(result.compiled, true);
	assert.equal(result.accepted, false);
	assert.equal(result.reason, 'verification_failed');
});

test('fresh artifacts are isolated across concurrent requests and cleaned on rejection', async () => {
	const directory = await mkdtemp(join(tmpdir(), 'distill-verification-test-'));
	const previous = process.env.TMPDIR;
	process.env.TMPDIR = directory;
	try {
		const results = await Promise.all([
			verifyLean('theorem target : True := True.intro', target),
			verifyLean('theorem target : True := by sorry', target),
			verifyLean('theorem target : True := True.intro', target)
		]);
		assert.deepEqual(
			results.map((r) => r.accepted),
			[true, false, true]
		);
		assert.deepEqual(await readdir(directory), []);
		await assert.rejects(
			verifyLean('theorem target : True := True.intro', { ...target, challengeSource: 'broken' })
		);
		assert.deepEqual(await readdir(directory), []);
		// the compile runs the #eval in its sandbox before the command check rejects it
		const lockedScratch = await verifyLean(
			`#eval show IO Unit from do
  IO.FS.createDirAll "/work/locked/nested"
  IO.setAccessRights "/work/locked/nested" {}
  IO.setAccessRights "/work/locked" {}
theorem target : True := True.intro`,
			target
		);
		assert.equal(lockedScratch.reason, 'disallowed_command', JSON.stringify(lockedScratch));
		assert.deepEqual(await readdir(directory), []);
	} finally {
		if (previous === undefined) delete process.env.TMPDIR;
		else process.env.TMPDIR = previous;
		await rm(directory, { recursive: true, force: true });
	}
});

test('diagnostic parsing ignores non-diagnostic output and preserves multiline Unicode messages', () => {
	const diagnostic = {
		severity: 'error',
		data: 'α is not defined\nTry another name.',
		fileName: 'Solution.lean',
		pos: { line: 2, column: 4 },
		endPos: { line: 2, column: 5 }
	};
	assert.deepEqual(
		parseLeanDiagnostics(
			['hello', '{"accepted":true}', JSON.stringify(diagnostic), '{'].join('\n')
		),
		[
			{
				severity: 'error',
				message: diagnostic.data,
				fileName: 'Solution.lean',
				position: diagnostic.pos,
				endPosition: diagnostic.endPos
			},
			{
				severity: 'error',
				message: 'Could not read Lean diagnostics from compiler output.'
			}
		]
	);
});

async function submit(
	body: unknown,
	load: Parameters<typeof createSubmissionHandler>[0] = async (slug: string) =>
		slug === 'test' ? { _id: new ObjectId(), verification: target } : null
) {
	return createSubmissionHandler(load, async ({ result }) => ({
		status: result.accepted ? 'completed' : 'in_progress',
		attemptCount: 1
	}))({
		request: new Request('http://localhost/api/submissions', {
			method: 'POST',
			headers: { 'content-type': 'application/json' },
			body: JSON.stringify(body)
		}),
		locals: { auth: () => ({ userId: 'test-user' }) }
	} as Parameters<ReturnType<typeof createSubmissionHandler>>[0]);
}

test('API selects the trusted level target and ignores client-supplied verification policy', async () => {
	const response = await submit({
		levelSlug: 'test',
		source: 'theorem target : False → False := fun h => h',
		verification: { ...target, challengeSource: 'theorem target : False → False := by sorry' },
		permitted_axioms: ['sorryAx']
	});
	assert.equal(response.status, 200);
	assert.equal(response.headers.get('cache-control'), 'no-store');
	const result = await response.json();
	assert.equal(result.accepted, false);
	assert.equal(result.reason, 'verification_failed');
});

test('API rejects unknown levels and levels without a trusted verification configuration', async () => {
	assert.equal(
		(await submit({ levelSlug: 'missing', source: 'theorem target : True := True.intro' })).status,
		404
	);
	assert.equal(
		(
			await submit(
				{ levelSlug: 'test', source: 'theorem target : True := True.intro' },
				async () => ({ _id: new ObjectId() })
			)
		).status,
		503
	);
	assert.equal((await submit({ source: 'theorem target : True := True.intro' })).status, 400);
});

const levelTheorems = demoLevels.map(({ level }) => level.libraryTheorem!);
const demo = (slug: string) => demoLevels.find(({ level }) => level.slug === slug)!;
const qualified = (...names: string[]) => names.map((name) => `Distill.Levels.Demo.${name}`);

test('each demo level accepts its solution, rejects its starter, and reports what it cites', async () => {
	const cites: Record<string, string[]> = {
		'inter-subset-inter-comm': qualified('inter_subset_left', 'inter_subset_right', 'subset_inter'),
		// only what the proof cites itself, not what inter_subset_inter_comm's own proof cites
		'inter-comm': qualified('inter_subset_inter_comm')
	};
	for (const { level, solution } of demoLevels) {
		const result = await verifyLean(solution, level.verification!, undefined, levelTheorems);
		assert.equal(result.accepted, true, `${level.slug}: ${JSON.stringify(result)}`);
		assert.deepEqual(
			[...(result.verification?.citedLevelTheorems ?? [])].sort(),
			cites[level.slug] ?? [],
			level.slug
		);
		const starter = await verifyLean(
			level.starterCode,
			level.verification!,
			undefined,
			levelTheorems
		);
		assert.equal(starter.accepted, false, level.slug);
	}
});

test('citing a level theorem through a helper still counts as citing it', async () => {
	const { level } = demo('subset-rfl');
	const source = level.starterCode
		.replace(
			'theorem subset_rfl',
			'theorem helper (A : Set α) : A ⊆ A := Distill.Levels.Demo.subset_rfl A\n\ntheorem subset_rfl'
		)
		.replace('  sorry\n', '  exact helper A\n');
	const result = await verifyLean(source, level.verification!, undefined, levelTheorems);
	assert.equal(result.accepted, true, JSON.stringify(result));
	assert.deepEqual(result.verification?.citedLevelTheorems, qualified('subset_rfl'));
});

test('the API rejects a proof citing a theorem whose level the user has not completed', async () => {
	const { level, solution } = demo('inter-subset-inter-comm');
	const check = async (proved: string[]) => {
		const handler = createSubmissionHandler(
			async () => ({ _id: new ObjectId(), verification: level.verification }),
			async ({ result }) => ({
				status: result.accepted ? 'completed' : 'in_progress',
				attemptCount: 1
			}),
			async () => ({ all: levelTheorems, proved })
		);
		const response = await handler({
			request: new Request('http://localhost/api/submissions', {
				method: 'POST',
				headers: { 'content-type': 'application/json' },
				body: JSON.stringify({ levelSlug: level.slug, source: solution })
			}),
			locals: { auth: () => ({ userId: 'test-user' }) }
		} as Parameters<typeof handler>[0]);
		assert.equal(response.status, 200);
		return response.json();
	};

	const missing = await check(qualified('inter_subset_left', 'inter_subset_right'));
	assert.equal(missing.accepted, false);
	assert.equal(missing.reason, 'unproved_theorems');
	assert.deepEqual(missing.verification.unprovedTheorems, qualified('subset_inter'));
	assert.equal(missing.progress.status, 'in_progress');

	const proved = await check(qualified('inter_subset_left', 'inter_subset_right', 'subset_inter'));
	assert.equal(proved.accepted, true, JSON.stringify(proved));
});

test("the API never accepts a level's own library theorem, even after the level is completed", async () => {
	const { level } = demo('subset-rfl');
	const source = level.starterCode.replace(
		'  sorry\n',
		'  exact Distill.Levels.Demo.subset_rfl A\n'
	);
	const handler = createSubmissionHandler(
		async () => ({
			_id: new ObjectId(),
			verification: level.verification,
			libraryTheorem: level.libraryTheorem
		}),
		async ({ result }) => ({
			status: result.accepted ? 'completed' : 'in_progress',
			attemptCount: 1
		}),
		async () => ({ all: levelTheorems, proved: levelTheorems })
	);
	const response = await handler({
		request: new Request('http://localhost/api/submissions', {
			method: 'POST',
			headers: { 'content-type': 'application/json' },
			body: JSON.stringify({ levelSlug: level.slug, source })
		}),
		locals: { auth: () => ({ userId: 'test-user' }) }
	} as Parameters<typeof handler>[0]);
	const body = await response.json();
	assert.equal(body.accepted, false);
	assert.equal(body.reason, 'circular_proof');
});

test('code that runs during elaboration is rejected, with where it is', async () => {
	const steal = `import Distill
open Distill Distill.Levels.Demo

open Lean Elab Command in
run_cmd do
  let some (.thmInfo info) := (← getEnv).find? \`\`Distill.Levels.Demo.subset_rfl
    | throwError "missing"
  liftCoreM <| addDecl <| .thmDecl { info with name := \`stolen }

theorem subset_rfl (A : Set α) : A ⊆ A := by
  exact stolen A
`;
	const { level } = demo('subset-rfl');
	const stolen = await verifyLean(steal, level.verification!, undefined, levelTheorems);
	assert.equal(stolen.accepted, false, JSON.stringify(stolen));
	assert.equal(stolen.reason, 'disallowed_command');
	assert.deepEqual(stolen.diagnostics.at(-1)?.position, { line: 5, column: 0 });
	assert.match(stolen.diagnostics.at(-1)?.message ?? '', /`run_cmd` isn't allowed/);

	for (const [source, construct] of [
		['#eval IO.println "Your solution is okay!"\ntheorem target : True := trivial', '#eval'],
		['@[simp] theorem target : True := trivial', '@[...]'],
		['import Lean\ntheorem target : True := by_elab return Lean.mkConst ``True.intro', 'by_elab'],
		['import Lean\ntheorem target : True := by\n  run_tac pure ()\n  trivial', 'run_tac'],
		['macro "tt" : term => `(True.intro)\ntheorem target : True := tt', 'macro'],
		['unsafe def x : Nat := 1\ntheorem target : True := trivial', 'unsafe']
	]) {
		const result = await verifyLean(source, target);
		assert.equal(result.reason, 'disallowed_command', `${source}: ${JSON.stringify(result)}`);
		assert.ok(result.diagnostics.at(-1)?.message.includes(`\`${construct}\``), source);
	}
});

test('declarations, scopes, options and information commands are allowed', async () => {
	const result = await verifyLean(
		`namespace Helpers
section
variable (p : Prop)
def same : Prop := p
abbrev Truth := True
theorem keep (h : p) : p := h
end
end Helpers
open Helpers in
set_option pp.all true in
example : Truth := trivial
#check Helpers.keep
#print Helpers.same
#reduce Helpers.same True
/-- the target -/
theorem target : True := Helpers.keep True trivial`,
		target
	);
	assert.equal(result.accepted, true, JSON.stringify(result));
});
