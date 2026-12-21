import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';

const ROOT = process.cwd();

function read(relPath: string): string {
	return fs.readFileSync(path.join(ROOT, relPath), 'utf8');
}

test('core modules do not use eliminated text-matching heuristics or legacy ImplicitDetail', () => {
	const leanCoreFiles = [
		'lean/Distill/Core/Document.lean',
		'lean/Distill/English/Automation.lean',
		'lean/Distill/English/Tactics.lean',
		'lean/Distill/Informalize.lean',
		'lean/Distill/Informalize/Extract.lean',
		'lean/Distill/Informalize/Plan.lean',
		'lean/Distill/Informalize/Render.lean',
		'lean/Distill/Translate.lean'
	];
	for (const rel of leanCoreFiles) {
		const src = read(rel);
		assert.equal(
			src.includes('structure ImplicitDetail') || src.includes('ImplicitDetail.'),
			false,
			`${rel} must not reference deleted ImplicitDetail`
		);
		assert.equal(
			src.includes('implicitDetails'),
			false,
			`${rel} must not reference deleted implicitDetails`
		);
	}

	const informalize = read('lean/Distill/Informalize.lean');
	assert.equal(
		informalize.includes('"sorry -- admitted"'),
		false,
		'Informalize.lean must not detect admitted via "sorry -- admitted" text matching'
	);
	assert.equal(
		informalize.includes('"we have that '),
		false,
		'Informalize.lean must not deduplicate conclusions by matching "we have that "'
	);

	const livePreview = read('src/lib/editor/livePreview.ts');
	assert.equal(
		livePreview.includes('FILLER_WORDS'),
		false,
		'livePreview.ts must not use FILLER_WORDS regex word scanning'
	);

	const page = read('src/routes/app/lean/+page.svelte');
	assert.equal(
		page.includes('/sorry/i'),
		false,
		'+page.svelte must not classify status via /sorry/i regex'
	);

	const client = read('src/lib/lean/client.ts');
	assert.equal(
		client.includes('ImplicitDetail'),
		false,
		'client.ts must not declare deleted ImplicitDetail'
	);
	assert.equal(
		client.includes('implicitDetails'),
		false,
		'client.ts must not declare deleted implicitDetails'
	);

	const reconcile = read('src/lib/document/reconcile.ts');
	assert.equal(
		reconcile.includes('implicitDetails'),
		false,
		'reconcile.ts must not read deleted implicitDetails'
	);
});

test('StepKind and StepOrigin are typed inductives in Lean and stay in sync with TS unions', () => {
	const docLean = read('lean/Distill/Core/Document.lean');
	const typesTs = read('src/lib/document/types.ts');

	assert.equal(
		/kind\s*:\s*StepKind/.test(docLean),
		true,
		'InteractiveStep.kind must be typed StepKind'
	);
	assert.equal(
		/origin\s*:\s*StepOrigin/.test(docLean),
		true,
		'InteractiveStep.origin must be typed StepOrigin'
	);

	const kindBlock = docLean.match(/def StepKind\.toWire[\s\S]*?\n\n/)?.[0] ?? '';
	const leanKinds = [...kindBlock.matchAll(/=>\s*"([^"]+)"/g)].map((m) => m[1]);
	assert.ok(leanKinds.length > 0, 'failed to extract StepKind.toWire cases from Document.lean');

	const tsKindBlock =
		typesTs.match(/export const STEP_KINDS\s*=\s*\[([\s\S]*?)\]\s*as const/)?.[1] ?? '';
	const tsKinds = [...tsKindBlock.matchAll(/'([^']+)'/g)].map((m) => m[1]);
	assert.deepEqual(tsKinds, leanKinds, 'TS STEP_KINDS must match Lean StepKind.toWire 1:1');

	const originBlock = docLean.match(/def StepOrigin\.toWire[\s\S]*?\n\n/)?.[0] ?? '';
	const leanOrigins = [...originBlock.matchAll(/=>\s*"([^"]+)"/g)].map((m) => m[1]);
	const tsOriginBlock =
		typesTs.match(/export const STEP_ORIGINS\s*=\s*\[([\s\S]*?)\]\s*as const/)?.[1] ?? '';
	const tsOrigins = [...tsOriginBlock.matchAll(/'([^']+)'/g)].map((m) => m[1]);
	assert.deepEqual(tsOrigins, leanOrigins, 'TS STEP_ORIGINS must match Lean StepOrigin.toWire 1:1');

	const leanFiles = [
		'lean/Distill/English/Automation.lean',
		'lean/Distill/English/Tactics.lean',
		'lean/Distill/Informalize.lean',
		'lean/Distill/Informalize/Extract.lean',
		'lean/Distill/Informalize/Plan.lean',
		'lean/Distill/Informalize/Render.lean',
		'lean/Distill/Translate.lean'
	];
	for (const rel of leanFiles) {
		const src = read(rel);
		assert.equal(
			/\.kind\s*(?:==|!=)\s*"/.test(src),
			false,
			`${rel} must not compare step .kind to a raw string literal`
		);
		assert.equal(
			/\.origin\s*(?:==|!=)\s*"/.test(src),
			false,
			`${rel} must not compare step .origin to a raw string literal`
		);
	}
});
