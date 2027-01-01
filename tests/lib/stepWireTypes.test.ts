import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';

const ROOT = process.cwd();

function read(relPath: string): string {
	return fs.readFileSync(path.join(ROOT, relPath), 'utf8');
}

test('step kinds and origins match between Lean and TypeScript', () => {
	const docLean = read('lean/Distill/Core/Document.lean');
	const typesTs = read('src/lib/document/types.ts');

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
});
