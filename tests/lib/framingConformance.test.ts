/**
 * Phase 6 — Framing Conformance Test
 *
 * Verifies that TS offline/pre-inspection fallback framing (`frameFallbackDecls`)
 * produces identical declaration boundaries (`startLine`, `headerEnd`, `endLine`)
 * and step boundaries (`stepStartLines`) to Lean's authoritative `Distill.inspect`
 * spans across ALL 16 suite files (recorded, adversarial, sealed, dev, parity, guide).
 */

import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { frameFallbackDecls } from '../../src/lib/document/serialize.ts';

interface GroundTruthDecl {
	declName: string;
	role: string;
	isTermProof: boolean;
	startLine: number;
	headerEnd: number;
	endLine: number;
	stepStartLines: number[];
}

interface GroundTruthCase {
	id: string;
	src: string;
	decls: GroundTruthDecl[];
}

const GT_PATH = path.resolve(import.meta.dirname, 'framingGroundTruth.json');

test('Phase 6: TS fallback framing matches Lean inspect spans across all 16 suites', () => {
	assert.ok(fs.existsSync(GT_PATH), `Missing framing ground truth fixture: ${GT_PATH}`);
	const cases = JSON.parse(fs.readFileSync(GT_PATH, 'utf8')) as GroundTruthCase[];
	assert.equal(cases.length, 16, 'Expected all 16 suite cases in framing ground truth');

	let totalDecls = 0;
	for (const entry of cases) {
		const fb = frameFallbackDecls(entry.src.split('\n'));
		assert.equal(
			fb.length,
			entry.decls.length,
			`[${entry.id}] declaration count mismatch: fallback=${fb.length} vs Lean=${entry.decls.length}`
		);
		for (let i = 0; i < entry.decls.length; i++) {
			totalDecls++;
			const ld = entry.decls[i];
			const fd = fb[i];
			assert.equal(
				fd.startLine,
				ld.startLine,
				`[${entry.id}::${ld.declName}] startLine mismatch: fallback=${fd.startLine} vs Lean=${ld.startLine}`
			);
			assert.equal(
				fd.headerEnd,
				ld.headerEnd,
				`[${entry.id}::${ld.declName}] headerEnd mismatch: fallback=${fd.headerEnd} vs Lean=${ld.headerEnd}`
			);
			assert.equal(
				fd.endLine,
				ld.endLine,
				`[${entry.id}::${ld.declName}] endLine mismatch: fallback=${fd.endLine} vs Lean=${ld.endLine}`
			);
			if (!ld.isTermProof) {
				assert.deepStrictEqual(
					fd.stepStartLines,
					ld.stepStartLines,
					`[${entry.id}::${ld.declName}] stepStartLines mismatch`
				);
			}
		}
	}
	assert.equal(totalDecls, 100, 'Expected 100 declarations verified across all 16 suites');
});
