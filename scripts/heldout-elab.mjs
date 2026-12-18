#!/usr/bin/env node
/**
 * Real Lean 4.36.0 Elaborator Bridge for `tests/heldout/runner.mjs`.
 *
 * Reads one held-out JSON test case from stdin, wraps its `lean_statement` and
 * `english_proof` in a temporary Lean module importing `Distill.Definitions.Sets`
 * and `Distill.English`, and runs `lake env lean` to kernel-verify the proof.
 */

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const LEAN_DIR = path.resolve(__dirname, '..', 'lean');

const rawInput = fs.readFileSync(0, 'utf8').trim();
const testCase = JSON.parse(rawInput);

const elanBin = path.join(os.homedir(), '.elan', 'bin');
const env = {
	...process.env,
	PATH: `${elanBin}${path.delimiter}${process.env.PATH || ''}`
};

// Normalize sentence breaks into one tactic per line without altering prose content.
function splitProofSentences(proof) {
	return proof
		.replace(/\r\n/g, '\n')
		.split('\n')
		.flatMap((line) => {
			const trimmed = line.trim();
			if (!trimmed) return [];
			// Split multi-sentence paragraphs on `. ` followed by an uppercase letter
			return trimmed.split(/(?<=\.)\s+(?=[A-Z(])/).map((s) => s.trim());
		})
		.filter((s) => s.length > 0);
}

const stmt = String(testCase.lean_statement || '').trim();
const sentences = splitProofSentences(String(testCase.english_proof || ''));
const body = sentences.map((s) => `  ${s}`).join('\n');

const leanSource = `import Distill.Definitions.Sets
import Distill.English

open Distill Distill.English

${stmt} := by
${body}
`;

const tmpFile = path.join(
	os.tmpdir(),
	`distill_heldout_${Date.now()}_${Math.random().toString(36).slice(2)}.lean`
);
fs.writeFileSync(tmpFile, leanSource, 'utf8');

let res;
try {
	res = spawnSync('lake', ['env', 'lean', tmpFile], {
		cwd: LEAN_DIR,
		env,
		encoding: 'utf8',
		timeout: 20000,
		maxBuffer: 4 * 1024 * 1024
	});
} finally {
	try {
		fs.unlinkSync(tmpFile);
	} catch {
		// ignore cleanup failure
	}
}

const combined = `${res.stdout || ''}\n${res.stderr || ''}`.trim();
const hasSorry = /declaration uses 'sorry'/i.test(combined);

let status;
if (res.status === 0 && !res.error && !hasSorry) {
	status = 'PASS';
} else if (
	/unexpected token|unexpected identifier|expected '|unknown tactic|unexpected end of input/i.test(
		combined
	)
) {
	status = 'FAIL_PARSE';
} else {
	status = 'FAIL_MATH';
}

process.stdout.write(
	JSON.stringify({
		status,
		has_sorry: hasSorry,
		diagnostics: combined.slice(0, 600)
	}) + '\n'
);
