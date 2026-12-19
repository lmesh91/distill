#!/usr/bin/env node
/**
 * Real Lean 4.36.0 Elaborator Bridge for `tests/heldout/runner.mjs` and `tests/sealed/runner.mjs`.
 *
 * Reads one held-out JSON test case from stdin, wraps its `lean_statement` and
 * `english_proof` in a temporary Lean module importing `Distill.Definitions.Sets`,
 * `Distill.Library.Sets`, and `Distill.English`, and runs `lake env lean` to
 * kernel-verify the proof and compute per-sentence parse/verify metrics.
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

// Indent raw proof lines for the `:= by` block without splitting sentences in the harness;
// Lean's Distill.English paragraph grammar handles multi-sentence paragraphs natively.
function formatProofLines(proof) {
	return proof
		.replace(/\r\n/g, '\n')
		.split('\n')
		.map((line) => line.trim())
		.filter((line) => line.length > 0);
}

/**
 * Locate sentence spans (matching Lean's bracket-depth-0 `.` rule in `findSentenceDotPos`)
 * inside the formatted proof lines, purely for per-sentence metrics and faulty-step attribution.
 * Never modifies the text sent to Lean.
 */
function extractSentenceSpans(proofLines, startLineNo) {
	const spans = [];
	for (let li = 0; li < proofLines.length; li++) {
		const line = `  ${proofLines[li]}`;
		const lineNo = startLineNo + li;
		let depth = 0;
		let inStr = false;
		let esc = false;
		let segStart = 2;
		for (let i = 2; i < line.length; i++) {
			const ch = line[i];
			if (inStr) {
				if (esc) esc = false;
				else if (ch === '\\') esc = true;
				else if (ch === '"') inStr = false;
				continue;
			}
			if (ch === '"') {
				inStr = true;
				continue;
			}
			if (ch === '(' || ch === '{' || ch === '[') depth++;
			else if (ch === ')' || ch === '}' || ch === ']') depth = Math.max(0, depth - 1);
			else if (depth === 0 && ch === '.') {
				const atEnd = i + 1 >= line.length;
				const nextWs = atEnd || /\s/.test(line[i + 1]);
				if (nextWs) {
					const text = line.slice(segStart, i + 1).trim();
					if (text.length > 0) {
						spans.push({
							text,
							line: lineNo,
							startCol: segStart,
							endCol: i + 1
						});
					}
					segStart = i + 1;
					while (segStart < line.length && /\s/.test(line[segStart])) segStart++;
				}
			}
		}
		const rem = line.slice(segStart).trim();
		if (rem.length > 0) {
			spans.push({
				text: rem,
				line: lineNo,
				startCol: segStart,
				endCol: line.length
			});
		}
	}
	return spans;
}

/**
 * Count how many individual sentences parse under `distill_sentence` in one Lean invocation.
 */
function countParsedSentences(sentenceTexts) {
	if (sentenceTexts.length === 0) return 0;
	const escaped = sentenceTexts.map((s) => JSON.stringify(s));
	const probe = [
		'import Distill.Definitions.Sets',
		'import Distill.Library.Sets',
		'import Distill.English',
		'open Lean Parser Distill Distill.English',
		'#eval show CoreM Unit from do',
		'  let env ← getEnv',
		`  let sents : Array String := #[${escaped.join(', ')}]`,
		'  let mut ok := 0',
		'  for s in sents do',
		'    match runParserCategory env `distill_sentence s "sent" with',
		'    | .ok _ => ok := ok + 1',
		'    | .error _ => pure ()',
		'  IO.println s!"PARSED_COUNT:{ok}"'
	].join('\n');
	const r = spawnSync('lake', ['env', 'lean', '--stdin'], {
		cwd: LEAN_DIR,
		env,
		input: probe,
		encoding: 'utf8',
		timeout: 20000,
		maxBuffer: 2 * 1024 * 1024
	});
	const out = `${r.stdout || ''}\n${r.stderr || ''}`;
	const m = out.match(/PARSED_COUNT:(\d+)/);
	return m ? Number(m[1]) : 0;
}

let stmt = String(testCase.lean_statement || '').trim();
stmt = stmt.replace(/:=\s*by\s*$/, '').replace(/:=\s*$/, '').trim();
if (!/^(@\[[^\]]*\]\s*)*(theorem|lemma|example)\b/.test(stmt)) {
	stmt = `example : ${stmt}`;
}
const proofLines = formatProofLines(String(testCase.english_proof || ''));

const headerLines = [
	'import Distill',
	'import Distill.Definitions.Sets',
	'import Distill.Library.Sets',
	'import Distill.English',
	'',
	'open Distill Distill.English',
	''
];
const headerEndLine = headerLines.length;
const stmtLines = `${stmt} := by`.split('\n');
const stmtEndLine = headerEndLine + stmtLines.length;
const proofStartLine = stmtEndLine + 1;
const sentenceSpans = extractSentenceSpans(proofLines, proofStartLine);
const leanSource = [...headerLines, ...stmtLines, ...proofLines.map((s) => `  ${s}`), ''].join('\n');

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
		timeout: 25000,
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
	/unexpected token|unexpected identifier|expected '|unknown tactic|unexpected end of input|parse error/i.test(
		combined
	)
) {
	status = 'FAIL_PARSE';
} else {
	status = 'FAIL_MATH';
}

let firstErrorPhase = 'none';
let firstErrorSentenceIdx = -1;
if (status !== 'PASS') {
	const m = combined.match(/:(\d+):(\d+):\s*error/);
	if (m) {
		const ln = Number(m[1]);
		const col = Number(m[2]);
		if (ln <= headerEndLine) firstErrorPhase = 'file_header';
		else if (ln <= stmtEndLine) {
			firstErrorPhase = 'statement';
			// `unsolved goals` is reported on the theorem header line when all proof steps ran
			// but left open goals at the end of the proof.
			if (/unsolved goals/i.test(combined)) {
				firstErrorSentenceIdx = sentenceSpans.length;
			}
		} else {
			firstErrorPhase = ln === proofStartLine ? 'first_proof_line' : 'later_line';
			// Map (ln, col) to the exact sentence span
			let found = -1;
			for (let idx = 0; idx < sentenceSpans.length; idx++) {
				const sp = sentenceSpans[idx];
				if (sp.line === ln && col >= sp.startCol && col <= sp.endCol + 1) {
					found = idx;
					break;
				}
			}
			if (found === -1) {
				// Fallback: last sentence on or before (ln, col)
				for (let idx = 0; idx < sentenceSpans.length; idx++) {
					const sp = sentenceSpans[idx];
					if (sp.line < ln || (sp.line === ln && sp.startCol <= col)) {
						found = idx;
					}
				}
			}
			firstErrorSentenceIdx = found >= 0 ? found : 0;
		}
	} else {
		firstErrorPhase = 'file_header';
	}
}

const sentenceCount = sentenceSpans.length;
let sentencesParsed = sentenceCount;
let sentencesVerified = sentenceCount;
if (status !== 'PASS') {
	sentencesParsed = countParsedSentences(sentenceSpans.map((s) => s.text));
	if (firstErrorSentenceIdx >= 0) {
		sentencesVerified = Math.min(sentenceCount, firstErrorSentenceIdx);
	} else {
		sentencesVerified = 0;
	}
}

process.stdout.write(
	JSON.stringify({
		status,
		has_sorry: hasSorry,
		first_error_phase: firstErrorPhase,
		sentence_count: sentenceCount,
		sentences_parsed: sentencesParsed,
		sentences_verified: sentencesVerified,
		first_error_sentence_idx: firstErrorSentenceIdx,
		diagnostics: combined.slice(0, 600)
	}) + '\n'
);
