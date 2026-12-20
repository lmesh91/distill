#!/usr/bin/env node
/**
 * Real Lean 4.36.0 Elaborator Bridge for `tests/heldout/runner.mjs` and `tests/sealed/runner.mjs`.
 *
 * Reads one held-out JSON test case from stdin, wraps its `lean_statement` and
 * `english_proof` in a temporary Lean module importing `Distill.Definitions.Sets`,
 * `Distill.Library.Sets`, and `Distill.English`, and runs `lake env lean` to
 * kernel-verify the proof and compute recovery-aware per-sentence metrics.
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
 * Return a boolean mask of which individual sentences parse cleanly under `distill_sentence`
 * (excluding recovered `dsbError` nodes) in one Lean invocation.
 */
function computeParsedMask(sentenceTexts) {
	if (sentenceTexts.length === 0) return [];
	const escaped = sentenceTexts.map((s) => JSON.stringify(s));
	const probe = [
		'import Distill.Definitions.Sets',
		'import Distill.Library.Sets',
		'import Distill.English',
		'open Lean Parser Distill Distill.English',
		'partial def hasParseErrNode (stx : Syntax) : Bool :=',
		'  if stx.getKind == `Distill.English.dsbError then true',
		'  else stx.getArgs.any hasParseErrNode',
		'#eval show CoreM Unit from do',
		'  let env ← getEnv',
		`  let sents : Array String := #[${escaped.join(', ')}]`,
		'  let mut bits := ""',
		'  for s in sents do',
		'    match runParserCategory env `distill_sentence s "sent" with',
		'    | .ok stx => bits := bits ++ (if hasParseErrNode stx then "0" else "1")',
		'    | .error _ => bits := bits ++ "0"',
		'  IO.println s!"PARSED_MASK:{bits}"'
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
	const m = out.match(/PARSED_MASK:([01]+)/);
	if (!m) return sentenceTexts.map(() => false);
	return m[1].split('').map((c) => c === '1');
}

function parseErrorBlocks(combinedOutput) {
	const lines = combinedOutput.split('\n');
	const blocks = [];
	let cur = null;
	for (const line of lines) {
		const m = line.match(/:(\d+):(\d+):\s*(error|warning|info):\s*(.*)$/);
		if (m) {
			if (cur) blocks.push(cur);
			cur = {
				line: Number(m[1]),
				col: Number(m[2]),
				severity: m[3],
				message: m[4] || ''
			};
		} else if (cur) {
			cur.message += `\n${line}`;
		}
	}
	if (cur) blocks.push(cur);
	return blocks.filter((b) => b.severity === 'error');
}

function isParseErrorMsg(msg) {
	return /parse error|unexpected token|unexpected identifier|expected '|unknown tactic|unexpected end of input/i.test(
		msg
	);
}

function classifyMathFailureKind(msg) {
	if (/unsolved goals/i.test(msg)) return 'unsolved_goals';
	if (/post-close conclusion/i.test(msg)) return 'post_close_conclusion';
	if (/cited fact .* is not established/i.test(msg)) return 'cited_fact_not_established';
	if (/expected assumption/i.test(msg)) return 'expected_assumption_mismatch';
	if (/does not follow from the current facts|cannot be proved|could not verify|could not prove|failed to prove/i.test(msg)) {
		return 'claim_not_proved';
	}
	if (/unknown identifier|unknown constant|unknown concept|unknown lemma|unknown theorem/i.test(msg)) {
		return 'unknown_identifier_or_lemma';
	}
	if (/type mismatch|application type mismatch|failed to synthesize|don't know how to synthesize|function expected/i.test(msg)) {
		return 'type_or_elab_error';
	}
	if (/cannot introduce|could not introduce|not a universal|not an implication|cannot assume|cannot suppose|expected goal|cannot split goal/i.test(msg)) {
		return 'intro_or_assumption_mismatch';
	}
	if (/case|branch|disjunction|induct|induction|either/i.test(msg)) {
		return 'case_or_induction_mismatch';
	}
	if (/rewrite|rewriting|unfold|definition of/i.test(msg)) {
		return 'rewrite_or_unfold_error';
	}
	if (/local lemma|observe that/i.test(msg)) {
		return 'local_lemma_error';
	}
	if (/suffices|contradiction|existential|witness|choose/i.test(msg)) {
		return 'strategy_step_error';
	}
	return 'other_math_error';
}

function mapPosToSentenceIdx(ln, col, sentenceSpans) {
	for (let idx = 0; idx < sentenceSpans.length; idx++) {
		const sp = sentenceSpans[idx];
		if (sp.line === ln && col >= sp.startCol && col < sp.endCol) {
			return idx;
		}
	}
	let found = -1;
	for (let idx = 0; idx < sentenceSpans.length; idx++) {
		const sp = sentenceSpans[idx];
		if (sp.line < ln || (sp.line === ln && sp.startCol <= col)) {
			found = idx;
		}
	}
	return found >= 0 ? found : 0;
}


function classifyStatementShape(normalizedStmt) {
	const s = normalizedStmt.trim();
	const bareExample = /^example\b/.test(s);
	// Split header binders from body at top-level ':'
	let depth = 0, colonIdx = -1;
	for (let i = 0; i < s.length; i++) {
		const ch = s[i];
		if (ch === '(' || ch === '{' || ch === '[') depth++;
		else if (ch === ')' || ch === '}' || ch === ']') depth = Math.max(0, depth - 1);
		else if (depth === 0 && ch === ':') {
			if (s[i + 1] !== '=') { colonIdx = i; break; }
		}
	}
	const header = colonIdx >= 0 ? s.slice(0, colonIdx) : s;
	const body = colonIdx >= 0 ? s.slice(colonIdx + 1) : '';
	// Named hypothesis binders: (...) in header whose type is a proposition (contains ⊆, ∈, =, ∧, ∨, →, ¬, ∀, ∃)
	const parenBinders = header.match(/\([^()]+\)/g) || [];
	const namedHypBinders = parenBinders.some((b) => /[⊆∈=∧∨→¬∀∃]/.test(b));
	const arrowStyleHyps = /→/.test(body);
	const hasExplicitVarBinders = /\{[^}]+\}|\([^()]*:\s*(Type|Set|Prop|Nat|Int|α|β)/.test(header);
	const autoBoundImplicits = !hasExplicitVarBinders;
	return {
		bare_example: bareExample,
		named_hyp_binders: namedHypBinders,
		arrow_style_hyps: arrowStyleHyps,
		auto_bound_implicits: autoBoundImplicits
	};
}

let stmt = String(testCase.lean_statement || '').trim();
stmt = stmt.replace(/:=\s*by\s*$/, '').replace(/:=\s*$/, '').trim();
if (!/^(@\[[^\]]*\]\s*)*(theorem|lemma|example)\b/.test(stmt)) {
	stmt = `example : ${stmt}`;
}
const statementShape = classifyStatementShape(stmt);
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
const errorBlocks = parseErrorBlocks(combined);

let status;
if (res.status === 0 && !res.error && !hasSorry && errorBlocks.length === 0) {
	status = 'PASS';
} else if (errorBlocks.length > 0 && isParseErrorMsg(errorBlocks[0].message)) {
	status = 'FAIL_PARSE';
} else if (errorBlocks.length === 0 && isParseErrorMsg(combined)) {
	status = 'FAIL_PARSE';
} else {
	status = 'FAIL_MATH';
}

const sentenceCount = sentenceSpans.length;
let firstErrorPhase = 'none';
let firstErrorSentenceIdx = -1;
let sent0FailureKind = 'none';
let headerOrStmtBlocked = false;

const failedSentenceIndices = new Set();
const parseFailedSentenceIndices = new Set();
const mathFailureKindBySent = new Map();
let hasUnsolvedGoalsAtEnd = false;

if (status !== 'PASS') {
	for (let bi = 0; bi < errorBlocks.length; bi++) {
		const eb = errorBlocks[bi];
		let phase;
		let sIdx = -1;
		if (eb.line <= headerEndLine) {
			phase = 'file_header';
			headerOrStmtBlocked = true;
		} else if (eb.line <= stmtEndLine) {
			if (/unsolved goals/i.test(eb.message)) {
				phase = 'end_unsolved_goals';
				sIdx = sentenceCount;
				hasUnsolvedGoalsAtEnd = true;
			} else {
				phase = 'statement';
				headerOrStmtBlocked = true;
			}
		} else {
			phase = eb.line === proofStartLine ? 'first_proof_line' : 'later_line';
			sIdx = mapPosToSentenceIdx(eb.line, eb.col, sentenceSpans);
			if (sIdx >= 0 && sIdx < sentenceCount) {
				failedSentenceIndices.add(sIdx);
				if (isParseErrorMsg(eb.message)) {
					parseFailedSentenceIndices.add(sIdx);
				} else if (!mathFailureKindBySent.has(sIdx)) {
					mathFailureKindBySent.set(sIdx, classifyMathFailureKind(eb.message));
				}
			}
		}
		if (bi === 0) {
			firstErrorPhase = phase;
			firstErrorSentenceIdx = sIdx;
			if (sIdx === 0) {
				sent0FailureKind = isParseErrorMsg(eb.message) ? 'parse_error' : classifyMathFailureKind(eb.message);
			}
		}
	}
	if (errorBlocks.length === 0) {
		firstErrorPhase = 'file_header';
		headerOrStmtBlocked = true;
	}
}

let sentencesParsed = sentenceCount;
let sentencesVerified = sentenceCount;
const parsedUnverifiedKinds = {};

if (status !== 'PASS') {
	const parsedMask = computeParsedMask(sentenceSpans.map((s) => s.text));
	// A sentence counts as parsed only if it parsed cleanly standalone AND did not produce a parse error in context
	sentencesParsed = 0;
	sentencesVerified = 0;
	for (let idx = 0; idx < sentenceCount; idx++) {
		const parsedClean = Boolean(parsedMask[idx]) && !parseFailedSentenceIndices.has(idx);
		if (parsedClean) {
			sentencesParsed++;
			if (!headerOrStmtBlocked) {
				if (!failedSentenceIndices.has(idx)) {
					sentencesVerified++;
				} else {
					const kind = mathFailureKindBySent.get(idx) || 'other_math_error';
					parsedUnverifiedKinds[kind] = (parsedUnverifiedKinds[kind] || 0) + 1;
				}
			}
		}
	}
	if (hasUnsolvedGoalsAtEnd && !headerOrStmtBlocked) {
		parsedUnverifiedKinds.unsolved_goals = (parsedUnverifiedKinds.unsolved_goals || 0) + 1;
	}
}

if (process.env.DISTILL_AUDIT_HIDDEN_LOG) {
	const verbose = process.env.DISTILL_AUDIT_VERBOSE === '1';
	const auditProbe = [
		'import Tests.NoHiddenReasoningLib',
		'open Lean Elab Command Distill.Tests.NoHiddenReasoning',
		'#eval show CommandElabM Unit from do',
		'  let env ← getEnv',
		`  let (steps, vs) ← liftIO <| auditSource env ${JSON.stringify(leanSource)} "audit.lean"`,
		'  let mut hCnt := 0',
		'  let mut cCnt := 0',
		'  let mut uCnt := 0',
		'  for v in vs do',
		'    if !v.missingHyps.isEmpty then hCnt := hCnt + 1',
		'    if !v.missingConsts.isEmpty then cCnt := cCnt + 1',
		'    if v.hasUnavailableDetail then uCnt := uCnt + 1',
		'  IO.println s!"AUDIT_SUMMARY:{steps}:{vs.size}:{hCnt}:{cCnt}:{uCnt}"',
		...(verbose ? [
			'  for v in vs do',
			'    IO.println s!"AUDIT_VIOL:step={v.stepIdx} kind={v.stxKind} hyps={v.missingHyps} consts={v.missingConsts} unavail={v.hasUnavailableDetail} src={repr v.rawSource}"'
		] : [])
	].join('\n');
	const ar = spawnSync('lake', ['env', 'lean', '--stdin'], {
		cwd: LEAN_DIR,
		env,
		input: auditProbe,
		encoding: 'utf8',
		timeout: 30000,
		maxBuffer: 2 * 1024 * 1024
	});
	const aOut = `${ar.stdout || ''}\n${ar.stderr || ''}`;
	const am = aOut.match(/AUDIT_SUMMARY:(\d+):(\d+):(\d+):(\d+):(\d+)/);
	const details = verbose ? aOut.split('\n').filter((l) => l.startsWith('AUDIT_VIOL:')) : [];
	if (am) {
		fs.appendFileSync(
			process.env.DISTILL_AUDIT_HIDDEN_LOG,
			JSON.stringify({
				verifiedSteps: Number(am[1]),
				violations: Number(am[2]),
				hypViolations: Number(am[3]),
				constViolations: Number(am[4]),
				unavailViolations: Number(am[5]),
				...(verbose && details.length > 0 ? { caseId: testCase.id || testCase.name || '', details } : {})
			}) + '\n'
		);
	}
}

process.stdout.write(
	JSON.stringify({
		status,
		has_sorry: hasSorry,
		first_error_phase: firstErrorPhase,
		first_error_sentence_idx: firstErrorSentenceIdx,
		sent0_failure_kind: sent0FailureKind,
		statement_shape: statementShape,
		sentence_count: sentenceCount,
		sentences_parsed: sentencesParsed,
		sentences_verified: sentencesVerified,
		parsed_unverified_kinds: parsedUnverifiedKinds,
		diagnostics: combined.slice(0, 1200)
	}) + '\n'
);
process.exit(status === 'PASS' ? 0 : 1);
