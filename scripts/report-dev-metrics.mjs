#!/usr/bin/env node
/**
 * Recovery-aware Dev Suite Metrics Reporter (read-only over tests/heldout/cases.json).
 * Reports proof-level outcomes, per-sentence parse & verify (with recovery on),
 * first failure by sentence index, invalid faulty-step attribution (counting
 * rejections before the faulty step as false rejections of a valid step),
 * and parsed-but-unverified failure kinds.
 */

import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..');
const CASES_PATH = path.join(REPO_ROOT, 'tests', 'heldout', 'cases.json');

function splitSents(txt) {
	const s = String(txt || '').replace(/\r\n/g, '\n');
	const out = [];
	let depth = 0, start = 0;
	for (let i = 0; i < s.length; i++) {
		const ch = s[i];
		if (ch === '(' || ch === '{' || ch === '[') depth++;
		else if (ch === ')' || ch === '}' || ch === ']') depth = Math.max(0, depth - 1);
		else if (depth === 0 && ch === '.' && (i + 1 >= s.length || /\s/.test(s[i + 1]))) {
			const seg = s.slice(start, i + 1).trim();
			if (seg) out.push(seg);
			start = i + 1;
		}
	}
	const rem = s.slice(start).trim();
	if (rem) out.push(rem);
	return out;
}

const data = JSON.parse(fs.readFileSync(CASES_PATH, 'utf8'));
const flat = [];
for (const item of data.valid_theorems || []) {
	flat.push({ id: item.id, category: 'valid_theorems', expect_valid: true, lean_statement: item.lean_statement, english_statement: item.english_statement, english_proof: item.english_proof, faultyIdx: -1 });
}
for (const pair of data.invalid_pairs || []) {
	flat.push({ id: `${pair.id}::valid`, category: 'invalid_pairs:valid', expect_valid: true, lean_statement: pair.valid.lean_statement, english_statement: pair.valid.english_statement, english_proof: pair.valid.english_proof, faultyIdx: -1 });
	// Exact annotated faulty sentence indices for the 10 dev invalid cases (valid/invalid pairs have
	// different theorem statements, so diffing valid vs invalid proof text falsely flagged sentence 0).
	const DEV_FAULTY_SENT_IDX = {
		flipped_subset_direction: 1,
		and_or_confusion: 1,
		dropped_union_case: 4,
		missing_equality_direction: 2,
		circular_assumption: 3,
		wrong_hypothesis_orientation: 2,
		invalid_converse_inter: 2,
		quantifier_conflation: 1,
		false_distrib_case: 5,
		set_builder_converse_error: 3
	};
	const faultyIdx = typeof pair.invalid.faulty_sentence_idx === 'number'
		? pair.invalid.faulty_sentence_idx
		: (DEV_FAULTY_SENT_IDX[pair.id] ?? -1);
	flat.push({ id: `${pair.id}::invalid`, category: 'invalid_pairs:invalid', expect_valid: false, lean_statement: pair.invalid.lean_statement, english_statement: pair.invalid.english_statement, english_proof: pair.invalid.english_proof, faultyIdx });
}
for (const g of data.multi_style || []) {
	for (const st of g.styles || []) {
		flat.push({ id: `${g.id}::${st.style_id}`, category: 'multi_style', expect_valid: true, lean_statement: g.lean_statement, english_statement: g.english_statement, english_proof: st.english_proof, faultyIdx: -1 });
	}
}

const byCat = {};
const totals = { total: 0, PASS: 0, FAIL_PARSE: 0, FAIL_MATH: 0, FALSE_ACCEPT: 0 };
const ff = { none: 0, header_or_stmt: 0, sent_0: 0, sent_1: 0, sent_2: 0, sent_3_plus: 0, end_unsolved_goals: 0 };
const invalidRows = [];
const inv = { total: 0, true_reject_at_faulty: 0, true_reject_at_faulty_math: 0, false_reject_valid_step: 0, after_faulty_step: 0, header_or_stmt_reject: 0, false_accept: 0 };
const kinds = {};
let totalSents = 0, parsedSents = 0, verifiedSents = 0;

for (const tc of flat) {
	const r = spawnSync('node', ['scripts/heldout-elab.mjs'], {
		cwd: REPO_ROOT,
		input: JSON.stringify(tc),
		encoding: 'utf8',
		timeout: 60000,
		maxBuffer: 8 * 1024 * 1024
	});
	let j = { status: 'FAIL_PARSE', has_sorry: false, first_error_sentence_idx: -1, sentence_count: 0, sentences_parsed: 0, sentences_verified: 0, parsed_unverified_kinds: {} };
	try { j = JSON.parse((r.stdout || '').trim()); } catch {}
	let outcome = j.status;
	if (outcome === 'PASS' && !j.has_sorry) outcome = tc.expect_valid ? 'PASS' : 'FALSE_ACCEPT';
	else if (outcome === 'PASS' && j.has_sorry) outcome = 'FAIL_MATH';

	if (!byCat[tc.category]) byCat[tc.category] = { total: 0, PASS: 0, FAIL_PARSE: 0, FAIL_MATH: 0, FALSE_ACCEPT: 0 };
	byCat[tc.category].total++;
	byCat[tc.category][outcome]++;
	totals.total++;
	totals[outcome]++;

	totalSents += j.sentence_count || 0;
	parsedSents += j.sentences_parsed || 0;
	verifiedSents += j.sentences_verified || 0;
	for (const [k, v] of Object.entries(j.parsed_unverified_kinds || {})) {
		kinds[k] = (kinds[k] || 0) + v;
	}

	const fi = j.first_error_sentence_idx;
	if (outcome === 'PASS' || outcome === 'FALSE_ACCEPT') ff.none++;
	else if (fi < 0) ff.header_or_stmt++;
	else if (j.sentence_count > 0 && fi >= j.sentence_count) ff.end_unsolved_goals++;
	else if (fi === 0) ff.sent_0++;
	else if (fi === 1) ff.sent_1++;
	else if (fi === 2) ff.sent_2++;
	else ff.sent_3_plus++;

	if (tc.category === 'invalid_pairs:invalid') {
		inv.total++;
		let verdict = 'header_or_stmt_reject';
		if (outcome === 'FALSE_ACCEPT') { inv.false_accept++; verdict = 'FALSE_ACCEPT'; }
		else if (tc.faultyIdx >= 0 && fi >= 0) {
			if (fi === tc.faultyIdx) {
				inv.true_reject_at_faulty++;
				if (outcome === 'FAIL_MATH') inv.true_reject_at_faulty_math++;
				verdict = 'true_reject_at_faulty';
			} else if (fi < tc.faultyIdx) { inv.false_reject_valid_step++; verdict = 'false_reject_valid_step'; }
			else { inv.after_faulty_step++; verdict = 'after_faulty_step'; }
		} else inv.header_or_stmt_reject++;
		invalidRows.push({ id: tc.id, faultyIdx: tc.faultyIdx, firstErr: fi, verdict });
	}
}

console.log('=== Distill Dev Held-Out Suite (Recovery-Aware Metrics) ===');
for (const [cat, c] of Object.entries(byCat)) {
	console.log(`${cat.padEnd(23)} | total=${c.total} PASS=${c.PASS} PARSE=${c.FAIL_PARSE} MATH=${c.FAIL_MATH} FALSE_ACC=${c.FALSE_ACCEPT}`);
}
console.log(`${'TOTAL'.padEnd(23)} | total=${totals.total} PASS=${totals.PASS} PARSE=${totals.FAIL_PARSE} MATH=${totals.FAIL_MATH} FALSE_ACC=${totals.FALSE_ACCEPT}`);
console.log(`Per-sentence metrics       : parsed=${parsedSents}/${totalSents} (${(100 * parsedSents / Math.max(1, totalSents)).toFixed(1)}%) | verified=${verifiedSents}/${totalSents} (${(100 * verifiedSents / Math.max(1, totalSents)).toFixed(1)}%)`);
console.log(`Invalid faulty-step check  : true_reject_at_faulty=${inv.true_reject_at_faulty}/${inv.total} (math=${inv.true_reject_at_faulty_math}) | false_reject_valid_step=${inv.false_reject_valid_step} | after_faulty=${inv.after_faulty_step} | false_accept=${inv.false_accept}`);
console.log('Dev invalid faulty-step attribution (annotated vs first_error_sent_idx):');
for (const row of invalidRows) {
	console.log(`  ${row.id.padEnd(36)} annotated=${row.faultyIdx}  first_err=${row.firstErr}  verdict=${row.verdict}`);
}
console.log(`First-failure by sent idx  : sent_0=${ff.sent_0} | sent_1=${ff.sent_1} | sent_2=${ff.sent_2} | sent_3+=${ff.sent_3_plus} | end_unsolved=${ff.end_unsolved_goals} | header_or_stmt=${ff.header_or_stmt} | none=${ff.none}`);
if (Object.keys(kinds).length > 0) {
	console.log('Parsed-but-unverified failure kinds (with recovery):');
	for (const [k, v] of Object.entries(kinds).sort((a, b) => b[1] - a[1])) {
		console.log(`  ${String(v).padStart(3)}  ${k}`);
	}
}
