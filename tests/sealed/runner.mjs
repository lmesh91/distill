#!/usr/bin/env node
/**
 * Sealed Held-Out Test Runner for Distill
 *
 * PRIVACY INVARIANT:
 *   This runner emits ONLY aggregate counts by category
 *   (Total | PASS | PARSE | MATH | FALSE_ACC | NOT_IMPL)
 *   and ReferenceProofs.lean PASS/FAIL status.
 *   Case IDs, failing sentences, Lean statements, and diagnostics
 *   MUST NEVER appear in stdout or stderr (including in --json mode).
 *
 * Usage:
 *   node tests/sealed/runner.mjs
 *   node tests/sealed/runner.mjs --cmd "<elaborator command>"
 *   DISTILL_HELDOUT_ELAB="<elaborator command>" node tests/sealed/runner.mjs
 *   node tests/sealed/runner.mjs --json
 *   node tests/sealed/runner.mjs --check-refs-only
 */

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, "..", "..");
const LEAN_DIR = path.join(REPO_ROOT, "lean");
const CASES_PATH = path.join(__dirname, "cases.json");
const REF_PROOFS_PATH = path.join(__dirname, "ReferenceProofs.lean");

function buildEnv() {
  const elanBin = path.join(os.homedir(), ".elan", "bin");
  const currentPath = process.env.PATH || "";
  const hasElan = currentPath.split(path.delimiter).includes(elanBin);
  return {
    ...process.env,
    PATH: hasElan ? currentPath : `${elanBin}${path.delimiter}${currentPath}`,
  };
}

function parseArgs(argv) {
  const opts = {
    cmd: process.env.DISTILL_HELDOUT_ELAB || null,
    json: false,
    checkRefsOnly: false,
  };
  for (let i = 2; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--cmd" && i + 1 < argv.length) {
      opts.cmd = argv[++i];
    } else if (arg.startsWith("--cmd=")) {
      opts.cmd = arg.slice("--cmd=".length);
    } else if (arg === "--json") {
      opts.json = true;
    } else if (arg === "--check-refs-only") {
      opts.checkRefsOnly = true;
    } else if (arg === "-h" || arg === "--help") {
      console.log(
        "Usage: node tests/sealed/runner.mjs [--cmd <command>] [--json] [--check-refs-only]"
      );
      process.exit(0);
    } else {
      console.error(`Unknown argument: ${arg}`);
      process.exit(2);
    }
  }
  return opts;
}

function checkReferenceProofs(casesData) {
  const refSource = fs.readFileSync(REF_PROOFS_PATH, "utf8");

  const stripped = refSource
    .replace(/\/-[\s\S]*?-\//g, "")
    .replace(/--.*$/gm, "");
  const hasStaticSorry = /\bsorry\b/.test(stripped);

  const declaredTheorems = new Set();
  for (const m of stripped.matchAll(/\btheorem\s+([A-Za-z0-9_']+)\b/g)) {
    declaredTheorems.add(m[1]);
  }

  let missingRefCount = 0;
  for (const item of casesData.valid_theorems) {
    if (!declaredTheorems.has(item.lean_ref)) missingRefCount++;
  }
  for (const pair of casesData.invalid_pairs) {
    if (!declaredTheorems.has(pair.valid.lean_ref)) missingRefCount++;
  }
  for (const group of casesData.multi_style) {
    for (const style of group.styles) {
      if (!declaredTheorems.has(style.lean_ref)) missingRefCount++;
    }
  }

  const relPath = path.relative(LEAN_DIR, REF_PROOFS_PATH);
  const res = spawnSync("lake", ["env", "lean", relPath], {
    cwd: LEAN_DIR,
    env: buildEnv(),
    encoding: "utf8",
    maxBuffer: 16 * 1024 * 1024,
  });

  const combined = `${res.stdout || ""}\n${res.stderr || ""}`.trim();
  const hasSorryWarning = /declaration uses 'sorry'/i.test(combined);
  const hasWarnings = /\bwarning:/i.test(combined);
  const ok =
    res.status === 0 &&
    !res.error &&
    !hasStaticSorry &&
    !hasSorryWarning &&
    !hasWarnings &&
    missingRefCount === 0;

  return {
    ok,
    theoremCount: declaredTheorems.size,
    missingRefCount,
    hasSorry: hasStaticSorry || hasSorryWarning,
    hasWarnings,
    compileOk: res.status === 0 && !res.error,
  };
}

function detectElaborator(explicitCmd) {
  if (explicitCmd) {
    return { mode: "command", command: explicitCmd };
  }

  const candidateBins = [
    path.join(LEAN_DIR, ".lake", "build", "bin", "distill-elab"),
    path.join(REPO_ROOT, "distill-elab"),
  ];
  for (const binPath of candidateBins) {
    if (fs.existsSync(binPath)) {
      return { mode: "command", command: binPath };
    }
  }

  const whichRes = spawnSync("which", ["distill-elab"], {
    env: buildEnv(),
    encoding: "utf8",
  });
  if (whichRes.status === 0 && whichRes.stdout.trim()) {
    return { mode: "command", command: whichRes.stdout.trim() };
  }

  return { mode: "not_implemented" };
}

function classifyOutput(expectValid, exitCode, stdout, stderr) {
  const combined = `${stdout || ""}\n${stderr || ""}`.trim();

  let parsed = null;
  if (stdout && stdout.trim().startsWith("{")) {
    try {
      parsed = JSON.parse(stdout.trim());
    } catch {
      parsed = null;
    }
  }

  const containsSorry =
    (parsed && parsed.has_sorry === true) ||
    /declaration uses 'sorry'/i.test(combined) ||
    (parsed && typeof parsed.lean_code === "string" && /\bsorry\b/.test(parsed.lean_code));

  if (parsed && typeof parsed.status === "string") {
    const raw = parsed.status.toUpperCase();
    if (raw === "PASS" && !containsSorry) {
      return expectValid ? "PASS" : "FALSE_ACCEPT";
    }
    if (raw === "PASS" && containsSorry) {
      return "FAIL_MATH";
    }
    if (raw === "FAIL_PARSE" || raw === "FAIL_MATH") {
      return raw;
    }
  }

  if (exitCode === 0 && !containsSorry) {
    return expectValid ? "PASS" : "FALSE_ACCEPT";
  }

  if (containsSorry) {
    return "FAIL_MATH";
  }

  const parsePatterns = [
    /\bFAIL_PARSE\b/i,
    /\bparse error\b/i,
    /\bsyntax error\b/i,
    /\bunexpected token\b/i,
    /\bexpected token\b/i,
    /\bunexpected end of input\b/i,
    /\bcould not parse\b/i,
  ];
  const isParseError = parsePatterns.some((re) => re.test(combined));
  return isParseError ? "FAIL_PARSE" : "FAIL_MATH";
}

function flattenCases(casesData) {
  const flat = [];

  for (const item of casesData.valid_theorems) {
    flat.push({
      id: item.id,
      category: "valid_theorems",
      expect_valid: true,
      lean_statement: item.lean_statement,
      english_statement: item.english_statement,
      english_proof: item.english_proof,
    });
  }

  for (const pair of casesData.invalid_pairs) {
    flat.push({
      id: `${pair.id}::valid`,
      category: "invalid_pairs:valid",
      expect_valid: true,
      lean_statement: pair.valid.lean_statement,
      english_statement: pair.valid.english_statement,
      english_proof: pair.valid.english_proof,
    });
    const splitSents = (txt) => {
      const s = String(txt || "").replace(/\r\n/g, "\n");
      const out = [];
      let depth = 0, start = 0;
      for (let i = 0; i < s.length; i++) {
        const ch = s[i];
        if (ch === "(" || ch === "{" || ch === "[") depth++;
        else if (ch === ")" || ch === "}" || ch === "]") depth = Math.max(0, depth - 1);
        else if (depth === 0 && ch === "." && (i + 1 >= s.length || /\s/.test(s[i + 1]))) {
          const seg = s.slice(start, i + 1).trim();
          if (seg) out.push(seg);
          start = i + 1;
        }
      }
      const rem = s.slice(start).trim();
      if (rem) out.push(rem);
      return out;
    };
    const vSents = splitSents(pair.valid.english_proof);
    const iSents = splitSents(pair.invalid.english_proof);
    let faultyIdx = Math.min(vSents.length, iSents.length);
    for (let k = 0; k < Math.min(vSents.length, iSents.length); k++) {
      if (vSents[k] !== iSents[k]) {
        faultyIdx = k;
        break;
      }
    }
    if (faultyIdx >= iSents.length && iSents.length > 0) faultyIdx = iSents.length - 1;
    flat.push({
      id: `${pair.id}::invalid`,
      category: "invalid_pairs:invalid",
      expect_valid: false,
      lean_statement: pair.invalid.lean_statement,
      english_statement: pair.invalid.english_statement,
      english_proof: pair.invalid.english_proof,
      faulty_sentence_idx: faultyIdx,
    });
  }

  for (const group of casesData.multi_style) {
    for (const style of group.styles) {
      flat.push({
        id: `${group.id}::${style.style_id}`,
        category: "multi_style",
        expect_valid: true,
        lean_statement: group.lean_statement,
        english_statement: group.english_statement,
        english_proof: style.english_proof,
      });
    }
  }

  return flat;
}

function runElaboratorOnCase(command, testCase) {
  const payload = JSON.stringify({
    id: testCase.id,
    category: testCase.category,
    expect_valid: testCase.expect_valid,
    lean_statement: testCase.lean_statement,
    english_statement: testCase.english_statement,
    english_proof: testCase.english_proof,
  });

  const res = spawnSync(command, {
    shell: true,
    cwd: REPO_ROOT,
    env: buildEnv(),
    input: payload,
    encoding: "utf8",
    timeout: 60_000,
    maxBuffer: 8 * 1024 * 1024,
  });

  if (res.error) {
    return { outcome: "FAIL_PARSE", phase: "file_header" };
  }

  const outcome = classifyOutput(
    testCase.expect_valid,
    res.status,
    res.stdout || "",
    res.stderr || ""
  );
  let phase = "none";
  let unexpectedToken = null;
  let sentenceCount = 0;
  let sentencesParsed = 0;
  let sentencesVerified = 0;
  let firstErrorSentenceIdx = -1;
  let sent0FailureKind = 'none';
  let statementShape = null;
  let parsedUnverifiedKinds = {};
  try {
    const parsed = JSON.parse((res.stdout || "").trim());
    if (parsed && typeof parsed.first_error_phase === "string") {
      phase = parsed.first_error_phase;
    }
    if (parsed && typeof parsed.sentence_count === "number") sentenceCount = parsed.sentence_count;
    if (parsed && typeof parsed.sentences_parsed === "number") sentencesParsed = parsed.sentences_parsed;
    if (parsed && typeof parsed.sentences_verified === "number") sentencesVerified = parsed.sentences_verified;
    if (parsed && typeof parsed.first_error_sentence_idx === "number") firstErrorSentenceIdx = parsed.first_error_sentence_idx;
    if (parsed && typeof parsed.sent0_failure_kind === 'string') sent0FailureKind = parsed.sent0_failure_kind;
    if (parsed && parsed.statement_shape && typeof parsed.statement_shape === 'object') statementShape = parsed.statement_shape;
    if (parsed && parsed.parsed_unverified_kinds && typeof parsed.parsed_unverified_kinds === "object") {
      parsedUnverifiedKinds = parsed.parsed_unverified_kinds;
    }
    if (parsed && typeof parsed.diagnostics === "string") {
      const firstErrLine = parsed.diagnostics.split("\n").find((l) => /:\d+:\d+:\s*error/.test(l)) || parsed.diagnostics;
      const tm = firstErrLine.match(/unexpected token\s+([^;\n]+)/);
      if (tm) {
        unexpectedToken = tm[1].trim();
      } else if (/unknown tactic/i.test(firstErrLine)) {
        unexpectedToken = "<unknown tactic>";
      } else if (/unexpected identifier/i.test(firstErrLine)) {
        unexpectedToken = "<unexpected identifier>";
      } else if (/unexpected end of input/i.test(firstErrLine)) {
        unexpectedToken = "<unexpected end of input>";
      } else if (/expected '/i.test(firstErrLine)) {
        const em = firstErrLine.match(/expected\s+('[^']+')/);
        unexpectedToken = em ? `<expected ${em[1]}>` : "<expected ...>";
      } else if (outcome === "FAIL_PARSE") {
        unexpectedToken = "<other parse error>";
      }
    }
  } catch {
    phase = outcome === "PASS" ? "none" : "file_header";
  }
  const proofText = String(testCase.english_proof || "");
  const proofLines = proofText.split("\n").map((l) => l.trim()).filter(Boolean);
  const hasMultiSentenceLine = proofLines.some((l) => /[.!?]\s+\S/.test(l));
  const firstLine = proofLines[0] || "";
  const hm = firstLine.match(/^(Proof[.:]?|Base case[.:]?|Inductive step[.:]?|Case\s+\d+[.:]?)/i);
  const headingWord = hm ? hm[1] : null;
  return {
    outcome,
    phase,
    unexpectedToken,
    hasMultiSentenceLine,
    headingWord,
    sentenceCount,
    sentencesParsed,
    sentencesVerified,
    firstErrorSentenceIdx,
    sent0FailureKind,
    statementShape,
    parsedUnverifiedKinds,
    faultySentenceIdx: typeof testCase.faulty_sentence_idx === "number" ? testCase.faulty_sentence_idx : -1,
  };
}

function summarizeResults(results) {
  const categories = [
    "valid_theorems",
    "invalid_pairs:valid",
    "invalid_pairs:invalid",
    "multi_style",
  ];
  const emptyCounts = () => ({
    total: 0,
    PASS: 0,
    FAIL_PARSE: 0,
    FAIL_MATH: 0,
    FALSE_ACCEPT: 0,
    NOT_IMPLEMENTED: 0,
  });

  const byCategory = {};
  for (const c of categories) byCategory[c] = emptyCounts();
  const totals = emptyCounts();

  for (const r of results) {
    const bucket = byCategory[r.category] || (byCategory[r.category] = emptyCounts());
    bucket.total++;
    bucket[r.outcome]++;
    totals.total++;
    totals[r.outcome]++;
  }

  const phases = { file_header: 0, statement: 0, first_proof_line: 0, later_line: 0, none: 0 };
  let multiSentenceLineProofs = 0;
  let startsWithHeadingProofs = 0;
  const headingCounts = {};
  const unexpectedTokenFreq = {};
  for (const r of results) {
    const ph = r.phase || "none";
    phases[ph] = (phases[ph] || 0) + 1;
    if (r.hasMultiSentenceLine) multiSentenceLineProofs++;
    if (r.headingWord) {
      startsWithHeadingProofs++;
      headingCounts[r.headingWord] = (headingCounts[r.headingWord] || 0) + 1;
    }
    if (r.unexpectedToken) {
      unexpectedTokenFreq[r.unexpectedToken] = (unexpectedTokenFreq[r.unexpectedToken] || 0) + 1;
    }
  }
  let totalSentences = 0, parsedSentences = 0, verifiedSentences = 0;
  const firstFailureBySentenceIdx = {
    none: 0,
    header_or_stmt: 0,
    sent_0: 0,
    sent_1: 0,
    sent_2: 0,
    sent_3_plus: 0,
    end_unsolved_goals: 0,
  };
  const parsedUnverifiedKinds = {};
  const sent0FailureKindTotals = {};
  const stmtShapeTotals = {
    bare_example: 0,
    named_hyp_binders: 0,
    arrow_style_hyps: 0,
    auto_bound_implicits: 0,
    combo_named_only: 0,
    combo_arrow_only: 0,
    combo_both_named_and_arrow: 0,
    combo_neither_hyp: 0,
  };
  const invalidFaultyStep = {
    total: 0,
    true_reject_at_faulty: 0,
    true_reject_at_faulty_math: 0,
    false_reject_valid_step: 0,
    after_faulty_step: 0,
    header_or_stmt_reject: 0,
    false_accept: 0,
  };
  for (const r of results) {
    totalSentences += r.sentenceCount || 0;
    parsedSentences += r.sentencesParsed || 0;
    verifiedSentences += r.sentencesVerified || 0;
    if (r.firstErrorSentenceIdx === 0 && r.sent0FailureKind && r.sent0FailureKind !== 'none') {
      sent0FailureKindTotals[r.sent0FailureKind] = (sent0FailureKindTotals[r.sent0FailureKind] || 0) + 1;
    }
    if (r.statementShape) {
      if (r.statementShape.bare_example) stmtShapeTotals.bare_example++;
      if (r.statementShape.named_hyp_binders) stmtShapeTotals.named_hyp_binders++;
      if (r.statementShape.arrow_style_hyps) stmtShapeTotals.arrow_style_hyps++;
      if (r.statementShape.auto_bound_implicits) stmtShapeTotals.auto_bound_implicits++;
      if (r.statementShape.named_hyp_binders && r.statementShape.arrow_style_hyps) stmtShapeTotals.combo_both_named_and_arrow++;
      else if (r.statementShape.named_hyp_binders) stmtShapeTotals.combo_named_only++;
      else if (r.statementShape.arrow_style_hyps) stmtShapeTotals.combo_arrow_only++;
      else stmtShapeTotals.combo_neither_hyp++;
    }
    if (r.parsedUnverifiedKinds && typeof r.parsedUnverifiedKinds === "object") {
      for (const [k, v] of Object.entries(r.parsedUnverifiedKinds)) {
        if (typeof v === "number" && v > 0) {
          parsedUnverifiedKinds[k] = (parsedUnverifiedKinds[k] || 0) + v;
        }
      }
    }
    if (r.outcome === "PASS" || r.outcome === "FALSE_ACCEPT") {
      firstFailureBySentenceIdx.none++;
    } else if (r.firstErrorSentenceIdx < 0) {
      firstFailureBySentenceIdx.header_or_stmt++;
    } else if (r.sentenceCount > 0 && r.firstErrorSentenceIdx >= r.sentenceCount) {
      firstFailureBySentenceIdx.end_unsolved_goals++;
    } else if (r.firstErrorSentenceIdx === 0) {
      firstFailureBySentenceIdx.sent_0++;
    } else if (r.firstErrorSentenceIdx === 1) {
      firstFailureBySentenceIdx.sent_1++;
    } else if (r.firstErrorSentenceIdx === 2) {
      firstFailureBySentenceIdx.sent_2++;
    } else {
      firstFailureBySentenceIdx.sent_3_plus++;
    }
    if (r.category === "invalid_pairs:invalid") {
      invalidFaultyStep.total++;
      if (r.outcome === "FALSE_ACCEPT") {
        invalidFaultyStep.false_accept++;
      } else if (typeof r.faultySentenceIdx === "number" && r.faultySentenceIdx >= 0 && typeof r.firstErrorSentenceIdx === "number" && r.firstErrorSentenceIdx >= 0) {
        if (r.firstErrorSentenceIdx === r.faultySentenceIdx) {
          invalidFaultyStep.true_reject_at_faulty++;
          if (r.outcome === "FAIL_MATH") invalidFaultyStep.true_reject_at_faulty_math++;
        } else if (r.firstErrorSentenceIdx < r.faultySentenceIdx) {
          invalidFaultyStep.false_reject_valid_step++;
        } else {
          invalidFaultyStep.after_faulty_step++;
        }
      } else {
        invalidFaultyStep.header_or_stmt_reject++;
      }
    }
  }
  return {
    byCategory,
    totals,
    firstFailureBySentenceIdx,
    sent0FailureKindTotals,
    stmtShapeTotals,
    parsedUnverifiedKinds,
    sentences: {
      total: totalSentences,
      parsed: parsedSentences,
      verified: verifiedSentences,
      parse_rate: totalSentences > 0 ? Number((parsedSentences / totalSentences).toFixed(4)) : 0,
      verify_rate: totalSentences > 0 ? Number((verifiedSentences / totalSentences).toFixed(4)) : 0,
    },
    invalidFaultyStep,
    diagnostics: {
      multiSentenceLineProofs,
      startsWithHeadingProofs,
      headingCounts,
      unexpectedTokenFreq,
    },
  };
}

function printTable(refCheck, elabMode, summary) {
  console.log("=== Distill Sealed Held-Out Test Suite ===");
  console.log(
    `ReferenceProofs.lean : ${refCheck.ok ? "PASS" : "FAIL"} (${refCheck.theoremCount} theorems, 0 details emitted)`
  );
  if (!refCheck.ok) {
    console.log(
      `  compileOk=${refCheck.compileOk} hasWarnings=${refCheck.hasWarnings} hasSorry=${refCheck.hasSorry} missingRefCount=${refCheck.missingRefCount}`
    );
  }
  console.log(
    `Elaborator           : ${elabMode === "not_implemented" ? "NOT_IMPLEMENTED" : "configured"}`
  );
  console.log("");

  const header = [
    "Category".padEnd(23),
    "Total".padStart(5),
    "PASS".padStart(6),
    "PARSE".padStart(7),
    "MATH".padStart(6),
    "FALSE_ACC".padStart(10),
    "NOT_IMPL".padStart(9),
  ].join(" | ");
  console.log(header);
  console.log("-".repeat(header.length));

  for (const [cat, c] of Object.entries(summary.byCategory)) {
    console.log(
      [
        cat.padEnd(23),
        String(c.total).padStart(5),
        String(c.PASS).padStart(6),
        String(c.FAIL_PARSE).padStart(7),
        String(c.FAIL_MATH).padStart(6),
        String(c.FALSE_ACCEPT).padStart(10),
        String(c.NOT_IMPLEMENTED).padStart(9),
      ].join(" | ")
    );
  }
  console.log("-".repeat(header.length));
  const t = summary.totals;
  console.log(
    [
      "TOTAL".padEnd(23),
      String(t.total).padStart(5),
      String(t.PASS).padStart(6),
      String(t.FAIL_PARSE).padStart(7),
      String(t.FAIL_MATH).padStart(6),
      String(t.FALSE_ACCEPT).padStart(10),
      String(t.NOT_IMPLEMENTED).padStart(9),
    ].join(" | ")
  );
  if (summary.sentences && summary.sentences.total > 0) {
    const s = summary.sentences;
    const pPct = (s.parse_rate * 100).toFixed(1);
    const vPct = (s.verify_rate * 100).toFixed(1);
    console.log("");
    console.log(
      `Per-sentence metrics       : parsed=${s.parsed}/${s.total} (${pPct}%) | verified=${s.verified}/${s.total} (${vPct}%)`
    );
  }
  if (summary.invalidFaultyStep && summary.invalidFaultyStep.total > 0) {
    const f = summary.invalidFaultyStep;
    console.log(
      `Invalid faulty-step check  : true_reject_at_faulty=${f.true_reject_at_faulty}/${f.total} (math=${f.true_reject_at_faulty_math}) | false_reject_valid_step=${f.false_reject_valid_step} | after_faulty=${f.after_faulty_step} | false_accept=${f.false_accept}`
    );
  }
  if (summary.firstFailureBySentenceIdx) {
    const ff = summary.firstFailureBySentenceIdx;
    console.log(
      `First-failure by sent idx  : sent_0=${ff.sent_0} | sent_1=${ff.sent_1} | sent_2=${ff.sent_2} | sent_3+=${ff.sent_3_plus} | end_unsolved=${ff.end_unsolved_goals} | header_or_stmt=${ff.header_or_stmt} | none=${ff.none}`
    );
  }
  const s0Entries = Object.entries(summary.sent0FailureKindTotals || {}).sort((a, b) => b[1] - a[1]);
  console.log("Sent-0 failure kinds (counts only):");
  for (const [k, cnt] of s0Entries) {
    console.log(`  ${String(cnt).padStart(3)}  ${k}`);
  }
  const sh = summary.stmtShapeTotals || {};
  console.log(
    `Normalized statement shapes : bare_example=${sh.bare_example || 0} | named_hyp_binders=${sh.named_hyp_binders || 0} | arrow_style_hyps=${sh.arrow_style_hyps || 0} | auto_bound_implicits=${sh.auto_bound_implicits || 0} (named_only=${sh.combo_named_only || 0}, arrow_only=${sh.combo_arrow_only || 0}, both=${sh.combo_both_named_and_arrow || 0}, neither=${sh.combo_neither_hyp || 0})`
  );
    if (summary.parsedUnverifiedKinds && Object.keys(summary.parsedUnverifiedKinds).length > 0) {
    const sortedKinds = Object.entries(summary.parsedUnverifiedKinds).sort((a, b) => b[1] - a[1]);
    console.log("Parsed-but-unverified failure kinds (with recovery):");
    for (const [kind, cnt] of sortedKinds) {
      console.log(`  ${String(cnt).padStart(3)}  ${kind}`);
    }
  }
  if (summary.diagnostics) {
    const d = summary.diagnostics;
    console.log(`Multi-sentence line proofs : ${d.multiSentenceLineProofs} / ${summary.totals.total}`);
    console.log(
      `Starts with heading word   : ${d.startsWithHeadingProofs} / ${summary.totals.total} (${JSON.stringify(d.headingCounts)})`
    );
    const sortedToks = Object.entries(d.unexpectedTokenFreq).sort((a, b) => b[1] - a[1]);
    console.log("First-failure 'unexpected token' frequency table:");
    for (const [tok, cnt] of sortedToks) {
      console.log(`  ${String(cnt).padStart(3)}  ${tok}`);
    }
  }
}

function main() {
  const opts = parseArgs(process.argv);
  const casesData = JSON.parse(fs.readFileSync(CASES_PATH, "utf8"));
  const refCheck = checkReferenceProofs(casesData);
  const allCases = flattenCases(casesData);

  let elabInfo;
  let outcomes;

  if (opts.checkRefsOnly) {
    elabInfo = { mode: "not_implemented" };
    outcomes = allCases.map((tc) => ({
      category: tc.category,
      outcome: "NOT_IMPLEMENTED",
    }));
  } else {
    elabInfo = detectElaborator(opts.cmd);
    if (elabInfo.mode === "not_implemented") {
      outcomes = allCases.map((tc) => ({
        category: tc.category,
        outcome: "NOT_IMPLEMENTED",
      }));
    } else {
      outcomes = allCases.map((tc) => {
        const r = runElaboratorOnCase(elabInfo.command, tc);
        return { category: tc.category, ...r };
      });
    }
  }

  const summary = summarizeResults(outcomes);

  if (opts.json) {
    console.log(
      JSON.stringify(
        {
          reference_proofs: refCheck.ok ? "PASS" : "FAIL",
          theorem_count: refCheck.theoremCount,
          summary,
        },
        null,
        2
      )
    );
  } else {
    printTable(refCheck, elabInfo.mode, summary);
  }

  if (!refCheck.ok || summary.totals.FALSE_ACCEPT > 0) {
    process.exit(1);
  }
}

main();
