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
    flat.push({
      id: `${pair.id}::invalid`,
      category: "invalid_pairs:invalid",
      expect_valid: false,
      lean_statement: pair.invalid.lean_statement,
      english_statement: pair.invalid.english_statement,
      english_proof: pair.invalid.english_proof,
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
  try {
    const parsed = JSON.parse((res.stdout || "").trim());
    if (parsed && typeof parsed.first_error_phase === "string") {
      phase = parsed.first_error_phase;
    }
  } catch {
    phase = outcome === "PASS" ? "none" : "file_header";
  }
  return { outcome, phase };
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
  for (const r of results) {
    const ph = r.phase || "none";
    phases[ph] = (phases[ph] || 0) + 1;
  }
  return { byCategory, totals, phases };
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
  if (summary.phases) {
    const p = summary.phases;
    console.log("");
    console.log(
      `First-failure phase counts : file_header=${p.file_header} | statement=${p.statement} | first_proof_line=${p.first_proof_line} | later_line=${p.later_line} | none=${p.none}`
    );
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
        return { category: tc.category, outcome: r.outcome, phase: r.phase };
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
