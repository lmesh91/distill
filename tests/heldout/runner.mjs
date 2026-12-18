#!/usr/bin/env node
/**
 * Independent Held-Out Test Runner for Distill
 *
 * Usage:
 *   node tests/heldout/runner.mjs
 *   node tests/heldout/runner.mjs --cmd "<elaborator command>"
 *   DISTILL_HELDOUT_ELAB="<elaborator command>" node tests/heldout/runner.mjs
 *   node tests/heldout/runner.mjs --json
 *
 * Elaborator protocol (when --cmd or DISTILL_HELDOUT_ELAB is provided):
 *   The runner pipes a single JSON object to the command's stdin:
 *     {
 *       "id": "...",
 *       "category": "valid_theorems" | "invalid_pairs:valid" | "invalid_pairs:invalid" | "multi_style",
 *       "expect_valid": true | false,
 *       "lean_statement": "...",
 *       "english_statement": "...",
 *       "english_proof": "..."
 *     }
 *   The command may output either:
 *     1) JSON on stdout: { "status": "PASS"|"FAIL_PARSE"|"FAIL_MATH", "diagnostics"?: string, "has_sorry"?: boolean }
 *     2) Plain text / Lean diagnostics with exit code 0 (accepted) or non-zero (rejected).
 *
 * Outcome classification:
 *   - PASS            : Valid proof elaborated & kernel-verified with 0 sorry.
 *   - FAIL_PARSE      : Rejected at English syntax / parse stage.
 *   - FAIL_MATH       : Parsed as English, rejected by Lean elaboration / typechecking / unsolved goals.
 *   - FALSE_ACCEPT    : Invalid mathematical proof was accepted by the elaborator (hard failure).
 *   - NOT_IMPLEMENTED : No English elaborator configured or detected yet.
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
        "Usage: node tests/heldout/runner.mjs [--cmd <command>] [--json] [--check-refs-only]"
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

  // 1. Static sorry check (ignoring line comments / docstrings)
  const stripped = refSource
    .replace(/\/-[\s\S]*?-\//g, "")
    .replace(/--.*$/gm, "");
  const hasStaticSorry = /\bsorry\b/.test(stripped);

  // 2. Verify every lean_ref in cases.json exists in ReferenceProofs.lean
  const declaredTheorems = new Set();
  for (const m of stripped.matchAll(/\btheorem\s+([A-Za-z0-9_']+)\b/g)) {
    declaredTheorems.add(m[1]);
  }

  const missingRefs = [];
  for (const item of casesData.valid_theorems) {
    if (!declaredTheorems.has(item.lean_ref)) {
      missingRefs.push(`valid_theorems:${item.id} -> ${item.lean_ref}`);
    }
  }
  for (const pair of casesData.invalid_pairs) {
    if (!declaredTheorems.has(pair.valid.lean_ref)) {
      missingRefs.push(`invalid_pairs:${pair.id}.valid -> ${pair.valid.lean_ref}`);
    }
  }
  for (const group of casesData.multi_style) {
    for (const style of group.styles) {
      if (!declaredTheorems.has(style.lean_ref)) {
        missingRefs.push(`multi_style:${group.id}/${style.style_id} -> ${style.lean_ref}`);
      }
    }
  }

  // 3. Run `lake env lean ../tests/heldout/ReferenceProofs.lean`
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
    missingRefs.length === 0;

  return {
    ok,
    exitCode: res.status,
    error: res.error ? res.error.message : null,
    hasStaticSorry,
    hasSorryWarning,
    hasWarnings,
    missingRefs,
    theoremCount: declaredTheorems.size,
    output: combined,
  };
}

function detectElaborator(explicitCmd) {
  if (explicitCmd) {
    return { mode: "command", command: explicitCmd, source: "configured" };
  }

  // Check for a `distill-elab` binary in common locations or PATH
  const candidateBins = [
    path.join(LEAN_DIR, ".lake", "build", "bin", "distill-elab"),
    path.join(REPO_ROOT, "distill-elab"),
  ];
  for (const binPath of candidateBins) {
    if (fs.existsSync(binPath)) {
      return { mode: "command", command: binPath, source: binPath };
    }
  }

  const whichRes = spawnSync("which", ["distill-elab"], {
    env: buildEnv(),
    encoding: "utf8",
  });
  if (whichRes.status === 0 && whichRes.stdout.trim()) {
    const resolved = whichRes.stdout.trim();
    return { mode: "command", command: resolved, source: resolved };
  }

  // Check if lean/Distill/English.lean exists (present but needs a CLI wrapper / --cmd)
  const englishLeanPath = path.join(LEAN_DIR, "Distill", "English.lean");
  if (fs.existsSync(englishLeanPath)) {
    return {
      mode: "not_implemented",
      reason: `Found ${path.relative(REPO_ROOT, englishLeanPath)}, but no elaborator CLI was configured. Pass --cmd "<command>" or set DISTILL_HELDOUT_ELAB.`,
    };
  }

  return {
    mode: "not_implemented",
    reason:
      "No English elaborator found (neither lean/Distill/English.lean nor distill-elab exists, and --cmd / DISTILL_HELDOUT_ELAB is unset).",
  };
}

function classifyOutput(expectValid, exitCode, stdout, stderr) {
  const combined = `${stdout || ""}\n${stderr || ""}`.trim();

  // Try structured JSON protocol first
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
      return {
        outcome: expectValid ? "PASS" : "FALSE_ACCEPT",
        detail: parsed.diagnostics || "",
      };
    }
    if (raw === "PASS" && containsSorry) {
      return {
        outcome: "FAIL_MATH",
        detail: "Elaborator returned PASS but proof contains sorry.",
      };
    }
    if (raw === "FAIL_PARSE" || raw === "FAIL_MATH") {
      return {
        outcome: raw,
        detail: parsed.diagnostics || "",
      };
    }
  }

  // Fallback to exit code + diagnostic heuristics
  if (exitCode === 0 && !containsSorry) {
    return {
      outcome: expectValid ? "PASS" : "FALSE_ACCEPT",
      detail: combined.slice(0, 200),
    };
  }

  if (containsSorry) {
    return {
      outcome: "FAIL_MATH",
      detail: "Output contains sorry.",
    };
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
  return {
    outcome: isParseError ? "FAIL_PARSE" : "FAIL_MATH",
    detail: combined.split("\n").slice(0, 3).join(" | ").slice(0, 240),
  };
}

function flattenCases(casesData) {
  const flat = [];

  for (const item of casesData.valid_theorems) {
    flat.push({
      id: item.id,
      category: "valid_theorems",
      expect_valid: true,
      lean_ref: item.lean_ref,
      lean_statement: item.lean_statement,
      english_statement: item.english_statement,
      english_proof: item.english_proof,
    });
  }

  for (const pair of casesData.invalid_pairs) {
    flat.push({
      id: `${pair.id}::valid`,
      pair_id: pair.id,
      category: "invalid_pairs:valid",
      expect_valid: true,
      lean_ref: pair.valid.lean_ref,
      lean_statement: pair.valid.lean_statement,
      english_statement: pair.valid.english_statement,
      english_proof: pair.valid.english_proof,
    });
    flat.push({
      id: `${pair.id}::invalid`,
      pair_id: pair.id,
      category: "invalid_pairs:invalid",
      expect_valid: false,
      lean_ref: null,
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
        lean_ref: style.lean_ref,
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
    return {
      outcome: "FAIL_PARSE",
      detail: `Elaborator invocation failed: ${res.error.message}`,
    };
  }

  return classifyOutput(
    testCase.expect_valid,
    res.status,
    res.stdout || "",
    res.stderr || ""
  );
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

  return { byCategory, totals };
}

function printTable(refCheck, elabInfo, summary, results) {
  console.log("=== Distill Held-Out Test Suite ===");
  console.log(
    `ReferenceProofs.lean : ${refCheck.ok ? "PASS" : "FAIL"} (${refCheck.theoremCount} theorems verified, 0 errors, 0 warnings, 0 sorry)`
  );
  if (!refCheck.ok) {
    if (refCheck.error) console.log(`  Spawn error: ${refCheck.error}`);
    if (refCheck.hasStaticSorry || refCheck.hasSorryWarning) {
      console.log("  Error: ReferenceProofs.lean contains sorry.");
    }
    if (refCheck.hasWarnings) {
      console.log("  Error: ReferenceProofs.lean emitted warnings.");
    }
    if (refCheck.missingRefs.length > 0) {
      console.log(`  Missing lean_ref entries: ${refCheck.missingRefs.join(", ")}`);
    }
    if (refCheck.output) {
      console.log("  Lean output:\n" + refCheck.output);
    }
  }

  if (elabInfo.mode === "not_implemented") {
    console.log(`English Elaborator   : NOT_IMPLEMENTED`);
    console.log(`  Note: ${elabInfo.reason}`);
  } else {
    console.log(`English Elaborator   : ${elabInfo.command}`);
  }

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

  const falseAccepts = results.filter((r) => r.outcome === "FALSE_ACCEPT");
  if (falseAccepts.length > 0) {
    console.log("\nCRITICAL — FALSE_ACCEPT on invalid mathematical proofs:");
    for (const fa of falseAccepts) {
      console.log(`  - ${fa.id}: ${fa.detail || "(accepted invalid proof)"}`);
    }
  }
}

function main() {
  const opts = parseArgs(process.argv);
  const casesData = JSON.parse(fs.readFileSync(CASES_PATH, "utf8"));
  const refCheck = checkReferenceProofs(casesData);
  const allCases = flattenCases(casesData);

  let elabInfo;
  let results;

  if (opts.checkRefsOnly) {
    elabInfo = { mode: "not_implemented", reason: "Skipped (--check-refs-only)." };
    results = allCases.map((tc) => ({
      id: tc.id,
      category: tc.category,
      expect_valid: tc.expect_valid,
      outcome: "NOT_IMPLEMENTED",
      detail: "",
    }));
  } else {
    elabInfo = detectElaborator(opts.cmd);
    if (elabInfo.mode === "not_implemented") {
      results = allCases.map((tc) => ({
        id: tc.id,
        category: tc.category,
        expect_valid: tc.expect_valid,
        outcome: "NOT_IMPLEMENTED",
        detail: "",
      }));
    } else {
      results = allCases.map((tc) => {
        const res = runElaboratorOnCase(elabInfo.command, tc);
        return {
          id: tc.id,
          category: tc.category,
          expect_valid: tc.expect_valid,
          outcome: res.outcome,
          detail: res.detail,
        };
      });
    }
  }

  const summary = summarizeResults(results);

  if (opts.json) {
    console.log(
      JSON.stringify(
        {
          reference_proofs: refCheck,
          elaborator: elabInfo,
          summary,
          results,
        },
        null,
        2
      )
    );
  } else {
    printTable(refCheck, elabInfo, summary, results);
  }

  if (!refCheck.ok || summary.totals.FALSE_ACCEPT > 0) {
    process.exit(1);
  }
}

main();
