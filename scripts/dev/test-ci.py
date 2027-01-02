#!/usr/bin/env python3
"""Whether "CI passed" waits for every job of ci.yaml, and whether the rules of `dev` ask for checks that there are."""

import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[2]
workflows = {name: (ROOT / f".github/workflows/{name}.yaml").read_text() for name in ("ci", "review")}
jobs = re.findall(r"^  ([\w-]+):$", workflows["ci"].split("\njobs:\n")[1], re.MULTILINE)
needs = re.search(r"^    needs: \[(.*)\]$", workflows["ci"], re.MULTILINE)
assert needs and set(needs[1].split(", ")) == set(jobs) - {"ci-passed"}, f"ci-passed does not wait for all of {jobs}"
assert "\n    name: CI passed\n" in workflows["ci"], "the rules of dev ask for this name"
assert re.search(r"^  ci-passed:\n(    .*\n)*?    if: always\(\)$", workflows["ci"], re.MULTILINE), "a job that was skipped counts as passed"
# The result stays with the commit. So only a run that has looked at the review may have the name that dev asks for.
assert "\n    name: ${{ github.base_ref == 'dev' && 'AI review' || 'AI review (only for dev)' }}\n" in workflows["review"], "a run for main could count for dev"
assert "\n    name: ${{ github.base_ref == 'dev' && 'Codex review' || 'Codex review (only for dev)' }}\n" in workflows["review"], "a run for main could count for dev"
assert workflows["review"].count("        if: github.base_ref == 'dev'\n") == 2, "the name and the look go together"
assert "python3 scripts/dev/review.py check FETCH_HEAD\n" in workflows["review"] and "python3 scripts/dev/review.py codex FETCH_HEAD <" in workflows["review"], "the looks"
assert re.search(r"^    types: \[.*\bedited\b.*\]$", workflows["review"], re.MULTILINE), "a pull request that gets the target dev has to be looked at"
# GitHub keeps one result for each event, and a merge needs both to be green.
assert len(re.findall(r"^  (\w+):$", workflows["review"].split("\non:\n")[1].split("\npermissions:")[0].split("\nconcurrency:")[0], re.MULTILINE)) == 1, "a second event leaves an old result beside the new one"
# No other job, in any workflow, may have a name that dev asks for, and none may pass although it has failed.
every = {path.name: path.read_text() for path in sorted((ROOT / ".github/workflows").glob("*.y*ml"))}
for required in ("AI review", "CI passed", "Codex review"):
    uses = [name for name, text in every.items() for line in re.findall(r"^    name: (.*)$", text, re.MULTILINE) if re.search(rf"{required}(?! \()", line)]
    assert len(uses) == 1, f"{required!r} is the name of {len(uses)} jobs: {uses}"
for name in ("ci.yaml", "review.yaml"):
    assert "continue-on-error" not in every[name], f"{name}: a check that fails has to fail"
assert "[[ \"$result\" = success ]] || exit 1; done\n" in workflows["ci"], "ci-passed ends with the first job that has not passed"
contexts = json.loads((ROOT / ".github/branch-rules/dev.json").read_text())["required_status_checks"]["contexts"]
assert sorted(contexts) == ["AI review", "CI passed", "Codex review"], "dev needs all three"
rules = json.loads((ROOT / ".github/branch-rules/dev.json").read_text())
assert rules["required_conversation_resolution"] is True, "what Codex finds after the check was green blocks a merge as an open thread"
print("CI waits for every job.")
