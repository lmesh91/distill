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
assert "        if: github.base_ref == 'dev'\n" in workflows["review"] and "edited" in workflows["review"], "a pull request that gets the target dev has to be looked at"
contexts = json.loads((ROOT / ".github/branch-rules/dev.json").read_text())["required_status_checks"]["contexts"]
assert sorted(contexts) == ["AI review", "CI passed"], "dev needs both"
print("CI waits for every job.")
