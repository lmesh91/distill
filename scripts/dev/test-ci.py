#!/usr/bin/env python3
"""Whether "CI passed" waits for every job of ci.yaml, and whether the rules of `dev` ask for checks that there are."""

import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[2]
workflows = {name: (ROOT / f".github/workflows/{name}.yaml").read_text() for name in ("ci", "review")}
jobs = re.findall(r"^  ([a-z-]+):$", workflows["ci"].split("\njobs:\n")[1], re.MULTILINE)
needs = re.search(r"^    needs: \[(.*)\]$", workflows["ci"], re.MULTILINE)
assert needs and set(needs[1].split(", ")) == set(jobs) - {"ci-passed"}, f"ci-passed does not wait for all of {jobs}"
names = re.findall(r"^    name: (.*)$", "\n".join(workflows.values()), re.MULTILINE)
for check in json.loads((ROOT / ".github/branch-rules/dev.json").read_text())["required_status_checks"]["contexts"]:
    assert check in names, f"no job has the name {check!r}, so nothing could be merged"
print("CI waits for every job.")
