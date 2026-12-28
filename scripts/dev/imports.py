#!/usr/bin/env python3
"""How Distill's modules depend on each other, after a build: the longest chain of imports, which decides how long a build takes
with many cores, the modules whose edits cost the most, and the imports that a file has without naming anything from them. Those can still be needed, for notation or for
what they register, so try a file without one before removing it. `--check` only sees that `import Distill` brings every module,
and needs no build."""

import functools
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent.parent / "lean"
BUILT = LEAN / ".lake/build/lib/lean"


def name_of(path: Path) -> str:
    return ".".join(path.relative_to(LEAN).with_suffix("").parts)


# These are imported by their own names.
apart = {LEAN / "Distill/Course.lean", LEAN / "Distill/Definitions/Sets.lean", LEAN / "Distill/Translation/Programs.lean"}
files = [f for f in [*LEAN.glob("Distill/**/*.lean"), LEAN / "Distill.lean"] if f not in apart]
imports = {name_of(f): re.findall(r"^import (Distill[\w.]*)", f.read_text(), re.MULTILINE) for f in files}


def named(module: str) -> set[str]:
    """The modules of what a file mentions."""
    index = json.loads((BUILT / (module.replace(".", "/") + ".ilean")).read_text())
    constants = [json.loads(key).get("c") for key in index["references"]]
    return {c["m"] for c in constants if c and c["m"] in imports and c["m"] != module}


@functools.cache
def chain(module: str) -> list[str]:
    return [module, *max((chain(m) for m in imports[module]), key=len, default=[])]


@functools.cache
def needs(module: str) -> frozenset[str]:
    return frozenset([module]).union(*(needs(m) for m in imports[module]))


# A file that nothing imports still builds, but its sentences and what it registers are gone.
for root, below in [("Distill", "Distill"), ("Distill.English", "Distill.English.")]:
    if lost := sorted(m for m in imports.keys() - needs(root) if m.startswith(below)):
        sys.exit(f"`import {root}` does not bring these modules: {', '.join(lost)}")
if "--check" in sys.argv:
    print(f"`import Distill` brings all {len(imports)} modules.")
    sys.exit()

longest = max(map(chain, imports), key=len)
print(f"{len(imports)} modules, and the longest chain has {len(longest)}:")
print("  " + " <- ".join(m.removeprefix("Distill.") for m in reversed(longest)))

# An edit builds everything again that depends on the module, so a file that is edited often should have little above it.
history = subprocess.run(["git", "log", "-150", "--name-only", "--format=", "--", "Distill"], cwd=LEAN, capture_output=True, text=True, check=True)
edits = Counter(name_of(LEAN.parent / f) for f in history.stdout.split("\n") if f.endswith(".lean") and (LEAN.parent / f).exists())
dependents = {m: sum(m in needs(other) for other in imports) for m in imports}
total = sum(edits[m] * dependents[m] for m in imports)
print(f"The last 150 commits built {total} modules again, or {total / max(1, sum(edits.values())):.0f} for each file edited. Most of it for:")
print("  edits  dependents  module")
for module in sorted(imports, key=lambda m: -edits[m] * dependents[m])[:10]:
    print(f"  {edits[module]:5}  {dependents[module]:10}  {module}")
print("Imports of which nothing is named:")
for module in sorted(imports):
    # A file that only collects others names nothing.
    if unused := [m for m in imports[module] if m not in named(module)]:
        if named(module):
            print(f"  {module}: {', '.join(unused)}")
