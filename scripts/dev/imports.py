#!/usr/bin/env python3
"""How Distill's modules depend on each other, after a build: the longest chain of imports, which decides how long a build takes
with many cores, and the imports that a file has without naming anything from them. Those can still be needed, for notation or for
what they register, so try a file without one before removing it."""

import functools
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent.parent / "lean"
BUILT = LEAN / ".lake/build/lib/lean"


def name_of(path: Path) -> str:
    return ".".join(path.relative_to(LEAN).with_suffix("").parts)


files = [*LEAN.glob("Distill/**/*.lean"), LEAN / "Distill.lean"]
imports = {name_of(f): re.findall(r"^import (Distill[\w.]*)", f.read_text(), re.MULTILINE) for f in files}


def named(module: str) -> set[str]:
    """The modules of what a file mentions."""
    index = json.loads((BUILT / (module.replace(".", "/") + ".ilean")).read_text())
    constants = [json.loads(key).get("c") for key in index["references"]]
    return {c["m"] for c in constants if c and c["m"] in imports and c["m"] != module}


@functools.cache
def chain(module: str) -> list[str]:
    return [module, *max((chain(m) for m in imports[module]), key=len, default=[])]


longest = max(map(chain, imports), key=len)
print(f"{len(imports)} modules, and the longest chain has {len(longest)}:")
print("  " + " <- ".join(m.removeprefix("Distill.") for m in reversed(longest)))
print("Imports of which nothing is named:")
for module in sorted(imports):
    # A file that only collects others names nothing.
    if unused := [m for m in imports[module] if m not in named(module)]:
        if named(module):
            print(f"  {module}: {', '.join(unused)}")
