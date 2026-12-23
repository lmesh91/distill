#!/usr/bin/env python3
"""Writes the proofs of `DistillMathlib/Gallery.lean` and `DistillMathlib/Gallery/` in English to
`docs/mathlib/gallery.md`.

    lake build survey && python3 gallery.py
"""
import json
import os
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
RESULT = HERE / ".lake/gallery.json"
FILES = ["Gallery"] + [f"Gallery/{part}" for part in ("Numbers", "Sets", "Analysis", "Algebra", "Topology", "Courses")]

path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=HERE, capture_output=True, text=True, check=True)


def proofs_in(file):
    """The proofs of one file by name, as the survey reports them."""
    module = "DistillMathlib." + file.replace("/", ".")
    subprocess.run([HERE / ".lake/build/bin/survey", HERE, module, RESULT],
                   env=os.environ | {"LEAN_PATH": path.stdout.strip()}, check=True)
    found = json.loads(RESULT.read_text())
    if found["errors"]:
        raise SystemExit("\n".join(found["errors"]))
    return {p["declName"].removeprefix("Gallery."): p for p in found["proofs"]}


body, explained, total = [], 0, 0
for file in FILES:
    proofs = proofs_in(file)
    explained += sum(p["unexplained"] == 0 for p in proofs.values())
    total += len(proofs)
    source = (HERE / f"DistillMathlib/{file}.lean").read_text()
    for part in re.split(r"\n(?=theorem |/-! ## |end\b|section\b)", source):
        if title := re.match(r"/-! (## .*?) -/", part):
            body += [title[1], ""]
        elif name := re.match(r"theorem (\S+)", part):
            body += [f"### {name[1]}", "", "```lean", part.strip(), "```", "", proofs[name[1]]["shown"].strip(), ""]
out = ["# A gallery of ordinary proofs", "",
       "Written by `lean/mathlib/gallery.py` from `DistillMathlib/Gallery.lean` and `DistillMathlib/Gallery/`;",
       "do not edit. The Lean is what a person wrote, and the English is what Distill shows for it.",
       f"{explained} of {total} are explained in full.", ""]
(HERE / "../../docs/mathlib/gallery.md").write_text("\n".join(out + body))
print(f"{explained} of {total} explained")
