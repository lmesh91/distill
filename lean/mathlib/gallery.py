#!/usr/bin/env python3
"""Writes the proofs of `DistillMathlib/Gallery.lean` in English to `docs/mathlib/gallery.md`.

    lake build survey && python3 gallery.py
"""
import json
import os
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
SOURCE = HERE / "DistillMathlib/Gallery.lean"
RESULT = HERE / ".lake/gallery.json"

path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=HERE, capture_output=True, text=True, check=True)
subprocess.run([HERE / ".lake/build/bin/survey", HERE, "DistillMathlib.Gallery", RESULT],
               env=os.environ | {"LEAN_PATH": path.stdout.strip()}, check=True)
found = json.loads(RESULT.read_text())
if found["errors"]:
    raise SystemExit("\n".join(found["errors"]))
proofs = {p["declName"].removeprefix("Gallery."): p for p in found["proofs"]}
explained = sum(p["unexplained"] == 0 for p in proofs.values())
out = ["# A gallery of ordinary proofs", "",
       "Written by `lean/mathlib/gallery.py` from `DistillMathlib/Gallery.lean`; do not edit. The Lean is what a",
       f"person wrote, and the English is what Distill makes of it. {explained} of {len(proofs)} are explained in full.", ""]
for part in re.split(r"\n(?=theorem |/-! ## )", SOURCE.read_text().split("open Set Function\n")[1].split("\nend Gallery")[0]):
    if title := re.match(r"\s*/-! (## .*?) -/", part):
        out += [title[1], ""]
    elif name := re.match(r"theorem (\S+)", part):
        out += [f"### {name[1]}", "", "```lean", part.strip(), "```", "", "```text",
                proofs[name[1]]["english"].strip(), "```", ""]
(HERE / "../../docs/mathlib/gallery.md").write_text("\n".join(out))
print(f"{explained} of {len(proofs)} explained")
