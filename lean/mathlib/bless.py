#!/usr/bin/env python3
"""Write what Distill says now into the tests, to be reviewed in the diff.

    python3 bless.py DistillMathlibTests/Methods.lean

Every `explain … in` gets a `#guard_msgs in` with its English above it. A test that fails for another
reason than its wording is reported and left as it is.
"""
import json
import pathlib
import re
import subprocess
import sys

TESTS = sorted(pathlib.Path(__file__).resolve().parent.glob("DistillMathlibTests/*.lean"))
wanted = {pathlib.Path(name).name for name in sys.argv[1:]}
if unknown := wanted - {path.name for path in TESTS}:
    sys.exit(f"There is no {', '.join(sorted(unknown))} in DistillMathlibTests.")

for path in TESTS:
    if path.name not in wanted:
        continue
    original = source = path.read_text()
    # Without the old expectations, so that Lean reports every message.
    source = re.sub(r"(?:/-- info:(?:(?!-/).)*-/\n)?#guard_msgs(?: \([^)]*\))? in\n(?=explain)", "", source, flags=re.S)
    path.write_text(source)
    run = subprocess.run(["lake", "env", "lean", "--json", path], capture_output=True, text=True)
    messages = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
    if not any(m["severity"] == "information" for m in messages):
        path.write_text(original)
        sys.exit(f"{path} says nothing, so it is left as it was: {run.stdout[:300]}")
    lines = source.split("\n")
    starts = [i for i, line in enumerate(lines) if line.startswith("explain")]
    for m in messages:
        if m["severity"] == "error":
            print(f"{path}:{m['pos']['line']}: {m['data'][:300]}")
    for start, end in reversed(list(zip(starts, starts[1:] + [len(lines)]))):
        said = [m["data"] for m in messages if m["severity"] == "information" and start < m["pos"]["line"] <= end]
        if len(said) == 1:
            lines[start:start] = f"/-- info: {said[0].rstrip()} -/\n#guard_msgs (info, drop warning) in".split("\n")
    path.write_text("\n".join(lines))
