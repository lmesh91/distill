#!/usr/bin/env python3
"""Surveys how much of Mathlib Distill explains. From lean/mathlib/:

    lake build survey
    python3 survey.py run [-j 2] [--redo] [--limit 500] [Data/Set Order ...]
    python3 survey.py report            # writes docs/mathlib/coverage.md

Every file runs in a process of its own (DistillMathlib/Survey.lean), so a crash, a panic or a loop
is recorded and only loses that file. Results are kept in .lake/survey/, and `run` continues where
it stopped.
"""

import argparse
import collections
import json
import os
import pathlib
import random
import re
import subprocess
import threading
import time
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
MATHLIB = HERE / ".lake/packages/mathlib"
RESULTS = HERE / ".lake/survey"
REPORT = HERE / "../../docs/mathlib/coverage.md"
AREAS = ["Data/Set", "Order", "Logic", "Data/Nat", "Algebra/Group", "Topology", "Analysis", "LinearAlgebra"]
TIMEOUT = 600
# In GB. One file can take this much, and running out of memory ends more than the survey.
MEMORY = 4
CGROUPS = pathlib.Path("/sys/fs/cgroup")


def modules(area):
    base = MATHLIB / "Mathlib" / area
    files = sorted(base.rglob("*.lean")) + [f for f in [base.with_suffix(".lean")] if f.exists()]
    return [".".join(f.relative_to(MATHLIB).with_suffix("").parts) for f in files]


def available_memory():
    """What is left in GB, of the machine and of every limit that this process is under."""
    def fields(path):
        return {k.rstrip(":"): v for k, v, *_ in (l.split() for l in path.read_text().splitlines())}
    left = [int(fields(pathlib.Path("/proc/meminfo"))["MemAvailable"]) * 1024]
    # The group that this process is in, and the ones around it. In a container, the first one that can be seen is not the first one that there is.
    own = str(os.getpid())


    def has_us(procs: pathlib.Path) -> bool:
        try:
            return own in procs.read_text().split()
        except OSError:  # It belongs to somebody else, or has just ended.
            return False

    groups = next((p.parent for p in CGROUPS.rglob("cgroup.procs") if has_us(p)), CGROUPS)
    for group in [groups, *groups.parents]:
        limit = group / "memory.max"
        if limit.exists() and (most := limit.read_text().strip()) != "max":
            # The kernel takes the files that it caches back when memory is needed.
            stat = fields(group / "memory.stat")
            cached = int(stat["inactive_file"]) + int(stat["active_file"])
            left.append(int(most) - int((group / "memory.current").read_text()) + cached)
    return min(left) / 2**30


starting = threading.Lock()


def wait_for_memory():
    """One file at a time, so that the last one has grown before the next one looks."""
    with starting:
        while available_memory() < MEMORY:
            time.sleep(1)
        time.sleep(1)


def survey(module, env):
    wait_for_memory()
    out = RESULTS / f"{module}.json"
    command = [HERE / ".lake/build/bin/survey", MATHLIB, module, out]
    try:
        run = subprocess.run(command, env=env, capture_output=True, text=True, errors="replace", timeout=TIMEOUT)
        failure = f"exit code {run.returncode}: {run.stderr[-500:]}" if run.returncode else None
        panics = [line for line in run.stderr.splitlines() if "PANIC" in line]
    except subprocess.TimeoutExpired:
        failure, panics = f"no result after {TIMEOUT} s", []
    # A file that failed must not keep the result of an earlier run.
    result = {"module": module} if failure else json.loads(out.read_text())
    out.write_text(json.dumps(result | {"failure": failure, "panics": panics}, ensure_ascii=False))
    return module, failure, panics


def run(areas, jobs, redo, limit=None):
    RESULTS.mkdir(parents=True, exist_ok=True)
    path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=HERE, capture_output=True, text=True, check=True)
    env = os.environ | {"LEAN_PATH": path.stdout.strip()}
    todo = [m for a in areas for m in modules(a) if redo or not (RESULTS / f"{m}.json").exists()]
    # In no order, so that a part of the survey says something about all of it. It is the same every time.
    random.Random(0).shuffle(todo)
    todo = todo[:limit]
    with ThreadPoolExecutor(jobs) as pool:
        for i, (module, failure, panics) in enumerate(pool.map(lambda m: survey(m, env), todo), 1):
            if failure or panics or i % 100 == 0:
                print(f"[{i}/{len(todo)}] {module}: {failure or panics or 'ok'}", flush=True)


def percent(part, whole):
    return f"{100 * part / whole:.1f}%" if whole else "–"


def summary(files):
    proofs = [p for f in files for p in f.get("proofs", [])]
    written = [p for p in proofs if not p["generated"]]
    explained = [p for p in written if p["unexplained"] == 0]
    return {
        "files": len(files),
        "definitions": sum(f.get("definitions", 0) for f in files),
        "written": len(written),
        "explained": len(explained),
        "named": sum(not p["citesUnnamed"] for p in explained),
        "generated": len(proofs) - len(written),
    }


def row(name, s):
    return (
        f"| {name} | {s['files']} | {s['definitions']} | {s['written']} | {s['explained']} "
        f"({percent(s['explained'], s['written'])}) | {s['named']} ({percent(s['named'], s['written'])}) |"
    )


HEADER = [
    "| {} | Files | Definitions | Proofs | Fully explained | …and every theorem has an English name |",
    "| --- | ---: | ---: | ---: | ---: | ---: |",
]


def cell(text):
    return re.sub(r"\s+", " ", text).replace("|", "\\|").replace("`", "'")[:90]


def report(areas):
    done = {a: [json.loads(p.read_text()) for m in modules(a) if (p := RESULTS / f"{m}.json").exists()] for a in areas}
    done = {a: files for a, files in done.items() if files}
    files = [f for fs in done.values() for f in fs]
    total = summary(files)
    out = [
        "# How much of Mathlib does Distill explain?",
        "",
        "Written by `lean/mathlib/survey.py`; do not edit. Each file of Mathlib v4.36.0 is elaborated and given to",
        "the function behind `Distill.inspect`, with the names and methods of `DistillMathlib`.",
        "",
        "A proof is **fully explained** if none of its steps is shown as Lean. That only says that Distill found",
        "words. **Nothing checked that they are right**, and a step whose reason got lost can count as explained",
        "(see item 20 of REQUESTS.md). The last column leaves out proofs that cite a theorem by its Lean",
        "name, because it has none in English. Theorems made by `@[to_additive]` and `@[to_dual]`",
        f"({total['generated']} here) are not counted, since nobody wrote their proofs.",
        "",
        HEADER[0].format("Area"),
        HEADER[1],
        *(row(f"`{a}`", summary(fs)) for a, fs in done.items()),
        row("**Total**", total),
        "",
    ]
    failed = [f for f in files if f.get("failure")]
    panicked = [f for f in files if f.get("panics")]
    wrong = [f for f in files if f.get("errors")]
    out += ["## Robustness and speed", ""]
    out += [f"- Crashed or timed out: {len(failed)}. Panicked: {len(panicked)}. Did not elaborate cleanly: {len(wrong)}."]
    out += [f"  - `{f['module']}`: {cell(f['failure'])}" for f in failed[:20]]
    out += [f"  - `{f['module']}`: {cell(f['panics'][0])}" for f in panicked[:20]]
    out += [f"  - `{f['module']}`: {cell(f['errors'][0])}" for f in wrong[:20]]
    elab, inspect = (sum(f.get(k, 0) for f in files) / 1000 for k in ("elabMs", "inspectMs"))
    out += [f"- Elaborating took {elab:.0f} s and explaining {inspect:.0f} s, added over all files. The slowest to explain:"]
    for f in sorted(files, key=lambda f: -f.get("inspectMs", 0))[:5]:
        out += [f"  - `{f['module']}`: {f.get('inspectMs', 0) / 1000:.1f} s, after {f.get('elabMs', 0) / 1000:.1f} s of elaboration"]

    written = {(f["module"], p["declName"]) for f in files for p in f.get("proofs", []) if not p["generated"]}
    groups, only = collections.defaultdict(list), collections.Counter()
    for f in files:
        kinds = collections.defaultdict(set)
        for u in f.get("unexplained", []):
            if (f["module"], u["declName"]) in written:
                groups[u["group"]].append((f["module"], u))
                kinds[u["declName"]].add(u["group"])
        only.update(next(iter(k)) for k in kinds.values() if len(k) == 1)
    steps = sum(map(len, groups.values()))
    out += [
        "",
        "## Steps shown as Lean",
        "",
        "Grouped by tactic, or by the kind of term in a proof without tactics. “Alone” counts the proofs in which",
        "nothing else is unexplained: explaining that group would complete them.",
        "",
        "| Group | Steps | | Alone | Examples |",
        "| --- | ---: | ---: | ---: | --- |",
    ]
    for group, found in sorted(groups.items(), key=lambda g: -len(g[1]))[:50]:
        # Spread over the files, so that one of them does not provide every example.
        examples = sorted({cell(u["source"]) for _, u in found[:: max(1, len(found) // 3)] if u["source"]}, key=len)[:3]
        shown = "<br>".join(f"`{e}`" for e in examples)
        out += [f"| `{group}` | {len(found)} | {percent(len(found), steps)} | {only[group]} | {shown} |"]
    out += ["", "## Files", ""]
    for a, fs in done.items():
        out += [f"<details><summary><code>{a}</code></summary>", "", HEADER[0].format("File"), HEADER[1]]
        out += [row(f"`{f['module'].removeprefix('Mathlib.')}`", summary([f])) for f in fs]
        out += ["", "</details>", ""]
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_text("\n".join(out))
    print("\n".join(out[10:80]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=["run", "report"])
    parser.add_argument("areas", nargs="*", default=AREAS)
    parser.add_argument("-j", "--jobs", type=int, default=2)
    parser.add_argument("--redo", action="store_true", help="survey files again that already have a result")
    parser.add_argument("--limit", type=int, help="stop after so many files")
    args = parser.parse_args()
    if args.action == "run":
        run(args.areas, args.jobs, args.redo, args.limit)
    else:
        report(args.areas)
