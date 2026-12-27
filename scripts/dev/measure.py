#!/usr/bin/env python3
"""How long Distill takes for what a person does: open a document, change something at its end or at its beginning. Run it with nothing else.

    python3 scripts/dev/measure.py [--json FILE] [THEOREMS ...]

The documents have the theorems of `lean/Tests/OrdinaryHomework.lean`, as often as it takes. Each time is the median of six, from the edit to the
answer that the page draws. It also says which part of that is Lean's check, how much is sent, and how much memory each document needs for itself.
"""
import argparse
import importlib.util
import json
import pathlib
import re
import statistics
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("reuse", ROOT / "scripts/test-incremental-reuse.py")
reuse = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reuse)
LEAN = ROOT / "lean"
HEADER = "import Distill.Course\nopen Distill Distill.Set Distill.English\n\n"


def homework() -> list[str]:
    text = (LEAN / "Tests/OrdinaryHomework.lean").read_text()
    blocks = [b.strip() for b in re.split(r"\n(?=distill theorem )|\n\n(?!  )", text)]
    return [b for b in blocks if b.startswith("distill theorem ") and "\nproof\n" in b]


def document(theorems: int) -> str:
    own = homework()
    parts = []
    for i in range(theorems):
        first, _, rest = own[i % len(own)].partition("\n")
        parts.append(f"{first} number {'x' * (i + 1) if i < 3 else 'n' + str(i)}\n{rest}")
    last = "distill theorem the last one\n  Let A and B be sets. Then A ∩ B ⊆ A.\nproof\n  Let x ∈ A ∩ B.\n  Then x ∈ A."
    first = last.replace("the last one", "the first one")
    return HEADER + "\n\n".join([first, *parts, last]) + "\n"


def memory(pid: int) -> dict:
    """In MB, of the process that has the document: all that it uses, and what of that is not a file, which every other document would need again."""
    found = {"own": 0, "all": 0}
    parents = {}
    for path in pathlib.Path("/proc").glob("[0-9]*/stat"):
        try:
            parents[int(path.parent.name)] = int(path.read_text().rpartition(")")[2].split()[1])
        except OSError:
            continue

    def is_ours(process: int) -> bool:
        return process == pid or (process in parents and is_ours(parents[process]))

    for path in pathlib.Path("/proc").glob("[0-9]*/cmdline"):
        try:
            if b"--worker" not in path.read_bytes() or not is_ours(int(path.parent.name)):
                continue
            fields = dict(re.findall(r"^(\w+):\s+(\d+) kB", (path.parent / "smaps_rollup").read_text(), re.M))
        except OSError:
            continue
        own = int(fields["Anonymous"]) // 1024
        if own > found["own"]:
            found = {"own": own, "all": int(fields["Rss"]) // 1024}
    return found


def measure(theorems: int) -> dict:
    text = document(theorems)
    uri = "file:///Measured.lean"
    client = reuse.LspClient(LEAN)
    try:
        start = time.perf_counter()
        session = client.open(LEAN, uri, text)
        client.request("textDocument/waitForDiagnostics", {"uri": uri, "version": 1})
        checked = time.perf_counter()
        answer = client.inspect(uri, session)
        done = time.perf_counter()
        said = [d.get("verification", {}).get("status") for d in answer["declarations"]]
        result = {
            "theorems": len(said),
            "verified": said.count("verified"),
            "lines": text.count("\n"),
            "open": round(done - start, 2),
            "open: Lean": round(checked - start, 2),
            "sent MB": round(len(json.dumps(answer, ensure_ascii=False).encode()) / 1e6, 2),
        }
        version = 1
        for where in ["last", "first"]:
            at = text.index(f"the {where} one")
            old = "Then x ∈ A."
            place = text.index(old, at)
            whole, lean = [], []
            for i in range(6):
                version += 1
                now = text[:place] + ("Hence x ∈ A." if i % 2 == 0 else old) + text[place + len(old) :]
                client.keep_alive(uri, session)
                time.sleep(0.3)
                start = time.perf_counter()
                client.notify("textDocument/didChange", {"textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": now}]})
                client.request("textDocument/waitForDiagnostics", {"uri": uri, "version": version})
                lean.append(time.perf_counter() - start)
                answer = client.inspect(uri, session, answer)
                whole.append(time.perf_counter() - start)
            result[f"edit {where}"] = round(statistics.median(whole), 2)
            result[f"edit {where}: Lean"] = round(statistics.median(lean), 2)
        result["memory MB"] = memory(client.proc.pid)
        return result
    finally:
        client.close()


def main() -> None:
    parser = argparse.ArgumentParser(description="How long Distill takes for what a person does.")
    parser.add_argument("--json", metavar="FILE")
    parser.add_argument("theorems", nargs="*", type=int, default=[1, 10, 50, 150])
    args = parser.parse_args()
    results = []
    for theorems in args.theorems:
        results.append(measure(theorems))
        print(json.dumps(results[-1], ensure_ascii=False), flush=True)
    if args.json:
        pathlib.Path(args.json).write_text(json.dumps(results, indent=1))


if __name__ == "__main__":
    main()
