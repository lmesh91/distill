#!/usr/bin/env python3
"""Regression test for Lean incremental tactic snapshot reuse through Distill's framing parser.

Measures end-to-end LSP `textDocument/didChange` -> `Distill.inspect` latency for a
one-character edit near the end of a long proof (appended to the guide document) vs.
a one-character edit at the start of the same proof (which invalidates all prefix
tactic snapshots) across three proof modes:

  1. Pure Lean (`theorem ... := by`, 60 tactic steps)
  2. Pure English (`distill theorem ... proof`, 60 framed English sentences)
  3. Mixed English/Lean (`distill theorem ... proof`, 60 alternating Lean + English steps)

If a future parser, macro, or command-elaborator change silently disables Lean's
snapshot-based tactic reuse (for example, wrapping `by` in a macro instead of emitting
`Lean.Parser.Term.byTactic` directly, or dropping `[incremental]` snapshot forwarding
on `distill theorem`), the end-of-proof edit latency degrades to match full proof
re-elaboration and fails the incrementality ratio check.

It also edits one theorem of a document with 50, where the translations of the others are kept.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import statistics
import subprocess
import sys
import time

GUIDE_DOC = """import Distill
open Distill Distill.Set Distill.English

-- 1. Introductions, justified claims, & extensionality
distill theorem intersection commutativity
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  We show both inclusions.
  (⇒) Let x ∈ A ∩ B. Clearly, x ∈ A and x ∈ B, whence x ∈ B ∩ A (by the definition of intersection).
  Conversely, let x ∈ B ∩ A. Immediately, x ∈ B and x ∈ A, which means x ∈ A ∩ B.

-- 2. Intermediate local claim & applying it
distill theorem intersection symmetry
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  Observe that for any sets X and Y, X ∩ Y ⊆ Y ∩ X : let x ∈ X ∩ Y; then x ∈ X and x ∈ Y, so x ∈ Y ∩ X.
  Applying this inclusion to (A, B) gives A ∩ B ⊆ B ∩ A.
  Applying this inclusion to (B, A) gives B ∩ A ⊆ A ∩ B.
  By extensionality, A ∩ B = B ∩ A.

-- 3. Lean → English supported tactics (intro, have, exact, apply, ext)
theorem subset_inter_example {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  intro x hx
  have hA : x ∈ A := hx.left
  have hB : x ∈ B := hx.right
  exact ⟨hB, hA⟩
"""


def make_long_lean_doc(n_steps: int = 60) -> str:
    """Append a 60-step Lean `by` proof to the guide document."""
    lines = [
        "",
        "theorem long_proof_in_guide {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by",
        "  intro x hx",
        "  have hA0 : x ∈ A := hx.left",
        "  have hB0 : x ∈ B := hx.right",
    ]
    for i in range(1, n_steps + 1):
        lines.append(f"  have h{i} : {i} + {i} = {2 * i} := by omega")
    lines.append("  have hFinal : x ∈ B ∧ x ∈ A := ⟨hB0, hA0⟩")
    lines.append("  exact hFinal")
    lines.append("")
    return GUIDE_DOC + "\n".join(lines)


def make_long_english_doc(n_sents: int = 60) -> str:
    """Append a 60-sentence English `distill theorem` proof to the guide document."""
    lines = [
        "",
        "distill theorem long english chain",
        "  Let A and B be sets.",
        "  Then A ∩ B ⊆ B ∩ A.",
        "proof",
        "  Let x ∈ A ∩ B.",
        "  We have that x ∈ A and x ∈ B (by the definition of intersection).",
    ]
    for i in range(1, n_sents + 1):
        lines.append(f"  We have that {i} + {i} = {2 * i}.")
    lines.append("  Therefore, x ∈ B ∩ A (by the definition of intersection).")
    lines.append("")
    return GUIDE_DOC + "\n".join(lines)


def make_long_mixed_doc(n_pairs: int = 30) -> str:
    """Append a 60-step mixed English/Lean `distill theorem` proof to the guide document."""
    lines = [
        "",
        "distill theorem long mixed chain",
        "  Let A and B be sets.",
        "  Then A ∩ B ⊆ B ∩ A.",
        "proof",
        "  Let x ∈ A ∩ B.",
        "  We have that x ∈ A and x ∈ B (by the definition of intersection).",
    ]
    for i in range(1, n_pairs + 1):
        lines.append(f"  have h{i} : {i} + {i} = {2 * i} := by omega")
        lines.append(f"  We have that {i} + 1 = {i + 1}.")
    lines.append("  Therefore, x ∈ B ∩ A (by the definition of intersection).")
    lines.append("")
    return GUIDE_DOC + "\n".join(lines)


class LspClient:
    def __init__(self, lean_dir: pathlib.Path):
        self.proc = subprocess.Popen(
            ["lake", "serve"],
            cwd=str(lean_dir),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
        )
        self.next_id = 1

    def send(self, msg: dict) -> None:
        assert self.proc.stdin is not None
        body = json.dumps(msg).encode("utf-8")
        header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
        self.proc.stdin.write(header + body)
        self.proc.stdin.flush()

    def read_msg(self) -> dict:
        assert self.proc.stdout is not None
        headers: dict[str, str] = {}
        while True:
            line = self.proc.stdout.readline()
            if not line:
                raise EOFError("Lean language server exited unexpectedly")
            decoded = line.decode("ascii").strip()
            if not decoded:
                break
            k, v = decoded.split(":", 1)
            headers[k.lower()] = v.strip()
        length = int(headers["content-length"])
        body = self.proc.stdout.read(length)
        return json.loads(body.decode("utf-8"))

    def request(self, method: str, params: dict) -> dict:
        req_id = self.next_id
        self.next_id += 1
        self.send({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
        while True:
            msg = self.read_msg()
            if msg.get("id") == req_id and ("result" in msg or "error" in msg):
                if "error" in msg:
                    raise RuntimeError(f"LSP error on {method}: {msg['error']}")
                return msg["result"]

    def notify(self, method: str, params: dict) -> None:
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def keep_alive(self, uri: str, session_id: str) -> None:
        self.notify("$/lean/rpc/keepAlive", {"uri": uri, "sessionId": session_id})

    def inspect(self, uri: str, session_id: str, base: dict | None = None) -> dict:
        """Ask for the translation as the editor does. `base` is an earlier answer, so that Lean
        translates only what changed since then."""
        params = {"keep": True}
        if base and "document" in base:
            params["base"] = base["document"]
        result = self.request(
            "$/lean/rpc/call",
            {
                "sessionId": session_id,
                "method": "Distill.inspect",
                "params": params,
                "textDocument": {"uri": uri},
                "position": {"line": 0, "character": 0},
            },
        )
        if "base" in params:
            self.notify(
                "$/lean/rpc/release",
                {"uri": uri, "sessionId": session_id, "refs": [params["base"]]},
            )
        return result

    def open(self, lean_dir: pathlib.Path, uri: str, text: str) -> str:
        """Start Lean, open the document and return the id of an RPC session."""
        self.request(
            "initialize",
            {
                "processId": os.getpid(),
                "rootUri": f"file://{lean_dir.resolve()}",
                "capabilities": {},
            },
        )
        self.notify("initialized", {})
        self.notify(
            "textDocument/didOpen",
            {"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}},
        )
        return self.request("$/lean/rpc/connect", {"uri": uri})["sessionId"]

    def close(self) -> None:
        try:
            self.proc.terminate()
            self.proc.wait(timeout=5)
        except Exception:
            self.proc.kill()


def measure_toggle(
    client: LspClient,
    uri: str,
    session_id: str,
    doc_text: str,
    version: int,
    edit_from: str,
    edit_to: str,
    trials: int,
    expected_decls: int,
    base: dict | None,
    after_lean: bool = False,
) -> tuple[str, int, list[float], dict]:
    """Make an edit and undo it, `trials` times in all. Without `base`, translate everything again.
    With `after_lean`, the time starts when Lean has checked the document."""
    cur_text = doc_text
    res = base
    times_ms: list[float] = []
    for i in range(trials):
        if i % 2 == 0:
            new_text = cur_text.replace(edit_from, edit_to, 1)
        else:
            new_text = cur_text.replace(edit_to, edit_from, 1)
        if new_text == cur_text:
            raise AssertionError("Edit replacement had no effect")
        cur_text = new_text
        version += 1

        client.keep_alive(uri, session_id)
        t0 = time.perf_counter()
        client.notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": [{"text": cur_text}],
            },
        )
        if after_lean:
            client.request("textDocument/waitForDiagnostics", {"uri": uri, "version": version})
            t0 = time.perf_counter()
        res = client.inspect(uri, session_id, res if base else None)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        decls = res.get("declarations", [])
        if len(decls) != expected_decls:
            raise AssertionError(
                f"Expected {expected_decls} declarations after edit, got {len(decls)}"
            )
        times_ms.append(dt_ms)
    return cur_text, version, times_ms, res


def run_scenario(
    lean_dir: pathlib.Path,
    label: str,
    doc_text: str,
    start_from: str,
    start_to: str,
    end_from: str,
    end_to: str,
    max_end_edit_ms: float,
    max_ratio: float,
    end_trials: int = 5,
    start_trials: int = 3,
) -> list[str]:
    uri = f"file:///Scratch_{label.replace(' ', '_').replace('/', '_')}.lean"
    client = LspClient(lean_dir)
    try:
        t0 = time.perf_counter()
        version = 1
        session_id = client.open(lean_dir, uri, doc_text)

        res0 = client.inspect(uri, session_id)
        cold_ms = (time.perf_counter() - t0) * 1000.0
        decls = res0.get("declarations", [])
        if len(decls) != 4:
            raise AssertionError(
                f"[{label}] Expected 4 declarations on initial inspect, got {len(decls)}"
            )
        for d in decls:
            status = d.get("verification", {}).get("status")
            if status != "verified":
                raise AssertionError(
                    f"[{label}] Declaration {d.get('declName')} not verified: {status}"
                )

        # 1-char edit near the END of the proof (reuses all prefix tactic/sentence snapshots)
        cur_text, version, end_times, res = measure_toggle(
            client,
            uri,
            session_id,
            doc_text,
            version,
            end_from,
            end_to,
            trials=end_trials,
            expected_decls=4,
            base=res0,
        )
        # Restore exact original text before measuring start-of-proof edit
        if cur_text != doc_text:
            version += 1
            cur_text = doc_text
            client.keep_alive(uri, session_id)
            client.notify(
                "textDocument/didChange",
                {
                    "textDocument": {"uri": uri, "version": version},
                    "contentChanges": [{"text": cur_text}],
                },
            )
            res = client.inspect(uri, session_id, res)

        # 1-char edit at the START of the proof (invalidates all prefix snapshots)
        _, _, start_times, _ = measure_toggle(
            client,
            uri,
            session_id,
            cur_text,
            version,
            start_from,
            start_to,
            trials=start_trials,
            expected_decls=4,
            base=res,
        )

        end_med = statistics.median(end_times)
        start_med = statistics.median(start_times)
        ratio = end_med / start_med if start_med > 0 else 1.0

        print(
            f"[incremental-reuse:{label}] cold={cold_ms:.1f} ms | "
            f"end_edit_ms={[round(x, 1) for x in end_times]} (median={end_med:.1f} ms) | "
            f"start_edit_ms={[round(x, 1) for x in start_times]} (median={start_med:.1f} ms) | "
            f"ratio={ratio:.2f}"
        )

        failures: list[str] = []
        if end_med > max_end_edit_ms:
            failures.append(
                f"[{label}] end-of-proof 1-char edit median {end_med:.1f} ms "
                f"exceeded threshold {max_end_edit_ms:.1f} ms"
            )
        if ratio > max_ratio:
            failures.append(
                f"[{label}] end/start edit ratio {ratio:.2f} exceeded threshold {max_ratio:.2f} "
                "(incremental snapshot reuse appears disabled)"
            )
        if not failures:
            print(
                f"[PASS] {label}: incremental reuse preserved "
                f"(end={end_med:.1f} ms <= {max_end_edit_ms:.0f} ms, "
                f"ratio={ratio:.2f} <= {max_ratio:.2f})."
            )
        return failures
    finally:
        client.close()


def make_large_doc(n_theorems: int) -> str:
    """Many short theorems, in Lean and in English by turns. None uses another."""
    parts = ["import Distill\nopen Distill Distill.Set Distill.English\n"]
    for i in range(n_theorems):
        if i % 2 == 0:
            parts.append(f"""
theorem swap_{i} {{α : Type}} (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  intro x hx
  have hA : x ∈ A := hx.left
  have hB : x ∈ B := hx.right
  exact ⟨hB, hA⟩
""")
        else:
            words = " ".join("abcdefghij"[int(digit)] * 3 for digit in str(i))
            parts.append(f"""
distill theorem swapping {words}
  Let A and B be sets.
  Then A ∩ B ⊆ B ∩ A.
proof
  Let x ∈ A ∩ B.
  We have that x ∈ A and x ∈ B (by the definition of intersection).
  Therefore, x ∈ B ∩ A (by the definition of intersection).
""")
    return "".join(parts)


def run_large_document(lean_dir: pathlib.Path, n_theorems: int, max_ratio: float) -> list[str]:
    """Edit the proof of one theorem out of many, with and without the earlier translation."""
    label = f"document-{n_theorems}"
    uri = f"file:///Scratch_{label}.lean"
    text = make_large_doc(n_theorems)
    client = LspClient(lean_dir)
    try:
        session_id = client.open(lean_dir, uri, text)
        first = client.inspect(uri, session_id)
        failures: list[str] = []
        medians: dict[str, tuple[float, float]] = {}
        version = 1
        for place, i in [("first", 0), ("middle", n_theorems // 4 * 2), ("last", (n_theorems - 1) // 2 * 2)]:
            start = text.index(f"theorem swap_{i} ")
            before = text[start:].split("\n\n")[0]
            # One line more, so that everything below moves.
            after = before.replace("  exact", "\n  exact ")
            medians_of = {}
            for name, base in [("keeping", first), ("anew", None)]:
                text_now, version, times, result = measure_toggle(
                    client, uri, session_id, text, version, before, after,
                    trials=6, expected_decls=n_theorems, base=base, after_lean=True,
                )
                assert text_now == text
                medians_of[name] = statistics.median(times)
                strip = lambda r: {k: v for k, v in r.items() if k != "document"}
                if strip(result) != strip(first):
                    failures.append(f"[{label}] undoing an edit does not give the same translation")
                if base is not None:
                    first = result
            medians[place] = (medians_of["keeping"], medians_of["anew"])
        for place, (keeping, anew) in medians.items():
            print(
                f"[incremental-reuse:{label}] edit of the {place} theorem: translated in "
                f"{keeping:.1f} ms, or {anew:.1f} ms when everything is translated again"
            )
            if keeping > max_ratio * anew:
                failures.append(
                    f"[{label}] keeping translations takes {keeping:.1f} ms after an edit of the "
                    f"{place} theorem, more than {max_ratio} of {anew:.1f} ms"
                )
        return failures
    finally:
        client.close()


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-dir",
        type=pathlib.Path,
        default=repo_root / "lean",
        help="Path to the Lean project directory (default: <repo>/lean)",
    )
    parser.add_argument(
        "--max-end-edit-ms",
        type=float,
        default=1500.0,
        help="Generous upper bound (ms) for 1-char edit near the end of each 60-step proof",
    )
    parser.add_argument(
        "--max-ratio",
        type=float,
        default=0.65,
        help="Generous upper bound for end_edit_ms / start_edit_ms (proving snapshot reuse)",
    )
    parser.add_argument(
        "--theorems",
        type=int,
        default=50,
        help="How many theorems the large document has",
    )
    parser.add_argument(
        "--max-kept-ratio",
        type=float,
        default=0.6,
        help="Upper bound for the translation after an edit of the large document, compared with all of it",
    )
    args = parser.parse_args()

    scenarios = [
        (
            "lean-60",
            make_long_lean_doc(60),
            "theorem long_proof_in_guide {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by\n  intro x hx",
            "theorem long_proof_in_guide {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by\n  intro  x hx",
            "  exact hFinal",
            "  exact  hFinal",
        ),
        (
            "english-60",
            make_long_english_doc(60),
            "  Let x ∈ A ∩ B.",
            "  Let  x ∈ A ∩ B.",
            "  Therefore, x ∈ B ∩ A (by the definition of intersection).",
            "  Therefore,  x ∈ B ∩ A (by the definition of intersection).",
        ),
        (
            "mixed-60",
            make_long_mixed_doc(30),
            "  Let x ∈ A ∩ B.",
            "  Let  x ∈ A ∩ B.",
            "  Therefore, x ∈ B ∩ A (by the definition of intersection).",
            "  Therefore,  x ∈ B ∩ A (by the definition of intersection).",
        ),
    ]

    all_failures: list[str] = []
    for label, doc_text, s_from, s_to, e_from, e_to in scenarios:
        all_failures.extend(
            run_scenario(
                args.lean_dir,
                label,
                doc_text,
                s_from,
                s_to,
                e_from,
                e_to,
                args.max_end_edit_ms,
                args.max_ratio,
            )
        )

    all_failures.extend(run_large_document(args.lean_dir, args.theorems, args.max_kept_ratio))

    if all_failures:
        for msg in all_failures:
            print(f"[FAIL] {msg}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
