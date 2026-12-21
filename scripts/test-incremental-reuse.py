#!/usr/bin/env python3
"""Regression test for Lean incremental tactic snapshot reuse through Distill's framing parser.

Measures end-to-end LSP `textDocument/didChange` -> `Distill.inspect` latency for a
one-character edit near the end of a long proof (appended to the guide document) vs.
a one-character edit at the start of the same proof (which invalidates all prefix
tactic snapshots).

If a future parser or macro change silently disables Lean's snapshot-based tactic reuse
(for example, wrapping `by` in a macro instead of emitting `Lean.Parser.Term.byTactic`
directly), the end-of-proof edit latency degrades to match full proof re-elaboration
and fails the incrementality ratio check.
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


def make_long_guide_doc(n_steps: int = 60) -> str:
    """Append a long Lean `by` proof to the guide document."""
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
) -> tuple[str, int, list[float]]:
    cur_text = doc_text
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

        t0 = time.perf_counter()
        client.notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": [{"text": cur_text}],
            },
        )
        res = client.request(
            "$/lean/rpc/call",
            {
                "sessionId": session_id,
                "method": "Distill.inspect",
                "params": {},
                "textDocument": {"uri": uri},
                "position": {"line": 0, "character": 0},
            },
        )
        dt_ms = (time.perf_counter() - t0) * 1000.0
        decls = res.get("declarations", [])
        if len(decls) != expected_decls:
            raise AssertionError(
                f"Expected {expected_decls} declarations after edit, got {len(decls)}"
            )
        times_ms.append(dt_ms)
    return cur_text, version, times_ms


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
        help="Generous upper bound (ms) for 1-char edit near the end of the long proof",
    )
    parser.add_argument(
        "--max-ratio",
        type=float,
        default=0.65,
        help="Generous upper bound for end_edit_ms / start_edit_ms (proving snapshot reuse)",
    )
    args = parser.parse_args()

    doc_text = make_long_guide_doc(60)
    uri = "file:///Scratch.lean"
    client = LspClient(args.lean_dir)
    try:
        client.request(
            "initialize",
            {
                "processId": os.getpid(),
                "rootUri": f"file://{args.lean_dir.resolve()}",
                "capabilities": {},
            },
        )
        client.notify("initialized", {})

        t0 = time.perf_counter()
        version = 1
        client.notify(
            "textDocument/didOpen",
            {
                "textDocument": {
                    "uri": uri,
                    "languageId": "lean4",
                    "version": version,
                    "text": doc_text,
                }
            },
        )
        sess = client.request("$/lean/rpc/connect", {"uri": uri})
        session_id = sess["sessionId"]

        res0 = client.request(
            "$/lean/rpc/call",
            {
                "sessionId": session_id,
                "method": "Distill.inspect",
                "params": {},
                "textDocument": {"uri": uri},
                "position": {"line": 0, "character": 0},
            },
        )
        cold_ms = (time.perf_counter() - t0) * 1000.0
        decls = res0.get("declarations", [])
        if len(decls) != 4:
            raise AssertionError(f"Expected 4 declarations on initial inspect, got {len(decls)}")
        for d in decls:
            status = d.get("verification", {}).get("status")
            if status != "verified":
                raise AssertionError(f"Declaration {d.get('declName')} not verified: {status}")

        # 1-char edit near the END of the 60-step proof (should reuse all 60 prefix tactic snapshots)
        cur_text, version, end_times = measure_toggle(
            client,
            uri,
            session_id,
            doc_text,
            version,
            "  exact hFinal",
            "  exact  hFinal",
            trials=5,
            expected_decls=4,
        )
        # Restore exact original text before measuring start-of-proof edit
        if cur_text != doc_text:
            version += 1
            cur_text = doc_text
            client.notify(
                "textDocument/didChange",
                {
                    "textDocument": {"uri": uri, "version": version},
                    "contentChanges": [{"text": cur_text}],
                },
            )
            client.request(
                "$/lean/rpc/call",
                {
                    "sessionId": session_id,
                    "method": "Distill.inspect",
                    "params": {},
                    "textDocument": {"uri": uri},
                    "position": {"line": 0, "character": 0},
                },
            )

        # 1-char edit at the START of the 60-step proof (invalidates all 60 prefix tactic snapshots)
        _, _, start_times = measure_toggle(
            client,
            uri,
            session_id,
            cur_text,
            version,
            "theorem long_proof_in_guide {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by\n  intro x hx",
            "theorem long_proof_in_guide {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by\n  intro  x hx",
            trials=3,
            expected_decls=4,
        )

        end_med = statistics.median(end_times)
        start_med = statistics.median(start_times)
        ratio = end_med / start_med if start_med > 0 else 1.0

        print(
            f"[incremental-reuse] cold={cold_ms:.1f} ms | "
            f"end_edit_ms={[round(x, 1) for x in end_times]} (median={end_med:.1f} ms) | "
            f"start_edit_ms={[round(x, 1) for x in start_times]} (median={start_med:.1f} ms) | "
            f"ratio={ratio:.2f}"
        )

        failures: list[str] = []
        if end_med > args.max_end_edit_ms:
            failures.append(
                f"end-of-proof 1-char edit median {end_med:.1f} ms exceeded threshold {args.max_end_edit_ms:.1f} ms"
            )
        if ratio > args.max_ratio:
            failures.append(
                f"end/start edit ratio {ratio:.2f} exceeded threshold {args.max_ratio:.2f} "
                "(incremental tactic snapshot reuse appears disabled)"
            )
        if failures:
            for msg in failures:
                print(f"[FAIL] {msg}", file=sys.stderr)
            return 1

        print(
            f"[PASS] Incremental tactic reuse preserved "
            f"(end={end_med:.1f} ms <= {args.max_end_edit_ms:.0f} ms, "
            f"ratio={ratio:.2f} <= {args.max_ratio:.2f})."
        )
        return 0
    finally:
        client.close()


if __name__ == "__main__":
    raise SystemExit(main())
