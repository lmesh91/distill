#!/usr/bin/env python3
"""
Checks that Document view and Code view agree, in the real app.

For each document: if Document view says `Verified`, the Lean shown in Code view must verify on its
own; if it says `Incomplete`, that Lean must compile without errors but not verify. Requires a
production build (`npm run build`) and the compiled Lean library (`lake build` in `lean/`).
"""

import os
import subprocess
import time
import urllib.request
from pathlib import Path

from free_ports import require_free_ports
from test_browser import launch_browser

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
URL = "http://127.0.0.1:4197/e2e-lean"
ENV = {
    **os.environ,
    "PATH": f"{Path.home() / '.local/node22/bin'}:{Path.home() / '.elan/bin'}:{os.environ.get('PATH', '')}",
    "LEAN_RELAY_PORT": "8081",
    "LEAN_ABORT_ON_PANIC": "1",
    "DISTILL_E2E": "1",
}
HEADER = "import Distill\nopen Distill Distill.Set Distill.English\n\n"
SUBSETS = """distill theorem sample
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Let x ∈ C.
"""
OR_COMM = """distill theorem sample
  Let P and Q be propositions.
  Suppose that P ∨ Q.
  Then Q ∨ P.
proof
"""

EXISTS_OR = """distill theorem the open and closed-open sets where nothing ends
  Let A and B be sets.
  Let P be a proposition.
  Suppose that (∃ x, x ∈ A ∧ x ∈ B) ∨ P.
  Then P ∨ ∃ y, y ∈ B.
proof
  Since (∃ x, x ∈ A ∧ x ∈ B) ∨ P, we consider two cases.
"""

VERIFIED = {
    "cases that give an object, and a title with Lean's own words": EXISTS_OR
    + """  Case x ∈ A and x ∈ B hold for some x.
    Since x ∈ B, ∃ y, y ∈ B.
    Therefore, P ∨ ∃ y, y ∈ B.
  Case P holds.
    Therefore, P ∨ ∃ y, y ∈ B.""",
    "the same cases, out of order": EXISTS_OR
    + """  Case P holds.
    Therefore, P ∨ ∃ y, y ∈ B.
  Case z ∈ A and z ∈ B for some z.
    have h : ∃ y, y ∈ B := ⟨z, hzB⟩
    Therefore, P ∨ ∃ y, y ∈ B.""",
    "numbers, and sets of numbers": """distill theorem numbers
  Let A : Set Nat.
  Suppose that 2 ∈ A.
  Then ∃ n, n ∈ A ∧ n = 2.
proof
  We have that 2 = 2.
  Since 2 ∈ A and 2 = 2, 2 ∈ A ∧ 2 = 2.
  Therefore, ∃ n, n ∈ A ∧ n = 2.""",
    "plain steps": SUBSETS
    + """  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.""",
    "nested goals": SUBSETS
    + """  We show that x ∈ A ∩ B.
    We show that x ∈ A.
      Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
    Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
    Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.""",
    "goal mixing English and Lean": SUBSETS
    + """  We show that x ∈ A ∩ B.
    have hA : x ∈ A := hCA x hxC
    Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
    Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.""",
    "claim proved in Lean": SUBSETS
    + """  We show that x ∈ A.
    Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  We show that x ∈ B.
    have h := hCB x hxC
    exact h
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.""",
    "bulleted inclusions": """distill theorem sample
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  We show both inclusions.
  · Let x ∈ A ∩ B.
    Since x ∈ A ∩ B, x ∈ A by the definition of intersection.
    Since x ∈ A ∩ B, x ∈ B by the definition of intersection.
    Since x ∈ B and x ∈ A, x ∈ B ∩ A by the definition of intersection.
  · Let x ∈ B ∩ A.
    Since x ∈ B ∩ A, x ∈ A by the definition of intersection.
    Since x ∈ B ∩ A, x ∈ B by the definition of intersection.
    Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.""",
    "two-step cases": """distill theorem sample
  Let A, B, and C be sets.
  Then A ∩ B ⊆ A ∪ C.
proof
  Let x ∈ A ∩ B.
  We consider two cases.
  Case x ∈ C holds.
    Since x ∈ A ∩ B, x ∈ A by the definition of intersection.
    Since x ∈ A, x ∈ A ∪ C by the definition of union.
  Case x ∉ C holds.
    Since x ∈ A ∩ B, x ∈ A by the definition of intersection.
    exact Or.inl hxA""",
    "cases out of order": OR_COMM
    + """  Since P ∨ Q, we consider two cases.
  Case Q holds.
    Since Q, Q ∨ P.
  Case P holds.
    Since P, Q ∨ P.""",
    "conjunction case": """distill theorem sample
  Let P, Q, and R be propositions.
  Suppose that (P ∧ Q) ∨ R.
  Then Q ∨ R.
proof
  Since (P ∧ Q) ∨ R, we consider two cases.
  Case P and Q hold.
    Since Q, Q ∨ R.
  Case R holds.
    Since R, Q ∨ R.""",
    "three cases from Lean": """theorem sample (P Q R : Prop) (h : P ∨ Q ∨ R) : R ∨ Q ∨ P := by
  rcases h with hP | hQ | hR
  · exact Or.inr (Or.inr hP)
  · exact Or.inr (Or.inl hQ)
  · exact Or.inl hR""",
    "reusing a theorem": OR_COMM
    + """  Since P ∨ Q, we consider two cases.
  Case P holds.
    Since P, Q ∨ P.
  Case Q holds.
    Since Q, Q ∨ P.

theorem reuse (P Q : Prop) (h : P ∨ Q) : Q ∨ P :=
  sample P Q h""",
}

INCOMPLETE = {
    "empty proof": OR_COMM.rstrip(),
    "missing step": SUBSETS.rstrip(),
    "missing case": OR_COMM + "  Since P ∨ Q, we consider two cases.\n  Case P holds.\n    Since P, Q ∨ P.",
    "empty case": OR_COMM + "  Since P ∨ Q, we consider two cases.\n  Case P holds.\n  Case Q holds.\n    Since Q, Q ∨ P.",
    "unfinished section": SUBSETS + "  We show that x ∈ A ∩ B.\n    Remark: not yet.",
    "unfinished case that gives an object": EXISTS_OR
    + """  Case x ∈ A and x ∈ B hold for some x.
    have h : x ∈ B := hxB
  Case P holds.
    Therefore, P ∨ ∃ y, y ∈ B.""",
    "empty example": "distill example\n  Let P be a proposition.\n  Then P ∨ ¬P.\nproof",
}

STATE = """() => {
    const d = window.__distill;
    return { structured: d.isStructuredFromLean(), status: d.getToolbarStatus(), lean: d.getLeanViewStatus(),
             errors: d.getLeanViewDiagnostics().filter((x) => x.severity === 1).map((x) => x.message),
             text: d.getLeanText() };
}"""


def settle(page, expected: str) -> dict:
    lean_expected = "verified" if expected == "Verified" else "idle"
    state = {}
    for _ in range(80):
        time.sleep(0.25)
        state = page.evaluate(STATE)
        if state["structured"] and state["status"] == expected and state["lean"] == lean_expected:
            time.sleep(0.5)  # `idle` is also the state before the Lean view has been checked
            state = page.evaluate(STATE)
            if state["lean"] == lean_expected and not state["errors"]:
                return state
    raise AssertionError(f"expected {expected}/{lean_expected}, got {state}")


def main():
    require_free_ports(8081, 4194)
    relay = subprocess.Popen(
        ["node", "--experimental-strip-types", "relay/server.ts"],
        cwd=ROOT, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    vite = subprocess.Popen(
        ["node", "./node_modules/vite/bin/vite.js", "preview", "--host", "127.0.0.1", "--port", "4197", "--strictPort"],
        cwd=ROOT, env=ENV, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    try:
        for _ in range(100):
            try:
                urllib.request.urlopen(URL, timeout=1)
                break
            except OSError:
                time.sleep(0.25)
        with sync_playwright() as p:
            browser = launch_browser(p)
            page = browser.new_page(viewport={"width": 1280, "height": 840})
            page.goto(URL)
            page.wait_for_function(
                "() => window.__distill?.isStructuredFromLean()", timeout=60000
            )
            # Lean must survive a statement that it cannot make sense of.
            page.evaluate(
                "(src) => window.__distill.loadSource(src)",
                HEADER + "theorem t (q : Prop) (h : (∃ x, True) ∨ q) : q := by\n  exact h.elim id id",
            )
            page.wait_for_function(
                "() => window.__distill.getInspection() && window.__distill.getDiagnostics().some((d) => d.severity === 1)",
                timeout=30000,
            )
            print("[PASS] Lean survives a statement with a hole")
            for expected, documents in (("Verified", VERIFIED), ("Incomplete", INCOMPLETE)):
                for name, body in documents.items():
                    source = HEADER + body
                    # Loading the same text twice must settle both times.
                    for _ in range(2):
                        page.evaluate("(src) => window.__distill.loadSource(src)", source)
                        try:
                            settle(page, expected)
                        except AssertionError as e:
                            raise AssertionError(f"[{name}] {e}") from None
                    assert page.evaluate("() => window.__distill.getHybridSource()").strip() == source.strip(), (
                        f"[{name}] checking the document changed its source"
                    )
                    print(f"[PASS] {expected}: {name}")
            browser.close()
        print("DOCUMENT AND CODE VIEWS AGREE")
    finally:
        vite.terminate()
        relay.terminate()
        output = relay.communicate(timeout=10)[0].decode("utf-8", "replace")
        assert "PANIC" not in output, f"Lean panicked:\n{output}"


if __name__ == "__main__":
    main()
