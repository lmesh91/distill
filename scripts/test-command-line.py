#!/usr/bin/env python3
"""Test the options and exit codes of `lake exe distill`."""

import json
import pathlib
import subprocess
import tempfile

LEAN_DIR = pathlib.Path(__file__).resolve().parent.parent / "lean"

EXPLAINED = "theorem swap (p q : Prop) (h : p ∧ q) : q ∧ p := by\n  exact ⟨h.2, h.1⟩\n"
UNEXPLAINED = "theorem hidden (a b : Nat) (h : a = b) : b = a := by\n  grind\n"
WRONG = "theorem wrong : 1 = 2 := by\n  rfl\n"


def distill(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["lake", "exe", "distill", *args], cwd=LEAN_DIR, capture_output=True, text=True
    )


def main() -> None:
    with tempfile.TemporaryDirectory() as folder:
        paths = {}
        for name, text in [("good", EXPLAINED), ("hidden", UNEXPLAINED), ("wrong", WRONG)]:
            path = pathlib.Path(folder) / f"{name}.lean"
            path.write_text(text)
            paths[name] = str(path)

        run = distill(paths["good"], paths["hidden"])
        assert run.returncode == 0, run.stderr
        assert "distill theorem swap" in run.stdout and "distill theorem hidden" in run.stdout

        run = distill("--json", paths["good"], paths["hidden"])
        inspections = [json.loads(line) for line in run.stdout.splitlines()]
        assert [i["file"] for i in inspections] == [paths["good"], paths["hidden"]]
        assert [i["declarations"][0]["declName"] for i in inspections] == ["swap", "hidden"]

        run = distill("--check", paths["good"])
        assert (run.returncode, run.stdout) == (0, ""), run.stdout + run.stderr
        run = distill("--check", paths["good"], paths["hidden"])
        assert run.returncode == 1
        assert run.stdout == f"{paths['hidden']}:2: hidden: cannot explain `grind`\n", run.stdout

        run = distill(paths["wrong"], paths["good"])
        assert run.returncode == 1 and "error" in run.stderr
        assert "distill theorem swap" in run.stdout, "the other files are still translated"

        assert distill(folder + "/missing.lean").returncode == 1
        assert distill().returncode == 2
        assert distill("--unknown", paths["good"]).returncode == 2
    print("[PASS] lake exe distill")


if __name__ == "__main__":
    main()
