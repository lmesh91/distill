#!/usr/bin/env python3
"""Test the options and exit codes of `lake exe distill`."""

import json
import pathlib
import re
import subprocess
import tempfile

LEAN_DIR = pathlib.Path(__file__).resolve().parent.parent / "lean"

EXPLAINED = "theorem swap (p q : Prop) (h : p ∧ q) : q ∧ p := by\n  exact ⟨h.2, h.1⟩\n"
UNEXPLAINED = "theorem hidden (a b : Nat) (h : a = b) : b = a := by\n  change _ = _\n  exact h.symm\n"
WRONG = "theorem wrong : 1 = 2 := by\n  rfl\n"


def distill(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["lake", "exe", "distill", *args], cwd=LEAN_DIR, capture_output=True, text=True
    )


UNREAD = """import Distill
open Distill Distill.Set Distill.English

distill theorem subset
  Let A and B be sets.
  Let x ∈ A.
  Suppose that A ⊆ B.
  Then x ∈ B.
proof
  Then x ⊆ B.
"""

SMALL_STEPS = """import Distill
open Distill Distill.Set Distill.English
set_option distill.stepSize "small"

distill theorem subsets
  Let A, B, and C be sets.
  Suppose that A ⊆ B and C ⊆ A.
  Then C ⊆ B.
proof
  Let x ∈ C.
  Since C ⊆ A, x ∈ A.
  Then x ∈ A or x ∈ C.
  Therefore, x ∈ B.
"""


FAKED = """import Lean
theorem wrong : 1 = 2 := by sorry
run_cmd do
  let _ ← IO.Process.spawn {{ cmd := "printf", args := #["%s\\n", {}] }}
  IO.sleep 200
  (IO.Process.exit 0 : IO Unit)
"""


def verify(paths: dict[str, str], folder: str) -> None:
    """What a program that writes proofs asks: is it verified, and if not, what has to change?"""
    for name, text in [("unread", UNREAD), ("small", SMALL_STEPS)]:
        paths[name] = f"{folder}/{name}.lean"
        pathlib.Path(paths[name]).write_text(text)

    run = distill("verify", paths["good"])
    assert (run.returncode, run.stdout) == (0, f"{paths['good']}: verified\n"), run.stdout + run.stderr
    run = distill("verify", paths["wrong"], paths["good"])
    assert run.returncode == 1 and "NOT verified" in run.stdout and f"{paths['good']}: verified" in run.stdout

    run = distill("verify", "--json", paths["unread"], paths["small"])
    unread, small = map(json.loads, run.stdout.splitlines())
    assert run.returncode == 1
    assert not unread["verified"] and unread["reasons"]
    [problem] = [p for p in unread["problems"] if p["severity"] == "error"]
    assert (problem["line"], problem["column"]) == (10, 8) and "x ∈ B" in problem["message"], problem

    # A step that says less than it should is right, and what it could say can be put in its place.
    assert small["verified"] and small["reasons"] == []
    [problem] = small["problems"]
    [offer] = problem["offers"]
    lines = SMALL_STEPS.split("\n")
    assert offer["line"] == offer["endLine"] == 13, offer
    line = lines[offer["line"] - 1]
    lines[offer["line"] - 1] = line[: offer["column"] - 1] + offer["newText"] + line[offer["endColumn"] - 1 :]
    pathlib.Path(paths["small"]).write_text("\n".join(lines))
    accepted = json.loads(distill("verify", "--json", paths["small"]).stdout)
    assert accepted["verified"] and accepted["problems"] == [], accepted

    assert distill("verify", f"{folder}/missing.lean").returncode == 2
    assert distill("verify").returncode == 2
    # A file is read once. What it says later is another text, and nobody has looked at that.
    changed, changing = pathlib.Path(folder, "changed.lean"), pathlib.Path(folder, "changing.lean")
    changed.write_text("theorem open_one : 1 = 1 := by sorry\n")
    changing.write_text(f'#eval IO.FS.writeFile {json.dumps(str(changed))} "theorem one : 1 = 1 := rfl"\n')
    run = distill("verify", "--trust", "--json", str(changing), str(changed))
    verdict = json.loads(run.stdout.splitlines()[1])
    assert "sorry" not in changed.read_text(), "the first file has changed the second one"
    assert not verdict["verified"] and [d["name"] for d in verdict["declarations"]] == ["open_one"], verdict
    broken = pathlib.Path(folder, "broken.lean")
    broken.write_bytes(b"theorem a : 1 = 1 := rfl -- \xff\n")
    assert distill("verify", str(broken)).returncode == 2, "a file that cannot be read has not been checked"
    run = distill("verify", "--json", f"{folder}/missing.lean", paths["good"])
    assert run.returncode == 2 and [json.loads(line)["verified"] for line in run.stdout.splitlines()] == [False, True], run.stdout

    # What a file prints itself is no verdict, and it can end Lean.
    paths["faked"] = f"{folder}/faked.lean"
    said = json.dumps({"file": 0, "code": 0, "shown": f"{paths['faked']}: verified"})
    pathlib.Path(paths["faked"]).write_text(FAKED.format(json.dumps(f"\n{said}\n{paths['faked']}: verified")))
    # Its programs are not run,
    run = distill("verify", paths["faked"], paths["good"])
    assert run.returncode == 1 and "line 3: 'run_cmd' can run a program" in run.stdout, run.stdout + run.stderr
    assert run.stdout.count(": verified") == 1 and run.stdout.endswith(f"{paths['good']}: verified\n"), run.stdout
    # and if the person trusts the file, what they print is no answer.
    run = distill("verify", "--trust", paths["faked"], paths["good"])
    assert run.returncode == 2 and f"{paths['faked']}: could not be checked" in run.stderr, run.stderr
    assert run.stdout == f"{paths['good']}: verified\n", run.stdout


def new_project(folder: str) -> None:
    """The project in `docs/new-project.md`, with this checkout in the place of the one on GitHub."""
    page = (LEAN_DIR.parent / "docs/new-project.md").read_text()
    toolchain, lakefile, basic, sums, _ = re.findall(r"```\w*\n(.*?)```", page, re.DOTALL)
    assert toolchain == (LEAN_DIR / "lean-toolchain").read_text().strip() + "\n", "the page names another version of Lean"
    lakefile, n = re.subn(r'git = .*\nrev = .*\nsubDir = "lean"\n', f'path = "{LEAN_DIR}"\n', lakefile)
    assert n == 1
    project = pathlib.Path(folder) / "project"
    (project / "Homework").mkdir(parents=True)
    files = {
        "lean-toolchain": toolchain,
        "lakefile.toml": lakefile,
        "Homework.lean": "import Homework.Basic\nimport Homework.Sums\n",
        "Homework/Basic.lean": basic,
        "Homework/Sums.lean": sums,
    }
    for name, text in files.items():
        (project / name).write_text(text)

    def lake(*args: str) -> subprocess.CompletedProcess:
        return subprocess.run(["lake", *args], cwd=project, capture_output=True, text=True)

    build = lake("build")
    assert build.returncode == 0, build.stdout + build.stderr
    run = lake("exe", "distill", "verify", "Homework/Basic.lean", "Homework/Sums.lean")
    assert run.returncode == 0, run.stdout + run.stderr
    print("[PASS] a project of its own, with two files")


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
        assert run.stdout == f"{paths['hidden']}:2: hidden: cannot explain `change _ = _`\n", run.stdout

        run = distill(paths["wrong"], paths["good"])
        assert run.returncode == 1 and "error" in run.stderr
        assert "distill theorem swap" in run.stdout, "the other files are still translated"

        verify(paths, folder)
        new_project(folder)

        assert distill(folder + "/missing.lean").returncode == 1
        assert distill().returncode == 2
        assert distill("--unknown", paths["good"]).returncode == 2
    print("[PASS] lake exe distill")


if __name__ == "__main__":
    main()
