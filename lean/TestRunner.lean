/-- Test runner for `lake test`: builds `Tests` with `LEAN_ABORT_ON_PANIC=1`
matching production (`leanSandbox.ts`) and fails if any `PANIC` appears in output. -/
def main : IO UInt32 := do
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["build", "Tests"]
    env := #[("LEAN_ABORT_ON_PANIC", some "1")]
  }
  if !out.stdout.isEmpty then IO.print out.stdout
  if !out.stderr.isEmpty then IO.eprint out.stderr
  if out.exitCode != 0 then
    return out.exitCode
  if (out.stdout.splitOn "PANIC").length > 1 || (out.stderr.splitOn "PANIC").length > 1 then
    IO.eprintln "ERROR: PANIC detected in lake test output!"
    return 1
  return 0
