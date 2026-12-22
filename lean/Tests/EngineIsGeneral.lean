import Distill.Engine

/-!
# The core has no mathematics of its own

A library such as the one for Mathlib imports `Distill.Engine`, and brings its own `Set`.
-/

run_cmd do
  let env ← Lean.getEnv
  for module in env.header.moduleNames do
    if (`Distill.Library).isPrefixOf module || (`Distill.Levels).isPrefixOf module then
      throwError "the core imports {module}"
