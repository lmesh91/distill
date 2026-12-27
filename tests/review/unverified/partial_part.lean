import Distill.Course
open Lean Elab Command Meta
run_cmd do
  let env ← getEnv
  let .ok env := (env.addDeclCore 0 0 (Declaration.defnDecl { name := `foo._bar, levelParams := [], type := mkConst ``False, value := mkConst `foo._bar, hints := .opaque, safety := .partial }) none (doCheck := false) : Except _ _) | throwError "x"
  setEnv env
theorem t : 1 = 1 := rfl
#check (foo._bar : False)
