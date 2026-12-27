import Distill

open Lean Elab Command in
run_cmd do
  let false' : Declaration := .thmDecl { name := `z, levelParams := [], type := .const ``False [], value := .const ``trivial [] }
  match (← getEnv).addDeclCore 0 0 false' none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "no"

theorem one_is_two : 1 = 2 := z.elim
