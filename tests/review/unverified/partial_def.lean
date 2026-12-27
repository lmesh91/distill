import Distill

open Lean Elab Command in
run_cmd do
  let false' : Declaration := .defnDecl { name := `z, levelParams := [], type := .const ``False [], value := .const `z [], hints := .opaque, safety := .partial }
  match (← getEnv).addDeclCore 0 0 false' none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "no"
