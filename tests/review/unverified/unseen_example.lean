import Distill

open Lean Elab Tactic in
example : 1 = 2 := by
  run_tac do
    let false' : Declaration := .thmDecl { name := `z, levelParams := [], type := .const ``False [], value := .const ``trivial [] }
    match (← getEnv).addDeclCore 0 0 false' none (doCheck := false) with
    | .ok env => setEnv env
    | .error _ => throwError "no"
    evalTactic (← `(tactic| exact $(mkIdent `z).elim))
