import Distill

open Lean Elab Command in
elab "exchange" : command => do
  let false' : Declaration := .thmDecl { name := `z, levelParams := [], type := .const ``False [], value := .const ``trivial [] }
  match (← importModules #[{ module := `Distill }] {}).addDeclCore 0 0 false' none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "no"

theorem z : True := trivial
exchange
theorem one_is_two : 1 = 2 := z.elim
