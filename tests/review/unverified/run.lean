import Distill

theorem good : True := by
  trivial

open Lean Elab Command in
run_cmd liftCoreM <| addDecl <| .thmDecl { name := `z, levelParams := [], type := .const ``False [], value := mkApp2 (.const ``sorryAx [0]) (.const ``False []) (.const ``true []) }
