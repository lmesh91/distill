import Lean

/-!
# What is known and to be shown, apart from the numbers that Lean gives

Lean numbers all variables in the order in which it makes them, so after an edit the same goal with the same facts has other numbers below the edit. Two goals
are the same `Situation` if their facts and objects have the same names, types and values, in the same order, and if the same is to be shown.
-/

namespace Distill.Core

open Lean Meta

structure Situation where
  /-- The names of the facts and objects, and their types and values. A variable is its place in this list. -/
  known : Array (Name × Expr × Option Expr)
  goal : Expr

/-- A name that Lean has made up has another number each time, and nothing can mention it. -/
def nameIn (d : LocalDecl) : Name :=
  d.userName.eraseMacroScopes ++ (if d.userName.hasMacroScopes then `hidden else .anonymous) ++ (if d.isImplementationDetail then `detail else .anonymous)

/-- The situation of `g` with its variables, or `none` if something in it is still open. -/
def Situation.of? (g : MVarId) : MetaM (Option (Situation × Array Expr)) := g.withContext do
  let decls := (← getLCtx).decls.toArray.filterMap id
  let xs := decls.map (·.toExpr)
  let closed (e : Expr) : MetaM Expr := return (← instantiateMVars e).abstract xs
  let known ← decls.mapM fun d => return (nameIn d, ← closed d.type, ← (if d.isLet then d.value? else none).mapM closed)
  let goal ← closed (← g.getType)
  let isOpen (e : Expr) := e.hasMVar || e.hasFVar
  -- What Lean has added for a part of a proof can be something else the next time, with the same name.
  let env ← getEnv
  let isPassing (e : Expr) := e.getUsedConstants.any fun c => c.isInternalDetail && !env.isImportedConst c
  if #[goal].append (known.flatMap fun (_, t, v?) => #[t] ++ v?.toArray) |>.any fun e => isOpen e || isPassing e then return none
  return some ({ known, goal }, xs)

def Situation.hash (s : Situation) : UInt64 :=
  s.known.foldl (init := s.goal.hash) fun h (x, t, _) => mixHash h (mixHash (Hashable.hash x) t.hash)

/-- With the names of bound variables, which a script can mention and a reader sees -/
def Situation.same (a b : Situation) : Bool :=
  a.goal.equal b.goal && a.known.size == b.known.size && (a.known.zip b.known).all fun ((x, t, v), (x', t', v')) =>
    x == x' && t.equal t' && match v, v' with
      | none, none => true
      | some v, some v' => v.equal v'
      | _, _ => false

end Distill.Core
