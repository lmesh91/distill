import Lean

/-!
# Small changes of an expression

Every way to change a statement in one place that the tests know: another variable, another order of the quantifiers, an
assumption less, another operation or number, another visibility. `Tests/Mutations.lean` and `Tests/StepMutations.lean` use
them to see whether anybody notices.
-/

namespace Distill.Tests

open Lean

/-- One way to change an expression, with what it is called. -/
abbrev Change := String × Expr

partial def changes (e : Expr) (types : List Expr := []) : List Change :=
  let inside : List Change := match e with
    | .app f a => (changes f types).map (fun (w, f) => (w, .app f a)) ++ (changes a types).map (fun (w, a) => (w, .app f a))
    | .lam x t b i => (changes t types).map (fun (w, t) => (w, .lam x t b i)) ++
        (changes b (t :: types)).map (fun (w, b) => (w, .lam x t b i))
    | .forallE x t b i => (changes t types).map (fun (w, t) => (w, .forallE x t b i)) ++
        (changes b (t :: types)).map (fun (w, b) => (w, .forallE x t b i))
    | .mdata d e => (changes e types).map fun (w, e) => (w, .mdata d e)
    | _ => []
  let operation : List Change := match e.getAppFnArgs with
    | (``HAdd.hAdd, #[.const ``Nat [], _, _, _, a, b]) => [("operation", mkNatMul a b)]
    | (``LT.lt, #[.const ``Nat [], _, a, b]) => [("operation", mkNatLE a b)]
    | (``OfNat.ofNat, #[.const ``Nat [], .lit (.natVal n), _]) => [("number", mkNatLit (n + 1))]
    | _ => []
  let here : List Change := match e with
    -- Another variable of the same type: what happens if a name is taken for another one.
    | .bvar i => types.zipIdx.filterMap fun (t, j) =>
        if j != i && (types[i]?).any (fun s => s.isConst && s == t) then some ("variable", .bvar j) else none
    | .const ``And [] => [("operation", .const ``Or [])]
    | .forallE x t b i =>
      (if !b.hasLooseBVar 0 then [("assumption", b.lowerLooseBVars 1 1)] else []) ++
      (if i == .default then [("visibility", .forallE x t b .implicit)] else []) ++
      (match b with
        | .forallE y s c j => if s.hasLooseBVar 0 then [] else
          [("order", .forallE y (s.lowerLooseBVars 1 1) (.forallE x (t.liftLooseBVars 0 1) (swap c) i) j)]
        | .app (.app (.const ``Exists ls) s) (.lam y _ c j) => if s.hasLooseBVar 0 then [] else
          let s := s.lowerLooseBVars 1 1
          [("order", mkApp2 (.const ``Exists ls) s (.lam y s (.forallE x (t.liftLooseBVars 0 1) (swap c) i) j))]
        | _ => [])
    | _ => []
  operation ++ here ++ inside
where
  /-- `e` after its two innermost binders have changed places. -/
  swap (e : Expr) : Expr :=
    let xs := #[.fvar ⟨`mutation0⟩, .fvar ⟨`mutation1⟩]
    ((e.instantiate xs).liftLooseBVars 0 2).abstract xs

end Distill.Tests
