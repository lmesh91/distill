import Distill

/-!
# Words are text, and formulas are mathematics

- A statement that introduces nothing is just its claim, without "Then".
- A statement written by Distill is read back as the same statement.
- No formula has a word such as "for every" in it, and no words have a symbol such as `∈` in them,
  in statements, steps, details and goals.
-/

namespace Distill.Tests.WordsAndFormulas

open Lean Meta Elab Command Distill Distill.Core

private structure Outcome where
  state : Command.State
  inspection : DocumentInspection
  errors : List (Nat × String)

private def run (env : Environment) (src : String) : IO Outcome := do
  let cs := { Command.mkState env {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext src "words.lean") {} cs
  let state := s.commandState
  let errors ← (state.messages.toList.filter (·.severity == .error)).mapM fun m => do
    return (m.pos.line, (← m.data.toString).trimAscii.toString)
  let inspection ← inspectTreesWithMessages state.infoState.trees.toArray state.messages
  return { state, inspection, errors }

private def expect (cond : Bool) (msg : String) : CommandElabM Unit :=
  unless cond do throwError msg

/-- The text with its formulas between `⟦` and `⟧`. -/
private partial def show_ (text : RichText) : String :=
  String.join <| text.toList.map fun
    | .text s | .code s => s
    | .math s .. => s!"⟦{s}⟧"
    | .atom _ children => show_ children

/-! ## Statements -/

private def closed : String := "
open Distill
theorem sum : 1 + 1 = 2 := rfl
theorem witness : ∃ n : Nat, n = 0 := ⟨0, rfl⟩
theorem integers : (1 : Int) + 1 = 2 := rfl
theorem integer : ∃ n : Int, n = 0 := ⟨0, rfl⟩
theorem increasing : ∃ f : Nat → Nat, ∀ n, f n > n := ⟨fun n => n + 1, Nat.lt_succ_self⟩
theorem both : 1 = 1 ∧ 2 = 2 := ⟨rfl, rfl⟩
theorem negated : ¬ (1 = 2) := by decide
theorem empty_sets {α : Type} : (∅ : Set α) ⊆ ∅ := fun _ h => h
theorem empty_lists {α : Type} : ([] : List α) = [] := rfl
theorem inhabited {α : Type} [Inhabited α] : ∃ x : α, x = x := ⟨default, rfl⟩
theorem defaults {α : Type} [Inhabited α] : (default : α) = default := rfl
theorem types {α β : Type} (h : α = β) : β = α := h.symm
theorem every (n : Nat) : n = n := rfl
theorem supposed (h : 1 = 2) : 2 = 1 := h.symm
theorem small : 0 < 1 := by decide
example : 2 + 2 = 4 := by rfl"

/-- What the statements above say. -/
private def expected : List (String × String) := [
  ("sum", "⟦1 + 1 = 2⟧."),
  ("witness", "There exists a natural number ⟦n⟧ such that ⟦n = 0⟧."),
  ("integers", "⟦(1 + 1 : Int) = 2⟧."),
  ("integer", "There exists an integer ⟦n⟧ such that ⟦n = 0⟧."),
  ("increasing", "There exists a function ⟦f⟧ from ⟦Nat⟧ to ⟦Nat⟧ such that for every natural number ⟦n⟧, ⟦f n > n⟧."),
  ("both", "⟦1 = 1⟧ and ⟦2 = 2⟧."),
  ("negated", "⟦¬1 = 2⟧."),
  ("empty_sets", "Let ⟦α⟧ be a type. Then ⟦(∅ : Set α) ⊆ ∅⟧."),
  ("empty_lists", "Let ⟦α⟧ be a type. Then ⟦([] : List α) = []⟧."),
  ("every", "Let ⟦n⟧ be a natural number. Then ⟦n = n⟧."),
  ("supposed", "Suppose that ⟦1 = 2⟧. Then ⟦2 = 1⟧."),
  ("small", "⟦0 < 1⟧."),
  ("_example", "⟦2 + 2 = 4⟧.")]

run_cmd do
  let env ← getEnv
  let o ← run env closed
  expect o.errors.isEmpty s!"unexpected errors: {o.errors}"
  for (name, text) in expected do
    let some d := o.inspection.declarations.find? (·.declName == name) | throwError "no {name}"
    let said := show_ (d.statement?.getD #[])
    expect (said == text) s!"{name} reads '{said}', not '{text}'"
  for d in o.inspection.declarations do
    let header := d.englishText
    let back ← run env s!"open Distill Distill.English\nnamespace Back\n{header}\nproof\n  Proof omitted."
    expect back.errors.isEmpty s!"cannot read what was written:\n{header}\n{back.errors}"
    if d.role == "example" then continue
    let type (o : Outcome) (name : Name) : Expr :=
      ((o.state.env.find? name).map fun c =>
        c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => .zero)).getD default
    let some name := back.inspection.declarations[0]?.map (·.declName.toName) | throwError "nothing read"
    let same ← liftTermElabM <| withEnv back.state.env do
      isDefEq (type o d.declName.toName) (type back name)
    expect same s!"read back as something else:\n{header}"

-- What an author may write.
run_cmd do
  let env ← getEnv
  for (claim, lean) in [
      ("1 + 1 = 2.", "1 + 1 = 2"), ("Then 1 + 1 = 2.", "1 + 1 = 2"),
      ("There exists n such that n = 5.", "∃ n, n = 5"),
      ("For every n, if n > 5 then n ≠ 5.", "∀ (n : Nat), n > 5 → n ≠ 5"),
      ("If 1 = 2 then 2 = 1.", "1 = 2 → 2 = 1"),
      ("1 = 1 and 2 = 2.", "1 = 1 ∧ 2 = 2"),
      ("Let P be a proposition.\n  P implies P.", "∀ (P : Prop), P → P")] do
    for role in ["distill theorem said", "distill lemma said", "distill example"] do
      let o ← run env s!"open Distill.English\n{role}\n  {claim}\nproof\n  Proof omitted."
      expect o.errors.isEmpty s!"'{role}: {claim}' cannot be read: {o.errors}"
      if role.endsWith "example" then continue
      let some c := o.state.env.find? `said | throwError "'{claim}' states nothing"
      let read := (← liftTermElabM (ppExpr c.type)).pretty
      expect (read == lean) s!"'{claim}' was read as {read}"

-- Nothing that the author wrote is dropped.
run_cmd do
  let o ← run (← getEnv) "open Distill.English
distill theorem two_claims
  1 + 1 = 2.
  Then 1 + 1 = 3.
proof
  Proof omitted."
  expect (o.errors.any fun (line, e) => line == 4 && e.startsWith "a statement has one conclusion")
    s!"a second conclusion was not reported: {o.errors}"

/-! ## Steps, details and goals -/

private def wordsOfEnglish : List String :=
  ["for", "every", "all", "there", "exists", "such", "that", "if", "then", "and", "or", "not", "iff",
   "is", "be", "since", "because", "we", "by"]

private def symbols : List Char := "∀∃→↔∧∨¬∈∉⊆∩∪=≠<>≤≥".toList

/-- What is wrong with how `text` tells words from formulas. -/
private partial def mixedUp (text : RichText) : Option String :=
  text.toList.findSome? fun
    | .text s => if s.toList.any symbols.contains then some s!"words with a symbol: '{s}'" else none
    | .math s .. =>
      let names := (s.split fun c => !(c.isAlphanum || c == '_')).toStringList
      if names.any wordsOfEnglish.contains then some s!"formula with a word: '{s}'" else none
    | .code _ => none
    | .atom info children => mixedUp children <|> do
      let summary ← info.summary?
      if info.kind == .hypothesis && (summary.splitOn "$").length != 3 then
        some s!"hover '{summary}'" else none

private partial def textsOf (step : InteractiveStep) : List RichText :=
  step.text :: step.children.toList.flatMap textsOf

private def goalsOf (o : Outcome) : IO (List RichText) := do
  let mut out := []
  for tree in o.state.infoState.trees do
    let nodes := tree.collectNodesBottomUp fun ctx info _ acc => match info with
      | .ofTacticInfo t => t.goalsBefore.map (ctx, t.mctxBefore, ·) ++ acc
      | _ => acc
    for (ctx, mctx, goal) in nodes do
      if let some g ← Informalize.renderGoalContext ctx mctx goal then
        out := g.targetEnglish :: g.englishSummary :: g.englishItems.toList.map (·.text) ++ out
  return out

private def survey : String := "open Distill
theorem s01 : 1 + 1 = 2 := rfl
theorem s02 : ∃ n : Nat, n = 0 := ⟨0, rfl⟩
theorem s03 : ∀ n : Nat, n = n := fun n => rfl
theorem s05 {α : Type} [Inhabited α] : ∃ x : α, x = x := ⟨default, rfl⟩
example : 2 + 2 = 4 := rfl
theorem s06 : ∀ P : Prop, P → P := fun P h => h
theorem s07 : ¬ False := fun h => h
theorem s08 : ∀ P Q : Prop, P ∧ Q → Q ∧ P := fun P Q h => ⟨h.2, h.1⟩
theorem s09 : ∀ P Q : Prop, (P ↔ Q) → (Q ↔ P) := fun P Q h => h.symm
theorem s10 : True ∨ False := Or.inl trivial
theorem s11 (P Q : Prop) (h : P → Q) (hq : ¬ Q) : ¬ P := by
  intro hp
  exact hq (h hp)
theorem s12 (P Q R : Prop) (h : P → Q → R) : P ∧ Q → R := by
  intro hpq
  exact h hpq.1 hpq.2
theorem s13 {α : Type} (A B : Set α) (h : ∀ x ∈ A, x ∈ B) : A ⊆ B := by
  intro x hx
  exact h x hx
theorem s14 {α : Type} (A B : Set α) (h : ∃ x, x ∈ A ∧ x ∈ B) : ∃ x, x ∈ B := by
  rcases h with ⟨x, hA, hB⟩
  exact ⟨x, hB⟩
theorem s15 {α : Type} (A B : Set α) (h : ∃ x ∈ A, x ∈ B) : ∃ x ∈ B, x ∈ A := by
  obtain ⟨x, hA, hB⟩ := h
  exact ⟨x, hB, hA⟩
theorem s19 (P Q : Prop) : P ∨ Q → Q ∨ P := by
  intro h
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq
theorem s20 (P Q : Prop) (h : ¬ P ∨ Q) (hp : P) : Q := by
  rcases h with hnp | hq
  · exact absurd hp hnp
  · exact hq
theorem s21 (P : Nat → Prop) (h : ∀ n, P n) : ∃ n, P n := ⟨0, h 0⟩
theorem s22 (P Q : Nat → Prop) (h : ∀ n, P n → Q n) (h2 : ∃ n, P n) : ∃ n, Q n := by
  rcases h2 with ⟨n, hn⟩
  exact ⟨n, h n hn⟩
theorem s23 (R : Nat → Nat → Prop) (h : ∃ n, ∀ m, R n m) : ∀ m, ∃ n, R n m := by
  intro m
  rcases h with ⟨n, hn⟩
  exact ⟨n, hn m⟩
theorem s24 (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := h.mp hp
theorem s25 (P Q : Prop) (h1 : P → Q) (h2 : Q → P) : P ↔ Q := by
  constructor
  · exact h1
  · exact h2
theorem s26 (f : Nat → Nat) (h : ∀ x y, f x = f y → x = y) : ∀ x y, x ≠ y → f x ≠ f y := by
  intro x y hxy he
  exact hxy (h x y he)
theorem s27 (P Q R : Prop) (h : (P → Q) ∧ (Q → R)) : P → R := by
  intro hp
  have hq : Q := h.1 hp
  exact h.2 hq
theorem s28 (P : Nat → Prop) (h : ¬ ∃ n, P n) : ∀ n, ¬ P n := by
  intro n hn
  exact h ⟨n, hn⟩
theorem s29 (P Q : Prop) : (P → Q) → (¬ Q → ¬ P) := by
  intro h hq hp
  have hq' : Q := h hp
  exact hq hq'
theorem s31 (P : Nat → Prop) (h : ∀ n, n > 0 → P n ∧ P (n + 1)) : P 2 := by
  have key : ∀ n, n > 0 → P n := fun n hn => (h n hn).1
  exact key 2 (by decide)
theorem s32 (P Q : Nat → Prop) (h : ∀ n, P n ∨ Q n) (h2 : ∀ n, ¬ P n) : ∀ n, Q n := by
  intro n
  rcases h n with hp | hq
  · exact absurd hp (h2 n)
  · exact hq
theorem s34 : (∃ x : Nat, x > 3) ∧ ¬ (∀ x : Nat, x > 3) := by
  constructor
  · exact ⟨4, by decide⟩
  · intro h
    exact absurd (h 0) (by decide)
theorem s35 (P Q : Prop) (h : P → ¬ Q) : Q → ¬ P := fun hq hp => h hp hq
theorem s36 (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  constructor
  · rintro ⟨hp, hq | hr⟩
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hp, hr⟩
  · intro h
    rcases h with h | h
    · exact ⟨h.1, Or.inl h.2⟩
    · exact ⟨h.1, Or.inr h.2⟩
theorem s37 (f : Nat → Nat) (h : ∀ y, ∃ x, f x = y) : ∃ x, f x = 3 := h 3
theorem s38 (P Q : Prop) (h : (P ∧ ¬ Q) → False) (hp : P) : ¬ ¬ Q := by
  intro hq
  apply h
  exact ⟨hp, hq⟩
theorem s39 (P : Nat → Nat → Prop) (h : ∀ x y, P x y ↔ P y x) : P 1 2 → P 2 1 := by
  intro h12
  exact (h 1 2).mp h12
theorem s41 {α : Type} (A B : Set α) (h : A ∩ B = ∅) (x : α) (hA : x ∈ A) : x ∉ B := by
  intro hB
  have : x ∈ A ∩ B := ⟨hA, hB⟩
  rw [h] at this
  exact this
theorem s42 : ∃ f : Nat → Nat, ∀ n, f n > n := ⟨fun n => n + 1, fun n => Nat.lt_succ_self n⟩
theorem s43 : (1 = 1) ∧ (2 = 2) := ⟨rfl, rfl⟩
theorem subsets {α : Type} (A B C : Set α) (h : ∀ x, x ∈ C → x ∈ A ∧ x ∈ B) : C ⊆ A ∩ B := by
  intro x hx
  exact h x hx
theorem equal {α : Type} (A B : Set α) (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  ext x hx
  · exact (h x).mp hx
  · exact (h x).mpr hx

open Distill.English
distill theorem parts of an intersection
  Let A, B, and C be sets.
  Suppose that C ⊆ A ∩ B.
  Then for every x, if x ∈ C then x ∈ A and x ∈ B.
proof
  Let x ∈ C.
  Because C ⊆ A ∩ B and x ∈ C, we have that x ∈ A ∩ B by the definition of subset.
  Therefore, x ∈ A and x ∈ B by the definition of intersection.

distill theorem intersection is a subset
  Let A and B be sets.
  Then A ∩ B ⊆ A.
proof
  Let x ∈ A ∩ B.
  Therefore, x ∈ A.

distill theorem swapping
  Let P and Q be propositions.
  Suppose that P ∨ Q.
  Then Q ∨ P.
proof
  Since P ∨ Q, we consider two cases.
  Case P holds.
    Since P, Q ∨ P.
  Case Q holds.
    Since Q, Q ∨ P."

run_cmd do
  let o ← run (← getEnv) survey
  expect o.errors.isEmpty s!"unexpected errors: {o.errors}"
  let mut texts := (← goalsOf o).toArray
  for d in o.inspection.declarations do
    if d.role == "theorem" then texts := texts ++ d.statement?.toArray ++ d.steps.toList.flatMap textsOf
  expect (texts.size > 200) s!"only {texts.size} texts"
  for text in texts do
    if let some problem := mixedUp text then throwError "{problem}\n  in {show_ text}"
  -- The two ways to unfold a definition, from Lean and from English, say the same.
  let detail (name : String) : Option String := do
    let d ← o.inspection.declarations.find? (·.declName == name)
    return show_ (← (← d.steps[0]?).children[0]?).text
  let unfolded (set : String) :=
    some s!"By the definition of subset, it suffices to show that for every ⟦x ∈ {set}⟧, "
  expect (detail "subsets" == (unfolded "C").map (· ++ "⟦x ∈ A ∩ B⟧.")) s!"from Lean: {detail "subsets"}"
  expect (detail "intersection_is_a_subset" == (unfolded "A ∩ B").map (· ++ "⟦x ∈ A⟧."))
    s!"from English: {detail "intersection_is_a_subset"}"

end Distill.Tests.WordsAndFormulas
