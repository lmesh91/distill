import Tests.Reasons

/-!
# Better no explanation than a wrong one

Distill once explained these proofs of Lean's library with sentences that were false or left something out. A step like this may be
shown as Lean, but what was wrong about it may not come back.
-/

namespace Distill.Tests.HonestRefusals

open Lean Elab Command Distill Distill.Core

/-- A proof, and what its explanation may not say. -/
private def samples : List (String × List String) := [
  -- It sufficed to show nothing.
  ("def f : Nat → Bool | 0 => true | n + 1 => f n\ntheorem beq_refl' (a : Nat) : f a = true := by\n  induction a with simp [f]\n  | succ a ih => simp [ih]",
    ["to show that ."]),
  -- The case `0, 0` and the case `i + 1, 0` were settled by `contradiction`, and never mentioned.
  ("open List Nat in\ntheorem pairwise' {l : List α} : Pairwise R l ↔\n    ∀ (i j : Nat) (_hi : i < l.length) (_hj : j < l.length) (_hij : i < j), R l[i] l[j] := by\n  induction l with | nil => simp | cons a l ihl =>\n  simp only [pairwise_cons, length_cons, mem_iff_getElem, ihl, forall_exists_index,\n    forall_comm (α := α), forall_apply_eq_imp_iff]\n  refine ⟨fun ⟨h0, hs⟩ => ?_, fun h => ?_⟩\n  · rintro (_ | i) (_ | j) hi hj hij <;> try contradiction\n    · apply h0\n    · apply hs; simpa [succ_lt_succ_iff] using hij\n  · simpa [succ_lt_succ_iff] using And.intro (fun j => h 0 (j + 1)) (fun i j => h (i + 1) (j + 1))",
    ["Case i = 0, 0 < l.length + 1, j + 1"]),
  -- Two cases were told as one. And what `simp` is made of is nothing for a reader.
  ("open Option in\ntheorem join_pfilter' {o : Option (Option α)} {p : (o' : Option α) → o = some o' → Bool} :\n    (o.pfilter p).join = o.pbind (fun o' ho' => if p o' ho' then o' else none) := by\n  cases o <;> simp <;> split <;> simp",
    ["Case o = none and", "of_eq_true", "Eq.trans", "congrFun", "eq_self"])]

run_cmd do
  let mut wrong := #[]
  for (source, forbidden) in samples do
    let doc ← Reasons.inspect s!"open Distill\n{source}"
    let text := "\n".intercalate (doc.declarations.toList.map fun d => d.fullEnglish?.getD "")
    if text.length < 100 then wrong := wrong.push s!"nothing is said about\n{source}"
    for words in forbidden do
      if (text.splitOn words).length > 1 then wrong := wrong.push s!"'{words}' is in\n{text}"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

end Distill.Tests.HonestRefusals
