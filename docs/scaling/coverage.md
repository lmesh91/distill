# Coverage

<!-- baseline: sentences = 441, statements = 31, proofs = 24, theorems explained = 2617, declarations stated = 121, gallery sentences without a mistake = 530 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse.

## English that is read

Of the sentences in `scripts/survey/corpus`, **468 of 531 (88%)** are understood as their author meant them, and 0 are misread. 42 of 78 (53%) of the theorems can be stated in the author's words, and 59 of 78 (75%) of their proofs check without a change.

| Topic          | Sentences        |
| -------------- | ---------------- |
| algebra        | 6 of 15 (40%)    |
| analysis       | 22 of 27 (81%)   |
| cardinality    | 2 of 4 (50%)     |
| contradiction  | 4 of 7 (57%)     |
| contrapositive | 9 of 10 (90%)    |
| counting       | 4 of 10 (40%)    |
| direct         | 45 of 54 (83%)   |
| disproof       | 7 of 7 (100%)    |
| functions      | 29 of 32 (90%)   |
| iff            | 14 of 14 (100%)  |
| induction      | 23 of 23 (100%)  |
| logic          | 53 of 61 (86%)   |
| moves          | 161 of 170 (94%) |
| numbers        | 20 of 21 (95%)   |
| relations      | 17 of 18 (94%)   |
| sets           | 52 of 58 (89%)   |

| What a sentence needs | Sentences       |
| --------------------- | --------------- |
| adjective             | 71 of 76 (93%)  |
| claim                 | 50 of 51 (98%)  |
| introduce             | 47 of 50 (94%)  |
| quantifiers           | 35 of 38 (92%)  |
| arithmetic            | 27 of 33 (81%)  |
| definition            | 25 of 31 (80%)  |
| obtain                | 25 of 30 (83%)  |
| contradiction         | 23 of 27 (85%)  |
| phrase                | 17 of 25 (68%)  |
| induction             | 23 of 23 (100%) |
| negation              | 17 of 18 (94%)  |
| connectives           | 15 of 16 (93%)  |
| both directions       | 15 of 15 (100%) |
| noun phrase           | 9 of 15 (60%)   |
| contrapositive        | 11 of 12 (91%)  |
| subset                | 12 of 12 (100%) |
| membership            | 12 of 12 (100%) |
| biconditional         | 9 of 11 (81%)   |
| conditional           | 8 of 11 (72%)   |
| both inclusions       | 7 of 11 (63%)   |
| goal                  | 10 of 10 (100%) |
| finish                | 9 of 9 (100%)   |
| cases                 | 8 of 8 (100%)   |
| reduce                | 6 of 7 (85%)    |
| finite sets           | 1 of 7 (14%)    |
| counterexample        | 7 of 7 (100%)   |
| notation              | 6 of 6 (100%)   |
| rewrite               | 2 of 6 (33%)    |
| witness               | 4 of 6 (66%)    |
| unfold                | 4 of 5 (80%)    |
| equality              | 4 of 5 (80%)    |
| operations in words   | 3 of 3 (100%)   |
| noun                  | 2 of 2 (100%)   |

## Lean that is explained

Of the theorems in these files of Lean's own library, **2617 of 3068 (85%)** have no step that is shown as Lean. Of the other declarations, 121 of 339 (35%) are stated without Lean syntax.

| File                           | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| ------------------------------ | ------------------ | ------------------------- | --------- | ------------ |
| `Init/Core.lean`               | 177 of 191 (92%)   | 69 of 178 (38%)           | 3581      | 2115         |
| `Init/PropLemmas.lean`         | 202 of 258 (78%)   | 1 of 10 (10%)             | 1398      | 3943         |
| `Init/Classical.lean`          | 28 of 31 (90%)     | 0 of 13 (0%)              | 361       | 458          |
| `Init/Data/Function.lean`      | 22 of 23 (95%)     | 8 of 8 (100%)             | 382       | 320          |
| `Init/Data/Prod.lean`          | 13 of 13 (100%)    | 3 of 3 (100%)             | 247       | 1093         |
| `Init/Data/Nat/Basic.lean`     | 266 of 299 (88%)   | 7 of 32 (21%)             | 2155      | 3179         |
| `Init/Data/Nat/Dvd.lean`       | 33 of 37 (89%)     | 0 of 1 (0%)               | 398       | 681          |
| `Init/Data/Nat/Gcd.lean`       | 91 of 104 (87%)    | 1 of 6 (16%)              | 1012      | 1316         |
| `Init/Data/Int/Lemmas.lean`    | 122 of 144 (84%)   | 0 of 7 (0%)               | 1490      | 5333         |
| `Init/Data/Int/Order.lean`     | 349 of 372 (93%)   | 2 of 13 (15%)             | 3644      | 10982        |
| `Init/Data/Option/Lemmas.lean` | 289 of 414 (69%)   | 6 of 10 (60%)             | 4888      | 16724        |
| `Init/Data/List/Sublist.lean`  | 201 of 231 (87%)   | 0 of 10 (0%)              | 3366      | 15028        |
| `Init/Data/List/Pairwise.lean` | 55 of 66 (83%)     | 0 of 0 (0%)               | 1179      | 4096         |
| `Init/Data/Array/Lemmas.lean`  | 710 of 823 (86%)   | 2 of 5 (40%)              | 15897     | 61021        |
| `Init/Data/Order/Lemmas.lean`  | 59 of 62 (95%)     | 22 of 43 (51%)            | 1213      | 3874         |

The 615 steps that are shown as Lean:

| Kind          | Steps | Example                                                                                                            |
| ------------- | ----- | ------------------------------------------------------------------------------------------------------------------ |
| `term`        | 211   | `HEq.rec (HEq.refl a) h`                                                                                           |
| `split`       | 119   | `split <;> simp_all`                                                                                               |
| `rw`          | 57    | `rw [iff_true]`                                                                                                    |
| `tactic       | `     | 35                                                                                                                 | `\| 0 => rfl \| n+1 => congrArg succ (Nat.zero_add n)` |
| `cases`       | 26    | `cases h with`                                                                                                     |
| `induction`   | 21    | `induction q using Quot.ind`                                                                                       |
| `refine`      | 21    | `refine ⟨fun h => ?_, (· ▸ rfl)⟩`                                                                                  |
| `congr`       | 16    | `congr`                                                                                                            |
| `term: fun`   | 15    | `funext fun x => funext fun x_1 => funext fun succ => funext fun t => Nat.recOn t rfl fun n ih => congrArg (suc…`  |
| `suffices`    | 14    | `suffices @ite _ p h x y = @ite _ p h' x y by simp [this]`                                                         |
| `let`         | 13    | `let U (x : Prop) : Prop := x = True ∨ p let V (x : Prop) : Prop := x = False ∨ p have exU : ∃ x, U x := ⟨True,…`  |
| `apply`       | 12    | `apply Nat.noConfusion`                                                                                            |
| `conv`        | 7     | `conv => lhs; rw [← Nat.div_mul_cancel (gcd_dvd_left n m)]`                                                        |
| `constructor` | 7     | `constructor <;> refine fun ⟨h, h'⟩ => ⟨h, h'.imp fun h' => ?_⟩`                                                   |
| `match`       | 4     | `match h : n - m with \| 0 => have ⟨k, h⟩ := Nat.le.dest (Nat.le_of_sub_eq_zero h) rw [h.symm, Nat.add_sub_cance…` |
| `by_cases`    | 4     | `by_cases h : j < xs.size <;> simp [ne, h]`                                                                        |
| `rintro`      | 4     | `rintro rfl`                                                                                                       |
| `intro`       | 3     | `intro h ⟨h₁,h₂⟩`                                                                                                  |
| `have`        | 3     | `have ⟨x, h⟩ := h`                                                                                                 |
| `norm_cast`   | 3     | `norm_cast`                                                                                                        |
| `simpa`       | 3     | `simpa using! get_dite (p := p) (fun _ => b) (by simpa using h)`                                                   |
| `focus`       | 2     | `focus`                                                                                                            |
| `try`         | 2     | `try dsimp`                                                                                                        |
| `subst`       | 2     | `subst a`                                                                                                          |
| `injection`   | 2     | `injection hl₃ with _ hl₄`                                                                                         |

## What a reader would stumble over

Of the 536 statements and steps that Distill shows for `scripts/survey/gallery`, 6 have something that is not mathematical English.

| Mistake                | Times |
| ---------------------- | ----- |
| formula is not typeset | 6     |
