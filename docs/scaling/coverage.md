# Coverage

<!-- baseline: sentences = 427, statements = 31, proofs = 17, theorems explained = 2608, declarations stated = 121, gallery sentences without a mistake = 471 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse.

## English that is read

Of the sentences in `scripts/survey/corpus`, **427 of 528 (80%)** are understood as their author meant them, and 0 are misread. 31 of 71 (43%) of the theorems can be stated in the author's words, and 17 of 71 (23%) of their proofs check without a change.

| Topic          | Sentences        |
| -------------- | ---------------- |
| algebra        | 5 of 15 (33%)    |
| analysis       | 22 of 27 (81%)   |
| cardinality    | 2 of 4 (50%)     |
| contradiction  | 4 of 7 (57%)     |
| contrapositive | 6 of 10 (60%)    |
| counting       | 4 of 10 (40%)    |
| direct         | 33 of 51 (64%)   |
| disproof       | 0 of 7 (0%)      |
| functions      | 26 of 32 (81%)   |
| iff            | 12 of 14 (85%)   |
| induction      | 19 of 23 (82%)   |
| logic          | 53 of 61 (86%)   |
| moves          | 158 of 170 (92%) |
| numbers        | 19 of 21 (90%)   |
| relations      | 14 of 18 (77%)   |
| sets           | 50 of 58 (86%)   |

| What a sentence needs | Sentences       |
| --------------------- | --------------- |
| adjective             | 60 of 73 (82%)  |
| claim                 | 50 of 51 (98%)  |
| introduce             | 45 of 50 (90%)  |
| quantifiers           | 35 of 38 (92%)  |
| definition            | 19 of 31 (61%)  |
| arithmetic            | 14 of 30 (46%)  |
| obtain                | 21 of 30 (70%)  |
| contradiction         | 22 of 27 (81%)  |
| phrase                | 17 of 25 (68%)  |
| induction             | 19 of 23 (82%)  |
| negation              | 17 of 18 (94%)  |
| connectives           | 15 of 16 (93%)  |
| both directions       | 13 of 15 (86%)  |
| noun phrase           | 9 of 15 (60%)   |
| contrapositive        | 11 of 12 (91%)  |
| subset                | 12 of 12 (100%) |
| membership            | 12 of 12 (100%) |
| biconditional         | 9 of 11 (81%)   |
| conditional           | 8 of 11 (72%)   |
| both inclusions       | 5 of 11 (45%)   |
| goal                  | 10 of 10 (100%) |
| finish                | 9 of 9 (100%)   |
| cases                 | 8 of 8 (100%)   |
| reduce                | 6 of 7 (85%)    |
| finite sets           | 1 of 7 (14%)    |
| counterexample        | 0 of 7 (0%)     |
| notation              | 6 of 6 (100%)   |
| rewrite               | 1 of 6 (16%)    |
| witness               | 4 of 6 (66%)    |
| unfold                | 3 of 5 (60%)    |
| equality              | 4 of 5 (80%)    |
| operations in words   | 3 of 3 (100%)   |
| noun                  | 2 of 2 (100%)   |

## Lean that is explained

Of the theorems in these files of Lean's own library, **2608 of 3068 (85%)** have no step that is shown as Lean. Of the other declarations, 121 of 339 (35%) are stated without Lean syntax.

| File                           | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| ------------------------------ | ------------------ | ------------------------- | --------- | ------------ |
| `Init/Core.lean`               | 177 of 191 (92%)   | 69 of 178 (38%)           | 2710      | 2145         |
| `Init/PropLemmas.lean`         | 201 of 258 (77%)   | 1 of 10 (10%)             | 1501      | 2895         |
| `Init/Classical.lean`          | 28 of 31 (90%)     | 0 of 13 (0%)              | 311       | 358          |
| `Init/Data/Function.lean`      | 22 of 23 (95%)     | 8 of 8 (100%)             | 255       | 252          |
| `Init/Data/Prod.lean`          | 13 of 13 (100%)    | 3 of 3 (100%)             | 214       | 1110         |
| `Init/Data/Nat/Basic.lean`     | 266 of 299 (88%)   | 7 of 32 (21%)             | 2047      | 3187         |
| `Init/Data/Nat/Dvd.lean`       | 33 of 37 (89%)     | 0 of 1 (0%)               | 380       | 588          |
| `Init/Data/Nat/Gcd.lean`       | 91 of 104 (87%)    | 1 of 6 (16%)              | 1130      | 1424         |
| `Init/Data/Int/Lemmas.lean`    | 122 of 144 (84%)   | 0 of 7 (0%)               | 1546      | 5260         |
| `Init/Data/Int/Order.lean`     | 349 of 372 (93%)   | 2 of 13 (15%)             | 3496      | 9640         |
| `Init/Data/Option/Lemmas.lean` | 289 of 414 (69%)   | 6 of 10 (60%)             | 6154      | 18630        |
| `Init/Data/List/Sublist.lean`  | 200 of 231 (86%)   | 0 of 10 (0%)              | 3790      | 12089        |
| `Init/Data/List/Pairwise.lean` | 53 of 66 (80%)     | 0 of 0 (0%)               | 1490      | 3773         |
| `Init/Data/Array/Lemmas.lean`  | 707 of 823 (85%)   | 2 of 5 (40%)              | 17793     | 66057        |
| `Init/Data/Order/Lemmas.lean`  | 57 of 62 (91%)     | 22 of 43 (51%)            | 1876      | 4439         |

The 647 steps that are shown as Lean:

| Kind          | Steps | Example                                                                                                            |
| ------------- | ----- | ------------------------------------------------------------------------------------------------------------------ |
| `term`        | 211   | `HEq.rec (HEq.refl a) h`                                                                                           |
| `split`       | 119   | `split <;> simp_all`                                                                                               |
| `rw`          | 61    | `rw [iff_true]`                                                                                                    |
| `tactic       | `     | 35                                                                                                                 | `\| 0 => rfl \| n+1 => congrArg succ (Nat.zero_add n)` |
| `cases`       | 27    | `cases propext (iff_of_true hp hq)`                                                                                |
| `induction`   | 21    | `induction q using Quot.ind`                                                                                       |
| `refine`      | 21    | `refine ⟨fun h => ?_, (· ▸ rfl)⟩`                                                                                  |
| `let`         | 20    | `let U (x : Prop) : Prop := x = True ∨ p let V (x : Prop) : Prop := x = False ∨ p have exU : ∃ x, U x := ⟨True,…`  |
| `congr`       | 16    | `congr`                                                                                                            |
| `term: fun`   | 15    | `funext fun x => funext fun x_1 => funext fun succ => funext fun t => Nat.recOn t rfl fun n ih => congrArg (suc…`  |
| `suffices`    | 14    | `suffices @ite _ p h x y = @ite _ p h' x y by simp [this]`                                                         |
| `apply`       | 12    | `apply Nat.noConfusion`                                                                                            |
| `simp`        | 11    | `simp only [cons_append] at w`                                                                                     |
| `conv`        | 7     | `conv => lhs; rw [← Nat.div_mul_cancel (gcd_dvd_left n m)]`                                                        |
| `constructor` | 7     | `constructor <;> refine fun ⟨h, h'⟩ => ⟨h, h'.imp fun h' => ?_⟩`                                                   |
| `rintro`      | 6     | `rintro rfl`                                                                                                       |
| `subst`       | 5     | `subst h`                                                                                                          |
| `obtain`      | 4     | `obtain rfl : k₁ = 1 := h _ (Nat.dvd_trans (Nat.dvd_mul_right k₁ k₂) hl₁) hk₁`                                     |
| `by_cases`    | 4     | `by_cases h : j < xs.size <;> simp [ne, h]`                                                                        |
| `match`       | 4     | `match h : n - m with \| 0 => have ⟨k, h⟩ := Nat.le.dest (Nat.le_of_sub_eq_zero h) rw [h.symm, Nat.add_sub_cance…` |
| `intro`       | 3     | `intro h ⟨h₁,h₂⟩`                                                                                                  |
| `simpa`       | 3     | `simpa using! get_dite (p := p) (fun _ => b) (by simpa using h)`                                                   |
| `norm_cast`   | 3     | `norm_cast`                                                                                                        |
| `have`        | 3     | `have ⟨x, h⟩ := h`                                                                                                 |
| `focus`       | 2     | `focus`                                                                                                            |

## What a reader would stumble over

Of the 473 statements and steps that Distill shows for `scripts/survey/gallery`, 2 have something that is not mathematical English.

| Mistake                | Times |
| ---------------------- | ----- |
| logic in symbols       | 1     |
| no full stop           | 1     |
| formula is not typeset | 1     |
