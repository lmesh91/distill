# Coverage

<!-- baseline: sentences = 425, statements = 31, proofs = 15, theorems explained = 1832, declarations stated = 117, gallery sentences without a mistake = 408 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse.

## English that is read

Of the sentences in `scripts/survey/corpus`, **425 of 528 (80%)** are understood as their author meant them, and 0 are misread. 31 of 71 (43%) of the theorems can be stated in the author's words, and 15 of 71 (21%) of their proofs check without a change.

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
| induction      | 17 of 23 (73%)   |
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
| arithmetic            | 12 of 30 (40%)  |
| obtain                | 21 of 30 (70%)  |
| contradiction         | 22 of 27 (81%)  |
| phrase                | 17 of 25 (68%)  |
| induction             | 17 of 23 (73%)  |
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

Of the theorems in these files of Lean's own library, **1832 of 3068 (59%)** have no step that is shown as Lean. Of the other declarations, 117 of 339 (34%) are stated without Lean syntax.

| File                           | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| ------------------------------ | ------------------ | ------------------------- | --------- | ------------ |
| `Init/Core.lean`               | 144 of 191 (75%)   | 69 of 178 (38%)           | 2534      | 1980         |
| `Init/PropLemmas.lean`         | 159 of 258 (61%)   | 1 of 10 (10%)             | 1404      | 2589         |
| `Init/Classical.lean`          | 22 of 31 (70%)     | 0 of 13 (0%)              | 273       | 305          |
| `Init/Data/Function.lean`      | 17 of 23 (73%)     | 8 of 8 (100%)             | 240       | 227          |
| `Init/Data/Prod.lean`          | 9 of 13 (69%)      | 3 of 3 (100%)             | 223       | 983          |
| `Init/Data/Nat/Basic.lean`     | 208 of 299 (69%)   | 7 of 32 (21%)             | 1992      | 2661         |
| `Init/Data/Nat/Dvd.lean`       | 29 of 37 (78%)     | 0 of 1 (0%)               | 444       | 541          |
| `Init/Data/Nat/Gcd.lean`       | 75 of 104 (72%)    | 1 of 6 (16%)              | 864       | 1446         |
| `Init/Data/Int/Lemmas.lean`    | 104 of 144 (72%)   | 0 of 7 (0%)               | 1497      | 3500         |
| `Init/Data/Int/Order.lean`     | 306 of 372 (82%)   | 2 of 13 (15%)             | 3724      | 7488         |
| `Init/Data/Option/Lemmas.lean` | 115 of 414 (27%)   | 6 of 10 (60%)             | 4826      | 6855         |
| `Init/Data/List/Sublist.lean`  | 145 of 231 (62%)   | 0 of 10 (0%)              | 4137      | 7040         |
| `Init/Data/List/Pairwise.lean` | 41 of 66 (62%)     | 0 of 0 (0%)               | 1646      | 3423         |
| `Init/Data/Array/Lemmas.lean`  | 409 of 823 (49%)   | 0 of 5 (0%)               | 14853     | 61234        |
| `Init/Data/Order/Lemmas.lean`  | 49 of 62 (79%)     | 20 of 43 (46%)            | 1104      | 3506         |

The 1601 steps that are shown as Lean:

| Kind             | Steps | Example                                                                                                           |
| ---------------- | ----- | ----------------------------------------------------------------------------------------------------------------- |
| `cases`          | 471   | `cases a`                                                                                                         |
| `term: match`    | 171   | `match b, h2 with \| .(a), Eq.refl a => BEq.rfl`                                                                  |
| `rcases`         | 166   | `rcases List.append_eq_append_iff.mp ht with ⟨as, hxs, _⟩ \| ⟨bs, hsl, hys⟩`                                      |
| `split`          | 145   | `split <;> simp_all`                                                                                              |
| `induction`      | 107   | `induction hbc with \| single h => exact TransGen.tail hab h \| tail _ h ih => exact TransGen.tail ih h`          |
| `subst`          | 81    | `subst h'`                                                                                                        |
| `rintro`         | 77    | `rintro ⟨l, rfl⟩`                                                                                                 |
| `term`           | 73    | `HEq.rec (HEq.refl a) h`                                                                                          |
| `rw`             | 54    | `rw [iff_true]`                                                                                                   |
| `tactic          | `     | 25                                                                                                                | `\| n, 0 => Eq.symm (Nat.zero_add n) \| n, m+1 => by have : succ (n + m) = succ (m + n) := by apply congrArg; app…` |
| `obtain`         | 24    | `obtain ⟨⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩, rfl⟩ := dvdProdDvdOfDvdProd h`                                                   |
| `term: fun`      | 22    | `fun x => match x with \| (_a, _b) => rfl`                                                                        |
| `let`            | 20    | `let U (x : Prop) : Prop := x = True ∨ p let V (x : Prop) : Prop := x = False ∨ p have exU : ∃ x, U x := ⟨True,…` |
| `refine`         | 19    | `refine ⟨fun h => ?_, (· ▸ rfl)⟩`                                                                                 |
| `if`             | 17    | `if h : a then by rw [imp_iff_right h, imp_iff_right h, imp_iff_right h] else by rw [iff_false_intro h, false_i…` |
| `constructor`    | 15    | `constructor`                                                                                                     |
| `suffices`       | 14    | `suffices @ite _ p h x y = @ite _ p h' x y by simp [this]`                                                        |
| `apply`          | 13    | `apply Nat.noConfusion`                                                                                           |
| `congr`          | 12    | `congr`                                                                                                           |
| `infer_instance` | 6     | `infer_instance`                                                                                                  |
| `conv`           | 6     | `conv => lhs; rw [← Nat.div_mul_cancel (gcd_dvd_left n m)]`                                                       |
| `assumption`     | 6     | `assumption`                                                                                                      |
| `contradiction`  | 5     | `contradiction`                                                                                                   |
| `simp`           | 5     | `simp only [cons_append] at hl₃`                                                                                  |
| `right`          | 5     | `right`                                                                                                           |

## What a reader would stumble over

Of the 463 statements and steps that Distill shows for `scripts/survey/gallery`, 55 have something that is not mathematical English.

| Mistake                | Times |
| ---------------------- | ----- |
| step shown as Lean     | 40    |
| Lean name in a formula | 7     |
| step repeats another   | 4     |
| formula is not typeset | 3     |
| logic in symbols       | 2     |
| no full stop           | 1     |
