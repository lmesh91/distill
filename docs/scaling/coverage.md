# Coverage

<!-- baseline: sentences = 88, statements = 6, proofs = 9, theorems explained = 1817, declarations stated = 86 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse.

## English that is read

Of the sentences in `scripts/survey/corpus`, **88 of 528 (16%)** are understood as their author meant them, and 17 are misread. 6 of 71 (8%) of the theorems can be stated in the author's words, and 9 of 71 (12%) of their proofs check without a change.

| Topic          | Sentences        |
| -------------- | ---------------- |
| algebra        | 1 of 15 (6%)     |
| analysis       | 0 of 27 (0%)     |
| cardinality    | 0 of 4 (0%)      |
| contradiction  | 0 of 7 (0%)      |
| contrapositive | 0 of 10 (0%)     |
| counting       | 1 of 10 (10%)    |
| direct         | 4 of 51 (7%)     |
| disproof       | 0 of 7 (0%)      |
| functions      | 20 of 32 (62%)   |
| iff            | 12 of 14 (85%)   |
| induction      | 15 of 23 (65%)   |
| logic          | 48 of 61 (78%)   |
| moves          | 132 of 170 (77%) |
| numbers        | 13 of 21 (61%)   |
| relations      | 11 of 18 (61%)   |
| sets           | 41 of 58 (70%)   |

| What a sentence needs | Sentences       |
| --------------------- | --------------- |
| adjective             | 2 of 73 (2%)    |
| claim                 | 21 of 51 (41%)  |
| introduce             | 11 of 50 (22%)  |
| quantifiers           | 3 of 38 (7%)    |
| definition            | 0 of 31 (0%)    |
| arithmetic            | 3 of 30 (10%)   |
| obtain                | 0 of 30 (0%)    |
| contradiction         | 0 of 27 (0%)    |
| phrase                | 1 of 25 (4%)    |
| induction             | 0 of 23 (0%)    |
| negation              | 2 of 18 (11%)   |
| connectives           | 8 of 16 (50%)   |
| both directions       | 12 of 15 (80%)  |
| noun phrase           | 0 of 15 (0%)    |
| contrapositive        | 0 of 12 (0%)    |
| subset                | 2 of 12 (16%)   |
| membership            | 4 of 12 (33%)   |
| biconditional         | 2 of 11 (18%)   |
| conditional           | 4 of 11 (36%)   |
| both inclusions       | 5 of 11 (45%)   |
| goal                  | 10 of 10 (100%) |
| finish                | 9 of 9 (100%)   |
| cases                 | 4 of 8 (50%)    |
| reduce                | 0 of 7 (0%)     |
| finite sets           | 0 of 7 (0%)     |
| counterexample        | 0 of 7 (0%)     |
| notation              | 5 of 6 (83%)    |
| rewrite               | 1 of 6 (16%)    |
| witness               | 4 of 6 (66%)    |
| unfold                | 3 of 5 (60%)    |
| equality              | 3 of 5 (60%)    |
| operations in words   | 2 of 3 (66%)    |
| noun                  | 0 of 2 (0%)     |

## Lean that is explained

Of the theorems in these files of Lean's own library, **1817 of 3068 (59%)** have no step that is shown as Lean. Of the other declarations, 86 of 360 (23%) are stated without Lean syntax.

| File                           | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| ------------------------------ | ------------------ | ------------------------- | --------- | ------------ |
| `Init/Core.lean`               | 143 of 191 (74%)   | 56 of 199 (28%)           | 1086      | 646          |
| `Init/PropLemmas.lean`         | 158 of 258 (61%)   | 0 of 10 (0%)              | 656       | 830          |
| `Init/Classical.lean`          | 22 of 31 (70%)     | 0 of 13 (0%)              | 104       | 101          |
| `Init/Data/Function.lean`      | 17 of 23 (73%)     | 0 of 8 (0%)               | 83        | 79           |
| `Init/Data/Prod.lean`          | 9 of 13 (69%)      | 2 of 3 (66%)              | 80        | 96           |
| `Init/Data/Nat/Basic.lean`     | 205 of 299 (68%)   | 0 of 32 (0%)              | 836       | 724          |
| `Init/Data/Nat/Dvd.lean`       | 29 of 37 (78%)     | 0 of 1 (0%)               | 153       | 148          |
| `Init/Data/Nat/Gcd.lean`       | 75 of 104 (72%)    | 0 of 6 (0%)               | 318       | 354          |
| `Init/Data/Int/Lemmas.lean`    | 103 of 144 (71%)   | 0 of 7 (0%)               | 599       | 573          |
| `Init/Data/Int/Order.lean`     | 306 of 372 (82%)   | 2 of 13 (15%)             | 1083      | 2005         |
| `Init/Data/Option/Lemmas.lean` | 108 of 414 (26%)   | 6 of 10 (60%)             | 2260      | 3077         |
| `Init/Data/List/Sublist.lean`  | 145 of 231 (62%)   | 0 of 10 (0%)              | 1432      | 1675         |
| `Init/Data/List/Pairwise.lean` | 41 of 66 (62%)     | 0 of 0 (0%)               | 530       | 781          |
| `Init/Data/Array/Lemmas.lean`  | 408 of 823 (49%)   | 0 of 5 (0%)               | 6432      | 14045        |
| `Init/Data/Order/Lemmas.lean`  | 48 of 62 (77%)     | 20 of 43 (46%)            | 393       | 1335         |

The 1628 steps that are shown as Lean:

| Kind             | Steps | Example                                                                                                           |
| ---------------- | ----- | ----------------------------------------------------------------------------------------------------------------- |
| `cases`          | 471   | `cases a`                                                                                                         |
| `term: match`    | 171   | `match b, h1 with \| .(a), Eq.refl a => BEq.rfl`                                                                  |
| `rcases`         | 166   | `rcases List.append_eq_append_iff.mp ht with ⟨as, hxs, _⟩ \| ⟨bs, hsl, hys⟩`                                      |
| `split`          | 145   | `split <;> simp_all`                                                                                              |
| `induction`      | 107   | `induction hbc with \| single h => exact TransGen.tail hab h \| tail _ h ih => exact TransGen.tail ih h`          |
| `subst`          | 81    | `subst h'`                                                                                                        |
| `rintro`         | 77    | `rintro ⟨l, rfl⟩`                                                                                                 |
| `term`           | 75    | `HEq.rec (HEq.refl a) h`                                                                                          |
| `rw`             | 54    | `rw [iff_true]`                                                                                                   |
| `term: fun`      | 26    | `fun x => match x with \| (_a, _b) => rfl`                                                                        |
| `tactic          | `     | 25                                                                                                                | `\| n, 0 => Eq.symm (Nat.zero_add n) \| n, m+1 => by have : succ (n + m) = succ (m + n) := by apply congrArg; app…` |
| `obtain`         | 24    | `obtain ⟨⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩, rfl⟩ := dvdProdDvdOfDvdProd h`                                                   |
| `refine`         | 20    | `refine ⟨fun h => ?_, (· ▸ rfl)⟩`                                                                                 |
| `let`            | 20    | `let U (x : Prop) : Prop := x = True ∨ p let V (x : Prop) : Prop := x = False ∨ p have exU : ∃ x, U x := ⟨True,…` |
| `funext`         | 18    | `funext _`                                                                                                        |
| `if`             | 17    | `if h : a then by rw [imp_iff_right h, imp_iff_right h, imp_iff_right h] else by rw [iff_false_intro h, false_i…` |
| `constructor`    | 15    | `constructor`                                                                                                     |
| `suffices`       | 14    | `suffices @ite _ p h x y = @ite _ p h' x y by simp [this]`                                                        |
| `apply`          | 13    | `apply Nat.noConfusion`                                                                                           |
| `congr`          | 12    | `congr`                                                                                                           |
| `infer_instance` | 6     | `infer_instance`                                                                                                  |
| `assumption`     | 6     | `assumption`                                                                                                      |
| `conv`           | 6     | `conv => lhs; rw [← Nat.div_mul_cancel (gcd_dvd_left n m)]`                                                       |
| `simp`           | 5     | `simp only [cons_append] at hl₃`                                                                                  |
| `right`          | 5     | `right`                                                                                                           |
