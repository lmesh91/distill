# Coverage

<!-- baseline: sentences = 475, statements = 47, proofs = 68, documents = 36, theorems explained = 2728, declarations stated = 121, gallery sentences without a mistake = 574 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse, when something stops working that is not in `gaps.txt`, and when anything at all is misread.

## English that is read

Of the sentences in `scripts/survey/corpus`, **475 of 537 (88%)** are understood as their author meant them. 47 of 87 (54%) of the theorems can be stated in the author's words, and 68 of 87 (78%) of their proofs check without a change when the theorem is given in Lean. **36 of 87 (41%)** are read as whole documents: the author's statement means the theorem, and the author's proof under it checks. 0 sentences and statements are misread.

| Topic          | Sentences        |
| -------------- | ---------------- |
| algebra        | 6 of 15 (40%)    |
| analysis       | 22 of 27 (81%)   |
| cardinality    | 2 of 4 (50%)     |
| contradiction  | 4 of 7 (57%)     |
| contrapositive | 9 of 10 (90%)    |
| counting       | 4 of 10 (40%)    |
| direct         | 51 of 60 (85%)   |
| disproof       | 7 of 7 (100%)    |
| functions      | 29 of 32 (90%)   |
| iff            | 14 of 14 (100%)  |
| induction      | 23 of 23 (100%)  |
| logic          | 53 of 61 (86%)   |
| moves          | 161 of 170 (94%) |
| numbers        | 20 of 21 (95%)   |
| relations      | 18 of 18 (100%)  |
| sets           | 52 of 58 (89%)   |

| What a sentence needs | Sentences       |
| --------------------- | --------------- |
| adjective             | 73 of 76 (96%)  |
| claim                 | 50 of 52 (96%)  |
| introduce             | 47 of 50 (94%)  |
| quantifiers           | 35 of 38 (92%)  |
| arithmetic            | 28 of 33 (84%)  |
| definition            | 26 of 31 (83%)  |
| obtain                | 25 of 30 (83%)  |
| contradiction         | 23 of 27 (85%)  |
| phrase                | 17 of 25 (68%)  |
| induction             | 23 of 23 (100%) |
| noun phrase           | 14 of 20 (70%)  |
| negation              | 17 of 18 (94%)  |
| connectives           | 15 of 16 (93%)  |
| both directions       | 15 of 15 (100%) |
| contrapositive        | 11 of 12 (91%)  |
| subset                | 12 of 12 (100%) |
| membership            | 12 of 12 (100%) |
| both inclusions       | 7 of 11 (63%)   |
| conditional           | 8 of 11 (72%)   |
| biconditional         | 9 of 11 (81%)   |
| goal                  | 10 of 10 (100%) |
| finish                | 9 of 9 (100%)   |
| cases                 | 8 of 8 (100%)   |
| operations in words   | 7 of 8 (87%)    |
| finite sets           | 1 of 7 (14%)    |
| reduce                | 6 of 7 (85%)    |
| counterexample        | 7 of 7 (100%)   |
| rewrite               | 2 of 6 (33%)    |
| notation              | 6 of 6 (100%)   |
| witness               | 4 of 6 (66%)    |
| unfold                | 4 of 5 (80%)    |
| equality              | 4 of 5 (80%)    |
| noun                  | 2 of 2 (100%)   |

## Lean that is explained

Of the theorems in these files of Lean's own library, **2728 of 3068 (88%)** have no step that is shown as Lean. Of the other declarations, 121 of 339 (35%) are stated without Lean syntax.

| File                           | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| ------------------------------ | ------------------ | ------------------------- | --------- | ------------ |
| `Init/Core.lean`               | 182 of 191 (95%)   | 69 of 178 (38%)           | 2597      | 2058         |
| `Init/PropLemmas.lean`         | 212 of 258 (82%)   | 1 of 10 (10%)             | 1428      | 2815         |
| `Init/Classical.lean`          | 28 of 31 (90%)     | 0 of 13 (0%)              | 252       | 352          |
| `Init/Data/Function.lean`      | 23 of 23 (100%)    | 8 of 8 (100%)             | 288       | 250          |
| `Init/Data/Prod.lean`          | 13 of 13 (100%)    | 3 of 3 (100%)             | 214       | 891          |
| `Init/Data/Nat/Basic.lean`     | 268 of 299 (89%)   | 7 of 32 (21%)             | 1926      | 3129         |
| `Init/Data/Nat/Dvd.lean`       | 37 of 37 (100%)    | 0 of 1 (0%)               | 368       | 486          |
| `Init/Data/Nat/Gcd.lean`       | 100 of 104 (96%)   | 1 of 6 (16%)              | 778       | 1289         |
| `Init/Data/Int/Lemmas.lean`    | 126 of 144 (87%)   | 0 of 7 (0%)               | 1405      | 4532         |
| `Init/Data/Int/Order.lean`     | 357 of 372 (95%)   | 2 of 13 (15%)             | 3094      | 10001        |
| `Init/Data/Option/Lemmas.lean` | 322 of 414 (77%)   | 6 of 10 (60%)             | 5175      | 12191        |
| `Init/Data/List/Sublist.lean`  | 205 of 231 (88%)   | 0 of 10 (0%)              | 3671      | 12373        |
| `Init/Data/List/Pairwise.lean` | 59 of 66 (89%)     | 0 of 0 (0%)               | 1566      | 3536         |
| `Init/Data/Array/Lemmas.lean`  | 736 of 823 (89%)   | 2 of 5 (40%)              | 16753     | 53787        |
| `Init/Data/Order/Lemmas.lean`  | 60 of 62 (96%)     | 22 of 43 (51%)            | 1190      | 2817         |

The 423 steps that are shown as Lean:

| Kind          | Steps | Example                                                                                                            |
| ------------- | ----- | ------------------------------------------------------------------------------------------------------------------ |
| `term`        | 134   | `HEq.rec (HEq.refl a) h`                                                                                           |
| `split`       | 119   | `split <;> simp_all`                                                                                               |
| `tactic       | `     | 35                                                                                                                 | `\| 0 => rfl \| n+1 => congrArg succ (Nat.zero_add n)` |
| `cases`       | 26    | `cases h with`                                                                                                     |
| `rw`          | 23    | `rw [subNatNat, h, ofNat_eq_natCast]`                                                                              |
| `congr`       | 14    | `congr 1`                                                                                                          |
| `term: fun`   | 14    | `funext fun x => funext fun x_1 => funext fun succ => funext fun t => Nat.recOn t rfl fun n ih => congrArg (suc…`  |
| `apply`       | 9     | `apply Nat.noConfusion`                                                                                            |
| `suffices`    | 9     | `suffices ¬ 0 < a.natAbs by simp [Int.natAbs_eq_zero.1 (Nat.eq_zero_of_not_pos this)]`                             |
| `refine`      | 6     | `refine ⟨fun h k hkm => ⟨fun hkn => ?_, fun hkn' => ?_⟩, fun h => Nat.dvd_antisymm ?_ ?_⟩`                         |
| `rintro`      | 4     | `rintro rfl`                                                                                                       |
| `by_cases`    | 4     | `by_cases h : j < xs.size <;> simp [ne, h]`                                                                        |
| `try`         | 2     | `try dsimp`                                                                                                        |
| `match`       | 2     | `match h : n - m with \| 0 => have ⟨k, h⟩ := Nat.le.dest (Nat.le_of_sub_eq_zero h) rw [h.symm, Nat.add_sub_cance…` |
| `focus`       | 2     | `focus`                                                                                                            |
| `subst`       | 2     | `subst a`                                                                                                          |
| `injection`   | 2     | `injection hl₃ with _ hl₄`                                                                                         |
| `induction`   | 2     | `induction a with`                                                                                                 |
| `tactic {`    | 2     | `{`                                                                                                                |
| `have`        | 2     | `have this : ∀ as : Array β, (Id.run (List.foldlM (m := Id) ?_ as xs)).toList = as.toList ++ List.filterMap f x…`  |
| `constructor` | 1     | `constructor <;> refine fun ⟨h, h'⟩ => ⟨h, h'.imp fun h' => ?_⟩`                                                   |
| `if`          | 1     | `if h_eq : hd₁ = hd₂ then simp [h_eq, cons_sublist_cons, isSublist_iff_sublist] else simp only [beq_iff_eq, h_e…`  |
| `ext1`        | 1     | `ext1 <;> simp`                                                                                                    |
| `repeat'`     | 1     | `(repeat' split) <;> first \| rfl \| omega`                                                                        |
| `done`        | 1     | `done`                                                                                                             |

## What a reader would stumble over

Of the 574 statements and steps that Distill shows for `scripts/survey/gallery`, 0 have something that is not mathematical English.

| Mistake | Times |
| ------- | ----- |
