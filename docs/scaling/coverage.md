# Coverage

<!-- baseline: sentences = 476, statements = 53, proofs = 68, documents = 40, accepted documents = 40, theorems explained = 2957, declarations stated = 155, gallery sentences without a mistake = 592 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse, when something stops working that is not in `gaps.txt`, and when anything at all is misread.

## English that is read

Of the sentences in `scripts/survey/corpus`, **476 of 537 (88%)** are understood as their author meant them. 53 of 87 (60%) of the theorems can be stated in the author's words, and 68 of 87 (78%) of their proofs check without a change when the theorem is given in Lean. **40 of 87 (45%)** are complete as whole documents: the author's statement means the theorem, the author's proof under it checks, and the editor says so, which it does not if a reason is wrong or if Distill has to ask what is meant. Lean accepts 40 of 87 (45%). 0 sentences and statements are misread.

| Topic          | Sentences        |
| -------------- | ---------------- |
| algebra        | 6 of 15 (40%)    |
| analysis       | 22 of 27 (81%)   |
| cardinality    | 2 of 4 (50%)     |
| contradiction  | 4 of 7 (57%)     |
| contrapositive | 9 of 10 (90%)    |
| counting       | 4 of 10 (40%)    |
| direct         | 52 of 60 (86%)   |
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
| arithmetic            | 29 of 33 (87%)  |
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

Of the theorems in these files of Lean's own library, **2957 of 3068 (96%)** have no step that is shown as Lean. Of the other declarations, 155 of 339 (45%) are stated without Lean syntax.

| File                           | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| ------------------------------ | ------------------ | ------------------------- | --------- | ------------ |
| `Init/Core.lean`               | 185 of 191 (96%)   | 86 of 178 (48%)           | 2379      | 10969        |
| `Init/PropLemmas.lean`         | 255 of 258 (98%)   | 1 of 10 (10%)             | 1591      | 10161        |
| `Init/Classical.lean`          | 29 of 31 (93%)     | 0 of 13 (0%)              | 332       | 1422         |
| `Init/Data/Function.lean`      | 23 of 23 (100%)    | 8 of 8 (100%)             | 293       | 1424         |
| `Init/Data/Prod.lean`          | 13 of 13 (100%)    | 3 of 3 (100%)             | 174       | 1542         |
| `Init/Data/Nat/Basic.lean`     | 284 of 299 (94%)   | 11 of 32 (34%)            | 1803      | 12863        |
| `Init/Data/Nat/Dvd.lean`       | 37 of 37 (100%)    | 0 of 1 (0%)               | 410       | 1892         |
| `Init/Data/Nat/Gcd.lean`       | 102 of 104 (98%)   | 5 of 6 (83%)              | 924       | 5726         |
| `Init/Data/Int/Lemmas.lean`    | 138 of 144 (95%)   | 1 of 7 (14%)              | 1689      | 9069         |
| `Init/Data/Int/Order.lean`     | 369 of 372 (99%)   | 8 of 13 (61%)             | 3256      | 22462        |
| `Init/Data/Option/Lemmas.lean` | 404 of 414 (97%)   | 9 of 10 (90%)             | 4963      | 57946        |
| `Init/Data/List/Sublist.lean`  | 215 of 231 (93%)   | 0 of 10 (0%)              | 4443      | 33100        |
| `Init/Data/List/Pairwise.lean` | 60 of 66 (90%)     | 0 of 0 (0%)               | 1154      | 21866        |
| `Init/Data/Array/Lemmas.lean`  | 783 of 823 (95%)   | 0 of 5 (0%)               | 13757     | 314250       |
| `Init/Data/Order/Lemmas.lean`  | 60 of 62 (96%)     | 23 of 43 (53%)            | 1136      | 8117         |

The 116 steps that are shown as Lean:

| Kind        | Steps | Example                                                                                                           |
| ----------- | ----- | ----------------------------------------------------------------------------------------------------------------- |
| `cases`     | 26    | `cases h with`                                                                                                    |
| `term`      | 25    | `HEq.rec (HEq.refl a) h`                                                                                          |
| `tactic     | `     | 16                                                                                                                | `\| 0, _, h => h \| a+1, b, h => have : a < b := Nat.lt_trans (Nat.lt_succ_self _) h zero_lt_of_lt this` |
| `rw`        | 13    | `rw [Iff.intro (this l₁ l₂) (this l₂ l₁)]`                                                                        |
| `apply`     | 8     | `apply Nat.noConfusion`                                                                                           |
| `by_cases`  | 4     | `by_cases h : j < xs.size <;> simp [ne, h]`                                                                       |
| `congr`     | 4     | `congr`                                                                                                           |
| `refine`    | 3     | `refine ⟨fun h k hkm => ⟨fun hkn => ?_, fun hkn' => ?_⟩, fun h => Nat.dvd_antisymm ?_ ?_⟩`                        |
| `injection` | 2     | `injection hl₃ with _ hl₄`                                                                                        |
| `have`      | 2     | `have this : ∀ as : Array β, (Id.run (List.foldlM (m := Id) ?_ as xs)).toList = as.toList ++ List.filterMap f x…` |
| `induction` | 2     | `induction a with`                                                                                                |
| `subst`     | 2     | `subst a`                                                                                                         |
| `suffices`  | 2     | `suffices (some a == some a) = true by simpa only [some_beq_some]`                                                |
| `if`        | 1     | `if h_eq : hd₁ = hd₂ then simp [h_eq, cons_sublist_cons, isSublist_iff_sublist] else simp only [beq_iff_eq, h_e…` |
| `rintro`    | 1     | `rintro (_ \| i) (_ \| j) hi hj hij <;> try contradiction`                                                        |
| `simp`      | 1     | `simp only [aux (i + 1), map_eq_pure_bind, List.foldlM_cons, bind_assoc, pure_bind]`                              |
| `exact`     | 1     | `exact go _ h0`                                                                                                   |
| `split`     | 1     | `split <;> simp [go]`                                                                                             |
| `repeat'`   | 1     | `(repeat' split) <;> first \| rfl \| omega`                                                                       |
| `simpa`     | 1     | `simpa [foldl, foldlM] using! go (Nat.zero_le _) (Nat.le_refl _) h0`                                              |

## What a reader would stumble over

Of the 592 statements and steps that Distill shows for `scripts/survey/gallery`, 0 have something that is not mathematical English.

| Mistake | Times |
| ------- | ----- |
