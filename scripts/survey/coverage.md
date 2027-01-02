# Coverage

<!-- baseline: sentences = 480, statements = 53, proofs = 70, documents = 41, accepted documents = 42, theorems explained = 2993, declarations stated = 155, gallery sentences without a mistake = 599 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse, when something stops working that is not in `gaps.txt`, and when anything at all is misread.

## English that is read

Of the sentences in `scripts/survey/corpus`, **480 of 537 (89%)** are understood as their author meant them. 53 of 87 (60%) of the theorems can be stated in the author's words, and 70 of 87 (80%) of their proofs check without a change when the theorem is given in Lean. **41 of 87 (47%)** are complete as whole documents: the author's statement means the theorem, the author's proof under it checks, and the editor says so, which it does not if a reason is wrong or if Distill has to ask what is meant. Lean accepts 42 of 87 (48%). 0 sentences and statements are misread.

| Topic | Sentences |
| --- | --- |
| algebra | 6 of 15 (40%) |
| analysis | 22 of 27 (81%) |
| cardinality | 2 of 4 (50%) |
| contradiction | 4 of 7 (57%) |
| contrapositive | 10 of 10 (100%) |
| counting | 4 of 10 (40%) |
| direct | 54 of 60 (90%) |
| disproof | 7 of 7 (100%) |
| functions | 29 of 32 (90%) |
| iff | 14 of 14 (100%) |
| induction | 23 of 23 (100%) |
| logic | 53 of 61 (86%) |
| moves | 161 of 170 (94%) |
| numbers | 21 of 21 (100%) |
| relations | 18 of 18 (100%) |
| sets | 52 of 58 (89%) |

| What a sentence needs | Sentences |
| --- | --- |
| adjective | 73 of 76 (96%) |
| claim | 50 of 52 (96%) |
| introduce | 47 of 50 (94%) |
| quantifiers | 35 of 38 (92%) |
| arithmetic | 30 of 33 (90%) |
| definition | 26 of 31 (83%) |
| obtain | 26 of 30 (86%) |
| contradiction | 23 of 27 (85%) |
| phrase | 18 of 25 (72%) |
| induction | 23 of 23 (100%) |
| noun phrase | 14 of 20 (70%) |
| negation | 17 of 18 (94%) |
| connectives | 15 of 16 (93%) |
| both directions | 15 of 15 (100%) |
| contrapositive | 12 of 12 (100%) |
| subset | 12 of 12 (100%) |
| membership | 12 of 12 (100%) |
| both inclusions | 7 of 11 (63%) |
| conditional | 8 of 11 (72%) |
| biconditional | 9 of 11 (81%) |
| goal | 10 of 10 (100%) |
| finish | 9 of 9 (100%) |
| cases | 8 of 8 (100%) |
| operations in words | 7 of 8 (87%) |
| finite sets | 1 of 7 (14%) |
| reduce | 6 of 7 (85%) |
| counterexample | 7 of 7 (100%) |
| rewrite | 2 of 6 (33%) |
| notation | 6 of 6 (100%) |
| witness | 4 of 6 (66%) |
| unfold | 4 of 5 (80%) |
| equality | 4 of 5 (80%) |
| noun | 2 of 2 (100%) |

## Lean that is explained

Of the theorems in these files of Lean's own library, **2993 of 3068 (97%)** have no step that is shown as Lean. Of the other declarations, 155 of 339 (45%) are stated without Lean syntax.

| File | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| --- | --- | --- | --- | --- |
| `Init/Core.lean` | 187 of 191 (97%) | 86 of 178 (48%) | 1916 | 10480 |
| `Init/PropLemmas.lean` | 258 of 258 (100%) | 1 of 10 (10%) | 1122 | 10568 |
| `Init/Classical.lean` | 31 of 31 (100%) | 0 of 13 (0%) | 219 | 1131 |
| `Init/Data/Function.lean` | 23 of 23 (100%) | 8 of 8 (100%) | 180 | 1136 |
| `Init/Data/Prod.lean` | 13 of 13 (100%) | 3 of 3 (100%) | 154 | 1109 |
| `Init/Data/Nat/Basic.lean` | 288 of 299 (96%) | 11 of 32 (34%) | 1471 | 9622 |
| `Init/Data/Nat/Dvd.lean` | 37 of 37 (100%) | 0 of 1 (0%) | 275 | 1638 |
| `Init/Data/Nat/Gcd.lean` | 103 of 104 (99%) | 5 of 6 (83%) | 564 | 4224 |
| `Init/Data/Int/Lemmas.lean` | 141 of 144 (97%) | 1 of 7 (14%) | 1016 | 7737 |
| `Init/Data/Int/Order.lean` | 370 of 372 (99%) | 8 of 13 (61%) | 2569 | 17971 |
| `Init/Data/Option/Lemmas.lean` | 406 of 414 (98%) | 9 of 10 (90%) | 3505 | 48331 |
| `Init/Data/List/Sublist.lean` | 219 of 231 (94%) | 0 of 10 (0%) | 2448 | 25468 |
| `Init/Data/List/Pairwise.lean` | 63 of 66 (95%) | 0 of 0 (0%) | 900 | 18105 |
| `Init/Data/Array/Lemmas.lean` | 794 of 823 (96%) | 0 of 5 (0%) | 11042 | 248236 |
| `Init/Data/Order/Lemmas.lean` | 60 of 62 (96%) | 23 of 43 (53%) | 845 | 7495 |

The 78 steps that are shown as Lean:

| Kind | Steps | Example |
| --- | --- | --- |
| `cases` | 25 | `cases o₁ <;> cases o₂ <;> cases o₃ <;> try (simp; done)` |
| `tactic |` | 16 | `\| 0, _, h => h \| a+1, b, h => have : a < b := Nat.lt_trans (Nat.lt_succ_self _) h zero_lt_of_lt this` |
| `rw` | 8 | `rw [dite_eq_left h', anyM_loop_cons]` |
| `apply` | 6 | `apply Nat.noConfusion` |
| `congr` | 4 | `congr` |
| `refine` | 3 | `refine ⟨fun h k hkm => ⟨fun hkn => ?_, fun hkn' => ?_⟩, fun h => Nat.dvd_antisymm ?_ ?_⟩` |
| `generalize` | 3 | `generalize xs.toList = xs suffices ∀ as, (List.foldl (fun acc a => if p a = true then push acc a else acc) as …` |
| `induction` | 2 | `induction a with` |
| `by_cases` | 2 | `by_cases h : i < xs.size <;> simp [setIfInBounds, h, ]` |
| `exact` | 1 | `exact go _ h0` |
| `repeat'` | 1 | `(repeat' split) <;> first \| rfl \| omega` |
| `suffices` | 1 | `suffices (some a == some a) = true by simpa only [some_beq_some]` |
| `term` | 1 | `Acc.rec (fun x h h_ih => Acc.intro (some x) fun x'' hlt' => SomeLtNone.wellFounded_lt.match_2 x (fun x'' hlt' …` |
| `simp` | 1 | `simp only [aux (i + 1), map_eq_pure_bind, List.foldlM_cons, bind_assoc, pure_bind]` |
| `if` | 1 | `if h_eq : hd₁ = hd₂ then simp [h_eq, cons_sublist_cons, isSublist_iff_sublist] else simp only [beq_iff_eq, h_e…` |
| `split` | 1 | `split <;> simp [go]` |
| `rintro` | 1 | `rintro (_ \| i) (_ \| j) hi hj hij <;> try contradiction` |
| `let` | 1 | `let rec go {i j b} (h₁ : j ≤ as.size) (h₂ : as.size ≤ i + j) (H : motive j b) : (motive as.size) (foldlM.loop …` |

## What a reader would stumble over

Of the 599 statements and steps that Distill shows for `scripts/survey/gallery`, 0 have something that is not mathematical English.

| Mistake | Times |
| --- | --- |
