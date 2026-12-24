# Coverage

<!-- baseline: sentences = 475, statements = 48, proofs = 68, documents = 37, accepted documents = 37, theorems explained = 2929, declarations stated = 141, gallery sentences without a mistake = 591 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse, when something stops working that is not in `gaps.txt`, and when anything at all is misread.

## English that is read

Of the sentences in `scripts/survey/corpus`, **475 of 537 (88%)** are understood as their author meant them. 48 of 87 (55%) of the theorems can be stated in the author's words, and 68 of 87 (78%) of their proofs check without a change when the theorem is given in Lean. **37 of 87 (42%)** are complete as whole documents: the author's statement means the theorem, the author's proof under it checks, and the editor says so, which it does not if a reason is wrong or if Distill has to ask what is meant. Lean accepts 37 of 87 (42%). 0 sentences and statements are misread.

| Topic | Sentences |
| --- | --- |
| algebra | 6 of 15 (40%) |
| analysis | 22 of 27 (81%) |
| cardinality | 2 of 4 (50%) |
| contradiction | 4 of 7 (57%) |
| contrapositive | 9 of 10 (90%) |
| counting | 4 of 10 (40%) |
| direct | 51 of 60 (85%) |
| disproof | 7 of 7 (100%) |
| functions | 29 of 32 (90%) |
| iff | 14 of 14 (100%) |
| induction | 23 of 23 (100%) |
| logic | 53 of 61 (86%) |
| moves | 161 of 170 (94%) |
| numbers | 20 of 21 (95%) |
| relations | 18 of 18 (100%) |
| sets | 52 of 58 (89%) |

| What a sentence needs | Sentences |
| --- | --- |
| adjective | 73 of 76 (96%) |
| claim | 50 of 52 (96%) |
| introduce | 47 of 50 (94%) |
| quantifiers | 35 of 38 (92%) |
| arithmetic | 28 of 33 (84%) |
| definition | 26 of 31 (83%) |
| obtain | 25 of 30 (83%) |
| contradiction | 23 of 27 (85%) |
| phrase | 17 of 25 (68%) |
| induction | 23 of 23 (100%) |
| noun phrase | 14 of 20 (70%) |
| negation | 17 of 18 (94%) |
| connectives | 15 of 16 (93%) |
| both directions | 15 of 15 (100%) |
| contrapositive | 11 of 12 (91%) |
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

Of the theorems in these files of Lean's own library, **2929 of 3068 (95%)** have no step that is shown as Lean. Of the other declarations, 141 of 339 (41%) are stated without Lean syntax.

| File | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| --- | --- | --- | --- | --- |
| `Init/Core.lean` | 183 of 191 (95%) | 86 of 178 (48%) | 3593 | 5209 |
| `Init/PropLemmas.lean` | 255 of 258 (98%) | 1 of 10 (10%) | 1760 | 6072 |
| `Init/Classical.lean` | 29 of 31 (93%) | 0 of 13 (0%) | 365 | 947 |
| `Init/Data/Function.lean` | 23 of 23 (100%) | 8 of 8 (100%) | 299 | 545 |
| `Init/Data/Prod.lean` | 13 of 13 (100%) | 3 of 3 (100%) | 280 | 1713 |
| `Init/Data/Nat/Basic.lean` | 272 of 299 (90%) | 11 of 32 (34%) | 2611 | 7165 |
| `Init/Data/Nat/Dvd.lean` | 37 of 37 (100%) | 0 of 1 (0%) | 409 | 1052 |
| `Init/Data/Nat/Gcd.lean` | 100 of 104 (96%) | 5 of 6 (83%) | 970 | 2871 |
| `Init/Data/Int/Lemmas.lean` | 137 of 144 (95%) | 1 of 7 (14%) | 2197 | 8909 |
| `Init/Data/Int/Order.lean` | 369 of 372 (99%) | 4 of 13 (30%) | 4302 | 17798 |
| `Init/Data/Option/Lemmas.lean` | 404 of 414 (97%) | 6 of 10 (60%) | 5752 | 42325 |
| `Init/Data/List/Sublist.lean` | 207 of 231 (89%) | 0 of 10 (0%) | 4884 | 28379 |
| `Init/Data/List/Pairwise.lean` | 61 of 66 (92%) | 0 of 0 (0%) | 1825 | 9442 |
| `Init/Data/Array/Lemmas.lean` | 779 of 823 (94%) | 0 of 5 (0%) | 18001 | 284158 |
| `Init/Data/Order/Lemmas.lean` | 60 of 62 (96%) | 16 of 43 (37%) | 1354 | 6093 |

The 156 steps that are shown as Lean:

| Kind | Steps | Example |
| --- | --- | --- |
| `tactic |` | 34 | `\| 0 => rfl \| n+1 => congrArg succ (Nat.zero_add n)` |
| `cases` | 26 | `cases h with` |
| `term` | 22 | `HEq.rec (HEq.refl a) h` |
| `rw` | 13 | `rw [Iff.intro (this l₁ l₂) (this l₂ l₁)]` |
| `split` | 8 | `split` |
| `apply` | 8 | `apply Nat.noConfusion` |
| `refine` | 6 | `refine ⟨fun h k hkm => ⟨fun hkn => ?_, fun hkn' => ?_⟩, fun h => Nat.dvd_antisymm ?_ ?_⟩` |
| `term: fun` | 6 | `fun t => Nat.recOn t rfl fun n ih => congrArg (succ n) ih` |
| `suffices` | 5 | `suffices (some a == some a) = true by simpa only [some_beq_some]` |
| `congr` | 4 | `congr` |
| `by_cases` | 4 | `by_cases h : j < xs.size <;> simp [ne, h]` |
| `injection` | 2 | `injection hl₃ with _ hl₄` |
| `try` | 2 | `try dsimp` |
| `have` | 2 | `have this : ∀ as : Array β, (Id.run (List.foldlM (m := Id) ?_ as xs)).toList = as.toList ++ List.filterMap f x…` |
| `subst` | 2 | `subst a` |
| `focus` | 2 | `focus` |
| `tactic {` | 2 | `{` |
| `if` | 1 | `if h_eq : hd₁ = hd₂ then simp [h_eq, cons_sublist_cons, isSublist_iff_sublist] else simp only [beq_iff_eq, h_e…` |
| `match` | 1 | `match as with \| ⟨[]⟩ => by simp [anyM, anyM.loop] \| ⟨a :: as⟩ => by simp only [List.anyM, anyM, List.size_toAr…` |
| `exact` | 1 | `exact go _ h0` |
| `simp` | 1 | `simp only [aux (i + 1), map_eq_pure_bind, List.foldlM_cons, bind_assoc, pure_bind]` |
| `induction` | 1 | `induction xs with` |
| `done` | 1 | `done` |
| `repeat'` | 1 | `(repeat' split) <;> first \| rfl \| omega` |
| `simpa` | 1 | `simpa [foldl, foldlM] using! go (Nat.zero_le _) (Nat.le_refl _) h0` |

## What a reader would stumble over

Of the 591 statements and steps that Distill shows for `scripts/survey/gallery`, 0 have something that is not mathematical English.

| Mistake | Times |
| --- | --- |
