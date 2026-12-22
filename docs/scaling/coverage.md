# Coverage

<!-- baseline: sentences = 85, statements = 6, proofs = 9, theorems explained = 659, declarations stated = 88 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse.

## English that is read

Of the sentences in `scripts/survey/corpus`, **85 of 528 (16%)** are understood as their author meant them, and 17 are misread. 6 of 71 (8%) of the theorems can be stated in the author's words, and 9 of 71 (12%) of their proofs check without a change.

| Topic | Sentences |
| --- | --- |
| algebra | 1 of 15 (6%) |
| analysis | 0 of 27 (0%) |
| cardinality | 0 of 4 (0%) |
| contradiction | 0 of 7 (0%) |
| contrapositive | 0 of 10 (0%) |
| counting | 1 of 10 (10%) |
| direct | 1 of 51 (1%) |
| disproof | 0 of 7 (0%) |
| functions | 1 of 32 (3%) |
| iff | 9 of 14 (64%) |
| induction | 0 of 23 (0%) |
| logic | 12 of 61 (19%) |
| moves | 42 of 170 (24%) |
| numbers | 2 of 21 (9%) |
| relations | 0 of 18 (0%) |
| sets | 16 of 58 (27%) |

| What a sentence needs | Sentences |
| --- | --- |
| adjective | 2 of 73 (2%) |
| claim | 21 of 51 (41%) |
| introduce | 11 of 50 (22%) |
| quantifiers | 3 of 38 (7%) |
| definition | 0 of 31 (0%) |
| arithmetic | 0 of 30 (0%) |
| obtain | 0 of 30 (0%) |
| contradiction | 0 of 27 (0%) |
| phrase | 1 of 25 (4%) |
| induction | 0 of 23 (0%) |
| negation | 2 of 18 (11%) |
| connectives | 8 of 16 (50%) |
| both directions | 12 of 15 (80%) |
| noun phrase | 0 of 15 (0%) |
| contrapositive | 0 of 12 (0%) |
| subset | 2 of 12 (16%) |
| membership | 4 of 12 (33%) |
| biconditional | 2 of 11 (18%) |
| conditional | 4 of 11 (36%) |
| both inclusions | 5 of 11 (45%) |
| goal | 3 of 10 (30%) |
| finish | 1 of 9 (11%) |
| cases | 1 of 8 (12%) |
| reduce | 0 of 7 (0%) |
| finite sets | 0 of 7 (0%) |
| counterexample | 0 of 7 (0%) |
| notation | 2 of 6 (33%) |
| rewrite | 1 of 6 (16%) |
| witness | 0 of 6 (0%) |
| unfold | 1 of 5 (20%) |
| equality | 1 of 5 (20%) |
| operations in words | 1 of 3 (33%) |
| noun | 0 of 2 (0%) |

## Lean that is explained

Of the theorems in these files of Lean's own library, **659 of 3068 (21%)** have no step that is shown as Lean. Of the other declarations, 88 of 360 (24%) are stated without Lean syntax.

| File | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| --- | --- | --- | --- | --- |
| `Init/Core.lean` | 88 of 191 (46%) | 56 of 199 (28%) | 3098 | 1227 |
| `Init/PropLemmas.lean` | 84 of 258 (32%) | 0 of 10 (0%) | 1195 | 1343 |
| `Init/Classical.lean` | 20 of 31 (64%) | 0 of 13 (0%) | 344 | 516 |
| `Init/Data/Function.lean` | 9 of 23 (39%) | 0 of 8 (0%) | 514 | 173 |
| `Init/Data/Prod.lean` | 1 of 13 (7%) | 2 of 3 (66%) | 153 | 148 |
| `Init/Data/Nat/Basic.lean` | 104 of 299 (34%) | 0 of 32 (0%) | 2587 | 1714 |
| `Init/Data/Nat/Dvd.lean` | 8 of 37 (21%) | 0 of 1 (0%) | 448 | 362 |
| `Init/Data/Nat/Gcd.lean` | 22 of 104 (21%) | 0 of 6 (0%) | 908 | 539 |
| `Init/Data/Int/Lemmas.lean` | 10 of 144 (6%) | 0 of 7 (0%) | 1114 | 744 |
| `Init/Data/Int/Order.lean` | 97 of 372 (26%) | 2 of 13 (15%) | 2147 | 2631 |
| `Init/Data/Option/Lemmas.lean` | 17 of 414 (4%) | 6 of 10 (60%) | 5074 | 2578 |
| `Init/Data/List/Sublist.lean` | 91 of 231 (39%) | 0 of 10 (0%) | 2712 | 1733 |
| `Init/Data/List/Pairwise.lean` | 23 of 66 (34%) | 0 of 0 (0%) | 1020 | 718 |
| `Init/Data/Array/Lemmas.lean` | 55 of 823 (6%) | 2 of 5 (40%) | 12768 | 8534 |
| `Init/Data/Order/Lemmas.lean` | 30 of 62 (48%) | 20 of 43 (46%) | 953 | 1073 |

The 3781 steps that are shown as Lean:

| Kind | Steps | Example |
| --- | --- | --- |
| `simp` | 911 | `simp only [true_iff, id_def, eq_iff_iff]` |
| `rw` | 499 | `rw [eq_of_beq h'] at h` |
| `cases` | 475 | `cases a` |
| `term` | 474 | `rfl` |
| `rcases` | 167 | `rcases prefix_of_prefix_length_le ⟨_, rfl⟩ ⟨_, e'⟩ (le_of_succ_le_succ ll) with ⟨r₃, rfl⟩` |
| `split` | 152 | `split <;> simp_all` |
| `induction` | 109 | `induction hbc with \| single h => exact TransGen.tail hab h \| tail _ h ih => exact TransGen.tail ih h` |
| `term: match` | 108 | `match b, h1 with \| .(a), Eq.refl a => BEq.rfl` |
| `simpa` | 101 | `simpa using And.left` |
| `subst` | 82 | `subst h'` |
| `rwa` | 82 | `rwa [not_not] at this` |
| `rintro` | 78 | `rintro ⟨l, rfl⟩` |
| `exact` | 60 | `exact rfl` |
| `rfl` | 56 | `rfl` |
| `constructor` | 54 | `constructor` |
| `simp_all` | 42 | `simp_all` |
| `refine` | 33 | `refine ⟨fun h => ?_, (· ▸ rfl)⟩` |
| `omega` | 30 | `omega` |
| `tactic ]` | 29 | `]` |
| `obtain` | 25 | `obtain ⟨⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩, rfl⟩ := dvdProdDvdOfDvdProd h` |
| `match` | 24 | `match le.dest h with \| ⟨d, hd⟩ => apply @le.intro _ _ d rw [Nat.add_assoc] at hd apply Nat.add_left_cancel hd` |
| `let` | 20 | `let ⟨k, hk⟩ := Nat.le.dest h` |
| `apply` | 20 | `apply congrArg` |
| `funext` | 19 | `funext _` |
| `suffices` | 14 | `suffices @ite _ p h x y = @ite _ p h' x y by simp [this]` |
