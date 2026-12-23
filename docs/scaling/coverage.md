# Coverage

<!-- baseline: sentences = 353, statements = 20, proofs = 15, theorems explained = 659, declarations stated = 89 -->

Made by `lake exe survey --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets worse.

## English that is read

Of the sentences in `scripts/survey/corpus`, **353 of 528 (66%)** are understood as their author meant them, and 34 are misread. 20 of 71 (28%) of the theorems can be stated in the author's words, and 15 of 71 (21%) of their proofs check without a change.

| Topic | Sentences |
| --- | --- |
| algebra | 5 of 15 (33%) |
| analysis | 18 of 27 (66%) |
| cardinality | 2 of 4 (50%) |
| contradiction | 3 of 7 (42%) |
| contrapositive | 6 of 10 (60%) |
| counting | 2 of 10 (20%) |
| direct | 25 of 51 (49%) |
| disproof | 0 of 7 (0%) |
| functions | 20 of 32 (62%) |
| iff | 12 of 14 (85%) |
| induction | 15 of 23 (65%) |
| logic | 48 of 61 (78%) |
| moves | 132 of 170 (77%) |
| numbers | 13 of 21 (61%) |
| relations | 11 of 18 (61%) |
| sets | 41 of 58 (70%) |

| What a sentence needs | Sentences |
| --- | --- |
| adjective | 51 of 73 (69%) |
| claim | 38 of 51 (74%) |
| introduce | 42 of 50 (84%) |
| quantifiers | 28 of 38 (73%) |
| definition | 16 of 31 (51%) |
| arithmetic | 5 of 30 (16%) |
| obtain | 16 of 30 (53%) |
| contradiction | 21 of 27 (77%) |
| phrase | 16 of 25 (64%) |
| induction | 15 of 23 (65%) |
| negation | 14 of 18 (77%) |
| connectives | 13 of 16 (81%) |
| both directions | 13 of 15 (86%) |
| noun phrase | 5 of 15 (33%) |
| contrapositive | 11 of 12 (91%) |
| subset | 10 of 12 (83%) |
| membership | 12 of 12 (100%) |
| biconditional | 9 of 11 (81%) |
| conditional | 6 of 11 (54%) |
| both inclusions | 5 of 11 (45%) |
| goal | 10 of 10 (100%) |
| finish | 9 of 9 (100%) |
| cases | 4 of 8 (50%) |
| reduce | 0 of 7 (0%) |
| finite sets | 0 of 7 (0%) |
| counterexample | 0 of 7 (0%) |
| notation | 5 of 6 (83%) |
| rewrite | 1 of 6 (16%) |
| witness | 4 of 6 (66%) |
| unfold | 3 of 5 (60%) |
| equality | 3 of 5 (60%) |
| operations in words | 2 of 3 (66%) |
| noun | 0 of 2 (0%) |

## Lean that is explained

Of the theorems in these files of Lean's own library, **659 of 3068 (21%)** have no step that is shown as Lean. Of the other declarations, 89 of 360 (24%) are stated without Lean syntax.

| File | Theorems explained | Other declarations stated | Lean (ms) | Distill (ms) |
| --- | --- | --- | --- | --- |
| `Init/Core.lean` | 88 of 191 (46%) | 57 of 199 (28%) | 1870 | 1086 |
| `Init/PropLemmas.lean` | 84 of 258 (32%) | 0 of 10 (0%) | 1008 | 978 |
| `Init/Classical.lean` | 20 of 31 (64%) | 0 of 13 (0%) | 242 | 172 |
| `Init/Data/Function.lean` | 9 of 23 (39%) | 0 of 8 (0%) | 226 | 134 |
| `Init/Data/Prod.lean` | 1 of 13 (7%) | 2 of 3 (66%) | 183 | 91 |
| `Init/Data/Nat/Basic.lean` | 104 of 299 (34%) | 0 of 32 (0%) | 1688 | 1941 |
| `Init/Data/Nat/Dvd.lean` | 8 of 37 (21%) | 0 of 1 (0%) | 383 | 199 |
| `Init/Data/Nat/Gcd.lean` | 22 of 104 (21%) | 0 of 6 (0%) | 694 | 527 |
| `Init/Data/Int/Lemmas.lean` | 10 of 144 (6%) | 0 of 7 (0%) | 1245 | 561 |
| `Init/Data/Int/Order.lean` | 97 of 372 (26%) | 2 of 13 (15%) | 1841 | 1983 |
| `Init/Data/Option/Lemmas.lean` | 17 of 414 (4%) | 6 of 10 (60%) | 3562 | 2070 |
| `Init/Data/List/Sublist.lean` | 91 of 231 (39%) | 0 of 10 (0%) | 2631 | 1810 |
| `Init/Data/List/Pairwise.lean` | 23 of 66 (34%) | 0 of 0 (0%) | 1001 | 603 |
| `Init/Data/Array/Lemmas.lean` | 55 of 823 (6%) | 2 of 5 (40%) | 11002 | 5777 |
| `Init/Data/Order/Lemmas.lean` | 30 of 62 (48%) | 20 of 43 (46%) | 743 | 867 |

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
