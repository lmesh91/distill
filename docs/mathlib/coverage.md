# How much of Mathlib does Distill explain?

Written by `lean/mathlib/survey.py`; do not edit. Each file of Mathlib v4.36.0 is elaborated and given to
the function behind `Distill.inspect`, without any of the names in `DistillMathlib`.

A proof is **fully explained** if none of its steps is shown as Lean. That only says that Distill found
words, not that they read well. The last column leaves out proofs that cite “a lemma from the Lean
library”, which tells a reader little. Theorems made by `@[to_additive]` and `@[to_dual]`
(306 here) are not counted, since nobody wrote their proofs.

| Area | Files | Definitions | Proofs | Fully explained | …and every theorem has a name |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Data/Set` | 59 | 129 | 3157 | 1467 (46.5%) | 334 (10.6%) |
| `Logic` | 47 | 453 | 1582 | 585 (37.0%) | 153 (9.7%) |
| **Total** | 106 | 582 | 4739 | 2052 (43.3%) | 487 (10.3%) |

## Robustness and speed

- Crashed or timed out: 0. Panicked: 0. Did not elaborate cleanly: 0.
- Elaborating took 46 s and explaining 21 s, added over all files. The slowest to explain:
  - `Mathlib.Data.Set.Function`: 1.6 s, after 1.6 s of elaboration
  - `Mathlib.Data.Set.Card`: 1.1 s, after 3.2 s of elaboration
  - `Mathlib.Data.Set.Image`: 1.0 s, after 2.5 s of elaboration
  - `Mathlib.Data.Set.Prod`: 0.9 s, after 2.7 s of elaboration
  - `Mathlib.Data.Set.Basic`: 0.8 s, after 1.0 s of elaboration

## Steps shown as Lean

Grouped by tactic, or by the kind of term in a proof without tactics. “Alone” counts the proofs in which
nothing else is unexplained: explaining that group would complete them.

| Group | Steps | | Alone | Examples |
| --- | ---: | ---: | ---: | --- |
| `simp` | 700 | 18.5% | 392 | `simp only [subset_def, not_imp_not]`<br>`simp only [iUnion_eq_univ_iff, mem_iUnion]`<br>`simp only [Shrink.rec, eqRec_eq_cast, cast_eq_iff_heq]` |
| `rw` | 586 | 15.5% | 321 | `rw [he i hi, mem_empty_iff_false] at hx`<br>`rw [nonempty_subtype, not_exists, eq_empty_iff_forall_notMem]`<br>`rw [piecewise_eq_of_mem s f g hx, piecewise_eq_of_notMem s f g hy]` |
| `term: ident` | 491 | 12.9% | 491 | `rfl` |
| `grind` | 224 | 5.9% | 193 | `grind` |
| `ext` | 177 | 4.7% | 22 | `ext`<br>`ext a`<br>`ext x` |
| `term: app` | 126 | 3.3% | 126 | `congrArg Set.Mem h`<br>`Eq.refl ((ea.pprodProd eb).symm x)`<br>`Iff.trans mem_decode₂' (and_iff_right_of_imp fun e ↦ e ▸ encodek a)` |
| `term: structInst` | 124 | 3.3% | 124 | `{ mp := SetCoe.ext, mpr := fun h ↦ h ▸ rfl }`<br>`{ mp := BijOn.symm h, mpr := BijOn.symm (InvOn.symm h) }`<br>`{ mp := fun h ↦ small_map e.symm, mpr := fun h ↦ small_map e }` |
| `obtain` | 118 | 3.1% | 14 | `obtain ⟨a, ha⟩ := h b`<br>`obtain ⟨x, hxt⟩ := ht`<br>`obtain ⟨x, hx, rfl⟩ := h hz` |
| `rintro` | 115 | 3.0% | 14 | `rintro ⟨x, hx⟩`<br>`rintro ⟨j, hj, haj⟩`<br>`rintro _ ⟨h₁, ⟨x, h, rfl⟩⟩` |
| `simpa` | 112 | 3.0% | 70 | `simpa using h₂`<br>`simpa [ssubset_univ_iff]`<br>`simpa using! nonempty_iff_ne_empty` |
| `refine` | 101 | 2.7% | 4 | `refine ⟨fun h ↦ ?_, ?_⟩`<br>`refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩`<br>`refine and_congr Iff.rfl (and_congr Iff.rfl <\| forall₄_congr fun x hx y hy => ?_)` |
| `simp_rw` | 97 | 2.6% | 72 | `simp_rw [compl_iInter]`<br>`simp_rw [inter_nonempty]`<br>`simp_rw [union_distrib_iInter_left]` |
| `term: match` | 76 | 2.0% | 76 | `match hα with`<br>`match hs with`<br>`match s, t, H', H, x with` |
| `rcases` | 64 | 1.7% | 8 | `rcases ha with ⟨_, ha, rfl⟩`<br>`rcases hd m n with ⟨p, mp, np⟩`<br>`rcases isEmpty_or_nonempty α with ⟨⟩` |
| `exact` | 57 | 1.5% | 2 | `exact ha ∘ (· ▸ hx)`<br>`exact fun h => hi (h ▸ hj)`<br>`exact eq_univ_of_forall fun y => by rwa [Subsingleton.elim y x]` |
| `induction` | 51 | 1.3% | 40 | `induction n with`<br>`induction s, h using Set.Finite.induction_on with`<br>`induction ab with grind [→ cases_head, Relator.RightUnique]` |
| `cases` | 49 | 1.3% | 6 | `cases e`<br>`cases h with`<br>`cases hs : sel s` |
| `rfl` | 49 | 1.3% | 9 | `rfl` |
| `rwa` | 46 | 1.2% | 16 | `rwa [sSup_range]`<br>`rwa [mem_singleton.1 h]`<br>`rwa [nonempty_iff_ne_empty, Ne, ← encard_eq_zero]` |
| `other` | 45 | 1.2% | 5 | `]` |
| `constructor` | 36 | 0.9% | 1 | `constructor` |
| `classical` | 32 | 0.8% | 24 | `classical` |
| `aesop` | 32 | 0.8% | 23 | `aesop`<br>`aesop (add simp graphOn)` |
| `by_cases` | 29 | 0.8% | 7 | `by_cases h : 1 = 0`<br>`by_cases hy : y = x`<br>`by_cases h : a == b <;> simp [h] <;> simpa [I.eq_iff] using h` |
| `term: subst` | 24 | 0.6% | 23 | `h hx ▸ h₁ hx`<br>`Eq.symm hx ▸ h`<br>`Eq.symm (Surjective.range_eq h) ▸ subset_univ s` |
| `subst` | 17 | 0.4% | 0 | `subst hα`<br>`subst hv`<br>`subst hsk` |
| `suffices` | 14 | 0.4% | 0 | `suffices decodeSum n = none by`<br>`suffices h : b = (∑ i ∈ s, f i) / #s by`<br>`suffices Function.Injective (hf.restrict f) by` |
| `convert` | 13 | 0.3% | 2 | `convert cutExpand_add_left t using 2 <;> apply add_comm`<br>`convert encard_coe_eq_coe_finsetCard (Finset.range k) using 1`<br>`convert (Finset.range n).finite_toSet.biUnion fun i _ ↦ finite_length_eq α i` |
| `infer_instance` | 11 | 0.3% | 1 | `infer_instance` |
| `contrapose!` | 10 | 0.3% | 5 | `contrapose!`<br>`contrapose! h`<br>`contrapose! hc` |
| `tauto` | 10 | 0.3% | 0 | `tauto` |
| `by_contra!` | 10 | 0.3% | 3 | `by_contra!`<br>`by_contra! h`<br>`by_contra! H` |
| `convert!` | 10 | 0.3% | 1 | `convert! ha`<br>`convert! x.prop`<br>`convert! le_iSup₂ (α := α) i hj.1` |
| `to_encard_tac` | 9 | 0.2% | 0 | `to_encard_tac` |
| `split_ifs` | 8 | 0.2% | 6 | `split_ifs <;> grind`<br>`split_ifs <;> simp_all`<br>`split_ifs with h <;> simp [h]` |
| `grw` | 7 | 0.2% | 6 | `grw [← f_inj.encard_image, hf.image_subset]`<br>`grw [← encard_singleton x, inter_subset_left]`<br>`grw [inter_comm, image2_inter_union_subset_union, image2_comm hf, union_self]` |
| `lift` | 7 | 0.2% | 1 | `lift t to Finset α using ht`<br>`lift s to Finset α using hs`<br>`lift f to α → β using trivial` |
| `congr` | 7 | 0.2% | 2 | `congr`<br>`congr with x` |
| `gcongr` | 6 | 0.2% | 6 | `gcongr` |
| `simp_all` | 6 | 0.2% | 2 | `simp_all` |
| `lia` | 5 | 0.1% | 1 | `lia` |
| `have` | 5 | 0.1% | 0 | `have ⟨f, hf⟩ := h fun _ ↦ c`<br>`have ⟨b₀, hb⟩ := not_forall.mp not_surj`<br>`have hn : t.ncard = u.ncard := congrArg Cardinal.toNat hctu` |
| `by_contra` | 5 | 0.1% | 0 | `by_contra`<br>`by_contra H`<br>`by_contra h'` |
| `let` | 5 | 0.1% | 0 | `let ⟨a₂, a₂'⟩ := aa'`<br>`let ⟨y, hy, hya⟩ := H`<br>`let ⟨x, hs, hx⟩ := hf hy` |
| `by_cases!` | 3 | 0.1% | 0 | `by_cases! h : ∀ y ∈ s, f x ≤ f y`<br>`by_cases! h : ∀ a ∈ s, f a = b + 1`<br>`by_cases! h : ∀ i ∈ t, (s i).Finite` |
| `apply` | 3 | 0.1% | 1 | `apply and_congr ?_ (by aesop)`<br>`apply piecewise_le <;> intros <;> simp [*]`<br>`apply Finset.le_card_of_inj_on_range <;> simpa` |
| `match` | 3 | 0.1% | 2 | `match n with`<br>`match @decode s (Countable.toEncodable h) n with` |
| `symm` | 3 | 0.1% | 0 | `symm` |
| `intro` | 3 | 0.1% | 0 | `intro ⟨s, hs⟩`<br>`intro x ⟨⟨y, ys, hy⟩, ⟨z, zt, hz⟩⟩`<br>`intro _ ⟨_, ⟨⟨⟨_, ha⟩, rfl⟩, _, ⟨_, rfl⟩, _⟩⟩` |
| `term: anonymousCtor` | 3 | 0.1% | 3 | `⟨mapsTo_image h (BijOn.mapsTo ha),`<br>`⟨MapsTo.inter_inter (BijOn.mapsTo h₁) h₂,`<br>`⟨fun x y h' ↦ Subtype.ext (BijOn.injOn h x.property y.property (Subtype.ext_iff.mp h')), f` |

## Files

<details><summary><code>Data/Set</code></summary>

| File | Files | Definitions | Proofs | Fully explained | …and every theorem has a name |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Data.Set.Accumulate` | 1 | 0 | 0 | 0 (–) | 0 (–) |
| `Data.Set.Basic` | 1 | 4 | 291 | 200 (68.7%) | 68 (23.4%) |
| `Data.Set.BoolIndicator` | 1 | 1 | 6 | 2 (33.3%) | 0 (0.0%) |
| `Data.Set.BooleanAlgebra` | 1 | 0 | 2 | 0 (0.0%) | 0 (0.0%) |
| `Data.Set.Card.Arithmetic` | 1 | 0 | 19 | 0 (0.0%) | 0 (0.0%) |
| `Data.Set.Card` | 1 | 2 | 277 | 67 (24.2%) | 0 (0.0%) |
| `Data.Set.CoeSort` | 1 | 1 | 1 | 0 (0.0%) | 0 (0.0%) |
| `Data.Set.Constructions` | 1 | 2 | 8 | 3 (37.5%) | 2 (25.0%) |
| `Data.Set.Countable` | 1 | 3 | 55 | 35 (63.6%) | 3 (5.5%) |
| `Data.Set.Defs` | 1 | 14 | 2 | 0 (0.0%) | 0 (0.0%) |
| `Data.Set.Disjoint` | 1 | 0 | 28 | 24 (85.7%) | 5 (17.9%) |
| `Data.Set.Dissipate` | 1 | 0 | 0 | 0 (–) | 0 (–) |
| `Data.Set.Enumerate` | 1 | 1 | 4 | 0 (0.0%) | 0 (0.0%) |
| `Data.Set.Equitable` | 1 | 1 | 11 | 4 (36.4%) | 1 (9.1%) |
| `Data.Set.Finite.Basic` | 1 | 11 | 158 | 66 (41.8%) | 2 (1.3%) |
| `Data.Set.Finite.Lattice` | 1 | 1 | 53 | 22 (41.5%) | 5 (9.4%) |
| `Data.Set.Finite.Lemmas` | 1 | 0 | 7 | 0 (0.0%) | 0 (0.0%) |
| `Data.Set.Finite.List` | 1 | 0 | 3 | 1 (33.3%) | 1 (33.3%) |
| `Data.Set.Finite.Monad` | 1 | 1 | 6 | 4 (66.7%) | 0 (0.0%) |
| `Data.Set.Finite.Powerset` | 1 | 0 | 2 | 1 (50.0%) | 0 (0.0%) |
| `Data.Set.Finite.Range` | 1 | 0 | 6 | 3 (50.0%) | 2 (33.3%) |
| `Data.Set.FiniteExhaustion` | 1 | 3 | 8 | 5 (62.5%) | 0 (0.0%) |
| `Data.Set.Function` | 1 | 1 | 291 | 151 (51.9%) | 52 (17.9%) |
| `Data.Set.Functor` | 1 | 3 | 24 | 5 (20.8%) | 2 (8.3%) |
| `Data.Set.Image` | 1 | 0 | 309 | 111 (35.9%) | 10 (3.2%) |
| `Data.Set.Inclusion` | 1 | 1 | 14 | 6 (42.9%) | 3 (21.4%) |
| `Data.Set.Insert` | 1 | 1 | 108 | 44 (40.7%) | 26 (24.1%) |
| `Data.Set.Lattice.Bounded` | 1 | 1 | 155 | 85 (54.8%) | 13 (8.4%) |
| `Data.Set.Lattice.Disjoint` | 1 | 3 | 12 | 7 (58.3%) | 2 (16.7%) |
| `Data.Set.Lattice.Image` | 1 | 0 | 118 | 39 (33.1%) | 0 (0.0%) |
| `Data.Set.Lattice.Indexed` | 1 | 0 | 160 | 126 (78.8%) | 37 (23.1%) |
| `Data.Set.Lattice.Order` | 1 | 0 | 18 | 8 (44.4%) | 2 (11.1%) |
| `Data.Set.Lattice` | 1 | 0 | 0 | 0 (–) | 0 (–) |
| `Data.Set.List` | 1 | 0 | 7 | 0 (0.0%) | 0 (0.0%) |
| `Data.Set.MemPartition` | 1 | 2 | 11 | 1 (9.1%) | 0 (0.0%) |
| `Data.Set.Monotone` | 1 | 0 | 41 | 26 (63.4%) | 8 (19.5%) |
| `Data.Set.MulAntidiagonal` | 1 | 2 | 13 | 8 (61.5%) | 4 (30.8%) |
| `Data.Set.NAry` | 1 | 0 | 70 | 17 (24.3%) | 0 (0.0%) |
| `Data.Set.Notation` | 1 | 1 | 0 | 0 (–) | 0 (–) |
| `Data.Set.Operations` | 1 | 23 | 50 | 30 (60.0%) | 22 (44.0%) |
| `Data.Set.Opposite` | 1 | 4 | 10 | 2 (20.0%) | 2 (20.0%) |
| `Data.Set.Order` | 1 | 0 | 19 | 13 (68.4%) | 3 (15.8%) |
| `Data.Set.Pairwise.Basic` | 1 | 1 | 86 | 48 (55.8%) | 6 (7.0%) |
| `Data.Set.Pairwise.Chain` | 1 | 0 | 0 | 0 (–) | 0 (–) |
| `Data.Set.Pairwise.Lattice` | 1 | 1 | 19 | 5 (26.3%) | 0 (0.0%) |
| `Data.Set.Pairwise.List` | 1 | 0 | 2 | 1 (50.0%) | 0 (0.0%) |
| `Data.Set.Piecewise` | 1 | 0 | 32 | 11 (34.4%) | 2 (6.2%) |
| `Data.Set.Pointwise.Support` | 1 | 0 | 4 | 4 (100.0%) | 4 (100.0%) |
| `Data.Set.PowersetCard` | 1 | 8 | 38 | 4 (10.5%) | 1 (2.6%) |
| `Data.Set.Prod` | 1 | 9 | 202 | 55 (27.2%) | 12 (5.9%) |
| `Data.Set.Restrict` | 1 | 5 | 74 | 36 (48.6%) | 0 (0.0%) |
| `Data.Set.SMulAntidiagonal` | 1 | 2 | 10 | 7 (70.0%) | 5 (50.0%) |
| `Data.Set.Semiring` | 1 | 6 | 51 | 26 (51.0%) | 7 (13.7%) |
| `Data.Set.Sigma` | 1 | 1 | 56 | 17 (30.4%) | 5 (8.9%) |
| `Data.Set.Subset` | 1 | 0 | 26 | 13 (50.0%) | 0 (0.0%) |
| `Data.Set.Subsingleton` | 1 | 3 | 76 | 40 (52.6%) | 15 (19.7%) |
| `Data.Set.Sups` | 1 | 4 | 80 | 71 (88.8%) | 1 (1.2%) |
| `Data.Set.SymmDiff` | 1 | 0 | 14 | 9 (64.3%) | 1 (7.1%) |
| `Data.Set.UnionLift` | 1 | 2 | 10 | 4 (40.0%) | 0 (0.0%) |

</details>

<details><summary><code>Logic</code></summary>

| File | Files | Definitions | Proofs | Fully explained | …and every theorem has a name |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Logic.Embedding.Basic` | 1 | 35 | 49 | 10 (20.4%) | 0 (0.0%) |
| `Logic.Embedding.Set` | 1 | 8 | 12 | 0 (0.0%) | 0 (0.0%) |
| `Logic.Encodable.Basic` | 1 | 26 | 61 | 18 (29.5%) | 2 (3.3%) |
| `Logic.Encodable.Lattice` | 1 | 0 | 4 | 1 (25.0%) | 0 (0.0%) |
| `Logic.Encodable.Pi` | 1 | 2 | 0 | 0 (–) | 0 (–) |
| `Logic.Equiv.Array` | 1 | 1 | 0 | 0 (–) | 0 (–) |
| `Logic.Equiv.Basic` | 1 | 51 | 107 | 23 (21.5%) | 4 (3.7%) |
| `Logic.Equiv.Bool` | 1 | 1 | 7 | 7 (100.0%) | 0 (0.0%) |
| `Logic.Equiv.Defs` | 1 | 73 | 177 | 57 (32.2%) | 5 (2.8%) |
| `Logic.Equiv.Embedding` | 1 | 5 | 0 | 0 (–) | 0 (–) |
| `Logic.Equiv.Fin.Basic` | 1 | 16 | 54 | 21 (38.9%) | 0 (0.0%) |
| `Logic.Equiv.Fin.Rotate` | 1 | 2 | 17 | 2 (11.8%) | 1 (5.9%) |
| `Logic.Equiv.Finset` | 1 | 5 | 11 | 6 (54.5%) | 0 (0.0%) |
| `Logic.Equiv.Fintype` | 1 | 5 | 12 | 0 (0.0%) | 0 (0.0%) |
| `Logic.Equiv.Functor` | 1 | 2 | 6 | 0 (0.0%) | 0 (0.0%) |
| `Logic.Equiv.List` | 1 | 9 | 10 | 0 (0.0%) | 0 (0.0%) |
| `Logic.Equiv.Multiset` | 1 | 4 | 7 | 2 (28.6%) | 0 (0.0%) |
| `Logic.Equiv.Nat` | 1 | 4 | 1 | 0 (0.0%) | 0 (0.0%) |
| `Logic.Equiv.Option` | 1 | 9 | 34 | 7 (20.6%) | 0 (0.0%) |
| `Logic.Equiv.Pairwise` | 1 | 0 | 2 | 2 (100.0%) | 0 (0.0%) |
| `Logic.Equiv.PartialEquiv` | 1 | 24 | 154 | 57 (37.0%) | 7 (4.5%) |
| `Logic.Equiv.Prod` | 1 | 42 | 83 | 3 (3.6%) | 3 (3.6%) |
| `Logic.Equiv.Set` | 1 | 31 | 70 | 42 (60.0%) | 3 (4.3%) |
| `Logic.Equiv.Sigma` | 1 | 1 | 0 | 0 (–) | 0 (–) |
| `Logic.Equiv.Sum` | 1 | 20 | 28 | 7 (25.0%) | 0 (0.0%) |
| `Logic.Function.Basic` | 1 | 15 | 217 | 109 (50.2%) | 29 (13.4%) |
| `Logic.Function.Coequalizer` | 1 | 3 | 3 | 2 (66.7%) | 0 (0.0%) |
| `Logic.Function.CompTypeclasses` | 1 | 2 | 5 | 1 (20.0%) | 1 (20.0%) |
| `Logic.Function.Conjugate` | 1 | 3 | 27 | 13 (48.1%) | 7 (25.9%) |
| `Logic.Function.Const` | 1 | 2 | 54 | 25 (46.3%) | 13 (24.1%) |
| `Logic.Function.Defs` | 1 | 10 | 42 | 4 (9.5%) | 2 (4.8%) |
| `Logic.Function.DependsOn` | 1 | 1 | 8 | 3 (37.5%) | 1 (12.5%) |
| `Logic.Function.FiberPartition` | 1 | 4 | 9 | 3 (33.3%) | 0 (0.0%) |
| `Logic.Function.FromTypes` | 1 | 6 | 7 | 2 (28.6%) | 0 (0.0%) |
| `Logic.Function.Iterate` | 1 | 1 | 40 | 11 (27.5%) | 2 (5.0%) |
| `Logic.Function.OfArity` | 1 | 3 | 6 | 5 (83.3%) | 0 (0.0%) |
| `Logic.Function.ULift` | 1 | 0 | 4 | 0 (0.0%) | 0 (0.0%) |
| `Logic.Godel.GodelBetaFunction` | 1 | 2 | 4 | 0 (0.0%) | 0 (0.0%) |
| `Logic.Hydra` | 1 | 1 | 18 | 6 (33.3%) | 1 (5.6%) |
| `Logic.OpClass` | 1 | 3 | 3 | 1 (33.3%) | 1 (33.3%) |
| `Logic.Pairwise` | 1 | 2 | 19 | 16 (84.2%) | 10 (52.6%) |
| `Logic.Relation` | 1 | 9 | 162 | 91 (56.2%) | 43 (26.5%) |
| `Logic.Relator` | 1 | 7 | 22 | 16 (72.7%) | 10 (45.5%) |
| `Logic.Small.Basic` | 1 | 0 | 5 | 2 (40.0%) | 1 (20.0%) |
| `Logic.Small.Defs` | 1 | 3 | 10 | 3 (30.0%) | 3 (30.0%) |
| `Logic.Small.List` | 1 | 0 | 1 | 1 (100.0%) | 0 (0.0%) |
| `Logic.Small.Set` | 1 | 0 | 10 | 6 (60.0%) | 4 (40.0%) |

</details>
