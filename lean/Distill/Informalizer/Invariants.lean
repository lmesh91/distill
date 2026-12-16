import Distill.Informalizer.Render

/-!
# Formal Local Invariants for Interactive & Bidirectional Distill

Machine-checked Lean 4 theorems constraining actual production functions used by
`Distill.Translate`, `Distill.Informalizer.Render`, and `Distill.Informalizer.Text`
(Constitution Principle 7).

These theorems establish **verified local invariants** of the production constructors,
serializers, gap detectors, and structural path encoders—not end-to-end soundness of the
entire elaboration/extraction/axiom-auditing pipeline (which additionally relies on Lean's
kernel, `Distill.Informalizer.verify`, `distill-verifier`, and automated tests):

* `VerificationSummary.fromCheck_verified_iff`, `verified_implies_sound`,
  `sorry_never_verified`, `gap_never_verified`: constrain `VerificationSummary.fromCheck`.
* `blockHasGapsAndSorry_step_gap`, `blockHasGapsAndSorry_step_sorry`,
  `fromCheck_block_with_gap_never_verified`: constrain `blockHasGapsAndSorry` (used directly
  by `Distill.Translate`'s `proofGapsAndSorry` to feed `VerificationSummary.fromCheck`).
* `StepPathSeg.encode_injective` and `makeDocumentId_injective`: prove the actual production
  `makeDocumentId` structural-path serializer is injective for any fixed declaration name.
* `Text.leaves_atom` and `Text.toMarkup_atom`: prove wrapping any `Text` in `.atom` preserves
  its plain-text leaves and `toMarkup` output verbatim.
* `sourceSpanToRpc_line_mono`: proves 1-based to 0-based span conversion preserves line order.
* `AtomKind.json_roundtrip` and `VerificationStatus.json_roundtrip`: constrain JSON codecs.
-/

namespace Distill.Informalizer

open Lean Distill.Informalizer.IR

/-! ## Honest verification status & gap detection (production definitions) -/

/-- Honest verification status of a declaration in the structured document RPC. -/
inductive VerificationStatus where
  | verified
  | partialProof
  | unverified
  | error
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson VerificationStatus where
  toJson
    | .verified => "verified"
    | .partialProof => "partial"
    | .unverified => "unverified"
    | .error => "error"

instance : FromJson VerificationStatus where
  fromJson? j := do
    match ← j.getStr? with
    | "verified" => pure .verified
    | "partial" => pure .partialProof
    | "unverified" => pure .unverified
    | "error" => pure .error
    | other => throw s!"unknown verification status: {other}"

/-- Structured per-declaration verification summary exposed by `Distill.inspect`. -/
structure VerificationSummary where
  status : VerificationStatus
  statementVerified : Bool
  proofVerified : Bool
  hasSorry : Bool
  hasGaps : Bool
  skippedPasses : Array String := #[]
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Production constructor computing honest `VerificationStatus` from pipeline verification results
and gap/sorry analysis. -/
def VerificationSummary.fromCheck
    (statementVerified proofVerified hasSorry hasGaps : Bool)
    (skippedPasses : Array String := #[]) : VerificationSummary :=
  let status : VerificationStatus :=
    if !statementVerified then .error
    else if !proofVerified then .unverified
    else if hasSorry || hasGaps then .partialProof
    else .verified
  { status, statementVerified, proofVerified, hasSorry, hasGaps, skippedPasses }

mutual
  /-- Production detector checking whether a `ProofStep` (or any nested `claim`/`split` sub-block)
  contains a `.gap` step or a `.gap _ .sorry` step. Returns `(hasGap, hasSorry)`. -/
  def stepHasGapsAndSorry (s : ProofStep) : Bool × Bool :=
    match _hk : s.kind with
    | .gap _ .sorry => (true, true)
    | .gap _ _ => (true, false)
    | .claim _ proof => blockHasGapsAndSorry proof
    | .split _ branches =>
      branches.attach.foldl (init := (false, false)) fun (g, sr) ⟨br, _hbr⟩ =>
        let (bg, bsr) := blockHasGapsAndSorry br.body
        (g || bg, sr || bsr)
    | _ => (false, false)
  termination_by sizeOf s
  decreasing_by
    · cases s; simp_all; omega
    · cases s; simp_all
      have h1 := Array.sizeOf_lt_of_mem _hbr
      cases br; simp_all; omega

  /-- Production detector checking whether a `Block` (or any nested `claim`/`split` sub-block)
  contains a `.gap` step or a `.gap _ .sorry` step. Returns `(hasGap, hasSorry)`.
  Called directly by `Distill.Translate` when constructing `VerificationSummary`. -/
  def blockHasGapsAndSorry (b : Block) : Bool × Bool :=
    b.steps.attach.foldl (init := (false, false)) fun (hasGap, hasSorry) ⟨s, _hs⟩ =>
      let (g, sr) := stepHasGapsAndSorry s
      (hasGap || g, hasSorry || sr)
  termination_by sizeOf b
  decreasing_by
    cases b; simp_all
    have h1 := Array.sizeOf_lt_of_mem _hs
    omega
end

/-! ## Verified local invariants on `VerificationSummary.fromCheck` -/

/-- Exact characterization of when `VerificationSummary.fromCheck` reports `.verified`. -/
theorem VerificationSummary.fromCheck_verified_iff
    (stmtOk proofOk hasSorry hasGaps : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck stmtOk proofOk hasSorry hasGaps skipped).status = .verified ↔
      stmtOk = true ∧ proofOk = true ∧ hasSorry = false ∧ hasGaps = false := by
  cases stmtOk <;> cases proofOk <;> cases hasSorry <;> cases hasGaps <;>
    simp [VerificationSummary.fromCheck]

/-- Constitution Principles 1 & 3: `VerificationSummary.fromCheck` NEVER marks a declaration
`verified` unless both statement and proof verified AND there are no `sorry`s or open gaps. -/
theorem VerificationSummary.verified_implies_sound
    (stmtOk proofOk hasSorry hasGaps : Bool) (skipped : Array String)
    (h : (VerificationSummary.fromCheck stmtOk proofOk hasSorry hasGaps skipped).status = .verified) :
    stmtOk = true ∧ proofOk = true ∧ hasSorry = false ∧ hasGaps = false :=
  (fromCheck_verified_iff stmtOk proofOk hasSorry hasGaps skipped).mp h

theorem VerificationSummary.sorry_never_verified
    (stmtOk proofOk hasGaps : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck stmtOk proofOk true hasGaps skipped).status ≠ .verified := by
  intro h
  have ⟨_, _, hs, _⟩ := verified_implies_sound stmtOk proofOk true hasGaps skipped h
  cases hs

theorem VerificationSummary.gap_never_verified
    (stmtOk proofOk hasSorry : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck stmtOk proofOk hasSorry true skipped).status ≠ .verified := by
  intro h
  have ⟨_, _, _, hg⟩ := verified_implies_sound stmtOk proofOk hasSorry true skipped h
  cases hg

theorem VerificationSummary.unverified_stmt_is_error
    (proofOk hasSorry hasGaps : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck false proofOk hasSorry hasGaps skipped).status = .error := rfl

theorem VerificationSummary.unverified_proof_never_verified
    (stmtOk hasSorry hasGaps : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck stmtOk false hasSorry hasGaps skipped).status ≠ .verified := by
  intro h
  have ⟨_, hp, _, _⟩ := verified_implies_sound stmtOk false hasSorry hasGaps skipped h
  cases hp

/-! ## Verified local invariants on `blockHasGapsAndSorry` -/

private theorem foldl_or_fst {α : Type} (l : List α) (f : α → Bool × Bool)
    (init : Bool × Bool) (h : init.1 = true) :
    (l.foldl (fun (a, b) x => let (g, sr) := f x; (a || g, b || sr)) init).1 = true := by
  induction l generalizing init with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (by simp [h])

private theorem foldl_or_snd {α : Type} (l : List α) (f : α → Bool × Bool)
    (init : Bool × Bool) (h : init.2 = true) :
    (l.foldl (fun (a, b) x => let (g, sr) := f x; (a || g, b || sr)) init).2 = true := by
  induction l generalizing init with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (by simp [h])

private theorem foldl_or_mem_fst {α : Type} (l : List α) (f : α → Bool × Bool)
    (init : Bool × Bool) {x : α} (hx : x ∈ l) (hfx : (f x).1 = true) :
    (l.foldl (fun (a, b) y => let (g, sr) := f y; (a || g, b || sr)) init).1 = true := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    cases hx with
    | head => exact foldl_or_fst ys f _ (by simp [hfx])
    | tail _ hmem => exact ih _ hmem

private theorem foldl_or_mem_snd {α : Type} (l : List α) (f : α → Bool × Bool)
    (init : Bool × Bool) {x : α} (hx : x ∈ l) (hfx : (f x).2 = true) :
    (l.foldl (fun (a, b) y => let (g, sr) := f y; (a || g, b || sr)) init).2 = true := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    cases hx with
    | head => exact foldl_or_snd ys f _ (by simp [hfx])
    | tail _ hmem => exact ih _ hmem

/-- Any step in `b.steps` whose gap detector reports a gap guarantees `(blockHasGapsAndSorry b).1 = true`. -/
theorem blockHasGapsAndSorry_step_gap (b : Block) {s : ProofStep} (hs : s ∈ b.steps)
    (hg : (stepHasGapsAndSorry s).1 = true) :
    (blockHasGapsAndSorry b).1 = true := by
  rw [blockHasGapsAndSorry]
  rw [← Array.foldl_toList]
  have hmem : ⟨s, hs⟩ ∈ b.steps.attach.toList := by
    simp [Array.toList_attach, Array.mem_toList_iff.mpr hs]
  exact foldl_or_mem_fst b.steps.attach.toList (fun p => stepHasGapsAndSorry p.1) (false, false) hmem hg

/-- Any step in `b.steps` whose gap detector reports `sorry` guarantees `(blockHasGapsAndSorry b).2 = true`. -/
theorem blockHasGapsAndSorry_step_sorry (b : Block) {s : ProofStep} (hs : s ∈ b.steps)
    (hsr : (stepHasGapsAndSorry s).2 = true) :
    (blockHasGapsAndSorry b).2 = true := by
  rw [blockHasGapsAndSorry]
  rw [← Array.foldl_toList]
  have hmem : ⟨s, hs⟩ ∈ b.steps.attach.toList := by
    simp [Array.toList_attach, Array.mem_toList_iff.mpr hs]
  exact foldl_or_mem_snd b.steps.attach.toList (fun p => stepHasGapsAndSorry p.1) (false, false) hmem hsr

/-- End-to-end local soundness: if a `Block` contains a step whose gap detector reports a gap,
then `VerificationSummary.fromCheck` fed with `blockHasGapsAndSorry b` NEVER reports `.verified`. -/
theorem fromCheck_block_with_gap_never_verified
    (stmtOk proofOk irHasSorry irHasOpen : Bool) (skipped : Array String)
    (b : Block) {s : ProofStep} (hs : s ∈ b.steps) (hg : (stepHasGapsAndSorry s).1 = true) :
    (VerificationSummary.fromCheck stmtOk proofOk
      (irHasSorry || (blockHasGapsAndSorry b).2)
      (irHasOpen || (blockHasGapsAndSorry b).1) skipped).status ≠ .verified := by
  have hbg := blockHasGapsAndSorry_step_gap b hs hg
  simp only [hbg, Bool.or_true]
  exact VerificationSummary.gap_never_verified _ _ _ _

/-! ## Verified local invariants on JSON codecs -/

/-- JSON round-trip soundness for `AtomKind`. -/
theorem AtomKind.json_roundtrip (k : AtomKind) :
    FromJson.fromJson? (α := AtomKind) (ToJson.toJson k) = Except.ok k := by
  cases k <;> rfl

/-- JSON round-trip soundness for `VerificationStatus`. -/
theorem VerificationStatus.json_roundtrip (s : VerificationStatus) :
    FromJson.fromJson? (α := VerificationStatus) (ToJson.toJson s) = Except.ok s := by
  cases s <;> rfl

/-! ## Verified local invariants on `Text.atom` and `Text.toMarkup` -/

/-- Wrapping a `Text` in an interactive `.atom` preserves `Text.leaves` identically. -/
theorem Text.leaves_atom (info : AtomInfo) (body : Text) :
    (Text.atom info body).leaves = body.leaves := by
  simp [Text.leaves, Text.leaves.go]

/-- Wrapping a `Text` in an interactive `.atom` preserves `Text.toMarkup` verbatim
(Specification I-1.4). -/
theorem Text.toMarkup_atom (info : AtomInfo) (body : Text) :
    (Text.atom info body).toMarkup = body.toMarkup := by
  simp [Text.toMarkup, Text.leaves_atom]

/-! ## Verified local invariants on `sourceSpanToRpc` -/

/-- Converting 1-based Lean `SourceSpan`s to 0-based `RpcSpan`s preserves line ordering. -/
theorem sourceSpanToRpc_line_mono (s : SourceSpan) (h : s.start.line ≤ s.stop.line) :
    (sourceSpanToRpc s).startLine ≤ (sourceSpanToRpc s).endLine := by
  simp only [sourceSpanToRpc]
  exact Nat.sub_le_sub_right h 1

/-! ## Verified local invariants on `makeDocumentId` (injectivity of structural paths) -/

private theorem digitChar_val (d : Nat) (hd : d < 10) :
    (Nat.digitChar d).toNat = 48 + d := by
  match d with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
  | n + 10 => omega

private theorem digitChar_ne_slash (d : Nat) (hd : d < 10) : Nat.digitChar d ≠ '/' := by
  intro h
  have hv := digitChar_val d hd
  rw [h] at hv
  have hslash : ('/').toNat = 47 := by decide
  rw [hslash] at hv
  omega

private theorem toDigitsCore_no_slash (fuel n : Nat) (ds : List Char)
    (hds : '/' ∉ ds) : '/' ∉ Nat.toDigitsCore 10 fuel n ds := by
  induction fuel generalizing n ds with
  | zero => exact hds
  | succ fuel ih =>
    unfold Nat.toDigitsCore
    dsimp only
    split
    · intro h
      rw [List.mem_cons] at h
      cases h with
      | inl heq => exact digitChar_ne_slash (n % 10) (Nat.mod_lt n (by decide)) heq.symm
      | inr hm => exact hds hm
    · exact ih (n / 10) (Nat.digitChar (n % 10) :: ds) (by
        intro h
        rw [List.mem_cons] at h
        cases h with
        | inl heq => exact digitChar_ne_slash (n % 10) (Nat.mod_lt n (by decide)) heq.symm
        | inr hm => exact hds hm)

private theorem nat_repr_no_slash (n : Nat) : '/' ∉ (Nat.repr n).toList := by
  unfold Nat.repr Nat.toDigits
  rw [String.toList_ofList]
  exact toDigitsCore_no_slash (n + 1) n [] (by simp)

/-- Base-10 decoding of a digit list, used to prove `Nat.repr` is injective. -/
private def evalDigits : List Char → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => evalDigits cs (acc * 10 + (c.toNat - 48))

private theorem toDigitsCore_succ_zero (fuel n : Nat) (ds : List Char) (h0 : n / 10 = 0) :
    Nat.toDigitsCore 10 (fuel + 1) n ds = Nat.digitChar (n % 10) :: ds := by
  rw [Nat.toDigitsCore]; simp [h0]

private theorem toDigitsCore_succ_ne_zero (fuel n : Nat) (ds : List Char) (h0 : n / 10 ≠ 0) :
    Nat.toDigitsCore 10 (fuel + 1) n ds =
      Nat.toDigitsCore 10 fuel (n / 10) (Nat.digitChar (n % 10) :: ds) := by
  rw [Nat.toDigitsCore]; simp [h0]

private theorem evalDigits_toDigitsCore (fuel n : Nat) (ds : List Char) (h : n ≤ fuel) :
    evalDigits (Nat.toDigitsCore 10 fuel n ds) 0 = evalDigits ds n := by
  induction fuel generalizing n ds with
  | zero =>
    have hn : n = 0 := Nat.le_zero.mp h
    subst hn
    simp [Nat.toDigitsCore]
  | succ fuel ih =>
    have hval : (Nat.digitChar (n % 10)).toNat = 48 + n % 10 :=
      digitChar_val (n % 10) (Nat.mod_lt n (by decide))
    by_cases hdiv0 : n / 10 = 0
    · rw [toDigitsCore_succ_zero fuel n ds hdiv0]
      simp only [evalDigits, Nat.zero_mul, Nat.zero_add, hval]
      have hre : 48 + n % 10 - 48 = n := by omega
      rw [hre]
    · rw [toDigitsCore_succ_ne_zero fuel n ds hdiv0]
      have hdiv : n / 10 ≤ fuel := by omega
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds) hdiv]
      simp only [evalDigits, hval]
      have hre : n / 10 * 10 + (48 + n % 10 - 48) = n := by omega
      rw [hre]

private theorem evalDigits_nat_repr (n : Nat) : evalDigits (Nat.repr n).toList 0 = n := by
  unfold Nat.repr Nat.toDigits
  rw [String.toList_ofList]
  rw [evalDigits_toDigitsCore (n + 1) n [] (Nat.le_succ n)]
  rfl

private theorem nat_repr_injective {a b : Nat} (h : Nat.repr a = Nat.repr b) : a = b := by
  have h1 := evalDigits_nat_repr a
  have h2 := evalDigits_nat_repr b
  rw [h] at h1
  omega

/-- Production `StepPathSeg.encode` never contains `'/'`. -/
theorem StepPathSeg.encode_no_slash (seg : StepPathSeg) : '/' ∉ seg.encode.toList := by
  cases seg with
  | step i | branch i | expand i =>
    simp only [StepPathSeg.encode, toString, String.toList_append]
    intro h
    rw [List.mem_append] at h
    cases h with
    | inl hm => simp at hm
    | inr hm => exact nat_repr_no_slash i hm

/-- Production `StepPathSeg.encode` is injective on `StepPathSeg`. -/
theorem StepPathSeg.encode_injective (a b : StepPathSeg) (h : a.encode = b.encode) : a = b := by
  have hl : a.encode.toList = b.encode.toList := congrArg String.toList h
  match a, b with
  | .step i, .step j =>
    simp only [StepPathSeg.encode, toString, String.toList_append] at hl
    have htail : (Nat.repr i).toList = (Nat.repr j).toList := by simpa using hl
    exact congrArg StepPathSeg.step (nat_repr_injective (String.toList_injective htail))
  | .branch i, .branch j =>
    simp only [StepPathSeg.encode, toString, String.toList_append] at hl
    have htail : (Nat.repr i).toList = (Nat.repr j).toList := by simpa using hl
    exact congrArg StepPathSeg.branch (nat_repr_injective (String.toList_injective htail))
  | .expand i, .expand j =>
    simp only [StepPathSeg.encode, toString, String.toList_append] at hl
    have htail : (Nat.repr i).toList = (Nat.repr j).toList := by simpa using hl
    exact congrArg StepPathSeg.expand (nat_repr_injective (String.toList_injective htail))
  | .step _, .branch _ | .step _, .expand _
  | .branch _, .step _ | .branch _, .expand _
  | .expand _, .step _ | .expand _, .branch _ =>
    simp [StepPathSeg.encode, toString, String.toList_append] at hl

/-- Splitting a list of `Char` at `'/'` into segments recovers `'/'`-free lists joined by `'/'`. -/
private def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == '/' then [] :: splitSlash cs
    else match splitSlash cs with
      | [] => [[c]]
      | seg :: rest => (c :: seg) :: rest

private theorem splitSlash_ne_nil (cs : List Char) : splitSlash cs ≠ [] := by
  cases cs with
  | nil => simp [splitSlash]
  | cons c cs =>
    unfold splitSlash
    split
    · simp
    · split <;> simp

private theorem splitSlash_append_no_slash (s rest : List Char) (hs : '/' ∉ s) :
    match splitSlash rest with
    | [] => False
    | seg :: tail => splitSlash (s ++ rest) = (s ++ seg) :: tail := by
  induction s with
  | nil =>
    cases h : splitSlash rest with
    | nil => exact absurd h (splitSlash_ne_nil rest)
    | cons seg tail => simp [h]
  | cons c cs ih =>
    have hc : c ≠ '/' := fun heq => hs (heq ▸ List.Mem.head cs)
    have hcs : '/' ∉ cs := fun hm => hs (List.Mem.tail c hm)
    specialize ih hcs
    cases h : splitSlash rest with
    | nil =>
      rw [h] at ih
      exact ih
    | cons seg tail =>
      rw [h] at ih
      simp [List.cons_append, splitSlash, hc, ih]

private theorem splitSlash_singleton_no_slash (s : List Char) (hs : '/' ∉ s) :
    splitSlash s = [s] := by
  have h := splitSlash_append_no_slash s [] hs
  simpa [splitSlash] using h

private theorem splitSlash_cons_slash (s rest : List Char) (hs : '/' ∉ s) :
    splitSlash (s ++ '/' :: rest) = s :: splitSlash rest := by
  have h := splitSlash_append_no_slash s ('/' :: rest) hs
  simpa [splitSlash] using h

private theorem splitSlash_intercalate (xs : List (List Char))
    (hne : xs ≠ []) (hno : ∀ s ∈ xs, '/' ∉ s) :
    splitSlash (List.intercalate ['/'] xs) = xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hx : '/' ∉ x := hno x (List.Mem.head xs)
    cases xs with
    | nil =>
      simpa [List.intercalate] using splitSlash_singleton_no_slash x hx
    | cons y ys =>
      have hrest : ∀ s ∈ y :: ys, '/' ∉ s := fun s hs => hno s (List.Mem.tail x hs)
      have ih' := ih (List.cons_ne_nil y ys) hrest
      have hjoin : List.intercalate ['/'] (x :: y :: ys) =
          x ++ '/' :: List.intercalate ['/'] (y :: ys) := by
        simp [List.intercalate, List.intersperse, List.flatten_cons]
      rw [hjoin, splitSlash_cons_slash x _ hx, ih']

/-- Production `makeDocumentId` is injective on structural tree paths within any declaration
(Specification I-2.2). -/
theorem makeDocumentId_injective (decl : String) (p₁ p₂ : List StepPathSeg)
    (h : makeDocumentId decl p₁ = makeDocumentId decl p₂) : p₁ = p₂ := by
  have hl : (makeDocumentId decl p₁).toList = (makeDocumentId decl p₂).toList :=
    congrArg String.toList h
  cases p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons s₂ ss₂ =>
      simp only [makeDocumentId, toString, String.toList_append] at hl
      have hlen := congrArg List.length hl
      simp only [List.length_append] at hlen
      have hslashLen : ("/").toList.length = 1 := rfl
      rw [hslashLen] at hlen
      omega
  | cons s₁ ss₁ =>
    cases p₂ with
    | nil =>
      simp only [makeDocumentId, toString, String.toList_append] at hl
      have hlen := congrArg List.length hl
      simp only [List.length_append] at hlen
      have hslashLen : ("/").toList.length = 1 := rfl
      rw [hslashLen] at hlen
      omega
    | cons s₂ ss₂ =>
      simp only [makeDocumentId, toString, String.toList_append] at hl
      have h1 := List.append_cancel_left (as := "decl:".toList) (by simpa [List.append_assoc] using hl)
      have h2 := List.append_cancel_left (as := decl.toList) (by simpa [List.append_assoc] using h1)
      have hsplit := congrArg splitSlash h2
      have hno1 : ∀ s ∈ (s₁.encode.toList :: ss₁.map (String.toList ∘ StepPathSeg.encode)), '/' ∉ s := by
        intro s hs
        cases hs with
        | head => exact StepPathSeg.encode_no_slash s₁
        | tail _ hm =>
          rcases List.mem_map.mp hm with ⟨seg, _, rfl⟩
          exact StepPathSeg.encode_no_slash seg
      have hno2 : ∀ s ∈ (s₂.encode.toList :: ss₂.map (String.toList ∘ StepPathSeg.encode)), '/' ∉ s := by
        intro s hs
        cases hs with
        | head => exact StepPathSeg.encode_no_slash s₂
        | tail _ hm =>
          rcases List.mem_map.mp hm with ⟨seg, _, rfl⟩
          exact StepPathSeg.encode_no_slash seg
      rw [splitSlash_intercalate _ (by simp) hno1, splitSlash_intercalate _ (by simp) hno2] at hsplit
      have hmap : ∀ (l₁ l₂ : List StepPathSeg),
          l₁.map (String.toList ∘ StepPathSeg.encode) = l₂.map (String.toList ∘ StepPathSeg.encode) →
          l₁ = l₂ := by
        intro l₁ l₂ hm
        induction l₁ generalizing l₂ with
        | nil => cases l₂ with | nil => rfl | cons _ _ => simp at hm
        | cons a as ih =>
          cases l₂ with
          | nil => simp at hm
          | cons b bs =>
            simp only [List.map_cons, List.cons.injEq, Function.comp_apply] at hm
            have hab : a = b := StepPathSeg.encode_injective a b (String.toList_injective hm.1)
            rw [hab, ih bs hm.2]
      exact hmap (s₁ :: ss₁) (s₂ :: ss₂) (by simpa [List.map_map] using hsplit)

end Distill.Informalizer
