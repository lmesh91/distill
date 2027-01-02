import Distill.English.PropElab
import Distill.English.WithoutLoss
import Distill.Library.Sets

/-!
# Common divisors

`gcd(a, b)`, `gcd(a, b, c)` and "a, b, and c are coprime", for natural numbers and for integers. Lean has a function of two numbers for each kind,
and `gcd(a, b, c)` is `gcd(gcd(a, b), c)`. Lean's `Int.gcd` gives a natural number, so there is a conversion inside, which nobody sees.
-/

namespace Distill

open Distill.English

distill operation "greatest common divisor of {a} and {b}" (a b : Int) := Int.gcd a b
distill operation "least common multiple of {a} and {b}" (a b : Nat) := Nat.lcm a b
distill operation "least common multiple of {a} and {b}" (a b : Int) := Int.lcm a b

/-- No number greater than 1 divides both. -/
distill phrase "{a} and {b} are coprime" (a b : Int) := Int.gcd a b = 1
/-- No number greater than 1 divides both. -/
distill phrase "{a} and {b} are relatively prime" (a b : Int) := Int.gcd a b = 1
/-- No number greater than 1 divides all three. Two of them can still have a common divisor. -/
distill phrase "{a}, {b}, and {c} are coprime" (a b c : Nat) := Nat.gcd (Nat.gcd a b) c = 1
/-- No number greater than 1 divides all three. Two of them can still have a common divisor. -/
distill phrase "{a}, {b}, and {c} are coprime" (a b c : Int) := Int.gcd (Int.gcd a b) c = 1
/-- No number greater than 1 divides all three. Two of them can still have a common divisor. -/
distill phrase "{a}, {b}, and {c} are relatively prime" (a b c : Nat) := Nat.gcd (Nat.gcd a b) c = 1
/-- No number greater than 1 divides all three. Two of them can still have a common divisor. -/
distill phrase "{a}, {b}, and {c} are relatively prime" (a b c : Int) := Int.gcd (Int.gcd a b) c = 1

/-- A natural number can divide an integer. -/
distill phrase "{a} divides {b}" (a : Nat) (b : Int) := (a : Int) ∣ b

/-! "The greatest common divisor of a, b, and c": see `elabConceptTerm`. -/

instance : Std.Associative fun a b : Int => (Int.gcd a b : Int) := ⟨fun a b c => congrArg _ (Int.gcd_assoc a b c)⟩
instance : Std.Associative fun a b : Int => (Int.lcm a b : Int) := ⟨fun a b c => congrArg _ (Int.lcm_assoc a b c)⟩
instance : Std.Associative (α := Set α) (· ∪ ·) := ⟨fun _ _ _ => Set.ext (fun _ h => or_assoc.1 h) (fun _ h => or_assoc.2 h)⟩
instance : Std.Associative (α := Set α) (· ∩ ·) := ⟨fun _ _ _ => Set.ext (fun _ h => and_assoc.1 h) (fun _ h => and_assoc.2 h)⟩

distill latex (Nat.gcd a b) "\\gcd(#a, #b)"
distill latex (Nat.gcd (Nat.gcd a b) c) "\\gcd(#a, #b, #c)"
distill latex (Int.gcd a b) "\\gcd(#a, #b)"
distill latex (Int.gcd (Int.gcd a b) c) "\\gcd(#a, #b, #c)"
distill latex (Nat.lcm a b) "\\operatorname{lcm}(#a, #b)"
distill latex (Nat.lcm (Nat.lcm a b) c) "\\operatorname{lcm}(#a, #b, #c)"
distill latex (Int.lcm a b) "\\operatorname{lcm}(#a, #b)"
distill latex (Int.lcm (Int.lcm a b) c) "\\operatorname{lcm}(#a, #b, #c)"

open Lean Meta Elab Term in
/-- `gcd(a, b, c)`, where nothing of the author's is called `gcd` -/
@[term_elab Distill.English.fnAppNoSpace] def elabCommonDivisor : TermElab := fun stx type? => do
  let some (ofNat, ofInt) := [(`gcd, (``Nat.gcd, ``Int.gcd)), (`lcm, (``Nat.lcm, ``Int.lcm))].lookup stx[0].getId.eraseMacroScopes
    | throwUnsupportedSyntax
  if (← resolveId? stx[0] (withInfo := false)).isSome then throwUnsupportedSyntax
  let args := stx[2].getSepArgs
  if h : args.size < 2 then throwErrorAt stx "'{stx[0].getId.eraseMacroScopes}' is about two numbers or more" else
  let read (type? : Option Expr) : TermElabM (Array Expr) := args.mapM fun a => do
    instantiateMVars (← withSynthesize (elabTerm a (if a.isNatLit?.isSome then type? else none)))
  -- In gcd(0, a), the 0 is of the kind of `a`.
  let known? ← withoutModifyingState do
    for a in args do
      unless a.isNatLit?.isSome do return some (← whnfR (← instantiateMVars (← inferType (← withSynthesize (elabTerm a none)))))
    return none
  let numbers ← read ((known?.filter fun type => type.isConstOf ``Nat || type.isConstOf ``Int).getD (mkConst ``Nat))
  let types ← numbers.mapM fun a => do whnfR (← instantiateMVars (← inferType a))
  for a in args, type in types do
    unless type.isConstOf ``Nat || type.isConstOf ``Int do throwErrorAt a "'{stx[0].getId.eraseMacroScopes}' is about whole numbers, and this is none"
  let isNat := types.all (·.isConstOf ``Nat)
  let asInt (a : Expr) : TermElabM Expr := do
    if isNat || (← whnfR (← inferType a)).isConstOf ``Int then return a
    mkCoe (mkConst ``Int) a
  let op := Lean.mkConst (if isNat then ofNat else ofInt)
  let mut found := numbers[0]!
  for a in numbers.toList.drop 1 do found := mkApp2 op (← asInt found) (← asInt a)
  ensureHasType type? found

open Lean PrettyPrinter Delaborator SubExpr in
/-- `gcd(a, b, c)` in a sentence. Lean itself writes `(↑(a.gcd b)).gcd c`. -/
private partial def delabCommonDivisor (word : Name) (heads : List Name) : Delab := do
  unless Core.distill.onPaper.get (← getOptions) do failure
  -- In a document with a `gcd` of its own, that would be the author's.
  if !(← resolveGlobalName word).isEmpty || (← getLCtx).usesUserName word then failure
  let rec numbers : DelabM (Array Term) := do
    let e ← getExpr
    if heads.any (e.isAppOfArity · 2) then
      return (← withAppFn (withAppArg numbers)).push (← withAppArg Delaborator.delab)
    -- `↑(gcd a b)`
    if e.isAppOfArity ``Nat.cast 3 && heads.any (e.appArg!.isAppOfArity · 2) then return ← withAppArg numbers
    return #[← Delaborator.delab]
  let found ← numbers
  return ⟨mkNode ``Distill.English.fnAppNoSpace #[mkIdent word, mkAtom "(", mkNullNode (mkSepArray found (mkAtom ",")), mkAtom ")"]⟩

open Lean PrettyPrinter Delaborator in
@[delab app.Int.gcd, delab app.Nat.gcd] def delabGcd : Delab := delabCommonDivisor `gcd [``Int.gcd, ``Nat.gcd]
open Lean PrettyPrinter Delaborator in
@[delab app.Int.lcm, delab app.Nat.lcm] def delabLcm : Delab := delabCommonDivisor `lcm [``Int.lcm, ``Nat.lcm]

/-! ## Reasons -/

/-- A prime that divides a power, or a product, divides the base or a factor. Common divisors, and what they say about powers. -/
proof_method (cite_only) (explains := dvd_of_dvd_pow pow_dvd_pow not_dvd_both not_dvd_all dvd_or_dvd_of_dvd_mul
  dvd_of_dvd_pow_nat pow_dvd_pow_nat not_dvd_both_nat not_dvd_all_nat dvd_or_dvd_of_dvd_mul_nat) "divisibility of powers", "divisibility", "Euclid's lemma" := distill_divisibility

distill obvious Distill.exists_eq_mul
distill fact Distill.dvd_of_dvd_pow Distill.dvd_of_dvd_pow_nat "a prime that divides a power divides its base"
distill fact Distill.pow_dvd_pow Distill.pow_dvd_pow_nat "if $p$ divides $b$ and $k ≤ n$, then $p^k$ divides $b^n$"
distill fact Distill.not_dvd_both Distill.not_dvd_all Distill.not_dvd_both_nat Distill.not_dvd_all_nat "no number greater than 1 divides all of several coprime numbers"
distill fact Distill.dvd_or_dvd_of_dvd_mul Distill.dvd_or_dvd_of_dvd_mul_nat "a prime that divides a product divides one of its factors"

/-- Everything is looked at for each remainder that the numbers can have. -/
proof_method (cite_only) "looking at all remainders", "looking at remainders", "remainders", "modular arithmetic" := distill_remainders

/-! ## Dividing by a common divisor

"We may assume that gcd(a, b, c) = 1" is said of an equation such as 2a^n + 3b^n = 4c^n: with `a = d * a'`, `b = d * b'` and `c = d * c'`, it holds for
`a'`, `b'` and `c'` as well, since both sides have the factor `d ^ n`. -/

theorem exists_coprime (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) : ∃ d a' b' : Int, 0 < d ∧ a = d * a' ∧ b = d * b' ∧ Int.gcd a' b' = 1 := by
  have pos : 0 < Int.gcd a b := by
    rcases h with h | h
    · exact Int.gcd_pos_of_ne_zero_left _ h
    · exact Int.gcd_pos_of_ne_zero_right _ h
  exact ⟨Int.gcd a b, a / Int.gcd a b, b / Int.gcd a b, by omega, (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm,
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm, Int.gcd_ediv_gcd_ediv_gcd pos⟩

theorem exists_coprime_three (a b c : Int) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ d a' b' c' : Int, 0 < d ∧ a = d * a' ∧ b = d * b' ∧ c = d * c' ∧ Int.gcd (Int.gcd a' b') c' = 1 := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have hc : c ≠ 0 := by omega
    refine ⟨c.natAbs, 0, 0, c.sign, by omega, by simp, by simp, ?_, ?_⟩
    · rw [Int.mul_comm]; exact (Int.sign_mul_natAbs c).symm
    · simp [Int.natAbs_sign_of_ne_zero hc]
  · obtain ⟨e, x, y, _, ha, hb, hxy⟩ := exists_coprime a b (by omega)
    obtain ⟨d, e', c', hd, he, hc, h1⟩ := exists_coprime e c (by omega)
    refine ⟨d, e' * x, e' * y, c', hd, by rw [ha, he, Int.mul_assoc], by rw [hb, he, Int.mul_assoc], hc, ?_⟩
    rw [Int.gcd_mul_left, hxy, Nat.mul_one, ← h1]
    simp [Int.gcd]

theorem pos_of_mul_pos {d a : Int} (hd : 0 < d) (h : 0 < d * a) : 0 < a := Int.pos_of_mul_pos_left (Int.mul_comm d a ▸ h) hd

theorem exists_coprime_nat (a b : Nat) (h : a ≠ 0 ∨ b ≠ 0) : ∃ d a' b' : Nat, 0 < d ∧ a = d * a' ∧ b = d * b' ∧ Nat.gcd a' b' = 1 := by
  have pos : 0 < Nat.gcd a b := by
    rcases h with h | h
    · exact Nat.gcd_pos_of_pos_left _ (by omega)
    · exact Nat.gcd_pos_of_pos_right _ (by omega)
  exact ⟨Nat.gcd a b, a / Nat.gcd a b, b / Nat.gcd a b, pos, (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm, by
      have h2 := Nat.gcd_mul_left (Nat.gcd a b) (a / Nat.gcd a b) (b / Nat.gcd a b)
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)] at h2
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)⟩

theorem exists_coprime_three_nat (a b c : Nat) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ d a' b' c' : Nat, 0 < d ∧ a = d * a' ∧ b = d * b' ∧ c = d * c' ∧ Nat.gcd (Nat.gcd a' b') c' = 1 := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    exact ⟨c, 0, 0, 1, by omega, by simp, by simp, by simp, by simp⟩
  · obtain ⟨e, x, y, _, ha, hb, hxy⟩ := exists_coprime_nat a b (by omega)
    obtain ⟨d, e', c', hd, he, hc, h1⟩ := exists_coprime_nat e c (by omega)
    refine ⟨d, e' * x, e' * y, c', hd, by rw [ha, he, Nat.mul_assoc], by rw [hb, he, Nat.mul_assoc], hc, ?_⟩
    rw [Nat.gcd_mul_left, hxy, Nat.mul_one, ← h1]

theorem eq_of_mul_eq_nat (d : Nat) {m k : Nat} (hd : 0 < d) (h : d * m = d * k) : m = k := Nat.eq_of_mul_eq_mul_left hd h
theorem pos_of_mul_pos_nat {d a : Nat} (h : 0 < d * a) : 0 < a := Nat.pos_of_mul_pos_left h

/-- How a fact about the numbers goes over to those that are left when the common divisor is taken out -/
private inductive GoesOver where
  /-- It does not change. -/
  | same
  /-- It is the sign of one of them, and the divisor is positive. -/
  | sign
  /-- Both sides have this power of the divisor, or the divisor itself. -/
  | divided (exponent? : Option Nat)
  | other

open Lean Meta Elab Tactic Core in
/-- From a statement about all numbers with `gcd(a, b, c) = 1` to one about all numbers, for equations with the same power of the common divisor on both sides -/
@[distill_reduction] partial def divideByCommonDivisor : Reduction := fun general => withMainContext do
  -- What is assumed is what the statement asks for last.
  let type ← instantiateMVars general.type
  let (xs, isNumber, powers, exponents, isNat) ← forallTelescope type fun args _ => do
    let types ← args.mapM fun x => do instantiateMVars (← inferType x)
    let objects ← args.filterM fun x => return !(← isProp (← inferType x))
    let some (_, gcd, one) := (types.back?.getD type).eq? | throwError "this is not about a common divisor"
    unless one.nat? == some 1 do throwError "this is not about a common divisor"
    let rec numbers (e : Expr) : MetaM (Array Expr) := do
      let e := e.consumeMData
      if let some (_, e) ← conversion? e then return ← numbers e
      unless e.isAppOfArity ``Int.gcd 2 || e.isAppOfArity ``Nat.gcd 2 do return #[e]
      let (a, b) := (e.getArg! 0, e.getArg! 1)
      return (← numbers a) ++ (← numbers b)
    let said ← numbers gcd
    unless said.size > 1 && said.all objects.contains && objects.all said.contains do throwError "this is not about these numbers"
    let mut exponents := #[]
    for type in types do
      let mut todo := #[type]
      repeat
        let some e := todo.back? | break
        todo := todo.pop
        if let (``HPow.hPow, #[_, _, _, _, a, n]) := e.getAppFnArgs then
          if said.contains a && !exponents.contains n then exponents := exponents.push n
        if let .app f a := e then todo := todo ++ #[f, a]
    return (← objects.mapM (·.fvarId!.getUserName), args.pop.map objects.contains, exponents, ← exponents.mapM fun n => ppExprClean n,
      gcd.isAppOf ``Nat.gcd)
  let lemma_ ← match xs.size with | 2 => pure "exists_coprime" | 3 => pure "exists_coprime_three" | _ => throwError "too many numbers"
  let suffix := if isNat then "_nat" else ""
  let isUsed (x : Name) : MetaM Bool := return (← getLCtx).usesUserName x
  let mut names := #[]
  for x in #[`d] ++ (← xs.mapM fun x => return .mkSimple (x.toString ++ "'")) ++ #[`hd, `hcoprime] do
    let mut x := x
    while (← isUsed x) || names.contains x || xs.contains x do x := .mkSimple (x.toString ++ "'")
    names := names.push x
  let d := names[0]!
  let smaller := (names.extract 1 (xs.size + 1)).toList.map toString
  let (hd, coprime) := (names[xs.size + 1]!, names.back!)
  let first := s!"obtain ⟨{d}, {", ".intercalate smaller}, {hd}, {String.join (xs.toList.map fun _ => "rfl, ")}{coprime}⟩ := \
    Distill.{lemma_}{suffix} {" ".intercalate (xs.toList.map toString)} (by omega)"
  let run (g : MVarId) (lean : String) : TacticM (List MVarId) := do
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic lean | throwError "not a tactic"
    let others ← getGoals
    setGoals [g]
    withoutRecover <| evalTactic stx
    let left ← getGoals
    setGoals others
    return left
  let [g] ← run (← getMainGoal) first | throwError "this did not work"
  let mut left := smaller
  let mut last := s!"refine {general.userName}"
  for isNumber in isNumber do
    last := s!"{last} {if isNumber then left.headD "" else "?_"}"
    if isNumber then left := left.drop 1
  last := s!"{last} {coprime}"
  let mut lean := #[first, last]
  let original := (← xs.mapM fun x => do return (← getLCtx).findFromUserName? x).filterMap id
  let mut (positives, divided, others) := (#[], #[], #[])
  for goal in ← g.withContext (run g last) do
    let positive := if isNat then "Nat.pow_pos" else "Int.pow_pos"
    let cancel (factor isPositive why : String) := if isNat then s!"exact Distill.eq_of_mul_eq_nat ({factor}) {isPositive} {why}"
      else s!"exact Int.eq_of_mul_eq_mul_left (a := {factor}) (Int.ne_of_gt {isPositive}) {why}"
    -- The lowest power comes first: with a higher one, the goal can be shown as well, and then the sentence would name the wrong factor.
    let order := (Array.range exponents.size).qsort fun i j => (powers[i]!.nat?.getD 1000) < (powers[j]!.nat?.getD 1000)
    let ways : List (String × GoesOver) := [("assumption", .same),
        (if isNat then "exact Distill.pos_of_mul_pos_nat (by assumption)" else s!"exact Distill.pos_of_mul_pos {hd} (by assumption)", .sign),
        (cancel (toString d) (toString hd) "(by grobner)", .divided none)] ++
      order.toList.map (fun i =>
        (cancel s!"{d} ^ ({exponents[i]!})" s!"({positive} {hd})" s!"(by simp only [{if isNat then "Nat" else "Int"}.mul_pow] at *; grobner)", .divided (some i))) ++
      [("grind", .other)]
    let some (way, how) ← ways.findM? fun (way, _) => goal.withContext do
        let before ← Tactic.saveState
        try if (← run goal way).isEmpty then return true catch _ => pure ()
        restoreState before
        return false
      | throwError "not every fact is kept"
    lean := lean.push s!"· {way}"
    let type ← goal.withContext do instantiateMVars (← goal.getType)
    match how with
    | .same => pure ()
    | .sign => positives := positives.push (type, way)
    | .divided n? => divided := divided.push (type, n?, way)
    | .other => others := others.push (type, way)
  setGoals []
  let said ← g.withContext do
    let lctx ← getLCtx
    let some divisor := lctx.findFromUserName? d | throwError "no divisor"
    let quotients := (names.extract 1 (xs.size + 1)).filterMap lctx.findFromUserName?
    let some isCoprime := lctx.findFromUserName? coprime | throwError "not coprime"
    let times (x : LocalDecl) : MetaM Expr := mkMul divisor.toExpr x.toExpr
    let claim (e : Expr) : MetaM Phrase := do (← Formula.of e).asClaim
    -- `x` in "0 < x" and "x > 0"
    let positive? (fact : Expr) : Option Expr := match fact.consumeMData.getAppFnArgs with
      | (``LT.lt, #[_, _, zero, x]) | (``GT.gt, #[_, _, x, zero]) => if zero.nat? == some 0 || zero.int? == some 0 then some x else none
      | _ => none
    let list (ps : Array Phrase) := listPhrases ps.toList
    -- What the numbers were, for the sentence that introduces the others. In this context, they are products already.
    withLocalDeclsDND (← original.mapM fun x => return (x.userName, x.type)) fun before => do
      let products ← (before.zip quotients).mapM fun (x, y) => do (← Formula.of (← mkEq x (← times y))).phrase
      let some (_, gcd, _) := (← instantiateMVars isCoprime.type).eq? | throwError "not coprime"
      let gcd := gcd.replaceFVars (quotients.map (·.toExpr)) before
      let names (xs : Array Expr) : MetaM Phrase := return list (← xs.mapM fun x => do (← Formula.of x).phrase)
      let mut said : Array (Phrase × Option String) := #[
        (say "Let {d} be {gcd}, and write {products}." [("d", ← (← Formula.of divisor.toExpr).phrase), ("gcd", ← (← Formula.of gcd).phrase), ("products", list products)], some first),
        (say "Then {coprime}." [("coprime", ← claim isCoprime.type)], some first)]
      unless positives.isEmpty do
        let words ← if quotients.all fun x => positives.any fun (fact, _) => positive? fact == some x.toExpr then
            pure (say "Since {numbers} are positive, so are {others}." [("numbers", ← names (before.push divisor.toExpr)), ("others", ← names (quotients.map (·.toExpr)))])
          else pure (say "Since {d}, we also have that {facts}." [("d", ← claim (← mkLt (← mkNumeral divisor.type 0) divisor.toExpr)), ("facts", list (← positives.mapM (claim ·.1)))])
        said := said.push (words,
          some ("\n".intercalate (positives.map (·.2)).toList))
      for (type, n?, way) in divided do
        let whole := type.replaceFVars (quotients.map (·.toExpr)) (← quotients.mapM (times ·))
        let factor ← match n? with
          | some n => mkAppM ``HPow.hPow #[divisor.toExpr, powers[n]!]
          | none => pure divisor.toExpr
        said := said.push (say "Dividing both sides of {whole} by {factor}, we have that {claim}."
          [("whole", ← claim whole), ("factor", ← (← Formula.of factor).phrase), ("claim", ← claim type)], some way)
      for (type, way) in others do
        said := said.push (say "From what is known, we also have that {claim}." [("claim", ← claim type)], some way)
      return said.push (say "So {after} can take the place of {before}." [("after", ← names (quotients.map (·.toExpr))), ("before", ← names before)], some last)
  return ("\n".intercalate lean.toList, { sentences := said })

end Distill
