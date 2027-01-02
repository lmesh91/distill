import Distill.Core.Arithmetic
import Distill.Core.Formula
import Distill.English.Routine

/-!
# The steps of a fact about divisibility

"Then a^n is even" is one step for `omega`, once it knows that 4 divides b^n. A reader wants to see what it did: "Since b is even and n ≥ 2, 4 divides b^n.
Since 2a^n + 3b^n = 4c^n, we have that 2a^n = 4c^n - 3b^n. So 4 divides 2a^n and a^n is even."

`numberSteps` finds such steps. Each is a claim with the facts that it follows from, and no more of them than it needs. This is only a plan:
what the page shows are the sentences that Lean has read and checked one after another, as if the author had written them (see `recordPassage`).
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- A step of a passage -/
structure NumberStep where
  claims : Array Expr
  /-- What they follow from. Some of it can be what the steps before have claimed. -/
  facts : Array Expr
  /-- What a library calls the reason, if it is more than arithmetic. -/
  reason : String := ""
  /-- Why that is so, for a reader who asks once more. -/
  why : Array NumberStep := #[]
  deriving Inhabited

/-- A truth about all numbers, such as "a^2 ≡ 0 (mod 3) or a^2 ≡ 1 (mod 3)", is a detail of the one step that uses it. Without it, the steps are still about what
the proof knows. A step that stands on nothing else keeps it. -/
def nested (steps : Array NumberStep) : Array NumberStep := Id.run do
  let isGeneral (s : NumberStep) := s.facts.isEmpty && !s.reason.isEmpty
  let usesOf (s : NumberStep) := steps.filter fun t => s.claims.any t.facts.contains
  let hasOthers (t : NumberStep) := t.facts.any fun f => !steps.any fun s => isGeneral s && s.claims.contains f
  let isDetail (s : NumberStep) := isGeneral s && (usesOf s).size == 1 && (usesOf s).all hasOthers
  return steps.filter (!isDetail ·) |>.map fun t =>
    let details := steps.filter fun s => isDetail s && s.claims.any t.facts.contains
    { t with facts := t.facts.filter fun f => !details.any (·.claims.contains f), why := details ++ t.why }

/-- Something known, as it was said, and as `omega` can read it: `2 ∣ b` for "b is even" -/
private structure Known where
  said : Expr
  plain : Expr
  deriving Inhabited

/-- What is known about a power because of something about its base -/
private structure PowerFact where
  base : Expr
  exponent : Expr
  fact : Known
  /-- `k`, if this says that `p ^ k` divides the power for a prime `p` that divides the base. Otherwise it says which remainders the power can have. -/
  divisor? : Option (Nat × Nat)
  /-- What each remainder of the base says about the power -/
  cases : Array Expr := #[]
  deriving Inhabited

private structure Search where
  known : Array Known
  steps : Array NumberStep := #[]

private abbrev SearchM := StateT Search TacticM

/-- `e` with `m ∣ t` in place of other words for it -/
private def plain (e : Expr) : TacticM Expr := do
  let before ← saveState
  let goal ← mkFreshExprSyntheticOpaqueMVar e
  let facts ← (← getLCtx).decls.toArray.filterMap id |>.filterMapM fun d => return if !d.isImplementationDetail && (← isProp d.type) then some d.fvarId else none
  let (g, _) ← asDivisibility (← goal.mvarId!.tryClearMany facts)
  let said ← instantiateMVars (← g.getType)
  before.restore
  return said.consumeMData

private def asKnown (e : Expr) : TacticM Known := return { said := e, plain := ← plain e }

private def isWhole (e : Expr) : MetaM Bool := do
  let type ← instantiateMVars (← inferType e)
  return type.isConstOf ``Int || type.isConstOf ``Nat

private partial def subterms (e : Expr) (found : Array Expr := #[]) : Array Expr :=
  if found.size > 300 then found else match e with
  | .app f a => subterms a (subterms f (found.push e))
  | .mdata _ e => subterms e found
  | .lam .. | .forallE .. | .letE .. => found
  | _ => found.push e

private def powersIn (es : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let mut found := #[]
  for e in es.flatMap (subterms ·) do
    if e.isAppOfArity ``HPow.hPow 6 then
      let (b, n) := (e.getArg! 4, e.getArg! 5)
      if b.hasFVar && !found.contains (b, n) then if ← isWhole b then found := found.push (b, n)
  return found

/-- The numbers that something is divided by -/
private def divisorsIn (es : Array Expr) : Array Nat := Id.run do
  let mut found := #[]
  for e in es.flatMap (subterms ·) do
    let m? := if e.isAppOfArity ``Dvd.dvd 4 then (e.getArg! 2).int? <|> (e.getArg! 2).nat?.map Int.ofNat
      else if e.isAppOfArity ``HMod.hMod 6 then (e.getArg! 5).int? <|> (e.getArg! 5).nat?.map Int.ofNat else none
    if let some m := m? then if m > 1 && m < 50 && !found.contains m.toNat then found := found.push m.toNat
  return found

private def isPrime (p : Nat) : Bool := p ≥ 2 && (List.range p).all fun d => d < 2 || p % d != 0

private def numeralLike (x : Expr) (n : Nat) : MetaM Expr := do
  if (← instantiateMVars (← inferType x)).isConstOf ``Nat then return mkNatLit n else return toExpr (n : Int)

private def mkDvd (m : Nat) (x : Expr) : MetaM Expr := do mkAppM ``Dvd.dvd #[← numeralLike x m, x]

/-- What is known about the powers in `es`, by what is known about their bases -/
private def powerFacts (known : Array Known) (es : Array Expr) : TacticM (Array PowerFact) := do
  let facts := known.map (·.plain)
  let divisors := divisorsIn es
  let primes := (Array.range 50).filter fun p => isPrime p && (divisors.any (· % p == 0) || (divisors.isEmpty && p < 4))
  let mut ofRemainders := #[]
  let mut ofDivisors := #[]
  for (base, exponent) in (← powersIn es).extract 0 6 do
    let power ← mkAppM ``HPow.hPow #[base, exponent]
    for p in primes.extract 0 3 do
      unless ← isClearFrom facts (← mkDvd p base) do continue
      for k in [3, 2, 1] do
        unless ← isClearFrom facts (← mkAppM ``LE.le #[mkNatLit k, exponent]) do continue
        let said ← mkDvd (p ^ k) power
        ofDivisors := ofDivisors.push { base, exponent, fact := { said, plain := said }, divisor? := some (p, k) }
        break
    -- "a^2 ≡ 0 (mod 3) or a^2 ≡ 1 (mod 3)", if the library has such words
    let some congruent := (← getEnv).find? `Distill.Congruent | continue
    unless (← inferType power).isConstOf ``Int do continue
    if let some n := exponent.nat? then if n > 1 && n < 10 then for m in divisors.filter (· < 10) do
      let some last := ((List.range m).map fun r => r ^ n % m).eraseDups.mergeSort.reverse |> some | continue
      -- If every remainder is possible, this says nothing.
      if last.length == m then continue
      let options ← last.mapM fun r => pure (mkApp3 (mkConst congruent.name) (toExpr (m : Int)) power (toExpr (Int.ofNat r)))
      let some said := options.foldl (fun (rest? : Option Expr) e => some (rest?.elim e (mkOr e ·))) none | continue
      let congruentTo (x : Expr) (r : Nat) := mkApp3 (mkConst congruent.name) (toExpr (m : Int)) x (toExpr (Int.ofNat r))
      let cases ← if m > 5 then pure #[] else (Array.range m).mapM fun r => mkArrow (congruentTo base r) (congruentTo power (r ^ n % m))
      ofRemainders := ofRemainders.push { base, exponent, fact := ← asKnown said, divisor? := none, cases }
  return ofRemainders ++ ofDivisors

/-- A sum as its terms with their factors: `2 * x - 3 * y + 1` -/
private structure Sum where
  terms : Array (Int × Expr) := #[]
  rest : Int := 0
  deriving Inhabited

private def Sum.scale (k : Int) (s : Sum) : Sum := { terms := s.terms.map fun (c, x) => (k * c, x), rest := k * s.rest }
private def Sum.add (s t : Sum) : Sum := Id.run do
  let mut terms := s.terms
  for (c, x) in t.terms do
    match terms.findIdx? (·.2 == x) with
    | some i => terms := terms.modify i fun (d, x) => (c + d, x)
    | none => terms := terms.push (c, x)
  return { terms := terms.filter (·.1 != 0), rest := s.rest + t.rest }

private partial def sumOf (e : Expr) : Sum := match e.consumeMData.int? with
  | some n => { rest := n }
  | none => match e.consumeMData.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => (sumOf a).add (sumOf b)
    | (``HSub.hSub, #[_, _, _, _, a, b]) => (sumOf a).add ((sumOf b).scale (-1))
    | (``Neg.neg, #[_, _, a]) => (sumOf a).scale (-1)
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if let some k := a.int? then (sumOf b).scale k else if let some k := b.int? then (sumOf a).scale k else { terms := #[(1, e)] }
    | _ => { terms := #[(1, e)] }

/-- The sum as a term, with what is added before what is taken away -/
private def Sum.write (s : Sum) : MetaM Expr := do
  let times (c : Int) (x : Expr) : MetaM Expr := if c == 1 then return x else mkAppM ``HMul.hMul #[toExpr c, x]
  let (plus, minus) := s.terms.partition (·.1 > 0)
  let mut parts ← plus.mapM fun (c, x) => times c x
  if s.rest > 0 then parts := parts.push (toExpr s.rest)
  let mut taken ← minus.mapM fun (c, x) => times (-c) x
  if s.rest < 0 then taken := taken.push (toExpr (-s.rest))
  let mut out ← match parts[0]? with
    | some first => (parts.extract 1).foldlM (fun sum x => mkAppM ``HAdd.hAdd #[sum, x]) first
    | none => pure (toExpr (0 : Int))
  for x in taken do out ← mkAppM ``HSub.hSub #[out, x]
  return out

private def claim (claims facts : Array Expr) (reason := "") (why : Array NumberStep := #[]) : SearchM Unit := do
  let new ← claims.mapM (asKnown ·)
  modify fun s => { steps := s.steps.push { claims, facts, reason, why }, known := s.known ++ new }

private def equation? (k : Known) : Option Sum := do
  let (T, a, b) ← k.plain.eq?
  guard (T.isConstOf ``Int)
  return (sumOf a).add ((sumOf b).scale (-1))

/-- What is known and says the same as `goal` -/
private def found? (goal : Known) : SearchM (Option Known) := do
  (← get).known.findM? fun k => do
    if k.plain == goal.plain then return true
    (withReducible (withoutModifyingState (isDefEq k.plain goal.plain)) : MetaM Bool)

/-- What "a^2 ≡ 0 (mod 3) or a^2 ≡ 1 (mod 3)" says: the modulus, the number, and its remainders, each with its fact -/
private partial def remaindersIn? (fact : Expr) : Option (Nat × Expr × Array (Nat × Expr)) := do
  if let (``Or, #[p, q]) := fact.consumeMData.getAppFnArgs then
    let ((m, x, rs), (m', x', rs')) := (← remaindersIn? p, ← remaindersIn? q)
    guard (m == m' && x == x')
    return (m, x, rs ++ rs')
  guard (fact.isAppOfArity `Distill.Congruent 3)
  return (← (fact.getArg! 0).int?.map Int.toNat, fact.getArg! 1, #[(← (fact.getArg! 2).int?.map Int.toNat, fact)])

/-- Why `x` leaves no remainder but 0, if `m` divides `sum`: "If a^2 ≡ 1 (mod 3), then c^2 ≡ 2 (mod 3)", and a square does not leave that. Only for sums of two terms. -/
private def ruledOut (sum : Sum) (x : Expr) (m : Nat) (divides : Expr) (remainders : Array Known) : MetaM (Array NumberStep) := do
  let of? (y : Expr) := remainders.findSome? fun k => do
    let (m', z, rs) ← remaindersIn? k.said
    guard (m' == m && z == y)
    return (k.said, rs)
  let #[(c, _), (d, y)] := sum.terms.filter (·.2 == x) ++ sum.terms.filter (·.2 != x) | return #[]
  let (some (_, ofX), some (known, ofY)) := (of? x, of? y) | return #[]
  let mut steps := #[]
  for (r, isR) in ofX do
    if r == 0 then continue
    let #[s] := (Array.range m).filter fun (s : Nat) => (c * (r : Int) + d * (s : Int) + sum.rest) % (m : Int) == 0 | return #[]
    if ofY.any (·.1 == s) then return #[]
    let follows ← mkArrow isR (mkApp3 isR.getAppFn (isR.getArg! 0) y (toExpr (Int.ofNat s)))
    steps := steps ++ #[{ claims := #[follows], facts := #[divides] }, { claims := #[mkNot isR], facts := #[known, follows] }]
  return steps

/-- `m ∣ c * x`, from an equation with `x` in it: "2a^n = 4c^n - 3b^n. So 4 divides 2a^n and 2 divides a^n." Returns whether it was said. -/
private def byEquation (goal : Known) (needed : Array Known) (remainders : Array Known) : SearchM Bool := do
  let some (m : Nat) := (divisorsIn #[goal.plain])[0]? | return false
  unless goal.plain.isAppOfArity ``Dvd.dvd 4 do return false
  let #[(c₀, x)] := (sumOf goal.plain.appArg!).terms | return false
  for e in needed do
    let some sum := equation? e | continue
    let some (c, _) := sum.terms.find? (·.2 == x) | continue
    let others := needed.filter (·.said != e.said)
    if !remainders.isEmpty then
      -- What `m` divides makes no difference: "3 divides 2a^2 - 4c^2".
      let rest := sum.terms.filter fun (c, _) => c % (m : Int) != 0
      if rest.size == sum.terms.size || rest.isEmpty then return false
      let rest : Sum := { terms := rest, rest := sum.rest }
      let divides ← mkDvd m (← (if (rest.terms[0]?.any (·.1 < 0)) then rest.scale (-1) else rest).write)
      unless ← isClearFrom ((others.push { said := divides, plain := divides }).map (·.plain)) goal.plain do return false
      claim #[divides] #[e.said]
      claim #[goal.said] (others.map (·.said) |>.push divides) (why := ← ruledOut rest x m divides remainders)
      return true
    let sum := if c < 0 then sum.scale (-1) else sum
    let c : Nat := c.natAbs
    let rest := { sum with terms := sum.terms.filter (·.2 != x) }.scale (-1)
    if rest.terms.isEmpty then return false
    let left ← Sum.write { terms := #[((c : Int), x)] }
    let moved ← mkEq left (← rest.write)
    -- The equation can already say this.
    let isMoved := e.plain.eq?.any (·.2.1 == left)
    unless isMoved do claim #[moved] #[e.said]
    let facts := others.map (·.said) |>.push (if isMoved then e.said else moved)
    if c₀.natAbs == c then
      claim #[goal.said] facts
      return true
    let factor := if Nat.gcd c m == 1 then m else m * c
    let first ← mkDvd factor left
    if ← isClearFrom ((others.map (·.plain)).push moved) first <&&> isClearFrom #[first] goal.plain then
      match ← found? { said := first, plain := first } with
      | some known => claim #[goal.said] #[known.said]
      | none =>
        -- "So 2 divides 3b^n. So b^n is even by Euclid's lemma.": that 3 is odd is an idea of its own, and that 4 divides 2a^n only has to be read.
        if c > 1 && Nat.gcd c m == 1 && isPrime m then
          claim #[first] facts
          claim #[goal.said] #[first] "Euclid's lemma"
        else claim #[first, goal.said] facts
    else claim #[goal.said] facts
    return true
  return false

/-- `goal` by arithmetic, from what is known and what that says about powers -/
private def byArithmetic (goal : Known) : SearchM Bool := do
  let known := (← get).known
  let powers ← powerFacts known ((known.map (·.plain)).push goal.plain)
  let all : Array (Known × Option PowerFact) := powers.map (fun p => (p.fact, some p)) ++ known.map ((·, none))
  let some needed ← neededFor? all (·.1.plain) goal.plain | return false
  -- "4 divides b^n" is said, and not "8 divides b^n", if it is enough.
  let atMost (most : Nat) : TacticM (Array Known) := needed.mapM fun (fact, power?) => do
    let some (power, p, k) := do let power ← power?; let (p, k) ← power.divisor?; some (power, p, k) | return fact
    let said ← mkDvd (p ^ min most k) (← mkAppM ``HPow.hPow #[power.base, power.exponent])
    return { said, plain := said }
  let mut (facts, most) := (needed.map (·.1), 3)
  for k in [1, 2] do
    let weaker ← atMost k
    if ← isClearFrom (weaker.map (·.plain)) goal.plain then
      (facts, most) := (weaker, k)
      break
  let mut steps : Array NumberStep := #[]
  for (_, power?) in needed, fact in facts do
    let some power := power? | continue
    let some (p, k) := power.divisor? | 
      let why := power.cases.map fun c => { claims := #[c], facts := #[] }
      steps := steps.push { claims := #[fact.said], facts := #[], reason := "looking at all remainders", why }
      continue
    let ofBase := (← neededFor? known (·.plain) (← mkDvd p power.base)).getD #[]
    let ofExponent := (← neededFor? known (·.plain) (← mkAppM ``LE.le #[mkNatLit (min most k), power.exponent])).getD #[]
    steps := addTo steps #[fact.said] ((ofBase ++ ofExponent).map (·.said))
  for step in steps do claim step.claims step.facts step.reason step.why
  let remainders := (needed.filter fun (_, power?) => power?.any (·.divisor?.isNone)).map (·.1)
  if ← byEquation goal facts remainders then return true
  claim #[goal.said] (facts.map (·.said))
  return true
where
  /-- "8 divides a^n and b^n" is one step. -/
  addTo (steps : Array NumberStep) (claims facts : Array Expr) : Array NumberStep := match steps.back? with
    | some last => if !last.facts.isEmpty then
        steps.pop.push { claims := last.claims ++ claims, facts := last.facts ++ facts.filter (!last.facts.contains ·) } else steps.push { claims, facts }
    | none => #[{ claims, facts }]

/-- The numbers whose greatest common divisor `fact` says is 1 -/
private def coprime? (fact : Expr) : Option (Array Expr) := do
  let (_, d, one) ← fact.eq?
  guard (one.nat? == some 1)
  numbers d
where
  numbers (d : Expr) (depth : Nat := 3) : Option (Array Expr) := do
    let depth + 1 := depth | none
    let d := if d.isAppOfArity ``Nat.cast 3 || d.isAppOfArity ``IntCast.intCast 3 then d.appArg! else d
    guard (d.isAppOfArity ``Nat.gcd 2 || d.isAppOfArity ``Int.gcd 2)
    return ((numbers (d.getArg! 0) depth).getD #[d.getArg! 0]).push (d.getArg! 1)

/-- Show `goal` from what is known, with every step on the way. -/
private partial def show_ (goal : Known) (fuel : Nat := 6) : SearchM Bool := do
  if fuel == 0 then return false
  if (← found? goal).isSome then return true
  if let some (p, q) := goal.plain.and? then
    let (p', q') := goal.said.and?.getD (p, q)
    return (← show_ { said := p', plain := p } fuel) && (← show_ { said := q', plain := q } fuel)
  let before ← get
  if goal.plain.isConstOf ``False then
    for fact in before.known do
      let some numbers := coprime? fact.plain | continue
      let divisors := divisorsIn (before.known.map (·.plain))
      for p in (if divisors.isEmpty then [2, 3] else (List.range 50).filter fun p => isPrime p && divisors.any (· % p == 0)) do
        let parts ← numbers.mapM fun x => mkDvd p x
        if ← parts.allM fun part => show_ { said := part, plain := part } (fuel - 1) then
          let parts ← parts.mapM fun part => return ((← found? { said := part, plain := part }).map (·.said)).getD part
          claim #[goal.said] (parts.push fact.said)
          return true
        set before
  if ← byArithmetic goal then return true
  -- A prime that divides a power divides the base.
  if goal.plain.isAppOfArity ``Dvd.dvd 4 then
    let (some p, x) := ((divisorsIn #[goal.plain])[0]?, goal.plain.appArg!) | return false
    unless isPrime p do return false
    for (base, exponent) in ← powersIn (before.known.map (·.plain)) do
      unless base == x do continue
      let power ← mkDvd p (← mkAppM ``HPow.hPow #[base, exponent])
      if ← show_ { said := power, plain := power } (fuel - 1) then
        claim #[goal.said] #[((← found? { said := power, plain := power }).map (·.said)).getD power] "Euclid's lemma"
        return true
      set before
  return false

/-- The value of a whole number without variables. Lean checks it afterwards, in the sentence that says it. -/
private partial def valueOf? (e : Expr) : Option Int := do
  let e := e.consumeMData
  if let some n := e.int? <|> e.nat?.map Int.ofNat then return n
  let isNat := e.isAppOf ``HSub.hSub && (e.getArg! 0).isConstOf ``Nat
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← valueOf? a) + (← valueOf? b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => if isNat then none else return (← valueOf? a) - (← valueOf? b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← valueOf? a) * (← valueOf? b)
  | (``Neg.neg, #[_, _, a]) => return -(← valueOf? a)
  | (``HPow.hPow, #[_, _, _, _, a, n]) =>
    let n ← valueOf? n
    guard (0 ≤ n && n ≤ 20)
    return (← valueOf? a) ^ n.toNat
  | (``Int.toNat, #[a]) => return (← valueOf? a).toNat
  | (``Nat.cast, #[_, _, a]) => valueOf? a
  | _ => none

/-- "Since n = 1, 2a^n + 3b^n = 8 and 4c^n = 8", after "Let a = 1, b = 2, and c = 2": both sides of an equation between numbers that are known -/
private def byValues (facts : Array Expr) (goal : Expr) : TacticM (Array NumberStep) := do
  let some (T, left, right) := goal.consumeMData.eq? | return #[]
  unless T.isConstOf ``Int || T.isConstOf ``Nat do return #[]
  let lctx ← getLCtx
  -- What the author has just chosen is not said again.
  let mut values : Array (FVarId × Expr × Option Expr) := #[]
  for x in (collectFVars {} goal).fvarIds do
    let some d := lctx.find? x | continue
    if let some v := d.value? (allowNondep := true) then values := values.push (x, v, none)
  for fact in facts do
    let some (_, .fvar x, v) := fact.consumeMData.eq? | continue
    unless v.hasFVar || values.any (·.1 == x) do values := values.push (x, v, some fact)
  let side (e : Expr) : TacticM (Option (Expr × Array Expr)) := do
    let used := values.filter fun (x, _) => e.containsFVar x
    let some n := valueOf? (used.foldl (fun e (x, v, _) => e.replaceFVar (.fvar x) v) e) | return none
    return some (← mkEq e (← if (← inferType e).isConstOf ``Nat then pure (mkNatLit n.toNat) else pure (toExpr n)), used.filterMap (·.2.2))
  if left.hasFVar && right.hasFVar then
    let (some (l, ofLeft), some (r, ofRight)) := (← side left, ← side right) | return #[]
    return #[{ claims := #[l, r], facts := ofLeft ++ ofRight.filter (!ofLeft.contains ·) }]
  return #[]

private partial def conjuncts (fact : Expr) : Array Expr := match fact.consumeMData.and? with
  | some (p, q) => conjuncts p ++ conjuncts q
  | none => #[fact.consumeMData]

/-- Those of `facts` that `goal` needs. A search can use "n ≥ 2" beside "n = 3", or take a fact apart that has nothing to do with it, and nobody has to be told. -/
def neededFacts (facts : Array Formula) (goal : Expr) : TacticM (Array Formula) := do
  let before ← saveState
  try
    let known : Array (Formula × Expr) ← facts.mapM fun fact => return (fact, ← plain fact.expr)
    if let some needed ← neededFor? known (·.2) (← plain goal) then return needed.map (·.1)
    -- It is more than arithmetic, and then only what the others say as well is left out.
    let mut left := known
    for fact in known do
      let others := left.filter (·.1.expr != fact.1.expr)
      if !others.isEmpty && others.size < left.size then if ← isClearFrom (others.map (·.2)) fact.2 then left := others
    return left.map (·.1)
  finally before.restore

/-- The steps by which `goal` follows from `facts`, if they are about what divides what, or if they calculate with numbers. -/
def numberSteps (facts : Array Expr) (goal : Expr) : TacticM (Array NumberStep) := do
  let before ← saveState
  try
    let known := facts.flatMap conjuncts
    let act : TacticM (Array NumberStep) := do
      -- "If n ≥ 3, then 8 divides a^n": the steps are about the case, and a passage cannot suppose something only for itself. So it names what they need.
      if let .forallE _ p q _ := goal.consumeMData then if !q.hasLooseBVars then if ← isProp p then
        let (isShown, { steps, .. }) ← (show_ (← asKnown q)).run { known := ← (known.push p).mapM (asKnown ·) }
        let needed := known.filter fun fact => steps.any (·.facts.contains fact)
        return if isShown && !steps.isEmpty then #[{ claims := #[goal], facts := needed, reason := "divisibility of powers" }] else #[]
      let (isShown, found) ← (show_ (← asKnown goal)).run { known := ← known.mapM (asKnown ·) }
      return if isShown then found.steps else #[]
    let limited (act : TacticM (Array NumberStep)) := tryCatchRuntimeEx (withTimeLimit 30000 act) fun _ => return #[]
    let values ← limited (byValues facts goal)
    if values.isEmpty then limited act else return values
  finally before.restore

end Distill.English
