import Distill

/-!
# Distill can read what it writes

Every move that the informalizer makes is put in words by `Move.say`. Those words must be read back
as the same move, with the same formulas.
-/

namespace Distill.Tests.MovesRoundTrip

open Lean Meta Elab Command Distill Distill.Core Distill.English

/-- A move with its formulas written out, for comparing. Manners and reasons only change the words
around a claim, so they are left out. Sums are not in the samples until English proofs can have them
(issue #231). -/
private def describe (show_ : φ → String) : Move φ ρ → String
  | .introduce items => "introduce " ++ " | ".intercalate (items.toList.map fun
    | .object x none => show_ x
    | .object x (some t) => s!"{show_ x} : {show_ t}"
    | .member f | .fact f | .described _ f => show_ f)
  | .claim claims facts _ _ _ => s!"claim {list claims} from {list facts}"
  | .apply objects claim _ => s!"apply {list objects} {show_ claim}"
  | .reduce goal _ facts => s!"reduce {show_ goal} from {list facts}"
  | .prove goal _ => s!"prove {show_ goal}"
  | .split .. => "split"
  | .cases d count => s!"cases {d.elim "" show_} {count}"
  | .case facts objects => s!"case {list facts} {objects}"
  | .addUp terms => s!"add {list (terms.map (·.2))}"
  | .shortened => "shortened"
  | .obtain objects facts sources _ => s!"obtain {list objects} with {list facts} from {list sources}"
  | .witness objects values works facts => s!"witness {list objects} = {list values} {works} {list facts}"
  | .define objects values => s!"define {list objects} = {list values}"
  | .sameCase fact => s!"same case {show_ fact}"
  | .suppose fact => s!"suppose {show_ fact}"
  | .contradiction facts _ => s!"contradiction {list facts}"
  | .contrapose goal => s!"contrapose {goal.elim "" show_}"
  | .induct object isStrong => s!"induct {isStrong} {object.elim "" show_}"
  | .inductionCase isStep closes => s!"induction case {isStep} {closes}"
  | .supposeFor object _ => s!"suppose for {show_ object}"
  | .wlog fact => s!"wlog {show_ fact}"
  | .done => "done"
  | .omit => "omit"
  | .calculate start links => s!"calculate {show_ start} {list (links.map (·.right))}"
where list (xs : Array φ) := " | ".intercalate (xs.toList.map show_)

/-- Read a sentence as a proof does, leaving out words such as "Similarly," at the start. -/
private def readSentence (sentence : String) : MetaM String := do
  let env ← getEnv
  let body ← match Parser.runParserCategory env `distill_sent_body ((sentence.dropSuffix ".").dropSuffix ":").toString with
    | .ok stx => pure stx
    | .error e => throwError "cannot read '{sentence}': {e}"
  let clause := clauseOf env (mainClause body)
  let some move := readMove? env clause <|> (claimOf? env clause).map (.claim #[·] #[] {} .plain true)
    | throwError "'{sentence}' is not one of the moves"
  return describe (fun f => (f.reprint.getD "").trimAscii.toString) move

private def formulasOf : Move Formula Reason → Array Formula
  | .introduce items => items.flatMap fun
    | .object x t => #[x] ++ t.toArray
    | .member f | .fact f | .described _ f => #[f]
  | .claim claims facts _ _ _ => claims ++ facts
  | .apply objects claim _ => objects.push claim
  | .reduce goal _ facts => facts.push goal
  | .prove goal _ => #[goal]
  | .split parts _ _ => parts
  | .cases d _ => d.toArray
  | .case facts _ => facts
  | .calculate start links => #[start] ++ links.map (·.right)
  | .addUp terms => terms.flatMap fun (times?, term) => times?.toArray.push term
  | .obtain objects facts sources _ => objects ++ facts ++ sources
  | .witness objects values _ facts => objects ++ values ++ facts
  | .define objects values => objects ++ values
  | .suppose fact | .sameCase fact | .wlog fact => #[fact]
  | .contradiction facts _ => facts
  | .contrapose goal => goal.toArray
  | .induct object _ => object.toArray
  | .supposeFor object _ => #[object]
  | .inductionCase .. | .done | .omit | .shortened => #[]

/-- The words of a description. "P holds" says the same as "P". -/
private def words (s : String) : List String :=
  (s.split Char.isWhitespace).toStringList.filter fun w => w != "" && w != "holds"

private def samples : MetaM (Array (Move Formula Reason)) := do
  let prop := mkSort .zero
  withLocalDeclD `P prop fun P => withLocalDeclD `Q prop fun Q => withLocalDeclD `R prop fun R =>
  withLocalDeclD `A (mkApp (mkConst ``Set [.zero]) (mkConst ``Nat)) fun A =>
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let [P, Q, R, PorQ, PimpQ, x, xInA] ←
        [P, Q, R, mkOr P Q, ← mkArrow P Q, x, ← mkAppM ``Membership.mem #[A, x]].mapM (Formula.of ·)
      | throwError "unreachable"
    let subset : Reason := { definition? := findByDecl? (← getEnv) ``Set.Subset }
    let ext : Reason := { theorems := #[{ declName := ``Set.ext, name := .named "extensionality" }] }
    let byName : Reason := { theorems := #[{ declName := ``Or.symm, name := .leanName }] }
    let mut moves := #[
      .introduce #[.object x], .introduce #[.member xInA], .introduce #[.fact P],
      .reduce P {} #[Q], .reduce P ext #[Q, R], .reduce P {}, .reduce P subset, .reduce P ext, .prove P {}, .prove P ext,
      .split #[P, Q] .parts {}, .split #[P, Q] .parts ext, .split #[P, Q] .inclusions ext,
      .split #[P, Q] .extensional ext, .split #[P, Q, R] .parts {}, .split #[P] .extensional ext,
      .cases none (some 2), .cases (some PorQ) (some 2),
      .cases (some PorQ) none, .cases (some x) none, .cases (some x) (some 2), .cases none none, .case #[P] #[], .case #[P, Q] #[], .case #[xInA] #[`x],
      .case #[xInA, P] #[`x], .done, .omit,
      .obtain #[x] #[P, Q] #[] {}, .obtain #[x] #[xInA] #[P] {}, .obtain #[x] #[xInA, P] #[] {},
      .obtain #[x] #[] #[] {},
      .witness #[x] #[x] true, .witness #[x] #[x] false, .define #[x] #[x], .sameCase P, .suppose P, .contradiction #[] {},
      .contradiction #[P] {}, .contradiction #[P, Q] {}, .contradiction #[P, Q] byName, .contrapose none, .contrapose (some P), .induct none false, .induct none true,
      .induct (some x) false, .induct (some x) true, .supposeFor x, .wlog P, .inductionCase false false, .inductionCase true false,
      .inductionCase false true, .inductionCase true true]
    let calculation (symbol : Expr → Expr → MetaM Expr) (ends : List Expr) : MetaM (Move Formula Reason) := do
      let mut links := #[]
      let reasons : List (Array Formula × Reason) := [(#[], {}), (#[P], {}), (#[], subset), (#[P, Q], ext), (#[P], byName)]
      for (a, b) in ends.zip (ends.drop 1), (facts, reason) in reasons do
        links := links.push { claim := ← Formula.of (← symbol a b), right := ← Formula.of b, facts, reason }
      return .calculate (← Formula.of ends.head!) links
    let sum (n : Nat) : MetaM Expr := mkAppM ``HAdd.hAdd #[x.expr, mkNatLit n]
    let numbers ← [1, 2, 3, 4, 5, 6].mapM sum
    moves := moves ++ #[← calculation mkEq numbers, ← calculation (mkAppM ``LE.le #[·, ·]) numbers,
      ← calculation (mkAppM ``LT.lt #[·, ·]) (numbers.take 3), ← calculation (fun P Q => return mkIff P Q) [P.expr, Q.expr, R.expr],
      ← calculation (mkAppM ``HasSubset.Subset #[·, ·]) [A, ← mkAppM ``Union.union #[A, A], A]]
    for facts in [#[], #[P], #[P, Q], #[P, Q, R], #[P, PorQ]] do
      for reason in [{}, subset, ext] do
        for closes in [true, false] do
          moves := moves.push (.claim #[xInA] facts reason .plain closes)
      moves := moves.push (.claim #[xInA] facts {} .similarly false)
    return moves ++ #[.claim #[P] #[] {} .known true, .claim #[P] #[Q] {} .known true,
      .claim #[P] #[] {} .inParticular true,
      .claim #[PimpQ] #[] {} .stated false, .claim #[PimpQ] #[] {} .conversely false, .claim #[P] #[] {} .next true, .claim #[R] #[] byName .plain true]

run_cmd liftTermElabM do
  let moves ← samples
  for move in moves do
    let said ← move.say
    if said.source.isEmpty then throwError "a move has no words"
    -- The document shows the source with these words and formulas.
    let written := String.join (said.written.toList.map TextPart.plain)
    unless written == said.source do throwError "the source is\n{said.source}\nbut its words are\n{written}"
    let read := (← readSentence said.source)
    -- A claim that is the whole sentence begins with a capital letter, as in "If P then Q."
    let read := if move matches .claim _ _ _ .stated _ then read.replace "claim If" "claim if" else read
    -- A claim that repeats what is known does not say how.
    let expected ← match move with
      | .claim claims _ r .known c | .claim claims _ r .inParticular c =>
        pure (Move.claim claims #[] r .plain c)
      | m => pure m
    -- Printing is monadic, so print first and then describe.
    -- Only `P ∨ Q` is said in words here: "P or Q".
    let table ← formulasOf expected |>.mapM fun f => return (f.expr, (← f.asClaim).source)
    -- An object is introduced with its kind.
    let kind? ← match expected with
      | .introduce #[.object x none] => x.kind?
      | _ => pure none
    let expected := kind?.elim (describe (fun f => (table.toList.lookup f.expr).getD "?") expected) ("introduce " ++ ·.one.source)
    if words read != words expected then
      throwError "'{said.source}' was written for\n  {expected}\nbut is read as\n  {read}"
  logInfo m!"{moves.size} moves read back"

end Distill.Tests.MovesRoundTrip
