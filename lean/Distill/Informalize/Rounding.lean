import Distill.Informalize.Differences
import Distill.English.Understood

/-!
# Sentences with arithmetic that rounds

A linter that looks at what Lean understood of each English sentence, wherever the sentence is. `Extract` asks the
same question, so that a document with such a sentence is not verified before its author has said what is meant.
-/

namespace Distill.Informalize

open Lean Elab Distill.Core

/-- The sentences in a command, without the Lean and the other sentences under them. -/
private partial def sentencesOf (stx : Syntax) : Array Syntax :=
  English.statementOf stx ++ inProof stx
where inProof (stx : Syntax) : Array Syntax :=
  if stx.isOfKind `Distill.English.dtSentence then
    #[stx[0]] ++ (stx.getArgs.extract 1 stx.getNumArgs).flatMap inProof
  else match stx with
    | .node _ kind args =>
      -- A statement: "Let …", "Suppose …", "Then …"
      if kind.getPrefix == `Distill.English && ((kind.getString!.startsWith "ds") || kind.getString!.startsWith "dcl") then #[stx]
      else (if kind == choiceKind then args.extract 0 1 else args).flatMap inProof
    | _ => #[]

/-- The formulas in English of a command that say something else than a reader would think, each with why. If the
author has written a type, it is what the author wants. -/
def roundedIn (tree : InfoTree) : Array (Syntax × Rounded) := Id.run do
  let commands := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  let ranges := (commands.toArray.flatMap sentencesOf).filterMap (·.getRange? (canonicalOnly := true))
  if ranges.isEmpty then return #[]
  let isIn (r : Syntax.Range) := ranges.any fun s => s.start ≤ r.start && r.stop ≤ s.stop
  let terms := tree.collectNodesBottomUp fun ctx info _ acc => match info with
    | .ofTermInfo ti => Id.run do
      let some range := ti.stx.getRange? (canonicalOnly := true) | return acc
      if !isIn range then return acc
      -- What kind of numbers these are does not help if they are divided by 0.
      let isWritten := (ti.stx.find? (·.isOfKind ``Parser.Term.typeAscription)).isSome
      return ((rounded? (instantiateMVarsCore ctx.mctx ti.expr).1).filter (fun r => r.isByZero || !isWritten) |>.map
        fun r => (ti.stx, range, r)).toList ++ acc
    | _ => acc
  -- The smallest one is the calculation itself.
  let sorted := terms.toArray.qsort fun a b => (a.2.1.stop.byteIdx - a.2.1.start.byteIdx) < (b.2.1.stop.byteIdx - b.2.1.start.byteIdx)
  let mut found : Array (Syntax × Syntax.Range × Rounded) := #[]
  for (stx, range, r) in sorted do
    unless found.any fun (_, s, r') => r == r' && range.start ≤ s.start && s.stop ≤ range.stop do
      found := found.push (stx, range, r)
  return found.map fun (stx, _, r) => (stx, r)

/-- The same for formulas with variables: a difference or a quotient that may not be what a reader expects, and nothing here says that it is. -/
def unexpectedDifferencesIn (tree : InfoTree) : IO (Array (Syntax × Unexpected)) := do
  let commands := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  let ranges := (commands.toArray.flatMap sentencesOf).filterMap (·.getRange? (canonicalOnly := true))
  if ranges.isEmpty then return #[]
  let isIn (r s : Syntax.Range) := s.start ≤ r.start && r.stop ≤ s.stop
  let terms : Array (ContextInfo × TermInfo × Syntax.Range) := (tree.collectNodesBottomUp fun ctx info _ acc => match info with
    | .ofTermInfo ti => match ti.stx.getRange? (canonicalOnly := true) with
      | some r => if ranges.any (isIn r) then (ctx, ti, r) :: acc else acc
      | none => acc
    | _ => acc).toArray
  let mayRound (e : Expr) : Bool := (e.find? fun e => e.isAppOf ``HSub.hSub || e.isAppOf ``Int.toNat || (divisor? e).isSome).isSome
  -- What was read on trial can have parts that were given up, and nobody knows what those are.
  let isKnown (ctx : ContextInfo) (lctx : LocalContext) (e : Expr) : Bool :=
    let known (e : Expr) := !(e.hasMVar && (e.find? fun | .mvar m => !ctx.mctx.decls.contains m | _ => false).isSome)
    known e && lctx.decls.toArray.all fun d? => d?.all fun d => known (instantiateMVarsCore ctx.mctx d.type).1
  let terms := terms.map fun (ctx, ti, r) => (ctx, { ti with expr := (instantiateMVarsCore ctx.mctx ti.expr).1 }, r)
  let terms := terms.filter fun (ctx, ti, _) => isKnown ctx ti.lctx ti.expr
  let round := terms.filter fun (_, ti, _) => mayRound ti.expr
  let claims := (tree.collectNodesBottomUp fun ctx info _ acc => match info with
    | .ofCustomInfo { stx, value } => match value.get? English.ClaimRead, stx.getRange? (canonicalOnly := true) with
      | some c, some r => if ranges.any (isIn r) then (ctx, c.lctx, (instantiateMVarsCore ctx.mctx c.claim).1, stx, r) :: acc else acc
      | _, _ => acc
    | _ => acc).toArray.filter fun (ctx, lctx, e, _) => isKnown ctx lctx e
  -- A sentence is also read on trial, before what stands around it is known. What counts is where the most is known.
  let size (lctx : LocalContext) : Nat := lctx.foldl (init := 0) fun n _ => n + 1
  let most : Std.HashMap (Nat × Nat) Nat := claims.foldl (init := {}) fun most (_, lctx, _, _, r) =>
    let place := (r.start.byteIdx, r.stop.byteIdx)
    most.insert place (max (size lctx) (most.getD place 0))
  let claims := claims.filter fun (_, lctx, _, _, r) => some (size lctx) == most[(r.start.byteIdx, r.stop.byteIdx)]?
  -- What is in no claim, such as a value that gets a name
  let others := round.filterMap fun (ctx, ti, r) => if claims.any fun (_, _, _, _, s) => isIn r s then none else some (ctx, ti.lctx, ti.expr, ti.stx, r)
  let mut found := #[]
  for (ctx, lctx, e, stx, r) in claims.filter (fun (_, _, e, _, _) => mayRound e) ++ others do
    -- Only with everything that the sentence says around it
    if (claims ++ others).any fun (_, _, _, _, s) => isIn r s && r != s then continue
    let (lctx, e) := withKnownUniverses ctx.mctx lctx e
    -- A proof that Lean found for the claim, such as that `b` is positive in "congruent modulo b", can be a theorem that it made for that, and that is
    -- not in the environment yet where the claim was read. Which proof it is makes no difference.
    let e := e.replace fun part => match part.getAppFn with
      | .const c _ => if ctx.env.contains c then none else some (mkConst ``True.intro)
      | _ => none
    let here ← try ctx.runMetaM lctx (withCurrHeartbeats (unexpectedIn e)) catch _ => pure #[{ why := .unknown, whole := "", left := "", right := "" }]
    for u in here do
      -- The smallest piece of text that says it
      let mut place? : Option (Syntax × Syntax.Range) := none
      let mut isWritten := false
      for (ctx, ti, s) in round do
        unless isIn s r && (ti.expr.isAppOf ``HSub.hSub || ti.expr.isAppOf ``HPow.hPow || (divisor? ti.expr).isSome) do continue
        let (lctx, e) := withKnownUniverses ctx.mctx ti.lctx ti.expr
        let text ← try ctx.runMetaM lctx (withOptions (distill.onPaper.set · true) do return (← Meta.ppExpr e).pretty 1000 |>.replace "↑" "") catch _ => pure ""
        unless text == u.whole do continue
        if u.why != .byZero && (ti.stx.find? (·.isOfKind ``Parser.Term.typeAscription)).isSome then isWritten := true
        if place?.all fun (_, t) => s.stop.byteIdx - s.start.byteIdx < t.stop.byteIdx - t.start.byteIdx then place? := some (ti.stx, s)
      let place := (place?.map (·.1)).getD stx
      unless isWritten || found.any (fun (other, u') => u == u' && other.getRange? == place.getRange?) do found := found.push (place, u)
  return found

/-- The words in English, and the claims with a sign, that have the meaning of a library where the document defines the same word. -/
def twoMeaningsIn (tree : InfoTree) : Array (Syntax × String) := Id.run do
  let ask (mine theirs : Concept) : String :=
    s!"this document defines '{mine.wordsAndSlots}', and this is '{theirs.wordsAndSlots}' of a library, which can mean something else. Say it as the \
      document defines it. If it is about other objects, define it for those, too, or call it something else."
  let commands := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  let ranges := (commands.toArray.flatMap sentencesOf).filterMap (·.getRange? (canonicalOnly := true))
  let isSaid (stx : Syntax) := (stx.getRange? (canonicalOnly := true)).any fun r => ranges.any fun s => s.start ≤ r.start && r.stop ≤ s.stop
  let found := tree.collectNodesBottomUp fun ctx info _ acc => match info with
    | .ofCustomInfo { stx, value } => Id.run do
      unless isSaid stx do return acc
      if let some use := value.get? ConceptUse then
        if let some theirs := conceptById? ctx.env use.id then
          if let some mine := ownMeaning? ctx.env theirs then return (stx, ask mine theirs) :: acc
      if let some c := value.get? English.ClaimRead then
        for name in (instantiateMVarsCore ctx.mctx c.claim).1.getUsedConstants do
          for theirs in wordsOfSign ctx.env name do
            if let some mine := ownMeaning? ctx.env theirs then return (stx, ask mine theirs) :: acc
      return acc
    | _ => acc
  let mut out := #[]
  -- Each word is asked about once, where it is said first. A sentence is read as a whole and in parts, and a part says more about where that is.
  let start (stx : Syntax) := (stx.getRange?.map (·.start.byteIdx)).getD 0
  let length (stx : Syntax) := (stx.getRange?.map fun r => r.stop.byteIdx - r.start.byteIdx).getD 0
  for (stx, why) in found.toArray.qsort fun (a, _) (b, _) => start a < start b || (start a == start b && length a < length b) do
    unless out.any (·.2 == why) do out := out.push (stx, why)
  return out

/-- Why a command is not verified, although Lean accepts it: something in it may not say what Lean took it to say, or was not
used. The author has been told where. -/
def doubtIn? (tree : InfoTree) : IO (Option String) := do
  if let some (_, r) := (roundedIn tree)[0]? then return some r.warning
  if let some (_, u) := (← unexpectedDifferencesIn tree)[0]? then return some u.warning
  if let some (_, why) := (twoMeaningsIn tree)[0]? then return some why
  let isWarned := tree.foldInfo (init := false) fun _ info found => found || match info with
    | .ofCustomInfo { value, .. } => (value.get? CitationWarning).isSome
    | _ => false
  return if isWarned then some "there is a question about something that it says" else none

/-- Tells the author. -/
def roundingLinter : Linter where
  name := `distill.rounding
  run := fun _ => do
    for tree in (← get).infoState.trees do
      for (stx, r) in roundedIn tree do logWarningAt stx r.warning
      for (stx, u) in ← unexpectedDifferencesIn tree do logWarningAt stx u.warning
      for (stx, why) in twoMeaningsIn tree do logWarningAt stx why

initialize addLinter roundingLinter

end Distill.Informalize
