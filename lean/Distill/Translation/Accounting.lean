import Distill.Core.Document
import Distill.English.Syntax
import Distill.Informalize.Rounding

/-!
# What a document asks Lean to accept

A document is verified if everything in it is. What Distill shows is not the place to look: it leaves out what
Lean generates, and what it cannot explain. Here everything is counted, from what Lean itself keeps:

- **Declarations** are the constants that a command adds to the environment, whatever they are called and
  whoever may see them. That includes private theorems, instances, and what a tactic or an attribute adds.
- **Examples** leave nothing in the environment. Lean records the body of every declaration that it elaborates,
  and this is where the proof of an example is.

Each of them is followed to the axioms that it depends on, `sorry` among them. No message is read and no name
is compared. Where Lean's data does not say what became of something, it counts as unchecked: a command that
declares without a trace, an example without a body, a constant that is not there, a check that was turned
off, a document that is not finished.
-/

open Lean Elab Distill.Core

namespace Distill

/-! ## Commands -/

/-- An example of a command: the constants that it uses, or why they are not known. -/
private structure ExampleFacts where
  uses : Except String (Array Name)
  /-- Constants that Lean made for the example alone, with those that they use. -/
  own : Array (Name × Array Name)

/-- What a command adds, before it is known what that depends on. It holds for as long as Lean keeps the state
of the command. -/
structure CommandFacts where
  hasErrors : Bool
  /-- See `Informalize.doubtIn?`. -/
  doubt? : Option String := none
  line : Nat
  /-- The constants that are new in the environment, with those that they use. -/
  added : Array (Name × Array Name)
  private examples : Array ExampleFacts
  /-- What is wrong whatever the constants depend on. -/
  unknown : Array Unchecked
  /-- It has an instance without a name, or something else that nobody named. -/
  hasUnnamed : Bool := false

private def usesOf (info : ConstantInfo) : Array Name :=
  let inValue := (info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
  let parts := match info with
    | .inductInfo i => i.ctors.toArray ++ i.all.toArray
    | .ctorInfo c => #[c.induct]
    | _ => #[]
  info.type.getUsedConstants ++ inValue ++ parts

private def isExampleSyntax (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Command.declaration && stx[1].isOfKind ``Parser.Command.example

/-- The name that a declaration gives, unless it is an instance without one. -/
private def nameIn? (stx : Syntax) : Option Name := do
  guard (stx.isOfKind ``Parser.Command.declaration)
  let part ← stx[1].getArgs.find? fun a => a.isOfKind ``Parser.Command.declId || a.getKind == nullKind &&
    a[0].isOfKind ``Parser.Command.declId
  let part := if part.isOfKind nullKind then part[0] else part
  return part[0].getId.eraseMacroScopes

/-- What the information about one command says. -/
private structure Seen where
  examples : Array ExampleFacts := #[]
  /-- Declarations that are not examples, with the names that they give. -/
  declared : Array (Option Name) := #[]
  skipsKernel : Bool := false

/-- The part of an example that has been gone through. -/
private structure ExampleSoFar where
  bodies : Nat := 0
  uses : Array Name := #[]
  missing : Bool := false
  /-- Where it was elaborated. The inner ones have what Lean made for it. -/
  envs : Array Environment := #[]
  /-- There is an example in it, which stands for it: `example` for `distill example`. -/
  hasInner : Bool := false

private partial def go (ctx? : Option ContextInfo) (tree : InfoTree) (inBody : Bool) :
    StateM (Seen × Option ExampleSoFar) Unit := do
  match tree with
  | .hole _ => pure ()
  | .context c t =>
    if let .commandCtx info := c then
      if debug.skipKernelTC.get info.options then modify fun (s, e) => ({ s with skipsKernel := true }, e)
      modify fun (s, e?) => (s, e?.map fun e => { e with envs := e.envs.push info.env })
    go (c.mergeIntoOuter? ctx?) t inBody
  | .node info children =>
    if let .ofCommandInfo ci := info then
      if isExampleSyntax ci.stx || ci.stx.isOfKind ``Distill.English.distillExampleCmd then
        let (_, outer?) ← get
        modify fun (s, _) => (s, some {})
        for child in children do go ctx? child false
        let (seen, some e) ← get | return
        let facts : ExampleFacts :=
          if e.bodies == 0 then { uses := .error "Lean did not keep its proof", own := #[] }
          else if e.missing then { uses := .error "a part of it is missing", own := #[] }
          else { uses := .ok e.uses, own := ownConstants e }
        set (if e.hasInner then seen else { seen with examples := seen.examples.push facts },
          outer?.map ({ · with hasInner := true }))
        return
      if ci.stx.isOfKind ``Parser.Command.declaration then
        modify fun (s, e) => ({ s with declared := s.declared.push (nameIn? ci.stx) }, e)
    let isBody := (Term.getBodyInfo? info).isSome
    if let (_, some e) ← get then
      let add (used : Array Name) (e : ExampleSoFar) := { e with uses := e.uses ++ used }
      if let some body := Term.getBodyInfo? info then
        let e := { e with bodies := e.bodies + 1 }
        let e := match body.value? with
          | some value => { add value.getUsedConstants e with missing := e.missing || value.hasExprMVar }
          | none => { e with missing := true }
        modify fun (s, _) => (s, some e)
      else if !inBody then
        -- What an example claims is not in its body.
        if let .ofTermInfo ti := info then
          -- The name of the example, which it does not use.
          if !ti.isBinder then
            let (type, _) := match ctx? with
              | some ctx => instantiateMVarsCore ctx.mctx ti.expr
              | none => (ti.expr, {})
            modify fun (s, _) => (s, some (add type.getUsedConstants e))
    for child in children do go ctx? child (inBody || isBody)
where
  /-- What the example uses that is only in its own environment. -/
  ownConstants (e : ExampleSoFar) : Array (Name × Array Name) := Id.run do
    let isOwn (n : Name) := e.envs.all fun env => (env.getModuleIdxFor? n).isNone
    let mut out := #[]
    let mut todo := e.uses.filter isOwn
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some info := e.envs.findSome? (·.find? n) | continue
      let uses := usesOf info
      out := out.push (n, uses)
      todo := todo ++ uses.filter isOwn
    return out

/-- The constants of this document in `env`. -/
private def localConstants (env : Environment) : Array Name :=
  env.constants.foldStage2 (fun names name _ => names.push name) #[]

/-- What `state` has that is not in `known`. `line` is the first line of the command. -/
def CommandFacts.of (state : Command.State) (stx : Syntax) (line : Nat) (hasErrors : Bool)
    (added : Array Name) (doubt? : Option String) : CommandFacts := Id.run do
  let env := state.env
  let trees := state.infoState.substituteLazy.get.trees
  let (_, (seen, _)) := (trees.forM (go none · false)).run ({}, none)
  let unknown (what reason : String) : Unchecked := { what, line, status := .unverified, reason }
  let mut wrong := #[]
  let options := (state.scopes.head?.map (·.opts)).getD {}
  if seen.skipsKernel || debug.skipKernelTC.get options then
    wrong := wrong.push (unknown "this command" "Lean's kernel was told not to check it")
  if stx.isOfKind ``Parser.Command.exit then
    wrong := wrong.push (unknown "everything after #exit" "Lean does not read it")
  -- An error says itself that something is missing.
  unless hasErrors do
    for name? in seen.declared do
      let isThere := match name? with
        | some name =>
          let name := name.replacePrefix `_root_ .anonymous
          -- A macro gives its names a mark of their own.
          added.any fun n => name.isSuffixOf (privateToUserName n).eraseMacroScopes
        | none => !added.isEmpty
      unless isThere do
        wrong := wrong.push (unknown ((name?.map (s!"{·}")).getD "a declaration") "Lean did not add it")
  let added := added.filterMap fun n => return (n, usesOf (← env.constants.find? n))
  return { line, hasErrors, doubt?, added, examples := seen.examples, unknown := wrong, hasUnnamed := seen.declared.contains none }

/-! ## The whole document -/

/-- What is wrong with a constant because of what it uses. -/
private structure Taint where
  hasSorry : Bool := false
  axioms : NameSet := {}
  missing : NameSet := {}

private def Taint.isEmpty (t : Taint) : Bool := !t.hasSorry && t.axioms.isEmpty && t.missing.isEmpty

private def Taint.join (a b : Taint) : Taint :=
  { hasSorry := a.hasSorry || b.hasSorry, axioms := b.axioms.foldl (·.insert ·) a.axioms
    missing := b.missing.foldl (·.insert ·) a.missing }

private def Taint.size (t : Taint) : Nat :=
  (if t.hasSorry then 1 else 0) + t.axioms.size + t.missing.size

/-- Imported constants that depend on nothing but the three axioms. It stays true for as long as the imports are
the same. -/
abbrev SoundImports := Std.HashSet Name

/-- What an imported constant depends on. `sound` gets everything that is found to be sound on the way. -/
private def taintOfImported (env : Environment) (name : Name) (sound : SoundImports) :
    Taint × SoundImports := Id.run do
  let mut seen := sound
  let mut new := #[name]
  let mut todo := #[name]
  let mut taint : Taint := {}
  seen := seen.insert name
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if n == ``sorryAx then
      taint := { taint with hasSorry := true }
      continue
    let some info := env.constants.find? n | taint := { taint with missing := taint.missing.insert n }; continue
    if info matches .axiomInfo _ then
      if !isAllowedAxiom n then taint := { taint with axioms := taint.axioms.insert n }
    for used in usesOf info do
      unless seen.contains used do
        seen := seen.insert used
        new := new.push used
        todo := todo.push used
  return if taint.isEmpty then (taint, seen) else (taint, sound)

/-- The name that the author gave. -/
private def userName (n : Name) : Name := (privateToUserName n).eraseMacroScopes

private def kindOf (env : Environment) (n : Name) : String := match env.constants.find? n with
  | some (.thmInfo _) => "theorem"
  | some (.axiomInfo _) => "axiom"
  | some (.inductInfo _) => "type"
  | some (.defnInfo _) => if Meta.isInstanceCore env n then "instance" else "definition"
  | _ => "constant"

/-- Follow everything in `commands` to what it depends on. `env` is the environment at the end. Returns how many
things there are to check, and those that are not. -/
private def countObligations (commands : Array CommandFacts) (env : Environment)
    (sound : SoundImports) : (Nat × Array Unchecked) × SoundImports := Id.run do
  let mut sound := sound
  let mut taints : Std.HashMap Name Taint := {}
  let mut users : Std.HashMap Name (Array Name) := {}
  let mut todo := #[]
  let own := commands.flatMap fun c => c.added ++ c.examples.flatMap (·.own)
  let isOwn : Std.HashSet Name := own.foldl (·.insert ·.1) {}
  -- What each constant uses itself.
  for (n, uses) in own do
    let mut taint : Taint := {}
    if let some (.axiomInfo _) := env.constants.find? n then
      if !isAllowedAxiom n then taint := { taint with axioms := taint.axioms.insert n }
    for used in uses do
      if isOwn.contains used then users := users.alter used fun us? => some ((us?.getD #[]).push n)
      else unless sound.contains used do
        let (t, sound') := taintOfImported env used sound
        sound := sound'
        taint := taint.join t
    unless taint.isEmpty do
      taints := taints.insert n (taint.join (taints.getD n {}))
      todo := todo.push n
  -- What uses it has the same problems.
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    let taint := taints.getD n {}
    for user in users.getD n #[] do
      let old := taints.getD user {}
      let new := old.join taint
      if new.size > old.size then
        taints := taints.insert user new
        todo := todo.push user
  let problem (what : String) (line : Nat) (t : Taint) : Unchecked :=
    let names (ns : NameSet) := ", ".intercalate (ns.toList.map (toString <| userName ·))
    let (status, reason) :=
      if !t.missing.isEmpty then (.unverified, s!"it uses {names t.missing}, which Lean does not have")
      else if !t.axioms.isEmpty then (.unverified, s!"it depends on the axiom {names t.axioms}")
      else (.partial_, "it depends on sorry")
    { what, line, status, reason }
  let mut obligations := 0
  let mut unchecked := #[]
  for c in commands do
    unchecked := unchecked ++ c.unknown
    -- A reader knows the declaration, and not the parts that Lean made for it. All of them count.
    let names := c.added.map (·.1)
    let isPart (n : Name) := names.any fun d => d != n && d.isPrefixOf n
    obligations := obligations + (names.filter (!isPart ·)).size + c.examples.size
    let bad := names.filter taints.contains
    let shown := bad.filter fun n => !(names.any fun d => d != n && d.isPrefixOf n && taints.contains d)
    for n in shown do
      let kind := kindOf env n
      let what := if kind == "instance" && c.hasUnnamed then "an instance" else s!"{kind} {userName n}"
      unchecked := unchecked.push (problem what c.line (taints.getD n {}))
    for n in names do
      -- The kernel does not ask whether `unsafe def x : False := x` ends.
      if let some info := env.constants.find? n then
        if info.isUnsafe && !n.isInternalDetail && !taints.contains n then
          unchecked := unchecked.push
            { what := s!"{userName n}", line := c.line, status := .unverified, reason := "it is unsafe" }
    for e in c.examples do
      match e.uses with
      | .error reason => unchecked := unchecked.push { what := "an example", line := c.line, status := .unverified, reason }
      | .ok uses =>
        let mut taint : Taint := {}
        for used in uses do
          if isOwn.contains used then taint := taint.join (taints.getD used {})
          else unless sound.contains used do
            let (t, sound') := taintOfImported env used sound
            sound := sound'
            taint := taint.join t
        unless taint.isEmpty do unchecked := unchecked.push (problem "an example" c.line taint)
  return ((obligations, unchecked), sound)

/-- The commands in which Lean reports an error. -/
private def errorsIn (commands : Array CommandFacts) : Array Unchecked :=
  commands.filter (·.hasErrors) |>.map fun c =>
    { what := "this command", line := c.line, status := .unverified, reason := "Lean reports an error in it" }

/-- The commands whose author has been asked something. -/
private def doubtsIn (commands : Array CommandFacts) : Array Unchecked :=
  commands.filterMap fun c => c.doubt?.map fun reason =>
    { what := "this command", line := c.line, status := .partial_, reason }

/-- The account of `commands`. -/
def Accounting.compute (commands : Array CommandFacts) (env : Environment) (isFinished : Bool)
    (sound : SoundImports) : Accounting × SoundImports :=
  let ((obligations, unchecked), sound) := countObligations commands env sound
  (.of isFinished obligations (errorsIn commands ++ doubtsIn commands ++ unchecked), sound)

/-- A document in which Lean reports an error is never verified, and neither is one with an open question to its author, or
one that has not been read to the end. -/
theorem Accounting.compute_verified {commands : Array CommandFacts} {env : Environment} {isFinished : Bool}
    {sound : SoundImports} (h : (compute commands env isFinished sound).1.isVerified = true) :
    isFinished = true ∧ ∀ c ∈ commands, c.hasErrors = false ∧ c.doubt? = none := by
  simp [compute, Accounting.of, errorsIn, doubtsIn] at h
  exact ⟨h.1.1, fun c hc => ⟨h.2.1 c hc, h.2.2.1 c hc⟩⟩

/-- What is known about the commands of one version of a document. -/
structure DocumentFacts where
  commands : Array CommandFacts := #[]
  sound : SoundImports := {}
  deriving Inhabited

/-- A command, as Lean left it. -/
structure CommandToCount where
  state : Command.State
  stx : Syntax
  line : Nat
  hasErrors : Bool

/-- Count `commands`. The first `same` of them are those that `base` begins with. -/
def DocumentFacts.update (base : DocumentFacts) (same : Nat) (commands : Array CommandToCount) : IO DocumentFacts := do
  let kept := (base.commands.take same).zipWith (fun facts c => { facts with line := c.line }) commands
  let some last := commands.back? | return { base with commands := #[] }
  let known : Std.HashSet Name := kept.foldl (init := {}) fun all c => c.added.foldl (·.insert ·.1) all
  let mut added : Array (Array Name) := .replicate commands.size #[]
  for name in localConstants last.state.env do
    if known.contains name then continue
    -- The first command that has it is the one that added it.
    let mut low := kept.size
    let mut high := commands.size - 1
    while low < high do
      let mid := (low + high) / 2
      if (commands[mid]?.any (·.state.env.constants.contains name)) then high := mid else low := mid + 1
    added := added.modify low (·.push name)
  let new ← (commands.zip added).extract kept.size commands.size |>.mapM fun (c, added) => do
    let doubt? ← c.state.infoState.substituteLazy.get.trees.toList.findSomeM? Informalize.doubtIn?
    return CommandFacts.of c.state c.stx c.line c.hasErrors added doubt?
  return { base with commands := kept ++ new }

/-- The account of a document that these are all the commands of. -/
def DocumentFacts.account (facts : DocumentFacts) (last? : Option CommandToCount) (isFinished : Bool) :
    Accounting × DocumentFacts :=
  match last? with
  | none => ({}, facts)
  | some last =>
    let isFinished := isFinished && Parser.isTerminalCommand last.stx
    let (accounting, sound) := Accounting.compute facts.commands last.state.env isFinished facts.sound
    (accounting, { facts with sound })

end Distill
