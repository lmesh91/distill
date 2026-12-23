/-!
# The format of the corpus

A corpus file is plain text. It is made of blocks, separated by blank lines. `--` starts a comment.

    topic sets: Sets and their operations
    with (A B : Set α) (x : α)

starts a topic, and names the objects that its blocks talk about. A `with` line inside a block is
for that block only. There are three kinds of block. In each, `needs` says what Distill must be able
to do, so that failures can be grouped.

**Claims.** What the sentences should mean, in Lean, and then ways to say it.

    claim ∀ x ∈ A, x ∈ B
    needs quantifiers
    - Every element of A is an element of B.
    - For all x in A, x is in B.

**Steps.** The goal before, the goals that should be left, and sentences that go from one to the
other. `leaves` repeats what is new: the facts and objects that were added, and what is to be shown.

    step (h : x ∈ A ∩ B) ⊢ x ∈ A
    leaves (h' : x ∈ B) ⊢ x ∈ A
    needs claim
    - Note that x ∈ B.

A step that finishes the proof `leaves nothing`. A step with several `leaves` lines splits the goal.
A line `or` separates outcomes that are equally good, such as a fact that is given as a whole or in
parts.

**Proofs.** A theorem in Lean, how an author would state it, and how they would prove it. The proof
is checked against the statement in Lean, so that it is judged even if the statement is not read. If both
are read, they are also checked together, as the document that the author would write. The words of an
author can have another form than the theorem that the proof is about: "no integer is both even and odd"
begins with "there is no". Then `means` has the theorem that they state, in Lean.

    proof (A B : Set α) (h : A ⊆ B) : A ∩ B = A
    needs both inclusions
    says
      Let A and B be sets with A ⊆ B. Then A ∩ B = A.
    by
      We show both inclusions. ...
-/

namespace Survey

inductive Body where
  | claim (meaning : String) (sentences : Array String)
  | step (before : String) (outcomes : Array (Array String)) (sentences : Array String)
  | proof (theorem_ : String) (statement : String) (proof : Array String) (means? : Option String)

structure Block where
  topic : String
  line : Nat
  objects : String
  needs : Array String
  body : Body

private def words (s : String) : Array String :=
  (s.splitOn ",").toArray.map (·.trimAscii.toString) |>.filter (!·.isEmpty)

/-- The lines of one block, and the number of the first. -/
private def parseBlock (topic objects : String) (lines : Array (Nat × String)) : Except String Block := do
  let some (line, first) := lines[0]? | throw "empty block"
  let mut objects := objects
  let mut needs := #[]
  let mut outcomes : Array (Array String) := #[#[]]
  let mut sentences := #[]
  let mut statement := #[]
  let mut proof := #[]
  let mut part := ""
  let mut means? := none
  for (n, l) in lines.drop 1 do
    if l.startsWith "  " then
      if part == "says" then statement := statement.push l
      else if part == "by" then proof := proof.push l
      else throw s!"line {n}: an indented line belongs after `says` or `by`"
    else if l.startsWith "- " then sentences := sentences.push (l.drop 2).toString.trimAscii.toString
    else if l.startsWith "with " then objects := (l.drop 5).toString
    else if l.startsWith "needs " then needs := words (l.drop 6).toString
    else if l.startsWith "means " then means? := some (l.drop 6).toString
    else if l == "or" then outcomes := outcomes.push #[]
    else if l.startsWith "leaves " then
      outcomes := outcomes.modify (outcomes.size - 1) (·.push (l.drop 7).toString)
    else if l == "says" || l == "by" then part := l
    else throw s!"line {n}: cannot read `{l}`"
  if needs.isEmpty then throw s!"line {line}: a block has a `needs` line"
  let block : Block := { topic, line, objects, needs, body := .claim "" #[] }
  if first.startsWith "claim " then
    return { block with body := .claim (first.drop 6).toString sentences }
  if first.startsWith "step " then
    if outcomes.any (·.isEmpty) then throw s!"line {line}: a step has a `leaves` line"
    let goals := outcomes.map (·.filter (· != "nothing"))
    return { block with body := .step (first.drop 5).toString goals sentences }
  if first.startsWith "proof " then
    if proof.isEmpty then throw s!"line {line}: a proof has a `by` part"
    return { block with body := .proof (first.drop 6).toString ("\n".intercalate statement.toList) proof means? }
  throw s!"line {line}: a block starts with `claim`, `step` or `proof`"

/-- The blocks of a corpus file. -/
def parseCorpus (text : String) : Except String (Array Block) := do
  let mut blocks := #[]
  let mut topic := ""
  let mut objects := ""
  let mut current : Array (Nat × String) := #[]
  let mut number := 0
  for line in text.splitOn "\n" ++ [""] do
    number := number + 1
    let line := line.trimAsciiEnd.toString
    if line.startsWith "--" then continue
    unless line.isEmpty do current := current.push (number, line); continue
    let some (_, first) := current[0]? | continue
    if first.startsWith "topic " then
      topic := (((first.drop 6).toString.splitOn ":").headD "").trimAscii.toString
      objects := ""
      for (n, l) in current.drop 1 do
        if l.startsWith "with " then objects := (l.drop 5).toString
        else throw s!"line {n}: only `with` can follow `topic`"
    else blocks := blocks.push (← parseBlock topic objects current)
    current := #[]
  return blocks

end Survey
