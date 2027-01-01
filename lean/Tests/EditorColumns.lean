import Distill

/-!
# Every column is counted as an editor counts

JavaScript and the language server protocol count UTF-16 units, so `𝒜` and `🌻` are two columns wide. Lean's
`FileMap.toPosition` counts characters. Whatever leaves Lean has to select the text that it is about.
-/

namespace Distill.Tests.EditorColumns

open Lean Elab Command Distill Distill.Core

private def documents : List String := [
  "theorem aa (𝒜 : Nat) : 𝒜 = 𝒜 := by rfl -- keep",
  "/- 🌻 -/ theorem aa : True := trivial",
  "/- 🌻🌻 -/ theorem aa (𝔸 𝔹 : Prop) (𝒽 : 𝔸 ∧ 𝔹) : 𝔹 ∧ 𝔸 := by constructor; exact 𝒽.2; exact 𝒽.1 -- 🌻 one\ntheorem bb : 1 + 1 = 2 := rfl",
  "theorem aa (𝒜 : Nat) : 𝒜 = 𝒜 := rfl theorem bb (𝒜 ℬ : Nat) (h : 𝒜 = ℬ) : ℬ = 𝒜 := by exact h.symm",
  "example (𝒜 : Nat) : 𝒜 = 𝒜 := by /- 🌻 -/ cases 𝒜 with | zero => rfl | succ 𝓃 => rfl",
  "/-- 𝒜 word 🌻 -/ def 𝓅 (𝒳 : Nat) : Prop := 𝒳 = 𝒳 theorem cc (𝒴 : Nat) : 𝓅 𝒴 := rfl",
  "distill theorem dd\n  Let 𝒜 and 𝓑 be subsets of ℕ. Suppose that 𝒜 ⊆ 𝓑 and 𝒜 is a subset of 𝓑.\n  Then 𝒜 ⊆ 𝓑.\nproof\n  Therefore, 𝒜 ⊆ 𝓑."]

private def inspect (src : String) : CommandElabM DocumentInspection := do
  let src := s!"open Distill Distill.Set Distill.English\nnotation \"ℕ\" => Nat\n{src}"
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext src "columns.lean") {} cs
  inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages

private partial def spansOf (s : InteractiveStep) : List (String × RpcSpan) :=
  (if s.sourceMode == .lean then s.leanSpans.toList.map (s.tactic?.getD "", ·) else []) ++ s.children.toList.flatMap spansOf

run_cmd do
  let mut total := 0
  for doc in documents do
    let src := s!"open Distill Distill.Set Distill.English\nnotation \"ℕ\" => Nat\n{doc}"
    let fm := src.toFileMap
    let at_ (line char : Nat) := fm.lspPosToUtf8Pos { line, character := char }
    let text (l c l' c' : Nat) := String.Pos.Raw.extract src (at_ l c) (at_ l' c')
    let found ← inspect doc
    if found.declarations.isEmpty then throwError "nothing found in\n{doc}"
    for m in found.mathSpans do
      let there := text m.startLine m.startCol m.endLine m.endCol
      unless there.trimAscii.toString == m.raw do throwError "'{m.raw}' is said to be at '{there}' in\n{doc}"
    for w in found.wordSpans do
      let there := text w.line w.startCol w.line w.endCol
      unless there == w.raw do throwError "'{w.raw}' is said to be at '{there}' in\n{doc}"
    for t in found.semanticTokens do
      let there := text t.line t.startChar t.line (t.startChar + t.length)
      if there.contains ' ' || there.isEmpty || there.trimAscii.toString != there then throwError "a word is said to be '{there}' in\n{doc}"
    for d in found.declarations do
      if d.headerOrigin == .lean then
        let header := text d.span.startLine d.span.startChar d.span.endLine d.span.endChar
        unless ["/-- 𝒜 word 🌻 -/ def", "theorem", "example"].any (header.startsWith ·) do throwError "a theorem is said to be\n{header}\nin\n{doc}"
        if let some body := d.bodySpan? then
          let before := text d.headerSpan?.get!.startLine d.headerSpan?.get!.startChar body.startLine body.startChar
          unless ["by", ":=", "-/"].any (before.trimAscii.toString.endsWith ·) do throwError "a proof is said to come after\n{before}\nin\n{doc}"
      for p in d.comments do
        let rest := text p.line p.character (p.line + 1) 0
        unless ["--", "/-"].any (rest.startsWith ·) do throwError "a comment is said to be '{rest}' in\n{doc}"
      for p in d.stepStarts do
        let rest := text p.line p.character (p.line + 1) 0
        unless ["constructor", "exact", "rfl", "cases", "| ", "Therefore"].any (rest.startsWith ·) do throwError "a step is said to be '{rest}' in\n{doc}"
      -- The steps of a term that is a whole proof are in it, and have no places of their own.
      if d.isTermProof then continue
      for (tactic, s) in d.steps.toList.flatMap spansOf do
        let there := text s.startLine s.startChar s.endLine s.endChar
        unless tactic.isEmpty || there.startsWith (tactic.take 3).toString do throwError "'{tactic}' is said to be at '{there}' in\n{doc}"
    total := total + found.mathSpans.size + found.wordSpans.size + found.semanticTokens.size
  unless total > 40 do throwError "only {total} places were looked at"

-- Nothing that is sent to an editor uses the other way to count.
run_cmd do
  for dir in ["Distill/Informalize", "Distill/Translation"] do
    for file in ← (dir : System.FilePath).readDir do
      if ((← IO.FS.readFile file.path).splitOn "toPosition").length > 1 then
        throwError "{file.path} counts characters and not UTF-16 units. Use `editorPosition`"

end Distill.Tests.EditorColumns
