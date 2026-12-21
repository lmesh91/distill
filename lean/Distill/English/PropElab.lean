import Lean
import Distill.Core.Registry
import Distill.English.Syntax

/-!
# Distill English Proposition Elaboration

Single source of truth for translating `distill_prop` surface syntax into Lean `term` syntax
and `Prop` expressions, shared by both `Statement.lean` (theorem statements) and `Tactics.lean`
(proof steps).
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Unwrap a parser `choice` node, preferring `prefer?` when present. -/
def unwrapChoice (s : Syntax) (prefer? : Option SyntaxNodeKind := none) : Syntax :=
  if s.isOfKind choiceKind && s.getNumArgs > 0 then
    match prefer? with
    | some k => (s.getArgs.find? (·.isOfKind k)).getD s[0]
    | none => s[0]
  else s

/-- Extract all variable `Ident`s from a `distill_var_list` node. -/
partial def extractVarList (stx : Syntax) : Array Ident :=
  let s := unwrapChoice stx
  if s.isOfKind ``dvlSingle then #[⟨s[0]⟩]
  else if s.isOfKind ``dvlMore then #[⟨s[0]⟩] ++ extractVarList s[2]
  else #[]

/-- Extract the flat list of `Syntax` terms from a `distill_fact_list` node. -/
partial def extractFactList (stx : Syntax) : Array Syntax :=
  let s := unwrapChoice stx
  if s.isOfKind ``dflSingle then #[s[0]]
  else if s.isOfKind ``dflCons then #[s[0]] ++ extractFactList s[3]
  else #[]

/-- Extract the space-joined phrase string from a null-node of `distill_phrase_word` /
`distill_title_word` children. -/
def phraseNodeToString (wordsNode : Syntax) : String :=
  let words := wordsNode.getArgs.toList.map fun w =>
    (w.reprint.getD "").trimAscii.toString
  String.intercalate " " words

/-- Collect unbound atomic identifiers in `stx` (neither in `bound`, local context, nor global env)
for auto-generalizing `if x ∈ C, x ∈ A ∩ B` into `∀ x, x ∈ C → x ∈ A ∩ B`. -/
private partial def collectUnboundIdents (stx : Syntax) (bound : Array Name := #[]) :
    TermElabM (Array Name) := do
  let lctx ← getLCtx
  let env ← getEnv
  let rec go (s : Syntax) (acc : Array Name) : Array Name :=
    match s with
    | .ident _ _ val _ =>
      let nm := val.eraseMacroScopes
      if nm.isAnonymous || nm.isInternal || bound.contains nm || acc.contains nm ||
         lctx.usesUserName nm || env.contains nm then acc
      else if nm.isAtomic then acc.push nm else acc
    | .node _ _ args => args.foldl (init := acc) fun a c => go c a
    | _ => acc
  let mut found : Array Name := #[]
  for nm in go stx #[] do
    let resolved ← try pure !(← resolveGlobalName nm).isEmpty catch _ => pure false
    if !resolved && !found.contains nm then found := found.push nm
  return found

/-- Resolve a typed universal quantifier noun (e.g. `set` → `Set α`) from the active phrase
registry, reusing an ambient carrier type variable when elaborating inside a tactic proof. -/
private def resolveTypedForallType (typeWord : String) (inTactic : Bool) :
    TermElabM (Option (TSyntax `term)) := do
  let env ← getEnv
  let some entry := findByPhrase? env typeWord | return none
  let cId := mkIdent entry.declName
  let needsArg :=
    match env.find? entry.declName with
    | some info => info.type.isForall
    | none => false
  if !needsArg then return some cId
  if inTactic then
    for ldecl in (← getLCtx) do
      if !ldecl.isImplementationDetail then
        let ty ← instantiateMVars ldecl.type
        if ty.isSort && !ty.isProp then
          let αId := mkIdent ldecl.userName
          return some (← `($cId $αId))
  return some (← `($cId _))

private def isExProp (s : Syntax) : Bool :=
  let u := unwrapChoice s
  u.isOfKind ``dpExists || u.isOfKind ``dpExistsIn || u.isOfKind ``dpExistsBelongs

private partial def syntaxHasIdent (s : Syntax) (nm : Name) : Bool :=
  let tgt := nm.eraseMacroScopes
  match s with
  | .ident _ _ val _ =>
    let v := val.eraseMacroScopes
    v == tgt || v.getRoot == tgt
  | .node _ _ args => args.any (syntaxHasIdent · tgt)
  | _ => false

/-- Translate a `distill_prop` syntax node into a Lean `term` syntax.
When `autoGeneralize := true` (in proof steps), unbound variables in `if P, Q` / `P implies Q` /
`P whenever Q` are wrapped in `∀`. -/
partial def distillPropToTerm (p : Syntax) (bound : Array Name := #[])
    (autoGeneralize : Bool := true) : TermElabM (TSyntax `term) := do
  let p := unwrapChoice p
  let wrapGen (body : TSyntax `term) : TermElabM (TSyntax `term) := do
    if !autoGeneralize then return body
    let unbound ← collectUnboundIdents body bound
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  -- Close an existential's scope before a conjoined existential that does not mention `xNm`,
  -- so "there exists x such that P x and there exists y such that Q y" becomes `(∃ x, P x) ∧ (∃ y, Q y)`.
  let rec splitBeforeExists (xNm : Name) (s : Syntax) (b : Array Name) :
      TermElabM (TSyntax `term × Option (TSyntax `term)) := do
    let u := unwrapChoice s
    if u.isOfKind ``dpAnd then
      if isExProp u[4] && !syntaxHasIdent u[4] xNm then
        return (⟨u[0]⟩, some (← distillPropToTerm u[4] b autoGeneralize))
      let (mid, tail?) ← splitBeforeExists xNm u[4] b
      if tail?.isSome then
        let lhs : TSyntax `term := ⟨u[0]⟩
        return (← `($lhs ∧ $mid), tail?)
    return (← distillPropToTerm s (b.push xNm) autoGeneralize, none)
  if p.isOfKind ``dpIf then
    let lhs ← distillPropToTerm p[1] bound autoGeneralize
    let rhs ← distillPropToTerm p[3] bound autoGeneralize
    wrapGen (← `($lhs → $rhs))
  else if p.isOfKind ``dpForEveryTyped then
    let typeWord := (p[3].reprint.getD "").trimAscii.toString
    let vars := extractVarList p[4]
    let newBound := vars.foldl (init := bound) fun b v => b.push v.getId
    let body ← distillPropToTerm p[6] newBound autoGeneralize
    let tyTerm? ← resolveTypedForallType typeWord autoGeneralize
    vars.reverse.foldlM (init := body) fun acc v =>
      match tyTerm? with
      | some tyT => `(∀ ($v:ident : $tyT), $acc)
      | none => `(∀ $v:ident, $acc)
  else if p.isOfKind ``dpForEvery then
    let vars := extractVarList p[2]
    let newBound := vars.foldl (init := bound) fun b v => b.push v.getId
    let body ← distillPropToTerm p[4] newBound autoGeneralize
    vars.reverse.foldlM (init := body) fun acc v => `(∀ $v:ident, $acc)
  else if p.isOfKind ``dpExists then
    let xId : Ident := ⟨p[4]⟩
    let (body, tail?) ← splitBeforeExists xId.getId p[7] bound
    match tail? with
    | some t => `((∃ $xId:ident, $body) ∧ $t)
    | none => `(∃ $xId:ident, $body)
  else if p.isOfKind ``dpExistsIn then
    let xId : Ident := ⟨p[4]⟩
    let sT : TSyntax `term := ⟨p[6]⟩
    if p[7].getNumArgs >= 3 then
      let (body, tail?) ← splitBeforeExists xId.getId p[7][2] bound
      match tail? with
      | some t => `((∃ $xId:ident, $xId ∈ $sT ∧ $body) ∧ $t)
      | none => `(∃ $xId:ident, $xId ∈ $sT ∧ $body)
    else `(∃ $xId:ident, $xId ∈ $sT)
  else if p.isOfKind ``dpExistsBelongs then
    let sT : TSyntax `term := ⟨p[6]⟩
    let xId := mkIdent `x
    `(∃ $xId:ident, $xId ∈ $sT)
  else if p.isOfKind ``dpImplies then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhs ← distillPropToTerm p[2] bound autoGeneralize
    wrapGen (← `($lhs → $rhs))
  else if p.isOfKind ``dpWhenever then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhs ← distillPropToTerm p[2] bound autoGeneralize
    wrapGen (← `($rhs → $lhs))
  else if p.isOfKind ``dpAnd then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhs ← distillPropToTerm p[4] bound autoGeneralize
    `($lhs ∧ $rhs)
  else if p.isOfKind ``dpOr then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhs ← distillPropToTerm p[4] bound autoGeneralize
    `($lhs ∨ $rhs)
  else if p.isOfKind ``dpBothAnd then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhs ← distillPropToTerm p[4] bound autoGeneralize
    `($lhs ∧ $rhs)
  else if p.isOfKind ``dpBelongs then
    let xT : TSyntax `term := ⟨p[0]⟩
    let sT : TSyntax `term := ⟨p[3]⟩
    `($xT ∈ $sT)
  else if p.isOfKind ``dpNotBelongs then
    let xT : TSyntax `term := ⟨p[0]⟩
    let sT : TSyntax `term := ⟨p[5]⟩
    `($xT ∉ $sT)
  else if p.isOfKind ``dpAndChain then
    let a : TSyntax `term := ⟨p[0]⟩
    let b : TSyntax `term := ⟨p[2]⟩
    let c ← distillPropToTerm p[5] bound autoGeneralize
    `($a ∧ $b ∧ $c)
  else if p.isOfKind ``dpTerm then
    return ⟨p[0]⟩
  else
    throwErrorAt p "unsupported Distill proposition syntax ({p.getKind})"

/-- Elaborate a `distill_prop` syntax node into a `Prop` `Expr` in the current tactic context. -/
def elabDistillProp (stx : Syntax) : TacticM Expr := withMainContext do
  let termStx ← distillPropToTerm stx
  let prop ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
  instantiateMVars prop

end Distill.English
