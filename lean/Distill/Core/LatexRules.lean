import Lean

/-!
# Notation that depends on what it is about

`2 * 2` is written `2 ⋅ 2`, and `2 * k` is `2k`. A definition can have several ways to be typeset:

    distill latex HMul.hMul "#1 #2"
    distill latex HMul.hMul "#1 \\cdot #2" when the right side starts with a digit

The last rule that fits is used, so an exception comes after the rule, and a file can overrule the
library. `#1` and `#2` are the last two explicit arguments, or `#1` the only one.

A term in parentheses is a pattern, and its variables are the slots:

    distill latex (Finset.sum (Finset.range n) f) "\\sum_{#x = 0}^{#n-1} #f"
    distill latex (Filter.Tendsto a Filter.atTop (nhds L)) "\\lim_{#x \\to \\infty} #a = #L"

`#x` is the variable of a function, and then `#f` is what the function gives for it. `#n-1` is one less
than `n`, so `m` if `n` is `m + 1`. A pattern comes before the rules above.
-/

namespace Distill.Core

open Lean Meta Elab Command

/-- When a rule applies. The sides are looked at as they are typeset. -/
inductive LatexCondition where
  | startsWithDigit (left : Bool)
  | startsWithWord (left : Bool)
  | endsWithDigit (left : Bool)
  | endsWithWord (left : Bool)
  | isQuotient (left : Bool)
  | areTheSame
  deriving Inhabited, Repr, BEq

structure LatexRule where
  declName : Name
  template : String
  /-- One of them has to hold, if there are any. -/
  conditions : Array LatexCondition := #[]
  deriving Inhabited

initialize latexRuleExt : SimpleScopedEnvExtension LatexRule (NameMap (Array LatexRule)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m r => m.insert r.declName ((m.find? r.declName).getD #[] |>.push r)
  }

private def words : List String := ["\\mathrm{", "\\operatorname{", "\\text{"]

/-- Whether the condition holds for sides that are typeset as `left` and `right`. -/
def LatexCondition.holds (c : LatexCondition) (left right : Expr × String) : Bool :=
  let side (isLeft : Bool) := if isLeft then left else right
  match c with
  | .startsWithDigit l => (side l).2.front.isDigit
  | .endsWithDigit l => (side l).2.back.isDigit
  | .startsWithWord l => words.any fun w => (side l).2.startsWith w
  | .endsWithWord l => words.any fun w =>
    -- Nothing comes after the braces of the last word.
    match ((side l).2.splitOn w).reverse with
    | last :: _ :: _ => last.endsWith "}" && (last.splitOn "}").length == 2
    | _ => false
  | .isQuotient l => [``HDiv.hDiv, ``Div.div, ``HMod.hMod, ``Mod.mod].any (side l).1.isAppOf
  | .areTheSame => left.2 == right.2

/-- How to typeset a definition with these arguments. -/
def latexRule? (env : Environment) (declName : Name) (left right : Expr × String) : Option LatexRule :=
  ((latexRuleExt.getState env).find? declName).bind fun rules =>
    rules.findRev? fun r => r.conditions.isEmpty || r.conditions.any (·.holds left right)

/-! ## Patterns -/

/-- How terms of a certain form are typeset. -/
structure LatexPattern where
  /-- The head of the pattern. -/
  key : Name
  /-- The pattern, as a function of its variables. -/
  value : Expr
  levelParams : List Name
  template : String
  deriving Inhabited

initialize latexPatternExt : SimpleScopedEnvExtension LatexPattern (NameMap (Array LatexPattern)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m p => m.insert p.key ((m.find? p.key).getD #[] |>.push p)
  }

/-- Whether `e` is what the pattern `p` says, up to the instances in it: `a / b` with the division of real
numbers fits a pattern about any field, if there is an instance that makes them one. -/
private def fits (p e : Expr) : MetaM Bool := do
  if !p.isApp || p.getAppFn.isMVar then return ← isDefEq p e
  let (args, args') := (p.getAppArgs, e.getAppArgs)
  if args.size != args'.size || !(← isDefEq p.getAppFn e.getAppFn) then return false
  let info := (← getFunInfoNArgs e.getAppFn args.size).paramInfo
  for a in args, a' in args', i in [0:args.size] do
    if (info[i]?.any (·.isInstImplicit)) then continue
    if !(← isDefEq a a') then return false
  return true

private def binderNames : Expr → List Name
  | .lam n _ b _ => n :: binderNames b
  | _ => []

/-- The pattern that `e` fits, with what its variables stand for. -/
def latexPattern? (e : Expr) : MetaM (Option (String × Array (Name × Expr))) := do
  let some c := e.getAppFn.constName? | return none
  let some patterns := (latexPatternExt.getState (← getEnv)).find? c | return none
  for p in patterns.reverse do
    let found? ← withoutModifyingState <| withNewMCtxDepth <| withReducibleAndInstances do
      let value := p.value.instantiateLevelParams p.levelParams (← p.levelParams.mapM fun _ => mkFreshLevelMVar)
      let (args, _, pattern) ← lambdaMetaTelescope value
      unless ← fits pattern e do return none
      let mut slots := #[]
      for a in args, name in binderNames p.value do
        let type ← instantiateMVars (← inferType a)
        if (← isClass? type).isSome then
          if !(← instantiateMVars a).getAppFn.isMVar then continue
          unless (← try synthInstance? type catch _ => pure none).isSome do return none
          continue
        let value ← instantiateMVars a
        if value.hasExprMVar then return none
        slots := slots.push (name, value)
      return some slots
    if let some slots := found? then return some (p.template, slots)
  return none

/-- A piece of a template. -/
inductive TemplatePart where
  | text (s : String)
  | slot (name : String) (oneLess : Bool)
  deriving Inhabited, BEq

/-- `"\\sum_{#x = 0}^{#n-1} #f"` in pieces. -/
def readTemplate (template : String) : Array TemplatePart := Id.run do
  let first :: rest := template.splitOn "#" | return #[]
  let mut parts := if first.isEmpty then #[] else #[TemplatePart.text first]
  for piece in rest do
    let name := (piece.takeWhile fun c => c.isAlphanum || isLetterLike c).toString
    let after := (piece.drop name.length).toString
    let oneLess := after.startsWith "-1"
    let after := if oneLess then (after.drop 2).toString else after
    parts := parts.push (.slot name oneLess)
    if !after.isEmpty then parts := parts.push (.text after)
  return parts

/-! ## The command -/

declare_syntax_cat latex_condition (behavior := both)
syntax latexSide := (&"the ")? (&"left" <|> &"right") &" side"
syntax (name := lcStarts) latexSide &" starts" &" with" &" a" (&" digit" <|> &" word") : latex_condition
syntax (name := lcEnds) latexSide &" ends" &" with" &" a" (&" digit" <|> &" word") : latex_condition
syntax (name := lcQuotient) latexSide &" is" &" a" &" quotient" : latex_condition
syntax (name := lcSame) &"both " &"sides " &"are " &"the " &"same" : latex_condition

/-- Say how a definition is typeset: `distill latex Nat.choose "\\binom{#1}{#2}"`. -/
syntax (name := latexCmd) (docComment)? "distill " &"latex " ident str (&" when " sepBy1(latex_condition, " or ", &" or "))? : command

@[command_elab latexCmd] def elabLatexCmd : CommandElab := fun stx => do
  let declName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[3])
  let some template := stx[4].isStrLit? | throwUnsupportedSyntax
  let word (s : Syntax) := ((s.reprint.getD "").trimAscii).toString
  let conditions ← stx[5][1].getSepArgs.mapM fun c => do
    let isLeft := word c[0][1] == "left"
    let isDigit := word c[4] == "digit"
    if c.isOfKind ``lcSame then return LatexCondition.areTheSame
    if c.isOfKind ``lcQuotient then return .isQuotient isLeft
    if c.isOfKind ``lcStarts then return if isDigit then .startsWithDigit isLeft else .startsWithWord isLeft
    return if isDigit then .endsWithDigit isLeft else .endsWithWord isLeft
  latexRuleExt.add { declName, template, conditions }

/-- Say how terms of a certain form are typeset: `distill latex (f ⁻¹' A) "#f^{-1}(#A)"`. -/
syntax (name := latexPatternCmd) (docComment)? "distill " &"latex " "(" term ")" str : command

private def named : List Name → Expr → Expr
  | n :: ns, .lam _ t b i => .lam n t (named ns b) i
  | _, e => e

@[command_elab latexPatternCmd] def elabLatexPatternCmd : CommandElab := fun stx => do
  let some template := stx[6].isStrLit? | throwUnsupportedSyntax
  let (value, levelParams) ← runTermElabM fun variables => Term.withoutErrToSorry <| Term.withAutoBoundImplicit do
    let body ← Term.elabTerm stx[4] none
    Term.synthesizeSyntheticMVars (postpone := .partial)
    let xs := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
    -- What the pattern leaves open, such as a type or its order, is a variable, too.
    modifyThe Term.State ({ · with pendingMVars := [] })
    let xs := variables ++ xs
    let mut holes : Array Expr := #[]
    for x in xs do
      let type := (← instantiateMVars (← inferType x)).replaceFVars (xs.extract 0 holes.size) holes
      holes := holes.push (← mkFreshExprMVar type)
    let result ← abstractMVars ((← instantiateMVars body).replaceFVars xs holes)
    -- They keep the names that the template uses.
    let names ← result.mvars.mapM fun m => do
      let some i := holes.idxOf? m | return `_open
      return (← xs[i]!.fvarId!.getUserName).eraseMacroScopes
    let value ← Term.levelMVarToParam (← instantiateMVars (named names.toList result.expr))
    return (value, (collectLevelParams {} value).params.toList)
  let some key := value.getLambdaBody.getAppFn.constName? | throwErrorAt stx[4] "this has to be a definition with arguments"
  let names := binderNames value
  for part in readTemplate template do
    if let .slot name _ := part then
      if name != "x" && !names.contains (.mkSimple name) then throwErrorAt stx[6] "'#{name}' is not in the pattern"
  latexPatternExt.add { key, value, levelParams, template }

end Distill.Core
