import Lean

/-!
# Notation that depends on what it is about

`2 * 2` is written `2 ⋅ 2`, and `2 * k` is `2k`. A definition can have several ways to be typeset:

    distill latex HMul.hMul "#1 #2"
    distill latex HMul.hMul "#1 \\cdot #2" when the right side starts with a digit

The last rule that fits is used, so an exception comes after the rule, and a file can overrule the
library. `#1` and `#2` are the last two explicit arguments, or `#1` the only one.
-/

namespace Distill.Core

open Lean Elab Command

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

end Distill.Core
