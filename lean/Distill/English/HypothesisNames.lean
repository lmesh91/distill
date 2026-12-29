import Distill.English.GoalTracking

/-!
# Names for hypotheses

A hypothesis that is introduced in English is named after what it says: `x ∈ A ∩ B` is `hxAB`.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

def mkFreshHypName (base : String := "h") (avoid : Array Name := #[]) : MetaM Name := do
  let lctx ← getLCtx
  -- `have h1 : …` that comes later would hide what we call `h1`, and then nobody can mention it any more.
  let { namedInLean := named, .. } ← getAround
  let isTaken (nm : Name) : Bool := lctx.usesUserName nm || avoid.contains nm || named.contains nm
  if base != "h" && !isTaken (Name.mkSimple base) then return Name.mkSimple base
  let isTakenAt (i : Nat) : Bool := isTaken (Name.mkSimple s!"{base}{i}")
  -- A long proof has `h1`, `h2`, ... up to its length, so search for where the numbers stop.
  let mut low := if base == "h" then 1 else 2
  if !isTakenAt low then return Name.mkSimple s!"{base}{low}"
  let mut step := 1
  while isTakenAt (low + step) do
    low := low + step
    step := step * 2
  let mut high := low + step
  while low + 1 < high do
    let mid := (low + high) / 2
    if isTakenAt mid then low := mid else high := mid
  return Name.mkSimple s!"{base}{high}"

private partial def shortTag? (e : Expr) : MetaM (Option String) := do
  match e.consumeMData with
  | .fvar fv =>
    if let some ld := (← getLCtx).find? fv then
      let raw := ld.userName.eraseMacroScopes.toString
      if !raw.isEmpty && raw.length <= 3 && raw.toList.all Char.isAlphanum then return some raw
    return none
  | .const c _ =>
    let raw := c.eraseMacroScopes.toString
    if !raw.isEmpty && raw.length <= 2 && raw.toList.all Char.isAlphanum then return some raw
    return none
  | .app .. =>
    if let .const c _ := e.getAppFn.consumeMData then
      let args := e.getAppArgs
      if (c == ``Inter.inter || c == ``Union.union) && args.size >= 4 then
        if let (some a, some b) := (← shortTag? args[2]!, ← shortTag? args[3]!) then
          if (a ++ b).length <= 4 then return some (a ++ b)
    return none
  | _ => return none

/-- `n`, and `n2` for `n ^ 2` -/
private def nameOfObject? (e : Expr) : MetaM (Option String) := do
  if let some tag ← shortTag? e then return some tag
  let_expr HPow.hPow _ _ _ _ x n := e.consumeMData | return none
  let some tag ← shortTag? x | return none
  let_expr OfNat.ofNat _ n _ := n | return none
  let .lit (.natVal n) := n | return none
  return if n < 10 then some s!"{tag}{n}" else none

/-- `hn_even` for `Even n`, `hn2_not_odd` for `¬Odd (n ^ 2)`, `hn_eq` for `n = 2 * k` and `h_triple` for a word of the document about three numbers -/
private partial def nameOfProperty? (p : Expr) (isNegated := false) : MetaM (Option String) := do
  let p := p.consumeMData
  if p.isAppOfArity ``Not 1 && !isNegated then return ← nameOfProperty? p.appArg! true
  let no := if isNegated then "not_" else ""
  if let some (_, a, _) := p.eq? then
    return (← nameOfObject? a).map (s!"h{·}_{no}eq")
  let .const c _ := p.getAppFn | return none
  -- A word that the document or a library for authors defines. `<` and the like have none.
  let some entry := findByDecl? (← getEnv) c | return none
  if entry.kind.isTheorem then return none
  let some word := (entry.phrase.splitOn " ").getLast? | return none
  unless word.length > 2 && word.length ≤ 14 && word.toList.all Char.isAlpha do return none
  let info ← getFunInfo p.getAppFn p.getAppNumArgs
  let args := (p.getAppArgs.zip info.paramInfo).filterMap fun (a, i) => if i.isExplicit then some a else none
  match args with
  | #[a] => return (← nameOfObject? a).map (s!"h{·}_{no}{word}")
  | _ => return some s!"h_{no}{word}"

/-- Derive a readable hypothesis name from a proposition (e.g. `C ⊆ A` -> `hCA`, `x ∈ A` -> `hxA`),
avoiding collisions with local declarations and `avoid`. -/
def mkPropHypName (prop : Expr) (fallback : String := "h")
    (avoid : Array Name := #[]) : MetaM Name := do
  let p := (← instantiateMVars prop).consumeMData
  let derived? : Option String ←
    if let .const c _ := p.getAppFn.consumeMData then
      let args := p.getAppArgs
      if c == ``Membership.mem && args.size >= 5 then
        match ← shortTag? args[4]!, ← shortTag? args[3]! with
        | some xT, some sT => pure (some s!"h{xT}{sT}")
        | some xT, none => pure (some s!"h{xT}")
        | _, _ => pure none
      else if c == ``HasSubset.Subset && args.size >= 4 then
        match ← shortTag? args[2]!, ← shortTag? args[3]! with
        | some aT, some bT => pure (some s!"h{aT}{bT}")
        | _, _ => pure none
      else if c == ``Eq && args.size >= 3 then
        match ← shortTag? args[1]!, ← shortTag? args[2]! with
        | some aT, some bT => pure (some s!"h{aT}{bT}")
        | _, _ => pure none
      else if (c == ``And || c == ``Or) && args.size >= 2 then
        match ← shortTag? args[0]!, ← shortTag? args[1]! with
        | some pT, some qT => pure (some s!"h{pT}{qT}")
        | _, _ => pure none
      else pure none
    else pure none
  let derived? ← if derived?.isSome then pure derived? else nameOfProperty? p
  mkFreshHypName (derived?.getD fallback) avoid

end Distill.English
