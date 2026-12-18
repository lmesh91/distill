import Lean
import Distill.Definitions.Sets
import Distill.English.Notation
import Distill.English.Errors

/-!
# Distill.English.Tactics

Controlled English tactic syntax for Lean 4 (in the style of Verbose Lean, Waterproof, and
Naproche/ForTheL), elaborated directly into kernel-checked Lean 4 proofs inside `by` blocks.

## Core Grammar
- **Introductions**: `Let x`, `Let x : T`, `Let x ∈ S`, `Let x ∈ S as h`, `Fix x`, `Fix x : T`
- **Assumptions**: `Assume h : P`, `Assume P`, `Suppose h : P`, `Suppose P`,
  `Suppose for contradiction h : P`, `Suppose for contradiction P`
- **Claims & Facts**: `We claim h : P by J`, `We claim P by J`, `We claim h : P`, `We claim P`,
  `We have h : P by J`, `We have P by J`, `We have h : P`, `We have P`,
  `Since J, we have h : P`, `Since J, we have P`
- **Conclusions**: `Therefore P`, `Therefore P by J`, `We conclude P`, `We conclude P by J`,
  `Hence P`, `Hence P by J`, `Since J, we conclude P`, `By J`
- **Structure & Splitting**: `By extensionality`, `By extensionality x`,
  `We prove both directions`, `We show both inclusions`, `We split the conjunction`,
  `We prove the left side`, `We prove the right side`, `By reflexivity`
- **Case Analysis**: `By cases on h`, `By cases on P`, `Case h : P => ...`, `Case P => ...`
- **Existentials**: `Obtain x with h : P from s`, `Obtain x with h from s`,
  `Choose x such that P from s`, `Witness t`
- **Definitions & Contradiction**: `Unfolding d`, `By definition`, `Contradiction`,
  `This contradicts h`
-/

namespace Distill.English

open Lean Meta Elab Tactic

/-! ## Helper Theorems -/

/-- Element-level set extensionality: `A = B` follows from `∀ x, x ∈ A ↔ x ∈ B`. -/
theorem set_ext_iff {α : Type u} {A B : Distill.Set α}
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  Distill.Set.ext (fun x hx => (h x).mp hx) (fun x hx => (h x).mpr hx)

/-! ## Justification Syntax Category -/

/-- Syntax category for English proof justifications (`assumption`, `definition`, `reflexivity`,
`extensionality`, or a comma-separated list of terms/hypotheses/lemmas). -/
declare_syntax_cat englishJust

syntax (name := justAssumption) "assumption" : englishJust
syntax (name := justTerms) sepBy1(term, ",") : englishJust

/-! ## Bounded Kernel-Checked Justification Solver -/

/-- Standard set-theory definitions unfolded by `By definition` and during proof search. -/
private def setDefNames : Array Name := #[
  ``Distill.Set.Subset,
  ``Distill.Set.Union,
  ``Distill.Set.Intersection,
  ``Distill.English.setDiff,
  ``Distill.English.setEmpty,
  ``Membership.mem,
  ``HasSubset.Subset,
  ``Union.union,
  ``Inter.inter,
  ``EmptyCollection.emptyCollection
]

/-- Checks whether `ty` is already present (up to defEq) in the local context of `mvarId`. -/
private def hasHypOfType (ty : Expr) : MetaM Bool := do
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      if ← isDefEq ldecl.type ty then
        return true
  return false

/-- Checks if `e` is `Distill.Set α` for some `α`. -/
private def isDistillSetType (e : Expr) : MetaM Bool := do
  let e ← whnf e
  return e.isAppOf ``Distill.Set

/-- Tries to prove `mvarId` directly via `rfl`, `assumption`, `contradiction`, or exact `hints`. -/
private def tryDirectClose (mvarId : MVarId) (hints : Array Expr) : MetaM Bool := do
  -- 1. Reflexivity
  let s ← saveState
  try
    mvarId.refl
    return true
  catch _ =>
    restoreState s
  -- 2. Exact match with any hint
  let target ← mvarId.getType
  for h in hints do
    let s ← saveState
    try
      let hTy ← inferType h
      if ← isDefEq hTy target then
        mvarId.assign h
        return true
    catch _ =>
      pure ()
    restoreState s
  -- 3. Local assumption (defEq-aware)
  let s ← saveState
  try
    if ← mvarId.assumptionCore then
      return true
  catch _ =>
    pure ()
  restoreState s
  -- 4. Contradiction (False hyp, P / ¬P pair, etc.)
  let s ← saveState
  try
    mvarId.contradiction
    return true
  catch _ =>
    restoreState s
  return false

/-- Bounded intuitionistic + set-theory tableau solver in `MetaM`.
Every proof step assigns the real `MVarId` and is verified by Lean's kernel.
`depth` bounds recursion (default 6); `classicalBudget` bounds uses of `Classical.byContradiction`. -/
private partial def solveGoalBounded (mvarId : MVarId) (hints : Array Expr)
    (depth : Nat) (classicalBudget : Nat) : MetaM Bool :=
  mvarId.withContext do
    if ← mvarId.isAssigned then
      return true
    if ← tryDirectClose mvarId hints then
      return true
    if depth == 0 then
      return false

    let target ← mvarId.getType
    let targetWhnf ← whnf target

    -- 1. Trivial `True` target
    if targetWhnf.isConstOf ``True then
      mvarId.assign (mkConst ``True.intro)
      return true

    -- 2. Explicit hints via `apply` (handles lemmas / subset / implication hypotheses given by user)
    for h in hints do
      let s ← saveState
      try
        let subgoals ← mvarId.apply h
        if ← solveAll subgoals hints (depth - 1) classicalBudget then
          return true
      catch _ =>
        pure ()
      restoreState s

    -- 3. Target-directed introduction & splitting
    -- 3a. Universal / implication / negation / subset (`∀ x, ...`)
    if targetWhnf.isForall then
      let s ← saveState
      try
        let (_, mvarId') ← mvarId.intro1
        if ← solveGoalBounded mvarId' hints (depth - 1) classicalBudget then
          return true
      catch _ =>
        pure ()
      restoreState s

    -- 3b. Conjunction `P ∧ Q`
    if targetWhnf.isAppOfArity ``And 2 then
      let s ← saveState
      try
        let subgoals ← mvarId.apply (mkConst ``And.intro)
        if ← solveAll subgoals hints (depth - 1) classicalBudget then
          return true
      catch _ =>
        pure ()
      restoreState s

    -- 3c. Biconditional `P ↔ Q`
    if targetWhnf.isAppOfArity ``Iff 2 then
      let s ← saveState
      try
        let subgoals ← mvarId.apply (mkConst ``Iff.intro)
        if ← solveAll subgoals hints (depth - 1) classicalBudget then
          return true
      catch _ =>
        pure ()
      restoreState s

    -- 3d. Set equality `A = B` on `Distill.Set`
    if let some (ty, _, _) := targetWhnf.eq? then
      if ← isDistillSetType ty then
        let s ← saveState
        try
          let subgoals ← mvarId.apply (← mkConstWithFreshMVarLevels ``Distill.Set.ext)
          if ← solveAll subgoals hints (depth - 1) classicalBudget then
            return true
        catch _ =>
          pure ()
        restoreState s

    -- 4. Hypothesis decomposition (False, And, Iff, Exists, Or)
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail then
        continue
      let hExpr := mkFVar ldecl.fvarId
      let hTyWhnf ← whnf ldecl.type

      -- 4a. `False` hypothesis (including `x ∈ ∅`)
      if hTyWhnf.isConstOf ``False then
        let s ← saveState
        try
          let subgoals ← mvarId.apply (mkApp2 (mkConst ``False.elim [← getLevel target]) target hExpr)
          if subgoals.isEmpty then
            return true
        catch _ =>
          pure ()
        restoreState s

      -- 4b. Conjunction hypothesis `P ∧ Q` (including `x ∈ A ∩ B`, `x ∈ A ∖ B`)
      if hTyWhnf.isAppOfArity ``And 2 then
        let p := hTyWhnf.getArg! 0
        let q := hTyWhnf.getArg! 1
        let hasP ← hasHypOfType p
        let hasQ ← hasHypOfType q
        if !hasP || !hasQ then
          let s ← saveState
          try
            let mut cur := mvarId
            if !hasP then
              let (_, cur') ← (← cur.assert (ldecl.userName.appendAfter "_l") p
                (mkApp3 (mkConst ``And.left) p q hExpr)).intro1
              cur := cur'
            if !hasQ then
              let (_, cur') ← (← cur.assert (ldecl.userName.appendAfter "_r") q
                (mkApp3 (mkConst ``And.right) p q hExpr)).intro1
              cur := cur'
            if ← solveGoalBounded cur hints (depth - 1) classicalBudget then
              return true
          catch _ =>
            pure ()
          restoreState s

      -- 4c. Biconditional hypothesis `P ↔ Q`
      if hTyWhnf.isAppOfArity ``Iff 2 then
        let p := hTyWhnf.getArg! 0
        let q := hTyWhnf.getArg! 1
        let pq := mkForall `_ .default p q
        let qp := mkForall `_ .default q p
        let hasPQ ← hasHypOfType pq
        let hasQP ← hasHypOfType qp
        if !hasPQ || !hasQP then
          let s ← saveState
          try
            let mut cur := mvarId
            if !hasPQ then
              let (_, cur') ← (← cur.assert (ldecl.userName.appendAfter "_mp") pq
                (mkApp3 (mkConst ``Iff.mp) p q hExpr)).intro1
              cur := cur'
            if !hasQP then
              let (_, cur') ← (← cur.assert (ldecl.userName.appendAfter "_mpr") qp
                (mkApp3 (mkConst ``Iff.mpr) p q hExpr)).intro1
              cur := cur'
            if ← solveGoalBounded cur hints (depth - 1) classicalBudget then
              return true
          catch _ =>
            pure ()
          restoreState s

      -- 4d. Existential hypothesis `∃ x, P x`
      if hTyWhnf.isAppOfArity ``Exists 2 then
        let s ← saveState
        try
          let subgoals ← mvarId.apply (← mkAppOptM ``Exists.elim #[none, none, some target, hExpr])
          if let [g] := subgoals then
            let (_, g) ← g.intro1
            let (_, g) ← g.intro1
            if ← solveGoalBounded g hints (depth - 1) classicalBudget then
              return true
        catch _ =>
          pure ()
        restoreState s

      -- 4e. Disjunction hypothesis `P ∨ Q` (including `x ∈ A ∪ B`)
      if hTyWhnf.isAppOfArity ``Or 2 then
        let s ← saveState
        try
          let subgoals ← mvarId.apply (← mkAppOptM ``Or.elim #[none, none, some target, hExpr])
          if let [g1, g2] := subgoals then
            let g1 ← try g1.clear ldecl.fvarId catch _ => pure g1
            let g2 ← try g2.clear ldecl.fvarId catch _ => pure g2
            let (_, g1) ← g1.intro1
            let (_, g2) ← g2.intro1
            if ← solveAll [g1, g2] hints (depth - 1) classicalBudget then
              return true
        catch _ =>
          pure ()
        restoreState s

    -- 5. Disjunction target `P ∨ Q` (try left, then right)
    if targetWhnf.isAppOfArity ``Or 2 then
      for ctor in [``Or.inl, ``Or.inr] do
        let s ← saveState
        try
          let subgoals ← mvarId.apply (mkConst ctor)
          if ← solveAll subgoals hints (depth - 1) classicalBudget then
            return true
        catch _ =>
          pure ()
        restoreState s

    -- 6. Backward chaining through local implication / universal / negation hypotheses
    for ldecl in lctx do
      if ldecl.isImplementationDetail then
        continue
      let hTyWhnf ← whnf ldecl.type
      if hTyWhnf.isForall then
        let s ← saveState
        try
          let subgoals ← mvarId.apply (mkFVar ldecl.fvarId)
          if subgoals.length ≤ 3 then
            if ← solveAll subgoals hints (depth - 1) classicalBudget then
              return true
        catch _ =>
          pure ()
        restoreState s

    -- 7. Negation-driven contradiction (`h : ¬ P` when `P` is provable)
    if !targetWhnf.isConstOf ``False && depth ≥ 2 then
      for ldecl in lctx do
        if ldecl.isImplementationDetail then
          continue
        let hTyWhnf ← whnf ldecl.type
        if let .forallE _ dom body _ := hTyWhnf then
          if !body.hasLooseBVars && body.isConstOf ``False then
            let s ← saveState
            try
              let pGoal ← mkFreshExprMVar dom
              if ← solveGoalBounded pGoal.mvarId! hints (depth - 2) 0 then
                let falseProof := mkApp (mkFVar ldecl.fvarId) pGoal
                let fullProof := mkApp2 (mkConst ``False.elim [← getLevel target]) target falseProof
                mvarId.assign fullProof
                return true
            catch _ =>
              pure ()
            restoreState s

    -- 8. Bounded classical fallback (`Classical.byContradiction`) for classical laws like De Morgan
    if classicalBudget > 0 && depth ≥ 2 && !targetWhnf.isConstOf ``False then
      let s ← saveState
      try
        let subgoals ← mvarId.apply (mkConst ``Classical.byContradiction)
        if let [g] := subgoals then
          let (_, g') ← g.intro1
          if ← solveGoalBounded g' hints (depth - 1) (classicalBudget - 1) then
            return true
      catch _ =>
        pure ()
      restoreState s

    return false
where
  solveAll (goals : List MVarId) (hints : Array Expr) (depth : Nat)
      (classicalBudget : Nat) : MetaM Bool := do
    for g in goals do
      if !(← solveGoalBounded g hints depth classicalBudget) then
        return false
    return true

/-- Checks whether a justification syntax is a single bare identifier matching `name`. -/
private def isSingleJustIdent (just : TSyntax `englishJust) (name : Name) : Bool :=
  match just with
  | `(englishJust| $ts:term,*) =>
    match ts.getElems with
    | #[t] => t.raw.isIdent && t.raw.getId == name
    | _ => false
  | _ => false

/-- Evaluates an optional `englishJust` to close the current main goal.
Throws a structured `[distill:justification]` error if the goal cannot be proved. -/
def evalJustification (just? : Option (TSyntax `englishJust)) : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    match just? with
    | none =>
      if ← solveGoalBounded mvarId #[] 6 2 then
        replaceMainGoal []
      else
        throwDistillError "justification"
          s!"Could not verify `{← ppExpr (← mvarId.getType)}` from the current assumptions."
    | some just =>
      match just with
      | `(englishJust| assumption) =>
        if ← tryDirectClose mvarId #[] then
          replaceMainGoal []
        else
          throwDistillError "justification"
            s!"`{← ppExpr (← mvarId.getType)}` is not among the current assumptions."
      | `(englishJust| $ts:term,*) =>
        if isSingleJustIdent just `reflexivity then
          try
            mvarId.refl
            replaceMainGoal []
          catch _ =>
            throwDistillError "justification"
              s!"`{← ppExpr (← mvarId.getType)}` does not hold by reflexivity."
        else if isSingleJustIdent just `definition then
          if ← solveGoalBounded mvarId #[] 4 0 then
            replaceMainGoal []
          else
            throwDistillError "justification"
              s!"`{← ppExpr (← mvarId.getType)}` does not follow immediately by definition."
        else
          let mut hints : Array Expr := #[]
          for t in ts.getElems do
            let e ← elabTerm t none
            hints := hints.push e
          if ← solveGoalBounded mvarId hints 6 2 then
            replaceMainGoal []
          else
            throwDistillError "justification"
              s!"Could not verify `{← ppExpr (← mvarId.getType)}` using the given justification."
      | _ =>
        throwDistillError "justification" "Unsupported justification form."

/-! ## Unfolding Helper -/

/-- Unfolds a list of definition names in the current goal and all local hypotheses. -/
private def unfoldNamesInGoalAndHyps (names : Array Name) : TacticM Unit := do
  let mut mvarId ← getMainGoal
  for declName in names do
    -- Unfold in goal target
    let target ← mvarId.getType
    let target' ← try unfold target declName catch _ => pure { expr := target }
    if target'.expr != target then
      mvarId ← mvarId.replaceTargetDefEq target'.expr
    -- Unfold in local hypotheses
    let fvarIds ← mvarId.withContext do
      let mut ids : Array FVarId := #[]
      for ldecl in ← getLCtx do
        if !ldecl.isImplementationDetail then
          ids := ids.push ldecl.fvarId
      return ids
    for fvarId in fvarIds do
      let ty ← mvarId.withContext do fvarId.getType
      let ty' ← mvarId.withContext do try unfold ty declName catch _ => pure { expr := ty }
      if ty'.expr != ty then
        mvarId ← mvarId.replaceLocalDeclDefEq fvarId ty'.expr
  replaceMainGoal [mvarId]

/-! ## Tactic Syntax Declarations -/

-- 1. Introductions
syntax (name := engLet) "Let " ident (" : " term)? : tactic
syntax (name := engLetMem) "Let " ident " ∈ " term (" as " ident)? : tactic
syntax (name := engFix) "Fix " ident (" : " term)? : tactic

-- 2. Assumptions
syntax (name := engAssume) ("Assume " <|> "Suppose ") (atomic(ident " : "))? term : tactic
syntax (name := engSupposeContra)
  "Suppose " "for " &"contradiction " (atomic(ident " : "))? term : tactic

-- 3. Claims / Intermediate Facts
syntax (name := engWeClaim)
  "We " &"claim " (atomic(ident " : "))? term (" by " englishJust)? : tactic
syntax (name := engWeHave)
  "We " &"have " (atomic(ident " : "))? term (" by " englishJust)? : tactic
syntax (name := engSinceHave)
  "Since " (atomic(term ", "))+ "we " &"have " (atomic(ident " : "))? term : tactic

-- 4. Conclusions
syntax (name := engConclude)
  ("Therefore " <|> ("We " &"conclude ") <|> "Hence ") term (" by " englishJust)? : tactic
syntax (name := engSinceConclude)
  "Since " (atomic(term ", "))+ "we " &"conclude " term : tactic
syntax (name := engByJust) "By " englishJust : tactic

-- 5. Structure / Splitting
syntax (name := engBothDirs) "We " &"prove " &"both " &"directions" : tactic
syntax (name := engBothIncl) "We " &"show " &"both " &"inclusions" : tactic
syntax (name := engSplitConj) "We " &"split " &"the " &"conjunction" : tactic
syntax (name := engLeft) "We " &"prove " &"the " &"left " &"side" : tactic
syntax (name := engRight) "We " &"prove " &"the " &"right " &"side" : tactic

-- 6. Case Analysis
syntax (name := engByCases) "By " "cases " &"on " term : tactic
syntax (name := engCase) "Case " (atomic(ident " : "))? term " => " tacticSeq : tactic

-- 7. Existentials
syntax (name := engObtain)
  "Obtain " ident " with " ident (" : " term)? " from " term : tactic
syntax (name := engChoose)
  "Choose " ident &"such " &"that " term " from " term : tactic
syntax (name := engWitness) "Witness " term : tactic

-- 8. Definitions & Contradiction
syntax (name := engUnfolding) "Unfolding " ident,+ : tactic
syntax (name := engContradiction) "Contradiction" : tactic
syntax (name := engThisContradicts) "This " &"contradicts " term : tactic

/-! ## Tactic Elaborators -/

/-- Shared implementation for `Let x (: T)?` and `Fix x (: T)?`. -/
private def elabIntroVar (x : Ident) (tyOpt : Option (TSyntax `term)) : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let targetWhnf ← whnf (← mvarId.getType)
    match targetWhnf with
    | .forallE _ dom _ _ =>
      if let some tyStx := tyOpt then
        let expectedTy ← elabTerm tyStx none
        unless ← isDefEq dom expectedTy do
          throwDistillError "intro"
            s!"Expected variable of type `{← ppExpr dom}`, not `{← ppExpr expectedTy}`."
      let (_, mvarId') ← mvarId.intro x.getId
      replaceMainGoal [mvarId']
    | _ =>
      throwDistillError "intro"
        s!"The goal `{← ppExpr (← mvarId.getType)}` does not introduce a variable `{x.getId}`."

@[tactic engLet]
def elabEngLet : Tactic := fun stx => do
  match stx with
  | `(tactic| Let $x:ident $[: $ty]?) => elabIntroVar x ty
  | _ => throwUnsupportedSyntax

@[tactic engFix]
def elabEngFix : Tactic := fun stx => do
  match stx with
  | `(tactic| Fix $x:ident $[: $ty]?) => elabIntroVar x ty
  | _ => throwUnsupportedSyntax

@[tactic engLetMem]
def elabEngLetMem : Tactic := fun stx => do
  match stx with
  | `(tactic| Let $x:ident ∈ $s:term $[as $h?]?) =>
    let mvarId ← getMainGoal
    mvarId.withContext do
      let targetWhnf ← whnf (← mvarId.getType)
      unless targetWhnf.isForall do
        throwDistillError "intro"
          s!"The goal `{← ppExpr (← mvarId.getType)}` does not introduce an element `{x.getId}`."
      let (xFVar, mvarId1) ← mvarId.intro x.getId
      mvarId1.withContext do
        let target1Whnf ← whnf (← mvarId1.getType)
        match target1Whnf with
        | .forallE _ dom _ _ =>
          let setExpr ← elabTerm s none
          let expectedMem ← mkAppM ``Membership.mem #[setExpr, mkFVar xFVar]
          unless ← isDefEq dom expectedMem do
            throwDistillError "assumption"
              s!"Expected membership `{← ppExpr dom}`, not `{← ppExpr expectedMem}`."
          let hypName := match h? with
            | some h => h.getId
            | none => Name.mkSimple s!"h{x.getId}"
          let (_, mvarId2) ← mvarId1.intro hypName
          replaceMainGoal [mvarId2]
        | _ =>
          throwDistillError "assumption"
            s!"After introducing `{x.getId}`, the goal `{← ppExpr (← mvarId1.getType)}` does not expect a membership assumption."
  | _ => throwUnsupportedSyntax

@[tactic engAssume]
def elabEngAssume : Tactic := fun stx => do
  match stx with
  | `(tactic| Assume $[$h? :]? $p:term)
  | `(tactic| Suppose $[$h? :]? $p:term) =>
    let mvarId ← getMainGoal
    mvarId.withContext do
      let targetWhnf ← whnf (← mvarId.getType)
      match targetWhnf with
      | .forallE _ dom _ _ =>
        let pExpr ← elabTerm p (some (mkSort Level.zero))
        unless ← isDefEq dom pExpr do
          throwDistillError "assumption"
            s!"The goal expects assumption `{← ppExpr dom}`, not `{← ppExpr pExpr}`."
        let hypName := match h? with
          | some h => h.getId
          | none => `h
        let (_, mvarId') ← mvarId.intro hypName
        replaceMainGoal [mvarId']
      | _ =>
        throwDistillError "assumption"
          s!"The goal `{← ppExpr (← mvarId.getType)}` is not an implication or negation."
  | _ => throwUnsupportedSyntax

@[tactic engSupposeContra]
def elabEngSupposeContra : Tactic := fun stx => do
  match stx with
  | `(tactic| Suppose for contradiction $[$h? :]? $p:term) =>
    let mvarId ← getMainGoal
    mvarId.withContext do
      let pExpr ← elabTerm p (some (mkSort Level.zero))
      let hypName := match h? with
        | some h => h.getId
        | none => `hcontra
      let target ← mvarId.getType
      let targetWhnf ← whnf target
      -- Case 1: Goal is directly `¬ P` (i.e. `P → False`)
      match targetWhnf with
      | .forallE _ dom body _ =>
        if !body.hasLooseBVars && body.isConstOf ``False then
          if ← isDefEq dom pExpr then
            let (_, mvarId') ← mvarId.intro hypName
            replaceMainGoal [mvarId']
            return
      | _ => pure ()
      -- Case 2: Classical proof by contradiction (`Classical.byContradiction`)
      let negTarget ← mkAppM ``Not #[target]
      if ← isDefEq negTarget pExpr then
        let subgoals ← mvarId.apply (mkConst ``Classical.byContradiction)
        match subgoals with
        | [g] =>
          let (_, g') ← g.intro hypName
          replaceMainGoal [g']
        | _ =>
          throwDistillError "assumption" "Could not start classical proof by contradiction."
      else
        throwDistillError "assumption"
          s!"To prove `{← ppExpr target}` by contradiction, assume `{← ppExpr negTarget}`, not `{← ppExpr pExpr}`."
  | _ => throwUnsupportedSyntax

/-- Shared implementation for `We claim` / `We have` / `Since ..., we have`. -/
private def elabFactStep (h? : Option Ident) (p : TSyntax `term)
    (just? : Option (TSyntax `englishJust)) (openSubgoalIfNoJust : Bool) : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let pExpr ← elabTerm p (some (mkSort Level.zero))
    let hypName := match h? with
      | some h => h.getId
      | none => `h
    if openSubgoalIfNoJust && just?.isNone then
      let claimGoal ← mkFreshExprMVar pExpr (userName := hypName)
      let mvarId' ← mvarId.assert hypName pExpr claimGoal
      let (_, contGoal) ← mvarId'.intro hypName
      replaceMainGoal [claimGoal.mvarId!, contGoal]
    else
      let claimGoal ← mkFreshExprMVar pExpr (userName := hypName)
      let savedGoals ← getGoals
      setGoals [claimGoal.mvarId!]
      evalJustification just?
      let remaining ← getGoals
      unless remaining.isEmpty do
        throwDistillError "justification"
          s!"Justification left unsolved subgoals while proving `{← ppExpr pExpr}`."
      setGoals savedGoals
      let mvarId' ← mvarId.assert hypName pExpr claimGoal
      let (_, contGoal) ← mvarId'.intro hypName
      replaceMainGoal [contGoal]

@[tactic engWeClaim]
def elabEngWeClaim : Tactic := fun stx => do
  match stx with
  | `(tactic| We claim $[$h? :]? $p:term $[by $just?]?) =>
    elabFactStep h? p just? (openSubgoalIfNoJust := true)
  | _ => throwUnsupportedSyntax

@[tactic engWeHave]
def elabEngWeHave : Tactic := fun stx => do
  match stx with
  | `(tactic| We have $[$h? :]? $p:term $[by $just?]?) =>
    elabFactStep h? p just? (openSubgoalIfNoJust := false)
  | _ => throwUnsupportedSyntax

@[tactic engSinceHave]
def elabEngSinceHave : Tactic := fun stx => do
  match stx with
  | `(tactic| Since $[$ts:term, ]* we have $[$h? :]? $p:term) =>
    let just ← `(englishJust| $[$ts:term],*)
    elabFactStep h? p (some just) (openSubgoalIfNoJust := false)
  | _ => throwUnsupportedSyntax

/-- Shared implementation for `Therefore` / `We conclude` / `Hence` / `Since ..., we conclude`. -/
private def elabConcludeStep (p : TSyntax `term)
    (just? : Option (TSyntax `englishJust)) : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let pExpr ← elabTerm p (some (mkSort Level.zero))
    let target ← mvarId.getType
    unless ← isDefEq target pExpr do
      throwDistillError "conclusion"
        s!"Stated conclusion `{← ppExpr pExpr}` does not match the current goal `{← ppExpr target}`."
    evalJustification just?

@[tactic engConclude]
def elabEngConclude : Tactic := fun stx => do
  match stx with
  | `(tactic| Therefore $p:term $[by $just?]?)
  | `(tactic| We conclude $p:term $[by $just?]?)
  | `(tactic| Hence $p:term $[by $just?]?) =>
    elabConcludeStep p just?
  | _ => throwUnsupportedSyntax

@[tactic engSinceConclude]
def elabEngSinceConclude : Tactic := fun stx => do
  match stx with
  | `(tactic| Since $[$ts:term, ]* we conclude $p:term) =>
    let just ← `(englishJust| $[$ts:term],*)
    elabConcludeStep p (some just)
  | _ => throwUnsupportedSyntax

/-- Applies set extensionality (`Distill.Set.ext` or `set_ext_iff` + `intro x`) or `funext`. -/
private def applyExtensionality (varOpt : Option Name) : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let targetWhnf ← whnf (← mvarId.getType)
    match targetWhnf.eq? with
    | some (ty, _, _) =>
      if ← isDistillSetType ty then
        match varOpt with
        | none =>
          let subgoals ← mvarId.apply (← mkConstWithFreshMVarLevels ``Distill.Set.ext)
          replaceMainGoal subgoals
        | some xName =>
          let subgoals ← mvarId.apply (← mkConstWithFreshMVarLevels ``Distill.English.set_ext_iff)
          match subgoals with
          | [g] =>
            let (_, g') ← g.intro xName
            replaceMainGoal [g']
          | _ => replaceMainGoal subgoals
      else
        let subgoals ← mvarId.apply (← mkConstWithFreshMVarLevels ``funext)
        match varOpt, subgoals with
        | some xName, [g] =>
          let (_, g') ← g.intro xName
          replaceMainGoal [g']
        | _, _ => replaceMainGoal subgoals
    | none =>
      throwDistillError "justification"
        s!"Extensionality applies to an equality goal, not `{← ppExpr (← mvarId.getType)}`."

@[tactic engByJust]
def elabEngByJust : Tactic := fun stx => do
  match stx with
  | `(tactic| By $just:englishJust) =>
    -- Dispatch `By extensionality`, `By extensionality x`, `By definition`, `By reflexivity`, `By J`
    if isSingleJustIdent just `extensionality then
      applyExtensionality none
    else if isSingleJustIdent just `definition then
      unfoldNamesInGoalAndHyps setDefNames
    else
      -- Check `By extensionality x` (parsed as function application `extensionality x`)
      let extVar? : Option Name := match just with
        | `(englishJust| $ts:term,*) =>
          match ts.getElems with
          | #[t] =>
            match t with
            | `($fn:ident $arg:ident) =>
              if fn.getId == `extensionality then some arg.getId else none
            | _ => none
          | _ => none
        | _ => none
      match extVar? with
      | some xName => applyExtensionality (some xName)
      | none => evalJustification (some just)
  | _ => throwUnsupportedSyntax

@[tactic engBothDirs]
def elabEngBothDirs : Tactic := fun _ => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let targetWhnf ← whnf (← mvarId.getType)
    if targetWhnf.isAppOfArity ``Iff 2 then
      replaceMainGoal (← mvarId.apply (mkConst ``Iff.intro))
    else if targetWhnf.isAppOfArity ``And 2 then
      replaceMainGoal (← mvarId.apply (mkConst ``And.intro))
    else if let some (ty, _, _) := targetWhnf.eq? then
      if ← isDistillSetType ty then
        replaceMainGoal (← mvarId.apply (← mkConstWithFreshMVarLevels ``Distill.Set.ext))
      else
        throwDistillError "justification" "The current goal does not have two directions to prove."
    else
      throwDistillError "justification"
        s!"The goal `{← ppExpr (← mvarId.getType)}` does not have two directions to prove."

@[tactic engBothIncl]
def elabEngBothIncl : Tactic := fun _ => applyExtensionality none

@[tactic engSplitConj]
def elabEngSplitConj : Tactic := fun _ => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let targetWhnf ← whnf (← mvarId.getType)
    if targetWhnf.isAppOfArity ``And 2 then
      replaceMainGoal (← mvarId.apply (mkConst ``And.intro))
    else
      throwDistillError "justification"
        s!"The goal `{← ppExpr (← mvarId.getType)}` is not a conjunction."

@[tactic engLeft]
def elabEngLeft : Tactic := fun _ => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let targetWhnf ← whnf (← mvarId.getType)
    if targetWhnf.isAppOfArity ``Or 2 then
      replaceMainGoal (← mvarId.apply (mkConst ``Or.inl))
    else
      throwDistillError "justification"
        s!"The goal `{← ppExpr (← mvarId.getType)}` is not a disjunction."

@[tactic engRight]
def elabEngRight : Tactic := fun _ => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let targetWhnf ← whnf (← mvarId.getType)
    if targetWhnf.isAppOfArity ``Or 2 then
      replaceMainGoal (← mvarId.apply (mkConst ``Or.inr))
    else
      throwDistillError "justification"
        s!"The goal `{← ppExpr (← mvarId.getType)}` is not a disjunction."

@[tactic engByCases]
def elabEngByCases : Tactic := fun stx => do
  match stx with
  | `(tactic| By cases on $t:term) =>
    let mvarId ← getMainGoal
    mvarId.withContext do
      let e ← elabTerm t none
      let eTy ← inferType e
      let eTyWhnf ← whnf eTy
      -- If `t` is already a proof of `A ∨ B` (including `x ∈ A ∪ B`), eliminate it directly
      if eTyWhnf.isAppOfArity ``Or 2 then
        let subgoals ← mvarId.apply (← mkAppOptM ``Or.elim #[none, none, some (← mvarId.getType), e])
        replaceMainGoal subgoals
      -- Otherwise, if `t` is a proposition `A ∨ B`, look for a matching hyp or prove it
      else if (← inferType eTy).isProp || eTy.isProp then
        let propWhnf ← whnf e
        if propWhnf.isAppOfArity ``Or 2 then
          let proofGoal ← mkFreshExprMVar e
          if ← solveGoalBounded proofGoal.mvarId! #[] 5 1 then
            let subgoals ← mvarId.apply (← mkAppOptM ``Or.elim #[none, none, some (← mvarId.getType), proofGoal])
            replaceMainGoal subgoals
          else
            throwDistillError "cases"
              s!"Could not establish `{← ppExpr e}` to split into cases."
        else
          throwDistillError "cases"
            s!"`{← ppExpr e}` is not a disjunction (`∨` or union membership `∈ A ∪ B`)."
      else
        throwDistillError "cases"
          s!"`{← ppExpr e}` has type `{← ppExpr eTy}`, which is not a disjunction."
  | _ => throwUnsupportedSyntax

@[tactic engCase]
def elabEngCase : Tactic := fun stx => do
  match stx with
  | `(tactic| Case $[$h? :]? $p:term => $seq:tacticSeq) =>
    let goals ← getGoals
    if goals.isEmpty then
      throwDistillError "cases" "There are no remaining cases to prove."
    -- Find the first open goal whose premise matches `p` (preferring the current main goal)
    let mut matchedIdx? : Option Nat := none
    for idx in [:goals.length] do
      let g := goals[idx]!
      let ok ← g.withContext do
        try
          let pExpr ← elabTerm p (some (mkSort Level.zero))
          let targetWhnf ← whnf (← g.getType)
          match targetWhnf with
          | .forallE _ dom _ _ => isDefEq dom pExpr
          | _ => hasHypOfType pExpr
        catch _ =>
          pure false
      if ok then
        matchedIdx? := some idx
        break
    let some idx := matchedIdx?
      | throwDistillError "cases" "No open case matches the stated hypothesis."
    let g := goals[idx]!
    let restGoals := goals.eraseIdx idx
    let hypName := match h? with
      | some h => h.getId
      | none => `hcase
    let g' ← g.withContext do
      let pExpr ← elabTerm p (some (mkSort Level.zero))
      let targetWhnf ← whnf (← g.getType)
      match targetWhnf with
      | .forallE _ dom _ _ =>
        if ← isDefEq dom pExpr then
          let (_, gIntro) ← g.intro hypName
          return gIntro
        else
          return g
      | _ => return g
    setGoals [g']
    evalTactic seq
    let leftover ← getGoals
    setGoals (leftover ++ restGoals)
  | _ => throwUnsupportedSyntax

/-- Shared implementation for `Obtain x with h (: P)? from s` and `Choose x such that P from s`. -/
private def elabObtainCore (x : Ident) (hName : Name) (pOpt : Option (TSyntax `term))
    (src : TSyntax `term) : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let sExpr ← elabTerm src none
    let sTyWhnf ← whnf (← inferType sExpr)
    unless sTyWhnf.isAppOfArity ``Exists 2 do
      throwDistillError "obtain"
        s!"`{← ppExpr sExpr}` has type `{← ppExpr sTyWhnf}`, which is not an existential (`∃`)."
    let subgoals ← mvarId.apply (← mkAppOptM ``Exists.elim #[none, none, some (← mvarId.getType), sExpr])
    match subgoals with
    | [g] =>
      let (_, g1) ← g.intro x.getId
      let (hFVar, g2) ← g1.intro hName
      if let some pStx := pOpt then
        g2.withContext do
          let pExpr ← elabTerm pStx (some (mkSort Level.zero))
          let hTy ← hFVar.getType
          unless ← isDefEq hTy pExpr do
            throwDistillError "obtain"
              s!"The extracted property is `{← ppExpr hTy}`, not `{← ppExpr pExpr}`."
      replaceMainGoal [g2]
    | _ =>
      throwDistillError "obtain" "Failed to eliminate existential statement."

@[tactic engObtain]
def elabEngObtain : Tactic := fun stx => do
  match stx with
  | `(tactic| Obtain $x:ident with $h:ident $[: $p?]? from $src:term) =>
    elabObtainCore x h.getId p? src
  | _ => throwUnsupportedSyntax

@[tactic engChoose]
def elabEngChoose : Tactic := fun stx => do
  match stx with
  | `(tactic| Choose $x:ident such that $p:term from $src:term) =>
    elabObtainCore x (Name.mkSimple s!"h{x.getId}") (some p) src
  | _ => throwUnsupportedSyntax

@[tactic engWitness]
def elabEngWitness : Tactic := fun stx => do
  match stx with
  | `(tactic| Witness $t:term) =>
    let mvarId ← getMainGoal
    mvarId.withContext do
      let targetWhnf ← whnf (← mvarId.getType)
      unless targetWhnf.isAppOfArity ``Exists 2 do
        throwDistillError "justification"
          s!"The goal `{← ppExpr (← mvarId.getType)}` is not an existential (`∃`)."
      let pred := targetWhnf.getArg! 1
      let wExpr ← elabTerm t none
      let subgoals ← mvarId.apply (← mkAppOptM ``Exists.intro #[none, some pred, wExpr])
      replaceMainGoal subgoals
  | _ => throwUnsupportedSyntax

@[tactic engUnfolding]
def elabEngUnfolding : Tactic := fun stx => do
  match stx with
  | `(tactic| Unfolding $ds:ident,*) =>
    let mut names : Array Name := #[]
    for d in ds.getElems do
      let resolved ← resolveGlobalConstNoOverload d
      names := names.push resolved
    unfoldNamesInGoalAndHyps names
  | _ => throwUnsupportedSyntax

@[tactic engContradiction]
def elabEngContradiction : Tactic := fun _ => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    if ← solveGoalBounded mvarId #[] 4 0 then
      replaceMainGoal []
    else
      throwDistillError "justification"
        "Could not derive a contradiction from the current assumptions."

@[tactic engThisContradicts]
def elabEngThisContradicts : Tactic := fun stx => do
  match stx with
  | `(tactic| This contradicts $h:term) =>
    let mvarId ← getMainGoal
    mvarId.withContext do
      let hExpr ← elabTerm h none
      if ← solveGoalBounded mvarId #[hExpr] 5 1 then
        replaceMainGoal []
      else
        throwDistillError "justification"
          s!"Could not derive a contradiction with `{← ppExpr hExpr}`."
  | _ => throwUnsupportedSyntax

end Distill.English
