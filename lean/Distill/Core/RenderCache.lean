import Distill.Core.Document

/-!
# Remembering what was already rendered

A proof mentions the same formulas and definitions over and over, and printing one takes Lean
about 0.1 ms. An inspection creates a `RenderCache` and passes it along in the environment that
it renders with, so nothing is kept once the inspection is done.
-/

namespace Distill.Core

open Lean Elab

structure RenderCache where
  /-- Printed formulas of one command, with the names and types of their variables. The next command
  can have other notation, so each command starts empty. -/
  formulas : IO.Ref (Std.HashMap (Expr × Array (Name × Expr)) String)
  /-- What a reader sees for a formula, in words or not, and its source. -/
  phrases : IO.Ref (Std.HashMap ((Expr × Array (Name × Expr)) × Bool) (RichText × String))
  /-- Explanations of imported definitions, with or without their signature. They are the same
  throughout a document. -/
  constants : IO.Ref (Std.HashMap (Name × Bool) AtomInfo)

initialize renderCacheExt : EnvExtension (Option RenderCache) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Look `key` up in a part of the cache, or compute and remember it. Without a cache, compute. -/
def cached {κ α : Type} [BEq κ] [Hashable κ] (part : RenderCache → IO.Ref (Std.HashMap κ α))
    (key : κ) (compute : MetaM α) : MetaM α := do
  let some cache := renderCacheExt.getState (← getEnv) | compute
  if let some a := (← (part cache).get)[key]? then return a
  let a ← compute
  (part cache).modify (·.insert key a)
  return a

/-- A cache for one inspection. -/
def RenderCache.new : BaseIO RenderCache :=
  return { formulas := ← IO.mkRef {}, phrases := ← IO.mkRef {}, constants := ← IO.mkRef {} }

/-- Let everything rendered from `tree` use the cache. -/
partial def RenderCache.attach (cache : RenderCache) (tree : InfoTree) : BaseIO InfoTree := do
  let cache := { cache with formulas := ← IO.mkRef {}, phrases := ← IO.mkRef {} }
  let rec go : InfoTree → InfoTree
    | .context (.commandCtx info) t =>
      .context (.commandCtx { info with env := renderCacheExt.setState info.env (some cache) }) (go t)
    | .context ctx t => .context ctx (go t)
    | .node info children => .node info (children.map go)
    | .hole id => .hole id
  return go tree

end Distill.Core
