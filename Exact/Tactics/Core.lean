import Lean.Elab.Tactic.Basic

/-!
# Exact.Tactics.Core (Shared Local-Context MetaM Utilities)

Deterministic local-context inspection primitives for Phosphene micro-tactics.
Zero global environment sweeps, zero backtracking search.
-/

namespace Exact.Tactics

open Lean Meta Elab Tactic

/-- Collects non-implementation local declarations along with their instantiated types. -/
def getUserLocalHyps : MetaM (Array (FVarId × Expr)) := do
  let lctx ← getLCtx
  let mut out : Array (FVarId × Expr) := #[]
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let ty ← instantiateMVars ldecl.type
      out := out.push (ldecl.fvarId, ty)
  return out

/-- Matches an expression of the form `LE.le α inst a b`, returning `(a, b)`. -/
def matchLe? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``LE.le 4 then
    let args := e.getAppArgs
    return some (args[2]!, args[3]!)
  let e' ← whnfR e
  if e'.isAppOfArity ``LE.le 4 then
    let args := e'.getAppArgs
    return some (args[2]!, args[3]!)
  return none

/-- Matches an expression of the form `Eq α a b`, returning `(α, a, b)`. -/
def matchEq? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let e ← whnfR e
  match e.eq? with
  | some (α, a, b) => return some (α, a, b)
  | none => return none

end Exact.Tactics
