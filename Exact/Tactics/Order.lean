import Lean.Elab.Tactic.Basic
import Exact.Tactics.Core
import Exact.Ground.Order.Ordering.Core

/-!
# Exact.Tactics.Order (Deterministic Local-Context Order Micro-Tactics)

Scoped micro-tactics operating strictly on the local context:
- `order_squeeze`: Closes `a = b` from local `a ≤ b` and `b ≤ a` via `Poset.antisymm`.
- `order_trans`: Closes `a ≤ c` via `le_refl` or a local 2-step chain `a ≤ b`, `b ≤ c`.
-/

namespace Exact.Tactics.Order

open Lean Meta Elab Tactic
open Exact.Tactics

/-- Closes `a = b` by locating `a ≤ b` and `b ≤ a` in the local context and applying
    `Exact.Ground.Order.le_antisymm` directly. -/
scoped elab "order_squeeze" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, a, b) ← matchEq? target
    | throwError "PEA-ORDER-001: `order_squeeze` expects an equality goal `a = b`, found `{target}`"
  let hyps ← getUserLocalHyps
  let mut hAB : Option FVarId := none
  let mut hBA : Option FVarId := none
  for (fv, ty) in hyps do
    if let some (lhs, rhs) ← matchLe? ty then
      if hAB.isNone then
        if (← isDefEq lhs a) && (← isDefEq rhs b) then
          hAB := some fv
      if hBA.isNone then
        if (← isDefEq lhs b) && (← isDefEq rhs a) then
          hBA := some fv
  match hAB, hBA with
  | some f1, some f2 =>
    let proof ← mkAppM ``Exact.Ground.Order.le_antisymm #[mkFVar f1, mkFVar f2]
    goal.assign proof
  | none, _ =>
    throwError "PEA-ORDER-002: `order_squeeze` could not find local hypothesis `{a} ≤ {b}`"
  | _, none =>
    throwError "PEA-ORDER-003: `order_squeeze` could not find local hypothesis `{b} ≤ {a}`"

/-- Closes `a ≤ c` deterministically by reflexivity (`a =def= c`), direct local assumption,
    or a single 2-step chain `a ≤ b` and `b ≤ c` in the local context. -/
scoped elab "order_trans" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (a, c) ← matchLe? target
    | throwError "PEA-ORDER-004: `order_trans` expects an inequality goal `a ≤ c`, found `{target}`"
  if ← isDefEq a c then
    let proof ← mkAppM ``Exact.Ground.Order.le_refl #[a]
    goal.assign proof
    return
  let hyps ← getUserLocalHyps
  let mut leHyps : Array (FVarId × Expr × Expr) := #[]
  for (fv, ty) in hyps do
    if let some (lhs, rhs) ← matchLe? ty then
      if (← isDefEq lhs a) && (← isDefEq rhs c) then
        goal.assign (mkFVar fv)
        return
      leHyps := leHyps.push (fv, lhs, rhs)
  for (f1, l1, r1) in leHyps do
    if ← isDefEq l1 a then
      for (f2, l2, r2) in leHyps do
        if (← isDefEq r1 l2) && (← isDefEq r2 c) then
          let proof ← mkAppM ``Exact.Ground.Order.le_trans #[mkFVar f1, mkFVar f2]
          goal.assign proof
          return
  throwError "PEA-ORDER-005: `order_trans` found no local chain from `{a}` to `{c}`"

end Exact.Tactics.Order
