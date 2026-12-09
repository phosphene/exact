import Lean
import Exact

/-!
# Tests.Tactics.MicroTactics (Behavioral, Kernel-Expr & Diagnostic Tests)

Verifies:
1. Positive goal closure for `order_squeeze`, `order_trans`, `cat_assoc`, `preadd_zero`, `eval_unfold`.
2. Direct kernel `Expr` inspection confirming `order_squeeze` synthesizes `le_antisymm` directly.
3. Negative diagnostic tests via `#guard_msgs` confirming clean `PEA-*` error reporting.
-/

namespace Tests.Tactics

open Exact
open Exact.Ground.Order
open Exact.Ground.Algebra.Naturality

section OrderTactics

open scoped Exact.Tactics.Order

theorem test_order_squeeze {α : Type} [Poset α] {a b : α} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  order_squeeze

theorem test_order_trans_chain {α : Type} [Preorder α] {a b c : α} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  order_trans

theorem test_order_trans_refl {α : Type} [Preorder α] (a : α) : a ≤ a := by
  order_trans

-- Negative diagnostic tests: verify exact structured PEA error codes
/-- error: PEA-ORDER-001: `order_squeeze` expects an equality goal `a = b`, found `a ≤ b` -/
#guard_msgs in
example {α : Type} [Poset α] {a b : α} : a ≤ b := by
  order_squeeze

/-- error: PEA-ORDER-003: `order_squeeze` could not find local hypothesis `b ≤ a` -/
#guard_msgs in
example {α : Type} [Poset α] {a b : α} (h1 : a ≤ b) : a = b := by
  order_squeeze

/-- error: PEA-ORDER-005: `order_trans` found no local chain from `a` to `c` -/
#guard_msgs in
example {α : Type} [Preorder α] {a c : α} : a ≤ c := by
  order_trans

-- Kernel Expr inspection: confirm `test_order_squeeze` directly invokes `le_antisymm` (no Classical.choice)
open Lean in
def verifyOrderSqueezeKernelExpr : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Tests.Tactics.MicroTactics }] {}
  let some cinfo := env.find? ``test_order_squeeze
    | throw <| IO.userError "[TACTIC FAIL] `test_order_squeeze` missing from environment"
  let some val := cinfo.value? (allowOpaque := true)
    | throw <| IO.userError "[TACTIC FAIL] `test_order_squeeze` has no value"
  let body := val.getLambdaBody
  let head := body.getAppFn
  if head.constName? != some ``Exact.Ground.Order.le_antisymm then
    throw <| IO.userError s!"[TACTIC FAIL] Expected head `le_antisymm`, found `{head}`"
  IO.println "  [PASS] Tactics: `order_squeeze` kernel Expr verified (direct `le_antisymm` head)."

end OrderTactics

section CategoryTactics

open scoped Exact.Tactics.Category

theorem test_cat_assoc {C : Type} [Category C] {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    ((𝟙 W ≫ f) ≫ g) ≫ (h ≫ 𝟙 Z) = f ≫ (g ≫ h) := by
  cat_assoc

theorem test_preadd_zero {C : Type} [Category C] [Preadditive C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ (0 : Y ⟶ Z)) - ((0 : X ⟶ Y) ≫ g) = 0 := by
  preadd_zero

end CategoryTactics

section AlgebraTactics

open scoped Exact.Tactics.Algebra

theorem test_eval_unfold {R M N : Type} [CommRing R] [Module R M] [Module R N]
    (f : LinearMap R M N) :
    compLinear (inducedIteratedConjugateLinear f) (tauLinear (R := R)) =
      compLinear (tauLinear (R := R)) f := by
  eval_unfold

end AlgebraTactics

end Tests.Tactics
