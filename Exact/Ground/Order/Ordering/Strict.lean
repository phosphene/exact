import Exact.Ground.Order.Relation

universe u

/-!
# Exact.Ground.Order.Ordering.Strict (Strict Order Hierarchy)

## Conceptual Genealogy
- **Source:** Saunders Mac Lane & Garrett Birkhoff (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3, p. 8; Felix Hausdorff (1914).

## Methodological Decomposition
Assembles irreflexivity, transitivity, and trichotomy into the strict order hierarchy:
1. `StrictOrder α`: Irreflexive and transitive binary relation `<`.
2. `StrictLinearOrder α`: StrictOrder satisfying trichotomy.
-/

namespace Exact.Ground.Order

/-- StrictOrder: An irreflexive and transitive binary relation `<`. -/
class StrictOrder (α : Type u) extends LT α where
  irrefl : IsIrrefl (α := α) (· < ·)
  trans : IsTrans (α := α) (· < ·)

/-- StrictLinearOrder: A strict order satisfying trichotomy. -/
class StrictLinearOrder (α : Type u) extends StrictOrder α where
  trichotomous : IsTrichotomous (α := α) (· < ·)

/-! ### Strict Order Properties -/

/-- Irreflexivity of `<` in any StrictOrder. -/
theorem lt_irrefl {α : Type u} [StrictOrder α] (x : α) : ¬ (x < x) :=
  StrictOrder.irrefl x

/-- Transitivity of `<` in any StrictOrder. -/
theorem lt_trans {α : Type u} [StrictOrder α] {x y z : α} (hxy : x < y) (hyz : y < z) : x < z :=
  StrictOrder.trans hxy hyz

/-- Any StrictOrder is asymmetric: `x < y → ¬ (y < x)`. -/
theorem lt_asymm {α : Type u} [StrictOrder α] {x y : α} (hxy : x < y) : ¬ (y < x) := by
  intro hyx
  have hxx := lt_trans hxy hyx
  exact lt_irrefl x hxx

/-- Trichotomy in a StrictLinearOrder. -/
theorem lt_trichotomy {α : Type u} [StrictLinearOrder α] (x y : α) :
    (x < y ∧ ¬ (x = y) ∧ ¬ (y < x)) ∨
    (¬ (x < y) ∧ x = y ∧ ¬ (y < x)) ∨
    (¬ (x < y) ∧ ¬ (x = y) ∧ y < x) :=
  StrictLinearOrder.trichotomous x y

end Exact.Ground.Order
