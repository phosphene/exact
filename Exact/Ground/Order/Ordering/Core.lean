import Exact.Ground.Order.Relation

universe u

/-!
# Exact.Ground.Order.Ordering.Core (Assembled Order Structures)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 1 ("Partially Ordered Sets", pp. 311–314).
- **Secondary Lineage:** Bruce E. Meserve (1953), § 1-13; Felix Hausdorff (1914), *Mengenlehre*.

## Methodological Decomposition
Assembles detached relational properties (`IsRefl`, `IsTrans`, `IsAntisymm`, `IsTotal`)
into the standard weak order hierarchy over carrier type `α`:
1. `Preorder α`: Reflexive and transitive binary relation.
2. `Poset α`: Preorder satisfying antisymmetry.
3. `LinearOrder α`: Poset satisfying totality (comparability of all pairs).
-/

namespace Exact.Ground.Order

/-- Preorder: A reflexive and transitive weak binary relation `≤`. -/
class Preorder (α : Type u) extends LE α where
  refl : IsRefl (α := α) (· ≤ ·)
  trans : IsTrans (α := α) (· ≤ ·)

/-- Poset (Partially Ordered Set): A preorder whose relation is antisymmetric. -/
class Poset (α : Type u) extends Preorder α where
  antisymm : IsAntisymm (α := α) (· ≤ ·)

/-- LinearOrder: A poset whose relation is total (any two elements are comparable). -/
class LinearOrder (α : Type u) extends Poset α where
  total : IsTotal (α := α) (· ≤ ·)

/-! ### Core Projection Theorems -/

section Projections

variable {α : Type u}

/-- Reflexivity of `≤` in any Preorder. -/
theorem le_refl [Preorder α] (x : α) : x ≤ x :=
  Preorder.refl x

/-- Transitivity of `≤` in any Preorder. -/
theorem le_trans [Preorder α] {x y z : α} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  Preorder.trans hxy hyz

/-- Antisymmetry of `≤` in any Poset: mutual bounds force identity. -/
theorem le_antisymm [Poset α] {x y : α} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  Poset.antisymm hxy hyx

/-- Totality of `≤` in any LinearOrder: every pair is comparable. -/
theorem le_total [LinearOrder α] (x y : α) : x ≤ y ∨ y ≤ x :=
  LinearOrder.total x y

end Projections

end Exact.Ground.Order
