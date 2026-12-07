import Exact.Ground.Order.Lattice.Dual
import Exact.Ground.Order.Lattice.Universal

universe u

/-!
# Exact.Ground.Order.Lattice.OrderLattice (Poset Meets, Joins, and Duality Theorem)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 7, Lemma 1 & Theorem 3.

## Methodological Role
Establishes the order-theoretic formulation of a lattice (`OrderLattice`), proves that
antisymmetry collapses mutual-bound uniqueness to literal propositional equality, and proves
the formal Duality Theorem (`IsMeet α ↔ IsJoin (OrderDual α)`).
-/

namespace Exact.Ground.Order

/-- Formulation A: Order-Theoretic Lattice (Poset equipped with binary universal extrema). -/
class OrderLattice (L : Type u) extends Poset L where
  inf : L → L → L
  sup : L → L → L
  inf_is_meet : ∀ a b, IsMeet a b (inf a b)
  sup_is_join : ∀ a b, IsJoin a b (sup a b)

namespace OrderLattice

variable {L : Type u} [Poset L]

/-- Uniqueness of meets in a Poset via the antisymmetry squeeze. -/
theorem isMeet_unique {a b m1 m2 : L} (h1 : IsMeet a b m1) (h2 : IsMeet a b m2) : m1 = m2 :=
  le_antisymm (isMeet_preorder_equiv h1 h2).1 (isMeet_preorder_equiv h1 h2).2

/-- Uniqueness of joins in a Poset via the antisymmetry squeeze. -/
theorem isJoin_unique {a b j1 j2 : L} (h1 : IsJoin a b j1) (h2 : IsJoin a b j2) : j1 = j2 :=
  le_antisymm (isJoin_preorder_equiv h1 h2).1 (isJoin_preorder_equiv h1 h2).2

/-- Duality Theorem (BM41 §11.7 Lemma 1): Meet in L is Join in OrderDual L. -/
theorem isMeet_toDual_isJoin {a b m : L} (h : IsMeet a b m) :
    IsJoin (OrderDual.toDual a) (OrderDual.toDual b) (OrderDual.toDual m) :=
  fun z => h (OrderDual.ofDual z)

/-- Duality Theorem Converse: Join in OrderDual L is Meet in L. -/
theorem isJoin_ofDual_isMeet {a b m : OrderDual L} (h : IsJoin a b m) :
    IsMeet (OrderDual.ofDual a) (OrderDual.ofDual b) (OrderDual.ofDual m) :=
  fun z => h (OrderDual.toDual z)

/-- OrderDual of an OrderLattice is canonically an OrderLattice with swapped operations. -/
instance (α : Type u) [OrderLattice α] : OrderLattice (OrderDual α) where
  inf x y := OrderDual.toDual (OrderLattice.sup (OrderDual.ofDual x) (OrderDual.ofDual y))
  sup x y := OrderDual.toDual (OrderLattice.inf (OrderDual.ofDual x) (OrderDual.ofDual y))
  inf_is_meet x y := by
    intro z
    exact (OrderLattice.sup_is_join (OrderDual.ofDual x) (OrderDual.ofDual y)) (OrderDual.ofDual z)
  sup_is_join x y := by
    intro z
    exact (OrderLattice.inf_is_meet (OrderDual.ofDual x) (OrderDual.ofDual y)) (OrderDual.ofDual z)

end OrderLattice

end Exact.Ground.Order
