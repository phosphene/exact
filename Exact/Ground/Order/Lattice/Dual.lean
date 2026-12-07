import Exact.Ground.Order.Ordering

universe u

/-!
# Exact.Ground.Order.Lattice.Dual (Order Duality Functor)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 6 ("Partial Orderings", pp. 311–314).

## Methodological Role
Establishes Order Duality as a strict type wrapper and functor interchanging `≤` and `≥`.
Every theorem proved about preorders, posets, or linear orders transfers automatically
to the dual order via `OrderDual`.
-/

namespace Exact.Ground.Order

/-- Order dual wrapper: formal carrier of Mac Lane's Duality Principle. -/
def OrderDual (α : Type u) : Type u := α

namespace OrderDual

/-- Injection into the order dual. -/
def toDual {α : Type u} (x : α) : OrderDual α := x

/-- Projection out of the order dual. -/
def ofDual {α : Type u} (x : OrderDual α) : α := x

@[simp]
theorem ofDual_toDual {α : Type u} (x : α) : ofDual (toDual x) = x := rfl

@[simp]
theorem toDual_ofDual {α : Type u} (x : OrderDual α) : toDual (ofDual x) = x := rfl

instance (α : Type u) [LE α] : LE (OrderDual α) where
  le x y := ofDual y ≤ ofDual x

@[simp]
theorem le_def {α : Type u} [LE α] (x y : α) :
    (toDual x ≤ toDual y) ↔ y ≤ x :=
  Iff.rfl

instance (α : Type u) [Preorder α] : Preorder (OrderDual α) where
  refl := fun x => le_refl (ofDual x)
  trans := fun _ _ _ hxy hyz => le_trans (α := α) hyz hxy

instance (α : Type u) [Poset α] : Poset (OrderDual α) where
  antisymm := fun _ _ hxy hyx => le_antisymm (α := α) hyx hxy

instance (α : Type u) [LinearOrder α] : LinearOrder (OrderDual α) where
  total := fun x y => by
    cases le_total (α := α) (ofDual x) (ofDual y) with
    | inl h => right; exact h
    | inr h => left; exact h

end OrderDual

end Exact.Ground.Order
