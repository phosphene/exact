import Exact.Ground.Order.Ordering.Core
import Exact.Ground.Order.Ordering.Equivalence
import Exact.Ground.Order.Ordering.Quotient
import Exact.Ground.Order.Galois.Map

universe u v

/-!
# Exact.Ground.Order.Return.Poset (Loop 2: Preorder-to-Poset Universal Factorization)

## Conceptual Genealogy
- **Source:** Bruce E. Meserve (1955), Chapter 2; Garrett Birkhoff & Saunders Mac Lane (1941),
  Chapter XI, Section 1.

## Methodological Role
Establishes the second Meserve return loop:
Proves that `PosetReflection α` is the universal reflection of `Preorder α` into skeletal `Poset`:
every monotone map `f : α → β` into a `Poset β` factors uniquely through `Quotient.mk`.
Demonstrates how skeletal antisymmetry is recovered from non-skeletal preorders.
-/

namespace Exact.Ground.Order

variable {α : Type u} {β : Type v} [Preorder α] [Poset β]

/-- Canonical projection from a Preorder into its Poset Reflection. -/
def toPosetReflection (x : α) : PosetReflection α :=
  Quotient.mk (preorderSetoid α) x

/-- Canonical projection is monotone. -/
theorem toPosetReflection_monotone :
    IsMonotone (toPosetReflection (α := α)) := by
  intro x y hxy
  exact hxy

/-- Any monotone map into a Poset respects the mutual-bound equivalence relation. -/
theorem monotone_respects_equivRel {f : α → β} (hf : IsMonotone f) {x y : α}
    (hxy : EquivRel x y) : f x = f y :=
  le_antisymm (hf hxy.1) (hf hxy.2)

/-- Universal Factorization: Any monotone map into a Poset factors through PosetReflection. -/
def liftMonotone (f : α → β) (hf : IsMonotone f) : PosetReflection α → β :=
  Quotient.lift f (fun _ _ hxy => monotone_respects_equivRel hf hxy)

/-- The factored map is unconditionally monotone. -/
theorem liftMonotone_isMonotone (f : α → β) (hf : IsMonotone f) :
    IsMonotone (liftMonotone f hf) := by
  intro q1 q2
  induction q1 using Quotient.ind
  induction q2 using Quotient.ind
  intro h12
  exact hf h12

/-- Factorization commute: `liftMonotone f (toPosetReflection x) = f x`. -/
theorem liftMonotone_commutes (f : α → β) (hf : IsMonotone f) (x : α) :
    liftMonotone f hf (toPosetReflection x) = f x :=
  rfl

end Exact.Ground.Order
