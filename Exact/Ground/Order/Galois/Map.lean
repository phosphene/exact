import Exact.Ground.Order.Ordering
import Exact.Ground.Order.Lattice.Dual

universe u v w

/-!
# Exact.Ground.Order.Galois.Map (Monotone and Antitone Mappings)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI ("Partially Ordered Sets", pp. 311–314); Øystein Ore (1944).

## Methodological Role
Establishes order-preserving (`IsMonotone`) and order-reversing (`IsAntitone`) mappings
between ordered spaces `(P, ≤)` and `(Q, ≤)`. Proves composition rules and bridges
antitone mappings to monotone mappings via `OrderDual`.
-/

namespace Exact.Ground.Order

variable {P : Type u} {Q : Type v} {R : Type w}

/-- Order-preserving mapping between types equipped with `≤`. -/
def IsMonotone [LE P] [LE Q] (f : P → Q) : Prop :=
  ∀ ⦃x y : P⦄, x ≤ y → f x ≤ f y

/-- Order-reversing mapping between types equipped with `≤`. -/
def IsAntitone [LE P] [LE Q] (f : P → Q) : Prop :=
  ∀ ⦃x y : P⦄, x ≤ y → f y ≤ f x

/-- Identity map is unconditionally monotone. -/
theorem isMonotone_id [LE P] : IsMonotone (id : P → P) :=
  fun _ _ h => h

/-- Composition of monotone maps is monotone. -/
theorem isMonotone_comp [LE P] [LE Q] [LE R] {f : P → Q} {g : Q → R}
    (hf : IsMonotone f) (hg : IsMonotone g) : IsMonotone (g ∘ f) :=
  fun _ _ h => hg (hf h)

/-- Composition of two antitone maps is monotone. -/
theorem isAntitone_comp_isAntitone [LE P] [LE Q] [LE R] {f : P → Q} {g : Q → R}
    (hf : IsAntitone f) (hg : IsAntitone g) : IsMonotone (g ∘ f) :=
  fun _ _ h => hg (hf h)

/-- Composition of a monotone and an antitone map is antitone. -/
theorem isMonotone_comp_isAntitone [LE P] [LE Q] [LE R] {f : P → Q} {g : Q → R}
    (hf : IsMonotone f) (hg : IsAntitone g) : IsAntitone (g ∘ f) :=
  fun _ _ h => hg (hf h)

/-- Bridge to Order Duality: An antitone map `P → Q` is a monotone map `P → OrderDual Q`. -/
theorem isAntitone_iff_toDual_isMonotone [LE P] [LE Q] (f : P → Q) :
    IsAntitone f ↔ IsMonotone (OrderDual.toDual ∘ f) := by
  rfl

end Exact.Ground.Order
