import Exact.Ground.Order.Galois.Connection
import Exact.Ground.Order.Ordering.Core
import Exact.Ground.Order.Lattice.Realizations.Set

universe u

/-!
# Exact.Ground.Order.Galois.Realizations.Bounds (Principal Upper/Lower Bounds Adjunction)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), Chapter XI; Øystein Ore (1944).

## Methodological Role
Establishes the classical antitone Galois correspondence of upper and lower bounds:
`U(S)` is the set of upper bounds of `S`, and `L(T)` is the set of lower bounds of `T`.
`S ⊆ L(T) ↔ T ⊆ U(S)`.
This is the order-theoretic prototype of the Dedekind-MacNeille completion and
ideal-variety duality.
-/

namespace Exact.Ground.Order

variable {P : Type u} [Preorder P]

/-- The set of upper bounds of a subset `S`: `upperBounds S x := ∀ s, S s → s ≤ x`. -/
def upperBounds (S : P → Prop) : P → Prop :=
  fun x => ∀ s, S s → s ≤ x

/-- The set of lower bounds of a subset `T`: `lowerBounds T x := ∀ t, T t → x ≤ t`. -/
def lowerBounds (T : P → Prop) : P → Prop :=
  fun x => ∀ t, T t → x ≤ t

/-- Antitone Galois Correspondence of Upper and Lower Bounds:
    `S ⊆ lowerBounds T ↔ T ⊆ upperBounds S`. -/
theorem bounds_antitone_galois :
    IsAntitoneGalois (P := P → Prop) (Q := P → Prop) upperBounds lowerBounds := by
  intro S T
  constructor
  · intro h t ht s hs
    exact h s hs t ht
  · intro h s hs t ht
    exact h t ht s hs

end Exact.Ground.Order
