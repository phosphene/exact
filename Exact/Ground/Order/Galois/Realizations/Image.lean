import Exact.Ground.Order.Galois.Connection
import Exact.Ground.Order.Lattice.Realizations.Set

universe u v

/-!
# Exact.Ground.Order.Galois.Realizations.Image (Direct & Inverse Image Adjunction)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941); Saunders Mac Lane & Garrett Birkhoff (1967),
  *Algebra*, Chapter I ("Sets and Functions").

## Methodological Role
Establishes Realization 2: The canonical covariant Galois connection
`image f ⊣ preimage f` between powersets `(α → Prop)` and `(β → Prop)`.
Demonstrates the closure defect: `preimage f (image f S) = S` fails unless `f` is injective.
-/

namespace Exact.Ground.Order

variable {α : Type u} {β : Type v}

/-- Direct image of a predicate/set under a mapping: `image φ S y := ∃ x, S x ∧ φ x = y`. -/
def image (φ : α → β) (S : α → Prop) : β → Prop :=
  fun y => ∃ x, S x ∧ φ x = y

/-- Inverse image (preimage) of a predicate/set under a mapping: `preimage φ T x := T (φ x)`. -/
def preimage (φ : α → β) (T : β → Prop) : α → Prop :=
  fun x => T (φ x)

/-- The Direct Image / Preimage Galois Connection: `image φ S ⊆ T ↔ S ⊆ preimage φ T`. -/
theorem image_preimage_galois (φ : α → β) :
    IsGalois (P := α → Prop) (Q := β → Prop) (image φ) (preimage φ) := by
  intro S T
  constructor
  · intro h x hx
    apply h
    exact ⟨x, hx, rfl⟩
  · intro h y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact h x hx

/-- Closure Defect Counter-Model:
    When φ is non-injective (e.g. constant map on Bool),
    the closure operator `preimage φ ∘ image φ` strictly inflates a singleton. -/
theorem image_preimage_closure_defect :
    let φ : Bool → Unit := fun _ => ()
    let S : Bool → Prop := fun b => b = true
    ¬ (preimage φ (image φ S) = S) := by
  intro φ S h
  have h_false_in_closure : preimage φ (image φ S) false := by
    show ∃ x : Bool, S x ∧ φ x = φ false
    exact ⟨true, rfl, rfl⟩
  have h_false_in_S : S false := by
    rw [← h]
    exact h_false_in_closure
  cases h_false_in_S

end Exact.Ground.Order
