import Exact.Ground.Order.Ordering.Core
import Exact.Ground.Order.Ordering.Equivalence

universe u

/-!
# Exact.Ground.Order.Ordering.Quotient (Poset Reflection of Preorders)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), Chapter XI.1; Bruce E. Meserve (1955).
- **Categorical Functor:** The canonical left adjoint reflector from `Preorder` to `Poset`,
  collapsing mutual-bound fibers `x ~ y` to identity in the quotient `P / ~`.
-/

namespace Exact.Ground.Order

/-- The canonical Poset Reflection type of a preorder `α`: quotient by mutual bounds. -/
def PosetReflection (α : Type u) [Preorder α] : Type u :=
  Quotient (preorderSetoid α)

namespace PosetReflection

variable {α : Type u} [Preorder α]

/-- Induced order on the quotient space. -/
def le : PosetReflection α → PosetReflection α → Prop :=
  Quotient.lift₂ (fun a b => a ≤ b) (by
    intro a1 b1 a2 b2 ha hb
    apply propext
    constructor
    · intro h
      exact le_trans ha.2 (le_trans h hb.1)
    · intro h
      exact le_trans ha.1 (le_trans h hb.2)
  )

instance : LE (PosetReflection α) where
  le := PosetReflection.le

instance : Preorder (PosetReflection α) where
  refl := by
    intro q
    induction q using Quotient.ind
    exact le_refl _
  trans := by
    intro q1 q2 q3
    induction q1 using Quotient.ind
    induction q2 using Quotient.ind
    induction q3 using Quotient.ind
    intro h12 h23
    exact le_trans h12 h23

instance : Poset (PosetReflection α) where
  antisymm := by
    intro q1 q2
    induction q1 using Quotient.ind
    induction q2 using Quotient.ind
    intro h12 h21
    apply Quotient.sound
    exact ⟨h12, h21⟩

end PosetReflection

end Exact.Ground.Order
