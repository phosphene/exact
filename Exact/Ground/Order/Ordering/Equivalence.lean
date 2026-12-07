import Exact.Ground.Order.Ordering.Core

universe u

/-!
# Exact.Ground.Order.Ordering.Equivalence (Mutual Bounds Equivalence Relation)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), Chapter XI.1.
- **Methodological Role:** In any preorder `P`, the mutual bound relation
  `x ~ y := x ≤ y ∧ y ≤ x` forms an equivalence relation (`Setoid`),
  measuring the exact obstruction to antisymmetry.
-/

namespace Exact.Ground.Order

variable {α : Type u} [Preorder α]

/-- Mutual-bound relation: `x ~ y` iff `x ≤ y` and `y ≤ x`. -/
def EquivRel (x y : α) : Prop :=
  x ≤ y ∧ y ≤ x

/-- Reflexivity of mutual bounds. -/
theorem equivRel_refl (x : α) : EquivRel x x :=
  ⟨le_refl x, le_refl x⟩

/-- Symmetry of mutual bounds. -/
theorem equivRel_symm {x y : α} (h : EquivRel x y) : EquivRel y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of mutual bounds. -/
theorem equivRel_trans {x y z : α} (h1 : EquivRel x y) (h2 : EquivRel y z) : EquivRel x z :=
  ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

/-- The canonical Setoid induced by mutual bounds on any Preorder. -/
def preorderSetoid (α : Type u) [Preorder α] : Setoid α where
  r := EquivRel
  iseqv := {
    refl := equivRel_refl
    symm := equivRel_symm
    trans := equivRel_trans
  }

/-- In any Poset, mutual bounds collapse identically to propositional equality. -/
theorem equivRel_iff_eq {β : Type u} [Poset β] (x y : β) :
    EquivRel x y ↔ x = y := by
  constructor
  · intro h
    exact le_antisymm h.1 h.2
  · rintro rfl
    exact equivRel_refl x

end Exact.Ground.Order
