import Exact.Ground.Order.Ordering

universe u

/-!
# Exact.Ground.Order.Lattice.Universal (Universal Extrema: IsMeet & IsJoin)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 7 ("Lattices", pp. 314–318); C. S. Peirce (1880).

## Methodological Role
Defines `IsMeet` (greatest lower bound) and `IsJoin` (least upper bound)
purely by external universal inequalities against test elements `z`.
Characterizes the thin categorical limit/colimit blueprints.
-/

namespace Exact.Ground.Order

variable {α : Type u}

/-- External universal characterization of greatest lower bound (meet / g.l.b.). -/
def IsMeet [LE α] (a b m : α) : Prop :=
  ∀ z, z ≤ m ↔ (z ≤ a ∧ z ≤ b)

/-- External universal characterization of least upper bound (join / l.u.b.). -/
def IsJoin [LE α] (a b j : α) : Prop :=
  ∀ z, j ≤ z ↔ (a ≤ z ∧ b ≤ z)

/-! ### Universal Projection Lemmas -/

/-- Meet is a lower bound on the left. -/
theorem isMeet_le_left [Preorder α] {a b m : α} (h : IsMeet a b m) : m ≤ a :=
  ((h m).1 (le_refl m)).1

/-- Meet is a lower bound on the right. -/
theorem isMeet_le_right [Preorder α] {a b m : α} (h : IsMeet a b m) : m ≤ b :=
  ((h m).1 (le_refl m)).2

/-- Join is an upper bound on the left. -/
theorem le_isJoin_left [Preorder α] {a b j : α} (h : IsJoin a b j) : a ≤ j :=
  ((h j).1 (le_refl j)).1

/-- Join is an upper bound on the right. -/
theorem le_isJoin_right [Preorder α] {a b j : α} (h : IsJoin a b j) : b ≤ j :=
  ((h j).1 (le_refl j)).2

/-- Meet universal factorization: any common lower bound factors through the meet. -/
theorem isMeet_factor [LE α] {a b m z : α} (h : IsMeet a b m) (hza : z ≤ a) (hzb : z ≤ b) : z ≤ m :=
  (h z).2 ⟨hza, hzb⟩

/-- Join universal factorization: any common upper bound factors through the join. -/
theorem isJoin_factor [LE α] {a b j z : α} (h : IsJoin a b j) (haz : a ≤ z) (hbz : b ≤ z) : j ≤ z :=
  (h z).2 ⟨haz, hbz⟩

/-- In any Preorder, meets are unique up to the mutual-bound equivalence relation. -/
theorem isMeet_preorder_equiv [Preorder α] {a b m1 m2 : α}
    (h1 : IsMeet a b m1) (h2 : IsMeet a b m2) : EquivRel m1 m2 :=
  ⟨isMeet_factor h2 (isMeet_le_left h1) (isMeet_le_right h1),
   isMeet_factor h1 (isMeet_le_left h2) (isMeet_le_right h2)⟩

/-- In any Preorder, joins are unique up to the mutual-bound equivalence relation. -/
theorem isJoin_preorder_equiv [Preorder α] {a b j1 j2 : α}
    (h1 : IsJoin a b j1) (h2 : IsJoin a b j2) : EquivRel j1 j2 :=
  ⟨isJoin_factor h1 (le_isJoin_left h2) (le_isJoin_right h2),
   isJoin_factor h2 (le_isJoin_left h1) (le_isJoin_right h1)⟩

end Exact.Ground.Order
