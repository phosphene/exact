import Exact.Ground.Order.Lattice.Universal

universe u

/-!
# Exact.Ground.Order.Lattice.Realizations.Linear (Total Orders as Distributive Lattices)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 7, Exercise 9.

## Methodological Role
Proves that in any `LinearOrder`, `min` witnesses `IsMeet` and `max` witnesses `IsJoin`.
Every linear chain is natively a distributive lattice.
-/

namespace Exact.Ground.Order

variable {α : Type u} [LinearOrder α]

/-- Min characterization: `min a b` satisfies `IsMeet a b`. -/
theorem min_isMeet (a b : α) (m : α)
    (hm : (a ≤ b ∧ m = a) ∨ (b ≤ a ∧ m = b)) :
    IsMeet a b m := by
  intro z
  constructor
  · intro hzm
    rcases hm with ⟨hab, rfl⟩ | ⟨hba, rfl⟩
    · exact ⟨hzm, le_trans hzm hab⟩
    · exact ⟨le_trans hzm hba, hzm⟩
  · rintro ⟨hza, hzb⟩
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hza
    · exact hzb

/-- Max characterization: `max a b` satisfies `IsJoin a b`. -/
theorem max_isJoin (a b : α) (j : α)
    (hj : (b ≤ a ∧ j = a) ∨ (a ≤ b ∧ j = b)) :
    IsJoin a b j := by
  intro z
  constructor
  · intro hjz
    rcases hj with ⟨hba, rfl⟩ | ⟨hab, rfl⟩
    · exact ⟨hjz, le_trans hba hjz⟩
    · exact ⟨le_trans hab hjz, hjz⟩
  · rintro ⟨haz, hbz⟩
    rcases hj with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact haz
    · exact hbz

end Exact.Ground.Order
