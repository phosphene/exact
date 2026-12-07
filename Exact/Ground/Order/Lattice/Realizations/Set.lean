import Exact.Ground.Order.Lattice.Universal

universe u

/-!
# Exact.Ground.Order.Lattice.Realizations.Set (Powersets / Predicates as Boolean Lattices)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 7, Theorem 5 & Section 11.2 (Algebra of Classes).

## Methodological Role
Establishes the canonical Boolean lattice of sub-predicates / sets `α → Prop`:
`Subset` is the order, predicate conjunction `setInter` is `IsMeet`,
and predicate disjunction `setUnion` is `IsJoin`.
-/

namespace Exact.Ground.Order

variable {α : Type u}

/-- Set / Predicate inclusion relation: `A ⊆ B ↔ ∀ x, A x → B x`. -/
def Subset (A B : α → Prop) : Prop :=
  ∀ x, A x → B x

/-- Canonical LE instance on predicates/sets. -/
@[instance_reducible] instance instLEForallProp : LE (α → Prop) where
  le := Subset

/-- Set / Predicate intersection: `A ∩ B := fun x => A x ∧ B x`. -/
def setInter (A B : α → Prop) : α → Prop :=
  fun x => A x ∧ B x

/-- Set / Predicate union: `A ∪ B := fun x => A x ∨ B x`. -/
def setUnion (A B : α → Prop) : α → Prop :=
  fun x => A x ∨ B x

/-- Intersection is the universal meet in the subset lattice. -/
theorem setInter_isMeet (A B : α → Prop) :
    IsMeet A B (setInter A B) := by
  intro Z
  constructor
  · intro hZ
    constructor
    · intro x hx; exact (hZ x hx).1
    · intro x hx; exact (hZ x hx).2
  · rintro ⟨hZA, hZB⟩ x hx
    exact ⟨hZA x hx, hZB x hx⟩

/-- Union is the universal join in the subset lattice. -/
theorem setUnion_isJoin (A B : α → Prop) :
    IsJoin A B (setUnion A B) := by
  intro Z
  constructor
  · intro hZ
    constructor
    · intro x hx; exact hZ x (Or.inl hx)
    · intro x hx; exact hZ x (Or.inr hx)
  · rintro ⟨hAZ, hBZ⟩ x (hAx | hBx)
    · exact hAZ x hAx
    · exact hBZ x hBx

end Exact.Ground.Order
