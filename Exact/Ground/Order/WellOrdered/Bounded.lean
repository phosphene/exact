import Exact.Ground.Order.WellOrdered.Core

universe u

/-!
# Exact.Ground.Order.WellOrdered.Bounded (Lower and Upper Bounds on Ordered Sets)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 4, Exercise 5, p. 12.
- **Structural Purpose:** Pure relational notions of lower and upper bounds, and greatest
  elements, establishing the dual interface for bounded sets.
-/

namespace Exact.Ground.Order

variable {α : Type u}

/-- An element `b` is a lower bound of set `S` with respect to weak relation `le`. -/
def HasLowerBound (le : Rel α) (S : α → Prop) (b : α) : Prop :=
  ∀ x, S x → le b x

/-- An element `b` is an upper bound of set `S` with respect to weak relation `le`. -/
def HasUpperBound (le : Rel α) (S : α → Prop) (b : α) : Prop :=
  ∀ x, S x → le x b

/-- An element `m` is the greatest element of collection `C` with respect to weak relation `le`. -/
def IsGreatest (le : Rel α) (C : α → Prop) (m : α) : Prop :=
  C m ∧ ∀ c, C c → le c m

/-- A collection `C` possesses a greatest element with respect to `le`. -/
def HasGreatest (le : Rel α) (C : α → Prop) : Prop :=
  ∃ m, IsGreatest le C m

/-- Order Duality: An upper bound with respect to `le` is a lower bound
    with respect to `Rel.converse le`. -/
theorem upperBound_iff_lowerBound_converse (le : Rel α) (S : α → Prop) (b : α) :
    HasUpperBound le S b ↔ HasLowerBound (Rel.converse le) S b := by
  rfl

/-- Order Duality: The greatest element with respect to `le` is the least element
    with respect to `Rel.converse le`. -/
theorem greatest_iff_least_converse (le : Rel α) (C : α → Prop) (m : α) :
    IsGreatest le C m ↔ IsLeast (Rel.converse le) C m := by
  rfl

/-- Uniqueness of the greatest element under antisymmetry. -/
theorem isGreatest_unique {le : Rel α} (hanti : IsAntisymm le)
    {C : α → Prop} {m1 m2 : α}
    (h1 : IsGreatest le C m1) (h2 : IsGreatest le C m2) :
    m1 = m2 :=
  hanti (h2.2 m1 h1.1) (h1.2 m2 h2.1)

end Exact.Ground.Order
