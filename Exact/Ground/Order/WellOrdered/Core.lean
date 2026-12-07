import Exact.Ground.Order.Relation

universe u

/-!
# Exact.Ground.Order.WellOrdered.Core (Decomposed Stratum A Relational Primitives)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 4 ("The Well-Ordering Principle", pp. 11–12).
- **Secondary Lineage:** Bruce E. Meserve (1953), § 1-13; G. T. Kneebone (1963), Ch. 7.

## Decomposed Design Pattern
Avoids compound quantifier nesting by decomposing well-ordering into three autonomous concepts:
1. `IsNonemptySub C S`: `C` is a nonempty subcollection of `S`.
2. `IsLeast le C m`: `m` is an element of `C` smaller than or equal to all elements of `C`.
3. `HasLeast le C`: `C` possesses at least one least element.
4. `IsWellOrderedSub le S`: every nonempty subcollection of `S` has a least element.
-/

namespace Exact.Ground.Order

variable {α : Type u}

/-- A subcollection `C` is a nonempty sub-predication of `S`. -/
def IsNonemptySub (C S : α → Prop) : Prop :=
  (∀ x, C x → S x) ∧ (∃ x, C x)

/-- An element `m` is the least element of collection `C` with respect to weak relation `le`. -/
def IsLeast (le : Rel α) (C : α → Prop) (m : α) : Prop :=
  C m ∧ ∀ c, C c → le m c

/-- A collection `C` possesses a least element with respect to `le`. -/
def HasLeast (le : Rel α) (C : α → Prop) : Prop :=
  ∃ m, IsLeast le C m

/-- Formulation 1 (Mac Lane § 1.4):
    `S` is well-ordered if each nonempty subset of `S` contains a smallest member. -/
def IsWellOrderedSub (le : Rel α) (S : α → Prop) : Prop :=
  ∀ C, IsNonemptySub C S → HasLeast le C

/-! ### Structural Theorems of the Core Primitives -/

/-- Downward hereditariness of subcollection containment. -/
theorem isNonemptySub_subset {C S T : α → Prop}
    (hCT : IsNonemptySub C T) (hTS : ∀ x, T x → S x) :
    IsNonemptySub C S :=
  ⟨fun x hx => hTS x (hCT.1 x hx), hCT.2⟩

/-- Mac Lane § 1.4 Exercise 3:
    Any subset of a well-ordered set is well-ordered. -/
theorem isWellOrderedSub_subset {le : Rel α} {S T : α → Prop}
    (hS : IsWellOrderedSub le S) (hTS : ∀ x, T x → S x) :
    IsWellOrderedSub le T :=
  fun C hCT => hS C (isNonemptySub_subset hCT hTS)

/-- Uniqueness of the least element when the relation is antisymmetric. -/
theorem isLeast_unique {le : Rel α} (hanti : IsAntisymm le)
    {C : α → Prop} {m1 m2 : α}
    (h1 : IsLeast le C m1) (h2 : IsLeast le C m2) :
    m1 = m2 :=
  hanti (h1.2 m2 h2.1) (h2.2 m1 h1.1)

end Exact.Ground.Order
