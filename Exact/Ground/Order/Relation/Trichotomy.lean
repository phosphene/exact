import Exact.Ground.Order.Relation.Properties

universe u

/-!
# Exact.Ground.Order.Relation.Trichotomy (Stratum A: Trichotomy and Linearity)

## Conceptual Genealogy
- **Source:** Saunders Mac Lane & Garrett Birkhoff (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3 ("Ordered Domains", p. 8).

## Stratum A Purity
Formalizes trichotomy as an exhaustive disjoint partition of pairs.
Derives irreflexivity, asymmetry, totality of the weak closure, and converse invariance.
-/

namespace Exact.Ground.Order

/-- Mac Lane § 1.3: "Law of trichotomy: For any a and b, one and only one of the
    relations a < b, a = b, or a > b holds."
    Formalized constructively as an exhaustive disjoint partition of pairs. -/
def IsTrichotomous {α : Type u} (R : Rel α) : Prop :=
  ∀ x y, (R x y ∧ ¬ (x = y) ∧ ¬ R y x) ∨
         (¬ R x y ∧ x = y ∧ ¬ R y x) ∨
         (¬ R x y ∧ ¬ (x = y) ∧ R y x)

/-- Duality: trichotomy is preserved under relational converse. -/
theorem converse_trichotomous {α : Type u} {R : Rel α} (h : IsTrichotomous R) :
    IsTrichotomous (Rel.converse R) := by
  intro x y
  have h_yx := h y x
  rcases h_yx with (h1 | h2 | h3)
  · left
    exact ⟨h1.1, fun heq => h1.2.1 heq.symm, h1.2.2⟩
  · right; left
    exact ⟨h2.1, h2.2.1.symm, h2.2.2⟩
  · right; right
    exact ⟨h3.1, fun heq => h3.2.1 heq.symm, h3.2.2⟩

/-- Mac Lane § 1.3: Trichotomy implies irreflexivity. -/
theorem trichotomous_irrefl {α : Type u} {R : Rel α} (h : IsTrichotomous R) :
    IsIrrefl R := by
  intro x hx
  rcases h x x with (h1 | h2 | h3)
  · exact h1.2.1 rfl
  · exact h2.1 hx
  · exact h3.2.1 rfl

/-- Mac Lane § 1.3: Trichotomy implies asymmetry. -/
theorem trichotomous_asymm {α : Type u} {R : Rel α} (h : IsTrichotomous R) :
    IsAsymm R := by
  intro x y hxy hyx
  rcases h x y with (h1 | h2 | h3)
  · exact h1.2.2 hyx
  · exact h2.1 hxy
  · exact h3.1 hxy

/-- Mac Lane § 1.3: The weak relation `a ≤ b` is unconditionally reflexive. -/
theorem toWeak_refl {α : Type u} (R : Rel α) :
    IsRefl (Rel.toWeak R) := by
  intro x
  right
  rfl

/-- Mac Lane § 1.3: If strict relation `<` is transitive, its weak counterpart `≤` is transitive. -/
theorem toWeak_trans {α : Type u} {R : Rel α} (ht : IsTrans R) :
    IsTrans (Rel.toWeak R) := by
  intro x y z hxy hyz
  rcases hxy with h1 | rfl
  · rcases hyz with h2 | rfl
    · left; exact ht h1 h2
    · left; exact h1
  · exact hyz

/-- If strict relation `<` is asymmetric, weak relation `≤` is antisymmetric. -/
theorem toWeak_antisymm {α : Type u} {R : Rel α} (hasymm : IsAsymm R) :
    IsAntisymm (Rel.toWeak R) := by
  intro x y hxy hyx
  rcases hxy with h1 | rfl
  · rcases hyx with h2 | rfl
    · exact (hasymm h1 h2).elim
    · rfl
  · rfl

/-- If strict relation `<` is trichotomous, weak relation `≤` is total. -/
theorem toWeak_total {α : Type u} {R : Rel α} (htrich : IsTrichotomous R) :
    IsTotal (Rel.toWeak R) := by
  intro x y
  rcases htrich x y with (h1 | h2 | h3)
  · left; left; exact h1.1
  · left; right; exact h2.2.1
  · right; left; exact h3.2.2

end Exact.Ground.Order
