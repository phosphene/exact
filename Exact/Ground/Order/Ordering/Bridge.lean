import Exact.Ground.Order.Ordering.Core
import Exact.Ground.Order.Ordering.Strict

universe u

/-!
# Exact.Ground.Order.Ordering.Bridge (Strict-to-Weak and Weak-to-Strict Functors)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I.3 & Chapter XI.1.

## Methodological Decomposition
1. `ofStrict lt`: generates weak relation `x < y ∨ x = y`.
2. `ofWeak le`: generates strict relation `x ≤ y ∧ x ≠ y`.
3. Round-trip theorems proving bijection on posets.
-/

namespace Exact.Ground.Order

variable {α : Type u}

/-- Induced weak relation from a strict relation: `x ≤ y := x < y ∨ x = y`. -/
def ofStrict (lt : Rel α) : Rel α :=
  fun x y => lt x y ∨ x = y

/-- Induced strict relation from a weak relation: `x < y := x ≤ y ∧ x ≠ y`. -/
def ofWeak (le : Rel α) : Rel α :=
  fun x y => le x y ∧ x ≠ y

/-- Weak relation induced from strict is unconditionally reflexive. -/
theorem ofStrict_refl (lt : Rel α) : IsRefl (ofStrict lt) :=
  fun _ => Or.inr rfl

/-- Weak relation induced from transitive strict is transitive. -/
theorem ofStrict_trans {lt : Rel α} (ht : IsTrans lt) :
    IsTrans (ofStrict lt) := by
  intro x y z hxy hyz
  rcases hxy with h1 | rfl
  · rcases hyz with h2 | rfl
    · left; exact ht h1 h2
    · left; exact h1
  · exact hyz

/-- Strict relation induced from weak is unconditionally irreflexive. -/
theorem ofWeak_irrefl (le : Rel α) : IsIrrefl (ofWeak le) :=
  fun _ hx => hx.2 rfl

/-- Strict relation induced from transitive antisymmetric weak relation is transitive. -/
theorem ofWeak_trans {le : Rel α} (ht : IsTrans le) (ha : IsAntisymm le) :
    IsTrans (ofWeak le) := by
  intro x y z ⟨hxy, hne_xy⟩ ⟨hyz, _⟩
  refine ⟨ht hxy hyz, ?_⟩
  rintro rfl
  have heq := ha hxy hyz
  exact hne_xy heq

/-- Round-trip: `ofWeak (ofStrict lt) = lt` when `lt` is irreflexive. -/
theorem ofWeak_ofStrict_roundtrip {lt : Rel α} (hirr : IsIrrefl lt) :
    ofWeak (ofStrict lt) = lt := by
  funext x y
  apply propext
  constructor
  · rintro ⟨h1 | rfl, hne⟩
    · exact h1
    · exact (hne rfl).elim
  · intro h
    refine ⟨Or.inl h, ?_⟩
    rintro rfl
    exact hirr x h

/-- Round-trip: `ofStrict (ofWeak le) = le` when `le` is reflexive. -/
theorem ofStrict_ofWeak_roundtrip {le : Rel α} (hrefl : IsRefl le) :
    ofStrict (ofWeak le) = le := by
  funext x y
  apply propext
  constructor
  · rintro (⟨h, _⟩ | rfl)
    · exact h
    · exact hrefl x
  · intro h
    by_cases heq : x = y
    · right; exact heq
    · left; exact ⟨h, heq⟩

end Exact.Ground.Order
