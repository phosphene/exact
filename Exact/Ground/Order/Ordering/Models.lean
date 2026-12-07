import Exact.Ground.Order.Ordering.Core

/-!
# Exact.Ground.Order.Ordering.Models (Organic Boundary Models: Nat vs. Int Divisibility)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), Chapter I & XI;
  G. T. Kneebone (1963), Ch. 7.

## Mathematical Role
Contrasts divisibility on `Nat` (which satisfies `Poset` but fails totality) with
divisibility on `Int` (which satisfies `Preorder` but provably fails `Poset`).
-/

namespace Exact.Ground.Order

/-! ### Model 1: Divisibility on Nat (Non-Linear Poset) -/

/-- Divisibility relation on Nat: `a ∣ b ↔ ∃ k, b = a * k`. -/
def natDvd (a b : Nat) : Prop :=
  ∃ k, b = a * k

/-- Divisibility on Nat is reflexive. -/
theorem natDvd_refl : IsRefl (α := Nat) natDvd :=
  fun a => ⟨1, (Nat.mul_one a).symm⟩

/-- Divisibility on Nat is transitive. -/
theorem natDvd_trans : IsTrans (α := Nat) natDvd := by
  intro a _ _ ⟨k, hk⟩ ⟨l, hl⟩
  subst hk; subst hl
  refine ⟨k * l, ?_⟩
  rw [Nat.mul_assoc]

/-- Divisibility on Nat is not total: neither 2 divides 3 nor 3 divides 2. -/
theorem natDvd_not_total : ¬ IsTotal (α := Nat) natDvd := by
  intro h
  rcases h 2 3 with ⟨k, hk⟩ | ⟨l, hl⟩
  · omega
  · omega

/-! ### Model 2: Divisibility on Int (Preorder failing Poset) -/

/-- Divisibility relation on Int: `a ∣ b ↔ ∃ k, b = a * k`. -/
def intDvd (a b : Int) : Prop :=
  ∃ k, b = a * k

/-- Divisibility on Int is reflexive. -/
theorem intDvd_refl : IsRefl (α := Int) intDvd :=
  fun a => ⟨1, by rw [Int.mul_one]⟩

/-- Divisibility on Int is transitive. -/
theorem intDvd_trans : IsTrans (α := Int) intDvd := by
  intro a _ _ ⟨k, hk⟩ ⟨l, hl⟩
  subst hk; subst hl
  refine ⟨k * l, ?_⟩
  rw [Int.mul_assoc]

/-- Divisibility on Int forms a valid Preorder. -/
@[instance_reducible] def intDvdPreorder : Preorder Int where
  toLE := ⟨intDvd⟩
  refl := intDvd_refl
  trans := intDvd_trans

/-- Boundary Obstruction: Divisibility on Int provably FAILS antisymmetry
    because 2 and -2 divide each other yet 2 ≠ -2. -/
theorem intDvd_not_antisymm : ¬ IsAntisymm (α := Int) intDvd := by
  intro h
  have h1 : intDvd 2 (-2) := ⟨-1, rfl⟩
  have h2 : intDvd (-2) 2 := ⟨-1, rfl⟩
  have heq : (2 : Int) = -2 := h h1 h2
  revert heq
  decide

end Exact.Ground.Order
