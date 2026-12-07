import Exact.Ground.Order.Base.Ring

universe u

/-!
# Exact.Ground.Order.Base.MacLane (The Mac Lane Algebraic Cone Ground)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3 ("Ordered Domains", pp. 8–10).
- **Postulate Base:** An ordered domain is characterized by a distinguished positive cone $P$.
-/

namespace Exact.Ground.Order

variable {R : Type u} [CommRing R]

/-- Mac Lane § 1.3: An ordered domain contains a subset P of "positive" elements such that:
    1. P is closed under addition.
    2. P is closed under multiplication.
    3. Trichotomy: for any x, exactly one of x ∈ P, x = 0, or -x ∈ P holds. -/
structure PositiveCone (R : Type u) [CommRing R] where
  mem : R → Prop
  add_closed : ∀ {x y : R}, mem x → mem y → mem (x + y)
  mul_closed : ∀ {x y : R}, mem x → mem y → mem (x * y)
  trichotomy : ∀ x : R,
    (mem x ∧ ¬ (x = 0) ∧ ¬ (mem (-x))) ∨
    (¬ (mem x) ∧ x = 0 ∧ ¬ (mem (-x))) ∨
    (¬ (mem x) ∧ ¬ (x = 0) ∧ mem (-x))

namespace PositiveCone

variable (P : PositiveCone R)

/-- Strict difference ordering: `a <_P b ↔ (b - a) ∈ P` ([BM41] § 1.3). -/
def lt (a b : R) : Prop := P.mem (b - a)

/-- Weak difference ordering: `a ≤_P b ↔ (b - a) ∈ P ∨ b = a`. -/
def le (a b : R) : Prop := P.mem (b - a) ∨ b = a

/-- Transitivity of difference ordering is derived directly from ring addition:
    `(c - b) + (b - a) = c - a`. -/
theorem lt_trans {a b c : R} (hab : P.lt a b) (hbc : P.lt b c) : P.lt a c := by
  have h := P.add_closed hbc hab
  rw [CommRing.diff_add_diff] at h
  exact h

/-- Irreflexivity of difference ordering: `a - a = 0 ∉ P` by trichotomy. -/
theorem lt_irrefl (a : R) : ¬ P.lt a a := by
  intro h
  dsimp [lt] at h
  rw [CommRing.sub_self] at h
  rcases P.trichotomy 0 with (h1 | h2 | h3)
  · exact (h1.2.1 rfl).elim
  · exact h2.1 h
  · exact (h3.2.1 rfl).elim

/-- Asymmetry of difference ordering: `b - a ∈ P` and `a - b = -(b - a) ∈ P` violates trichotomy. -/
theorem lt_asymm {a b : R} (hab : P.lt a b) : ¬ P.lt b a := by
  intro hba
  dsimp [lt] at hab hba
  rcases P.trichotomy (b - a) with (hpos | hzero | hneg)
  · have h_not_neg := hpos.2.2
    rw [CommRing.neg_sub] at h_not_neg
    exact h_not_neg hba
  · exact hzero.1 hab
  · exact hneg.1 hab

/-- Mac Lane § 1.3 Theorem 1: The square of any nonzero element is positive. -/
theorem squares_pos {x : R} (hx : x ≠ 0) : P.mem (x * x) := by
  rcases P.trichotomy x with (hpos | hzero | hneg)
  · exact P.mul_closed hpos.1 hpos.1
  · exact (hx hzero.2.1).elim
  · have h1 := P.mul_closed hneg.2.2 hneg.2.2
    rw [CommRing.neg_mul_neg] at h1
    exact h1

/-- Mac Lane § 1.3 Theorem 2: Unity is positive: `1 ∈ P`. -/
theorem one_pos : P.mem (1 : R) := by
  have h_ne : (1 : R) ≠ 0 := fun h => CommRing.zero_ne_one h.symm
  have h_sq := squares_pos P h_ne
  rw [CommRing.mul_one] at h_sq
  exact h_sq

end PositiveCone

end Exact.Ground.Order
