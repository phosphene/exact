import Exact.Ground.Order.Base
import Exact.Ground.Order.Relation.Bridge.MacLane

universe u

/-!
# Exact.Ground.Order.Relation.Integral (Zero-Divisor Deduction from Positive Cones)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3, Exercise 10, p. 10.

## Decomposed Pattern
Proves that in any ordered domain, zero divisors do not exist (cancellation law holds).
Factors the proof into atomic lemmas: `neg_zero_eq`, `mem_or_neg_mem_of_ne_zero`,
`not_mem_zero`, and `positiveCone_no_zero_divisors`.
-/

namespace Exact.Ground.Order

variable {R : Type u} [CommRing R]

/-- In any commutative ring, `-(0 : R) = 0`. -/
theorem neg_zero_eq : -(0 : R) = 0 := by
  have ha := CommRing.add_left_neg (0 : R)
  rw [CommRing.add_zero] at ha
  exact ha

/-- Any nonzero element in an ordered domain has either `x ∈ P` or `-x ∈ P`. -/
theorem mem_or_neg_mem_of_ne_zero (P : PositiveCone R) {x : R} (hx : x ≠ 0) :
    P.mem x ∨ P.mem (-x) := by
  rcases P.trichotomy x with (h1 | h2 | h3)
  · left; exact h1.1
  · exact (hx h2.2.1).elim
  · right; exact h3.2.2

/-- Zero cannot belong to any positive cone. -/
theorem not_mem_zero (P : PositiveCone R) : ¬ P.mem 0 := by
  rcases P.trichotomy 0 with (h1 | h2 | h3)
  · exact (h1.2.1 rfl).elim
  · exact h2.1
  · exact (h3.2.1 rfl).elim

/-- Helper for zero divisor contradiction on positive elements. -/
theorem zero_divisor_pos_pos (P : PositiveCone R) {x y : R} (hx : P.mem x) (hy : P.mem y) (h : x * y = 0) : False := by
  have hp := P.mul_closed hx hy
  rw [h] at hp
  exact not_mem_zero P hp

/-- Helper for zero divisor contradiction on positive-negative elements. -/
theorem zero_divisor_pos_neg (P : PositiveCone R) {x y : R} (hx : P.mem x) (hy : P.mem (-y)) (h : x * y = 0) : False := by
  have hp := P.mul_closed hx hy
  rw [← CommRing.mul_neg, h, neg_zero_eq] at hp
  exact not_mem_zero P hp

/-- Helper for zero divisor contradiction on negative-positive elements. -/
theorem zero_divisor_neg_pos (P : PositiveCone R) {x y : R} (hx : P.mem (-x)) (hy : P.mem y) (h : x * y = 0) : False := by
  have hp := P.mul_closed hx hy
  rw [← CommRing.neg_mul, h, neg_zero_eq] at hp
  exact not_mem_zero P hp

/-- Helper for zero divisor contradiction on negative-negative elements. -/
theorem zero_divisor_neg_neg (P : PositiveCone R) {x y : R} (hx : P.mem (-x)) (hy : P.mem (-y)) (h : x * y = 0) : False := by
  have hp := P.mul_closed hx hy
  rw [CommRing.neg_mul_neg, h] at hp
  exact not_mem_zero P hp

/-- Mac Lane § 1.3 Ex. 10: In any commutative ring with a PositiveCone,
    zero divisors do not exist (integral domain property holds). -/
theorem positiveCone_no_zero_divisors (P : PositiveCone R) (x y : R) (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  rcases Classical.em (x = 0) with rfl | hx
  · left; rfl
  · rcases Classical.em (y = 0) with rfl | hy
    · right; rfl
    · exfalso
      rcases mem_or_neg_mem_of_ne_zero P hx with hx_pos | hx_neg
      · rcases mem_or_neg_mem_of_ne_zero P hy with hy_pos | hy_neg
        · exact zero_divisor_pos_pos P hx_pos hy_pos h
        · exact zero_divisor_pos_neg P hx_pos hy_neg h
      · rcases mem_or_neg_mem_of_ne_zero P hy with hy_pos | hy_neg
        · exact zero_divisor_neg_pos P hx_neg hy_pos h
        · exact zero_divisor_neg_neg P hx_neg hy_neg h

end Exact.Ground.Order
