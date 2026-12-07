import Exact.Ground.Order.Base.Ring

open Exact.Ground.Order

universe u

/-!
# Exact.Ground.Algebra.Naturality.Invariance.RingArithmetic (Ring Multiples & Cancellation)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapters I & II; Samuel Eilenberg & Saunders Mac Lane (1945), Footnote 2, p. 234.
- **Role:** Pure equational lemmas for characteristic scaling (2*2 = 3+1) and right cancellation.
-/

namespace Exact.Ground.Algebra.Naturality

section RingArithmetic

variable {R : Type u} [CommRing R]

/-- Product of two with one is two. -/
theorem two_mul_one : (1 + 1 : R) * 1 = (1 + 1 : R) := by
  rw [CommRing.mul_comm, CommRing.one_mul]

/-- 2 * 2 = 3 + 1 in any commutative ring. -/
theorem two_mul_two : (1 + 1 : R) * (1 + 1 : R) = ((1 + 1 + 1 : R) + 1 : R) := by
  have hd : (1 + 1 : R) * (1 + 1 : R) = (1 + 1 : R) * 1 + (1 + 1 : R) * 1 := CommRing.left_distrib (1 + 1) 1 1
  rw [hd, two_mul_one, ← CommRing.add_assoc (1 + 1 : R) 1 1]

/-- Scaling by 4 distributes as scaling by 3 plus identity: 4 * b = 3 * b + b. -/
theorem four_smul (b : R) : ((1 + 1 : R) * (1 + 1 : R)) * b = (1 + 1 + 1 : R) * b + b := by
  rw [two_mul_two, CommRing.right_distrib, CommRing.one_mul]

/-- Cancellation of self-addition: b = a + b implies a = 0. -/
theorem cancel_right (a b : R) (h : b = a + b) : a = 0 := by
  have h1 : b - b = (a + b) - b := by rw [← h]
  rw [CommRing.sub_self, CommRing.sub_eq_add_neg, CommRing.add_assoc,
      CommRing.add_right_neg, CommRing.add_zero] at h1
  exact h1.symm

/-- If b = 4 * b, then 3 * b = 0. -/
theorem four_eq_self_implies_three_zero (b : R) (h : b = ((1 + 1 : R) * (1 + 1 : R)) * b) :
    (1 + 1 + 1 : R) * b = 0 := by
  rw [four_smul] at h
  exact cancel_right ((1 + 1 + 1 : R) * b) b h

end RingArithmetic

end Exact.Ground.Algebra.Naturality
