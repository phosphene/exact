universe u

/-!
# Exact.Ground.Order.Base.Ring (Minimal Commutative Ring Interface)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I & Chapter II ("Rings and Integral Domains").
-/

namespace Exact.Ground.Order

/-- Minimal Commutative Ring structure with explicit operations. -/
class CommRing (R : Type u) extends Add R, Mul R, Neg R, Sub R, Zero R, One R where
  add_comm : ∀ x y : R, x + y = y + x
  add_assoc : ∀ x y z : R, (x + y) + z = x + (y + z)
  zero_add : ∀ x : R, 0 + x = x
  add_left_neg : ∀ x : R, -x + x = 0
  sub_eq_add_neg : ∀ x y : R, x - y = x + -y
  mul_comm : ∀ x y : R, x * y = y * x
  mul_assoc : ∀ x y z : R, (x * y) * z = x * (y * z)
  one_mul : ∀ x : R, 1 * x = x
  left_distrib : ∀ x y z : R, x * (y + z) = x * y + x * z
  one_ne_zero : (1 : R) ≠ 0

namespace CommRing

variable {R : Type u} [CommRing R]

theorem add_zero (x : R) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_right_neg (x : R) : x + -x = 0 := by
  rw [add_comm, add_left_neg]

theorem mul_one (x : R) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem right_distrib (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_zero (x : R) : x * 0 = 0 := by
  have h : x * 0 + x * 0 = x * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  have h2 : - (x * 0) + (x * 0 + x * 0) = - (x * 0) + (x * 0 + 0) := by rw [h]
  rw [← add_assoc, add_left_neg, zero_add, ← add_assoc, add_left_neg, zero_add] at h2
  exact h2

theorem zero_mul (x : R) : 0 * x = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_neg (x : R) : -(-x) = x := by
  have h : -(-x) + -x = 0 := add_left_neg (-x)
  have h2 : (-(-x) + -x) + x = 0 + x := by rw [h]
  rw [zero_add, add_assoc, add_left_neg, add_zero] at h2
  exact h2

theorem neg_add (x y : R) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0 := by
    rw [add_assoc, ← add_assoc y, add_comm y (-x), add_assoc (-x), add_right_neg, add_zero, add_right_neg]
  have h2 : -(x + y) + ((x + y) + (-x + -y)) = -(x + y) + 0 := by rw [h]
  rw [add_zero, ← add_assoc, add_left_neg, zero_add] at h2
  exact h2.symm

theorem neg_mul (x y : R) : -(x * y) = (-x) * y := by
  have h : x * y + (-x) * y = 0 := by
    rw [← right_distrib, add_right_neg, zero_mul]
  have h2 : -(x * y) + (x * y + (-x) * y) = -(x * y) + 0 := by rw [h]
  rw [add_zero, ← add_assoc, add_left_neg, zero_add] at h2
  exact h2.symm

theorem mul_neg (x y : R) : -(x * y) = x * (-y) := by
  rw [mul_comm x (-y), ← neg_mul, mul_comm]

theorem neg_mul_neg (x y : R) : (-x) * (-y) = x * y := by
  rw [← neg_mul, mul_neg, neg_neg]

theorem sub_self (x : R) : x - x = 0 := by
  rw [sub_eq_add_neg, add_right_neg]

theorem diff_add_diff (a b c : R) : (c - b) + (b - a) = c - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  rw [add_assoc, ← add_assoc (-b), add_left_neg, zero_add]

theorem neg_sub (a b : R) : -(b - a) = a - b := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]

/-- Zero is not one. -/
theorem zero_ne_one : (0 : R) ≠ 1 :=
  fun h => one_ne_zero h.symm

end CommRing

end Exact.Ground.Order
