import Exact.Ground.Order.Relation.Bridge.MacLane
import Exact.Ground.Order.Relation.Compatibility

universe u

/-!
# Exact.Ground.Order.Relation.RingTheorems (Stratum B: Ring Compatibility Theorems)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3, pp. 8–10 and Exercises 1(a), 1(b).
-/

namespace Exact.Ground.Order

section RingTheorems

variable {R : Type u} [CommRing R] (P : PositiveCone R)

/-- Mac Lane § 1.3: Addition to an inequality. -/
theorem PositiveCone.toRel_add_compatible :
    IsAddCompatible P.toRel := by
  intro a b c hab
  dsimp [PositiveCone.toRel, PositiveCone.lt] at hab ⊢
  have h_diff : (b + c) - (a + c) = b - a := by
    rw [CommRing.sub_eq_add_neg, CommRing.neg_add, CommRing.sub_eq_add_neg]
    rw [CommRing.add_assoc, ← CommRing.add_assoc c, CommRing.add_comm c (-a), CommRing.add_assoc (-a), CommRing.add_right_neg, CommRing.add_zero]
  rw [h_diff]
  exact hab

/-- Mac Lane § 1.3 Ex. 1(a): Two-way additive translation invariance. -/
theorem PositiveCone.toRel_add_cancel_compatible :
    IsAddCancelCompatible P.toRel := by
  intro a b c habc
  have h_sub := P.toRel_add_compatible (a + c) (b + c) (-c) habc
  have h_a : (a + c) + -c = a := by
    rw [CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero]
  have h_b : (b + c) + -c = b := by
    rw [CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero]
  rw [h_a, h_b] at h_sub
  exact h_sub

/-- Mac Lane § 1.3: Multiplication of an inequality by a positive element. -/
theorem PositiveCone.toRel_mul_pos_compatible :
    IsMulPosCompatible P.toRel := by
  intro a b c hab hc
  dsimp [PositiveCone.toRel, PositiveCone.lt] at hab hc ⊢
  have hc_pos : P.mem c := by
    have hz : c - 0 = c := by
      rw [CommRing.sub_eq_add_neg]
      have hneg_zero : -(0 : R) = 0 := by
        have h_add := CommRing.add_left_neg (0 : R)
        rw [CommRing.add_zero] at h_add
        exact h_add
      rw [hneg_zero, CommRing.add_zero]
    rw [← hz]
    exact hc
  have h_fact : b * c - a * c = (b - a) * c := by
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.right_distrib, CommRing.neg_mul]
  rw [h_fact]
  exact P.mul_closed hab hc_pos

/-- Mac Lane § 1.3 Ex. 1(b): Subtraction inversion: a - x < a - y ↔ y < x. -/
theorem PositiveCone.toRel_sub_inversion (a x y : R) :
    P.toRel (a - x) (a - y) ↔ P.toRel y x := by
  dsimp [PositiveCone.toRel, PositiveCone.lt]
  have h_diff : (a - y) - (a - x) = x - y := by
    have h1 : (a - y) - (a - x) = (a - y) + -(a - x) := CommRing.sub_eq_add_neg (a - y) (a - x)
    have h2 : -(a - x) = x - a := CommRing.neg_sub x a
    rw [h1, h2]
    rw [CommRing.add_comm (a - y) (x - a)]
    exact CommRing.diff_add_diff y a x
  rw [h_diff]

end RingTheorems

end Exact.Ground.Order
