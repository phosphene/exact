import Exact.Ground.Order.Relation.Bridge.MacLane
import Exact.Ground.Order.Relation.RingTheorems

universe u

/-!
# Exact.Ground.Order.Relation.Inversion (Negative Multiplication and Converse Inversion)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3, Exercise 1(c), p. 10.

## Methodological Decomposition
Proves that multiplication by a negative number inverts an inequality (`Rel.converse`).
Decomposed into atomic lemmas: `mul_neg_diff`, `toRel_mul_neg_of_gt`, and the biconditional
inversion `toRel_mul_neg_inversion`.
-/

namespace Exact.Ground.Order

section Inversion

variable {R : Type u} [CommRing R] (P : PositiveCone R)

/-- Ring difference multiplication identity with negation:
    `(a - b) * -c = b * c - a * c`. -/
theorem mul_neg_diff (a b c : R) : (a - b) * -c = b * c - a * c := by
  rw [CommRing.sub_eq_add_neg, CommRing.right_distrib]
  rw [CommRing.neg_mul_neg]
  rw [CommRing.add_comm]
  rw [CommRing.sub_eq_add_neg]
  rw [← CommRing.mul_neg]

/-- Multiplying an inequality by a negative element reverses the relation:
    if `c < 0` and `b < a`, then `ac < bc`. -/
theorem toRel_mul_neg_of_gt (a b c : R) (hc : P.toRel c 0) (hba : P.toRel b a) :
    P.toRel (a * c) (b * c) := by
  dsimp [PositiveCone.toRel, PositiveCone.lt] at hba hc ⊢
  have h_neg_c : P.mem (-c) := by
    have hz : 0 - c = -c := by
      rw [CommRing.sub_eq_add_neg, CommRing.zero_add]
    rw [← hz]
    exact hc
  have h_prod : P.mem ((a - b) * -c) := P.mul_closed hba h_neg_c
  rw [mul_neg_diff] at h_prod
  exact h_prod

/-- Mac Lane § 1.3 Ex. 1(c): Multiplication by a negative number inverts the inequality via Rel.converse. -/
theorem PositiveCone.toRel_mul_neg_inversion (a b c : R) (hc : P.toRel c 0) :
    P.toRel (a * c) (b * c) ↔ Rel.converse P.toRel a b := by
  dsimp [Rel.converse]
  constructor
  · intro hab
    rcases P.trichotomy (a - b) with (hpos | hzero | hneg)
    · exact hpos.1
    · have heq : a = b := by
        have h1 : (a - b) + b = 0 + b := by rw [hzero.2.1]
        rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero] at h1
        exact h1
      subst heq
      dsimp [PositiveCone.toRel, PositiveCone.lt] at hab
      rw [CommRing.sub_self] at hab
      have h_zero_not : ¬ P.mem 0 := by
        rcases P.trichotomy 0 with (h1 | h2 | h3)
        · exact (h1.2.1 rfl).elim
        · exact h2.1
        · exact (h3.2.1 rfl).elim
      exact (h_zero_not hab).elim
    · have h_ba : P.toRel a b := by
        dsimp [PositiveCone.toRel, PositiveCone.lt]
        have h_neg_sub : -(a - b) = b - a := CommRing.neg_sub b a
        rw [← h_neg_sub]
        exact hneg.2.2
      have h_rev := toRel_mul_neg_of_gt P b a c hc h_ba
      have hasymm := PositiveCone.toRel_asymm P hab h_rev
      exact hasymm.elim
  · exact toRel_mul_neg_of_gt P a b c hc

end Inversion

end Exact.Ground.Order
