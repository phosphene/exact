import Exact.Ground.Order.WellOrdered.Core

universe u

/-!
# Exact.Ground.Order.WellOrdered.Predecessor (Algebra & Order of Immediate Predecessors)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 4, Exercise 1, p. 12.
- **Structural Purpose:** Isolate all ring arithmetic and predecessor order mechanics
  ($m - (m - 1) = 1$, strict descent $m - 1 < m$, successor cancellation $(m - 1) + 1 = m$)
  so that Mathematical Induction in `Induction.lean` has zero algebraic calculation in-line.
-/

namespace Exact.Ground.Order

variable {R : Type u} [CommRing R] (P : PositiveCone R)

/-- Evaluating the difference between an element and its immediate predecessor:
    `m - (m - 1) = 1`. -/
theorem sub_pred_eq_one (m : R) : m - (m - 1) = 1 := by
  have h1 : m - (m - 1) = m + -(m - 1) := CommRing.sub_eq_add_neg m (m - 1)
  have h2 : -(m - 1) = 1 - m := CommRing.neg_sub 1 m
  rw [h1, h2, CommRing.sub_eq_add_neg, CommRing.add_comm 1 (-m)]
  rw [← CommRing.add_assoc m (-m) 1, CommRing.add_right_neg, CommRing.zero_add]

/-- Immediate predecessor cancellation under addition of unity:
    `(m - 1) + 1 = m`. -/
theorem pred_add_one_eq (m : R) : (m - 1) + 1 = m := by
  rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]

/-- Immediate predecessor is strictly less than the element:
    `m - 1 < m`. -/
theorem pred_lt_self (m : R) : P.lt (m - 1) m := by
  dsimp [PositiveCone.lt]
  rw [sub_pred_eq_one]
  exact P.one_pos

/-- Inversion identity for difference from unity:
    `-(m - 1) = 1 - m`. -/
theorem neg_sub_one (m : R) : -(m - 1) = 1 - m :=
  CommRing.neg_sub 1 m

/-- If `m - 1 = 0`, then `m = 1`. -/
theorem eq_one_of_sub_one_eq_zero {m : R} (h : m - 1 = 0) : m = 1 :=
  ((diff_eq_zero_iff 1 m).mp h).symm

end Exact.Ground.Order
