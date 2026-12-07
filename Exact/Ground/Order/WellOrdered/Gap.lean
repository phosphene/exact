import Exact.Ground.Order.WellOrdered.Core

universe u

/-!
# Exact.Ground.Order.WellOrdered.Gap (Mac Lane Theorem 3: The Discrete Gap)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 4, Theorem 3, p. 11.

## Methodological Decomposition
Decomposes Mac Lane's indirect proof of $\neg \exists c, 0 < c < 1$ into atomic, reusable lemmas:
1. `diff_zero`: $x - 0 = x$.
2. `pos_of_gt_zero`: relational strict positivity implies cone membership.
3. `gt_zero_of_pos`: cone membership implies relational strict positivity.
4. `square_pos_of_pos`: $0 < x \implies 0 < x^2$.
5. `square_lt_self_of_lt_one`: $0 < x \land x < 1 \implies x^2 < x$.
6. `square_lt_one_of_lt_one`: $0 < x \land x < 1 \implies x^2 < 1$.
7. `no_element_between_zero_and_one`: Climax indirect contradiction.
-/

namespace Exact.Ground.Order

variable {R : Type u} [CommRing R] (P : PositiveCone R)

/-- Ring difference from zero evaluates to identity. -/
theorem diff_zero (x : R) : x - 0 = x := by
  rw [CommRing.sub_eq_add_neg]
  have hneg_zero : -(0 : R) = 0 := by
    have ha := CommRing.add_left_neg (0 : R)
    rw [CommRing.add_zero] at ha; exact ha
  rw [hneg_zero, CommRing.add_zero]

/-- Strict inequality `0 < x` implies cone membership `x ∈ P`. -/
theorem pos_of_gt_zero {x : R} (hx : P.lt 0 x) : P.mem x := by
  dsimp [PositiveCone.lt] at hx
  rw [diff_zero] at hx
  exact hx

/-- Cone membership `x ∈ P` implies strict inequality `0 < x`. -/
theorem gt_zero_of_pos {x : R} (hx : P.mem x) : P.lt 0 x := by
  dsimp [PositiveCone.lt]
  rw [diff_zero]
  exact hx

/-- The square of a strictly positive element is strictly positive. -/
theorem square_gt_zero {x : R} (hx : P.lt 0 x) : P.lt 0 (x * x) :=
  gt_zero_of_pos P (P.mul_closed (pos_of_gt_zero P hx) (pos_of_gt_zero P hx))

/-- Square contraction: if `0 < x < 1`, then `x² < x`. -/
theorem square_lt_self {x : R} (hx0 : P.lt 0 x) (hx1 : P.lt x 1) :
    P.lt (x * x) x := by
  have h_mul : P.toRel (x * x) (1 * x) :=
    P.toRel_mul_pos_compatible x 1 x hx1 hx0
  rw [CommRing.one_mul] at h_mul
  exact h_mul

/-- Transitive descent: if `0 < x < 1`, then `x² < 1`. -/
theorem square_lt_one {x : R} (hx0 : P.lt 0 x) (hx1 : P.lt x 1) :
    P.lt (x * x) 1 :=
  P.lt_trans (square_lt_self P hx0 hx1) hx1

/-- Predicate for the open unit interval $(0, 1)$. -/
def UnitInterval (x : R) : Prop :=
  P.lt 0 x ∧ P.lt x 1

/-- If $x \in (0, 1)$, then $x^2 \in (0, 1)$. -/
theorem square_in_unitInterval {x : R} (hx : UnitInterval P x) :
    UnitInterval P (x * x) :=
  ⟨square_gt_zero P hx.1, square_lt_one P hx.1 hx.2⟩

/-- Mac Lane § 1.4 Theorem 3:
    In any ordered domain where the positive cone `P` is well-ordered,
    there is no element between 0 and 1. -/
theorem no_element_between_zero_and_one
    (h_wo : IsWellOrderedSub (Rel.toWeak P.toRel) P.mem) :
    ¬ ∃ c : R, UnitInterval P c := by
  rintro ⟨c, hc⟩
  have h_sub : ∀ x, UnitInterval P x → P.mem x :=
    fun x hx => pos_of_gt_zero P hx.1
  rcases h_wo (UnitInterval P) ⟨h_sub, ⟨c, hc⟩⟩ with ⟨m, hm_least⟩
  have hm_in := hm_least.1
  have hm2_in := square_in_unitInterval P hm_in
  have hm2_lt_m := square_lt_self P hm_in.1 hm_in.2
  rcases hm_least.2 (m * m) hm2_in with h_lt | h_eq
  · exact P.lt_asymm h_lt hm2_lt_m
  · have h_symm : m * m = m := h_eq.symm
    rw [h_symm] at hm2_lt_m
    exact P.lt_irrefl m hm2_lt_m

end Exact.Ground.Order
