import Exact.Ground.Order.Base
import Exact.Ground.Order.Relation.Core
import Exact.Ground.Order.Relation.Properties
import Exact.Ground.Order.Relation.Trichotomy
import Exact.Ground.Order.Relation.Compatibility
import Exact.Ground.Order.Relation.Bridge.MacLane

universe u

/-!
# Exact.Ground.Order.Relation.Returnability (The Meserve-Mac Lane Return Bridge)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3, Exercise 8, p. 10.

## Decomposed Pattern
Proves that a detached relation satisfying Stratum A and Stratum B recovers an algebraic
cone `P_R := {a | R 0 a}` without loss of information (`relToPositiveCone_recovers`).
-/

namespace Exact.Ground.Order

section Returnability

variable {R : Type u} [CommRing R] (Rrel : Rel R)

/-- In any commutative ring, `-(0 : R) = 0`. -/
theorem ring_neg_zero : -(0 : R) = 0 := by
  have ha := CommRing.add_left_neg (0 : R)
  rw [CommRing.add_zero] at ha
  exact ha

/-- Birkhoff & Mac Lane [BM41] § 1.3 Ex. 8:
    A relation satisfying Stratum A (Transitivity, Trichotomy) and Stratum B
    (Additive Compatibility, Positive Multiplicative Compatibility) on a CommRing
    induces a valid PositiveCone via unit-evaluation at zero: `P_R := {a | R 0 a}`. -/
def relToPositiveCone (htrans : IsTrans Rrel) (htrich : IsTrichotomous Rrel)
    (hadd : IsAddCompatible Rrel) (hmul : IsMulPosCompatible Rrel) : PositiveCone R where
  mem a := Rrel 0 a
  add_closed {x y} hx hy := by
    have h1 : Rrel (0 + x) (y + x) := hadd 0 y x hy
    rw [CommRing.zero_add, CommRing.add_comm y x] at h1
    exact htrans hx h1
  mul_closed {x y} hx hy := by
    have h1 := hmul 0 y x hy hx
    rw [CommRing.zero_mul, CommRing.mul_comm y x] at h1
    exact h1
  trichotomy x := by
    rcases htrich 0 x with (h1 | h2 | h3)
    · left
      refine ⟨h1.1, ?_, ?_⟩
      · intro heq; subst heq; exact (h1.2.1 rfl).elim
      · intro h_neg
        have h_add : Rrel (0 + x) (-x + x) := hadd 0 (-x) x h_neg
        rw [CommRing.zero_add, CommRing.add_left_neg] at h_add
        have h_loop := htrans h1.1 h_add
        rcases htrich 0 0 with (t1 | t2 | t3)
        · exact (t1.2.1 rfl).elim
        · exact t2.1 h_loop
        · exact (t3.2.1 rfl).elim
    · right; left
      refine ⟨h2.1, h2.2.1.symm, ?_⟩
      · intro h_neg
        have heq := h2.2.1.symm
        subst heq
        rw [ring_neg_zero] at h_neg
        exact h2.1 h_neg
    · right; right
      have h_neg_x : Rrel 0 (-x) := by
        have hx0 := h3.2.2
        have h_shift := hadd x 0 (-x) hx0
        rw [CommRing.add_right_neg, CommRing.zero_add] at h_shift
        exact h_shift
      refine ⟨h3.1, ?_, h_neg_x⟩
      · intro heq; subst heq; exact (h3.2.1 rfl).elim

/-- Mac Lane § 1.3 Ex. 8 Identification Theorem:
    The induced difference relation from `relToPositiveCone` coincides identically with `Rrel`. -/
theorem relToPositiveCone_recovers (htrans : IsTrans Rrel) (htrich : IsTrichotomous Rrel)
    (hadd : IsAddCompatible Rrel) (hmul : IsMulPosCompatible Rrel) (a b : R) :
    (relToPositiveCone Rrel htrans htrich hadd hmul).lt a b ↔ Rrel a b := by
  dsimp [relToPositiveCone, PositiveCone.lt]
  constructor
  · intro h
    have h1 := hadd 0 (b - a) a h
    rw [CommRing.zero_add] at h1
    have h_diff : (b - a) + a = b := by
      rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]
    rw [h_diff] at h1
    exact h1
  · intro hab
    have h1 := hadd a b (-a) hab
    rw [CommRing.add_right_neg] at h1
    have h_sub : b + -a = b - a := (CommRing.sub_eq_add_neg b a).symm
    rw [h_sub] at h1
    exact h1

end Returnability

end Exact.Ground.Order
