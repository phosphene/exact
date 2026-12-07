import Exact.Ground.Order.Base
import Exact.Ground.Order.Relation.Properties
import Exact.Ground.Order.Relation.Trichotomy

universe u

/-!
# Exact.Ground.Order.Relation.Bridge.MacLane (The Mac Lane Algebraic Cone Forward Bridge)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3 ("Ordered Domains", pp. 8–10).
- **Cone Principle:** Derives order relations from a positive cone via difference:
  $a < b \iff b - a \in P$.
-/

namespace Exact.Ground.Order

section MacLaneTrack

variable {R : Type u} [CommRing R] (P : PositiveCone R)

/-- Transition: From a positive cone, derive the strict forward relation:
    `a < b := b - a ∈ P`. -/
def PositiveCone.toRel : Rel R :=
  fun a b => P.lt a b

/-- Difference equality to zero iff elements are equal. -/
theorem diff_eq_zero_iff (a b : R) : b - a = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (b - a) + a = 0 + a := by rw [h]
    rw [CommRing.zero_add] at h1
    rw [CommRing.sub_eq_add_neg] at h1
    rw [CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero] at h1
    exact h1.symm
  · rintro rfl
    exact CommRing.sub_self a

/-- Mac Lane § 1.3: Transitivity of `<` deduced from closure under addition. -/
theorem PositiveCone.toRel_trans :
    IsTrans P.toRel := by
  intro a b c hab hbc
  exact P.lt_trans hab hbc

/-- Irreflexivity of `P.toRel`. -/
theorem PositiveCone.toRel_irrefl :
    IsIrrefl P.toRel := by
  intro a ha
  exact P.lt_irrefl a ha

/-- Asymmetry of `P.toRel`. -/
theorem PositiveCone.toRel_asymm :
    IsAsymm P.toRel := by
  intro a b hab
  exact P.lt_asymm hab

/-- Mac Lane § 1.3: Trichotomy of `<` deduced from cone trichotomy. -/
theorem PositiveCone.toRel_trichotomous :
    IsTrichotomous P.toRel := by
  intro a b
  rcases P.trichotomy (b - a) with (hpos | hzero | hneg)
  · left
    refine ⟨hpos.1, ?_, ?_⟩
    · intro heq
      subst heq
      have hz : a - a = 0 := CommRing.sub_self a
      have hne := hpos.2.1
      exact hne hz
    · intro hba
      exact P.lt_asymm hpos.1 hba
  · right; left
    have heq : a = b := (diff_eq_zero_iff a b).mp hzero.2.1
    refine ⟨?_, heq, ?_⟩
    · intro hab
      have hnot : ¬ P.mem (b - a) := hzero.1
      exact hnot hab
    · intro hba
      have heq_ba : a - b = 0 := (diff_eq_zero_iff b a).mpr heq.symm
      have h_neg_sub : -(b - a) = a - b := CommRing.neg_sub a b
      have hnot_neg : ¬ P.mem (-(b - a)) := hzero.2.2
      rw [h_neg_sub] at hnot_neg
      exact hnot_neg hba
  · right; right
    have hba_pos : P.mem (a - b) := by
      have hneg_sub : -(b - a) = a - b := CommRing.neg_sub a b
      rw [← hneg_sub]
      exact hneg.2.2
    refine ⟨?_, ?_, hba_pos⟩
    · intro hab
      exact P.lt_asymm hba_pos hab
    · intro heq
      subst heq
      have hz : a - a = 0 := CommRing.sub_self a
      have hne := hneg.2.1
      exact hne hz

end MacLaneTrack

end Exact.Ground.Order
