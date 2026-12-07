import Exact.Ground.Order.Relation.Properties
import Exact.Ground.Order.Relation.Trichotomy

/-!
# Exact.Ground.Order.Relation.Boundary (Stratum B Independence & Boundary Models)

## Conceptual Insight
The Hilbertian Boundary Model proves that Stratum B (Operational Compatibility) is strictly
logically independent of Stratum A (Relational Structure).
A relation can satisfy all Stratum A properties (transitivity, irreflexivity, asymmetry,
trichotomy) yet provably fail additive compatibility.
-/

namespace Exact.Ground.Order

section BoundaryCounterModel

/-- Permutation ranking swapping elements 1 and 2 on `Nat`. -/
def rankNat : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | k + 3 => k + 3

/-- Injectivity of the rankNat permutation. -/
theorem rankNat_injective : ∀ a b : Nat, rankNat a = rankNat b → a = b
  | 0, 0, _ => rfl
  | 0, 1, h => by contradiction
  | 0, 2, h => by contradiction
  | 0, _ + 3, h => by dsimp [rankNat] at h; omega
  | 1, 0, h => by contradiction
  | 1, 1, _ => rfl
  | 1, 2, h => by contradiction
  | 1, _ + 3, h => by dsimp [rankNat] at h; omega
  | 2, 0, h => by contradiction
  | 2, 1, h => by contradiction
  | 2, 2, _ => rfl
  | 2, _ + 3, h => by dsimp [rankNat] at h; omega
  | _ + 3, 0, h => by dsimp [rankNat] at h; omega
  | _ + 3, 1, h => by dsimp [rankNat] at h; omega
  | _ + 3, 2, h => by dsimp [rankNat] at h; omega
  | _ + 3, _ + 3, h => by dsimp [rankNat] at h; omega

/-- Strict relation induced by the swapped ranking. -/
def swappedLt (a b : Nat) : Prop :=
  rankNat a < rankNat b

/-- `swappedLt` is transitive. -/
theorem swappedLt_trans : IsTrans swappedLt := by
  intro a b c hab hbc; dsimp [swappedLt] at hab hbc ⊢; omega

/-- `swappedLt` is irreflexive. -/
theorem swappedLt_irrefl : IsIrrefl swappedLt := by
  intro a ha; dsimp [swappedLt] at ha; omega

/-- `swappedLt` is asymmetric. -/
theorem swappedLt_asymm : IsAsymm swappedLt := by
  intro a b hab hba; dsimp [swappedLt] at hab hba; omega

/-- `swappedLt` is trichotomous. -/
theorem swappedLt_trichotomous : IsTrichotomous swappedLt := by
  intro a b
  dsimp [swappedLt]
  rcases Nat.lt_trichotomy (rankNat a) (rankNat b) with (hab | heq | hba)
  · left
    refine ⟨hab, ?_, ?_⟩
    · intro h; subst h; omega
    · intro h; omega
  · right; left
    have heq_ab := rankNat_injective a b heq
    refine ⟨?_, heq_ab, ?_⟩
    · intro h; omega
    · intro h; omega
  · right; right
    refine ⟨?_, ?_, hba⟩
    · intro h; omega
    · intro h; subst h; omega

/-- Hilbertian Boundary Contract: A relation can satisfy ALL Stratum A properties
    (transitivity, irreflexivity, asymmetry, trichotomy) yet provably FAIL additive
    compatibility, demonstrating the strict logical independence of Stratum B. -/
theorem swappedLt_not_add_compatible :
    ¬ (∀ a b c : Nat, swappedLt a b → swappedLt (a + c) (b + c)) := by
  intro hadd
  have h21 : swappedLt 2 1 := by
    dsimp [swappedLt, rankNat]; decide
  have h32 := hadd 2 1 1 h21
  dsimp [swappedLt, rankNat] at h32
  revert h32; decide

end BoundaryCounterModel

end Exact.Ground.Order
