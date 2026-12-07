import Exact.Ground.Order.Base
import Exact.Ground.Order.Relation.Properties
import Exact.Ground.Order.Relation.Trichotomy

universe u

/-!
# Exact.Ground.Order.Relation.Bridge.Meserve (The Meserve Genetic Forward Bridge)

## Conceptual Genealogy
- **Source:** Bruce E. Meserve (1953), *Fundamental Concepts of Algebra*, § 1-13.
- **Genetic Principle:** Shows how order relations arise from operational base witnesses
  $x + d = y$ or $x \cdot d = y$ without requiring subtraction or additive inverses.
-/

namespace Exact.Ground.Order

section MeserveTrack

variable {M : Type u}

/-- Induced binary relation from an additive order base via Meserve transition witnesses. -/
def AddOrderBase.toRel [Add M] (B : AddOrderBase M) : Rel M :=
  fun a b => ∃ p, B.mem p ∧ b = a + p

theorem AddOrderBase.toRel_trans [Add M] (h_assoc : ∀ x y z : M, (x + y) + z = x + (y + z))
    (B : AddOrderBase M) : IsTrans B.toRel := by
  intro a b c ⟨p, hp, hb⟩ ⟨q, hq, hc⟩
  refine ⟨p + q, B.add_closed hp hq, ?_⟩
  rw [hc, hb, h_assoc]

/-- Induced binary relation from a multiplicative order base. -/
def MulOrderBase.toRel [Mul M] (B : MulOrderBase M) : Rel M :=
  fun a b => ∃ p, B.mem p ∧ b = a * p

theorem MulOrderBase.toRel_trans [Mul M] (h_assoc : ∀ x y z : M, (x * y) * z = x * (y * z))
    (B : MulOrderBase M) : IsTrans B.toRel := by
  intro a b c ⟨p, hp, hb⟩ ⟨q, hq, hc⟩
  refine ⟨p * q, B.mul_closed hp hq, ?_⟩
  rw [hc, hb, h_assoc]

/-- Concrete realization on Nat: additive order base relation is irreflexive. -/
theorem natPositiveAddBase_toRel_irrefl :
    IsIrrefl natPositiveAddBase.toRel := by
  intro a ⟨p, hp, hb⟩
  dsimp [natPositiveAddBase, OrderSubbase.mem] at hp
  omega

/-- Concrete realization on Nat: additive order base relation is asymmetric. -/
theorem natPositiveAddBase_toRel_asymm :
    IsAsymm natPositiveAddBase.toRel := by
  intro a b ⟨p, hp, hb⟩ ⟨q, hq, ha⟩
  dsimp [natPositiveAddBase, OrderSubbase.mem] at hp hq
  omega

/-- Concrete realization on Nat: additive order base relation is trichotomous. -/
theorem natPositiveAddBase_toRel_trichotomous :
    IsTrichotomous natPositiveAddBase.toRel := by
  intro a b
  rcases Nat.lt_trichotomy a b with (hab | rfl | hba)
  · left
    refine ⟨⟨b - a, ?_, ?_⟩, ?_, ?_⟩
    · dsimp [natPositiveAddBase, OrderSubbase.mem]; omega
    · omega
    · intro heq; subst heq; omega
    · intro ⟨q, hq, ha⟩; dsimp [natPositiveAddBase, OrderSubbase.mem] at hq; omega
  · right; left
    refine ⟨?_, rfl, ?_⟩
    · intro ⟨p, hp, hb⟩; dsimp [natPositiveAddBase, OrderSubbase.mem] at hp; omega
    · intro ⟨q, hq, ha⟩; dsimp [natPositiveAddBase, OrderSubbase.mem] at hq; omega
  · right; right
    refine ⟨?_, ?_, ⟨a - b, ?_, ?_⟩⟩
    · intro ⟨p, hp, hb⟩; dsimp [natPositiveAddBase, OrderSubbase.mem] at hp; omega
    · intro heq; subst heq; omega
    · dsimp [natPositiveAddBase, OrderSubbase.mem]; omega
    · omega

end MeserveTrack

end Exact.Ground.Order
