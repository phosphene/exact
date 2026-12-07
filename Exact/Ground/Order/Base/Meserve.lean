universe u

/-!
# Exact.Ground.Order.Base.Meserve (The Meserve Operational Genetic Substrate)

## Conceptual Genealogy
- **Source:** Bruce E. Meserve (1953), *Fundamental Concepts of Algebra*, § 1-13.
- **Genetic Principle:** Shows how order relations arise from operational base witnesses
  $x + d = y$ or $x \cdot d = y$ on semigroups and monoids without subtraction or inverses.
-/

namespace Exact.Ground.Order

variable {M : Type u}

/-- An unclosed subbase: a predicate identifying candidate positive steps. -/
structure OrderSubbase (M : Type u) where
  mem : M → Prop

/-- Step relation induced by an unclosed additive subbase: `a <_S b := ∃ p ∈ S, a + p = b`. -/
def OrderSubbase.stepAdd [Add M] (S : OrderSubbase M) (a b : M) : Prop :=
  ∃ p, S.mem p ∧ b = a + p

/-- Step relation induced by an unclosed multiplicative subbase: `a <_S b := ∃ p ∈ S, a * p = b`. -/
def OrderSubbase.stepMul [Mul M] (S : OrderSubbase M) (a b : M) : Prop :=
  ∃ p, S.mem p ∧ b = a * p

/-- An additive `OrderBase` on a carrier `M` is a distinguished subset `mem`
    closed under addition: `∀ x y ∈ mem, x + y ∈ mem` (Meserve § 1-13 Postulate A). -/
structure AddOrderBase (M : Type u) [Add M] where
  mem : M → Prop
  add_closed : ∀ {x y : M}, mem x → mem y → mem (x + y)

/-- A multiplicative `OrderBase` on a carrier `M` is a distinguished subset `mem`
    closed under multiplication: `∀ x y ∈ mem, x * y ∈ mem` (Meserve § 1-13 Postulate M). -/
structure MulOrderBase (M : Type u) [Mul M] where
  mem : M → Prop
  mul_closed : ∀ {x y : M}, mem x → mem y → mem (x * y)

/-- Strict ordering induced by an additive base: `a <_B b := ∃ p ∈ B, b = a + p`. -/
def AddOrderBase.lt [Add M] (B : AddOrderBase M) (a b : M) : Prop :=
  ∃ p, B.mem p ∧ b = a + p

/-- Weak ordering induced by an additive base: `a ≤_B b := a <_B b ∨ b = a`. -/
def AddOrderBase.le [Add M] (B : AddOrderBase M) (a b : M) : Prop :=
  B.lt a b ∨ b = a

/-- Strict ordering induced by a multiplicative base: `a <_B b := ∃ p ∈ B, b = a * p`. -/
def MulOrderBase.lt [Mul M] (B : MulOrderBase M) (a b : M) : Prop :=
  ∃ p, B.mem p ∧ b = a * p

/-- Weak ordering induced by a multiplicative base: `a ≤_B b := a <_B b ∨ b = a`. -/
def MulOrderBase.le [Mul M] (B : MulOrderBase M) (a b : M) : Prop :=
  B.lt a b ∨ b = a

/-- Transitivity of additive base ordering derived from associativity and closure. -/
theorem AddOrderBase.lt_trans [Add M] (h_assoc : ∀ x y z : M, (x + y) + z = x + (y + z))
    (B : AddOrderBase M) {a b c : M} (hab : B.lt a b) (hbc : B.lt b c) :
    B.lt a c := by
  rcases hab with ⟨p, hp, rfl⟩
  rcases hbc with ⟨q, hq, rfl⟩
  refine ⟨p + q, B.add_closed hp hq, ?_⟩
  rw [h_assoc]

/-- Transitivity of multiplicative base ordering derived from associativity and closure. -/
theorem MulOrderBase.lt_trans [Mul M] (h_assoc : ∀ x y z : M, (x * y) * z = x * (y * z))
    (B : MulOrderBase M) {a b c : M} (hab : B.lt a b) (hbc : B.lt b c) :
    B.lt a c := by
  rcases hab with ⟨p, hp, rfl⟩
  rcases hbc with ⟨q, hq, rfl⟩
  refine ⟨p * q, B.mul_closed hp hq, ?_⟩
  rw [h_assoc]

/-- Reflexivity of weak additive base ordering. -/
theorem AddOrderBase.le_refl [Add M] (B : AddOrderBase M) (a : M) : B.le a a :=
  Or.inr rfl

/-- Reflexivity of weak multiplicative base ordering. -/
theorem MulOrderBase.le_refl [Mul M] (B : MulOrderBase M) (a : M) : B.le a a :=
  Or.inr rfl

end Exact.Ground.Order
