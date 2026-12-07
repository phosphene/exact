import Exact.Ground.Order.Lattice.Universal

universe u

/-!
# Exact.Ground.Order.Lattice.Realizations.Obstructions (Negative Sentinels: Bowtie Poset)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 7, Exercise 2 (p. 318).

## Methodological Role
Formalizes the classic 4-element "bowtie" poset {a1, a2, b1, b2} where ai < bj for all i,j.
Proves that a partial order can have minimal upper bounds for a pair without admitting
a least upper bound (join), demonstrating that `Poset` does not imply `Lattice`.
-/

namespace Exact.Ground.Order

/-- The 4-element carrier of the bowtie poset. -/
inductive Bowtie : Type
  | a1 | a2 | b1 | b2
  deriving DecidableEq

namespace Bowtie

/-- Weak order relation on the bowtie poset:
    reflexive identity plus a1, a2 ≤ b1, b2. -/
def le : Bowtie → Bowtie → Prop
  | a1, a1 => True
  | a2, a2 => True
  | b1, b1 => True
  | b2, b2 => True
  | a1, b1 => True
  | a1, b2 => True
  | a2, b1 => True
  | a2, b2 => True
  | _, _ => False

instance : LE Bowtie where
  le := Bowtie.le

theorem le_refl (x : Bowtie) : x ≤ x := by
  cases x <;> trivial

theorem le_antisymm ⦃x y : Bowtie⦄ : x ≤ y → y ≤ x → x = y := by
  cases x <;> cases y <;> intros h1 h2 <;> first | rfl | contradiction

theorem le_trans ⦃x y z : Bowtie⦄ : x ≤ y → y ≤ z → x ≤ z := by
  cases x <;> cases y <;> cases z <;> intros h1 h2 <;> first | trivial | contradiction

instance : Poset Bowtie where
  refl := le_refl
  trans := le_trans
  antisymm := le_antisymm

/-- Negative Sentinel (BM41 §11.7 Ex. 2): The pair (a1, a2) has no join in Bowtie. -/
theorem bowtie_no_join : ¬ ∃ j : Bowtie, IsJoin a1 a2 j := by
  rintro ⟨j, hj⟩
  have ha1 : a1 ≤ j := le_isJoin_left hj
  have ha2 : a2 ≤ j := le_isJoin_right hj
  cases j with
  | a1 => contradiction
  | a2 => contradiction
  | b1 =>
    have hb2 : b1 ≤ b2 := isJoin_factor hj (by trivial) (by trivial)
    contradiction
  | b2 =>
    have hb1 : b2 ≤ b1 := isJoin_factor hj (by trivial) (by trivial)
    contradiction

end Bowtie

end Exact.Ground.Order
