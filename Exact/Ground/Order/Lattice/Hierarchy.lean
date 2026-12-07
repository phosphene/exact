import Exact.Ground.Order.Lattice.Consistency

universe u

/-!
# Exact.Ground.Order.Lattice.Hierarchy (Modular, Distributive, & Boolean Stratification)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 7, Theorem 4 & Exercises 9–13 (pp. 317–319).

## Methodological Role
Formalizes the nested Erlangen hierarchy of lattice structures:
1. Semidistributive inequality (satisfied in all lattices).
2. Modular lattice predicate (self-dual restricted distributivity, §11.7 Ex. 10).
3. Distributive lattice predicate (§11.7 Thm. 4).
4. Boolean lattice structure (bounded distributive complemented lattice, §11.7 Thm. 5).
-/

namespace Exact.Ground.Order

variable {L : Type u} [OrderLattice L]

/-- The fundamental semidistributive inequality holds unconditionally in any OrderLattice:
    `(x ∧ y) ∨ (x ∧ z) ≤ x ∧ (y ∨ z)`. -/
theorem semidistrib_le (x y z : L) :
    OrderLattice.sup (OrderLattice.inf x y) (OrderLattice.inf x z) ≤
    OrderLattice.inf x (OrderLattice.sup y z) := by
  have hm := OrderLattice.inf_is_meet x (OrderLattice.sup y z)
  have hj := OrderLattice.sup_is_join (OrderLattice.inf x y) (OrderLattice.inf x z)
  apply (hj _).2
  constructor
  · apply (hm _).2
    constructor
    · exact isMeet_le_left (OrderLattice.inf_is_meet x y)
    · have h_y_le : y ≤ OrderLattice.sup y z := le_isJoin_left (OrderLattice.sup_is_join y z)
      exact le_trans (isMeet_le_right (OrderLattice.inf_is_meet x y)) h_y_le
  · apply (hm _).2
    constructor
    · exact isMeet_le_left (OrderLattice.inf_is_meet x z)
    · have h_z_le : z ≤ OrderLattice.sup y z := le_isJoin_right (OrderLattice.sup_is_join y z)
      exact le_trans (isMeet_le_right (OrderLattice.inf_is_meet x z)) h_z_le

/-- Modular Lattice: A lattice satisfying `x ≤ z → x ∧ (y ∨ z) = (x ∧ y) ∨ z` (§11.7 Ex. 10). -/
class IsModularLattice (L : Type u) [OrderLattice L] : Prop where
  modular : ∀ x y z : L, x ≤ z →
    OrderLattice.inf x (OrderLattice.sup y z) =
    OrderLattice.sup (OrderLattice.inf x y) z

/-- Distributive Lattice: A lattice satisfying full distributivity of meet over join (§11.7 Thm. 4). -/
class IsDistributiveLattice (L : Type u) [OrderLattice L] : Prop where
  inf_sup_distrib : ∀ x y z : L,
    OrderLattice.inf x (OrderLattice.sup y z) =
    OrderLattice.sup (OrderLattice.inf x y) (OrderLattice.inf x z)

/-- Boolean Lattice: Bounded distributive lattice equipped with complements (§11.7 Thm. 5). -/
class BooleanLattice (B : Type u) extends OrderLattice B, IsDistributiveLattice B where
  bot : B
  top : B
  compl : B → B
  bot_le : ∀ a, bot ≤ a
  le_top : ∀ a, a ≤ top
  inf_compl : ∀ a, OrderLattice.inf a (compl a) = bot
  sup_compl : ∀ a, OrderLattice.sup a (compl a) = top

end Exact.Ground.Order
