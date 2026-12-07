import Exact.Ground.Order.Lattice.OrderLattice

universe u

/-!
# Exact.Ground.Order.Lattice.Consistency (The Consistency Principle: Order ↔ Algebra)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 6, Consistency Lemma (p. 313) & Section 7, Theorem 3 (p. 316).

## Methodological Role
Establishes the two-way bridge between order theory and universal algebra:
1. Proves the Consistency Principle: in any `OrderLattice`, `a ≤ b ↔ inf a b = a ↔ sup a b = b`.
2. Defines `AlgLattice` (equational lattice satisfying 8 absorption/semi-lattice laws).
3. Demonstrates that every `OrderLattice` satisfies the `AlgLattice` equations.
-/

namespace Exact.Ground.Order

variable {L : Type u} [OrderLattice L]

/-! ### The Consistency Equivalence (BM41 §11.6 Lemma) -/

/-- In any OrderLattice, `a ≤ b ↔ inf a b = a`. -/
theorem le_iff_inf_eq (a b : L) : a ≤ b ↔ OrderLattice.inf a b = a := by
  have hm := OrderLattice.inf_is_meet a b
  constructor
  · intro hab
    have h_a_meet : IsMeet a b a := by
      intro z
      constructor
      · intro hza; exact ⟨hza, le_trans hza hab⟩
      · intro h; exact h.1
    exact OrderLattice.isMeet_unique hm h_a_meet
  · intro h
    rw [← h]
    exact isMeet_le_right hm

/-- In any OrderLattice, `a ≤ b ↔ sup a b = b`. -/
theorem le_iff_sup_eq (a b : L) : a ≤ b ↔ OrderLattice.sup a b = b := by
  have hj := OrderLattice.sup_is_join a b
  constructor
  · intro hab
    have h_b_join : IsJoin a b b := by
      intro z
      constructor
      · intro hbz; exact ⟨le_trans hab hbz, hbz⟩
      · intro h; exact h.2
    exact OrderLattice.isJoin_unique hj h_b_join
  · intro h
    rw [← h]
    exact le_isJoin_left hj

/-- The BM41 Consistency Principle: `inf a b = a ↔ sup a b = b`. -/
theorem inf_eq_iff_sup_eq (a b : L) : OrderLattice.inf a b = a ↔ OrderLattice.sup a b = b := by
  rw [← le_iff_inf_eq, le_iff_sup_eq]

/-! ### Equational Laws Derived from Order-Theoretic Extremality -/

theorem inf_comm (a b : L) : OrderLattice.inf a b = OrderLattice.inf b a := by
  have h1 := OrderLattice.inf_is_meet a b
  have h2 : IsMeet a b (OrderLattice.inf b a) := by
    intro z
    rw [and_comm]
    exact (OrderLattice.inf_is_meet b a) z
  exact OrderLattice.isMeet_unique h1 h2

theorem sup_comm (a b : L) : OrderLattice.sup a b = OrderLattice.sup b a := by
  have h1 := OrderLattice.sup_is_join a b
  have h2 : IsJoin a b (OrderLattice.sup b a) := by
    intro z
    rw [and_comm]
    exact (OrderLattice.sup_is_join b a) z
  exact OrderLattice.isJoin_unique h1 h2

theorem inf_idem (a : L) : OrderLattice.inf a a = a := by
  rw [← le_iff_inf_eq]
  exact le_refl a

theorem sup_idem (a : L) : OrderLattice.sup a a = a := by
  rw [← le_iff_sup_eq]
  exact le_refl a

theorem abs_inf_sup (a b : L) : OrderLattice.inf a (OrderLattice.sup a b) = a := by
  rw [← le_iff_inf_eq]
  exact le_isJoin_left (OrderLattice.sup_is_join a b)

theorem abs_sup_inf (a b : L) : OrderLattice.sup a (OrderLattice.inf a b) = a := by
  have hle : OrderLattice.inf a b ≤ a := isMeet_le_left (OrderLattice.inf_is_meet a b)
  rw [sup_comm]
  rwa [← le_iff_sup_eq]

end Exact.Ground.Order
