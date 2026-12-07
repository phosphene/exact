import Exact.Ground.Order.Base.MacLane

universe u

/-!
# Exact.Ground.Order.Base.Obstructions (Complex Non-Orderability Obstruction)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3, Exercise 2, p. 10; G. T. Kneebone (1963), Ch. 7.
- **Algebraic Obstruction:** Proves that in any ring where $i^2 = -1$, no positive cone can exist.
-/

namespace Exact.Ground.Order

variable {R : Type u} [CommRing R]

/-- Kneebone Limiting Boundary Obstruction:
    No ring containing a square root of `-1` (such as the Gaussian integers or complex numbers)
    can possess a `PositiveCone`.
    Proof: `1 > 0` by `one_pos`, but `i^2 = -1 > 0` by `squares_pos`, forcing `1` and `-1` into `P`,
    violating trichotomy. -/
theorem complex_obstruction (P : PositiveCone R) (i : R) (hi : i * i = -1) : False := by
  have hi_ne_zero : i ≠ 0 := by
    intro h0
    subst h0
    have hz : (0 : R) * 0 = 0 := CommRing.mul_zero 0
    rw [hz] at hi
    have h10 : (1 : R) = 0 := by
      have hneg : -(-1 : R) = -0 := by rw [hi]
      rw [CommRing.neg_neg] at hneg
      have hz2 : -(0 : R) = 0 := by
        have : -(0 : R) + 0 = 0 := CommRing.add_left_neg 0
        rw [CommRing.add_zero] at this
        exact this
      rw [hz2] at hneg
      exact hneg
    exact CommRing.one_ne_zero h10
  have h_sq := P.squares_pos hi_ne_zero
  rw [hi] at h_sq
  have h_one := P.one_pos
  have htri := P.trichotomy 1
  rcases htri with ⟨_, _, h_not_neg⟩ | ⟨h_not_mem, _, _⟩ | ⟨h_not_mem, _, _⟩
  · exact h_not_neg h_sq
  · exact h_not_mem h_one
  · exact h_not_mem h_one

end Exact.Ground.Order
