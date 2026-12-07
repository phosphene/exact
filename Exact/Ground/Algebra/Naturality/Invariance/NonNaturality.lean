import Exact.Ground.Algebra.Naturality.Invariance.Homothety
import Exact.Ground.Algebra.Naturality.Invariance.RingArithmetic

open Exact.Ground.Order

universe u v

/-!
# Exact.Ground.Algebra.Naturality.Invariance.NonNaturality (Mac Lane Footnote 2 Theorem)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Footnote 2, p. 234.
- **Role:** Coordinate-free algebraic proof that an invariant bilinear form under homothety(2)
  forces 3 * B(x, y) = 0.
-/

namespace Exact.Ground.Algebra.Naturality

section NonNaturality

variable {R : Type u} [CommRing R]
variable {M : Type v} [Module R M]

/-- Mac Lane (1945), Footnote 2:
    A bilinear form invariant under homothety(2) satisfies 3 * B(x, y) = 0. -/
theorem homothety_two_invariant_scale_three
    (B : BilinearForm R M) (h : IsInvariant B (homothety R M (1 + 1 : R))) (x y : M) :
    (1 + 1 + 1 : R) * B.toFun x y = 0 := by
  have h_scale : B.toFun x y = ((1 + 1 : R) * (1 + 1 : R)) * B.toFun x y := by
    have h1 : B.toFun (Module.smul (1 + 1 : R) x) (Module.smul (1 + 1 : R) y) = B.toFun x y := h x y
    have h2 := homothety_scaling B (1 + 1 : R) x y
    exact h1.symm.trans h2
  exact four_eq_self_implies_three_zero (B.toFun x y) h_scale

end NonNaturality

end Exact.Ground.Algebra.Naturality
