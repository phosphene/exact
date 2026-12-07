import Exact.Ground.Algebra.Naturality.Invariance.Bilinear

open Exact.Ground.Order

universe u v

/-!
# Exact.Ground.Algebra.Naturality.Invariance.Homothety (Scalar Homotheties & Quadratic Scaling)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Footnote 2, p. 234.
- **Role:** Scalar homotheties x ↦ r • x and quadratic scaling on bilinear forms.
-/

namespace Exact.Ground.Algebra.Naturality

section Homothety

variable {R : Type u} [CommRing R]
variable {M : Type v} [Module R M]

/-- Scalar homothety transformation: x ↦ r • x. -/
def homothety (R : Type u) [CommRing R] (M : Type v) [Module R M] (r : R) : LinearMap R M M where
  toFun := fun x => Module.smul r x
  map_add' := fun x y => Module.smul_add r x y
  map_smul' := fun s x => by
    rw [← Module.mul_smul, CommRing.mul_comm r s, Module.mul_smul]

/-- Quadratic scaling of bilinear forms under scalar homotheties: B(r•x, r•y) = (r*r) * B(x,y). -/
theorem homothety_scaling (B : BilinearForm R M) (r : R) (x y : M) :
    B.toFun (Module.smul r x) (Module.smul r y) = (r * r) * B.toFun x y := by
  rw [B.smul_left, B.smul_right, CommRing.mul_assoc]

end Homothety

end Exact.Ground.Algebra.Naturality
