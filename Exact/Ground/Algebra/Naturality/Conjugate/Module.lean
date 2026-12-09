import Exact.Ground.Algebra.Naturality.Conjugate.Core

open Exact.Ground.Order

universe u v

/-!
# Exact.Ground.Algebra.Naturality.Conjugate.Module (Module Structure on Conjugate Space)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Introduction, pp. 231–233.
- **Role:** Equips `Conjugate R M = LinearMap R M R` with its canonical pointwise `Module R`
  structure so the iterated conjugate `T²(M) = Conjugate R (Conjugate R M)` is genuinely `T ∘ T`.
-/

namespace Exact.Ground.Algebra.Naturality

section ConjugateModule

variable {R : Type u} [CommRing R]
variable {M : Type v} [Module R M]

instance : Add (Conjugate R M) where
  add f g := {
    toFun := fun x => f.toFun x + g.toFun x
    map_add' := fun x y => by
      rw [f.map_add, g.map_add, CommRing.add_assoc, ← CommRing.add_assoc (f.toFun y),
          CommRing.add_comm (f.toFun y) (g.toFun x), CommRing.add_assoc, CommRing.add_assoc]
    map_smul' := fun r x => by
      rw [f.map_smul, g.map_smul, RegularModule.smul_def, RegularModule.smul_def,
          RegularModule.smul_def, CommRing.left_distrib]
  }

instance : Zero (Conjugate R M) where
  zero := {
    toFun := fun _ => 0
    map_add' := fun _ _ => (CommRing.add_zero 0).symm
    map_smul' := fun r _ => by rw [RegularModule.smul_def, CommRing.mul_zero]
  }

instance : Neg (Conjugate R M) where
  neg f := {
    toFun := fun x => -(f.toFun x)
    map_add' := fun x y => by rw [f.map_add, CommRing.neg_add]
    map_smul' := fun r x => by
      rw [f.map_smul, RegularModule.smul_def, RegularModule.smul_def, CommRing.mul_neg]
  }

instance : Sub (Conjugate R M) where
  sub f g := {
    toFun := fun x => f.toFun x - g.toFun x
    map_add' := fun x y => by
      rw [f.map_add, g.map_add, CommRing.sub_eq_add_neg, CommRing.neg_add,
          CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
          CommRing.add_assoc, ← CommRing.add_assoc (f.toFun y),
          CommRing.add_comm (f.toFun y) (-(g.toFun x)), CommRing.add_assoc, CommRing.add_assoc]
    map_smul' := fun r x => by
      rw [f.map_smul, g.map_smul, RegularModule.smul_def, RegularModule.smul_def,
          RegularModule.smul_def, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
          CommRing.left_distrib, CommRing.mul_neg]
  }

/-- Pointwise scalar multiplication on `Conjugate R M`. -/
def conjugateSmul (r : R) (f : Conjugate R M) : Conjugate R M where
  toFun := fun x => r * f.toFun x
  map_add' := fun x y => by rw [f.map_add, CommRing.left_distrib]
  map_smul' := fun s x => by
    rw [f.map_smul, RegularModule.smul_def, RegularModule.smul_def,
        ← CommRing.mul_assoc, CommRing.mul_comm r s, CommRing.mul_assoc]

/-- Canonical R-module structure on the conjugate space `Conjugate R M`. -/
instance conjugateModule : Module R (Conjugate R M) where
  smul := conjugateSmul
  add_comm _ _ := LinearMap.ext fun _ => CommRing.add_comm _ _
  add_assoc _ _ _ := LinearMap.ext fun _ => CommRing.add_assoc _ _ _
  zero_add _ := LinearMap.ext fun _ => CommRing.zero_add _
  add_left_neg _ := LinearMap.ext fun _ => CommRing.add_left_neg _
  sub_eq_add_neg _ _ := LinearMap.ext fun _ => CommRing.sub_eq_add_neg _ _
  smul_add _ _ _ := LinearMap.ext fun _ => CommRing.left_distrib _ _ _
  add_smul _ _ _ := LinearMap.ext fun _ => CommRing.right_distrib _ _ _
  mul_smul _ _ _ := LinearMap.ext fun _ => CommRing.mul_assoc _ _ _
  one_smul _ := LinearMap.ext fun _ => CommRing.one_mul _

end ConjugateModule

end Exact.Ground.Algebra.Naturality
