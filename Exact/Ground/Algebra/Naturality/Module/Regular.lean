import Exact.Ground.Algebra.Naturality.Module.Core

open Exact.Ground.Order

universe u

/-!
# Exact.Ground.Algebra.Naturality.Module.Regular (Base Ring as a Regular Module)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter VII.1; Samuel Eilenberg & Saunders Mac Lane (1945), §10, eq. (10.3), p. 253.
- **Role:** Equips any `CommRing R` with its canonical regular `Module R R` structure
  via multiplication: `smul r x = r * x`.
-/

namespace Exact.Ground.Algebra.Naturality

/-- The regular module structure on a commutative ring R over itself. -/
instance regularModule (R : Type u) [hR : CommRing R] : Module R R where
  smul := fun r x => r * x
  add_comm := CommRing.add_comm
  add_assoc := CommRing.add_assoc
  zero_add := CommRing.zero_add
  add_left_neg := CommRing.add_left_neg
  sub_eq_add_neg := CommRing.sub_eq_add_neg
  smul_add := CommRing.left_distrib
  add_smul := fun r s x => CommRing.right_distrib r s x
  mul_smul := CommRing.mul_assoc
  one_smul := CommRing.one_mul

namespace RegularModule

variable (R : Type u) [hR : CommRing R]

theorem smul_def (r x : R) : @Module.smul R hR R (regularModule R) r x = r * x :=
  rfl

end RegularModule

end Exact.Ground.Algebra.Naturality
