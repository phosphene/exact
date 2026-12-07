import Exact.Ground.Algebra.Naturality.Module.LinearMap
import Exact.Ground.Algebra.Naturality.Module.Category
import Exact.Ground.Algebra.Naturality.Module.Regular

open Exact.Ground.Order

universe u v w

/-!
# Exact.Ground.Algebra.Naturality.Conjugate.Core (Conjugate Space and Induced Mappings)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Introduction, pp. 231–233; §4, eq. (4.3), pp. 244–245.
- **Role:** Conjugate space T(M) = Hom_R(M, R) and the induced mapping T(f) : T(N) → T(M).
-/

namespace Exact.Ground.Algebra.Naturality

section Conjugate

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} [Module R M] [Module R N]

/-- The conjugate space T(M) of linear functions on M to the scalar ring R. -/
abbrev Conjugate (R : Type u) [CommRing R] (M : Type v) [Module R M] : Type (max u v) :=
  LinearMap R M R

/-- Induced linear mapping on conjugate spaces: T(f) : T(N) → T(M) via pre-composition. -/
def inducedConjugate (f : LinearMap R M N) (t : Conjugate R N) : Conjugate R M where
  toFun := fun x => t.toFun (f.toFun x)
  map_add' := fun x y => by
    rw [f.map_add, t.map_add]
  map_smul' := fun r x => by
    rw [f.map_smul, t.map_smul]

theorem inducedConjugate_apply (f : LinearMap R M N) (t : Conjugate R N) (x : M) :
    (inducedConjugate f t).toFun x = t.toFun (f.toFun x) :=
  rfl

end Conjugate

end Exact.Ground.Algebra.Naturality
