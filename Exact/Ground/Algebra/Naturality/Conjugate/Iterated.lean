import Exact.Ground.Algebra.Naturality.Conjugate.Core
import Exact.Ground.Algebra.Naturality.Conjugate.Module

open Exact.Ground.Order

universe u v w

/-!
# Exact.Ground.Algebra.Naturality.Conjugate.Iterated (Iterated Conjugate Module T²(M))

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Introduction, pp. 232–233.
- **Role:** Genuine iterated conjugate module `T²(M) = Conjugate R (Conjugate R M)` and
  induced linear transformations `T(f)` and `T²(f)`.
-/

namespace Exact.Ground.Algebra.Naturality

section Iterated

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} [Module R M] [Module R N]

/-- Induced linear transformation on conjugate modules: `T(f) : LinearMap R (T(N)) (T(M))`. -/
def inducedConjugateLinear (f : LinearMap R M N) :
    LinearMap R (Conjugate R N) (Conjugate R M) where
  toFun := inducedConjugate f
  map_add' := fun _ _ => LinearMap.ext fun _ => rfl
  map_smul' := fun _ _ => LinearMap.ext fun _ => rfl

/-- The genuine iterated conjugate module `T²(M) = T(T(M)) = LinearMap R (LinearMap R M R) R`. -/
abbrev IteratedConjugate (R : Type u) [CommRing R] (M : Type v) [Module R M] : Type (max u v) :=
  Conjugate R (Conjugate R M)

/-- Induced linear mapping on iterated conjugate modules: `T²(f) : T²(M) → T²(N)`. -/
def inducedIteratedConjugateLinear (f : LinearMap R M N) :
    LinearMap R (IteratedConjugate R M) (IteratedConjugate R N) :=
  inducedConjugateLinear (inducedConjugateLinear f)

/-- Underlying action of `T²(f)` on an element `phi : T²(M)`. -/
def inducedIteratedConjugate (f : LinearMap R M N)
    (phi : IteratedConjugate R M) : IteratedConjugate R N :=
  (inducedIteratedConjugateLinear f).toFun phi

theorem inducedIteratedConjugate_apply (f : LinearMap R M N)
    (phi : IteratedConjugate R M) (tN : Conjugate R N) :
    (inducedIteratedConjugate f phi).toFun tN = phi.toFun (inducedConjugate f tN) :=
  rfl

end Iterated

end Exact.Ground.Algebra.Naturality
