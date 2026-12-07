import Exact.Ground.Algebra.Naturality.Conjugate.Core

open Exact.Ground.Order

universe u v w

/-!
# Exact.Ground.Algebra.Naturality.Conjugate.Iterated (Iterated Conjugate Space)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Introduction, pp. 232–233.
- **Role:** Iterated conjugate space T²(M) and induced double transformation T²(f).
-/

namespace Exact.Ground.Algebra.Naturality

section Iterated

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} [Module R M] [Module R N]

/-- The iterated conjugate functional space T²(M) = T(T(M)) evaluated on linear forms. -/
abbrev IteratedConjugate (R : Type u) [CommRing R] (M : Type v) [Module R M] : Type (max u v) :=
  Conjugate R M → R

/-- Induced mapping on iterated conjugate spaces: T²(f) : T²(M) → T²(N). -/
def inducedIteratedConjugate (f : LinearMap R M N)
    (phi : IteratedConjugate R M) : IteratedConjugate R N :=
  fun tN => phi (inducedConjugate f tN)

theorem inducedIteratedConjugate_apply (f : LinearMap R M N)
    (phi : IteratedConjugate R M) (tN : Conjugate R N) :
    inducedIteratedConjugate f phi tN = phi (inducedConjugate f tN) :=
  rfl

end Iterated

end Exact.Ground.Algebra.Naturality
