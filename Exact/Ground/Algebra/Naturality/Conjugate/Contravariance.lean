import Exact.Ground.Algebra.Naturality.Conjugate.Core

open Exact.Ground.Order

universe u v w z

/-!
# Exact.Ground.Algebra.Naturality.Conjugate.Contravariance (Contravariant Laws of Induced Mappings)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Introduction, eq. (2), p. 232; §3, eq. (3.3), p. 241.
- **Role:** Equational proof that T(id) = id and T(g ∘ f) = T(f) ∘ T(g).
-/

namespace Exact.Ground.Algebra.Naturality

section Contravariance

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} {P : Type z}
variable [Module R M] [Module R N] [Module R P]

/-- Induced mapping of identity is identity: T(e_M) = e_{T(M)} (Mac Lane 1945, p. 232). -/
theorem inducedConjugate_id (t : Conjugate R M) :
    inducedConjugate (idLinear (R := R) M) t = t := by
  apply LinearMap.ext; intro x; rfl

/-- Induced mapping of composition reverses order: T(g ∘ f) = T(f) ∘ T(g) (Mac Lane 1945, eq. 2). -/
theorem inducedConjugate_comp (g : LinearMap R N P) (f : LinearMap R M N) (t : Conjugate R P) :
    inducedConjugate (compLinear g f) t = inducedConjugate f (inducedConjugate g t) := by
  apply LinearMap.ext; intro x; rfl

end Contravariance

end Exact.Ground.Algebra.Naturality
