import Exact.Ground.Algebra.Naturality.Conjugate.Iterated

open Exact.Ground.Order

universe u v w

/-!
# Exact.Ground.Algebra.Naturality.Conjugate.Evaluation (Canonical Evaluation & Naturality)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Introduction, eq. (3), p. 233.
- **Role:** Canonical evaluation τ(M) : M → T²(M) and proof of the Naturality Commutation Theorem.
-/

namespace Exact.Ground.Algebra.Naturality

section Evaluation

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} [Module R M] [Module R N]

/-- Canonical evaluation into the iterated conjugate space: τ(M) : M → T²(M)
    sending x to the functional evaluating forms on x: [τ(M) x] t = t x. -/
def tau (R : Type u) [CommRing R] (M : Type v) [Module R M] (x : M) : IteratedConjugate R M :=
  fun t => t.toFun x

theorem tau_apply (x : M) (t : Conjugate R M) :
    tau R M x t = t.toFun x :=
  rfl

/-- Mac Lane (1945), eq. (3), p. 233: Naturality of tau.
    For every linear transformation f : M → N, the diagram commutes:
      T²(f) (τ(M) x) = τ(N) (f x). -/
theorem tau_naturality (f : LinearMap R M N) (x : M) :
    inducedIteratedConjugate f (tau R M x) = tau R N (f.toFun x) :=
  rfl

end Evaluation

end Exact.Ground.Algebra.Naturality
