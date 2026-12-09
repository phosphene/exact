import Exact.Ground.Algebra.Naturality.Conjugate.Iterated

open Exact.Ground.Order

universe u v w

/-!
# Exact.Ground.Algebra.Naturality.Conjugate.Evaluation (Canonical Evaluation & Naturality)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Introduction, eq. (3), p. 233.
- **Role:** Canonical linear evaluation `τ(M) : LinearMap R M (T²(M))` and proof of the
  Naturality Commutation Theorem at both the element and `LinearMap` levels.
-/

namespace Exact.Ground.Algebra.Naturality

section Evaluation

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} [Module R M] [Module R N]

/-- Canonical evaluation into the iterated conjugate module: `τ(M) x : T²(M)`
    sending a linear functional `t : M*` to `t x`. -/
def tau (x : M) : IteratedConjugate R M where
  toFun := fun t => t.toFun x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Bundled canonical linear evaluation map `τ_M : LinearMap R M (T²(M))`. -/
def tauLinear : LinearMap R M (IteratedConjugate R M) where
  toFun := tau (R := R)
  map_add' := fun x y => LinearMap.ext fun t => t.map_add x y
  map_smul' := fun r x => LinearMap.ext fun t => by
    show t.toFun (Module.smul r x) = r * t.toFun x
    rw [t.map_smul, RegularModule.smul_def]

theorem tau_apply (x : M) (t : Conjugate R M) :
    (tau (R := R) x).toFun t = t.toFun x :=
  rfl

/-- Mac Lane (1945), eq. (3), p. 233: Pointwise naturality of `τ`. -/
theorem tau_naturality (f : LinearMap R M N) (x : M) :
    inducedIteratedConjugate f (tau (R := R) x) = tau (R := R) (f.toFun x) :=
  LinearMap.ext fun _ => rfl

/-- Mac Lane (1945), eq. (3), p. 233: Naturality as a commuting square of `LinearMap`s:
    `T²(f) ∘ τ_M = τ_N ∘ f`. -/
theorem tauLinear_naturality (f : LinearMap R M N) :
    compLinear (inducedIteratedConjugateLinear f) (tauLinear (R := R)) =
      compLinear (tauLinear (R := R)) f :=
  LinearMap.ext fun x => tau_naturality f x

end Evaluation

end Exact.Ground.Algebra.Naturality
