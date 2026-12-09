import Exact.Return.ModuleCat.Dual.Contravariant
import Exact.Ground.Algebra.Naturality.Conjugate.Iterated

open Exact.Ground.Order
open Exact.Ground.Algebra.Naturality
open Exact

universe u

/-!
# Exact.Return.ModuleCat.Dual.DoubleDual (The Covariant Double Dual Functor T²)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 3, pp. 241–244; Section 5, pp. 248–251.
- The double dual functor $T^2 : \text{ModuleCat } R \⥤ \text{ModuleCat } R$.
-/

namespace Exact.Return

variable (R : Type u) [CommRing R]

/-- The double dual functor T² : ModuleCat R ⥤ ModuleCat R sending M ↦ M** = IteratedConjugate R M. -/
def doubleDualFunctor : Functor (ModuleCat R) (ModuleCat R) where
  obj M := ModuleCat.of R (IteratedConjugate R (M.carrier))
  map {M N} f := inducedIteratedConjugateLinear (R := R) f
  map_id M := by
    dsimp [inducedIteratedConjugateLinear]
    apply LinearMap.ext
    intro phi
    apply LinearMap.ext
    intro t
    rfl
  map_comp {M N P} f g := by
    dsimp [inducedIteratedConjugateLinear]
    apply LinearMap.ext
    intro phi
    apply LinearMap.ext
    intro t
    rfl

end Exact.Return
