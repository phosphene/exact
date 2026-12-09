import Exact.Ground.Algebra.Naturality.Conjugate.Core
import Exact.Ground.Algebra.Naturality.Conjugate.Module
import Exact.Ground.Algebra.Naturality.Conjugate.Contravariance
import Exact.Ground.Algebra.Naturality.Conjugate.Iterated
import Exact.Return.ModuleCat
import Exact.Category.Core.Op
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

open Exact.Ground.Order
open Exact.Ground.Algebra.Naturality
open Exact

universe u

/-!
# Exact.Return.ModuleCat.Dual.Contravariant (The Duality Functor T)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 3, pp. 241–244; Section 4, pp. 244–248.
- The contravariant duality functor $T : (\text{ModuleCat } R)^{\text{op}} \⥤ \text{ModuleCat } R$.
-/

namespace Exact.Return

variable (R : Type u) [CommRing R]

def dualObj (M : Op (ModuleCat R)) : ModuleCat R :=
  ModuleCat.of R (Conjugate R (M.unop.carrier))

def dualMap {M N : Op (ModuleCat R)} (f : M ⟶ N) : dualObj R M ⟶ dualObj R N :=
  inducedConjugateLinear (R := R) (M := N.unop.carrier) (N := M.unop.carrier) f

theorem dualMap_id (M : Op (ModuleCat R)) :
    dualMap R (𝟙 M) = 𝟙 (dualObj R M) := by
  apply LinearMap.ext
  intro t
  exact inducedConjugate_id t

theorem dualMap_comp {M N P : Op (ModuleCat R)} (f : M ⟶ N) (g : N ⟶ P) :
    dualMap R (f ≫ g) = dualMap R f ≫ dualMap R g := by
  apply LinearMap.ext
  intro t
  exact inducedConjugate_comp (R := R) (g := f) (f := g) t

/-- The duality functor T : (Op (ModuleCat R)) ⥤ ModuleCat R sending M ↦ M* = Conjugate R M. -/
def dualFunctor : Functor (Op (ModuleCat R)) (ModuleCat R) where
  obj := dualObj R
  map := dualMap R
  map_id := dualMap_id R
  map_comp := dualMap_comp R

end Exact.Return
