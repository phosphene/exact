import Exact.Return.ModuleCat.Dual.DoubleDual
import Exact.Ground.Algebra.Naturality.Conjugate.Evaluation
import Exact.Functor.Core.Natural

open Exact.Ground.Order
open Exact.Ground.Algebra.Naturality
open Exact

universe u

/-!
# Exact.Return.ModuleCat.Dual.EvaluationTrans (Canonical Natural Transformation τ)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Introduction, eq. (3), p. 233; Section 5, pp. 248–251.
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter VII.8.
- Canonical natural transformation $\tau : \operatorname{Id}_{\text{ModuleCat } R} \implies T^2$.
-/

namespace Exact.Return

variable (R : Type u) [CommRing R]

/-- The identity functor on ModuleCat R. -/
def idFunctor : Functor (ModuleCat R) (ModuleCat R) where
  obj M := M
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical evaluation natural transformation τ : Id ⟹ T² (Eilenberg-Mac Lane 1945, p. 233). -/
def tauNatTrans : NatTrans (idFunctor R).toPrefunctor (doubleDualFunctor R).toPrefunctor where
  app M := tauLinear (R := R) (M := M.carrier)
  naturality {M N} f := by
    dsimp [idFunctor, doubleDualFunctor]
    exact tauLinear_naturality (R := R) (M := M.carrier) (N := N.carrier) f

/-- The naturality condition IsNatural satisfied by the evaluation components. -/
instance : IsNatural (idFunctor R).toPrefunctor (doubleDualFunctor R).toPrefunctor
    (fun M => tauLinear (R := R) (M := M.carrier)) where
  naturality {M N} f := by
    dsimp [idFunctor, doubleDualFunctor]
    exact tauLinear_naturality (R := R) (M := M.carrier) (N := N.carrier) f

end Exact.Return
