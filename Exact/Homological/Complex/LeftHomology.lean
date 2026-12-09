import Exact.Homological.Complex.Inclusion

universe v u

/-!
# Exact.Homological.Complex.LeftHomology (Left Homology as Subquotient Cokernel)

## Conceptual Genealogy
Saunders Mac Lane (1963), *Homology*, Chapter II.1 ("Complexes", pp. 35–38);
Chapter XII.1 ("Subquotients", pp. 367–370).

## Content
Left Homology $H^L(S) := \operatorname{coker}(\kappa : \operatorname{im} d_1 \hookrightarrow \ker d_2)$:
cocycles modulo boundaries.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsAbelian C]

namespace ComplexSlice

variable (S : ComplexSlice C)

/-- Left Homology object: Hᴸ(S) = coker(κ : im(d₁) ↪ ker(d₂)). -/
abbrev leftHomology : C :=
  HasCokernels.coker S.boundaryToCycle

/-- Canonical projection from cycles onto left homology: πᴴ : ker(d₂) ↠ Hᴸ(S). -/
abbrev leftHomologyProj : S.cycles ⟶ S.leftHomology :=
  HasCokernels.cHom S.boundaryToCycle

/-- Left homology projection is an epimorphism. -/
instance : IsEpi S.leftHomologyProj :=
  cokernel_is_epi S.boundaryToCycle S.leftHomologyProj (HasCokernels.is_cokernel S.boundaryToCycle)

/-- Boundaries map to zero in left homology: κ ≫ πᴴ = 0. -/
theorem boundary_to_leftHomology_zero :
    S.boundaryToCycle ≫ S.leftHomologyProj = HasZeroMorphisms.zeroMap S.boundaries S.leftHomology :=
  (HasCokernels.is_cokernel S.boundaryToCycle).zero_comp

end ComplexSlice

end Exact
