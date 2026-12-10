import Exact.Homological.Complex.Slice

universe v u

/-!
# Exact.Homological.Complex.RightHomology (Right Homology as Subquotient Kernel)

## Conceptual Genealogy
Saunders Mac Lane (1963), *Homology*, Chapter II.1 ("Complexes", pp. 35–38);
Chapter XII.1 ("Subquotients", pp. 367–370).

## Content
Right Homology $H^R(S) := \ker(\bar{d}_2 : \operatorname{coker} d_1 \to C)$:
cycles of the quotient coslice.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsAbelian C]

namespace ComplexSlice

variable (S : ComplexSlice C)

/-- Cocycles / coslice object: coker(d₁). -/
abbrev cocycles : C :=
  HasCokernels.coker S.d1

/-- Projection from B to cocycles: π : B ↠ coker(d₁). -/
abbrev cocycleProj : S.B ⟶ S.cocycles :=
  HasCokernels.cHom S.d1

/-- The induced differential on the quotient: d̄₂ : coker(d₁) ⟶ C. -/
def inducedD2 : S.cocycles ⟶ S.C_obj :=
  (HasCokernels.is_cokernel S.d1).desc S.d2 S.d_comp_zero

@[simp] theorem cocycleProj_comp_inducedD2 :
    S.cocycleProj ≫ S.inducedD2 = S.d2 :=
  (HasCokernels.is_cokernel S.d1).desc_comm S.d2 S.d_comp_zero

/-- Right Homology object: Hᴿ(S) = ker(d̄₂ : coker(d₁) ⟶ C). -/
abbrev rightHomology : C :=
  HasKernels.ker S.inducedD2

/-- Canonical inclusion of right homology into cocycles: ιᴴ : Hᴿ(S) ↪ coker(d₁). -/
abbrev rightHomologyInc : S.rightHomology ⟶ S.cocycles :=
  HasKernels.kHom S.inducedD2

/-- Right homology inclusion is a monomorphism. -/
instance : IsMono S.rightHomologyInc :=
  kernel_is_mono S.rightHomologyInc S.inducedD2 (HasKernels.is_kernel S.inducedD2)

/-- Right homology vanishes under the induced differential: ιᴴ ≫ d̄₂ = 0. -/
theorem rightHomology_comp_inducedD2_zero :
    S.rightHomologyInc ≫ S.inducedD2 = HasZeroMorphisms.zeroMap S.rightHomology S.C_obj :=
  (HasKernels.is_kernel S.inducedD2).comp_zero

end ComplexSlice

end Exact
