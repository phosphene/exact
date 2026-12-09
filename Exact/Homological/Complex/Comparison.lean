import Exact.Homological.Complex.LeftHomology
import Exact.Homological.Complex.RightHomology

universe v u

/-!
# Exact.Homological.Complex.Comparison (Mac Lane's Canonical Comparison Homomorphism)

## Conceptual Genealogy
Saunders Mac Lane (1963), *Homology*, Chapter XII.1 ("Subquotients", pp. 367–370, eq. 1.3).

## Content
Canonical comparison morphism between left-subquotient (cocycles modulo boundaries)
and right-subquotient (cycles of the quotient): `ω : Hᴸ(S) ⟶ Hᴿ(S)`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsAbelian C]

namespace ComplexSlice

variable (S : ComplexSlice C)

/-- Step 1: `cycleInc ≫ cocycleProj` composes with `inducedD2` to zero. -/
theorem cycleInc_comp_cocycleProj_comp_inducedD2_zero :
    (S.cycleInc ≫ S.cocycleProj) ≫ S.inducedD2 =
      HasZeroMorphisms.zeroMap S.cycles S.C_obj := by
  calc
    (S.cycleInc ≫ S.cocycleProj) ≫ S.inducedD2
      = S.cycleInc ≫ (S.cocycleProj ≫ S.inducedD2) := by rw [IsAssociative.assoc]
    _ = S.cycleInc ≫ S.d2 := by rw [S.cocycleProj_comp_inducedD2]
    _ = HasZeroMorphisms.zeroMap S.cycles S.C_obj := (HasKernels.is_kernel S.d2).comp_zero

/-- Step 2: The mediator `m : cycles ⟶ rightHomology` induced into the kernel `Hᴿ(S)`. -/
def cycleToRightHomology : S.cycles ⟶ S.rightHomology :=
  (HasKernels.is_kernel S.inducedD2).lift
    (S.cycleInc ≫ S.cocycleProj)
    (cycleInc_comp_cocycleProj_comp_inducedD2_zero S)

@[simp] theorem cycleToRightHomology_comp_rightHomologyInc :
    S.cycleToRightHomology ≫ S.rightHomologyInc = S.cycleInc ≫ S.cocycleProj :=
  (HasKernels.is_kernel S.inducedD2).lift_comm
    (S.cycleInc ≫ S.cocycleProj)
    (cycleInc_comp_cocycleProj_comp_inducedD2_zero S)

/-- Step 3: `boundaryToCycle` composes with `cycleToRightHomology` to zero. -/
theorem boundaryToCycle_comp_cycleToRightHomology_zero :
    S.boundaryToCycle ≫ S.cycleToRightHomology =
      HasZeroMorphisms.zeroMap S.boundaries S.rightHomology := by
  have hMono : IsMono S.rightHomologyInc := inferInstance
  apply hMono.cancel_left
  calc
    (S.boundaryToCycle ≫ S.cycleToRightHomology) ≫ S.rightHomologyInc
      = S.boundaryToCycle ≫ (S.cycleToRightHomology ≫ S.rightHomologyInc) := by rw [IsAssociative.assoc]
    _ = S.boundaryToCycle ≫ (S.cycleInc ≫ S.cocycleProj) := by rw [cycleToRightHomology_comp_rightHomologyInc]
    _ = (S.boundaryToCycle ≫ S.cycleInc) ≫ S.cocycleProj := by rw [← IsAssociative.assoc]
    _ = S.boundaryInc ≫ S.cocycleProj := by rw [boundaryToCycle_comp_cycleInc]
    _ = HasZeroMorphisms.zeroMap S.boundaries S.cocycles := by
      let fact := imFact S
      show fact.m ≫ S.cocycleProj = HasZeroMorphisms.zeroMap fact.imObj S.cocycles
      apply fact.heEpi.cancel_right
      calc
        fact.e ≫ (fact.m ≫ S.cocycleProj)
          = (fact.e ≫ fact.m) ≫ S.cocycleProj := by rw [← IsAssociative.assoc]
        _ = S.d1 ≫ S.cocycleProj := by rw [fact.fac]
        _ = HasZeroMorphisms.zeroMap S.A S.cocycles := (HasCokernels.is_cokernel S.d1).zero_comp
        _ = fact.e ≫ HasZeroMorphisms.zeroMap fact.imObj S.cocycles := by rw [HasZeroMorphisms.comp_zero]
    _ = (HasZeroMorphisms.zeroMap S.boundaries S.rightHomology) ≫ S.rightHomologyInc := by
      rw [HasZeroMorphisms.zero_comp]

/-- The canonical comparison arrow `ω : Hᴸ(S) ⟶ Hᴿ(S)` between left and right homology. -/
def comparisonHom : S.leftHomology ⟶ S.rightHomology :=
  (HasCokernels.is_cokernel S.boundaryToCycle).desc
    S.cycleToRightHomology
    (boundaryToCycle_comp_cycleToRightHomology_zero S)

@[simp] theorem leftHomologyProj_comp_comparisonHom :
    S.leftHomologyProj ≫ S.comparisonHom = S.cycleToRightHomology :=
  (HasCokernels.is_cokernel S.boundaryToCycle).desc_comm
    S.cycleToRightHomology
    (boundaryToCycle_comp_cycleToRightHomology_zero S)

end ComplexSlice

end Exact
