import Exact.Homological.Complex.Comparison
import Exact.Homological.Complex.Morphism
import Exact.Homological.Complex.Category

universe v u

/-!
# Exact.Homological.Complex.InducedCycles (Induced Morphisms on Cycles and Boundaries)

## Conceptual Genealogy
Saunders Mac Lane (1963), *Homology*, Chapter II.1 ("Complexes", p. 37).

## Content
- `mapCycles f : S.cycles ⟶ S'.cycles`.
- `mapBoundaries f : S.boundaries ⟶ S'.boundaries`.
- `boundaryToCycle_comp_mapCycles`: commutation of boundary inclusion with cycle mapping.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsAbelian C]

namespace ComplexSlice

variable {S S' : ComplexSlice C}

/-- Step 1: `cycleInc ≫ fB` vanishes under `d₂'`. -/
theorem cycleInc_comp_fB_comp_d2'_zero (f : ComplexMorphism S S') :
    (S.cycleInc ≫ f.fB) ≫ S'.d2 = HasZeroMorphisms.zeroMap S.cycles S'.C_obj := by
  calc
    (S.cycleInc ≫ f.fB) ≫ S'.d2 = S.cycleInc ≫ (f.fB ≫ S'.d2) := by rw [IsAssociative.assoc]
    _ = S.cycleInc ≫ (S.d2 ≫ f.fC) := by rw [f.comm2]
    _ = (S.cycleInc ≫ S.d2) ≫ f.fC := by rw [← IsAssociative.assoc]
    _ = HasZeroMorphisms.zeroMap S.cycles S.C_obj ≫ f.fC := by
      rw [(HasKernels.is_kernel S.d2).comp_zero]
    _ = HasZeroMorphisms.zeroMap S.cycles S'.C_obj := by rw [HasZeroMorphisms.zero_comp]

/-- The induced morphism on cycles: `Z(f) : ker(d₂) ⟶ ker(d₂')`. -/
def mapCycles (f : ComplexMorphism S S') : S.cycles ⟶ S'.cycles :=
  (HasKernels.is_kernel S'.d2).lift
    (S.cycleInc ≫ f.fB)
    (cycleInc_comp_fB_comp_d2'_zero f)

@[simp] theorem mapCycles_comp_cycleInc (f : ComplexMorphism S S') :
    mapCycles f ≫ S'.cycleInc = S.cycleInc ≫ f.fB :=
  (HasKernels.is_kernel S'.d2).lift_comm
    (S.cycleInc ≫ f.fB)
    (cycleInc_comp_fB_comp_d2'_zero f)

/-- The induced morphism on boundaries: `B(f) : im(d₁) ⟶ im(d₁')`. -/
def mapBoundaries (f : ComplexMorphism S S') : S.boundaries ⟶ S'.boundaries := by
  let factS := imFact S
  let factS' := imFact S'
  let med := Abelian.prop1_mediator S.d1 S'.d1 factS factS' f.fA f.fB f.comm1
  exact med.val

@[simp] theorem mapBoundaries_comp_boundaryInc (f : ComplexMorphism S S') :
    mapBoundaries f ≫ S'.boundaryInc = S.boundaryInc ≫ f.fB := by
  let factS := imFact S
  let factS' := imFact S'
  let med := Abelian.prop1_mediator S.d1 S'.d1 factS factS' f.fA f.fB f.comm1
  exact med.property.2

/-- Commutation of boundary inclusion with induced cycle mapping. -/
theorem boundaryToCycle_comp_mapCycles (f : ComplexMorphism S S') :
    S.boundaryToCycle ≫ mapCycles f = mapBoundaries f ≫ S'.boundaryToCycle := by
  have hMono : IsMono S'.cycleInc := inferInstance
  apply hMono.cancel_left
  calc
    (S.boundaryToCycle ≫ mapCycles f) ≫ S'.cycleInc
      = S.boundaryToCycle ≫ (mapCycles f ≫ S'.cycleInc) := by rw [IsAssociative.assoc]
    _ = S.boundaryToCycle ≫ (S.cycleInc ≫ f.fB) := by rw [mapCycles_comp_cycleInc]
    _ = (S.boundaryToCycle ≫ S.cycleInc) ≫ f.fB := by rw [← IsAssociative.assoc]
    _ = S.boundaryInc ≫ f.fB := by rw [boundaryToCycle_comp_cycleInc]
    _ = mapBoundaries f ≫ S'.boundaryInc := (mapBoundaries_comp_boundaryInc f).symm
    _ = mapBoundaries f ≫ (S'.boundaryToCycle ≫ S'.cycleInc) := by rw [boundaryToCycle_comp_cycleInc]
    _ = (mapBoundaries f ≫ S'.boundaryToCycle) ≫ S'.cycleInc := by rw [← IsAssociative.assoc]

end ComplexSlice

end Exact
