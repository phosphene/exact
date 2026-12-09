import Exact.Homological.Complex.InducedCycles

universe v u

/-!
# Exact.Homological.Complex.InducedHomology (Induced Morphism on Left Homology)

## Conceptual Genealogy
Saunders Mac Lane (1963), *Homology*, Chapter II.1 ("Complexes", p. 37).

## Content
`mapLeftHomology f : S.leftHomology ⟶ S'.leftHomology` and its defining universal commutation:
`leftHomologyProj ≫ mapLeftHomology f = mapCycles f ≫ leftHomologyProj`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsAbelian C]

namespace ComplexSlice

variable {S S' : ComplexSlice C}

theorem boundaryToCycle_comp_mapCycles_comp_proj_zero (f : ComplexMorphism S S') :
    S.boundaryToCycle ≫ (mapCycles f ≫ S'.leftHomologyProj) =
      HasZeroMorphisms.zeroMap S.boundaries S'.leftHomology := by
  calc
    S.boundaryToCycle ≫ (mapCycles f ≫ S'.leftHomologyProj)
      = (S.boundaryToCycle ≫ mapCycles f) ≫ S'.leftHomologyProj := by rw [← IsAssociative.assoc]
    _ = (mapBoundaries f ≫ S'.boundaryToCycle) ≫ S'.leftHomologyProj := by rw [boundaryToCycle_comp_mapCycles]
    _ = mapBoundaries f ≫ (S'.boundaryToCycle ≫ S'.leftHomologyProj) := by rw [IsAssociative.assoc]
    _ = mapBoundaries f ≫ HasZeroMorphisms.zeroMap S'.boundaries S'.leftHomology := by
      rw [S'.boundary_to_leftHomology_zero]
    _ = HasZeroMorphisms.zeroMap S.boundaries S'.leftHomology := by rw [HasZeroMorphisms.comp_zero]

/-- The induced morphism on Left Homology: `H(f) : Hᴸ(S) ⟶ Hᴸ(S')`. -/
def mapLeftHomology (f : ComplexMorphism S S') : S.leftHomology ⟶ S'.leftHomology :=
  (HasCokernels.is_cokernel S.boundaryToCycle).desc
    (mapCycles f ≫ S'.leftHomologyProj)
    (boundaryToCycle_comp_mapCycles_comp_proj_zero f)

@[simp] theorem leftHomologyProj_comp_mapLeftHomology (f : ComplexMorphism S S') :
    S.leftHomologyProj ≫ mapLeftHomology f = mapCycles f ≫ S'.leftHomologyProj :=
  (HasCokernels.is_cokernel S.boundaryToCycle).desc_comm
    (mapCycles f ≫ S'.leftHomologyProj)
    (boundaryToCycle_comp_mapCycles_comp_proj_zero f)

end ComplexSlice

end Exact
