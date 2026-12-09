import Exact.Category.Core
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor
import Exact.Homological.Complex.InducedHomology

universe v u

/-!
# Exact.Homological.Complex.Functor (The Homology Functor Hᴸ)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 3–5 ("Functors & Naturality").
- Saunders Mac Lane (1963), *Homology*, Chapter II.1 ("Complexes", p. 37).

## Content
`leftHomologyFunctor : Functor (ComplexSlice C) C`:
Establishing Homology as a genuine categorical functor out of the category of complex slices.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsAbelian C]

namespace ComplexSlice

theorem mapCycles_id (S : ComplexSlice C) :
    mapCycles (ComplexMorphism.id S) = 𝟙 S.cycles := by
  have hMono : IsMono S.cycleInc := inferInstance
  apply hMono.cancel_left
  calc mapCycles (ComplexMorphism.id S) ≫ S.cycleInc
    _ = S.cycleInc ≫ (ComplexMorphism.id S).fB := by rw [mapCycles_comp_cycleInc]
    _ = S.cycleInc ≫ 𝟙 S.B := rfl
    _ = S.cycleInc := by rw [IsRightUnital.comp_id]
    _ = 𝟙 S.cycles ≫ S.cycleInc := by rw [IsLeftUnital.id_comp]

theorem mapLeftHomology_id (S : ComplexSlice C) :
    mapLeftHomology (ComplexMorphism.id S) = 𝟙 S.leftHomology := by
  have hEpi : IsEpi S.leftHomologyProj := inferInstance
  apply hEpi.cancel_right
  calc S.leftHomologyProj ≫ mapLeftHomology (ComplexMorphism.id S)
    _ = mapCycles (ComplexMorphism.id S) ≫ S.leftHomologyProj := by
      rw [leftHomologyProj_comp_mapLeftHomology]
    _ = 𝟙 S.cycles ≫ S.leftHomologyProj := by rw [mapCycles_id]
    _ = S.leftHomologyProj := by rw [IsLeftUnital.id_comp]
    _ = S.leftHomologyProj ≫ 𝟙 S.leftHomology := by rw [IsRightUnital.comp_id]

theorem mapCycles_comp {S S' S'' : ComplexSlice C}
    (f : ComplexMorphism S S') (g : ComplexMorphism S' S'') :
    mapCycles (ComplexMorphism.comp f g) = mapCycles f ≫ mapCycles g := by
  have hMono : IsMono S''.cycleInc := inferInstance
  apply hMono.cancel_left
  calc mapCycles (ComplexMorphism.comp f g) ≫ S''.cycleInc
    _ = S.cycleInc ≫ (ComplexMorphism.comp f g).fB := by rw [mapCycles_comp_cycleInc]
    _ = S.cycleInc ≫ (f.fB ≫ g.fB) := rfl
    _ = (S.cycleInc ≫ f.fB) ≫ g.fB := by rw [← IsAssociative.assoc]
    _ = (mapCycles f ≫ S'.cycleInc) ≫ g.fB := by rw [mapCycles_comp_cycleInc]
    _ = mapCycles f ≫ (S'.cycleInc ≫ g.fB) := by rw [IsAssociative.assoc]
    _ = mapCycles f ≫ (mapCycles g ≫ S''.cycleInc) := by rw [mapCycles_comp_cycleInc]
    _ = (mapCycles f ≫ mapCycles g) ≫ S''.cycleInc := by rw [← IsAssociative.assoc]

theorem mapLeftHomology_comp {S S' S'' : ComplexSlice C}
    (f : ComplexMorphism S S') (g : ComplexMorphism S' S'') :
    mapLeftHomology (ComplexMorphism.comp f g) = mapLeftHomology f ≫ mapLeftHomology g := by
  have hEpi : IsEpi S.leftHomologyProj := inferInstance
  apply hEpi.cancel_right
  calc S.leftHomologyProj ≫ mapLeftHomology (ComplexMorphism.comp f g)
    _ = mapCycles (ComplexMorphism.comp f g) ≫ S''.leftHomologyProj := by
      rw [leftHomologyProj_comp_mapLeftHomology]
    _ = (mapCycles f ≫ mapCycles g) ≫ S''.leftHomologyProj := by rw [mapCycles_comp]
    _ = mapCycles f ≫ (mapCycles g ≫ S''.leftHomologyProj) := by rw [IsAssociative.assoc]
    _ = mapCycles f ≫ (S'.leftHomologyProj ≫ mapLeftHomology g) := by
      rw [leftHomologyProj_comp_mapLeftHomology]
    _ = (mapCycles f ≫ S'.leftHomologyProj) ≫ mapLeftHomology g := by rw [← IsAssociative.assoc]
    _ = (S.leftHomologyProj ≫ mapLeftHomology f) ≫ mapLeftHomology g := by
      rw [leftHomologyProj_comp_mapLeftHomology]
    _ = S.leftHomologyProj ≫ (mapLeftHomology f ≫ mapLeftHomology g) := by rw [IsAssociative.assoc]

/-- The Left Homology Functor Hᴸ : ComplexSlice C ⥤ C (Mac Lane 1963, EM45). -/
def leftHomologyFunctor : Functor (ComplexSlice C) C where
  obj S := S.leftHomology
  map f := mapLeftHomology f
  map_id S := mapLeftHomology_id S
  map_comp f g := mapLeftHomology_comp f g

end ComplexSlice

end Exact
