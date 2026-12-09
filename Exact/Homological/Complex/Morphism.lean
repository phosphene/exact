import Exact.Homological.Complex.Slice

universe v u

/-!
# Exact.Homological.Complex.Morphism (Morphisms of Complex Slices)

## Conceptual Genealogy
Saunders Mac Lane (1963), *Homology*, Chapter II.1 ("Complexes", p. 36).

## Content
Morphisms between 3-term complex slices: commuting ladders
`f_A : A ⟶ A'`, `f_B : B ⟶ B'`, `f_C : C ⟶ C'` satisfying
`d₁ ≫ f_B = f_A ≫ d₁'` and `d₂ ≫ f_C = f_B ≫ d₂'`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism of complex slices `f : S ⟶ S'`. -/
structure ComplexMorphism (S S' : ComplexSlice C) where
  fA : S.A ⟶ S'.A
  fB : S.B ⟶ S'.B
  fC : S.C_obj ⟶ S'.C_obj
  comm1 : S.d1 ≫ fB = fA ≫ S'.d1
  comm2 : S.d2 ≫ fC = fB ≫ S'.d2

namespace ComplexMorphism

variable {S S' S'' : ComplexSlice C}

/-- Identity morphism on a complex slice. -/
def id (S : ComplexSlice C) : ComplexMorphism S S where
  fA := 𝟙 S.A
  fB := 𝟙 S.B
  fC := 𝟙 S.C_obj
  comm1 := by rw [IsRightUnital.comp_id, IsLeftUnital.id_comp]
  comm2 := by rw [IsRightUnital.comp_id, IsLeftUnital.id_comp]

/-- Composition of complex slice morphisms. -/
def comp (f : ComplexMorphism S S') (g : ComplexMorphism S' S'') :
    ComplexMorphism S S'' where
  fA := f.fA ≫ g.fA
  fB := f.fB ≫ g.fB
  fC := f.fC ≫ g.fC
  comm1 := by
    calc
      S.d1 ≫ (f.fB ≫ g.fB) = (S.d1 ≫ f.fB) ≫ g.fB := by rw [← IsAssociative.assoc]
      _ = (f.fA ≫ S'.d1) ≫ g.fB := by rw [f.comm1]
      _ = f.fA ≫ (S'.d1 ≫ g.fB) := by rw [IsAssociative.assoc]
      _ = f.fA ≫ (g.fA ≫ S''.d1) := by rw [g.comm1]
      _ = (f.fA ≫ g.fA) ≫ S''.d1 := by rw [← IsAssociative.assoc]
  comm2 := by
    calc
      S.d2 ≫ (f.fC ≫ g.fC) = (S.d2 ≫ f.fC) ≫ g.fC := by rw [← IsAssociative.assoc]
      _ = (f.fB ≫ S'.d2) ≫ g.fC := by rw [f.comm2]
      _ = f.fB ≫ (S'.d2 ≫ g.fC) := by rw [IsAssociative.assoc]
      _ = f.fB ≫ (g.fB ≫ S''.d2) := by rw [g.comm2]
      _ = (f.fB ≫ g.fB) ≫ S''.d2 := by rw [← IsAssociative.assoc]

theorem ext {f g : ComplexMorphism S S'}
    (hA : f.fA = g.fA) (hB : f.fB = g.fB) (hC : f.fC = g.fC) : f = g := by
  cases f; cases g; congr

end ComplexMorphism

end Exact
