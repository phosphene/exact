import Exact.Category.Core
import Exact.Homological.Complex.Slice
import Exact.Homological.Complex.Morphism

universe v u

/-!
# Exact.Homological.Complex.Category (Category of Complex Slices)

## Conceptual Genealogy
Saunders Mac Lane (1963), *Homology*, Chapter II.1 ("Complexes", p. 36).

## Content
Category instance for `ComplexSlice C`, where morphisms are `ComplexMorphism S S'`.
-/

namespace Exact

open Preadditive

variable (C : Type u) [Category.{v} C] [Preadditive C]

instance : Quiver.{v} (ComplexSlice C) where
  Hom S S' := ComplexMorphism S S'

instance : HasId.{v} (ComplexSlice C) where
  id S := ComplexMorphism.id S

instance : HasComp.{v} (ComplexSlice C) where
  comp f g := ComplexMorphism.comp f g

instance : IsAssociative.{v} (ComplexSlice C) where
  assoc f g h := by
    apply ComplexMorphism.ext
    · exact IsAssociative.assoc f.fA g.fA h.fA
    · exact IsAssociative.assoc f.fB g.fB h.fB
    · exact IsAssociative.assoc f.fC g.fC h.fC

instance : IsLeftUnital.{v} (ComplexSlice C) where
  id_comp f := by
    apply ComplexMorphism.ext
    · exact IsLeftUnital.id_comp f.fA
    · exact IsLeftUnital.id_comp f.fB
    · exact IsLeftUnital.id_comp f.fC

instance : IsRightUnital.{v} (ComplexSlice C) where
  comp_id f := by
    apply ComplexMorphism.ext
    · exact IsRightUnital.comp_id f.fA
    · exact IsRightUnital.comp_id f.fB
    · exact IsRightUnital.comp_id f.fC

instance : IsUnital.{v} (ComplexSlice C) where

instance : Category.{v} (ComplexSlice C) where

end Exact
