import Exact.Category.Core
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor
import Exact.Category.Product.Basic

universe v₁ u₁ v₂ u₂

/-!
# Exact.Category.Product.Projections (Canonical Projection Functors)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Functors of Two Variables", pp. 244–248).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.3.

## Content
Left and right projection functors $\pi_1 : C \times D \⥤ C$ and $\pi_2 : C \times D \⥤ D$.
-/

namespace Exact.Category.Product

open Exact

/-- Canonical left projection functor π₁ : C × D ⥤ C. -/
def fstFunctor (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] :
    Functor (C × D) C where
  obj X := X.1
  map f := f.fst
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical right projection functor π₂ : C × D ⥤ D. -/
def sndFunctor (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] :
    Functor (C × D) D where
  obj X := X.2
  map f := f.snd
  map_id _ := rfl
  map_comp _ _ := rfl

end Exact.Category.Product
