import Exact.Category.Core
import Exact.Category.TypeCat
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

universe u

/-!
# Exact.Functor.Representable.Covariant (Covariant Hom-Functor h^X)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Functors of Two Variables", pp. 244–248).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.3 & III.2.

## Content
The covariant representable Hom-functor $h^X = \operatorname{Hom}(X, -) : C \⥤ \mathbf{Type}$.
-/

namespace Exact.Functor.Representable

open Exact

/-- The covariant Hom-functor h^X = Hom(X, -) : C ⥤ Type u. -/
def homFrom {C : Type (u + 1)} [Category.{u} C] (X : C) : Functor C (Type u) where
  obj Y := X ⟶ Y
  map {Y Z} g := fun (f : X ⟶ Y) => f ≫ g
  map_id Y := by
    funext f
    exact IsRightUnital.comp_id f
  map_comp {Y Z W} g h := by
    funext f
    -- in Type u, comp f' g' is g' ∘ f', so (map g ≫ map h) f = (map h) ((map g) f) = (f ≫ g) ≫ h
    -- and map (g ≫ h) f = f ≫ (g ≫ h)
    exact (IsAssociative.assoc f g h).symm

end Exact.Functor.Representable
