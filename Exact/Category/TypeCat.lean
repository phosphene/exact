import Exact.Category.Core
import Exact.Category.Core.Op

universe u

/-!
# Exact.Category.TypeCat (The Category Type of Types and Functions)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 2 ("Examples of Categories", p. 239).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter I.2 ("The Category of Sets").

## Content
Category instance on `Type u` where morphisms are standard functions `X → Y`.
-/

namespace Exact

instance : Quiver.{u, u + 1} (Type u) where
  Hom X Y := X → Y

instance : HasId.{u, u + 1} (Type u) where
  id _ := id

instance : HasComp.{u, u + 1} (Type u) where
  comp f g := g ∘ f

instance : IsAssociative.{u, u + 1} (Type u) where
  assoc _ _ _ := rfl

instance : IsLeftUnital.{u, u + 1} (Type u) where
  id_comp _ := rfl

instance : IsRightUnital.{u, u + 1} (Type u) where
  comp_id _ := rfl

instance : IsUnital.{u, u + 1} (Type u) where

instance : Category.{u, u + 1} (Type u) where

end Exact
