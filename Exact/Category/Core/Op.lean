import Exact.Category.Core.Quiver
import Exact.Category.Core.ArrowOps
import Exact.Category.Core.Laws

universe v u

/-!
# Exact.Category.Core.Op (Opposite / Dual Category Construction)

## Conceptual Genealogy
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter XI.3 (Lattice Duality).
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Functors", pp. 244–248).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.2.

## Content
Layer 3b: Opposite (dual) category wrapper `Op obj` interchanging domain and codomain:
- `Quiver (Op obj)` reversing arrows.
- `HasId (Op obj)` preserving identity.
- `HasComp (Op obj)` flipping composition order.
- Duality preserves associativity and swaps left/right unit laws.
- `Category (Op obj)` instance.
-/

namespace Exact

/-- Layer 3b: Opposite (dual) category wrapper.
    Genealogy: [BM41] Ch. XI.3 (Lattice Duality) -> [EM45] Sec. 4 -> [CWM71] Ch. II.2. -/
structure Op (obj : Type u) where
  unop : obj

instance (obj : Type u) [Quiver.{v} obj] : Quiver.{v} (Op obj) where
  Hom X Y := Y.unop ⟶ X.unop

instance (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] : HasId.{v} (Op obj) where
  id X := (𝟙 X.unop : X.unop ⟶ X.unop)

instance (obj : Type u) [Quiver.{v} obj] [C : HasComp.{v} obj] : HasComp.{v} (Op obj) where
  comp {X Y Z} (f : Y.unop ⟶ X.unop) (g : Z.unop ⟶ Y.unop) :=
    HasComp.comp (obj := obj) g f

instance (obj : Type u) [Quiver.{v} obj] [HasComp.{v} obj] [A : IsAssociative.{v} obj] :
    IsAssociative (Op obj) where
  assoc {W X Y Z} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :=
    (A.assoc (W := Z.unop) (X := Y.unop) (Y := X.unop) (Z := W.unop) h g f).symm

instance (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] [HasComp.{v} obj] [R : IsRightUnital.{v} obj] :
    IsLeftUnital (Op obj) where
  id_comp {X Y} (f : X ⟶ Y) := R.comp_id (X := Y.unop) (Y := X.unop) f

instance (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] [HasComp.{v} obj] [L : IsLeftUnital.{v} obj] :
    IsRightUnital (Op obj) where
  comp_id {X Y} (f : X ⟶ Y) := L.id_comp (X := Y.unop) (Y := X.unop) f

instance (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] [HasComp.{v} obj] [IsLeftUnital.{v} obj] [IsRightUnital.{v} obj] :
    IsUnital (Op obj) where

end Exact
