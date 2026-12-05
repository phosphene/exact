import Batteries.Data.List.Basic

universe v u

/-!
# Exact.Category (Decomposed Categorical Primitives)

## Architectural Principle
Pure category theory formalized under the Discrete Form Theory (DFT) discipline:
atomic typeclasses (`Quiver`, `HasId`, `HasComp`, `IsAssociative`, `IsUnital`),
zero non-foundational axioms, zero Mathlib dependencies.
-/

namespace Exact

class Quiver (obj : Type u) where
  Hom : obj → obj → Type v

infixr:10 " ⟶ " => Quiver.Hom

class HasId (obj : Type u) [Quiver.{v} obj] where
  id (X : obj) : X ⟶ X

notation "𝟙" => HasId.id

class HasComp (obj : Type u) [Quiver.{v} obj] where
  comp {X Y Z : obj} : (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z)

infixr:80 " ≫ " => HasComp.comp

class IsAssociative (obj : Type u) [Quiver.{v} obj] [HasComp.{v} obj] : Prop where
  assoc {W X Y Z : obj} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h)

class IsLeftUnital (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] [HasComp.{v} obj] : Prop where
  id_comp {X Y : obj} (f : X ⟶ Y) : 𝟙 X ≫ f = f

class IsRightUnital (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] [HasComp.{v} obj] : Prop where
  comp_id {X Y : obj} (f : X ⟶ Y) : f ≫ 𝟙 Y = f

class IsUnital (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] [HasComp.{v} obj] : Prop extends
  IsLeftUnital.{v} obj, IsRightUnital.{v} obj

class Category (obj : Type u) extends
  Quiver.{v} obj, HasId.{v} obj, HasComp.{v} obj, IsAssociative.{v} obj, IsUnital.{v} obj

structure Iso (C : Type u) [Category.{v} C] (X Y : C) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  hom_inv_id : hom ≫ inv = 𝟙 X
  inv_hom_id : inv ≫ hom = 𝟙 Y

class IsMono {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop where
  cancel_left : ∀ {Z : C} (g h : Z ⟶ X), g ≫ f = h ≫ f → g = h

class IsEpi {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop where
  cancel_right : ∀ {Z : C} (g h : Y ⟶ Z), f ≫ g = f ≫ h → g = h

end Exact
