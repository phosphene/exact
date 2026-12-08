import Exact.Category.Core.Quiver
import Exact.Category.Core.ArrowOps
import Exact.Category.Core.Laws
import Exact.Category.Core.Op

universe v u

/-!
# Exact.Category.Core (Assembled Mac Lane Category Structure)

## Conceptual Genealogy
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter XI.
- Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural Equivalences", §2.
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter I.1–2.

## Content
Layer 3a: Complete Mac Lane Category assembled from atomic layers:
- `Category obj`: bundles `Quiver`, `HasId`, `HasComp`, `IsAssociative`, and `IsUnital`.
- `Category (Op obj)`: opposite category instance.
- Fundamental arrow classifications:
  - `Iso C X Y`: Two-sided invertible arrows.
  - `IsMono f`: Left-cancellable morphisms.
  - `IsEpi f`: Right-cancellable morphisms.
-/

namespace Exact

/-- Layer 3a: Complete Mac Lane Category assembled from atomic layers. -/
class Category (obj : Type u) extends
  Quiver.{v} obj, HasId.{v} obj, HasComp.{v} obj, IsAssociative.{v} obj, IsUnital.{v} obj

instance (obj : Type u) [Category.{v} obj] : Category (Op obj) where

/-- Two-sided invertible arrows (isomorphisms). -/
structure Iso (C : Type u) [Category.{v} C] (X Y : C) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  hom_inv_id : hom ≫ inv = 𝟙 X
  inv_hom_id : inv ≫ hom = 𝟙 Y

/-- Monomorphisms: left-cancellable arrows. -/
class IsMono {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop where
  cancel_left : ∀ {Z : C} (g h : Z ⟶ X), g ≫ f = h ≫ f → g = h

/-- Epimorphisms: right-cancellable arrows. -/
class IsEpi {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop where
  cancel_right : ∀ {Z : C} (g h : Y ⟶ Z), f ≫ g = f ≫ h → g = h

end Exact
