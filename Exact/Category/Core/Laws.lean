import Exact.Category.Core.Quiver
import Exact.Category.Core.ArrowOps

universe v u

/-!
# Exact.Category.Core.Laws (Associativity, Left Unitality, and Right Unitality)

## Conceptual Genealogy
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter VI.2 (postulates for groups).
- G. T. Kneebone (1963), *Mathematical Logic*, Chapter 7 (axiomatic independence).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter I.1.

## Content
Layer 2: Atomic equational laws for arrow composition and identities:
- `IsAssociative`: $(f ≫ g) ≫ h = f ≫ (g ≫ h)$.
- `IsLeftUnital`: $𝟙 X ≫ f = f$.
- `IsRightUnital`: $f ≫ 𝟙 Y = f$.
- `IsUnital`: combined two-sided unitality.
All unit and associativity laws are tagged `@[simp]`.
-/

namespace Exact

/-- Layer 2a: Associativity of arrow composition. -/
class IsAssociative (obj : Type u) [Quiver.{v} obj] [HasComp.{v} obj] : Prop where
  assoc {W X Y Z : obj} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h)

attribute [simp] IsAssociative.assoc

/-- Layer 2b: Left unit law for identity morphisms. -/
class IsLeftUnital (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] [HasComp.{v} obj] : Prop where
  id_comp {X Y : obj} (f : X ⟶ Y) : 𝟙 X ≫ f = f

attribute [simp] IsLeftUnital.id_comp

/-- Layer 2c: Right unit law for identity morphisms. -/
class IsRightUnital (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] [HasComp.{v} obj] : Prop where
  comp_id {X Y : obj} (f : X ⟶ Y) : f ≫ 𝟙 Y = f

attribute [simp] IsRightUnital.comp_id

/-- Layer 2d: Combined two-sided unitality. -/
class IsUnital (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] [HasComp.{v} obj] : Prop extends
  IsLeftUnital.{v} obj, IsRightUnital.{v} obj

end Exact
