import Batteries.Data.List.Basic

universe v u

/-!
# Exact.Category (Decomposed Categorical Primitives & Dualization)

## Conceptual Genealogy
- Layer 0 (`Quiver`): [BM41] Ch. XI (relations) -> [EM45] Sec. 3 -> [CWM71] Ch. II.7.
- Layer 1 (`HasId`, `HasComp`): [BM41] Ch. VI (Brandt groupoids & semigroups) -> [EM45] Sec. 2 -> [CWM71] Ch. I.1.
- Layer 2 (`IsAssociative`, `IsLeftUnital`, `IsRightUnital`, `IsUnital`):
  [BM41] Ch. VI.2 (postulates for groups) -> [Kn63] Ch. 7 (axiomatic independence) -> [CWM71] Ch. I.1.
- Layer 3 (`Category`, `Op`): [BM41] Ch. XI.3 (Lattice Duality) -> [EM45] Sec. 4 -> [CWM71] Ch. I.2 & Ch. II.2.

## Architectural Principle
Pure category theory formalized under the Discrete Form Theory (DFT) discipline:
atomic typeclasses (`Quiver`, `HasId`, `HasComp`, `IsAssociative`, `IsLeftUnital`, `IsRightUnital`),
zero non-foundational axioms, zero Mathlib dependencies.
-/

namespace Exact

/-- Layer 0: Raw directed graph (quiver) data.
    Promoting carrier of edge relations from `Prop` (proof-irrelevant) to `Type v` (proof-relevant). -/
class Quiver (obj : Type u) where
  Hom : obj → obj → Type v

infixr:10 " ⟶ " => Quiver.Hom
infixr:10 " --> " => Quiver.Hom

/-- Layer 1a: Atomic identity morphism assignment. -/
class HasId (obj : Type u) [Quiver.{v} obj] where
  id (X : obj) : X ⟶ X

notation "𝟙" => HasId.id
def id_ (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] (X : obj) : X ⟶ X := 𝟙 X

/-- Layer 1b: Atomic arrow composition in diagrammatic order. -/
class HasComp (obj : Type u) [Quiver.{v} obj] where
  comp {X Y Z : obj} : (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z)

infixr:80 " ≫ " => HasComp.comp
infixr:80 " >> " => HasComp.comp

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

/-- Layer 3a: Complete Mac Lane Category assembled from atomic layers. -/
class Category (obj : Type u) extends
  Quiver.{v} obj, HasId.{v} obj, HasComp.{v} obj, IsAssociative.{v} obj, IsUnital.{v} obj

/-- Layer 3b: Opposite (dual) category wrapper.
    Genealogy: [BM41] Ch. XI.3 (Lattice Duality) -> [EM45] Sec. 4 -> [CWM71] Ch. II.2. -/
structure Op (obj : Type u) where
  unop : obj

instance (obj : Type u) [Q : Quiver.{v} obj] : Quiver.{v} (Op obj) where
  Hom X Y := Y.unop ⟶ X.unop

instance (obj : Type u) [Quiver.{v} obj] [I : HasId.{v} obj] : HasId.{v} (Op obj) where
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

instance (obj : Type u) [Category.{v} obj] : Category (Op obj) where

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
