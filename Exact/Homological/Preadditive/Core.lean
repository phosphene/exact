import Exact.Category.Core

universe v u

/-!
# Exact.Homological.Preadditive.Core (Preadditive / Ab-Category Axioms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.8 ("Ab-Categories", p. 28) and
Chapter VIII.2 ("Additive Categories", pp. 194–198).
Saunders Mac Lane (1963), *Homology*, Chapter IX ("Additive Categories").

## Methodological Decomposition
Defines the `Preadditive C` typeclass requiring each hom-set `X ⟶ Y` to form an
additive abelian group with composition being bilinear (distributive on left and right).
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

set_option warn.classDefReducibility false

/-- A Preadditive category (or Ab-category): each hom-set is an abelian group,
    and composition of morphisms is bilinear (Mac Lane I.8, VIII.2). -/
class Preadditive (C : Type u) [Category.{v} C] where
  homAdd {X Y : C} : Add (X ⟶ Y)
  homZero {X Y : C} : Zero (X ⟶ Y)
  homNeg {X Y : C} : Neg (X ⟶ Y)
  homSub {X Y : C} : Sub (X ⟶ Y)
  add_assoc {X Y : C} (f g h : X ⟶ Y) :
    @Add.add _ homAdd (@Add.add _ homAdd f g) h = @Add.add _ homAdd f (@Add.add _ homAdd g h)
  zero_add {X Y : C} (f : X ⟶ Y) : @Add.add _ homAdd (@Zero.zero _ homZero) f = f
  add_zero {X Y : C} (f : X ⟶ Y) : @Add.add _ homAdd f (@Zero.zero _ homZero) = f
  add_left_neg {X Y : C} (f : X ⟶ Y) :
    @Add.add _ homAdd (@Neg.neg _ homNeg f) f = @Zero.zero _ homZero
  add_comm {X Y : C} (f g : X ⟶ Y) : @Add.add _ homAdd f g = @Add.add _ homAdd g f
  sub_eq_add_neg {X Y : C} (f g : X ⟶ Y) :
    @Sub.sub _ homSub f g = @Add.add _ homAdd f (@Neg.neg _ homNeg g)
  comp_add {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z) :
    f ≫ @Add.add _ homAdd g h = @Add.add _ homAdd (f ≫ g) (f ≫ h)
  add_comp {X Y Z : C} (f g : X ⟶ Y) (h : Y ⟶ Z) :
    @Add.add _ homAdd f g ≫ h = @Add.add _ homAdd (f ≫ h) (g ≫ h)

attribute [instance] Preadditive.homAdd Preadditive.homZero Preadditive.homNeg Preadditive.homSub

end Exact
