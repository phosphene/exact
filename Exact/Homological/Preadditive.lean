import Exact.Category.Core
import Exact.Homological.Zero

universe v u

/-!
# Exact.Preadditive (Preadditive / Ab-Categories)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.8 ("Ab-Categories", p. 28) and
Chapter VIII.2 ("Additive Categories", pp. 194–198).

Saunders Mac Lane (1963), *Homology*, Chapter IX ("Additive Categories").

## Mathematical Definition
A category `C` is **preadditive** (or an **Ab-category**) if:
1. Every hom-set `X ⟶ Y` is endowed with the structure of an additive abelian group `(+ , - , 0)`.
2. Composition of arrows is bilinear:
   - Left distributivity: `f ≫ (g + h) = (f ≫ g) + (f ≫ h)`
   - Right distributivity: `(f + g) ≫ h = (f ≫ h) + (g ≫ h)`

From bilinearity, composition with zero is zero:
`f ≫ 0 = 0` and `0 ≫ g = 0`.
Thus every preadditive category canonically carries `HasZeroMorphisms`.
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
  add_assoc {X Y : C} (f g h : X ⟶ Y) : @Add.add _ homAdd (@Add.add _ homAdd f g) h = @Add.add _ homAdd f (@Add.add _ homAdd g h)
  zero_add {X Y : C} (f : X ⟶ Y) : @Add.add _ homAdd (@Zero.zero _ homZero) f = f
  add_zero {X Y : C} (f : X ⟶ Y) : @Add.add _ homAdd f (@Zero.zero _ homZero) = f
  add_left_neg {X Y : C} (f : X ⟶ Y) : @Add.add _ homAdd (@Neg.neg _ homNeg f) f = @Zero.zero _ homZero
  add_comm {X Y : C} (f g : X ⟶ Y) : @Add.add _ homAdd f g = @Add.add _ homAdd g f
  sub_eq_add_neg {X Y : C} (f g : X ⟶ Y) : @Sub.sub _ homSub f g = @Add.add _ homAdd f (@Neg.neg _ homNeg g)
  comp_add {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z) :
    f ≫ @Add.add _ homAdd g h = @Add.add _ homAdd (f ≫ g) (f ≫ h)
  add_comp {X Y Z : C} (f g : X ⟶ Y) (h : Y ⟶ Z) :
    @Add.add _ homAdd f g ≫ h = @Add.add _ homAdd (f ≫ h) (g ≫ h)

attribute [instance] Preadditive.homAdd Preadditive.homZero Preadditive.homNeg Preadditive.homSub

namespace Preadditive

variable [Preadditive C]

theorem add_assoc' {X Y : C} (f g h : X ⟶ Y) : (f + g) + h = f + (g + h) :=
  Preadditive.add_assoc f g h

theorem zero_add' {X Y : C} (f : X ⟶ Y) : (0 : X ⟶ Y) + f = f :=
  Preadditive.zero_add f

theorem add_zero' {X Y : C} (f : X ⟶ Y) : f + (0 : X ⟶ Y) = f :=
  Preadditive.add_zero f

theorem add_left_neg' {X Y : C} (f : X ⟶ Y) : -f + f = 0 :=
  Preadditive.add_left_neg f

theorem add_comm' {X Y : C} (f g : X ⟶ Y) : f + g = g + f :=
  Preadditive.add_comm f g

theorem add_right_neg' {X Y : C} (f : X ⟶ Y) : f + (-f) = 0 := by
  rw [add_comm', add_left_neg']

theorem sub_def {X Y : C} (f g : X ⟶ Y) : f - g = f + (-g) :=
  Preadditive.sub_eq_add_neg f g

theorem comp_add' {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z) :
    f ≫ (g + h) = (f ≫ g) + (f ≫ h) :=
  Preadditive.comp_add f g h

theorem add_comp' {X Y Z : C} (f g : X ⟶ Y) (h : Y ⟶ Z) :
    (f + g) ≫ h = (f ≫ h) + (g ≫ h) :=
  Preadditive.add_comp f g h

theorem comp_zero {X Y Z : C} (f : X ⟶ Y) : f ≫ (0 : Y ⟶ Z) = 0 := by
  have h : f ≫ (0 : Y ⟶ Z) = (f ≫ 0) + (f ≫ 0) := by
    calc
      f ≫ 0 = f ≫ (0 + 0) := by rw [add_zero']
      _ = (f ≫ 0) + (f ≫ 0) := by rw [comp_add']
  have hCancel : f ≫ (0 : Y ⟶ Z) + -(f ≫ 0) = ((f ≫ 0) + (f ≫ 0)) + -(f ≫ 0) := by
    rw [← h]
  rw [add_right_neg', add_assoc', add_right_neg', add_zero'] at hCancel
  exact hCancel.symm

theorem zero_comp {X Y Z : C} (g : Y ⟶ Z) : (0 : X ⟶ Y) ≫ g = 0 := by
  have h : (0 : X ⟶ Y) ≫ g = (0 ≫ g) + (0 ≫ g) := by
    calc
      0 ≫ g = (0 + 0) ≫ g := by rw [add_zero']
      _ = (0 ≫ g) + (0 ≫ g) := by rw [add_comp']
  have hCancel : (0 : X ⟶ Y) ≫ g + -(0 ≫ g) = ((0 ≫ g) + (0 ≫ g)) + -(0 ≫ g) := by
    rw [← h]
  rw [add_right_neg', add_assoc', add_right_neg', add_zero'] at hCancel
  exact hCancel.symm

theorem comp_neg {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ (-g) = -(f ≫ g) := by
  have h : (f ≫ g) + (f ≫ (-g)) = 0 := by
    rw [← comp_add', add_right_neg', comp_zero]
  have h2 : -(f ≫ g) + ((f ≫ g) + (f ≫ (-g))) = -(f ≫ g) + 0 := by rw [h]
  rw [add_zero', ← add_assoc', add_left_neg', zero_add'] at h2
  exact h2

theorem neg_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : (-f) ≫ g = -(f ≫ g) := by
  have h : (f ≫ g) + ((-f) ≫ g) = 0 := by
    rw [← add_comp', add_right_neg', zero_comp]
  have h2 : -(f ≫ g) + ((f ≫ g) + ((-f) ≫ g)) = -(f ≫ g) + 0 := by rw [h]
  rw [add_zero', ← add_assoc', add_left_neg', zero_add'] at h2
  exact h2

theorem comp_sub {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z) :
    f ≫ (g - h) = (f ≫ g) - (f ≫ h) := by
  rw [sub_def, comp_add', comp_neg, ← sub_def]

theorem sub_comp {X Y Z : C} (f g : X ⟶ Y) (h : Y ⟶ Z) :
    (f - g) ≫ h = (f ≫ h) - (g ≫ h) := by
  rw [sub_def, add_comp', neg_comp, ← sub_def]

theorem sub_self {X Y : C} (f : X ⟶ Y) : f - f = 0 := by
  rw [sub_def, add_right_neg']

theorem sub_eq_zero {X Y : C} {f g : X ⟶ Y} (h : f = g) : f - g = 0 := by
  rw [h, sub_self]

theorem eq_of_sub_eq_zero {X Y : C} {f g : X ⟶ Y} (h : f - g = 0) : f = g := by
  have h1 : (f - g) + g = (0 : X ⟶ Y) + g := by rw [h]
  rw [zero_add'] at h1
  rw [sub_def] at h1
  rw [add_assoc', add_left_neg', add_zero'] at h1
  exact h1

theorem sub_eq_zero_iff {X Y : C} (f g : X ⟶ Y) : f - g = 0 ↔ f = g :=
  ⟨eq_of_sub_eq_zero, sub_eq_zero⟩

theorem neg_zero' {X Y : C} : (- (0 : X ⟶ Y)) = 0 := by
  have h : 0 + -(0 : X ⟶ Y) = 0 := add_right_neg' (0 : X ⟶ Y)
  rw [zero_add'] at h
  exact h

theorem sub_zero' {X Y : C} (f : X ⟶ Y) : f - 0 = f := by
  rw [sub_def, neg_zero', add_zero']

end Preadditive

/-- Every Preadditive category canonically induces `HasZeroMorphisms` (Mac Lane VIII.2). -/
instance (priority := 100) preadditiveHasZeroMorphisms [Preadditive C] : HasZeroMorphisms C where
  zeroMap _ _ := 0
  comp_zero f := Preadditive.comp_zero f
  zero_comp g := Preadditive.zero_comp g

end Exact
