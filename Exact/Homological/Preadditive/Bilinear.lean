import Exact.Homological.Preadditive.Core
import Exact.Homological.Preadditive.Group
import Exact.Homological.Zero

universe v u

/-!
# Exact.Homological.Preadditive.Bilinear (Linearity & Bilinear Interaction with Zero)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.2 ("Additive Categories", pp. 194–198).

## Methodological Decomposition
Establishes the fundamental bilinearity lemmas of Ab-categories:
1. Bilinearity of composition (`comp_add'`, `add_comp'`).
2. Zero absorption (`comp_zero`, `zero_comp`) deduced from distributivity.
3. Sign interactions (`comp_neg`, `neg_comp`).
4. Canonical induction of `HasZeroMorphisms`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Preadditive

variable {X Y Z : C}

theorem comp_add' (f : X ⟶ Y) (g h : Y ⟶ Z) :
    f ≫ (g + h) = (f ≫ g) + (f ≫ h) :=
  Preadditive.comp_add f g h

theorem add_comp' (f g : X ⟶ Y) (h : Y ⟶ Z) :
    (f + g) ≫ h = (f ≫ h) + (g ≫ h) :=
  Preadditive.add_comp f g h

theorem comp_zero (f : X ⟶ Y) : f ≫ (0 : Y ⟶ Z) = 0 := by
  have h : f ≫ (0 : Y ⟶ Z) = (f ≫ 0) + (f ≫ 0) := by
    calc
      f ≫ 0 = f ≫ (0 + 0) := by rw [add_zero']
      _ = (f ≫ 0) + (f ≫ 0) := by rw [comp_add']
  have hCancel : f ≫ (0 : Y ⟶ Z) + -(f ≫ 0) = ((f ≫ 0) + (f ≫ 0)) + -(f ≫ 0) := by
    rw [← h]
  rw [add_right_neg', add_assoc', add_right_neg', add_zero'] at hCancel
  exact hCancel.symm

theorem zero_comp (g : Y ⟶ Z) : (0 : X ⟶ Y) ≫ g = 0 := by
  have h : (0 : X ⟶ Y) ≫ g = (0 ≫ g) + (0 ≫ g) := by
    calc
      0 ≫ g = (0 + 0) ≫ g := by rw [add_zero']
      _ = (0 ≫ g) + (0 ≫ g) := by rw [add_comp']
  have hCancel : (0 : X ⟶ Y) ≫ g + -(0 ≫ g) = ((0 ≫ g) + (0 ≫ g)) + -(0 ≫ g) := by
    rw [← h]
  rw [add_right_neg', add_assoc', add_right_neg', add_zero'] at hCancel
  exact hCancel.symm

theorem comp_neg (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ (-g) = -(f ≫ g) := by
  have h : (f ≫ g) + (f ≫ (-g)) = 0 := by
    rw [← comp_add', add_right_neg', comp_zero]
  have h2 : -(f ≫ g) + ((f ≫ g) + (f ≫ (-g))) = -(f ≫ g) + 0 := by rw [h]
  rw [add_zero', ← add_assoc', add_left_neg', zero_add'] at h2
  exact h2

theorem neg_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (-f) ≫ g = -(f ≫ g) := by
  have h : (f ≫ g) + ((-f) ≫ g) = 0 := by
    rw [← add_comp', add_right_neg', zero_comp]
  have h2 : -(f ≫ g) + ((f ≫ g) + ((-f) ≫ g)) = -(f ≫ g) + 0 := by rw [h]
  rw [add_zero', ← add_assoc', add_left_neg', zero_add'] at h2
  exact h2

end Preadditive

/-- Every Preadditive category canonically induces `HasZeroMorphisms` (Mac Lane VIII.2). -/
instance (priority := 100) preadditiveHasZeroMorphisms : HasZeroMorphisms C where
  zeroMap _ _ := 0
  comp_zero f := Preadditive.comp_zero f
  zero_comp g := Preadditive.zero_comp g

end Exact
