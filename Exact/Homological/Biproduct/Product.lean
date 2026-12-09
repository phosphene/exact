import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct.Universal
import Exact.Homological.Biproduct.Core
import Exact.Homological.Biproduct.Orthogonal

universe v u

/-!
# Exact.Homological.Biproduct.Product (Mac Lane's Theorem 2 Part A: Binary Products)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.2 ("Additive Categories", pp. 194–198).

## Content
- `Biproduct.isProduct`: Every internal biproduct diagram is a categorical binary product.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Biproduct

variable {A B : C} (bip : Biproduct A B)

/-- **Theorem 2 Part A (Mac Lane VIII.2):**
    Every biproduct diagram is a categorical binary product. -/
def isProduct : IsProduct A B bip.pt bip.p₁ bip.p₂ where
  lift {D} f₁ f₂ := f₁ ≫ bip.i₁ + f₂ ≫ bip.i₂
  lift_p₁ {D} f₁ f₂ := by
    calc
      (f₁ ≫ bip.i₁ + f₂ ≫ bip.i₂) ≫ bip.p₁
        = (f₁ ≫ bip.i₁) ≫ bip.p₁ + (f₂ ≫ bip.i₂) ≫ bip.p₁ := by rw [add_comp']
      _ = f₁ ≫ (bip.i₁ ≫ bip.p₁) + f₂ ≫ (bip.i₂ ≫ bip.p₁) := by rw [IsAssociative.assoc, IsAssociative.assoc]
      _ = f₁ ≫ 𝟙 A + f₂ ≫ 0 := by rw [bip.i₁_p₁, bip.i₂_p₁]
      _ = f₁ + 0 := by rw [IsRightUnital.comp_id, comp_zero]
      _ = f₁ := by rw [add_zero']
  lift_p₂ {D} f₁ f₂ := by
    calc
      (f₁ ≫ bip.i₁ + f₂ ≫ bip.i₂) ≫ bip.p₂
        = (f₁ ≫ bip.i₁) ≫ bip.p₂ + (f₂ ≫ bip.i₂) ≫ bip.p₂ := by rw [add_comp']
      _ = f₁ ≫ (bip.i₁ ≫ bip.p₂) + f₂ ≫ (bip.i₂ ≫ bip.p₂) := by rw [IsAssociative.assoc, IsAssociative.assoc]
      _ = f₁ ≫ 0 + f₂ ≫ 𝟙 B := by rw [bip.i₁_p₂, bip.i₂_p₂]
      _ = 0 + f₂ := by rw [comp_zero, IsRightUnital.comp_id]
      _ = f₂ := by rw [zero_add']
  uniq {D} f₁ f₂ h hp₁ hp₂ := by
    calc
      h = h ≫ 𝟙 bip.pt := (IsRightUnital.comp_id h).symm
      _ = h ≫ (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂) := by rw [bip.total_id]
      _ = h ≫ (bip.p₁ ≫ bip.i₁) + h ≫ (bip.p₂ ≫ bip.i₂) := by rw [comp_add']
      _ = (h ≫ bip.p₁) ≫ bip.i₁ + (h ≫ bip.p₂) ≫ bip.i₂ := by rw [← IsAssociative.assoc, ← IsAssociative.assoc]
      _ = f₁ ≫ bip.i₁ + f₂ ≫ bip.i₂ := by rw [hp₁, hp₂]

end Biproduct

end Exact
