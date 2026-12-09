import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct.Core

universe v u

/-!
# Exact.Homological.Biproduct.Orthogonal (Derived Orthogonality of Biproducts)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.2 ("Additive Categories", pp. 194–198).

## Content
Mac Lane's Theorem 2 (Cross-Orthogonality):
The cross-relations `i₁ ≫ p₂ = 0` and `i₂ ≫ p₁ = 0` follow purely from
the additive identity `p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 pt` by subtraction.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Biproduct

variable {A B : C} (bip : Biproduct A B)

/-- Orthogonality equation 1 (Mac Lane VIII.2, p. 195): `i₁ ≫ p₂ = 0`. -/
theorem i₁_p₂ : bip.i₁ ≫ bip.p₂ = 0 := by
  have hMain : bip.i₁ ≫ bip.p₂ = (bip.i₁ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₂) := by
    calc
      bip.i₁ ≫ bip.p₂ = bip.i₁ ≫ (𝟙 bip.pt) ≫ bip.p₂ := by rw [IsLeftUnital.id_comp]
      _ = (bip.i₁ ≫ (𝟙 bip.pt)) ≫ bip.p₂ := by rw [← IsAssociative.assoc]
      _ = (bip.i₁ ≫ (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂)) ≫ bip.p₂ := by rw [bip.total_id]
      _ = ((bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) + (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂))) ≫ bip.p₂ := by
        rw [comp_add' bip.i₁ (bip.p₁ ≫ bip.i₁) (bip.p₂ ≫ bip.i₂)]
      _ = (bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) ≫ bip.p₂ + (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂)) ≫ bip.p₂ := by
        rw [add_comp' (bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂)) bip.p₂]
      _ = (bip.i₁ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₂) := by
        rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc (bip.i₁ ≫ bip.p₁)]
        rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc (bip.i₁ ≫ bip.p₂)]
  have hSimp : (bip.i₁ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₂) =
      (bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂) := by
    rw [bip.i₁_p₁, bip.i₂_p₂, IsLeftUnital.id_comp, IsRightUnital.comp_id]
  rw [hSimp] at hMain
  have hCancel : (bip.i₁ ≫ bip.p₂) + -(bip.i₁ ≫ bip.p₂) =
      ((bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂)) + -(bip.i₁ ≫ bip.p₂) := by rw [← hMain]
  rw [add_right_neg', add_assoc', add_right_neg', add_zero'] at hCancel
  exact hCancel.symm

/-- Orthogonality equation 2 (Mac Lane VIII.2, p. 195): `i₂ ≫ p₁ = 0`. -/
theorem i₂_p₁ : bip.i₂ ≫ bip.p₁ = 0 := by
  have hMain : bip.i₂ ≫ bip.p₁ = (bip.i₂ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₁) := by
    calc
      bip.i₂ ≫ bip.p₁ = bip.i₂ ≫ (𝟙 bip.pt) ≫ bip.p₁ := by rw [IsLeftUnital.id_comp]
      _ = (bip.i₂ ≫ (𝟙 bip.pt)) ≫ bip.p₁ := by rw [← IsAssociative.assoc]
      _ = (bip.i₂ ≫ (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂)) ≫ bip.p₁ := by rw [bip.total_id]
      _ = ((bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) + (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂))) ≫ bip.p₁ := by
        rw [comp_add' bip.i₂ (bip.p₁ ≫ bip.i₁) (bip.p₂ ≫ bip.i₂)]
      _ = (bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) ≫ bip.p₁ + (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂)) ≫ bip.p₁ := by
        rw [add_comp' (bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂)) bip.p₁]
      _ = (bip.i₂ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₁) := by
        rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc (bip.i₂ ≫ bip.p₁)]
        rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc (bip.i₂ ≫ bip.p₂)]
  have hSimp : (bip.i₂ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₁) =
      (bip.i₂ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₁) := by
    rw [bip.i₁_p₁, bip.i₂_p₂, IsRightUnital.comp_id, IsLeftUnital.id_comp]
  rw [hSimp] at hMain
  have hCancel : (bip.i₂ ≫ bip.p₁) + -(bip.i₂ ≫ bip.p₁) =
      ((bip.i₂ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₁)) + -(bip.i₂ ≫ bip.p₁) := by rw [← hMain]
  rw [add_right_neg', add_assoc', add_right_neg', add_zero'] at hCancel
  exact hCancel.symm

end Biproduct

end Exact
