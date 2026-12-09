import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct.Universal
import Exact.Homological.Biproduct.Core
import Exact.Homological.Biproduct.Orthogonal

universe v u

/-!
# Exact.Homological.Biproduct.Coproduct (Mac Lane's Theorem 2 Part B: Binary Coproducts)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.2 ("Additive Categories", pp. 194–198).

## Content
- `Biproduct.isCoproduct`: Every internal biproduct diagram is a categorical binary coproduct.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Biproduct

variable {A B : C} (bip : Biproduct A B)

/-- **Theorem 2 Part B (Mac Lane VIII.2):**
    Every biproduct diagram is a categorical binary coproduct. -/
def isCoproduct : IsCoproduct A B bip.pt bip.i₁ bip.i₂ where
  desc {Z} g₁ g₂ := bip.p₁ ≫ g₁ + bip.p₂ ≫ g₂
  i₁_desc {Z} g₁ g₂ := by
    calc
      bip.i₁ ≫ (bip.p₁ ≫ g₁ + bip.p₂ ≫ g₂)
        = bip.i₁ ≫ (bip.p₁ ≫ g₁) + bip.i₁ ≫ (bip.p₂ ≫ g₂) := by rw [comp_add']
      _ = (bip.i₁ ≫ bip.p₁) ≫ g₁ + (bip.i₁ ≫ bip.p₂) ≫ g₂ := by rw [← IsAssociative.assoc, ← IsAssociative.assoc]
      _ = (𝟙 A) ≫ g₁ + 0 ≫ g₂ := by rw [bip.i₁_p₁, bip.i₁_p₂]
      _ = g₁ + 0 := by rw [IsLeftUnital.id_comp, zero_comp]
      _ = g₁ := by rw [add_zero']
  i₂_desc {Z} g₁ g₂ := by
    calc
      bip.i₂ ≫ (bip.p₁ ≫ g₁ + bip.p₂ ≫ g₂)
        = bip.i₂ ≫ (bip.p₁ ≫ g₁) + bip.i₂ ≫ (bip.p₂ ≫ g₂) := by rw [comp_add']
      _ = (bip.i₂ ≫ bip.p₁) ≫ g₁ + (bip.i₂ ≫ bip.p₂) ≫ g₂ := by rw [← IsAssociative.assoc, ← IsAssociative.assoc]
      _ = (bip.i₂ ≫ bip.p₁) ≫ g₁ + (𝟙 B) ≫ g₂ := by rw [bip.i₂_p₂]
      _ = 0 ≫ g₁ + g₂ := by rw [bip.i₂_p₁, IsLeftUnital.id_comp]
      _ = 0 + g₂ := by rw [zero_comp]
      _ = g₂ := by rw [zero_add']
  uniq {Z} g₁ g₂ k hk₁ hk₂ := by
    calc
      k = (𝟙 bip.pt) ≫ k := (IsLeftUnital.id_comp k).symm
      _ = (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂) ≫ k := by rw [bip.total_id]
      _ = (bip.p₁ ≫ bip.i₁) ≫ k + (bip.p₂ ≫ bip.i₂) ≫ k := by rw [add_comp']
      _ = bip.p₁ ≫ (bip.i₁ ≫ k) + bip.p₂ ≫ (bip.i₂ ≫ k) := by rw [IsAssociative.assoc, IsAssociative.assoc]
      _ = bip.p₁ ≫ g₁ + bip.p₂ ≫ g₂ := by rw [hk₁, hk₂]

end Biproduct

end Exact
