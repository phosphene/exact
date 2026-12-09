import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct

universe v u

/-!
# Exact.Homological.Limit.Pushout.MonoDiff (Monodromy of Biproduct Difference Arrow)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204, Proposition 2 Dual).

## Content
`diff_is_mono_of_f_mono`: The difference arrow `f ≫ i₁ - g ≫ i₂ : A ⟶ B ⊕ C_obj`
on the biproduct `B ⊕ C_obj` is a monomorphism whenever `f` is a monomorphism.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Theorem (Mac Lane VIII.4 Prop 2 Dual):**
    The difference arrow `f ≫ i₁ - g ≫ i₂ : A ⟶ B ⊕ C_obj` on the biproduct `B ⊕ C_obj`
    is a monomorphism whenever `f` is a monomorphism. -/
theorem diff_is_mono_of_f_mono {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) [hf : IsMono f] (g : A ⟶ C_obj) :
    IsMono (f ≫ bip.i₁ - g ≫ bip.i₂) where
  cancel_left {W} u v hComp := by
    have hDiffComp : (u - v) ≫ (f ≫ bip.i₁ - g ≫ bip.i₂) = 0 := by
      rw [sub_comp, hComp, sub_self]
    have hZero : (u - v) ≫ f = 0 := by
      have h1 : ((u - v) ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = 0 := by
        rw [hDiffComp, zero_comp]
      have hSubComp : ((u - v) ≫ (f ≫ bip.i₁) - (u - v) ≫ (g ≫ bip.i₂)) ≫ bip.p₁ =
        ((u - v) ≫ (f ≫ bip.i₁)) ≫ bip.p₁ - ((u - v) ≫ (g ≫ bip.i₂)) ≫ bip.p₁ := by rw [sub_comp]
      have hTerm1 : ((u - v) ≫ (f ≫ bip.i₁)) ≫ bip.p₁ = ((u - v) ≫ f) ≫ (bip.i₁ ≫ bip.p₁) := by
        rw [← IsAssociative.assoc (u - v) f bip.i₁, IsAssociative.assoc ((u - v) ≫ f) bip.i₁ bip.p₁]
      have hTerm2 : ((u - v) ≫ (g ≫ bip.i₂)) ≫ bip.p₁ = ((u - v) ≫ g) ≫ (bip.i₂ ≫ bip.p₁) := by
        rw [← IsAssociative.assoc (u - v) g bip.i₂, IsAssociative.assoc ((u - v) ≫ g) bip.i₂ bip.p₁]
      have hBase : ((u - v) ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ =
        ((u - v) ≫ f) ≫ (bip.i₁ ≫ bip.p₁) - ((u - v) ≫ g) ≫ (bip.i₂ ≫ bip.p₁) := by
        rw [comp_sub, hSubComp, hTerm1, hTerm2]
      have h2 : ((u - v) ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = (u - v) ≫ f := by
        rw [hBase, bip.i₁_p₁, bip.i₂_p₁, IsRightUnital.comp_id, comp_zero, sub_zero']
      rw [h2.symm, h1]
    have hu_v_zero : u - v = 0 := by
      apply hf.cancel_left
      calc
        (u - v) ≫ f = 0 := hZero
        _ = 0 ≫ f := (zero_comp f).symm
    exact eq_of_sub_eq_zero hu_v_zero

end Exact
