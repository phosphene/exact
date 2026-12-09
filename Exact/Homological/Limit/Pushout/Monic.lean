import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct

universe v u

/-!
# Exact.Homological.Limit.Pushout.Monic (Pushout Preserves Monomorphisms in Abelian Category)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204 & p. 207, Proposition 2 Dual).

## Content
`pushout_mono_of_mono_in_abelian`: In an abelian category, if `f : A ⟶ B` is monic,
then the pushout injection `i₂ ≫ q : C_obj ⟶ P` is a monomorphism.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Theorem (Mac Lane VIII.4 Prop 2 Dual): Pushout of Monic is Monic in Abelian Category**
    In an abelian category, if `f : A ⟶ B` is monic, then the pushout injection
    `i₂ ≫ q : C_obj ⟶ P` is a monomorphism. -/
theorem pushout_mono_of_mono_in_abelian {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) [hf : IsMono f] (g : A ⟶ C_obj)
    {P : C} (q : bip.pt ⟶ P) (_hq : IsCokernel (f ≫ bip.i₁ - g ≫ bip.i₂) q)
    {K : C} (_k : K ⟶ bip.pt) (hk : IsKernel (f ≫ bip.i₁ - g ≫ bip.i₂) q) :
    IsMono (bip.i₂ ≫ q) where
  cancel_left {W} u v hComp := by
    have hDiffComp : (u - v) ≫ (bip.i₂ ≫ q) = 0 := by
      rw [sub_comp, hComp, sub_self]
    have hZeroQ : ((u - v) ≫ bip.i₂) ≫ q = 0 := by
      calc
        ((u - v) ≫ bip.i₂) ≫ q = (u - v) ≫ (bip.i₂ ≫ q) := by rw [IsAssociative.assoc]
        _ = 0 := hDiffComp
    let w := hk.lift ((u - v) ≫ bip.i₂) hZeroQ
    have hwComm : w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂) = (u - v) ≫ bip.i₂ :=
      hk.lift_comm ((u - v) ≫ bip.i₂) hZeroQ
    have hZeroW : w ≫ f = 0 := by
      have h1 : (w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = ((u - v) ≫ bip.i₂) ≫ bip.p₁ := by
        rw [hwComm]
      have hSubComp : (w ≫ (f ≫ bip.i₁) - w ≫ (g ≫ bip.i₂)) ≫ bip.p₁ =
        (w ≫ (f ≫ bip.i₁)) ≫ bip.p₁ - (w ≫ (g ≫ bip.i₂)) ≫ bip.p₁ := by rw [sub_comp]
      have hTerm1 : (w ≫ (f ≫ bip.i₁)) ≫ bip.p₁ = (w ≫ f) ≫ (bip.i₁ ≫ bip.p₁) := by
        rw [← IsAssociative.assoc w f bip.i₁, IsAssociative.assoc (w ≫ f) bip.i₁ bip.p₁]
      have hTerm2 : (w ≫ (g ≫ bip.i₂)) ≫ bip.p₁ = (w ≫ g) ≫ (bip.i₂ ≫ bip.p₁) := by
        rw [← IsAssociative.assoc w g bip.i₂, IsAssociative.assoc (w ≫ g) bip.i₂ bip.p₁]
      have hBase : (w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ =
        (w ≫ f) ≫ (bip.i₁ ≫ bip.p₁) - (w ≫ g) ≫ (bip.i₂ ≫ bip.p₁) := by
        rw [comp_sub, hSubComp, hTerm1, hTerm2]
      have hLHS : (w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = w ≫ f := by
        rw [hBase, bip.i₁_p₁, bip.i₂_p₁, IsRightUnital.comp_id, comp_zero, sub_zero']
      have hRHS : ((u - v) ≫ bip.i₂) ≫ bip.p₁ = 0 := by
        have h1 : ((u - v) ≫ bip.i₂) ≫ bip.p₁ = (u - v) ≫ (bip.i₂ ≫ bip.p₁) := by rw [IsAssociative.assoc]
        rw [h1, bip.i₂_p₁, comp_zero]
      rw [hLHS] at h1
      rw [hRHS] at h1
      exact h1
    have hw_zero : w = 0 := by
      apply hf.cancel_left
      calc
        w ≫ f = 0 := hZeroW
        _ = 0 ≫ f := (zero_comp f).symm
    have hI2Zero : (u - v) ≫ bip.i₂ = 0 := by
      calc
        (u - v) ≫ bip.i₂ = w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂) := hwComm.symm
        _ = 0 ≫ (f ≫ bip.i₁ - g ≫ bip.i₂) := by rw [hw_zero]
        _ = 0 := zero_comp (f ≫ bip.i₁ - g ≫ bip.i₂)
    have hu_v_zero : u - v = 0 := by
      calc
        u - v = (u - v) ≫ 𝟙 C_obj := (IsRightUnital.comp_id (u - v)).symm
        _ = (u - v) ≫ (bip.i₂ ≫ bip.p₂) := by rw [bip.i₂_p₂]
        _ = ((u - v) ≫ bip.i₂) ≫ bip.p₂ := by rw [← IsAssociative.assoc]
        _ = 0 ≫ bip.p₂ := by rw [hI2Zero]
        _ = 0 := zero_comp bip.p₂
    exact eq_of_sub_eq_zero hu_v_zero

end Exact
