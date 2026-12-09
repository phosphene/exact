import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct
import Exact.Homological.Limit.Pullback.Universal

universe v u

/-!
# Exact.Homological.Limit.Pullback.Construction (Pullbacks via Biproducts & Kernels)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204, Proposition 2).

## Content
`pullbackOfBiproductKernel`: In any preadditive category with binary biproducts and kernels,
the kernel `m : S ⟶ A ⊕ B` of `p₁ ≫ f - p₂ ≫ g` induces a universal pullback square.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Kernel condition helper for the product lift morphism. -/
theorem pullback_lift_kernel_cond {A B C_obj W : C} (bip : Biproduct A B)
    (f : A ⟶ C_obj) (g : B ⟶ C_obj) (h₁ : W ⟶ A) (h₂ : W ⟶ B) (hComm : h₁ ≫ f = h₂ ≫ g) :
    bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g) = 0 := by
  rw [comp_sub]
  have hAssoc : bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f) - bip.isProduct.lift h₁ h₂ ≫ (bip.p₂ ≫ g) =
      (bip.isProduct.lift h₁ h₂ ≫ bip.p₁) ≫ f - (bip.isProduct.lift h₁ h₂ ≫ bip.p₂) ≫ g := by
    rw [← IsAssociative.assoc, ← IsAssociative.assoc]
  rw [hAssoc, bip.isProduct.lift_p₁, bip.isProduct.lift_p₂]
  exact sub_eq_zero hComm

/-- **Construction of Pullback from Biproduct and Kernel (Mac Lane VIII.4 Prop 2, p. 203):**
    Given morphisms `f : A ⟶ C_obj` and `g : B ⟶ C_obj`, form `A ⊕ B`, and let `m` be the kernel
    of `bip.p₁ ≫ f - bip.p₂ ≫ g`. Then `m ≫ bip.p₁` and `m ≫ bip.p₂` form a universal pullback. -/
def pullbackOfBiproductKernel {A B C_obj : C} (bip : Biproduct A B) (f : A ⟶ C_obj) (g : B ⟶ C_obj)
    {S : C} (m : S ⟶ bip.pt) (hm : IsKernel m (bip.p₁ ≫ f - bip.p₂ ≫ g)) :
    IsPullback (m ≫ bip.p₁) (m ≫ bip.p₂) f g where
  comm := by
    have hCompZero := hm.comp_zero
    rw [comp_sub] at hCompZero
    have hEq := eq_of_sub_eq_zero hCompZero
    calc
      (m ≫ bip.p₁) ≫ f = m ≫ (bip.p₁ ≫ f) := by rw [IsAssociative.assoc]
      _ = m ≫ (bip.p₂ ≫ g) := hEq
      _ = (m ≫ bip.p₂) ≫ g := by rw [← IsAssociative.assoc]
  lift := fun {W} h₁ h₂ hComm =>
    hm.lift (bip.isProduct.lift h₁ h₂) (pullback_lift_kernel_cond bip f g h₁ h₂ hComm)
  lift_fst := fun {W} h₁ h₂ hComm => by
    have hCond := pullback_lift_kernel_cond bip f g h₁ h₂ hComm
    calc
      hm.lift (bip.isProduct.lift h₁ h₂) hCond ≫ (m ≫ bip.p₁)
        = (hm.lift (bip.isProduct.lift h₁ h₂) hCond ≫ m) ≫ bip.p₁ := by rw [← IsAssociative.assoc]
      _ = bip.isProduct.lift h₁ h₂ ≫ bip.p₁ := by rw [hm.lift_comm]
      _ = h₁ := bip.isProduct.lift_p₁ h₁ h₂
  lift_snd := fun {W} h₁ h₂ hComm => by
    have hCond := pullback_lift_kernel_cond bip f g h₁ h₂ hComm
    calc
      hm.lift (bip.isProduct.lift h₁ h₂) hCond ≫ (m ≫ bip.p₂)
        = (hm.lift (bip.isProduct.lift h₁ h₂) hCond ≫ m) ≫ bip.p₂ := by rw [← IsAssociative.assoc]
      _ = bip.isProduct.lift h₁ h₂ ≫ bip.p₂ := by rw [hm.lift_comm]
      _ = h₂ := bip.isProduct.lift_p₂ h₁ h₂
  uniq := fun {W} h₁ h₂ hComm l hl₁ hl₂ => by
    have hCond := pullback_lift_kernel_cond bip f g h₁ h₂ hComm
    have hL1 : (l ≫ m) ≫ bip.p₁ = h₁ := by rw [IsAssociative.assoc, hl₁]
    have hL2 : (l ≫ m) ≫ bip.p₂ = h₂ := by rw [IsAssociative.assoc, hl₂]
    have hl_eq_hProd : l ≫ m = bip.isProduct.lift h₁ h₂ :=
      bip.isProduct.uniq h₁ h₂ (l ≫ m) hL1 hL2
    apply hm.uniq (bip.isProduct.lift h₁ h₂) hCond l hl_eq_hProd

end Exact
