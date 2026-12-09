import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct
import Exact.Homological.Limit.Pushout.Universal

universe v u

/-!
# Exact.Homological.Limit.Pushout.Construction (Pushouts via Biproducts & Cokernels)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204, Proposition 2 Dual).

## Content
`pushoutOfBiproductCokernel`: In any preadditive category with binary biproducts and cokernels,
the cokernel `q : B ⊕ C_obj ⟶ P` of `f ≫ i₁ - g ≫ i₂` induces a universal pushout square.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Cokernel condition helper for the coproduct desc morphism. -/
theorem pushout_desc_cokernel_cond {A B C_obj W : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) (g : A ⟶ C_obj) (h₁ : B ⟶ W) (h₂ : C_obj ⟶ W) (hComm : f ≫ h₁ = g ≫ h₂) :
    (f ≫ bip.i₁ - g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂ = 0 := by
  rw [sub_comp]
  have hAssoc : (f ≫ bip.i₁) ≫ bip.isCoproduct.desc h₁ h₂ - (g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂ =
      f ≫ (bip.i₁ ≫ bip.isCoproduct.desc h₁ h₂) - g ≫ (bip.i₂ ≫ bip.isCoproduct.desc h₁ h₂) := by
    rw [IsAssociative.assoc, IsAssociative.assoc]
  rw [hAssoc, bip.isCoproduct.i₁_desc, bip.isCoproduct.i₂_desc]
  exact sub_eq_zero hComm

/-- **Construction of Pushout from Biproduct and Cokernel (Mac Lane VIII.4 Prop 2 Dual):**
    In a preadditive category, the cokernel of `f ≫ i₁ - g ≫ i₂` on the biproduct `B ⊕ C_obj`
    yields a categorical pushout of `(f, g)`. -/
def pushoutOfBiproductCokernel {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) (g : A ⟶ C_obj)
    {Q : C} (q : bip.pt ⟶ Q) (hq : IsCokernel (f ≫ bip.i₁ - g ≫ bip.i₂) q) :
    IsPushout f g (bip.i₁ ≫ q) (bip.i₂ ≫ q) where
  comm := by
    have hZeroComp := hq.zero_comp
    rw [sub_comp] at hZeroComp
    have hEq := eq_of_sub_eq_zero hZeroComp
    calc
      f ≫ (bip.i₁ ≫ q) = (f ≫ bip.i₁) ≫ q := by rw [← IsAssociative.assoc]
      _ = (g ≫ bip.i₂) ≫ q := hEq
      _ = g ≫ (bip.i₂ ≫ q) := by rw [IsAssociative.assoc]
  desc := fun {W} h₁ h₂ hComm =>
    hq.desc (bip.isCoproduct.desc h₁ h₂) (pushout_desc_cokernel_cond bip f g h₁ h₂ hComm)
  desc_fst := fun {W} h₁ h₂ hComm => by
    have hCond := pushout_desc_cokernel_cond bip f g h₁ h₂ hComm
    calc
      (bip.i₁ ≫ q) ≫ hq.desc (bip.isCoproduct.desc h₁ h₂) hCond
        = bip.i₁ ≫ (q ≫ hq.desc (bip.isCoproduct.desc h₁ h₂) hCond) := by rw [IsAssociative.assoc]
      _ = bip.i₁ ≫ bip.isCoproduct.desc h₁ h₂ := by rw [hq.desc_comm]
      _ = h₁ := bip.isCoproduct.i₁_desc h₁ h₂
  desc_snd := fun {W} h₁ h₂ hComm => by
    have hCond := pushout_desc_cokernel_cond bip f g h₁ h₂ hComm
    calc
      (bip.i₂ ≫ q) ≫ hq.desc (bip.isCoproduct.desc h₁ h₂) hCond
        = bip.i₂ ≫ (q ≫ hq.desc (bip.isCoproduct.desc h₁ h₂) hCond) := by rw [IsAssociative.assoc]
      _ = bip.i₂ ≫ bip.isCoproduct.desc h₁ h₂ := by rw [hq.desc_comm]
      _ = h₂ := bip.isCoproduct.i₂_desc h₁ h₂
  uniq := fun {W} h₁ h₂ hComm d hd₁ hd₂ => by
    have hCond := pushout_desc_cokernel_cond bip f g h₁ h₂ hComm
    have hD1 : bip.i₁ ≫ (q ≫ d) = h₁ := by rw [← IsAssociative.assoc, hd₁]
    have hD2 : bip.i₂ ≫ (q ≫ d) = h₂ := by rw [← IsAssociative.assoc, hd₂]
    have hq_d_eq : q ≫ d = bip.isCoproduct.desc h₁ h₂ :=
      bip.isCoproduct.uniq h₁ h₂ (q ≫ d) hD1 hD2
    apply hq.uniq (bip.isCoproduct.desc h₁ h₂) hCond d hq_d_eq

end Exact
