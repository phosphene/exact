import Exact.Category
import Exact.Morphism
import Exact.Zero
import Exact.Kernel
import Exact.Preadditive
import Exact.Biproduct

universe v u

/-!
# Exact.Limit.Pullback (Categorical Pullbacks in Preadditive & Abelian Categories)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter III.4 ("Products and Coproducts", p. 71) and
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204, Proposition 2).

> *"In Ab, a pullback of a monic or an epi is monic or epi, respectively.
> This holds for pullbacks of monics in any category (Lemma V.7), and
> for pullbacks of epis in an abelian category, as follows.
> Proposition 2. Given a pullback square in an abelian category,
> f epi implies f' epi. Also, the kernel k of f factors as k = g' k'
> for a k' which is the kernel of f'..."*

## Mathematical Construction
In any preadditive category with binary biproducts and kernels:
Given morphisms `f : A ⟶ C_obj` and `g : B ⟶ C_obj`,
1. Form the biproduct `A ⊕ B` with projections `p₁, p₂`.
2. Form the difference arrow `p₁ ≫ f - p₂ ≫ g : A ⊕ B ⟶ C_obj`.
3. Take the kernel `m : S ⟶ A ⊕ B` of `p₁ ≫ f - p₂ ≫ g`.
4. Then `S` with projections `p₁' = m ≫ p₁` and `p₂' = m ≫ p₂` is a categorical pullback of `(f, g)`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C]

/-- The universal property of a categorical pullback square:
        P ──p₁──⟶ A
        │         │
       p₂         f
        ▼         ▼
        B ──g───⟶ C_obj
-/
structure IsPullback {P A B C_obj : C} (p₁ : P ⟶ A) (p₂ : P ⟶ B) (f : A ⟶ C_obj) (g : B ⟶ C_obj) where
  comm : p₁ ≫ f = p₂ ≫ g
  lift {W : C} (h₁ : W ⟶ A) (h₂ : W ⟶ B) (hComm : h₁ ≫ f = h₂ ≫ g) : W ⟶ P
  lift_fst {W : C} (h₁ : W ⟶ A) (h₂ : W ⟶ B) (hComm : h₁ ≫ f = h₂ ≫ g) : lift h₁ h₂ hComm ≫ p₁ = h₁
  lift_snd {W : C} (h₁ : W ⟶ A) (h₂ : W ⟶ B) (hComm : h₁ ≫ f = h₂ ≫ g) : lift h₁ h₂ hComm ≫ p₂ = h₂
  uniq {W : C} (h₁ : W ⟶ A) (h₂ : W ⟶ B) (hComm : h₁ ≫ f = h₂ ≫ g) (l : W ⟶ P)
    (hl₁ : l ≫ p₁ = h₁) (hl₂ : l ≫ p₂ = h₂) : l = lift h₁ h₂ hComm

/-- **Theorem (Mac Lane Lemma V.7 / VIII.4):**
    In any category, the pullback of a monomorphism is a monomorphism. -/
theorem pullback_mono_of_mono {P A B C_obj : C} (p₁ : P ⟶ A) (p₂ : P ⟶ B)
    (f : A ⟶ C_obj) (g : B ⟶ C_obj) (pb : IsPullback p₁ p₂ f g)
    [hf : IsMono f] : IsMono p₂ where
  cancel_left {W} u v hComp := by
    have hComm1 : (u ≫ p₁) ≫ f = (u ≫ p₂) ≫ g := by
      calc
        (u ≫ p₁) ≫ f = u ≫ (p₁ ≫ f) := by rw [IsAssociative.assoc]
        _ = u ≫ (p₂ ≫ g) := by rw [pb.comm]
        _ = (u ≫ p₂) ≫ g := by rw [← IsAssociative.assoc]
    have hComm2 : (v ≫ p₁) ≫ f = (u ≫ p₂) ≫ g := by
      calc
        (v ≫ p₁) ≫ f = v ≫ (p₁ ≫ f) := by rw [IsAssociative.assoc]
        _ = v ≫ (p₂ ≫ g) := by rw [pb.comm]
        _ = (v ≫ p₂) ≫ g := by rw [← IsAssociative.assoc]
        _ = (u ≫ p₂) ≫ g := by rw [hComp]
    have hFstEq : (u ≫ p₁) ≫ f = (v ≫ p₁) ≫ f := by rw [hComm1, hComm2]
    have hu_p1_eq_v_p1 : u ≫ p₁ = v ≫ p₁ := hf.cancel_left (u ≫ p₁) (v ≫ p₁) hFstEq
    have hu_uniq := pb.uniq (u ≫ p₁) (u ≫ p₂) hComm1 u rfl rfl
    have hv_uniq := pb.uniq (u ≫ p₁) (u ≫ p₂) hComm1 v hu_p1_eq_v_p1.symm hComp.symm
    exact hu_uniq.trans hv_uniq.symm

section PreadditiveConstruction

variable [Preadditive C]

/-- **Construction of Pullback from Biproduct and Kernel (Mac Lane VIII.4 Prop 2):**
    In a preadditive category, the kernel of `p₁ ≫ f - p₂ ≫ g` on the biproduct `A ⊕ B`
    yields a categorical pullback of `(f, g)`. -/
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
    have hCompSub : bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g) = 0 := by
      rw [comp_sub]
      calc
        bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f) - bip.isProduct.lift h₁ h₂ ≫ (bip.p₂ ≫ g)
          = (bip.isProduct.lift h₁ h₂ ≫ bip.p₁) ≫ f - (bip.isProduct.lift h₁ h₂ ≫ bip.p₂) ≫ g := by
            rw [← IsAssociative.assoc, ← IsAssociative.assoc]
        _ = h₁ ≫ f - h₂ ≫ g := by rw [bip.isProduct.lift_p₁, bip.isProduct.lift_p₂]
        _ = 0 := sub_eq_zero hComm
    hm.lift (bip.isProduct.lift h₁ h₂) hCompSub
  lift_fst := fun {W} h₁ h₂ hComm => by
    have hCompSub : bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g) = 0 := by
      rw [comp_sub]
      calc
        bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f) - bip.isProduct.lift h₁ h₂ ≫ (bip.p₂ ≫ g)
          = (bip.isProduct.lift h₁ h₂ ≫ bip.p₁) ≫ f - (bip.isProduct.lift h₁ h₂ ≫ bip.p₂) ≫ g := by
            rw [← IsAssociative.assoc, ← IsAssociative.assoc]
        _ = h₁ ≫ f - h₂ ≫ g := by rw [bip.isProduct.lift_p₁, bip.isProduct.lift_p₂]
        _ = 0 := sub_eq_zero hComm
    calc
      hm.lift (bip.isProduct.lift h₁ h₂) hCompSub ≫ (m ≫ bip.p₁)
        = (hm.lift (bip.isProduct.lift h₁ h₂) hCompSub ≫ m) ≫ bip.p₁ := by rw [← IsAssociative.assoc]
      _ = bip.isProduct.lift h₁ h₂ ≫ bip.p₁ := by rw [hm.lift_comm]
      _ = h₁ := bip.isProduct.lift_p₁ h₁ h₂
  lift_snd := fun {W} h₁ h₂ hComm => by
    have hCompSub : bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g) = 0 := by
      rw [comp_sub]
      calc
        bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f) - bip.isProduct.lift h₁ h₂ ≫ (bip.p₂ ≫ g)
          = (bip.isProduct.lift h₁ h₂ ≫ bip.p₁) ≫ f - (bip.isProduct.lift h₁ h₂ ≫ bip.p₂) ≫ g := by
            rw [← IsAssociative.assoc, ← IsAssociative.assoc]
        _ = h₁ ≫ f - h₂ ≫ g := by rw [bip.isProduct.lift_p₁, bip.isProduct.lift_p₂]
        _ = 0 := sub_eq_zero hComm
    calc
      hm.lift (bip.isProduct.lift h₁ h₂) hCompSub ≫ (m ≫ bip.p₂)
        = (hm.lift (bip.isProduct.lift h₁ h₂) hCompSub ≫ m) ≫ bip.p₂ := by rw [← IsAssociative.assoc]
      _ = bip.isProduct.lift h₁ h₂ ≫ bip.p₂ := by rw [hm.lift_comm]
      _ = h₂ := bip.isProduct.lift_p₂ h₁ h₂
  uniq := fun {W} h₁ h₂ hComm l hl₁ hl₂ => by
    have hCompSub : bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g) = 0 := by
      rw [comp_sub]
      calc
        bip.isProduct.lift h₁ h₂ ≫ (bip.p₁ ≫ f) - bip.isProduct.lift h₁ h₂ ≫ (bip.p₂ ≫ g)
          = (bip.isProduct.lift h₁ h₂ ≫ bip.p₁) ≫ f - (bip.isProduct.lift h₁ h₂ ≫ bip.p₂) ≫ g := by
            rw [← IsAssociative.assoc, ← IsAssociative.assoc]
        _ = h₁ ≫ f - h₂ ≫ g := by rw [bip.isProduct.lift_p₁, bip.isProduct.lift_p₂]
        _ = 0 := sub_eq_zero hComm
    have hl_prod : (l ≫ m) ≫ bip.p₁ = h₁ ∧ (l ≫ m) ≫ bip.p₂ = h₂ := by
      constructor
      · calc
          (l ≫ m) ≫ bip.p₁ = l ≫ (m ≫ bip.p₁) := by rw [IsAssociative.assoc]
          _ = h₁ := hl₁
      · calc
          (l ≫ m) ≫ bip.p₂ = l ≫ (m ≫ bip.p₂) := by rw [IsAssociative.assoc]
          _ = h₂ := hl₂
    have hl_eq_hProd : l ≫ m = bip.isProduct.lift h₁ h₂ :=
      bip.isProduct.uniq h₁ h₂ (l ≫ m) hl_prod.1 hl_prod.2
    apply hm.uniq (bip.isProduct.lift h₁ h₂) hCompSub l hl_eq_hProd

/-- **Theorem (Mac Lane VIII.4 Prop 2):**
    The difference arrow `p₁ ≫ f - p₂ ≫ g` on the biproduct `A ⊕ B` is an epimorphism
    whenever `f` is an epimorphism. -/
theorem diff_is_epi_of_f_epi {A B C_obj : C} (bip : Biproduct A B)
    (f : A ⟶ C_obj) [hf : IsEpi f] (g : B ⟶ C_obj) :
    IsEpi (bip.p₁ ≫ f - bip.p₂ ≫ g) where
  cancel_right {Z} u v hComp := by
    have hDiffComp : (bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ (u - v) = 0 := by
      rw [comp_sub, hComp, sub_self]
    have hZero : f ≫ (u - v) = 0 := by
      calc
        f ≫ (u - v) = (bip.i₁ ≫ (bip.p₁ ≫ f)) ≫ (u - v) := by
          rw [← IsAssociative.assoc, bip.i₁_p₁, IsLeftUnital.id_comp]
        _ = (bip.i₁ ≫ (bip.p₁ ≫ f) - 0) ≫ (u - v) := by rw [sub_zero']
        _ = (bip.i₁ ≫ (bip.p₁ ≫ f) - bip.i₁ ≫ (bip.p₂ ≫ g)) ≫ (u - v) := by
          have hi1_p2 : bip.i₁ ≫ (bip.p₂ ≫ g) = 0 := by
            calc
              bip.i₁ ≫ (bip.p₂ ≫ g) = (bip.i₁ ≫ bip.p₂) ≫ g := by rw [← IsAssociative.assoc]
              _ = 0 ≫ g := by rw [bip.i₁_p₂]
              _ = 0 := zero_comp g
          rw [hi1_p2]
        _ = (bip.i₁ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g)) ≫ (u - v) := by rw [← comp_sub bip.i₁ (bip.p₁ ≫ f) (bip.p₂ ≫ g)]
        _ = bip.i₁ ≫ ((bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ (u - v)) := by rw [IsAssociative.assoc]
        _ = bip.i₁ ≫ 0 := by rw [hDiffComp]
        _ = 0 := comp_zero bip.i₁
    have hu_v_zero : u - v = 0 := by
      apply hf.cancel_right
      calc
        f ≫ (u - v) = 0 := hZero
        _ = f ≫ 0 := (comp_zero f).symm
    exact eq_of_sub_eq_zero hu_v_zero

end PreadditiveConstruction

end Exact
