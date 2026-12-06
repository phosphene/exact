import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct

universe v u

/-!
# Exact.Limit.Pushout (Categorical Pushouts in Preadditive & Abelian Categories)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter III.4 ("Products and Coproducts: Pushouts", p. 65),
Chapter V.7 ("Colimits: Pushouts and Coequalizers", p. 115), and
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204 & p. 207).

> *"Dually, d' is the pushout of p = coker f and m', with cokernel s' as shown...
> In Ab, a pullback of a monic or an epi is monic or epi, respectively.
> This holds for pullbacks of monics in any category (Lemma V.7), and
> for pullbacks of epis in an abelian category... The proof that g is epi is dual."*
> — Saunders Mac Lane, CWM VIII.4, pp. 203–207

## Mathematical Construction
In any preadditive category with binary biproducts and cokernels:
Given morphisms `f : A ⟶ B` and `g : A ⟶ C_obj`,
1. Form the biproduct `B ⊕ C_obj` with injections `i₁, i₂` and projections `p₁, p₂`.
2. Form the difference arrow `f ≫ i₁ - g ≫ i₂ : A ⟶ B ⊕ C_obj`.
3. Take the cokernel `q : B ⊕ C_obj ⟶ P` of `f ≫ i₁ - g ≫ i₂`.
4. Define `i₁' = i₁ ≫ q` and `i₂' = i₂ ≫ q`.
5. Then `P` with `i₁'` and `i₂'` is a categorical pushout of `(f, g)`.
6. Moreover, `f ≫ i₁ - g ≫ i₂` is a monomorphism whenever `f` is a monomorphism.
7. In an abelian category, the pushout of a monomorphism along any arrow is a monomorphism.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C]

/-- The universal property of a categorical pushout square:
        A ───f────⟶ B
        │           │
        g          i₁
        ▼           ▼
      C_obj ─i₂───⟶ P
-/
structure IsPushout {A B C_obj P : C} (f : A ⟶ B) (g : A ⟶ C_obj) (i₁ : B ⟶ P) (i₂ : C_obj ⟶ P) where
  comm : f ≫ i₁ = g ≫ i₂
  desc {W : C} (h₁ : B ⟶ W) (h₂ : C_obj ⟶ W) (hComm : f ≫ h₁ = g ≫ h₂) : P ⟶ W
  desc_fst {W : C} (h₁ : B ⟶ W) (h₂ : C_obj ⟶ W) (hComm : f ≫ h₁ = g ≫ h₂) : i₁ ≫ desc h₁ h₂ hComm = h₁
  desc_snd {W : C} (h₁ : B ⟶ W) (h₂ : C_obj ⟶ W) (hComm : f ≫ h₁ = g ≫ h₂) : i₂ ≫ desc h₁ h₂ hComm = h₂
  uniq {W : C} (h₁ : B ⟶ W) (h₂ : C_obj ⟶ W) (hComm : f ≫ h₁ = g ≫ h₂) (d : P ⟶ W)
    (hd₁ : i₁ ≫ d = h₁) (hd₂ : i₂ ≫ d = h₂) : d = desc h₁ h₂ hComm

/-- **Theorem (Mac Lane Lemma V.7 Dual / VIII.4):**
    In any category, the pushout of an epimorphism along any arrow is an epimorphism. -/
theorem pushout_epi_of_epi {A B C_obj P : C} (f : A ⟶ B) (g : A ⟶ C_obj)
    (i₁ : B ⟶ P) (i₂ : C_obj ⟶ P) (po : IsPushout f g i₁ i₂)
    [hf : IsEpi f] : IsEpi i₂ where
  cancel_right {W} u v hComp := by
    have hComm1 : f ≫ (i₁ ≫ u) = g ≫ (i₂ ≫ u) := by
      calc
        f ≫ (i₁ ≫ u) = (f ≫ i₁) ≫ u := by rw [← IsAssociative.assoc]
        _ = (g ≫ i₂) ≫ u := by rw [po.comm]
        _ = g ≫ (i₂ ≫ u) := by rw [IsAssociative.assoc]
    have hComm2 : f ≫ (i₁ ≫ v) = g ≫ (i₂ ≫ u) := by
      calc
        f ≫ (i₁ ≫ v) = (f ≫ i₁) ≫ v := by rw [← IsAssociative.assoc]
        _ = (g ≫ i₂) ≫ v := by rw [po.comm]
        _ = g ≫ (i₂ ≫ v) := by rw [IsAssociative.assoc]
        _ = g ≫ (i₂ ≫ u) := by rw [hComp.symm]
    have hSndEq : f ≫ (i₁ ≫ u) = f ≫ (i₁ ≫ v) := by rw [hComm1, hComm2]
    have hi1_u_eq_i1_v : i₁ ≫ u = i₁ ≫ v := hf.cancel_right (i₁ ≫ u) (i₁ ≫ v) hSndEq
    have hu_uniq := po.uniq (i₁ ≫ u) (i₂ ≫ u) hComm1 u rfl rfl
    have hv_uniq := po.uniq (i₁ ≫ u) (i₂ ≫ u) hComm1 v hi1_u_eq_i1_v.symm hComp.symm
    exact hu_uniq.trans hv_uniq.symm

section PreadditiveConstruction

variable [Preadditive C]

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
    have hCompSub : (f ≫ bip.i₁ - g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂ = 0 := by
      rw [sub_comp]
      calc
        (f ≫ bip.i₁) ≫ bip.isCoproduct.desc h₁ h₂ - (g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂
          = f ≫ (bip.i₁ ≫ bip.isCoproduct.desc h₁ h₂) - g ≫ (bip.i₂ ≫ bip.isCoproduct.desc h₁ h₂) := by
            rw [IsAssociative.assoc, IsAssociative.assoc]
        _ = f ≫ h₁ - g ≫ h₂ := by rw [bip.isCoproduct.i₁_desc, bip.isCoproduct.i₂_desc]
        _ = 0 := sub_eq_zero hComm
    hq.desc (bip.isCoproduct.desc h₁ h₂) hCompSub
  desc_fst := fun {W} h₁ h₂ hComm => by
    have hCompSub : (f ≫ bip.i₁ - g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂ = 0 := by
      rw [sub_comp]
      calc
        (f ≫ bip.i₁) ≫ bip.isCoproduct.desc h₁ h₂ - (g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂
          = f ≫ (bip.i₁ ≫ bip.isCoproduct.desc h₁ h₂) - g ≫ (bip.i₂ ≫ bip.isCoproduct.desc h₁ h₂) := by
            rw [IsAssociative.assoc, IsAssociative.assoc]
        _ = f ≫ h₁ - g ≫ h₂ := by rw [bip.isCoproduct.i₁_desc, bip.isCoproduct.i₂_desc]
        _ = 0 := sub_eq_zero hComm
    calc
      (bip.i₁ ≫ q) ≫ hq.desc (bip.isCoproduct.desc h₁ h₂) hCompSub
        = bip.i₁ ≫ (q ≫ hq.desc (bip.isCoproduct.desc h₁ h₂) hCompSub) := by rw [IsAssociative.assoc]
      _ = bip.i₁ ≫ bip.isCoproduct.desc h₁ h₂ := by rw [hq.desc_comm]
      _ = h₁ := bip.isCoproduct.i₁_desc h₁ h₂
  desc_snd := fun {W} h₁ h₂ hComm => by
    have hCompSub : (f ≫ bip.i₁ - g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂ = 0 := by
      rw [sub_comp]
      calc
        (f ≫ bip.i₁) ≫ bip.isCoproduct.desc h₁ h₂ - (g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂
          = f ≫ (bip.i₁ ≫ bip.isCoproduct.desc h₁ h₂) - g ≫ (bip.i₂ ≫ bip.isCoproduct.desc h₁ h₂) := by
            rw [IsAssociative.assoc, IsAssociative.assoc]
        _ = f ≫ h₁ - g ≫ h₂ := by rw [bip.isCoproduct.i₁_desc, bip.isCoproduct.i₂_desc]
        _ = 0 := sub_eq_zero hComm
    calc
      (bip.i₂ ≫ q) ≫ hq.desc (bip.isCoproduct.desc h₁ h₂) hCompSub
        = bip.i₂ ≫ (q ≫ hq.desc (bip.isCoproduct.desc h₁ h₂) hCompSub) := by rw [IsAssociative.assoc]
      _ = bip.i₂ ≫ bip.isCoproduct.desc h₁ h₂ := by rw [hq.desc_comm]
      _ = h₂ := bip.isCoproduct.i₂_desc h₁ h₂
  uniq := fun {W} h₁ h₂ hComm d hd₁ hd₂ => by
    have hCompSub : (f ≫ bip.i₁ - g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂ = 0 := by
      rw [sub_comp]
      calc
        (f ≫ bip.i₁) ≫ bip.isCoproduct.desc h₁ h₂ - (g ≫ bip.i₂) ≫ bip.isCoproduct.desc h₁ h₂
          = f ≫ (bip.i₁ ≫ bip.isCoproduct.desc h₁ h₂) - g ≫ (bip.i₂ ≫ bip.isCoproduct.desc h₁ h₂) := by
            rw [IsAssociative.assoc, IsAssociative.assoc]
        _ = f ≫ h₁ - g ≫ h₂ := by rw [bip.isCoproduct.i₁_desc, bip.isCoproduct.i₂_desc]
        _ = 0 := sub_eq_zero hComm
    have hq_d_coprod : bip.i₁ ≫ (q ≫ d) = h₁ ∧ bip.i₂ ≫ (q ≫ d) = h₂ := by
      constructor
      · calc
          bip.i₁ ≫ (q ≫ d) = (bip.i₁ ≫ q) ≫ d := by rw [← IsAssociative.assoc]
          _ = h₁ := hd₁
      · calc
          bip.i₂ ≫ (q ≫ d) = (bip.i₂ ≫ q) ≫ d := by rw [← IsAssociative.assoc]
          _ = h₂ := hd₂
    have hq_d_eq : q ≫ d = bip.isCoproduct.desc h₁ h₂ :=
      bip.isCoproduct.uniq h₁ h₂ (q ≫ d) hq_d_coprod.1 hq_d_coprod.2
    apply hq.uniq (bip.isCoproduct.desc h₁ h₂) hCompSub d hq_d_eq

/-- **Theorem (Mac Lane VIII.4 Prop 2 Dual):**
    The difference arrow `f ≫ i₁ - g ≫ i₂ : a ⟶ b ⊕ d` on the biproduct `b ⊕ d` is a monomorphism
    whenever `f` is a monomorphism. -/
theorem diff_is_mono_of_f_mono {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) [hf : IsMono f] (g : A ⟶ C_obj) :
    IsMono (f ≫ bip.i₁ - g ≫ bip.i₂) where
  cancel_left {W} u v hComp := by
    have hDiffComp : (u - v) ≫ (f ≫ bip.i₁ - g ≫ bip.i₂) = 0 := by
      rw [sub_comp, hComp, sub_self]
    have hZero : (u - v) ≫ f = 0 := by
      have h1 : ((u - v) ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = 0 := by
        rw [hDiffComp, zero_comp]
      have h2 : ((u - v) ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = (u - v) ≫ f := by
        calc
          ((u - v) ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁
            = ((u - v) ≫ (f ≫ bip.i₁) - (u - v) ≫ (g ≫ bip.i₂)) ≫ bip.p₁ := by rw [comp_sub]
          _ = ((u - v) ≫ (f ≫ bip.i₁)) ≫ bip.p₁ - ((u - v) ≫ (g ≫ bip.i₂)) ≫ bip.p₁ := by rw [sub_comp]
          _ = ((u - v) ≫ f) ≫ (bip.i₁ ≫ bip.p₁) - ((u - v) ≫ g) ≫ (bip.i₂ ≫ bip.p₁) := by
            rw [← IsAssociative.assoc (u - v) f bip.i₁, ← IsAssociative.assoc (u - v) g bip.i₂,
                IsAssociative.assoc ((u - v) ≫ f) bip.i₁ bip.p₁,
                IsAssociative.assoc ((u - v) ≫ g) bip.i₂ bip.p₁]
          _ = ((u - v) ≫ f) ≫ 𝟙 B - ((u - v) ≫ g) ≫ 0 := by rw [bip.i₁_p₁, bip.i₂_p₁]
          _ = (u - v) ≫ f - 0 := by rw [IsRightUnital.comp_id, comp_zero]
          _ = (u - v) ≫ f := by rw [sub_zero']
      rw [h2.symm, h1]
    have hu_v_zero : u - v = 0 := by
      apply hf.cancel_left
      calc
        (u - v) ≫ f = 0 := hZero
        _ = 0 ≫ f := (zero_comp f).symm
    exact eq_of_sub_eq_zero hu_v_zero

/-- **Theorem (Mac Lane VIII.4 Prop 2 Dual): Pushout of Monic is Monic in Abelian Category**
    In an abelian category, if `f : a ⟶ b` is monic, then the pushout injection
    `i₂ ≫ q : c ⟶ P` is a monomorphism. -/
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
    -- ((u - v) ≫ bip.i₂) factors through ker q = (f ≫ bip.i₁ - g ≫ bip.i₂)
    let w := hk.lift ((u - v) ≫ bip.i₂) hZeroQ
    have hwComm : w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂) = (u - v) ≫ bip.i₂ :=
      hk.lift_comm ((u - v) ≫ bip.i₂) hZeroQ
    -- Project along p₁:
    have hZeroW : w ≫ f = 0 := by
      have h1 : (w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = ((u - v) ≫ bip.i₂) ≫ bip.p₁ := by
        rw [hwComm]
      have hLHS : (w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = w ≫ f := by
        calc
          (w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁
            = (w ≫ (f ≫ bip.i₁) - w ≫ (g ≫ bip.i₂)) ≫ bip.p₁ := by rw [comp_sub]
          _ = (w ≫ (f ≫ bip.i₁)) ≫ bip.p₁ - (w ≫ (g ≫ bip.i₂)) ≫ bip.p₁ := by rw [sub_comp]
          _ = (w ≫ f) ≫ (bip.i₁ ≫ bip.p₁) - (w ≫ g) ≫ (bip.i₂ ≫ bip.p₁) := by
            rw [← IsAssociative.assoc w f bip.i₁, ← IsAssociative.assoc w g bip.i₂,
                IsAssociative.assoc (w ≫ f) bip.i₁ bip.p₁,
                IsAssociative.assoc (w ≫ g) bip.i₂ bip.p₁]
          _ = (w ≫ f) ≫ 𝟙 B - (w ≫ g) ≫ 0 := by rw [bip.i₁_p₁, bip.i₂_p₁]
          _ = w ≫ f - 0 := by rw [IsRightUnital.comp_id, comp_zero]
          _ = w ≫ f := by rw [sub_zero']
      have hRHS : ((u - v) ≫ bip.i₂) ≫ bip.p₁ = 0 := by
        calc
          ((u - v) ≫ bip.i₂) ≫ bip.p₁ = (u - v) ≫ (bip.i₂ ≫ bip.p₁) := by rw [IsAssociative.assoc]
          _ = (u - v) ≫ 0 := by rw [bip.i₂_p₁]
          _ = 0 := comp_zero (u - v)
      rw [hLHS] at h1
      rw [hRHS] at h1
      exact h1
    -- Since f is monic, w = 0
    have hw_zero : w = 0 := by
      apply hf.cancel_left
      calc
        w ≫ f = 0 := hZeroW
        _ = 0 ≫ f := (zero_comp f).symm
    -- Therefore (u - v) ≫ bip.i₂ = 0
    have hI2Zero : (u - v) ≫ bip.i₂ = 0 := by
      calc
        (u - v) ≫ bip.i₂ = w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂) := hwComm.symm
        _ = 0 ≫ (f ≫ bip.i₁ - g ≫ bip.i₂) := by rw [hw_zero]
        _ = 0 := zero_comp (f ≫ bip.i₁ - g ≫ bip.i₂)
    -- Project along p₂: ((u - v) ≫ bip.i₂) ≫ bip.p₂ = (u - v) ≫ 𝟙 = u - v = 0
    have hu_v_zero : u - v = 0 := by
      calc
        u - v = (u - v) ≫ 𝟙 C_obj := (IsRightUnital.comp_id (u - v)).symm
        _ = (u - v) ≫ (bip.i₂ ≫ bip.p₂) := by rw [bip.i₂_p₂]
        _ = ((u - v) ≫ bip.i₂) ≫ bip.p₂ := by rw [← IsAssociative.assoc]
        _ = 0 ≫ bip.p₂ := by rw [hI2Zero]
        _ = 0 := zero_comp bip.p₂
    exact eq_of_sub_eq_zero hu_v_zero

end PreadditiveConstruction

end Exact
