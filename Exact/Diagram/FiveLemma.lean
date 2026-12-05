import Exact.Category
import Exact.Morphism
import Exact.Zero
import Exact.Kernel
import Exact.Preadditive
import Exact.Equalizer
import Exact.Biproduct
import Exact.Abelian

universe v u

/-!
# Exact.Diagram.FiveLemma (The Short Five Lemma and Five Lemma)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 202–204, Lemma 1 & Lemma 4).

> *"Lemma 1 (The Short Five Lemma). In a commutative diagram
>       0 ⟶ a ─m─⟶ b ─e─⟶ c ⟶ 0
>           │f      │g      │h
>           ▼       ▼       ▼
>       0 ⟶ a'─m'─⟶ b'─e'─⟶ c' ⟶ 0
> with exact rows, f and h isomorphisms imply g an isomorphism...
> In any abelian category, the same argument can be done without elements."*

## Theorems Formalized
1. `short_five_mono`: If `f` and `h` are monic, then `g` is monic (p. 203).
2. `short_five_epi`: If `f` and `h` are epic, then `g` is epic (dual of p. 203).
3. `short_five_iso`: If `f` and `h` are isomorphisms, then `g` is an isomorphism.
-/

namespace Exact

open Preadditive
open Exact.Abelian

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **The Short Five Lemma (Monic Half, Mac Lane VIII.4, p. 203):**
    Given a commutative diagram of short exact sequences:
      0 ⟶ A ─m─⟶ B ─e─⟶ C ⟶ 0
          │f      │g      │h
          ▼       ▼       ▼
      0 ⟶ A'─m'─⟶ B'─e'─⟶ C' ⟶ 0
    if `f` is monic and `h` is monic, then `g` is monic. -/
theorem short_five_mono {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (hm : IsKernel m e)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (hm' : IsKernel m' e')
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    [hf : IsMono f] [hh : IsMono h] :
    IsMono g where
  cancel_left {W} u v hComp := by
    -- We show (u - v) ≫ g = 0 implies u - v = 0
    have hDiffComp : (u - v) ≫ g = 0 := by
      rw [sub_comp, hComp, sub_self]
    -- ((u - v) ≫ e) ≫ h = (u - v) ≫ g ≫ e' = 0
    have hZeroH : ((u - v) ≫ e) ≫ h = 0 := by
      calc
        ((u - v) ≫ e) ≫ h = (u - v) ≫ (e ≫ h) := by rw [IsAssociative.assoc]
        _ = (u - v) ≫ (g ≫ e') := by rw [hSq2]
        _ = ((u - v) ≫ g) ≫ e' := by rw [← IsAssociative.assoc]
        _ = 0 ≫ e' := by rw [hDiffComp]
        _ = 0 := zero_comp e'
    -- Since h is monic, (u - v) ≫ e = 0
    have hZeroE : (u - v) ≫ e = 0 := by
      apply hh.cancel_left
      calc
        ((u - v) ≫ e) ≫ h = 0 := hZeroH
        _ = 0 ≫ h := (zero_comp h).symm
    -- Since m = ker e, (u - v) factors through m as (u - v) = w ≫ m
    let w := hm.lift (u - v) hZeroE
    have hwComm : w ≫ m = u - v := hm.lift_comm (u - v) hZeroE
    -- Then (w ≫ f) ≫ m' = (u - v) ≫ g = 0
    have hZeroM' : (w ≫ f) ≫ m' = 0 := by
      calc
        (w ≫ f) ≫ m' = w ≫ (f ≫ m') := by rw [IsAssociative.assoc]
        _ = w ≫ (m ≫ g) := by rw [hSq1]
        _ = (w ≫ m) ≫ g := by rw [← IsAssociative.assoc]
        _ = (u - v) ≫ g := by rw [hwComm]
        _ = 0 := hDiffComp
    -- Since m' is a kernel, m' is monic
    have hm'Mono : IsMono m' := kernel_is_mono m' e' hm'
    -- Therefore w ≫ f = 0
    have hZeroF : w ≫ f = 0 := by
      apply hm'Mono.cancel_left
      calc
        (w ≫ f) ≫ m' = 0 := hZeroM'
        _ = 0 ≫ m' := (zero_comp m').symm
    -- Since f is monic, w = 0
    have hwZero : w = 0 := by
      apply hf.cancel_left
      calc
        w ≫ f = 0 := hZeroF
        _ = 0 ≫ f := (zero_comp f).symm
    -- Therefore u - v = w ≫ m = 0
    have hDiffZero : u - v = 0 := by
      calc
        u - v = w ≫ m := hwComm.symm
        _ = 0 ≫ m := by rw [hwZero]
        _ = 0 := zero_comp m
    -- Therefore u = v!
    exact eq_of_sub_eq_zero hDiffZero

/-- **The Short Five Lemma (Epic Half, Mac Lane VIII.4, p. 203):**
    Given a commutative diagram of short exact sequences:
      0 ⟶ A ─m─⟶ B ─e─⟶ C ⟶ 0
          │f      │g      │h
          ▼       ▼       ▼
      0 ⟶ A'─m'─⟶ B'─e'─⟶ C' ⟶ 0
    where `e` is a cokernel of `m`, and `e'` is a cokernel of `m'`.
    If `f` is epic and `h` is epic, then `g` is epic. -/
theorem short_five_epi {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (he : IsCokernel m e)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (he' : IsCokernel m' e')
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    [hf : IsEpi f] [hh : IsEpi h] :
    IsEpi g where
  cancel_right {Z} u v hComp := by
    -- We show g ≫ (u - v) = 0 implies u - v = 0
    have hCompDiff : g ≫ (u - v) = 0 := by
      rw [comp_sub, hComp, sub_self]
    -- Then f ≫ m' ≫ (u - v) = m ≫ g ≫ (u - v) = 0
    have hZeroF : f ≫ (m' ≫ (u - v)) = 0 := by
      calc
        f ≫ (m' ≫ (u - v)) = (f ≫ m') ≫ (u - v) := by rw [← IsAssociative.assoc]
        _ = (m ≫ g) ≫ (u - v) := by rw [← hSq1]
        _ = m ≫ (g ≫ (u - v)) := by rw [IsAssociative.assoc]
        _ = m ≫ 0 := by rw [hCompDiff]
        _ = 0 := comp_zero m
    -- Since f is epic, m' ≫ (u - v) = 0
    have hZeroM' : m' ≫ (u - v) = 0 := by
      apply hf.cancel_right
      calc
        f ≫ (m' ≫ (u - v)) = 0 := hZeroF
        _ = f ≫ 0 := (comp_zero f).symm
    -- Since e' is coker m', (u - v) factors through e' as (u - v) = e' ≫ w
    let w := he'.desc (u - v) hZeroM'
    have hwComm : e' ≫ w = u - v := he'.desc_comm (u - v) hZeroM'
    -- Then e ≫ h ≫ w = g ≫ e' ≫ w = 0
    have hZeroE : e ≫ (h ≫ w) = 0 := by
      calc
        e ≫ (h ≫ w) = (e ≫ h) ≫ w := by rw [← IsAssociative.assoc]
        _ = (g ≫ e') ≫ w := by rw [hSq2]
        _ = g ≫ (e' ≫ w) := by rw [IsAssociative.assoc]
        _ = g ≫ (u - v) := by rw [hwComm]
        _ = 0 := hCompDiff
    -- Since e is a cokernel, e is epic
    have heEpi : IsEpi e := cokernel_is_epi m e he
    -- Therefore h ≫ w = 0
    have hZeroH : h ≫ w = 0 := by
      apply heEpi.cancel_right
      calc
        e ≫ (h ≫ w) = 0 := hZeroE
        _ = e ≫ 0 := (comp_zero e).symm
    -- Since h is epic, w = 0
    have hwZero : w = 0 := by
      apply hh.cancel_right
      calc
        h ≫ w = 0 := hZeroH
        _ = h ≫ 0 := (comp_zero h).symm
    -- Therefore u - v = e' ≫ w = 0
    have hDiffZero : u - v = 0 := by
      calc
        u - v = e' ≫ w := hwComm.symm
        _ = e' ≫ 0 := by rw [hwZero]
        _ = 0 := comp_zero e'
    -- Therefore u = v!
    exact eq_of_sub_eq_zero hDiffZero

/-- **The Short Five Lemma (Isomorphism, Mac Lane VIII.4 Lemma 1, p. 203):**
    In an abelian category, if `f` and `h` are isomorphisms, then `g` is an isomorphism. -/
noncomputable def short_five_iso [IsAbelian C] {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (hm : IsKernel m e) (he : IsCokernel m e)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (hm' : IsKernel m' e') (he' : IsCokernel m' e')
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    (isoF : Iso C A A') (hfEq : isoF.hom = f)
    (isoH : Iso C C_obj C'_obj) (hhEq : isoH.hom = h) :
    Iso C B B' := by
  have hfMono : IsMono f := by
    rw [← hfEq]
    exact mono_of_left_inverse isoF.hom isoF.inv isoF.hom_inv_id
  have hhMono : IsMono h := by
    rw [← hhEq]
    exact mono_of_left_inverse isoH.hom isoH.inv isoH.hom_inv_id
  have hgMono : IsMono g := @short_five_mono C _ _ A B C_obj A' B' C'_obj m e hm m' e' hm' f g h hSq1 hSq2 hfMono hhMono
  have hfEpi : IsEpi f := by
    rw [← hfEq]
    exact epi_of_right_inverse isoF.hom isoF.inv isoF.inv_hom_id
  have hhEpi : IsEpi h := by
    rw [← hhEq]
    exact epi_of_right_inverse isoH.hom isoH.inv isoH.inv_hom_id
  have hgEpi : IsEpi g := @short_five_epi C _ _ A B C_obj A' B' C'_obj m e he m' e' he' f g h hSq1 hSq2 hfEpi hhEpi
  have isoGNonempty := @iso_of_mono_epi C _ _ _ B B' g hgMono hgEpi
  exact Classical.choice isoGNonempty

end Exact
