import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive

universe v u

/-!
# Exact.Homological.Diagram.FiveLemma.Monic (The Short Five Lemma: Monic Half)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 202–204, Lemma 1).

## Content
`short_five_mono`: If `f` and `h` are monic in a commutative diagram with exact rows,
then `g` is monic.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **The Short Five Lemma (Monic Half, Mac Lane VIII.4, p. 203):**
    In any abelian category, given a commutative diagram with exact rows:
      0 ⟶ A ─m─⟶ B ─e─⟶ C ⟶ 0
│f      │g      │h
▼       ▼       ▼
      0 ⟶ A'─m'─⟶ B'─e'─⟶ C' ⟶ 0
    where `m = ker e` and `m' = ker e'`.
    If `f` is monic and `h` is monic, then `g` is monic. -/
theorem short_five_mono {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (hm : IsKernel m e)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (hm' : IsKernel m' e')
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    [hf : IsMono f] [hh : IsMono h] :
    IsMono g where
  cancel_left {W} u v hComp := by
    have hDiffComp : (u - v) ≫ g = 0 := by
      rw [sub_comp, hComp, sub_self]
    have hZeroH : ((u - v) ≫ e) ≫ h = 0 := by
      calc
        ((u - v) ≫ e) ≫ h = (u - v) ≫ (e ≫ h) := by rw [IsAssociative.assoc]
        _ = (u - v) ≫ (g ≫ e') := by rw [hSq2]
        _ = ((u - v) ≫ g) ≫ e' := by rw [← IsAssociative.assoc]
        _ = 0 ≫ e' := by rw [hDiffComp]
        _ = 0 := zero_comp e'
    have hZeroE : (u - v) ≫ e = 0 := by
      apply hh.cancel_left
      calc
        ((u - v) ≫ e) ≫ h = 0 := hZeroH
        _ = 0 ≫ h := (zero_comp h).symm
    let w := hm.lift (u - v) hZeroE
    have hwComm : w ≫ m = u - v := hm.lift_comm (u - v) hZeroE
    have hZeroM' : (w ≫ f) ≫ m' = 0 := by
      calc
        (w ≫ f) ≫ m' = w ≫ (f ≫ m') := by rw [IsAssociative.assoc]
        _ = w ≫ (m ≫ g) := by rw [hSq1]
        _ = (w ≫ m) ≫ g := by rw [← IsAssociative.assoc]
        _ = (u - v) ≫ g := by rw [hwComm]
        _ = 0 := hDiffComp
    have hm'Mono : IsMono m' := kernel_is_mono m' e' hm'
    have hZeroF : w ≫ f = 0 := by
      apply hm'Mono.cancel_left
      calc
        (w ≫ f) ≫ m' = 0 := hZeroM'
        _ = 0 ≫ m' := (zero_comp m').symm
    have hwZero : w = 0 := by
      apply hf.cancel_left
      calc
        w ≫ f = 0 := hZeroF
        _ = 0 ≫ f := (zero_comp f).symm
    have hDiffZero : u - v = 0 := by
      calc
        u - v = w ≫ m := hwComm.symm
        _ = 0 ≫ m := by rw [hwZero]
        _ = 0 := zero_comp m
    exact eq_of_sub_eq_zero hDiffZero

end Exact
