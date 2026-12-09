import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive

universe v u

/-!
# Exact.Homological.Diagram.FiveLemma.Epic (The Short Five Lemma: Epic Half)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 202–204, Lemma 1).

## Content
`short_five_epi`: If `f` and `h` are epic in a commutative diagram with exact rows,
then `g` is epic.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **The Short Five Lemma (Epic Half, Mac Lane VIII.4, p. 203):**
    Given a commutative diagram with exact rows:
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
    have hCompDiff : g ≫ (u - v) = 0 := by
      rw [comp_sub, hComp, sub_self]
    have hZeroF : f ≫ (m' ≫ (u - v)) = 0 := by
      calc
        f ≫ (m' ≫ (u - v)) = (f ≫ m') ≫ (u - v) := by rw [← IsAssociative.assoc]
        _ = (m ≫ g) ≫ (u - v) := by rw [← hSq1]
        _ = m ≫ (g ≫ (u - v)) := by rw [IsAssociative.assoc]
        _ = m ≫ 0 := by rw [hCompDiff]
        _ = 0 := comp_zero m
    have hZeroM' : m' ≫ (u - v) = 0 := by
      apply hf.cancel_right
      calc
        f ≫ (m' ≫ (u - v)) = 0 := hZeroF
        _ = f ≫ 0 := (comp_zero f).symm
    let w := he'.desc (u - v) hZeroM'
    have hwComm : e' ≫ w = u - v := he'.desc_comm (u - v) hZeroM'
    have hZeroE : e ≫ (h ≫ w) = 0 := by
      calc
        e ≫ (h ≫ w) = (e ≫ h) ≫ w := by rw [← IsAssociative.assoc]
        _ = (g ≫ e') ≫ w := by rw [hSq2]
        _ = g ≫ (e' ≫ w) := by rw [IsAssociative.assoc]
        _ = g ≫ (u - v) := by rw [hwComm]
        _ = 0 := hCompDiff
    have heEpi : IsEpi e := cokernel_is_epi m e he
    have hZeroH : h ≫ w = 0 := by
      apply heEpi.cancel_right
      calc
        e ≫ (h ≫ w) = 0 := hZeroE
        _ = e ≫ 0 := (comp_zero e).symm
    have hwZero : w = 0 := by
      apply hh.cancel_right
      calc
        h ≫ w = 0 := hZeroH
        _ = h ≫ 0 := (comp_zero h).symm
    have hDiffZero : u - v = 0 := by
      calc
        u - v = e' ≫ w := hwComm.symm
        _ = e' ≫ 0 := by rw [hwZero]
        _ = 0 := comp_zero e'
    exact eq_of_sub_eq_zero hDiffZero

end Exact
