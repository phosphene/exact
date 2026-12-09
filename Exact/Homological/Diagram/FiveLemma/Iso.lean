import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Abelian
import Exact.Homological.Diagram.FiveLemma.Monic
import Exact.Homological.Diagram.FiveLemma.Epic

universe v u

/-!
# Exact.Homological.Diagram.FiveLemma.Iso (The Short Five Lemma: Isomorphism)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 202–204, Lemma 1).

## Content
`short_five_iso`: In any abelian category, if `f` and `h` are isomorphisms,
then `g` itself is computably an isomorphism (`{ iso : Iso C B B' // iso.hom = g }`).
-/

namespace Exact

open Preadditive
open Exact.Abelian

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **The Short Five Lemma (Isomorphism, Mac Lane VIII.4 Lemma 1, p. 203):**
    In a commutative diagram with exact rows:
      0 ⟶ A ─m─⟶ B ─e─⟶ C ⟶ 0
            │f      │g      │h
            ▼       ▼       ▼
      0 ⟶ A'─m'─⟶ B'─e'─⟶ C' ⟶ 0
    where `m = ker e`, `e = coker m`, `m' = ker e'`, `e' = coker m'`.
    If `f` and `h` are isomorphisms, then `g` is computably an isomorphism with `iso.hom = g`. -/
def short_five_iso [IsAbelian C] {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (hm : IsKernel m e) (he : IsCokernel m e)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (hm' : IsKernel m' e') (he' : IsCokernel m' e')
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    (isoF : Iso C A A') (hfEq : isoF.hom = f)
    (isoH : Iso C C_obj C'_obj) (hhEq : isoH.hom = h) :
    { iso : Iso C B B' // iso.hom = g } := by
  have hfMono : IsMono f := by
    rw [← hfEq]
    exact mono_of_left_inverse isoF.hom isoF.inv isoF.hom_inv_id
  have hhMono : IsMono h := by
    rw [← hhEq]
    exact mono_of_left_inverse isoH.hom isoH.inv isoH.hom_inv_id
  have hgMono : IsMono g := short_five_mono m e hm m' e' hm' f g h hSq1 hSq2
  have hfEpi : IsEpi f := by
    rw [← hfEq]
    exact epi_of_right_inverse isoF.hom isoF.inv isoF.inv_hom_id
  have hhEpi : IsEpi h := by
    rw [← hhEq]
    exact epi_of_right_inverse isoH.hom isoH.inv isoH.inv_hom_id
  have hgEpi : IsEpi g := short_five_epi m e he m' e' he' f g h hSq1 hSq2
  exact @isoOfMonoEpi C _ _ _ B B' g hgMono hgEpi

end Exact
