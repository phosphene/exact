import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Limit.Pushout.Universal

universe v u

/-!
# Exact.Homological.Limit.Pushout.Epic (Pushout Preserves Epimorphisms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter V.7 ("Colimits: Pushouts and Coequalizers", p. 115) and
Chapter VIII.4 ("Diagram Lemmas", p. 203).

## Content
`pushout_epi_of_epi`: In any category, the pushout of an epimorphism along any arrow
is an epimorphism.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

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

end Exact
