import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Limit.Pullback.Universal

universe v u

/-!
# Exact.Homological.Limit.Pullback.Monic (Pullback Preserves Monomorphisms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter V.7 ("Limits: Pullbacks and Equalizers", p. 115, Lemma V.7) and
Chapter VIII.4 ("Diagram Lemmas", p. 203).

## Content
`pullback_mono_of_mono`: In any category, the pullback of a monomorphism along any arrow
is a monomorphism.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- **Theorem (Mac Lane Lemma V.7 & VIII.4, p. 203):**
    In any category, the pullback of a monomorphism along any arrow is a monomorphism. -/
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

end Exact
