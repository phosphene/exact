import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct

universe v u

/-!
# Exact.Homological.Limit.Pullback.Epic (Pullback Preserves Epimorphisms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204, Proposition 2).

## Content
`pullback_epi_of_epi`: In an abelian category, if `f : A ⟶ C_obj` is epic, and `S` is
the pullback constructed via `m = ker (p₁ f - p₂ g)`, then `m ≫ p₂ : S ⟶ B` is an epimorphism.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Theorem (Mac Lane VIII.4 Prop 2, pp. 203–204): Pullback of Epic is Epic**
    In an abelian category, if `f : A ⟶ C_obj` is epic, and `S` is the pullback of `(f, g)`
    constructed via `m = ker (p₁ f - p₂ g)`, then `f' = m ≫ p₂ : S ⟶ B` is an epimorphism. -/
theorem pullback_epi_of_epi {A B C_obj : C} (bip : Biproduct A B)
    (f : A ⟶ C_obj) [hf : IsEpi f] (g : B ⟶ C_obj)
    {S : C} (m : S ⟶ bip.pt) (_hm : IsKernel m (bip.p₁ ≫ f - bip.p₂ ≫ g))
    {Q : C} (_c : C_obj ⟶ Q) (hc : IsCokernel m (bip.p₁ ≫ f - bip.p₂ ≫ g)) :
    IsEpi (m ≫ bip.p₂) where
  cancel_right {Z} u v hComp := by
    have hDiffComp : (m ≫ bip.p₂) ≫ (u - v) = 0 := by
      rw [comp_sub, hComp, sub_self]
    have hZeroM : m ≫ (bip.p₂ ≫ (u - v)) = 0 := by
      calc
        m ≫ (bip.p₂ ≫ (u - v)) = (m ≫ bip.p₂) ≫ (u - v) := by rw [← IsAssociative.assoc]
        _ = 0 := hDiffComp
    let u' := hc.desc (bip.p₂ ≫ (u - v)) hZeroM
    have hu'Comm : (bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ u' = bip.p₂ ≫ (u - v) :=
      hc.desc_comm (bip.p₂ ≫ (u - v)) hZeroM
    have hi1_p2 : bip.i₁ ≫ (bip.p₂ ≫ g) = 0 := by
      calc
        bip.i₁ ≫ (bip.p₂ ≫ g) = (bip.i₁ ≫ bip.p₂) ≫ g := by rw [← IsAssociative.assoc]
        _ = 0 ≫ g := by rw [bip.i₁_p₂]
        _ = 0 := zero_comp g
    have hStepF : f ≫ u' = (bip.i₁ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g)) ≫ u' := by
      have hSubEq : bip.i₁ ≫ (bip.p₁ ≫ f) = bip.i₁ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g) := by
        rw [comp_sub, hi1_p2, sub_zero']
      have hBase : f ≫ u' = (bip.i₁ ≫ (bip.p₁ ≫ f)) ≫ u' := by
        rw [← IsAssociative.assoc, bip.i₁_p₁, IsLeftUnital.id_comp]
      rw [hBase, hSubEq]
    have hZeroF : f ≫ u' = 0 := by
      calc
        f ≫ u' = (bip.i₁ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g)) ≫ u' := hStepF
        _ = bip.i₁ ≫ ((bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ u') := by rw [IsAssociative.assoc]
        _ = bip.i₁ ≫ (bip.p₂ ≫ (u - v)) := by rw [hu'Comm]
        _ = (bip.i₁ ≫ bip.p₂) ≫ (u - v) := by rw [← IsAssociative.assoc]
        _ = 0 ≫ (u - v) := by rw [bip.i₁_p₂]
        _ = 0 := zero_comp (u - v)
    have hu'_zero : u' = 0 := by
      apply hf.cancel_right
      calc
        f ≫ u' = 0 := hZeroF
        _ = f ≫ 0 := (comp_zero f).symm
    have hP2DiffZero : bip.p₂ ≫ (u - v) = 0 := by
      calc
        bip.p₂ ≫ (u - v) = (bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ u' := hu'Comm.symm
        _ = (bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ 0 := by rw [hu'_zero]
        _ = 0 := comp_zero (bip.p₁ ≫ f - bip.p₂ ≫ g)
    have hu_v_zero : u - v = 0 := by
      calc
        u - v = 𝟙 B ≫ (u - v) := (IsLeftUnital.id_comp (u - v)).symm
        _ = (bip.i₂ ≫ bip.p₂) ≫ (u - v) := by rw [bip.i₂_p₂]
        _ = bip.i₂ ≫ (bip.p₂ ≫ (u - v)) := by rw [IsAssociative.assoc]
        _ = bip.i₂ ≫ 0 := by rw [hP2DiffZero]
        _ = 0 := comp_zero bip.i₂
    exact eq_of_sub_eq_zero hu_v_zero

end Exact
