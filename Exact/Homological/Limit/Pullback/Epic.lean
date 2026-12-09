import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct
import Exact.Homological.Abelian.Core
import Exact.Homological.Limit.Pullback.EpicDiff

universe v u

/-!
# Exact.Homological.Limit.Pullback.Epic (Pullback Preserves Epimorphisms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204, Proposition 2).

## Content
- `pullback_epi_of_cokernel`: Core cancellation proof from `hc : IsCokernel m (p₁ ≫ f - p₂ ≫ g)`.
- `pullback_epi_of_epi`: Wired abelian theorem deriving `IsEpi (kHom diff ≫ p₂)` directly
  from `[IsAbelian C]` and `[IsEpi f]`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Core step for Mac Lane VIII.4 Prop 2: if `f` is epic and `p₁ ≫ f - p₂ ≫ g` is a cokernel
    of `m`, then `m ≫ p₂` is an epimorphism. -/
theorem pullback_epi_of_cokernel {A B C_obj : C} (bip : Biproduct A B)
    (f : A ⟶ C_obj) [hf : IsEpi f] (g : B ⟶ C_obj)
    {S : C} (m : S ⟶ bip.pt)
    (hc : IsCokernel m (bip.p₁ ≫ f - bip.p₂ ≫ g)) :
    IsEpi (m ≫ bip.p₂) where
  cancel_right {Z} u v hComp := by
    have hDiffComp : (m ≫ bip.p₂) ≫ (u - v) = 0 := by
      rw [comp_sub, hComp, sub_self]
    have hZeroM : m ≫ (bip.p₂ ≫ (u - v)) = 0 := by
      rw [← IsAssociative.assoc]; exact hDiffComp
    let u' := hc.desc (bip.p₂ ≫ (u - v)) hZeroM
    have hu'Comm : (bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ u' = bip.p₂ ≫ (u - v) :=
      hc.desc_comm (bip.p₂ ≫ (u - v)) hZeroM
    have hi1_p2 : bip.i₁ ≫ (bip.p₂ ≫ g) = 0 := by
      rw [← IsAssociative.assoc, bip.i₁_p₂, zero_comp]
    have hZeroF : f ≫ u' = 0 := by
      have hSubEq : bip.i₁ ≫ (bip.p₁ ≫ f) = bip.i₁ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g) := by
        rw [comp_sub, hi1_p2, sub_zero']
      have hBase : f ≫ u' = (bip.i₁ ≫ (bip.p₁ ≫ f)) ≫ u' := by
        rw [← IsAssociative.assoc, bip.i₁_p₁, IsLeftUnital.id_comp]
      calc
        f ≫ u' = (bip.i₁ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g)) ≫ u' := by rw [hBase, hSubEq]
        _ = bip.i₁ ≫ ((bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ u') := by rw [IsAssociative.assoc]
        _ = bip.i₁ ≫ (bip.p₂ ≫ (u - v)) := by rw [hu'Comm]
        _ = (bip.i₁ ≫ bip.p₂) ≫ (u - v) := by rw [← IsAssociative.assoc]
        _ = 0 := by rw [bip.i₁_p₂, zero_comp]
    have hu'_zero : u' = 0 := by
      apply hf.cancel_right
      rw [hZeroF, comp_zero]
    have hP2DiffZero : bip.p₂ ≫ (u - v) = 0 := by
      rw [← hu'Comm, hu'_zero, comp_zero]
    have hu_v_zero : u - v = 0 := by
      calc
        u - v = (bip.i₂ ≫ bip.p₂) ≫ (u - v) := by rw [bip.i₂_p₂, IsLeftUnital.id_comp]
        _ = bip.i₂ ≫ (bip.p₂ ≫ (u - v)) := by rw [IsAssociative.assoc]
        _ = 0 := by rw [hP2DiffZero, comp_zero]
    exact eq_of_sub_eq_zero hu_v_zero

/-- **Theorem (Mac Lane VIII.4 Prop 2, pp. 203–204): Pullback of Epic is Epic**
    In an abelian category, if `f : A ⟶ C_obj` is epic, the canonical pullback projection
    `HasKernels.kHom (p₁ ≫ f - p₂ ≫ g) ≫ p₂` is an epimorphism. -/
theorem pullback_epi_of_epi [IsAbelian C] {A B C_obj : C} (bip : Biproduct A B)
    (f : A ⟶ C_obj) [IsEpi f] (g : B ⟶ C_obj) :
    IsEpi (HasKernels.kHom (bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ bip.p₂) := by
  have hDiffEpi : IsEpi (bip.p₁ ≫ f - bip.p₂ ≫ g) := diff_is_epi_of_f_epi bip f g
  have hc : IsCokernel (HasKernels.kHom (bip.p₁ ≫ f - bip.p₂ ≫ g)) (bip.p₁ ≫ f - bip.p₂ ≫ g) :=
    @IsAbelian.normal_epis C _ _ _ _ _ (bip.p₁ ≫ f - bip.p₂ ≫ g) hDiffEpi
  exact pullback_epi_of_cokernel bip f g (HasKernels.kHom (bip.p₁ ≫ f - bip.p₂ ≫ g)) hc

end Exact
