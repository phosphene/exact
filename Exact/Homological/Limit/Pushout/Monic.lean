import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct
import Exact.Homological.Abelian.Core
import Exact.Homological.Limit.Pushout.MonoDiff

universe v u

/-!
# Exact.Homological.Limit.Pushout.Monic (Pushout Preserves Monomorphisms in Abelian Category)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204 & p. 207, Proposition 2 Dual).

## Content
- `pushout_mono_of_kernel`: Core cancellation proof from `hk : IsKernel (f ≫ i₁ - g ≫ i₂) q`.
- `pushout_mono_of_mono_in_abelian`: Wired abelian theorem deriving `IsMono (i₂ ≫ cHom diff)`
  directly from `[IsAbelian C]` and `[IsMono f]`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Core step for Mac Lane VIII.4 Prop 2 Dual: if `f` is monic and `f ≫ i₁ - g ≫ i₂`
    is a kernel of `q`, then `i₂ ≫ q` is a monomorphism. -/
theorem pushout_mono_of_kernel {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) [hf : IsMono f] (g : A ⟶ C_obj)
    {P : C} (q : bip.pt ⟶ P)
    (hk : IsKernel (f ≫ bip.i₁ - g ≫ bip.i₂) q) :
    IsMono (bip.i₂ ≫ q) where
  cancel_left {W} u v hComp := by
    have hDiffComp : (u - v) ≫ (bip.i₂ ≫ q) = 0 := by
      rw [sub_comp, hComp, sub_self]
    have hZeroQ : ((u - v) ≫ bip.i₂) ≫ q = 0 := by
      rw [IsAssociative.assoc]; exact hDiffComp
    let w := hk.lift ((u - v) ≫ bip.i₂) hZeroQ
    have hwComm : w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂) = (u - v) ≫ bip.i₂ :=
      hk.lift_comm ((u - v) ≫ bip.i₂) hZeroQ
    have hZeroW : w ≫ f = 0 := by
      have h1 : (w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = ((u - v) ≫ bip.i₂) ≫ bip.p₁ := by
        rw [hwComm]
      have hLHS : (w ≫ (f ≫ bip.i₁ - g ≫ bip.i₂)) ≫ bip.p₁ = w ≫ f := by
        rw [comp_sub, sub_comp, IsAssociative.assoc, IsAssociative.assoc,
            IsAssociative.assoc, IsAssociative.assoc,
            bip.i₁_p₁, bip.i₂_p₁, IsRightUnital.comp_id, comp_zero, comp_zero, sub_zero']
      have hRHS : ((u - v) ≫ bip.i₂) ≫ bip.p₁ = 0 := by
        rw [IsAssociative.assoc, bip.i₂_p₁, comp_zero]
      rw [hLHS, hRHS] at h1
      exact h1
    have hw_zero : w = 0 := by
      apply hf.cancel_left
      rw [hZeroW, zero_comp]
    have hI2Zero : (u - v) ≫ bip.i₂ = 0 := by
      rw [← hwComm, hw_zero, zero_comp]
    have hu_v_zero : u - v = 0 := by
      calc
        u - v = (u - v) ≫ (bip.i₂ ≫ bip.p₂) := by rw [bip.i₂_p₂, IsRightUnital.comp_id]
        _ = ((u - v) ≫ bip.i₂) ≫ bip.p₂ := by rw [← IsAssociative.assoc]
        _ = 0 := by rw [hI2Zero, zero_comp]
    exact eq_of_sub_eq_zero hu_v_zero

/-- **Theorem (Mac Lane VIII.4 Prop 2 Dual): Pushout of Monic is Monic in Abelian Category**
    In an abelian category, if `f : A ⟶ B` is monic, the canonical pushout injection
    `i₂ ≫ HasCokernels.cHom (f ≫ i₁ - g ≫ i₂)` is a monomorphism. -/
theorem pushout_mono_of_mono_in_abelian [IsAbelian C] {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) [IsMono f] (g : A ⟶ C_obj) :
    IsMono (bip.i₂ ≫ HasCokernels.cHom (f ≫ bip.i₁ - g ≫ bip.i₂)) := by
  have hDiffMono : IsMono (f ≫ bip.i₁ - g ≫ bip.i₂) := diff_is_mono_of_f_mono bip f g
  have hk : IsKernel (f ≫ bip.i₁ - g ≫ bip.i₂) (HasCokernels.cHom (f ≫ bip.i₁ - g ≫ bip.i₂)) :=
    @IsAbelian.normal_monos C _ _ _ _ _ (f ≫ bip.i₁ - g ≫ bip.i₂) hDiffMono
  exact pushout_mono_of_kernel bip f g (HasCokernels.cHom (f ≫ bip.i₁ - g ≫ bip.i₂)) hk

end Exact
