import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct

universe v u

/-!
# Exact.Homological.Limit.Pullback.EpicDiff (Epicity of Biproduct Difference Arrow)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 203–204, Proposition 2).

## Content
`diff_is_epi_of_f_epi`: The difference arrow `p₁ ≫ f - p₂ ≫ g` on the biproduct `A ⊕ B`
is an epimorphism whenever `f` is an epimorphism.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Theorem (Mac Lane VIII.4 Prop 2, p. 203):**
    The difference arrow `p₁ ≫ f - p₂ ≫ g` on the biproduct `A ⊕ B` is an epimorphism
    whenever `f` is an epimorphism.
    *"Here f p₁ - g p₂ is epi. For suppose h (f p₁ - g p₂) = 0 for some h. Then,
    using the injection i₁ of the biproduct,
      0 = h (f p₁ - g p₂) i₁ = h f p₁ i₁ = h f,
    and h = 0 because f is given to be epi."* -/
theorem diff_is_epi_of_f_epi {A B C_obj : C} (bip : Biproduct A B)
    (f : A ⟶ C_obj) [hf : IsEpi f] (g : B ⟶ C_obj) :
    IsEpi (bip.p₁ ≫ f - bip.p₂ ≫ g) where
  cancel_right {Z} u v hComp := by
    have hDiffComp : (bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ (u - v) = 0 := by
      rw [comp_sub, hComp, sub_self]
    have hi1_p2 : bip.i₁ ≫ (bip.p₂ ≫ g) = 0 := by
      calc
        bip.i₁ ≫ (bip.p₂ ≫ g) = (bip.i₁ ≫ bip.p₂) ≫ g := by rw [← IsAssociative.assoc]
        _ = 0 ≫ g := by rw [bip.i₁_p₂]
        _ = 0 := zero_comp g
    have hStep1 : f ≫ (u - v) = (bip.i₁ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g)) ≫ (u - v) := by
      have hSubEq : bip.i₁ ≫ (bip.p₁ ≫ f) = bip.i₁ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g) := by
        rw [comp_sub, hi1_p2, sub_zero']
      have hBase : f ≫ (u - v) = (bip.i₁ ≫ (bip.p₁ ≫ f)) ≫ (u - v) := by
        rw [← IsAssociative.assoc, bip.i₁_p₁, IsLeftUnital.id_comp]
      rw [hBase, hSubEq]
    have hZero : f ≫ (u - v) = 0 := by
      calc
        f ≫ (u - v) = (bip.i₁ ≫ (bip.p₁ ≫ f - bip.p₂ ≫ g)) ≫ (u - v) := hStep1
        _ = bip.i₁ ≫ ((bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ (u - v)) := by rw [IsAssociative.assoc]
        _ = bip.i₁ ≫ 0 := by rw [hDiffComp]
        _ = 0 := comp_zero bip.i₁
    have hu_v_zero : u - v = 0 := by
      apply hf.cancel_right
      calc
        f ≫ (u - v) = 0 := hZero
        _ = f ≫ 0 := (comp_zero f).symm
    exact eq_of_sub_eq_zero hu_v_zero

end Exact
