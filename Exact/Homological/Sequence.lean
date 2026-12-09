import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Abelian

universe v u

/-!
# Exact.Homological.Sequence (Complexes, Exactness, and Short Exact Sequences)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories") and Chapter VIII.4 ("Diagram Lemmas").
Alexander Grothendieck (1957), *Tôhoku*.

## Content
- `IsComplex f g`: Composable pair with `f ≫ g = 0`.
- `IsExact f g`: Exactness at `B` in an abelian category (`f ≫ g = 0` and canonical
  comparison `im(f) ⟶ ker(g)` is epic, hence an isomorphism).
- `ShortExactSequence A B D`: Minimal non-redundant short exact sequence
  `0 ⟶ A ─f─⟶ B ─g─⟶ D ⟶ 0` with `IsKernel f g` and `IsCokernel f g`,
  plus derived `is_mono_f`, `is_epi_g`, and `comp_zero`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- A pair of arrows `f : A ⟶ B` and `g : B ⟶ D` is a complex if `f ≫ g = 0`. -/
class IsComplex [HasZeroMorphisms C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D) : Prop where
  comp_zero : f ≫ g = HasZeroMorphisms.zeroMap A D

/-- Exactness at `B` for `A ─f─⟶ B ─g─⟶ D` in an abelian category:
    `f ≫ g = 0` and the canonical lift `im(f) ⟶ ker(g)` is an epimorphism
    (since it is already monic, it is an isomorphism `im(f) ≅ ker(g)`). -/
class IsExact [Preadditive C] [IsAbelian C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D) : Prop where
  comp_zero : f ≫ g = 0
  image_lift_epi :
    let fact := Abelian.epiMonicFactorization f
    let hk := HasKernels.is_kernel g
    have hImZero : fact.m ≫ g = 0 := by
      apply fact.heEpi.cancel_right
      rw [← IsAssociative.assoc, fact.fac, comp_zero, Preadditive.comp_zero]
    IsEpi (hk.lift fact.m hImZero)

/-- A short exact sequence `0 ⟶ A ─f─⟶ B ─g─⟶ D ⟶ 0` specified without redundant fields. -/
structure ShortExactSequence [HasZeroMorphisms C] (A B D : C) where
  f : A ⟶ B
  g : B ⟶ D
  is_kernel_f : IsKernel f g
  is_coker_g : IsCokernel f g

namespace ShortExactSequence

variable [HasZeroMorphisms C] {A B D : C}

theorem is_mono_f (ses : ShortExactSequence A B D) : IsMono ses.f :=
  kernel_is_mono ses.f ses.g ses.is_kernel_f

theorem is_epi_g (ses : ShortExactSequence A B D) : IsEpi ses.g :=
  cokernel_is_epi ses.f ses.g ses.is_coker_g

theorem comp_zero (ses : ShortExactSequence A B D) :
    ses.f ≫ ses.g = HasZeroMorphisms.zeroMap A D :=
  ses.is_kernel_f.comp_zero

end ShortExactSequence

end Exact
