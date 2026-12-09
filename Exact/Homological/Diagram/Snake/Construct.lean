import Exact.Category.Core
import Exact.Homological.Abelian
import Exact.Homological.Sequence
import Exact.Homological.Limit
import Exact.Homological.Diagram.Snake.Data
import Exact.Homological.Diagram.Snake.Roof
import Exact.Homological.Diagram.Snake.Floor

universe v u

/-!
# Exact.Homological.Diagram.Snake.Construct (Abelian Construction of Snake Spine)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 206–208).
-/

namespace Exact

open Preadditive
open Exact.Abelian

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Computably assembles `SnakeConnectingData` from two short exact sequences in `[IsAbelian C]`
    via canonical biproduct pullbacks, pushouts, and abelian normality. -/
def mkSnakeConnectingData [IsAbelian C] {A B C_obj A' B' C'_obj : C}
    (top : ShortExactSequence A B C_obj) (bot : ShortExactSequence A' B' C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj) :
    SnakeConnectingData top.f top.g bot.f bot.g f g h := by
  let c₀ := HasKernels.ker h; let k := HasKernels.kHom h; let hk := HasKernels.is_kernel h
  let a₁ := HasCokernels.coker f; let p := HasCokernels.cHom f; let hp := HasCokernels.is_cokernel f
  let bip₁ := HasBinaryBiproducts.biprod B c₀
  let diff₁ := bip₁.p₁ ≫ top.g - bip₁.p₂ ≫ k
  let kPb := HasKernels.kHom diff₁
  let pb := pullbackOfBiproductKernel bip₁ top.g k kPb (HasKernels.is_kernel diff₁)
  let k' := kPb ≫ bip₁.p₁; let u := kPb ≫ bip₁.p₂
  have huEpi : IsEpi u := @pullback_epi_of_epi C _ _ _ _ _ _ bip₁ top.g top.is_epi_g k
  have hCommTop : top.f ≫ top.g = HasZeroMorphisms.zeroMap A c₀ ≫ k := by
    rw [top.comp_zero, HasZeroMorphisms.zero_comp]
  let s := pb.lift top.f (HasZeroMorphisms.zeroMap A c₀) hCommTop
  let hsKer := pullbackKernelOfKernel top.f top.g top.is_kernel_f k k' u pb
  let huCoker : IsCokernel s u :=
    @cokernelOfKernelComp C _ _ _ _ u huEpi _ s hsKer _ (HasKernels.kHom u)
      (@IsAbelian.normal_epis C _ _ _ _ _ u huEpi)
  let bip₂ := HasBinaryBiproducts.biprod B' a₁
  let diff₂ := bot.f ≫ bip₂.i₁ - p ≫ bip₂.i₂
  let qPo := HasCokernels.cHom diff₂
  let po := pushoutOfBiproductCokernel bip₂ bot.f p qPo (HasCokernels.is_cokernel diff₂)
  let p' := bip₂.i₁ ≫ qPo; let u' := bip₂.i₂ ≫ qPo
  have hu'Mono : IsMono u' := @pushout_mono_of_mono_in_abelian C _ _ _ _ _ _ bip₂ bot.f bot.is_mono_f p
  have hCommBot : bot.f ≫ bot.g = p ≫ HasZeroMorphisms.zeroMap a₁ C'_obj := by
    rw [bot.comp_zero, HasZeroMorphisms.comp_zero]
  let s' := po.desc bot.g (HasZeroMorphisms.zeroMap a₁ C'_obj) hCommBot
  let hs'Coker := pushoutCokernelOfCokernel bot.f bot.g bot.is_coker_g p p' u' po
  let hu'Ker : IsKernel u' s' :=
    @kernelOfCokernelComp C _ _ _ _ u' hu'Mono _ s' hs'Coker _ (HasCokernels.cHom u')
      (@IsAbelian.normal_monos C _ _ _ _ _ u' hu'Mono)
  exact {
    c₀ := c₀, k := k, hk := hk, a₁ := a₁, p := p, hp := hp
    d := HasKernels.ker diff₁, k' := k', u := u, huEpi := huEpi, pbComm := pb.comm
    d' := HasCokernels.coker diff₂, p' := p', u' := u', hu'Mono := hu'Mono, poComm := po.comm
    s := s, huCoker := huCoker, s' := s', hu'Ker := hu'Ker
    hsComp := pb.lift_fst top.f (HasZeroMorphisms.zeroMap A c₀) hCommTop
    hs'Comp := po.desc_fst bot.g (HasZeroMorphisms.zeroMap a₁ C'_obj) hCommBot
  }

end Exact
