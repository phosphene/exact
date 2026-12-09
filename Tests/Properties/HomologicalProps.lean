import Plausible
import Exact
import Tests.Properties.Harness
import Tests.Properties.Generators

/-!
# Tests.Properties.HomologicalProps (Plausible Property Suite on Abelian `FinVect 5`)

Runs randomized `Plausible` tests executing our computable homological machinery
(`computeNormalForm`, `HasKernels`, `HasCokernels`, `Biproduct`, `epiMonicFactorization`,
`coimage_iso_image`, `pullbackOfBiproductKernel`, `pushoutOfBiproductCokernel`, `short_five_iso`)
across generated matrices in `FinVect 5`.
-/

namespace Tests.Properties

open Exact
open Exact.Abelian
open Exact.Model
open Exact.Model.FinVect

private def bip22 : Biproduct (C := FinVect 5) ⟨2⟩ ⟨2⟩ :=
  HasBinaryBiproducts.biprod (C := FinVect 5) ⟨2⟩ ⟨2⟩

private def ses121 : ShortExactSequence (C := FinVect 5) ⟨1⟩ ⟨2⟩ ⟨1⟩ where
  f := canonProj 1 2 1
  g := canonCokerHom 2 1
  is_kernel_f := canonProj_normal_mono (p := 5) (by decide)
  is_coker_g := canonProj_isCokernel (p := 5) (by decide) (by decide)

/-- Builds a random upper-triangular morphism on `0 → 1 → 2 → 1 → 0` with invertible `f, h`
    and verifies `short_five_iso` computes an actual two-sided inverse for `g`! -/
private def checkShortFiveRandom (fVal hVal offDiag : ZMod 5) : Bool :=
  if hf : fVal = 0 then true
  else if hh : hVal = 0 then true
  else
    let f : (⟨1⟩ : FinVect 5) ⟶ ⟨1⟩ := fun _ _ => fVal
    let h : (⟨1⟩ : FinVect 5) ⟶ ⟨1⟩ := fun _ _ => hVal
    let g : (⟨2⟩ : FinVect 5) ⟶ ⟨2⟩ := fun i j =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => fVal | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => offDiag | ⟨1, _⟩, ⟨1, _⟩ => hVal
    let isoF : Iso (FinVect 5) ⟨1⟩ ⟨1⟩ :=
      ⟨f, fun _ _ => ZMod.IsPrimeMod.inv fVal,
        funext fun i => funext fun j => by
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; match i, j with
          | 0, 0 =>
            change finSum (fun _ : Fin 1 => fVal * ZMod.IsPrimeMod.inv fVal) = 1
            simp [finSum, Exact.Ground.Order.CommRing.zero_add, ZMod.IsPrimeMod.mul_inv fVal hf],
        funext fun i => funext fun j => by
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; match i, j with
          | 0, 0 =>
            change finSum (fun _ : Fin 1 => ZMod.IsPrimeMod.inv fVal * fVal) = 1
            simp [finSum, Exact.Ground.Order.CommRing.zero_add, ZMod.inv_mul fVal hf]⟩
    let isoH : Iso (FinVect 5) ⟨1⟩ ⟨1⟩ :=
      ⟨h, fun _ _ => ZMod.IsPrimeMod.inv hVal,
        funext fun i => funext fun j => by
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; match i, j with
          | 0, 0 =>
            change finSum (fun _ : Fin 1 => hVal * ZMod.IsPrimeMod.inv hVal) = 1
            simp [finSum, Exact.Ground.Order.CommRing.zero_add, ZMod.IsPrimeMod.mul_inv hVal hh],
        funext fun i => funext fun j => by
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; match i, j with
          | 0, 0 =>
            change finSum (fun _ : Fin 1 => ZMod.IsPrimeMod.inv hVal * hVal) = 1
            simp [finSum, Exact.Ground.Order.CommRing.zero_add, ZMod.inv_mul hVal hh]⟩
    have hSq1 : ses121.f ≫ g = f ≫ ses121.f := funext fun i => funext fun j => by
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 =>
        change finSum (fun k : Fin 2 => canonProj 1 2 1 ⟨0, hi⟩ k * g k ⟨0, hj⟩) =
          finSum (fun k : Fin 1 => fVal * canonProj 1 2 1 k ⟨0, hj⟩)
        simp [finSum, canonProj, g, Exact.Ground.Order.CommRing.zero_add, Exact.Ground.Order.CommRing.add_zero,
              Exact.Ground.Order.CommRing.one_mul, Exact.Ground.Order.CommRing.zero_mul, Exact.Ground.Order.CommRing.mul_one]
      | 0, 1 =>
        change finSum (fun k : Fin 2 => canonProj 1 2 1 ⟨0, hi⟩ k * g k ⟨1, hj⟩) =
          finSum (fun k : Fin 1 => fVal * canonProj 1 2 1 k ⟨1, hj⟩)
        simp [finSum, canonProj, g, Exact.Ground.Order.CommRing.add_zero,
              Exact.Ground.Order.CommRing.zero_mul, Exact.Ground.Order.CommRing.mul_zero]
    have hSq2 : ses121.g ≫ h = g ≫ ses121.g := funext fun i => funext fun j => by
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 =>
        change finSum (fun k : Fin 1 => canonCokerHom 2 1 ⟨0, hi⟩ k * hVal) =
          finSum (fun k : Fin 2 => g ⟨0, hi⟩ k * canonCokerHom 2 1 k ⟨0, hj⟩)
        simp [finSum, canonCokerHom, g, Exact.Ground.Order.CommRing.add_zero,
              Exact.Ground.Order.CommRing.zero_mul, Exact.Ground.Order.CommRing.mul_zero]
      | 1, 0 =>
        change finSum (fun k : Fin 1 => canonCokerHom 2 1 ⟨1, hi⟩ k * hVal) =
          finSum (fun k : Fin 2 => g ⟨1, hi⟩ k * canonCokerHom 2 1 k ⟨0, hj⟩)
        simp [finSum, canonCokerHom, g, Exact.Ground.Order.CommRing.zero_add, Exact.Ground.Order.CommRing.add_zero,
              Exact.Ground.Order.CommRing.one_mul, Exact.Ground.Order.CommRing.mul_zero, Exact.Ground.Order.CommRing.mul_one]
    let res := short_five_iso ses121.f ses121.g ses121.is_kernel_f ses121.is_coker_g
      ses121.f ses121.g ses121.is_kernel_f ses121.is_coker_g f g h hSq1 hSq2 isoF rfl isoH rfl
    (res.val.hom == g) && (g ≫ res.val.inv == 𝟙 (⟨2⟩ : FinVect 5)) && (res.val.inv ≫ g == 𝟙 (⟨2⟩ : FinVect 5))

def runHomologicalProperties : IO Unit := do
  assertPlausible "FinVect 5 NormalForm P ≫ D_r ≫ Q = A (2×3 matrices)"
    (∀ M : Mat23 5,
      let A := M.toHom; let nf := computeNormalForm A
      (nf.P.hom ≫ canonProj 2 3 nf.r ≫ nf.Q.hom = A) ∧
      (nf.P.hom ≫ nf.P.inv = 𝟙 (⟨2⟩ : FinVect 5)) ∧
      (nf.Q.hom ≫ nf.Q.inv = 𝟙 (⟨3⟩ : FinVect 5)))
    (numInst := 50)
  assertPlausible "FinVect 5 Kernel & Cokernel exact zero equations (2×2 matrices)"
    (∀ M : Mat2 5,
      let A := M.toHom
      (HasKernels.kHom A ≫ A = 0) ∧ (A ≫ HasCokernels.cHom A = 0))
    (numInst := 50)
  assertPlausible "FinVect 5 Epi-Monic Factorization & First Iso Theorem (2×2 matrices)"
    (∀ M : Mat2 5,
      let A := M.toHom; let fact := epiMonicFactorization A
      let iso := coimage_iso_image A fact fact
      (fact.e ≫ fact.m = A) ∧ (iso.hom ≫ iso.inv = 𝟙 fact.imObj) ∧ (iso.inv ≫ iso.hom = 𝟙 fact.imObj))
    (numInst := 50)
  assertPlausible "FinVect 5 Pullback & Pushout commuting squares (2×2 matrices)"
    (∀ M N : Mat2 5,
      let f := M.toHom; let g := N.toHom
      let diffPb := bip22.p₁ ≫ f - bip22.p₂ ≫ g
      let mPb := HasKernels.kHom diffPb
      let diffPo := f ≫ bip22.i₁ - g ≫ bip22.i₂
      let qPo := HasCokernels.cHom diffPo
      ((mPb ≫ bip22.p₁) ≫ f = (mPb ≫ bip22.p₂) ≫ g) ∧
      (f ≫ (bip22.i₁ ≫ qPo) = g ≫ (bip22.i₂ ≫ qPo)))
    (numInst := 40)
  assertPlausible "FinVect 5 Short Five Lemma computed matrix inverse (random invertible rows)"
    (∀ fVal hVal offDiag : ZMod 5, checkShortFiveRandom fVal hVal offDiag = true)
    (numInst := 50)

end Tests.Properties
