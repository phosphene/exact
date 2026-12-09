import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel

universe v u

/-!
# Exact.Model.FinVect.IsoTransport (Iso Algebra & Transport of Kernels/Cokernels/Monics/Epics)
-/

namespace Exact.Model.FinVect

open Exact

variable {C : Type u} [Category.{v} C]

def isoRefl (X : C) : Iso C X X := ⟨𝟙 X, 𝟙 X, IsLeftUnital.id_comp _, IsLeftUnital.id_comp _⟩
def isoSymm {X Y : C} (e : Iso C X Y) : Iso C Y X := ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩

def isoComp {X Y Z : C} (e₁ : Iso C X Y) (e₂ : Iso C Y Z) : Iso C X Z where
  hom := e₁.hom ≫ e₂.hom; inv := e₂.inv ≫ e₁.inv
  hom_inv_id := by
    rw [IsAssociative.assoc, ← IsAssociative.assoc e₂.hom, e₂.hom_inv_id,
        IsLeftUnital.id_comp, e₁.hom_inv_id]
  inv_hom_id := by
    rw [IsAssociative.assoc, ← IsAssociative.assoc e₁.inv, e₁.inv_hom_id,
        IsLeftUnital.id_comp, e₂.inv_hom_id]

theorem monoOfIsoFactor {X X' Y' Y : C} (P : Iso C X X') (Q : Iso C Y' Y)
    {A : X ⟶ Y} {B : X' ⟶ Y'} (hEq : P.hom ≫ B ≫ Q.hom = A) [hA : IsMono A] : IsMono B where
  cancel_left {W} u v huv := by
    have hP : IsMono P.inv := mono_of_left_inverse P.inv P.hom P.inv_hom_id
    apply hP.cancel_left; apply hA.cancel_left
    rw [← hEq, ← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc u,
        P.inv_hom_id, IsRightUnital.comp_id, ← IsAssociative.assoc, ← IsAssociative.assoc,
        IsAssociative.assoc v, P.inv_hom_id, IsRightUnital.comp_id, huv]

theorem epiOfIsoFactor {X X' Y' Y : C} (P : Iso C X X') (Q : Iso C Y' Y)
    {A : X ⟶ Y} {B : X' ⟶ Y'} (hEq : P.hom ≫ B ≫ Q.hom = A) [hA : IsEpi A] : IsEpi B where
  cancel_right {W} u v huv := by
    have hQ : IsEpi Q.inv := epi_of_right_inverse Q.inv Q.hom Q.hom_inv_id
    apply hQ.cancel_right; apply hA.cancel_right
    rw [← hEq, IsAssociative.assoc, IsAssociative.assoc, IsAssociative.assoc,
        IsAssociative.assoc, ← IsAssociative.assoc Q.hom, Q.hom_inv_id,
        IsLeftUnital.id_comp, ← IsAssociative.assoc Q.hom, Q.hom_inv_id,
        IsLeftUnital.id_comp, huv]

variable [HasZeroMorphisms C]

/-- Transports `IsKernel k B` along `A = P.hom ≫ B ≫ Q.hom` to `IsKernel (k ≫ P.inv) A`. -/
def kernelTransport {K X X' Y' Y : C} (P : Iso C X X') (Q : Iso C Y' Y)
    {A : X ⟶ Y} {B : X' ⟶ Y'} (hEq : P.hom ≫ B ≫ Q.hom = A)
    {k : K ⟶ X'} (hk : IsKernel k B) : IsKernel (k ≫ P.inv) A where
  comp_zero := by
    rw [← hEq, IsAssociative.assoc, ← IsAssociative.assoc P.inv, P.inv_hom_id,
        IsLeftUnital.id_comp, ← IsAssociative.assoc, hk.comp_zero, HasZeroMorphisms.zero_comp]
  lift {W} w hw :=
    have hB : (w ≫ P.hom) ≫ B = HasZeroMorphisms.zeroMap W Y' := by
      have hQ : IsMono Q.hom := mono_of_left_inverse Q.hom Q.inv Q.hom_inv_id
      apply hQ.cancel_left
      rw [IsAssociative.assoc, IsAssociative.assoc, hEq, hw, HasZeroMorphisms.zero_comp]
    hk.lift (w ≫ P.hom) hB
  lift_comm {W} w hw := by
    rw [← IsAssociative.assoc, hk.lift_comm, IsAssociative.assoc, P.hom_inv_id, IsRightUnital.comp_id]
  uniq {W} w hw l hl := by
    apply hk.uniq; rw [← hl, IsAssociative.assoc, IsAssociative.assoc, P.inv_hom_id, IsRightUnital.comp_id]

/-- Transports `IsCokernel B c` along `A = P.hom ≫ B ≫ Q.hom` to `IsCokernel A (Q.inv ≫ c)`. -/
def cokernelTransport {X X' Y' Y Qobj : C} (P : Iso C X X') (Q : Iso C Y' Y)
    {A : X ⟶ Y} {B : X' ⟶ Y'} (hEq : P.hom ≫ B ≫ Q.hom = A)
    {c : Y' ⟶ Qobj} (hc : IsCokernel B c) : IsCokernel A (Q.inv ≫ c) where
  zero_comp := by
    rw [← hEq, IsAssociative.assoc, IsAssociative.assoc, ← IsAssociative.assoc Q.hom,
        Q.hom_inv_id, IsLeftUnital.id_comp, hc.zero_comp, HasZeroMorphisms.comp_zero]
  desc {Z} w hw :=
    have hB : B ≫ (Q.hom ≫ w) = HasZeroMorphisms.zeroMap X' Z := by
      have hP : IsEpi P.hom := epi_of_right_inverse P.hom P.inv P.inv_hom_id
      apply hP.cancel_right
      rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc P.hom B Q.hom,
          hEq, hw, HasZeroMorphisms.comp_zero]
    hc.desc (Q.hom ≫ w) hB
  desc_comm {Z} w hw := by
    rw [IsAssociative.assoc, hc.desc_comm, ← IsAssociative.assoc, Q.inv_hom_id, IsLeftUnital.id_comp]
  uniq {Z} w hw d hd := by
    apply hc.uniq; rw [← hd, ← IsAssociative.assoc, ← IsAssociative.assoc, Q.hom_inv_id, IsLeftUnital.id_comp]

end Exact.Model.FinVect
