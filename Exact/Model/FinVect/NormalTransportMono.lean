import Exact.Homological.Kernel
import Exact.Model.FinVect.Preadditive
import Exact.Model.FinVect.IsoTransport
import Exact.Model.FinVect.CanonProjMono

/-!
# Exact.Model.FinVect.NormalTransportMono (Normal Monomorphism Transport)
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

/-- Transports `canonProj_normal_mono` along `P.hom ≫ D_r ≫ Q.hom = f` when `f` is monic. -/
def normalMonoOfFac {m n r : Nat} (hrM : r ≤ m) (hrN : r ≤ n)
    (P : Iso (FinVect p) ⟨m⟩ ⟨m⟩) (Q : Iso (FinVect p) ⟨n⟩ ⟨n⟩)
    (f : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩) (hFac : P.hom ≫ canonProj m n r ≫ Q.hom = f)
    [IsMono f] :
    IsKernel (C := FinVect p) (K := ⟨m⟩) (X := ⟨n⟩) (Y := ⟨n - r⟩)
      f (Q.inv ≫ canonCokerHom n r) := by
  have hDMono : IsMono (C := FinVect p) (X := ⟨m⟩) (Y := ⟨n⟩) (canonProj m n r) :=
    monoOfIsoFactor P Q hFac
  have hr : r = m := @canonProj_eq_m_of_mono p _ m n r hrM hDMono
  subst hr; subst hFac
  let hKerD := canonProj_normal_mono (p := p) hrN
  let hKerQ : IsKernel (C := FinVect p) (K := ⟨r⟩) (X := ⟨n⟩) (Y := ⟨n - r⟩)
      (canonProj r n r ≫ Q.hom) (Q.inv ≫ canonCokerHom n r) := {
    comp_zero := by
      rw [IsAssociative.assoc, ← IsAssociative.assoc Q.hom, Q.hom_inv_id,
          IsLeftUnital.id_comp, hKerD.comp_zero]
    lift {W} w hw := hKerD.lift (w ≫ Q.inv) (by rw [IsAssociative.assoc]; exact hw)
    lift_comm {W} w hw := by
      rw [← IsAssociative.assoc, hKerD.lift_comm, IsAssociative.assoc, Q.inv_hom_id,
          IsRightUnital.comp_id]
    uniq {W} w hw l hl := by
      apply hKerD.uniq
      rw [← hl, IsAssociative.assoc, IsAssociative.assoc, Q.hom_inv_id, IsRightUnital.comp_id]
  }
  exact {
    comp_zero := by rw [IsAssociative.assoc, hKerQ.comp_zero, HasZeroMorphisms.comp_zero]
    lift {W} w hw := hKerQ.lift w hw ≫ P.inv
    lift_comm {W} w hw := by
      rw [IsAssociative.assoc, ← IsAssociative.assoc P.inv, P.inv_hom_id,
          IsLeftUnital.id_comp, hKerQ.lift_comm]
    uniq {W} w hw l hl := by
      have h1 : l ≫ P.hom = hKerQ.lift w hw := by
        apply hKerQ.uniq; rw [IsAssociative.assoc]; exact hl
      rw [← h1, IsAssociative.assoc, P.hom_inv_id, IsRightUnital.comp_id]
  }

end Exact.Model.FinVect
