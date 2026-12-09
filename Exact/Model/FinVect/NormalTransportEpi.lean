import Exact.Homological.Kernel
import Exact.Model.FinVect.Preadditive
import Exact.Model.FinVect.IsoTransport
import Exact.Model.FinVect.CanonProjEpi

/-!
# Exact.Model.FinVect.NormalTransportEpi (Normal Epimorphism Transport)
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

/-- Transports `canonProj_normal_epi` along `P.hom ≫ D_r ≫ Q.hom = f` when `f` is epic. -/
def normalEpiOfFac {m n r : Nat} (hrM : r ≤ m) (hrN : r ≤ n)
    (P : Iso (FinVect p) ⟨m⟩ ⟨m⟩) (Q : Iso (FinVect p) ⟨n⟩ ⟨n⟩)
    (f : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩) (hFac : P.hom ≫ canonProj m n r ≫ Q.hom = f)
    [IsEpi f] :
    IsCokernel (C := FinVect p) (X := ⟨m - r⟩) (Y := ⟨m⟩) (Q := ⟨n⟩)
      (canonKerHom m r ≫ P.inv) f := by
  have hDEpi : IsEpi (C := FinVect p) (X := ⟨m⟩) (Y := ⟨n⟩) (canonProj m n r) :=
    epiOfIsoFactor P Q hFac
  have hr : r = n := @canonProj_eq_n_of_epi p _ m n r hrN hDEpi
  subst hr; subst hFac
  let hCokD := canonProj_normal_epi (p := p) hrM
  let hCokP : IsCokernel (C := FinVect p) (X := ⟨m - r⟩) (Y := ⟨m⟩) (Q := ⟨r⟩)
      (canonKerHom m r ≫ P.inv) (P.hom ≫ canonProj m r r) := {
    zero_comp := by
      rw [IsAssociative.assoc, ← IsAssociative.assoc P.inv, P.inv_hom_id,
          IsLeftUnital.id_comp, hCokD.zero_comp]
    desc {Z} w hw := hCokD.desc (P.inv ≫ w) (by rw [← IsAssociative.assoc]; exact hw)
    desc_comm {Z} w hw := by
      rw [IsAssociative.assoc, hCokD.desc_comm, ← IsAssociative.assoc, P.hom_inv_id,
          IsLeftUnital.id_comp]
    uniq {Z} w hw d hd := by
      apply hCokD.uniq
      rw [← hd, ← IsAssociative.assoc, ← IsAssociative.assoc, P.inv_hom_id, IsLeftUnital.id_comp]
  }
  exact {
    zero_comp := by
      have h1 : (canonKerHom m r ≫ P.inv) ≫ P.hom ≫ canonProj m r r ≫ Q.hom =
          ((canonKerHom m r ≫ P.inv) ≫ P.hom ≫ canonProj m r r) ≫ Q.hom := by
        simp only [IsAssociative.assoc]
      rw [h1, hCokP.zero_comp, HasZeroMorphisms.zero_comp]
    desc {Z} w hw := Q.inv ≫ hCokP.desc w hw
    desc_comm {Z} w hw := by
      have h1 : (P.hom ≫ canonProj m r r ≫ Q.hom) ≫ Q.inv ≫ hCokP.desc w hw =
          (P.hom ≫ canonProj m r r) ≫ (Q.hom ≫ Q.inv) ≫ hCokP.desc w hw := by
        simp only [IsAssociative.assoc]
      rw [h1, Q.hom_inv_id, IsLeftUnital.id_comp, hCokP.desc_comm]
    uniq {Z} w hw d hd := by
      have h1 : Q.hom ≫ d = hCokP.desc w hw := by
        apply hCokP.uniq
        have h2 : (P.hom ≫ canonProj m r r) ≫ Q.hom ≫ d =
            (P.hom ≫ canonProj m r r ≫ Q.hom) ≫ d := by simp only [IsAssociative.assoc]
        rw [h2]; exact hd
      rw [← h1, ← IsAssociative.assoc, Q.inv_hom_id, IsLeftUnital.id_comp]
  }

end Exact.Model.FinVect
