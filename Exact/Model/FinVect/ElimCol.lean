import Exact.Model.FinVect.ElemOps
import Exact.Model.FinVect.ElemOpsAdd
import Exact.Model.FinVect.Pivot

/-!
# Exact.Model.FinVect.ElimCol (Column Clearing Loop for Normal Form)

Computably clears entries `(i, s)` for `s < i < k` using row shears against pivot `(s, s) = 1`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.IsPrimeMod p]

/-- Clears entries `(i, s)` for `s < i < k` using row shears against pivot `(s, s) = 1`. -/
def clearColAux {m n s : Nat} (hsM : s < m) (hsN : s < n) :
    (k : Nat) → k ≤ m → (A : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩) →
    IsReducedAt s A → A ⟨s, hsM⟩ ⟨s, hsN⟩ = 1 →
    { res : Iso (FinVect p) ⟨m⟩ ⟨m⟩ × ((⟨m⟩ : FinVect p) ⟶ ⟨n⟩) //
      res.1.hom ≫ A = res.2 ∧ IsReducedAt s res.2 ∧ res.2 ⟨s, hsM⟩ ⟨s, hsN⟩ = 1 ∧
      ∀ (i : Fin m), s < i.val → i.val < k → res.2 i ⟨s, hsN⟩ = 0 }
  | 0, _, A, hRed, hPiv =>
    ⟨(isoRefl (C := FinVect p) ⟨m⟩, A), IsLeftUnital.id_comp A, hRed, hPiv, fun _ _ hi => nomatch hi⟩
  | k + 1, hk, A, hRed, hPiv =>
    match clearColAux hsM hsN k (Nat.le_of_lt hk) A hRed hPiv with
    | ⟨(P, B), hPB, hRedB, hPivB, hClrB⟩ =>
      have hRedB : IsReducedAt s B := hRedB
      have hPivB : B ⟨s, hsM⟩ ⟨s, hsN⟩ = 1 := hPivB
      if hsk : s < k then
        let dst : Fin m := ⟨k, hk⟩
        let src : Fin m := ⟨s, hsM⟩
        have hne : dst ≠ src := fun h => by have := congrArg Fin.val h; dsimp [dst, src] at this; omega
        let c := -(B dst ⟨s, hsN⟩)
        let E := addRowIso (p := p) dst src hne c
        let B' : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩ := E.hom ≫ B
        ⟨(isoComp E P, B'),
          by change (E.hom ≫ P.hom) ≫ A = E.hom ≫ B; rw [IsAssociative.assoc, hPB],
          fun i j hij => by
            change (matMul (p := p) (addRowMat dst src c) B) i j = _
            rw [addRowMat_mul_left dst src hne c]
            by_cases hid : i = dst
            · rw [hid]
              have hj : j.val < s := by
                rcases hij with hi | hj
                · rw [hid] at hi; dsimp [dst] at hi; omega
                · exact hj
              have hsrc0 : B src j = 0 := by
                rw [hRedB src j (Or.inr hj)]; simp [src, Nat.ne_of_gt hj]
              simp only [ite_true, hsrc0, CommRing.mul_zero, CommRing.add_zero]
              exact hRedB dst j (Or.inr hj)
            · simp only [hid, ite_false]; exact hRedB i j hij,
          by
            change (matMul (p := p) (addRowMat dst src c) B) src ⟨s, hsN⟩ = 1
            rw [addRowMat_mul_left dst src hne c]; simp only [Ne.symm hne, ite_false]; exact hPivB,
          fun i hsi hik => by
            change (matMul (p := p) (addRowMat dst src c) B) i ⟨s, hsN⟩ = 0
            rw [addRowMat_mul_left dst src hne c]
            by_cases hid : i = dst
            · rw [hid]; simp only [ite_true]
              change B dst ⟨s, hsN⟩ + -(B dst ⟨s, hsN⟩) * B ⟨s, hsM⟩ ⟨s, hsN⟩ = 0
              rw [hPivB, CommRing.mul_one, CommRing.add_right_neg]
            · simp only [hid, ite_false]
              exact hClrB i hsi (by have : i.val ≠ k := fun h => hid (Fin.ext h); omega)⟩
      else
        ⟨(P, B), hPB, hRedB, hPivB, fun i hsi hik => hClrB i hsi (by omega)⟩

end Exact.Model.FinVect
