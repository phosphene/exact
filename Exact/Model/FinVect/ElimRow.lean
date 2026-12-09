import Exact.Model.FinVect.ElemOps
import Exact.Model.FinVect.ElemOpsAdd
import Exact.Model.FinVect.Pivot

/-!
# Exact.Model.FinVect.ElimRow (Row Clearing Loop for Normal Form)

Computably clears entries `(s, j)` for `s < j < k` using column shears against pivot `(s, s) = 1`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.IsPrimeMod p]

/-- Clears entries `(s, j)` for `s < j < k` using column shears, completing `IsReducedAt (s + 1)`. -/
def clearRowAux {m n s : Nat} (hsM : s < m) (hsN : s < n) :
    (k : Nat) → k ≤ n → (A : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩) →
    IsReducedAt s A → A ⟨s, hsM⟩ ⟨s, hsN⟩ = 1 →
    (∀ i : Fin m, s < i.val → A i ⟨s, hsN⟩ = 0) →
    { res : Iso (FinVect p) ⟨n⟩ ⟨n⟩ × ((⟨m⟩ : FinVect p) ⟶ ⟨n⟩) //
      A ≫ res.1.hom = res.2 ∧ IsReducedAt s res.2 ∧ res.2 ⟨s, hsM⟩ ⟨s, hsN⟩ = 1 ∧
      (∀ i : Fin m, s < i.val → res.2 i ⟨s, hsN⟩ = 0) ∧
      (∀ j : Fin n, s < j.val → j.val < k → res.2 ⟨s, hsM⟩ j = 0) }
  | 0, _, A, hRed, hPiv, hCol =>
    ⟨(isoRefl (C := FinVect p) ⟨n⟩, A), IsRightUnital.comp_id A, hRed, hPiv, hCol, fun _ _ hj => nomatch hj⟩
  | k + 1, hk, A, hRed, hPiv, hCol =>
    match clearRowAux hsM hsN k (Nat.le_of_lt hk) A hRed hPiv hCol with
    | ⟨(Q, B), hBQ, hRedB, hPivB, hColB, hRowB⟩ =>
      have hRedB : IsReducedAt s B := hRedB
      have hPivB : B ⟨s, hsM⟩ ⟨s, hsN⟩ = 1 := hPivB
      if hsk : s < k then
        let dst : Fin n := ⟨s, hsN⟩
        let src : Fin n := ⟨k, hk⟩
        have hne : dst ≠ src := fun h => by have := congrArg Fin.val h; dsimp [dst, src] at this; omega
        let c := -(B ⟨s, hsM⟩ src)
        let E := addRowIso (p := p) dst src hne c
        let B' : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩ := B ≫ E.hom
        ⟨(isoComp Q E, B'),
          by change A ≫ (Q.hom ≫ E.hom) = B ≫ E.hom; rw [← IsAssociative.assoc, hBQ],
          fun i j hij => by
            change (matMul (p := p) B (addRowMat dst src c)) i j = _
            rw [addRowMat_mul_right B dst src hne c]
            by_cases hjs : j = src
            · rw [hjs]
              have hi : i.val < s := by
                rcases hij with hi | hj
                · exact hi
                · rw [hjs] at hj; dsimp [src] at hj; omega
              have hdst0 : B i dst = 0 := by
                rw [hRedB i dst (Or.inl hi)]; simp [dst, Nat.ne_of_lt hi]
              simp only [ite_true, hdst0, CommRing.zero_mul, CommRing.add_zero]
              exact hRedB i src (Or.inl hi)
            · simp only [hjs, ite_false]; exact hRedB i j hij,
          by
            change (matMul (p := p) B (addRowMat dst src c)) ⟨s, hsM⟩ dst = 1
            rw [addRowMat_mul_right B dst src hne c]; simp only [hne, ite_false]; exact hPivB,
          fun i hsi => by
            change (matMul (p := p) B (addRowMat dst src c)) i dst = 0
            rw [addRowMat_mul_right B dst src hne c]; simp only [hne, ite_false]; exact hColB i hsi,
          fun j hsj hjk => by
            change (matMul (p := p) B (addRowMat dst src c)) ⟨s, hsM⟩ j = 0
            rw [addRowMat_mul_right B dst src hne c]
            by_cases hjs : j = src
            · rw [hjs]; simp only [ite_true]
              change B ⟨s, hsM⟩ src + B ⟨s, hsM⟩ ⟨s, hsN⟩ * -(B ⟨s, hsM⟩ src) = 0
              rw [hPivB, CommRing.one_mul, CommRing.add_right_neg]
            · simp only [hjs, ite_false]
              exact hRowB j hsj (by have : j.val ≠ k := fun h => hjs (Fin.ext h); omega)⟩
      else
        ⟨(Q, B), hBQ, hRedB, hPivB, hColB, fun j hsj hjk => hRowB j hsj (by omega)⟩

end Exact.Model.FinVect
