import Exact.Model.FinVect.CanonProj
import Exact.Model.FinVect.MovePivot
import Exact.Model.FinVect.ElimCol
import Exact.Model.FinVect.ElimRow
import Exact.Model.FinVect.ReducedStep

/-!
# Exact.Model.FinVect.NormalForm (Computable Rank Normal Form `A = P ≫ D_r ≫ Q`)

Constructs `MatrixNormalForm A`: any `m × n` matrix over a prime field `ZMod p` factors
computably as `P.hom ≫ canonProj m n r ≫ Q.hom` with invertible `P, Q`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.IsPrimeMod p]

/-- Exact rank normal form factorization `P.hom ≫ D_r ≫ Q.hom = A` in `FinVect p`. -/
structure MatrixNormalForm {m n : Nat} (A : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩) where
  r : Nat
  hrM : r ≤ m
  hrN : r ≤ n
  P : Iso (FinVect p) ⟨m⟩ ⟨m⟩
  Q : Iso (FinVect p) ⟨n⟩ ⟨n⟩
  fac : P.hom ≫ canonProj m n r ≫ Q.hom = A

/-- Recursive normal-form driver advancing `s` by `fuel` steps. -/
def computeNormalFormAux {m n : Nat} :
    (fuel s : Nat) → s ≤ m → s ≤ n → (m - s ≤ fuel ∨ n - s ≤ fuel) →
    (A : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩) → IsReducedAt s A → MatrixNormalForm A
  | fuel, s, hsM, hsN, hFuel, A, hRed =>
    match findPivot s A with
    | PSum.inr hZero =>
      { r := s, hrM := hsM, hrN := hsN
        P := isoRefl (C := FinVect p) ⟨m⟩, Q := isoRefl (C := FinVect p) ⟨n⟩
        fac := by
          change 𝟙 (⟨m⟩ : FinVect p) ≫ canonProj m n s ≫ 𝟙 (⟨n⟩ : FinVect p) = A
          rw [IsLeftUnital.id_comp, IsRightUnital.comp_id]
          funext i j
          by_cases hij : i.val < s ∨ j.val < s
          · exact (hRed i j hij).symm
          · have hnot : ¬ (i.val = j.val ∧ i.val < s) := by omega
            simp [canonProj, hnot, hZero i j (by omega) (by omega)] }
    | PSum.inl ⟨(i₀, j₀), hi₀, hj₀, hnz⟩ =>
      have hsm : s < m := Nat.lt_of_le_of_lt hi₀ i₀.isLt
      have hsn : s < n := Nat.lt_of_le_of_lt hj₀ j₀.isLt
      match fuel with
      | 0 => by exfalso; rcases hFuel with h | h <;> omega
      | fuel' + 1 =>
        match movePivot hsm hsn A hRed i₀ j₀ hi₀ hj₀ hnz with
        | ⟨(P₁, Q₁, B₁), hB₁, hRed₁, hPiv₁⟩ =>
          match clearColAux hsm hsn m (Nat.le_refl m) B₁ hRed₁ hPiv₁ with
          | ⟨(P₂, B₂), hB₂, hRed₂, hPiv₂, hClr₂⟩ =>
            match clearRowAux hsm hsn n (Nat.le_refl n) B₂ hRed₂ hPiv₂
                (fun i hsi => hClr₂ i hsi i.isLt) with
            | ⟨(Q₂, B₃), hB₃, hRed₃, hPiv₃, hCol₃, hRow₃⟩ =>
              have hRed' := isReducedAt_succ hsm hsn B₃ hRed₃ hPiv₃ hCol₃ (fun j hsj => hRow₃ j hsj j.isLt)
              have hFuel' : m - (s + 1) ≤ fuel' ∨ n - (s + 1) ≤ fuel' :=
                match hFuel with | Or.inl h => Or.inl (by omega) | Or.inr h => Or.inr (by omega)
              let recRes := computeNormalFormAux fuel' (s + 1) hsm hsn hFuel' B₃ hRed'
              let Pstep := isoComp P₂ P₁; let Qstep := isoComp Q₁ Q₂
              have hStepEq : Pstep.hom ≫ A ≫ Qstep.hom = B₃ := by
                change (P₂.hom ≫ P₁.hom) ≫ A ≫ (Q₁.hom ≫ Q₂.hom) = B₃
                rw [IsAssociative.assoc P₂.hom, ← IsAssociative.assoc A Q₁.hom Q₂.hom,
                    ← IsAssociative.assoc P₁.hom (A ≫ Q₁.hom) Q₂.hom,
                    ← IsAssociative.assoc P₂.hom (P₁.hom ≫ A ≫ Q₁.hom) Q₂.hom, hB₁, hB₂, hB₃]
              { r := recRes.r, hrM := recRes.hrM, hrN := recRes.hrN
                P := isoComp (isoSymm Pstep) recRes.P, Q := isoComp recRes.Q (isoSymm Qstep)
                fac := by
                  change (Pstep.inv ≫ recRes.P.hom) ≫ canonProj m n recRes.r ≫ (recRes.Q.hom ≫ Qstep.inv) = A
                  have h1 : (Pstep.inv ≫ recRes.P.hom) ≫ canonProj m n recRes.r ≫ (recRes.Q.hom ≫ Qstep.inv) =
                      Pstep.inv ≫ (recRes.P.hom ≫ canonProj m n recRes.r ≫ recRes.Q.hom) ≫ Qstep.inv := by
                    simp only [IsAssociative.assoc]
                  rw [h1, recRes.fac, ← hStepEq]
                  calc
                    Pstep.inv ≫ (Pstep.hom ≫ A ≫ Qstep.hom) ≫ Qstep.inv
                      = (Pstep.inv ≫ Pstep.hom) ≫ A ≫ (Qstep.hom ≫ Qstep.inv) := by simp only [IsAssociative.assoc]
                    _ = A := by rw [Pstep.inv_hom_id, Qstep.hom_inv_id, IsLeftUnital.id_comp, IsRightUnital.comp_id] }

/-- Computes exact normal form `P.hom ≫ D_r ≫ Q.hom = A` for any `m × n` matrix over `ZMod p`. -/
def computeNormalForm {m n : Nat} (A : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩) : MatrixNormalForm A :=
  computeNormalFormAux m 0 (Nat.zero_le m) (Nat.zero_le n) (Or.inl (Nat.le_refl m)) A
    (fun _ _ h => by rcases h with h | h <;> exact nomatch h)

end Exact.Model.FinVect
