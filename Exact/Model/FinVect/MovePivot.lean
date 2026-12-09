import Exact.Model.FinVect.ElemOps
import Exact.Model.FinVect.Pivot

/-!
# Exact.Model.FinVect.MovePivot (Moving & Scaling a Nonzero Pivot to `(s, s)`)

Moves a nonzero pivot `(i₀, j₀)` (`s ≤ i₀, j₀`) to `(s, s)` via row/column swaps and scales
it to `1`, preserving `IsReducedAt s`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.IsPrimeMod p]

private theorem swap_ge_val {n s : Nat} (a b i : Fin n) (ha : s ≤ a.val) (hb : s ≤ b.val)
    (hi : s ≤ i.val) : s ≤ (swapFun a b i).val := by
  dsimp [swapFun]
  split
  · exact hb
  · split
    · exact ha
    · exact hi

/-- Moves pivot `(i₀, j₀)` (`s ≤ i₀, j₀`) to `(s, s)` and scales it to `1`, preserving `IsReducedAt s`. -/
def movePivot {m n s : Nat} (hsM : s < m) (hsN : s < n)
    (A : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩) (hRed : IsReducedAt s A)
    (i₀ : Fin m) (j₀ : Fin n) (hi₀ : s ≤ i₀.val) (hj₀ : s ≤ j₀.val) (hnz : A i₀ j₀ ≠ 0) :
    { res : Iso (FinVect p) ⟨m⟩ ⟨m⟩ × Iso (FinVect p) ⟨n⟩ ⟨n⟩ × ((⟨m⟩ : FinVect p) ⟶ ⟨n⟩) //
      res.1.hom ≫ A ≫ res.2.1.hom = res.2.2 ∧ IsReducedAt s res.2.2 ∧
      res.2.2 ⟨s, hsM⟩ ⟨s, hsN⟩ = 1 } := by
  let sM : Fin m := ⟨s, hsM⟩; let sN : Fin n := ⟨s, hsN⟩
  let P₁ := swapIso (p := p) sM i₀
  let Q₁ := swapIso (p := p) sN j₀
  have hInvNe : ZMod.IsPrimeMod.inv (A i₀ j₀) ≠ 0 := fun h0 =>
    CommRing.one_ne_zero (by
      have := ZMod.IsPrimeMod.mul_inv (A i₀ j₀) hnz
      rw [h0, CommRing.mul_zero] at this; exact this.symm)
  let P₂ := scaleIso (p := p) sM (ZMod.IsPrimeMod.inv (A i₀ j₀)) hInvNe
  let P := isoComp P₂ P₁
  let B : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩ := P.hom ≫ A ≫ Q₁.hom
  have hB : ∀ i j, B i j = (if i = sM then ZMod.IsPrimeMod.inv (A i₀ j₀) else 1) *
      A (swapFun sM i₀ i) (swapFun sN j₀ j) := by
    intro i j
    have hAssoc : (P₂.hom ≫ P₁.hom) ≫ (A ≫ Q₁.hom) = P₂.hom ≫ (P₁.hom ≫ (A ≫ Q₁.hom)) :=
      IsAssociative.assoc P₂.hom P₁.hom (A ≫ Q₁.hom)
    change ((P₂.hom ≫ P₁.hom) ≫ (A ≫ Q₁.hom)) i j = _
    rw [congrFun (congrFun hAssoc i) j]
    change (matMul (p := p) (scaleMat sM _) (matMul (p := p) (swapMat sM i₀)
      (matMul (p := p) A (swapMat sN j₀)))) i j = _
    rw [scaleMat_mul_left, swapMat_mul_left, swapMat_mul_right]
  have hSwapM : ∀ i : Fin m, i.val < s → swapFun sM i₀ i = i := fun i hi => by
    have h1 : i ≠ sM := fun h => by have := congrArg Fin.val h; dsimp [sM] at this; omega
    have h2 : i ≠ i₀ := fun h => by have := congrArg Fin.val h; omega
    simp [swapFun, h1, h2]
  have hSwapN : ∀ j : Fin n, j.val < s → swapFun sN j₀ j = j := fun j hj => by
    have h1 : j ≠ sN := fun h => by have := congrArg Fin.val h; dsimp [sN] at this; omega
    have h2 : j ≠ j₀ := fun h => by have := congrArg Fin.val h; omega
    simp [swapFun, h1, h2]
  refine ⟨(P, Q₁, B), rfl, ?_, ?_⟩
  · intro i j hij
    change B i j = _
    rw [hB]
    rcases hij with hi | hj
    · have his : i ≠ sM := fun h => by have := congrArg Fin.val h; dsimp [sM] at this; omega
      simp only [his, ite_false, CommRing.one_mul, hSwapM i hi]
      by_cases hj' : j.val < s
      · rw [hSwapN j hj']; exact hRed i j (Or.inl hi)
      · have hge := swap_ge_val sN j₀ j (Nat.le_refl s) hj₀ (by omega)
        have hne1 : i.val ≠ (swapFun sN j₀ j).val := by omega
        have hne2 : i.val ≠ j.val := by omega
        rw [hRed i (swapFun sN j₀ j) (Or.inl hi)]; simp [hne1, hne2]
    · rw [hSwapN j hj]
      by_cases hi' : i.val < s
      · have his : i ≠ sM := fun h => by have := congrArg Fin.val h; dsimp [sM] at this; omega
        simp only [his, ite_false, CommRing.one_mul, hSwapM i hi']; exact hRed i j (Or.inr hj)
      · have hge := swap_ge_val sM i₀ i (Nat.le_refl s) hi₀ (by omega)
        have hne1 : (swapFun sM i₀ i).val ≠ j.val := by omega
        have hne2 : i.val ≠ j.val := by omega
        rw [hRed (swapFun sM i₀ i) j (Or.inr hj)]
        simp [hne1, hne2, CommRing.mul_zero]
  · change B sM sN = 1
    rw [hB]; simp [swapFun, ZMod.inv_mul (A i₀ j₀) hnz]

end Exact.Model.FinVect
