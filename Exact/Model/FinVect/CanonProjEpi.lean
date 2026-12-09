import Exact.Model.FinVect.CanonProj
import Exact.Model.FinVect.CanonProjCoker

/-!
# Exact.Model.FinVect.CanonProjEpi (Normality of Canonical Epics)

Proves `canonProj_eq_n_of_epi` and `canonProj_normal_epi`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

theorem canonProj_eq_n_of_epi {m n r : Nat} (hn : r ≤ n)
    [hEpi : IsEpi (C := FinVect p) (X := ⟨m⟩) (Y := ⟨n⟩) (canonProj m n r)] : r = n := by
  by_cases hEqRN : r = n
  · exact hEqRN
  · exfalso
    have hlt : r < n := Nat.lt_of_le_of_ne hn hEqRN
    let e : (⟨n⟩ : FinVect p) ⟶ ⟨1⟩ := fun j _ => if j.val = r then 1 else 0
    have hez : canonProj m n r ≫ e = canonProj m n r ≫ (0 : (⟨n⟩ : FinVect p) ⟶ ⟨1⟩) := by
      funext i _
      change finSum (p := p) (fun j : Fin n => canonProj m n r i j * (if j.val = r then (1 : ZMod p) else 0)) =
        finSum (p := p) (fun j : Fin n => canonProj m n r i j * (0 : ZMod p))
      rw [finSum_eq_zero (p := p) _ (fun j => by
        by_cases hj : j.val = r
        · have hnot : ¬ (i.val = j.val ∧ i.val < r) := by omega
          simp [canonProj, hnot, CommRing.zero_mul]
        · simp [hj, CommRing.mul_zero]),
        finSum_eq_zero (p := p) _ (fun _ => CommRing.mul_zero _)]
    have hEq := hEpi.cancel_right e 0 hez
    have h10 := congrFun (congrFun hEq ⟨r, hlt⟩) ⟨0, Nat.zero_lt_one⟩
    change (if r = r then (1 : ZMod p) else 0) = 0 at h10
    simp only [ite_true] at h10
    exact CommRing.one_ne_zero h10

/-- `canonProj m n n` (`n ≤ m`) is a cokernel of `canonKerHom m n`. -/
def canonProj_normal_epi {m n : Nat} (hm : n ≤ m) :
    IsCokernel (C := FinVect p) (X := ⟨m - n⟩) (Y := ⟨m⟩) (Q := ⟨n⟩)
      (canonKerHom m n) (canonProj m n n) where
  zero_comp := (canonProj_isKernel (p := p) hm (Nat.le_refl n)).comp_zero
  desc {Z} w _ := fun a k => w ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩ k
  desc_comm {Z} w hw := funext fun i => funext fun k => by
    change finSum (fun a : Fin n =>
      canonProj m n n i a * w ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩ k) = w i k
    have hiM : i.val < m := i.isLt
    by_cases hi : i.val < n
    · let a₀ : Fin n := ⟨i.val, hi⟩
      rw [finSum_single a₀ _ (fun a ha => by
        have hne : i.val ≠ a.val := fun h => ha (Fin.ext h.symm)
        simp [canonProj, hne, CommRing.zero_mul])]
      simp [canonProj, a₀, hi, CommRing.one_mul]
    · have hzero : w i k = 0 := by
        let b : Fin (m - n) := ⟨i.val - n, by omega⟩
        have hb : b.val + n = i.val := by dsimp [b]; omega
        have h0 := congrFun (congrFun hw b) k
        change finSum (fun l : Fin m => canonKerHom m n b l * w l k) = 0 at h0
        rw [finSum_single i _ (fun l hl => by
          have hne : b.val + n ≠ l.val := fun h => hl (Fin.ext (by omega))
          simp [canonKerHom, hne, CommRing.zero_mul])] at h0
        simpa [canonKerHom, hb, CommRing.one_mul] using h0
      rw [finSum_eq_zero (p := p) _ (fun a => by
        have hne : i.val ≠ a.val := by omega
        simp [canonProj, hne, CommRing.zero_mul]), hzero]
  uniq {Z} w _ d hd := funext fun a => funext fun k => by
    let i : Fin m := ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩
    have hi := congrFun (congrFun hd i) k
    change finSum (fun b : Fin n => canonProj m n n i b * d b k) = w i k at hi
    rw [finSum_single a _ (fun b hb => by
      have hne : i.val ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [canonProj, hne, CommRing.zero_mul])] at hi
    simpa [canonProj, i, a.isLt, CommRing.one_mul] using hi

end Exact.Model.FinVect
