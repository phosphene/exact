import Exact.Model.FinVect.CanonProj
import Exact.Model.FinVect.CanonProjCoker

/-!
# Exact.Model.FinVect.CanonProjMono (Normality of Canonical Monics)

Proves `canonProj_eq_m_of_mono` and `canonProj_normal_mono`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

theorem canonProj_eq_m_of_mono {m n r : Nat} (hm : r ≤ m)
    [hMono : IsMono (C := FinVect p) (X := ⟨m⟩) (Y := ⟨n⟩) (canonProj m n r)] : r = m := by
  by_cases hEqRM : r = m
  · exact hEqRM
  · exfalso
    have hlt : r < m := Nat.lt_of_le_of_ne hm hEqRM
    let e : (⟨1⟩ : FinVect p) ⟶ ⟨m⟩ := fun _ j => if j.val = r then 1 else 0
    have hez : e ≫ canonProj m n r = (0 : (⟨1⟩ : FinVect p) ⟶ ⟨m⟩) ≫ canonProj m n r := by
      funext _ k
      change finSum (p := p) (fun j : Fin m => (if j.val = r then (1 : ZMod p) else 0) * canonProj m n r j k) =
        finSum (p := p) (fun j : Fin m => (0 : ZMod p) * canonProj m n r j k)
      rw [finSum_eq_zero (p := p) _ (fun j => by
        by_cases hj : j.val = r
        · have hnot : ¬ (j.val < r) := by omega
          simp [canonProj, hnot, CommRing.mul_zero]
        · simp [hj, CommRing.zero_mul]),
        finSum_eq_zero (p := p) _ (fun _ => CommRing.zero_mul _)]
    have hEq := hMono.cancel_left e 0 hez
    have h10 := congrFun (congrFun hEq ⟨0, Nat.zero_lt_one⟩) ⟨r, hlt⟩
    change (if r = r then (1 : ZMod p) else 0) = 0 at h10
    simp only [ite_true] at h10
    exact CommRing.one_ne_zero h10

/-- `canonProj m n m` (`m ≤ n`) is a kernel of `canonCokerHom n m`. -/
def canonProj_normal_mono {m n : Nat} (hn : m ≤ n) :
    IsKernel (C := FinVect p) (K := ⟨m⟩) (X := ⟨n⟩) (Y := ⟨n - m⟩)
      (canonProj m n m) (canonCokerHom n m) where
  comp_zero := (canonProj_isCokernel (p := p) (Nat.le_refl m) hn).zero_comp
  lift {W} w _ := fun i a => w i ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩
  lift_comm {W} w hw := funext fun i => funext fun j => by
    change finSum (fun a : Fin m =>
      w i ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩ * canonProj m n m a j) = w i j
    have hjN : j.val < n := j.isLt
    by_cases hj : j.val < m
    · let a₀ : Fin m := ⟨j.val, hj⟩
      rw [finSum_single a₀ _ (fun a ha => by
        have hne : a.val ≠ j.val := fun h => ha (Fin.ext h)
        simp [canonProj, hne, CommRing.mul_zero])]
      simp [canonProj, a₀, hj, CommRing.mul_one]
    · have hzero : w i j = 0 := by
        let b : Fin (n - m) := ⟨j.val - m, by omega⟩
        have hb : b.val + m = j.val := by dsimp [b]; omega
        have h0 := congrFun (congrFun hw i) b
        change finSum (fun l : Fin n => w i l * canonCokerHom n m l b) = 0 at h0
        rw [finSum_single j _ (fun l hl => by
          have hne : b.val + m ≠ l.val := fun h => hl (Fin.ext (by omega))
          simp [canonCokerHom, hne, CommRing.mul_zero])] at h0
        simpa [canonCokerHom, hb, CommRing.mul_one] using h0
      rw [finSum_eq_zero (p := p) _ (fun a => by
        have hne : a.val ≠ j.val := by omega
        simp [canonProj, hne, CommRing.mul_zero]), hzero]
  uniq {W} w _ l hl := funext fun i => funext fun a => by
    let j : Fin n := ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩
    have hj := congrFun (congrFun hl i) j
    change finSum (fun b : Fin m => l i b * canonProj m n m b j) = w i j at hj
    rw [finSum_single a _ (fun b hb => by
      have hne : b.val ≠ j.val := fun h => hb (Fin.ext h)
      simp [canonProj, hne, CommRing.mul_zero])] at hj
    simpa [canonProj, j, a.isLt, CommRing.mul_one] using hj

end Exact.Model.FinVect
