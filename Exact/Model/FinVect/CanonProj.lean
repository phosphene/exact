import Exact.Homological.Kernel
import Exact.Model.FinVect.Preadditive

/-!
# Exact.Model.FinVect.CanonProj (Canonical Rank-r Projections & Kernel Universal Property)

Defines `canonProj m n r`, `canonKerHom m r`, `canonCokerHom n r`, and constructs
the computable kernel `canonProj_isKernel`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

/-- Canonical rank-`r` projection matrix `D_r : m ⟶ n`. -/
def canonProj (m n r : Nat) : Mat p m n :=
  fun i j => if i.val = j.val ∧ i.val < r then 1 else 0

/-- Canonical kernel inclusion `(m - r) ⟶ m` sending `a ↦ a + r`. -/
def canonKerHom (m r : Nat) : Mat p (m - r) m :=
  fun a i => if a.val + r = i.val then 1 else 0

/-- Canonical cokernel projection `n ⟶ (n - r)` sending `j ↦ j - r` for `j ≥ r`. -/
def canonCokerHom (n r : Nat) : Mat p n (n - r) :=
  fun j a => if a.val + r = j.val then 1 else 0

/-- Computable universal kernel for `canonProj m n r`. -/
def canonProj_isKernel {m n r : Nat} (hm : r ≤ m) (hn : r ≤ n) :
    IsKernel (C := FinVect p) (K := ⟨m - r⟩) (X := ⟨m⟩) (Y := ⟨n⟩)
      (canonKerHom m r) (canonProj m n r) where
  comp_zero := funext fun a => funext fun j => by
    change finSum (fun i : Fin m => canonKerHom m r a i * canonProj m n r i j) = 0
    exact finSum_eq_zero _ fun i => by
      by_cases h : a.val + r = i.val
      · have hnot : ¬ (i.val < r) := by omega
        simp [canonProj, hnot, CommRing.mul_zero]
      · simp [canonKerHom, h, CommRing.zero_mul]
  lift {W} w _ := fun i a => w i ⟨a.val + r, Nat.add_lt_of_lt_sub a.isLt⟩
  lift_comm {W} w hw := funext fun i => funext fun j => by
    change finSum (fun a : Fin (m - r) =>
      w i ⟨a.val + r, Nat.add_lt_of_lt_sub a.isLt⟩ * canonKerHom m r a j) = w i j
    have hjM : j.val < m := j.isLt
    by_cases hj : j.val < r
    · have hzero : w i j = 0 := by
        let j' : Fin n := ⟨j.val, Nat.lt_of_lt_of_le hj hn⟩
        have h0 := congrFun (congrFun hw i) j'
        change finSum (fun k : Fin m => w i k * canonProj m n r k j') = 0 at h0
        rw [finSum_single j _ (fun k hk => by
          have hne : k.val ≠ j'.val := fun h => hk (Fin.ext h)
          simp [canonProj, hne, CommRing.mul_zero])] at h0
        simpa [canonProj, j', hj, CommRing.mul_one] using h0
      rw [finSum_eq_zero _ (fun a => by
        have hne : a.val + r ≠ j.val := by omega
        simp [canonKerHom, hne, CommRing.mul_zero]), hzero]
    · let a₀ : Fin (m - r) := ⟨j.val - r, by omega⟩
      have ha₀ : a₀.val + r = j.val := by dsimp [a₀]; omega
      rw [finSum_single a₀ _ (fun a ha => by
        have hne : a.val + r ≠ j.val := fun h => ha (Fin.ext (by omega))
        simp [canonKerHom, hne, CommRing.mul_zero])]
      simp [canonKerHom, ha₀, CommRing.mul_one]
  uniq {W} w _ l hl := funext fun i => funext fun a => by
    let j : Fin m := ⟨a.val + r, Nat.add_lt_of_lt_sub a.isLt⟩
    have hj := congrFun (congrFun hl i) j
    change finSum (fun b : Fin (m - r) => l i b * canonKerHom m r b j) = w i j at hj
    rw [finSum_single a _ (fun b hb => by
      have hne : b.val + r ≠ j.val := fun h => hb (Fin.ext (by dsimp [j] at h; omega))
      simp [canonKerHom, hne, CommRing.mul_zero])] at hj
    simpa [canonKerHom, j, CommRing.mul_one] using hj

end Exact.Model.FinVect
