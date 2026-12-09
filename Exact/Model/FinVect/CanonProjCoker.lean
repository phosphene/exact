import Exact.Model.FinVect.CanonProj

/-!
# Exact.Model.FinVect.CanonProjCoker (Cokernel Universal Property of `canonProj`)

Constructs the computable cokernel `canonProj_isCokernel` for `canonProj m n r`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

/-- Computable universal cokernel for `canonProj m n r`. -/
def canonProj_isCokernel {m n r : Nat} (hm : r ≤ m) (hn : r ≤ n) :
    IsCokernel (C := FinVect p) (X := ⟨m⟩) (Y := ⟨n⟩) (Q := ⟨n - r⟩)
      (canonProj m n r) (canonCokerHom n r) where
  zero_comp := funext fun i => funext fun a => by
    change finSum (fun j : Fin n => canonProj m n r i j * canonCokerHom n r j a) = 0
    exact finSum_eq_zero _ fun j => by
      by_cases h : a.val + r = j.val
      · have hnot : ¬ (i.val = j.val ∧ i.val < r) := by omega
        simp [canonProj, hnot, CommRing.zero_mul]
      · simp [canonCokerHom, h, CommRing.mul_zero]
  desc {Z} w _ := fun a k => w ⟨a.val + r, Nat.add_lt_of_lt_sub a.isLt⟩ k
  desc_comm {Z} w hw := funext fun j => funext fun k => by
    change finSum (fun a : Fin (n - r) =>
      canonCokerHom n r j a * w ⟨a.val + r, Nat.add_lt_of_lt_sub a.isLt⟩ k) = w j k
    have hjN : j.val < n := j.isLt
    by_cases hj : j.val < r
    · have hzero : w j k = 0 := by
        let j' : Fin m := ⟨j.val, Nat.lt_of_lt_of_le hj hm⟩
        have h0 := congrFun (congrFun hw j') k
        change finSum (fun l : Fin n => canonProj m n r j' l * w l k) = 0 at h0
        rw [finSum_single j _ (fun l hl => by
          have hne : j'.val ≠ l.val := fun h => hl (Fin.ext h.symm)
          simp [canonProj, hne, CommRing.zero_mul])] at h0
        simpa [canonProj, j', hj, CommRing.one_mul] using h0
      rw [finSum_eq_zero _ (fun a => by
        have hne : a.val + r ≠ j.val := by omega
        simp [canonCokerHom, hne, CommRing.zero_mul]), hzero]
    · let a₀ : Fin (n - r) := ⟨j.val - r, by omega⟩
      have ha₀ : a₀.val + r = j.val := by dsimp [a₀]; omega
      rw [finSum_single a₀ _ (fun a ha => by
        have hne : a.val + r ≠ j.val := fun h => ha (Fin.ext (by omega))
        simp [canonCokerHom, hne, CommRing.zero_mul])]
      simp [canonCokerHom, ha₀, CommRing.one_mul]
  uniq {Z} w _ d hd := funext fun a => funext fun k => by
    let j : Fin n := ⟨a.val + r, Nat.add_lt_of_lt_sub a.isLt⟩
    have hj := congrFun (congrFun hd j) k
    change finSum (fun b : Fin (n - r) => canonCokerHom n r j b * d b k) = w j k at hj
    rw [finSum_single a _ (fun b hb => by
      have hne : b.val + r ≠ j.val := fun h => hb (Fin.ext (by dsimp [j] at h; omega))
      simp [canonCokerHom, hne, CommRing.zero_mul])] at hj
    simpa [canonCokerHom, j, CommRing.one_mul] using hj

end Exact.Model.FinVect
