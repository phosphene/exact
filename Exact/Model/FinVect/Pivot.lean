import Exact.Model.FinVect.Matrix

/-!
# Exact.Model.FinVect.Pivot (Partial Normal Form Invariant & Constructive Pivot Search)

Defines `IsReducedAt s A` and a constructive, `Classical`-free search `findPivot s A`
returning either a nonzero entry `(i, j)` with `s ≤ i, j` or a proof that the trailing block is zero.
-/

namespace Exact.Model.FinVect

open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

/-- Partial rank normal form invariant: rows `< s` and columns `< s` match `D_s`. -/
def IsReducedAt {m n : Nat} (s : Nat) (A : Mat p m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (i.val < s ∨ j.val < s) →
    A i j = if i.val = j.val ∧ i.val < s then 1 else 0

/-- Constructive search for a nonzero entry in row `i` at columns `s ≤ j < k`. -/
def findPivotCol {m n : Nat} (s : Nat) (A : Mat p m n) (i : Fin m) :
    (k : Nat) → k ≤ n →
    PSum { j : Fin n // s ≤ j.val ∧ A i j ≠ 0 } (∀ j : Fin n, s ≤ j.val → j.val < k → A i j = 0)
  | 0, _ => PSum.inr (fun _ _ hj => nomatch hj)
  | k + 1, hk =>
    if hsk : s ≤ k then
      let j : Fin n := ⟨k, hk⟩
      if hz : A i j = 0 then
        match findPivotCol s A i k (Nat.le_of_lt hk) with
        | PSum.inl res => PSum.inl res
        | PSum.inr hprev =>
          PSum.inr (fun j' hs' hj' => by
            by_cases heq : j'.val = k
            · have : j' = j := Fin.ext heq; subst this; exact hz
            · exact hprev j' hs' (by omega))
      else
        PSum.inl ⟨j, hsk, hz⟩
    else
      PSum.inr (fun _ hs' hj' => by omega)

/-- Constructive search for a nonzero entry in rows `s ≤ i < r` and columns `s ≤ j < n`. -/
def findPivotRow {m n : Nat} (s : Nat) (A : Mat p m n) :
    (r : Nat) → r ≤ m →
    PSum { ij : Fin m × Fin n // s ≤ ij.1.val ∧ s ≤ ij.2.val ∧ A ij.1 ij.2 ≠ 0 }
         (∀ (i : Fin m) (j : Fin n), s ≤ i.val → i.val < r → s ≤ j.val → A i j = 0)
  | 0, _ => PSum.inr (fun _ _ _ hi _ => nomatch hi)
  | r + 1, hr =>
    if hsr : s ≤ r then
      let i : Fin m := ⟨r, hr⟩
      match findPivotCol s A i n (Nat.le_refl n) with
      | PSum.inl ⟨j, hj, hnz⟩ => PSum.inl ⟨(i, j), hsr, hj, hnz⟩
      | PSum.inr hrow =>
        match findPivotRow s A r (Nat.le_of_lt hr) with
        | PSum.inl res => PSum.inl res
        | PSum.inr hprev =>
          PSum.inr (fun i' j' hsi hi' hsj => by
            by_cases heq : i'.val = r
            · have : i' = i := Fin.ext heq; subst this; exact hrow j' hsj j'.isLt
            · exact hprev i' j' hsi (by omega) hsj)
    else
      PSum.inr (fun _ _ hsi hi' _ => by omega)

/-- Full constructive pivot search on trailing submatrix `(i ≥ s, j ≥ s)`. -/
def findPivot {m n : Nat} (s : Nat) (A : Mat p m n) :
    PSum { ij : Fin m × Fin n // s ≤ ij.1.val ∧ s ≤ ij.2.val ∧ A ij.1 ij.2 ≠ 0 }
         (∀ (i : Fin m) (j : Fin n), s ≤ i.val → s ≤ j.val → A i j = 0) :=
  match findPivotRow s A m (Nat.le_refl m) with
  | PSum.inl res => PSum.inl res
  | PSum.inr hzero => PSum.inr (fun i j hsi hsj => hzero i j hsi i.isLt hsj)

end Exact.Model.FinVect
