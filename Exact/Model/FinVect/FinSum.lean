import Exact.Model.ZModField

/-!
# Exact.Model.FinVect.FinSum (Finite Sums over `ZMod p`)

Computable finite summation `finSum : (Fin n → ZMod p) → ZMod p` with algebraic linearity,
exchange of summation (`finSum_comm`), and Kronecker delta collapse (`finSum_single`).
-/

namespace Exact.Model.FinVect

open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

/-- Recursive finite sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → ZMod p) → ZMod p
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_congr {n : Nat} {f g : Fin n → ZMod p} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero {n : Nat} : finSum (p := p) (fun _ : Fin n => (0 : ZMod p)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, CommRing.add_zero]

theorem finSum_eq_zero {n : Nat} (f : Fin n → ZMod p) (h : ∀ i, f i = 0) : finSum f = 0 := by
  rw [finSum_congr h]; exact finSum_zero

theorem finSum_add {n : Nat} (f g : Fin n → ZMod p) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => exact (CommRing.add_zero 0).symm
  | succ n ih =>
    simp only [finSum, ih]
    rw [CommRing.add_assoc, ← CommRing.add_assoc (finSum (fun i => g i.castSucc)),
        CommRing.add_comm (finSum (fun i => g i.castSucc)) (f (Fin.last n)),
        CommRing.add_assoc, CommRing.add_assoc]

theorem finSum_mul_left {n : Nat} (c : ZMod p) (f : Fin n → ZMod p) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => exact (CommRing.mul_zero c).symm
  | succ n ih => simp only [finSum, ih, CommRing.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → ZMod p) (c : ZMod p) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => exact (CommRing.zero_mul c).symm
  | succ n ih => simp only [finSum, ih, CommRing.right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → ZMod p) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih => simp only [finSum, ih, finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → ZMod p)
    (h : ∀ i, i ≠ k → f i = 0) : finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last n
    · subst hk
      have hz : finSum (fun i : Fin n => f i.castSucc) = 0 := by
        rw [finSum_congr (fun i => h i.castSucc (fun hEq => Nat.ne_of_lt i.isLt (congrArg Fin.val hEq)))]
        exact finSum_zero
      rw [hz, CommRing.zero_add]
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun heq => hk (Fin.ext heq))
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk' : k'.castSucc = k := Fin.ext rfl
      have hlast : f (Fin.last n) = 0 := h (Fin.last n) (Ne.symm hk)
      rw [hlast, CommRing.add_zero]
      have hsub : finSum (fun i : Fin n => f i.castSucc) = f k'.castSucc :=
        ih k' (fun i => f i.castSucc) (fun i hi => h i.castSucc (fun heq => hi (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq))))
      rw [hsub, hk']

end Exact.Model.FinVect
