import Exact.Model.FinVect.Matrix
import Exact.Model.FinVect.IsoTransport

/-!
# Exact.Model.FinVect.ElemOpsAdd (Elementary Shear / Row-Addition Isomorphisms in `FinVect p`)

Computable elementary shear matrix `addRowMat dst src c` (`dst ≠ src`) packaged as an
`Iso (FinVect p) ⟨n⟩ ⟨n⟩` with left (row) and right (column) action lemmas.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

/-- Elementary shear matrix `I + c · E_{dst, src}` (`dst ≠ src`). -/
def addRowMat {n : Nat} (dst src : Fin n) (c : ZMod p) : Mat p n n :=
  fun i j => if i = j then 1 else if i = dst ∧ j = src then c else 0

theorem finSum_two {n : Nat} (a b : Fin n) (hab : a ≠ b) (f : Fin n → ZMod p)
    (h : ∀ k, k ≠ a → k ≠ b → f k = 0) : finSum f = f a + f b := by
  let g₁ : Fin n → ZMod p := fun k => if k = a then f a else 0
  let g₂ : Fin n → ZMod p := fun k => if k = b then f b else 0
  have hfg : ∀ k, f k = g₁ k + g₂ k := fun k => by
    by_cases hka : k = a
    · subst hka; simp [g₁, g₂, hab, CommRing.add_zero]
    · by_cases hkb : k = b
      · subst hkb; simp [g₁, g₂, hka, CommRing.zero_add]
      · simp [g₁, g₂, hka, hkb, h k hka hkb, CommRing.add_zero]
  rw [finSum_congr hfg, finSum_add,
      finSum_single a g₁ (fun k hk => by simp [g₁, hk]),
      finSum_single b g₂ (fun k hk => by simp [g₂, hk])]
  simp [g₁, g₂]

theorem addRowMat_mul_left {m n : Nat} (dst src : Fin m) (hne : dst ≠ src) (c : ZMod p)
    (A : Mat p m n) (i : Fin m) (j : Fin n) :
    (matMul (p := p) (addRowMat dst src c) A) i j =
      if i = dst then A dst j + c * A src j else A i j := by
  change finSum (fun k : Fin m => addRowMat dst src c i k * A k j) = _
  by_cases hi : i = dst
  · rw [hi, finSum_two dst src hne _ (fun k h1 h2 => by
      simp [addRowMat, Ne.symm h1, h2, CommRing.zero_mul])]
    simp [addRowMat, hne, CommRing.one_mul]
  · rw [finSum_single i _ (fun k hk => by simp [addRowMat, Ne.symm hk, hi, CommRing.zero_mul])]
    simp [addRowMat, hi, CommRing.one_mul]

theorem addRowMat_mul_right {m n : Nat} (A : Mat p m n) (dst src : Fin n) (hne : dst ≠ src)
    (c : ZMod p) (i : Fin m) (j : Fin n) :
    (matMul (p := p) A (addRowMat dst src c)) i j =
      if j = src then A i src + A i dst * c else A i j := by
  change finSum (fun k : Fin n => A i k * addRowMat dst src c k j) = _
  by_cases hj : j = src
  · rw [hj, finSum_two src dst (Ne.symm hne) _ (fun k h1 h2 => by
      simp [addRowMat, h1, h2, CommRing.mul_zero])]
    simp [addRowMat, hne, CommRing.mul_one]
  · rw [finSum_single j _ (fun k hk => by simp [addRowMat, hk, hj, CommRing.mul_zero])]
    simp [addRowMat, hj, CommRing.mul_one]

private theorem addRowMat_cancel {n : Nat} (dst src : Fin n) (hne : dst ≠ src)
    {c d : ZMod p} (hcd : d + c = 0) :
    matMul (p := p) (addRowMat dst src c) (addRowMat dst src d) = matId n :=
  funext fun i => funext fun j => by
    rw [addRowMat_mul_left dst src hne c]
    by_cases hi : i = dst
    · rw [hi]
      by_cases hj : j = src
      · rw [hj]; simp [addRowMat, matId, hne, CommRing.mul_one, hcd]
      · by_cases hdj : dst = j
        · rw [hdj]; simp [addRowMat, matId, Ne.symm hj, CommRing.mul_zero, CommRing.add_zero]
        · simp [addRowMat, matId, hdj, hj, Ne.symm hj, CommRing.mul_zero, CommRing.add_zero]
    · simp [addRowMat, matId, hi]

/-- Elementary shear isomorphism with inverse `addRowMat dst src (-c)`. -/
def addRowIso {n : Nat} (dst src : Fin n) (hne : dst ≠ src) (c : ZMod p) :
    Iso (FinVect p) ⟨n⟩ ⟨n⟩ :=
  ⟨addRowMat dst src c, addRowMat dst src (-c),
    addRowMat_cancel dst src hne (CommRing.add_left_neg c),
    addRowMat_cancel dst src hne (CommRing.add_right_neg c)⟩

end Exact.Model.FinVect
