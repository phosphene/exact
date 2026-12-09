import Exact.Model.FinVect.Matrix
import Exact.Model.FinVect.IsoTransport

/-!
# Exact.Model.FinVect.ElemOps (Elementary Swap & Scale Isomorphisms in `FinVect p`)

Computable elementary row/column swap and scaling matrices packaged as `Iso (FinVect p) ⟨n⟩ ⟨n⟩`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.IsPrimeMod p]

def swapFun {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem swapFun_invol {n : Nat} (a b i : Fin n) : swapFun a b (swapFun a b i) = i := by
  dsimp [swapFun]
  by_cases h1 : i = a
  · rw [h1]; by_cases h2 : b = a <;> simp [h2]
  · by_cases h2 : i = b
    · rw [h2]; simp
    · simp [h1, h2]

def swapMat {n : Nat} (a b : Fin n) : Mat p n n :=
  fun i j => if swapFun a b i = j then 1 else 0

theorem swapMat_mul_left {m n : Nat} (a b : Fin m) (A : Mat p m n) (i : Fin m) (j : Fin n) :
    (matMul (p := p) (swapMat a b) A) i j = A (swapFun a b i) j := by
  change finSum (fun k : Fin m => swapMat a b i k * A k j) = A (swapFun a b i) j
  rw [finSum_single (swapFun a b i) _ (fun k hk => by simp [swapMat, Ne.symm hk, CommRing.zero_mul])]
  simp [swapMat, CommRing.one_mul]

theorem swapMat_mul_right {m n : Nat} (A : Mat p m n) (a b : Fin n) (i : Fin m) (j : Fin n) :
    (matMul (p := p) A (swapMat a b)) i j = A i (swapFun a b j) := by
  change finSum (fun k : Fin n => A i k * swapMat a b k j) = A i (swapFun a b j)
  rw [finSum_single (swapFun a b j) _ (fun k hk => by
    have hne : swapFun a b k ≠ j := fun h => hk (by rw [← swapFun_invol a b k, h])
    simp [swapMat, hne, CommRing.mul_zero])]
  simp [swapMat, swapFun_invol, CommRing.mul_one]

private theorem swapMat_sq {n : Nat} (a b : Fin n) :
    matMul (p := p) (swapMat a b) (swapMat a b) = matId n :=
  funext fun i => funext fun j => by
    rw [swapMat_mul_left]; simp [swapMat, swapFun_invol, matId]

/-- Self-inverse swap isomorphism in `FinVect p`. -/
def swapIso {n : Nat} (a b : Fin n) : Iso (FinVect p) ⟨n⟩ ⟨n⟩ :=
  ⟨swapMat a b, swapMat a b, swapMat_sq a b, swapMat_sq a b⟩

def scaleMat {n : Nat} (a : Fin n) (c : ZMod p) : Mat p n n :=
  fun i j => if i = j then (if i = a then c else 1) else 0

theorem scaleMat_mul_left {m n : Nat} (a : Fin m) (c : ZMod p) (A : Mat p m n)
    (i : Fin m) (j : Fin n) :
    (matMul (p := p) (scaleMat a c) A) i j = (if i = a then c else 1) * A i j := by
  change finSum (fun k : Fin m => scaleMat a c i k * A k j) = _
  rw [finSum_single i _ (fun k hk => by simp [scaleMat, Ne.symm hk, CommRing.zero_mul])]
  simp [scaleMat]

private theorem scaleMat_inv {n : Nat} (a : Fin n) {c d : ZMod p} (h : c * d = 1) :
    matMul (p := p) (scaleMat a c) (scaleMat a d) = matId n :=
  funext fun i => funext fun j => by
    rw [scaleMat_mul_left]
    by_cases hij : i = j
    · subst hij
      by_cases hia : i = a
      · simp [scaleMat, matId, hia, h]
      · simp [scaleMat, matId, hia, CommRing.one_mul]
    · simp [scaleMat, matId, hij, CommRing.mul_zero]

/-- Scaling isomorphism for any nonzero scalar `c : ZMod p`. -/
def scaleIso {n : Nat} (a : Fin n) (c : ZMod p) (hc : c ≠ 0) : Iso (FinVect p) ⟨n⟩ ⟨n⟩ :=
  ⟨scaleMat a c, scaleMat a (ZMod.IsPrimeMod.inv c),
    scaleMat_inv a (ZMod.IsPrimeMod.mul_inv c hc), scaleMat_inv a (ZMod.inv_mul c hc)⟩

end Exact.Model.FinVect
