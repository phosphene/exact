import Exact.Homological.Biproduct
import Exact.Model.FinVect.Preadditive

/-!
# Exact.Model.FinVect.ZeroBiproduct (Computable Binary Biproducts in `FinVect p`)
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

def bipP1 (a b : Nat) : Mat p (a + b) a := fun i j => if i.val = j.val then 1 else 0
def bipP2 (a b : Nat) : Mat p (a + b) b := fun i j => if i.val = a + j.val then 1 else 0
def bipI1 (a b : Nat) : Mat p a (a + b) := fun i j => if i.val = j.val then 1 else 0
def bipI2 (a b : Nat) : Mat p b (a + b) := fun i j => if a + i.val = j.val then 1 else 0

private theorem bip_i1_p1 (a b : Nat) :
    matMul (p := p) (bipI1 a b) (bipP1 a b) = matId a := by
  funext i j
  let k : Fin (a + b) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩
  change finSum (fun m : Fin (a + b) => bipI1 a b i m * bipP1 a b m j) = matId a i j
  rw [finSum_single k _ (fun m hm => by
    have hne : i.val ≠ m.val := fun h => hm (Fin.ext h.symm)
    simp [bipI1, hne, CommRing.zero_mul])]
  by_cases hij : i = j
  · subst hij; simp [bipI1, bipP1, matId, k, CommRing.one_mul]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [bipI1, bipP1, matId, k, hij, hne, CommRing.mul_zero]

private theorem bip_i2_p2 (a b : Nat) :
    matMul (p := p) (bipI2 a b) (bipP2 a b) = matId b := by
  funext i j
  let k : Fin (a + b) := ⟨a + i.val, Nat.add_lt_add_left i.isLt a⟩
  change finSum (fun m : Fin (a + b) => bipI2 a b i m * bipP2 a b m j) = matId b i j
  rw [finSum_single k _ (fun m hm => by
    have hne : a + i.val ≠ m.val := fun h => hm (Fin.ext h.symm)
    simp [bipI2, hne, CommRing.zero_mul])]
  by_cases hij : i = j
  · subst hij; simp [bipI2, bipP2, matId, k, CommRing.one_mul]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [bipI2, bipP2, matId, k, hij, hne, CommRing.mul_zero]

private theorem bip_total_id (a b : Nat) :
    matAdd (matMul (p := p) (bipP1 a b) (bipI1 a b)) (matMul (p := p) (bipP2 a b) (bipI2 a b)) =
      matId (a + b) := by
  funext i j
  change finSum (fun k : Fin a => bipP1 a b i k * bipI1 a b k j) +
      finSum (fun k : Fin b => bipP2 a b i k * bipI2 a b k j) = matId (a + b) i j
  by_cases hi : i.val < a
  · let k₁ : Fin a := ⟨i.val, hi⟩
    have h1 : finSum (fun k : Fin a => bipP1 a b i k * bipI1 a b k j) = if i = j then (1 : ZMod p) else 0 := by
      rw [finSum_single k₁ _ (fun k hk => by
        have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm); simp [bipP1, hne, CommRing.zero_mul])]
      by_cases hij : i = j
      · subst hij; simp [bipP1, bipI1, k₁, CommRing.one_mul]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h); simp [bipP1, bipI1, k₁, hij, hne, CommRing.mul_zero]
    have h2 : finSum (p := p) (fun k : Fin b => bipP2 a b i k * bipI2 a b k j) = 0 :=
      finSum_eq_zero (p := p) _ fun k => by
        have hne : i.val ≠ a + k.val := by omega
        simp only [bipP2, hne, ite_false]; exact CommRing.zero_mul _
    rw [h1, h2, CommRing.add_zero]; rfl
  · let k₂ : Fin b := ⟨i.val - a, by omega⟩
    have h1 : finSum (p := p) (fun k : Fin a => bipP1 a b i k * bipI1 a b k j) = 0 :=
      finSum_eq_zero (p := p) _ fun k => by
        have hne : i.val ≠ k.val := by omega
        simp only [bipP1, hne, ite_false]; exact CommRing.zero_mul _
    have h2 : finSum (fun k : Fin b => bipP2 a b i k * bipI2 a b k j) = if i = j then (1 : ZMod p) else 0 := by
      have hk₂ : k₂.val = i.val - a := rfl
      rw [finSum_single k₂ _ (fun k hk => by
        have hne : i.val ≠ a + k.val := fun h => hk (Fin.ext (by omega)); simp [bipP2, hne, CommRing.zero_mul])]
      have hka : a + k₂.val = i.val := by omega
      by_cases hij : i = j
      · subst hij; simp [bipP2, bipI2, hka, CommRing.one_mul]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h); simp [bipP2, bipI2, hka, hij, hne, CommRing.mul_zero]
    rw [h1, h2, CommRing.zero_add]; rfl

instance : HasBinaryBiproducts (FinVect p) where
  biprod A B := {
    pt := ⟨A.dim + B.dim⟩, p₁ := bipP1 A.dim B.dim, p₂ := bipP2 A.dim B.dim
    i₁ := bipI1 A.dim B.dim, i₂ := bipI2 A.dim B.dim
    i₁_p₁ := bip_i1_p1 A.dim B.dim, i₂_p₂ := bip_i2_p2 A.dim B.dim, total_id := bip_total_id A.dim B.dim
  }

end Exact.Model.FinVect
