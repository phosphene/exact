import Exact.Category.Core
import Exact.Model.FinVect.FinSum

/-!
# Exact.Model.FinVect.Matrix (Computable `FinVect p` Objects, Matrices & Category Structure)
-/

namespace Exact.Model

open Exact
open Exact.Ground.Order
open Exact.Model.FinVect

/-- Object of the computable category of finite-dimensional vector spaces over `ZMod p`. -/
structure FinVect (p : Nat) where
  dim : Nat
  deriving DecidableEq, Repr

/-- `m × n` matrix over `ZMod p`. -/
abbrev Mat (p m n : Nat) := Fin m → Fin n → ZMod p

namespace FinVect

section MatrixOps
variable {p : Nat} [ZMod.FactGtOne p]

instance instDecidableEqMat {m n : Nat} : DecidableEq (Mat p m n) := fun A B =>
  decidable_of_iff (∀ i : Fin m, ∀ j : Fin n, A i j = B i j)
    ⟨fun h => funext fun i => funext fun j => h i j, fun h i j => congrFun (congrFun h i) j⟩

def matId (n : Nat) : Mat p n n := fun i j => if i = j then 1 else 0
def matMul {m n k : Nat} (A : Mat p m n) (B : Mat p n k) : Mat p m k :=
  fun i l => finSum (fun j => A i j * B j l)
def matAdd {m n : Nat} (A B : Mat p m n) : Mat p m n := fun i j => A i j + B i j
def matZero {m n : Nat} : Mat p m n := fun _ _ => 0
def matNeg {m n : Nat} (A : Mat p m n) : Mat p m n := fun i j => -(A i j)
def matSub {m n : Nat} (A B : Mat p m n) : Mat p m n := fun i j => A i j - B i j

instance : Quiver.{0} (FinVect p) where Hom A B := Mat p A.dim B.dim
instance instDecidableEqHom {A B : FinVect p} : DecidableEq (A ⟶ B) := instDecidableEqMat
instance instBEqHom {A B : FinVect p} : BEq (A ⟶ B) := ⟨fun f g => decide (f = g)⟩
instance : HasId.{0} (FinVect p) where id A := matId A.dim
instance : HasComp.{0} (FinVect p) where comp A B := matMul A B

instance : IsAssociative.{0} (FinVect p) where
  assoc A B C := funext fun i => funext fun l => by
    change finSum (fun k => finSum (fun j => A i j * B j k) * C k l) =
      finSum (fun j => A i j * finSum (fun k => B j k * C k l))
    calc
      finSum (fun k => finSum (fun j => A i j * B j k) * C k l)
        = finSum (fun k => finSum (fun j => (A i j * B j k) * C k l)) :=
          finSum_congr fun k => (finSum_mul_right _ _).symm
      _ = finSum (fun j => finSum (fun k => (A i j * B j k) * C k l)) := finSum_comm _
      _ = finSum (fun j => A i j * finSum (fun k => B j k * C k l)) :=
          finSum_congr fun j => by
            rw [← finSum_mul_left]
            exact finSum_congr fun k => CommRing.mul_assoc _ _ _

instance : IsLeftUnital.{0} (FinVect p) where
  id_comp A := funext fun i => funext fun j => by
    change finSum (fun k => (if i = k then (1 : ZMod p) else 0) * A k j) = A i j
    rw [finSum_single i _ (fun k hk => by simp [Ne.symm hk, CommRing.zero_mul])]
    simp [CommRing.one_mul]

instance : IsRightUnital.{0} (FinVect p) where
  comp_id A := funext fun i => funext fun j => by
    change finSum (fun k => A i k * (if k = j then (1 : ZMod p) else 0)) = A i j
    rw [finSum_single j _ (fun k hk => by simp [hk, CommRing.mul_zero])]
    simp [CommRing.mul_one]

instance : IsUnital.{0} (FinVect p) where
instance : Category.{0} (FinVect p) where

end MatrixOps

end FinVect

end Exact.Model
