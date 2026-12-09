import Exact.Homological.Preadditive
import Exact.Homological.Zero
import Exact.Model.FinVect.Matrix

/-!
# Exact.Model.FinVect.Preadditive (Preadditive & Zero Object Structure on `FinVect p`)
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Ground.Order
open Exact.Model

variable {p : Nat} [ZMod.FactGtOne p]

instance : Preadditive (FinVect p) where
  homAdd := ⟨matAdd⟩
  homZero := ⟨matZero⟩
  homNeg := ⟨matNeg⟩
  homSub := ⟨matSub⟩
  add_assoc _ _ _ := funext fun _ => funext fun _ => CommRing.add_assoc _ _ _
  zero_add _ := funext fun _ => funext fun _ => CommRing.zero_add _
  add_zero _ := funext fun _ => funext fun _ => CommRing.add_zero _
  add_left_neg _ := funext fun _ => funext fun _ => CommRing.add_left_neg _
  add_comm _ _ := funext fun _ => funext fun _ => CommRing.add_comm _ _
  sub_eq_add_neg _ _ := funext fun _ => funext fun _ => CommRing.sub_eq_add_neg _ _
  comp_add A B C := funext fun i => funext fun l => by
    change finSum (fun j => A i j * (B j l + C j l)) =
      finSum (fun j => A i j * B j l) + finSum (fun j => A i j * C j l)
    rw [← finSum_add]; exact finSum_congr fun j => CommRing.left_distrib _ _ _
  add_comp A B C := funext fun i => funext fun l => by
    change finSum (fun j => (A i j + B i j) * C j l) =
      finSum (fun j => A i j * C j l) + finSum (fun j => B i j * C j l)
    rw [← finSum_add]; exact finSum_congr fun j => CommRing.right_distrib _ _ _

instance : HasZeroObject (FinVect p) where
  zero := ⟨0⟩
  is_zero := {
    fromInitial := fun _ => fun i _ => Fin.elim0 i
    uniq_from := fun _ => funext fun i => Fin.elim0 i
    toTerminal := fun _ => fun _ j => Fin.elim0 j
    uniq_to := fun _ => funext fun _ => funext fun j => Fin.elim0 j
  }

end Exact.Model.FinVect
