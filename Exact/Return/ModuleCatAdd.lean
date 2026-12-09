import Exact.Return.ModuleCat
import Exact.Homological.Preadditive

open Exact.Ground.Order
open Exact.Ground.Algebra.Naturality
open Exact

universe u

/-!
# Exact.Return.ModuleCatAdd (Preadditive Structure on `ModuleCat R`)

Equips `ModuleCat R` with `Preadditive`, closing the Meserve return loop from Tier VI
back to `Exact.Ground.Algebra.Naturality`.
-/

namespace Exact.Return

section AdditiveModules

variable (R : Type u) [CommRing R]

def addLin {M N : ModuleCat R} (f g : M ⟶ N) : M ⟶ N where
  toFun x := f.toFun x + g.toFun x
  map_add' x y := by
    rw [f.map_add, g.map_add, Module.add_assoc, ← Module.add_assoc (f.toFun y),
        Module.add_comm (f.toFun y) (g.toFun x), Module.add_assoc, Module.add_assoc]
  map_smul' r x := by rw [f.map_smul, g.map_smul, Module.smul_add]

def zeroLin {M N : ModuleCat R} : M ⟶ N where
  toFun _ := 0
  map_add' _ _ := (Module.add_zero 0).symm
  map_smul' r _ := by
    have h : Module.smul r (0 : N) + Module.smul r (0 : N) = Module.smul r (0 : N) + 0 := by
      rw [← Module.smul_add, Module.add_zero, Module.add_zero]
    have h2 := congrArg (fun z => -(Module.smul r (0 : N)) + z) h
    rw [← Module.add_assoc, Module.add_left_neg, Module.zero_add,
        ← Module.add_assoc, Module.add_left_neg, Module.zero_add] at h2
    exact h2.symm

def negLin {M N : ModuleCat R} (f : M ⟶ N) : M ⟶ N where
  toFun x := -(f.toFun x)
  map_add' x y := by
    rw [f.map_add]
    have h : (f.toFun x + f.toFun y) + (-(f.toFun x) + -(f.toFun y)) = 0 := by
      rw [Module.add_assoc, ← Module.add_assoc (f.toFun y),
          Module.add_comm (f.toFun y) (-(f.toFun x)), Module.add_assoc (-(f.toFun x)),
          Module.add_right_neg, Module.add_zero, Module.add_right_neg]
    have h2 := congrArg (fun z => -(f.toFun x + f.toFun y) + z) h
    rw [Module.add_zero, ← Module.add_assoc, Module.add_left_neg, Module.zero_add] at h2
    exact h2.symm
  map_smul' r x := by
    rw [f.map_smul]
    have h : Module.smul r (f.toFun x) + Module.smul r (-(f.toFun x)) = 0 := by
      rw [← Module.smul_add, Module.add_right_neg]
      exact ((zeroLin R (M := M) (N := N)).map_smul r x).symm
    have h2 := congrArg (fun z => -(Module.smul r (f.toFun x)) + z) h
    rw [Module.add_zero, ← Module.add_assoc, Module.add_left_neg, Module.zero_add] at h2
    exact h2.symm

instance : Preadditive (ModuleCat R) where
  homAdd := ⟨addLin R⟩
  homZero := ⟨zeroLin R⟩
  homNeg := ⟨negLin R⟩
  homSub := ⟨fun f g => addLin R f (negLin R g)⟩
  add_assoc _ _ _ := LinearMap.ext fun _ => Module.add_assoc _ _ _
  zero_add _ := LinearMap.ext fun _ => Module.zero_add _
  add_zero _ := LinearMap.ext fun _ => Module.add_zero _
  add_left_neg _ := LinearMap.ext fun _ => Module.add_left_neg _
  add_comm _ _ := LinearMap.ext fun _ => Module.add_comm _ _
  sub_eq_add_neg _ _ := rfl
  comp_add _ _ _ := LinearMap.ext fun _ => rfl
  add_comp _ _ h := LinearMap.ext fun _ => h.map_add _ _

end AdditiveModules

end Exact.Return
