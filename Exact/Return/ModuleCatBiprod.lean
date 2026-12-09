import Exact.Return.ModuleCatAdd
import Exact.Homological.Zero
import Exact.Homological.Biproduct

open Exact.Ground.Order
open Exact.Ground.Algebra.Naturality
open Exact

universe u

/-!
# Exact.Return.ModuleCatBiprod (Zero Object & Binary Biproducts in `ModuleCat R`)

Equips `ModuleCat R` with `HasZeroObject` (`ZeroMod`) and `HasBinaryBiproducts` (`ModProd`).
-/

namespace Exact.Return

inductive ZeroMod : Type u | zero
structure ModProd (M N : Type u) where
  fst : M
  snd : N

theorem ModProd.ext {M N : Type u} {a b : ModProd M N} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b := by cases a; cases b; congr

section ZeroAndBiprod
variable (R : Type u) [CommRing R]

instance : Add ZeroMod := ⟨fun _ _ => .zero⟩
instance : Zero ZeroMod := ⟨.zero⟩
instance : Neg ZeroMod := ⟨fun _ => .zero⟩
instance : Sub ZeroMod := ⟨fun _ _ => .zero⟩

instance : Module R ZeroMod where
  smul _ _ := .zero
  add_comm _ _ := rfl; add_assoc _ _ _ := rfl; zero_add _ := rfl
  add_left_neg _ := rfl; sub_eq_add_neg _ _ := rfl; smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl; mul_smul _ _ _ := rfl; one_smul _ := rfl

instance : HasZeroObject (ModuleCat R) where
  zero := ModuleCat.of R ZeroMod.{u}
  is_zero := {
    fromInitial := fun _ => zeroLin R
    uniq_from := fun {N} f => LinearMap.ext fun _ => by
      have h : f.toFun .zero = f.toFun .zero + f.toFun .zero := f.map_add .zero .zero
      have h2 := congrArg (fun z => -(f.toFun .zero) + z) h
      rw [Module.add_left_neg, ← Module.add_assoc, Module.add_left_neg, Module.zero_add] at h2
      exact h2.symm
    toTerminal := fun _ => zeroLin R
    uniq_to := fun _ => LinearMap.ext fun _ => rfl
  }

instance {M N : Type u} [Add M] [Add N] : Add (ModProd M N) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance {M N : Type u} [Zero M] [Zero N] : Zero (ModProd M N) := ⟨⟨0, 0⟩⟩
instance {M N : Type u} [Neg M] [Neg N] : Neg (ModProd M N) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
instance {M N : Type u} [Sub M] [Sub N] : Sub (ModProd M N) := ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩

instance prodModule {M N : Type u} [Module R M] [Module R N] : Module R (ModProd M N) where
  smul r a := ⟨Module.smul r a.fst, Module.smul r a.snd⟩
  add_comm _ _ := ModProd.ext (Module.add_comm _ _) (Module.add_comm _ _)
  add_assoc _ _ _ := ModProd.ext (Module.add_assoc _ _ _) (Module.add_assoc _ _ _)
  zero_add _ := ModProd.ext (Module.zero_add _) (Module.zero_add _)
  add_left_neg _ := ModProd.ext (Module.add_left_neg _) (Module.add_left_neg _)
  sub_eq_add_neg _ _ := ModProd.ext (Module.sub_eq_add_neg _ _) (Module.sub_eq_add_neg _ _)
  smul_add _ _ _ := ModProd.ext (Module.smul_add _ _ _) (Module.smul_add _ _ _)
  add_smul _ _ _ := ModProd.ext (Module.add_smul _ _ _) (Module.add_smul _ _ _)
  mul_smul _ _ _ := ModProd.ext (Module.mul_smul _ _ _) (Module.mul_smul _ _ _)
  one_smul _ := ModProd.ext (Module.one_smul _) (Module.one_smul _)

instance : HasBinaryBiproducts (ModuleCat R) where
  biprod M N := {
    pt := ModuleCat.of R (ModProd M.carrier N.carrier)
    p₁ := ⟨ModProd.fst, fun _ _ => rfl, fun _ _ => rfl⟩
    p₂ := ⟨ModProd.snd, fun _ _ => rfl, fun _ _ => rfl⟩
    i₁ := ⟨fun x => ⟨x, 0⟩, fun _ _ => ModProd.ext rfl (Module.add_zero 0).symm,
      fun r x => ModProd.ext rfl ((zeroLin R (M := M) (N := N)).map_smul r x)⟩
    i₂ := ⟨fun y => ⟨0, y⟩, fun _ _ => ModProd.ext (Module.add_zero 0).symm rfl,
      fun r y => ModProd.ext ((zeroLin R (M := N) (N := M)).map_smul r y) rfl⟩
    i₁_p₁ := LinearMap.ext fun _ => rfl
    i₂_p₂ := LinearMap.ext fun _ => rfl
    total_id := LinearMap.ext fun a => ModProd.ext (Module.add_zero a.fst) (Module.zero_add a.snd)
  }

end ZeroAndBiprod

end Exact.Return
