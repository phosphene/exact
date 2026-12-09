import Exact.Ground.Algebra.Naturality
import Exact.Model.ZMod

/-!
# Exact.Model.FinSpace (Computable Coordinate Modules & Characteristic-3 Sharpness)

Concrete computable realization of `Module R (Fin n → R)` and a nonzero bilinear form
over `ZMod 3` invariant under `homothety (1 + 1)`, proving the sharpness of Mac Lane's
1945 Footnote 2 obstruction (`3 * B(x, y) = 0`).
-/

namespace Exact.Model

open Exact.Ground.Order
open Exact.Ground.Algebra.Naturality

/-- Coordinate space `R^n` as functions `Fin n → R`. -/
abbrev FinVec (R : Type) (n : Nat) := Fin n → R

section FinVecModule
variable {R : Type} [CommRing R] {n : Nat}

instance : Add (FinVec R n) := ⟨fun u v i => u i + v i⟩
instance : Zero (FinVec R n) := ⟨fun _ => 0⟩
instance : Neg (FinVec R n) := ⟨fun u i => -(u i)⟩
instance : Sub (FinVec R n) := ⟨fun u v i => u i - v i⟩

instance instModuleFinVec : Module R (FinVec R n) where
  smul r u i := r * u i
  add_comm _ _ := funext fun _ => CommRing.add_comm _ _
  add_assoc _ _ _ := funext fun _ => CommRing.add_assoc _ _ _
  zero_add _ := funext fun _ => CommRing.zero_add _
  add_left_neg _ := funext fun _ => CommRing.add_left_neg _
  sub_eq_add_neg _ _ := funext fun _ => CommRing.sub_eq_add_neg _ _
  smul_add _ _ _ := funext fun _ => CommRing.left_distrib _ _ _
  add_smul _ _ _ := funext fun _ => CommRing.right_distrib _ _ _
  mul_smul _ _ _ := funext fun _ => CommRing.mul_assoc _ _ _
  one_smul _ := funext fun _ => CommRing.one_mul _

end FinVecModule

/-- Standard dot product bilinear form on `FinVec (ZMod 3) 1`. -/
def zmod3Bilinear : BilinearForm (ZMod 3) (FinVec (ZMod 3) 1) where
  toFun u v := u ⟨0, by decide⟩ * v ⟨0, by decide⟩
  add_left' _ _ _ := CommRing.right_distrib _ _ _
  add_right' _ _ _ := CommRing.left_distrib _ _ _
  smul_left' _ _ _ := CommRing.mul_assoc _ _ _
  smul_right' r u v := by
    change u ⟨0, by decide⟩ * (r * v ⟨0, by decide⟩) = r * (u ⟨0, by decide⟩ * v ⟨0, by decide⟩)
    rw [← CommRing.mul_assoc, CommRing.mul_comm (u _) r, CommRing.mul_assoc]

/-- In characteristic 3, `2 * 2 = 1`, so `zmod3Bilinear` is invariant under `homothety 2`... -/
theorem zmod3Bilinear_invariant :
    IsInvariant zmod3Bilinear (homothety (R := ZMod 3) (M := FinVec (ZMod 3) 1) (1 + 1)) := by
  intro u v
  change ((1 + 1 : ZMod 3) * u ⟨0, by decide⟩) * ((1 + 1 : ZMod 3) * v ⟨0, by decide⟩) =
    u ⟨0, by decide⟩ * v ⟨0, by decide⟩
  have h4 : ((1 + 1 : ZMod 3) * (1 + 1 : ZMod 3)) = 1 := by decide
  rw [CommRing.mul_assoc, ← CommRing.mul_assoc (u _), CommRing.mul_comm (u _) (1 + 1),
      CommRing.mul_assoc, ← CommRing.mul_assoc (1 + 1), h4, CommRing.one_mul]

/-- ...yet `zmod3Bilinear` is nonzero on `(1, 1)`, witnessing sharpness of Mac Lane Footnote 2. -/
theorem zmod3Bilinear_nonzero :
    zmod3Bilinear.toFun (fun _ => 1) (fun _ => 1) ≠ 0 := by
  decide

end Exact.Model
