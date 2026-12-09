import Exact.Ground.Order.Base

/-!
# Exact.Model.ZMod (Computable Modular Rings `ZMod n`)

Concrete computable modular rings `ZMod n` (`n ≥ 2`) with `DecidableEq`, `Repr`, and `CommRing`.
-/

namespace Exact.Model

open Exact.Ground.Order

/-- Elements of `ℤ / nℤ` represented computably by `Fin n`. -/
structure ZMod (n : Nat) where
  val : Fin n
  deriving DecidableEq, Repr

namespace ZMod

/-- Canonical constructor reducing a natural number modulo `n` (requires `0 < n`). -/
def ofNat {n : Nat} (h : 0 < n) (k : Nat) : ZMod n :=
  ⟨⟨k % n, Nat.mod_lt k h⟩⟩

theorem ext {n : Nat} {a b : ZMod n} (h : a.val.val = b.val.val) : a = b := by
  cases a; cases b; congr; exact Fin.ext h

/-- Non-trivial modulus witness `1 < n`. -/
class FactGtOne (n : Nat) : Prop where
  gt_one : 1 < n

instance : FactGtOne 3 where gt_one := by decide
instance : FactGtOne 4 where gt_one := by decide
instance : FactGtOne 5 where gt_one := by decide
instance : FactGtOne 7 where gt_one := by decide

section RingOps
variable {n : Nat} [h : FactGtOne n]

theorem pos_of_gt : 0 < n := Nat.lt_trans (by decide) h.gt_one

instance : Zero (ZMod n) := ⟨ofNat pos_of_gt 0⟩
instance : One (ZMod n) := ⟨ofNat pos_of_gt 1⟩
instance : Add (ZMod n) := ⟨fun a b => ofNat pos_of_gt (a.val.val + b.val.val)⟩
instance : Mul (ZMod n) := ⟨fun a b => ofNat pos_of_gt (a.val.val * b.val.val)⟩
instance : Neg (ZMod n) := ⟨fun a => ofNat pos_of_gt (n - a.val.val)⟩
instance : Sub (ZMod n) := ⟨fun a b => a + -b⟩

instance instCommRingZMod : CommRing (ZMod n) where
  add_comm a b := ext (by change (a.val.val + b.val.val) % n = (b.val.val + a.val.val) % n; rw [Nat.add_comm])
  add_assoc a b c := ext (by
    change ((a.val.val + b.val.val) % n + c.val.val) % n = (a.val.val + (b.val.val + c.val.val) % n) % n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  zero_add a := ext (by
    change (0 % n + a.val.val) % n = a.val.val
    rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt a.val.isLt])
  add_left_neg a := ext (by
    change ((n - a.val.val) % n + a.val.val) % n = 0 % n
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.val.isLt), Nat.mod_self, Nat.zero_mod])
  sub_eq_add_neg _ _ := rfl
  mul_comm a b := ext (by change (a.val.val * b.val.val) % n = (b.val.val * a.val.val) % n; rw [Nat.mul_comm])
  mul_assoc a b c := ext (by
    change ((a.val.val * b.val.val) % n * c.val.val) % n = (a.val.val * ((b.val.val * c.val.val) % n)) % n
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
  one_mul a := ext (by
    change (1 % n * a.val.val) % n = a.val.val
    rw [Nat.mod_eq_of_lt h.gt_one, Nat.one_mul, Nat.mod_eq_of_lt a.val.isLt])
  left_distrib a b c := ext (by
    change (a.val.val * ((b.val.val + c.val.val) % n)) % n =
      ((a.val.val * b.val.val) % n + (a.val.val * c.val.val) % n) % n
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod])
  one_ne_zero hEq := by
    have hval := congrArg (fun x => x.val.val) hEq
    change 1 % n = 0 % n at hval
    rw [Nat.mod_eq_of_lt h.gt_one, Nat.zero_mod] at hval
    omega

end RingOps

end ZMod

end Exact.Model
