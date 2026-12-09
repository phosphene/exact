import Exact.Model.ZMod
import Exact.Ground.Order.Relation.Integral

/-!
# Exact.Model.ZModField (Prime Field Inverses & Zero-Divisor Obstruction)

Computable multiplicative inverses on `ZMod p` for prime moduli (`3`, `5`, `7`),
and proof that `ZMod 4` admits no `PositiveCone` due to zero divisors.
-/

namespace Exact.Model.ZMod

open Exact.Ground.Order

/-- Prime modulus interface providing computable multiplicative inverse on `ZMod p`. -/
class IsPrimeMod (p : Nat) extends FactGtOne p where
  inv : ZMod p → ZMod p
  mul_inv : ∀ a : ZMod p, a ≠ 0 → a * inv a = 1

/-- Power by repeated multiplication for Fermat inverses `a ^ (p - 2)`. -/
def pow {p : Nat} [FactGtOne p] (a : ZMod p) : Nat → ZMod p
  | 0 => 1
  | k + 1 => a * pow a k

theorem inv_mul {p : Nat} [hp : IsPrimeMod p] (a : ZMod p) (ha : a ≠ 0) :
    hp.inv a * a = 1 := by
  rw [CommRing.mul_comm, hp.mul_inv a ha]

instance : IsPrimeMod 3 where
  inv a := pow a 1
  mul_inv a ha := by
    rcases a with ⟨⟨v, hv⟩⟩
    match v with
    | 0 => exact (ha rfl).elim
    | 1 | 2 => exact ext (by clear ha; decide +revert)

instance : IsPrimeMod 5 where
  inv a := pow a 3
  mul_inv a ha := by
    rcases a with ⟨⟨v, hv⟩⟩
    match v with
    | 0 => exact (ha rfl).elim
    | 1 | 2 | 3 | 4 => exact ext (by clear ha; decide +revert)

instance : IsPrimeMod 7 where
  inv a := pow a 5
  mul_inv a ha := by
    rcases a with ⟨⟨v, hv⟩⟩
    match v with
    | 0 => exact (ha rfl).elim
    | 1 | 2 | 3 | 4 | 5 | 6 => exact ext (by clear ha; decide +revert)

/-- `ZMod 4` has zero divisors (`2 * 2 = 0`), so it admits no `PositiveCone`. -/
theorem zmod4_no_positive_cone : ¬ Nonempty (PositiveCone (ZMod 4)) := by
  rintro ⟨P⟩
  let two : ZMod 4 := ofNat (by decide) 2
  have hmul : two * two = 0 := by decide
  have hne : two ≠ 0 := by decide
  rcases positiveCone_no_zero_divisors P two two hmul with h | h <;> exact hne h

end Exact.Model.ZMod
