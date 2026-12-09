import Plausible
import Exact
import Tests.Properties.Harness
import Tests.Properties.Generators

/-!
# Tests.Properties.OrderProps (Plausible Property Suite for Tier I Order & Rings)
-/

namespace Tests.Properties

open Exact.Ground.Order
open Exact.Model
open Exact.Model.ZMod

def runOrderProperties : IO Unit := do
  assertPlausible "Int OrderedRing add compatibility"
    (∀ a b c : Int, a < b → a + c < b + c)
  assertPlausible "Int PositiveCone mul compatibility"
    (∀ a b c : Int, a < b → 0 < c → a * c < b * c)
  assertPlausible "Int PositiveCone trichotomy"
    (∀ x : Int, (0 < x ∧ x ≠ 0 ∧ ¬ (0 < -x)) ∨ (¬ (0 < x) ∧ x = 0 ∧ ¬ (0 < -x)) ∨ (¬ (0 < x) ∧ x ≠ 0 ∧ 0 < -x))
  assertPlausible "ZMod 5 CommRing distributivity"
    (∀ a b c : ZMod 5, a * (b + c) = a * b + a * c)
  assertPlausible "ZMod 5 prime field inverse law"
    (∀ a : ZMod 5, a ≠ 0 → a * IsPrimeMod.inv a = 1)
  assertPlausible "ZMod 7 prime field inverse law"
    (∀ a : ZMod 7, a ≠ 0 → a * IsPrimeMod.inv a = 1)
  assertPlausible "Nat divisibility lattice consistency (gcd/lcm)"
    (∀ a b : Nat, a ∣ b ↔ Nat.gcd a b = a)

end Tests.Properties
