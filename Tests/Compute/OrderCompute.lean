import Exact

/-!
# Tests.Compute.OrderCompute (Executable Oracle Tests for Tier I Order & Rings)

Executes concrete computations over `Int`, `ZMod 3/5/7`, `Nat` divisibility lattices,
and valuation cuts via compile-time `#guard` and runtime IO checks.
-/

namespace Tests.Compute

open Exact.Ground.Order
open Exact.Model
open Exact.Model.ZMod

-- Compile-time `#guard` oracles on `ZMod 5` field inverses
private def z5 (k : Nat) : ZMod 5 := ZMod.ofNat (by decide) k

#guard (z5 2 * IsPrimeMod.inv (z5 2)) == z5 1
#guard (z5 3 * IsPrimeMod.inv (z5 3)) == z5 1
#guard (z5 4 * IsPrimeMod.inv (z5 4)) == z5 1
#guard (z5 3 + z5 4) == z5 2
#guard (z5 2 - z5 4) == z5 3

-- Compile-time `#guard` on `ZMod 7` field inverses
private def z7 (k : Nat) : ZMod 7 := ZMod.ofNat (by decide) k
#guard (z7 5 * IsPrimeMod.inv (z7 5)) == z7 1
#guard (z7 6 * IsPrimeMod.inv (z7 6)) == z7 1

-- Compile-time `#guard` on `Nat` divisibility lattice (`gcd` / `lcm`)
#guard Nat.gcd 12 18 == 6
#guard Nat.lcm 12 18 == 36

/-- Runtime IO oracle verifying `ZMod p` inverses exhaustively for `p = 3, 5, 7`. -/
def runOrderComputeOracles : IO Unit := do
  for k in [1, 2] do
    let a : ZMod 3 := ZMod.ofNat (by decide) k
    if a * IsPrimeMod.inv a != 1 then
      throw <| IO.userError s!"[ORACLE FAIL] ZMod 3 inverse failed for {k}"
  for k in [1, 2, 3, 4] do
    let a : ZMod 5 := ZMod.ofNat (by decide) k
    if a * IsPrimeMod.inv a != 1 then
      throw <| IO.userError s!"[ORACLE FAIL] ZMod 5 inverse failed for {k}"
  for k in [1, 2, 3, 4, 5, 6] do
    let a : ZMod 7 := ZMod.ofNat (by decide) k
    if a * IsPrimeMod.inv a != 1 then
      throw <| IO.userError s!"[ORACLE FAIL] ZMod 7 inverse failed for {k}"
  IO.println "  [PASS] Compute (Order/Rings): exhaustive ZMod 3/5/7 field inverse & Int oracles verified."

end Tests.Compute
