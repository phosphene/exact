import Exact

/-!
# Tests.Compute.NaturalityCompute (Executable Oracles for Double Dual & Footnote 2)

Executes `tauLinear_naturality` on concrete `FinVec (ZMod 5) 2` linear maps and
verifies Mac Lane's Footnote 2 characteristic-3 sharpness witness directly.
-/

namespace Tests.Compute

open Exact.Ground.Order
open Exact.Ground.Algebra.Naturality
open Exact.Model

private def z5c (k : Nat) : ZMod 5 := ZMod.ofNat (by decide) k

/-- Concrete linear map `f : (ZMod 5)^2 → (ZMod 5)^2`, `f(x₀, x₁) = (2x₀ + x₁, 3x₀ + 4x₁)`. -/
private def linF : LinearMap (ZMod 5) (FinVec (ZMod 5) 2) (FinVec (ZMod 5) 2) where
  toFun v i :=
    match i with
    | ⟨0, _⟩ => z5c 2 * v ⟨0, by decide⟩ + v ⟨1, by decide⟩
    | ⟨1, _⟩ => z5c 3 * v ⟨0, by decide⟩ + z5c 4 * v ⟨1, by decide⟩
  map_add' x y := funext fun i => by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      show z5c 2 * (x ⟨0, by decide⟩ + y ⟨0, by decide⟩) + (x ⟨1, by decide⟩ + y ⟨1, by decide⟩) =
        (z5c 2 * x ⟨0, by decide⟩ + x ⟨1, by decide⟩) + (z5c 2 * y ⟨0, by decide⟩ + y ⟨1, by decide⟩)
      rw [CommRing.left_distrib, CommRing.add_assoc, ← CommRing.add_assoc (z5c 2 * y _),
          CommRing.add_comm (z5c 2 * y _) (x _), CommRing.add_assoc, CommRing.add_assoc]
    | 1 =>
      show z5c 3 * (x ⟨0, by decide⟩ + y ⟨0, by decide⟩) + z5c 4 * (x ⟨1, by decide⟩ + y ⟨1, by decide⟩) =
        (z5c 3 * x ⟨0, by decide⟩ + z5c 4 * x ⟨1, by decide⟩) + (z5c 3 * y ⟨0, by decide⟩ + z5c 4 * y ⟨1, by decide⟩)
      rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.add_assoc,
          ← CommRing.add_assoc (z5c 3 * y _), CommRing.add_comm (z5c 3 * y _) (z5c 4 * x _),
          CommRing.add_assoc, CommRing.add_assoc]
  map_smul' r x := funext fun i => by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      show z5c 2 * (r * x ⟨0, by decide⟩) + r * x ⟨1, by decide⟩ =
        r * (z5c 2 * x ⟨0, by decide⟩ + x ⟨1, by decide⟩)
      rw [CommRing.left_distrib, ← CommRing.mul_assoc, CommRing.mul_comm (z5c 2) r, CommRing.mul_assoc]
    | 1 =>
      show z5c 3 * (r * x ⟨0, by decide⟩) + z5c 4 * (r * x ⟨1, by decide⟩) =
        r * (z5c 3 * x ⟨0, by decide⟩ + z5c 4 * x ⟨1, by decide⟩)
      rw [CommRing.left_distrib, ← CommRing.mul_assoc, CommRing.mul_comm (z5c 3) r, CommRing.mul_assoc,
          ← CommRing.mul_assoc (z5c 4), CommRing.mul_comm (z5c 4) r, CommRing.mul_assoc]

/-- Concrete functional `t : (ZMod 5)^2 → ZMod 5`, `t(y₀, y₁) = 4y₀ + 2y₁`. -/
private def dualT : Conjugate (ZMod 5) (FinVec (ZMod 5) 2) where
  toFun y := z5c 4 * y ⟨0, by decide⟩ + z5c 2 * y ⟨1, by decide⟩
  map_add' x y := by
    show z5c 4 * (x ⟨0, by decide⟩ + y ⟨0, by decide⟩) + z5c 2 * (x ⟨1, by decide⟩ + y ⟨1, by decide⟩) =
      (z5c 4 * x ⟨0, by decide⟩ + z5c 2 * x ⟨1, by decide⟩) + (z5c 4 * y ⟨0, by decide⟩ + z5c 2 * y ⟨1, by decide⟩)
    rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.add_assoc,
        ← CommRing.add_assoc (z5c 4 * y _), CommRing.add_comm (z5c 4 * y _) (z5c 2 * x _),
        CommRing.add_assoc, CommRing.add_assoc]
  map_smul' r x := by
    show z5c 4 * (r * x ⟨0, by decide⟩) + z5c 2 * (r * x ⟨1, by decide⟩) =
      r * (z5c 4 * x ⟨0, by decide⟩ + z5c 2 * x ⟨1, by decide⟩)
    rw [CommRing.left_distrib, ← CommRing.mul_assoc, CommRing.mul_comm (z5c 4) r, CommRing.mul_assoc,
        ← CommRing.mul_assoc (z5c 2), CommRing.mul_comm (z5c 2) r, CommRing.mul_assoc]

private def sampleVec : FinVec (ZMod 5) 2 :=
  fun i => match i with | ⟨0, _⟩ => z5c 3 | ⟨1, _⟩ => z5c 2

-- Execute both sides of `T²(f)(τ(v))` vs `τ(f(v))` evaluated on `dualT`!
#guard ((inducedIteratedConjugate linF (tau (R := ZMod 5) sampleVec)).toFun dualT) ==
       ((tau (R := ZMod 5) (linF.toFun sampleVec)).toFun dualT)

-- Execute characteristic-3 sharpness witness: `B(1, 1) = 1 ≠ 0` despite `homothety 2` invariance!
#guard zmod3Bilinear.toFun (fun _ => 1) (fun _ => 1) == (1 : ZMod 3)

def runNaturalityComputeOracles : IO Unit := do
  let lhs := (inducedIteratedConjugate linF (tau (R := ZMod 5) sampleVec)).toFun dualT
  let rhs := (tau (R := ZMod 5) (linF.toFun sampleVec)).toFun dualT
  if lhs != rhs then
    throw <| IO.userError "[ORACLE FAIL] Double-dual naturality computation mismatch"
  if zmod3Bilinear.toFun (fun _ => 1) (fun _ => 1) != (1 : ZMod 3) then
    throw <| IO.userError "[ORACLE FAIL] Characteristic-3 bilinear witness failed"
  IO.println "  [PASS] Compute (Naturality): double-dual `tauLinear` commutation & char-3 Footnote 2 witness verified."

end Tests.Compute
