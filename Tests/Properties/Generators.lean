import Plausible
import Exact

/-!
# Tests.Properties.Generators (Plausible `Arbitrary` & `Shrinkable` Instances)

Provides `Shrinkable`, `Arbitrary` (which automatically supplies `SampleableExt`), and `Repr`
instances for:
- `ZMod n` (`FactGtOne n`)
- Concrete `2 × 2` matrices (`Mat2 p`) and `2 × 3` matrices (`Mat23 p`) over `ZMod p`
-/

namespace Tests.Properties

open Plausible
open Exact.Model
open Exact.Model.FinVect

instance {n : Nat} [ZMod.FactGtOne n] : Shrinkable (ZMod n) where
  shrink a :=
    if a.val.val == 0 then []
    else [ZMod.ofNat ZMod.pos_of_gt 0, ZMod.ofNat ZMod.pos_of_gt (a.val.val / 2)]

instance {n : Nat} [ZMod.FactGtOne n] : Arbitrary (ZMod n) where
  arbitrary := do
    let k ← Arbitrary.arbitrary (α := Nat)
    return ZMod.ofNat ZMod.pos_of_gt k

/-- Flat data wrapper for `2 × 2` matrices over `ZMod p`. -/
structure Mat2 (p : Nat) where
  a00 : ZMod p
  a01 : ZMod p
  a10 : ZMod p
  a11 : ZMod p
  deriving DecidableEq, Repr

def Mat2.toHom {p : Nat} (M : Mat2 p) : (⟨2⟩ : FinVect p) ⟶ ⟨2⟩ := fun i j =>
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => M.a00 | ⟨0, _⟩, ⟨1, _⟩ => M.a01
  | ⟨1, _⟩, ⟨0, _⟩ => M.a10 | ⟨1, _⟩, ⟨1, _⟩ => M.a11

instance {p : Nat} [ZMod.FactGtOne p] : Shrinkable (Mat2 p) where
  shrink M :=
    (Shrinkable.shrink M.a00).map (fun x => { M with a00 := x }) ++
    (Shrinkable.shrink M.a01).map (fun x => { M with a01 := x }) ++
    (Shrinkable.shrink M.a10).map (fun x => { M with a10 := x }) ++
    (Shrinkable.shrink M.a11).map (fun x => { M with a11 := x })

instance {p : Nat} [ZMod.FactGtOne p] : Arbitrary (Mat2 p) where
  arbitrary := do
    let a00 ← Arbitrary.arbitrary (α := ZMod p)
    let a01 ← Arbitrary.arbitrary (α := ZMod p)
    let a10 ← Arbitrary.arbitrary (α := ZMod p)
    let a11 ← Arbitrary.arbitrary (α := ZMod p)
    return ⟨a00, a01, a10, a11⟩

/-- Flat data wrapper for `2 × 3` matrices over `ZMod p`. -/
structure Mat23 (p : Nat) where
  r00 : ZMod p
  r01 : ZMod p
  r02 : ZMod p
  r10 : ZMod p
  r11 : ZMod p
  r12 : ZMod p
  deriving DecidableEq, Repr

def Mat23.toHom {p : Nat} (M : Mat23 p) : (⟨2⟩ : FinVect p) ⟶ ⟨3⟩ := fun i j =>
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => M.r00 | ⟨0, _⟩, ⟨1, _⟩ => M.r01 | ⟨0, _⟩, ⟨2, _⟩ => M.r02
  | ⟨1, _⟩, ⟨0, _⟩ => M.r10 | ⟨1, _⟩, ⟨1, _⟩ => M.r11 | ⟨1, _⟩, ⟨2, _⟩ => M.r12

instance {p : Nat} [ZMod.FactGtOne p] : Shrinkable (Mat23 p) where
  shrink M :=
    (Shrinkable.shrink M.r00).map (fun x => { M with r00 := x }) ++
    (Shrinkable.shrink M.r12).map (fun x => { M with r12 := x })

instance {p : Nat} [ZMod.FactGtOne p] : Arbitrary (Mat23 p) where
  arbitrary := do
    return ⟨← Arbitrary.arbitrary, ← Arbitrary.arbitrary, ← Arbitrary.arbitrary,
            ← Arbitrary.arbitrary, ← Arbitrary.arbitrary, ← Arbitrary.arbitrary⟩

end Tests.Properties
