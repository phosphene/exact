import Plausible
import Exact
import Tests.Properties.Harness
import Tests.Properties.Generators

/-!
# Tests.Properties.Falsification (Plausible Negative / Counterexample Verification)

Verifies that `Plausible` genuinely discovers counterexamples to false strengthenings,
confirming our property-based harness is non-vacuous and catches real mathematical obstructions.
-/

namespace Tests.Properties

open Exact
open Exact.Model
open Exact.Model.FinVect

def runFalsificationTests : IO Unit := do
  -- ZMod 4 is NOT an integral domain (`2 * 2 = 0` with `2 ≠ 0`)
  assertFalsified "ZMod 4 is not an integral domain"
    (∀ a b : ZMod 4, a * b = 0 → a = 0 ∨ b = 0)
  -- Matrix multiplication in FinVect 5 is NOT commutative
  assertFalsified "FinVect 5 matrix composition is non-commutative"
    (∀ A B : Mat2 5, A.toHom ≫ B.toHom = B.toHom ≫ A.toHom)
  -- Characteristic 3: `3 * a = 0` does NOT force `a = 0` (Footnote 2 boundary sharpness!)
  assertFalsified "ZMod 3: 3 * a = 0 does not force a = 0"
    (∀ a : ZMod 3, (1 + 1 + 1 : ZMod 3) * a = 0 → a = 0)
  -- Rank normal form rank of A + B does NOT equal rank(A) + rank(B) in general
  assertFalsified "FinVect 5 rank is subadditive, not additive"
    (∀ A B : Mat2 5, (computeNormalForm (A.toHom + B.toHom)).r =
      (computeNormalForm A.toHom).r + (computeNormalForm B.toHom).r)
    (numInst := 50)

end Tests.Properties
