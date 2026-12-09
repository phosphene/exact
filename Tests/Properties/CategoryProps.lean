import Plausible
import Exact
import Tests.Properties.Harness
import Tests.Properties.Generators

/-!
# Tests.Properties.CategoryProps (Plausible Property Suite for Quivers, Paths & Categories)
-/

namespace Tests.Properties

open Exact
open Exact.Model
open Exact.Model.FinVect

/-- Small concrete quiver on `Unit` with `Nat`-labelled loops to test arbitrary-length `Path`s. -/
private inductive LoopObj where | star deriving DecidableEq, Repr

private instance : Quiver.{0} LoopObj where
  Hom _ _ := Nat

private def listToPath : List Nat → Path (Obj := LoopObj) .star .star
  | [] => .nil
  | n :: ns => .cons n (listToPath ns)

private def pathToList : Path (Obj := LoopObj) .star .star → List Nat
  | .nil => []
  | .cons n p => n :: pathToList p

def runCategoryProperties : IO Unit := do
  assertPlausible "Path.append associativity on arbitrary quiver words"
    (∀ xs ys zs : List Nat,
      pathToList (Path.append (Path.append (listToPath xs) (listToPath ys)) (listToPath zs)) =
      pathToList (Path.append (listToPath xs) (Path.append (listToPath ys) (listToPath zs))))
  assertPlausible "Path.append right unit"
    (∀ xs : List Nat, pathToList (Path.append (listToPath xs) .nil) = xs)
  assertPlausible "FinVect 5 matrix composition associativity"
    (∀ A B C : Mat2 5, (A.toHom ≫ B.toHom) ≫ C.toHom = A.toHom ≫ (B.toHom ≫ C.toHom))
  assertPlausible "FinVect 5 left & right unitality"
    (∀ A : Mat2 5, (𝟙 (⟨2⟩ : FinVect 5) ≫ A.toHom = A.toHom) ∧ (A.toHom ≫ 𝟙 (⟨2⟩ : FinVect 5) = A.toHom))
  assertPlausible "FinVect 5 Preadditive bilinearity"
    (∀ A B C : Mat2 5, A.toHom ≫ (B.toHom + C.toHom) = A.toHom ≫ B.toHom + A.toHom ≫ C.toHom)

end Tests.Properties
