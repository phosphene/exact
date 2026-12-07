import Exact.Ground.Algebra.Naturality.Module.Core
import Exact.Ground.Algebra.Naturality.Module.LinearMap

open Exact.Ground.Order

universe u v

/-!
# Exact.Ground.Algebra.Naturality.Invariance.Bilinear (Bilinear Forms & Endomorphism Invariance)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural
  Equivalences", Footnote 2, p. 234.
- **Role:** Definition of bilinear forms and invariance under endomorphisms.
-/

namespace Exact.Ground.Algebra.Naturality

section Bilinear

variable {R : Type u} [CommRing R]
variable {M : Type v} [Module R M]

/-- Bilinear form on an R-module M. -/
structure BilinearForm (R : Type u) [CommRing R] (M : Type v) [Module R M] where
  toFun : M → M → R
  add_left' : ∀ x y z : M, toFun (x + y) z = toFun x z + toFun y z
  add_right' : ∀ x y z : M, toFun x (y + z) = toFun x y + toFun x z
  smul_left' : ∀ (r : R) (x y : M), toFun (Module.smul r x) y = r * toFun x y
  smul_right' : ∀ (r : R) (x y : M), toFun x (Module.smul r y) = r * toFun x y

/-- Invariance of a bilinear form under a linear endomorphism f (Mac Lane 1945, Footnote 2). -/
def IsInvariant (B : BilinearForm R M) (f : LinearMap R M M) : Prop :=
  ∀ x y : M, B.toFun (f.toFun x) (f.toFun y) = B.toFun x y

theorem BilinearForm.add_left (B : BilinearForm R M) (x y z : M) :
    B.toFun (x + y) z = B.toFun x z + B.toFun y z :=
  B.add_left' x y z

theorem BilinearForm.smul_left (B : BilinearForm R M) (r : R) (x y : M) :
    B.toFun (Module.smul r x) y = r * B.toFun x y :=
  B.smul_left' r x y

theorem BilinearForm.smul_right (B : BilinearForm R M) (r : R) (x y : M) :
    B.toFun x (Module.smul r y) = r * B.toFun x y :=
  B.smul_right' r x y

end Bilinear

end Exact.Ground.Algebra.Naturality
