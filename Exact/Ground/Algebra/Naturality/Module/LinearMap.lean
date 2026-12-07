import Exact.Ground.Algebra.Naturality.Module.Core

open Exact.Ground.Order

universe u v w

/-!
# Exact.Ground.Algebra.Naturality.Module.LinearMap (Linear Transformations)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter VII.8 ("Linear Mappings and Transformations", pp. 177–183).
- **Role:** Bundled linear transformations preserving addition and scalar multiplication.
-/

namespace Exact.Ground.Algebra.Naturality

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} [Module R M] [Module R N]

/-- Bundled R-linear transformation between modules. -/
structure LinearMap (R : Type u) [CommRing R] (M : Type v) (N : Type w) [Module R M] [Module R N] where
  toFun : M → N
  map_add' : ∀ x y : M, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (r : R) (x : M), toFun (Module.smul r x) = Module.smul r (toFun x)

namespace LinearMap

theorem ext {f g : LinearMap R M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem map_add (f : LinearMap R M N) (x y : M) : f.toFun (x + y) = f.toFun x + f.toFun y :=
  f.map_add' x y

theorem map_smul (f : LinearMap R M N) (r : R) (x : M) :
    f.toFun (Module.smul r x) = Module.smul r (f.toFun x) :=
  f.map_smul' r x

end LinearMap

end Exact.Ground.Algebra.Naturality
