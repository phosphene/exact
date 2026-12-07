import Exact.Ground.Algebra.Naturality.Module.LinearMap

open Exact.Ground.Order

universe u v w z y

/-!
# Exact.Ground.Algebra.Naturality.Module.Category (Algebra of Linear Mappings)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter VII.8 ("Linear Mappings and Transformations", pp. 177–183);
  Samuel Eilenberg & Saunders Mac Lane (1945), §1–2 (Algebra of mappings, pp. 237–241).
- **Role:** Identity, composition, associativity, and unitality for linear transformations.
-/

namespace Exact.Ground.Algebra.Naturality

section Mappings

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} {P : Type z} {Q : Type y}
variable [Module R M] [Module R N] [Module R P] [Module R Q]

/-- Identity linear transformation. -/
def idLinear (R : Type u) [CommRing R] (M : Type v) [Module R M] : LinearMap R M M where
  toFun := fun x => x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Composition of linear transformations. -/
def compLinear (g : LinearMap R N P) (f : LinearMap R M N) : LinearMap R M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_add' := fun x y => by rw [f.map_add, g.map_add]
  map_smul' := fun r x => by rw [f.map_smul, g.map_smul]

/-- Associativity of linear transformation composition. -/
theorem comp_assoc (h : LinearMap R P Q) (g : LinearMap R N P) (f : LinearMap R M N) :
    compLinear (compLinear h g) f = compLinear h (compLinear g f) :=
  rfl

/-- Left unitality of composition with identity. -/
theorem id_comp (f : LinearMap R M N) : compLinear (idLinear R N) f = f := by
  apply LinearMap.ext; intro x; rfl

/-- Right unitality of composition with identity. -/
theorem comp_id (f : LinearMap R M N) : compLinear f (idLinear R M) = f := by
  apply LinearMap.ext; intro x; rfl

end Mappings

end Exact.Ground.Algebra.Naturality
