import Exact.Category.Core

universe v1 v2 u1 u2

/-!
# Exact.Functor.Core.Prefunctor (Quiver Morphisms / Prefunctors)

## Conceptual Genealogy
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter XI.2 ("Isotone Maps").
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 3 ("Functors", pp. 241–244).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter I.3.

## Methodological Decomposition
Layer 5a: Morphism of Quivers (raw graph map / prefunctor data) unbundled from
algebraic preservation laws:
- Object function `obj : C → D`.
- Arrow mapping `map : (X ⟶ Y) → (obj X ⟶ obj Y)`.
-/

namespace Exact

section PrefunctorDef

variable {C : Type u1} {D : Type u2} [Quiver.{v1} C] [Quiver.{v2} D]

/-- Layer 5a: Morphism of Quivers (raw graph map / prefunctor data). -/
structure Prefunctor (C : Type u1) (D : Type u2) [Quiver.{v1} C] [Quiver.{v2} D] where
  obj : C → D
  map {X Y : C} : (X ⟶ Y) → (obj X ⟶ obj Y)

end PrefunctorDef

end Exact
