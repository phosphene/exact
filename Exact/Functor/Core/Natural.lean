import Exact.Category.Core
import Exact.Functor.Core.Prefunctor

universe v1 v2 u1 u2

/-!
# Exact.Functor.Core.Natural (Natural Transformations and Naturality)

## Conceptual Genealogy
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter VII.8 (canonical map into double dual).
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 5 ("Natural Equivalence of Functors", pp. 248–251).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter I.4.

## Methodological Decomposition
Layer 5e & 5f: Decoupled naturality condition and bundled natural transformations:
- `IsNatural`: $F(f) ≫ \alpha_Y = \alpha_X ≫ G(f)$.
- `NatTrans`: Component family with naturality condition.
-/

namespace Exact

section Naturality

variable {C : Type u1} {D : Type u2} [Quiver.{v1} C] [Quiver.{v2} D] [HasComp.{v2} D]

/-- Layer 5e: Naturality condition decoupled from component data. -/
class IsNatural (F G : Prefunctor C D) (app : (X : C) → (F.obj X ⟶ G.obj X)) : Prop where
  naturality {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ app Y = app X ≫ G.map f

/-- Layer 5f: Natural Transformation between Prefunctors. -/
structure NatTrans (F G : Prefunctor C D) where
  app (X : C) : F.obj X ⟶ G.obj X
  naturality {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ app Y = app X ≫ G.map f

end Naturality

end Exact
