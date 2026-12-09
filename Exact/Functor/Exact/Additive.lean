import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

universe v1 v2 u1 u2

/-!
# Exact.Functor.Exact.Additive (Additive Functors on Preadditive Categories)

## Conceptual Genealogy
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.1 ("Additive Categories", p. 194).
- Saunders Mac Lane (1963), *Homology*, Chapter II ("Additive Categories").

## Content
A functor between preadditive categories is **additive** if it preserves morphism addition.
-/

namespace Exact.Functor.Exact

open Exact
open Preadditive

/-- A functor between preadditive categories is additive if it preserves morphism addition. -/
class IsAdditive {C : Type u1} [Category.{v1} C] [Preadditive C]
    {D : Type u2} [Category.{v2} D] [Preadditive D]
    (F : Functor C D) : Prop where
  map_add {X Y : C} (f g : X ⟶ Y) : F.map (f + g) = F.map f + F.map g

theorem map_zero {C : Type u1} [Category.{v1} C] [Preadditive C]
    {D : Type u2} [Category.{v2} D] [Preadditive D]
    (F : Functor C D) [hF : IsAdditive F] {X Y : C} :
    F.map (0 : X ⟶ Y) = (0 : F.obj X ⟶ F.obj Y) := by
  have h : F.map (0 + 0 : X ⟶ Y) = F.map 0 + F.map 0 := hF.map_add 0 0
  rw [zero_add'] at h
  have h2 := congrArg (fun z => -(F.map (0 : X ⟶ Y)) + z) h
  rw [← add_assoc', add_left_neg', zero_add'] at h2
  exact h2.symm

end Exact.Functor.Exact
