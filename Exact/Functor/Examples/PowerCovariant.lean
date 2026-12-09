import Exact.Category.Core
import Exact.Category.TypeCat
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

open Exact

universe u

/-!
# Exact.Functor.Examples.PowerCovariant (The Covariant Power Functor P⁺)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Examples of Functors", p. 243).
- Direct image functor $P^+ : \mathbf{Type} \⥤ \mathbf{Type}$ sending $S \mapsto \mathcal{P}(S)$
  and $f \mapsto (A \mapsto f(A) = \{ y \mid \exists x \in A, f(x) = y \})$.
-/

namespace Exact.Functor.Examples

/-- Direct image mapping on subsets: P⁺(f)(A) = { y | ∃ x ∈ A, f x = y }. -/
def powerCovMap {X Y : Type u} (f : X ⟶ Y) (A : X → Prop) : Y → Prop :=
  fun y => ∃ x, A x ∧ f x = y

theorem powerCovMap_id (X : Type u) :
    powerCovMap (𝟙 X) = (𝟙 (X → Prop) : (X → Prop) ⟶ (X → Prop)) := by
  funext A
  funext y
  dsimp [powerCovMap, HasId.id]
  apply propext
  constructor
  · rintro ⟨x, hA, rfl⟩; exact hA
  · intro hA; exact ⟨y, hA, rfl⟩

theorem powerCovMap_comp {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    powerCovMap (f ≫ g) = (powerCovMap f ≫ powerCovMap g : (X → Prop) ⟶ (Z → Prop)) := by
  funext A
  funext z
  dsimp [powerCovMap, HasComp.comp]
  apply propext
  constructor
  · rintro ⟨x, hA, rfl⟩
    exact ⟨f x, ⟨x, hA, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨x, hA, rfl⟩, rfl⟩
    exact ⟨x, hA, rfl⟩

/-- The covariant power functor P⁺ : Type u ⥤ Type u (EM45 §4, p. 243). -/
def powerCovFunctor : Functor (Type u) (Type u) where
  obj X := X → Prop
  map f := powerCovMap f
  map_id X := powerCovMap_id X
  map_comp f g := powerCovMap_comp f g

end Exact.Functor.Examples
