import Exact.Category.Core

universe v u

/-!
# Exact.Homological.Zero.Extrema (Initial and Terminal Objects)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21).

## Content
- `IsInitial I`: Computable initial object data (unique outgoing morphism).
- `IsTerminal T`: Computable terminal object data (unique incoming morphism).
- `toFromInitial`, `toToTerminal`: Computable canonical arrow projections.
- Uniqueness, endomorphism triviality, and computable unique isomorphisms.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- An object is initial if every object receives a unique morphism from it (Mac Lane I.5). -/
class IsInitial (I : C) where
  fromInitial (X : C) : I ⟶ X
  uniq_from {X : C} (f : I ⟶ X) : f = fromInitial X

/-- An object is terminal if it receives a unique morphism from every object (Mac Lane I.5). -/
class IsTerminal (T : C) where
  toTerminal (X : C) : X ⟶ T
  uniq_to {X : C} (f : X ⟶ T) : f = toTerminal X

/-- The unique morphism from an initial object to any object `X`. -/
def toFromInitial (I : C) [hI : IsInitial I] (X : C) : I ⟶ X :=
  hI.fromInitial X

/-- The unique morphism from any object `X` to a terminal object. -/
def toToTerminal (T : C) [hT : IsTerminal T] (X : C) : X ⟶ T :=
  hT.toTerminal X

theorem initial_hom_unique (I : C) [hI : IsInitial I] {X : C} (f g : I ⟶ X) : f = g :=
  (hI.uniq_from f).trans (hI.uniq_from g).symm

theorem terminal_hom_unique (T : C) [hT : IsTerminal T] {X : C} (f g : X ⟶ T) : f = g :=
  (hT.uniq_to f).trans (hT.uniq_to g).symm

/-- Any endomorphism of an initial object is the identity (Mac Lane I.5). -/
theorem initial_end_eq_id (I : C) [IsInitial I] (f : I ⟶ I) : f = 𝟙 I :=
  initial_hom_unique I f (𝟙 I)

/-- Any endomorphism of a terminal object is the identity (Mac Lane I.5). -/
theorem terminal_end_eq_id (T : C) [IsTerminal T] (f : T ⟶ T) : f = 𝟙 T :=
  terminal_hom_unique T f (𝟙 T)

/-- Any two initial objects are uniquely isomorphic (Mac Lane I.5). -/
def initialIso (I₁ I₂ : C) [IsInitial I₁] [IsInitial I₂] : Iso C I₁ I₂ where
  hom := toFromInitial I₁ I₂
  inv := toFromInitial I₂ I₁
  hom_inv_id := initial_end_eq_id I₁ (toFromInitial I₁ I₂ ≫ toFromInitial I₂ I₁)
  inv_hom_id := initial_end_eq_id I₂ (toFromInitial I₂ I₁ ≫ toFromInitial I₁ I₂)

/-- Any two terminal objects are uniquely isomorphic (Mac Lane I.5). -/
def terminalIso (T₁ T₂ : C) [IsTerminal T₁] [IsTerminal T₂] : Iso C T₁ T₂ where
  hom := toToTerminal T₂ T₁
  inv := toToTerminal T₁ T₂
  hom_inv_id := terminal_end_eq_id T₁ (toToTerminal T₂ T₁ ≫ toToTerminal T₁ T₂)
  inv_hom_id := terminal_end_eq_id T₂ (toToTerminal T₁ T₂ ≫ toToTerminal T₂ T₁)

end Exact
