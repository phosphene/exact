import Exact.Category.Core

universe v u

/-!
# Exact.Homological.Zero.Extrema (Initial and Terminal Objects)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21).

## Content
- `IsInitial I`: Universality of initial object (unique outgoing morphism).
- `IsTerminal T`: Universality of terminal object (unique incoming morphism).
- `toFromInitial`, `toToTerminal`: Canonical arrow selections via choice.
- Uniqueness and endomorphism triviality (`initial_end_eq_id`, `terminal_end_eq_id`).
- Unique isomorphisms between initial/terminal objects (`initialIso`, `terminalIso`).
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- An object is initial if every object receives a unique morphism from it (Mac Lane I.5). -/
class IsInitial (I : C) : Prop where
  exists_unique_from : ∀ (X : C), ∃ (f : I ⟶ X), ∀ (g : I ⟶ X), g = f

/-- An object is terminal if it receives a unique morphism from every object (Mac Lane I.5). -/
class IsTerminal (T : C) : Prop where
  exists_unique_to : ∀ (X : C), ∃ (f : X ⟶ T), ∀ (g : X ⟶ T), g = f

/-- The unique morphism from an initial object to any object `X`. -/
noncomputable def toFromInitial (I : C) [hI : IsInitial I] (X : C) : I ⟶ X :=
  (Classical.indefiniteDescription _ (hI.exists_unique_from X)).val

/-- The unique morphism from any object `X` to a terminal object. -/
noncomputable def toToTerminal (T : C) [hT : IsTerminal T] (X : C) : X ⟶ T :=
  (Classical.indefiniteDescription _ (hT.exists_unique_to X)).val

theorem initial_hom_unique (I : C) [hI : IsInitial I] {X : C} (f g : I ⟶ X) : f = g := by
  rcases hI.exists_unique_from X with ⟨u, hu⟩
  exact (hu f).trans (hu g).symm

theorem terminal_hom_unique (T : C) [hT : IsTerminal T] {X : C} (f g : X ⟶ T) : f = g := by
  rcases hT.exists_unique_to X with ⟨u, hu⟩
  exact (hu f).trans (hu g).symm

/-- Any endomorphism of an initial object is the identity (Mac Lane I.5). -/
theorem initial_end_eq_id (I : C) [IsInitial I] (f : I ⟶ I) : f = 𝟙 I :=
  initial_hom_unique I f (𝟙 I)

/-- Any endomorphism of a terminal object is the identity (Mac Lane I.5). -/
theorem terminal_end_eq_id (T : C) [IsTerminal T] (f : T ⟶ T) : f = 𝟙 T :=
  terminal_hom_unique T f (𝟙 T)

/-- Any two initial objects are uniquely isomorphic (Mac Lane I.5). -/
noncomputable def initialIso (I₁ I₂ : C) [IsInitial I₁] [IsInitial I₂] : Iso C I₁ I₂ where
  hom := toFromInitial I₁ I₂
  inv := toFromInitial I₂ I₁
  hom_inv_id := initial_end_eq_id I₁ (toFromInitial I₁ I₂ ≫ toFromInitial I₂ I₁)
  inv_hom_id := initial_end_eq_id I₂ (toFromInitial I₂ I₁ ≫ toFromInitial I₁ I₂)

/-- Any two terminal objects are uniquely isomorphic (Mac Lane I.5). -/
noncomputable def terminalIso (T₁ T₂ : C) [IsTerminal T₁] [IsTerminal T₂] : Iso C T₁ T₂ where
  hom := toToTerminal T₂ T₁
  inv := toToTerminal T₁ T₂
  hom_inv_id := terminal_end_eq_id T₁ (toToTerminal T₂ T₁ ≫ toToTerminal T₁ T₂)
  inv_hom_id := terminal_end_eq_id T₂ (toToTerminal T₁ T₂ ≫ toToTerminal T₂ T₁)

end Exact
