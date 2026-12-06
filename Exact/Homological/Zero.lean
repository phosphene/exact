import Exact.Category.Core

universe v u

/-!
# Exact.Zero (Null Objects & Zero Morphisms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
- Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21)
- Chapter VIII.1 ("Kernels and Cokernels", p. 190)

> *"Recall (§ I.5) that a null object z in a category is an object which is both initial
> and terminal. If C has a null object, then to any a, b ∈ C the unique arrows a ⟶ z
> and z ⟶ b have a composite 0 = 0_{b,a} : a ⟶ b called the zero arrow from a to b.
> Any composite with one factor a zero is itself a zero arrow. The null object is
> unique up to isomorphism, and the notion of zero arrow is independent of the choice
> of the null."* (CWM VIII.1, p. 190)

## Mathematical Structure
1. `IsInitial I`: For all `X`, `∃! f : I ⟶ X`.
2. `IsTerminal T`: For all `X`, `∃! f : X ⟶ T`.
3. `IsZeroObject Z`: `Z` is both initial and terminal.
4. **Theorems (Mac Lane I.5):**
   - Endomorphisms of a terminal (or initial) object are trivial: `f : T ⟶ T` implies `f = 𝟙 T`.
   - Any two terminal objects are uniquely isomorphic.
   - Any two initial objects are uniquely isomorphic.
   - Any two zero objects are uniquely isomorphic (`zeroObjectIso`).
   - The composite `A ⟶ z ⟶ B` is independent of the choice of null object `z` (`zero_arrow_independent`).
   - Zero absorption laws: `f ≫ 0 = 0` and `0 ≫ g = 0` derived purely from universality of `z`.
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

/-- A null object (or zero object) is both initial and terminal (Mac Lane I.5, VIII.1). -/
class IsZeroObject (Z : C) : Prop extends IsInitial Z, IsTerminal Z

/-- Any two zero objects are uniquely isomorphic (Mac Lane I.5). -/
noncomputable def zeroObjectIso (Z₁ Z₂ : C) [IsZeroObject Z₁] [IsZeroObject Z₂] : Iso C Z₁ Z₂ :=
  initialIso Z₁ Z₂

/-- The zero arrow between `A` and `B` induced by a chosen zero object `Z` (Mac Lane I.5). -/
noncomputable def zeroArrowThrough (Z : C) [IsZeroObject Z] (A B : C) : A ⟶ B :=
  toToTerminal Z A ≫ toFromInitial Z B

/-- **Independence Theorem (Mac Lane VIII.1, p. 190):**
    The zero arrow `A ⟶ B` is strictly independent of the choice of null object. -/
theorem zero_arrow_independent (Z₁ Z₂ : C) [IsZeroObject Z₁] [IsZeroObject Z₂] (A B : C) :
    zeroArrowThrough Z₁ A B = zeroArrowThrough Z₂ A B := by
  dsimp [zeroArrowThrough]
  have hTerm : toToTerminal Z₁ A ≫ toToTerminal Z₂ Z₁ = toToTerminal Z₂ A :=
    terminal_hom_unique Z₂ (toToTerminal Z₁ A ≫ toToTerminal Z₂ Z₁) (toToTerminal Z₂ A)
  have hInit : toToTerminal Z₂ Z₁ ≫ toFromInitial Z₂ B = toFromInitial Z₁ B :=
    initial_hom_unique Z₁ (toToTerminal Z₂ Z₁ ≫ toFromInitial Z₂ B) (toFromInitial Z₁ B)
  calc
    toToTerminal Z₁ A ≫ toFromInitial Z₁ B
      = toToTerminal Z₁ A ≫ (toToTerminal Z₂ Z₁ ≫ toFromInitial Z₂ B) := by rw [hInit]
    _ = (toToTerminal Z₁ A ≫ toToTerminal Z₂ Z₁) ≫ toFromInitial Z₂ B := by rw [← IsAssociative.assoc]
    _ = toToTerminal Z₂ A ≫ toFromInitial Z₂ B := by rw [hTerm]

/-- A category has a zero object if there exists a distinguished object with `IsZeroObject`. -/
class HasZeroObject (C : Type u) [Category.{v} C] where
  zero : C
  is_zero : IsZeroObject zero

instance (C : Type u) [Category.{v} C] [hZ : HasZeroObject C] : IsZeroObject hZ.zero :=
  hZ.is_zero

/-- In a category with zero morphisms, every hom-set has a distinguished zero morphism `0 : a ⟶ b`. -/
class HasZeroMorphisms (C : Type u) [Category.{v} C] where
  zeroMap (X Y : C) : X ⟶ Y
  comp_zero {X Y Z : C} (f : X ⟶ Y) : f ≫ zeroMap Y Z = zeroMap X Z
  zero_comp {X Y Z : C} (g : Y ⟶ Z) : zeroMap X Y ≫ g = zeroMap X Z

scoped notation "𝟘" => HasZeroMorphisms.zeroMap

/-- Any category with a chosen zero object canonically induces zero morphisms (Mac Lane I.5, VIII.1). -/
@[instance_reducible]
noncomputable def zeroMorphismsOfZeroObject [hZ : HasZeroObject C] : HasZeroMorphisms C where
  zeroMap X Y := zeroArrowThrough hZ.zero X Y
  comp_zero {X Y Z} f := by
    dsimp [zeroArrowThrough]
    rw [← IsAssociative.assoc]
    have hTerm : f ≫ toToTerminal hZ.zero Y = toToTerminal hZ.zero X :=
      terminal_hom_unique hZ.zero (f ≫ toToTerminal hZ.zero Y) (toToTerminal hZ.zero X)
    rw [hTerm]
  zero_comp {X Y Z} g := by
    dsimp [zeroArrowThrough]
    rw [IsAssociative.assoc]
    have hInit : toFromInitial hZ.zero Y ≫ g = toFromInitial hZ.zero Z :=
      initial_hom_unique hZ.zero (toFromInitial hZ.zero Y ≫ g) (toFromInitial hZ.zero Z)
    rw [hInit]

end Exact
