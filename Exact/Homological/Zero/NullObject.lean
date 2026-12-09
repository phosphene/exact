import Exact.Category.Core
import Exact.Homological.Zero.Extrema

universe v u

/-!
# Exact.Homological.Zero.NullObject (Null Objects and Induced Zero Arrows)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
- Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21)
- Chapter VIII.1 ("Kernels and Cokernels", p. 190)

## Content
- `IsZeroObject Z`: An object that is both initial and terminal.
- `zeroObjectIso`: Canonical unique isomorphism between zero objects.
- `zeroArrowThrough Z A B`: Morphism $A ⟶ Z ⟶ B$ factoring through a chosen zero object.
- `zero_arrow_independent`: Proof that $A ⟶ Z ⟶ B$ is strictly independent of the choice of $Z$.
- `HasZeroObject C`: Class specifying a distinguished zero object in $C$.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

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

end Exact
