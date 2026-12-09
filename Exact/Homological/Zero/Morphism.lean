import Exact.Category.Core
import Exact.Homological.Zero.NullObject

universe v u

/-!
# Exact.Homological.Zero.Morphism (Zero Morphisms and Induced Structure)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21) & VIII.1 ("Kernels and Cokernels", p. 190).

## Content
- `HasZeroMorphisms C`: Category with distinguished zero arrows absorbing composition.
- Notation `𝟘` for `zeroMap`.
- `zeroMorphismsOfZeroObject`: Any category with a zero object induces zero morphisms.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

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
