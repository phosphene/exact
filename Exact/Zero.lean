import Exact.Category

universe v u

/-!
# Exact.Zero (Null Objects & Zero Morphisms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.5 ("Initial and Terminal Objects") and
Chapter VIII.1 ("Kernels and Cokernels", p. 190).

## Mathematical Structure
An object `z : C` is a **null object** (or zero object) if it is both initial and terminal:
for every object `a : C`, there is a unique morphism `a ⟶ z` and a unique morphism `z ⟶ a`.

From a zero object, for any two objects `a, b : C`, the composite:
`a ⟶ z ⟶ b`
is uniquely determined and defines the canonical **zero morphism** `0 : a ⟶ b`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- An object is initial if every object receives a unique morphism from it. -/
class IsInitial (I : C) : Prop where
  exists_unique_from : ∀ (X : C), ∃ (f : I ⟶ X), ∀ (g : I ⟶ X), g = f

/-- An object is terminal if it receives a unique morphism from every object. -/
class IsTerminal (T : C) : Prop where
  exists_unique_to : ∀ (X : C), ∃ (f : X ⟶ T), ∀ (g : X ⟶ T), g = f

/-- A null object (or zero object) is both initial and terminal (Mac Lane VIII.1). -/
class IsZeroObject (Z : C) : Prop extends IsInitial Z, IsTerminal Z

/-- A category has a zero object if there exists a distinguished object with `IsZeroObject`. -/
class HasZeroObject (C : Type u) [Category.{v} C] where
  zero : C
  is_zero : IsZeroObject zero

/-- In a category with zero morphisms, every hom-set has a distinguished zero morphism `0 : a ⟶ b`. -/
class HasZeroMorphisms (C : Type u) [Category.{v} C] where
  zeroMap (X Y : C) : X ⟶ Y
  comp_zero {X Y Z : C} (f : X ⟶ Y) : f ≫ zeroMap Y Z = zeroMap X Z
  zero_comp {X Y Z : C} (g : Y ⟶ Z) : zeroMap X Y ≫ g = zeroMap X Z

scoped notation "𝟘" => HasZeroMorphisms.zeroMap

/-- Any category with a chosen zero object canonically induces zero morphisms. -/
@[instance_reducible]
noncomputable def zeroMorphismsOfZeroObject [hZ : HasZeroObject C] : HasZeroMorphisms C where
  zeroMap X Y :=
    let f : X ⟶ hZ.zero := (Classical.indefiniteDescription _ (hZ.is_zero.toIsTerminal.exists_unique_to X)).val
    let g : hZ.zero ⟶ Y := (Classical.indefiniteDescription _ (hZ.is_zero.toIsInitial.exists_unique_from Y)).val
    f ≫ g
  comp_zero {X Y Z} f := by
    dsimp
    have hTerm : ∀ (a : X ⟶ hZ.zero) (b : X ⟶ hZ.zero), a = b := by
      intro a b
      rcases (hZ.is_zero.toIsTerminal.exists_unique_to X) with ⟨u, hu⟩
      have ha := hu a
      have hb := hu b
      exact ha.trans hb.symm
    rw [← IsAssociative.assoc]
    congr 1
    apply hTerm
  zero_comp {X Y Z} g := by
    dsimp
    have hInit : ∀ (a : hZ.zero ⟶ Z) (b : hZ.zero ⟶ Z), a = b := by
      intro a b
      rcases (hZ.is_zero.toIsInitial.exists_unique_from Z) with ⟨u, hu⟩
      have ha := hu a
      have hb := hu b
      exact ha.trans hb.symm
    rw [IsAssociative.assoc]
    congr 1
    apply hInit

end Exact
