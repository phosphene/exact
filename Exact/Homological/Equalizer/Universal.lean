import Exact.Category.Core

universe v u

/-!
# Exact.Homological.Equalizer.Universal (Universal Properties of Equalizers & Coequalizers)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter III.4 ("Equalizers", pp. 65–68) & Chapter VIII.1 ("Kernels and Cokernels", p. 191).

## Content
- `IsEqualizer e f g`: Limit cone of a parallel pair `f, g : X ⟶ Y`.
- `IsCoequalizer c f g`: Colimit cone of a parallel pair `f, g : X ⟶ Y`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- The universal property of an Equalizer of parallel morphisms `f, g : X ⟶ Y`. -/
structure IsEqualizer {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y) where
  equalize : e ≫ f = e ≫ g
  lift {W : C} (h : W ⟶ X) (hEq : h ≫ f = h ≫ g) : W ⟶ E
  lift_comm {W : C} (h : W ⟶ X) (hEq : h ≫ f = h ≫ g) : lift h hEq ≫ e = h
  uniq {W : C} (h : W ⟶ X) (hEq : h ≫ f = h ≫ g) (l : W ⟶ E) :
    l ≫ e = h → l = lift h hEq

/-- The universal property of a Coequalizer of parallel morphisms `f, g : X ⟶ Y`. -/
structure IsCoequalizer {X Y Q : C} (f g : X ⟶ Y) (q : Y ⟶ Q) where
  coequalize : f ≫ q = g ≫ q
  desc {Z : C} (h : Y ⟶ Z) (hEq : f ≫ h = g ≫ h) : Q ⟶ Z
  desc_comm {Z : C} (h : Y ⟶ Z) (hEq : f ≫ h = g ≫ h) : q ≫ desc h hEq = h
  uniq {Z : C} (h : Y ⟶ Z) (hEq : f ≫ h = g ≫ h) (d : Q ⟶ Z) :
    q ≫ d = h → d = desc h hEq

end Exact
