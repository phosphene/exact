import Exact.Category.Core

universe v u

/-!
# Exact.Category.Morphism.Composition (Morphism Composition Properties)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21).

## Content
- Monic cancellation under composition:
  - `mono_comp`: Composition of monics is monic.
  - `mono_first_of_comp_mono`: If $f ≫ g$ is monic, $f$ is monic.
- Epic cancellation under composition:
  - `epi_comp`: Composition of epics is epic.
  - `epi_second_of_comp_epi`: If $f ≫ g$ is epic, $g$ is epic.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- The composition of two monomorphisms is a monomorphism (Mac Lane I.5). -/
instance mono_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) [hf : IsMono f] [hg : IsMono g] :
    IsMono (f ≫ g) where
  cancel_left {Z} u v hEq := by
    have h1 : (u ≫ f) ≫ g = (v ≫ f) ≫ g := by
      rw [IsAssociative.assoc, IsAssociative.assoc]
      exact hEq
    have h2 : u ≫ f = v ≫ f := hg.cancel_left (u ≫ f) (v ≫ f) h1
    exact hf.cancel_left u v h2

/-- The composition of two epimorphisms is an epimorphism (Mac Lane I.5). -/
instance epi_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) [hf : IsEpi f] [hg : IsEpi g] :
    IsEpi (f ≫ g) where
  cancel_right {Z} u v hEq := by
    have h1 : f ≫ (g ≫ u) = f ≫ (g ≫ v) := by
      rw [← IsAssociative.assoc, ← IsAssociative.assoc]
      exact hEq
    have h2 : g ≫ u = g ≫ v := hf.cancel_right (g ≫ u) (g ≫ v) h1
    exact hg.cancel_right u v h2

/-- If `f ≫ g` is monic, then `f` is monic (Mac Lane I.5). -/
theorem mono_first_of_comp_mono {A B D : C} (f : A ⟶ B) (g : B ⟶ D) [hm : IsMono (f ≫ g)] :
    IsMono f where
  cancel_left {Z} u v hEq := by
    have h : u ≫ (f ≫ g) = v ≫ (f ≫ g) := by
      rw [← IsAssociative.assoc, ← IsAssociative.assoc, hEq]
    exact hm.cancel_left u v h

/-- If `f ≫ g` is epic, then `g` is epic (Mac Lane I.5). -/
theorem epi_second_of_comp_epi {A B D : C} (f : A ⟶ B) (g : B ⟶ D) [he : IsEpi (f ≫ g)] :
    IsEpi g where
  cancel_right {Z} u v hEq := by
    have h : (f ≫ g) ≫ u = (f ≫ g) ≫ v := by
      rw [IsAssociative.assoc, IsAssociative.assoc, hEq]
    exact he.cancel_right u v h

end Exact
