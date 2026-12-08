import Exact.Category.Core

universe v u

/-!
# Exact.Category.Morphism.Split (Split Monomorphisms and Epimorphisms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21).

## Content
- `HasLeftInverse`: Retraction data $r : B ⟶ A$ with $f ≫ r = 𝟙 A$.
- `HasRightInverse`: Section data $s : B ⟶ A$ with $s ≫ f = 𝟙 B$.
- `IsSplitMono`: Propositional existence of left inverse.
- `IsSplitEpi`: Propositional existence of right inverse.
- Fundamental theorems:
  - Left inverse implies monic (`mono_of_left_inverse`).
  - Right inverse implies epic (`epi_of_right_inverse`).
  - Split mono is mono (`mono_of_split_mono`).
  - Split epi is epi (`epi_of_split_epi`).
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- A retraction (left inverse in diagrammatic order) for `f : A ⟶ B` (Mac Lane I.5, p. 19). -/
class HasLeftInverse {A B : C} (f : A ⟶ B) where
  inv_arrow : B ⟶ A
  inv_comp : f ≫ inv_arrow = 𝟙 A

/-- A section (right inverse in diagrammatic order) for `f : A ⟶ B` (Mac Lane I.5, p. 19). -/
class HasRightInverse {A B : C} (f : A ⟶ B) where
  inv_arrow : B ⟶ A
  comp_inv : inv_arrow ≫ f = 𝟙 B

/-- An arrow is a split monomorphism if it has a left inverse (Mac Lane I.5). -/
class IsSplitMono {A B : C} (f : A ⟶ B) : Prop where
  exists_left_inv : ∃ (r : B ⟶ A), f ≫ r = 𝟙 A

/-- An arrow is a split epimorphism if it has a right inverse (Mac Lane I.5). -/
class IsSplitEpi {A B : C} (f : A ⟶ B) : Prop where
  exists_right_inv : ∃ (s : B ⟶ A), s ≫ f = 𝟙 B

/-- Any arrow with a left inverse is necessarily monic (Mac Lane I.5, p. 19). -/
theorem mono_of_left_inverse {A B : C} (f : A ⟶ B) (r : B ⟶ A) (hr : f ≫ r = 𝟙 A) : IsMono f where
  cancel_left {Z} g h hEq := by
    calc
      g = g ≫ 𝟙 A := (IsRightUnital.comp_id g).symm
      _ = g ≫ (f ≫ r) := by rw [hr]
      _ = (g ≫ f) ≫ r := by rw [← IsAssociative.assoc]
      _ = (h ≫ f) ≫ r := by rw [hEq]
      _ = h ≫ (f ≫ r) := by rw [IsAssociative.assoc]
      _ = h ≫ 𝟙 A := by rw [hr]
      _ = h := by rw [IsRightUnital.comp_id]

/-- Every split monic is monic (Mac Lane I.5). -/
instance (priority := 100) mono_of_split_mono {A B : C} (f : A ⟶ B) [h : IsSplitMono f] : IsMono f := by
  rcases h.exists_left_inv with ⟨r, hr⟩
  exact mono_of_left_inverse f r hr

/-- Any arrow with a right inverse is necessarily epic (Mac Lane I.5, p. 19). -/
theorem epi_of_right_inverse {A B : C} (f : A ⟶ B) (s : B ⟶ A) (hs : s ≫ f = 𝟙 B) : IsEpi f where
  cancel_right {Z} g h hEq := by
    calc
      g = 𝟙 B ≫ g := (IsLeftUnital.id_comp g).symm
      _ = (s ≫ f) ≫ g := by rw [hs]
      _ = s ≫ (f ≫ g) := by rw [IsAssociative.assoc]
      _ = s ≫ (f ≫ h) := by rw [hEq]
      _ = (s ≫ f) ≫ h := by rw [← IsAssociative.assoc]
      _ = 𝟙 B ≫ h := by rw [hs]
      _ = h := by rw [IsLeftUnital.id_comp]

/-- Every split epi is epic (Mac Lane I.5). -/
instance (priority := 100) epi_of_split_epi {A B : C} (f : A ⟶ B) [h : IsSplitEpi f] : IsEpi f := by
  rcases h.exists_right_inv with ⟨s, hs⟩
  exact epi_of_right_inverse f s hs

end Exact
