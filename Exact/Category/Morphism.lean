import Exact.Category.Core

universe v u

/-!
# Exact.Morphism (Monics, Epis, Sections, Retractions, and Idempotents)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21).

> *"In categorical treatments many properties ordinarily formulated by means of elements
> (elements of a set or of a group) are instead formulated in terms of arrows...
> We now formulate a few more instances of such methods of 'doing without elements'."*

## Mathematical Content
1. **Invertible Arrows (`Iso`):** Arrows with two-sided inverse `e ≫ e' = 𝟙, e' ≫ e = 𝟙`.
2. **Left/Right Inverses (§ I.5):**
   - **Retraction (Left Inverse):** For `f : A ⟶ B`, a retraction is `r : B ⟶ A` with `f ≫ r = 𝟙 A`.
   - **Section (Right Inverse):** For `f : A ⟶ B`, a section is `s : B ⟶ A` with `s ≫ f = 𝟙 B`.
3. **Monic and Epic Arrows (§ I.5):**
   - `IsMono f`: Left-cancellable (`g ≫ f = h ≫ f → g = h`).
   - `IsEpi f`: Right-cancellable (`f ≫ g = f ≫ h → g = h`).
4. **Fundamental Theorems (§ I.5):**
   - Every arrow with a left inverse (split monic) is monic (`mono_of_left_inverse`).
   - Every arrow with a right inverse (split epi) is epic (`epi_of_right_inverse`).
   - Monics are stable under composition (`mono_comp`).
   - Epics are stable under composition (`epi_comp`).
   - If `f ≫ g` is monic, then `f` is monic (`mono_first_of_comp_mono`).
   - If `f ≫ g` is epic, then `g` is epic (`epi_second_of_comp_epi`).
5. **Idempotents & Splitting (§ I.5, p. 20):**
   - `IsIdempotent e`: `e ≫ e = e`.
   - `SplitsIdempotent e`: `∃ g h, e = g ≫ h ∧ h ≫ g = 𝟙`.
   - Theorem: If `e` splits, then `e` is idempotent (`idempotent_of_splits`).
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

/-- **Theorem (Mac Lane I.5, p. 19):**
    Any arrow with a left inverse is necessarily monic. -/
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

/-- **Theorem (Mac Lane I.5, p. 19):**
    Any arrow with a right inverse is necessarily epic. -/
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

/-- An arrow is idempotent if `e ≫ e = e` (Mac Lane I.5, p. 20). -/
class IsIdempotent {A : C} (e : A ⟶ A) : Prop where
  idem : e ≫ e = e

/-- An idempotent `e : A ⟶ A` splits if `e = g ≫ h` and `h ≫ g = 𝟙` (Mac Lane I.5, p. 20). -/
structure SplitsIdempotent {A : C} (e : A ⟶ A) where
  mid : C
  g : A ⟶ mid
  h : mid ⟶ A
  split_eq : e = g ≫ h
  id_eq : h ≫ g = 𝟙 mid

/-- **Theorem (Mac Lane I.5, p. 20):**
    If an arrow splits through a retraction, it is idempotent. -/
theorem idempotent_of_splits {A : C} (e : A ⟶ A) (s : SplitsIdempotent e) : IsIdempotent e where
  idem := by
    rw [s.split_eq]
    calc
      (s.g ≫ s.h) ≫ (s.g ≫ s.h) = s.g ≫ (s.h ≫ (s.g ≫ s.h)) := by rw [IsAssociative.assoc]
      _ = s.g ≫ ((s.h ≫ s.g) ≫ s.h) := by rw [← IsAssociative.assoc s.h s.g s.h]
      _ = s.g ≫ (𝟙 s.mid ≫ s.h) := by rw [s.id_eq]
      _ = s.g ≫ s.h := by rw [IsLeftUnital.id_comp]

end Exact
