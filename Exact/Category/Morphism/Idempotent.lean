import Exact.Category.Core

universe v u

/-!
# Exact.Category.Morphism.Idempotent (Idempotent Arrows and Splitting)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21).

## Content
- `IsIdempotent`: An arrow `e : A ⟶ A` with `e ≫ e = e`.
- `SplitsIdempotent`: Splitting data $e = g ≫ h$ with $h ≫ g = 𝟙$.
- `idempotent_of_splits`: Proof that any split arrow is idempotent.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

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

/-- If an arrow splits through a retraction, it is idempotent (Mac Lane I.5, p. 20). -/
theorem idempotent_of_splits {A : C} (e : A ⟶ A) (s : SplitsIdempotent e) : IsIdempotent e where
  idem := by
    rw [s.split_eq]
    calc
      (s.g ≫ s.h) ≫ (s.g ≫ s.h) = s.g ≫ (s.h ≫ (s.g ≫ s.h)) := by rw [IsAssociative.assoc]
      _ = s.g ≫ ((s.h ≫ s.g) ≫ s.h) := by rw [← IsAssociative.assoc s.h s.g s.h]
      _ = s.g ≫ (𝟙 s.mid ≫ s.h) := by rw [s.id_eq]
      _ = s.g ≫ s.h := by rw [IsLeftUnital.id_comp]

end Exact
