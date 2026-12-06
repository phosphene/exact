import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Preadditive

universe v u

/-!
# Exact.Biproduct (Binary Biproducts & Mac Lane's Biproduct Theorem)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.2 ("Additive Categories", pp. 194–198).
Saunders Mac Lane (1963), *Homology*, Chapter IX.1 ("Additive Categories").

## Mathematical Content
In an `Ab`-category (preadditive category) `C`, a **biproduct diagram**
for two objects `A` and `B` is a diagram consisting of an object `c`,
projections `p₁ : c ⟶ A`, `p₂ : c ⟶ B`, and injections `i₁ : A ⟶ c`, `i₂ : B ⟶ c`
satisfying Mac Lane's internal equations (CWM VIII.2 (2)):
1. `i₁ ≫ p₁ = 𝟙 A`
2. `i₂ ≫ p₂ = 𝟙 B`
3. `p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 c`

### Mac Lane's Theorem 2 (The Biproduct Theorem):
1. **Orthogonality is Derived:**
   The cross-relations `i₁ ≫ p₂ = 0` and `i₂ ≫ p₁ = 0` follow purely from
   the additive identity `p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 c` by subtraction.
2. **Internal to External Product:**
   `c` with projections `p₁` and `p₂` is a categorical **product** of `A` and `B`.
   Any pair of arrows `f₁ : D ⟶ A` and `f₂ : D ⟶ B` lifts uniquely to:
   `h = f₁ ≫ i₁ + f₂ ≫ i₂ : D ⟶ c`.
3. **Internal to External Coproduct:**
   `c` with injections `i₁` and `i₂` is a categorical **coproduct** of `A` and `B`.
   Any pair of arrows `g₁ : A ⟶ Z` and `g₂ : B ⟶ Z` descends uniquely to:
   `k = p₁ ≫ g₁ + p₂ ≫ g₂ : c ⟶ Z`.
4. **Equivalence:**
   Two objects in an `Ab`-category have a product if and only if they have a coproduct,
   if and only if they have a biproduct.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C]

/-- The universal property of a categorical binary product of `A` and `B`. -/
structure IsProduct (A B : C) (P : C) (p₁ : P ⟶ A) (p₂ : P ⟶ B) where
  lift {D : C} (f₁ : D ⟶ A) (f₂ : D ⟶ B) : D ⟶ P
  lift_p₁ {D : C} (f₁ : D ⟶ A) (f₂ : D ⟶ B) : lift f₁ f₂ ≫ p₁ = f₁
  lift_p₂ {D : C} (f₁ : D ⟶ A) (f₂ : D ⟶ B) : lift f₁ f₂ ≫ p₂ = f₂
  uniq {D : C} (f₁ : D ⟶ A) (f₂ : D ⟶ B) (h : D ⟶ P) :
    h ≫ p₁ = f₁ → h ≫ p₂ = f₂ → h = lift f₁ f₂

/-- The universal property of a categorical binary coproduct of `A` and `B`. -/
structure IsCoproduct (A B : C) (Q : C) (i₁ : A ⟶ Q) (i₂ : B ⟶ Q) where
  desc {Z : C} (g₁ : A ⟶ Z) (g₂ : B ⟶ Z) : Q ⟶ Z
  i₁_desc {Z : C} (g₁ : A ⟶ Z) (g₂ : B ⟶ Z) : i₁ ≫ desc g₁ g₂ = g₁
  i₂_desc {Z : C} (g₁ : A ⟶ Z) (g₂ : B ⟶ Z) : i₂ ≫ desc g₁ g₂ = g₂
  uniq {Z : C} (g₁ : A ⟶ Z) (g₂ : B ⟶ Z) (k : Q ⟶ Z) :
    i₁ ≫ k = g₁ → i₂ ≫ k = g₂ → k = desc g₁ g₂

section PreadditiveBiproduct

variable [Preadditive C]

/-- Mac Lane's internal biproduct diagram in a preadditive category (CWM VIII.2 (2)). -/
structure Biproduct (A B : C) where
  pt : C
  p₁ : pt ⟶ A
  p₂ : pt ⟶ B
  i₁ : A ⟶ pt
  i₂ : B ⟶ pt
  i₁_p₁ : i₁ ≫ p₁ = 𝟙 A
  i₂_p₂ : i₂ ≫ p₂ = 𝟙 B
  total_id : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 pt

namespace Biproduct

variable {A B : C} (bip : Biproduct A B)

/-- Orthogonality equation 1 (Mac Lane VIII.2, p. 195): `i₁ ≫ p₂ = 0`. -/
theorem i₁_p₂ : bip.i₁ ≫ bip.p₂ = 0 := by
  have h1 : bip.i₁ ≫ bip.p₂ = bip.i₁ ≫ (𝟙 bip.pt) ≫ bip.p₂ := by
    rw [IsLeftUnital.id_comp]
  have h3 : bip.i₁ ≫ (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂) =
      (bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) + (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂)) :=
    comp_add' bip.i₁ (bip.p₁ ≫ bip.i₁) (bip.p₂ ≫ bip.i₂)
  have h4 : ((bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) + (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂))) ≫ bip.p₂ =
      (bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) ≫ bip.p₂ + (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂)) ≫ bip.p₂ :=
    add_comp' (bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂)) bip.p₂
  have h5 : (bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) ≫ bip.p₂ = (bip.i₁ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₂) := by
    rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc (bip.i₁ ≫ bip.p₁)]
  have h6 : (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂)) ≫ bip.p₂ = (bip.i₁ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₂) := by
    rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc (bip.i₁ ≫ bip.p₂)]
  have hMain : bip.i₁ ≫ bip.p₂ = (bip.i₁ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₂) := by
    calc
      bip.i₁ ≫ bip.p₂ = bip.i₁ ≫ (𝟙 bip.pt) ≫ bip.p₂ := h1
      _ = (bip.i₁ ≫ (𝟙 bip.pt)) ≫ bip.p₂ := by rw [← IsAssociative.assoc]
      _ = (bip.i₁ ≫ (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂)) ≫ bip.p₂ := by rw [bip.total_id]
      _ = ((bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) + (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂))) ≫ bip.p₂ := by rw [h3]
      _ = (bip.i₁ ≫ (bip.p₁ ≫ bip.i₁)) ≫ bip.p₂ + (bip.i₁ ≫ (bip.p₂ ≫ bip.i₂)) ≫ bip.p₂ := h4
      _ = (bip.i₁ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₂) := by rw [h5, h6]
  have hSimp : (bip.i₁ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₂) =
      (bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂) := by
    rw [bip.i₁_p₁, bip.i₂_p₂, IsLeftUnital.id_comp, IsRightUnital.comp_id]
  rw [hSimp] at hMain
  have hCancel : (bip.i₁ ≫ bip.p₂) + -(bip.i₁ ≫ bip.p₂) =
      ((bip.i₁ ≫ bip.p₂) + (bip.i₁ ≫ bip.p₂)) + -(bip.i₁ ≫ bip.p₂) := by rw [← hMain]
  rw [add_right_neg', add_assoc', add_right_neg', add_zero'] at hCancel
  exact hCancel.symm

/-- Orthogonality equation 2 (Mac Lane VIII.2, p. 195): `i₂ ≫ p₁ = 0`. -/
theorem i₂_p₁ : bip.i₂ ≫ bip.p₁ = 0 := by
  have h1 : bip.i₂ ≫ bip.p₁ = bip.i₂ ≫ (𝟙 bip.pt) ≫ bip.p₁ := by
    rw [IsLeftUnital.id_comp]
  have h3 : bip.i₂ ≫ (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂) =
      (bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) + (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂)) :=
    comp_add' bip.i₂ (bip.p₁ ≫ bip.i₁) (bip.p₂ ≫ bip.i₂)
  have h4 : ((bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) + (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂))) ≫ bip.p₁ =
      (bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) ≫ bip.p₁ + (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂)) ≫ bip.p₁ :=
    add_comp' (bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂)) bip.p₁
  have h5 : (bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) ≫ bip.p₁ = (bip.i₂ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₁) := by
    rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc (bip.i₂ ≫ bip.p₁)]
  have h6 : (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂)) ≫ bip.p₁ = (bip.i₂ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₁) := by
    rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc (bip.i₂ ≫ bip.p₂)]
  have hMain : bip.i₂ ≫ bip.p₁ = (bip.i₂ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₁) := by
    calc
      bip.i₂ ≫ bip.p₁ = bip.i₂ ≫ (𝟙 bip.pt) ≫ bip.p₁ := h1
      _ = (bip.i₂ ≫ (𝟙 bip.pt)) ≫ bip.p₁ := by rw [← IsAssociative.assoc]
      _ = (bip.i₂ ≫ (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂)) ≫ bip.p₁ := by rw [bip.total_id]
      _ = ((bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) + (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂))) ≫ bip.p₁ := by rw [h3]
      _ = (bip.i₂ ≫ (bip.p₁ ≫ bip.i₁)) ≫ bip.p₁ + (bip.i₂ ≫ (bip.p₂ ≫ bip.i₂)) ≫ bip.p₁ := h4
      _ = (bip.i₂ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₁) := by rw [h5, h6]
  have hSimp : (bip.i₂ ≫ bip.p₁) ≫ (bip.i₁ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₂) ≫ (bip.i₂ ≫ bip.p₁) =
      (bip.i₂ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₁) := by
    rw [bip.i₁_p₁, bip.i₂_p₂, IsRightUnital.comp_id, IsLeftUnital.id_comp]
  rw [hSimp] at hMain
  have hCancel : (bip.i₂ ≫ bip.p₁) + -(bip.i₂ ≫ bip.p₁) =
      ((bip.i₂ ≫ bip.p₁) + (bip.i₂ ≫ bip.p₁)) + -(bip.i₂ ≫ bip.p₁) := by rw [← hMain]
  rw [add_right_neg', add_assoc', add_right_neg', add_zero'] at hCancel
  exact hCancel.symm

/-- **Theorem 2 Part A (Mac Lane VIII.2):**
    Every biproduct diagram is a categorical binary product. -/
def isProduct : IsProduct A B bip.pt bip.p₁ bip.p₂ where
  lift {D} f₁ f₂ := f₁ ≫ bip.i₁ + f₂ ≫ bip.i₂
  lift_p₁ {D} f₁ f₂ := by
    calc
      (f₁ ≫ bip.i₁ + f₂ ≫ bip.i₂) ≫ bip.p₁
        = (f₁ ≫ bip.i₁) ≫ bip.p₁ + (f₂ ≫ bip.i₂) ≫ bip.p₁ := by rw [add_comp']
      _ = f₁ ≫ (bip.i₁ ≫ bip.p₁) + f₂ ≫ (bip.i₂ ≫ bip.p₁) := by rw [IsAssociative.assoc, IsAssociative.assoc]
      _ = f₁ ≫ 𝟙 A + f₂ ≫ 0 := by rw [bip.i₁_p₁, bip.i₂_p₁]
      _ = f₁ + 0 := by rw [IsRightUnital.comp_id, comp_zero]
      _ = f₁ := by rw [add_zero']
  lift_p₂ {D} f₁ f₂ := by
    calc
      (f₁ ≫ bip.i₁ + f₂ ≫ bip.i₂) ≫ bip.p₂
        = (f₁ ≫ bip.i₁) ≫ bip.p₂ + (f₂ ≫ bip.i₂) ≫ bip.p₂ := by rw [add_comp']
      _ = f₁ ≫ (bip.i₁ ≫ bip.p₂) + f₂ ≫ (bip.i₂ ≫ bip.p₂) := by rw [IsAssociative.assoc, IsAssociative.assoc]
      _ = f₁ ≫ 0 + f₂ ≫ 𝟙 B := by rw [bip.i₁_p₂, bip.i₂_p₂]
      _ = 0 + f₂ := by rw [comp_zero, IsRightUnital.comp_id]
      _ = f₂ := by rw [zero_add']
  uniq {D} f₁ f₂ h hp₁ hp₂ := by
    calc
      h = h ≫ 𝟙 bip.pt := (IsRightUnital.comp_id h).symm
      _ = h ≫ (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂) := by rw [bip.total_id]
      _ = h ≫ (bip.p₁ ≫ bip.i₁) + h ≫ (bip.p₂ ≫ bip.i₂) := by rw [comp_add']
      _ = (h ≫ bip.p₁) ≫ bip.i₁ + (h ≫ bip.p₂) ≫ bip.i₂ := by rw [← IsAssociative.assoc, ← IsAssociative.assoc]
      _ = f₁ ≫ bip.i₁ + f₂ ≫ bip.i₂ := by rw [hp₁, hp₂]

/-- **Theorem 2 Part B (Mac Lane VIII.2):**
    Every biproduct diagram is a categorical binary coproduct. -/
def isCoproduct : IsCoproduct A B bip.pt bip.i₁ bip.i₂ where
  desc {Z} g₁ g₂ := bip.p₁ ≫ g₁ + bip.p₂ ≫ g₂
  i₁_desc {Z} g₁ g₂ := by
    calc
      bip.i₁ ≫ (bip.p₁ ≫ g₁ + bip.p₂ ≫ g₂)
        = bip.i₁ ≫ (bip.p₁ ≫ g₁) + bip.i₁ ≫ (bip.p₂ ≫ g₂) := by rw [comp_add']
      _ = (bip.i₁ ≫ bip.p₁) ≫ g₁ + (bip.i₁ ≫ bip.p₂) ≫ g₂ := by rw [← IsAssociative.assoc, ← IsAssociative.assoc]
      _ = (𝟙 A) ≫ g₁ + 0 ≫ g₂ := by rw [bip.i₁_p₁, bip.i₁_p₂]
      _ = g₁ + 0 := by rw [IsLeftUnital.id_comp, zero_comp]
      _ = g₁ := by rw [add_zero']
  i₂_desc {Z} g₁ g₂ := by
    calc
      bip.i₂ ≫ (bip.p₁ ≫ g₁ + bip.p₂ ≫ g₂)
        = bip.i₂ ≫ (bip.p₁ ≫ g₁) + bip.i₂ ≫ (bip.p₂ ≫ g₂) := by rw [comp_add']
      _ = (bip.i₂ ≫ bip.p₁) ≫ g₁ + (bip.i₂ ≫ bip.p₂) ≫ g₂ := by rw [← IsAssociative.assoc, ← IsAssociative.assoc]
      _ = (bip.i₂ ≫ bip.p₁) ≫ g₁ + (𝟙 B) ≫ g₂ := by rw [bip.i₂_p₂]
      _ = 0 ≫ g₁ + g₂ := by rw [bip.i₂_p₁, IsLeftUnital.id_comp]
      _ = 0 + g₂ := by rw [zero_comp]
      _ = g₂ := by rw [zero_add']
  uniq {Z} g₁ g₂ k hk₁ hk₂ := by
    calc
      k = (𝟙 bip.pt) ≫ k := (IsLeftUnital.id_comp k).symm
      _ = (bip.p₁ ≫ bip.i₁ + bip.p₂ ≫ bip.i₂) ≫ k := by rw [bip.total_id]
      _ = (bip.p₁ ≫ bip.i₁) ≫ k + (bip.p₂ ≫ bip.i₂) ≫ k := by rw [add_comp']
      _ = bip.p₁ ≫ (bip.i₁ ≫ k) + bip.p₂ ≫ (bip.i₂ ≫ k) := by rw [IsAssociative.assoc, IsAssociative.assoc]
      _ = bip.p₁ ≫ g₁ + bip.p₂ ≫ g₂ := by rw [hk₁, hk₂]

end Biproduct

/-- A preadditive category has binary biproducts. -/
class HasBinaryBiproducts (C : Type u) [Category.{v} C] [Preadditive C] where
  biprod (A B : C) : Biproduct A B

end PreadditiveBiproduct

end Exact
