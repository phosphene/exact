import Exact.Homological.Preadditive.Core
import Exact.Homological.Preadditive.Bilinear

universe v u

/-!
# Exact.Homological.Preadditive.Difference (Subtraction and Equational Logic in Ab-Categories)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", pp. 189–194) and VIII.2 ("Additive Categories").

## Methodological Decomposition
Formalizes subtraction algebra on hom-sets:
- Distributivity of composition over subtraction (`comp_sub`, `sub_comp`).
- Subtraction nilpotence and identity (`sub_self`, `sub_zero'`).
- The fundamental equivalence `f - g = 0 ↔ f = g`.
- Negation of zero `neg_zero'`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Preadditive

variable {X Y Z : C}

theorem comp_sub (f : X ⟶ Y) (g h : Y ⟶ Z) :
    f ≫ (g - h) = (f ≫ g) - (f ≫ h) := by
  rw [sub_def, comp_add', comp_neg, ← sub_def]

theorem sub_comp (f g : X ⟶ Y) (h : Y ⟶ Z) :
    (f - g) ≫ h = (f ≫ h) - (g ≫ h) := by
  rw [sub_def, add_comp', neg_comp, ← sub_def]

theorem sub_self (f : X ⟶ Y) : f - f = 0 := by
  rw [sub_def, add_right_neg']

theorem sub_eq_zero {f g : X ⟶ Y} (h : f = g) : f - g = 0 := by
  rw [h, sub_self]

theorem eq_of_sub_eq_zero {f g : X ⟶ Y} (h : f - g = 0) : f = g := by
  have h1 : (f - g) + g = (0 : X ⟶ Y) + g := by rw [h]
  rw [zero_add'] at h1
  rw [sub_def] at h1
  rw [add_assoc', add_left_neg', add_zero'] at h1
  exact h1

theorem sub_eq_zero_iff (f g : X ⟶ Y) : f - g = 0 ↔ f = g :=
  ⟨eq_of_sub_eq_zero, sub_eq_zero⟩

theorem neg_zero' : (- (0 : X ⟶ Y)) = 0 := by
  have h : 0 + -(0 : X ⟶ Y) = 0 := add_right_neg' (0 : X ⟶ Y)
  rw [zero_add'] at h
  exact h

theorem sub_zero' (f : X ⟶ Y) : f - 0 = f := by
  rw [sub_def, neg_zero', add_zero']

end Preadditive

end Exact
