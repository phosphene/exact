import Exact.Category.Core

universe v u

/-!
# Exact.Homological.Limit.Pullback.Universal (Universal Pullback Cones)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter III.4 ("Products and Coproducts", p. 71) &
Chapter V.7 ("Limits: Pullbacks and Equalizers", p. 115).

## Content
`IsPullback p₁ p₂ f g`: Universal property of a categorical pullback square:
        P ──p₁──⟶ A
        │         │
       p₂         f
        ▼         ▼
        B ──g───⟶ C_obj
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- The universal property of a categorical pullback square:
        P ──p₁──⟶ A
        │         │
       p₂         f
        ▼         ▼
        B ──g───⟶ C_obj
-/
structure IsPullback {P A B C_obj : C} (p₁ : P ⟶ A) (p₂ : P ⟶ B) (f : A ⟶ C_obj) (g : B ⟶ C_obj) where
  comm : p₁ ≫ f = p₂ ≫ g
  lift {W : C} (h₁ : W ⟶ A) (h₂ : W ⟶ B) (hComm : h₁ ≫ f = h₂ ≫ g) : W ⟶ P
  lift_fst {W : C} (h₁ : W ⟶ A) (h₂ : W ⟶ B) (hComm : h₁ ≫ f = h₂ ≫ g) : lift h₁ h₂ hComm ≫ p₁ = h₁
  lift_snd {W : C} (h₁ : W ⟶ A) (h₂ : W ⟶ B) (hComm : h₁ ≫ f = h₂ ≫ g) : lift h₁ h₂ hComm ≫ p₂ = h₂
  uniq {W : C} (h₁ : W ⟶ A) (h₂ : W ⟶ B) (hComm : h₁ ≫ f = h₂ ≫ g) (l : W ⟶ P)
    (hl₁ : l ≫ p₁ = h₁) (hl₂ : l ≫ p₂ = h₂) : l = lift h₁ h₂ hComm

end Exact
