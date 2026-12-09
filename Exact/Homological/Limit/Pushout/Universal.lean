import Exact.Category.Core

universe v u

/-!
# Exact.Homological.Limit.Pushout.Universal (Universal Pushout Cones)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter III.4 ("Products and Coproducts: Pushouts", p. 65) &
Chapter V.7 ("Colimits: Pushouts and Coequalizers", p. 115).

## Content
`IsPushout f g i₁ i₂`: Universal property of a categorical pushout square:
        A ───f────⟶ B
        │           │
        g          i₁
        ▼           ▼
      C_obj ─i₂───⟶ P
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- The universal property of a categorical pushout square:
        A ───f────⟶ B
        │           │
        g          i₁
        ▼           ▼
      C_obj ─i₂───⟶ P
-/
structure IsPushout {A B C_obj P : C} (f : A ⟶ B) (g : A ⟶ C_obj) (i₁ : B ⟶ P) (i₂ : C_obj ⟶ P) where
  comm : f ≫ i₁ = g ≫ i₂
  desc {W : C} (h₁ : B ⟶ W) (h₂ : C_obj ⟶ W) (hComm : f ≫ h₁ = g ≫ h₂) : P ⟶ W
  desc_fst {W : C} (h₁ : B ⟶ W) (h₂ : C_obj ⟶ W) (hComm : f ≫ h₁ = g ≫ h₂) : i₁ ≫ desc h₁ h₂ hComm = h₁
  desc_snd {W : C} (h₁ : B ⟶ W) (h₂ : C_obj ⟶ W) (hComm : f ≫ h₁ = g ≫ h₂) : i₂ ≫ desc h₁ h₂ hComm = h₂
  uniq {W : C} (h₁ : B ⟶ W) (h₂ : C_obj ⟶ W) (hComm : f ≫ h₁ = g ≫ h₂) (d : P ⟶ W)
    (hd₁ : i₁ ≫ d = h₁) (hd₂ : i₂ ≫ d = h₂) : d = desc h₁ h₂ hComm

end Exact
