import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Abelian.Core
import Exact.Homological.Abelian.FactorizationData
import Exact.Homological.Abelian.UniversalMediator

universe v u

/-!
# Exact.Homological.Abelian.FirstIso (The First Isomorphism Theorem for Categories)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", p. 200).

## Content
`coimage_iso_image`: In an abelian category, any two epi-monic factorizations of an arrow `f`
are uniquely isomorphic. In particular, `coim f ≅ im f`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Abelian

/-- **The First Isomorphism Theorem for Categories (Mac Lane VIII.3, p. 200):**
    In an abelian category, any two epi-monic factorizations of an arrow `f`
    are uniquely isomorphic. In particular, the coimage `coim f` is naturally isomorphic
    to the image `im f`. -/
noncomputable def coimage_iso_image [IsAbelian C] {X Y : C} (f : X ⟶ Y)
    (fact₁ fact₂ : EpiMonicFactorization f) : Iso C fact₁.imObj fact₂.imObj := by
  have hIdComm : f ≫ 𝟙 Y = 𝟙 X ≫ f := by
    rw [IsRightUnital.comp_id, IsLeftUnital.id_comp]
  let med12 := prop1_mediator f f fact₁ fact₂ (𝟙 X) (𝟙 Y) hIdComm
  let med21 := prop1_mediator f f fact₂ fact₁ (𝟙 X) (𝟙 Y) hIdComm
  let k12 := med12.val
  let k21 := med21.val
  have hInvLeft : k12 ≫ k21 = 𝟙 fact₁.imObj := by
    apply fact₁.heEpi.cancel_right
    calc
      fact₁.e ≫ (k12 ≫ k21) = (fact₁.e ≫ k12) ≫ k21 := by rw [← IsAssociative.assoc]
      _ = (𝟙 X ≫ fact₂.e) ≫ k21 := by rw [med12.property.1]
      _ = fact₂.e ≫ k21 := by rw [IsLeftUnital.id_comp]
      _ = 𝟙 X ≫ fact₁.e := med21.property.1
      _ = fact₁.e := by rw [IsLeftUnital.id_comp]
      _ = fact₁.e ≫ 𝟙 fact₁.imObj := (IsRightUnital.comp_id fact₁.e).symm
  have hInvRight : k21 ≫ k12 = 𝟙 fact₂.imObj := by
    apply fact₂.heEpi.cancel_right
    calc
      fact₂.e ≫ (k21 ≫ k12) = (fact₂.e ≫ k21) ≫ k12 := by rw [← IsAssociative.assoc]
      _ = (𝟙 X ≫ fact₁.e) ≫ k12 := by rw [med21.property.1]
      _ = fact₁.e ≫ k12 := by rw [IsLeftUnital.id_comp]
      _ = 𝟙 X ≫ fact₂.e := med12.property.1
      _ = fact₂.e := by rw [IsLeftUnital.id_comp]
      _ = fact₂.e ≫ 𝟙 fact₂.imObj := (IsRightUnital.comp_id fact₂.e).symm
  exact ⟨k12, k21, hInvLeft, hInvRight⟩

end Abelian

end Exact
