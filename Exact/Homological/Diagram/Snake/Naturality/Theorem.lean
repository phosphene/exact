import Exact.Homological.Diagram.Snake.Naturality.RoofFloor
import Exact.Homological.Diagram.Snake.Connecting

universe v u

/-!
# Exact.Homological.Diagram.Snake.Naturality.Theorem (Naturality of the Connecting Homomorphism)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural Equivalences" (§3–5).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.4.
- Saunders Mac Lane (1963), *Homology*, Chapter II.4.

## Content
`snake_connecting_hom_naturality`: The connecting homomorphism δ is natural.
For any morphism of Snake diagrams with roof/floor mediators,
`δ₁ ≫ mapCokerF mor = mapKerH mor ≫ δ₂`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable {A B C_obj A' B' C'_obj : C}
variable {A₂ B₂ C_obj₂ A'₂ B'₂ C'_obj₂ : C}
variable {m : A ⟶ B} {e : B ⟶ C_obj} {m' : A' ⟶ B'} {e' : B' ⟶ C'_obj}
variable {f : A ⟶ A'} {g : B ⟶ B'} {h : C_obj ⟶ C'_obj}
variable {m₂ : A₂ ⟶ B₂} {e₂ : B₂ ⟶ C_obj₂} {m'₂ : A'₂ ⟶ B'₂} {e'₂ : B'₂ ⟶ C'_obj₂}
variable {f₂ : A₂ ⟶ A'₂} {g₂ : B₂ ⟶ B'₂} {h₂ : C_obj₂ ⟶ C'_obj₂}

/-- **Theorem (Naturality of the Connecting Homomorphism δ)**:
    Under any morphism of Snake diagrams, the square formed by the connecting homomorphisms
    and the induced maps on kernels and cokernels commutes:
    `δ₁ ≫ mapCokerF data₁ data₂ mor = mapKerH data₁ data₂ mor ≫ δ₂`. -/
theorem snake_connecting_hom_naturality
    (data₁ : SnakeConnectingData m e m' e' f g h)
    (data₂ : SnakeConnectingData m₂ e₂ m'₂ e'₂ f₂ g₂ h₂)
    (mor : SnakeMorphism m e m' e' f g h m₂ e₂ m'₂ e'₂ f₂ g₂ h₂)
    (δ₁ : data₁.c₀ ⟶ data₁.a₁) (hδ₁ : data₁.u ≫ δ₁ ≫ data₁.u' = data₁.k' ≫ g ≫ data₁.p')
    (δ₂ : data₂.c₀ ⟶ data₂.a₁) (hδ₂ : data₂.u ≫ δ₂ ≫ data₂.u' = data₂.k' ≫ g₂ ≫ data₂.p')
    (mapRoof : data₁.d ⟶ data₂.d) (hMapRoof_k : mapRoof ≫ data₂.k' = data₁.k' ≫ mor.β)
    (hMapRoof_u : mapRoof ≫ data₂.u = data₁.u ≫ mapKerH data₁ data₂ mor)
    (mapFloor : data₁.d' ⟶ data₂.d') (hMapFloor_p : data₁.p' ≫ mapFloor = mor.β' ≫ data₂.p')
    (hMapFloor_u : data₁.u' ≫ mapFloor = mapCokerF data₁ data₂ mor ≫ data₂.u') :
    δ₁ ≫ mapCokerF data₁ data₂ mor = mapKerH data₁ data₂ mor ≫ δ₂ := by
  have h_bracket := snake_naturality_bracket data₁ data₂ mor δ₁ hδ₁ δ₂ hδ₂
    mapRoof hMapRoof_k hMapRoof_u mapFloor hMapFloor_p hMapFloor_u
  have huEpi := data₁.huEpi
  have hu'Mono := data₂.hu'Mono
  apply huEpi.cancel_right
  apply hu'Mono.cancel_left
  calc
    (data₁.u ≫ (δ₁ ≫ mapCokerF data₁ data₂ mor)) ≫ data₂.u'
      = data₁.u ≫ (δ₁ ≫ mapCokerF data₁ data₂ mor) ≫ data₂.u' := by rw [IsAssociative.assoc]
    _ = data₁.u ≫ (mapKerH data₁ data₂ mor ≫ δ₂) ≫ data₂.u' := h_bracket
    _ = (data₁.u ≫ (mapKerH data₁ data₂ mor ≫ δ₂)) ≫ data₂.u' := by rw [← IsAssociative.assoc]

end Exact
