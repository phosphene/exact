import Exact.Homological.Diagram.Snake.Naturality.InducedKerCoker

universe v u

/-!
# Exact.Homological.Diagram.Snake.Naturality.RoofFloor (Roof and Floor Intertwining)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.4.

## Content
Commutation properties between the pullback roof $d$, the pushout floor $d'$,
and the connecting morphism under 3D prism morphisms.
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

/-- Naturality equation projected through the pullback roof and pushout floor:
    `u₁ ≫ (δ₁ ≫ mapCokerF) ≫ u₂' = u₁ ≫ (mapKerH ≫ δ₂) ≫ u₂'`. -/
theorem snake_naturality_bracket
    (data₁ : SnakeConnectingData m e m' e' f g h)
    (data₂ : SnakeConnectingData m₂ e₂ m'₂ e'₂ f₂ g₂ h₂)
    (mor : SnakeMorphism m e m' e' f g h m₂ e₂ m'₂ e'₂ f₂ g₂ h₂)
    (δ₁ : data₁.c₀ ⟶ data₁.a₁) (hδ₁ : data₁.u ≫ δ₁ ≫ data₁.u' = data₁.k' ≫ g ≫ data₁.p')
    (δ₂ : data₂.c₀ ⟶ data₂.a₁) (hδ₂ : data₂.u ≫ δ₂ ≫ data₂.u' = data₂.k' ≫ g₂ ≫ data₂.p')
    (mapRoof : data₁.d ⟶ data₂.d) (hMapRoof_k : mapRoof ≫ data₂.k' = data₁.k' ≫ mor.β)
    (hMapRoof_u : mapRoof ≫ data₂.u = data₁.u ≫ mapKerH data₁ data₂ mor)
    (mapFloor : data₁.d' ⟶ data₂.d') (hMapFloor_p : data₁.p' ≫ mapFloor = mor.β' ≫ data₂.p')
    (hMapFloor_u : data₁.u' ≫ mapFloor = mapCokerF data₁ data₂ mor ≫ data₂.u') :
    data₁.u ≫ (δ₁ ≫ mapCokerF data₁ data₂ mor) ≫ data₂.u' =
      data₁.u ≫ (mapKerH data₁ data₂ mor ≫ δ₂) ≫ data₂.u' := by
  calc
    data₁.u ≫ (δ₁ ≫ mapCokerF data₁ data₂ mor) ≫ data₂.u'
      = data₁.u ≫ δ₁ ≫ mapCokerF data₁ data₂ mor ≫ data₂.u' := by rw [IsAssociative.assoc]
    _ = data₁.u ≫ δ₁ ≫ data₁.u' ≫ mapFloor := by rw [← hMapFloor_u]
    _ = (data₁.u ≫ δ₁ ≫ data₁.u') ≫ mapFloor := by rw [IsAssociative.assoc, IsAssociative.assoc]
    _ = (data₁.k' ≫ g ≫ data₁.p') ≫ mapFloor := by rw [hδ₁]
    _ = data₁.k' ≫ g ≫ data₁.p' ≫ mapFloor := by rw [IsAssociative.assoc, IsAssociative.assoc]
    _ = data₁.k' ≫ g ≫ mor.β' ≫ data₂.p' := by rw [hMapFloor_p]
    _ = data₁.k' ≫ (g ≫ mor.β') ≫ data₂.p' := by rw [IsAssociative.assoc g]
    _ = data₁.k' ≫ (mor.β ≫ g₂) ≫ data₂.p' := by rw [mor.comm_g]
    _ = data₁.k' ≫ mor.β ≫ g₂ ≫ data₂.p' := by rw [← IsAssociative.assoc mor.β]
    _ = (data₁.k' ≫ mor.β) ≫ g₂ ≫ data₂.p' := by rw [← IsAssociative.assoc data₁.k']
    _ = (mapRoof ≫ data₂.k') ≫ g₂ ≫ data₂.p' := by rw [← hMapRoof_k]
    _ = mapRoof ≫ data₂.k' ≫ g₂ ≫ data₂.p' := by rw [IsAssociative.assoc]
    _ = mapRoof ≫ (data₂.k' ≫ g₂ ≫ data₂.p') := by rw [← IsAssociative.assoc data₂.k' g₂]
    _ = mapRoof ≫ (data₂.u ≫ δ₂ ≫ data₂.u') := by rw [← hδ₂]
    _ = (mapRoof ≫ data₂.u) ≫ δ₂ ≫ data₂.u' := by rw [← IsAssociative.assoc mapRoof data₂.u]
    _ = (data₁.u ≫ mapKerH data₁ data₂ mor) ≫ δ₂ ≫ data₂.u' := by rw [hMapRoof_u]
    _ = data₁.u ≫ (mapKerH data₁ data₂ mor ≫ δ₂) ≫ data₂.u' := by
        rw [IsAssociative.assoc data₁.u, ← IsAssociative.assoc (mapKerH data₁ data₂ mor) δ₂]

end Exact
