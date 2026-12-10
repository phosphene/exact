import Exact.Homological.Diagram.Snake.Naturality.Morphism

universe v u

/-!
# Exact.Homological.Diagram.Snake.Naturality.InducedKerCoker (Induced Maps on ker(h) and coker(f))

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.4;
Saunders Mac Lane (1963), *Homology*, Chapter II.4.

## Content
Canonical induced morphism on the kernel of h (`mapKerH`)
and on the cokernel of f (`mapCokerF`).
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

/-- `data₁.k ≫ mor.γ` composes with `h₂` to zero. -/
theorem kerH_comp_gamma_comp_h2_zero
    (data₁ : SnakeConnectingData m e m' e' f g h)
    (mor : SnakeMorphism m e m' e' f g h m₂ e₂ m'₂ e'₂ f₂ g₂ h₂) :
    (data₁.k ≫ mor.γ) ≫ h₂ = HasZeroMorphisms.zeroMap data₁.c₀ C'_obj₂ := by
  calc
    (data₁.k ≫ mor.γ) ≫ h₂ = data₁.k ≫ (mor.γ ≫ h₂) := by rw [IsAssociative.assoc]
    _ = data₁.k ≫ (h ≫ mor.γ') := by rw [mor.comm_h]
    _ = (data₁.k ≫ h) ≫ mor.γ' := by rw [← IsAssociative.assoc]
    _ = HasZeroMorphisms.zeroMap data₁.c₀ C'_obj ≫ mor.γ' := by rw [data₁.hk.comp_zero]
    _ = HasZeroMorphisms.zeroMap data₁.c₀ C'_obj₂ := by rw [HasZeroMorphisms.zero_comp]

/-- Canonical morphism induced between kernels of h: `Z(γ) : ker(h) ⟶ ker(h₂)`. -/
def mapKerH
    (data₁ : SnakeConnectingData m e m' e' f g h)
    (data₂ : SnakeConnectingData m₂ e₂ m'₂ e'₂ f₂ g₂ h₂)
    (mor : SnakeMorphism m e m' e' f g h m₂ e₂ m'₂ e'₂ f₂ g₂ h₂) :
    data₁.c₀ ⟶ data₂.c₀ :=
  data₂.hk.lift (data₁.k ≫ mor.γ) (kerH_comp_gamma_comp_h2_zero data₁ mor)

@[simp] theorem mapKerH_comp_k
    (data₁ : SnakeConnectingData m e m' e' f g h)
    (data₂ : SnakeConnectingData m₂ e₂ m'₂ e'₂ f₂ g₂ h₂)
    (mor : SnakeMorphism m e m' e' f g h m₂ e₂ m'₂ e'₂ f₂ g₂ h₂) :
    mapKerH data₁ data₂ mor ≫ data₂.k = data₁.k ≫ mor.γ :=
  data₂.hk.lift_comm (data₁.k ≫ mor.γ) (kerH_comp_gamma_comp_h2_zero data₁ mor)

/-- `f ≫ (mor.α' ≫ data₂.p)` vanishes. -/
theorem f_comp_alpha'_comp_p2_zero
    (data₂ : SnakeConnectingData m₂ e₂ m'₂ e'₂ f₂ g₂ h₂)
    (mor : SnakeMorphism m e m' e' f g h m₂ e₂ m'₂ e'₂ f₂ g₂ h₂) :
    f ≫ (mor.α' ≫ data₂.p) = HasZeroMorphisms.zeroMap A data₂.a₁ := by
  calc
    f ≫ (mor.α' ≫ data₂.p) = (f ≫ mor.α') ≫ data₂.p := by rw [← IsAssociative.assoc]
    _ = (mor.α ≫ f₂) ≫ data₂.p := by rw [mor.comm_f]
    _ = mor.α ≫ (f₂ ≫ data₂.p) := by rw [IsAssociative.assoc]
    _ = mor.α ≫ HasZeroMorphisms.zeroMap A₂ data₂.a₁ := by rw [data₂.hp.zero_comp]
    _ = HasZeroMorphisms.zeroMap A data₂.a₁ := by rw [HasZeroMorphisms.comp_zero]

/-- Canonical morphism induced between cokernels of f: `B(α') : coker(f) ⟶ coker(f₂)`. -/
def mapCokerF
    (data₁ : SnakeConnectingData m e m' e' f g h)
    (data₂ : SnakeConnectingData m₂ e₂ m'₂ e'₂ f₂ g₂ h₂)
    (mor : SnakeMorphism m e m' e' f g h m₂ e₂ m'₂ e'₂ f₂ g₂ h₂) :
    data₁.a₁ ⟶ data₂.a₁ :=
  data₁.hp.desc (mor.α' ≫ data₂.p) (f_comp_alpha'_comp_p2_zero data₂ mor)

@[simp] theorem p_comp_mapCokerF
    (data₁ : SnakeConnectingData m e m' e' f g h)
    (data₂ : SnakeConnectingData m₂ e₂ m'₂ e'₂ f₂ g₂ h₂)
    (mor : SnakeMorphism m e m' e' f g h m₂ e₂ m'₂ e'₂ f₂ g₂ h₂) :
    data₁.p ≫ mapCokerF data₁ data₂ mor = mor.α' ≫ data₂.p :=
  data₁.hp.desc_comm (mor.α' ≫ data₂.p) (f_comp_alpha'_comp_p2_zero data₂ mor)

end Exact
