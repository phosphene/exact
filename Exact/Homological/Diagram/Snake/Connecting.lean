import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Diagram.Snake.Data
import Exact.Homological.Diagram.Snake.Vanishing

universe v u

/-!
# Exact.Homological.Diagram.Snake.Connecting (The Connecting Homomorphism δ)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 206–208, Diagram (5) & (7), Sequence (6)).

## Content
- `snake_connecting_hom`: Construction of the connecting morphism `δ : c₀ ⟶ a₁`
  satisfying `u ≫ δ ≫ u' = β₀`.
- `snake_connecting_hom_unique`: Uniqueness of `δ`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Theorem (Mac Lane VIII.4, p. 207): Construction of the Connecting Homomorphism δ**
    In any abelian category, given the Snake diagram data, the central composite
    `β₀ = k' ≫ g ≫ p' : d ⟶ d'` satisfies `β₀ ≫ s' = 0` and `s ≫ β₀ = 0`,
    and therefore factors uniquely as `β₀ = u ≫ δ ≫ u'` for a unique arrow `δ : c₀ ⟶ a₁`. -/
def snake_connecting_hom {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    (data : SnakeConnectingData m e m' e' f g h) :
    { δ : data.c₀ ⟶ data.a₁ // data.u ≫ δ ≫ data.u' = data.k' ≫ g ≫ data.p' } := by
  let β₀ : data.d ⟶ data.d' := data.k' ≫ g ≫ data.p'
  have hZeroS' : β₀ ≫ data.s' = 0 := snake_zero_s' m e m' e' f g h hSq2 data
  let β₁ : data.d ⟶ data.a₁ := data.hu'Ker.lift β₀ hZeroS'
  have hβ₁Comm : β₁ ≫ data.u' = β₀ := data.hu'Ker.lift_comm β₀ hZeroS'
  have hZeroS : data.s ≫ β₁ = 0 := by
    apply data.hu'Mono.cancel_left
    calc
      (data.s ≫ β₁) ≫ data.u' = data.s ≫ (β₁ ≫ data.u') := by rw [IsAssociative.assoc]
      _ = data.s ≫ β₀ := by rw [hβ₁Comm]
      _ = 0 := snake_zero_s m e m' e' f g h hSq1 data
      _ = 0 ≫ data.u' := (zero_comp data.u').symm
  let δ : data.c₀ ⟶ data.a₁ := data.huCoker.desc β₁ hZeroS
  have hδComm : data.u ≫ δ = β₁ := data.huCoker.desc_comm β₁ hZeroS
  have hFactor : (data.u ≫ δ) ≫ data.u' = β₀ := by rw [hδComm, hβ₁Comm]
  have hFinal : data.u ≫ δ ≫ data.u' = β₀ := by
    calc
      data.u ≫ δ ≫ data.u' = (data.u ≫ δ) ≫ data.u' := by rw [← IsAssociative.assoc]
      _ = β₀ := hFactor
  exact ⟨δ, hFinal⟩

/-- **Theorem (Mac Lane VIII.4, p. 207): Uniqueness of the Connecting Homomorphism δ**
    The connecting morphism `δ` is uniquely determined by `u ≫ δ ≫ u' = β₀`. -/
theorem snake_connecting_hom_unique {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (data : SnakeConnectingData m e m' e' f g h)
    (δ₁ δ₂ : data.c₀ ⟶ data.a₁)
    (h₁ : data.u ≫ δ₁ ≫ data.u' = data.k' ≫ g ≫ data.p')
    (h₂ : data.u ≫ δ₂ ≫ data.u' = data.k' ≫ g ≫ data.p') :
    δ₁ = δ₂ := by
  have hEq : data.u ≫ δ₁ ≫ data.u' = data.u ≫ δ₂ ≫ data.u' := by rw [h₁, h₂]
  have hMidEq : data.u ≫ δ₁ = data.u ≫ δ₂ := by
    apply data.hu'Mono.cancel_left
    calc
      (data.u ≫ δ₁) ≫ data.u' = data.u ≫ δ₁ ≫ data.u' := by rw [← IsAssociative.assoc]
      _ = data.u ≫ δ₂ ≫ data.u' := hEq
      _ = (data.u ≫ δ₂) ≫ data.u' := by rw [← IsAssociative.assoc]
  exact data.huEpi.cancel_right δ₁ δ₂ hMidEq

end Exact
