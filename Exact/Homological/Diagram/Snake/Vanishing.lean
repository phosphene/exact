import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Diagram.Snake.Data

universe v u

/-!
# Exact.Homological.Diagram.Snake.Vanishing (Central Composite Orthogonality)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 206–208).

## Content
Proves the two boundary vanishing properties of the central composite `β₀ = k' ≫ g ≫ p'`:
- `snake_zero_s'`: `(k' ≫ g ≫ p') ≫ s' = 0`.
- `snake_zero_s`: `s ≫ (k' ≫ g ≫ p') = 0`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The central composite `β₀ = k' ≫ g ≫ p'` composed with `s'` vanishes: `β₀ ≫ s' = 0`. -/
theorem snake_zero_s' {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq2 : e ≫ h = g ≫ e')
    (data : SnakeConnectingData m e m' e' f g h) :
    (data.k' ≫ g ≫ data.p') ≫ data.s' = 0 := by
  have hk_comp_zero : data.k ≫ h = 0 := data.hk.comp_zero
  calc
    (data.k' ≫ g ≫ data.p') ≫ data.s'
      = (data.k' ≫ g) ≫ (data.p' ≫ data.s') := by
        rw [← IsAssociative.assoc data.k' g data.p', IsAssociative.assoc (data.k' ≫ g) data.p' data.s']
    _ = (data.k' ≫ g) ≫ e' := by rw [data.hs'Comp]
    _ = data.k' ≫ (g ≫ e') := by rw [IsAssociative.assoc]
    _ = data.k' ≫ (e ≫ h) := by rw [← hSq2]
    _ = (data.k' ≫ e) ≫ h := by rw [← IsAssociative.assoc]
    _ = (data.u ≫ data.k) ≫ h := by rw [data.pbComm]
    _ = data.u ≫ (data.k ≫ h) := by rw [IsAssociative.assoc]
    _ = data.u ≫ 0 := by rw [hk_comp_zero]
    _ = 0 := comp_zero data.u

/-- The central composite `β₀ = k' ≫ g ≫ p'` composed with `s` vanishes: `s ≫ β₀ = 0`. -/
theorem snake_zero_s {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m')
    (data : SnakeConnectingData m e m' e' f g h) :
    data.s ≫ (data.k' ≫ g ≫ data.p') = 0 := by
  have hp_zero_comp : f ≫ data.p = 0 := data.hp.zero_comp
  calc
    data.s ≫ (data.k' ≫ g ≫ data.p')
      = data.s ≫ (data.k' ≫ (g ≫ data.p')) := rfl
    _ = (data.s ≫ data.k') ≫ (g ≫ data.p') := by rw [← IsAssociative.assoc]
    _ = m ≫ (g ≫ data.p') := by rw [data.hsComp]
    _ = (m ≫ g) ≫ data.p' := by rw [← IsAssociative.assoc]
    _ = (f ≫ m') ≫ data.p' := by rw [hSq1]
    _ = f ≫ (m' ≫ data.p') := by rw [IsAssociative.assoc]
    _ = f ≫ (data.p ≫ data.u') := by rw [data.poComm]
    _ = (f ≫ data.p) ≫ data.u' := by rw [← IsAssociative.assoc]
    _ = 0 ≫ data.u' := by rw [hp_zero_comp]
    _ = 0 := zero_comp data.u'

end Exact
