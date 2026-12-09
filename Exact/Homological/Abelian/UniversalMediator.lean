import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Abelian.Core
import Exact.Homological.Abelian.FactorizationData

universe v u

/-!
# Exact.Homological.Abelian.UniversalMediator (Proposition 1 Mediator)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", pp. 199–200, Proposition 1).

## Content
- `prop1_mediator`: Unique diagonal mediator making the squares commute.
- `prop1_mediator_unique`: Uniqueness of the mediator.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Abelian

/-- Helper for the Proposition 1 mediator commuting diagram. -/
theorem prop1_mediator_comp_zero [IsAbelian C] {X Y X' Y' : C} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (fact : EpiMonicFactorization f) (fact' : EpiMonicFactorization f')
    (g : X ⟶ X') (h : Y ⟶ Y') (hComm : f ≫ h = g ≫ f') :
    (fact.k ≫ (g ≫ fact'.e)) ≫ fact'.m = HasZeroMorphisms.zeroMap fact.kerObj Y' := by
  have hAssoc : (fact.k ≫ (g ≫ fact'.e)) ≫ fact'.m =
      (fact.k ≫ g) ≫ (fact'.e ≫ fact'.m) := by
    rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc fact.k g fact'.e]
  calc
    (fact.k ≫ (g ≫ fact'.e)) ≫ fact'.m = (fact.k ≫ g) ≫ (fact'.e ≫ fact'.m) := hAssoc
    _ = (fact.k ≫ g) ≫ f' := by rw [fact'.fac]
    _ = fact.k ≫ (g ≫ f') := by rw [IsAssociative.assoc]
    _ = fact.k ≫ (f ≫ h) := by rw [← hComm]
    _ = (fact.k ≫ f) ≫ h := by rw [← IsAssociative.assoc]
    _ = HasZeroMorphisms.zeroMap fact.kerObj Y ≫ h := by rw [fact.hk.comp_zero]
    _ = HasZeroMorphisms.zeroMap fact.kerObj Y' := HasZeroMorphisms.zero_comp h

/-- **Proposition 1 Uniqueness & Functoriality (Mac Lane VIII.3, p. 199–200):**
    Given any commutative square `f ≫ h = g ≫ f'` and factorizations
    `f = e ≫ m` and `f' = e' ≫ m'`, there exists a unique diagonal mediator `k`
    such that `e ≫ k = g ≫ e'` and `k ≫ m' = m ≫ h`. -/
def prop1_mediator [IsAbelian C] {X Y X' Y' : C} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (fact : EpiMonicFactorization f) (fact' : EpiMonicFactorization f')
    (g : X ⟶ X') (h : Y ⟶ Y') (hComm : f ≫ h = g ≫ f') :
    { k : fact.imObj ⟶ fact'.imObj // fact.e ≫ k = g ≫ fact'.e ∧ k ≫ fact'.m = fact.m ≫ h } := by
  have hZero : fact.k ≫ (g ≫ fact'.e) = HasZeroMorphisms.zeroMap fact.kerObj fact'.imObj := by
    have hComp := prop1_mediator_comp_zero f f' fact fact' g h hComm
    have hMono' := fact'.hmMono
    apply hMono'.cancel_left
    calc
      (fact.k ≫ (g ≫ fact'.e)) ≫ fact'.m = HasZeroMorphisms.zeroMap fact.kerObj Y' := hComp
      _ = HasZeroMorphisms.zeroMap fact.kerObj fact'.imObj ≫ fact'.m := (HasZeroMorphisms.zero_comp fact'.m).symm
  let k := fact.heCoker.desc (g ≫ fact'.e) hZero
  have hek : fact.e ≫ k = g ≫ fact'.e := fact.heCoker.desc_comm (g ≫ fact'.e) hZero
  have hkm' : k ≫ fact'.m = fact.m ≫ h := by
    have heEpi := fact.heEpi
    apply heEpi.cancel_right
    calc
      fact.e ≫ (k ≫ fact'.m) = (fact.e ≫ k) ≫ fact'.m := by rw [← IsAssociative.assoc]
      _ = (g ≫ fact'.e) ≫ fact'.m := by rw [hek]
      _ = g ≫ (fact'.e ≫ fact'.m) := by rw [IsAssociative.assoc]
      _ = g ≫ f' := by rw [fact'.fac]
      _ = f ≫ h := hComm.symm
      _ = (fact.e ≫ fact.m) ≫ h := by rw [fact.fac]
      _ = fact.e ≫ (fact.m ≫ h) := by rw [IsAssociative.assoc]
  exact ⟨k, hek, hkm'⟩

/-- **Uniqueness of Proposition 1 Mediator:** -/
theorem prop1_mediator_unique [IsAbelian C] {X Y : C} {X' Y' : C} (f : X ⟶ Y) (_f' : X' ⟶ Y')
    (fact : EpiMonicFactorization f) (fact' : EpiMonicFactorization _f')
    (k₁ k₂ : fact.imObj ⟶ fact'.imObj)
    (h₁ : fact.e ≫ k₁ = fact.e ≫ k₂) : k₁ = k₂ := by
  have heEpi := fact.heEpi
  exact heEpi.cancel_right k₁ k₂ h₁

end Abelian

end Exact
