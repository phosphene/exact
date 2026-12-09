import Exact.Category.Core
import Exact.Category.Core.Op
import Exact.Category.TypeCat
import Exact.Category.Product
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

universe u

/-!
# Exact.Functor.Representable.Bifunctor (The Hom Bifunctor Hom(-, -))

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Functors of Two Variables", pp. 244–248).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.3.

## Content
The Hom bifunctor $\operatorname{Hom}(-, -) : C^{\text{op}} \times C \⥤ \mathbf{Type}$.
-/

namespace Exact.Functor.Representable

open Exact
open Exact.Category.Product

/-- Auxiliary object map: (X, Y) ↦ X.unop ⟶ Y. -/
def homBifunctorObj {C : Type (u + 1)} [Category.{u} C] (P : Op C × C) : Type u :=
  P.1.unop ⟶ P.2

/-- Auxiliary morphism map: (f : P ⟶ Q) ↦ (h : P.1.unop ⟶ P.2) ↦ f.fst ≫ h ≫ f.snd. -/
def homBifunctorMap {C : Type (u + 1)} [Category.{u} C] {P Q : Op C × C} (f : P ⟶ Q) :
    homBifunctorObj P ⟶ homBifunctorObj Q :=
  fun (h : homBifunctorObj P) => (f.fst : Q.1.unop ⟶ P.1.unop) ≫ h ≫ f.snd

/-- The Hom bifunctor Hom(-, -) : (Op C × C) ⥤ Type u. -/
def homBifunctor {C : Type (u + 1)} [Category.{u} C] : Functor (Op C × C) (Type u) where
  obj := homBifunctorObj
  map := homBifunctorMap
  map_id P := by
    funext h
    dsimp [homBifunctorMap, homBifunctorObj]
    calc
      (𝟙 P.1.unop : P.1.unop ⟶ P.1.unop) ≫ h ≫ (𝟙 P.2 : P.2 ⟶ P.2)
        = h ≫ 𝟙 P.2 := by rw [IsLeftUnital.id_comp]
      _ = h := by rw [IsRightUnital.comp_id]
  map_comp {P Q R} f g := by
    funext h
    dsimp [homBifunctorMap, homBifunctorObj, HasComp.comp]
    let f1 : Q.1.unop ⟶ P.1.unop := f.fst
    let g1 : R.1.unop ⟶ Q.1.unop := g.fst
    let f2 : P.2 ⟶ Q.2 := f.snd
    let g2 : Q.2 ⟶ R.2 := g.snd
    change (g1 ≫ f1) ≫ (h ≫ (f2 ≫ g2)) = (g1 ≫ ((f1 ≫ (h ≫ f2)) ≫ g2))
    simp only [IsAssociative.assoc]

end Exact.Functor.Representable
