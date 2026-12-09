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

/-- Three-fold morphism composition helper avoiding cross-universe coercion ambiguities. -/
def comp3 {C : Type (u + 1)} [Category.{u} C] {X Y Z W : C}
    (f1 : X ⟶ Y) (h : Y ⟶ Z) (f2 : Z ⟶ W) : X ⟶ W :=
  (f1 ≫ h) ≫ f2

theorem comp3_id {C : Type (u + 1)} [Category.{u} C] {Y Z : C} (h : Y ⟶ Z) :
    comp3 (𝟙 Y) h (𝟙 Z) = h := by
  dsimp [comp3]
  rw [IsLeftUnital.id_comp, IsRightUnital.comp_id]

theorem comp3_comp {C : Type (u + 1)} [Category.{u} C] {X Y Z W X' W' : C}
    (f1 : Y ⟶ Z) (h : Z ⟶ W) (f2 : W ⟶ X')
    (g1 : X ⟶ Y) (g2 : X' ⟶ W') :
    comp3 (g1 ≫ f1) h (f2 ≫ g2) = comp3 g1 (comp3 f1 h f2) g2 := by
  dsimp [comp3]
  simp only [IsAssociative.assoc]

/-- The Hom bifunctor Hom(-, -) : (Op C × C) ⥤ Type u. -/
def homBifunctor {C : Type (u + 1)} [Category.{u} C] : Functor (Op C × C) (Type u) where
  obj P := P.1.unop ⟶ P.2
  map {P Q} f := fun (h : P.1.unop ⟶ P.2) =>
    comp3 (show Q.1.unop ⟶ P.1.unop from f.fst) h f.snd
  map_id P := by
    funext (h : P.1.unop ⟶ P.2)
    exact comp3_id h
  map_comp {P Q R} f g := by
    funext (h : P.1.unop ⟶ P.2)
    have := comp3_comp (show Q.1.unop ⟶ P.1.unop from f.fst) h (show P.2 ⟶ Q.2 from f.snd)
                       (show R.1.unop ⟶ Q.1.unop from g.fst) (show Q.2 ⟶ R.2 from g.snd)
    exact this

end Exact.Functor.Representable
