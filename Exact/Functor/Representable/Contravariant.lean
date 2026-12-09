import Exact.Category.Core
import Exact.Category.Core.Op
import Exact.Category.TypeCat
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

universe u

/-!
# Exact.Functor.Representable.Contravariant (Contravariant Hom-Functor h_Y)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Functors of Two Variables", pp. 244–248).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.3 & III.2.

## Content
The contravariant representable Hom-functor $h_Y = \operatorname{Hom}(-, Y) : C^{\text{op}} \⥤ \mathbf{Type}$.
-/

namespace Exact.Functor.Representable

open Exact

/-- The contravariant Hom-functor h_Y = Hom(-, Y) : (Op C) ⥤ Type u. -/
def homTo {C : Type (u + 1)} [Category.{u} C] (Y : C) : Functor (Op C) (Type u) where
  obj X := X.unop ⟶ Y
  map {X X'} (f : X ⟶ X') := fun (g : X.unop ⟶ Y) => (f : X'.unop ⟶ X.unop) ≫ g
  map_id X := by
    funext g
    exact IsLeftUnital.id_comp g
  map_comp {X X' X''} (f : X ⟶ X') (g : X' ⟶ X'') := by
    funext h
    -- map (f ≫ g) h = ((f ≫ g) : X''.unop ⟶ X.unop) ≫ h
    -- in Op C, f ≫ g is defined as g ≫ f in C, i.e., (g : X''.unop ⟶ X'.unop) ≫ (f : X'.unop ⟶ X.unop)
    -- so ((g ≫ f) ≫ h) = g ≫ (f ≫ h)
    -- in Type u, map f ≫ map g is map g ∘ map f, which evaluates to g ≫ (f ≫ h)
    exact IsAssociative.assoc (W := X''.unop) (X := X'.unop) (Y := X.unop) (Z := Y) g f h

end Exact.Functor.Representable
