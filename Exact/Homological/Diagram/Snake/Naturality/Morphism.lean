import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Diagram.Snake.Data

universe v u

/-!
# Exact.Homological.Diagram.Snake.Naturality.Morphism (Morphism of Snake Diagrams)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 3–5 ("Naturality").
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.4.
- Saunders Mac Lane (1963), *Homology*, Chapter II.4.

## Content
`SnakeMorphism`: Morphism between two Snake diagram systems (a 3D commutative prism).
Includes commuting faces across top, middle, and bottom short exact sequence rows.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism between two Snake diagrams: commuting 3D prism arrows between
    `(top, mid, bot)` and `(top', mid', bot')`. -/
structure SnakeMorphism {A B C_obj A' B' C'_obj : C}
    {A₂ B₂ C_obj₂ A'₂ B'₂ C'_obj₂ : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (m₂ : A₂ ⟶ B₂) (e₂ : B₂ ⟶ C_obj₂) (m'₂ : A'₂ ⟶ B'₂) (e'₂ : B'₂ ⟶ C'_obj₂)
    (f₂ : A₂ ⟶ A'₂) (g₂ : B₂ ⟶ B'₂) (h₂ : C_obj₂ ⟶ C'_obj₂) where
  α : A ⟶ A₂
  β : B ⟶ B₂
  γ : C_obj ⟶ C_obj₂
  α' : A' ⟶ A'₂
  β' : B' ⟶ B'₂
  γ' : C'_obj ⟶ C'_obj₂
  comm_m : m ≫ β = α ≫ m₂
  comm_e : e ≫ γ = β ≫ e₂
  comm_m' : m' ≫ β' = α' ≫ m'₂
  comm_e' : e' ≫ γ' = β' ≫ e'₂
  comm_f : f ≫ α' = α ≫ f₂
  comm_g : g ≫ β' = β ≫ g₂
  comm_h : h ≫ γ' = γ ≫ h₂

end Exact
