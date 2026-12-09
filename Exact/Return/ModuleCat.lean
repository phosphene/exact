import Exact.Ground.Algebra.Naturality.Module.Core
import Exact.Ground.Algebra.Naturality.Module.LinearMap
import Exact.Ground.Algebra.Naturality.Module.Category
import Exact.Category.Core

open Exact.Ground.Order
open Exact.Ground.Algebra.Naturality
open Exact

universe u

/-!
# Exact.Return.ModuleCat (Bundled Module Category `ModuleCat R`)

## Conceptual Genealogy
- **Source:** Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural Equivalences",
  Section 2 ("Categories", pp. 238–241); Saunders Mac Lane (1971), *Categories for the
  Working Mathematician*, Chapter I.1 ("Categories") & I.2 ("Examples").

## Methodological Role
Meserve Return Loop connecting Tier III (`Exact.Category.Core`) back to Tier I
(`Exact.Ground.Algebra.Naturality`) while keeping `Exact.Ground` strictly free of
category theory imports.
-/

namespace Exact.Return

section BundledModule

variable (R : Type u) [CommRing R]

/-- Bundled R-module object: packages carrier type and module axioms. -/
structure ModuleCat where
  carrier : Type u
  [isModule : Module R carrier]

attribute [instance] ModuleCat.isModule

/-- Coercion from bundled `ModuleCat R` to sort `Type u`. -/
instance : CoeSort (ModuleCat R) (Type u) where
  coe M := M.carrier

namespace ModuleCat

/-- Canonical smart constructor packaging an existing module into `ModuleCat R`. -/
def of (M : Type u) [Module R M] : ModuleCat R where
  carrier := M
  isModule := inferInstance

end ModuleCat

instance : Quiver.{u} (ModuleCat R) where
  Hom M N := LinearMap R (M : Type u) (N : Type u)

instance : HasId.{u} (ModuleCat R) where
  id M := idLinear (R := R) (M : Type u)

instance : HasComp.{u} (ModuleCat R) where
  comp f g := compLinear g f

instance : IsAssociative.{u} (ModuleCat R) where
  assoc f g h := comp_assoc h g f

instance : IsLeftUnital.{u} (ModuleCat R) where
  id_comp f := comp_id f

instance : IsRightUnital.{u} (ModuleCat R) where
  comp_id f := id_comp f

instance : IsUnital.{u} (ModuleCat R) where

instance : Category.{u} (ModuleCat R) where

end BundledModule

end Exact.Return
