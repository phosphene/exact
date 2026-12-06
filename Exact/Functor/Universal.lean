import Exact.Category.Core
import Exact.Functor.Core

universe u1 u2 v1 v2

/-!
# Exact.Universal (Layer 6: Universal Arrows & Adjunctions)

## Conceptual Genealogy
- Birkhoff & Mac Lane (1941), *A Survey of Modern Algebra*, Chapter VI.10 ("Fundamental Theorem on Homomorphisms").
- Saunders Mac Lane (1963), *Homology*, Chapter V ("Tensor and Hom Products").
- Birkhoff & Mac Lane (1967), *Algebra*, Chapter IV.3 & Chapter IX.2 (universal mapping properties for quotients, products, tensors).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter III.1 & Chapter IV.1.

## Background Realization
In classical algebra [BM67], objects like free modules, quotients, and tensor products
are defined by universal mapping properties: specifying a canonical factoring morphism
through which every other map factors uniquely.
In [ML63], tensor and hom products are shown to be adjoint via the natural currying bijection.
Formalizing universal arrows and adjunctions over `Prefunctor` isolates these mapping properties
at the minimal operational level.
-/

namespace Exact

/-- Layer 6a: External Universal Mapping Property specification (Universal Arrow from an object `c` to a functor `S`).
    Genealogy: [BM41] Ch. VI.10 -> [BM67] Ch. IV.3 & IX.2 -> [CWM71] Ch. III.1 (p. 56). -/
class IsUniversalArrow {C : Type u1} {D : Type u2}
    [Quiver.{v1} C] [HasComp.{v1} C] [Quiver.{v2} D]
    (S : Prefunctor D C) (c : C) (r : D) (u : c ⟶ S.obj r) : Prop where
  exists_unique {d : D} (f : c ⟶ S.obj d) :
    ∃ (f_bar : r ⟶ d), (u ≫ S.map f_bar = f) ∧ (∀ (g : r ⟶ d), u ≫ S.map g = f → g = f_bar)

/-- Layer 6a Dual: Universal Arrow from a functor `S` to an object `c` (Co-Universal Arrow).
    Genealogy: [CWM71] Ch. III.1 (p. 57). Universal mapping property for Cartesian products and limits. -/
class IsUniversalArrowFrom {C : Type u1} {D : Type u2}
    [Quiver.{v1} C] [HasComp.{v1} C] [Quiver.{v2} D]
    (S : Prefunctor D C) (r : D) (c : C) (v : S.obj r ⟶ c) : Prop where
  exists_unique {d : D} (g : S.obj d ⟶ c) :
    ∃ (g_bar : d ⟶ r), (S.map g_bar ≫ v = g) ∧ (∀ (h : d ⟶ r), S.map h ≫ v = g → h = g_bar)

/-- Layer 6b: Hom-set bijection representation of an Adjunction `F ⊣ G`.
    Genealogy: [ML63] Ch. V (Tensor-Hom) -> [BM67] Ch. IX.4 -> [CWM71] Ch. IV.1. -/
structure Adjunction {C : Type u1} {D : Type u2}
    [Quiver.{v1} C] [HasComp.{v1} C] [Quiver.{v2} D] [HasComp.{v2} D]
    (F : Prefunctor C D) (G : Prefunctor D C) where
  homEquivLeft {X : C} {Y : D} : (F.obj X ⟶ Y) → (X ⟶ G.obj Y)
  homEquivRight {X : C} {Y : D} : (X ⟶ G.obj Y) → (F.obj X ⟶ Y)
  left_inv {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    homEquivRight (homEquivLeft f) = f
  right_inv {X : C} {Y : D} (g : X ⟶ G.obj Y) :
    homEquivLeft (homEquivRight g) = g
  natural_left {X1 X2 : C} {Y : D} (k : X1 ⟶ X2) (f : F.obj X2 ⟶ Y) :
    homEquivLeft (F.map k ≫ f) = k ≫ homEquivLeft f
  natural_right {X : C} {Y1 Y2 : D} (f : F.obj X ⟶ Y1) (h : Y1 ⟶ Y2) :
    homEquivLeft (f ≫ h) = homEquivLeft f ≫ G.map h

end Exact
