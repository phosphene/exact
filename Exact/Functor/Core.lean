import Exact.Category.Core
import Exact.Syntax.Free

universe v1 v2 u1 u2 u v

/-!
# Exact.Functor (Layer 5: Decomposed Functors & Natural Transformations)

## Conceptual Genealogy
- Birkhoff & Mac Lane (1941), *A Survey of Modern Algebra*, Chapter VI.5 ("Homomorphisms") & Chapter XI.2 ("Isotone Maps").
- Eilenberg & Mac Lane (1945), "General Theory of Natural Equivalences", Sections 3 & 5.
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter I.3 & Chapter I.4.

## Background Realization
In classical algebra [BM41], a homomorphism unbundles an underlying carrier function
from the equational proofs of identity and operation preservation.
Similarly, natural transformations formalize why canonical mappings (such as double duals)
commute with all homomorphisms without choosing coordinates.
Decomposing `Prefunctor` from `PreservesId`, `PreservesComp`, and `IsNatural`
preserves exact axiomatic minimality and enables the universal evaluation of free categories.
-/

namespace Exact

/-- Layer 5a: Morphism of Quivers (raw graph map / prefunctor data).
    Genealogy: [BM41] Ch. XI.2 (order-preserving maps) -> [EM45] Sec. 3 -> [CWM71] Ch. I.3. -/
structure Prefunctor (C : Type u1) (D : Type u2) [Quiver.{v1} C] [Quiver.{v2} D] where
  obj : C → D
  map {X Y : C} : (X ⟶ Y) → (obj X ⟶ obj Y)

/-- Layer 5b: Atomic identity preservation law.
    Genealogy: [BM41] Ch. VI.5 -> [CWM71] Ch. I.3. -/
class PreservesId {C : Type u1} {D : Type u2}
    [Quiver.{v1} C] [HasId.{v1} C] [Quiver.{v2} D] [HasId.{v2} D]
    (F : Prefunctor C D) : Prop where
  map_id (X : C) : F.map (𝟙 X) = 𝟙 (F.obj X)

/-- Layer 5c: Atomic composition preservation law.
    Genealogy: [BM41] Ch. VI.5 -> [CWM71] Ch. I.3. -/
class PreservesComp {C : Type u1} {D : Type u2}
    [Quiver.{v1} C] [HasComp.{v1} C] [Quiver.{v2} D] [HasComp.{v2} D]
    (F : Prefunctor C D) : Prop where
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) = F.map f ≫ F.map g

/-- Layer 5d: Complete Functor structure assembled from Prefunctor and preservation laws. -/
structure Functor (C : Type u1) (D : Type u2)
    [Quiver.{v1} C] [HasId.{v1} C] [HasComp.{v1} C]
    [Quiver.{v2} D] [HasId.{v2} D] [HasComp.{v2} D] extends Prefunctor C D where
  map_id (X : C) : map (𝟙 X) = 𝟙 (obj X)
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = map f ≫ map g

instance {C : Type u1} {D : Type u2}
    [Quiver.{v1} C] [HasId.{v1} C] [HasComp.{v1} C]
    [Quiver.{v2} D] [HasId.{v2} D] [HasComp.{v2} D]
    (F : Functor C D) : PreservesId F.toPrefunctor where
  map_id := F.map_id

instance {C : Type u1} {D : Type u2}
    [Quiver.{v1} C] [HasId.{v1} C] [HasComp.{v1} C]
    [Quiver.{v2} D] [HasId.{v2} D] [HasComp.{v2} D]
    (F : Functor C D) : PreservesComp F.toPrefunctor where
  map_comp := F.map_comp

/-- Layer 5e: Naturality condition decoupled from component data.
    Genealogy: [BM41] Ch. VII.8 (double dual V**) -> [EM45] Sec. 5 -> [CWM71] Ch. I.4. -/
class IsNatural {C : Type u1} {D : Type u2}
    [Quiver.{v1} C] [Quiver.{v2} D] [HasComp.{v2} D]
    (F G : Prefunctor C D) (app : (X : C) → (F.obj X ⟶ G.obj X)) : Prop where
  naturality {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ app Y = app X ≫ G.map f

/-- Layer 5f: Natural Transformation between Prefunctors. -/
structure NatTrans {C : Type u1} {D : Type u2}
    [Quiver.{v1} C] [Quiver.{v2} D] [HasComp.{v2} D]
    (F G : Prefunctor C D) where
  app (X : C) : F.obj X ⟶ G.obj X
  naturality {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ app Y = app X ≫ G.map f

/-- Canonical evaluation of paths under a Prefunctor into any Category. -/
def evalFreePath {G : Type u} [Quiver.{v} G] {C : Type u1} [Category.{v1} C]
    (F : Prefunctor G C) {X Y : G} : Path X Y → (F.obj X ⟶ F.obj Y)
  | .nil => 𝟙 (F.obj X)
  | .cons e p => F.map e ≫ evalFreePath F p

theorem evalFree_comp {G : Type u} [Quiver.{v} G] {C : Type u1} [Category.{v1} C]
    (F : Prefunctor G C) : ∀ {X Y Z : G} (p : Path X Y) (q : Path Y Z),
    evalFreePath F (Path.append p q) = evalFreePath F p ≫ evalFreePath F q
  | _, _, _, .nil, q => by
    dsimp [Path.append, evalFreePath]
    rw [IsLeftUnital.id_comp]
  | _, _, _, .cons e p, q => by
    dsimp [Path.append, evalFreePath]
    rw [evalFree_comp F p q, IsAssociative.assoc]

/-- **Universal Extension (Mac Lane II.7):**
    Any quiver morphism extends uniquely to a functor on the free category. -/
def evalFreeFunctor {G : Type u} [Quiver.{v} G] {C : Type u1} [Category.{v1} C]
    (F : Prefunctor G C) : Functor (FreeCat G) C where
  obj X := F.obj X.as
  map p := evalFreePath F p
  map_id _ := rfl
  map_comp f g := evalFree_comp F f g

end Exact
