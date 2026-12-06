import Exact.Category.Core

universe v u

/-!
# Exact.Free (Layer 4: Syntactic Words & Free Categories)

## Conceptual Genealogy
- Birkhoff & Mac Lane (1941), *A Survey of Modern Algebra*, Chapter VI.12 ("Free Groups & Words").
- Birkhoff & Mac Lane (1967), *Algebra*, Chapter II.7 ("Free Monoids").
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.7 ("Free Categories on Graphs").

## Background Realization
In classical algebra, free algebraic structures are built by formal sequences of generators (words).
Concatenation of words is associative strictly by structural induction on word length,
without equivalence classes or quotient structures.
Promoting a single alphabet to a quiver yields `Path X Y`, turning categorical axioms
into pure structural recursion.
-/

namespace Exact

/-- Layer 4a: Composable syntactic words (paths) over a raw Quiver.
    Genealogy: [BM41] Ch. VI.12 (words) -> [BM67] Ch. II.7 -> [CWM71] Ch. II.7. -/
inductive Path {Obj : Type u} [Quiver.{v} Obj] : Obj → Obj → Type (max u v) where
  | nil {X : Obj} : Path X X
  | cons {X Y Z : Obj} (e : X ⟶ Y) (p : Path Y Z) : Path X Z

/-- Concatenation of syntactic paths. -/
def Path.append {Obj : Type u} [Quiver.{v} Obj] {X Y Z : Obj} :
    Path X Y → Path Y Z → Path X Z
  | .nil, q => q
  | .cons e p, q => .cons e (Path.append p q)

theorem Path.append_nil {Obj : Type u} [Quiver.{v} Obj] {X Y : Obj} (p : Path X Y) :
    Path.append p .nil = p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    dsimp [Path.append]
    rw [ih]

theorem Path.append_assoc {Obj : Type u} [Quiver.{v} Obj] {W X Y Z : Obj}
    (p : Path W X) (q : Path X Y) (r : Path Y Z) :
    Path.append (Path.append p q) r = Path.append p (Path.append q r) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    dsimp [Path.append]
    rw [ih]

/-- Wrapper equipping any Quiver with its Free Category structure. -/
structure FreeCat (Obj : Type u) where
  as : Obj

instance (Obj : Type u) [Quiver.{v} Obj] : Quiver.{max u v} (FreeCat Obj) where
  Hom X Y := Path X.as Y.as

instance (Obj : Type u) [Quiver.{v} Obj] : HasId.{max u v} (FreeCat Obj) where
  id _ := Path.nil

instance (Obj : Type u) [Quiver.{v} Obj] : HasComp.{max u v} (FreeCat Obj) where
  comp p q := Path.append p q

instance (Obj : Type u) [Quiver.{v} Obj] : IsAssociative (FreeCat Obj) where
  assoc p q r := Path.append_assoc p q r

instance (Obj : Type u) [Quiver.{v} Obj] : IsLeftUnital (FreeCat Obj) where
  id_comp _ := rfl

instance (Obj : Type u) [Quiver.{v} Obj] : IsRightUnital (FreeCat Obj) where
  comp_id p := Path.append_nil p

instance (Obj : Type u) [Quiver.{v} Obj] : IsUnital (FreeCat Obj) where

instance (Obj : Type u) [Quiver.{v} Obj] : Category (FreeCat Obj) where

end Exact
