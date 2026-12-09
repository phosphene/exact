import Exact.Homological.Preadditive.Core

universe v u

/-!
# Exact.Homological.Preadditive.Group (Hom-Set Abelian Group Properties)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.8 ("Ab-Categories", p. 28) and Chapter VIII.2 ("Additive Categories").

## Methodological Decomposition
Provides short equational projections for addition, negation, and zero on hom-sets:
`add_assoc'`, `zero_add'`, `add_zero'`, `add_left_neg'`, `add_comm'`, `add_right_neg'`, `sub_def`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Preadditive

variable {X Y : C}

theorem add_assoc' (f g h : X ⟶ Y) : (f + g) + h = f + (g + h) :=
  Preadditive.add_assoc f g h

theorem zero_add' (f : X ⟶ Y) : (0 : X ⟶ Y) + f = f :=
  Preadditive.zero_add f

theorem add_zero' (f : X ⟶ Y) : f + (0 : X ⟶ Y) = f :=
  Preadditive.add_zero f

theorem add_left_neg' (f : X ⟶ Y) : -f + f = 0 :=
  Preadditive.add_left_neg f

theorem add_comm' (f g : X ⟶ Y) : f + g = g + f :=
  Preadditive.add_comm f g

theorem add_right_neg' (f : X ⟶ Y) : f + (-f) = 0 := by
  rw [add_comm', add_left_neg']

theorem sub_def (f g : X ⟶ Y) : f - g = f + (-g) :=
  Preadditive.sub_eq_add_neg f g

end Preadditive

end Exact
