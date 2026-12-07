import Exact.Ground.Order.WellOrdered.Core

universe u

/-!
# Exact.Ground.Order.WellOrdered.Linearity (Linearity Forcing by Well-Ordering)

## Conceptual Insight
Mac Lane's Formulation 1 (`IsWellOrderedSub le S`) requires every nonempty subset to possess
a *least* element (`m ≤ c` for all `c`). By instantiating `C` on a two-element subset `{x, y}`,
well-ordering unconditionally forces linearity on `S`, distinguishing it from general
partial well-foundedness.
-/

namespace Exact.Ground.Order

variable {α : Type u}

/-- Two-element pair collection `{x, y}` as a predicate. -/
def Pair (x y : α) : α → Prop :=
  fun z => z = x ∨ z = y

/-- The pair `{x, y}` is always nonempty. -/
theorem pair_nonempty (x y : α) : ∃ z, Pair x y z :=
  ⟨x, Or.inl rfl⟩

/-- If both elements belong to `S`, `{x, y}` is a subcollection of `S`. -/
theorem pair_sub {S : α → Prop} {x y : α} (hx : S x) (hy : S y) :
    ∀ z, Pair x y z → S z
  | _, Or.inl rfl => hx
  | _, Or.inr rfl => hy

/-- The pair `{x, y}` forms a valid `IsNonemptySub` of `S`. -/
theorem pair_isNonemptySub {S : α → Prop} {x y : α} (hx : S x) (hy : S y) :
    IsNonemptySub (Pair x y) S :=
  ⟨pair_sub hx hy, pair_nonempty x y⟩

/-- Linearity Forcing Theorem:
    Any set `S` well-ordered under a weak relation `le` is totally ordered. -/
theorem isWellOrderedSub_total {le : Rel α} {S : α → Prop}
    (hS : IsWellOrderedSub le S) (x y : α) (hx : S x) (hy : S y) :
    le x y ∨ le y x := by
  rcases hS (Pair x y) (pair_isNonemptySub hx hy) with ⟨m, hm_least⟩
  rcases hm_least.1 with rfl | rfl
  · left; exact hm_least.2 y (Or.inr rfl)
  · right; exact hm_least.2 x (Or.inl rfl)

end Exact.Ground.Order
