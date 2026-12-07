import Exact.Ground.Order.Base
import Exact.Ground.Order.Relation
import Exact.Ground.Order.Ordering.Strict

universe u

/-!
# Exact.Ground.Order.Return.Ring (Loop 1: OrderedRing to PositiveCone Return Bridge)

## Conceptual Genealogy
- **Source:** Bruce E. Meserve (1955), Chapter 2; Garrett Birkhoff & Saunders Mac Lane (1941),
  Chapter I, Section 3, Exercise 8, p. 10.

## Methodological Role
Establishes the first Meserve return loop:
Takes a ring equipped with a compatible strict linear order (`OrderedRing`),
restricts to the positive fiber `P_< := {x : R | 0 < x}`, and proves that `P_<`
forms an authentic `PositiveCone R`.
Coupled with `relToPositiveCone_recovers`, this completes the round trip between
algebraic order bases (`Base`) and relational linear orderings (`Ordering`).
-/

namespace Exact.Ground.Order

/-- OrderedRing: A CommRing equipped with a compatible StrictLinearOrder. -/
class OrderedRing (R : Type u) extends CommRing R, StrictLinearOrder R where
  add_compat : IsAddCompatible (α := R) (· < ·)
  mul_pos_compat : IsMulPosCompatible (α := R) (· < ·)

/-- In any CommRing, `-0 = 0`. -/
theorem commRing_neg_zero {R : Type u} [CommRing R] : (-0 : R) = 0 := by
  have h := CommRing.add_left_neg (0 : R)
  rw [CommRing.add_zero] at h
  exact h

/-- The canonical positive cone extracted from an OrderedRing: `{x : R | 0 < x}`. -/
def orderedRingToPositiveCone (R : Type u) [h : OrderedRing R] : PositiveCone R :=
  relToPositiveCone (· < ·)
    StrictOrder.trans
    StrictLinearOrder.trichotomous
    h.add_compat
    h.mul_pos_compat

/-- Exact round-trip recovery: `(orderedRingToPositiveCone R).lt a b ↔ a < b`. -/
theorem orderedRingToPositiveCone_lt_iff (R : Type u) [h : OrderedRing R] (a b : R) :
    (orderedRingToPositiveCone R).lt a b ↔ a < b :=
  relToPositiveCone_recovers (· < ·)
    StrictOrder.trans
    StrictLinearOrder.trichotomous
    h.add_compat
    h.mul_pos_compat
    a b

/-- An element lies in the extracted cone iff it is strictly positive: `0 < x`. -/
theorem mem_orderedRingToPositiveCone_iff (R : Type u) [OrderedRing R] (x : R) :
    (orderedRingToPositiveCone R).mem x ↔ (0 : R) < x := by
  have h := orderedRingToPositiveCone_lt_iff R (0 : R) x
  dsimp [PositiveCone.lt] at h
  have h_sub : x - 0 = x := by
    rw [CommRing.sub_eq_add_neg, commRing_neg_zero, CommRing.add_zero]
  rw [h_sub] at h
  exact h

end Exact.Ground.Order
