import Exact.Ground.Order.Base
import Exact.Ground.Order.Ordering
import Exact.Ground.Order.Return.Ring

/-!
# Exact.Model.IntRing (Computable Ordered Commutative Ring `Int`)

Concrete computable realization of `CommRing`, `PositiveCone`, `StrictLinearOrder`,
and `OrderedRing` on Lean's `Int`.
-/

namespace Exact.Model

open Exact.Ground.Order

instance instCommRingInt : CommRing Int where
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  sub_eq_add_neg _ _ := Int.sub_eq_add_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  one_ne_zero := by decide

/-- Computable positive cone on `Int`: `{x : Int | 0 < x}`. -/
def intPositiveCone : PositiveCone Int where
  mem x := 0 < x
  add_closed hx hy := by omega
  mul_closed {x y} hx hy := Int.mul_pos hx hy
  trichotomy x := by
    by_cases h1 : 0 < x
    · exact Or.inl ⟨h1, by omega, by omega⟩
    · by_cases h2 : x = 0
      · exact Or.inr (Or.inl ⟨h1, h2, by omega⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, by omega⟩)

instance instStrictOrderInt : StrictOrder Int where
  irrefl _ h := Int.lt_irrefl _ h
  trans {_ _ _} h1 h2 := Int.lt_trans h1 h2

instance instStrictLinearOrderInt : StrictLinearOrder Int where
  trichotomous a b := by
    by_cases h1 : a < b
    · exact Or.inl ⟨h1, by omega, by omega⟩
    · by_cases h2 : a = b
      · exact Or.inr (Or.inl ⟨h1, h2, by omega⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, by omega⟩)

instance instOrderedRingInt : OrderedRing Int where
  add_compat a b c h := by omega
  mul_pos_compat a b c hab hc := by
    have hdiff : 0 < b - a := by omega
    have hmul : 0 < (b - a) * c := Int.mul_pos hdiff hc
    have hsub : (b - a) * c = b * c - a * c := Int.sub_mul b a c
    omega

end Exact.Model
