import Exact

/-!
# Tests.Models.CounterModels (Formal Impossibility & Limiting Model Proofs)

Proves formally that limiting/degenerate models fail stronger axioms,
guarding against vacuous definitions.
-/

namespace Tests.Models

open Exact
open Exact.Ground.Order

/-- The empty category satisfies `Category` and `Preadditive` vacuously... -/
instance : Quiver.{0} Empty where
  Hom e _ := nomatch e

instance : HasId.{0} Empty where
  id e := nomatch e

instance : HasComp.{0} Empty where
  comp {e} _ _ := nomatch e

instance : IsAssociative.{0} Empty where
  assoc {e} _ _ _ := nomatch e

instance : IsLeftUnital.{0} Empty where
  id_comp {e} _ := nomatch e

instance : IsRightUnital.{0} Empty where
  comp_id {e} _ := nomatch e

instance : IsUnital.{0} Empty where

instance : Category.{0} Empty where

instance : Preadditive Empty where
  homAdd {e} _ := nomatch e
  homZero {e} _ := nomatch e
  homNeg {e} _ := nomatch e
  homSub {e} _ := nomatch e
  add_assoc {e} _ _ _ := nomatch e
  zero_add {e} _ := nomatch e
  add_zero {e} _ := nomatch e
  add_left_neg {e} _ := nomatch e
  add_comm {e} _ := nomatch e
  sub_eq_add_neg {e} _ := nomatch e
  comp_add {e} _ _ _ := nomatch e
  add_comp {e} _ _ _ := nomatch e

/-- ...yet `Empty` is NOT abelian because `IsAbelian` requires `HasZeroObject`. -/
theorem empty_not_abelian : ¬ Nonempty (IsAbelian Empty) := by
  rintro ⟨h⟩
  exact Empty.elim h.zero

/-- `Bowtie` is a poset without joins. -/
theorem counter_bowtie_no_join : ¬ ∃ j : Bowtie, IsJoin Bowtie.a1 Bowtie.a2 j :=
  Bowtie.bowtie_no_join

/-- Divisibility on `Int` is a preorder that fails antisymmetry. -/
theorem counter_intDvd_not_antisymm : ¬ IsAntisymm (α := Int) intDvd :=
  intDvd_not_antisymm

/-- `ZMod 4` has zero divisors and therefore admits no `PositiveCone`. -/
theorem counter_zmod4_no_positive_cone : ¬ Nonempty (PositiveCone (Exact.Model.ZMod 4)) :=
  Exact.Model.ZMod.zmod4_no_positive_cone

/-- Sharpness of Mac Lane 1945 Footnote 2: in characteristic 3, a nonzero bilinear form
    can be invariant under `homothety (1 + 1)`. -/
theorem counter_zmod3_nonzero_invariant_bilinear :
    Exact.Ground.Algebra.Naturality.IsInvariant Exact.Model.zmod3Bilinear
      (Exact.Ground.Algebra.Naturality.homothety (R := Exact.Model.ZMod 3) (M := Exact.Model.FinVec (Exact.Model.ZMod 3) 1) (1 + 1)) ∧
    Exact.Model.zmod3Bilinear.toFun (fun _ => 1) (fun _ => 1) ≠ 0 :=
  ⟨Exact.Model.zmod3Bilinear_invariant, Exact.Model.zmod3Bilinear_nonzero⟩

end Tests.Models
