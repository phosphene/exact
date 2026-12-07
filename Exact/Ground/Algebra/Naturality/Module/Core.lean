import Exact.Ground.Order.Base.Ring

open Exact.Ground.Order

universe u v

/-!
# Exact.Ground.Algebra.Naturality.Module.Core (Minimal Module Carrier)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter VII ("Vectors and Vector Spaces", pp. 159–165).
- **Role:** Minimal abelian group with scalar action over `CommRing R`.
-/

namespace Exact.Ground.Algebra.Naturality

/-- Minimal Module structure over a Commutative Ring with explicit operations. -/
class Module (R : Type u) [CommRing R] (M : Type v) extends Add M, Zero M, Neg M, Sub M where
  smul : R → M → M
  add_comm : ∀ x y : M, x + y = y + x
  add_assoc : ∀ x y z : M, (x + y) + z = x + (y + z)
  zero_add : ∀ x : M, 0 + x = x
  add_left_neg : ∀ x : M, -x + x = 0
  sub_eq_add_neg : ∀ x y : M, x - y = x + -y
  smul_add : ∀ (r : R) (x y : M), smul r (x + y) = smul r x + smul r y
  add_smul : ∀ (r s : R) (x : M), smul (r + s) x = smul r x + smul s x
  mul_smul : ∀ (r s : R) (x : M), smul (r * s) x = smul r (smul s x)
  one_smul : ∀ (x : M), smul 1 x = x

namespace Module

variable {R : Type u} [CommRing R] {M : Type v} [Module R M]

theorem add_right_neg (x : M) : x + -x = 0 := by
  rw [add_comm, add_left_neg]

theorem add_zero (x : M) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem sub_self (x : M) : x - x = 0 := by
  rw [sub_eq_add_neg, add_right_neg]

end Module

end Exact.Ground.Algebra.Naturality
