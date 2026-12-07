import Exact.Ground.Order.Ordering.Models
import Exact.Ground.Order.Lattice.Universal

/-!
# Exact.Ground.Order.Lattice.Realizations.Div (Divisibility Lattice on Nat)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I & Chapter XI, Section 7 (pp. 314–318).

## Methodological Role
Establishes the divisibility lattice on `Nat`:
`Nat.gcd` is the universal meet, and `Nat.lcm` is the universal join over `natDvd`.
Contrasts with `Int`, where gcd is unique only up to associates ($\pm d$).
-/

namespace Exact.Ground.Order

local instance : LE Nat where
  le := natDvd

theorem dvd_iff_natDvd (a b : Nat) : a ∣ b ↔ natDvd a b := by
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩

/-- Nat.gcd is the greatest lower bound (meet) in the divisibility poset of Nat. -/
theorem natGcd_isMeet (a b : Nat) : IsMeet a b (Nat.gcd a b) := by
  intro z
  show natDvd z (Nat.gcd a b) ↔ natDvd z a ∧ natDvd z b
  rw [← dvd_iff_natDvd, ← dvd_iff_natDvd, ← dvd_iff_natDvd]
  exact Nat.dvd_gcd_iff

/-- Nat.lcm is the least upper bound (join) in the divisibility poset of Nat. -/
theorem natLcm_isJoin (a b : Nat) : IsJoin a b (Nat.lcm a b) := by
  intro z
  show natDvd (Nat.lcm a b) z ↔ natDvd a z ∧ natDvd b z
  rw [← dvd_iff_natDvd, ← dvd_iff_natDvd, ← dvd_iff_natDvd]
  exact Nat.lcm_dvd_iff

end Exact.Ground.Order
