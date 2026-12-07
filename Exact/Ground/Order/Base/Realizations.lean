import Exact.Ground.Order.Base.Meserve

/-!
# Exact.Ground.Order.Base.Realizations (Nat Additive & Divisibility Realizations)

## Conceptual Genealogy
- **Source:** Bruce E. Meserve (1953), § 1-13; Garrett Birkhoff & Saunders Mac Lane (1941), § 1.3.
- **Decomposition:** Breaks the 45-line `nat_trichotomy` into flat atomic comparison lemmas.
-/

namespace Exact.Ground.Order

/-- Unclosed subbase counter-model: singleton `{1}` fails transitivity (`1 + 1 = 2 ∉ {1}`). -/
def singletonOneSubbase : OrderSubbase Nat where
  mem x := x = 1

theorem singletonOne_not_trans :
    ¬ (∀ a b c : Nat, singletonOneSubbase.stepAdd a b → singletonOneSubbase.stepAdd b c → singletonOneSubbase.stepAdd a c) := by
  intro h
  have h01 : singletonOneSubbase.stepAdd 0 1 := ⟨1, rfl, rfl⟩
  have h12 : singletonOneSubbase.stepAdd 1 2 := ⟨1, rfl, rfl⟩
  have h02 := h 0 1 2 h01 h12
  rcases h02 with ⟨p, hp, h_eq⟩
  dsimp [singletonOneSubbase] at hp
  subst hp
  contradiction

/-- Concrete Realization 1: Additive base of non-zero natural numbers. -/
def natPositiveAddBase : AddOrderBase Nat where
  mem k := (k ≠ 0)
  add_closed {x _} _ hy := by
    cases x with
    | zero => contradiction
    | succ _ => simp

/-- Concrete Realization 2: Multiplicative base of natural numbers greater than 1,
    generating strict non-trivial divisibility on `Nat`. -/
def natDivisibilityBase : MulOrderBase Nat where
  mem k := (k > 1)
  mul_closed {x y} hx hy := by
    have hx2 : x ≥ 2 := hx
    have hy2 : y ≥ 2 := hy
    have : x * y ≥ 2 * 2 := Nat.mul_le_mul hx2 hy2
    omega

/-- The divisibility base ordering is non-linear: neither 2 divides 3 nor 3 divides 2. -/
theorem natDivisibilityBase_not_linear :
    ¬ (natDivisibilityBase.le 2 3 ∨ natDivisibilityBase.le 3 2) := by
  intro h
  rcases h with (⟨p, hp, h23⟩ | h_eq) | (⟨q, hq, h32⟩ | h_eq)
  · dsimp [natDivisibilityBase] at hp; omega
  · contradiction
  · dsimp [natDivisibilityBase] at hq; omega
  · contradiction

/-! ### Decomposed Nat Trichotomy -/

/-- Trichotomy branch for `a < b`. -/
theorem nat_trichotomy_lt {a b : Nat} (h : a < b) :
    (∃ d, natPositiveAddBase.mem d ∧ b = a + d) :=
  ⟨b - a, by dsimp [natPositiveAddBase]; omega, by omega⟩

/-- Trichotomy branch for `b < a`. -/
theorem nat_trichotomy_gt {a b : Nat} (h : b < a) :
    (∃ d, natPositiveAddBase.mem d ∧ a = b + d) :=
  ⟨a - b, by dsimp [natPositiveAddBase]; omega, by omega⟩

/-- Full trichotomy for natural numbers under the positive additive base. -/
theorem nat_trichotomy (a b : Nat) :
    (∃ d, natPositiveAddBase.mem d ∧ b = a + d) ∨
    (a = b) ∨
    (∃ d, natPositiveAddBase.mem d ∧ a = b + d) := by
  rcases Nat.lt_trichotomy a b with hab | rfl | hba
  · left; exact nat_trichotomy_lt hab
  · right; left; rfl
  · right; right; exact nat_trichotomy_gt hba

end Exact.Ground.Order
