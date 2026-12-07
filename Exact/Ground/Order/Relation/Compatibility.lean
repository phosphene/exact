import Exact.Ground.Order.Relation.Core

universe u

/-!
# Exact.Ground.Order.Relation.Compatibility (Stratum B: Operational Compatibility)

## Conceptual Genealogy
- **Source:** Saunders Mac Lane & Garrett Birkhoff (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3 ("Ordered Domains", pp. 8–10).

## Stratum B Specification
Defines the algebraic compatibility predicates for binary relations:
1. `IsAddCompatible`: translation invariance $a < b \implies a + c < b + c$.
2. `IsAddCancelCompatible`: translation cancellation $a + c < b + c \implies a < b$.
3. `IsMulPosCompatible`: scaling by positive elements $a < b \land 0 < c \implies ac < bc$.
4. `IsLeftMulCompatible`: general monoid left-compatibility.
-/

namespace Exact.Ground.Order

section Compatibility

variable {α : Type u}

/-- Additive translation compatibility: a < b → a + c < b + c. -/
def IsAddCompatible [Add α] (R : Rel α) : Prop :=
  ∀ a b c, R a b → R (a + c) (b + c)

/-- Additive cancellation compatibility: a + c < b + c → a < b. -/
def IsAddCancelCompatible [Add α] (R : Rel α) : Prop :=
  ∀ a b c, R (a + c) (b + c) → R a b

/-- Multiplicative positive compatibility: a < b → 0 < c → ac < bc. -/
def IsMulPosCompatible [Mul α] [Zero α] (R : Rel α) : Prop :=
  ∀ a b c, R a b → R 0 c → R (a * c) (b * c)

/-- General monoid left-compatibility: a < b → ca < cb. -/
def IsLeftMulCompatible [Mul α] (R : Rel α) : Prop :=
  ∀ c a b, R a b → R (c * a) (c * b)

end Compatibility

end Exact.Ground.Order
