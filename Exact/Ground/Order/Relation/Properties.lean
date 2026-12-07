import Exact.Ground.Order.Relation.Core

universe u

/-!
# Exact.Ground.Order.Relation.Properties (Stratum A: Atomic Predicates & Duality)

## Conceptual Genealogy
- **Source:** Saunders Mac Lane & Garrett Birkhoff (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 2 ("Binary Relations", pp. 6–7) & Section 3 ("Ordered Domains", p. 8).

## Stratum A Purity
Defines atomic relational predicates (Reflexivity, Irreflexivity, Transitivity,
Symmetry, Asymmetry, Antisymmetry, Totality) and verifies the converse-duality quartet.
-/

namespace Exact.Ground.Order

/-- Reflexivity: every element relates to itself. -/
def IsRefl {α : Type u} (R : Rel α) : Prop :=
  ∀ x, R x x

/-- Irreflexivity: no element relates to itself. -/
def IsIrrefl {α : Type u} (R : Rel α) : Prop :=
  ∀ x, ¬ R x x

/-- Transitivity: Mac Lane § 1.3 "If a < b and b < c, then a < c." -/
def IsTrans {α : Type u} (R : Rel α) : Prop :=
  ∀ ⦃x y z⦄, R x y → R y z → R x z

/-- Symmetry: relation is invariant under argument transposition. -/
def IsSymm {α : Type u} (R : Rel α) : Prop :=
  ∀ ⦃x y⦄, R x y → R y x

/-- Asymmetry: if `x` relates to `y`, then `y` cannot relate to `x`. -/
def IsAsymm {α : Type u} (R : Rel α) : Prop :=
  ∀ ⦃x y⦄, R x y → ¬ R y x

/-- Antisymmetry: mutual relationship forces equality. -/
def IsAntisymm {α : Type u} (R : Rel α) : Prop :=
  ∀ ⦃x y⦄, R x y → R y x → x = y

/-- Totality: any two elements are comparable. -/
def IsTotal {α : Type u} (R : Rel α) : Prop :=
  ∀ x y, R x y ∨ R y x

/-! ### Structural Theorems of Stratum A -/

/-- Asymmetry decomposes precisely into irreflexivity and antisymmetry. -/
theorem isAsymm_iff_irrefl_and_antisymm {α : Type u} (R : Rel α) :
    IsAsymm R ↔ IsIrrefl R ∧ IsAntisymm R := by
  constructor
  · intro h
    constructor
    · intro x hx
      exact h hx hx
    · intro x y hxy hyx
      exact (h hxy hyx).elim
  · rintro ⟨hirr, hanti⟩ x y hxy hyx
    have h_eq := hanti hxy hyx
    subst h_eq
    exact hirr x hxy

/-- Duality: transitivity is preserved under relational converse (`<` trans implies `>` trans). -/
theorem converse_trans {α : Type u} {R : Rel α} (h : IsTrans R) :
    IsTrans (Rel.converse R) := by
  intro x y z hxy hyz
  exact h hyz hxy

/-- Duality: irreflexivity is preserved under relational converse. -/
theorem converse_irrefl {α : Type u} {R : Rel α} (h : IsIrrefl R) :
    IsIrrefl (Rel.converse R) := by
  intro x hx
  exact h x hx

/-- Duality: asymmetry is preserved under relational converse. -/
theorem converse_asymm {α : Type u} {R : Rel α} (h : IsAsymm R) :
    IsAsymm (Rel.converse R) := by
  intro x y hxy
  exact h hxy

/-- Strict reduction is unconditionally irreflexive. -/
theorem toStrict_irrefl {α : Type u} (R : Rel α) :
    IsIrrefl (Rel.toStrict R) := by
  intro x hx
  exact hx.2 rfl

/-- If weak relation `≤` is transitive and antisymmetric, its strict counterpart `<` is transitive. -/
theorem toStrict_trans {α : Type u} {R : Rel α} (ht : IsTrans R) (ha : IsAntisymm R) :
    IsTrans (Rel.toStrict R) := by
  intro x y z hxy hyz
  refine ⟨ht hxy.1 hyz.1, ?_⟩
  intro hxz
  subst hxz
  have heq := ha hxy.1 hyz.1
  exact hxy.2 heq

end Exact.Ground.Order
