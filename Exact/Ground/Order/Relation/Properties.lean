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

section Properties

variable {α : Type u}

/-- Reflexivity: every element relates to itself. -/
def IsRefl (R : Rel α) : Prop := ∀ x, R x x

/-- Irreflexivity: no element relates to itself. -/
def IsIrrefl (R : Rel α) : Prop := ∀ x, ¬ R x x

/-- Transitivity: Mac Lane § 1.3 "If a < b and b < c, then a < c." -/
def IsTrans (R : Rel α) : Prop := ∀ ⦃x y z⦄, R x y → R y z → R x z

/-- Symmetry: relation is invariant under argument transposition. -/
def IsSymm (R : Rel α) : Prop := ∀ ⦃x y⦄, R x y → R y x

/-- Asymmetry: if `x` relates to `y`, then `y` cannot relate to `x`. -/
def IsAsymm (R : Rel α) : Prop := ∀ ⦃x y⦄, R x y → ¬ R y x

/-- Antisymmetry: mutual relationship forces equality. -/
def IsAntisymm (R : Rel α) : Prop := ∀ ⦃x y⦄, R x y → R y x → x = y

/-- Totality: any two elements are comparable. -/
def IsTotal (R : Rel α) : Prop := ∀ x y, R x y ∨ R y x

/-! ### Structural Theorems of Stratum A -/

/-- Asymmetry decomposes precisely into irreflexivity and antisymmetry. -/
theorem isAsymm_iff_irrefl_and_antisymm (R : Rel α) :
    IsAsymm R ↔ IsIrrefl R ∧ IsAntisymm R := by
  constructor
  · intro h
    refine ⟨fun x hx => h hx hx, fun _ _ hxy hyx => (h hxy hyx).elim⟩
  · rintro ⟨hirr, hanti⟩ x y hxy hyx
    have h_eq := hanti hxy hyx
    subst h_eq
    exact hirr x hxy

/-- Duality: transitivity is preserved under relational converse (`<` trans implies `>` trans). -/
theorem converse_trans {R : Rel α} (h : IsTrans R) : IsTrans (Rel.converse R) :=
  fun _ _ _ hxy hyz => h hyz hxy

/-- Duality: irreflexivity is preserved under relational converse. -/
theorem converse_irrefl {R : Rel α} (h : IsIrrefl R) : IsIrrefl (Rel.converse R) :=
  fun x hx => h x hx

/-- Duality: asymmetry is preserved under relational converse. -/
theorem converse_asymm {R : Rel α} (h : IsAsymm R) : IsAsymm (Rel.converse R) :=
  fun _ _ hxy => h hxy

/-- Strict reduction is unconditionally irreflexive. -/
theorem toStrict_irrefl (R : Rel α) : IsIrrefl (Rel.toStrict R) :=
  fun _ hx => hx.2 rfl

/-- If weak relation `≤` is transitive and antisymmetric, its strict counterpart `<` is transitive. -/
theorem toStrict_trans {R : Rel α} (ht : IsTrans R) (ha : IsAntisymm R) :
    IsTrans (Rel.toStrict R) := by
  intro x y z hxy hyz
  refine ⟨ht hxy.1 hyz.1, ?_⟩
  intro hxz
  subst hxz
  exact hxy.2 (ha hxy.1 hyz.1)

end Properties

end Exact.Ground.Order
