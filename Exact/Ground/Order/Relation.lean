import Batteries.Data.List.Basic

universe u

/-!
# Exact.Ground.Order.Relation (Detached Binary Relations & Two-Stratum Modularity)

## Conceptual Genealogy & Methodological Charter
- **Primary Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 3 ("Properties of Ordered Domains", pp. 8–11).
- **Secondary Lineage:** Bruce E. Meserve (1953), *Fundamental Concepts of Algebra*, § 1-13;
  G. T. Kneebone (1963), *Mathematical Logic and the Foundations of Mathematics*, Chapter 7.

## Epistemological Architecture: Two-Stratum Modularity
In `[BM41]` § 1.3, after an ordering is induced from a positive cone via difference ($a < b \iff b - a \in P$),
Mac Lane deduces two structurally distinct classes of properties:
1. **Stratum A (Pure Relational Stratum):** Transitivity, Irreflexivity, Asymmetry, and Trichotomy.
   These laws make **strictly zero reference to algebraic operations** ($+, \cdot, -, 0, 1$).
   They belong purely to the detached binary relation `R : α → α → Prop`.
2. **Stratum B (Operational Compatibility Interface):** Addition to an inequality ($a < b \implies a + c < b + c$)
   and multiplication of an inequality ($a < b \land 0 < c \implies ac < bc$). These govern how the detached
   relation couples back to algebraic carriers.

This module formalizes:
- **Unit 1:** Stratum A (Pure Relational Stratum, detached from algebra).
-/

namespace Exact.Ground.Order

/-- A binary relation on a carrier type `α`.
    Mac Lane [BM41] Ch. I.3 & Ch. XI: A propositional assertion relating pairs of elements. -/
def Rel (α : Type u) : Type u :=
  α → α → Prop

namespace Rel

variable {α : Type u}

/-- Mac Lane § 1.3: "the two equivalent statements a < b (read 'a is less than b')
    and b > a ('b is greater than a')".
    Converse is defined on arbitrary binary relations as pure argument transposition. -/
def converse (R : Rel α) : Rel α :=
  fun x y => R y x

@[simp] theorem converse_converse (R : Rel α) :
    converse (converse R) = R := by
  rfl

/-- Mac Lane § 1.3: "Also a ≤ b means that either a < b or a = b."
    Canonical extension of a strict relation to a reflexive weak relation. -/
def toWeak (R : Rel α) : Rel α :=
  fun x y => R x y ∨ x = y

/-- The canonical reduction of a weak relation to a strict irreflexive relation. -/
def toStrict (R : Rel α) : Rel α :=
  fun x y => R x y ∧ x ≠ y

/-- Relational composition (Peirce / Schröder / Birkhoff & Mac Lane Ch. XI).
    `(R ⨾ S) x z ↔ ∃ y, R x y ∧ S y z`. -/
def comp (R S : Rel α) : Rel α :=
  fun x z => ∃ y, R x y ∧ S y z

theorem comp_assoc (R S T : Rel α) :
    comp (comp R S) T = comp R (comp S T) := by
  funext x z
  apply propext
  constructor
  · rintro ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
    exact ⟨w, hxw, ⟨y, hwy, hyz⟩⟩
  · rintro ⟨w, hxw, ⟨y, hwy, hyz⟩⟩
    exact ⟨y, ⟨w, hxw, hwy⟩, hyz⟩

theorem converse_comp (R S : Rel α) :
    converse (comp R S) = comp (converse S) (converse R) := by
  funext z x
  apply propext
  constructor
  · rintro ⟨y, hxy, hyz⟩
    exact ⟨y, hyz, hxy⟩
  · rintro ⟨y, hyz, hxy⟩
    exact ⟨y, hxy, hyz⟩

end Rel

/-! ### Atomic Relational Predicates (Stratum A: Pure Relational Laws) -/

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

/-- Mac Lane § 1.3: "Law of trichotomy: For any a and b, one and only one of the
    relations a < b, a = b, or a > b holds."
    Formalized constructively as an exhaustive disjoint partition of pairs. -/
def IsTrichotomous {α : Type u} (R : Rel α) : Prop :=
  ∀ x y, (R x y ∧ ¬ (x = y) ∧ ¬ R y x) ∨
         (¬ R x y ∧ x = y ∧ ¬ R y x) ∨
         (¬ R x y ∧ ¬ (x = y) ∧ R y x)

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

/-- Duality: trichotomy is preserved under relational converse. -/
theorem converse_trichotomous {α : Type u} {R : Rel α} (h : IsTrichotomous R) :
    IsTrichotomous (Rel.converse R) := by
  intro x y
  have h_yx := h y x
  rcases h_yx with (h1 | h2 | h3)
  · left
    exact ⟨h1.1, fun heq => h1.2.1 heq.symm, h1.2.2⟩
  · right; left
    exact ⟨h2.1, h2.2.1.symm, h2.2.2⟩
  · right; right
    exact ⟨h3.1, fun heq => h3.2.1 heq.symm, h3.2.2⟩

/-- Mac Lane § 1.3: The weak relation `a ≤ b` is unconditionally reflexive. -/
theorem toWeak_refl {α : Type u} (R : Rel α) :
    IsRefl (Rel.toWeak R) := by
  intro x
  right
  rfl

/-- Mac Lane § 1.3: If strict relation `<` is transitive, its weak counterpart `≤` is transitive. -/
theorem toWeak_trans {α : Type u} {R : Rel α} (ht : IsTrans R) :
    IsTrans (Rel.toWeak R) := by
  intro x y z hxy hyz
  rcases hxy with h1 | rfl
  · rcases hyz with h2 | rfl
    · left; exact ht h1 h2
    · left; exact h1
  · exact hyz

/-- If strict relation `<` is asymmetric, weak relation `≤` is antisymmetric. -/
theorem toWeak_antisymm {α : Type u} {R : Rel α} (hasymm : IsAsymm R) :
    IsAntisymm (Rel.toWeak R) := by
  intro x y hxy hyx
  rcases hxy with h1 | rfl
  · rcases hyx with h2 | rfl
    · exact (hasymm h1 h2).elim
    · rfl
  · rfl

/-- If strict relation `<` is trichotomous, weak relation `≤` is total. -/
theorem toWeak_total {α : Type u} {R : Rel α} (htrich : IsTrichotomous R) :
    IsTotal (Rel.toWeak R) := by
  intro x y
  rcases htrich x y with (h1 | h2 | h3)
  · left; left; exact h1.1
  · left; right; exact h2.2.1
  · right; left; exact h3.2.2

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

/-- Mac Lane § 1.3: Trichotomy implies irreflexivity. -/
theorem trichotomous_irrefl {α : Type u} {R : Rel α} (h : IsTrichotomous R) :
    IsIrrefl R := by
  intro x hx
  rcases h x x with (h1 | h2 | h3)
  · exact h1.2.1 rfl
  · exact h2.1 hx
  · exact h3.2.1 rfl

/-- Mac Lane § 1.3: Trichotomy implies asymmetry. -/
theorem trichotomous_asymm {α : Type u} {R : Rel α} (h : IsTrichotomous R) :
    IsAsymm R := by
  intro x y hxy hyx
  rcases h x y with (h1 | h2 | h3)
  · exact h1.2.2 hyx
  · exact h2.1 hxy
  · exact h3.1 hxy

end Exact.Ground.Order
