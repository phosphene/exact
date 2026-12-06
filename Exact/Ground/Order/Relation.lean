import Exact.Ground.Order.Base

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



/-!
# Unit 2: The Forward Bridge (Base ──> Relation)

Formalizes the genetic emergence of binary relations from operational substrates:
- Track 1 (Meserve): AddOrderBase / MulOrderBase transition witnesses.
- Track 2 (Mac Lane): PositiveCone difference ordering.
-/

section MeserveTrack

variable {M : Type u}

/-- Induced binary relation from an additive order base via Meserve transition witnesses. -/
def AddOrderBase.toRel [Add M] (B : AddOrderBase M) : Rel M :=
  fun a b => ∃ p, B.mem p ∧ b = a + p

theorem AddOrderBase.toRel_trans [Add M] (h_assoc : ∀ x y z : M, (x + y) + z = x + (y + z))
    (B : AddOrderBase M) : IsTrans B.toRel := by
  intro a b c ⟨p, hp, hb⟩ ⟨q, hq, hc⟩
  refine ⟨p + q, B.add_closed hp hq, ?_⟩
  rw [hc, hb, h_assoc]

/-- Induced binary relation from a multiplicative order base. -/
def MulOrderBase.toRel [Mul M] (B : MulOrderBase M) : Rel M :=
  fun a b => ∃ p, B.mem p ∧ b = a * p

theorem MulOrderBase.toRel_trans [Mul M] (h_assoc : ∀ x y z : M, (x * y) * z = x * (y * z))
    (B : MulOrderBase M) : IsTrans B.toRel := by
  intro a b c ⟨p, hp, hb⟩ ⟨q, hq, hc⟩
  refine ⟨p * q, B.mul_closed hp hq, ?_⟩
  rw [hc, hb, h_assoc]

/-- Concrete realization on Nat: additive order base relation is irreflexive. -/
theorem natPositiveAddBase_toRel_irrefl :
    IsIrrefl natPositiveAddBase.toRel := by
  intro a ⟨p, hp, hb⟩
  dsimp [natPositiveAddBase, OrderSubbase.mem] at hp
  omega

/-- Concrete realization on Nat: additive order base relation is asymmetric. -/
theorem natPositiveAddBase_toRel_asymm :
    IsAsymm natPositiveAddBase.toRel := by
  intro a b ⟨p, hp, hb⟩ ⟨q, hq, ha⟩
  dsimp [natPositiveAddBase, OrderSubbase.mem] at hp hq
  omega

/-- Concrete realization on Nat: additive order base relation is trichotomous. -/
theorem natPositiveAddBase_toRel_trichotomous :
    IsTrichotomous natPositiveAddBase.toRel := by
  intro a b
  rcases Nat.lt_trichotomy a b with (hab | rfl | hba)
  · left
    refine ⟨⟨b - a, ?_, ?_⟩, ?_, ?_⟩
    · dsimp [natPositiveAddBase, OrderSubbase.mem]; omega
    · omega
    · intro heq; subst heq; omega
    · intro ⟨q, hq, ha⟩; dsimp [natPositiveAddBase, OrderSubbase.mem] at hq; omega
  · right; left
    refine ⟨?_, rfl, ?_⟩
    · intro ⟨p, hp, hb⟩; dsimp [natPositiveAddBase, OrderSubbase.mem] at hp; omega
    · intro ⟨q, hq, ha⟩; dsimp [natPositiveAddBase, OrderSubbase.mem] at hq; omega
  · right; right
    refine ⟨?_, ?_, ⟨a - b, ?_, ?_⟩⟩
    · intro ⟨p, hp, hb⟩; dsimp [natPositiveAddBase, OrderSubbase.mem] at hp; omega
    · intro heq; subst heq; omega
    · dsimp [natPositiveAddBase, OrderSubbase.mem]; omega
    · omega

end MeserveTrack

section MacLaneTrack

variable {R : Type u} [CommRing R] (P : PositiveCone R)

/-- Mac Lane § 1.3: "the relation a < b holds if and only if the difference b - a is a positive integer."
    Detached binary relation induced by a positive cone. -/
def PositiveCone.toRel : Rel R :=
  fun a b => P.lt a b

theorem PositiveCone.toRel_trans :
    IsTrans P.toRel := by
  intro a b c hab hbc
  exact P.lt_trans hab hbc

theorem PositiveCone.toRel_irrefl :
    IsIrrefl P.toRel := by
  intro a ha
  exact P.lt_irrefl a ha

theorem PositiveCone.toRel_asymm :
    IsAsymm P.toRel := by
  intro a b hab
  exact P.lt_asymm hab

theorem diff_eq_zero_iff (a b : R) : b - a = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (b - a) + a = 0 + a := by rw [h]
    rw [CommRing.zero_add] at h1
    rw [CommRing.sub_eq_add_neg] at h1
    rw [CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero] at h1
    exact h1.symm
  · rintro rfl
    exact CommRing.sub_self a

theorem PositiveCone.toRel_trichotomous :
    IsTrichotomous P.toRel := by
  intro a b
  rcases P.trichotomy (b - a) with (hpos | hzero | hneg)
  · left
    refine ⟨hpos.1, ?_, ?_⟩
    · intro heq
      subst heq
      have hz : a - a = 0 := CommRing.sub_self a
      have hp := hpos.1
      have hne := hpos.2.1
      exact hne hz
    · intro hba
      exact P.lt_asymm hpos.1 hba
  · right; left
    have heq : a = b := (diff_eq_zero_iff a b).mp hzero.2.1
    refine ⟨?_, heq, ?_⟩
    · intro hab
      have hz : b - a = 0 := hzero.2.1
      have hnot : ¬ P.mem (b - a) := hzero.1
      exact hnot hab
    · intro hba
      have heq_ba : a - b = 0 := by
        have h_symm := heq.symm
        exact (diff_eq_zero_iff b a).mpr h_symm
      have h_neg_sub : -(b - a) = a - b := CommRing.neg_sub a b
      have hnot_neg : ¬ P.mem (-(b - a)) := hzero.2.2
      rw [h_neg_sub] at hnot_neg
      exact hnot_neg hba
  · right; right
    have hba_pos : P.mem (a - b) := by
      have hneg_sub : -(b - a) = a - b := CommRing.neg_sub a b
      rw [← hneg_sub]
      exact hneg.2.2
    refine ⟨?_, ?_, hba_pos⟩
    · intro hab
      exact P.lt_asymm hba_pos hab
    · intro heq
      subst heq
      have hz : a - a = 0 := CommRing.sub_self a
      have hne := hneg.2.1
      exact hne hz

end MacLaneTrack

end Exact.Ground.Order
