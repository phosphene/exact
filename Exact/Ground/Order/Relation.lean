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





/-!
# Unit 3: Stratum B (Operational Compatibility Interface)
-/

/-- Additive translation compatibility: a < b → a + c < b + c. -/
def IsAddCompatible {α : Type u} [Add α] (R : Rel α) : Prop :=
  ∀ a b c, R a b → R (a + c) (b + c)

/-- Additive cancellation compatibility: a + c < b + c → a < b. -/
def IsAddCancelCompatible {α : Type u} [Add α] (R : Rel α) : Prop :=
  ∀ a b c, R (a + c) (b + c) → R a b

/-- Multiplicative positive compatibility: a < b → 0 < c → ac < bc. -/
def IsMulPosCompatible {α : Type u} [Mul α] [Zero α] (R : Rel α) : Prop :=
  ∀ a b c, R a b → R 0 c → R (a * c) (b * c)

/-- General monoid left-compatibility: a < b → ca < cb. -/
def IsLeftMulCompatible {α : Type u} [Mul α] (R : Rel α) : Prop :=
  ∀ c a b, R a b → R (c * a) (c * b)

section RingTheorems

variable {R : Type u} [CommRing R] (P : PositiveCone R)

/-- Mac Lane § 1.3: Addition to an inequality. -/
theorem PositiveCone.toRel_add_compatible :
    IsAddCompatible P.toRel := by
  intro a b c hab
  dsimp [PositiveCone.toRel, PositiveCone.lt] at hab ⊢
  have h_diff : (b + c) - (a + c) = b - a := by
    rw [CommRing.sub_eq_add_neg, CommRing.neg_add, CommRing.sub_eq_add_neg]
    rw [CommRing.add_assoc, ← CommRing.add_assoc c, CommRing.add_comm c (-a), CommRing.add_assoc (-a), CommRing.add_right_neg, CommRing.add_zero]
  rw [h_diff]
  exact hab

/-- Mac Lane § 1.3 Ex. 1(a): Two-way additive translation invariance. -/
theorem PositiveCone.toRel_add_cancel_compatible :
    IsAddCancelCompatible P.toRel := by
  intro a b c habc
  have h_sub := P.toRel_add_compatible (a + c) (b + c) (-c) habc
  have h_a : (a + c) + -c = a := by
    rw [CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero]
  have h_b : (b + c) + -c = b := by
    rw [CommRing.add_assoc, CommRing.add_right_neg, CommRing.add_zero]
  rw [h_a, h_b] at h_sub
  exact h_sub

/-- Mac Lane § 1.3: Multiplication of an inequality by a positive element. -/
theorem PositiveCone.toRel_mul_pos_compatible :
    IsMulPosCompatible P.toRel := by
  intro a b c hab hc
  dsimp [PositiveCone.toRel, PositiveCone.lt] at hab hc ⊢
  have hc_pos : P.mem c := by
    have hz : c - 0 = c := by
      rw [CommRing.sub_eq_add_neg]
      have hneg_zero : -(0 : R) = 0 := by
        have h_add := CommRing.add_left_neg (0 : R)
        rw [CommRing.add_zero] at h_add
        exact h_add
      rw [hneg_zero, CommRing.add_zero]
    rw [← hz]
    exact hc
  have h_fact : b * c - a * c = (b - a) * c := by
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.right_distrib, CommRing.neg_mul]
  rw [h_fact]
  exact P.mul_closed hab hc_pos

/-- Mac Lane § 1.3 Ex. 1(b): Subtraction inversion: a - x < a - y ↔ y < x. -/
theorem PositiveCone.toRel_sub_inversion (a x y : R) :
    P.toRel (a - x) (a - y) ↔ P.toRel y x := by
  dsimp [PositiveCone.toRel, PositiveCone.lt]
  have h_diff : (a - y) - (a - x) = x - y := by
    have h1 : (a - y) - (a - x) = (a - y) + -(a - x) := CommRing.sub_eq_add_neg (a - y) (a - x)
    have h2 : -(a - x) = x - a := CommRing.neg_sub x a
    rw [h1, h2]
    rw [CommRing.add_comm (a - y) (x - a)]
    exact CommRing.diff_add_diff y a x
  rw [h_diff]

theorem mul_neg_diff (a b c : R) : (a - b) * -c = b * c - a * c := by
  rw [CommRing.sub_eq_add_neg, CommRing.right_distrib]
  rw [CommRing.neg_mul_neg]
  rw [CommRing.add_comm]
  rw [CommRing.sub_eq_add_neg]
  rw [← CommRing.mul_neg]

theorem toRel_mul_neg_of_gt (a b c : R) (hc : P.toRel c 0) (hba : P.toRel b a) :
    P.toRel (a * c) (b * c) := by
  dsimp [PositiveCone.toRel, PositiveCone.lt] at hba hc ⊢
  have h_neg_c : P.mem (-c) := by
    have hz : 0 - c = -c := by
      rw [CommRing.sub_eq_add_neg, CommRing.zero_add]
    rw [← hz]
    exact hc
  have h_prod : P.mem ((a - b) * -c) := P.mul_closed hba h_neg_c
  rw [mul_neg_diff] at h_prod
  exact h_prod

/-- Mac Lane § 1.3 Ex. 1(c): Multiplication by a negative number inverts the inequality via Rel.converse. -/
theorem PositiveCone.toRel_mul_neg_inversion (a b c : R) (hc : P.toRel c 0) :
    P.toRel (a * c) (b * c) ↔ Rel.converse P.toRel a b := by
  dsimp [Rel.converse]
  constructor
  · intro hab
    rcases P.trichotomy (a - b) with (hpos | hzero | hneg)
    · exact hpos.1
    · have heq : a = b := by
        have h1 : (a - b) + b = 0 + b := by rw [hzero.2.1]
        rw [CommRing.zero_add, CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero] at h1
        exact h1
      subst heq
      dsimp [PositiveCone.toRel, PositiveCone.lt] at hab
      rw [CommRing.sub_self] at hab
      have h_zero_not : ¬ P.mem 0 := by
        rcases P.trichotomy 0 with (h1 | h2 | h3)
        · exact (h1.2.1 rfl).elim
        · exact h2.1
        · exact (h3.2.1 rfl).elim
      exact (h_zero_not hab).elim
    · have h_ba : P.toRel a b := by
        dsimp [PositiveCone.toRel, PositiveCone.lt]
        have h_neg_sub : -(a - b) = b - a := CommRing.neg_sub b a
        rw [← h_neg_sub]
        exact hneg.2.2
      have h_rev := toRel_mul_neg_of_gt P b a c hc h_ba
      have hasymm := P.toRel_asymm hab h_rev
      exact hasymm.elim
  · exact toRel_mul_neg_of_gt P a b c hc

end RingTheorems





section Returnability

variable {R : Type u} [CommRing R] (Rrel : Rel R)

/-- Birkhoff & Mac Lane [BM41] § 1.3 Ex. 8:
    A relation satisfying Stratum A (Transitivity, Trichotomy) and Stratum B
    (Additive Compatibility, Positive Multiplicative Compatibility) on a CommRing
    induces a valid PositiveCone via unit-evaluation at zero: `P_R := {a | R 0 a}`. -/
def relToPositiveCone (htrans : IsTrans Rrel) (htrich : IsTrichotomous Rrel)
    (hadd : IsAddCompatible Rrel) (hmul : IsMulPosCompatible Rrel) : PositiveCone R where
  mem a := Rrel 0 a
  add_closed {x y} hx hy := by
    have h1 : Rrel (0 + x) (y + x) := hadd 0 y x hy
    rw [CommRing.zero_add, CommRing.add_comm y x] at h1
    exact htrans hx h1
  mul_closed {x y} hx hy := by
    have h1 := hmul 0 y x hy hx
    rw [CommRing.zero_mul, CommRing.mul_comm y x] at h1
    exact h1
  trichotomy x := by
    rcases htrich 0 x with (h1 | h2 | h3)
    · left
      refine ⟨h1.1, ?_, ?_⟩
      · intro heq; subst heq; exact (h1.2.1 rfl).elim
      · intro h_neg
        have h_add : Rrel (0 + x) (-x + x) := hadd 0 (-x) x h_neg
        rw [CommRing.zero_add, CommRing.add_left_neg] at h_add
        have h_loop := htrans h1.1 h_add
        rcases htrich 0 0 with (t1 | t2 | t3)
        · exact (t1.2.1 rfl).elim
        · exact t2.1 h_loop
        · exact (t3.2.1 rfl).elim
    · right; left
      refine ⟨h2.1, h2.2.1.symm, ?_⟩
      · intro h_neg
        have heq := h2.2.1.symm
        subst heq
        have h_neg_zero : -(0 : R) = 0 := by
          have ha := CommRing.add_left_neg (0 : R)
          rw [CommRing.add_zero] at ha
          exact ha
        rw [h_neg_zero] at h_neg
        exact h2.1 h_neg
    · right; right
      have h_neg_x : Rrel 0 (-x) := by
        have hx0 := h3.2.2
        have h_shift := hadd x 0 (-x) hx0
        rw [CommRing.add_right_neg, CommRing.zero_add] at h_shift
        exact h_shift
      refine ⟨h3.1, ?_, h_neg_x⟩
      · intro heq; subst heq; exact (h3.2.1 rfl).elim

/-- Mac Lane § 1.3 Ex. 8 Identification Theorem:
    The induced difference relation from `relToPositiveCone` coincides identically with `Rrel`. -/
theorem relToPositiveCone_recovers (htrans : IsTrans Rrel) (htrich : IsTrichotomous Rrel)
    (hadd : IsAddCompatible Rrel) (hmul : IsMulPosCompatible Rrel) (a b : R) :
    (relToPositiveCone Rrel htrans htrich hadd hmul).lt a b ↔ Rrel a b := by
  dsimp [relToPositiveCone, PositiveCone.lt]
  constructor
  · intro h
    have h1 := hadd 0 (b - a) a h
    rw [CommRing.zero_add] at h1
    have h_diff : (b - a) + a = b := by
      rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]
    rw [h_diff] at h1
    exact h1
  · intro hab
    have h1 := hadd a b (-a) hab
    rw [CommRing.add_right_neg] at h1
    have h_sub : b + -a = b - a := (CommRing.sub_eq_add_neg b a).symm
    rw [h_sub] at h1
    exact h1

/-- Mac Lane § 1.3 Ex. 10: In any commutative ring with a PositiveCone,
    zero divisors do not exist (cancellation law holds). -/
theorem positiveCone_no_zero_divisors (P : PositiveCone R) (x y : R) (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  rcases Classical.em (x = 0) with rfl | hx
  · left; rfl
  · rcases Classical.em (y = 0) with rfl | hy
    · right; rfl
    · exfalso
      have hx_cone : P.mem x ∨ P.mem (-x) := by
        rcases P.trichotomy x with (h1 | h2 | h3)
        · left; exact h1.1
        · exact (hx h2.2.1).elim
        · right; exact h3.2.2
      have hy_cone : P.mem y ∨ P.mem (-y) := by
        rcases P.trichotomy y with (h1 | h2 | h3)
        · left; exact h1.1
        · exact (hy h2.2.1).elim
        · right; exact h3.2.2
      have h_prod_pos : P.mem 0 := by
        rcases hx_cone with hx_pos | hx_neg
        · rcases hy_cone with hy_pos | hy_neg
          · have hp := P.mul_closed hx_pos hy_pos
            rw [h] at hp
            exact hp
          · have hp := P.mul_closed hx_pos hy_neg
            rw [← CommRing.mul_neg, h] at hp
            have h_neg_zero : -(0 : R) = 0 := by
              have ha := CommRing.add_left_neg (0 : R)
              rw [CommRing.add_zero] at ha
              exact ha
            rw [h_neg_zero] at hp
            exact hp
        · rcases hy_cone with hy_pos | hy_neg
          · have hp := P.mul_closed hx_neg hy_pos
            rw [← CommRing.neg_mul, h] at hp
            have h_neg_zero : -(0 : R) = 0 := by
              have ha := CommRing.add_left_neg (0 : R)
              rw [CommRing.add_zero] at ha
              exact ha
            rw [h_neg_zero] at hp
            exact hp
          · have hp := P.mul_closed hx_neg hy_neg
            rw [CommRing.neg_mul_neg, h] at hp
            exact hp
      rcases P.trichotomy 0 with (h1 | h2 | h3)
      · exact (h1.2.1 rfl).elim
      · exact h2.1 h_prod_pos
      · exact (h3.2.1 rfl).elim

end Returnability

section BoundaryCounterModel

def rankNat : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | k + 3 => k + 3

theorem rankNat_injective : ∀ a b : Nat, rankNat a = rankNat b → a = b
  | 0, 0, _ => rfl
  | 0, 1, h => by contradiction
  | 0, 2, h => by contradiction
  | 0, k + 3, h => by
    dsimp [rankNat] at h
    omega
  | 1, 0, h => by contradiction
  | 1, 1, _ => rfl
  | 1, 2, h => by contradiction
  | 1, k + 3, h => by
    dsimp [rankNat] at h
    omega
  | 2, 0, h => by contradiction
  | 2, 1, h => by contradiction
  | 2, 2, _ => rfl
  | 2, k + 3, h => by
    dsimp [rankNat] at h
    omega
  | k + 3, 0, h => by
    dsimp [rankNat] at h
    omega
  | k + 3, 1, h => by
    dsimp [rankNat] at h
    omega
  | k + 3, 2, h => by
    dsimp [rankNat] at h
    omega
  | j + 3, k + 3, h => by
    dsimp [rankNat] at h
    omega

def swappedLt (a b : Nat) : Prop :=
  rankNat a < rankNat b

theorem swappedLt_trans : IsTrans swappedLt := by
  intro a b c hab hbc
  dsimp [swappedLt] at hab hbc ⊢
  omega

theorem swappedLt_irrefl : IsIrrefl swappedLt := by
  intro a ha
  dsimp [swappedLt] at ha
  omega

theorem swappedLt_asymm : IsAsymm swappedLt := by
  intro a b hab hba
  dsimp [swappedLt] at hab hba
  omega

theorem swappedLt_trichotomous : IsTrichotomous swappedLt := by
  intro a b
  dsimp [swappedLt]
  rcases Nat.lt_trichotomy (rankNat a) (rankNat b) with (hab | heq | hba)
  · left
    refine ⟨hab, ?_, ?_⟩
    · intro h; subst h; omega
    · intro h; omega
  · right; left
    have heq_ab := rankNat_injective a b heq
    refine ⟨?_, heq_ab, ?_⟩
    · intro h; omega
    · intro h; omega
  · right; right
    refine ⟨?_, ?_, hba⟩
    · intro h; omega
    · intro h; subst h; omega

/-- Hilbertian Boundary Contract: A relation can satisfy ALL Stratum A properties
    (transitivity, irreflexivity, asymmetry, trichotomy) yet provably FAIL additive
    compatibility, demonstrating the strict logical independence of Stratum B. -/
theorem swappedLt_not_add_compatible :
    ¬ (∀ a b c : Nat, swappedLt a b → swappedLt (a + c) (b + c)) := by
  intro hadd
  have h21 : swappedLt 2 1 := by
    dsimp [swappedLt, rankNat]
    decide
  have h32 := hadd 2 1 1 h21
  dsimp [swappedLt, rankNat] at h32
  revert h32
  decide

end BoundaryCounterModel

end Exact.Ground.Order
