universe u

/-!
# Exact.Ground.Order.Relation.Core (Stratum A: Detached Binary Relations)

## Conceptual Genealogy
- **Source:** Saunders Mac Lane & Garrett Birkhoff (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 2 ("Binary Relations", pp. 6–7).
- **Secondary Lineage:** Bruce E. Meserve (1953), § 1-13; G. T. Kneebone (1963), Ch. 7.

## Stratum A Autonomy
Detaches binary relations from any carrier algebra (no groups, rings, or monoids).
Defines the carrier relation, converse duality, strict-to-weak conversion,
weak-to-strict conversion, relational composition, and involution.
-/

namespace Exact.Ground.Order

/-- A binary relation over a carrier type `α` in universe `u`. -/
def Rel (α : Type u) : Type u :=
  α → α → Prop

namespace Rel

variable {α : Type u} {β : Type u} {γ : Type u}

/-- Converse / dual / transpose of a binary relation. -/
def converse (R : Rel α) : Rel α :=
  fun x y => R y x

/-- Weak closure of a strict relation: `x ≤ y` defined as `x < y ∨ x = y`. -/
def toWeak (R : Rel α) : Rel α :=
  fun x y => R x y ∨ x = y

/-- Strict interior of a weak relation: `x < y` defined as `x ≤ y ∧ x ≠ y`. -/
def toStrict (R : Rel α) : Rel α :=
  fun x y => R x y ∧ x ≠ y

/-- Relational composition: `(R ⨾ S) x z := ∃ y, R x y ∧ S y z`. -/
def comp (R : Rel α) (S : Rel α) : Rel α :=
  fun x z => ∃ y, R x y ∧ S y z

/-- Converse is an involution: `(R˘)˘ = R`. -/
@[simp] theorem converse_converse (R : Rel α) :
    converse (converse R) = R :=
  rfl

/-- Weak relation is reflexively closed. -/
theorem toWeak_refl (R : Rel α) (x : α) :
    toWeak R x x :=
  Or.inr rfl

/-- Relational composition is associative. -/
theorem comp_assoc (R : Rel α) (S : Rel α) (T : Rel α) :
    comp (comp R S) T = comp R (comp S T) := by
  funext x w
  apply propext
  constructor
  · rintro ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
    exact ⟨y, hxy, ⟨z, hyz, hzw⟩⟩
  · rintro ⟨y, hxy, ⟨z, hyz, hzw⟩⟩
    exact ⟨z, ⟨y, hxy, hyz⟩, hzw⟩

/-- Converse of composition is anti-homomorphic: `(R ⨾ S)˘ = S˘ ⨾ R˘`. -/
theorem converse_comp (R : Rel α) (S : Rel α) :
    converse (comp R S) = comp (converse S) (converse R) := by
  funext x z
  apply propext
  constructor
  · rintro ⟨y, hyx, hzy⟩
    exact ⟨y, hzy, hyx⟩
  · rintro ⟨y, hyz, hxy⟩
    exact ⟨y, hxy, hyz⟩

end Rel

end Exact.Ground.Order
