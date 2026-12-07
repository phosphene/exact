import Exact.Ground.Order.WellOrdered.Core

universe u

/-!
# Exact.Ground.Order.WellOrdered.Minimal (Minimal Elements & Well-Foundedness)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*, Ch. I.4.
- **Structural Purpose:** Detaches *minimal* elements under strict relations (`<`) from *least*
  elements under weak relations (`≤`), isolating the exact boundary where linearity enters.
-/

namespace Exact.Ground.Order

variable {α : Type u}

/-- An element `m` is minimal in collection `C` with respect to strict relation `lt`:
    it belongs to `C` and has no strict predecessor in `C`. -/
def IsMinimal (lt : Rel α) (C : α → Prop) (m : α) : Prop :=
  C m ∧ ∀ c, C c → ¬ lt c m

/-- A collection `C` possesses a minimal element with respect to strict relation `lt`. -/
def HasMinimal (lt : Rel α) (C : α → Prop) : Prop :=
  ∃ m, IsMinimal lt C m

/-- Formulation 2:
    `S` is well-founded if each nonempty subset of `S` contains a minimal member. -/
def IsWellFoundedSub (lt : Rel α) (S : α → Prop) : Prop :=
  ∀ C, IsNonemptySub C S → HasMinimal lt C

/-! ### Equivalence under Trichotomy -/

/-- Direction 1: Minimal element yields least element in a trichotomous order. -/
theorem isLeast_of_isMinimal_trichotomous {lt : Rel α}
    (htrich : IsTrichotomous lt) {C : α → Prop} {m : α}
    (hm : IsMinimal lt C m) :
    IsLeast (Rel.toWeak lt) C m := by
  refine ⟨hm.1, ?_⟩
  intro c hc
  rcases htrich m c with (h1 | h2 | h3)
  · left; exact h1.1
  · right; exact h2.2.1
  · exact (hm.2 c hc h3.2.2).elim

/-- Direction 2: Least element yields minimal element in an asymmetric order. -/
theorem isMinimal_of_isLeast_asymm {lt : Rel α}
    (hasymm : IsAsymm lt) {C : α → Prop} {m : α}
    (hm : IsLeast (Rel.toWeak lt) C m) :
    IsMinimal lt C m := by
  refine ⟨hm.1, ?_⟩
  intro c hc h_lt
  rcases hm.2 c hc with h_m_lt_c | rfl
  · exact hasymm h_m_lt_c h_lt
  · exact (isAsymm_iff_irrefl_and_antisymm lt).mp hasymm |>.1 m h_lt

/-- The Fundamental Equivalence:
    Under trichotomy, Well-Foundedness (Formulation 2) is logically equivalent
    to Mac Lane's Well-Ordering (Formulation 1). -/
theorem wellFounded_iff_wellOrdered_of_trichotomous {lt : Rel α}
    (htrich : IsTrichotomous lt) {S : α → Prop} :
    IsWellFoundedSub lt S ↔ IsWellOrderedSub (Rel.toWeak lt) S := by
  constructor
  · intro hwf C hCS
    rcases hwf C hCS with ⟨m, hm⟩
    exact ⟨m, isLeast_of_isMinimal_trichotomous htrich hm⟩
  · intro hwo C hCS
    rcases hwo C hCS with ⟨m, hm⟩
    have hasymm := trichotomous_asymm htrich
    exact ⟨m, isMinimal_of_isLeast_asymm hasymm hm⟩

end Exact.Ground.Order
