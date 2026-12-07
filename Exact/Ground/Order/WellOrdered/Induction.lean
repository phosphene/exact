import Exact.Ground.Order.WellOrdered.Gap
import Exact.Ground.Order.WellOrdered.Predecessor

universe u

/-!
# Exact.Ground.Order.WellOrdered.Induction (Mac Lane Theorem 4: Deductive Induction)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter I, Section 4, Theorem 4, pp. 11–12.

## Decomposed Pattern
Theorem 4 deduces Mathematical Induction from Well-Ordering.
The indirect proof examines the least element `m` of the complement `S'`, and branches
on the trichotomy of `m - 1`. Each branch is an autonomous lemma:
1. `branch_pos`: if `m - 1 > 0`, predecessor descent forces `m ∈ S`, contradiction.
2. `branch_zero`: if `m - 1 = 0`, then `m = 1`, contradicting `1 ∈ S`.
3. `branch_neg`: if `m - 1 < 0`, then `0 < m < 1`, contradicting Theorem 3 (`Gap`).
-/

namespace Exact.Ground.Order

variable {R : Type u} [CommRing R] (P : PositiveCone R)

/-- Complement of `S` inside the positive cone `P`. -/
def PosComplement (S : R → Prop) (x : R) : Prop :=
  P.mem x ∧ ¬ S x

/-- Branch 1: If `m - 1` is positive, it must belong to `S`, so its successor `m`
    must belong to `S`, contradicting `m ∉ S`. -/
theorem induction_branch_pos (S : R → Prop) (h_step : ∀ n, S n → S (n + 1)) {m : R}
    (hm_least : IsLeast (Rel.toWeak P.toRel) (PosComplement P S) m)
    (h_pos : P.mem (m - 1)) : False := by
  have hm_not_S : ¬ S m := hm_least.1.2
  have h_pred_lt : P.lt (m - 1) m := pred_lt_self P m
  have h_pred_not_compl : ¬ PosComplement P S (m - 1) := fun h_in => by
    rcases hm_least.2 (m - 1) h_in with h_lt | h_eq
    · exact P.lt_asymm h_lt h_pred_lt
    · have h_symm : m - 1 = m := h_eq.symm
      rw [h_symm] at h_pred_lt
      exact P.lt_irrefl m h_pred_lt
  have h_pred_in_S : S (m - 1) := by
    cases Classical.em (S (m - 1)) with
    | inl h => exact h
    | inr h_not => exact (h_pred_not_compl ⟨h_pos, h_not⟩).elim
  have hm_in_S : S m := by
    have h_succ := h_step (m - 1) h_pred_in_S
    rw [pred_add_one_eq] at h_succ
    exact h_succ
  exact hm_not_S hm_in_S

/-- Branch 2: If `m - 1 = 0`, then `m = 1`, contradicting `1 ∈ S`. -/
theorem induction_branch_zero (S : R → Prop) (h1 : S 1) {m : R}
    (hm_least : IsLeast (Rel.toWeak P.toRel) (PosComplement P S) m)
    (h_zero : m - 1 = 0) : False := by
  have hm_not_S : ¬ S m := hm_least.1.2
  have hm_eq_1 : m = 1 := eq_one_of_sub_one_eq_zero h_zero
  subst hm_eq_1
  exact hm_not_S h1

/-- Branch 3: If `m - 1 < 0`, then `0 < m < 1`, contradicting Theorem 3 (`Gap`). -/
theorem induction_branch_neg {m : R}
    (h_wo : IsWellOrderedSub (Rel.toWeak P.toRel) P.mem)
    (hm_pos : P.mem m)
    (h_neg : P.mem (-(m - 1))) : False := by
  have h0_lt_m : P.lt 0 m := gt_zero_of_pos P hm_pos
  have hm_lt_1 : P.lt m 1 := by
    dsimp [PositiveCone.lt]
    rw [← neg_sub_one]
    exact h_neg
  exact (no_element_between_zero_and_one P h_wo) ⟨m, h0_lt_m, hm_lt_1⟩

/-- Mac Lane § 1.4 Theorem 4:
    A set S of positive integers which includes 1, and which includes n + 1
    whenever it includes n, includes every positive integer.
    (Mathematical Induction deduced from the Well-Ordering Principle). -/
theorem induction_of_well_ordered
    (S : R → Prop)
    (h1 : S 1)
    (h_step : ∀ n, S n → S (n + 1))
    (h_wo : IsWellOrderedSub (Rel.toWeak P.toRel) P.mem)
    (_hS_sub : ∀ x, S x → P.mem x) :
    ∀ x, P.mem x → S x := by
  intro x hx
  cases Classical.em (S x) with
  | inl hs => exact hs
  | inr h_not_Sx =>
    exfalso
    have h_nonempty_sub : IsNonemptySub (PosComplement P S) P.mem :=
      ⟨fun _ hy => hy.1, ⟨x, hx, h_not_Sx⟩⟩
    rcases h_wo (PosComplement P S) h_nonempty_sub with ⟨m, hm_least⟩
    rcases P.trichotomy (m - 1) with (hpos | hzero | hneg)
    · exact induction_branch_pos P S h_step hm_least hpos.1
    · exact induction_branch_zero P S h1 hm_least hzero.2.1
    · exact induction_branch_neg P h_wo hm_least.1.1 hneg.2.2

end Exact.Ground.Order
