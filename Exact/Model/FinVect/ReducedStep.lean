import Exact.Model.FinVect.Pivot

/-!
# Exact.Model.FinVect.ReducedStep (Inductive Step `IsReducedAt s → IsReducedAt (s + 1)`)
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Model

variable {p : Nat} [ZMod.IsPrimeMod p]

theorem isReducedAt_succ {m n s : Nat} (hsm : s < m) (hsn : s < n)
    (B : (⟨m⟩ : FinVect p) ⟶ ⟨n⟩) (hRed : IsReducedAt s B)
    (hPiv : B ⟨s, hsm⟩ ⟨s, hsn⟩ = 1)
    (hCol : ∀ i : Fin m, s < i.val → B i ⟨s, hsn⟩ = 0)
    (hRow : ∀ j : Fin n, s < j.val → B ⟨s, hsm⟩ j = 0) :
    IsReducedAt (s + 1) B := fun i j hij => by
  by_cases hprev : i.val < s ∨ j.val < s
  · rw [hRed i j hprev]
    by_cases heq : i.val = j.val
    · have hlt : j.val < s := by rcases hprev with h | h <;> omega
      have hlt1 : j.val < s + 1 := by omega
      simp [heq, hlt, hlt1]
    · simp [heq]
  · by_cases hi : i.val = s
    · by_cases hj : j.val = s
      · rw [show i = ⟨s, hsm⟩ from Fin.ext hi, show j = ⟨s, hsn⟩ from Fin.ext hj, hPiv]; simp
      · rw [show i = ⟨s, hsm⟩ from Fin.ext hi]; simp [Ne.symm hj, hRow j (by omega)]
    · have hj : j.val = s := by omega
      rw [show j = ⟨s, hsn⟩ from Fin.ext hj]; simp [hi, hCol i (by omega)]

end Exact.Model.FinVect
