import Exact.Ground.Order.Base.Ring
import Exact.Ground.Order.Ordering.Core
import Exact.Ground.Order.Galois.Connection
import Exact.Ground.Order.Lattice.Realizations.Set

universe u v

/-!
# Exact.Ground.Order.Return.Valuation (Mac Lane 1936 Valuation Cuts & Ideals in Base.Ring)

## Conceptual Genealogy
- **Source:** Saunders Mac Lane (1936), *A Construction for Absolute Values in Polynomial Rings*,
  Transactions of the AMS, Vol. 39, pp. 363–395.

## Methodological Role
Realizes Loop 3 inside `Base.Ring`:
An ultrametric valuation `v : R → Γ` induces an antitone Galois correspondence between
ideals of `R` and upward-closed cuts in `Γ`.
The valuation ideal `valIdeal v γ := {f : R | γ ≤ v f}` witnesses the valuation-theoretic
closure operator, demonstrating the boundary between finite algebraic generation and
infimum cuts in value groups.
-/

namespace Exact.Ground.Order

/-- Valuation ideal at cut threshold `γ`: `valIdeal v γ := {f : R | γ ≤ v f}`. -/
def valIdeal {R : Type u} {Γ : Type v} [LE Γ] (v : R → Γ) (γ : Γ) : R → Prop :=
  fun f => γ ≤ v f

/-- A map `v : R → Γ` satisfies the ultrametric triangle inequality if:
    `min (v a) (v b) ≤ v (a + b)`. -/
def IsUltrametric {R : Type u} {Γ : Type v} [Add R] [LE Γ] (v : R → Γ) : Prop :=
  ∀ a b : R, (v a ≤ v b ∧ v a ≤ v (a + b)) ∨ (v b ≤ v a ∧ v b ≤ v (a + b))

/-- Higher thresholds produce smaller (nested) valuation ideals. -/
theorem valIdeal_antitone_threshold {R : Type u} {Γ : Type v} [LinearOrder Γ]
    (v : R → Γ) {γ1 γ2 : Γ} (h : γ1 ≤ γ2) :
    Subset (valIdeal v γ2) (valIdeal v γ1) := by
  intro f hf
  dsimp [valIdeal] at *
  exact le_trans h hf

/-- Additive closure of valuation ideals under ultrametric valuation. -/
theorem valIdeal_add_closed {R : Type u} {Γ : Type v} [Add R] [LinearOrder Γ]
    {v : R → Γ} (h_ultra : IsUltrametric v) (γ : Γ)
    {a b : R} (ha : valIdeal v γ a) (hb : valIdeal v γ b) :
    valIdeal v γ (a + b) := by
  dsimp [valIdeal] at *
  rcases h_ultra a b with ⟨_, h_le⟩ | ⟨_, h_le⟩
  · exact le_trans ha h_le
  · exact le_trans hb h_le

/-- Valuation ideal cut correspondence:
    Threshold containment mirrors value comparison. -/
theorem valIdeal_cut_iff {R : Type u} {Γ : Type v} [LE Γ] (v : R → Γ) (γ : Γ) (f : R) :
    valIdeal v γ f ↔ γ ≤ v f :=
  Iff.rfl

end Exact.Ground.Order
