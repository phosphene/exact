import Exact.Ground.Order.Galois.Connection
import Exact.Ground.Order.Lattice.Universal

universe u v

/-!
# Exact.Ground.Order.Galois.Preservation (Preservation of Universal Extrema)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI & XV; Saunders Mac Lane (1971), *CWM* (Left Adjoints Preserve Colimits).

## Methodological Role
Establishes the fundamental limit/colimit preservation theorems of order theory:
1. Left adjoints unconditionally preserve all existing joins (`IsJoin p1 p2 j → IsJoin (l p1) (l p2) (l j)`).
2. Right adjoints unconditionally preserve all existing meets (`IsMeet q1 q2 m → IsMeet (u q1) (u q2) (u m)`).
3. Antitone Galois correspondences convert joins into meets on both sides!
-/

namespace Exact.Ground.Order

variable {P : Type u} {Q : Type v}

/-- Left adjoints preserve joins (categorical prototype: Left adjoints preserve colimits). -/
theorem isGalois_preserves_join [LE P] [LE Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) {p1 p2 j : P} (hj : IsJoin p1 p2 j) :
    IsJoin (l p1) (l p2) (l j) := by
  intro z
  rw [h j z]
  rw [hj (u z)]
  rw [h p1 z, h p2 z]

/-- Right adjoints preserve meets (categorical prototype: Right adjoints preserve limits). -/
theorem isGalois_preserves_meet [LE P] [LE Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) {q1 q2 m : Q} (hm : IsMeet q1 q2 m) :
    IsMeet (u q1) (u q2) (u m) := by
  intro z
  rw [← h z m]
  rw [hm (l z)]
  rw [← h z q1, ← h z q2]

/-- Computational Payoff Theorem (BM41 §15.2):
    Antitone Galois connections convert joins into meets. -/
theorem isAntitoneGalois_join_to_meet [LE P] [LE Q] {f : P → Q} {g : Q → P}
    (h : IsAntitoneGalois f g) {p1 p2 j : P} (hj : IsJoin p1 p2 j) :
    IsMeet (f p1) (f p2) (f j) := by
  intro z
  rw [← h j z]
  rw [hj (g z)]
  rw [h p1 z, h p2 z]

/-- Dual Computational Payoff: Antitone Galois connections convert joins in Q into meets in P. -/
theorem isAntitoneGalois_join_to_meet_dual [LE P] [LE Q] {f : P → Q} {g : Q → P}
    (h : IsAntitoneGalois f g) {q1 q2 j : Q} (hj : IsJoin q1 q2 j) :
    IsMeet (g q1) (g q2) (g j) := by
  intro z
  rw [h z j]
  rw [hj (f z)]
  rw [← h z q1, ← h z q2]

end Exact.Ground.Order
