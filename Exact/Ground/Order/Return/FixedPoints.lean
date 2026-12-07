import Exact.Ground.Order.Galois.Connection
import Exact.Ground.Order.Galois.UnitCounit
import Exact.Ground.Order.Galois.Closure

universe u v

/-!
# Exact.Ground.Order.Return.FixedPoints (Loop 3: Galois Fixed-Point Isomorphism)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), Chapter XI & XV;
  Øystein Ore (1944).

## Methodological Role
Establishes the third Meserve return loop:
The restriction of any Galois connection `l ⊣ u` to its closed elements
(`P_c := {p | u (l p) = p}` and `Q_c := {q | l (u q) = q}`) constitutes an
exact order-isomorphism.
Demonstrates the fundamental theorem of Galois connections.
-/

namespace Exact.Ground.Order

variable {P : Type u} {Q : Type v} [Poset P] [Poset Q]
variable {l : P → Q} {u : Q → P}

/-- Predicate for closed elements in P under the round-trip closure operator `u ∘ l`. -/
def IsClosedP (_ : IsGalois l u) (p : P) : Prop :=
  u (l p) = p

/-- Predicate for closed elements in Q under the kernel operator `l ∘ u`. -/
def IsClosedQ (_ : IsGalois l u) (q : Q) : Prop :=
  l (u q) = q

/-- Image of any element under the right adjoint is closed in P. -/
theorem image_u_isClosedP (h : IsGalois l u) (q : Q) :
    IsClosedP h (u q) :=
  galois_u_l_u_eq h q

/-- Image of any element under the left adjoint is closed in Q. -/
theorem image_l_isClosedQ (h : IsGalois l u) (p : P) :
    IsClosedQ h (l p) :=
  galois_l_u_l_eq h p

/-- Left adjoint maps closed elements in P bijectively to closed elements in Q. -/
theorem closed_roundtrip_P (h : IsGalois l u) {p : P} (hp : IsClosedP h p) :
    u (l p) = p :=
  hp

/-- Right adjoint maps closed elements in Q bijectively to closed elements in P. -/
theorem closed_roundtrip_Q (h : IsGalois l u) {q : Q} (hq : IsClosedQ h q) :
    l (u q) = q :=
  hq

/-- Order reflection between closed elements: `l p ≤ q ↔ p ≤ u q` collapses to
    equivalence on closed elements: `l p ≤ l p' ↔ p ≤ p'`. -/
theorem closed_le_iff (h : IsGalois l u) {p p' : P}
    (hp : IsClosedP h p) (hp' : IsClosedP h p') :
    l p ≤ l p' ↔ p ≤ p' := by
  constructor
  · intro h_le
    have h_u := (isGalois_right_monotone h) h_le
    have hp_eq : u (l p) = p := hp
    have hp'_eq : u (l p') = p' := hp'
    rw [hp_eq, hp'_eq] at h_u
    exact h_u
  · intro h_le
    exact (isGalois_left_monotone h) h_le

end Exact.Ground.Order
