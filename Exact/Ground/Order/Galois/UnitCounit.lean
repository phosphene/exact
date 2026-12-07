import Exact.Ground.Order.Galois.Connection

universe u v

/-!
# Exact.Ground.Order.Galois.UnitCounit (Adjoint Unit, Counit, & Triangle Identities)

## Conceptual Genealogy
- **Source:** Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Ch. IV;
  Birkhoff & Mac Lane (1941), Chapter XI.

## Methodological Role
Establishes:
1. Adjoint unit `η : p ≤ u (l p)` and counit `ε : l (u q) ≤ q`.
2. Triangle squeeze identities: `l (u (l p)) = l p` and `u (l (u q)) = u q` in Posets.
3. Classical antitone inflation: `p ≤ g (f p)` and `q ≤ f (g q)`.
-/

namespace Exact.Ground.Order

section UnitCounit

variable {P : Type u} {Q : Type v}

/-- Adjoint unit: `p ≤ u (l p)` holds in any Galois connection over Preorders. -/
theorem galois_unit [LE P] [Preorder Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) (p : P) : p ≤ u (l p) :=
  (h p (l p)).1 (le_refl (l p))

/-- Adjoint counit: `l (u q) ≤ q` holds in any Galois connection over Preorders. -/
theorem galois_counit [Preorder P] [LE Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) (q : Q) : l (u q) ≤ q :=
  (h (u q) q).2 (le_refl (u q))

/-- Antitone Galois Inflation (BM41 §15.2): `p ≤ g (f p)`. -/
theorem antitone_galois_unit [LE P] [Preorder Q] {f : P → Q} {g : Q → P}
    (h : IsAntitoneGalois f g) (p : P) : p ≤ g (f p) :=
  (h p (f p)).2 (le_refl (f p))

/-- Antitone Galois Inflation dual: `q ≤ f (g q)`. -/
theorem antitone_galois_counit [Preorder P] [LE Q] {f : P → Q} {g : Q → P}
    (h : IsAntitoneGalois f g) (q : Q) : q ≤ f (g q) :=
  (h (g q) q).1 (le_refl (g q))

end UnitCounit

section TriangleIdentities

variable {P : Type u} {Q : Type v} {l : P → Q} {u : Q → P}

/-- Triangle identity 1: `l (u (l p)) = l p` in any Poset. -/
theorem galois_l_u_l_eq [Preorder P] [Poset Q]
    (h : IsGalois l u) (p : P) : l (u (l p)) = l p := by
  have h1 : l (u (l p)) ≤ l p := galois_counit h (l p)
  have h_mono : IsMonotone l := isGalois_left_monotone h
  have h2 : l p ≤ l (u (l p)) := h_mono (galois_unit h p)
  exact le_antisymm h1 h2

/-- Triangle identity 2: `u (l (u q)) = u q` in any Poset. -/
theorem galois_u_l_u_eq [Poset P] [Preorder Q]
    (h : IsGalois l u) (q : Q) : u (l (u q)) = u q := by
  have h1 : u q ≤ u (l (u q)) := galois_unit h (u q)
  have h_mono : IsMonotone u := isGalois_right_monotone h
  have h2 : u (l (u q)) ≤ u q := h_mono (galois_counit h q)
  exact le_antisymm h2 h1

end TriangleIdentities

end Exact.Ground.Order
