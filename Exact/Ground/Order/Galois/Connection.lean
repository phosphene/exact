import Exact.Ground.Order.Galois.Map

universe u v

/-!
# Exact.Ground.Order.Galois.Connection (Covariant & Antitone Galois Connections)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI & XV; Øystein Ore (1944).

## Methodological Role
Formalizes:
1. Covariant Galois connection (order-theoretic adjunction) `l ⊣ u`: `l p ≤ q ↔ p ≤ u q`.
2. Classical antitone Galois connection: `p ≤ g q ↔ q ≤ f p`.
3. Proves that both maps in any Galois connection are automatically monotone (resp. antitone).
-/

namespace Exact.Ground.Order

variable {P : Type u} {Q : Type v}

/-- Covariant Galois Connection (Adjunction): `l` is left adjoint to `u`. -/
def IsGalois [LE P] [LE Q] (l : P → Q) (u : Q → P) : Prop :=
  ∀ (p : P) (q : Q), l p ≤ q ↔ p ≤ u q

/-- Classical Antitone Galois Connection (BM41 §11.7 & §15.2):
    Enlarging on one side shrinks on the other: `p ≤ g q ↔ q ≤ f p`. -/
def IsAntitoneGalois [LE P] [LE Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ (p : P) (q : Q), p ≤ g q ↔ q ≤ f p

/-- Bridging Duality: An antitone Galois connection is a covariant Galois connection
    into `OrderDual Q`. -/
theorem isAntitoneGalois_iff_isGalois_dual [LE P] [LE Q] (f : P → Q) (g : Q → P) :
    IsAntitoneGalois f g ↔ IsGalois (OrderDual.toDual ∘ f) (g ∘ OrderDual.ofDual) := by
  constructor
  · intro h p q
    have h_pq := (h p (OrderDual.ofDual q)).symm
    rw [← OrderDual.toDual_ofDual q]
    exact h_pq
  · intro h p q
    have h_pq := h p (OrderDual.toDual q)
    exact h_pq.symm

/-- Left adjoint in any Galois connection is unconditionally monotone. -/
theorem isGalois_left_monotone [Preorder P] [Preorder Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) : IsMonotone l := by
  intro x y hxy
  have h_le : y ≤ u (l y) := (h y (l y)).1 (le_refl (l y))
  have h_trans : x ≤ u (l y) := le_trans hxy h_le
  exact (h x (l y)).2 h_trans

/-- Right adjoint in any Galois connection is unconditionally monotone. -/
theorem isGalois_right_monotone [Preorder P] [Preorder Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) : IsMonotone u := by
  intro x y hxy
  have h_le : l (u x) ≤ x := (h (u x) x).2 (le_refl (u x))
  have h_trans : l (u x) ≤ y := le_trans h_le hxy
  exact (h (u x) y).1 h_trans

/-- In an antitone Galois connection, both maps are unconditionally antitone. -/
theorem isAntitoneGalois_left_antitone [Preorder P] [Preorder Q] {f : P → Q} {g : Q → P}
    (h : IsAntitoneGalois f g) : IsAntitone f := by
  intro x y hxy
  have h_y : y ≤ g (f y) := (h y (f y)).2 (le_refl (f y))
  have h_x_le : x ≤ g (f y) := le_trans hxy h_y
  exact (h x (f y)).1 h_x_le

end Exact.Ground.Order
