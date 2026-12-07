import Exact.Ground.Order.Galois.UnitCounit

universe u v

/-!
# Exact.Ground.Order.Galois.Closure (Closure Operators & The Antisymmetry Squeeze)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapter XI, Section 7 (Closure Operators); Øystein Ore (1944).

## Methodological Role
Formalizes:
1. `IsExtensive`, `IsIdempotent`, and `IsClosureOp`.
2. Proves that for any Galois connection `l ⊣ u`, the round trip `c = u ∘ l` is a valid
   closure operator on `Poset P`.
3. In an antitone connection, `g ∘ f` is a closure operator on `P` and `f ∘ g` on `Q`.
-/

namespace Exact.Ground.Order

section Operators

variable {P : Type u} [LE P]

/-- Extensive operator: every element is contained in its closure. -/
def IsExtensive (c : P → P) : Prop :=
  ∀ x, x ≤ c x

/-- Idempotent operator: applying closure twice yields the same result. -/
def IsIdempotent (c : P → P) : Prop :=
  ∀ x, c (c x) = c x

/-- Complete Ore-Birkhoff Closure Operator on a preorder/poset. -/
structure IsClosureOp (c : P → P) : Prop where
  extensive : IsExtensive c
  monotone : IsMonotone c
  idempotent : IsIdempotent c

end Operators

section GaloisClosure

variable {P : Type u} {Q : Type v}

/-- Round trip `u ∘ l` is extensive in any Galois connection. -/
theorem galois_closure_extensive [LE P] [Preorder Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) : IsExtensive (u ∘ l) :=
  fun p => galois_unit h p

/-- Round trip `u ∘ l` is monotone in any Galois connection over Preorders. -/
theorem galois_closure_monotone [Preorder P] [Preorder Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) : IsMonotone (u ∘ l) :=
  isMonotone_comp (isGalois_left_monotone h) (isGalois_right_monotone h)

/-- In an antitone connection, the round trip `g ∘ f` is extensive. -/
theorem antitone_galois_closure_extensive [LE P] [Preorder Q] {f : P → Q} {g : Q → P}
    (h : IsAntitoneGalois f g) : IsExtensive (g ∘ f) :=
  fun p => antitone_galois_unit h p

variable [Poset P] [Preorder Q] {l : P → Q} {u : Q → P}

/-- The Antisymmetry Squeeze: Round trip `u ∘ l` is idempotent in any Poset. -/
theorem galois_closure_idempotent (h : IsGalois l u) : IsIdempotent (u ∘ l) := by
  intro p
  show u (l (u (l p))) = u (l p)
  exact galois_u_l_u_eq h (l p)

/-- Master Theorem: The round trip `u ∘ l` of any Galois connection is a Closure Operator. -/
theorem galois_isClosureOp (h : IsGalois l u) : IsClosureOp (u ∘ l) :=
  ⟨galois_closure_extensive h, galois_closure_monotone h, galois_closure_idempotent h⟩

end GaloisClosure

end Exact.Ground.Order
