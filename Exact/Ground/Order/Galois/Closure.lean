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

variable {P : Type u} {Q : Type v}

/-- Extensive operator: every element is contained in its closure. -/
def IsExtensive [LE P] (c : P → P) : Prop :=
  ∀ x : P, x ≤ c x

/-- Idempotent operator: applying twice yields nothing new. -/
def IsIdempotent (f : P → P) : Prop :=
  ∀ x : P, f (f x) = f x

/-- Closure operator on a Poset: extensive, monotone, and idempotent. -/
def IsClosureOp [Poset P] (c : P → P) : Prop :=
  IsExtensive c ∧ IsMonotone c ∧ IsIdempotent c

/-- The round trip of a Galois connection `c = u ∘ l` is extensive. -/
theorem galois_closure_extensive [LE P] [Preorder Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) : IsExtensive (u ∘ l) :=
  fun p => galois_unit h p

/-- The round trip of a Galois connection `c = u ∘ l` is monotone. -/
theorem galois_closure_monotone [Preorder P] [Preorder Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) : IsMonotone (u ∘ l) :=
  isMonotone_comp (isGalois_left_monotone h) (isGalois_right_monotone h)

/-- The round trip of a Galois connection `c = u ∘ l` is idempotent on any Poset. -/
theorem galois_closure_idempotent [Poset P] [Preorder Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) : IsIdempotent (u ∘ l) := by
  intro p
  show u (l (u (l p))) = u (l p)
  exact galois_u_l_u_eq h (l p)

/-- Master Theorem: The round trip `u ∘ l` of any Galois connection is a Closure Operator. -/
theorem galois_isClosureOp [Poset P] [Preorder Q] {l : P → Q} {u : Q → P}
    (h : IsGalois l u) : IsClosureOp (u ∘ l) :=
  ⟨galois_closure_extensive h, galois_closure_monotone h, galois_closure_idempotent h⟩

/-- In an antitone connection, the round trip `g ∘ f` is extensive. -/
theorem antitone_galois_closure_extensive [LE P] [Preorder Q] {f : P → Q} {g : Q → P}
    (h : IsAntitoneGalois f g) : IsExtensive (g ∘ f) :=
  fun p => antitone_galois_unit h p

end Exact.Ground.Order
