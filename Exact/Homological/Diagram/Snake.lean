import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Equalizer
import Exact.Homological.Biproduct
import Exact.Homological.Abelian
import Exact.Homological.Limit.Pullback
import Exact.Homological.Limit.Pushout

universe v u

/-!
# Exact.Diagram.Snake (The Snake Lemma & The Connecting Homomorphism)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 206–208, Diagram (5) & (7), Sequence (6)).

> *"The failure of exactness can be repaired by the following striking lemma,
> which produces an added δ called the connecting homomorphism...
> Lemma (The Snake Lemma). In an abelian category, each morphism <f, g, h>
> of short exact sequences yields an arrow δ : Ke h ⟶ Co f such that the
> sequence 0 ⟶ Ke f ⟶ Ke g ⟶ Ke h ─δ─⟶ Co f ⟶ Co g ⟶ Co h ⟶ 0 is exact.
> Proof. From the map of short exact sequences we first build a different diagram;
> on the left in (7) c₀ = Ke h, d is the pullback of e and k = ker h, so that
> u is epi with kernel s as in Proposition 2; dually, d' is the pushout of
> p = coker f and m', with cokernel s' as shown. Right down the middle runs a
> composite arrow β₀ = p' g k' : d ⟶ d', with s' β₀ = h k u = 0 and β₀ s = u' p f = 0.
> Since u' = ker s' and u = coker s, this means that β₀ factors uniquely as
> β₀ = u' δ u : d ⟶ c₀ ─δ─⟶ a₁ ⟶ d'.
> The middle factor is the required 'connecting' arrow δ : c₀ ⟶ a₁."*
> — Saunders Mac Lane, CWM VIII.4, pp. 206–207

## Mathematical Structure
Given a commutative diagram of short exact sequences:
      0 ⟶ a ─m─⟶ b ─e─⟶ c ⟶ 0
          │f      │g      │h
          ▼       ▼       ▼
      0 ⟶ a'─m'─⟶ b'─e'─⟶ c' ⟶ 0
1. Let `k = ker h : c₀ ⟶ c` and form the pullback `d` of `(e, k)` with projections
   `k' : d ⟶ b` and `u : d ⟶ c₀`.
   Here `u` is epic with `u = coker s` for some `s`.
2. Let `p = coker f : a' ⟶ a₁` and form the pushout `d'` of `(m', p)` with injections
   `p' : b' ⟶ d'` and `u' : a₁ ⟶ d'`.
   Here `u'` is monic with `u' = ker s'` for some `s'`.
3. The central composite is `β₀ = k' ≫ g ≫ p' : d ⟶ d'`.
4. We prove `β₀` factors through `u'` and descends across `u`, uniquely determining:
   `δ : c₀ ⟶ a₁` with `u ≫ δ ≫ u' = β₀`.
-/

namespace Exact

open Preadditive
open Exact.Abelian

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The data of the central spine in Mac Lane's construction of the Connecting Homomorphism
    (CWM VIII.4, p. 207, Diagram (7)):
    - `c₀`: `ker h`
    - `a₁`: `coker f`
    - `d`: pullback object of `(e, k)` with projection `u : d ⟶ c₀` epic and `k' : d ⟶ b`
    - `d'`: pushout object of `(m', p)` with injection `u' : a₁ ⟶ d'` monic and `p' : b' ⟶ d'`
    - `β₀ = k' ≫ g ≫ p' : d ⟶ d'`
    - `δ : c₀ ⟶ a₁` uniquely determined by `β₀ = u ≫ δ ≫ u'`. -/
structure SnakeConnectingData {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj) where
  -- Column kernel of h
  c₀ : C
  k : c₀ ⟶ C_obj
  hk : IsKernel k h
  -- Column cokernel of f
  a₁ : C
  p : A' ⟶ a₁
  hp : IsCokernel f p
  -- Pullback roof d of (e, k)
  d : C
  k' : d ⟶ B
  u : d ⟶ c₀
  huEpi : IsEpi u
  pbComm : k' ≫ e = u ≫ k
  -- Pushout floor d' of (m', p)
  d' : C
  p' : B' ⟶ d'
  u' : a₁ ⟶ d'
  hu'Mono : IsMono u'
  poComm : m' ≫ p' = p ≫ u'
  -- Kernel/Cokernel exact conditions for the roofs
  s : A ⟶ d
  huCoker : IsCokernel s u
  s' : d' ⟶ C'_obj
  hu'Ker : IsKernel u' s'
  -- Commutativity connecting to external rows
  hsComp : s ≫ k' = m
  hs'Comp : p' ≫ s' = e'

/-- The central composite `β₀ = k' ≫ g ≫ p'` composed with `s'` vanishes: `β₀ ≫ s' = 0`. -/
theorem snake_zero_s' {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq2 : e ≫ h = g ≫ e')
    (data : SnakeConnectingData m e m' e' f g h) :
    (data.k' ≫ g ≫ data.p') ≫ data.s' = 0 := by
  have hk_comp_zero : data.k ≫ h = 0 := by
    have := data.hk.comp_zero
    exact this
  calc
    (data.k' ≫ g ≫ data.p') ≫ data.s'
      = (data.k' ≫ g) ≫ (data.p' ≫ data.s') := by
        rw [← IsAssociative.assoc data.k' g data.p', IsAssociative.assoc (data.k' ≫ g) data.p' data.s']
    _ = (data.k' ≫ g) ≫ e' := by rw [data.hs'Comp]
    _ = data.k' ≫ (g ≫ e') := by rw [IsAssociative.assoc]
    _ = data.k' ≫ (e ≫ h) := by rw [← hSq2]
    _ = (data.k' ≫ e) ≫ h := by rw [← IsAssociative.assoc]
    _ = (data.u ≫ data.k) ≫ h := by rw [data.pbComm]
    _ = data.u ≫ (data.k ≫ h) := by rw [IsAssociative.assoc]
    _ = data.u ≫ 0 := by rw [hk_comp_zero]
    _ = 0 := comp_zero data.u

/-- The central composite `β₀ = k' ≫ g ≫ p'` composed with `s` vanishes: `s ≫ β₀ = 0`. -/
theorem snake_zero_s {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m')
    (data : SnakeConnectingData m e m' e' f g h) :
    data.s ≫ (data.k' ≫ g ≫ data.p') = 0 := by
  have hp_zero_comp : f ≫ data.p = 0 := by
    have := data.hp.zero_comp
    exact this
  calc
    data.s ≫ (data.k' ≫ g ≫ data.p')
      = data.s ≫ (data.k' ≫ (g ≫ data.p')) := rfl
    _ = (data.s ≫ data.k') ≫ (g ≫ data.p') := by rw [← IsAssociative.assoc]
    _ = m ≫ (g ≫ data.p') := by rw [data.hsComp]
    _ = (m ≫ g) ≫ data.p' := by rw [← IsAssociative.assoc]
    _ = (f ≫ m') ≫ data.p' := by rw [hSq1]
    _ = f ≫ (m' ≫ data.p') := by rw [IsAssociative.assoc]
    _ = f ≫ (data.p ≫ data.u') := by rw [data.poComm]
    _ = (f ≫ data.p) ≫ data.u' := by rw [← IsAssociative.assoc]
    _ = 0 ≫ data.u' := by rw [hp_zero_comp]
    _ = 0 := zero_comp data.u'

/-- **Theorem (Mac Lane VIII.4, p. 207): Construction of the Connecting Homomorphism δ**
    In any abelian category, given the Snake diagram data, the central composite
    `β₀ = k' ≫ g ≫ p' : d ⟶ d'` satisfies `β₀ ≫ s' = 0` and `s ≫ β₀ = 0`,
    and therefore factors uniquely as `β₀ = u ≫ δ ≫ u'` for a unique arrow `δ : c₀ ⟶ a₁`. -/
def snake_connecting_hom {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    (data : SnakeConnectingData m e m' e' f g h) :
    { δ : data.c₀ ⟶ data.a₁ // data.u ≫ δ ≫ data.u' = data.k' ≫ g ≫ data.p' } := by
  let β₀ : data.d ⟶ data.d' := data.k' ≫ g ≫ data.p'
  have hZeroS' : β₀ ≫ data.s' = 0 := snake_zero_s' m e m' e' f g h hSq2 data
  let β₁ : data.d ⟶ data.a₁ := data.hu'Ker.lift β₀ hZeroS'
  have hβ₁Comm : β₁ ≫ data.u' = β₀ := data.hu'Ker.lift_comm β₀ hZeroS'
  have hZeroS : data.s ≫ β₁ = 0 := by
    apply data.hu'Mono.cancel_left
    calc
      (data.s ≫ β₁) ≫ data.u' = data.s ≫ (β₁ ≫ data.u') := by rw [IsAssociative.assoc]
      _ = data.s ≫ β₀ := by rw [hβ₁Comm]
      _ = 0 := snake_zero_s m e m' e' f g h hSq1 data
      _ = 0 ≫ data.u' := (zero_comp data.u').symm
  let δ : data.c₀ ⟶ data.a₁ := data.huCoker.desc β₁ hZeroS
  have hδComm : data.u ≫ δ = β₁ := data.huCoker.desc_comm β₁ hZeroS
  have hFactor : (data.u ≫ δ) ≫ data.u' = β₀ := by rw [hδComm, hβ₁Comm]
  have hFinal : data.u ≫ δ ≫ data.u' = β₀ := by
    calc
      data.u ≫ δ ≫ data.u' = (data.u ≫ δ) ≫ data.u' := by rw [← IsAssociative.assoc]
      _ = β₀ := hFactor
  exact ⟨δ, hFinal⟩

/-- **Theorem (Mac Lane VIII.4, p. 207): Uniqueness of the Connecting Homomorphism δ**
    The connecting morphism `δ` is uniquely determined by `u ≫ δ ≫ u' = β₀`. -/
theorem snake_connecting_hom_unique {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (data : SnakeConnectingData m e m' e' f g h)
    (δ₁ δ₂ : data.c₀ ⟶ data.a₁)
    (h₁ : data.u ≫ δ₁ ≫ data.u' = data.k' ≫ g ≫ data.p')
    (h₂ : data.u ≫ δ₂ ≫ data.u' = data.k' ≫ g ≫ data.p') :
    δ₁ = δ₂ := by
  have hEq : data.u ≫ δ₁ ≫ data.u' = data.u ≫ δ₂ ≫ data.u' := by rw [h₁, h₂]
  -- Left cancel data.u' using hu'Mono:
  have hMidEq : data.u ≫ δ₁ = data.u ≫ δ₂ := by
    apply data.hu'Mono.cancel_left
    calc
      (data.u ≫ δ₁) ≫ data.u' = data.u ≫ δ₁ ≫ data.u' := by rw [← IsAssociative.assoc]
      _ = data.u ≫ δ₂ ≫ data.u' := hEq
      _ = (data.u ≫ δ₂) ≫ data.u' := by rw [← IsAssociative.assoc]
  -- Right cancel data.u using huEpi:
  exact data.huEpi.cancel_right δ₁ δ₂ hMidEq

end Exact
