import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Equalizer
import Exact.Homological.Biproduct
import Exact.Homological.Abelian

universe v u

/-!
# Exact.Homological.Diagram.Snake.Data (Snake Lemma Diagram Data & Spine)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 206–208, Diagram (5) & (7)).

## Content
`SnakeConnectingData`: The central spine in Mac Lane's construction of the Connecting Homomorphism:
- `c₀`: `ker h` with kernel morphism `k : c₀ ⟶ C_obj`
- `a₁`: `coker f` with cokernel morphism `p : A' ⟶ a₁`
- Pullback roof `d` of `(e, k)` with projection `u : d ⟶ c₀` epic and `k' : d ⟶ B`
- Pushout floor `d'` of `(m', p)` with injection `u' : a₁ ⟶ d'` monic and `p' : B' ⟶ d'`
- Kernel/Cokernel exact conditions for the roofs (`s : A ⟶ d`, `s' : d' ⟶ C'_obj`)
- External commutativity relations
-/

namespace Exact

open Preadditive
open Exact.Abelian

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The data of the central spine in Mac Lane's construction of the Connecting Homomorphism
    (CWM VIII.4, p. 207, Diagram (7)):
    - `c₀`: `ker h`
    - `a₁`: `coker f`
    - `d`: pullback object of `(e, k)` with projection `u : d ⟶ c₀` epic and `k' : d ⟶ B`
    - `d'`: pushout object of `(m', p)` with injection `u' : a₁ ⟶ d'` monic and `p' : B' ⟶ d'`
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

end Exact
