import Exact.Ground.Order.Return.Ring
import Exact.Ground.Order.Return.Poset
import Exact.Ground.Order.Return.FixedPoints
import Exact.Ground.Order.Return.Valuation

/-!
# Exact.Ground.Order.Return (Meserve Return Loops & Ring Grounding)

A fully decomposed formalization of Bruce E. Meserve (1955), *Fundamental Concepts of Geometry*,
Chapter 2 (Systematic Restriction), and Saunders Mac Lane (1936), *A Construction for Absolute
Values in Polynomial Rings*, Transactions of the AMS, Vol. 39, pp. 363–395.

## Decomposed Micro-Module Architecture
1. `Exact.Ground.Order.Return.Ring`:
   Loop 1 (Ring-to-Base Return): `OrderedRing` restricted to positive fiber `{x | 0 < x}`
   re-derives `PositiveCone R` with exact round-trip equivalence (`toPositiveCone_lt_iff`).
2. `Exact.Ground.Order.Return.Poset`:
   Loop 2 (Preorder-to-Poset Universal Factorization): Universal reflection of `Preorder α`
   into skeletal `Poset (PosetReflection α)`, unique monotone lifting `liftMonotone`.
3. `Exact.Ground.Order.Return.FixedPoints`:
   Loop 3 (Galois Fixed-Point Isomorphism): Restriction of any Galois connection `l ⊣ u`
   to closed elements yields an exact order-isomorphism (`closed_le_iff`).
4. `Exact.Ground.Order.Return.Valuation`:
   Mac Lane (1936) Valuation Ideals: Valuation filter cuts `valIdeal v γ`, ultrametric
   closure, and the antitone threshold correspondence returning into `Base.Ring`.
-/
