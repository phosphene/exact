universe v u

/-!
# Exact.Category.Core.Quiver (Directed Graphs and Arrow Notation)

## Conceptual Genealogy
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter XI (relations).
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 3 ("Functors").
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.7.

## Content
Layer 0: Raw directed graph (quiver) data, promoting carrier of edge relations from
`Prop` (proof-irrelevant) to `Type v` (proof-relevant).
-/

namespace Exact

/-- Layer 0: Raw directed graph (quiver) data.
    Promoting carrier of edge relations from `Prop` (proof-irrelevant) to `Type v` (proof-relevant). -/
class Quiver (obj : Type u) where
  Hom : obj → obj → Type v

infixr:10 " ⟶ " => Quiver.Hom
scoped infixr:10 " --> " => Quiver.Hom

end Exact
