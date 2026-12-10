import Exact.Homological.Diagram.Snake.Naturality.Morphism
import Exact.Homological.Diagram.Snake.Naturality.InducedKerCoker
import Exact.Homological.Diagram.Snake.Naturality.RoofFloor
import Exact.Homological.Diagram.Snake.Naturality.Theorem

/-!
# Exact.Homological.Diagram.Snake.Naturality (Root Facade for Snake Connecting Hom Naturality)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural Equivalences" (§3–5).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.4.
- Saunders Mac Lane (1963), *Homology*, Chapter II.4.

Re-exports decomposed naturality micro-modules:
- `Exact.Homological.Diagram.Snake.Naturality.Morphism`: Morphism between Snake diagrams (3D prism).
- `Exact.Homological.Diagram.Snake.Naturality.InducedKerCoker`: Induced maps on `ker(h)` and `coker(f)`.
- `Exact.Homological.Diagram.Snake.Naturality.RoofFloor`: Intertwining through pullback roofs and pushout floors.
- `Exact.Homological.Diagram.Snake.Naturality.Theorem`: The main theorem `snake_connecting_hom_naturality`.
-/
