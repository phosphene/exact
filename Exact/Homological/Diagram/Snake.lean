import Exact.Homological.Diagram.Snake.Data
import Exact.Homological.Diagram.Snake.Roof
import Exact.Homological.Diagram.Snake.Floor
import Exact.Homological.Diagram.Snake.Construct
import Exact.Homological.Diagram.Snake.Vanishing
import Exact.Homological.Diagram.Snake.Connecting
import Exact.Homological.Diagram.Snake.Naturality

/-!
# Exact.Homological.Diagram.Snake (Root Facade for The Snake Lemma)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 206–208, Diagram (5) & (7), Sequence (6)).

Re-exports decomposed Snake Lemma modules:
- `Exact.Homological.Diagram.Snake.Data`: SnakeConnectingData spine structure.
- `Exact.Homological.Diagram.Snake.Vanishing`: Boundary vanishing theorems `snake_zero_s'` and `snake_zero_s`.
- `Exact.Homological.Diagram.Snake.Connecting`: Construction and uniqueness of connecting morphism `δ`.
- `Exact.Homological.Diagram.Snake.Naturality`: Naturality of the connecting homomorphism `δ`.
-/
