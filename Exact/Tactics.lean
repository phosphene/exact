import Exact.Tactics.Core
import Exact.Tactics.Order
import Exact.Tactics.Category
import Exact.Tactics.Algebra

/-!
# Exact.Tactics (Root Facade for Scoped Phosphene Micro-Tactics)

All tactics are strictly `scoped` under `Exact.Tactics.{Order,Category,Algebra}` so
importing `Exact` causes zero global grammar pollution.
-/
