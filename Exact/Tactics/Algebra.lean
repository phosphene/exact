import Exact.Ground.Algebra.Naturality

/-!
# Exact.Tactics.Algebra (Scoped Naturality & LinearMap Normalizer)

Deterministic normalizer for linear map and iterated conjugate evaluation equalities.
-/

namespace Exact.Tactics.Algebra

/-- Normalizes `LinearMap` and double-dual `tauLinear` / `inducedIteratedConjugateLinear`
    commutation equations deterministically by extensionality and definitional unfolding. -/
scoped macro "eval_unfold" : tactic =>
  `(tactic| (
    repeat apply Exact.Ground.Algebra.Naturality.LinearMap.ext; intro _
    rfl
  ))

end Exact.Tactics.Algebra
