import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Preadditive

/-!
# Exact.Tactics.Category (Scoped Categorical & Preadditive Normalizers)

Deterministic normalizers operating strictly on bounded, explicit lemma lists
(zero global `simp` sweeps, zero backtracking).
-/

namespace Exact.Tactics.Category

/-- Right-associates arrow composition and cancels identity arrows using only the three
    core category laws. -/
scoped macro "cat_assoc" : tactic =>
  `(tactic| simp only [Exact.IsAssociative.assoc, Exact.IsLeftUnital.id_comp, Exact.IsRightUnital.comp_id])

/-- Deterministic preadditive diagram normalizer: normalizes associativity, identities,
    zero absorption, and subtraction bilinearity using a fixed finite lemma list. -/
scoped macro "preadd_zero" : tactic =>
  `(tactic| simp only [
    Exact.IsAssociative.assoc,
    Exact.IsLeftUnital.id_comp,
    Exact.IsRightUnital.comp_id,
    Exact.Preadditive.comp_zero,
    Exact.Preadditive.zero_comp,
    Exact.Preadditive.comp_sub,
    Exact.Preadditive.sub_comp,
    Exact.Preadditive.sub_self,
    Exact.Preadditive.sub_zero',
    Exact.HasZeroMorphisms.comp_zero,
    Exact.HasZeroMorphisms.zero_comp
  ])

end Exact.Tactics.Category
