import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel

universe v u

/-!
# Exact.Homological.Galois.Connection (The Kernel–Cokernel Galois Connection)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", pp. 191–194).

## Content
- Preorders of inbound and outbound arrows (`InboundFactor`, `OutboundFactor`).
- Factoring through kernels (`factor_kernel_iff`).
- Factoring through cokernels (`factor_cokernel_iff`).
- Core Galois connection equivalence:
  `InboundFactor f (ker u) ↔ OutboundFactor (coker f) u`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The factoring preorder on inbound arrows to `X`: `g ⪯Inbound f` if `g` factors through `f`. -/
def InboundFactor {A B X : C} (g : A ⟶ X) (f : B ⟶ X) : Prop :=
  ∃ (h : A ⟶ B), h ≫ f = g

/-- The factoring preorder on outbound arrows from `X`: `u ⪯Outbound v` if `v` factors through `u`. -/
def OutboundFactor {X A B : C} (u : X ⟶ A) (v : X ⟶ B) : Prop :=
  ∃ (h : A ⟶ B), u ≫ h = v

namespace Galois

/-- **Theorem (Mac Lane VIII.1, Formula (1)):**
    `f` factors through `ker u` if and only if `f ≫ u = 0`. -/
theorem factor_kernel_iff {A X Y : C} (f : A ⟶ X) (u : X ⟶ Y)
    {K : C} (k : K ⟶ X) (hk : IsKernel k u) :
    InboundFactor f k ↔ f ≫ u = HasZeroMorphisms.zeroMap A Y := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [IsAssociative.assoc, hk.comp_zero, HasZeroMorphisms.comp_zero]
  · intro hZero
    exact ⟨hk.lift f hZero, hk.lift_comm f hZero⟩

/-- **Theorem (Mac Lane VIII.1, Formula (1) Dual):**
    `v` factors through `coker f` if and only if `f ≫ v = 0`. -/
theorem factor_cokernel_iff {A X Y : C} (f : A ⟶ X) (v : X ⟶ Y)
    {Q : C} (p : X ⟶ Q) (hp : IsCokernel f p) :
    OutboundFactor p v ↔ f ≫ v = HasZeroMorphisms.zeroMap A Y := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [← IsAssociative.assoc, hp.zero_comp, HasZeroMorphisms.zero_comp]
  · intro hZero
    exact ⟨hp.desc v hZero, hp.desc_comm v hZero⟩

/-- **The Core Galois Connection Equivalence (Mac Lane VIII.1 (1)):**
    `InboundFactor f (ker u) ↔ OutboundFactor (coker f) u`. -/
theorem galois_connection {A X Y : C} (f : A ⟶ X) (u : X ⟶ Y)
    {K : C} (k : K ⟶ X) (hk : IsKernel k u)
    {Q : C} (p : X ⟶ Q) (hp : IsCokernel f p) :
    InboundFactor f k ↔ OutboundFactor p u := by
  rw [factor_kernel_iff f u k hk]
  rw [factor_cokernel_iff f u p hp]

end Galois

end Exact
