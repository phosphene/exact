import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Equalizer.Universal

universe v u

/-!
# Exact.Homological.Equalizer.Kernel (Mac Lane VIII.1: Equalizers as Kernels)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", p. 191).

## Content
In any Ab-category `C`, equalizers of `f, g` coincide with kernels of `f - g`:
- `equalizerOfKernelSub`: Kernel of `f - g` induces an equalizer of `f` and `g`.
- `kernelSubOfEqualizer`: Equalizer of `f` and `g` induces a kernel of `f - g`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In any preadditive category, every kernel of `f - g` is an equalizer of `f` and `g` (Mac Lane VIII.1). -/
def equalizerOfKernelSub {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y)
    (hk : IsKernel e (f - g)) : IsEqualizer e f g where
  equalize := by
    have hCompZero : e ≫ (f - g) = 0 := hk.comp_zero
    rw [comp_sub] at hCompZero
    exact eq_of_sub_eq_zero hCompZero
  lift {W} h hEq :=
    have hSubZero : h ≫ (f - g) = 0 := by
      rw [comp_sub]; exact sub_eq_zero hEq
    hk.lift h hSubZero
  lift_comm {W} h hEq := by
    have hSubZero : h ≫ (f - g) = 0 := by
      rw [comp_sub]; exact sub_eq_zero hEq
    exact hk.lift_comm h hSubZero
  uniq {W} h hEq l hl := by
    have hSubZero : h ≫ (f - g) = 0 := by
      rw [comp_sub]; exact sub_eq_zero hEq
    exact hk.uniq h hSubZero l hl

/-- In any preadditive category, every equalizer of `f` and `g` is a kernel of `f - g` (Mac Lane VIII.1). -/
def kernelSubOfEqualizer {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y)
    (he : IsEqualizer e f g) : IsKernel e (f - g) where
  comp_zero := by
    rw [comp_sub]; exact sub_eq_zero he.equalize
  lift {W} h hZero :=
    have hEq : h ≫ f = h ≫ g := by
      have hSub : (h ≫ f) - (h ≫ g) = 0 := by
        rw [← comp_sub]; exact hZero
      exact eq_of_sub_eq_zero hSub
    he.lift h hEq
  lift_comm {W} h hZero := by
    have hEq : h ≫ f = h ≫ g := by
      have hSub : (h ≫ f) - (h ≫ g) = 0 := by
        rw [← comp_sub]; exact hZero
      exact eq_of_sub_eq_zero hSub
    exact he.lift_comm h hEq
  uniq {W} h hZero l hl := by
    have hEq : h ≫ f = h ≫ g := by
      have hSub : (h ≫ f) - (h ≫ g) = 0 := by
        rw [← comp_sub]; exact hZero
      exact eq_of_sub_eq_zero hSub
    exact he.uniq h hEq l hl

end Exact
