import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Equalizer.Universal

universe v u

/-!
# Exact.Homological.Equalizer.Cokernel (Mac Lane VIII.1: Coequalizers as Cokernels)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", p. 191).

## Content
In any Ab-category `C`, coequalizers of `f, g` coincide with cokernels of `f - g`:
- `coequalizerOfCokernelSub`: Cokernel of `f - g` induces a coequalizer of `f` and `g`.
- `cokernelSubOfCoequalizer`: Coequalizer of `f` and `g` induces a cokernel of `f - g`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In any preadditive category, every cokernel of `f - g` is a coequalizer of `f` and `g` (Mac Lane VIII.1). -/
def coequalizerOfCokernelSub {X Y Q : C} (f g : X ⟶ Y) (q : Y ⟶ Q)
    (hc : IsCokernel (f - g) q) : IsCoequalizer f g q where
  coequalize := by
    have hZeroComp : (f - g) ≫ q = 0 := hc.zero_comp
    rw [sub_comp] at hZeroComp
    exact eq_of_sub_eq_zero hZeroComp
  desc {Z} h hEq :=
    have hSubZero : (f - g) ≫ h = 0 := by
      rw [sub_comp]; exact sub_eq_zero hEq
    hc.desc h hSubZero
  desc_comm {Z} h hEq := by
    have hSubZero : (f - g) ≫ h = 0 := by
      rw [sub_comp]; exact sub_eq_zero hEq
    exact hc.desc_comm h hSubZero
  uniq {Z} h hEq d hd := by
    have hSubZero : (f - g) ≫ h = 0 := by
      rw [sub_comp]; exact sub_eq_zero hEq
    exact hc.uniq h hSubZero d hd

/-- In any preadditive category, every coequalizer of `f` and `g` is a cokernel of `f - g` (Mac Lane VIII.1). -/
def cokernelSubOfCoequalizer {X Y Q : C} (f g : X ⟶ Y) (q : Y ⟶ Q)
    (hq : IsCoequalizer f g q) : IsCokernel (f - g) q where
  zero_comp := by
    rw [sub_comp]; exact sub_eq_zero hq.coequalize
  desc {Z} h hZero :=
    have hEq : f ≫ h = g ≫ h := by
      have hSub : (f ≫ h) - (g ≫ h) = 0 := by
        rw [← sub_comp]; exact hZero
      exact eq_of_sub_eq_zero hSub
    hq.desc h hEq
  desc_comm {Z} h hZero := by
    have hEq : f ≫ h = g ≫ h := by
      have hSub : (f ≫ h) - (g ≫ h) = 0 := by
        rw [← sub_comp]; exact hZero
      exact eq_of_sub_eq_zero hSub
    exact hq.desc_comm h hEq
  uniq {Z} h hZero d hd := by
    have hEq : f ≫ h = g ≫ h := by
      have hSub : (f ≫ h) - (g ≫ h) = 0 := by
        rw [← sub_comp]; exact hZero
      exact eq_of_sub_eq_zero hSub
    exact hq.uniq h hEq d hd

end Exact
