import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive

universe v u

/-!
# Exact.Equalizer (Equalizers and Coequalizers as Kernels and Cokernels)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", p. 191):
> *"In any Ab-category A, all equalizers are kernels... Given a parallel pair f, g : b ⟶ c,
> a third arrow h : a ⟶ b satisfies f h = g h if and only if (f - g) h = 0.
> Therefore the universal such h can be described either as the equalizer of f and g
> or as the kernel of f - g."*

David A. Buchsbaum (1955), "Exact categories and duality".

## Theorems Formalized
1. `IsEqualizer e f g`: General category-theoretic equalizer of parallel arrows `f, g : X ⟶ Y`.
2. `IsCoequalizer c f g`: General category-theoretic coequalizer of parallel arrows `f, g : X ⟶ Y`.
3. `equalizer_of_kernel_sub`: Any kernel of `f - g` is an equalizer of `f` and `g`.
4. `kernel_sub_of_equalizer`: Any equalizer of `f` and `g` is a kernel of `f - g`.
5. `coequalizer_of_cokernel_sub`: Any cokernel of `f - g` is a coequalizer of `f` and `g`.
6. `cokernel_sub_of_coequalizer`: Any coequalizer of `f` and `g` is a cokernel of `f - g`.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C]

/-- The universal property of an Equalizer of parallel morphisms `f, g : X ⟶ Y`. -/
structure IsEqualizer {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y) where
  equalize : e ≫ f = e ≫ g
  lift {W : C} (h : W ⟶ X) (hEq : h ≫ f = h ≫ g) : W ⟶ E
  lift_comm {W : C} (h : W ⟶ X) (hEq : h ≫ f = h ≫ g) : lift h hEq ≫ e = h
  uniq {W : C} (h : W ⟶ X) (hEq : h ≫ f = h ≫ g) (l : W ⟶ E) :
    l ≫ e = h → l = lift h hEq

/-- The universal property of a Coequalizer of parallel morphisms `f, g : X ⟶ Y`. -/
structure IsCoequalizer {X Y Q : C} (f g : X ⟶ Y) (q : Y ⟶ Q) where
  coequalize : f ≫ q = g ≫ q
  desc {Z : C} (h : Y ⟶ Z) (hEq : f ≫ h = g ≫ h) : Q ⟶ Z
  desc_comm {Z : C} (h : Y ⟶ Z) (hEq : f ≫ h = g ≫ h) : q ≫ desc h hEq = h
  uniq {Z : C} (h : Y ⟶ Z) (hEq : f ≫ h = g ≫ h) (d : Q ⟶ Z) :
    q ≫ d = h → d = desc h hEq

section PreadditiveEqualizers

variable [Preadditive C]

/-- **Fundamental Theorem (Mac Lane VIII.1, p. 191):**
    In any preadditive category, every kernel of `f - g` is an equalizer of `f` and `g`. -/
def equalizerOfKernelSub {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y)
    (hk : IsKernel e (f - g)) : IsEqualizer e f g where
  equalize := by
    have hCompZero : e ≫ (f - g) = 0 := hk.comp_zero
    rw [comp_sub] at hCompZero
    exact eq_of_sub_eq_zero hCompZero
  lift {W} h hEq :=
    have hSubZero : h ≫ (f - g) = 0 := by
      rw [comp_sub]
      exact sub_eq_zero hEq
    hk.lift h hSubZero
  lift_comm {W} h hEq := by
    have hSubZero : h ≫ (f - g) = 0 := by
      rw [comp_sub]
      exact sub_eq_zero hEq
    exact hk.lift_comm h hSubZero
  uniq {W} h hEq l hl := by
    have hSubZero : h ≫ (f - g) = 0 := by
      rw [comp_sub]
      exact sub_eq_zero hEq
    exact hk.uniq h hSubZero l hl

/-- **Fundamental Theorem (Mac Lane VIII.1, p. 191):**
    In any preadditive category, every equalizer of `f` and `g` is a kernel of `f - g`. -/
def kernelSubOfEqualizer {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y)
    (he : IsEqualizer e f g) : IsKernel e (f - g) where
  comp_zero := by
    rw [comp_sub]
    exact sub_eq_zero he.equalize
  lift {W} h hZero :=
    have hEq : h ≫ f = h ≫ g := by
      have hSub : (h ≫ f) - (h ≫ g) = 0 := by
        rw [← comp_sub]
        exact hZero
      exact eq_of_sub_eq_zero hSub
    he.lift h hEq
  lift_comm {W} h hZero := by
    have hEq : h ≫ f = h ≫ g := by
      have hSub : (h ≫ f) - (h ≫ g) = 0 := by
        rw [← comp_sub]
        exact hZero
      exact eq_of_sub_eq_zero hSub
    exact he.lift_comm h hEq
  uniq {W} h hZero l hl := by
    have hEq : h ≫ f = h ≫ g := by
      have hSub : (h ≫ f) - (h ≫ g) = 0 := by
        rw [← comp_sub]
        exact hZero
      exact eq_of_sub_eq_zero hSub
    exact he.uniq h hEq l hl

/-- **Dual Theorem (Mac Lane VIII.1):**
    In any preadditive category, every cokernel of `f - g` is a coequalizer of `f` and `g`. -/
def coequalizerOfCokernelSub {X Y Q : C} (f g : X ⟶ Y) (q : Y ⟶ Q)
    (hc : IsCokernel (f - g) q) : IsCoequalizer f g q where
  coequalize := by
    have hZeroComp : (f - g) ≫ q = 0 := hc.zero_comp
    rw [sub_comp] at hZeroComp
    exact eq_of_sub_eq_zero hZeroComp
  desc {Z} h hEq :=
    have hSubZero : (f - g) ≫ h = 0 := by
      rw [sub_comp]
      exact sub_eq_zero hEq
    hc.desc h hSubZero
  desc_comm {Z} h hEq := by
    have hSubZero : (f - g) ≫ h = 0 := by
      rw [sub_comp]
      exact sub_eq_zero hEq
    exact hc.desc_comm h hSubZero
  uniq {Z} h hEq d hd := by
    have hSubZero : (f - g) ≫ h = 0 := by
      rw [sub_comp]
      exact sub_eq_zero hEq
    exact hc.uniq h hSubZero d hd

/-- **Dual Theorem (Mac Lane VIII.1):**
    In any preadditive category, every coequalizer of `f` and `g` is a cokernel of `f - g`. -/
def cokernelSubOfCoequalizer {X Y Q : C} (f g : X ⟶ Y) (q : Y ⟶ Q)
    (hq : IsCoequalizer f g q) : IsCokernel (f - g) q where
  zero_comp := by
    rw [sub_comp]
    exact sub_eq_zero hq.coequalize
  desc {Z} h hZero :=
    have hEq : f ≫ h = g ≫ h := by
      have hSub : (f ≫ h) - (g ≫ h) = 0 := by
        rw [← sub_comp]
        exact hZero
      exact eq_of_sub_eq_zero hSub
    hq.desc h hEq
  desc_comm {Z} h hZero := by
    have hEq : f ≫ h = g ≫ h := by
      have hSub : (f ≫ h) - (g ≫ h) = 0 := by
        rw [← sub_comp]
        exact hZero
      exact eq_of_sub_eq_zero hSub
    exact hq.desc_comm h hEq
  uniq {Z} h hZero d hd := by
    have hEq : f ≫ h = g ≫ h := by
      have hSub : (f ≫ h) - (g ≫ h) = 0 := by
        rw [← sub_comp]
        exact hZero
      exact eq_of_sub_eq_zero hSub
    exact hq.uniq h hEq d hd

end PreadditiveEqualizers

end Exact
