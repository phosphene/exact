import Exact

/-!
# Tests.Compute.HomologicalCompute (Executable Oracles for Abelian `FinVect 5`)

Executes Tier VI homological theorems directly on concrete matrices in `FinVect 5`:
1. Gaussian rank normal form (`computeNormalForm`).
2. `epiMonicFactorization` & First Isomorphism Theorem (`coimage_iso_image`).
3. Short Five Lemma (`short_five_iso`) computing an actual non-diagonal matrix inverse `g⁻¹`.
4. Nontrivial Snake Lemma connecting homomorphism `δ : ker h ⟶ coker f` (`δ ≠ 0`, `u ≫ δ ≫ u' = k' ≫ g ≫ p'`).
-/

namespace Tests.Compute

open Exact
open Exact.Abelian
open Exact.Model
open Exact.Model.FinVect

private def f5 (k : Nat) : ZMod 5 := ZMod.ofNat (by decide) k

/-- Concrete rank-1 `2 × 2` matrix `[[1, 2], [2, 4]]` over `ZMod 5`. -/
private def matRank1 : (⟨2⟩ : FinVect 5) ⟶ ⟨2⟩ := fun i j =>
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => f5 1 | ⟨0, _⟩, ⟨1, _⟩ => f5 2
  | ⟨1, _⟩, ⟨0, _⟩ => f5 2 | ⟨1, _⟩, ⟨1, _⟩ => f5 4

-- 1. Execute `computeNormalForm` and verify rank = 1 and exact factorization!
#guard (computeNormalForm matRank1).r == 1
#guard ((computeNormalForm matRank1).P.hom ≫ canonProj 2 2 1 ≫ (computeNormalForm matRank1).Q.hom) == matRank1

-- 2. Execute `epiMonicFactorization` & `coimage_iso_image` on `matRank1`!
private def factRank1 : EpiMonicFactorization matRank1 := epiMonicFactorization matRank1
#guard factRank1.imObj == ⟨1⟩
#guard (factRank1.e ≫ factRank1.m) == matRank1
#guard ((coimage_iso_image matRank1 factRank1 factRank1).hom ≫
        (coimage_iso_image matRank1 factRank1 factRank1).inv) == 𝟙 factRank1.imObj

-- 3. Short Five Lemma on a concrete non-diagonal upper-triangular matrix `g = [[2, 1], [0, 3]]`!
--    Exact row: `0 → 1 ─m─⟶ 2 ─e─⟶ 1 → 0` with `m = [1, 0]` (`canonProj 1 2 1`) and `e = [0, 1]^T` (`canonCokerHom 2 1`).
private def rowM : (⟨1⟩ : FinVect 5) ⟶ ⟨2⟩ := canonProj 1 2 1
private def rowE : (⟨2⟩ : FinVect 5) ⟶ ⟨1⟩ := canonCokerHom 2 1

private def rowSES : ShortExactSequence (C := FinVect 5) ⟨1⟩ ⟨2⟩ ⟨1⟩ where
  f := rowM
  g := rowE
  is_kernel_f := canonProj_normal_mono (p := 5) (by decide)
  is_coker_g := canonProj_isCokernel (p := 5) (by decide) (by decide)

private def fiveF : (⟨1⟩ : FinVect 5) ⟶ ⟨1⟩ := fun _ _ => f5 2
private def fiveH : (⟨1⟩ : FinVect 5) ⟶ ⟨1⟩ := fun _ _ => f5 3
private def fiveG : (⟨2⟩ : FinVect 5) ⟶ ⟨2⟩ := fun i j =>
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => f5 2 | ⟨0, _⟩, ⟨1, _⟩ => f5 0
  | ⟨1, _⟩, ⟨0, _⟩ => f5 1 | ⟨1, _⟩, ⟨1, _⟩ => f5 3

private def isoFiveF : Iso (FinVect 5) ⟨1⟩ ⟨1⟩ :=
  ⟨fiveF, fun _ _ => f5 3, by decide, by decide⟩

private def isoFiveH : Iso (FinVect 5) ⟨1⟩ ⟨1⟩ :=
  ⟨fiveH, fun _ _ => f5 2, by decide, by decide⟩

private def computedFiveIso : { iso : Iso (FinVect 5) ⟨2⟩ ⟨2⟩ // iso.hom = fiveG } :=
  short_five_iso rowM rowE rowSES.is_kernel_f rowSES.is_coker_g
    rowM rowE rowSES.is_kernel_f rowSES.is_coker_g
    fiveF fiveG fiveH (by decide) (by decide) isoFiveF rfl isoFiveH rfl

-- Verify witness preservation AND executable inverse matrix!
#guard computedFiveIso.val.hom == fiveG
#guard (fiveG ≫ computedFiveIso.val.inv) == 𝟙 (⟨2⟩ : FinVect 5)
#guard (computedFiveIso.val.inv ≫ fiveG) == 𝟙 (⟨2⟩ : FinVect 5)

-- 4. Nontrivial Snake Lemma Connecting Homomorphism `δ ≠ 0`!
--    Vertical arrows: `f = 0`, `h = 0`, `g = [[0, 0], [1, 0]]` (maps `(x, y) ↦ (y, 0)`).
private def snakeF : (⟨1⟩ : FinVect 5) ⟶ ⟨1⟩ := 0
private def snakeH : (⟨1⟩ : FinVect 5) ⟶ ⟨1⟩ := 0
private def snakeG : (⟨2⟩ : FinVect 5) ⟶ ⟨2⟩ := fun i j =>
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => f5 0 | ⟨0, _⟩, ⟨1, _⟩ => f5 0
  | ⟨1, _⟩, ⟨0, _⟩ => f5 1 | ⟨1, _⟩, ⟨1, _⟩ => f5 0

private def snakeData : SnakeConnectingData rowM rowE rowM rowE snakeF snakeG snakeH :=
  mkSnakeConnectingData rowSES rowSES snakeF snakeG snakeH

private def snakeDelta :=
  snake_connecting_hom rowM rowE rowM rowE snakeF snakeG snakeH (by decide) (by decide) snakeData

-- Verify dimensions `ker h = 1`, `coker f = 1`, connecting relation, AND `δ ≠ 0`!
#guard snakeData.c₀ == ⟨1⟩
#guard snakeData.a₁ == ⟨1⟩
#guard (snakeData.u ≫ snakeDelta.val ≫ snakeData.u') == (snakeData.k' ≫ snakeG ≫ snakeData.p')
#guard snakeDelta.val != (0 : snakeData.c₀ ⟶ snakeData.a₁)

/-- Runtime IO oracle executing all `FinVect 5` homological computations. -/
def runHomologicalComputeOracles : IO Unit := do
  if (computeNormalForm matRank1).r != 1 then
    throw <| IO.userError "[ORACLE FAIL] matRank1 normal form rank != 1"
  if (fiveG ≫ computedFiveIso.val.inv) != 𝟙 (⟨2⟩ : FinVect 5) then
    throw <| IO.userError "[ORACLE FAIL] short_five_iso right inverse check failed"
  if (computedFiveIso.val.inv ≫ fiveG) != 𝟙 (⟨2⟩ : FinVect 5) then
    throw <| IO.userError "[ORACLE FAIL] short_five_iso left inverse check failed"
  if snakeDelta.val == (0 : snakeData.c₀ ⟶ snakeData.a₁) then
    throw <| IO.userError "[ORACLE FAIL] nontrivial Snake connecting homomorphism δ vanished!"
  if (snakeData.u ≫ snakeDelta.val ≫ snakeData.u') != (snakeData.k' ≫ snakeG ≫ snakeData.p') then
    throw <| IO.userError "[ORACLE FAIL] Snake connecting equation u ≫ δ ≫ u' = β₀ failed!"
  IO.println "  [PASS] Compute (Homological/FinVect 5): NormalForm, FirstIso, ShortFive inverse, & nontrivial Snake δ ≠ 0 verified."

end Tests.Compute
