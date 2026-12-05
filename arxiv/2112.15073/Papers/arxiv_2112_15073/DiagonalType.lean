module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2112_15073.ConvolutionLocal
public import Papers.arxiv_2112_15073.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Operators of Diagonal Type on `L²(𝕋)`

This module formalizes Section 7.1 of Dmitry Treschev's paper "$\mu$-norm of an operator",
developing the space `DiagonalTypeOp` (`𝒟𝒯`) of bounded operators on `L²(AddCircle (2π))`
whose Fourier matrix diagonals `c_s = sup_{j ∈ ℤ} |W_{s + j, j}|` are summable:

* Fourier matrix elements `matElem W j k = fourierCoeff (W e_k) j = ⟪e_j, W e_k⟫`,
  their algebraic identities (`matElem_adjoint`, `matElem_comp`), and the Fourier-matrix action
  `fourierCoeff_apply_eq_tsum_matElem`.
* Diagonal bounds `diagBound W s`, the predicate `IsDiagonalType W`, the diagonal-type norm
  `dtNorm W`, and the infimal-majorant characterization `dtNorm_eq_sInf` (`dfn:||DT`).
* Examples 1–4: convolution operators (`isDiagonalType_convOp`, `dtNorm_convOp`), multiplication
  operators with absolutely convergent Fourier series (`isDiagonalType_multiplicationOperator`,
  `dtNorm_multiplicationOperator`, and the `L∞` norm bound), adjoints (`dtNorm_adjoint`), and
  linear combinations (`isDiagonalType_linearComb`, `dtNorm_linearComb_le`).
* Product stability `dtNorm (W₁ ∘L W₂) ≤ dtNorm W₁ * dtNorm W₂` (`lem:prod_diag`).
* Operator norm bound `‖W‖ ≤ dtNorm W` (`lem:normdiagtype`).
* Completeness `CompleteSpace DiagonalTypeOp` (`lem:DTclosed`) and the unital Banach
  `*`-algebra structure on `DiagonalTypeOp` (`Ring`, `Algebra ℂ`, `StarRing`, `NormedRing`,
  `NormedAlgebra ℂ`, `NormedStarGroup`, `CompleteSpace`).

All statements and proofs hold under standard Lean axioms.

## Source correspondence

* Section 7.1, equations `(\ref{Lambda_k})`, `(\ref{ConvLambda})`, Definition `dfn:||DT`,
  Examples 1–4, Lemma `lem:prod_diag`, Lemma `lem:DTclosed`, and Lemma `lem:normdiagtype`.

## Formalization notes

* Corollary `cor:C*` (`main.tex:1770`) states that `𝒟𝒯` endowed with `‖·‖_{𝒟𝒯}` is a
  `C*`-algebra. This fails because the `C*`-identity `‖W^* W‖_{𝒟𝒯} = ‖W‖_{𝒟𝒯}²` does not hold
  in general (for instance, for multiplication by `1 + e^{ix} - e^{-ix}`, recorded in
  `Errata.lean`); the valid algebraic structure established here is a unital Banach `*`-algebra.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set Filter ContinuousLinearMap AddCircle
open scoped ENNReal ComplexInnerProductSpace Topology

local instance instFactTwoPiPosDT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The Hilbert space `L²(𝕋)` with normalized Haar probability measure on `AddCircle (2π)`. -/
abbrev L2T : Type :=
  Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))

section MatrixElements

private lemma norm_fourierLp_eq_one (k : ℤ) :
    ‖fourierLp (T := 2 * Real.pi) 2 k‖ = 1 := by
  rw [← coe_fourierBasis (T := 2 * Real.pi)]
  exact (fourierBasis (T := 2 * Real.pi)).orthonormal.1 k

/-- Fourier matrix element `W_{j, k} = (W e_k)_j` of a bounded operator on `L²(𝕋)`. -/
def matElem (W : L2T →L[ℂ] L2T) (j k : ℤ) : ℂ :=
  fourierCoeff (W (fourierLp (T := 2 * Real.pi) 2 k)) j

theorem matElem_def (W : L2T →L[ℂ] L2T) (j k : ℤ) :
    matElem W j k = fourierCoeff (W (fourierLp (T := 2 * Real.pi) 2 k)) j := by
  rw [matElem]

/-- Inner-product expression `W_{j, k} = ⟪e_j, W e_k⟫_ℂ` for a Fourier matrix element. -/
theorem matElem_eq_inner (W : L2T →L[ℂ] L2T) (j k : ℤ) :
    matElem W j k =
      ⟪fourierBasis (T := 2 * Real.pi) j, W (fourierBasis (T := 2 * Real.pi) k)⟫ := by
  rw [matElem_def, ← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]

/-- Every matrix element of `W` is bounded in modulus by `‖W‖`. -/
theorem norm_matElem_le (W : L2T →L[ℂ] L2T) (j k : ℤ) : ‖matElem W j k‖ ≤ ‖W‖ := by
  rw [matElem_eq_inner]
  have hj : ‖fourierBasis (T := 2 * Real.pi) j‖ = 1 :=
    (fourierBasis (T := 2 * Real.pi)).orthonormal.1 j
  have hk : ‖fourierBasis (T := 2 * Real.pi) k‖ = 1 :=
    (fourierBasis (T := 2 * Real.pi)).orthonormal.1 k
  calc
    ‖⟪fourierBasis (T := 2 * Real.pi) j, W (fourierBasis (T := 2 * Real.pi) k)⟫‖
        ≤ ‖fourierBasis (T := 2 * Real.pi) j‖ *
            ‖W (fourierBasis (T := 2 * Real.pi) k)‖ := norm_inner_le_norm _ _
    _ = ‖W (fourierBasis (T := 2 * Real.pi) k)‖ := by rw [hj, one_mul]
    _ ≤ ‖W‖ * ‖fourierBasis (T := 2 * Real.pi) k‖ := W.le_opNorm _
    _ = ‖W‖ := by rw [hk, mul_one]

@[simp]
theorem matElem_zero (j k : ℤ) : matElem (0 : L2T →L[ℂ] L2T) j k = 0 := by
  simp [matElem_eq_inner]

@[simp]
theorem matElem_id (j k : ℤ) :
    matElem (ContinuousLinearMap.id ℂ L2T) j k = if j = k then 1 else 0 := by
  rw [matElem_def, ContinuousLinearMap.id_apply, TauCeti.fourierCoeff_fourierLp]

@[simp]
theorem matElem_one (j k : ℤ) :
    matElem (1 : L2T →L[ℂ] L2T) j k = if j = k then 1 else 0 :=
  matElem_id j k

@[simp]
theorem matElem_add (W₁ W₂ : L2T →L[ℂ] L2T) (j k : ℤ) :
    matElem (W₁ + W₂) j k = matElem W₁ j k + matElem W₂ j k := by
  simp only [matElem_eq_inner, add_apply, inner_add_right]

@[simp]
theorem matElem_neg (W : L2T →L[ℂ] L2T) (j k : ℤ) :
    matElem (-W) j k = -matElem W j k := by
  simp only [matElem_eq_inner, neg_apply, inner_neg_right]

@[simp]
theorem matElem_sub (W₁ W₂ : L2T →L[ℂ] L2T) (j k : ℤ) :
    matElem (W₁ - W₂) j k = matElem W₁ j k - matElem W₂ j k := by
  simp only [matElem_eq_inner, sub_apply, inner_sub_right]

@[simp]
theorem matElem_smul (c : ℂ) (W : L2T →L[ℂ] L2T) (j k : ℤ) :
    matElem (c • W) j k = c * matElem W j k := by
  simp only [matElem_eq_inner, smul_apply, inner_smul_right]

@[simp]
theorem matElem_adjoint (W : L2T →L[ℂ] L2T) (j k : ℤ) :
    matElem (ContinuousLinearMap.adjoint W) j k = starRingEnd ℂ (matElem W k j) := by
  rw [matElem_eq_inner, matElem_eq_inner, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm]

/-- Action of `W` in Fourier coordinates: `∑_k W_{j, k} f_k` converges unconditionally to
`(W f)_j` in `ℂ`. -/
theorem hasSum_fourierCoeff_apply (W : L2T →L[ℂ] L2T) (f : L2T) (j : ℤ) :
    HasSum (fun k : ℤ ↦ matElem W j k * fourierCoeff f k) (fourierCoeff (W f) j) := by
  let L : L2T →L[ℂ] ℂ :=
    (innerSL ℂ (fourierBasis (T := 2 * Real.pi) j)).comp W
  have hL : ∀ g : L2T, L g = fourierCoeff (W g) j := fun g ↦ by
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ← fourierBasis_repr, HilbertBasis.repr_apply_apply]
  have hsum := L.hasSum (hasSum_fourier_series_L2 (T := 2 * Real.pi) f)
  rw [hL f] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [map_smul, hL, smul_eq_mul, matElem_def, mul_comm]

/-- Fourier coordinate representation `(W f)_j = ∑' k, W_{j, k} f_k`. -/
theorem fourierCoeff_apply_eq_tsum_matElem (W : L2T →L[ℂ] L2T) (f : L2T) (j : ℤ) :
    fourierCoeff (W f) j = ∑' k : ℤ, matElem W j k * fourierCoeff f k :=
  (hasSum_fourierCoeff_apply W f j).tsum_eq.symm

/-- Matrix multiplication series `∑_k (W₁)_{j, k} (W₂)_{k, l}` converges to `(W₁ ∘L W₂)_{j, l}`. -/
theorem hasSum_matElem_comp (W₁ W₂ : L2T →L[ℂ] L2T) (j l : ℤ) :
    HasSum (fun k : ℤ ↦ matElem W₁ j k * matElem W₂ k l) (matElem (W₁ ∘L W₂) j l) := by
  simpa only [matElem_def, ContinuousLinearMap.comp_apply] using
    hasSum_fourierCoeff_apply W₁ (W₂ (fourierLp (T := 2 * Real.pi) 2 l)) j

/-- Matrix product formula `(W₁ ∘L W₂)_{j, l} = ∑' k, (W₁)_{j, k} (W₂)_{k, l}`. -/
theorem matElem_comp (W₁ W₂ : L2T →L[ℂ] L2T) (j l : ℤ) :
    matElem (W₁ ∘L W₂) j l = ∑' k : ℤ, matElem W₁ j k * matElem W₂ k l :=
  (hasSum_matElem_comp W₁ W₂ j l).tsum_eq.symm

/-- Two bounded operators on `L²(𝕋)` with identical Fourier matrices are equal. -/
theorem ext_matElem {W₁ W₂ : L2T →L[ℂ] L2T} (h : ∀ j k, matElem W₁ j k = matElem W₂ j k) :
    W₁ = W₂ := by
  ext1 f
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective
  ext j
  rw [fourierBasis_repr, fourierBasis_repr,
    fourierCoeff_apply_eq_tsum_matElem, fourierCoeff_apply_eq_tsum_matElem]
  exact tsum_congr fun k ↦ by rw [h j k]

end MatrixElements

section DiagonalBoundAndNorm

/-- The `s`-th diagonal supremum `c_s = sup_{j ∈ ℤ} |W_{s + j, j}|`. -/
def diagBound (W : L2T →L[ℂ] L2T) (s : ℤ) : ℝ :=
  ⨆ j : ℤ, ‖matElem W (s + j) j‖

theorem diagBound_def (W : L2T →L[ℂ] L2T) (s : ℤ) :
    diagBound W s = ⨆ j : ℤ, ‖matElem W (s + j) j‖ := by
  rw [diagBound]

private lemma bddAbove_norm_matElem (W : L2T →L[ℂ] L2T) (s : ℤ) :
    BddAbove (Set.range fun j : ℤ ↦ ‖matElem W (s + j) j‖) :=
  ⟨‖W‖, by rintro _ ⟨j, rfl⟩; exact norm_matElem_le W (s + j) j⟩

theorem norm_matElem_le_diagBound (W : L2T →L[ℂ] L2T) (j k : ℤ) :
    ‖matElem W j k‖ ≤ diagBound W (j - k) := by
  rw [diagBound_def]
  have hle := le_ciSup (bddAbove_norm_matElem W (j - k)) k
  rwa [sub_add_cancel] at hle

theorem diagBound_le_opNorm (W : L2T →L[ℂ] L2T) (s : ℤ) : diagBound W s ≤ ‖W‖ := by
  rw [diagBound_def]
  exact ciSup_le fun j ↦ norm_matElem_le W (s + j) j

theorem diagBound_nonneg (W : L2T →L[ℂ] L2T) (s : ℤ) : 0 ≤ diagBound W s := by
  rw [diagBound_def]
  exact (norm_nonneg (matElem W (s + 0) 0)).trans (le_ciSup (bddAbove_norm_matElem W s) 0)

theorem diagBound_minimal (W : L2T →L[ℂ] L2T) {c : ℤ → ℝ}
    (hc : ∀ j k, ‖matElem W j k‖ ≤ c (j - k)) (s : ℤ) :
    diagBound W s ≤ c s := by
  rw [diagBound_def]
  exact ciSup_le fun j ↦ by simpa only [add_sub_cancel_right] using hc (s + j) j

@[simp]
theorem diagBound_zero (s : ℤ) : diagBound (0 : L2T →L[ℂ] L2T) s = 0 := by
  refine le_antisymm ?_ (diagBound_nonneg 0 s)
  simpa using diagBound_le_opNorm (0 : L2T →L[ℂ] L2T) s

@[simp]
theorem diagBound_id (s : ℤ) :
    diagBound (ContinuousLinearMap.id ℂ L2T) s = if s = 0 then 1 else 0 := by
  rw [diagBound_def]
  by_cases hs : s = 0
  · subst hs
    simp [matElem_id]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hs]
    simp [matElem_id, show ∀ j : ℤ, s + j ≠ j from fun j h ↦ hs (by omega)]

@[simp]
theorem diagBound_one (s : ℤ) :
    diagBound (1 : L2T →L[ℂ] L2T) s = if s = 0 then 1 else 0 :=
  diagBound_id s

@[simp]
theorem diagBound_neg (W : L2T →L[ℂ] L2T) (s : ℤ) : diagBound (-W) s = diagBound W s := by
  simp only [diagBound_def, matElem_neg, norm_neg]

theorem diagBound_smul (c : ℂ) (W : L2T →L[ℂ] L2T) (s : ℤ) :
    diagBound (c • W) s = ‖c‖ * diagBound W s := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul ℂ W, norm_zero, zero_mul, diagBound_zero]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    refine le_antisymm ?_ ?_
    · rw [diagBound_def]
      refine ciSup_le fun j ↦ ?_
      rw [matElem_smul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_matElem_le_diagBound W (s + j) j |>.trans_eq (by
        rw [add_sub_cancel_right])) hc_pos.le
    · have hle : diagBound W s ≤ ‖c‖⁻¹ * diagBound (c • W) s := by
        rw [diagBound_def]
        refine ciSup_le fun j ↦ ?_
        have h := norm_matElem_le_diagBound (c • W) (s + j) j
        rw [add_sub_cancel_right, matElem_smul, norm_mul] at h
        have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
      have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

theorem diagBound_add_le (W₁ W₂ : L2T →L[ℂ] L2T) (s : ℤ) :
    diagBound (W₁ + W₂) s ≤ diagBound W₁ s + diagBound W₂ s := by
  rw [diagBound_def]
  refine ciSup_le fun j ↦ ?_
  rw [matElem_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [add_sub_cancel_right] using norm_matElem_le_diagBound W₁ (s + j) j
  · simpa only [add_sub_cancel_right] using norm_matElem_le_diagBound W₂ (s + j) j

theorem diagBound_adjoint (W : L2T →L[ℂ] L2T) (s : ℤ) :
    diagBound (ContinuousLinearMap.adjoint W) s = diagBound W (-s) := by
  refine le_antisymm ?_ ?_
  · rw [diagBound_def]
    refine ciSup_le fun j ↦ ?_
    rw [matElem_adjoint, RingHomIsometric.norm_map]
    simpa only [sub_add_cancel_right] using norm_matElem_le_diagBound W j (s + j)
  · rw [diagBound_def]
    refine ciSup_le fun j ↦ ?_
    have h := norm_matElem_le_diagBound (ContinuousLinearMap.adjoint W) j (-s + j)
    rw [matElem_adjoint, RingHomIsometric.norm_map, sub_add_cancel_right, neg_neg] at h
    exact h

/-- Predicate asserting that `W : L2T →L[ℂ] L2T` is of diagonal type (`W ∈ 𝒟𝒯`), i.e. its
diagonal suprema `diagBound W` are summable over `ℤ`. -/
def IsDiagonalType (W : L2T →L[ℂ] L2T) : Prop :=
  Summable (diagBound W)

theorem isDiagonalType_def (W : L2T →L[ℂ] L2T) :
    IsDiagonalType W ↔ Summable (diagBound W) :=
  Iff.rfl

/-- Diagonal-type norm `‖W‖_{𝒟𝒯} = ∑' s : ℤ, sup_j |W_{s + j, j}|`. -/
def dtNorm (W : L2T →L[ℂ] L2T) : ℝ :=
  ∑' s : ℤ, diagBound W s

theorem dtNorm_def (W : L2T →L[ℂ] L2T) :
    dtNorm W = ∑' s : ℤ, diagBound W s := by
  rw [dtNorm]

theorem dtNorm_nonneg (W : L2T →L[ℂ] L2T) : 0 ≤ dtNorm W := by
  rw [dtNorm_def]
  exact tsum_nonneg (diagBound_nonneg W)

/-- An operator is of diagonal type if and only if its matrix admits a summable nonnegative
majorating sequence `{c_s}_{s ∈ ℤ}` with `|W_{j, k}| ≤ c_{j - k}`. -/
theorem isDiagonalType_iff_exists_majorant (W : L2T →L[ℂ] L2T) :
    IsDiagonalType W ↔
      ∃ c : ℤ → ℝ, (∀ s, 0 ≤ c s) ∧ Summable c ∧ ∀ j k, ‖matElem W j k‖ ≤ c (j - k) := by
  constructor
  · intro hW
    exact ⟨diagBound W, diagBound_nonneg W, hW, norm_matElem_le_diagBound W⟩
  · rintro ⟨c, _, hc_sum, hc_bd⟩
    exact .of_nonneg_of_le (diagBound_nonneg W) (diagBound_minimal W hc_bd) hc_sum

/-- Definition `dfn:||DT`: for any diagonal-type operator `W`, `‖W‖_{𝒟𝒯}` equals the infimum of
`∑' s, c s` over all summable nonnegative majorating sequences `{c_s}` satisfying
`|W_{j, k}| ≤ c_{j - k}`. -/
theorem dtNorm_eq_sInf {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    dtNorm W = sInf {bc : ℝ | ∃ c : ℤ → ℝ, (∀ s, 0 ≤ c s) ∧ Summable c ∧
      (∀ j k, ‖matElem W j k‖ ≤ c (j - k)) ∧ ∑' s, c s = bc} := by
  let S : Set ℝ := {bc : ℝ | ∃ c : ℤ → ℝ, (∀ s, 0 ≤ c s) ∧ Summable c ∧
    (∀ j k, ‖matElem W j k‖ ≤ c (j - k)) ∧ ∑' s, c s = bc}
  have hmem : dtNorm W ∈ S :=
    ⟨diagBound W, diagBound_nonneg W, hW, norm_matElem_le_diagBound W, (dtNorm_def W).symm⟩
  have hlb : ∀ bc ∈ S, dtNorm W ≤ bc := by
    rintro bc ⟨c, _, hc_sum, hc_bd, rfl⟩
    rw [dtNorm_def]
    exact hW.tsum_le_tsum (diagBound_minimal W hc_bd) hc_sum
  exact le_antisymm (le_csInf ⟨dtNorm W, hmem⟩ hlb) (csInf_le ⟨dtNorm W, hlb⟩ hmem)

end DiagonalBoundAndNorm

section BasicOperationsAndExamples

theorem isDiagonalType_zero : IsDiagonalType (0 : L2T →L[ℂ] L2T) := by
  rw [isDiagonalType_def]
  exact (summable_zero : Summable (fun _ : ℤ ↦ (0 : ℝ))).congr fun s ↦ (diagBound_zero s).symm

@[simp]
theorem dtNorm_zero : dtNorm (0 : L2T →L[ℂ] L2T) = 0 := by
  simp only [dtNorm_def, diagBound_zero, tsum_zero]

theorem isDiagonalType_id : IsDiagonalType (ContinuousLinearMap.id ℂ L2T) := by
  rw [isDiagonalType_def]
  refine (summable_of_ne_finset_zero (s := {0}) fun s hs ↦
    ite_eq_right_iff.2 fun h ↦ False.elim (hs (by simpa using h))).congr fun s ↦
    (diagBound_id s).symm

@[simp]
theorem dtNorm_id : dtNorm (ContinuousLinearMap.id ℂ L2T) = 1 := by
  rw [dtNorm_def]
  simp_rw [diagBound_id]
  exact tsum_ite_eq 0 1

theorem isDiagonalType_one : IsDiagonalType (1 : L2T →L[ℂ] L2T) :=
  isDiagonalType_id

@[simp]
theorem dtNorm_one : dtNorm (1 : L2T →L[ℂ] L2T) = 1 :=
  dtNorm_id

/-- **Example 4 (negation)**: `-W` is of diagonal type whenever `W` is. -/
theorem isDiagonalType_neg {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    IsDiagonalType (-W) :=
  hW.congr fun s ↦ (diagBound_neg W s).symm

@[simp]
theorem dtNorm_neg (W : L2T →L[ℂ] L2T) : dtNorm (-W) = dtNorm W := by
  simp only [dtNorm_def, diagBound_neg]

/-- **Example 4 (scalar multiplication)**: `c • W` is of diagonal type whenever `W` is. -/
theorem isDiagonalType_smul (c : ℂ) {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    IsDiagonalType (c • W) :=
  (hW.mul_left ‖c‖).congr fun s ↦ (diagBound_smul c W s).symm

@[simp]
theorem dtNorm_smul (c : ℂ) (W : L2T →L[ℂ] L2T) : dtNorm (c • W) = ‖c‖ * dtNorm W := by
  simp only [dtNorm_def, diagBound_smul, tsum_mul_left]

/-- **Example 4 (addition)**: `W₁ + W₂` is of diagonal type whenever `W₁` and `W₂` are. -/
theorem isDiagonalType_add {W₁ W₂ : L2T →L[ℂ] L2T} (h₁ : IsDiagonalType W₁)
    (h₂ : IsDiagonalType W₂) :
    IsDiagonalType (W₁ + W₂) :=
  .of_nonneg_of_le (diagBound_nonneg (W₁ + W₂)) (diagBound_add_le W₁ W₂) (h₁.add h₂)

/-- **Example 4 (subtraction)**: `W₁ - W₂` is of diagonal type whenever `W₁` and `W₂` are. -/
theorem isDiagonalType_sub {W₁ W₂ : L2T →L[ℂ] L2T} (h₁ : IsDiagonalType W₁)
    (h₂ : IsDiagonalType W₂) :
    IsDiagonalType (W₁ - W₂) := by
  rw [sub_eq_add_neg]
  exact isDiagonalType_add h₁ (isDiagonalType_neg h₂)

theorem dtNorm_add_le {W₁ W₂ : L2T →L[ℂ] L2T} (h₁ : IsDiagonalType W₁)
    (h₂ : IsDiagonalType W₂) :
    dtNorm (W₁ + W₂) ≤ dtNorm W₁ + dtNorm W₂ := by
  rw [dtNorm_def, dtNorm_def, dtNorm_def, ← h₁.tsum_add h₂]
  exact (isDiagonalType_add h₁ h₂).tsum_le_tsum (diagBound_add_le W₁ W₂) (h₁.add h₂)

theorem dtNorm_sub_le {W₁ W₂ : L2T →L[ℂ] L2T} (h₁ : IsDiagonalType W₁)
    (h₂ : IsDiagonalType W₂) :
    dtNorm (W₁ - W₂) ≤ dtNorm W₁ + dtNorm W₂ := by
  rw [sub_eq_add_neg]
  exact (dtNorm_add_le h₁ (isDiagonalType_neg h₂)).trans_eq (by rw [dtNorm_neg])

/-- **Example 4 (linear combinations)**: `c₁ • W₁ + c₂ • W₂` is of diagonal type with
`‖c₁ • W₁ + c₂ • W₂‖_{𝒟𝒯} ≤ ‖c₁‖ ‖W₁‖_{𝒟𝒯} + ‖c₂‖ ‖W₂‖_{𝒟𝒯}`. -/
theorem isDiagonalType_linearComb (c₁ c₂ : ℂ) {W₁ W₂ : L2T →L[ℂ] L2T}
    (h₁ : IsDiagonalType W₁) (h₂ : IsDiagonalType W₂) :
    IsDiagonalType (c₁ • W₁ + c₂ • W₂) :=
  isDiagonalType_add (isDiagonalType_smul c₁ h₁) (isDiagonalType_smul c₂ h₂)

theorem dtNorm_linearComb_le (c₁ c₂ : ℂ) {W₁ W₂ : L2T →L[ℂ] L2T}
    (h₁ : IsDiagonalType W₁) (h₂ : IsDiagonalType W₂) :
    dtNorm (c₁ • W₁ + c₂ • W₂) ≤ ‖c₁‖ * dtNorm W₁ + ‖c₂‖ * dtNorm W₂ :=
  (dtNorm_add_le (isDiagonalType_smul c₁ h₁) (isDiagonalType_smul c₂ h₂)).trans_eq
    (by rw [dtNorm_smul, dtNorm_smul])

/-- **Example 3 (adjoint)**: `W†` is of diagonal type whenever `W` is, with majorating sequence
`c_s^* = c_{-s}`. -/
theorem isDiagonalType_adjoint {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) :
    IsDiagonalType (ContinuousLinearMap.adjoint W) :=
  ((Equiv.neg ℤ).summable_iff.2 hW).congr fun s ↦ (diagBound_adjoint W s).symm

@[simp]
theorem dtNorm_adjoint (W : L2T →L[ℂ] L2T) :
    dtNorm (ContinuousLinearMap.adjoint W) = dtNorm W := by
  rw [dtNorm_def, dtNorm_def]
  simp_rw [diagBound_adjoint]
  exact (Equiv.neg ℤ).tsum_eq (diagBound W)

/-- **Example 1 (convolution operators)**: Fourier matrix of `Conv_λ` is diagonal with entries
`λ_k`. -/
@[simp]
theorem matElem_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) (j k : ℤ) :
    matElem (convOp (T := 2 * Real.pi) lam hlam) j k = if j = k then lam k else 0 := by
  rw [matElem_def, convOp_fourierLp, ← coe_fourierBasis (T := 2 * Real.pi),
    ← fourierBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    coe_fourierBasis, fourierBasis_repr, TauCeti.fourierCoeff_fourierLp]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

theorem diagBound_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) (s : ℤ) :
    diagBound (convOp (T := 2 * Real.pi) lam hlam) s = if s = 0 then ⨆ k : ℤ, ‖lam k‖ else 0 := by
  rw [diagBound_def]
  by_cases hs : s = 0
  · subst hs
    simp [matElem_convOp]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hs]
    simp [matElem_convOp, show ∀ j : ℤ, s + j ≠ j from fun j h ↦ hs (by omega)]

/-- **Example 1**: every bounded convolution operator `Conv_λ` is of diagonal type. -/
theorem isDiagonalType_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    IsDiagonalType (convOp (T := 2 * Real.pi) lam hlam) := by
  rw [isDiagonalType_def]
  refine (summable_of_ne_finset_zero (s := {0}) fun s hs ↦
    ite_eq_right_iff.2 fun h ↦ False.elim (hs (by simpa using h))).congr fun s ↦
    (diagBound_convOp lam hlam s).symm

/-- **Example 1**: `‖Conv_λ‖_{𝒟𝒯} = sup_k |λ_k| = ‖Conv_λ‖`. -/
theorem dtNorm_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    dtNorm (convOp (T := 2 * Real.pi) lam hlam) = ⨆ k : ℤ, ‖lam k‖ := by
  rw [dtNorm_def]
  simp_rw [diagBound_convOp]
  exact tsum_ite_eq 0 _

theorem dtNorm_convOp_eq_norm (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    dtNorm (convOp (T := 2 * Real.pi) lam hlam) = ‖convOp (T := 2 * Real.pi) lam hlam‖ := by
  rw [dtNorm_convOp, norm_convOp_eq_iSup]

/-- **Example 2 (multiplication operators)**: Fourier matrix of `M_g` is Toeplitz with entries
`(M_g)_{j, k} = g_{j - k}`. -/
@[simp]
theorem matElem_multiplicationOperator
    (g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi))) (j k : ℤ) :
    matElem (Lp.multiplicationOperator (E := ℂ) g) j k = fourierCoeff g (j - k) := by
  rw [matElem_def, Lp.multiplicationOperator_apply, ← coe_fourierBasis (T := 2 * Real.pi)]
  exact TauCeti.fourierCoeff_smul_fourierBasis g k j

@[simp]
theorem diagBound_multiplicationOperator
    (g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi))) (s : ℤ) :
    diagBound (Lp.multiplicationOperator (E := ℂ) g) s = ‖fourierCoeff g s‖ := by
  rw [diagBound_def]
  simp [matElem_multiplicationOperator]

theorem isDiagonalType_multiplicationOperator_iff
    (g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    IsDiagonalType (Lp.multiplicationOperator (E := ℂ) g) ↔
      Summable (fun s : ℤ ↦ ‖fourierCoeff g s‖) := by
  rw [isDiagonalType_def]
  exact summable_congr fun s ↦ diagBound_multiplicationOperator g s

/-- **Example 2**: a multiplication operator `M_g` with absolutely summable Fourier coefficients
is of diagonal type. -/
theorem isDiagonalType_multiplicationOperator
    {g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi))}
    (hg : Summable (fun s : ℤ ↦ ‖fourierCoeff g s‖)) :
    IsDiagonalType (Lp.multiplicationOperator (E := ℂ) g) :=
  (isDiagonalType_multiplicationOperator_iff g).2 hg

theorem dtNorm_multiplicationOperator
    (g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    dtNorm (Lp.multiplicationOperator (E := ℂ) g) = ∑' s : ℤ, ‖fourierCoeff g s‖ := by
  simp only [dtNorm_def, diagBound_multiplicationOperator]

private lemma prod_diag_aux {W₁ W₂ : L2T →L[ℂ] L2T} (h₁ : IsDiagonalType W₁)
    (h₂ : IsDiagonalType W₂) :
    IsDiagonalType (W₁ ∘L W₂) ∧ dtNorm (W₁ ∘L W₂) ≤ dtNorm W₁ * dtNorm W₂ := by
  let c₁ := diagBound W₁
  let c₂ := diagBound W₂
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun q ↦ (q.1 - q.2, q.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }
  have hprod : Summable fun p : ℤ × ℤ ↦ c₁ p.1 * c₂ p.2 :=
    Summable.mul_of_nonneg h₁ h₂ (diagBound_nonneg W₁) (diagBound_nonneg W₂)
  have hconv : Summable fun q : ℤ × ℤ ↦ c₁ (q.1 - q.2) * c₂ q.2 := by
    simpa [e, Function.comp_def] using e.symm.summable_iff.2 hprod
  have hfib : ∀ s : ℤ, Summable fun m : ℤ ↦ c₁ (s - m) * c₂ m :=
    (summable_prod_of_nonneg (fun q ↦ mul_nonneg (diagBound_nonneg W₁ _)
      (diagBound_nonneg W₂ _))).1 hconv |>.1
  have hsum_tilde : Summable fun s : ℤ ↦ ∑' m : ℤ, c₁ (s - m) * c₂ m :=
    (summable_prod_of_nonneg (fun q ↦ mul_nonneg (diagBound_nonneg W₁ _)
      (diagBound_nonneg W₂ _))).1 hconv |>.2
  have hbd : ∀ s : ℤ, diagBound (W₁ ∘L W₂) s ≤ ∑' m : ℤ, c₁ (s - m) * c₂ m := by
    intro s
    rw [diagBound_def]
    refine ciSup_le fun j ↦ ?_
    rw [matElem_comp]
    have hshift : Summable fun k : ℤ ↦ c₁ (s + j - k) * c₂ (k - j) := by
      have h := (Equiv.subRight j).summable_iff.2 (hfib s)
      refine h.congr fun k ↦ ?_
      simp [Equiv.subRight, sub_eq_add_neg, add_assoc, add_comm]
    have hnorm_sum : Summable fun k : ℤ ↦ ‖matElem W₁ (s + j) k * matElem W₂ k j‖ := by
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hshift
      rw [norm_mul]
      exact mul_le_mul (norm_matElem_le_diagBound W₁ (s + j) k)
        (norm_matElem_le_diagBound W₂ k j) (norm_nonneg _) (diagBound_nonneg W₁ _)
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    calc
      ∑' k : ℤ, ‖matElem W₁ (s + j) k * matElem W₂ k j‖
          ≤ ∑' k : ℤ, c₁ (s + j - k) * c₂ (k - j) :=
        hnorm_sum.tsum_le_tsum (fun k ↦ by
          rw [norm_mul]
          exact mul_le_mul (norm_matElem_le_diagBound W₁ (s + j) k)
            (norm_matElem_le_diagBound W₂ k j) (norm_nonneg _) (diagBound_nonneg W₁ _)) hshift
      _ = ∑' m : ℤ, c₁ (s - m) * c₂ m :=
        (tsum_congr fun k ↦ by
          simp [Equiv.subRight, sub_eq_add_neg, add_assoc, add_comm]).trans
          ((Equiv.subRight j).tsum_eq (fun m ↦ c₁ (s - m) * c₂ m))
  have hcomp : IsDiagonalType (W₁ ∘L W₂) := .of_nonneg_of_le (diagBound_nonneg _) hbd hsum_tilde
  refine ⟨hcomp, ?_⟩
  calc
    dtNorm (W₁ ∘L W₂) = ∑' s : ℤ, diagBound (W₁ ∘L W₂) s := dtNorm_def _
    _ ≤ ∑' s : ℤ, ∑' m : ℤ, c₁ (s - m) * c₂ m := hcomp.tsum_le_tsum hbd hsum_tilde
    _ = ∑' q : ℤ × ℤ, c₁ (q.1 - q.2) * c₂ q.2 := (hconv.tsum_prod' hfib).symm
    _ = ∑' p : ℤ × ℤ, c₁ p.1 * c₂ p.2 := by
      simpa [e, Function.comp_def] using (e.tsum_eq (fun q ↦ c₁ (q.1 - q.2) * c₂ q.2)).symm
    _ = (∑' s : ℤ, c₁ s) * ∑' t : ℤ, c₂ t := (h₁.tsum_mul_tsum h₂ hprod).symm
    _ = dtNorm W₁ * dtNorm W₂ := by rw [dtNorm_def, dtNorm_def]

/-- **Lemma `lem:prod_diag`**: the product `W₁ ∘L W₂` of two diagonal-type operators is of
diagonal type and satisfies `‖W₁ W₂‖_{𝒟𝒯} ≤ ‖W₁‖_{𝒟𝒯} ‖W₂‖_{𝒟𝒯}`. -/
theorem isDiagonalType_comp {W₁ W₂ : L2T →L[ℂ] L2T} (h₁ : IsDiagonalType W₁)
    (h₂ : IsDiagonalType W₂) :
    IsDiagonalType (W₁ ∘L W₂) :=
  (prod_diag_aux h₁ h₂).1

theorem dtNorm_comp_le {W₁ W₂ : L2T →L[ℂ] L2T} (h₁ : IsDiagonalType W₁)
    (h₂ : IsDiagonalType W₂) :
    dtNorm (W₁ ∘L W₂) ≤ dtNorm W₁ * dtNorm W₂ :=
  (prod_diag_aux h₁ h₂).2

/-- **Lemma `lem:normdiagtype`**: every diagonal-type operator satisfies `‖W f‖ ≤ ‖W‖_{𝒟𝒯} ‖f‖`
for all `f ∈ L²(𝕋)`. -/
theorem norm_apply_le_dtNorm {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) (f : L2T) :
    ‖W f‖ ≤ dtNorm W * ‖f‖ := by
  let c := diagBound W
  let a : ℤ → ℝ := fun j ↦ ‖fourierCoeff f j‖
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun q ↦ (q.1 - q.2, q.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }
  have hprod : Summable fun p : ℤ × ℤ ↦ c p.1 * a p.2 ^ 2 :=
    Summable.mul_of_nonneg hW (summable_sq_fourierCoeff f) (diagBound_nonneg W)
      (fun _ ↦ sq_nonneg _)
  have hconv : Summable fun q : ℤ × ℤ ↦ c (q.1 - q.2) * a q.2 ^ 2 := by
    simpa [e, Function.comp_def] using e.symm.summable_iff.2 hprod
  have hfib : ∀ k : ℤ, Summable fun j : ℤ ↦ c (k - j) * a j ^ 2 :=
    (summable_prod_of_nonneg (fun q ↦ mul_nonneg (diagBound_nonneg W _)
      (sq_nonneg _))).1 hconv |>.1
  have hsum_k : Summable fun k : ℤ ↦ ∑' j : ℤ, c (k - j) * a j ^ 2 :=
    (summable_prod_of_nonneg (fun q ↦ mul_nonneg (diagBound_nonneg W _)
      (sq_nonneg _))).1 hconv |>.2
  have hsum_conv_val : ∑' k : ℤ, ∑' j : ℤ, c (k - j) * a j ^ 2 = dtNorm W * ‖f‖ ^ 2 := by
    calc
      ∑' k : ℤ, ∑' j : ℤ, c (k - j) * a j ^ 2
          = ∑' q : ℤ × ℤ, c (q.1 - q.2) * a q.2 ^ 2 := (hconv.tsum_prod' hfib).symm
      _ = ∑' p : ℤ × ℤ, c p.1 * a p.2 ^ 2 := by
        simpa [e, Function.comp_def] using (e.tsum_eq (fun q ↦ c (q.1 - q.2) * a q.2 ^ 2)).symm
      _ = (∑' s : ℤ, c s) * ∑' j : ℤ, a j ^ 2 :=
        (hW.tsum_mul_tsum (summable_sq_fourierCoeff f) hprod).symm
      _ = dtNorm W * ‖f‖ ^ 2 := by
        rw [← dtNorm_def, ← norm_sq_eq_tsum_sq_fourierCoeff]
  have hcoeff_sq : ∀ k : ℤ,
      ‖fourierCoeff (W f) k‖ ^ 2 ≤ dtNorm W * ∑' j : ℤ, c (k - j) * a j ^ 2 := by
    intro k
    have hc_shift : Summable fun j : ℤ ↦ c (k - j) :=
      (Equiv.subLeft k).summable_iff.2 hW
    have hc_shift_tsum : ∑' j : ℤ, c (k - j) = dtNorm W := by
      simpa [Equiv.subLeft, dtNorm_def] using (Equiv.subLeft k).tsum_eq c
    have hlin_sum : Summable fun j : ℤ ↦ c (k - j) * a j := by
      refine .of_nonneg_of_le (fun j ↦ mul_nonneg (diagBound_nonneg W _) (norm_nonneg _))
        (fun j ↦ ?_) ((hc_shift.add (hfib k)).div_const 2)
      have hsq : 0 ≤ c (k - j) * (1 - a j) ^ 2 :=
        mul_nonneg (diagBound_nonneg W _) (sq_nonneg _)
      linarith
    have hmat_sum : Summable fun j : ℤ ↦ ‖matElem W k j * fourierCoeff f j‖ := by
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hlin_sum
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_matElem_le_diagBound W k j) (norm_nonneg _)
    have htsum_bd : ‖fourierCoeff (W f) k‖ ≤ ∑' j : ℤ, c (k - j) * a j := by
      rw [fourierCoeff_apply_eq_tsum_matElem]
      refine (norm_tsum_le_tsum_norm hmat_sum).trans ?_
      exact hmat_sum.tsum_le_tsum (fun j ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_matElem_le_diagBound W k j) (norm_nonneg _))
        hlin_sum
    have hfin_cs : ∀ S : Finset ℤ,
        ∑ j ∈ S, c (k - j) * a j ≤ Real.sqrt (dtNorm W * ∑' j : ℤ, c (k - j) * a j ^ 2) := by
      intro S
      have h1 := Real.sum_sqrt_mul_sqrt_le S
        (fun j ↦ diagBound_nonneg W (k - j))
        (fun j ↦ mul_nonneg (diagBound_nonneg W (k - j)) (sq_nonneg (a j)))
      have h_eq : ∑ j ∈ S, c (k - j) * a j =
          ∑ j ∈ S, Real.sqrt (c (k - j)) * Real.sqrt (c (k - j) * a j ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.sqrt_mul (diagBound_nonneg W _), Real.sqrt_sq (norm_nonneg _), ← mul_assoc,
          Real.mul_self_sqrt (diagBound_nonneg W _)]
      rw [h_eq]
      refine h1.trans ?_
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ diagBound_nonneg W _)]
      refine Real.sqrt_le_sqrt (mul_le_mul ?_ ?_
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (diagBound_nonneg W _) (sq_nonneg _))
        (dtNorm_nonneg W))
      · rw [← hc_shift_tsum]
        exact hc_shift.sum_le_tsum S fun _ _ ↦ diagBound_nonneg W _
      · exact (hfib k).sum_le_tsum S fun _ _ ↦ mul_nonneg (diagBound_nonneg W _) (sq_nonneg _)
    have htsum_sqrt :
        ∑' j : ℤ, c (k - j) * a j ≤ Real.sqrt (dtNorm W * ∑' j : ℤ, c (k - j) * a j ^ 2) :=
      Real.tsum_le_of_sum_le (fun j ↦ mul_nonneg (diagBound_nonneg W _) (norm_nonneg _)) hfin_cs
    have hnorm_sqrt := htsum_bd.trans htsum_sqrt
    calc
      ‖fourierCoeff (W f) k‖ ^ 2
          ≤ (Real.sqrt (dtNorm W * ∑' j : ℤ, c (k - j) * a j ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_sqrt 2
      _ = dtNorm W * ∑' j : ℤ, c (k - j) * a j ^ 2 :=
        Real.sq_sqrt (mul_nonneg (dtNorm_nonneg W)
          (tsum_nonneg fun j ↦ mul_nonneg (diagBound_nonneg W _) (sq_nonneg _)))
  have hsq_le : ‖W f‖ ^ 2 ≤ (dtNorm W * ‖f‖) ^ 2 := by
    rw [norm_sq_eq_tsum_sq_fourierCoeff]
    calc
      ∑' k : ℤ, ‖fourierCoeff (W f) k‖ ^ 2
          ≤ ∑' k : ℤ, dtNorm W * ∑' j : ℤ, c (k - j) * a j ^ 2 :=
        (summable_sq_fourierCoeff (W f)).tsum_le_tsum hcoeff_sq (hsum_k.mul_left _)
      _ = dtNorm W * ∑' k : ℤ, ∑' j : ℤ, c (k - j) * a j ^ 2 := tsum_mul_left
      _ = dtNorm W * (dtNorm W * ‖f‖ ^ 2) := by rw [hsum_conv_val]
      _ = (dtNorm W * ‖f‖) ^ 2 := by ring
  rw [← Real.sqrt_sq (norm_nonneg (W f)),
    ← Real.sqrt_sq (mul_nonneg (dtNorm_nonneg W) (norm_nonneg f))]
  exact Real.sqrt_le_sqrt hsq_le

/-- **Lemma `lem:normdiagtype`**: `‖W‖ ≤ ‖W‖_{𝒟𝒯}` for every operator of diagonal type. -/
theorem norm_le_dtNorm {W : L2T →L[ℂ] L2T} (hW : IsDiagonalType W) : ‖W‖ ≤ dtNorm W :=
  ContinuousLinearMap.opNorm_le_bound W (dtNorm_nonneg W) (norm_apply_le_dtNorm hW)

/-- **Example 2 (L∞ bound)**: for `g ∈ L∞(𝕋)` with summable Fourier coefficients,
`‖g‖_{L∞} ≤ ‖M_g‖_{𝒟𝒯}`. -/
theorem norm_le_dtNorm_multiplicationOperator
    {g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi))}
    (hg : Summable (fun s : ℤ ↦ ‖fourierCoeff g s‖)) :
    ‖g‖ ≤ dtNorm (Lp.multiplicationOperator (E := ℂ) g) := by
  rw [← Lp.norm_multiplicationOperator (E := ℂ) g]
  exact norm_le_dtNorm (isDiagonalType_multiplicationOperator hg)

theorem fourierCoeff_toLp_infty (g : C(AddCircle (2 * Real.pi), ℂ)) (k : ℤ) :
    fourierCoeff
        (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ g) k =
      fourierCoeff (⇑g) k := by
  rw [fourierCoeff, fourierCoeff]
  exact integral_congr_ae (Filter.EventuallyEq.mul (Filter.Eventually.of_forall (by tauto))
    (ContinuousMap.coeFn_toAEEqFun _ g))

/-- **Example 2 (continuous symbols)**: if `g ∈ C(𝕋, ℂ)` has absolutely convergent Fourier
series, then multiplication by `g` is of diagonal type with `‖g‖_∞ ≤ ‖M_g‖_{𝒟𝒯}`. -/
theorem isDiagonalType_multiplicationOperator_continuousMap
    {g : C(AddCircle (2 * Real.pi), ℂ)} (hg : Summable (fun s : ℤ ↦ ‖fourierCoeff (⇑g) s‖)) :
    IsDiagonalType (Lp.multiplicationOperator (E := ℂ)
      (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ g)) := by
  refine isDiagonalType_multiplicationOperator ?_
  simpa only [fourierCoeff_toLp_infty] using hg

theorem dtNorm_multiplicationOperator_continuousMap (g : C(AddCircle (2 * Real.pi), ℂ)) :
    dtNorm (Lp.multiplicationOperator (E := ℂ)
      (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ g)) =
      ∑' s : ℤ, ‖fourierCoeff (⇑g) s‖ := by
  simp only [dtNorm_multiplicationOperator, fourierCoeff_toLp_infty]

theorem norm_continuousMap_le_dtNorm {g : C(AddCircle (2 * Real.pi), ℂ)}
    (hg : Summable (fun s : ℤ ↦ ‖fourierCoeff (⇑g) s‖)) :
    ‖g‖ ≤ dtNorm (Lp.multiplicationOperator (E := ℂ)
      (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ g)) := by
  rw [dtNorm_multiplicationOperator_continuousMap]
  refine (ContinuousMap.norm_le g (tsum_nonneg fun _ ↦ norm_nonneg _)).2 fun x ↦ ?_
  have hsum_pt := has_pointwise_sum_fourier_series_of_summable hg.of_norm x
  have hnorm_sum : Summable fun s : ℤ ↦ ‖fourierCoeff (⇑g) s • fourier s x‖ := by
    refine hg.congr fun s ↦ ?_
    rw [norm_smul, fourier_apply, Circle.norm_coe, mul_one]
  rw [← hsum_pt.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans_eq ?_
  exact tsum_congr fun s ↦ by rw [norm_smul, fourier_apply, Circle.norm_coe, mul_one]

end BasicOperationsAndExamples

section DiagonalTypeAlgebra

/-- The unital Banach `*`-algebra `𝒟𝒯` of bounded operators on `L²(𝕋)` of diagonal type,
equipped with the norm `dtNorm`, composition multiplication, and Hilbert-space adjoint.
(Note: `cor:C*` fails as a `C*`-algebra; see `Errata.lean`.) -/
@[ext]
structure DiagonalTypeOp where
  /-- Underlying bounded linear operator on `L²(𝕋)`. -/
  toOp : L2T →L[ℂ] L2T
  /-- Diagonal summability certificate `W ∈ 𝒟𝒯`. -/
  isDiagonalType : IsDiagonalType toOp

namespace DiagonalTypeOp

theorem toOp_injective : Function.Injective DiagonalTypeOp.toOp :=
  fun _ _ h ↦ DiagonalTypeOp.ext h

theorem isDiagonalType_nsmul {W : L2T →L[ℂ] L2T} (n : ℕ) (h : IsDiagonalType W) :
    IsDiagonalType (n • W) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ n W]
  exact isDiagonalType_smul (n : ℂ) h

theorem isDiagonalType_zsmul {W : L2T →L[ℂ] L2T} (z : ℤ) (h : IsDiagonalType W) :
    IsDiagonalType (z • W) := by
  rw [← Int.cast_smul_eq_zsmul ℂ z W]
  exact isDiagonalType_smul (z : ℂ) h

theorem isDiagonalType_pow {W : L2T →L[ℂ] L2T} (h : IsDiagonalType W) :
    ∀ n : ℕ, IsDiagonalType (W ^ n)
  | 0 => by simpa only [pow_zero] using isDiagonalType_one
  | n + 1 => by
    rw [pow_succ]
    exact isDiagonalType_comp (isDiagonalType_pow h n) h

instance instZero : Zero DiagonalTypeOp := ⟨⟨0, isDiagonalType_zero⟩⟩
instance instOne : One DiagonalTypeOp := ⟨⟨1, isDiagonalType_one⟩⟩
instance instAdd : Add DiagonalTypeOp :=
  ⟨fun x y ↦ ⟨x.toOp + y.toOp, isDiagonalType_add x.isDiagonalType y.isDiagonalType⟩⟩
instance instNeg : Neg DiagonalTypeOp :=
  ⟨fun x ↦ ⟨-x.toOp, isDiagonalType_neg x.isDiagonalType⟩⟩
instance instSub : Sub DiagonalTypeOp :=
  ⟨fun x y ↦ ⟨x.toOp - y.toOp, isDiagonalType_sub x.isDiagonalType y.isDiagonalType⟩⟩
instance instMul : Mul DiagonalTypeOp :=
  ⟨fun x y ↦ ⟨x.toOp * y.toOp, isDiagonalType_comp x.isDiagonalType y.isDiagonalType⟩⟩
instance instSMulNat : SMul ℕ DiagonalTypeOp :=
  ⟨fun n x ↦ ⟨n • x.toOp, isDiagonalType_nsmul n x.isDiagonalType⟩⟩
instance instSMulInt : SMul ℤ DiagonalTypeOp :=
  ⟨fun z x ↦ ⟨z • x.toOp, isDiagonalType_zsmul z x.isDiagonalType⟩⟩
instance instSMulComplex : SMul ℂ DiagonalTypeOp :=
  ⟨fun c x ↦ ⟨c • x.toOp, isDiagonalType_smul c x.isDiagonalType⟩⟩
instance instPow : Pow DiagonalTypeOp ℕ :=
  ⟨fun x n ↦ ⟨x.toOp ^ n, isDiagonalType_pow x.isDiagonalType n⟩⟩
instance instNatCast : NatCast DiagonalTypeOp :=
  ⟨fun n ↦ ⟨n, by simpa only [nsmul_one] using isDiagonalType_nsmul n isDiagonalType_one⟩⟩
instance instIntCast : IntCast DiagonalTypeOp :=
  ⟨fun z ↦ ⟨z, by simpa only [zsmul_one] using isDiagonalType_zsmul z isDiagonalType_one⟩⟩
instance instStar : Star DiagonalTypeOp :=
  ⟨fun x ↦ ⟨ContinuousLinearMap.adjoint x.toOp, isDiagonalType_adjoint x.isDiagonalType⟩⟩
instance instNorm : Norm DiagonalTypeOp := ⟨fun x ↦ dtNorm x.toOp⟩

@[simp] theorem toOp_zero : (0 : DiagonalTypeOp).toOp = 0 := rfl
@[simp] theorem toOp_one : (1 : DiagonalTypeOp).toOp = 1 := rfl
@[simp] theorem toOp_add (x y : DiagonalTypeOp) : (x + y).toOp = x.toOp + y.toOp := rfl
@[simp] theorem toOp_neg (x : DiagonalTypeOp) : (-x).toOp = -x.toOp := rfl
@[simp] theorem toOp_sub (x y : DiagonalTypeOp) : (x - y).toOp = x.toOp - y.toOp := rfl
@[simp] theorem toOp_mul (x y : DiagonalTypeOp) : (x * y).toOp = x.toOp * y.toOp := rfl
@[simp] theorem toOp_smul (c : ℂ) (x : DiagonalTypeOp) : (c • x).toOp = c • x.toOp := rfl
@[simp] theorem toOp_pow (x : DiagonalTypeOp) (n : ℕ) : (x ^ n).toOp = x.toOp ^ n := rfl
@[simp] theorem toOp_star (x : DiagonalTypeOp) :
    (star x).toOp = ContinuousLinearMap.adjoint x.toOp := rfl
@[simp] theorem norm_eq_dtNorm (x : DiagonalTypeOp) : ‖x‖ = dtNorm x.toOp := rfl

instance instRing : Ring DiagonalTypeOp := fast_instance%
  Function.Injective.ring DiagonalTypeOp.toOp toOp_injective
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

instance instAlgebra : Algebra ℂ DiagonalTypeOp where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : DiagonalTypeOp)
      map_one' := toOp_injective (by simp)
      map_mul' := fun a b ↦ toOp_injective (ContinuousLinearMap.ext fun f ↦ by
        simpa [mul_smul] using smul_comm a b f)
      map_zero' := toOp_injective (ContinuousLinearMap.ext fun f ↦ by simp)
      map_add' := fun a b ↦ toOp_injective (ContinuousLinearMap.ext fun f ↦ by
        simp [add_smul]) }
  commutes' c x := toOp_injective (ContinuousLinearMap.ext fun f ↦ by simp)
  smul_def' c x := toOp_injective (ContinuousLinearMap.ext fun f ↦ by simp)

theorem norm_eq_zero_iff (x : DiagonalTypeOp) : ‖x‖ = 0 ↔ x = 0 := by
  constructor
  · intro hx
    apply toOp_injective
    rw [toOp_zero, ← ContinuousLinearMap.opNorm_zero_iff]
    exact le_antisymm ((norm_le_dtNorm x.isDiagonalType).trans_eq hx) (norm_nonneg _)
  · rintro rfl; exact dtNorm_zero

instance instNormedAddCommGroup : NormedAddCommGroup DiagonalTypeOp :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun x ↦ dtNorm_nonneg x.toOp
      norm_eq_zero_iff := norm_eq_zero_iff
      norm_smul := fun c x ↦ dtNorm_smul c x.toOp
      norm_triangle := fun x y ↦ dtNorm_add_le x.isDiagonalType y.isDiagonalType }

instance instNormedRing : NormedRing DiagonalTypeOp where
  __ := instNormedAddCommGroup
  __ := instRing
  dist_eq := instNormedAddCommGroup.dist_eq
  norm_mul_le x y := dtNorm_comp_le x.isDiagonalType y.isDiagonalType

instance instNormedAlgebra : NormedAlgebra ℂ DiagonalTypeOp where
  norm_smul_le c x := (dtNorm_smul c x.toOp).le

@[simp]
theorem toOp_algebraMap (c : ℂ) :
    (algebraMap ℂ DiagonalTypeOp c).toOp = algebraMap ℂ (L2T →L[ℂ] L2T) c := by
  change (c • (1 : DiagonalTypeOp)).toOp = _
  simp [Algebra.algebraMap_eq_smul_one]

instance instNormOneClass : NormOneClass DiagonalTypeOp where
  norm_one := dtNorm_one

instance instStarRing : StarRing DiagonalTypeOp where
  star_involutive x := toOp_injective (ContinuousLinearMap.adjoint_adjoint x.toOp)
  star_mul x y := toOp_injective (ContinuousLinearMap.adjoint_comp x.toOp y.toOp)
  star_add x y := toOp_injective (map_add ContinuousLinearMap.adjoint x.toOp y.toOp)

instance instStarModule : StarModule ℂ DiagonalTypeOp where
  star_smul c x := toOp_injective (ContinuousLinearMap.adjoint.map_smulₛₗ c x.toOp)

instance instNormedStarGroup : NormedStarGroup DiagonalTypeOp where
  norm_star_le x := (dtNorm_adjoint x.toOp).le

theorem opNorm_toOp_le (x : DiagonalTypeOp) : ‖x.toOp‖ ≤ ‖x‖ :=
  norm_le_dtNorm x.isDiagonalType

/-- **Lemma `lem:DTclosed`**: `DiagonalTypeOp` is complete under `‖·‖_{𝒟𝒯}`. -/
instance instCompleteSpace : CompleteSpace DiagonalTypeOp := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_op : CauchySeq (fun n ↦ (u n).toOp) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc
      dist (u m).toOp (u n).toOp = ‖(u m - u n).toOp‖ := dist_eq_norm _ _
      _ ≤ ‖u m - u n‖ := opNorm_toOp_le (u m - u n)
      _ = dist (u m) (u n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  obtain ⟨W, hW_tend⟩ := cauchySeq_tendsto_of_complete hu_op
  have hmat_tend : ∀ (j k : ℤ) (n₀ : ℕ),
      Tendsto (fun m ↦ ‖matElem ((u n₀).toOp - (u m).toOp) j k‖) atTop
        (𝓝 ‖matElem ((u n₀).toOp - W) j k‖) := by
    intro j k n₀
    rw [Metric.tendsto_atTop] at hW_tend ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hW_tend ε hε
    refine ⟨M, fun m hm ↦ ?_⟩
    calc
      dist ‖matElem ((u n₀).toOp - (u m).toOp) j k‖ ‖matElem ((u n₀).toOp - W) j k‖
          ≤ ‖matElem ((u n₀).toOp - (u m).toOp) j k - matElem ((u n₀).toOp - W) j k‖ := by
        rw [Real.dist_eq]
        exact abs_norm_sub_norm_le _ _
      _ = ‖matElem (W - (u m).toOp) j k‖ := by
        congr 1; simp only [matElem_sub]; ring
      _ ≤ ‖W - (u m).toOp‖ := norm_matElem_le _ j k
      _ = dist (u m).toOp W := by rw [dist_comm, dist_eq_norm]
      _ < ε := hM m hm
  have htail : ∀ {ε : ℝ}, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, IsDiagonalType ((u n).toOp - W) ∧ dtNorm ((u n).toOp - W) ≤ ε / 2 := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hfin : ∀ S : Finset ℤ, ∑ s ∈ S, diagBound ((u n).toOp - W) s ≤ ε / 2 := by
      intro S
      by_cases hS : S.Nonempty
      · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
        have hδ_pos : 0 < δ / ((S.card : ℝ) + 1) := by positivity
        have hj_ex : ∀ s : ℤ, ∃ j : ℤ,
            diagBound ((u n).toOp - W) s - δ / ((S.card : ℝ) + 1) <
              ‖matElem ((u n).toOp - W) (s + j) j‖ := by
          intro s
          refine exists_lt_of_lt_ciSup
            (f := fun j : ℤ ↦ ‖matElem ((u n).toOp - W) (s + j) j‖) ?_
          rw [← diagBound_def]
          linarith
        choose j hj using hj_ex
        have hsum_m : ∀ m ≥ N,
            ∑ s ∈ S, ‖matElem ((u n).toOp - (u m).toOp) (s + j s) (j s)‖ ≤ ε / 2 := by
          intro m hm
          calc
            ∑ s ∈ S, ‖matElem ((u n).toOp - (u m).toOp) (s + j s) (j s)‖
                ≤ ∑ s ∈ S, diagBound ((u n).toOp - (u m).toOp) s := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              have h := norm_matElem_le_diagBound ((u n).toOp - (u m).toOp) (s + j s) (j s)
              rwa [add_sub_cancel_right] at h
            _ ≤ dtNorm ((u n).toOp - (u m).toOp) :=
              (u n - u m).isDiagonalType.sum_le_tsum S fun _ _ ↦ diagBound_nonneg _ _
            _ = dist (u n) (u m) := (dist_eq_norm (u n) (u m)).symm
            _ ≤ ε / 2 := (hN n hn m hm).le
        have htend_sum :
            Tendsto (fun m ↦ ∑ s ∈ S, ‖matElem ((u n).toOp - (u m).toOp) (s + j s) (j s)‖)
              atTop (𝓝 (∑ s ∈ S, ‖matElem ((u n).toOp - W) (s + j s) (j s)‖)) :=
          tendsto_finsetSum S fun s _ ↦ hmat_tend (s + j s) (j s) n
        have hlim_le : ∑ s ∈ S, ‖matElem ((u n).toOp - W) (s + j s) (j s)‖ ≤ ε / 2 :=
          le_of_tendsto htend_sum (eventually_atTop.2 ⟨N, hsum_m⟩)
        calc
          ∑ s ∈ S, diagBound ((u n).toOp - W) s
              < ∑ s ∈ S, (‖matElem ((u n).toOp - W) (s + j s) (j s)‖ +
                  δ / ((S.card : ℝ) + 1)) :=
            Finset.sum_lt_sum_of_nonempty hS fun s _ ↦ sub_lt_iff_lt_add.1 (hj s)
          _ = (∑ s ∈ S, ‖matElem ((u n).toOp - W) (s + j s) (j s)‖) +
                (S.card : ℝ) * (δ / ((S.card : ℝ) + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ε / 2 + δ := by
            refine add_le_add hlim_le ?_
            have hcard_le : (S.card : ℝ) / ((S.card : ℝ) + 1) ≤ 1 :=
              div_le_one_of_le₀ (by linarith) (by positivity)
            rw [← mul_div_assoc, mul_comm (S.card : ℝ) δ, mul_div_assoc]
            exact mul_le_of_le_one_right hδ.le hcard_le
      · rw [Finset.not_nonempty_iff_eq_empty.1 hS, Finset.sum_empty]
        positivity
    exact ⟨summable_of_sum_le (diagBound_nonneg _) hfin,
      Real.tsum_le_of_sum_le (diagBound_nonneg _) hfin⟩
  obtain ⟨N₀, hN₀⟩ := htail zero_lt_one
  obtain ⟨hNW, _⟩ := hN₀ N₀ le_rfl
  have hW : IsDiagonalType W := by
    have hEq : W = (u N₀).toOp - ((u N₀).toOp - W) := by abel
    rw [hEq]
    exact isDiagonalType_sub (u N₀).isDiagonalType hNW
  refine ⟨⟨W, hW⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail hε
  refine ⟨N, fun n hn ↦ ?_⟩
  calc
    dist (u n) ⟨W, hW⟩ = dtNorm ((u n).toOp - W) := dist_eq_norm _ _
    _ ≤ ε / 2 := (hN n hn).2
    _ < ε := half_lt_self hε

end DiagonalTypeOp

end DiagonalTypeAlgebra

end Papers.arxiv_2112_15073
