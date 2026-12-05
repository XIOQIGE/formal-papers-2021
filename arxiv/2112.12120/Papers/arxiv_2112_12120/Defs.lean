module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, "On the prescribed-time
   attractivity and frozen-time eigenvalues of linear time-varying systems", arXiv:2112.12120
   (v1), https://arxiv.org/abs/2112.12120, DOI:
   https://doi.org/10.1016/j.automatica.2022.110173. Original paper copyright (c) 2021 Amir
   Shakouri, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Core Definitions, Spectral Bridges, and Fundamental Matrix Helpers

This module establishes the core definitions of Section 2 of Amir Shakouri,
*"On the prescribed-time attractivity and frozen-time eigenvalues of linear time-varying systems"*
(`arXiv:2112.12120v1`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.arxiv_2112_12120`:

1. **Spectral real-part extrema on canonical `Matrix.spectralAbscissa`**:
   reuses `Matrix.spectralAbscissa` (`\lambda_{\max}`) directly and defines
   `minEigenvalueRe M = -(-M).spectralAbscissa` (`\lambda_{\min}`), bridging both to
   `Matrix.IsHermitian.maxEigenvalue` and `Matrix.IsHermitian.minEigenvalue` for real symmetric
   matrices.
2. **Matrix `p`-logarithmic norm limits and bounds** (`\eqref{eq:note-1}`):
   right-hand difference-quotient characterizations (`tendsto_lpLogNorm_nhdsGT`,
   `tendsto_lpLogNorm_neg_nhdsGT`), diagonal and entry bounds (`apply_le_lpLogNorm`,
   `neg_apply_le_lpLogNorm_neg`, `abs_apply_le_norm_toLpCLM`), and the symmetric Euclidean identity
   `lpLogNorm_two_eq_spectralAbscissa_of_isSymm`.
3. **Linear time-varying systems, prescribed-time attractivity, singularity, and Lyapunov
   derivative** (`\eqref{eq:1}`, , `\eqref{eq:def:1-1}`):
   `IsLTVSolutionOn`, `IsPTAAt`, `IsPrescribedTimeAttractive`, `isPTAAt_iff_tendsto_lp_norm`,
   `HasEntryAbsLimitsAt`, `IsSingularAt`, `IsNonsingularAt`, `lyapunovDeriv`, and
   `isSymm_lyapunovDeriv`.
4. **Fundamental matrix existence helpers**:
   `fundamental_and_inverse_on_Icc` and `fundamental_and_inverse_on_Ico`.

## Main declarations

* `Papers.arxiv_2112_12120.minEigenvalueRe`, `Papers.arxiv_2112_12120.minEigenvalueRe_def`,
  `Papers.arxiv_2112_12120.le_spectralAbscissa_of_aeval_charpoly_eq_zero`,
  `Papers.arxiv_2112_12120.minEigenvalueRe_le_of_aeval_charpoly_eq_zero`,
  `Papers.arxiv_2112_12120.exists_aeval_charpoly_eq_zero_minEigenvalueRe`,
  `Papers.arxiv_2112_12120.minEigenvalueRe_le_spectralAbscissa`,
  `Papers.arxiv_2112_12120.spectralAbscissa_eq_maxEigenvalue_of_isHermitian`,
  `Papers.arxiv_2112_12120.minEigenvalueRe_eq_minEigenvalue_of_isHermitian`.
* `Papers.arxiv_2112_12120.tendsto_lpLogNorm_nhdsGT`,
  `Papers.arxiv_2112_12120.tendsto_lpLogNorm_neg_nhdsGT`,
  `Papers.arxiv_2112_12120.apply_le_lpLogNorm`,
  `Papers.arxiv_2112_12120.neg_apply_le_lpLogNorm_neg`,
  `Papers.arxiv_2112_12120.abs_apply_le_norm_toLpCLM`,
  `Papers.arxiv_2112_12120.lpLogNorm_two_eq_spectralAbscissa_of_isSymm`.
* `Papers.arxiv_2112_12120.IsLTVSolutionOn`, `Papers.arxiv_2112_12120.IsPTAAt`,
  `Papers.arxiv_2112_12120.IsPrescribedTimeAttractive`,
  `Papers.arxiv_2112_12120.isPTAAt_iff_tendsto_lp_norm`,
  `Papers.arxiv_2112_12120.HasEntryAbsLimitsAt`, `Papers.arxiv_2112_12120.IsSingularAt`,
  `Papers.arxiv_2112_12120.IsNonsingularAt`, `Papers.arxiv_2112_12120.lyapunovDeriv`,
  `Papers.arxiv_2112_12120.isSymm_lyapunovDeriv`.
* `Papers.arxiv_2112_12120.fundamental_and_inverse_on_Icc`,
  `Papers.arxiv_2112_12120.fundamental_and_inverse_on_Ico`.

## Source correspondence

* Source paper: `arXiv:2112.12120v1`, `root.tex`.
* Section 2.1 (Notations, `\eqref{eq:note-1}`): `minEigenvalueRe`,
  `tendsto_lpLogNorm_nhdsGT`, `tendsto_lpLogNorm_neg_nhdsGT`, `apply_le_lpLogNorm`,
  `neg_apply_le_lpLogNorm_neg`, `abs_apply_le_norm_toLpCLM`,
  `lpLogNorm_two_eq_spectralAbscissa_of_isSymm`.
* Section 2.2 (Problem Formulation, `\eqref{eq:1}`, ,
  `\eqref{eq:def:1-1}`): `IsLTVSolutionOn`, `IsPTAAt`, `IsPrescribedTimeAttractive`,
  `isPTAAt_iff_tendsto_lp_norm`, `HasEntryAbsLimitsAt`, `IsSingularAt`, `IsNonsingularAt`.
-/

public section

namespace Papers.arxiv_2112_12120

open Filter Function MeasureTheory Polynomial Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal Topology

/-! ### Section 2.1: Spectral Real-Part Extrema on `Matrix.spectralAbscissa` -/

section SpectralBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The minimum real part of the complex eigenvalues of a real square matrix `M : Matrix ι ι ℝ`,
defined via the canonical spectral abscissa `Matrix.spectralAbscissa` as `-(-M).spectralAbscissa`
(defaulting to `0` when `ι` is empty). -/
noncomputable def minEigenvalueRe (M : Matrix ι ι ℝ) : ℝ :=
  -(-M).spectralAbscissa

/-- Definitional unfolding of `minEigenvalueRe`. -/
theorem minEigenvalueRe_def (M : Matrix ι ι ℝ) :
    minEigenvalueRe M = -(-M).spectralAbscissa := by rfl

/-- `minEigenvalueRe (-M)` equals `-M.spectralAbscissa`. -/
@[simp, grind =]
theorem minEigenvalueRe_neg (M : Matrix ι ι ℝ) :
    minEigenvalueRe (-M) = -M.spectralAbscissa := by
  simp [minEigenvalueRe_def]

/-- `(-M).spectralAbscissa` equals `-minEigenvalueRe M`. -/
theorem spectralAbscissa_neg_eq_neg_minEigenvalueRe (M : Matrix ι ι ℝ) :
    (-M).spectralAbscissa = -minEigenvalueRe M := by
  simp [minEigenvalueRe_def]

/-- Every complex root `z` of `M.charpoly` has real part at most `M.spectralAbscissa`. -/
theorem le_spectralAbscissa_of_aeval_charpoly_eq_zero {M : Matrix ι ι ℝ} {z : ℂ}
    (hz : aeval z M.charpoly = 0) : z.re ≤ M.spectralAbscissa :=
  Matrix.re_le_spectralAbscissa ((Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero M z).mpr hz)

private lemma mem_spectrum_neg_toComplex_iff {M : Matrix ι ι ℝ} {z : ℂ} :
    z ∈ spectrum ℂ (-M).toComplex ↔ -z ∈ spectrum ℂ M.toComplex := by
  rw [Matrix.toComplex_neg, spectrum.mem_iff, spectrum.mem_iff]
  have heq : algebraMap ℂ (Matrix ι ι ℂ) z - -M.toComplex =
      -(algebraMap ℂ (Matrix ι ι ℂ) (-z) - M.toComplex) := by
    rw [map_neg]
    abel
  rw [heq, IsUnit.neg_iff]

/-- Every complex root `z` of `M.charpoly` has real part at least `minEigenvalueRe M`. -/
theorem minEigenvalueRe_le_of_aeval_charpoly_eq_zero {M : Matrix ι ι ℝ} {z : ℂ}
    (hz : aeval z M.charpoly = 0) : minEigenvalueRe M ≤ z.re := by
  have hz_mem : z ∈ spectrum ℂ M.toComplex :=
    (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero M z).mpr hz
  have hneg_mem : -z ∈ spectrum ℂ (-M).toComplex := by
    rwa [mem_spectrum_neg_toComplex_iff, neg_neg]
  have hle : (-z).re ≤ (-M).spectralAbscissa := Matrix.re_le_spectralAbscissa hneg_mem
  rw [Complex.neg_re] at hle
  rw [minEigenvalueRe_def]
  linarith

/-- On a nonempty finite index type, `minEigenvalueRe M` is attained as the real part of a complex
root of `M.charpoly`. -/
theorem exists_aeval_charpoly_eq_zero_minEigenvalueRe [Nonempty ι] (M : Matrix ι ι ℝ) :
    ∃ z : ℂ, aeval z M.charpoly = 0 ∧ z.re = minEigenvalueRe M := by
  obtain ⟨w, hw_mem, hw_re⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa (-M)
  refine ⟨-w, (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero M (-w)).mp
    (mem_spectrum_neg_toComplex_iff.mp hw_mem), ?_⟩
  rw [Complex.neg_re, hw_re, minEigenvalueRe_def]

/-- On a nonempty finite index type, `minEigenvalueRe M ≤ M.spectralAbscissa`. -/
theorem minEigenvalueRe_le_spectralAbscissa [Nonempty ι] (M : Matrix ι ι ℝ) :
    minEigenvalueRe M ≤ M.spectralAbscissa := by
  obtain ⟨z, hz, hre⟩ := exists_aeval_charpoly_eq_zero_minEigenvalueRe M
  exact hre ▸ le_spectralAbscissa_of_aeval_charpoly_eq_zero hz

private lemma aeval_charpoly_eq_zero_iff_exists_eigenvector {M : Matrix ι ι ℝ} {z : ℂ} :
    aeval z M.charpoly = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
  have haeval : aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

private lemma isHermitian_bounds_of_aeval_charpoly_eq_zero [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {z : ℂ} (hz : aeval z M.charpoly = 0) :
    hM.minEigenvalue ≤ z.re ∧ z.re ≤ hM.maxEigenvalue := by
  obtain ⟨w, hw, hMw⟩ := aeval_charpoly_eq_zero_iff_exists_eigenvector.mp hz
  set u : ι → ℝ := fun i ↦ (w i).re
  set v : ι → ℝ := fun i ↦ (w i).im
  have hMu : M *ᵥ u = z.re • u - z.im • v := by
    ext i
    have hre := congrArg Complex.re (congrFun hMw i)
    simp only [u, v, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Pi.sub_apply] at hre ⊢
    exact hre
  have hMv : M *ᵥ v = z.im • u + z.re • v := by
    ext i
    have him := congrArg Complex.im (congrFun hMw i)
    simp only [u, v, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Pi.add_apply] at him ⊢
    linarith
  have hquad : u ⬝ᵥ M *ᵥ u + v ⬝ᵥ M *ᵥ v = z.re * (u ⬝ᵥ u + v ⬝ᵥ v) := by
    rw [hMu, hMv, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm v u]
    ring
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  have hi₀_pos : 0 < u i₀ * u i₀ + v i₀ * v i₀ := by
    have hne : u i₀ ≠ 0 ∨ v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hi₀ (Complex.ext h.1 h.2)
    rcases hne with hu0 | hv0
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hu0) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hv0)
  have hsum_pos : 0 < u ⬝ᵥ u + v ⬝ᵥ v := by
    have hu_le : u i₀ * u i₀ ≤ u ⬝ᵥ u :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i₀)
    have hv_le : v i₀ * v i₀ ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i₀)
    linarith
  have hmin_u := hM.minEigenvalue_mul_dotProduct_le u
  have hmin_v := hM.minEigenvalue_mul_dotProduct_le v
  have hmax_u := hM.dotProduct_le_maxEigenvalue_mul u
  have hmax_v := hM.dotProduct_le_maxEigenvalue_mul v
  exact ⟨le_of_mul_le_mul_right (by linarith) hsum_pos,
    le_of_mul_le_mul_right (by linarith) hsum_pos⟩

private lemma isHermitian_aeval_charpoly_eigenvalues {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (i : ι) : aeval (hM.eigenvalues i : ℂ) M.charpoly = 0 := by
  rw [aeval_charpoly_eq_zero_iff_exists_eigenvector]
  let u : ι → ℝ := (hM.eigenvectorBasis i).ofLp
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 := hM.eigenvectorBasis.norm_eq_one i
    rw [show hM.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨fun j ↦ (u j : ℂ), ?_, ?_⟩
  · intro h0
    apply hu_ne
    ext j
    exact Complex.ofReal_eq_zero.mp (congrFun h0 j)
  · have hv := hM.mulVec_eigenvectorBasis i
    ext j
    have hvj := congrArg (algebraMap ℝ ℂ) (congrFun hv j)
    simpa only [u, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul] using hvj

/-- For a real symmetric (Hermitian) matrix `M` on a nonempty finite index type,
`M.spectralAbscissa` coincides with `hM.maxEigenvalue`. -/
theorem spectralAbscissa_eq_maxEigenvalue_of_isHermitian [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : M.spectralAbscissa = hM.maxEigenvalue := by
  obtain ⟨z, hz_mem, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa M
  have hz : aeval z M.charpoly = 0 :=
    (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero M z).mp hz_mem
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  have h1 : M.spectralAbscissa ≤ hM.maxEigenvalue :=
    hre ▸ (isHermitian_bounds_of_aeval_charpoly_eq_zero hM hz).2
  have h2 : hM.maxEigenvalue ≤ M.spectralAbscissa := by
    have hroot := isHermitian_aeval_charpoly_eigenvalues hM i
    rw [hi] at hroot
    simpa only [Complex.ofReal_re] using le_spectralAbscissa_of_aeval_charpoly_eq_zero hroot
  exact le_antisymm h1 h2

/-- For a real symmetric (Hermitian) matrix `M` on a nonempty finite index type,
`minEigenvalueRe M` coincides with `hM.minEigenvalue`. -/
theorem minEigenvalueRe_eq_minEigenvalue_of_isHermitian [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : minEigenvalueRe M = hM.minEigenvalue := by
  rw [minEigenvalueRe_def, spectralAbscissa_eq_maxEigenvalue_of_isHermitian hM.neg,
    hM.maxEigenvalue_neg, neg_neg]

end SpectralBridges

/-! ### Section 2.1: Matrix Logarithmic Norm Limits and Entry Bounds -/

section LpLogNormBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Right-hand difference-quotient limit characterization of the matrix `p`-logarithmic norm
`(‖1 + h • toLpCLM p M‖ - 1) / h → lpLogNorm p M` as `h → 0⁺` on a nonempty finite index type. -/
theorem tendsto_lpLogNorm_nhdsGT [Nonempty ι] (M : Matrix ι ι ℝ) :
    Tendsto
      (fun h : ℝ ↦
        (‖(1 : WithLp p (ι → ℝ) →L[ℝ] WithLp p (ι → ℝ)) + h • Matrix.toLpCLM p M‖ - 1) / h)
      (𝓝[>] 0) (𝓝 (Matrix.lpLogNorm p M)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (WithLp p (ι → ℝ)) := ⟨0, WithLp.toLp p (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : WithLp p (ι → ℝ) ↦ x.ofLp i₀) h)⟩
  rw [Matrix.lpLogNorm_def]
  exact ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT (Matrix.toLpCLM p M)

/-- Right-hand difference-quotient limit `(‖1 - h • toLpCLM p M‖ - 1) / h → lpLogNorm p (-M)` as
`h → 0⁺`, corresponding to the negated argument `1 - h • M` printed in `\eqref{eq:note-1}`. -/
theorem tendsto_lpLogNorm_neg_nhdsGT [Nonempty ι] (M : Matrix ι ι ℝ) :
    Tendsto
      (fun h : ℝ ↦
        (‖(1 : WithLp p (ι → ℝ) →L[ℝ] WithLp p (ι → ℝ)) - h • Matrix.toLpCLM p M‖ - 1) / h)
      (𝓝[>] 0) (𝓝 (Matrix.lpLogNorm p (-M))) := by
  have heq :
      (fun h : ℝ ↦
        (‖(1 : WithLp p (ι → ℝ) →L[ℝ] WithLp p (ι → ℝ)) - h • Matrix.toLpCLM p M‖ - 1) / h) =
      fun h : ℝ ↦
        (‖(1 : WithLp p (ι → ℝ) →L[ℝ] WithLp p (ι → ℝ)) + h • Matrix.toLpCLM p (-M)‖ - 1) / h := by
    ext h
    rw [Matrix.toLpCLM_neg, smul_neg, ← sub_eq_add_neg]
  rw [heq]
  exact tendsto_lpLogNorm_nhdsGT p (-M)

/-- Every diagonal entry `M i i` of a real square matrix `M` is bounded above by its matrix
`p`-logarithmic norm `Matrix.lpLogNorm p M`. -/
theorem apply_le_lpLogNorm (M : Matrix ι ι ℝ) (i : ι) :
    M i i ≤ Matrix.lpLogNorm p M := by
  have : Nonempty ι := ⟨i⟩
  let e : WithLp p (ι → ℝ) := PiLp.single p i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_lpLogNorm_nhdsGT p M) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  let L : WithLp p (ι → ℝ) →L[ℝ] WithLp p (ι → ℝ) :=
    (1 : WithLp p (ι → ℝ) →L[ℝ] WithLp p (ι → ℝ)) + h • Matrix.toLpCLM p M
  have hLe_i : (L e).ofLp i = 1 + h * M i i := by
    simp [L, e, Matrix.toLpCLM_apply]
  have h1 : 1 + h * M i i ≤ ‖L‖ := by
    calc
      1 + h * M i i ≤ |1 + h * M i i| := le_abs_self _
      _ = ‖(L e).ofLp i‖ := by rw [hLe_i, Real.norm_eq_abs]
      _ ≤ ‖L e‖ := PiLp.norm_apply_le (L e) i
      _ ≤ ‖L‖ * ‖e‖ := L.le_opNorm e
      _ = ‖L‖ := by rw [he_norm, mul_one]
  rw [le_div_iff₀ hh]
  linarith

/-- For every diagonal index `i : ι`, `-M i i ≤ Matrix.lpLogNorm p (-M)`. -/
theorem neg_apply_le_lpLogNorm_neg (M : Matrix ι ι ℝ) (i : ι) :
    -M i i ≤ Matrix.lpLogNorm p (-M) := by
  simpa only [Matrix.neg_apply] using apply_le_lpLogNorm p (-M) i

/-- Every entry `|M i j|` of a real square matrix `M` is bounded above by the induced `ℓ^p`
operator norm `‖Matrix.toLpCLM p M‖`. -/
theorem abs_apply_le_norm_toLpCLM (M : Matrix ι ι ℝ) (i j : ι) :
    |M i j| ≤ ‖Matrix.toLpCLM p M‖ := by
  let e : WithLp p (ι → ℝ) := PiLp.single p j (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hMe_i : (Matrix.toLpCLM p M e).ofLp i = M i j := by
    simp [e, Matrix.toLpCLM_apply]
  calc
    |M i j| = ‖(Matrix.toLpCLM p M e).ofLp i‖ := by rw [hMe_i, Real.norm_eq_abs]
    _ ≤ ‖Matrix.toLpCLM p M e‖ := PiLp.norm_apply_le (Matrix.toLpCLM p M e) i
    _ ≤ ‖Matrix.toLpCLM p M‖ * ‖e‖ := (Matrix.toLpCLM p M).le_opNorm e
    _ = ‖Matrix.toLpCLM p M‖ := by rw [he_norm, mul_one]

/-- For a symmetric real square matrix `M` (`M.IsSymm`) on a nonempty finite index type, the
Euclidean logarithmic norm `Matrix.lpLogNorm 2 M` equals `M.spectralAbscissa`. -/
theorem lpLogNorm_two_eq_spectralAbscissa_of_isSymm [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) : Matrix.lpLogNorm 2 M = M.spectralAbscissa := by
  have hMH : M.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) := ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i₀) h)⟩
  rw [spectralAbscissa_eq_maxEigenvalue_of_isHermitian hMH, Matrix.lpLogNorm_def,
    ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
  have hinner : ∀ x : EuclideanSpace ℝ ι, ⟪x, Matrix.toLpCLM 2 M x⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ x.ofLp :=
    fun x ↦ by simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpCLM_apply, dotProduct_comm]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ ι, x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  obtain ⟨j, hj⟩ := hMH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : EuclideanSpace ℝ ι := hMH.eigenvectorBasis j
  have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
    mem_sphere_zero_iff_norm.mpr (hMH.eigenvectorBasis.norm_eq_one j)
  have hu_val : ⟪u, Matrix.toLpCLM 2 M u⟫_ℝ = hMH.maxEigenvalue := by
    rw [hinner u, hMH.mulVec_eigenvectorBasis j, hj, dotProduct_smul, smul_eq_mul, hnorm_sq u,
      hMH.eigenvectorBasis.norm_eq_one j, one_pow, mul_one]
  have h_upper : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪x, Matrix.toLpCLM 2 M x⟫_ℝ ≤ hMH.maxEigenvalue := fun x hx ↦ by
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    rw [hinner x]
    have hle := hMH.dotProduct_le_maxEigenvalue_mul x.ofLp
    rwa [hnorm_sq x, hx1, one_pow, mul_one] at hle
  have hbdd : BddAbove ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, Matrix.toLpCLM 2 M x⟫_ℝ) ''
      Metric.sphere 0 1) :=
    ⟨hMH.maxEigenvalue, by rintro _ ⟨x, hx, rfl⟩; exact h_upper x hx⟩
  refine le_antisymm (csSup_le ⟨_, u, hu_mem, rfl⟩ ?_) (le_csSup hbdd ⟨u, hu_mem, hu_val⟩)
  rintro _ ⟨x, hx, rfl⟩
  exact h_upper x hx

end LpLogNormBounds

/-! ### Section 2.2: LTV Solutions, Prescribed-Time Attractivity, Singularity & Lyapunov Op -/

section LTVDefinitions

variable {ι : Type*} [Fintype ι]

/-- A state trajectory `x : ℝ → ι → ℝ` is a classical solution of the linear time-varying system
`x'(t) = A(t, τ) *ᵥ x(t)` on `[0, τ)` (`\eqref{eq:1}`). -/
def IsLTVSolutionOn (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t ∈ Ico 0 τ, HasDerivWithinAt x (A t τ *ᵥ x t) (Ico 0 τ) t

/-- Definitional unfolding of `IsLTVSolutionOn`. -/
theorem isLTVSolutionOn_def (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) (x : ℝ → ι → ℝ) :
    IsLTVSolutionOn A τ x =
      (∀ t ∈ Ico 0 τ, HasDerivWithinAt x (A t τ *ᵥ x t) (Ico 0 τ) t) := by rfl

/-- Characterization of `IsLTVSolutionOn`. -/
@[simp, grind =]
theorem isLTVSolutionOn_iff {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ} {x : ℝ → ι → ℝ} :
    IsLTVSolutionOn A τ x ↔
      ∀ t ∈ Ico 0 τ, HasDerivWithinAt x (A t τ *ᵥ x t) (Ico 0 τ) t := by rfl

/-- A linear time-varying system `x' = A(t, τ) x` is **prescribed-time attractive at `τ`** if
`0 < τ` and every solution `x` on `[0, τ)` satisfies `‖x(t)‖₂ → 0` as `t → τ⁻`
(`\eqref{eq:def:1-1}`). -/
def IsPTAAt (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ ∀ x : ℝ → ι → ℝ, IsLTVSolutionOn A τ x →
    Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) (𝓝[<] τ) (𝓝 0)

/-- Definitional unfolding of `IsPTAAt`. -/
theorem isPTAAt_def (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) :
    IsPTAAt A τ =
      (0 < τ ∧ ∀ x : ℝ → ι → ℝ, IsLTVSolutionOn A τ x →
        Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) (𝓝[<] τ) (𝓝 0)) := by rfl

/-- Characterization of `IsPTAAt`. -/
@[simp, grind =]
theorem isPTAAt_iff {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ} :
    IsPTAAt A τ ↔
      0 < τ ∧ ∀ x : ℝ → ι → ℝ, IsLTVSolutionOn A τ x →
        Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) (𝓝[<] τ) (𝓝 0) := by rfl

/-- A parameterized linear time-varying system `x' = A(t, τ) x` is **(globally uniformly)
prescribed-time attractive (PTA)** if it is prescribed-time attractive at every
user-defined settling time `τ > 0`. -/
def IsPrescribedTimeAttractive (A : ℝ → ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ τ > 0, IsPTAAt A τ

/-- Definitional unfolding of `IsPrescribedTimeAttractive`. -/
theorem isPrescribedTimeAttractive_def (A : ℝ → ℝ → Matrix ι ι ℝ) :
    IsPrescribedTimeAttractive A = (∀ τ > 0, IsPTAAt A τ) := by rfl

/-- Characterization of `IsPrescribedTimeAttractive`. -/
@[simp, grind =]
theorem isPrescribedTimeAttractive_iff {A : ℝ → ℝ → Matrix ι ι ℝ} :
    IsPrescribedTimeAttractive A ↔ ∀ τ > 0, IsPTAAt A τ := by rfl

/-- Equivalence of prescribed-time attractivity at `τ` across all vector `p`-norms (`1 ≤ p`). -/
theorem isPTAAt_iff_tendsto_lp_norm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) :
    IsPTAAt A τ ↔
      0 < τ ∧ ∀ x : ℝ → ι → ℝ, IsLTVSolutionOn A τ x →
        Tendsto (fun t ↦ ‖WithLp.toLp p (x t)‖) (𝓝[<] τ) (𝓝 0) := by
  have hnorm_iff : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : ℝ → ι → ℝ),
      Tendsto (fun t ↦ ‖WithLp.toLp q (x t)‖) (𝓝[<] τ) (𝓝 0) ↔
        Tendsto x (𝓝[<] τ) (𝓝 0) := fun q _ x ↦ by
    rw [← tendsto_zero_iff_norm_tendsto_zero]
    let e := PiLp.continuousLinearEquiv q ℝ (fun _ : ι ↦ ℝ)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := (e.continuous.tendsto 0).comp h
      rwa [map_zero] at h1
    · have h1 := (e.symm.continuous.tendsto 0).comp h
      rwa [map_zero] at h1
  simp only [isPTAAt_iff, hnorm_iff 2, hnorm_iff p]

/-- The differential Lyapunov matrix expression `P' + Aᵀ * P + P * A`. -/
def lyapunovDeriv (A P P' : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  P' + Aᵀ * P + P * A

/-- Definitional unfolding of `lyapunovDeriv`. -/
theorem lyapunovDeriv_def (A P P' : Matrix ι ι ℝ) :
    lyapunovDeriv A P P' = P' + Aᵀ * P + P * A := by rfl

/-- Entrywise evaluation of `lyapunovDeriv`. -/
@[simp, grind =]
theorem lyapunovDeriv_apply (A P P' : Matrix ι ι ℝ) (i j : ι) :
    lyapunovDeriv A P P' i j = P' i j + (Aᵀ * P) i j + (P * A) i j := by rfl

/-- If `P` and `P'` are symmetric matrices, then `lyapunovDeriv A P P'` is symmetric. -/
theorem isSymm_lyapunovDeriv {A P P' : Matrix ι ι ℝ} (hP : P.IsSymm) (hP' : P'.IsSymm) :
    (lyapunovDeriv A P P').IsSymm := by
  rw [Matrix.IsSymm, lyapunovDeriv_def, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hP'.eq]
  abel

end LTVDefinitions

section SingularityDefinitions

variable {ι : Type*}

/-- Every entry `|A(t, τ)_{i, j}|` of `A` either converges to a finite real limit or diverges to
`+∞` as `t → τ⁻`. -/
def HasEntryAbsLimitsAt (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) : Prop :=
  ∀ i j : ι, (∃ L : ℝ, Tendsto (fun t ↦ |A t τ i j|) (𝓝[<] τ) (𝓝 L)) ∨
    Tendsto (fun t ↦ |A t τ i j|) (𝓝[<] τ) atTop

/-- Definitional unfolding of `HasEntryAbsLimitsAt`. -/
theorem hasEntryAbsLimitsAt_def (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) :
    HasEntryAbsLimitsAt A τ =
      (∀ i j : ι, (∃ L : ℝ, Tendsto (fun t ↦ |A t τ i j|) (𝓝[<] τ) (𝓝 L)) ∨
        Tendsto (fun t ↦ |A t τ i j|) (𝓝[<] τ) atTop) := by rfl

/-- Characterization of `HasEntryAbsLimitsAt`. -/
@[simp, grind =]
theorem hasEntryAbsLimitsAt_iff {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ} :
    HasEntryAbsLimitsAt A τ ↔
      ∀ i j : ι, (∃ L : ℝ, Tendsto (fun t ↦ |A t τ i j|) (𝓝[<] τ) (𝓝 L)) ∨
        Tendsto (fun t ↦ |A t τ i j|) (𝓝[<] τ) atTop := by rfl

/-- A linear time-varying system `x' = A(t, τ) x` is **singular at `τ`** if at least one matrix
entry satisfies `|A(t, τ)_{i, j}| → +∞` as `t → τ⁻`. -/
def IsSingularAt (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) : Prop :=
  ∃ i j : ι, Tendsto (fun t ↦ |A t τ i j|) (𝓝[<] τ) atTop

/-- Definitional unfolding of `IsSingularAt`. -/
theorem isSingularAt_def (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) :
    IsSingularAt A τ = (∃ i j : ι, Tendsto (fun t ↦ |A t τ i j|) (𝓝[<] τ) atTop) := by rfl

/-- Characterization of `IsSingularAt`. -/
@[simp, grind =]
theorem isSingularAt_iff {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ} :
    IsSingularAt A τ ↔ ∃ i j : ι, Tendsto (fun t ↦ |A t τ i j|) (𝓝[<] τ) atTop := by rfl

/-- A linear time-varying system `x' = A(t, τ) x` is **nonsingular at `τ`** if it is not singular
at `τ`. -/
def IsNonsingularAt (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) : Prop :=
  ¬ IsSingularAt A τ

/-- Definitional unfolding of `IsNonsingularAt`. -/
theorem isNonsingularAt_def (A : ℝ → ℝ → Matrix ι ι ℝ) (τ : ℝ) :
    IsNonsingularAt A τ = ¬ IsSingularAt A τ := by rfl

/-- Characterization of `IsNonsingularAt`. -/
@[simp, grind =]
theorem isNonsingularAt_iff {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ} :
    IsNonsingularAt A τ ↔ ¬ IsSingularAt A τ := by rfl

end SingularityDefinitions

/-! ### Shared Fundamental-Matrix Constructions -/

section FundamentalMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Existence of a fundamental matrix `Φ` and its inverse `Ψ` on a compact interval `[0, t]` for a
continuous coefficient matrix `A : ℝ → Matrix ι ι ℝ`. -/
theorem fundamental_and_inverse_on_Icc {A : ℝ → Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hA : ContinuousOn A (Icc 0 t)) :
    ∃ Φ Ψ : ℝ → Matrix ι ι ℝ, Φ 0 = 1 ∧ Ψ 0 = 1 ∧
      (∀ s ∈ Icc 0 t, Φ s * Ψ s = 1 ∧ Ψ s * Φ s = 1) ∧
      (∀ s ∈ Icc 0 t, HasDerivWithinAt Φ (A s * Φ s) (Icc 0 t) s) ∧
      (∀ s ∈ Icc 0 t, HasDerivWithinAt Ψ (-(Ψ s * A s)) (Icc 0 t) s) := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min s t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 t := fun s ↦
    ⟨le_max_left 0 (min s t), max_le ht (min_le_right s t)⟩
  have hclamp_id : ∀ s ∈ Icc 0 t, clamp s = s := fun s hs ↦ by
    dsimp [clamp]; rw [min_eq_left hs.2, max_eq_right hs.1]
  let p : ℝ → Matrix ι ι ℝ := fun s ↦ A (clamp s)
  have hp_cont : Continuous p := hA.comp_continuous hclamp_cont hclamp_mem
  let Φ : ℝ → Matrix ι ι ℝ := TauCeti.dysonSeriesLeft p
  let Ψ : ℝ → Matrix ι ι ℝ := TauCeti.dysonSeries (-p)
  refine ⟨Φ, Ψ, TauCeti.dysonSeriesLeft_zero p, TauCeti.dysonSeries_zero (-p),
    fun s _ ↦ ⟨TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp_cont s,
      TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hp_cont s⟩, ?_, ?_⟩
  · intro s hs
    have hd := (TauCeti.hasDerivAt_dysonSeriesLeft hp_cont s).hasDerivWithinAt (s := Icc 0 t)
    dsimp [p] at hd; rwa [hclamp_id s hs] at hd
  · intro s hs
    have hd := (TauCeti.hasDerivAt_dysonSeries hp_cont.neg s).hasDerivWithinAt (s := Icc 0 t)
    have hneg : Ψ s * (-p) s = -(Ψ s * A s) := by
      change Ψ s * -(A (clamp s)) = -(Ψ s * A s); rw [hclamp_id s hs, Matrix.mul_neg]
    rwa [hneg] at hd

/-- Existence of a fundamental matrix `Φ` and its inverse `Ψ` on `[0, τ)` for a continuous
coefficient matrix `A(·, τ) : ℝ → Matrix ι ι ℝ`. -/
theorem fundamental_and_inverse_on_Ico {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) :
    ∃ Φ Ψ : ℝ → Matrix ι ι ℝ, Φ 0 = 1 ∧ Ψ 0 = 1 ∧
      (∀ t ∈ Ico 0 τ, Φ t * Ψ t = 1 ∧ Ψ t * Φ t = 1) ∧
      (∀ j : ι, IsLTVSolutionOn A τ (fun t i ↦ Φ t i j)) ∧
      (∀ t ∈ Ico 0 τ, HasDerivWithinAt Φ (A t τ * Φ t) (Ico 0 τ) t) ∧
      (∀ t ∈ Ico 0 τ, HasDerivWithinAt Ψ (-(Ψ t * A t τ)) (Ico 0 τ) t) := by
  let E := EuclideanSpace ℝ ι
  let M : ℝ → E →L[ℝ] E := fun t ↦ Matrix.toLpCLM 2 (A t τ)
  have hM_cont : ContinuousOn M (Ico 0 τ) := (Matrix.continuous_toLpCLM 2).comp_continuousOn hA
  let U : ℝ → E →L[ℝ] E := fun t ↦ ODE.l1LinearPropagator M t 0
  let V : ℝ → E →L[ℝ] E := fun t ↦ ODE.l1LinearPropagator M 0 t
  let lin : (E →L[ℝ] E) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun T ↦ Matrix.of fun i j ↦ (T (PiLp.single 2 j (1 : ℝ))).ofLp i
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
  let clm : (E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ := lin.toContinuousLinearMap
  have hclm_one : clm 1 = 1 := by ext i j; simp [clm, lin, PiLp.single_apply, Matrix.one_apply]
  have hclm_comp : ∀ (B : Matrix ι ι ℝ) (T : E →L[ℝ] E),
      clm (Matrix.toLpCLM 2 B ∘L T) = B * clm T := fun B T ↦ by
    ext i j; change ((Matrix.toLpCLM 2 B) (T (PiLp.single 2 j 1))).ofLp i = (B * clm T) i j
    rw [Matrix.toLpCLM_apply]; simp [clm, lin, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have htoLp_clm : ∀ T : E →L[ℝ] E, Matrix.toLpCLM 2 (clm T) = T := fun T ↦ by
    ext x i
    have hx : x = ∑ j : ι, x.ofLp j • PiLp.single 2 j (1 : ℝ) := by ext k; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [clm, lin, Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hclm_mul : ∀ S T : E →L[ℝ] E, clm (S ∘L T) = clm S * clm T := fun S T ↦ by
    have h1 := hclm_comp (clm S) T; rwa [htoLp_clm S] at h1
  let Φ : ℝ → Matrix ι ι ℝ := fun t ↦ clm (U t)
  let Ψ : ℝ → Matrix ι ι ℝ := fun t ↦ clm (V t)
  have hUV : ∀ t ∈ Ico 0 τ, U t ∘L V t = 1 ∧ V t ∘L U t = 1 := fun t ht ↦ by
    have hsub : uIcc 0 t ⊆ Ico 0 τ := by
      rw [uIcc_of_le ht.1]; exact fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hMc : ContinuousOn M (uIcc 0 t) := hM_cont.mono hsub
    have hmeas : AEStronglyMeasurable M (volume.restrict (uIcc 0 t)) :=
      hMc.aestronglyMeasurable measurableSet_uIcc
    have hint : IntegrableOn (fun s ↦ ‖M s‖) (uIcc 0 t) :=
      (continuous_norm.comp_continuousOn hMc).integrableOn_compact isCompact_uIcc
    exact ⟨ODE.l1LinearPropagator_comp_swap (uIcc_comm 0 t ▸ hmeas) (uIcc_comm 0 t ▸ hint),
      ODE.l1LinearPropagator_comp_swap hmeas hint⟩
  have hderiv : ∀ t ∈ Ico 0 τ, HasDerivWithinAt Φ (A t τ * Φ t) (Ico 0 τ) t ∧
      HasDerivWithinAt Ψ (-(Ψ t * A t τ)) (Ico 0 τ) t := fun t ht ↦ by
    obtain ⟨b, htb, hbτ⟩ := exists_between ht.2; have h0b : 0 ≤ b := ht.1.trans htb.le
    have hsub : Icc 0 b ⊆ Ico 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hbτ⟩
    let clamp : ℝ → ℝ := fun s ↦ max 0 (min s b)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
    have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 b := fun s ↦
      ⟨le_max_left 0 (min s b), max_le h0b (min_le_right s b)⟩
    have hclamp_id : ∀ s ∈ Icc 0 b, clamp s = s := fun s hs ↦ by
      dsimp [clamp]; rw [min_eq_left hs.2, max_eq_right hs.1]
    let Mb : ℝ → E →L[ℝ] E := fun s ↦ M (clamp s)
    have hMb_cont : Continuous Mb := (hM_cont.mono hsub).comp_continuous hclamp_cont hclamp_mem
    let Ub := TauCeti.dysonSeriesLeft Mb
    let Vb := TauCeti.dysonSeries (-Mb)
    have hUb_eq : ∀ r ∈ Icc 0 b, U r = Ub r := fun r hr ↦ by
      ext x i
      have hsub_r : uIcc 0 r ⊆ Icc 0 b := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
      have hMc_r : ContinuousOn M (uIcc 0 r) := (hM_cont.mono hsub).mono hsub_r
      let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
      have hd_Ub : ∀ s : ℝ, HasDerivAt (fun u ↦ Ub u x) (Mb s (Ub s x)) s := fun s ↦
        ev.hasFDerivAt.comp_hasDerivAt s (TauCeti.hasDerivAt_dysonSeriesLeft hMb_cont s)
      have hc_Ub : Continuous (fun u ↦ Ub u x) :=
        continuous_iff_continuousAt.mpr fun s ↦ (hd_Ub s).continuousAt
      have heq := ODE.eq_l1LinearPropagator_apply (A := M) (z := fun u ↦ Ub u x) (s := 0) (t := r)
        (hMc_r.aestronglyMeasurable measurableSet_uIcc)
        ((continuous_norm.comp_continuousOn hMc_r).integrableOn_compact isCompact_uIcc)
        hc_Ub.continuousOn fun u hu ↦ by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_Ub s)
            ((hMb_cont.clm_apply hc_Ub).intervalIntegrable 0 u)
          have h0 : Ub 0 x = x := by simp [Ub]
          have hu_sub : uIcc 0 u ⊆ uIcc 0 r := uIcc_subset_uIcc left_mem_uIcc hu
          have hcongr : ∫ s in (0 : ℝ)..u, Mb s (Ub s x) = ∫ s in (0 : ℝ)..u, M s (Ub s x) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              dsimp [Mb]; rw [hclamp_id s (hsub_r (hu_sub hs))]
          rw [← hcongr, hftc, h0, add_sub_cancel]
      have h0 : Ub 0 x = x := by simp [Ub]
      rw [h0] at heq; exact congrArg (fun v : E ↦ v.ofLp i) heq.symm
    have hVb_eq : ∀ r ∈ Icc 0 b, V r = Vb r := fun r hr ↦ by
      have h1 : V r ∘L U r = 1 := (hUV r (hsub hr)).2
      have h2 : Ub r ∘L Vb r = 1 := TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hMb_cont r
      calc V r = V r ∘L (Ub r ∘L Vb r) := by rw [h2]; ext x; rfl
        _ = (V r ∘L U r) ∘L Vb r := by rw [← hUb_eq r hr]; rfl
        _ = Vb r := by rw [h1]; ext x; rfl
    have hnhds : Icc 0 b ∈ 𝓝[Ico 0 τ] t := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htb), self_mem_nhdsWithin] with r hr1 hr2
      exact ⟨hr2.1, le_of_lt hr1⟩
    have hd_Φb := (clm.hasFDerivAt.comp_hasDerivAt t
      (TauCeti.hasDerivAt_dysonSeriesLeft hMb_cont t)).congr_deriv (by
        change clm (Mb t ∘L Ub t) = A t τ * Φ t; rw [← hUb_eq t ⟨ht.1, htb.le⟩]; dsimp [Mb, M, Φ]
        rw [hclamp_id t ⟨ht.1, htb.le⟩, hclm_comp])
    have hd_Ψb := (clm.hasFDerivAt.comp_hasDerivAt t
      (TauCeti.hasDerivAt_dysonSeries hMb_cont.neg t)).congr_deriv (by
        change clm (Vb t ∘L (-Mb t)) = -(Ψ t * A t τ)
        have hneg : Vb t ∘L (-Mb t) = -(Vb t ∘L Mb t) := ContinuousLinearMap.comp_neg _ _
        rw [hneg, map_neg, hclm_mul, ← hVb_eq t ⟨ht.1, htb.le⟩]; dsimp [Mb, M, Ψ]
        rw [hclamp_id t ⟨ht.1, htb.le⟩]
        have hcomp1 : Matrix.toLpCLM 2 (A t τ) ∘L 1 = Matrix.toLpCLM 2 (A t τ) := by ext x; rfl
        have h := hclm_comp (A t τ) 1; rw [hcomp1, hclm_one, Matrix.mul_one] at h; rw [h])
    refine ⟨hd_Φb.hasDerivWithinAt.congr_of_eventuallyEq
        (by filter_upwards [hnhds] with r hr; dsimp [Φ]; rw [hUb_eq r hr])
        (by dsimp [Φ]; rw [hUb_eq t ⟨ht.1, htb.le⟩]), hd_Ψb.hasDerivWithinAt.congr_of_eventuallyEq
        (by filter_upwards [hnhds] with r hr; dsimp [Ψ]; rw [hVb_eq r hr])
        (by dsimp [Ψ]; rw [hVb_eq t ⟨ht.1, htb.le⟩])⟩
  refine ⟨Φ, Ψ, by simp [Φ, U, hclm_one], by simp [Ψ, V, hclm_one], ?_, ?_,
    fun t ht ↦ (hderiv t ht).1, fun t ht ↦ (hderiv t ht).2⟩
  · intro t ht; obtain ⟨h1, h2⟩ := hUV t ht
    exact ⟨by rw [← hclm_mul, h1, hclm_one], by rw [← hclm_mul, h2, hclm_one]⟩
  · intro j; rw [isLTVSolutionOn_iff]; intro t ht
    let colCLM : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
      { toFun := fun B i ↦ B i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i) }
    refine (colCLM.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht).1).congr_deriv ?_
    ext i; change (A t τ * Φ t) i j = (A t τ *ᵥ fun k ↦ Φ t k j) i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

end FundamentalMatrix

end Papers.arxiv_2112_12120
