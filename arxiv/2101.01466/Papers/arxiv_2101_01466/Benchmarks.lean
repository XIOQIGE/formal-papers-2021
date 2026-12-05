module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Gramian
public import Papers.arxiv_2101_01466.MimoComparison
public import Papers.arxiv_2101_01466.MimoCusum
public import Papers.arxiv_2101_01466.MimoMoments
public import Papers.arxiv_2101_01466.MisoKld

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Benchmark Physical-Watermarking Systems and Joint Hypothesis Verification

Lean 4 formalization of the numerical benchmark plant models and parameter sets from Section V
(`\label{sec:numerical_results}`) and Appendix I (`\label{apdx:system_param}`) of
`arXiv:2101.01466v1` — namely the second-order open-loop unstable MISO benchmark (**System-A**)
and the fourth-order open-loop stable linearized quadruple-tank MIMO benchmark (**System-B**) —
together with complete structural verification (open-loop instability vs. Schur stability,
controllability, observability, relative-degree-one direct feedthrough $C B \ne 0$, unique
stabilizing Kalman filter and LQR algebraic Riccati solutions, positive-definite innovation and
watermark cost weights, and diagonalizable MIMO attack cross-covariance commutation) and
unconditional closed-form MISO and MIMO witnesses inhabiting all main-theorem hypotheses
simultaneously, proved under standard Lean axioms.

## Main declarations

- **Shared Benchmark ARL Threshold**: `benchmarkArlThreshold`, `one_lt_benchmarkArlThreshold`,
  `log_benchmarkArlThreshold_pos`.
- **System-A (`Fin 2` Open-Loop Unstable MISO Benchmark)**: `systemAA`, `systemAB`, `systemAC`,
  `systemAQ`, `systemAR`, `systemAW`, `systemAU`, `systemASigmaZSq`, `systemARho`,
  `not_isSchurStable_systemAA`, `posDef_systemAQ`, `posDef_systemAR`, `posDef_systemAW`,
  `posDef_systemAU`, `isControllable_systemA`, `isStabilizable_systemA`, `isObservable_systemA`,
  `isDetectable_systemA`, `systemAC_mul_systemAB`, `systemAC_mul_systemAB_ne_zero`,
  `abs_systemARho_lt_one`, `systemASigmaZSq_pos`, `isSchurStable_misoAa_systemA`,
  `posDef_misoQa_systemA`, `posDef_attackObsCov_systemA`,
  `existsUnique_isStabilizingFilterDARE_systemA`, `existsUnique_isStabilizingDARE_systemA`,
  `systemA_lqg_and_miso_properties`.
- **System-B (`Fin 4` Quadruple-Tank MIMO Benchmark)**: `systemBA`, `systemBB`, `systemBC`,
  `systemBR`, `systemBQ`, `systemBU`, `systemBW`, `systemBQa`, `systemBAa`, `systemBUa`,
  `isSchurStable_systemBA`, `posDef_systemBQ`, `posDef_systemBR`, `posDef_systemBW`,
  `posDef_systemBU`, `posDef_systemBQa`, `isControllable_systemB`, `isStabilizable_systemB`,
  `isObservable_systemB`, `isDetectable_systemB`, `systemBC_mul_systemBB`,
  `systemBC_mul_systemBB_ne_zero`, `isSymm_systemBAa`, `isUnit_det_systemBUa`,
  `systemBAa_eq_diagonalization`, `isSchurStable_systemBAa`, `posDef_attackObsCov_systemB`,
  `systemBAa_mul_attackObsCov_comm`, `existsUnique_isStabilizingFilterDARE_systemB`,
  `existsUnique_isStabilizingDARE_systemB`, `systemB_lqg_and_mimo_properties`.
- **Unconditional Closed-Form Joint MISO & MIMO Main-Theorem Witnesses**:
  `exists_miso_openLoopUnstable_joint_witness`, `exists_mimo_openLoopUnstable_joint_witness`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{apdx:system_param}` (p. 14, line 1315): `benchmarkArlThreshold`,
  `one_lt_benchmarkArlThreshold`, `log_benchmarkArlThreshold_pos`.
- `\label{sec:numerical_results}` and `\label{apdx:system_param}` (lines 752–855, 1316–1321):
  `systemAA`, `systemAB`, `systemAC`, `systemAQ`, `systemAR`, `systemAW`, `systemAU`,
  `systemASigmaZSq`, `systemARho`, `not_isSchurStable_systemAA`, `isControllable_systemA`,
  `isObservable_systemA`, `systemAC_mul_systemAB_ne_zero`,
  `existsUnique_isStabilizingFilterDARE_systemA`, `existsUnique_isStabilizingDARE_systemA`,
  `systemA_lqg_and_miso_properties`.
- `\label{sec:numerical_results}` and `\label{apdx:system_param}` (lines 752–765, 1322–1331):
  `systemBA`, `systemBB`, `systemBC`, `systemBR`, `systemBQ`, `systemBU`, `systemBW`,
  `systemBQa`, `systemBAa`, `systemBUa`, `isSchurStable_systemBA`, `isControllable_systemB`,
  `isObservable_systemB`, `systemBC_mul_systemBB_ne_zero`, `systemBAa_eq_diagonalization`,
  `isSchurStable_systemBAa`, `systemBAa_mul_attackObsCov_comm`,
  `existsUnique_isStabilizingFilterDARE_systemB`, `existsUnique_isStabilizingDARE_systemB`,
  `systemB_lqg_and_mimo_properties`.
- Joint non-vacuity across `\label{th:opt_cusum}`, `\label{cor:subopt_cusum}`,
  `\label{lemma:sigma_gammas}`, `\label{cor:Exzm1}`, `\label{th:th_kld}`, `\label{th:deltaLQG}`,
  `\label{le:kld_miso}`, `\label{eqn:th_kld_only_inno}`, and `\label{eqn:g_np}`:
  `exists_miso_openLoopUnstable_joint_witness`, `exists_mimo_openLoopUnstable_joint_witness`.

## Formalization notes

- **Typographical notation in Appendix I (`\label{apdx:system_param}`, line 1330)**: for the
  two-output (`nm = Fin 2`) System-B plant with $\mathbf{Q}_a = \mathrm{diag}[5\; 5] \in
  \mathbb{R}^{2 \times 2}$, Appendix I prints
  `$\mathbf{A}_a = \mathrm{diag}[0.4\; 0.2\; 0.2\; 0.7]$`, placing `diag` before
  the flattened $2 \times 2$ row entries rather than formatting the $2 \times 2$ symmetric matrix
  $\begin{bmatrix} 0.4 & 0.2 \\ 0.2 & 0.7 \end{bmatrix}$. We model `systemBAa` as this compatible
  $2 \times 2$ symmetric matrix `Matrix.of ![![2 / 5, 1 / 5], ![1 / 5, 7 / 10]]`, which has real
  eigenvalues $3 / 10$ and $4 / 5$ strictly inside $(-1, 1)$ and commutes with
  `systemBQa = 5 • 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

/-! ### Private Matrix, Stability, and Riccati Helpers -/

section PrivateHelpers

private lemma posDef_diagonal_of_pos {ι : Type*} [Finite ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_pos'
    (fun i _ ↦ by nlinarith [hd i, sq_nonneg (x i)])
    ⟨i₀, Finset.mem_univ i₀, by nlinarith [hd i₀, sq_pos_of_ne_zero hi₀]⟩

private lemma isSchurStable_of_upperTriangular {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (htri : M.BlockTriangular id) (hdiag : ∀ i, |M i i| < 1) : M.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Classical.not_not] at hμ
  have hbt : (algebraMap ℂ _ μ - M.map Complex.ofRealHom).BlockTriangular id :=
    fun i j hij ↦ by
      have hne : i ≠ j := ne_of_gt hij
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hne, htri hij]
  rw [Matrix.det_of_isUpperTriangular hbt, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, _, hi⟩ := hμ
  simp only [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    sub_eq_zero] at hi
  rw [hi, Complex.norm_real, Real.norm_eq_abs]
  exact hdiag i

private lemma existsUnique_isStabilizingDARE_of_posDef {nx np : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype np] [DecidableEq np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {W : Matrix nx nx ℝ} {U : Matrix np np ℝ}
    (hW : W.PosDef) (hU : U.PosDef) (hstab : Matrix.IsStabilizable A B) :
    ∃! S : Matrix nx nx ℝ, Matrix.IsStabilizingDARE A B W U S := by
  have heq : ∀ S : Matrix nx nx ℝ,
      Matrix.IsStabilizingDARE A B W U S ↔ IsStabilizingFilterDARE Aᵀ Bᵀ W U S := fun S ↦ by
    simpa [Matrix.transpose_transpose] using
      (isStabilizingFilterDARE_iff_isStabilizingDARE_transpose (A := Aᵀ) (C := Bᵀ) (Q := W)
        (P := S) hU.isHermitian.isSymm).symm
  simp_rw [heq]
  exact existsUnique_isStabilizingFilterDARE_of_posDef hW hU
    (Matrix.isDetectable_iff_isStabilizable_transpose.mpr
      (by simpa [Matrix.transpose_transpose] using hstab))

open scoped MatrixOrder in
private lemma trace_mul_pos_of_posDef_of_posSemidef_ne_zero {n : Type*} [Fintype n]
    {H Se : Matrix n n ℝ} (hH : H.PosDef) (hSe : Se.PosSemidef) (hSe_ne : Se ≠ 0) :
    0 < (H * Se).trace := by
  classical
  let G : Matrix n n ℝ := CFC.sqrt Se
  have hG_symm : G.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Se)).isHermitian.isSymm
  have hG_sq : G * G = Se := CFC.sqrt_mul_sqrt_self Se (Matrix.nonneg_iff_posSemidef.mpr hSe)
  have hG_ne : G ≠ 0 := fun h0 ↦ hSe_ne (by rw [← hG_sq, h0, Matrix.zero_mul])
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, G j i ≠ 0 := by
    by_contra h; push Not at h; exact hG_ne (Matrix.ext fun j i ↦ h i j)
  let col : n → n → ℝ := fun i j ↦ G j i
  have hcol_ne : col i₀ ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 j₀)
  have htr : (H * Se).trace = ∑ i : n, col i ⬝ᵥ (H *ᵥ col i) := by
    have hcomm : (H * Se).trace = (Gᵀ * H * G).trace := by
      rw [← hG_sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, hG_symm.eq, Matrix.mul_assoc]
    rw [hcomm, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, col, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [htr]
  exact Finset.sum_pos'
    (fun i _ ↦ by simpa using hH.posSemidef.dotProduct_mulVec_nonneg (col i))
    ⟨i₀, Finset.mem_univ i₀, by simpa using hH.dotProduct_mulVec_pos hcol_ne⟩

private lemma deltaLQG_pos_of_posDef_of_ne_zero {nx np : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {L : Matrix np nx ℝ}
    {W : Matrix nx nx ℝ} {U Se : Matrix np np ℝ}
    (hABL : (A + B * L).IsSchurStable) (hW : W.PosSemidef) (hU : U.PosDef)
    (hSe : Se.PosSemidef) (hSe_ne : Se ≠ 0) :
    0 < deltaLQG A B L W U Se := by
  rw [deltaLQG_def]
  exact trace_mul_pos_of_posDef_of_posSemidef_ne_zero
    (posDef_lqgWatermarkWeight hABL hW hU) hSe hSe_ne

private lemma inv_diagonal_fin2 {d : Fin 2 → ℝ} (h0 : d 0 ≠ 0) (h1 : d 1 ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h0, h1])

end PrivateHelpers

/-! ### 1. Shared Benchmark Pre-Change ARL Threshold -/

section BenchmarkThreshold

/-- Shared pre-change average run length threshold $\mathrm{ARL}_h = 1000$ used for both benchmark
systems in the numerical evaluation. -/
def benchmarkArlThreshold : ℝ := 1000

/-- Definitional unfolding of `benchmarkArlThreshold`. -/
theorem benchmarkArlThreshold_def : benchmarkArlThreshold = 1000 := by rfl

/-- Strict bound `1 < benchmarkArlThreshold` required for CUSUM threshold calibration. -/
theorem one_lt_benchmarkArlThreshold : 1 < benchmarkArlThreshold := by
  rw [benchmarkArlThreshold_def]; norm_num

/-- Strict positivity `0 < Real.log benchmarkArlThreshold` of the logarithmic CUSUM threshold. -/
theorem log_benchmarkArlThreshold_pos : 0 < Real.log benchmarkArlThreshold :=
  Real.log_pos one_lt_benchmarkArlThreshold

end BenchmarkThreshold

/-! ### 2. System-A: Second-Order Open-Loop Unstable MISO Benchmark -/

section SystemA

/-- State transition matrix $A = \begin{bmatrix} 3/4 & 1/5 \\ 1/5 & 1 \end{bmatrix}$ of the
second-order open-loop unstable MISO benchmark (**System-A**). -/
noncomputable def systemAA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 4, 1 / 5], ![1 / 5, 1]]

/-- Definitional unfolding of `systemAA`. -/
theorem systemAA_def : systemAA = Matrix.of ![![3 / 4, 1 / 5], ![1 / 5, 1]] := by rfl

/-- Input matrix $B = \begin{bmatrix} 9/10 & 1/2 \\ 1 / 10 & 6/5 \end{bmatrix}$ of **System-A**. -/
noncomputable def systemAB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![9 / 10, 1 / 2], ![1 / 10, 6 / 5]]

/-- Definitional unfolding of `systemAB`. -/
theorem systemAB_def : systemAB = Matrix.of ![![9 / 10, 1 / 2], ![1 / 10, 6 / 5]] := by rfl

/-- Single-sensor output matrix $C = \begin{bmatrix} 1 & -1 \end{bmatrix}$ of **System-A**. -/
def systemAC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, -1]]

/-- Definitional unfolding of `systemAC`. -/
theorem systemAC_def : systemAC = Matrix.of ![![1, -1]] := by rfl

/-- Process-noise covariance $Q = \mathrm{diag}(1, 1)$ of **System-A**. -/
def systemAQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 1]

/-- Definitional unfolding of `systemAQ`. -/
theorem systemAQ_def : systemAQ = Matrix.diagonal ![1, 1] := by rfl

/-- Measurement-noise variance matrix $R = \mathrm{diag}(1)$ of **System-A**. -/
def systemAR : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal ![1]

/-- Definitional unfolding of `systemAR`. -/
theorem systemAR_def : systemAR = Matrix.diagonal ![1] := by rfl

/-- State-cost weight matrix $W = \mathrm{diag}(1, 2)$ of **System-A**. -/
def systemAW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 2]

/-- Definitional unfolding of `systemAW`. -/
theorem systemAW_def : systemAW = Matrix.diagonal ![1, 2] := by rfl

/-- Control-cost weight matrix $U = \mathrm{diag}(2/5, 7/10)$ of **System-A**. -/
noncomputable def systemAU : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2 / 5, 7 / 10]

/-- Definitional unfolding of `systemAU`. -/
theorem systemAU_def : systemAU = Matrix.diagonal ![2 / 5, 7 / 10] := by rfl

/-- Stationary fake-measurement variance $\sigma_z^2 = 10$ of **System-A**. -/
def systemASigmaZSq : ℝ := 10

/-- Definitional unfolding of `systemASigmaZSq`. -/
theorem systemASigmaZSq_def : systemASigmaZSq = 10 := by rfl

/-- Scalar AR(1) deception correlation coefficient $\rho = 1/2$ of **System-A**. -/
noncomputable def systemARho : ℝ := 1 / 2

/-- Definitional unfolding of `systemARho`. -/
theorem systemARho_def : systemARho = 1 / 2 := by rfl

/-- **Open-loop instability of System-A**: `systemAA` is not Schur stable
(iterates `(systemAA ^ k) *ᵥ ![1, 2]` stay componentwise `≥ ![1, 2]`). -/
theorem not_isSchurStable_systemAA : ¬ systemAA.IsSchurStable := by
  intro hschur
  let v : Fin 2 → ℝ := ![1, 2]
  have hge : ∀ k : ℕ, 1 ≤ ((systemAA ^ k) *ᵥ v) 0 ∧ 2 ≤ ((systemAA ^ k) *ᵥ v) 1 := fun k ↦ by
    induction k with
    | zero => simp [v]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      set u := (systemAA ^ k) *ᵥ v
      have h0 : (systemAA *ᵥ u) 0 = (3 / 4 : ℝ) * u 0 + (1 / 5 : ℝ) * u 1 := by
        simp [systemAA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (systemAA *ᵥ u) 1 = (1 / 5 : ℝ) * u 0 + 1 * u 1 := by
        simp [systemAA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ⟨by linarith [ih.1, ih.2], by linarith [ih.1, ih.2]⟩
  have hlim0 : Tendsto (fun k : ℕ ↦ ((systemAA ^ k) *ᵥ v) 0) atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp (tendsto_pow_mulVec_zero_of_isSchurStable hschur v)) 0
  have hle : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim0 (Eventually.of_forall fun k ↦ (hge k).1)
  linarith

/-- Positive definiteness of `systemAQ`. -/
theorem posDef_systemAQ : systemAQ.PosDef := by
  rw [systemAQ_def]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of `systemAR`. -/
theorem posDef_systemAR : systemAR.PosDef := by
  rw [systemAR_def]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i; norm_num

/-- Positive definiteness of `systemAW`. -/
theorem posDef_systemAW : systemAW.PosDef := by
  rw [systemAW_def]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of `systemAU`. -/
theorem posDef_systemAU : systemAU.PosDef := by
  rw [systemAU_def]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- **Controllability of System-A**: `(systemAA, systemAB)` is controllable in one step since
`det(systemAB) = 103 / 100 ≠ 0`. -/
theorem isControllable_systemA : Matrix.IsControllable systemAA systemAB := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  have heq0 : (9 / 10 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1 = 0 := by
    simpa [systemAB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 0
  have heq1 : (1 / 2 : ℝ) * x 0 + (6 / 5 : ℝ) * x 1 = 0 := by
    simpa [systemAB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  ext i; fin_cases i <;> [exact hx0; exact hx1]

/-- Stabilizability of `(systemAA, systemAB)`. -/
theorem isStabilizable_systemA : Matrix.IsStabilizable systemAA systemAB :=
  isControllable_systemA.isStabilizable

/-- **Observability of System-A**: `(systemAA, systemAC)` is observable in two steps. -/
theorem isObservable_systemA : Matrix.IsObservable systemAA systemAC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  have heq0 : 1 * x 0 + (-1 : ℝ) * x 1 = 0 := by
    simpa [systemAC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 0
  have heq1 : (11 / 20 : ℝ) * x 0 + (-4 / 5 : ℝ) * x 1 = 0 := by
    have hprod : systemAC * systemAA = Matrix.of ![![11 / 20, -4 / 5]] := by
      ext i j; (fin_cases i; fin_cases j <;>
        simp [systemAC_def, systemAA_def, Matrix.mul_apply, Fin.sum_univ_two]) <;> norm_num
    simpa [pow_one, hprod, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  ext i; fin_cases i <;> [exact hx0; exact hx1]

/-- Detectability of `(systemAA, systemAC)`. -/
theorem isDetectable_systemA : Matrix.IsDetectable systemAA systemAC :=
  isObservable_systemA.isDetectable

/-- Exact direct-feedthrough product $C B = \begin{bmatrix} 4/5 & -7/10 \end{bmatrix}$ on
**System-A**. -/
theorem systemAC_mul_systemAB : systemAC * systemAB = Matrix.of ![![4 / 5, -7 / 10]] := by
  ext i j
  (fin_cases i; fin_cases j <;>
    simp [systemAC_def, systemAB_def, Matrix.mul_apply, Fin.sum_univ_two]) <;> norm_num

/-- Nonzero relative-degree-one direct feedthrough $C B \ne 0$ on **System-A**. -/
theorem systemAC_mul_systemAB_ne_zero : systemAC * systemAB ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [systemAC_mul_systemAB] at h00
  norm_num at h00

/-- Strict sub-unity magnitude `|systemARho| < 1`. -/
theorem abs_systemARho_lt_one : |systemARho| < 1 := by
  rw [systemARho_def]; norm_num

/-- Strict positivity `0 < systemASigmaZSq`. -/
theorem systemASigmaZSq_pos : 0 < systemASigmaZSq := by
  rw [systemASigmaZSq_def]; norm_num

/-- Schur stability of `misoAa systemARho` on **System-A**. -/
theorem isSchurStable_misoAa_systemA : (misoAa systemARho).IsSchurStable :=
  isSchurStable_misoAa abs_systemARho_lt_one

/-- Positive definiteness of `misoQa systemARho systemASigmaZSq` on **System-A**. -/
theorem posDef_misoQa_systemA : (misoQa systemARho systemASigmaZSq).PosDef := by
  rw [misoQa_def, systemARho_def, systemASigmaZSq_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- Positive definiteness of `attackObsCov` on **System-A**. -/
theorem posDef_attackObsCov_systemA :
    (attackObsCov (misoAa systemARho) (misoQa systemARho systemASigmaZSq)).PosDef :=
  posDef_attackObsCov isSchurStable_misoAa_systemA posDef_misoQa_systemA

/-- **Existence and uniqueness of the stabilizing Kalman filter DARE solution on System-A**. -/
theorem existsUnique_isStabilizingFilterDARE_systemA :
    ∃! P : Matrix (Fin 2) (Fin 2) ℝ,
      IsStabilizingFilterDARE systemAA systemAC systemAQ systemAR P :=
  existsUnique_isStabilizingFilterDARE_of_posDef posDef_systemAQ posDef_systemAR
    isDetectable_systemA

/-- **Existence and uniqueness of the stabilizing LQR DARE solution on System-A**. -/
theorem existsUnique_isStabilizingDARE_systemA :
    ∃! S : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.IsStabilizingDARE systemAA systemAB systemAW systemAU S :=
  existsUnique_isStabilizingDARE_of_posDef posDef_systemAW posDef_systemAU isStabilizable_systemA

/-- **Comprehensive LQG and MISO Detection Verification on System-A**: there exist unique
stabilizing filter and regulator Riccati solutions `(P, S)` on **System-A** such that closed-loop
LQR stability, Kalman predictor and filtered-error stability, positive definiteness of
`kalmanInnovCov` and `lqgWatermarkWeight`, strict positivity `0 < deltaLQG ... Se` for every
nonzero positive-semidefinite watermark covariance `Se`, and (whenever the coupled post-attack
transition matrix `calA` is Schur stable) all MISO variance, closed-form KLD, non-trivial
watermark gain `misoWatermarkGainMe ≠ 0`, strict convexity in $\sigma_z^2$, and stealthy-attacker
minimizer properties hold simultaneously. -/
theorem systemA_lqg_and_miso_properties :
    ∃! PS : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ,
      IsStabilizingFilterDARE systemAA systemAC systemAQ systemAR PS.1 ∧
        Matrix.IsStabilizingDARE systemAA systemAB systemAW systemAU PS.2 ∧
        let P := PS.1
        let S := PS.2
        let K := kalmanFilterGain systemAC systemAR P
        let L := watermarkLqrGain systemAA systemAB systemAU S
        let calA := attackFilterMatrix systemAA systemAB systemAC K L
        (systemAA + systemAB * L).IsSchurStable ∧
        (systemAA * (1 - K * systemAC)).IsSchurStable ∧
        ((1 - K * systemAC) * systemAA).IsSchurStable ∧
        (kalmanInnovCov systemAC systemAR P).PosDef ∧
        0 < misoNormalInnovVar systemAC systemAR P ∧
        (lqgWatermarkWeight systemAA systemAB L systemAW systemAU).PosDef ∧
        (∀ Se : Matrix (Fin 2) (Fin 2) ℝ, Se.PosSemidef → Se ≠ 0 →
          0 < deltaLQG systemAA systemAB L systemAW systemAU Se) ∧
        (calA.IsSchurStable →
          0 < misoAttackGainMz systemAA systemAB systemAC K L systemARho ∧
          (misoWatermarkGainMe systemAA systemAB systemAC K L).PosSemidef ∧
          misoWatermarkGainMe systemAA systemAB systemAC K L ≠ 0 ∧
          0 < misoOptStealthyVar systemAA systemAB systemAC K L systemAR P systemARho ∧
          (∀ Se : Matrix (Fin 2) (Fin 2) ℝ,
            StrictConvexOn ℝ (Ioi 0)
              (fun s ↦ misoOptKld systemAA systemAB systemAC K L systemAR P systemARho s Se)) ∧
          (∀ Se : Matrix (Fin 2) (Fin 2) ℝ, Se.PosSemidef →
            StrictConvexOn ℝ (Ioi 0)
              (fun s ↦ misoSuboptKld systemAA systemAB systemAC K L systemAR P systemARho s Se) ∧
            suboptCusumKLD systemAC systemAB (kalmanInnovCov systemAC systemAR P)
                (attackInnovCov systemAA systemAB systemAC K L (misoAa systemARho)
                  (misoEzz0 systemASigmaZSq) Se) Se =
              misoSuboptKld systemAA systemAB systemAC K L systemAR P
                systemARho systemASigmaZSq Se ∧
            optCusumExpectedKLD (kalmanInnovCov systemAC systemAR P)
                (attackInnovCov systemAA systemAB systemAC K L (misoAa systemARho)
                  (misoEzz0 systemASigmaZSq) Se)
                (misoQa systemARho systemASigmaZSq) =
              misoOptKld systemAA systemAB systemAC K L systemAR P
                systemARho systemASigmaZSq Se)) := by
  obtain ⟨P, hP, hP_uniq⟩ := existsUnique_isStabilizingFilterDARE_systemA
  obtain ⟨S, hS, hS_uniq⟩ := existsUnique_isStabilizingDARE_systemA
  refine ⟨(P, S), ?_, fun ⟨P', S'⟩ hPS' ↦ Prod.ext (hP_uniq P' hPS'.1) (hS_uniq S' hPS'.2.1)⟩
  dsimp only
  set K := kalmanFilterGain systemAC systemAR P
  set L := watermarkLqrGain systemAA systemAB systemAU S
  have hABL : (systemAA + systemAB * L).IsSchurStable := isSchurStable_add_mul_watermarkLqrGain hS
  have hP_psd : P.PosSemidef := (isStabilizingFilterDARE_iff.mp hP).1
  have hAKC : (systemAA * (1 - K * systemAC)).IsSchurStable :=
    (isStabilizingFilterDARE_iff.mp hP).2.2
  have hSγ_pd : (kalmanInnovCov systemAC systemAR P).PosDef := by
    rw [← lqrControlHessian_transpose_eq_kalmanInnovCov]
    exact Matrix.posDef_lqrControlHessian systemACᵀ posDef_systemAR hP_psd
  have hSγ_pos : 0 < misoNormalInnovVar systemAC systemAR P :=
    misoNormalInnovVar_pos hP_psd posDef_systemAR
  refine ⟨hP, hS, hABL, hAKC, hP.isSchurStable_one_sub_mul, hSγ_pd, hSγ_pos,
    posDef_lqgWatermarkWeight hABL posDef_systemAW.posSemidef posDef_systemAU,
    fun Se hSe hSe_ne ↦ deltaLQG_pos_of_posDef_of_ne_zero hABL posDef_systemAW.posSemidef
      posDef_systemAU hSe hSe_ne, fun hcalA ↦ ?_⟩
  have hMe_ne : misoWatermarkGainMe systemAA systemAB systemAC K L ≠ 0 := by
    intro h0
    have htr_pos : 0 < (systemABᵀ * systemACᵀ * systemAC * systemAB).trace := by
      have heq : systemABᵀ * systemACᵀ * systemAC * systemAB =
          (systemAC * systemAB)ᵀ * (systemAC * systemAB) := by simp [Matrix.mul_assoc]
      rw [heq, systemAC_mul_systemAB]
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hle : (systemABᵀ * systemACᵀ * systemAC * systemAB).trace ≤
        (misoWatermarkGainMe systemAA systemAB systemAC K L).trace := by
      rw [misoWatermarkGainMe_def, Matrix.trace_add]
      have hnn : 0 ≤ (misoWatermarkCoreMev systemAA systemAB systemAC K L).trace := by
        rw [Matrix.trace]
        exact Finset.sum_nonneg fun i _ ↦ (posSemidef_misoWatermarkCoreMev hcalA).diag_nonneg
      linarith
    rw [h0, Matrix.trace_zero] at hle
    linarith
  refine ⟨misoAttackGainMz_pos hcalA abs_systemARho_lt_one,
    posSemidef_misoWatermarkGainMe hcalA, hMe_ne,
    (misoOptKld_min_iff 0 hcalA abs_systemARho_lt_one hSγ_pos).1,
    fun Se ↦ strictConvexOn_misoOptKld_sigmaZSq Se abs_systemARho_lt_one hSγ_pos,
    fun Se hSe ↦ ⟨strictConvexOn_misoSuboptKld_sigmaZSq hcalA abs_systemARho_lt_one hSγ_pos hSe,
      (miso_suboptCusumKLD_eq hcalA abs_systemARho_lt_one systemASigmaZSq_pos hSγ_pos hSe).2,
      (miso_optCusumExpectedKLD_eq Se hcalA abs_systemARho_lt_one systemASigmaZSq_pos hSγ_pos).2⟩⟩

end SystemA

/-! ### 3. System-B: Fourth-Order Linearized Quadruple-Tank MIMO Benchmark -/

section SystemB

/-- Fourth-order upper-triangular state transition matrix $A$ of the linearized quadruple-tank
MIMO benchmark (**System-B**). -/
noncomputable def systemBA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![968 / 1000, 0, 82 / 1000, 0],
              ![0, 978 / 1000, 0, 64 / 1000],
              ![0, 0, 917 / 1000, 0],
              ![0, 0, 0, 935 / 1000]]

/-- Definitional unfolding of `systemBA`. -/
theorem systemBA_def :
    systemBA = Matrix.of ![![968 / 1000, 0, 82 / 1000, 0],
                           ![0, 978 / 1000, 0, 64 / 1000],
                           ![0, 0, 917 / 1000, 0],
                           ![0, 0, 0, 935 / 1000]] := by rfl

/-- Two-pump input matrix $B \in \mathbb{R}^{4 \times 2}$ of **System-B**. -/
noncomputable def systemBB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![164 / 1000, 4 / 1000],
              ![2 / 1000, 124 / 1000],
              ![0, 92 / 1000],
              ![60 / 1000, 0]]

/-- Definitional unfolding of `systemBB`. -/
theorem systemBB_def :
    systemBB = Matrix.of ![![164 / 1000, 4 / 1000],
                           ![2 / 1000, 124 / 1000],
                           ![0, 92 / 1000],
                           ![60 / 1000, 0]] := by rfl

/-- Two-sensor level measurement matrix $C \in \mathbb{R}^{2 \times 4}$ of **System-B**. -/
def systemBC : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![5, 0, 0, 0],
              ![0, 5, 0, 0]]

/-- Definitional unfolding of `systemBC`. -/
theorem systemBC_def : systemBC = Matrix.of ![![5, 0, 0, 0], ![0, 5, 0, 0]] := by rfl

/-- Measurement-noise covariance $R = \mathrm{diag}(1/2, 1/2)$ of **System-B**. -/
noncomputable def systemBR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 2, 1 / 2]

/-- Definitional unfolding of `systemBR`. -/
theorem systemBR_def : systemBR = Matrix.diagonal ![1 / 2, 1 / 2] := by rfl

/-- Process-noise covariance $Q = \mathrm{diag}(1/4, 1/4, 1/4, 1/4)$ of **System-B**. -/
noncomputable def systemBQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / 4, 1 / 4, 1 / 4, 1 / 4]

/-- Definitional unfolding of `systemBQ`. -/
theorem systemBQ_def : systemBQ = Matrix.diagonal ![1 / 4, 1 / 4, 1 / 4, 1 / 4] := by rfl

/-- Control-cost weight matrix $U = \mathrm{diag}(2, 2)$ of **System-B**. -/
def systemBU : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 2]

/-- Definitional unfolding of `systemBU`. -/
theorem systemBU_def : systemBU = Matrix.diagonal ![2, 2] := by rfl

/-- State-cost weight matrix $W = \mathrm{diag}(5, 5, 1, 1)$ of **System-B**. -/
def systemBW : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![5, 5, 1, 1]

/-- Definitional unfolding of `systemBW`. -/
theorem systemBW_def : systemBW = Matrix.diagonal ![5, 5, 1, 1] := by rfl

/-- Attack innovation covariance $Q_a = \mathrm{diag}(5, 5)$ of **System-B**. -/
def systemBQa : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![5, 5]

/-- Definitional unfolding of `systemBQa`. -/
theorem systemBQa_def : systemBQa = Matrix.diagonal ![5, 5] := by rfl

/-- Symmetric two-sensor deception transition matrix
$A_a = \begin{bmatrix} 2/5 & 1/5 \\ 1/5 & 7/10 \end{bmatrix}$ of **System-B**. -/
noncomputable def systemBAa : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 / 5, 1 / 5], ![1 / 5, 7 / 10]]

/-- Definitional unfolding of `systemBAa`. -/
theorem systemBAa_def : systemBAa = Matrix.of ![![2 / 5, 1 / 5], ![1 / 5, 7 / 10]] := by rfl

/-- Modal eigenvector matrix $U_a = \begin{bmatrix} 2 & 1 \\ -1 & 2 \end{bmatrix}$ diagonalizing
`systemBAa` with eigenvalues $3/10$ and $4/5$. -/
def systemBUa : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![-1, 2]]

/-- Definitional unfolding of `systemBUa`. -/
theorem systemBUa_def : systemBUa = Matrix.of ![![2, 1], ![-1, 2]] := by rfl

/-- **Open-loop Schur stability of System-B**: `systemBA` is upper triangular with diagonal
eigenvalues $(0.968, 0.978, 0.917, 0.935)$ strictly inside $(-1, 1)$. -/
theorem isSchurStable_systemBA : systemBA.IsSchurStable := by
  refine isSchurStable_of_upperTriangular (fun i j hij ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp_all [systemBA_def]
  · fin_cases i <;> simp [systemBA_def] <;> norm_num

/-- Positive definiteness of `systemBQ`. -/
theorem posDef_systemBQ : systemBQ.PosDef := by
  rw [systemBQ_def]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of `systemBR`. -/
theorem posDef_systemBR : systemBR.PosDef := by
  rw [systemBR_def]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of `systemBW`. -/
theorem posDef_systemBW : systemBW.PosDef := by
  rw [systemBW_def]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of `systemBU`. -/
theorem posDef_systemBU : systemBU.PosDef := by
  rw [systemBU_def]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of `systemBQa`. -/
theorem posDef_systemBQa : systemBQa.PosDef := by
  rw [systemBQa_def]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- **Controllability of System-B**: the two-step controllability matrix `[B, A B]` has full rank
`4`. -/
theorem isControllable_systemB : Matrix.IsControllable systemBA systemBB := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  have hprod : systemBBᵀ * systemBAᵀ =
      Matrix.of ![![4961 / 31250, 1449 / 250000, 0, 561 / 10000],
                  ![1427 / 125000, 15159 / 125000, 21091 / 250000, 0]] := by
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [systemBB_def, systemBA_def, Matrix.mul_apply, Fin.sum_univ_four]) <;> norm_num
  have e0 : (164 / 1000 : ℝ) * x 0 + (2 / 1000 : ℝ) * x 1 + 0 * x 2 +
      (60 / 1000 : ℝ) * x 3 = 0 := by
    simpa [systemBB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 0
  have e1 : (4 / 1000 : ℝ) * x 0 + (124 / 1000 : ℝ) * x 1 + (92 / 1000 : ℝ) * x 2 +
      0 * x 3 = 0 := by
    simpa [systemBB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 1
  have e2 : (4961 / 31250 : ℝ) * x 0 + (1449 / 250000 : ℝ) * x 1 + 0 * x 2 +
      (561 / 10000 : ℝ) * x 3 = 0 := by
    simpa [pow_one, hprod, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h1 0
  have e3 : (1427 / 125000 : ℝ) * x 0 + (15159 / 125000 : ℝ) * x 1 +
      (21091 / 250000 : ℝ) * x 2 + 0 * x 3 = 0 := by
    simpa [pow_one, hprod, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h1 1
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  have hx3 : x 3 = 0 := by linarith
  ext i; fin_cases i <;> [exact hx0; exact hx1; exact hx2; exact hx3]

/-- Stabilizability of `(systemBA, systemBB)`. -/
theorem isStabilizable_systemB : Matrix.IsStabilizable systemBA systemBB :=
  isControllable_systemB.isStabilizable

/-- **Observability of System-B**: the two-step observability matrix `[C; C A]` has determinant
`3.28 ≠ 0`. -/
theorem isObservable_systemB : Matrix.IsObservable systemBA systemBC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  have hprod : systemBC * systemBA =
      Matrix.of ![![242 / 50, 0, 41 / 100, 0], ![0, 489 / 100, 0, 8 / 25]] := by
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [systemBC_def, systemBA_def, Matrix.mul_apply, Fin.sum_univ_four]) <;> norm_num
  have e0 : 5 * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3 = 0 := by
    simpa [systemBC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 0
  have e1 : 0 * x 0 + 5 * x 1 + 0 * x 2 + 0 * x 3 = 0 := by
    simpa [systemBC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h0 1
  have e2 : (242 / 50 : ℝ) * x 0 + 0 * x 1 + (41 / 100 : ℝ) * x 2 + 0 * x 3 = 0 := by
    simpa [pow_one, hprod, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h1 0
  have e3 : 0 * x 0 + (489 / 100 : ℝ) * x 1 + 0 * x 2 + (8 / 25 : ℝ) * x 3 = 0 := by
    simpa [pow_one, hprod, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun h1 1
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  have hx3 : x 3 = 0 := by linarith
  ext i; fin_cases i <;> [exact hx0; exact hx1; exact hx2; exact hx3]

/-- Detectability of `(systemBA, systemBC)`. -/
theorem isDetectable_systemB : Matrix.IsDetectable systemBA systemBC :=
  isObservable_systemB.isDetectable

/-- Exact direct-feedthrough matrix
$C B = \begin{bmatrix} 41/50 & 1/50 \\ 1/100 & 31/50 \end{bmatrix}$ on **System-B**. -/
theorem systemBC_mul_systemBB :
    systemBC * systemBB = Matrix.of ![![41 / 50, 1 / 50], ![1 / 100, 31 / 50]] := by
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [systemBC_def, systemBB_def, Matrix.mul_apply, Fin.sum_univ_four]) <;> norm_num

/-- Nonzero direct feedthrough $C B \ne 0$ on **System-B**. -/
theorem systemBC_mul_systemBB_ne_zero : systemBC * systemBB ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [systemBC_mul_systemBB] at h00
  norm_num at h00

/-- Symmetry of `systemBAa`. -/
theorem isSymm_systemBAa : systemBAa.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [systemBAa_def]

/-- Nonsingularity `det(systemBUa) = 5` (`IsUnit systemBUa.det`). -/
theorem isUnit_det_systemBUa : IsUnit systemBUa.det := by
  rw [isUnit_iff_ne_zero, systemBUa_def, Matrix.det_fin_two_of]
  norm_num

/-- **Exact spectral diagonalization of `systemBAa`**:
`systemBAa = systemBUa * diagonal ![3 / 10, 4 / 5] * systemBUa⁻¹`. -/
theorem systemBAa_eq_diagonalization :
    systemBAa = systemBUa * Matrix.diagonal ![3 / 10, 4 / 5] * systemBUa⁻¹ := by
  have hinv : systemBUa⁻¹ = Matrix.of ![![2 / 5, -1 / 5], ![1 / 5, 2 / 5]] :=
    Matrix.inv_eq_right_inv (by
      ext i j
      (fin_cases i <;> fin_cases j <;>
        simp [systemBUa_def, Matrix.mul_apply, Fin.sum_univ_two]) <;> norm_num)
  rw [hinv]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp only [systemBAa_def, systemBUa_def, Matrix.of_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]) <;> norm_num

/-- **Schur stability of `systemBAa`** (`|3/10| < 1` and `|4/5| < 1`). -/
theorem isSchurStable_systemBAa : systemBAa.IsSchurStable :=
  (rectSteinSeries_eq_of_diagonalizable (1 : Matrix (Fin 2) (Fin 2) ℝ)
    isUnit_det_systemBUa isUnit_det_systemBUa systemBAa_eq_diagonalization
    systemBAa_eq_diagonalization
    (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)).1

/-- Positive definiteness of the stationary fake-observation covariance on **System-B**. -/
theorem posDef_attackObsCov_systemB : (attackObsCov systemBAa systemBQa).PosDef :=
  posDef_attackObsCov isSchurStable_systemBAa posDef_systemBQa

/-- **Cross-covariance commutation on System-B**: since `systemBAa` is symmetric and
`systemBQa = 5 • 1`, `systemBAa * Ezz0 = Ezz0 * systemBAaᵀ`, so the true and literal lag-one
cross-covariance and innovation-covariance formulas coincide identically on **System-B**. -/
theorem systemBAa_mul_attackObsCov_comm :
    systemBAa * attackObsCov systemBAa systemBQa =
      attackObsCov systemBAa systemBQa * systemBAaᵀ := by
  set Ezz0 := attackObsCov systemBAa systemBQa
  have hQa : systemBQa = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [systemBQa_def, Matrix.diagonal]
  have hlyap : systemBAa * Ezz0 * systemBAa + (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Ezz0 := by
    have h := attackObsCov_lyapunov isSchurStable_systemBAa systemBQa
    change systemBAa * Ezz0 * systemBAaᵀ + systemBQa = Ezz0 at h
    rwa [isSymm_systemBAa.eq, hQa] at h
  have hsteinL : Matrix.steinLinearMap systemBAaᵀ (systemBAa * Ezz0) = (5 : ℝ) • systemBAa := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, isSymm_systemBAa.eq]
    have hmul := congrArg (systemBAa * ·) hlyap
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at hmul
    exact sub_eq_of_eq_add' (by simpa only [Matrix.mul_assoc, add_comm] using hmul.symm)
  have hsteinR : Matrix.steinLinearMap systemBAaᵀ (Ezz0 * systemBAaᵀ) = (5 : ℝ) • systemBAa := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, isSymm_systemBAa.eq]
    have hmul := congrArg (· * systemBAa) hlyap
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc] at hmul
    exact sub_eq_of_eq_add' (by simpa only [Matrix.mul_assoc, add_comm] using hmul.symm)
  have hT : systemBAaᵀ.IsSchurStable := isSchurStable_systemBAa.transpose
  rw [hT.eq_steinSeries_of_steinLinearMap_eq hsteinL,
    hT.eq_steinSeries_of_steinLinearMap_eq hsteinR]

/-- **Existence and uniqueness of the stabilizing Kalman filter DARE solution on System-B**. -/
theorem existsUnique_isStabilizingFilterDARE_systemB :
    ∃! P : Matrix (Fin 4) (Fin 4) ℝ,
      IsStabilizingFilterDARE systemBA systemBC systemBQ systemBR P :=
  existsUnique_isStabilizingFilterDARE_of_posDef posDef_systemBQ posDef_systemBR
    isDetectable_systemB

/-- **Existence and uniqueness of the stabilizing LQR DARE solution on System-B**. -/
theorem existsUnique_isStabilizingDARE_systemB :
    ∃! S : Matrix (Fin 4) (Fin 4) ℝ,
      Matrix.IsStabilizingDARE systemBA systemBB systemBW systemBU S :=
  existsUnique_isStabilizingDARE_of_posDef posDef_systemBW posDef_systemBU isStabilizable_systemB

/-- **Comprehensive LQG and MIMO Detection Verification on System-B**: there exist unique
stabilizing filter and regulator Riccati solutions `(P, S)` on **System-B** such that closed-loop
LQR stability, Kalman predictor and filtered-error stability, positive definiteness of
`kalmanInnovCov`, `lqgWatermarkWeight`, and `attackObsCov`, strict positivity
`0 < deltaLQG ... Se` for every nonzero positive-semidefinite watermark covariance `Se`, exact
agreement `attackInnovCov = paperAttackInnovCov`, and (whenever `calA` is Schur stable) positive
definiteness of `attackInnovCov`, `normalJointCov`, `attackJointCov`, and `Sγ + npWatermarkCov`,
nonnegativity of the MIMO optimality gap, and innovation-only conditioning dominance hold
simultaneously. -/
theorem systemB_lqg_and_mimo_properties :
    ∃! PS : Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 4) ℝ,
      IsStabilizingFilterDARE systemBA systemBC systemBQ systemBR PS.1 ∧
        Matrix.IsStabilizingDARE systemBA systemBB systemBW systemBU PS.2 ∧
        let P := PS.1
        let S := PS.2
        let K := kalmanFilterGain systemBC systemBR P
        let L := watermarkLqrGain systemBA systemBB systemBU S
        let calA := attackFilterMatrix systemBA systemBB systemBC K L
        let Ezz0 := attackObsCov systemBAa systemBQa
        let Sγ := kalmanInnovCov systemBC systemBR P
        (systemBA + systemBB * L).IsSchurStable ∧
        (systemBA * (1 - K * systemBC)).IsSchurStable ∧
        ((1 - K * systemBC) * systemBA).IsSchurStable ∧
        Sγ.PosDef ∧
        (lqgWatermarkWeight systemBA systemBB L systemBW systemBU).PosDef ∧
        (∀ Se : Matrix (Fin 2) (Fin 2) ℝ, Se.PosSemidef → Se ≠ 0 →
          0 < deltaLQG systemBA systemBB L systemBW systemBU Se) ∧
        (∀ Se : Matrix (Fin 2) (Fin 2) ℝ,
          attackInnovCov systemBA systemBB systemBC K L systemBAa Ezz0 Se =
            paperAttackInnovCov systemBA systemBB systemBC K L systemBAa Ezz0 Se) ∧
        (calA.IsSchurStable → ∀ Se : Matrix (Fin 2) (Fin 2) ℝ, Se.PosDef →
          let Sγ_tilde := attackInnovCov systemBA systemBB systemBC K L systemBAa Ezz0 Se
          Sγ_tilde.PosDef ∧
          (normalJointCov Sγ Se).PosDef ∧
          (attackJointCov systemBC systemBB Sγ_tilde Se).PosDef ∧
          0 ≤ optCusumExpectedKLD Sγ Sγ_tilde systemBQa -
              suboptCusumKLD systemBC systemBB Sγ Sγ_tilde Se ∧
          onlyInnoKLDFormula systemBA systemBB systemBC K L systemBAa systemBQa Se Sγ Sγ_tilde 2 ≤
            optCusumExpectedKLD Sγ Sγ_tilde systemBQa ∧
          (Sγ + npWatermarkCov calA systemBB systemBC Se).PosDef) := by
  obtain ⟨P, hP, hP_uniq⟩ := existsUnique_isStabilizingFilterDARE_systemB
  obtain ⟨S, hS, hS_uniq⟩ := existsUnique_isStabilizingDARE_systemB
  refine ⟨(P, S), ?_, fun ⟨P', S'⟩ hPS' ↦ Prod.ext (hP_uniq P' hPS'.1) (hS_uniq S' hPS'.2.1)⟩
  dsimp only
  set K := kalmanFilterGain systemBC systemBR P
  set L := watermarkLqrGain systemBA systemBB systemBU S
  set calA := attackFilterMatrix systemBA systemBB systemBC K L
  set Ezz0 := attackObsCov systemBAa systemBQa
  set Sγ := kalmanInnovCov systemBC systemBR P
  have hABL : (systemBA + systemBB * L).IsSchurStable := isSchurStable_add_mul_watermarkLqrGain hS
  have hP_psd : P.PosSemidef := (isStabilizingFilterDARE_iff.mp hP).1
  have hSγ_pd : Sγ.PosDef := by
    dsimp only [Sγ]
    rw [← lqrControlHessian_transpose_eq_kalmanInnovCov]
    exact Matrix.posDef_lqrControlHessian systemBCᵀ posDef_systemBR hP_psd
  refine ⟨hP, hS, hABL, (isStabilizingFilterDARE_iff.mp hP).2.2, hP.isSchurStable_one_sub_mul,
    hSγ_pd, posDef_lqgWatermarkWeight hABL posDef_systemBW.posSemidef posDef_systemBU,
    fun Se hSe hSe_ne ↦ deltaLQG_pos_of_posDef_of_ne_zero hABL posDef_systemBW.posSemidef
      posDef_systemBU hSe hSe_ne,
    fun Se ↦ attackInnovCov_eq_paper_of_comm systemBA systemBB systemBC K L Se
      systemBAa_mul_attackObsCov_comm,
    fun hcalA Se hSe ↦ ?_⟩
  set Sγ_tilde := attackInnovCov systemBA systemBB systemBC K L systemBAa Ezz0 Se
  have hsub_Qa := posSemidef_attackInnovCov_sub_Qa (A := systemBA) (B := systemBB) (C := systemBC)
    (K := K) (L := L) hcalA isSchurStable_systemBAa posDef_systemBQa.posSemidef hSe.posSemidef
  have hschur_pd := posDef_attackInnovCov_sub_watermark (A := systemBA) (B := systemBB)
    (C := systemBC) (K := K) (L := L) hcalA isSchurStable_systemBAa posDef_systemBQa hSe.posSemidef
  exact ⟨posDef_attackInnovCov hcalA isSchurStable_systemBAa posDef_systemBQa hSe.posSemidef,
    posDef_normalJointCov hSγ_pd hSe,
    posDef_attackJointCov hschur_pd hSe,
    optCusumExpectedKLD_sub_suboptCusumKLD_nonneg posDef_systemBQa hSγ_pd hsub_Qa,
    onlyInnoKLDFormula_le_optCusumExpectedKLD_of_le_two systemBA systemBB systemBC K L systemBAa
      Sγ_tilde posDef_systemBQa hSγ_pd hSe.posSemidef le_rfl,
    posDef_add_npWatermarkCov systemBB systemBC hSγ_pd hcalA hSe.posSemidef⟩

end SystemB

/-! ### 4. Unconditional Closed-Form Joint MISO and MIMO Main-Theorem Witnesses -/

section ClosedFormJointWitnesses

private lemma not_isSchurStable_diag_three_halves :
    ¬ (Matrix.diagonal ![(3 / 2 : ℝ), 0]).IsSchurStable := by
  intro h
  have h00 : Tendsto (fun k : ℕ ↦ ((Matrix.diagonal ![(3 / 2 : ℝ), 0]) ^ k) 0 0) atTop (𝓝 0) :=
    ((tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp h)) 0 |> tendsto_pi_nhds.mp) 0
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ ((Matrix.diagonal ![(3 / 2 : ℝ), 0]) ^ k) 0 0 := fun k ↦ by
    simp only [Matrix.diagonal_pow, Pi.pow_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    exact one_le_pow₀ (by norm_num)
  linarith [ge_of_tendsto h00 (Eventually.of_forall hge)]

private lemma unstable_fin2_lqr_dare :
    Matrix.IsControllable (Matrix.diagonal ![(3 / 2 : ℝ), 0]) (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (Matrix.diagonal ![(1 / 2 : ℝ), 1]).PosDef ∧
      (Matrix.diagonal ![(2 : ℝ), 1]).PosDef ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.diagonal ![2, 1])⁻¹ =
        Matrix.diagonal ![1 / 3, 1 / 2] ∧
      watermarkLqrGain (Matrix.diagonal ![(3 / 2 : ℝ), 0]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.diagonal ![2, 1]) =
        Matrix.diagonal ![-1, 0] ∧
      Matrix.IsStabilizingDARE (Matrix.diagonal ![(3 / 2 : ℝ), 0]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.diagonal ![1 / 2, 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.diagonal ![2, 1]) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 2, 0]
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hW_pd : W.PosDef := posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num
  have hS_pd : S.PosDef := posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num
  have hctrl : Matrix.IsControllable A I₂ := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro x hx; simpa [I₂] using hx 0
  have h1S_inv : (I₂ + S)⁻¹ = Matrix.diagonal ![1 / 3, 1 / 2] := by
    have hsum : I₂ + S = Matrix.diagonal ![3, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [I₂, S, Matrix.diagonal] <;> norm_num
    rw [hsum, inv_diagonal_fin2 (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hL_eq : watermarkLqrGain A I₂ I₂ S = Matrix.diagonal ![-1, 0] := by
    rw [watermarkLqrGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
    simp only [I₂, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    change -((I₂ + S)⁻¹ * (S * A)) = _
    rw [h1S_inv]; simp only [S, A, Matrix.diagonal_mul_diagonal]
    ext i j; (fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]); norm_num
  refine ⟨hctrl, hW_pd, hS_pd, h1S_inv, hL_eq, Matrix.isStabilizingDARE_iff.mpr ⟨hS_pd.posSemidef,
    ?_, ?_⟩⟩
  · rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
    simp only [Matrix.diagonal_transpose, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + S = I₂ + S from rfl, h1S_inv]
    simp only [Matrix.diagonal_mul_diagonal]
    ext i j; (fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]); norm_num
  · change (A - I₂ * Matrix.lqrGain A I₂ I₂ S).IsSchurStable
    rw [← add_mul_watermarkLqrGain, hL_eq]
    have hcl : A + I₂ * Matrix.diagonal ![-1, 0] = Matrix.diagonal ![1 / 2, 0] := by
      ext i j; (fin_cases i <;> fin_cases j <;> simp [A, I₂, Matrix.diagonal]); norm_num
    rw [hcl]
    exact isSchurStable_of_upperTriangular
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Matrix.diagonal])
      (fun i ↦ by fin_cases i <;> simp; norm_num)

private lemma onlyInnoKLDFormula_two_lt_of_ne {nx np nm : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype np] [Fintype nm] [DecidableEq nm]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (Aa : Matrix nm nm ℝ)
    {Qa Sγ : Matrix nm nm ℝ} (Sγ_tilde : Matrix nm nm ℝ) {Se : Matrix np np ℝ}
    (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) (hSe : Se.PosSemidef)
    (hCB_ne : C * B * Se * Bᵀ * Cᵀ ≠ 0) :
    onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde 2 <
      optCusumExpectedKLD Sγ Sγ_tilde Qa := by
  have hform : onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde 2 =
      optCusumExpectedKLD Sγ Sγ_tilde (onlyInnoCondCov A B C L Aa Qa Se 2) := by
    rw [onlyInnoKLDFormula_def, optCusumExpectedKLD_def]; dsimp only
    rw [onlyInnoCrossMean_of_le_two A B C K L Aa Se le_rfl]; simp
  rw [hform]
  let Scond := onlyInnoCondCov A B C L Aa Qa Se 2
  have hsub : (Scond - Qa).PosSemidef := posSemidef_onlyInnoCondCov_sub A B C L Aa Qa hSe 2
  have hScond_pd : Scond.PosDef := posDef_onlyInnoCondCov A B C L Aa hQa hSe 2
  have hdiff := optCusumExpectedKLD_sub_optCusumExpectedKLD Sγ Sγ_tilde
    hSγ.det_pos.ne' hQa.det_pos.ne' hScond_pd.det_pos.ne'
  have hne : Scond ≠ Qa := by
    intro heq
    have hcond_eq : Scond = Qa + C * B * Se * Bᵀ * Cᵀ := by
      dsimp only [Scond]
      rw [onlyInnoCondCov_def, onlyInnoGramG_def]; dsimp only
      have hemp : Finset.Icc 2 (2 - 1) = ∅ := by decide
      rw [hemp, Finset.sum_empty, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have h0 : C * B * Se * Bᵀ * Cᵀ = Scond - Qa := by rw [hcond_eq, add_sub_cancel_left]
    rw [heq, sub_self] at h0
    exact hCB_ne h0
  have hdet_lt : Qa.det < Scond.det := (det_lt_det_iff_ne_of_sub_posSemidef hQa hsub).mpr hne
  have hlog_pos : 0 < Real.log (Scond.det / Qa.det) :=
    Real.log_pos ((one_lt_div hQa.det_pos).mpr hdet_lt)
  linarith

/-- **Unconditional Joint Open-Loop Unstable MISO Witness**: there exists an explicit controllable,
observable, open-loop unstable MISO plant (`nx = Fin 2`, `np = Fin 2`, `nm = Fin 1`, $C B \ne 0$)
with exact rational stabilizing filter and regulator DARE solutions `(P, S)` and unconditional
Schur stability of `calA` on which **all** MISO and MIMO main-theorem conclusions hold
simultaneously with strict inequalities (`0 < deltaLQG`, `0 < misoAttackGainMz`,
`0 < (misoWatermarkCoreMev * Se).trace`, strict optimality gap
`0 < optCusumExpectedKLD - suboptCusumKLD`, strict innovation-only conditioning gain
`onlyInnoKLDFormula ... 2 < optCusumExpectedKLD`, strict convexity in $\sigma_z^2$, and positive
definite NP detector covariance). -/
theorem exists_miso_openLoopUnstable_joint_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (U : Matrix (Fin 2) (Fin 2) ℝ) (P S : Matrix (Fin 2) (Fin 2) ℝ)
      (Se : Matrix (Fin 2) (Fin 2) ℝ) (ρ σz_sq : ℝ),
      let K := kalmanFilterGain C R P
      let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      let Aa := misoAa ρ
      let Qa := misoQa ρ σz_sq
      let Ezz0 := attackObsCov Aa Qa
      let Sγ := kalmanInnovCov C R P
      let Sγ_tilde := attackInnovCov A B C K L Aa Ezz0 Se
      ¬ A.IsSchurStable ∧
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧ C * B ≠ 0 ∧
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧ Se.PosDef ∧
      IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
      calA.IsSchurStable ∧ Aa.IsSchurStable ∧ |ρ| < 1 ∧ 0 < σz_sq ∧
      0 < deltaLQG A B L W U Se ∧
      0 < misoAttackGainMz A B C K L ρ ∧
      0 < (misoWatermarkCoreMev A B C K L * Se).trace ∧
      optCusumExpectedKLD Sγ Sγ_tilde Qa = misoOptKld A B C K L R P ρ σz_sq Se ∧
      suboptCusumKLD C B Sγ Sγ_tilde Se = misoSuboptKld A B C K L R P ρ σz_sq Se ∧
      0 < optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se ∧
      onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde 2 < optCusumExpectedKLD Sγ Sγ_tilde Qa ∧
      StrictConvexOn ℝ (Ioi 0) (fun s ↦ misoOptKld A B C K L R P ρ s Se) ∧
      StrictConvexOn ℝ (Ioi 0) (fun s ↦ misoSuboptKld A B C K L R P ρ s Se) ∧
      0 < misoOptStealthyVar A B C K L R P ρ ∧
      (Sγ + npWatermarkCov calA B C Se).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 2, 0]
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  refine ⟨A, I₂, C, I₂, I₁, W, I₂, P, S, I₂, 1 / 2, 10, ?_⟩
  dsimp only
  obtain ⟨hctrl, hW_pd, _, _, hL_eq, hdare⟩ := unstable_fin2_lqr_dare
  have hI₂_pd : I₂.PosDef := Matrix.PosDef.one
  have hI₁_pd : I₁.PosDef := Matrix.PosDef.one
  have hP_pd : P.PosDef := posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num
  have hobs : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    have h1 := congrFun (hx 1) 0
    have e0 : x 0 + x 1 = 0 := by
      simpa [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have e1 : (3 / 2 : ℝ) * x 0 = 0 := by
      have hCA : C * A = Matrix.of ![![3 / 2, 0]] := by
        ext i j; fin_cases i; fin_cases j <;>
          simp only [C, A, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
      simpa [pow_one, hCA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext i; fin_cases i <;> [exact hx0; exact hx1]
  have hCB_ne : C * I₂ ≠ 0 := by
    rw [Matrix.mul_one]; intro h; have h0 := congrFun (congrFun h 0) 0; simp [C] at h0
  have hSγ_eq : kalmanInnovCov C I₁ P = (6 : ℝ) • I₁ := by
    rw [kalmanInnovCov_def]
    ext i j; fin_cases i; fin_cases j
    simp only [C, I₁, P, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have hSγ_inv : (kalmanInnovCov C I₁ P)⁻¹ = (6⁻¹ : ℝ) • I₁ := by
    rw [hSγ_eq, matrix_inv_smul_real (by norm_num), inv_one]
  have hK_eq : kalmanFilterGain C I₁ P = Matrix.of ![![2 / 3], ![1 / 6]] := by
    rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, hSγ_inv]
    ext i j
    rw [Subsingleton.elim j 0]
    fin_cases i <;>
      simp only [C, I₁, P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
      norm_num
  have hfdare : IsStabilizingFilterDARE A C I₂ I₁ P := by
    rw [isStabilizingFilterDARE_iff]
    refine ⟨hP_pd.posSemidef, ?_, ?_⟩
    · rw [kalmanCovarianceStep_def, ← kalmanInnovCov_def C I₁ P, hSγ_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [A, C, I₂, I₁, P, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply,
          Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;> norm_num
    · have hfilt : A * (1 - kalmanFilterGain C I₁ P * C) =
          Matrix.of ![![1 / 2, -1], ![0, 0]] := by
        rw [hK_eq]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [A, C, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
            Matrix.diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
      rw [hfilt]
      refine isSchurStable_of_upperTriangular (fun i j hij ↦ ?_) (fun i ↦ ?_)
      · fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i <;> simp; norm_num
  set K := kalmanFilterGain C I₁ P
  set L := watermarkLqrGain A I₂ I₂ S
  set calA := attackFilterMatrix A I₂ C K L
  have hcalA_eq : calA = Matrix.of ![![1 / 6, 0], ![-1 / 12, 0]] := by
    rw [show calA = attackFilterMatrix A I₂ C K L from rfl, attackFilterMatrix_def, hK_eq]
    change (1 - Matrix.of ![![2 / 3], ![1 / 6]] * C) *
      (A + I₂ * watermarkLqrGain A I₂ I₂ S) = _
    rw [show watermarkLqrGain A I₂ I₂ S = Matrix.diagonal ![-1, 0] from hL_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, I₂, C, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hcalA : calA.IsSchurStable := by
    rw [← Matrix.isSchurStable_transpose_iff, hcalA_eq]
    refine isSchurStable_of_upperTriangular (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> simp; norm_num
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hσz : (0 : ℝ) < 10 := by norm_num
  have hAa : (misoAa (1 / 2)).IsSchurStable := isSchurStable_misoAa hρ
  have hQa_pd : (misoQa (1 / 2) 10).PosDef := by
    rw [misoQa_def]; exact Matrix.PosDef.one.smul (by norm_num)
  have hSγ_pd : (kalmanInnovCov C I₁ P).PosDef := by
    rw [hSγ_eq]; exact Matrix.PosDef.one.smul (by norm_num)
  have hSγ_pos : 0 < misoNormalInnovVar C I₁ P := misoNormalInnovVar_pos hP_pd.posSemidef hI₁_pd
  have hEzz0 : attackObsCov (misoAa (1 / 2)) (misoQa (1 / 2) 10) = misoEzz0 10 :=
    attackObsCov_misoAa hρ 10
  have hMev_pos : 0 < (misoWatermarkCoreMev A I₂ C K L * I₂).trace := by
    rw [Matrix.mul_one, misoWatermarkCoreMev_def]
    let F := C * (A + I₂ * L)
    let G := (1 - K * C) * I₂
    have hF : F = Matrix.of ![![1 / 2, 0]] := by
      dsimp only [F]
      rw [show L = Matrix.diagonal ![-1, 0] from hL_eq]
      ext i j; fin_cases i; fin_cases j <;>
        simp only [C, A, I₂, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> norm_num
    have hG : G = Matrix.of ![![1 / 3, -2 / 3], ![-1 / 6, 5 / 6]] := by
      dsimp only [G]; rw [hK_eq, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [C, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] <;> norm_num
    have hFG : F * G = Matrix.of ![![1 / 6, -1 / 3]] := by
      rw [hF, hG]
      ext i j; (fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) <;> norm_num
    have hsub : (misoStateCovEUnit calA A I₂ C L - Fᵀ * F).PosSemidef := by
      rw [misoStateCovEUnit_def]
      have hFtF : (A + I₂ * L)ᵀ * Cᵀ * C * (A + I₂ * L) = Fᵀ * F := by
        dsimp only [F]; simp [Matrix.mul_assoc]
      rw [hFtF]
      exact hcalA.posSemidef_steinSeries_sub_self
        (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)).conjTranspose_mul_mul_same F)
    have hGsub : (Gᵀ * (misoStateCovEUnit calA A I₂ C L - Fᵀ * F) * G).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hsub.conjTranspose_mul_mul_same G
    have htr_nn : 0 ≤ (Gᵀ * (misoStateCovEUnit calA A I₂ C L - Fᵀ * F) * G).trace := by
      rw [Matrix.trace]; exact Finset.sum_nonneg fun i _ ↦ hGsub.diag_nonneg
    have hbase : ((F * G)ᵀ * (F * G)).trace = 5 / 36 := by
      rw [hFG]
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    let X := Gᵀ * misoStateCovEUnit calA A I₂ C L * G
    let Y := Gᵀ * (Fᵀ * F) * G
    have hLHS : I₂ᵀ * (1 - K * C)ᵀ * misoStateCovEUnit calA A I₂ C L * (1 - K * C) * I₂ = X := by
      dsimp only [X, G]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hY : Y = (F * G)ᵀ * (F * G) := by
      rw [Matrix.transpose_mul (M := F) (N := G)]; simp only [Y, Matrix.mul_assoc]
    have hXY : Gᵀ * (misoStateCovEUnit calA A I₂ C L - Fᵀ * F) * G = X - Y := by
      dsimp only [X, Y]; rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hLHS]; rw [hXY, Matrix.trace_sub, hY, hbase] at htr_nn
    linarith
  set Sγ_tilde := attackInnovCov A I₂ C K L (misoAa (1 / 2))
    (attackObsCov (misoAa (1 / 2)) (misoQa (1 / 2) 10)) I₂
  have hgap_pos : 0 < optCusumExpectedKLD (kalmanInnovCov C I₁ P) Sγ_tilde (misoQa (1 / 2) 10) -
      suboptCusumKLD C I₂ (kalmanInnovCov C I₁ P) Sγ_tilde I₂ := by
    have hsub_Qa := posSemidef_attackInnovCov_sub_Qa (A := A) (B := I₂) (C := C) (K := K) (L := L)
      (Aa := misoAa (1 / 2)) (Qa := misoQa (1 / 2) 10) (Se := I₂)
      hcalA hAa hQa_pd.posSemidef hI₂_pd.posSemidef
    rw [optCusumExpectedKLD_sub_suboptCusumKLD_pos_iff hQa_pd hSγ_pd hsub_Qa]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    change (Sγ_tilde - C * I₂ * I₂ * I₂ᵀ * Cᵀ) 0 0 = misoQa (1 / 2) 10 0 0 at h00
    have hS_miso : Sγ_tilde = misoAttackInnovVar A I₂ C K L (1 / 2) 10 I₂ • I₁ := by
      dsimp only [Sγ_tilde]; rw [hEzz0]; exact attackInnovCov_miso hcalA hρ.le 10 I₂
    rw [hS_miso] at h00
    simp only [Matrix.sub_apply, Matrix.smul_apply, I₁, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, misoQa_apply] at h00
    rw [misoAttackInnovVar_sub_direct_eq] at h00
    have hMz_ge := one_sub_sq_le_misoAttackGainMz (A := A) (B := I₂) (C := C) (K := K) (L := L)
      hcalA hρ.le
    nlinarith
  have hCBC_ne : C * I₂ * I₂ * I₂ᵀ * Cᵀ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two,
      C, I₂, Matrix.of_apply, Matrix.zero_apply] at h00
    norm_num at h00
  have hI₂_ne : I₂ ≠ 0 := by
    intro h; have h0 := congrFun (congrFun h 0) 0; simp [I₂] at h0
  refine ⟨not_isSchurStable_diag_three_halves, hctrl, hobs, hCB_ne,
    hI₂_pd, hI₁_pd, hW_pd, hI₂_pd, hI₂_pd, hfdare, hdare, hcalA, hAa, hρ, hσz,
    deltaLQG_pos_of_posDef_of_ne_zero (isSchurStable_add_mul_watermarkLqrGain hdare)
      hW_pd.posSemidef hI₂_pd hI₂_pd.posSemidef hI₂_ne,
    misoAttackGainMz_pos hcalA hρ, hMev_pos,
    by dsimp only [Sγ_tilde]; rw [hEzz0]
       exact (miso_optCusumExpectedKLD_eq I₂ hcalA hρ hσz hSγ_pos).2,
    by dsimp only [Sγ_tilde]; rw [hEzz0]
       exact (miso_suboptCusumKLD_eq hcalA hρ hσz hSγ_pos hI₂_pd.posSemidef).2,
    hgap_pos,
    onlyInnoKLDFormula_two_lt_of_ne A I₂ C K L (misoAa (1 / 2)) Sγ_tilde
      hQa_pd hSγ_pd hI₂_pd.posSemidef hCBC_ne,
    strictConvexOn_misoOptKld_sigmaZSq I₂ hρ hSγ_pos,
    strictConvexOn_misoSuboptKld_sigmaZSq hcalA hρ hSγ_pos hI₂_pd.posSemidef,
    (misoOptKld_min_iff I₂ hcalA hρ hSγ_pos).1,
    posDef_add_npWatermarkCov I₂ C hSγ_pd hcalA hI₂_pd.posSemidef⟩

/-- **Unconditional Joint Open-Loop Unstable Two-Output MIMO Witness**: there exists an explicit
controllable, observable, open-loop unstable two-output MIMO plant (`nx = Fin 2`, `np = Fin 2`,
`nm = Fin 2`, $C B \ne 0$) with exact rational stabilizing filter and regulator DARE solutions
`(P, S)` driven by **System-B**'s non-diagonal two-sensor deception attack `(systemBAa, systemBQa)`
such that `calA` and `Aa` are unconditionally Schur stable and diagonalizable, `Aa` is
non-diagonal, the closed-form Sylvester cross-covariance formula holds, `normalJointCov`,
`attackJointCov`, and `Sγ + npWatermarkCov` are positive definite, `0 < deltaLQG`, the MIMO
optimality gap is strictly positive (`0 < optCusumExpectedKLD - suboptCusumKLD`), and the
innovation-only conditioning gain is strictly positive
(`onlyInnoKLDFormula ... 2 < optCusumExpectedKLD`). -/
theorem exists_mimo_openLoopUnstable_joint_witness :
    ∃ (A B C Q R W U P S Aa Ua U_calA Qa Se : Matrix (Fin 2) (Fin 2) ℝ)
      (μ_calA μ_a : Fin 2 → ℝ),
      let K := kalmanFilterGain C R P
      let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      let Ezz0 := attackObsCov Aa Qa
      let Sγ := kalmanInnovCov C R P
      let Sγ_tilde := attackInnovCov A B C K L Aa Ezz0 Se
      ¬ A.IsSchurStable ∧
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧ C * B ≠ 0 ∧
      Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧ Qa.PosDef ∧ Se.PosDef ∧
      IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
      calA.IsSchurStable ∧ Aa.IsSchurStable ∧ Aa ≠ Matrix.diagonal μ_a ∧
      IsUnit U_calA.det ∧ IsUnit Ua.det ∧
      calA = U_calA * Matrix.diagonal μ_calA * U_calA⁻¹ ∧
      Aa = Ua * Matrix.diagonal μ_a * Ua⁻¹ ∧
      (∀ i, |μ_calA i| < 1) ∧ (∀ j, |μ_a j| < 1) ∧
      attackStateObsCrossCov calA K Aa Ezz0 =
        U_calA * sylvesterDiagCore (U_calA⁻¹ * K * Ua) μ_calA μ_a * Ua⁻¹ * Aa * Ezz0 ∧
      Sγ_tilde = paperAttackInnovCov A B C K L Aa Ezz0 Se ∧
      (normalJointCov Sγ Se).PosDef ∧ (attackJointCov C B Sγ_tilde Se).PosDef ∧
      0 < deltaLQG A B L W U Se ∧
      0 < optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se ∧
      onlyInnoKLDFormula A B C K L Aa Qa Se Sγ Sγ_tilde 2 < optCusumExpectedKLD Sγ Sγ_tilde Qa ∧
      (Sγ + npWatermarkCov calA B C Se).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 2, 0]
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let μ_calA : Fin 2 → ℝ := ![1 / 6, 0]
  let μ_a : Fin 2 → ℝ := ![3 / 10, 4 / 5]
  refine ⟨A, I₂, I₂, Q, I₂, Q, I₂, P, P, systemBAa, systemBUa, I₂, systemBQa, I₂,
    μ_calA, μ_a, ?_⟩
  dsimp only
  obtain ⟨hctrl, hQ_pd, hP_pd, h1P_inv, hL_eq, hdare⟩ := unstable_fin2_lqr_dare
  have hI₂_pd : I₂.PosDef := Matrix.PosDef.one
  have hAT : Aᵀ = A := Matrix.isSymm_diagonal _
  have hobs : Matrix.IsObservable A I₂ := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx; simpa [I₂] using hx 0
  have hI₂_ne : I₂ ≠ 0 := by
    intro h; have h0 := congrFun (congrFun h 0) 0; simp [I₂] at h0
  have hP1_inv : (P + I₂)⁻¹ = Matrix.diagonal ![1 / 3, 1 / 2] := by
    rw [add_comm]; exact h1P_inv
  have hK_eq : kalmanFilterGain I₂ I₂ P = Matrix.diagonal ![2 / 3, 1 / 2] := by
    rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, kalmanInnovCov_def]
    simp only [I₂, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    change P * (P + I₂)⁻¹ = _
    rw [hP1_inv]; simp only [P, Matrix.diagonal_mul_diagonal]
    ext i j; (fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]); norm_num
  have hfdare : IsStabilizingFilterDARE A I₂ Q I₂ P := by
    rw [isStabilizingFilterDARE_iff_isStabilizingDARE_transpose Matrix.isSymm_one, hAT,
      show I₂ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [I₂]]
    exact hdare
  set K := kalmanFilterGain I₂ I₂ P
  set L := watermarkLqrGain A I₂ I₂ P
  set calA := attackFilterMatrix A I₂ I₂ K L
  set Ezz0 := attackObsCov systemBAa systemBQa
  set Sγ := kalmanInnovCov I₂ I₂ P
  set Sγ_tilde := attackInnovCov A I₂ I₂ K L systemBAa Ezz0 I₂
  have hcalA_eq : calA = Matrix.diagonal μ_calA := by
    rw [show calA = attackFilterMatrix A I₂ I₂ K L from rfl, attackFilterMatrix_def, hK_eq,
      show L = Matrix.diagonal ![-1, 0] from hL_eq]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [A, I₂, μ_calA, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  have hcalA_diag : calA = I₂ * Matrix.diagonal μ_calA * I₂⁻¹ := by simp [hcalA_eq, I₂]
  have hI₂_det : IsUnit I₂.det := by simp [I₂]
  have hμ_calA : ∀ i, |μ_calA i| < 1 := fun i ↦ by fin_cases i <;> simp [μ_calA]; norm_num
  have hμ_a : ∀ j, |μ_a j| < 1 := fun j ↦ by fin_cases j <;> simp [μ_a] <;> norm_num
  have hcalA : calA.IsSchurStable :=
    (rectSteinSeries_eq_of_diagonalizable I₂ hI₂_det isUnit_det_systemBUa
      hcalA_diag systemBAa_eq_diagonalization hμ_calA hμ_a).1
  have hAa_nondiag : systemBAa ≠ Matrix.diagonal μ_a := by
    intro h; have h01 := congrFun (congrFun h 0) 1
    simp [systemBAa_def, Matrix.diagonal] at h01
  have hSγ_pd : Sγ.PosDef := by
    dsimp only [Sγ]
    rw [← lqrControlHessian_transpose_eq_kalmanInnovCov]
    exact Matrix.posDef_lqrControlHessian I₂ᵀ hI₂_pd hP_pd.posSemidef
  have hsub_Qa := posSemidef_attackInnovCov_sub_Qa (A := A) (B := I₂) (C := I₂) (K := K) (L := L)
    hcalA isSchurStable_systemBAa posDef_systemBQa.posSemidef hI₂_pd.posSemidef
  have hschur_pd := posDef_attackInnovCov_sub_watermark (A := A) (B := I₂) (C := I₂) (K := K)
    (L := L) hcalA isSchurStable_systemBAa posDef_systemBQa hI₂_pd.posSemidef
  have hgap_pos : 0 < optCusumExpectedKLD Sγ Sγ_tilde systemBQa -
      suboptCusumKLD I₂ I₂ Sγ Sγ_tilde I₂ := by
    rw [optCusumExpectedKLD_sub_suboptCusumKLD_pos_iff posDef_systemBQa hSγ_pd hsub_Qa]
    intro heq
    let F : Matrix (Fin 2) (Fin 2) ℝ := I₂ * (A + I₂ * L)
    let G : Matrix (Fin 2) (Fin 2) ℝ := (1 - K * I₂) * I₂
    let G0 : Matrix (Fin 2) (Fin 2) ℝ := (1 - K * I₂) * I₂ * I₂ * I₂ᵀ * (1 - K * I₂)ᵀ
    let Sxz := attackStateCovZ calA K systemBAa Ezz0
    let Exz := attackStateObsCrossCov calA K systemBAa Ezz0
    let Sxe := attackStateCovE calA I₂ I₂ K I₂
    let Zrem := F * Sxz * Fᵀ - F * Exz - (F * Exz)ᵀ + (Ezz0 - systemBQa)
    have hZrem_eq : Zrem =
        attackInnovCov A I₂ I₂ K L systemBAa Ezz0 (0 : Matrix (Fin 2) (Fin 2) ℝ) -
          I₂ * I₂ * (0 : Matrix (Fin 2) (Fin 2) ℝ) * I₂ᵀ * I₂ᵀ - systemBQa := by
      dsimp only [Zrem, F, Sxz, Exz]
      rw [attackInnovCov_def]; dsimp only
      have hSxe0 : attackStateCovE calA I₂ I₂ K (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
        rw [attackStateCovE_def]; simp [Matrix.steinSeries_def]
      rw [hSxe0]; simp only [Matrix.mul_zero, Matrix.zero_mul]; abel
    have hZrem_psd : Zrem.PosSemidef := hZrem_eq ▸
      posSemidef_attackInnovCov_sub_Qa (A := A) (B := I₂) (C := I₂) (K := K) (L := L)
        hcalA isSchurStable_systemBAa posDef_systemBQa.posSemidef Matrix.PosSemidef.zero
    have hG0_eq : G0 = G * I₂ * Gᴴ := by
      dsimp only [G0, G]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hSxe_sub : (Sxe - G0).PosSemidef := by
      rw [show Sxe = attackStateCovE calA I₂ I₂ K I₂ from rfl, attackStateCovE_def]
      exact hcalA.transpose.posSemidef_steinSeries_sub_self (by
        change G0.PosSemidef; rw [hG0_eq]; exact hI₂_pd.posSemidef.mul_mul_conjTranspose_same G)
    have hFSxe_sub : (F * (Sxe - G0) * Fᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial F]
      exact hSxe_sub.mul_mul_conjTranspose_same F
    have hF_eq : F = Matrix.diagonal ![1 / 2, 0] := by
      dsimp only [F]; rw [show L = Matrix.diagonal ![-1, 0] from hL_eq]
      ext i j; (fin_cases i <;> fin_cases j <;> simp [A, I₂, Matrix.diagonal]); norm_num
    have hG0_diag : G0 = Matrix.diagonal ![1 / 9, 1 / 4] := by
      rw [hG0_eq, Matrix.conjTranspose_eq_transpose_of_trivial]; dsimp only [G]; rw [hK_eq]
      ext i j
      (fin_cases i <;> fin_cases j <;>
        simp [I₂, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]) <;> norm_num
    have h00_base : (F * G0 * Fᵀ) 0 0 = 1 / 36 := by
      rw [hF_eq, hG0_diag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      simp [Matrix.diagonal]; norm_num
    have h00_Sxe : 1 / 36 ≤ (F * Sxe * Fᵀ) 0 0 := by
      have hnn := hFSxe_sub.diag_nonneg (i := 0)
      change 0 ≤ (F * (Sxe - G0) * Fᵀ) 0 0 at hnn
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, h00_base] at hnn
      linarith
    have h00_Z : 0 ≤ Zrem 0 0 := hZrem_psd.diag_nonneg (i := 0)
    have htot : (Sγ_tilde - I₂ * I₂ * I₂ * I₂ᵀ * I₂ᵀ - systemBQa) 0 0 =
        Zrem 0 0 + (F * Sxe * Fᵀ) 0 0 := by
      have hm : Sγ_tilde - I₂ * I₂ * I₂ * I₂ᵀ * I₂ᵀ - systemBQa = Zrem + F * Sxe * Fᵀ := by
        dsimp only [Sγ_tilde, Zrem, F, Sxz, Exz, Sxe]; rw [attackInnovCov_def]; dsimp only; abel
      rw [hm, Matrix.add_apply]
    have hzero : (Sγ_tilde - I₂ * I₂ * I₂ * I₂ᵀ * I₂ᵀ - systemBQa) 0 0 = 0 := by
      rw [heq, sub_self, Matrix.zero_apply]
    linarith
  have hCBC_ne : I₂ * I₂ * I₂ * I₂ᵀ * I₂ᵀ ≠ 0 := by
    simp [I₂, hI₂_ne]
  exact ⟨not_isSchurStable_diag_three_halves, hctrl, hobs, by simp [I₂, hI₂_ne],
    hQ_pd, hI₂_pd, hQ_pd, hI₂_pd, posDef_systemBQa, hI₂_pd, hfdare, hdare,
    hcalA, isSchurStable_systemBAa, hAa_nondiag, hI₂_det, isUnit_det_systemBUa,
    hcalA_diag, systemBAa_eq_diagonalization, hμ_calA, hμ_a,
    attackStateObsCrossCov_eq_paper_diag_of_comm K hI₂_det isUnit_det_systemBUa
      hcalA_diag systemBAa_eq_diagonalization hμ_calA hμ_a systemBAa_mul_attackObsCov_comm,
    attackInnovCov_eq_paper_of_comm A I₂ I₂ K L I₂ systemBAa_mul_attackObsCov_comm,
    posDef_normalJointCov hSγ_pd hI₂_pd,
    posDef_attackJointCov hschur_pd hI₂_pd,
    deltaLQG_pos_of_posDef_of_ne_zero (isSchurStable_add_mul_watermarkLqrGain hdare)
      hQ_pd.posSemidef hI₂_pd hI₂_pd.posSemidef hI₂_ne,
    hgap_pos,
    onlyInnoKLDFormula_two_lt_of_ne A I₂ I₂ K L systemBAa Sγ_tilde
      posDef_systemBQa hSγ_pd hI₂_pd.posSemidef hCBC_ne,
    posDef_add_npWatermarkCov I₂ I₂ hSγ_pd hcalA hI₂_pd.posSemidef⟩

end ClosedFormJointWitnesses

end Papers.arxiv_2101_01466

end
