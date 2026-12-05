module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2103_08871.ChannelMoments
public import Papers.arxiv_2103_08871.PhaseOptimization
public import Papers.arxiv_2103_08871.SystemModel.Scattering

/-!
# Downlink Achievable Rate Analysis under MRT and AQNM

This module formalizes Section III of Dai, Wang, Pan, Zhi, Ren, and Wang (`arXiv:2103.08871v2`)
and connects the closed-form sum achievable rate directly to the Section IV phase-shift
optimization and adaptive particle swarm optimization (PSO) framework:

1. **Maximum Ratio Transmission (MRT) precoding**: the cascaded Gram trace
   $\Gamma = \mathrm{Tr}(\mathbf{F}^H \mathbf{F})$ (`cascadedGramTrace`) and normalized MRT
   precoder $\mathbf{W} = \mathbf{F} / \sqrt{\Gamma}$ (`mrtPrecodingMatrix`), with unit total
   transmit power $\mathrm{Tr}(\mathbf{W}^H \mathbf{W}) = 1$ whenever $\mathbf{F} \neq 0$.
2. **Instantaneous and channel-conditioned SINR**: equivalence between the precoder-vector SINR and
   the trace-cleared MRT SINR (`instantaneousSINR_mrtPrecodingMatrix_eq`), conditional second
   moment of the AQNM quantization noise (`integral_aqnmQuantNoise_quadraticForm`), second moment of
   the AWGN vector (`integral_awgn_norm_sq`), and the channel-conditioned SINR (`conditionalSINR`)
   with nonnegativity and linear SNR upper bound.
3. **Ergodic achievable rate and sum rate**: $L^1$ integrability of
   $\log_2(1 + \gamma_k(\mathbf{F}))$ under proper complex Gaussian Rician scattering
   (`integrable_ergodicUserRate_integrand`), together with `ergodicUserRate` and `ergodicSumRate`.
4. **Mullen--Zhang rate approximation and closed-form Theorem 1**: exact identification of the
   expectation-ratio approximation (`mullenZhangApproxUserRate`, `mullenZhangApproxSumRate`) with
   the closed-form analytical rate (`closedFormUserRate`, `closedFormSumRate`) built from
   `signalPowerTerm`, `interferencePowerTerm`, `dacNoisePowerTerm`, and `awgnNoiseTerm`.
5. **Phase continuity and PSO specialization**: continuity of `closedFormUserRate` and
   `closedFormSumRate` in $\bm{\theta} \in \mathbb{R}^N$, existence of global maximizers on both
   continuous ($\mathcal{F}_1$) and discrete ($\mathcal{F}_2$) phase sets, and monotone ascent of
   adaptive-inertia PSO on `closedFormSumRate`.

## Main declarations

* `Papers.arxiv_2103_08871.cascadedGramTrace` and
  `Papers.arxiv_2103_08871.mrtPrecodingMatrix`.
* `Papers.arxiv_2103_08871.instantaneousSINR`,
  `Papers.arxiv_2103_08871.mrtInstantaneousSINR`,
  `Papers.arxiv_2103_08871.instantaneousSINR_mrtPrecodingMatrix_eq`,
  `Papers.arxiv_2103_08871.integral_aqnmQuantNoise_quadraticForm`,
  `Papers.arxiv_2103_08871.integral_awgn_norm_sq`, and
  `Papers.arxiv_2103_08871.conditionalSINR`.
* `Papers.arxiv_2103_08871.integrable_ergodicUserRate_integrand`,
  `Papers.arxiv_2103_08871.ergodicUserRate`, and
  `Papers.arxiv_2103_08871.ergodicSumRate`.
* `Papers.arxiv_2103_08871.signalPowerTerm`,
  `Papers.arxiv_2103_08871.interferencePowerTerm`,
  `Papers.arxiv_2103_08871.dacQuantNoiseCoeff`,
  `Papers.arxiv_2103_08871.dacNoisePowerTerm`, and
  `Papers.arxiv_2103_08871.awgnNoiseTerm`.
* `Papers.arxiv_2103_08871.mullenZhangApproxUserRate`,
  `Papers.arxiv_2103_08871.closedFormSINR`,
  `Papers.arxiv_2103_08871.closedFormUserRate`,
  `Papers.arxiv_2103_08871.closedFormSumRate`,
  `Papers.arxiv_2103_08871.mullenZhangApproxUserRate_eq_closedFormUserRate`, and
  `Papers.arxiv_2103_08871.canonical_mullenZhangApproxUserRate_eq_closedFormUserRate`.
* `Papers.arxiv_2103_08871.continuous_closedFormSumRate`,
  `Papers.arxiv_2103_08871.exists_isMaxOn_closedFormSumRate_continuousPhaseSet`,
  `Papers.arxiv_2103_08871.exists_isMaxOn_closedFormSumRate_discretePhaseSet`,
  `Papers.arxiv_2103_08871.isMaxOn_closedFormSumRate_discretePhaseSet_le_of_le`,
  `Papers.arxiv_2103_08871.isMaxOn_closedFormSumRate_discretePhaseSet_le_continuousPhaseSet`,
  `Papers.arxiv_2103_08871.monotone_adaptivePSO_closedFormSumRate`, and
  `Papers.arxiv_2103_08871.monotone_unclampedAdaptivePSO_closedFormSumRate`.

## Source correspondence

* Eq. (10) (Section III, MRT precoding matrix $\mathbf{W} = \mathbf{F} / \sqrt{\Gamma}$):
  `cascadedGramTrace`, `mrtPrecodingMatrix`, and `trace_conjTranspose_mul_mrtPrecodingMatrix`.
* Eq. (11) (Section III, user SINR $\gamma_k$): `instantaneousSINR`, `mrtInstantaneousSINR`,
  `instantaneousSINR_mrtPrecodingMatrix_eq`, `integral_aqnmQuantNoise_quadraticForm`,
  `integral_awgn_norm_sq`, and `conditionalSINR`.
* Eq. (12) (``) & Eq. (13) ($R_k$ and $R_{\mathrm{sum}}$):
  `integrable_ergodicUserRate_integrand`, `ergodicUserRate`, and `ergodicSumRate`.
* Theorem 1, Eq. (14) (``), Eqs. (15)–(18) (``,
  ``, ``, ``), and Eq. (19)
  (``): `signalPowerTerm`, `interferencePowerTerm`, `dacNoisePowerTerm`,
  `awgnNoiseTerm`, `mullenZhangApproxUserRate`, `closedFormUserRate`, `closedFormSumRate`,
  `mullenZhangApproxUserRate_eq_closedFormUserRate`, and
  `mullenZhangApproxSumRate_eq_closedFormSumRate`.
* Section IV, Eq. (24) (``) and Algorithm 2 (`alg:AAP`) for Theorem 1:
  `continuous_closedFormSumRate`, `exists_isMaxOn_closedFormSumRate_continuousPhaseSet`,
  `exists_isMaxOn_closedFormSumRate_discretePhaseSet`,
  `isMaxOn_closedFormSumRate_discretePhaseSet_le_of_le`,
  `isMaxOn_closedFormSumRate_discretePhaseSet_le_continuousPhaseSet`,
  `monotone_adaptivePSO_closedFormSumRate`, and
  `monotone_unclampedAdaptivePSO_closedFormSumRate`.

## Formalization notes

* In the first line of Eq. (11) (`IRS-DAC.tex:315–320`, `arXiv:2103.08871v2`), the interference
  sum writes $|\mathbf{f}_k^H \mathbf{f}_i|^2$ in place of $|\mathbf{f}_k^H \mathbf{w}_i|^2$
  while keeping $|\mathbf{f}_k^H \mathbf{w}_k|^2$ in the numerator before clearing
  $\Gamma = \mathrm{Tr}(\mathbf{F}^H \mathbf{F})$ on line 320 (`instantaneousSINR`,
  `mrtInstantaneousSINR`).
* The closed-form polynomials in Eqs. (15)–(17) (``, ``,
  ``, `IRS-DAC.tex:363–411`, `arXiv:2103.08871v2`) are formalized via
  `signalPowerTerm`, `interferencePowerTerm`, and `dacNoisePowerTerm` using their exact Rician
  proper complex Gaussian coefficients from `ChannelMoments.lean` (reconciling Eq. (15)'s
  $K_G^2$ for $K_k^2$, Eq. (16)'s $|\psi_k|^2$ and
  $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i^H|^2$, and Eq. (17)/Eq. (20)'s omitted cross-user
  covariance terms); see `Papers/arxiv_2103_08871/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix Topology

/-! ### Cascaded Gram Trace and MRT Precoding Matrix -/

/-- Real trace `Γ = Re(Tr(Fᴴ F)) = ∑ k, ∑ m, ‖F_{mk}‖ ^ 2` of the cascaded channel Gram
matrix. -/
def cascadedGramTrace {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  ((Fᴴ * F).trace).re

/-- Definitional unfolding of `cascadedGramTrace`. -/
theorem cascadedGramTrace_def {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) :
    cascadedGramTrace F = ((Fᴴ * F).trace).re := by
  rfl

/-- Entrywise squared-Frobenius-norm expansion of `cascadedGramTrace`. -/
theorem cascadedGramTrace_eq_sum {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) :
    cascadedGramTrace F = ∑ k : Fin K, ∑ m : Fin M, ‖F m k‖ ^ 2 := by
  have h1 : (Fᴴ * F).trace = ∑ k : Fin K, ∑ m : Fin M, ((‖F m k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [cascadedGramTrace_def, h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Complex.ofReal_re _

/-- `cascadedGramTrace F` is nonnegative for every matrix `F`. -/
theorem cascadedGramTrace_nonneg {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) :
    0 ≤ cascadedGramTrace F := by
  rw [cascadedGramTrace_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Each column's squared Euclidean norm is bounded above by `cascadedGramTrace F`. -/
theorem col_norm_sq_le_cascadedGramTrace {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    (∑ m : Fin M, ‖F m k‖ ^ 2) ≤ cascadedGramTrace F := by
  rw [cascadedGramTrace_eq_sum]
  exact Finset.single_le_sum (f := fun i : Fin K ↦ ∑ m : Fin M, ‖F m i‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

/-- `cascadedGramTrace F = 0` if and only if `F = 0`. -/
@[simp]
theorem cascadedGramTrace_eq_zero_iff {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) :
    cascadedGramTrace F = 0 ↔ F = 0 := by
  rw [cascadedGramTrace_eq_sum]
  constructor
  · intro h0
    ext m k
    have hk : ∑ m' : Fin M, ‖F m' k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0 k (Finset.mem_univ k)
    have hm : ‖F m k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hk m (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  · rintro rfl
    simp

/-- The Gram trace of the zero matrix is zero. -/
@[simp]
theorem cascadedGramTrace_zero {M K : ℕ} :
    cascadedGramTrace (0 : Matrix (Fin M) (Fin K) ℂ) = 0 :=
  (cascadedGramTrace_eq_zero_iff 0).mpr rfl

/-- `0 < cascadedGramTrace F` if and only if `F ≠ 0`. -/
theorem cascadedGramTrace_pos_iff {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) :
    0 < cascadedGramTrace F ↔ F ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    simp at h
  · intro h
    exact lt_of_le_of_ne (cascadedGramTrace_nonneg F)
      (Ne.symm ((cascadedGramTrace_eq_zero_iff F).not.mpr h))

/-- Normalized Maximum Ratio Transmission (MRT) precoding matrix `W = (1 / √Γ) • F`. -/
def mrtPrecodingMatrix {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  ((1 / Real.sqrt (cascadedGramTrace F) : ℝ) : ℂ) • F

/-- Definitional unfolding of `mrtPrecodingMatrix`. -/
theorem mrtPrecodingMatrix_def {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) :
    mrtPrecodingMatrix F = ((1 / Real.sqrt (cascadedGramTrace F) : ℝ) : ℂ) • F := by
  rfl

/-- Entry evaluation of `mrtPrecodingMatrix`. -/
@[simp]
theorem mrtPrecodingMatrix_apply {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ)
    (m : Fin M) (k : Fin K) :
    mrtPrecodingMatrix F m k =
      ((1 / Real.sqrt (cascadedGramTrace F) : ℝ) : ℂ) * F m k := by
  rfl

/-- Whenever `F ≠ 0`, `mrtPrecodingMatrix F` has unit total Frobenius power
`Re(Tr(Wᴴ W)) = 1`. -/
theorem trace_conjTranspose_mul_mrtPrecodingMatrix {M K : ℕ} {F : Matrix (Fin M) (Fin K) ℂ}
    (hF : F ≠ 0) :
    (((mrtPrecodingMatrix F)ᴴ * mrtPrecodingMatrix F).trace).re = 1 := by
  have hpos : 0 < cascadedGramTrace F := (cascadedGramTrace_pos_iff F).mpr hF
  rw [← cascadedGramTrace_def (mrtPrecodingMatrix F), cascadedGramTrace_eq_sum]
  have hterm (k : Fin K) (m : Fin M) :
      ‖mrtPrecodingMatrix F m k‖ ^ 2 = (1 / cascadedGramTrace F) * ‖F m k‖ ^ 2 := by
    rw [mrtPrecodingMatrix_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, one_div, inv_pow,
      Real.sq_sqrt hpos.le, one_div]
  simp_rw [hterm, ← Finset.mul_sum, ← cascadedGramTrace_eq_sum]
  exact one_div_mul_cancel hpos.ne'

/-! ### Instantaneous and Channel-Conditioned SINR -/

/-- Instantaneous per-user SINR expressed in terms of a general precoding matrix `W`,
quantization noise realization `n_q`, and AWGN realization `n_k`. -/
def instantaneousSINR {M K : ℕ} (P α : ℝ) (F : Matrix (Fin M) (Fin K) ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) (n_q : Fin M → ℂ) (n_k : ℂ) (k : Fin K) : ℝ :=
  let f_k : Fin M → ℂ := fun m ↦ F m k
  (α ^ 2 * P * ‖star f_k ⬝ᵥ (fun m ↦ W m k)‖ ^ 2) /
    (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k, ‖star f_k ⬝ᵥ (fun m ↦ W m i)‖ ^ 2 +
      P * ‖star f_k ⬝ᵥ n_q‖ ^ 2 + ‖n_k‖ ^ 2)

/-- Definitional unfolding of `instantaneousSINR`. -/
theorem instantaneousSINR_def {M K : ℕ} (P α : ℝ) (F : Matrix (Fin M) (Fin K) ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) (n_q : Fin M → ℂ) (n_k : ℂ) (k : Fin K) :
    instantaneousSINR P α F W n_q n_k k =
      let f_k : Fin M → ℂ := fun m ↦ F m k
      (α ^ 2 * P * ‖star f_k ⬝ᵥ (fun m ↦ W m k)‖ ^ 2) /
        (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k, ‖star f_k ⬝ᵥ (fun m ↦ W m i)‖ ^ 2 +
          P * ‖star f_k ⬝ᵥ n_q‖ ^ 2 + ‖n_k‖ ^ 2) := by
  rfl

/-- Trace-cleared instantaneous per-user SINR under MRT precoding. -/
def mrtInstantaneousSINR {M K : ℕ} (P α : ℝ) (F : Matrix (Fin M) (Fin K) ℂ)
    (n_q : Fin M → ℂ) (n_k : ℂ) (k : Fin K) : ℝ :=
  let f_k : Fin M → ℂ := fun m ↦ F m k
  let T_r : ℝ := cascadedGramTrace F
  (α ^ 2 * P * (∑ m : Fin M, ‖f_k m‖ ^ 2) ^ 2) /
    (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k, ‖star f_k ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 +
      P * T_r * ‖star f_k ⬝ᵥ n_q‖ ^ 2 + T_r * ‖n_k‖ ^ 2)

/-- Definitional unfolding of `mrtInstantaneousSINR`. -/
theorem mrtInstantaneousSINR_def {M K : ℕ} (P α : ℝ) (F : Matrix (Fin M) (Fin K) ℂ)
    (n_q : Fin M → ℂ) (n_k : ℂ) (k : Fin K) :
    mrtInstantaneousSINR P α F n_q n_k k =
      let f_k : Fin M → ℂ := fun m ↦ F m k
      let T_r : ℝ := cascadedGramTrace F
      (α ^ 2 * P * (∑ m : Fin M, ‖f_k m‖ ^ 2) ^ 2) /
        (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k, ‖star f_k ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 +
          P * T_r * ‖star f_k ⬝ᵥ n_q‖ ^ 2 + T_r * ‖n_k‖ ^ 2) := by
  rfl

/-- Substituting `W = mrtPrecodingMatrix F` into `instantaneousSINR` yields
`mrtInstantaneousSINR` identically for every channel matrix `F`. -/
theorem instantaneousSINR_mrtPrecodingMatrix_eq {M K : ℕ} (P α : ℝ)
    (F : Matrix (Fin M) (Fin K) ℂ) (n_q : Fin M → ℂ) (n_k : ℂ) (k : Fin K) :
    instantaneousSINR P α F (mrtPrecodingMatrix F) n_q n_k k =
      mrtInstantaneousSINR P α F n_q n_k k := by
  by_cases hF : F = 0
  · subst hF
    simp [instantaneousSINR, mrtInstantaneousSINR]
  · have hpos : 0 < cascadedGramTrace F := (cascadedGramTrace_pos_iff F).mpr hF
    have hTne : cascadedGramTrace F ≠ 0 := hpos.ne'
    let f_k : Fin M → ℂ := fun m ↦ F m k
    have hcol (i : Fin K) :
        ‖star f_k ⬝ᵥ (fun m ↦ mrtPrecodingMatrix F m i)‖ ^ 2 =
          (1 / cascadedGramTrace F) * ‖star f_k ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 := by
      have hdot :
          star f_k ⬝ᵥ (fun m ↦ mrtPrecodingMatrix F m i) =
            ((1 / Real.sqrt (cascadedGramTrace F) : ℝ) : ℂ) *
              (star f_k ⬝ᵥ (fun m ↦ F m i)) := by
        simp only [dotProduct, mrtPrecodingMatrix_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      rw [hdot, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        one_div, inv_pow, Real.sq_sqrt hpos.le, one_div]
    have hself : ‖star f_k ⬝ᵥ f_k‖ ^ 2 = (∑ m : Fin M, ‖f_k m‖ ^ 2) ^ 2 := by
      have h1 : star f_k ⬝ᵥ f_k = ((∑ m : Fin M, ‖f_k m‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    dsimp only [instantaneousSINR, mrtInstantaneousSINR]
    change (α ^ 2 * P * ‖star f_k ⬝ᵥ (fun m ↦ mrtPrecodingMatrix F m k)‖ ^ 2) /
        (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
            ‖star f_k ⬝ᵥ (fun m ↦ mrtPrecodingMatrix F m i)‖ ^ 2 +
          P * ‖star f_k ⬝ᵥ n_q‖ ^ 2 + ‖n_k‖ ^ 2) = _
    simp_rw [hcol]
    rw [show (fun m ↦ F m k) = f_k from rfl, hself, ← Finset.mul_sum]
    dsimp only [f_k]
    field_simp [hTne]

/-- Conditional expectation of the squared quantization noise projection `‖f_kᴴ n_q‖ ^ 2` under
`n_q ~ CN(0, aqnmQuantCov α W)` equals the quadratic form `(f_kᴴ R_{n_q n_q} f_k).re`. -/
theorem integral_aqnmQuantNoise_quadraticForm {M K : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (W : Matrix (Fin M) (Fin K) ℂ) (f_k : Fin M → ℂ) :
    ∫ n_q, ‖star f_k ⬝ᵥ n_q‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (aqnmQuantCov α W) =
      (star f_k ⬝ᵥ (aqnmQuantCov α W *ᵥ f_k)).re := by
  let R := aqnmQuantCov α W
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) R
  have hR : R.PosSemidef := posSemidef_aqnmQuantCov hα₀ hα₁ W
  let term : Fin M → Fin M → (Fin M → ℂ) → ℂ := fun m₁ m₂ n_q ↦
    (star (f_k m₁) * f_k m₂) * (n_q m₁ * star (n_q m₂))
  have hterm (m₁ m₂ : Fin M) : Integrable (term m₁ m₂) μ :=
    (integrable_mul_conj_eval_properComplexGaussian 0 R m₁ m₂).const_mul _
  have hsum₂ (m₁ : Fin M) : Integrable (fun n_q ↦ ∑ m₂, term m₁ m₂ n_q) μ :=
    integrable_finsetSum Finset.univ fun m₂ _ ↦ hterm m₁ m₂
  have hsum₁ : Integrable (fun n_q ↦ ∑ m₁, ∑ m₂, term m₁ m₂ n_q) μ :=
    integrable_finsetSum Finset.univ fun m₁ _ ↦ hsum₂ m₁
  have hexp : (fun n_q : Fin M → ℂ ↦ ‖star f_k ⬝ᵥ n_q‖ ^ 2) =
      fun n_q ↦ (∑ m₁, ∑ m₂, term m₁ m₂ n_q).re := by
    ext n_q
    have hsq : ((‖star f_k ⬝ᵥ n_q‖ ^ 2 : ℝ) : ℂ) = ∑ m₁, ∑ m₂, term m₁ m₂ n_q := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
        dotProduct, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      simp only [term, Pi.star_apply, star_mul', star_star]
      ring
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re hsq)
  have hre : ∫ n_q, (∑ m₁, ∑ m₂, term m₁ m₂ n_q).re ∂μ =
      (∫ n_q, ∑ m₁, ∑ m₂, term m₁ m₂ n_q ∂μ).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hsum₁
  rw [hexp, hre, integral_finsetSum Finset.univ fun m₁ _ ↦ hsum₂ m₁]
  have hinner :
      (∑ m₁ : Fin M, ∫ n_q, ∑ m₂ : Fin M, term m₁ m₂ n_q ∂μ) =
        star f_k ⬝ᵥ (R *ᵥ f_k) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hterm m₁ m₂, Pi.star_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    dsimp only [term, μ]
    rw [integral_const_mul, integral_mul_conj_eval_properComplexGaussian 0 hR m₁ m₂]
    simp only [Pi.zero_apply, zero_mul, zero_add]
    ring
  rw [hinner]

/-- Second moment of the `k`-th user's AWGN entry `‖n k‖ ^ 2` under `n ~ CN(0, σ² I_K)`
(`IRS-DAC.tex:273`). -/
theorem integral_awgn_norm_sq {K : ℕ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) (k : Fin K) :
    ∫ n : Fin K → ℂ, ‖n k‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0
          ((σ_sq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) =
      σ_sq := by
  let C : Matrix (Fin K) (Fin K) ℂ := (σ_sq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) C
  have hC : C.PosSemidef :=
    (Matrix.PosSemidef.one (n := Fin K) (R := ℂ)).smul (Complex.zero_le_real.mpr hσ)
  have hint : Integrable (fun n : Fin K → ℂ ↦ n k * star (n k)) μ :=
    integrable_mul_conj_eval_properComplexGaussian 0 C k k
  have hre : ∫ n : Fin K → ℂ, ‖n k‖ ^ 2 ∂μ =
      (∫ n : Fin K → ℂ, n k * star (n k) ∂μ).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  change ∫ n : Fin K → ℂ, ‖n k‖ ^ 2 ∂μ = σ_sq
  rw [hre, integral_mul_conj_eval_properComplexGaussian 0 hC k k]
  simp [C]

/-- Channel-conditioned per-user SINR obtained by averaging signal, interference, AQNM
quantization noise, and AWGN powers conditioned on the cascaded channel `F`. -/
def conditionalSINR {M K : ℕ} (P α σ_sq : ℝ) (F : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) : ℝ :=
  let f_k : Fin M → ℂ := fun m ↦ F m k
  let T_r : ℝ := cascadedGramTrace F
  let W : Matrix (Fin M) (Fin K) ℂ := mrtPrecodingMatrix F
  (α ^ 2 * P * (∑ m : Fin M, ‖f_k m‖ ^ 2) ^ 2) /
    (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k, ‖star f_k ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 +
      P * T_r * (star f_k ⬝ᵥ (aqnmQuantCov α W *ᵥ f_k)).re +
      σ_sq * T_r)

/-- Polynomial-entry representation of `conditionalSINR` after applying
`mrt_aqnmQuantCov_quadraticForm`. -/
theorem conditionalSINR_eq_entry_form {M K : ℕ} (P α σ_sq : ℝ)
    (F : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    conditionalSINR P α σ_sq F k =
      (α ^ 2 * P * (∑ m : Fin M, ‖F m k‖ ^ 2) ^ 2) /
        (α ^ 2 * P *
            ∑ i ∈ Finset.univ.erase k, ‖star (fun m ↦ F m k) ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 +
          P * (α * (1 - α) * (∑ m : Fin M, ‖F m k‖ ^ 4 +
            ∑ i ∈ Finset.univ.erase k, ∑ m : Fin M, ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2)) +
          σ_sq * cascadedGramTrace F) := by
  dsimp only [conditionalSINR]
  have hquad := mrt_aqnmQuantCov_quadraticForm α F k
  dsimp only at hquad
  have hdac_eq :
      P * cascadedGramTrace F *
          (star (fun m ↦ F m k) ⬝ᵥ
            (aqnmQuantCov α (mrtPrecodingMatrix F) *ᵥ fun m ↦ F m k)).re =
        P * (α * (1 - α) * (∑ m : Fin M, ‖F m k‖ ^ 4 +
          ∑ i ∈ Finset.univ.erase k, ∑ m : Fin M, ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2)) := by
    rw [mul_assoc P, mrtPrecodingMatrix_def, cascadedGramTrace_def, hquad]
  rw [hdac_eq]

/-- Nonnegativity of `conditionalSINR` when `0 ≤ P`, `0 ≤ α ≤ 1`, and `0 ≤ σ_sq`. -/
theorem conditionalSINR_nonneg {M K : ℕ} {P α σ_sq : ℝ}
    (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 ≤ σ_sq)
    (F : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    0 ≤ conditionalSINR P α σ_sq F k := by
  rw [conditionalSINR_eq_entry_form]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have htr : 0 ≤ cascadedGramTrace F := cascadedGramTrace_nonneg F
  exact div_nonneg (by positivity)
    (add_nonneg (add_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hP (mul_nonneg (mul_nonneg hα₀ h1)
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)))))
      (mul_nonneg hσ htr))

/-- Pointwise SNR upper bound `conditionalSINR P α σ_sq F k ≤ (α ^ 2 * P / σ_sq) * ∑ m, ‖F_{mk}‖^2`
valid for every matrix `F` whenever `0 ≤ P`, `0 ≤ α ≤ 1`, and `0 < σ_sq`. -/
theorem conditionalSINR_le_snr_mul_col_norm_sq {M K : ℕ} {P α σ_sq : ℝ}
    (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 < σ_sq)
    (F : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    conditionalSINR P α σ_sq F k ≤
      (α ^ 2 * P / σ_sq) * ∑ m : Fin M, ‖F m k‖ ^ 2 := by
  by_cases hF : F = 0
  · subst hF
    simp [conditionalSINR]
  · have htr_pos : 0 < cascadedGramTrace F := (cascadedGramTrace_pos_iff F).mpr hF
    rw [conditionalSINR_eq_entry_form]
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
    have hextra : 0 ≤
        α ^ 2 * P *
            ∑ i ∈ Finset.univ.erase k, ‖star (fun m ↦ F m k) ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 +
          P * (α * (1 - α) * (∑ m : Fin M, ‖F m k‖ ^ 4 +
            ∑ i ∈ Finset.univ.erase k, ∑ m : Fin M, ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2)) :=
      add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg hP (mul_nonneg (mul_nonneg hα₀ h1)
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))))
    have hden_ge : σ_sq * cascadedGramTrace F ≤
        α ^ 2 * P *
            ∑ i ∈ Finset.univ.erase k, ‖star (fun m ↦ F m k) ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 +
          P * (α * (1 - α) * (∑ m : Fin M, ‖F m k‖ ^ 4 +
            ∑ i ∈ Finset.univ.erase k, ∑ m : Fin M, ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2)) +
          σ_sq * cascadedGramTrace F :=
      le_add_of_nonneg_left hextra
    have hcol_le : ∑ m : Fin M, ‖F m k‖ ^ 2 ≤ cascadedGramTrace F :=
      col_norm_sq_le_cascadedGramTrace F k
    have hcol_nonneg : 0 ≤ ∑ m : Fin M, ‖F m k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcol_sq_le :
        (∑ m : Fin M, ‖F m k‖ ^ 2) ^ 2 ≤
          (∑ m : Fin M, ‖F m k‖ ^ 2) * cascadedGramTrace F := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hcol_le hcol_nonneg
    calc
      (α ^ 2 * P * (∑ m : Fin M, ‖F m k‖ ^ 2) ^ 2) /
          (α ^ 2 * P *
              ∑ i ∈ Finset.univ.erase k, ‖star (fun m ↦ F m k) ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 +
            P * (α * (1 - α) * (∑ m : Fin M, ‖F m k‖ ^ 4 +
              ∑ i ∈ Finset.univ.erase k, ∑ m : Fin M, ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2)) +
            σ_sq * cascadedGramTrace F)
        ≤ (α ^ 2 * P * (∑ m : Fin M, ‖F m k‖ ^ 2) ^ 2) / (σ_sq * cascadedGramTrace F) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hσ htr_pos) hden_ge
      _ ≤ (α ^ 2 * P * ((∑ m : Fin M, ‖F m k‖ ^ 2) * cascadedGramTrace F)) /
            (σ_sq * cascadedGramTrace F) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcol_sq_le (by positivity))
            (mul_pos hσ htr_pos).le
      _ = (α ^ 2 * P / σ_sq) * ∑ m : Fin M, ‖F m k‖ ^ 2 := by
          have hTne : cascadedGramTrace F ≠ 0 := htr_pos.ne'
          have hσne : σ_sq ≠ 0 := hσ.ne'
          field_simp [hTne, hσne]

/-! ### Exact Ergodic Achievable Rate and Sum Rate -/

/-- Realized Rician cascaded channel matrix `F = (Hᴴ Φ G)ᴴ` assembled from small-scale scattering
realizations `(Gtilde, htilde)`. -/
def realizedCascadedF {M N K : ℕ} (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (Gtilde : Matrix (Fin N) (Fin M) ℂ) (htilde : Fin K → Fin N → ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  cascadedChannelF
    (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
      (Matrix.of fun n k ↦ htilde k n))
    (risPhaseMatrix θ)
    (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) Gtilde)

/-- Definitional unfolding of `realizedCascadedF`. -/
theorem realizedCascadedF_def {M N K : ℕ} (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (Gtilde : Matrix (Fin N) (Fin M) ℂ) (htilde : Fin K → Fin N → ℂ) :
    realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde =
      cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) Gtilde) := by
  rfl

private lemma logb_two_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (1 + x) ≤ x / Real.log 2 := by
  rw [Real.logb, div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

/-- Integrability of the instantaneous rate `ω ↦ log₂(1 + conditionalSINR ...)` under proper
complex Gaussian scattering when `0 ≤ P`, `0 ≤ α ≤ 1`, and `0 < σ_sq`. -/
theorem integrable_ergodicUserRate_integrand
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P α σ_sq : ℝ} (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 < σ_sq)
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) μ)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) μ)
    (k : Fin K) :
    Integrable (fun ω ↦
      Real.logb 2 (1 + conditionalSINR P α σ_sq
        (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) k)) μ := by
  have hG_nm (n : Fin N) (m : Fin M) : AEMeasurable (fun ω ↦ Gtilde ω n m) μ :=
    (measurable_pi_apply (n, m)).comp_aemeasurable hG.aemeasurable
  have hh_in (i : Fin K) (n : Fin N) : AEMeasurable (fun ω ↦ htilde ω i n) μ :=
    (measurable_pi_apply n).comp_aemeasurable (hh i).aemeasurable
  have hF_mi (m : Fin M) (i : Fin K) : AEMeasurable (fun ω ↦
      realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω) m i) μ := by
    simp_rw [realizedCascadedF_def, cascadedChannelF_risPhaseMatrix_apply, ricianChannelH_apply,
      ricianUserVecH_apply, ricianChannelG_apply, Matrix.of_apply]
    fun_prop
  have hsinr_ae : AEMeasurable (fun ω ↦ conditionalSINR P α σ_sq
      (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) k) μ := by
    simp_rw [conditionalSINR_eq_entry_form, cascadedGramTrace_eq_sum, dotProduct, Pi.star_apply]
    fun_prop
  have haesm : AEStronglyMeasurable (fun ω ↦
      Real.logb 2 (1 + conditionalSINR P α σ_sq
        (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) k)) μ := by
    refine AEMeasurable.aestronglyMeasurable ?_
    simp_rw [Real.logb]
    fun_prop
  have hdom : Integrable (fun ω ↦
      ((α ^ 2 * P / σ_sq) / Real.log 2) *
        ∑ m : Fin M,
          ‖realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
            (Gtilde ω) (htilde ω) m k‖ ^ 2) μ := by
    simp_rw [realizedCascadedF_def]
    exact (integrable_finsetSum Finset.univ fun m _ ↦
      integrable_norm_sq_cascadedChannelF_entry
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k m).const_mul _
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsinr_nn := conditionalSINR_nonneg hP hα₀ hα₁ hσ.le
    (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) k
  have hlog_nn : 0 ≤ Real.logb 2 (1 + conditionalSINR P α σ_sq
      (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) k) :=
    Real.logb_nonneg one_lt_two (by linarith)
  rw [Real.norm_of_nonneg hlog_nn]
  calc
    Real.logb 2 (1 + conditionalSINR P α σ_sq
        (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) k)
      ≤ conditionalSINR P α σ_sq
          (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) k /
          Real.log 2 := logb_two_one_add_le hsinr_nn
    _ ≤ ((α ^ 2 * P / σ_sq) *
          ∑ m : Fin M,
            ‖realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
              (Gtilde ω) (htilde ω) m k‖ ^ 2) / Real.log 2 :=
        div_le_div_of_nonneg_right
          (conditionalSINR_le_snr_mul_col_norm_sq hP hα₀ hα₁ hσ _ k)
          (Real.log_pos one_lt_two).le
    _ = ((α ^ 2 * P / σ_sq) / Real.log 2) *
          ∑ m : Fin M,
            ‖realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
              (Gtilde ω) (htilde ω) m k‖ ^ 2 := by ring

/-- Exact downlink ergodic achievable rate `R_k = 𝔼[log₂(1 + γ_k)]` of user `k`. -/
def ergodicUserRate {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ) (htilde : Ω → Fin K → Fin N → ℂ)
    (k : Fin K) : ℝ :=
  ∫ ω, Real.logb 2 (1 + conditionalSINR P α σ_sq
    (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) k) ∂μ

/-- Exact downlink ergodic sum achievable rate `R_sum = ∑ k, R_k`. -/
def ergodicSumRate {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ) (htilde : Ω → Fin K → Fin N → ℂ) : ℝ :=
  ∑ k : Fin K,
    ergodicUserRate μ P α σ_sq ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde k

/-- Nonnegativity of `ergodicUserRate` when `0 ≤ P`, `0 ≤ α ≤ 1`, and `0 ≤ σ_sq`. -/
theorem ergodicUserRate_nonneg {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P α σ_sq : ℝ} (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 ≤ σ_sq)
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ) (htilde : Ω → Fin K → Fin N → ℂ)
    (k : Fin K) :
    0 ≤ ergodicUserRate μ P α σ_sq ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde k := by
  refine integral_nonneg fun ω ↦ ?_
  have hnn := conditionalSINR_nonneg hP hα₀ hα₁ hσ
    (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) k
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- Nonnegativity of `ergodicSumRate` when `0 ≤ P`, `0 ≤ α ≤ 1`, and `0 ≤ σ_sq`. -/
theorem ergodicSumRate_nonneg {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P α σ_sq : ℝ} (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 ≤ σ_sq)
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ) (htilde : Ω → Fin K → Fin N → ℂ) :
    0 ≤ ergodicSumRate μ P α σ_sq ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde :=
  Finset.sum_nonneg fun k _ ↦
    ergodicUserRate_nonneg μ hP hα₀ hα₁ hσ ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
      Gtilde htilde k

/-! ### Closed-Form Moment Terms and Analytical Achievable Rate -/

/-- Closed-form desired-signal fourth-moment term `E_k^{signal}`. -/
def signalPowerTerm (M N : ℕ) (ε β_k K_G K_k spacingRatio φ_r φ_k : ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  let ψ_k := effectiveLoSCoeff N spacingRatio φ_r φ_k θ
  M * deltaFactor ε β_k K_G K_k ^ 2 *
    (M * (K_G * K_k) ^ 2 * ‖ψ_k‖ ^ 4 +
      2 * K_G * K_k * ‖ψ_k‖ ^ 2 *
        (2 * M * N * K_G + M * N * K_k + M * N + N * K_k + N + 2 * M + 2) +
      M * N ^ 2 * (2 * K_G ^ 2 + 2 * K_G * K_k + K_k ^ 2 + 2 * K_G + 2 * K_k + 1) +
      N ^ 2 * (K_k ^ 2 + 2 * K_k + 2 * K_G * K_k + 2 * K_G + 1) +
      (M + 1) * N * (2 * K_G + 2 * K_k + 1))

/-- Definitional unfolding of `signalPowerTerm`. -/
theorem signalPowerTerm_def (M N : ℕ) (ε β_k K_G K_k spacingRatio φ_r φ_k : ℝ)
    (θ : Fin N → ℝ) :
    signalPowerTerm M N ε β_k K_G K_k spacingRatio φ_r φ_k θ =
      let ψ_k := effectiveLoSCoeff N spacingRatio φ_r φ_k θ
      M * deltaFactor ε β_k K_G K_k ^ 2 *
        (M * (K_G * K_k) ^ 2 * ‖ψ_k‖ ^ 4 +
          2 * K_G * K_k * ‖ψ_k‖ ^ 2 *
            (2 * M * N * K_G + M * N * K_k + M * N + N * K_k + N + 2 * M + 2) +
          M * N ^ 2 * (2 * K_G ^ 2 + 2 * K_G * K_k + K_k ^ 2 + 2 * K_G + 2 * K_k + 1) +
          N ^ 2 * (K_k ^ 2 + 2 * K_k + 2 * K_G * K_k + 2 * K_G + 1) +
          (M + 1) * N * (2 * K_G + 2 * K_k + 1)) := by
  rfl

/-- Closed-form multi-user interference moment term `I_{ki}` between users `k` and `i`. -/
def interferencePowerTerm (M N : ℕ) (ε β_k β_i K_G K_k K_i spacingRatio φ_r φ_k φ_i : ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  let ψ_k := effectiveLoSCoeff N spacingRatio φ_r φ_k θ
  let ψ_i := effectiveLoSCoeff N spacingRatio φ_r φ_i θ
  let γ : ℂ := star (losUserVec N spacingRatio φ_k) ⬝ᵥ losUserVec N spacingRatio φ_i
  M * deltaFactor ε β_k K_G K_k * deltaFactor ε β_i K_G K_i *
    (M * K_G ^ 2 * K_k * K_i * ‖ψ_k‖ ^ 2 * ‖ψ_i‖ ^ 2 +
      K_G * K_k * ‖ψ_k‖ ^ 2 * (K_G * M * N + N * K_i + N + 2 * M) +
      K_G * K_i * ‖ψ_i‖ ^ 2 * (K_G * M * N + N * K_k + N + 2 * M) +
      N ^ 2 * (M * K_G ^ 2 + K_G * (K_k + K_i + 2) + (K_k + 1) * (K_i + 1)) +
      M * N * (2 * K_G + K_k + K_i + 1) +
      M * K_k * K_i * ‖γ‖ ^ 2 +
      2 * M * K_G * K_k * K_i * (ψ_k * star ψ_i * γ).re)

/-- Definitional unfolding of `interferencePowerTerm`. -/
theorem interferencePowerTerm_def (M N : ℕ) (ε β_k β_i K_G K_k K_i spacingRatio φ_r φ_k φ_i : ℝ)
    (θ : Fin N → ℝ) :
    interferencePowerTerm M N ε β_k β_i K_G K_k K_i spacingRatio φ_r φ_k φ_i θ =
      let ψ_k := effectiveLoSCoeff N spacingRatio φ_r φ_k θ
      let ψ_i := effectiveLoSCoeff N spacingRatio φ_r φ_i θ
      let γ : ℂ := star (losUserVec N spacingRatio φ_k) ⬝ᵥ losUserVec N spacingRatio φ_i
      M * deltaFactor ε β_k K_G K_k * deltaFactor ε β_i K_G K_i *
        (M * K_G ^ 2 * K_k * K_i * ‖ψ_k‖ ^ 2 * ‖ψ_i‖ ^ 2 +
          K_G * K_k * ‖ψ_k‖ ^ 2 * (K_G * M * N + N * K_i + N + 2 * M) +
          K_G * K_i * ‖ψ_i‖ ^ 2 * (K_G * M * N + N * K_k + N + 2 * M) +
          N ^ 2 * (M * K_G ^ 2 + K_G * (K_k + K_i + 2) + (K_k + 1) * (K_i + 1)) +
          M * N * (2 * K_G + K_k + K_i + 1) +
          M * K_k * K_i * ‖γ‖ ^ 2 +
          2 * M * K_G * K_k * K_i * (ψ_k * star ψ_i * γ).re) := by
  rfl

/-- Resolution-independent channel factor of the AQNM quantization noise term `I_k^{DAC}`
prior to multiplying by `α (1 - α)`. -/
def dacQuantNoiseCoeff {K : ℕ} (M N : ℕ) (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) : ℝ :=
  let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
  let γ := fun i ↦ star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ losUserVec N spacingRatio (φ_u i)
  M *
    (deltaFactor ε (β k) K_G (K_u k) ^ 2 *
      ((K_G * K_u k * ‖ψ k‖ ^ 2) ^ 2 +
        4 * K_G * K_u k * N * ‖ψ k‖ ^ 2 * (K_G + K_u k + 1) +
        8 * K_G * K_u k * ‖ψ k‖ ^ 2 +
        2 * N ^ 2 * (K_G + K_u k + 1) ^ 2 +
        2 * N * (2 * K_G + 2 * K_u k + 1)) +
    ∑ i ∈ Finset.univ.erase k,
      deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i) *
        ((K_G * K_u k * ‖ψ k‖ ^ 2 + N * (K_G + K_u k + 1)) *
          (K_G * K_u i * ‖ψ i‖ ^ 2 + N * (K_G + K_u i + 1)) +
        2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ i).re +
        2 * K_G * K_u k * ‖ψ k‖ ^ 2 +
        2 * K_G * K_u i * ‖ψ i‖ ^ 2 +
        2 * K_G * N +
        K_u k * K_u i * ‖γ i‖ ^ 2 +
        N * (K_u k + K_u i + 1)))

/-- Definitional unfolding of `dacQuantNoiseCoeff`. -/
theorem dacQuantNoiseCoeff_def {K : ℕ} (M N : ℕ) (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k =
      let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
      let γ := fun i ↦ star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ losUserVec N spacingRatio (φ_u i)
      M *
        (deltaFactor ε (β k) K_G (K_u k) ^ 2 *
          ((K_G * K_u k * ‖ψ k‖ ^ 2) ^ 2 +
            4 * K_G * K_u k * N * ‖ψ k‖ ^ 2 * (K_G + K_u k + 1) +
            8 * K_G * K_u k * ‖ψ k‖ ^ 2 +
            2 * N ^ 2 * (K_G + K_u k + 1) ^ 2 +
            2 * N * (2 * K_G + 2 * K_u k + 1)) +
        ∑ i ∈ Finset.univ.erase k,
          deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i) *
            ((K_G * K_u k * ‖ψ k‖ ^ 2 + N * (K_G + K_u k + 1)) *
              (K_G * K_u i * ‖ψ i‖ ^ 2 + N * (K_G + K_u i + 1)) +
            2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ i).re +
            2 * K_G * K_u k * ‖ψ k‖ ^ 2 +
            2 * K_G * K_u i * ‖ψ i‖ ^ 2 +
            2 * K_G * N +
            K_u k * K_u i * ‖γ i‖ ^ 2 +
            N * (K_u k + K_u i + 1))) := by
  rfl

/-- Closed-form AQNM quantization noise term `I_k^{DAC} = α (1 - α) * dacQuantNoiseCoeff`. -/
def dacNoisePowerTerm {K : ℕ} (M N : ℕ) (α ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) : ℝ :=
  α * (1 - α) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k

/-- Definitional unfolding of `dacNoisePowerTerm`. -/
theorem dacNoisePowerTerm_def {K : ℕ} (M N : ℕ) (α ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k =
      α * (1 - α) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k := by
  rfl

/-- Closed-form AWGN trace scaling term `E_k^{noise} = 𝔼[Tr(Fᴴ F)]`. -/
def awgnNoiseTerm {K : ℕ} (M N : ℕ) (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) : ℝ :=
  M * ∑ k : Fin K, deltaFactor ε (β k) K_G (K_u k) *
    (K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
      N * (K_G + K_u k + 1))

/-- Definitional unfolding of `awgnNoiseTerm`. -/
theorem awgnNoiseTerm_def {K : ℕ} (M N : ℕ) (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) :
    awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ =
      M * ∑ k : Fin K, deltaFactor ε (β k) K_G (K_u k) *
        (K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
          N * (K_G + K_u k + 1)) := by
  rfl

/-- Mullen--Zhang expectation-ratio approximation of the downlink achievable rate of user `k`. -/
def mullenZhangApproxUserRate {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ) (htilde : Ω → Fin K → Fin N → ℂ)
    (k : Fin K) : ℝ :=
  let f_vec := fun ω (j : Fin K) ↦
    cascadedUserVecF
      (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
        (Matrix.of fun n k ↦ htilde ω k n) n j)
      (risPhaseMatrix θ)
      (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))
  let F_mat := fun ω ↦
    realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)
  let sigExp := ∫ ω, (∑ m : Fin M, ‖f_vec ω k m‖ ^ 2) ^ 2 ∂μ
  let intfExp := ∑ i ∈ Finset.univ.erase k, ∫ ω, ‖star (f_vec ω k) ⬝ᵥ f_vec ω i‖ ^ 2 ∂μ
  let dacExp := ∫ ω,
    cascadedGramTrace (F_mat ω) *
      (star (f_vec ω k) ⬝ᵥ (aqnmQuantCov α (mrtPrecodingMatrix (F_mat ω)) *ᵥ f_vec ω k)).re ∂μ
  let trExp := ∫ ω, cascadedGramTrace (F_mat ω) ∂μ
  Real.logb 2 (1 + (α ^ 2 * P * sigExp) / (α ^ 2 * P * intfExp + P * dacExp + σ_sq * trExp))

/-- Mullen--Zhang expectation-ratio sum achievable rate across all `K` users. -/
def mullenZhangApproxSumRate {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ) (htilde : Ω → Fin K → Fin N → ℂ) : ℝ :=
  ∑ k : Fin K,
    mullenZhangApproxUserRate μ P α σ_sq ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde k

/-- Closed-form effective SINR ratio in the analytical achievable rate of user `k`. -/
def closedFormSINR {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (k : Fin K) : ℝ :=
  (α ^ 2 * P * signalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ) /
    (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
        interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
          (φ_u k) (φ_u i) θ +
      P * dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k +
      σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ)

/-- Definitional unfolding of `closedFormSINR`. -/
theorem closedFormSINR_def {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k =
      (α ^ 2 * P * signalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ) /
        (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
            interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
              (φ_u k) (φ_u i) θ +
          P * dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k +
          σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ) := by
  rfl

/-- Closed-form analytical downlink achievable rate of user `k`. -/
def closedFormUserRate {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (k : Fin K) : ℝ :=
  Real.logb 2 (1 + closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k)

/-- Definitional unfolding of `closedFormUserRate`. -/
theorem closedFormUserRate_def {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    closedFormUserRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k =
      Real.logb 2 (1 + closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k) := by
  rfl

/-- Closed-form analytical downlink sum achievable rate across all `K` users. -/
def closedFormSumRate {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, closedFormUserRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k

/-- Definitional unfolding of `closedFormSumRate`. -/
theorem closedFormSumRate_def {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) :
    closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ =
      ∑ k : Fin K, closedFormUserRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k := by
  rfl

/-- Under independent standard proper complex Gaussian small-scale scattering, the
Mullen--Zhang expectation-ratio rate `mullenZhangApproxUserRate` equals the closed-form
analytical expression `closedFormUserRate`. -/
theorem mullenZhangApproxUserRate_eq_closedFormUserRate
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) μ)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) μ)
    (hindGH : IndepFun Gtilde htilde μ)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) μ)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (k : Fin K) :
    mullenZhangApproxUserRate μ P α σ_sq ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde k =
      closedFormUserRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k := by
  dsimp only [mullenZhangApproxUserRate, closedFormUserRate, closedFormSINR]
  have hsig :
      (∫ ω, (∑ m : Fin M,
        ‖cascadedUserVecF
          (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n) n k)
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m‖ ^ 2) ^ 2
        ∂μ) =
      signalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ := by
    simpa only [signalPowerTerm] using
      expectation_norm_pow_four_cascadedUserVecF
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu k
  have hintf :
      (∑ i ∈ Finset.univ.erase k,
        ∫ ω, ‖star (cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n) n k)
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))) ⬝ᵥ
          cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n) n i)
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))‖ ^ 2 ∂μ) =
      ∑ i ∈ Finset.univ.erase k,
        interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
          (φ_u k) (φ_u i) θ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simpa only [interferencePowerTerm] using
      expectation_norm_sq_dotProduct_cascadedUserVecF
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu
        (Finset.ne_of_mem_erase hi)
  have hdac :
      (∫ ω, cascadedGramTrace
          (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) *
        (star (cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n) n k)
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))) ⬝ᵥ
          (aqnmQuantCov α (mrtPrecodingMatrix
              (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω))) *ᵥ
            cascadedUserVecF
              (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
                (Matrix.of fun n k ↦ htilde ω k n) n k)
              (risPhaseMatrix θ)
              (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)))).re ∂μ) =
      dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k := by
    simpa only [dacNoisePowerTerm, dacQuantNoiseCoeff, mul_assoc, cascadedGramTrace_def,
      mrtPrecodingMatrix_def, realizedCascadedF_def] using
      expectation_aqnmQuantNoise_term
        α ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu k
  have htr :
      (∫ ω, cascadedGramTrace
        (realizedCascadedF ε β K_G K_u spacingRatio φ_r φ_t φ_u θ (Gtilde ω) (htilde ω)) ∂μ) =
      awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ := by
    simpa only [cascadedGramTrace_def, realizedCascadedF_def, awgnNoiseTerm] using
      expectation_trace_cascadedChannelF
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu
  rw [hsig, hintf, hdac, htr]

/-- Sum-rate counterpart of `mullenZhangApproxUserRate_eq_closedFormUserRate`. -/
theorem mullenZhangApproxSumRate_eq_closedFormSumRate
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) μ)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) μ)
    (hindGH : IndepFun Gtilde htilde μ)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) μ)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k) :
    mullenZhangApproxSumRate μ P α σ_sq ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde =
      closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ :=
  Finset.sum_congr rfl fun k _ ↦
    mullenZhangApproxUserRate_eq_closedFormUserRate P α σ_sq ε β K_G K_u spacingRatio φ_r φ_t
      φ_u θ hG hh hindGH hindh hε hβ hKG hKu k

private lemma hasLaw_canonicalGtilde_flat (M N K : ℕ) :
    HasLaw (fun (ω : CanonicalScatteringSpace M N K) (p : Fin N × Fin M) ↦
      canonicalGtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ))
      (canonicalScatteringMeasure M N K) :=
  hasLaw_canonicalGtildeVec M N K

/-- Unconditional specialization of Theorem 1 to `canonicalScatteringMeasure M N K`. -/
theorem canonical_mullenZhangApproxUserRate_eq_closedFormUserRate
    {M N K : ℕ} (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k) (k : Fin K) :
    mullenZhangApproxUserRate (canonicalScatteringMeasure M N K)
        P α σ_sq ε β K_G K_u spacingRatio φ_r φ_t φ_u θ canonicalGtilde canonicalHtilde k =
      closedFormUserRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k :=
  mullenZhangApproxUserRate_eq_closedFormUserRate P α σ_sq ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
    (hasLaw_canonicalGtilde_flat M N K) (hasLaw_canonicalHtilde_apply M N K)
    (indepFun_canonicalGtilde_canonicalHtilde M N K) (iIndepFun_canonicalHtilde M N K)
    hε hβ hKG hKu k

/-! ### Positivity, Continuity in RIS Phase Shifts, and PSO Wiring -/

/-- Nonnegativity of `signalPowerTerm` under nonnegative path losses and Rician factors. -/
theorem signalPowerTerm_nonneg (M N : ℕ) {ε β_k K_G K_k : ℝ}
    (hε : 0 ≤ ε) (hβ : 0 ≤ β_k) (hKG : 0 ≤ K_G) (hKk : 0 ≤ K_k)
    (spacingRatio φ_r φ_k : ℝ) (θ : Fin N → ℝ) :
    0 ≤ signalPowerTerm M N ε β_k K_G K_k spacingRatio φ_r φ_k θ := by
  dsimp only [signalPowerTerm]
  have hδ : 0 ≤ deltaFactor ε β_k K_G K_k := deltaFactor_nonneg hε hβ hKG hKk
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (by rw [sq]; exact mul_nonneg hδ hδ))
    (by positivity)

/-- Strict positivity of `signalPowerTerm` when `M, N ≥ 1` and path losses `ε, β_k > 0`. -/
theorem signalPowerTerm_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {ε β_k K_G K_k : ℝ}
    (hε : 0 < ε) (hβ : 0 < β_k) (hKG : 0 ≤ K_G) (hKk : 0 ≤ K_k)
    (spacingRatio φ_r φ_k : ℝ) (θ : Fin N → ℝ) :
    0 < signalPowerTerm M N ε β_k K_G K_k spacingRatio φ_r φ_k θ := by
  dsimp only [signalPowerTerm]
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < deltaFactor ε β_k K_G K_k := by rw [deltaFactor_def]; positivity
  have hlast : 0 < ((M : ℝ) + 1) * N * (2 * K_G + 2 * K_k + 1) :=
    mul_pos (mul_pos (by positivity) hN') (by positivity)
  have hrest : 0 ≤
      (M : ℝ) * (K_G * K_k) ^ 2 * ‖effectiveLoSCoeff N spacingRatio φ_r φ_k θ‖ ^ 4 +
        2 * K_G * K_k * ‖effectiveLoSCoeff N spacingRatio φ_r φ_k θ‖ ^ 2 *
          (2 * M * N * K_G + M * N * K_k + M * N + N * K_k + N + 2 * M + 2) +
        M * N ^ 2 * (2 * K_G ^ 2 + 2 * K_G * K_k + K_k ^ 2 + 2 * K_G + 2 * K_k + 1) +
        N ^ 2 * (K_k ^ 2 + 2 * K_k + 2 * K_G * K_k + 2 * K_G + 1) := by
    positivity
  exact mul_pos (mul_pos hM' (sq_pos_of_pos hδ)) (add_pos_of_nonneg_of_pos hrest hlast)

/-- Nonnegativity of `interferencePowerTerm` for all pairs of parameters, established by
realizing it as the second moment of `f_kᴴ f_i` on `canonicalScatteringMeasure M N 2`. -/
theorem interferencePowerTerm_nonneg (M N : ℕ) {ε β_k β_i K_G K_k K_i : ℝ}
    (hε : 0 ≤ ε) (hβk : 0 ≤ β_k) (hβi : 0 ≤ β_i)
    (hKG : 0 ≤ K_G) (hKk : 0 ≤ K_k) (hKi : 0 ≤ K_i)
    (spacingRatio φ_r φ_k φ_i : ℝ) (θ : Fin N → ℝ) :
    0 ≤ interferencePowerTerm M N ε β_k β_i K_G K_k K_i spacingRatio φ_r φ_k φ_i θ := by
  let β₂ : Fin 2 → ℝ := ![β_k, β_i]
  let K₂ : Fin 2 → ℝ := ![K_k, K_i]
  let φ₂ : Fin 2 → ℝ := ![φ_k, φ_i]
  have hβ₂ : ∀ j : Fin 2, 0 ≤ β₂ j := Fin.forall_fin_two.mpr ⟨hβk, hβi⟩
  have hK₂ : ∀ j : Fin 2, 0 ≤ K₂ j := Fin.forall_fin_two.mpr ⟨hKk, hKi⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hexp := expectation_norm_sq_dotProduct_cascadedUserVecF
    (M := M) (N := N) (K := 2)
    ε β₂ K_G K₂ spacingRatio φ_r 0 φ₂ θ
    (hasLaw_canonicalGtilde_flat M N 2) (hasLaw_canonicalHtilde_apply M N 2)
    (indepFun_canonicalGtilde_canonicalHtilde M N 2) (iIndepFun_canonicalHtilde M N 2)
    hε hβ₂ hKG hK₂ h10
  dsimp only [β₂, K₂, φ₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hexp
  change 0 ≤ M * deltaFactor ε β_k K_G K_k * deltaFactor ε β_i K_G K_i * _
  rw [← hexp]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `dacQuantNoiseCoeff`, established via the nonnegativity of the quadratic
quantization-noise integrand at `α = 1 / 2` on `canonicalScatteringMeasure M N K`. -/
theorem dacQuantNoiseCoeff_nonneg {K : ℕ} (M N : ℕ) {ε : ℝ} {β : Fin K → ℝ}
    {K_G : ℝ} {K_u : Fin K → ℝ}
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    0 ≤ dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k := by
  have hexp := expectation_aqnmQuantNoise_term
    (M := M) (N := N) (K := K)
    (1 / 2) ε β K_G K_u spacingRatio φ_r 0 φ_u θ
    (hasLaw_canonicalGtilde_flat M N K) (hasLaw_canonicalHtilde_apply M N K)
    (indepFun_canonicalGtilde_canonicalHtilde M N K) (iIndepFun_canonicalHtilde M N K)
    hε hβ hKG hKu k
  have hquarter :
      (1 / 2 : ℝ) * (1 - 1 / 2) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k =
        (1 / 4 : ℝ) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k := by
    ring
  have hint_nn : 0 ≤ (1 / 4 : ℝ) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k := by
    rw [← hquarter]
    have hrhs :
        (1 / 2 : ℝ) * (1 - 1 / 2) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k =
        ∫ ω : CanonicalScatteringSpace M N K,
          (let F := cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ canonicalHtilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r 0) (canonicalGtilde ω))
          let T_r : ℝ := ((Fᴴ * F).trace).re
          let W : Matrix (Fin M) (Fin K) ℂ := ((1 / Real.sqrt T_r : ℝ) : ℂ) • F
          let f_k : Fin M → ℂ := cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ canonicalHtilde ω k n) n k)
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r 0) (canonicalGtilde ω))
          T_r * (star f_k ⬝ᵥ ((aqnmQuantCov (1 / 2) W) *ᵥ f_k)).re)
          ∂canonicalScatteringMeasure M N K := by
      rw [hexp]
      dsimp only [dacQuantNoiseCoeff]
      ring
    rw [hrhs]
    refine integral_nonneg fun ω ↦ ?_
    dsimp only
    rw [← cascadedChannelF_col_eq_cascadedUserVecF, mrt_aqnmQuantCov_quadraticForm]
    exact mul_nonneg (by norm_num)
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
  linarith

/-- Nonnegativity of `dacNoisePowerTerm` when `0 ≤ α ≤ 1`. -/
theorem dacNoisePowerTerm_nonneg {K : ℕ} (M N : ℕ) {α ε : ℝ} {β : Fin K → ℝ}
    {K_G : ℝ} {K_u : Fin K → ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    0 ≤ dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k :=
  mul_nonneg (mul_nonneg hα₀ (sub_nonneg.mpr hα₁))
    (dacQuantNoiseCoeff_nonneg M N hε hβ hKG hKu spacingRatio φ_r φ_u θ k)

/-- Nonnegativity of `awgnNoiseTerm`. -/
theorem awgnNoiseTerm_nonneg {K : ℕ} (M N : ℕ) {ε : ℝ} {β : Fin K → ℝ}
    {K_G : ℝ} {K_u : Fin K → ℝ}
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) :
    0 ≤ awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ := by
  dsimp only [awgnNoiseTerm]
  refine mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun k _ ↦ ?_)
  have hδ := deltaFactor_nonneg hε (hβ k) hKG (hKu k)
  have hKu_k := hKu k
  positivity

/-- Strict positivity of `awgnNoiseTerm` when `M, N, K ≥ 1` and path losses `ε, β_k > 0`. -/
theorem awgnNoiseTerm_pos {K : ℕ} {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hε : 0 < ε) (hβ : ∀ k, 0 < β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) :
    0 < awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ := by
  dsimp only [awgnNoiseTerm]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine mul_pos (Nat.cast_pos.mpr hM) (Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty)
  have hβ_k := hβ k
  have hKu_k := hKu k
  have hδ : 0 < deltaFactor ε (β k) K_G (K_u k) := by
    rw [deltaFactor_def]
    positivity
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact mul_pos hδ (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hN' (by positivity)))

/-- Nonnegativity of `closedFormSINR` under nonnegative physical parameters and `0 ≤ α ≤ 1`. -/
theorem closedFormSINR_nonneg {K : ℕ} (M N : ℕ) {P α σ_sq ε : ℝ} {β : Fin K → ℝ}
    {K_G : ℝ} {K_u : Fin K → ℝ} (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 ≤ σ_sq)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    0 ≤ closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k := by
  dsimp only [closedFormSINR]
  have hsig := signalPowerTerm_nonneg M N hε (hβ k) hKG (hKu k) spacingRatio φ_r (φ_u k) θ
  have hintf : 0 ≤ ∑ i ∈ Finset.univ.erase k,
      interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
        (φ_u k) (φ_u i) θ :=
    Finset.sum_nonneg fun i _ ↦
      interferencePowerTerm_nonneg M N hε (hβ k) (hβ i) hKG (hKu k) (hKu i)
        spacingRatio φ_r (φ_u k) (φ_u i) θ
  have hdac := dacNoisePowerTerm_nonneg M N hα₀ hα₁ hε hβ hKG hKu spacingRatio φ_r φ_u θ k
  have hawgn := awgnNoiseTerm_nonneg M N hε hβ hKG hKu spacingRatio φ_r φ_u θ
  exact div_nonneg (by positivity)
    (add_nonneg (add_nonneg (mul_nonneg (by positivity) hintf) (mul_nonneg hP hdac))
      (mul_nonneg hσ hawgn))

/-- Nonnegativity of `closedFormUserRate` under nonnegative physical parameters and `0 ≤ α ≤ 1`. -/
theorem closedFormUserRate_nonneg {K : ℕ} (M N : ℕ) {P α σ_sq ε : ℝ} {β : Fin K → ℝ}
    {K_G : ℝ} {K_u : Fin K → ℝ} (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 ≤ σ_sq)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    0 ≤ closedFormUserRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k := by
  have hnn := closedFormSINR_nonneg M N hP hα₀ hα₁ hσ hε hβ hKG hKu spacingRatio φ_r φ_u θ k
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- Continuity of `effectiveLoSCoeff` as a function of the RIS phase-shift vector `θ`. -/
theorem continuous_effectiveLoSCoeff (N : ℕ) (spacingRatio φ_r φ_c : ℝ) :
    Continuous (fun θ : Fin N → ℝ ↦ effectiveLoSCoeff N spacingRatio φ_r φ_c θ) := by
  simp_rw [effectiveLoSCoeff_eq_sum]
  fun_prop

private lemma continuous_signalPowerTerm (M N : ℕ) (ε β_k K_G K_k spacingRatio φ_r φ_k : ℝ) :
    Continuous (fun θ : Fin N → ℝ ↦
      signalPowerTerm M N ε β_k K_G K_k spacingRatio φ_r φ_k θ) := by
  have hψ := continuous_effectiveLoSCoeff N spacingRatio φ_r φ_k
  dsimp only [signalPowerTerm]
  fun_prop

private lemma continuous_interferencePowerTerm (M N : ℕ)
    (ε β_k β_i K_G K_k K_i spacingRatio φ_r φ_k φ_i : ℝ) :
    Continuous (fun θ : Fin N → ℝ ↦
      interferencePowerTerm M N ε β_k β_i K_G K_k K_i spacingRatio φ_r φ_k φ_i θ) := by
  have hψk := continuous_effectiveLoSCoeff N spacingRatio φ_r φ_k
  have hψi := continuous_effectiveLoSCoeff N spacingRatio φ_r φ_i
  dsimp only [interferencePowerTerm]
  fun_prop

private lemma continuous_dacNoisePowerTerm {K : ℕ} (M N : ℕ) (α ε : ℝ) (β : Fin K → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (k : Fin K) :
    Continuous (fun θ : Fin N → ℝ ↦
      dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k) := by
  have hψ : ∀ j : Fin K,
      Continuous (fun θ : Fin N → ℝ ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ) :=
    fun j ↦ continuous_effectiveLoSCoeff N spacingRatio φ_r (φ_u j)
  dsimp only [dacNoisePowerTerm, dacQuantNoiseCoeff]
  fun_prop

private lemma continuous_awgnNoiseTerm {K : ℕ} (M N : ℕ) (ε : ℝ) (β : Fin K → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) :
    Continuous (fun θ : Fin N → ℝ ↦
      awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ) := by
  have hψ : ∀ j : Fin K,
      Continuous (fun θ : Fin N → ℝ ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ) :=
    fun j ↦ continuous_effectiveLoSCoeff N spacingRatio φ_r (φ_u j)
  dsimp only [awgnNoiseTerm]
  fun_prop

/-- Continuity of `closedFormUserRate` as a function of the RIS phase-shift vector `θ : Fin N → ℝ`
under positive dimensions, path losses, and AWGN variance `σ_sq > 0`. -/
theorem continuous_closedFormUserRate {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P α σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 < σ_sq)
    (hε : 0 < ε) (hβ : ∀ j, 0 < β j) (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (k : Fin K) :
    Continuous (fun θ : Fin N → ℝ ↦
      closedFormUserRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k) := by
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ j).le
  have hnum_cont : Continuous (fun θ : Fin N → ℝ ↦
      α ^ 2 * P * signalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ) :=
    continuous_const.mul (continuous_signalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r
      (φ_u k))
  have hintf_cont : ∀ i : Fin K, Continuous (fun θ : Fin N → ℝ ↦
      interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
        (φ_u k) (φ_u i) θ) :=
    fun i ↦ continuous_interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i)
      spacingRatio φ_r (φ_u k) (φ_u i)
  have hdac_cont := continuous_dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u k
  have hawgn_cont := continuous_awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u
  have hden_cont : Continuous (fun θ : Fin N → ℝ ↦
      α ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
          interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
            (φ_u k) (φ_u i) θ +
        P * dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k +
        σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ) := by
    fun_prop
  have hden_ne : ∀ θ : Fin N → ℝ,
      α ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
          interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
            (φ_u k) (φ_u i) θ +
        P * dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k +
        σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ ≠ 0 := by
    intro θ
    have hintf : 0 ≤ ∑ i ∈ Finset.univ.erase k,
        interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
          (φ_u k) (φ_u i) θ :=
      Finset.sum_nonneg fun i _ ↦
        interferencePowerTerm_nonneg M N hε.le (hβ_nn k) (hβ_nn i) hKG (hKu k) (hKu i)
          spacingRatio φ_r (φ_u k) (φ_u i) θ
    have hdac := dacNoisePowerTerm_nonneg M N hα₀ hα₁ hε.le hβ_nn hKG hKu spacingRatio φ_r φ_u θ k
    have hawgn := awgnNoiseTerm_pos hM hN hK hε hβ hKG hKu spacingRatio φ_r φ_u θ
    have hpos : 0 < α ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
          interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
            (φ_u k) (φ_u i) θ +
        P * dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k +
        σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ :=
      add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg (by positivity) hintf) (mul_nonneg hP hdac))
        (mul_pos hσ hawgn)
    exact hpos.ne'
  have hsinr_cont : Continuous (fun θ : Fin N → ℝ ↦
      closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k) :=
    hnum_cont.div hden_cont hden_ne
  have hone_add_ne : ∀ θ : Fin N → ℝ,
      1 + closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k ≠ 0 := by
    intro θ
    have hnn := closedFormSINR_nonneg M N hP hα₀ hα₁ hσ.le hε.le hβ_nn hKG hKu
      spacingRatio φ_r φ_u θ k
    linarith
  dsimp only [closedFormUserRate]
  simp_rw [Real.logb]
  exact (Real.continuousOn_log.comp_continuous (continuous_const.add hsinr_cont)
    hone_add_ne).div_const (Real.log 2)

/-- Continuity of `closedFormSumRate` as a function of the RIS phase-shift vector
`θ : Fin N → ℝ`. -/
theorem continuous_closedFormSumRate {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P α σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 < σ_sq)
    (hε : 0 < ε) (hβ : ∀ j, 0 < β j) (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) :
    Continuous (fun θ : Fin N → ℝ ↦
      closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ) := by
  have hk : ∀ k : Fin K, Continuous (fun θ : Fin N → ℝ ↦
      closedFormUserRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k) :=
    fun k ↦ continuous_closedFormUserRate hM hN hK hP hα₀ hα₁ hσ hε hβ hKG hKu
      spacingRatio φ_r φ_u k
  dsimp only [closedFormSumRate]
  fun_prop

/-- Global maximizer attainment for `closedFormSumRate` over the continuous RIS phase-shift set
`continuousPhaseSet N = [0, 2π]^N`. -/
theorem exists_isMaxOn_closedFormSumRate_continuousPhaseSet
    {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P α σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 ≤ P) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hσ : 0 < σ_sq)
    (hε : 0 < ε) (hβ : ∀ j, 0 < β j) (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) :
    ∃ θ_star ∈ continuousPhaseSet N,
      IsMaxOn (closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u)
        (continuousPhaseSet N) θ_star :=
  exists_isMaxOn_continuousPhaseSet N
    (continuous_closedFormSumRate hM hN hK hP hα₀ hα₁ hσ hε hβ hKG hKu
      spacingRatio φ_r φ_u).continuousOn

/-- Global maximizer attainment for `closedFormSumRate` over the `B`-bit discrete RIS phase-shift
set `discretePhaseSet N B`. -/
theorem exists_isMaxOn_closedFormSumRate_discretePhaseSet
    {K : ℕ} (M N B : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) :
    ∃ θ_star ∈ discretePhaseSet N B,
      IsMaxOn (closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u)
        (discretePhaseSet N B) θ_star :=
  exists_isMaxOn_discretePhaseSet N B
    (closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u)

/-- Increasing the RIS phase-shift quantization bit-width `B₁ ≤ B₂` can only improve or preserve
the achievable `closedFormSumRate` over the discrete feasible set. -/
theorem isMaxOn_closedFormSumRate_discretePhaseSet_le_of_le
    {K M N B₁ B₂ : ℕ} {P α σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    {spacingRatio φ_r : ℝ} {φ_u : Fin K → ℝ} {θ₁ θ₂ : Fin N → ℝ}
    (hB : B₁ ≤ B₂) (h1 : θ₁ ∈ discretePhaseSet N B₁)
    (h2 : IsMaxOn (closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u)
      (discretePhaseSet N B₂) θ₂) :
    closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ₁ ≤
      closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ₂ :=
  isMaxOn_discretePhaseSet_le_of_le hB h1 h2

/-- Any discrete `B`-bit RIS phase vector achieves `closedFormSumRate` at most the continuous
global maximum on `[0, 2π]^N`. -/
theorem isMaxOn_closedFormSumRate_discretePhaseSet_le_continuousPhaseSet
    {K M N B : ℕ} {P α σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    {spacingRatio φ_r : ℝ} {φ_u : Fin K → ℝ} {θ_d θ_c : Fin N → ℝ}
    (hd : θ_d ∈ discretePhaseSet N B)
    (hc : IsMaxOn (closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u)
      (continuousPhaseSet N) θ_c) :
    closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ_d ≤
      closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ_c :=
  isMaxOn_discretePhaseSet_le_continuousPhaseSet hd hc

/-- Monotone nondecreasing sum-rate ascent of the coupled adaptive-inertia PSO algorithm on
`closedFormSumRate`, together with global-best feasibility in `continuousPhaseSet N` and
quantized discrete feasibility in `discretePhaseSet N B`. -/
theorem monotone_adaptivePSO_closedFormSumRate
    {L M N K : ℕ} [NeZero L] (B : ℕ)
    (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ)
    (v_max c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin L → ℝ)
    {X₀ : Fin L → Fin N → ℝ} (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N)
    (V₀ : Fin L → Fin N → ℝ) (st₀ : AdaptiveInertiaRule) :
    let R_sum := closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u
    Monotone (fun t ↦ R_sum (adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest) ∧
      (∀ t : ℕ, (adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈
        continuousPhaseSet N) ∧
      (∀ t : ℕ, circleQuantizedPSOPhase N B
        (adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈
        discretePhaseSet N B) :=
  ⟨monotone_adaptivePSO_sumRate _ v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀,
    adaptivePSOTrajectory_gbest_mem _ v_max c₁ c₂ r₁ r₂ hX₀ V₀ st₀,
    fun _ ↦ circleQuantizedPSOPhase_mem N B _⟩

/-- Monotone nondecreasing sum-rate ascent of the literal unclamped Algorithm 2 (`alg:AAP`,
`arXiv:2103.08871v2`) adaptive-inertia PSO algorithm on `closedFormSumRate`, together with
global-best feasibility in `continuousPhaseSet N` and quantized discrete feasibility in
`discretePhaseSet N B`. -/
theorem monotone_unclampedAdaptivePSO_closedFormSumRate
    {L M N K : ℕ} [NeZero L] (B : ℕ)
    (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ)
    (v_max c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin L → ℝ)
    {X₀ : Fin L → Fin N → ℝ} (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N)
    (V₀ : Fin L → Fin N → ℝ) (st₀ : AdaptiveInertiaRule) :
    let R_sum := closedFormSumRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u
    Monotone
        (fun t ↦ R_sum
          (unclampedAdaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest) ∧
      (∀ t : ℕ,
        (unclampedAdaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈
          continuousPhaseSet N) ∧
      (∀ t : ℕ, circleQuantizedPSOPhase N B
        (unclampedAdaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈
        discretePhaseSet N B) :=
  ⟨monotone_unclampedAdaptivePSO_sumRate _ v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀,
    unclampedAdaptivePSOTrajectory_gbest_mem _ v_max c₁ c₂ r₁ r₂ hX₀ V₀ st₀,
    fun _ ↦ circleQuantizedPSOPhase_mem N B _⟩

end Papers.arxiv_2103_08871

end
