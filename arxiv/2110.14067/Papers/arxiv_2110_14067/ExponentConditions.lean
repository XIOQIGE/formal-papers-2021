/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Block-Scale Exponent Conditions and Normalized Sum Covariance Matrices

Defines the small-block / big-block exponent condition `GaussianApproxExponentCond` together with
its concrete parameter feasibility, $\mathcal{B} = 0$ simplification, $\mathcal{B} = \alpha_p = 0$
degeneration, downstream exponent inequalities, and the normalized partial-sum covariance matrix
`normalizedSumCovMatrix` (with symmetry, positive semidefiniteness, and $L^2$-norm diagonal
identities) for `arXiv:2110.14067`.

## Main declarations

* `Papers.«arxiv-2110.14067».GaussianApproxExponentCond`: block-scale exponent system
  ($0 < \alpha_s < \alpha_l < 1$ and the five growth inequalities in `\eqref{eq.cond_alpha}` /
  `\eqref{eq.condH}`).
* `Papers.«arxiv-2110.14067».gaussianApproxExponentCond_example`,
  `Papers.«arxiv-2110.14067».gaussianApproxExponentCond_zero_beta_iff`,
  `Papers.«arxiv-2110.14067».gaussianApproxExponentCond_zero_zero_iff`,
  `Papers.«arxiv-2110.14067».gaussianApproxExponentCond_zero_zero_third`,
  `Papers.«arxiv-2110.14067».not_gaussianApproxExponentCond_of_one_le`: concrete parameter
  feasibility, fixed-lag simplifications, and negative sharpness check.
* `Papers.«arxiv-2110.14067».GaussianApproxExponentCond.sixteen_sum_lt_one`,
  `Papers.«arxiv-2110.14067».GaussianApproxExponentCond.exists_slack`,
  `Papers.«arxiv-2110.14067».GaussianApproxExponentCond.autocov_boundary_exp_lt_zero`,
  `Papers.«arxiv-2110.14067».GaussianApproxExponentCond.autocorr_rem_exp_lt_zero`,
  `Papers.«arxiv-2110.14067».nonneg_exponent_of_pos_nat_bound`: exponent consequences used in
  Gaussian approximation, lag-window covariance estimation, and simultaneous inference.
* `Papers.«arxiv-2110.14067».normalizedSumCovMatrix`,
  `Papers.«arxiv-2110.14067».normalizedSumCovMatrix_eq_integral_mul`,
  `Papers.«arxiv-2110.14067».sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm`,
  `Papers.«arxiv-2110.14067».isHermitian_normalizedSumCovMatrix`,
  `Papers.«arxiv-2110.14067».posSemidef_normalizedSumCovMatrix`: covariance matrix of normalized
  partial sums $T^{-1/2} \sum_{i = 1}^T Z_{i, k}$ and its spectral/norm properties.

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* `\label{eq.cond_alpha}` (`Arxiv.tex:345-352`) and `\label{eq.condH}` (`Arxiv.tex:463-470`):
  `GaussianApproxExponentCond`.
* Remark 5 (`Arxiv.tex:365-378`): `gaussianApproxExponentCond_example`,
  `gaussianApproxExponentCond_zero_beta_iff`, `gaussianApproxExponentCond_zero_zero_iff`.
* Covariance definitions in `\label{lemma.Gaussian}` (`Arxiv.tex:359-361`), `\label{th.th2}`
  (`Arxiv.tex:484-487`, `505-508`), and `\label{theorem.Gaussian_ARCOEF}` (`Arxiv.tex:699-700`):
  `normalizedSumCovMatrix`, `posSemidef_normalizedSumCovMatrix`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory Real
open scoped ENNReal Matrix NNReal Topology

section ExponentConditions

/-- Small-block and big-block exponent condition (`0 < αs < αl < 1`) controlling the simultaneous
dimension rate `αp` and lag growth rate `ℬ` relative to moment order `m` and dependence decay `α`.
-/
def GaussianApproxExponentCond (m α ℬ αp αs αl : ℝ) : Prop :=
  0 < αs ∧ αs < αl ∧ αl < 1 ∧
  2 * αp / m + 2 * α * ℬ < (α - 1) * αs ∧
  4 * αp / m + 4 * α * ℬ + αs < αl ∧
  12 * αp / m + 12 * α * ℬ + αl < 1 ∧
  4 * α * ℬ < (α - 1) * αs ∧
  8 * α * ℬ + αs < αl

lemma gaussianApproxExponentCond_def (m α ℬ αp αs αl : ℝ) :
    GaussianApproxExponentCond m α ℬ αp αs αl =
      (0 < αs ∧ αs < αl ∧ αl < 1 ∧
      2 * αp / m + 2 * α * ℬ < (α - 1) * αs ∧
      4 * αp / m + 4 * α * ℬ + αs < αl ∧
      12 * αp / m + 12 * α * ℬ + αl < 1 ∧
      4 * α * ℬ < (α - 1) * αs ∧
      8 * α * ℬ + αs < αl) := by rfl

@[grind =]
lemma gaussianApproxExponentCond_iff {m α ℬ αp αs αl : ℝ} :
    GaussianApproxExponentCond m α ℬ αp αs αl ↔
      0 < αs ∧ αs < αl ∧ αl < 1 ∧
      2 * αp / m + 2 * α * ℬ < (α - 1) * αs ∧
      4 * αp / m + 4 * α * ℬ + αs < αl ∧
      12 * αp / m + 12 * α * ℬ + αl < 1 ∧
      4 * α * ℬ < (α - 1) * αs ∧
      8 * α * ℬ + αs < αl := Iff.rfl

/-- Concrete parameter feasibility witness (`m = 20, α = 5 / 2, ℬ = 1 / 80, αp = 1 / 25,
αs = 1 / 6, αl = 1 / 2`). -/
theorem gaussianApproxExponentCond_example :
    GaussianApproxExponentCond 20 (5 / 2) (1 / 80) (1 / 25) (1 / 6) (1 / 2) := by
  rw [gaussianApproxExponentCond_iff]; norm_num

/-- Fixed-lag (`ℬ = 0`) simplification of `GaussianApproxExponentCond` for `1 < α`. -/
theorem gaussianApproxExponentCond_zero_beta_iff {m α αp αs αl : ℝ} (hα : 1 < α) :
    GaussianApproxExponentCond m α 0 αp αs αl ↔
      0 < αs ∧ αs < αl ∧ αl < 1 ∧
      2 * αp / m < (α - 1) * αs ∧
      4 * αp / m + αs < αl ∧
      12 * αp / m + αl < 1 := by
  have hα1 : 0 < α - 1 := by linarith
  rw [gaussianApproxExponentCond_iff]
  simp only [mul_zero, add_zero, zero_add]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, _, _⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, mul_pos hα1 h1, h2⟩⟩

/-- Fixed-lag, fixed-dimension (`ℬ = 0`, `αp = 0`) degeneration of `GaussianApproxExponentCond`
for `1 < α`. -/
theorem gaussianApproxExponentCond_zero_zero_iff {m α αs αl : ℝ} (hα : 1 < α) :
    GaussianApproxExponentCond m α 0 0 αs αl ↔ 0 < αs ∧ αs < αl ∧ αl < 1 := by
  rw [gaussianApproxExponentCond_zero_beta_iff hα]
  have hα1 : 0 < α - 1 := by linarith
  simp only [mul_zero, zero_div, zero_add]
  exact ⟨fun ⟨h1, h2, h3, _, _, _⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, mul_pos hα1 h1, h2, h3⟩⟩

/-- Canonical block-exponent witness `αs = 1 / 3, αl = 2 / 3` when `ℬ = 0` and `αp = 0`. -/
theorem gaussianApproxExponentCond_zero_zero_third {m α : ℝ} (hα : 1 < α) :
    GaussianApproxExponentCond m α 0 0 (1 / 3) (2 / 3) := by
  rw [gaussianApproxExponentCond_zero_zero_iff hα]; norm_num

/-- Combined rate upper bound `16 * αp / m + 16 * α * ℬ < 1` implied by
`GaussianApproxExponentCond`. -/
theorem GaussianApproxExponentCond.sixteen_sum_lt_one {m α ℬ αp αs αl : ℝ}
    (h : GaussianApproxExponentCond m α ℬ αp αs αl) :
    16 * αp / m + 16 * α * ℬ < 1 := by
  obtain ⟨h1, _, _, _, h5, h6, _, _⟩ := gaussianApproxExponentCond_iff.mp h
  rw [mul_div_assoc] at h5 h6 ⊢
  linarith

/-- Sharpness witness: `GaussianApproxExponentCond` is refuted whenever
`1 ≤ 16 * αp / m + 16 * α * ℬ`. -/
theorem not_gaussianApproxExponentCond_of_one_le {m α ℬ αp αs αl : ℝ}
    (h : 1 ≤ 16 * αp / m + 16 * α * ℬ) : ¬ GaussianApproxExponentCond m α ℬ αp αs αl :=
  fun hc ↦ not_lt_of_ge h hc.sixteen_sum_lt_one

/-- Existence of a positive smoothing-rate slack `lmb > 0` keeping all five Gaussian-approximation
block-error exponents strictly negative. -/
theorem GaussianApproxExponentCond.exists_slack {m α ℬ αp αs αl : ℝ}
    (h : GaussianApproxExponentCond m α ℬ αp αs αl) :
    ∃ lmb > 0,
      2 * α * ℬ + 2 * αp / m - (α - 1) * αs + lmb < 0 ∧
      2 * α * ℬ + 2 * αp / m + αs / 2 - αl / 2 + lmb < 0 ∧
      6 * α * ℬ + 6 * αp / m + αl / 2 - 1 / 2 + 3 * lmb < 0 ∧
      4 * α * ℬ + 2 * lmb - (α - 1) * αs < 0 ∧
      4 * α * ℬ + αs / 2 - αl / 2 + 2 * lmb < 0 := by
  obtain ⟨_, _, _, h4, h5, h6, h7, h8⟩ := gaussianApproxExponentCond_iff.mp h
  rw [mul_div_assoc] at h4 h5 h6
  let e1 : ℝ := (α - 1) * αs - (2 * α * ℬ + 2 * (αp / m))
  let e2 : ℝ := (αl - (4 * (αp / m) + 4 * α * ℬ + αs)) / 2
  let e3 : ℝ := (1 - (12 * (αp / m) + 12 * α * ℬ + αl)) / 6
  let e4 : ℝ := ((α - 1) * αs - 4 * α * ℬ) / 2
  let e5 : ℝ := (αl - (8 * α * ℬ + αs)) / 4
  let m45 : ℝ := min e4 e5
  let m345 : ℝ := min e3 m45
  let m2345 : ℝ := min e2 m345
  let m12345 : ℝ := min e1 m2345
  let lmb : ℝ := m12345 / 2
  have hlmb : 0 < lmb := by
    dsimp only [lmb, m12345, m2345, m345, m45, e1, e2, e3, e4, e5]
    exact half_pos (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (lt_min (by linarith) (by linarith)))))
  have hle1 : m12345 ≤ e1 := min_le_left e1 m2345
  have hle2 : m12345 ≤ e2 := (min_le_right e1 m2345).trans (min_le_left e2 m345)
  have hle3 : m12345 ≤ e3 :=
    (min_le_right e1 m2345).trans ((min_le_right e2 m345).trans (min_le_left e3 m45))
  have hle4 : m12345 ≤ e4 :=
    (min_le_right e1 m2345).trans
      ((min_le_right e2 m345).trans ((min_le_right e3 m45).trans (min_le_left e4 e5)))
  have hle5 : m12345 ≤ e5 :=
    (min_le_right e1 m2345).trans
      ((min_le_right e2 m345).trans ((min_le_right e3 m45).trans (min_le_right e4 e5)))
  dsimp only [e1, e2, e3, e4, e5] at hle1 hle2 hle3 hle4 hle5
  have hd : 2 * lmb = m12345 := by dsimp only [lmb]; ring
  refine ⟨lmb, hlmb, ?_, ?_, ?_, by linarith, by linarith⟩ <;>
    · rw [mul_div_assoc]; linarith

/-- Sample autocovariance boundary-truncation exponent inequality under `\eqref{eq.condH}`:
`2 * βX / m + 2 * αX * βX - 1 / 2 + βX / 2 < 0`. -/
theorem GaussianApproxExponentCond.autocov_boundary_exp_lt_zero {m αX βX αs αl : ℝ}
    (hm : 0 < m) (hαX : 2 < αX) (hβX : 0 ≤ βX)
    (h : GaussianApproxExponentCond m αX βX βX αs αl) :
    2 * βX / m + 2 * αX * βX - 1 / 2 + βX / 2 < 0 := by
  have h16 := h.sixteen_sum_lt_one
  have hdiv : 0 ≤ βX / m := div_nonneg hβX hm.le
  have hmul : 2 * βX ≤ αX * βX := mul_le_mul_of_nonneg_right hαX.le hβX
  rw [mul_div_assoc] at h16 ⊢
  linarith

/-- Sample autocorrelation linearization-remainder exponent inequality under `\eqref{eq.condH}`:
`3 * αX * βX + 4 * βX / m - 1 / 2 < 0`. -/
theorem GaussianApproxExponentCond.autocorr_rem_exp_lt_zero {m αX βX αs αl : ℝ}
    (hm : 0 < m) (hαX : 0 ≤ αX) (hβX : 0 ≤ βX)
    (h : GaussianApproxExponentCond m αX βX βX αs αl) :
    3 * αX * βX + 4 * βX / m - 1 / 2 < 0 := by
  have h16 := h.sixteen_sum_lt_one
  have hdiv : 0 ≤ βX / m := div_nonneg hβX hm.le
  have hprod : 0 ≤ αX * βX := mul_nonneg hαX hβX
  rw [mul_div_assoc] at h16 ⊢
  linarith

/-- Any sequence of eventually positive integers `d T ≥ 1` satisfying `d T = O(T^β)` forces
`0 ≤ β`. -/
theorem nonneg_exponent_of_pos_nat_bound {d : ℕ → ℕ} {β : ℝ}
    (hd_pos : ∀ᶠ T in atTop, 1 ≤ d T)
    (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ β) : 0 ≤ β := by
  by_contra hneg; push Not at hneg
  obtain ⟨Cd, _, hd_ev⟩ := hd
  have hlim : Tendsto (fun T : ℕ ↦ Cd * (T : ℝ) ^ β) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by linarith : 0 < -β)).comp
      tendsto_natCast_atTop_atTop).const_mul Cd
    simpa only [Function.comp_def, neg_neg, mul_zero] using h0
  have hlt : ∀ᶠ T : ℕ in atTop, Cd * (T : ℝ) ^ β < 1 := hlim.eventually (gt_mem_nhds one_pos)
  obtain ⟨T, h1, h2, h3⟩ := (hd_pos.and (hd_ev.and hlt)).exists
  have h1' : (1 : ℝ) ≤ (d T : ℝ) := by exact_mod_cast h1
  linarith

end ExponentConditions

/-! ### Normalized Partial-Sum Covariance Matrix -/

section NormalizedSumCovMatrix

/-- Covariance matrix $S_{k_1, k_2} = T^{-1} \sum_{i_1 = 1}^T \sum_{i_2 = 1}^T
\mathbb{E}[Z_{i_1, k_1} Z_{i_2, k_2}]$ of normalized partial sums
$T^{-1/2} \sum_{i = 1}^T Z_{i, k}$. -/
noncomputable def normalizedSumCovMatrix {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℤ → ι → Ω → ℝ) (T : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun k₁ k₂ ↦ (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∫ ω, Z i₁ k₁ ω * Z i₂ k₂ ω ∂P

lemma normalizedSumCovMatrix_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℤ → ι → Ω → ℝ) (T : ℕ) :
    normalizedSumCovMatrix P Z T = Matrix.of fun k₁ k₂ ↦ (T : ℝ)⁻¹ *
      ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        ∫ ω, Z i₁ k₁ ω * Z i₂ k₂ ω ∂P := by rfl

@[simp, grind =]
lemma normalizedSumCovMatrix_apply {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℤ → ι → Ω → ℝ) (T : ℕ) (k₁ k₂ : ι) :
    normalizedSumCovMatrix P Z T k₁ k₂ = (T : ℝ)⁻¹ *
      ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        ∫ ω, Z i₁ k₁ ω * Z i₂ k₂ ω ∂P := by rfl

/-- Product-of-normalized-sums representation of `normalizedSumCovMatrix P Z T k₁ k₂` when
`1 ≤ T` and each summand lies in $L^2(P)$. -/
theorem normalizedSumCovMatrix_eq_integral_mul {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : ℤ → ι → Ω → ℝ} {T : ℕ} (hT : 1 ≤ T) (k₁ k₂ : ι)
    (hmem₁ : ∀ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), MemLp (Z i k₁) 2 P)
    (hmem₂ : ∀ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), MemLp (Z i k₂) 2 P) :
    normalizedSumCovMatrix P Z T k₁ k₂ =
      ∫ ω, ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i k₁ ω) *
        ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i k₂ ω) ∂P := by
  set S : Finset ℤ := Finset.Icc (1 : ℤ) (T : ℤ)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hinv_sq : (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ = (T : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hT_pos.le]
  have hrew : (fun ω ↦ ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ S, Z i k₁ ω) *
      ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ S, Z i k₂ ω)) =
      fun ω ↦ (T : ℝ)⁻¹ * ∑ i₁ ∈ S, ∑ i₂ ∈ S, Z i₁ k₁ ω * Z i₂ k₂ ω := by
    ext ω
    calc ((Real.sqrt (T : ℝ))⁻¹ * ∑ i₁ ∈ S, Z i₁ k₁ ω) *
          ((Real.sqrt (T : ℝ))⁻¹ * ∑ i₂ ∈ S, Z i₂ k₂ ω)
        = ((Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹) *
            ((∑ i₁ ∈ S, Z i₁ k₁ ω) * (∑ i₂ ∈ S, Z i₂ k₂ ω)) := by ring
      _ = (T : ℝ)⁻¹ * ∑ i₁ ∈ S, ∑ i₂ ∈ S, Z i₁ k₁ ω * Z i₂ k₂ ω := by
            rw [hinv_sq, Finset.sum_mul]
            exact congrArg ((T : ℝ)⁻¹ * ·)
              (Finset.sum_congr rfl fun i₁ _ ↦ Finset.mul_sum S (fun i₂ ↦ Z i₂ k₂ ω) (Z i₁ k₁ ω))
  rw [hrew, integral_const_mul, normalizedSumCovMatrix_apply]
  congr 1
  rw [integral_finsetSum S (f := fun i₁ ω ↦ ∑ i₂ ∈ S, Z i₁ k₁ ω * Z i₂ k₂ ω) fun i₁ hi₁ ↦
    integrable_finsetSum S (f := fun i₂ ω ↦ Z i₁ k₁ ω * Z i₂ k₂ ω) fun i₂ hi₂ ↦
      (hmem₁ i₁ hi₁).integrable_mul (hmem₂ i₂ hi₂)]
  exact Finset.sum_congr rfl fun i₁ hi₁ ↦
    (integral_finsetSum S (f := fun i₂ ω ↦ Z i₁ k₁ ω * Z i₂ k₂ ω) fun i₂ hi₂ ↦
      (hmem₁ i₁ hi₁).integrable_mul (hmem₂ i₂ hi₂)).symm

/-- Square root of the `k`-th diagonal entry of `normalizedSumCovMatrix P Z T` equals the $L^2(P)$
norm of the normalized sum $T^{-1/2} \sum_{i = 1}^T Z_{i, k}$. -/
theorem sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {Z : ℤ → ι → Ω → ℝ} {T : ℕ} (hT : 1 ≤ T) (k : ι)
    (hmem : ∀ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), MemLp (Z i k) 2 P) :
    Real.sqrt (normalizedSumCovMatrix P Z T k k) =
      (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i k ω)
        2 P).toReal := by
  set U : Ω → ℝ := fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i k ω
  have hU_mem : MemLp U 2 P := by
    rw [show U = (Real.sqrt (T : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i k by
      ext ω; simp [U, Finset.sum_apply, smul_eq_mul]]
    exact (memLp_finsetSum' _ hmem).const_smul _
  rw [normalizedSumCovMatrix_eq_integral_mul P hT k k hmem hmem,
    show (fun ω ↦ U ω * U ω) = fun ω ↦ ‖U ω‖ ^ (2 : ℝ) by
      ext ω; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]]
  have heq := hU_mem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat] at heq
  rw [heq, ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _), Real.sqrt_eq_rpow]
  congr 1; norm_num

/-- Every `normalizedSumCovMatrix P Z T` is symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_normalizedSumCovMatrix {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℤ → ι → Ω → ℝ) (T : ℕ) : (normalizedSumCovMatrix P Z T).IsHermitian := by
  ext k₁ k₂
  simp only [Matrix.conjTranspose_apply, star_trivial, normalizedSumCovMatrix_apply]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)

/-- Positive semidefiniteness of `normalizedSumCovMatrix P Z T` whenever each summand lies in
$L^2(P)$. -/
theorem posSemidef_normalizedSumCovMatrix {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    (P : Measure Ω) {Z : ℤ → ι → Ω → ℝ} (T : ℕ)
    (hmem : ∀ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∀ k : ι, MemLp (Z i k) 2 P) :
    (normalizedSumCovMatrix P Z T).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_normalizedSumCovMatrix P Z T, fun x ↦ ?_⟩
  by_cases hT : 1 ≤ T
  · set U : ι → Ω → ℝ := fun k ω ↦
      (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i k ω
    have hU : ∀ k : ι, MemLp (U k) 2 P := fun k ↦ by
      rw [show U k = (Real.sqrt (T : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i k by
        ext ω; simp [U, Finset.sum_apply, smul_eq_mul]]
      exact (memLp_finsetSum' _ fun i hi ↦ hmem i hi k).const_smul _
    have hquad : star x ⬝ᵥ (normalizedSumCovMatrix P Z T).mulVec x =
        ∫ ω, (∑ k : ι, x k * U k ω) ^ 2 ∂P := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      simp_rw [normalizedSumCovMatrix_eq_integral_mul P hT _ _
        (fun i hi ↦ hmem i hi _) (fun i hi ↦ hmem i hi _)]
      have hterm : ∀ k₁ k₂ : ι, x k₁ * ((∫ ω, U k₁ ω * U k₂ ω ∂P) * x k₂) =
          ∫ ω, (x k₁ * U k₁ ω) * (x k₂ * U k₂ ω) ∂P := fun k₁ k₂ ↦ by
        rw [show x k₁ * ((∫ ω, U k₁ ω * U k₂ ω ∂P) * x k₂) =
          (x k₁ * x k₂) * ∫ ω, U k₁ ω * U k₂ ω ∂P by ring, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
      change ∑ k₁ : ι, ∑ k₂ : ι, x k₁ * ((∫ ω, U k₁ ω * U k₂ ω ∂P) * x k₂) = _
      simp_rw [hterm]
      rw [Finset.sum_congr rfl (fun k₁ _ ↦ (integral_finsetSum _
          (f := fun k₂ ω ↦ (x k₁ * U k₁ ω) * (x k₂ * U k₂ ω)) fun k₂ _ ↦
          ((hU k₁).const_mul (x k₁)).integrable_mul ((hU k₂).const_mul (x k₂))).symm),
        ← integral_finsetSum _ (f := fun k₁ ω ↦ ∑ k₂ : ι, (x k₁ * U k₁ ω) * (x k₂ * U k₂ ω))
          fun k₁ _ ↦ integrable_finsetSum _ (f := fun k₂ ω ↦ (x k₁ * U k₁ ω) * (x k₂ * U k₂ ω))
          fun k₂ _ ↦ ((hU k₁).const_mul (x k₁)).integrable_mul ((hU k₂).const_mul (x k₂))]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hquad]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · have hT0 : T = 0 := by omega
    subst hT0
    have hzero : normalizedSumCovMatrix P Z 0 = 0 := by
      ext k₁ k₂
      simp [normalizedSumCovMatrix_apply, Matrix.zero_apply]
    rw [hzero, Matrix.zero_mulVec, dotProduct_zero]

end NormalizedSumCovMatrix

end Papers.arxiv_2110_14067
