module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Çankaya, "On the estimating
   equations and objective functions for parameters of exponential power distribution:
   Application for disorder", arXiv:2102.03262 (v1), https://arxiv.org/abs/2102.03262. Original
   paper copyright (c) 2021 Mehmet Niyazi Çankaya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2102_03262.EstimatingEquations
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.GeneralizedNormal.Affine

/-!
# Information-Geometric Ellipsoid Volume, Score Information Criteria, and Error Metrics

This module formalizes the Fisher-information ellipsoid volume, score-based model-selection
information criteria (AIC, cAIC, and BIC), population-score centering and non-degeneracy under the
exponential power law, simulation bias-variance mean squared error decomposition, and sorted
empirical mean absolute error of Mehmet Niyazi Çankaya, *On the estimating equations and objective
functions for parameters of exponential power distribution: Application for disorder*
(`arXiv:2102.03262v1`, Sections 6.1–6.2 and Appendices A.3–A.4).

## Main declarations

* `Papers.«arxiv-2102.03262».fisherEllipsoidVolume`,
  `Papers.«arxiv-2102.03262».fisherEllipsoidVolume_pos`,
  `Papers.«arxiv-2102.03262».strictAntiOn_fisherEllipsoidVolume`,
  `Papers.«arxiv-2102.03262».isMinOn_fisherEllipsoidVolume_iff_isMaxOn`,
  `Papers.«arxiv-2102.03262».fisherEllipsoidVolume_two`,
  `Papers.«arxiv-2102.03262».fisherEllipsoidVolume_three`.
* `Papers.«arxiv-2102.03262».combinedScoreIC`, `Papers.«arxiv-2102.03262».weightedScoreIC`,
  `Papers.«arxiv-2102.03262».aicPenalty`, `Papers.«arxiv-2102.03262».caicPenalty`,
  `Papers.«arxiv-2102.03262».bicPenalty`,
  `Papers.«arxiv-2102.03262».weightedScoreIC_epQScoreMag_one`,
  `Papers.«arxiv-2102.03262».weightedScoreIC_epDistortedScoreMag_zero`,
  `Papers.«arxiv-2102.03262».aicPenalty_lt_caicPenalty`,
  `Papers.«arxiv-2102.03262».tendsto_caicPenalty_atTop`,
  `Papers.«arxiv-2102.03262».aicPenalty_lt_bicPenalty`,
  `Papers.«arxiv-2102.03262».integral_loc_logScore_generalizedNormalMeasure`,
  `Papers.«arxiv-2102.03262».integral_scale_logScore_generalizedNormalMeasure`,
  `Papers.«arxiv-2102.03262».integral_abs_loc_logScore_generalizedNormalMeasure_pos`.
* `Papers.«arxiv-2102.03262».sampleMean`, `Papers.«arxiv-2102.03262».sampleBias`,
  `Papers.«arxiv-2102.03262».sampleVariance`, `Papers.«arxiv-2102.03262».sampleMSE`,
  `Papers.«arxiv-2102.03262».sampleMSE_eq_sampleVariance_add_sq_sampleBias`,
  `Papers.«arxiv-2102.03262».sampleMSE_eq_sampleVariance_iff`,
  `Papers.«arxiv-2102.03262».sortedMAE`, `Papers.«arxiv-2102.03262».sortedMAE_comp_perm`,
  `Papers.«arxiv-2102.03262».sortedMAE_eq_zero_iff`.

## Source correspondence

All references are to `EEq.tex` (`arXiv:2102.03262v1`):
* Section 6.1 (`\label{modelselect}`, `\label{entropygeneratorvol}`): `fisherEllipsoidVolume`,
  `fisherEllipsoidVolume_pos`, `strictAntiOn_fisherEllipsoidVolume`,
  `fisherEllipsoidVolume_lt_iff`, `isMinOn_fisherEllipsoidVolume_iff_isMaxOn`,
  `fisherEllipsoidVolume_two`, `fisherEllipsoidVolume_three`.
* Section 6.2 (`\label{modelselectionICs}`, `\label{AICformula}`, `\label{AICformulalogq}`):
  `combinedScoreIC`, `combinedScoreIC_eq_sum_combinedEPScore`, `weightedScoreIC`,
  `weightedScoreIC_epQScoreMag_one`, `weightedScoreIC_epDistortedScoreMag_zero`, `aicPenalty`,
  `caicPenalty`, `bicPenalty`, `caicPenalty_sub_aicPenalty`, `aicPenalty_lt_caicPenalty`,
  `tendsto_caicPenalty_atTop`, `aicPenalty_lt_bicPenalty`, `aicPenalty_lt_bicPenalty_of_eight_le`,
  `integrable_abs_loc_logScore_generalizedNormalMeasure`,
  `integral_abs_loc_logScore_generalizedNormalMeasure`,
  `integral_abs_loc_logScore_generalizedNormalMeasure_pos`,
  `integrable_loc_logScore_generalizedNormalMeasure`,
  `integral_loc_logScore_generalizedNormalMeasure`,
  `integrable_scale_logScore_generalizedNormalMeasure`,
  `integral_scale_logScore_generalizedNormalMeasure`.
* Appendix A.3 (`\label{secsimulation}`, lines 376 and 391): `sampleMean`, `sampleBias`,
  `sampleVariance`, `sampleMSE`, `sampleVariance_nonneg`, `sampleMSE_nonneg`,
  `sampleMSE_eq_sampleVariance_add_sq_sampleBias`, `sampleMSE_eq_sampleVariance_iff`,
  `sampleVariance_le_sampleMSE`, `sampleVariance_lt_sampleMSE_iff`.
* Appendix A.4 (`\label{secreal}`, `\label{MAEeq}`): `sortedMAE`, `sortedMAE_nonneg`,
  `sortedMAE_self`, `sortedMAE_comm`, `sortedMAE_triangle`, `sortedMAE_comp_perm`,
  `sortedMAE_eq_zero_iff`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2102_03262

/-! ### 1. Information-geometric Fisher ellipsoid volume -/

section FisherEllipsoidVolume

/-- Information-geometric Fisher ellipsoid volume
$\left(\frac{2 \pi v}{n}\right)^{d/2} \frac{1}{\Gamma(d/2 + 1)} \frac{1}{\sqrt{\det F}}$. -/
noncomputable def fisherEllipsoidVolume (n v : ℝ) (d : ℕ) (detF : ℝ) : ℝ :=
  (2 * Real.pi * v / n) ^ ((d : ℝ) / 2) * (1 / Real.Gamma ((d : ℝ) / 2 + 1)) * (1 / √detF)

/-- Definitional unfolding of `fisherEllipsoidVolume`. -/
theorem fisherEllipsoidVolume_def :
    fisherEllipsoidVolume = fun (n v : ℝ) (d : ℕ) (detF : ℝ) ↦
      (2 * Real.pi * v / n) ^ ((d : ℝ) / 2) * (1 / Real.Gamma ((d : ℝ) / 2 + 1)) * (1 / √detF) := by
  rfl

@[simp, grind =]
theorem fisherEllipsoidVolume_apply (n v : ℝ) (d : ℕ) (detF : ℝ) :
    fisherEllipsoidVolume n v d detF =
      (2 * Real.pi * v / n) ^ ((d : ℝ) / 2) * (1 / Real.Gamma ((d : ℝ) / 2 + 1)) * (1 / √detF) := by
  rfl

/-- Strict positivity of `fisherEllipsoidVolume n v d detF` for $n > 0$, $v > 0$, and
$\det F > 0$. -/
theorem fisherEllipsoidVolume_pos {n v detF : ℝ} (hn : 0 < n) (hv : 0 < v) (d : ℕ)
    (hdet : 0 < detF) :
    0 < fisherEllipsoidVolume n v d detF := by
  rw [fisherEllipsoidVolume_apply]
  have hbase : 0 < 2 * Real.pi * v / n := by positivity
  have hpow : 0 < (2 * Real.pi * v / n) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hbase _
  have hΓ : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hsqrt : 0 < √detF := Real.sqrt_pos.mpr hdet
  positivity

/-- Strict antitonicity of `fisherEllipsoidVolume n v d` in $\det F \in (0, \infty)$ when $n > 0$
and $v > 0$. -/
theorem strictAntiOn_fisherEllipsoidVolume {n v : ℝ} (hn : 0 < n) (hv : 0 < v) (d : ℕ) :
    StrictAntiOn (fisherEllipsoidVolume n v d) (Ioi 0) := by
  intro x hx y hy hxy
  rw [fisherEllipsoidVolume_apply, fisherEllipsoidVolume_apply]
  have hbase : 0 < 2 * Real.pi * v / n := by positivity
  have hC : 0 < (2 * Real.pi * v / n) ^ ((d : ℝ) / 2) * (1 / Real.Gamma ((d : ℝ) / 2 + 1)) :=
    mul_pos (Real.rpow_pos_of_pos hbase _)
      (one_div_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
  exact mul_lt_mul_of_pos_left
    (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hx) (Real.sqrt_lt_sqrt hx.le hxy)) hC

/-- Order-reversing comparison: for $n > 0$, $v > 0$, and $x, y > 0$, smaller ellipsoid volume holds
if and only if the Fisher determinant is strictly larger. -/
theorem fisherEllipsoidVolume_lt_iff {n v x y : ℝ} (hn : 0 < n) (hv : 0 < v) (d : ℕ)
    (hx : 0 < x) (hy : 0 < y) :
    fisherEllipsoidVolume n v d y < fisherEllipsoidVolume n v d x ↔ x < y :=
  (strictAntiOn_fisherEllipsoidVolume hn hv d).lt_iff_gt hy hx

/-- Minimizing `fisherEllipsoidVolume n v d ∘ detF` over a parameter set with positive Fisher
determinant is equivalent to maximizing `detF`. -/
theorem isMinOn_fisherEllipsoidVolume_iff_isMaxOn {Θ : Type*} {s : Set Θ} {detF : Θ → ℝ} {θ₀ : Θ}
    {n v : ℝ} (hn : 0 < n) (hv : 0 < v) (d : ℕ)
    (hdet₀ : 0 < detF θ₀) (hpos : ∀ θ ∈ s, 0 < detF θ) :
    IsMinOn (fun θ ↦ fisherEllipsoidVolume n v d (detF θ)) s θ₀ ↔ IsMaxOn detF s θ₀ := by
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, eventually_principal]
  exact forall₂_congr fun θ hθ ↦
    (strictAntiOn_fisherEllipsoidVolume hn hv d).le_iff_ge hdet₀ (hpos θ hθ)

/-- Explicit closed form of `fisherEllipsoidVolume` in dimension $d = 2$ (location-scale Fisher
matrix): $\frac{2 \pi v}{n \sqrt{\det F}}$. -/
theorem fisherEllipsoidVolume_two (n v detF : ℝ) :
    fisherEllipsoidVolume n v 2 detF = 2 * Real.pi * v / (n * √detF) := by
  rw [fisherEllipsoidVolume_apply]
  norm_num [Real.rpow_one]
  ring

/-- Explicit closed form of `fisherEllipsoidVolume` in dimension $d = 3$ (location-scale-shape
Fisher matrix): $\left(\frac{2 \pi v}{n}\right)^{3/2} \frac{4}{3 \sqrt{\pi} \sqrt{\det F}}$. -/
theorem fisherEllipsoidVolume_three (n v detF : ℝ) :
    fisherEllipsoidVolume n v 3 detF =
      (2 * Real.pi * v / n) ^ ((3 : ℝ) / 2) * (4 / (3 * √Real.pi * √detF)) := by
  rw [fisherEllipsoidVolume_apply, Nat.cast_ofNat]
  have hΓ : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √Real.pi := by
    rw [show (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfrac : 1 / (3 / 4 * √Real.pi) = 4 / (3 * √Real.pi) := by field_simp [hpi]
  rw [hΓ, hfrac, mul_assoc, mul_one_div, div_div]

end FisherEllipsoidVolume

/-! ### 2. Score-based information criteria, penalties, and population-score centering -/

section ScoreInformationCriteria

/-- Three-region combined-score information criterion
$\mathrm{IC}_S = 2 \sum_{j = 1}^3 \sum_{i \in R_j} |S_j((x_i - \mu)/\sigma)| + c$. -/
noncomputable def combinedScoreIC {n : ℕ} (k t μ σ α₁ α₂ α₃ : ℝ) (x : Fin n → ℝ) (c : ℝ) : ℝ :=
  2 * (∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
    |epScoreMag (![α₁, α₂, α₃] j) ((x i - μ) / σ)|) + c

/-- Definitional unfolding of `combinedScoreIC`. -/
theorem combinedScoreIC_def {n : ℕ} :
    combinedScoreIC (n := n) = fun k t μ σ α₁ α₂ α₃ x c ↦
      2 * (∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
        |epScoreMag (![α₁, α₂, α₃] j) ((x i - μ) / σ)|) + c := by rfl

@[simp, grind =]
theorem combinedScoreIC_apply {n : ℕ} (k t μ σ α₁ α₂ α₃ : ℝ) (x : Fin n → ℝ) (c : ℝ) :
    combinedScoreIC k t μ σ α₁ α₂ α₃ x c =
      2 * (∑ j : Fin 3, ∑ i ∈ epRegion k t μ σ x j,
        |epScoreMag (![α₁, α₂, α₃] j) ((x i - μ) / σ)|) + c := by rfl

/-- Single-sum representation of `combinedScoreIC` in terms of `combinedEPScore` when $-k \le t$. -/
theorem combinedScoreIC_eq_sum_combinedEPScore {n : ℕ} {k t : ℝ} (hkt : -k ≤ t)
    (μ σ α₁ α₂ α₃ : ℝ) (x : Fin n → ℝ) (c : ℝ) :
    combinedScoreIC k t μ σ α₁ α₂ α₃ x c =
      2 * (∑ i : Fin n, |combinedEPScore k t α₁ α₂ α₃ ((x i - μ) / σ)|) + c := by
  rw [combinedScoreIC_apply,
    ← sum_epRegion hkt μ σ x (fun i ↦ |combinedEPScore k t α₁ α₂ α₃ ((x i - μ) / σ)|),
    Fin.sum_univ_three, Fin.sum_univ_three]
  congr 2
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [epRegion_zero, Finset.mem_filter] at hi; simp [combinedEPScore_apply, hi.2]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [epRegion_one, Finset.mem_filter] at hi
    simp [combinedEPScore_apply, not_lt.mpr hi.2.1, hi.2.2]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [epRegion_two, Finset.mem_filter] at hi
    simp [combinedEPScore_apply, not_lt.mpr (by linarith [hi.2] : -k ≤ (x i - μ) / σ),
      not_le.mpr hi.2]

/-- Weighted-score information criterion $\mathrm{IC}_{S_w} = 2 \sum_{i = 1}^n |S(x_i)| + c$
(instantiated by `epQScoreMag` for MqLE and `epDistortedScoreMag` for MDLE). -/
noncomputable def weightedScoreIC {n : ℕ} (S : ℝ → ℝ) (x : Fin n → ℝ) (c : ℝ) : ℝ :=
  2 * (∑ i : Fin n, |S (x i)|) + c

/-- Definitional unfolding of `weightedScoreIC`. -/
theorem weightedScoreIC_def {n : ℕ} :
    weightedScoreIC (n := n) = fun S x c ↦ 2 * (∑ i : Fin n, |S (x i)|) + c := by rfl

@[simp, grind =]
theorem weightedScoreIC_apply {n : ℕ} (S : ℝ → ℝ) (x : Fin n → ℝ) (c : ℝ) :
    weightedScoreIC S x c = 2 * (∑ i : Fin n, |S (x i)|) + c := by rfl

/-- At $q = 1$, `weightedScoreIC (epQScoreMag 1 μ σ α)` coincides with homogeneous
`combinedScoreIC k t μ σ α α α` whenever $-k \le t$. -/
theorem weightedScoreIC_epQScoreMag_one {n : ℕ} {k t : ℝ} (hkt : -k ≤ t)
    (μ σ α : ℝ) (x : Fin n → ℝ) (c : ℝ) :
    weightedScoreIC (epQScoreMag 1 μ σ α) x c = combinedScoreIC k t μ σ α α α x c := by
  rw [combinedScoreIC_eq_sum_combinedEPScore hkt, weightedScoreIC_apply]
  simp_rw [epQScoreMag_one, combinedEPScore_const]

/-- At $\beta = 0$, `weightedScoreIC (epDistortedScoreMag 0 μ σ α)` coincides with homogeneous
`combinedScoreIC k t μ σ α α α` whenever $\sigma > 0$, $\alpha > 0$, and $-k \le t$. -/
theorem weightedScoreIC_epDistortedScoreMag_zero {n : ℕ} {k t σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hkt : -k ≤ t) (μ : ℝ) (x : Fin n → ℝ) (c : ℝ) :
    weightedScoreIC (epDistortedScoreMag 0 μ σ α) x c = combinedScoreIC k t μ σ α α α x c := by
  rw [combinedScoreIC_eq_sum_combinedEPScore hkt, weightedScoreIC_apply]
  simp_rw [epDistortedScoreMag_zero hσ hα, combinedEPScore_const]

/-- Akaike information criterion penalty $c_{\mathrm{AIC}}(p) = 2 p$. -/
noncomputable def aicPenalty (p : ℕ) : ℝ := 2 * (p : ℝ)

/-- Definitional unfolding of `aicPenalty`. -/
theorem aicPenalty_def : aicPenalty = fun p : ℕ ↦ 2 * (p : ℝ) := by rfl

@[simp, grind =]
theorem aicPenalty_apply (p : ℕ) : aicPenalty p = 2 * (p : ℝ) := by rfl

/-- Corrected Akaike information criterion penalty
$c_{\mathrm{cAIC}}(p, n) = \frac{2 p n}{n - p - 1}$. -/
noncomputable def caicPenalty (p n : ℕ) : ℝ :=
  2 * (p : ℝ) * (n : ℝ) / ((n : ℝ) - (p : ℝ) - 1)

/-- Definitional unfolding of `caicPenalty`. -/
theorem caicPenalty_def :
    caicPenalty = fun p n : ℕ ↦ 2 * (p : ℝ) * (n : ℝ) / ((n : ℝ) - (p : ℝ) - 1) := by rfl

@[simp, grind =]
theorem caicPenalty_apply (p n : ℕ) :
    caicPenalty p n = 2 * (p : ℝ) * (n : ℝ) / ((n : ℝ) - (p : ℝ) - 1) := by rfl

/-- Bayesian information criterion penalty $c_{\mathrm{BIC}}(p, n) = p \log n$. -/
noncomputable def bicPenalty (p n : ℕ) : ℝ := (p : ℝ) * Real.log (n : ℝ)

/-- Definitional unfolding of `bicPenalty`. -/
theorem bicPenalty_def : bicPenalty = fun p n : ℕ ↦ (p : ℝ) * Real.log (n : ℝ) := by rfl

@[simp, grind =]
theorem bicPenalty_apply (p n : ℕ) : bicPenalty p n = (p : ℝ) * Real.log (n : ℝ) := by rfl

/-- Exact finite-sample penalty excess
$c_{\mathrm{cAIC}}(p, n) - c_{\mathrm{AIC}}(p) = \frac{2 p (p + 1)}{n - p - 1}$ for $n > p + 1$. -/
theorem caicPenalty_sub_aicPenalty {p n : ℕ} (hn : p + 1 < n) :
    caicPenalty p n - aicPenalty p = 2 * (p : ℝ) * ((p : ℝ) + 1) / ((n : ℝ) - (p : ℝ) - 1) := by
  have hlt : (p : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hn
  have hden : (n : ℝ) - (p : ℝ) - 1 ≠ 0 := by linarith
  rw [caicPenalty_apply, aicPenalty_apply]
  field_simp [hden]; ring

/-- Strict inequality `aicPenalty p < caicPenalty p n` whenever $p \ge 1$ and $n > p + 1$. -/
theorem aicPenalty_lt_caicPenalty {p n : ℕ} (hp : 1 ≤ p) (hn : p + 1 < n) :
    aicPenalty p < caicPenalty p n := by
  rw [← sub_pos, caicPenalty_sub_aicPenalty hn]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr ( Nat.succ_le_iff.mp hp )
  have hlt : (p : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by positivity) (by linarith)

/-- Large-sample convergence $\lim_{n \to \infty} c_{\mathrm{cAIC}}(p, n) = c_{\mathrm{AIC}}(p)$. -/
theorem tendsto_caicPenalty_atTop (p : ℕ) :
    Tendsto (fun n : ℕ ↦ caicPenalty p n) atTop (𝓝 (aicPenalty p)) := by
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) - (p : ℝ) - 1) atTop atTop := by
    rw [show (fun n : ℕ ↦ (n : ℝ) - (p : ℝ) - 1) = fun n : ℕ ↦ (n : ℝ) + (-(p : ℝ) - 1) by
      ext n; ring]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hrem : Tendsto
      (fun n : ℕ ↦ 2 * (p : ℝ) * ((p : ℝ) + 1) / ((n : ℝ) - (p : ℝ) - 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hden).const_mul (2 * (p : ℝ) * ((p : ℝ) + 1))
  have hlim : Tendsto
      (fun n : ℕ ↦ aicPenalty p + 2 * (p : ℝ) * ((p : ℝ) + 1) / ((n : ℝ) - (p : ℝ) - 1))
      atTop (𝓝 (aicPenalty p)) := by
    simpa [add_zero] using hrem.const_add (aicPenalty p)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (p + 1)] with n hn
  linarith [caicPenalty_sub_aicPenalty hn]

/-- Strict inequality `aicPenalty p < bicPenalty p n` whenever $p \ge 1$ and $e^2 < n$. -/
theorem aicPenalty_lt_bicPenalty {p n : ℕ} (hp : 1 ≤ p) (hn : Real.exp 2 < (n : ℝ)) :
    aicPenalty p < bicPenalty p n := by
  rw [aicPenalty_apply, bicPenalty_apply, mul_comm 2 (p : ℝ)]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hp)
  have hlog : 2 < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hn
  exact mul_lt_mul_of_pos_left hlog hp_pos

/-- Concrete sample-size threshold: `aicPenalty p < bicPenalty p n` for all $p \ge 1$ and
$n \ge 8$. -/
theorem aicPenalty_lt_bicPenalty_of_eight_le {p n : ℕ} (hp : 1 ≤ p) (hn : 8 ≤ n) :
    aicPenalty p < bicPenalty p n := by
  refine aicPenalty_lt_bicPenalty hp (lt_of_lt_of_le ?_ (by exact_mod_cast hn : (8 : ℝ) ≤ (n : ℝ)))
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [hexp2, Real.exp_one_lt_d9, Real.exp_pos 1]

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun x : ℝ ↦ if x < 0 then (-1 : ℝ) else if 0 < x then 1 else 0 := by
    ext x; rfl
  rw [heq]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma ae_abs_loc_logScore_eq {σ α : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    (fun x : ℝ ↦ |(α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)|) =ᵐ[
      generalizedNormalMeasure μ σ α]
      fun x : ℝ ↦ (|α| / σ ^ α) * |x - μ| ^ (α - 1) := by
  have hae : ∀ᵐ x ∂generalizedNormalMeasure μ σ α, x ≠ μ := by
    rw [ae_iff]; simp
  filter_upwards [hae] with x hx
  have hsign : |Real.sign (x - μ)| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero (x - μ) (sub_ne_zero.mpr hx) with hs | hs <;> simp [hs]
  have hσpow : σ * σ ^ (α - 1) = σ ^ α := by
    calc
      σ * σ ^ (α - 1) = σ ^ (1 : ℝ) * σ ^ (α - 1) := by rw [Real.rpow_one]
      _ = σ ^ α := by rw [← Real.rpow_add hσ]; congr 1; ring
  rw [abs_mul, abs_mul, hsign, mul_one, abs_div, abs_of_pos hσ,
    abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hσ.le) _),
    Real.div_rpow (abs_nonneg _) hσ.le, div_mul_div_comm, hσpow]
  ring

/-- Integrability of the absolute location log-score under `generalizedNormalMeasure μ σ α` for
$\sigma > 0$ and $\alpha > 0$. -/
theorem integrable_abs_loc_logScore_generalizedNormalMeasure {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Integrable (fun x : ℝ ↦ |(α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)|)
      (generalizedNormalMeasure μ σ α) := by
  have hrpow : Integrable (fun x : ℝ ↦ |x - μ| ^ (α - 1)) (generalizedNormalMeasure μ σ α) :=
    (integrable_rpow_abs_sub_generalizedNormalMeasure_iff hσ hα μ).mpr (by linarith)
  exact (hrpow.const_mul (|α| / σ ^ α)).congr (ae_abs_loc_logScore_eq hσ μ).symm

/-- Exact population expectation of the absolute location log-score under
`generalizedNormalMeasure μ σ α`: $\frac{\alpha}{\sigma \Gamma(\alpha^{-1})}$ ($\sigma > 0$,
$\alpha > 0$). -/
theorem integral_abs_loc_logScore_generalizedNormalMeasure {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    ∫ x, |(α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)|
        ∂generalizedNormalMeasure μ σ α =
      α / (σ * Real.Gamma α⁻¹) := by
  rw [integral_congr_ae (ae_abs_loc_logScore_eq hσ μ), integral_const_mul,
    integral_rpow_abs_sub_generalizedNormalMeasure hσ hα (by linarith : -1 < α - 1) μ,
    abs_of_pos hα, sub_add_cancel, div_self hα.ne', Real.Gamma_one, mul_one]
  have hσpow : σ * σ ^ (α - 1) = σ ^ α := by
    calc
      σ * σ ^ (α - 1) = σ ^ (1 : ℝ) * σ ^ (α - 1) := by rw [Real.rpow_one]
      _ = σ ^ α := by rw [← Real.rpow_add hσ]; congr 1; ring
  rw [← hσpow]
  have hpos : σ ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
  have hΓ : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  field_simp [hσ.ne', hpos, hΓ]

/-- Strict positivity of the population absolute location log-score expectation under
`generalizedNormalMeasure μ σ α` ($\sigma > 0$, $\alpha > 0$). -/
theorem integral_abs_loc_logScore_generalizedNormalMeasure_pos {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    0 < ∫ x, |(α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)|
      ∂generalizedNormalMeasure μ σ α := by
  rw [integral_abs_loc_logScore_generalizedNormalMeasure hσ hα μ]
  have hΓ : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
  positivity

/-- Integrability of the signed location log-score under `generalizedNormalMeasure μ σ α` for
$\sigma > 0$ and $\alpha > 0$. -/
theorem integrable_loc_logScore_generalizedNormalMeasure {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Integrable (fun x : ℝ ↦ (α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ))
      (generalizedNormalMeasure μ σ α) := by
  have hm : Measurable (fun x : ℝ ↦ (α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)) :=
    (measurable_const.mul
      (((continuous_abs.measurable.comp (measurable_id.sub_const μ)).div_const σ).pow_const
        (α - 1))).mul
      (measurable_real_sign.comp (measurable_id.sub_const μ))
  rw [← integrable_norm_iff hm.aestronglyMeasurable]
  exact integrable_abs_loc_logScore_generalizedNormalMeasure hσ hα μ

/-- Population location-score centering: the expectation of the signed location log-score under
`generalizedNormalMeasure μ σ α` vanishes identically ($\sigma > 0$, $\alpha > 0$). -/
theorem integral_loc_logScore_generalizedNormalMeasure {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    ∫ x, (α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)
      ∂generalizedNormalMeasure μ σ α = 0 := by
  set g : ℝ → ℝ := fun x ↦ (α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)
  have hg_int : Integrable g (generalizedNormalMeasure μ σ α) :=
    integrable_loc_logScore_generalizedNormalMeasure hσ hα μ
  have hmap := generalizedNormalMeasure_map_two_mul_sub μ σ α
  have hT : Measurable (fun x : ℝ ↦ 2 * μ - x) := measurable_const.sub measurable_id
  have hg_aesm : AEStronglyMeasurable g ((generalizedNormalMeasure μ σ α).map
      (fun x ↦ 2 * μ - x)) := by
    rw [hmap]; exact hg_int.aestronglyMeasurable
  have hrefl : ∫ x, g x ∂generalizedNormalMeasure μ σ α =
      ∫ x, g (2 * μ - x) ∂generalizedNormalMeasure μ σ α := by
    conv_lhs => rw [← hmap]
    exact integral_map hT.aemeasurable hg_aesm
  have hodd : ∀ x : ℝ, g (2 * μ - x) = -g x := fun x ↦ by
    simp only [g, show 2 * μ - x - μ = -(x - μ) by ring, abs_neg, Real.sign_neg, mul_neg]
  simp_rw [hodd, integral_neg] at hrefl
  linarith

/-- Integrability of the scale log-score under `generalizedNormalMeasure μ σ α` for $\sigma > 0$
and $\alpha > 0$. -/
theorem integrable_scale_logScore_generalizedNormalMeasure {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    Integrable (fun x : ℝ ↦ -1 / σ + (α / σ) * (|x - μ| / σ) ^ α)
      (generalizedNormalMeasure μ σ α) := by
  have hrpow : Integrable (fun x : ℝ ↦ |x - μ| ^ α) (generalizedNormalMeasure μ σ α) :=
    (integrable_rpow_abs_sub_generalizedNormalMeasure_iff hσ hα μ).mpr (by linarith)
  have heq : (fun x : ℝ ↦ -1 / σ + (α / σ) * (|x - μ| / σ) ^ α) =
      fun x : ℝ ↦ -1 / σ + (α / (σ * σ ^ α)) * |x - μ| ^ α := by
    ext x; rw [Real.div_rpow (abs_nonneg _) hσ.le]; ring
  rw [heq]
  exact (integrable_const (-1 / σ)).add (hrpow.const_mul _)

/-- Population scale-score centering: the expectation of the scale log-score under
`generalizedNormalMeasure μ σ α` vanishes identically ($\sigma > 0$, $\alpha > 0$). -/
theorem integral_scale_logScore_generalizedNormalMeasure {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (μ : ℝ) :
    ∫ x, (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α) ∂generalizedNormalMeasure μ σ α = 0 := by
  have hrpow : Integrable (fun x : ℝ ↦ |x - μ| ^ α) (generalizedNormalMeasure μ σ α) :=
    (integrable_rpow_abs_sub_generalizedNormalMeasure_iff hσ hα μ).mpr (by linarith)
  have heq : (fun x : ℝ ↦ -1 / σ + (α / σ) * (|x - μ| / σ) ^ α) =
      fun x : ℝ ↦ -1 / σ + (α / (σ * σ ^ α)) * |x - μ| ^ α := by
    ext x; rw [Real.div_rpow (abs_nonneg _) hσ.le]; ring
  have hprob : IsProbabilityMeasure (generalizedNormalMeasure μ σ α) :=
    isProbabilityMeasure_generalizedNormalMeasure hσ hα μ
  have huniv : (generalizedNormalMeasure μ σ α).real univ = 1 := by
    rw [Measure.real, hprob.measure_univ, ENNReal.toReal_one]
  rw [heq, integral_add (integrable_const _) (hrpow.const_mul _), integral_const, huniv, one_smul,
    integral_const_mul, integral_rpow_abs_sub_generalizedNormalMeasure hσ hα (by linarith) μ]
  have hΓ1 : Real.Gamma ((α + 1) / α) = α⁻¹ * Real.Gamma α⁻¹ := by
    rw [show (α + 1) / α = α⁻¹ + 1 by field_simp [hα.ne']; ring,
      Real.Gamma_add_one (inv_ne_zero hα.ne')]
  rw [hΓ1]
  have hσpow : σ ^ α ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
  have hΓ : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  field_simp [hσ.ne', hα.ne', hσpow, hΓ]; ring

end ScoreInformationCriteria

/-! ### 3. Simulation MSE bias-variance decomposition and sorted empirical MAE -/

section SimulationAndEmpiricalMetrics

/-- Empirical mean $\bar{\theta} = \frac{1}{m} \sum_{j = 1}^m \hat{\theta}_j$ across $m$ Monte
Carlo replications. -/
noncomputable def sampleMean {m : ℕ} (θHat : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, θHat j

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {m : ℕ} :
    sampleMean (m := m) = fun θHat ↦ (1 / (m : ℝ)) * ∑ j : Fin m, θHat j := by rfl

@[simp, grind =]
theorem sampleMean_apply {m : ℕ} (θHat : Fin m → ℝ) :
    sampleMean θHat = (1 / (m : ℝ)) * ∑ j : Fin m, θHat j := by rfl

/-- Empirical bias $\widehat{\mathrm{Bias}}(\hat{\theta}) = \bar{\theta} - \theta$. -/
noncomputable def sampleBias {m : ℕ} (θHat : Fin m → ℝ) (θ : ℝ) : ℝ := sampleMean θHat - θ

/-- Definitional unfolding of `sampleBias`. -/
theorem sampleBias_def {m : ℕ} :
    sampleBias (m := m) = fun θHat θ ↦ sampleMean θHat - θ := by rfl

@[simp, grind =]
theorem sampleBias_apply {m : ℕ} (θHat : Fin m → ℝ) (θ : ℝ) :
    sampleBias θHat θ = sampleMean θHat - θ := by rfl

/-- Simulated variance $\widehat{\mathrm{Var}}(\hat{\theta}) =
\frac{1}{m} \sum_{j = 1}^m (\hat{\theta}_j - \bar{\theta})^2$. -/
noncomputable def sampleVariance {m : ℕ} (θHat : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, (θHat j - sampleMean θHat) ^ 2

/-- Definitional unfolding of `sampleVariance`. -/
theorem sampleVariance_def {m : ℕ} :
    sampleVariance (m := m) = fun θHat ↦
      (1 / (m : ℝ)) * ∑ j : Fin m, (θHat j - sampleMean θHat) ^ 2 := by rfl

@[simp, grind =]
theorem sampleVariance_apply {m : ℕ} (θHat : Fin m → ℝ) :
    sampleVariance θHat = (1 / (m : ℝ)) * ∑ j : Fin m, (θHat j - sampleMean θHat) ^ 2 := by rfl

/-- Simulated mean squared error $\widehat{\mathrm{MSE}}(\hat{\theta}) =
\frac{1}{m} \sum_{j = 1}^m (\hat{\theta}_j - \theta)^2$. -/
noncomputable def sampleMSE {m : ℕ} (θHat : Fin m → ℝ) (θ : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, (θHat j - θ) ^ 2

/-- Definitional unfolding of `sampleMSE`. -/
theorem sampleMSE_def {m : ℕ} :
    sampleMSE (m := m) = fun θHat θ ↦ (1 / (m : ℝ)) * ∑ j : Fin m, (θHat j - θ) ^ 2 := by rfl

@[simp, grind =]
theorem sampleMSE_apply {m : ℕ} (θHat : Fin m → ℝ) (θ : ℝ) :
    sampleMSE θHat θ = (1 / (m : ℝ)) * ∑ j : Fin m, (θHat j - θ) ^ 2 := by rfl

/-- Nonnegativity of `sampleVariance θHat`. -/
theorem sampleVariance_nonneg {m : ℕ} (θHat : Fin m → ℝ) : 0 ≤ sampleVariance θHat :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `sampleMSE θHat θ`. -/
theorem sampleMSE_nonneg {m : ℕ} (θHat : Fin m → ℝ) (θ : ℝ) : 0 ≤ sampleMSE θHat θ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact bias-variance identity $\widehat{\mathrm{MSE}}(\hat{\theta}) =
\widehat{\mathrm{Var}}(\hat{\theta}) + \widehat{\mathrm{Bias}}(\hat{\theta})^2$ for $m \ge 1$. -/
theorem sampleMSE_eq_sampleVariance_add_sq_sampleBias {m : ℕ} (hm : 0 < m)
    (θHat : Fin m → ℝ) (θ : ℝ) :
    sampleMSE θHat θ = sampleVariance θHat + (sampleBias θHat θ) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hcenter : ∑ j : Fin m, (θHat j - sampleMean θHat) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sampleMean_apply]
    field_simp [hm_ne]; ring
  have hexpand : ∑ j : Fin m, (θHat j - θ) ^ 2 =
      ∑ j : Fin m, (θHat j - sampleMean θHat) ^ 2 +
        2 * (sampleMean θHat - θ) * (∑ j : Fin m, (θHat j - sampleMean θHat)) +
        (m : ℝ) * (sampleMean θHat - θ) ^ 2 := by
    have hpt : ∀ j : Fin m, (θHat j - θ) ^ 2 =
        ((θHat j - sampleMean θHat) ^ 2 + 2 * (sampleMean θHat - θ) * (θHat j - sampleMean θHat)) +
          (sampleMean θHat - θ) ^ 2 := fun j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [sampleMSE_apply, sampleVariance_apply, sampleBias_apply, hexpand, hcenter]
  field_simp [hm_ne]; ring

/-- Zero-bias characterization: $\widehat{\mathrm{MSE}}(\hat{\theta}) =
\widehat{\mathrm{Var}}(\hat{\theta})$ if and only if $\widehat{\mathrm{Bias}}(\hat{\theta}) = 0$
($m \ge 1$). -/
theorem sampleMSE_eq_sampleVariance_iff {m : ℕ} (hm : 0 < m) (θHat : Fin m → ℝ) (θ : ℝ) :
    sampleMSE θHat θ = sampleVariance θHat ↔ sampleBias θHat θ = 0 := by
  rw [sampleMSE_eq_sampleVariance_add_sq_sampleBias hm, add_eq_left, sq_eq_zero_iff]

/-- Simulated variance is bounded above by simulated MSE for $m \ge 1$. -/
theorem sampleVariance_le_sampleMSE {m : ℕ} (hm : 0 < m) (θHat : Fin m → ℝ) (θ : ℝ) :
    sampleVariance θHat ≤ sampleMSE θHat θ := by
  rw [sampleMSE_eq_sampleVariance_add_sq_sampleBias hm]
  linarith [sq_nonneg (sampleBias θHat θ)]

/-- Strict inequality $\widehat{\mathrm{Var}}(\hat{\theta}) < \widehat{\mathrm{MSE}}(\hat{\theta})$
holds if and only if the empirical bias is nonzero ($m \ge 1$). -/
theorem sampleVariance_lt_sampleMSE_iff {m : ℕ} (hm : 0 < m) (θHat : Fin m → ℝ) (θ : ℝ) :
    sampleVariance θHat < sampleMSE θHat θ ↔ sampleBias θHat θ ≠ 0 := by
  rw [sampleMSE_eq_sampleVariance_add_sq_sampleBias hm, lt_add_iff_pos_right, sq_pos_iff]

/-- Sorted empirical mean absolute error
$\mathrm{MAE}(x, y) = \frac{1}{n} \sum_{i = 1}^n |x_{(i)} - y_{(i)}|$ between order statistics of
two samples $x, y : \mathrm{Fin}\, n \to \mathbb{R}$. -/
noncomputable def sortedMAE {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, |(x ∘ Tuple.sort x) i - (y ∘ Tuple.sort y) i|

/-- Definitional unfolding of `sortedMAE`. -/
theorem sortedMAE_def {n : ℕ} :
    sortedMAE (n := n) = fun x y ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, |(x ∘ Tuple.sort x) i - (y ∘ Tuple.sort y) i| := by rfl

@[simp, grind =]
theorem sortedMAE_apply {n : ℕ} (x y : Fin n → ℝ) :
    sortedMAE x y =
      (1 / (n : ℝ)) * ∑ i : Fin n, |(x ∘ Tuple.sort x) i - (y ∘ Tuple.sort y) i| := by rfl

/-- Nonnegativity of `sortedMAE x y`. -/
theorem sortedMAE_nonneg {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ sortedMAE x y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Reflexivity `sortedMAE x x = 0`. -/
theorem sortedMAE_self {n : ℕ} (x : Fin n → ℝ) : sortedMAE x x = 0 := by simp [sortedMAE_apply]

/-- Symmetry `sortedMAE x y = sortedMAE y x`. -/
theorem sortedMAE_comm {n : ℕ} (x y : Fin n → ℝ) : sortedMAE x y = sortedMAE y x := by
  rw [sortedMAE_apply, sortedMAE_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _

/-- Triangle inequality `sortedMAE x z ≤ sortedMAE x y + sortedMAE y z`. -/
theorem sortedMAE_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    sortedMAE x z ≤ sortedMAE x y + sortedMAE y z := by
  rw [sortedMAE_apply, sortedMAE_apply, sortedMAE_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ abs_sub_le _ ((y ∘ Tuple.sort y) i) _) (by positivity)

/-- Permutation invariance `sortedMAE (x ∘ π) (y ∘ τ) = sortedMAE x y` under arbitrary sample
re-indexings $\pi, \tau \in S_n$. -/
theorem sortedMAE_comp_perm {n : ℕ} (x y : Fin n → ℝ) (π τ : Equiv.Perm (Fin n)) :
    sortedMAE (x ∘ π) (y ∘ τ) = sortedMAE x y := by
  rw [sortedMAE_apply, sortedMAE_apply, Tuple.comp_perm_comp_sort_eq_comp_sort,
    Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- Identity of indiscernibles up to sorting: for $n \ge 1$, `sortedMAE x y = 0` if and only if the
order-statistic tuples `x ∘ Tuple.sort x` and `y ∘ Tuple.sort y` coincide. -/
theorem sortedMAE_eq_zero_iff {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    sortedMAE x y = 0 ↔ x ∘ Tuple.sort x = y ∘ Tuple.sort y := by
  have hinv_ne : (1 : ℝ) / (n : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_pos.mpr hn).ne'
  rw [sortedMAE_apply, mul_eq_zero, or_iff_right hinv_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, true_implies, abs_eq_zero, sub_eq_zero, funext_iff]

end SimulationAndEmpiricalMetrics

end Papers.arxiv_2102_03262
