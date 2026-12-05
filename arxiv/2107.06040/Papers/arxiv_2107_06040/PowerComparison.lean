module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06040.PowerAux
public import Papers.arxiv_2107_06040.PowerTailBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Asymptotic Power Comparison between CCT and MAX (v4 Theorem 5; Lean identifiers `theorem3_*`)

Callback-free formalization of Theorem 5 (`TSA-MAIN-With-Details-With_supp.tex:332–335,
1462–1530`, named `theorem3_*` in Lean) of `arXiv:2107.06040v4` (*The Cauchy Combination Test under
Arbitrary Dependence Structures* by Mingya Long, Zhengbang Li, Wei Zhang, and Qizhai Li) under
normalized simplex weights `IsCctWeights (ω n)` and standard Lean axioms:

1. `theorem3_cct_asymptotic_power_ge_max`: threshold-slack regime (`IsCctWeights`,
   `|Ωc| ≤ m^κ` with `κ < 1/2`, null weights `ω_j ≤ C₁ / m`, signal strength
   `|μ_j| ≥ √(2 log m) + 1`, and `0 < log(c₀ / (π (C_α + M))) + η_{1-α}`), together with
   its inhabited witness `theorem3_cct_asymptotic_power_ge_max_inhabited` (`α = 1/4`, `R = 1`).
2. `theorem3_cct_asymptotic_power_ge_max_of_detectable_signal`: arbitrary `R.PosDef`,
   single strong signal `|μ_{j₀}| ≥ √(2 r log m)` (`r > 2`), any `α ∈ (0, 1)`.
3. `theorem3_cct_asymptotic_power_ge_max_of_indep_detectable`: `R = 1` and null remainder
   (`μ_j = 0` for `j ≠ j₀`), sharp threshold `r > 1`, any `α ∈ (0, 1)`.
4. `theorem3_cct_asymptotic_power_ge_max_of_sparse_null_detectable`: arbitrary `R.PosDef`,
   sparse nulls `|Ωc| ≤ m^κ` (`0 ≤ κ < 1`), `r > κ + 1`, any `α ∈ (0, 1)`.

## Main declarations

- `Papers.arxiv_2107_06040.theorem3_cct_asymptotic_power_ge_max`
- `Papers.arxiv_2107_06040.theorem3_cct_asymptotic_power_ge_max_inhabited`
- `Papers.arxiv_2107_06040.theorem3_cct_asymptotic_power_ge_max_of_detectable_signal`
- `Papers.arxiv_2107_06040.theorem3_cct_asymptotic_power_ge_max_of_indep_detectable`
- `Papers.arxiv_2107_06040.theorem3_cct_asymptotic_power_ge_max_of_sparse_null_detectable`

## Formalization notes

- Counterexamples to the contradictory `|Ω| = m^ν ∧ |Ωc| = m^κ` assumption, threshold-slack
  failure at `α = 0.05` under `IsCctWeights`, `min ω_i = O(1/m)` (`ω = ![0, 1]`), and sparse
  small-signal-weight failure at `α = 0.05` appear in `PowerCounterexamples.lean` and
  `PowerSparseCounterexample.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped Topology Matrix NNReal

private lemma ar1CorrelationMatrix_apply (m : ℕ) (ρ : ℝ) (i j : Fin m) :
    ar1CorrelationMatrix m ρ i j = ρ ^ ((i : ℤ) - (j : ℤ)).natAbs := rfl

private lemma power_ge_max_of_cct_tendsto_one {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    {μ : ∀ n, EuclideanSpace ℝ (Fin (m n))}
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {ω : ∀ n, Fin (m n) → ℝ} {α : ℝ} {rem : ℕ → ℝ}
    (h1 : Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
      {z : EuclideanSpace ℝ (Fin (m n)) |
        cauchyUpperQuantile α <
          cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))}) atTop (𝓝 1)) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          gumbelUpperQuantile α <
            (Real.sqrt (maxStatistic z) - maxAbsLocation (m n) - rem n) /
              maxAbsScale (m n)} ≤
      (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          cauchyUpperQuantile α <
            cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} + ε := by
  intro ε hε
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp h1 ε hε)] with n hn
  have h_le1 : (multivariateGaussian (μ n) (R n)).real
      {z : EuclideanSpace ℝ (Fin (m n)) |
        gumbelUpperQuantile α <
          (Real.sqrt (maxStatistic z) - maxAbsLocation (m n) - rem n) /
            maxAbsScale (m n)} ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_sub_comm] at hn
  linarith [le_of_abs_le hn.le]

/-- **Theorem 5 in v4 (`TSA-MAIN-With-Details-With_supp.tex:332–335, 1462–1530`; Lean identifier
`theorem3_*`)**:
callback-free asymptotic power comparison under Condition (D3), normalized simplex weights
`IsCctWeights (ω n)`, minimum weight `ω_{n,i} ≥ c₀ / m_n`, null weight bound
`ω_{n,j} ≤ C₁ / m_n` (`j ∈ Ωc n`) with `(m_n)^{c₁} ≤ |Ωc n| ≤ (m_n)^κ` (`0 < c₁ ≤ κ < 1/2`),
signal strength `|μ_{n,j}| ≥ √(2 log m_n) + 1` (`j ∈ Ω n`), and positive threshold slack
`log(c₀ / (π (C_α + M))) + η_{1 - α} > 0` (`M > 0`). -/
theorem theorem3_cct_asymptotic_power_ge_max {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm_top : Tendsto m atTop atTop)
    {μ : ∀ n, EuclideanSpace ℝ (Fin (m n))}
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    (hD3 : SatisfiesCondD3 m R)
    {ω : ∀ n, Fin (m n) → ℝ}
    (hω : ∀ n, IsCctWeights (ω n))
    {c₀ C₁ : ℝ} (hc₀_pos : 0 < c₀)
    (hω_lo : ∀ n i, c₀ / (m n : ℝ) ≤ ω n i)
    {Ω Ωc : ∀ n, Finset (Fin (m n))}
    (hΩ_ne : ∀ n, (Ω n).Nonempty)
    (hΩc_ne : ∀ n, (Ωc n).Nonempty)
    (h_compl : ∀ n, Ωc n = Finset.univ \ Ω n)
    (hω_null_hi : ∀ n, ∀ j ∈ Ωc n, ω n j ≤ C₁ / (m n : ℝ))
    (hμ_null : ∀ n, ∀ j ∈ Ωc n, μ n j = 0)
    {c₁ κ : ℝ} (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ κ) (hκ_lt_half : κ < 1 / 2)
    (hcard_lo : ∀ᶠ n in atTop, (m n : ℝ) ^ c₁ ≤ ((Ωc n).card : ℝ))
    (hcard_hi : ∀ᶠ n in atTop, ((Ωc n).card : ℝ) ≤ (m n : ℝ) ^ κ)
    (hμ_sig : ∀ n, ∀ j ∈ Ω n, Real.sqrt (2 * Real.log (m n)) + 1 ≤ |μ n j|)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {rem : ℕ → ℝ}
    (hrem : rem =O[atTop] (fun n ↦ 1 / Real.log (m n)))
    {M : ℝ} (hM_pos : 0 < M) (hB_pos : 0 < cauchyUpperQuantile α + M)
    (h_slack : 0 < Real.log (c₀ / (π * (cauchyUpperQuantile α + M))) +
      gumbelUpperQuantile α) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          gumbelUpperQuantile α <
            (Real.sqrt (maxStatistic z) - maxAbsLocation (m n) - rem n) /
              maxAbsScale (m n)} ≤
      (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          cauchyUpperQuantile α <
            cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} + ε := by
  intro ε hε
  let C_α : ℝ := Real.cot (π * α)
  let G_α : ℝ := -Real.log (-Real.log (1 - α))
  rw [cauchyUpperQuantile_eq_cot hα] at hB_pos h_slack ⊢
  rw [gumbelUpperQuantile_eq_neg_log_neg_log hα] at h_slack ⊢
  change ∀ᶠ n in atTop, _
  let B : ℝ := C_α + M
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  have h_null_lim := tendsto_null_maxAbs_prob_zero hm_top hR hdiag hD3 hΩc_ne hμ_null
    hc₁_pos hc₁_le (by linarith : κ < 1) hcard_lo hcard_hi hrem G_α
  have h_cramer_le := cramer_quantile_le_maxAbs_threshold hm_top hc₀_pos hB_pos h_slack hrem
  have h_abs1_lim := tendsto_prob_abs_le_one_zero hm_top hR hdiag (Eventually.of_forall hμ_sig)
  have h_null_sum_lim : Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
      {z : EuclideanSpace ℝ (Fin (m n)) |
        ∑ j ∈ Ωc n, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -M})
      atTop (𝓝 0) := by
    have h_ub0 : Tendsto (fun n ↦ max C₁ 0 / (π * M) * (m n : ℝ) ^ (2 * κ - 1))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (2 * κ - 1)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * κ)).congr fun x ↦ by
          rw [show -(1 - 2 * κ) = 2 * κ - 1 by ring]
      simpa using (h1.comp hm_real).const_mul (max C₁ 0 / (π * M))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hm_ge3, hcard_hi] with n hm3 hchi
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
    have hsum_le := multivariateGaussian_sum_cauchyTransform_le_prob (μ := μ n)
      (hR n).posSemidef (hdiag n) (S := Ωc n) (fun j _ ↦ (hω n).1 j) hM_pos
    have hW_le : ∑ j ∈ Ωc n, ω n j ≤ ((Ωc n).card : ℝ) * (max C₁ 0 / (m n : ℝ)) := by
      calc ∑ j ∈ Ωc n, ω n j ≤ ∑ _j ∈ Ωc n, max C₁ 0 / (m n : ℝ) :=
            Finset.sum_le_sum fun j hj ↦ (hω_null_hi n j hj).trans
              (div_le_div_of_nonneg_right (le_max_left _ _) hm_pos.le)
        _ = ((Ωc n).card : ℝ) * (max C₁ 0 / (m n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_sq : ((Ωc n).card : ℝ) ^ 2 ≤ (m n : ℝ) ^ (2 * κ) := by
      calc ((Ωc n).card : ℝ) ^ 2 ≤ ((m n : ℝ) ^ κ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hchi 2
        _ = (m n : ℝ) ^ (2 * κ) := by
            rw [← Real.rpow_natCast ((m n : ℝ) ^ κ) 2, ← Real.rpow_mul hm_pos.le]; congr 1; ring
    have hpow_eq : (m n : ℝ) ^ (2 * κ) / (m n : ℝ) = (m n : ℝ) ^ (2 * κ - 1) := by
      rw [Real.rpow_sub hm_pos, Real.rpow_one]
    calc (multivariateGaussian (μ n) (R n)).real
          {z | ∑ j ∈ Ωc n, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -M}
        ≤ ((Ωc n).card : ℝ) * (∑ j ∈ Ωc n, ω n j) / (π * M) := hsum_le
      _ ≤ ((Ωc n).card : ℝ) * (((Ωc n).card : ℝ) * (max C₁ 0 / (m n : ℝ))) / (π * M) := by
          gcongr
      _ = max C₁ 0 / (π * M) * (((Ωc n).card : ℝ) ^ 2 / (m n : ℝ)) := by ring
      _ ≤ max C₁ 0 / (π * M) * (m n : ℝ) ^ (2 * κ - 1) := by
          rw [← hpow_eq]; exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hcard_sq hm_pos.le) (by positivity)
  have h_small_m : ∀ᶠ n in atTop,
      (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) < 1 / 2 := by
    have h_lim : Tendsto (fun n ↦ (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ c₀ / (B * (m n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hm_real.const_mul_atTop hB_pos)
      simpa using ((Real.continuous_arctan.tendsto 0).comp h1).const_mul (1 / (2 * π))
    exact h_lim.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hm_ge3, h_cramer_le, h_small_m,
    h_null_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)),
    h_abs1_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)),
    h_null_sum_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))] with
    n hn h_cr h_sm h_null_small h_abs1_small h_rem_small
  have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
  have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
  have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
  have hb_pos : 0 < maxAbsScale (m n) := by
    rw [maxAbsScale_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  let u_thr : ℝ := maxAbsLocation (m n) + maxAbsScale (m n) * G_α + rem n
  let E_max : Set (EuclideanSpace ℝ (Fin (m n))) :=
    {z | G_α < (Real.sqrt (maxStatistic z) - maxAbsLocation (m n) - rem n) / maxAbsScale (m n)}
  let E_sig : Set (EuclideanSpace ℝ (Fin (m n))) :=
    {z | u_thr < (Ω n).sup' (hΩ_ne n) (fun j ↦ |z j|)}
  let E_null : Set (EuclideanSpace ℝ (Fin (m n))) :=
    {z | u_thr < (Ωc n).sup' (hΩc_ne n) (fun j ↦ |z j|)}
  let E_abs1 : Set (EuclideanSpace ℝ (Fin (m n))) := {z | ∃ j ∈ Ω n, |z j| ≤ 1}
  let E_null_sum : Set (EuclideanSpace ℝ (Fin (m n))) :=
    {z | ∑ j ∈ Ωc n, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -M}
  let E_cct : Set (EuclideanSpace ℝ (Fin (m n))) :=
    {z | C_α < cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))}
  have h_max_sub : E_max ⊆ E_sig ∪ E_null := by
    intro z hz
    simp only [E_max, mem_ofPred_eq, sqrt_maxStatistic_eq_maxAbsStatistic,
      lt_div_iff₀ hb_pos, lt_sub_iff_add_lt'] at hz
    rw [mul_comm G_α, add_comm (rem n), ← add_assoc] at hz
    change u_thr < maxAbsStatistic z at hz
    rw [maxAbsStatistic_def, Finset.lt_sup'_iff] at hz
    obtain ⟨j, _, hj⟩ := hz
    by_cases hjΩ : j ∈ Ω n
    · left; exact lt_of_lt_of_le hj (Finset.le_sup' (fun s : Fin (m n) ↦ |z s|) hjΩ)
    · right
      have hjΩc : j ∈ Ωc n := by
        rw [h_compl n]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjΩ⟩
      exact lt_of_lt_of_le hj (Finset.le_sup' (fun s : Fin (m n) ↦ |z s|) hjΩc)
  have h_sig_sub : E_sig ⊆ E_cct ∪ E_abs1 ∪ E_null_sum := by
    intro z hz
    by_cases hz_abs : ∃ j ∈ Ω n, |z j| ≤ 1
    · left; right; exact hz_abs
    · by_cases hz_ns : ∑ j ∈ Ωc n, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -M
      · right; exact hz_ns
      · left; left
        push Not at hz_abs hz_ns
        have hz_pos : ∀ j ∈ Ω n, 0 < |z j| := fun j hj ↦ zero_lt_one.trans (hz_abs j hj)
        have hWmin_ge1 : 1 ≤ (Ω n).inf' (hΩ_ne n) (fun j ↦ |z j|) := by
          obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' (hΩ_ne n) (fun s : Fin (m n) ↦ |z s|)
          exact heq ▸ (hz_abs j hj).le
        have hTmin_nn : 0 ≤ cauchyTransform
            (twoSidedNormalPValue ((Ω n).inf' (hΩ_ne n) (fun j ↦ |z j|))) := by
          rw [← abs_of_nonneg (zero_le_one.trans hWmin_ge1)] at hWmin_ge1
          exact cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le hWmin_ge1
        have hcoeff_nn : 0 ≤ (∑ j ∈ Ω n, ω n j) - c₀ / (m n : ℝ) := by
          obtain ⟨j₁, hj₁⟩ := hΩ_ne n
          have h1 : c₀ / (m n : ℝ) ≤ ω n j₁ := hω_lo n j₁
          have h2 : ω n j₁ ≤ ∑ j ∈ Ω n, ω n j :=
            Finset.single_le_sum (fun j _ ↦ (hω n).1 j) hj₁
          linarith
        have hrem_pos : -M < ((∑ j ∈ Ω n, ω n j) - c₀ / (m n : ℝ)) *
            cauchyTransform (twoSidedNormalPValue ((Ω n).inf' (hΩ_ne n) (fun j ↦ |z j|))) +
            ∑ j ∈ Ωc n, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) := by
          nlinarith [mul_nonneg hcoeff_nn hTmin_nn]
        have hW_gt_cr := lt_of_le_of_lt h_cr hz
        set W := (Ω n).sup' (hΩ_ne n) (fun j ↦ |z j|)
        have hq_prob : 1 - (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith, by
            linarith [show 0 < (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) by
              exact mul_pos (by positivity) (Real.arctan_pos.mpr (by positivity))]⟩
        have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
          (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
        have h_cdf_gt : 1 - (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) <
            cdf (gaussianReal 0 1) W := by
          have hst := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hW_gt_cr
          have hcq := Measure.cdf_quantile (gaussianReal 0 1) h_cdf_cont hq_prob.1 hq_prob.2
          rwa [hcq] at hst
        have hW_pos : 0 < W := by
          have h0 : cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) W := by
            rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; linarith [h_sm]
          exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp h0
        have hpW_lt : twoSidedNormalPValue W < 1 / 2 - Real.arctan (B * (m n : ℝ) / c₀) / π := by
          rw [twoSidedNormalPValue_apply, abs_of_pos hW_pos, ← inv_div c₀ (B * (m n : ℝ)),
            Real.arctan_inv_of_pos (by positivity)]
          have h_rhs : 1 / 2 - (π / 2 - Real.arctan (c₀ / (B * (m n : ℝ)))) / π =
              Real.arctan (c₀ / (B * (m n : ℝ))) / π := by
            field_simp [pi_ne_zero]; ring
          have h_lhs : 2 * (1 - cdf (gaussianReal 0 1) W) <
              Real.arctan (c₀ / (B * (m n : ℝ))) / π := by
            have h1 : 1 - cdf (gaussianReal 0 1) W <
                (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) := by linarith
            have h2 : 2 * ((1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ)))) =
                Real.arctan (c₀ / (B * (m n : ℝ))) / π := by
              field_simp [pi_ne_zero]
            linarith
          linarith
        have h_ct_gt : B * (m n : ℝ) / c₀ < cauchyTransform (twoSidedNormalPValue W) :=
          (cauchyTransform_gt_iff_of_mem_Ioo
            (twoSidedNormalPValue_mem_Ioo_of_pos hW_pos)).mpr hpW_lt
        have h_lead_gt : B < (c₀ / (m n : ℝ)) * cauchyTransform (twoSidedNormalPValue W) := by
          have h1 := mul_lt_mul_of_pos_left h_ct_gt (by positivity : 0 < c₀ / (m n : ℝ))
          have hcancel : (c₀ / (m n : ℝ)) * (B * (m n : ℝ) / c₀) = B := by
            field_simp [hc₀_pos.ne', hm_pos.ne']
          linarith
        have h_decomp := cctStatistic_twoSidedNormalPValue_ge_decomp (hΩ_ne n)
          (by positivity) (fun j _ ↦ hω_lo n j) hz_pos
        rw [← h_compl n] at h_decomp
        dsimp only [B, W] at h_lead_gt
        change C_α < cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))
        linarith
  have h_p_max_le : (multivariateGaussian (μ n) (R n)).real E_max ≤
      (multivariateGaussian (μ n) (R n)).real E_sig +
        (multivariateGaussian (μ n) (R n)).real E_null :=
    (measureReal_mono h_max_sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h_p_sig_le : (multivariateGaussian (μ n) (R n)).real E_sig ≤
      (multivariateGaussian (μ n) (R n)).real E_cct +
        (multivariateGaussian (μ n) (R n)).real E_abs1 +
        (multivariateGaussian (μ n) (R n)).real E_null_sum := by
    have h1 := (measureReal_mono h_sig_sub
      (measure_ne_top (multivariateGaussian (μ n) (R n)) _)).trans (measureReal_union_le _ _)
    have h2 := measureReal_union_le E_cct E_abs1 (μ := multivariateGaussian (μ n) (R n))
    linarith
  linarith

/-- **Non-vacuity witness for `theorem3_cct_asymptotic_power_ge_max`**:
for `m n = n + 16`, `R = 1`, equal weights `ω_i = 1 / m_n` (`c₀ = C₁ = 1`),
`Ωc n = {j | j < ⌊m_n^{1/4}⌋₊}`, `c₁ = 1/8`, `κ = 1/4`, `μ_j = √(2 log m_n) + 1` on `Ω`,
`α = 1/4`, `M = 1/20`, all hypotheses of `theorem3_cct_asymptotic_power_ge_max` hold jointly
(since `π * (21/20) * log(4/3) < 1`), witnessing asymptotic dominance `β_MAX ≤ β_CCT + o(1)`. -/
theorem theorem3_cct_asymptotic_power_ge_max_inhabited :
    let m : ℕ → ℕ := fun n ↦ n + 16
    let R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun _ ↦ 1
    let ω : ∀ n, Fin (m n) → ℝ := fun n ↦ uniformCctWeights (m n)
    let Ωc : ∀ n, Finset (Fin (m n)) :=
      fun n ↦ Finset.univ.filter fun j ↦ (j : ℕ) < ⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊
    let Ω : ∀ n, Finset (Fin (m n)) := fun n ↦ Finset.univ \ Ωc n
    let μ : ∀ n, EuclideanSpace ℝ (Fin (m n)) :=
      fun n ↦ WithLp.toLp 2 fun j ↦ if j ∈ Ω n then Real.sqrt (2 * Real.log (m n)) + 1 else 0
    (∀ n, (R n).PosDef) ∧
      (∀ n i, R n i i = 1) ∧
      SatisfiesCondD3 m R ∧
      (∀ n, IsCctWeights (ω n)) ∧
      (∀ n i, (1 : ℝ) / (m n : ℝ) ≤ ω n i) ∧
      (∀ n, (Ω n).Nonempty) ∧
      (∀ n, (Ωc n).Nonempty) ∧
      (∀ n, Ωc n = Finset.univ \ Ω n) ∧
      (∀ n, ∀ j ∈ Ωc n, ω n j ≤ (1 : ℝ) / (m n : ℝ)) ∧
      (∀ n, ∀ j ∈ Ωc n, μ n j = 0) ∧
      (∀ᶠ n in atTop, (m n : ℝ) ^ (1 / 8 : ℝ) ≤ ((Ωc n).card : ℝ)) ∧
      (∀ᶠ n in atTop, ((Ωc n).card : ℝ) ≤ (m n : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ n, ∀ j ∈ Ω n, Real.sqrt (2 * Real.log (m n)) + 1 ≤ |μ n j|) ∧
      (0 < cauchyUpperQuantile (1 / 4) + 1 / 20) ∧
      (0 < Real.log (1 / (π * (cauchyUpperQuantile (1 / 4) + 1 / 20))) +
        gumbelUpperQuantile (1 / 4)) ∧
      (∀ ε > 0, ∀ᶠ n in atTop,
        (multivariateGaussian (μ n) (R n)).real
          {z : EuclideanSpace ℝ (Fin (m n)) |
            gumbelUpperQuantile (1 / 4) <
              (Real.sqrt (maxStatistic z) - maxAbsLocation (m n)) / maxAbsScale (m n)} ≤
        (multivariateGaussian (μ n) (R n)).real
          {z : EuclideanSpace ℝ (Fin (m n)) |
            cauchyUpperQuantile (1 / 4) <
              cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} + ε) := by
  intro m R ω Ωc Ω μ
  have hm_top : Tendsto m atTop atTop := Filter.tendsto_add_atTop_nat 16
  have : ∀ n, NeZero (m n) := fun n ↦ ⟨by dsimp only [m]; omega⟩
  have hm_ge16 : ∀ n, (16 : ℝ) ≤ (m n : ℝ) := fun n ↦ by
    exact_mod_cast (by dsimp only [m]; omega : 16 ≤ m n)
  have hrpow16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hrpow_ge2 : ∀ n, 2 ≤ ((m n : ℝ) ^ (1 / 4 : ℝ)) := fun n ↦
    hrpow16 ▸ Real.rpow_le_rpow (by norm_num) (hm_ge16 n) (by norm_num)
  have hrpow_le_half : ∀ n, ((m n : ℝ) ^ (1 / 4 : ℝ)) ≤ (m n : ℝ) / 2 := by
    intro n
    have h4 : (((m n : ℝ) ^ (1 / 4 : ℝ)) ^ 4) ≤ ((m n : ℝ) / 2) ^ 4 := by
      rw [← Real.rpow_natCast ((m n : ℝ) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num
      have h16 := hm_ge16 n
      have h_sq : (256 : ℝ) ≤ (m n : ℝ) ^ 2 := by nlinarith
      have h_cub : (16 : ℝ) ≤ (m n : ℝ) ^ 3 := by nlinarith
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have hcard_eq : ∀ n, (Ωc n).card = ⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊ := by
    intro n
    have hle_m : ⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊ ≤ m n := by
      have h1 : (⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊ : ℝ) ≤ (m n : ℝ) / 2 :=
        (Nat.floor_le (by positivity)).trans (hrpow_le_half n)
      exact Nat.le_of_lt (by exact_mod_cast (by linarith [hm_ge16 n] :
        (⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊ : ℝ) < (m n : ℝ)))
    let e : Fin ⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊ ↪ Fin (m n) :=
      ⟨fun k ↦ ⟨k.1, k.2.trans_le hle_m⟩, fun a b h ↦ by ext; simpa using Fin.ext_iff.mp h⟩
    have hset : Ωc n = Finset.univ.map e := by
      ext j
      simp only [Ωc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hΩc_ne : ∀ n, (Ωc n).Nonempty := fun n ↦ by
    rw [← Finset.card_pos, hcard_eq n]
    have h2 : 2 ≤ ⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊ := Nat.le_floor (hrpow_ge2 n)
    omega
  have hΩ_ne : ∀ n, (Ω n).Nonempty := fun n ↦ by
    rw [← Finset.card_pos]
    have hc : (Ω n).card = m n - (Ωc n).card := by
      simp only [Ω, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hlt : (Ωc n).card < m n := by
      rw [hcard_eq n]
      have h1 : (⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊ : ℝ) ≤ (m n : ℝ) / 2 :=
        (Nat.floor_le (by positivity)).trans (hrpow_le_half n)
      exact_mod_cast (by linarith [hm_ge16 n] : (⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊ : ℝ) < (m n : ℝ))
    omega
  have hD3 : SatisfiesCondD3 m R := by
    have h0 := satisfiesCondD3_ar1CorrelationMatrix (ρ := 0) (by norm_num) m
    have h_eq : (fun n ↦ ar1CorrelationMatrix (m n) 0) = R := by
      ext n i j
      rw [ar1CorrelationMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp [R]
      · have hpos : 0 < ((i : ℤ) - (j : ℤ)).natAbs :=
          Int.natAbs_pos.mpr (by intro h; apply hij; ext; omega)
        simp [R, hij, zero_pow hpos.ne']
    rwa [h_eq] at h0
  have hC14 : cauchyUpperQuantile (1 / 4) = 1 := by
    rw [cauchyUpperQuantile_eq_cot ⟨by norm_num, by norm_num⟩,
      show π * (1 / 4 : ℝ) = π / 4 by ring, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
  have hG14 : gumbelUpperQuantile (1 / 4) = -Real.log (Real.log (4 / 3)) := by
    rw [gumbelUpperQuantile_eq_neg_log_neg_log ⟨by norm_num, by norm_num⟩,
      show (1 - 1 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have h_log43_lt : Real.log (4 / 3) ≤ 7 / 24 := by
    have h_bnd := Real.abs_log_sub_add_sum_range_le (x := (1 / 4 : ℝ)) (by norm_num) 3
    have hsum : (∑ i ∈ Finset.range 3, (1 / 4 : ℝ) ^ (i + 1) / (i + 1)) = 55 / 192 := by
      simp [Finset.sum_range_succ]; norm_num
    rw [show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num, hsum,
      show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv] at h_bnd
    have herr : |(1 / 4 : ℝ)| ^ (3 + 1) / (1 - |(1 / 4 : ℝ)|) = 1 / 192 := by norm_num
    rw [herr] at h_bnd
    linarith [(abs_le.mp h_bnd).1]
  have h_slack : 0 < Real.log (1 / (π * (cauchyUpperQuantile (1 / 4) + 1 / 20))) +
      gumbelUpperQuantile (1 / 4) := by
    rw [hC14, hG14]
    have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hprod_lt : π * (1 + 1 / 20) * Real.log (4 / 3) < 1 := by
      have h1 : π * (1 + 1 / 20) * Real.log (4 / 3) ≤ π * (21 / 20) * (7 / 24) := by
        gcongr; norm_num
      linarith [Real.pi_lt_d4]
    have hdiv_gt1 : 1 < (1 / (π * (1 + 1 / 20))) / Real.log (4 / 3) := by
      rw [one_lt_div hlog43_pos]
      exact (lt_div_iff₀' (by positivity : 0 < π * (1 + 1 / 20))).mpr (by linarith)
    have hpos_div : 0 < Real.log ((1 / (π * (1 + 1 / 20))) / Real.log (4 / 3)) :=
      Real.log_pos hdiv_gt1
    rw [Real.log_div (by positivity) hlog43_pos.ne'] at hpos_div
    linarith
  have hcard_lo : ∀ᶠ n in atTop, (m n : ℝ) ^ (1 / 8 : ℝ) ≤ ((Ωc n).card : ℝ) := by
    have h_lim_m : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hm_top
    filter_upwards [h_lim_m.eventually (eventually_ge_atTop (81 : ℝ))] with n hn81
    rw [hcard_eq n]
    have hm_pos : (0 : ℝ) < m n := by positivity
    have h_floor : (m n : ℝ) ^ (1 / 4 : ℝ) - 1 ≤ (⌊((m n : ℝ) ^ (1 / 4 : ℝ))⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have h3 : 3 ≤ (m n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (3 : ℝ) = (81 : ℝ) ^ (1 / 4 : ℝ) by
        rw [show (81 : ℝ) = 3 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by norm_num) hn81 (by norm_num)
    have h_rpow_le : (m n : ℝ) ^ (1 / 8 : ℝ) ≤ (m n : ℝ) ^ (1 / 4 : ℝ) - 1 := by
      have hsq : ((m n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (m n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; norm_num
      nlinarith [Real.rpow_nonneg hm_pos.le (1 / 8 : ℝ)]
    linarith
  have hcard_hi : ∀ᶠ n in atTop, ((Ωc n).card : ℝ) ≤ (m n : ℝ) ^ (1 / 4 : ℝ) :=
    Eventually.of_forall fun n ↦ (hcard_eq n).symm ▸ Nat.floor_le (by positivity)
  have h_compl : ∀ n, Ωc n = Finset.univ \ Ω n := fun n ↦ by
    dsimp only [Ω]; rw [sdiff_sdiff_eq_self (Finset.subset_univ _)]
  have h_ω_lo : ∀ n i, (1 : ℝ) / (m n : ℝ) ≤ ω n i := fun n i ↦ by
    dsimp only [ω]; rw [uniformCctWeights_apply, one_div]
  have h_ω_hi : ∀ n, ∀ j ∈ Ωc n, ω n j ≤ (1 : ℝ) / (m n : ℝ) := fun n j _ ↦ by
    dsimp only [ω]; rw [uniformCctWeights_apply, one_div]
  have h_μ_null : ∀ n, ∀ j ∈ Ωc n, μ n j = 0 := fun n j hj ↦ by
    have hjΩ : j ∉ Ω n := fun h ↦ by
      simp only [Ω, Finset.mem_sdiff] at h
      exact h.2 hj
    change (if j ∈ Ω n then Real.sqrt (2 * Real.log (m n)) + 1 else 0) = 0
    split_ifs
    rfl
  have h_μ_sig : ∀ n, ∀ j ∈ Ω n, Real.sqrt (2 * Real.log (m n)) + 1 ≤ |μ n j| :=
    fun n j hj ↦ by
      change Real.sqrt (2 * Real.log (m n)) + 1 ≤
        |if j ∈ Ω n then Real.sqrt (2 * Real.log (m n)) + 1 else 0|
      split_ifs
      exact le_abs_self _
  have h_pwr := theorem3_cct_asymptotic_power_ge_max (μ := μ) (R := R) hm_top
    (fun _ ↦ Matrix.PosDef.one) (fun _ i ↦ Matrix.one_apply_eq i) hD3
    (fun n ↦ (isPosCctWeights_uniformCctWeights (m n)).isCctWeights)
    (c₀ := 1) (C₁ := 1) zero_lt_one h_ω_lo hΩ_ne hΩc_ne h_compl h_ω_hi h_μ_null
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) (by norm_num) hcard_lo hcard_hi h_μ_sig
    ⟨by norm_num, by norm_num⟩ (rem := fun _ ↦ 0) (Asymptotics.isBigO_zero _ _)
    (by norm_num) (by rw [hC14]; norm_num) h_slack
  refine ⟨fun _ ↦ Matrix.PosDef.one, fun _ i ↦ Matrix.one_apply_eq i, hD3,
    fun n ↦ (isPosCctWeights_uniformCctWeights (m n)).isCctWeights,
    h_ω_lo, hΩ_ne, hΩc_ne, h_compl, h_ω_hi, h_μ_null,
    hcard_lo, hcard_hi, h_μ_sig, by rw [hC14]; norm_num, h_slack,
    fun ε hε ↦ (h_pwr ε hε).mono fun n h ↦ by simpa only [sub_zero] using h⟩

/-- **Theorem 3 under a single strong detectable signal (arbitrary `R.PosDef`, any `α ∈ (0, 1)`)**:
if a single coordinate `j₀ n` has weight `ω_{n, j₀} ≥ c₀ / m_n` (`c₀ > 0`) and signal
`|μ_{n, j₀}| ≥ √(2 r log m_n)` with `r > 2`, then `β_CCT(n) → 1`, so `β_CCT(n) ≥ β_MAX(n) + o(1)`
unconditionally for every `α ∈ (0, 1)`. -/
theorem theorem3_cct_asymptotic_power_ge_max_of_detectable_signal
    {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm_top : Tendsto m atTop atTop)
    {μ : ∀ n, EuclideanSpace ℝ (Fin (m n))}
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    {ω : ∀ n, Fin (m n) → ℝ}
    (hω : ∀ n, IsCctWeights (ω n))
    {j₀ : ∀ n, Fin (m n)} {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hω_lo : ∀ n, c₀ / (m n : ℝ) ≤ ω n (j₀ n))
    {r : ℝ} (hr_gt2 : 2 < r)
    (hμ_sig : ∀ n, Real.sqrt (2 * r * Real.log (m n)) ≤ |μ n (j₀ n)|)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {rem : ℕ → ℝ} :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          gumbelUpperQuantile α <
            (Real.sqrt (maxStatistic z) - maxAbsLocation (m n) - rem n) /
              maxAbsScale (m n)} ≤
      (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          cauchyUpperQuantile α <
            cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} + ε := by
  intro ε hε
  let p : ℝ := 1 + (r - 2) / 4
  let r' : ℝ := 2 + (r - 2) / 2
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  have h_rem_tail : Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
      {z : EuclideanSpace ℝ (Fin (m n)) |
        ∑ j ∈ Finset.univ.erase (j₀ n),
          ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)})
      atTop (𝓝 0) := by
    have h_ub0 : Tendsto (fun n ↦ (1 / π) * (m n : ℝ) ^ (-((r - 2) / 4))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (r - 2) / 4)).comp hm_real).const_mul
        (1 / π)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hm_ge3] with n hn
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
    have hMp : 0 < (m n : ℝ) ^ p := Real.rpow_pos_of_pos hm_pos p
    have hsum_le := multivariateGaussian_sum_cauchyTransform_le_prob (μ := μ n)
      (hR n).posSemidef (hdiag n) (S := Finset.univ.erase (j₀ n))
      (fun j _ ↦ (hω n).1 j) hMp
    have hcard : ((Finset.univ.erase (j₀ n)).card : ℝ) ≤ (m n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m n))
    have hW_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (j₀ n), ω n j :=
      Finset.sum_nonneg fun j _ ↦ (hω n).1 j
    have hW_le : ∑ j ∈ Finset.univ.erase (j₀ n), ω n j ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hω n).1 j).trans_eq (hω n).2
    calc (multivariateGaussian (μ n) (R n)).real
          {z | ∑ j ∈ Finset.univ.erase (j₀ n),
            ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)}
        ≤ ((Finset.univ.erase (j₀ n)).card : ℝ) * (∑ j ∈ Finset.univ.erase (j₀ n), ω n j) /
            (π * (m n : ℝ) ^ p) := hsum_le
      _ ≤ (m n : ℝ) * 1 / (π * (m n : ℝ) ^ p) := by gcongr
      _ = (1 / π) * ((m n : ℝ) ^ (1 : ℝ) * ((m n : ℝ) ^ p)⁻¹) := by
          rw [Real.rpow_one]; ring
      _ = (1 / π) * (m n : ℝ) ^ (-((r - 2) / 4)) := by
          rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]; congr 2; dsimp only [p]; ring
  have h1 := tendsto_cct_power_one_of_single_signal_rpow hm_top hR hdiag hc₀_pos
    (Eventually.of_forall hω_lo) (p := p) (r' := r')
    (by dsimp only [p]; linarith) (by dsimp only [p, r']; linarith)
    (by dsimp only [r']; linarith) (Eventually.of_forall hμ_sig) hα h_rem_tail
  exact power_ge_max_of_cct_tendsto_one h1 ε hε

/-- **Theorem 3 under independent coordinates (`R = 1`, any `α ∈ (0, 1)`)**:
for a single signal `j₀ n` with `ω_{n, j₀} ≥ c₀ / m_n` and `|μ_{n, j₀}| ≥ √(2 r log m_n)` at the
sharp Donoho–Jin detectability threshold `r > 1` (with `μ_{n, j} = 0` for `j ≠ j₀ n`), exact
Cauchy stability yields `β_CCT(n) → 1`, hence `β_CCT(n) ≥ β_MAX(n) + o(1)` for all `α ∈ (0, 1)`.
-/
theorem theorem3_cct_asymptotic_power_ge_max_of_indep_detectable
    {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm_top : Tendsto m atTop atTop)
    {μ : ∀ n, EuclideanSpace ℝ (Fin (m n))}
    {ω : ∀ n, Fin (m n) → ℝ}
    (hω : ∀ n, IsCctWeights (ω n))
    {j₀ : ∀ n, Fin (m n)} {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hω_lo : ∀ n, c₀ / (m n : ℝ) ≤ ω n (j₀ n))
    {r : ℝ} (hr_gt1 : 1 < r)
    (hμ_sig : ∀ n, Real.sqrt (2 * r * Real.log (m n)) ≤ |μ n (j₀ n)|)
    (hμ_null : ∀ n, ∀ j ≠ j₀ n, μ n j = 0)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {rem : ℕ → ℝ} :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (multivariateGaussian (μ n) 1).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          gumbelUpperQuantile α <
            (Real.sqrt (maxStatistic z) - maxAbsLocation (m n) - rem n) /
              maxAbsScale (m n)} ≤
      (multivariateGaussian (μ n) 1).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          cauchyUpperQuantile α <
            cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} + ε := by
  intro ε hε
  let p : ℝ := (r - 1) / 2
  let r' : ℝ := (3 * r + 1) / 4
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  have h_rem_tail : Tendsto (fun n ↦ (multivariateGaussian (μ n) 1).real
      {z : EuclideanSpace ℝ (Fin (m n)) |
        ∑ j ∈ Finset.univ.erase (j₀ n),
          ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)})
      atTop (𝓝 0) := by
    have h_ub0 : Tendsto (fun n ↦ (1 / π) * (m n : ℝ) ^ (-p)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by dsimp only [p]; linarith : 0 < p)).comp
        hm_real).const_mul (1 / π)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hm_ge3] with n hn
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
    have hMp : 0 < (m n : ℝ) ^ p := Real.rpow_pos_of_pos hm_pos p
    let S := Finset.univ.erase (j₀ n)
    let σ : ℝ≥0 := ⟨∑ j ∈ S, ω n j, Finset.sum_nonneg fun j _ ↦ (hω n).1 j⟩
    have hW_nn : 0 ≤ (σ : ℝ) := σ.coe_nonneg
    have hW_le1 : (σ : ℝ) ≤ 1 := by
      change ∑ j ∈ S, ω n j ≤ 1
      exact (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hω n).1 j).trans_eq (hω n).2
    have hlaw : HasLaw (fun z : EuclideanSpace ℝ (Fin (m n)) ↦
        ∑ j ∈ S, ω n j * cauchyTransform (twoSidedNormalPValue (z j)))
        (cauchyMeasure 0 σ) (multivariateGaussian (μ n) 1) :=
      hasLaw_sum_cauchyTransform_null_indep (μ := μ n) (S := S)
        (fun j hj ↦ hμ_null n j (Finset.ne_of_mem_erase hj)) (fun j _ ↦ (hω n).1 j)
    have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
      (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
    have hm_p : Measurable twoSidedNormalPValue := by
      have hfun : twoSidedNormalPValue = fun x : ℝ ↦ 2 * (1 - cdf (gaussianReal 0 1) |x|) :=
        funext twoSidedNormalPValue_apply
      rw [hfun]
      exact measurable_const.mul (measurable_const.sub (h_cdf_cont.comp continuous_abs).measurable)
    have hm_sum : Measurable (fun z : EuclideanSpace ℝ (Fin (m n)) ↦
        ∑ j ∈ S, ω n j * cauchyTransform (twoSidedNormalPValue (z j))) :=
      Finset.measurable_sum S fun j _ ↦ measurable_const.mul
        ((measurable_cauchyTransform.comp hm_p).comp (PiLp.continuous_apply 2 _ j).measurable)
    have hpre : {z : EuclideanSpace ℝ (Fin (m n)) |
        ∑ j ∈ S, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)} =
        (fun z ↦ ∑ j ∈ S, ω n j * cauchyTransform (twoSidedNormalPValue (z j))) ⁻¹'
          Iic (-((m n : ℝ) ^ p)) := rfl
    rcases hW_nn.eq_or_lt with hW0 | hW_pos
    · have hσ0 : σ = 0 := Subtype.ext hW0.symm
      have : IsProbabilityMeasure (cauchyMeasure 0 σ) :=
        ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure _ _
      have h_neg : -((m n : ℝ) ^ p) < 0 := by linarith
      rw [hpre, ← map_measureReal_apply hm_sum measurableSet_Iic,
        hlaw.map_eq, ← cdf_eq_real, hσ0, TauCeti.Probability.cdf_cauchyMeasure_zero_scale]
      split_ifs
      · linarith
      · positivity
    · have hσ_ne0 : σ ≠ 0 := fun h ↦ hW_pos.ne' (congrArg Subtype.val h)
      have : IsProbabilityMeasure (cauchyMeasure 0 σ) :=
        ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure _ _
      have hcdf_eq := TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero (0 : ℝ) hσ_ne0
        (-((m n : ℝ) ^ p))
      simp only [sub_zero] at hcdf_eq
      rw [hpre, ← map_measureReal_apply hm_sum measurableSet_Iic,
        hlaw.map_eq, ← cdf_eq_real, hcdf_eq]
      simp only [neg_div, Real.arctan_neg, ← sub_eq_add_neg]
      rw [show 1 / 2 - Real.arctan ((m n : ℝ) ^ p / (σ : ℝ)) / π =
          stdCauchyTail ((m n : ℝ) ^ p / (σ : ℝ)) from rfl]
      have hlt := stdCauchyTail_lt_inv_pi_mul (div_pos hMp hW_pos)
      exact (calc stdCauchyTail ((m n : ℝ) ^ p / (σ : ℝ))
          < 1 / (π * ((m n : ℝ) ^ p / (σ : ℝ))) := hlt
        _ = (σ : ℝ) / (π * (m n : ℝ) ^ p) := by field_simp [pi_ne_zero, hMp.ne', hW_pos.ne']
        _ ≤ 1 / (π * (m n : ℝ) ^ p) := div_le_div_of_nonneg_right hW_le1 (by positivity)
        _ = (1 / π) * (m n : ℝ) ^ (-p) := by rw [Real.rpow_neg hm_pos.le]; ring).le
  have h1 := tendsto_cct_power_one_of_single_signal_rpow hm_top (fun _ ↦ Matrix.PosDef.one)
    (fun _ _ ↦ Matrix.one_apply_eq _) hc₀_pos (Eventually.of_forall hω_lo) (p := p) (r' := r')
    (by dsimp only [p]; linarith) (by dsimp only [p, r']; linarith)
    (by dsimp only [r']; linarith) (Eventually.of_forall hμ_sig) hα h_rem_tail
  exact power_ge_max_of_cct_tendsto_one (R := fun _ ↦ 1) h1 ε hε

/-- **Theorem 3 with sparse nulls (`|Ωc| ≤ m^κ`, arbitrary `R.PosDef`, any `α ∈ (0, 1)`)**:
when `0 ≤ κ < 1`, `|Ωc n| ≤ m_n^κ` eventually, and every signal `j ∈ Ω n` satisfies
`|μ_{n, j}| ≥ √(2 r log m_n)` with `r > κ + 1`, the signal block dominates the null Cauchy sum
(`M_n = m_n^{κ + (r - κ - 1)/4}`), giving `β_CCT(n) → 1` and hence `β_CCT(n) ≥ β_MAX(n) + o(1)`
for every `α ∈ (0, 1)`. -/
theorem theorem3_cct_asymptotic_power_ge_max_of_sparse_null_detectable
    {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm_top : Tendsto m atTop atTop)
    {μ : ∀ n, EuclideanSpace ℝ (Fin (m n))}
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    {ω : ∀ n, Fin (m n) → ℝ}
    (hω : ∀ n, IsCctWeights (ω n))
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hω_lo : ∀ n i, c₀ / (m n : ℝ) ≤ ω n i)
    {Ω Ωc : ∀ n, Finset (Fin (m n))}
    (h_compl : ∀ n, Ωc n = Finset.univ \ Ω n)
    {κ r : ℝ} (hκ_nn : 0 ≤ κ) (hκ_lt1 : κ < 1)
    (hcard_hi : ∀ᶠ n in atTop, ((Ωc n).card : ℝ) ≤ (m n : ℝ) ^ κ)
    (hr_gt : κ + 1 < r)
    (hμ_sig : ∀ n, ∀ j ∈ Ω n, Real.sqrt (2 * r * Real.log (m n)) ≤ |μ n j|)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {rem : ℕ → ℝ} :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          gumbelUpperQuantile α <
            (Real.sqrt (maxStatistic z) - maxAbsLocation (m n) - rem n) /
              maxAbsScale (m n)} ≤
      (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          cauchyUpperQuantile α <
            cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} + ε := by
  intro ε hε
  classical
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  have hΩ_ne_ev : ∀ᶠ n in atTop, (Ω n).Nonempty := by
    have h_ratio : Tendsto (fun n ↦ (m n : ℝ) ^ (κ - 1)) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - κ)).comp hm_real
      refine h0.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [show -(1 - κ) = κ - 1 by ring]
    filter_upwards [hm_ge3, hcard_hi,
      h_ratio.eventually (Iio_mem_nhds (zero_lt_one' ℝ))] with n hm3 hchi hlt1
    have hm_pos : (0 : ℝ) < m n := by positivity
    have hlt_m : ((Ωc n).card : ℝ) < (m n : ℝ) := by
      have h1 : (m n : ℝ) ^ κ < (m n : ℝ) := by
        calc (m n : ℝ) ^ κ = (m n : ℝ) ^ (κ - 1 + 1) := by ring_nf
          _ = (m n : ℝ) ^ (κ - 1) * (m n : ℝ) := by
              rw [Real.rpow_add hm_pos, Real.rpow_one]
          _ < 1 * (m n : ℝ) := mul_lt_mul_of_pos_right hlt1 hm_pos
          _ = (m n : ℝ) := one_mul _
      exact hchi.trans_lt h1
    have hcard_lt : (Ωc n).card < m n := by exact_mod_cast hlt_m
    have h_eq_sdiff : Ω n = Finset.univ \ Ωc n := by
      rw [h_compl n, sdiff_sdiff_eq_self (Finset.subset_univ _)]
    have h_pos_card : 0 < (Ω n).card := by
      rw [h_eq_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.mp h_pos_card
  let j₀ : ∀ n, Fin (m n) := fun n ↦
    if h : (Ω n).Nonempty then h.choose else ⟨0, NeZero.pos (m n)⟩
  have hj₀_ev : ∀ᶠ n in atTop, j₀ n ∈ Ω n :=
    hΩ_ne_ev.mono fun n h ↦ by
      dsimp only [j₀]
      split_ifs
      exact h.choose_spec
  let p : ℝ := κ + (r - κ - 1) / 4
  let r' : ℝ := (κ + 1) + (r - κ - 1) / 2
  have hμ_sig1 : ∀ᶠ n in atTop, ∀ j ∈ Ω n, Real.sqrt (2 * Real.log (m n)) + 1 ≤ |μ n j| := by
    have h_ev : ∀ᶠ n in atTop,
        (1 : ℝ) ≤ (Real.sqrt r - 1) * Real.sqrt (2 * Real.log (m n)) := by
      have hsr : 0 < Real.sqrt r - 1 := by
        rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
      exact ((Real.tendsto_sqrt_atTop.comp
        ((Real.tendsto_log_atTop.comp hm_real).const_mul_atTop zero_lt_two)).const_mul_atTop
        hsr).eventually (eventually_ge_atTop 1)
    filter_upwards [hm_ge3, h_ev] with n hn h1 j hj
    have hlog_pos : 0 < Real.log (m n) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    have hr_nn : 0 ≤ r := by linarith
    have h_mul : Real.sqrt (2 * r * Real.log (m n)) =
        Real.sqrt r * Real.sqrt (2 * Real.log (m n)) := by
      rw [show 2 * r * Real.log (m n) = r * (2 * Real.log (m n)) by ring,
        Real.sqrt_mul hr_nn]
    have h_le : Real.sqrt (2 * Real.log (m n)) + 1 ≤ Real.sqrt (2 * r * Real.log (m n)) := by
      rw [h_mul]; linarith
    exact h_le.trans (hμ_sig n j hj)
  have h_abs1_lim := tendsto_prob_abs_le_one_zero hm_top hR hdiag hμ_sig1
  have h_null_sum_lim : Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
      {z : EuclideanSpace ℝ (Fin (m n)) |
        ∑ j ∈ Ωc n, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)})
      atTop (𝓝 0) := by
    have h_ub0 : Tendsto (fun n ↦ (1 / π) * (m n : ℝ) ^ (-((r - κ - 1) / 4))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (r - κ - 1) / 4)).comp
        hm_real).const_mul (1 / π)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hm_ge3, hcard_hi] with n hn hchi
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
    have hMp : 0 < (m n : ℝ) ^ p := Real.rpow_pos_of_pos hm_pos p
    have hsum_le := multivariateGaussian_sum_cauchyTransform_le_prob (μ := μ n)
      (hR n).posSemidef (hdiag n) (S := Ωc n) (fun j _ ↦ (hω n).1 j) hMp
    have hW_nn : 0 ≤ ∑ j ∈ Ωc n, ω n j := Finset.sum_nonneg fun j _ ↦ (hω n).1 j
    have hW_le : ∑ j ∈ Ωc n, ω n j ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hω n).1 j).trans_eq (hω n).2
    calc (multivariateGaussian (μ n) (R n)).real
          {z | ∑ j ∈ Ωc n, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤
            -((m n : ℝ) ^ p)}
        ≤ ((Ωc n).card : ℝ) * (∑ j ∈ Ωc n, ω n j) / (π * (m n : ℝ) ^ p) := hsum_le
      _ ≤ (m n : ℝ) ^ κ * 1 / (π * (m n : ℝ) ^ p) := by gcongr
      _ = (1 / π) * ((m n : ℝ) ^ κ * ((m n : ℝ) ^ p)⁻¹) := by ring
      _ = (1 / π) * (m n : ℝ) ^ (-((r - κ - 1) / 4)) := by
          rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]; congr 2; dsimp only [p]; ring
  have h_rem_tail : Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
      {z : EuclideanSpace ℝ (Fin (m n)) |
        ∑ j ∈ Finset.univ.erase (j₀ n),
          ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)})
      atTop (𝓝 0) := by
    have h_sum_ub : ∀ᶠ n in atTop, (multivariateGaussian (μ n) (R n)).real
        {z | ∑ j ∈ Finset.univ.erase (j₀ n),
          ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)} ≤
        (multivariateGaussian (μ n) (R n)).real {z | ∃ j ∈ Ω n, |z j| ≤ 1} +
          (multivariateGaussian (μ n) (R n)).real
            {z | ∑ j ∈ Ωc n, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤
              -((m n : ℝ) ^ p)} := by
      filter_upwards [hj₀_ev] with n hj₀
      have hdisj : Disjoint ((Ω n).erase (j₀ n)) (Ωc n) := by
        rw [h_compl n]
        exact Disjoint.mono_left (Finset.erase_subset _ _) disjoint_sdiff_self_right
      have hunion : (Ω n).erase (j₀ n) ∪ Ωc n = Finset.univ.erase (j₀ n) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, h_compl n, Finset.mem_sdiff,
          true_and, and_true]
        constructor
        · rintro (⟨hne, _⟩ | hj_not)
          · exact hne
          · intro hj_eq; exact hj_not (hj_eq ▸ hj₀)
        · intro hne
          by_cases hjΩ : j ∈ Ω n
          · exact Or.inl ⟨hne, hjΩ⟩
          · exact Or.inr hjΩ
      have hsub : {z : EuclideanSpace ℝ (Fin (m n)) |
          ∑ j ∈ Finset.univ.erase (j₀ n),
            ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)} ⊆
          {z | ∃ j ∈ Ω n, |z j| ≤ 1} ∪
          {z | ∑ j ∈ Ωc n, ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤
            -((m n : ℝ) ^ p)} := by
        intro z hz
        by_cases hza : ∃ j ∈ Ω n, |z j| ≤ 1
        · left; exact hza
        · right
          push Not at hza
          simp only [mem_ofPred_eq] at hz ⊢
          rw [← hunion, Finset.sum_union hdisj] at hz
          have h_nn : 0 ≤ ∑ j ∈ (Ω n).erase (j₀ n),
              ω n j * cauchyTransform (twoSidedNormalPValue (z j)) := by
            refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ((hω n).1 j) ?_
            exact cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le
              (hza j (Finset.mem_of_mem_erase hj)).le
          linarith
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have h0 := h_abs1_lim.add h_null_sum_lim
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_sum_ub
  have h1 := tendsto_cct_power_one_of_single_signal_rpow hm_top hR hdiag hc₀_pos
    (Eventually.of_forall fun n ↦ hω_lo n (j₀ n)) (p := p) (r' := r')
    (by dsimp only [p]; linarith) (by dsimp only [p, r']; linarith)
    (by dsimp only [r']; linarith) (hj₀_ev.mono fun n hj ↦ hμ_sig n (j₀ n) hj)
    hα h_rem_tail
  exact power_ge_max_of_cct_tendsto_one h1 ε hε

end Papers.arxiv_2107_06040
