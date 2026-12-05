module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2109_06350.EpochDecomposition
public import Papers.arxiv_2109_06350.LinearSdeMarkov

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Compiled-Source Discrepancy Counterexamples and Sharp Repairs

Formal verification of three mathematical discrepancies between the compiled source text of
`arXiv:2109.06350` (`bounded_regret.tex`) and the exact
quantifiers or boundary cases, together with sharp repaired bounds:

1. **Small-argument exponential approximation (`` (a))**:
   * `rmk_e_approx_a_counterexample`: refutes the two-sided inequality
     $c(bt) \le 1 - e^{-bt} \le bt$ for $c \in (0, 1)$ across the full symmetric region
     $|bt| \le 1/10$ (at $b = -1$, $t = 1/10$, $1 - e^{1/10} \le -1/9 < -1/10$).
   * `rmk_e_approx_a_repaired`: establishes the sharp repaired statements combining the one-sided
     bound $0 \le bt \le 1/10$ (`one_sub_exp_neg_bounds_nonneg`) with symmetric two-sided bounds
     on $e^{-bt} \in [9/10, 10/9]$ and on `ouVariance b t` in $[(5/6)t, (5/4)t]$ for
     $|bt| \le 1/10$.
2. **Negative-drift epoch occurrence bound as $M \to 0^+$ (``)**:
   * `lem_epoch_nu_large_neg_a_counterexample`: on the canonical continuous Wiener space
     `(stdWienerInfinitePi, gluedWienerProcess)` with $T = 1$, $\nu = 1$, $X = \{0\}$, $m = M/2$,
     and $a = -(3/4)M$, the conditional probability $P(E_1 \mid a_0 \in \{0\})$ stays bounded below
     by a strictly positive constant independent of $M \in (0, 1]$, contradicting
     $\le C M e^{-c 2^{2\nu} m}$ as $M \to 0^+$.
3. **Small-drift upper-control exit time boundary (`` (1))**:
   * `epochTime_sub_le_of_add_eq`: for any path and space, whenever $\tilde{t} + t' = T$, the event
     $\{t' < t_\nu - \tilde{t} < t''\}$ is empty because $t_\nu \le T$ everywhere.
   * `lem_prob_small_uc_1_counterexample`: refutes the lower bound at the boundary
     $\tilde{t} + t' = T = 1$ using the exact regular-conditional post-stopping exit time
     `condEpochTime` on `(stdWienerInfinitePi, gluedWienerProcess)`.

## Main declarations

* `Papers.arxiv_2109_06350.rmk_e_approx_a_counterexample`
* `Papers.arxiv_2109_06350.rmk_e_approx_a_repaired`
* `Papers.arxiv_2109_06350.lem_epoch_nu_large_neg_a_counterexample`
* `Papers.arxiv_2109_06350.epochTime_sub_le_of_add_eq`
* `Papers.arxiv_2109_06350.condEpochTime`
* `Papers.arxiv_2109_06350.lem_prob_small_uc_1_counterexample`

## Source correspondence

* `bounded_regret.tex`:
  * Section 3, `` (a) (lines 329–332): `rmk_e_approx_a_counterexample`,
    `rmk_e_approx_a_repaired`.
  * Section 3, `` (lines 514–518):
    `lem_epoch_nu_large_neg_a_counterexample`.
  * Section 3, `` (1) (lines 647–650): `epochTime_sub_le_of_add_eq`,
    `condEpochTime`, `lem_prob_small_uc_1_counterexample`.

## Formalization Notes

All three items above are documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Discrepancy in `rmk: e approx` (a) and Sharp Repair -/

section RemarkEApprox

/-- Counterexample showing that the two-sided inequality `c * (b * t) ≤ 1 - exp (-(b * t))` and
`1 - exp (-(b * t)) ≤ b * t` does not hold across the full symmetric region `|b * t| ≤ 1 / 10` for
any `c ∈ (0, 1)`: at `b = -1`, `t = 1 / 10`, we have `1 - exp (1 / 10) ≤ -1 / 9 < -1 / 10`. -/
theorem rmk_e_approx_a_counterexample :
    ¬ ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ b t : ℝ, |b * t| ≤ 1 / 10 →
      c * (b * t) ≤ 1 - Real.exp (-(b * t)) ∧ 1 - Real.exp (-(b * t)) ≤ b * t := by
  rintro ⟨c, _, hc1, h⟩
  have hbt : |(-1 : ℝ) * (1 / 10 : ℝ)| ≤ 1 / 10 := by norm_num
  obtain ⟨hlb, _⟩ := h (-1) (1 / 10) hbt
  have hneg : Real.exp (-(1 / 10 : ℝ)) ≥ 9 / 10 := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have hpos : Real.exp (1 / 10 : ℝ) ≥ 10 / 9 := by
    have hmul : Real.exp (1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have h9 : (9 / 10 : ℝ) * Real.exp (1 / 10 : ℝ) ≤ 1 := by
      calc (9 / 10 : ℝ) * Real.exp (1 / 10 : ℝ)
          ≤ Real.exp (-(1 / 10 : ℝ)) * Real.exp (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right hneg (Real.exp_pos _).le
        _ = 1 := by rw [mul_comm, hmul]
    linarith
  have hmul_val : (-1 : ℝ) * (1 / 10 : ℝ) = -(1 / 10) := by norm_num
  rw [hmul_val, neg_neg] at hlb
  have hc_le : -(1 / 10 : ℝ) < c * (-(1 / 10 : ℝ)) := by nlinarith
  linarith

/-- Sharp small-argument exponential and OU-variance estimates:
(1) on the one-sided interval `0 ≤ b * t ≤ 1 / 10`,
`(10 / 11) * (b * t) ≤ 1 - exp (-(b * t)) ≤ b * t`;
(2) on the full symmetric interval `|b * t| ≤ 1 / 10`, `9 / 10 ≤ exp (-(b * t)) ≤ 10 / 9` and
`(5 / 6) * t ≤ ouVariance b t ≤ (5 / 4) * t` when `b ≠ 0` and `t : ℝ≥0`. -/
theorem rmk_e_approx_a_repaired :
    (∀ b t : ℝ, 0 ≤ b * t → b * t ≤ 1 / 10 →
      (10 / 11 : ℝ) * (b * t) ≤ 1 - Real.exp (-(b * t)) ∧ 1 - Real.exp (-(b * t)) ≤ b * t) ∧
    (∀ b t : ℝ, |b * t| ≤ 1 / 10 →
      (9 / 10 : ℝ) ≤ Real.exp (-(b * t)) ∧ Real.exp (-(b * t)) ≤ 10 / 9) ∧
    (∀ {b : ℝ}, b ≠ 0 → ∀ t : ℝ≥0, |b * (t : ℝ)| ≤ 1 / 10 →
      (5 / 6 : ℝ) * (t : ℝ) ≤ (ouVariance b t : ℝ) ∧
        (ouVariance b t : ℝ) ≤ (5 / 4 : ℝ) * (t : ℝ)) := by
  refine ⟨fun b t h0 h1 ↦ one_sub_exp_neg_bounds_nonneg h0 h1, fun b t habs ↦ ?_,
    fun hb t habs ↦ ouVariance_bounds_of_abs_mul_le hb habs⟩
  obtain ⟨hlo', hhi'⟩ := abs_le.mp habs
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(b * t)) := by
    linarith [Real.add_one_le_exp (-(b * t))]
  have h2 : Real.exp (-(b * t)) ≤ 10 / 9 := by
    have he : Real.exp (b * t) * Real.exp (-(b * t)) = 1 := by rw [← Real.exp_add]; simp
    have hpos_den : (9 / 10 : ℝ) ≤ Real.exp (b * t) := by
      linarith [Real.add_one_le_exp (b * t)]
    nlinarith [Real.exp_pos (-(b * t))]
  exact ⟨h1, h2⟩

end RemarkEApprox

/-! ### 2. Discrepancy in `lem: epoch nu large neg a` as $M \to 0^+$ -/

section LemmaEpochNuLargeNegA

private lemma integral_Ioc_nnvolume_eq_interval {f : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b) :
    (∫ s in Ioc a b, f s ∂nnvolume) = ∫ s in (a : ℝ)..(b : ℝ), f s.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext x; simp only [mem_preimage, mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  have hres : nnvolume.restrict (Ioc a b) =
      (volume.restrict (Ioc (a : ℝ) (b : ℝ))).comap ((↑) : ℝ≥0 → ℝ) := by
    rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_restrict, hpre]
  have h1 : ∫ s, f s ∂((volume.restrict (Ioc (a : ℝ) (b : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) =
      ∫ s, f s.toNNReal ∂(((volume.restrict (Ioc (a : ℝ) (b : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).map
        ((↑) : ℝ≥0 → ℝ)) := by
    rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
    simp only [Real.toNNReal_coe]
  have hmap : ((volume.restrict (Ioc (a : ℝ) (b : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
    rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_eq_self_of_ae_mem]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      ⟨s.toNNReal, Real.coe_toNNReal s (a.coe_nonneg.trans hs.1.le)⟩
  rw [hres, h1, hmap]

private lemma starStatePath_eq_linSol_of_lt_epochStartPath_two {a : ℝ} {w : ℝ≥0 → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < epochStartPath a w 2) :
    starStatePath a w t = linSol a 0 w t := by
  have hsol := (solvesPathwiseLinearControlSDE_iff.mp
    (starStatePath_solvesPathwiseLinearControlSDE a hw hw0)).2.2.2
  refine eq_linSol_of_integral_eq hw (continuous_starStatePath a hw) (T := t)
    (fun τ hτ ↦ ?_) t le_rfl
  have hτ_lt : (τ : WithTop ℝ≥0) < epochStartPath a w 2 :=
    (WithTop.coe_le_coe.mpr hτ).trans_lt ht
  have hctrl_zero : EqOn (fun s ↦ a * starStatePath a w s + starCtrlPath a w s)
      (fun s ↦ a * starStatePath a w s) (Ioc 0 τ) := fun s hs ↦ by
    have hs_lt : (s : WithTop ℝ≥0) < epochStartPath a w 2 :=
      (WithTop.coe_le_coe.mpr hs.2).trans_lt hτ_lt
    have hidx_le : starEpochIndex a w s ≤ 1 := by
      by_contra hgt
      have h2_le : 2 ≤ starEpochIndex a w s := Nat.succ_le_of_lt (not_le.mp hgt)
      have hspec := (starEpochIndex_spec a hw s).1
      exact (hs_lt.trans_le ((epochStartPath_mono a w h2_le).trans hspec)).false
    have hgain0 : epochGainPath a w (starEpochIndex a w s) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hidx_le with h0 | h1
      · rw [h0, epochGainPath_zero]
      · rw [h1, epochGainPath_one]
    dsimp only
    rw [starCtrlPath_def, hgain0, mul_zero, zero_mul, add_zero]
  have heq_τ := hsol τ
  rw [setIntegral_congr_fun measurableSet_Ioc hctrl_zero,
    integral_Ioc_nnvolume_eq_interval zero_le] at heq_τ
  simpa only [NNReal.coe_zero, zero_add] using heq_τ

private lemma half_le_ouVariance_of_neg {a : ℝ} (ha : a < 0) :
    (1 / 2 : ℝ) ≤ (ouVariance a (1 / 2 : ℝ≥0) : ℝ) := by
  rw [coe_ouVariance_of_ne_zero ha.ne]
  have hx : 0 < -a := neg_pos.mpr ha
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe]
  have hnum : -a ≤ Real.exp (-a) - 1 := by linarith [Real.add_one_le_exp (-a)]
  have hdiv : (1 / 2 : ℝ) ≤ (Real.exp (-a) - 1) / (2 * (-a)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have heq : (1 - Real.exp (-2 * a * (1 / 2))) / (2 * a) =
      (Real.exp (-a) - 1) / (2 * (-a)) := by
    have hexp : -2 * a * (1 / 2 : ℝ) = -a := by ring
    rw [hexp]
    field_simp [ha.ne]
    ring
  rw [heq]
  exact hdiv

private lemma epochOccurs_half_of_two_le_linSol {a : ℝ}
    {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0)
    (hge : 2 ≤ |linSol a 0 w (1 / 2 : ℝ≥0)|) :
    epochStartPath a w 1 < (1 : WithTop ℝ≥0) ∧ epochStartPath a w 2 < (1 : WithTop ℝ≥0) := by
  have hle2 : epochStartPath a w 2 ≤ ((1 / 2 : ℝ≥0) : WithTop ℝ≥0) := by
    by_contra hnot
    have hlt2 : ((1 / 2 : ℝ≥0) : WithTop ℝ≥0) < epochStartPath a w 2 := lt_of_not_ge hnot
    have hlt_abs : |starStatePath a w (1 / 2 : ℝ≥0)| < 2 := by
      simpa using abs_starStatePath_lt_pow a hw hlt2
    rw [starStatePath_eq_linSol_of_lt_epochStartPath_two hw hw0 hlt2] at hlt_abs
    exact absurd hlt_abs (not_lt_of_ge hge)
  have hhalf_lt_one : ((1 / 2 : ℝ≥0) : WithTop ℝ≥0) < (1 : WithTop ℝ≥0) :=
    WithTop.coe_lt_coe.mpr (by norm_num)
  have h2_lt : epochStartPath a w 2 < (1 : WithTop ℝ≥0) := hle2.trans_lt hhalf_lt_one
  have h1_lt : epochStartPath a w 1 < (1 : WithTop ℝ≥0) :=
    (epochStartPath_mono a w (by norm_num : 1 ≤ 2)).trans_lt h2_lt
  exact ⟨h1_lt, h2_lt⟩

/-- Counterexample refuting `` as stated in `arXiv:2109.06350`
(`bounded_regret.tex:514-518`) when `M → 0+`: on the canonical continuous Wiener space
`(stdWienerInfinitePi, gluedWienerProcess)` with horizon `T = 1`, taking `ν = 1`, `X = {0}`,
`m = M / 2`, and `a = -(3 / 4) * M` yields `P(E_1 | a_0 ∈ {0}) ≥ p₀ > 0` for a positive
constant `p₀` independent of `M ∈ (0, 1]`, whereas `C * M * exp (-c * 2 ^ 2 * m) → 0`. -/
theorem lem_epoch_nu_large_neg_a_counterexample :
    ¬ ∃ (C : ℝ) (c : ℝ), 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ (a m M : ℝ) (ν : ℕ) (X : Set ℝ),
        0 < m → m < M → 1 ≤ ν → X ⊆ Ici 0 →
        (∀ x ∈ X, m < 2 * x - a ∧ 2 * x - a < M) →
        stdWienerInfinitePi[epochOccurs 1 a gluedWienerProcess (ν + 1) |
          epochOccurs 1 a gluedWienerProcess ν ∩
            epochGainVar a gluedWienerProcess ν ⁻¹' X] ≤
          ENNReal.ofReal (C * M * Real.exp (-c * (2 : ℝ) ^ (2 * ν) * m)) := by
  rintro ⟨C, c, hC_pos, hc_pos, _, hbound⟩
  let r₀ : ℝ := 2 * Real.exp (1 / 2 : ℝ) * √2
  let p₀ : ℝ := 1 - cdf (gaussianReal 0 1) r₀
  have hp₀_pos : 0 < p₀ := sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero r₀)
  let M : ℝ := min 1 (p₀ / (2 * C))
  have hM_pos : 0 < M := lt_min zero_lt_one (div_pos hp₀_pos (by positivity))
  have hM_le_one : M ≤ 1 := min_le_left _ _
  have hM_le_half : C * M ≤ p₀ / 2 := by
    have h1 : M ≤ p₀ / (2 * C) := min_le_right _ _
    calc C * M ≤ C * (p₀ / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC_pos.le
      _ = p₀ / 2 := by field_simp [hC_pos.ne']
  let a : ℝ := -(3 / 4 : ℝ) * M
  let m : ℝ := M / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_lt : m < M := by dsimp only [m]; linarith
  have ha_neg : a < 0 := by dsimp only [a]; linarith
  have ha_ge : -1 ≤ a := by dsimp only [a]; linarith
  have hX_sub : ({0} : Set ℝ) ⊆ Ici 0 := by
    intro x hx; simp only [mem_singleton_iff] at hx; simp [hx]
  have hX_mem : ∀ x ∈ ({0} : Set ℝ), m < 2 * x - a ∧ 2 * x - a < M := by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    dsimp only [a, m]
    constructor <;> linarith
  have hcond_le := hbound a m M 1 {0} hm_pos hm_lt le_rfl hX_sub hX_mem
  have hmeas_glued : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hmeas_glued
  have hW_adp : Adapted ℱ gluedWienerProcess :=
    fun t ↦ (Filtration.stronglyAdapted_natural hmeas_glued t).measurable
  have hE1_meas : MeasurableSet (epochOccurs 1 a gluedWienerProcess 1) :=
    ℱ.le 1 _ (measurableSet_epochOccurs hW_adp continuous_gluedWienerProcess 1 a 1)
  have hgain_pre : epochGainVar a gluedWienerProcess 1 ⁻¹' {0} = Set.univ := by
    ext ω
    simp [epochGainVar_def, epochGainPath_one]
  have hcond_set : epochOccurs 1 a gluedWienerProcess 1 ∩
      epochGainVar a gluedWienerProcess 1 ⁻¹' {0} = epochOccurs 1 a gluedWienerProcess 1 := by
    rw [hgain_pre, inter_univ]
  rw [hcond_set, cond_apply hE1_meas] at hcond_le
  have hlaw_lin : HasLaw
      (fun ω ↦ Real.exp (-a * ((1 / 2 : ℝ≥0) : ℝ)) *
        linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) - 0)
      (gaussianReal 0 (ouVariance a (1 / 2 : ℝ≥0))) stdWienerInfinitePi :=
    hasLaw_exp_neg_mul_linSol_sub isPreBrownianReal_gluedWienerProcess
      (ae_of_all _ continuous_gluedWienerProcess) gluedWienerProcess_zero ha_neg.ne 0 (1 / 2 : ℝ≥0)
  let v : ℝ≥0 := ouVariance a (1 / 2 : ℝ≥0)
  have hv_ge : (1 / 2 : ℝ) ≤ (v : ℝ) := half_le_ouVariance_of_neg ha_neg
  have hv_pos : 0 < v := by
    rw [← NNReal.coe_pos]
    linarith
  have hsqrt_v_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv_pos)
  have hsqrt_v_ge : 1 / √2 ≤ √(v : ℝ) := by
    have h1 : (1 / 2 : ℝ) = (1 / √2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    rw [h1] at hv_ge
    exact Real.le_sqrt_of_sq_le hv_ge
  let R : ℝ := 2 * Real.exp (1 / 2 : ℝ)
  have hsub_ev : {ω | R ≤ Real.exp (-a * (1 / 2 : ℝ)) *
      linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) - 0} ⊆
      epochOccurs 1 a gluedWienerProcess 1 ∩ epochOccurs 1 a gluedWienerProcess 2 := by
    intro ω hω
    simp only [mem_ofPred_eq, sub_zero] at hω
    have hexp_le : Real.exp (-a * (1 / 2 : ℝ)) ≤ Real.exp (1 / 2 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlin_ge : 2 ≤ linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) := by
      have hpos_val : 0 < linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) := by
        have hpos_prod : 0 < Real.exp (-a * (1 / 2 : ℝ)) *
            linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) :=
          lt_of_lt_of_le (by positivity) hω
        exact pos_of_mul_pos_right hpos_prod (Real.exp_pos _).le
      have hmul_le : Real.exp (-a * (1 / 2 : ℝ)) *
          linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) ≤
          Real.exp (1 / 2 : ℝ) * linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) :=
        mul_le_mul_of_nonneg_right hexp_le hpos_val.le
      have h2_mul : 2 * Real.exp (1 / 2 : ℝ) ≤
          Real.exp (1 / 2 : ℝ) * linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) :=
        hω.trans hmul_le
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlin_abs : 2 ≤ |linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0)| :=
      hlin_ge.trans (le_abs_self _)
    exact epochOccurs_half_of_two_le_linSol (continuous_gluedWienerProcess ω)
      (gluedWienerProcess_zero ω) hlin_abs
  have hp₀_le_gauss : ENNReal.ofReal p₀ ≤ gaussianReal 0 v (Ici R) := by
    have hIci_le : gaussianReal 0 v (Ioi R) ≤ gaussianReal 0 v (Ici R) :=
      measure_mono Ioi_subset_Ici_self
    have hr_le : R / √(v : ℝ) ≤ r₀ := by
      have hdiv : R / √(v : ℝ) ≤ R / (1 / √2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_v_ge
      have heq : R / (1 / √2) = r₀ := by dsimp only [R, r₀]; field_simp
      exact heq ▸ hdiv
    have hp₀_le_cdf : p₀ ≤ (gaussianReal 0 v).real (Ioi R) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_pos.ne' R, zero_sub,
        neg_div, cdf_gaussianReal_zero_one_neg]
      have hmono := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hr_le
      dsimp only [p₀]
      linarith
    calc ENNReal.ofReal p₀
        ≤ ENNReal.ofReal ((gaussianReal 0 v).real (Ioi R)) := ENNReal.ofReal_le_ofReal hp₀_le_cdf
      _ = gaussianReal 0 v (Ioi R) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ gaussianReal 0 v (Ici R) := hIci_le
  have hp₀_le_inter : ENNReal.ofReal p₀ ≤
      stdWienerInfinitePi (epochOccurs 1 a gluedWienerProcess 1 ∩
        epochOccurs 1 a gluedWienerProcess 2) := by
    have h1 : gaussianReal 0 v (Ici R) = stdWienerInfinitePi
        {ω | R ≤ Real.exp (-a * (1 / 2 : ℝ)) *
          linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) - 0} := by
      change gaussianReal 0 v (Ici R) = stdWienerInfinitePi
        ((fun ω ↦ Real.exp (-a * ((1 / 2 : ℝ≥0) : ℝ)) *
          linSol a 0 (fun r ↦ gluedWienerProcess r ω) (1 / 2 : ℝ≥0) - 0) ⁻¹' Ici R)
      exact (hlaw_lin.measure_eq measurableSet_Ici).symm
    exact hp₀_le_gauss.trans (h1.le.trans (measure_mono hsub_ev))
  have hcond_ge : ENNReal.ofReal p₀ ≤
      (stdWienerInfinitePi (epochOccurs 1 a gluedWienerProcess 1))⁻¹ *
        stdWienerInfinitePi (epochOccurs 1 a gluedWienerProcess 1 ∩
          epochOccurs 1 a gluedWienerProcess 2) := by
    have hE1_le_one : stdWienerInfinitePi (epochOccurs 1 a gluedWienerProcess 1) ≤ 1 := prob_le_one
    have hinv_ge_one : 1 ≤ (stdWienerInfinitePi (epochOccurs 1 a gluedWienerProcess 1))⁻¹ := by
      rw [← inv_one]
      exact ENNReal.inv_le_inv.mpr hE1_le_one
    calc ENNReal.ofReal p₀
        = 1 * ENNReal.ofReal p₀ := (one_mul _).symm
      _ ≤ (stdWienerInfinitePi (epochOccurs 1 a gluedWienerProcess 1))⁻¹ *
            stdWienerInfinitePi (epochOccurs 1 a gluedWienerProcess 1 ∩
              epochOccurs 1 a gluedWienerProcess 2) :=
          mul_le_mul' hinv_ge_one hp₀_le_inter
  have hrhs_le : C * M * Real.exp (-c * (2 : ℝ) ^ (2 * 1) * m) ≤ p₀ / 2 := by
    have hexp_arg : -c * (2 : ℝ) ^ (2 * 1) * m ≤ 0 := by
      have : 0 ≤ c * (2 : ℝ) ^ (2 * 1) * m := by positivity
      linarith
    have hexp_le : Real.exp (-c * (2 : ℝ) ^ (2 * 1) * m) ≤ 1 :=
      Real.exp_le_one_iff.mpr hexp_arg
    calc C * M * Real.exp (-c * (2 : ℝ) ^ (2 * 1) * m)
        ≤ C * M * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = C * M := mul_one _
      _ ≤ p₀ / 2 := hM_le_half
  have hchain : ENNReal.ofReal p₀ ≤ ENNReal.ofReal (p₀ / 2) :=
    hcond_ge.trans (hcond_le.trans (ENNReal.ofReal_le_ofReal hrhs_le))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
  linarith

end LemmaEpochNuLargeNegA

/-! ### 3. Discrepancy in `lem: prob-small-uc` (1) at the Boundary $\tilde{t} + t' = T$ -/

section LemmaProbSmallUcBoundary

/-- Pathwise boundary identity: whenever `(t0 : ℝ) + t' = T`, the interval
`{ω | t' < (epochTime T a W ν ω : ℝ) - t0 ∧ (epochTime T a W ν ω : ℝ) - t0 < t''}` is empty,
because `epochTime T a W ν ω ≤ T` everywhere. -/
theorem epochTime_sub_le_of_add_eq {Ω : Type*} (T t0 : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (ν : ℕ) {t' t'' : ℝ} (hsum : (t0 : ℝ) + t' = (T : ℝ)) :
    {ω : Ω | t' < (epochTime T a W ν ω : ℝ) - (t0 : ℝ) ∧
        (epochTime T a W ν ω : ℝ) - (t0 : ℝ) < t''} = ∅ := by
  ext ω
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hlt _
  have hle_T : (epochTime T a W ν ω : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (min_le_right _ T : epochTime T a W ν ω ≤ T)
  linarith

/-- Regular-conditional post-stopping exit time from the level `2 ^ ν` starting at `(t0, a0, y₀)`
along increment path `w : ℝ≥0 → ℝ`, truncated at horizon `T : ℝ≥0`. -/
def condEpochTime (T t0 : ℝ≥0) (a a0 y₀ : ℝ) (ν : ℕ) (w : ℝ≥0 → ℝ) : ℝ≥0 :=
  match hittingAfter (fun r (_ : Unit) ↦ linSol (a - 2 * a0) y₀ w r)
      {x : ℝ | (2 : ℝ) ^ ν ≤ |x|} 0 () with
  | ⊤ => T
  | some d => min (t0 + d) T

/-- Definitional unfolding of `condEpochTime`. -/
theorem condEpochTime_def (T t0 : ℝ≥0) (a a0 y₀ : ℝ) (ν : ℕ) (w : ℝ≥0 → ℝ) :
    condEpochTime T t0 a a0 y₀ ν w =
      match hittingAfter (fun r (_ : Unit) ↦ linSol (a - 2 * a0) y₀ w r)
          {x : ℝ | (2 : ℝ) ^ ν ≤ |x|} 0 () with
      | ⊤ => T
      | some d => min (t0 + d) T := rfl

/-- `condEpochTime` is unconditionally bounded by `T`. -/
theorem condEpochTime_le (T t0 : ℝ≥0) (a a0 y₀ : ℝ) (ν : ℕ) (w : ℝ≥0 → ℝ) :
    condEpochTime T t0 a a0 y₀ ν w ≤ T := by
  rw [condEpochTime_def]
  cases h : hittingAfter (fun r (_ : Unit) ↦ linSol (a - 2 * a0) y₀ w r)
      {x : ℝ | (2 : ℝ) ^ ν ≤ |x|} 0 () with
  | top => exact le_rfl
  | coe d => exact min_le_right _ _

/-- Counterexample refuting the weak inequality `t0 + t' ≤ T` in `` (1)
(`bounded_regret.tex:647-650`) at the boundary `t0 + t' = T`: on `(stdWienerInfinitePi,
gluedWienerProcess)` with `T = 1`, taking `ν = 1`, `a0 = 0`, `δ = 1 / 2`, sufficiently large
`a > 0`, and `t0 = (1 - t').toNNReal` makes `t0 + t' = 1`, so `condEpochTime 1 t0 ... - t0 ≤ t'`
everywhere and the target event is empty (`probability 0`), while the stated lower bound
`1 - C * exp (-2 ^ (2 * ν) * a * δ ^ 2 * c)` is strictly positive. -/
theorem lem_prob_small_uc_1_counterexample :
    ¬ ∃ (C : ℝ) (c : ℝ), 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ (ν : ℕ) (a a0 : ℝ) (t0 : ℝ≥0) (δ : ℝ),
        1 ≤ ν → 0 < a → a0 ≤ a / 4 → (t0 : ℝ) < (1 : ℝ≥0) → 0 < δ → δ < 1 →
        let t' := (Real.log 2 - Real.log (1 + δ)) / (a - 2 * a0)
        let t'' := (Real.log 2 - Real.log (1 - δ)) / (a - 2 * a0)
        (t0 : ℝ) + t' ≤ (1 : ℝ≥0) →
        ENNReal.ofReal (1 - C * Real.exp (-(2 : ℝ) ^ (2 * ν) * a * δ ^ 2 * c)) ≤
          stdWienerInfinitePi
            {ω | t' < (condEpochTime 1 t0 a a0 ((2 : ℝ) ^ (ν - 1)) ν
                (fun r ↦ gluedWienerProcess r ω) : ℝ) - (t0 : ℝ) ∧
              (condEpochTime 1 t0 a a0 ((2 : ℝ) ^ (ν - 1)) ν
                (fun r ↦ gluedWienerProcess r ω) : ℝ) - (t0 : ℝ) < t''} := by
  rintro ⟨C, c, hC_pos, hc_pos, _, hbound⟩
  let a : ℝ := max (2 * Real.log (4 / 3)) (max 1 ((Real.log (2 * C) + 1) / c))
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog43_lt : Real.log (4 / 3) < a := by
    have h1 : 2 * Real.log (4 / 3) ≤ a := le_max_left _ _
    linarith
  have hac_gt : Real.log (2 * C) < c * a := by
    have h1 : (Real.log (2 * C) + 1) / c ≤ a :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : Real.log (2 * C) + 1 ≤ c * a := by
      simpa only [mul_comm] using (div_le_iff₀ hc_pos).mp h1
    linarith
  let δ : ℝ := 1 / 2
  let t' : ℝ := (Real.log 2 - Real.log (1 + δ)) / (a - 2 * 0)
  have ht'_eq : t' = Real.log (4 / 3) / a := by
    dsimp only [t', δ]
    have hlog : Real.log 2 - Real.log (1 + (1 / 2 : ℝ)) = Real.log (4 / 3) := by
      rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hlog, mul_zero, sub_zero]
  have ht'_pos : 0 < t' := by rw [ht'_eq]; exact div_pos hlog43_pos ha_pos
  have ht'_lt_one : t' < 1 := by rw [ht'_eq, div_lt_one ha_pos]; exact hlog43_lt
  let t0 : ℝ≥0 := (1 - t').toNNReal
  have ht0_coe : (t0 : ℝ) = 1 - t' := Real.coe_toNNReal _ (by linarith)
  have ht0_lt_one : (t0 : ℝ) < ((1 : ℝ≥0) : ℝ) := by
    rw [ht0_coe, NNReal.coe_one]
    linarith
  have hsum : (t0 : ℝ) + t' ≤ ((1 : ℝ≥0) : ℝ) := by
    rw [ht0_coe, NNReal.coe_one]
    linarith
  have hres := hbound 1 a 0 t0 δ le_rfl ha_pos (by linarith) ht0_lt_one (by norm_num) (by norm_num)
    hsum
  have hevent_empty :
      {ω | t' < (condEpochTime 1 t0 a 0 ((2 : ℝ) ^ (1 - 1)) 1
          (fun r ↦ gluedWienerProcess r ω) : ℝ) - (t0 : ℝ) ∧
        (condEpochTime 1 t0 a 0 ((2 : ℝ) ^ (1 - 1)) 1
          (fun r ↦ gluedWienerProcess r ω) : ℝ) - (t0 : ℝ) <
            (Real.log 2 - Real.log (1 - δ)) / (a - 2 * 0)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hlt _
    have hle1 : (condEpochTime 1 t0 a 0 ((2 : ℝ) ^ (1 - 1)) 1
        (fun r ↦ gluedWienerProcess r ω) : ℝ) ≤ 1 := by
      have h0 := condEpochTime_le 1 t0 a 0 ((2 : ℝ) ^ (1 - 1)) 1 (fun r ↦ gluedWienerProcess r ω)
      exact_mod_cast h0
    rw [ht0_coe] at hlt
    linarith
  change ENNReal.ofReal (1 - C * Real.exp (-(2 : ℝ) ^ (2 * 1) * a * δ ^ 2 * c)) ≤
    stdWienerInfinitePi _ at hres
  rw [hevent_empty, measure_empty] at hres
  have hexp_lt : C * Real.exp (-(2 : ℝ) ^ (2 * 1) * a * δ ^ 2 * c) < 1 := by
    have hpow : -(2 : ℝ) ^ (2 * 1) * a * (1 / 2 : ℝ) ^ 2 * c = -(c * a) := by ring
    dsimp only [δ]
    rw [hpow, Real.exp_neg]
    have hlt_exp : 2 * C < Real.exp (c * a) := by
      calc 2 * C = Real.exp (Real.log (2 * C)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (c * a) := Real.exp_lt_exp.mpr hac_gt
    have hinv : (Real.exp (c * a))⁻¹ < (2 * C)⁻¹ :=
      inv_strictAnti₀ (by positivity) hlt_exp
    have hmul : C * (Real.exp (c * a))⁻¹ < C * (2 * C)⁻¹ :=
      mul_lt_mul_of_pos_left hinv hC_pos
    have hhalf : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [hC_pos.ne']
    linarith
  have hpos_lhs : (0 : ℝ≥0∞) <
      ENNReal.ofReal (1 - C * Real.exp (-(2 : ℝ) ^ (2 * 1) * a * δ ^ 2 * c)) :=
    ENNReal.ofReal_pos.mpr (sub_pos.mpr hexp_lt)
  exact absurd (lt_of_lt_of_le hpos_lhs hres) (lt_irrefl 0)

end LemmaProbSmallUcBoundary

end Papers.arxiv_2109_06350

end
