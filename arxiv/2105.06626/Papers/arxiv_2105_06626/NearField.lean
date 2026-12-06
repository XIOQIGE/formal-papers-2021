module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia
   Lin, "Near- and far-field expansions for stationary solutions of Poisson--Nernst--Planck
   equations", arXiv:2105.06626, https://arxiv.org/abs/2105.06626, DOI:
   https://doi.org/10.1002/mma.7453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06626.NearFieldOrders

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2105_06626.AsymptoticTheta

/-!
# Near-Field Asymptotic Expansions (`0 < α < 1` and Global Scaling)

This module completes the near-field asymptotic analysis of the single-ion nonlocal
Liouville--Bratu--Gelfand problem `(1.05)–(1.06)` by establishing the `0 < α < 1` expansions
(`(2.10)–(2.11)`, the three-regime inner expansions, the multiplicative repair of `(2.11)`, and
counterexamples for additive `(2.11)` when `1 / 2 ≤ α < 1`), together with the leading-order
scaling `(1.17)`, remarks `(i)–(ii)`, and the potential-difference limits `(1.18)–(1.19)`, while
publicly re-exporting `NearFieldOrders`.

## Main declarations

* `Papers.arxiv_2105_06626.theorem_2_2_d1`,
  `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_gt_third`,
  `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third`,
  `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third_additive`,
  `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third_critical_limit`,
  `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third_critical`,
  `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third_counterexample`,
  `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_lt_third`: `0 < α < 1` value expansion `(2.10)`
  and three-regime inner log expansions across `α = 1 / 3` (with critical-parameter repair and
  disproof at `48 * π - p ^ 3 * π ^ 3 = 0`).
* `Papers.arxiv_2105_06626.theorem_2_2_d2_rel`,
  `Papers.arxiv_2105_06626.theorem_2_2_d2_lt_half`,
  `Papers.arxiv_2105_06626.theorem_2_2_d2_eq_half`,
  `Papers.arxiv_2105_06626.theorem_2_2_d2_gt_half`,
  `Papers.arxiv_2105_06626.eq_2_11_counterexample_half`,
  `Papers.arxiv_2105_06626.eq_2_11_counterexample_gt_half`: multiplicative repair of `(2.11)`,
  three-regime derivative remainder behavior across `α = 1 / 2`, and disproofs of additive
  `(2.11)` for `1 / 2 ≤ α < 1`.
* `Papers.arxiv_2105_06626.nearField_leading_order`,
  `Papers.arxiv_2105_06626.tendsto_nearField_div_log_inv`,
  `Papers.arxiv_2105_06626.tendsto_nearField_potential_diff_alpha`: leading-order scaling
  `(1.17)` and remarks `(i)–(ii)`.
* `Papers.arxiv_2105_06626.nearField_boundary_diff_lt_one`,
  `Papers.arxiv_2105_06626.nearField_boundary_diff_eq_one`,
  `Papers.arxiv_2105_06626.nearField_boundary_diff_gt_one`,
  `Papers.arxiv_2105_06626.nearField_two_pt_diff_lt_one`,
  `Papers.arxiv_2105_06626.nearField_two_pt_diff_eq_one`,
  `Papers.arxiv_2105_06626.two_mul_abs_log_add_two_mem_Ioo`,
  `Papers.arxiv_2105_06626.nearField_two_pt_diff_gt_one`: potential-difference limits
  `(1.18)–(1.19)`.

## Source correspondence

* Equations `(1.17)`, `(1.18)`, `(1.19)`, `(2.10)`, `(2.11)`, `(3.20)–(3.24)`, and
  ``(d) in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

* In `(2.11)` (``(d2)) for `0 < α < 1`, the additive form
  `-(2 / p) λ^α + o_λ` holds only for `0 < α < 1 / 2`: the `λ^{2α - 1}` term converges to
  `4 / p²` at `α = 1 / 2` and diverges to `+∞` for `1 / 2 < α < 1`. Formalized via the
  multiplicative repair `-(2 / p) λ^α (1 + o_λ)` for all `0 < α < 1`, the three-regime remainder
  limits, and `eq_2_11_counterexample_half` / `eq_2_11_counterexample_gt_half`.
* In the `α = 1 / 3` three-term inner log expansion (Section 3.1, Case 4), the multiplicative
  `λ⁻¹` factor `((48π - p³π³) / (48λ))(1 + o_λ)` fails at `p = (48 / π²) ^ (1 / 3) > 0`
  because the `λ⁻¹` term vanishes while the leading correction is `-pπ / λ^{4/3}`
  (`theorem_2_2_d1_inner_eq_third_counterexample`, `theorem_2_2_d1_inner_eq_third_critical`, and
  unconditional additive `theorem_2_2_d1_inner_eq_third_additive`).
-/

@[expose] public section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2105_06626

/-! ### `Theorem 2.2(d)`: near-field expansions for `0 < α < 1` -/

private lemma tendsto_lam_rpow_mul_nearFieldAngle {p alpha : ℝ} (ha1 : alpha < 1) :
    Tendsto (fun lam ↦ lam ^ alpha * nearFieldAngle p alpha lam) atTop (𝓝 (p * Real.pi / 2)) := by
  have heq : (fun lam ↦ lam ^ alpha * nearFieldAngle p alpha lam) =ᶠ[atTop]
      fun lam ↦ lam ^ (alpha - 1) * (lam * singleIonDelta lam) + p * singleIonTheta lam := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [nearFieldAngle_def]
    have he : lam ^ alpha * singleIonDelta lam =
        lam ^ (alpha - 1) * (lam * singleIonDelta lam) := by
      rw [Real.rpow_sub hlam, Real.rpow_one]; field_simp [hlam.ne']
    rw [mul_add, he]; congr 1; field_simp [(Real.rpow_pos_of_pos hlam alpha).ne']
  have h1 := (tendsto_rpow_neg_sub_atTop ha1).mul tendsto_lam_mul_singleIonDelta
  rw [zero_mul] at h1
  have htot := h1.add (tendsto_singleIonTheta_atTop.const_mul p)
  rw [zero_add, show p * (Real.pi / 2) = p * Real.pi / 2 by ring] at htot
  exact htot.congr' heq.symm

private lemma tendsto_lam_mul_nearFieldAngle_sub_inner {p alpha : ℝ} (ha0 : 0 < alpha) :
    Tendsto (fun lam ↦ lam * (nearFieldAngle p alpha lam - p * Real.pi / (2 * lam ^ alpha)))
      atTop (𝓝 Real.pi) := by
  have heq : (fun lam ↦ lam * (nearFieldAngle p alpha lam - p * Real.pi / (2 * lam ^ alpha)))
      =ᶠ[atTop] fun lam ↦
        lam * singleIonDelta lam - p * lam ^ (-alpha) * (lam * singleIonDelta lam) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [nearFieldAngle_def, singleIonDelta_def, Real.rpow_neg hlam.le]
    field_simp [(Real.rpow_pos_of_pos hlam alpha).ne']; ring
  have htail : Tendsto (fun lam ↦ p * lam ^ (-alpha) * (lam * singleIonDelta lam))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha0).const_mul p).mul tendsto_lam_mul_singleIonDelta
  simpa using (tendsto_lam_mul_singleIonDelta.sub htail).congr' heq.symm

private lemma tendsto_sin_nearFieldAngle_div_rpow {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    (ha1 : alpha < 1) :
    Tendsto (fun lam ↦ lam ^ alpha * Real.sin (nearFieldAngle p alpha lam))
      atTop (𝓝 (p * Real.pi / 2)) := by
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp ha0
  have hcub := tendsto_rpow_cub_mul_sin_sub_id ha0 hψ_half
    (tendsto_lam_rpow_mul_nearFieldAngle (p := p) ha1)
  have heq : (fun lam ↦ lam ^ alpha * Real.sin (nearFieldAngle p alpha lam)) =ᶠ[atTop]
      fun lam ↦ lam ^ (-2 * alpha) * (lam ^ (3 * alpha) *
        (Real.sin (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam)) +
        lam ^ alpha * nearFieldAngle p alpha lam := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [← mul_assoc, ← Real.rpow_add hlam, show -2 * alpha + 3 * alpha = alpha by ring]; ring
  have hr : Tendsto (fun lam : ℝ ↦ lam ^ (-2 * alpha)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_neg_atTop (by linarith : 0 < 2 * alpha)
  simpa using ((hr.mul hcub).add (tendsto_lam_rpow_mul_nearFieldAngle (p := p) ha1)).congr'
    heq.symm

/-- Sub-critical near-field value expansion: for `0 < α < 1` and `p > 0`, there exists
`o lam → 0` such that
`u lam (nearFieldPt p alpha lam) = 2 * α * log (1 / lam) + 2 * log (p * π / 2) + o lam`. -/
theorem theorem_2_2_d1 {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p alpha lam) =
          2 * alpha * Real.log (1 / lam) + 2 * Real.log (p * Real.pi / 2) + o lam := by
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp ha0
  have hc_pos : 0 < p * Real.pi / 2 := by positivity
  have hlim_ratio : Tendsto (fun lam ↦
      Real.sin (nearFieldAngle p alpha lam) / (p * Real.pi / (2 * lam ^ alpha))) atTop (𝓝 1) := by
    have heq : (fun lam ↦
        Real.sin (nearFieldAngle p alpha lam) / (p * Real.pi / (2 * lam ^ alpha))) =ᶠ[atTop]
        fun lam ↦ (lam ^ alpha * Real.sin (nearFieldAngle p alpha lam)) / (p * Real.pi / 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      field_simp [(Real.rpow_pos_of_pos hlam alpha).ne', hc_pos.ne']
    have hdiv := (tendsto_sin_nearFieldAngle_div_rpow hp ha0 ha1).div_const (p * Real.pi / 2)
    rw [div_self hc_pos.ne'] at hdiv
    exact hdiv.congr' heq.symm
  have heq : (fun lam ↦ u lam (nearFieldPt p alpha lam) -
      (2 * alpha * Real.log (1 / lam) + 2 * Real.log (p * Real.pi / 2))) =ᶠ[atTop]
      fun lam ↦ 2 * Real.log
        (Real.sin (nearFieldAngle p alpha lam) / (p * Real.pi / (2 * lam ^ alpha))) := by
    filter_upwards [eventuallyEq_nearField_singleIonSol hp ha0 hu, hψ_half,
      eventually_gt_atTop (0 : ℝ)] with lam hu_eq hψm hlam
    have hs_pos : 0 < Real.sin (nearFieldAngle p alpha lam) :=
      Real.sin_pos_of_pos_of_lt_pi hψm.1 (hψm.2.trans (by linarith [Real.pi_gt_three]))
    have hlog_y := log_div_rpow_eq hc_pos hlam (a := alpha)
    rw [hu_eq, Real.log_div hs_pos.ne' (by positivity),
      show p * Real.pi / (2 * lam ^ alpha) = (p * Real.pi / 2) / lam ^ alpha by ring]
    linarith
  have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim_ratio).const_mul 2
  rw [Real.log_one, mul_zero] at hlog
  exact ⟨fun lam ↦ u lam (nearFieldPt p alpha lam) -
      (2 * alpha * Real.log (1 / lam) + 2 * Real.log (p * Real.pi / 2)),
    hlog.congr' heq.symm, Eventually.of_forall fun _ ↦ by ring⟩

private lemma exists_log_inner_from_sin_ratio {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    {B : ℝ → ℝ} (hB : ∀ᶠ lam in atTop, B lam ≠ 0)
    (ht : Tendsto (fun lam ↦
      (Real.sin (nearFieldAngle p alpha lam) - p * Real.pi / (2 * lam ^ alpha)) / B lam)
      atTop (𝓝 1))
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p alpha lam) =
          2 * Real.log (p * Real.pi / (2 * lam ^ alpha) + B lam * (1 + o lam)) := by
  obtain ⟨o, ho, hev⟩ := exists_tendsto_zero_mul_one_add hB ht
  refine ⟨o, ho, ?_⟩
  filter_upwards [eventuallyEq_nearField_singleIonSol hp ha0 hu, hev] with lam hu_eq hsin
  rw [hu_eq, hsin]

/-- Three-term inner logarithmic expansion for `1 / 3 < α < 1`:
`u lam (nearFieldPt p alpha lam) = 2 * log (p * π / (2 * lam ^ α) + π / lam * (1 + o lam))`
with `o lam → 0`. -/
theorem theorem_2_2_d1_inner_gt_third {p alpha : ℝ} (hp : 0 < p) (ha1 : 1 / 3 < alpha)
    (ha2 : alpha < 1) {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p alpha lam) =
          2 * Real.log (p * Real.pi / (2 * lam ^ alpha) + Real.pi / lam * (1 + o lam)) := by
  have ha0 : 0 < alpha := by linarith
  have hcub := tendsto_rpow_cub_mul_sin_sub_id ha0 (eventually_nearFieldAngle_mem_Ioo hp ha0)
    (tendsto_lam_rpow_mul_nearFieldAngle (p := p) ha2)
  have hinner : Tendsto (fun lam ↦
      (Real.sin (nearFieldAngle p alpha lam) - p * Real.pi / (2 * lam ^ alpha)) /
        (Real.pi / lam)) atTop (𝓝 1) := by
    have heq : (fun lam ↦
        (Real.sin (nearFieldAngle p alpha lam) - p * Real.pi / (2 * lam ^ alpha)) /
          (Real.pi / lam)) =ᶠ[atTop] fun lam ↦
        (lam ^ (1 - 3 * alpha) * (lam ^ (3 * alpha) *
          (Real.sin (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam)) +
          lam * (nearFieldAngle p alpha lam - p * Real.pi / (2 * lam ^ alpha))) / Real.pi := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have he : lam ^ (1 - 3 * alpha) * lam ^ (3 * alpha) = lam := by
        rw [← Real.rpow_add hlam, sub_add_cancel, Real.rpow_one]
      rw [← mul_assoc, he]; field_simp [hlam.ne', Real.pi_pos.ne']; ring
    have h1 := (tendsto_rpow_neg_sub_atTop (by linarith : (1 : ℝ) < 3 * alpha)).mul hcub
    rw [zero_mul] at h1
    have htot := (h1.add (tendsto_lam_mul_nearFieldAngle_sub_inner (p := p) ha0)).div_const Real.pi
    rw [zero_add, div_self Real.pi_pos.ne'] at htot
    exact htot.congr' heq.symm
  exact exists_log_inner_from_sin_ratio hp ha0
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ (div_pos Real.pi_pos h).ne') hinner hu

private lemma tendsto_lam_mul_sin_inner_eq_third {p : ℝ} (hp : 0 < p) :
    Tendsto (fun lam ↦ lam * (Real.sin (nearFieldAngle p (1 / 3) lam) -
        p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))))
      atTop (𝓝 ((48 * Real.pi - p ^ 3 * Real.pi ^ 3) / 48)) := by
  have ha0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hcub := tendsto_rpow_cub_mul_sin_sub_id ha0 (eventually_nearFieldAngle_mem_Ioo hp ha0)
    (tendsto_lam_rpow_mul_nearFieldAngle (p := p) (by norm_num))
  have heq : (fun lam ↦ lam * (Real.sin (nearFieldAngle p (1 / 3) lam) -
      p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)))) =ᶠ[atTop] fun lam ↦
      lam ^ (3 * (1 / 3 : ℝ)) *
        (Real.sin (nearFieldAngle p (1 / 3) lam) - nearFieldAngle p (1 / 3) lam) +
        lam * (nearFieldAngle p (1 / 3) lam - p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [show (3 * (1 / 3 : ℝ)) = 1 by norm_num, Real.rpow_one]; ring
  have hnum := hcub.add (tendsto_lam_mul_nearFieldAngle_sub_inner (p := p) ha0)
  rw [show -(p * Real.pi / 2) ^ 3 / 6 + Real.pi =
      (48 * Real.pi - p ^ 3 * Real.pi ^ 3) / 48 by ring] at hnum
  exact hnum.congr' heq.symm

/-- Three-term inner logarithmic expansion for `α = 1 / 3` with
`48 * π - p ^ 3 * π ^ 3 ≠ 0`:
`u lam (nearFieldPt p (1 / 3) lam) =`
`2 * log (p * π / (2 * lam ^ (1 / 3)) + (48 * π - p ^ 3 * π ^ 3) / (48 * lam) * (1 + o lam))`
with `o lam → 0`. -/
theorem theorem_2_2_d1_inner_eq_third {p : ℝ} (hp : 0 < p)
    (hnondeg : 48 * Real.pi - p ^ 3 * Real.pi ^ 3 ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p (1 / 3) lam) =
          2 * Real.log (p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)) +
            (48 * Real.pi - p ^ 3 * Real.pi ^ 3) / (48 * lam) * (1 + o lam)) := by
  have ha0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hinner : Tendsto (fun lam ↦
      (Real.sin (nearFieldAngle p (1 / 3) lam) - p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))) /
        ((48 * Real.pi - p ^ 3 * Real.pi ^ 3) / (48 * lam))) atTop (𝓝 1) := by
    have heq : (fun lam ↦
        (Real.sin (nearFieldAngle p (1 / 3) lam) - p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))) /
          ((48 * Real.pi - p ^ 3 * Real.pi ^ 3) / (48 * lam))) =ᶠ[atTop] fun lam ↦
        (lam * (Real.sin (nearFieldAngle p (1 / 3) lam) - p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)))) /
          ((48 * Real.pi - p ^ 3 * Real.pi ^ 3) / 48) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      field_simp [hlam.ne', hnondeg]
    have hdiv := (tendsto_lam_mul_sin_inner_eq_third hp).div_const
      ((48 * Real.pi - p ^ 3 * Real.pi ^ 3) / 48)
    rw [div_self (div_ne_zero hnondeg (by norm_num))] at hdiv
    exact hdiv.congr' heq.symm
  exact exists_log_inner_from_sin_ratio hp ha0
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ div_ne_zero hnondeg (by positivity)) hinner hu

/-- Unconditional additive inner logarithmic expansion for `α = 1 / 3` and all `p > 0`: there
exists `o lam` with `lam * o lam → 0` such that
`u lam (nearFieldPt p (1 / 3) lam) =`
`2 * log (p * π / (2 * lam ^ (1 / 3)) + (48 * π - p ^ 3 * π ^ 3) / (48 * lam) + o lam)`. -/
theorem theorem_2_2_d1_inner_eq_third_additive {p : ℝ} (hp : 0 < p) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto (fun lam ↦ lam * o lam) atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p (1 / 3) lam) =
          2 * Real.log (p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)) +
            (48 * Real.pi - p ^ 3 * Real.pi ^ 3) / (48 * lam) + o lam) := by
  have ha0 : (0 : ℝ) < 1 / 3 := by norm_num
  refine ⟨fun lam ↦ Real.sin (nearFieldAngle p (1 / 3) lam) -
      (p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)) +
        (48 * Real.pi - p ^ 3 * Real.pi ^ 3) / (48 * lam)), ?_, ?_⟩
  · have hlim := (tendsto_lam_mul_sin_inner_eq_third hp).sub_const
      ((48 * Real.pi - p ^ 3 * Real.pi ^ 3) / 48)
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    field_simp [hlam.ne']; ring
  · filter_upwards [eventuallyEq_nearField_singleIonSol hp ha0 hu] with lam hu_eq
    rw [hu_eq]; ring_nf

private lemma tendsto_rpow_four_thirds_mul_sin_inner_crit {p : ℝ} (hp : 0 < p)
    (hcrit : 48 * Real.pi - p ^ 3 * Real.pi ^ 3 = 0) :
    Tendsto (fun lam ↦ lam ^ (4 / 3 : ℝ) *
        (Real.sin (nearFieldAngle p (1 / 3) lam) - p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))))
      atTop (𝓝 (-p * Real.pi)) := by
  have ha0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp ha0
  have h1 : Tendsto (fun lam ↦ lam ^ (4 / 3 : ℝ) * (Real.sin (nearFieldAngle p (1 / 3) lam) -
      (nearFieldAngle p (1 / 3) lam - nearFieldAngle p (1 / 3) lam ^ 3 / 6))) atTop (𝓝 0) := by
    have hup : Tendsto (fun lam ↦ lam ^ (-1 / 3 : ℝ) *
        (lam ^ (1 / 3 : ℝ) * nearFieldAngle p (1 / 3) lam) ^ 5 / 120) atTop (𝓝 0) := by
      have hψ := tendsto_lam_rpow_mul_nearFieldAngle (p := p) (alpha := 1 / 3) (by norm_num)
      have h0 := ((tendsto_rpow_neg_atTop ha0).mul (hψ.pow 5)).div_const 120
      simpa [neg_div] using h0
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hψ_half] with lam hlam hψ
      exact mul_nonneg (Real.rpow_pos_of_pos hlam _).le
        (sub_nonneg.mpr (Real.sin_ge_sub_cube hψ.1.le))
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hψ_half] with lam hlam hψ
      have hle : lam ^ (4 / 3 : ℝ) * (Real.sin (nearFieldAngle p (1 / 3) lam) -
          (nearFieldAngle p (1 / 3) lam - nearFieldAngle p (1 / 3) lam ^ 3 / 6)) ≤
          lam ^ (4 / 3 : ℝ) * (nearFieldAngle p (1 / 3) lam ^ 5 / 120) :=
        mul_le_mul_of_nonneg_left (sin_sub_id_add_cube_le hψ.1.le)
          (Real.rpow_pos_of_pos hlam _).le
      refine hle.trans_eq ?_
      have hpow5 : (lam ^ (1 / 3 : ℝ) * nearFieldAngle p (1 / 3) lam) ^ 5 =
          lam ^ (5 / 3 : ℝ) * nearFieldAngle p (1 / 3) lam ^ 5 := by
        rw [mul_pow, ← Real.rpow_natCast (lam ^ (1 / 3 : ℝ)) 5, ← Real.rpow_mul hlam.le]
        norm_num
      rw [hpow5, mul_div_assoc', ← mul_assoc, ← Real.rpow_add hlam]
      norm_num [mul_div_assoc]
  have h2 : Tendsto (fun lam ↦ lam ^ (4 / 3 : ℝ) * (singleIonDelta lam - Real.pi / lam))
      atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp singleIonDelta_sub_one_isBigO
    have h2_lim : Tendsto (fun lam : ℝ ↦ max C 0 * lam ^ (-2 / 3 : ℝ)) atTop (𝓝 0) := by
      simpa [neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (max C 0)
    refine squeeze_zero_norm' ?_ h2_lim
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hle
    have hle' : |singleIonDelta lam - Real.pi / lam| ≤ max C 0 * (1 / lam ^ 2) :=
      hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam _)]
    calc lam ^ (4 / 3 : ℝ) * |singleIonDelta lam - Real.pi / lam|
          ≤ lam ^ (4 / 3 : ℝ) * (max C 0 * (1 / lam ^ 2)) :=
          mul_le_mul_of_nonneg_left hle' (Real.rpow_pos_of_pos hlam _).le
      _ = max C 0 * lam ^ (-2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast lam 2, one_div, ← Real.rpow_neg hlam.le]
          rw [mul_left_comm, ← Real.rpow_add hlam]
          norm_num
  have h3 : Tendsto (fun lam ↦ lam ^ (4 / 3 : ℝ) *
      (-(p * singleIonDelta lam / lam ^ (1 / 3 : ℝ)))) atTop (𝓝 (-p * Real.pi)) := by
    have heq : (fun lam ↦ lam ^ (4 / 3 : ℝ) *
        (-(p * singleIonDelta lam / lam ^ (1 / 3 : ℝ)))) =ᶠ[atTop] fun lam ↦
        -p * (lam * singleIonDelta lam) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hdiv : lam ^ (4 / 3 : ℝ) / lam ^ (1 / 3 : ℝ) = lam := by
        rw [← Real.rpow_sub hlam]; norm_num
      rw [show lam ^ (4 / 3 : ℝ) * -(p * singleIonDelta lam / lam ^ (1 / 3 : ℝ)) =
        -p * ((lam ^ (4 / 3 : ℝ) / lam ^ (1 / 3 : ℝ)) * singleIonDelta lam) by ring, hdiv]
    simpa using (tendsto_lam_mul_singleIonDelta.const_mul (-p)).congr' heq.symm
  have h4 : Tendsto (fun lam ↦ lam ^ (4 / 3 : ℝ) *
      (-((nearFieldAngle p (1 / 3) lam ^ 3 -
        (p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))) ^ 3) / 6))) atTop (𝓝 0) := by
    have hψ := tendsto_lam_rpow_mul_nearFieldAngle (p := p) (alpha := 1 / 3) (by norm_num)
    have hsub := tendsto_lam_mul_nearFieldAngle_sub_inner (p := p) ha0
    have hprod := (((tendsto_rpow_neg_atTop ha0).mul hsub).mul
      (((hψ.pow 2).add (hψ.mul_const (p * Real.pi / 2))).add_const
        ((p * Real.pi / 2) ^ 2))).neg.div_const 6
    simp only [zero_mul, neg_zero, zero_div] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hexp : lam ^ (-1 / 3 : ℝ) * lam * (lam ^ (1 / 3 : ℝ)) ^ 2 = lam ^ (4 / 3 : ℝ) := by
      calc lam ^ (-1 / 3 : ℝ) * lam * (lam ^ (1 / 3 : ℝ)) ^ 2
            = lam ^ (-1 / 3 : ℝ) * lam ^ (1 : ℝ) * lam ^ ((1 / 3 : ℝ) * (2 : ℕ)) := by
              rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
        _ = lam ^ (4 / 3 : ℝ) := by
              rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; norm_num
    have hq : lam ^ (1 / 3 : ℝ) * (p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))) = p * Real.pi / 2 := by
      field_simp [(Real.rpow_pos_of_pos hlam (1 / 3 : ℝ)).ne']
    rw [show lam ^ (-(1 / 3 : ℝ)) = lam ^ (-1 / 3 : ℝ) by norm_num, ← hq, ← hexp]
    ring
  have hsum := ((h1.add h2).add h3).add h4
  rw [zero_add, zero_add, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hlam3 : (lam ^ (1 / 3 : ℝ)) ^ 3 = lam := by
    rw [← Real.rpow_natCast (lam ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hlam.le]
    norm_num
  have hcrit' : p ^ 3 * Real.pi ^ 3 = 48 * Real.pi := by linarith
  have hcube : (p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))) ^ 3 / 6 = Real.pi / lam := by
    rw [div_pow, mul_pow, mul_pow, hlam3, hcrit']
    field_simp [hlam.ne']; norm_num
  have hψ_diff : nearFieldAngle p (1 / 3) lam - p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)) =
      singleIonDelta lam - p * singleIonDelta lam / lam ^ (1 / 3 : ℝ) := by
    rw [nearFieldAngle_def, singleIonDelta_def]; ring
  have hid : Real.sin (nearFieldAngle p (1 / 3) lam) - p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)) =
      (Real.sin (nearFieldAngle p (1 / 3) lam) -
        (nearFieldAngle p (1 / 3) lam - nearFieldAngle p (1 / 3) lam ^ 3 / 6)) +
        (singleIonDelta lam - Real.pi / lam) +
        (-(p * singleIonDelta lam / lam ^ (1 / 3 : ℝ))) +
        (-((nearFieldAngle p (1 / 3) lam ^ 3 -
          (p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))) ^ 3) / 6)) := by
    linarith [hcube, hψ_diff]
  rw [hid]; ring

/-- Sharp `λ ^ (4 / 3)` inner exponential residual limit at the canceling critical parameter
`48 * π - p ^ 3 * π ^ 3 = 0` (`p > 0`, `α = 1 / 3`):
`lam ^ (4 / 3) * (exp (u lam (nearFieldPt p (1 / 3) lam) / 2) - p * π / (2 * lam ^ (1 / 3)))`
converges to `-p * π` as `λ → ∞`. -/
theorem theorem_2_2_d1_inner_eq_third_critical_limit {p : ℝ} (hp : 0 < p)
    (hcrit : 48 * Real.pi - p ^ 3 * Real.pi ^ 3 = 0) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ lam ^ (4 / 3 : ℝ) *
      (Real.exp (u lam (nearFieldPt p (1 / 3) lam) / 2) -
        p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)))) atTop (𝓝 (-p * Real.pi)) := by
  have ha0 : (0 : ℝ) < 1 / 3 := by norm_num
  refine (tendsto_rpow_four_thirds_mul_sin_inner_crit hp hcrit).congr' ?_
  filter_upwards [eventuallyEq_nearField_singleIonSol hp ha0 hu,
    eventually_nearFieldAngle_mem_Ioo hp ha0] with lam hu_eq hψ
  have hs_pos : 0 < Real.sin (nearFieldAngle p (1 / 3) lam) :=
    Real.sin_pos_of_pos_of_lt_pi hψ.1 (hψ.2.trans (by linarith [Real.pi_gt_three]))
  rw [hu_eq, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hs_pos]

/-- Sharp inner logarithmic expansion at the canceling critical parameter
`48 * π - p ^ 3 * π ^ 3 = 0` (`p > 0`, `α = 1 / 3`): there exists `o lam → 0` such that
`u lam (nearFieldPt p (1 / 3) lam) =`
`2 * log (p * π / (2 * lam ^ (1 / 3)) - p * π / lam ^ (4 / 3) * (1 + o lam))`. -/
theorem theorem_2_2_d1_inner_eq_third_critical {p : ℝ} (hp : 0 < p)
    (hcrit : 48 * Real.pi - p ^ 3 * Real.pi ^ 3 = 0) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p (1 / 3) lam) =
          2 * Real.log (p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)) -
            p * Real.pi / lam ^ (4 / 3 : ℝ) * (1 + o lam)) := by
  have ha0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hpi_ne : -p * Real.pi ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hp.ne') Real.pi_pos.ne'
  have hdiv : Tendsto (fun lam ↦
      (Real.sin (nearFieldAngle p (1 / 3) lam) - p * Real.pi / (2 * lam ^ (1 / 3 : ℝ))) /
        (-(p * Real.pi / lam ^ (4 / 3 : ℝ)))) atTop (𝓝 1) := by
    have h := (tendsto_rpow_four_thirds_mul_sin_inner_crit hp hcrit).div_const (-p * Real.pi)
    rw [div_self hpi_ne] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    field_simp [(Real.rpow_pos_of_pos hlam (4 / 3 : ℝ)).ne', hp.ne', Real.pi_pos.ne']
  obtain ⟨o, ho, hev⟩ := exists_log_inner_from_sin_ratio hp ha0
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦
      neg_ne_zero.mpr (div_pos (mul_pos hp Real.pi_pos) (Real.rpow_pos_of_pos h _)).ne') hdiv hu
  exact ⟨o, ho, hev.mono fun _ h ↦ by rw [h]; ring_nf⟩

/-- Compiling counterexample on `singleIonSol` showing that the multiplicative `λ⁻¹` inner formula
at `α = 1 / 3` fails at the critical parameter `p = (48 / π ^ 2) ^ (1 / 3) > 0`, where
`48 * π - p ^ 3 * π ^ 3 = 0`. -/
theorem theorem_2_2_d1_inner_eq_third_counterexample :
    let p : ℝ := (48 / Real.pi ^ 2) ^ (1 / 3 : ℝ)
    0 < p ∧ 48 * Real.pi - p ^ 3 * Real.pi ^ 3 = 0 ∧
      ¬ ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
        ∀ᶠ lam in atTop,
          singleIonSol lam (nearFieldPt p (1 / 3) lam) =
            2 * Real.log (p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)) +
              (48 * Real.pi - p ^ 3 * Real.pi ^ 3) / (48 * lam) * (1 + o lam)) := by
  intro p
  have hp : 0 < p := Real.rpow_pos_of_pos (by positivity) _
  have hp3 : p ^ 3 = 48 / Real.pi ^ 2 := by
    dsimp only [p]
    rw [← Real.rpow_natCast ((48 / Real.pi ^ 2) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hcrit : 48 * Real.pi - p ^ 3 * Real.pi ^ 3 = 0 := by
    rw [hp3]; field_simp [Real.pi_pos.ne']; ring
  refine ⟨hp, hcrit, ?_⟩
  rintro ⟨_, _, hev⟩
  have hlim := theorem_2_2_d1_inner_eq_third_critical_limit hp hcrit (u := singleIonSol)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
  have h0' : (fun lam ↦ lam ^ (4 / 3 : ℝ) *
      (Real.exp (singleIonSol lam (nearFieldPt p (1 / 3) lam) / 2) -
        p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)))) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lam h hlam
    have hs_pos : 0 < p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)) := by positivity
    rw [h, hcrit, zero_div, zero_mul, add_zero, mul_div_cancel_left₀ _ two_ne_zero,
      Real.exp_log hs_pos, sub_self, mul_zero]
  have h0 : Tendsto (fun lam ↦ lam ^ (4 / 3 : ℝ) *
      (Real.exp (singleIonSol lam (nearFieldPt p (1 / 3) lam) / 2) -
        p * Real.pi / (2 * lam ^ (1 / 3 : ℝ)))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' h0'.symm
  have heq : -p * Real.pi = 0 := tendsto_nhds_unique hlim h0
  linarith [mul_pos hp Real.pi_pos]

/-- Three-term inner logarithmic expansion for `0 < α < 1 / 3`:
`u lam (nearFieldPt p alpha lam) =`
`2 * log (p * π / (2 * lam ^ α) - p ^ 3 * π ^ 3 / (48 * lam ^ (3 * α)) * (1 + o lam))`
with `o lam → 0`. -/
theorem theorem_2_2_d1_inner_lt_third {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    (ha3 : alpha < 1 / 3) {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p alpha lam) =
          2 * Real.log (p * Real.pi / (2 * lam ^ alpha) -
            p ^ 3 * Real.pi ^ 3 / (48 * lam ^ (3 * alpha)) * (1 + o lam)) := by
  have ha1 : alpha < 1 := by linarith
  have hc_pos : 0 < p ^ 3 * Real.pi ^ 3 / 48 := by positivity
  have hcub := tendsto_rpow_cub_mul_sin_sub_id ha0 (eventually_nearFieldAngle_mem_Ioo hp ha0)
    (tendsto_lam_rpow_mul_nearFieldAngle (p := p) ha1)
  have hinner : Tendsto (fun lam ↦
      (Real.sin (nearFieldAngle p alpha lam) - p * Real.pi / (2 * lam ^ alpha)) /
        (-(p ^ 3 * Real.pi ^ 3 / (48 * lam ^ (3 * alpha))))) atTop (𝓝 1) := by
    have heq : (fun lam ↦
        (Real.sin (nearFieldAngle p alpha lam) - p * Real.pi / (2 * lam ^ alpha)) /
          (-(p ^ 3 * Real.pi ^ 3 / (48 * lam ^ (3 * alpha))))) =ᶠ[atTop] fun lam ↦
        (lam ^ (3 * alpha) *
          (Real.sin (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) +
          lam ^ (3 * alpha - 1) *
            (lam * (nearFieldAngle p alpha lam - p * Real.pi / (2 * lam ^ alpha)))) /
          (-(p ^ 3 * Real.pi ^ 3 / 48)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have he : lam ^ (3 * alpha - 1) * lam = lam ^ (3 * alpha) := by
        rw [Real.rpow_sub_one hlam.ne']; field_simp [hlam.ne']
      rw [← mul_assoc, he]
      field_simp [(Real.rpow_pos_of_pos hlam (3 * alpha)).ne', hc_pos.ne']; ring
    have h2 := (tendsto_rpow_neg_sub_atTop (by linarith : 3 * alpha < 1)).mul
      (tendsto_lam_mul_nearFieldAngle_sub_inner (p := p) ha0)
    rw [zero_mul] at h2
    have hnum := hcub.add h2
    rw [add_zero] at hnum
    have hdiv := hnum.div_const (-(p ^ 3 * Real.pi ^ 3 / 48))
    rw [show (-(p * Real.pi / 2) ^ 3 / 6) / (-(p ^ 3 * Real.pi ^ 3 / 48)) = 1 by
      field_simp [hc_pos.ne']; ring] at hdiv
    exact hdiv.congr' heq.symm
  obtain ⟨o, ho, hev⟩ := exists_log_inner_from_sin_ratio hp ha0
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦
      neg_ne_zero.mpr (div_pos (by positivity) (by positivity)).ne') hinner hu
  refine ⟨o, ho, hev.mono fun lam h ↦ ?_⟩
  rw [h]; ring_nf

/-- Multiplicative sub-critical near-field derivative expansion for all `0 < α < 1` and `p > 0`:
there exists `o lam → 0` such that
`deriv (u lam) (nearFieldPt p alpha lam) = -(2 / p) * lam ^ α * (1 + o lam)`. -/
theorem theorem_2_2_d2_rel {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        deriv (u lam) (nearFieldPt p alpha lam) = -(2 / p) * lam ^ alpha * (1 + o lam) := by
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp ha0
  have hlim : Tendsto
      (fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam) / (-(2 / p) * lam ^ alpha))
      atTop (𝓝 1) := by
    have heq : (fun lam ↦
        deriv (u lam) (nearFieldPt p alpha lam) / (-(2 / p) * lam ^ alpha)) =ᶠ[atTop]
        fun lam ↦
          (p / 2) * ((Real.pi - 2 * singleIonDelta lam) /
            (lam ^ alpha * nearFieldAngle p alpha lam)) -
            (p / 2) * lam ^ (-alpha) * ((Real.pi - 2 * singleIonDelta lam) *
              (Real.tan (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) /
              (nearFieldAngle p alpha lam * Real.tan (nearFieldAngle p alpha lam))) := by
      filter_upwards [eventuallyEq_deriv_nearField_singleIonSol hp ha0 hu, hψ_half,
        eventually_gt_atTop (0 : ℝ)] with lam hd hψm hlam
      rw [hd, deriv_nearField_decomp hψm, Real.rpow_neg hlam.le]
      field_simp [hψm.1.ne', (Real.rpow_pos_of_pos hlam alpha).ne', hp.ne']; ring
    have hnum : Tendsto (fun lam ↦ Real.pi - 2 * singleIonDelta lam) atTop (𝓝 Real.pi) := by
      simpa using (tendsto_const_nhds (x := Real.pi)).sub (tendsto_singleIonDelta_atTop.const_mul 2)
    have h1 : Tendsto (fun lam ↦ (p / 2) * ((Real.pi - 2 * singleIonDelta lam) /
        (lam ^ alpha * nearFieldAngle p alpha lam))) atTop (𝓝 1) := by
      have hfrac := (hnum.div (tendsto_lam_rpow_mul_nearFieldAngle (p := p) ha1)
        (by positivity)).const_mul (p / 2)
      rw [show p / 2 * (Real.pi / (p * Real.pi / 2)) = 1 by
        field_simp [hp.ne', Real.pi_pos.ne']] at hfrac
      exact hfrac
    have h2 : Tendsto (fun lam ↦ (p / 2) * lam ^ (-alpha) *
        ((Real.pi - 2 * singleIonDelta lam) *
          (Real.tan (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) /
          (nearFieldAngle p alpha lam * Real.tan (nearFieldAngle p alpha lam))))
        atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop ha0).const_mul (p / 2)).mul
        (tendsto_nearField_tan_error_zero hp ha0))
    simpa using (h1.sub h2).congr' heq.symm
  refine ⟨fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam) / (-(2 / p) * lam ^ alpha) - 1,
    by simpa using hlim.sub_const 1, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hne : -(2 / p) * lam ^ alpha ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (by positivity)) (Real.rpow_pos_of_pos hlam alpha).ne'
  have h1 : 1 + (deriv (u lam) (nearFieldPt p alpha lam) / (-(2 / p) * lam ^ alpha) - 1) =
      deriv (u lam) (nearFieldPt p alpha lam) / (-(2 / p) * lam ^ alpha) := by ring
  rw [h1, mul_div_cancel₀ _ hne]

private lemma deriv_nearField_add_scaled_eq {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    (fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam) + 2 / p * lam ^ alpha) =ᶠ[atTop] fun lam ↦
      lam ^ (2 * alpha - 1) *
        ((2 / p * (lam * singleIonDelta lam)) / (lam ^ alpha * nearFieldAngle p alpha lam)) +
        (Real.pi - 2 * singleIonDelta lam) *
          (Real.tan (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) /
          (nearFieldAngle p alpha lam * Real.tan (nearFieldAngle p alpha lam)) := by
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp ha0
  filter_upwards [eventuallyEq_deriv_nearField_singleIonSol hp ha0 hu, hψ_half,
    eventually_gt_atTop (0 : ℝ)] with lam hd hψm hlam
  rw [hd, deriv_nearField_decomp hψm]
  have hpne : lam ^ alpha ≠ 0 := (Real.rpow_pos_of_pos hlam alpha).ne'
  have hpow21 : lam ^ (2 * alpha - 1) = (lam ^ alpha) ^ 2 / lam := by
    rw [Real.rpow_sub hlam, Real.rpow_one, ← Real.rpow_natCast (lam ^ alpha) 2,
      ← Real.rpow_mul hlam.le]; ring_nf
  have hθ_eq : singleIonTheta lam = Real.pi / 2 - singleIonDelta lam := by
    rw [singleIonDelta_def]; ring
  have hnum_id : -(Real.pi - 2 * singleIonDelta lam) +
      2 / p * lam ^ alpha * nearFieldAngle p alpha lam =
      2 / p * (lam ^ alpha * singleIonDelta lam) := by
    rw [nearFieldAngle_def, mul_add, hθ_eq]
    field_simp [hp.ne', hpne]; ring
  have hmain : -(Real.pi - 2 * singleIonDelta lam) / nearFieldAngle p alpha lam +
      2 / p * lam ^ alpha = lam ^ (2 * alpha - 1) *
        ((2 / p * (lam * singleIonDelta lam)) / (lam ^ alpha * nearFieldAngle p alpha lam)) := by
    rw [hpow21]
    calc -(Real.pi - 2 * singleIonDelta lam) / nearFieldAngle p alpha lam + 2 / p * lam ^ alpha
          = (-(Real.pi - 2 * singleIonDelta lam) +
              2 / p * lam ^ alpha * nearFieldAngle p alpha lam) /
              nearFieldAngle p alpha lam := by field_simp [hψm.1.ne']
      _ = (2 / p * (lam ^ alpha * singleIonDelta lam)) / nearFieldAngle p alpha lam := by
            rw [hnum_id]
      _ = ((lam ^ alpha) ^ 2 / lam) *
            ((2 / p * (lam * singleIonDelta lam)) /
              (lam ^ alpha * nearFieldAngle p alpha lam)) := by
            field_simp [hψm.1.ne', hpne, hlam.ne']
  linarith

private lemma tendsto_nearField_delta_coeff {p alpha : ℝ} (hp : 0 < p) (ha1 : alpha < 1) :
    Tendsto (fun lam ↦
        (2 / p * (lam * singleIonDelta lam)) / (lam ^ alpha * nearFieldAngle p alpha lam))
      atTop (𝓝 (4 / p ^ 2)) := by
  have h1 := (tendsto_lam_mul_singleIonDelta.const_mul (2 / p)).div
    (tendsto_lam_rpow_mul_nearFieldAngle (p := p) ha1) (by positivity)
  rw [show (2 / p * Real.pi) / (p * Real.pi / 2) = 4 / p ^ 2 by
    field_simp [hp.ne', Real.pi_pos.ne']; ring] at h1
  exact h1

/-- Additive sub-critical near-field derivative limit for `0 < α < 1 / 2`:
`deriv (u lam) (nearFieldPt p alpha lam) + (2 / p) * lam ^ α → 0` as `λ → ∞`. -/
theorem theorem_2_2_d2_lt_half {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha) (ha2 : alpha < 1 / 2)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam) + 2 / p * lam ^ alpha)
      atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_neg_sub_atTop (by linarith : 2 * alpha < 1)).mul
    (tendsto_nearField_delta_coeff hp (by linarith))
  rw [zero_mul] at h1
  simpa using (h1.add (tendsto_nearField_tan_error_zero hp ha0)).congr'
    (deriv_nearField_add_scaled_eq hp ha0 hu).symm

/-- Borderline near-field derivative remainder limit at `α = 1 / 2`:
`deriv (u lam) (nearFieldPt p (1 / 2) lam) + (2 / p) * lam ^ (1 / 2) → 4 / p ^ 2` as `λ → ∞`. -/
theorem theorem_2_2_d2_eq_half {p : ℝ} (hp : 0 < p) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ deriv (u lam) (nearFieldPt p (1 / 2) lam) + 2 / p * lam ^ (1 / 2 : ℝ))
      atTop (𝓝 (4 / p ^ 2)) := by
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have heq : (fun lam ↦ lam ^ (2 * (1 / 2 : ℝ) - 1) * ((2 / p * (lam * singleIonDelta lam)) /
      (lam ^ (1 / 2 : ℝ) * nearFieldAngle p (1 / 2) lam))) =ᶠ[atTop] fun lam ↦
        (2 / p * (lam * singleIonDelta lam)) /
          (lam ^ (1 / 2 : ℝ) * nearFieldAngle p (1 / 2) lam) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
    rw [show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, Real.rpow_zero, one_mul]
  have h1 := (tendsto_nearField_delta_coeff hp (by norm_num)).congr' heq.symm
  simpa using (h1.add (tendsto_nearField_tan_error_zero hp ha0)).congr'
    (deriv_nearField_add_scaled_eq hp ha0 hu).symm

/-- Divergent near-field derivative remainder for `1 / 2 < α < 1`:
`deriv (u lam) (nearFieldPt p alpha lam) + (2 / p) * lam ^ α → +∞` as `λ → ∞`. -/
theorem theorem_2_2_d2_gt_half {p alpha : ℝ} (hp : 0 < p) (ha2 : 1 / 2 < alpha) (ha1 : alpha < 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam) + 2 / p * lam ^ alpha)
      atTop atTop := by
  have ha0 : 0 < alpha := by linarith
  have h1 := (tendsto_rpow_atTop (by linarith : 0 < 2 * alpha - 1)).atTop_mul_pos
    (by positivity) (tendsto_nearField_delta_coeff hp ha1)
  exact (h1.atTop_add (tendsto_nearField_tan_error_zero hp ha0)).congr'
    (deriv_nearField_add_scaled_eq hp ha0 hu).symm

/-- Compiling counterexample showing that the additive `+ o_λ` form in `(2.11)` fails for
`singleIonSol` at `α = 1 / 2` for every `p > 0`. -/
theorem eq_2_11_counterexample_half {p : ℝ} (hp : 0 < p) :
    ¬ ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        deriv (singleIonSol lam) (nearFieldPt p (1 / 2) lam) =
          -(2 / p) * lam ^ (1 / 2 : ℝ) + o lam := by
  rintro ⟨o, ho, hev⟩
  have hlim := theorem_2_2_d2_eq_half hp (u := singleIonSol)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
  have h0 : Tendsto (fun lam ↦ deriv (singleIonSol lam) (nearFieldPt p (1 / 2) lam) +
      2 / p * lam ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    ho.congr' (hev.mono fun lam h ↦ by dsimp only; rw [h]; ring)
  have h4 : (4 / p ^ 2 : ℝ) = 0 := tendsto_nhds_unique hlim h0
  have hpos : (0 : ℝ) < 4 / p ^ 2 := by positivity
  linarith

/-- Compiling counterexample showing that the additive `+ o_λ` form in `(2.11)` fails for
`singleIonSol` for every `1 / 2 < α < 1` and `p > 0`. -/
theorem eq_2_11_counterexample_gt_half {p alpha : ℝ} (hp : 0 < p) (ha2 : 1 / 2 < alpha)
    (ha1 : alpha < 1) :
    ¬ ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        deriv (singleIonSol lam) (nearFieldPt p alpha lam) =
          -(2 / p) * lam ^ alpha + o lam := by
  rintro ⟨o, ho, hev⟩
  have hdiv := theorem_2_2_d2_gt_half hp ha2 ha1 (u := singleIonSol)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
  have h0 : Tendsto (fun lam ↦ deriv (singleIonSol lam) (nearFieldPt p alpha lam) +
      2 / p * lam ^ alpha) atTop (𝓝 0) :=
    ho.congr' (hev.mono fun lam h ↦ by dsimp only; rw [h]; ring)
  exact not_tendsto_atTop_of_tendsto_nhds h0 hdiv

/-! ### Leading-order scaling `(1.17)` and potential-difference limits `(1.18)–(1.19)` -/

private noncomputable def nearFieldOrderConst (p alpha : ℝ) : ℝ :=
  if alpha < 1 then 2 * Real.log (p * Real.pi / 2)
  else if alpha = 1 then 2 * Real.log ((p + 2) * Real.pi / 2)
  else 2 * Real.log Real.pi

private lemma tendsto_nearField_sub_leading {p alpha : ℝ} (hp : 0 < p) (ha : 0 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ u lam (nearFieldPt p alpha lam) -
        min 2 (2 * alpha) * Real.log (1 / lam))
      atTop (𝓝 (nearFieldOrderConst p alpha)) := by
  have hinv_zero : Tendsto (fun lam : ℝ ↦ (4 : ℝ) / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rcases lt_trichotomy alpha 1 with ha1 | rfl | ha1
  · rw [min_eq_right (by linarith : 2 * alpha ≤ 2), show nearFieldOrderConst p alpha =
      2 * Real.log (p * Real.pi / 2) by simp [nearFieldOrderConst, ha1]]
    obtain ⟨o, ho, hev⟩ := theorem_2_2_d1 hp ha ha1 hu
    have hlim : Tendsto (fun lam ↦ 2 * Real.log (p * Real.pi / 2) + o lam)
        atTop (𝓝 (2 * Real.log (p * Real.pi / 2))) := by simpa using tendsto_const_nhds.add ho
    refine hlim.congr' ?_
    filter_upwards [hev] with lam h; rw [h]; ring
  · rw [show min (2 : ℝ) (2 * 1) = 2 by norm_num, show nearFieldOrderConst p 1 =
      2 * Real.log ((p + 2) * Real.pi / 2) by simp [nearFieldOrderConst]]
    obtain ⟨o, ho, hev⟩ := theorem_2_2_c1 hp hu
    have hrem : Tendsto (fun lam ↦ -(4 / lam * (1 + o lam))) atTop (𝓝 0) := by
      simpa using (hinv_zero.mul ((tendsto_const_nhds (x := (1 : ℝ))).add ho)).neg
    have hlim : Tendsto (fun lam ↦ 2 * Real.log ((p + 2) * Real.pi / 2) +
        -(4 / lam * (1 + o lam))) atTop (𝓝 (2 * Real.log ((p + 2) * Real.pi / 2))) := by
      simpa using tendsto_const_nhds.add hrem
    refine hlim.congr' ?_
    filter_upwards [hev] with lam h; rw [h]; ring
  · rw [min_eq_left (by linarith : 2 ≤ 2 * alpha), show nearFieldOrderConst p alpha =
      2 * Real.log Real.pi by simp [nearFieldOrderConst, not_lt.mpr ha1.le, ha1.ne']]
    rcases lt_trichotomy alpha 2 with ha2 | rfl | ha2
    · obtain ⟨o, ho, hev⟩ := theorem_2_2_b1_lt_two hp ha1 ha2 hu
      have h0 := tendsto_const_nhds (x := p).div_atTop
        (tendsto_rpow_atTop (by linarith : 0 < alpha - 1))
      have hrem : Tendsto (fun lam ↦ p / lam ^ (alpha - 1) * (1 + o lam)) atTop (𝓝 0) := by
        simpa using h0.mul ((tendsto_const_nhds (x := (1 : ℝ))).add ho)
      have hlim : Tendsto (fun lam ↦ 2 * Real.log Real.pi + p / lam ^ (alpha - 1) * (1 + o lam))
          atTop (𝓝 (2 * Real.log Real.pi)) := by simpa using tendsto_const_nhds.add hrem
      refine hlim.congr' ?_
      filter_upwards [hev] with lam h; rw [h]; ring
    · obtain ⟨o, ho, hev⟩ := theorem_2_2_b1_two_additive hp hu
      have ho0 : Tendsto o atTop (𝓝 0) := by
        have hinv : Tendsto (fun lam : ℝ ↦ 1 / lam) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using (hinv.mul ho).congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam; field_simp [hlam.ne'])
      have hrem : Tendsto (fun lam ↦ (p - 4) / lam + o lam) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := p - 4).div_atTop tendsto_id).add ho0
      have hlim : Tendsto (fun lam ↦ 2 * Real.log Real.pi + ((p - 4) / lam + o lam))
          atTop (𝓝 (2 * Real.log Real.pi)) := by simpa using tendsto_const_nhds.add hrem
      refine hlim.congr' ?_
      filter_upwards [hev] with lam h; rw [h]; ring
    · obtain ⟨o, ho, hev⟩ := theorem_2_2_a_val hp ha2 hu
      have hrem : Tendsto (fun lam ↦ -(4 / lam * (1 + o lam))) atTop (𝓝 0) := by
        simpa using (hinv_zero.mul ((tendsto_const_nhds (x := (1 : ℝ))).add ho)).neg
      have hlim : Tendsto (fun lam ↦ 2 * Real.log Real.pi + -(4 / lam * (1 + o lam)))
          atTop (𝓝 (2 * Real.log Real.pi)) := by simpa using tendsto_const_nhds.add hrem
      refine hlim.congr' ?_
      filter_upwards [hev] with lam h; rw [h]; ring

private lemma tendsto_boundary_sub_log {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ u lam 1 - (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)) atTop (𝓝 0) := by
  obtain ⟨o, ho, hev⟩ := theorem_2_2_boundary hu
  have h0 : Tendsto (fun lam ↦ -(4 / lam * (1 + o lam))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (4 : ℝ)).div_atTop tendsto_id).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add ho)).neg
  refine h0.congr' ?_
  filter_upwards [hev] with lam h; rw [h]; ring

/-- Leading-order near-field representation `(1.17)`: for `p > 0` and `α > 0`,
`u lam (nearFieldPt p alpha lam) = min 2 (2 * α) * log (1 / lam) + O_{p, α}(lam)` where
`O_{p, α}` is eventually bounded as `λ → ∞`. -/
theorem nearField_leading_order {p alpha : ℝ} (hp : 0 < p) (ha : 0 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ O : ℝ → ℝ,
      (∀ᶠ lam in atTop, u lam (nearFieldPt p alpha lam) =
        min 2 (2 * alpha) * Real.log (1 / lam) + O lam) ∧
      ∃ M : ℝ, ∀ᶠ lam in atTop, |O lam| ≤ M :=
  ⟨fun lam ↦ u lam (nearFieldPt p alpha lam) - min 2 (2 * alpha) * Real.log (1 / lam),
    Eventually.of_forall fun _ ↦ by ring, |nearFieldOrderConst p alpha| + 1,
    ((tendsto_nearField_sub_leading hp ha hu).abs).eventually (Iic_mem_nhds (by linarith))⟩

/-- Remark `(i)` (`(1.17)`): for `0 < α < 1` and `p > 0`,
`u lam (nearFieldPt p alpha lam) / log (1 / lam) → 2 * α` as `λ → ∞`. -/
theorem tendsto_nearField_div_log_inv {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    (ha1 : alpha < 1) {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ u lam (nearFieldPt p alpha lam) / Real.log (1 / lam))
      atTop (𝓝 (2 * alpha)) := by
  have hsub := tendsto_nearField_sub_leading hp ha0 hu
  rw [min_eq_right (by linarith : 2 * alpha ≤ 2)] at hsub
  have hlog_bot : Tendsto (fun lam : ℝ ↦ Real.log (1 / lam)) atTop atBot := by
    have hneg : (fun lam : ℝ ↦ Real.log (1 / lam)) = fun lam ↦ -Real.log lam := by
      ext lam; rw [one_div, Real.log_inv]
    rw [hneg]; exact tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop
  have htot := (tendsto_const_nhds (x := 2 * alpha)).add (hsub.div_atBot hlog_bot)
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
  have hlog_ne : Real.log (1 / lam) ≠ 0 := by
    rw [one_div, Real.log_inv]; exact neg_ne_zero.mpr (Real.log_pos hlam).ne'
  field_simp [hlog_ne]; ring

/-- Remark `(ii)` (`(1.17)`): for `0 < α₁ < α₂ < 1`,
`|u lam (1 - lam ^ (-α₁)) - u lam (1 - lam ^ (-α₂))| → +∞` as `λ → ∞`. -/
theorem tendsto_nearField_potential_diff_alpha {alpha₁ alpha₂ : ℝ} (ha0 : 0 < alpha₁)
    (ha12 : alpha₁ < alpha₂) (ha2 : alpha₂ < 1) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦
        |u lam (1 - lam ^ (-alpha₁)) - u lam (1 - lam ^ (-alpha₂))|)
      atTop atTop := by
  have h1 := tendsto_nearField_sub_leading (p := 1) one_pos ha0 hu
  have h2 := tendsto_nearField_sub_leading (p := 1) one_pos (ha0.trans ha12) hu
  rw [min_eq_right (by linarith : 2 * alpha₁ ≤ 2)] at h1
  rw [min_eq_right (by linarith : 2 * alpha₂ ≤ 2)] at h2
  have hlog := Real.tendsto_log_atTop.const_mul_atTop (by linarith : 0 < 2 * (alpha₂ - alpha₁))
  have heq : (fun lam ↦ u lam (1 - lam ^ (-alpha₁)) - u lam (1 - lam ^ (-alpha₂))) =ᶠ[atTop]
      fun lam ↦ 2 * (alpha₂ - alpha₁) * Real.log lam +
        ((u lam (nearFieldPt 1 alpha₁ lam) - 2 * alpha₁ * Real.log (1 / lam)) -
          (u lam (nearFieldPt 1 alpha₂ lam) - 2 * alpha₂ * Real.log (1 / lam))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simp only [nearFieldPt_def, Real.rpow_neg hlam.le, one_div]; rw [Real.log_inv]; ring
  exact tendsto_abs_atTop_atTop.comp ((hlog.atTop_add (h1.sub h2)).congr' heq.symm)

/-- Potential-difference limit `(1.18)` for `0 < α < 1`:
`|u lam (nearFieldPt p alpha lam) - u lam 1| → +∞` as `λ → ∞`. -/
theorem nearField_boundary_diff_lt_one {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    (ha1 : alpha < 1) {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ |u lam (nearFieldPt p alpha lam) - u lam 1|) atTop atTop := by
  have h1 := tendsto_nearField_sub_leading hp ha0 hu
  rw [min_eq_right (by linarith : 2 * alpha ≤ 2)] at h1
  have hlog := Real.tendsto_log_atTop.const_mul_atTop (by linarith : 0 < 2 * (1 - alpha))
  have heq : (fun lam ↦ u lam (nearFieldPt p alpha lam) - u lam 1) =ᶠ[atTop]
      fun lam ↦ 2 * (1 - alpha) * Real.log lam +
        ((u lam (nearFieldPt p alpha lam) - 2 * alpha * Real.log (1 / lam)) -
          (u lam 1 - (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)) -
            2 * Real.log Real.pi) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [one_div, Real.log_inv]; ring
  have hc := (h1.sub (tendsto_boundary_sub_log hu)).sub_const (2 * Real.log Real.pi)
  exact tendsto_abs_atTop_atTop.comp ((hlog.atTop_add hc).congr' heq.symm)

/-- Potential-difference limit `(1.18)` for `α = 1`:
`|u lam (nearFieldPt p 1 lam) - u lam 1| → 2 * log ((p + 2) / 2)` as `λ → ∞`. -/
theorem nearField_boundary_diff_eq_one {p : ℝ} (hp : 0 < p) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ |u lam (nearFieldPt p 1 lam) - u lam 1|)
      atTop (𝓝 (2 * Real.log ((p + 2) / 2))) := by
  have hc : Tendsto (fun lam ↦ u lam (nearFieldPt p 1 lam) - u lam 1)
      atTop (𝓝 (2 * Real.log ((p + 2) / 2))) := by
    have h1 := tendsto_nearField_sub_leading hp one_pos hu
    rw [show min (2 : ℝ) (2 * 1) = 2 by norm_num] at h1
    have hdiff := (h1.sub (tendsto_boundary_sub_log hu)).sub_const (2 * Real.log Real.pi)
    have hval : nearFieldOrderConst p 1 - 0 - 2 * Real.log Real.pi =
        2 * Real.log ((p + 2) / 2) := by
      simp only [nearFieldOrderConst, lt_self_iff_false, ↓reduceIte, sub_zero]
      rw [show (p + 2) * Real.pi / 2 = ((p + 2) / 2) * Real.pi by ring,
        Real.log_mul (by positivity) Real.pi_pos.ne']; ring
    rw [hval] at hdiff
    exact hdiff.congr (fun lam ↦ by ring)
  have hpos : 0 ≤ 2 * Real.log ((p + 2) / 2) := by
    have := Real.log_nonneg (by linarith : 1 ≤ (p + 2) / 2); linarith
  simpa [abs_of_nonneg hpos] using hc.abs

/-- Potential-difference limit `(1.18)` for `α > 1`:
`|u lam (nearFieldPt p alpha lam) - u lam 1| → 0` as `λ → ∞`. -/
theorem nearField_boundary_diff_gt_one {p alpha : ℝ} (hp : 0 < p) (ha : 1 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ |u lam (nearFieldPt p alpha lam) - u lam 1|) atTop (𝓝 0) := by
  have h1 := tendsto_nearField_sub_leading hp (by linarith) hu
  have hconst : nearFieldOrderConst p alpha = 2 * Real.log Real.pi := by
    simp [nearFieldOrderConst, not_lt.mpr ha.le, ha.ne']
  rw [min_eq_left (by linarith : 2 ≤ 2 * alpha), hconst] at h1
  have hdiff := ((h1.sub (tendsto_boundary_sub_log hu)).sub_const (2 * Real.log Real.pi)).abs
  rw [sub_zero, sub_self, abs_zero] at hdiff
  exact hdiff.congr (fun lam ↦ by ring_nf)

/-- Two-point near-field difference `(1.19)` for `0 < α < 1`:
`|u lam (nearFieldPt p₁ alpha lam) - u lam (nearFieldPt p₂ alpha lam)| → 2 * |log (p₁ / p₂)|`
as `λ → ∞`. -/
theorem nearField_two_pt_diff_lt_one {p₁ p₂ alpha : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (ha0 : 0 < alpha) (ha1 : alpha < 1) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ |u lam (nearFieldPt p₁ alpha lam) - u lam (nearFieldPt p₂ alpha lam)|)
      atTop (𝓝 (2 * |Real.log (p₁ / p₂)|)) := by
  have hdiff := ((tendsto_nearField_sub_leading hp₁ ha0 hu).sub
    (tendsto_nearField_sub_leading hp₂ ha0 hu)).abs
  have hval : |nearFieldOrderConst p₁ alpha - nearFieldOrderConst p₂ alpha| =
      2 * |Real.log (p₁ / p₂)| := by
    simp only [nearFieldOrderConst, ha1, ↓reduceIte]
    rw [show 2 * Real.log (p₁ * Real.pi / 2) - 2 * Real.log (p₂ * Real.pi / 2) =
        2 * Real.log (p₁ / p₂) by
      rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp [Real.pi_pos.ne'], abs_mul, abs_of_pos two_pos]
  rw [hval] at hdiff
  exact hdiff.congr (fun lam ↦ by ring_nf)

/-- Two-point near-field difference `(1.19)` for `α = 1`:
`|u lam (nearFieldPt p₁ 1 lam) - u lam (nearFieldPt p₂ 1 lam)| → 2 * |log ((p₁ + 2) / (p₂ + 2))|`
as `λ → ∞`. -/
theorem nearField_two_pt_diff_eq_one {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ |u lam (nearFieldPt p₁ 1 lam) - u lam (nearFieldPt p₂ 1 lam)|)
      atTop (𝓝 (2 * |Real.log ((p₁ + 2) / (p₂ + 2))|)) := by
  have hdiff := ((tendsto_nearField_sub_leading hp₁ one_pos hu).sub
    (tendsto_nearField_sub_leading hp₂ one_pos hu)).abs
  have hval : |nearFieldOrderConst p₁ 1 - nearFieldOrderConst p₂ 1| =
      2 * |Real.log ((p₁ + 2) / (p₂ + 2))| := by
    simp only [nearFieldOrderConst, lt_self_iff_false, ↓reduceIte]
    rw [show 2 * Real.log ((p₁ + 2) * Real.pi / 2) - 2 * Real.log ((p₂ + 2) * Real.pi / 2) =
        2 * Real.log ((p₁ + 2) / (p₂ + 2)) by
      rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp [Real.pi_pos.ne'], abs_mul, abs_of_pos two_pos]
  rw [hval] at hdiff
  exact hdiff.congr (fun lam ↦ by ring_nf)

/-- Ordering property `(1.19)` for `p₁ ≠ p₂` with `p₁, p₂ > 0`:
`2 * |log ((p₁ + 2) / (p₂ + 2))| ∈ (0, 2 * |log (p₁ / p₂)|)`. -/
theorem two_mul_abs_log_add_two_mem_Ioo {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hne : p₁ ≠ p₂) :
    2 * |Real.log ((p₁ + 2) / (p₂ + 2))| ∈ Ioo (0 : ℝ) (2 * |Real.log (p₁ / p₂)|) := by
  have hpos : 0 < 2 * |Real.log ((p₁ + 2) / (p₂ + 2))| := by
    have hr_ne : (p₁ + 2) / (p₂ + 2) ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq (by positivity)]; intro h; apply hne; linarith
    exact mul_pos two_pos (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one (by positivity) hr_ne))
  refine ⟨hpos, mul_lt_mul_of_pos_left ?_ two_pos⟩
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · have hr1 : (p₁ + 2) / (p₂ + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hr0 : p₁ / p₂ < (p₁ + 2) / (p₂ + 2) := by
      rw [div_lt_div_iff₀ hp₂ (by positivity)]; nlinarith
    have hlog1 := Real.log_neg (by positivity) hr1
    have hlog0 := Real.log_neg (by positivity) ((div_lt_one hp₂).mpr hlt)
    rw [abs_of_neg hlog1, abs_of_neg hlog0, neg_lt_neg_iff]
    exact Real.log_lt_log (by positivity) hr0
  · exact absurd rfl hne
  · have hr1 : 1 < (p₁ + 2) / (p₂ + 2) := (one_lt_div (by positivity)).mpr (by linarith)
    have hr0 : (p₁ + 2) / (p₂ + 2) < p₁ / p₂ := by
      rw [div_lt_div_iff₀ (by positivity) hp₂]; nlinarith
    have hlog1 := Real.log_pos hr1
    have hlog0 := Real.log_pos ((one_lt_div hp₂).mpr hgt)
    rw [abs_of_pos hlog1, abs_of_pos hlog0]
    exact Real.log_lt_log (by positivity) hr0

/-- Two-point near-field difference `(1.19)` for `α > 1`:
`|u lam (nearFieldPt p₁ alpha lam) - u lam (nearFieldPt p₂ alpha lam)| → 0` as `λ → ∞`. -/
theorem nearField_two_pt_diff_gt_one {p₁ p₂ alpha : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (ha : 1 < alpha) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ |u lam (nearFieldPt p₁ alpha lam) - u lam (nearFieldPt p₂ alpha lam)|)
      atTop (𝓝 0) := by
  have h1 := tendsto_nearField_sub_leading hp₁ (by linarith) hu
  have h2 := tendsto_nearField_sub_leading hp₂ (by linarith) hu
  have hc1 : nearFieldOrderConst p₁ alpha = 2 * Real.log Real.pi := by
    simp [nearFieldOrderConst, not_lt.mpr ha.le, ha.ne']
  have hc2 : nearFieldOrderConst p₂ alpha = 2 * Real.log Real.pi := by
    simp [nearFieldOrderConst, not_lt.mpr ha.le, ha.ne']
  rw [hc1] at h1
  rw [hc2] at h2
  have hdiff := (h1.sub h2).abs
  rw [sub_self, abs_zero] at hdiff
  exact hdiff.congr (fun lam ↦ by ring_nf)

end Papers.arxiv_2105_06626
