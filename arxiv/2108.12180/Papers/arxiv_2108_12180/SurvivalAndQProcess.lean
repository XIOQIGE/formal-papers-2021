module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Imomov, A. Meyliyev, "On application of
   slowly varying functions with remainder in the theory of Markov branching processes with mean
   one and infinite variance", arXiv:2108.12180, https://arxiv.org/abs/2108.12180, DOI:
   https://doi.org/10.37863/umzh.v73i8.684. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12180.PakesAndLemmaOne
public import Papers.arxiv_2108_12180.RemainderAndLemmas
public import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Survival Probability, Transition Probability $P_{11}(t)$, and Markov $Q$-Process Asymptotics

Formalizes Theorems 1, 2, and 3 (`\label{MyTh:1}`, equations
`(1.13)`–`(1.16)` and `(1.20)`–`(1.22)`), together with the Feller power-series Tauberian
asymptotic for the invariant measure of the Markov $Q$-process, from Imomov and Meyliyev
(`arXiv:2108.12180`, Section 1.3 `\label{MySubsec:1.3}` and Section 3).

## Main declarations

- `Papers.arxiv_2108_12180.HasRemainderRepresentation.mbpSurvivalProb_asymptotic_general`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.mbpSurvivalProb_asymptotic_of_delta_eq`,
  and `mbpSurvivalProb_asymptotic_of_tendsto_abs_drift`:
  Theorem 1 (`\label{MyTh:1}`, `(1.13)` and `(1.14)`).
- `Papers.arxiv_2108_12180.HasRemainderRepresentation.mbp_real_one_one_asymptotic_general`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.mbp_real_one_one_asymptotic_of_delta_eq`,
  and `mbp_real_one_one_asymptotic_of_tendsto_abs_drift`:
  Theorem 2 (`\label{MyTh:2}`, `(1.15)` and `(1.16)`).
- `Papers.arxiv_2108_12180.HasSlowlyVaryingPGF.invariantPGF_eq_one_sub_rpow_mul_invariantSV`,
  `Papers.arxiv_2108_12180.HasSlowlyVaryingPGF.invariantPGF_pos`,
  `Papers.arxiv_2108_12180.HasSlowlyVaryingPGF.tsum_mqpInvariantCoeff_mul_qProcess`,
  `Papers.arxiv_2108_12180.HasSlowlyVaryingPGF.invariantPGF_functional_eq`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.tendsto_mbpQProcessPGF_scaled`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.mbpQProcessPGF_asymptotic_of_delta_eq`:
  Theorem 3 (`\label{MyTh:3}`, `(1.20)`–`(1.22)`).
- `Papers.arxiv_2108_12180.HasSlowlyVaryingPGF.isEquivalent_sum_mqpInvariantCoeff`: Feller
  power-series Tauberian asymptotic for $\sum_{j=1}^n \pi_j$.

## Source correspondence

- `main.tex`: Section 1.3 and Section 3,
  Theorems 1–3 (`\label{MyTh:1}`, `(1.13)`–`(1.16)`,
  `(1.20)`–`(1.22)`), and the Feller Tauberian corollary following Theorem 3.

## Formalization notes

- For Theorems 1 and 2 (`(1.13)` and `(1.15)`), the exact numerator in the second-order correction
  under the Basic assumptions alone is $\mho(t) + a_0^{-1}$; when $|\mho(t)| \to \infty$ as
  $t \to \infty$ (in particular when $\delta = \Lambda$), $a_0^{-1}$ is absorbed into
  $o(\mho(t)/t)$ and the literal formulas `(1.13)` and `(1.15)` hold. See
  `Papers/arxiv_2108_12180/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2108_12180

/-! ### 1. Taylor/mean-value and logarithmic asymptotic helpers -/

section AsymptoticHelpers

private lemma rpow_one_add_sub_one_sub_mul_isBigO (p : ℝ) :
    (fun x : ℝ ↦ (1 + x) ^ p - 1 - p * x) =O[𝓝 (0 : ℝ)] fun x : ℝ ↦ x ^ 2 := by
  let C : ℝ := |p * (p - 1)| * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2))
  have hC0 : 0 ≤ C := by positivity
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  have hball : Metric.closedBall (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    Metric.closedBall_mem_nhds 0 (by norm_num)
  filter_upwards [hball] with x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]
  have hd1 : ∀ z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (fun w : ℝ ↦ (1 + w) ^ p) (p * (1 + z) ^ (p - 1)) z := by
    intro z hz
    have hz1 : 0 < 1 + z := by linarith [hz.1]
    have hadd : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id z).const_add (1 : ℝ)
    refine ((Real.hasDerivAt_rpow_const (Or.inl hz1.ne')).comp z hadd).congr_deriv ?_
    ring
  have hd2 : ∀ z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (fun w : ℝ ↦ p * (1 + w) ^ (p - 1))
        (p * (p - 1) * (1 + z) ^ (p - 2)) z := by
    intro z hz
    have hz1 : 0 < 1 + z := by linarith [hz.1]
    have hadd : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id z).const_add (1 : ℝ)
    refine (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hz1.ne')).comp z hadd).const_mul
      p).congr_deriv ?_
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp]
    ring
  have h_mvt1 : ∃ ξ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |ξ| ≤ |x| ∧ (1 + x) ^ p - 1 = p * (1 + ξ) ^ (p - 1) * x := by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hcont : ContinuousOn (fun w : ℝ ↦ (1 + w) ^ p) (Icc x 0) :=
        fun z hz ↦ (hd1 z ⟨(abs_le.mp hx).1.trans hz.1,
          hz.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt
      have hderiv : ∀ z ∈ Ioo x 0,
          HasDerivAt (fun w : ℝ ↦ (1 + w) ^ p) (p * (1 + z) ^ (p - 1)) z :=
        fun z hz ↦ hd1 z ⟨(abs_le.mp hx).1.trans hz.1.le, hz.2.le.trans (by norm_num)⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hderiv
      have hξ_mem : ξ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨(abs_le.mp hx).1.trans hξ.1.le, hξ.2.le.trans (by norm_num)⟩
      have hξ_abs : |ξ| ≤ |x| :=
        abs_le.mpr ⟨(neg_abs_le x).trans hξ.1.le, hξ.2.le.trans (abs_nonneg x)⟩
      have h0_val : (1 + (0 : ℝ)) ^ p = 1 := by simp
      rw [h0_val] at hslope
      have hne : 0 - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have h2 := (div_eq_iff hne).mp hslope.symm
      refine ⟨ξ, hξ_mem, hξ_abs, ?_⟩
      linarith
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, le_rfl, by simp⟩
    · have hcont : ContinuousOn (fun w : ℝ ↦ (1 + w) ^ p) (Icc 0 x) :=
        fun z hz ↦ (hd1 z ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hz.1,
          hz.2.trans (abs_le.mp hx).2⟩).continuousAt.continuousWithinAt
      have hderiv : ∀ z ∈ Ioo 0 x,
          HasDerivAt (fun w : ℝ ↦ (1 + w) ^ p) (p * (1 + z) ^ (p - 1)) z :=
        fun z hz ↦ hd1 z ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hz.1.le,
          hz.2.le.trans (abs_le.mp hx).2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hgt hcont hderiv
      have hξ_mem : ξ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hξ.1.le, hξ.2.le.trans (abs_le.mp hx).2⟩
      have hξ_abs : |ξ| ≤ |x| :=
        abs_le.mpr ⟨(neg_nonpos.mpr (abs_nonneg x)).trans hξ.1.le, hξ.2.le.trans (le_abs_self x)⟩
      have h0_val : (1 + (0 : ℝ)) ^ p = 1 := by simp
      rw [h0_val, sub_zero] at hslope
      exact ⟨ξ, hξ_mem, hξ_abs, (div_eq_iff hgt.ne').mp hslope.symm⟩
  obtain ⟨ξ, hξ_mem, hξ_abs, hdiff1⟩ := h_mvt1
  have h_mvt2 : ∃ η ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      p * (1 + ξ) ^ (p - 1) - p = p * (p - 1) * (1 + η) ^ (p - 2) * ξ := by
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · have hcont : ContinuousOn (fun w : ℝ ↦ p * (1 + w) ^ (p - 1)) (Icc ξ 0) :=
        fun z hz ↦ (hd2 z ⟨hξ_mem.1.trans hz.1,
          hz.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt
      have hderiv : ∀ z ∈ Ioo ξ 0,
          HasDerivAt (fun w : ℝ ↦ p * (1 + w) ^ (p - 1))
            (p * (p - 1) * (1 + z) ^ (p - 2)) z :=
        fun z hz ↦ hd2 z ⟨hξ_mem.1.trans hz.1.le, hz.2.le.trans (by norm_num)⟩
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hderiv
      have hη_mem : η ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨hξ_mem.1.trans hη.1.le, hη.2.le.trans (by norm_num)⟩
      have h0_val : p * (1 + (0 : ℝ)) ^ (p - 1) = p := by simp
      rw [h0_val] at hslope
      have hne : 0 - ξ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have h2 := (div_eq_iff hne).mp hslope.symm
      refine ⟨η, hη_mem, ?_⟩
      linarith
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
    · have hcont : ContinuousOn (fun w : ℝ ↦ p * (1 + w) ^ (p - 1)) (Icc 0 ξ) :=
        fun z hz ↦ (hd2 z ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hz.1,
          hz.2.trans hξ_mem.2⟩).continuousAt.continuousWithinAt
      have hderiv : ∀ z ∈ Ioo 0 ξ,
          HasDerivAt (fun w : ℝ ↦ p * (1 + w) ^ (p - 1))
            (p * (p - 1) * (1 + z) ^ (p - 2)) z :=
        fun z hz ↦ hd2 z ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hz.1.le,
          hz.2.le.trans hξ_mem.2⟩
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hgt hcont hderiv
      have hη_mem : η ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hη.1.le, hη.2.le.trans hξ_mem.2⟩
      have h0_val : p * (1 + (0 : ℝ)) ^ (p - 1) = p := by simp
      rw [h0_val, sub_zero] at hslope
      exact ⟨η, hη_mem, (div_eq_iff hgt.ne').mp hslope.symm⟩
  obtain ⟨η, hη_mem, hdiff2⟩ := h_mvt2
  have hη1_low : (1 / 2 : ℝ) ≤ 1 + η := by linarith [hη_mem.1]
  have hη1_high : 1 + η ≤ 3 / 2 := by linarith [hη_mem.2]
  have hpow_le : (1 + η) ^ (p - 2) ≤ max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2)) := by
    rcases le_total 0 (p - 2) with hp2 | hp2
    · exact (Real.rpow_le_rpow (by positivity) hη1_high hp2).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hη1_low hp2).trans (le_max_left _ _)
  have hident : (1 + x) ^ p - 1 - p * x = p * (p - 1) * (1 + η) ^ (p - 2) * ξ * x := by
    calc (1 + x) ^ p - 1 - p * x
        = ((1 + x) ^ p - 1) - p * x := rfl
      _ = (p * (1 + ξ) ^ (p - 1) - p) * x := by rw [hdiff1]; ring
      _ = p * (p - 1) * (1 + η) ^ (p - 2) * ξ * x := by rw [hdiff2]
  rw [hident, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
  calc |p * (p - 1)| * (1 + η) ^ (p - 2) * |ξ| * |x|
      ≤ (|p * (p - 1)| * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2))) * |x| * |x| := by
        gcongr
    _ = C * (|x| * |x|) := by dsimp only [C]; ring
    _ = C * x ^ 2 := by rw [← sq, sq_abs]

private lemma rpow_one_add_sub_one_isBigO (p : ℝ) :
    (fun x : ℝ ↦ (1 + x) ^ p - 1) =O[𝓝 (0 : ℝ)] id := by
  have h1 : (fun x : ℝ ↦ (1 + x) ^ p - 1) =
      fun x : ℝ ↦ ((1 + x) ^ p - 1 - p * x) + p * x := by
    ext x; ring
  rw [h1]
  have hsq : (fun x : ℝ ↦ x ^ 2) =O[𝓝 (0 : ℝ)] id := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_sq, one_mul, ← sq_abs, sq]
    simpa using mul_le_mul_of_nonneg_left hx (abs_nonneg x)
  exact ((rpow_one_add_sub_one_sub_mul_isBigO p).trans hsq).add
    ((isBigO_refl id (𝓝 (0 : ℝ))).const_mul_left p)

private lemma rpow_one_add_comp_isLittleO {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (p : ℝ) :
    (fun t : ℝ ↦ (1 + u t) ^ p - 1 - p * u t) =o[atTop] u := by
  have hcomp : (fun t : ℝ ↦ (1 + u t) ^ p - 1 - p * u t) =O[atTop] fun t : ℝ ↦ (u t) ^ 2 :=
    (rpow_one_add_sub_one_sub_mul_isBigO p).comp_tendsto hu
  have hsq : (fun t : ℝ ↦ (u t) ^ 2) =o[atTop] u := by
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [hu.eventually (Metric.closedBall_mem_nhds 0 hε)] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  exact hcomp.trans_isLittleO hsq

private lemma tendsto_log_linear_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.log (c * t + 1) / Real.log t) atTop (𝓝 1) := by
  have hlogt : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hterm : Tendsto (fun t : ℝ ↦ Real.log (c + 1 / t) / Real.log t) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ c + 1 / t) atTop (𝓝 (c + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at harg
    exact ((Real.continuousAt_log hc.ne').tendsto.comp harg).div_atTop hlogt
  have h1 : Tendsto (fun t : ℝ ↦ 1 + Real.log (c + 1 / t) / Real.log t) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hterm
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hmul : c * t + 1 = t * (c + 1 / t) := by field_simp [ht0.ne']
  rw [hmul, Real.log_mul ht0.ne' (by positivity), add_div, div_self hlog_ne]

private lemma isEquivalent_log_linear_log {c : ℝ} (hc : 0 < c) :
    (fun t : ℝ ↦ Real.log (c * t + 1)) ~[atTop] Real.log := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr (tendsto_log_linear_div_log hc)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
  exact (Real.log_pos ht1).ne'

private lemma isLittleO_div_id {f g : ℝ → ℝ} (h : f =o[atTop] g) :
    (fun t : ℝ ↦ f t / t) =o[atTop] fun t : ℝ ↦ g t / t := by
  refine (h.mul_isBigO (isBigO_refl (fun t : ℝ ↦ (1 : ℝ) / t) atTop)).congr' ?_ ?_
  · exact Eventually.of_forall fun t ↦ by ring
  · exact Eventually.of_forall fun t ↦ by ring

private lemma isBigO_div_id {f g : ℝ → ℝ} (h : f =O[atTop] g) :
    (fun t : ℝ ↦ f t / t) =O[atTop] fun t : ℝ ↦ g t / t := by
  refine (h.mul (isBigO_refl (fun t : ℝ ↦ (1 : ℝ) / t) atTop)).congr' ?_ ?_
  · exact Eventually.of_forall fun t ↦ by ring
  · exact Eventually.of_forall fun t ↦ by ring

end AsymptoticHelpers

/-! ### 2. Theorem 1: Asymptotics of the Survival Probability $q(t)$ -/

section TheoremOne

private lemma HasRemainderRepresentation.mbpSurvivalProb_ratio_eq_rpow
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ) {t : ℝ} (ht : 0 < t) :
    mbpSurvivalProb P t / (karamataNormFn P ν L t / (ν * t) ^ (1 / ν)) =
      (1 + (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t)) ^ (-(1 / ν)) := by
  have hν0 : 0 < ν := h.nu_pos
  have hqt_pos := hP.mbpSurvivalProb_pos ht.le
  have hLt_pos := h.L_pos _ (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))
  have hνt_pos : 0 < ν * t := mul_pos hν0 ht
  have hlam_pos : 0 < lambdaFn ν L (mbpSurvivalProb P t) :=
    h.lambdaFn_pos hqt_pos (hP.mbpSurvivalProb_le_one t)
  have h1 := h.one_div_lambdaFn_mbpSurvivalProb hP hcrit ht.le
  set u : ℝ := (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t)
  have hu_eq : 1 / lambdaFn ν L (mbpSurvivalProb P t) = (ν * t) * (1 + u) := by
    dsimp only [u]
    have hmul : (ν * t) * (1 + (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t)) =
        ν * t + (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) := by
      field_simp [hνt_pos.ne']
    rw [one_div (a 0)] at h1
    linarith
  have h1u_pos : 0 < 1 + u := by
    have hpos : 0 < (ν * t) * (1 + u) := hu_eq ▸ one_div_pos.mpr hlam_pos
    exact (mul_pos_iff_of_pos_left hνt_pos).mp hpos
  have hinv_prod : ((ν * t) * ((mbpSurvivalProb P t) ^ ν * L (1 / mbpSurvivalProb P t)))⁻¹ =
      1 + u := by
    rw [← lambdaFn_def, mul_inv, ← one_div (lambdaFn ν L (mbpSurvivalProb P t)), hu_eq,
      inv_mul_cancel_left₀ hνt_pos.ne']
  have hprod_eq : (ν * t) * (mbpSurvivalProb P t) ^ ν * L (1 / mbpSurvivalProb P t) =
      (1 + u)⁻¹ := by
    have h2 := congrArg Inv.inv hinv_prod
    rw [inv_inv] at h2
    linarith [mul_assoc (ν * t) ((mbpSurvivalProb P t) ^ ν) (L (1 / mbpSurvivalProb P t))]
  have hrpow := congrArg (fun z : ℝ ↦ z ^ (1 / ν)) hprod_eq
  rw [Real.mul_rpow (mul_nonneg hνt_pos.le (Real.rpow_nonneg hqt_pos.le ν)) hLt_pos.le,
    Real.mul_rpow hνt_pos.le (Real.rpow_nonneg hqt_pos.le ν),
    ← Real.rpow_mul hqt_pos.le, mul_one_div_cancel hν0.ne', Real.rpow_one,
    Real.inv_rpow h1u_pos.le, ← Real.rpow_neg h1u_pos.le] at hrpow
  rw [karamataNormFn_def, Real.rpow_neg hLt_pos.le]
  have hL_rpow_ne : (L (1 / mbpSurvivalProb P t)) ^ (1 / ν) ≠ 0 :=
    (Real.rpow_pos_of_pos hLt_pos (1 / ν)).ne'
  have hνt_rpow_ne : (ν * t) ^ (1 / ν) ≠ 0 :=
    (Real.rpow_pos_of_pos hνt_pos (1 / ν)).ne'
  calc mbpSurvivalProb P t / (((L (1 / mbpSurvivalProb P t)) ^ (1 / ν))⁻¹ / (ν * t) ^ (1 / ν))
      = (ν * t) ^ (1 / ν) * mbpSurvivalProb P t * (L (1 / mbpSurvivalProb P t)) ^ (1 / ν) := by
        field_simp [hL_rpow_ne, hνt_rpow_ne]
    _ = (1 + u) ^ (-(1 / ν)) := hrpow

/-- Theorem 1, general form (`\label{MyTh:1}`, `(1.13)`): under the Basic assumptions $[f_\nu]$
and $[\Lambda_\delta]$,
$$q(t) = \frac{\mathcal{N}(t)}{(\nu t)^{1/\nu}}
  \left(1 - \frac{\mho(t) + a_0^{-1}}{\nu^2 t} +
    o\!\left(\frac{\mho(t) + a_0^{-1}}{t}\right)\right)$$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.mbpSurvivalProb_asymptotic_general
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ) :
    (fun t : ℝ ↦
      mbpSurvivalProb P t / (karamataNormFn P ν L t / (ν * t) ^ (1 / ν)) - 1 +
        (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν ^ 2 * t)) =o[atTop]
      fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t := by
  have hν0 : 0 < ν := h.nu_pos
  let u : ℝ → ℝ := fun t ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t)
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦
        (1 / ν) * (secondOrderSurvivalDrift P δ t / t + (a 0)⁻¹ / t))
        atTop (𝓝 ((1 / ν) * (0 + 0))) :=
      tendsto_const_nhds.mul ((h.tendsto_secondOrderSurvivalDrift_div hP hcrit).add
        (tendsto_const_nhds.div_atTop tendsto_id))
    rw [add_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [u]
    field_simp [hν0.ne', ht.ne']
  have h_little : (fun t : ℝ ↦ (1 + u t) ^ (-(1 / ν)) - 1 - (-(1 / ν)) * u t) =o[atTop] u :=
    rpow_one_add_comp_isLittleO hu0 (-(1 / ν))
  have h_scale : u =O[atTop] fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t := by
    refine (isBigO_refl (fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t)
      atTop).const_mul_left (1 / ν) |>.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [u]
    field_simp [hν0.ne', ht.ne']
  refine (h_little.trans_isBigO h_scale).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [h.mbpSurvivalProb_ratio_eq_rpow hP hcrit ht]
  dsimp only [u]
  field_simp [hν0.ne', ht.ne']
  ring

/-- Theorem 1, literal form `(1.13)`: when $|\mho(t)| \to \infty$ as
$t \to \infty$,
$$q(t) = \frac{\mathcal{N}(t)}{(\nu t)^{1/\nu}}
  \left(1 - \frac{\mho(t)}{\nu^2 t} + o\!\left(\frac{\mho(t)}{t}\right)\right)$$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.mbpSurvivalProb_asymptotic_of_tendsto_abs_drift
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hdrift : Tendsto (fun t : ℝ ↦ |secondOrderSurvivalDrift P δ t|) atTop atTop) :
    (fun t : ℝ ↦
      mbpSurvivalProb P t / (karamataNormFn P ν L t / (ν * t) ^ (1 / ν)) - 1 +
        secondOrderSurvivalDrift P δ t / (ν ^ 2 * t)) =o[atTop]
      fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  have h_const_little : (fun t : ℝ ↦ (a 0)⁻¹ / t) =o[atTop]
      fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t := by
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hdrift.eventually_ge_atTop ((a 0)⁻¹ / ε)] with t ht hge
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos ht,
      abs_of_pos (inv_pos.mpr ha0)]
    have hmul : (a 0)⁻¹ ≤ ε * |secondOrderSurvivalDrift P δ t| := by
      have := (div_le_iff₀ hε).mp hge
      linarith
    calc (a 0)⁻¹ / t ≤ (ε * |secondOrderSurvivalDrift P δ t|) / t :=
          div_le_div_of_nonneg_right hmul ht.le
      _ = ε * (|secondOrderSurvivalDrift P δ t| / t) := by ring
  have h_sum_bigO : (fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t) =O[atTop]
      fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t := by
    have h1 : (fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t) =
        fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t + (a 0)⁻¹ / t := by
      ext t; ring
    rw [h1]
    exact (isBigO_refl _ atTop).add h_const_little.isBigO
  have h_main := (h.mbpSurvivalProb_asymptotic_general hP hcrit).trans_isBigO h_sum_bigO
  have h_shift : (fun t : ℝ ↦ (a 0)⁻¹ / (ν ^ 2 * t)) =o[atTop]
      fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t := by
    refine (h_const_little.const_mul_left (1 / ν ^ 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [hν0.ne', ht.ne']
  refine (h_main.sub h_shift).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [hν0.ne', ht.ne']
  ring

/-- Theorem 1, special case `(1.14)`: under Basic assumptions and `(1.12)`
($\delta = \Lambda$),
$$q(t) = \frac{\mathcal{N}(t)}{(\nu t)^{1/\nu}}
  \left(1 - \frac{\ln[a_0 \nu t + 1]}{\nu^3 t} + o\!\left(\frac{\ln t}{t}\right)\right)$$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.mbpSurvivalProb_asymptotic_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    (fun t : ℝ ↦
      mbpSurvivalProb P t / (karamataNormFn P ν L t / (ν * t) ^ (1 / ν)) - 1 +
        Real.log (a 0 * ν * t + 1) / (ν ^ 3 * t)) =o[atTop]
      fun t : ℝ ↦ Real.log t / t := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  have h26 := h.secondOrderDrift_asymptotic_of_delta_eq hP hcrit hδ ⟨le_rfl, zero_lt_one⟩
  rw [sub_zero, h.lambdaFn_one] at h26
  simp_rw [← secondOrderSurvivalDrift_def] at h26
  have hlog_eq := isEquivalent_log_linear_log (mul_pos ha0 hν0)
  have h26_log : (fun t : ℝ ↦
      secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)) =o[atTop]
      Real.log :=
    h26.trans_isBigO hlog_eq.isBigO
  have hdrift_lim : Tendsto (fun t : ℝ ↦ secondOrderSurvivalDrift P δ t) atTop atTop := by
    have hratio : Tendsto (fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / Real.log t)
        atTop (𝓝 (1 / ν)) := by
      have h1 : Tendsto (fun t : ℝ ↦
          (secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)) / Real.log t +
          (1 / ν) * (Real.log (a 0 * ν * t + 1) / Real.log t)) atTop (𝓝 (0 + (1 / ν) * 1)) :=
        (h26_log.tendsto_div_nhds_zero).add
          ((tendsto_log_linear_div_log (mul_pos ha0 hν0)).const_mul (1 / ν))
      rw [zero_add, mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      field_simp [hlog_ne]; ring
    have hprod := (one_div ν ▸ hratio).pos_mul_atTop (inv_pos.mpr hν0) Real.tendsto_log_atTop
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    field_simp [hlog_ne]
  have hdrift_div_bigO : (fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t) =O[atTop]
      fun t : ℝ ↦ Real.log t / t := by
    have h1 : (fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t) =
        fun t : ℝ ↦
          (secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)) / t +
          (1 / ν) * (Real.log (a 0 * ν * t + 1) / t) := by
      ext t; ring
    rw [h1]
    have hpart1 := isLittleO_div_id h26_log
    have hpart2 : (fun t : ℝ ↦ (1 / ν) * (Real.log (a 0 * ν * t + 1) / t)) =O[atTop]
        fun t : ℝ ↦ Real.log t / t :=
      (isBigO_div_id hlog_eq.isBigO).const_mul_left (1 / ν)
    exact hpart1.isBigO.add hpart2
  have h113 := (h.mbpSurvivalProb_asymptotic_of_tendsto_abs_drift hP hcrit
    (tendsto_abs_atTop_atTop.comp hdrift_lim)).trans_isBigO hdrift_div_bigO
  have h_corr : (fun t : ℝ ↦
      secondOrderSurvivalDrift P δ t / (ν ^ 2 * t) -
        Real.log (a 0 * ν * t + 1) / (ν ^ 3 * t)) =o[atTop]
      fun t : ℝ ↦ Real.log t / t := by
    refine ((isLittleO_div_id h26_log).const_mul_left (1 / ν ^ 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [hν0.ne', ht.ne']
  refine (h113.sub h_corr).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  ring

end TheoremOne

/-! ### 3. Theorem 2: Asymptotics of $P_{11}(t)$ -/

section TheoremTwo

private lemma HasRemainderRepresentation.mbp_real_one_one_ratio_eq_rpow
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ) {t : ℝ} (ht : 0 < t) :
    (ν * t) ^ (1 + 1 / ν) * (P t 1).real {1} / (karamataNormFn P ν L t / a 0) =
      (1 + (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t)) ^ (-(1 + 1 / ν)) := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  have hqt_pos := hP.mbpSurvivalProb_pos ht.le
  have hLt_pos := h.L_pos _ (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))
  have hνt_pos : 0 < ν * t := mul_pos hν0 ht
  have hP11 : (P t 1).real {1} =
      mbpSurvivalProb P t * lambdaFn ν L (mbpSurvivalProb P t) / a 0 := by
    rw [hP.mbp_real_one_one_eq_div hcrit ht.le,
      h.infinitesimalPGF_one_sub hqt_pos (hP.mbpSurvivalProb_le_one t)]
  rw [hP11, ← mul_div_assoc, div_div_div_cancel_right₀ ha0.ne', lambdaFn_def]
  have h_inv : (ν * t) * (mbpSurvivalProb P t) ^ ν * L (1 / mbpSurvivalProb P t) =
      (1 + (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t))⁻¹ := by
    have h1 := h.one_div_lambdaFn_mbpSurvivalProb hP hcrit ht.le
    rw [lambdaFn_def] at h1
    have hmul : (ν * t) * (1 + (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t)) =
        ((mbpSurvivalProb P t) ^ ν * L (1 / mbpSurvivalProb P t))⁻¹ := by
      have : (ν * t) * (1 + (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t)) =
          ν * t + 1 / a 0 + secondOrderSurvivalDrift P δ t := by
        field_simp [hνt_pos.ne']
        ring
      rw [this, ← h1, one_div]
    have h2 := congrArg Inv.inv hmul
    rw [inv_inv, mul_inv, inv_mul_eq_iff_eq_mul₀ hνt_pos.ne'] at h2
    linarith [mul_assoc (ν * t) ((mbpSurvivalProb P t) ^ ν) (L (1 / mbpSurvivalProb P t))]
  have h1u_pos : 0 < 1 + (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t) := by
    have hpos : 0 < (ν * t) * (mbpSurvivalProb P t) ^ ν * L (1 / mbpSurvivalProb P t) :=
      mul_pos (mul_pos hνt_pos (Real.rpow_pos_of_pos hqt_pos ν)) hLt_pos
    rw [h_inv] at hpos
    exact inv_pos.mp hpos
  have h_id : (ν * t) ^ (1 + 1 / ν) *
      (mbpSurvivalProb P t * ((mbpSurvivalProb P t) ^ ν * L (1 / mbpSurvivalProb P t))) /
      karamataNormFn P ν L t =
      (mbpSurvivalProb P t / (karamataNormFn P ν L t / (ν * t) ^ (1 / ν))) ^ (1 + ν) := by
    rw [karamataNormFn_def, Real.rpow_neg hLt_pos.le,
      div_eq_mul_inv _ ((L (1 / mbpSurvivalProb P t)) ^ (1 / ν))⁻¹, inv_inv,
      Real.div_rpow hqt_pos.le
        (div_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hLt_pos.le _))
          (Real.rpow_nonneg hνt_pos.le _)),
      Real.div_rpow (inv_nonneg.mpr (Real.rpow_nonneg hLt_pos.le _))
        (Real.rpow_nonneg hνt_pos.le _),
      Real.inv_rpow (Real.rpow_nonneg hLt_pos.le _),
      ← Real.rpow_mul hLt_pos.le, ← Real.rpow_mul hνt_pos.le,
      show (1 / ν) * (1 + ν) = 1 + 1 / ν by field_simp [hν0.ne']; ring,
      Real.rpow_add hLt_pos, Real.rpow_add hqt_pos, Real.rpow_one, Real.rpow_one]
    have hNt_ne : ((L (1 / mbpSurvivalProb P t)) ^ (1 / ν))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.rpow_pos_of_pos hLt_pos (1 / ν)).ne'
    field_simp [hNt_ne]
  rw [h_id, h.mbpSurvivalProb_ratio_eq_rpow hP hcrit ht, ← Real.rpow_mul h1u_pos.le]
  congr 1
  field_simp [hν0.ne']
  ring

/-- Theorem 2, general form (`\label{MyTh:2}`, `(1.15)`): under the Basic assumptions $[f_\nu]$
and $[\Lambda_\delta]$,
$$(\nu t)^{1 + 1/\nu} P_{11}(t) = \frac{\mathcal{N}(t)}{a_0}
  \left(1 - \frac{1 + \nu}{\nu^2} \frac{\mho(t) + a_0^{-1}}{t} +
    o\!\left(\frac{\mho(t) + a_0^{-1}}{t}\right)\right)$$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.mbp_real_one_one_asymptotic_general
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ) :
    (fun t : ℝ ↦
      (ν * t) ^ (1 + 1 / ν) * (P t 1).real {1} / (karamataNormFn P ν L t / a 0) - 1 +
        ((1 + ν) / ν ^ 2) * ((secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t)) =o[atTop]
      fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t := by
  have hν0 : 0 < ν := h.nu_pos
  let u : ℝ → ℝ := fun t ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / (ν * t)
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦
        (1 / ν) * (secondOrderSurvivalDrift P δ t / t + (a 0)⁻¹ / t))
        atTop (𝓝 ((1 / ν) * (0 + 0))) :=
      tendsto_const_nhds.mul ((h.tendsto_secondOrderSurvivalDrift_div hP hcrit).add
        (tendsto_const_nhds.div_atTop tendsto_id))
    rw [add_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [u]
    field_simp [hν0.ne', ht.ne']
  have h_little := rpow_one_add_comp_isLittleO hu0 (-(1 + 1 / ν))
  have h_scale : u =O[atTop] fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t := by
    refine (isBigO_refl (fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t)
      atTop).const_mul_left (1 / ν) |>.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [u]
    field_simp [hν0.ne', ht.ne']
  refine (h_little.trans_isBigO h_scale).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [h.mbp_real_one_one_ratio_eq_rpow hP hcrit ht]
  dsimp only [u]
  field_simp [hν0.ne', ht.ne']
  ring

/-- Theorem 2, literal form `(1.15)`: when $|\mho(t)| \to \infty$ as
$t \to \infty$,
$$(\nu t)^{1 + 1/\nu} P_{11}(t) = \frac{\mathcal{N}(t)}{a_0}
  \left(1 - \frac{1 + \nu}{\nu^2} \frac{\mho(t)}{t} + o\!\left(\frac{\mho(t)}{t}\right)\right)$$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.mbp_real_one_one_asymptotic_of_tendsto_abs_drift
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hdrift : Tendsto (fun t : ℝ ↦ |secondOrderSurvivalDrift P δ t|) atTop atTop) :
    (fun t : ℝ ↦
      (ν * t) ^ (1 + 1 / ν) * (P t 1).real {1} / (karamataNormFn P ν L t / a 0) - 1 +
        ((1 + ν) / ν ^ 2) * (secondOrderSurvivalDrift P δ t / t)) =o[atTop]
      fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  have h_const_little : (fun t : ℝ ↦ (a 0)⁻¹ / t) =o[atTop]
      fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t := by
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hdrift.eventually_ge_atTop ((a 0)⁻¹ / ε)] with t ht hge
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos ht,
      abs_of_pos (inv_pos.mpr ha0)]
    have hmul : (a 0)⁻¹ ≤ ε * |secondOrderSurvivalDrift P δ t| := by
      have := (div_le_iff₀ hε).mp hge
      linarith
    calc (a 0)⁻¹ / t ≤ (ε * |secondOrderSurvivalDrift P δ t|) / t :=
          div_le_div_of_nonneg_right hmul ht.le
      _ = ε * (|secondOrderSurvivalDrift P δ t| / t) := by ring
  have h_sum_bigO : (fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t) =O[atTop]
      fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t := by
    have h1 : (fun t : ℝ ↦ (secondOrderSurvivalDrift P δ t + (a 0)⁻¹) / t) =
        fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t + (a 0)⁻¹ / t := by
      ext t; ring
    rw [h1]
    exact (isBigO_refl _ atTop).add h_const_little.isBigO
  have h_main := (h.mbp_real_one_one_asymptotic_general hP hcrit).trans_isBigO h_sum_bigO
  have h_shift : (fun t : ℝ ↦ ((1 + ν) / ν ^ 2) * ((a 0)⁻¹ / t)) =o[atTop]
      fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t :=
    h_const_little.const_mul_left ((1 + ν) / ν ^ 2)
  refine (h_main.sub h_shift).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  ring

/-- Theorem 2, special case `(1.16)`: under Basic assumptions and `(1.12)`
($\delta = \Lambda$),
$$(\nu t)^{1 + 1/\nu} P_{11}(t) = \frac{\mathcal{N}(t)}{a_0}
  \left(1 - \frac{1 + \nu}{\nu^3} \frac{\ln[a_0 \nu t + 1]}{t} +
    o\!\left(\frac{\ln t}{t}\right)\right)$$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.mbp_real_one_one_asymptotic_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    (fun t : ℝ ↦
      (ν * t) ^ (1 + 1 / ν) * (P t 1).real {1} / (karamataNormFn P ν L t / a 0) - 1 +
        ((1 + ν) / ν ^ 3) * (Real.log (a 0 * ν * t + 1) / t)) =o[atTop]
      fun t : ℝ ↦ Real.log t / t := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  have h26 := h.secondOrderDrift_asymptotic_of_delta_eq hP hcrit hδ ⟨le_rfl, zero_lt_one⟩
  rw [sub_zero, h.lambdaFn_one] at h26
  simp_rw [← secondOrderSurvivalDrift_def] at h26
  have hlog_eq := isEquivalent_log_linear_log (mul_pos ha0 hν0)
  have h26_log : (fun t : ℝ ↦
      secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)) =o[atTop]
      Real.log :=
    h26.trans_isBigO hlog_eq.isBigO
  have hdrift_lim : Tendsto (fun t : ℝ ↦ secondOrderSurvivalDrift P δ t) atTop atTop := by
    have hratio : Tendsto (fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / Real.log t)
        atTop (𝓝 (1 / ν)) := by
      have h1 : Tendsto (fun t : ℝ ↦
          (secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)) / Real.log t +
          (1 / ν) * (Real.log (a 0 * ν * t + 1) / Real.log t)) atTop (𝓝 (0 + (1 / ν) * 1)) :=
        (h26_log.tendsto_div_nhds_zero).add
          ((tendsto_log_linear_div_log (mul_pos ha0 hν0)).const_mul (1 / ν))
      rw [zero_add, mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      field_simp [hlog_ne]; ring
    have hprod := (one_div ν ▸ hratio).pos_mul_atTop (inv_pos.mpr hν0) Real.tendsto_log_atTop
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    field_simp [hlog_ne]
  have hdrift_div_bigO : (fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t) =O[atTop]
      fun t : ℝ ↦ Real.log t / t := by
    have h1 : (fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t) =
        fun t : ℝ ↦
          (secondOrderSurvivalDrift P δ t - (1 / ν) * Real.log (a 0 * ν * t + 1)) / t +
          (1 / ν) * (Real.log (a 0 * ν * t + 1) / t) := by
      ext t; ring
    rw [h1]
    have hpart1 := isLittleO_div_id h26_log
    have hpart2 : (fun t : ℝ ↦ (1 / ν) * (Real.log (a 0 * ν * t + 1) / t)) =O[atTop]
        fun t : ℝ ↦ Real.log t / t :=
      (isBigO_div_id hlog_eq.isBigO).const_mul_left (1 / ν)
    exact hpart1.isBigO.add hpart2
  have h115 := (h.mbp_real_one_one_asymptotic_of_tendsto_abs_drift hP hcrit
    (tendsto_abs_atTop_atTop.comp hdrift_lim)).trans_isBigO hdrift_div_bigO
  have h_corr : (fun t : ℝ ↦
      ((1 + ν) / ν ^ 2) * (secondOrderSurvivalDrift P δ t / t) -
        ((1 + ν) / ν ^ 3) * (Real.log (a 0 * ν * t + 1) / t)) =o[atTop]
      fun t : ℝ ↦ Real.log t / t := by
    refine ((isLittleO_div_id h26_log).const_mul_left ((1 + ν) / ν ^ 2)).congr' ?_
      EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [hν0.ne', ht.ne']
  refine (h115.sub h_corr).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  ring

end TheoremTwo

/-! ### 4. Theorem 3 and Tauberian Asymptotic for the Markov $Q$-Process -/

section TheoremThree

/-- Equation `(1.21)`: for all $s \in [0, 1)$,
$$\pi(s) = \sum_{j=0}^\infty \pi_j s^j =
  \frac{s}{(1 - s)^{1 + \nu}} \mathcal{L}_\pi\!\left(\frac{1}{1 - s}\right),$$
where $\mathcal{L}_\pi(x) = \mathcal{L}(x)^{-1}$. -/
theorem HasSlowlyVaryingPGF.invariantPGF_eq_one_sub_rpow_mul_invariantSV
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    invariantPGF a s = s / (1 - s) ^ (1 + ν) * invariantSV L (1 / (1 - s)) := by
  have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
  rw [invariantPGF_def, hP.tsum_mqpInvariantCoeff_mul_pow hcrit hs_abs,
    h.infinitesimalPGF_eq s hs, invariantSV_def, div_mul_eq_div_div, div_eq_mul_inv]

/-- Strict positivity $\pi(s) > 0$ for all $s \in (0, 1)$. -/
theorem HasSlowlyVaryingPGF.invariantPGF_pos
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < invariantPGF a s := by
  rw [h.invariantPGF_eq_one_sub_rpow_mul_invariantSV hP hcrit ⟨hs.1.le, hs.2⟩, invariantSV_def]
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  exact mul_pos (div_pos hs.1 (Real.rpow_pos_of_pos hs1 _))
    (inv_pos.mpr (h.L_pos _ (one_le_one_div hs1 (by linarith [hs.1]))))

/-- Semigroup invariance $\sum_{i=0}^\infty \pi_i \mathcal{Q}_{ij}(t) = \pi_j$ for all $t \ge 0$
and $j \ge 1$. -/
theorem HasSlowlyVaryingPGF.tsum_mqpInvariantCoeff_mul_qProcess
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (_h : HasSlowlyVaryingPGF a ν L) {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : 1 ≤ j) :
    ∑' i : ℕ, mqpInvariantCoeff a i * (mbpQProcessMeasure P t i).real {j} =
      mqpInvariantCoeff a j :=
  hP.tsum_mqpInvariantCoeff_mul_qProcess hcrit ht hj

/-- Generating-function invariance equation:
$\pi(s) = \frac{G(t; s)}{F(t; s)} \pi(F(t; s))$ for all $t \ge 0$ and $s \in (0, 1)$. -/
theorem HasSlowlyVaryingPGF.invariantPGF_functional_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (_h : HasSlowlyVaryingPGF a ν L) {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ioo (0 : ℝ) 1) :
    invariantPGF a s =
      (mbpQProcessPGF P t s / TauCeti.Probability.pgf id (P t 1) s) *
        invariantPGF a (TauCeti.Probability.pgf id (P t 1) s) := by
  have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
  set w : ℝ := TauCeti.Probability.pgf id (P t 1) s
  have hR_pos := hP.mbpSurvivalPGF_pos ht ⟨hs.1.le, hs.2⟩
  have hR_le := hP.mbpSurvivalPGF_le_one_sub hcrit ht ⟨hs.1.le, hs.2.le⟩
  have hw_pos : 0 < w := by dsimp only [w]; rw [mbpSurvivalPGF_def] at hR_le; linarith [hs.1]
  have hw_lt : w < 1 := by dsimp only [w]; rw [mbpSurvivalPGF_def] at hR_pos; linarith
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith, hw_lt⟩
  have hfs_ne : infinitesimalPGF a s ≠ 0 := (hP.infinitesimalPGF_pos hcrit ⟨hs.1.le, hs.2⟩).ne'
  have hfw_ne : infinitesimalPGF a w ≠ 0 := (hP.infinitesimalPGF_pos hcrit ⟨hw_pos.le, hw_lt⟩).ne'
  rw [invariantPGF_def, invariantPGF_def, hP.tsum_mqpInvariantCoeff_mul_pow hcrit hs_abs,
    hP.tsum_mqpInvariantCoeff_mul_pow hcrit hw_abs,
    hP.mbpQProcessPGF_eq_mul_div hcrit ht hs_abs]
  change s / infinitesimalPGF a s =
    (s * infinitesimalPGF a w / infinitesimalPGF a s / w) * (w / infinitesimalPGF a w)
  field_simp [hw_pos.ne', hfs_ne, hfw_ne]

/-- Theorem 3, first part `(1.20)`: under the Basic assumptions,
$$\lim_{t \to \infty} \frac{(\nu t)^{1 + 1/\nu} G(t; s)}{\mathcal{N}(t)} = \pi(s)$$
for all $s \in [0, 1)$. -/
theorem HasRemainderRepresentation.tendsto_mbpQProcessPGF_scaled
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) * mbpQProcessPGF P t s / karamataNormFn P ν L t)
      atTop (𝓝 (invariantPGF a s)) := by
  have hν0 : 0 < ν := h.nu_pos
  have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
  have h_factor : ∀ t > 0,
      (ν * t) ^ (1 + 1 / ν) * mbpQProcessPGF P t s / karamataNormFn P ν L t =
        invariantPGF a s *
          ((mbpSurvivalPGF P t s / mbpSurvivalProb P t) ^ (1 + ν) *
            (L (1 / mbpSurvivalPGF P t s) / L (1 / mbpSurvivalProb P t)) *
            (mbpSurvivalProb P t / (karamataNormFn P ν L t / (ν * t) ^ (1 / ν))) ^ (1 + ν)) := by
    intro t ht
    have hqt_pos := hP.mbpSurvivalProb_pos ht.le
    have hRt_pos := hP.mbpSurvivalPGF_pos ht.le hs
    have hRt_le1 : mbpSurvivalPGF P t s ≤ 1 :=
      (hP.mbpSurvivalPGF_le_one_sub hcrit ht.le ⟨hs.1, hs.2.le⟩).trans (by linarith [hs.1])
    have hLt_pos := h.L_pos _ (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))
    have hνt_pos : 0 < ν * t := mul_pos hν0 ht
    have hG_eq : mbpQProcessPGF P t s =
        invariantPGF a s * ((mbpSurvivalPGF P t s) ^ (1 + ν) * L (1 / mbpSurvivalPGF P t s)) := by
      rw [hP.mbpQProcessPGF_eq_mul_div hcrit ht.le hs_abs,
        ← sub_eq_iff_eq_add.mpr (add_sub_cancel (TauCeti.Probability.pgf id (P t 1) s) 1).symm,
        ← mbpSurvivalPGF_def, h.infinitesimalPGF_one_sub hRt_pos hRt_le1, lambdaFn_def,
        Real.rpow_add hRt_pos, Real.rpow_one, invariantPGF_def,
        hP.tsum_mqpInvariantCoeff_mul_pow hcrit hs_abs]
      have hfs_ne : infinitesimalPGF a s ≠ 0 := (hP.infinitesimalPGF_pos hcrit hs).ne'
      field_simp [hfs_ne]
    rw [hG_eq, karamataNormFn_def, Real.rpow_neg hLt_pos.le,
      div_eq_mul_inv _ ((L (1 / mbpSurvivalProb P t)) ^ (1 / ν))⁻¹, inv_inv,
      Real.div_rpow hRt_pos.le hqt_pos.le,
      Real.div_rpow hqt_pos.le
        (div_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hLt_pos.le _))
          (Real.rpow_nonneg hνt_pos.le _)),
      Real.div_rpow (inv_nonneg.mpr (Real.rpow_nonneg hLt_pos.le _))
        (Real.rpow_nonneg hνt_pos.le _),
      Real.inv_rpow (Real.rpow_nonneg hLt_pos.le _),
      ← Real.rpow_mul hLt_pos.le, ← Real.rpow_mul hνt_pos.le,
      show (1 / ν) * (1 + ν) = 1 + 1 / ν by field_simp [hν0.ne']; ring,
      Real.rpow_add hLt_pos, Real.rpow_one]
    have hq_rpow_ne : (mbpSurvivalProb P t) ^ (1 + ν) ≠ 0 :=
      (Real.rpow_pos_of_pos hqt_pos _).ne'
    have hL_ne : L (1 / mbpSurvivalProb P t) ≠ 0 := hLt_pos.ne'
    have hL_rpow_ne : (L (1 / mbpSurvivalProb P t)) ^ (1 / ν) ≠ 0 :=
      (Real.rpow_pos_of_pos hLt_pos _).ne'
    field_simp [hq_rpow_ne, hL_ne, hL_rpow_ne]
  have h_ratio_Rq : Tendsto (fun t : ℝ ↦ mbpSurvivalPGF P t s / mbpSurvivalProb P t)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - mbpKaramataRemainder P ν t s / (ν * t))
        atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        ((h.tendsto_mbpKaramataRemainder hP hcrit hs).div_atTop
          (tendsto_id.const_mul_atTop hν0))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [mbpKaramataRemainder_def, mul_div_cancel_left₀ _ (mul_pos hν0 ht).ne', sub_sub_cancel]
  have h_ratio_L : Tendsto (fun t : ℝ ↦ L (1 / mbpSurvivalPGF P t s) / L (1 / mbpSurvivalProb P t))
      atTop (𝓝 1) := by
    have hL_cont : Continuous (fun u : ℝ ↦ L (max u 1)) :=
      h.continuousOn_L.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 1
    have hL_sv : IsSlowlyVarying (fun u : ℝ ↦ L (max u 1)) :=
      h.isSlowlyVarying_L.congr (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu; rw [max_eq_left hu])
    have hinv_top : Tendsto (fun t : ℝ ↦ 1 / mbpSurvivalProb P t) atTop atTop := by
      have h1 := (h.tendsto_nu_mul_mul_lambdaFn_mbpSurvivalProb hP hcrit).div_atTop
        (tendsto_id.const_mul_atTop hν0)
      have hlam0 : Tendsto (fun t : ℝ ↦ lambdaFn ν L (mbpSurvivalProb P t)) atTop (𝓝 0) := by
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp only [id_eq]; field_simp [hν0.ne', ht.ne']
      rw [tendsto_atTop]
      intro M
      obtain ⟨U, hU⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
        (hL_sv.tendstoUniformlyOn_div hL_cont.measurable zero_lt_one (b := 2)))
        (1 / 2) (by norm_num))
      refine eventually_atTop.mpr ⟨max 1 (pakesV a (max 1 M) + 1), fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_left _ _).trans ht)
      exact (le_max_right 1 M).trans (((h.strictMonoOn_pakesV hP hcrit).lt_iff_lt
        (le_max_left 1 M) (one_le_one_div (hP.mbpSurvivalProb_pos ht0)
          (hP.mbpSurvivalProb_le_one t))).mp
        (by rw [mbpSurvivalProb_def,
              h.pakesV_apply_one_div_mbpSurvivalPGF hP hcrit ht0 ⟨le_rfl, zero_lt_one⟩,
              sub_zero, div_one, h.pakesV_eq_integral hP hcrit le_rfl,
              intervalIntegral.integral_same, add_zero]
            linarith [(le_max_right (1 : ℝ) (pakesV a (max 1 M) + 1)).trans ht])).le
    have h_quot : Tendsto (fun t : ℝ ↦ (1 / mbpSurvivalPGF P t s) / (1 / mbpSurvivalProb P t))
        atTop (𝓝 1) := by
      have hinv := h_ratio_Rq.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hqt_pos := hP.mbpSurvivalProb_pos ht.le
      have hRt_pos := hP.mbpSurvivalPGF_pos ht.le hs
      field_simp [hqt_pos.ne', hRt_pos.ne']
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨U, hU⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
      (hL_sv.tendstoUniformlyOn_div hL_cont.measurable zero_lt_one (b := 2))) ε hε)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hinv_top.eventually_ge_atTop (max U 1),
      h_quot.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))]
      with t ht hxq hq
    have hqt_pos := hP.mbpSurvivalProb_pos ht.le
    have hRt_pos := hP.mbpSurvivalPGF_pos ht.le hs
    have hRt_le1 : mbpSurvivalPGF P t s ≤ 1 :=
      (hP.mbpSurvivalPGF_le_one_sub hcrit ht.le ⟨hs.1, hs.2.le⟩).trans (by linarith [hs.1])
    have hR_le_q : mbpSurvivalPGF P t s ≤ mbpSurvivalProb P t := by
      let _ := hP.isProbabilityMeasure t ht.le 1
      rw [mbpSurvivalPGF_def, mbpSurvivalProb_def, mbpSurvivalPGF_def,
        TauCeti.Probability.pgf_zero,
        TauCeti.Probability.pgf_eq_tsum (P t 1) (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)]
      have h0_le := ((TauCeti.Probability.hasSum_pgf (P t 1)
        (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)).summable).le_tsum 0
        fun j _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs.1 j)
      simp only [pow_zero, mul_one] at h0_le
      linarith
    have hquot_mem : (1 / mbpSurvivalPGF P t s) / (1 / mbpSurvivalProb P t) ∈ Icc (1 : ℝ) 2 := by
      refine ⟨?_, hq.le⟩
      rw [one_le_div (one_div_pos.mpr hqt_pos)]
      exact one_div_le_one_div_of_le hRt_pos hR_le_q
    have hd := hU (1 / mbpSurvivalProb P t) ((le_max_left U 1).trans hxq)
      ((1 / mbpSurvivalPGF P t s) / (1 / mbpSurvivalProb P t)) hquot_mem
    have hprod : ((1 / mbpSurvivalPGF P t s) / (1 / mbpSurvivalProb P t)) *
        (1 / mbpSurvivalProb P t) = 1 / mbpSurvivalPGF P t s :=
      div_mul_cancel₀ _ (one_div_pos.mpr hqt_pos).ne'
    rw [hprod, max_eq_left (one_le_one_div hRt_pos hRt_le1),
      max_eq_left (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))] at hd
    rw [dist_comm]
    exact hd
  have h_prod_lim : Tendsto (fun t : ℝ ↦
      invariantPGF a s *
        ((mbpSurvivalPGF P t s / mbpSurvivalProb P t) ^ (1 + ν) *
          (L (1 / mbpSurvivalPGF P t s) / L (1 / mbpSurvivalProb P t)) *
          (mbpSurvivalProb P t / (karamataNormFn P ν L t / (ν * t) ^ (1 / ν))) ^ (1 + ν)))
      atTop (𝓝 (invariantPGF a s * (1 ^ (1 + ν) * 1 * 1 ^ (1 + ν)))) :=
    tendsto_const_nhds.mul
      (((h_ratio_Rq.rpow_const (p := 1 + ν) (Or.inl one_ne_zero)).mul h_ratio_L).mul
        ((h.tendsto_mbpSurvivalProb_div_karamataNormFn hP hcrit).rpow_const
          (p := 1 + ν) (Or.inl one_ne_zero)))
  rw [Real.one_rpow, mul_one, mul_one, mul_one] at h_prod_lim
  refine h_prod_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (h_factor t ht).symm

/-- Theorem 3, second-order expansion `(1.22)`: under Basic assumptions and
`(1.12)` ($\delta = \Lambda$), for every $s \in (0, 1)$,
$$\frac{(\nu t)^{1 + 1/\nu} G(t; s)}{\pi(s) \mathcal{N}(t)} =
  1 - \frac{1 + \nu}{\nu^3} \frac{\ln[\Lambda(1 - s)\nu t + 1]}{t} +
    o\!\left(\frac{\ln t}{t}\right)$$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.mbpQProcessPGF_asymptotic_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (fun t : ℝ ↦
      (ν * t) ^ (1 + 1 / ν) * mbpQProcessPGF P t s /
        (invariantPGF a s * karamataNormFn P ν L t) - 1 +
        ((1 + ν) / ν ^ 3) * (Real.log (lambdaFn ν L (1 - s) * ν * t + 1) / t)) =o[atTop]
      fun t : ℝ ↦ Real.log t / t := by
  have hν0 : 0 < ν := h.nu_pos
  have hs_ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
  have hc0 : 0 < lambdaFn ν L (1 - s) := h.lambdaFn_pos (sub_pos.mpr hs.2) (by linarith [hs.1])
  let v : ℝ → ℝ := fun t ↦ (secondOrderDrift P δ t s + (lambdaFn ν L (1 - s))⁻¹) / (ν * t)
  let rL : ℝ → ℝ := fun t ↦ L (1 / mbpSurvivalPGF P t s) / L (1 / mbpSurvivalProb P t)
  have h_exact : ∀ t > 0,
      (ν * t) ^ (1 + 1 / ν) * mbpQProcessPGF P t s /
        (invariantPGF a s * karamataNormFn P ν L t) =
        (1 + v t) ^ (-(1 + 1 / ν)) * (rL t) ^ (-(1 / ν)) := by
    intro t ht
    have hqt_pos := hP.mbpSurvivalProb_pos ht.le
    have hRt_pos := hP.mbpSurvivalPGF_pos ht.le hs_ico
    have hRt_le1 : mbpSurvivalPGF P t s ≤ 1 :=
      (hP.mbpSurvivalPGF_le_one_sub hcrit ht.le ⟨hs.1.le, hs.2.le⟩).trans (by linarith [hs.1])
    have hLq_pos := h.L_pos _ (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t))
    have hLR_pos := h.L_pos _ (one_le_one_div hRt_pos hRt_le1)
    have hνt_pos : 0 < ν * t := mul_pos hν0 ht
    have h1 := h.one_div_lambdaFn_sub hP hcrit ht.le hs_ico
    have hinv_eq : (ν * t) * (mbpSurvivalPGF P t s) ^ ν * L (1 / mbpSurvivalPGF P t s) =
        (1 + v t)⁻¹ := by
      have hmul : (ν * t) * (1 + v t) = (lambdaFn ν L (mbpSurvivalPGF P t s))⁻¹ := by
        dsimp only [v]
        have : (ν * t) * (1 + (secondOrderDrift P δ t s + (lambdaFn ν L (1 - s))⁻¹) / (ν * t)) =
            ν * t + secondOrderDrift P δ t s + 1 / lambdaFn ν L (1 - s) := by
          field_simp [hνt_pos.ne']
          ring
        rw [this, ← one_div]
        linarith
      have h2 := congrArg Inv.inv hmul
      rw [inv_inv, lambdaFn_def, mul_inv, inv_mul_eq_iff_eq_mul₀ hνt_pos.ne'] at h2
      linarith [mul_assoc (ν * t) ((mbpSurvivalPGF P t s) ^ ν) (L (1 / mbpSurvivalPGF P t s))]
    have h1v_pos : 0 < 1 + v t := by
      have hpos : 0 < (ν * t) * (mbpSurvivalPGF P t s) ^ ν * L (1 / mbpSurvivalPGF P t s) :=
        mul_pos (mul_pos hνt_pos (Real.rpow_pos_of_pos hRt_pos ν)) hLR_pos
      rw [hinv_eq] at hpos
      exact inv_pos.mp hpos
    have hG_div_pi : mbpQProcessPGF P t s / invariantPGF a s =
        (mbpSurvivalPGF P t s) ^ (1 + ν) * L (1 / mbpSurvivalPGF P t s) := by
      rw [hP.mbpQProcessPGF_eq_mul_div hcrit ht.le hs_abs,
        ← sub_eq_iff_eq_add.mpr (add_sub_cancel (TauCeti.Probability.pgf id (P t 1) s) 1).symm,
        ← mbpSurvivalPGF_def, h.infinitesimalPGF_one_sub hRt_pos hRt_le1, lambdaFn_def,
        Real.rpow_add hRt_pos, Real.rpow_one, invariantPGF_def,
        hP.tsum_mqpInvariantCoeff_mul_pow hcrit hs_abs]
      have hfs_ne : infinitesimalPGF a s ≠ 0 := (hP.infinitesimalPGF_pos hcrit hs_ico).ne'
      field_simp [hs.1.ne', hfs_ne]
    have hrpow_v : (1 + v t) ^ (-(1 + 1 / ν)) =
        (ν * t) ^ (1 + 1 / ν) * (mbpSurvivalPGF P t s) ^ (1 + ν) *
          (L (1 / mbpSurvivalPGF P t s)) ^ (1 + 1 / ν) := by
      have h2 := congrArg (fun z : ℝ ↦ z ^ (1 + 1 / ν)) hinv_eq
      rw [Real.mul_rpow (mul_nonneg hνt_pos.le (Real.rpow_nonneg hRt_pos.le ν)) hLR_pos.le,
        Real.mul_rpow hνt_pos.le (Real.rpow_nonneg hRt_pos.le ν),
        ← Real.rpow_mul hRt_pos.le,
        show ν * (1 + 1 / ν) = 1 + ν by field_simp [hν0.ne']; ring,
        Real.inv_rpow h1v_pos.le, ← Real.rpow_neg h1v_pos.le] at h2
      exact h2.symm
    rw [← div_div, mul_div_assoc, hG_div_pi,
      hrpow_v, karamataNormFn_def, Real.rpow_neg hLq_pos.le,
      div_eq_mul_inv _ ((L _) ^ (1 / ν))⁻¹, inv_inv]
    dsimp only [rL]
    rw [Real.div_rpow hLR_pos.le hLq_pos.le,
      Real.rpow_neg hLq_pos.le, div_inv_eq_mul,
      mul_assoc ((ν * t) ^ (1 + 1 / ν) * (mbpSurvivalPGF P t s) ^ (1 + ν)),
      ← mul_assoc ((L (1 / mbpSurvivalPGF P t s)) ^ (1 + 1 / ν)),
      ← Real.rpow_add hLR_pos,
      show 1 + 1 / ν + -(1 / ν) = (1 : ℝ) by ring, Real.rpow_one]
    ring
  have h_rL_bigO : (fun t : ℝ ↦ rL t - 1) =O[atTop] fun t : ℝ ↦ 1 / t := by
    let K : ℝ → ℝ := fun y ↦
      if y < 1 then mbpKaramataRemainder P ν (pakesV a (1 / y)) s / (ν * pakesV a (1 / y)) else 0
    have hK_lim : Tendsto K (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hinv : Tendsto (fun y : ℝ ↦ 1 / y) (𝓝[>] (0 : ℝ)) atTop := by
        simpa [one_div] using tendsto_inv_nhdsGT_zero
      have hV_top : Tendsto (fun y : ℝ ↦ pakesV a (1 / y)) (𝓝[>] (0 : ℝ)) atTop :=
        (h.pakesV_tendsto_atTop hP hcrit).comp hinv
      have hrem_div : Tendsto (fun u : ℝ ↦ mbpKaramataRemainder P ν u s / (ν * u))
          atTop (𝓝 0) :=
        (h.tendsto_mbpKaramataRemainder hP hcrit hs_ico).div_atTop
          (tendsto_id.const_mul_atTop hν0)
      refine (hrem_div.comp hV_top).congr' ?_
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with y _ hy1
      dsimp only [K, Function.comp_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy1.2 h]
    have hlem3 := h.L_one_div_sub_mul_asymptotic hδ hK_lim
    have hq_nhds : Tendsto (mbpSurvivalProb P) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hP.tendsto_mbpSurvivalProb_atTop hcrit, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hP.mbpSurvivalProb_pos ht
    have h_comp3 : (fun t : ℝ ↦ rL t - 1) =O[atTop]
        fun t : ℝ ↦ lambdaFn ν L (mbpSurvivalProb P t) := by
      refine (hlem3.comp_tendsto hq_nhds).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [Function.comp_apply, rL, K]
      have hqt_pos := hP.mbpSurvivalProb_pos ht.le
      have hVt : pakesV a (1 / mbpSurvivalProb P t) = t := by
        rw [mbpSurvivalProb_def,
          h.pakesV_apply_one_div_mbpSurvivalPGF hP hcrit ht.le ⟨le_rfl, zero_lt_one⟩,
          sub_zero, div_one, h.pakesV_eq_integral hP hcrit le_rfl,
          intervalIntegral.integral_same, add_zero]
      have hqt_lt1 : mbpSurvivalProb P t < 1 := by
        have hV1 : pakesV a 1 = 0 := by
          rw [h.pakesV_eq_integral hP hcrit le_rfl, intervalIntegral.integral_same]
        have h1_lt : (1 : ℝ) < 1 / mbpSurvivalProb P t := by
          by_contra hle; push Not at hle
          have hV_le := (h.strictMonoOn_pakesV hP hcrit).monotoneOn
            (one_le_one_div hqt_pos (hP.mbpSurvivalProb_le_one t)) le_rfl hle
          linarith
        have hmul := (lt_div_iff₀ hqt_pos).mp h1_lt
        linarith
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hqt_lt1 h, hVt, mbpKaramataRemainder_def,
        mul_div_cancel_left₀ _ (mul_pos hν0 ht).ne']
      congr 4
      field_simp [hqt_pos.ne']
      ring
    have hlam_bigO : (fun t : ℝ ↦ lambdaFn ν L (mbpSurvivalProb P t)) =O[atTop]
        fun t : ℝ ↦ 1 / t := by
      rw [isBigO_iff]
      refine ⟨2 / ν, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (h.tendsto_nu_mul_mul_lambdaFn_mbpSurvivalProb hP hcrit).eventually
          (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with t ht hlt
      have hqt_pos := hP.mbpSurvivalProb_pos ht.le
      have hlam_pos := h.lambdaFn_pos hqt_pos (hP.mbpSurvivalProb_le_one t)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam_pos,
        abs_of_pos (one_div_pos.mpr ht)]
      have hmul : ν * t * lambdaFn ν L (mbpSurvivalProb P t) ≤ 2 := hlt.le
      calc lambdaFn ν L (mbpSurvivalProb P t)
          = (ν * t * lambdaFn ν L (mbpSurvivalProb P t)) / (ν * t) := by
            field_simp [hν0.ne', ht.ne']
        _ ≤ 2 / (ν * t) := div_le_div_of_nonneg_right hmul (mul_pos hν0 ht).le
        _ = (2 / ν) * (1 / t) := by ring
    exact h_comp3.trans hlam_bigO
  have h_rL_lim : Tendsto (fun t : ℝ ↦ rL t - 1) atTop (𝓝 0) :=
    h_rL_bigO.trans_tendsto (tendsto_const_nhds.div_atTop tendsto_id)
  have h_B_bigO : (fun t : ℝ ↦ (rL t) ^ (-(1 / ν)) - 1) =O[atTop] fun t : ℝ ↦ 1 / t := by
    have hcomp := (rpow_one_add_sub_one_isBigO (-(1 / ν))).comp_tendsto h_rL_lim
    refine (hcomp.trans h_rL_bigO).congr' ?_ EventuallyEq.rfl
    filter_upwards with t
    simp [add_sub_cancel]
  have h26 := h.secondOrderDrift_asymptotic_of_delta_eq hP hcrit hδ hs_ico
  have hlog_eq := isEquivalent_log_linear_log (mul_pos hc0 hν0)
  have h26_log : (fun t : ℝ ↦
      secondOrderDrift P δ t s - (1 / ν) * Real.log (lambdaFn ν L (1 - s) * ν * t + 1)) =o[atTop]
      Real.log :=
    h26.trans_isBigO hlog_eq.isBigO
  have hv0 : Tendsto v atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦
        (1 / ν) * (secondOrderDrift P δ t s / t + (lambdaFn ν L (1 - s))⁻¹ / t))
        atTop (𝓝 ((1 / ν) * (0 + 0))) :=
      tendsto_const_nhds.mul ((h.tendsto_secondOrderDrift_div hP hcrit hs_ico).add
        (tendsto_const_nhds.div_atTop tendsto_id))
    rw [add_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [v]
    field_simp [hν0.ne', ht.ne']
  have hv_bigO : v =O[atTop] fun t : ℝ ↦ Real.log t / t := by
    have h1 : v = fun t : ℝ ↦
        (1 / ν) * ((secondOrderDrift P δ t s -
          (1 / ν) * Real.log (lambdaFn ν L (1 - s) * ν * t + 1)) / t) +
        (1 / ν ^ 2) * (Real.log (lambdaFn ν L (1 - s) * ν * t + 1) / t) +
        (1 / ν) * ((lambdaFn ν L (1 - s))⁻¹ / t) := by
      ext t
      dsimp only [v]
      field_simp [hν0.ne']
      ring
    rw [h1]
    have hp1 : (fun t : ℝ ↦
        (1 / ν) * ((secondOrderDrift P δ t s -
          (1 / ν) * Real.log (lambdaFn ν L (1 - s) * ν * t + 1)) / t)) =o[atTop]
        fun t : ℝ ↦ Real.log t / t :=
      (isLittleO_div_id h26_log).const_mul_left (1 / ν)
    have hp2 : (fun t : ℝ ↦
        (1 / ν ^ 2) * (Real.log (lambdaFn ν L (1 - s) * ν * t + 1) / t)) =O[atTop]
        fun t : ℝ ↦ Real.log t / t :=
      (isBigO_div_id hlog_eq.isBigO).const_mul_left (1 / ν ^ 2)
    have hp3 : (fun t : ℝ ↦ (1 / ν) * ((lambdaFn ν L (1 - s))⁻¹ / t)) =o[atTop]
        fun t : ℝ ↦ Real.log t / t := by
      have hlogt : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] Real.log :=
        isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
      refine ((isLittleO_div_id (hlogt.const_mul_left
        ((lambdaFn ν L (1 - s))⁻¹))).const_mul_left (1 / ν)).congr' ?_ EventuallyEq.rfl
      filter_upwards with t
      ring
    exact (hp1.isBigO.add hp2).add hp3.isBigO
  have hA_little : (fun t : ℝ ↦
      (1 + v t) ^ (-(1 + 1 / ν)) - 1 +
        ((1 + ν) / ν ^ 3) * (Real.log (lambdaFn ν L (1 - s) * ν * t + 1) / t)) =o[atTop]
      fun t : ℝ ↦ Real.log t / t := by
    have h_tay := (rpow_one_add_comp_isLittleO hv0 (-(1 + 1 / ν))).trans_isBigO hv_bigO
    have h_lin : (fun t : ℝ ↦
        (-(1 + 1 / ν)) * v t +
          ((1 + ν) / ν ^ 3) * (Real.log (lambdaFn ν L (1 - s) * ν * t + 1) / t)) =o[atTop]
        fun t : ℝ ↦ Real.log t / t := by
      have hlogt : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] Real.log :=
        isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
      have h_id : (fun t : ℝ ↦
          (-(1 + 1 / ν)) * v t +
            ((1 + ν) / ν ^ 3) * (Real.log (lambdaFn ν L (1 - s) * ν * t + 1) / t)) =ᶠ[atTop]
          fun t : ℝ ↦
            (-((1 + ν) / ν ^ 2)) *
              ((secondOrderDrift P δ t s -
                (1 / ν) * Real.log (lambdaFn ν L (1 - s) * ν * t + 1)) / t) +
            (-((1 + ν) / ν ^ 2) * (lambdaFn ν L (1 - s))⁻¹) * (1 / t) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp only [v]
        field_simp [hν0.ne', ht.ne']
        ring
      refine IsLittleO.congr' ?_ h_id.symm EventuallyEq.rfl
      have hq1 : (fun t : ℝ ↦
          (-((1 + ν) / ν ^ 2)) *
            ((secondOrderDrift P δ t s -
              (1 / ν) * Real.log (lambdaFn ν L (1 - s) * ν * t + 1)) / t)) =o[atTop]
          fun t : ℝ ↦ Real.log t / t :=
        (isLittleO_div_id h26_log).const_mul_left (-((1 + ν) / ν ^ 2))
      have hq2 : (fun t : ℝ ↦
          (-((1 + ν) / ν ^ 2) * (lambdaFn ν L (1 - s))⁻¹) * (1 / t)) =o[atTop]
          fun t : ℝ ↦ Real.log t / t := by
        refine (isLittleO_div_id (hlogt.const_mul_left
          (-((1 + ν) / ν ^ 2) * (lambdaFn ν L (1 - s))⁻¹))).congr' ?_ EventuallyEq.rfl
        filter_upwards with t
        ring
      exact hq1.add hq2
    refine (h_tay.add h_lin).congr' ?_ EventuallyEq.rfl
    filter_upwards with t
    ring
  have h1_div_o : (fun t : ℝ ↦ 1 / t) =o[atTop] fun t : ℝ ↦ Real.log t / t := by
    have hlogt : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] Real.log :=
      isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
    exact isLittleO_div_id hlogt
  have hA_bigO : (fun t : ℝ ↦ (1 + v t) ^ (-(1 + 1 / ν))) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    have hAlim : Tendsto (fun t : ℝ ↦ (1 + v t) ^ (-(1 + 1 / ν)))
        atTop (𝓝 ((1 + 0 : ℝ) ^ (-(1 + 1 / ν)))) :=
      ((tendsto_const_nhds.add hv0).rpow_const (p := -(1 + 1 / ν))
        (Or.inl (by norm_num : (1 + 0 : ℝ) ≠ 0)))
    rw [add_zero, Real.one_rpow] at hAlim
    exact hAlim.isBigO_one ℝ
  have hAB_little : (fun t : ℝ ↦
      (1 + v t) ^ (-(1 + 1 / ν)) * ((rL t) ^ (-(1 / ν)) - 1)) =o[atTop]
      fun t : ℝ ↦ Real.log t / t := by
    have h1 := hA_bigO.mul_isLittleO (h_B_bigO.trans_isLittleO h1_div_o)
    refine h1.congr' EventuallyEq.rfl ?_
    filter_upwards with t
    ring
  refine (hA_little.add hAB_little).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [h_exact t ht]
  ring

/-- Feller power-series Tauberian asymptotic following Theorem 3:
$$\sum_{j=1}^n \pi_j \sim \frac{1}{\Gamma(2 + \nu)} n^{1 + \nu} \mathcal{L}_\pi(n)
  \quad \text{as } n \to \infty.$$ -/
theorem HasSlowlyVaryingPGF.isEquivalent_sum_mqpInvariantCoeff
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasSlowlyVaryingPGF a ν L) :
    (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mqpInvariantCoeff a j) ~[atTop]
      fun n : ℕ ↦ (1 / Real.Gamma (2 + ν)) * (n : ℝ) ^ (1 + ν) * invariantSV L n := by
  have hν0 : 0 < ν := h.nu_pos
  let L₁ : ℝ → ℝ := fun u ↦ invariantSV L (max u 1)
  have hL₁_cont : Continuous L₁ := by
    have hL₁_eq : L₁ = fun u ↦ (L (max u 1))⁻¹ := by
      ext u; dsimp only [L₁]; rw [invariantSV_def]
    rw [hL₁_eq]
    exact (h.continuousOn_L.comp_continuous (continuous_id.max continuous_const) fun _ ↦
      le_max_right _ 1).inv₀ fun u ↦ (h.L_pos _ (le_max_right u 1)).ne'
  have hL₁_sv : IsSlowlyVarying L₁ := by
    refine h.isSlowlyVarying_L.inv.congr ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    dsimp only [L₁]; rw [invariantSV_def, max_eq_left hu]
  have htaub := hL₁_sv.isEquivalent_sum_range_of_isEquivalent_powerSeries hL₁_cont.measurable
    (ρ := 1 + ν) (C := 1) (by linarith) zero_lt_one hP.mqpInvariantCoeff_nonneg
    (fun r hr ↦ hP.summable_mqpInvariantCoeff_mul_pow hcrit
      (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩))
    (by
      rw [isEquivalent_iff_tendsto_one]
      · refine ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hr1_pos : 0 < 1 - r := sub_pos.mpr hr.2
        have hinv_ge1 : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ hr1_pos).mpr (by linarith [hr.1])
        have h_pi := h.invariantPGF_eq_one_sub_rpow_mul_invariantSV hP hcrit ⟨hr.1.le, hr.2⟩
        rw [invariantPGF_def] at h_pi
        dsimp only [Pi.div_apply, L₁, id_eq]
        rw [h_pi, one_div, max_eq_left hinv_ge1, one_mul, Real.rpow_neg hr1_pos.le]
        have hpow_ne : ((1 - r) ^ (1 + ν))⁻¹ ≠ 0 :=
          inv_ne_zero (Real.rpow_pos_of_pos hr1_pos _).ne'
        have hSV_ne : invariantSV L (1 - r)⁻¹ ≠ 0 := by
          rw [invariantSV_def]; exact inv_ne_zero (h.L_pos _ hinv_ge1).ne'
        field_simp [hpow_ne, hSV_ne]
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hr1_pos : 0 < 1 - r := sub_pos.mpr hr.2
        have hinv_ge1 : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ hr1_pos).mpr (by linarith [hr.1])
        dsimp only [L₁]
        rw [max_eq_left hinv_ge1, invariantSV_def]
        exact mul_ne_zero (mul_ne_zero one_ne_zero
          (Real.rpow_pos_of_pos hr1_pos _).ne') (inv_ne_zero (h.L_pos _ hinv_ge1).ne'))
  have hshift := htaub.comp_tendsto (tendsto_add_atTop_nat 1)
  have hsum_eq : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mqpInvariantCoeff a j) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), mqpInvariantCoeff a j := by
    ext n
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp), mqpInvariantCoeff_zero, zero_add]
  rw [hsum_eq]
  refine hshift.trans ((isEquivalent_iff_tendsto_one ?_).mpr ?_)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [invariantSV_def]
    exact mul_ne_zero (mul_ne_zero (one_div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne')
      (Real.rpow_pos_of_pos hn_pos _).ne') (inv_ne_zero (h.L_pos _ hn1).ne')
  · have h_pow_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 + ν) / (n : ℝ) ^ (1 + ν))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ (1 + ν))
          atTop (𝓝 ((1 + 0 : ℝ) ^ (1 + ν))) :=
        ((tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).rpow_const
          (p := 1 + ν) (Or.inl (by norm_num : (1 + 0 : ℝ) ≠ 0)))
      rw [add_zero, Real.one_rpow] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hdiv : (1 : ℝ) + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [Nat.cast_add, Nat.cast_one, hdiv, Real.div_rpow (by positivity) hn_pos.le]
    have h_sv_lim : Tendsto (fun n : ℕ ↦ L₁ ((n + 1 : ℕ) : ℝ) / invariantSV L n)
        atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨U, hU⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
        (hL₁_sv.tendstoUniformlyOn_div hL₁_cont.measurable zero_lt_one (b := 2))) ε hε)
      refine ⟨max 1 (Nat.ceil U), fun n hn ↦ ?_⟩
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr ((le_max_left _ _).trans hn)
      have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
      have hU_le : U ≤ n := (Nat.ceil_le.mp ((le_max_right _ _).trans hn))
      have hlam_mem : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Icc (1 : ℝ) 2 := by
        rw [Nat.cast_add, Nat.cast_one]
        refine ⟨(one_le_div hn_pos).mpr (by linarith), (div_le_iff₀ hn_pos).mpr (by linarith)⟩
      have hd := hU n hU_le (((n + 1 : ℕ) : ℝ) / (n : ℝ)) hlam_mem
      have hmul : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) = ((n + 1 : ℕ) : ℝ) :=
        div_mul_cancel₀ _ hn_pos.ne'
      rw [hmul] at hd
      have hL₁_n : L₁ (n : ℝ) = invariantSV L n := by
        dsimp only [L₁]; rw [max_eq_left hn1]
      rw [dist_comm]
      rwa [hL₁_n] at hd
    have h_tot := h_pow_lim.mul h_sv_lim
    rw [mul_one] at h_tot
    refine h_tot.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hG_ne : (1 / Real.Gamma (2 + ν)) ≠ 0 :=
      one_div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpow_ne : (n : ℝ) ^ (1 + ν) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hSV_ne : invariantSV L n ≠ 0 := by
      rw [invariantSV_def]; exact inv_ne_zero (h.L_pos _ hn1).ne'
    dsimp only [Function.comp_apply, Pi.div_apply]
    rw [show (1 + ν) + 1 = 2 + ν by ring]
    field_simp [hG_ne, hpow_ne, hSV_ne]

end TheoremThree

end Papers.arxiv_2108_12180
