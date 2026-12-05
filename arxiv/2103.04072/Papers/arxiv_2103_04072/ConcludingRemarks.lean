module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song-Liang Qiu, Qi Bao, Xiao-Yan Ma,
   Hong-Biao Jiang, "On a Conjecture Concerning the Approximates of Complete Elliptic Integral
   of the First Kind by Inverse Hyperbolic Tangent", arXiv:2103.04072,
   https://arxiv.org/abs/2103.04072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04072.MainTheorem3
public import Papers.arxiv_2103_04072.MainTheorems12

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative

/-!
# Concluding Remarks and Conditional Consequences of Conjecture 5.1

This module formalizes Section 5 (Remarks 5(ii)–(vi), `\label{Sec5}`, `\label{Bound1OfK}`,
`\label{h7}`, `\label{h8}`, `\label{Conj}`, `\label{IneqConj1}`, `\label{IneqConj2}`) of
Song-Liang Qiu, Qi Bao, Xiao-Yan Ma, and Hong-Biao Jiang (`arXiv:2103.04072`).

## Main declarations

* `Papers.«arxiv-2103.04072».strictMonoOn_funh5`,
  `Papers.«arxiv-2103.04072».image_funh5_Ioo`,
  `Papers.«arxiv-2103.04072».exists_unique_crossing_Ineq1_Ineq2`: Remark 5(ii) comparing the lower
  bounds in `\eqref{Ineq1}` and `\eqref{Ineq2}` via $h_5$.
* `Papers.«arxiv-2103.04072».strictAntiOn_funh6`,
  `Papers.«arxiv-2103.04072».image_funh6_Ioo`: Remark 5(iii) on $h_6$.
* `Papers.«arxiv-2103.04072».legendreK_bounds_of_concave_funH1`,
  `Papers.«arxiv-2103.04072».strictAntiOn_funh7`,
  `Papers.«arxiv-2103.04072».image_funh7_Ioo`,
  `Papers.«arxiv-2103.04072».funh8_pos`,
  `Papers.«arxiv-2103.04072».lower_bounds_better_than_Bound1OfK`: Remark 5(iv) comparing
  `\eqref{K-arth2}`–`\eqref{K-arth3}` against `\eqref{Bound1OfK}`.
* `Papers.«arxiv-2103.04072».exists_pos_neg_funh9`,
  `Papers.«arxiv-2103.04072».exists_neg_pos_funh10`: Remark 5(v) showing non-comparability of the
  lower and upper bounds in `\eqref{K-arth2}` and `\eqref{K-arth3}`.
* `Papers.«arxiv-2103.04072».conjecture5_1_implies_IneqConj1`,
  `Papers.«arxiv-2103.04072».conjecture5_1_implies_IneqConj2`: Remark 5(vi) deriving the
  improved double inequalities `\eqref{IneqConj1}` and `\eqref{IneqConj2}` conditionally from
  `Conjecture5_1`.

## Source correspondence

* `main.tex` (`arXiv:2103.04072`), Section `\ref{Sec5}`,
  lines 954–1070.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Finset Set TauCeti.Real
open scoped Nat Topology

/-! ### Remark 5(ii): Comparison of Lower Bounds in `\eqref{Ineq1}` and `\eqref{Ineq2}` -/

private lemma strictMonoOn_artanh_div_sec5 :
    StrictMonoOn (fun r ↦ Real.artanh r / r) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ fun r hr0 ↦ ?_
  · intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    exact ((Real.continuousAt_artanh hr').div continuousAt_id hr.1.ne').continuousWithinAt
  · rw [interior_Ioo] at hr0
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr0.1], hr0.2⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr0.1, hr0.2]
    have hd : HasDerivAt (fun r : ℝ ↦ Real.artanh r / r)
        (((1 - r ^ 2)⁻¹ * r - Real.artanh r * 1) / r ^ 2) r :=
      (Real.hasDerivAt_artanh hr').div (hasDerivAt_id' r) hr0.1.ne'
    rw [hd.deriv]
    have hnum : (1 - r ^ 2)⁻¹ * r - Real.artanh r * 1 =
        (r - (1 - r ^ 2) * Real.artanh r) / (1 - r ^ 2) := by
      field_simp [h1r.ne']
    rw [hnum]
    exact div_pos (div_pos (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr0)) h1r)
      (sq_pos_of_pos hr0.1)

private lemma tendsto_artanh_nhdsLT_one_sec5 :
    Tendsto Real.artanh (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have h1mr : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      norm_num at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with r hr
      exact sub_pos.mpr hr.2
  have hlog := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1mr)
  have hhalf : Tendsto (fun r : ℝ ↦ 1 / 2 * Real.log (1 - r)⁻¹) (𝓝[<] 1) atTop :=
    hlog.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hhalf
  filter_upwards [hmem] with r hr
  rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩]
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hle : (1 - r)⁻¹ ≤ (1 + r) / (1 - r) := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [hr.1]) h1r.le
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (inv_pos.mpr h1r) hle) (by norm_num)

private lemma tendsto_artanh_div_nhdsLT_one_sec5 :
    Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[<] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_artanh_nhdsLT_one_sec5
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [le_div_iff₀ hr.1]
  nlinarith [Real.artanh_pos hr, hr.2]

/-- Remark 5(ii): $h_5(r) = \frac{2}{\pi}(\mathrm{arth}\,r / r)^{79/320}$ is strictly increasing
on $(0, 1)$. -/
theorem strictMonoOn_funh5 : StrictMonoOn funh5 (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [funh5_def, funh5_def]
  refine mul_lt_mul_of_pos_left ?_ (div_pos two_pos Real.pi_pos)
  exact Real.rpow_lt_rpow (div_pos (Real.artanh_pos hr) hr.1).le
    (strictMonoOn_artanh_div_sec5 hr hs hrs) (by norm_num)

private lemma tendsto_funh5_nhdsGT_zero : Tendsto funh5 (𝓝[>] 0) (𝓝 (2 / Real.pi)) := by
  have hsub0 : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hu ↦ ne_of_gt hu
  have hart : Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_artanh_div_nhdsNE_zero.mono_left (nhdsWithin_mono 0 hsub0)
  have hrpow : Tendsto (fun r : ℝ ↦ (Real.artanh r / r) ^ (79 / 320 : ℝ)) (𝓝[>] 0)
      (𝓝 ((1 : ℝ) ^ (79 / 320 : ℝ))) :=
    hart.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hrpow
  have hmul := hrpow.const_mul (2 / Real.pi)
  rw [mul_one] at hmul
  exact hmul

private lemma tendsto_funh5_nhdsLT_one : Tendsto funh5 (𝓝[<] 1) atTop := by
  have hrpow : Tendsto (fun r : ℝ ↦ (Real.artanh r / r) ^ (79 / 320 : ℝ)) (𝓝[<] 1) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 79 / 320)).comp tendsto_artanh_div_nhdsLT_one_sec5
  exact hrpow.const_mul_atTop (div_pos two_pos Real.pi_pos)

/-- Remark 5(ii): $h_5$ maps $(0, 1)$ onto $(2/\pi, \infty)$. -/
theorem image_funh5_Ioo : funh5 '' Ioo 0 1 = Set.Ioi (2 / Real.pi) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one strictMonoOn_funh5 ?_
    tendsto_funh5_nhdsGT_zero tendsto_funh5_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hq : ContinuousAt (fun t : ℝ ↦ Real.artanh t / t) r :=
    (Real.continuousAt_artanh hr').div continuousAt_id hr.1.ne'
  have hq_pos : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
  exact (continuousAt_const.mul (hq.rpow_const (Or.inl hq_pos.ne'))).continuousWithinAt

/-- Remark 5(ii): there exists a unique $r_0 \in (0, 1)$ satisfying
$\mathrm{arth}\,r_0 / r_0 = (\pi/2)^{320/79}$ such that the lower bound of `\eqref{Ineq1}`
strictly exceeds the lower bound of `\eqref{Ineq2}` on $(0, r_0)$ and vice versa on $(r_0, 1)$. -/
theorem exists_unique_crossing_Ineq1_Ineq2 :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1,
      Real.artanh r₀ / r₀ = (Real.pi / 2) ^ (320 / 79 : ℝ) ∧
      (∀ r ∈ Ioo 0 r₀,
        (Real.pi / 2) ^ (1 - r ^ 2) * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4) <
          Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 320)) ∧
      (∀ r ∈ Ioo r₀ 1,
        Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 320) <
          (Real.pi / 2) ^ (1 - r ^ 2) * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4)) := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioi (2 / Real.pi) := by
    rw [Set.mem_Ioi, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  rw [← image_funh5_Ioo] at h1_mem
  rcases h1_mem with ⟨r₀, hr₀, hr₀_eq⟩
  have hfunh5_iff : ∀ r ∈ Ioo (0 : ℝ) 1,
      funh5 r = 1 ↔ Real.artanh r / r = (Real.pi / 2) ^ (320 / 79 : ℝ) := by
    intro r hr
    have hq_nn : 0 ≤ Real.artanh r / r := (div_pos (Real.artanh_pos hr) hr.1).le
    rw [funh5_def]
    constructor
    · intro h
      have h1 : (Real.artanh r / r) ^ (79 / 320 : ℝ) = Real.pi / 2 := by
        have h' : 2 / Real.pi * (Real.artanh r / r) ^ (79 / 320 : ℝ) = 1 := h
        field_simp [Real.pi_ne_zero] at h' ⊢
        linarith
      calc
        Real.artanh r / r = ((Real.artanh r / r) ^ (79 / 320 : ℝ)) ^ (320 / 79 : ℝ) := by
          rw [← Real.rpow_mul hq_nn]; norm_num
        _ = (Real.pi / 2) ^ (320 / 79 : ℝ) := by rw [h1]
    · intro h
      rw [h, ← Real.rpow_mul Real.pi_div_two_pos.le]
      norm_num
  have hlog_cmp : ∀ r ∈ Ioo (0 : ℝ) 1,
      (Real.pi / 2) ^ (1 - r ^ 2) * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4) <
        Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 320) ↔ funh5 r < 1 := by
    intro r hr
    have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
    have hq : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
    have hlhs_pos : 0 < (Real.pi / 2) ^ (1 - r ^ 2) * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4) :=
      mul_pos (Real.rpow_pos_of_pos hpi2 _) (Real.rpow_pos_of_pos hq _)
    have hrhs_pos : 0 < Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 320) :=
      mul_pos hpi2 (Real.rpow_pos_of_pos hq _)
    have h5_pos : 0 < funh5 r := by
      rw [funh5_def]; exact mul_pos (div_pos two_pos Real.pi_pos) (Real.rpow_pos_of_pos hq _)
    rw [← Real.log_lt_log_iff hlhs_pos hrhs_pos, ← Real.log_lt_log_iff h5_pos one_pos,
      Real.log_one, Real.log_mul (Real.rpow_pos_of_pos hpi2 _).ne' (Real.rpow_pos_of_pos hq _).ne',
      Real.log_mul hpi2.ne' (Real.rpow_pos_of_pos hq _).ne',
      Real.log_rpow hpi2, Real.log_rpow hq, Real.log_rpow hq,
      funh5_def, Real.log_mul (div_pos two_pos Real.pi_pos).ne' (Real.rpow_pos_of_pos hq _).ne',
      Real.log_rpow hq]
    have hlog_inv : Real.log (2 / Real.pi) = -Real.log (Real.pi / 2) := by
      have heq : 2 / Real.pi = (Real.pi / 2)⁻¹ := by field_simp [Real.pi_ne_zero]
      rw [heq, Real.log_inv]
    rw [hlog_inv]
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
    have hfactor :
        ((1 - r ^ 2) * Real.log (Real.pi / 2) +
            (3 / 4 + r ^ 2 / 4) * Real.log (Real.artanh r / r)) -
          (Real.log (Real.pi / 2) + (3 / 4 + r ^ 2 / 320) * Real.log (Real.artanh r / r)) =
        r ^ 2 * (-Real.log (Real.pi / 2) + 79 / 320 * Real.log (Real.artanh r / r)) := by ring
    constructor
    · intro hlt
      have hsub :
          ((1 - r ^ 2) * Real.log (Real.pi / 2) +
              (3 / 4 + r ^ 2 / 4) * Real.log (Real.artanh r / r)) -
            (Real.log (Real.pi / 2) +
              (3 / 4 + r ^ 2 / 320) * Real.log (Real.artanh r / r)) < 0 :=
        sub_neg.mpr hlt
      rw [hfactor] at hsub
      exact (mul_neg_iff.mp hsub).resolve_right (fun h ↦ by linarith [h.1]) |>.2
    · intro hneg
      have hmul_neg :
          r ^ 2 * (-Real.log (Real.pi / 2) + 79 / 320 * Real.log (Real.artanh r / r)) < 0 :=
        mul_neg_of_pos_of_neg hr2_pos hneg
      linarith [hfactor, hmul_neg]
  have hlog_cmp' : ∀ r ∈ Ioo (0 : ℝ) 1,
      Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 320) <
        (Real.pi / 2) ^ (1 - r ^ 2) * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4) ↔ 1 < funh5 r := by
    intro r hr
    have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
    have hq : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
    have hlhs_pos : 0 < (Real.pi / 2) ^ (1 - r ^ 2) * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4) :=
      mul_pos (Real.rpow_pos_of_pos hpi2 _) (Real.rpow_pos_of_pos hq _)
    have hrhs_pos : 0 < Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 320) :=
      mul_pos hpi2 (Real.rpow_pos_of_pos hq _)
    have h5_pos : 0 < funh5 r := by
      rw [funh5_def]; exact mul_pos (div_pos two_pos Real.pi_pos) (Real.rpow_pos_of_pos hq _)
    rw [← Real.log_lt_log_iff hrhs_pos hlhs_pos, ← Real.log_lt_log_iff one_pos h5_pos,
      Real.log_one, Real.log_mul (Real.rpow_pos_of_pos hpi2 _).ne' (Real.rpow_pos_of_pos hq _).ne',
      Real.log_mul hpi2.ne' (Real.rpow_pos_of_pos hq _).ne',
      Real.log_rpow hpi2, Real.log_rpow hq, Real.log_rpow hq,
      funh5_def, Real.log_mul (div_pos two_pos Real.pi_pos).ne' (Real.rpow_pos_of_pos hq _).ne',
      Real.log_rpow hq]
    have hlog_inv : Real.log (2 / Real.pi) = -Real.log (Real.pi / 2) := by
      have heq : 2 / Real.pi = (Real.pi / 2)⁻¹ := by field_simp [Real.pi_ne_zero]
      rw [heq, Real.log_inv]
    rw [hlog_inv]
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
    have hfactor :
        ((1 - r ^ 2) * Real.log (Real.pi / 2) +
            (3 / 4 + r ^ 2 / 4) * Real.log (Real.artanh r / r)) -
          (Real.log (Real.pi / 2) + (3 / 4 + r ^ 2 / 320) * Real.log (Real.artanh r / r)) =
        r ^ 2 * (-Real.log (Real.pi / 2) + 79 / 320 * Real.log (Real.artanh r / r)) := by ring
    constructor
    · intro hlt
      have hsub :
          0 < ((1 - r ^ 2) * Real.log (Real.pi / 2) +
              (3 / 4 + r ^ 2 / 4) * Real.log (Real.artanh r / r)) -
            (Real.log (Real.pi / 2) +
              (3 / 4 + r ^ 2 / 320) * Real.log (Real.artanh r / r)) :=
        sub_pos.mpr hlt
      rw [hfactor] at hsub
      exact (mul_pos_iff.mp hsub).resolve_right (fun h ↦ by linarith [h.1]) |>.2
    · intro hpos
      have hmul_pos :
          0 < r ^ 2 * (-Real.log (Real.pi / 2) + 79 / 320 * Real.log (Real.artanh r / r)) :=
        mul_pos hr2_pos hpos
      linarith [hfactor, hmul_pos]
  refine ⟨r₀, ⟨hr₀, (hfunh5_iff r₀ hr₀).mp hr₀_eq, ?_, ?_⟩, ?_⟩
  · intro r hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hr₀.2⟩
    refine (hlog_cmp r hr').mpr ?_
    rw [← hr₀_eq]
    exact strictMonoOn_funh5 hr' hr₀ hr.2
  · intro r hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr₀.1.trans hr.1, hr.2⟩
    refine (hlog_cmp' r hr').mpr ?_
    rw [← hr₀_eq]
    exact strictMonoOn_funh5 hr₀ hr' hr.1
  · rintro r ⟨hr, hr_eq, _, _⟩
    exact strictMonoOn_funh5.injOn hr hr₀ (((hfunh5_iff r hr).mpr hr_eq).trans hr₀_eq.symm)

/-! ### Remark 5(iii): Monotonicity and Range of $h_6$ -/

private lemma funh6_eq_pi_div_two_sub {r : ℝ} (hr : r ≠ 0) :
    funh6 r = Real.pi / 2 - r ^ 6 * funH4 r := by
  rw [funh6_def, funH4_def]
  field_simp [pow_ne_zero 6 hr]
  ring

/-- Remark 5(iii): $h_6(r) = \frac{r\mathscr{K}(r)}{\mathrm{arth}\,r} + \frac{\pi}{24}r^2 +
\frac{91\pi}{5760}r^4$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_funh6 : StrictAntiOn funh6 (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [funh6_eq_pi_div_two_sub hr.1.ne', funh6_eq_pi_div_two_sub hs.1.ne']
  have hr4 : funH4 r ∈ Ioo (871 * Real.pi / 96768) (2549 * Real.pi / 5760 - 1) := by
    rw [← image_funH4_Ioo]; exact ⟨r, hr, rfl⟩
  have hpow : r ^ 6 < s ^ 6 := pow_lt_pow_left₀ hrs hr.1.le (by decide)
  have hmul := mul_lt_mul'' hpow (strictMonoOn_funH4 hr hs hrs) (pow_nonneg hr.1.le 6)
    (lt_trans (by positivity) hr4.1).le
  linarith

/-- Remark 5(iii): $h_6$ maps $(0, 1)$ onto $(1 + 331\pi/5760, \pi/2)$. -/
theorem image_funh6_Ioo :
    funh6 '' Ioo 0 1 = Ioo (1 + 331 * Real.pi / 5760) (Real.pi / 2) := by
  refine image_Ioo_of_strictAntiOn_of_tendsto zero_lt_one strictAntiOn_funh6 ?_ ?_ ?_
  · intro r hr
    have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hh1 : ContinuousAt (fun t : ℝ ↦ t * legendreK t / Real.artanh t) r :=
      (continuousAt_id.mul ((hasDerivAt_legendreK hr1).continuousAt)).div
        (Real.continuousAt_artanh hr') (Real.artanh_pos hr).ne'
    have heq : funh6 = fun t : ℝ ↦
        t * legendreK t / Real.artanh t + Real.pi / 24 * t ^ 2 + 91 * Real.pi / 5760 * t ^ 4 := by
      ext t; exact funh6_def t
    rw [heq]
    exact ((hh1.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
      (continuousAt_const.mul (continuousAt_id.pow 4))).continuousWithinAt
  · have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
    have hp6 : Tendsto (fun r : ℝ ↦ r ^ 6) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 6)) :=
      ((continuous_id.pow 6).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_pow (by decide)] at hp6
    have hprod := hp6.mul tendsto_funH4_nhdsGT_zero
    rw [zero_mul] at hprod
    have hsub := (tendsto_const_nhds (x := Real.pi / 2)).sub hprod
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hmem] with r hr
    exact (funh6_eq_pi_div_two_sub hr.1.ne').symm
  · have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
    have hp6 : Tendsto (fun r : ℝ ↦ r ^ 6) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ 6)) :=
      ((continuous_id.pow 6).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow] at hp6
    have hprod := hp6.mul tendsto_funH4_nhdsLT_one
    rw [one_mul] at hprod
    have hsub := (tendsto_const_nhds (x := Real.pi / 2)).sub hprod
    have hval : Real.pi / 2 - (2549 * Real.pi / 5760 - 1) = 1 + 331 * Real.pi / 5760 := by ring
    rw [hval] at hsub
    refine hsub.congr' ?_
    filter_upwards [hmem] with r hr
    exact (funh6_eq_pi_div_two_sub hr.1.ne').symm

/-! ### Remark 5(iv): Comparison with `\eqref{Bound1OfK}` -/

private lemma funH1_ge_secant {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r) * (Real.pi / 2) + r ≤ funH1 r := by
  have h1 : ∀ s ∈ Ioo (0 : ℝ) r,
      (1 - r) / (1 - s) * funH1 s + (r - s) / (1 - s) ≤ funH1 r := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2, hr.2]
    have hlim : Tendsto (fun t : ℝ ↦ (t - r) / (t - s) * funH1 s + (r - s) / (t - s) * funH1 t)
        (𝓝[<] 1) (𝓝 ((1 - r) / (1 - s) * funH1 s + (r - s) / (1 - s) * 1)) := by
      have ht1 : Tendsto (fun t : ℝ ↦ (t - r) / (t - s)) (𝓝[<] 1) (𝓝 ((1 - r) / (1 - s))) := by
        have hc : ContinuousAt (fun t : ℝ ↦ (t - r) / (t - s)) 1 :=
          (continuousAt_id.sub continuousAt_const).div
            (continuousAt_id.sub continuousAt_const) h1s.ne'
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun t : ℝ ↦ (r - s) / (t - s)) (𝓝[<] 1) (𝓝 ((r - s) / (1 - s))) := by
        have hc : ContinuousAt (fun t : ℝ ↦ (r - s) / (t - s)) 1 :=
          continuousAt_const.div (continuousAt_id.sub continuousAt_const) h1s.ne'
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      exact (ht1.mul_const (funH1 s)).add (ht2.mul tendsto_funH1_nhdsLT_one)
    rw [mul_one] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hr.2⟩
    have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans ht.1, ht.2⟩
    have hts : 0 < t - s := by linarith [hs.2, ht.1]
    have ha : 0 ≤ (t - r) / (t - s) := div_nonneg (by linarith [ht.1]) hts.le
    have hb : 0 ≤ (r - s) / (t - s) := div_nonneg (by linarith [hs.2]) hts.le
    have hab : (t - r) / (t - s) + (r - s) / (t - s) = 1 := by
      field_simp [hts.ne']; ring
    have hcomb : (t - r) / (t - s) * s + (r - s) / (t - s) * t = r := by
      field_simp [hts.ne']; ring
    have hconc := concaveOn_funH1.2 hs_mem ht_mem ha hb hab
    simpa only [hcomb, smul_eq_mul] using hconc
  have hlim0 : Tendsto (fun s : ℝ ↦ (1 - r) / (1 - s) * funH1 s + (r - s) / (1 - s))
      (𝓝[>] 0) (𝓝 ((1 - r) / (1 - (0 : ℝ)) * (Real.pi / 2) + (r - (0 : ℝ)) / (1 - (0 : ℝ)))) := by
    have hs1 : Tendsto (fun s : ℝ ↦ (1 - r) / (1 - s)) (𝓝[>] 0) (𝓝 ((1 - r) / (1 - (0 : ℝ)))) := by
      have hc : ContinuousAt (fun s : ℝ ↦ (1 - r) / (1 - s)) 0 :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hs2 : Tendsto (fun s : ℝ ↦ (r - s) / (1 - s)) (𝓝[>] 0)
        (𝓝 ((r - (0 : ℝ)) / (1 - (0 : ℝ)))) := by
      have hc : ContinuousAt (fun s : ℝ ↦ (r - s) / (1 - s)) 0 :=
        (continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (by norm_num)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (hs1.mul tendsto_funH1_nhdsGT_zero).add hs2
  simp only [sub_zero, div_one] at hlim0
  refine le_of_tendsto hlim0 ?_
  filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
  exact h1 s hs

/-- Remark 5(iv), equation `\eqref{Bound1OfK}`: for all $r \in (0, 1)$,
$$\left[1 - \left(1 - \frac{2}{\pi}\right)r\right]\frac{\mathrm{arth}\,r}{r} <
\frac{2}{\pi}\mathscr{K}(r) < \frac{\mathrm{arth}\,r}{r}.$$ -/
theorem legendreK_bounds_of_concave_funH1 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - (1 - 2 / Real.pi) * r) * (Real.artanh r / r) < 2 / Real.pi * legendreK r ∧
      2 / Real.pi * legendreK r < Real.artanh r / r := by
  have hh1_mem : funH1 r ∈ Ioo 1 (Real.pi / 2) := by
    rw [← image_funH1_Ioo]; exact ⟨r, hr, rfl⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hart_pos : 0 < Real.artanh r := Real.artanh_pos hr
  have hr_pos : 0 < r := hr.1
  constructor
  · let m : ℝ := r / 2
    have hm0 : 0 < m := by dsimp only [m]; linarith
    have hmr : m < r := by dsimp only [m]; linarith
    have hm1 : m < 1 := hmr.trans hr.2
    have hm_mem : m ∈ Ioo (0 : ℝ) 1 := ⟨hm0, hm1⟩
    have hm_ge := funH1_ge_secant hm_mem
    have h1m : 0 < 1 - m := by linarith
    have hstrict : (1 - r) / (1 - m) * funH1 m + (r - m) / (1 - m) < funH1 r := by
      have hlim : Tendsto (fun t : ℝ ↦ (t - r) / (t - m) * funH1 m + (r - m) / (t - m) * funH1 t)
          (𝓝[<] 1) (𝓝 ((1 - r) / (1 - m) * funH1 m + (r - m) / (1 - m) * 1)) := by
        have ht1 : Tendsto (fun t : ℝ ↦ (t - r) / (t - m)) (𝓝[<] 1) (𝓝 ((1 - r) / (1 - m))) := by
          have hc : ContinuousAt (fun t : ℝ ↦ (t - r) / (t - m)) 1 :=
            (continuousAt_id.sub continuousAt_const).div
              (continuousAt_id.sub continuousAt_const) h1m.ne'
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (fun t : ℝ ↦ (r - m) / (t - m)) (𝓝[<] 1) (𝓝 ((r - m) / (1 - m))) := by
          have hc : ContinuousAt (fun t : ℝ ↦ (r - m) / (t - m)) 1 :=
            continuousAt_const.div (continuousAt_id.sub continuousAt_const) h1m.ne'
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        exact (ht1.mul_const (funH1 m)).add (ht2.mul tendsto_funH1_nhdsLT_one)
      rw [mul_one] at hlim
      let ht0 : ℝ := (r + 1) / 2
      have hrt0 : r < ht0 := by dsimp only [ht0]; linarith [hr.2]
      have ht01 : ht0 < 1 := by dsimp only [ht0]; linarith [hr.2]
      have ht0_mem : ht0 ∈ Ioo (0 : ℝ) 1 := ⟨hr_pos.trans hrt0, ht01⟩
      have hmt0 : 0 < ht0 - m := by linarith
      have ha : 0 < (ht0 - r) / (ht0 - m) := div_pos (by linarith) hmt0
      have hb : 0 < (r - m) / (ht0 - m) := div_pos (by linarith) hmt0
      have hab : (ht0 - r) / (ht0 - m) + (r - m) / (ht0 - m) = 1 := by
        field_simp [hmt0.ne']; ring
      have hcomb : (ht0 - r) / (ht0 - m) * m + (r - m) / (ht0 - m) * ht0 = r := by
        field_simp [hmt0.ne']; ring
      have hsc := strictConcaveOn_funH1.2 hm_mem ht0_mem (by linarith) ha hb hab
      simp only [smul_eq_mul, hcomb] at hsc
      have hle_lim : (1 - r) / (1 - m) * funH1 m + (r - m) / (1 - m) ≤
          (ht0 - r) / (ht0 - m) * funH1 m + (r - m) / (ht0 - m) * funH1 ht0 := by
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht01] with t ht
        have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨hr_pos.trans (hrt0.trans ht.1), ht.2⟩
        have htm : 0 < t - m := by linarith [ht.1]
        have ha' : 0 ≤ (t - ht0) / (t - m) := div_nonneg (by linarith [ht.1]) htm.le
        have hb' : 0 ≤ (ht0 - m) / (t - m) := div_nonneg (by linarith) htm.le
        have hab' : (t - ht0) / (t - m) + (ht0 - m) / (t - m) = 1 := by
          field_simp [htm.ne']; ring
        have hcomb' : (t - ht0) / (t - m) * m + (ht0 - m) / (t - m) * t = ht0 := by
          field_simp [htm.ne']; ring
        have hc' := concaveOn_funH1.2 hm_mem ht_mem ha' hb' hab'
        simp only [smul_eq_mul, hcomb'] at hc'
        have hmul_c := mul_le_mul_of_nonneg_left hc' hb.le
        have halg : (ht0 - r) / (ht0 - m) * funH1 m +
            (r - m) / (ht0 - m) * ((t - ht0) / (t - m) * funH1 m +
              (ht0 - m) / (t - m) * funH1 t) =
            (t - r) / (t - m) * funH1 m + (r - m) / (t - m) * funH1 t := by
          field_simp [hmt0.ne', htm.ne']; ring
        linarith
      exact hle_lim.trans_lt hsc
    have hsec_eq : (1 - r) / (1 - m) * ((1 - m) * (Real.pi / 2) + m) + (r - m) / (1 - m) =
        (1 - r) * (Real.pi / 2) + r := by
      field_simp [h1m.ne']; ring
    have hcoeff_nn : 0 ≤ (1 - r) / (1 - m) := div_nonneg (by linarith [hr.2]) h1m.le
    have hlow_h1 : (1 - r) * (Real.pi / 2) + r < funH1 r := by
      have hmul := mul_le_mul_of_nonneg_left hm_ge hcoeff_nn
      linarith
    rw [funH1_def] at hlow_h1
    have h1 : ((1 - r) * (Real.pi / 2) + r) * (2 * Real.artanh r / (Real.pi * r)) <
        (r * legendreK r / Real.artanh r) * (2 * Real.artanh r / (Real.pi * r)) :=
      mul_lt_mul_of_pos_right hlow_h1 (by positivity)
    have hlhs : ((1 - r) * (Real.pi / 2) + r) * (2 * Real.artanh r / (Real.pi * r)) =
        (1 - (1 - 2 / Real.pi) * r) * (Real.artanh r / r) := by
      field_simp [hpi_pos.ne', hr_pos.ne']; ring
    have hrhs : (r * legendreK r / Real.artanh r) * (2 * Real.artanh r / (Real.pi * r)) =
        2 / Real.pi * legendreK r := by
      field_simp [hpi_pos.ne', hr_pos.ne', hart_pos.ne']
    linarith
  · have hup := hh1_mem.2
    rw [funH1_def, div_lt_iff₀ hart_pos] at hup
    have h1 : (r * legendreK r) * (2 / (Real.pi * r)) <
        (Real.pi / 2 * Real.artanh r) * (2 / (Real.pi * r)) :=
      mul_lt_mul_of_pos_right hup (by positivity)
    have hlhs : (r * legendreK r) * (2 / (Real.pi * r)) = 2 / Real.pi * legendreK r := by
      field_simp [hpi_pos.ne', hr_pos.ne']
    have hrhs : (Real.pi / 2 * Real.artanh r) * (2 / (Real.pi * r)) = Real.artanh r / r := by
      field_simp [hpi_pos.ne', hr_pos.ne']
    linarith

private lemma funh7_eq_poly {r : ℝ} (hr : r ≠ 0) :
    funh7 r = 1 - 2 / Real.pi - 1 / 12 * r - 91 / 2880 * r ^ 3 - constAlpha * r ^ 5 := by
  rw [funh7_def, polyP3_def]
  field_simp [hr]
  ring

private lemma constAlpha_pos : 0 < constAlpha := by
  rw [constAlpha_def]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hinv : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left two_pos (by norm_num) hpi
  linarith

/-- Remark 5(iv), equation `\eqref{h7}`: $h_7$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_funh7 : StrictAntiOn funh7 (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [funh7_eq_poly hr.1.ne', funh7_eq_poly hs.1.ne']
  have h3 : r ^ 3 < s ^ 3 := pow_lt_pow_left₀ hrs hr.1.le (by decide)
  have h5 : r ^ 5 < s ^ 5 := pow_lt_pow_left₀ hrs hr.1.le (by decide)
  have ha5 : constAlpha * r ^ 5 < constAlpha * s ^ 5 := mul_lt_mul_of_pos_left h5 constAlpha_pos
  linarith

/-- Remark 5(iv): $h_7$ maps $(0, 1)$ onto $(0, 1 - 2/\pi)$. -/
theorem image_funh7_Ioo : funh7 '' Ioo 0 1 = Ioo 0 (1 - 2 / Real.pi) := by
  have heq : EqOn funh7
      (fun t : ℝ ↦ 1 - 2 / Real.pi - 1 / 12 * t - 91 / 2880 * t ^ 3 - constAlpha * t ^ 5)
      (Ioo 0 1) := fun t ht ↦ funh7_eq_poly ht.1.ne'
  have hcont : Continuous
      (fun t : ℝ ↦ 1 - 2 / Real.pi - 1 / 12 * t - 91 / 2880 * t ^ 3 - constAlpha * t ^ 5) := by
    fun_prop
  refine image_Ioo_of_strictAntiOn_of_tendsto zero_lt_one strictAntiOn_funh7
    (fun r hr ↦ (hcont.continuousAt.congr (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds hr) fun t ht ↦ (heq ht).symm)).continuousWithinAt) ?_ ?_
  · have ht := (hcont.tendsto 0).mono_left (@nhdsWithin_le_nhds ℝ _ 0 (Set.Ioi 0))
    have hval : 1 - 2 / Real.pi - 1 / 12 * (0 : ℝ) - 91 / 2880 * (0 : ℝ) ^ 3 -
        constAlpha * (0 : ℝ) ^ 5 = 1 - 2 / Real.pi := by ring
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (heq ht).symm
  · have ht := (hcont.tendsto 1).mono_left (@nhdsWithin_le_nhds ℝ _ 1 (Set.Iio 1))
    have hval : 1 - 2 / Real.pi - 1 / 12 * (1 : ℝ) - 91 / 2880 * (1 : ℝ) ^ 3 -
        constAlpha * (1 : ℝ) ^ 5 = 0 := by
      rw [constAlpha_def]; ring
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact (heq ht).symm

/-- Remark 5(iv), equation `\eqref{h8}`: $h_8(r) > 0$ for all $r \in (0, 1)$. -/
theorem funh8_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < funh8 r := by
  have hr_pos : 0 < r := hr.1
  have hid : funh8 r =
      1 / (4 * r) * (1 - (1 - r) * Real.artanh r / r) +
        (3 / 4 - 2 / Real.pi) * (1 - r ^ 3) * (Real.artanh r / r) := by
    rw [funh8_def, constDelta_def]
    field_simp [hr_pos.ne', Real.pi_ne_zero]
    ring
  rw [hid]
  have h1r_art : (1 - r) * Real.artanh r / r < 1 := by
    have h1 : (1 - r ^ 2) * Real.artanh r < r := one_sub_sq_mul_artanh_lt_self hr
    have h1pr : 1 < 1 + r := by linarith
    have hart_pos : 0 < Real.artanh r := Real.artanh_pos hr
    have h2 : (1 - r) * Real.artanh r < r := by
      have heq : (1 - r ^ 2) * Real.artanh r = (1 + r) * ((1 - r) * Real.artanh r) := by ring
      nlinarith
    exact (div_lt_one hr_pos).mpr h2
  have hpi_pos : 0 < 3 / 4 - 2 / Real.pi := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hinv : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left two_pos (by norm_num) hpi
    linarith
  have hr3 : 0 < 1 - r ^ 3 := by nlinarith [sq_pos_of_pos hr_pos, hr.2]
  have hq_pos : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr_pos
  exact add_pos (mul_pos (by positivity) (sub_pos.mpr h1r_art))
    (mul_pos (mul_pos hpi_pos hr3) hq_pos)

/-- Remark 5(iv): both lower bounds of $\frac{2}{\pi}\mathscr{K}(r)$ in `\eqref{K-arth2}` and
`\eqref{K-arth3}` are strictly sharper than the lower bound in `\eqref{Bound1OfK}` on $(0, 1)$. -/
theorem lower_bounds_better_than_Bound1OfK {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - (1 - 2 / Real.pi) * r) * (Real.artanh r / r) <
      (polyP3 r - constAlpha * r ^ 6) * (Real.artanh r / r) ∧
    (1 - (1 - 2 / Real.pi) * r) * (Real.artanh r / r) <
      1 / 4 + 3 / 4 * (1 - constDelta * r ^ 4) * (Real.artanh r / r) := by
  have h7 : funh7 r ∈ Ioo 0 (1 - 2 / Real.pi) := by
    rw [← image_funh7_Ioo]; exact ⟨r, hr, rfl⟩
  have h7_pos := h7.1
  rw [funh7_def, div_pos_iff_of_pos_right hr.1] at h7_pos
  have h8 := funh8_pos hr
  rw [funh8_def, div_pos_iff_of_pos_right hr.1] at h8
  exact ⟨mul_lt_mul_of_pos_right (by linarith) (div_pos (Real.artanh_pos hr) hr.1), by linarith⟩

/-! ### Remark 5(v): Non-Comparability of Bounds in `\eqref{K-arth2}` and `\eqref{K-arth3}` -/

private lemma artanh_div_bounds_small {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    1 + r ^ 2 / 3 + r ^ 4 / 5 < Real.artanh r / r ∧
    Real.artanh r / r < 1 + r ^ 2 / 3 + r ^ 4 / 5 + r ^ 6 / (7 * (1 - r ^ 2)) := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r2 : 0 < 1 - r ^ 2 := by linarith
  have hsum := hasSum_artanh_div hr' hr.1.ne'
  have hshift := (hasSum_nat_add_iff' 3).mpr hsum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hshift
  norm_num at hshift
  constructor
  · have hle := hshift.summable.le_tsum 0 fun n _ ↦ by
      have : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact div_nonneg (pow_nonneg hr.1.le _) (by linarith)
    rw [hshift.tsum_eq] at hle
    simp only [CharP.cast_eq_zero, zero_add] at hle
    have h6 : 0 < r ^ 6 := pow_pos hr.1 6
    linarith
  · have hgeom : HasSum (fun n : ℕ ↦ (r ^ 6 / 7) * (r ^ 2) ^ n)
        (r ^ 6 / (7 * (1 - r ^ 2))) := by
      have hg := (hasSum_geometric_of_lt_one (sq_nonneg r) hr2_lt).mul_left (r ^ 6 / 7)
      convert hg using 1
      field_simp [h1r2.ne']
    have htail : Real.artanh r / r - (1 + r ^ 2 / 3 + r ^ 4 / 5) < r ^ 6 / (7 * (1 - r ^ 2)) := by
      rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
      refine hshift.summable.tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_ hgeom.summable
      · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hpow : r ^ (2 * (n + 3)) = r ^ 6 * (r ^ 2) ^ n := by
          rw [show 2 * (n + 3) = 6 + 2 * n by omega, pow_add, pow_mul]
        rw [hpow]
        have heq : r ^ 6 * (r ^ 2) ^ n / (2 * (n + 3 : ℝ) + 1) =
            (r ^ 6 / (2 * n + 7)) * (r ^ 2) ^ n := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
          (pow_nonneg (sq_nonneg r) n)
      · have hpow : r ^ (2 * (1 + 3)) = r ^ 6 * (r ^ 2) ^ 1 := by ring
        rw [hpow]
        have h1 : r ^ 6 * (r ^ 2) ^ 1 / (2 * (((1 : ℕ) : ℝ) + 3) + 1) =
            (r ^ 6 / 9) * (r ^ 2) ^ 1 := by norm_num; ring
        rw [h1]
        exact mul_lt_mul_of_pos_right
          (div_lt_div_of_pos_left (pow_pos hr.1 6) (by norm_num) (by norm_num))
          (pow_pos (sq_pos_of_pos hr.1) 1)
    linarith

private lemma tendsto_funh9_nhdsLT_one : Tendsto funh9 (𝓝[<] 1) (𝓝 (-1 / 4)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hpoly : Tendsto (fun r : ℝ ↦ 1 / 4 + 1 / 6 * r ^ 2 + constAlpha * r ^ 4)
      (𝓝[<] 1) (𝓝 (1 / 4 + 1 / 6 + constAlpha)) := by
    have hc : Continuous (fun r : ℝ ↦ 1 / 4 + 1 / 6 * r ^ 2 + constAlpha * r ^ 4) := by fun_prop
    have ht := (hc.tendsto 1).mono_left (@nhdsWithin_le_nhds ℝ _ 1 (Set.Iio 1))
    convert ht using 2; ring
  have hprod := tendsto_one_sub_sq_mul_artanh_div_nhdsLT_one.mul hpoly
  rw [zero_mul] at hprod
  have hsub := hprod.sub (tendsto_const_nhds (x := (1 / 4 : ℝ)))
  have hval : 0 - (1 / 4 : ℝ) = -1 / 4 := by norm_num
  rw [hval] at hsub
  refine hsub.congr' ?_
  filter_upwards [hmem] with r _
  rw [funh9_def, polyP3_def, constDelta_def, constAlpha_def]
  field_simp [Real.pi_ne_zero]
  ring

private lemma tendsto_funh10_div_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ funh10 r / (r * Real.artanh r)) (𝓝[<] 1) (𝓝 (30589 / 241920)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hr2 : Tendsto (fun r : ℝ ↦ 1 / (4 * r ^ 2)) (𝓝[<] 1) (𝓝 (1 / 4)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ 1 / (4 * r ^ 2)) 1 :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by norm_num)
    have ht := hc.tendsto.mono_left (@nhdsWithin_le_nhds ℝ _ 1 (Set.Iio 1))
    convert ht using 2; norm_num
  have hart_inv : Tendsto (fun r : ℝ ↦ 1 / (4 * (r * Real.artanh r))) (𝓝[<] 1) (𝓝 0) := by
    have hprod : Tendsto (fun r : ℝ ↦ 4 * (r * Real.artanh r)) (𝓝[<] 1) atTop := by
      refine tendsto_atTop_mono' _ ?_ tendsto_artanh_div_nhdsLT_one_sec5
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hart_pos : 0 < Real.artanh r := Real.artanh_pos ⟨hr_pos, hr.2⟩
      rw [div_le_iff₀ hr_pos]
      have heq : 4 * (r * Real.artanh r) * r = (4 * r ^ 2) * Real.artanh r := by ring
      rw [heq]
      have hr2_gt : 1 < 4 * r ^ 2 := by nlinarith [hr.1]
      nlinarith [hr2_gt, hart_pos]
    exact tendsto_const_nhds.div_atTop hprod
  have hpoly : Tendsto (fun r : ℝ ↦ 1 / 12 + 1 / 45 * r ^ 2 + 871 / 48384 * r ^ 4)
      (𝓝[<] 1) (𝓝 (1 / 12 + 1 / 45 + 871 / 48384)) := by
    have hc : Continuous (fun r : ℝ ↦ 1 / 12 + 1 / 45 * r ^ 2 + 871 / 48384 * r ^ 4) := by
      fun_prop
    have ht := (hc.tendsto 1).mono_left (@nhdsWithin_le_nhds ℝ _ 1 (Set.Iio 1))
    convert ht using 2; ring
  have hall := (hr2.sub hart_inv).sub hpoly
  have hval : 1 / 4 - (0 : ℝ) - (1 / 12 + 1 / 45 + 871 / 48384) = 30589 / 241920 := by norm_num
  rw [hval] at hall
  refine hall.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funh10_def, polyP3_def, constBeta_def, constEta_def]
  field_simp [hr.1.ne', (Real.artanh_pos hr).ne']
  ring

/-- Remark 5(v): the lower bounds in `\eqref{K-arth2}` and `\eqref{K-arth3}` are not directly
comparable on $(0, 1)$: $h_9 > 0$ near $0$ and $h_9 < 0$ near $1$. -/
theorem exists_pos_neg_funh9 :
    (∃ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 r₁, 0 < funh9 r) ∧
    (∃ r₂ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₂ 1, funh9 r < 0) := by
  constructor
  · refine ⟨1 / 10, ⟨by norm_num, by norm_num⟩, fun r hr ↦ ?_⟩
    have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (by norm_num)⟩
    have hb := (artanh_div_bounds_small hr_mem).1
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hinv : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left two_pos (by norm_num) hpi
    have hinv_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr.1
    have hr2_ub : r ^ 2 < 1 / 100 := by nlinarith [hr.1, hr.2]
    have hr4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    have hr6 : r ^ 6 = (r ^ 2) ^ 3 := by ring
    have hr4_ub : (r ^ 2) ^ 2 < 1 / 10000 := by nlinarith
    have hr6_ub : (r ^ 2) ^ 3 < 1 / 1000000 := by nlinarith
    have hpoly_pos : 0 < 1 / 4 - 1 / 12 * r ^ 2 + (2069 / 2880 - 2 / Real.pi) * r ^ 4 -
        constAlpha * r ^ 6 := by
      rw [constAlpha_def, hr4, hr6]
      nlinarith [sq_nonneg (r ^ 2)]
    have heq : funh9 r =
        (1 / 4 - 1 / 12 * r ^ 2 + (2069 / 2880 - 2 / Real.pi) * r ^ 4 - constAlpha * r ^ 6) *
          (Real.artanh r / r) - 1 / 4 := by
      rw [funh9_def, polyP3_def, constDelta_def]
      field_simp [Real.pi_ne_zero]
      ring
    rw [heq]
    have hmul : (1 / 4 - 1 / 12 * r ^ 2 + (2069 / 2880 - 2 / Real.pi) * r ^ 4 -
        constAlpha * r ^ 6) * (1 + r ^ 2 / 3 + r ^ 4 / 5) <
        (1 / 4 - 1 / 12 * r ^ 2 + (2069 / 2880 - 2 / Real.pi) * r ^ 4 -
        constAlpha * r ^ 6) * (Real.artanh r / r) :=
      mul_lt_mul_of_pos_left hb hpoly_pos
    have hdiff_pos : 0 < (1 / 4 - 1 / 12 * r ^ 2 + (2069 / 2880 - 2 / Real.pi) * r ^ 4 -
        constAlpha * r ^ 6) * (1 + r ^ 2 / 3 + r ^ 4 / 5) - 1 / 4 := by
      rw [constAlpha_def, hr4, hr6]
      have hexp :
          (1 / 4 - 1 / 12 * r ^ 2 + (2069 / 2880 - 2 / Real.pi) * (r ^ 2) ^ 2 -
            (2549 / 2880 - 2 / Real.pi) * (r ^ 2) ^ 3) *
            (1 + r ^ 2 / 3 + (r ^ 2) ^ 2 / 5) - 1 / 4 =
          (r ^ 2) ^ 2 * ((2069 / 2880 - 2 / Real.pi + 1 / 45) +
            ((2069 / 2880 - 2 / Real.pi) / 3 - (2549 / 2880 - 2 / Real.pi) - 1 / 60) * r ^ 2 +
            ((2069 / 2880 - 2 / Real.pi) / 5 - (2549 / 2880 - 2 / Real.pi) / 3) * (r ^ 2) ^ 2 -
            ((2549 / 2880 - 2 / Real.pi) / 5) * (r ^ 2) ^ 3) := by ring
      rw [hexp]
      have hsq_pos : 0 < (r ^ 2) ^ 2 := sq_pos_of_pos hr2
      have hinner : 0 < (2069 / 2880 - 2 / Real.pi + 1 / 45) +
          ((2069 / 2880 - 2 / Real.pi) / 3 - (2549 / 2880 - 2 / Real.pi) - 1 / 60) * r ^ 2 +
          ((2069 / 2880 - 2 / Real.pi) / 5 - (2549 / 2880 - 2 / Real.pi) / 3) * (r ^ 2) ^ 2 -
          ((2549 / 2880 - 2 / Real.pi) / 5) * (r ^ 2) ^ 3 := by
        nlinarith [sq_nonneg (r ^ 2)]
      exact mul_pos hsq_pos hinner
    linarith
  · have hlt := (tendsto_order.mp tendsto_funh9_nhdsLT_one).2 0 (by norm_num)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
    rcases hlt with ⟨δ, hδ, hball⟩
    let r₂ : ℝ := max (1 - δ / 2) (1 / 2)
    refine ⟨r₂, ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt (by linarith) (by norm_num)⟩, fun r hr ↦ ?_⟩
    refine hball ?_ hr.2
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
    have h1 : 1 - δ / 2 < r := (le_max_left _ _).trans_lt hr.1
    linarith

/-- Remark 5(v): the upper bounds in `\eqref{K-arth2}` and `\eqref{K-arth3}` are not directly
comparable on $(0, 1)$: $h_{10} < 0$ near $0$ and $h_{10} > 0$ near $1$. -/
theorem exists_neg_pos_funh10 :
    (∃ r₃ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 r₃, funh10 r < 0) ∧
    (∃ r₄ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₄ 1, 0 < funh10 r) := by
  constructor
  · refine ⟨1 / 10, ⟨by norm_num, by norm_num⟩, fun r hr ↦ ?_⟩
    have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (by norm_num)⟩
    have hb := (artanh_div_bounds_small hr_mem).2
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr.1
    have hr2_ub : r ^ 2 < 1 / 100 := by nlinarith [hr.1, hr.2]
    have h1r2 : 0 < 1 - r ^ 2 := by linarith
    have hub_simple : Real.artanh r / r < 1 + r ^ 2 / 3 + r ^ 4 / 5 + r ^ 6 / 6 := by
      have hfrac : r ^ 6 / (7 * (1 - r ^ 2)) ≤ r ^ 6 / 6 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      linarith
    have heq : funh10 r =
        1 / 4 * (Real.artanh r / r - 1) -
          r ^ 2 * (1 / 12 + 1 / 45 * r ^ 2 + 871 / 48384 * r ^ 4) * (Real.artanh r / r) := by
      rw [funh10_def, polyP3_def, constBeta_def, constEta_def]
      ring
    rw [heq]
    have hq_lb : 1 + r ^ 2 / 3 + r ^ 4 / 5 < Real.artanh r / r :=
      (artanh_div_bounds_small hr_mem).1
    have hcoeff_pos : 0 < r ^ 2 * (1 / 12 + 1 / 45 * r ^ 2 + 871 / 48384 * r ^ 4) := by positivity
    have h1 : 1 / 4 * (Real.artanh r / r - 1) <
        1 / 4 * (r ^ 2 / 3 + r ^ 4 / 5 + r ^ 6 / 6) := by linarith
    have h2 : r ^ 2 * (1 / 12 + 1 / 45 * r ^ 2 + 871 / 48384 * r ^ 4) *
        (1 + r ^ 2 / 3 + r ^ 4 / 5) <
        r ^ 2 * (1 / 12 + 1 / 45 * r ^ 2 + 871 / 48384 * r ^ 4) * (Real.artanh r / r) :=
      mul_lt_mul_of_pos_left hq_lb hcoeff_pos
    have hpoly_neg : 1 / 4 * (r ^ 2 / 3 + r ^ 4 / 5 + r ^ 6 / 6) -
        r ^ 2 * (1 / 12 + 1 / 45 * r ^ 2 + 871 / 48384 * r ^ 4) *
          (1 + r ^ 2 / 3 + r ^ 4 / 5) < 0 := by
      have hr4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
      have hr6 : r ^ 6 = (r ^ 2) ^ 3 := by ring
      rw [hr4, hr6]
      have hr4_ub : (r ^ 2) ^ 2 < 1 / 10000 := by nlinarith
      have hr6_ub : (r ^ 2) ^ 3 < 1 / 1000000 := by nlinarith
      have hr8_ub : (r ^ 2) ^ 4 < 1 / 100000000 := by nlinarith
      nlinarith [sq_nonneg (r ^ 2), sq_nonneg ((r ^ 2) ^ 2)]
    linarith
  · have hgt := (tendsto_order.mp tendsto_funh10_div_nhdsLT_one).1 0 (by norm_num)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgt
    rcases hgt with ⟨δ, hδ, hball⟩
    let r₄ : ℝ := max (1 - δ / 2) (1 / 2)
    refine ⟨r₄, ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt (by linarith) (by norm_num)⟩, fun r hr ↦ ?_⟩
    have hr_mem : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hr.1.le), hr.2⟩
    have hpos : 0 < funh10 r / (r * Real.artanh r) := by
      refine hball ?_ hr.2
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
      have h1 : 1 - δ / 2 < r := (le_max_left _ _).trans_lt hr.1
      linarith
    rw [div_pos_iff_of_pos_right (mul_pos hr_mem.1 (Real.artanh_pos hr_mem))] at hpos
    exact hpos

/-! ### Remark 5(vi): Conditional Consequences of Conjecture 5.1 -/

private lemma coeff_zero_of_hasPosEvenSeries {f : ℝ → ℝ} {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun k ↦ c k * r ^ (2 * k)) (f r))
    {L : ℝ} (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) : c 0 = L := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlim_c0 : Tendsto f (𝓝[>] 0) (𝓝 (c 0)) := by
    have hup : Tendsto (fun r : ℝ ↦ (4 * (f (1 / 2) - c 0)) * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc2 : Continuous (fun r : ℝ ↦ (4 * (f (1 / 2) - c 0)) * r ^ 2) := by fun_prop
      have ht := (hc2.tendsto 0).mono_left (@nhdsWithin_le_nhds ℝ _ 0 (Set.Ioi 0))
      convert ht using 2; norm_num
    have hdiff : Tendsto (fun r : ℝ ↦ f r - c 0) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [hmem] with r hr
        have hs := hsum r hr
        have hle := hs.summable.le_tsum 0
          (fun k _ ↦ mul_nonneg (hc k).le (pow_nonneg hr.1.le (2 * k)))
        rw [hs.tsum_eq] at hle
        simp only [mul_zero, pow_zero, mul_one] at hle
        linarith
      · filter_upwards [hmem, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr hr12
        have hs := hsum r hr
        have hs12 := hsum (1 / 2) h12
        have hshift := (hasSum_nat_add_iff' 1).mpr hs
        have hshift12 := (hasSum_nat_add_iff' 1).mpr hs12
        rw [Finset.sum_range_one] at hshift hshift12
        simp only [mul_zero, pow_zero, mul_one] at hshift hshift12
        have hsum12_s : Summable (fun k : ℕ ↦ c (k + 1) * (1 / 2 : ℝ) ^ (2 * (k + 1))) :=
          hshift12.summable
        have hle_sum : ∑' k : ℕ, c (k + 1) * r ^ (2 * (k + 1)) ≤
            (4 * r ^ 2) * ∑' k : ℕ, c (k + 1) * (1 / 2 : ℝ) ^ (2 * (k + 1)) := by
          rw [← hsum12_s.tsum_mul_left (4 * r ^ 2)]
          refine hshift.summable.tsum_le_tsum (fun k ↦ ?_) (hsum12_s.mul_left (4 * r ^ 2))
          have hr_le : r ^ (2 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) :=
            pow_le_pow_left₀ hr.1.le hr12.2.le (2 * k)
          have hpow1 : r ^ (2 * (k + 1)) = r ^ 2 * r ^ (2 * k) := by
            rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
          have hpow2 : (1 / 2 : ℝ) ^ (2 * (k + 1)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * k) := by
            rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]; norm_num
          rw [hpow1, hpow2]
          have h1 : c (k + 1) * (r ^ 2 * r ^ (2 * k)) ≤
              c (k + 1) * (r ^ 2 * (1 / 2 : ℝ) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le (sq_nonneg r)) (hc _).le
          have h2 : c (k + 1) * (r ^ 2 * (1 / 2 : ℝ) ^ (2 * k)) =
              (4 * r ^ 2) * (c (k + 1) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * k))) := by ring
          linarith
        rw [hshift.tsum_eq, hshift12.tsum_eq] at hle_sum
        linarith
    have hadd : Continuous (fun y : ℝ ↦ y + c 0) := by fun_prop
    have ht := (hadd.tendsto 0).comp hdiff
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using ht
  exact tendsto_nhds_unique hlim_c0 hlim

private lemma tendsto_funh12_nhdsGT_zero_of_conj (h : Conjecture5_1) :
    Tendsto funh12 (𝓝[>] 0) (𝓝 (517 / 604800)) := by
  have hmono := h.2.2.2.2.1
  have himg := h.2.2.2.2.2.2.1
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hmem] with r hr
    have hmem_img : funh12 r ∈ Set.Ioi (517 / 604800) := by
      rw [← himg]; exact ⟨r, hr, rfl⟩
    exact ha.trans hmem_img
  · intro b hb
    have hb_mem : min b (517 / 604800 + 1) ∈ Set.Ioi (517 / 604800) := by
      rw [Set.mem_Ioi]; exact lt_min hb (by linarith)
    rw [← himg] at hb_mem
    rcases hb_mem with ⟨r₀, hr₀, hr₀_eq⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀.1] with r hr
    have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hr₀.2⟩
    have hlt := hmono hr_mem hr₀ hr.2
    rw [hr₀_eq] at hlt
    exact hlt.trans_le (min_le_left _ _)

private lemma tendsto_funf7_nhdsGT_zero_sec5 : Tendsto funf7 (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hup : Tendsto (fun r : ℝ ↦ r ^ 2 / 6) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ 2 / 6) := by fun_prop
    have ht := (hc.tendsto 0).mono_left (@nhdsWithin_le_nhds ℝ _ 0 (Set.Ioi 0))
    convert ht using 2; norm_num
  have hdiff : Tendsto (fun r : ℝ ↦ funf7 r - 1 / 3) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hmem] with r hr
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr.1
      have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      have hsq : 0 < r ^ 2 * r ^ 2 := mul_pos hr2 hr2
      have hcube_le : r ^ 2 * r ^ 2 * r ^ 2 ≤ r ^ 2 * r ^ 2 :=
        mul_le_of_le_one_right hsq.le hr2_lt.le
      have hq : 1 + r ^ 2 / 3 + r ^ 4 / 5 < Real.artanh r / r :=
        (artanh_div_bounds_small hr).1
      have hu_pos : 0 < 1 + r ^ 2 / 3 + r ^ 4 / 5 := by positivity
      have hlog1 : (r ^ 2 / 3 + r ^ 4 / 5) / (1 + r ^ 2 / 3 + r ^ 4 / 5) ≤
          Real.log (1 + r ^ 2 / 3 + r ^ 4 / 5) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
        rw [Real.log_inv] at h
        have halg : (r ^ 2 / 3 + r ^ 4 / 5) / (1 + r ^ 2 / 3 + r ^ 4 / 5) =
            1 - (1 + r ^ 2 / 3 + r ^ 4 / 5)⁻¹ := by
          field_simp [hu_pos.ne']
          ring
        linarith
      have hlog2 : Real.log (1 + r ^ 2 / 3 + r ^ 4 / 5) < Real.log (Real.artanh r / r) :=
        Real.log_lt_log hu_pos hq
      have halg2 : r ^ 2 / 3 ≤ (r ^ 2 / 3 + r ^ 4 / 5) / (1 + r ^ 2 / 3 + r ^ 4 / 5) := by
        rw [le_div_iff₀ hu_pos]
        have hr4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
        rw [hr4]
        have hexp : (r ^ 2 / 3) * (1 + r ^ 2 / 3 + r ^ 2 * r ^ 2 / 5) =
            r ^ 2 / 3 + (5 * (r ^ 2 * r ^ 2) + 3 * (r ^ 2 * r ^ 2 * r ^ 2)) / 45 := by ring
        rw [hexp]
        linarith
      have hlog : r ^ 2 / 3 < Real.log (Real.artanh r / r) := by linarith
      rw [funf7_def, le_sub_iff_add_le, zero_add, le_div_iff₀ hr2]
      linarith
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)] with r hr
      have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (by norm_num)⟩
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr.1
      have hr2_lt : r ^ 2 < 1 / 100 := by nlinarith [hr.1, hr.2]
      have hsq : 0 < r ^ 2 * r ^ 2 := mul_pos hr2 hr2
      have hr4_lt : r ^ 4 < 1 / 10000 := by
        have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
        rw [h4]; nlinarith
      let u : ℝ := Real.artanh r / r - 1
      have hu_lb : r ^ 2 / 3 ≤ u := by
        have h := (artanh_div_bounds_small hr_mem).1
        have hr4 : 0 < r ^ 4 := pow_pos hr.1 4
        dsimp only [u]; linarith
      have hu_ub : u ≤ r ^ 2 / 3 + 21 / 100 * r ^ 4 := by
        have h := (artanh_div_bounds_small hr_mem).2
        have hr4_nn : 0 ≤ r ^ 4 := pow_nonneg hr.1.le 4
        have h6 : r ^ 6 = r ^ 4 * r ^ 2 := by ring
        have hfrac : r ^ 6 / (7 * (1 - r ^ 2)) ≤ 1 / 100 * r ^ 4 := by
          rw [div_le_iff₀ (by linarith), h6]
          have hmul_r4 : r ^ 4 * r ^ 2 ≤ r ^ 4 * (1 / 100) :=
            mul_le_mul_of_nonneg_left hr2_lt.le hr4_nn
          nlinarith [hr2_lt, hr4_nn, hmul_r4]
        dsimp only [u]; linarith
      have hu_nn : 0 ≤ u := le_trans (by positivity) hu_lb
      have hu_small : u ≤ 1 / 5 := by linarith
      let y : ℝ := u - 2 / 5 * u ^ 2
      have hy_nn : 0 ≤ y := by dsimp only [y]; nlinarith
      have hexp_sum := Real.sum_le_exp_of_nonneg hy_nn 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hexp_sum
      norm_num at hexp_sum
      have hexp_alg :
          1 + y + y ^ 2 / 2 =
            (1 + u) + u ^ 2 * (1 - 4 * u + 4 / 5 * u ^ 2) / 10 := by
        dsimp only [y]; ring
      have hrem_nn : 0 ≤ u ^ 2 * (1 - 4 * u + 4 / 5 * u ^ 2) / 10 := by
        have h1 : 0 ≤ 1 - 4 * u + 4 / 5 * u ^ 2 := by nlinarith [sq_nonneg u]
        positivity
      have h1u_le : 1 + u ≤ Real.exp y := by linarith
      have h1u_eq : 1 + u = Real.artanh r / r := by dsimp only [u]; ring
      rw [h1u_eq] at h1u_le
      have hlog_le_y : Real.log (Real.artanh r / r) ≤ y := by
        have h := Real.log_le_log (div_pos (Real.artanh_pos hr_mem) hr.1) h1u_le
        rwa [Real.log_exp] at h
      have hsq_u : (r ^ 2 / 3) ^ 2 ≤ u ^ 2 := by nlinarith
      have hlog : Real.log (Real.artanh r / r) ≤ r ^ 2 / 3 + r ^ 4 / 6 := by
        have hy_bound : y ≤ r ^ 2 / 3 + 149 / 900 * r ^ 4 := by
          have hexp2 : (r ^ 2 / 3) ^ 2 = r ^ 4 / 9 := by ring
          dsimp only [y]
          linarith
        linarith
      rw [funf7_def, sub_le_iff_le_add, div_le_iff₀ hr2]
      have hr4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      rw [hr4] at hlog
      have hrhs : (r ^ 2 / 6 + 1 / 3) * r ^ 2 = r ^ 2 / 3 + r ^ 2 * r ^ 2 / 6 := by ring
      rw [hrhs]
      linarith
  have hadd : Continuous (fun y : ℝ ↦ y + 1 / 3) := by fun_prop
  have ht := (hadd.tendsto 0).comp hdiff
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using ht

/-- Remark 5(vi), equation `\eqref{IneqConj1}`: assuming `Conjecture5_1`, for all $r \in (0, 1)$,
$$\left(\frac{\mathrm{arth}\,r}{r}\right)^{\frac{3}{4}+\frac{1}{320}r^2+\frac{517}{201600}r^4} <
\frac{2\mathscr{K}(r)}{\pi} <
\left(\frac{\mathrm{arth}\,r}{r}\right)^{\frac{3}{4}+\frac{1}{320}r^2+\frac{79}{320}r^4}.$$ -/
theorem conjecture5_1_implies_IneqConj1 (h : Conjecture5_1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (Real.artanh r / r) ^ (3 / 4 + 1 / 320 * r ^ 2 + 517 / 201600 * r ^ 4) <
      2 * legendreK r / Real.pi ∧
    2 * legendreK r / Real.pi <
      (Real.artanh r / r) ^ (3 / 4 + 1 / 320 * r ^ 2 + 79 / 320 * r ^ 4) := by
  rcases h.2.2.2.2.2.2.2.1 with ⟨c, hc_pos, hc_sum⟩
  have hc0 : c 0 = 1 / 320 :=
    coeff_zero_of_hasPosEvenSeries hc_pos hc_sum tendsto_funF_nhdsGT_zero
  let g : ℝ → ℝ := fun t ↦ (funF t - 1 / 320) / t ^ 2
  have hg_sum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun k ↦ c (k + 1) * t ^ (2 * k)) (g t) := by
    intro t ht
    have hshift := (hasSum_nat_add_iff' 1).mpr (hc_sum t ht)
    rw [Finset.sum_range_one] at hshift
    simp only [mul_zero, pow_zero, mul_one, hc0] at hshift
    have hdiv := hshift.div_const (t ^ 2)
    refine hdiv.congr_fun fun k ↦ ?_
    have hpow : t ^ (2 * (k + 1)) = t ^ 2 * t ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
    rw [hpow]
    field_simp [ht.1.ne']
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (517 / 201600)) := by
    have hdiv := (tendsto_funh12_nhdsGT_zero_of_conj h).div tendsto_funf7_nhdsGT_zero_sec5
      (by norm_num)
    have hval : (517 / 604800 : ℝ) / (1 / 3) = 517 / 201600 := by norm_num
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    dsimp only [Pi.div_apply, g]
    rw [funF_def, funG_def, funh12_def, funG4Sec1_def, funf7_def]
    have hlog_ne : Real.log (Real.artanh t / t) ≠ 0 := (log_artanh_div_pos ht).ne'
    field_simp [ht.1.ne', hlog_ne]
    ring
  have hc1 : c 1 = 517 / 201600 :=
    coeff_zero_of_hasPosEvenSeries (fun k ↦ hc_pos (k + 1)) hg_sum hg_lim
  have hf_bounds : 1 / 320 + 517 / 201600 * r ^ 2 < funF r ∧
      funF r < 1 / 320 + 79 / 320 * r ^ 2 := by
    constructor
    · have hs := hc_sum r hr
      have hshift := (hasSum_nat_add_iff' 2).mpr hs
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hshift
      simp only [mul_zero, pow_zero, mul_one, hc0, hc1] at hshift
      have hle := hshift.summable.le_tsum 0 (fun k _ ↦
        mul_nonneg (hc_pos (k + 2)).le (pow_nonneg hr.1.le (2 * (k + 2))))
      rw [hshift.tsum_eq] at hle
      simp only [zero_add] at hle
      have h4 : 0 < c 2 * r ^ (2 * 2) := mul_pos (hc_pos 2) (pow_pos hr.1 4)
      have hr4 : r ^ (2 * 2) = r ^ 4 := by ring
      rw [hr4] at h4
      linarith
    · have hg_mono : StrictMonoOn g (Ioo 0 1) := by
        intro x hx y hy hxy
        have hsx := hg_sum x hx
        have hsy := hg_sum y hy
        rw [← hsx.tsum_eq, ← hsy.tsum_eq]
        refine hsx.summable.tsum_lt_tsum (fun k ↦ ?_) (i := 1) ?_ hsy.summable
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy.le (2 * k))
            (hc_pos (k + 1)).le
        · have hpow : x ^ 2 < y ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos hx.1, abs_of_pos hy.1]; exact hxy)
          simp only [mul_one]
          exact mul_lt_mul_of_pos_left hpow (hc_pos 2)
      have hg_lim1 : Tendsto g (𝓝[<] 1) (𝓝 (79 / 320)) := by
        have hp2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ 2)) :=
          ((continuous_id.pow 2).tendsto 1).mono_left (@nhdsWithin_le_nhds ℝ _ 1 (Set.Iio 1))
        rw [one_pow] at hp2
        have hdiv := (tendsto_funF_nhdsLT_one.sub (tendsto_const_nhds (x := (1 / 320 : ℝ)))).div
          hp2 one_ne_zero
        have hval : (1 / 4 - 1 / 320 : ℝ) / 1 = 79 / 320 := by norm_num
        rw [hval] at hdiv
        exact hdiv
      have hgt : g r < 79 / 320 := by
        let s : ℝ := (r + 1) / 2
        have hrs : r < s := by dsimp only [s]; linarith [hr.2]
        have hs1 : s < 1 := by dsimp only [s]; linarith [hr.2]
        have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hrs, hs1⟩
        have hlt1 := hg_mono hr hs_mem hrs
        have hle2 : g s ≤ 79 / 320 := by
          refine ge_of_tendsto hg_lim1 ?_
          filter_upwards [Ioo_mem_nhdsLT hs1] with t ht
          have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨hs_mem.1.trans ht.1, ht.2⟩
          exact (hg_mono hs_mem ht_mem ht.1).le
        exact hlt1.trans_le hle2
      dsimp only [g] at hgt
      rw [div_lt_iff₀ (sq_pos_of_pos hr.1)] at hgt
      linarith
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hq : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
  have hlog_q : 0 < Real.log (Real.artanh r / r) := log_artanh_div_pos hr
  have h2k_pos : 0 < 2 * legendreK r / Real.pi :=
    div_pos (mul_pos two_pos (legendreK_pos hr2)) Real.pi_pos
  have hf_eq : Real.log (2 * legendreK r / Real.pi) =
      (3 / 4 + funF r * r ^ 2) * Real.log (Real.artanh r / r) := by
    rw [funF_def, funG_def]
    have hlog_ne : Real.log (Real.artanh r / r) ≠ 0 := hlog_q.ne'
    field_simp [hr.1.ne', hlog_ne]
    ring
  constructor
  · rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hq _) h2k_pos, Real.log_rpow hq, hf_eq]
    have hmul : (3 / 4 + (1 / 320 + 517 / 201600 * r ^ 2) * r ^ 2) * Real.log (Real.artanh r / r) <
        (3 / 4 + funF r * r ^ 2) * Real.log (Real.artanh r / r) :=
      mul_lt_mul_of_pos_right (by nlinarith [sq_pos_of_pos hr.1, hf_bounds.1]) hlog_q
    have hexp : 3 / 4 + 1 / 320 * r ^ 2 + 517 / 201600 * r ^ 4 =
        3 / 4 + (1 / 320 + 517 / 201600 * r ^ 2) * r ^ 2 := by ring
    rwa [hexp]
  · rw [← Real.log_lt_log_iff h2k_pos (Real.rpow_pos_of_pos hq _), Real.log_rpow hq, hf_eq]
    have hmul : (3 / 4 + funF r * r ^ 2) * Real.log (Real.artanh r / r) <
        (3 / 4 + (1 / 320 + 79 / 320 * r ^ 2) * r ^ 2) * Real.log (Real.artanh r / r) :=
      mul_lt_mul_of_pos_right (by nlinarith [sq_pos_of_pos hr.1, hf_bounds.2]) hlog_q
    have hexp : 3 / 4 + 1 / 320 * r ^ 2 + 79 / 320 * r ^ 4 =
        3 / 4 + (1 / 320 + 79 / 320 * r ^ 2) * r ^ 2 := by ring
    rwa [hexp]

/-- Remark 5(vi), equation `\eqref{IneqConj2}`: assuming `Conjecture5_1`, for all $r \in (0, 1)$,
$$\tau^{r^4}\left(\frac{\mathrm{arth}\,r}{r}\right)^{\frac{3}{4}+\frac{1}{4}r^2} <
\frac{2\mathscr{K}(r)}{\pi} <
\mu^{r^4}\left(\frac{\mathrm{arth}\,r}{r}\right)^{\frac{3}{4}+\frac{1}{4}r^2},$$
where $\tau = 2 / \pi$ and $\mu = e^{-79 / 960}$. -/
theorem conjecture5_1_implies_IneqConj2 (h : Conjecture5_1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (2 / Real.pi) ^ (r ^ 4) * (Real.artanh r / r) ^ (3 / 4 + 1 / 4 * r ^ 2) <
      2 * legendreK r / Real.pi ∧
    2 * legendreK r / Real.pi <
      (Real.exp (-79 / 960)) ^ (r ^ 4) * (Real.artanh r / r) ^ (3 / 4 + 1 / 4 * r ^ 2) := by
  have hh11_mem : funh11 r ∈ Ioo (79 / 960) (Real.log (Real.pi / 2)) := by
    rw [← h.2.2.2.1]; exact ⟨r, hr, rfl⟩
  have hlow := hh11_mem.1
  have hup := hh11_mem.2
  have hr4 : 0 < r ^ 4 := pow_pos hr.1 4
  rw [funh11_def, funG1Sec1_def, lt_div_iff₀ (sq_pos_of_pos hr.1),
    lt_div_iff₀ (sq_pos_of_pos hr.1)] at hlow
  rw [funh11_def, funG1Sec1_def, div_lt_iff₀ (sq_pos_of_pos hr.1),
    div_lt_iff₀ (sq_pos_of_pos hr.1)] at hup
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hq : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
  have h2k_pos : 0 < 2 * legendreK r / Real.pi :=
    div_pos (mul_pos two_pos (legendreK_pos hr2)) Real.pi_pos
  have htau_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hmu_pos : 0 < Real.exp (-79 / 960) := Real.exp_pos _
  have hlog_tau : Real.log (2 / Real.pi) = -Real.log (Real.pi / 2) := by
    have heq : 2 / Real.pi = (Real.pi / 2)⁻¹ := by field_simp [Real.pi_ne_zero]
    rw [heq, Real.log_inv]
  constructor
  · have hlhs_pos : 0 < (2 / Real.pi) ^ (r ^ 4) *
        (Real.artanh r / r) ^ (3 / 4 + 1 / 4 * r ^ 2) :=
      mul_pos (Real.rpow_pos_of_pos htau_pos _) (Real.rpow_pos_of_pos hq _)
    rw [← Real.log_lt_log_iff hlhs_pos h2k_pos,
      Real.log_mul (Real.rpow_pos_of_pos htau_pos _).ne' (Real.rpow_pos_of_pos hq _).ne',
      Real.log_rpow htau_pos, Real.log_rpow hq, hlog_tau]
    have hr4_eq : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    rw [hr4_eq]
    nlinarith [sq_pos_of_pos hr.1]
  · have hrhs_pos : 0 < (Real.exp (-79 / 960)) ^ (r ^ 4) *
        (Real.artanh r / r) ^ (3 / 4 + 1 / 4 * r ^ 2) :=
      mul_pos (Real.rpow_pos_of_pos hmu_pos _) (Real.rpow_pos_of_pos hq _)
    rw [← Real.log_lt_log_iff h2k_pos hrhs_pos,
      Real.log_mul (Real.rpow_pos_of_pos hmu_pos _).ne' (Real.rpow_pos_of_pos hq _).ne',
      Real.log_rpow hmu_pos, Real.log_rpow hq, Real.log_exp]
    have hr4_eq : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    rw [hr4_eq]
    nlinarith [sq_pos_of_pos hr.1]

end Papers.arxiv_2103_04072
