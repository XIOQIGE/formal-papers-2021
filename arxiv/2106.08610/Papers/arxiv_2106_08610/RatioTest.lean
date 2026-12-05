module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Christos
   Kourtellaris, Themistoklis Charalambous, "On the Fragile Rates of Linear Feedback Coding
   Schemes of Gaussian Channels with Memory", arXiv:2106.08610 (v1),
   https://arxiv.org/abs/2106.08610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2106_08610.Defs

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ratio Test, Butman's Quartic Fixed Point, Rate Monotonicity, and Gain Divergence

This module formalizes the real-sequence ratio test, the existence, uniqueness, and contraction
analysis of Butman's quartic gain-ratio equation, the Cesàro convergence and blocklength
monotonicity of Butman's constant-step-power rate sequence, and the resulting unbounded coding
gains and perturbation amplification properties established in `arXiv:2106.08610v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_08610.ratioTest_absSummable_of_lt_one`,
  `ratioTest_not_summable_of_one_lt`, `ratioTest_inconclusive_at_one`,
  `ratioTest_tendsto_atTop_of_one_lt`, `ratioTest_tendsto_zero_of_lt_one`: complete real-sequence
  ratio test for series convergence, divergence, inconclusiveness at unit ratio limit, and term
  asymptotics.
* `Papers.arxiv_2106_08610.existsUnique_isButmanQuarticRoot`, `butmanQuarticRoot`,
  `butmanQuarticRoot_spec`, `butmanQuarticRoot_eq_one_iff`, `one_lt_butmanQuarticRoot_iff`,
  `butmanQuarticRoot_sq`: unique positive root $\chi$ of
  $\chi^4 - \chi^2 - \frac{\kappa}{K_W}(\chi + |c|)^2 = 0$ and its fixed-point characterization.
* `Papers.arxiv_2106_08610.abs_butmanB2Chi_sub_butmanQuarticRoot_le`,
  `tendsto_butmanB2Chi`, `tendsto_butmanB2Rate`, `butmanB2Rate_mono`,
  `butmanB2Rate_le_butmanRateOfChi`: contraction of the recursive gain ratios $\chi_k$ to $\chi$,
  Cesàro limit $\lim_{n \to \infty} \frac{1}{n} C_n^{L, B2}(\kappa, v_0) = \frac{1}{2}\log \chi^2$,
  monotonicity in blocklength $n \ge 1$, and upper bound by the asymptotic rate.
* `Papers.arxiv_2106_08610.butman_gains_unbounded_of_chi_gt_one`,
  `conclusion_C_butman_gains_unbounded`,
  `butman_gains_tendsto_zero_and_truncated_rate_zero_of_chi_lt_one`,
  `exists_ratio_converges_not_abs_converges`, `ratio_tendsto_one_of_abs_tendsto_pos`,
  `truncated_rate_zero_of_bddAbove_abs`, `counterexample_remark_1_3_zero_limit`,
  `perturbation_amplification_tendsto_atTop`, `butmanInput_perturbed_amplification`:
  unboundedness of feedback coding gains when $\chi > 1$, vanishing gains and zero truncated rate
  when $\chi < 1$, converse ratio behavior for convergent or bounded gain magnitudes, and
  amplification of estimation-error perturbations in channel inputs.

## Source correspondence

* `arXiv:2106.08610v1`, Abstract (perturbation fragility, L281), Section I-B Conclusion `(C)`
  (L408) and Theorem 1.1 (`\label{thm:bg_0}`, L416--421), Section I-C Fact 6
  (`\label{butman_cs_2}`--`\label{butman_cs_3}`, L579--593), Theorem 1.3 (`\label{thm:ip}`,
  L651--656), and Remark 1.3 (L670--679), and Section I-D blocklength monotonicity of `(B2)`
  (L708).

## Formalization Notes

See `README.md#formalization-notes` for the boundary case $\lim_{n \to \infty} |g_n| = 0$ in
Remark 1.3 (`counterexample_remark_1_3_zero_limit`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2106_08610

/-! ### The Ratio Test for Real Sequences and Series -/

/-- If a real sequence is eventually nonzero and its consecutive absolute ratios converge to
$L < 1$, then the series converges both absolutely and conditionally. -/
theorem ratioTest_absSummable_of_lt_one {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (hlim : Tendsto (fun n ↦ |a (n + 1) / a n|) atTop (𝓝 L)) (hL : L < 1) :
    Summable (fun n ↦ |a n|) ∧ Summable a := by
  have ha_abs : ∀ᶠ n in atTop, |a n| ≠ 0 := ha.mono fun _ hn ↦ abs_ne_zero.mpr hn
  have hfun : (fun n ↦ ‖|a (n + 1)|‖ / ‖|a n|‖) = fun n ↦ |a (n + 1) / a n| := by
    ext n; simp [Real.norm_eq_abs, abs_div]
  have habs : Summable (fun n ↦ |a n|) :=
    summable_of_ratio_test_tendsto_lt_one hL ha_abs (hfun.symm ▸ hlim)
  exact ⟨habs, habs.of_abs⟩

/-- If the consecutive absolute ratios of a real sequence converge to $L > 1$, then the series
diverges. -/
theorem ratioTest_not_summable_of_one_lt {a : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto (fun n ↦ |a (n + 1) / a n|) atTop (𝓝 L)) (hL : 1 < L) :
    ¬ Summable a := by
  have hfun : (fun n ↦ ‖a (n + 1)‖ / ‖a n‖) = fun n ↦ |a (n + 1) / a n| := by
    ext n; simp [Real.norm_eq_abs, abs_div]
  exact not_summable_of_ratio_test_tendsto_gt_one hL (hfun.symm ▸ hlim)

private theorem tendsto_succ_div_succ_succ :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- At ratio limit $L = 1$, the ratio test is inconclusive: there exist everywhere-nonzero real
sequences with ratio limit $1$ that are absolutely summable, as well as everywhere-nonzero real
sequences with ratio limit $1$ that fail to be summable. -/
theorem ratioTest_inconclusive_at_one :
    (∃ a : ℕ → ℝ, (∀ n, a n ≠ 0) ∧
      Tendsto (fun n ↦ |a (n + 1) / a n|) atTop (𝓝 1) ∧ Summable (fun n ↦ |a n|)) ∧
    (∃ b : ℕ → ℝ, (∀ n, b n ≠ 0) ∧
      Tendsto (fun n ↦ |b (n + 1) / b n|) atTop (𝓝 1) ∧ ¬ Summable b) := by
  constructor
  · refine ⟨fun n ↦ 1 / ((n : ℝ) + 1) ^ 2, fun n ↦ by positivity, ?_, ?_⟩
    · have hsq := tendsto_succ_div_succ_succ.pow 2
      rw [one_pow] at hsq
      refine hsq.congr fun n ↦ ?_
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [abs_of_pos (by positivity)]
      push_cast; field_simp [h1.ne', h2.ne']; ring
    · have hp : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
      refine hp.congr fun n ↦ ?_
      dsimp only
      rw [abs_of_pos (by positivity), one_div]; push_cast; rfl
  · refine ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ by positivity, ?_, ?_⟩
    · refine tendsto_succ_div_succ_succ.congr fun n ↦ ?_
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [abs_of_pos (by positivity)]
      push_cast; field_simp [h1.ne', h2.ne']; ring
    · exact fun hsum ↦ not_tendsto_nhds_of_tendsto_atTop
        Real.tendsto_sum_range_one_div_nat_succ_atTop _ hsum.hasSum.tendsto_sum_nat

/-- If the consecutive absolute ratios of a real sequence converge to $L > 1$, then
$|a_n| \to \infty$ as $n \to \infty$. -/
theorem ratioTest_tendsto_atTop_of_one_lt {a : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto (fun n ↦ |a (n + 1) / a n|) atTop (𝓝 L)) (hL : 1 < L) :
    Tendsto (fun n ↦ |a n|) atTop atTop := by
  let r : ℝ := (1 + L) / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hrL : r < L := by dsimp [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hrL))
  have ha_ne : ∀ n ≥ N, a n ≠ 0 := by
    intro n hn hzero
    have hgt := hN n hn
    rw [hzero, div_zero, abs_zero] at hgt; linarith
  have haN_pos : 0 < |a N| := abs_pos.mpr (ha_ne N le_rfl)
  have hgeom : ∀ k : ℕ, |a N| * r ^ k ≤ |a (k + N)| := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hN (k + N) (Nat.le_add_left N k)
      have hpos_kN : 0 < |a (k + N)| := abs_pos.mpr (ha_ne (k + N) (Nat.le_add_left N k))
      rw [abs_div, lt_div_iff₀ hpos_kN] at hstep
      calc
        |a N| * r ^ (k + 1) = r * (|a N| * r ^ k) := by ring
        _ ≤ r * |a (k + N)| := mul_le_mul_of_nonneg_left ih hr0.le
        _ ≤ |a (k + N + 1)| := hstep.le
        _ = |a (k + 1 + N)| := by rw [Nat.add_right_comm]
  have hpow := Tendsto.const_mul_atTop haN_pos (tendsto_pow_atTop_atTop_of_one_lt hr1)
  exact (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_mono hgeom hpow)

/-- If a real sequence is eventually nonzero and its consecutive absolute ratios converge to
$L < 1$, then $|a_n| \to 0$ as $n \to \infty$. -/
theorem ratioTest_tendsto_zero_of_lt_one {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (hlim : Tendsto (fun n ↦ |a (n + 1) / a n|) atTop (𝓝 L)) (hL : L < 1) :
    Tendsto (fun n ↦ |a n|) atTop (𝓝 0) :=
  (ratioTest_absSummable_of_lt_one ha hlim hL).1.tendsto_atTop_zero

/-! ### Butman's Quartic Equation, Contraction of `butmanB2Chi`, and Rate Monotonicity -/

private noncomputable def butmanStepMap (KW c κ x : ℝ) : ℝ :=
  Real.sqrt (1 + (1 + |c| / x) ^ 2 * (κ / KW))

private theorem sqrt_one_add_le_butmanStepMap {KW c κ x : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (hx : 0 < x) : Real.sqrt (1 + κ / KW) ≤ butmanStepMap KW c κ x := by
  have hs : 0 ≤ κ / KW := div_nonneg hκ hKW.le
  have hcx : 0 ≤ |c| / x := div_nonneg (abs_nonneg c) hx.le
  have hsq : 1 ≤ (1 + |c| / x) ^ 2 := one_le_pow₀ (by linarith)
  exact Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hsq hs])

private theorem butmanStepMap_antitoneOn {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    butmanStepMap KW c κ y ≤ butmanStepMap KW c κ x := by
  have hs : 0 ≤ κ / KW := div_nonneg hκ hKW.le
  have hy : 0 < y := hx.trans_le hxy
  have hdiv : |c| / y ≤ |c| / x := div_le_div_of_nonneg_left (abs_nonneg c) hx hxy
  have hpos_y : 0 ≤ 1 + |c| / y := add_nonneg zero_le_one (div_nonneg (abs_nonneg c) hy.le)
  have hsq : (1 + |c| / y) ^ 2 ≤ (1 + |c| / x) ^ 2 := pow_le_pow_left₀ hpos_y (by linarith) 2
  exact Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hsq hs])

private theorem isButmanQuarticRoot_iff_fixedPoint {KW c κ χ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) :
    IsButmanQuarticRoot KW c κ χ ↔ 0 < χ ∧ χ = butmanStepMap KW c κ χ := by
  rw [isButmanQuarticRoot_iff]
  constructor
  · rintro ⟨hχ, hpoly⟩
    refine ⟨hχ, ?_⟩
    have hne : χ ≠ 0 := hχ.ne'
    have hident : χ ^ 2 * (χ ^ 2 - (1 + (1 + |c| / χ) ^ 2 * (κ / KW))) =
        χ ^ 4 - χ ^ 2 - (κ / KW) * (χ + |c|) ^ 2 := by field_simp [hne]; ring
    have hsq_eq : χ ^ 2 = 1 + (1 + |c| / χ) ^ 2 * (κ / KW) := by
      rcases mul_eq_zero.mp (hident.trans hpoly) with hχ2 | hsub
      · exact absurd (pow_ne_zero 2 hne) (by simp [hχ2])
      · linarith
    have hsqrt := congr_arg Real.sqrt hsq_eq
    rwa [Real.sqrt_sq hχ.le] at hsqrt
  · rintro ⟨hχ, hfix⟩
    refine ⟨hχ, ?_⟩
    have hrad : 0 ≤ 1 + (1 + |c| / χ) ^ 2 * (κ / KW) :=
      add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (div_nonneg hκ hKW.le))
    have hsq_eq : χ ^ 2 = 1 + (1 + |c| / χ) ^ 2 * (κ / KW) := by
      conv_lhs => rw [hfix]
      exact Real.sq_sqrt hrad
    have hne : χ ≠ 0 := hχ.ne'
    calc
      χ ^ 4 - χ ^ 2 - (κ / KW) * (χ + |c|) ^ 2 =
          χ ^ 2 * (χ ^ 2 - (1 + (1 + |c| / χ) ^ 2 * (κ / KW))) := by field_simp [hne]; ring
      _ = 0 := by rw [hsq_eq, sub_self, mul_zero]

/-- For every $K_W > 0$, $\kappa \ge 0$, and $c \in \mathbb{R}$, Butman's quartic polynomial
$\chi^4 - \chi^2 - \frac{\kappa}{K_W}(\chi + |c|)^2 = 0$ admits a unique strictly positive real
root $\chi$. -/
theorem existsUnique_isButmanQuarticRoot {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) :
    ∃! χ : ℝ, IsButmanQuarticRoot KW c κ χ := by
  have hs : 0 ≤ κ / KW := div_nonneg hκ hKW.le
  let a : ℝ := Real.sqrt (1 + κ / KW)
  let b : ℝ := max a (Real.sqrt (1 + (1 + |c|) ^ 2 * (κ / KW)))
  have ha1 : 1 ≤ a := Real.one_le_sqrt.mpr (by linarith)
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hab : a ≤ b := le_max_left _ _
  have hb1 : 1 ≤ b := ha1.trans hab
  have hfa : a - butmanStepMap KW c κ a ≤ 0 :=
    sub_nonpos.mpr (sqrt_one_add_le_butmanStepMap hKW hκ ha_pos)
  have hfb : 0 ≤ b - butmanStepMap KW c κ b := by
    have hdiv : |c| / b ≤ |c| := div_le_self (abs_nonneg c) hb1
    have hpos_b : 0 ≤ 1 + |c| / b :=
      add_nonneg zero_le_one (div_nonneg (abs_nonneg c) (zero_lt_one.trans_le hb1).le)
    have hsq : (1 + |c| / b) ^ 2 ≤ (1 + |c|) ^ 2 := pow_le_pow_left₀ hpos_b (by linarith) 2
    have hstep_b : butmanStepMap KW c κ b ≤ Real.sqrt (1 + (1 + |c|) ^ 2 * (κ / KW)) :=
      Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hsq hs])
    exact sub_nonneg.mpr (hstep_b.trans (le_max_right _ _))
  have hcont : ContinuousOn (fun x ↦ x - butmanStepMap KW c κ x) (Icc a b) := by
    have hdiv : ContinuousOn (fun x ↦ |c| / x) (Icc a b) :=
      continuousOn_const.div continuousOn_id fun x hx ↦ (ha_pos.trans_le hx.1).ne'
    have hrad : ContinuousOn (fun x ↦ 1 + (1 + |c| / x) ^ 2 * (κ / KW)) (Icc a b) :=
      continuousOn_const.add (((continuousOn_const.add hdiv).pow 2).mul continuousOn_const)
    exact continuousOn_id.sub hrad.sqrt
  obtain ⟨χ, hχ_mem, hχ_eq⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
  have hχ_root : IsButmanQuarticRoot KW c κ χ :=
    (isButmanQuarticRoot_iff_fixedPoint hKW hκ).mpr
      ⟨ha_pos.trans_le hχ_mem.1, sub_eq_zero.mp hχ_eq⟩
  refine ⟨χ, hχ_root, fun y hy ↦ ?_⟩
  obtain ⟨hχ_pos, hχ_fix⟩ := (isButmanQuarticRoot_iff_fixedPoint hKW hκ).mp hχ_root
  obtain ⟨hy_pos, hy_fix⟩ := (isButmanQuarticRoot_iff_fixedPoint hKW hκ).mp hy
  rcases le_total y χ with hyχ | hχy
  · have hanti := butmanStepMap_antitoneOn (c := c) hKW hκ hy_pos hyχ
    rw [← hχ_fix, ← hy_fix] at hanti; exact le_antisymm hyχ hanti
  · have hanti := butmanStepMap_antitoneOn (c := c) hKW hκ hχ_pos hχy
    rw [← hχ_fix, ← hy_fix] at hanti; exact le_antisymm hanti hχy

/-- The unique positive root $\chi$ of Butman's quartic polynomial
$\chi^4 - \chi^2 - \frac{\kappa}{K_W}(\chi + |c|)^2 = 0$ for $K_W > 0$ and $\kappa \ge 0$
(defaulting to $1$ outside that parameter domain). -/
noncomputable def butmanQuarticRoot (KW c κ : ℝ) : ℝ :=
  if h : 0 < KW ∧ 0 ≤ κ then
    (existsUnique_isButmanQuarticRoot (c := c) h.1 h.2).exists.choose
  else 1

theorem butmanQuarticRoot_def (KW c κ : ℝ) :
    butmanQuarticRoot KW c κ =
      if h : 0 < KW ∧ 0 ≤ κ then
        (existsUnique_isButmanQuarticRoot (c := c) h.1 h.2).exists.choose
      else 1 := by rfl

/-- For $K_W > 0$ and $\kappa \ge 0$, `butmanQuarticRoot KW c κ` satisfies
`IsButmanQuarticRoot`. -/
theorem butmanQuarticRoot_spec {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) :
    IsButmanQuarticRoot KW c κ (butmanQuarticRoot KW c κ) := by
  rw [butmanQuarticRoot_def]
  split_ifs with h
  · exact (existsUnique_isButmanQuarticRoot (c := c) h.1 h.2).exists.choose_spec
  · exact absurd ⟨hKW, hκ⟩ h

/-- Uniqueness characterization of `butmanQuarticRoot`: for $K_W > 0$ and $\kappa \ge 0$, a real
number satisfies `IsButmanQuarticRoot` if and only if it equals `butmanQuarticRoot KW c κ`. -/
theorem isButmanQuarticRoot_iff_eq_butmanQuarticRoot {KW c κ χ : ℝ}
    (hKW : 0 < KW) (hκ : 0 ≤ κ) :
    IsButmanQuarticRoot KW c κ χ ↔ χ = butmanQuarticRoot KW c κ := by
  refine ⟨fun hχ ↦ (existsUnique_isButmanQuarticRoot hKW hκ).unique hχ
    (butmanQuarticRoot_spec hKW hκ), ?_⟩
  rintro rfl; exact butmanQuarticRoot_spec hKW hκ

/-- Strict positivity of `butmanQuarticRoot`. -/
theorem butmanQuarticRoot_pos (KW c κ : ℝ) : 0 < butmanQuarticRoot KW c κ := by
  rw [butmanQuarticRoot_def]
  split_ifs with h
  · exact ((isButmanQuarticRoot_iff _ _ _ _).mp
      ((existsUnique_isButmanQuarticRoot (c := c) h.1 h.2).exists.choose_spec)).1
  · exact zero_lt_one

private theorem butmanQuarticRoot_eq_stepMap {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) :
    butmanQuarticRoot KW c κ = butmanStepMap KW c κ (butmanQuarticRoot KW c κ) :=
  ((isButmanQuarticRoot_iff_fixedPoint hKW hκ).mp (butmanQuarticRoot_spec hKW hκ)).2

/-- For $K_W > 0$ and $\kappa \ge 0$, `butmanQuarticRoot KW c κ` satisfies the square-root
fixed-point equation $\chi = \sqrt{1 + (1 + |c| / \chi)^2 (\kappa / K_W)}$. -/
theorem butmanQuarticRoot_eq_sqrt {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) :
    butmanQuarticRoot KW c κ =
      Real.sqrt (1 + (1 + |c| / butmanQuarticRoot KW c κ) ^ 2 * (κ / KW)) :=
  butmanQuarticRoot_eq_stepMap hKW hκ

/-- Fixed-point equation $\chi^2 = 1 + (1 + |c| / \chi)^2 \frac{\kappa}{K_W}$ for
`butmanQuarticRoot`. -/
theorem butmanQuarticRoot_sq {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) :
    (butmanQuarticRoot KW c κ) ^ 2 =
      1 + (1 + |c| / butmanQuarticRoot KW c κ) ^ 2 * (κ / KW) := by
  have hrad : 0 ≤ 1 + (1 + |c| / butmanQuarticRoot KW c κ) ^ 2 * (κ / KW) :=
    add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (div_nonneg hκ hKW.le))
  conv_lhs => rw [butmanQuarticRoot_eq_sqrt hKW hκ]
  exact Real.sq_sqrt hrad

/-- Lower bound $\sqrt{1 + \kappa / K_W} \le \chi$ for `butmanQuarticRoot` when $K_W > 0$ and
$\kappa \ge 0$. -/
theorem sqrt_one_add_le_butmanQuarticRoot {KW κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (c : ℝ) :
    Real.sqrt (1 + κ / KW) ≤ butmanQuarticRoot KW c κ := by
  have hle := sqrt_one_add_le_butmanStepMap (c := c) hKW hκ (butmanQuarticRoot_pos KW c κ)
  rwa [← butmanQuarticRoot_eq_stepMap hKW hκ] at hle

/-- Lower bound $1 \le \chi$ for `butmanQuarticRoot`. -/
theorem one_le_butmanQuarticRoot (KW c κ : ℝ) : 1 ≤ butmanQuarticRoot KW c κ := by
  by_cases h : 0 < KW ∧ 0 ≤ κ
  · have h1 : (1 : ℝ) ≤ Real.sqrt (1 + κ / KW) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (div_nonneg h.2 h.1.le))
    exact h1.trans (sqrt_one_add_le_butmanQuarticRoot h.1 h.2 c)
  · simp [butmanQuarticRoot_def, h]

/-- For $K_W > 0$ and $\kappa \ge 0$, `butmanQuarticRoot KW c κ = 1` if and only if
$\kappa = 0$. -/
theorem butmanQuarticRoot_eq_one_iff {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) :
    butmanQuarticRoot KW c κ = 1 ↔ κ = 0 := by
  constructor
  · intro h1
    have hsq := butmanQuarticRoot_sq (c := c) hKW hκ
    rw [h1, one_pow, div_one] at hsq
    have hmul : (1 + |c|) ^ 2 * (κ / KW) = 0 := by linarith
    have hc_pos : 0 < (1 + |c|) ^ 2 := by positivity
    rcases mul_eq_zero.mp hmul with hc0 | hdiv0
    · linarith
    · exact (div_eq_zero_iff.mp hdiv0).resolve_right hKW.ne'
  · rintro rfl
    symm
    rw [← isButmanQuarticRoot_iff_eq_butmanQuarticRoot hKW le_rfl, isButmanQuarticRoot_iff]
    exact ⟨zero_lt_one, by ring⟩

/-- For $K_W > 0$ and $\kappa \ge 0$, `1 < butmanQuarticRoot KW c κ` if and only if
$\kappa > 0$. -/
theorem one_lt_butmanQuarticRoot_iff {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) :
    1 < butmanQuarticRoot KW c κ ↔ 0 < κ := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ ⟨hκ, fun h0 ↦ hne
    ((butmanQuarticRoot_eq_one_iff hKW hκ).mpr h0.symm).symm⟩,
    fun ⟨_, hne⟩ ↦ ⟨one_le_butmanQuarticRoot KW c κ, fun hr1 ↦ hne
      ((butmanQuarticRoot_eq_one_iff hKW hκ).mp hr1.symm).symm⟩⟩

private theorem butmanB2Chi_eq_stepMap (KW c κ : ℝ) (k : ℕ) :
    butmanB2Chi KW c κ (k + 1) = butmanStepMap KW c κ (butmanB2Chi KW c κ k) :=
  butmanB2Chi_succ KW c κ k

/-- For $K_W > 0$ and $\kappa \ge 0$, every iterate `butmanB2Chi KW c κ k` is bounded below by
$\sqrt{1 + \kappa / K_W}$. -/
theorem sqrt_one_add_le_butmanB2Chi {KW κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (c : ℝ) (k : ℕ) :
    Real.sqrt (1 + κ / KW) ≤ butmanB2Chi KW c κ k := by
  have ha_pos : 0 < Real.sqrt (1 + κ / KW) :=
    Real.sqrt_pos.mpr (by linarith [div_nonneg hκ hKW.le])
  induction k with
  | zero => rw [butmanB2Chi_zero]
  | succ k ih =>
    rw [butmanB2Chi_eq_stepMap]
    exact sqrt_one_add_le_butmanStepMap hKW hκ (ha_pos.trans_le ih)

/-- Strict positivity of `butmanB2Chi KW c κ k` for $K_W > 0$ and $\kappa \ge 0$. -/
theorem butmanB2Chi_pos {KW κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (c : ℝ) (k : ℕ) :
    0 < butmanB2Chi KW c κ k :=
  (Real.sqrt_pos.mpr (by linarith [div_nonneg hκ hKW.le])).trans_le
    (sqrt_one_add_le_butmanB2Chi hKW hκ c k)

private theorem abs_butmanStepMap_sub_le {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (hc : |c| ≤ 1) {x y : ℝ}
    (hx : Real.sqrt (1 + κ / KW) ≤ x) (hy : Real.sqrt (1 + κ / KW) ≤ y) :
    |butmanStepMap KW c κ x - butmanStepMap KW c κ y| ≤ (1 / 2) * |x - y| := by
  let s : ℝ := κ / KW
  have hs : 0 ≤ s := div_nonneg hκ hKW.le
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · have hdiv0 : κ / KW = 0 := hs0.symm
    have hx1 : butmanStepMap KW c κ x = 1 := by simp [butmanStepMap, hdiv0]
    have hy1 : butmanStepMap KW c κ y = 1 := by simp [butmanStepMap, hdiv0]
    rw [hx1, hy1, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  · have ha1 : 1 ≤ Real.sqrt (1 + s) := Real.one_le_sqrt.mpr (by linarith)
    have hx_pos : 0 < x := (zero_lt_one.trans_le ha1).trans_le hx
    have hy_pos : 0 < y := (zero_lt_one.trans_le ha1).trans_le hy
    have hxy_ge : 1 + s ≤ x * y := by
      calc
        1 + s = Real.sqrt (1 + s) * Real.sqrt (1 + s) :=
          (Real.mul_self_sqrt (by linarith)).symm
        _ ≤ x * y := mul_le_mul hx hy (Real.sqrt_nonneg _) hx_pos.le
    have hlow : ∀ z : ℝ, 0 < z → (1 + |c| / z) * Real.sqrt s ≤ butmanStepMap KW c κ z := by
      intro z hz
      have hnonneg : 0 ≤ (1 + |c| / z) * Real.sqrt s :=
        mul_nonneg (add_nonneg zero_le_one (div_nonneg (abs_nonneg c) hz.le)) (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq hnonneg]
      refine Real.sqrt_le_sqrt ?_
      have hsq : ((1 + |c| / z) * Real.sqrt s) ^ 2 = (1 + |c| / z) ^ 2 * s := by
        rw [mul_pow, Real.sq_sqrt hs]
      dsimp [s] at hsq; linarith
    let W : ℝ := 2 + |c| / x + |c| / y
    have hW_pos : 0 < W := by
      have h1 : 0 ≤ |c| / x := div_nonneg (abs_nonneg c) hx_pos.le
      have h2 : 0 ≤ |c| / y := div_nonneg (abs_nonneg c) hy_pos.le
      dsimp [W]; linarith
    have hsum_ge : W * Real.sqrt s ≤ butmanStepMap KW c κ x + butmanStepMap KW c κ y := by
      have hlx := hlow x hx_pos; have hly := hlow y hy_pos
      dsimp [W]; linarith
    have hdiff_sq : (butmanStepMap KW c κ x) ^ 2 - (butmanStepMap KW c κ y) ^ 2 =
        s * W * (|c| * (y - x) / (x * y)) := by
      dsimp [butmanStepMap, W, s]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hx_pos.ne', hy_pos.ne']; ring
    have hWS_pos : 0 < W * Real.sqrt s := mul_pos hW_pos (Real.sqrt_pos.mpr hs_pos)
    have hsum_pos : 0 < butmanStepMap KW c κ x + butmanStepMap KW c κ y :=
      hWS_pos.trans_le hsum_ge
    have hprod_abs : (butmanStepMap KW c κ x + butmanStepMap KW c κ y) *
          |butmanStepMap KW c κ x - butmanStepMap KW c κ y| =
        (W * Real.sqrt s) * (Real.sqrt s * |c| * |x - y| / (x * y)) := by
      calc
        (butmanStepMap KW c κ x + butmanStepMap KW c κ y) *
            |butmanStepMap KW c κ x - butmanStepMap KW c κ y|
          = |(butmanStepMap KW c κ x) ^ 2 - (butmanStepMap KW c κ y) ^ 2| := by
            rw [← abs_of_pos hsum_pos, ← abs_mul]; ring_nf
        _ = |s * W * (|c| * (y - x) / (x * y))| := by rw [hdiff_sq]
        _ = s * W * (|c| * |x - y| / (x * y)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos hW_pos, abs_div, abs_mul,
              abs_abs, abs_sub_comm, abs_of_pos (mul_pos hx_pos hy_pos)]
        _ = (W * Real.sqrt s) * (Real.sqrt s * |c| * |x - y| / (x * y)) := by
            have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs
            calc
              s * W * (|c| * |x - y| / (x * y)) =
                  (Real.sqrt s * Real.sqrt s) * W * (|c| * |x - y| / (x * y)) := by rw [hss]
              _ = (W * Real.sqrt s) * (Real.sqrt s * |c| * |x - y| / (x * y)) := by ring
    have hstep1 : |butmanStepMap KW c κ x - butmanStepMap KW c κ y| ≤
        Real.sqrt s * |c| * |x - y| / (x * y) := by
      refine le_of_mul_le_mul_left ?_ hWS_pos
      exact (mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg _)).trans hprod_abs.le
    have h1s_pos : 0 < 1 + s := by linarith
    have hstep2 : Real.sqrt s * |c| * |x - y| / (x * y) ≤ (Real.sqrt s / (1 + s)) * |x - y| := by
      have hnum : Real.sqrt s * |c| * |x - y| ≤ Real.sqrt s * 1 * |x - y| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)) (abs_nonneg _)
      calc
        Real.sqrt s * |c| * |x - y| / (x * y) ≤ (Real.sqrt s * 1 * |x - y|) / (1 + s) :=
          div_le_div₀ (by positivity) hnum h1s_pos hxy_ge
        _ = (Real.sqrt s / (1 + s)) * |x - y| := by ring
    have hstep3 : Real.sqrt s / (1 + s) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h1s_pos (by norm_num : (0 : ℝ) < 2)]
      have hsq : 0 ≤ (Real.sqrt s - 1) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt s - 1) ^ 2 = s - 2 * Real.sqrt s + 1 := by
        calc
          (Real.sqrt s - 1) ^ 2 = (Real.sqrt s) ^ 2 - 2 * Real.sqrt s + 1 := by ring
          _ = s - 2 * Real.sqrt s + 1 := by rw [Real.sq_sqrt hs]
      linarith
    exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right hstep3 (abs_nonneg _)))

/-- Geometric contraction bound for `butmanB2Chi` toward `butmanQuarticRoot` when $K_W > 0$,
$\kappa \ge 0$, and $|c| \le 1$. -/
theorem abs_butmanB2Chi_sub_butmanQuarticRoot_le {KW c κ : ℝ}
    (hKW : 0 < KW) (hκ : 0 ≤ κ) (hc : |c| ≤ 1) (k : ℕ) :
    |butmanB2Chi KW c κ k - butmanQuarticRoot KW c κ| ≤
      (1 / 2 : ℝ) ^ k * |butmanB2Chi KW c κ 0 - butmanQuarticRoot KW c κ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : |butmanB2Chi KW c κ (k + 1) - butmanQuarticRoot KW c κ| ≤
        (1 / 2 : ℝ) * |butmanB2Chi KW c κ k - butmanQuarticRoot KW c κ| := by
      conv_lhs => rw [butmanB2Chi_eq_stepMap, butmanQuarticRoot_eq_stepMap hKW hκ]
      exact abs_butmanStepMap_sub_le hKW hκ hc
        (sqrt_one_add_le_butmanB2Chi hKW hκ c k) (sqrt_one_add_le_butmanQuarticRoot hKW hκ c)
    calc
      |butmanB2Chi KW c κ (k + 1) - butmanQuarticRoot KW c κ| ≤
          (1 / 2 : ℝ) * |butmanB2Chi KW c κ k - butmanQuarticRoot KW c κ| := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * |butmanB2Chi KW c κ 0 - butmanQuarticRoot KW c κ|) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) * |butmanB2Chi KW c κ 0 - butmanQuarticRoot KW c κ| := by ring

/-- For $K_W > 0$, $\kappa \ge 0$, and $|c| \le 1$, the gain-ratio recursion `butmanB2Chi KW c κ`
converges to `butmanQuarticRoot KW c κ`. -/
theorem tendsto_butmanB2Chi {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (hc : |c| ≤ 1) :
    Tendsto (butmanB2Chi KW c κ) atTop (𝓝 (butmanQuarticRoot KW c κ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * |butmanB2Chi KW c κ 0 - butmanQuarticRoot KW c κ|)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
      |butmanB2Chi KW c κ 0 - butmanQuarticRoot KW c κ|
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow
  rw [Real.norm_eq_abs]
  exact abs_butmanB2Chi_sub_butmanQuarticRoot_le hKW hκ hc k

private theorem butmanRateOfChi_eq_log {χ : ℝ} (hχ : 0 < χ) :
    butmanRateOfChi χ = Real.log χ := by
  rw [butmanRateOfChi_apply, sq, Real.log_mul hχ.ne' hχ.ne']; ring

/-- Exact arithmetic-mean representation of `butmanB2Rate KW c κ n` as the Cesàro average of
$\log \chi_{k+2}$ for $K_W > 0$ and $\kappa \ge 0$. -/
theorem butmanB2Rate_eq_cesaro_log {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (n : ℕ) :
    butmanB2Rate KW c κ n =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Real.log (butmanB2Chi KW c κ k) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [butmanB2Rate_succ, Finset.sum_range_succ']
    have hs : 0 ≤ κ / KW := div_nonneg hκ hKW.le
    have h0 : Real.log (butmanB2Chi KW c κ 0) = 2⁻¹ * Real.log (1 + κ / KW) := by
      rw [butmanB2Chi_zero, Real.log_sqrt (by linarith)]; ring
    have hsucc : ∀ k : ℕ, Real.log (butmanB2Chi KW c κ (k + 1)) =
        2⁻¹ * Real.log (1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW)) := by
      intro k
      rw [butmanB2Chi_succ, Real.log_sqrt (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hs))]
      ring
    simp_rw [h0, hsucc, ← Finset.mul_sum]; ring

/-- For $K_W > 0$, $\kappa \ge 0$, and $|c| \le 1$, the constant-step-power per-unit-time rate
sequence `butmanB2Rate KW c κ` converges to `butmanRateOfChi (butmanQuarticRoot KW c κ)`. -/
theorem tendsto_butmanB2Rate {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (hc : |c| ≤ 1) :
    Tendsto (butmanB2Rate KW c κ) atTop (𝓝 (butmanRateOfChi (butmanQuarticRoot KW c κ))) := by
  have hpos := butmanQuarticRoot_pos KW c κ
  have hlog : Tendsto (fun k ↦ Real.log (butmanB2Chi KW c κ k)) atTop
      (𝓝 (Real.log (butmanQuarticRoot KW c κ))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp (tendsto_butmanB2Chi hKW hκ hc)
  rw [butmanRateOfChi_eq_log hpos]
  exact hlog.cesaro.congr fun n ↦ (butmanB2Rate_eq_cesaro_log hKW hκ n).symm

private theorem butmanB2Chi_even_odd_bounds {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (hc : |c| ≤ 1) (m : ℕ) :
    butmanB2Chi KW c κ (2 * m) ≤ butmanQuarticRoot KW c κ ∧
      butmanQuarticRoot KW c κ ≤ butmanB2Chi KW c κ (2 * m + 1) ∧
      butmanB2Chi KW c κ (2 * m) ≤ butmanB2Chi KW c κ (2 * m + 2) ∧
      butmanB2Chi KW c κ (2 * m) * butmanB2Chi KW c κ (2 * m + 1) ≤
        (butmanB2Chi KW c κ (2 * m + 2)) ^ 2 := by
  let χ := butmanQuarticRoot KW c κ
  have hχ_fix : χ = butmanStepMap KW c κ χ := butmanQuarticRoot_eq_stepMap hKW hκ
  have heven_le : ∀ j : ℕ,
      butmanB2Chi KW c κ (2 * j) ≤ χ ∧ χ ≤ butmanB2Chi KW c κ (2 * j + 1) := by
    intro j; induction j with
    | zero =>
      have h0 : butmanB2Chi KW c κ 0 ≤ χ := by
        rw [butmanB2Chi_zero]; exact sqrt_one_add_le_butmanQuarticRoot hKW hκ c
      refine ⟨h0, ?_⟩
      rw [butmanB2Chi_eq_stepMap, hχ_fix]
      exact butmanStepMap_antitoneOn hKW hκ (butmanB2Chi_pos hKW hκ c 0) h0
    | succ j ih =>
      have h2j2 : butmanB2Chi KW c κ (2 * (j + 1)) ≤ χ := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, butmanB2Chi_eq_stepMap, hχ_fix]
        exact butmanStepMap_antitoneOn hKW hκ (butmanQuarticRoot_pos KW c κ) ih.2
      refine ⟨h2j2, ?_⟩
      rw [butmanB2Chi_eq_stepMap, hχ_fix]
      exact butmanStepMap_antitoneOn hKW hκ (butmanB2Chi_pos hKW hκ c (2 * (j + 1))) h2j2
  obtain ⟨h_even, h_odd⟩ := heven_le m
  let d : ℝ := χ - butmanB2Chi KW c κ (2 * m)
  have hd_nonneg : 0 ≤ d := sub_nonneg.mpr h_even
  have hodd_sub : butmanB2Chi KW c κ (2 * m + 1) - χ ≤ d / 2 := by
    have hcontr : |butmanB2Chi KW c κ (2 * m + 1) - χ| ≤
        (1 / 2) * |butmanB2Chi KW c κ (2 * m) - χ| := by
      dsimp [χ]
      conv_lhs => rw [butmanB2Chi_eq_stepMap, butmanQuarticRoot_eq_stepMap hKW hκ]
      exact abs_butmanStepMap_sub_le hKW hκ hc
        (sqrt_one_add_le_butmanB2Chi hKW hκ c (2 * m))
        (sqrt_one_add_le_butmanQuarticRoot hKW hκ c)
    rw [abs_of_nonneg (sub_nonneg.mpr h_odd), abs_sub_comm, abs_of_nonneg hd_nonneg] at hcontr
    dsimp [d] at *; linarith
  have heven2_sub : χ - butmanB2Chi KW c κ (2 * m + 2) ≤ d / 4 := by
    have h2m2_le : butmanB2Chi KW c κ (2 * m + 2) ≤ χ := (heven_le (m + 1)).1
    have hcontr : |butmanB2Chi KW c κ (2 * m + 2) - χ| ≤
        (1 / 2) * |butmanB2Chi KW c κ (2 * m + 1) - χ| := by
      dsimp [χ]
      conv_lhs =>
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, butmanB2Chi_eq_stepMap,
          butmanQuarticRoot_eq_stepMap hKW hκ]
      exact abs_butmanStepMap_sub_le hKW hκ hc
        (sqrt_one_add_le_butmanB2Chi hKW hκ c (2 * m + 1))
        (sqrt_one_add_le_butmanQuarticRoot hKW hκ c)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2m2_le),
      abs_of_nonneg (sub_nonneg.mpr h_odd)] at hcontr
    linarith
  have hmono_even : butmanB2Chi KW c κ (2 * m) ≤ butmanB2Chi KW c κ (2 * m + 2) := by
    dsimp [d] at *; linarith
  have hpos_2m : 0 < butmanB2Chi KW c κ (2 * m) := butmanB2Chi_pos hKW hκ c (2 * m)
  have hpos_d4 : 0 < χ - d / 4 := by dsimp [d] at *; linarith
  have hprod_le_sq : butmanB2Chi KW c κ (2 * m) * butmanB2Chi KW c κ (2 * m + 1) ≤
      (butmanB2Chi KW c κ (2 * m + 2)) ^ 2 := by
    have h1 : butmanB2Chi KW c κ (2 * m) * butmanB2Chi KW c κ (2 * m + 1) ≤
        (χ - d) * (χ + d / 2) := by
      have heq : butmanB2Chi KW c κ (2 * m) = χ - d := by dsimp [d]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (χ - d) * (χ + d / 2) ≤ (χ - d / 4) ^ 2 := by nlinarith [sq_nonneg d]
    have h3 : (χ - d / 4) ^ 2 ≤ (butmanB2Chi KW c κ (2 * m + 2)) ^ 2 := by
      have hle : χ - d / 4 ≤ butmanB2Chi KW c κ (2 * m + 2) := by linarith
      nlinarith
    exact h1.trans (h2.trans h3)
  exact ⟨h_even, h_odd, hmono_even, hprod_le_sq⟩

private theorem sum_log_butmanB2Chi_bounds {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (hc : |c| ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N, Real.log (butmanB2Chi KW c κ k)) ≤
        (N : ℝ) * Real.log (butmanB2Chi KW c κ N) ∧
      (∑ k ∈ Finset.range N, Real.log (butmanB2Chi KW c κ k)) ≤
        (N : ℝ) * Real.log (butmanQuarticRoot KW c κ) := by
  let u : ℕ → ℝ := fun k ↦ Real.log (butmanB2Chi KW c κ k)
  let L : ℝ := Real.log (butmanQuarticRoot KW c κ)
  have hu_even_mono : Monotone (fun m : ℕ ↦ u (2 * m)) :=
    monotone_nat_of_le_succ fun m ↦ Real.log_le_log (butmanB2Chi_pos hKW hκ c (2 * m))
      (butmanB2Chi_even_odd_bounds hKW hκ hc m).2.2.1
  have hu_even_le : ∀ m : ℕ, u (2 * m) ≤ L := fun m ↦
    Real.log_le_log (butmanB2Chi_pos hKW hκ c (2 * m)) (butmanB2Chi_even_odd_bounds hKW hκ hc m).1
  have hu_odd_ge : ∀ m : ℕ, L ≤ u (2 * m + 1) := fun m ↦
    Real.log_le_log (butmanQuarticRoot_pos KW c κ) (butmanB2Chi_even_odd_bounds hKW hκ hc m).2.1
  have hpair_le_next : ∀ m : ℕ, u (2 * m) + u (2 * m + 1) ≤ 2 * u (2 * (m + 1)) := by
    intro m
    have hp0 := butmanB2Chi_pos hKW hκ c (2 * m)
    have hp1 := butmanB2Chi_pos hKW hκ c (2 * m + 1)
    have hp2 := butmanB2Chi_pos hKW hκ c (2 * m + 2)
    have hlog := Real.log_le_log (mul_pos hp0 hp1)
      (butmanB2Chi_even_odd_bounds hKW hκ hc m).2.2.2
    rw [Real.log_mul hp0.ne' hp1.ne', sq, Real.log_mul hp2.ne' hp2.ne'] at hlog
    have hidx : u (2 * (m + 1)) = Real.log (butmanB2Chi KW c κ (2 * m + 2)) :=
      congr_arg u (by omega)
    rw [hidx]; dsimp [u]; linarith
  have hpair_le_L : ∀ m : ℕ, u (2 * m) + u (2 * m + 1) ≤ 2 * L := fun m ↦
    (hpair_le_next m).trans (by linarith [hu_even_le (m + 1)])
  have hsum_even_eq : ∀ m : ℕ,
      (∑ k ∈ Finset.range (2 * m), u k) = ∑ j ∈ Finset.range m, (u (2 * j) + u (2 * j + 1)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hle_next : (∑ k ∈ Finset.range (2 * (m' + 1)), u k) ≤
        ((2 * (m' + 1) : ℕ) : ℝ) * u (2 * (m' + 1)) := by
      rw [hsum_even_eq (m' + 1)]
      have hterm : ∀ j ∈ Finset.range (m' + 1),
          u (2 * j) + u (2 * j + 1) ≤ 2 * u (2 * (m' + 1)) := fun j hj ↦
        (hpair_le_next j).trans
          (by linarith [hu_even_mono (Finset.mem_range.mp hj : j + 1 ≤ m' + 1)])
      calc
        (∑ j ∈ Finset.range (m' + 1), (u (2 * j) + u (2 * j + 1))) ≤
            ∑ _ ∈ Finset.range (m' + 1), (2 * u (2 * (m' + 1))) := Finset.sum_le_sum hterm
        _ = ((2 * (m' + 1) : ℕ) : ℝ) * u (2 * (m' + 1)) := by simp [Nat.cast_mul]; ring
    have hle_L := mul_le_mul_of_nonneg_left (hu_even_le (m' + 1))
      (Nat.cast_nonneg (2 * (m' + 1)))
    exact ⟨hle_next, hle_next.trans hle_L⟩
  · have hle_L : (∑ k ∈ Finset.range (2 * m + 1), u k) ≤ ((2 * m + 1 : ℕ) : ℝ) * L := by
      rw [Finset.sum_range_succ, hsum_even_eq m]
      have h1 : (∑ j ∈ Finset.range m, (u (2 * j) + u (2 * j + 1))) ≤ (m : ℝ) * (2 * L) :=
        (Finset.sum_le_sum fun j _ ↦ hpair_le_L j).trans (by simp)
      have h2 : u (2 * m) ≤ L := hu_even_le m
      push_cast; linarith
    have hle_odd := mul_le_mul_of_nonneg_left (hu_odd_ge m) (Nat.cast_nonneg (2 * m + 1))
    exact ⟨hle_L.trans hle_odd, hle_L⟩

/-- For $K_W > 0$, $\kappa \ge 0$, and $|c| \le 1$, Butman's constant-step-power per-unit-time rate
`butmanB2Rate KW c κ n` is nondecreasing in the blocklength $n \ge 1$. -/
theorem butmanB2Rate_mono {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (hc : |c| ≤ 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    butmanB2Rate KW c κ m ≤ butmanB2Rate KW c κ n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    refine ih.trans ?_
    have hk : 1 ≤ k := hm.trans hmk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [butmanB2Rate_eq_cesaro_log hKW hκ k, butmanB2Rate_eq_cesaro_log hKW hκ (k + 1),
      Finset.sum_range_succ, inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hk_pos hk1_pos]
    have hbound := (sum_log_butmanB2Chi_bounds hKW hκ hc k hk).1
    push_cast at hk1_pos ⊢; linarith

/-- For $K_W > 0$, $\kappa \ge 0$, $|c| \le 1$, and all $n \in \mathbb{N}$, the finite-horizon rate
`butmanB2Rate KW c κ n` is bounded above by the asymptotic rate
`butmanRateOfChi (butmanQuarticRoot KW c κ)`. -/
theorem butmanB2Rate_le_butmanRateOfChi {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ) (hc : |c| ≤ 1)
    (n : ℕ) :
    butmanB2Rate KW c κ n ≤ butmanRateOfChi (butmanQuarticRoot KW c κ) := by
  rw [butmanRateOfChi_eq_log (butmanQuarticRoot_pos KW c κ)]
  cases n with
  | zero =>
    rw [butmanB2Rate_zero]; exact Real.log_nonneg (one_le_butmanQuarticRoot KW c κ)
  | succ n =>
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [butmanB2Rate_eq_cesaro_log hKW hκ (n + 1), inv_mul_eq_div, div_le_iff₀ hn1_pos]
    simpa [mul_comm] using
      (sum_log_butmanB2Chi_bounds hKW hκ hc (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).2

/-! ### Gain Divergence, Zero-Rate Regimes, Converse Behavior, and Perturbation Fragility -/

/-- If the consecutive gain-magnitude ratios $|g_{n+1} / g_n|$ converge to $\chi > 1$, then the
feedback coding gains grow unboundedly: $|g_n| \to \infty$ as $n \to \infty$. -/
theorem butman_gains_unbounded_of_chi_gt_one {g : ℕ → ℝ} {χ : ℝ}
    (hlim : Tendsto (fun n ↦ |g (n + 1) / g n|) atTop (𝓝 χ)) (hχ : 1 < χ) :
    Tendsto (fun n ↦ |g n|) atTop atTop :=
  ratioTest_tendsto_atTop_of_one_lt hlim hχ

/-- For strictly positive noise variance $K_W > 0$ and strictly positive transmit power
$\kappa > 0$ (and arbitrary pole $c \in \mathbb{R}$), Butman's quartic root satisfies $\chi > 1$,
its asymptotic rate $\frac{1}{2}\log \chi^2$ is strictly positive, and any coding gain sequence $g$
whose consecutive ratios $|g_{n+1} / g_n|$ converge to $\chi$ grows unboundedly
($|g_n| \to \infty$). -/
theorem conclusion_C_butman_gains_unbounded {KW c κ : ℝ} {g : ℕ → ℝ}
    (hKW : 0 < KW) (hκ : 0 < κ)
    (hlim : Tendsto (fun n ↦ |g (n + 1) / g n|) atTop (𝓝 (butmanQuarticRoot KW c κ))) :
    1 < butmanQuarticRoot KW c κ ∧
      0 < butmanRateOfChi (butmanQuarticRoot KW c κ) ∧
      Tendsto (fun n ↦ |g n|) atTop atTop := by
  have hχ : 1 < butmanQuarticRoot KW c κ := (one_lt_butmanQuarticRoot_iff hKW hκ.le).mpr hκ
  have hrate : 0 < butmanRateOfChi (butmanQuarticRoot KW c κ) := by
    rw [butmanRateOfChi_apply]
    exact mul_pos (by norm_num) (Real.log_pos (one_lt_pow₀ hχ two_ne_zero))
  exact ⟨hχ, hrate, butman_gains_unbounded_of_chi_gt_one hlim hχ⟩

/-- If $K_W > 0$, $\kappa > 0$, $|c| \le 1$, and a gain sequence eventually obeys the `(B2)` ratio
sequence $|g_{n+1} / g_n| = \chi_{n+2}$, then its consecutive absolute ratios converge to
`butmanQuarticRoot KW c κ` and $|g_n| \to \infty$. -/
theorem conclusion_C_of_eventually_eq_butmanB2Chi {KW c κ : ℝ} {g : ℕ → ℝ}
    (hKW : 0 < KW) (hκ : 0 < κ) (hc : |c| ≤ 1)
    (hgev : ∀ᶠ n in atTop, |g (n + 1) / g n| = butmanB2Chi KW c κ n) :
    Tendsto (fun n ↦ |g (n + 1) / g n|) atTop (𝓝 (butmanQuarticRoot KW c κ)) ∧
      Tendsto (fun n ↦ |g n|) atTop atTop := by
  have hlim : Tendsto (fun n ↦ |g (n + 1) / g n|) atTop (𝓝 (butmanQuarticRoot KW c κ)) :=
    (tendsto_butmanB2Chi hKW hκ.le hc).congr' (hgev.mono fun _ hn ↦ hn.symm)
  exact ⟨hlim, (conclusion_C_butman_gains_unbounded hKW hκ hlim).2.2⟩

/-- Whenever $|\chi| \le 1$, the truncated nonnegative rate expression
$\frac{1}{2}\log\max\{1, \chi^2\}$ vanishes. -/
theorem butmanTruncatedRateOfChi_eq_zero_of_abs_le_one {χ : ℝ} (hχ : |χ| ≤ 1) :
    butmanTruncatedRateOfChi χ = 0 := by
  have hsq : χ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hχ]
  rw [butmanTruncatedRateOfChi_apply, max_eq_left hsq, Real.log_one, mul_zero]

/-- If an eventually nonzero coding gain sequence has consecutive absolute ratios converging to
$\chi < 1$, then $|g_n| \to 0$ and the truncated rate $\frac{1}{2}\log\max\{1, \chi^2\}$ equals
$0$. -/
theorem butman_gains_tendsto_zero_and_truncated_rate_zero_of_chi_lt_one {g : ℕ → ℝ} {χ : ℝ}
    (hg : ∀ᶠ n in atTop, g n ≠ 0)
    (hlim : Tendsto (fun n ↦ |g (n + 1) / g n|) atTop (𝓝 χ)) (hχ : χ < 1) :
    Tendsto (fun n ↦ |g n|) atTop (𝓝 0) ∧ butmanTruncatedRateOfChi χ = 0 := by
  have habs_le : |χ| ≤ 1 := by
    rw [abs_of_nonneg (ge_of_tendsto' hlim fun _ ↦ abs_nonneg _)]; exact hχ.le
  exact ⟨ratioTest_tendsto_zero_of_lt_one hg hlim hχ,
    butmanTruncatedRateOfChi_eq_zero_of_abs_le_one habs_le⟩

/-- Convergence of the gain-ratio sequence $|g_{n+1} / g_n|$ does not imply convergence of the gain
magnitudes $|g_n|$. -/
theorem exists_ratio_converges_not_abs_converges :
    ∃ g : ℕ → ℝ, (∀ n, g n ≠ 0) ∧
      (∃ χ, Tendsto (fun n ↦ |g (n + 1) / g n|) atTop (𝓝 χ)) ∧
      ¬ ∃ L, Tendsto (fun n ↦ |g n|) atTop (𝓝 L) := by
  have hconst : (fun n : ℕ ↦ |(2 : ℝ) ^ (n + 1) / (2 : ℝ) ^ n|) = fun _ ↦ (2 : ℝ) := by
    ext n
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n two_ne_zero)]; norm_num
  have hlim : Tendsto (fun n : ℕ ↦ |(2 : ℝ) ^ (n + 1) / (2 : ℝ) ^ n|) atTop (𝓝 2) :=
    hconst.symm ▸ tendsto_const_nhds
  refine ⟨fun n ↦ (2 : ℝ) ^ n, fun n ↦ pow_ne_zero n two_ne_zero, ⟨2, hlim⟩, ?_⟩
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop
    (butman_gains_unbounded_of_chi_gt_one hlim (by norm_num : (1 : ℝ) < 2)) L hL

/-- If the gain magnitudes $|g_n|$ converge to a strictly positive limit $L > 0$, then the ratio
sequence $|g_{n+1} / g_n|$ necessarily converges to $1$ and the corresponding asymptotic rate
`butmanRateOfChi 1` vanishes. -/
theorem ratio_tendsto_one_of_abs_tendsto_pos {g : ℕ → ℝ} {L : ℝ}
    (hg : Tendsto (fun n ↦ |g n|) atTop (𝓝 L)) (hL : 0 < L) :
    Tendsto (fun n ↦ |g (n + 1) / g n|) atTop (𝓝 1) ∧ butmanRateOfChi 1 = 0 := by
  have hdiv : Tendsto (fun n ↦ |g (n + 1)| / |g n|) atTop (𝓝 (L / L)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hg).div hg hL.ne'
  rw [div_self hL.ne'] at hdiv
  refine ⟨hdiv.congr (fun n ↦ (abs_div _ _).symm), ?_⟩
  rw [butmanRateOfChi_apply, one_pow, Real.log_one, mul_zero]

/-- If the coding gain magnitudes $|g_n|$ are bounded above and $|g_{n+1} / g_n| \to \chi$, then
$0 \le \chi \le 1$ and the truncated rate `butmanTruncatedRateOfChi χ` equals $0$. -/
theorem truncated_rate_zero_of_bddAbove_abs {g : ℕ → ℝ} {χ : ℝ}
    (hbdd : BddAbove (range fun n ↦ |g n|))
    (hlim : Tendsto (fun n ↦ |g (n + 1) / g n|) atTop (𝓝 χ)) :
    0 ≤ χ ∧ χ ≤ 1 ∧ butmanTruncatedRateOfChi χ = 0 := by
  have hχ0 : 0 ≤ χ := ge_of_tendsto' hlim fun _ ↦ abs_nonneg _
  have hχ1 : χ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨M, hM⟩ := hbdd
    have hatTop := butman_gains_unbounded_of_chi_gt_one hlim hgt
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hatTop (M + 1))
    linarith [hM ⟨N, rfl⟩, hN N le_rfl]
  have habs : |χ| ≤ 1 := by rw [abs_of_nonneg hχ0]; exact hχ1
  exact ⟨hχ0, hχ1, butmanTruncatedRateOfChi_eq_zero_of_abs_le_one habs⟩

/-- Geometric counterexample $g_n = 2^{-n}$ showing that when $|g_n| \to 0$, the ratio sequence
$|g_{n+1} / g_n|$ can converge to $\chi = 1 / 2 \ne 1$ with `butmanRateOfChi (1 / 2) ≠ 0`. -/
theorem counterexample_remark_1_3_zero_limit :
    (∀ n : ℕ, ((2 : ℝ)⁻¹ ^ n) ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ |(2 : ℝ)⁻¹ ^ n|) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ |(2 : ℝ)⁻¹ ^ (n + 1) / (2 : ℝ)⁻¹ ^ n|) atTop (𝓝 (2⁻¹ : ℝ)) ∧
      (2⁻¹ : ℝ) ≠ 1 ∧
      butmanRateOfChi (2⁻¹ : ℝ) ≠ 0 := by
  refine ⟨fun n ↦ pow_ne_zero n (by norm_num), ?_, ?_, by norm_num, ?_⟩
  · refine (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)).congr fun n ↦ ?_
    exact (abs_of_pos (by positivity)).symm
  · have hconst :
        (fun n : ℕ ↦ |(2 : ℝ)⁻¹ ^ (n + 1) / (2 : ℝ)⁻¹ ^ n|) = fun _ ↦ (2⁻¹ : ℝ) := by
      ext n
      rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero n (by norm_num))]; norm_num
    exact hconst.symm ▸ tendsto_const_nhds
  · rw [butmanRateOfChi_apply]
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < (2⁻¹ : ℝ) ^ 2) (by norm_num)]

/-- Perturbation amplification under unbounded feedback gains: if $|g_n| \to \infty$ and the
estimation-error perturbation satisfies $\varepsilon_n \ge \varepsilon_0 > 0$ eventually, then
both $|g_n \varepsilon_n| \to \infty$ and $|g_n| \varepsilon_n \to \infty$. -/
theorem perturbation_amplification_tendsto_atTop {g ε : ℕ → ℝ} {ε₀ : ℝ}
    (hg : Tendsto (fun n ↦ |g n|) atTop atTop) (hε₀ : 0 < ε₀)
    (hε : ∀ᶠ n in atTop, ε₀ ≤ ε n) :
    Tendsto (fun n ↦ |g n * ε n|) atTop atTop ∧
      Tendsto (fun n ↦ |g n| * ε n) atTop atTop := by
  have hmul0 : Tendsto (fun n ↦ |g n| * ε₀) atTop atTop := hg.atTop_mul_const hε₀
  have hprod : Tendsto (fun n ↦ |g n| * ε n) atTop atTop :=
    tendsto_atTop_mono' atTop
      (hε.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn (abs_nonneg _)) hmul0
  have habs : Tendsto (fun n ↦ |g n * ε n|) atTop atTop :=
    tendsto_atTop_mono' atTop
      (hε.mono fun n hn ↦ by
        dsimp only
        rw [abs_mul, abs_of_pos (hε₀.trans_le hn)]
        exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)) hmul0
  exact ⟨habs, hprod⟩

/-- Channel-input perturbation fragility for Butman's linear feedback coding scheme: perturbing the
estimation error $\Theta(\omega) - \widehat{\Theta}_k(\omega)$ at step $k + 1$ by
$\varepsilon_{k+1}$ produces channel input `butmanInput P Θ V g (k + 1) ω + g (k + 1) * ε (k + 1)`,
and whenever $K_W > 0$, $\kappa > 0$, $|g_{n+1} / g_n| \to \chi$, and
$\varepsilon_n \ge \varepsilon_0 > 0$ eventually, the additive input perturbation diverges
(`|g n * ε n| → ∞` and `|g n| * ε n → ∞`). -/
theorem butmanInput_perturbed_amplification {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) {KW c κ ε₀ : ℝ}
    {g ε : ℕ → ℝ} (hKW : 0 < KW) (hκ : 0 < κ)
    (hlim : Tendsto (fun n ↦ |g (n + 1) / g n|) atTop (𝓝 (butmanQuarticRoot KW c κ)))
    (hε₀ : 0 < ε₀) (hε : ∀ᶠ n in atTop, ε₀ ≤ ε n) :
    (∀ (k : ℕ) (ω : Ω),
      g (k + 1) * (Θ ω - butmanEstMean P Θ V g k ω + ε (k + 1)) =
        butmanInput P Θ V g (k + 1) ω + g (k + 1) * ε (k + 1)) ∧
      Tendsto (fun n ↦ |g n * ε n|) atTop atTop ∧
      Tendsto (fun n ↦ |g n| * ε n) atTop atTop := by
  refine ⟨fun k ω ↦ ?_, perturbation_amplification_tendsto_atTop
    (conclusion_C_butman_gains_unbounded hKW hκ hlim).2.2 hε₀ hε⟩
  rw [butmanInput_succ, mul_add]

end Papers.arxiv_2106_08610
