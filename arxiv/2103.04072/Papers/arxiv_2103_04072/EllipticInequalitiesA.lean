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

public import Papers.arxiv_2103_04072.Background
public import Papers.arxiv_2103_04072.Defs
public import Papers.arxiv_2103_04072.PreliminariesA
public import Papers.arxiv_2103_04072.PreliminariesA2
public import Papers.arxiv_2103_04072.PreliminariesB
public import Papers.arxiv_2103_04072.PreliminariesC

import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Section 3 Properties of Complete Elliptic Integrals (Part A)

This module formalizes Theorem 3.1 (`\label{Th4}`, `\label{Ineq3}`) and Theorem 3.2(1)
(`\label{Th5}`(1)) of Qiu, Bao, Ma, and Jiang (`arXiv:2103.04072`):
1. Strict monotonicity and range `(41/2048, 13/32)` of $f_{19}(r) = f_{18}(r)/\mathscr{K}(r)$ on
   $(0, 1)$, yielding the sharp polynomial enclosure $P(r) < \mathscr{E}(r)/\mathscr{K}(r) < Q(r)$.
2. Strict monotonicity, convexity, and ranges $(0, \log 2)$ and $(0, \infty)$ of $f_{20}$ and
   $f_{21}$ on $(0, 1)$.

## Main declarations

* `Papers.«arxiv-2103.04072».strictMonoOn_funf19`, `image_funf19_Ioo`,
  `legendreEc_div_legendreK_bounds`: Theorem 3.1.
* `Papers.«arxiv-2103.04072».strictMonoOn_funf20`, `convexOn_funf20`, `image_funf20_Ioo`,
  `strictMonoOn_funf21`, `convexOn_funf21`, `image_funf21_Ioo`: Theorem 3.2(1).

## Source correspondence

* `main.tex` (`arXiv:2103.04072`):
  - Theorem `\ref{Th4}` (`\label{Ineq3}`, `\label{f19}`), lines 542–572.
  - Theorem `\ref{Th5}`(1) (`\label{f19'}`, `\label{f20'}`, `\label{H8'}`, `\label{G9'}`,
    `\label{SignG11}`), lines 573–671.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Finset Set TauCeti.Real
open scoped Topology Nat

private lemma deriv_nonneg_of_strictMonoOn {g : ℝ → ℝ} (hg : StrictMonoOn g (Ioo 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hd : DifferentiableAt ℝ g r) : 0 ≤ deriv g r := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hnonneg : ∀ᶠ t in 𝓝[≠] r, 0 ≤ slope g r t := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[≠] r :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr)
    filter_upwards [hmem] with t ht
    rw [slope_def_field]
    rcases lt_trichotomy t r with hlt | rfl | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hg ht hr hlt).le) (sub_nonpos.mpr hlt.le)
    · simp
    · exact div_nonneg (sub_nonneg.mpr (hg hr ht hgt).le) (sub_nonneg.mpr hgt.le)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hslope hnonneg

/-! ### Theorem 3.1: Monotonicity and Range of $f_{19}$ and Bounds for $\mathscr{E}/\mathscr{K}$ -/

private def seqC19 (n : ℕ) : ℝ := seqB n / seqA n

private lemma seqC19_eq (n : ℕ) :
    seqC19 n = ((2 * (n : ℝ) + 1) ^ 2 * (26 * (n : ℝ) ^ 2 + 116 * (n : ℝ) + 123)) /
      (256 * ((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
  have ha_ne : seqA n ≠ 0 := (seqA_pos n).ne'
  have h1 : seqA (n + 1) = ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * seqA n :=
    seqA_succ n
  have h2 : seqA (n + 2) =
      ((2 * ((n + 1 : ℕ) : ℝ) + 1) / (2 * (((n + 1 : ℕ) : ℝ) + 1))) ^ 2 * seqA (n + 1) :=
    seqA_succ (n + 1)
  rw [seqC19, seqB_eq, h2, h1]
  push_cast
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : (256 * ((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) *
      (2 * (n : ℝ) + 3) ^ 2) ≠ 0 := by positivity
  field_simp [ha_ne, hd]; ring

private lemma seqC19_zero : seqC19 0 = 41 / 2048 := by
  rw [seqC19_eq]; norm_num

private lemma strictMono_seqC19 : StrictMono seqC19 := by
  refine strictMono_nat_of_lt_succ fun n : ℕ ↦ ?_
  rw [seqC19_eq, seqC19_eq]
  push_cast
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) ^ 2), sq_nonneg ((n : ℝ) ^ 3)]

/-- Theorem 3.1: $f_{19}(r) = f_{18}(r)/\mathscr{K}(r)$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf19 : StrictMonoOn funf19 (Ioo 0 1) := by
  have hB_sum : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ seqB n * x ^ n) := by
    intro x hx
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 1 * |x| ^ n)
      ((hasSum_geometric_of_lt_one (abs_nonneg x) hx).summable.mul_left 1) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (seqB_pos n), abs_pow]
    have hb_le : seqB n ≤ 1 := by
      have hc_le : seqC19 n ≤ 1 := by
        rw [seqC19_eq]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) ^ 2)]
      rw [seqC19, div_le_one (seqA_pos n)] at hc_le
      have ha_le : seqA n ≤ 1 := by
        clear hc_le
        induction n with
        | zero => rw [seqA_zero]
        | succ m ih =>
          rw [seqA_succ]
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hq0 : 0 ≤ ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 := by positivity
          have hq : ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 ≤ 1 := by
            rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (by positivity), div_le_one (by positivity)]
            linarith
          nlinarith [seqA_pos m, hq0]
      exact hc_le.trans ha_le
    exact mul_le_mul_of_nonneg_right hb_le (pow_nonneg (abs_nonneg x) n)
  have hA_sum : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ seqA n * x ^ n) := by
    intro x hx
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 1 * |x| ^ n)
      ((hasSum_geometric_of_lt_one (abs_nonneg x) hx).summable.mul_left 1) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (seqA_pos n), abs_pow]
    have ha_le : seqA n ≤ 1 := by
      induction n with
      | zero => rw [seqA_zero]
      | succ m ih =>
        rw [seqA_succ]
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hq0 : 0 ≤ ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 := by positivity
        have hq : ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (by positivity), div_le_one (by positivity)]
          linarith
        nlinarith [seqA_pos m, hq0]
    exact mul_le_mul_of_nonneg_right ha_le (pow_nonneg (abs_nonneg x) n)
  have hmono_x : StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, seqB n * x ^ n) /
      (∑' n : ℕ, seqA n * x ^ n)) (Ioo 0 1) :=
    PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono
      hB_sum hA_sum seqA_pos strictMono_seqC19
  have heq : ∀ r ∈ Ioo (0 : ℝ) 1,
      funf19 r = (∑' n : ℕ, seqB n * (r ^ 2) ^ n) / (∑' n : ℕ, seqA n * (r ^ 2) ^ n) := by
    intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hb_s := (hasSum_funf18 hr' hr.1.ne').mul_left (2 / Real.pi)
    have ha_s := hasSum_two_div_pi_mul_legendreK hr2
    have hb_val : 2 / Real.pi * funf18 r = ∑' n : ℕ, seqB n * (r ^ 2) ^ n := by
      rw [← hb_s.tsum_eq]
      congr 1; ext n; rw [pow_mul]; field_simp [Real.pi_ne_zero]
    have ha_val : 2 / Real.pi * legendreK r = ∑' n : ℕ, seqA n * (r ^ 2) ^ n := by
      rw [← ha_s.tsum_eq]
      congr 1; ext n; rw [pow_mul]
    rw [funf19_def, ← hb_val, ← ha_val]
    field_simp [Real.pi_ne_zero, (legendreK_pos hr2).ne']
  intro r hr s hs hrs
  rw [heq r hr, heq s hs]
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  exact hmono_x hr2 hs2 (by nlinarith [hr.1, hrs])

private lemma tendsto_legendreK_nhdsGT_zero : Tendsto legendreK (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  simpa [legendreK_zero] using
    hasDerivAt_legendreK_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Theorem 3.1: $f_{19}(0^+) = 41/2048$. -/
theorem tendsto_funf19_nhdsGT_zero : Tendsto funf19 (𝓝[>] 0) (𝓝 (41 / 2048)) := by
  have hdiv := tendsto_funf18_nhdsGT_zero.div tendsto_legendreK_nhdsGT_zero Real.pi_div_two_pos.ne'
  have hval : 41 * Real.pi / 4096 / (Real.pi / 2) = 41 / 2048 := by
    field_simp [Real.pi_ne_zero]; norm_num
  rwa [hval] at hdiv

/-- Theorem 3.1: $f_{19}(1^-) = 13/32$. -/
theorem tendsto_funf19_nhdsLT_one : Tendsto funf19 (𝓝[<] 1) (𝓝 (13 / 32)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hEK : Tendsto (fun r : ℝ ↦ legendreEc r / legendreK r) (𝓝[<] 1) (𝓝 0) :=
    (tendsto_legendreEc_nhds_one.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))).div_atTop
      tendsto_legendreK_nhdsLT_one
  have hpoly : Tendsto (fun r : ℝ ↦ 1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32)
      (𝓝[<] 1) (𝓝 (13 / 32)) := by
    have hc : Continuous (fun r : ℝ ↦ (1 : ℝ) - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32) := by
      fun_prop
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    norm_num
  have hr8 : Tendsto (fun r : ℝ ↦ r ^ 8) (𝓝[<] 1) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ 8) := continuous_pow 8
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    norm_num
  have hquot := (hpoly.sub hEK).div hr8 one_ne_zero
  rw [sub_zero, div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hmem] with r hr
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr.1.ne'
  dsimp only [Pi.div_apply, Pi.sub_apply]
  rw [funf19_def, funf18_def]
  field_simp [hk_ne, hr8_ne]

/-- Theorem 3.1: $f_{19}$ maps $(0, 1)$ strictly increasingly onto $(41/2048, 13/32)$. -/
theorem image_funf19_Ioo : funf19 '' Ioo 0 1 = Set.Ioo (41 / 2048) (13 / 32) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto (by norm_num : (0 : ℝ) < 1)
    strictMonoOn_funf19 ?_ tendsto_funf19_nhdsGT_zero tendsto_funf19_nhdsLT_one
  intro r hr
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hk_cont : ContinuousAt legendreK r :=
    (continuousOn_legendreK r hr2).continuousAt
      ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hr2)
  have he_cont : ContinuousAt legendreEc r := continuous_legendreEc.continuousAt
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr.1.ne'
  have hc : ContinuousAt funf19 r := by
    rw [funext funf19_def, funext funf18_def]
    fun_prop (disch := first | exact hk_ne | exact hr8_ne)
  exact hc.continuousWithinAt

/-- Theorem 3.1, equation \eqref{Ineq3}: $P(r) < \mathscr{E}(r)/\mathscr{K}(r) < Q(r)$ for
$r \in (0, 1)$. -/
theorem legendreEc_div_legendreK_bounds {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    polyP r < legendreEc r / legendreK r ∧ legendreEc r / legendreK r < polyQ r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hk_pos : 0 < legendreK r := legendreK_pos hr2
  have hr8_pos : 0 < r ^ 8 := pow_pos hr.1 8
  have hmem : funf19 r ∈ Set.Ioo (41 / 2048) (13 / 32) := by
    rw [← image_funf19_Ioo]; exact ⟨r, hr, rfl⟩
  have hlow := hmem.1
  have hup := hmem.2
  rw [funf19_def, funf18_def] at hlow hup
  have hlow' : (41 / 2048) * (r ^ 8 * legendreK r) <
      (1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32) * legendreK r - legendreEc r := by
    rw [div_div, lt_div_iff₀ (mul_pos hr8_pos hk_pos)] at hlow
    exact hlow
  have hup' : (1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32) * legendreK r - legendreEc r <
      (13 / 32) * (r ^ 8 * legendreK r) := by
    rw [div_div, div_lt_iff₀ (mul_pos hr8_pos hk_pos)] at hup
    exact hup
  constructor
  · rw [polyP_def, lt_div_iff₀ hk_pos]
    linarith
  · rw [polyQ_def, div_lt_iff₀ hk_pos]
    linarith

/-! ### Theorem 3.2(1): Monotonicity, Convexity, and Ranges of $f_{20}$ and $f_{21}$ -/

private def funG8 (r : ℝ) : ℝ :=
  (1 + (3 + r ^ 2) * (Real.artanh r / r)) *
    ((legendreK r - legendreEc r) / (r ^ 2 * legendreK r)) +
    1 - 3 * ((1 - r ^ 2) * Real.artanh r / r)

private lemma hasDerivAt_artanh_unit {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Real.artanh (1 / (1 - r ^ 2)) r := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  simpa only [one_div] using Real.hasDerivAt_artanh hr'

private lemma hasDerivAt_legendreK_unit {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt legendreK ((legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2))) r :=
  hasDerivAt_legendreK (by nlinarith [hr.1, hr.2])

private lemma hasDerivAt_legendreEc_unit {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt legendreEc ((legendreEc r - legendreK r) / r) r :=
  hasDerivAt_legendreEc (by nlinarith [hr.1, hr.2])

private lemma hasDerivAt_funf20 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funf20 ((1 / 4) * (r ^ 2 * legendreK r) * funG8 r) r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  have hd_art := hasDerivAt_artanh_unit hr
  have hd_K := hasDerivAt_legendreK_unit hr
  have hd_E := hasDerivAt_legendreEc_unit hr
  have hd_poly : HasDerivAt (fun t : ℝ ↦ 3 / 4 + t ^ 2 / 4) (r / 2) r := by
    have h := (hasDerivAt_const r (3 / 4 : ℝ)).add (((hasDerivAt_id' r).pow 2).div_const 4)
    refine h.congr_deriv ?_; ring
  have hd_mid : HasDerivAt (fun t : ℝ ↦ t - (1 - t ^ 2) * Real.artanh t)
      (2 * r * Real.artanh r) r := by
    have h := (hasDerivAt_id' r).sub
      (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_art)
    refine h.congr_deriv ?_; dsimp only [Pi.sub_apply, Pi.pow_apply]; field_simp [h1r2]; ring
  have hd_diff : HasDerivAt (fun t : ℝ ↦ legendreEc t - (1 - t ^ 2) * legendreK t)
      (r * legendreK r) r := by
    have h := hd_E.sub
      (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_K)
    refine h.congr_deriv ?_
    dsimp only [Pi.sub_apply, Pi.pow_apply]
    field_simp [hr.1.ne', h1r2]; ring
  have htot := ((hd_poly.mul hd_mid).mul hd_K).sub (hd_diff.mul hd_art)
  refine htot.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [funG8]
  field_simp [hr.1.ne', h1r2, hk_ne]; ring

private lemma strictMonoOn_artanh_div :
    StrictMonoOn (fun r : ℝ ↦ Real.artanh r / r) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    exact ((Real.continuousAt_artanh hr').div continuousAt_id hr.1.ne').continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hd : HasDerivAt (fun r : ℝ ↦ Real.artanh r / r)
        (((1 - r ^ 2)⁻¹ * r - Real.artanh r * 1) / r ^ 2) r :=
      (Real.hasDerivAt_artanh hr').div (hasDerivAt_id' r) hr.1.ne'
    rw [hd.deriv]
    have hid : ((1 - r ^ 2)⁻¹ * r - Real.artanh r * 1) / r ^ 2 =
        (r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * (1 - r ^ 2)) := by
      field_simp [hr.1.ne', h1r2.ne']
    rw [hid]
    exact div_pos (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr))
      (mul_pos (sq_pos_of_pos hr.1) h1r2)

private lemma strictMonoOn_funG8 : StrictMonoOn funG8 (Ioo 0 1) := by
  have h1 : StrictMonoOn (fun r : ℝ ↦ 1 + (3 + r ^ 2) * (Real.artanh r / r)) (Ioo 0 1) := by
    intro r hr s hs hrs
    have h3r : 0 < 3 + r ^ 2 := by positivity
    have h3s : 3 + r ^ 2 < 3 + s ^ 2 := by nlinarith [hr.1, hrs]
    have har : 0 < Real.artanh r / r :=
      zero_lt_one.trans (artanh_div_gt_one ⟨by linarith [hr.1], hr.2⟩)
    have has : Real.artanh r / r < Real.artanh s / s := strictMonoOn_artanh_div hr hs hrs
    nlinarith
  have h2 : StrictMonoOn (fun r : ℝ ↦
      (legendreK r - legendreEc r) / (r ^ 2 * legendreK r)) (Ioo 0 1) :=
    strictMonoOn_legendreK_sub_legendreEc_div_sq_mul_legendreK
  have h3 : StrictMonoOn (fun r : ℝ ↦ 1 - 3 * ((1 - r ^ 2) * Real.artanh r / r)) (Ioo 0 1) := by
    intro r hr s hs hrs
    have hanti := strictAntiOn_one_sub_sq_mul_artanh_div hr hs hrs
    linarith
  intro r hr s hs hrs
  dsimp only [funG8]
  have h1_pos : 0 < 1 + (3 + r ^ 2) * (Real.artanh r / r) := by
    have har : 1 < Real.artanh r / r := artanh_div_gt_one ⟨by linarith [hr.1], hr.2⟩
    nlinarith [sq_nonneg r]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h2_pos : 0 < (legendreK r - legendreEc r) / (r ^ 2 * legendreK r) := by
    have hke : legendreEc r < legendreK r := legendreEc_lt_legendreK hr
    exact div_pos (sub_pos.mpr hke) (mul_pos (sq_pos_of_pos hr.1) (legendreK_pos hr2))
  have h1_lt := h1 hr hs hrs
  have h2_lt := h2 hr hs hrs
  have h3_lt := h3 hr hs hrs
  nlinarith

private lemma tendsto_legendreK_sub_legendreEc_div_sq_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (legendreK r - legendreEc r) / r ^ 2) (𝓝[>] 0) (𝓝 (Real.pi / 4)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hpoly : Tendsto (fun r : ℝ ↦ 1 / 2 + r ^ 2 / 16 + r ^ 4 / 32) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc : Continuous (fun r : ℝ ↦ (1 : ℝ) / 2 + r ^ 2 / 16 + r ^ 4 / 32) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have hr6 : Tendsto (fun r : ℝ ↦ r ^ 6) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ 6) := continuous_pow 6
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have hlim := (hpoly.mul tendsto_legendreK_nhdsGT_zero).add (hr6.mul tendsto_funf18_nhdsGT_zero)
  have hrhs : 1 / 2 * (Real.pi / 2) + 0 * (41 * Real.pi / 4096) = Real.pi / 4 := by ring
  rw [hrhs] at hlim
  refine hlim.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funf18_def]
  field_simp [hr.1.ne']; ring

private lemma tendsto_funG8_nhdsGT_zero : Tendsto funG8 (𝓝[>] 0) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hart : Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_artanh_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 fun _ hu ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hu).ne')
  have h1mr2_art : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * Real.artanh r / r) (𝓝[>] 0) (𝓝 1) :=
    tendsto_one_sub_sq_mul_artanh_div_nhdsGT_zero
  have hKE : Tendsto (fun r : ℝ ↦ (legendreK r - legendreEc r) / (r ^ 2 * legendreK r))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hdiv := tendsto_legendreK_sub_legendreEc_div_sq_nhdsGT_zero.div
      tendsto_legendreK_nhdsGT_zero Real.pi_div_two_pos.ne'
    have hval : Real.pi / 4 / (Real.pi / 2) = 1 / 2 := by field_simp [Real.pi_ne_zero]; norm_num
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hmem] with r _ using div_div _ _ _
  have h3r2 : Tendsto (fun r : ℝ ↦ 3 + r ^ 2) (𝓝[>] 0) (𝓝 3) := by
    have hc : Continuous (fun r : ℝ ↦ (3 : ℝ) + r ^ 2) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have htot := (((tendsto_const_nhds (x := (1 : ℝ))).add (h3r2.mul hart)).mul hKE).add
    (tendsto_const_nhds (x := (1 : ℝ))) |>.sub (h1mr2_art.const_mul 3)
  rw [show (1 + 3 * 1) * (1 / 2) + 1 - 3 * 1 = (0 : ℝ) by norm_num] at htot
  exact htot

private lemma funG8_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < funG8 r := by
  by_contra hle
  push Not at hle
  have hlt_all : ∀ s ∈ Ioo (0 : ℝ) r, funG8 s < funG8 r := fun s hs ↦
    strictMonoOn_funG8 ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2
  have hlim_le : 0 ≤ funG8 r := by
    refine le_of_tendsto tendsto_funG8_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs using (hlt_all s hs).le
  have hr2 : r / 2 ∈ Ioo (0 : ℝ) r := ⟨half_pos hr.1, half_lt_self hr.1⟩
  have hstrict := hlt_all (r / 2) hr2
  have hlim_le2 : 0 ≤ funG8 (r / 2) := by
    refine le_of_tendsto tendsto_funG8_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hr2.1] with s hs using
      (strictMonoOn_funG8 ⟨hs.1, (hs.2.trans hr2.2).trans hr.2⟩
        ⟨hr2.1, hr2.2.trans hr.2⟩ hs.2).le
  linarith

private lemma continuousAt_legendreK_of_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt legendreK r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  exact (continuousOn_legendreK r hr2).continuousAt
    ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hr2)

private lemma continuousAt_legendreEc_of_Ioo {r : ℝ} (_ : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt legendreEc r :=
  continuous_legendreEc.continuousAt

private lemma continuousAt_artanh_of_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt Real.artanh r :=
  (Real.hasDerivAt_artanh ⟨by linarith [hr.1], hr.2⟩).continuousAt

private lemma continuousAt_legendreK_zero : ContinuousAt legendreK 0 :=
  (continuousOn_legendreK 0 (by norm_num)).continuousAt
    ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds (by norm_num))

private lemma continuousAt_legendreEc_zero : ContinuousAt legendreEc 0 :=
  continuous_legendreEc.continuousAt

private lemma continuousAt_artanh_zero : ContinuousAt Real.artanh 0 :=
  (Real.hasDerivAt_artanh (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)).continuousAt

private lemma continuousAt_funf20 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : ContinuousAt funf20 r := by
  have hK_cont := continuousAt_legendreK_of_Ioo hr
  have hE_cont := continuousAt_legendreEc_of_Ioo hr
  have hart_cont := continuousAt_artanh_of_Ioo hr
  rw [funext funf20_def]
  fun_prop

private lemma differentiableAt_deriv_funf20 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv funf20) r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have heq : deriv funf20 =ᶠ[𝓝 r] fun t : ℝ ↦ 1 / 4 * (t ^ 2 * legendreK t) * funG8 t := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using (hasDerivAt_funf20 ht).deriv
  have hK_diff : DifferentiableAt ℝ legendreK r := (hasDerivAt_legendreK hr2).differentiableAt
  have hE_diff : DifferentiableAt ℝ legendreEc r := (hasDerivAt_legendreEc hr2).differentiableAt
  have hart_diff : DifferentiableAt ℝ Real.artanh r :=
    (Real.hasDerivAt_artanh ⟨by linarith [hr.1], hr.2⟩).differentiableAt
  have hG8_diff : DifferentiableAt ℝ funG8 r := by
    unfold funG8
    have hk_ne : r ^ 2 * legendreK r ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hr.1.ne') (legendreK_pos hr2).ne'
    fun_prop (disch := first | exact hr.1.ne' | exact hk_ne)
  have hprod_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ 1 / 4 * (t ^ 2 * legendreK t) * funG8 t) r := by
    fun_prop
  exact hprod_diff.congr_of_eventuallyEq heq

/-- Theorem 3.2(1): $f_{20}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf20 : StrictMonoOn funf20 (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro r hr
    exact (continuousAt_funf20 hr).continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(hasDerivAt_funf20 hr).deriv]
    have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    exact mul_pos (mul_pos (by norm_num) (mul_pos (sq_pos_of_pos hr.1) (legendreK_pos hr2)))
      (funG8_pos hr)

/-- Theorem 3.2(1): $f_{20}$ is convex on $(0, 1)$. -/
theorem convexOn_funf20 : ConvexOn ℝ (Ioo 0 1) funf20 := by
  have hderiv_mono : StrictMonoOn (deriv funf20) (Ioo 0 1) := by
    intro r hr s hs hrs
    rw [(hasDerivAt_funf20 hr).deriv, (hasDerivAt_funf20 hs).deriv]
    have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hG7_r : 0 < r ^ 2 * legendreK r := mul_pos (sq_pos_of_pos hr.1) (legendreK_pos hr2)
    have hG7_lt : r ^ 2 * legendreK r < s ^ 2 * legendreK s := by
      have hsq : r ^ 2 < s ^ 2 := by nlinarith [hr.1, hrs]
      have hK : legendreK r < legendreK s :=
        strictMonoOn_legendreK ⟨hr.1.le, hr.2⟩ ⟨hs.1.le, hs.2⟩ hrs
      nlinarith [legendreK_pos hr2]
    have hG8_r : 0 < funG8 r := funG8_pos hr
    have hG8_lt : funG8 r < funG8 s := strictMonoOn_funG8 hr hs hrs
    nlinarith
  refine convexOn_of_deriv2_nonneg (convex_Ioo 0 1) ?_ ?_ ?_ ?_
  · intro r hr
    exact (continuousAt_funf20 hr).continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact (hasDerivAt_funf20 hr).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact (differentiableAt_deriv_funf20 hr).differentiableWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact deriv_nonneg_of_strictMonoOn hderiv_mono hr (differentiableAt_deriv_funf20 hr)

/-- Theorem 3.2(1): $f_{20}(0^+) = 0$. -/
theorem tendsto_funf20_nhdsGT_zero : Tendsto funf20 (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt funf20 0 := by
    have hK_cont := continuousAt_legendreK_zero
    have hE_cont := continuousAt_legendreEc_zero
    have hart_cont := continuousAt_artanh_zero
    rw [funext funf20_def]
    fun_prop
  have hval : funf20 0 = 0 := by
    rw [funf20_def, Real.artanh_zero]; norm_num
  have ht : Tendsto funf20 (𝓝[>] 0) (𝓝 (funf20 0)) :=
    hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [hval] at ht

private lemma legendreEc_sub_one_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 ≤ legendreEc r - 1 ∧ legendreEc r - 1 ≤ (1 - r ^ 2) * legendreK r := by
  have hmem : Ioo r 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT hr.2
  have hE_lim : Tendsto legendreEc (𝓝[<] 1) (𝓝 1) :=
    tendsto_legendreEc_nhds_one.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  constructor
  · rw [sub_nonneg]
    refine le_of_tendsto hE_lim ?_
    filter_upwards [hmem] with s hs
    exact (strictAntiOn_legendreEc.antitoneOn (Set.mem_Ici.mpr hr.1.le)
      (Set.mem_Ici.mpr (by linarith [hr.1, hs.1])) hs.1.le)
  · have hle_s : ∀ s ∈ Ioo r 1,
        legendreEc r - (1 - r ^ 2) * legendreK r ≤ legendreEc s := by
      intro s hs
      have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      have hs2 : s ^ 2 < 1 := by nlinarith [hr.1, hs.1, hs.2]
      have hsr := hasSum_legendreEc_sub_sq_mul_legendreK_div_sq hr.1.ne' hr2
      have hss := hasSum_legendreEc_sub_sq_mul_legendreK_div_sq (hr.1.trans hs.1).ne' hs2
      have hsub_le : (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2 ≤
          (legendreEc s - (1 - s ^ 2) * legendreK s) / s ^ 2 := by
        rw [← hsr.tsum_eq, ← hss.tsum_eq]
        refine hsr.summable.tsum_le_tsum (fun n ↦ ?_) hss.summable
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have ha := (seqA_pos n).le
        have hpow : r ^ (2 * n) ≤ s ^ (2 * n) :=
          pow_le_pow_left₀ hr.1.le hs.1.le (2 * n)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
      have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos (hr.1.trans hs.1)
      have hmul : legendreEc r - (1 - r ^ 2) * legendreK r ≤
          legendreEc s - (1 - s ^ 2) * legendreK s := by
        rw [div_le_div_iff₀ hr_sq_pos hs_sq_pos] at hsub_le
        have hnn : 0 ≤ (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2 := by
          rw [← hsr.tsum_eq]
          exact tsum_nonneg fun n ↦ mul_nonneg (by have := (seqA_pos n).le; positivity)
            (pow_nonneg hr.1.le (2 * n))
        have hnum_nn : 0 ≤ legendreEc r - (1 - r ^ 2) * legendreK r :=
          (div_nonneg_iff.mp hnn).resolve_right
            (fun h ↦ by linarith [h.2]) |>.1
        have hsq_le : r ^ 2 ≤ s ^ 2 := by nlinarith [hr.1, hs.1]
        nlinarith
      have h1ms2 : 0 ≤ (1 - s ^ 2) * legendreK s :=
        mul_nonneg (by linarith) (legendreK_pos hs2).le
      linarith
    have hle_ev : ∀ᶠ s in 𝓝[<] 1,
        legendreEc r - (1 - r ^ 2) * legendreK r ≤ legendreEc s := by
      filter_upwards [hmem] with s hs using hle_s s hs
    have hlim_le : legendreEc r - (1 - r ^ 2) * legendreK r ≤ 1 :=
      ge_of_tendsto hE_lim hle_ev
    linarith

private lemma tendsto_one_sub_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun r : ℝ ↦ (1 : ℝ) - r) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 2
    norm_num
  · filter_upwards [hmem] with r hr using sub_pos.mpr hr.2

private lemma tendsto_one_sub_sq_mul_log_sq_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * (Real.log (1 - r)) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hinv_atTop : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsGT_zero
  have hlog_pow : Tendsto (fun u : ℝ ↦ (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
    simp only [one_mul, add_zero]
  have hcomp := hlog_pow.comp hinv_atTop
  have h1pr : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
    have hc : Continuous (fun r : ℝ ↦ (1 : ℝ) + r) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have hprod := h1pr.mul hcomp
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [hmem] with r hr
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  simp only [Function.comp_apply, Real.log_inv, neg_sq]
  field_simp [h1mr.ne']; ring

private lemma tendsto_one_sub_mul_log_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (1 - r) * Real.log (1 - r)) (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hinv_atTop : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsGT_zero
  have hlog1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp only [pow_one, one_mul, add_zero]
  have hcomp := (hlog1.comp hinv_atTop).neg
  rw [neg_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [hmem] with r hr
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  simp only [Function.comp_apply, Real.log_inv]
  field_simp [h1mr.ne']

/-- Theorem 3.2(1): $f_{20}(1^-) = \log 2$. -/
theorem tendsto_funf20_nhdsLT_one : Tendsto funf20 (𝓝[<] 1) (𝓝 (Real.log 2)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hK_sub : Tendsto (fun r : ℝ ↦ legendreK r - Real.log (4 / √(1 - r ^ 2)))
      (𝓝[<] 1) (𝓝 0) := tendsto_legendreK_sub_log_nhdsLT_one
  have hK_log_prod :
      Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r * (-Real.log (1 - r))) (𝓝[<] 1) (𝓝 0) := by
    have hpart1 : Tendsto (fun r : ℝ ↦
        (1 - r ^ 2) * (legendreK r - Real.log (4 / √(1 - r ^ 2))) * (-Real.log (1 - r)))
        (𝓝[<] 1) (𝓝 0) := by
      have h1 := (tendsto_one_sub_mul_log_nhdsLT_one.neg).mul hK_sub
      have h1pr : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
        have hc : Continuous (fun r : ℝ ↦ (1 : ℝ) + r) := by fun_prop
        convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
      have h2 := h1pr.mul h1
      rw [neg_zero, mul_zero, mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hmem] with r _ using by ring
    have hpart2 : Tendsto (fun r : ℝ ↦
        (1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2)) * (-Real.log (1 - r)))
        (𝓝[<] 1) (𝓝 0) := by
      have h1pr : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
        have hc : Continuous (fun r : ℝ ↦ (1 : ℝ) + r) := by fun_prop
        convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
      have hlog1pr : Tendsto (fun r : ℝ ↦ Real.log (1 + r)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
        have hc : ContinuousAt (fun r : ℝ ↦ Real.log (1 + r)) 1 :=
          (Real.continuousAt_log (by norm_num : (1 : ℝ) + 1 ≠ 0)).comp
            ((continuous_const.add continuous_id).continuousAt)
        have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at ht
        exact ht
      have hconst_part : Tendsto (fun r : ℝ ↦
          (1 + r) * (Real.log 4 - 1 / 2 * Real.log (1 + r)) *
            (-(1 - r) * Real.log (1 - r))) (𝓝[<] 1) (𝓝 0) := by
        have h := ((h1pr.mul ((tendsto_const_nhds (x := Real.log 4)).sub
          (hlog1pr.const_mul (1 / 2)))).mul tendsto_one_sub_mul_log_nhdsLT_one.neg)
        rw [neg_zero, mul_zero] at h
        refine h.congr' ?_
        filter_upwards [hmem] with r _ using by ring
      have hsq_part := tendsto_one_sub_sq_mul_log_sq_nhdsLT_one.const_mul (1 / 2 : ℝ)
      rw [mul_zero] at hsq_part
      have hsum := hconst_part.add hsq_part
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [hmem] with r hr
      have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
      have h1pr_pos : 0 < 1 + r := by linarith [hr.1]
      have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr h1mr2).ne', Real.log_sqrt h1mr2.le,
        show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.log_mul h1pr_pos.ne' h1mr.ne']
      ring
    have hsum := hpart1.add hpart2
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hmem] with r _ using by ring
  have hE_log : Tendsto (fun r : ℝ ↦ (legendreEc r - 1) * (-Real.log (1 - r))) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_log_prod ?_ ?_
    · filter_upwards [hmem] with r hr
      have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
      have hlog_nn : 0 ≤ -Real.log (1 - r) :=
        neg_nonneg.mpr (Real.log_nonpos h1mr.le (by linarith [hr.1]))
      exact mul_nonneg (legendreEc_sub_one_le hr).1 hlog_nn
    · filter_upwards [hmem] with r hr
      have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
      have hlog_nn : 0 ≤ -Real.log (1 - r) :=
        neg_nonneg.mpr (Real.log_nonpos h1mr.le (by linarith [hr.1]))
      exact mul_le_mul_of_nonneg_right (legendreEc_sub_one_le hr).2 hlog_nn
  have hmain1 : Tendsto (fun r : ℝ ↦
      r * (3 + r ^ 2) / 4 * (legendreK r - Real.log (4 / √(1 - r ^ 2)))) (𝓝[<] 1) (𝓝 0) := by
    have hp : Tendsto (fun r : ℝ ↦ r * (3 + r ^ 2) / 4) (𝓝[<] 1) (𝓝 1) := by
      have hc : Continuous (fun r : ℝ ↦ r * (3 + r ^ 2) / 4) := by fun_prop
      convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    simpa using hp.mul hK_sub
  have hlog1pr : Tendsto (fun r : ℝ ↦ Real.log (1 + r)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ Real.log (1 + r)) 1 :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) + 1 ≠ 0)).comp
        ((continuous_const.add continuous_id).continuousAt)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at ht
    exact ht
  have hmain2 : Tendsto (fun r : ℝ ↦
      r * (3 + r ^ 2) / 4 * (Real.log 4 - 1 / 2 * Real.log (1 + r)) -
        1 / 2 * legendreEc r * Real.log (1 + r)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have hp : Tendsto (fun r : ℝ ↦ r * (3 + r ^ 2) / 4) (𝓝[<] 1) (𝓝 1) := by
      have hc : Continuous (fun r : ℝ ↦ r * (3 + r ^ 2) / 4) := by fun_prop
      convert hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 2
      norm_num
    have hE2 : Tendsto (fun r : ℝ ↦ 1 / 2 * legendreEc r) (𝓝[<] 1) (𝓝 (1 / 2 * 1)) :=
      (tendsto_legendreEc_nhds_one.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))).const_mul (1 / 2)
    have htot := (hp.mul ((tendsto_const_nhds (x := Real.log 4)).sub
      (hlog1pr.const_mul (1 / 2)))).sub (hE2.mul hlog1pr)
    have hval : 1 * (Real.log 4 - 1 / 2 * Real.log 2) - 1 / 2 * 1 * Real.log 2 = Real.log 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    rw [hval] at htot
    exact htot
  have hmain3 : Tendsto (fun r : ℝ ↦
      1 / 8 * (r ^ 2 + r + 4) * ((1 - r) * Real.log (1 - r))) (𝓝[<] 1) (𝓝 0) := by
    have hp : Tendsto (fun r : ℝ ↦ 1 / 8 * (r ^ 2 + r + 4)) (𝓝[<] 1) (𝓝 (3 / 4)) := by
      have hc : Continuous (fun r : ℝ ↦ 1 / 8 * (r ^ 2 + r + 4)) := by fun_prop
      convert hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 2
      norm_num
    simpa using hp.mul tendsto_one_sub_mul_log_nhdsLT_one
  have hmain4 : Tendsto (fun r : ℝ ↦
      (1 / 2 - (3 + r ^ 2) / 8) * ((1 - r ^ 2) * legendreK r) * Real.log (1 + r))
      (𝓝[<] 1) (𝓝 0) := by
    have hp : Tendsto (fun r : ℝ ↦ 1 / 2 - (3 + r ^ 2) / 8) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ 1 / 2 - (3 + r ^ 2) / 8) := by fun_prop
      convert hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 2
      norm_num
    simpa using (hp.mul tendsto_one_sub_sq_mul_legendreK_nhdsLT_one).mul hlog1pr
  have hmain5 : Tendsto (fun r : ℝ ↦
      (1 / 2 - (3 + r ^ 2) / 8) * ((1 - r ^ 2) * legendreK r * (-Real.log (1 - r))))
      (𝓝[<] 1) (𝓝 0) := by
    have hp : Tendsto (fun r : ℝ ↦ 1 / 2 - (3 + r ^ 2) / 8) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ 1 / 2 - (3 + r ^ 2) / 8) := by fun_prop
      convert hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 2
      norm_num
    simpa using hp.mul hK_log_prod
  have hsum := (((hmain1.add hmain2).sub (hE_log.const_mul (1 / 2))).add hmain3).add
    (hmain4.add hmain5)
  have hzero_sum : 0 + Real.log 2 - 1 / 2 * 0 + 0 + (0 + 0) = Real.log 2 := by ring
  rw [hzero_sum] at hsum
  refine hsum.congr' ?_
  filter_upwards [hmem] with r hr
  have hr' : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2.le⟩
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have h1pr_pos : 0 < 1 + r := by linarith [hr.1]
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [funf20_def, Real.artanh_eq_half_log hr', Real.log_div h1pr_pos.ne' h1mr.ne',
    Real.log_div (by norm_num) (Real.sqrt_pos.mpr h1mr2).ne', Real.log_sqrt h1mr2.le,
    show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.log_mul h1pr_pos.ne' h1mr.ne']
  ring

/-- Theorem 3.2(1): $f_{20}$ maps $(0, 1)$ strictly increasingly onto $(0, \log 2)$. -/
theorem image_funf20_Ioo : funf20 '' Ioo 0 1 = Set.Ioo 0 (Real.log 2) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto (by norm_num : (0 : ℝ) < 1)
    strictMonoOn_funf20 ?_ tendsto_funf20_nhdsGT_zero tendsto_funf20_nhdsLT_one
  intro r hr
  exact (continuousAt_funf20 hr).continuousWithinAt

private def funG9 (r : ℝ) : ℝ :=
  (40 * r - r ^ 3 + (120 + r ^ 2) * (1 - r ^ 2) * Real.artanh r) * legendreEc r -
    (1 - r ^ 2) * (40 * r + r ^ 3 + (120 - 41 * r ^ 2 + 3 * r ^ 4) * Real.artanh r) * legendreK r

private def funG10 (r : ℝ) : ℝ :=
  4 * (40 - (2 * r ^ 3 + 79 * r) * Real.artanh r - r ^ 2) * legendreEc r -
    (160 - (15 * r ^ 5 - 131 * r ^ 3 + 280 * r) * Real.artanh r - r ^ 4 - 120 * r ^ 2) * legendreK r

private def funG12 (r : ℝ) : ℝ :=
  (1 - r ^ 2) * (30 * r ^ 4 - 127 * r ^ 2 + 158) * Real.artanh r +
    6 * r ^ 5 - 126 * r ^ 3 + 202 * r

private def funG11 (r : ℝ) : ℝ :=
  2 * funG12 r * legendreK r +
    ((47 * r ^ 4 + 469 * r ^ 2 - 352) * Real.artanh r + 5 * r ^ 3 - 368 * r) * legendreEc r

private lemma hasDerivAt_funf21 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funf21 (funG9 r / (160 * r * (1 - r ^ 2))) r := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hd_art := hasDerivAt_artanh_unit hr
  have hd_K := hasDerivAt_legendreK_unit hr
  have hd_E := hasDerivAt_legendreEc_unit hr
  have hd_diff : HasDerivAt (fun t : ℝ ↦ legendreEc t - (1 - t ^ 2) * legendreK t)
      (r * legendreK r) r := by
    have h := hd_E.sub (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_K)
    refine h.congr_deriv ?_
    dsimp only [Pi.sub_apply, Pi.pow_apply]; field_simp [hr.1.ne', h1r2]; ring
  have hd_poly : HasDerivAt (fun t : ℝ ↦ 3 / 4 + t ^ 2 / 160) (r / 80) r := by
    have h := (hasDerivAt_const r (3 / 4 : ℝ)).add (((hasDerivAt_id' r).pow 2).div_const 160)
    refine h.congr_deriv ?_; ring
  have hd_mid : HasDerivAt (fun t : ℝ ↦ t - (1 - t ^ 2) * Real.artanh t)
      (2 * r * Real.artanh r) r := by
    have h := (hasDerivAt_id' r).sub
      (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_art)
    refine h.congr_deriv ?_; dsimp only [Pi.sub_apply, Pi.pow_apply]; field_simp [h1r2]; ring
  have htot := (hd_diff.mul hd_art).sub ((hd_poly.mul hd_mid).mul hd_K)
  refine htot.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [funG9]
  field_simp [hr.1.ne', h1r2]; ring

private lemma hasDerivAt_funG9 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funG9 (funG10 r) r := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hd_art := hasDerivAt_artanh_unit hr
  have hd_K := hasDerivAt_legendreK_unit hr
  have hd_E := hasDerivAt_legendreEc_unit hr
  have hd_cE : HasDerivAt
      (fun t : ℝ ↦ 40 * t - t ^ 3 + (120 + t ^ 2) * (1 - t ^ 2) * Real.artanh t)
      (40 - 3 * r ^ 2 + (120 + r ^ 2) + (2 * r * (1 - r ^ 2) + (120 + r ^ 2) * (-2 * r)) *
        Real.artanh r) r := by
    have h1 := ((hasDerivAt_id' r).const_mul 40).sub ((hasDerivAt_id' r).pow 3)
    have h2a := (hasDerivAt_const r (120 : ℝ)).add ((hasDerivAt_id' r).pow 2)
    have h2b := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)
    have htot := h1.add ((h2a.mul h2b).mul hd_art)
    refine htot.congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp [h1r2]; ring
  have hd_cK : HasDerivAt
      (fun t : ℝ ↦ (1 - t ^ 2) * (40 * t + t ^ 3 + (120 - 41 * t ^ 2 + 3 * t ^ 4) * Real.artanh t))
      ((-2 * r) * (40 * r + r ^ 3 + (120 - 41 * r ^ 2 + 3 * r ^ 4) * Real.artanh r) +
        (1 - r ^ 2) * (40 + 3 * r ^ 2 + (-82 * r + 12 * r ^ 3) * Real.artanh r) +
        (120 - 41 * r ^ 2 + 3 * r ^ 4)) r := by
    have h1 := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)
    have h2a := ((hasDerivAt_id' r).const_mul 40).add ((hasDerivAt_id' r).pow 3)
    have h2b := ((hasDerivAt_const r (120 : ℝ)).sub (((hasDerivAt_id' r).pow 2).const_mul 41)).add
      (((hasDerivAt_id' r).pow 4).const_mul 3)
    have htot := h1.mul (h2a.add (h2b.mul hd_art))
    refine htot.congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp [h1r2]; ring
  have htot := (hd_cE.mul hd_E).sub (hd_cK.mul hd_K)
  refine htot.congr_deriv ?_
  rw [funG10]
  field_simp [hr.1.ne', h1r2]; ring

private lemma hasDerivAt_funG10 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funG10 (funG11 r / (1 - r ^ 2)) r := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hd_art := hasDerivAt_artanh_unit hr
  have hd_K := hasDerivAt_legendreK_unit hr
  have hd_E := hasDerivAt_legendreEc_unit hr
  have hd_cE : HasDerivAt
      (fun t : ℝ ↦ 4 * (40 - (2 * t ^ 3 + 79 * t) * Real.artanh t - t ^ 2))
      (4 * (-((6 * r ^ 2 + 79) * Real.artanh r +
        (2 * r ^ 3 + 79 * r) / (1 - r ^ 2)) - 2 * r)) r := by
    have h1 := (((hasDerivAt_id' r).pow 3).const_mul 2).add ((hasDerivAt_id' r).const_mul 79)
    have htot := (((hasDerivAt_const r (40 : ℝ)).sub (h1.mul hd_art)).sub
      ((hasDerivAt_id' r).pow 2)).const_mul 4
    refine htot.congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp [h1r2]; ring
  have hd_cK : HasDerivAt
      (fun t : ℝ ↦ 160 - (15 * t ^ 5 - 131 * t ^ 3 + 280 * t) * Real.artanh t -
        t ^ 4 - 120 * t ^ 2)
      (-((75 * r ^ 4 - 393 * r ^ 2 + 280) * Real.artanh r +
        (15 * r ^ 5 - 131 * r ^ 3 + 280 * r) / (1 - r ^ 2)) - 4 * r ^ 3 - 240 * r) r := by
    have h1 := ((((hasDerivAt_id' r).pow 5).const_mul 15).sub
      (((hasDerivAt_id' r).pow 3).const_mul 131)).add ((hasDerivAt_id' r).const_mul 280)
    have htot := (((hasDerivAt_const r (160 : ℝ)).sub (h1.mul hd_art)).sub
      ((hasDerivAt_id' r).pow 4)).sub (((hasDerivAt_id' r).pow 2).const_mul 120)
    refine htot.congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp [h1r2]; ring
  have htot := (hd_cE.mul hd_E).sub (hd_cK.mul hd_K)
  refine htot.congr_deriv ?_
  rw [funG11, funG12]
  field_simp [hr.1.ne', h1r2]; ring

private lemma funG12_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < funG12 r := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hart_pos : 0 < Real.artanh r := Real.artanh_pos hr
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hpoly1 : 0 < 30 * r ^ 4 - 127 * r ^ 2 + 158 := by
    nlinarith [sq_nonneg (r ^ 2 - 2)]
  have hpoly2 : 0 < 6 * r ^ 4 - 126 * r ^ 2 + 202 := by
    nlinarith [sq_nonneg (r ^ 2 - 1)]
  rw [funG12]
  have h1 : 0 < (1 - r ^ 2) * (30 * r ^ 4 - 127 * r ^ 2 + 158) * Real.artanh r := by positivity
  have h2 : 0 < 6 * r ^ 5 - 126 * r ^ 3 + 202 * r := by
    have heq : 6 * r ^ 5 - 126 * r ^ 3 + 202 * r = r * (6 * r ^ 4 - 126 * r ^ 2 + 202) := by ring
    rw [heq]; exact mul_pos hr.1 hpoly2
  linarith

private lemma funG11_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < funG11 r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hk_pos : 0 < legendreK r := legendreK_pos hr2
  have he_pos : 0 < legendreEc r :=
    (mul_pos (by linarith) hk_pos).trans_le (one_sub_sq_mul_legendreK_le_legendreEc hr2)
  have hup := (legendreEc_div_legendreK_bounds hr).2
  rw [div_lt_iff₀ hk_pos] at hup
  have hQ_lt : polyQ r < (2 - r ^ 2) / 2 := by
    rw [polyQ_def]
    have hr4 : 0 < r ^ 4 := pow_pos hr.1 4
    have hr6 : 0 < r ^ 6 := pow_pos hr.1 6
    have hr8 : 0 < r ^ 8 := pow_pos hr.1 8
    linarith
  have hEK : legendreEc r < ((2 - r ^ 2) / 2) * legendreK r :=
    hup.trans (mul_lt_mul_of_pos_right hQ_lt hk_pos)
  have h2mr2 : 0 < 2 - r ^ 2 := by linarith
  have hK_gt : (2 / (2 - r ^ 2)) * legendreEc r < legendreK r := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2mr2]; linarith
  have hg12 := funG12_pos hr
  have hf10 := funf10_gt hr
  have hlow : 2 * funG12 r * ((2 / (2 - r ^ 2)) * legendreEc r) +
      ((47 * r ^ 4 + 469 * r ^ 2 - 352) * Real.artanh r + 5 * r ^ 3 - 368 * r) * legendreEc r <
      funG11 r := by
    rw [funG11]
    nlinarith
  have hid : 2 * funG12 r * ((2 / (2 - r ^ 2)) * legendreEc r) +
      ((47 * r ^ 4 + 469 * r ^ 2 - 352) * Real.artanh r + 5 * r ^ 3 - 368 * r) * legendreEc r =
      (r ^ 5 * legendreEc r / (2 - r ^ 2)) * funf10 r := by
    rw [funG12, funf10_def]
    field_simp [h2mr2.ne', hr.1.ne']; ring
  rw [hid] at hlow
  have hr5_pos : 0 < r ^ 5 := pow_pos hr.1 5
  exact (mul_pos (div_pos (mul_pos hr5_pos he_pos) h2mr2) (by linarith)).trans hlow

private lemma strictMonoOn_funG10 : StrictMonoOn funG10 (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro r hr
    have hK_cont := continuousAt_legendreK_of_Ioo hr
    have hE_cont := continuousAt_legendreEc_of_Ioo hr
    have hart_cont := continuousAt_artanh_of_Ioo hr
    unfold funG10; fun_prop
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(hasDerivAt_funG10 hr).deriv]
    exact div_pos (funG11_pos hr) (by nlinarith [hr.1, hr.2])

private lemma funG10_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < funG10 r := by
  have hc : ContinuousAt funG10 0 := by
    have hK_cont := continuousAt_legendreK_zero
    have hE_cont := continuousAt_legendreEc_zero
    have hart_cont := continuousAt_artanh_zero
    unfold funG10; fun_prop
  have hval : funG10 0 = 0 := by
    simp [funG10, Real.artanh_zero, legendreK_zero, legendreEc_zero]; ring
  have hlim : Tendsto funG10 (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto funG10 (𝓝[>] 0) (𝓝 (funG10 0)) :=
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hval] at ht
  by_contra hle; push Not at hle
  have hlt_all : ∀ s ∈ Ioo (0 : ℝ) r, funG10 s < funG10 r := fun s hs ↦
    strictMonoOn_funG10 ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2
  have hlim_le : 0 ≤ funG10 r := le_of_tendsto hlim
    (by filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs using (hlt_all s hs).le)
  have hr2 : r / 2 ∈ Ioo (0 : ℝ) r := ⟨half_pos hr.1, half_lt_self hr.1⟩
  have hlim_le2 : 0 ≤ funG10 (r / 2) := le_of_tendsto hlim
    (by filter_upwards [Ioo_mem_nhdsGT hr2.1] with s hs using
      (strictMonoOn_funG10 ⟨hs.1, (hs.2.trans hr2.2).trans hr.2⟩
        ⟨hr2.1, hr2.2.trans hr.2⟩ hs.2).le)
  linarith [hlt_all (r / 2) hr2]

private lemma strictMonoOn_funG9_div : StrictMonoOn (fun r : ℝ ↦ funG9 r / r) (Ioo 0 1) := by
  intro r hr s hs hrs
  let b : ℝ := (s + 1) / 2
  have hb_lt1 : b < 1 := by dsimp only [b]; linarith [hs.2]
  have hs_lt_b : s < b := by dsimp only [b]; linarith [hs.2]
  have hsub : Ioo (0 : ℝ) b ⊆ Ioo 0 1 := fun t ht ↦ ⟨ht.1, ht.2.trans hb_lt1⟩
  have hmono_b : StrictMonoOn (fun t : ℝ ↦ funG9 t / t) (Ioo 0 b) := by
    refine PaperLib.Real.strictMonoOn_div_of_deriv_div (f := funG9) (g := id) (a := 0) (b := b)
      ?_ continuous_id.continuousOn ?_ differentiable_id.differentiableOn ?_ ?_ rfl ?_
    · intro t ht
      have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.trans_lt hb_lt1⟩
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2, hb_lt1]
      have hK_cont : ContinuousAt legendreK t :=
        (continuousOn_legendreK t ht2).continuousAt
          ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds ht2)
      have hE_cont : ContinuousAt legendreEc t := continuous_legendreEc.continuousAt
      have hart_cont : ContinuousAt Real.artanh t := (Real.hasDerivAt_artanh ht').continuousAt
      have hc : ContinuousAt funG9 t := by unfold funG9; fun_prop
      exact hc.continuousWithinAt
    · intro t ht
      exact (hasDerivAt_funG9 (hsub ht)).differentiableAt.differentiableWithinAt
    · intro t _
      rw [deriv_id]
      exact one_ne_zero
    · simp [funG9, Real.artanh_zero, legendreK_zero, legendreEc_zero]
    · intro t₁ ht₁ t₂ ht₂ ht₁₂
      dsimp only
      rw [deriv_id, deriv_id, div_one, div_one,
        (hasDerivAt_funG9 (hsub ht₁)).deriv, (hasDerivAt_funG9 (hsub ht₂)).deriv]
      exact strictMonoOn_funG10 (hsub ht₁) (hsub ht₂) ht₁₂
  exact hmono_b ⟨hr.1, hrs.trans hs_lt_b⟩ ⟨hs.1, hs_lt_b⟩ hrs

private lemma funG9_div_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < funG9 r / r := by
  have hG9_pos : 0 < funG9 r := by
    have hc : ContinuousAt funG9 0 := by
      have hK_cont := continuousAt_legendreK_zero
      have hE_cont := continuousAt_legendreEc_zero
      have hart_cont := continuousAt_artanh_zero
      unfold funG9; fun_prop
    have hval : funG9 0 = 0 := by
      simp [funG9, Real.artanh_zero, legendreK_zero, legendreEc_zero]
    have hlim : Tendsto funG9 (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto funG9 (𝓝[>] 0) (𝓝 (funG9 0)) :=
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [hval] at ht
    have hmono : StrictMonoOn funG9 (Ioo 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
      · intro t ht
        have hK_cont := continuousAt_legendreK_of_Ioo ht
        have hE_cont := continuousAt_legendreEc_of_Ioo ht
        have hart_cont := continuousAt_artanh_of_Ioo ht
        unfold funG9; fun_prop
      · intro t ht
        rw [interior_Ioo] at ht
        rw [(hasDerivAt_funG9 ht).deriv]
        exact funG10_pos ht
    by_contra hle; push Not at hle
    have hlt_all : ∀ s ∈ Ioo (0 : ℝ) r, funG9 s < funG9 r := fun s hs ↦
      hmono ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2
    have hlim_le : 0 ≤ funG9 r := le_of_tendsto hlim
      (by filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs using (hlt_all s hs).le)
    have hr2 : r / 2 ∈ Ioo (0 : ℝ) r := ⟨half_pos hr.1, half_lt_self hr.1⟩
    have hlim_le2 : 0 ≤ funG9 (r / 2) := le_of_tendsto hlim
      (by filter_upwards [Ioo_mem_nhdsGT hr2.1] with s hs using
        (hmono ⟨hs.1, (hs.2.trans hr2.2).trans hr.2⟩ ⟨hr2.1, hr2.2.trans hr.2⟩ hs.2).le)
    linarith [hlt_all (r / 2) hr2]
  exact div_pos hG9_pos hr.1

private lemma continuousAt_funf21 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : ContinuousAt funf21 r := by
  have hK_cont := continuousAt_legendreK_of_Ioo hr
  have hE_cont := continuousAt_legendreEc_of_Ioo hr
  have hart_cont := continuousAt_artanh_of_Ioo hr
  rw [funext funf21_def]
  fun_prop

private lemma differentiableAt_deriv_funf21 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv funf21) r := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have heq : deriv funf21 =ᶠ[𝓝 r] fun t : ℝ ↦ funG9 t / (160 * t * (1 - t ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using (hasDerivAt_funf21 ht).deriv
  have hG9_diff : DifferentiableAt ℝ funG9 r := (hasDerivAt_funG9 hr).differentiableAt
  have hden_ne : 160 * r * (1 - r ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hr.1.ne') h1r2
  have hquot_diff : DifferentiableAt ℝ (fun t : ℝ ↦ funG9 t / (160 * t * (1 - t ^ 2))) r := by
    fun_prop (disch := exact hden_ne)
  exact hquot_diff.congr_of_eventuallyEq heq

/-- Theorem 3.2(1): $f_{21}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf21 : StrictMonoOn funf21 (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro r hr
    exact (continuousAt_funf21 hr).continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(hasDerivAt_funf21 hr).deriv]
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hrew : funG9 r / (160 * r * (1 - r ^ 2)) = (funG9 r / r) * (1 / (160 * (1 - r ^ 2))) := by
      field_simp [hr.1.ne', h1mr2.ne']
    rw [hrew]
    exact mul_pos (funG9_div_pos hr) (by positivity)

/-- Theorem 3.2(1): $f_{21}$ is convex on $(0, 1)$. -/
theorem convexOn_funf21 : ConvexOn ℝ (Ioo 0 1) funf21 := by
  have hderiv_mono : StrictMonoOn (deriv funf21) (Ioo 0 1) := by
    intro r hr s hs hrs
    rw [(hasDerivAt_funf21 hr).deriv, (hasDerivAt_funf21 hs).deriv]
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hrew_r : funG9 r / (160 * r * (1 - r ^ 2)) =
        (funG9 r / r) * (1 / (160 * (1 - r ^ 2))) := by field_simp [hr.1.ne', h1mr2.ne']
    have hrew_s : funG9 s / (160 * s * (1 - s ^ 2)) =
        (funG9 s / s) * (1 / (160 * (1 - s ^ 2))) := by field_simp [hs.1.ne', h1ms2.ne']
    rw [hrew_r, hrew_s]
    have h1_pos : 0 < funG9 r / r := funG9_div_pos hr
    have h1_lt : funG9 r / r < funG9 s / s := strictMonoOn_funG9_div hr hs hrs
    have h2_pos : 0 < 1 / (160 * (1 - r ^ 2)) := by positivity
    have h2_lt : 1 / (160 * (1 - r ^ 2)) < 1 / (160 * (1 - s ^ 2)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hr.1, hrs]
    nlinarith
  refine convexOn_of_deriv2_nonneg (convex_Ioo 0 1) ?_ ?_ ?_ ?_
  · intro r hr
    exact (continuousAt_funf21 hr).continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact (hasDerivAt_funf21 hr).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact (differentiableAt_deriv_funf21 hr).differentiableWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact deriv_nonneg_of_strictMonoOn hderiv_mono hr (differentiableAt_deriv_funf21 hr)

/-- Theorem 3.2(1): $f_{21}(0^+) = 0$. -/
theorem tendsto_funf21_nhdsGT_zero : Tendsto funf21 (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt funf21 0 := by
    have hK_cont := continuousAt_legendreK_zero
    have hE_cont := continuousAt_legendreEc_zero
    have hart_cont := continuousAt_artanh_zero
    rw [funext funf21_def]
    fun_prop
  have hval : funf21 0 = 0 := by
    rw [funf21_def, Real.artanh_zero]; norm_num
  have ht : Tendsto funf21 (𝓝[>] 0) (𝓝 (funf21 0)) :=
    hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [hval] at ht

/-- Theorem 3.2(1): $f_{21}(1^-) = \infty$. -/
theorem tendsto_funf21_nhdsLT_one : Tendsto funf21 (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hid_lim : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hK_div_art : Tendsto (fun r : ℝ ↦ legendreK r / Real.artanh r) (𝓝[<] 1) (𝓝 1) := by
    have h := tendsto_funH1_nhdsLT_one.div hid_lim one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hmem] with r hr
    dsimp only [Pi.div_apply]
    rw [funH1_def]
    field_simp [hr.1.ne']
  have hp1 : Tendsto (fun r : ℝ ↦ (3 / 4 + r ^ 2 / 160) * r) (𝓝[<] 1) (𝓝 (121 / 160)) := by
    have hc : Continuous (fun r : ℝ ↦ (3 / 4 + r ^ 2 / 160) * r) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 2
    norm_num
  have hp2 : Tendsto (fun r : ℝ ↦ (3 / 4 + r ^ 2 / 160) - 1) (𝓝[<] 1) (𝓝 (-39 / 160)) := by
    have hc : Continuous (fun r : ℝ ↦ (3 / 4 + r ^ 2 / 160) - 1) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 2
    norm_num
  have hE_lt1 : Tendsto legendreEc (𝓝[<] 1) (𝓝 1) :=
    tendsto_legendreEc_nhds_one.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hE1 : Tendsto (fun r : ℝ ↦ legendreEc r - (3 / 4 + r ^ 2 / 160) * r *
      (legendreK r / Real.artanh r)) (𝓝[<] 1) (𝓝 (1 - 121 / 160 * 1)) :=
    hE_lt1.sub (hp1.mul hK_div_art)
  have hbracket : Tendsto (fun r : ℝ ↦
      legendreEc r - (3 / 4 + r ^ 2 / 160) * r * (legendreK r / Real.artanh r) +
        ((3 / 4 + r ^ 2 / 160) - 1) * ((1 - r ^ 2) * legendreK r))
      (𝓝[<] 1) (𝓝 (39 / 160)) := by
    have htot := hE1.add (hp2.mul tendsto_one_sub_sq_mul_legendreK_nhdsLT_one)
    rw [show 1 - 121 / 160 * 1 + -39 / 160 * 0 = (39 / 160 : ℝ) by norm_num] at htot
    exact htot
  have hprod : Tendsto (fun r : ℝ ↦
      (legendreEc r - (3 / 4 + r ^ 2 / 160) * r * (legendreK r / Real.artanh r) +
        ((3 / 4 + r ^ 2 / 160) - 1) * ((1 - r ^ 2) * legendreK r)) * Real.artanh r)
      (𝓝[<] 1) atTop := by
    have hart : Tendsto Real.artanh (𝓝[<] 1) atTop := by
      have h1pr : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
        have hc : Continuous (fun r : ℝ ↦ (1 : ℝ) + r) := by fun_prop
        convert hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 2
        norm_num
      have hinv : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop :=
        tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsGT_zero
      have hinf : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
        simpa only [div_eq_mul_inv] using h1pr.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hinv
      refine ((Real.tendsto_log_atTop.comp hinf).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
      filter_upwards [hmem] with r hr
      exact (Real.artanh_eq_half_log ⟨by linarith [hr.1], by linarith [hr.2]⟩).symm
    rw [tendsto_atTop] at hart ⊢
    intro B
    have hgt : ∀ᶠ r in 𝓝[<] 1, (1 / 5 : ℝ) ≤
        legendreEc r - (3 / 4 + r ^ 2 / 160) * r * (legendreK r / Real.artanh r) +
          ((3 / 4 + r ^ 2 / 160) - 1) * ((1 - r ^ 2) * legendreK r) :=
      hbracket.eventually (eventually_ge_nhds (by norm_num))
    filter_upwards [hgt, hart (max 0 (5 * B))] with r hr1 hr2
    have hB0 : 0 ≤ max 0 (5 * B) := le_max_left 0 _
    have hB5 : 5 * B ≤ max 0 (5 * B) := le_max_right _ _
    nlinarith
  refine hprod.congr' ?_
  filter_upwards [hmem] with r hr
  have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
  rw [funf21_def]
  field_simp [hart_ne]; ring

/-- Theorem 3.2(1): $f_{21}$ maps $(0, 1)$ strictly increasingly onto $(0, \infty)$. -/
theorem image_funf21_Ioo : funf21 '' Ioo 0 1 = Set.Ioi 0 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop (by norm_num : (0 : ℝ) < 1)
    strictMonoOn_funf21 ?_ tendsto_funf21_nhdsGT_zero tendsto_funf21_nhdsLT_one
  intro r hr
  exact (continuousAt_funf21 hr).continuousWithinAt

end Papers.arxiv_2103_04072



