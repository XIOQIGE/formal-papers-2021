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
public import Papers.arxiv_2103_04072.EllipticInequalitiesA
public import Papers.arxiv_2103_04072.PreliminariesA
public import Papers.arxiv_2103_04072.PreliminariesA2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Section 3 Properties of Complete Elliptic Integrals (Part B)

This module formalizes Theorem 3.2(2)–(4) (`\label{Th5}`(2)–(4), `\label{f24}`) and Corollary 3.3
(`\label{Col1}`, `\label{Ineqf25}`) of Qiu, Bao, Ma, and Jiang (`arXiv:2103.04072`):
1. Strict monotonicity and range $(\pi/30, 1)$ of $f_{22}$ on $(0, 1)$.
2. Strict antitonicity and range $(1, 4\pi/3)$ of $f_{23}$ on $(0, 1)$.
3. Strict monotonicity and range $(1/40, 1)$ of $f_{24}$ on $(0, 1)$, together with the sharp
   enclosure $\frac{3}{4} + \frac{r^2}{4} P_4(r) < f_{25}(r) < \frac{3}{4} + \frac{r^2}{4}$.
4. Strict monotonicity and range $(3/4, 1)$ of $f_{25}$ on $(0, 1)$, the double inequality
   \eqref{Ineqf25} for $(\mathscr{K}(r) - \mathscr{E}(r))/(r^2\mathscr{K}(r))$, and the best
   possible constants $1$ and $3/4$.

## Main declarations

* `Papers.«arxiv-2103.04072».strictMonoOn_funf22`, `Papers.«arxiv-2103.04072».image_funf22_Ioo`:
  Theorem 3.2(2).
* `Papers.«arxiv-2103.04072».strictAntiOn_funf23`, `Papers.«arxiv-2103.04072».image_funf23_Ioo`:
  Theorem 3.2(3).
* `Papers.«arxiv-2103.04072».strictMonoOn_funf24`, `Papers.«arxiv-2103.04072».image_funf24_Ioo`,
  `Papers.«arxiv-2103.04072».funf25_bounds_of_polyP4`: Theorem 3.2(4).
* `Papers.«arxiv-2103.04072».strictMonoOn_funf25`, `Papers.«arxiv-2103.04072».image_funf25_Ioo`,
  `Papers.«arxiv-2103.04072».legendreK_sub_legendreEc_div_bounds`,
  `Papers.«arxiv-2103.04072».best_lower_const_Ineqf25`,
  `Papers.«arxiv-2103.04072».best_upper_const_Ineqf25`: Corollary 3.3.

## Source correspondence

* `main.tex` (`arXiv:2103.04072`):
  - Theorem `\ref{Th5}`(2)–(4) (`\label{f21'}`, `\label{f22'}`, `\label{f24}`), lines 581–730.
  - Corollary `\ref{Col1}` (`\label{Ineqf25}`), lines 731–744.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Finset Set TauCeti.Real
open scoped Topology Nat

/-! ### Shared Endpoint Limits and Asymptotics -/

private lemma tendsto_legendreK_nhdsGT_zero : Tendsto legendreK (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  simpa [legendreK_zero] using
    hasDerivAt_legendreK_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_legendreEc_nhdsGT_zero : Tendsto legendreEc (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  simpa [legendreEc_zero] using
    hasDerivAt_legendreEc_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_sq_mul_legendreK_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have h1 : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ ↦ (1 : ℝ) - r ^ 2) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  simpa using h1.mul tendsto_legendreK_nhdsGT_zero

private lemma tendsto_legendreEc_sub_sq_mul_legendreK_div_sq_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2)
      (𝓝[>] 0) (𝓝 (Real.pi / 4)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have h0 : HasSum (fun n : ℕ ↦ (seqA n / ((n : ℝ) + 1)) * (0 : ℝ) ^ (2 * n)) 1 := by
    have h := hasSum_single 0 (f := fun n : ℕ ↦ (seqA n / ((n : ℝ) + 1)) * (0 : ℝ) ^ (2 * n))
      (fun n hn ↦ by
        have h2 : 2 * n ≠ 0 := by omega
        rw [zero_pow h2, mul_zero])
    simpa [Nat.cast_zero, mul_zero, pow_zero, seqA_zero] using h
  have hcont : ContinuousAt (fun x : ℝ ↦
      ∑' n : ℕ, (seqA n / ((n : ℝ) + 1)) * x ^ (2 * n)) 0 := by
    have hu : Summable (fun n : ℕ ↦ (seqA n / ((n : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * n)) := by
      have hs := (hasSum_legendreEc_sub_sq_mul_legendreK_div_sq (r := 1 / 2)
        (by norm_num) (by norm_num)).div_const (Real.pi / 4)
      refine hs.summable.congr fun n : ℕ ↦ ?_
      field_simp [Real.pi_ne_zero]
    refine (continuousOn_tsum (fun n : ℕ ↦ by fun_prop) hu fun n x hx ↦ ?_).continuousAt
      (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ha : 0 < seqA n := seqA_pos n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) _) (by positivity)
  have ht0 := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (Real.pi / 4)
  rw [h0.tsum_eq, mul_one] at ht0
  refine ht0.congr' ?_
  filter_upwards [hmem] with r hr
  rw [← (hasSum_legendreEc_sub_sq_mul_legendreK_div_sq hr.1.ne'
    (by nlinarith [hr.1, hr.2])).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n : ℕ ↦ by ring

private lemma tendsto_sqrt_one_sub_sq_mul_log_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hsqrt1 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 1) (𝓝 √(1 - 1 ^ 2)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub (tendsto_id.pow 2))
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hfourth : Tendsto (fun r : ℝ ↦ 4 * √(√(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsqrt1).const_mul (4 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfourth ?_ ?_
  · filter_upwards [hmem] with r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
    have hlt1 : √(1 - r ^ 2) < 1 := by
      have h := Real.sqrt_lt_sqrt h1r.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)
      rwa [Real.sqrt_one] at h
    exact mul_nonneg hsq_pos.le (Real.log_nonneg (by rw [le_div_iff₀ hsq_pos]; linarith))
  · filter_upwards [hmem] with r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
    set w : ℝ := √(√(1 - r ^ 2))
    have hw_pos : 0 < w := Real.sqrt_pos.mpr hsq_pos
    have hw2 : w ^ 2 = √(1 - r ^ 2) := Real.sq_sqrt hsq_pos.le
    have hlog : Real.log (4 / √(1 - r ^ 2)) ≤ 4 / w := by
      have h4eq : 4 / √(1 - r ^ 2) = (2 / w) ^ 2 := by
        rw [← hw2]; field_simp [hw_pos.ne']; ring
      have hl := Real.log_le_sub_one_of_pos (div_pos two_pos hw_pos)
      rw [h4eq, Real.log_pow]
      push_cast
      have h4w : 4 / w = 2 * (2 / w) := by ring
      calc
        2 * Real.log (2 / w) ≤ 2 * (2 / w - 1) := by linarith
        _ ≤ 4 / w := by linarith
    calc
      √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2))
        ≤ √(1 - r ^ 2) * (4 / w) := mul_le_mul_of_nonneg_left hlog hsq_pos.le
      _ = w ^ 2 * (4 / w) := by rw [← hw2]
      _ = 4 * w := by field_simp [hw_pos.ne']

private lemma tendsto_one_sub_sq_mul_legendreK_mul_artanh_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r * Real.artanh r) (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hsub := tendsto_legendreK_sub_log_nhdsLT_one
  have hsqrt1 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 1) (𝓝 √(1 - 1 ^ 2)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub (tendsto_id.pow 2))
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hsqrtK : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2) * legendreK r) (𝓝[<] 1) (𝓝 0) := by
    have hsum := (hsqrt1.mul hsub).add tendsto_sqrt_one_sub_sq_mul_log_nhdsLT_one
    rw [mul_zero, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hmem] with r _ using by ring
  have hup : Tendsto (fun r : ℝ ↦
      (√(1 - r ^ 2) * legendreK r) * (√(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2))))
      (𝓝[<] 1) (𝓝 0) := by
    simpa using hsqrtK.mul tendsto_sqrt_one_sub_sq_mul_log_nhdsLT_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hmem] with r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact mul_nonneg (mul_nonneg h1r.le (legendreK_pos (by nlinarith [hr.1, hr.2])).le)
      (Real.artanh_pos hr).le
  · filter_upwards [hmem] with r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
    have hsq2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
    have hart_le : Real.artanh r ≤ Real.log (4 / √(1 - r ^ 2)) := by
      have hsq_eq : (4 / √(1 - r ^ 2)) ^ 2 = 16 / (1 - r ^ 2) := by
        rw [div_pow, hsq2]; norm_num
      have hlog_eq : Real.log (4 / √(1 - r ^ 2)) = 1 / 2 * Real.log (16 / (1 - r ^ 2)) := by
        rw [← hsq_eq, Real.log_pow]; push_cast; ring
      rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩, hlog_eq]
      have hrat : (1 + r) / (1 - r) ≤ 16 / (1 - r ^ 2) := by
        rw [div_le_div_iff₀ h1mr h1r]
        nlinarith [hr.1, hr.2]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos h1pr h1mr) hrat) (by norm_num)
    have hk_nn : 0 ≤ (1 - r ^ 2) * legendreK r :=
      mul_nonneg h1r.le (legendreK_pos (by nlinarith [hr.1, hr.2])).le
    calc
      (1 - r ^ 2) * legendreK r * Real.artanh r
        ≤ (1 - r ^ 2) * legendreK r * Real.log (4 / √(1 - r ^ 2)) :=
          mul_le_mul_of_nonneg_left hart_le hk_nn
      _ = √(1 - r ^ 2) ^ 2 * legendreK r * Real.log (4 / √(1 - r ^ 2)) := by rw [hsq2]
      _ = (√(1 - r ^ 2) * legendreK r) * (√(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2))) := by
          ring

private lemma two_mul_legendreEc_div_lt_legendreK {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    2 * legendreEc r / (2 - r ^ 2) < legendreK r := by
  have hr0 : 0 < r := hr.1
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hk_pos : 0 < legendreK r := legendreK_pos hr2
  have h2r2 : 0 < 2 - r ^ 2 := by linarith
  have hq := (legendreEc_div_legendreK_bounds hr).2
  rw [polyQ_def, div_lt_iff₀ hk_pos] at hq
  have hr4 : 0 < r ^ 4 / 16 + r ^ 6 / 32 + 41 / 2048 * r ^ 8 := by positivity
  rw [div_lt_iff₀ h2r2]
  nlinarith

private lemma funf13_nonneg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ funf13 r := by
  rw [← (hasSum_funf13 hr).tsum_eq]
  refine tsum_nonneg fun n : ℕ ↦ ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := hr.1.le
  positivity

private lemma funf14_nonneg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ funf14 r := by
  rw [← (hasSum_funf14 hr).tsum_eq]
  refine tsum_nonneg fun n : ℕ ↦ ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := hr.1.le
  positivity

private lemma hasDerivAt_artanh_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Real.artanh (1 / (1 - r ^ 2)) r := by
  simpa only [one_div] using Real.hasDerivAt_artanh ⟨by linarith [hr.1], hr.2⟩

private lemma hasDerivAt_legendreK_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt legendreK ((legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2))) r :=
  hasDerivAt_legendreK (by nlinarith [hr.1, hr.2])

private lemma hasDerivAt_legendreEc_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt legendreEc ((legendreEc r - legendreK r) / r) r :=
  hasDerivAt_legendreEc (by nlinarith [hr.1, hr.2])

private lemma continuousAt_legendreK_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt legendreK r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  exact (continuousOn_legendreK r hr2).continuousAt
    ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hr2)

/-! ### Theorem 3.2(2): Monotonicity and Range of $f_{22}$ -/

private lemma hasDerivAt_funf22 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funf22
      ((r ^ 3 * funf11 r * legendreK r -
        2 * (r - (1 - r ^ 2) * Real.artanh r) * legendreEc r) / r ^ 6) r := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hd_art := hasDerivAt_artanh_Ioo hr
  have hd_K := hasDerivAt_legendreK_Ioo hr
  have hd_E := hasDerivAt_legendreEc_Ioo hr
  have hd_a : HasDerivAt (fun t : ℝ ↦ t - (1 - t ^ 2) * Real.artanh t)
      (2 * r * Real.artanh r) r := by
    have h := (hasDerivAt_id' r).sub
      (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_art)
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply]
    field_simp [h1r2]; ring
  have hd_b : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t ^ 2) * (Real.artanh t - t))
      (2 * r * (3 * r - 2 * Real.artanh r)) r := by
    have h := ((((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).const_mul 2).mul
      (hd_art.sub (hasDerivAt_id' r)))
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply]
    field_simp [h1r2]; ring
  have hd_num := (hd_a.mul hd_E).sub (hd_b.mul hd_K)
  have hd_tot := hd_num.div ((hasDerivAt_id' r).pow 5) (pow_ne_zero 5 hr.1.ne')
  refine hd_tot.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  rw [funf11_def]
  field_simp [hr.1.ne', h1r2]; ring

private lemma continuousAt_funf22 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt funf22 r := by
  have hK_cont := continuousAt_legendreK_Ioo hr
  have hE_cont : ContinuousAt legendreEc r := continuous_legendreEc.continuousAt
  have hart_cont := (hasDerivAt_artanh_Ioo hr).continuousAt
  change ContinuousAt (fun t : ℝ ↦ funf22 t) r
  simp only [funf22_def]
  fun_prop (disch := exact pow_ne_zero 5 hr.1.ne')

/-- Theorem 3.2(2): $f_{22}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf22 : StrictMonoOn funf22 (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro r hr
    exact (continuousAt_funf22 hr).continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(hasDerivAt_funf22 hr).deriv]
    have hr0 : 0 < r := hr.1
    have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have h2r2 : 0 < 2 - r ^ 2 := by linarith
    have he_pos : 0 < legendreEc r := by
      linarith [strictAntiOn_legendreEc hr.1.le zero_le_one hr.2, legendreEc_one]
    have hf11_pos : 0 < funf11 r := by linarith [funf11_gt hr]
    have hK_lt := two_mul_legendreEc_div_lt_legendreK hr
    have hstep1 : r ^ 3 * funf11 r * (2 * legendreEc r / (2 - r ^ 2)) <
        r ^ 3 * funf11 r * legendreK r :=
      mul_lt_mul_of_pos_left hK_lt (mul_pos (pow_pos hr.1 3) hf11_pos)
    have hid : r ^ 3 * funf11 r * (2 * legendreEc r / (2 - r ^ 2)) -
        2 * (r - (1 - r ^ 2) * Real.artanh r) * legendreEc r =
        (2 * r ^ 7 * legendreEc r / (2 - r ^ 2)) * funf13 r := by
      rw [funf11_def, funf13_def]
      field_simp [hr.1.ne', h2r2.ne']; ring
    have hnonneg : 0 ≤ (2 * r ^ 7 * legendreEc r / (2 - r ^ 2)) * funf13 r :=
      mul_nonneg (div_nonneg (mul_nonneg (by positivity) he_pos.le) h2r2.le) (funf13_nonneg hr)
    exact div_pos (by linarith) (pow_pos hr.1 6)

/-- Theorem 3.2(2): $f_{22}(0^+) = \pi / 30$. -/
theorem tendsto_funf22_nhdsGT_zero : Tendsto funf22 (𝓝[>] 0) (𝓝 (Real.pi / 30)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hseries : Tendsto (fun r : ℝ ↦ ((3 - r ^ 2) * Real.artanh r - 3 * r) / r ^ 5)
      (𝓝[>] 0) (𝓝 (4 / 15)) := by
    have h0 : HasSum (fun n : ℕ ↦
        4 * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * (0 : ℝ) ^ (2 * n))
        (4 / 15) := by
      have h := hasSum_single 0
        (f := fun n : ℕ ↦
          4 * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * (0 : ℝ) ^ (2 * n))
        (fun n hn ↦ by
          have h2 : 2 * n ≠ 0 := by omega
          rw [zero_pow h2, mul_zero])
      convert h using 1; norm_num
    have hcont : ContinuousAt (fun x : ℝ ↦
        ∑' n : ℕ, 4 * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * x ^ (2 * n))
        0 := by
      have hu : Summable (fun n : ℕ ↦
          4 * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * (1 / 2 : ℝ) ^ (2 * n)) := by
        have hgeom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
        rw [show (1 / 2 : ℝ) ^ (2 * n) = (1 / 4 : ℝ) ^ n by rw [pow_mul]; norm_num]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hle : 4 * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        exact mul_le_of_le_one_left (by positivity) hle
      refine (continuousOn_tsum (fun n : ℕ ↦ by fun_prop) hu fun n x hx ↦ ?_).continuousAt
        (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) _) (by positivity)
    have ht0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [h0.tsum_eq] at ht0
    refine ht0.congr' ?_
    filter_upwards [hmem] with r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hs0 := hasSum_artanh_div hr' hr.1.ne'
    have hs1 := (hasSum_nat_add_iff' 1).mpr hs0
    rw [Finset.sum_range_one] at hs1
    simp only [Nat.cast_zero, mul_zero, pow_zero, zero_add, div_one] at hs1
    have hs2 := (hasSum_nat_add_iff' 2).mpr hs0
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, pow_zero, zero_add, div_one] at hs2
    norm_num at hs2
    have hsum := (hs2.mul_left (3 / r ^ 4)).add (hs1.mul_left (-1 / r ^ 2))
    have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.1.ne'
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
    have hrhs : 3 / r ^ 4 * (Real.artanh r / r - (1 + r ^ 2 / 3)) +
        -1 / r ^ 2 * (Real.artanh r / r - 1) =
        ((3 - r ^ 2) * Real.artanh r - 3 * r) / r ^ 5 := by
      field_simp [hr.1.ne', hr2, hr4]; ring
    rw [hrhs] at hsum
    rw [← hsum.tsum_eq]
    refine tsum_congr fun n : ℕ ↦ ?_
    have d3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have d5 : 2 * (n : ℝ) + 5 ≠ 0 := by positivity
    have d1 : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have d2 : 2 * ((n + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * (n + 2) = 2 * n + 4 by omega,
      show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_add]
    push_cast
    field_simp [hr.1.ne', hr2, hr4, d3, d5, d1, d2]; ring
  have htot := (tendsto_funf1_nhdsGT_zero.mul
      tendsto_legendreEc_sub_sq_mul_legendreK_div_sq_nhdsGT_zero).sub
    (tendsto_one_sub_sq_mul_legendreK_nhdsGT_zero.mul hseries)
  have hval : (2 / 3) * (Real.pi / 4) - (Real.pi / 2) * (4 / 15) = Real.pi / 30 := by ring
  rw [hval] at htot
  refine htot.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funf22_def, funf1_def]
  field_simp [hr.1.ne']; ring

/-- Theorem 3.2(2): $f_{22}(1^-) = 1$. -/
theorem tendsto_funf22_nhdsLT_one : Tendsto funf22 (𝓝[<] 1) (𝓝 1) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    (tendsto_id : Tendsto (fun r : ℝ ↦ r) (𝓝 1) (𝓝 1)).mono_left nhdsWithin_le_nhds
  have h1r2_art : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * Real.artanh r) (𝓝[<] 1) (𝓝 0) := by
    have hm : Tendsto (fun r : ℝ ↦ r * ((1 - r ^ 2) * Real.artanh r / r)) (𝓝[<] 1) (𝓝 0) := by
      convert hid.mul tendsto_one_sub_sq_mul_artanh_div_nhdsLT_one using 2; ring
    refine hm.congr' ?_
    filter_upwards [hmem] with r hr
    field_simp [hr.1.ne']
  have hE1 : Tendsto legendreEc (𝓝[<] 1) (𝓝 1) := by
    simpa [legendreEc_one] using tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun r : ℝ ↦
      (r - (1 - r ^ 2) * Real.artanh r) * legendreEc r -
        2 * ((1 - r ^ 2) * legendreK r * Real.artanh r) +
        2 * r * ((1 - r ^ 2) * legendreK r)) (𝓝[<] 1) (𝓝 1) := by
    have ht := (((hid.sub h1r2_art).mul hE1).sub
      (tendsto_one_sub_sq_mul_legendreK_mul_artanh_nhdsLT_one.const_mul 2)).add
      ((hid.const_mul 2).mul tendsto_one_sub_sq_mul_legendreK_nhdsLT_one)
    rw [sub_zero, one_mul, mul_zero, sub_zero, mul_zero, add_zero] at ht
    exact ht
  have hr5 : Tendsto (fun r : ℝ ↦ r ^ 5) (𝓝[<] 1) (𝓝 1) := by
    simpa using hid.pow 5
  have hquot := hnum.div hr5 one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hmem] with r _
  simp only [Pi.div_apply]
  rw [funf22_def]; ring

/-- Theorem 3.2(2): $f_{22}$ maps $(0, 1)$ strictly increasingly onto $(\pi / 30, 1)$. -/
theorem image_funf22_Ioo : funf22 '' Ioo 0 1 = Set.Ioo (Real.pi / 30) 1 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funf22 ?_
    tendsto_funf22_nhdsGT_zero tendsto_funf22_nhdsLT_one
  intro r hr
  exact (continuousAt_funf22 hr).continuousWithinAt

/-! ### Theorem 3.2(3): Antitonicity and Range of $f_{23}$ -/

private lemma hasDerivAt_funf23 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funf23
      ((2 * ((1 + r ^ 2) * Real.artanh r - r) * legendreEc r +
        r ^ 3 * funf12 r * legendreK r) / r ^ 4) r := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hd_art := hasDerivAt_artanh_Ioo hr
  have hd_K := hasDerivAt_legendreK_Ioo hr
  have hd_E := hasDerivAt_legendreEc_Ioo hr
  have hd_q1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * Real.artanh t / t)
      ((r - (1 + r ^ 2) * Real.artanh r) / r ^ 2) r := by
    have hnum := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_art
    have hdiv := hnum.div (hasDerivAt_id' r) hr.1.ne'
    refine hdiv.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    field_simp [hr.1.ne', h1r2]; ring
  have hd_q2 : HasDerivAt (fun t : ℝ ↦ (t - (1 - t ^ 2) * Real.artanh t) / t ^ 3)
      (((3 - r ^ 2) * Real.artanh r - 3 * r) / r ^ 4) r := by
    have hnum := (hasDerivAt_id' r).sub
      (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_art)
    have hdiv := hnum.div ((hasDerivAt_id' r).pow 3) (pow_ne_zero 3 hr.1.ne')
    refine hdiv.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    field_simp [hr.1.ne', h1r2]; ring
  have htot := ((hd_q1.const_mul 2).mul hd_K).add (hd_q2.mul hd_E)
  refine htot.congr_deriv ?_
  rw [funf12_def]
  field_simp [hr.1.ne', h1r2]; ring

private lemma continuousAt_funf23 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt funf23 r := by
  have hK_cont := continuousAt_legendreK_Ioo hr
  have hE_cont : ContinuousAt legendreEc r := continuous_legendreEc.continuousAt
  have hart_cont := (hasDerivAt_artanh_Ioo hr).continuousAt
  change ContinuousAt (fun t : ℝ ↦ funf23 t) r
  simp only [funf23_def]
  fun_prop (disch := first | exact hr.1.ne' | exact pow_ne_zero 3 hr.1.ne')

/-- Theorem 3.2(3): $f_{23}$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_funf23 : StrictAntiOn funf23 (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · intro r hr
    exact (continuousAt_funf23 hr).continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(hasDerivAt_funf23 hr).deriv]
    have hr0 : 0 < r := hr.1
    have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have h2r2 : 0 < 2 - r ^ 2 := by linarith
    have he_pos : 0 < legendreEc r := by
      linarith [strictAntiOn_legendreEc hr.1.le zero_le_one hr.2, legendreEc_one]
    have hf12_neg : funf12 r < 0 := by linarith [funf12_lt hr]
    have hK_lt := two_mul_legendreEc_div_lt_legendreK hr
    have hstep1 : r ^ 3 * funf12 r * legendreK r <
        r ^ 3 * funf12 r * (2 * legendreEc r / (2 - r ^ 2)) :=
      mul_lt_mul_of_neg_left hK_lt (mul_neg_of_pos_of_neg (pow_pos hr.1 3) hf12_neg)
    have hid : 2 * ((1 + r ^ 2) * Real.artanh r - r) * legendreEc r +
        r ^ 3 * funf12 r * (2 * legendreEc r / (2 - r ^ 2)) =
        -(2 * r ^ 5 * legendreEc r / (2 - r ^ 2)) * funf14 r := by
      rw [funf12_def, funf14_def]
      field_simp [hr.1.ne', h2r2.ne']; ring
    have hnonpos : -(2 * r ^ 5 * legendreEc r / (2 - r ^ 2)) * funf14 r ≤ 0 := by
      rw [neg_mul, neg_nonpos]
      exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) he_pos.le) h2r2.le)
        (funf14_nonneg hr)
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos hr.1 4)

/-- Theorem 3.2(3): $f_{23}(0^+) = 4\pi / 3$. -/
theorem tendsto_funf23_nhdsGT_zero : Tendsto funf23 (𝓝[>] 0) (𝓝 (4 * Real.pi / 3)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have htot := ((tendsto_one_sub_sq_mul_artanh_div_nhdsGT_zero.const_mul 2).mul
      tendsto_legendreK_nhdsGT_zero).add
    (tendsto_funf1_nhdsGT_zero.mul tendsto_legendreEc_nhdsGT_zero)
  have hval : 2 * 1 * (Real.pi / 2) + 2 / 3 * (Real.pi / 2) = 4 * Real.pi / 3 := by ring
  rw [hval] at htot
  refine htot.congr' ?_
  filter_upwards [hmem] with _ _
  rw [funf23_def, funf1_def]

/-- Theorem 3.2(3): $f_{23}(1^-) = 1$. -/
theorem tendsto_funf23_nhdsLT_one : Tendsto funf23 (𝓝[<] 1) (𝓝 1) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    (tendsto_id : Tendsto (fun r : ℝ ↦ r) (𝓝 1) (𝓝 1)).mono_left nhdsWithin_le_nhds
  have hE1 : Tendsto legendreEc (𝓝[<] 1) (𝓝 1) := by
    simpa [legendreEc_one] using tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds
  have hpart1 : Tendsto (fun r : ℝ ↦
      2 * ((1 - r ^ 2) * legendreK r * Real.artanh r) / r) (𝓝[<] 1) (𝓝 0) := by
    have hd := (tendsto_one_sub_sq_mul_legendreK_mul_artanh_nhdsLT_one.const_mul 2).div hid
      one_ne_zero
    convert hd using 2; ring
  have hpart2 : Tendsto (fun r : ℝ ↦ funf1 r * legendreEc r) (𝓝[<] 1) (𝓝 1) := by
    simpa using tendsto_funf1_nhdsLT_one.mul hE1
  have htot := hpart1.add hpart2
  rw [zero_add] at htot
  refine htot.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funf23_def, funf1_def]
  field_simp [hr.1.ne']

/-- Theorem 3.2(3): $f_{23}$ maps $(0, 1)$ strictly decreasingly onto $(1, 4\pi / 3)$. -/
theorem image_funf23_Ioo : funf23 '' Ioo 0 1 = Set.Ioo 1 (4 * Real.pi / 3) := by
  refine image_Ioo_of_strictAntiOn_of_tendsto zero_lt_one strictAntiOn_funf23 ?_
    tendsto_funf23_nhdsGT_zero tendsto_funf23_nhdsLT_one
  intro r hr
  exact (continuousAt_funf23 hr).continuousWithinAt

/-! ### Theorem 3.2(4): Monotonicity, Range of $f_{24}$, and Bounds \eqref{f24} -/

private def funG13 (r : ℝ) : ℝ :=
  4 * (legendreEc r - (1 - r ^ 2) * legendreK r) * (Real.artanh r / r) -
    3 * (1 - (1 - r ^ 2) * Real.artanh r / r) * legendreK r

private def funG14 (r : ℝ) : ℝ :=
  r ^ 2 * (1 - (1 - r ^ 2) * Real.artanh r / r) * legendreK r

private lemma funf24_eq_div {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funf24 r = funG13 r / funG14 r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  have hsub2_ne : 1 - (1 - r ^ 2) * Real.artanh r / r ≠ 0 := by
    intro h
    apply hsub_ne
    have hmul := congrArg (· * r) h
    simp only [sub_mul, div_mul_cancel₀ _ hr.1.ne', zero_mul] at hmul
    linarith
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  rw [funf24_def, funG13, funG14]
  field_simp [hr.1.ne', hk_ne, hsub_ne, hsub2_ne]

private lemma hasDerivAt_funG13 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funG13 ((r ^ 3 / (1 - r ^ 2)) * funf22 r) r := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hd_art := hasDerivAt_artanh_Ioo hr
  have hd_K := hasDerivAt_legendreK_Ioo hr
  have hd_E := hasDerivAt_legendreEc_Ioo hr
  have hd_diff : HasDerivAt (fun t : ℝ ↦ legendreEc t - (1 - t ^ 2) * legendreK t)
      (r * legendreK r) r := by
    have h := hd_E.sub (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_K)
    refine h.congr_deriv ?_; dsimp only [Pi.sub_apply, Pi.pow_apply]
    field_simp [hr.1.ne', h1r2]; ring
  have hd_art_div : HasDerivAt (fun t : ℝ ↦ Real.artanh t / t)
      ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * (1 - r ^ 2))) r := by
    have h := hd_art.div (hasDerivAt_id' r) hr.1.ne'
    refine h.congr_deriv ?_; field_simp [hr.1.ne', h1r2]
  have hd_q1 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t ^ 2) * Real.artanh t / t)
      (((1 + r ^ 2) * Real.artanh r - r) / r ^ 2) r := by
    have hnum := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_art
    have hdiv := (hasDerivAt_const r (1 : ℝ)).sub (hnum.div (hasDerivAt_id' r) hr.1.ne')
    refine hdiv.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    field_simp [hr.1.ne', h1r2]; ring
  have htot := ((hd_diff.const_mul 4).mul hd_art_div).sub ((hd_q1.const_mul 3).mul hd_K)
  refine htot.congr_deriv ?_
  rw [funf22_def]
  field_simp [hr.1.ne', h1r2]; ring

private lemma hasDerivAt_funG14 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funG14 ((r ^ 3 / (1 - r ^ 2)) * funf23 r) r := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hd_art := hasDerivAt_artanh_Ioo hr
  have hd_K := hasDerivAt_legendreK_Ioo hr
  have hd_q1 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t ^ 2) * Real.artanh t / t)
      (((1 + r ^ 2) * Real.artanh r - r) / r ^ 2) r := by
    have hnum := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hd_art
    have hdiv := (hasDerivAt_const r (1 : ℝ)).sub (hnum.div (hasDerivAt_id' r) hr.1.ne')
    refine hdiv.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    field_simp [hr.1.ne', h1r2]; ring
  have htot := (((hasDerivAt_id' r).pow 2).mul hd_q1).mul hd_K
  refine htot.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [funf23_def]
  field_simp [hr.1.ne', h1r2]; ring

private lemma tendsto_funG13_nhdsGT_zero : Tendsto funG13 (𝓝[>] 0) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ 2) := continuous_pow 2
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have hart : Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_artanh_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 fun _ hu ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hu).ne')
  have h1 := ((hr2.const_mul 4).mul
    tendsto_legendreEc_sub_sq_mul_legendreK_div_sq_nhdsGT_zero).mul hart
  have h2 := ((hr2.const_mul 3).mul tendsto_funf1_nhdsGT_zero).mul tendsto_legendreK_nhdsGT_zero
  have htot := h1.sub h2
  have htot2 : Tendsto (fun r : ℝ ↦
      4 * r ^ 2 * ((legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) * (Real.artanh r / r) -
        3 * r ^ 2 * funf1 r * legendreK r) (𝓝[>] 0) (𝓝 0) := by
    convert htot using 2; ring
  refine htot2.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funG13, funf1_def]
  field_simp [hr.1.ne']

private lemma tendsto_funG14_nhdsGT_zero : Tendsto funG14 (𝓝[>] 0) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hr4 : Tendsto (fun r : ℝ ↦ r ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ 4) := continuous_pow 4
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have htot := (hr4.mul tendsto_funf1_nhdsGT_zero).mul tendsto_legendreK_nhdsGT_zero
  rw [zero_mul, zero_mul] at htot
  refine htot.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funG14, funf1_def]
  field_simp [hr.1.ne']

private lemma funf22_pos_and_funf23_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < funf22 r ∧ 0 < funf23 r := by
  have h22 : funf22 r ∈ Set.Ioo (Real.pi / 30) 1 := by
    rw [← image_funf22_Ioo]; exact ⟨r, hr, rfl⟩
  have h23 : funf23 r ∈ Set.Ioo 1 (4 * Real.pi / 3) := by
    rw [← image_funf23_Ioo]; exact ⟨r, hr, rfl⟩
  exact ⟨lt_trans (div_pos Real.pi_pos (by norm_num)) h22.1, lt_trans zero_lt_one h23.1⟩

private lemma strictMonoOn_funf22_div_funf23 :
    StrictMonoOn (fun r : ℝ ↦ funf22 r / funf23 r) (Ioo 0 1) := by
  intro r hr s hs hrs
  have hpos_r := funf22_pos_and_funf23_pos hr
  have hpos_s := funf22_pos_and_funf23_pos hs
  have h22 := strictMonoOn_funf22 hr hs hrs
  have h23 := strictAntiOn_funf23 hr hs hrs
  rw [div_lt_div_iff₀ hpos_r.2 hpos_s.2]
  nlinarith

/-- Theorem 3.2(4): $f_{24}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf24 : StrictMonoOn funf24 (Ioo 0 1) := by
  have hquot := strictMonoOn_div_of_tendsto_zero_left (f := funG13) (g := funG14)
    (fun r hr ↦ (hasDerivAt_funG13 hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hasDerivAt_funG14 hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hasDerivAt_funG14 hr).deriv]
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      exact (mul_pos (div_pos (pow_pos hr.1 3) h1r2) (funf22_pos_and_funf23_pos hr).2).ne')
    tendsto_funG13_nhdsGT_zero tendsto_funG14_nhdsGT_zero
    (fun r hr s hs hrs ↦ by
      dsimp only
      rw [(hasDerivAt_funG13 hr).deriv, (hasDerivAt_funG14 hr).deriv,
        (hasDerivAt_funG13 hs).deriv, (hasDerivAt_funG14 hs).deriv]
      have hr_ne : r ^ 3 / (1 - r ^ 2) ≠ 0 :=
        (div_pos (pow_pos hr.1 3) (by nlinarith [hr.1, hr.2])).ne'
      have hs_ne : s ^ 3 / (1 - s ^ 2) ≠ 0 :=
        (div_pos (pow_pos hs.1 3) (by nlinarith [hs.1, hs.2])).ne'
      rw [mul_div_mul_left _ _ hr_ne, mul_div_mul_left _ _ hs_ne]
      exact strictMonoOn_funf22_div_funf23 hr hs hrs)
  intro r hr s hs hrs
  rw [funf24_eq_div hr, funf24_eq_div hs]
  exact hquot hr hs hrs

private lemma exists_funf24_eq_ratio {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ ξ ∈ Ioo (0 : ℝ) r, funf24 r = funf22 ξ / funf23 ξ := by
  let f₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else funG13 t
  let g₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else funG14 t
  have hsub : Ioo (0 : ℝ) r ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨ht.1, ht.2.trans hr.2⟩
  have hfc : ContinuousOn f₀ (Icc 0 r) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [ContinuousWithinAt, show f₀ 0 = 0 by simp [f₀], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp tendsto_funG13_nhdsGT_zero ε hε
      refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa [f₀] using hε
      · simpa [f₀, hu0.ne'] using hlim hu0 hdist
    · have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht.2.trans_lt hr.2⟩
      have hc : ContinuousAt f₀ t :=
        ((hasDerivAt_funG13 ht1).continuousAt).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun u (hu : u ∈ Set.Ioi 0) ↦ by
            simp [f₀, hu.ne'])
      exact hc.continuousWithinAt
  have hgc : ContinuousOn g₀ (Icc 0 r) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [ContinuousWithinAt, show g₀ 0 = 0 by simp [g₀], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp tendsto_funG14_nhdsGT_zero ε hε
      refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa [g₀] using hε
      · simpa [g₀, hu0.ne'] using hlim hu0 hdist
    · have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht.2.trans_lt hr.2⟩
      have hc : ContinuousAt g₀ t :=
        ((hasDerivAt_funG14 ht1).continuousAt).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun u (hu : u ∈ Set.Ioi 0) ↦ by
            simp [g₀, hu.ne'])
      exact hc.continuousWithinAt
  obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f₀ _
    hr.1 hfc
    (fun t ht ↦ (hasDerivAt_funG13 (hsub ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun u (hu : u ∈ Set.Ioi 0) ↦ by
        simp [f₀, hu.ne']))
    g₀ _ hgc
    (fun t ht ↦ (hasDerivAt_funG14 (hsub ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun u (hu : u ∈ Set.Ioi 0) ↦ by
        simp [g₀, hu.ne']))
  have hξ1 := hsub hξ
  have hG14_pos : 0 < funG14 r := by
    have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hid : funG14 r = r ^ 4 * funf1 r * legendreK r := by
      rw [funG14, funf1_def]; field_simp [hr.1.ne']
    rw [hid]
    exact mul_pos (mul_pos (pow_pos hr.1 4) (funf1_pos hr)) (legendreK_pos hr2)
  refine ⟨ξ, hξ, ?_⟩
  rw [funf24_eq_div hr]
  have h0 : f₀ 0 = 0 ∧ g₀ 0 = 0 := ⟨by simp [f₀], by simp [g₀]⟩
  have hr' : f₀ r = funG13 r ∧ g₀ r = funG14 r :=
    ⟨by simp [f₀, hr.1.ne'], by simp [g₀, hr.1.ne']⟩
  rw [hr'.1, hr'.2, h0.1, h0.2, sub_zero, sub_zero] at heq
  have hξ_ne : ξ ^ 3 / (1 - ξ ^ 2) ≠ 0 :=
    (div_pos (pow_pos hξ1.1 3) (by nlinarith [hξ1.1, hξ1.2])).ne'
  rw [div_eq_div_iff hG14_pos.ne' (funf22_pos_and_funf23_pos hξ1).2.ne']
  have hcancel : funG13 r * funf23 ξ = funG14 r * funf22 ξ := by
    apply mul_left_cancel₀ hξ_ne
    linarith
  linarith

/-- Theorem 3.2(4): $f_{24}(0^+) = 1 / 40$. -/
theorem tendsto_funf24_nhdsGT_zero : Tendsto funf24 (𝓝[>] 0) (𝓝 (1 / 40)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hrat_lim : Tendsto (fun r : ℝ ↦ funf22 r / funf23 r) (𝓝[>] 0) (𝓝 (1 / 40)) := by
    have hd := tendsto_funf22_nhdsGT_zero.div tendsto_funf23_nhdsGT_zero
      (by positivity : 4 * Real.pi / 3 ≠ 0)
    have hval : Real.pi / 30 / (4 * Real.pi / 3) = 1 / 40 := by
      field_simp [Real.pi_ne_zero]; norm_num
    rwa [hval] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrat_lim ?_ ?_
  · filter_upwards [hmem] with r hr
    obtain ⟨ξ, hξ, hrat⟩ := exists_funf24_eq_ratio hr
    have hξ1 : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans hr.2⟩
    rw [hrat]
    refine le_of_tendsto hrat_lim ?_
    filter_upwards [Ioo_mem_nhdsGT hξ1.1] with s hs
    exact (strictMonoOn_funf22_div_funf23 ⟨hs.1, hs.2.trans hξ1.2⟩ hξ1 hs.2).le
  · filter_upwards [hmem] with r hr
    obtain ⟨ξ, hξ, hrat⟩ := exists_funf24_eq_ratio hr
    have hξ1 : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans hr.2⟩
    rw [hrat]
    exact (strictMonoOn_funf22_div_funf23 hξ1 hr hξ.2).le

/-- Corollary 3.3: $f_{25}(1^-) = 1$. -/
theorem tendsto_funf25_nhdsLT_one : Tendsto funf25 (𝓝[<] 1) (𝓝 1) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    (tendsto_id : Tendsto (fun r : ℝ ↦ r) (𝓝 1) (𝓝 1)).mono_left nhdsWithin_le_nhds
  have hE1 : Tendsto legendreEc (𝓝[<] 1) (𝓝 1) := by
    simpa [legendreEc_one] using tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun r : ℝ ↦ legendreEc r - (1 - r ^ 2) * legendreK r) (𝓝[<] 1) (𝓝 1) := by
    simpa using hE1.sub tendsto_one_sub_sq_mul_legendreK_nhdsLT_one
  have hden : Tendsto (fun r : ℝ ↦ r - (1 - r ^ 2) * Real.artanh r) (𝓝[<] 1) (𝓝 1) := by
    have ht := (hid.pow 3).mul tendsto_funf1_nhdsLT_one
    rw [one_pow, one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hmem] with r hr
    rw [funf1_def]; field_simp [hr.1.ne']
  have hartK : Tendsto (fun r : ℝ ↦ Real.artanh r / legendreK r) (𝓝[<] 1) (𝓝 1) := by
    have hd : Tendsto (fun r : ℝ ↦ r / funH1 r) (𝓝[<] 1) (𝓝 1) := by
      convert hid.div tendsto_funH1_nhdsLT_one one_ne_zero using 2; norm_num
    refine hd.congr' ?_
    filter_upwards [hmem] with r hr
    have hk_ne : legendreK r ≠ 0 := (legendreK_pos (by nlinarith [hr.1, hr.2])).ne'
    have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
    rw [funH1_def]; field_simp [hr.1.ne', hk_ne, hart_ne]
  have htot := (hnum.div hden one_ne_zero).mul hartK
  rw [div_one, one_mul] at htot
  refine htot.congr' ?_
  filter_upwards [hmem] with r hr
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos (by nlinarith [hr.1, hr.2])).ne'
  have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
  have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  simp only [Pi.div_apply]
  rw [funf25_def]; field_simp [hk_ne, hart_ne, hsub_ne]

/-- Theorem 3.2(4): $f_{24}(1^-) = 1$. -/
theorem tendsto_funf24_nhdsLT_one : Tendsto funf24 (𝓝[<] 1) (𝓝 1) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    (tendsto_id : Tendsto (fun r : ℝ ↦ r) (𝓝 1) (𝓝 1)).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun r : ℝ ↦ 4 * funf25 r - 3) (𝓝[<] 1) (𝓝 1) := by
    have ht := (tendsto_funf25_nhdsLT_one.const_mul 4).sub (tendsto_const_nhds (x := (3 : ℝ)))
    norm_num at ht; exact ht
  have hden : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝 1) := by
    simpa using hid.pow 2
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hmem] with r _
  simp only [Pi.div_apply]
  rw [funf24_def, funf25_def]

/-- Theorem 3.2(4): $f_{24}$ maps $(0, 1)$ strictly increasingly onto $(1 / 40, 1)$. -/
theorem image_funf24_Ioo : funf24 '' Ioo 0 1 = Set.Ioo (1 / 40) 1 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funf24 ?_
    tendsto_funf24_nhdsGT_zero tendsto_funf24_nhdsLT_one
  intro r hr
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hK_cont := continuousAt_legendreK_Ioo hr
  have hE_cont : ContinuousAt legendreEc r := continuous_legendreEc.continuousAt
  have hart_cont := (hasDerivAt_artanh_Ioo hr).continuousAt
  have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  have hc : ContinuousAt funf24 r := by
    change ContinuousAt (fun t : ℝ ↦ funf24 t) r
    simp only [funf24_def]
    fun_prop (disch := first | exact pow_ne_zero 2 hr.1.ne' | exact mul_ne_zero hsub_ne hk_ne)
  exact hc.continuousWithinAt

private lemma funf20_lt_mul_log_two {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funf20 r < r * Real.log 2 := by
  have hle_all : ∀ x ∈ Ioo (0 : ℝ) 1, funf20 x ≤ x * Real.log 2 := by
    intro x hx
    have hstep1 : ∀ t ∈ Ioo x 1, funf20 x ≤ (x / t) * funf20 t := by
      intro t ht
      have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2⟩
      have hconv : ∀ s ∈ Ioo (0 : ℝ) x,
          funf20 x ≤ ((t - x) / (t - s)) * funf20 s + ((x - s) / (t - s)) * funf20 t := by
        intro s hs
        have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
        have hts : 0 < t - s := by linarith [hs.2, ht.1]
        have ha : 0 ≤ (t - x) / (t - s) := div_nonneg (by linarith [ht.1]) hts.le
        have hb : 0 ≤ (x - s) / (t - s) := div_nonneg (by linarith [hs.2]) hts.le
        have hab : (t - x) / (t - s) + (x - s) / (t - s) = 1 := by
          field_simp [hts.ne']; ring
        have hcomb : ((t - x) / (t - s)) * s + ((x - s) / (t - s)) * t = x := by
          field_simp [hts.ne']; ring
        have hc := convexOn_funf20.2 hs1 ht1 ha hb hab
        simpa only [smul_eq_mul, hcomb] using hc
      have hlim : Tendsto (fun s : ℝ ↦
          ((t - x) / (t - s)) * funf20 s + ((x - s) / (t - s)) * funf20 t)
          (𝓝[>] 0) (𝓝 ((x / t) * funf20 t)) := by
        have ht0 : 0 < t := hx.1.trans ht.1
        have h1 : Tendsto (fun s : ℝ ↦ (t - x) / (t - s)) (𝓝[>] 0) (𝓝 ((t - x) / t)) := by
          have hc : ContinuousAt (fun s : ℝ ↦ (t - x) / (t - s)) 0 :=
            continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun s : ℝ ↦ (x - s) / (t - s)) (𝓝[>] 0) (𝓝 (x / t)) := by
          have hc : ContinuousAt (fun s : ℝ ↦ (x - s) / (t - s)) 0 :=
            (continuousAt_const.sub continuousAt_id).div
              (continuousAt_const.sub continuousAt_id) (by linarith)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have htot := (h1.mul tendsto_funf20_nhdsGT_zero).add (h2.mul_const (funf20 t))
        rw [mul_zero, zero_add] at htot
        exact htot
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hx.1] with s hs using hconv s hs
    have hlim2 : Tendsto (fun t : ℝ ↦ (x / t) * funf20 t) (𝓝[<] 1) (𝓝 (x * Real.log 2)) := by
      have h1 : Tendsto (fun t : ℝ ↦ x / t) (𝓝[<] 1) (𝓝 x) := by
        have hc : ContinuousAt (fun t : ℝ ↦ x / t) 1 :=
          continuousAt_const.div continuousAt_id one_ne_zero
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact h1.mul tendsto_funf20_nhdsLT_one
    refine ge_of_tendsto hlim2 ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with t ht using hstep1 t ht
  by_contra hge
  push Not at hge
  have heq_r : funf20 r = r * Real.log 2 := le_antisymm (hle_all r hr) hge
  have heq_left : ∀ s ∈ Ioo (0 : ℝ) r, funf20 s = s * Real.log 2 := by
    intro s hs
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hr.2⟩
    refine le_antisymm (hle_all s hs1) ?_
    have hconv : ∀ t ∈ Ioo r 1,
        funf20 r ≤ ((t - r) / (t - s)) * funf20 s + ((r - s) / (t - s)) * funf20 t := by
      intro t ht
      have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans ht.1, ht.2⟩
      have hts : 0 < t - s := by linarith [hs.2, ht.1]
      have ha : 0 ≤ (t - r) / (t - s) := div_nonneg (by linarith [ht.1]) hts.le
      have hb : 0 ≤ (r - s) / (t - s) := div_nonneg (by linarith [hs.2]) hts.le
      have hab : (t - r) / (t - s) + (r - s) / (t - s) = 1 := by
        field_simp [hts.ne']; ring
      have hcomb : ((t - r) / (t - s)) * s + ((r - s) / (t - s)) * t = r := by
        field_simp [hts.ne']; ring
      have hc := convexOn_funf20.2 hs1 ht1 ha hb hab
      simpa only [smul_eq_mul, hcomb] using hc
    have hlim : Tendsto (fun t : ℝ ↦
        ((t - r) / (t - s)) * funf20 s + ((r - s) / (t - s)) * funf20 t)
        (𝓝[<] 1) (𝓝 (((1 - r) / (1 - s)) * funf20 s + ((r - s) / (1 - s)) * Real.log 2)) := by
      have h1 : Tendsto (fun t : ℝ ↦ (t - r) / (t - s)) (𝓝[<] 1) (𝓝 ((1 - r) / (1 - s))) := by
        have hc : ContinuousAt (fun t : ℝ ↦ (t - r) / (t - s)) 1 :=
          (continuousAt_id.sub continuousAt_const).div
            (continuousAt_id.sub continuousAt_const) (by linarith [hs1.2])
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ ↦ (r - s) / (t - s)) (𝓝[<] 1) (𝓝 ((r - s) / (1 - s))) := by
        have hc : ContinuousAt (fun t : ℝ ↦ (r - s) / (t - s)) 1 :=
          continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by linarith [hs1.2])
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      exact (h1.mul_const (funf20 s)).add (h2.mul tendsto_funf20_nhdsLT_one)
    have hlim_le : funf20 r ≤
        ((1 - r) / (1 - s)) * funf20 s + ((r - s) / (1 - s)) * Real.log 2 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht using hconv t ht
    rw [heq_r] at hlim_le
    have h1ms : 0 < 1 - s := by linarith [hs1.2]
    have h1mr : 0 < 1 - r := by linarith [hr.2]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1ms] at hlim_le
    nlinarith
  have hlim_zero : Tendsto (fun s : ℝ ↦ funf20 s / s ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hpoly : Tendsto (fun s : ℝ ↦ 3 / 4 + s ^ 2 / 4) (𝓝[>] 0) (𝓝 (3 / 4)) := by
      have hc : Continuous (fun s : ℝ ↦ (3 : ℝ) / 4 + s ^ 2 / 4) := by fun_prop
      convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have hart : Tendsto (fun s : ℝ ↦ Real.artanh s / s) (𝓝[>] 0) (𝓝 1) :=
      Real.tendsto_artanh_div_nhdsNE_zero.mono_left
        (nhdsWithin_mono 0 fun _ hu ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hu).ne')
    have htot := ((hpoly.mul tendsto_funf1_nhdsGT_zero).mul tendsto_legendreK_nhdsGT_zero).sub
      (tendsto_legendreEc_sub_sq_mul_legendreK_div_sq_nhdsGT_zero.mul hart)
    have hval : 3 / 4 * (2 / 3) * (Real.pi / 2) - Real.pi / 4 * 1 = 0 := by ring
    rw [hval] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    rw [funf20_def, funf1_def]
    field_simp [hs.1.ne']
  have hlog_le : Real.log 2 ≤ 0 := by
    refine ge_of_tendsto hlim_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hr.2⟩
    rw [heq_left s hs]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs1.1, hs1.2]
    have hquot : s * Real.log 2 / s ^ 3 = Real.log 2 / s ^ 2 := by
      field_simp [hs.1.ne']
    rw [hquot, le_div_iff₀ (sq_pos_of_pos hs.1)]
    nlinarith [Real.log_pos one_lt_two]
  linarith [Real.log_pos one_lt_two]

/-- Theorem 3.2(4), equation \eqref{f24}:
$\frac{3}{4} + \frac{r^2}{4} P_4(r) < f_{25}(r) < \frac{3}{4} + \frac{r^2}{4}$
for $r \in (0, 1)$. -/
theorem funf25_bounds_of_polyP4 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    3 / 4 + r ^ 2 / 4 * polyP4 r < funf25 r ∧ funf25 r < 3 / 4 + r ^ 2 / 4 := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr2_pos : 0 < r ^ 2 / 4 := div_pos (sq_pos_of_pos hr.1) zero_lt_four
  have hf24_mem : funf24 r ∈ Set.Ioo (1 / 40) 1 := by
    rw [← image_funf24_Ioo]; exact ⟨r, hr, rfl⟩
  have hf25_eq : funf25 r = 3 / 4 + r ^ 2 / 4 * funf24 r := by
    rw [funf25_def, funf24_def]; field_simp [hr.1.ne']; ring
  constructor
  · rw [polyP4_def, mul_max_of_nonneg _ _ hr2_pos.le, add_max, max_lt_iff]
    constructor
    · rw [hf25_eq]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hf24_mem.1 hr2_pos) (3 / 4)
    · have hsub_pos : 0 < r - (1 - r ^ 2) * Real.artanh r :=
        sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)
      have hk_pos : 0 < legendreK r := legendreK_pos hr2
      have hden_pos : 0 < (r - (1 - r ^ 2) * Real.artanh r) * legendreK r :=
        mul_pos hsub_pos hk_pos
      have hlog16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      have hdiff : funf25 r - (3 / 4 + r ^ 2 / 4 *
          (1 - Real.log 16 / (r * (r - (1 - r ^ 2) * Real.artanh r) * legendreK r))) =
          (r * Real.log 2 - funf20 r) / ((r - (1 - r ^ 2) * Real.artanh r) * legendreK r) := by
        rw [funf25_def, funf20_def, hlog16]
        field_simp [hr.1.ne', hsub_pos.ne', hk_pos.ne']; ring
      have hpos := div_pos (sub_pos.mpr (funf20_lt_mul_log_two hr)) hden_pos
      linarith
  · rw [hf25_eq]
    have hlt := mul_lt_mul_of_pos_left hf24_mem.2 hr2_pos
    linarith

/-! ### Corollary 3.3: Monotonicity, Range of $f_{25}$, and Inequality \eqref{Ineqf25} -/

/-- Corollary 3.3: $f_{25}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf25 : StrictMonoOn funf25 (Ioo 0 1) := by
  intro r hr s hs hrs
  have hf24_r : funf24 r ∈ Set.Ioo (1 / 40) 1 := by
    rw [← image_funf24_Ioo]; exact ⟨r, hr, rfl⟩
  have hf24_pos : 0 < funf24 r := lt_trans (by norm_num) hf24_r.1
  have h24_lt : funf24 r < funf24 s := strictMonoOn_funf24 hr hs hrs
  have hsq_lt : r ^ 2 / 4 < s ^ 2 / 4 := by nlinarith [hr.1, hrs]
  have hr_eq : funf25 r = 3 / 4 + r ^ 2 / 4 * funf24 r := by
    rw [funf25_def, funf24_def]; field_simp [hr.1.ne']; ring
  have hs_eq : funf25 s = 3 / 4 + s ^ 2 / 4 * funf24 s := by
    rw [funf25_def, funf24_def]; field_simp [hs.1.ne']; ring
  rw [hr_eq, hs_eq]
  nlinarith [div_pos (sq_pos_of_pos hr.1) zero_lt_four]

/-- Corollary 3.3: $f_{25}(0^+) = 3 / 4$. -/
theorem tendsto_funf25_nhdsGT_zero : Tendsto funf25 (𝓝[>] 0) (𝓝 (3 / 4)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2 / 4) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ 2 / 4) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have htot := (tendsto_const_nhds (x := (3 / 4 : ℝ))).add
    (hr2.mul tendsto_funf24_nhdsGT_zero)
  rw [zero_mul, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funf25_def, funf24_def]; field_simp [hr.1.ne']; ring

/-- Corollary 3.3: $f_{25}$ maps $(0, 1)$ strictly increasingly onto $(3 / 4, 1)$. -/
theorem image_funf25_Ioo : funf25 '' Ioo 0 1 = Set.Ioo (3 / 4) 1 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funf25 ?_
    tendsto_funf25_nhdsGT_zero tendsto_funf25_nhdsLT_one
  intro r hr
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hK_cont := continuousAt_legendreK_Ioo hr
  have hE_cont : ContinuousAt legendreEc r := continuous_legendreEc.continuousAt
  have hart_cont := (hasDerivAt_artanh_Ioo hr).continuousAt
  have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  have hc : ContinuousAt funf25 r := by
    change ContinuousAt (fun t : ℝ ↦ funf25 t) r
    simp only [funf25_def]
    fun_prop (disch := exact mul_ne_zero hsub_ne hk_ne)
  exact hc.continuousWithinAt

private lemma legendreK_sub_legendreEc_div_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (legendreK r - legendreEc r) / (r ^ 2 * legendreK r) =
      1 - funf25 r * ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r)) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
  have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  rw [funf25_def]
  field_simp [hr.1.ne', hk_ne, hart_ne, hsub_ne]; ring

private lemma artanh_ratio_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < (r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r) :=
  div_pos (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr))
    (mul_pos (sq_pos_of_pos hr.1) (Real.artanh_pos hr))

/-- Corollary 3.3, equation \eqref{Ineqf25}:
$1 - \frac{r - r'^2 \mathrm{arth}\,r}{r^2 \mathrm{arth}\,r} <
\frac{\mathscr{K}(r) - \mathscr{E}(r)}{r^2 \mathscr{K}(r)} <
1 - \frac{3}{4} \frac{r - r'^2 \mathrm{arth}\,r}{r^2 \mathrm{arth}\,r}$ for all $r \in (0, 1)$. -/
theorem legendreK_sub_legendreEc_div_bounds {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    1 - (r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r) <
      (legendreK r - legendreEc r) / (r ^ 2 * legendreK r) ∧
    (legendreK r - legendreEc r) / (r ^ 2 * legendreK r) <
      1 - 3 / 4 * ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r)) := by
  have hf25_mem : funf25 r ∈ Set.Ioo (3 / 4) 1 := by
    rw [← image_funf25_Ioo]; exact ⟨r, hr, rfl⟩
  have hq_pos := artanh_ratio_pos hr
  rw [legendreK_sub_legendreEc_div_eq hr]
  exact ⟨by nlinarith [hf25_mem.2], by nlinarith [hf25_mem.1]⟩

/-- Corollary 3.3: The lower constant $1$ in \eqref{Ineqf25} is best possible. -/
theorem best_lower_const_Ineqf25 {c : ℝ}
    (hc : ∀ r ∈ Ioo (0 : ℝ) 1,
      1 - c * ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r)) <
        (legendreK r - legendreEc r) / (r ^ 2 * legendreK r)) :
    1 ≤ c := by
  refine le_of_tendsto tendsto_funf25_nhdsLT_one ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hcr := hc r hr
  rw [legendreK_sub_legendreEc_div_eq hr] at hcr
  have hlt : funf25 r * ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r)) <
      c * ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r)) := by linarith
  exact ((mul_lt_mul_iff_left₀ (artanh_ratio_pos hr)).mp hlt).le

/-- Corollary 3.3: The upper constant $3 / 4$ in \eqref{Ineqf25} is best possible. -/
theorem best_upper_const_Ineqf25 {c : ℝ}
    (hc : ∀ r ∈ Ioo (0 : ℝ) 1,
      (legendreK r - legendreEc r) / (r ^ 2 * legendreK r) <
        1 - c * ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r))) :
    c ≤ 3 / 4 := by
  refine ge_of_tendsto tendsto_funf25_nhdsGT_zero ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hcr := hc r hr
  rw [legendreK_sub_legendreEc_div_eq hr] at hcr
  have hlt : c * ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r)) <
      funf25 r * ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * Real.artanh r)) := by linarith
  exact ((mul_lt_mul_iff_left₀ (artanh_ratio_pos hr)).mp hlt).le

end Papers.arxiv_2103_04072
