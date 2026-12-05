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

import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Preliminaries B: Lemma 2.1(10) Absolute Monotonicity and Lemma 2.2

This module completes Lemma 2.1(10) (`funf13`–`funf14`) and proves Lemma 2.2 (`funf15`–`funf17`)
of Qiu, Bao, Ma, and Jiang (`arXiv:2103.04072`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Finset Set TauCeti.Real
open scoped Topology Nat

/-! ### Lemma 2.2: Monotonicity and Ranges of $f_{15}$, $f_{16}$, and $f_{17}$ -/

/-- Relation $f_{15}(r^2) = \frac{\pi}{2 h_1(r)}$ for $r \in (0, 1)$. -/
theorem funf15_sq_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funf15 (r ^ 2) = (Real.pi / 2) / funH1 r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
  rw [funf15_def, funH1_def, funF1_sq_eq_artanh_div ⟨by linarith [hr.1], hr.2⟩ hr.1.ne',
    legendreK_eq_pi_div_two_mul_funF0 hr2]
  field_simp [hr.1.ne', Real.pi_ne_zero, hk_ne, hart_ne]

/-- Lemma 2.2(1): $f_{15}(x) = F_1(x)/F_0(x)$ is strictly increasing from $(0, 1)$ onto
$(1, \pi/2)$. -/
theorem strictMonoOn_funf15 : StrictMonoOn funf15 (Ioo 0 1) := by
  intro x hx y hy hxy
  have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hx.1, by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le (hxy.trans hy.2)⟩
  have hry : √y ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hy.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hy.1.le hy.2⟩
  have hrxy : √x < √y := Real.sqrt_lt_sqrt hx.1.le hxy
  rw [← Real.sq_sqrt hx.1.le, ← Real.sq_sqrt hy.1.le, funf15_sq_eq hrx, funf15_sq_eq hry]
  have hh1_y : 0 < funH1 √y := by
    rw [funH1_def]
    exact div_pos (mul_pos hry.1 (legendreK_pos (by nlinarith [hry.1, hry.2])))
      (Real.artanh_pos hry)
  exact div_lt_div_of_pos_left (by positivity) hh1_y (strictAntiOn_funH1 hrx hry hrxy)

theorem tendsto_funf15_nhdsGT_zero : Tendsto funf15 (𝓝[>] 0) (𝓝 1) := by
  have h0 : ContinuousAt funf15 0 := by
    have hf0 : ContinuousAt funF0 0 :=
      (hasDerivAt_funF0 (by norm_num : |(0 : ℝ)| < 1)).continuousAt
    have hf1 : ContinuousAt funF1 0 :=
      (hasDerivAt_funF1 (by norm_num : |(0 : ℝ)| < 1)).continuousAt
    exact hf1.div hf0 (by rw [funF0_def, ordinaryHypergeometric_zero]; exact one_ne_zero)
  have ht : Tendsto funf15 (𝓝 0) (𝓝 (funf15 0)) := h0.tendsto
  have hval : funf15 0 = 1 := by
    rw [funf15_def, funF1_def, funF0_def, ordinaryHypergeometric_zero, ordinaryHypergeometric_zero,
      div_one]
  rw [hval] at ht
  exact ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private lemma tendsto_sqrt_nhdsLT_one : Tendsto (fun x : ℝ ↦ √x) (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht : Tendsto (fun x : ℝ ↦ √x) (𝓝 1) (𝓝 √1) := Real.continuous_sqrt.continuousAt.tendsto
    rw [Real.sqrt_one] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [Set.mem_Iio, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hx.1.le hx.2

theorem tendsto_funf15_nhdsLT_one : Tendsto funf15 (𝓝[<] 1) (𝓝 (Real.pi / 2)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hsqrt := tendsto_sqrt_nhdsLT_one
  have hcomp := ((tendsto_const_nhds (x := Real.pi / 2)).div tendsto_funH1_nhdsLT_one
    one_ne_zero).comp hsqrt
  rw [div_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [hmem] with x hx
  have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
  calc
    ((fun r ↦ (Real.pi / 2) / funH1 r) ∘ fun t ↦ √t) x
      = (Real.pi / 2) / funH1 √x := rfl
    _ = funf15 (√x ^ 2) := (funf15_sq_eq hrx).symm
    _ = funf15 x := by rw [Real.sq_sqrt hx.1.le]

theorem image_funf15_Ioo : funf15 '' Ioo 0 1 = Set.Ioo 1 (Real.pi / 2) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funf15 ?_
    tendsto_funf15_nhdsGT_zero tendsto_funf15_nhdsLT_one
  intro x hx
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hf0_ne : funF0 x ≠ 0 := by
    have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
    have hpos : 0 < funF0 (√x ^ 2) := by
      have hk := legendreK_pos (by nlinarith [hrx.1, hrx.2] : √x ^ 2 < 1)
      rw [legendreK_eq_pi_div_two_mul_funF0 (by nlinarith [hrx.1, hrx.2] : √x ^ 2 < 1)] at hk
      exact pos_of_mul_pos_right hk (by positivity)
    have hsq : √x ^ 2 = x := Real.sq_sqrt hx.1.le
    rw [hsq] at hpos
    exact hpos.ne'
  exact ((hasDerivAt_funF1 hx1).continuousAt.div
    (hasDerivAt_funF0 hx1).continuousAt hf0_ne).continuousWithinAt

/-- Lemma 2.2(2): $f_{16}(x) = G_1(x)/G_0(x)$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf16 : StrictMonoOn funf16 (Ioo 0 1) := by
  let a1 : ℕ → ℝ := fun n ↦ 3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))
  let b0 : ℕ → ℝ := fun n ↦ seqA n / ((n : ℝ) + 1)
  have ha1_pos : ∀ n : ℕ, 0 < a1 n := fun n ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [a1]; positivity
  have hb0_pos : ∀ n : ℕ, 0 < b0 n := fun n ↦ by
    have ha := seqA_pos n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [b0]; positivity
  have ha1_sum : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a1 n * x ^ n) := fun x hx ↦
    (hasSum_funG1 hx).summable
  have hb0_sum : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ b0 n * x ^ n) := fun x hx ↦
    (hasSum_funG0 hx).summable
  have hratio : StrictMono (fun n : ℕ ↦ a1 n / b0 n) := by
    refine strictMono_nat_of_lt_succ fun n : ℕ ↦ ?_
    dsimp only [a1, b0]
    have ha := seqA_pos n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h2n3' : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
    have h2n5 : 2 * ((n : ℝ) + 1) + 3 ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
    rw [seqA_succ]
    have hstep :
        (3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) / (seqA n / ((n : ℝ) + 1)) =
          3 * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * seqA n) := by
      field_simp [ha.ne', h2n1, h2n3, hn1]
    have hstep_succ :
        (3 / ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 3))) /
          (((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * seqA n /
            (((n + 1 : ℕ) : ℝ) + 1)) =
          12 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) /
            ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) * seqA n) := by
      push_cast
      field_simp [ha.ne', h2n1, h2n3, h2n3', h2n5, hn1, hn2]; ring
    rw [hstep, hstep_succ, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        (12 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) *
          ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) -
        (3 * ((n : ℝ) + 1)) *
          ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5)) =
        9 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) := by ring
    have hpoly :
        (3 * ((n : ℝ) + 1)) *
          ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5)) <
        (12 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) *
          ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) := by
      have hpos : 0 < 9 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) := by positivity
      linarith
    calc
      3 * ((n : ℝ) + 1) *
          ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) * seqA n)
        = (3 * ((n : ℝ) + 1) *
            ((2 * (n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5))) * seqA n := by ring
      _ < (12 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) *
            ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * seqA n :=
          mul_lt_mul_of_pos_right hpoly ha
      _ = 12 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) *
            ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * seqA n) := by ring
  have hbk :=
    PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono ha1_sum hb0_sum hb0_pos hratio
  intro x hx y hy hxy
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hy1 : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  rw [funf16_def, funf16_def, ← (hasSum_funG1 hx1).tsum_eq, ← (hasSum_funG0 hx1).tsum_eq,
    ← (hasSum_funG1 hy1).tsum_eq, ← (hasSum_funG0 hy1).tsum_eq]
  exact hbk hx hy hxy

/-- Identity $G_1(r^2) = \frac{3}{2} f_1(r)$ for $r \in (0, 1)$. -/
theorem funG1_sq_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funG1 (r ^ 2) = 3 / 2 * funf1 r := by
  have hr2 : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    nlinarith [hr.1, hr.2]
  have h1 := hasSum_funG1 hr2
  have h2 := (hasSum_funf1 ⟨by linarith [hr.1], hr.2⟩ hr.1.ne').mul_left (3 / 2 : ℝ)
  refine h1.unique ?_
  refine h2.congr_fun fun n : ℕ ↦ ?_
  rw [pow_mul]
  ring

/-- Identity $G_0(r^2) = \frac{4}{\pi r^2}(\mathscr{E}(r) - (1 - r^2)\mathscr{K}(r))$
for $r \in (0, 1)$. -/
theorem funG0_sq_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funG0 (r ^ 2) = 4 / (Real.pi * r ^ 2) * (legendreEc r - (1 - r ^ 2) * legendreK r) := by
  have hr2 : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    nlinarith [hr.1, hr.2]
  have h1 := hasSum_funG0 hr2
  have h2 := (hasSum_legendreEc_sub_sq_mul_legendreK_div_sq hr.1.ne'
    (by nlinarith [hr.1, hr.2])).mul_left (4 / Real.pi)
  have hrhs : 4 / Real.pi * ((legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) =
      4 / (Real.pi * r ^ 2) * (legendreEc r - (1 - r ^ 2) * legendreK r) := by
    field_simp [Real.pi_ne_zero, hr.1.ne']
  rw [hrhs] at h2
  refine h1.unique ?_
  refine h2.congr_fun fun n : ℕ ↦ ?_
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [pow_mul]
  field_simp [Real.pi_ne_zero, hn]

theorem tendsto_funf16_nhdsGT_zero : Tendsto funf16 (𝓝[>] 0) (𝓝 1) := by
  have h0 : ContinuousAt funf16 0 := by
    have hg0 : ContinuousAt funG0 0 := by
      have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
      exact (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc
        (by norm_num : |(0 : ℝ)| < 1)).continuousAt
    have hg1 : ContinuousAt funG1 0 := by
      have hc : ∀ n : ℕ, (5 / 2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
      exact (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) 1 hc
        (by norm_num : |(0 : ℝ)| < 1)).continuousAt
    exact hg1.div hg0 (by rw [funG0_def, ordinaryHypergeometric_zero]; exact one_ne_zero)
  have ht : Tendsto funf16 (𝓝 0) (𝓝 (funf16 0)) := h0.tendsto
  have hval : funf16 0 = 1 := by
    rw [funf16_def, funG1_def, funG0_def, ordinaryHypergeometric_zero, ordinaryHypergeometric_zero,
      div_one]
  rw [hval] at ht
  exact ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem tendsto_funf16_nhdsLT_one : Tendsto funf16 (𝓝[<] 1) (𝓝 (3 * Real.pi / 8)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hsqrt := tendsto_sqrt_nhdsLT_one
  have hnum : Tendsto (fun r : ℝ ↦ 3 / 2 * funf1 r) (𝓝[<] 1) (𝓝 (3 / 2)) := by
    simpa using tendsto_funf1_nhdsLT_one.const_mul (3 / 2 : ℝ)
  have hden : Tendsto (fun r : ℝ ↦
      4 / (Real.pi * r ^ 2) * (legendreEc r - (1 - r ^ 2) * legendreK r))
      (𝓝[<] 1) (𝓝 (4 / Real.pi)) := by
    have h1 : Tendsto (fun r : ℝ ↦ 4 / (Real.pi * r ^ 2)) (𝓝[<] 1) (𝓝 (4 / Real.pi)) := by
      have ht : Tendsto (fun r : ℝ ↦ 4 / (Real.pi * r ^ 2)) (𝓝 1) (𝓝 (4 / (Real.pi * 1 ^ 2))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_id.pow 2))
          (by positivity)
      norm_num at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ ↦ legendreEc r - (1 - r ^ 2) * legendreK r) (𝓝[<] 1) (𝓝 1) := by
      have he1 : Tendsto legendreEc (𝓝[<] 1) (𝓝 1) := by
        simpa [legendreEc_one] using tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds
      simpa using he1.sub tendsto_one_sub_sq_mul_legendreK_nhdsLT_one
    simpa using h1.mul h2
  have hquot := (hnum.div hden (by positivity)).comp hsqrt
  rw [show (3 / 2 : ℝ) / (4 / Real.pi) = 3 * Real.pi / 8 by
    field_simp [Real.pi_ne_zero]; norm_num] at hquot
  refine hquot.congr' ?_
  filter_upwards [hmem] with x hx
  have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
  calc
    (((fun r ↦ 3 / 2 * funf1 r) /
        fun r ↦ 4 / (Real.pi * r ^ 2) * (legendreEc r - (1 - r ^ 2) * legendreK r)) ∘
      fun t ↦ √t) x
      = (3 / 2 * funf1 √x) /
          (4 / (Real.pi * √x ^ 2) * (legendreEc √x - (1 - √x ^ 2) * legendreK √x)) := rfl
    _ = funG1 (√x ^ 2) / funG0 (√x ^ 2) := by rw [funG1_sq_eq hrx, funG0_sq_eq hrx]
    _ = funf16 x := by rw [Real.sq_sqrt hx.1.le, funf16_def]

theorem image_funf16_Ioo : funf16 '' Ioo 0 1 = Set.Ioo 1 (3 * Real.pi / 8) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funf16 ?_
    tendsto_funf16_nhdsGT_zero tendsto_funf16_nhdsLT_one
  intro x hx
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hg0 : ContinuousAt funG0 x := by
    have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
    exact (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc
      (by simpa using hx1)).continuousAt
  have hg1 : ContinuousAt funG1 x := by
    have hc : ∀ n : ℕ, (5 / 2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
    exact (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) 1 hc
      (by simpa using hx1)).continuousAt
  have hg0_ne : funG0 x ≠ 0 := by
    have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
    have hpos : 0 < funG0 (√x ^ 2) := by
      rw [funG0_sq_eq hrx]
      exact mul_pos (div_pos (by norm_num) (mul_pos Real.pi_pos (pow_pos hrx.1 2)))
        (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hrx))
    have hsq : √x ^ 2 = x := Real.sq_sqrt hx.1.le
    rw [hsq] at hpos
    exact hpos.ne'
  exact (hg1.div hg0 hg0_ne).continuousWithinAt

/-! ### Lemma 2.2(3): Properties of $f_{17}$ -/

/-- Expression $f_{17}(x) = F_0(x) - \frac{3 F_1(x)}{4 f_{16}(x)}$ for $x \in (0, 1)$. -/
theorem funf17_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    funf17 x = funF0 x - 3 * funF1 x / (4 * funf16 x) := by
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have h1x : 1 - x ≠ 0 := by linarith [hx.2]
  have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx.1.le
  have hg1_ne : funG1 x ≠ 0 := by
    have hpos : 0 < funG1 (√x ^ 2) := by
      rw [funG1_sq_eq hrx]
      exact mul_pos (by norm_num) (funf1_pos hrx)
    rw [hsq] at hpos
    exact hpos.ne'
  have hg0_ne : funG0 x ≠ 0 := by
    have hpos : 0 < funG0 (√x ^ 2) := by
      rw [funG0_sq_eq hrx]
      exact mul_pos (div_pos (by norm_num) (mul_pos Real.pi_pos (pow_pos hrx.1 2)))
        (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hrx))
    rw [hsq] at hpos
    exact hpos.ne'
  rw [funf17_def, funf16_def, deriv_funF0 hx1, deriv_funF1 hx1]
  field_simp [h1x, hg1_ne, hg0_ne]

/-- Lemma 2.2(3): $f_{17}(x) = F_0(x) - F_1(x) F_0'(x) / F_1'(x)$ is strictly increasing on
$(0, 1)$. -/
theorem strictMonoOn_funf17 : StrictMonoOn funf17 (Ioo 0 1) := by
  intro x hx y hy hxy
  rw [funf17_eq hx, funf17_eq hy]
  have hf16_x : 0 < funf16 x := by
    have hmem : funf16 x ∈ funf16 '' Ioo 0 1 := ⟨x, hx, rfl⟩
    rw [image_funf16_Ioo] at hmem
    linarith [hmem.1]
  have hf16_y : 0 < funf16 y := by
    have hmem : funf16 y ∈ funf16 '' Ioo 0 1 := ⟨y, hy, rfl⟩
    rw [image_funf16_Ioo] at hmem
    linarith [hmem.1]
  have hf1_x : 0 < funF1 x := by
    have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
    have hpos : 0 < funF1 (√x ^ 2) := by
      rw [funF1_sq_eq_artanh_div ⟨by linarith [hrx.1], hrx.2⟩ hrx.1.ne']
      exact div_pos (Real.artanh_pos hrx) hrx.1
    have hsq : √x ^ 2 = x := Real.sq_sqrt hx.1.le
    rw [hsq] at hpos
    exact hpos
  have hmvt : ∃ c ∈ Ioo x y,
      (funF1 y - funF1 x) * (funG0 c / (4 * (1 - c))) =
        (funF0 y - funF0 x) * (funG1 c / (3 * (1 - c))) :=
    exists_ratio_hasDerivAt_eq_ratio_slope funF0 (fun t ↦ funG0 t / (4 * (1 - t))) hxy
      (fun t ht ↦ (hasDerivAt_funF0 (abs_lt.mpr
        ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hasDerivAt_funF0 (abs_lt.mpr
        ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩))
      funF1 (fun t ↦ funG1 t / (3 * (1 - t)))
      (fun t ht ↦ (hasDerivAt_funF1 (abs_lt.mpr
        ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hasDerivAt_funF1 (abs_lt.mpr
        ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩))
  obtain ⟨c, hc, hratio⟩ := hmvt
  have hc_mem : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, hc.1], by linarith [hy.2, hc.2]⟩
  have h1c : 0 < 1 - c := by linarith [hc_mem.2]
  have hrc : √c ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hc_mem.1, by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hc_mem.1.le hc_mem.2⟩
  have hsq_c : √c ^ 2 = c := Real.sq_sqrt hc_mem.1.le
  have hg0_c : 0 < funG0 c := by
    have hpos : 0 < funG0 (√c ^ 2) := by
      rw [funG0_sq_eq hrc]
      exact mul_pos (div_pos (by norm_num) (mul_pos Real.pi_pos (pow_pos hrc.1 2)))
        (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hrc))
    rw [hsq_c] at hpos
    exact hpos
  have hg1_c : 0 < funG1 c := by
    have hpos : 0 < funG1 (√c ^ 2) := by
      rw [funG1_sq_eq hrc]
      exact mul_pos (by norm_num) (funf1_pos hrc)
    rw [hsq_c] at hpos
    exact hpos
  have hf1_lt : funF1 x < funF1 y := by
    have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hy1 : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    have hsx := hasSum_funF1 hx1
    have hsy := hasSum_funF1 hy1
    rw [← hsx.tsum_eq, ← hsy.tsum_eq]
    refine hsx.summable.tsum_lt_tsum (i := 1) ?_ ?_ hsy.summable
    · intro n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1.le hxy.le n) (by positivity)
    · norm_num; linarith
  have hf16_cy : funf16 c < funf16 y := strictMonoOn_funf16 hc_mem hy hc.2
  have hstep1 : 3 * (funF1 y - funF1 x) / (4 * funf16 y) < funF0 y - funF0 x := by
    have hstep1a : 3 * (funF1 y - funF1 x) / (4 * funf16 y) <
        3 * (funF1 y - funF1 x) / (4 * funf16 c) :=
      div_lt_div_of_pos_left (mul_pos (by norm_num) (sub_pos.mpr hf1_lt))
        (mul_pos (by norm_num) (by linarith [hf16_x, strictMonoOn_funf16 hx hc_mem hc.1]))
        (mul_lt_mul_of_pos_left hf16_cy (by norm_num))
    have hstep1b : 3 * (funF1 y - funF1 x) / (4 * funf16 c) = funF0 y - funF0 x := by
      rw [funf16_def]
      field_simp [h1c.ne', hg0_c.ne', hg1_c.ne'] at hratio ⊢
      linarith
    linarith
  have hstep2 : 3 * funF1 y / (4 * funf16 y) - 3 * funF1 x / (4 * funf16 x) <
      3 * (funF1 y - funF1 x) / (4 * funf16 y) := by
    have hinv : 1 / (4 * funf16 y) < 1 / (4 * funf16 x) :=
      one_div_lt_one_div_of_lt (mul_pos (by norm_num) hf16_x)
        (mul_lt_mul_of_pos_left (strictMonoOn_funf16 hx hy hxy) (by norm_num))
    have hdiff : (3 * funF1 x) * (1 / (4 * funf16 y)) < (3 * funF1 x) * (1 / (4 * funf16 x)) :=
      mul_lt_mul_of_pos_left hinv (by positivity)
    calc
      3 * funF1 y / (4 * funf16 y) - 3 * funF1 x / (4 * funf16 x)
        = 3 * (funF1 y - funF1 x) / (4 * funf16 y) +
            ((3 * funF1 x) * (1 / (4 * funf16 y)) - (3 * funF1 x) * (1 / (4 * funf16 x))) := by
          ring
      _ < 3 * (funF1 y - funF1 x) / (4 * funf16 y) := by linarith
  linarith

theorem tendsto_funf17_nhdsGT_zero : Tendsto funf17 (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hf0 : ContinuousAt funF0 0 :=
    (hasDerivAt_funF0 (by norm_num : |(0 : ℝ)| < 1)).continuousAt
  have hf1 : ContinuousAt funF1 0 :=
    (hasDerivAt_funF1 (by norm_num : |(0 : ℝ)| < 1)).continuousAt
  have hg0 : ContinuousAt funG0 0 := by
    have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
    exact (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc
      (by norm_num : |(0 : ℝ)| < 1)).continuousAt
  have hg1 : ContinuousAt funG1 0 := by
    have hc : ∀ n : ℕ, (5 / 2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
    exact (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) 1 hc
      (by norm_num : |(0 : ℝ)| < 1)).continuousAt
  have hf16_0 : ContinuousAt funf16 0 :=
    hg1.div hg0 (by rw [funG0_def, ordinaryHypergeometric_zero]; exact one_ne_zero)
  have hden_ne : (4 : ℝ) * funf16 0 ≠ 0 := by
    rw [funf16_def, funG1_def, funG0_def, ordinaryHypergeometric_zero,
      ordinaryHypergeometric_zero]
    norm_num
  have ht : Tendsto (fun x : ℝ ↦ funF0 x - 3 * funF1 x / (4 * funf16 x)) (𝓝 0)
      (𝓝 (funF0 0 - 3 * funF1 0 / (4 * funf16 0))) :=
    (hf0.sub ((continuousAt_const.mul hf1).div (continuousAt_const.mul hf16_0) hden_ne)).tendsto
  have hval : funF0 0 - 3 * funF1 0 / (4 * funf16 0) = 1 / 4 := by
    rw [funf16_def, funF0_def, funF1_def, funG1_def, funG0_def,
      ordinaryHypergeometric_zero, ordinaryHypergeometric_zero,
      ordinaryHypergeometric_zero, ordinaryHypergeometric_zero]
    norm_num
  rw [hval] at ht
  refine (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).congr' ?_
  filter_upwards [hmem] with x hx
  exact (funf17_eq hx).symm

theorem tendsto_funf17_nhdsLT_one : Tendsto funf17 (𝓝[<] 1) (𝓝 (Real.log 4 / Real.pi)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hsqrt := tendsto_sqrt_nhdsLT_one
  have hlim_r : Tendsto (fun r : ℝ ↦
      (2 / Real.pi) * (legendreK r - (Real.artanh r / r) *
        ((legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) / funf1 r))
      (𝓝[<] 1) (𝓝 (Real.log 4 / Real.pi)) := by
    have hpartA : Tendsto (fun r : ℝ ↦ legendreK r - Real.artanh r / r)
        (𝓝[<] 1) (𝓝 (Real.log 2)) := by
      have hsub := tendsto_legendreK_sub_log_nhdsLT_one
      have hsqrt1 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
        have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 1) (𝓝 √(1 - 1 ^ 2)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            (tendsto_const_nhds.sub (tendsto_id.pow 2))
        simpa using ht.mono_left nhdsWithin_le_nhds
      have hlog_sq : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2)))
          (𝓝[<] 1) (𝓝 0) := by
        have hfourth : Tendsto (fun r : ℝ ↦ 4 * √(√(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
          simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsqrt1).const_mul (4 : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfourth ?_ ?_
        · filter_upwards [hmem] with r hr
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
          have hlt1 : √(1 - r ^ 2) < 1 := by
            have h := Real.sqrt_lt_sqrt h1r.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)
            rwa [Real.sqrt_one] at h
          exact mul_nonneg hsq_pos.le
            (Real.log_nonneg (by rw [le_div_iff₀ hsq_pos]; linarith))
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
      have hterm1 : Tendsto (fun r : ℝ ↦ ((1 - r) / r) * Real.log (4 / √(1 - r ^ 2)))
          (𝓝[<] 1) (𝓝 0) := by
        have hup : Tendsto (fun r : ℝ ↦ (2 : ℝ) * (√(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2))))
            (𝓝[<] 1) (𝓝 0) := by simpa using hlog_sq.const_mul (2 : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
        · filter_upwards [hmem] with r hr
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
          have hlt1 : √(1 - r ^ 2) < 1 := by
            have h := Real.sqrt_lt_sqrt h1r.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)
            rwa [Real.sqrt_one] at h
          exact mul_nonneg (div_nonneg (sub_nonneg.mpr hr.2.le) hr.1.le)
            (Real.log_nonneg (by rw [le_div_iff₀ hsq_pos]; linarith))
        · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr2
          have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr2.1], hr2.2⟩
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
          have hlt1 : √(1 - r ^ 2) < 1 := by
            have h := Real.sqrt_lt_sqrt h1r.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)
            rwa [Real.sqrt_one] at h
          have hlog_nn : 0 ≤ Real.log (4 / √(1 - r ^ 2)) :=
            Real.log_nonneg (by rw [le_div_iff₀ hsq_pos]; linarith)
          have hle_sq : (1 - r) / r ≤ 2 * √(1 - r ^ 2) := by
            have hsq_le : 1 - r ≤ √(1 - r ^ 2) := by
              have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr.2.le
              refine (sq_le_sq₀ h1mr (Real.sqrt_nonneg _)).mp ?_
              rw [Real.sq_sqrt h1r.le]
              nlinarith [hr.1, hr.2]
            rw [div_le_iff₀ hr.1]
            nlinarith [hr2.1, Real.sqrt_nonneg (1 - r ^ 2)]
          calc
            ((1 - r) / r) * Real.log (4 / √(1 - r ^ 2))
              ≤ (2 * √(1 - r ^ 2)) * Real.log (4 / √(1 - r ^ 2)) :=
                mul_le_mul_of_nonneg_right hle_sq hlog_nn
            _ = 2 * (√(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2))) := by ring
      have hterm2 : Tendsto (fun r : ℝ ↦ (1 / r) * Real.log ((1 + r) / 4))
          (𝓝[<] 1) (𝓝 (-Real.log 2)) := by
        have h1 : Tendsto (fun r : ℝ ↦ (1 / r) * Real.log ((1 + r) / 4)) (𝓝 1)
            (𝓝 ((1 / 1) * Real.log ((1 + 1) / 4))) :=
          (tendsto_const_nhds.div tendsto_id one_ne_zero).mul
            ((Real.continuousAt_log (by norm_num)).tendsto.comp
              ((tendsto_const_nhds.add tendsto_id).div_const 4))
        have hval : (1 / (1 : ℝ)) * Real.log ((1 + 1) / 4) = -Real.log 2 := by
          rw [one_div, inv_one, one_mul, show (1 + 1 : ℝ) / 4 = 2⁻¹ by norm_num, Real.log_inv]
        rw [hval] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hcomb := (hsub.sub hterm1).sub hterm2
      rw [show (0 : ℝ) - 0 - -Real.log 2 = Real.log 2 by ring] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hmem] with r hr
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have h1mr : 0 < 1 - r := by linarith [hr.2]
      have h1pr : 0 < 1 + r := by linarith [hr.1]
      have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
      have hlog_rel : Real.artanh r =
          Real.log (4 / √(1 - r ^ 2)) + Real.log ((1 + r) / 4) := by
        rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩,
          ← Real.log_mul (div_pos (by norm_num) hsq_pos).ne' (div_pos h1pr (by norm_num)).ne']
        have hsq_id : ((1 + r) / (1 - r)) = ((4 / √(1 - r ^ 2)) * ((1 + r) / 4)) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt h1r.le]
          field_simp [h1mr.ne']; ring
        rw [hsq_id, Real.log_pow]
        push_cast; ring
      rw [hlog_rel]
      field_simp [hr.1.ne']; ring
    have hpartB : Tendsto (fun r : ℝ ↦ (Real.artanh r / r) *
        (1 - ((legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) / funf1 r))
        (𝓝[<] 1) (𝓝 0) := by
      have hsqrt1 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
        have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 1) (𝓝 √(1 - 1 ^ 2)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            (tendsto_const_nhds.sub (tendsto_id.pow 2))
        simpa using ht.mono_left nhdsWithin_le_nhds
      have hlog_sq : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2)))
          (𝓝[<] 1) (𝓝 0) := by
        have hfourth : Tendsto (fun r : ℝ ↦ 4 * √(√(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
          simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsqrt1).const_mul (4 : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfourth ?_ ?_
        · filter_upwards [hmem] with r hr
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
          have hlt1 : √(1 - r ^ 2) < 1 := by
            have h := Real.sqrt_lt_sqrt h1r.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)
            rwa [Real.sqrt_one] at h
          exact mul_nonneg hsq_pos.le
            (Real.log_nonneg (by rw [le_div_iff₀ hsq_pos]; linarith))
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
      have hkl : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r *
          Real.log (4 / √(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
        have hsub := tendsto_legendreK_sub_log_nhdsLT_one
        have h4 : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r * (4 / √(1 - r ^ 2)))
            (𝓝[<] 1) (𝓝 0) := by
          have h4' : Tendsto (fun r : ℝ ↦ 4 * (√(1 - r ^ 2) * legendreK r)) (𝓝[<] 1) (𝓝 0) := by
            have hlim : Tendsto (fun r : ℝ ↦ 4 * (√(1 - r ^ 2) *
                (legendreK r - Real.log (4 / √(1 - r ^ 2))) +
                √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2)))) (𝓝[<] 1) (𝓝 0) := by
              have hpart1 := hsqrt1.mul hsub
              rw [mul_zero] at hpart1
              simpa using (hpart1.add hlog_sq).const_mul (4 : ℝ)
            refine hlim.congr' ?_
            filter_upwards [hmem] with r _
            ring
          refine h4'.congr' ?_
          filter_upwards [hmem] with r hr
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hsq_ne : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
          have hsq2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
          calc
            4 * (√(1 - r ^ 2) * legendreK r)
              = √(1 - r ^ 2) ^ 2 * legendreK r * (4 / √(1 - r ^ 2)) := by
                field_simp [hsq_ne]
            _ = (1 - r ^ 2) * legendreK r * (4 / √(1 - r ^ 2)) := by rw [hsq2]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
        · filter_upwards [hmem] with r hr
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
          have hlt1 : √(1 - r ^ 2) < 1 := by
            have h := Real.sqrt_lt_sqrt h1r.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)
            rwa [Real.sqrt_one] at h
          exact mul_nonneg (mul_nonneg h1r.le (legendreK_pos (by nlinarith [hr.1, hr.2])).le)
            (Real.log_nonneg (by rw [le_div_iff₀ hsq_pos]; linarith))
        · filter_upwards [hmem] with r hr
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
          have hlog_le : Real.log (4 / √(1 - r ^ 2)) ≤ 4 / √(1 - r ^ 2) := by
            linarith [Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) hsq_pos)]
          exact mul_le_mul_of_nonneg_left hlog_le
            (mul_nonneg h1r.le (legendreK_pos (by nlinarith [hr.1, hr.2])).le)
      have hart_sq : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * Real.artanh r *
          Real.log (4 / √(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
        have hup_a : Tendsto (fun r : ℝ ↦ 4 * √(1 - r ^ 2) *
            Real.log (4 / √(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
          simpa [mul_assoc] using hlog_sq.const_mul (4 : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_a ?_ ?_
        · filter_upwards [hmem] with r hr
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
          have hlt1 : √(1 - r ^ 2) < 1 := by
            have h := Real.sqrt_lt_sqrt h1r.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)
            rwa [Real.sqrt_one] at h
          exact mul_nonneg (mul_nonneg h1r.le (Real.artanh_pos hr).le)
            (Real.log_nonneg (by rw [le_div_iff₀ hsq_pos]; linarith))
        · filter_upwards [hmem] with r hr
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
          have hlt1 : √(1 - r ^ 2) < 1 := by
            have h := Real.sqrt_lt_sqrt h1r.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)
            rwa [Real.sqrt_one] at h
          have hart_le : Real.artanh r ≤ 4 / √(1 - r ^ 2) := by
            rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩]
            have h1mr : 0 < 1 - r := by linarith [hr.2]
            have h1pr : 0 < 1 + r := by linarith [hr.1]
            have hle_sq : (1 + r) / (1 - r) ≤ (4 / √(1 - r ^ 2)) ^ 2 := by
              rw [div_pow, Real.sq_sqrt h1r.le, div_le_div_iff₀ h1mr h1r]
              nlinarith [hr.1, hr.2]
            have hlog_le := Real.log_le_log (div_pos h1pr h1mr) hle_sq
            rw [Real.log_pow] at hlog_le
            push_cast at hlog_le
            have h4pos : 0 < 4 / √(1 - r ^ 2) := div_pos (by norm_num) hsq_pos
            linarith [Real.log_le_sub_one_of_pos h4pos]
          have hlog_nn : 0 ≤ Real.log (4 / √(1 - r ^ 2)) :=
            Real.log_nonneg (by rw [le_div_iff₀ hsq_pos]; linarith)
          calc
            (1 - r ^ 2) * Real.artanh r * Real.log (4 / √(1 - r ^ 2))
              ≤ (1 - r ^ 2) * (4 / √(1 - r ^ 2)) * Real.log (4 / √(1 - r ^ 2)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hart_le h1r.le) hlog_nn
            _ = (√(1 - r ^ 2) ^ 2 * (4 / √(1 - r ^ 2))) * Real.log (4 / √(1 - r ^ 2)) := by
                  rw [Real.sq_sqrt h1r.le]
            _ = 4 * √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2)) := by
                  field_simp [hsq_pos.ne']
      have hup : Tendsto (fun r : ℝ ↦ 16 * ((1 - r ^ 2) * legendreK r *
          Real.log (4 / √(1 - r ^ 2)) +
          (1 - r ^ 2) * Real.artanh r * Real.log (4 / √(1 - r ^ 2)) +
          √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2))))
          (𝓝[<] 1) (𝓝 0) := by
        simpa using ((hkl.add hart_sq).add hlog_sq).const_mul (16 : ℝ)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards with r
        exact norm_nonneg _
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr2
        have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr2.1], hr2.2⟩
        have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
        have hlt1 : √(1 - r ^ 2) < 1 := by
          have h := Real.sqrt_lt_sqrt h1r.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)
          rwa [Real.sqrt_one] at h
        have hf1_gt : 2 / 3 < funf1 r := by
          have hm : funf1 r ∈ funf1 '' Ioo 0 1 := ⟨r, hr, rfl⟩
          rw [image_funf1_Ioo] at hm
          exact hm.1
        have hf1_le : funf1 r ≤ 1 := by
          have hm : funf1 r ∈ funf1 '' Ioo 0 1 := ⟨r, hr, rfl⟩
          rw [image_funf1_Ioo] at hm
          exact hm.2.le
        have he_ge : 1 ≤ legendreEc r := by
          have h := strictAntiOn_legendreEc hr.1.le zero_le_one hr.2
          rw [legendreEc_one] at h
          exact h.le
        have hq_pos : 0 < (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2 :=
          div_pos (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hr)) (pow_pos hr.1 2)
        have hq_le_one : (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2 ≤ 1 := by
          have hlim_q : Tendsto (fun t : ℝ ↦ (legendreEc t - (1 - t ^ 2) * legendreK t) / t ^ 2)
              (𝓝[<] 1) (𝓝 1) := by
            have h1 : Tendsto (fun t : ℝ ↦ legendreEc t - (1 - t ^ 2) * legendreK t)
                (𝓝[<] 1) (𝓝 1) := by
              have he1 : Tendsto legendreEc (𝓝[<] 1) (𝓝 1) := by
                simpa [legendreEc_one] using
                  tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds
              simpa using he1.sub tendsto_one_sub_sq_mul_legendreK_nhdsLT_one
            have h2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[<] 1) (𝓝 1) := by
              have ht : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 1) (𝓝 ((1 : ℝ) ^ 2)) :=
                tendsto_id.pow 2
              norm_num at ht
              exact ht.mono_left nhdsWithin_le_nhds
            have hdiv := h1.div h2 one_ne_zero
            rw [div_one] at hdiv
            exact hdiv
          refine ge_of_tendsto hlim_q ?_
          filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht
          have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1, ht.1], ht.2⟩
          have hsr := hasSum_legendreEc_sub_sq_mul_legendreK_div_sq hr.1.ne'
            (by nlinarith [hr.1, hr.2] : r ^ 2 < 1)
          have hst := hasSum_legendreEc_sub_sq_mul_legendreK_div_sq ht01.1.ne'
            (by nlinarith [ht01.1, ht01.2] : t ^ 2 < 1)
          rw [← hsr.tsum_eq, ← hst.tsum_eq]
          refine hsr.summable.tsum_le_tsum (fun n ↦ ?_) hst.summable
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have ha := seqA_pos n
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hr.1.le ht.1.le (2 * n)) (by positivity)
        have habs_num : |funf1 r - (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2| ≤
            4 * ((1 - r ^ 2) * legendreK r + (1 - r ^ 2) * Real.artanh r + √(1 - r ^ 2)) := by
          rw [abs_le]
          constructor
          · have hf1_ge : r - (1 - r ^ 2) * Real.artanh r ≤ funf1 r := by
              rw [funf1_def, le_div_iff₀ (pow_pos hr.1 3)]
              have hr3_le : r ^ 3 ≤ 1 := by nlinarith [hr.1, hr.2]
              nlinarith [sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)]
            have h1mr_le : 1 - r ≤ √(1 - r ^ 2) := by
              refine (sq_le_sq₀ (sub_nonneg.mpr hr.2.le) (Real.sqrt_nonneg _)).mp ?_
              rw [Real.sq_sqrt h1r.le]
              nlinarith [hr.1, hr.2]
            have hk_nn : 0 ≤ (1 - r ^ 2) * legendreK r :=
              mul_nonneg h1r.le (legendreK_pos (by nlinarith [hr.1, hr.2])).le
            have ha_nn : 0 ≤ (1 - r ^ 2) * Real.artanh r :=
              mul_nonneg h1r.le (Real.artanh_pos hr).le
            linarith
          · have hq_ge : 1 - 4 * ((1 - r ^ 2) * legendreK r) ≤
                (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2 := by
              rw [le_div_iff₀ (pow_pos hr.1 2)]
              have hk_nn : 0 ≤ (1 - r ^ 2) * legendreK r :=
                mul_nonneg h1r.le (legendreK_pos (by nlinarith [hr.1, hr.2])).le
              have h4r2 : 1 ≤ 4 * r ^ 2 := by nlinarith [hr2.1]
              nlinarith [h4r2, hr.1, hr.2, he_ge, hk_nn]
            have ha_nn : 0 ≤ (1 - r ^ 2) * Real.artanh r :=
              mul_nonneg h1r.le (Real.artanh_pos hr).le
            have hsq_nn : 0 ≤ √(1 - r ^ 2) := Real.sqrt_nonneg _
            linarith
        have habs_quot :
            |1 - ((legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) / funf1 r| ≤
              8 * ((1 - r ^ 2) * legendreK r + (1 - r ^ 2) * Real.artanh r + √(1 - r ^ 2)) := by
          have hf1_pos' : 0 < funf1 r := funf1_pos hr
          have h1 : 1 - ((legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) / funf1 r =
              (funf1 r - (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) / funf1 r := by
            field_simp [hf1_pos'.ne']
          rw [h1, abs_div, abs_of_pos hf1_pos', div_le_iff₀ hf1_pos']
          have hmul := mul_le_mul_of_nonneg_right habs_num (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have hnn : 0 ≤ (1 - r ^ 2) * legendreK r + (1 - r ^ 2) * Real.artanh r + √(1 - r ^ 2) :=
            add_nonneg (add_nonneg
              (mul_nonneg h1r.le (legendreK_pos (by nlinarith [hr.1, hr.2])).le)
              (mul_nonneg h1r.le (Real.artanh_pos hr).le)) (Real.sqrt_nonneg _)
          nlinarith [hf1_gt]
        have hart_le : Real.artanh r ≤ Real.log (4 / √(1 - r ^ 2)) := by
          rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩]
          have h1mr : 0 < 1 - r := by linarith [hr.2]
          have h1pr : 0 < 1 + r := by linarith [hr.1]
          have hle_sq : (1 + r) / (1 - r) ≤ (4 / √(1 - r ^ 2)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt h1r.le, div_le_div_iff₀ h1mr h1r]
            nlinarith [hr.1, hr.2]
          have hlog_le := Real.log_le_log (div_pos h1pr h1mr) hle_sq
          rw [Real.log_pow] at hlog_le
          push_cast at hlog_le
          linarith
        have hlog_nn : 0 ≤ Real.log (4 / √(1 - r ^ 2)) :=
          Real.log_nonneg (by rw [le_div_iff₀ hsq_pos]; linarith)
        have hart_div_le : Real.artanh r / r ≤ 2 * Real.log (4 / √(1 - r ^ 2)) := by
          rw [div_le_iff₀ hr.1]
          nlinarith [hr2.1, hart_le, hlog_nn]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Real.artanh_pos hr).le hr.1.le)]
        calc
          (Real.artanh r / r) *
              |1 - ((legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) / funf1 r|
            ≤ (2 * Real.log (4 / √(1 - r ^ 2))) *
                (8 * ((1 - r ^ 2) * legendreK r + (1 - r ^ 2) * Real.artanh r + √(1 - r ^ 2))) :=
              mul_le_mul hart_div_le habs_quot (abs_nonneg _) (by positivity)
          _ = 16 * ((1 - r ^ 2) * legendreK r * Real.log (4 / √(1 - r ^ 2)) +
                (1 - r ^ 2) * Real.artanh r * Real.log (4 / √(1 - r ^ 2)) +
                √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2))) := by ring
    have hcomb := (hpartA.add hpartB).const_mul (2 / Real.pi)
    have hrhs : (2 / Real.pi) * (Real.log 2 + 0) = Real.log 4 / Real.pi := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]; push_cast; ring
    rw [hrhs] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hmem] with r hr
    have hf1_ne : funf1 r ≠ 0 := (funf1_pos hr).ne'
    field_simp [Real.pi_ne_zero, hr.1.ne', hf1_ne]; ring
  have hcomp := hlim_r.comp hsqrt
  refine hcomp.congr' ?_
  filter_upwards [hmem] with x hx
  have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
  have hf0_sq : funF0 (√x ^ 2) = 2 / Real.pi * legendreK √x := by
    rw [legendreK_eq_pi_div_two_mul_funF0 (by nlinarith [hrx.1, hrx.2])]
    field_simp [Real.pi_ne_zero]
  have hf1_ne : funf1 √x ≠ 0 := (funf1_pos hrx).ne'
  have hsub_ne : legendreEc √x - (1 - √x ^ 2) * legendreK √x ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hrx)).ne'
  calc
    ((fun r ↦ 2 / Real.pi * (legendreK r - Real.artanh r / r *
        ((legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) / funf1 r)) ∘
      fun t ↦ √t) x
      = 2 / Real.pi * (legendreK √x - Real.artanh √x / √x *
          ((legendreEc √x - (1 - √x ^ 2) * legendreK √x) / √x ^ 2) / funf1 √x) := rfl
    _ = funF0 (√x ^ 2) - 3 * funF1 (√x ^ 2) / (4 * funf16 (√x ^ 2)) := by
          rw [hf0_sq, funF1_sq_eq_artanh_div ⟨by linarith [hrx.1], hrx.2⟩ hrx.1.ne',
            funf16_def, funG1_sq_eq hrx, funG0_sq_eq hrx]
          field_simp [Real.pi_ne_zero, hrx.1.ne', hf1_ne, hsub_ne]
    _ = funF0 x - 3 * funF1 x / (4 * funf16 x) := by rw [Real.sq_sqrt hx.1.le]
    _ = funf17 x := (funf17_eq hx).symm

theorem image_funf17_Ioo : funf17 '' Ioo 0 1 = Set.Ioo (1 / 4) (Real.log 4 / Real.pi) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funf17 ?_
    tendsto_funf17_nhdsGT_zero tendsto_funf17_nhdsLT_one
  intro x hx
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hf0 : ContinuousAt funF0 x := (hasDerivAt_funF0 hx1).continuousAt
  have hf1 : ContinuousAt funF1 x := (hasDerivAt_funF1 hx1).continuousAt
  have hg0 : ContinuousAt funG0 x := by
    have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
    exact (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc
      (by simpa using hx1)).continuousAt
  have hg1 : ContinuousAt funG1 x := by
    have hc : ∀ n : ℕ, (5 / 2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
    exact (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) 1 hc
      (by simpa using hx1)).continuousAt
  have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
  have hg0_ne : funG0 x ≠ 0 := by
    have hpos : 0 < funG0 (√x ^ 2) := by
      rw [funG0_sq_eq hrx]
      exact mul_pos (div_pos (by norm_num) (mul_pos Real.pi_pos (pow_pos hrx.1 2)))
        (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hrx))
    have hsq : √x ^ 2 = x := Real.sq_sqrt hx.1.le
    rw [hsq] at hpos
    exact hpos.ne'
  have hf16_ne : 4 * funf16 x ≠ 0 := by
    have hm : funf16 x ∈ funf16 '' Ioo 0 1 := ⟨x, hx, rfl⟩
    rw [image_funf16_Ioo] at hm
    linarith [hm.1]
  have hcont : ContinuousAt (fun t : ℝ ↦ funF0 t - 3 * funF1 t / (4 * funf16 t)) x :=
    hf0.sub ((continuousAt_const.mul hf1).div
      (continuousAt_const.mul (hg1.div hg0 hg0_ne)) hf16_ne)
  refine hcont.continuousWithinAt.congr ?_ (funf17_eq hx)
  intro y hy
  exact funf17_eq hy

/-! ### Lemma 2.1(10) Completion: Absolute Monotonicity and Ranges of $f_{13}$ and $f_{14}$ -/

/-- Lemma 2.1(10): $f_{13}$ is strictly absolutely monotone on $(0, 1)$. -/
theorem iteratedDeriv_funf13_pos {k : ℕ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv k funf13 r := by
  let c : ℕ → ℝ := fun n ↦
    8 * (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) /
      ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 7))
  refine iteratedDeriv_pos_of_hasSum_even (f := funf13) (c := c) (B := 1) ?_ ?_ ?_ k hr
  · intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [c]; positivity
  · intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [c]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  · intro x hx hx0
    have hpos : |x| ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hx0, abs_lt.mpr ⟨hx.1, hx.2⟩⟩
    have hsum := hasSum_funf13 hpos
    have heven : funf13 |x| = funf13 x := by
      rcases le_or_gt 0 x with hnonneg | hneg
      · rw [abs_of_nonneg hnonneg]
      · rw [abs_of_neg hneg]
        simp only [funf13_def]
        have h1px : 1 + x ≠ 0 := by linarith [hx.1]
        have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
        have hneg_art : Real.artanh (-x) = -Real.artanh x := by
          rw [Real.artanh_eq_half_log ⟨by linarith [hx.2], by linarith [hx.1]⟩,
            Real.artanh_eq_half_log ⟨by linarith [hx.1], by linarith [hx.2]⟩]
          have hinv : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
            field_simp [h1px, h1mx]; ring
          rw [hinv, Real.log_inv]; ring
        rw [hneg_art]
        ring
    rw [heven] at hsum
    refine hsum.congr_fun fun n : ℕ ↦ ?_
    dsimp only [c]
    rw [pow_mul, pow_mul, sq_abs]

/-- Lemma 2.1(10): $f_{14}$ is strictly absolutely monotone on $(0, 1)$. -/
theorem iteratedDeriv_funf14_pos {k : ℕ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv k funf14 r := by
  let c : ℕ → ℝ := fun n ↦
    2 * (4 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 13) /
      ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5))
  refine iteratedDeriv_pos_of_hasSum_even (f := funf14) (c := c) (B := 3) ?_ ?_ ?_ k hr
  · intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [c]; positivity
  · intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [c]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  · intro x hx hx0
    have hpos : |x| ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hx0, abs_lt.mpr ⟨hx.1, hx.2⟩⟩
    have hsum := hasSum_funf14 hpos
    have heven : funf14 |x| = funf14 x := by
      rcases le_or_gt 0 x with hnonneg | hneg
      · rw [abs_of_nonneg hnonneg]
      · rw [abs_of_neg hneg]
        simp only [funf14_def]
        have h1px : 1 + x ≠ 0 := by linarith [hx.1]
        have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
        have hneg_art : Real.artanh (-x) = -Real.artanh x := by
          rw [Real.artanh_eq_half_log ⟨by linarith [hx.2], by linarith [hx.1]⟩,
            Real.artanh_eq_half_log ⟨by linarith [hx.1], by linarith [hx.2]⟩]
          have hinv : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
            field_simp [h1px, h1mx]; ring
          rw [hinv, Real.log_inv]; ring
        rw [hneg_art]
        ring
    rw [heven] at hsum
    refine hsum.congr_fun fun n : ℕ ↦ ?_
    dsimp only [c]
    rw [pow_mul, pow_mul, sq_abs]

end Papers.arxiv_2103_04072
