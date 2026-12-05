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

public import Papers.arxiv_2103_04072.PreliminariesB

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Section 2 Preliminaries (Part C): Ranges of $f_{13}, f_{14}$ and Lemmas 2.3–2.4

This module completes Lemma 2.1(10) by determining the ranges of $f_{13}$ and $f_{14}$ on
$(0, 1)$, and formalizes Lemma 2.3 (Maclaurin expansion, strict absolute monotonicity, and range
of $f_{18}$) and Lemma 2.4 (monotonicity and limits of the coefficient sequences $c_n$,
$\tilde{c}_n$, and $d_n$) of Qiu, Bao, Ma, and Jiang (`arXiv:2103.04072`).

## Main declarations

* `Papers.«arxiv-2103.04072».strictMonoOn_funf13`, `image_funf13_Ioo`,
  `strictMonoOn_funf14`, `image_funf14_Ioo`: ranges of $f_{13}$ and $f_{14}$ in Lemma 2.1(10).
* `Papers.«arxiv-2103.04072».seqB_eq`, `seqB_pos`, `hasSum_funf18`,
  `iteratedDeriv_funf18_pos`, `strictMonoOn_funf18`, `image_funf18_Ioo`: Lemma 2.3.
* `Papers.«arxiv-2103.04072».strictAnti_seqC`, `tendsto_seqC_atTop`,
  `strictAnti_seqCTilde`, `tendsto_seqCTilde_atTop`, `seqCTilde_lt_one_div_180`,
  `strictMono_seqD`, `tendsto_seqD_atTop`: Lemma 2.4(1)–(3).

## Source correspondence

* `main.tex` (`arXiv:2103.04072`):
  - Lemma `\ref{Lem1}`(10), lines 291–296 and 381–390;
  - Lemma `\ref{Lem3}` (`\label{f18}`, `\label{bn}`), lines 420–453;
  - Lemma `\ref{Lem4}`(1)–(3), lines 457–517.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Finset Set TauCeti.Real
open scoped Nat Topology

/-! ### Helper Limits for `Real.artanh` and `seqA` -/

private lemma tendsto_artanh_nhdsLT_one : Tendsto Real.artanh (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
    have ht : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝 1) (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add tendsto_id
    norm_num at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      norm_num at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with r hr
      exact sub_pos.mpr hr.2
  have hdiv : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
    simpa [div_eq_mul_inv] using hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hden
  have hlog : Tendsto (fun r : ℝ ↦ 1 / 2 * Real.log ((1 + r) / (1 - r))) (𝓝[<] 1) atTop :=
    (Real.tendsto_log_atTop.comp hdiv).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  refine hlog.congr' ?_
  filter_upwards [hmem] with r hr
  exact (Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩).symm

private lemma seqA_le_one (n : ℕ) : seqA n ≤ 1 := by
  induction n with
  | zero => rw [seqA_zero]
  | succ n ih =>
    rw [seqA_succ]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hfrac : ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    calc
      ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * seqA n
        ≤ 1 * 1 := mul_le_mul hfrac ih (seqA_pos n).le zero_le_one
      _ = 1 := one_mul 1

/-! ### Lemma 2.1(10) Ranges of $f_{13}$ and $f_{14}$ -/

/-- Lemma 2.1(10): $f_{13}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf13 : StrictMonoOn funf13 (Ioo 0 1) := by
  intro r hr s hs hrs
  have hsr := hasSum_funf13 hr
  have hss := hasSum_funf13 hs
  rw [← hsr.tsum_eq, ← hss.tsum_eq]
  refine hsr.summable.tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_ hss.summable
  · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.1.le hrs.le (2 * n)) (by positivity)
  · have hpow : r ^ 2 < s ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
    simp only [Nat.cast_one, mul_one]
    exact mul_lt_mul_of_pos_left hpow (by positivity)

theorem tendsto_funf13_nhdsGT_zero : Tendsto funf13 (𝓝[>] 0) (𝓝 (8 / 105)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hup : Tendsto (fun r : ℝ ↦ r ^ 2 / (1 - r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ r ^ 2 / (1 - r ^ 2)) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2))) :=
      (tendsto_id.pow 2).div (tendsto_const_nhds.sub (tendsto_id.pow 2)) (by norm_num)
    norm_num at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun r : ℝ ↦ funf13 r - 8 / 105) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hmem] with r hr
      have hsum := hasSum_funf13 hr
      have h0le : 8 / 105 ≤ funf13 r := by
        rw [← hsum.tsum_eq]
        have hterm := hsum.summable.le_tsum 0 (fun n _ ↦ by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          exact mul_nonneg (by positivity) (pow_nonneg hr.1.le (2 * n)))
        norm_num at hterm
        linarith
      linarith
    · filter_upwards [hmem] with r hr
      have hsum := hasSum_funf13 hr
      have hshift := (hasSum_nat_add_iff' 1).mpr hsum
      rw [Finset.sum_range_one] at hshift
      norm_num at hshift
      have hgeom : HasSum (fun n : ℕ ↦ r ^ 2 * (r ^ 2) ^ n) (r ^ 2 / (1 - r ^ 2)) := by
        have hg := (hasSum_geometric_of_lt_one (sq_nonneg r)
          (by nlinarith [hr.1, hr.2] : r ^ 2 < 1)).mul_left (r ^ 2)
        have hrhs : r ^ 2 * (1 - r ^ 2)⁻¹ = r ^ 2 / (1 - r ^ 2) := div_eq_mul_inv _ _
        rwa [hrhs] at hg
      rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
      refine hshift.summable.tsum_le_tsum (fun n ↦ ?_) hgeom.summable
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hcle : 8 * (((n + 1 : ℕ) : ℝ) + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 1) /
          ((2 * ((n + 1 : ℕ) : ℝ) + 3) * (2 * ((n + 1 : ℕ) : ℝ) + 5) *
            (2 * ((n + 1 : ℕ) : ℝ) + 7)) ≤ 1 := by
        push_cast
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (n : ℝ)]
      have hpow : r ^ (2 * (n + 1)) = r ^ 2 * (r ^ 2) ^ n := by
        rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_mul]
      rw [hpow]
      have hr2_pos : 0 < r ^ 2 * (r ^ 2) ^ n :=
        mul_pos (pow_pos hr.1 2) (pow_pos (pow_pos hr.1 2) n)
      push_cast at hcle ⊢
      rw [mul_assoc (8 : ℝ)] at hcle
      exact mul_le_of_le_one_left hr2_pos.le hcle
  simpa [sub_add_cancel] using hdiff.add_const (8 / 105 : ℝ)

theorem tendsto_funf13_nhdsLT_one : Tendsto funf13 (𝓝[<] 1) atTop := by
  have hlow : Tendsto (fun r : ℝ ↦ 4 * Real.artanh r - 15) (𝓝[<] 1) atTop :=
    tendsto_atTop_add_const_right _ (-15)
      (tendsto_artanh_nhdsLT_one.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    tendsto_atTop.mp hlow 0] with r hr2 hnonneg
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr2.1], hr2.2⟩
  have hpoly : 4 ≤ 15 - 12 * r ^ 2 + r ^ 4 := by
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hsq : 0 ≤ (1 - r ^ 2) * (11 - r ^ 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hart_ge : Real.artanh r ≤ Real.artanh r / r := by
    rw [le_div_iff₀ hr.1]
    nlinarith [Real.artanh_pos hr, hr.2]
  have hnum_ge : 4 * Real.artanh r - 15 ≤
      (15 - 12 * r ^ 2 + r ^ 4) * (Real.artanh r / r) - 15 + 7 * r ^ 2 := by
    nlinarith [Real.artanh_pos hr, hr.1]
  rw [funf13_def, le_div_iff₀ (pow_pos hr.1 6)]
  have hr6_le : r ^ 6 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  calc
    (4 * Real.artanh r - 15) * r ^ 6
      ≤ (4 * Real.artanh r - 15) * 1 := mul_le_mul_of_nonneg_left hr6_le hnonneg
    _ = 4 * Real.artanh r - 15 := mul_one _
    _ ≤ (15 - 12 * r ^ 2 + r ^ 4) * (Real.artanh r / r) - 15 + 7 * r ^ 2 := hnum_ge

/-- Lemma 2.1(10): $f_{13}$ maps $(0, 1)$ onto $(8/105, \infty)$. -/
theorem image_funf13_Ioo : funf13 '' Ioo 0 1 = Set.Ioi (8 / 105) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one strictMonoOn_funf13 ?_
    tendsto_funf13_nhdsGT_zero tendsto_funf13_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hd : ContinuousAt funf13 r := by
    have hnum : ContinuousAt (fun t : ℝ ↦
        (15 - 12 * t ^ 2 + t ^ 4) * (Real.artanh t / t) - 15 + 7 * t ^ 2) r :=
      ((((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).add
        (continuousAt_id.pow 4)).mul
        ((Real.hasDerivAt_artanh hr').continuousAt.div continuousAt_id hr.1.ne')).sub
        continuousAt_const).add (continuousAt_const.mul (continuousAt_id.pow 2))
    exact hnum.div (continuousAt_id.pow 6) (pow_ne_zero 6 hr.1.ne')
  exact hd.continuousWithinAt

/-- Lemma 2.1(10): $f_{14}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf14 : StrictMonoOn funf14 (Ioo 0 1) := by
  intro r hr s hs hrs
  have hsr := hasSum_funf14 hr
  have hss := hasSum_funf14 hs
  rw [← hsr.tsum_eq, ← hss.tsum_eq]
  refine hsr.summable.tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_ hss.summable
  · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.1.le hrs.le (2 * n)) (by positivity)
  · have hpow : r ^ 2 < s ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
    simp only [Nat.cast_one, mul_one]
    exact mul_lt_mul_of_pos_left hpow (by positivity)

theorem tendsto_funf14_nhdsGT_zero : Tendsto funf14 (𝓝[>] 0) (𝓝 (26 / 15)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hup : Tendsto (fun r : ℝ ↦ 3 * (r ^ 2 / (1 - r ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ r ^ 2 / (1 - r ^ 2)) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2))) :=
      (tendsto_id.pow 2).div (tendsto_const_nhds.sub (tendsto_id.pow 2)) (by norm_num)
    norm_num at ht
    simpa using (ht.mono_left nhdsWithin_le_nhds).const_mul (3 : ℝ)
  have hdiff : Tendsto (fun r : ℝ ↦ funf14 r - 26 / 15) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hmem] with r hr
      have hsum := hasSum_funf14 hr
      have h0le : 26 / 15 ≤ funf14 r := by
        rw [← hsum.tsum_eq]
        have hterm := hsum.summable.le_tsum 0 (fun n _ ↦ by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          exact mul_nonneg (by positivity) (pow_nonneg hr.1.le (2 * n)))
        norm_num at hterm
        linarith
      linarith
    · filter_upwards [hmem] with r hr
      have hsum := hasSum_funf14 hr
      have hshift := (hasSum_nat_add_iff' 1).mpr hsum
      rw [Finset.sum_range_one] at hshift
      norm_num at hshift
      have hgeom : HasSum (fun n : ℕ ↦ 3 * (r ^ 2 * (r ^ 2) ^ n))
          (3 * (r ^ 2 / (1 - r ^ 2))) := by
        have hg := (hasSum_geometric_of_lt_one (sq_nonneg r)
          (by nlinarith [hr.1, hr.2] : r ^ 2 < 1)).mul_left (r ^ 2)
        have hrhs : r ^ 2 * (1 - r ^ 2)⁻¹ = r ^ 2 / (1 - r ^ 2) := div_eq_mul_inv _ _
        rw [hrhs] at hg
        exact hg.mul_left 3
      rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
      refine hshift.summable.tsum_le_tsum (fun n ↦ ?_) hgeom.summable
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hcle : 2 * (4 * ((n + 1 : ℕ) : ℝ) ^ 2 + 20 * ((n + 1 : ℕ) : ℝ) + 13) /
          ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 3) *
            (2 * ((n + 1 : ℕ) : ℝ) + 5)) ≤ 3 := by
        push_cast
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (n : ℝ)]
      have hpow : r ^ (2 * (n + 1)) = r ^ 2 * (r ^ 2) ^ n := by
        rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_mul]
      rw [hpow]
      have hr2_pos : 0 < r ^ 2 * (r ^ 2) ^ n :=
        mul_pos (pow_pos hr.1 2) (pow_pos (pow_pos hr.1 2) n)
      push_cast at hcle ⊢
      exact mul_le_mul_of_nonneg_right hcle hr2_pos.le
  simpa [sub_add_cancel] using hdiff.add_const (26 / 15 : ℝ)

theorem tendsto_funf14_nhdsLT_one : Tendsto funf14 (𝓝[<] 1) atTop := by
  have hlow : Tendsto (fun r : ℝ ↦ 6 / 25 * Real.artanh r) (𝓝[<] 1) atTop :=
    tendsto_artanh_nhdsLT_one.const_mul_atTop (by norm_num : (0 : ℝ) < 6 / 25)
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (9 / 10 : ℝ) < 1)] with r hr9
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr9.1], hr9.2⟩
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hpoly : 6 / 25 ≤ r ^ 4 + 4 * r ^ 2 - 3 := by
    nlinarith [hr9.1, sq_nonneg (r ^ 2)]
  have hart_ge : Real.artanh r ≤ Real.artanh r / r := by
    rw [le_div_iff₀ hr.1]
    nlinarith [Real.artanh_pos hr, hr.2]
  have hnum_ge : 6 / 25 * Real.artanh r ≤
      3 * (1 - r ^ 2) - (3 - 4 * r ^ 2 - r ^ 4) * (Real.artanh r / r) := by
    have h1 : 6 / 25 * Real.artanh r ≤ (r ^ 4 + 4 * r ^ 2 - 3) * (Real.artanh r / r) := by
      nlinarith [Real.artanh_pos hr, hart_ge]
    linarith
  rw [funf14_def, le_div_iff₀ (pow_pos hr.1 4)]
  have hr4_le : r ^ 4 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  calc
    (6 / 25 * Real.artanh r) * r ^ 4
      ≤ (6 / 25 * Real.artanh r) * 1 :=
        mul_le_mul_of_nonneg_left hr4_le (mul_nonneg (by norm_num) (Real.artanh_pos hr).le)
    _ = 6 / 25 * Real.artanh r := mul_one _
    _ ≤ 3 * (1 - r ^ 2) - (3 - 4 * r ^ 2 - r ^ 4) * (Real.artanh r / r) := hnum_ge

/-- Lemma 2.1(10): $f_{14}$ maps $(0, 1)$ onto $(26/15, \infty)$. -/
theorem image_funf14_Ioo : funf14 '' Ioo 0 1 = Set.Ioi (26 / 15) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one strictMonoOn_funf14 ?_
    tendsto_funf14_nhdsGT_zero tendsto_funf14_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hd : ContinuousAt funf14 r := by
    have hnum : ContinuousAt (fun t : ℝ ↦
        3 * (1 - t ^ 2) - (3 - 4 * t ^ 2 - t ^ 4) * (Real.artanh t / t)) r :=
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))).sub
        (((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).sub
          (continuousAt_id.pow 4)).mul
          ((Real.hasDerivAt_artanh hr').continuousAt.div continuousAt_id hr.1.ne'))
    exact hnum.div (continuousAt_id.pow 4) (pow_ne_zero 4 hr.1.ne')
  exact hd.continuousWithinAt

/-! ### Lemma 2.3: Maclaurin Series, Absolute Monotonicity, and Range of $f_{18}$ -/

/-- Closed-form factorization \eqref{bn} for $b_n$:
$$b_n = \frac{(n+2)(n+1)(26n^2 + 116n + 123)}{16(n+3)(n+4)(2n+3)^2} a_{n+2}.$$ -/
theorem seqB_eq (n : ℕ) :
    seqB n =
      (((n : ℝ) + 2) * ((n : ℝ) + 1) * (26 * (n : ℝ) ^ 2 + 116 * (n : ℝ) + 123)) /
        (16 * ((n : ℝ) + 3) * ((n : ℝ) + 4) * (2 * (n : ℝ) + 3) ^ 2) * seqA (n + 2) := by
  rw [seqB_def]
  have ha3 : seqA (n + 3) = ((2 * ((n + 2 : ℕ) : ℝ) + 1) / (2 * (((n + 2 : ℕ) : ℝ) + 1))) ^ 2 *
      seqA (n + 2) := seqA_succ (n + 2)
  have ha4 : seqA (n + 4) = ((2 * ((n + 3 : ℕ) : ℝ) + 1) / (2 * (((n + 3 : ℕ) : ℝ) + 1))) ^ 2 *
      seqA (n + 3) := seqA_succ (n + 3)
  have ha2 : seqA (n + 2) = ((2 * ((n + 1 : ℕ) : ℝ) + 1) / (2 * (((n + 1 : ℕ) : ℝ) + 1))) ^ 2 *
      seqA (n + 1) := seqA_succ (n + 1)
  rw [ha4, ha3]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha1_pos : 0 < seqA (n + 1) := seqA_pos (n + 1)
  have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h2n5 : 2 * (n : ℝ) + 5 ≠ 0 := by positivity
  have h2n7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
  rw [ha2]
  push_cast
  field_simp [ha1_pos.ne', h2n3, h2n5, h2n7, hn2, hn3, hn4]; ring

/-- Lemma 2.3: $b_n > 0$ for all $n \in \mathbb{N}_0$. -/
theorem seqB_pos (n : ℕ) : 0 < seqB n := by
  rw [seqB_eq]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha := seqA_pos (n + 2)
  positivity

lemma seqB_zero : seqB 0 = 41 / 2048 := by
  rw [seqB_eq, seqA_two]
  norm_num

/-- Lemma 2.3, equation \eqref{f18}: Maclaurin series of $f_{18}(r)$ on
$(-1, 1) \setminus \{0\}$. -/
theorem hasSum_funf18 {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) :
    HasSum (fun n : ℕ ↦ (Real.pi / 2 * seqB n) * r ^ (2 * n)) (funf18 r) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hK := (hasSum_two_div_pi_mul_legendreK hr2).mul_left (Real.pi / 2)
  have hE := (hasSum_two_div_pi_mul_legendreEc hr2).mul_left (Real.pi / 2)
  have hK_val : Real.pi / 2 * (2 / Real.pi * legendreK r) = legendreK r := by
    field_simp [Real.pi_ne_zero]
  have hE_val : Real.pi / 2 * (2 / Real.pi * legendreEc r) = legendreEc r := by
    field_simp [Real.pi_ne_zero]
  rw [hK_val] at hK
  rw [hE_val] at hE
  have hK4 := (hasSum_nat_add_iff' 4).mpr hK
  have hE4 := (hasSum_nat_add_iff' 4).mpr hE
  have hK3 := (hasSum_nat_add_iff' 3).mpr hK
  have hK2 := (hasSum_nat_add_iff' 2).mpr hK
  have hK1 := (hasSum_nat_add_iff' 1).mpr hK
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, seqA_zero, seqA_one, seqA_two, seqA_three] at hK4 hE4 hK3 hK2 hK1
  have hsK4 : 0 + Real.pi / 2 * (1 * r ^ (2 * 0)) + Real.pi / 2 * (1 / 4 * r ^ (2 * 1)) +
      Real.pi / 2 * (9 / 64 * r ^ (2 * 2)) + Real.pi / 2 * (25 / 256 * r ^ (2 * 3)) =
      Real.pi / 2 + Real.pi * r ^ 2 / 8 + 9 * Real.pi * r ^ 4 / 128 +
        25 * Real.pi * r ^ 6 / 512 := by ring
  have hsK3 : 0 + Real.pi / 2 * (1 * r ^ (2 * 0)) + Real.pi / 2 * (1 / 4 * r ^ (2 * 1)) +
      Real.pi / 2 * (9 / 64 * r ^ (2 * 2)) =
      Real.pi / 2 + Real.pi * r ^ 2 / 8 + 9 * Real.pi * r ^ 4 / 128 := by ring
  have hsK2 : 0 + Real.pi / 2 * (1 * r ^ (2 * 0)) + Real.pi / 2 * (1 / 4 * r ^ (2 * 1)) =
      Real.pi / 2 + Real.pi * r ^ 2 / 8 := by ring
  have hsK1 : 0 + Real.pi / 2 * (1 * r ^ (2 * 0)) = Real.pi / 2 := by ring
  have hsE4 : 0 + Real.pi / 2 * (-1 / (2 * (0 : ℝ) - 1) * r ^ (2 * 0)) +
      Real.pi / 2 * (-(1 / 4) / (2 * (1 : ℝ) - 1) * r ^ (2 * 1)) +
      Real.pi / 2 * (-(9 / 64) / (2 * (2 : ℝ) - 1) * r ^ (2 * 2)) +
      Real.pi / 2 * (-(25 / 256) / (2 * (3 : ℝ) - 1) * r ^ (2 * 3)) =
      Real.pi / 2 - Real.pi * r ^ 2 / 8 - 3 * Real.pi * r ^ 4 / 128 -
        5 * Real.pi * r ^ 6 / 512 := by ring
  rw [hsK4] at hK4
  rw [hsK3] at hK3
  rw [hsK2] at hK2
  rw [hsK1] at hK1
  rw [hsE4] at hE4
  have hcomb := (((hK4.sub (hK3.mul_left (r ^ 2 / 2))).sub (hK2.mul_left (r ^ 4 / 16))).sub
    (hK1.mul_left (r ^ 6 / 32))).sub hE4
  have halg : ∀ K E P : ℝ,
      ((K - (P / 2 + P * r ^ 2 / 8 + 9 * P * r ^ 4 / 128 + 25 * P * r ^ 6 / 512)) -
        (r ^ 2 / 2) * (K - (P / 2 + P * r ^ 2 / 8 + 9 * P * r ^ 4 / 128)) -
        (r ^ 4 / 16) * (K - (P / 2 + P * r ^ 2 / 8)) -
        (r ^ 6 / 32) * (K - P / 2) -
        (E - (P / 2 - P * r ^ 2 / 8 - 3 * P * r ^ 4 / 128 - 5 * P * r ^ 6 / 512))) =
      r ^ 8 * (((1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32) * K - E) / r ^ 8) := by
    intro K E P
    field_simp [hr0]; ring
  have hrhs_eq :
      ((legendreK r - (Real.pi / 2 + Real.pi * r ^ 2 / 8 +
          9 * Real.pi * r ^ 4 / 128 + 25 * Real.pi * r ^ 6 / 512)) -
        (r ^ 2 / 2) * (legendreK r - (Real.pi / 2 + Real.pi * r ^ 2 / 8 +
          9 * Real.pi * r ^ 4 / 128)) -
        (r ^ 4 / 16) * (legendreK r - (Real.pi / 2 + Real.pi * r ^ 2 / 8)) -
        (r ^ 6 / 32) * (legendreK r - Real.pi / 2) -
        (legendreEc r - (Real.pi / 2 - Real.pi * r ^ 2 / 8 -
          3 * Real.pi * r ^ 4 / 128 - 5 * Real.pi * r ^ 6 / 512))) =
      r ^ 8 * funf18 r := by
    rw [funf18_def]
    exact halg (legendreK r) (legendreEc r) Real.pi
  rw [hrhs_eq] at hcomb
  have hdiv := hcomb.div_const (r ^ 8)
  have hterm : ∀ n : ℕ, (Real.pi / 2 * seqB n) * r ^ (2 * n) =
      ((Real.pi / 2 * (seqA (n + 4) * r ^ (2 * (n + 4))) -
        r ^ 2 / 2 * (Real.pi / 2 * (seqA (n + 3) * r ^ (2 * (n + 3)))) -
        r ^ 4 / 16 * (Real.pi / 2 * (seqA (n + 2) * r ^ (2 * (n + 2)))) -
        r ^ 6 / 32 * (Real.pi / 2 * (seqA (n + 1) * r ^ (2 * (n + 1)))) -
        Real.pi / 2 * (-seqA (n + 4) / (2 * ((n + 4 : ℕ) : ℝ) - 1) * r ^ (2 * (n + 4))))) /
        r ^ 8 := by
    intro n
    have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr0
    have h2n7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
    rw [show 2 * ((n + 4 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 7 by push_cast; ring,
      show 2 * (n + 4) = 8 + 2 * n by omega,
      show 2 * (n + 3) = 6 + 2 * n by omega,
      show 2 * (n + 2) = 4 + 2 * n by omega,
      show 2 * (n + 1) = 2 + 2 * n by omega,
      pow_add, pow_add, pow_add, pow_add, seqB_def]
    field_simp [hr8_ne, h2n7]; ring
  have hr8_ne : r ^ 8 ≠ 0 := pow_ne_zero 8 hr0
  have heq_r8 : r ^ 8 * funf18 r / r ^ 8 = funf18 r := by field_simp [hr8_ne]
  rw [heq_r8] at hdiv
  exact hdiv.congr_fun fun n : ℕ ↦ hterm n

/-- Lemma 2.3: $f_{18}$ is strictly absolutely monotone on $(0, 1)$. -/
theorem iteratedDeriv_funf18_pos {k : ℕ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv k funf18 r := by
  let c : ℕ → ℝ := fun n ↦ Real.pi / 2 * seqB n
  refine iteratedDeriv_pos_of_hasSum_even (f := funf18) (c := c) (B := Real.pi / 2) ?_ ?_ ?_ k hr
  · intro n
    dsimp only [c]
    exact mul_pos Real.pi_div_two_pos (seqB_pos n)
  · intro n
    dsimp only [c]
    have hb_le : seqB n ≤ 1 := by
      rw [seqB_eq]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hfrac :
          (((n : ℝ) + 2) * ((n : ℝ) + 1) * (26 * (n : ℝ) ^ 2 + 116 * (n : ℝ) + 123)) /
            (16 * ((n : ℝ) + 3) * ((n : ℝ) + 4) * (2 * (n : ℝ) + 3) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) ^ 2)]
      calc
        (((n : ℝ) + 2) * ((n : ℝ) + 1) * (26 * (n : ℝ) ^ 2 + 116 * (n : ℝ) + 123)) /
            (16 * ((n : ℝ) + 3) * ((n : ℝ) + 4) * (2 * (n : ℝ) + 3) ^ 2) * seqA (n + 2)
          ≤ 1 * 1 := mul_le_mul hfrac (seqA_le_one (n + 2)) (seqA_pos (n + 2)).le zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_right Real.pi_div_two_pos.le hb_le
  · intro x hx hx0
    exact hasSum_funf18 hx hx0

/-- Lemma 2.3: $f_{18}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf18 : StrictMonoOn funf18 (Ioo 0 1) := by
  intro r hr s hs hrs
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hsr := hasSum_funf18 hr' hr.1.ne'
  have hss := hasSum_funf18 hs' hs.1.ne'
  rw [← hsr.tsum_eq, ← hss.tsum_eq]
  refine hsr.summable.tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_ hss.summable
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.1.le hrs.le (2 * n))
      (mul_nonneg Real.pi_div_two_pos.le (seqB_pos n).le)
  · have hpow : r ^ 2 < s ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
    simp only [mul_one]
    exact mul_lt_mul_of_pos_left hpow (mul_pos Real.pi_div_two_pos (seqB_pos 1))

theorem tendsto_funf18_nhdsGT_zero : Tendsto funf18 (𝓝[>] 0) (𝓝 (41 * Real.pi / 4096)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hup : Tendsto (fun r : ℝ ↦ (Real.pi / 2) * (r ^ 2 / (1 - r ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ r ^ 2 / (1 - r ^ 2)) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2))) :=
      (tendsto_id.pow 2).div (tendsto_const_nhds.sub (tendsto_id.pow 2)) (by norm_num)
    norm_num at ht
    simpa using (ht.mono_left nhdsWithin_le_nhds).const_mul (Real.pi / 2)
  have hdiff : Tendsto (fun r : ℝ ↦ funf18 r - 41 * Real.pi / 4096) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hmem] with r hr
      have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
      have hsum := hasSum_funf18 hr' hr.1.ne'
      have h0le : 41 * Real.pi / 4096 ≤ funf18 r := by
        rw [← hsum.tsum_eq]
        have hterm := hsum.summable.le_tsum 0 (fun n _ ↦
          mul_nonneg (mul_nonneg Real.pi_div_two_pos.le (seqB_pos n).le)
            (pow_nonneg hr.1.le (2 * n)))
        simp only [mul_zero, pow_zero, mul_one, seqB_zero] at hterm
        linarith
      linarith
    · filter_upwards [hmem] with r hr
      have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
      have hsum := hasSum_funf18 hr' hr.1.ne'
      have hshift := (hasSum_nat_add_iff' 1).mpr hsum
      rw [Finset.sum_range_one] at hshift
      simp only [mul_zero, pow_zero, mul_one, seqB_zero] at hshift
      have hval0 : Real.pi / 2 * (41 / 2048) = 41 * Real.pi / 4096 := by ring
      rw [hval0] at hshift
      have hgeom : HasSum (fun n : ℕ ↦ (Real.pi / 2) * (r ^ 2 * (r ^ 2) ^ n))
          ((Real.pi / 2) * (r ^ 2 / (1 - r ^ 2))) := by
        have hg := (hasSum_geometric_of_lt_one (sq_nonneg r)
          (by nlinarith [hr.1, hr.2] : r ^ 2 < 1)).mul_left (r ^ 2)
        have hrhs : r ^ 2 * (1 - r ^ 2)⁻¹ = r ^ 2 / (1 - r ^ 2) := div_eq_mul_inv _ _
        rw [hrhs] at hg
        exact hg.mul_left (Real.pi / 2)
      rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
      refine hshift.summable.tsum_le_tsum (fun n ↦ ?_) hgeom.summable
      have hb_le : seqB (n + 1) ≤ 1 := by
        rw [seqB_eq]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hfrac :
            ((((n + 1 : ℕ) : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1) *
              (26 * ((n + 1 : ℕ) : ℝ) ^ 2 + 116 * ((n + 1 : ℕ) : ℝ) + 123)) /
              (16 * (((n + 1 : ℕ) : ℝ) + 3) * (((n + 1 : ℕ) : ℝ) + 4) *
                (2 * ((n + 1 : ℕ) : ℝ) + 3) ^ 2) ≤ 1 := by
          push_cast
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) ^ 2)]
        calc
          ((((n + 1 : ℕ) : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1) *
              (26 * ((n + 1 : ℕ) : ℝ) ^ 2 + 116 * ((n + 1 : ℕ) : ℝ) + 123)) /
              (16 * (((n + 1 : ℕ) : ℝ) + 3) * (((n + 1 : ℕ) : ℝ) + 4) *
                (2 * ((n + 1 : ℕ) : ℝ) + 3) ^ 2) * seqA (n + 1 + 2)
            ≤ 1 * 1 := mul_le_mul hfrac (seqA_le_one (n + 1 + 2))
                (seqA_pos (n + 1 + 2)).le zero_le_one
          _ = 1 := one_mul 1
      have hpow : r ^ (2 * (n + 1)) = r ^ 2 * (r ^ 2) ^ n := by
        rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_mul]
      rw [hpow]
      calc
        Real.pi / 2 * seqB (n + 1) * (r ^ 2 * (r ^ 2) ^ n)
          = (Real.pi / 2 * (r ^ 2 * (r ^ 2) ^ n)) * seqB (n + 1) := by ring
        _ ≤ (Real.pi / 2 * (r ^ 2 * (r ^ 2) ^ n)) * 1 :=
            mul_le_mul_of_nonneg_left hb_le (by positivity)
        _ = Real.pi / 2 * (r ^ 2 * (r ^ 2) ^ n) := mul_one _
  simpa using hdiff.add_const (41 * Real.pi / 4096 : ℝ)

theorem tendsto_funf18_nhdsLT_one : Tendsto funf18 (𝓝[<] 1) atTop := by
  have hlow : Tendsto (fun r : ℝ ↦ 13 / 32 * legendreK r - Real.pi / 2) (𝓝[<] 1) atTop :=
    tendsto_atTop_add_const_right _ (-(Real.pi / 2))
      (tendsto_legendreK_nhdsLT_one.const_mul_atTop (by norm_num : (0 : ℝ) < 13 / 32))
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    tendsto_atTop.mp hlow 0] with r hr2 hnonneg
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr2.1], hr2.2⟩
  have hpoly : 13 / 32 ≤ 1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32 := by
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hr4_le : r ^ 4 ≤ 1 := by nlinarith [sq_nonneg r]
    have hr6_le : r ^ 6 ≤ 1 := by nlinarith [sq_nonneg (r ^ 2)]
    linarith
  have hk_pos : 0 < legendreK r := legendreK_pos (by nlinarith [hr.1, hr.2])
  have he_le : legendreEc r ≤ Real.pi / 2 := legendreEc_le_pi_div_two r
  have hnum_ge : 13 / 32 * legendreK r - Real.pi / 2 ≤
      (1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32) * legendreK r - legendreEc r := by
    nlinarith
  rw [funf18_def, le_div_iff₀ (pow_pos hr.1 8)]
  have hr8_le : r ^ 8 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  calc
    (13 / 32 * legendreK r - Real.pi / 2) * r ^ 8
      ≤ (13 / 32 * legendreK r - Real.pi / 2) * 1 := mul_le_mul_of_nonneg_left hr8_le hnonneg
    _ = 13 / 32 * legendreK r - Real.pi / 2 := mul_one _
    _ ≤ (1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32) * legendreK r - legendreEc r := hnum_ge

/-- Lemma 2.3: $f_{18}$ maps $(0, 1)$ onto $(41\pi/4096, \infty)$. -/
theorem image_funf18_Ioo : funf18 '' Ioo 0 1 = Set.Ioi (41 * Real.pi / 4096) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one strictMonoOn_funf18 ?_
    tendsto_funf18_nhdsGT_zero tendsto_funf18_nhdsLT_one
  intro r hr
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hd : ContinuousAt funf18 r := by
    have hnum : ContinuousAt (fun t : ℝ ↦
        (1 - t ^ 2 / 2 - t ^ 4 / 16 - t ^ 6 / 32) * legendreK t - legendreEc t) r :=
      ((((continuousAt_const.sub ((continuousAt_id.pow 2).div_const 2)).sub
        ((continuousAt_id.pow 4).div_const 16)).sub
        ((continuousAt_id.pow 6).div_const 32)).mul
        (hasDerivAt_legendreK hr2).continuousAt).sub
        (hasDerivAt_legendreEc hr2).continuousAt
    exact hnum.div (continuousAt_id.pow 8) (pow_ne_zero 8 hr.1.ne')
  exact hd.continuousWithinAt

/-! ### Lemma 2.4: Monotonicity and Limits of $c_n$, $\tilde{c}_n$, and $d_n$ -/

/-- Lemma 2.4(1): $c_0 = 3/4$. -/
theorem seqC_zero : seqC 0 = 3 / 4 := by
  rw [seqC_def, zero_add, seqA_one]
  norm_num

/-- Lemma 2.4(1): the sequence $\{c_n\}_{n \ge 0}$ is strictly decreasing. -/
theorem strictAnti_seqC : StrictAnti seqC := by
  refine strictAnti_nat_of_succ_lt fun n : ℕ ↦ ?_
  rw [seqC_def, seqC_def, seqA_succ]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha := seqA_pos (n + 1)
  have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h2n4 : 2 * ((n : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  have hstep :
      (2 * ((n : ℝ) + 1) + 3) * (((2 * ((n : ℝ) + 1) + 1) / (2 * ((n : ℝ) + 1 + 1))) ^ 2 *
        seqA (n + 1)) =
      (4 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 15) / (4 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 16) *
        ((2 * (n : ℝ) + 3) * seqA (n + 1)) := by
    field_simp [h2n3, h2n4]; ring
  rw [hstep]
  have hfrac :
      (4 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 15) / (4 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 16) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  exact mul_lt_of_lt_one_left (mul_pos (by positivity) ha) hfrac

private lemma strictAnti_odd_mul_seqA :
    StrictAnti (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * seqA n) := by
  refine strictAnti_nat_of_succ_lt fun n : ℕ ↦ ?_
  rw [seqA_succ]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha := seqA_pos n
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n2 : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  have hstep :
      (2 * ((n : ℝ) + 1) + 1) * (((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * seqA n) =
      (4 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 3) / (4 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 4) *
        ((2 * (n : ℝ) + 1) * seqA n) := by
    field_simp [h2n1, h2n2]; ring
  rw [hstep]
  have hfrac : (4 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 3) / (4 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 4) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  exact mul_lt_of_lt_one_left (mul_pos (by positivity) ha) hfrac

private lemma tendsto_neg_log_one_sub_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ -Real.log (1 - x)) (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have h1mx : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      norm_num at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with x hx
      exact sub_pos.mpr hx.2
  have hinv : Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp h1mx
  have hlog := Real.tendsto_log_atTop.comp hinv
  refine hlog.congr' ?_
  filter_upwards [hmem] with x hx
  exact Real.log_inv (1 - x)

private lemma tendsto_legendreK_div_neg_log :
    Tendsto (fun x : ℝ ↦ (2 / Real.pi * legendreK √x) / (-Real.log (1 - x)))
      (𝓝[<] 1) (𝓝 (1 / Real.pi)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hlog_atTop := tendsto_neg_log_one_sub_nhdsLT_one
  have hsqrt : Tendsto (fun x : ℝ ↦ √x) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun x : ℝ ↦ √x) (𝓝 1) (𝓝 √1) := Real.continuous_sqrt.continuousAt.tendsto
      rw [Real.sqrt_one] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with x hx
      rw [Set.mem_Iio, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hx.1.le hx.2
  have hsub_x : Tendsto (fun x : ℝ ↦ legendreK √x - Real.log (4 / √(1 - x)))
      (𝓝[<] 1) (𝓝 0) := by
    refine (tendsto_legendreK_sub_log_nhdsLT_one.comp hsqrt).congr' ?_
    filter_upwards [hmem] with x hx
    simp only [Function.comp_apply, Real.sq_sqrt hx.1.le]
  have hq1 : Tendsto (fun x : ℝ ↦
      (legendreK √x - Real.log (4 / √(1 - x))) / (-Real.log (1 - x)))
      (𝓝[<] 1) (𝓝 0) :=
    hsub_x.div_atTop hlog_atTop
  have hq2 : Tendsto (fun x : ℝ ↦ Real.log (4 / √(1 - x)) / (-Real.log (1 - x)))
      (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have hlog4 : Tendsto (fun x : ℝ ↦ Real.log 4 / (-Real.log (1 - x))) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have hadd := hlog4.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [hmem] with x hx
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    have hsq_pos : 0 < √(1 - x) := Real.sqrt_pos.mpr h1mx
    have hlog_pos : 0 < -Real.log (1 - x) := by
      rw [neg_pos]; exact Real.log_neg h1mx (by linarith [hx.1])
    have hlog1mx_ne : Real.log (1 - x) ≠ 0 := neg_ne_zero.mp hlog_pos.ne'
    rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hsq_pos.ne', Real.log_sqrt h1mx.le]
    field_simp [hlog1mx_ne]; ring
  have hsum_q := (hq1.add hq2).const_mul (2 / Real.pi)
  have hrhs : (2 / Real.pi) * (0 + 1 / 2) = 1 / Real.pi := by ring
  rw [hrhs] at hsum_q
  refine hsum_q.congr' ?_
  filter_upwards [hmem] with x hx
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  have hlog_pos : 0 < -Real.log (1 - x) := by
    rw [neg_pos]; exact Real.log_neg h1mx (by linarith [hx.1])
  field_simp [Real.pi_ne_zero, hlog_pos.ne']; ring

private lemma summable_odd_harmonic_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) * x ^ n) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (pow_nonneg hx0 n)) (fun n ↦ ?_)
    (hasSum_geometric_of_lt_one hx0 hx1).summable
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : 1 / (2 * (n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  exact mul_le_of_le_one_left (pow_nonneg hx0 n) h1

private lemma tendsto_odd_harmonic_div_neg_log :
    Tendsto (fun x : ℝ ↦
        (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) * x ^ n) / (-Real.log (1 - x)))
      (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hlog_atTop := tendsto_neg_log_one_sub_nhdsLT_one
  have hlow_odd : Tendsto (fun x : ℝ ↦ 1 / 2 - (1 / 2) / (-Real.log (1 - x)))
      (𝓝[<] 1) (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop hlog_atTop)
  have hup_odd : Tendsto (fun x : ℝ ↦ 1 / 2 + 1 / (-Real.log (1 - x)))
      (𝓝[<] 1) (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_odd hup_odd ?_ ?_
  · filter_upwards [hmem] with x hx
    have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx0 : 0 ≤ x := hx.1.le
    have hlog_s := Real.hasSum_pow_div_log_of_abs_lt_one hx1
    have hshift_log := (hasSum_nat_add_iff' 1).mpr hlog_s
    rw [Finset.sum_range_one] at hshift_log
    norm_num at hshift_log
    have hodd_s := summable_odd_harmonic_pow hx0 hx.2
    have hsub_s := hodd_s.hasSum.sub (hshift_log.mul_left (1 / 2))
    have hge0 : 0 ≤ (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) * x ^ n) -
        1 / 2 * (-Real.log (1 - x) - x) := by
      refine hsub_s.nonneg fun n ↦ ?_
      have hidx : n + 1 + 1 = n + 2 := by omega
      rw [hidx]
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : 1 / 2 * (1 / ((n : ℝ) + 2)) ≤ 1 / (2 * (n : ℝ) + 1) := by
        rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hpow : 1 / 2 * (x ^ (n + 2) / ((n : ℝ) + 2)) ≤
          (1 / 2 * (1 / ((n : ℝ) + 2))) * x ^ n := by
        rw [pow_add]
        calc
          1 / 2 * (x ^ n * x ^ 2 / ((n : ℝ) + 2))
            = (1 / 2 * (1 / ((n : ℝ) + 2))) * x ^ n * x ^ 2 := by ring
          _ ≤ (1 / 2 * (1 / ((n : ℝ) + 2))) * x ^ n * 1 :=
              mul_le_mul_of_nonneg_left hx2 (by positivity)
          _ = (1 / 2 * (1 / ((n : ℝ) + 2))) * x ^ n := mul_one _
      have hterm : (1 / 2 * (1 / ((n : ℝ) + 2))) * x ^ n ≤ 1 / (2 * (n : ℝ) + 1) * x ^ n :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hx0 n)
      linarith
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    have hlog_pos : 0 < -Real.log (1 - x) := by
      rw [neg_pos]; exact Real.log_neg h1mx (by linarith [hx.1])
    have hlog1mx_ne : Real.log (1 - x) ≠ 0 := neg_ne_zero.mp hlog_pos.ne'
    have hlhs_eq : 1 / 2 - (1 / 2) / (-Real.log (1 - x)) =
        (1 / 2 * (-Real.log (1 - x)) - 1 / 2) / (-Real.log (1 - x)) := by
      field_simp [hlog1mx_ne]; ring
    rw [hlhs_eq]
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  · filter_upwards [hmem] with x hx
    have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx0 : 0 ≤ x := hx.1.le
    have hlog_s := Real.hasSum_pow_div_log_of_abs_lt_one hx1
    have hodd_s := summable_odd_harmonic_pow hx0 hx.2
    have hodd_shift := (hasSum_nat_add_iff' 1).mpr hodd_s.hasSum
    rw [Finset.sum_range_one] at hodd_shift
    norm_num at hodd_shift
    have hdiff_s := (hlog_s.mul_left (1 / 2)).sub hodd_shift
    have hle0 : (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) * x ^ n) - 1 ≤ 1 / 2 * (-Real.log (1 - x)) := by
      have hnn : 0 ≤ 1 / 2 * (-Real.log (1 - x)) -
          ((∑' n : ℕ, (2 * (n : ℝ) + 1)⁻¹ * x ^ n) - 1) := by
        refine hdiff_s.nonneg fun n ↦ ?_
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h1 : (2 * ((n : ℝ) + 1) + 1)⁻¹ ≤ 1 / 2 * (1 / ((n : ℝ) + 1)) := by
          rw [← one_div, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hterm : (2 * ((n : ℝ) + 1) + 1)⁻¹ * x ^ (n + 1) ≤
            (1 / 2 * (1 / ((n : ℝ) + 1))) * x ^ (n + 1) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hx0 (n + 1))
        have hrhs_rew : 1 / 2 * (x ^ (n + 1) / ((n : ℝ) + 1)) =
            (1 / 2 * (1 / ((n : ℝ) + 1))) * x ^ (n + 1) := by ring
        linarith
      simp only [one_div] at hnn ⊢
      linarith
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    have hlog_pos : 0 < -Real.log (1 - x) := by
      rw [neg_pos]; exact Real.log_neg h1mx (by linarith [hx.1])
    have hlog1mx_ne : Real.log (1 - x) ≠ 0 := neg_ne_zero.mp hlog_pos.ne'
    have hrhs_eq : 1 / 2 + 1 / (-Real.log (1 - x)) =
        (1 / 2 * (-Real.log (1 - x)) + 1) / (-Real.log (1 - x)) := by
      field_simp [hlog1mx_ne]; ring
    rw [hrhs_eq]
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le

/-- Lemma 2.4(1): $\lim_{n \to \infty} c_n = 2/\pi$. -/
theorem tendsto_seqC_atTop : Tendsto seqC atTop (𝓝 (2 / Real.pi)) := by
  let u : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) * seqA n
  have hu_anti : StrictAnti u := strictAnti_odd_mul_seqA
  have hu_bdd : BddBelow (Set.range u) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; dsimp only [u]; exact mul_nonneg (by positivity) (seqA_pos n).le⟩
  have hu_lim : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti.antitone hu_bdd
  set L : ℝ := ⨅ n, u n
  have hL_nn : 0 ≤ L :=
    le_ciInf fun n ↦ by dsimp only [u]; exact mul_nonneg (by positivity) (seqA_pos n).le
  have hL_le_u : ∀ n : ℕ, L ≤ u n := fun n ↦ ciInf_le hu_bdd n
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hlog_atTop := tendsto_neg_log_one_sub_nhdsLT_one
  have hk_ratio := tendsto_legendreK_div_neg_log
  have hodd_ratio := tendsto_odd_harmonic_div_neg_log
  have hL_eq : L = 2 / Real.pi := by
    have hle_L : L * (1 / 2) ≤ 1 / Real.pi := by
      refine le_of_tendsto_of_tendsto (hodd_ratio.const_mul L) hk_ratio ?_
      filter_upwards [hmem] with x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hrx_sq : √x ^ 2 < 1 := by rw [Real.sq_sqrt hx0]; exact hx.2
      have hk_sum : HasSum (fun n : ℕ ↦ seqA n * x ^ n) (2 / Real.pi * legendreK √x) := by
        refine (hasSum_two_div_pi_mul_legendreK hrx_sq).congr_fun fun n : ℕ ↦ ?_
        rw [pow_mul, Real.sq_sqrt hx0]
      have hodd_s := summable_odd_harmonic_pow hx0 hx.2
      have htsum_le : L * (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) * x ^ n) ≤
          2 / Real.pi * legendreK √x := by
        rw [← (hodd_s.hasSum.mul_left L).tsum_eq, ← hk_sum.tsum_eq]
        refine (hodd_s.mul_left L).tsum_le_tsum (fun n ↦ ?_) hk_sum.summable
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hlu := hL_le_u n
        dsimp only [u] at hlu
        have ha_ge : L / (2 * (n : ℝ) + 1) ≤ seqA n := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        calc
          L * (1 / (2 * (n : ℝ) + 1) * x ^ n)
            = (L / (2 * (n : ℝ) + 1)) * x ^ n := by ring
          _ ≤ seqA n * x ^ n := mul_le_mul_of_nonneg_right ha_ge (pow_nonneg hx0 n)
      have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
      have hlog_pos : 0 < -Real.log (1 - x) := by
        rw [neg_pos]; exact Real.log_neg h1mx (by linarith [hx.1])
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right htsum_le hlog_pos.le
    have hge_L : 1 / Real.pi ≤ L * (1 / 2) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev : ∀ᶠ n in atTop, u n < L + ε := (tendsto_order.mp hu_lim).2 (L + ε) (by linarith)
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨N, hN⟩
      let C : ℝ := ∑ n ∈ range N, seqA n
      have hC_lim : Tendsto (fun x : ℝ ↦ C / (-Real.log (1 - x))) (𝓝[<] 1) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_atTop
      have hup_lim : Tendsto (fun x : ℝ ↦
          C / (-Real.log (1 - x)) + (L + ε) *
            ((∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) * x ^ n) / (-Real.log (1 - x))))
          (𝓝[<] 1) (𝓝 (0 + (L + ε) * (1 / 2))) :=
        hC_lim.add (hodd_ratio.const_mul (L + ε))
      rw [zero_add] at hup_lim
      have hle_eps : 1 / Real.pi ≤ (L + ε) * (1 / 2) := by
        refine le_of_tendsto_of_tendsto hk_ratio hup_lim ?_
        filter_upwards [hmem] with x hx
        have hx0 : 0 ≤ x := hx.1.le
        have hrx_sq : √x ^ 2 < 1 := by rw [Real.sq_sqrt hx0]; exact hx.2
        have hk_sum : HasSum (fun n : ℕ ↦ seqA n * x ^ n) (2 / Real.pi * legendreK √x) := by
          refine (hasSum_two_div_pi_mul_legendreK hrx_sq).congr_fun fun n : ℕ ↦ ?_
          rw [pow_mul, Real.sq_sqrt hx0]
        have hodd_s := summable_odd_harmonic_pow hx0 hx.2
        have hk_split := hk_sum.summable.sum_add_tsum_nat_add N
        have hodd_shift := (hasSum_nat_add_iff' N).mpr hodd_s.hasSum
        have hhead : ∑ n ∈ range N, seqA n * x ^ n ≤ C := by
          dsimp only [C]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          exact mul_le_of_le_one_right (seqA_pos n).le (pow_le_one₀ hx0 hx.2.le)
        have htail : ∑' n : ℕ, seqA (n + N) * x ^ (n + N) ≤
            (L + ε) * (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) * x ^ n) := by
          have h1 : ∑' n : ℕ, seqA (n + N) * x ^ (n + N) ≤
              (L + ε) * (∑' n : ℕ, 1 / (2 * ((n + N : ℕ) : ℝ) + 1) * x ^ (n + N)) := by
            rw [← hodd_shift.summable.tsum_mul_left]
            refine (hk_sum.summable.comp_injective (add_left_injective N)).tsum_le_tsum
              (fun n ↦ ?_) (hodd_shift.summable.mul_left (L + ε))
            have hun := hN (n + N) (Nat.le_add_left N n)
            dsimp only [u] at hun
            have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have ha_le : seqA (n + N) ≤ (L + ε) / (2 * ((n + N : ℕ) : ℝ) + 1) := by
              rw [le_div_iff₀ (by positivity)]
              linarith
            calc
              seqA (n + N) * x ^ (n + N)
                ≤ ((L + ε) / (2 * ((n + N : ℕ) : ℝ) + 1)) * x ^ (n + N) :=
                  mul_le_mul_of_nonneg_right ha_le (pow_nonneg hx0 (n + N))
              _ = (L + ε) * (1 / (2 * ((n + N : ℕ) : ℝ) + 1) * x ^ (n + N)) := by ring
          have h2 : ∑' n : ℕ, 1 / (2 * ((n + N : ℕ) : ℝ) + 1) * x ^ (n + N) ≤
              ∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) * x ^ n := by
            rw [hodd_shift.tsum_eq]
            have hprefix_nn : 0 ≤ ∑ i ∈ range N, 1 / (2 * (i : ℝ) + 1) * x ^ i :=
              Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) (pow_nonneg hx0 n)
            linarith [hodd_s.sum_add_tsum_nat_add N]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
        have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
        have hlog_pos : 0 < -Real.log (1 - x) := by
          rw [neg_pos]; exact Real.log_neg h1mx (by linarith [hx.1])
        rw [← hk_sum.tsum_eq, ← hk_split, ← mul_div_assoc, ← add_div]
        exact div_le_div_of_nonneg_right (add_le_add hhead htail) hlog_pos.le
      nlinarith
    have hL2 : L = 2 * (1 / Real.pi) := by linarith
    rw [hL2]; ring
  rw [hL_eq] at hu_lim
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr hu_lim
  refine hshift.congr fun n : ℕ ↦ ?_
  dsimp only [u]
  rw [seqC_def]
  push_cast
  ring

/-- Lemma 2.4(2): $\tilde{c}_0 = 217875 / 50475008$. -/
theorem seqCTilde_zero : seqCTilde 0 = 217875 / 50475008 := by
  rw [seqCTilde_def, zero_add, seqA_three]
  norm_num

/-- Lemma 2.4(2): the sequence $\{\tilde{c}_n\}_{n \ge 0}$ is strictly decreasing. -/
theorem strictAnti_seqCTilde : StrictAnti seqCTilde := by
  refine strictAnti_nat_of_succ_lt fun n : ℕ ↦ ?_
  rw [seqCTilde_def, seqCTilde_def, seqA_succ]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha := seqA_pos (n + 3)
  have hpos_den1 : 0 < ((n : ℝ) + 4) ^ 2 * (32276 * (n : ℝ) ^ 2 + 123808 * (n : ℝ) + 110907) := by
    positivity
  have hpos_den2 : 0 < (((n : ℝ) + 5) ^ 2 * (32276 * ((n : ℝ) + 1) ^ 2 +
      123808 * ((n : ℝ) + 1) + 110907)) := by
    positivity
  have h2n8 : 2 * ((n : ℝ) + 4) ≠ 0 := by positivity
  push_cast
  have hstep :
      ((22 * ((n : ℝ) + 1) + 83) * (2 * ((n : ℝ) + 1) + 9) * (2 * ((n : ℝ) + 1) + 7) *
        (2 * ((n : ℝ) + 1) + 5) * (2 * ((n : ℝ) + 1) + 3)) /
        ((((n : ℝ) + 1 + 4) ^ 2 * (32276 * ((n : ℝ) + 1) ^ 2 + 123808 * ((n : ℝ) + 1) + 110907))) *
        (((2 * ((n : ℝ) + 3) + 1) / (2 * ((n : ℝ) + 3 + 1))) ^ 2 * seqA (n + 3)) =
      ((2 * (n : ℝ) + 7) ^ 2 * (22 * (n : ℝ) + 105) * (2 * (n : ℝ) + 11) *
        (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5)) /
        (4 * ((n : ℝ) + 4) ^ 2 * ((n : ℝ) + 5) ^ 2 *
          (32276 * (n : ℝ) ^ 2 + 188360 * (n : ℝ) + 266991)) *
        seqA (n + 3) := by
    have hq1 : 32276 * ((n : ℝ) + 1) ^ 2 + 123808 * ((n : ℝ) + 1) + 110907 =
        32276 * (n : ℝ) ^ 2 + 188360 * (n : ℝ) + 266991 := by ring
    have hq_ne : 32276 * (n : ℝ) ^ 2 + 188360 * (n : ℝ) + 266991 ≠ 0 := by positivity
    have hn5 : (n : ℝ) + 5 ≠ 0 := by positivity
    rw [hq1]
    field_simp [h2n8, hq_ne, hn5]; ring
  rw [hstep]
  refine mul_lt_mul_of_pos_right ?_ ha
  rw [div_lt_div_iff₀ (by positivity) hpos_den1]
  have hdiff :
      ((22 * (n : ℝ) + 83) * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) *
        (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)) *
        (4 * ((n : ℝ) + 4) ^ 2 * ((n : ℝ) + 5) ^ 2 *
          (32276 * (n : ℝ) ^ 2 + 188360 * (n : ℝ) + 266991)) -
      ((2 * (n : ℝ) + 7) ^ 2 * (22 * (n : ℝ) + 105) * (2 * (n : ℝ) + 11) *
        (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5)) *
        (((n : ℝ) + 4) ^ 2 * (32276 * (n : ℝ) ^ 2 + 123808 * (n : ℝ) + 110907)) =
      ((n : ℝ) + 4) ^ 2 * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) *
        (3901488 * (n : ℝ) ^ 4 + 50666304 * (n : ℝ) ^ 3 + 240194568 * (n : ℝ) ^ 2 +
          493571184 * (n : ℝ) + 371294235) := by ring
  have hpos : 0 < ((n : ℝ) + 4) ^ 2 * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) *
      (3901488 * (n : ℝ) ^ 4 + 50666304 * (n : ℝ) ^ 3 + 240194568 * (n : ℝ) ^ 2 +
        493571184 * (n : ℝ) + 371294235) := by positivity
  linarith

/-- Corollary of Lemma 2.4(2): $\tilde{c}_n < 1/180$ for all $n \in \mathbb{N}_0$. -/
theorem seqCTilde_lt_one_div_180 (n : ℕ) : seqCTilde n < 1 / 180 := by
  have hle : seqCTilde n ≤ seqCTilde 0 := strictAnti_seqCTilde.antitone (Nat.zero_le n)
  rw [seqCTilde_zero] at hle
  linarith

/-- Lemma 2.4(2): $\lim_{n \to \infty} \tilde{c}_n = 88 / (8069\pi)$. -/
theorem tendsto_seqCTilde_atTop : Tendsto seqCTilde atTop (𝓝 (88 / (8069 * Real.pi))) := by
  let r : ℕ → ℝ := fun n ↦
    ((22 * (n : ℝ) + 83) * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)) /
      (((n : ℝ) + 4) ^ 2 * (32276 * (n : ℝ) ^ 2 + 123808 * (n : ℝ) + 110907))
  have hr_lim : Tendsto r atTop (𝓝 (44 / 8069)) := by
    have heq : r = fun n : ℕ ↦
        ((22 + 61 * ((n : ℝ) + 1)⁻¹) * (2 + 7 * ((n : ℝ) + 1)⁻¹) *
          (2 + 3 * ((n : ℝ) + 1)⁻¹) * (2 + 1 * ((n : ℝ) + 1)⁻¹)) /
        ((1 + 3 * ((n : ℝ) + 1)⁻¹) ^ 2 *
          (32276 + 59256 * ((n : ℝ) + 1)⁻¹ + 19375 * (((n : ℝ) + 1)⁻¹) ^ 2)) := by
      ext n
      dsimp only [r]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
      have hq : 32276 * (n : ℝ) ^ 2 + 123808 * (n : ℝ) + 110907 ≠ 0 := by positivity
      have hq' : 32276 + 59256 * ((n : ℝ) + 1)⁻¹ + 19375 * (((n : ℝ) + 1)⁻¹) ^ 2 ≠ 0 := by
        positivity
      field_simp [hn1, hn4, hq, hq']; ring
    rw [heq]
    have hinv1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hnum : Tendsto (fun n : ℕ ↦
        (22 + 61 * ((n : ℝ) + 1)⁻¹) * (2 + 7 * ((n : ℝ) + 1)⁻¹) *
          (2 + 3 * ((n : ℝ) + 1)⁻¹) * (2 + 1 * ((n : ℝ) + 1)⁻¹))
        atTop (𝓝 ((22 + 61 * 0) * (2 + 7 * 0) * (2 + 3 * 0) * (2 + 1 * 0))) :=
      (((tendsto_const_nhds.add (hinv1.const_mul 61)).mul
        (tendsto_const_nhds.add (hinv1.const_mul 7))).mul
        (tendsto_const_nhds.add (hinv1.const_mul 3))).mul
        (tendsto_const_nhds.add (hinv1.const_mul 1))
    have hden : Tendsto (fun n : ℕ ↦
        (1 + 3 * ((n : ℝ) + 1)⁻¹) ^ 2 *
          (32276 + 59256 * ((n : ℝ) + 1)⁻¹ + 19375 * (((n : ℝ) + 1)⁻¹) ^ 2))
        atTop (𝓝 ((1 + 3 * 0) ^ 2 * (32276 + 59256 * 0 + 19375 * 0 ^ 2))) :=
      ((tendsto_const_nhds.add (hinv1.const_mul 3)).pow 2).mul
        ((tendsto_const_nhds.add (hinv1.const_mul 59256)).add ((hinv1.pow 2).const_mul 19375))
    have hdiv := hnum.div hden (by norm_num)
    convert hdiv using 2
    norm_num
  have hc2 : Tendsto (fun n : ℕ ↦ seqC (n + 2)) atTop (𝓝 (2 / Real.pi)) :=
    (tendsto_add_atTop_iff_nat 2).mpr tendsto_seqC_atTop
  have hprod := hr_lim.mul hc2
  have hrhs : (44 / 8069 : ℝ) * (2 / Real.pi) = 88 / (8069 * Real.pi) := by ring
  rw [hrhs] at hprod
  refine hprod.congr fun n : ℕ ↦ ?_
  dsimp only [r]
  rw [seqCTilde_def, seqC_def]
  push_cast
  ring

/-- Lemma 2.4(3): $d_0 = 4355 / 84$. -/
theorem seqD_zero : seqD 0 = 4355 / 84 := by
  rw [seqD_def, seqA_three]
  norm_num

/-- Lemma 2.4(3): the sequence $\{d_n\}_{n \ge 0}$ is strictly increasing. -/
theorem strictMono_seqD : StrictMono seqD := by
  refine strictMono_nat_of_lt_succ fun n : ℕ ↦ ?_
  rw [sub_pos.symm, seqD_def, seqD_def, seqA_succ]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha := seqA_pos (n + 3)
  have hct := seqCTilde_lt_one_div_180 n
  rw [seqCTilde_def] at hct
  have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h2n5 : 2 * (n : ℝ) + 5 ≠ 0 := by positivity
  have h2n7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
  have h2n9 : 2 * (n : ℝ) + 9 ≠ 0 := by positivity
  have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
  have hq : 32276 * (n : ℝ) ^ 2 + 123808 * (n : ℝ) + 110907 ≠ 0 := by positivity
  push_cast
  have hdiff_id :
      (2 * ((n : ℝ) + 1) + 1) * ((10196 * ((n : ℝ) + 1) ^ 2 + 39096 * ((n : ℝ) + 1) + 34975) /
        ((2 * ((n : ℝ) + 1) + 7) * (2 * ((n : ℝ) + 1) + 5) * (2 * ((n : ℝ) + 1) + 3)) -
        2880 * (((2 * ((n : ℝ) + 3) + 1) / (2 * ((n : ℝ) + 3 + 1))) ^ 2 * seqA (n + 3))) -
      (2 * (n : ℝ) + 1) * ((10196 * (n : ℝ) ^ 2 + 39096 * (n : ℝ) + 34975) /
        ((2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)) - 2880 * seqA (n + 3)) =
      4 * ((32276 * (n : ℝ) ^ 2 + 123808 * (n : ℝ) + 110907) /
        ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)) -
        180 * (22 * (n : ℝ) + 83) / ((n : ℝ) + 4) ^ 2 * seqA (n + 3)) := by
    field_simp [h2n3, h2n5, h2n7, h2n9, hn4]; ring
  rw [hdiff_id]
  have hlt :
      180 * (22 * (n : ℝ) + 83) / ((n : ℝ) + 4) ^ 2 * seqA (n + 3) <
      (32276 * (n : ℝ) ^ 2 + 123808 * (n : ℝ) + 110907) /
        ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)) := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)] at hct
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- Lemma 2.4(3): $\lim_{n \to \infty} d_n = 2549 - 5760/\pi$. -/
theorem tendsto_seqD_atTop : Tendsto seqD atTop (𝓝 (2549 - 5760 / Real.pi)) := by
  have hinv1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hpart1 : Tendsto (fun n : ℕ ↦
      ((2 * (n : ℝ) + 1) * (10196 * (n : ℝ) ^ 2 + 39096 * (n : ℝ) + 34975)) /
        ((2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)))
      atTop (𝓝 2549) := by
    have heq : (fun n : ℕ ↦
        ((2 * (n : ℝ) + 1) * (10196 * (n : ℝ) ^ 2 + 39096 * (n : ℝ) + 34975)) /
          ((2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3))) =
        fun n : ℕ ↦
          ((2 - 1 * ((n : ℝ) + 1)⁻¹) *
            (10196 + 18704 * ((n : ℝ) + 1)⁻¹ + 6075 * (((n : ℝ) + 1)⁻¹) ^ 2)) /
          ((2 + 5 * ((n : ℝ) + 1)⁻¹) * (2 + 3 * ((n : ℝ) + 1)⁻¹) *
            (2 + 1 * ((n : ℝ) + 1)⁻¹)) := by
      ext n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
      have h2n5 : 2 * (n : ℝ) + 5 ≠ 0 := by positivity
      have h2n7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
      field_simp [hn1, h2n3, h2n5, h2n7]; ring
    rw [heq]
    have hnum : Tendsto (fun n : ℕ ↦
        (2 - 1 * ((n : ℝ) + 1)⁻¹) *
          (10196 + 18704 * ((n : ℝ) + 1)⁻¹ + 6075 * (((n : ℝ) + 1)⁻¹) ^ 2))
        atTop (𝓝 ((2 - 1 * 0) * (10196 + 18704 * 0 + 6075 * 0 ^ 2))) :=
      (tendsto_const_nhds.sub (hinv1.const_mul 1)).mul
        ((tendsto_const_nhds.add (hinv1.const_mul 18704)).add ((hinv1.pow 2).const_mul 6075))
    have hden : Tendsto (fun n : ℕ ↦
        (2 + 5 * ((n : ℝ) + 1)⁻¹) * (2 + 3 * ((n : ℝ) + 1)⁻¹) * (2 + 1 * ((n : ℝ) + 1)⁻¹))
        atTop (𝓝 ((2 + 5 * 0) * (2 + 3 * 0) * (2 + 1 * 0))) :=
      ((tendsto_const_nhds.add (hinv1.const_mul 5)).mul
        (tendsto_const_nhds.add (hinv1.const_mul 3))).mul
        (tendsto_const_nhds.add (hinv1.const_mul 1))
    have hdiv := hnum.div hden (by norm_num)
    convert hdiv using 2
    norm_num
  have hpart2 : Tendsto (fun n : ℕ ↦
      2880 * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 7)) * seqC (n + 2))
      atTop (𝓝 (5760 / Real.pi)) := by
    have hrat : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 7)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 7)) =
          fun n : ℕ ↦ (2 - 1 * ((n : ℝ) + 1)⁻¹) / (2 + 5 * ((n : ℝ) + 1)⁻¹) := by
        ext n
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have h2n7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
        field_simp [hn1, h2n7]; ring
      rw [heq]
      have hnum : Tendsto (fun n : ℕ ↦ 2 - 1 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (2 - 1 * 0)) :=
        tendsto_const_nhds.sub (hinv1.const_mul 1)
      have hden : Tendsto (fun n : ℕ ↦ 2 + 5 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (2 + 5 * 0)) :=
        tendsto_const_nhds.add (hinv1.const_mul 5)
      have hdiv := hnum.div hden (by norm_num)
      convert hdiv using 2
      norm_num
    have hc2 : Tendsto (fun n : ℕ ↦ seqC (n + 2)) atTop (𝓝 (2 / Real.pi)) :=
      (tendsto_add_atTop_iff_nat 2).mpr tendsto_seqC_atTop
    have hmul := (hrat.const_mul 2880).mul hc2
    have hrhs : 2880 * (1 : ℝ) * (2 / Real.pi) = 5760 / Real.pi := by ring
    rw [hrhs] at hmul
    exact hmul
  have hsub := hpart1.sub hpart2
  refine hsub.congr fun n : ℕ ↦ ?_
  rw [seqD_def, seqC_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2n7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
  push_cast
  field_simp [h2n7]; ring

end Papers.arxiv_2103_04072
