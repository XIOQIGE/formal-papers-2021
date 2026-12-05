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

import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Preliminaries A2: Lemma 2.1(7)–(10) and Lemma 2.2

This module proves parts (7)–(10) of Lemma 2.1 (`funf7`–`funf14`) and Lemma 2.2 (`funf15`–`funf17`)
of Qiu, Bao, Ma, and Jiang (`arXiv:2103.04072`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Finset Set TauCeti.Real
open scoped Topology Nat

/-! ### Helper Asymptotic Bounds Near `r = 1` -/

private lemma artanh_lt_two_fourthRoot {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.artanh r < 2 * √(√((1 + r) / (1 - r))) := by
  have h1mr : 0 < 1 - r := by linarith [hr.2]
  have h1pr : 0 < 1 + r := by linarith [hr.1]
  set v : ℝ := √(√((1 + r) / (1 - r)))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos h1pr h1mr))
  have hv4 : v ^ 4 = (1 + r) / (1 - r) := by
    have hv2 : v ^ 2 = √((1 + r) / (1 - r)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = (√((1 + r) / (1 - r))) ^ 2 := by rw [hv2]
      _ = (1 + r) / (1 - r) := Real.sq_sqrt (div_pos h1pr h1mr).le
  rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩, ← hv4, Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos hv_pos]

private lemma tendsto_one_sub_sq_mul_artanh_sq_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * Real.artanh r * Real.log (Real.artanh r / r))
      (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hsqrt1 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 1) (𝓝 √(1 - 1 ^ 2)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub (tendsto_id.pow 2))
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hprod0 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2) * √(√((1 + r) / (1 - r)))) (𝓝[<] 1) (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ ↦ √((1 + r) * √(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
      have hinner : Tendsto (fun r : ℝ ↦ (1 + r) * √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 ((1 + 1) * 0)) :=
        ((tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds).mul hsqrt1
      rw [mul_zero] at hinner
      have hcomp : Tendsto (fun r : ℝ ↦ √((1 + r) * √(1 - r ^ 2))) (𝓝[<] 1) (𝓝 √0) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hinner
      rwa [Real.sqrt_zero] at hcomp
    refine hlim.congr' ?_
    filter_upwards [hmem] with r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1mr : 0 < 1 - r := by linarith [hr.2]
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    have hsq_eq : (1 - r ^ 2) ^ 2 * ((1 + r) / (1 - r)) = ((1 + r) * √(1 - r ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1r.le]
      field_simp [h1mr.ne']; ring
    have hinner_eq : (1 - r ^ 2) * √((1 + r) / (1 - r)) = (1 + r) * √(1 - r ^ 2) := by
      refine (sq_eq_sq₀ (mul_nonneg h1r.le (Real.sqrt_nonneg _))
        (mul_nonneg h1pr.le (Real.sqrt_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt (div_pos h1pr h1mr).le]
      exact hsq_eq
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt h1r.le, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg h1pr.le (Real.sqrt_nonneg _))]
    exact hinner_eq.symm
  have hup : Tendsto (fun r : ℝ ↦ 8 * (√(1 - r ^ 2) * √(√((1 + r) / (1 - r)))) ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
    simpa using (hprod0.pow 2).const_mul (8 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hmem] with r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact mul_nonneg (mul_nonneg h1r.le (Real.artanh_pos hr).le) (log_artanh_div_pos hr).le
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr2
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr2.1], hr2.2⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hart := Real.artanh_pos hr
    have hlt := artanh_lt_two_fourthRoot hr
    have hlog_le : Real.log (Real.artanh r / r) ≤ Real.artanh r / r := by
      linarith [Real.log_le_sub_one_of_pos (div_pos hart hr.1)]
    have hprod_le : (1 - r ^ 2) * Real.artanh r * Real.log (Real.artanh r / r) ≤
        (1 - r ^ 2) * (Real.artanh r) ^ 2 / r := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg h1r.le hart.le)
      calc
        (1 - r ^ 2) * Real.artanh r * Real.log (Real.artanh r / r)
          ≤ (1 - r ^ 2) * Real.artanh r * (Real.artanh r / r) := h1
        _ = (1 - r ^ 2) * (Real.artanh r) ^ 2 / r := by ring
    have hsq_le : (Real.artanh r) ^ 2 ≤ (2 * √(√((1 + r) / (1 - r)))) ^ 2 :=
      pow_le_pow_left₀ hart.le hlt.le 2
    have h1r_eq : 1 - r ^ 2 = (√(1 - r ^ 2)) ^ 2 := (Real.sq_sqrt h1r.le).symm
    have hdiv_le : (1 - r ^ 2) * (Real.artanh r) ^ 2 / r ≤
        2 * ((1 - r ^ 2) * (Real.artanh r) ^ 2) := by
      rw [div_le_iff₀ hr.1]
      nlinarith [hr2.1, mul_nonneg h1r.le (sq_nonneg (Real.artanh r))]
    calc
      (1 - r ^ 2) * Real.artanh r * Real.log (Real.artanh r / r)
        ≤ (1 - r ^ 2) * (Real.artanh r) ^ 2 / r := hprod_le
      _ ≤ 2 * ((1 - r ^ 2) * (Real.artanh r) ^ 2) := hdiv_le
      _ ≤ 2 * ((1 - r ^ 2) * (2 * √(√((1 + r) / (1 - r)))) ^ 2) := by
          gcongr
      _ = 8 * (1 - r ^ 2) * (√(√((1 + r) / (1 - r)))) ^ 2 := by ring
      _ = 8 * (√(1 - r ^ 2) * √(√((1 + r) / (1 - r)))) ^ 2 := by
          rw [mul_pow, ← h1r_eq]; ring

/-! ### Lemma 2.1(7): Properties of $f_7$ -/

private lemma tendsto_artanh_div_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[>] 0) (𝓝 1) := by
  have h0 : HasSum (fun n : ℕ ↦ (0 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1)) 1 := by
    have h := hasSum_single 0 (f := fun n : ℕ ↦ (0 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1))
      (fun n hn ↦ by
        have h2 : 2 * n ≠ 0 := by omega
        rw [zero_pow h2, zero_div])
    simpa [Nat.cast_zero, mul_zero, pow_zero] using h
  have hcont : ContinuousAt (fun x : ℝ ↦
      ∑' n : ℕ, x ^ (2 * n) / (2 * (n : ℝ) + 1)) 0 := by
    have hu : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1)) := by
      have hs := (hasSum_artanh_div (r := 1 / 2) (by norm_num) (by norm_num)).summable
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hs
    refine (continuousOn_tsum (fun n : ℕ ↦ by fun_prop) hu fun n x hx ↦ ?_).continuousAt
      (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) (2 * n)) hden.le
  have ht0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0.tsum_eq] at ht0
  refine ht0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact (hasSum_artanh_div ⟨by linarith [hr.1], hr.2⟩ hr.1.ne').tsum_eq

/-- Lemma 2.1(7): $f_7(r) = \log(\mathrm{arth}\,r / r) / r^2$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf7 : StrictMonoOn funf7 (Ioo 0 1) := by
  let g4 : ℝ → ℝ := fun r ↦ Real.log (Real.artanh r / r)
  let g5 : ℝ → ℝ := fun r ↦ r ^ 2
  have hg4_der : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g4 ((r - (1 - r ^ 2) * Real.artanh r) / (r * (1 - r ^ 2) * Real.artanh r)) r := by
    intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have hq : HasDerivAt (fun t : ℝ ↦ Real.artanh t / t)
        ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * (1 - r ^ 2))) r := by
      have hd := (Real.hasDerivAt_artanh hr').div (hasDerivAt_id' r) hr.1.ne'
      refine hd.congr_deriv ?_
      field_simp [hr.1.ne', h1r]
    have hlog := hq.log (div_pos (Real.artanh_pos hr) hr.1).ne'
    refine hlog.congr_deriv ?_
    field_simp [hr.1.ne', h1r, (Real.artanh_pos hr).ne']
  have hg5_der : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g5 (2 * r) r := fun r _ ↦ by
    simpa [g5] using hasDerivAt_pow 2 r
  have hquot := strictMonoOn_div_of_tendsto_zero_left (f := g4) (g := g5)
    (fun r hr ↦ (hg4_der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hg5_der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by rw [(hg5_der r hr).deriv]; exact (mul_pos two_pos hr.1).ne')
    ?_ ?_ ?_
  · exact hquot
  · simpa [g4, Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_artanh_div_nhdsGT_zero
  · have ht : Tendsto g5 (𝓝 0) (𝓝 (g5 0)) := (continuousAt_id.pow 2).tendsto
    simpa [g5] using ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · intro r hr s hs hrs
    dsimp only
    rw [(hg4_der r hr).deriv, (hg5_der r hr).deriv, (hg4_der s hs).deriv, (hg5_der s hs).deriv]
    have hr1 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have hs1 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have heq_r : ((r - (1 - r ^ 2) * Real.artanh r) / (r * (1 - r ^ 2) * Real.artanh r)) /
        (2 * r) = funf2 r / 2 := by
      rw [funf2_def]; field_simp [hr.1.ne', hr1, (Real.artanh_pos hr).ne']
    have heq_s : ((s - (1 - s ^ 2) * Real.artanh s) / (s * (1 - s ^ 2) * Real.artanh s)) /
        (2 * s) = funf2 s / 2 := by
      rw [funf2_def]; field_simp [hs.1.ne', hs1, (Real.artanh_pos hs).ne']
    rw [heq_r, heq_s]
    exact div_lt_div_of_pos_right (strictMonoOn_funf2 hr hs hrs) zero_lt_two

theorem tendsto_funf7_nhdsGT_zero : Tendsto funf7 (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hu0 : Tendsto (fun r : ℝ ↦ Real.artanh r / r - 1) (𝓝[>] 0) (𝓝 0) := by
    have h0 : HasSum (fun n : ℕ ↦ (0 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1)) 1 := by
      have h := hasSum_single 0 (f := fun n : ℕ ↦ (0 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1))
        (fun n hn ↦ by
          have h2 : 2 * n ≠ 0 := by omega
          rw [zero_pow h2, zero_div])
      simpa [Nat.cast_zero, mul_zero, pow_zero] using h
    have hcont : ContinuousAt (fun x : ℝ ↦
        ∑' n : ℕ, x ^ (2 * n) / (2 * (n : ℝ) + 1)) 0 := by
      have hu : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1)) := by
        have hs := (hasSum_artanh_div (r := 1 / 2) (by norm_num) (by norm_num)).summable
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hs
      refine (continuousOn_tsum (fun n : ℕ ↦ by fun_prop) hu fun n x hx ↦ ?_).continuousAt
        (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) (2 * n)) hden.le
    have ht0 := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [h0.tsum_eq, sub_self] at ht0
    refine ht0.congr' ?_
    filter_upwards [hmem] with r hr
    rw [(hasSum_artanh_div ⟨by linarith [hr.1], hr.2⟩ hr.1.ne').tsum_eq]
  have hu2 : Tendsto (fun r : ℝ ↦ (Real.artanh r / r - 1) / r ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h0 : HasSum (fun n : ℕ ↦ (1 / (2 * (n : ℝ) + 3)) * (0 : ℝ) ^ (2 * n)) (1 / 3) := by
      have h := hasSum_single 0 (f := fun n : ℕ ↦ (1 / (2 * (n : ℝ) + 3)) * (0 : ℝ) ^ (2 * n))
        (fun n hn ↦ by
          have h2 : 2 * n ≠ 0 := by omega
          rw [zero_pow h2, mul_zero])
      simpa [Nat.cast_zero, mul_zero, pow_zero] using h
    have hcont : ContinuousAt (fun x : ℝ ↦
        ∑' n : ℕ, (1 / (2 * (n : ℝ) + 3)) * x ^ (2 * n)) 0 := by
      have hu : Summable (fun n : ℕ ↦ (1 / (2 * (n : ℝ) + 3)) * (1 / 2 : ℝ) ^ (2 * n)) := by
        have hgeom : Summable (fun n : ℕ ↦ ((1 / 4 : ℝ)) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
        rw [show (1 / 2 : ℝ) ^ (2 * n) = (1 / 4 : ℝ) ^ n by rw [pow_mul]; norm_num]
        exact mul_le_of_le_one_left (by positivity)
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      refine (continuousOn_tsum (fun n : ℕ ↦ by fun_prop) hu fun n x hx ↦ ?_).continuousAt
        (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) _) (by positivity)
    have ht0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [h0.tsum_eq] at ht0
    refine ht0.congr' ?_
    filter_upwards [hmem] with r hr
    have hs := (hasSum_nat_add_iff' 1).mpr
      (hasSum_artanh_div ⟨by linarith [hr.1], hr.2⟩ hr.1.ne')
    rw [Finset.sum_range_one] at hs
    simp only [Nat.cast_zero, mul_zero, pow_zero, zero_add, div_one] at hs
    have hdiv := hs.div_const (r ^ 2)
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
    rw [← hdiv.tsum_eq]
    refine tsum_congr fun n : ℕ ↦ ?_
    have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h2n3' : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    push_cast
    field_simp [hr.1.ne', hr2, h2n3, h2n3']; ring
  have hlow : Tendsto (fun r : ℝ ↦ ((Real.artanh r / r - 1) / r ^ 2) / (Real.artanh r / r))
      (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have hd := hu2.div (tendsto_const_nhds.add hu0) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, div_one] at hd
    refine hd.congr' ?_
    filter_upwards [hmem] with r _
    simp only [Pi.div_apply]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu2 ?_ ?_
  · filter_upwards [hmem] with r hr
    have hq : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
    rw [funf7_def, div_div, div_le_div_iff₀ (mul_pos (pow_pos hr.1 2) hq) (pow_pos hr.1 2)]
    have hlog := Real.one_sub_inv_le_log_of_pos hq
    have hstep : Real.artanh r / r - 1 ≤ Real.log (Real.artanh r / r) * (Real.artanh r / r) := by
      have hm := mul_le_mul_of_nonneg_right hlog hq.le
      calc
        Real.artanh r / r - 1 = (1 - (Real.artanh r / r)⁻¹) * (Real.artanh r / r) := by
          rw [sub_mul, one_mul, inv_mul_cancel₀ hq.ne']
        _ ≤ Real.log (Real.artanh r / r) * (Real.artanh r / r) := hm
    nlinarith [pow_pos hr.1 2]
  · filter_upwards [hmem] with r hr
    have hq : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
    rw [funf7_def]
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hq) (sq_nonneg r)

theorem tendsto_funf7_nhdsLT_one : Tendsto funf7 (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hart_top : Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[<] 1) atTop := by
    have h1' : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[<] 1) (𝓝 1) := by
      have ht : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝 1) (𝓝 (1 : ℝ)⁻¹) := tendsto_id.inv₀ one_ne_zero
      rw [inv_one] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hlog_top : Tendsto Real.artanh (𝓝[<] 1) atTop := by
      have hquot : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
        have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
          have ht : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝 1) (𝓝 (1 + 1)) :=
            tendsto_const_nhds.add tendsto_id
          simpa [one_add_one_eq_two] using ht.mono_left nhdsWithin_le_nhds
        have hden : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop := by
          refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
          · have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
              tendsto_const_nhds.sub tendsto_id
            simpa using ht.mono_left nhdsWithin_le_nhds
          · filter_upwards [hmem] with r hr
            exact sub_pos.mpr hr.2
        simpa [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_two hden
      have hlog' : Tendsto (fun r : ℝ ↦ 1 / 2 * Real.log ((1 + r) / (1 - r))) (𝓝[<] 1) atTop := by
        simpa using (Real.tendsto_log_atTop.comp hquot).const_mul_atTop
          (by norm_num : (0 : ℝ) < 1 / 2)
      refine hlog'.congr' ?_
      filter_upwards [hmem] with r hr
      exact (Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩).symm
    simpa [div_eq_mul_inv, mul_comm] using h1'.pos_mul_atTop zero_lt_one hlog_top
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (Real.artanh r / r)) (𝓝[<] 1) atTop :=
    Real.tendsto_log_atTop.comp hart_top
  have hinv : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have ht : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) (𝓝 1) (𝓝 ((1 : ℝ) ^ 2)⁻¹) :=
      (tendsto_id.pow 2).inv₀ (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
    norm_num at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hprod := hinv.pos_mul_atTop zero_lt_one hlog
  refine hprod.congr' ?_
  filter_upwards [hmem] with r _
  rw [funf7_def]; ring

theorem image_funf7_Ioo : funf7 '' Ioo 0 1 = Set.Ioi (1 / 3) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one strictMonoOn_funf7 ?_
    tendsto_funf7_nhdsGT_zero tendsto_funf7_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  exact (((Real.hasDerivAt_artanh hr').continuousAt.div continuousAt_id hr.1.ne').log
    (div_pos (Real.artanh_pos hr) hr.1).ne' |>.div (continuousAt_id.pow 2)
    (pow_ne_zero 2 hr.1.ne')).continuousWithinAt

/-! ### Lemma 2.1(8): Properties of $f_8$ and $f_9$ -/

/-- Lemma 2.1(8): $f_8(r) = \frac{(1-r^2)\mathrm{arth}\,r}{r - (1-r^2)\mathrm{arth}\,r}
\log(\mathrm{arth}\,r / r)$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_funf8 : StrictAntiOn funf8 (Ioo 0 1) := by
  let g4 : ℝ → ℝ := fun r ↦ Real.log (Real.artanh r / r)
  let g6 : ℝ → ℝ := fun r ↦ r / ((1 - r ^ 2) * Real.artanh r) - 1
  have hg4_der : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g4 ((r - (1 - r ^ 2) * Real.artanh r) / (r * (1 - r ^ 2) * Real.artanh r)) r := by
    intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have hq : HasDerivAt (fun t : ℝ ↦ Real.artanh t / t)
        ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * (1 - r ^ 2))) r := by
      have hd := (Real.hasDerivAt_artanh hr').div (hasDerivAt_id' r) hr.1.ne'
      refine hd.congr_deriv ?_
      field_simp [hr.1.ne', h1r]
    have hlog := hq.log (div_pos (Real.artanh_pos hr) hr.1).ne'
    refine hlog.congr_deriv ?_
    field_simp [hr.1.ne', h1r, (Real.artanh_pos hr).ne']
  have hg6_der : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g6 (((1 + r ^ 2) * Real.artanh r - r) / ((1 - r ^ 2) * Real.artanh r) ^ 2) r := by
    intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hden_ne : (1 - r ^ 2) * Real.artanh r ≠ 0 :=
      mul_ne_zero h1r.ne' (Real.artanh_pos hr).ne'
    have hd_den : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * Real.artanh t)
        (-2 * r * Real.artanh r + 1) r := by
      have hd := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul
        (Real.hasDerivAt_artanh hr')
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.pow_apply]
      field_simp [h1r.ne']; ring
    have hd := ((hasDerivAt_id' r).div hd_den hden_ne).sub (hasDerivAt_const r (1 : ℝ))
    refine hd.congr_deriv ?_
    field_simp [hden_ne]; ring
  have hquot := strictAntiOn_div_of_tendsto_zero_left (f := g4) (g := g6)
    (fun r hr ↦ (hg4_der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hg6_der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hg6_der r hr).deriv]
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      exact (div_pos (one_add_sq_mul_artanh_sub_pos hr)
        (pow_pos (mul_pos h1r (Real.artanh_pos hr)) 2)).ne')
    ?_ ?_ ?_
  · refine hquot.congr fun r hr ↦ ?_
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hden_ne : (1 - r ^ 2) * Real.artanh r ≠ 0 :=
      mul_ne_zero h1r.ne' (Real.artanh_pos hr).ne'
    have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
      (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
    dsimp only [g4, g6]
    rw [funf8_def]
    field_simp [hr.1.ne', (Real.artanh_pos hr).ne', hden_ne, hsub_ne]
  · simpa [g4, Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_artanh_div_nhdsGT_zero
  · have ht := (tendsto_one_sub_sq_mul_artanh_div_nhdsGT_zero.inv₀ one_ne_zero).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [inv_one, sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    dsimp only [g6]
    field_simp [hr.1.ne']
  · intro r hr s hs hrs
    dsimp only
    rw [(hg4_der r hr).deriv, (hg6_der r hr).deriv, (hg4_der s hs).deriv, (hg6_der s hs).deriv]
    have hr1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hs1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have heq_r : ((r - (1 - r ^ 2) * Real.artanh r) / (r * (1 - r ^ 2) * Real.artanh r)) /
        (((1 + r ^ 2) * Real.artanh r - r) / ((1 - r ^ 2) * Real.artanh r) ^ 2) =
          funf3 r * ((1 - r ^ 2) * Real.artanh r / r) := by
      rw [funf3_def]
      field_simp [hr.1.ne', hr1.ne', (Real.artanh_pos hr).ne',
        (one_add_sq_mul_artanh_sub_pos hr).ne']
    have heq_s : ((s - (1 - s ^ 2) * Real.artanh s) / (s * (1 - s ^ 2) * Real.artanh s)) /
        (((1 + s ^ 2) * Real.artanh s - s) / ((1 - s ^ 2) * Real.artanh s) ^ 2) =
          funf3 s * ((1 - s ^ 2) * Real.artanh s / s) := by
      rw [funf3_def]
      field_simp [hs.1.ne', hs1.ne', (Real.artanh_pos hs).ne',
        (one_add_sq_mul_artanh_sub_pos hs).ne']
    rw [heq_r, heq_s]
    have hf3_s_pos : 0 < funf3 s := by
      rw [funf3_def]
      exact div_pos (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hs))
        (one_add_sq_mul_artanh_sub_pos hs)
    have hq_s_pos : 0 < (1 - s ^ 2) * Real.artanh s / s :=
      div_pos (mul_pos hs1 (Real.artanh_pos hs)) hs.1
    exact mul_lt_mul'' (strictAntiOn_funf3 hr hs hrs)
      (strictAntiOn_one_sub_sq_mul_artanh_div hr hs hrs) hf3_s_pos.le hq_s_pos.le

theorem tendsto_funf8_nhdsGT_zero : Tendsto funf8 (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have h1 := tendsto_one_sub_sq_mul_artanh_div_nhdsGT_zero
  have h2 := tendsto_funf1_nhdsGT_zero
  have h3 := tendsto_funf7_nhdsGT_zero
  have hprod := (h1.div h2 (by norm_num)).mul h3
  rw [show (1 : ℝ) / (2 / 3) * (1 / 3) = 1 / 2 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [hmem] with r hr
  have hf1_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  simp only [Pi.div_apply]
  rw [funf8_def, funf1_def, funf7_def]
  field_simp [hr.1.ne', hf1_ne]

theorem tendsto_funf8_nhdsLT_one : Tendsto funf8 (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hden : Tendsto (fun r : ℝ ↦ r - (1 - r ^ 2) * Real.artanh r) (𝓝[<] 1) (𝓝 1) := by
    have ht1 : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
      (tendsto_id : Tendsto (fun r : ℝ ↦ r) (𝓝 1) (𝓝 1)).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * Real.artanh r) (𝓝[<] 1) (𝓝 0) := by
      have hm := ht1.mul tendsto_one_sub_sq_mul_artanh_div_nhdsLT_one
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [hmem] with r hr
      field_simp [hr.1.ne']
    simpa using ht1.sub ht2
  have hdiv := tendsto_one_sub_sq_mul_artanh_sq_nhdsLT_one.div hden one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hmem] with r _
  simp only [Pi.div_apply]
  rw [funf8_def]; ring

theorem image_funf8_Ioo : funf8 '' Ioo 0 1 = Set.Ioo 0 (1 / 2) := by
  refine image_Ioo_of_strictAntiOn_of_tendsto zero_lt_one strictAntiOn_funf8 ?_
    tendsto_funf8_nhdsGT_zero tendsto_funf8_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  have hart_cont := (Real.hasDerivAt_artanh hr').continuousAt
  exact (((((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)).mul hart_cont).div
    (continuousAt_id.sub (((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)).mul
      hart_cont)) hsub_ne).mul ((hart_cont.div continuousAt_id hr.1.ne').log
    (div_pos (Real.artanh_pos hr) hr.1).ne')).continuousWithinAt

/-- Lemma 2.1(8): $f_9(r) = \frac{(1-r^2)\mathscr{K}(r)}{\mathscr{E}(r) - (1-r^2)\mathscr{K}(r)}
\log(2\mathscr{K}(r)/\pi)$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_funf9 : StrictAntiOn funf9 (Ioo 0 1) := by
  let a9 : ℝ → ℝ := fun r ↦ Real.log (2 * legendreK r / Real.pi)
  let b9 : ℝ → ℝ := fun r ↦ legendreEc r / ((1 - r ^ 2) * legendreK r) - 1
  have ha9_der : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt a9 ((legendreEc r - (1 - r ^ 2) * legendreK r) /
        (r * (1 - r ^ 2) * legendreK r)) r := by
    intro r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hk_pos : 0 < legendreK r := legendreK_pos (by nlinarith [hr.1, hr.2])
    have hk_der := ((hasDerivAt_legendreK (by nlinarith [hr.1, hr.2])).const_mul (2 : ℝ)).div_const
      Real.pi
    have hlog := hk_der.log (div_pos (mul_pos two_pos hk_pos) Real.pi_pos).ne'
    refine hlog.congr_deriv ?_
    field_simp [hr.1.ne', h1r.ne', hk_pos.ne', Real.pi_ne_zero]
  have hb9_der : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt b9 ((legendreEc r * (legendreK r - legendreEc r) +
        legendreK r * (legendreEc r - (1 - r ^ 2) * legendreK r)) /
          (r * ((1 - r ^ 2) * legendreK r) ^ 2)) r := by
    intro r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hk_pos : 0 < legendreK r := legendreK_pos (by nlinarith [hr.1, hr.2])
    have hden_ne : (1 - r ^ 2) * legendreK r ≠ 0 := mul_ne_zero h1r.ne' hk_pos.ne'
    have he_der := hasDerivAt_legendreEc (by nlinarith [hr.1, hr.2])
    have hk_der := hasDerivAt_legendreK (by nlinarith [hr.1, hr.2])
    have hd_den : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * legendreK t)
        ((legendreEc r - (1 + r ^ 2) * legendreK r) / r) r := by
      have hd := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul hk_der
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.pow_apply]
      field_simp [hr.1.ne', h1r.ne']; ring
    have hd := (he_der.div hd_den hden_ne).sub (hasDerivAt_const r (1 : ℝ))
    refine hd.congr_deriv ?_
    field_simp [hr.1.ne', hden_ne]; ring
  have hquot := strictAntiOn_div_of_tendsto_zero_left (f := a9) (g := b9)
    (fun r hr ↦ (ha9_der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hb9_der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hb9_der r hr).deriv]
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hk_pos : 0 < legendreK r := legendreK_pos (by nlinarith [hr.1, hr.2])
      have he_pos : 0 < legendreEc r := by
        linarith [strictAntiOn_legendreEc hr.1.le zero_le_one hr.2, legendreEc_one]
      have hnum : 0 < legendreEc r * (legendreK r - legendreEc r) +
          legendreK r * (legendreEc r - (1 - r ^ 2) * legendreK r) :=
        add_pos (mul_pos he_pos (sub_pos.mpr (legendreEc_lt_legendreK hr)))
          (mul_pos hk_pos (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hr)))
      exact (div_pos hnum (mul_pos hr.1 (pow_pos (mul_pos h1r hk_pos) 2))).ne')
    ?_ ?_ ?_
  · refine hquot.congr fun r hr ↦ ?_
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hk_pos : 0 < legendreK r := legendreK_pos (by nlinarith [hr.1, hr.2])
    have hden_ne : (1 - r ^ 2) * legendreK r ≠ 0 := mul_ne_zero h1r.ne' hk_pos.ne'
    have hsub_ne : legendreEc r - (1 - r ^ 2) * legendreK r ≠ 0 :=
      (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hr)).ne'
    dsimp only [a9, b9]
    rw [funf9_def]
    field_simp [hden_ne, hsub_ne]
  · have hcontK : ContinuousAt legendreK 0 := hasDerivAt_legendreK_zero.continuousAt
    have ht : Tendsto (fun r : ℝ ↦ 2 * legendreK r / Real.pi) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun r : ℝ ↦ 2 * legendreK r / Real.pi) (𝓝 0)
          (𝓝 (2 * legendreK 0 / Real.pi)) :=
        ((continuousAt_const.mul hcontK).div_const Real.pi).tendsto
      rw [legendreK_zero, show 2 * (Real.pi / 2) / Real.pi = 1 by field_simp [Real.pi_ne_zero]]
        at h0
      exact h0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [a9, Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp ht
  · have hcontK : ContinuousAt legendreK 0 := hasDerivAt_legendreK_zero.continuousAt
    have hcontE : ContinuousAt legendreEc 0 := hasDerivAt_legendreEc_zero.continuousAt
    have hden_ne0 : ((1 : ℝ) - (0 : ℝ) ^ 2) * legendreK 0 ≠ 0 := by
      rw [legendreK_zero]
      positivity
    have ht : Tendsto b9 (𝓝 0) (𝓝 (b9 0)) := by
      have hsub : ContinuousAt (fun x : ℝ ↦ 1 - x ^ 2) 0 :=
        continuousAt_const.sub (continuousAt_id.pow 2)
      exact ((hcontE.div (hsub.mul hcontK) hden_ne0).sub continuousAt_const).tendsto
    have hb0 : b9 0 = 0 := by
      dsimp only [b9]
      rw [legendreK_zero, legendreEc_zero]
      field_simp [Real.pi_ne_zero]; ring
    rw [hb0] at ht
    exact ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · intro r hr s hs hrs
    dsimp only
    rw [(ha9_der r hr).deriv, (hb9_der r hr).deriv, (ha9_der s hs).deriv, (hb9_der s hs).deriv]
    let d9 : ℝ → ℝ := fun t ↦ 1 / (1 - t ^ 2) +
      (legendreEc t / √(1 - t ^ 2)) * (1 / (√(1 - t ^ 2) * legendreK t)) *
        ((legendreK t - legendreEc t) / (legendreEc t - (1 - t ^ 2) * legendreK t))
    have hrat_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
        ((legendreEc t - (1 - t ^ 2) * legendreK t) / (t * (1 - t ^ 2) * legendreK t)) /
          ((legendreEc t * (legendreK t - legendreEc t) +
            legendreK t * (legendreEc t - (1 - t ^ 2) * legendreK t)) /
              (t * ((1 - t ^ 2) * legendreK t) ^ 2)) = (d9 t)⁻¹ := by
      intro t ht
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsq_ne : √(1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
      have hk_ne : legendreK t ≠ 0 := (legendreK_pos (by nlinarith [ht.1, ht.2])).ne'
      have he_pos : 0 < legendreEc t := by
        linarith [strictAntiOn_legendreEc ht.1.le zero_le_one ht.2, legendreEc_one]
      have hsub1 : legendreEc t - (1 - t ^ 2) * legendreK t ≠ 0 :=
        (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc ht)).ne'
      have hnum_ne : legendreEc t * (legendreK t - legendreEc t) +
          legendreK t * (legendreEc t - (1 - t ^ 2) * legendreK t) ≠ 0 :=
        (add_pos (mul_pos he_pos (sub_pos.mpr (legendreEc_lt_legendreK ht)))
          (mul_pos (legendreK_pos (by nlinarith [ht.1, ht.2]))
            (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc ht)))).ne'
      dsimp only [d9]
      have hsq2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
      calc
        ((legendreEc t - (1 - t ^ 2) * legendreK t) / (t * (1 - t ^ 2) * legendreK t)) /
            ((legendreEc t * (legendreK t - legendreEc t) +
              legendreK t * (legendreEc t - (1 - t ^ 2) * legendreK t)) /
                (t * ((1 - t ^ 2) * legendreK t) ^ 2))
          = ((1 - t ^ 2) * legendreK t * (legendreEc t - (1 - t ^ 2) * legendreK t)) /
              (legendreEc t * (legendreK t - legendreEc t) +
                legendreK t * (legendreEc t - (1 - t ^ 2) * legendreK t)) := by
            field_simp [ht.1.ne', h1t.ne', hk_ne, hnum_ne]
        _ = (1 / (1 - t ^ 2) +
              (legendreEc t / √(1 - t ^ 2)) * (1 / (√(1 - t ^ 2) * legendreK t)) *
                ((legendreK t - legendreEc t) /
                  (legendreEc t - (1 - t ^ 2) * legendreK t)))⁻¹ := by
            have hmul_sq : (legendreEc t / √(1 - t ^ 2)) * (1 / (√(1 - t ^ 2) * legendreK t)) =
                legendreEc t / ((1 - t ^ 2) * legendreK t) := by
              calc
                (legendreEc t / √(1 - t ^ 2)) * (1 / (√(1 - t ^ 2) * legendreK t))
                  = legendreEc t / (√(1 - t ^ 2) ^ 2 * legendreK t) := by ring
                _ = legendreEc t / ((1 - t ^ 2) * legendreK t) := by rw [hsq2]
            rw [hmul_sq, ← inv_div]
            congr 1
            rw [div_mul_div_comm,
              div_add_div _ _ h1t.ne' (mul_ne_zero (mul_ne_zero h1t.ne' hk_ne) hsub1),
              div_eq_div_iff (mul_ne_zero (mul_ne_zero h1t.ne' hk_ne) hsub1)
                (mul_ne_zero h1t.ne' (mul_ne_zero (mul_ne_zero h1t.ne' hk_ne) hsub1))]
            ring
    rw [hrat_eq r hr, hrat_eq s hs]
    have hd_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < d9 t := by
      intro t ht
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have he_pos : 0 < legendreEc t := by
        linarith [strictAntiOn_legendreEc ht.1.le zero_le_one ht.2, legendreEc_one]
      have hk_pos : 0 < legendreK t := legendreK_pos (by nlinarith [ht.1, ht.2])
      exact add_pos (div_pos zero_lt_one h1t)
        (mul_pos (mul_pos (div_pos he_pos (Real.sqrt_pos.mpr h1t))
          (div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr h1t) hk_pos)))
          (div_pos (sub_pos.mpr (legendreEc_lt_legendreK ht))
            (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc ht))))
    refine inv_strictAnti₀ (hd_pos r hr) ?_
    dsimp only [d9]
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have ht1 : 1 / (1 - r ^ 2) < 1 / (1 - s ^ 2) :=
      one_div_lt_one_div_of_lt h1s (by nlinarith [hr.1, hs.2, hrs])
    have he_r_pos : 0 < legendreEc r := by
      linarith [strictAntiOn_legendreEc hr.1.le zero_le_one hr.2, legendreEc_one]
    have hk_r_pos : 0 < legendreK r := legendreK_pos (by nlinarith [hr.1, hr.2])
    have hk_s_pos : 0 < legendreK s := legendreK_pos (by nlinarith [hs.1, hs.2])
    have ht2a := strictMonoOn_legendreEc_div_sqrt hr hs hrs
    have ht2b : 1 / (√(1 - r ^ 2) * legendreK r) < 1 / (√(1 - s ^ 2) * legendreK s) :=
      one_div_lt_one_div_of_lt (mul_pos (Real.sqrt_pos.mpr h1s) hk_s_pos)
        (strictAntiOn_sqrt_mul_legendreK hr hs hrs)
    have ht2c := strictMonoOn_legendreK_sub_legendreEc_div hr hs hrs
    have ht2ab : (legendreEc r / √(1 - r ^ 2)) * (1 / (√(1 - r ^ 2) * legendreK r)) <
        (legendreEc s / √(1 - s ^ 2)) * (1 / (√(1 - s ^ 2) * legendreK s)) :=
      mul_lt_mul'' ht2a ht2b (div_pos he_r_pos (Real.sqrt_pos.mpr h1r)).le
        (div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr h1r) hk_r_pos)).le
    have ht2 : (legendreEc r / √(1 - r ^ 2)) * (1 / (√(1 - r ^ 2) * legendreK r)) *
          ((legendreK r - legendreEc r) / (legendreEc r - (1 - r ^ 2) * legendreK r)) <
        (legendreEc s / √(1 - s ^ 2)) * (1 / (√(1 - s ^ 2) * legendreK s)) *
          ((legendreK s - legendreEc s) / (legendreEc s - (1 - s ^ 2) * legendreK s)) :=
      mul_lt_mul'' ht2ab ht2c
        (mul_nonneg (div_pos he_r_pos (Real.sqrt_pos.mpr h1r)).le
          (div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr h1r) hk_r_pos)).le)
        (div_pos (sub_pos.mpr (legendreEc_lt_legendreK hr))
          (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hr))).le
    linarith

theorem tendsto_funf9_nhdsGT_zero : Tendsto funf9 (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hcontK : ContinuousAt legendreK 0 := hasDerivAt_legendreK_zero.continuousAt
  have hk0 : Tendsto legendreK (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have h0 : Tendsto legendreK (𝓝 0) (𝓝 (legendreK 0)) := hcontK.tendsto
    rw [legendreK_zero] at h0
    exact h0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hnum_left : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have ht : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝 0) (𝓝 (1 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (tendsto_id.pow 2)
      norm_num at ht
      exact ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h1.mul hk0
  have hden_left : Tendsto (fun r : ℝ ↦ (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2)
      (𝓝[>] 0) (𝓝 (Real.pi / 4)) := by
    have h0 : HasSum (fun n : ℕ ↦ (seqA n / ((n : ℝ) + 1)) * (0 : ℝ) ^ (2 * n)) 1 := by
      have h : HasSum (fun n : ℕ ↦ (seqA n / ((n : ℝ) + 1)) * (0 : ℝ) ^ (2 * n))
          ((seqA 0 / ((0 : ℕ) + 1)) * (0 : ℝ) ^ (2 * 0)) :=
        hasSum_single 0 fun n hn ↦ by
          have : 2 * n ≠ 0 := by omega
          rw [zero_pow this, mul_zero]
      simpa [Nat.cast_zero, mul_zero, pow_zero, seqA_zero] using h
    have hcont : ContinuousAt (fun x : ℝ ↦
        ∑' n : ℕ, (seqA n / ((n : ℝ) + 1)) * x ^ (2 * n)) 0 := by
      have hu : Summable (fun n : ℕ ↦ (seqA n / ((n : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * n)) := by
        have hs := (hasSum_legendreEc_sub_sq_mul_legendreK_div_sq (r := 1 / 2)
          (by norm_num) (by norm_num)).div_const (Real.pi / 4)
        have hs' := hs.summable
        refine hs'.congr fun n : ℕ ↦ ?_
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
  have hlog_div : Tendsto (fun r : ℝ ↦ Real.log (2 * legendreK r / Real.pi) / r ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 4)) := by
    have hu0 : Tendsto (fun r : ℝ ↦ 2 * legendreK r / Real.pi - 1) (𝓝[>] 0) (𝓝 0) := by
      have ht := ((hk0.const_mul (2 : ℝ)).div_const Real.pi).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rw [show 2 * (Real.pi / 2) / Real.pi - 1 = 0 by field_simp [Real.pi_ne_zero]; ring] at ht
      exact ht
    have hu2 : Tendsto (fun r : ℝ ↦ (2 * legendreK r / Real.pi - 1) / r ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 4)) := by
      have h0 : HasSum (fun n : ℕ ↦ seqA (n + 1) * (0 : ℝ) ^ (2 * n)) (1 / 4) := by
        have h : HasSum (fun n : ℕ ↦ seqA (n + 1) * (0 : ℝ) ^ (2 * n))
            (seqA (0 + 1) * (0 : ℝ) ^ (2 * 0)) :=
          hasSum_single 0 fun n hn ↦ by
            have : 2 * n ≠ 0 := by omega
            rw [zero_pow this, mul_zero]
        simpa [zero_add, mul_zero, pow_zero, seqA_one] using h
      have hcont : ContinuousAt (fun x : ℝ ↦ ∑' n : ℕ, seqA (n + 1) * x ^ (2 * n)) 0 := by
        have hu : Summable (fun n : ℕ ↦ seqA (n + 1) * (1 / 2 : ℝ) ^ (2 * n)) := by
          have hs := (hasSum_nat_add_iff' 1).mpr
            (hasSum_two_div_pi_mul_legendreK (r := 1 / 2) (by norm_num))
          rw [Finset.sum_range_one] at hs
          have hdiv := hs.summable.div_const ((1 / 2 : ℝ) ^ 2)
          refine hdiv.congr fun n : ℕ ↦ ?_
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
          field_simp
        refine (continuousOn_tsum (fun n : ℕ ↦ by fun_prop) hu fun n x hx ↦ ?_).continuousAt
          (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (seqA_pos _)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) _) (seqA_pos _).le
      have ht0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [h0.tsum_eq] at ht0
      refine ht0.congr' ?_
      filter_upwards [hmem] with r hr
      have hs := (hasSum_nat_add_iff' 1).mpr
        (hasSum_two_div_pi_mul_legendreK (r := r) (by nlinarith [hr.1, hr.2]))
      rw [Finset.sum_range_one] at hs
      simp only [mul_zero, pow_zero, seqA_zero, mul_one] at hs
      have hdiv := hs.div_const (r ^ 2)
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
      have hrhs : (2 / Real.pi * legendreK r - 1) / r ^ 2 =
          (2 * legendreK r / Real.pi - 1) / r ^ 2 := by ring
      rw [hrhs] at hdiv
      rw [← hdiv.tsum_eq]
      refine tsum_congr fun n : ℕ ↦ ?_
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      field_simp [hr.1.ne', hr2]
    have hlow : Tendsto (fun r : ℝ ↦ ((2 * legendreK r / Real.pi - 1) / r ^ 2) /
        (2 * legendreK r / Real.pi)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
      have hd := hu2.div (tendsto_const_nhds.add hu0) (by norm_num : (1 : ℝ) + 0 ≠ 0)
      rw [add_zero, div_one] at hd
      refine hd.congr' ?_
      filter_upwards [hmem] with r _
      simp only [Pi.div_apply]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu2 ?_ ?_
    · filter_upwards [hmem] with r hr
      have hq : 0 < 2 * legendreK r / Real.pi :=
        div_pos (mul_pos two_pos (legendreK_pos (by nlinarith [hr.1, hr.2]))) Real.pi_pos
      rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos hr.1 2) hq) (pow_pos hr.1 2)]
      have hlog := Real.one_sub_inv_le_log_of_pos hq
      have hstep : 2 * legendreK r / Real.pi - 1 ≤
          Real.log (2 * legendreK r / Real.pi) * (2 * legendreK r / Real.pi) := by
        have hm := mul_le_mul_of_nonneg_right hlog hq.le
        calc
          2 * legendreK r / Real.pi - 1 = (1 - (2 * legendreK r / Real.pi)⁻¹) *
              (2 * legendreK r / Real.pi) := by rw [sub_mul, one_mul, inv_mul_cancel₀ hq.ne']
          _ ≤ Real.log (2 * legendreK r / Real.pi) * (2 * legendreK r / Real.pi) := hm
      nlinarith [pow_pos hr.1 2]
    · filter_upwards [hmem] with r hr
      have hq : 0 < 2 * legendreK r / Real.pi :=
        div_pos (mul_pos two_pos (legendreK_pos (by nlinarith [hr.1, hr.2]))) Real.pi_pos
      exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hq) (sq_nonneg r)
  have hprod := (hnum_left.div hden_left (by positivity)).mul hlog_div
  rw [show (Real.pi / 2) / (Real.pi / 4) * (1 / 4) = 1 / 2 by
    field_simp [Real.pi_ne_zero]] at hprod
  refine hprod.congr' ?_
  filter_upwards [hmem] with r hr
  have hsub_ne : legendreEc r - (1 - r ^ 2) * legendreK r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hr)).ne'
  simp only [Pi.div_apply]
  rw [funf9_def]
  field_simp [hr.1.ne', hsub_ne]

theorem tendsto_funf9_nhdsLT_one : Tendsto funf9 (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hden : Tendsto (fun r : ℝ ↦ legendreEc r - (1 - r ^ 2) * legendreK r) (𝓝[<] 1) (𝓝 1) := by
    have he1 : Tendsto legendreEc (𝓝[<] 1) (𝓝 1) := by
      simpa [legendreEc_one] using tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds
    simpa using he1.sub tendsto_one_sub_sq_mul_legendreK_nhdsLT_one
  have hnum : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r *
      Real.log (2 * legendreK r / Real.pi)) (𝓝[<] 1) (𝓝 0) := by
    have hlog_bound : ∀ᶠ r in 𝓝[<] 1,
        Real.log (2 * legendreK r / Real.pi) ≤ 2 * legendreK r / Real.pi := by
      filter_upwards [hmem] with r hr
      have hq : 0 < 2 * legendreK r / Real.pi :=
        div_pos (mul_pos two_pos (legendreK_pos (by nlinarith [hr.1, hr.2]))) Real.pi_pos
      linarith [Real.log_le_sub_one_of_pos hq]
    have hup : Tendsto (fun r : ℝ ↦ (2 / Real.pi) * ((1 - r ^ 2) * (legendreK r) ^ 2))
        (𝓝[<] 1) (𝓝 0) := by
      have hsub := tendsto_legendreK_sub_log_nhdsLT_one
      have hmul := tendsto_one_sub_sq_mul_legendreK_nhdsLT_one
      have hsq_lim : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * (legendreK r) ^ 2) (𝓝[<] 1) (𝓝 0) := by
        have hdiff : Tendsto (fun r : ℝ ↦ ((1 - r ^ 2) * legendreK r) *
            (legendreK r - Real.log (4 / √(1 - r ^ 2)))) (𝓝[<] 1) (𝓝 (0 * 0)) := hmul.mul hsub
        rw [mul_zero] at hdiff
        have hlog_lim : Tendsto (fun r : ℝ ↦ ((1 - r ^ 2) * legendreK r) *
            Real.log (4 / √(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
          have hup2 : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r * (4 / √(1 - r ^ 2)))
              (𝓝[<] 1) (𝓝 0) := by
            have h4 : Tendsto (fun r : ℝ ↦ 4 * (√(1 - r ^ 2) * legendreK r)) (𝓝[<] 1) (𝓝 0) := by
              have hlim : Tendsto (fun r : ℝ ↦ 4 * (√(1 - r ^ 2) *
                  (legendreK r - Real.log (4 / √(1 - r ^ 2))) +
                  √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2)))) (𝓝[<] 1) (𝓝 0) := by
                have hsqrt1 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
                  have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 1) (𝓝 √(1 - 1 ^ 2)) :=
                    Real.continuous_sqrt.continuousAt.tendsto.comp
                      (tendsto_const_nhds.sub (tendsto_id.pow 2))
                  simpa using ht.mono_left nhdsWithin_le_nhds
                have hpart1 := hsqrt1.mul hsub
                rw [mul_zero] at hpart1
                have hpart2 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2) * Real.log (4 / √(1 - r ^ 2)))
                    (𝓝[<] 1) (𝓝 0) := by
                  have hfourth : Tendsto (fun r : ℝ ↦ 4 * √(√(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
                    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsqrt1).const_mul
                      (4 : ℝ)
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
                simpa using (hpart1.add hpart2).const_mul (4 : ℝ)
              refine hlim.congr' ?_
              filter_upwards [hmem] with r _
              ring
            refine h4.congr' ?_
            filter_upwards [hmem] with r hr
            have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
            have hsq_ne : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
            have hsq2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
            calc
              4 * (√(1 - r ^ 2) * legendreK r)
                = √(1 - r ^ 2) ^ 2 * legendreK r * (4 / √(1 - r ^ 2)) := by
                  field_simp [hsq_ne]
              _ = (1 - r ^ 2) * legendreK r * (4 / √(1 - r ^ 2)) := by rw [hsq2]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup2 ?_ ?_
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
            have hlog := Real.log_le_sub_one_of_pos (div_pos zero_lt_four hsq_pos)
            exact mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg h1r.le (legendreK_pos (by nlinarith [hr.1, hr.2])).le)
        have hsum := hdiff.add hlog_lim
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [hmem] with r _
        ring
      simpa using hsq_lim.const_mul (2 / Real.pi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hmem] with r hr
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      exact mul_nonneg (mul_nonneg h1r.le (legendreK_pos (by nlinarith [hr.1, hr.2])).le)
        (log_two_div_pi_mul_legendreK_pos hr).le
    · filter_upwards [hmem, hlog_bound] with r hr hlb
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hk := legendreK_pos (by nlinarith [hr.1, hr.2])
      have h1 := mul_le_mul_of_nonneg_left hlb (mul_nonneg h1r.le hk.le)
      calc
        (1 - r ^ 2) * legendreK r * Real.log (2 * legendreK r / Real.pi)
          ≤ (1 - r ^ 2) * legendreK r * (2 * legendreK r / Real.pi) := h1
        _ = (2 / Real.pi) * ((1 - r ^ 2) * (legendreK r) ^ 2) := by ring
  have hdiv := hnum.div hden one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hmem] with r _
  simp only [Pi.div_apply]
  rw [funf9_def]; ring

theorem image_funf9_Ioo : funf9 '' Ioo 0 1 = Set.Ioo 0 (1 / 2) := by
  refine image_Ioo_of_strictAntiOn_of_tendsto zero_lt_one strictAntiOn_funf9 ?_
    tendsto_funf9_nhdsGT_zero tendsto_funf9_nhdsLT_one
  intro r hr
  have hk_cont : ContinuousAt legendreK r :=
    (hasDerivAt_legendreK (by nlinarith [hr.1, hr.2])).continuousAt
  have he_cont : ContinuousAt legendreEc r :=
    (hasDerivAt_legendreEc (by nlinarith [hr.1, hr.2])).continuousAt
  have hsub_ne : legendreEc r - (1 - r ^ 2) * legendreK r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hr)).ne'
  have hk_pos : 0 < legendreK r := legendreK_pos (by nlinarith [hr.1, hr.2])
  exact (((((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)).mul hk_cont).div
    (he_cont.sub (((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)).mul hk_cont))
    hsub_ne).mul (((continuousAt_const.mul hk_cont).div_const Real.pi).log
    (div_pos (mul_pos two_pos hk_pos) Real.pi_pos).ne')).continuousWithinAt

/-! ### Lemma 2.1(9) & (10): Series Expansions and Bounds for $f_{10}$–$f_{14}$ -/

private lemma hasSum_artanh_div_shifts {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ r ^ (2 * n) / (2 * (n : ℝ) + 1)) (Real.artanh r / r) ∧
    HasSum (fun n : ℕ ↦ r ^ (2 * (n + 1)) / (2 * ((n : ℝ) + 1) + 1))
      (Real.artanh r / r - 1) ∧
    HasSum (fun n : ℕ ↦ r ^ (2 * (n + 2)) / (2 * ((n : ℝ) + 2) + 1))
      (Real.artanh r / r - (1 + r ^ 2 / 3)) ∧
    HasSum (fun n : ℕ ↦ r ^ (2 * (n + 3)) / (2 * ((n : ℝ) + 3) + 1))
      (Real.artanh r / r - (1 + r ^ 2 / 3 + r ^ 4 / 5)) := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hs0 := hasSum_artanh_div hr' hr.1.ne'
  have hs1 := (hasSum_nat_add_iff' 1).mpr hs0
  rw [Finset.sum_range_one] at hs1
  simp only [Nat.cast_zero, mul_zero, pow_zero, zero_add, div_one] at hs1
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs0
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, pow_zero, zero_add, div_one] at hs2
  norm_num at hs2
  have hs3 := (hasSum_nat_add_iff' 3).mpr hs0
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs3
  simp only [Nat.cast_zero, Nat.cast_ofNat, mul_zero, mul_one, pow_zero, zero_add, div_one] at hs3
  norm_num at hs3
  push_cast at hs1 hs2 hs3
  exact ⟨hs0, hs1, hs2, hs3⟩

/-- Power series expansion of $f_{10}(r)$ from Lemma 2.1(9). -/
theorem hasSum_funf10 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      2 * ((656 * (n : ℝ) ^ 3 + 5540 * (n : ℝ) ^ 2 + 12140 * (n : ℝ) + 3951) /
        ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3))) *
          r ^ (2 * (n + 2)))
      (funf10 r - (1538 / 5 - 1322 / 21 * r ^ 2)) := by
  obtain ⟨hs0, hs1, hs2, hs3⟩ := hasSum_artanh_div_shifts hr
  have hs4 := (hasSum_nat_add_iff' 4).mpr hs0
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at hs4
  simp only [Nat.cast_zero, Nat.cast_ofNat, mul_zero, mul_one, pow_zero, zero_add, div_one] at hs4
  norm_num at hs4
  have h1 := hs4.mul_left (-72 / r ^ 4)
  have h2 := hs3.mul_left (150 / r ^ 2)
  have h3 := hs2.mul_left (253 : ℝ)
  have h4 := hs1.mul_left (-167 * r ^ 2)
  have hsum := ((h1.add h2).add h3).add h4
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.1.ne'
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
  have hrhs : -72 / r ^ 4 * (Real.artanh r / r - (1 + r ^ 2 / 3 + r ^ 4 / 5 + r ^ 6 / 7)) +
      150 / r ^ 2 * (Real.artanh r / r - (1 + r ^ 2 / 3 + r ^ 4 / 5)) +
      253 * (Real.artanh r / r - (1 + r ^ 2 / 3)) +
      -167 * r ^ 2 * (Real.artanh r / r - 1) =
      funf10 r - (1538 / 5 - 1322 / 21 * r ^ 2) := by
    rw [funf10_def]
    field_simp [hr.1.ne', hr2, hr4]; ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n : ℕ ↦ ?_
  have d3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have d5 : 2 * (n : ℝ) + 5 ≠ 0 := by positivity
  have d7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
  have d9 : 2 * (n : ℝ) + 9 ≠ 0 := by positivity
  have d1 : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
  have d2 : 2 * ((n : ℝ) + 2) + 1 ≠ 0 := by positivity
  have d3' : 2 * ((n : ℝ) + 3) + 1 ≠ 0 := by positivity
  have d4 : 2 * ((n : ℝ) + 4) + 1 ≠ 0 := by positivity
  rw [show 2 * (n + 4) = 2 * (n + 2) + 4 by omega,
    show 2 * (n + 3) = 2 * (n + 2) + 2 by omega,
    show 2 * (n + 1) = 2 * n + 2 by omega,
    show 2 * (n + 2) = 2 * n + 4 by omega, pow_add, pow_add]
  field_simp [hr.1.ne', hr2, hr4, d3, d5, d7, d9, d1, d2, d3', d4]; ring

/-- Lemma 2.1(9): $f_{10}(r) > 25688/105$ for all $r \in (0, 1)$. -/
theorem funf10_gt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 25688 / 105 < funf10 r := by
  have hs := hasSum_funf10 hr
  have hnonneg : 0 ≤ funf10 r - (1538 / 5 - 1322 / 21 * r ^ 2) := by
    rw [← hs.tsum_eq]
    refine tsum_nonneg fun n : ℕ ↦ ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hr0 : 0 ≤ r := hr.1.le
    positivity
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  linarith

/-- Power series expansion of $f_{11}(r)$ from Lemma 2.1(9). -/
theorem hasSum_funf11 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      2 * ((4 * (n : ℝ) + 1) / ((2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 7))) * r ^ (2 * (n + 2)))
      (funf11 r - (4 / 3 - 2 / 5 * r ^ 2)) := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hs0 := hasSum_artanh_div hr' hr.1.ne'
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs0
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, pow_zero, zero_add, div_one] at hs2
  norm_num at hs2
  have hs3 := (hasSum_nat_add_iff' 3).mpr hs0
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs3
  simp only [Nat.cast_zero, Nat.cast_ofNat, mul_zero, mul_one, pow_zero, zero_add, div_one] at hs3
  norm_num at hs3
  have hsum := (hs3.mul_left (13 / r ^ 2)).add (hs2.mul_left (-9 : ℝ))
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
  have hrhs : 13 / r ^ 2 * (Real.artanh r / r - (1 + r ^ 2 / 3 + r ^ 4 / 5)) +
      -9 * (Real.artanh r / r - (1 + r ^ 2 / 3)) =
      funf11 r - (4 / 3 - 2 / 5 * r ^ 2) := by
    rw [funf11_def]
    field_simp [hr.1.ne', hr2]; ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n : ℕ ↦ ?_
  have d5 : 2 * (n : ℝ) + 5 ≠ 0 := by positivity
  have d7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
  have d2 : 2 * ((n + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have d3 : 2 * ((n + 3 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * (n + 3) = 2 * (n + 2) + 2 by omega, pow_add]
  field_simp [hr.1.ne', hr2, d5, d7, d2, d3]; ring

/-- Lemma 2.1(9): $f_{11}(r) > 14/15$ for all $r \in (0, 1)$. -/
theorem funf11_gt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 14 / 15 < funf11 r := by
  have hs := hasSum_funf11 hr
  have hnonneg : 0 ≤ funf11 r - (4 / 3 - 2 / 5 * r ^ 2) := by
    rw [← hs.tsum_eq]
    refine tsum_nonneg fun n : ℕ ↦ ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnum : 0 ≤ 4 * (n : ℝ) + 1 := by linarith
    have hr0 : 0 ≤ r := hr.1.le
    positivity
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  linarith

/-- Power series expansion of $f_{12}(r)$ from Lemma 2.1(9). -/
theorem hasSum_funf12 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      2 * ((4 * (n : ℝ) + 7) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * r ^ (2 * n))
      (2 - funf12 r) := by
  obtain ⟨hs0, hs1, _, _⟩ := hasSum_artanh_div_shifts hr
  have hsum := (hs1.mul_left (-1 / r ^ 2)).add (hs0.mul_left (5 : ℝ))
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
  have hrhs : -1 / r ^ 2 * (Real.artanh r / r - 1) + 5 * (Real.artanh r / r) = 2 - funf12 r := by
    rw [funf12_def]
    field_simp [hr.1.ne', hr2]; ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n : ℕ ↦ ?_
  have d1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have d3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have d1' : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  field_simp [hr.1.ne', hr2, d1, d3, d1']; ring

/-- Lemma 2.1(9): $f_{12}(r) < -8/3$ for all $r \in (0, 1)$. -/
theorem funf12_lt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : funf12 r < -(8 / 3) := by
  have hs := hasSum_funf12 hr
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, pow_zero] at hs2
  have hnonneg : 0 ≤ (2 - funf12 r) -
      (2 * (7 / (1 * 3)) + 2 * ((4 + 7) / ((2 + 1) * (2 + 3))) * r ^ 2) := by
    rw [← hs2.tsum_eq]
    refine tsum_nonneg fun n : ℕ ↦ ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnum : 0 ≤ 4 * ((n + 2 : ℕ) : ℝ) + 7 := by positivity
    have hr0 : 0 ≤ r := hr.1.le
    positivity
  have hr2 : 0 < r ^ 2 := pow_pos hr.1 2
  have h3 : (0 : ℝ) ≤ 3 * ((2 - funf12 r) -
      (2 * (7 / (1 * 3)) + 2 * ((4 + 7) / ((2 + 1) * (2 + 3))) * r ^ 2)) :=
    mul_nonneg (by norm_num) hnonneg
  ring_nf at h3
  by_contra! hle
  have hm := mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 3)
  norm_num at hm
  linarith

/-- Series expansion of $f_{13}(r)$ from Lemma 2.1(10). -/
theorem hasSum_funf13 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      8 * (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) /
        ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 7)) * r ^ (2 * n))
      (funf13 r) := by
  obtain ⟨_, hs1, hs2, hs3⟩ := hasSum_artanh_div_shifts hr
  have hsum := ((hs3.mul_left (15 / r ^ 6)).add (hs2.mul_left (-12 / r ^ 4))).add
    (hs1.mul_left (1 / r ^ 2))
  have hr6 : r ^ 6 ≠ 0 := pow_ne_zero 6 hr.1.ne'
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.1.ne'
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
  have hrhs : 15 / r ^ 6 * (Real.artanh r / r - (1 + r ^ 2 / 3 + r ^ 4 / 5)) +
      -12 / r ^ 4 * (Real.artanh r / r - (1 + r ^ 2 / 3)) +
      1 / r ^ 2 * (Real.artanh r / r - 1) = funf13 r := by
    rw [funf13_def]
    field_simp [hr.1.ne', hr2, hr4, hr6]; ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n : ℕ ↦ ?_
  have d3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have d5 : 2 * (n : ℝ) + 5 ≠ 0 := by positivity
  have d7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
  have d1 : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
  have d2 : 2 * ((n : ℝ) + 2) + 1 ≠ 0 := by positivity
  have d3' : 2 * ((n : ℝ) + 3) + 1 ≠ 0 := by positivity
  rw [show 2 * (n + 3) = 2 * n + 6 by omega,
    show 2 * (n + 2) = 2 * n + 4 by omega,
    show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_add, pow_add]
  field_simp [hr.1.ne', hr2, hr4, hr6, d3, d5, d7, d1, d2, d3']; ring

/-- Series expansion of $f_{14}(r)$ from Lemma 2.1(10). -/
theorem hasSum_funf14 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      2 * (4 * (n : ℝ) ^ 2 + 20 * (n : ℝ) + 13) /
        ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * r ^ (2 * n))
      (funf14 r) := by
  obtain ⟨hs0, hs1, hs2, _⟩ := hasSum_artanh_div_shifts hr
  have hsum := ((hs2.mul_left (-3 / r ^ 4)).add (hs1.mul_left (4 / r ^ 2))).add hs0
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.1.ne'
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
  have hrhs : -3 / r ^ 4 * (Real.artanh r / r - (1 + r ^ 2 / 3)) +
      4 / r ^ 2 * (Real.artanh r / r - 1) + Real.artanh r / r = funf14 r := by
    rw [funf14_def]
    field_simp [hr.1.ne', hr2, hr4]; ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n : ℕ ↦ ?_
  have d1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have d3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have d5 : 2 * (n : ℝ) + 5 ≠ 0 := by positivity
  have d1' : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
  have d2' : 2 * ((n : ℝ) + 2) + 1 ≠ 0 := by positivity
  rw [show 2 * (n + 2) = 2 * n + 4 by omega,
    show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_add]
  field_simp [hr.1.ne', hr2, hr4, d1, d3, d5, d1', d2']; ring

end Papers.arxiv_2103_04072
