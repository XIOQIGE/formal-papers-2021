module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00445.Sec2Asymptotics

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 2: Total Level Moment Asymptotics (Corollary 2.4(2))

Analytic continuation to a Flajolet–Odlyzko $\Delta$-domain around $\rho = 3 - 2\sqrt{2}$ and
singularity transfer for the total level moment $B(\nu) + U(\nu)$ over column-convex
polyominoes $\mathcal{CCP}$ (Corollary 2.4(2), `main.tex` lines 374–379), proved in Lean with
standard Lean axioms, together with a formal disproof of the misprinted base
$\left(\frac{3 + 2\sqrt{2}}{2}\right)^n$ on `main.tex` line 378.

## Main declarations

- `Papers.«arxiv-2102.00445».instIsLocallyFiniteSizePerimCCP`: finiteness of perimeter fibers on
  $\mathcal{CCP}$.
- `Papers.«arxiv-2102.00445».cor2_4_total_level_moment_isEquivalent`: sharp repaired asymptotic
  for $\sum_{\nu \in \mathcal{CCP},\, P(\nu) = 2n} (B(\nu) + U(\nu))$ with base $(3 + 2\sqrt{2})^n$.
- `Papers.«arxiv-2102.00445».cor2_4_moment_erratum_disproof`: formal disproof of the misprinted
  exponential base $\left(\frac{3 + 2\sqrt{2}}{2}\right)^n$ in `main.tex` line 378.

## Source correspondence

- `main.tex`, Corollary 2.4(2) (`\label{cor2.4}`, lines 374–379).

## Formalization notes

- Corollary 2.4(2) (`main.tex` line 378) writes $\left(\frac{3 + 2\sqrt{2}}{2}\right)^n$ in place
  of $(3 + 2\sqrt{2})^n$ (the half-perimeter variable $t = x^2$ evaluates at $\rho = 3 - 2\sqrt{2}$,
  giving dominant growth $\rho^{-n} = (3 + 2\sqrt{2})^n$ rather than $(\rho^{-1}/2)^n$).
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Analytic Combinatorics.Grid Filter Asymptotics
open scoped Nat Topology Asymptotics PowerSeries

/-! ### 1. Perimeter Fiber Sum on $\mathcal{CCP}$ and Analytic Domain Estimates -/

/-- Perimeter fibers of column-convex polyominoes $\mathcal{CCP}$ are finite. -/
instance instIsLocallyFiniteSizePerimCCP :
    Combinatorics.IsLocallyFiniteSize (fun ν : CCP ↦ polyominoPerimeter ν.1) where
  finite_sizeFiber m :=
    (Combinatorics.IsLocallyFiniteSize.finite
      (w := fun ν : CCP ↦ semiPerim ν.1) (m / 2)).subset fun ν hν ↦ by
      rw [Combinatorics.mem_sizeFiber_iff] at hν ⊢
      have hp := polyominoPerimeter_eq_two_mul_semiPerim ν.isColumnConvex
      omega

private lemma sum_bot_top_perim_ccp (n : ℕ) :
    ∑ ν ∈ (Combinatorics.IsLocallyFiniteSize.finite
        (w := fun ν : CCP ↦ polyominoPerimeter ν.1) (2 * n)).toFinset,
      ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℝ) =
      ((TrivSqZeroExt.snd (PowerSeries.coeff n (diagEvalDual F_series)) : ℚ) : ℝ) := by
  have hfin : (Combinatorics.IsLocallyFiniteSize.finite
      (w := fun ν : CCP ↦ polyominoPerimeter ν.1) (2 * n)).toFinset =
      (Combinatorics.IsLocallyFiniteSize.finite
        (w := fun ν : CCP ↦ semiPerim ν.1) n).toFinset := by
    ext ν; simp only [Set.Finite.mem_toFinset, Combinatorics.mem_sizeFiber_iff]
    rw [polyominoPerimeter_eq_two_mul_semiPerim ν.isColumnConvex]; omega
  rw [hfin]
  have hq := congrArg (algebraMap ℚ ℝ) (coeff_snd_diagEvalDual_F_series n)
  rw [map_sum, Finset.sum_congr rfl fun ν _ ↦ (by simp :
    algebraMap ℚ ℝ ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℚ) =
      ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℝ))] at hq
  exact hq.symm.trans (by simp)

private noncomputable def momHalfQ : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ TrivSqZeroExt.snd (PowerSeries.coeff n (diagEvalDual F_series))

private lemma expand_two_momHalfQ :
    PowerSeries.expand 2 (by norm_num) momHalfQ = sec2DualLevelMoment := by
  ext m
  rw [coeff_sec2DualLevelMoment, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    rw [Nat.mul_div_cancel_left _ (by omega), momHalfQ, PowerSeries.coeff_mk]
  · simp

private noncomputable def momRho : ℝ := 3 - 2 * Real.sqrt 2
private noncomputable def momU : Set ℂ :=
  rescaledDeltaDomain (momRho : ℂ) (Real.pi / 4) (33 / 32)
private def momD0 (z : ℂ) : ℂ := 18 - 38 * z + 23 * z ^ 2 - 2 * z ^ 3
private def momQc1 (z : ℂ) : ℂ :=
  -48 * z + 96 * z ^ 2 + 51 * z ^ 3 - 192 * z ^ 4 + 42 * z ^ 5 + 96 * z ^ 6 - 45 * z ^ 7
private def momQcrm (z : ℂ) : ℂ :=
  48 * z - 240 * z ^ 2 + 579 * z ^ 3 - 681 * z ^ 4 + 345 * z ^ 5 - 51 * z ^ 6
private def momE (z : ℂ) : ℂ :=
  z * (-8 * z ^ 6 - 35 * z ^ 5 + 187 * z ^ 4 - 173 * z ^ 3 - 107 * z ^ 2 + 208 * z - 72)
private def momO (z : ℂ) : ℂ :=
  -3 * z ^ 6 - 149 * z ^ 5 + 605 * z ^ 4 - 957 * z ^ 3 + 784 * z ^ 2 - 352 * z + 72
private noncomputable def momS1 (z : ℂ) : ℂ := (1 - z / (momRho : ℂ)) ^ (1 / 2 : ℂ)
private noncomputable def momS2 (z : ℂ) : ℂ := (1 - (momRho : ℂ) * z) ^ (1 / 2 : ℂ)
private noncomputable def momS (z : ℂ) : ℂ := momS1 z * momS2 z
private noncomputable def momU4 (z : ℂ) : ℂ := (1 - z ^ 2) ^ (1 / 2 : ℂ)
private noncomputable def momA (z : ℂ) : ℂ := (2 * (1 - z + momS z)) ^ (1 / 2 : ℂ)
private noncomputable def momFun (z : ℂ) : ℂ :=
  (momQc1 z + momU4 z * (momE z * momA z + 4 * z * momO z / momA z) / momS z +
    momQcrm z * (1 - z ^ 2) / momS z) / (2 * momD0 z ^ 2 * (1 + z))

private lemma momRho_props :
    17 / 100 < momRho ∧ momRho < 9 / 50 ∧ 0 < momRho ∧
      momRho * (3 + 2 * Real.sqrt 2) = 1 ∧ momRho + (3 + 2 * Real.sqrt 2) = 6 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs_lo : (282 / 200 : ℝ) < Real.sqrt 2 := by nlinarith
  have hs_hi : Real.sqrt 2 < (283 / 200 : ℝ) := by nlinarith
  refine ⟨by dsimp only [momRho]; linarith, by dsimp only [momRho]; linarith,
    by dsimp only [momRho]; linarith,
    by dsimp only [momRho]; linear_combination -4 * hsq2,
    by dsimp only [momRho]; ring⟩

private lemma momU_norm_lt {z : ℂ} (hz : z ∈ momU) : ‖z‖ < 1 / 5 := by
  obtain ⟨_, hρ_hi, hρ_pos, _, _⟩ := momRho_props
  have h := norm_lt_of_mem_rescaledDeltaDomain (Complex.ofReal_ne_zero.mpr hρ_pos.ne') hz
  rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] at h
  linarith

private lemma momD0_re_pos {z : ℂ} (hz : z ∈ momU) : 0 < (momD0 z).re := by
  have hzn : ‖z‖ < 1 / 5 := momU_norm_lt hz
  have hbd : ‖38 * z - 23 * z ^ 2 + 2 * z ^ 3‖ < 18 := by
    have htri := (norm_add_le (38 * z - 23 * z ^ 2) (2 * z ^ 3)).trans
      (add_le_add (norm_sub_le (38 * z) (23 * z ^ 2)) (le_refl ‖2 * z ^ 3‖))
    have hpow : ‖38 * z‖ + ‖23 * z ^ 2‖ + ‖2 * z ^ 3‖ =
        38 * ‖z‖ + 23 * ‖z‖ ^ 2 + 2 * ‖z‖ ^ 3 := by
      simp only [norm_mul, norm_pow]; norm_num
    nlinarith [sq_nonneg ‖z‖, norm_nonneg z]
  have hre : (38 * z - 23 * z ^ 2 + 2 * z ^ 3).re ≤ ‖38 * z - 23 * z ^ 2 + 2 * z ^ 3‖ :=
    Complex.re_le_norm _
  have hrw : momD0 z = 18 - (38 * z - 23 * z ^ 2 + 2 * z ^ 3) := by dsimp [momD0]; ring
  rw [hrw, Complex.sub_re]
  have h18 : (18 : ℂ).re = 18 := by norm_num
  linarith

private lemma momS2_arg_re_pos {z : ℂ} (hz : z ∈ momU) :
    0 < (1 - (momRho : ℂ) * z).re ∧ ‖1 - (momRho : ℂ) * z‖ < 5 / 4 := by
  obtain ⟨_, hρ_hi, hρ_pos, _, _⟩ := momRho_props
  have hzn : ‖z‖ < 1 / 5 := momU_norm_lt hz
  have hbd : ‖(1 - (momRho : ℂ) * z) - 1‖ < 1 / 4 := by
    rw [show (1 - (momRho : ℂ) * z) - 1 = -(momRho : ℂ) * z by ring,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    nlinarith [norm_nonneg z]
  have h1 := norm_add_le ((1 - (momRho : ℂ) * z) - 1) 1
  simp only [sub_add_cancel, norm_one] at h1
  exact ⟨re_pos_of_norm_sub_one_lt_one (hbd.trans (by norm_num)), by linarith⟩

private lemma momU4_arg_re_pos {z : ℂ} (hz : z ∈ momU) : 0 < (1 - z ^ 2).re := by
  have hzn : ‖z‖ < 1 / 5 := momU_norm_lt hz
  refine re_pos_of_norm_sub_one_lt_one ?_
  rw [show (1 - z ^ 2) - 1 = -z ^ 2 by ring, norm_neg, norm_pow]
  nlinarith [norm_nonneg z]

private lemma one_add_z_re_pos {z : ℂ} (hz : z ∈ momU) : 0 < (1 + z).re := by
  have hzn : ‖z‖ < 1 / 5 := momU_norm_lt hz
  refine re_pos_of_norm_sub_one_lt_one ?_
  rw [show (1 + z) - 1 = z by ring]; linarith

private lemma momA_arg_re_pos {z : ℂ} (hz : z ∈ momU) : 0 < (2 * (1 - z + momS z)).re := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  refine mul_pos two_pos ?_
  rw [Complex.add_re]
  obtain ⟨hS2_re, hS2_norm⟩ := momS2_arg_re_pos hz
  have hzn : ‖z‖ < 1 / 5 := momU_norm_lt hz
  have h1mz_re : 4 / 5 < (1 - z).re := by
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    rw [Complex.sub_re, Complex.one_re]; linarith
  rcases le_or_gt (1 - z / (momRho : ℂ)).re 0 with hre_le | hre_pos
  · obtain ⟨hsq_lt, _⟩ := norm_one_sub_div_sq_lt_of_re_nonpos hz hre_le
    have h1_lt : ‖1 - z / (momRho : ℂ)‖ < 1 / 3 := by
      nlinarith [norm_nonneg (1 - z / (momRho : ℂ))]
    have hS_norm : ‖momS z‖ < 2 / 3 := by
      have hsq : ‖momS z‖ ^ 2 < (2 / 3 : ℝ) ^ 2 := by
        rw [momS, norm_mul, mul_pow, momS1, momS2, norm_cpow_half_sq, norm_cpow_half_sq]
        nlinarith [norm_nonneg (1 - z / (momRho : ℂ)), norm_nonneg (1 - (momRho : ℂ) * z)]
      nlinarith [norm_nonneg (momS z)]
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hS_norm.le)]
  · have hprod_pos : 0 < (momS z).re := re_cpow_half_mul_pos_of_re_pos hre_pos hS2_re
    linarith

private lemma momS_ne_zero {z : ℂ} (hz : z ∈ momU) : momS z ≠ 0 := by
  have hz' := hz
  dsimp only [momU] at hz'
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz'
  have hS1_ne : momS1 z ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (· ^ 2) h0
    rw [momS1, cpow_half_sq_eq, zero_pow two_ne_zero] at h1
    exact hz'.2.1 (sub_eq_zero.mp h1).symm
  have hS2_re : 0 < (momS2 z).re := re_cpow_half_pos_of_re_pos (momS2_arg_re_pos hz).1
  have hS2_ne : momS2 z ≠ 0 := fun h0 ↦ by rw [h0] at hS2_re; simp at hS2_re
  exact mul_ne_zero hS1_ne hS2_ne

private lemma momA_ne_zero {z : ℂ} (hz : z ∈ momU) : momA z ≠ 0 := by
  have hre : 0 < (momA z).re := re_cpow_half_pos_of_re_pos (momA_arg_re_pos hz)
  intro h0; rw [h0] at hre; simp at hre

private lemma momFun_differentiableOn : DifferentiableOn ℂ momFun momU := by
  have hS1 : DifferentiableOn ℂ momS1 momU :=
    ((differentiableOn_const 1).sub (differentiableOn_id.div_const (momRho : ℂ))).cpow_const
      fun z hz ↦ one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (by positivity) hz
  have hS2 : DifferentiableOn ℂ momS2 momU :=
    ((differentiableOn_const 1).sub (differentiableOn_id.const_mul (momRho : ℂ))).cpow_const
      fun z hz ↦ slitPlane_of_re_pos (momS2_arg_re_pos hz).1
  have hS : DifferentiableOn ℂ momS momU := hS1.mul hS2
  have hU4 : DifferentiableOn ℂ momU4 momU :=
    ((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).cpow_const
      fun z hz ↦ slitPlane_of_re_pos (momU4_arg_re_pos hz)
  have hA : DifferentiableOn ℂ momA momU :=
    ((((differentiableOn_const 1).sub differentiableOn_id).add hS).const_mul 2).cpow_const
      fun z hz ↦ slitPlane_of_re_pos (momA_arg_re_pos hz)
  have hE : DifferentiableOn ℂ momE momU := by unfold momE; fun_prop
  have hO : DifferentiableOn ℂ momO momU := by unfold momO; fun_prop
  have hQc1 : DifferentiableOn ℂ momQc1 momU := by unfold momQc1; fun_prop
  have hQcrm : DifferentiableOn ℂ momQcrm momU := by unfold momQcrm; fun_prop
  have hD0 : DifferentiableOn ℂ momD0 momU := by unfold momD0; fun_prop
  have hNum : DifferentiableOn ℂ (fun z ↦
      momQc1 z + momU4 z * (momE z * momA z + 4 * z * momO z / momA z) / momS z +
        momQcrm z * (1 - z ^ 2) / momS z) momU := by
    have h4zO : DifferentiableOn ℂ (fun z : ℂ ↦ 4 * z * momO z) momU :=
      ((differentiableOn_id.const_mul 4).mul hO)
    have hmid : DifferentiableOn ℂ (fun z : ℂ ↦
        momU4 z * (momE z * momA z + 4 * z * momO z / momA z) / momS z) momU :=
      (hU4.mul ((hE.mul hA).add (h4zO.div hA fun _ hz ↦ momA_ne_zero hz))).div hS
        fun _ hz ↦ momS_ne_zero hz
    have hlast : DifferentiableOn ℂ (fun z : ℂ ↦ momQcrm z * (1 - z ^ 2) / momS z) momU :=
      (hQcrm.mul ((differentiableOn_const 1).sub (differentiableOn_id.pow 2))).div hS
        fun _ hz ↦ momS_ne_zero hz
    exact (hQc1.add hmid).add hlast
  refine hNum.div (((hD0.pow 2).const_mul 2).mul
    ((differentiableOn_const 1).add differentiableOn_id)) fun z hz h0 ↦ ?_
  rcases mul_eq_zero.mp h0 with h2d | h1z
  · have hd2 : momD0 z ^ 2 = 0 := by
      simpa using mul_eq_zero.mp h2d |>.resolve_left (by norm_num)
    have hd0 : momD0 z = 0 := by
      rcases eq_or_ne (momD0 z) 0 with h | h
      · exact h
      · exact absurd hd2 (pow_ne_zero 2 h)
    have hre := momD0_re_pos hz; rw [hd0] at hre; simp at hre
  · have hre := one_add_z_re_pos hz; rw [h1z] at hre; simp at hre

/-! ### 2. Open-Disc Representation and Identification with `momHalfQ` -/

private lemma repOnBall_ball16_poly {r : ℝ} (hr : 0 < r) :
    RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2))
      (fun w ↦ 1 - 2 * w - w ^ 2) r ∧
    RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) (1 + 2 * PowerSeries.X - PowerSeries.X ^ 2))
      (fun w ↦ 1 + 2 * w - w ^ 2) r ∧
    RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) (1 - PowerSeries.X ^ 4))
      (fun w ↦ 1 - w ^ 4) r := by
  have hX := repOnBall_X hr
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X]
  exact ⟨(((repOnBall_one hr).sub ((repOnBall_ofNat 2 hr).mul hX)).sub (hX.pow 2)),
    (((repOnBall_one hr).add ((repOnBall_ofNat 2 hr).mul hX)).sub (hX.pow 2)),
    ((repOnBall_one hr).sub (hX.pow 4))⟩

private lemma repOnBall_poly_momD0_Qc1_Qcrm {r : ℝ} (hr : 0 < r) :
    RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) sec2MomD0) (fun w ↦ momD0 (w ^ 2)) r ∧
    RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) sec2MomQc1) (fun w ↦ momQc1 (w ^ 2)) r ∧
    RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) sec2MomQcrm) (fun w ↦ momQcrm (w ^ 2)) r := by
  have hX := repOnBall_X hr
  refine ⟨?_, ?_, ?_⟩
  · rw [sec2MomD0_def]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X]
    exact (((((repOnBall_ofNat 18 hr).sub ((repOnBall_ofNat 38 hr).mul (hX.pow 2))).add
      ((repOnBall_ofNat 23 hr).mul (hX.pow 4))).sub
      ((repOnBall_ofNat 2 hr).mul (hX.pow 6)))).congr fun w _ ↦ by dsimp [momD0]; ring
  · rw [sec2MomQc1_def]
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, PowerSeries.map_X]
    exact (((((((((repOnBall_ofNat 48 hr).neg.mul (hX.pow 2)).add
      ((repOnBall_ofNat 96 hr).mul (hX.pow 4))).add
      ((repOnBall_ofNat 51 hr).mul (hX.pow 6))).sub
      ((repOnBall_ofNat 192 hr).mul (hX.pow 8))).add
      ((repOnBall_ofNat 42 hr).mul (hX.pow 10))).add
      ((repOnBall_ofNat 96 hr).mul (hX.pow 12))).sub
      ((repOnBall_ofNat 45 hr).mul (hX.pow 14)))).congr fun w _ ↦ by dsimp [momQc1]; ring
  · rw [sec2MomQcrm_def]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X]
    exact ((((((repOnBall_ofNat 48 hr).mul (hX.pow 2)).sub
      ((repOnBall_ofNat 240 hr).mul (hX.pow 4))).add
      ((repOnBall_ofNat 579 hr).mul (hX.pow 6))).sub
      ((repOnBall_ofNat 681 hr).mul (hX.pow 8))).add
      ((repOnBall_ofNat 345 hr).mul (hX.pow 10))).sub
      ((repOnBall_ofNat 51 hr).mul (hX.pow 12)) |>.congr fun w _ ↦ by dsimp [momQcrm]; ring

private lemma repOnBall_poly_momQcp_Qcm {r : ℝ} (hr : 0 < r) :
    RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) sec2MomQcp)
      (fun w ↦ momE (w ^ 2) + w * momO (w ^ 2)) r ∧
    RepOnBall (PowerSeries.map (algebraMap ℚ ℂ) sec2MomQcm)
      (fun w ↦ momE (w ^ 2) - w * momO (w ^ 2)) r := by
  have hX := repOnBall_X hr
  have heven : RepOnBall (PowerSeries.map (algebraMap ℚ ℂ)
      (-72 * PowerSeries.X ^ 2 + 208 * PowerSeries.X ^ 4 - 107 * PowerSeries.X ^ 6 -
        173 * PowerSeries.X ^ 8 + 187 * PowerSeries.X ^ 10 - 35 * PowerSeries.X ^ 12 -
        8 * PowerSeries.X ^ 14)) (fun w ↦ momE (w ^ 2)) r := by
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, PowerSeries.map_X]
    exact (((((((((repOnBall_ofNat 72 hr).neg.mul (hX.pow 2)).add
      ((repOnBall_ofNat 208 hr).mul (hX.pow 4))).sub
      ((repOnBall_ofNat 107 hr).mul (hX.pow 6))).sub
      ((repOnBall_ofNat 173 hr).mul (hX.pow 8))).add
      ((repOnBall_ofNat 187 hr).mul (hX.pow 10))).sub
      ((repOnBall_ofNat 35 hr).mul (hX.pow 12))).sub
      ((repOnBall_ofNat 8 hr).mul (hX.pow 14)))).congr fun w _ ↦ by dsimp [momE]; ring
  have hodd : RepOnBall (PowerSeries.map (algebraMap ℚ ℂ)
      (72 * PowerSeries.X - 352 * PowerSeries.X ^ 3 + 784 * PowerSeries.X ^ 5 -
        957 * PowerSeries.X ^ 7 + 605 * PowerSeries.X ^ 9 - 149 * PowerSeries.X ^ 11 -
        3 * PowerSeries.X ^ 13)) (fun w ↦ w * momO (w ^ 2)) r := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X]
    exact (((((((((repOnBall_ofNat 72 hr).mul hX).sub
      ((repOnBall_ofNat 352 hr).mul (hX.pow 3))).add
      ((repOnBall_ofNat 784 hr).mul (hX.pow 5))).sub
      ((repOnBall_ofNat 957 hr).mul (hX.pow 7))).add
      ((repOnBall_ofNat 605 hr).mul (hX.pow 9))).sub
      ((repOnBall_ofNat 149 hr).mul (hX.pow 11))).sub
      ((repOnBall_ofNat 3 hr).mul (hX.pow 13)))).congr fun w _ ↦ by dsimp [momO]; ring
  have hqcp_id : sec2MomQcp =
      (-72 * PowerSeries.X ^ 2 + 208 * PowerSeries.X ^ 4 - 107 * PowerSeries.X ^ 6 -
        173 * PowerSeries.X ^ 8 + 187 * PowerSeries.X ^ 10 - 35 * PowerSeries.X ^ 12 -
        8 * PowerSeries.X ^ 14) +
      (72 * PowerSeries.X - 352 * PowerSeries.X ^ 3 + 784 * PowerSeries.X ^ 5 -
        957 * PowerSeries.X ^ 7 + 605 * PowerSeries.X ^ 9 - 149 * PowerSeries.X ^ 11 -
        3 * PowerSeries.X ^ 13) := by rw [sec2MomQcp_def]; ring
  have hqcm_id : sec2MomQcm =
      (-72 * PowerSeries.X ^ 2 + 208 * PowerSeries.X ^ 4 - 107 * PowerSeries.X ^ 6 -
        173 * PowerSeries.X ^ 8 + 187 * PowerSeries.X ^ 10 - 35 * PowerSeries.X ^ 12 -
        8 * PowerSeries.X ^ 14) -
      (72 * PowerSeries.X - 352 * PowerSeries.X ^ 3 + 784 * PowerSeries.X ^ 5 -
        957 * PowerSeries.X ^ 7 + 605 * PowerSeries.X ^ 9 - 149 * PowerSeries.X ^ 11 -
        3 * PowerSeries.X ^ 13) := by rw [sec2MomQcm_eq_poly]; ring
  refine ⟨?_, ?_⟩
  · rw [hqcp_id, map_add]; exact heven.add hodd
  · rw [hqcm_id, map_sub]; exact heven.sub hodd

private lemma momFun_hasSum :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦
      (((TrivSqZeroExt.snd (PowerSeries.coeff n (diagEvalDual F_series)) : ℚ) : ℝ) : ℂ) *
        z ^ n) (momFun z) := by
  let ψ : ℚ →+* ℂ := algebraMap ℚ ℂ
  obtain ⟨hρ_lo, _, hρ_pos, _, hρ_sum⟩ := momRho_props
  have hU_ball : Metric.ball (0 : ℂ) (1 / 8) ⊆ momU :=
    (Metric.ball_subset_ball (by linarith : (1 / 8 : ℝ) ≤ momRho)).trans
      (ball_subset_rescaledDeltaDomain hρ_pos (by linarith [Real.pi_pos]) (by norm_num))
  let s_half : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ iteratedDeriv n momFun 0 / (n.factorial : ℂ)
  have hs_half : RepOnBall s_half momFun (1 / 16) := by
    rw [show (1 / 16 : ℝ) = (1 / 8) / 2 by norm_num]
    exact repOnBall_taylor_of_differentiableOn (by norm_num : (0 : ℝ) < 1 / 8)
      (momFun_differentiableOn.mono hU_ball)
  have hs_exp : RepOnBall (PowerSeries.expand 2 (by norm_num) s_half)
      (fun w ↦ momFun (w ^ 2)) (1 / 16) := by
    rw [show (1 / 16 : ℝ) = min 1 (1 / 16) by norm_num]
    exact repOnBall_expand_two hs_half
  have hr8 : (0 : ℝ) < 1 / 8 := by norm_num
  have hr16 : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨hpSp, hpSm, hpU4⟩ := repOnBall_ball16_poly hr8
  let fSp : ℂ → ℂ := fun w ↦ (1 - 2 * w - w ^ 2) ^ (1 / 2 : ℂ)
  let fSm : ℂ → ℂ := fun w ↦ (1 + 2 * w - w ^ 2) ^ (1 / 2 : ℂ)
  let fU4 : ℂ → ℂ := fun w ↦ (1 - w ^ 4) ^ (1 / 2 : ℂ)
  have hre_pm : ∀ (ε : ℝ), |ε| = 1 → ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8),
      0 < (1 + (2 * (ε : ℂ)) * w - w ^ 2).re := fun ε hε w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    refine re_pos_of_norm_sub_one_lt_one ?_
    rw [show 1 + 2 * (ε : ℂ) * w - w ^ 2 - 1 = 2 * (ε : ℂ) * w - w ^ 2 by ring]
    have h1 : ‖2 * (ε : ℂ) * w - w ^ 2‖ ≤ 2 * |ε| * ‖w‖ + ‖w‖ ^ 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (by rw [norm_pow]))
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hε, mul_one] at h1
    nlinarith [norm_nonneg w]
  have hre_U4 : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 8), 0 < (1 - w ^ 4).re := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    refine re_pos_of_norm_sub_one_lt_one ?_
    rw [show (1 - w ^ 4) - 1 = -w ^ 4 by ring, norm_neg, norm_pow]
    have hw2 : ‖w‖ ^ 2 < 1 / 64 := by nlinarith [norm_nonneg w]
    nlinarith [sq_nonneg (‖w‖ ^ 2)]
  have hfSp_diff : DifferentiableOn ℂ fSp (Metric.ball (0 : ℂ) (1 / 8)) :=
    (by fun_prop : DifferentiableOn ℂ (fun w : ℂ ↦ 1 - 2 * w - w ^ 2) _).cpow_const
      fun w hw ↦ slitPlane_of_re_pos (by
        simpa [sub_eq_add_neg] using hre_pm (-1) (by norm_num) w hw)
  have hfSm_diff : DifferentiableOn ℂ fSm (Metric.ball (0 : ℂ) (1 / 8)) :=
    (by fun_prop : DifferentiableOn ℂ (fun w : ℂ ↦ 1 + 2 * w - w ^ 2) _).cpow_const
      fun w hw ↦ slitPlane_of_re_pos (by simpa using hre_pm 1 (by norm_num) w hw)
  have hfU4_diff : DifferentiableOn ℂ fU4 (Metric.ball (0 : ℂ) (1 / 8)) :=
    (by fun_prop : DifferentiableOn ℂ (fun w : ℂ ↦ 1 - w ^ 4) _).cpow_const
      fun w hw ↦ slitPlane_of_re_pos (hre_U4 w hw)
  have hfSp_rep : RepOnBall (PowerSeries.map ψ sec2MomSp) fSp (1 / 16) := by
    rw [sec2MomSp_def, show (1 / 16 : ℝ) = (1 / 8) / 2 by norm_num]
    exact repOnBall_posSqrt_of_polynomial (by simp) hpSp hr8 hfSp_diff
      (fun w _ ↦ cpow_half_sq_eq _) (by simp [fSp])
  have hfSm_rep : RepOnBall (PowerSeries.map ψ sec2MomSm) fSm (1 / 16) := by
    rw [sec2MomSm_def, show (1 / 16 : ℝ) = (1 / 8) / 2 by norm_num]
    exact repOnBall_posSqrt_of_polynomial (by simp) hpSm hr8 hfSm_diff
      (fun w _ ↦ cpow_half_sq_eq _) (by simp [fSm])
  have hfU4_rep : RepOnBall (PowerSeries.map ψ sec2MomU4) fU4 (1 / 16) := by
    rw [sec2MomU4_def, show (1 / 16 : ℝ) = (1 / 8) / 2 by norm_num]
    exact repOnBall_posSqrt_of_polynomial (by simp) hpU4 hr8 hfU4_diff
      (fun w _ ↦ cpow_half_sq_eq _) (by simp [fU4])
  obtain ⟨hD0_rep, hQc1_rep, hQcrm_rep⟩ := repOnBall_poly_momD0_Qc1_Qcrm hr16
  obtain ⟨hQcp_rep, hQcm_rep⟩ := repOnBall_poly_momQcp_Qcm hr16
  have hX16 := repOnBall_X hr16
  have h1pX2_rep : RepOnBall (PowerSeries.map ψ (1 + PowerSeries.X ^ 2))
      (fun w ↦ 1 + w ^ 2) (1 / 16) := by
    simp only [map_add, map_one, map_pow, PowerSeries.map_X]
    exact (repOnBall_one hr16).add (hX16.pow 2)
  have h1mX4_rep : RepOnBall (PowerSeries.map ψ (1 - PowerSeries.X ^ 4))
      (fun w ↦ 1 - w ^ 4) (1 / 16) := by
    simp only [map_sub, map_one, map_pow, PowerSeries.map_X]
    exact (repOnBall_one hr16).sub (hX16.pow 4)
  let den_Q : ℚ⟦X⟧ := 2 * sec2MomD0 ^ 2 * (1 + PowerSeries.X ^ 2) * (sec2MomSp * sec2MomSm)
  let rhs_Q : ℚ⟦X⟧ := sec2MomQc1 * (sec2MomSp * sec2MomSm) +
    sec2MomQcp * sec2MomU4 * sec2MomSm + sec2MomQcm * sec2MomU4 * sec2MomSp +
    sec2MomQcrm * (1 - PowerSeries.X ^ 4)
  let rhs_f : ℂ → ℂ := fun w ↦ momQc1 (w ^ 2) * (fSp w * fSm w) +
    (momE (w ^ 2) + w * momO (w ^ 2)) * fU4 w * fSm w +
    (momE (w ^ 2) - w * momO (w ^ 2)) * fU4 w * fSp w + momQcrm (w ^ 2) * (1 - w ^ 4)
  have hlhs_rep : RepOnBall (PowerSeries.map ψ den_Q * PowerSeries.expand 2 (by norm_num) s_half)
      (fun w ↦ 2 * momD0 (w ^ 2) ^ 2 * (1 + w ^ 2) * (fSp w * fSm w) * momFun (w ^ 2))
      (1 / 16) := by
    dsimp [den_Q]; simp only [map_mul, map_pow, map_ofNat]
    exact (((((repOnBall_ofNat 2 hr16).mul (hD0_rep.pow 2)).mul h1pX2_rep).mul
      (hfSp_rep.mul hfSm_rep)).mul hs_exp).congr fun _ _ ↦ by ring
  have hrhs_rep : RepOnBall (PowerSeries.map ψ rhs_Q) rhs_f (1 / 16) := by
    dsimp [rhs_Q, rhs_f]; simp only [map_add, map_mul]
    exact (((hQc1_rep.mul (hfSp_rep.mul hfSm_rep)).add
      ((hQcp_rep.mul hfU4_rep).mul hfSm_rep)).add
      ((hQcm_rep.mul hfU4_rep).mul hfSp_rep)).add (hQcrm_rep.mul h1mX4_rep)
  have hsq_in_U : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 16), w ^ 2 ∈ momU := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    refine hU_ball ?_; rw [Metric.mem_ball, dist_zero_right, norm_pow]; nlinarith [norm_nonneg w]
  have hsub8 : Metric.ball (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) (1 / 8) :=
    Metric.ball_subset_ball (by norm_num)
  have hflhs_diff : DifferentiableOn ℂ
      (fun w ↦ 2 * momD0 (w ^ 2) ^ 2 * (1 + w ^ 2) * (fSp w * fSm w) * momFun (w ^ 2))
      (Metric.ball (0 : ℂ) (1 / 16)) :=
    (((((by unfold momD0; fun_prop : DifferentiableOn ℂ (fun w : ℂ ↦ momD0 (w ^ 2)) _).pow
      2).const_mul 2).mul (by fun_prop : DifferentiableOn ℂ (fun w : ℂ ↦ 1 + w ^ 2) _)).mul
      ((hfSp_diff.mono hsub8).mul (hfSm_diff.mono hsub8))).mul
      (momFun_differentiableOn.comp (by fun_prop) hsq_in_U)
  have hrhs_diff : DifferentiableOn ℂ rhs_f (Metric.ball (0 : ℂ) (1 / 16)) :=
    ((((by unfold momQc1; fun_prop : DifferentiableOn ℂ _ _).mul
      ((hfSp_diff.mono hsub8).mul (hfSm_diff.mono hsub8))).add
      (((by unfold momE momO; fun_prop : DifferentiableOn ℂ _ _).mul
        (hfU4_diff.mono hsub8)).mul (hfSm_diff.mono hsub8))).add
      (((by unfold momE momO; fun_prop : DifferentiableOn ℂ _ _).mul
        (hfU4_diff.mono hsub8)).mul (hfSp_diff.mono hsub8))).add
      ((by unfold momQcrm; fun_prop : DifferentiableOn ℂ _ _).mul
        (by fun_prop : DifferentiableOn ℂ (fun w : ℂ ↦ 1 - w ^ 4) _))
  have heq_on : Set.EqOn
      (fun w ↦ 2 * momD0 (w ^ 2) ^ 2 * (1 + w ^ 2) * (fSp w * fSm w) * momFun (w ^ 2))
      rhs_f (Metric.ball (0 : ℂ) (1 / 16)) := by
    refine eqOn_ball_of_eqOn_real hr16 hflhs_diff hrhs_diff fun x hx ↦ ?_
    have hxU : (x : ℂ) ^ 2 ∈ momU := hsq_in_U (x : ℂ) (by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hx)
    have hD_ne : 2 * momD0 ((x : ℂ) ^ 2) ^ 2 * (1 + (x : ℂ) ^ 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 fun h0 ↦ ?_)) fun h0 ↦ ?_
      · have hre := momD0_re_pos hxU; rw [h0] at hre; simp at hre
      · have hre := one_add_z_re_pos hxU; rw [h0] at hre; simp at hre
    have hAx_ne : momA ((x : ℂ) ^ 2) ≠ 0 := momA_ne_zero hxU
    have hSx_ne : momS ((x : ℂ) ^ 2) ≠ 0 := momS_ne_zero hxU
    have hx2 : x ^ 2 < 1 / 256 := by nlinarith [abs_lt.mp hx]
    have h1m : 0 < 1 - 2 * x - x ^ 2 := by nlinarith [abs_lt.mp hx]
    have h1p : 0 < 1 + 2 * x - x ^ 2 := by nlinarith [abs_lt.mp hx]
    have h14 : 0 < 1 - x ^ 4 := by nlinarith [sq_nonneg (x ^ 2)]
    have h1r : 0 < 1 - x ^ 2 / momRho := by
      have hdiv : x ^ 2 / momRho < 1 := (div_lt_one hρ_pos).mpr (by linarith)
      linarith
    have h2r : 0 < 1 - momRho * x ^ 2 := by nlinarith
    let rm : ℝ := Real.sqrt (1 - 2 * x - x ^ 2)
    let rp : ℝ := Real.sqrt (1 + 2 * x - x ^ 2)
    have hrm_sq : rm ^ 2 = 1 - 2 * x - x ^ 2 := Real.sq_sqrt h1m.le
    have hrp_sq : rp ^ 2 = 1 + 2 * x - x ^ 2 := Real.sq_sqrt h1p.le
    have hprod_id : (1 - x ^ 2 / momRho) * (1 - momRho * x ^ 2) =
        (1 - 2 * x - x ^ 2) * (1 + 2 * x - x ^ 2) := by
      have hm1 : 1 - x ^ 2 / momRho = 1 - (3 + 2 * Real.sqrt 2) * x ^ 2 := by
        rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right momRho_props.2.2.2.1]; ring
      have hm_sum : (3 + 2 * Real.sqrt 2) + momRho = 6 := by
        linarith [momRho_props.2.2.2.2]
      rw [hm1]
      linear_combination -x ^ 2 * hm_sum + x ^ 4 * momRho_props.2.2.2.1
    have hS_real : Real.sqrt (1 - x ^ 2 / momRho) * Real.sqrt (1 - momRho * x ^ 2) = rm * rp := by
      rw [← Real.sqrt_mul h1r.le, ← Real.sqrt_mul h1m.le, hprod_id]
    have hfSp_eq : fSp (x : ℂ) = (rm : ℂ) := by
      dsimp [fSp, rm]; rw [ofReal_sqrt_eq_cpow_half h1m.le]; push_cast; rfl
    have hfSm_eq : fSm (x : ℂ) = (rp : ℂ) := by
      dsimp [fSm, rp]; rw [ofReal_sqrt_eq_cpow_half h1p.le]; push_cast; rfl
    have hfU4_eq : fU4 (x : ℂ) = (Real.sqrt (1 - x ^ 4) : ℂ) := by
      dsimp [fU4]; rw [ofReal_sqrt_eq_cpow_half h14.le]; push_cast; rfl
    have hU4_eq : momU4 ((x : ℂ) ^ 2) = (Real.sqrt (1 - x ^ 4) : ℂ) := by
      dsimp [momU4]; rw [ofReal_sqrt_eq_cpow_half h14.le]; push_cast
      rw [show (1 : ℂ) - ((x : ℂ) ^ 2) ^ 2 = 1 - (x : ℂ) ^ 4 by ring]
    have hS_eq : momS ((x : ℂ) ^ 2) = (rm : ℂ) * (rp : ℂ) := by
      dsimp [momS, momS1, momS2]
      rw [show (1 : ℂ) - (x : ℂ) ^ 2 / (momRho : ℂ) = ((1 - x ^ 2 / momRho : ℝ) : ℂ) by
          push_cast; rfl,
        show (1 : ℂ) - (momRho : ℂ) * (x : ℂ) ^ 2 = ((1 - momRho * x ^ 2 : ℝ) : ℂ) by
          push_cast; rfl,
        ← ofReal_sqrt_eq_cpow_half h1r.le, ← ofReal_sqrt_eq_cpow_half h2r.le,
        ← Complex.ofReal_mul, hS_real, Complex.ofReal_mul]
    have hA_eq : momA ((x : ℂ) ^ 2) = ((rm + rp : ℝ) : ℂ) := by
      dsimp [momA]; rw [hS_eq]
      have harg_r : 2 * (1 - x ^ 2 + rm * rp) = (rm + rp) ^ 2 := by
        linear_combination -hrm_sq - hrp_sq
      have harg_c : 2 * (1 - (x : ℂ) ^ 2 + (rm : ℂ) * (rp : ℂ)) =
          (((rm + rp) ^ 2 : ℝ) : ℂ) := by exact_mod_cast harg_r
      rw [harg_c, ← ofReal_sqrt_eq_cpow_half (sq_nonneg _),
        Real.sqrt_sq (add_pos (Real.sqrt_pos.mpr h1m) (Real.sqrt_pos.mpr h1p)).le]
    have hdiff_C : ((rp : ℂ) - (rm : ℂ)) * momA ((x : ℂ) ^ 2) = 4 * (x : ℂ) := by
      rw [hA_eq]; exact_mod_cast (by linear_combination hrp_sq - hrm_sq :
        (rp - rm) * (rm + rp) = 4 * x)
    rw [momFun, mul_right_comm _ (fSp _ * fSm _), mul_div_cancel₀ _ hD_ne]
    dsimp [rhs_f]
    rw [hfSp_eq, hfSm_eq, hfU4_eq, hU4_eq, hS_eq]
    have hSA_eq : (rm : ℂ) * (rp : ℂ) = momS ((x : ℂ) ^ 2) := hS_eq.symm
    rw [hSA_eq]
    field_simp [hSx_ne, hAx_ne]
    rw [← hSA_eq, hA_eq]
    have hrm_sq_c : (rm : ℂ) ^ 2 = 1 - 2 * (x : ℂ) - (x : ℂ) ^ 2 := by exact_mod_cast hrm_sq
    have hrp_sq_c : (rp : ℂ) ^ 2 = 1 + 2 * (x : ℂ) - (x : ℂ) ^ 2 := by exact_mod_cast hrp_sq
    push_cast
    ring_nf
    rw [hrm_sq_c, hrp_sq_c]
    ring
  have hps_eq : PowerSeries.map ψ den_Q * PowerSeries.expand 2 (by norm_num) s_half =
      PowerSeries.map ψ rhs_Q :=
    repOnBall_eq (hlhs_rep.congr fun w hw ↦
      heq_on (by simpa [Metric.mem_ball, dist_zero_right] using hw)) hrhs_rep
  have hQ_clear : den_Q * sec2DualLevelMoment = rhs_Q := by
    have hK_c : PowerSeries.constantCoeff (2 * sec2MomD0 ^ 2 * (1 + PowerSeries.X ^ 2)) ≠ 0 := by
      rw [sec2MomD0_def]; simp [map_ofNat]
    have hSp_c : PowerSeries.constantCoeff sec2MomSp = 1 :=
      sec2MomSp_def ▸ PowerSeries.constantCoeff_posSqrt _
    have hSm_c : PowerSeries.constantCoeff sec2MomSm = 1 :=
      sec2MomSm_def ▸ PowerSeries.constantCoeff_posSqrt _
    have hSS_c : PowerSeries.constantCoeff (sec2MomSp * sec2MomSm) = 1 := by
      rw [map_mul, hSp_c, hSm_c, mul_one]
    have hK_inv := PowerSeries.mul_inv_cancel (2 * sec2MomD0 ^ 2 * (1 + PowerSeries.X ^ 2)) hK_c
    have hSp_inv := PowerSeries.mul_inv_cancel sec2MomSp (by rw [hSp_c]; exact one_ne_zero)
    have hSm_inv := PowerSeries.mul_inv_cancel sec2MomSm (by rw [hSm_c]; exact one_ne_zero)
    have hSS_inv := PowerSeries.mul_inv_cancel (sec2MomSp * sec2MomSm)
      (by rw [hSS_c]; exact one_ne_zero)
    have h2 := congrArg (fun S ↦ den_Q * S) sec2_dual_level_moment_eq
    dsimp only [den_Q, rhs_Q] at h2 ⊢
    rw [h2]
    calc 2 * sec2MomD0 ^ 2 * (1 + PowerSeries.X ^ 2) * (sec2MomSp * sec2MomSm) *
          ((2 * sec2MomD0 ^ 2 * (1 + PowerSeries.X ^ 2))⁻¹ *
            (sec2MomQc1 + sec2MomQcp * sec2MomU4 * sec2MomSp⁻¹ +
              sec2MomQcm * sec2MomU4 * sec2MomSm⁻¹ +
              sec2MomQcrm * (1 - PowerSeries.X ^ 4) * (sec2MomSp * sec2MomSm)⁻¹))
        = (2 * sec2MomD0 ^ 2 * (1 + PowerSeries.X ^ 2) *
              (2 * sec2MomD0 ^ 2 * (1 + PowerSeries.X ^ 2))⁻¹) *
            (sec2MomSp * sec2MomSm *
              (sec2MomQc1 + sec2MomQcp * sec2MomU4 * sec2MomSp⁻¹ +
                sec2MomQcm * sec2MomU4 * sec2MomSm⁻¹ +
                sec2MomQcrm * (1 - PowerSeries.X ^ 4) * (sec2MomSp * sec2MomSm)⁻¹)) := by ring
      _ = sec2MomQc1 * (sec2MomSp * sec2MomSm) +
            sec2MomQcp * sec2MomU4 * (sec2MomSp * sec2MomSp⁻¹) * sec2MomSm +
            sec2MomQcm * sec2MomU4 * (sec2MomSm * sec2MomSm⁻¹) * sec2MomSp +
            sec2MomQcrm * (1 - PowerSeries.X ^ 4) *
              (sec2MomSp * sec2MomSm * (sec2MomSp * sec2MomSm)⁻¹) := by
          rw [hK_inv, one_mul]; ring
      _ = _ := by rw [hSp_inv, hSm_inv, hSS_inv]; ring
  have hC_clear := congrArg (PowerSeries.map ψ) hQ_clear
  rw [map_mul, ← expand_two_momHalfQ, PowerSeries.map_expand] at hC_clear
  have hden_ne : PowerSeries.map ψ den_Q ≠ 0 := fun h0 ↦ by
    have hc := congrArg PowerSeries.constantCoeff h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, map_zero] at hc
    have hcc : PowerSeries.constantCoeff den_Q = 648 := by
      dsimp only [den_Q]; rw [sec2MomD0_def, sec2MomSp_def, sec2MomSm_def]
      simp [PowerSeries.constantCoeff_posSqrt, map_ofNat]; norm_num
    rw [hcc, map_ofNat] at hc; norm_num at hc
  have hs_eq : s_half = PowerSeries.map ψ momHalfQ :=
    PowerSeries.expand_injective 2 (by norm_num)
      (mul_left_cancel₀ hden_ne (hps_eq.trans hC_clear.symm))
  refine (eventually_hasSum_map_rat_of_repOnBall (hs_eq ▸ hs_half)).mono fun z hz ↦
    hz.congr_fun fun n ↦ ?_
  simp [momHalfQ]

/-! ### 3. Singularity Expansion at $\rho = 3 - 2\sqrt{2}$ and Corollary 2.4(2) -/

private noncomputable def momCReal : ℝ :=
  ((1588 - 999 * Real.sqrt 2) * Real.sqrt (5 * Real.sqrt 2 - 7) +
    6 * (51 * Real.sqrt 2 - 28) * Real.sqrt (99 * Real.sqrt 2 - 140)) / 2209

private lemma momCReal_pos : 0 < momCReal := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs_lo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by nlinarith
  have hs_hi : Real.sqrt 2 < (1415 / 1000 : ℝ) := by nlinarith
  have h1 : 0 < 1588 - 999 * Real.sqrt 2 := by linarith
  have h2 : 0 < 5 * Real.sqrt 2 - 7 := by linarith
  have h3 : 0 < 51 * Real.sqrt 2 - 28 := by linarith
  have h4 : 0 < 99 * Real.sqrt 2 - 140 := by linarith
  have hs1 : 0 < Real.sqrt (5 * Real.sqrt 2 - 7) := Real.sqrt_pos.mpr h2
  have hs2 : 0 < Real.sqrt (99 * Real.sqrt 2 - 140) := Real.sqrt_pos.mpr h4
  dsimp only [momCReal]
  positivity

private lemma momFun_expansion :
    let a₀ : ℝ :=
      ((-48 * momRho + 96 * momRho ^ 2 + 51 * momRho ^ 3 - 192 * momRho ^ 4 +
          42 * momRho ^ 5 + 96 * momRho ^ 6 - 45 * momRho ^ 7) /
        (2 * (18 - 38 * momRho + 23 * momRho ^ 2 - 2 * momRho ^ 3) ^ 2 * (1 + momRho)))
    (fun z : ℂ ↦ momFun z - (a₀ : ℂ) -
        (momCReal : ℂ) * (1 - z / (momRho : ℂ)) ^ (-(1 / 2 : ℂ)))
      =o[𝓝[momU] (momRho : ℂ)]
      (fun z : ℂ ↦ ‖1 - z / (momRho : ℂ)‖ ^ (-(1 / 2 : ℝ))) := by
  intro a₀
  obtain ⟨hρ_lo, hρ_hi, hρ_pos, _, _⟩ := momRho_props
  let L := 𝓝[momU] (momRho : ℂ)
  let r : ℂ → ℝ := fun z ↦ ‖1 - z / (momRho : ℂ)‖ ^ (-(1 / 2 : ℝ))
  let momReg : ℂ → ℂ := fun z ↦ momQc1 z / (2 * momD0 z ^ 2 * (1 + z))
  let momG : ℂ → ℂ := fun z ↦
    (momU4 z * (momE z * momA z + 4 * z * momO z / momA z) + momQcrm z * (1 - z ^ 2)) /
      (momS2 z * (2 * momD0 z ^ 2 * (1 + z)))
  have hD0_real_ne : 18 - 38 * momRho + 23 * momRho ^ 2 - 2 * momRho ^ 3 ≠ 0 := by
    have : 0 < 18 - 38 * momRho + 23 * momRho ^ 2 - 2 * momRho ^ 3 := by
      nlinarith [sq_nonneg momRho]
    exact this.ne'
  have hD0_rho_ne : momD0 (momRho : ℂ) ≠ 0 := by
    rw [show momD0 (momRho : ℂ) = ((18 - 38 * momRho + 23 * momRho ^ 2 - 2 * momRho ^ 3 : ℝ) : ℂ)
      by dsimp [momD0]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hD0_real_ne
  have h1p_rho_ne : (1 + (momRho : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) + (momRho : ℂ) = ((1 + momRho : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hden_rho_ne : (2 * momD0 (momRho : ℂ) ^ 2 * (1 + (momRho : ℂ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD0_rho_ne)) h1p_rho_ne
  have h1m_rho2_pos : 0 < 1 - momRho ^ 2 := by nlinarith
  have hS2_rho_eq : momS2 (momRho : ℂ) = (Real.sqrt (1 - momRho ^ 2) : ℂ) := by
    dsimp [momS2]
    rw [show (1 : ℂ) - (momRho : ℂ) * (momRho : ℂ) = ((1 - momRho ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_sqrt_eq_cpow_half h1m_rho2_pos.le]
  have hU4_rho_eq : momU4 (momRho : ℂ) = (Real.sqrt (1 - momRho ^ 2) : ℂ) := by
    dsimp [momU4]
    rw [show (1 : ℂ) - (momRho : ℂ) ^ 2 = ((1 - momRho ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_sqrt_eq_cpow_half h1m_rho2_pos.le]
  have hS2_rho_ne : momS2 (momRho : ℂ) ≠ 0 := by
    rw [hS2_rho_eq]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1m_rho2_pos).ne'
  have hS1_rho_eq : momS1 (momRho : ℂ) = 0 := by
    dsimp [momS1]; rw [div_self (Complex.ofReal_ne_zero.mpr hρ_pos.ne'), sub_self]
    norm_num
  have hS_rho_eq : momS (momRho : ℂ) = 0 := by dsimp [momS]; rw [hS1_rho_eq, zero_mul]
  have h1m_rho_pos : 0 < 2 * (1 - momRho) := by linarith
  have hA_rho_eq : momA (momRho : ℂ) = (Real.sqrt (2 * (1 - momRho)) : ℂ) := by
    dsimp [momA]; rw [hS_rho_eq, add_zero]
    rw [show (2 : ℂ) * (1 - (momRho : ℂ)) = ((2 * (1 - momRho) : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_sqrt_eq_cpow_half h1m_rho_pos.le]
  have hA_rho_ne : momA (momRho : ℂ) ≠ 0 := by
    rw [hA_rho_eq]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1m_rho_pos).ne'
  have hreg_cont : ContinuousAt momReg (momRho : ℂ) :=
    (by unfold momQc1; fun_prop : ContinuousAt momQc1 _).div
      ((continuousAt_const.mul ((by unfold momD0; fun_prop : ContinuousAt momD0 _).pow 2)).mul
        (by fun_prop)) hden_rho_ne
  have hreg_val : momReg (momRho : ℂ) = (a₀ : ℂ) := by
    dsimp only [momReg, momQc1, momD0, a₀]; push_cast; rfl
  have hreg_o : (fun z ↦ momReg z - (a₀ : ℂ)) =o[L] r := by
    refine isLittleO_const_of_tendsto_neg_half hρ_pos (c := 0) ?_
    have ht := (hreg_cont.sub_const (a₀ : ℂ)).mono_left (nhdsWithin_le_nhds (s := momU))
    rwa [hreg_val, sub_self] at ht
  have hS1_cont : ContinuousAt momS1 (momRho : ℂ) :=
    (Complex.continuousAt_cpow_const_of_re_pos (by
      left; simp [div_self (Complex.ofReal_ne_zero.mpr hρ_pos.ne')]) (by norm_num)).comp
      (continuousAt_const.sub (continuousAt_id.div_const _))
  have hS2_cont : ContinuousAt momS2 (momRho : ℂ) :=
    (continuousAt_cpow_const (by
      rw [show (1 : ℂ) - (momRho : ℂ) * (momRho : ℂ) = ((1 - momRho ^ 2 : ℝ) : ℂ) by
        push_cast; ring]
      refine slitPlane_of_re_pos ?_
      rw [Complex.ofReal_re]; exact h1m_rho2_pos)).comp
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
  have hS_cont : ContinuousAt momS (momRho : ℂ) := hS1_cont.mul hS2_cont
  have hU4_cont : ContinuousAt momU4 (momRho : ℂ) :=
    (continuousAt_cpow_const (by
      rw [show (1 : ℂ) - (momRho : ℂ) ^ 2 = ((1 - momRho ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      refine slitPlane_of_re_pos ?_
      rw [Complex.ofReal_re]; exact h1m_rho2_pos)).comp (by fun_prop)
  have hA_cont : ContinuousAt momA (momRho : ℂ) :=
    (continuousAt_cpow_const (by
      rw [hS_rho_eq, add_zero, show (2 : ℂ) * (1 - (momRho : ℂ)) = ((2 * (1 - momRho) : ℝ) : ℂ) by
        push_cast; rfl]
      refine slitPlane_of_re_pos ?_
      rw [Complex.ofReal_re]; exact h1m_rho_pos)).comp
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).add hS_cont))
  have hG_cont : ContinuousAt momG (momRho : ℂ) :=
    ((hU4_cont.mul (((by unfold momE; fun_prop : ContinuousAt momE _).mul hA_cont).add
      (((by unfold momO; fun_prop : ContinuousAt (fun z : ℂ ↦ 4 * z * momO z) (momRho : ℂ)).div
        hA_cont hA_rho_ne)))).add ((by unfold momQcrm; fun_prop : ContinuousAt momQcrm _).mul
      (by fun_prop))).div
      (hS2_cont.mul ((continuousAt_const.mul
        ((by unfold momD0; fun_prop : ContinuousAt momD0 _).pow 2)).mul (by fun_prop)))
      (mul_ne_zero hS2_rho_ne hden_rho_ne)
  have hG_val : momG (momRho : ℂ) = (momCReal : ℂ) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hsq2
    have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hs2_gt43 : (4 : ℝ) / 3 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have ha_pos : 0 < Real.sqrt 2 - 1 := by linarith
    have hb_pos : 0 < 3 * Real.sqrt 2 - 4 := by linarith
    let sa : ℝ := Real.sqrt (Real.sqrt 2 - 1)
    let sb : ℝ := Real.sqrt (3 * Real.sqrt 2 - 4)
    have hsa_sq : sa ^ 2 = Real.sqrt 2 - 1 := Real.sq_sqrt ha_pos.le
    have hsb_sq : sb ^ 2 = 3 * Real.sqrt 2 - 4 := Real.sq_sqrt hb_pos.le
    have hA_real : Real.sqrt (2 * (1 - momRho)) = 2 * sa := by
      have h1 : 2 * (1 - momRho) = (2 * sa) ^ 2 := by
        dsimp only [momRho]; linear_combination -4 * hsa_sq
      rw [h1, Real.sqrt_sq (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
    have hS2_real : Real.sqrt (1 - momRho ^ 2) = 2 * sb := by
      have h1 : 1 - momRho ^ 2 = (2 * sb) ^ 2 := by
        dsimp only [momRho]; linear_combination -4 * hsq2 - 4 * hsb_sq
      rw [h1, Real.sqrt_sq (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
    have h5s : Real.sqrt (5 * Real.sqrt 2 - 7) = (Real.sqrt 2 - 1) * sa := by
      have h1 : 5 * Real.sqrt 2 - 7 = ((Real.sqrt 2 - 1) * sa) ^ 2 := by
        ring_nf; rw [hsa_sq]; ring_nf; simp only [hsq2, h3]; ring
      rw [h1, Real.sqrt_sq (mul_nonneg ha_pos.le (Real.sqrt_nonneg _))]
    have h99s : Real.sqrt (99 * Real.sqrt 2 - 140) = (3 - 2 * Real.sqrt 2) * sb := by
      have h1 : 99 * Real.sqrt 2 - 140 = ((3 - 2 * Real.sqrt 2) * sb) ^ 2 := by
        ring_nf; rw [hsb_sq]; ring_nf; simp only [hsq2, h3]; ring
      have hnn3 : 0 ≤ (3 - 2 * Real.sqrt 2) * sb :=
        mul_nonneg (by dsimp only [momRho] at hρ_pos; exact hρ_pos.le) (Real.sqrt_nonneg _)
      rw [h1, Real.sqrt_sq hnn3]
    have hreal_eq : ((Real.sqrt (1 - momRho ^ 2) *
        (momRho * (-8 * momRho ^ 6 - 35 * momRho ^ 5 + 187 * momRho ^ 4 - 173 * momRho ^ 3 -
          107 * momRho ^ 2 + 208 * momRho - 72) * Real.sqrt (2 * (1 - momRho)) +
          4 * momRho * (-3 * momRho ^ 6 - 149 * momRho ^ 5 + 605 * momRho ^ 4 - 957 * momRho ^ 3 +
            784 * momRho ^ 2 - 352 * momRho + 72) / Real.sqrt (2 * (1 - momRho))) +
        (48 * momRho - 240 * momRho ^ 2 + 579 * momRho ^ 3 - 681 * momRho ^ 4 +
          345 * momRho ^ 5 - 51 * momRho ^ 6) * (1 - momRho ^ 2)) /
        (Real.sqrt (1 - momRho ^ 2) *
          (2 * (18 - 38 * momRho + 23 * momRho ^ 2 - 2 * momRho ^ 3) ^ 2 * (1 + momRho)))) =
        momCReal := by
      rw [hA_real, hS2_real]
      have hsa_ne : sa ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
      have hsb_ne : sb ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
      have hdenR_ne : 2 * (18 - 38 * momRho + 23 * momRho ^ 2 - 2 * momRho ^ 3) ^ 2 *
          (1 + momRho) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hD0_real_ne)) (by linarith)
      have h1_m : 1 - momRho ^ 2 = 4 * sb ^ 2 := by
        dsimp only [momRho]; linear_combination -4 * hsq2 - 4 * hsb_sq
      have h4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
      have h5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h4
      have h6 : Real.sqrt 2 ^ 6 = 8 := by linear_combination Real.sqrt 2 * h5 + 4 * hsq2
      have h7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h6
      have hD0_r : 18 - 38 * momRho + 23 * momRho ^ 2 - 2 * momRho ^ 3 =
          97 - 60 * Real.sqrt 2 := by
        dsimp only [momRho]; ring_nf; simp only [hsq2, h3]; ring
      have hE_r : momRho * (-8 * momRho ^ 6 - 35 * momRho ^ 5 + 187 * momRho ^ 4 -
            173 * momRho ^ 3 - 107 * momRho ^ 2 + 208 * momRho - 72) =
          762392 * Real.sqrt 2 - 1078192 := by
        dsimp only [momRho]; ring_nf; simp only [hsq2, h3, h4, h5, h6, h7]; ring
      have hO_r : -3 * momRho ^ 6 - 149 * momRho ^ 5 + 605 * momRho ^ 4 - 957 * momRho ^ 3 +
            784 * momRho ^ 2 - 352 * momRho + 72 =
          207348 * Real.sqrt 2 - 293204 := by
        dsimp only [momRho]; ring_nf; simp only [hsq2, h3, h4, h5, h6]; ring
      have hQcrm_r : 48 * momRho - 240 * momRho ^ 2 + 579 * momRho ^ 3 - 681 * momRho ^ 4 +
            345 * momRho ^ 5 - 51 * momRho ^ 6 =
          126552 * Real.sqrt 2 - 178968 := by
        dsimp only [momRho]; ring_nf; simp only [hsq2, h3, h4, h5, h6]; ring
      have h1p_r : 1 + momRho = 4 - 2 * Real.sqrt 2 := by dsimp only [momRho]; ring
      have hdenR_rw_ne : 2 * (97 - 60 * Real.sqrt 2) ^ 2 * (4 - 2 * Real.sqrt 2) ≠ 0 := by
        rw [← hD0_r, ← h1p_r]; exact hdenR_ne
      dsimp only [momCReal]
      rw [h1_m, hD0_r, hE_r, hO_r, hQcrm_r, h1p_r, h5s, h99s]
      dsimp only [momRho]
      have h2sa_ne : (2 * sa : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hsa_ne
      have hden_pos_div :
          2 * sb * (2 * (97 - 60 * Real.sqrt 2) ^ 2 * (4 - 2 * Real.sqrt 2)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hsb_ne) hdenR_rw_ne
      rw [div_eq_div_iff hden_pos_div (by norm_num : (2209 : ℝ) ≠ 0)]
      apply mul_right_cancel₀ h2sa_ne
      calc (2 * sb * ((762392 * Real.sqrt 2 - 1078192) * (2 * sa) +
              4 * (3 - 2 * Real.sqrt 2) * (207348 * Real.sqrt 2 - 293204) / (2 * sa)) +
            (126552 * Real.sqrt 2 - 178968) * (4 * sb ^ 2)) * 2209 * (2 * sa)
          = (2 * sb * ((762392 * Real.sqrt 2 - 1078192) * (2 * sa) * (2 * sa) +
              4 * (3 - 2 * Real.sqrt 2) * (207348 * Real.sqrt 2 - 293204) / (2 * sa) *
                (2 * sa)) +
            (126552 * Real.sqrt 2 - 178968) * (4 * sb ^ 2) * (2 * sa)) * 2209 := by ring
        _ = (2 * sb * ((762392 * Real.sqrt 2 - 1078192) * (2 * sa) * (2 * sa) +
              4 * (3 - 2 * Real.sqrt 2) * (207348 * Real.sqrt 2 - 293204)) +
            (126552 * Real.sqrt 2 - 178968) * (4 * sb ^ 2) * (2 * sa)) * 2209 := by
          rw [div_mul_cancel₀ _ h2sa_ne]
        _ = ((1588 - 999 * Real.sqrt 2) * ((Real.sqrt 2 - 1) * sa) +
              6 * (51 * Real.sqrt 2 - 28) * ((3 - 2 * Real.sqrt 2) * sb)) *
            (2 * sb * (2 * (97 - 60 * Real.sqrt 2) ^ 2 * (4 - 2 * Real.sqrt 2))) * (2 * sa) := by
          ring_nf
          simp only [hsa_sq, hsb_sq]
          ring_nf
          simp only [hsq2, h3, h4, h5, h6]
          ring
    dsimp only [momG]
    rw [hS2_rho_eq, hU4_rho_eq, hA_rho_eq]
    dsimp only [momE, momO, momQcrm, momD0]
    exact_mod_cast hreal_eq
  have hsing_o : (fun z : ℂ ↦ (momG z - (momCReal : ℂ)) * (1 - z / (momRho : ℂ)) ^ (-(1 / 2 : ℂ)))
      =o[L] r :=
    isLittleO_sub_mul_cpow_neg_half_of_tendsto (hG_val ▸ hG_cont.mono_left nhdsWithin_le_nhds)
  refine (hreg_o.add hsing_o).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  dsimp only [momFun, momReg, momG, momS]
  have hz' := hz
  dsimp only [momU] at hz'
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz'
  have h1zd_ne : (1 - z / (momRho : ℂ)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz'.2.1)
  have hS1_ne : momS1 z ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (· ^ 2) h0
    rw [momS1, cpow_half_sq_eq, zero_pow two_ne_zero] at h1
    exact h1zd_ne h1
  have hS2_ne : momS2 z ≠ 0 := by
    have hre : 0 < (momS2 z).re := re_cpow_half_pos_of_re_pos (momS2_arg_re_pos hz).1
    intro h0; rw [h0] at hre; simp at hre
  have hD0_ne : momD0 z ≠ 0 := fun h0 ↦ by
    have hre := momD0_re_pos hz; rw [h0] at hre; simp at hre
  have h1pz_ne : (1 + z) ≠ 0 := fun h0 ↦ by
    have hre := one_add_z_re_pos hz; rw [h0] at hre; simp at hre
  have hinv_s1 : (momS1 z)⁻¹ = (1 - z / (momRho : ℂ)) ^ (-(1 / 2 : ℂ)) := by
    rw [momS1, Complex.cpow_neg]
  rw [← hinv_s1]
  field_simp [hS1_ne, hS2_ne, hD0_ne, h1pz_ne]
  ring

/-- **Corollary 2.4(2) (Repaired)** (`main.tex` lines 374–379): as $n \to \infty$, the total sum of
$B(\nu) + U(\nu)$ over all column-convex polyominoes $\nu \in \mathcal{CCP}$ of perimeter $2n$ is
asymptotic to
$\frac{(1588 - 999\sqrt{2})\sqrt{5\sqrt{2} - 7} + 6(51\sqrt{2} - 28)\sqrt{99\sqrt{2} - 140}}
{2209\sqrt{\pi n}} (3 + 2\sqrt{2})^n$. -/
theorem cor2_4_total_level_moment_isEquivalent :
    (fun n : ℕ ↦
        ∑ ν ∈ (Combinatorics.IsLocallyFiniteSize.finite
          (w := fun ν : CCP ↦ polyominoPerimeter ν.1) (2 * n)).toFinset,
          ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((1588 - 999 * Real.sqrt 2) * Real.sqrt (5 * Real.sqrt 2 - 7) +
        6 * (51 * Real.sqrt 2 - 28) * Real.sqrt (99 * Real.sqrt 2 - 140)) /
          (2209 * Real.sqrt (Real.pi * (n : ℝ))) * (3 + 2 * Real.sqrt 2) ^ n) := by
  obtain ⟨_, _, hρ_pos, hρ_mul, _⟩ := momRho_props
  let a₀ : ℝ :=
    ((-48 * momRho + 96 * momRho ^ 2 + 51 * momRho ^ 3 - 192 * momRho ^ 4 +
        42 * momRho ^ 5 + 96 * momRho ^ 6 - 45 * momRho ^ 7) /
      (2 * (18 - 38 * momRho + 23 * momRho ^ 2 - 2 * momRho ^ 3) ^ 2 * (1 + momRho)))
  have hα : ∀ k : ℕ, (1 / 2 : ℝ) ≠ -(k : ℝ) := fun k hk ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have heq := @isEquivalent_coeff_of_deltaDomain_real (Real.pi / 4) (33 / 32)
    (by positivity) (by linarith [Real.pi_pos]) (by norm_num) momCReal momRho (1 / 2 : ℝ) a₀
    momCReal_pos.ne' hρ_pos hα
    (fun n : ℕ ↦ ((TrivSqZeroExt.snd (PowerSeries.coeff n (diagEvalDual F_series)) : ℚ) : ℝ))
    momFun momFun_hasSum
    (by simpa [momU] using momFun_differentiableOn)
    (by simpa [momU, a₀] using momFun_expansion)
  refine (heq.congr_left
    (Eventually.of_forall fun n ↦ (sum_bot_top_perim_ccp n).symm)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n : Real.sqrt (Real.pi * (n : ℝ)) = Real.sqrt Real.pi * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (n : ℝ)]
  have hrpow : (n : ℝ) ^ ((1 / 2 : ℝ) - 1) = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le]
  have hpow : (momRho ^ n)⁻¹ = (3 + 2 * Real.sqrt 2) ^ n := by
    rw [← inv_pow, inv_eq_of_mul_eq_one_right hρ_mul]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hn12_ne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [Real.Gamma_one_half_eq, hrpow, hpow, hsqrt_n]
  dsimp only [momCReal]; field_simp [hpi_ne, hn12_ne]

/-- **Corollary 2.4(2) Erratum Disproof** (`main.tex` line 378): the misprinted exponential factor
$\left(\frac{3 + 2\sqrt{2}}{2}\right)^n$ fails by a factor of $2^n$ relative to the true
asymptotic in `cor2_4_total_level_moment_isEquivalent`. -/
theorem cor2_4_moment_erratum_disproof :
    ¬ ((fun n : ℕ ↦
        ∑ ν ∈ (Combinatorics.IsLocallyFiniteSize.finite
          (w := fun ν : CCP ↦ polyominoPerimeter ν.1) (2 * n)).toFinset,
          ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((1588 - 999 * Real.sqrt 2) * Real.sqrt (5 * Real.sqrt 2 - 7) +
        6 * (51 * Real.sqrt 2 - 28) * Real.sqrt (99 * Real.sqrt 2 - 140)) /
          (2209 * Real.sqrt (Real.pi * (n : ℝ))) * ((3 + 2 * Real.sqrt 2) / 2) ^ n)) := by
  intro herr
  have hratio := cor2_4_total_level_moment_isEquivalent.symm.trans herr
  have hC_ne : ((1588 - 999 * Real.sqrt 2) * Real.sqrt (5 * Real.sqrt 2 - 7) +
      6 * (51 * Real.sqrt 2 - 28) * Real.sqrt (99 * Real.sqrt 2 - 140)) ≠ 0 := by
    have h0 : momCReal * 2209 ≠ 0 := mul_ne_zero momCReal_pos.ne' (by norm_num)
    dsimp only [momCReal] at h0
    rwa [div_mul_cancel₀ _ (by norm_num)] at h0
  have hne : ∀ᶠ n : ℕ in atTop,
      (((1588 - 999 * Real.sqrt 2) * Real.sqrt (5 * Real.sqrt 2 - 7) +
        6 * (51 * Real.sqrt 2 - 28) * Real.sqrt (99 * Real.sqrt 2 - 140)) /
          (2209 * Real.sqrt (Real.pi * (n : ℝ))) * ((3 + 2 * Real.sqrt 2) / 2) ^ n) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn : 0 < Real.sqrt (Real.pi * (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hn))
    have hbase : 0 < (3 + 2 * Real.sqrt 2) / 2 := by positivity [Real.sqrt_nonneg 2]
    exact mul_ne_zero (div_ne_zero hC_ne (mul_ne_zero (by norm_num) hsn.ne')) (pow_pos hbase n).ne'
  have hlim1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hratio
  have hb_ne : (3 + 2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity [Real.sqrt_nonneg 2]
  have h2pow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop (𝓝 1) := by
    refine hlim1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn_ne : Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hn))).ne'
    dsimp only [Pi.div_apply]
    let C : ℝ := (1588 - 999 * Real.sqrt 2) * Real.sqrt (5 * Real.sqrt 2 - 7) +
      6 * (51 * Real.sqrt 2 - 28) * Real.sqrt (99 * Real.sqrt 2 - 140)
    change (C / (2209 * Real.sqrt (Real.pi * (n : ℝ))) * (3 + 2 * Real.sqrt 2) ^ n) /
      (C / (2209 * Real.sqrt (Real.pi * (n : ℝ))) * ((3 + 2 * Real.sqrt 2) / 2) ^ n) = 2 ^ n
    have hC_ne' : C ≠ 0 := hC_ne
    have hden_ne : 2209 * Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) hsn_ne
    have hpow_ne : (3 + 2 * Real.sqrt 2 : ℝ) ^ n ≠ 0 := pow_ne_zero n hb_ne
    rw [div_pow]
    field_simp [hC_ne', hden_ne, hpow_ne]
  have h2atTop : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop h2atTop 1 h2pow

end Papers.arxiv_2102_00445
