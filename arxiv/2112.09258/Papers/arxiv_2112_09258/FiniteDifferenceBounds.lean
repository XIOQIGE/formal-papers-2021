module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel B. Dubovski and Jeffrey Slepoi,
"Dual Approach as Empirical Reliability for Fractional Differential Equations",
arXiv:2112.09258 (v1), https://arxiv.org/abs/2112.09258 (published in Journal of Physics:
Conference Series 2099 (2021) 012004, DOI: 10.1088/174206596/2099/1/012004).
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2112_09258.FiniteDifferenceStencils

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Peano-Kernel Error Bounds and Asymptotic Consistency for Finite-Difference Stencils

This module establishes sharp quantitative Peano-kernel truncation error bounds via Taylor's
theorem with integral remainder, right-sided `Asymptotics.IsBigO` consistency as `h → 0⁺`, and
monomial saturation identities (`1/3`, `1/30`, `11/12`, `1/90`) for the six finite-difference
stencils of Sections 4.1 and 4.2 of Pavel B. Dubovski and Jeffrey Slepoi,
*"Dual Approach as Empirical Reliability for Fractional Differential Equations"*
(`arXiv:2112.09258v1`).

## Main declarations

* Sharp Peano-kernel truncation bounds (`0 < h`):
  `Papers.arxiv_2112_09258.abs_forwardDiff1ThreePt_sub_derivWithin_le`,
  `Papers.arxiv_2112_09258.abs_forwardDiff1ThreePt_sub_deriv_le`,
  `Papers.arxiv_2112_09258.abs_backwardDiff1ThreePt_sub_derivWithin_le`,
  `Papers.arxiv_2112_09258.abs_backwardDiff1ThreePt_sub_deriv_le`,
  `Papers.arxiv_2112_09258.abs_centralDiff1FivePt_sub_deriv_le_sq`,
  `Papers.arxiv_2112_09258.abs_centralDiff1FivePt_sub_deriv_le`,
  `Papers.arxiv_2112_09258.abs_forwardDiff2FourPt_sub_iteratedDerivWithin_two_le`,
  `Papers.arxiv_2112_09258.abs_forwardDiff2FourPt_sub_iteratedDeriv_two_le`,
  `Papers.arxiv_2112_09258.abs_backwardDiff2FourPt_sub_iteratedDerivWithin_two_le`,
  `Papers.arxiv_2112_09258.abs_backwardDiff2FourPt_sub_iteratedDeriv_two_le`,
  `Papers.arxiv_2112_09258.abs_centralDiff2FivePt_sub_iteratedDeriv_two_le`.
* Right-sided asymptotic consistency (`Asymptotics.IsBigO` on `nhdsWithin 0 (Set.Ioi 0)`):
  `Papers.arxiv_2112_09258.isBigO_forwardDiff1ThreePt_sub_deriv`,
  `Papers.arxiv_2112_09258.isBigO_centralDiff1FivePt_sub_deriv_sq`,
  `Papers.arxiv_2112_09258.isBigO_centralDiff1FivePt_sub_deriv_quartic`,
  `Papers.arxiv_2112_09258.isBigO_backwardDiff1ThreePt_sub_deriv`,
  `Papers.arxiv_2112_09258.isBigO_forwardDiff2FourPt_sub_iteratedDeriv_two`,
  `Papers.arxiv_2112_09258.isBigO_centralDiff2FivePt_sub_iteratedDeriv_two`,
  `Papers.arxiv_2112_09258.isBigO_backwardDiff2FourPt_sub_iteratedDeriv_two`.
* Monomial saturation witnesses (`h ≠ 0`):
  `Papers.arxiv_2112_09258.forwardDiff1ThreePt_cube_sub_deriv`,
  `Papers.arxiv_2112_09258.abs_forwardDiff1ThreePt_cube_sub_deriv_zero`,
  `Papers.arxiv_2112_09258.backwardDiff1ThreePt_cube_sub_deriv`,
  `Papers.arxiv_2112_09258.abs_backwardDiff1ThreePt_cube_sub_deriv_zero`,
  `Papers.arxiv_2112_09258.centralDiff1FivePt_pow_five_sub_deriv_zero`,
  `Papers.arxiv_2112_09258.abs_centralDiff1FivePt_pow_five_sub_deriv_zero`,
  `Papers.arxiv_2112_09258.forwardDiff2FourPt_pow_four_sub_iteratedDeriv_two`,
  `Papers.arxiv_2112_09258.abs_forwardDiff2FourPt_pow_four_sub_iteratedDeriv_two_zero`,
  `Papers.arxiv_2112_09258.backwardDiff2FourPt_pow_four_sub_iteratedDeriv_two`,
  `Papers.arxiv_2112_09258.abs_backwardDiff2FourPt_pow_four_sub_iteratedDeriv_two_zero`,
  `Papers.arxiv_2112_09258.centralDiff2FivePt_pow_six_sub_iteratedDeriv_two_zero`,
  `Papers.arxiv_2112_09258.abs_centralDiff2FivePt_pow_six_sub_iteratedDeriv_two_zero`.

## Source correspondence

`Dubovski-Slepoi.Reliability_-_Copy.tex` (`arXiv:2112.09258v1`),
Section 4:
* Section 4.1:
  `Papers.arxiv_2112_09258.abs_forwardDiff1ThreePt_sub_deriv_le`,
  `Papers.arxiv_2112_09258.isBigO_forwardDiff1ThreePt_sub_deriv`,
  `Papers.arxiv_2112_09258.abs_centralDiff1FivePt_sub_deriv_le_sq`,
  `Papers.arxiv_2112_09258.abs_centralDiff1FivePt_sub_deriv_le`,
  `Papers.arxiv_2112_09258.isBigO_centralDiff1FivePt_sub_deriv_sq`,
  `Papers.arxiv_2112_09258.isBigO_centralDiff1FivePt_sub_deriv_quartic`,
  `Papers.arxiv_2112_09258.abs_backwardDiff1ThreePt_sub_deriv_le`,
  `Papers.arxiv_2112_09258.isBigO_backwardDiff1ThreePt_sub_deriv`.
* Section 4.2:
  `Papers.arxiv_2112_09258.abs_forwardDiff2FourPt_sub_iteratedDeriv_two_le`,
  `Papers.arxiv_2112_09258.isBigO_forwardDiff2FourPt_sub_iteratedDeriv_two`,
  `Papers.arxiv_2112_09258.abs_centralDiff2FivePt_sub_iteratedDeriv_two_le`,
  `Papers.arxiv_2112_09258.isBigO_centralDiff2FivePt_sub_iteratedDeriv_two`,
  `Papers.arxiv_2112_09258.abs_backwardDiff2FourPt_sub_iteratedDeriv_two_le`,
  `Papers.arxiv_2112_09258.isBigO_backwardDiff2FourPt_sub_iteratedDeriv_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology Pointwise ContDiff

namespace Papers.arxiv_2112_09258

/-! ### 1. Sharp Quantitative Peano-Kernel Error Bounds (`0 < h`) -/

section PeanoKernelErrorBounds

private lemma monomial_has_deriv_aux (y c : ℝ) (n : ℕ) :
    HasDerivAt (fun z : ℝ ↦ (c - z) ^ (n + 1)) (-(((n + 1 : ℕ) : ℝ) * (c - y) ^ n)) y := by
  have hd := ((hasDerivAt_const y c).sub (hasDerivAt_id y)).pow (n + 1)
  refine hd.congr_deriv ?_
  dsimp only [Pi.sub_apply, id_eq]
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

private lemma neg_Icc_eq (a b : ℝ) : -Set.Icc a b = Set.Icc (-b) (-a) := by
  ext y
  simp only [Set.mem_neg, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

private lemma iteratedDerivWithin_subset_eq {u : ℝ → ℝ} {s t : Set ℝ} {k : ℕ} {z : ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hu : ContDiffOn ℝ k u t) (hz : z ∈ s) :
    iteratedDerivWithin k u s z = iteratedDerivWithin k u t z := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hst hs ht hu hz]

/-- Taylor expansion around `x ∈ Set.Icc a b` (`a < b`) expressing `u t` in terms of
`iteratedDerivWithin k u (Set.Icc a b) x` (`k ≤ n`) and the integral remainder over `x..t`. -/
private lemma eval_eq_taylor_sum_add_integral_within {u : ℝ → ℝ} {a b x t : ℝ} {n : ℕ}
    (hab : a < b) (hu : ContDiffOn ℝ (n + 1 : ℕ) u (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    u t = (∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k u (Set.Icc a b) x) * (t - x) ^ k) +
      ∫ y in x..t,
        ((t - y) ^ n / (n.factorial : ℝ)) * iteratedDerivWithin (n + 1) u (Set.Icc a b) y := by
  have hs_uniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  rcases eq_or_ne x t with rfl | hxt
  · rw [Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedDerivWithin_zero, sub_self, pow_zero, mul_one, intervalIntegral.integral_same,
      add_zero]
    have hzero : ∑ k ∈ Finset.range n,
        (((k + 1).factorial : ℝ)⁻¹ * iteratedDerivWithin (k + 1) u (Set.Icc a b) x) *
          (0 : ℝ) ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hzero, zero_add]
  · have hsub : Set.uIcc x t ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx ht
    have hu_sub : UniqueDiffOn ℝ (Set.uIcc x t) := uniqueDiffOn_uIcc hxt
    have hrem := taylor_integral_remainder (f := u) (x := t) (x₀ := x) (n := n) (hu.mono hsub)
    have htay : taylorWithinEval u n (Set.uIcc x t) x t =
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k u (Set.Icc a b) x) * (t - x) ^ k := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : ℕ∞ω) ≤ (n + 1 : ℕ) := by
        norm_cast; exact (Finset.mem_range.mp hk).le
      rw [smul_eq_mul, iteratedDerivWithin_subset_eq hsub hu_sub hs_uniq
        (hu.of_le hk_le) Set.left_mem_uIcc]
      ring
    have hint : (∫ y in x..t,
          ((t - y) ^ n / (n.factorial : ℝ)) • iteratedDerivWithin (n + 1) u (Set.uIcc x t) y) =
        ∫ y in x..t,
          ((t - y) ^ n / (n.factorial : ℝ)) * iteratedDerivWithin (n + 1) u (Set.Icc a b) y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [smul_eq_mul, iteratedDerivWithin_subset_eq hsub hu_sub hs_uniq hu hy]
    linarith

private lemma eval_eq_taylor2_within {u : ℝ → ℝ} {a b x t : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    u t = u x + derivWithin u (Set.Icc a b) x * (t - x) +
        iteratedDerivWithin 2 u (Set.Icc a b) x / 2 * (t - x) ^ 2 +
      ∫ y in x..t, ((t - y) ^ 2 / 2) * iteratedDerivWithin 3 u (Set.Icc a b) y := by
  have h := eval_eq_taylor_sum_add_integral_within (n := 2) hab hu hx ht
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma eval_eq_taylor3_within {u : ℝ → ℝ} {a b x t : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 4 u (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    u t = u x + derivWithin u (Set.Icc a b) x * (t - x) +
        iteratedDerivWithin 2 u (Set.Icc a b) x / 2 * (t - x) ^ 2 +
        iteratedDerivWithin 3 u (Set.Icc a b) x / 6 * (t - x) ^ 3 +
      ∫ y in x..t, ((t - y) ^ 3 / 6) * iteratedDerivWithin 4 u (Set.Icc a b) y := by
  have h := eval_eq_taylor_sum_add_integral_within (n := 3) hab hu hx ht
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma eval_eq_taylor4_within {u : ℝ → ℝ} {a b x t : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 5 u (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    u t = u x + derivWithin u (Set.Icc a b) x * (t - x) +
        iteratedDerivWithin 2 u (Set.Icc a b) x / 2 * (t - x) ^ 2 +
        iteratedDerivWithin 3 u (Set.Icc a b) x / 6 * (t - x) ^ 3 +
        iteratedDerivWithin 4 u (Set.Icc a b) x / 24 * (t - x) ^ 4 +
      ∫ y in x..t, ((t - y) ^ 4 / 24) * iteratedDerivWithin 5 u (Set.Icc a b) y := by
  have h := eval_eq_taylor_sum_add_integral_within (n := 4) hab hu hx ht
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma eval_eq_taylor5_within {u : ℝ → ℝ} {a b x t : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 6 u (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    u t = u x + derivWithin u (Set.Icc a b) x * (t - x) +
        iteratedDerivWithin 2 u (Set.Icc a b) x / 2 * (t - x) ^ 2 +
        iteratedDerivWithin 3 u (Set.Icc a b) x / 6 * (t - x) ^ 3 +
        iteratedDerivWithin 4 u (Set.Icc a b) x / 24 * (t - x) ^ 4 +
        iteratedDerivWithin 5 u (Set.Icc a b) x / 120 * (t - x) ^ 5 +
      ∫ y in x..t, ((t - y) ^ 5 / 120) * iteratedDerivWithin 6 u (Set.Icc a b) y := by
  have h := eval_eq_taylor_sum_add_integral_within (n := 5) hab hu hx ht
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Sharp bound on the integral of a nonpositive polynomial Peano kernel `K` against a bounded
function `g` on `[p, q]`, evaluated via an explicit antiderivative `F` of `-K`. -/
private lemma abs_integral_mul_le_of_nonpos {K g : ℝ → ℝ} {p q M : ℝ} (F : ℝ → ℝ) (hpq : p ≤ q)
    (hK_cont : Continuous K) (hK_nonpos : ∀ y ∈ Set.Icc p q, K y ≤ 0)
    (hF : ∀ y, HasDerivAt F (-K y) y)
    (hg_bd : ∀ y ∈ Set.Ioo p q, |g y| ≤ M) :
    |∫ y in p..q, K y * g y| ≤ M * (F q - F p) := by
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · simp
  have hae : ∀ᵐ y ∂MeasureTheory.volume, y ∈ Set.Ioc p q →
      ‖K y * g y‖ ≤ M * (-K y) := by
    filter_upwards [MeasureTheory.volume.ae_ne q] with y hyq hy
    have hy_oo : y ∈ Set.Ioo p q := ⟨hy.1, lt_of_le_of_ne hy.2 hyq⟩
    have hKy : K y ≤ 0 := hK_nonpos y ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hKy, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bd y hy_oo) (neg_nonneg.mpr hKy)
  have hbound_int : IntervalIntegrable (fun y ↦ M * (-K y)) MeasureTheory.volume p q :=
    (continuous_const.mul hK_cont.neg).intervalIntegrable p q
  have hle := intervalIntegral.norm_integral_le_of_norm_le hpq hae hbound_int
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
      (hK_cont.neg.intervalIntegrable p q)] at hle
  exact hle

/-- Unified two-step nonpositive Peano-kernel bound on `[x, x + 2 * h]` whenever `c₁ ≤ 2 ^ n`. -/
private lemma abs_two_step_peano_le {g : ℝ → ℝ} {h x M c₁ : ℝ} {n : ℕ}
    (hh : 0 < h) (hc : c₁ ≤ 2 ^ n)
    (hg_cont : ContinuousOn g (Set.Icc x (x + 2 * h)))
    (hg_bd : ∀ y ∈ Set.Ioo x (x + 2 * h), |g y| ≤ M) :
    |c₁ * (∫ y in x..(x + h), ((x + h - y) ^ n / (n.factorial : ℝ)) * g y) -
      ∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y| ≤
      M * ((2 ^ (n + 1) - c₁) * h ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  set sr := Set.Icc x (x + 2 * h)
  have hx_mem : x ∈ sr := ⟨le_rfl, by linarith⟩
  have hx1_mem : x + h ∈ sr := ⟨by linarith, by linarith⟩
  have hx2_mem : x + 2 * h ∈ sr := ⟨by linarith, le_rfl⟩
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := hfac_pos.ne'
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hsplit : (∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y) =
      (∫ y in x..(x + h), ((x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y) +
        ∫ y in (x + h)..(x + 2 * h), ((x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y := by
    have hf : ContinuousOn (fun y ↦ ((x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y) sr :=
      (((continuousOn_const.sub continuousOn_id).pow n).div_const _).mul hg_cont
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.mono (Set.uIcc_subset_Icc hx_mem hx1_mem)).intervalIntegrable
      (hf.mono (Set.uIcc_subset_Icc hx1_mem hx2_mem)).intervalIntegrable).symm
  have hcomb : c₁ * (∫ y in x..(x + h), ((x + h - y) ^ n / (n.factorial : ℝ)) * g y) -
        (∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y) =
      (∫ y in x..(x + h),
        (c₁ * ((x + h - y) ^ n / (n.factorial : ℝ)) -
          (x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y) +
        ∫ y in (x + h)..(x + 2 * h), (-((x + 2 * h - y) ^ n / (n.factorial : ℝ))) * g y := by
    have hi1 : IntervalIntegrable (fun y ↦ ((x + h - y) ^ n / (n.factorial : ℝ)) * g y)
        MeasureTheory.volume x (x + h) :=
      ((((continuousOn_const.sub continuousOn_id).pow n).div_const _).mul
        (hg_cont.mono (Set.uIcc_subset_Icc hx_mem hx1_mem))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y ↦ ((x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y)
        MeasureTheory.volume x (x + h) :=
      ((((continuousOn_const.sub continuousOn_id).pow n).div_const _).mul
        (hg_cont.mono (Set.uIcc_subset_Icc hx_mem hx1_mem))).intervalIntegrable
    rw [hsplit, sub_add_eq_sub_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi1.const_mul c₁) hi2,
      show (∫ y in (x + h)..(x + 2 * h), (-((x + 2 * h - y) ^ n / (n.factorial : ℝ))) * g y) =
        -∫ y in (x + h)..(x + 2 * h), ((x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y by
        simp only [neg_mul, intervalIntegral.integral_neg],
      sub_eq_add_neg]
    congr 1
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hb1 : |∫ y in x..(x + h),
        (c₁ * ((x + h - y) ^ n / (n.factorial : ℝ)) -
          (x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y| ≤
      M * ((2 ^ (n + 1) - 1 - c₁) * h ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    refine (abs_integral_mul_le_of_nonpos
      (fun z ↦ (c₁ * (x + h - z) ^ (n + 1) - (x + 2 * h - z) ^ (n + 1)) /
        ((n + 1).factorial : ℝ))
      (by linarith) (by fun_prop)
      (fun y hy ↦ ?_) (fun y ↦ ?_)
      (fun y hy ↦ hg_bd y ⟨hy.1, hy.2.trans (by linarith)⟩)).trans_eq ?_
    · have h1 : 0 ≤ x + h - y := by linarith [hy.2]
      have h2 : 2 * (x + h - y) ≤ x + 2 * h - y := by linarith [hy.1]
      have hpow1 : c₁ * (x + h - y) ^ n ≤ 2 ^ n * (x + h - y) ^ n :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg h1 n)
      have hpow2 : (2 * (x + h - y)) ^ n ≤ (x + 2 * h - y) ^ n :=
        pow_le_pow_left₀ (by positivity) h2 n
      rw [mul_pow] at hpow2
      have hnum : c₁ * (x + h - y) ^ n - (x + 2 * h - y) ^ n ≤ 0 := by linarith
      rw [show c₁ * ((x + h - y) ^ n / (n.factorial : ℝ)) -
            (x + 2 * h - y) ^ n / (n.factorial : ℝ) =
          (c₁ * (x + h - y) ^ n - (x + 2 * h - y) ^ n) / (n.factorial : ℝ) by ring]
      exact div_nonpos_of_nonpos_of_nonneg hnum hfac_pos.le
    · have hd1 := (monomial_has_deriv_aux y (x + h) n).const_mul c₁
      have hd2 := monomial_has_deriv_aux y (x + 2 * h) n
      refine ((hd1.sub hd2).div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hfac_ne, hn1_ne]
      ring
    · rw [show x + h - (x + h) = 0 by ring, zero_pow (Nat.succ_ne_zero n),
        show x + 2 * h - (x + h) = h by ring, show x + h - x = h by ring,
        show x + 2 * h - x = 2 * h by ring, mul_pow]
      ring
  have hb2 : |∫ y in (x + h)..(x + 2 * h),
        (-((x + 2 * h - y) ^ n / (n.factorial : ℝ))) * g y| ≤
      M * (h ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    refine (abs_integral_mul_le_of_nonpos
      (fun z ↦ -(x + 2 * h - z) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (by linarith) (by fun_prop)
      (fun y hy ↦ neg_nonpos.mpr <| div_nonneg (pow_nonneg (by linarith [hy.2]) n) hfac_pos.le)
      (fun y ↦ ?_)
      (fun y hy ↦ hg_bd y ⟨(by linarith : x < x + h).trans hy.1, hy.2⟩)).trans_eq ?_
    · refine ((monomial_has_deriv_aux y (x + 2 * h) n).neg.div_const
        ((n + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hfac_ne, hn1_ne]
    · rw [show x + 2 * h - (x + 2 * h) = 0 by ring, zero_pow (Nat.succ_ne_zero n),
        show x + 2 * h - (x + h) = h by ring]
      ring
  rw [hcomb]
  calc _ ≤ |∫ y in x..(x + h),
          (c₁ * ((x + h - y) ^ n / (n.factorial : ℝ)) -
            (x + 2 * h - y) ^ n / (n.factorial : ℝ)) * g y| +
        |∫ y in (x + h)..(x + 2 * h), (-((x + 2 * h - y) ^ n / (n.factorial : ℝ))) * g y| :=
        abs_add_le _ _
    _ ≤ M * ((2 ^ (n + 1) - 1 - c₁) * h ^ (n + 1) / ((n + 1).factorial : ℝ)) +
          M * (h ^ (n + 1) / ((n + 1).factorial : ℝ)) := add_le_add hb1 hb2
    _ = M * ((2 ^ (n + 1) - c₁) * h ^ (n + 1) / ((n + 1).factorial : ℝ)) := by ring

/-- Closed-interval sharp Peano-kernel error bound for `forwardDiff1ThreePt`
in terms of `derivWithin` and `iteratedDerivWithin` on `Set.Icc x (x + 2 * h)`. -/
theorem abs_forwardDiff1ThreePt_sub_derivWithin_le {u : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h)
    (hu : ContDiffOn ℝ 3 u (Set.Icc x (x + 2 * h)))
    (hM : ∀ y ∈ Set.Ioo x (x + 2 * h),
      |iteratedDerivWithin 3 u (Set.Icc x (x + 2 * h)) y| ≤ M) :
    |forwardDiff1ThreePt u h x - derivWithin u (Set.Icc x (x + 2 * h)) x| ≤ M / 3 * h ^ 2 := by
  set s := Set.Icc x (x + 2 * h)
  set g := iteratedDerivWithin 3 u s
  have hab : x < x + 2 * h := by linarith
  have hg_cont : ContinuousOn g s :=
    hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have ht1 := eval_eq_taylor2_within (t := x + h) hab hu ⟨le_rfl, by linarith⟩
    ⟨by linarith, by linarith⟩
  have ht2 := eval_eq_taylor2_within (t := x + 2 * h) hab hu ⟨le_rfl, by linarith⟩
    ⟨by linarith, le_rfl⟩
  have herr : forwardDiff1ThreePt u h x - derivWithin u s x =
      (4 * (∫ y in x..(x + h), ((x + h - y) ^ 2 / 2) * g y) -
        ∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ 2 / 2) * g y) / (2 * h) := by
    rw [forwardDiff1ThreePt_def, div_sub' (mul_ne_zero two_ne_zero hh.ne'), ht1, ht2]
    congr 1; ring
  have hpeano := abs_two_step_peano_le (n := 2) (c₁ := 4) hh (by norm_num) hg_cont hM
  norm_num [Nat.factorial] at hpeano
  rw [herr, abs_div, abs_of_pos (by positivity : 0 < 2 * h), div_le_iff₀ (by positivity)]
  linarith

/-- Sharp quantitative Peano-kernel error bound for `forwardDiff1ThreePt`:
if `u` is `C^3` at every point of `Set.Icc x (x + 2 * h)` (`0 < h`) with
`|iteratedDeriv 3 u y| ≤ M` on `Set.Icc x (x + 2 * h)`, then
`|forwardDiff1ThreePt u h x - deriv u x| ≤ M / 3 * h ^ 2`. -/
theorem abs_forwardDiff1ThreePt_sub_deriv_le {u : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h)
    (hu : ∀ y ∈ Set.Icc x (x + 2 * h), ContDiffAt ℝ 3 u y)
    (hM : ∀ y ∈ Set.Icc x (x + 2 * h), |iteratedDeriv 3 u y| ≤ M) :
    |forwardDiff1ThreePt u h x - deriv u x| ≤ M / 3 * h ^ 2 := by
  set s := Set.Icc x (x + 2 * h)
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hx_mem : x ∈ s := ⟨le_rfl, by linarith⟩
  have hderiv : derivWithin u s x = deriv u x := by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_iteratedDeriv hs_uniq ((hu x hx_mem).of_le (by norm_num)) hx_mem
  rw [← hderiv]
  refine abs_forwardDiff1ThreePt_sub_derivWithin_le hh (fun y hy ↦ (hu y hy).contDiffWithinAt)
    fun y hy ↦ ?_
  have hy_mem : y ∈ s := Set.Ioo_subset_Icc_self hy
  rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq (hu y hy_mem) hy_mem]
  exact hM y hy_mem

/-- Closed-interval sharp Peano-kernel error bound for `backwardDiff1ThreePt`
in terms of `derivWithin` and `iteratedDerivWithin` on `Set.Icc (x - 2 * h) x`. -/
theorem abs_backwardDiff1ThreePt_sub_derivWithin_le {u : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h)
    (hu : ContDiffOn ℝ 3 u (Set.Icc (x - 2 * h) x))
    (hM : ∀ y ∈ Set.Ioo (x - 2 * h) x,
      |iteratedDerivWithin 3 u (Set.Icc (x - 2 * h) x) y| ≤ M) :
    |backwardDiff1ThreePt u h x - derivWithin u (Set.Icc (x - 2 * h) x) x| ≤ M / 3 * h ^ 2 := by
  set sf := Set.Icc (-x) (-x + 2 * h)
  have hneg_sf : -sf = Set.Icc (x - 2 * h) x := by rw [neg_Icc_eq]; congr 1 <;> ring
  have hmaps : Set.MapsTo Neg.neg sf (Set.Icc (x - 2 * h) x) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hv_cd : ContDiffOn ℝ 3 (fun t ↦ u (-t)) sf := hu.comp contDiff_neg.contDiffOn hmaps
  have h1 : derivWithin (fun t ↦ u (-t)) sf (-x) = -derivWithin u (Set.Icc (x - 2 * h) x) x := by
    rw [← iteratedDerivWithin_one, iteratedDerivWithin_comp_neg, hneg_sf, neg_neg, pow_one,
      neg_one_smul, iteratedDerivWithin_one]
  have hfwd := abs_forwardDiff1ThreePt_sub_derivWithin_le hh hv_cd fun y hy ↦ by
    rw [iteratedDerivWithin_comp_neg, hneg_sf, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    exact hM (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [backwardDiff1ThreePt_eq_neg_forwardDiff1ThreePt,
    show -forwardDiff1ThreePt (fun t ↦ u (-t)) h (-x) - derivWithin u (Set.Icc (x - 2 * h) x) x =
      -(forwardDiff1ThreePt (fun t ↦ u (-t)) h (-x) - derivWithin (fun t ↦ u (-t)) sf (-x)) by
      rw [h1]; ring,
    abs_neg]
  exact hfwd

/-- Sharp quantitative Peano-kernel error bound for `backwardDiff1ThreePt`:
if `u` is `C^3` at every point of `Set.Icc (x - 2 * h) x` (`0 < h`) with
`|iteratedDeriv 3 u y| ≤ M` on `Set.Icc (x - 2 * h) x`, then
`|backwardDiff1ThreePt u h x - deriv u x| ≤ M / 3 * h ^ 2`. -/
theorem abs_backwardDiff1ThreePt_sub_deriv_le {u : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h)
    (hu : ∀ y ∈ Set.Icc (x - 2 * h) x, ContDiffAt ℝ 3 u y)
    (hM : ∀ y ∈ Set.Icc (x - 2 * h) x, |iteratedDeriv 3 u y| ≤ M) :
    |backwardDiff1ThreePt u h x - deriv u x| ≤ M / 3 * h ^ 2 := by
  set s := Set.Icc (x - 2 * h) x
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hx_mem : x ∈ s := ⟨by linarith, le_rfl⟩
  have hderiv : derivWithin u s x = deriv u x := by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_iteratedDeriv hs_uniq ((hu x hx_mem).of_le (by norm_num)) hx_mem
  rw [← hderiv]
  refine abs_backwardDiff1ThreePt_sub_derivWithin_le hh (fun y hy ↦ (hu y hy).contDiffWithinAt)
    fun y hy ↦ ?_
  have hy_mem : y ∈ s := Set.Ioo_subset_Icc_self hy
  rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq (hu y hy_mem) hy_mem]
  exact hM y hy_mem

private lemma iteratedDerivWithin_symm_center_eq {u : ℝ → ℝ} {h x : ℝ} {j k : ℕ}
    (hh : 0 < h) (hjk : (j : ℕ∞ω) ≤ k) (hu : ContDiffOn ℝ k u (Set.Icc (x - 2 * h) (x + 2 * h))) :
    iteratedDerivWithin j u (Set.Icc (x - 2 * h) (x + 2 * h)) x = iteratedDeriv j u x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    ((hu.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le hjk)
    ⟨by linarith, by linarith⟩

private lemma abs_iteratedDerivWithin_symm_Ioo_le {u : ℝ → ℝ} {h x M : ℝ} {k : ℕ} (hh : 0 < h)
    (hu : ContDiffOn ℝ k u (Set.Icc (x - 2 * h) (x + 2 * h)))
    (hM : ∀ y ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv k u y| ≤ M) :
    ∀ y ∈ Set.Ioo (x - 2 * h) (x + 2 * h),
      |iteratedDerivWithin k u (Set.Icc (x - 2 * h) (x + 2 * h)) y| ≤ M := fun y hy ↦ by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    (hu.contDiffAt (Icc_mem_nhds hy.1 hy.2)) (Set.Ioo_subset_Icc_self hy)]
  exact hM y (Set.Ioo_subset_Icc_self hy)

/-- Explicit `O(h^2)` truncation error bound for `centralDiff1FivePt` under
`C^3` regularity on `Set.Icc (x - 2 * h) (x + 2 * h)` (`0 < h`):
`|centralDiff1FivePt u h x - deriv u x| ≤ 4 / 9 * M * h ^ 2`. -/
theorem abs_centralDiff1FivePt_sub_deriv_le_sq {u : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h)
    (hu : ContDiffOn ℝ 3 u (Set.Icc (x - 2 * h) (x + 2 * h)))
    (hM : ∀ y ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 3 u y| ≤ M) :
    |centralDiff1FivePt u h x - deriv u x| ≤ 4 / 9 * M * h ^ 2 := by
  set s := Set.Icc (x - 2 * h) (x + 2 * h)
  set g := iteratedDerivWithin 3 u s
  have hab : x - 2 * h < x + 2 * h := by linarith
  have hx_mem : x ∈ s := ⟨by linarith, by linarith⟩
  have hderiv : derivWithin u s x = deriv u x := by
    simpa using iteratedDerivWithin_symm_center_eq (j := 1) (k := 3) hh (by norm_num) hu
  have hg_bd := abs_iteratedDerivWithin_symm_Ioo_le hh hu hM
  have hrem_pos : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 2 * h →
      |∫ y in x..(x + δ), ((x + δ - y) ^ 2 / 2) * g y| ≤ M * δ ^ 3 / 6 := fun δ hδ0 hδ2 ↦ by
    rw [show (∫ y in x..(x + δ), ((x + δ - y) ^ 2 / 2) * g y) =
        -∫ y in x..(x + δ), (-((x + δ - y) ^ 2 / 2)) * g y by
      simp only [neg_mul, intervalIntegral.integral_neg, neg_neg], abs_neg]
    refine (abs_integral_mul_le_of_nonpos (fun z ↦ -(x + δ - z) ^ 3 / 6)
      (by linarith) (by fun_prop) (fun _ _ ↦ neg_nonpos.mpr (by positivity))
      (fun y ↦ ((monomial_has_deriv_aux y (x + δ) 2).neg.div_const 6).congr_deriv (by ring))
      (fun y hy ↦ hg_bd y ⟨by linarith [hy.1], by linarith [hy.2]⟩)).trans_eq (by ring)
  have hrem_neg : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 2 * h →
      |∫ y in x..(x - δ), ((x - δ - y) ^ 2 / 2) * g y| ≤ M * δ ^ 3 / 6 := fun δ hδ0 hδ2 ↦ by
    rw [intervalIntegral.integral_symm, abs_neg,
      show (∫ y in (x - δ)..x, ((x - δ - y) ^ 2 / 2) * g y) =
        -∫ y in (x - δ)..x, (-((x - δ - y) ^ 2 / 2)) * g y by
      simp only [neg_mul, intervalIntegral.integral_neg, neg_neg], abs_neg]
    refine (abs_integral_mul_le_of_nonpos (fun z ↦ -(x - δ - z) ^ 3 / 6)
      (by linarith) (by fun_prop) (fun _ _ ↦ neg_nonpos.mpr (by positivity))
      (fun y ↦ ((monomial_has_deriv_aux y (x - δ) 2).neg.div_const 6).congr_deriv (by ring))
      (fun y hy ↦ hg_bd y ⟨by linarith [hy.1], by linarith [hy.2]⟩)).trans_eq (by ring)
  have ht2p := eval_eq_taylor2_within (t := x + 2 * h) hab hu hx_mem ⟨by linarith, le_rfl⟩
  have ht1p := eval_eq_taylor2_within (t := x + h) hab hu hx_mem ⟨by linarith, by linarith⟩
  have ht1m := eval_eq_taylor2_within (t := x - h) hab hu hx_mem ⟨by linarith, by linarith⟩
  have ht2m := eval_eq_taylor2_within (t := x - 2 * h) hab hu hx_mem ⟨le_rfl, by linarith⟩
  have herr : centralDiff1FivePt u h x - deriv u x =
      (-(∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ 2 / 2) * g y) +
        8 * (∫ y in x..(x + h), ((x + h - y) ^ 2 / 2) * g y) -
        8 * (∫ y in x..(x - h), ((x - h - y) ^ 2 / 2) * g y) +
        (∫ y in x..(x - 2 * h), ((x - 2 * h - y) ^ 2 / 2) * g y)) / (12 * h) := by
    rw [← hderiv, centralDiff1FivePt_def, div_sub' (mul_ne_zero (by norm_num) hh.ne'),
      ht2p, ht1p, ht1m, ht2m]
    congr 1; ring
  have hb2p := hrem_pos (2 * h) (by positivity) le_rfl
  have hb1p := hrem_pos h hh.le (by linarith)
  have hb1m := hrem_neg h hh.le (by linarith)
  have hb2m := hrem_neg (2 * h) (by positivity) le_rfl
  rw [herr, abs_div, abs_of_pos (by positivity : 0 < 12 * h), div_le_iff₀ (by positivity)]
  have htri : ∀ a₁ a₂ a₃ a₄ : ℝ,
      |-a₁ + 8 * a₂ - 8 * a₃ + a₄| ≤ |a₁| + 8 * |a₂| + 8 * |a₃| + |a₄| := fun a₁ a₂ a₃ a₄ ↦ by
    have h1 := abs_add_le (-a₁ + 8 * a₂ - 8 * a₃) a₄
    have h2 := abs_sub (-a₁ + 8 * a₂) (8 * a₃)
    have h3 := abs_add_le (-a₁) (8 * a₂)
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h2
    linarith
  linarith [htri (∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ 2 / 2) * g y)
    (∫ y in x..(x + h), ((x + h - y) ^ 2 / 2) * g y)
    (∫ y in x..(x - h), ((x - h - y) ^ 2 / 2) * g y)
    (∫ y in x..(x - 2 * h), ((x - 2 * h - y) ^ 2 / 2) * g y)]

/-- Sharp fourth-order Peano-kernel error bound for `centralDiff1FivePt`:
if `u` is `C^5` on `Set.Icc (x - 2 * h) (x + 2 * h)` (`0 < h`) with
`|iteratedDeriv 5 u y| ≤ M` on `Set.Icc (x - 2 * h) (x + 2 * h)`, then
`|centralDiff1FivePt u h x - deriv u x| ≤ M / 30 * h ^ 4`. -/
theorem abs_centralDiff1FivePt_sub_deriv_le {u : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h)
    (hu : ContDiffOn ℝ 5 u (Set.Icc (x - 2 * h) (x + 2 * h)))
    (hM : ∀ y ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 5 u y| ≤ M) :
    |centralDiff1FivePt u h x - deriv u x| ≤ M / 30 * h ^ 4 := by
  set s := Set.Icc (x - 2 * h) (x + 2 * h)
  set g := iteratedDerivWithin 5 u s
  have hab : x - 2 * h < x + 2 * h := by linarith
  have hg_cont : ContinuousOn g s :=
    hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hx_mem : x ∈ s := ⟨by linarith, by linarith⟩
  have hderiv : derivWithin u s x = deriv u x := by
    simpa using iteratedDerivWithin_symm_center_eq (j := 1) (k := 5) hh (by norm_num) hu
  have hg_bd := abs_iteratedDerivWithin_symm_Ioo_le hh hu hM
  have ht2p := eval_eq_taylor4_within (t := x + 2 * h) hab hu hx_mem ⟨by linarith, le_rfl⟩
  have ht1p := eval_eq_taylor4_within (t := x + h) hab hu hx_mem ⟨by linarith, by linarith⟩
  have ht1m := eval_eq_taylor4_within (t := x - h) hab hu hx_mem ⟨by linarith, by linarith⟩
  have ht2m := eval_eq_taylor4_within (t := x - 2 * h) hab hu hx_mem ⟨le_rfl, by linarith⟩
  have hright := abs_two_step_peano_le (n := 4) (c₁ := 8) hh (by norm_num)
    (hg_cont.mono (fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩))
    (fun y hy ↦ hg_bd y ⟨by linarith [hy.1], hy.2⟩)
  have hleft := abs_two_step_peano_le (g := fun z ↦ g (-z)) (x := -x) (n := 4) (c₁ := 8)
    hh (by norm_num)
    (hg_cont.comp continuousOn_neg (fun z hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩))
    (fun z hz ↦ hg_bd (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩)
  norm_num [Nat.factorial] at hright hleft
  have hleft_chg : ∀ δ : ℝ,
      (∫ y in x..(x - δ), ((x - δ - y) ^ 4 / 24) * g y) =
        -∫ z in (-x)..(-x + δ), ((-x + δ - z) ^ 4 / 24) * g (-z) := fun δ ↦ by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun y ↦ ((x - δ - y) ^ 4 / 24) * g y) (a := -x) (b := -x + δ)
    simp only [neg_neg, show -(-x + δ) = x - δ by ring] at hcomp
    rw [intervalIntegral.integral_symm, ← hcomp]
    congr 1
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  have herr : centralDiff1FivePt u h x - deriv u x =
      ((8 * (∫ y in x..(x + h), ((x + h - y) ^ 4 / 24) * g y) -
          ∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ 4 / 24) * g y) +
        (8 * (∫ z in (-x)..(-x + h), ((-x + h - z) ^ 4 / 24) * g (-z)) -
          ∫ z in (-x)..(-x + 2 * h), ((-x + 2 * h - z) ^ 4 / 24) * g (-z))) / (12 * h) := by
    rw [← hderiv, centralDiff1FivePt_def, div_sub' (mul_ne_zero (by norm_num) hh.ne'),
      ht2p, ht1p, ht1m, ht2m, hleft_chg h, hleft_chg (2 * h)]
    congr 1; ring
  rw [herr, abs_div, abs_of_pos (by positivity : 0 < 12 * h), div_le_iff₀ (by positivity)]
  linarith [abs_add_le
    (8 * (∫ y in x..(x + h), ((x + h - y) ^ 4 / 24) * g y) -
      ∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ 4 / 24) * g y)
    (8 * (∫ z in (-x)..(-x + h), ((-x + h - z) ^ 4 / 24) * g (-z)) -
      ∫ z in (-x)..(-x + 2 * h), ((-x + 2 * h - z) ^ 4 / 24) * g (-z))]

/-- Closed-interval sharp Peano-kernel error bound for `forwardDiff2FourPt`
in terms of `iteratedDerivWithin` on `Set.Icc x (x + 3 * h)`. -/
theorem abs_forwardDiff2FourPt_sub_iteratedDerivWithin_two_le {u : ℝ → ℝ} {h x M : ℝ}
    (hh : 0 < h) (hu : ContDiffOn ℝ 4 u (Set.Icc x (x + 3 * h)))
    (hM : ∀ y ∈ Set.Ioo x (x + 3 * h),
      |iteratedDerivWithin 4 u (Set.Icc x (x + 3 * h)) y| ≤ M) :
    |forwardDiff2FourPt u h x - iteratedDerivWithin 2 u (Set.Icc x (x + 3 * h)) x| ≤
      11 / 12 * M * h ^ 2 := by
  set s := Set.Icc x (x + 3 * h)
  set g := iteratedDerivWithin 4 u s
  have hab : x < x + 3 * h := by linarith
  have hg_cont : ContinuousOn g s :=
    hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hx_mem : x ∈ s := ⟨le_rfl, by linarith⟩
  have hx1_mem : x + h ∈ s := ⟨by linarith, by linarith⟩
  have hx2_mem' : x + 2 * h ∈ s := ⟨by linarith, by linarith⟩
  have hx3_mem : x + 3 * h ∈ s := ⟨by linarith, le_rfl⟩
  have ht1 := eval_eq_taylor3_within hab hu hx_mem hx1_mem
  have ht2 := eval_eq_taylor3_within hab hu hx_mem hx2_mem'
  have ht3 := eval_eq_taylor3_within hab hu hx_mem hx3_mem
  have hf3 : ContinuousOn (fun y ↦ ((x + 3 * h - y) ^ 3 / 6) * g y) s :=
    (((continuousOn_const.sub continuousOn_id).pow 3).div_const 6).mul hg_cont
  have hsplit3 : (∫ y in x..(x + 3 * h), ((x + 3 * h - y) ^ 3 / 6) * g y) =
      (∫ y in x..(x + h), ((x + 3 * h - y) ^ 3 / 6) * g y) +
        ∫ y in (x + h)..(x + 3 * h), ((x + 3 * h - y) ^ 3 / 6) * g y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf3.mono (Set.uIcc_subset_Icc hx_mem hx1_mem)).intervalIntegrable
      (hf3.mono (Set.uIcc_subset_Icc hx1_mem hx3_mem)).intervalIntegrable).symm
  have hf2 : ContinuousOn (fun y ↦ ((x + 2 * h - y) ^ 3 / 6) * g y) s :=
    (((continuousOn_const.sub continuousOn_id).pow 3).div_const 6).mul hg_cont
  have hsplit2 : (∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ 3 / 6) * g y) =
      (∫ y in x..(x + h), ((x + 2 * h - y) ^ 3 / 6) * g y) +
        ∫ y in (x + h)..(x + 2 * h), ((x + 2 * h - y) ^ 3 / 6) * g y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf2.mono (Set.uIcc_subset_Icc hx_mem hx1_mem)).intervalIntegrable
      (hf2.mono (Set.uIcc_subset_Icc hx1_mem hx2_mem')).intervalIntegrable).symm
  have hi1 : IntervalIntegrable (fun y ↦ ((x + h - y) ^ 3 / 6) * g y)
      MeasureTheory.volume x (x + h) :=
    ((((continuousOn_const.sub continuousOn_id).pow 3).div_const 6).mul
      (hg_cont.mono (Set.uIcc_subset_Icc hx_mem hx1_mem))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun y ↦ ((x + 2 * h - y) ^ 3 / 6) * g y)
      MeasureTheory.volume x (x + h) :=
    (hf2.mono (Set.uIcc_subset_Icc hx_mem hx1_mem)).intervalIntegrable
  have hi3 : IntervalIntegrable (fun y ↦ ((x + 3 * h - y) ^ 3 / 6) * g y)
      MeasureTheory.volume x (x + h) :=
    (hf3.mono (Set.uIcc_subset_Icc hx_mem hx1_mem)).intervalIntegrable
  have hcomb01 : -5 * (∫ y in x..(x + h), ((x + h - y) ^ 3 / 6) * g y) +
        4 * (∫ y in x..(x + h), ((x + 2 * h - y) ^ 3 / 6) * g y) -
        (∫ y in x..(x + h), ((x + 3 * h - y) ^ 3 / 6) * g y) =
      ∫ y in x..(x + h), (-(h ^ 2 * (y - x)) + (y - x) ^ 3 / 3) * g y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul (-5)) (hi2.const_mul 4),
      ← intervalIntegral.integral_sub ((hi1.const_mul (-5)).add (hi2.const_mul 4)) hi3]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have herr : forwardDiff2FourPt u h x - iteratedDerivWithin 2 u s x =
      ((∫ y in x..(x + h), (-(h ^ 2 * (y - x)) + (y - x) ^ 3 / 3) * g y) +
        (4 * (∫ y in (x + h)..(x + h + h), ((x + h + h - y) ^ 3 / 6) * g y) -
          ∫ y in (x + h)..(x + h + 2 * h), ((x + h + 2 * h - y) ^ 3 / 6) * g y)) / h ^ 2 := by
    rw [forwardDiff2FourPt_def, div_sub' (pow_ne_zero 2 hh.ne'), ht1, ht2, ht3, hsplit2, hsplit3,
      show x + h + h = x + 2 * h by ring, show x + h + 2 * h = x + 3 * h by ring]
    congr 1
    rw [← hcomb01]
    ring
  have hb1 : |∫ y in x..(x + h), (-(h ^ 2 * (y - x)) + (y - x) ^ 3 / 3) * g y| ≤
      M * (5 * h ^ 4 / 12) := by
    refine (abs_integral_mul_le_of_nonpos
      (fun z ↦ h ^ 2 * (z - x) ^ 2 / 2 - (z - x) ^ 4 / 12)
      (by linarith) (by fun_prop)
      (fun y hy ↦ by
        have h1 : 0 ≤ y - x := by linarith [hy.1]
        have h2 : (y - x) ^ 2 ≤ h ^ 2 := by nlinarith [hy.1, hy.2]
        nlinarith)
      (fun y ↦ ?_)
      (fun y hy ↦ hM y ⟨hy.1, hy.2.trans (by linarith)⟩)).trans_eq (by ring)
    have hd1 := ((((hasDerivAt_id y).sub_const x).pow 2).const_mul (h ^ 2)).div_const 2
    have hd2 := (((hasDerivAt_id y).sub_const x).pow 4).div_const 12
    exact (hd1.sub hd2).congr_deriv (by dsimp; ring)
  have hb23 := abs_two_step_peano_le (g := g) (x := x + h) (n := 3) (c₁ := 4) hh (by norm_num)
    (hg_cont.mono (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    (fun y hy ↦ hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  norm_num [Nat.factorial] at hb23
  rw [herr, abs_div, abs_of_pos (by positivity : 0 < h ^ 2), div_le_iff₀ (by positivity)]
  linarith [abs_add_le
    (∫ y in x..(x + h), (-(h ^ 2 * (y - x)) + (y - x) ^ 3 / 3) * g y)
    (4 * (∫ y in (x + h)..(x + h + h), ((x + h + h - y) ^ 3 / 6) * g y) -
      ∫ y in (x + h)..(x + h + 2 * h), ((x + h + 2 * h - y) ^ 3 / 6) * g y)]

/-- Sharp quantitative Peano-kernel error bound for `forwardDiff2FourPt`:
if `u` is `C^4` at every point of `Set.Icc x (x + 3 * h)` (`0 < h`) with
`|iteratedDeriv 4 u y| ≤ M` on `Set.Icc x (x + 3 * h)`, then
`|forwardDiff2FourPt u h x - iteratedDeriv 2 u x| ≤ 11 / 12 * M * h ^ 2`. -/
theorem abs_forwardDiff2FourPt_sub_iteratedDeriv_two_le {u : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h)
    (hu : ∀ y ∈ Set.Icc x (x + 3 * h), ContDiffAt ℝ 4 u y)
    (hM : ∀ y ∈ Set.Icc x (x + 3 * h), |iteratedDeriv 4 u y| ≤ M) :
    |forwardDiff2FourPt u h x - iteratedDeriv 2 u x| ≤ 11 / 12 * M * h ^ 2 := by
  set s := Set.Icc x (x + 3 * h)
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hx_mem : x ∈ s := ⟨le_rfl, by linarith⟩
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs_uniq ((hu x hx_mem).of_le (by norm_num)) hx_mem]
  refine abs_forwardDiff2FourPt_sub_iteratedDerivWithin_two_le hh
    (fun y hy ↦ (hu y hy).contDiffWithinAt) fun y hy ↦ ?_
  have hy_mem : y ∈ s := Set.Ioo_subset_Icc_self hy
  rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq (hu y hy_mem) hy_mem]
  exact hM y hy_mem

/-- Closed-interval sharp Peano-kernel error bound for `backwardDiff2FourPt`
in terms of `iteratedDerivWithin` on `Set.Icc (x - 3 * h) x`. -/
theorem abs_backwardDiff2FourPt_sub_iteratedDerivWithin_two_le {u : ℝ → ℝ} {h x M : ℝ}
    (hh : 0 < h) (hu : ContDiffOn ℝ 4 u (Set.Icc (x - 3 * h) x))
    (hM : ∀ y ∈ Set.Ioo (x - 3 * h) x,
      |iteratedDerivWithin 4 u (Set.Icc (x - 3 * h) x) y| ≤ M) :
    |backwardDiff2FourPt u h x - iteratedDerivWithin 2 u (Set.Icc (x - 3 * h) x) x| ≤
      11 / 12 * M * h ^ 2 := by
  set sf := Set.Icc (-x) (-x + 3 * h)
  have hneg_sf : -sf = Set.Icc (x - 3 * h) x := by rw [neg_Icc_eq]; congr 1 <;> ring
  have hmaps : Set.MapsTo Neg.neg sf (Set.Icc (x - 3 * h) x) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hv_cd : ContDiffOn ℝ 4 (fun t ↦ u (-t)) sf := hu.comp contDiff_neg.contDiffOn hmaps
  have h2 : iteratedDerivWithin 2 (fun t ↦ u (-t)) sf (-x) =
      iteratedDerivWithin 2 u (Set.Icc (x - 3 * h) x) x := by
    rw [iteratedDerivWithin_comp_neg, hneg_sf, neg_neg, smul_eq_mul]; norm_num
  have hfwd := abs_forwardDiff2FourPt_sub_iteratedDerivWithin_two_le hh hv_cd fun y hy ↦ by
    rw [iteratedDerivWithin_comp_neg, hneg_sf, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    exact hM (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [backwardDiff2FourPt_eq_forwardDiff2FourPt, ← h2]
  exact hfwd

/-- Sharp quantitative Peano-kernel error bound for `backwardDiff2FourPt`:
if `u` is `C^4` at every point of `Set.Icc (x - 3 * h) x` (`0 < h`) with
`|iteratedDeriv 4 u y| ≤ M` on `Set.Icc (x - 3 * h) x`, then
`|backwardDiff2FourPt u h x - iteratedDeriv 2 u x| ≤ 11 / 12 * M * h ^ 2`. -/
theorem abs_backwardDiff2FourPt_sub_iteratedDeriv_two_le {u : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h)
    (hu : ∀ y ∈ Set.Icc (x - 3 * h) x, ContDiffAt ℝ 4 u y)
    (hM : ∀ y ∈ Set.Icc (x - 3 * h) x, |iteratedDeriv 4 u y| ≤ M) :
    |backwardDiff2FourPt u h x - iteratedDeriv 2 u x| ≤ 11 / 12 * M * h ^ 2 := by
  set s := Set.Icc (x - 3 * h) x
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hx_mem : x ∈ s := ⟨by linarith, le_rfl⟩
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs_uniq ((hu x hx_mem).of_le (by norm_num)) hx_mem]
  refine abs_backwardDiff2FourPt_sub_iteratedDerivWithin_two_le hh
    (fun y hy ↦ (hu y hy).contDiffWithinAt) fun y hy ↦ ?_
  have hy_mem : y ∈ s := Set.Ioo_subset_Icc_self hy
  rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq (hu y hy_mem) hy_mem]
  exact hM y hy_mem

/-- Sharp fourth-order Peano-kernel error bound for `centralDiff2FivePt`:
if `u` is `C^6` on `Set.Icc (x - 2 * h) (x + 2 * h)` (`0 < h`) with
`|iteratedDeriv 6 u y| ≤ M` on `Set.Icc (x - 2 * h) (x + 2 * h)`, then
`|centralDiff2FivePt u h x - iteratedDeriv 2 u x| ≤ M / 90 * h ^ 4`. -/
theorem abs_centralDiff2FivePt_sub_iteratedDeriv_two_le {u : ℝ → ℝ} {h x M : ℝ} (hh : 0 < h)
    (hu : ContDiffOn ℝ 6 u (Set.Icc (x - 2 * h) (x + 2 * h)))
    (hM : ∀ y ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 6 u y| ≤ M) :
    |centralDiff2FivePt u h x - iteratedDeriv 2 u x| ≤ M / 90 * h ^ 4 := by
  set s := Set.Icc (x - 2 * h) (x + 2 * h)
  set g := iteratedDerivWithin 6 u s
  have hab : x - 2 * h < x + 2 * h := by linarith
  have hg_cont : ContinuousOn g s :=
    hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hx_mem : x ∈ s := ⟨by linarith, by linarith⟩
  have hd2 := iteratedDerivWithin_symm_center_eq (j := 2) (k := 6) hh (by norm_num) hu
  have hg_bd := abs_iteratedDerivWithin_symm_Ioo_le hh hu hM
  have ht2p := eval_eq_taylor5_within (t := x + 2 * h) hab hu hx_mem ⟨by linarith, le_rfl⟩
  have ht1p := eval_eq_taylor5_within (t := x + h) hab hu hx_mem ⟨by linarith, by linarith⟩
  have ht1m := eval_eq_taylor5_within (t := x - h) hab hu hx_mem ⟨by linarith, by linarith⟩
  have ht2m := eval_eq_taylor5_within (t := x - 2 * h) hab hu hx_mem ⟨le_rfl, by linarith⟩
  have hright := abs_two_step_peano_le (n := 5) (c₁ := 16) hh (by norm_num)
    (hg_cont.mono (fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩))
    (fun y hy ↦ hg_bd y ⟨by linarith [hy.1], hy.2⟩)
  have hleft := abs_two_step_peano_le (g := fun z ↦ g (-z)) (x := -x) (n := 5) (c₁ := 16)
    hh (by norm_num)
    (hg_cont.comp continuousOn_neg (fun z hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩))
    (fun z hz ↦ hg_bd (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩)
  norm_num [Nat.factorial] at hright hleft
  have hleft_chg : ∀ δ : ℝ,
      (∫ y in x..(x - δ), ((x - δ - y) ^ 5 / 120) * g y) =
        ∫ z in (-x)..(-x + δ), ((-x + δ - z) ^ 5 / 120) * g (-z) := fun δ ↦ by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun y ↦ ((x - δ - y) ^ 5 / 120) * g y) (a := -x) (b := -x + δ)
    simp only [neg_neg, show -(-x + δ) = x - δ by ring] at hcomp
    rw [intervalIntegral.integral_symm, ← hcomp, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  have herr : centralDiff2FivePt u h x - iteratedDeriv 2 u x =
      ((16 * (∫ y in x..(x + h), ((x + h - y) ^ 5 / 120) * g y) -
          ∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ 5 / 120) * g y) +
        (16 * (∫ z in (-x)..(-x + h), ((-x + h - z) ^ 5 / 120) * g (-z)) -
          ∫ z in (-x)..(-x + 2 * h), ((-x + 2 * h - z) ^ 5 / 120) * g (-z))) / (12 * h ^ 2) := by
    rw [← hd2, centralDiff2FivePt_def, div_sub' (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh.ne')),
      ht2p, ht1p, ht1m, ht2m, hleft_chg h, hleft_chg (2 * h)]
    congr 1
    ring
  rw [herr, abs_div, abs_of_pos (by positivity : 0 < 12 * h ^ 2), div_le_iff₀ (by positivity)]
  linarith [abs_add_le
    (16 * (∫ y in x..(x + h), ((x + h - y) ^ 5 / 120) * g y) -
      ∫ y in x..(x + 2 * h), ((x + 2 * h - y) ^ 5 / 120) * g y)
    (16 * (∫ z in (-x)..(-x + h), ((-x + h - z) ^ 5 / 120) * g (-z)) -
      ∫ z in (-x)..(-x + 2 * h), ((-x + 2 * h - z) ^ 5 / 120) * g (-z))]

end PeanoKernelErrorBounds

/-! ### 2. Right-Sided Asymptotic Consistency (`Asymptotics.IsBigO` on `𝓝[>] 0`) -/

section AsymptoticConsistency

/-- Local `C^k` regularity and uniform `k`-th derivative bound on a symmetric closed interval
around `x` extracted from `ContDiffAt ℝ k u x`. -/
private lemma exists_local_contDiffAt_and_bound {u : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (hu : ContDiffAt ℝ k u x) :
    ∃ δ > 0, ∃ M ≥ 0,
      (∀ y ∈ Set.Icc (x - δ) (x + δ), ContDiffAt ℝ k u y) ∧
      (∀ y ∈ Set.Icc (x - δ) (x + δ), |iteratedDeriv k u y| ≤ M) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hu.eventually (by simp))
  let s := Set.Icc (x - ε / 2) (x + ε / 2)
  have hs_sub : ∀ y ∈ s, y ∈ Metric.ball x ε := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs_cd : ∀ y ∈ s, ContDiffAt ℝ k u y := fun y hy ↦ hball (hs_sub y hy)
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hcont_within : ContinuousOn (iteratedDerivWithin k u s) s :=
    (show ContDiffOn ℝ k u s from fun y hy ↦ (hs_cd y hy).contDiffWithinAt)
      |>.continuousOn_iteratedDerivWithin le_rfl hs_uniq
  have hcont : ContinuousOn (iteratedDeriv k u) s :=
    hcont_within.congr fun y hy ↦
      (iteratedDerivWithin_eq_iteratedDeriv hs_uniq (hs_cd y hy) hy).symm
  have hcat : ContinuousAt (iteratedDeriv k u) x :=
    hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (hcat.eventually (Metric.ball_mem_nhds (iteratedDeriv k u x) zero_lt_one))
  refine ⟨min (ε / 2) (r / 2), lt_min (half_pos hε) (half_pos hr),
    |iteratedDeriv k u x| + 1, by positivity,
    fun y hy ↦ hs_cd y ⟨by linarith [hy.1, min_le_left (ε / 2) (r / 2)],
      by linarith [hy.2, min_le_left (ε / 2) (r / 2)]⟩,
    fun y hy ↦ ?_⟩
  have hy_r : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, min_le_right (ε / 2) (r / 2)],
      by linarith [hy.2, min_le_right (ε / 2) (r / 2)]⟩
  have hdist : iteratedDeriv k u y ∈ Metric.ball (iteratedDeriv k u x) 1 := hr_ball hy_r
  rw [Metric.mem_ball, Real.dist_eq] at hdist
  linarith [abs_sub_abs_le_abs_sub (iteratedDeriv k u y) (iteratedDeriv k u x)]

/-- Second-order right-sided asymptotic consistency of `forwardDiff1ThreePt`
under `ContDiffAt ℝ 3 u x`. -/
theorem isBigO_forwardDiff1ThreePt_sub_deriv {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 3 u x) :
    (fun h ↦ forwardDiff1ThreePt u h x - deriv u x) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, M, _, hcd, hbd⟩ := exists_local_contDiffAt_and_bound hu
  refine Asymptotics.IsBigO.of_bound (M / 3) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / 3)] with h hh
  have hsub : Set.Icc x (x + 2 * h) ⊆ Set.Icc (x - δ) (x + δ) :=
    fun y hy ↦ ⟨by linarith [hy.1, hh.1], by linarith [hy.2, hh.2]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using
    abs_forwardDiff1ThreePt_sub_deriv_le hh.1 (fun y hy ↦ hcd y (hsub hy))
      (fun y hy ↦ hbd y (hsub hy))

/-- Second-order right-sided asymptotic consistency of `centralDiff1FivePt`
under `ContDiffAt ℝ 3 u x`. -/
theorem isBigO_centralDiff1FivePt_sub_deriv_sq {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 3 u x) :
    (fun h ↦ centralDiff1FivePt u h x - deriv u x) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, M, _, hcd, hbd⟩ := exists_local_contDiffAt_and_bound hu
  refine Asymptotics.IsBigO.of_bound (4 / 9 * M) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / 3)] with h hh
  have hsub : Set.Icc (x - 2 * h) (x + 2 * h) ⊆ Set.Icc (x - δ) (x + δ) :=
    fun y hy ↦ ⟨by linarith [hy.1, hh.2], by linarith [hy.2, hh.2]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using
    abs_centralDiff1FivePt_sub_deriv_le_sq hh.1
      (fun y hy ↦ (hcd y (hsub hy)).contDiffWithinAt) (fun y hy ↦ hbd y (hsub hy))

/-- Fourth-order right-sided asymptotic consistency of `centralDiff1FivePt`
under `ContDiffAt ℝ 5 u x`. -/
theorem isBigO_centralDiff1FivePt_sub_deriv_quartic {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 5 u x) :
    (fun h ↦ centralDiff1FivePt u h x - deriv u x) =O[𝓝[>] 0] (fun h ↦ h ^ 4) := by
  obtain ⟨δ, hδ, M, _, hcd, hbd⟩ := exists_local_contDiffAt_and_bound hu
  refine Asymptotics.IsBigO.of_bound (M / 30) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / 3)] with h hh
  have hsub : Set.Icc (x - 2 * h) (x + 2 * h) ⊆ Set.Icc (x - δ) (x + δ) :=
    fun y hy ↦ ⟨by linarith [hy.1, hh.2], by linarith [hy.2, hh.2]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)] using
    abs_centralDiff1FivePt_sub_deriv_le hh.1
      (fun y hy ↦ (hcd y (hsub hy)).contDiffWithinAt) (fun y hy ↦ hbd y (hsub hy))

/-- Second-order right-sided asymptotic consistency of `backwardDiff1ThreePt`
under `ContDiffAt ℝ 3 u x`. -/
theorem isBigO_backwardDiff1ThreePt_sub_deriv {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 3 u x) :
    (fun h ↦ backwardDiff1ThreePt u h x - deriv u x) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, M, _, hcd, hbd⟩ := exists_local_contDiffAt_and_bound hu
  refine Asymptotics.IsBigO.of_bound (M / 3) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / 3)] with h hh
  have hsub : Set.Icc (x - 2 * h) x ⊆ Set.Icc (x - δ) (x + δ) :=
    fun y hy ↦ ⟨by linarith [hy.1, hh.2], by linarith [hy.2, hh.1]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using
    abs_backwardDiff1ThreePt_sub_deriv_le hh.1 (fun y hy ↦ hcd y (hsub hy))
      (fun y hy ↦ hbd y (hsub hy))

/-- Second-order right-sided asymptotic consistency of `forwardDiff2FourPt`
under `ContDiffAt ℝ 4 u x`. -/
theorem isBigO_forwardDiff2FourPt_sub_iteratedDeriv_two {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 4 u x) :
    (fun h ↦ forwardDiff2FourPt u h x - iteratedDeriv 2 u x) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, M, _, hcd, hbd⟩ := exists_local_contDiffAt_and_bound hu
  refine Asymptotics.IsBigO.of_bound (11 / 12 * M) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / 4)] with h hh
  have hsub : Set.Icc x (x + 3 * h) ⊆ Set.Icc (x - δ) (x + δ) :=
    fun y hy ↦ ⟨by linarith [hy.1, hh.1], by linarith [hy.2, hh.2]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using
    abs_forwardDiff2FourPt_sub_iteratedDeriv_two_le hh.1 (fun y hy ↦ hcd y (hsub hy))
      (fun y hy ↦ hbd y (hsub hy))

/-- Fourth-order right-sided asymptotic consistency of `centralDiff2FivePt`
under `ContDiffAt ℝ 6 u x`. -/
theorem isBigO_centralDiff2FivePt_sub_iteratedDeriv_two {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 6 u x) :
    (fun h ↦ centralDiff2FivePt u h x - iteratedDeriv 2 u x) =O[𝓝[>] 0] (fun h ↦ h ^ 4) := by
  obtain ⟨δ, hδ, M, _, hcd, hbd⟩ := exists_local_contDiffAt_and_bound hu
  refine Asymptotics.IsBigO.of_bound (M / 90) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / 3)] with h hh
  have hsub : Set.Icc (x - 2 * h) (x + 2 * h) ⊆ Set.Icc (x - δ) (x + δ) :=
    fun y hy ↦ ⟨by linarith [hy.1, hh.2], by linarith [hy.2, hh.2]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)] using
    abs_centralDiff2FivePt_sub_iteratedDeriv_two_le hh.1
      (fun y hy ↦ (hcd y (hsub hy)).contDiffWithinAt) (fun y hy ↦ hbd y (hsub hy))

/-- Second-order right-sided asymptotic consistency of `backwardDiff2FourPt`
under `ContDiffAt ℝ 4 u x`. -/
theorem isBigO_backwardDiff2FourPt_sub_iteratedDeriv_two {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 4 u x) :
    (fun h ↦ backwardDiff2FourPt u h x - iteratedDeriv 2 u x) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, M, _, hcd, hbd⟩ := exists_local_contDiffAt_and_bound hu
  refine Asymptotics.IsBigO.of_bound (11 / 12 * M) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / 4)] with h hh
  have hsub : Set.Icc (x - 3 * h) x ⊆ Set.Icc (x - δ) (x + δ) :=
    fun y hy ↦ ⟨by linarith [hy.1, hh.2], by linarith [hy.2, hh.1]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using
    abs_backwardDiff2FourPt_sub_iteratedDeriv_two_le hh.1 (fun y hy ↦ hcd y (hsub hy))
      (fun y hy ↦ hbd y (hsub hy))

end AsymptoticConsistency

/-! ### 3. Monomial Saturation Witnesses (`h ≠ 0`) -/

section MonomialSaturation

/-- Exact signed truncation error `-2 * h^2` of `forwardDiff1ThreePt` on the
cubic monomial `t ↦ t^3` at any point `x` for nonzero step `h`. -/
theorem forwardDiff1ThreePt_cube_sub_deriv {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    forwardDiff1ThreePt (fun t ↦ t ^ 3) h x - deriv (fun t : ℝ ↦ t ^ 3) x = -2 * h ^ 2 := by
  rw [forwardDiff1ThreePt_def, deriv_pow_field]; field_simp [hh]; ring

/-- Saturation of the constant `1/3` in `abs_forwardDiff1ThreePt_sub_deriv_le` by `u(t) = t^3` at
`x = 0` for any nonzero step `h`. -/
theorem abs_forwardDiff1ThreePt_cube_sub_deriv_zero {h : ℝ} (hh : h ≠ 0) :
    |forwardDiff1ThreePt (fun t ↦ t ^ 3) h 0 - deriv (fun t : ℝ ↦ t ^ 3) 0| =
      |iteratedDeriv 3 (fun t : ℝ ↦ t ^ 3) 0| / 3 * h ^ 2 := by
  rw [forwardDiff1ThreePt_cube_sub_deriv hh 0, iteratedDeriv_fun_pow_zero]
  simp only [↓reduceIte, Nat.factorial]; rw [abs_mul, abs_of_nonneg (sq_nonneg h)]; norm_num

/-- Exact signed truncation error `-2 * h^2` of `backwardDiff1ThreePt` on the
cubic monomial `t ↦ t^3` at any point `x` for nonzero step `h`. -/
theorem backwardDiff1ThreePt_cube_sub_deriv {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    backwardDiff1ThreePt (fun t ↦ t ^ 3) h x - deriv (fun t : ℝ ↦ t ^ 3) x = -2 * h ^ 2 := by
  rw [backwardDiff1ThreePt_def, deriv_pow_field]; field_simp [hh]; ring

/-- Saturation of the constant `1/3` in `abs_backwardDiff1ThreePt_sub_deriv_le` by `u(t) = t^3` at
`x = 0` for any nonzero step `h`. -/
theorem abs_backwardDiff1ThreePt_cube_sub_deriv_zero {h : ℝ} (hh : h ≠ 0) :
    |backwardDiff1ThreePt (fun t ↦ t ^ 3) h 0 - deriv (fun t : ℝ ↦ t ^ 3) 0| =
      |iteratedDeriv 3 (fun t : ℝ ↦ t ^ 3) 0| / 3 * h ^ 2 := by
  rw [backwardDiff1ThreePt_cube_sub_deriv hh 0, iteratedDeriv_fun_pow_zero]
  simp only [↓reduceIte, Nat.factorial]; rw [abs_mul, abs_of_nonneg (sq_nonneg h)]; norm_num

/-- Exact signed truncation error `-4 * h^4` of `centralDiff1FivePt` on the
quintic monomial `t ↦ t^5` at `x = 0` for nonzero step `h`. -/
theorem centralDiff1FivePt_pow_five_sub_deriv_zero {h : ℝ} (hh : h ≠ 0) :
    centralDiff1FivePt (fun t ↦ t ^ 5) h 0 - deriv (fun t : ℝ ↦ t ^ 5) 0 = -4 * h ^ 4 := by
  rw [centralDiff1FivePt_def, deriv_pow_field]; field_simp [hh]; ring

/-- Saturation of the constant `1/30` in `abs_centralDiff1FivePt_sub_deriv_le` by `u(t) = t^5` at
`x = 0` for any nonzero step `h`. -/
theorem abs_centralDiff1FivePt_pow_five_sub_deriv_zero {h : ℝ} (hh : h ≠ 0) :
    |centralDiff1FivePt (fun t ↦ t ^ 5) h 0 - deriv (fun t : ℝ ↦ t ^ 5) 0| =
      |iteratedDeriv 5 (fun t : ℝ ↦ t ^ 5) 0| / 30 * h ^ 4 := by
  rw [centralDiff1FivePt_pow_five_sub_deriv_zero hh, iteratedDeriv_fun_pow_zero]
  simp only [↓reduceIte, Nat.factorial]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]; norm_num

/-- Exact signed truncation error `-22 * h^2` of `forwardDiff2FourPt` on the
quartic monomial `t ↦ t^4` at any point `x` for nonzero step `h`. -/
theorem forwardDiff2FourPt_pow_four_sub_iteratedDeriv_two {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    forwardDiff2FourPt (fun t ↦ t ^ 4) h x - iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) x =
      -22 * h ^ 2 := by
  rw [forwardDiff2FourPt_def, iteratedDeriv_pow]; simp only [Nat.descFactorial]
  field_simp [hh]; ring

/-- Saturation of the constant `11/12` in `abs_forwardDiff2FourPt_sub_iteratedDeriv_two_le` by
`u(t) = t^4` at `x = 0` for any nonzero step `h`. -/
theorem abs_forwardDiff2FourPt_pow_four_sub_iteratedDeriv_two_zero {h : ℝ} (hh : h ≠ 0) :
    |forwardDiff2FourPt (fun t ↦ t ^ 4) h 0 - iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) 0| =
      11 / 12 * |iteratedDeriv 4 (fun t : ℝ ↦ t ^ 4) 0| * h ^ 2 := by
  rw [forwardDiff2FourPt_pow_four_sub_iteratedDeriv_two hh 0, iteratedDeriv_fun_pow_zero]
  simp only [↓reduceIte, Nat.factorial]; rw [abs_mul, abs_of_nonneg (sq_nonneg h)]; norm_num

/-- Exact signed truncation error `-22 * h^2` of `backwardDiff2FourPt` on the
quartic monomial `t ↦ t^4` at any point `x` for nonzero step `h`. -/
theorem backwardDiff2FourPt_pow_four_sub_iteratedDeriv_two {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    backwardDiff2FourPt (fun t ↦ t ^ 4) h x - iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) x =
      -22 * h ^ 2 := by
  rw [backwardDiff2FourPt_def, iteratedDeriv_pow]; simp only [Nat.descFactorial]
  field_simp [hh]; ring

/-- Saturation of the constant `11/12` in `abs_backwardDiff2FourPt_sub_iteratedDeriv_two_le` by
`u(t) = t^4` at `x = 0` for any nonzero step `h`. -/
theorem abs_backwardDiff2FourPt_pow_four_sub_iteratedDeriv_two_zero {h : ℝ} (hh : h ≠ 0) :
    |backwardDiff2FourPt (fun t ↦ t ^ 4) h 0 - iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) 0| =
      11 / 12 * |iteratedDeriv 4 (fun t : ℝ ↦ t ^ 4) 0| * h ^ 2 := by
  rw [backwardDiff2FourPt_pow_four_sub_iteratedDeriv_two hh 0, iteratedDeriv_fun_pow_zero]
  simp only [↓reduceIte, Nat.factorial]; rw [abs_mul, abs_of_nonneg (sq_nonneg h)]; norm_num

/-- Exact signed truncation error `-8 * h^4` of `centralDiff2FivePt` on the
sextic monomial `t ↦ t^6` at `x = 0` for nonzero step `h`. -/
theorem centralDiff2FivePt_pow_six_sub_iteratedDeriv_two_zero {h : ℝ} (hh : h ≠ 0) :
    centralDiff2FivePt (fun t ↦ t ^ 6) h 0 - iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) 0 =
      -8 * h ^ 4 := by
  rw [centralDiff2FivePt_def, iteratedDeriv_pow]; simp only [Nat.descFactorial]
  field_simp [hh]; ring

/-- Saturation of the constant `1/90` in `abs_centralDiff2FivePt_sub_iteratedDeriv_two_le` by
`u(t) = t^6` at `x = 0` for any nonzero step `h`. -/
theorem abs_centralDiff2FivePt_pow_six_sub_iteratedDeriv_two_zero {h : ℝ} (hh : h ≠ 0) :
    |centralDiff2FivePt (fun t ↦ t ^ 6) h 0 - iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) 0| =
      |iteratedDeriv 6 (fun t : ℝ ↦ t ^ 6) 0| / 90 * h ^ 4 := by
  rw [centralDiff2FivePt_pow_six_sub_iteratedDeriv_two_zero hh, iteratedDeriv_fun_pow_zero]
  simp only [↓reduceIte, Nat.factorial]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]; norm_num

end MonomialSaturation

end Papers.arxiv_2112_09258
