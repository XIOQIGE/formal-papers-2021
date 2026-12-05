module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ennis, William Holland, Omer
   Mujawar, Aadit Narayanan, Frank Neubrander, Marie Neubrander, Christina Simino, "Words in
   Random Binary Sequences I", arXiv:2107.01029 (v1), https://arxiv.org/abs/2107.01029. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01029.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Functions and Third-Order Linear Recurrences

This module formalizes Proposition 1.1 and Proposition 3.2 of Ennis, Holland, Mujawar, Narayanan,
Neubrander, Neubrander, and Simino, *Words in Random Binary Sequences I* (`arXiv:2107.01029v1`).

## Main results

- `half_le_genFunRadius` and `genFunRadius_le_one`: radius of convergence bounds
  $\frac{1}{2} \le R(f_W) \le 1$ for any non-empty binary word $W$.
- `probAtMost_eq_partialGenFun`, `hasSum_genFun`, `hasSum_deriv_genFun`,
  `hasSum_iteratedDeriv_two_genFun`, `expectedFlips_eq_half_deriv`, `varianceFlips_eq`, and
  `stdDevFlips_eq`: Proposition 1.1 expressing $p_W(\le m)$, $\mu_W$, $\mathrm{Var}_W$, and
  $\sigma_W$ in terms of $f_{W,m}(1/2)$, $f'_W(1/2)$, and $f''_W(1/2)$.
- `genFunRadius_gt_half_of_hasSum`, `genFun_eventuallyEq_of_hasSum`,
  `deriv_genFun_half_eq_of_hasSum`, `deriv_deriv_genFun_half_eq_of_hasSum`,
  `expectedFlips_eq_of_hasSum`, `varianceFlips_eq_of_hasSum`, and `stdDevFlips_eq_of_hasSum`:
  analytic identification lemmas transferring rational generating function formulas on a disk of
  radius $r > 1/2$ to $f_W$, its derivatives, and the waiting-time moments.
- `rec3_partialGenFun`, `rec3_tendsto_partialGenFun`, `rec3_hasSum_of_tendsto_rem`,
  `rec3_hasSum_of_bound`, and `rec3_closedForm`: Proposition 3.2 giving the finite generating
  polynomial, infinite generating series, and three-root closed-form solution for third-order
  linear recurrences with initial values $a_1 = a_2 = 0$, $a_3 = 1$.

## Source correspondence

- Radius of convergence bounds $\frac{1}{2} \le R(f_W) \le 1$: `PaperFinalEdits.tex`, Section 1
  (line 151).
- Proposition 1.1 (``): `PaperFinalEdits.tex`, Section 1 (lines 152–172).
- Proposition 3.2 (``, ``): `PaperFinalEdits.tex`, Section 3
  (lines 342–385).

## Formalization Notes

None.
-/

open Filter Topology
open scoped BigOperators ENNReal NNReal

public section

namespace Papers.arxiv_2107_01029

/-! ### Radius of convergence bounds -/

/-- The generating series $f_W(x) = \sum_{n=1}^\infty a_W(n) x^n$ has radius of convergence
$R(f_W) \ge \frac{1}{2}$ for every word `W`. -/
theorem half_le_genFunRadius (W : List Bool) : (1 / 2 : ℝ≥0∞) ≤ genFunRadius W := by
  let rHalf : ℝ≥0 := (2 : ℝ≥0)⁻¹
  have hrHalf : (rHalf : ℝ≥0∞) = 1 / 2 := by simp [rHalf]
  rw [← hrHalf, genFunRadius_def, genSeries_def]
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n ↦ ?_
  rcases n with _ | m
  · simp
  · have hnorm : ‖FormalMultilinearSeries.ofScalars ℝ
        (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (firstAppearanceCount W k : ℝ)) (m + 1)‖ ≤
        ‖(firstAppearanceCount W (m + 1) : ℝ)‖ :=
      FormalMultilinearSeries.ofScalars_norm_le ℝ
        (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (firstAppearanceCount W k : ℝ)) (m + 1)
        (Nat.succ_pos m)
    have hcnt : (firstAppearanceCount W (m + 1) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast firstAppearanceCount_le_two_pow W (m + 1)
    have hrHalf_eq : (rHalf : ℝ) = 1 / 2 := by simp [rHalf]
    calc
      ‖FormalMultilinearSeries.ofScalars ℝ
          (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (firstAppearanceCount W k : ℝ)) (m + 1)‖ *
          (rHalf : ℝ) ^ (m + 1)
        ≤ (firstAppearanceCount W (m + 1) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
          rw [Real.norm_natCast] at hnorm
          rw [hrHalf_eq]
          gcongr
      _ ≤ (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) := by gcongr
      _ = 1 := by
          rw [← mul_pow]
          norm_num

/-- For any non-empty word `W`, the generating series $f_W$ has radius of convergence
$R(f_W) \le 1$. -/
theorem genFunRadius_le_one {W : List Bool} (hW : W ≠ []) : genFunRadius W ≤ 1 := by
  rw [genFunRadius_def]
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  by_contra! hgt
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hgt
  obtain ⟨C, _, hC⟩ := (genSeries W).norm_mul_pow_le_of_lt_radius hr
  have htend : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop C)
  let n : ℕ := max N W.length
  have hn_ge_W : W.length ≤ n := le_max_right N W.length
  have hn_ge_N : N ≤ n := le_max_left N W.length
  have hn_pos : 1 ≤ n := (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hW)).trans hn_ge_W
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
  have h1 : (1 : ℝ) ≤ (firstAppearanceCount W (m + 1) : ℝ) := by
    exact_mod_cast one_le_firstAppearanceCount hW (hm ▸ hn_ge_W)
  have hcoeff : ‖(genSeries W) (m + 1)‖ = (firstAppearanceCount W (m + 1) : ℝ) := by
    rw [genSeries_def, FormalMultilinearSeries.ofScalars_norm]
    simp
  have hbound : (r : ℝ) ^ (m + 1) ≤ C := by
    calc
      (r : ℝ) ^ (m + 1) = 1 * (r : ℝ) ^ (m + 1) := (one_mul _).symm
      _ ≤ ‖(genSeries W) (m + 1)‖ * (r : ℝ) ^ (m + 1) := by
          rw [hcoeff]
          gcongr
      _ ≤ C := hC (m + 1)
  exact not_lt_of_ge hbound (hN (m + 1) (by omega))

/-! ### Proposition 1.1: Generating function formulas for cumulative probability, mean, and
variance -/

/-- Cumulative first-appearance probability equals the partial generating polynomial at $1/2$:
$p_W(\le m) = f_{W,m}(1/2)$. -/
theorem probAtMost_eq_partialGenFun (W : List Bool) (m : ℕ) :
    probAtMost W m = partialGenFun W m (1 / 2) := by
  rw [probAtMost_def, partialGenFun_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [firstAppearanceProb_def]

/-- `genFun W` admits `genSeries W` as a power series on the open ball of radius
`genFunRadius W` around `0`. -/
theorem hasFPowerSeriesOnBall_genFun (W : List Bool) :
    HasFPowerSeriesOnBall (genFun W) (genSeries W) 0 (genFunRadius W) := by
  have hpos : (0 : ℝ≥0∞) < (genSeries W).radius := by
    rw [← genFunRadius_def]
    exact lt_of_lt_of_le (by norm_num) (half_le_genFunRadius W)
  have hfn : genFun W = (genSeries W).sum := funext (genFun_def W)
  rw [hfn, genFunRadius_def]
  exact (genSeries W).hasFPowerSeriesOnBall hpos

/-- Within the disk of convergence `‖x‖₊ < genFunRadius W`, `genFun W x` is the sum of
$a_W(n+1) x^{n+1}$. -/
theorem hasSum_genFun (W : List Bool) {x : ℝ} (hx : (‖x‖₊ : ℝ≥0∞) < genFunRadius W) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (genFun W x) := by
  have hx' : x ∈ Metric.eball (0 : ℝ) (genSeries W).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← genFunRadius_def]
    exact hx
  have hsum : HasSum (fun n : ℕ ↦ (genSeries W) n (fun _ ↦ x)) (genFun W x) := by
    rw [genFun_def]
    exact (genSeries W).hasSum hx'
  rw [← hasSum_nat_add_iff' (f := fun n : ℕ ↦ (genSeries W) n (fun _ ↦ x)) 1] at hsum
  simp only [Finset.sum_range_one, genSeries_def, FormalMultilinearSeries.ofScalars_apply_eq,
    ↓reduceIte, zero_smul, sub_zero] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  simp [mul_comm]

/-- Term-by-term first derivative of $f_W(x) = \sum_{n=1}^\infty a_W(n) x^n$ inside its disk of
convergence. -/
theorem hasSum_deriv_genFun (W : List Bool) {x : ℝ} (hx : (‖x‖₊ : ℝ≥0∞) < genFunRadius W) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (firstAppearanceCount W (n + 1) : ℝ) * x ^ n)
      (deriv (genFun W) x) := by
  have h1 : HasFPowerSeriesOnBall (fderiv ℝ (genFun W)) (genSeries W).derivSeries 0
      (genFunRadius W) :=
    (hasFPowerSeriesOnBall_genFun W).fderiv
  have hx' : x ∈ Metric.eball (0 : ℝ) (genFunRadius W) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact hx
  have hsum : HasSum (fun n : ℕ ↦ (genSeries W).derivSeries n (fun _ ↦ x))
      (fderiv ℝ (genFun W) x) := by
    simpa using h1.hasSum hx'
  have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum hsum
  simp only [ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] at happ
  refine happ.congr_fun fun n ↦ ?_
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_apply,
    FormalMultilinearSeries.derivSeries_coeff_one, nsmul_eq_mul, genSeries_coeff_succ,
    smul_eq_mul]
  ring

/-- Term-by-term second derivative of $f_W(x) = \sum_{n=1}^\infty a_W(n) x^n$ inside its disk of
convergence. -/
theorem hasSum_iteratedDeriv_two_genFun (W : List Bool) {x : ℝ}
    (hx : (‖x‖₊ : ℝ≥0∞) < genFunRadius W) :
    HasSum
      (fun n : ℕ ↦
        ((n + 2 : ℕ) * (n + 1 : ℕ) : ℝ) * (firstAppearanceCount W (n + 2) : ℝ) * x ^ n)
      (deriv (deriv (genFun W)) x) := by
  have h1 : HasFPowerSeriesOnBall (fderiv ℝ (genFun W)) (genSeries W).derivSeries 0
      (genFunRadius W) :=
    (hasFPowerSeriesOnBall_genFun W).fderiv
  have h2 : HasFPowerSeriesOnBall (fderiv ℝ (fderiv ℝ (genFun W)))
      (genSeries W).derivSeries.derivSeries 0 (genFunRadius W) :=
    h1.fderiv
  have hx' : x ∈ Metric.eball (0 : ℝ) (genFunRadius W) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact hx
  have hsum : HasSum (fun n : ℕ ↦ (genSeries W).derivSeries.derivSeries n (fun _ ↦ x))
      (fderiv ℝ (fderiv ℝ (genFun W)) x) := by
    simpa using h2.hasSum hx'
  let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  let eval11 : (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ev1.comp (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ))
  have happ := eval11.hasSum hsum
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (genFun W)) x :=
    (h1.analyticAt_of_mem hx').differentiableAt
  have hrhs : eval11 (fderiv ℝ (fderiv ℝ (genFun W)) x) = deriv (deriv (genFun W)) x := by
    have hcomp : HasFDerivAt (fun y ↦ ev1 (fderiv ℝ (genFun W) y))
        (ev1.comp (fderiv ℝ (fderiv ℝ (genFun W)) x)) x :=
      ev1.hasFDerivAt.comp x hdiff.hasFDerivAt
    have hderiv_eq : (fun y ↦ ev1 (fderiv ℝ (genFun W) y)) = deriv (genFun W) := rfl
    rw [hderiv_eq] at hcomp
    simpa [eval11] using hcomp.hasDerivAt.deriv.symm
  rw [hrhs] at happ
  refine happ.congr_fun fun n ↦ ?_
  simp only [eval11, ev1, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_apply, smul_eq_mul]
  rw [FormalMultilinearSeries.derivSeries_coeff_one, smul_apply,
    FormalMultilinearSeries.derivSeries_coeff_one, genSeries_coeff_succ]
  simp only [nsmul_eq_mul]
  push_cast
  ring

private lemma half_enorm_lt_of_gt {W : List Bool} (hR : (1 / 2 : ℝ≥0∞) < genFunRadius W) :
    (‖(1 / 2 : ℝ)‖₊ : ℝ≥0∞) < genFunRadius W := by
  have hnn : ‖(1 / 2 : ℝ)‖₊ = (2 : ℝ≥0)⁻¹ := by
    ext
    norm_num
  have heq : (‖(1 / 2 : ℝ)‖₊ : ℝ≥0∞) = 1 / 2 := by
    rw [hnn, ENNReal.coe_inv two_ne_zero]
    norm_num
  rwa [heq]

/-- Proposition 1.1(a): if $R(f_W) > \frac{1}{2}$, then $\mu_W = \frac{1}{2} f'_W(\frac{1}{2})$. -/
theorem expectedFlips_eq_half_deriv {W : List Bool} (hR : (1 / 2 : ℝ≥0∞) < genFunRadius W) :
    expectedFlips W = (1 / 2) * deriv (genFun W) (1 / 2) := by
  have hderiv := (hasSum_deriv_genFun W (half_enorm_lt_of_gt hR)).mul_left (1 / 2 : ℝ)
  have hshifted :
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * firstAppearanceProb W (n + 1))
        ((1 / 2) * deriv (genFun W) (1 / 2)) := by
    refine hderiv.congr_fun fun n ↦ ?_
    rw [firstAppearanceProb_def, pow_succ]
    ring
  have hfull :
      HasSum (fun n : ℕ ↦ (n : ℝ) * firstAppearanceProb W n)
        ((1 / 2) * deriv (genFun W) (1 / 2)) := by
    rw [← hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * firstAppearanceProb W n) 1]
    simpa using hshifted
  rw [expectedFlips_def, hfull.tsum_eq]

/-- Proposition 1.1(b) (variance): if $R(f_W) > \frac{1}{2}$, then
$\mathrm{Var}_W = \frac{1}{4} f''_W(\frac{1}{2}) + \mu_W - \mu_W^2$. -/
theorem varianceFlips_eq {W : List Bool} (hR : (1 / 2 : ℝ≥0∞) < genFunRadius W) :
    varianceFlips W =
      (1 / 4) * deriv (deriv (genFun W)) (1 / 2) + expectedFlips W - (expectedFlips W) ^ 2 := by
  have hx := half_enorm_lt_of_gt hR
  have hd2 := (hasSum_iteratedDeriv_two_genFun W hx).mul_left (1 / 4 : ℝ)
  have hd2' :
      HasSum
        (fun n : ℕ ↦ ((n + 2 : ℕ) * (n + 1 : ℕ) : ℝ) * firstAppearanceProb W (n + 2))
        ((1 / 4) * deriv (deriv (genFun W)) (1 / 2)) := by
    refine hd2.congr_fun fun n ↦ ?_
    rw [firstAppearanceProb_def, pow_add]
    ring
  have hd1 := (hasSum_deriv_genFun W hx).mul_left (1 / 2 : ℝ)
  have hd1_shift :
      HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * firstAppearanceProb W (n + 2))
        ((1 / 2) * deriv (genFun W) (1 / 2) - firstAppearanceProb W 1) := by
    have htmp :
        HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * firstAppearanceProb W (n + 1))
          ((1 / 2) * deriv (genFun W) (1 / 2)) := by
      refine hd1.congr_fun fun n ↦ ?_
      rw [firstAppearanceProb_def, pow_succ]
      ring
    rw [← hasSum_nat_add_iff'
      (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * firstAppearanceProb W (n + 1)) 1] at htmp
    simpa only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul, Nat.add_assoc] using htmp
  have hsum2 :
      HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 2 * firstAppearanceProb W (n + 2))
        ((1 / 4) * deriv (deriv (genFun W)) (1 / 2) +
          ((1 / 2) * deriv (genFun W) (1 / 2) - firstAppearanceProb W 1)) := by
    refine (hd2'.add hd1_shift).congr_fun fun n ↦ ?_
    push_cast
    ring
  have hfull :
      HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * firstAppearanceProb W n)
        ((1 / 4) * deriv (deriv (genFun W)) (1 / 2) + expectedFlips W) := by
    rw [← hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) ^ 2 * firstAppearanceProb W n) 2]
    have hrem :
        (∑ i ∈ Finset.range 2, (i : ℝ) ^ 2 * firstAppearanceProb W i) =
          firstAppearanceProb W 1 := by
      simp [Finset.sum_range_succ]
    rw [hrem, expectedFlips_eq_half_deriv hR]
    convert hsum2 using 2
    ring
  rw [varianceFlips_def, hfull.tsum_eq]

/-- Proposition 1.1(b) (standard deviation): if $R(f_W) > \frac{1}{2}$, then
$\sigma_W = \sqrt{\frac{1}{4} f''_W(\frac{1}{2}) + \mu_W - \mu_W^2}$. -/
theorem stdDevFlips_eq {W : List Bool} (hR : (1 / 2 : ℝ≥0∞) < genFunRadius W) :
    stdDevFlips W =
      Real.sqrt
        ((1 / 4) * deriv (deriv (genFun W)) (1 / 2) + expectedFlips W - (expectedFlips W) ^ 2) := by
  rw [stdDevFlips_def, varianceFlips_eq hR]

/-! ### Rational-generating-function bridge lemmas -/

/-- If a function `g : ℝ → ℝ` agrees with the generating series $\sum_{n=1}^\infty a_W(n) x^n$
on an open ball `Metric.ball 0 r` with `1 / 2 < r`, then `1 / 2 < genFunRadius W`. -/
theorem genFunRadius_gt_half_of_hasSum {W : List Bool} {g : ℝ → ℝ} {r : ℝ} (hr : 1 / 2 < r)
    (hg : ∀ x ∈ Metric.ball (0 : ℝ) r,
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (g x)) :
    (1 / 2 : ℝ≥0∞) < genFunRadius W := by
  obtain ⟨r', hr'1, hr'2⟩ := exists_between hr
  have hr'_pos : 0 < r' := by linarith
  have hmem : r' ∈ Metric.ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hr'_pos.le]
    exact hr'2
  let term : ℕ → ℝ := fun n ↦ (genSeries W) n (fun _ ↦ r')
  have hsum : HasSum term (g r') := by
    rw [← hasSum_nat_add_iff' (f := term) 1]
    simp only [term, Finset.sum_range_one, genSeries_def,
      FormalMultilinearSeries.ofScalars_apply_eq, ↓reduceIte, zero_smul, sub_zero]
    refine (hg r' hmem).congr_fun fun n ↦ ?_
    simp [mul_comm]
  have hle : (‖r'‖₊ : ℝ≥0∞) ≤ (genSeries W).radius := by
    refine FormalMultilinearSeries.le_radius_of_tendsto (genSeries W) (l := 0) ?_
    convert tendsto_norm.comp hsum.summable.tendsto_atTop_zero using 1
    · ext n
      dsimp [term]
      rw [genSeries_def, FormalMultilinearSeries.ofScalars_norm,
        FormalMultilinearSeries.ofScalars_apply_eq]
      split_ifs <;> simp [Real.norm_eq_abs, abs_mul, abs_pow]
    · simp
  have hlt : (1 / 2 : ℝ≥0∞) < (‖r'‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hr'_pos.le]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos]
      norm_num
    rw [hhalf]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr hr'1
  rw [genFunRadius_def]
  exact lt_of_lt_of_le hlt hle

/-- If a function `g : ℝ → ℝ` agrees with the generating series $\sum_{n=1}^\infty a_W(n) x^n$
on `Metric.ball 0 r` with `1 / 2 < r`, then `genFun W` and `g` agree near `1 / 2`. -/
theorem genFun_eventuallyEq_of_hasSum {W : List Bool} {g : ℝ → ℝ} {r : ℝ} (hr : 1 / 2 < r)
    (hg : ∀ x ∈ Metric.ball (0 : ℝ) r,
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (g x)) :
    genFun W =ᶠ[𝓝 (1 / 2 : ℝ)] g := by
  have hR := genFunRadius_gt_half_of_hasSum hr hg
  have hmem_ball : Metric.ball (0 : ℝ) r ∈ 𝓝 (1 / 2 : ℝ) :=
    Metric.isOpen_ball.mem_nhds
      (by rw [mem_ball_zero_iff, Real.norm_of_nonneg (by norm_num)]; exact hr)
  have hmem_eball : Metric.eball (0 : ℝ) (genFunRadius W) ∈ 𝓝 (1 / 2 : ℝ) := by
    refine Metric.isOpen_eball.mem_nhds ?_
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact half_enorm_lt_of_gt hR
  filter_upwards [hmem_ball, hmem_eball] with x hx1 hx2
  have hx2' : (‖x‖₊ : ℝ≥0∞) < genFunRadius W := by
    rwa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hx2
  exact HasSum.unique (hasSum_genFun W hx2') (hg x hx1)

/-- Under the hypotheses of `genFun_eventuallyEq_of_hasSum`, $f'_W(1/2) = g'(1/2)$. -/
theorem deriv_genFun_half_eq_of_hasSum {W : List Bool} {g : ℝ → ℝ} {r : ℝ} (hr : 1 / 2 < r)
    (hg : ∀ x ∈ Metric.ball (0 : ℝ) r,
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (g x)) :
    deriv (genFun W) (1 / 2) = deriv g (1 / 2) :=
  (genFun_eventuallyEq_of_hasSum hr hg).deriv_eq

/-- Under the hypotheses of `genFun_eventuallyEq_of_hasSum`, $f''_W(1/2) = g''(1/2)$. -/
theorem deriv_deriv_genFun_half_eq_of_hasSum {W : List Bool} {g : ℝ → ℝ} {r : ℝ} (hr : 1 / 2 < r)
    (hg : ∀ x ∈ Metric.ball (0 : ℝ) r,
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (g x)) :
    deriv (deriv (genFun W)) (1 / 2) = deriv (deriv g) (1 / 2) :=
  (genFun_eventuallyEq_of_hasSum hr hg).deriv.deriv_eq

/-- If `g : ℝ → ℝ` agrees with $\sum_{n=1}^\infty a_W(n) x^n$ for all `|x| < r` with `1 / 2 < r`,
then $\mu_W = \frac{1}{2} g'(\frac{1}{2})$. -/
theorem expectedFlips_eq_of_hasSum {W : List Bool} {g : ℝ → ℝ} {r : ℝ} (hr : 1 / 2 < r)
    (hg : ∀ x : ℝ, |x| < r →
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (g x)) :
    expectedFlips W = (1 / 2) * deriv g (1 / 2) := by
  have hg' : ∀ x ∈ Metric.ball (0 : ℝ) r,
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (g x) := by
    intro x hx
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
    exact hg x hx
  rw [expectedFlips_eq_half_deriv (genFunRadius_gt_half_of_hasSum hr hg'),
    deriv_genFun_half_eq_of_hasSum hr hg']

/-- If `g : ℝ → ℝ` agrees with $\sum_{n=1}^\infty a_W(n) x^n$ for all `|x| < r` with `1 / 2 < r`,
then $\mathrm{Var}_W = \frac{1}{4} g''(\frac{1}{2}) + \mu_W - \mu_W^2$. -/
theorem varianceFlips_eq_of_hasSum {W : List Bool} {g : ℝ → ℝ} {r : ℝ} (hr : 1 / 2 < r)
    (hg : ∀ x : ℝ, |x| < r →
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (g x)) :
    varianceFlips W =
      (1 / 4) * deriv (deriv g) (1 / 2) + expectedFlips W - (expectedFlips W) ^ 2 := by
  have hg' : ∀ x ∈ Metric.ball (0 : ℝ) r,
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (g x) := by
    intro x hx
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
    exact hg x hx
  rw [varianceFlips_eq (genFunRadius_gt_half_of_hasSum hr hg'),
    deriv_deriv_genFun_half_eq_of_hasSum hr hg']

/-- If `g : ℝ → ℝ` agrees with $\sum_{n=1}^\infty a_W(n) x^n$ for all `|x| < r` with `1 / 2 < r`,
then $\sigma_W = \sqrt{\frac{1}{4} g''(\frac{1}{2}) + \mu_W - \mu_W^2}$. -/
theorem stdDevFlips_eq_of_hasSum {W : List Bool} {g : ℝ → ℝ} {r : ℝ} (hr : 1 / 2 < r)
    (hg : ∀ x : ℝ, |x| < r →
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1)) (g x)) :
    stdDevFlips W =
      Real.sqrt ((1 / 4) * deriv (deriv g) (1 / 2) + expectedFlips W - (expectedFlips W) ^ 2) := by
  rw [stdDevFlips_def, varianceFlips_eq_of_hasSum hr hg]

/-! ### Proposition 3.2: Third-order linear recurrences -/

/-- Proposition 3.2 (finite generating function): if $a_1 = a_2 = 0$, $a_3 = 1$, and
$a_n = A a_{n-1} + B a_{n-2} + C a_{n-3}$ for $n \ge 4$, then for every $m \ge 3$ and $x \ne 0$
with $C x^3 + B x^2 + A x - 1 \ne 0$,
$$\sum_{n=1}^m a_n x^n = \frac{-x^3}{C x^3 + B x^2 + A x - 1}
\left(1 - x^m\left(\frac{a_{m+1}}{x^2} + \frac{B a_m + C a_{m-1}}{x} + C a_m\right)\right).$$ -/
theorem rec3_partialGenFun {K : Type*} [Field K] {A B C : K} {a : ℕ → K}
    (ha1 : a 1 = 0) (ha2 : a 2 = 0) (ha3 : a 3 = 1)
    (hrec : ∀ n ≥ 4, a n = A * a (n - 1) + B * a (n - 2) + C * a (n - 3))
    {m : ℕ} (hm : 3 ≤ m) {x : K} (hx : x ≠ 0)
    (hden : C * x ^ 3 + B * x ^ 2 + A * x - 1 ≠ 0) :
    ∑ n ∈ Finset.Icc 1 m, a n * x ^ n =
      (-x ^ 3 / (C * x ^ 3 + B * x ^ 2 + A * x - 1)) *
        (1 - x ^ m * (a (m + 1) / x ^ 2 + (B * a m + C * a (m - 1)) / x + C * a m)) := by
  have hrem_mul : ∀ k : ℕ, 3 ≤ k →
      x ^ k * (a (k + 1) / x ^ 2 + (B * a k + C * a (k - 1)) / x + C * a k) =
        a (k + 1) * x ^ (k - 2) + (B * a k + C * a (k - 1)) * x ^ (k - 1) + C * a k * x ^ k := by
    intro k hk
    have hk2 : x ^ k = x ^ 2 * x ^ (k - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hk1 : x ^ k = x * x ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [mul_add, mul_add]
    congr 1
    · congr 1
      · rw [hk2, mul_right_comm, mul_div_cancel₀ _ (pow_ne_zero 2 hx), mul_comm]
      · rw [hk1, mul_right_comm, mul_div_cancel₀ _ hx, mul_comm]
    · ring
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  induction m, hm using Nat.le_induction with
  | base =>
    have ha4 : a 4 = A := by
      have h := hrec 4 (by norm_num)
      simp only [Nat.reduceSub, ha3, ha2, ha1, mul_one, mul_zero, add_zero] at h
      exact h
    have hsum3 : ∑ n ∈ Finset.Icc 1 3, a n * x ^ n = x ^ 3 := by
      have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [hIcc]
      simp [ha1, ha2, ha3]
    rw [hsum3, hrem_mul 3 le_rfl, show (3 : ℕ) + 1 = 4 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
      show (3 : ℕ) - 2 = 1 by rfl, ha4, ha3, ha2]
    ring
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_mul, ih, hrem_mul k hk,
      hrem_mul (k + 1) (by omega)]
    have ha_succ2 : a (k + 2) = A * a (k + 1) + B * a k + C * a (k - 1) := by
      have h := hrec (k + 2) (by omega)
      have h1 : k + 2 - 1 = k + 1 := by omega
      have h2 : k + 2 - 2 = k := by omega
      have h3 : k + 2 - 3 = k - 1 := by omega
      rw [h1, h2, h3] at h
      exact h
    have hk_sub1 : k + 1 - 1 = k := by omega
    have hk_sub2 : k + 1 - 2 = k - 1 := by omega
    have hx_k : x ^ k = x * x ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hx_k1 : x ^ (k - 1) = x * x ^ (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    rw [show k + 1 + 1 = k + 2 by omega, hk_sub1, hk_sub2, ha_succ2, pow_succ', hx_k, hx_k1]
    ring

/-- Proposition 3.2 (convergence of partial sums): when $x \ne 0$, $C x^3 + B x^2 + A x - 1 \ne 0$,
and the boundary remainder tends to $0$, the partial generating polynomials converge to
$\frac{-x^3}{C x^3 + B x^2 + A x - 1}$. -/
theorem rec3_tendsto_partialGenFun {K : Type*} [NormedField K] {A B C : K} {a : ℕ → K}
    (ha1 : a 1 = 0) (ha2 : a 2 = 0) (ha3 : a 3 = 1)
    (hrec : ∀ n ≥ 4, a n = A * a (n - 1) + B * a (n - 2) + C * a (n - 3))
    {x : K} (hx : x ≠ 0) (hden : C * x ^ 3 + B * x ^ 2 + A * x - 1 ≠ 0)
    (hrem : Tendsto
      (fun m : ℕ ↦ x ^ m * (a (m + 1) / x ^ 2 + (B * a m + C * a (m - 1)) / x + C * a m))
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, a n * x ^ n) atTop
      (𝓝 (-x ^ 3 / (C * x ^ 3 + B * x ^ 2 + A * x - 1))) := by
  let c : K := -x ^ 3 / (C * x ^ 3 + B * x ^ 2 + A * x - 1)
  have hlim :
      Tendsto
        (fun m : ℕ ↦
          c * (1 - x ^ m * (a (m + 1) / x ^ 2 + (B * a m + C * a (m - 1)) / x + C * a m)))
        atTop (𝓝 c) := by
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1 : K))).sub hrem)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  exact (rec3_partialGenFun ha1 ha2 ha3 hrec hm hx hden).symm

/-- Proposition 3.2 (infinite generating series from remainder decay and summability). -/
theorem rec3_hasSum_of_tendsto_rem {K : Type*} [NormedField K] {A B C : K} {a : ℕ → K}
    (ha1 : a 1 = 0) (ha2 : a 2 = 0) (ha3 : a 3 = 1)
    (hrec : ∀ n ≥ 4, a n = A * a (n - 1) + B * a (n - 2) + C * a (n - 3))
    {x : K} (hx : x ≠ 0) (hden : C * x ^ 3 + B * x ^ 2 + A * x - 1 ≠ 0)
    (hsumm : Summable (fun n : ℕ ↦ ‖a (n + 1) * x ^ (n + 1)‖))
    (hrem : Tendsto
      (fun m : ℕ ↦ x ^ m * (a (m + 1) / x ^ 2 + (B * a m + C * a (m - 1)) / x + C * a m))
      atTop (𝓝 0)) :
    HasSum (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1))
      (-x ^ 3 / (C * x ^ 3 + B * x ^ 2 + A * x - 1)) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm]
  have ht := rec3_tendsto_partialGenFun ha1 ha2 ha3 hrec hx hden hrem
  have hshift :
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, a (i + 1) * x ^ (i + 1)) =
        fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n * x ^ n := by
    ext N
    induction N with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp), add_comm]
  rw [hshift]
  exact ht

/-- Proposition 3.2 (infinite generating series under geometric coefficient growth): if
$\|a_n\| \le M R^n$ and $\|x\| R < 1$ with $C x^3 + B x^2 + A x - 1 \ne 0$, then
$\sum_{n=1}^\infty a_n x^n = \frac{-x^3}{C x^3 + B x^2 + A x - 1}$. -/
theorem rec3_hasSum_of_bound {K : Type*} [NormedField K] {A B C : K} {a : ℕ → K}
    (ha1 : a 1 = 0) (ha2 : a 2 = 0) (ha3 : a 3 = 1)
    (hrec : ∀ n ≥ 4, a n = A * a (n - 1) + B * a (n - 2) + C * a (n - 3))
    {x : K} (hden : C * x ^ 3 + B * x ^ 2 + A * x - 1 ≠ 0)
    {M R : ℝ} (hR0 : 0 ≤ R) (hxR : ‖x‖ * R < 1) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ M * R ^ n) :
    HasSum (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1))
      (-x ^ 3 / (C * x ^ 3 + B * x ^ 2 + A * x - 1)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hasSum_zero]
  have hxr_nonneg : 0 ≤ ‖x‖ * R := mul_nonneg (norm_nonneg x) hR0
  have hgeom_tendsto : Tendsto (fun m : ℕ ↦ (‖x‖ * R) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hxr_nonneg hxR
  have hsumm : Summable (fun n : ℕ ↦ ‖a (n + 1) * x ^ (n + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hxr_nonneg hxR).mul_left (M * (‖x‖ * R)))
    rw [norm_mul, norm_pow]
    calc
      ‖a (n + 1)‖ * ‖x‖ ^ (n + 1) ≤ (M * R ^ (n + 1)) * ‖x‖ ^ (n + 1) := by gcongr; exact ha_bound _
      _ = (M * (‖x‖ * R)) * (‖x‖ * R) ^ n := by rw [pow_succ', mul_pow]; ring
  have hterm : ∀ k : ℕ, Tendsto (fun m : ℕ ↦ ‖x‖ ^ m * ‖a (m + k)‖) atTop (𝓝 0) := by
    intro k
    refine squeeze_zero (fun m ↦ mul_nonneg (pow_nonneg (norm_nonneg x) m) (norm_nonneg _))
      (fun m ↦ ?_) (by simpa only [mul_zero] using hgeom_tendsto.const_mul (M * R ^ k))
    calc
      ‖x‖ ^ m * ‖a (m + k)‖ ≤ ‖x‖ ^ m * (M * R ^ (m + k)) := by gcongr; exact ha_bound _
      _ = (M * R ^ k) * (‖x‖ * R) ^ m := by rw [pow_add, mul_pow]; ring
  have hterm_sub : Tendsto (fun m : ℕ ↦ ‖x‖ ^ m * ‖a (m - 1)‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 : Tendsto (fun k : ℕ ↦ ‖x‖ * (‖x‖ ^ k * ‖a k‖)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hterm 0).const_mul ‖x‖
    convert h1 using 1
    ext k
    simp only [Nat.add_sub_cancel, pow_succ', mul_assoc]
  have hrem :
      Tendsto
        (fun m : ℕ ↦ x ^ m * (a (m + 1) / x ^ 2 + (B * a m + C * a (m - 1)) / x + C * a m))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun m : ℕ ↦
        (‖x‖ ^ m * ‖a (m + 1)‖) / ‖x‖ ^ 2 +
          (‖B‖ * (‖x‖ ^ m * ‖a m‖) + ‖C‖ * (‖x‖ ^ m * ‖a (m - 1)‖)) / ‖x‖ +
          ‖C‖ * (‖x‖ ^ m * ‖a m‖))
      (fun m ↦ ?_) ?_
    · rw [norm_mul, norm_pow]
      calc
        ‖x‖ ^ m * ‖a (m + 1) / x ^ 2 + (B * a m + C * a (m - 1)) / x + C * a m‖
          ≤ ‖x‖ ^ m *
              (‖a (m + 1) / x ^ 2‖ + ‖(B * a m + C * a (m - 1)) / x‖ + ‖C * a m‖) := by
            gcongr
            exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ ‖x‖ ^ m *
              (‖a (m + 1)‖ / ‖x‖ ^ 2 + (‖B‖ * ‖a m‖ + ‖C‖ * ‖a (m - 1)‖) / ‖x‖ +
                ‖C‖ * ‖a m‖) := by
            simp only [norm_div, norm_pow, norm_mul]
            gcongr
            exact (norm_add_le _ _).trans (by simp [norm_mul])
        _ = (‖x‖ ^ m * ‖a (m + 1)‖) / ‖x‖ ^ 2 +
              (‖B‖ * (‖x‖ ^ m * ‖a m‖) + ‖C‖ * (‖x‖ ^ m * ‖a (m - 1)‖)) / ‖x‖ +
              ‖C‖ * (‖x‖ ^ m * ‖a m‖) := by ring
    · have h0' : Tendsto (fun m : ℕ ↦ ‖x‖ ^ m * ‖a m‖) atTop (𝓝 0) := by
        simpa using hterm 0
      have h1' : Tendsto (fun m : ℕ ↦ ‖x‖ ^ m * ‖a (m + 1)‖) atTop (𝓝 0) := hterm 1
      have hlim :
          Tendsto
            (fun m : ℕ ↦
              (‖x‖ ^ m * ‖a (m + 1)‖) / ‖x‖ ^ 2 +
                (‖B‖ * (‖x‖ ^ m * ‖a m‖) + ‖C‖ * (‖x‖ ^ m * ‖a (m - 1)‖)) / ‖x‖ +
                ‖C‖ * (‖x‖ ^ m * ‖a m‖))
            atTop (𝓝 ((0 / ‖x‖ ^ 2) + (‖B‖ * 0 + ‖C‖ * 0) / ‖x‖ + ‖C‖ * 0)) :=
        ((h1'.div_const _).add
          (((h0'.const_mul _).add (hterm_sub.const_mul _)).div_const _)).add
          (h0'.const_mul _)
      simpa using hlim
  exact rec3_hasSum_of_tendsto_rem ha1 ha2 ha3 hrec hx hden hsumm hrem

/-- Proposition 3.2 (closed-form solution): if $C \ne 0$, $r_1, r_2, r_3 \in K$ are pairwise
distinct roots satisfying $C x^3 + B x^2 + A x - 1 = C (x - r_1)(x - r_2)(x - r_3)$, and
$a_1 = a_2 = 0$, $a_3 = 1$, $a_n = A a_{n-1} + B a_{n-2} + C a_{n-3}$ for $n \ge 4$, then for
every $n \ge 1$,
$$a_n = \frac{r_1^{2-n}(r_2 - r_3) - r_2^{2-n}(r_1 - r_3) + r_3^{2-n}(r_1 - r_2)}
{C (r_1 - r_2)(r_1 - r_3)(r_2 - r_3)}.$$ -/
theorem rec3_closedForm {K : Type*} [Field K] {A B C r₁ r₂ r₃ : K} {a : ℕ → K}
    (ha1 : a 1 = 0) (ha2 : a 2 = 0) (ha3 : a 3 = 1)
    (hrec : ∀ n ≥ 4, a n = A * a (n - 1) + B * a (n - 2) + C * a (n - 3))
    (hC : C ≠ 0) (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (hpoly : ∀ x : K, C * x ^ 3 + B * x ^ 2 + A * x - 1 = C * (x - r₁) * (x - r₂) * (x - r₃)) :
    ∀ {n : ℕ}, 1 ≤ n →
      a n =
        (r₁ ^ (2 - (n : ℤ)) * (r₂ - r₃) - r₂ ^ (2 - (n : ℤ)) * (r₁ - r₃) +
            r₃ ^ (2 - (n : ℤ)) * (r₁ - r₂)) /
          (C * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) := by
  have hprod : C * r₁ * r₂ * r₃ = 1 := by
    have h0 := hpoly 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_sub] at h0
    calc
      C * r₁ * r₂ * r₃ = -(C * -r₁ * -r₂ * -r₃) := by ring
      _ = -(-1) := by rw [← h0]
      _ = 1 := by ring
  have hr1 : r₁ ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul, zero_mul] at hprod
    exact zero_ne_one hprod
  have hr2 : r₂ ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at hprod
    exact zero_ne_one hprod
  have hr3 : r₃ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact zero_ne_one hprod
  have hden : C * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hC (sub_ne_zero.mpr hr12)) (sub_ne_zero.mpr hr13))
      (sub_ne_zero.mpr hr23)
  have hroot : ∀ r : K, r ≠ 0 → C * r ^ 3 + B * r ^ 2 + A * r - 1 = 0 → ∀ k : ℤ,
      r ^ (2 - k) = A * r ^ (3 - k) + B * r ^ (4 - k) + C * r ^ (5 - k) := by
    intro r hr h0 k
    have h1 : 1 = A * r + B * r ^ 2 + C * r ^ 3 := by linear_combination -h0
    calc
      r ^ (2 - k) = r ^ (2 - k) * 1 := (mul_one _).symm
      _ = r ^ (2 - k) * (A * r + B * r ^ 2 + C * r ^ 3) := by rw [h1]
      _ = A * (r ^ (2 - k) * r ^ (1 : ℤ)) + B * (r ^ (2 - k) * r ^ (2 : ℤ)) +
            C * (r ^ (2 - k) * r ^ (3 : ℤ)) := by
          norm_cast
          ring
      _ = A * r ^ (3 - k) + B * r ^ (4 - k) + C * r ^ (5 - k) := by
          rw [← zpow_add₀ hr, ← zpow_add₀ hr, ← zpow_add₀ hr]
          ring_nf
  have hroot1 := hroot r₁ hr1 (by simpa using hpoly r₁)
  have hroot2 := hroot r₂ hr2 (by simpa using hpoly r₂)
  have hroot3 := hroot r₃ hr3 (by simpa using hpoly r₃)
  let f : ℤ → K := fun k ↦
    (r₁ ^ (2 - k) * (r₂ - r₃) - r₂ ^ (2 - k) * (r₁ - r₃) + r₃ ^ (2 - k) * (r₁ - r₂)) /
      (C * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))
  have hf_rec : ∀ k : ℤ, f k = A * f (k - 1) + B * f (k - 2) + C * f (k - 3) := by
    intro k
    dsimp [f]
    rw [hroot1 k, hroot2 k, hroot3 k]
    have e1 : 2 - (k - 1) = 3 - k := by ring
    have e2 : 2 - (k - 2) = 4 - k := by ring
    have e3 : 2 - (k - 3) = 5 - k := by ring
    rw [e1, e2, e3, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
    congr 1
    ring
  have hf1 : f 1 = 0 := by
    dsimp [f]
    have hnum : r₁ ^ (1 : ℤ) * (r₂ - r₃) - r₂ ^ (1 : ℤ) * (r₁ - r₃) +
        r₃ ^ (1 : ℤ) * (r₁ - r₂) = 0 := by
      simp only [zpow_one]
      ring
    rw [hnum, zero_div]
  have hf2 : f 2 = 0 := by
    dsimp [f]
    have hnum : r₁ ^ (0 : ℤ) * (r₂ - r₃) - r₂ ^ (0 : ℤ) * (r₁ - r₃) +
        r₃ ^ (0 : ℤ) * (r₁ - r₂) = 0 := by
      simp only [zpow_zero]
      ring
    rw [hnum, zero_div]
  have hf3 : f 3 = 1 := by
    dsimp [f]
    have hinv1 : r₁⁻¹ = C * r₂ * r₃ :=
      inv_eq_of_mul_eq_one_right (by linear_combination hprod)
    have hinv2 : r₂⁻¹ = C * r₁ * r₃ :=
      inv_eq_of_mul_eq_one_right (by linear_combination hprod)
    have hinv3 : r₃⁻¹ = C * r₁ * r₂ :=
      inv_eq_of_mul_eq_one_right (by linear_combination hprod)
    rw [zpow_neg_one, zpow_neg_one, zpow_neg_one, hinv1, hinv2, hinv3, div_eq_one_iff_eq hden]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn1
    · simpa [f, ha1] using hf1.symm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn1) with rfl | hn2
    · simp [ha2]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · simpa [f, ha3] using hf3.symm
    have hn4 : 4 ≤ n := Nat.succ_le_of_lt hn3
    have h1 := ih (n - 1) (by omega) (by omega)
    have h2 := ih (n - 2) (by omega) (by omega)
    have h3 := ih (n - 3) (by omega) (by omega)
    have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hc2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have hc3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    change a n = f (n : ℤ)
    rw [hrec n hn4, h1, h2, h3]
    change A * f ((n - 1 : ℕ) : ℤ) + B * f ((n - 2 : ℕ) : ℤ) + C * f ((n - 3 : ℕ) : ℤ) = f (n : ℤ)
    rw [hc1, hc2, hc3, ← hf_rec (n : ℤ)]

end Papers.arxiv_2107_01029
