module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Yu. Morozov, Oleg Kuzenkov, Simran
   K. Sandhu, "Global Optimisation in Hilbert Spaces using the Survival of the Fittest
   Algorithm", arXiv:2101.01485, https://arxiv.org/abs/2101.01485. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01485.HilbertBox
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Errata and Sharp Repairs for arXiv:2101.01485

This module formalizes compiling counterexamples and sharp repaired bounds for proof-step
inequalities in Morozov, Kuzenkov, and Sandhu, *Global Optimisation in Hilbert Spaces using the
Survival of the Fittest Algorithm* (`arXiv:2101.01485`).

## Main declarations

* `erratum_line318_boundary_counterexample` and `line318_repaired_bound`: boundary truncation of
  the target box inside the Hilbert cube (`min (ε / (c_n * 2^{n+1})) 1` replacing `2ε / (c_n 2^n)`).
* `erratum_line347_counterexample`, `erratum_line347_hilbertCube_counterexample`,
  `line347_repaired_bound`, and `line347_repaired_tendsto`: inclusion of the cardinality factor
  `|\overline{I_k}|` in the selection-failure probability upper bound, an infinite-dimensional
  Hilbert-cube realization satisfying the tail bound `∑' m, c (1 + m) ^ 2 ≤ ε ^ 2 / 2`, and
  verification that `k * r^k → 0` for `0 ≤ r < 1`.
* `tendsto_paperPhi_atBot`, `erratum_line359_368_erf_limit_and_ineq`, `oneDim_gaussian_ratio_eq`,
  `erratum_line354_missing_sqrt2_counterexample`, `oneDim_gaussian_ratio_ge`,
  `line356_repaired_product_ge`, and `line356_repaired_uniform_interior_tendsto`: oddness and `-1`
  limit of `erf`, explicit counterexamples to the unnormalized inequality and missing `1 / √2`
  scaling, the repaired factorized Gaussian ratio lower bound, and the uniform interior
  boundary-safe lower bound tending to `1`.

## Source correspondence

All references are to `main.tex` (`arXiv:2101.01485`):
* Line 318 (and lines 93, 99–118, 306–318): boundary truncation of `[x_n - ε/2^n, x_n + ε/2^n]`
  inside `[a_n - c_n/2, a_n + c_n/2]` in Theorem 1.
* Line 347: omitted cardinality factor `|\overline{I_k}|` in the selection probability bound of
  Theorem 2.
* Lines 354–368: confusion between `erf` and the standard normal CDF, `-∞` limit `-1 ≠ 0`,
  missing factor `1 / √2`, dropped product over coordinates, boundary truncation, and half-radius
  interior condition in Theorem 2.
-/

public section

namespace Papers.arxiv_2101_01485

open MeasureTheory Filter Set Real
open scoped Topology

private lemma interval_trunc_length_ge {a c x δ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Set.Icc (a - c / 2) (a + c / 2)) :
    min δ c ≤ min (a + c / 2) (x + δ) - max (a - c / 2) (x - δ) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith [hx.1, hx.2, min_le_left δ c, min_le_right δ c]

private lemma intervalIntegral_rpow_gaussian_eq_erf {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    (a b xbar : ℝ) :
    (∫ y in a..b, ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) =
      (√π / (2 * (√(Real.log ((k : ℝ) + 1) / 2) / R))) *
        (TauCeti.Real.erf ((b - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2)) -
          TauCeti.Real.erf ((a - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2))) := by
  have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
  have hlog : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos hk1
  set s : ℝ := √(Real.log ((k : ℝ) + 1) / 2) / R
  have hs : 0 < s := by positivity
  have hs_sq : s ^ 2 = Real.log ((k : ℝ) + 1) / (2 * R ^ 2) := by
    simp only [s, div_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.log ((k : ℝ) + 1) / 2)]
    ring
  have hfun : (fun y : ℝ ↦ ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) =
      fun y : ℝ ↦ rexp (-(s * y - s * xbar) ^ 2) := by
    ext y
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1
    calc
      Real.log ((k : ℝ) + 1) * (-(y - xbar) ^ 2 / (2 * R ^ 2))
          = -(Real.log ((k : ℝ) + 1) / (2 * R ^ 2) * (y - xbar) ^ 2) := by ring
      _ = -(s ^ 2 * (y - xbar) ^ 2) := by rw [hs_sq]
      _ = -(s * y - s * xbar) ^ 2 := by ring
  rw [hfun, intervalIntegral.integral_comp_mul_sub (fun τ : ℝ ↦ rexp (-τ ^ 2)) hs.ne' (s * xbar)]
  have hsplit : (∫ τ in (s * a - s * xbar)..(s * b - s * xbar), rexp (-τ ^ 2)) =
      (∫ τ in (0 : ℝ)..(s * b - s * xbar), rexp (-τ ^ 2)) -
        (∫ τ in (0 : ℝ)..(s * a - s * xbar), rexp (-τ ^ 2)) := by
    have hcont : Continuous fun τ : ℝ ↦ rexp (-τ ^ 2) := by fun_prop
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 (s * a - s * xbar))
      (hcont.intervalIntegrable (s * a - s * xbar) (s * b - s * xbar))
    linarith
  have hA : s * a - s * xbar = (a - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2) := by
    simp only [s]; ring
  have hB : s * b - s * xbar = (b - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2) := by
    simp only [s]; ring
  have hπ : √π ≠ 0 := by positivity
  rw [smul_eq_mul, hsplit, hA, hB]
  rw [TauCeti.Real.erf_def ((b - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2)),
    TauCeti.Real.erf_def ((a - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2))]
  field_simp

private lemma one_half_lt_erf_one : (1 / 2 : ℝ) < TauCeti.Real.erf 1 := by
  have hcont : Continuous fun τ : ℝ ↦ rexp (-τ ^ 2) := by fun_prop
  have h1 : (3 / 8 : ℝ) ≤ ∫ τ in (0 : ℝ)..(1 / 2), rexp (-τ ^ 2) := by
    have hle : ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 2), (3 / 4 : ℝ) ≤ rexp (-τ ^ 2) := fun τ hτ ↦ by
      have hsq : τ ^ 2 ≤ 1 / 4 := by nlinarith [hτ.1, hτ.2]
      linarith [Real.add_one_le_exp (-τ ^ 2)]
    have him := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      (continuous_const.intervalIntegrable 0 (1 / 2))
      (hcont.intervalIntegrable 0 (1 / 2)) hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at him
    linarith
  have h2 : (1 / 6 : ℝ) < ∫ τ in (1 / 2 : ℝ)..1, rexp (-τ ^ 2) := by
    have hexp_inv : (1 / 3 : ℝ) < rexp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact (one_div_lt_one_div (by norm_num) (Real.exp_pos 1)).mpr Real.exp_one_lt_three
    have hle : ∀ τ ∈ Set.Icc (1 / 2 : ℝ) 1, rexp (-1) ≤ rexp (-τ ^ 2) := fun τ hτ ↦
      Real.exp_le_exp.mpr (by nlinarith [hτ.1, hτ.2])
    have him := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      (continuous_const.intervalIntegrable (1 / 2) 1)
      (hcont.intervalIntegrable (1 / 2) 1) hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at him
    linarith
  have hsplit : (∫ τ in (0 : ℝ)..1, rexp (-τ ^ 2)) =
      (∫ τ in (0 : ℝ)..(1 / 2), rexp (-τ ^ 2)) + ∫ τ in (1 / 2 : ℝ)..1, rexp (-τ ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)).symm
  have hpi : √π < 2 := by
    calc
      √π < √(2 ^ 2) := Real.sqrt_lt_sqrt Real.pi_nonneg (by linarith [Real.pi_lt_four])
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hfac : 1 < 2 / √π := (one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)).mpr hpi
  have hint : (13 / 24 : ℝ) < ∫ τ in (0 : ℝ)..1, rexp (-τ ^ 2) := by linarith
  rw [TauCeti.Real.erf_def]
  nlinarith

private lemma erf_one_gt_90_div_119 : (90 / 119 : ℝ) < TauCeti.Real.erf 1 := by
  have hcont : Continuous fun τ : ℝ ↦ rexp (-τ ^ 2) := by fun_prop
  let g : ℕ → ℝ := fun i ↦ (i : ℝ) / 8
  have hsum_eq :
      (∑ i ∈ Finset.range 8, ∫ τ in g i..g (i + 1), rexp (-τ ^ 2)) =
        ∫ τ in (0 : ℝ)..1, rexp (-τ ^ 2) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := g) (n := 8)
      (f := fun τ : ℝ ↦ rexp (-τ ^ 2)) fun k _ ↦ hcont.intervalIntegrable (g k) (g (k + 1))
    simpa [g] using h
  have hterm : ∀ i ∈ Finset.range 8,
      (1 / 8 : ℝ) * (1 - g (i + 1) ^ 2 / 4) ^ 4 ≤ ∫ τ in g i..g (i + 1), rexp (-τ ^ 2) := by
    intro i hi
    have hi_lt : i < 8 := Finset.mem_range.mp hi
    have hgi_nonneg : 0 ≤ g i := by simp only [g]; positivity
    have hgi1_le : g (i + 1) ≤ 1 := by
      simp only [g]
      have hcast : ((i + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hi_lt
      linarith
    have hgi_le : g i ≤ g (i + 1) := by
      simp only [g]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by norm_num)
    have hle : ∀ τ ∈ Set.Icc (g i) (g (i + 1)),
        (1 - g (i + 1) ^ 2 / 4) ^ 4 ≤ rexp (-τ ^ 2) := by
      intro τ hτ
      have hτ_nonneg : 0 ≤ τ := hgi_nonneg.trans hτ.1
      have hτ_sq : τ ^ 2 ≤ g (i + 1) ^ 2 := pow_le_pow_left₀ hτ_nonneg hτ.2 2
      have hbase_nonneg : 0 ≤ 1 - g (i + 1) ^ 2 / 4 := by nlinarith [hgi_nonneg, hgi1_le]
      have hbase_le : 1 - g (i + 1) ^ 2 / 4 ≤ rexp (-(τ ^ 2 / 4)) := by
        linarith [Real.add_one_le_exp (-(τ ^ 2 / 4))]
      have hpow : (1 - g (i + 1) ^ 2 / 4) ^ 4 ≤ (rexp (-(τ ^ 2 / 4))) ^ 4 :=
        pow_le_pow_left₀ hbase_nonneg hbase_le 4
      rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (-(τ ^ 2 / 4)) = -τ ^ 2 by ring] at hpow
    have him := intervalIntegral.integral_mono_on (μ := volume) hgi_le
      (continuous_const.intervalIntegrable (g i) (g (i + 1)))
      (hcont.intervalIntegrable (g i) (g (i + 1))) hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at him
    have hdiff : g (i + 1) - g i = 1 / 8 := by simp only [g]; push_cast; ring
    rwa [hdiff] at him
  have hsum_le : (∑ i ∈ Finset.range 8, (1 / 8 : ℝ) * (1 - g (i + 1) ^ 2 / 4) ^ 4) ≤
      ∫ τ in (0 : ℝ)..1, rexp (-τ ^ 2) :=
    hsum_eq ▸ Finset.sum_le_sum hterm
  have hsum_val : (5921453585 / 8589934592 : ℝ) ≤ ∫ τ in (0 : ℝ)..1, rexp (-τ ^ 2) := by
    have hnum : (5921453585 / 8589934592 : ℝ) =
        ∑ i ∈ Finset.range 8, (1 / 8 : ℝ) * (1 - g (i + 1) ^ 2 / 4) ^ 4 := by
      simp only [g]
      norm_num [Finset.sum_range_succ]
    linarith
  have hpi : √π < 1773 / 1000 := by
    calc
      √π < √((1773 / 1000 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt Real.pi_nonneg (by linarith [Real.pi_lt_d4])
      _ = 1773 / 1000 := Real.sqrt_sq (by norm_num)
  have hfac : (2000 / 1773 : ℝ) < 2 / √π := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    linarith
  have hint_pos : 0 < ∫ τ in (0 : ℝ)..1, rexp (-τ ^ 2) := by linarith
  rw [TauCeti.Real.erf_def]
  nlinarith

private lemma tendsto_sqrt_atTop : Tendsto (fun x : ℝ ↦ √x) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards [eventually_ge_atTop (max B 0 ^ 2)] with x hx
  exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hx)

/-! ### Boundary truncation in the coordinate-wise step-probability bound -/

/-- When a target point lies on the boundary of the box `[-c₁/2, c₁/2]`, the true truncated
coordinate interval `[-c₁/2, c₁/2] ∩ [x₁ - ε/2, x₁ + ε/2]` has length `ε/2` rather than `ε`.
With `N = 1`, `k = 1`, `c₁ = 1`, `R = 101/100`, `ε = 1/4 < 1/2` (satisfying
`R^2 - c₁^2 ≤ ε^2/2`), `x₁ = 1/2`, and `xbar₁ = 0`, the true step probability is strictly smaller
than `(k + 1) ^ (-1/2) * (2ε / (c₁ * 2))`. -/
theorem erratum_line318_boundary_counterexample :
    let c : ℝ := 1
    let R : ℝ := 101 / 100
    let ε : ℝ := 1 / 4
    let x : ℝ := c / 2
    let xbar : ℝ := 0
    let k : ℕ := 1
    let l : ℝ := max (-c / 2) (x - ε / 2)
    let u : ℝ := min (c / 2) (x + ε / 2)
    0 < c ∧ c ^ 2 < R ^ 2 ∧ R ^ 2 - c ^ 2 ≤ ε ^ 2 / 2 ∧ ε < 1 / 2 ∧
      x ∈ Set.Icc (-c / 2) (c / 2) ∧ xbar ∈ Set.Icc (-c / 2) (c / 2) ∧
      (∫ y in l..u, ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
          (∫ y in (-c / 2)..(c / 2), ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) <
        ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((2 * ε) / (c * 2 ^ 1)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  have hlu : max (-(1 : ℝ) / 2) (1 / 2 - (1 / 4) / 2) = 3 / 8 := by norm_num
  have huu : min ((1 : ℝ) / 2) (1 / 2 + (1 / 4) / 2) = 1 / 2 := by norm_num
  rw [hlu, huu]
  have hcont : Continuous fun y : ℝ ↦ ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2)) :=
    by fun_prop
  have hnum_le :
      (∫ y in (3 / 8 : ℝ)..(1 / 2),
        ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2))) ≤ 1 / 8 := by
    have hle : ∀ y ∈ Set.Icc (3 / 8 : ℝ) (1 / 2),
        ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2)) ≤ 1 := fun y _ ↦
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    have him := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      (hcont.intervalIntegrable (3 / 8) (1 / 2))
      (continuous_const.intervalIntegrable (3 / 8) (1 / 2)) hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at him
    linarith
  have hden_ge : (2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      ∫ y in (-(1 : ℝ) / 2)..(1 / 2),
        ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2)) := by
    have hge : ∀ y ∈ Set.Icc (-(1 : ℝ) / 2) (1 / 2),
        (2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤
          ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2)) := by
      intro y hy
      have hy_sq : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
      have hexp : -(1 / 8 : ℝ) ≤ -(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2) := by
        rw [sub_zero]
        norm_num
        linarith
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have him := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      (continuous_const.intervalIntegrable (-1 / 2) (1 / 2))
      (hcont.intervalIntegrable (-1 / 2) (1 / 2)) hge
    rw [intervalIntegral.integral_const, smul_eq_mul] at him
    linarith
  have hpow_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < (2 : ℝ) ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hden_gt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) <
      ∫ y in (-(1 : ℝ) / 2)..(1 / 2),
        ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2)) :=
    lt_of_lt_of_le hpow_lt hden_ge
  have hdiv_lt :
      (∫ y in (3 / 8 : ℝ)..(1 / 2),
          ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2))) /
        (∫ y in (-(1 : ℝ) / 2)..(1 / 2),
          ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2))) <
      (1 / 8) / (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      (∫ y in (3 / 8 : ℝ)..(1 / 2),
            ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2))) /
          (∫ y in (-(1 : ℝ) / 2)..(1 / 2),
            ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2)))
          ≤ (1 / 8) /
              (∫ y in (-(1 : ℝ) / 2)..(1 / 2),
                ((1 : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (101 / 100 : ℝ) ^ 2))) :=
        div_le_div_of_nonneg_right hnum_le (lt_trans hpow_pos hden_gt).le
      _ < (1 / 8) / (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        div_lt_div_of_pos_left (by norm_num) hpow_pos hden_gt
  have hrhs : (1 / 8 : ℝ) / (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
      ((1 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((2 * (1 / 4)) / (1 * 2 ^ 1)) := by
    have hmul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num]
      norm_num
    rw [show ((1 : ℝ) + 1) = 2 by norm_num, div_eq_iff hpow_pos.ne']
    nlinarith [hmul]
  linarith

/-- Sharp repaired coordinate-wise probability lower bound on the truncated intervals
`[a_n - c_n/2, a_n + c_n/2] ∩ [x_n - ε/2^{n+1}, x_n + ε/2^{n+1}]` for any center `a`, box side
lengths `c_n > 0` satisfying `∑ n, c_n^2 ≤ R^2`, and points `x, xbar` in the box. -/
theorem line318_repaired_bound {N : ℕ} (k : ℕ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (a c x xbar : Fin N → ℝ) (hc : ∀ n, 0 < c n) (hsum : ∑ n, c n ^ 2 ≤ R ^ 2)
    (hx : ∀ n, x n ∈ Set.Icc (a n - c n / 2) (a n + c n / 2))
    (hxbar : ∀ n, xbar n ∈ Set.Icc (a n - c n / 2) (a n + c n / 2)) :
    ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ∏ n : Fin N, min (ε / (c n * 2 ^ (n.1 + 1))) 1 ≤
      ∏ n : Fin N,
        (∫ y in max (a n - c n / 2) (x n - ε / 2 ^ (n.1 + 1))..
            min (a n + c n / 2) (x n + ε / 2 ^ (n.1 + 1)),
          ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) /
        (∫ y in (a n - c n / 2)..(a n + c n / 2),
          ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hcoord : ∀ n : Fin N,
      ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2)) * min (ε / (c n * 2 ^ (n.1 + 1))) 1 ≤
        (∫ y in max (a n - c n / 2) (x n - ε / 2 ^ (n.1 + 1))..
            min (a n + c n / 2) (x n + ε / 2 ^ (n.1 + 1)),
          ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) /
        (∫ y in (a n - c n / 2)..(a n + c n / 2),
          ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) := by
    intro n
    set δ : ℝ := ε / 2 ^ (n.1 + 1)
    set l : ℝ := max (a n - c n / 2) (x n - δ)
    set u : ℝ := min (a n + c n / 2) (x n + δ)
    have hδ : 0 < δ := by positivity
    have hlu : l ≤ u :=
      le_trans (max_le (hx n).1 (by linarith)) (le_min (hx n).2 (by linarith))
    have hcont : Continuous fun y : ℝ ↦ ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2)) := by
      fun_prop
    have hbox_le : ∀ y ∈ Set.Icc (a n - c n / 2) (a n + c n / 2),
        ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2)) ≤
          ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2)) := by
      intro y hy
      have hdiff : |y - xbar n| ≤ c n := abs_le.mpr
        ⟨by linarith [hy.1, (hxbar n).2], by linarith [hy.2, (hxbar n).1]⟩
      have hsq : (y - xbar n) ^ 2 ≤ c n ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (abs_le.mp hdiff).1 (abs_le.mp hdiff).2
      exact Real.rpow_le_rpow_of_exponent_le hk1
        (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
    have hIcc_sub : Set.Icc l u ⊆ Set.Icc (a n - c n / 2) (a n + c n / 2) := fun y hy ↦
      ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
    have hnum_ge : (u - l) * ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2)) ≤
        ∫ y in l..u, ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2)) := by
      have him := intervalIntegral.integral_mono_on (μ := volume) hlu
        (continuous_const.intervalIntegrable l u) (hcont.intervalIntegrable l u)
        fun y hy ↦ hbox_le y (hIcc_sub hy)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using him
    have hlen : min δ (c n) ≤ u - l := interval_trunc_length_ge hδ (hx n)
    have hnum_min : min δ (c n) * ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2)) ≤
        ∫ y in l..u, ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2)) :=
      le_trans (mul_le_mul_of_nonneg_right hlen (by positivity)) hnum_ge
    have hden_le : (∫ y in (a n - c n / 2)..(a n + c n / 2),
        ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) ≤ c n := by
      have him := intervalIntegral.integral_mono_on (μ := volume) (by linarith [hc n])
        (hcont.intervalIntegrable (a n - c n / 2) (a n + c n / 2))
        (continuous_const.intervalIntegrable (a n - c n / 2) (a n + c n / 2))
        fun y _ ↦ Real.rpow_le_one_of_one_le_of_nonpos hk1
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at him
      linarith
    have hden_pos : 0 < ∫ y in (a n - c n / 2)..(a n + c n / 2),
        ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2)) := by
      have him := intervalIntegral.integral_mono_on (μ := volume) (by linarith [hc n])
        (continuous_const.intervalIntegrable (a n - c n / 2) (a n + c n / 2))
        (hcont.intervalIntegrable (a n - c n / 2) (a n + c n / 2)) hbox_le
      rw [intervalIntegral.integral_const, smul_eq_mul] at him
      have hpos : 0 < (a n + c n / 2 - (a n - c n / 2)) *
          ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2)) := mul_pos (by linarith [hc n]) (by positivity)
      exact lt_of_lt_of_le hpos him
    have hmin_div : min (ε / (c n * 2 ^ (n.1 + 1))) 1 = min δ (c n) / c n := by
      rw [show (ε / (c n * 2 ^ (n.1 + 1))) = δ / c n by simp only [δ]; ring,
        ← div_self (hc n).ne', min_div_div_right (hc n).le]
    calc
      ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2)) * min (ε / (c n * 2 ^ (n.1 + 1))) 1
          = (min δ (c n) * ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2))) / c n := by
        rw [hmin_div]; ring
      _ ≤ (∫ y in l..u, ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) /
            (∫ y in (a n - c n / 2)..(a n + c n / 2),
              ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) :=
        div_le_div₀ (intervalIntegral.integral_nonneg hlu fun _ _ ↦ by positivity)
          hnum_min hden_pos hden_le
  have hmin_nonneg : ∀ n : Fin N, 0 ≤ min (ε / (c n * 2 ^ (n.1 + 1))) 1 := fun n ↦
    le_min (div_nonneg hε.le (mul_nonneg (hc n).le (by positivity))) zero_le_one
  have hprod : ∏ n : Fin N,
        ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2)) * min (ε / (c n * 2 ^ (n.1 + 1))) 1 ≤
      ∏ n : Fin N,
        (∫ y in max (a n - c n / 2) (x n - ε / 2 ^ (n.1 + 1))..
            min (a n + c n / 2) (x n + ε / 2 ^ (n.1 + 1)),
          ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) /
        (∫ y in (a n - c n / 2)..(a n + c n / 2),
          ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) :=
    Finset.prod_le_prod₀
      (fun n _ ↦ mul_nonneg (by positivity) (hmin_nonneg n))
      fun n _ ↦ hcoord n
  rw [Finset.prod_mul_distrib] at hprod
  have hpow_prod : ∏ n : Fin N, ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2)) =
      ((k : ℝ) + 1) ^ (∑ n : Fin N, -c n ^ 2 / (2 * R ^ 2)) :=
    (Real.rpow_sum_of_pos hk_pos (fun n : Fin N ↦ -c n ^ 2 / (2 * R ^ 2)) Finset.univ).symm
  have hexp_ge : -(1 / 2 : ℝ) ≤ ∑ n : Fin N, -c n ^ 2 / (2 * R ^ 2) := by
    have hdiv : -(R ^ 2) / (2 * R ^ 2) ≤ (-(∑ n : Fin N, c n ^ 2)) / (2 * R ^ 2) :=
      div_le_div_of_nonneg_right (neg_le_neg hsum) (by positivity)
    have hhalf : -(1 / 2 : ℝ) = -(R ^ 2) / (2 * R ^ 2) := by field_simp
    rw [← Finset.sum_div]
    simp_rw [Finset.sum_neg_distrib]
    linarith
  have hrpow_le : ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
      ∏ n : Fin N, ((k : ℝ) + 1) ^ (-c n ^ 2 / (2 * R ^ 2)) := by
    rw [hpow_prod]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hexp_ge
  have hmin_prod_nonneg : 0 ≤ ∏ n : Fin N, min (ε / (c n * 2 ^ (n.1 + 1))) 1 :=
    Finset.prod_nonneg fun n _ ↦ hmin_nonneg n
  exact le_trans (mul_le_mul_of_nonneg_right hrpow_le hmin_prod_nonneg) hprod

/-! ### Omitted cardinality factor in reference-point selection -/

/-- Counterexample with `k = 4` points, one inside the target neighborhood (`J z₀ = 2`) and
three outside (`J z₁ = J z₂ = J z₃ = 3/2 = J₀`), showing that omitting `|\overline{I_k}|`
falsifies the strict upper bound `(J₀ / J p)^k`. -/
theorem erratum_line347_counterexample :
    let k : ℕ := 4
    let J : Fin 4 → ℝ := ![2, 3 / 2, 3 / 2, 3 / 2]
    let J₀ : ℝ := 3 / 2
    let Ibar : Finset (Fin 4) := {1, 2, 3}
    (∑ j ∈ Ibar, J j ^ k) / (∑ j : Fin 4, J j ^ k) > (J₀ / J 0) ^ k := by
  norm_num [Fin.sum_univ_four]

/-- Realization of the selection-ratio counterexample on an infinite-dimensional Hilbert cube
`hilbertCube 0 c` (`c 0 = 1`, `c (n + 1) = (1 / 8) * (1 / 2) ^ n`) with `ε = 1 / 4 < 1 / 2`,
satisfying `∑' m, c (1 + m) ^ 2 = 1 / 48 ≤ ε ^ 2 / 2`, coordinate-cylinder neighborhood
`ω = cube ∩ {y | |y 0| ≤ 1 / 8} ⊆ Metric.ball 0 ε`, and strictly positive continuous objective
`J z = 2 / (1 + (64 / 3) * ‖z‖ ^ 2)` attaining a unique global maximum `2` at `0`. The exact
off-neighborhood supremum is `J₀ = 3 / 2` (`IsLUB (J '' (cube \ ω)) (3 / 2)`), yet `k = 4`
distinct points (`z 0 = 0 ∈ ω` and three distinct points `z 1, z 2, z 3 ∈ cube \ ω` near
`lp.single 2 0 (1 / 8)`) violate the unscaled bound `(J₀ / J (z 0)) ^ k`. -/
theorem erratum_line347_hilbertCube_counterexample :
    let c : Ell2 :=
      ⟨fun n : ℕ ↦ if n = 0 then 1 else (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n - 1), by
        refine memℓp_gen ?_
        have hgeom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        refine (summable_nat_add_iff 1).mp ?_
        refine (hgeom.mul_left ((1 / 8 : ℝ) ^ 2)).congr fun n ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n)]
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num⟩
    let cube : Set Ell2 := hilbertCube 0 c
    let ε : ℝ := 1 / 4
    let N : ℕ := 1
    let J : Ell2 → ℝ := fun z ↦ 2 / (1 + (64 / 3 : ℝ) * ‖z‖ ^ 2)
    let ω : Set Ell2 := cube ∩ {y : Ell2 | |y 0| ≤ ε / 2 ^ 1}
    let J₀ : ℝ := 3 / 2
    let k : ℕ := 4
    let z : Fin 4 → Ell2 :=
      ![0, lp.single 2 0 (1 / 8 + 1 / 1000), lp.single 2 0 (1 / 8 + 2 / 1000),
        lp.single 2 0 (1 / 8 + 3 / 1000)]
    let Ibar : Finset (Fin 4) := {1, 2, 3}
    (∀ n : ℕ, 0 < c n) ∧ cube.Infinite ∧ 0 < ε ∧ ε < 1 / 2 ∧
      (∑' m : ℕ, c (N + m) ^ 2 ≤ ε ^ 2 / 2) ∧
      Continuous J ∧ (∀ y : Ell2, 0 < J y) ∧
      (0 : Ell2) ∈ cube ∧ (∀ y ∈ cube, y ≠ 0 → J y < J 0) ∧
      ω ⊆ Metric.ball (0 : Ell2) ε ∧
      Function.Injective z ∧ z 0 ∈ ω ∧ (∀ j ∈ Ibar, z j ∈ cube \ ω) ∧
      IsLUB (J '' (cube \ ω)) J₀ ∧ sSup (J '' (cube \ ω)) = J₀ ∧ J₀ < J (z 0) ∧
      (∑ j ∈ Ibar, J (z j) ^ k) / (∑ j : Fin 4, J (z j) ^ k) > (J₀ / J (z 0)) ^ k := by
  dsimp only
  let c : Ell2 :=
    ⟨fun n : ℕ ↦ if n = 0 then 1 else (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n - 1), by
      refine memℓp_gen ?_
      have hgeom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine (summable_nat_add_iff 1).mp ?_
      refine (hgeom.mul_left ((1 / 8 : ℝ) ^ 2)).congr fun n ↦ ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n)]
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num⟩
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by
    cases n with
    | zero => simp [c]
    | succ m =>
      change (0 : ℝ) < if m + 1 = 0 then 1 else (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (m + 1 - 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      positivity
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦ (hc_pos n).le
  have hc0 : c 0 = 1 := rfl
  have hcube_inf : (hilbertCube 0 c).Infinite := infinite_hilbertCube_of_pos hc_pos
  have htail_le : (∑' m : ℕ, c (1 + m) ^ 2) ≤ (1 / 4 : ℝ) ^ 2 / 2 := by
    have heq : (fun m : ℕ ↦ c (1 + m) ^ 2) = fun m : ℕ ↦ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ m := by
      ext m
      change (if 1 + m = 0 then (1 : ℝ) else (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (1 + m - 1)) ^ 2 =
        (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ m
      simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hden_pos : ∀ y : Ell2, 0 < 1 + (64 / 3 : ℝ) * ‖y‖ ^ 2 := fun y ↦ by positivity
  have hcont : Continuous fun y : Ell2 ↦ 2 / (1 + (64 / 3 : ℝ) * ‖y‖ ^ 2) :=
    continuous_const.div (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
      fun y ↦ (hden_pos y).ne'
  have hJ_pos : ∀ y : Ell2, 0 < 2 / (1 + (64 / 3 : ℝ) * ‖y‖ ^ 2) := fun y ↦
    div_pos two_pos (hden_pos y)
  have h0_mem : (0 : Ell2) ∈ hilbertCube 0 c := self_mem_hilbertCube 0 c hc_nn
  have hmax_uniq : ∀ y ∈ hilbertCube 0 c, y ≠ 0 →
      2 / (1 + (64 / 3 : ℝ) * ‖y‖ ^ 2) < 2 / (1 + (64 / 3 : ℝ) * ‖(0 : Ell2)‖ ^ 2) := by
    intro y _ hy0
    have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, div_one, div_lt_iff₀ (hden_pos y)]
    nlinarith [sq_pos_of_pos hnorm_pos]
  have hnbhd : hilbertCube 0 c ∩ {y : Ell2 | |y 0| ≤ (1 / 4 : ℝ) / 2 ^ 1} ⊆
      Metric.ball (0 : Ell2) (1 / 4) := by
    intro y ⟨hy_cube, hy_coord⟩
    refine Metric.mem_ball.mpr (dist_lt_of_coord_sub_le_two_pow (by norm_num) htail_le
      hy_cube h0_mem fun n hn ↦ ?_)
    have hn0 : n = 0 := by omega
    subst hn0
    simpa [sub_zero, pow_one] using hy_coord
  have hz0_mem :
      (![0, lp.single 2 0 (1 / 8 + 1 / 1000), lp.single 2 0 (1 / 8 + 2 / 1000),
        lp.single 2 0 (1 / 8 + 3 / 1000)] : Fin 4 → Ell2) 0 ∈
        hilbertCube 0 c ∩ {y : Ell2 | |y 0| ≤ (1 / 4 : ℝ) / 2 ^ 1} := by
    refine ⟨h0_mem, ?_⟩
    simp [Set.mem_ofPred_eq]
    norm_num
  have hsingle_mem : ∀ r : ℝ, 1 / 8 < r → r ≤ 1 / 2 →
      (lp.single 2 0 r : Ell2) ∈ hilbertCube 0 c \
        (hilbertCube 0 c ∩ {y : Ell2 | |y 0| ≤ (1 / 4 : ℝ) / 2 ^ 1}) := by
    intro r hr1 hr2
    have hcube : (lp.single 2 0 r : Ell2) ∈ hilbertCube 0 c := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply, sub_zero, hc0,
          abs_of_pos (by linarith)]
        linarith
      · rw [lp.single_apply_ne (hij := hn), lp.coeFn_zero, Pi.zero_apply, sub_zero, abs_zero]
        exact div_nonneg (hc_nn n) zero_le_two
    refine ⟨hcube, fun hmem ↦ ?_⟩
    have h0le : |(lp.single 2 0 r : Ell2) 0| ≤ (1 / 4 : ℝ) / 2 ^ 1 := hmem.2
    rw [lp.single_apply_self, abs_of_pos (by linarith)] at h0le
    linarith
  have hz_inj : Function.Injective
      (![0, lp.single 2 0 (1 / 8 + 1 / 1000), lp.single 2 0 (1 / 8 + 2 / 1000),
        lp.single 2 0 (1 / 8 + 3 / 1000)] : Fin 4 → Ell2) := by
    intro i j hij
    have heval := congrArg (fun w : Ell2 ↦ w 0) hij
    fin_cases i <;> fin_cases j <;> simp at heval ⊢ <;> norm_num at heval
  have hIbar_mem : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      (![0, lp.single 2 0 (1 / 8 + 1 / 1000), lp.single 2 0 (1 / 8 + 2 / 1000),
        lp.single 2 0 (1 / 8 + 3 / 1000)] : Fin 4 → Ell2) j ∈
        hilbertCube 0 c \ (hilbertCube 0 c ∩ {y : Ell2 | |y 0| ≤ (1 / 4 : ℝ) / 2 ^ 1}) := by
    intro j hj
    fin_cases hj
    · exact hsingle_mem _ (by norm_num) (by norm_num)
    · exact hsingle_mem _ (by norm_num) (by norm_num)
    · exact hsingle_mem _ (by norm_num) (by norm_num)
  have houtside_le : ∀ y ∈ hilbertCube 0 c \
      (hilbertCube 0 c ∩ {y : Ell2 | |y 0| ≤ (1 / 4 : ℝ) / 2 ^ 1}),
      2 / (1 + (64 / 3 : ℝ) * ‖y‖ ^ 2) ≤ 3 / 2 := by
    intro y ⟨hy_cube, hy_not⟩
    have hy0_gt : (1 / 8 : ℝ) < |y 0| := by
      by_contra hle
      refine hy_not ⟨hy_cube, ?_⟩
      change |y 0| ≤ (1 / 4 : ℝ) / 2 ^ 1
      linarith [not_lt.mp hle]
    have hnorm_gt : (1 / 8 : ℝ) < ‖y‖ := lt_of_lt_of_le hy0_gt (abs_apply_le_norm_ell2 y 0)
    have hsq : (1 / 64 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith
    rw [div_le_iff₀ (hden_pos y)]
    linarith
  have hLUB : IsLUB
      ((fun z : Ell2 ↦ 2 / (1 + (64 / 3 : ℝ) * ‖z‖ ^ 2)) ''
        (hilbertCube 0 c \ (hilbertCube 0 c ∩ {y : Ell2 | |y 0| ≤ (1 / 4 : ℝ) / 2 ^ 1})))
      (3 / 2) := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact houtside_le y hy
    · let seq : ℕ → Ell2 := fun m ↦ lp.single 2 0 (1 / 8 + 1 / ((m : ℝ) + 10))
      have hseq_mem : ∀ m : ℕ, seq m ∈ hilbertCube 0 c \
          (hilbertCube 0 c ∩ {y : Ell2 | |y 0| ≤ (1 / 4 : ℝ) / 2 ^ 1}) := fun m ↦ by
        refine hsingle_mem _ (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 10) by positivity]) ?_
        have h10 : (10 : ℝ) ≤ (m : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hinv : 1 / ((m : ℝ) + 10) ≤ 1 / 10 :=
          one_div_le_one_div_of_le (by norm_num) h10
        linarith
      have hseq_le : ∀ m : ℕ, 2 / (1 + (64 / 3 : ℝ) * ‖seq m‖ ^ 2) ≤ b := fun m ↦
        hb ⟨seq m, hseq_mem m, rfl⟩
      have hnorm_seq : ∀ m : ℕ, ‖seq m‖ = 1 / 8 + 1 / ((m : ℝ) + 10) := fun m ↦ by
        dsimp [seq]
        rw [lp.norm_single (by norm_num), Real.norm_of_nonneg (by positivity)]
      have hinv_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 10)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hnorm_lim : Tendsto (fun m : ℕ ↦ ‖seq m‖) atTop (𝓝 (1 / 8)) := by
        simpa only [add_zero] using
          ((tendsto_const_nhds (x := (1 / 8 : ℝ))).add hinv_lim).congr
            fun m ↦ (hnorm_seq m).symm
      have hJ_lim : Tendsto (fun m : ℕ ↦ 2 / (1 + (64 / 3 : ℝ) * ‖seq m‖ ^ 2)) atTop
          (𝓝 (3 / 2)) := by
        have hden_lim : Tendsto (fun m : ℕ ↦ 1 + (64 / 3 : ℝ) * ‖seq m‖ ^ 2) atTop
            (𝓝 (1 + (64 / 3 : ℝ) * (1 / 8 : ℝ) ^ 2)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul (hnorm_lim.pow 2))
        have hval := (tendsto_const_nhds (x := (2 : ℝ))).div hden_lim (by norm_num)
        rw [show (2 : ℝ) / (1 + (64 / 3 : ℝ) * (1 / 8 : ℝ) ^ 2) = 3 / 2 by norm_num] at hval
        exact hval.congr fun m ↦ Pi.div_apply _ _ m
      exact le_of_tendsto hJ_lim (Eventually.of_forall hseq_le)
  have hsSup_eq : sSup
      ((fun z : Ell2 ↦ 2 / (1 + (64 / 3 : ℝ) * ‖z‖ ^ 2)) ''
        (hilbertCube 0 c \ (hilbertCube 0 c ∩ {y : Ell2 | |y 0| ≤ (1 / 4 : ℝ) / 2 ^ 1}))) =
      3 / 2 :=
    hLUB.csSup_eq ⟨_, ⟨_, hIbar_mem 1 (by simp), rfl⟩⟩
  have hJ0_lt : (3 / 2 : ℝ) <
      2 / (1 + (64 / 3 : ℝ) * ‖(![0, lp.single 2 0 (1 / 8 + 1 / 1000),
        lp.single 2 0 (1 / 8 + 2 / 1000),
        lp.single 2 0 (1 / 8 + 3 / 1000)] : Fin 4 → Ell2) 0‖ ^ 2) := by
    norm_num
  have hratio :
      (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
          (2 / (1 + (64 / 3 : ℝ) * ‖(![0, lp.single 2 0 (1 / 8 + 1 / 1000),
            lp.single 2 0 (1 / 8 + 2 / 1000),
            lp.single 2 0 (1 / 8 + 3 / 1000)] : Fin 4 → Ell2) j‖ ^ 2)) ^ 4) /
        (∑ j : Fin 4,
          (2 / (1 + (64 / 3 : ℝ) * ‖(![0, lp.single 2 0 (1 / 8 + 1 / 1000),
            lp.single 2 0 (1 / 8 + 2 / 1000),
            lp.single 2 0 (1 / 8 + 3 / 1000)] : Fin 4 → Ell2) j‖ ^ 2)) ^ 4) >
        ((3 / 2 : ℝ) / (2 / (1 + (64 / 3 : ℝ) * ‖(![0, lp.single 2 0 (1 / 8 + 1 / 1000),
          lp.single 2 0 (1 / 8 + 2 / 1000),
          lp.single 2 0 (1 / 8 + 3 / 1000)] : Fin 4 → Ell2) 0‖ ^ 2))) ^ 4 := by
    have hnorm1 : ‖(lp.single 2 0 (1 / 8 + 1 / 1000 : ℝ) : Ell2)‖ = 1 / 8 + 1 / 1000 := by
      rw [lp.norm_single (by norm_num), Real.norm_of_nonneg (by norm_num)]
    have hnorm2 : ‖(lp.single 2 0 (1 / 8 + 2 / 1000 : ℝ) : Ell2)‖ = 1 / 8 + 2 / 1000 := by
      rw [lp.norm_single (by norm_num), Real.norm_of_nonneg (by norm_num)]
    have hnorm3 : ‖(lp.single 2 0 (1 / 8 + 3 / 1000 : ℝ) : Ell2)‖ = 1 / 8 + 3 / 1000 := by
      rw [lp.norm_single (by norm_num), Real.norm_of_nonneg (by norm_num)]
    let z : Fin 4 → Ell2 :=
      ![0, lp.single 2 0 (1 / 8 + 1 / 1000), lp.single 2 0 (1 / 8 + 2 / 1000),
        lp.single 2 0 (1 / 8 + 3 / 1000)]
    have hz0 : z 0 = 0 := rfl
    have hz1 : z 1 = lp.single 2 0 (1 / 8 + 1 / 1000) := rfl
    have hz2 : z 2 = lp.single 2 0 (1 / 8 + 2 / 1000) := rfl
    have hz3 : z 3 = lp.single 2 0 (1 / 8 + 3 / 1000) := rfl
    change
      (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)),
          (2 / (1 + (64 / 3 : ℝ) * ‖z j‖ ^ 2)) ^ 4) /
        (∑ j : Fin 4, (2 / (1 + (64 / 3 : ℝ) * ‖z j‖ ^ 2)) ^ 4) >
        ((3 / 2 : ℝ) / (2 / (1 + (64 / 3 : ℝ) * ‖z 0‖ ^ 2))) ^ 4
    rw [Fin.sum_univ_four,
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.sum_singleton]
    rw [hz0, hz1, hz2, hz3, norm_zero, hnorm1, hnorm2, hnorm3]
    norm_num
  exact ⟨hc_pos, hcube_inf, by norm_num, by norm_num, htail_le, hcont, hJ_pos, h0_mem,
    hmax_uniq, hnbhd, hz_inj, hz0_mem, hIbar_mem, hLUB, hsSup_eq, hJ0_lt, hratio⟩

/-- Repaired selection-failure upper bound restoring the cardinality factor `Ibar.card`. -/
theorem line347_repaired_bound {α : Type*} [Fintype α] (Ibar : Finset α) (p : α) (k : ℕ)
    (J : α → ℝ) (J₀ : ℝ) (hp_pos : 0 < J p) (hJ_nonneg : ∀ j, 0 ≤ J j)
    (hJ_le : ∀ j ∈ Ibar, J j ≤ J₀) :
    (∑ j ∈ Ibar, J j ^ k) / (∑ j : α, J j ^ k) ≤ (Ibar.card : ℝ) * (J₀ / J p) ^ k := by
  rcases Ibar.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp
  · have hJ₀_nonneg : 0 ≤ J₀ := (hJ_nonneg j₀).trans (hJ_le j₀ hj₀)
    have hden_pos : 0 < J p ^ k := pow_pos hp_pos k
    have hden_le : J p ^ k ≤ ∑ j : α, J j ^ k :=
      Finset.single_le_sum (fun j _ ↦ pow_nonneg (hJ_nonneg j) k) (Finset.mem_univ p)
    have hnum_le : ∑ j ∈ Ibar, J j ^ k ≤ (Ibar.card : ℝ) * J₀ ^ k := by
      calc
        ∑ j ∈ Ibar, J j ^ k ≤ ∑ _j ∈ Ibar, J₀ ^ k :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (hJ_nonneg j) (hJ_le j hj) k
        _ = (Ibar.card : ℝ) * J₀ ^ k := by simp
    calc
      (∑ j ∈ Ibar, J j ^ k) / (∑ j : α, J j ^ k)
          ≤ ((Ibar.card : ℝ) * J₀ ^ k) / (J p ^ k) :=
        div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hJ₀_nonneg k))
          hnum_le hden_pos hden_le
      _ = (Ibar.card : ℝ) * (J₀ / J p) ^ k := by rw [div_pow, mul_div_assoc]

/-- The repaired upper bound `(k : ℝ) * r ^ k` still tends to `0` as `k → ∞` for `0 ≤ r < 1`. -/
theorem line347_repaired_tendsto {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ k) atTop (𝓝 0) := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [Nat.pos_iff_ne_zero.mp hk]
  · have hb : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr1)
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log r) hb).comp
      tendsto_natCast_atTop_atTop
    refine ht.congr fun k ↦ ?_
    simp only [Function.comp_apply, Real.rpow_one, neg_neg]
    rw [mul_comm (Real.log r) (k : ℝ), Real.exp_nat_mul, Real.exp_log hr_pos]

/-! ### Error-function normalization, negative-infinity limit, and 1/√2 scaling -/

/-- The integral defining `Φ` is `TauCeti.Real.erf`, which is odd and tends to `-1` at `-∞`,
contradicting the claim that `Φ(t) → 0` as `t → -∞`. -/
theorem tendsto_paperPhi_atBot :
    Tendsto (fun t : ℝ ↦ (2 / √π) * ∫ τ in (0 : ℝ)..t, rexp (-τ ^ 2)) atBot (𝓝 (-1)) :=
  TauCeti.Real.tendsto_erf_atBot.congr fun t ↦ TauCeti.Real.erf_def t

/-- For `c = 1/4`, `R = 9/32`, `ε = 1/4 < 1/2` (satisfying `R^2 - c^2 ≤ ε^2/2`),
`x* = xbar = 0`, and `k = 20000`, the true 1D truncated probability ratio is at most `1` while the
unnormalized `Φ(t⁺) - Φ(t⁻)` bound exceeds `1` (and tends to `2` as `k → ∞`). -/
theorem erratum_line359_368_erf_limit_and_ineq :
    let c : ℝ := 1 / 4
    let R : ℝ := 9 / 32
    let ε : ℝ := 1 / 4
    let xStar : ℝ := 0
    let xbar : ℝ := 0
    let k : ℕ := 20000
    let l : ℝ := max (-c / 2) (xStar - ε / 2)
    let u : ℝ := min (c / 2) (xStar + ε / 2)
    let phi : ℝ → ℝ := fun t ↦ (2 / √π) * ∫ τ in (0 : ℝ)..t, rexp (-τ ^ 2)
    let lhs := (∫ y in l..u, ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
      (∫ y in (-c / 2)..(c / 2), ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2)))
    let rhs := phi ((xStar + ε / 2 - xbar) / R * √(Real.log ((k : ℝ) + 1))) -
      phi ((xStar - ε / 2 - xbar) / R * √(Real.log ((k : ℝ) + 1)))
    0 < c ∧ c ^ 2 < R ^ 2 ∧ R ^ 2 - c ^ 2 ≤ ε ^ 2 / 2 ∧ ε < 1 / 2 ∧
      xStar ∈ Set.Icc (-c / 2) (c / 2) ∧ |xbar - xStar| ≤ ε / 2 ∧
      lhs ≤ 1 ∧ 1 < rhs ∧
      Tendsto (fun m : ℕ ↦
        phi ((xStar + ε / 2 - xbar) / R * √(Real.log ((m : ℝ) + 1))) -
          phi ((xStar - ε / 2 - xbar) / R * √(Real.log ((m : ℝ) + 1))))
        atTop (𝓝 2) := by
  dsimp only
  have hcont : Continuous fun y : ℝ ↦
      (((20000 : ℕ) : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (9 / 32 : ℝ) ^ 2)) := by
    fun_prop
  have hl : max (-(1 / 4 : ℝ) / 2) (0 - (1 / 4) / 2) = -1 / 8 := by norm_num
  have hu : min ((1 / 4 : ℝ) / 2) (0 + (1 / 4) / 2) = 1 / 8 := by norm_num
  have hlhs_le : (∫ y in max (-(1 / 4 : ℝ) / 2) (0 - (1 / 4) / 2)..
        min ((1 / 4 : ℝ) / 2) (0 + (1 / 4) / 2),
        (((20000 : ℕ) : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (9 / 32 : ℝ) ^ 2))) /
      (∫ y in (-(1 / 4 : ℝ) / 2)..((1 / 4 : ℝ) / 2),
        (((20000 : ℕ) : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (9 / 32 : ℝ) ^ 2))) ≤ 1 := by
    rw [hl, hu, show -(1 / 4 : ℝ) / 2 = -1 / 8 by norm_num,
      show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num]
    have hden_pos : 0 < ∫ y in (-1 / 8 : ℝ)..(1 / 8),
        (((20000 : ℕ) : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (9 / 32 : ℝ) ^ 2)) := by
      have hmin : ∀ y ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8),
          (((20000 : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 9) ≤
            (((20000 : ℕ) : ℝ) + 1) ^ (-(y - 0) ^ 2 / (2 * (9 / 32 : ℝ) ^ 2)) := by
        intro y hy
        have hy_sq : (y - 0) ^ 2 ≤ 1 / 64 := by nlinarith [hy.1, hy.2]
        have hexp : -(1 : ℝ) / 9 ≤ -(y - 0) ^ 2 / (2 * (9 / 32 : ℝ) ^ 2) := by
          norm_num at hy_sq ⊢
          linarith
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have him := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
        (continuous_const.intervalIntegrable (-1 / 8) (1 / 8))
        (hcont.intervalIntegrable (-1 / 8) (1 / 8)) hmin
      rw [intervalIntegral.integral_const, smul_eq_mul] at him
      have hpos : 0 < (1 / 8 - (-1 / 8 : ℝ)) *
          (((20000 : ℕ) : ℝ) + 1) ^ (-(1 : ℝ) / 9) := by
        positivity
      exact lt_of_lt_of_le hpos him
    rw [div_self hden_pos.ne']
  have hrhs_gt : 1 <
      (2 / √π * ∫ τ in (0 : ℝ)..((0 + (1 / 4 : ℝ) / 2 - 0) / (9 / 32) *
          √(Real.log (((20000 : ℕ) : ℝ) + 1))), rexp (-τ ^ 2)) -
        2 / √π * ∫ τ in (0 : ℝ)..((0 - (1 / 4 : ℝ) / 2 - 0) / (9 / 32) *
          √(Real.log (((20000 : ℕ) : ℝ) + 1))), rexp (-τ ^ 2) := by
    have harg1 : (0 + (1 / 4 : ℝ) / 2 - 0) / (9 / 32) * √(Real.log (((20000 : ℕ) : ℝ) + 1)) =
        (4 / 9 : ℝ) * √(Real.log (((20000 : ℕ) : ℝ) + 1)) := by ring
    have harg2 : (0 - (1 / 4 : ℝ) / 2 - 0) / (9 / 32) * √(Real.log (((20000 : ℕ) : ℝ) + 1)) =
        -((4 / 9 : ℝ) * √(Real.log (((20000 : ℕ) : ℝ) + 1))) := by ring
    rw [harg1, harg2, ← TauCeti.Real.erf_def, ← TauCeti.Real.erf_def, TauCeti.Real.erf_neg,
      sub_neg_eq_add, ← two_mul]
    have hexp_lt : rexp 9 < ((20000 : ℕ) : ℝ) + 1 := by
      calc
        rexp 9 = rexp ((9 : ℕ) * 1) := by norm_num
        _ = (rexp 1) ^ 9 := Real.exp_nat_mul 1 9
        _ < (3 : ℝ) ^ 9 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
        _ < ((20000 : ℕ) : ℝ) + 1 := by norm_num
    have hlog_gt : (9 : ℝ) < Real.log (((20000 : ℕ) : ℝ) + 1) := by
      rw [← Real.log_exp 9]
      exact Real.log_lt_log (Real.exp_pos 9) hexp_lt
    have hsqrt_gt : (3 : ℝ) < √(Real.log (((20000 : ℕ) : ℝ) + 1)) := by
      rw [show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hu_gt : 1 < (4 / 9 : ℝ) * √(Real.log (((20000 : ℕ) : ℝ) + 1)) := by
      calc
        (1 : ℝ) < (4 / 9 : ℝ) * 3 := by norm_num
        _ < (4 / 9 : ℝ) * √(Real.log (((20000 : ℕ) : ℝ) + 1)) := by gcongr
    have herf_gt : (1 / 2 : ℝ) <
        TauCeti.Real.erf ((4 / 9 : ℝ) * √(Real.log (((20000 : ℕ) : ℝ) + 1))) :=
      one_half_lt_erf_one.trans (TauCeti.Real.strictMono_erf hu_gt)
    linarith
  have hsqrt_atTop : Tendsto (fun x : ℝ ↦ √x) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop (max B 0 ^ 2)] with x hx
    exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hx)
  have hlog_atTop : Tendsto (fun m : ℕ ↦ √(Real.log ((m : ℝ) + 1))) atTop atTop :=
    hsqrt_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have ht1 : Tendsto (fun m : ℕ ↦ TauCeti.Real.erf
      ((0 + (1 / 4 : ℝ) / 2 - 0) / (9 / 32) * √(Real.log ((m : ℝ) + 1)))) atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp (hlog_atTop.const_mul_atTop (by norm_num))
  have ht2 : Tendsto (fun m : ℕ ↦ TauCeti.Real.erf
      ((0 - (1 / 4 : ℝ) / 2 - 0) / (9 / 32) * √(Real.log ((m : ℝ) + 1)))) atTop (𝓝 (-1)) :=
    TauCeti.Real.tendsto_erf_atBot.comp (hlog_atTop.const_mul_atTop_of_neg (by norm_num))
  have ht_diff : Tendsto (fun m : ℕ ↦
      (2 / √π *
          ∫ τ in (0 : ℝ)..((0 + (1 / 4 : ℝ) / 2 - 0) / (9 / 32) * √(Real.log ((m : ℝ) + 1))),
            rexp (-τ ^ 2)) -
        2 / √π *
          ∫ τ in (0 : ℝ)..((0 - (1 / 4 : ℝ) / 2 - 0) / (9 / 32) * √(Real.log ((m : ℝ) + 1))),
            rexp (-τ ^ 2)) atTop (𝓝 2) := by
    have hsub := ht1.sub ht2
    rw [show (1 : ℝ) - (-1) = 2 by norm_num] at hsub
    exact hsub.congr fun m ↦ by simp only [TauCeti.Real.erf_def]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hlhs_le, hrhs_gt, ht_diff⟩

/-- Exact formula for a 1D truncated Gaussian probability ratio in terms of `TauCeti.Real.erf`,
including the missing `1 / √2` scaling factor. -/
theorem oneDim_gaussian_ratio_eq {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    (a b l u xbar : ℝ) :
    (∫ y in l..u, ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
        (∫ y in a..b, ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) =
      (TauCeti.Real.erf ((u - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2)) -
          TauCeti.Real.erf ((l - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2))) /
        (TauCeti.Real.erf ((b - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2)) -
          TauCeti.Real.erf ((a - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2))) := by
  have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
  have hscale_pos : 0 < √(Real.log ((k : ℝ) + 1) / 2) / R := by
    have hlog : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos hk1
    positivity
  have hpre_pos : 0 < √π / (2 * (√(Real.log ((k : ℝ) + 1) / 2) / R)) := by positivity
  rw [intervalIntegral_rpow_gaussian_eq_erf hk hR l u xbar,
    intervalIntegral_rpow_gaussian_eq_erf hk hR a b xbar,
    mul_div_mul_left _ _ hpre_pos.ne']

/-- Even after restoring the factor `1 / 2` in front of `erf(t⁺) - erf(t⁻)` and the coordinate
product, omitting the `1 / √2` scaling inside `erf` still falsifies the lower bound on valid
parameters `(c, R, x*, xbar, ε, k)` (with `N = 1`, `c 0 = 2`, `R = 401 / 200`,
`ε = 1 / 4 < 1 / 2`, `x* = xbar = 0`, and `k = 60000`, where `R ^ 2 - c 0 ^ 2 ≤ ε ^ 2 / 2`). -/
theorem erratum_line354_missing_sqrt2_counterexample :
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let c : Fin 1 → ℝ := fun _ ↦ 2
    let R : ℝ := 401 / 200
    let ε : ℝ := 1 / 4
    let xStar : Fin 1 → ℝ := fun _ ↦ 0
    let xbar : Fin 1 → ℝ := fun _ ↦ 0
    let k : ℕ := 60000
    (∀ n, 0 < c n) ∧ (∑ n : Fin 1, c n ^ 2 < R ^ 2) ∧ 0 < ε ∧ ε < 1 / 2 ∧
      (R ^ 2 - ∑ n : Fin 1, c n ^ 2 ≤ ε ^ 2 / 2) ∧
      (∀ n, xStar n ∈ Set.Icc (a n - c n / 2) (a n + c n / 2)) ∧
      (∀ n, |xbar n - xStar n| ≤ ε / 2 ^ (n.1 + 1)) ∧
      (∏ n : Fin 1,
          (∫ y in max (a n - c n / 2) (xStar n - ε / 2 ^ (n.1 + 1))..
              min (a n + c n / 2) (xStar n + ε / 2 ^ (n.1 + 1)),
            ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) /
          (∫ y in (a n - c n / 2)..(a n + c n / 2),
            ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2)))) <
        ∏ n : Fin 1, (1 / 2 : ℝ) *
          (TauCeti.Real.erf
              ((min (a n + c n / 2) (xStar n + ε / 2 ^ (n.1 + 1)) - xbar n) / R *
                √(Real.log ((k : ℝ) + 1))) -
            TauCeti.Real.erf
              ((max (a n - c n / 2) (xStar n - ε / 2 ^ (n.1 + 1)) - xbar n) / R *
                √(Real.log ((k : ℝ) + 1)))) := by
  dsimp only
  refine ⟨fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
  rw [Fin.prod_univ_one, Fin.prod_univ_one]
  have hl : max ((0 : ℝ) - 2 / 2) (0 - (1 / 4) / 2 ^ ((0 : Fin 1).1 + 1)) = -1 / 8 := by norm_num
  have hu : min ((0 : ℝ) + 2 / 2) (0 + (1 / 4) / 2 ^ ((0 : Fin 1).1 + 1)) = 1 / 8 := by norm_num
  have ha : (0 : ℝ) - 2 / 2 = -1 := by norm_num
  have hb : (0 : ℝ) + 2 / 2 = 1 := by norm_num
  rw [hl, hu, ha, hb]
  have hR : (0 : ℝ) < 401 / 200 := by norm_num
  have hk : 1 ≤ (60000 : ℕ) := by norm_num
  rw [oneDim_gaussian_ratio_eq hk hR (-1) 1 (-1 / 8) (1 / 8) 0]
  set L : ℝ := Real.log (((60000 : ℕ) : ℝ) + 1)
  set s : ℝ := √(L / 2)
  have hexp_lt : rexp 10 < ((60000 : ℕ) : ℝ) + 1 := by
    calc
      rexp 10 = rexp ((10 : ℕ) * 1) := by norm_num
      _ = (rexp 1) ^ 10 := Real.exp_nat_mul 1 10
      _ < (3 : ℝ) ^ 10 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
      _ < ((60000 : ℕ) : ℝ) + 1 := by norm_num
  have hlt_exp : ((60000 : ℕ) : ℝ) + 1 < rexp 12 := by
    have hgt : (27 / 10 : ℝ) < rexp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      ((60000 : ℕ) : ℝ) + 1 < (27 / 10 : ℝ) ^ 12 := by norm_num
      _ < (rexp 1) ^ 12 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      _ = rexp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have hL_gt : (10 : ℝ) < L := by
    rw [← Real.log_exp 10]
    exact Real.log_lt_log (Real.exp_pos 10) hexp_lt
  have hL_lt : L < 12 := by
    rw [← Real.log_exp 12]
    exact Real.log_lt_log (by norm_num) hlt_exp
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = L / 2 := Real.sq_sqrt (by linarith)
  set u : ℝ := (25 / 401 : ℝ) * s
  set B : ℝ := (200 / 401 : ℝ) * s
  have hu_pos : 0 < u := by positivity
  have hu_sq : u ^ 2 = (25 / 401 : ℝ) ^ 2 * (L / 2) := by simp only [u, mul_pow, hs_sq]
  have hB_sq : B ^ 2 = (200 / 401 : ℝ) ^ 2 * (L / 2) := by simp only [B, mul_pow, hs_sq]
  have hu_lt : u < 1 / 6 := by
    have hsq : u ^ 2 < (1 / 6 : ℝ) ^ 2 := by linarith [hu_sq, hL_lt]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hB_gt : 1 < B := by
    have hsq : (1 : ℝ) ^ 2 < B ^ 2 := by linarith [hB_sq, hL_gt]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have harg_u : ((1 / 8 : ℝ) - 0) / (401 / 200) * s = u := by simp only [u]; ring
  have harg_nu : ((-1 / 8 : ℝ) - 0) / (401 / 200) * s = -u := by simp only [u]; ring
  have harg_B : ((1 : ℝ) - 0) / (401 / 200) * s = B := by simp only [B]; ring
  have harg_nB : ((-1 : ℝ) - 0) / (401 / 200) * s = -B := by simp only [B]; ring
  have hsqrtL : √L = s * √2 := by
    have hmul : L = (L / 2) * 2 := by ring
    rw [hmul, Real.sqrt_mul (by linarith)]
  have harg_u2 : ((1 / 8 : ℝ) - 0) / (401 / 200) * √L = u * √2 := by
    rw [hsqrtL]; simp only [u]; ring
  have harg_nu2 : ((-1 / 8 : ℝ) - 0) / (401 / 200) * √L = -(u * √2) := by
    rw [hsqrtL]; simp only [u]; ring
  rw [harg_u, harg_nu, harg_B, harg_nB, harg_u2, harg_nu2]
  simp only [TauCeti.Real.erf_neg, sub_neg_eq_add, ← two_mul]
  have htwo_pos : (0 : ℝ) < 2 := by norm_num
  rw [mul_div_mul_left _ _ htwo_pos.ne', one_div, inv_mul_cancel_left₀ htwo_pos.ne']
  have hcont : Continuous fun τ : ℝ ↦ rexp (-τ ^ 2) := by fun_prop
  have herf_u_le : TauCeti.Real.erf u ≤ (2 / √π) * u := by
    have hle : ∀ τ ∈ Set.Icc (0 : ℝ) u, rexp (-τ ^ 2) ≤ 1 := fun τ _ ↦
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg τ))
    have him := intervalIntegral.integral_mono_on (μ := volume) hu_pos.le
      (hcont.intervalIntegrable 0 u) (continuous_const.intervalIntegrable 0 u) hle
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at him
    rw [TauCeti.Real.erf_def]
    exact mul_le_mul_of_nonneg_left him (by positivity)
  have herf_u2_ge : (2 / √π) * ((u * √2) * (17 / 18)) ≤ TauCeti.Real.erf (u * √2) := by
    have hu_sq_lt : u ^ 2 < (1 / 6 : ℝ) ^ 2 := pow_lt_pow_left₀ hu_lt hu_pos.le (by norm_num)
    have hle : ∀ τ ∈ Set.Icc (0 : ℝ) (u * √2), (17 / 18 : ℝ) ≤ rexp (-τ ^ 2) := by
      intro τ hτ
      have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hτ_sq : τ ^ 2 ≤ u ^ 2 * 2 := by
        have h1 : τ ^ 2 ≤ (u * √2) ^ 2 := pow_le_pow_left₀ hτ.1 hτ.2 2
        rwa [mul_pow, hsq2] at h1
      have hbound : (17 / 18 : ℝ) ≤ 1 - τ ^ 2 := by linarith
      exact hbound.trans (by linarith [Real.add_one_le_exp (-τ ^ 2)])
    have hu2_nonneg : 0 ≤ u * √2 := by positivity
    have him := intervalIntegral.integral_mono_on (μ := volume) hu2_nonneg
      (continuous_const.intervalIntegrable 0 (u * √2)) (hcont.intervalIntegrable 0 (u * √2)) hle
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at him
    rw [TauCeti.Real.erf_def]
    exact mul_le_mul_of_nonneg_left him (by positivity)
  have hsqrt2_gt : (7 / 5 : ℝ) < √2 := by
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (7 / 5 : ℝ) ^ 2 < √2 ^ 2 := by rw [hsq2]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) h1
  have hfac_pos : 0 < 2 / √π := by positivity
  have hcmp : (119 / 90 : ℝ) * TauCeti.Real.erf u < TauCeti.Real.erf (u * √2) := by
    have hmid1 : (119 / 90 : ℝ) * ((2 / √π) * u) < (2 / √π) * ((u * √2) * (17 / 18)) := by
      have h1 : (119 / 90 : ℝ) < √2 * (17 / 18) := by
        have h2 : (119 / 90 : ℝ) = (7 / 5 : ℝ) * (17 / 18) := by norm_num
        linarith [mul_lt_mul_of_pos_right hsqrt2_gt (by norm_num : (0 : ℝ) < 17 / 18)]
      have hu_sqrt : (119 / 90 : ℝ) * u < (u * √2) * (17 / 18) := by
        have h2 := mul_lt_mul_of_pos_right h1 hu_pos
        linarith
      have h2 := mul_lt_mul_of_pos_left hu_sqrt hfac_pos
      linarith
    have hmid0 : (119 / 90 : ℝ) * TauCeti.Real.erf u ≤ (119 / 90 : ℝ) * ((2 / √π) * u) :=
      mul_le_mul_of_nonneg_left herf_u_le (by norm_num)
    exact lt_of_le_of_lt hmid0 (lt_of_lt_of_le hmid1 herf_u2_ge)
  have hB_erf : (90 / 119 : ℝ) < TauCeti.Real.erf B :=
    erf_one_gt_90_div_119.trans (TauCeti.Real.strictMono_erf hB_gt)
  have hB_erf_pos : 0 < TauCeti.Real.erf B := by linarith
  have hu2_erf_pos : 0 < TauCeti.Real.erf (u * √2) := TauCeti.Real.erf_pos (by positivity)
  rw [div_lt_iff₀ hB_erf_pos]
  calc
    TauCeti.Real.erf u = (90 / 119 : ℝ) * ((119 / 90 : ℝ) * TauCeti.Real.erf u) := by ring
    _ < (90 / 119 : ℝ) * TauCeti.Real.erf (u * √2) := by gcongr
    _ < TauCeti.Real.erf (u * √2) * TauCeti.Real.erf B := by
      rw [mul_comm (90 / 119 : ℝ)]
      exact mul_lt_mul_of_pos_left hB_erf hu2_erf_pos

/-- Sharp 1D Gaussian ratio lower bound with the true factor `1 / 2` in front of the
`TauCeti.Real.erf` difference and the `1 / √2` scaling inside the arguments. -/
theorem oneDim_gaussian_ratio_ge {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    {a b l u xbar : ℝ} (hab : a < b) (hlu : l ≤ u) :
    (1 / 2 : ℝ) *
        (TauCeti.Real.erf ((u - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2)) -
          TauCeti.Real.erf ((l - xbar) / R * √(Real.log ((k : ℝ) + 1) / 2))) ≤
      (∫ y in l..u, ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
        (∫ y in a..b, ((k : ℝ) + 1) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) := by
  rw [oneDim_gaussian_ratio_eq hk hR a b l u xbar]
  have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
  have hlog : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos hk1
  have hmul_pos : 0 < √(Real.log ((k : ℝ) + 1) / 2) := by positivity
  set s := √(Real.log ((k : ℝ) + 1) / 2)
  have hnum_nonneg : 0 ≤
      TauCeti.Real.erf ((u - xbar) / R * s) - TauCeti.Real.erf ((l - xbar) / R * s) :=
    sub_nonneg.mpr (TauCeti.Real.strictMono_erf.monotone
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_sub_right hlu xbar) hR.le)
        hmul_pos.le))
  have hden_pos : 0 <
      TauCeti.Real.erf ((b - xbar) / R * s) - TauCeti.Real.erf ((a - xbar) / R * s) := by
    refine sub_pos.mpr (TauCeti.Real.strictMono_erf ?_)
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (sub_lt_sub_right hab xbar) hR) hmul_pos
  have hden_lt :
      TauCeti.Real.erf ((b - xbar) / R * s) - TauCeti.Real.erf ((a - xbar) / R * s) < 2 := by
    linarith [TauCeti.Real.erf_lt_one ((b - xbar) / R * s),
      TauCeti.Real.neg_one_lt_erf ((a - xbar) / R * s)]
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_lt.le

/-- Repaired multi-coordinate Gaussian product lower bound restoring the coordinate product,
the factor `1 / 2`, the `1 / √2` scaling, and boundary truncation to
`[a_n - c_n/2, a_n + c_n/2]`. -/
theorem line356_repaired_product_ge {N : ℕ} {k : ℕ} (hk : 1 ≤ k) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) (a c xStar xbar : Fin N → ℝ) (hc : ∀ n, 0 < c n)
    (hx : ∀ n, xStar n ∈ Set.Icc (a n - c n / 2) (a n + c n / 2)) :
    ∏ n : Fin N, (1 / 2 : ℝ) *
        (TauCeti.Real.erf
            ((min (a n + c n / 2) (xStar n + ε / 2 ^ (n.1 + 1)) - xbar n) / R *
              √(Real.log ((k : ℝ) + 1) / 2)) -
          TauCeti.Real.erf
            ((max (a n - c n / 2) (xStar n - ε / 2 ^ (n.1 + 1)) - xbar n) / R *
              √(Real.log ((k : ℝ) + 1) / 2))) ≤
      ∏ n : Fin N,
        (∫ y in max (a n - c n / 2) (xStar n - ε / 2 ^ (n.1 + 1))..
            min (a n + c n / 2) (xStar n + ε / 2 ^ (n.1 + 1)),
          ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) /
        (∫ y in (a n - c n / 2)..(a n + c n / 2),
          ((k : ℝ) + 1) ^ (-(y - xbar n) ^ 2 / (2 * R ^ 2))) := by
  refine Finset.prod_le_prod₀ (fun n _ ↦ ?_) (fun n _ ↦ ?_)
  · have hlu : max (a n - c n / 2) (xStar n - ε / 2 ^ (n.1 + 1)) ≤
        min (a n + c n / 2) (xStar n + ε / 2 ^ (n.1 + 1)) :=
      le_trans (max_le (hx n).1 (by linarith [show 0 < ε / 2 ^ (n.1 + 1) by positivity]))
        (le_min (hx n).2 (by linarith [show 0 < ε / 2 ^ (n.1 + 1) by positivity]))
    have hmul_nonneg : 0 ≤ √(Real.log ((k : ℝ) + 1) / 2) := by positivity
    refine mul_nonneg (by norm_num) (sub_nonneg.mpr (TauCeti.Real.strictMono_erf.monotone ?_))
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hlu (xbar n)) hR.le) hmul_nonneg
  · have hlu : max (a n - c n / 2) (xStar n - ε / 2 ^ (n.1 + 1)) ≤
        min (a n + c n / 2) (xStar n + ε / 2 ^ (n.1 + 1)) :=
      le_trans (max_le (hx n).1 (by linarith [show 0 < ε / 2 ^ (n.1 + 1) by positivity]))
        (le_min (hx n).2 (by linarith [show 0 < ε / 2 ^ (n.1 + 1) by positivity]))
    exact oneDim_gaussian_ratio_ge hk hR (by linarith [hc n]) hlu

private lemma gaussian_kernel_integral_pos {k : ℕ} {R a₀ b xbar : ℝ}
    (hR : 0 < R) (hab : a₀ < b) :
    0 < ∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2)) := by
  have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hcont : Continuous fun y : ℝ ↦ ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2)) := by
    fun_prop
  set M : ℝ := max |a₀ - xbar| |b - xbar|
  have hmin : ∀ y ∈ Set.Icc a₀ b,
      ((k : ℝ) + 2) ^ (-M ^ 2 / (2 * R ^ 2)) ≤
        ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2)) := by
    intro y hy
    have hle : |y - xbar| ≤ M := abs_le.mpr
      ⟨by linarith [hy.1, neg_abs_le (a₀ - xbar), le_max_left |a₀ - xbar| |b - xbar|],
       by linarith [hy.2, le_abs_self (b - xbar), le_max_right |a₀ - xbar| |b - xbar|]⟩
    have hsq : (y - xbar) ^ 2 ≤ M ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    exact Real.rpow_le_rpow_of_exponent_le hk2
      (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
  have him := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (continuous_const.intervalIntegrable a₀ b) (hcont.intervalIntegrable a₀ b) hmin
  rw [intervalIntegral.integral_const, smul_eq_mul] at him
  have hpos : 0 < (b - a₀) * ((k : ℝ) + 2) ^ (-M ^ 2 / (2 * R ^ 2)) :=
    mul_pos (sub_pos.mpr hab) (Real.rpow_pos_of_pos hk_pos _)
  exact lt_of_lt_of_le hpos him

private lemma gaussian_ratio_ge_right_endpoint {k : ℕ} {R a₀ l b xbar : ℝ}
    (hR : 0 < R) (ha₀l : a₀ ≤ l) (hlb : l ≤ b) (ha₀b : a₀ < b) (hbx : b ≤ xbar) :
    (∫ y in l..b, ((k : ℝ) + 2) ^ (-(y - b) ^ 2 / (2 * R ^ 2))) /
        (∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - b) ^ 2 / (2 * R ^ 2))) ≤
      (∫ y in l..b, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
        (∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) := by
  let p : ℝ → ℝ → ℝ := fun x y ↦ ((k : ℝ) + 2) ^ (-(y - x) ^ 2 / (2 * R ^ 2))
  have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hp_pos : ∀ x y, 0 < p x y := fun x y ↦ Real.rpow_pos_of_pos hk_pos _
  have hp_cont : ∀ x, Continuous (p x) := fun x ↦ by fun_prop
  have hmul_le : ∀ {y : ℝ}, y ≤ l → p xbar y * p b l ≤ p xbar l * p b y := by
    intro y hy
    simp only [p, ← Real.rpow_add hk_pos]
    refine Real.rpow_le_rpow_of_exponent_le hk2 ?_
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hmul_ge : ∀ {y : ℝ}, l ≤ y → p xbar l * p b y ≤ p xbar y * p b l := by
    intro y hy
    simp only [p, ← Real.rpow_add hk_pos]
    refine Real.rpow_le_rpow_of_exponent_le hk2 ?_
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  set Ax : ℝ := ∫ y in a₀..l, p xbar y
  set Bx : ℝ := ∫ y in l..b, p xbar y
  set Ab : ℝ := ∫ y in a₀..l, p b y
  set Bb : ℝ := ∫ y in l..b, p b y
  have hAx_nonneg : 0 ≤ Ax := intervalIntegral.integral_nonneg ha₀l fun y _ ↦ (hp_pos xbar y).le
  have hBx_nonneg : 0 ≤ Bx := intervalIntegral.integral_nonneg hlb fun y _ ↦ (hp_pos xbar y).le
  have hAb_nonneg : 0 ≤ Ab := intervalIntegral.integral_nonneg ha₀l fun y _ ↦ (hp_pos b y).le
  have hBb_nonneg : 0 ≤ Bb := intervalIntegral.integral_nonneg hlb fun y _ ↦ (hp_pos b y).le
  have hsum_x : Ax + Bx = ∫ y in a₀..b, p xbar y :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hp_cont xbar).intervalIntegrable a₀ l) ((hp_cont xbar).intervalIntegrable l b)
  have hsum_b : Ab + Bb = ∫ y in a₀..b, p b y :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hp_cont b).intervalIntegrable a₀ l) ((hp_cont b).intervalIntegrable l b)
  have hden_x_pos : 0 < Ax + Bx := hsum_x ▸ gaussian_kernel_integral_pos hR ha₀b
  have hden_b_pos : 0 < Ab + Bb := hsum_b ▸ gaussian_kernel_integral_pos hR ha₀b
  have hleft : Ax * p b l ≤ p xbar l * Ab := by
    have him := intervalIntegral.integral_mono_on (μ := volume) ha₀l
      (((hp_cont xbar).mul continuous_const).intervalIntegrable a₀ l)
      ((continuous_const.mul (hp_cont b)).intervalIntegrable a₀ l)
      fun y hy ↦ hmul_le hy.2
    simpa [Ax, Ab, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      using him
  have hright : p xbar l * Bb ≤ Bx * p b l := by
    have him := intervalIntegral.integral_mono_on (μ := volume) hlb
      ((continuous_const.mul (hp_cont b)).intervalIntegrable l b)
      (((hp_cont xbar).mul continuous_const).intervalIntegrable l b)
      fun y hy ↦ hmul_ge hy.1
    simpa [Bx, Bb, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      using him
  have hpbl_pos : 0 < p b l := hp_pos b l
  have hcross_mul : Ax * Bb * p b l ≤ Ab * Bx * p b l := by
    calc
      Ax * Bb * p b l = (Ax * p b l) * Bb := by ring
      _ ≤ (p xbar l * Ab) * Bb := mul_le_mul_of_nonneg_right hleft hBb_nonneg
      _ = Ab * (p xbar l * Bb) := by ring
      _ ≤ Ab * (Bx * p b l) := mul_le_mul_of_nonneg_left hright hAb_nonneg
      _ = Ab * Bx * p b l := by ring
  have hcross : Ax * Bb ≤ Ab * Bx := le_of_mul_le_mul_right hcross_mul hpbl_pos
  change Bb / (∫ y in a₀..b, p b y) ≤ Bx / (∫ y in a₀..b, p xbar y)
  rw [← hsum_b, ← hsum_x, div_le_div_iff₀ hden_b_pos hden_x_pos]
  linarith

private lemma gaussian_ratio_ge_left_endpoint {k : ℕ} {R a₀ u b xbar : ℝ}
    (hR : 0 < R) (ha₀u : a₀ ≤ u) (hub : u ≤ b) (ha₀b : a₀ < b) (hxa₀ : xbar ≤ a₀) :
    (∫ y in a₀..u, ((k : ℝ) + 2) ^ (-(y - a₀) ^ 2 / (2 * R ^ 2))) /
        (∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - a₀) ^ 2 / (2 * R ^ 2))) ≤
      (∫ y in a₀..u, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
        (∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) := by
  have hneg : ∀ (x c d : ℝ),
      (∫ y in c..d, ((k : ℝ) + 2) ^ (-(y - x) ^ 2 / (2 * R ^ 2))) =
        ∫ y in (-d)..(-c), ((k : ℝ) + 2) ^ (-(y - (-x)) ^ 2 / (2 * R ^ 2)) := by
    intro x c d
    have hcomp := intervalIntegral.integral_comp_neg (a := c) (b := d)
      (fun y : ℝ ↦ ((k : ℝ) + 2) ^ (-(y - (-x)) ^ 2 / (2 * R ^ 2)))
    have hcongr :
        (∫ y in c..d, ((k : ℝ) + 2) ^ (-(y - x) ^ 2 / (2 * R ^ 2))) =
          ∫ y in c..d, ((k : ℝ) + 2) ^ (-((-y) - (-x)) ^ 2 / (2 * R ^ 2)) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      congr 2
      ring
    exact hcongr.trans hcomp
  rw [hneg a₀ a₀ u, hneg a₀ a₀ b, hneg xbar a₀ u, hneg xbar a₀ b]
  exact gaussian_ratio_ge_right_endpoint hR (neg_le_neg hub) (neg_le_neg ha₀u)
    (neg_lt_neg ha₀b) (neg_le_neg hxa₀)

private lemma line356_repaired_uniform_interior_Icc {n k : ℕ} {R ε a c xStar xbar : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hc : 0 < c)
    (hxbar_box : xbar ∈ Set.Icc (a - c / 2) (a + c / 2))
    (hxbar : |xbar - xStar| ≤ ε / 2 ^ (n + 2)) :
    let S : ℝ := √(Real.log ((k : ℝ) + 2) / 2) / R
    1 - 2 * (1 - TauCeti.Real.erf ((ε / 2 ^ (n + 2)) * S)) /
        TauCeti.Real.erf ((c / 2) * S) ≤
      (∫ y in max (a - c / 2) (xStar - ε / 2 ^ (n + 1))..
          min (a + c / 2) (xStar + ε / 2 ^ (n + 1)),
        ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
      (∫ y in (a - c / 2)..(a + c / 2),
        ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) := by
  dsimp only
  set S : ℝ := √(Real.log ((k : ℝ) + 2) / 2) / R
  set a₀ : ℝ := a - c / 2
  set b : ℝ := a + c / 2
  set r : ℝ := ε / 2 ^ (n + 2)
  set δ : ℝ := ε / 2 ^ (n + 1)
  set l : ℝ := max a₀ (xStar - δ)
  set u : ℝ := min b (xStar + δ)
  have hr_pos : 0 < r := by positivity
  have hδ_eq : δ = 2 * r := by simp only [δ, r, pow_succ]; ring
  have hk_cast : ((k : ℝ) + 2) = (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
  have hS_eq : ∀ y : ℝ,
      (y - xbar) / R * √(Real.log (((k + 1 : ℕ) : ℝ) + 1) / 2) = (y - xbar) * S := by
    intro y
    rw [← hk_cast]
    simp only [S]
    ring
  have hlog_pos : 0 < Real.log ((k : ℝ) + 2) := by
    refine Real.log_pos ?_
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hS_pos : 0 < S := by positivity
  have hratio_eq := oneDim_gaussian_ratio_eq (k := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    hR a₀ b l u xbar
  simp only [← hk_cast] at hratio_eq
  rw [hratio_eq]
  rw [hk_cast, hS_eq u, hS_eq l, hS_eq b, hS_eq a₀]
  set D : ℝ := TauCeti.Real.erf ((b - xbar) * S) - TauCeti.Real.erf ((a₀ - xbar) * S)
  set L : ℝ := TauCeti.Real.erf ((l - xbar) * S) - TauCeti.Real.erf ((a₀ - xbar) * S)
  set U : ℝ := TauCeti.Real.erf ((b - xbar) * S) - TauCeti.Real.erf ((u - xbar) * S)
  have hD_ge : TauCeti.Real.erf ((c / 2) * S) ≤ D := by
    have hsum_len : (b - xbar) + (xbar - a₀) = c := by simp only [a₀, b]; ring
    have hnonneg_r : 0 ≤ b - xbar := by linarith [hxbar_box.2]
    have hnonneg_l : 0 ≤ xbar - a₀ := by linarith [hxbar_box.1]
    have herf_r_nonneg : 0 ≤ TauCeti.Real.erf ((b - xbar) * S) :=
      TauCeti.Real.erf_nonneg (mul_nonneg hnonneg_r hS_pos.le)
    have herf_l_nonneg : 0 ≤ -TauCeti.Real.erf ((a₀ - xbar) * S) := by
      rw [show (a₀ - xbar) * S = -((xbar - a₀) * S) by ring, TauCeti.Real.erf_neg, neg_neg]
      exact TauCeti.Real.erf_nonneg (mul_nonneg hnonneg_l hS_pos.le)
    rcases le_or_gt (c / 2) (b - xbar) with hr_ge | hr_lt
    · have h1 : TauCeti.Real.erf ((c / 2) * S) ≤ TauCeti.Real.erf ((b - xbar) * S) :=
        TauCeti.Real.strictMono_erf.monotone (mul_le_mul_of_nonneg_right hr_ge hS_pos.le)
      dsimp only [D]
      linarith
    · have hl_ge : c / 2 ≤ xbar - a₀ := by linarith
      have h1 : TauCeti.Real.erf ((c / 2) * S) ≤ -TauCeti.Real.erf ((a₀ - xbar) * S) := by
        rw [show (a₀ - xbar) * S = -((xbar - a₀) * S) by ring, TauCeti.Real.erf_neg, neg_neg]
        exact TauCeti.Real.strictMono_erf.monotone (mul_le_mul_of_nonneg_right hl_ge hS_pos.le)
      dsimp only [D]
      linarith
  have hden_pos : 0 < TauCeti.Real.erf ((c / 2) * S) :=
    TauCeti.Real.erf_pos (mul_pos (half_pos hc) hS_pos)
  have hD_pos : 0 < D := lt_of_lt_of_le hden_pos hD_ge
  have hL_nonneg : 0 ≤ L := by
    have ha₀l : a₀ ≤ l := le_max_left _ _
    exact sub_nonneg.mpr (TauCeti.Real.strictMono_erf.monotone
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ha₀l xbar) hS_pos.le))
  have hU_nonneg : 0 ≤ U := by
    have hub : u ≤ b := min_le_left _ _
    exact sub_nonneg.mpr (TauCeti.Real.strictMono_erf.monotone
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hub xbar) hS_pos.le))
  have hL_le : L ≤ 1 - TauCeti.Real.erf (r * S) := by
    rcases le_or_gt (xStar - δ) a₀ with hl_eq | hl_gt
    · have hle : l = a₀ := max_eq_left hl_eq
      have hL0 : L = 0 := by simp only [L, hle, sub_self]
      rw [hL0]
      linarith [TauCeti.Real.erf_lt_one (r * S)]
    · have hle : l = xStar - δ := max_eq_right hl_gt.le
      have hx_diff : xStar - xbar ≤ r := (abs_sub_le_iff.mp hxbar).2
      have hl_xbar : l - xbar ≤ -r := by linarith [hle, hδ_eq]
      have h1 : TauCeti.Real.erf ((l - xbar) * S) ≤ -TauCeti.Real.erf (r * S) := by
        rw [← TauCeti.Real.erf_neg, ← neg_mul]
        exact TauCeti.Real.strictMono_erf.monotone
          (mul_le_mul_of_nonneg_right hl_xbar hS_pos.le)
      have h2 : -TauCeti.Real.erf ((a₀ - xbar) * S) < 1 := by
        linarith [TauCeti.Real.neg_one_lt_erf ((a₀ - xbar) * S)]
      dsimp only [L]
      linarith
  have hU_le : U ≤ 1 - TauCeti.Real.erf (r * S) := by
    rcases le_or_gt b (xStar + δ) with hu_eq | hu_lt
    · have hue : u = b := min_eq_left hu_eq
      have hU0 : U = 0 := by simp only [U, hue, sub_self]
      rw [hU0]
      linarith [TauCeti.Real.erf_lt_one (r * S)]
    · have hue : u = xStar + δ := min_eq_right hu_lt.le
      have hx_diff : -r ≤ xStar - xbar := by linarith [(abs_sub_le_iff.mp hxbar).1]
      have hu_xbar : r ≤ u - xbar := by linarith [hue, hδ_eq]
      have h1 : TauCeti.Real.erf (r * S) ≤ TauCeti.Real.erf ((u - xbar) * S) :=
        TauCeti.Real.strictMono_erf.monotone (mul_le_mul_of_nonneg_right hu_xbar hS_pos.le)
      have h2 : TauCeti.Real.erf ((b - xbar) * S) < 1 :=
        TauCeti.Real.erf_lt_one ((b - xbar) * S)
      dsimp only [U]
      linarith
  have hLU_nonneg : 0 ≤ L + U := add_nonneg hL_nonneg hU_nonneg
  have hLU_le : L + U ≤ 2 * (1 - TauCeti.Real.erf (r * S)) := by linarith
  have hr_nonneg : 0 ≤ 2 * (1 - TauCeti.Real.erf (r * S)) := by
    linarith [TauCeti.Real.erf_lt_one (r * S)]
  have hdiv_le :
      (L + U) / D ≤ 2 * (1 - TauCeti.Real.erf (r * S)) / TauCeti.Real.erf ((c / 2) * S) :=
    div_le_div₀ hr_nonneg hLU_le hden_pos hD_ge
  have hsplit : (TauCeti.Real.erf ((u - xbar) * S) - TauCeti.Real.erf ((l - xbar) * S)) / D =
      1 - (L + U) / D := by
    have heq : TauCeti.Real.erf ((u - xbar) * S) - TauCeti.Real.erf ((l - xbar) * S) =
        D - (L + U) := by
      dsimp only [D, L, U]; ring
    rw [heq, sub_div, div_self hD_pos.ne']
  change 1 - 2 * (1 - TauCeti.Real.erf (r * S)) / TauCeti.Real.erf ((c / 2) * S) ≤
    (TauCeti.Real.erf ((u - xbar) * S) - TauCeti.Real.erf ((l - xbar) * S)) / D
  rw [hsplit]
  linarith

/-- Uniform half-radius interior lower bound on the 1D truncated Gaussian probability ratio:
when `c > 0`, `x* ∈ [a - c/2, a + c/2]`, and `|xbar - x*| ≤ ε / 2^(n+2)`, the truncated ratio
at step `k` (`(k + 2)^f`) is bounded below uniformly in `xbar` by a non-negative `erf` expression
that tends to `1` as `k → ∞`, even when `x*` lies on a boundary `a ± c/2`. -/
theorem line356_repaired_uniform_interior_tendsto (n : ℕ) {R ε a c xStar : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hc : 0 < c)
    (hx : xStar ∈ Set.Icc (a - c / 2) (a + c / 2)) :
    let S : ℕ → ℝ := fun k ↦ √(Real.log ((k : ℝ) + 2) / 2) / R
    let lb : ℕ → ℝ := fun k ↦
      max 0 (1 - 2 * (1 - TauCeti.Real.erf ((ε / 2 ^ (n + 2)) * S k)) /
        TauCeti.Real.erf ((c / 2) * S k))
    (∀ (k : ℕ) (xbar : ℝ), |xbar - xStar| ≤ ε / 2 ^ (n + 2) →
      lb k ≤
        (∫ y in max (a - c / 2) (xStar - ε / 2 ^ (n + 1))..
            min (a + c / 2) (xStar + ε / 2 ^ (n + 1)),
          ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
        (∫ y in (a - c / 2)..(a + c / 2),
          ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2)))) ∧
    Tendsto lb atTop (𝓝 1) := by
  dsimp only
  set S : ℕ → ℝ := fun k ↦ √(Real.log ((k : ℝ) + 2) / 2) / R
  set lb : ℕ → ℝ := fun k ↦
    max 0 (1 - 2 * (1 - TauCeti.Real.erf ((ε / 2 ^ (n + 2)) * S k)) /
      TauCeti.Real.erf ((c / 2) * S k))
  set a₀ : ℝ := a - c / 2
  set b : ℝ := a + c / 2
  set r : ℝ := ε / 2 ^ (n + 2)
  set δ : ℝ := ε / 2 ^ (n + 1)
  set l : ℝ := max a₀ (xStar - δ)
  set u : ℝ := min b (xStar + δ)
  have ha₀b : a₀ < b := by simp only [a₀, b]; linarith
  have hr_pos : 0 < r := by positivity
  have hδ_eq : δ = 2 * r := by simp only [δ, r, pow_succ]; ring
  have hlu : l ≤ u :=
    le_trans (max_le hx.1 (by linarith [show 0 < δ by positivity]))
      (le_min hx.2 (by linarith [show 0 < δ by positivity]))
  have ha₀l : a₀ ≤ l := le_max_left _ _
  have hub : u ≤ b := min_le_left _ _
  refine ⟨fun k xbar hxbar ↦ ?_, ?_⟩
  · have hratio_nonneg : 0 ≤
        (∫ y in l..u, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
          (∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      refine div_nonneg
        (intervalIntegral.integral_nonneg hlu fun y _ ↦ (Real.rpow_pos_of_pos hk_pos _).le)
        (intervalIntegral.integral_nonneg ha₀b.le fun y _ ↦ (Real.rpow_pos_of_pos hk_pos _).le)
    refine max_le hratio_nonneg ?_
    rcases lt_or_ge xbar a₀ with hxa₀ | ha₀x
    · have hl_eq : l = a₀ := by
        have hx_le : xStar - xbar ≤ r := (abs_sub_le_iff.mp hxbar).2
        exact max_eq_left (by linarith [hδ_eq, hr_pos])
      have hge := gaussian_ratio_ge_left_endpoint (k := k) hR (ha₀l.trans hlu) hub ha₀b hxa₀.le
      have ha₀_box : a₀ ∈ Set.Icc a₀ b := ⟨le_rfl, ha₀b.le⟩
      have ha₀_ball : |a₀ - xStar| ≤ r := by
        have hx_le : xStar - xbar ≤ r := (abs_sub_le_iff.mp hxbar).2
        rw [abs_of_nonpos (sub_nonpos.mpr hx.1), neg_sub]
        linarith
      have hbase := line356_repaired_uniform_interior_Icc (n := n) (k := k) hR hε hc
        ha₀_box ha₀_ball
      change 1 - 2 * (1 - TauCeti.Real.erf (r * S k)) / TauCeti.Real.erf ((c / 2) * S k) ≤
        (∫ y in l..u, ((k : ℝ) + 2) ^ (-(y - a₀) ^ 2 / (2 * R ^ 2))) /
          (∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - a₀) ^ 2 / (2 * R ^ 2))) at hbase
      change 1 - 2 * (1 - TauCeti.Real.erf (r * S k)) / TauCeti.Real.erf ((c / 2) * S k) ≤
        (∫ y in l..u, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
          (∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2)))
      rw [hl_eq] at hbase ⊢
      exact hbase.trans hge
    · rcases le_or_gt xbar b with hxb | hbx
      · exact line356_repaired_uniform_interior_Icc (n := n) (k := k) hR hε hc
          ⟨ha₀x, hxb⟩ hxbar
      · have hu_eq : u = b := by
          have hx_le : xbar - xStar ≤ r := (abs_sub_le_iff.mp hxbar).1
          exact min_eq_left (by linarith [hδ_eq, hr_pos])
        have hge := gaussian_ratio_ge_right_endpoint (k := k) hR ha₀l (hlu.trans hub) ha₀b hbx.le
        have hb_box : b ∈ Set.Icc a₀ b := ⟨ha₀b.le, le_rfl⟩
        have hb_ball : |b - xStar| ≤ r := by
          have hx_le : xbar - xStar ≤ r := (abs_sub_le_iff.mp hxbar).1
          rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
          linarith
        have hbase := line356_repaired_uniform_interior_Icc (n := n) (k := k) hR hε hc
          hb_box hb_ball
        change 1 - 2 * (1 - TauCeti.Real.erf (r * S k)) / TauCeti.Real.erf ((c / 2) * S k) ≤
          (∫ y in l..u, ((k : ℝ) + 2) ^ (-(y - b) ^ 2 / (2 * R ^ 2))) /
            (∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - b) ^ 2 / (2 * R ^ 2))) at hbase
        change 1 - 2 * (1 - TauCeti.Real.erf (r * S k)) / TauCeti.Real.erf ((c / 2) * S k) ≤
          (∫ y in l..u, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2))) /
            (∫ y in a₀..b, ((k : ℝ) + 2) ^ (-(y - xbar) ^ 2 / (2 * R ^ 2)))
        rw [hu_eq] at hbase ⊢
        exact hbase.trans hge
  · have hlog_atTop : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 2) / 2) atTop atTop :=
      (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).atTop_div_const
        (by norm_num)
    have hS_atTop : Tendsto S atTop atTop :=
      (tendsto_sqrt_atTop.comp hlog_atTop).atTop_div_const hR
    have herf_num : Tendsto (fun k : ℕ ↦ 1 - TauCeti.Real.erf (r * S k)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (TauCeti.Real.tendsto_erf_atTop.comp (hS_atTop.const_mul_atTop hr_pos))
    rw [sub_self] at herf_num
    have herf_den : Tendsto (fun k : ℕ ↦ TauCeti.Real.erf ((c / 2) * S k)) atTop (𝓝 1) :=
      TauCeti.Real.tendsto_erf_atTop.comp (hS_atTop.const_mul_atTop (half_pos hc))
    have hquot : Tendsto
        (fun k : ℕ ↦ 1 - 2 * (1 - TauCeti.Real.erf (r * S k)) /
          TauCeti.Real.erf ((c / 2) * S k)) atTop (𝓝 (1 - 2 * 0 / 1)) :=
      tendsto_const_nhds.sub ((herf_num.const_mul 2).div herf_den one_ne_zero)
    have hquot' : Tendsto
        (fun k : ℕ ↦ 1 - 2 * (1 - TauCeti.Real.erf (r * S k)) /
          TauCeti.Real.erf ((c / 2) * S k)) atTop (𝓝 1) := by
      simpa using hquot
    have hmax : Tendsto lb atTop (𝓝 (max (0 : ℝ) 1)) :=
      (continuous_const.max continuous_id).continuousAt.tendsto.comp hquot'
    simpa using hmax

end Papers.arxiv_2101_01485
