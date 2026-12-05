module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Doldo, Jamol Pender, "Queues with
   Updating Information: Finding the Amplitude of Oscillations", arXiv:2104.13350 (v1),
   https://arxiv.org/abs/2104.13350, DOI: https://doi.org/10.1142/S0218127422300063. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_13350.OddApproximations

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Parameter Regime Benchmarks and Statement-Discrepancy Counterexamples

Formalizes concrete supercritical parameter benchmarks (matching the numerical regime
$\lambda = 10, \mu = 1, \theta = 1$ from `arXiv:2104.13350v1` for $N = 2, 4, 3$) together with
explicit counterexamples on genuine carriers documenting the three typographical/algebraic
statement discrepancies in `deterministic_update_system.tex`.

## Main declarations

- Supercritical parameter benchmarks:
  `Papers.arxiv_2104_13350.twoQueue_supercritical_benchmark`,
  `Papers.arxiv_2104_13350.evenMultiQueue_supercritical_benchmark`,
  `Papers.arxiv_2104_13350.oddMultiQueue_supercritical_benchmark`.
- Standing-assumption-compliant source discrepancy counterexamples:
  `Papers.arxiv_2104_13350.erratum_criticalDelay_condition_counterexample`,
  `Papers.arxiv_2104_13350.erratum_quadraticApproxLPaper_counterexample`,
  `Papers.arxiv_2104_13350.erratum_oddLogitGDeriv_zero_counterexample`.

## Source correspondence

`deterministic_update_system.tex` (`arXiv:2104.13350v1`):
- Critical delay validity condition in Section 2 (``,
  line 176): $\lambda\theta / (\mu N) > 1$ vs. the printed condition $\lambda / (\mu N) < 1$.
- Two-queue numerical regime $\lambda = 10, \mu = 1, \theta = 1, \Delta = 1$ (Table
  ``, lines 544–580) and second-order Taylor approximation
  (``, lines 391–459, discriminant display at line 400).
- Even-$N$ numerical regime $N = 4, \lambda = 10, \mu = 1, \theta = 1$ (Section 3.1,
  lines 707–791, Table ``).
- Odd-$N$ numerical regime $N = 3, \lambda = 10, \mu = 1, \theta = 1$ (Section 3.2,
  lines 1012–1169, Table ``, and auxiliary $g'(0)$ display at
  line 1084).

## Formalization Notes

Documents three statement discrepancies from `arXiv:2104.13350v1` via concrete counterexamples:
1. At `deterministic_update_system.tex:176`, $(\lambda, \mu, \theta, N) = (1, 1, 1, 2)$ satisfies
   $\lambda / (\mu N) = 1 / 2 < 1$, yet the logarithm argument inside the critical delay formula is
   $-3 < 0$, $|J_{\perp}| < 1$ for every $\Delta > 0$, and no bifurcation occurs.
2. At `deterministic_update_system.tex:400`, for $(\lambda, \mu, \theta, \Delta) = (10, 1, 1, 1)$,
   both the printed discriminant (with $f'(0)$) and the corrected discriminant (with $f''(0)$) are
   strictly positive, and neither sign choice of the printed formula `quadraticApproxLPaper` solves
   the second-order Taylor fixed-point equation.
3. At `deterministic_update_system.tex:1084`, for $(N, \rho, \theta) = (3, 10, 1)$, the exact
   derivative `deriv (oddLogitG 3 10 1) 0` has numerator factor $-12$ rather than $-8$ as in
   `oddLogitGDerivZeroPaper 3 10 1`.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2104_13350

private lemma criticalDelay_10_1_1_2_lt_one : criticalDelay 10 1 1 2 < 1 := by
  have hcd : criticalDelay 10 1 1 2 = Real.log (3 / 2) := by
    rw [criticalDelay_apply]
    norm_num
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  rw [hcd, Real.log_lt_iff_lt_exp (by norm_num)]
  linarith

private lemma exp_5_gt_65 : (65 : ℝ) < Real.exp 5 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

private lemma twoQueueLogit_bounds_1_10_0 :
    0 < twoQueueLogit 1 10 0 ∧ twoQueueLogit 1 10 0 < 1 := by
  rw [twoQueueLogit_zero]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-1 * (10 : ℝ))]

private lemma twoQueueLogit_deriv_bounds_1_10_0 :
    -(1 / 2048 : ℝ) < twoQueueLogitDeriv 1 10 0 ∧ twoQueueLogitDeriv 1 10 0 < 0 ∧
      -(1 / 1024 : ℝ) < twoQueueLogitSecondDeriv 1 10 0 ∧
      twoQueueLogitSecondDeriv 1 10 0 < twoQueueLogitDeriv 1 10 0 := by
  have hexp5 : (65 : ℝ) < Real.exp 5 := exp_5_gt_65
  have hcosh5 : (32 : ℝ) < Real.cosh (-5) := by
    rw [Real.cosh_neg, Real.cosh_eq]
    linarith [Real.exp_pos (-5)]
  have hsech5_pos : 0 < (Real.cosh (-5))⁻¹ ^ 2 :=
    sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))
  have hsech5_lt : (Real.cosh (-5))⁻¹ ^ 2 < 1 / 1024 := by
    have hinv : (Real.cosh (-5))⁻¹ < 1 / 32 := by
      rw [inv_eq_one_div, one_div_lt_one_div (Real.cosh_pos _) (by norm_num)]
      exact hcosh5
    nlinarith [inv_pos.mpr (Real.cosh_pos (-5))]
  have htanh5_gt : -1 < Real.tanh (-5) := by
    rw [Real.tanh_neg]
    linarith [Real.tanh_lt_one 5]
  have htanh5_lt : Real.tanh (-5) < -(1 / 2) := by
    rw [Real.tanh_eq]
    have hden : 0 < Real.exp (-5) + Real.exp (-(-5)) := by positivity
    rw [div_lt_iff₀ hden]
    have hexp_neg5 : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos5 : -(-5 : ℝ) = 5 := by norm_num
    rw [hpos5]
    linarith
  have hd : twoQueueLogitDeriv 1 10 0 = -(1 / 2) * (Real.cosh (-5))⁻¹ ^ 2 := by
    rw [twoQueueLogitDeriv_zero]
    norm_num
  have hdd : twoQueueLogitSecondDeriv 1 10 0 = Real.tanh (-5) * (Real.cosh (-5))⁻¹ ^ 2 := by
    rw [twoQueueLogitSecondDeriv_zero]
    norm_num
  rw [hd, hdd]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma quadratic_disc_repaired_pos_10_1_1_1 :
    0 < (1 + Real.exp (-1) + 10 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1))) ^ 2 -
      2 * (10 : ℝ) ^ 2 * twoQueueLogitSecondDeriv 1 10 0 * (1 - Real.exp (-1)) *
        (twoQueueLogit 1 10 0 * (1 - Real.exp (-1)) - 1) := by
  obtain ⟨hf0_pos, hf0_lt⟩ := twoQueueLogit_bounds_1_10_0
  obtain ⟨hfd_gt, _, hfdd_gt, hfdd_lt⟩ := twoQueueLogit_deriv_bounds_1_10_0
  have hfdd_neg : twoQueueLogitSecondDeriv 1 10 0 < 0 := by linarith
  have hem_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hem_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hB_gt : (2038 / 2048 : ℝ) <
      1 + Real.exp (-1) + 10 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1)) := by
    nlinarith
  have hB_sq : (2038 / 2048 : ℝ) ^ 2 <
      (1 + Real.exp (-1) + 10 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1))) ^ 2 := by
    nlinarith
  have hprod1 : -(twoQueueLogitSecondDeriv 1 10 0) * (1 - Real.exp (-1)) < 1 / 1024 := by
    nlinarith
  have hprod1_pos : 0 < -(twoQueueLogitSecondDeriv 1 10 0) * (1 - Real.exp (-1)) := by
    nlinarith
  have hneg1 : -(twoQueueLogit 1 10 0 * (1 - Real.exp (-1)) - 1) < 1 := by nlinarith
  have hprod2 : (-(twoQueueLogitSecondDeriv 1 10 0) * (1 - Real.exp (-1))) *
      (-(twoQueueLogit 1 10 0 * (1 - Real.exp (-1)) - 1)) < 1 / 1024 := by
    nlinarith
  linarith

private lemma quadratic_disc_paper_pos_10_1_1_1 :
    0 < (1 + Real.exp (-1) + 10 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1))) ^ 2 -
      2 * (10 : ℝ) ^ 2 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1)) *
        (twoQueueLogit 1 10 0 * (1 - Real.exp (-1)) - 1) := by
  obtain ⟨hf0_pos, hf0_lt⟩ := twoQueueLogit_bounds_1_10_0
  obtain ⟨hfd_gt, hfd_neg, _, _⟩ := twoQueueLogit_deriv_bounds_1_10_0
  have hem_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hem_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hB_gt : (2038 / 2048 : ℝ) <
      1 + Real.exp (-1) + 10 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1)) := by
    nlinarith
  have hB_sq : (2038 / 2048 : ℝ) ^ 2 <
      (1 + Real.exp (-1) + 10 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1))) ^ 2 := by
    nlinarith
  have hprod1 : -(twoQueueLogitDeriv 1 10 0) * (1 - Real.exp (-1)) < 1 / 2048 := by
    nlinarith
  have hprod1_pos : 0 < -(twoQueueLogitDeriv 1 10 0) * (1 - Real.exp (-1)) := by
    nlinarith
  have hneg1 : -(twoQueueLogit 1 10 0 * (1 - Real.exp (-1)) - 1) < 1 := by nlinarith
  have hprod2 : (-(twoQueueLogitDeriv 1 10 0) * (1 - Real.exp (-1))) *
      (-(twoQueueLogit 1 10 0 * (1 - Real.exp (-1)) - 1)) < 1 / 2048 := by
    nlinarith
  linarith

/-- Concrete two-queue supercritical benchmark at $(\lambda, \mu, \theta, \Delta) = (10, 1, 1, 1)$:
verifies supercriticality ($\lambda\theta / (2\mu) = 5 > 1$ and $\Delta_{\mathrm{cr}} < 1$),
nontrivial steady-state minimum and amplitude bounds, strict positivity of the repaired
second-order Taylor discriminant and root satisfaction of `quadraticApproxL`, and existence of a
nonnegative $2$-periodic solution of `IsUpdatingQueueSol` attaining amplitude
`twoQueueSteadyStateAmplitude 10 1 1 1`. -/
theorem twoQueue_supercritical_benchmark :
    1 < (10 : ℝ) * 1 / (1 * (2 : ℕ)) ∧
      criticalDelay 10 1 1 2 < 1 ∧
      0 < twoQueueSteadyStateMin 10 1 1 1 ∧
      twoQueueSteadyStateMin 10 1 1 1 < 5 ∧
      0 < twoQueueSteadyStateAmplitude 10 1 1 1 ∧
      twoQueueSteadyStateAmplitude 10 1 1 1 < linearApproxAmplitude 10 1 1 1 ∧
      0 < (1 + Real.exp (-1) + 10 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1))) ^ 2 -
        2 * (10 : ℝ) ^ 2 * twoQueueLogitSecondDeriv 1 10 0 * (1 - Real.exp (-1)) *
          (twoQueueLogit 1 10 0 * (1 - Real.exp (-1)) - 1) ∧
      10 - quadraticApproxL 10 1 1 1 1 =
        quadraticApproxL 10 1 1 1 1 * Real.exp (-1) +
          10 * (twoQueueLogit 1 10 0 + twoQueueLogitDeriv 1 10 0 * quadraticApproxL 10 1 1 1 1 +
            (twoQueueLogitSecondDeriv 1 10 0 / 2) * quadraticApproxL 10 1 1 1 1 ^ 2) *
            (1 - Real.exp (-1)) ∧
      ∃ q : ℝ → Fin 2 → ℝ, IsUpdatingQueueSol 2 10 1 1 1 q ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin 2, 0 ≤ q t i) ∧
        (∀ t ∈ Ici (0 : ℝ), q (t + 2) = q t) ∧
        (∀ i : Fin 2,
          (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) - sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 =
            twoQueueSteadyStateAmplitude 10 1 1 1) := by
  have hcrit : 1 < (10 : ℝ) * 1 / (1 * (2 : ℕ)) := by norm_num
  have hcd : criticalDelay 10 1 1 2 < 1 := criticalDelay_10_1_1_2_lt_one
  have hmin_pos : 0 < twoQueueSteadyStateMin 10 1 1 1 :=
    twoQueueSteadyStateMin_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmin_lt : twoQueueSteadyStateMin 10 1 1 1 < 5 := by
    have h := twoQueueSteadyStateMin_lt_half_rho (by norm_num) (by norm_num) (by norm_num) hcrit hcd
    linarith
  have hamp_pos : 0 < twoQueueSteadyStateAmplitude 10 1 1 1 :=
    twoQueueSteadyStateAmplitude_pos (by norm_num) (by norm_num) (by norm_num) hcrit hcd
  have hamp_lt : twoQueueSteadyStateAmplitude 10 1 1 1 < linearApproxAmplitude 10 1 1 1 :=
    twoQueueSteadyStateAmplitude_lt_linearApproxAmplitude
      (by norm_num) (by norm_num) (by norm_num) hcrit hcd
  have hdisc := quadratic_disc_repaired_pos_10_1_1_1
  have hquad : 10 - quadraticApproxL 10 1 1 1 1 =
      quadraticApproxL 10 1 1 1 1 * Real.exp (-1) +
        10 * (twoQueueLogit 1 10 0 + twoQueueLogitDeriv 1 10 0 * quadraticApproxL 10 1 1 1 1 +
          (twoQueueLogitSecondDeriv 1 10 0 / 2) * quadraticApproxL 10 1 1 1 1 ^ 2) *
          (1 - Real.exp (-1)) := by
    have hsol := quadraticApproxL_solves (lam := 10) (μ := 1) (θ := 1) (Δ := 1) (sgn := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
      (by simpa [div_one, neg_mul, one_mul] using hdisc.le)
    simpa [div_one, neg_mul, one_mul] using hsol
  obtain ⟨hq_sol, hper, hextrema, hamp_eq⟩ :=
    twoQueuePeriodicSol_spec (by norm_num) (by norm_num) (by norm_num) hcrit hcd
  have hnonneg : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin 2,
      0 ≤ updatingQueueTraj 10 1 1 1
        ![twoQueueSteadyStateMin 10 1 1 1, 10 / 1 - twoQueueSteadyStateMin 10 1 1 1] t i := by
    intro t ht i
    have hle : twoQueueSteadyStateMin 10 1 1 1 ≤
        updatingQueueTraj 10 1 1 1
          ![twoQueueSteadyStateMin 10 1 1 1, 10 / 1 - twoQueueSteadyStateMin 10 1 1 1] t i :=
      (hextrema i).1.2 ⟨t, ht, rfl⟩
    linarith
  refine ⟨hcrit, hcd, hmin_pos, hmin_lt, hamp_pos, hamp_lt, hdisc, hquad,
    _, hq_sol, hnonneg, ?_, hamp_eq⟩
  intro t ht
  simpa only [mul_one] using hper t ht

/-- Concrete even-dimension multi-queue supercritical benchmark at
$(N, \lambda, \mu, \theta, \Delta) = (4, 10, 1, 1, 2)$: verifies supercriticality, strict
positivity of the reduced two-queue amplitude `twoQueueSteadyStateAmplitude 5 1 1 2` and its strict
upper bound by `linearApproxAmplitude 5 1 1 2`, and existence of a nonnegative $4$-periodic
two-cluster solution of `IsUpdatingQueueSol 4 10 1 1 2`. -/
theorem evenMultiQueue_supercritical_benchmark :
    1 < (10 : ℝ) * 1 / (1 * (4 : ℕ)) ∧
      criticalDelay 10 1 1 4 < 2 ∧
      0 < twoQueueSteadyStateAmplitude 5 1 1 2 ∧
      twoQueueSteadyStateAmplitude 5 1 1 2 < linearApproxAmplitude 5 1 1 2 ∧
      ∃ q : ℝ → Fin 4 → ℝ, IsUpdatingQueueSol 4 10 1 1 2 q ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin 4, 0 ≤ q t i) ∧
        (∀ t ∈ Ici (0 : ℝ), q (t + 4) = q t) ∧
        (∀ i : Fin 4,
          (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) - sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 =
            twoQueueSteadyStateAmplitude 5 1 1 2) := by
  have hcrit4 : 1 < (10 : ℝ) * 1 / (1 * (4 : ℕ)) := by norm_num
  have hcd4 : criticalDelay 10 1 1 4 < 2 := by
    have hcd : criticalDelay 10 1 1 4 = Real.log (7 / 3) := by
      rw [criticalDelay_apply]
      norm_num
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hcd, Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  have hcrit4' : 1 < (10 : ℝ) * 1 / (1 * ((4 : ℕ) : ℝ)) := by norm_num
  obtain ⟨hamp_pos, hamp_lt, _, q, _, hq_sol, hq_nonneg, hq_per, hq_amp⟩ :=
    exists_evenPeriodicSol_of_even (N := 4) (by decide) (by omega)
      (by norm_num) (by norm_num) (by norm_num) hcrit4' hcd4
  have h5 : (2 : ℝ) * 10 / ((4 : ℕ) : ℝ) = 5 := by norm_num
  rw [h5] at hamp_pos hamp_lt hq_amp
  refine ⟨hcrit4, hcd4, hamp_pos, hamp_lt, q, hq_sol, hq_nonneg, ?_, hq_amp⟩
  intro t ht
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using hq_per t ht

/-- Concrete odd-dimension multi-queue supercritical benchmark at
$(N, \lambda, \mu, \theta, \Delta) = (3, 10, 1, 1, 2)$: verifies supercriticality, positivity of
`oddLinearApproxDenom 3 10 1 1 2`, the $2:1$ linear amplitude scaling relation, existence of a
positive asymmetric solution $(L_1, U_1, L_2, U_2)$ of `IsOddFourEqSystem 3 10 1 1 2` with
exact $2:1$ amplitude ratio, and existence of a nonnegative $4$-periodic cluster solution of
`IsUpdatingQueueSol 3 10 1 1 2` alternating between `twoClusterVec (oddMajorityFinset 0) L₁ U₂`
and `twoClusterVec (oddMajorityFinset 0) U₁ L₂` and attaining continuous-time extrema $(L_1, U_1)$
on `oddMajorityFinset 0` and $(L_2, U_2)$ outside it with oscillation amplitudes $(U_1 - L_1) / 2$
and $(U_2 - L_2) / 2$. -/
theorem oddMultiQueue_supercritical_benchmark :
    1 < (10 : ℝ) * 1 / (1 * (3 : ℕ)) ∧
      criticalDelay 10 1 1 3 < 2 ∧
      0 < oddLinearApproxDenom 3 10 1 1 2 ∧
      oddLinearApproxAmp2 3 10 1 1 2 = 2 * oddLinearApproxAmp1 3 10 1 1 2 ∧
      ∃ L₁ U₁ L₂ U₂ : ℝ, 0 < L₁ ∧ L₁ < U₁ ∧ 0 < L₂ ∧ L₂ < U₂ ∧
        ((U₂ - L₂) / 2 = 2 * ((U₁ - L₁) / 2)) ∧
        IsOddFourEqSystem 3 10 1 1 2 L₁ U₁ L₂ U₂ ∧
        ∃ q : ℝ → Fin 3 → ℝ, IsUpdatingQueueSol 3 10 1 1 2 q ∧
          (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin 3, 0 ≤ q t i) ∧
          q 0 = twoClusterVec (oddMajorityFinset 0) L₁ U₂ ∧
          q 2 = twoClusterVec (oddMajorityFinset 0) U₁ L₂ ∧
          (∀ t ∈ Ici (0 : ℝ), q (t + 4) = q t) ∧
          (∀ i ∈ oddMajorityFinset 0,
            IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L₁ ∧
              IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) U₁ ∧
              (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
                sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 = (U₁ - L₁) / 2) ∧
          (∀ i : Fin 3, i ∉ oddMajorityFinset 0 →
            IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) L₂ ∧
              IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) U₂ ∧
              (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
                sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 = (U₂ - L₂) / 2) := by
  have hcrit3 : 1 < (10 : ℝ) * 1 / (1 * (3 : ℕ)) := by norm_num
  have hcd3 : criticalDelay 10 1 1 3 < 2 := by
    have hcd : criticalDelay 10 1 1 3 = Real.log (13 / 7) := by
      rw [criticalDelay_apply]
      norm_num
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hcd, Real.log_lt_iff_lt_exp (by norm_num)]
    linarith
  have hden_pos : 0 < oddLinearApproxDenom 3 10 1 1 2 :=
    oddLinearApproxDenom_pos (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlin_ratio : oddLinearApproxAmp2 3 10 1 1 2 = 2 * oddLinearApproxAmp1 3 10 1 1 2 := by
    rw [oddLinearApproxAmp2_eq_mul_amp1]
    norm_num
  have hcrit3' : 1 < (10 : ℝ) * 1 / (1 * ((3 : ℕ) : ℝ)) := by norm_num
  obtain ⟨L₁, U₁, L₂, U₂, hsys, hL₁_pos, hL₁_lt, hU₁_gt, hL₂_pos, hL₂_lt, hU₂_gt⟩ :=
    exists_oddFourEqSystem_supercritical (N := 3) (by omega)
      (by norm_num) (by norm_num) (by norm_num) hcrit3' hcd3
  obtain ⟨hc1, hc2⟩ := hsys.weighted_sum (by omega) (by norm_num) (by norm_num)
  have hratio : (U₂ - L₂) / 2 = 2 * ((U₁ - L₁) / 2) := by
    have hr := odd_amplitude_ratio (N := 3) (by omega) hc1 hc2
    norm_num at hr
    linarith
  have hS : 2 * (oddMajorityFinset 0).card = 3 + 1 := by
    rw [card_oddMajorityFinset]
  have halt : IsAlternatingStepPair 10 1 1 2
      (twoClusterVec (oddMajorityFinset 0) L₁ U₂)
      (twoClusterVec (oddMajorityFinset 0) U₁ L₂) :=
    (isAlternatingStepPair_twoClusterVec_odd_iff (by omega) hS).mpr hsys
  obtain ⟨q, hq_sol, hq0, hq2, hq_per⟩ :=
    (isAlternatingStepPair_iff_exists_periodic_sol (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (0 : ℝ) < 2)).mp halt
  have hq0_nonneg : ∀ i : Fin 3, 0 ≤ q 0 i := by
    intro i
    rw [hq0]
    by_cases hi : i ∈ oddMajorityFinset 0
    · rw [twoClusterVec_of_mem hi]
      exact hL₁_pos.le
    · rw [twoClusterVec_of_notMem hi]
      exact (hL₂_pos.trans (hL₂_lt.trans hU₂_gt)).le
  have hq_nonneg : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin 3, 0 ≤ q t i :=
    hq_sol.nonneg_of_nonneg (by norm_num) (by norm_num) (by norm_num) hq0_nonneg
  obtain ⟨hextS, hextSc⟩ := oddClusterPeriodic_extrema_and_amplitude hq_sol
    (by norm_num) (by norm_num) hq0 hq2 hq_per (hL₁_lt.trans hU₁_gt).le (hL₂_lt.trans hU₂_gt).le
  refine ⟨hcrit3, hcd3, hden_pos, hlin_ratio, L₁, U₁, L₂, U₂,
    hL₁_pos, hL₁_lt.trans hU₁_gt, hL₂_pos, hL₂_lt.trans hU₂_gt, hratio, hsys,
    q, hq_sol, hq_nonneg, hq0, hq2, ?_, hextS, hextSc⟩
  intro t ht
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using hq_per t ht

/-- Counterexample to the printed critical-delay validity condition $\lambda / (\mu N) < 1$: at
$(\lambda, \mu, \theta, N) = (1, 1, 1, 2)$, the printed condition $1 / 2 < 1$ holds, yet the
logarithm argument inside the critical delay formula evaluates to $-3 < 0$, the transversal
multiplier satisfies $|J_{\perp}| < 1$ for every $\Delta > 0$, and every FDE solution converges to
$(1 / 2, 1 / 2)$. -/
theorem erratum_criticalDelay_condition_counterexample :
    (0 : ℝ) < 1 ∧
      (1 : ℝ) / (1 * (2 : ℕ)) < 1 ∧
      1 + 2 / ((1 : ℝ) * 1 / (1 * (2 : ℕ)) - 1) = -3 ∧
      ∀ Δ : ℝ, 0 < Δ →
        |transversalMultiplier 1 1 1 Δ 2| < 1 ∧
          ∀ q : ℝ → Fin 2 → ℝ, IsUpdatingQueueSol 2 1 1 1 Δ q →
            Tendsto q atTop (𝓝 (fun _ : Fin 2 ↦ (1 : ℝ) / 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun Δ hΔ ↦ ?_⟩
  refine ⟨abs_transversalMultiplier_lt_one_of_le_one (by norm_num) hΔ (by norm_num)
    (by norm_num), fun q hq ↦ ?_⟩
  simpa only [div_one] using hq.tendsto_equilibrium_of_subcritical
    (by norm_num) (by norm_num) (by norm_num) hΔ (Or.inl (by norm_num))

/-- Counterexample to the printed second-order Taylor quadratic root formula
`quadraticApproxLPaper`: at $(\lambda, \mu, \theta, \Delta) = (10, 1, 1, 1)$, the system is
supercritical ($\lambda\theta / (2\mu) > 1$, $\Delta_{\mathrm{cr}} < 1$), both the printed
discriminant (with $f'(0)$) and the repaired discriminant (with $f''(0)$) are strictly positive,
and neither sign choice ($\mathrm{sgn} = \pm 1$) of `quadraticApproxLPaper` solves the second-order
Taylor fixed-point equation. -/
theorem erratum_quadraticApproxLPaper_counterexample :
    (1 < (10 : ℝ) * 1 / (1 * (2 : ℕ)) ∧ criticalDelay 10 1 1 2 < 1) ∧
      0 < (1 + Real.exp (-1) + 10 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1))) ^ 2 -
        2 * (10 : ℝ) ^ 2 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1)) *
          (twoQueueLogit 1 10 0 * (1 - Real.exp (-1)) - 1) ∧
      0 < (1 + Real.exp (-1) + 10 * twoQueueLogitDeriv 1 10 0 * (1 - Real.exp (-1))) ^ 2 -
        2 * (10 : ℝ) ^ 2 * twoQueueLogitSecondDeriv 1 10 0 * (1 - Real.exp (-1)) *
          (twoQueueLogit 1 10 0 * (1 - Real.exp (-1)) - 1) ∧
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        let L := quadraticApproxLPaper 10 1 1 1 sgn
        10 - L ≠
          L * Real.exp (-1) +
            10 * (twoQueueLogit 1 10 0 + twoQueueLogitDeriv 1 10 0 * L +
              (twoQueueLogitSecondDeriv 1 10 0 / 2) * L ^ 2) * (1 - Real.exp (-1)) := by
  have hcrit : 1 < (10 : ℝ) * 1 / (1 * (2 : ℕ)) := by norm_num
  have hcd := criticalDelay_10_1_1_2_lt_one
  have hdisc_pap := quadratic_disc_paper_pos_10_1_1_1
  have hdisc_rep := quadratic_disc_repaired_pos_10_1_1_1
  refine ⟨⟨hcrit, hcd⟩, hdisc_pap, hdisc_rep, fun sgn hsgn ↦ ?_⟩
  intro L
  set f₀ : ℝ := twoQueueLogit 1 10 0
  set f'₀ : ℝ := twoQueueLogitDeriv 1 10 0
  set f''₀ : ℝ := twoQueueLogitSecondDeriv 1 10 0
  set em : ℝ := Real.exp (-1)
  set A : ℝ := 10 * f''₀ * (1 - em)
  set B : ℝ := 1 + em + 10 * f'₀ * (1 - em)
  set disc_pap : ℝ := B ^ 2 - 2 * 10 ^ 2 * f'₀ * (1 - em) * (f₀ * (1 - em) - 1)
  set disc_rep : ℝ := B ^ 2 - 2 * 10 ^ 2 * f''₀ * (1 - em) * (f₀ * (1 - em) - 1)
  have hf''_neg : f''₀ < 0 := twoQueueLogitSecondDeriv_zero_neg (by norm_num) (by norm_num)
  have hem_pos : 0 < em := Real.exp_pos _
  have hem_lt : em < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1em_pos : 0 < 1 - em := sub_pos.mpr hem_lt
  have hA_ne : A ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hf''_neg.ne) h1em_pos.ne'
  have hL_raw : L = quadraticApproxLPaper 10 1 1 1 sgn := rfl
  have hL_eq : L = (-B + sgn * Real.sqrt disc_pap) / A := by
    rw [hL_raw, quadraticApproxLPaper_def]
    dsimp only [A, B, disc_pap, f₀, f'₀, f''₀, em]
    have h1 : (10 : ℝ) / 1 = 10 := by norm_num
    have h2 : (-1 : ℝ) * 1 = -1 := by norm_num
    rw [h1, h2]
  have hAL_B : A * L + B = sgn * Real.sqrt disc_pap := by
    rw [hL_eq, mul_div_cancel₀ _ hA_ne]
    ring
  have hsq_pap : (A * L + B) ^ 2 = disc_pap := by
    rw [hAL_B, mul_pow, Real.sq_sqrt hdisc_pap.le]
    rcases hsgn with rfl | rfl <;> simp
  intro hsol
  have hquad_L : 10 * (f''₀ / 2) * (1 - em) * L ^ 2 + B * L + (10 * f₀ * (1 - em) - 10) = 0 := by
    dsimp only [B]
    linear_combination -hsol
  have hsq_rep : (A * L + B) ^ 2 = disc_rep := by
    have hmul : (A * L + B) ^ 2 - disc_rep =
        (2 * A) * (10 * (f''₀ / 2) * (1 - em) * L ^ 2 + B * L + (10 * f₀ * (1 - em) - 10)) := by
      dsimp only [A, disc_rep]
      ring
    rw [hquad_L, mul_zero, sub_eq_zero] at hmul
    exact hmul
  have hdisc_eq : disc_pap = disc_rep := hsq_pap.symm.trans hsq_rep
  have hf_diff : f''₀ < f'₀ := twoQueueLogit_deriv_bounds_1_10_0.2.2.2
  have hf0_lt : f₀ < 1 := twoQueueLogit_bounds_1_10_0.2
  have hf0_pos : 0 < f₀ := twoQueueLogit_bounds_1_10_0.1
  have hf_term_neg : f₀ * (1 - em) - 1 < 0 := by nlinarith
  have hdisc_diff : disc_rep - disc_pap =
      2 * 10 ^ 2 * (f'₀ - f''₀) * (1 - em) * (f₀ * (1 - em) - 1) := by
    dsimp only [disc_rep, disc_pap]
    ring
  have hne : disc_rep - disc_pap ≠ 0 := by
    rw [hdisc_diff]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hf_diff.ne'))
      h1em_pos.ne') hf_term_neg.ne
  exact hne (sub_eq_zero.mpr hdisc_eq.symm)

/-- Counterexample to the printed auxiliary $g'(0)$ expression `oddLogitGDerivZeroPaper` at
$(N, \rho, \theta) = (3, 10, 1)$: evaluates both `deriv (oddLogitG 3 10 1) 0` and
`oddLogitGDerivZeroPaper 3 10 1` explicitly and shows they differ strictly. -/
theorem erratum_oddLogitGDeriv_zero_counterexample :
    deriv (oddLogitG 3 10 1) 0 = -12 * Real.exp (-10) / (4 + 2 * Real.exp (-10)) ^ 2 ∧
      oddLogitGDerivZeroPaper 3 10 1 = -8 * Real.exp (-10) / (4 + 2 * Real.exp (-10)) ^ 2 ∧
      deriv (oddLogitG 3 10 1) 0 ≠ oddLogitGDerivZeroPaper 3 10 1 := by
  refine ⟨?_, ?_, deriv_oddLogitG_zero_ne_paper (by omega) 10 (by norm_num)⟩
  · rw [deriv_oddLogitG (by omega) 10 1 0, oddLogitGDeriv_zero (by omega) 10 1]
    norm_num
  · rw [oddLogitGDerivZeroPaper_def]
    norm_num

end Papers.arxiv_2104_13350
