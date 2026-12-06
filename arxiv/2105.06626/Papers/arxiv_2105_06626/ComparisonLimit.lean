module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia
   Lin, "Near- and far-field expansions for stationary solutions of Poisson--Nernst--Planck
   equations", arXiv:2105.06626, https://arxiv.org/abs/2105.06626, DOI:
   https://doi.org/10.1002/mma.7453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06626.ChargeConservingPB
public import Papers.arxiv_2105_06626.SingleIonSolution

import Papers.arxiv_2105_06626.AsymptoticTheta
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Comparison and Limiting Convergence for Charge-Conserving Poisson--Boltzmann Solutions

This module develops the comparison theory between solutions `v_{μ, λ}` of the bi-nonlocal
charge-conserving Poisson--Boltzmann boundary-value problem `(1.20)–(1.21)` and solutions `u_λ` of
the single-ion nonlocal Liouville--Bratu--Gelfand (LBG) problem `(1.05)–(1.06)` via the comparison
difference `w_{μ, λ} = v_{μ, λ} - u_λ` on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2105_06626.solDiff_contDiffOn`, `Papers.arxiv_2105_06626.solDiff_val_zero`,
  `Papers.arxiv_2105_06626.solDiff_derivWithin_eq`,
  `Papers.arxiv_2105_06626.solDiff_derivWithin_zero`,
  `Papers.arxiv_2105_06626.solDiff_derivWithin_one`,
  `Papers.arxiv_2105_06626.solDiff_secondDeriv_eq`,
  `Papers.arxiv_2105_06626.solDiff_secondDeriv_factored`: regularity, boundary values, and the
  difference ODEs `(4.02)` and `(4.03)` on `[0, 1]`.
* `Papers.arxiv_2105_06626.solDiff_nonneg`, `Papers.arxiv_2105_06626.solDiff_strictMonoOn`,
  `Papers.arxiv_2105_06626.solDiff_pos_of_mem_Ioc`,
  `Papers.arxiv_2105_06626.solDiff_le_val_one`,
  `Papers.arxiv_2105_06626.solDiff_derivWithin_nonneg`: nonnegativity and strict monotonicity of
  `w_{μ, λ}` for `0 < μ < λ`.
* `Papers.arxiv_2105_06626.solDiff_integral_ratio_ge`,
  `Papers.arxiv_2105_06626.chargeRatio_comparison_bounds`,
  `Papers.arxiv_2105_06626.exp_solDiff_val_one_bounds`,
  `Papers.arxiv_2105_06626.solDiff_val_one_bounds`,
  `Papers.arxiv_2105_06626.tendsto_exp_neg_singleIon_one_div_sq`,
  `Papers.arxiv_2105_06626.tendsto_solDiff_val_one`,
  `Papers.arxiv_2105_06626.tendsto_max_abs_solDiff`:
  the exponential integral comparison `(4.13)`, `(4.22)`, endpoint bound `(1.29)` / `(4.15)`,
  boundary blow-up scaling `(2.05)` / `(4.16)`, and uniform `C⁰([0, 1])` convergence `(4.04)`.
* `Papers.arxiv_2105_06626.solDiff_derivWithin_sq_le_at_interior_max`,
  `Papers.arxiv_2105_06626.solDiff_derivWithin_sq_le`,
  `Papers.arxiv_2105_06626.tendsto_chargeRatio_diff_atTop`,
  `Papers.arxiv_2105_06626.tendsto_posCoeff_atTop`,
  `Papers.arxiv_2105_06626.tendsto_posCoeff_mul_two_exp_sub_one_atTop`,
  `Papers.arxiv_2105_06626.tendsto_max_abs_deriv_solDiff`: interior gradient estimate `(4.21)`,
  uniform gradient bound, nonlocal coefficient limits, and uniform derivative convergence `(4.05)`.
* `Papers.arxiv_2105_06626.theorem_1_1_monotonicity`, `Papers.arxiv_2105_06626.theorem_1_1_a`,
  `Papers.arxiv_2105_06626.theorem_1_1_a_canonical`, `Papers.arxiv_2105_06626.theorem_1_1_b`,
  `Papers.arxiv_2105_06626.theorem_1_1_b_canonical`: monotonicity and `C¹([0, 1])` convergence as
  `λ → ∞` with `μ λ → 0` (`(1.22)`, `(1.26)`) and as `μ → 0⁺` for fixed `λ > 0`.

## Source correspondence

* Section 4 (`(4.02)–(4.28)`, ``, ``, ``) and
  `` (`(1.22)`, `(1.26)`, `(1.29)`) in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics MeasureTheory Set Filter Topology
open scoped intervalIntegral

namespace Papers.arxiv_2105_06626

/-! ### Regularity, boundary values, and difference equations `(4.02)–(4.03)` -/

/-- For a charge-conserving solution `v` and single-ion solution `u`, `solDiff v u` is `C²` on
`[0, 1]`. -/
theorem solDiff_contDiffOn {mu lam : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    ContDiffOn ℝ 2 (solDiff v u) (Icc 0 1) := by
  rw [solDiff_def]
  exact hv.contDiffOn.sub hu.contDiffOn

/-- `solDiff v u 0 = 0` when `v` solves `(1.20)–(1.21)` and `u` solves `(1.05)–(1.06)`. -/
theorem solDiff_val_zero {mu lam : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    solDiff v u 0 = 0 := by
  rw [solDiff_apply, hv.val_zero, hu.val_zero, sub_zero]

/-- On `[0, 1]`, `derivWithin (solDiff v u) (Icc 0 1)` equals the difference of the within-`[0, 1]`
derivatives of `v` and `u`. -/
theorem solDiff_derivWithin_eq {mu lam : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin (solDiff v u) (Icc 0 1) r =
      derivWithin v (Icc 0 1) r - derivWithin u (Icc 0 1) r := by
  rw [solDiff_def]
  exact ((hv.hasDerivWithinAt hr).fun_sub (hu.hasDerivWithinAt hr)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one r hr)

/-- `derivWithin (solDiff v u) (Icc 0 1) 0 = 0`. -/
theorem solDiff_derivWithin_zero {mu lam : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    derivWithin (solDiff v u) (Icc 0 1) 0 = 0 := by
  rw [solDiff_derivWithin_eq hv hu (left_mem_Icc.mpr zero_le_one),
    hv.derivWithin_zero, hu.derivWithin_zero, sub_zero]

/-- `derivWithin (solDiff v u) (Icc 0 1) 1 = μ`. -/
theorem solDiff_derivWithin_one {mu lam : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    derivWithin (solDiff v u) (Icc 0 1) 1 = mu := by
  rw [solDiff_derivWithin_eq hv hu (right_mem_Icc.mpr zero_le_one),
    hv.derivWithin_one, hu.derivWithin_one]
  ring

private lemma solDiff_hasDerivWithinAt {mu lam : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (solDiff v u) (derivWithin (solDiff v u) (Icc 0 1) r) (Icc 0 1) r :=
  ((solDiff_contDiffOn hv hu).of_le one_le_two).differentiableOn one_ne_zero r hr
    |>.hasDerivWithinAt

private lemma solDiff_hasDerivWithinAt_derivWithin {mu lam : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (derivWithin (solDiff v u) (Icc 0 1))
      (iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r) (Icc 0 1) r := by
  have hc2 := solDiff_contDiffOn hv hu
  have hd_cont : ContinuousOn (derivWithin (solDiff v u) (Icc 0 1)) (Icc 0 1) :=
    (hc2.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have h2_cont : ContinuousOn (iteratedDerivWithin 2 (solDiff v u) (Icc 0 1)) (Icc 0 1) :=
    hc2.continuousOn_iteratedDerivWithin (n := 2) (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  refine TauCeti.hasDerivWithinAt_Icc_of_continuousOn hd_cont h2_cont (fun x hx ↦ ?_) hr
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd_it : HasDerivWithinAt (iteratedDerivWithin 1 (solDiff v u) (Icc 0 1))
      (iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) x) (Icc 0 1) x := by
    rw [iteratedDerivWithin_succ (n := 1)]
    exact ((hc2.differentiableOn_iteratedDerivWithin (m := 1) (n := 2) (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  rw [iteratedDerivWithin_one] at hd_it
  exact hd_it.hasDerivAt hmem

/-- Difference ODE `(4.02)` on `[0, 1]` for `w = v - u`. -/
theorem solDiff_secondDeriv_eq {mu lam : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r =
      mu * Real.exp (v r) / biNonlocalPosIntegral v +
        lam * (Real.exp (-u r) / singleIonIntegral u - Real.exp (-v r) / singleIonIntegral v) := by
  have hc2 := solDiff_contDiffOn hv hu
  have hc1 : ContinuousOn (iteratedDerivWithin 2 (solDiff v u) (Icc 0 1)) (Icc 0 1) :=
    hc2.continuousOn_iteratedDerivWithin (n := 2) (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  have hc_rhs : ContinuousOn
      (fun x ↦ mu * Real.exp (v x) / biNonlocalPosIntegral v +
        lam * (Real.exp (-u x) / singleIonIntegral u - Real.exp (-v x) / singleIonIntegral v))
      (Icc 0 1) :=
    ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hv.continuousOn)).div_const
      _).add (continuousOn_const.mul
        (((Real.continuous_exp.comp_continuousOn hu.continuousOn.neg).div_const _).sub
          ((Real.continuous_exp.comp_continuousOn hv.continuousOn.neg).div_const _)))
  have hclo : r ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  have hne : (𝓝[Ioo (0 : ℝ) 1] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclo
  refine tendsto_nhds_unique_of_eventuallyEq ((hc1 r hr).mono Ioo_subset_Icc_self)
    ((hc_rhs r hr).mono Ioo_subset_Icc_self) (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have h_it : iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) x =
      deriv (derivWithin (solDiff v u) (Icc 0 1)) x := by
    rw [iteratedDerivWithin_succ (n := 1), derivWithin_of_mem_nhds hmem]
    have hev : iteratedDerivWithin 1 (solDiff v u) (Icc 0 1) =ᶠ[𝓝 x]
        derivWithin (solDiff v u) (Icc 0 1) := by
      filter_upwards with y
      rw [iteratedDerivWithin_one]
    exact hev.deriv_eq
  have hev_d : derivWithin (solDiff v u) (Icc 0 1) =ᶠ[𝓝 x]
      fun y ↦ derivWithin v (Icc 0 1) y - derivWithin u (Icc 0 1) y := by
    filter_upwards [hmem] with y hy
    exact solDiff_derivWithin_eq hv hu hy
  have hdv := (hv.hasDerivWithinAt_derivWithin (Ioo_subset_Icc_self hx)).hasDerivAt hmem
  have hdu := (hu.hasDerivWithinAt_derivWithin (Ioo_subset_Icc_self hx)).hasDerivAt hmem
  rw [h_it, hev_d.deriv_eq, (hdv.fun_sub hdu).deriv, singleIonDensity_eq_div]
  ring

/-- Factored difference ODE `(4.03)` on `[0, 1]` for `w = v - u`. -/
theorem solDiff_secondDeriv_factored {mu lam : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r =
      Real.exp (-v r) *
        (mu * Real.exp (2 * v r) / biNonlocalPosIntegral v -
          lam / singleIonIntegral v +
          lam * Real.exp (solDiff v u r) / singleIonIntegral u) := by
  rw [solDiff_secondDeriv_eq hv hu hr, solDiff_apply]
  have h1 : Real.exp (-v r) * Real.exp (2 * v r) = Real.exp (v r) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-v r) * Real.exp (v r - u r) = Real.exp (-u r) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    mu * Real.exp (v r) / biNonlocalPosIntegral v +
        lam * (Real.exp (-u r) / singleIonIntegral u - Real.exp (-v r) / singleIonIntegral v)
        = mu * (Real.exp (-v r) * Real.exp (2 * v r)) / biNonlocalPosIntegral v +
            lam * ((Real.exp (-v r) * Real.exp (v r - u r)) / singleIonIntegral u -
              Real.exp (-v r) / singleIonIntegral v) := by
          rw [h1, h2]
    _ = Real.exp (-v r) *
          (mu * Real.exp (2 * v r) / biNonlocalPosIntegral v -
            lam / singleIonIntegral v +
            lam * Real.exp (v r - u r) / singleIonIntegral u) := by
          ring

/-! ### Nonnegativity and strict monotonicity of `solDiff` (Lemma `lma:4.2`) -/

private lemma solDiff_exp_mul_secondDeriv_strictMono {mu lam a b : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b)
    (hw : solDiff v u b ≤ solDiff v u a) :
    Real.exp (v b) * iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) b <
      Real.exp (v a) * iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) a := by
  have hlam : 0 < lam := hmu.trans hmul
  have hv_lt : v b < v a := hv.strictAntiOn hmu hmul ha hb hab
  have hexp_v : Real.exp (2 * v b) < Real.exp (2 * v a) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hexp_w : Real.exp (solDiff v u b) ≤ Real.exp (solDiff v u a) :=
    Real.exp_le_exp.mpr hw
  have hpos_coeff : 0 < mu / biNonlocalPosIntegral v := div_pos hmu hv.posIntegral_pos
  have hneg_coeff : 0 ≤ lam / singleIonIntegral u :=
    (div_pos hlam hu.singleIonIntegral_pos).le
  have hfact_a : Real.exp (v a) * iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) a =
      mu * Real.exp (2 * v a) / biNonlocalPosIntegral v -
        lam / singleIonIntegral v +
        lam * Real.exp (solDiff v u a) / singleIonIntegral u := by
    rw [solDiff_secondDeriv_factored hv hu ha, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  have hfact_b : Real.exp (v b) * iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) b =
      mu * Real.exp (2 * v b) / biNonlocalPosIntegral v -
        lam / singleIonIntegral v +
        lam * Real.exp (solDiff v u b) / singleIonIntegral u := by
    rw [solDiff_secondDeriv_factored hv hu hb, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  rw [hfact_a, hfact_b]
  have hterm1 : mu * Real.exp (2 * v b) / biNonlocalPosIntegral v <
      mu * Real.exp (2 * v a) / biNonlocalPosIntegral v := by
    rw [mul_div_right_comm, mul_div_right_comm]
    exact mul_lt_mul_of_pos_left hexp_v hpos_coeff
  have hterm2 : lam * Real.exp (solDiff v u b) / singleIonIntegral u ≤
      lam * Real.exp (solDiff v u a) / singleIonIntegral u := by
    rw [mul_div_right_comm, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hexp_w hneg_coeff
  linarith

private lemma not_isMinOn_solDiff_at_one {mu lam a : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    (ha : a < 1) : ¬ IsMinOn (solDiff v u) (Icc a 1) 1 := by
  intro hmin
  have hmin_Iic : IsLocalMinOn (solDiff v u) (Iic 1) 1 := by
    filter_upwards [Icc_mem_nhdsLE ha] with x hx
    exact hmin hx
  have hd1 := solDiff_hasDerivWithinAt hv hu (right_mem_Icc.mpr zero_le_one)
  rw [solDiff_derivWithin_one hv hu] at hd1
  have hd_Iic : HasDerivWithinAt (solDiff v u) mu (Iic 1) 1 :=
    hd1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
  have hle : mu ≤ 0 := hmin_Iic.hasDerivWithinAt_Iic_nonpos hd_Iic
  linarith

private lemma solDiff_secondDeriv_nonneg_of_isMinOn {mu lam a b r₀ : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hr₀_oo : r₀ ∈ Ioo a b)
    (hr₀_min : IsMinOn (solDiff v u) (Icc a b) r₀) :
    0 ≤ iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r₀ := by
  have hr₀_01 : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hr₀_oo.1, hr₀_oo.2.trans_le hb1⟩
  have hloc : IsLocalMin (solDiff v u) r₀ :=
    eventually_of_mem (Icc_mem_nhds hr₀_oo.1 hr₀_oo.2) fun _ hx ↦ hr₀_min hx
  have hcont : ContinuousAt (solDiff v u) r₀ :=
    ((solDiff_contDiffOn hv hu).continuousOn r₀ (Ioo_subset_Icc_self hr₀_01)).continuousAt
      (Icc_mem_nhds hr₀_01.1 hr₀_01.2)
  rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hr₀_01]
  exact TauCeti.deriv_deriv_nonneg_of_isLocalMin hcont hloc

private lemma solDiff_secondDeriv_nonpos_of_isMaxOn {mu lam a b r₀ : ℝ} {v u : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hr₀_oo : r₀ ∈ Ioo a b)
    (hr₀_max : IsMaxOn (solDiff v u) (Icc a b) r₀) :
    iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r₀ ≤ 0 := by
  have hr₀_01 : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hr₀_oo.1, hr₀_oo.2.trans_le hb1⟩
  have hloc : IsLocalMax (solDiff v u) r₀ :=
    eventually_of_mem (Icc_mem_nhds hr₀_oo.1 hr₀_oo.2) fun _ hx ↦ hr₀_max hx
  have hcont : ContinuousAt (solDiff v u) r₀ :=
    ((solDiff_contDiffOn hv hu).continuousOn r₀ (Ioo_subset_Icc_self hr₀_01)).continuousAt
      (Icc_mem_nhds hr₀_01.1 hr₀_01.2)
  rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hr₀_01]
  exact TauCeti.deriv_deriv_nonpos_of_isLocalMax hcont hloc

private lemma solDiff_secondDeriv_eq_zero_of_constOn {v u : ℝ → ℝ} {a b x c : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hx_oo : x ∈ Ioo a b)
    (hconst : ∀ y ∈ Icc a b, solDiff v u y = c) :
    iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) x = 0 := by
  have hx_01 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hx_oo.1, hx_oo.2.trans_le hb1⟩
  rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hx_01]
  have hev : solDiff v u =ᶠ[𝓝 x] fun _ ↦ c :=
    eventually_of_mem (Icc_mem_nhds hx_oo.1 hx_oo.2) hconst
  have hd : deriv (solDiff v u) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev.deriv] with y hy
    simpa using hy
  rw [hd.deriv_eq]
  simp

/-- Nonnegativity of `solDiff v u` on `[0, 1]` for `0 < μ < λ`. -/
theorem solDiff_nonneg {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ solDiff v u r := by
  have hc2 := solDiff_contDiffOn hv hu
  have hw_cont : ContinuousOn (solDiff v u) (Icc 0 1) := hc2.continuousOn
  have hw'_cont : ContinuousOn (derivWithin (solDiff v u) (Icc 0 1)) (Icc 0 1) :=
    (hc2.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hw''_cont : ContinuousOn (iteratedDerivWithin 2 (solDiff v u) (Icc 0 1)) (Icc 0 1) :=
    hc2.continuousOn_iteratedDerivWithin (n := 2) (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  obtain ⟨r₁, hr₁_mem, hr₁_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hw_cont
  have hr₁_ne_one : r₁ ≠ 1 := fun heq ↦
    not_isMinOn_solDiff_at_one hmu hv hu zero_lt_one (heq ▸ hr₁_min)
  have hr₁_lt_one : r₁ < 1 := lt_of_le_of_ne hr₁_mem.2 hr₁_ne_one
  have hr₁_eq_zero : r₁ = 0 := by
    by_contra hr₁_ne0
    have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_mem.1 (Ne.symm hr₁_ne0)
    have hr₁_oo : r₁ ∈ Ioo (0 : ℝ) 1 := ⟨hr₁_pos, hr₁_lt_one⟩
    have hw_r₁_le : solDiff v u r₁ ≤ solDiff v u 0 := hr₁_min (left_mem_Icc.mpr zero_le_one)
    have hw''_r₁_nonneg := solDiff_secondDeriv_nonneg_of_isMinOn hv hu le_rfl le_rfl
      hr₁_oo hr₁_min
    have hlt0 := solDiff_exp_mul_secondDeriv_strictMono hmu hmul hv hu
      (left_mem_Icc.mpr zero_le_one) hr₁_mem hr₁_pos hw_r₁_le
    rw [hv.val_zero, Real.exp_zero, one_mul] at hlt0
    have h_lhs_nn : 0 ≤ Real.exp (v r₁) * iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r₁ :=
      mul_nonneg (Real.exp_pos _).le hw''_r₁_nonneg
    have hw''0_pos : 0 < iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) 0 := by linarith
    obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.continuousWithinAt_iff.mp
      (hw''_cont 0 (left_mem_Icc.mpr zero_le_one))
      (iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) 0 / 2) (half_pos hw''0_pos)
    let δ : ℝ := min (r₁ / 2) (δ' / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (half_pos hδ'_pos)
    have hδ_lt_r₁ : δ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
    have hδ_lt1 : δ < 1 := hδ_lt_r₁.trans hr₁_lt_one
    have hw'_mono : StrictMonoOn (derivWithin (solDiff v u) (Icc 0 1)) (Icc 0 δ) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 δ)
        (f' := iteratedDerivWithin 2 (solDiff v u) (Icc 0 1))
        (hw'_cont.mono (Icc_subset_Icc_right hδ_lt1.le)) (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Icc] at hx
        exact (solDiff_hasDerivWithinAt_derivWithin hv hu
          ⟨hx.1.le, hx.2.le.trans hδ_lt1.le⟩).mono
          (interior_subset.trans (Icc_subset_Icc_right hδ_lt1.le))
      · rw [interior_Icc] at hx
        have hlt := hδ'_ball ⟨hx.1.le, hx.2.le.trans hδ_lt1.le⟩ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
          exact hx.2.trans_le ((min_le_right _ _).trans (half_lt_self hδ'_pos).le))
        rw [Real.dist_eq, abs_lt] at hlt
        linarith
    have hw_mono : StrictMonoOn (solDiff v u) (Icc 0 δ) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 δ)
        (f' := derivWithin (solDiff v u) (Icc 0 1))
        (hw_cont.mono (Icc_subset_Icc_right hδ_lt1.le)) (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Icc] at hx
        exact (solDiff_hasDerivWithinAt hv hu ⟨hx.1.le, hx.2.le.trans hδ_lt1.le⟩).mono
          (interior_subset.trans (Icc_subset_Icc_right hδ_lt1.le))
      · rw [interior_Icc] at hx
        simpa [solDiff_derivWithin_zero hv hu] using
          hw'_mono (left_mem_Icc.mpr hδ_pos.le) (Ioo_subset_Icc_self hx) hx.1
    have hw_δ_pos : 0 < solDiff v u δ := by
      rw [← solDiff_val_zero hv hu]
      exact hw_mono (left_mem_Icc.mpr hδ_pos.le) (right_mem_Icc.mpr hδ_pos.le) hδ_pos
    obtain ⟨r₂, hr₂_mem, hr₂_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(0 : ℝ), left_mem_Icc.mpr hr₁_pos.le⟩ (hw_cont.mono (Icc_subset_Icc_right hr₁_lt_one.le))
    have hw_r₂_pos : 0 < solDiff v u r₂ :=
      lt_of_lt_of_le hw_δ_pos (hr₂_max ⟨hδ_pos.le, hδ_lt_r₁.le⟩)
    have hr₂_ne0 : r₂ ≠ 0 := fun h ↦ by
      rw [h, solDiff_val_zero hv hu] at hw_r₂_pos
      exact lt_irrefl 0 hw_r₂_pos
    have hr₂_ne_r₁ : r₂ ≠ r₁ := fun h ↦ by
      rw [h] at hw_r₂_pos
      rw [solDiff_val_zero hv hu] at hw_r₁_le
      linarith
    have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_mem.1 (Ne.symm hr₂_ne0)
    have hr₂_lt_r₁ : r₂ < r₁ := lt_of_le_of_ne hr₂_mem.2 hr₂_ne_r₁
    have hw''_r₂_nonpos := solDiff_secondDeriv_nonpos_of_isMaxOn hv hu le_rfl
      hr₁_lt_one.le ⟨hr₂_pos, hr₂_lt_r₁⟩ hr₂_max
    have hlt_r₂ := solDiff_exp_mul_secondDeriv_strictMono hmu hmul hv hu
      ⟨hr₂_pos.le, (hr₂_lt_r₁.trans hr₁_lt_one).le⟩ hr₁_mem hr₂_lt_r₁
      (by rw [solDiff_val_zero hv hu] at hw_r₁_le; linarith)
    have h_rhs_np : Real.exp (v r₂) * iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r₂ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hw''_r₂_nonpos
    linarith
  rw [← solDiff_val_zero hv hu, ← hr₁_eq_zero]
  exact hr₁_min hr

private lemma solDiff_monotoneOn {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    MonotoneOn (solDiff v u) (Icc 0 1) := by
  by_contra hnot
  simp only [MonotoneOn, not_forall, not_le] at hnot
  rcases hnot with ⟨a, ha, b, hb, hab_le, hwb_lt⟩
  have hab : a < b := hab_le.lt_of_ne fun h ↦ by subst h; exact lt_irrefl _ hwb_lt
  have hw_cont : ContinuousOn (solDiff v u) (Icc 0 1) := (solDiff_contDiffOn hv hu).continuousOn
  have ha_lt1 : a < 1 := lt_of_lt_of_le hab hb.2
  obtain ⟨r₄, hr₄_mem, hr₄_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨b, hab.le, hb.2⟩ (hw_cont.mono (Icc_subset_Icc_left ha.1))
  have hr₄_ne_a : r₄ ≠ a := fun heq ↦ by
    have hle : solDiff v u r₄ ≤ solDiff v u b := hr₄_min ⟨hab.le, hb.2⟩
    rw [heq] at hle
    linarith
  have hr₄_ne_one : r₄ ≠ 1 := fun heq ↦
    not_isMinOn_solDiff_at_one hmu hv hu ha_lt1 (heq ▸ hr₄_min)
  have ha_lt_r₄ : a < r₄ := lt_of_le_of_ne hr₄_mem.1 (Ne.symm hr₄_ne_a)
  have hr₄_lt1 : r₄ < 1 := lt_of_le_of_ne hr₄_mem.2 hr₄_ne_one
  have hr₄_pos : 0 < r₄ := lt_of_le_of_lt ha.1 ha_lt_r₄
  have hw''_r₄_nonneg := solDiff_secondDeriv_nonneg_of_isMinOn hv hu ha.1 le_rfl
    ⟨ha_lt_r₄, hr₄_lt1⟩ hr₄_min
  have hwr₄_lt_wa : solDiff v u r₄ < solDiff v u a :=
    (hr₄_min ⟨hab.le, hb.2⟩).trans_lt hwb_lt
  have hwb_nn : 0 ≤ solDiff v u b := solDiff_nonneg hmu hmul hv hu hb
  have hwa_pos : 0 < solDiff v u a := hwb_nn.trans_lt hwb_lt
  obtain ⟨r₃, hr₃_mem, hr₃_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr hr₄_pos.le⟩ (hw_cont.mono (Icc_subset_Icc_right hr₄_lt1.le))
  have hwa_le_wr₃ : solDiff v u a ≤ solDiff v u r₃ := hr₃_max ⟨ha.1, ha_lt_r₄.le⟩
  have hr₃_ne0 : r₃ ≠ 0 := fun h ↦ by
    rw [h, solDiff_val_zero hv hu] at hwa_le_wr₃
    linarith
  have hr₃_ne_r₄ : r₃ ≠ r₄ := fun h ↦ by
    rw [h] at hwa_le_wr₃
    linarith
  have hr₃_pos : 0 < r₃ := lt_of_le_of_ne hr₃_mem.1 (Ne.symm hr₃_ne0)
  have hr₃_lt_r₄ : r₃ < r₄ := lt_of_le_of_ne hr₃_mem.2 hr₃_ne_r₄
  have hw''_r₃_nonpos := solDiff_secondDeriv_nonpos_of_isMaxOn hv hu le_rfl hr₄_lt1.le
    ⟨hr₃_pos, hr₃_lt_r₄⟩ hr₃_max
  have hlt := solDiff_exp_mul_secondDeriv_strictMono hmu hmul hv hu
    ⟨hr₃_pos.le, (hr₃_lt_r₄.trans hr₄_lt1).le⟩ ⟨hr₄_pos.le, hr₄_lt1.le⟩ hr₃_lt_r₄
    (hwr₄_lt_wa.trans_le hwa_le_wr₃).le
  have h_lhs_nn : 0 ≤ Real.exp (v r₄) * iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r₄ :=
    mul_nonneg (Real.exp_pos _).le hw''_r₄_nonneg
  have h_rhs_np : Real.exp (v r₃) * iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r₃ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hw''_r₃_nonpos
  linarith

/-- Strict monotonicity of `solDiff v u` on `[0, 1]` for `0 < μ < λ`. -/
theorem solDiff_strictMonoOn {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    StrictMonoOn (solDiff v u) (Icc 0 1) := by
  have hmono := solDiff_monotoneOn hmu hmul hv hu
  intro a ha b hb hab
  by_contra hle
  rw [not_lt] at hle
  have heq : solDiff v u a = solDiff v u b := le_antisymm (hmono ha hb hab.le) hle
  have hconst : ∀ x ∈ Icc a b, solDiff v u x = solDiff v u a := fun x hx ↦
    le_antisymm (heq ▸ hmono (Icc_subset_Icc ha.1 hb.2 hx) hb hx.2)
      (hmono ha (Icc_subset_Icc ha.1 hb.2 hx) hx.1)
  let x₁ : ℝ := (2 * a + b) / 3
  let x₂ : ℝ := (a + 2 * b) / 3
  have hx₁_mem : x₁ ∈ Ioo a b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂_mem : x₂ ∈ Ioo a b := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hx₁₂ : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
  have hw1 := solDiff_secondDeriv_eq_zero_of_constOn ha.1 hb.2 hx₁_mem hconst
  have hw2 := solDiff_secondDeriv_eq_zero_of_constOn ha.1 hb.2 hx₂_mem hconst
  have hlt := solDiff_exp_mul_secondDeriv_strictMono hmu hmul hv hu
    ⟨ha.1.trans_lt hx₁_mem.1 |>.le, hx₁_mem.2.le.trans hb.2⟩
    ⟨ha.1.trans_lt hx₂_mem.1 |>.le, hx₂_mem.2.le.trans hb.2⟩ hx₁₂
    (by rw [hconst x₁ (Ioo_subset_Icc_self hx₁_mem), hconst x₂ (Ioo_subset_Icc_self hx₂_mem)])
  rw [hw1, hw2, mul_zero, mul_zero] at hlt
  exact lt_irrefl 0 hlt

/-- Strict positivity of `solDiff v u` on `(0, 1]` for `0 < μ < λ`. -/
theorem solDiff_pos_of_mem_Ioc {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : 0 < solDiff v u r := by
  rw [← solDiff_val_zero hv hu]
  exact solDiff_strictMonoOn hmu hmul hv hu (left_mem_Icc.mpr zero_le_one)
    (Ioc_subset_Icc_self hr) hr.1

/-- Upper endpoint bound `solDiff v u r ≤ solDiff v u 1` on `[0, 1]` for `0 < μ < λ`. -/
theorem solDiff_le_val_one {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : solDiff v u r ≤ solDiff v u 1 :=
  (solDiff_strictMonoOn hmu hmul hv hu).monotoneOn hr (right_mem_Icc.mpr zero_le_one) hr.2

/-- Nonnegativity of `derivWithin (solDiff v u) (Icc 0 1)` on `[0, 1]` for `0 < μ < λ`. -/
theorem solDiff_derivWithin_nonneg {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (_hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ derivWithin (solDiff v u) (Icc 0 1) r :=
  (solDiff_strictMonoOn hmu hmul hv hu).monotoneOn.derivWithin_nonneg

/-! ### Integral comparisons, boundary estimate `(1.29)` / `(4.15)`, and Lemma `lma:4.3` -/

/-- Integral comparison `(4.13)`: `exp (-w(1)) ≤ ∫₀¹ exp (-v) / ∫₀¹ exp (-u)` for `0 < μ < λ`. -/
theorem solDiff_integral_ratio_ge {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    Real.exp (-solDiff v u 1) ≤ singleIonIntegral v / singleIonIntegral u := by
  have hint_u : IntervalIntegrable (fun s ↦ Real.exp (-solDiff v u 1) * Real.exp (-u s))
      volume 0 1 :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      hu.continuousOn.neg)).intervalIntegrable_of_Icc zero_le_one
  have hint_v : IntervalIntegrable (fun s ↦ Real.exp (-v s)) volume 0 1 :=
    (Real.continuous_exp.comp_continuousOn hv.continuousOn.neg).intervalIntegrable_of_Icc
      zero_le_one
  have hle : ∀ s ∈ Icc (0 : ℝ) 1,
      Real.exp (-solDiff v u 1) * Real.exp (-u s) ≤ Real.exp (-v s) := fun s hs ↦ by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := solDiff_le_val_one hmu hmul hv hu hs
    rw [solDiff_apply] at h1
    linarith
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_u hint_v hle
  rw [intervalIntegral.integral_const_mul, ← singleIonIntegral_def, ← singleIonIntegral_def]
    at hmono
  exact (le_div_iff₀ hu.singleIonIntegral_pos).mpr hmono

private lemma singleIonIntegral_lt_of_solDiff {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    singleIonIntegral v < singleIonIntegral u := by
  have hpos : 0 < ∫ s in (0 : ℝ)..1, (Real.exp (-u s) - Real.exp (-v s)) := by
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_
      ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
    · exact (Real.continuous_exp.comp_continuousOn hu.continuousOn.neg).sub
        (Real.continuous_exp.comp_continuousOn hv.continuousOn.neg)
    · intro s hs
      have hnn := solDiff_nonneg hmu hmul hv hu (Ioc_subset_Icc_self hs)
      rw [solDiff_apply] at hnn
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    · have hw1 := solDiff_pos_of_mem_Ioc hmu hmul hv hu ⟨zero_lt_one, le_rfl⟩
      rw [solDiff_apply] at hw1
      exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hint_u : IntervalIntegrable (fun s ↦ Real.exp (-u s)) volume 0 1 :=
    (Real.continuous_exp.comp_continuousOn hu.continuousOn.neg).intervalIntegrable_of_Icc
      zero_le_one
  have hint_v : IntervalIntegrable (fun s ↦ Real.exp (-v s)) volume 0 1 :=
    (Real.continuous_exp.comp_continuousOn hv.continuousOn.neg).intervalIntegrable_of_Icc
      zero_le_one
  rw [intervalIntegral.integral_sub hint_u hint_v, ← singleIonIntegral_def,
    ← singleIonIntegral_def] at hpos
  linarith

/-- Nonlocal charge ratio comparison `(4.22)` for `0 < μ < λ`:
`λ / ∫₀¹ exp (-u) < λ / ∫₀¹ exp (-v) < (λ / ∫₀¹ exp (-u)) * exp (w(1))`. -/
theorem chargeRatio_comparison_bounds {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    lam / singleIonIntegral u < lam / singleIonIntegral v ∧
      lam / singleIonIntegral v < lam / singleIonIntegral u * Real.exp (solDiff v u 1) := by
  have hlam : 0 < lam := hmu.trans hmul
  have hIu := hu.singleIonIntegral_pos
  have hIv := hv.negIntegral_pos
  have hI_lt := singleIonIntegral_lt_of_solDiff hmu hmul hv hu
  refine ⟨div_lt_div_of_pos_left hlam hIv hI_lt, ?_⟩
  have hstrict_pos : 0 < ∫ s in (0 : ℝ)..1,
      (Real.exp (-v s) - Real.exp (-solDiff v u 1) * Real.exp (-u s)) := by
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_
      ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
    · exact (Real.continuous_exp.comp_continuousOn hv.continuousOn.neg).sub
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hu.continuousOn.neg))
    · intro s hs
      rw [sub_nonneg, ← Real.exp_add, Real.exp_le_exp]
      have h1 := solDiff_le_val_one hmu hmul hv hu (Ioc_subset_Icc_self hs)
      rw [solDiff_apply] at h1
      linarith
    · rw [sub_pos, hv.val_zero, hu.val_zero, neg_zero, Real.exp_zero, mul_one]
      exact Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr (solDiff_pos_of_mem_Ioc hmu hmul hv hu ⟨zero_lt_one, le_rfl⟩))
  have hint_v : IntervalIntegrable (fun s ↦ Real.exp (-v s)) volume 0 1 :=
    (Real.continuous_exp.comp_continuousOn hv.continuousOn.neg).intervalIntegrable_of_Icc
      zero_le_one
  have hint_u : IntervalIntegrable (fun s ↦ Real.exp (-solDiff v u 1) * Real.exp (-u s))
      volume 0 1 :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      hu.continuousOn.neg)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_sub hint_v hint_u, intervalIntegral.integral_const_mul,
    ← singleIonIntegral_def, ← singleIonIntegral_def] at hstrict_pos
  have hexp_lt : Real.exp (-solDiff v u 1) * singleIonIntegral u < singleIonIntegral v := by
    linarith
  have hmul_lt : singleIonIntegral u < Real.exp (solDiff v u 1) * singleIonIntegral v := by
    have hpos_exp := Real.exp_pos (solDiff v u 1)
    calc
      singleIonIntegral u
          = Real.exp (solDiff v u 1) * (Real.exp (-solDiff v u 1) * singleIonIntegral u) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ < Real.exp (solDiff v u 1) * singleIonIntegral v :=
          mul_lt_mul_of_pos_left hexp_lt hpos_exp
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hIv hIu]
  calc
    lam * singleIonIntegral u < lam * (Real.exp (solDiff v u 1) * singleIonIntegral v) :=
      mul_lt_mul_of_pos_left hmul_lt hlam
    _ = lam * Real.exp (solDiff v u 1) * singleIonIntegral v := by ring

/-- Exponential boundary estimate `(1.29)` / `(4.15)` for `0 < μ < λ`:
`1 < exp (w(1)) < (1 - μ / λ)² + (2 - μ / λ) * (μ / λ) * exp (-u(1))`. -/
theorem exp_solDiff_val_one_bounds {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    1 < Real.exp (solDiff v u 1) ∧
      Real.exp (solDiff v u 1) <
        (1 - mu / lam) ^ 2 + (2 - mu / lam) * (mu / lam) * Real.exp (-u 1) := by
  have hlam : 0 < lam := hmu.trans hmul
  have hw1_pos : 0 < solDiff v u 1 := solDiff_pos_of_mem_Ioc hmu hmul hv hu ⟨zero_lt_one, le_rfl⟩
  refine ⟨Real.one_lt_exp_iff.mpr hw1_pos, ?_⟩
  have h_eu := hu.energy_identity (right_mem_Icc.mpr zero_le_one)
  have h_ev := hv.energy_identity (right_mem_Icc.mpr zero_le_one)
  rw [hu.derivWithin_one, singleIonChargeRatio_def] at h_eu
  rw [hv.derivWithin_one] at h_ev
  have hu1_neg : u 1 < 0 := hu.neg_of_mem_Ioc hlam ⟨zero_lt_one, le_rfl⟩
  have hv1_neg : v 1 < 0 := hv.neg_of_mem_Ioc hmu hmul ⟨zero_lt_one, le_rfl⟩
  have h1meu_pos : 0 < 1 - Real.exp (u 1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr hu1_neg)
  have hemu_sub_pos : 0 < Real.exp (-u 1) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hu1_neg))
  have hemv_sub_pos : 0 < Real.exp (-v 1) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hv1_neg))
  have h_first_neg : mu * (Real.exp (v 1) - 1) / biNonlocalPosIntegral v < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hmu (sub_neg.mpr (Real.exp_lt_one_iff.mpr hv1_neg)))
      hv.posIntegral_pos
  have h_ev_lt : (mu - lam) ^ 2 / 2 < lam * (Real.exp (-v 1) - 1) / singleIonIntegral v := by
    linarith
  have h_eu_val : lam ^ 2 / 2 = lam * (Real.exp (-u 1) - 1) / singleIonIntegral u := by
    rw [neg_sq] at h_eu
    rw [h_eu]
    ring
  have h_div_lt : (1 - mu / lam) ^ 2 <
      (singleIonIntegral u / singleIonIntegral v) *
        ((Real.exp (-v 1) - 1) / (Real.exp (-u 1) - 1)) := by
    have hlam2_pos : 0 < lam ^ 2 / 2 := by positivity
    have hratio : (mu - lam) ^ 2 / 2 / (lam ^ 2 / 2) = (1 - mu / lam) ^ 2 := by
      field_simp [hlam.ne']
      ring
    have hratio_rhs : (lam * (Real.exp (-v 1) - 1) / singleIonIntegral v) /
        (lam * (Real.exp (-u 1) - 1) / singleIonIntegral u) =
        (singleIonIntegral u / singleIonIntegral v) *
          ((Real.exp (-v 1) - 1) / (Real.exp (-u 1) - 1)) := by
      field_simp [hlam.ne', hv.negIntegral_pos.ne', hu.singleIonIntegral_pos.ne',
        hemu_sub_pos.ne']
    rw [← hratio, ← hratio_rhs]
    calc
      (mu - lam) ^ 2 / 2 / (lam ^ 2 / 2)
          < (lam * (Real.exp (-v 1) - 1) / singleIonIntegral v) / (lam ^ 2 / 2) :=
          div_lt_div_of_pos_right h_ev_lt hlam2_pos
      _ = (lam * (Real.exp (-v 1) - 1) / singleIonIntegral v) /
            (lam * (Real.exp (-u 1) - 1) / singleIonIntegral u) := by rw [h_eu_val]
  have hfrac_eq : (Real.exp (-v 1) - 1) / (Real.exp (-u 1) - 1) =
      (Real.exp (-solDiff v u 1) - Real.exp (u 1)) / (1 - Real.exp (u 1)) := by
    have hnum : Real.exp (u 1) * (Real.exp (-v 1) - 1) =
        Real.exp (-solDiff v u 1) - Real.exp (u 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, solDiff_apply]
      ring_nf
    have hden : Real.exp (u 1) * (Real.exp (-u 1) - 1) = 1 - Real.exp (u 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← hnum, ← hden, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hfrac_pos : 0 < (Real.exp (-v 1) - 1) / (Real.exp (-u 1) - 1) :=
    div_pos hemv_sub_pos hemu_sub_pos
  have hI_ratio_le : singleIonIntegral u / singleIonIntegral v ≤ Real.exp (solDiff v u 1) := by
    have hge := solDiff_integral_ratio_ge hmu hmul hv hu
    rw [Real.exp_neg] at hge
    calc
      singleIonIntegral u / singleIonIntegral v
          = (singleIonIntegral v / singleIonIntegral u)⁻¹ := (inv_div _ _).symm
      _ ≤ (Real.exp (solDiff v u 1))⁻¹⁻¹ :=
          inv_anti₀ (inv_pos.mpr (Real.exp_pos _)) hge
      _ = Real.exp (solDiff v u 1) := inv_inv _
  have h_sq_lt : (1 - mu / lam) ^ 2 <
      (1 - Real.exp (solDiff v u 1 + u 1)) / (1 - Real.exp (u 1)) := by
    calc
      (1 - mu / lam) ^ 2
          < (singleIonIntegral u / singleIonIntegral v) *
              ((Real.exp (-v 1) - 1) / (Real.exp (-u 1) - 1)) := h_div_lt
      _ ≤ Real.exp (solDiff v u 1) *
            ((Real.exp (-v 1) - 1) / (Real.exp (-u 1) - 1)) :=
          mul_le_mul_of_nonneg_right hI_ratio_le hfrac_pos.le
      _ = Real.exp (solDiff v u 1) *
            ((Real.exp (-solDiff v u 1) - Real.exp (u 1)) / (1 - Real.exp (u 1))) := by
          rw [hfrac_eq]
      _ = (1 - Real.exp (solDiff v u 1 + u 1)) / (1 - Real.exp (u 1)) := by
          rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero]
  have h_mul_lt : (1 - mu / lam) ^ 2 * (1 - Real.exp (u 1)) <
      1 - Real.exp (solDiff v u 1) * Real.exp (u 1) := by
    rw [lt_div_iff₀ h1meu_pos] at h_sq_lt
    rwa [Real.exp_add] at h_sq_lt
  have h_exp_prod : Real.exp (solDiff v u 1) * Real.exp (u 1) <
      (1 - mu / lam) ^ 2 * Real.exp (u 1) + (2 - mu / lam) * (mu / lam) := by
    linarith
  calc
    Real.exp (solDiff v u 1)
        = (Real.exp (solDiff v u 1) * Real.exp (u 1)) * Real.exp (-u 1) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ < ((1 - mu / lam) ^ 2 * Real.exp (u 1) + (2 - mu / lam) * (mu / lam)) *
          Real.exp (-u 1) := mul_lt_mul_of_pos_right h_exp_prod (Real.exp_pos _)
    _ = (1 - mu / lam) ^ 2 * (Real.exp (u 1) * Real.exp (-u 1)) +
          (2 - mu / lam) * (mu / lam) * Real.exp (-u 1) := by ring
    _ = (1 - mu / lam) ^ 2 + (2 - mu / lam) * (mu / lam) * Real.exp (-u 1) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Logarithmic boundary estimate `(1.29)` / `(4.15)` for `0 < μ < λ`. -/
theorem solDiff_val_one_bounds {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    0 < solDiff v u 1 ∧
      solDiff v u 1 <
        Real.log ((1 - mu / lam) ^ 2 + (2 - mu / lam) * (mu / lam) * Real.exp (-u 1)) := by
  obtain ⟨h1, h2⟩ := exp_solDiff_val_one_bounds hmu hmul hv hu
  refine ⟨solDiff_pos_of_mem_Ioc hmu hmul hv hu ⟨zero_lt_one, le_rfl⟩, ?_⟩
  rw [← Real.log_exp (solDiff v u 1)]
  exact Real.log_lt_log (Real.exp_pos _) h2

private lemma tendsto_singleIonIntegral_div_lam :
    Tendsto (fun lam ↦ singleIonIntegral (singleIonSol lam) / lam) atTop
      (𝓝 (2 / Real.pi ^ 2)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp singleIonIntegral_sub_isBigO
  have hrem0 : Tendsto (fun lam ↦
      (singleIonIntegral (singleIonSol lam) - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam)) / lam)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := max C 0)).div_atTop (tendsto_pow_atTop (by omega : 3 ≠ 0)))
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hle
    calc
      |singleIonIntegral (singleIonSol lam) - (2 / Real.pi ^ 2) * (lam + 4 + 4 / lam)| / lam
          ≤ (max C 0 * (1 / lam ^ 2)) / lam :=
          div_le_div_of_nonneg_right
            (hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))) hlam.le
      _ = max C 0 / lam ^ 3 := by ring
  have h_inv1 : Tendsto (fun lam : ℝ ↦ 4 / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h_inv2 : Tendsto (fun lam : ℝ ↦ 4 / lam ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : 2 ≠ 0))
  have hmain : Tendsto (fun lam : ℝ ↦ (2 / Real.pi ^ 2) * (1 + 4 / lam + 4 / lam ^ 2))
      atTop (𝓝 (2 / Real.pi ^ 2)) := by
    have hinner := ((tendsto_const_nhds (x := (1 : ℝ)).add h_inv1).add h_inv2).const_mul
      (2 / Real.pi ^ 2)
    simpa using hinner
  have hsum := hmain.add hrem0
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hne : lam ≠ 0 := hlam.ne'
  field_simp [hne]
  ring

/-- Boundary blow-up scaling `(2.05)` / `(4.16)`: `exp (-singleIonSol lam 1) / lam ^ 2 → π⁻²` as
`λ → ∞`. -/
theorem tendsto_exp_neg_singleIon_one_div_sq :
    Tendsto (fun lam ↦ Real.exp (-singleIonSol lam 1) / lam ^ 2) atTop (𝓝 (Real.pi ^ 2)⁻¹) := by
  have hev : (fun lam ↦ Real.exp (-singleIonSol lam 1) / lam ^ 2) =ᶠ[atTop]
      fun lam ↦ 1 / lam ^ 2 + (singleIonIntegral (singleIonSol lam) / lam) / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hsol := singleIonSol_isSingleIonSol hlam
    rw [hsol.val_one_eq_neg_log hlam, neg_neg]
    have hpos : 0 < 1 + lam / 2 * singleIonIntegral (singleIonSol lam) := by
      nlinarith [hsol.one_le_singleIonIntegral hlam, hlam]
    rw [Real.exp_log hpos]
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne]
  have h_inv2 : Tendsto (fun lam : ℝ ↦ 1 / lam ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : 2 ≠ 0))
  have hlim := h_inv2.add (tendsto_singleIonIntegral_div_lam.div_const 2)
  have hval : (0 : ℝ) + (2 / Real.pi ^ 2) / 2 = (Real.pi ^ 2)⁻¹ := by ring
  rw [hval] at hlim
  exact hlim.congr' hev.symm

private lemma tendsto_exp_neg_one_div_sq_of_eventually {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ Real.exp (-u lam 1) / lam ^ 2) atTop (𝓝 (Real.pi ^ 2)⁻¹) := by
  refine tendsto_exp_neg_singleIon_one_div_sq.congr' ?_
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with lam hsol hlam
  rw [(hsol.eqOn_singleIonSol hlam) (right_mem_Icc.mpr zero_le_one)]

/-- Boundary convergence `(4.09)`: `solDiff (v lam) (u lam) 1 → 0` as `λ → ∞` with
`μ(λ) * λ → 0`. -/
theorem tendsto_solDiff_val_one {mu : ℝ → ℝ} {v u : ℝ → ℝ → ℝ}
    (hmu : ∀ᶠ lam in atTop, 0 < mu lam ∧ mu lam < lam)
    (hmul : Tendsto (fun lam ↦ mu lam * lam) atTop (𝓝 0))
    (hv : ∀ᶠ lam in atTop, IsChargeConservingSol (mu lam) lam (v lam))
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ solDiff (v lam) (u lam) 1) atTop (𝓝 0) := by
  have h_div_lam : Tendsto (fun lam ↦ mu lam / lam) atTop (𝓝 0) := by
    have hlim := hmul.mul (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      (tendsto_pow_atTop (by omega : 2 ≠ 0)))
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne]
  have h416 : Tendsto (fun lam ↦ (mu lam / lam) * Real.exp (-u lam 1)) atTop (𝓝 0) := by
    have hlim := hmul.mul (tendsto_exp_neg_one_div_sq_of_eventually hu)
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne]
  have h_rhs : Tendsto (fun lam ↦
      (1 - mu lam / lam) ^ 2 + (2 - mu lam / lam) * ((mu lam / lam) * Real.exp (-u lam 1)))
      atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub h_div_lam).pow 2).add
      ((tendsto_const_nhds (x := (2 : ℝ)).sub h_div_lam).mul h416)
    simpa using h1
  have hexp_lim : Tendsto (fun lam ↦ Real.exp (solDiff (v lam) (u lam) 1)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs ?_ ?_
    · filter_upwards [hmu, hv, hu] with lam hlam hv_sol hu_sol
      exact (exp_solDiff_val_one_bounds hlam.1 hlam.2 hv_sol hu_sol).1.le
    · filter_upwards [hmu, hv, hu] with lam hlam hv_sol hu_sol
      have hup := (exp_solDiff_val_one_bounds hlam.1 hlam.2 hv_sol hu_sol).2
      linarith [show (2 - mu lam / lam) * (mu lam / lam) * Real.exp (-u lam 1) =
        (2 - mu lam / lam) * ((mu lam / lam) * Real.exp (-u lam 1)) by ring]
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_lim
  simpa [Function.comp_def] using hlog

/-- Uniform `C⁰([0, 1])` convergence `(4.04)`: `sup_{[0, 1]} |solDiff (v lam) (u lam)| → 0` as
`λ → ∞` with `μ λ → 0`. -/
theorem tendsto_max_abs_solDiff {mu : ℝ → ℝ} {v u : ℝ → ℝ → ℝ}
    (hmu : ∀ᶠ lam in atTop, 0 < mu lam ∧ mu lam < lam)
    (hmul : Tendsto (fun lam ↦ mu lam * lam) atTop (𝓝 0))
    (hv : ∀ᶠ lam in atTop, IsChargeConservingSol (mu lam) lam (v lam))
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ sSup ((fun r ↦ |solDiff (v lam) (u lam) r|) '' Icc 0 1))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_solDiff_val_one hmu hmul hv hu) ?_ ?_
  · exact Eventually.of_forall fun lam ↦
      Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
  · filter_upwards [hmu, hv, hu] with lam hlam hv_sol hu_sol
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    rw [abs_of_nonneg (solDiff_nonneg hlam.1 hlam.2 hv_sol hu_sol hr)]
    exact solDiff_le_val_one hlam.1 hlam.2 hv_sol hu_sol hr

/-! ### Derivative estimates `(4.21)`, Lemma `lma:4.4`, and `(4.05)` -/

/-- Interior maximum derivative estimate `(4.18)` and `(4.21)`: if `r₀ ∈ (0, 1)` maximizes
`derivWithin (solDiff v u) (Icc 0 1)` on `[0, 1]`, then `w''(r₀) = 0` and
`w'(r₀)² ≤ -(2 μ (2 exp (v r₀) - 1) / ∫₀¹ exp v) + 2 λ ((∫₀¹ exp (-v))⁻¹ - (∫₀¹ exp (-u))⁻¹)`. -/
theorem solDiff_derivWithin_sq_le_at_interior_max {mu lam r₀ : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hmax : IsMaxOn (derivWithin (solDiff v u) (Icc 0 1)) (Icc 0 1) r₀) :
    iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r₀ = 0 ∧
      derivWithin (solDiff v u) (Icc 0 1) r₀ ^ 2 ≤
        -(2 * mu * (2 * Real.exp (v r₀) - 1) / biNonlocalPosIntegral v) +
          2 * lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹) := by
  have hr₀_icc : r₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr₀
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 r₀ := Icc_mem_nhds hr₀.1 hr₀.2
  have hloc_max : IsLocalMax (derivWithin (solDiff v u) (Icc 0 1)) r₀ :=
    eventually_of_mem hmem fun _ hy ↦ hmax hy
  have hd_it : HasDerivAt (derivWithin (solDiff v u) (Icc 0 1))
      (iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r₀) r₀ :=
    (solDiff_hasDerivWithinAt_derivWithin hv hu hr₀_icc).hasDerivAt hmem
  have hw''_zero : iteratedDerivWithin 2 (solDiff v u) (Icc 0 1) r₀ = 0 := by
    rw [← hd_it.deriv]
    exact hloc_max.deriv_eq_zero
  refine ⟨hw''_zero, ?_⟩
  have h418 := solDiff_secondDeriv_eq hv hu hr₀_icc
  rw [hw''_zero] at h418
  have h_ev := hv.energy_identity hr₀_icc
  have h_eu := hu.energy_identity hr₀_icc
  rw [singleIonChargeRatio_def] at h_eu
  have h_diff := congrArg₂ (· - ·) h_ev h_eu
  have h_sub : (derivWithin v (Icc 0 1) r₀) ^ 2 / 2 - (derivWithin u (Icc 0 1) r₀) ^ 2 / 2 =
      (mu * (2 * Real.exp (v r₀) - 1) / biNonlocalPosIntegral v) -
        lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹) := by
    have h418' : lam * (Real.exp (-v r₀) / singleIonIntegral v -
        Real.exp (-u r₀) / singleIonIntegral u) =
        mu * Real.exp (v r₀) / biNonlocalPosIntegral v := by linarith
    calc
      (derivWithin v (Icc 0 1) r₀) ^ 2 / 2 - (derivWithin u (Icc 0 1) r₀) ^ 2 / 2
          = (mu * (Real.exp (v r₀) - 1) / biNonlocalPosIntegral v +
              lam * (Real.exp (-v r₀) - 1) / singleIonIntegral v) -
              (lam / singleIonIntegral u * (Real.exp (-u r₀) - 1)) := h_diff
      _ = mu * (Real.exp (v r₀) - 1) / biNonlocalPosIntegral v +
            lam * (Real.exp (-v r₀) / singleIonIntegral v -
              Real.exp (-u r₀) / singleIonIntegral u) -
            lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹) := by ring
      _ = mu * (Real.exp (v r₀) - 1) / biNonlocalPosIntegral v +
            mu * Real.exp (v r₀) / biNonlocalPosIntegral v -
            lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹) := by rw [h418']
      _ = mu * (2 * Real.exp (v r₀) - 1) / biNonlocalPosIntegral v -
            lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹) := by ring
  have hw'_eq := solDiff_derivWithin_eq hv hu hr₀_icc
  have hw'_nn : 0 ≤ derivWithin (solDiff v u) (Icc 0 1) r₀ :=
    solDiff_derivWithin_nonneg hmu hmul hv hu hr₀_icc
  have hv'_np : derivWithin v (Icc 0 1) r₀ ≤ 0 := hv.derivWithin_nonpos hmu hmul hr₀_icc
  have hsq_le : derivWithin (solDiff v u) (Icc 0 1) r₀ ^ 2 ≤
      -derivWithin (solDiff v u) (Icc 0 1) r₀ *
        (derivWithin v (Icc 0 1) r₀ + derivWithin u (Icc 0 1) r₀) := by
    have hid : -derivWithin (solDiff v u) (Icc 0 1) r₀ *
        (derivWithin v (Icc 0 1) r₀ + derivWithin u (Icc 0 1) r₀) -
        derivWithin (solDiff v u) (Icc 0 1) r₀ ^ 2 =
        derivWithin (solDiff v u) (Icc 0 1) r₀ *
          (-2 * derivWithin v (Icc 0 1) r₀) := by
      rw [hw'_eq]
      ring
    have hdiff_nn : 0 ≤ derivWithin (solDiff v u) (Icc 0 1) r₀ *
        (-2 * derivWithin v (Icc 0 1) r₀) :=
      mul_nonneg hw'_nn (by linarith)
    linarith
  have hprod_eq : -derivWithin (solDiff v u) (Icc 0 1) r₀ *
      (derivWithin v (Icc 0 1) r₀ + derivWithin u (Icc 0 1) r₀) =
      -((derivWithin v (Icc 0 1) r₀) ^ 2 - (derivWithin u (Icc 0 1) r₀) ^ 2) := by
    rw [hw'_eq]
    ring
  rw [hprod_eq] at hsq_le
  have h2sub : -(derivWithin v (Icc 0 1) r₀ ^ 2 - derivWithin u (Icc 0 1) r₀ ^ 2) =
      -(2 * mu * (2 * Real.exp (v r₀) - 1) / biNonlocalPosIntegral v) +
        2 * lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹) := by
    linear_combination -2 * h_sub
  linarith

/-- Uniform gradient-squared bound on `[0, 1]` for `0 < μ < λ`. -/
theorem solDiff_derivWithin_sq_le {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin (solDiff v u) (Icc 0 1) r ^ 2 ≤
      max (mu ^ 2)
        (2 * mu / biNonlocalPosIntegral v +
          2 * lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹)) := by
  have hc2 := solDiff_contDiffOn hv hu
  have hw'_cont : ContinuousOn (derivWithin (solDiff v u) (Icc 0 1)) (Icc 0 1) :=
    (hc2.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hw'_cont
  have hw'_nn : 0 ≤ derivWithin (solDiff v u) (Icc 0 1) r :=
    solDiff_derivWithin_nonneg hmu hmul hv hu hr
  have hw'_le : derivWithin (solDiff v u) (Icc 0 1) r ≤
      derivWithin (solDiff v u) (Icc 0 1) r₀ := hr₀_max hr
  have hsq_mono : derivWithin (solDiff v u) (Icc 0 1) r ^ 2 ≤
      derivWithin (solDiff v u) (Icc 0 1) r₀ ^ 2 :=
    pow_le_pow_left₀ hw'_nn hw'_le 2
  refine hsq_mono.trans ?_
  rcases hr₀_mem.1.eq_or_lt with rfl | hr₀_pos
  · rw [solDiff_derivWithin_zero hv hu, zero_pow two_ne_zero]
    exact le_trans (sq_nonneg mu) (le_max_left _ _)
  · rcases hr₀_mem.2.eq_or_lt with rfl | hr₀_lt
    · rw [solDiff_derivWithin_one hv hu]
      exact le_max_left _ _
    · have h_int := (solDiff_derivWithin_sq_le_at_interior_max hmu hmul hv hu
        ⟨hr₀_pos, hr₀_lt⟩ hr₀_max).2
      have hexp_pos : 0 < Real.exp (v r₀) := Real.exp_pos _
      have hterm1 : -(2 * mu * (2 * Real.exp (v r₀) - 1) / biNonlocalPosIntegral v) ≤
          2 * mu / biNonlocalPosIntegral v := by
        have hnum : -(2 * mu * (2 * Real.exp (v r₀) - 1)) ≤ 2 * mu := by nlinarith
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hnum hv.posIntegral_pos.le
      refine (h_int.trans ?_).trans (le_max_right _ _)
      gcongr

private lemma inv_biNonlocalPosIntegral_le_singleIonIntegral {mu lam : ℝ} {v : ℝ → ℝ}
    (hv : IsChargeConservingSol mu lam v) :
    (biNonlocalPosIntegral v)⁻¹ ≤ singleIonIntegral v := by
  have hholder := hv.one_le_posIntegral_mul_negIntegral
  have hIpos := hv.posIntegral_pos
  calc
    (biNonlocalPosIntegral v)⁻¹
        = 1 * (biNonlocalPosIntegral v)⁻¹ := (one_mul _).symm
    _ ≤ (biNonlocalPosIntegral v * singleIonIntegral v) * (biNonlocalPosIntegral v)⁻¹ :=
        mul_le_mul_of_nonneg_right hholder (inv_pos.mpr hIpos).le
    _ = singleIonIntegral v := by field_simp [hIpos.ne']

private lemma chargeRatio_diff_bounds {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    0 < lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹) ∧
      lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹) <
        (lam / singleIonIntegral u) * (Real.exp (solDiff v u 1) - 1) := by
  have hcmp := chargeRatio_comparison_bounds hmu hmul hv hu
  have hrew : lam * ((singleIonIntegral v)⁻¹ - (singleIonIntegral u)⁻¹) =
      lam / singleIonIntegral v - lam / singleIonIntegral u := by ring
  rw [hrew]
  exact ⟨sub_pos.mpr hcmp.1, by linarith [hcmp.2]⟩

/-- Negative-exponent charge ratio convergence:
`λ ((∫₀¹ exp (-v))⁻¹ - (∫₀¹ exp (-u))⁻¹) → 0` as `λ → ∞` with `μ(λ) * λ → 0`. -/
theorem tendsto_chargeRatio_diff_atTop {mu : ℝ → ℝ} {v u : ℝ → ℝ → ℝ}
    (hmu : ∀ᶠ lam in atTop, 0 < mu lam ∧ mu lam < lam)
    (hmul : Tendsto (fun lam ↦ mu lam * lam) atTop (𝓝 0))
    (hv : ∀ᶠ lam in atTop, IsChargeConservingSol (mu lam) lam (v lam))
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ lam * ((singleIonIntegral (v lam))⁻¹ - (singleIonIntegral (u lam))⁻¹))
      atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun lam ↦ Real.exp (solDiff (v lam) (u lam) 1) - 1) atTop (𝓝 0) := by
    have h1 := ((Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_solDiff_val_one hmu hmul hv hu))).sub_const 1
    simpa [Function.comp_def] using h1
  have h_upper : Tendsto
      (fun lam ↦ (Real.pi ^ 2 / 2) * (Real.exp (solDiff (v lam) (u lam) 1) - 1)) atTop (𝓝 0) := by
    simpa using hexp_lim.const_mul (Real.pi ^ 2 / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [hmu, hv, hu] with lam hlam hv_sol hu_sol
    exact (chargeRatio_diff_bounds hlam.1 hlam.2 hv_sol hu_sol).1.le
  · filter_upwards [hmu, hv, hu] with lam hlam hv_sol hu_sol
    have hlam_pos : 0 < lam := hlam.1.trans hlam.2
    have hup := (chargeRatio_diff_bounds hlam.1 hlam.2 hv_sol hu_sol).2
    have hj_lt : lam / singleIonIntegral (u lam) < Real.pi ^ 2 / 2 := by
      rw [← singleIonChargeRatio_def]
      exact hu_sol.singleIonChargeRatio_lt hlam_pos
    have hexp_sub_pos : 0 < Real.exp (solDiff (v lam) (u lam) 1) - 1 := by
      have hw1 := solDiff_pos_of_mem_Ioc hlam.1 hlam.2 hv_sol hu_sol ⟨zero_lt_one, le_rfl⟩
      exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hw1)
    exact hup.le.trans (mul_le_mul_of_nonneg_right hj_lt.le hexp_sub_pos.le)

/-- Positive-exponent nonlocal coefficient convergence: `μ(λ) / ∫₀¹ exp v → 0` as `λ → ∞` with
`μ(λ) * λ → 0`. -/
theorem tendsto_posCoeff_atTop {mu : ℝ → ℝ} {v u : ℝ → ℝ → ℝ}
    (hmu : ∀ᶠ lam in atTop, 0 < mu lam ∧ mu lam < lam)
    (hmul : Tendsto (fun lam ↦ mu lam * lam) atTop (𝓝 0))
    (hv : ∀ᶠ lam in atTop, IsChargeConservingSol (mu lam) lam (v lam))
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ mu lam / biNonlocalPosIntegral (v lam)) atTop (𝓝 0) := by
  have h_upper : Tendsto (fun lam ↦
      (mu lam * lam) * (singleIonIntegral (singleIonSol lam) / lam)) atTop (𝓝 0) := by
    have hlim := hmul.mul tendsto_singleIonIntegral_div_lam
    simpa using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [hmu, hv] with lam hlam hv_sol
    exact (div_pos hlam.1 hv_sol.posIntegral_pos).le
  · filter_upwards [hmu, hv, hu, eventually_gt_atTop (0 : ℝ)] with lam hlam hv_sol hu_sol hlam_pos
    have h_inv_le := inv_biNonlocalPosIntegral_le_singleIonIntegral hv_sol
    have hIv_lt : singleIonIntegral (v lam) < singleIonIntegral (u lam) :=
      singleIonIntegral_lt_of_solDiff hlam.1 hlam.2 hv_sol hu_sol
    have hIu_eq : singleIonIntegral (u lam) = singleIonIntegral (singleIonSol lam) :=
      singleIonIntegral_congr (hu_sol.eqOn_singleIonSol hlam_pos)
    calc
      mu lam / biNonlocalPosIntegral (v lam)
          = mu lam * (biNonlocalPosIntegral (v lam))⁻¹ := div_eq_mul_inv _ _
      _ ≤ mu lam * singleIonIntegral (v lam) :=
          mul_le_mul_of_nonneg_left h_inv_le hlam.1.le
      _ ≤ mu lam * singleIonIntegral (singleIonSol lam) :=
          mul_le_mul_of_nonneg_left (hIu_eq ▸ hIv_lt.le) hlam.1.le
      _ = (mu lam * lam) * (singleIonIntegral (singleIonSol lam) / lam) := by
          field_simp [hlam_pos.ne']

/-- Positive-exponent nonlocal coefficient convergence: for any sequence of points
`r lam ∈ [0, 1]` (such as an interior maximizer of `(v lam - u lam)'`),
`μ(λ) * (2 * exp (v lam (r lam)) - 1) / ∫₀¹ exp (v lam) → 0` as `λ → ∞` with `μ(λ) * λ → 0`. -/
theorem tendsto_posCoeff_mul_two_exp_sub_one_atTop {mu : ℝ → ℝ} {v u : ℝ → ℝ → ℝ}
    {r : ℝ → ℝ} (hr : ∀ᶠ lam in atTop, r lam ∈ Icc (0 : ℝ) 1)
    (hmu : ∀ᶠ lam in atTop, 0 < mu lam ∧ mu lam < lam)
    (hmul : Tendsto (fun lam ↦ mu lam * lam) atTop (𝓝 0))
    (hv : ∀ᶠ lam in atTop, IsChargeConservingSol (mu lam) lam (v lam))
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ mu lam * (2 * Real.exp (v lam (r lam)) - 1) / biNonlocalPosIntegral (v lam))
      atTop (𝓝 0) := by
  have h_upper :
      Tendsto (fun lam ↦ 3 * (mu lam / biNonlocalPosIntegral (v lam))) atTop (𝓝 0) := by
    simpa using (tendsto_posCoeff_atTop hmu hmul hv hu).const_mul 3
  refine squeeze_zero_norm' ?_ h_upper
  filter_upwards [hr, hmu, hv] with lam hr_mem hlam hv_sol
  have hexp_pos : 0 < Real.exp (v lam (r lam)) := Real.exp_pos _
  have hexp_le : Real.exp (v lam (r lam)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (hv_sol.nonpos hlam.1 hlam.2 hr_mem)
  have habs : |2 * Real.exp (v lam (r lam)) - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpos_div : 0 ≤ mu lam / biNonlocalPosIntegral (v lam) :=
    (div_pos hlam.1 hv_sol.posIntegral_pos).le
  calc
    ‖mu lam * (2 * Real.exp (v lam (r lam)) - 1) / biNonlocalPosIntegral (v lam)‖
        = |2 * Real.exp (v lam (r lam)) - 1| * (mu lam / biNonlocalPosIntegral (v lam)) := by
          rw [Real.norm_eq_abs, mul_comm (mu lam), mul_div_assoc, abs_mul,
            abs_of_nonneg hpos_div]
    _ ≤ 3 * (mu lam / biNonlocalPosIntegral (v lam)) :=
          mul_le_mul_of_nonneg_right habs hpos_div

/-- Uniform `C¹` derivative convergence `(4.05)`:
`sup_{[0, 1]} |derivWithin (solDiff (v lam) (u lam)) (Icc 0 1)| → 0` as `λ → ∞` with `μ λ → 0`. -/
theorem tendsto_max_abs_deriv_solDiff {mu : ℝ → ℝ} {v u : ℝ → ℝ → ℝ}
    (hmu : ∀ᶠ lam in atTop, 0 < mu lam ∧ mu lam < lam)
    (hmul : Tendsto (fun lam ↦ mu lam * lam) atTop (𝓝 0))
    (hv : ∀ᶠ lam in atTop, IsChargeConservingSol (mu lam) lam (v lam))
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦
        sSup ((fun r ↦ |derivWithin (solDiff (v lam) (u lam)) (Icc 0 1) r|) '' Icc 0 1))
      atTop (𝓝 0) := by
  have hmu_lim : Tendsto mu atTop (𝓝 0) := by
    have hlim := hmul.mul (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id)
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    dsimp only [id]
    field_simp [hlam.ne']
  let B : ℝ → ℝ := fun lam ↦
    max (mu lam ^ 2)
      (2 * (mu lam / biNonlocalPosIntegral (v lam)) +
        2 * (lam * ((singleIonIntegral (v lam))⁻¹ - (singleIonIntegral (u lam))⁻¹)))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun lam ↦ mu lam ^ 2) atTop (𝓝 0) := by simpa using hmu_lim.pow 2
    have h2 : Tendsto (fun lam ↦ 2 * (mu lam / biNonlocalPosIntegral (v lam))) atTop (𝓝 0) := by
      simpa using (tendsto_posCoeff_atTop hmu hmul hv hu).const_mul 2
    have h3 : Tendsto (fun lam ↦
        2 * (lam * ((singleIonIntegral (v lam))⁻¹ - (singleIonIntegral (u lam))⁻¹)))
        atTop (𝓝 0) := by
      simpa using (tendsto_chargeRatio_diff_atTop hmu hmul hv hu).const_mul 2
    simpa [B] using h1.max (h2.add h3)
  have hsqrtB_lim : Tendsto (fun lam ↦ Real.sqrt (B lam)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto).comp hB_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrtB_lim ?_ ?_
  · exact Eventually.of_forall fun lam ↦
      Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
  · filter_upwards [hmu, hv, hu] with lam hlam hv_sol hu_sol
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    have hsq := solDiff_derivWithin_sq_le hlam.1 hlam.2 hv_sol hu_sol hr
    have hB_eq : B lam = max (mu lam ^ 2)
        (2 * mu lam / biNonlocalPosIntegral (v lam) +
          2 * lam * ((singleIonIntegral (v lam))⁻¹ - (singleIonIntegral (u lam))⁻¹)) := by
      dsimp [B]
      ring_nf
    rw [← hB_eq] at hsq
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq

/-! ### Main comparison and limit theorem (``) -/

/-- Monotonicity part of the comparison theorem: for `0 < μ < λ`, both `v` and `u` are strictly
decreasing on `[0, 1]`, while `solDiff v u` is strictly increasing on `[0, 1]`. -/
theorem theorem_1_1_monotonicity {mu lam : ℝ} {v u : ℝ → ℝ}
    (hmu : 0 < mu) (hmul : mu < lam)
    (hv : IsChargeConservingSol mu lam v) (hu : IsSingleIonSol lam u) :
    StrictAntiOn v (Icc 0 1) ∧ StrictAntiOn u (Icc 0 1) ∧ StrictMonoOn (solDiff v u) (Icc 0 1) :=
  ⟨hv.strictAntiOn hmu hmul, hu.strictAntiOn (hmu.trans hmul),
    solDiff_strictMonoOn hmu hmul hv hu⟩

/-- Convergence part `(a)` (`(1.22)`, `(1.26)`): if `0 < μ(λ) < λ` eventually and
`μ(λ) * λ → 0` as `λ → ∞`, then `domainC1Norm (Icc 0 1) (solDiff (v lam) (u lam)) → 0`. -/
theorem theorem_1_1_a {mu : ℝ → ℝ} {v u : ℝ → ℝ → ℝ}
    (hmu : ∀ᶠ lam in atTop, 0 < mu lam ∧ mu lam < lam)
    (hmul : Tendsto (fun lam ↦ mu lam * lam) atTop (𝓝 0))
    (hv : ∀ᶠ lam in atTop, IsChargeConservingSol (mu lam) lam (v lam))
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ domainC1Norm (Icc 0 1) (solDiff (v lam) (u lam))) atTop (𝓝 0) := by
  let M₀ : ℝ → ℝ := fun lam ↦ sSup ((fun r ↦ |solDiff (v lam) (u lam) r|) '' Icc 0 1)
  let M₁ : ℝ → ℝ := fun lam ↦
    sSup ((fun r ↦ |derivWithin (solDiff (v lam) (u lam)) (Icc 0 1) r|) '' Icc 0 1)
  have hM₀_lim : Tendsto M₀ atTop (𝓝 0) := tendsto_max_abs_solDiff hmu hmul hv hu
  have hM₁_lim : Tendsto M₁ atTop (𝓝 0) := tendsto_max_abs_deriv_solDiff hmu hmul hv hu
  have hsum_lim : Tendsto (fun lam ↦ M₀ lam + M₁ lam) atTop (𝓝 0) := by
    simpa using hM₀_lim.add hM₁_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim ?_ ?_
  · exact Eventually.of_forall fun lam ↦ domainC1Norm_nonneg (Icc 0 1) (solDiff (v lam) (u lam))
  · filter_upwards [hv, hu] with lam hv_sol hu_sol
    have hM₀_nn : 0 ≤ M₀ lam := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
    have hM₁_nn : 0 ≤ M₁ lam := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
    have hc2 := solDiff_contDiffOn hv_sol hu_sol
    have hbdd_c1 := bddAbove_c1Values_of_contDiffOn_Icc isCompact_Icc Subset.rfl
      (hc2.of_le one_le_two)
    have hbdd_0 : BddAbove ((fun r ↦ |solDiff (v lam) (u lam) r|) '' Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn hc2.continuousOn.abs).bddAbove
    have hbdd_1 : BddAbove
        ((fun r ↦ |derivWithin (solDiff (v lam) (u lam)) (Icc 0 1) r|) '' Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn
        ((hc2.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
          le_rfl).abs).bddAbove
    rw [domainC1Norm_le_iff (add_nonneg hM₀_nn hM₁_nn) hbdd_c1]
    intro r hr
    exact add_le_add (le_csSup hbdd_0 ⟨r, hr, rfl⟩) (le_csSup hbdd_1 ⟨r, hr, rfl⟩)

/-- Canonical specialization of `theorem_1_1_a` to `chargeConservingSol` and `singleIonSol`. -/
theorem theorem_1_1_a_canonical {mu : ℝ → ℝ}
    (hmu : ∀ᶠ lam in atTop, 0 < mu lam ∧ mu lam < lam)
    (hmul : Tendsto (fun lam ↦ mu lam * lam) atTop (𝓝 0)) :
    Tendsto
      (fun lam ↦
        domainC1Norm (Icc 0 1) (solDiff (chargeConservingSol (mu lam) lam) (singleIonSol lam)))
      atTop (𝓝 0) :=
  theorem_1_1_a hmu hmul
    (hmu.mono fun _ h ↦ chargeConservingSol_isChargeConservingSol h.1 h.2)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)

/-- Convergence part `(b)` (`(4.24)–(4.28)`): for fixed `λ > 0`, as `μ → 0⁺`,
`domainC1Norm (Icc 0 1) (solDiff (v mu) u) → 0`. -/
theorem theorem_1_1_b {lam : ℝ} {u : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hlam : 0 < lam) (hu : IsSingleIonSol lam u)
    (hv : ∀ᶠ mu in 𝓝[>] 0, IsChargeConservingSol mu lam (v mu)) :
    Tendsto (fun mu ↦ domainC1Norm (Icc 0 1) (solDiff (v mu) u)) (𝓝[>] 0) (𝓝 0) := by
  have hmu_ioo : ∀ᶠ mu in 𝓝[>] 0, 0 < mu ∧ mu < lam := Ioo_mem_nhdsGT hlam
  have hmu_id : Tendsto (fun mu : ℝ ↦ mu) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.continuousWithinAt.tendsto
  have h_div_lam : Tendsto (fun mu : ℝ ↦ mu / lam) (𝓝[>] 0) (𝓝 0) := by
    simpa using hmu_id.div_const lam
  have h_rhs_424 : Tendsto (fun mu : ℝ ↦
      (1 - mu / lam) ^ 2 + (2 - mu / lam) * (mu / lam) * Real.exp (-u 1)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub h_div_lam).pow 2).add
      (((tendsto_const_nhds (x := (2 : ℝ)).sub h_div_lam).mul h_div_lam).mul
        (tendsto_const_nhds (x := Real.exp (-u 1))))
    simpa using h1
  have hexp_w1 : Tendsto (fun mu ↦ Real.exp (solDiff (v mu) u 1)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_424 ?_ ?_
    · filter_upwards [hmu_ioo, hv] with mu hmu hv_sol
      exact (exp_solDiff_val_one_bounds hmu.1 hmu.2 hv_sol hu).1.le
    · filter_upwards [hmu_ioo, hv] with mu hmu hv_sol
      exact (exp_solDiff_val_one_bounds hmu.1 hmu.2 hv_sol hu).2.le
  have hw1_lim : Tendsto (fun mu ↦ solDiff (v mu) u 1) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_w1
  have hj_diff_lim : Tendsto
      (fun mu ↦ lam * ((singleIonIntegral (v mu))⁻¹ - (singleIonIntegral u)⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    have h_upper : Tendsto
        (fun mu ↦ (lam / singleIonIntegral u) * (Real.exp (solDiff (v mu) u 1) - 1))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := (hexp_w1.sub_const 1).const_mul (lam / singleIonIntegral u)
      simpa using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [hmu_ioo, hv] with mu hmu hv_sol
      exact (chargeRatio_diff_bounds hmu.1 hmu.2 hv_sol hu).1.le
    · filter_upwards [hmu_ioo, hv] with mu hmu hv_sol
      exact (chargeRatio_diff_bounds hmu.1 hmu.2 hv_sol hu).2.le
  have hpos_coeff_lim : Tendsto (fun mu ↦ mu / biNonlocalPosIntegral (v mu)) (𝓝[>] 0) (𝓝 0) := by
    have h_upper : Tendsto (fun mu ↦ mu * singleIonIntegral u) (𝓝[>] 0) (𝓝 0) := by
      simpa using hmu_id.mul_const (singleIonIntegral u)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [hmu_ioo, hv] with mu hmu hv_sol
      exact (div_pos hmu.1 hv_sol.posIntegral_pos).le
    · filter_upwards [hmu_ioo, hv] with mu hmu hv_sol
      have h_inv_le := inv_biNonlocalPosIntegral_le_singleIonIntegral hv_sol
      have hIv_lt : singleIonIntegral (v mu) < singleIonIntegral u :=
        singleIonIntegral_lt_of_solDiff hmu.1 hmu.2 hv_sol hu
      calc
        mu / biNonlocalPosIntegral (v mu)
            = mu * (biNonlocalPosIntegral (v mu))⁻¹ := div_eq_mul_inv _ _
        _ ≤ mu * singleIonIntegral (v mu) := mul_le_mul_of_nonneg_left h_inv_le hmu.1.le
        _ ≤ mu * singleIonIntegral u := mul_le_mul_of_nonneg_left hIv_lt.le hmu.1.le
  let B : ℝ → ℝ := fun mu ↦
    max (mu ^ 2)
      (2 * (mu / biNonlocalPosIntegral (v mu)) +
        2 * (lam * ((singleIonIntegral (v mu))⁻¹ - (singleIonIntegral u)⁻¹)))
  have hB_lim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun mu : ℝ ↦ mu ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using hmu_id.pow 2
    have h2 : Tendsto (fun mu ↦ 2 * (mu / biNonlocalPosIntegral (v mu))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hpos_coeff_lim.const_mul 2
    have h3 : Tendsto (fun mu ↦
        2 * (lam * ((singleIonIntegral (v mu))⁻¹ - (singleIonIntegral u)⁻¹)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hj_diff_lim.const_mul 2
    simpa [B] using h1.max (h2.add h3)
  have hbound_lim : Tendsto (fun mu ↦ solDiff (v mu) u 1 + Real.sqrt (B mu)) (𝓝[>] 0) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hB_lim
    simpa [Function.comp_def] using hw1_lim.add hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
  · exact Eventually.of_forall fun mu ↦ domainC1Norm_nonneg (Icc 0 1) (solDiff (v mu) u)
  · filter_upwards [hmu_ioo, hv] with mu hmu hv_sol
    have hc2 := solDiff_contDiffOn hv_sol hu
    have hbdd_c1 := bddAbove_c1Values_of_contDiffOn_Icc isCompact_Icc Subset.rfl
      (hc2.of_le one_le_two)
    have hw1_nn : 0 ≤ solDiff (v mu) u 1 :=
      solDiff_nonneg hmu.1 hmu.2 hv_sol hu (right_mem_Icc.mpr zero_le_one)
    rw [domainC1Norm_le_iff (add_nonneg hw1_nn (Real.sqrt_nonneg _)) hbdd_c1]
    intro r hr
    have hr_val : |solDiff (v mu) u r| ≤ solDiff (v mu) u 1 := by
      rw [abs_of_nonneg (solDiff_nonneg hmu.1 hmu.2 hv_sol hu hr)]
      exact solDiff_le_val_one hmu.1 hmu.2 hv_sol hu hr
    have hr_deriv : |derivWithin (solDiff (v mu) u) (Icc 0 1) r| ≤ Real.sqrt (B mu) := by
      have hsq := solDiff_derivWithin_sq_le hmu.1 hmu.2 hv_sol hu hr
      have hB_eq : B mu = max (mu ^ 2)
          (2 * mu / biNonlocalPosIntegral (v mu) +
            2 * lam * ((singleIonIntegral (v mu))⁻¹ - (singleIonIntegral u)⁻¹)) := by
        dsimp [B]
        ring_nf
      rw [← hB_eq] at hsq
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    exact add_le_add hr_val hr_deriv

/-- Canonical specialization of `theorem_1_1_b` to `chargeConservingSol` and `singleIonSol`. -/
theorem theorem_1_1_b_canonical {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (fun mu ↦ domainC1Norm (Icc 0 1) (solDiff (chargeConservingSol mu lam) (singleIonSol lam)))
      (𝓝[>] 0) (𝓝 0) :=
  theorem_1_1_b hlam (singleIonSol_isSingleIonSol hlam)
    (Eventually.mono (Ioo_mem_nhdsGT hlam) fun _ h ↦
      chargeConservingSol_isChargeConservingSol h.1 h.2)

end Papers.arxiv_2105_06626
