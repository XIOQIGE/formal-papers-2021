module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_00073.CylinderWinding
public import Papers.arxiv_2112_00073.DiracBoundStates
public import Papers.arxiv_2112_00073.DiracEquations
public import Papers.arxiv_2112_00073.HydrogenicSpectra
public import Papers.arxiv_2112_00073.NullclineCriteria
public import Papers.arxiv_2112_00073.OmegaBarriers
public import Papers.arxiv_2112_00073.OmegaConnectors
public import Papers.arxiv_2112_00073.ThetaConnectorsNeg
public import Papers.arxiv_2112_00073.ThetaNullclines

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2112_00073.CylinderMonotonicity
import Papers.arxiv_2112_00073.ThetaConnectors
import Papers.arxiv_2112_00073.ThetaHeteroclinic

/-!
# Genuine-Carrier Counterexamples for Verified Source Discrepancies

This module provides compiling, genuine-carrier counterexamples under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for all six verified errata in Kiessling, Ling,
and Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **Erratum 1 (`Draft3.tex:647`, label `Eval`)**: `T_ang` is not symmetric on
   `(C_c^\infty((0, π), sin θ dθ))^2 ⊂ (L^2((0, π), sin θ dθ))^2`, because integrating by parts
   against the `sin θ` weight produces a nonvanishing `cos θ` commutator term; by contrast,
   `T_ang` is strictly symmetric in the unweighted `(L^2((0, π), dθ))^2` inner product
   (`tang_symmetric_unweighted`).
2. **Erratum 2 (Lemma 3.7, `Draft3.tex:1599`, label `resultant lem for Th`)**: at the genuine
   Section 3.4 parameter tuple `a = 1/2`, `E = 1`, `κ = 1/2`, `λ = 0` (where `a * E = κ` and
   `λ = 0`), the entire circle `{π / 2} × S¹` lies in `nullclineVertSet`, so `𝒜 ∪ ℬ` is
   infinite and contains a `Finset` of size `≥ 65`.
3. **Erratum 3 (Sections 3.6–3.10, `κ < 0`, `Draft3.tex:1729, 1895, 2007, 2332, 2882, 2898,
2908`)**:
   the threshold `λ_0(E) ≤ -1/2 + κ - a` is violated whenever `a > 0`, `E ∈ [0, 1)`, and `κ < 0`;
   in particular `-1/2 + κ - a < λ_0(E)` (and `-1/2 + κ - a < λ_mid < λ_0(E)` has `w_{-λ_mid} ≥ 1`),
   verified both uniformly and concretely at `a = 1/8, γ = -1/4, κ = -1/2`.
4. **Erratum 4 (Table 1, `Draft3.tex:3102–3103`, label `tab:table1`)**: the entries
   `(N_Ω = 0, N_Θ = -2, κ = ±1/2)` and `(N_Ω = 0, N_Θ = -1, κ = ±3/2)` correspond to `ℓ = 2`
   (`2d_{3/2}`, not `2s_{3/2}`) and violate `k ≤ n - 1`.
5. **Erratum 5 (Angular Prüfer sign for `κ < 0`, `Draft3.tex:2960–2962`)**: keeping the
   `-2 * sgn(N)` prefactor while inverting the tangent ratio for `κ < 0` flips the sign of
   `Θ_{N,κ}` (`angularPruferPrincipal` carries `+2 * sgn(N)` because `i σ₂ (S₁, S₂) = (S₂, -S₁)`),
   violating `2 * arctan(S₂ / S₁)`, the angular Prüfer ODE `(2.25)`, and the `0⁺` saddle limit `π`.
6. **Erratum 6 (Proposition 3.23, `Draft3.tex:2568–2577`, label `in compact prop`)**: the global
   assumption `∀ E ∈ (0, 1), w_E ≤ N` is unconditionally false across all admissible parameters
   (Proposition 3.22), and for `λ < 0`, `N ≥ 0` the claimed `[π/2 - 2π N, π/2]` box fails even for
   single energies `E` with `w_E = N` (the sharp box is `[π/2 - 2π(N + 1), π/2]`).

## Main declarations

* `erratum_tang_not_symmetric_sin_weight`, `tang_symmetric_unweighted`.
* `erratum_lemma_3_7_infinite_nullclines`.
* `erratum_kappa_neg_winding_at_threshold`, `erratum_prop_3_10_counterexample`,
  `erratum_thm_3_12_counterexample`, `erratum_thm_3_28_I2_counterexample`.
* `erratum_table1_two_d_three_halves`.
* `erratum_angular_prufer_sign_neg_kappa`.
* `erratum_prop_3_23_compact_containment`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Sections 2.3, 3.6–3.10, 4.
-/

public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Erratum 1: Weight Measure of `T_ang` (`Draft3.tex:647`, `\label{Eval}`) -/

private lemma tsupport_mul_const_subset_left {f : ℝ → ℝ} (c : ℝ) :
    tsupport (fun θ ↦ f θ * c) ⊆ tsupport f := by
  refine closure_minimal ?_ isClosed_closure
  intro θ hθ
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hθ
  exact subset_closure (Function.mem_support.mpr hθ.1)

private lemma notMem_tsupport_zero_eq {f : ℝ → ℝ} {θ : ℝ} (h : θ ∉ tsupport f) : f θ = 0 := by
  by_contra hne
  exact h (subset_closure (Function.mem_support.mpr hne))

private lemma hasDerivAt_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (θ : ℝ) :
    HasDerivAt f (deriv f θ) θ :=
  (hf.differentiable_one θ).hasDerivAt

private lemma intervalIntegrable_Icc {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma setIntegral_Ioo_zero_pi_eq_interval (f : ℝ → ℝ) :
    ∫ θ in Set.Ioo 0 Real.pi, f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Genuine-carrier counterexample for Erratum 1 (`Draft3.tex:647`, `\label{Eval}`): for ALL
`E κ a m : ℝ`, there exist smooth (`C^∞`), compactly supported functions `S₁, S₂, W₁, W₂` inside
`(0, π)` such that `⟨T_ang S, W⟩_{sin θ dθ} ≠ ⟨S, T_ang W⟩_{sin θ dθ}`. -/
theorem erratum_tang_not_symmetric_sin_weight (E κ a m : ℝ) :
    ∃ S₁ S₂ W₁ W₂ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) S₁ ∧ ContDiff ℝ (⊤ : ℕ∞) S₂ ∧
      ContDiff ℝ (⊤ : ℕ∞) W₁ ∧ ContDiff ℝ (⊤ : ℕ∞) W₂ ∧
      HasCompactSupport S₁ ∧ HasCompactSupport S₂ ∧
      HasCompactSupport W₁ ∧ HasCompactSupport W₂ ∧
      tsupport S₁ ⊆ Set.Ioo 0 Real.pi ∧ tsupport S₂ ⊆ Set.Ioo 0 Real.pi ∧
      tsupport W₁ ⊆ Set.Ioo 0 Real.pi ∧ tsupport W₂ ⊆ Set.Ioo 0 Real.pi ∧
      ∫ θ in Set.Ioo 0 Real.pi,
        ((TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).1 * W₁ θ +
          (TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).2 * W₂ θ) *
          Real.sin θ ≠
      ∫ θ in Set.Ioo 0 Real.pi,
        (S₁ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).1 +
          S₂ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).2) *
          Real.sin θ := by
  let b : ContDiffBump (Real.pi / 4) :=
    ⟨Real.pi / 12, Real.pi / 6, by positivity, by linarith [Real.pi_pos]⟩
  have hb_supp : tsupport (b : ℝ → ℝ) = Set.Icc (Real.pi / 12) (5 * Real.pi / 12) := by
    rw [b.tsupport_eq]
    ext θ
    simp only [Metric.mem_closedBall, Real.dist_eq, abs_le, Set.mem_Icc, b]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hb_sub : tsupport (b : ℝ → ℝ) ⊆ Set.Ioo 0 Real.pi := by
    rw [hb_supp]
    intro θ hθ
    exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hb_smooth : ContDiff ℝ (⊤ : ℕ∞) (b : ℝ → ℝ) := b.contDiff
  have hb_smooth1 : ContDiff ℝ 1 (b : ℝ → ℝ) :=
    hb_smooth.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hb_cont : Continuous (b : ℝ → ℝ) := b.continuous
  have hbd_cont : Continuous (deriv (b : ℝ → ℝ)) := hb_smooth1.continuous_deriv_one
  have hb_zero : (b : ℝ → ℝ) 0 = 0 :=
    notMem_tsupport_zero_eq fun h ↦ by linarith [(hb_sub h).1]
  have hb_pi : (b : ℝ → ℝ) Real.pi = 0 :=
    notMem_tsupport_zero_eq fun h ↦ by linarith [(hb_sub h).2]
  have hd0 : ∀ θ, deriv (0 : ℝ → ℝ) θ = 0 := fun θ ↦ deriv_const θ (0 : ℝ)
  refine ⟨b, 0, 0, b, hb_smooth, contDiff_zero_fun, contDiff_zero_fun, hb_smooth,
    b.hasCompactSupport, HasCompactSupport.zero, HasCompactSupport.zero, b.hasCompactSupport,
    hb_sub, by simp, by simp, hb_sub, ?_⟩
  simp only [Pi.zero_apply, hd0, mul_zero, add_zero, zero_mul, zero_add]
  have hlhs_eq :
      (fun θ ↦ (TAngResidual E κ a m 0 (b θ) 0 (deriv b θ) 0 θ).2 * b θ * Real.sin θ) =
      (fun θ ↦ -(deriv (b : ℝ → ℝ) θ +
        (a * E * Real.sin θ - κ / Real.sin θ) * b θ) * b θ * Real.sin θ) := by
    ext θ
    rw [TAngResidual_def]
    dsimp only
    ring
  have hrhs_eq :
      (fun θ ↦ b θ * (TAngResidual E κ a m 0 0 (b θ) 0 (deriv b θ) θ).1 * Real.sin θ) =
      (fun θ ↦ b θ * (deriv (b : ℝ → ℝ) θ -
        (a * E * Real.sin θ - κ / Real.sin θ) * b θ) * Real.sin θ) := by
    ext θ
    rw [TAngResidual_def]
    dsimp only
    ring
  have hdiff_on : Set.EqOn
      (fun θ ↦ (TAngResidual E κ a m 0 (b θ) 0 (deriv b θ) 0 θ).2 * b θ * Real.sin θ -
        b θ * (TAngResidual E κ a m 0 0 (b θ) 0 (deriv b θ) θ).1 * Real.sin θ)
      (fun θ ↦ -(2 * b θ * deriv (b : ℝ → ℝ) θ) * Real.sin θ)
      (Set.uIcc 0 Real.pi) := by
    intro θ _
    dsimp only
    rw [TAngResidual_def, TAngResidual_def]
    dsimp only
    ring
  have hsin_ne_Icc : ∀ θ ∈ Set.Icc (Real.pi / 12) (5 * Real.pi / 12), Real.sin θ ≠ 0 :=
    fun θ hθ ↦ (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos])
      (by linarith [hθ.2, Real.pi_pos])).ne'
  have hterm_cont : Continuous (fun θ ↦ (a * E * Real.sin θ - κ / Real.sin θ) * b θ * Real.sin θ) :=
    by
      have heq_simp : (fun θ ↦ (a * E * Real.sin θ - κ / Real.sin θ) * b θ * Real.sin θ) =
          fun θ ↦ a * E * Real.sin θ ^ 2 * b θ - κ * b θ := by
        ext θ
        by_cases hθ : θ ∈ Set.Icc (Real.pi / 12) (5 * Real.pi / 12)
        · have hs := hsin_ne_Icc θ hθ
          field_simp [hs]
        · have hb0 : b θ = 0 := notMem_tsupport_zero_eq (by rwa [hb_supp])
          rw [hb0]
          ring
      rw [heq_simp]
      exact (((continuous_const.mul (Real.continuous_sin.pow 2)).mul hb_cont).sub
        (continuous_const.mul hb_cont))
  have hlhs_cont : Continuous (fun θ ↦
      (TAngResidual E κ a m 0 (b θ) 0 (deriv b θ) 0 θ).2 * b θ * Real.sin θ) := by
    rw [hlhs_eq]
    have heq_simp : (fun θ ↦ -(deriv (b : ℝ → ℝ) θ +
        (a * E * Real.sin θ - κ / Real.sin θ) * b θ) * b θ * Real.sin θ) =
        fun θ ↦ -(deriv (b : ℝ → ℝ) θ * b θ * Real.sin θ) -
          (a * E * Real.sin θ - κ / Real.sin θ) * b θ * Real.sin θ * b θ := by
      ext θ; ring
    rw [heq_simp]
    exact (((hbd_cont.mul hb_cont).mul Real.continuous_sin).neg).sub (hterm_cont.mul hb_cont)
  have hrhs_cont : Continuous (fun θ ↦
      b θ * (TAngResidual E κ a m 0 0 (b θ) 0 (deriv b θ) θ).1 * Real.sin θ) := by
    rw [hrhs_eq]
    have heq_simp : (fun θ ↦ b θ * (deriv (b : ℝ → ℝ) θ -
        (a * E * Real.sin θ - κ / Real.sin θ) * b θ) * Real.sin θ) =
        fun θ ↦ b θ * deriv (b : ℝ → ℝ) θ * Real.sin θ -
          (a * E * Real.sin θ - κ / Real.sin θ) * b θ * Real.sin θ * b θ := by
      ext θ; ring
    rw [heq_simp]
    exact ((hb_cont.mul hbd_cont).mul Real.continuous_sin).sub (hterm_cont.mul hb_cont)
  have hlhs_int : IntervalIntegrable
      (fun θ ↦ (TAngResidual E κ a m 0 (b θ) 0 (deriv b θ) 0 θ).2 * b θ * Real.sin θ)
      volume 0 Real.pi :=
    intervalIntegrable_Icc hlhs_cont
  have hrhs_int : IntervalIntegrable
      (fun θ ↦ b θ * (TAngResidual E κ a m 0 0 (b θ) 0 (deriv b θ) θ).1 * Real.sin θ)
      volume 0 Real.pi :=
    intervalIntegrable_Icc hrhs_cont
  have hibp :
      ∫ θ in (0 : ℝ)..Real.pi,
        (-(2 * b θ * deriv (b : ℝ → ℝ) θ) * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi, b θ ^ 2 * Real.cos θ := by
    have h1 := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := Real.pi)
      (u := fun θ ↦ b θ ^ 2) (u' := fun θ ↦ 2 * b θ * deriv (b : ℝ → ℝ) θ)
      (v := Real.sin) (v' := Real.cos)
      (fun θ _ ↦ by
        have hd := (hasDerivAt_of_contDiff_one hb_smooth1 θ).pow 2
        refine hd.congr_deriv ?_
        ring)
      (fun θ _ ↦ Real.hasDerivAt_sin θ)
      (intervalIntegrable_Icc ((continuous_const.mul hb_cont).mul hbd_cont))
      (intervalIntegrable_Icc Real.continuous_cos)
    rw [hb_zero, hb_pi] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at h1
    have hadd :
        ∫ θ in (0 : ℝ)..Real.pi,
          (2 * b θ * deriv (b : ℝ → ℝ) θ * Real.sin θ + b θ ^ 2 * Real.cos θ) =
        (∫ θ in (0 : ℝ)..Real.pi, 2 * b θ * deriv (b : ℝ → ℝ) θ * Real.sin θ) +
          (∫ θ in (0 : ℝ)..Real.pi, b θ ^ 2 * Real.cos θ) :=
      intervalIntegral.integral_add
        (intervalIntegrable_Icc (((continuous_const.mul hb_cont).mul hbd_cont).mul
          Real.continuous_sin))
        (intervalIntegrable_Icc ((hb_cont.pow 2).mul Real.continuous_cos))
    rw [hadd] at h1
    have hneg :
        ∫ θ in (0 : ℝ)..Real.pi, (-(2 * b θ * deriv (b : ℝ → ℝ) θ) * Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, 2 * b θ * deriv (b : ℝ → ℝ) θ * Real.sin θ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hneg]
    linarith
  have hpos_mid : 0 < ∫ θ in (Real.pi / 12)..(5 * Real.pi / 12), b θ ^ 2 * Real.cos θ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_Icc ((hb_cont.pow 2).mul Real.continuous_cos))
      (fun θ hθ ↦ ?_) (by linarith [Real.pi_pos])
    have hmem_ball : θ ∈ Metric.ball (Real.pi / 4) (Real.pi / 6) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hb_pos : 0 < b θ := b.pos_of_mem_ball hmem_ball
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    exact mul_pos (sq_pos_of_pos hb_pos) hcos_pos
  have hzero_left : ∫ θ in (0 : ℝ)..(Real.pi / 12), b θ ^ 2 * Real.cos θ = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards with θ hθ
    rw [Set.uIoc_of_le (by positivity)] at hθ
    have hnot : θ ∉ Function.support (b : ℝ → ℝ) := by
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt, not_and_or]
      left
      dsimp [b]
      linarith [hθ.2]
    rw [Function.notMem_support.mp hnot]
    ring
  have hzero_right : ∫ θ in (5 * Real.pi / 12)..Real.pi, b θ ^ 2 * Real.cos θ = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards with θ hθ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    have hnot : θ ∉ Function.support (b : ℝ → ℝ) := by
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt, not_and_or]
      right
      dsimp [b]
      linarith [hθ.1]
    rw [Function.notMem_support.mp hnot]
    ring
  have hpos_full : 0 < ∫ θ in (0 : ℝ)..Real.pi, b θ ^ 2 * Real.cos θ := by
    have hf_int : ∀ a₁ b₁ : ℝ,
        IntervalIntegrable (fun θ ↦ b θ ^ 2 * Real.cos θ) volume a₁ b₁ := fun a₁ b₁ ↦
      intervalIntegrable_Icc ((hb_cont.pow 2).mul Real.continuous_cos)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int 0 (Real.pi / 12)) (hf_int (Real.pi / 12) (5 * Real.pi / 12))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int 0 (5 * Real.pi / 12)) (hf_int (5 * Real.pi / 12) Real.pi)
    linarith
  rw [setIntegral_Ioo_zero_pi_eq_interval, setIntegral_Ioo_zero_pi_eq_interval]
  intro heq
  have hsub := intervalIntegral.integral_sub hlhs_int hrhs_int
  have hcongr := intervalIntegral.integral_congr (μ := volume) hdiff_on
  have hcontra : (0 : ℝ) < 0 := calc
    (0 : ℝ) < ∫ θ in (0 : ℝ)..Real.pi, b θ ^ 2 * Real.cos θ := hpos_full
    _ = ∫ θ in (0 : ℝ)..Real.pi, (-(2 * b θ * deriv (b : ℝ → ℝ) θ) * Real.sin θ) := hibp.symm
    _ = ∫ θ in (0 : ℝ)..Real.pi,
          ((TAngResidual E κ a m 0 (b θ) 0 (deriv b θ) 0 θ).2 * b θ * Real.sin θ -
            b θ * (TAngResidual E κ a m 0 0 (b θ) 0 (deriv b θ) θ).1 * Real.sin θ) :=
        hcongr.symm
    _ = 0 := by rw [hsub, heq, sub_self]
  exact lt_irrefl 0 hcontra

/-- Exact symmetry of `T_ang` in the unweighted `(L^2((0, π), dθ))^2` inner product for all `C^1`
spinors compactly supported inside `(0, π)`. -/
theorem tang_symmetric_unweighted (E κ a m : ℝ) {S₁ S₂ W₁ W₂ : ℝ → ℝ}
    (hS₁ : ContDiff ℝ 1 S₁) (hS₂ : ContDiff ℝ 1 S₂)
    (hW₁ : ContDiff ℝ 1 W₁) (hW₂ : ContDiff ℝ 1 W₂)
    (hsupp_S₁ : tsupport S₁ ⊆ Set.Ioo 0 Real.pi)
    (hsupp_S₂ : tsupport S₂ ⊆ Set.Ioo 0 Real.pi)
    (hsupp_W₁ : tsupport W₁ ⊆ Set.Ioo 0 Real.pi)
    (hsupp_W₂ : tsupport W₂ ⊆ Set.Ioo 0 Real.pi) :
    ∫ θ in Set.Ioo 0 Real.pi,
      ((TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).1 * W₁ θ +
        (TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).2 * W₂ θ) =
    ∫ θ in Set.Ioo 0 Real.pi,
      (S₁ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).1 +
        S₂ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).2) := by
  have hcont_S₁ : Continuous S₁ := hS₁.continuous
  have hcont_S₂ : Continuous S₂ := hS₂.continuous
  have hcont_W₁ : Continuous W₁ := hW₁.continuous
  have hcont_W₂ : Continuous W₂ := hW₂.continuous
  have hcont_dS₁ : Continuous (deriv S₁) := hS₁.continuous_deriv_one
  have hcont_dS₂ : Continuous (deriv S₂) := hS₂.continuous_deriv_one
  have hcont_dW₁ : Continuous (deriv W₁) := hW₁.continuous_deriv_one
  have hcont_dW₂ : Continuous (deriv W₂) := hW₂.continuous_deriv_one
  have hS₁_0 : S₁ 0 = 0 := notMem_tsupport_zero_eq fun h ↦ by linarith [(hsupp_S₁ h).1]
  have hS₁_pi : S₁ Real.pi = 0 := notMem_tsupport_zero_eq fun h ↦ by linarith [(hsupp_S₁ h).2]
  have hS₂_0 : S₂ 0 = 0 := notMem_tsupport_zero_eq fun h ↦ by linarith [(hsupp_S₂ h).1]
  have hS₂_pi : S₂ Real.pi = 0 := notMem_tsupport_zero_eq fun h ↦ by linarith [(hsupp_S₂ h).2]
  have hW₁_0 : W₁ 0 = 0 := notMem_tsupport_zero_eq fun h ↦ by linarith [(hsupp_W₁ h).1]
  have hW₁_pi : W₁ Real.pi = 0 := notMem_tsupport_zero_eq fun h ↦ by linarith [(hsupp_W₁ h).2]
  have hW₂_0 : W₂ 0 = 0 := notMem_tsupport_zero_eq fun h ↦ by linarith [(hsupp_W₂ h).1]
  have hW₂_pi : W₂ Real.pi = 0 := notMem_tsupport_zero_eq fun h ↦ by linarith [(hsupp_W₂ h).2]
  have hid : ∀ θ : ℝ,
      ((TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).1 * W₁ θ +
        (TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).2 * W₂ θ) -
      (S₁ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).1 +
        S₂ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).2) =
      (deriv S₂ θ * W₁ θ + S₂ θ * deriv W₁ θ) - (deriv S₁ θ * W₂ θ + S₁ θ * deriv W₂ θ) := by
    intro θ
    rw [TAngResidual_def, TAngResidual_def]
    dsimp only
    ring
  have hibp21 :
      ∫ θ in (0 : ℝ)..Real.pi, (deriv S₂ θ * W₁ θ + S₂ θ * deriv W₁ θ) = 0 := by
    have h1 := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := Real.pi)
      (u := S₂) (u' := deriv S₂) (v := W₁) (v' := deriv W₁)
      (fun θ _ ↦ hasDerivAt_of_contDiff_one hS₂ θ)
      (fun θ _ ↦ hasDerivAt_of_contDiff_one hW₁ θ)
      (intervalIntegrable_Icc hcont_dS₂) (intervalIntegrable_Icc hcont_dW₁)
    rw [hS₂_0, hS₂_pi, hW₁_0, hW₁_pi] at h1
    simpa using h1
  have hibp12 :
      ∫ θ in (0 : ℝ)..Real.pi, (deriv S₁ θ * W₂ θ + S₁ θ * deriv W₂ θ) = 0 := by
    have h1 := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := Real.pi)
      (u := S₁) (u' := deriv S₁) (v := W₂) (v' := deriv W₂)
      (fun θ _ ↦ hasDerivAt_of_contDiff_one hS₁ θ)
      (fun θ _ ↦ hasDerivAt_of_contDiff_one hW₂ θ)
      (intervalIntegrable_Icc hcont_dS₁) (intervalIntegrable_Icc hcont_dW₂)
    rw [hS₁_0, hS₁_pi, hW₂_0, hW₂_pi] at h1
    simpa using h1
  have hcsc_cont : ∀ {f g : ℝ → ℝ}, tsupport f ⊆ Set.Ioo 0 Real.pi → Continuous f → Continuous g →
      Continuous (fun θ ↦ (a * E * Real.sin θ - κ / Real.sin θ) * f θ * g θ) := by
    intro f g hsupp hf hg
    have hsin_ne : ∀ θ ∈ tsupport f, Real.sin θ ≠ 0 := fun θ hθ ↦
      (Real.sin_pos_of_pos_of_lt_pi (hsupp hθ).1 (hsupp hθ).2).ne'
    have hdist : ∃ δ > 0, Set.Icc δ (Real.pi - δ) ⊇ tsupport f := by
      have hcmp : IsCompact (tsupport f) := by
        have hsub : tsupport f ⊆ Set.Icc (0 : ℝ) Real.pi :=
          hsupp.trans Set.Ioo_subset_Icc_self
        exact isCompact_Icc.of_isClosed_subset isClosed_closure hsub
      by_cases hne : (tsupport f).Nonempty
      · obtain ⟨θ₀, hθ₀, hmin⟩ := hcmp.exists_isMinOn hne continuous_id.continuousOn
        obtain ⟨θ₁, hθ₁, hmax⟩ := hcmp.exists_isMaxOn hne continuous_id.continuousOn
        have hδ : 0 < min θ₀ (Real.pi - θ₁) :=
          lt_min (hsupp hθ₀).1 (sub_pos.mpr (hsupp hθ₁).2)
        refine ⟨min θ₀ (Real.pi - θ₁), hδ, fun θ hθ ↦ ⟨?_, ?_⟩⟩
        · exact (min_le_left _ _).trans (show θ₀ ≤ θ from hmin hθ)
        · exact (show θ ≤ θ₁ from hmax hθ).trans (by linarith [min_le_right θ₀ (Real.pi - θ₁)])
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, by simp [hne]⟩
    obtain ⟨δ, hδ, hsub_Icc⟩ := hdist
    let invSin : ℝ → ℝ := fun θ ↦
      if θ < δ / 2 then 1 else if Real.pi - δ / 2 < θ then 1 else (Real.sin θ)⁻¹
    have hinv_cont_on : ∀ θ : ℝ, ContinuousAt (fun x ↦ κ / Real.sin x * f x * g x) θ := by
      intro θ
      by_cases hθ : θ ∈ tsupport f
      · have hs : Real.sin θ ≠ 0 := hsin_ne θ hθ
        have h1 : ContinuousAt (fun x ↦ κ / Real.sin x) θ :=
          continuousAt_const.div Real.continuous_sin.continuousAt hs
        exact (h1.mul hf.continuousAt).mul hg.continuousAt
      · have hnot : ∀ᶠ x in 𝓝 θ, x ∉ tsupport f := isClosed_closure.isOpen_compl.mem_nhds hθ
        have hev : (fun x ↦ κ / Real.sin x * f x * g x) =ᶠ[𝓝 θ] 0 := by
          filter_upwards [hnot] with x hx
          simp [notMem_tsupport_zero_eq hx]
        rw [continuousAt_congr hev]
        exact continuousAt_const
    have heq_f : (fun θ ↦ (a * E * Real.sin θ - κ / Real.sin θ) * f θ * g θ) =
        fun θ ↦ a * E * Real.sin θ * f θ * g θ - κ / Real.sin θ * f θ * g θ := by
      ext θ; ring
    rw [heq_f]
    exact (((((continuous_const.mul Real.continuous_sin).mul hf).mul hg)).sub
      (continuous_iff_continuousAt.mpr hinv_cont_on))
  have hlhs_cont : Continuous (fun θ ↦
      (TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).1 * W₁ θ +
        (TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).2 * W₂ θ) := by
    have heq : (fun θ ↦
        (TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).1 * W₁ θ +
          (TAngResidual E κ a m 0 (S₁ θ) (S₂ θ) (deriv S₁ θ) (deriv S₂ θ) θ).2 * W₂ θ) =
        fun θ ↦ m * a * Real.cos θ * (S₁ θ * W₁ θ - S₂ θ * W₂ θ) +
          (deriv S₂ θ * W₁ θ - deriv S₁ θ * W₂ θ) -
          (a * E * Real.sin θ - κ / Real.sin θ) * S₂ θ * W₁ θ -
          (a * E * Real.sin θ - κ / Real.sin θ) * S₁ θ * W₂ θ := by
      ext θ; rw [TAngResidual_def]; dsimp only; ring
    rw [heq]
    exact (((((continuous_const.mul Real.continuous_cos).mul
      ((hcont_S₁.mul hcont_W₁).sub (hcont_S₂.mul hcont_W₂))).add
      ((hcont_dS₂.mul hcont_W₁).sub (hcont_dS₁.mul hcont_W₂))).sub
      (hcsc_cont hsupp_S₂ hcont_S₂ hcont_W₁)).sub
      (hcsc_cont hsupp_S₁ hcont_S₁ hcont_W₂))
  have hrhs_cont : Continuous (fun θ ↦
      S₁ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).1 +
        S₂ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).2) := by
    have heq : (fun θ ↦
        S₁ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).1 +
          S₂ θ * (TAngResidual E κ a m 0 (W₁ θ) (W₂ θ) (deriv W₁ θ) (deriv W₂ θ) θ).2) =
        fun θ ↦ m * a * Real.cos θ * (S₁ θ * W₁ θ - S₂ θ * W₂ θ) +
          (S₁ θ * deriv W₂ θ - S₂ θ * deriv W₁ θ) -
          (a * E * Real.sin θ - κ / Real.sin θ) * W₂ θ * S₁ θ -
          (a * E * Real.sin θ - κ / Real.sin θ) * W₁ θ * S₂ θ := by
      ext θ; rw [TAngResidual_def]; dsimp only; ring
    rw [heq]
    exact (((((continuous_const.mul Real.continuous_cos).mul
      ((hcont_S₁.mul hcont_W₁).sub (hcont_S₂.mul hcont_W₂))).add
      ((hcont_S₁.mul hcont_dW₂).sub (hcont_S₂.mul hcont_dW₁))).sub
      (hcsc_cont hsupp_W₂ hcont_W₂ hcont_S₁)).sub
      (hcsc_cont hsupp_W₁ hcont_W₁ hcont_S₂))
  rw [setIntegral_Ioo_zero_pi_eq_interval, setIntegral_Ioo_zero_pi_eq_interval]
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub
    (intervalIntegrable_Icc hlhs_cont) (intervalIntegrable_Icc hrhs_cont)]
  have hsub :
      ∫ θ in (0 : ℝ)..Real.pi,
        ((deriv S₂ θ * W₁ θ + S₂ θ * deriv W₁ θ) -
          (deriv S₁ θ * W₂ θ + S₁ θ * deriv W₂ θ)) = 0 := by
    have hsp := intervalIntegral.integral_sub
      (f := fun θ ↦ deriv S₂ θ * W₁ θ + S₂ θ * deriv W₁ θ)
      (g := fun θ ↦ deriv S₁ θ * W₂ θ + S₁ θ * deriv W₂ θ)
      (intervalIntegrable_Icc (a := 0) (b := Real.pi)
        ((hcont_dS₂.mul hcont_W₁).add (hcont_S₂.mul hcont_dW₁)))
      (intervalIntegrable_Icc (a := 0) (b := Real.pi)
        ((hcont_dS₁.mul hcont_W₂).add (hcont_S₁.mul hcont_dW₂)))
    rw [hsp, hibp21, hibp12, sub_self]
  calc
    ∫ θ in (0 : ℝ)..Real.pi, _ =
        ∫ θ in (0 : ℝ)..Real.pi,
          ((deriv S₂ θ * W₁ θ + S₂ θ * deriv W₁ θ) -
            (deriv S₁ θ * W₂ θ + S₁ θ * deriv W₂ θ)) :=
      intervalIntegral.integral_congr fun θ _ ↦ hid θ
    _ = 0 := hsub

/-! ### 2. Erratum 2: Infinite Nullclines in Lemma 3.7 (`Draft3.tex:1599`) -/

/-- Genuine-carrier counterexample for Erratum 2 (Lemma 3.7, `Draft3.tex:1599`,
`\label{resultant lem for Th}`): at the Section 3.4 parameters `a = 1 / 2`, `E = 1`, `κ = 1 / 2`,
`λ = 0`, the vertical-tangent nullcline `ℬ` contains the entire circle `{π / 2} × S¹`, so
`𝒜 ∪ ℬ` is infinite (hence contains a finite subset of cardinality `≥ 65` and is not finite of
cardinality `≤ 64`; checking both `Set.Infinite` and `∃ F : Finset _, 65 ≤ F.card` guards against
the `Set.ncard S = 0` totalization for infinite sets). -/
theorem erratum_lemma_3_7_infinite_nullclines :
    let a : ℝ := 1 / 2
    let E : ℝ := 1
    let κ : ℝ := 1 / 2
    let lam : ℝ := 0
    let S : Set (ℝ × Real.Angle) :=
      nullclineHorizSet (thetaFlow a E κ) (-lam) ∪ nullclineVertSet (thetaFlow a E κ) (-lam)
    0 < a ∧ E ∈ Set.Icc (0 : ℝ) 1 ∧ IsHalfInt κ ∧
    (∀ Θ : Real.Angle, (Real.pi / 2, Θ) ∈ nullclineVertSet (thetaFlow a E κ) (-lam)) ∧
    S.Infinite ∧
    (∃ F : Finset (ℝ × Real.Angle), 65 ≤ F.card ∧ (F : Set (ℝ × Real.Angle)) ⊆ S) ∧
    ¬ (S.Finite ∧ S.ncard ≤ 64) := by
  intro a E κ lam S
  classical
  have hreg := thetaFlow_isCylinderReg a E κ
  have hmem : ∀ Θ : Real.Angle,
      (Real.pi / 2, Θ) ∈ nullclineVertSet (thetaFlow a E κ) (-lam) := by
    intro Θ
    rw [mem_nullclineVertSet_iff_of_coe hreg (by simp : -lam ∈ (thetaFlow a E κ).I)
      (Real.Angle.coe_toReal Θ)]
    refine ⟨?_, ?_, ?_⟩
    · rw [thetaFlow_xMinus, thetaFlow_xPlus]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · rw [thetaFlow_g, neg_neg, thetaFieldRHS_def]
      simp only [a, E, κ, lam, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    · rw [deriv_thetaFlow_g_theta, thetaFieldRHS_derivTheta_def]
      simp only [a, E, κ, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
  have hinj : Function.Injective (fun n : ℕ ↦
      (Real.pi / 2, (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : Real.Angle))) := by
    intro m n hmn
    have hang : (((1 : ℝ) / ((m : ℝ) + 1) : ℝ) : Real.Angle) =
        (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : Real.Angle) :=
      congrArg Prod.snd hmn
    have hm_in : (1 : ℝ) / ((m : ℝ) + 1) ∈ Set.Ioc (-Real.pi) Real.pi := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hm_pos.le
      exact ⟨by linarith [Real.pi_pos, div_pos one_pos hm_pos],
        hm_le.trans (by linarith [Real.two_le_pi])⟩
    have hn_in : (1 : ℝ) / ((n : ℝ) + 1) ∈ Set.Ioc (-Real.pi) Real.pi := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
      exact ⟨by linarith [Real.pi_pos, div_pos one_pos hn_pos],
        hn_le.trans (by linarith [Real.two_le_pi])⟩
    have heq := congrArg Real.Angle.toReal hang
    rw [Real.Angle.toReal_coe_eq_self_iff.mpr hm_in,
      Real.Angle.toReal_coe_eq_self_iff.mpr hn_in] at heq
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div, one_div, inv_inj] at heq
    exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  have hinf : S.Infinite := by
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro p ⟨n, rfl⟩
    exact Or.inr (hmem _)
  let F : Finset (ℝ × Real.Angle) := (Finset.range 65).image fun n : ℕ ↦
    (Real.pi / 2, (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : Real.Angle))
  have hF_card : 65 ≤ F.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hF_sub : (F : Set (ℝ × Real.Angle)) ⊆ S := by
    intro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨n, _, rfl⟩
    exact Or.inr (hmem _)
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, hmem, hinf,
    ⟨F, hF_card, hF_sub⟩, fun ⟨hfin, _⟩ ↦ hinf hfin⟩

/-! ### 3. Erratum 3: Threshold `λ > -1/2 + κ - a` for `κ < 0` (`Draft3.tex:1729, 1895, 2882`) -/

private lemma neg_of_tendsto_zero_of_deriv_neg_atBot_err {d d' : ℝ → ℝ} {T : ℝ}
    (hd_cont : Continuous d) (hd_deriv : ∀ τ : ℝ, HasDerivAt d (d' τ) τ)
    (hd_bot : Tendsto d atBot (𝓝 0)) (hcross : ∀ τ ≤ T, 0 ≤ d τ → d' τ < 0) :
    ∀ τ ≤ T, d τ < 0 := by
  have hnonpos : ∀ τ ≤ T, d τ ≤ 0 := by
    intro τ₀ hτ₀
    by_contra hnot
    have hpos₀ : 0 < d τ₀ := not_le.mp hnot
    let S : Set ℝ := { t : ℝ | t ≤ τ₀ ∧ d t ≤ d τ₀ / 2 }
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hgt : ∀ t ≤ τ₀, d τ₀ / 2 < d t := by
        intro t ht
        by_contra hle_t
        have hmem : t ∈ S := ⟨ht, not_lt.mp hle_t⟩
        rw [hempty] at hmem
        exact hmem
      have hlim_ge : d τ₀ / 2 ≤ 0 :=
        ge_of_tendsto hd_bot ((eventually_le_atBot τ₀).mono fun t ht ↦ (hgt t ht).le)
      linarith
    have hS_closed : IsClosed S := isClosed_Iic.inter (isClosed_le hd_cont continuous_const)
    have hS_bdd : BddAbove S := ⟨τ₀, fun _ h ↦ h.1⟩
    set t₀ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_lt : t₀ < τ₀ := lt_of_le_of_ne ht₀_mem.1 fun heq ↦ by
      have h2 := ht₀_mem.2; rw [heq] at h2; linarith
    have hgt_ioc : ∀ t ∈ Set.Ioc t₀ τ₀, d τ₀ / 2 < d t := by
      intro t ht
      by_contra hle_t
      have hmem : t ∈ S := ⟨ht.2, not_lt.mp hle_t⟩
      have hsup := le_csSup hS_bdd hmem
      linarith [ht.1]
    have hdt₀_eq : d t₀ = d τ₀ / 2 := by
      have hge : d τ₀ / 2 ≤ d t₀ := by
        have htend : Tendsto d (𝓝[>] t₀) (𝓝 (d t₀)) := hd_cont.continuousAt.continuousWithinAt
        have hev : ∀ᶠ t in 𝓝[>] t₀, d τ₀ / 2 ≤ d t := by
          filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with t ht
          exact (hgt_ioc t ⟨ht.1, ht.2.le⟩).le
        exact ge_of_tendsto htend hev
      exact le_antisymm ht₀_mem.2 hge
    have hd'_neg : d' t₀ < 0 := hcross t₀ (ht₀_lt.le.trans hτ₀) (by linarith)
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hd_deriv t₀)
    have hev := (hslope.mono_left (nhdsWithin_mono t₀ fun _ h ↦
      (Set.mem_Ioi.mp h).ne')).eventually
      (Iio_mem_nhds (by linarith : d' t₀ < d' t₀ / 2))
    obtain ⟨t, hsl, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsGT ht₀_lt)).exists
    rw [slope_def_field, hdt₀_eq] at hsl
    have hlt_t : d t < d τ₀ / 2 := by
      have := mul_neg_of_neg_of_pos (hsl.trans (by linarith)) (sub_pos.mpr ht_ioo.1)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_ioo.1.ne')] at this
      linarith
    linarith [hgt_ioc t ⟨ht_ioo.1, ht_ioo.2.le⟩]
  intro τ₀ hτ₀
  refine lt_of_le_of_ne (hnonpos τ₀ hτ₀) fun heq₀ ↦ ?_
  have hd'_neg : d' τ₀ < 0 := hcross τ₀ hτ₀ (by linarith)
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hd_deriv τ₀)
  have hev := (hslope.mono_left (nhdsWithin_mono τ₀ fun _ h ↦
    (Set.mem_Iio.mp h).ne)).eventually
    (Iio_mem_nhds (by linarith : d' τ₀ < d' τ₀ / 2))
  obtain ⟨t, hsl, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsLT (by linarith : τ₀ - 1 < τ₀))).exists
  rw [slope_def_field, heq₀, sub_zero] at hsl
  have hpos_t : 0 < d t := by
    have := mul_pos_of_neg_of_neg (hsl.trans (by linarith)) (sub_neg.mpr ht_ioo.2)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_ioo.2.ne)] at this
  linarith [hnonpos t (ht_ioo.2.le.trans hτ₀)]

private lemma neg_of_tendsto_zero_of_deriv_pos_atTop_err {d d' : ℝ → ℝ} {T : ℝ}
    (hd_cont : Continuous d) (hd_deriv : ∀ τ : ℝ, HasDerivAt d (d' τ) τ)
    (hd_top : Tendsto d atTop (𝓝 0)) (hcross : ∀ τ ≥ T, 0 ≤ d τ → 0 < d' τ) :
    ∀ τ ≥ T, d τ < 0 := by
  have h := neg_of_tendsto_zero_of_deriv_neg_atBot_err (d := fun s ↦ d (-s))
    (d' := fun s ↦ -d' (-s)) (T := -T) (hd_cont.comp continuous_neg)
    (fun s ↦ ((hd_deriv (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
    (hd_top.comp tendsto_neg_atBot_atTop)
    (fun s hs hle ↦ by linarith [hcross (-s) (by linarith) hle])
  intro τ hτ
  simpa using h (-τ) (by linarith)

private lemma mvt_sub_le_zero_of_deriv_neg {g : ℝ → ℝ} (hg : ∀ y, DifferentiableAt ℝ g y)
    {y₁ y₂ : ℝ} (hle : y₁ ≤ y₂) (hd : ∀ ξ ∈ Set.Icc y₁ y₂, deriv g ξ ≤ 0) :
    g y₂ - g y₁ ≤ 0 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt
      (continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt).continuousOn
      (fun y _ ↦ (hg y).differentiableWithinAt)
    have hdξ := hd ξ (Set.Ioo_subset_Icc_self hξ)
    have hsub := mul_nonpos_of_nonpos_of_nonneg hdξ (sub_pos.mpr hlt).le
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hsub
    exact hsub

private lemma mvt_sub_le_zero_of_deriv_pos {g : ℝ → ℝ} (hg : ∀ y, DifferentiableAt ℝ g y)
    {y₁ y₂ : ℝ} (hle : y₁ ≤ y₂) (hd : ∀ ξ ∈ Set.Icc y₁ y₂, 0 ≤ deriv g ξ) :
    g y₁ - g y₂ ≤ 0 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt
      (continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt).continuousOn
      (fun y _ ↦ (hg y).differentiableWithinAt)
    have hdξ := hd ξ (Set.Ioo_subset_Icc_self hξ)
    have hsub := mul_nonneg hdξ (sub_pos.mpr hlt).le
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hsub
    linarith

private lemma theta_unstable_lt_neg_theta_add_pi {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Ico (0 : ℝ) 1) (hκ : κ < 0) :
    let lam₀ : ℝ := -1 / 2 + κ - a
    (∀ τ : ℝ,
      unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam₀) τ <
        -thetaOfTau τ + Real.pi) ∧
    Filter.limUnder atTop
      (unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam₀)) < 0 ∧
    1 ≤ windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam₀) := by
  intro lam₀
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ.ne
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ.ne
  have hμ : -lam₀ ∈ (thetaFlow a E κ).I := by simp
  set ΘM := unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam₀)
  set ΘP := stableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSPlus κ) (-lam₀)
  let L : ℝ → ℝ := fun τ ↦ -thetaOfTau τ + Real.pi
  have hL_deriv : ∀ τ : ℝ, HasDerivAt L (-Real.sin (thetaOfTau τ)) τ := fun τ ↦ by
    simpa [L] using (hasDerivAt_thetaOfTau τ).neg.add_const Real.pi
  have hL_cont : Continuous L :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hL_deriv τ).continuousAt
  have hΘ_deriv : ∀ τ : ℝ, HasDerivAt ΘM ((thetaFlow a E κ).g (-lam₀) (thetaOfTau τ) (ΘM τ)) τ :=
    unstableSaddleOrbit_hasDerivAt hreg hx heq hμ
  have hΘ_cont : Continuous ΘM :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hΘ_deriv τ).continuousAt
  have hΘP_deriv : ∀ τ : ℝ, HasDerivAt ΘP ((thetaFlow a E κ).g (-lam₀) (thetaOfTau τ) (ΘP τ)) τ :=
    stableSaddleOrbit_hasDerivAt hreg hx heq hμ
  have hΘP_cont : Continuous ΘP :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hΘP_deriv τ).continuousAt
  have hline_gap : ∀ θ ∈ Set.Ioo 0 Real.pi,
      thetaFieldRHS a E κ lam₀ θ (Real.pi - θ) - (-Real.sin θ) =
        -2 * a * (1 - E) * Real.sin θ ^ 3 := by
    intro θ _
    have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    rw [thetaFieldRHS_def, Real.sin_pi_sub, Real.cos_pi_sub]
    dsimp only [lam₀]
    linear_combination 2 * a * Real.sin θ * hcs
  let c : ℝ := a * (1 - E) / (3 - 2 * κ)
  have hc_pos : 0 < c := by
    have hden : 0 < 3 - 2 * κ := by linarith
    have hnum : 0 < a * (1 - E) := mul_pos ha (sub_pos.mpr hE.2)
    exact div_pos hnum hden
  have hc_eq : (3 - 2 * κ) * c = a * (1 - E) := by
    dsimp [c]
    have hden : 3 - 2 * κ ≠ 0 := by linarith
    field_simp [hden]
  let R : ℝ → ℝ := fun τ ↦ -thetaOfTau τ + Real.pi - c * Real.sin (thetaOfTau τ) ^ 3
  have hR_deriv : ∀ τ : ℝ, HasDerivAt R
      (-Real.sin (thetaOfTau τ) -
        3 * c * Real.cos (thetaOfTau τ) * Real.sin (thetaOfTau τ) ^ 3) τ := by
    intro τ
    have hsin : HasDerivAt (fun t ↦ Real.sin (thetaOfTau t))
        (Real.cos (thetaOfTau τ) * Real.sin (thetaOfTau τ)) τ :=
      (Real.hasDerivAt_sin (thetaOfTau τ)).comp τ (hasDerivAt_thetaOfTau τ)
    have hpow : HasDerivAt (fun t ↦ c * Real.sin (thetaOfTau t) ^ 3)
        (c * (3 * Real.sin (thetaOfTau τ) ^ 2 *
          (Real.cos (thetaOfTau τ) * Real.sin (thetaOfTau τ)))) τ :=
      (hsin.pow 3).const_mul c
    refine ((hL_deriv τ).sub hpow).congr_deriv ?_
    ring
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hR_deriv τ).continuousAt
  have hR_gap_near : ∃ δ₀ > 0, ∀ θ ∈ Set.Ioo 0 δ₀,
      thetaFieldRHS a E κ lam₀ θ (Real.pi - θ - c * Real.sin θ ^ 3) <
        -Real.sin θ - 3 * c * Real.cos θ * Real.sin θ ^ 3 := by
    have hlim_zero : Tendsto (fun θ : ℝ ↦
        (2 * a * c + 2 * a * E * c * Real.sin θ) * Real.sin θ) (𝓝 0) (𝓝 0) := by
      have hc0 : Continuous (fun θ : ℝ ↦ (2 * a * c + 2 * a * E * c * Real.sin θ) * Real.sin θ) :=
        by fun_prop
      simpa using hc0.continuousAt (x := 0) |>.tendsto
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp
      (hlim_zero.eventually (Iio_mem_nhds (mul_pos ha (sub_pos.mpr hE.2) : 0 < a * (1 - E))))
    refine ⟨min δ₀ Real.pi, lt_min hδ₀ Real.pi_pos, fun θ hθ ↦ ?_⟩
    have hθ_pi : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pi.1 hθ_pi.2
    have hsmall : (2 * a * c + 2 * a * E * c * Real.sin θ) * Real.sin θ < a * (1 - E) := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
      exact hθ.2.trans_le (min_le_left _ _)
    set u : ℝ := c * Real.sin θ ^ 3
    have hu_nonneg : 0 ≤ u := mul_nonneg hc_pos.le (pow_nonneg hsin_pos.le 3)
    have hsin_sub : |Real.sin (θ + u) - Real.sin θ| ≤ u := by
      simpa [add_sub_cancel_left, abs_of_nonneg hu_nonneg] using Real.abs_sin_sub_sin_le (θ + u) θ
    have hcos_sub : |Real.cos (θ + u) - Real.cos θ| ≤ u := by
      simpa [add_sub_cancel_left, abs_of_nonneg hu_nonneg] using Real.abs_cos_sub_cos_le (θ + u) θ
    have hdiff_id : thetaFieldRHS a E κ lam₀ θ (Real.pi - θ - u) -
        (-Real.sin θ - 3 * c * Real.cos θ * Real.sin θ ^ 3) =
        (-2 * a * (1 - E) * Real.sin θ ^ 3 + 3 * c * Real.cos θ * Real.sin θ ^ 3) +
          2 * a * Real.sin θ * Real.cos θ * (Real.cos (θ + u) - Real.cos θ) +
          (2 * a * E * Real.sin θ ^ 2 - 2 * κ) * (Real.sin (θ + u) - Real.sin θ) := by
      have harg : Real.pi - θ - u = Real.pi - (θ + u) := by ring
      have hsin_diff :
          thetaFieldRHS a E κ lam₀ θ (Real.pi - (θ + u)) -
            thetaFieldRHS a E κ lam₀ θ (Real.pi - θ) =
          2 * a * Real.sin θ * Real.cos θ * (Real.cos (θ + u) - Real.cos θ) +
            (2 * a * E * Real.sin θ ^ 2 - 2 * κ) * (Real.sin (θ + u) - Real.sin θ) := by
        rw [thetaFieldRHS_def, thetaFieldRHS_def, Real.sin_pi_sub, Real.cos_pi_sub,
          Real.sin_pi_sub, Real.cos_pi_sub]
        ring
      have hlg := hline_gap θ hθ_pi
      rw [harg]
      linarith
    have h1 : 3 * c * Real.cos θ * Real.sin θ ^ 3 ≤ 3 * c * Real.sin θ ^ 3 := by
      have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      nlinarith [pow_pos hsin_pos 3]
    have h2 : 2 * a * Real.sin θ * Real.cos θ * (Real.cos (θ + u) - Real.cos θ) ≤
        2 * a * Real.sin θ * u := by
      have hle1 : 2 * a * Real.sin θ * Real.cos θ * (Real.cos (θ + u) - Real.cos θ) ≤
          |2 * a * Real.sin θ * Real.cos θ * (Real.cos (θ + u) - Real.cos θ)| := le_abs_self _
      have hle2 : |2 * a * Real.sin θ * Real.cos θ * (Real.cos (θ + u) - Real.cos θ)| ≤
          2 * a * Real.sin θ * 1 * u := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * a),
          abs_of_pos hsin_pos]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by positivity))
          hcos_sub (abs_nonneg _) (by positivity)
      linarith
    have h3 : (2 * a * E * Real.sin θ ^ 2 - 2 * κ) * (Real.sin (θ + u) - Real.sin θ) ≤
        (2 * a * E * Real.sin θ ^ 2 - 2 * κ) * u := by
      have hcoeff_pos : 0 ≤ 2 * a * E * Real.sin θ ^ 2 - 2 * κ := by
        have : 0 ≤ 2 * a * E * Real.sin θ ^ 2 :=
          mul_nonneg (mul_nonneg (by positivity) hE.1) (sq_nonneg _)
        linarith
      exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hsin_sub) hcoeff_pos
    have hu_eq : u = c * Real.sin θ ^ 3 := rfl
    have hcomb : thetaFieldRHS a E κ lam₀ θ (Real.pi - θ - u) -
        (-Real.sin θ - 3 * c * Real.cos θ * Real.sin θ ^ 3) ≤
        (-a * (1 - E) + (2 * a * c + 2 * a * E * c * Real.sin θ) * Real.sin θ) *
          Real.sin θ ^ 3 := by
      nlinarith [hc_eq, hdiff_id, h1, h2, h3, hu_eq]
    have hneg_coeff : -a * (1 - E) + (2 * a * c + 2 * a * E * c * Real.sin θ) * Real.sin θ < 0 := by
      linarith
    have hneg_rhs : (-a * (1 - E) + (2 * a * E * c * Real.sin θ + 2 * a * c) * Real.sin θ) *
        Real.sin θ ^ 3 < 0 := mul_neg_of_neg_of_pos (by linarith) (pow_pos hsin_pos 3)
    linarith
  have hdy_bot_neg : thetaFieldRHS_derivTheta a E κ 0 Real.pi < 0 := by
    rw [thetaFieldRHS_derivTheta_def, Real.sin_zero, Real.cos_pi]; linarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp
    ((continuous_thetaFieldRHS_derivTheta a E κ).continuousAt (x := (0, Real.pi)))
    (-thetaFieldRHS_derivTheta a E κ 0 Real.pi / 2) (by linarith)
  have hdy_top_pos : 0 < thetaFieldRHS_derivTheta a E κ Real.pi 0 := by
    rw [thetaFieldRHS_derivTheta_def, Real.sin_pi, Real.cos_zero]; linarith
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp
    ((continuous_thetaFieldRHS_derivTheta a E κ).continuousAt (x := (Real.pi, 0)))
    (thetaFieldRHS_derivTheta a E κ Real.pi 0 / 2) (by linarith)
  obtain ⟨δ₀, hδ₀, hR_gap⟩ := hR_gap_near
  have hΘ_bot : Tendsto ΘM atBot (𝓝 Real.pi) := by
    simpa [thetaSMinus_neg hκ] using unstableSaddleOrbit_tendsto hreg hx heq hμ
  have hR_bot : Tendsto R atBot (𝓝 Real.pi) := by
    have hsin0 : Tendsto (fun τ ↦ Real.sin (thetaOfTau τ)) atBot (𝓝 0) := by
      simpa only [Function.comp_def, Real.sin_zero] using
        (Real.continuous_sin.continuousAt (x := 0)).tendsto.comp tendsto_thetaOfTau_atBot
    have h0 := (tendsto_thetaOfTau_atBot.neg.add_const Real.pi).sub
      ((hsin0.pow 3).const_mul c)
    simpa [R] using h0
  obtain ⟨T₁a, hT₁a⟩ := eventually_atBot.mp
    (tendsto_thetaOfTau_atBot.eventually (Metric.ball_mem_nhds 0 (lt_min hδ₀ hδ₁)))
  obtain ⟨T₁b, hT₁b⟩ := eventually_atBot.mp (hΘ_bot.eventually (Metric.ball_mem_nhds Real.pi hδ₁))
  obtain ⟨T₁c, hT₁c⟩ := eventually_atBot.mp (hR_bot.eventually (Metric.ball_mem_nhds Real.pi hδ₁))
  let T₁ : ℝ := min T₁a (min T₁b T₁c)
  have hΘ_lt_R : ∀ τ ≤ T₁, ΘM τ < R τ := by
    intro τ hτ
    refine sub_lt_zero.mp <|
      neg_of_tendsto_zero_of_deriv_neg_atBot_err (d := fun t ↦ ΘM t - R t)
        (d' := fun t ↦ thetaFieldRHS a E κ lam₀ (thetaOfTau t) (ΘM t) -
          (-Real.sin (thetaOfTau t) -
            3 * c * Real.cos (thetaOfTau t) * Real.sin (thetaOfTau t) ^ 3))
        (T := T₁) (hΘ_cont.sub hR_cont) (fun t ↦ ?_)
        (by simpa using hΘ_bot.sub hR_bot) (fun t ht hle ↦ ?_) τ hτ
    · have hd := hΘ_deriv t
      rw [thetaFlow_g, neg_neg] at hd
      exact hd.sub (hR_deriv t)
    · have hθ_ball : dist (thetaOfTau t) 0 < min δ₀ δ₁ :=
        hT₁a t (ht.trans (min_le_left _ _))
      have hΘ_ball : dist (ΘM t) Real.pi < δ₁ :=
        hT₁b t (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hR_ball : dist (R t) Real.pi < δ₁ :=
        hT₁c t (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hθ_pos := (thetaOfTau_mem_Ioo t).1
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos] at hθ_ball
      have hgap := hR_gap (thetaOfTau t) ⟨hθ_pos, hθ_ball.trans_le (min_le_left _ _)⟩
      have hR_eq : Real.pi - thetaOfTau t - c * Real.sin (thetaOfTau t) ^ 3 = R t := by
        dsimp [R]; ring
      rw [hR_eq] at hgap
      have hdy_neg : ∀ ξ ∈ Set.Icc (R t) (ΘM t),
          deriv (thetaFieldRHS a E κ lam₀ (thetaOfTau t)) ξ ≤ 0 := by
        intro ξ hξ
        rw [deriv_thetaFieldRHS_theta_var]
        have hξ_dist : dist ξ Real.pi < δ₁ := by
          rw [Real.dist_eq, abs_lt]
          rw [Real.dist_eq, abs_lt] at hR_ball hΘ_ball
          exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have hp_dist : dist (thetaOfTau t, ξ) (0, Real.pi) < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
          exact max_lt (hθ_ball.trans_le (min_le_right _ _)) hξ_dist
        have hbd := hball₁ hp_dist
        rw [Real.dist_eq, abs_lt] at hbd
        linarith
      have hmvt := mvt_sub_le_zero_of_deriv_neg
        (fun ξ ↦ (hasDerivAt_thetaFieldRHS_theta_var a E κ lam₀ (thetaOfTau t) ξ).differentiableAt)
        (sub_nonneg.mp hle) hdy_neg
      linarith
  have hlt_all : ∀ τ : ℝ, ΘM τ < L τ := by
    intro τ
    have hR_lt_L : ∀ t : ℝ, R t < L t := fun t ↦ by
      have hsin_pos :=
        Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_mem_Ioo t).1 (thetaOfTau_mem_Ioo t).2
      have hcube : 0 < c * Real.sin (thetaOfTau t) ^ 3 := mul_pos hc_pos (pow_pos hsin_pos 3)
      dsimp [R, L]; linarith
    by_cases hτ : τ ≤ T₁
    · exact (hΘ_lt_R τ hτ).trans (hR_lt_L τ)
    · refine barrier_gt_of_deriv_lt (not_le.mp hτ).le hΘ_cont.continuousOn hL_cont.continuousOn
        (fun t _ ↦ hΘ_deriv t) (fun t _ ↦ hL_deriv t) (fun t _ heq_t ↦ ?_)
        ((hΘ_lt_R T₁ le_rfl).trans (hR_lt_L T₁))
      rw [heq_t, thetaFlow_g, neg_neg]
      have hL_eq : L t = Real.pi - thetaOfTau t := by dsimp [L]; ring
      rw [hL_eq]
      have hlg := hline_gap (thetaOfTau t) (thetaOfTau_mem_Ioo t)
      have hsin_cube : 0 < Real.sin (thetaOfTau t) ^ 3 :=
        pow_pos (Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_mem_Ioo t).1 (thetaOfTau_mem_Ioo t).2) 3
      have hneg_prod : -2 * a * (1 - E) * Real.sin (thetaOfTau t) ^ 3 < 0 :=
        mul_neg_of_neg_of_pos (by nlinarith [ha, hE.2]) hsin_cube
      linarith
  have hΘP_top : Tendsto ΘP atTop (𝓝 0) := by
    simpa [thetaSPlus_neg hκ] using stableSaddleOrbit_tendsto hreg hx heq hμ
  have hL_top : Tendsto L atTop (𝓝 0) := by
    simpa [L] using tendsto_thetaOfTau_atTop.neg.add_const Real.pi
  obtain ⟨T₂a, hT₂a⟩ := eventually_atTop.mp
    (tendsto_thetaOfTau_atTop.eventually (Metric.ball_mem_nhds Real.pi hδ₂))
  obtain ⟨T₂b, hT₂b⟩ := eventually_atTop.mp (hΘP_top.eventually (Metric.ball_mem_nhds 0 hδ₂))
  obtain ⟨T₂c, hT₂c⟩ := eventually_atTop.mp (hL_top.eventually (Metric.ball_mem_nhds 0 hδ₂))
  let T₂ : ℝ := max T₂a (max T₂b T₂c)
  have hL_lt_ΘP : ∀ τ ≥ T₂, L τ < ΘP τ := by
    intro τ hτ
    refine sub_lt_zero.mp <|
      neg_of_tendsto_zero_of_deriv_pos_atTop_err (d := fun t ↦ L t - ΘP t)
        (d' := fun t ↦ -Real.sin (thetaOfTau t) - thetaFieldRHS a E κ lam₀ (thetaOfTau t) (ΘP t))
        (T := T₂) (hL_cont.sub hΘP_cont) (fun t ↦ ?_)
        (by simpa using hL_top.sub hΘP_top) (fun t ht hle ↦ ?_) τ hτ
    · have hd := hΘP_deriv t
      rw [thetaFlow_g, neg_neg] at hd
      exact (hL_deriv t).sub hd
    · have hθ_ball : dist (thetaOfTau t) Real.pi < δ₂ := hT₂a t ((le_max_left _ _).trans ht)
      have hP_ball : dist (ΘP t) 0 < δ₂ :=
        hT₂b t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
      have hL_ball : dist (L t) 0 < δ₂ :=
        hT₂c t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
      have hdy_pos : ∀ ξ ∈ Set.Icc (ΘP t) (L t),
          0 ≤ deriv (thetaFieldRHS a E κ lam₀ (thetaOfTau t)) ξ := by
        intro ξ hξ
        rw [deriv_thetaFieldRHS_theta_var]
        have hξ_dist : dist ξ 0 < δ₂ := by
          rw [Real.dist_eq, abs_lt]
          rw [Real.dist_eq, abs_lt] at hP_ball hL_ball
          exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have hp_dist : dist (thetaOfTau t, ξ) (Real.pi, 0) < δ₂ := by
          rw [Prod.dist_eq]
          exact max_lt hθ_ball hξ_dist
        have hbd := hball₂ hp_dist
        rw [Real.dist_eq, abs_lt] at hbd
        linarith
      have hmvt := mvt_sub_le_zero_of_deriv_pos
        (fun ξ ↦ (hasDerivAt_thetaFieldRHS_theta_var a E κ lam₀ (thetaOfTau t) ξ).differentiableAt)
        (sub_nonneg.mp hle) hdy_pos
      have hL_eq : L t = Real.pi - thetaOfTau t := by dsimp [L]; ring
      have hlg := hline_gap (thetaOfTau t) (thetaOfTau_mem_Ioo t)
      have hsin_cube : 0 < Real.sin (thetaOfTau t) ^ 3 :=
        pow_pos (Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_mem_Ioo t).1 (thetaOfTau_mem_Ioo t).2) 3
      rw [hL_eq] at hmvt
      have hneg_prod : -2 * a * (1 - E) * Real.sin (thetaOfTau t) ^ 3 < 0 :=
        mul_neg_of_neg_of_pos (by nlinarith [ha, hE.2]) hsin_cube
      linarith
  obtain ⟨hΘ_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hx heq hhet hμ
  have hlim_le : Filter.limUnder atTop ΘM ≤ 0 :=
    le_of_tendsto_of_tendsto hΘ_top hL_top (Eventually.of_forall fun τ ↦ (hlt_all τ).le)
  have hlim_lt : Filter.limUnder atTop ΘM < 0 := by
    refine lt_of_le_of_ne hlim_le fun heq0 ↦ ?_
    have htop' : Tendsto ΘM atTop (𝓝 (thetaSPlus κ (-lam₀) - 2 * Real.pi * (0 : ℤ))) := by
      rw [thetaSPlus_neg hκ, Int.cast_zero, mul_zero, sub_zero, ← heq0]
      exact hΘ_top
    have hconn : IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
        (-lam₀) 0 :=
      (isSaddlesConnector_iff_tendsto_top hreg hx heq hμ 0).mpr htop'
    have hlt_cross := (hlt_all T₂).trans (hL_lt_ΘP T₂ le_rfl)
    have heq_T₂ := hconn T₂
    rw [Int.cast_zero, mul_zero, add_zero] at heq_T₂
    exact hlt_cross.ne heq_T₂
  have hw_ge : 1 ≤ windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam₀) :=
    (lt_windingNumber_iff hreg hx heq hhet hμ 0).mpr
      (by rw [thetaSPlus_neg hκ, Int.cast_zero, mul_zero, sub_zero]; exact hlim_lt)
  exact ⟨hlt_all, hlim_lt, hw_ge⟩

/-- Genuine-carrier refutation at the threshold `λ₀ = -1/2 + κ - a` for Erratum 3: for every
`a > 0`, `E ∈ [0, 1)`, and `κ < 0`, `Θ^-_{λ₀}(τ) < -θ(τ) + π` for all `τ`, the right limit
satisfies `lim_{τ → +∞} Θ^-_{λ₀}(τ) < 0 = s^+`, and `w_{-λ₀} ≥ 1`. -/
theorem erratum_kappa_neg_winding_at_threshold {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Ico (0 : ℝ) 1) (hκ : κ < 0) :
    let lam₀ : ℝ := -1 / 2 + κ - a;
    (∀ τ : ℝ,
      unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam₀) τ <
        -thetaOfTau τ + Real.pi) ∧
    Filter.limUnder atTop
      (unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam₀)) <
        thetaSPlus κ (-lam₀) ∧
    1 ≤ windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam₀) := by
  obtain ⟨hlt, hlim, hw⟩ := theta_unstable_lt_neg_theta_add_pi ha hE hκ
  rw [← thetaSPlus_neg hκ (-(-1 / 2 + κ - a))] at hlim
  exact ⟨hlt, hlim, hw⟩

/-- Genuine-carrier counterexample to Theorem 3.12 (`Draft3.tex:1895`,
`\label{exist theta system saddle connectors thm}`) for `κ < 0`: for every `a > 0`, `E ∈ [0, 1)`,
and `κ < 0`, the unique `N = 0` connector eigenvalue satisfies `-1 / 2 + κ - a < λ_0(E)`,
refuting `1 / 2 - κ + a ≤ -λ_0(E)`. -/
theorem erratum_thm_3_12_counterexample {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Ico (0 : ℝ) 1) (hκ : κ < 0) :
    -1 / 2 + κ - a < thetaConnectorLam a E κ 0 ∧
      ¬ (1 / 2 - κ + a ≤ -thetaConnectorLam a E κ 0) := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ.ne
  have hmono := thetaFlow_isMonotoneInParam a E κ
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ.ne
  have hw_thresh := (theta_unstable_lt_neg_theta_add_pi ha hE hκ).2.2
  have hconn := thetaConnectorLam_isSaddlesConnector ha (Set.Ico_subset_Icc_self hE) hκ.ne 0
  have hw0 := isSaddlesConnector_windingNumber_of_tendsto hreg hx heq (by simp) hconn
  have hlt : -1 / 2 + κ - a < thetaConnectorLam a E κ 0 := by
    by_contra hle
    have hmon := windingNumber_monotoneOn hreg hx heq hmono hhet
      (by simp : -(-1 / 2 + κ - a) ∈ (thetaFlow a E κ).I)
      (by simp : -thetaConnectorLam a E κ 0 ∈ (thetaFlow a E κ).I)
      (by linarith)
    omega
  exact ⟨hlt, fun hle ↦ by linarith⟩

/-- Genuine-carrier counterexample to Proposition 3.10 (`Draft3.tex:1729`,
`\label{pos wind num theta prop 1}`) for `κ < 0`: for every `a > 0`, `E ∈ [0, 1)`, and `κ < 0`,
`lam_mid := (-1 / 2 + κ - a + thetaConnectorLam a E κ 0) / 2` satisfies `-1 / 2 + κ - a < lam_mid`,
yet `1 ≤ w_{-lam_mid}` (refuting `w_{-λ} ≤ 0`). -/
theorem erratum_prop_3_10_counterexample {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Ico (0 : ℝ) 1) (hκ : κ < 0) :
    let lam_mid : ℝ := (-1 / 2 + κ - a + thetaConnectorLam a E κ 0) / 2;
    -1 / 2 + κ - a < lam_mid ∧
    1 ≤ windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam_mid) ∧
    ¬ (windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam_mid) ≤ 0) := by
  intro lam_mid
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ.ne
  have hmono := thetaFlow_isMonotoneInParam a E κ
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ.ne
  have hlt_lam := (erratum_thm_3_12_counterexample ha hE hκ).1
  have hmid_gt : -1 / 2 + κ - a < lam_mid := by dsimp [lam_mid]; linarith
  have hmid_lt : lam_mid < thetaConnectorLam a E κ 0 := by dsimp [lam_mid]; linarith
  have hconn := thetaConnectorLam_isSaddlesConnector ha (Set.Ico_subset_Icc_self hE) hκ.ne 0
  have hw0 := isSaddlesConnector_windingNumber_of_tendsto hreg hx heq (by simp) hconn
  have hmon := windingNumber_monotoneOn hreg hx heq hmono hhet
    (by simp : -thetaConnectorLam a E κ 0 ∈ (thetaFlow a E κ).I)
    (by simp : -lam_mid ∈ (thetaFlow a E κ).I)
    (show -thetaConnectorLam a E κ 0 ≤ -lam_mid by linarith)
  have hne :
      windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam_mid) ≠ 0 :=
    by
      intro hw_mid
      have htop : Tendsto
          (unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam_mid))
          atTop (𝓝 (thetaSPlus κ (-lam_mid) - 2 * Real.pi * (0 : ℤ))) := by
        obtain ⟨hlim_top, hN | hS⟩ :=
          unstableSaddleOrbit_tendsto_top hreg hx heq hhet
            (by simp : -lam_mid ∈ (thetaFlow a E κ).I)
        · exfalso
          have horb := antitoneOn_unstableSaddleOrbit hreg hx heq hmono
          have hle_orbit : ∀ τ : ℝ,
              unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam_mid) τ ≤
              unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ)
                (-thetaConnectorLam a E κ 0) τ := fun τ ↦
            horb τ (by simp) (by simp) (by linarith)
          have hlim_lam₀ : Tendsto
              (unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ)
                (-thetaConnectorLam a E κ 0))
              atTop (𝓝 (thetaSPlus κ (-thetaConnectorLam a E κ 0) - 2 * Real.pi * (0 : ℤ))) :=
            (isSaddlesConnector_iff_tendsto_top hreg hx heq
              (by simp : -thetaConnectorLam a E κ 0 ∈ (thetaFlow a E κ).I) 0).mp hconn
          have hlim_le := le_of_tendsto_of_tendsto hlim_top hlim_lam₀
            (Eventually.of_forall hle_orbit)
          rw [← windingNumber_def] at hN
          rw [hN, hw_mid, thetaNPlus_neg hκ, thetaSPlus_neg hκ, Int.cast_zero, mul_zero,
            sub_zero, sub_zero] at hlim_le
          linarith [Real.pi_pos]
        · rw [windingNumber_def] at hw_mid
          rw [hw_mid] at hS
          rwa [← hS]
      have hconn_mid :=
        (isSaddlesConnector_iff_tendsto_top hreg hx heq
          (by simp : -lam_mid ∈ (thetaFlow a E κ).I) 0).mpr htop
      have heq_l := unique_theta_saddle_connector hκ.ne hconn_mid hconn
      linarith
  have hw_ge :
      1 ≤ windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam_mid) :=
    by omega
  exact ⟨hmid_gt, hw_ge, fun hle ↦ by omega⟩

/-- Concrete instantiation of Erratum 3 at `a = 1 / 8, γ = -1 / 4, κ = -1 / 2` (in the physical
parameter domain `0 < a < aMax`, `gammaMin < γ < 0`, `IsHalfInt κ`, `κ < 0`):
- At `E = 0`, `-1 / 2 + κ - a = -9 / 8 < thetaConnectorLam (1 / 8) 0 (-1 / 2) 0`, and
  `lam_mid = (-9 / 8 + thetaConnectorLam (1 / 8) 0 (-1 / 2) 0) / 2` still has `w_{-lam_mid} ≥ 1`.
- For ANY coupled `N_Θ = 0` solution `(E_*, lam_*)` with `E_* ∈ (0, 1)` and
  `lam_* = thetaConnectorLam (1 / 8) E_* (-1 / 2) 0`, `lam_*` lies strictly outside the paper's
  claimed `I_2 = [-(1)(1/2 - κ) - 2a, -1/2 + κ - a] = [-5/4, -9/8]`, refuting Theorem 3.28. -/
theorem erratum_thm_3_28_I2_counterexample :
    let a : ℝ := 1 / 8;
    let γ : ℝ := -1 / 4;
    let κ : ℝ := -1 / 2;
    0 < a ∧ a < aMax ∧ gammaMin < γ ∧ γ < 0 ∧ IsHalfInt κ ∧ κ < 0 ∧
    (-1 / 2 + κ - a < thetaConnectorLam a 0 κ 0) ∧
    (let lam_mid : ℝ := (-1 / 2 + κ - a + thetaConnectorLam a 0 κ 0) / 2;
     -1 / 2 + κ - a < lam_mid ∧
     1 ≤ windingNumber (thetaFlow a 0 κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam_mid)) ∧
    (∀ E_star lam_star : ℝ, E_star ∈ Set.Ioo (0 : ℝ) 1 →
      lam_star = thetaConnectorLam a E_star κ 0 →
      lam_star ∉ Set.Icc (-(2 * (0 : ℝ) + 1) * (1 / 2 - κ) - 2 * a) (-1 / 2 + κ - a)) := by
  intro a γ κ
  have ha_pos : 0 < a := by norm_num [a]
  have ha_max : a < aMax := by
    rw [aMax_def]
    have hsqrt : (1 : ℝ) / Real.sqrt 2 < 7 / 8 := by
      rw [div_lt_iff₀ (by positivity)]
      have hsq : (1 : ℝ) ^ 2 < ((7 / 8 : ℝ) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    dsimp [a]
    linarith
  have hγ_min : gammaMin < γ := by rw [gammaMin_def]; norm_num [γ]
  have hγ_neg : γ < 0 := by norm_num [γ]
  have hκ_half : IsHalfInt κ := ⟨-1, by norm_num [κ]⟩
  have hκ_neg : κ < 0 := by norm_num [κ]
  have hE0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have h312 := (erratum_thm_3_12_counterexample ha_pos hE0 hκ_neg).1
  have h310 := erratum_prop_3_10_counterexample ha_pos hE0 hκ_neg
  refine ⟨ha_pos, ha_max, hγ_min, hγ_neg, hκ_half, hκ_neg, h312, ⟨h310.1, h310.2.1⟩, ?_⟩
  intro E_star lam_star hE_ioo hlam_eq hmem
  have hlt_star := (erratum_thm_3_12_counterexample ha_pos (Set.Ioo_subset_Ico_self hE_ioo)
    hκ_neg).1
  rw [← hlam_eq] at hlt_star
  exact (not_le_of_gt hlt_star) hmem.2

/-! ### 4. Erratum 4: Table 1 Mislabeling of `2d_{3/2}` as `2s_{3/2}` (`Draft3.tex:3102–3103`) -/

/-- Genuine-carrier counterexample for Erratum 4 (Table 1, `Draft3.tex:3102–3103`,
`\label{tab:table1}`): both Table 1 rows `(N_Ω = 0, N_Θ = -2, κ = ±1/2)` and
`(N_Ω = 0, N_Θ = -1, κ = ±3/2)` produce orbital angular momentum `q.ell = 2` (`d`-orbital, not
`s`-orbital `ℓ = 0`), `q.j = 3/2`, and `q.k = 2 = q.n` (violating `k ≤ n - 1`). -/
theorem erratum_table1_two_d_three_halves :
    (∀ κ : ℝ, |κ| = 1 / 2 →
      let q := hydrogenicNumbers 0 (-2) κ;
      q.ell = 2 ∧ q.j = 3 / 2 ∧ q.k = 2 ∧ q.n = 2 ∧ q.ell ≠ 0 ∧ ¬ (q.k ≤ q.n - 1)) ∧
    (∀ κ : ℝ, |κ| = 3 / 2 →
      let q := hydrogenicNumbers 0 (-1) κ;
      q.ell = 2 ∧ q.j = 3 / 2 ∧ q.k = 2 ∧ q.n = 2 ∧ q.ell ≠ 0 ∧ ¬ (q.k ≤ q.n - 1)) := by
  refine ⟨fun κ hκ ↦ ?_, fun κ hκ ↦ ?_⟩
  · obtain ⟨hk, hn, hj, hell, _⟩ := hydrogenicNumbers_2d_half hκ
    refine ⟨hell, hj, hk, hn, ?_, ?_⟩ <;> linarith
  · obtain ⟨hk, hn, hj, hell, _⟩ := hydrogenicNumbers_2d_three_halves hκ
    refine ⟨hell, hj, hk, hn, ?_, ?_⟩ <;> linarith

/-! ### 5. Erratum 5: Angular Prüfer Sign for `κ < 0` (`Draft3.tex:2960–2962`) -/

/-- Genuine-carrier counterexample for Erratum 5 (`Draft3.tex:2960–2962`): for `κ < 0`,
`Draft3.tex` instructs keeping the `-2 * sgn(N)` prefactor in `(4.6)` while switching numerator
and denominator inside `arctan`, giving `Θ_draft θ = -2 * sgn(N) * arctan((P₁ / P₂) / tan(θ / 2))`.
Because `i σ₂ (S₁, S₂) = (S₂, -S₁)` reverses the sign of `S₂ / S₁` relative to `κ > 0`, the true
angle `2 arctan(S₂ / S₁)` carries `+2 * sgn(N)` (`angularPruferPrincipal`), so:
1. For all `N ≠ 0`, `κ < 0`, and `θ ∈ (0, π)` with `S₁(θ) ≠ 0` and `S₂(θ) ≠ 0`,
   `2 * arctan(S₂(θ) / S₁(θ)) ≠ Θ_draft θ`.
2. For all `N > 0` and `κ < 0`, `Θ_draft θ → -π ≠ π = angularPruferInitial κ` as `θ → 0⁺`.
3. At the concrete physical state `N = 1, κ = -1 / 2, θ = π / 2` (`IsHalfInt κ`), `Θ_draft`
   gives `-π / 2 ≠ π / 2 = 2 * arctan(S₂ / S₁)`, fails the angular Prüfer ODE `(2.25)`
   (`deriv = 1 ≠ -3 = pruferThetaRHS`), and misses the `θ → 0⁺` limit `π`, whereas
   `angularPruferPrincipal 1 (-1 / 2)` satisfies `(2.25)` and approaches `π`. -/
theorem erratum_angular_prufer_sign_neg_kappa :
    (∀ {N : ℤ}, N ≠ 0 → ∀ {κ : ℝ}, κ < 0 → ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 Real.pi →
      let S := angularHydrogenEigenvec N κ θ;
      let n : ℕ := Int.natAbs N - 1;
      let P₁ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| - 1 / 2) (|κ| + 1 / 2) n).eval (Real.cos θ);
      let P₂ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2) n).eval (Real.cos θ);
      S.1 ≠ 0 → S.2 ≠ 0 →
      2 * Real.arctan (S.2 / S.1) ≠
        -2 * (Int.sign N : ℝ) * Real.arctan ((P₁ / P₂) / Real.tan (θ / 2))) ∧
    (∀ {N : ℤ}, 0 < N → ∀ {κ : ℝ}, κ < 0 →
      let n : ℕ := Int.natAbs N - 1;
      let Θ_draft : ℝ → ℝ := fun θ ↦
        let P₁ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| - 1 / 2) (|κ| + 1 / 2) n).eval (Real.cos θ);
        let P₂ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2) n).eval (Real.cos θ);
        -2 * (Int.sign N : ℝ) * Real.arctan ((P₁ / P₂) / Real.tan (θ / 2));
      Tendsto Θ_draft (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-Real.pi)) ∧
      -Real.pi ≠ angularPruferInitial κ) ∧
    (let N : ℤ := 1;
     let κ : ℝ := -1 / 2;
     let θ₀ : ℝ := Real.pi / 2;
     let k : ℝ := spinOrbitK N κ;
     let Θ_draft : ℝ → ℝ := fun θ ↦
       let P₁ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| - 1 / 2) (|κ| + 1 / 2) 0).eval (Real.cos θ);
       let P₂ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2) 0).eval (Real.cos θ);
       -2 * (Int.sign N : ℝ) * Real.arctan ((P₁ / P₂) / Real.tan (θ / 2));
     IsHalfInt κ ∧ κ < 0 ∧ θ₀ ∈ Set.Ioo 0 Real.pi ∧
     (angularHydrogenEigenvec N κ θ₀).1 ≠ 0 ∧ (angularHydrogenEigenvec N κ θ₀).2 ≠ 0 ∧
     2 * Real.arctan ((angularHydrogenEigenvec N κ θ₀).2 /
       (angularHydrogenEigenvec N κ θ₀).1) = Real.pi / 2 ∧
     Θ_draft θ₀ = -Real.pi / 2 ∧
     HasDerivAt Θ_draft 1 θ₀ ∧
     pruferThetaRHS 0 κ 0 1 k θ₀ (Θ_draft θ₀) = -3 ∧
     ¬ HasDerivAt Θ_draft (pruferThetaRHS 0 κ 0 1 k θ₀ (Θ_draft θ₀)) θ₀ ∧
     HasDerivAt (angularPruferPrincipal N κ)
       (pruferThetaRHS 0 κ 0 1 k θ₀ (angularPruferPrincipal N κ θ₀)) θ₀ ∧
     Tendsto (angularPruferPrincipal N κ) (nhdsWithin 0 (Set.Ioi 0))
       (𝓝 (angularPruferInitial κ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN κ hκ θ hθ S n P₁ P₂ hS1 hS2 heq
    have hnot : ¬ 0 ≤ κ := not_le_of_gt hκ
    have htrue := angularPruferPrincipal_eq_two_arctan_ratio hN hκ.ne hθ hS1
    have hprin : angularPruferPrincipal N κ θ =
        2 * (Int.sign N : ℝ) * Real.arctan ((P₁ / P₂) / Real.tan (θ / 2)) := by
      simp only [angularPruferPrincipal_def, ite_eq_right hnot, n, P₁, P₂]
    have hneg_eq : 2 * Real.arctan (S.2 / S.1) = -(2 * Real.arctan (S.2 / S.1)) := by
      calc 2 * Real.arctan (S.2 / S.1)
          = -2 * (Int.sign N : ℝ) * Real.arctan ((P₁ / P₂) / Real.tan (θ / 2)) := heq
        _ = -(2 * (Int.sign N : ℝ) * Real.arctan ((P₁ / P₂) / Real.tan (θ / 2))) := by ring
        _ = -angularPruferPrincipal N κ θ := by rw [← hprin]
        _ = -(2 * Real.arctan (S.2 / S.1)) := by rw [htrue]
    have harctan0 : Real.arctan (S.2 / S.1) = 0 := by linarith
    have hratio0 : S.2 / S.1 = 0 := by
      simpa [Real.tan_arctan] using congrArg Real.tan harctan0
    exact div_ne_zero hS2 hS1 hratio0
  · intro N hN_pos κ hκ n Θ_draft
    have hnot : ¬ 0 ≤ κ := not_le_of_gt hκ
    have heq_fun : Θ_draft = fun θ ↦ -angularPruferPrincipal N κ θ := by
      ext θ
      simp only [Θ_draft, angularPruferPrincipal_def, ite_eq_right hnot, n]
      ring
    have hlim := (tendsto_angularPruferPrincipal_zero_of_neg N hκ).neg
    rw [Int.sign_eq_one_of_pos hN_pos, Int.cast_one, one_mul] at hlim
    refine ⟨heq_fun ▸ hlim, ?_⟩
    rw [angularPruferInitial_def, ite_eq_right hnot]
    linarith [Real.pi_pos]
  · intro N κ θ₀ k Θ_draft
    have hκ_half : IsHalfInt κ := ⟨-1, by norm_num [κ]⟩
    have hκ_neg : κ < 0 := by norm_num [κ]
    have hnot : ¬ 0 ≤ κ := not_le_of_gt hκ_neg
    have hθ_ioo : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by dsimp [θ₀]; linarith [Real.pi_pos]⟩
    have hs4 : Real.sin (θ₀ / 2) = Real.sqrt 2 / 2 := by
      rw [show θ₀ / 2 = Real.pi / 4 by dsimp [θ₀]; ring, Real.sin_pi_div_four]
    have hc4 : Real.cos (θ₀ / 2) = Real.sqrt 2 / 2 := by
      rw [show θ₀ / 2 = Real.pi / 4 by dsimp [θ₀]; ring, Real.cos_pi_div_four]
    have hs_pos : 0 < Real.sin (θ₀ / 2) := by rw [hs4]; positivity
    have hpow_half : (Real.sqrt 2 / 2) ^ (1 / 2 : ℝ) *
        (Real.sqrt 2 / 2) ^ (1 / 2 + 1 : ℝ) = (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < Real.sqrt 2 / 2),
        show (1 / 2 : ℝ) + (1 / 2 + 1) = (2 : ℕ) by norm_num, Real.rpow_natCast, div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have hS1_val : (angularHydrogenEigenvec N κ θ₀).1 = 1 / 2 := by
      simp only [angularHydrogenEigenvec_def, hnot, ↓reduceIte,
        show Int.natAbs N - 1 = 0 by simp [N], Polynomial.jacobiPoly_zero,
        Polynomial.eval_one, show |κ| = 1 / 2 by norm_num [κ],
        show (Int.sign N : ℝ) = 1 by simp [N]]
      rw [hs4, hc4, mul_one, one_mul, mul_comm ((Real.sqrt 2 / 2) ^ (1 / 2 + 1 : ℝ)), hpow_half]
    have hS2_val : (angularHydrogenEigenvec N κ θ₀).2 = 1 / 2 := by
      simp only [angularHydrogenEigenvec_def, hnot, ↓reduceIte,
        show Int.natAbs N - 1 = 0 by simp [N], Polynomial.jacobiPoly_zero,
        Polynomial.eval_one, show |κ| = 1 / 2 by norm_num [κ], neg_neg]
      rw [hs4, hc4, mul_one, hpow_half]
    have hS1_ne : (angularHydrogenEigenvec N κ θ₀).1 ≠ 0 := by rw [hS1_val]; norm_num
    have hS2_ne : (angularHydrogenEigenvec N κ θ₀).2 ≠ 0 := by rw [hS2_val]; norm_num
    have htrue_val : 2 * Real.arctan ((angularHydrogenEigenvec N κ θ₀).2 /
        (angularHydrogenEigenvec N κ θ₀).1) = Real.pi / 2 := by
      rw [hS1_val, hS2_val, div_self (by norm_num), Real.arctan_one]
      ring
    have hP_draft_eq : Θ_draft =
        fun t ↦ -2 * Real.arctan (Real.cos (t / 2) / Real.sin (t / 2)) := by
      ext t
      simp only [Θ_draft, Polynomial.jacobiPoly_zero, Polynomial.eval_one,
        show (Int.sign N : ℝ) = 1 by simp [N], div_self one_ne_zero,
        Real.tan_eq_sin_div_cos, one_div_div]
      ring
    have hP_prin_eq : angularPruferPrincipal N κ =
        fun t ↦ 2 * Real.arctan (Real.cos (t / 2) / Real.sin (t / 2)) := by
      ext t
      simp only [angularPruferPrincipal_def, ite_eq_right hnot,
        show Int.natAbs N - 1 = 0 by simp [N], Polynomial.jacobiPoly_zero,
        Polynomial.eval_one, show (Int.sign N : ℝ) = 1 by simp [N], div_self one_ne_zero,
        Real.tan_eq_sin_div_cos, one_div_div]
      ring
    have hdraft_val : Θ_draft θ₀ = -Real.pi / 2 := by
      rw [hP_draft_eq]
      dsimp only
      rw [hs4, hc4, div_self (by positivity), Real.arctan_one]
      ring
    have hprin_val : angularPruferPrincipal N κ θ₀ = Real.pi / 2 := by
      rw [hP_prin_eq]
      dsimp only
      rw [hs4, hc4, div_self (by positivity), Real.arctan_one]
      ring
    have hd_cot : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) / Real.sin (t / 2)) (-1) θ₀ := by
      have hd_half : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ₀ := by
        simpa using (hasDerivAt_id θ₀).div_const 2
      have hd_c := hd_half.cos
      have hd_s := hd_half.sin
      have hdiv := hd_c.div hd_s hs_pos.ne'
      have hderiv_val : (-Real.sin (θ₀ / 2) * (1 / 2) * Real.sin (θ₀ / 2) -
          Real.cos (θ₀ / 2) * (Real.cos (θ₀ / 2) * (1 / 2))) / Real.sin (θ₀ / 2) ^ 2 = -1 := by
        rw [hs4, hc4, div_pow, Real.sq_sqrt (by norm_num)]
        ring_nf
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      rwa [hderiv_val] at hdiv
    have hd_atan : HasDerivAt (fun t : ℝ ↦ Real.arctan (Real.cos (t / 2) / Real.sin (t / 2)))
        (-1 / 2) θ₀ := by
      have h := (Real.hasDerivAt_arctan (Real.cos (θ₀ / 2) / Real.sin (θ₀ / 2))).comp θ₀ hd_cot
      have hval : 1 / (1 + (Real.cos (θ₀ / 2) / Real.sin (θ₀ / 2)) ^ 2) * (-1) = -1 / 2 := by
        rw [hs4, hc4, div_self (by positivity)]; norm_num
      rwa [hval] at h
    have hd_draft : HasDerivAt Θ_draft 1 θ₀ := by
      rw [hP_draft_eq]
      convert hd_atan.const_mul (-2 : ℝ) using 1
      ring
    have hk_val : k = -1 := by
      dsimp only [k]
      rw [spinOrbitK_def, show (Int.sign N : ℝ) = 1 by simp [N],
        show (|N| : ℝ) = 1 by simp [N], show |κ| = 1 / 2 by norm_num [κ]]
      norm_num
    have hrhs_draft : pruferThetaRHS 0 κ 0 1 k θ₀ (Θ_draft θ₀) = -3 := by
      rw [pruferThetaRHS_def, hdraft_val, hk_val]
      dsimp only [κ, θ₀]
      rw [Real.sin_pi_div_two, show Real.sin (-Real.pi / 2) = -1 by
        rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]]
      norm_num
    have hrhs_prin :
        pruferThetaRHS 0 κ 0 1 k θ₀ (angularPruferPrincipal N κ θ₀) = -1 := by
      rw [pruferThetaRHS_def, hprin_val, hk_val]
      dsimp only [κ, θ₀]
      rw [Real.sin_pi_div_two]
      norm_num
    refine ⟨hκ_half, hκ_neg, hθ_ioo, hS1_ne, hS2_ne, htrue_val, hdraft_val, hd_draft,
      hrhs_draft, ?_, ?_, ?_⟩
    · intro hd_bad
      have heq := hd_draft.unique hd_bad
      linarith
    · rw [hrhs_prin, hP_prin_eq]
      convert hd_atan.const_mul (2 : ℝ) using 1
      ring
    · have hlim := tendsto_angularPruferPrincipal_zero_of_neg N hκ_neg
      rw [show (Int.sign N : ℝ) = 1 by simp [N], one_mul] at hlim
      rwa [angularPruferInitial_def, ite_eq_right hnot]

/-! ### 6. Erratum 6: Proposition 3.23 Compact Containment (`Draft3.tex:2568–2577`) -/

/-- Genuine-carrier counterexample for Erratum 6 (Proposition 3.23, `Draft3.tex:2568–2577`,
`\label{in compact prop}`):
1. Across ALL admissible parameters (`0 < a < aMax`, `gammaMin < γ < 0`, `IsHalfInt κ`, and
   `lam ≤ -1/2 - |κ| + a` or `1/2 + |κ| - a ≤ lam`), the global hypothesis
   `∀ E ∈ (0, 1), w_E ≤ N` is unsatisfiable by Proposition 3.22 (`omega_winding_ge_succ_{neg,pos}`).
2. For ALL `N : ℕ` and ALL admissible negative-`λ` parameters (`IsNegLamOmegaRegime a κ lam`), the
   single energy `E = omegaConnectorEnergy a γ κ lam N ∈ (0, 1)` satisfies `w_E = N ≤ N`, yet
   `∃ τ, Ω_E(τ) < π/2 - 2π N` (escaping `[π/2 - 2π N, π/2]`) while staying inside the sharp
   repaired box `[π/2 - 2π(N + 1), π/2]`.
3. Concretely at `a = 1/8, γ = -1/4, κ = -1/2, lam = -5/4, N = 0` (satisfying both the literal
   `Draft3.tex:2007` bound `lam ≤ -1/2 + κ - a` and `IsNegLamOmegaRegime`),
   `E₀ = E_0(-5/4) ∈ (0, 1)` has `w_{E₀} = 0`, `Ω_{E₀}(τ) < π/2` (hence `∉ [π/2, π/2]`) for
   every `τ : ℝ`, and `Ω_{E₀}(τ) ∈ [π/2 - 2π, π/2]` for all `τ : ℝ`. -/
theorem erratum_prop_3_23_compact_containment :
    (∀ {a γ κ lam : ℝ}, 0 < a → a < aMax → gammaMin < γ → γ < 0 → IsHalfInt κ →
      lam ≤ -(1 / 2) - |κ| + a → ∀ N : ℕ,
      ¬ (∀ E ∈ Set.Ioo (0 : ℝ) 1,
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤
          (N : ℤ))) ∧
    (∀ {a γ κ lam : ℝ}, 0 < a → a < aMax → gammaMin < γ → γ < 0 → IsHalfInt κ →
      1 / 2 + |κ| - a ≤ lam → ∀ N : ℤ,
      ¬ (∀ E ∈ Set.Ioo (0 : ℝ) 1,
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤ N)) ∧
    (∀ {a γ κ lam : ℝ}, 0 < a → a < aMax → gammaMin < γ → γ < 0 → IsHalfInt κ →
      IsNegLamOmegaRegime a κ lam → ∀ N : ℕ,
      let E := omegaConnectorEnergy a γ κ lam (N : ℤ);
      E ∈ Set.Ioo (0 : ℝ) 1 ∧
      windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = (N : ℤ) ∧
      (∃ τ : ℝ, unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ <
          Real.pi / 2 - 2 * Real.pi * (N : ℝ) ∧
        unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ ∉
          Set.Icc (Real.pi / 2 - 2 * Real.pi * (N : ℝ)) (Real.pi / 2)) ∧
      (∀ τ : ℝ, unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ ∈
        Set.Icc (Real.pi / 2 - 2 * Real.pi * ((N : ℝ) + 1)) (Real.pi / 2))) ∧
    (let a : ℝ := 1 / 8;
     let γ : ℝ := -1 / 4;
     let κ : ℝ := -1 / 2;
     let lam : ℝ := -5 / 4;
     let E₀ := omegaConnectorEnergy a γ κ lam 0;
     0 < a ∧ a < aMax ∧ gammaMin < γ ∧ γ < 0 ∧ IsHalfInt κ ∧
     IsNegLamOmegaRegime a κ lam ∧ lam ≤ -(1 / 2) + κ - a ∧ lam < 0 ∧
     ¬ (∀ E ∈ Set.Ioo (0 : ℝ) 1,
       windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤ 0) ∧
     E₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
     windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E₀ = 0 ∧
     (∀ τ : ℝ, unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E₀ τ < Real.pi / 2 ∧
       unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E₀ τ ∉
         Set.Icc (Real.pi / 2 - 2 * Real.pi * (0 : ℝ)) (Real.pi / 2)) ∧
     (∀ τ : ℝ, unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E₀ τ ∈
       Set.Icc (Real.pi / 2 - 2 * Real.pi) (Real.pi / 2))) := by
  have hneg_lt : ∀ {a γ κ lam : ℝ} (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ)
      (hγ : γ < 0) (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) (N : ℕ),
      let E := omegaConnectorEnergy a γ κ lam (N : ℤ);
      E ∈ Set.Ioo (0 : ℝ) 1 ∧
      windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = (N : ℤ) ∧
      (∃ τ : ℝ, unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ <
          Real.pi / 2 - 2 * Real.pi * (N : ℝ) ∧
        unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ ∉
          Set.Icc (Real.pi / 2 - 2 * Real.pi * (N : ℝ)) (Real.pi / 2)) ∧
      (∀ τ : ℝ, unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E τ ∈
        Set.Icc (Real.pi / 2 - 2 * Real.pi * ((N : ℝ) + 1)) (Real.pi / 2)) := by
    intro a γ κ lam ha ha_max hγ_min hγ hκ hlam N E
    have hE := omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam
      (Int.natCast_nonneg N)
    have hconn := omegaConnectorEnergy_isSaddlesConnector_neg ha ha_max hγ_min hγ hκ hlam
      (Int.natCast_nonneg N)
    have hreg := omegaFlow_isCylinderReg a γ κ lam
    have hxFlow := xiOfTau_isBaseFlow a γ κ lam
    have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
    have hw := isSaddlesConnector_windingNumber_of_tendsto hreg hxFlow heq hE hconn
    have htop := (isSaddlesConnector_iff_tendsto_top hreg hxFlow heq hE (N : ℤ)).mp hconn
    have harc := (arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2).1
    have hlim_lt : sPlusOm E - 2 * Real.pi * ((N : ℤ) : ℝ) <
        Real.pi / 2 - 2 * Real.pi * (N : ℝ) := by
      rw [sPlusOm_def]
      push_cast
      linarith [Real.pi_pos]
    obtain ⟨τ, hτ⟩ := ((tendsto_order.1 htop).2 _ hlim_lt).exists
    refine ⟨hE, hw, ⟨τ, hτ, fun hmem ↦ (not_le_of_gt hτ) hmem.1⟩, fun t ↦ ?_⟩
    exact omegaConnectorEnergy_orbit_in_compact_neg ha ha_max hγ_min hγ hκ hlam
      (Int.natCast_nonneg N) t
  refine ⟨?_, ?_, fun ha ha_max hγ_min hγ hκ hlam N ↦
      hneg_lt ha ha_max hγ_min hγ hκ hlam N, ?_⟩
  · intro a γ κ lam ha ha_max hγ_min hγ hκ hlam N hforall
    obtain ⟨E'', hE'', hw''⟩ := omega_winding_ge_succ_neg ha ha_max hγ_min hγ hκ hlam N
    have hle := hforall E'' hE''
    omega
  · intro a γ κ lam ha ha_max hγ_min hγ hκ hlam N hforall
    obtain ⟨E'', hE'', hw''⟩ := omega_winding_ge_succ_pos ha ha_max hγ_min hγ hκ hlam N
    have hle := hforall E'' hE''
    omega
  · intro a γ κ lam E₀
    have ha_pos : 0 < a := by norm_num [a]
    have ha_max : a < aMax := by
      rw [aMax_def]
      have hsqrt : (1 : ℝ) / Real.sqrt 2 < 7 / 8 := by
        rw [div_lt_iff₀ (by positivity)]
        have hsq : (1 : ℝ) ^ 2 < ((7 / 8 : ℝ) * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      dsimp [a]
      linarith
    have hγ_min : gammaMin < γ := by rw [gammaMin_def]; norm_num [γ]
    have hγ_neg : γ < 0 := by norm_num [γ]
    have hκ_half : IsHalfInt κ := ⟨-1, by norm_num [κ]⟩
    have hlam_reg : IsNegLamOmegaRegime a κ lam := by
      rw [isNegLamOmegaRegime_def]
      refine ⟨fun hpos ↦ absurd hpos (by norm_num [κ]), fun _ ↦ by norm_num [κ, lam]⟩
    have hlam_orig : lam ≤ -(1 / 2) + κ - a := by norm_num [a, κ, lam]
    have hlam_neg : lam < 0 := by norm_num [lam]
    have hlam_abs := hlam_reg.le_neg_half_sub_abs_add ha_pos.le hκ_half
    have hnot_all : ¬ (∀ E ∈ Set.Ioo (0 : ℝ) 1,
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤ 0) := by
      intro hforall
      obtain ⟨E'', hE'', hw''⟩ := omega_winding_ge_succ_neg ha_pos ha_max hγ_min hγ_neg
        hκ_half hlam_abs 0
      have hle := hforall E'' hE''
      omega
    obtain ⟨hE₀, hw₀, _, hbox₀⟩ := hneg_lt ha_pos ha_max hγ_min hγ_neg hκ_half hlam_reg 0
    simp only [Nat.cast_zero] at hE₀ hw₀ hbox₀
    change E₀ ∈ Set.Ioo (0 : ℝ) 1 at hE₀
    have hreg := omegaFlow_isCylinderReg a γ κ lam
    have hxFlow := xiOfTau_isBaseFlow a γ κ lam
    have heq := omegaFlow_hasCylinderEquilibria ha_pos γ κ lam
    set y := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E₀
    have hy_d : ∀ τ : ℝ, HasDerivAt y (omegaFieldRHS a γ κ lam E₀ (xiOfTau τ) (y τ)) τ :=
      unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hE₀
    have hy_cont : Continuous y :=
      continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
    have hy_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq hE₀
    have hsM_lt : sMinusOm E₀ < Real.pi / 2 := by
      have harc := (arccos_mem_Ioo_of_mem_Ioo hE₀.1 hE₀.2).2
      rw [sMinusOm_def]
      linarith [Real.pi_pos]
    have hy_lt : ∀ τ : ℝ, y τ < Real.pi / 2 ∧
        y τ ∉ Set.Icc (Real.pi / 2 - 2 * Real.pi * (0 : ℝ)) (Real.pi / 2) := by
      intro τ
      obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp (hy_bot.eventually (Iio_mem_nhds hsM_lt))
      set T := min T₀ τ
      have hlt := barrier_gt_const_of_neg (min_le_right T₀ τ) hy_cont.continuousOn
        (fun t _ ↦ hy_d t) (fun t _ hcross ↦ by
          rw [hcross]
          exact omega_horiz_barrier_neg ha_pos ha_max hγ_min hγ_neg hκ_half hE₀.1 hlam_abs
            (Ioo_subset_Icc_self (xiOfTau_mem_Ioo t)))
        (hT₀ T (min_le_left T₀ τ))
      exact ⟨hlt, fun hmem ↦ by linarith [hmem.1, hlt]⟩
    refine ⟨ha_pos, ha_max, hγ_min, hγ_neg, hκ_half, hlam_reg, hlam_orig, hlam_neg, hnot_all,
      hE₀, hw₀, hy_lt, fun τ ↦ ?_⟩
    simpa using hbox₀ τ

end

end Papers.arxiv_2112_00073
