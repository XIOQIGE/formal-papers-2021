module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vyacheslav Kungurtsev and Vladimir Shikhman, "Regularized quasi-monotone method for stochastic
optimization", arXiv:2107.03779 (v1), https://arxiv.org/abs/2107.03779. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2107_03779.HuberL1Example
public import Papers.arxiv_2107_03779.IIDExecution
public import Papers.arxiv_2107_03779.RateBounds

import PaperLib.Optimization.FirstOrder.BregmanProximal
import TauCeti.Probability.Independence.CondExp

/-!
# Filtered I.I.D. Realization of the Regularized Quasi-Monotone Method on General Sample Spaces

This module constructs canonical filtered `Papers.arxiv_2107_03779.StochasticRun` realizations of
the
Regularized Quasi-Monotone (RQM) recursion over **arbitrary measurable sample spaces** `(Ξ, μΞ)`
(including uncountable continuous distributions with unbounded support) on finite-dimensional real
Hilbert spaces `E`:

1. **Dual-gauge and proximal continuity in finite dimensions**: for any dual-norm pair `(p, q)` on
   a finite-dimensional real inner product space `E`, `p` is automatically definite, `q` is
   Lipschitz-continuous (`Papers.arxiv_2107_03779.continuous_dualGauge_of_finiteDimensional`), and
   both
   `proxArgmin` and `proxConj` are continuous.
2. **Filtered `StochasticRun` on general measurable sample spaces**: given an i.i.d. sample stream
   `ProbabilityTheory.IsIIDSample ξ μΞ ℙ`, continuity of `P.F` on `P.D`, joint strong measurability
   `StronglyMeasurable (Function.uncurry P.w)`, a uniform oracle norm bound on `P.D × Ξ`, and
   unbiasedness `∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x`, the pathwise recursion
   `mkTrajectory` is adapted to `sampleFiltration ξ hξ.measurable`, uniformly bounded at each
   iteration `k`, conditionally unbiased via
   `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`, and Bochner integrable
   (`Papers.arxiv_2107_03779.mkStochasticRunOfBoundedIID`).
3. **Supermartingale compensator, second-moment transfer, and $O((k+1)^{-1/2})$ / $O(\ln k / k)$
   convergence rates**: we prove strong adaptedness of `V xStar`, the `Supermartingale` property of
   `condV xStar`, domain-to-trajectory second-moment transfer (`boundedIID_q_w_sq_integral_le`),
   and the explicit rate bounds `cor_conv1_of_boundedIID` and `cor_conv2_of_boundedIID`.
4. **Uncountable continuous Gaussian-noise Huber-$\ell_1$ witness**: on `EuclideanSpace ℝ (Fin 2)`
   with standard normal sample distribution `ProbabilityTheory.gaussianReal 0 1` on `Ξ = ℝ`, the
   scaled Huber-$\ell_1$ regression problem satisfies all hypotheses of
   `mkStochasticRunOfBoundedIID` and achieves `0 ≤ E[F(x_k)] - F(0) ≤ 1 / √(k + 1)`.

## Main declarations

* `Papers.arxiv_2107_03779.continuous_dualGauge_of_finiteDimensional`: continuity of `q` in any
  `TauCeti.IsDualNormPair p q` on a finite-dimensional real inner product space.
* `Papers.arxiv_2107_03779.boundedIID_traj_adapted`,
  `Papers.arxiv_2107_03779.boundedIID_traj_norm_bound`,
  `Papers.arxiv_2107_03779.mkStochasticRunOfBoundedIID`,
  `Papers.arxiv_2107_03779.stronglyAdapted_V_mkStochasticRunOfBoundedIID`,
  `Papers.arxiv_2107_03779.supermartingale_condV_mkStochasticRunOfBoundedIID`:
  adaptedness, uniform iterate bounds, canonical filtered `StochasticRun`, and supermartingale
  compensator over arbitrary measurable sample spaces.
* `Papers.arxiv_2107_03779.boundedIID_q_w_sq_integral_le`,
  `Papers.arxiv_2107_03779.cor_conv1_of_boundedIID`,
  `Papers.arxiv_2107_03779.cor_conv2_of_boundedIID`:
  domain-to-trajectory second-moment transfer and $O((k+1)^{-1/2})$ and $O(\ln(2k+3)/(k+1))$
  expected optimality-gap bounds.
* `Papers.arxiv_2107_03779.gaussianHuberProblem`,
  `Papers.arxiv_2107_03779.gaussianHuberPathMeasure`,
  `Papers.arxiv_2107_03779.gaussianHuberRun`,
  `Papers.arxiv_2107_03779.gaussianHuber_zero_isMinOn`,
  `Papers.arxiv_2107_03779.gaussianHuber_cor_conv1`,
  `Papers.arxiv_2107_03779.gaussianHuber_supermartingale`,
  `Papers.arxiv_2107_03779.gaussianHuber_nonvacuous`:
  2-dimensional Huber-$\ell_1$ stochastic optimization witness driven by uncountable i.i.d.
  standard Gaussian noise on `ℝ`.

## Source correspondence

Corresponds to `rqm1.tex` (arXiv:2107.03779v1, Sections 2–4):
* Section 2 general dual-norm continuity on $\mathbb{R}^n$:
  `continuous_dualGauge_of_finiteDimensional`.
* Algorithm (RQM) Steps 0–4 and Theorem 1 over general measurable i.i.d.
  sample spaces: `boundedIID_traj_adapted`, `boundedIID_traj_norm_bound`,
  `mkStochasticRunOfBoundedIID`, `stronglyAdapted_V_mkStochasticRunOfBoundedIID`,
  `supermartingale_condV_mkStochasticRunOfBoundedIID`.
* `\label{eq:cpar1}`, Corollary 1, Corollary 2:
  `boundedIID_q_w_sq_integral_le`, `cor_conv1_of_boundedIID`, `cor_conv2_of_boundedIID`.
* Section 4 Huber-$\ell_1$ regression under continuous
  Gaussian noise: `gaussianHuberLoss`, `gaussianHuberSubgrad`, `gaussianHuberSubgrad_norm_le_one`,
  `gaussianHuberProblem`, `gaussianHuberPathMeasure`, `gaussianHuberRun`,
  `gaussianHuber_zero_isMinOn`, `gaussianHuber_cor_conv1`, `gaussianHuber_supermartingale`,
  `gaussianHuber_nonvacuous`.

## Formalization Notes

See `README.md#formalization-notes` regarding equation `\label{eq:lip-sg}` (line 434 of
`rqm1.tex`), where the surrounding text specifies uniformly bounded second moments while the
displayed formula omits the exponent $2$ on $\|w(x, \xi)\|_*$ and $G$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2107_03779

/-! ### 1. Dual-gauge and proximal continuity on finite-dimensional Hilbert spaces -/

section FiniteDimDualContinuity

private lemma isDualNormPair_eq_zero_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q : E → ℝ} (hpair : TauCeti.IsDualNormPair p q) {x : E}
    (hx : p x = 0) : x = 0 := by
  have hle : ‖x‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [hx] using hpair.inner_le x x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- Continuity of the dual gauge `q` in any dual-norm pair `(p, q)` on a finite-dimensional real
inner product space `E`. -/
theorem continuous_dualGauge_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p q : E → ℝ}
    (hpair : TauCeti.IsDualNormPair p q) : Continuous q := by
  obtain ⟨c, hc, _, _, _, _, hq_le⟩ := exists_norm_bounds_of_isDualNormPair hpair
    (fun _ hx ↦ isDualNormPair_eq_zero_left hpair hx)
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hlip : ∀ x y : E, |q x - q y| ≤ c⁻¹ * ‖x - y‖ := fun x y ↦ by
    have h1 : q x - q y ≤ q (x - y) := by
      have h := isDualNormPair_add_le_right hpair (x - y) y
      rw [sub_add_cancel] at h
      linarith
    have h2 : q y - q x ≤ q (x - y) := by
      have h := isDualNormPair_add_le_right hpair (y - x) x
      rw [sub_add_cancel, ← neg_sub x y, hpair.neg_right] at h
      linarith
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hq_le (x - y))
  refine Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / c⁻¹, div_pos hε hcinv, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have hlt : c⁻¹ * ‖y - x‖ < c⁻¹ * (ε / c⁻¹) := mul_lt_mul_of_pos_left hy hcinv
  rw [mul_div_cancel₀ ε hcinv.ne'] at hlt
  exact (hlip y x).trans_lt hlt

private lemma continuous_proxArgmin_of_problem {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ξ] {μΞ : Measure Ξ}
    (P : StochasticProblem E Ξ μΞ) (k : ℕ) :
    Continuous (fun s ↦
      proxArgmin P.D P.g P.Ψ (cumWeight P.a k) (P.γ k) s (P.subproblem_has_min k s)) := by
  obtain ⟨c, hc, _, _, hp_ge, _, hq_le⟩ := exists_norm_bounds_of_isDualNormPair P.dualNormPair
    (fun _ hx ↦ isDualNormPair_eq_zero_left P.dualNormPair hx)
  have hμ : 0 < cumWeight P.a k * P.σ + P.γ k * P.β := by
    have h := strongParam_pos P.a_pos P.γ_pos P.σ_nonneg P.β_pos k
    rwa [strongParam_def] at h
  exact continuous_proxArgmin P.dualNormPair hc hp_ge (inv_nonneg.mpr hc.le) hq_le
    (cumWeight_pos P.a_pos k).le (P.γ_pos k).le hμ P.g_strongConvex P.Ψ_strongConvex
    (P.subproblem_has_min k)

private lemma continuous_proxConj_of_problem {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ξ] {μΞ : Measure Ξ}
    (P : StochasticProblem E Ξ μΞ) (k : ℕ) :
    Continuous (proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k)) := by
  obtain ⟨c, -, _, _, _, _, hq_le⟩ := exists_norm_bounds_of_isDualNormPair P.dualNormPair
    (fun _ hx ↦ isDualNormPair_eq_zero_left P.dualNormPair hx)
  have hμ : 0 < cumWeight P.a k * P.σ + P.γ k * P.β := by
    have h := strongParam_pos P.a_pos P.γ_pos P.σ_nonneg P.β_pos k
    rwa [strongParam_def] at h
  exact continuous_proxConj P.dualNormPair hq_le (cumWeight_pos P.a_pos k).le (P.γ_pos k).le hμ
    P.g_strongConvex P.Ψ_strongConvex (fun u ↦ P.subproblem_has_min k (-u))

private lemma exists_norm_bound_of_continuousOn {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {K : Set E} (hK : IsCompact K) {g : E → F}
    (hg : ContinuousOn g K) : ∃ B ≥ 0, ∀ x ∈ K, ‖g x‖ ≤ B := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (continuous_norm.comp_continuousOn hg)
  exact ⟨max C 0, le_max_right C 0, fun x hx ↦ (hC ⟨x, hx, rfl⟩).trans (le_max_left C 0)⟩

end FiniteDimDualContinuity

/-! ### 2. Canonical filtered `StochasticRun` over arbitrary measurable sample spaces -/

section BoundedIIDRun

/-- Strong `sampleFiltration ξ hξ.measurable k`-measurability of `x k`, `s k`, `xPlus k`, and
`x (k + 1)` along `mkTrajectory` when `Function.uncurry P.w` is strongly measurable. -/
theorem boundedIID_traj_adapted {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w)) (k : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ.measurable k]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k) ∧
      StronglyMeasurable[sampleFiltration ξ hξ.measurable k]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k) ∧
      StronglyMeasurable[sampleFiltration ξ hξ.measurable k]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k) ∧
      StronglyMeasurable[sampleFiltration ξ hξ.measurable k]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1)) := by
  induction k with
  | zero =>
    have hx0 : StronglyMeasurable[sampleFiltration ξ hξ.measurable 0]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x 0) := by
      simp only [mkTrajectory_x_zero]
      exact stronglyMeasurable_const
    have hξ0 : Measurable[sampleFiltration ξ hξ.measurable 0] (ξ 0) := by
      rw [sampleFiltration_apply]
      exact ProbabilityTheory.measurable_strictPrefixFiltration_of_lt ξ hξ.measurable
        Nat.zero_lt_one
    have hw0 : StronglyMeasurable[sampleFiltration ξ hξ.measurable 0]
        (fun ω ↦ P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x 0) (ξ 0 ω)) :=
      hw_meas.comp_measurable (hx0.measurable.prodMk hξ0)
    have hs0 : StronglyMeasurable[sampleFiltration ξ hξ.measurable 0]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s 0) := by
      simp only [mkTrajectory_s_zero]
      exact hw0.const_smul (P.a 0)
    have hxp0 : StronglyMeasurable[sampleFiltration ξ hξ.measurable 0]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus 0) := by
      simp only [mkTrajectory_xPlus, Nat.zero_add]
      exact (continuous_proxArgmin_of_problem P 1).comp_stronglyMeasurable hs0
    have hx1 : StronglyMeasurable[sampleFiltration ξ hξ.measurable 0]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x 1) := by
      simp only [mkTrajectory_x_succ]
      exact (hx0.const_smul _).add (hxp0.const_smul _)
    exact ⟨hx0, hs0, hxp0, hx1⟩
  | succ k ih =>
    obtain ⟨_, ihs, _, ihx1⟩ := ih
    have hmono := (sampleFiltration ξ hξ.measurable).mono (Nat.le_succ k)
    have hx_k1 : StronglyMeasurable[sampleFiltration ξ hξ.measurable (k + 1)]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1)) :=
      ihx1.mono hmono
    have hξ_k1 : Measurable[sampleFiltration ξ hξ.measurable (k + 1)] (ξ (k + 1)) := by
      rw [sampleFiltration_apply]
      exact ProbabilityTheory.measurable_strictPrefixFiltration_of_lt ξ hξ.measurable
        (Nat.lt_succ_self (k + 1))
    have hw_k1 : StronglyMeasurable[sampleFiltration ξ hξ.measurable (k + 1)]
        (fun ω ↦
          P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1)) (ξ (k + 1) ω)) :=
      hw_meas.comp_measurable (hx_k1.measurable.prodMk hξ_k1)
    have hs_k1 : StronglyMeasurable[sampleFiltration ξ hξ.measurable (k + 1)]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s (k + 1)) := by
      simp only [mkTrajectory_s_succ]
      exact (ihs.mono hmono).add (hw_k1.const_smul (P.a (k + 1)))
    have hxp_k1 : StronglyMeasurable[sampleFiltration ξ hξ.measurable (k + 1)]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus (k + 1)) := by
      simp only [mkTrajectory_xPlus]
      exact (continuous_proxArgmin_of_problem P (k + 1 + 1)).comp_stronglyMeasurable hs_k1
    have hx_k2 : StronglyMeasurable[sampleFiltration ξ hξ.measurable (k + 1)]
        (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 2)) := by
      simp only [mkTrajectory_x_succ]
      exact (hx_k1.const_smul _).add (hxp_k1.const_smul _)
    exact ⟨hx_k1, hs_k1, hxp_k1, hx_k2⟩

/-- Uniform pathwise norm bound at step `k` on `x k`, `s k`, and `xPlus k` along `mkTrajectory`
whenever `P.w` is uniformly bounded on `P.D × Ξ` and `E` is finite-dimensional. -/
theorem boundedIID_traj_norm_bound {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ξ] {μΞ : Measure Ξ}
    (P : StochasticProblem E Ξ μΞ) (ξ : ℕ → Ω → Ξ)
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M) (k : ℕ) :
    ∃ R ≥ 0, ∀ ω : Ω,
      ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k‖ ≤ R ∧
      ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k‖ ≤ R ∧
      ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k‖ ≤ R := by
  obtain ⟨M, hM, hwM⟩ := hw_bound
  induction k with
  | zero =>
    let x0 := proxArgmin P.D P.g P.Ψ (cumWeight P.a 0) (P.γ 0) 0 (P.subproblem_has_min 0 0)
    have hx0_mem : x0 ∈ P.D := proxArgmin_mem (P.subproblem_has_min 0 0)
    set S0 : ℝ := P.a 0 * M
    have hS0 : 0 ≤ S0 := mul_nonneg (P.a_pos 0).le hM
    obtain ⟨B0, _, hxp0_le⟩ := exists_norm_bound_of_continuousOn
      (isCompact_closedBall (0 : E) S0) (continuous_proxArgmin_of_problem P 1).continuousOn
    refine ⟨max ‖x0‖ (max S0 B0), le_trans (norm_nonneg x0) (le_max_left _ _), fun ω ↦ ?_⟩
    have hs0_norm : ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s 0‖ ≤ S0 := by
      rw [mkTrajectory_s_zero, mkTrajectory_x_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (P.a_pos 0)]
      exact mul_le_mul_of_nonneg_left (hwM x0 hx0_mem (ξ 0 ω)) (P.a_pos 0).le
    have hxp0_norm : ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus 0‖ ≤ B0 := by
      rw [mkTrajectory_xPlus]
      exact hxp0_le _ (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hs0_norm))
    refine ⟨?_, hs0_norm.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hxp0_norm.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    rw [mkTrajectory_x_zero]
    exact le_max_left _ _
  | succ k ih =>
    obtain ⟨R, hR, hih⟩ := ih
    set S1 : ℝ := R + P.a (k + 1) * M
    have hS1 : 0 ≤ S1 := add_nonneg hR (mul_nonneg (P.a_pos (k + 1)).le hM)
    obtain ⟨B1, -, hxp1_le⟩ := exists_norm_bound_of_continuousOn
      (isCompact_closedBall (0 : E) S1)
      (continuous_proxArgmin_of_problem P (k + 1 + 1)).continuousOn
    refine ⟨max S1 B1, le_trans hS1 (le_max_left _ _), fun ω ↦ ?_⟩
    obtain ⟨hxk, hsk, hxpk⟩ := hih ω
    have hAk1_pos : 0 < cumWeight P.a (k + 1) := cumWeight_pos P.a_pos (k + 1)
    have hxk1_norm :
        ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1)‖ ≤ R := by
      rw [mkTrajectory_x_succ]
      have hc1 : 0 ≤ cumWeight P.a k / cumWeight P.a (k + 1) :=
        div_nonneg (cumWeight_pos P.a_pos k).le hAk1_pos.le
      have hc2 : 0 ≤ P.a (k + 1) / cumWeight P.a (k + 1) :=
        div_nonneg (P.a_pos (k + 1)).le hAk1_pos.le
      calc ‖(cumWeight P.a k / cumWeight P.a (k + 1)) •
              (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k +
            (P.a (k + 1) / cumWeight P.a (k + 1)) •
              (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k‖
          ≤ (cumWeight P.a k / cumWeight P.a (k + 1)) *
              ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k‖ +
            (P.a (k + 1) / cumWeight P.a (k + 1)) *
              ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc1]
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc2]
        _ ≤ (cumWeight P.a k / cumWeight P.a (k + 1)) * R +
              (P.a (k + 1) / cumWeight P.a (k + 1)) * R :=
            add_le_add (mul_le_mul_of_nonneg_left hxk hc1) (mul_le_mul_of_nonneg_left hxpk hc2)
        _ = R := by
            rw [← add_mul, ← add_div, ← cumWeight_succ, div_self hAk1_pos.ne', one_mul]
    have hxk1_mem :
        (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1) ∈ P.D :=
      (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x_mem P.D_convex P.a_pos (k + 1)
    have hsk1_norm :
        ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s (k + 1)‖ ≤ S1 := by
      rw [mkTrajectory_s_succ]
      calc ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k +
            P.a (k + 1) • P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))
              (ξ (k + 1) ω)‖
          ≤ ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k‖ +
              P.a (k + 1) *
                ‖P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))
                  (ξ (k + 1) ω)‖ := by
            refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (P.a_pos (k + 1))]
        _ ≤ R + P.a (k + 1) * M :=
            add_le_add hsk
              (mul_le_mul_of_nonneg_left (hwM _ hxk1_mem (ξ (k + 1) ω)) (P.a_pos (k + 1)).le)
    have hxpk1_norm :
        ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus (k + 1)‖ ≤ B1 := by
      rw [mkTrajectory_xPlus]
      exact hxp1_le _ (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hsk1_norm))
    have hR_le_S1 : R ≤ S1 := le_add_of_nonneg_right (mul_nonneg (P.a_pos (k + 1)).le hM)
    exact ⟨(hxk1_norm.trans hR_le_S1).trans (le_max_left _ _),
      hsk1_norm.trans (le_max_left _ _), hxpk1_norm.trans (le_max_right _ _)⟩

private lemma sampleFiltration_indep_next {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (k : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (ξ (k + 1)) inferInstance)
      (sampleFiltration ξ hξ.measurable k) ℙ := by
  have hind : ProbabilityTheory.IndepFun (fun ω (i : Fin (k + 1)) ↦ ξ i ω) (ξ (k + 1)) ℙ := by
    simpa only [Function.comp_def, id_eq, Nat.add_zero] using
      (hξ.indepFun_prefix_shift (k + 1)).comp measurable_id (measurable_pi_apply (0 : ℕ))
  rw [sampleFiltration_eq_comap_prefix]
  exact hind.symm

/-- Bochner integrability of `P.w (x k) (ξ k)` along `mkTrajectory` when `P.w` is jointly
strongly measurable and uniformly bounded on `P.D × Ξ`. -/
theorem boundedIID_w_integrable {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w))
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M) (k : ℕ) :
    Integrable
      (fun ω ↦ P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k) (ξ k ω)) ℙ := by
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  have ⟨M, _, hwM⟩ := hw_bound
  have hxk := (boundedIID_traj_adapted P hξ hw_meas k).1.mono
    ((sampleFiltration ξ hξ.measurable).le k)
  have hsm : StronglyMeasurable
      (fun ω ↦ P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k) (ξ k ω)) :=
    hw_meas.comp_measurable (hxk.measurable.prodMk (hξ.measurable k))
  refine ⟨hsm.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := M) (Eventually.of_forall fun ω ↦ ?_)⟩
  exact hwM _ ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x_mem P.D_convex P.a_pos k)
    (ξ k ω)

/-- Canonical `StochasticRun` over `sampleFiltration ξ hξ.measurable` generated from an
`IsIIDSample` sequence `ξ` on an arbitrary measurable sample space `(Ξ, μΞ)` and a
finite-dimensional real Hilbert space `E`, assuming continuity of `P.F` on `P.D`, joint strong
measurability and uniform boundedness of `P.w`, and unbiasedness of `P.w` on `P.D`. -/
def mkStochasticRunOfBoundedIID {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (hF_cont : ContinuousOn P.F P.D)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w))
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) :
    StochasticRun P (sampleFiltration ξ hξ.measurable) ℙ :=
  { ξ := ξ
    T := fun ω ↦ mkTrajectory P.w (fun k ↦ ξ k ω) P.subproblem_has_min
    xPlus_stronglyMeasurable := fun k ↦ (boundedIID_traj_adapted P hξ hw_meas k).2.2.1
    w_condExp_succ_ae_eq := fun k ↦ by
      have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
      have hX := (boundedIID_traj_adapted P hξ hw_meas k).2.2.2
      have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
        ((sampleFiltration ξ hξ.measurable).le k) hX.measurable (hξ.measurable (k + 1))
        (sampleFiltration_indep_next hξ k) hw_meas
        (boundedIID_w_integrable P hξ hw_meas hw_bound (k + 1))
      refine hcond.trans (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hξ.map_eq (k + 1)]
      exact hw_unbiased _
        ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x_mem P.D_convex P.a_pos (k + 1))
    w_zero_integral_eq := by
      have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
      let x0 := proxArgmin P.D P.g P.Ψ (cumWeight P.a 0) (P.γ 0) 0 (P.subproblem_has_min 0 0)
      have hx0_mem : x0 ∈ P.D := proxArgmin_mem (P.subproblem_has_min 0 0)
      simp only [mkTrajectory_x_zero]
      have hw_x0 : StronglyMeasurable (fun z ↦ P.w x0 z) :=
        hw_meas.comp_measurable (measurable_const.prodMk measurable_id)
      have hmap :=
        (integral_map (μ := ℙ) (hξ.measurable 0).aemeasurable hw_x0.aestronglyMeasurable).symm
      rw [hmap, hξ.map_eq 0, hw_unbiased x0 hx0_mem, integral_const, probReal_univ, one_smul]
    x_zero_const := fun _ _ ↦ rfl
    F_integrable := fun k ↦ by
      have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
      obtain ⟨R, _, hR⟩ := boundedIID_traj_norm_bound P ξ hw_bound k
      have hxk_sm := (boundedIID_traj_adapted P hξ hw_meas k).1.mono
        ((sampleFiltration ξ hξ.measurable).le k)
      have hxk_mem : ∀ ω, (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k ∈ P.D :=
        fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x_mem P.D_convex P.a_pos k
      have hsub_meas : Measurable (fun ω ↦
          (⟨(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k, hxk_mem ω⟩ : P.D)) :=
        hxk_sm.measurable.subtype_mk
      have hF_meas : Measurable
          (fun ω ↦ P.F ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k)) :=
        (continuousOn_iff_continuous_domRestrict.mp hF_cont).measurable.comp hsub_meas
      have hK : IsCompact (P.D ∩ Metric.closedBall (0 : E) R) :=
        (isCompact_closedBall (0 : E) R).inter_left P.D_closed
      obtain ⟨B, _, hB⟩ := exists_norm_bound_of_continuousOn hK (hF_cont.mono Set.inter_subset_left)
      refine ⟨hF_meas.stronglyMeasurable.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := B) (Eventually.of_forall fun ω ↦ ?_)⟩
      exact hB _ ⟨hxk_mem ω, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (hR ω).1)⟩
    proxConj_integrable := fun k ↦ by
      have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
      obtain ⟨R, _, hR⟩ := boundedIID_traj_norm_bound P ξ hw_bound k
      have hsk_sm := (boundedIID_traj_adapted P hξ hw_meas k).2.1.mono
        ((sampleFiltration ξ hξ.measurable).le k)
      have hcont : Continuous (fun s ↦ proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k) (-s)) :=
        (continuous_proxConj_of_problem P k).comp continuous_neg
      obtain ⟨B, _, hB⟩ := exists_norm_bound_of_continuousOn
        (isCompact_closedBall (0 : E) R) hcont.continuousOn
      refine ⟨(hcont.comp_stronglyMeasurable hsk_sm).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := B) (Eventually.of_forall fun ω ↦ ?_)⟩
      exact hB _ (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (hR ω).2.1))
    s_integrable := fun k ↦ by
      have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
      obtain ⟨R, _, hR⟩ := boundedIID_traj_norm_bound P ξ hw_bound k
      have hsk_sm := (boundedIID_traj_adapted P hξ hw_meas k).2.1.mono
        ((sampleFiltration ξ hξ.measurable).le k)
      exact ⟨hsk_sm.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := R) (Eventually.of_forall fun ω ↦ (hR ω).2.1)⟩
    w_integrable := fun k ↦ boundedIID_w_integrable P hξ hw_meas hw_bound k
    inner_w_succ_xPlus_integrable := fun xStar k ↦ by
      have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
      have ⟨M, _, hwM⟩ := hw_bound
      obtain ⟨R, _, hR⟩ := boundedIID_traj_norm_bound P ξ hw_bound k
      have hw_sm : StronglyMeasurable
          (fun ω ↦ P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))
            (ξ (k + 1) ω)) := by
        have hxk1 := (boundedIID_traj_adapted P hξ hw_meas (k + 1)).1.mono
          ((sampleFiltration ξ hξ.measurable).le (k + 1))
        exact hw_meas.comp_measurable (hxk1.measurable.prodMk (hξ.measurable (k + 1)))
      have hxp_sm := (boundedIID_traj_adapted P hξ hw_meas k).2.2.1.mono
        ((sampleFiltration ξ hξ.measurable).le k)
      have hsm : StronglyMeasurable (fun ω ↦
          ⟪P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1)) (ξ (k + 1) ω),
            xStar - (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k⟫_ℝ) :=
        hw_sm.inner (stronglyMeasurable_const.sub hxp_sm)
      refine ⟨hsm.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := M * (‖xStar‖ + R)) (Eventually.of_forall fun ω ↦ ?_)⟩
      have hw_le : ‖P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))
          (ξ (k + 1) ω)‖ ≤ M :=
        hwM _ ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x_mem P.D_convex P.a_pos
          (k + 1)) (ξ (k + 1) ω)
      have hxp_le : ‖xStar - (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k‖ ≤
          ‖xStar‖ + R := by
        have hsub := norm_sub_le xStar
          ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k)
        linarith [(hR ω).2.2]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hw_le hxp_le (norm_nonneg _)
        (le_trans (norm_nonneg _) hw_le))
    inner_fBarSubgrad_succ_xPlus_integrable := fun xStar k ↦ by
      have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
      have : IsProbabilityMeasure μΞ := hξ.isProbabilityMeasure_right
      have ⟨M, hM, hwM⟩ := hw_bound
      obtain ⟨R, _, hR⟩ := boundedIID_traj_norm_bound P ξ hw_bound k
      have hxk1_sm := (boundedIID_traj_adapted P hξ hw_meas (k + 1)).1.mono
        ((sampleFiltration ξ hξ.measurable).le (k + 1))
      have hxp_sm := (boundedIID_traj_adapted P hξ hw_meas k).2.2.1.mono
        ((sampleFiltration ξ hξ.measurable).le k)
      have hint_meas : StronglyMeasurable (fun x ↦ ∫ z, P.w x z ∂μΞ) :=
        hw_meas.integral_prod_right'
      have hfbar_sm : StronglyMeasurable
          (fun ω ↦ P.fBarSubgrad
            ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))) := by
        have heq : (fun ω ↦ P.fBarSubgrad
            ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))) =
            fun ω ↦ ∫ z,
              P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1)) z ∂μΞ :=
          funext fun ω ↦ (hw_unbiased _
            ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x_mem P.D_convex P.a_pos
              (k + 1))).symm
        rw [heq]
        exact hint_meas.comp_measurable hxk1_sm.measurable
      have hsm : StronglyMeasurable (fun ω ↦
          ⟪P.fBarSubgrad ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1)),
            (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k - xStar⟫_ℝ) :=
        hfbar_sm.inner (hxp_sm.sub stronglyMeasurable_const)
      refine ⟨hsm.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := M * (R + ‖xStar‖)) (Eventually.of_forall fun ω ↦ ?_)⟩
      have hxk1_mem :=
        (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x_mem P.D_convex P.a_pos (k + 1)
      have hfbar_le :
          ‖P.fBarSubgrad ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))‖ ≤
            M := by
        rw [← hw_unbiased _ hxk1_mem]
        have hb := norm_integral_le_of_norm_le_const (μ := μΞ)
          (Eventually.of_forall fun z ↦ hwM _ hxk1_mem z)
        simpa [probReal_univ] using hb
      have hxp_le : ‖(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k - xStar‖ ≤
          R + ‖xStar‖ := by
        have hsub := norm_sub_le
          ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k) xStar
        linarith [(hR ω).2.2]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hfbar_le hxp_le (norm_nonneg _) hM)
    q_w_sq_integrable := fun k ↦ by
      have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
      have ⟨M, hM, hwM⟩ := hw_bound
      obtain ⟨c, hc, _, _, _, _, hq_le⟩ := exists_norm_bounds_of_isDualNormPair P.dualNormPair
        (fun _ hx ↦ isDualNormPair_eq_zero_left P.dualNormPair hx)
      have hxk_sm := (boundedIID_traj_adapted P hξ hw_meas k).1.mono
        ((sampleFiltration ξ hξ.measurable).le k)
      have hw_sm : StronglyMeasurable
          (fun ω ↦ P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k) (ξ k ω)) :=
        hw_meas.comp_measurable (hxk_sm.measurable.prodMk (hξ.measurable k))
      have hcont : Continuous (fun u ↦ (P.q u) ^ 2) :=
        (continuous_dualGauge_of_finiteDimensional P.dualNormPair).pow 2
      refine ⟨(hcont.comp_stronglyMeasurable hw_sm).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := (c⁻¹ * M) ^ 2) (Eventually.of_forall fun ω ↦ ?_)⟩
      set wk := P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k) (ξ k ω)
      have hwk_le : ‖wk‖ ≤ M :=
        hwM _ ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x_mem P.D_convex P.a_pos k)
          (ξ k ω)
      have hq_wk : P.q wk ≤ c⁻¹ * M :=
        (hq_le wk).trans (mul_le_mul_of_nonneg_left hwk_le (inv_nonneg.mpr hc.le))
      have hq_nn : 0 ≤ P.q wk := P.dualNormPair.nonneg_right wk
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hcM_nn : 0 ≤ c⁻¹ * M := mul_nonneg (inv_nonneg.mpr hc.le) hM
      exact sq_le_sq' (by linarith) hq_wk }

@[simp, grind =]
theorem mkStochasticRunOfBoundedIID_ξ {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (hF_cont : ContinuousOn P.F P.D)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w))
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) :
    (mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound hw_unbiased).ξ = ξ := rfl

@[simp, grind =]
theorem mkStochasticRunOfBoundedIID_T {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (hF_cont : ContinuousOn P.F P.D)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w))
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) (ω : Ω) :
    (mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound hw_unbiased).T ω =
      mkTrajectory P.w (fun k ↦ ξ k ω) P.subproblem_has_min := rfl

/-- For `mkStochasticRunOfBoundedIID`, the stochastic Lyapunov process `V xStar` is strongly
adapted to `sampleFiltration ξ hξ.measurable`. -/
theorem stronglyAdapted_V_mkStochasticRunOfBoundedIID {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (hF_cont : ContinuousOn P.F P.D)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w))
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) (xStar : E) :
    StronglyAdapted (sampleFiltration ξ hξ.measurable)
      ((mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound hw_unbiased).V xStar) := by
  intro k
  let R := mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound hw_unbiased
  have hxk := (boundedIID_traj_adapted P hξ hw_meas k).1
  have hsk := (boundedIID_traj_adapted P hξ hw_meas k).2.1
  have hxk_mem : ∀ ω, (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k ∈ P.D :=
    fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x_mem P.D_convex P.a_pos k
  have hsub_meas : Measurable[sampleFiltration ξ hξ.measurable k] (fun ω ↦
      (⟨(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k, hxk_mem ω⟩ : P.D)) :=
    hxk.measurable.subtype_mk
  have hF_sm : StronglyMeasurable[sampleFiltration ξ hξ.measurable k]
      (fun ω ↦ P.F ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k)) :=
    ((continuousOn_iff_continuous_domRestrict.mp hF_cont).measurable.comp
      hsub_meas).stronglyMeasurable
  have hphi_sm : StronglyMeasurable[sampleFiltration ξ hξ.measurable k]
      (fun ω ↦ proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k)
        (-(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k)) :=
    ((continuous_proxConj_of_problem P k).comp continuous_neg).comp_stronglyMeasurable hsk
  have hinner_sm : StronglyMeasurable[sampleFiltration ξ hξ.measurable k]
      (fun ω ↦ ⟪(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k, xStar⟫_ℝ) :=
    hsk.inner stronglyMeasurable_const
  have heq : R.V xStar k = fun ω ↦
      cumWeight P.a k *
          (P.F ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k) - P.F xStar) +
        proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k)
          (-(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k) +
        ⟪(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k, xStar⟫_ℝ +
        cumWeight P.a k * P.g xStar - R.B k :=
    funext fun ω ↦ R.V_def xStar k ω
  rw [heq]
  exact (((((hF_sm.sub stronglyMeasurable_const).const_mul _).add hphi_sm).add hinner_sm).add
    stronglyMeasurable_const).sub stronglyMeasurable_const

/-- For `mkStochasticRunOfBoundedIID`, the predictable-compensator Lyapunov process `condV xStar`
is a genuine `Supermartingale` under `sampleFiltration ξ hξ.measurable` for every `xStar ∈ P.D`. -/
theorem supermartingale_condV_mkStochasticRunOfBoundedIID {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (hF_cont : ContinuousOn P.F P.D)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w))
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x)
    {xStar : E} (hxStar : xStar ∈ P.D) :
    Supermartingale
      ((mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound hw_unbiased).condV xStar)
      (sampleFiltration ξ hξ.measurable) ℙ := by
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  exact (mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound
    hw_unbiased).supermartingale_condV hxStar
      (stronglyAdapted_V_mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound
        hw_unbiased xStar)

/-- Domain-to-trajectory second-moment transfer on arbitrary measurable sample spaces: if
`∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2` holds across all `x ∈ P.D`, then along
`mkStochasticRunOfBoundedIID` every iterate `l : ℕ` satisfies
`∫ ω, (P.q (P.w ((R.T ω).x l) (ξ l ω))) ^ 2 ∂ℙ ≤ G ^ 2`. -/
theorem boundedIID_q_w_sq_integral_le {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (hF_cont : ContinuousOn P.F P.D)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w))
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) {G : ℝ}
    (hG : ∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2) (l : ℕ) :
    ∫ ω, (P.q (P.w (((mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound
      hw_unbiased).T ω).x l) (ξ l ω))) ^ 2 ∂ℙ ≤ G ^ 2 := by
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  have hφ_sm : StronglyMeasurable (fun p : E × Ξ ↦ (P.q (P.w p.1 p.2)) ^ 2) :=
    ((continuous_dualGauge_of_finiteDimensional P.dualNormPair).pow 2).comp_stronglyMeasurable
      hw_meas
  cases l with
  | zero =>
    let x0 := proxArgmin P.D P.g P.Ψ (cumWeight P.a 0) (P.γ 0) 0 (P.subproblem_has_min 0 0)
    have hx0_mem : x0 ∈ P.D := proxArgmin_mem (P.subproblem_has_min 0 0)
    simp only [mkStochasticRunOfBoundedIID_T, mkTrajectory_x_zero]
    have hx0_sm : StronglyMeasurable (fun z ↦ (P.q (P.w x0 z)) ^ 2) :=
      hφ_sm.comp_measurable (measurable_const.prodMk measurable_id)
    have hmap :=
      (integral_map (μ := ℙ) (hξ.measurable 0).aemeasurable hx0_sm.aestronglyMeasurable).symm
    rw [hmap, hξ.map_eq 0]
    exact hG x0 hx0_mem
  | succ k =>
    let R := mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound hw_unbiased
    have hX := (boundedIID_traj_adapted P hξ hw_meas k).2.2.2
    have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      ((sampleFiltration ξ hξ.measurable).le k) hX.measurable (hξ.measurable (k + 1))
      (sampleFiltration_indep_next hξ k) hφ_sm (R.q_w_sq_integrable (k + 1))
    have hcond' :
        ℙ[fun ω ↦ (P.q (P.w ((R.T ω).x (k + 1)) (ξ (k + 1) ω))) ^ 2 |
          sampleFiltration ξ hξ.measurable k] =ᵐ[ℙ]
        fun ω ↦ ∫ z, (P.q (P.w ((R.T ω).x (k + 1)) z)) ^ 2 ∂μΞ := by
      refine hcond.trans (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hξ.map_eq (k + 1)]
      rfl
    rw [← integral_condExp ((sampleFiltration ξ hξ.measurable).le k), integral_congr_ae hcond']
    have hint : Integrable (fun ω ↦ ∫ z, (P.q (P.w ((R.T ω).x (k + 1)) z)) ^ 2 ∂μΞ) ℙ :=
      integrable_condExp.congr hcond'
    refine (integral_mono hint (integrable_const (G ^ 2)) fun ω ↦ ?_).trans ?_
    · exact hG _ ((R.T ω).x_mem P.D_convex P.a_pos (k + 1))
    · rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

end BoundedIIDRun

/-! ### 3. Explicit $O((k+1)^{-1/2})$ and $O(\ln(2k+3)/(k+1))$ convergence rates -/

section BoundedIIDRates

/-- Two-sided $O((k+1)^{-1/2})$ expected optimality-gap bound along `mkStochasticRunOfBoundedIID`
under the schedules `a_k = 1` (`cpar1Weights`) and `γ_k = √(k + 1)` (`cpar1Gamma`) and domain-level
second-moment bound `∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2`:
$$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le
  \left(\Psi(x_*) + \frac{G^2}{\beta}\right) \frac{1}{\sqrt{k + 1}}.$$ -/
theorem cor_conv1_of_boundedIID {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (ha : P.a = cpar1Weights)
    (hγ : P.γ = cpar1Gamma) (hF_cont : ContinuousOn P.F P.D)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w))
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x)
    {xStar : E} (hxStar : xStar ∈ P.D) (hmin : IsMinOn P.F P.D xStar) {G : ℝ}
    (hG : ∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2) (k : ℕ) :
    0 ≤ (∫ ω, P.F (((mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound
          hw_unbiased).T ω).x k) ∂ℙ) - P.F xStar ∧
      (∫ ω, P.F (((mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound
          hw_unbiased).T ω).x k) ∂ℙ) - P.F xStar ≤
        (P.Ψ xStar + G ^ 2 / P.β) * (1 / Real.sqrt ((k : ℝ) + 1)) := by
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  let R := mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound hw_unbiased
  have hthm := thm_conv R hxStar hmin k
  have hAk : cumWeight P.a k = (k : ℝ) + 1 := by
    rw [ha, cumWeight_def]
    simp [Finset.sum_const, Finset.card_range]
  have hAk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hγk : P.γ k / cumWeight P.a k = 1 / Real.sqrt ((k : ℝ) + 1) := by
    rw [hγ, cpar1Gamma_def, hAk]
    have hs : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hAk_pos).ne'
    have hsq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
      Real.mul_self_sqrt hAk_pos.le
    field_simp [hs]
    linarith
  have hG_iter : ∀ l : ℕ, ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ ≤ G ^ 2 :=
    boundedIID_q_w_sq_integral_le P hξ hF_cont hw_meas hw_bound hw_unbiased hG
  have hB_bound : R.B k / cumWeight P.a k ≤ (G ^ 2 / P.β) * (1 / Real.sqrt ((k : ℝ) + 1)) := by
    rw [StochasticRun.B_def, secondMomentSum_def, hAk]
    have hterm : ∀ l ∈ Finset.range (k + 1),
        (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
          ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ ≤
        (G ^ 2 / P.β) * (Real.sqrt ((l : ℝ) + 1))⁻¹ := fun l _ ↦ by
      have ha_l : P.a l = 1 := by rw [ha, cpar1Weights_apply]
      have hγ_l : P.γ l = Real.sqrt ((l : ℝ) + 1) := by rw [hγ, cpar1Gamma_def]
      have hμ_ge : Real.sqrt ((l : ℝ) + 1) * P.β ≤ strongParam P.a P.γ P.σ P.β l := by
        simpa only [hγ_l] using
          mul_le_strongParam_right (γ := P.γ) (β := P.β) P.a_pos P.σ_nonneg l
      have hμ_pos : 0 < strongParam P.a P.γ P.σ P.β l := P.mu_pos l
      have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hdenom_pos : 0 < Real.sqrt ((l : ℝ) + 1) * P.β :=
        mul_pos (Real.sqrt_pos.mpr hl_pos) P.β_pos
      have hinv : (strongParam P.a P.γ P.σ P.β l)⁻¹ ≤ (Real.sqrt ((l : ℝ) + 1) * P.β)⁻¹ :=
        (inv_le_inv₀ hμ_pos hdenom_pos).mpr hμ_ge
      have hint_nn : 0 ≤ ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      calc (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
            ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ
          = (strongParam P.a P.γ P.σ P.β l)⁻¹ *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ := by
            rw [ha_l, one_pow, one_div]
        _ ≤ (Real.sqrt ((l : ℝ) + 1) * P.β)⁻¹ * G ^ 2 :=
            mul_le_mul hinv (hG_iter l) hint_nn (by positivity)
        _ = (G ^ 2 / P.β) * (Real.sqrt ((l : ℝ) + 1))⁻¹ := by
            rw [mul_inv]; ring
    have hsum_le : ∑ l ∈ Finset.range (k + 1),
        (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
          ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ ≤
        (G ^ 2 / P.β) * ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    calc ((1 / 2 : ℝ) * ∑ l ∈ Finset.range (k + 1),
            (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ) / ((k : ℝ) + 1)
        = (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1),
            (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ := by
            field_simp [hAk_pos.ne']
      _ ≤ (1 / (2 * ((k : ℝ) + 1))) *
            ((G ^ 2 / P.β) * ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (G ^ 2 / P.β) *
            ((1 / (2 * ((k : ℝ) + 1))) *
              ∑ l ∈ Finset.range (k + 1), (Real.sqrt ((l : ℝ) + 1))⁻¹) := by ring
      _ ≤ (G ^ 2 / P.β) * (1 / Real.sqrt ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (half_div_sum_inv_sqrt_le k)
            (div_nonneg (sq_nonneg G) P.β_pos.le)
  have hthm2 := hthm.2
  rw [hγk] at hthm2
  exact ⟨hthm.1, by linarith⟩

/-- Two-sided $O(\ln(2k+3)/(k+1))$ expected optimality-gap bound along
`mkStochasticRunOfBoundedIID` under the schedules `a_k = 1` (`cpar2Weights`),
`γ_k = ln(2k + 3)` (`cpar2Gamma`), strong convexity `0 < P.σ`, and domain-level second-moment bound
`∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2`:
$$0 \le \mathbb{E}[F(x_k)] - F(x_*) \le
  \left(\Psi(x_*) + \frac{G^2}{\sigma}\right) \frac{\ln(2k + 3)}{k + 1}.$$ -/
theorem cor_conv2_of_boundedIID {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (ha : P.a = cpar2Weights)
    (hγ : P.γ = cpar2Gamma) (hσ : 0 < P.σ) (hF_cont : ContinuousOn P.F P.D)
    (hw_meas : StronglyMeasurable (Function.uncurry P.w))
    (hw_bound : ∃ M ≥ 0, ∀ x ∈ P.D, ∀ z : Ξ, ‖P.w x z‖ ≤ M)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x)
    {xStar : E} (hxStar : xStar ∈ P.D) (hmin : IsMinOn P.F P.D xStar) {G : ℝ}
    (hG : ∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2) (k : ℕ) :
    0 ≤ (∫ ω, P.F (((mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound
          hw_unbiased).T ω).x k) ∂ℙ) - P.F xStar ∧
      (∫ ω, P.F (((mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound
          hw_unbiased).T ω).x k) ∂ℙ) - P.F xStar ≤
        (P.Ψ xStar + G ^ 2 / P.σ) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  let R := mkStochasticRunOfBoundedIID P hξ hF_cont hw_meas hw_bound hw_unbiased
  have hthm := thm_conv R hxStar hmin k
  have hAk_all : ∀ m : ℕ, cumWeight P.a m = (m : ℝ) + 1 := fun m ↦ by
    rw [ha, cumWeight_def]
    simp [Finset.sum_const, Finset.card_range]
  have hAk : cumWeight P.a k = (k : ℝ) + 1 := hAk_all k
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hγk : P.γ k / cumWeight P.a k = Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1) := by
    rw [hγ, cpar2Gamma_def, hAk]
  have hG_iter : ∀ l : ℕ, ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ ≤ G ^ 2 :=
    boundedIID_q_w_sq_integral_le P hξ hF_cont hw_meas hw_bound hw_unbiased hG
  have hB_bound : R.B k / cumWeight P.a k ≤
      (G ^ 2 / P.σ) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
    rw [StochasticRun.B_def, secondMomentSum_def, hAk]
    have hterm : ∀ l ∈ Finset.range (k + 1),
        (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
          ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ ≤
        (G ^ 2 / P.σ) * ((l : ℝ) + 1)⁻¹ := fun l _ ↦ by
      have ha_l : P.a l = 1 := by rw [ha, cpar2Weights_apply]
      have hμ_ge : ((l : ℝ) + 1) * P.σ ≤ strongParam P.a P.γ P.σ P.β l := by
        simpa only [hAk_all l] using
          mul_le_strongParam_left (a := P.a) (σ := P.σ) P.γ_pos P.β_pos l
      have hμ_pos : 0 < strongParam P.a P.γ P.σ P.β l := P.mu_pos l
      have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hdenom_pos : 0 < ((l : ℝ) + 1) * P.σ := mul_pos hl_pos hσ
      have hinv : (strongParam P.a P.γ P.σ P.β l)⁻¹ ≤ (((l : ℝ) + 1) * P.σ)⁻¹ :=
        (inv_le_inv₀ hμ_pos hdenom_pos).mpr hμ_ge
      have hint_nn : 0 ≤ ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      calc (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
            ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ
          = (strongParam P.a P.γ P.σ P.β l)⁻¹ *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ := by
            rw [ha_l, one_pow, one_div]
        _ ≤ (((l : ℝ) + 1) * P.σ)⁻¹ * G ^ 2 :=
            mul_le_mul hinv (hG_iter l) hint_nn (by positivity)
        _ = (G ^ 2 / P.σ) * ((l : ℝ) + 1)⁻¹ := by
            rw [mul_inv]; ring
    have hsum_le : ∑ l ∈ Finset.range (k + 1),
        (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
          ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ ≤
        (G ^ 2 / P.σ) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    calc ((1 / 2 : ℝ) * ∑ l ∈ Finset.range (k + 1),
            (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ) / ((k : ℝ) + 1)
        = (1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1),
            (P.a l ^ 2 / strongParam P.a P.γ P.σ P.β l) *
              ∫ ω, (P.q (P.w ((R.T ω).x l) (R.ξ l ω))) ^ 2 ∂ℙ := by
            field_simp [hk_pos.ne']
      _ ≤ (1 / (2 * ((k : ℝ) + 1))) *
            ((G ^ 2 / P.σ) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (G ^ 2 / P.σ) *
            ((1 / (2 * ((k : ℝ) + 1))) * ∑ l ∈ Finset.range (k + 1), ((l : ℝ) + 1)⁻¹) := by ring
      _ ≤ (G ^ 2 / P.σ) * (Real.log (2 * (k : ℝ) + 3) / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (half_div_sum_inv_succ_le_log k)
            (div_nonneg (sq_nonneg G) hσ.le)
  have hthm2 := hthm.2
  rw [hγk] at hthm2
  exact ⟨hthm.1, by linarith⟩

end BoundedIIDRates

/-! ### 4. Concrete uncountable Gaussian-noise Huber-$\ell_1$ witness on $\mathbb{R}^2$ -/

section GaussianHuberWitness

/-- Sample loss $f(x, \xi) = L_1(x_0 - \xi)$ on `EuclideanSpace ℝ (Fin 2)` for continuous real
noise $\xi \in \mathbb{R}$. -/
def gaussianHuberLoss (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) : ℝ :=
  huberLossScaled 1 (x.ofLp 0 - ξ)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.gaussianHuberLoss`. -/
theorem gaussianHuberLoss_def (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    gaussianHuberLoss x ξ = huberLossScaled 1 (x.ofLp 0 - ξ) := rfl

/-- Sample subgradient $w(x, \xi) = L_1'(x_0 - \xi) e_0$ of `gaussianHuberLoss`. -/
def gaussianHuberSubgrad (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  huberLossScaledDeriv 1 (x.ofLp 0 - ξ) • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.gaussianHuberSubgrad`. -/
theorem gaussianHuberSubgrad_def (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    gaussianHuberSubgrad x ξ =
      huberLossScaledDeriv 1 (x.ofLp 0 - ξ) • EuclideanSpace.single 0 (1 : ℝ) := rfl

private lemma abs_huberLossScaled_sub_le (u v : ℝ) :
    |huberLossScaled 1 u - huberLossScaled 1 v| ≤ |u - v| := by
  have hside : ∀ a b : ℝ, huberLossScaled 1 a - huberLossScaled 1 b ≤ |a - b| := fun a b ↦ by
    have hsub := huberLossScaled_subgrad_le zero_le_one a b
    have hmul : huberLossScaledDeriv 1 a * (a - b) ≤ |a - b| := by
      calc huberLossScaledDeriv 1 a * (a - b)
          ≤ |huberLossScaledDeriv 1 a * (a - b)| := le_abs_self _
        _ = |huberLossScaledDeriv 1 a| * |a - b| := abs_mul _ _
        _ ≤ 1 * |a - b| :=
            mul_le_mul_of_nonneg_right (abs_huberLossScaledDeriv_le zero_le_one a) (abs_nonneg _)
        _ = |a - b| := one_mul _
    linarith
  exact abs_sub_le_iff.mpr ⟨hside u v, by simpa only [abs_sub_comm] using hside v u⟩

private lemma huberLossScaledDeriv_one_eq_clamp (z : ℝ) :
    huberLossScaledDeriv 1 z = max (-1) (min 1 z) := by
  by_cases h : |z| ≤ 1
  · rw [huberLossScaledDeriv_of_abs_le h]
    rcases abs_le.mp h with ⟨h1, h2⟩
    rw [min_eq_right h2, max_eq_right h1]
  · have hlt : 1 < |z| := lt_of_not_ge h
    rw [huberLossScaledDeriv_of_lt_abs hlt, one_mul]
    rcases lt_or_ge z 0 with hz | hz
    · rw [realSign_of_neg hz]
      rw [abs_of_neg hz] at hlt
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · have hz_pos : 0 < z := by rw [abs_of_nonneg hz] at hlt; linarith
      rw [realSign_of_pos hz_pos]
      rw [abs_of_nonneg hz] at hlt
      rw [min_eq_left hlt.le, max_eq_right (by norm_num)]

private lemma continuous_gaussianHuberSubgrad :
    Continuous (Function.uncurry gaussianHuberSubgrad) := by
  have hderiv_cont : Continuous (huberLossScaledDeriv 1) := by
    have heq : huberLossScaledDeriv 1 = fun z : ℝ ↦ max (-1) (min 1 z) :=
      funext huberLossScaledDeriv_one_eq_clamp
    rw [heq]
    exact continuous_const.max (continuous_const.min continuous_id)
  have hcoord : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 0 - p.2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (i := (0 : Fin 2))).continuous.comp continuous_fst).sub
      continuous_snd
  have heq : Function.uncurry gaussianHuberSubgrad =
      fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        huberLossScaledDeriv 1 (p.1.ofLp 0 - p.2) • EuclideanSpace.single 0 (1 : ℝ) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (hderiv_cont.comp hcoord).smul continuous_const

/-- Uniform norm bound `‖gaussianHuberSubgrad x ξ‖ ≤ 1` for all `(x, ξ)`. -/
theorem gaussianHuberSubgrad_norm_le_one (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    ‖gaussianHuberSubgrad x ξ‖ ≤ 1 := by
  rw [gaussianHuberSubgrad_def, norm_smul, Real.norm_eq_abs,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0, mul_one]
  exact abs_huberLossScaledDeriv_le zero_le_one (x.ofLp 0 - ξ)

private lemma gaussianHuberLoss_integrable (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ξ ↦ gaussianHuberLoss x ξ) (ProbabilityTheory.gaussianReal 0 1) := by
  have hcont : Continuous (fun ξ : ℝ ↦ gaussianHuberLoss x ξ) := by
    have hh : Continuous (huberLossScaled 1) :=
      Differentiable.continuous fun z ↦ (hasDerivAt_huberLossScaled zero_lt_one z).differentiableAt
    exact hh.comp (continuous_const.sub continuous_id)
  have hid : Integrable (fun ξ : ℝ ↦ ‖ξ‖) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl |>.norm
  have hdom : Integrable (fun ξ : ℝ ↦ |x.ofLp 0| + ‖ξ‖) (ProbabilityTheory.gaussianReal 0 1) :=
    (integrable_const |x.ofLp 0|).add hid
  refine hdom.mono' hcont.stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  have h0 : huberLossScaled 1 0 = 0 := by simp [huberLossScaled_of_abs_le]
  have hle := abs_huberLossScaled_sub_le (x.ofLp 0 - ξ) 0
  rw [h0, sub_zero, sub_zero] at hle
  rw [Real.norm_eq_abs, gaussianHuberLoss_def]
  exact hle.trans ((abs_sub _ _).trans (by rw [Real.norm_eq_abs]))

private lemma gaussianHuberSubgrad_integrable (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ξ ↦ gaussianHuberSubgrad x ξ) (ProbabilityTheory.gaussianReal 0 1) := by
  have hsm : StronglyMeasurable (fun ξ ↦ gaussianHuberSubgrad x ξ) :=
    continuous_gaussianHuberSubgrad.stronglyMeasurable.comp_measurable
      (measurable_const.prodMk measurable_id)
  exact ⟨hsm.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Eventually.of_forall (gaussianHuberSubgrad_norm_le_one x))⟩

private lemma gaussianHuberSubgrad_spec (x y : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    gaussianHuberLoss x ξ + ⟪gaussianHuberSubgrad x ξ, y - x⟫_ℝ ≤ gaussianHuberLoss y ξ := by
  rw [gaussianHuberSubgrad_def, inner_smul_left, RCLike.conj_to_real,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  have hsub := huberLossScaled_subgrad_le zero_le_one (x.ofLp 0 - ξ) (y.ofLp 0 - ξ)
  have hdiff : (y.ofLp 0 - ξ) - (x.ofLp 0 - ξ) = (y - x) 0 := by
    change (y.ofLp 0 - ξ) - (x.ofLp 0 - ξ) = y.ofLp 0 - x.ofLp 0
    ring
  rw [hdiff, ← gaussianHuberLoss_def, ← gaussianHuberLoss_def] at hsub
  exact hsub

/-- Concrete 2-dimensional $\ell_1$-regularized Huber problem on `EuclideanSpace ℝ (Fin 2)` driven
by continuous standard Gaussian noise `ProbabilityTheory.gaussianReal 0 1` on `ℝ`, with
$\lambda = 1$, $\Psi(x) = \frac{1}{2} \|x\|_2^2$ ($\beta = 1$), $\sigma = 0$, $a_k = 1$, and
$\gamma_k = \sqrt{k + 1}$. -/
def gaussianHuberProblem :
    StochasticProblem (EuclideanSpace ℝ (Fin 2)) ℝ (ProbabilityTheory.gaussianReal 0 1) where
  D := Set.univ
  f := gaussianHuberLoss
  g := l1Norm
  Ψ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  p := norm
  q := norm
  a := cpar1Weights
  γ := cpar1Gamma
  σ := 0
  β := 1
  fBarSubgrad := fun x ↦ ∫ ξ, gaussianHuberSubgrad x ξ ∂(ProbabilityTheory.gaussianReal 0 1)
  w := gaussianHuberSubgrad
  D_convex := convex_univ
  D_closed := isClosed_univ
  f_integrable x _ := by exact gaussianHuberLoss_integrable x
  f_convex_ae := by
    refine Eventually.of_forall fun ξ ↦ ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [gaussianHuberLoss_def, smul_eq_mul]
    have hc : (a • u + b • v).ofLp 0 - ξ = a * (u.ofLp 0 - ξ) + b * (v.ofLp 0 - ξ) := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ξ * hab
    rw [hc]
    simpa only [smul_eq_mul] using
      (convexOn_huberLossScaled zero_le_one).2 (mem_univ _) (mem_univ _) ha hb hab
  fBarSubgrad_spec x _ y _ := by
    rw [meanLoss_def, meanLoss_def]
    have hin_int : Integrable (fun ξ ↦ ⟪gaussianHuberSubgrad x ξ, y - x⟫_ℝ)
        (ProbabilityTheory.gaussianReal 0 1) :=
      ((innerSL ℝ (y - x)).integrable_comp (gaussianHuberSubgrad_integrable x)).congr
        (Eventually.of_forall fun ξ ↦ by
          simp only [innerSL_apply_apply]
          exact real_inner_comm _ _)
    have hin_eq : ∫ ξ, ⟪gaussianHuberSubgrad x ξ, y - x⟫_ℝ
          ∂(ProbabilityTheory.gaussianReal 0 1) =
        ⟪∫ ξ, gaussianHuberSubgrad x ξ ∂(ProbabilityTheory.gaussianReal 0 1), y - x⟫_ℝ := by
      have hl : ∫ ξ, ⟪gaussianHuberSubgrad x ξ, y - x⟫_ℝ ∂(ProbabilityTheory.gaussianReal 0 1) =
          ∫ ξ, (innerSL ℝ (y - x)) (gaussianHuberSubgrad x ξ)
            ∂(ProbabilityTheory.gaussianReal 0 1) :=
        integral_congr_ae (Eventually.of_forall fun ξ ↦ by
          simp only [innerSL_apply_apply]
          exact real_inner_comm _ _)
      rw [hl, (innerSL ℝ (y - x)).integral_comp_comm (gaussianHuberSubgrad_integrable x),
        innerSL_apply_apply, real_inner_comm]
    rw [← hin_eq, ← integral_add (gaussianHuberLoss_integrable x) hin_int]
    exact integral_mono ((gaussianHuberLoss_integrable x).add hin_int)
      (gaussianHuberLoss_integrable y) (gaussianHuberSubgrad_spec x y)
  Ψ_nonneg x _ := by positivity
  dualNormPair := TauCeti.isDualNormPair_norm
  σ_nonneg := le_rfl
  β_pos := zero_lt_one
  g_strongConvex := by
    rw [TauCeti.isStronglyConvexWrt_zero_iff]
    exact convexOn_l1Norm
  Ψ_strongConvex := by
    rw [TauCeti.isStronglyConvexWrt_norm_iff]
    exact Optimization.strongConvexOn_half_norm_sq convex_univ
  a_pos := cpar1Weights_pos
  γ_pos := cpar1Gamma_pos
  γ_mono := cpar1Gamma_mono
  subproblem_has_min k s := by
    let tau : ℝ := cumWeight cpar1Weights k * 1 / cpar1Gamma k
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦
      softThresholdSignForm tau (-s.ofLp i / cpar1Gamma k)
    refine ⟨xHat, mem_univ _, ?_⟩
    have hA : 0 ≤ cumWeight cpar1Weights k := (cumWeight_pos cpar1Weights_pos k).le
    have hγ : 0 < cpar1Gamma k := cpar1Gamma_pos k
    have hiff := rqmL1Subproblem_argmin_iff (ι := Fin 2) hA zero_le_one hγ s xHat
    intro y _
    change proxObjective l1Norm (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (cumWeight cpar1Weights k) (cpar1Gamma k) s xHat ≤
      proxObjective l1Norm (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (cumWeight cpar1Weights k) (cpar1Gamma k) s y
    have hmin := (hiff.mpr fun _ ↦ rfl) (mem_univ y)
    change ⟪s, xHat⟫_ℝ + cumWeight cpar1Weights k * 1 * l1Norm xHat +
        (cpar1Gamma k / 2) * ‖xHat‖ ^ 2 ≤
      ⟪s, y⟫_ℝ + cumWeight cpar1Weights k * 1 * l1Norm y + (cpar1Gamma k / 2) * ‖y‖ ^ 2 at hmin
    rw [proxObjective_def, proxObjective_def]
    linarith [hmin]

private lemma continuousOn_gaussianHuber_F :
    ContinuousOn gaussianHuberProblem.F gaussianHuberProblem.D := by
  have hfBar_cont : Continuous gaussianHuberProblem.fBar := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, StochasticProblem.fBar_def, StochasticProblem.fBar_def,
      meanLoss_def, meanLoss_def]
    change |(∫ ξ, gaussianHuberLoss y ξ ∂(ProbabilityTheory.gaussianReal 0 1)) -
      ∫ ξ, gaussianHuberLoss x ξ ∂(ProbabilityTheory.gaussianReal 0 1)| < ε
    rw [← integral_sub (gaussianHuberLoss_integrable y) (gaussianHuberLoss_integrable x)]
    rw [dist_eq_norm] at hy
    have hpt : ∀ ξ : ℝ, |gaussianHuberLoss y ξ - gaussianHuberLoss x ξ| ≤ ‖y - x‖ := fun ξ ↦ by
      have h1 := abs_huberLossScaled_sub_le (y.ofLp 0 - ξ) (x.ofLp 0 - ξ)
      have hsub : (y.ofLp 0 - ξ) - (x.ofLp 0 - ξ) = (y - x).ofLp 0 := by
        simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
      rw [hsub] at h1
      have hproj : |(y - x).ofLp 0| ≤ ‖y - x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
      exact h1.trans hproj
    have hb := norm_integral_le_of_norm_le_const (μ := ProbabilityTheory.gaussianReal 0 1)
      (C := ‖y - x‖) (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hpt ξ)
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at hb
    exact hb.trans_lt hy
  have hg_cont : Continuous (l1Norm (ι := Fin 2)) := by
    have heq : l1Norm (ι := Fin 2) = fun x ↦ |x 0| + |x 1| := by
      ext x
      rw [l1Norm_def, Fin.sum_univ_two]
    rw [heq]
    exact (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (i := 0)).continuous).add
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (i := 1)).continuous)
  have hF_eq : gaussianHuberProblem.F = fun x ↦ gaussianHuberProblem.fBar x + l1Norm x := by
    ext x
    exact gaussianHuberProblem.F_def x
  rw [hF_eq]
  exact (hfBar_cont.add hg_cont).continuousOn

/-- Global optimality of `0` for `gaussianHuberProblem.F` on `gaussianHuberProblem.D`. -/
theorem gaussianHuber_zero_isMinOn :
    IsMinOn gaussianHuberProblem.F gaussianHuberProblem.D 0 := by
  have hodd : ∀ z : ℝ, huberLossScaledDeriv 1 (-z) = -huberLossScaledDeriv 1 z := fun z ↦ by
    by_cases h : |z| ≤ 1
    · have hneg : |-z| ≤ 1 := by rwa [abs_neg]
      rw [huberLossScaledDeriv_of_abs_le hneg, huberLossScaledDeriv_of_abs_le h]
    · have hlt : 1 < |z| := lt_of_not_ge h
      have hneg_lt : 1 < |-z| := by rwa [abs_neg]
      rw [huberLossScaledDeriv_of_lt_abs hneg_lt, huberLossScaledDeriv_of_lt_abs hlt]
      rcases lt_or_ge z 0 with hz | hz
      · rw [realSign_of_neg hz, realSign_of_pos (neg_pos.mpr hz)]; ring
      · have hz_pos : 0 < z := by rw [abs_of_nonneg hz] at hlt; linarith
        rw [realSign_of_pos hz_pos, realSign_of_neg (neg_lt_zero.mpr hz_pos)]; ring
  have hderiv_meas : StronglyMeasurable (huberLossScaledDeriv 1) := by
    have heq : huberLossScaledDeriv 1 = fun z : ℝ ↦ max (-1) (min 1 z) :=
      funext huberLossScaledDeriv_one_eq_clamp
    rw [heq]
    exact (continuous_const.max (continuous_const.min continuous_id)).stronglyMeasurable
  have hint0 : ∫ ξ, huberLossScaledDeriv 1 ξ ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by
    have hneg_map : (ProbabilityTheory.gaussianReal (0 : ℝ) 1).map (fun x ↦ -x) =
        ProbabilityTheory.gaussianReal 0 1 := by
      simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
    have hmap : ∫ ξ, huberLossScaledDeriv 1 ξ ∂(ProbabilityTheory.gaussianReal 0 1) =
        ∫ ξ, huberLossScaledDeriv 1 (-ξ) ∂(ProbabilityTheory.gaussianReal 0 1) := by
      conv_lhs => rw [← hneg_map]
      exact integral_map measurable_neg.aemeasurable hderiv_meas.aestronglyMeasurable
    have hneg_int : ∫ ξ, huberLossScaledDeriv 1 (-ξ) ∂(ProbabilityTheory.gaussianReal 0 1) =
        -∫ ξ, huberLossScaledDeriv 1 ξ ∂(ProbabilityTheory.gaussianReal 0 1) := by
      simp_rw [hodd]
      exact integral_neg (huberLossScaledDeriv 1)
    linarith
  have hsub0 : gaussianHuberProblem.fBarSubgrad 0 = 0 := by
    change ∫ ξ, gaussianHuberSubgrad 0 ξ ∂(ProbabilityTheory.gaussianReal 0 1) = 0
    have heq : (fun ξ ↦ gaussianHuberSubgrad 0 ξ) =
        fun ξ ↦ (-huberLossScaledDeriv 1 ξ) • EuclideanSpace.single 0 (1 : ℝ) := by
      ext ξ i
      simp [gaussianHuberSubgrad_def, hodd]
    rw [heq, integral_smul_const, integral_neg, hint0, neg_zero, zero_smul]
  intro y hy
  change gaussianHuberProblem.F 0 ≤ gaussianHuberProblem.F y
  rw [gaussianHuberProblem.F_def, gaussianHuberProblem.F_def, gaussianHuberProblem.fBar_def,
    gaussianHuberProblem.fBar_def]
  have hf_le := gaussianHuberProblem.fBarSubgrad_spec 0 (mem_univ 0) y hy
  rw [hsub0, inner_zero_left, add_zero] at hf_le
  have hl1_zero : gaussianHuberProblem.g 0 = 0 := by
    change l1Norm (0 : EuclideanSpace ℝ (Fin 2)) = 0
    simp [l1Norm_def]
  have hl1_nn : 0 ≤ gaussianHuberProblem.g y := by
    change 0 ≤ l1Norm y
    rw [l1Norm_def]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

/-- Infinite-product standard Gaussian probability measure on `ℕ → ℝ` realizing an uncountable
i.i.d. sample stream for `gaussianHuberProblem`. -/
def gaussianHuberPathMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (Function.const ℕ (ProbabilityTheory.gaussianReal 0 1))

/-- Definitional unfolding of `Papers.arxiv_2107_03779.gaussianHuberPathMeasure`. -/
theorem gaussianHuberPathMeasure_def :
    gaussianHuberPathMeasure =
      Measure.infinitePi (Function.const ℕ (ProbabilityTheory.gaussianReal 0 1)) := rfl

instance instIsProbabilityMeasureGaussianHuberPath :
    IsProbabilityMeasure gaussianHuberPathMeasure :=
  (ProbabilityTheory.isIIDSample_eval_infinitePi
    (ProbabilityTheory.gaussianReal 0 1)).isProbabilityMeasure_left

/-- Continuity of `gaussianHuberProblem.F` on `gaussianHuberProblem.D`. -/
theorem continuousOn_gaussianHuberProblem_F :
    ContinuousOn gaussianHuberProblem.F gaussianHuberProblem.D :=
  continuousOn_gaussianHuber_F

/-- Strong measurability of `Function.uncurry gaussianHuberSubgrad`. -/
theorem stronglyMeasurable_gaussianHuberSubgrad :
    StronglyMeasurable (Function.uncurry gaussianHuberSubgrad) :=
  continuous_gaussianHuberSubgrad.stronglyMeasurable

/-- Canonical filtered `StochasticRun` of `gaussianHuberProblem` over the infinite-product standard
Gaussian space `(ℕ → ℝ, gaussianHuberPathMeasure)`. -/
def gaussianHuberRun :
    StochasticRun gaussianHuberProblem
      (sampleFiltration (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k)
        (ProbabilityTheory.isIIDSample_eval_infinitePi
          (ProbabilityTheory.gaussianReal 0 1)).measurable)
      gaussianHuberPathMeasure :=
  mkStochasticRunOfBoundedIID gaussianHuberProblem
    (ProbabilityTheory.isIIDSample_eval_infinitePi (ProbabilityTheory.gaussianReal 0 1))
    continuousOn_gaussianHuberProblem_F
    stronglyMeasurable_gaussianHuberSubgrad
    ⟨1, zero_le_one, fun x _ z ↦ gaussianHuberSubgrad_norm_le_one x z⟩
    (fun _ _ ↦ rfl)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.gaussianHuberRun`. -/
theorem gaussianHuberRun_def :
    gaussianHuberRun =
      mkStochasticRunOfBoundedIID gaussianHuberProblem
        (ProbabilityTheory.isIIDSample_eval_infinitePi (ProbabilityTheory.gaussianReal 0 1))
        continuousOn_gaussianHuberProblem_F
        stronglyMeasurable_gaussianHuberSubgrad
        ⟨1, zero_le_one, fun x _ z ↦ gaussianHuberSubgrad_norm_le_one x z⟩
        (fun _ _ ↦ rfl) := rfl

/-- Two-sided $O((k+1)^{-1/2})$ optimality-gap bound `0 ≤ E[F(x_k)] - F(0) ≤ 1 / √(k + 1)` on the
2-dimensional continuous Gaussian-noise Huber-$\ell_1$ realization `gaussianHuberRun`. -/
theorem gaussianHuber_cor_conv1 (k : ℕ) :
    0 ≤ (∫ ω, gaussianHuberProblem.F ((gaussianHuberRun.T ω).x k)
        ∂gaussianHuberPathMeasure) - gaussianHuberProblem.F 0 ∧
      (∫ ω, gaussianHuberProblem.F ((gaussianHuberRun.T ω).x k)
        ∂gaussianHuberPathMeasure) - gaussianHuberProblem.F 0 ≤
        1 / Real.sqrt ((k : ℝ) + 1) := by
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ gaussianHuberProblem.D := mem_univ _
  have hcor := cor_conv1_of_boundedIID (G := 1) gaussianHuberProblem
    (ProbabilityTheory.isIIDSample_eval_infinitePi (ProbabilityTheory.gaussianReal 0 1)) rfl rfl
    continuousOn_gaussianHuberProblem_F stronglyMeasurable_gaussianHuberSubgrad
    ⟨1, zero_le_one, fun x _ z ↦ gaussianHuberSubgrad_norm_le_one x z⟩
    (fun _ _ ↦ rfl) hx0 gaussianHuber_zero_isMinOn
    (fun x _ ↦ by
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const (1 ^ 2)) (Eventually.of_forall fun z ↦ ?_)).trans ?_
      · change ‖gaussianHuberSubgrad x z‖ ^ 2 ≤ 1 ^ 2
        have hle := gaussianHuberSubgrad_norm_le_one x z
        exact sq_le_sq' (by linarith [norm_nonneg (gaussianHuberSubgrad x z)]) hle
      · rw [integral_const, probReal_univ, smul_eq_mul, one_mul]) k
  have hΨ0 : gaussianHuberProblem.Ψ 0 = 0 := by
    change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0
    simp
  have hβ : gaussianHuberProblem.β = 1 := rfl
  change 0 ≤ (∫ ω, gaussianHuberProblem.F ((gaussianHuberRun.T ω).x k)
        ∂gaussianHuberPathMeasure) - gaussianHuberProblem.F 0 ∧
      (∫ ω, gaussianHuberProblem.F ((gaussianHuberRun.T ω).x k)
        ∂gaussianHuberPathMeasure) - gaussianHuberProblem.F 0 ≤
        (gaussianHuberProblem.Ψ 0 + 1 ^ 2 / gaussianHuberProblem.β) *
          (1 / Real.sqrt ((k : ℝ) + 1)) at hcor
  rw [hΨ0, hβ] at hcor
  simpa using hcor

/-- The predictable-compensator Lyapunov process `condV 0` on `gaussianHuberRun` is a genuine
`MeasureTheory.Supermartingale` over `(ℕ → ℝ, gaussianHuberPathMeasure)`. -/
theorem gaussianHuber_supermartingale :
    Supermartingale (gaussianHuberRun.condV 0)
      (sampleFiltration (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k)
        (ProbabilityTheory.isIIDSample_eval_infinitePi
          (ProbabilityTheory.gaussianReal 0 1)).measurable)
      gaussianHuberPathMeasure :=
  supermartingale_condV_mkStochasticRunOfBoundedIID gaussianHuberProblem
    (ProbabilityTheory.isIIDSample_eval_infinitePi (ProbabilityTheory.gaussianReal 0 1))
    continuousOn_gaussianHuberProblem_F
    stronglyMeasurable_gaussianHuberSubgrad
    ⟨1, zero_le_one, fun x _ z ↦ gaussianHuberSubgrad_norm_le_one x z⟩
    (fun _ _ ↦ rfl)
    (mem_univ (0 : EuclideanSpace ℝ (Fin 2)) :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ gaussianHuberProblem.D)

/-- Joint non-vacuity witness on an uncountable continuous sample space: `gaussianHuberProblem` on
`EuclideanSpace ℝ (Fin 2)` with atomless sample measure `ProbabilityTheory.gaussianReal 0 1`
(`NullSingletonClass`) attains its minimum at `0`, has globally bounded oracle
`‖gaussianHuberSubgrad x ξ‖ ≤ 1`, and admits a filtered i.i.d. `StochasticRun` whose
predictable-compensator Lyapunov process is a `Supermartingale` achieving
`0 ≤ E[F(x_k)] - F(0) ≤ 1 / √(k + 1)`. -/
theorem gaussianHuber_nonvacuous :
    NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) ∧
      IsMinOn gaussianHuberProblem.F gaussianHuberProblem.D 0 ∧
      (∀ x ξ, ‖gaussianHuberSubgrad x ξ‖ ≤ 1) ∧
      Supermartingale (gaussianHuberRun.condV 0)
        (sampleFiltration (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k)
          (ProbabilityTheory.isIIDSample_eval_infinitePi
            (ProbabilityTheory.gaussianReal 0 1)).measurable)
        gaussianHuberPathMeasure ∧
      ∀ k : ℕ,
        0 ≤ (∫ ω, gaussianHuberProblem.F ((gaussianHuberRun.T ω).x k)
            ∂gaussianHuberPathMeasure) - gaussianHuberProblem.F 0 ∧
          (∫ ω, gaussianHuberProblem.F ((gaussianHuberRun.T ω).x k)
            ∂gaussianHuberPathMeasure) - gaussianHuberProblem.F 0 ≤
            1 / Real.sqrt ((k : ℝ) + 1) :=
  ⟨ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero, gaussianHuber_zero_isMinOn,
    gaussianHuberSubgrad_norm_le_one, gaussianHuber_supermartingale, gaussianHuber_cor_conv1⟩

end GaussianHuberWitness

end Papers.arxiv_2107_03779
