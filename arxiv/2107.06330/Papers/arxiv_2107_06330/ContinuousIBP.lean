module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.ContinuousSwitching
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.ProductIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.TimeIntegral
import TauCeti.Probability.Process.TimeMeasure

/-!
# Pathwise Integration-by-Parts OU Equivalence (Subsection 4.1)

Proves pathwise equivalence between the continuous replica-exchange switching diffusion
`contSwitchingBeta` and the integration-by-parts Ornstein–Uhlenbeck trajectories `ouPathSeq` and
`ouPath` from Subsection 4.1 of Lin–Wang–Zhang (`arXiv:2107.06330`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2107.06330».nnvolume_restrict_Ioc_map_coe`,
  `Papers.«arxiv-2107.06330».exp_integral_Ioc_nnvolume`,
  `Papers.«arxiv-2107.06330».brownianIntegrable_exp_ite_le`,
  `Papers.«arxiv-2107.06330».riemannSum_tendsto_integral_Ioc_nnvolume`: shared `nnvolume`
  exponential integral, Brownian integrability, and Riemann-sum convergence helpers.
* `Papers.«arxiv-2107.06330».ae_ibpPrim_eq_itoIntegral`: pathwise equality between `ibpPrim` and
  the Itô integral $\int_0^t e^s \, dW^{(j)}_s$.
* `Papers.«arxiv-2107.06330».contSwitchingBeta_eq_ouPathSeq_ae`,
  `Papers.«arxiv-2107.06330».contSwitchingBeta_eq_ouPath_ae_on_noThirdJump`: pathwise agreement
  between `contSwitchingBeta` and `ouPathSeq` / `ouPath` up to Poisson clock arrivals.

## Source correspondence

* `main26.tex`:
  Subsection 4.1 (`\label{strong_form}`, lines 337–354).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Shared Exponential, Stopping, and Riemann-Sum Helpers -/

section SharedHelpers

/-- Pushforward of `nnvolume.restrict (Set.Ioc s t)` under `((↑) : ℝ≥0 → ℝ)` is
`volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))`. -/
theorem nnvolume_restrict_Ioc_map_coe {s t : ℝ≥0} :
    (nnvolume.restrict (Set.Ioc s t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (s : ℝ) (t : ℝ) = Set.Ioc s t := by
    ext u; simp [Set.mem_Ioc]
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (s : ℝ) (t : ℝ)) ↦
      s.coe_nonneg.trans hr.1.le]

/-- Exact exponential integral over `Set.Ioc s t` with respect to `nnvolume`. -/
theorem exp_integral_Ioc_nnvolume {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ u in Set.Ioc s t, Real.exp (u : ℝ) ∂nnvolume = Real.exp (t : ℝ) - Real.exp (s : ℝ) := by
  rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map,
    nnvolume_restrict_Ioc_map_coe, ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst),
    integral_exp]

private lemma exp_integral_Iic (t : ℝ≥0) :
    ∫ s in Set.Iic t, Real.exp (s : ℝ) ∂nnvolume = Real.exp (t : ℝ) - 1 := by
  have h1 : ∫ s in Set.Iic t, Real.exp (s : ℝ) ∂nnvolume =
      ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) ∂nnvolume := by
    rw [← Set.Icc_bot, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]; rfl
  rw [h1, exp_integral_Ioc_nnvolume zero_le, NNReal.coe_zero, Real.exp_zero]

private lemma isStronglyPredictable_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) :
    IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ Real.exp (t : ℝ)) :=
  StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
    fun _ ↦ Real.continuous_exp.comp NNReal.continuous_coe

/-- The truncated exponential integrand `if s ≤ T then Real.exp s else 0` is `BrownianIntegrable`
for any filtration and finite measure. -/
theorem brownianIntegrable_exp_ite_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ≥0) :
    BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ if s ≤ T then Real.exp (s : ℝ) else 0) :=
  brownianIntegrable_of_bound
    (by simpa only [WithTop.coe_le_coe] using
      IsStronglyPredictable.ite_le (isStronglyPredictable_exp ℱ) (isStoppingTime_const ℱ T))
    (K := Real.exp (T : ℝ)) fun s _ ↦ by
      split_ifs with hs
      · rw [Real.abs_exp]; exact Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr hs)
      · rw [abs_zero]; exact (Real.exp_pos _).le

private lemma stoppedProcess_coe {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun ω' ↦ (τ ω' : WithTop ℝ≥0)) t ω = X (min t (τ ω)) ω := by
  rcases le_total t (τ ω) with h | h
  · rw [stoppedProcess_eq_of_le (τ := fun ω' ↦ (τ ω' : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr h),
      min_eq_left h]
  · rw [stoppedProcess_eq_of_ge (τ := fun ω' ↦ (τ ω' : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr h),
      min_eq_right h, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- Right-endpoint Riemann sums converge to `∫ u in Set.Ioc a b, g u ∂nnvolume` for any
continuous function `g : ℝ → ℝ` on `[a, b]`. -/
theorem riemannSum_tendsto_integral_Ioc_nnvolume {a b : ℝ≥0} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.range (n + 1), (((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 1)) *
          g ((a : ℝ) + ((k : ℝ) + 1) * (((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 1))))
      atTop (𝓝 (∫ u in Set.Ioc a b, g (u : ℝ) ∂nnvolume)) := by
  rw [show (∫ u in Set.Ioc a b, g (u : ℝ) ∂nnvolume) = ∫ x in (a : ℝ)..(b : ℝ), g x by
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
      ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map,
      nnvolume_restrict_Ioc_map_coe], Metric.tendsto_atTop]
  intro ε hε
  let L : ℝ := (b : ℝ) - (a : ℝ)
  have hL0 : 0 ≤ L := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hL1 : 0 < L + 1 := by linarith
  obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) (ε / (L + 1)) (div_pos hε hL1)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hη hL1)
  refine ⟨N, fun n hn ↦ ?_⟩
  let δ : ℝ := L / ((n : ℝ) + 1)
  have hδ0 : 0 ≤ δ := div_nonneg hL0 (by positivity)
  have hδ_lt : δ < η := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    calc δ = L * (1 / ((n : ℝ) + 1)) := by ring
      _ ≤ (L + 1) * (1 / ((N : ℝ) + 1)) := mul_le_mul (by linarith) h1 (by positivity) hL1.le
      _ < (L + 1) * (η / (L + 1)) := mul_lt_mul_of_pos_left hN hL1
      _ = η := mul_div_cancel₀ η hL1.ne'
  let x (k : ℕ) : ℝ := (a : ℝ) + (k : ℝ) * δ
  have hx_eq (k : ℕ) : x (k + 1) - x k = δ := by dsimp [x]; push_cast; ring
  have hsum_adj : ∑ k ∈ Finset.range (n + 1), ∫ t in x k..x (k + 1), g t =
      ∫ t in (a : ℝ)..(b : ℝ), g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hg.intervalIntegrable _ _)]
    have hxn : x (n + 1) = (b : ℝ) := by
      dsimp [x, δ, L]; push_cast; rw [mul_div_cancel₀ _ (by positivity)]; ring
    rw [show x 0 = (a : ℝ) by simp [x], hxn]
  have hdiff : ∑ k ∈ Finset.range (n + 1), δ * g ((a : ℝ) + ((k : ℝ) + 1) * δ) -
      ∫ t in (a : ℝ)..(b : ℝ), g t =
      ∑ k ∈ Finset.range (n + 1), ∫ t in x k..x (k + 1), (g (x (k + 1)) - g t) := by
    rw [← hsum_adj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (a : ℝ) + ((k : ℝ) + 1) * δ = x (k + 1) by dsimp [x]; push_cast; ring,
      show δ * g (x (k + 1)) = ∫ _t in x k..x (k + 1), g (x (k + 1)) by
        rw [intervalIntegral.integral_const, smul_eq_mul, hx_eq k],
      intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _)]
  rw [Real.dist_eq, hdiff]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      |∫ t in x k..x (k + 1), (g (x (k + 1)) - g t)| ≤ (ε / (L + 1)) * δ := by
    have hk_le : k + 1 ≤ n + 1 := Finset.mem_range.mp hk
    have hx_mono (j : ℕ) : (a : ℝ) ≤ x j := by
      dsimp [x]; linarith [mul_nonneg (Nat.cast_nonneg j) hδ0]
    have hx_le_b {j : ℕ} (hj : j ≤ n + 1) : x j ≤ (b : ℝ) := by
      have hmul_le : (j : ℝ) * δ ≤ ((n : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ0
      have hfull : ((n : ℝ) + 1) * δ = L := mul_div_cancel₀ L (by positivity)
      dsimp only [x, L] at hmul_le hfull ⊢; linarith
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := x k) (b := x (k + 1))
      (f := fun t ↦ g (x (k + 1)) - g t) (C := ε / (L + 1)) fun t ht ↦ ?_).trans_eq
      (by rw [hx_eq k, abs_of_nonneg hδ0, mul_comm])
    rw [Set.uIoc_of_le (by linarith [hx_eq k] : x k ≤ x (k + 1))] at ht
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hη_spec (x (k + 1)) ⟨hx_mono (k + 1), hx_le_b hk_le⟩ t
      ⟨(hx_mono k).trans ht.1.le, ht.2.trans (hx_le_b hk_le)⟩ ?_).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (sub_le_sub_left ht.1.le _).trans_lt (by rw [hx_eq k]; exact hδ_lt)
  calc |∑ k ∈ Finset.range (n + 1), ∫ t in x k..x (k + 1), (g (x (k + 1)) - g t)|
      ≤ ∑ k ∈ Finset.range (n + 1), |∫ t in x k..x (k + 1), (g (x (k + 1)) - g t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (ε / (L + 1)) * δ := Finset.sum_le_sum hterm
    _ = (ε / (L + 1)) * L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [δ]; push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hL1]; nlinarith

end SharedHelpers

/-! ### 2. Pathwise Integration-by-Parts Equivalence -/

section PathwiseEquivalence

private lemma itoIntegral_indicator_Ioc_stopping_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    {τ₁ τ₂ : Ω → WithTop ℝ≥0} (hτ₁ : IsStoppingTime ℱ τ₁) (hτ₂ : IsStoppingTime ℱ τ₂)
    (hτ_le : ∀ ω, τ₁ ω ≤ τ₂ ω) {B : Ω → Prop} [DecidablePred B]
    (hB : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | B ω ∧ τ₁ ω ≤ (t : WithTop ℝ≥0)}) :
    hW.itoIntegral (fun (s : ℝ≥0) ω ↦ if B ω ∧ τ₁ ω < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ τ₂ ω then H s ω else 0) ≡ᵐ[P]
      fun t ω ↦ if B ω then
        stoppedProcess (hW.itoIntegral H) τ₂ t ω - stoppedProcess (hW.itoIntegral H) τ₁ t ω
      else 0 := by
  classical
  let τB : Ω → WithTop ℝ≥0 := fun ω ↦ if B ω then ⊤ else τ₁ ω
  have hτB : IsStoppingTime ℱ τB := fun t ↦ by
    rw [show {ω | τB ω ≤ (t : WithTop ℝ≥0)} =
        {ω | τ₁ ω ≤ (t : WithTop ℝ≥0)} \ {ω | B ω ∧ τ₁ ω ≤ (t : WithTop ℝ≥0)} by
      ext ω
      by_cases hω : B ω
      · simp only [τB, hω, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_sdiff, not_and, true_implies]
        exact ⟨fun h ↦ absurd h (not_le.mpr (WithTop.coe_lt_top t)), fun ⟨h1, h2⟩ ↦ absurd h1 h2⟩
      · simp only [τB, hω, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_sdiff, not_and, false_implies,
          and_true]]
    exact (hτ₁ t).diff (hB t)
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ₂ ω then H s ω else 0
  have hH₂ : BrownianIntegrable ℱ P H₂ := hH.ite_le hτ₂
  have hcongr : (fun (s : ℝ≥0) ω ↦ if B ω ∧ τ₁ ω < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ τ₂ ω then H s ω else 0) =
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τB ω then H₂ s ω else 0) -
        (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ₁ ω then H₂ s ω else 0) := by
    ext s ω; simp only [Pi.sub_apply, H₂, τB]
    by_cases hBω : B ω
    · by_cases h1 : τ₁ ω < (s : WithTop ℝ≥0)
      · by_cases h2 : (s : WithTop ℝ≥0) ≤ τ₂ ω
        · simp only [hBω, h1, h2, not_le.mpr h1, le_top, and_true, ite_true, ite_false,
            sub_zero]
        · simp only [hBω, h1, h2, not_le.mpr h1, le_top, and_false, ite_true, ite_false,
            sub_self]
      · have h1' : (s : WithTop ℝ≥0) ≤ τ₁ ω := not_lt.mp h1
        simp only [hBω, h1, h1', le_top, true_and, false_and, ite_true, ite_false, sub_self]
    · simp only [hBω, ite_false, false_and, sub_self]
  rw [hcongr]
  filter_upwards [hW.itoIntegral_sub_indist hc (hH₂.ite_le hτB) (hH₂.ite_le hτ₁),
    hW.stoppedProcess_itoIntegral_indist hc hH₂ hτB,
    hW.stoppedProcess_itoIntegral_indist hc hH₂ hτ₁,
    hW.stoppedProcess_itoIntegral_indist hc hH hτ₂] with ω hsub hSB hS1 hS2 t
  rw [hsub t]; dsimp only [Pi.sub_apply]; rw [← hSB t, ← hS1 t]
  by_cases hω : B ω
  · have hτBω : τB ω = ⊤ := ite_eq_left_iff.mpr fun h ↦ absurd hω h
    have hL : stoppedProcess (hW.itoIntegral H₂) τB t ω =
        stoppedProcess (hW.itoIntegral H) τ₂ t ω := by
      rw [stoppedProcess_eq_of_le (hτBω ▸ le_top), hS2 t]
    have hR : stoppedProcess (hW.itoIntegral H₂) τ₁ t ω =
        stoppedProcess (hW.itoIntegral H) τ₁ t ω := by
      rcases le_or_gt (t : WithTop ℝ≥0) (τ₁ ω) with ht1 | ht1
      · rw [stoppedProcess_eq_of_le ht1, stoppedProcess_eq_of_le ht1]
        have h2 := hS2 t
        rw [stoppedProcess_eq_of_le (ht1.trans (hτ_le ω))] at h2
        exact h2.symm
      · obtain ⟨u₁, hu₁⟩ := WithTop.ne_top_iff_exists.mp ht1.ne_top
        have hu_le : (u₁ : WithTop ℝ≥0) ≤ τ₂ ω := hu₁.le.trans (hτ_le ω)
        have h2 := hS2 u₁
        rw [stoppedProcess_eq_of_le hu_le] at h2
        rw [stoppedProcess_eq_of_ge ht1.le, stoppedProcess_eq_of_ge ht1.le, ← hu₁,
          WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        exact h2.symm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h, hL, hR]
  · have hτBω : τB ω = τ₁ ω := ite_eq_right_iff.mpr fun h ↦ absurd h hω
    have heq : stoppedProcess (hW.itoIntegral H₂) τB t ω =
        stoppedProcess (hW.itoIntegral H₂) τ₁ t ω := by
      simp only [stoppedProcess, hτBω]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω, heq, sub_self]

private lemma ae_exp_mul_multiItoProcess_eq {d : ℕ} (r : ℝ)
    {X : ℝ≥0 → ReLDSpace d → ℝ} {X₀ : ReLDSpace d → ℝ}
    {a : ℝ≥0 → ReLDSpace d → ℝ} {b : (Fin 2 × Fin d) → ℝ≥0 → ReLDSpace d → ℝ}
    (hX : IsMultiItoProcess (reLDFiltration d r) (reLDBrownian d) (reLDMeasure d)
      (fun j ↦ (isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal j)
      X X₀ a b)
    (T : ℝ≥0)
    (hb_bi : ∀ j : Fin 2 × Fin d, BrownianIntegrable (reLDFiltration d r) (reLDMeasure d)
      (fun s ω ↦ if s ≤ T then Real.exp (s : ℝ) * b j s ω else 0))
    (ha_int : ∀ U : ℝ≥0, ∀ᵐ ω ∂reLDMeasure d,
      IntegrableOn (fun s : ℝ≥0 ↦ a s ω) (Set.Iic U) nnvolume) :
    ∀ᵐ ω ∂reLDMeasure d, ∀ t ≤ T,
      X t ω * Real.exp (t : ℝ) - X₀ ω =
        ∑ j : Fin 2 × Fin d,
          ((isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ if s ≤ T then Real.exp (s : ℝ) * b j s ω' else 0) t ω +
          ∫ s in Set.Iic t, Real.exp (s : ℝ) * (X s ω + a s ω) ∂nnvolume := by
  let hB := isFilteredIndepPreBrownian_reLD d r
  let P := reLDMeasure d; let ℱ := reLDFiltration d r
  have hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ reLDBrownian d k t ω) :=
    fun k ↦ .of_forall (continuous_reLDBrownian d k)
  let Y : ℝ≥0 → ReLDSpace d → ℝ := fun t _ ↦ Real.exp (t : ℝ)
  have hY_pred : IsStronglyPredictable ℱ Y := isStronglyPredictable_exp ℱ
  have ha_nat :
      ∀ᵐ ω ∂P, ∀ U : ℝ≥0, IntegrableOn (fun s : ℝ≥0 ↦ a s ω) (Set.Ioc 0 U) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ ha_int n] with ω hω U
    obtain ⟨n, hn⟩ := exists_nat_ge (U : ℝ)
    exact (hω n).mono_set
      (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr (by exact_mod_cast hn)))
  have hX_loc : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB b t ω + ∫ s in Set.Iic t, a s ω ∂nnvolume := by
    have hloc := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hX.brownianIntegrable_diff
    have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦ X₀ ω + multiLocalItoIntegral hB b t ω +
        ∫ s in Set.Iic t, a s ω ∂nnvolume) := by
      filter_upwards [hB.ae_continuous_multiLocalItoIntegral hc
          (fun j ↦ (hX.brownianIntegrable_diff j).locallyBrownianIntegrable),
        ha_nat] with ω hM haω
      refine (continuous_const.add hM).add
        ((continuous_integral_Ioc_of_forall_integrable haω).congr fun t ↦ ?_)
      rw [← Set.Icc_bot, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]; rfl
    have hae_t (t : ℝ≥0) : (fun ω ↦ X t ω) =ᵐ[P] fun ω ↦ X₀ ω + multiLocalItoIntegral hB b t ω +
        ∫ s in Set.Iic t, a s ω ∂nnvolume := by
      filter_upwards [hX.ae_eq t, hloc.ae_eq_eval t] with ω hXt hlt
      have heq_Ioc :
          (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) = ∫ s in Set.Iic t, a s ω ∂nnvolume := by
        rw [← Set.Icc_bot, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]; rfl
      rw [hXt, hlt, indepMultiIto_apply, heq_Ioc]; ring
    filter_upwards [(indist_iff_forall_ae_eq hX.ae_continuous_X hcont_rhs).mpr hae_t,
      hX.zero_ae_eq hc] with ω hω h0 t _; rw [h0, hω t]
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → ReLDSpace d → ℝ) :=
    brownianIntegrable_of_bound (H := 0) stronglyMeasurable_zero (K := 0) fun _ _ ↦ by simp
  have hY_loc : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + multiLocalItoIntegral hB 0 t ω + ∫ s in Set.Iic t, Y s ω ∂nnvolume := by
    have h0_loc :
        multiLocalItoIntegral hB (0 : (Fin 2 × Fin d) → ℝ≥0 → ReLDSpace d → ℝ) ≡ᵐ[P] 0 := by
      refine (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc fun _ ↦ h0_bi).trans ?_
      filter_upwards [ae_all_iff.mpr fun k ↦
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral_zero_indist (hc k)] with ω hω t
      simp only [indepMultiIto_apply, Pi.zero_apply]; exact Finset.sum_eq_zero fun k _ ↦ hω k t
    filter_upwards [h0_loc] with ω hω t _
    dsimp only [Y]; rw [hω t, Pi.zero_apply, exp_integral_Iic]; simp
  have hbY_int : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ Y s ω) (Set.Iic T) nnvolume :=
    .of_forall fun _ ↦ by
      rw [IntegrableOn, ← Set.Icc_bot]
      exact (Real.continuous_exp.comp NNReal.continuous_coe).continuousOn.integrableOn_Icc
  have hmul := hB.ito_mul_multiLocal hc hX.isStronglyPredictable_X hX.ae_continuous_X
    hY_pred (.of_forall fun _ ↦ Real.continuous_exp.comp NNReal.continuous_coe)
    (fun j ↦ (hX.brownianIntegrable_diff j).locallyBrownianIntegrable)
    (fun _ ↦ h0_bi.locallyBrownianIntegrable) (ha_int T) hbY_int hX_loc hY_loc
  let σM : (Fin 2 × Fin d) → ℝ≥0 → ReLDSpace d → ℝ := fun j s ω ↦ Real.exp (s : ℝ) * b j s ω
  have hσM_loc (j : Fin 2 × Fin d) : LocallyBrownianIntegrable ℱ P (σM j) :=
    ((hX.brownianIntegrable_diff j).locallyBrownianIntegrable).mul_continuous_predictable
      hY_pred (.of_forall fun _ ↦ Real.continuous_exp.comp NNReal.continuous_coe)
  rw [show (fun i s ω' ↦ X s ω' * (0 : ℝ≥0 → ReLDSpace d → ℝ) s ω' + Y s ω' * b i s ω') = σM by
    ext j s ω'; simp [σM, Y]] at hmul
  filter_upwards [hmul, hB.multiLocalItoIntegral_eq_indepMultiIto_on_Iic hc hσM_loc hb_bi,
    hX.zero_ae_eq hc] with ω hmulω hindω h0ω t ht
  have hIic : (∫ s in Set.Iic t, (X s ω * Y s ω + Y s ω * a s ω +
      ∑ j : Fin 2 × Fin d, b j s ω * (0 : ℝ≥0 → ReLDSpace d → ℝ) s ω) ∂nnvolume) =
      ∫ s in Set.Iic t, Real.exp (s : ℝ) * (X s ω + a s ω) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by simp [Y]; ring
  rw [show X t ω * Real.exp (t : ℝ) - X₀ ω = X t ω * Y t ω - X 0 ω * Y 0 ω by simp [Y, h0ω],
    hmulω t ht, hindω t ht, indepMultiIto_apply, hIic]

/-- Pathwise equality between `ibpPrim j` and the Itô integral $\int_0^t e^s \, dW^{(j)}_s$
simultaneously for all `t ≤ T`, `reLDMeasure d`-almost surely. -/
theorem ae_ibpPrim_eq_itoIntegral {d : ℕ} (r : ℝ) (j : Fin 2 × Fin d) (T : ℝ≥0) :
    ∀ᵐ ω ∂reLDMeasure d, ∀ t ≤ T,
      ibpPrim j t ω =
        ((isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s _ ↦ if s ≤ T then Real.exp (s : ℝ) else 0) t ω := by
  let hB := isFilteredIndepPreBrownian_reLD d r
  let P := reLDMeasure d; let ℱ := reLDFiltration d r; let hW := hB.coord_isFilteredPreBrownianReal
  have hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ reLDBrownian d k t ω) :=
    fun k ↦ .of_forall (continuous_reLDBrownian d k)
  let σB : (Fin 2 × Fin d) → ℝ≥0 → ReLDSpace d → ℝ := fun k _ _ ↦ if k = j then 1 else 0
  have hσB_bi (k : Fin 2 × Fin d) : BrownianIntegrable ℱ P (σB k) := by
    by_cases hkj : k = j
    · subst hkj; simpa [σB] using brownianIntegrable_of_bound (H := fun _ _ ↦ (1 : ℝ))
        stronglyMeasurable_const (K := 1) fun _ _ ↦ by norm_num
    · simpa [σB, hkj] using brownianIntegrable_of_bound (H := fun _ _ ↦ (0 : ℝ))
        stronglyMeasurable_zero (K := 0) fun _ _ ↦ by simp
  have hW_proc : IsMultiItoProcess ℱ (reLDBrownian d) P hW (reLDBrownian d j) 0 0 σB := by
    refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun t ↦
        (hB.2.2.1 j t).stronglyMeasurable) (continuous_reLDBrownian d j),
      hc j, fun t ↦ by
        simpa only [reLDBrownian_zero, sub_zero, one_mul] using
          (hW j).memLp_mul_sub (zero_le : (0 : ℝ≥0) ≤ t)
            (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] fun _ : ReLDSpace d ↦ (1 : ℝ))
            (memLp_const (1 : ℝ)),
      brownianIntegrable_of_bound (H := 0) stronglyMeasurable_zero (K := 0) fun _ _ ↦ by simp,
      hσB_bi, fun t ↦ ?_⟩
    have h0all : ∀ᵐ ω ∂P, ∀ k : Fin 2 × Fin d, k ≠ j → (hW k).itoIntegral (σB k) t ω = 0 :=
      ae_all_iff.mpr fun k ↦ if hk : k = j then .of_forall fun _ h ↦ absurd hk h else by
        rw [show σB k = 0 by ext s ω; simp [σB, hk]]
        exact (((hW k).itoIntegral_zero_indist (hc k)).ae_eq_eval t).mono fun _ hω _ ↦ hω
    filter_upwards [((hW j).itoIntegral_one_indist (hc j)).ae_eq_eval t, h0all] with ω h1ω h0ω
    simp only [Pi.zero_apply, integral_zero, zero_add]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ h0ω k hkj)
      fun hj ↦ absurd (Finset.mem_univ j) hj, show σB j = 1 by ext s ω; simp [σB]]
    exact h1ω.symm
  have hE_bi (k : Fin 2 × Fin d) : BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then Real.exp (s : ℝ) * σB k s ω else 0) := by
    by_cases hkj : k = j
    · subst hkj
      rw [show (fun s ω ↦ if s ≤ T then Real.exp (s : ℝ) * σB k s ω else 0) =
          fun s _ ↦ if s ≤ T then Real.exp (s : ℝ) else 0 by ext s ω; simp [σB]]
      exact brownianIntegrable_exp_ite_le ℱ P T
    · rw [show (fun s ω ↦ if s ≤ T then Real.exp (s : ℝ) * σB k s ω else 0) =
          fun _ _ ↦ (0 : ℝ) by ext s ω; simp [σB, hkj]]
      exact brownianIntegrable_of_bound (H := fun _ _ ↦ (0 : ℝ)) stronglyMeasurable_zero
        (K := 0) fun _ _ ↦ by simp
  have hzero_all : ∀ᵐ ω ∂P, ∀ k : Fin 2 × Fin d, k ≠ j → ∀ t,
      (hW k).itoIntegral (fun s ω' ↦ if s ≤ T then Real.exp (s : ℝ) * σB k s ω' else 0) t ω = 0 :=
    ae_all_iff.mpr fun k ↦ if hk : k = j then .of_forall fun _ h ↦ absurd hk h else by
      rw [show (fun s ω ↦ if s ≤ T then Real.exp (s : ℝ) * σB k s ω else 0) = 0 by
        ext s ω; simp [σB, hk]]
      exact ((hW k).itoIntegral_zero_indist (hc k)).mono fun ω hω _ t ↦ hω t
  filter_upwards [ae_exp_mul_multiItoProcess_eq r hW_proc T hE_bi
    fun _ ↦ .of_forall fun _ ↦ integrableOn_zero, hzero_all] with ω hω h0ω t ht
  have ht1 := hω t ht
  have hsum : ∑ k : Fin 2 × Fin d, (hW k).itoIntegral
      (fun s ω' ↦ if s ≤ T then Real.exp (s : ℝ) * σB k s ω' else 0) t ω =
      (hW j).itoIntegral (fun s _ ↦ if s ≤ T then Real.exp (s : ℝ) else 0) t ω := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ h0ω k hkj t) fun hj ↦ absurd (Finset.mem_univ j) hj]
    congr 1; ext s ω'; simp [σB]
  have hIic : (∫ s in Set.Iic t, Real.exp (s : ℝ) * (reLDBrownian d j s ω +
      (0 : ℝ≥0 → ReLDSpace d → ℝ) s ω) ∂nnvolume) =
      ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) * reLDBrownian d j s ω ∂nnvolume := by
    rw [← Set.Icc_bot, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp
  rw [Pi.zero_apply, sub_zero, hsum, hIic] at ht1
  rw [ibpPrim_def]; linarith

private lemma itoIntegral_sum_range_indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (f : ℕ → ℝ≥0 → Ω → ℝ)
    (hf : ∀ k, BrownianIntegrable ℱ P (f k)) (n : ℕ) :
    hW.itoIntegral (fun s ω ↦ ∑ k ∈ Finset.range n, f k s ω) ≡ᵐ[P]
      fun t ω ↦ ∑ k ∈ Finset.range n, hW.itoIntegral (f k) t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi (k : ℕ) : BrownianIntegrable ℱ P (fun s ω ↦ ∑ i ∈ Finset.range k, f i s ω) := by
    induction k with
    | zero =>
      exact brownianIntegrable_of_bound (ℱ := ℱ) (P := P) (H := fun _ _ ↦ (0 : ℝ))
        stronglyMeasurable_zero (K := 0) fun _ _ ↦ by simp
    | succ k ih =>
      rw [show (fun s ω ↦ ∑ i ∈ Finset.range (k + 1), f i s ω) =
          (fun s ω ↦ ∑ i ∈ Finset.range k, f i s ω) + f k by ext s ω; simp [Finset.sum_range_succ]]
      exact ih.add (hf k)
  induction n with
  | zero =>
    exact (hW.itoIntegral_zero_indist hc).trans (.of_forall fun ω t ↦ by simp)
  | succ n ih =>
    rw [show (fun s ω ↦ ∑ k ∈ Finset.range (n + 1), f k s ω) =
        (fun s ω ↦ ∑ k ∈ Finset.range n, f k s ω) + f n by ext s ω; simp [Finset.sum_range_succ]]
    refine ((hW.itoIntegral_add_indist hc (hbi n) (hf n)).trans
      (ih.add (.refl P (hW.itoIntegral (f n))))).trans (.of_forall fun ω t ↦ by
        simp [Finset.sum_range_succ])

private lemma contDiffColPred_exp_brownianIntegrable {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) (i j : Fin 2 × Fin d) :
    BrownianIntegrable (reLDFiltration d r) (reLDMeasure d)
      (fun s ω ↦ if s ≤ T then
        Real.exp (s : ℝ) * (contDiffColPred τ₁ τ₂ r β₀ j s ω).ofLp i else 0) := by
  let ℱ := reLDFiltration d r
  have hp : IsStronglyPredictable ℱ (fun s ω ↦
      Real.exp (s : ℝ) * (contDiffColPred τ₁ τ₂ r β₀ j s ω).ofLp i) :=
    (isStronglyPredictable_exp ℱ).mul
      ((isStronglyPredictable_euclidean_iff.mp
        (isStronglyPredictable_contDiffColPred τ₁ τ₂ r β₀ j)) i)
  refine brownianIntegrable_of_bound
    (by simpa only [WithTop.coe_le_coe] using hp.ite_le (isStoppingTime_const ℱ T))
    (K := Real.exp (T : ℝ) *
      max |(twoChainDiffCol d τ₁ τ₂ 0 j).ofLp i| |(twoChainDiffCol d τ₁ τ₂ 1 j).ofLp i|)
    fun s ω ↦ ?_
  split_ifs with hs
  · rw [abs_mul, Real.abs_exp]
    refine mul_le_mul (Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr hs)) ?_ (abs_nonneg _)
      (Real.exp_pos _).le
    rw [contDiffColPred_def]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  · rw [abs_zero]; positivity

private lemma indicator_switchJumpState_brownianIntegrable {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ}
    (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) (k : ℕ) (z : Fin 2) :
    BrownianIntegrable (reLDFiltration d r) (reLDMeasure d)
      (fun (s : ℝ≥0) (ω : ReLDSpace d) ↦
        if (reLDArrival r k ω : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
            (s : WithTop ℝ≥0) ≤ (reLDArrival r (k + 1) ω : WithTop ℝ≥0) ∧
            switchJumpState τ₁ τ₂ r β₀ k ω = z then
          if s ≤ T then Real.exp (s : ℝ) else 0
        else 0) := by
  let ℱ := reLDFiltration d r
  let P := reLDMeasure d
  let S (n : ℕ) : ReLDSpace d → WithTop ℝ≥0 := fun ω ↦ (reLDArrival r n ω : WithTop ℝ≥0)
  have hS_stop (n : ℕ) : IsStoppingTime ℱ (S n) := isStoppingTime_reLDArrival d hr n
  have hH := brownianIntegrable_exp_ite_le ℱ P T
  have hB_amb : MeasurableSet[⨆ t, ℱ t]
      {ω' : ReLDSpace d | switchJumpState τ₁ τ₂ r β₀ k ω' = z} := by
    rw [show {ω' : ReLDSpace d | switchJumpState τ₁ τ₂ r β₀ k ω' = z} =
        ⋃ n : ℕ, {ω' : ReLDSpace d | reLDArrival r k ω' ≤ n ∧
          switchJumpState τ₁ τ₂ r β₀ k ω' = z} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
      · intro hz; obtain ⟨n, hn⟩ := exists_nat_ge (reLDArrival r k ω : ℝ)
        exact ⟨n, by exact_mod_cast hn, hz⟩
      · rintro ⟨_, _, hz⟩; exact hz]
    exact MeasurableSet.iUnion fun n ↦ (le_iSup (fun t ↦ ℱ t) (n : ℝ≥0)) _
      (measurableSet_reLDArrival_le_switchJumpState τ₁ τ₂ hr β₀ k n z)
  have hB_stop : MeasurableSet[(hS_stop k).measurableSpace]
      {ω' : ReLDSpace d | switchJumpState τ₁ τ₂ r β₀ k ω' = z} :=
    ((hS_stop k).measurableSet _).mpr ⟨hB_amb, fun t ↦ by
      rw [show ({ω' : ReLDSpace d | switchJumpState τ₁ τ₂ r β₀ k ω' = z} ∩
            {ω : ReLDSpace d | S k ω ≤ (t : WithTop ℝ≥0)}) =
          {ω : ReLDSpace d | reLDArrival r k ω ≤ t ∧ switchJumpState τ₁ τ₂ r β₀ k ω = z} by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S, WithTop.coe_le_coe]
        exact and_comm]
      exact measurableSet_reLDArrival_le_switchJumpState τ₁ τ₂ hr β₀ k t z⟩
  have hset := (hS_stop k).measurableSet_predictable_Ioc_inter (hS_stop (k + 1)) hB_stop
  have hpred : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (ω : ReLDSpace d) ↦
      if S k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ S (k + 1) ω ∧
          switchJumpState τ₁ τ₂ r β₀ k ω = z then
        if s ≤ T then Real.exp (s : ℝ) else 0
      else 0) := by
    simpa only [IsStronglyPredictable, Function.uncurry_def, and_assoc, Set.mem_ofPred_eq] using
      StronglyMeasurable.ite hset hH.isStronglyPredictable stronglyMeasurable_const
  refine brownianIntegrable_of_bound hpred (K := Real.exp (T : ℝ)) fun s ω ↦ ?_
  split_ifs with hcond hsT
  · rw [Real.abs_exp]; exact Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr hsT)
  · rw [abs_zero]; exact (Real.exp_pos _).le
  · rw [abs_zero]; exact (Real.exp_pos _).le

private lemma kPiece_eq_add {d : ℕ} (τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (i j : Fin 2 × Fin d) (H : ℝ≥0 → ReLDSpace d → ℝ) :
    (fun (s : ℝ≥0) (ω : ReLDSpace d) ↦
      if (reLDArrival r k ω : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) ≤ (reLDArrival r (k + 1) ω : WithTop ℝ≥0) then
        (twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ k ω) j).ofLp i * H s ω else 0) =
      (fun (s : ℝ≥0) ω ↦ (twoChainDiffCol d τ₁ τ₂ 0 j).ofLp i *
        if (reLDArrival r k ω : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
            (s : WithTop ℝ≥0) ≤ (reLDArrival r (k + 1) ω : WithTop ℝ≥0) ∧
            switchJumpState τ₁ τ₂ r β₀ k ω = 0 then H s ω else 0) +
      (fun (s : ℝ≥0) ω ↦ (twoChainDiffCol d τ₁ τ₂ 1 j).ofLp i *
        if (reLDArrival r k ω : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
            (s : WithTop ℝ≥0) ≤ (reLDArrival r (k + 1) ω : WithTop ℝ≥0) ∧
            switchJumpState τ₁ τ₂ r β₀ k ω = 1 then H s ω else 0) := by
  ext s ω
  dsimp only [Pi.add_apply]
  by_cases h12 : (reLDArrival r k ω : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
      (s : WithTop ℝ≥0) ≤ (reLDArrival r (k + 1) ω : WithTop ℝ≥0)
  · simp only [h12, true_and, ite_true]
    by_cases hz : switchJumpState τ₁ τ₂ r β₀ k ω = 0
    · simp [hz]
    · have hz1 : switchJumpState τ₁ τ₂ r β₀ k ω = 1 := Fin.ext (by omega)
      simp [hz1]
  · simp only [← and_assoc, h12, false_and, ite_false, mul_zero, add_zero]

private lemma piece_itoIntegral_indist {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) (k : ℕ) (i j : Fin 2 × Fin d) :
    let hW := (isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal j
    let H : ℝ≥0 → ReLDSpace d → ℝ := fun s _ ↦ if s ≤ T then Real.exp (s : ℝ) else 0
    let K_piece : ℝ≥0 → ReLDSpace d → ℝ := fun s ω ↦
      if (reLDArrival r k ω : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) ≤ (reLDArrival r (k + 1) ω : WithTop ℝ≥0) then
        (twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ k ω) j).ofLp i * H s ω else 0
    hW.itoIntegral K_piece ≡ᵐ[reLDMeasure d] fun t ω ↦
      (twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ k ω) j).ofLp i *
        (hW.itoIntegral H (min t (reLDArrival r (k + 1) ω)) ω -
          hW.itoIntegral H (min t (reLDArrival r k ω)) ω) := by
  intro hW H K_piece
  let P := reLDMeasure d; let ℱ := reLDFiltration d r
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ reLDBrownian d j t ω) :=
    .of_forall (continuous_reLDBrownian d j)
  have hH : BrownianIntegrable ℱ P H := brownianIntegrable_exp_ite_le ℱ P T
  let S (n : ℕ) : ReLDSpace d → WithTop ℝ≥0 := fun ω ↦ (reLDArrival r n ω : WithTop ℝ≥0)
  let H_z (z : Fin 2) (s : ℝ≥0) (ω : ReLDSpace d) : ℝ :=
    if S k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ S (k + 1) ω ∧
        switchJumpState τ₁ τ₂ r β₀ k ω = z then H s ω else 0
  have hH_z_bi (z : Fin 2) : BrownianIntegrable ℱ P (H_z z) :=
    indicator_switchJumpState_brownianIntegrable τ₁ τ₂ hr β₀ T k z
  have hK_eq : K_piece = (fun s ω ↦ (twoChainDiffCol d τ₁ τ₂ 0 j).ofLp i * H_z 0 s ω) +
      (fun s ω ↦ (twoChainDiffCol d τ₁ τ₂ 1 j).ofLp i * H_z 1 s ω) :=
    kPiece_eq_add τ₁ τ₂ r β₀ k i j H
  have hind_z (z : Fin 2) : hW.itoIntegral (H_z z) ≡ᵐ[P] fun t ω ↦
      if switchJumpState τ₁ τ₂ r β₀ k ω = z then
        stoppedProcess (hW.itoIntegral H) (S (k + 1)) t ω -
          stoppedProcess (hW.itoIntegral H) (S k) t ω else 0 := by
    have h1 := itoIntegral_indicator_Ioc_stopping_indist hW hc hH
      (isStoppingTime_reLDArrival d hr k) (isStoppingTime_reLDArrival d hr (k + 1))
      (fun ω ↦ WithTop.coe_le_coe.mpr (monotone_reLDArrival r ω (Nat.le_succ k)))
      (B := fun ω ↦ switchJumpState τ₁ τ₂ r β₀ k ω = z) fun t ↦ by
        rw [show {ω : ReLDSpace d | switchJumpState τ₁ τ₂ r β₀ k ω = z ∧
              S k ω ≤ (t : WithTop ℝ≥0)} =
            {ω : ReLDSpace d | reLDArrival r k ω ≤ t ∧
              switchJumpState τ₁ τ₂ r β₀ k ω = z} by
          ext ω; simp only [Set.mem_ofPred_eq, S, WithTop.coe_le_coe]; exact and_comm]
        exact measurableSet_reLDArrival_le_switchJumpState τ₁ τ₂ hr β₀ k t z
    rwa [show (fun (s : ℝ≥0) ω ↦ if switchJumpState τ₁ τ₂ r β₀ k ω = z ∧
          S k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ S (k + 1) ω then H s ω else 0) =
        H_z z by ext s ω; dsimp only [H_z, S]; split_ifs <;> simp_all [and_comm]] at h1
  have hmul_z (z : Fin 2) :
      hW.itoIntegral (fun t ω ↦ (twoChainDiffCol d τ₁ τ₂ z j).ofLp i * H_z z t ω) ≡ᵐ[P]
        fun t ω ↦ (twoChainDiffCol d τ₁ τ₂ z j).ofLp i *
          (if switchJumpState τ₁ τ₂ r β₀ k ω = z then
            stoppedProcess (hW.itoIntegral H) (S (k + 1)) t ω -
              stoppedProcess (hW.itoIntegral H) (S k) t ω else 0) :=
    (hW.itoIntegral_const_mul_indist hc (hH_z_bi z)
      ((twoChainDiffCol d τ₁ τ₂ z j).ofLp i)).trans
      ((hind_z z).mono fun ω hω t ↦ by dsimp only; rw [hω t])
  rw [hK_eq]
  refine ((hW.itoIntegral_add_indist hc ((hH_z_bi 0).const_mul _)
    ((hH_z_bi 1).const_mul _)).trans ((hmul_z 0).add (hmul_z 1))).trans (.of_forall fun ω t ↦ ?_)
  dsimp only [Pi.add_apply, S]
  rw [stoppedProcess_coe, stoppedProcess_coe]
  by_cases hz : switchJumpState τ₁ τ₂ r β₀ k ω = 0
  · simp [hz]
  · have hz1 : switchJumpState τ₁ τ₂ r β₀ k ω = 1 := Fin.ext (by omega)
    simp [hz1]

private lemma stoppedProcess_sigmaE_sum_indist {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (m : ℕ) (T : ℝ≥0) (i j : Fin 2 × Fin d) :
    let hW := (isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal j
    let σE_T : ℝ≥0 → ReLDSpace d → ℝ := fun s ω ↦
      if s ≤ T then Real.exp (s : ℝ) * (contDiffColPred τ₁ τ₂ r β₀ j s ω).ofLp i else 0
    let K_piece : ℕ → ℝ≥0 → ReLDSpace d → ℝ := fun k s ω ↦
      if (reLDArrival r k ω : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) ≤ (reLDArrival r (k + 1) ω : WithTop ℝ≥0) then
        (twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ k ω) j).ofLp i *
          (if s ≤ T then Real.exp (s : ℝ) else 0) else 0
    stoppedProcess (hW.itoIntegral σE_T) (fun ω ↦ (reLDArrival r (m + 1) ω : WithTop ℝ≥0)) ≡ᵐ[
        reLDMeasure d]
      fun t ω ↦ ∑ k ∈ Finset.range (m + 1), hW.itoIntegral (K_piece k) t ω := by
  intro hW σE_T K_piece
  let P := reLDMeasure d; let ℱ := reLDFiltration d r
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ reLDBrownian d j t ω) :=
    .of_forall (continuous_reLDBrownian d j)
  let S (n : ℕ) : ReLDSpace d → WithTop ℝ≥0 := fun ω ↦ (reLDArrival r n ω : WithTop ℝ≥0)
  have hσE := contDiffColPred_exp_brownianIntegrable τ₁ τ₂ r β₀ T i j
  have hK_bi (k : ℕ) : BrownianIntegrable ℱ P (K_piece k) := by
    let H_z (z : Fin 2) (s : ℝ≥0) (ω : ReLDSpace d) : ℝ :=
      if S k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ S (k + 1) ω ∧
          switchJumpState τ₁ τ₂ r β₀ k ω = z then
        if s ≤ T then Real.exp (s : ℝ) else 0
      else 0
    have hH_z (z : Fin 2) := indicator_switchJumpState_brownianIntegrable τ₁ τ₂ hr β₀ T k z
    have hK_eq : K_piece k = (fun s ω ↦ (twoChainDiffCol d τ₁ τ₂ 0 j).ofLp i * H_z 0 s ω) +
        (fun s ω ↦ (twoChainDiffCol d τ₁ τ₂ 1 j).ofLp i * H_z 1 s ω) :=
      kPiece_eq_add τ₁ τ₂ r β₀ k i j (fun s _ ↦ if s ≤ T then Real.exp (s : ℝ) else 0)
    rw [hK_eq]
    exact ((hH_z 0).const_mul _).add ((hH_z 1).const_mul _)
  let K_sum : ℝ≥0 → ReLDSpace d → ℝ := fun s ω ↦ ∑ k ∈ Finset.range (m + 1), K_piece k s ω
  have hK_sum_pred : IsStronglyPredictable ℱ K_sum := by
    simpa only [IsStronglyPredictable, Function.uncurry_def, K_sum] using
      Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ (hK_bi k).isStronglyPredictable
  have hcongr :=
    hW.itoIntegral_congr_indist hc (hσE.ite_le (isStoppingTime_reLDArrival d hr (m + 1)))
      hK_sum_pred fun U ↦ by
    have hnull : ((timeMeasure U).prod P) ({0} ×ˢ (Set.univ : Set (ReLDSpace d))) = 0 := by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull,
      Measure.quasiMeasurePreserving_snd.ae (contDiffColPred_ae_eq τ₁ τ₂ r β₀)] with ⟨s, ω⟩ hs hω
    have hs0 : 0 < s := pos_iff_ne_zero.mpr fun h0 ↦ hs ⟨h0, trivial⟩
    change (if (s : WithTop ℝ≥0) ≤ S (m + 1) ω then σE_T s ω else 0) = K_sum s ω
    dsimp only [σE_T, K_sum]
    by_cases hle : (s : WithTop ℝ≥0) ≤ S (m + 1) ω
    · have hs_le : s ≤ reLDArrival r (m + 1) ω := WithTop.coe_le_coe.mp hle
      have hex : ∃ n : ℕ, s ≤ reLDArrival r (n + 1) ω := ⟨m, hs_le⟩
      let k0 := Nat.find hex
      obtain ⟨hk0_lt, hk0_rhs⟩ := natFind_arrival_spec_Ioc hs0 hex
      have hstate : contSwitchState τ₁ τ₂ r β₀ s ω = switchJumpState τ₁ τ₂ r β₀ k0 ω :=
        contSwitchState_eq_of_mem_Ioc τ₁ τ₂ hr β₀ hk0_lt hk0_rhs
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, Finset.sum_eq_single k0]
      · have hk0_cond : S k0 ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ S (k0 + 1) ω :=
          ⟨WithTop.coe_lt_coe.mpr hk0_lt, WithTop.coe_le_coe.mpr hk0_rhs⟩
        dsimp only [K_piece]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0_cond h, hω s j, hstate]
        split_ifs with hsT <;> [ring; simp]
      · intro k _ hkne
        have hnot : ¬ (S k ω < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ S (k + 1) ω) := by
          rintro ⟨h1, h2⟩
          exact hkne (natFind_arrival_eq_of_mem_Ioc (WithTop.coe_lt_coe.mp h1)
            (WithTop.coe_le_coe.mp h2) ▸ rfl)
        dsimp only [K_piece]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_le hs_le))) hmem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, Finset.sum_eq_zero]
      intro k hk
      have hle_k : S (k + 1) ω ≤ S (m + 1) ω := WithTop.coe_le_coe.mpr (monotone_reLDArrival r ω
        (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
      dsimp only [K_piece]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h.2.trans hle_k) hle
  exact (hW.stoppedProcess_itoIntegral_indist hc hσE
    (isStoppingTime_reLDArrival d hr (m + 1))).trans
    (hcongr.trans (itoIntegral_sum_range_indist hW hc K_piece hK_bi (m + 1)))

private lemma contSwitchingBeta_eq_ouPathSeq_coord_ae {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (m : ℕ) (T : ℝ≥0) (i : Fin 2 × Fin d) :
    ∀ᵐ ω ∂reLDMeasure d, ∀ t ≤ min T (reLDArrival r (m + 1) ω),
      (contSwitchingBeta τ₁ τ₂ r β₀ t ω).ofLp i = (ouPathSeq τ₁ τ₂ r β₀ m t ω).ofLp i := by
  let P := reLDMeasure d; let ℱ := reLDFiltration d r
  let hW := (isFilteredIndepPreBrownian_reLD d r).coord_isFilteredPreBrownianReal
  let X := contSwitchingBeta τ₁ τ₂ r β₀
  have hX_proc := (isVectorMultiItoProcess_contSwitchingBeta τ₁ τ₂ r β₀).coord i
  have hX_simp : IsMultiItoProcess ℱ (reLDBrownian d) P hW (fun t ω ↦ (X t ω).ofLp i)
      (fun _ ↦ β₀.ofLp i) (fun t ω ↦ -(X t ω).ofLp i)
      (fun j s ω ↦ (contDiffColPred τ₁ τ₂ r β₀ j s ω).ofLp i) := by
    rwa [show (fun s ω ↦ (twoChainDrift (harmonicEnergy d) (X s ω)).ofLp i) =
        fun t ω ↦ -(X t ω).ofLp i by ext s ω; simp [twoChainDrift_harmonicEnergy]] at hX_proc
  have hmul := ae_exp_mul_multiItoProcess_eq r hX_simp T
    (fun j ↦ contDiffColPred_exp_brownianIntegrable τ₁ τ₂ r β₀ T i j)
    fun _ ↦ by
      filter_upwards [hX_proc.ae_continuous_X] with ω hcX
      rw [IntegrableOn, ← Set.Icc_bot]; exact hcX.neg.continuousOn.integrableOn_Icc
  filter_upwards [hmul, ae_all_iff.mpr fun j ↦ stoppedProcess_sigmaE_sum_indist τ₁ τ₂ hr β₀ m T i j,
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ piece_itoIntegral_indist τ₁ τ₂ hr β₀ T k i j,
    ae_all_iff.mpr fun j ↦ ae_ibpPrim_eq_itoIntegral r j T] with
    ω hmulω hstopω hpieceω hibpω t ht
  have htT : t ≤ T := ht.trans (min_le_left _ _)
  have htS : t ≤ reLDArrival r (m + 1) ω := ht.trans (min_le_right _ _)
  have h1 := hmulω t htT
  rw [show (∫ s in Set.Iic t, Real.exp (s : ℝ) * ((X s ω).ofLp i + -(X s ω).ofLp i) ∂nnvolume) =
    0 by simp, add_zero] at h1
  have hsum_j : ∑ j : Fin 2 × Fin d, (hW j).itoIntegral (fun s ω' ↦ if s ≤ T then
        Real.exp (s : ℝ) * (contDiffColPred τ₁ τ₂ r β₀ j s ω').ofLp i else 0) t ω =
      ∑ k ∈ Finset.range (m + 1), ∑ j : Fin 2 × Fin d,
        (ibpPrim j (if k < m then min t (reLDArrival r (k + 1) ω) else t) ω -
          ibpPrim j (min t (reLDArrival r k ω)) ω) *
            (twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ k ω) j).ofLp i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hst := hstopω j t
    rw [stoppedProcess_eq_of_le (τ := fun ω' ↦ (reLDArrival r (m + 1) ω' : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr htS)] at hst
    rw [hst]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hpieceω j k t]
    have hb_eq : (if k < m then min t (reLDArrival r (k + 1) ω) else t) =
        min t (reLDArrival r (k + 1) ω) := by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with hlt | rfl
      · simp [hlt]
      · simp [min_eq_left htS]
    rw [hb_eq, hibpω j (min t (reLDArrival r (k + 1) ω)) ((min_le_left _ _).trans htT),
      hibpω j (min t (reLDArrival r k ω)) ((min_le_left _ _).trans htT)]
    ring
  rw [hsum_j] at h1
  have hexp_mul := congrArg (fun x ↦ Real.exp (-(t : ℝ)) * x) h1
  have hL : Real.exp (-(t : ℝ)) * ((X t ω).ofLp i * Real.exp (t : ℝ) - β₀.ofLp i) =
      (X t ω).ofLp i - Real.exp (-(t : ℝ)) * β₀.ofLp i := by
    rw [mul_sub, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hL, sub_eq_iff_eq_add', add_comm, ← mul_add, mul_add] at hexp_mul
  rw [ouPathSeq_def, ouPathFromState_def]
  simpa [X, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sum, smul_eq_mul, add_comm]
    using hexp_mul

/-- On any compact horizon `[0, T]` and up to the `(m + 1)`-st Poisson arrival
`reLDArrival r (m + 1) ω`, `contSwitchingBeta` agrees `reLDMeasure d`-almost surely simultaneously
at all `t ≤ min T (reLDArrival r (m + 1) ω)` with `ouPathSeq τ₁ τ₂ r β₀ m`. -/
theorem contSwitchingBeta_eq_ouPathSeq_ae {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (m : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂reLDMeasure d, ∀ t ≤ min T (reLDArrival r (m + 1) ω),
      contSwitchingBeta τ₁ τ₂ r β₀ t ω = ouPathSeq τ₁ τ₂ r β₀ m t ω := by
  filter_upwards [ae_all_iff.mpr (contSwitchingBeta_eq_ouPathSeq_coord_ae τ₁ τ₂ hr β₀ m T)]
    with ω hω t ht
  exact WithLp.ofLp_injective 2 (funext fun i ↦ hω i t ht)

/-- Before the third Poisson clock jump `reLDArrival r 3 ω`, `contSwitchingBeta` agrees
`reLDMeasure d`-almost surely simultaneously at all `t ≤ min T (reLDArrival r 3 ω)` with the
pathwise IBP trajectory `ouPath`. -/
theorem contSwitchingBeta_eq_ouPath_ae_on_noThirdJump {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ}
    (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) :
    ∀ᵐ ω ∂reLDMeasure d, ∀ t ≤ min T (reLDArrival r 3 ω),
      contSwitchingBeta τ₁ τ₂ r β₀ t ω = ouPath τ₁ τ₂ r β₀ t ω := by
  filter_upwards [contSwitchingBeta_eq_ouPathSeq_ae τ₁ τ₂ hr β₀ 0 T,
    contSwitchingBeta_eq_ouPathSeq_ae τ₁ τ₂ hr β₀ 1 T,
    contSwitchingBeta_eq_ouPathSeq_ae τ₁ τ₂ hr β₀ 2 T] with ω h0ω h1ω h2ω t ht
  by_cases ht0 : t = 0
  · subst ht0
    simpa [ouPathSeq_def, ouPathFromState_def] using h0ω 0 zero_le
  · have htT : t ≤ T := ht.trans (min_le_left _ _)
    have ht3 : t ≤ reLDArrival r 3 ω := ht.trans (min_le_right _ _)
    have hex : ∃ n : ℕ, t ≤ reLDArrival r (n + 1) ω := ⟨2, ht3⟩
    have hfind_le : Nat.find hex ≤ 2 := Nat.find_le ht3
    have ht_find : t ≤ min T (reLDArrival r (Nat.find hex + 1) ω) :=
      le_min htT (Nat.find_spec hex)
    rw [ouPath_eq_of_pos_le τ₁ τ₂ hr β₀ (pos_iff_ne_zero.mpr ht0) hex]
    rcases (by omega : Nat.find hex = 0 ∨ Nat.find hex = 1 ∨ Nat.find hex = 2) with h | h | h
    · rw [h] at ht_find ⊢; exact h0ω t ht_find
    · rw [h] at ht_find ⊢; exact h1ω t ht_find
    · rw [h] at ht_find ⊢; exact h2ω t ht_find

end PathwiseEquivalence

end

end

end Papers.arxiv_2107_06330
