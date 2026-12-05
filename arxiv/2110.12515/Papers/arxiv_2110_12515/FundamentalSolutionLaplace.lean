module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12515.Defs
public import Papers.arxiv_2110_12515.ResolventAndConvolution
public import Papers.arxiv_2110_12515.FundamentalSolution
public import TauCeti.Analysis.Semigroups.Group.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Laplace Transform, Commuting Cases, and Erratum 1 Disproofs (Section 3)

This module formalizes the remaining fundamental-solution results of Section 3 of Huseynov and
Mahmudov (`arXiv:2110.12515`) under standard Lean axioms:
- **Complex Laplace transform (Eqs. (14)–(16) and Theorem 5, Part 2)**: `dysonTerm_laplace_eq` and
  `dysonSeries_laplace_eq_resolvent`.
- **Commuting $C_0$-semigroups and $C_0$-groups (Theorem 8, Corollaries 9–10)**:
  `dysonTerm_of_commute`, `corollary9_commuting_semigroup`, `theorem8_commuting_group`, and
  `corollary10_commuting_group_piecewise`.
- **Erratum 1 disproofs**: `erratum_theorem5_not_continuous_at_zero` and
  `erratum_theorem5_not_differentiable_at_tau`, refuting the literal claim in Theorem 5 of strong
  continuity on $[-\tau, \infty)$ and two-sided continuous differentiability on $[0, \infty)$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2110_12515

/-- For `0 < τ` and any `t : ℝ`, there exists `N : ℕ` with `t < (N + 1) * τ`. -/
private theorem exists_nat_lt_succ_mul {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∃ N : ℕ, t < ((N + 1 : ℕ) : ℝ) * τ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t / τ)
  have h1 : t < (N : ℝ) * τ := (div_lt_iff₀ hτ).mp hN
  have h2 : (N : ℝ) * τ ≤ ((N + 1 : ℕ) : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ.le
  exact ⟨N, by linarith⟩

/-! ## Section 4: Complex Laplace Transform of `dysonSeries` (Eqs. (14)–(16) & Theorem 5 Part 2) -/

section LaplaceTransform

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Exponential norm bound for `dysonTerm` on all `t ≥ 0` in a complex Banach space. -/
private theorem norm_dysonTerm_le_exp_of_nonneg
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ ω M : ℝ} (hτ : 0 < τ) (hb : T.HasGrowthBound ω M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dysonTerm T A₁ τ n t‖ ≤ M * Real.exp ((ω + M * ‖A₁‖ * Real.exp (-ω * τ)) * t) := by
  set c : ℝ := M * ‖A₁‖ * Real.exp (-ω * τ)
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hc : 0 ≤ c := by positivity
  by_cases hn : (n : ℝ) * τ ≤ t
  · have hsub_le : t - (n : ℝ) * τ ≤ t := sub_le_self t (mul_nonneg (Nat.cast_nonneg n) hτ.le)
    have hterm_le : c ^ n * ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) ≤ Real.exp (c * t) := by
      calc c ^ n * ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ))
          ≤ c ^ n * (t ^ n / (n.factorial : ℝ)) := by gcongr
        _ = (c * t) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring
        _ ≤ ∑ k ∈ Finset.range (n + 1), (c * t) ^ k / (k.factorial : ℝ) :=
            Finset.single_le_sum (f := fun k => (c * t) ^ k / (k.factorial : ℝ))
              (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
        _ ≤ Real.exp (c * t) := Real.sum_le_exp_of_nonneg (mul_nonneg hc ht) (n + 1)
    calc ‖dysonTerm T A₁ τ n t‖
        ≤ M * c ^ n * ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (ω * t) :=
          norm_dysonTerm_le T A₁ hτ hb n hn
      _ = M * Real.exp (ω * t) * (c ^ n * ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ))) := by ring
      _ ≤ M * Real.exp (ω * t) * Real.exp (c * t) := by gcongr
      _ = M * Real.exp ((ω + c) * t) := by rw [mul_assoc, ← Real.exp_add, add_mul]
  · push Not at hn; rw [dysonTerm_of_lt T A₁ hτ n hn, norm_zero]; positivity

/-- Laplace transform integrand of `dysonTerm` is integrable on `(0, ∞)`. -/
private theorem integrableOn_laplace_dysonTerm
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℂ] X)
    {τ ω M : ℝ} (hτ : 0 < τ) (hb : T.HasGrowthBound ω M) {lam₀ : ℂ}
    (hlam : ω + M * ‖A₁‖ * Real.exp (-ω * τ) < lam₀.re) (n : ℕ) (x : X) :
    IntegrableOn
      (fun t : ℝ => Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T (A₁.restrictScalars ℝ) τ n t x)
      (Set.Ioi 0) volume := by
  set c : ℝ := M * ‖A₁‖ * Real.exp (-ω * τ)
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hA1_norm : ‖A₁.restrictScalars ℝ‖ = ‖A₁‖ := ContinuousLinearMap.norm_restrictScalars A₁
  have hdom : IntegrableOn (fun t : ℝ => (M * ‖x‖) * Real.exp ((-(lam₀.re - (ω + c))) * t))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(lam₀.re - (ω + c)) < 0) 0).const_mul (M * ‖x‖)
  have hcont : ContinuousOn
      (fun t : ℝ => Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T (A₁.restrictScalars ℝ) τ n t x)
      (Set.Ioi 0) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).continuousOn
      ).smul ((continuousOn_dysonTerm_apply_Ici_zero T (A₁.restrictScalars ℝ) hτ n x).mono
        Set.Ioi_subset_Ici_self)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  rw [norm_smul, Complex.norm_exp, show (-(lam₀ * (t : ℂ))).re = -(lam₀.re * t) by
    simp [Complex.mul_re]]
  calc Real.exp (-(lam₀.re * t)) * ‖dysonTerm T (A₁.restrictScalars ℝ) τ n t x‖
      ≤ Real.exp (-(lam₀.re * t)) * (‖dysonTerm T (A₁.restrictScalars ℝ) τ n t‖ * ‖x‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp (-(lam₀.re * t)) * (M * Real.exp ((ω + c) * t) * ‖x‖) := by
        gcongr
        simpa [hA1_norm, c] using norm_dysonTerm_le_exp_of_nonneg T (A₁.restrictScalars ℝ) hτ hb n
          ht.le
    _ = (M * ‖x‖) * (Real.exp (-(lam₀.re * t)) * Real.exp ((ω + c) * t)) := by ring
    _ = (M * ‖x‖) * Real.exp ((-(lam₀.re - (ω + c))) * t) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Integrability and shift invariance of `t ↦ C * exp (-α * (t - s))` on `Ioi s`. -/
private theorem integrableOn_exp_sub_Ioi {α C s : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => C * Real.exp (-α * (t - s))) (Set.Ioi s) volume ∧
    ∫ t in Set.Ioi s, C * Real.exp (-α * (t - s)) =
      C * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-α * u) := by
  have heq : ∀ t : ℝ, C * Real.exp (-α * (t - s)) = (C * Real.exp (α * s)) * Real.exp (-α * t) :=
    fun t => by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ⟨by simp_rw [heq]; exact (integrableOn_exp_mul_Ioi (by linarith) s).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_right_eq_self _ s]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : s < u + s)),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hu), add_sub_cancel_right]
  · rw [Set.indicator_of_notMem (show u + s ∉ Set.Ioi s by simpa [Set.mem_Ioi] using hu),
      Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]

/-- Laplace transform of the `n`-th delayed Dyson–Phillips iterate: `∫₀^∞ exp(-λ₀ t) S_n(t, nτ)
x dt = exp(-n λ₀ τ) R(λ₀; A₀) (A₁ R(λ₀; A₀))^n x`. -/
theorem dysonTerm_laplace_eq
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hT : T.IsComplexLinear)
    (A₁ : X →L[ℂ] X) {τ ω M : ℝ} (hτ : 0 < τ) (hb : T.HasGrowthBound ω M)
    {lam₀ : ℂ} (hlam : ω + M * ‖A₁‖ * Real.exp (-ω * τ) < lam₀.re) (n : ℕ) (x : X) :
    ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T (A₁.restrictScalars ℝ) τ n t x =
      Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) •
        (LinearPMap.resolvent (T.complexGenerator hT) lam₀ *
          (A₁ * LinearPMap.resolvent (T.complexGenerator hT) lam₀) ^ n) x := by
  set A₁' : X →L[ℝ] X := A₁.restrictScalars ℝ
  set R : X →L[ℂ] X := LinearPMap.resolvent (T.complexGenerator hT) lam₀
  set c : ℝ := M * ‖A₁‖ * Real.exp (-ω * τ)
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hc0 : 0 ≤ c := by positivity
  have hlam_ω : ω < lam₀.re := by linarith
  have hA1_norm : ‖A₁'‖ = ‖A₁‖ := ContinuousLinearMap.norm_restrictScalars A₁
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, neg_zero, Complex.exp_zero, pow_zero, mul_one, one_smul]
    rw [T.resolvent_complexGenerator_apply hT hb hlam_ω x]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [dysonTerm_zero_of_nonneg T A₁' hτ ht.le]
  | succ n ih =>
    set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hτ.le
    have htau_le : τ ≤ a := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hrestrict_a :
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ (n + 1) t x =
        ∫ t in Set.Ioi a, Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ (n + 1) t x := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
      filter_upwards [hne] with t hne
      by_cases h1 : a < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h1),
          Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_le_of_lt ha0 h1))]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi a from h1)]
        by_cases h0 : 0 < t
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h0),
            dysonTerm_of_lt T A₁' hτ (n + 1) (lt_of_le_of_ne (not_lt.mp h1) hne),
            zero_apply, smul_zero]
        · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from h0)]
    rw [hrestrict_a]
    set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
    set H : ℝ × ℝ → X := fun p =>
      Complex.exp (-(lam₀ * ((p.1 - p.2 : ℝ) : ℂ))) • T.realOperator (p.1 - p.2)
        (A₁ (Complex.exp (-(lam₀ * (p.2 : ℂ))) • dysonTerm T A₁' τ n (p.2 - τ) x))
    set μ : Measure ℝ := volume.restrict (Set.Ioi a)
    have hH_cont : ContinuousOn H (Set.Ioi a ×ˢ Set.Ioi a) :=
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_snd))).neg).continuousOn
      ).smul (T.continuousOn_realOperator_apply (continuousOn_fst.sub continuousOn_snd)
        (A₁.continuous.comp_continuousOn
          (((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_snd)).neg).continuousOn).smul
            ((continuousOn_dysonTerm_apply_Ici T A₁' hτ n x).comp
              (continuousOn_snd.sub continuousOn_const) fun p hp => by
                have hp2 : a < p.2 := hp.2; change (n : ℝ) * τ ≤ p.2 - τ
                simp only [a, Nat.cast_add, Nat.cast_one] at hp2; linarith))))
    have hH_int : Integrable (Function.uncurry fun t s => S.indicator H (t, s)) (μ.prod μ) := by
      have hmeas : AEStronglyMeasurable (S.indicator H) (μ.prod μ) := by
        rw [Measure.prod_restrict]
        exact (hH_cont.aestronglyMeasurable
          (measurableSet_Ioi.prod measurableSet_Ioi)).indicator hS_meas
      change Integrable (S.indicator H) (μ.prod μ)
      rw [MeasureTheory.integrable_prod_iff' hmeas]
      set C₀ : ℝ := M * ‖A₁‖ * M * ‖x‖ * Real.exp (-((ω + c) * τ))
      have hC0 : 0 ≤ C₀ := by positivity
      have hbound : ∀ t s, a < s → s < t →
          ‖H (t, s)‖ ≤ (C₀ * Real.exp (-(lam₀.re - (ω + c)) * s)) *
            Real.exp (-(lam₀.re - ω) * (t - s)) := by
        intro t s hs hst
        have hre1 : (-(lam₀ * ((t - s : ℝ) : ℂ))).re = -(lam₀.re * (t - s)) := by
          simp [Complex.mul_re]
        have hre2 : (-(lam₀ * (s : ℂ))).re = -(lam₀.re * s) := by simp [Complex.mul_re]
        have hnorm1 : ‖H (t, s)‖ ≤ Real.exp (-(lam₀.re * (t - s))) *
            (‖T.realOperator (t - s)‖ * (‖A₁‖ * (Real.exp (-(lam₀.re * s)) *
              (‖dysonTerm T A₁' τ n (s - τ)‖ * ‖x‖)))) := by
          simp only [H, norm_smul, Complex.norm_exp, hre1]
          gcongr
          calc ‖T.realOperator (t - s) (A₁ (Complex.exp (-(lam₀ * (s : ℂ))) •
                  dysonTerm T A₁' τ n (s - τ) x))‖
              ≤ ‖T.realOperator (t - s)‖ *
                  ‖A₁ (Complex.exp (-(lam₀ * (s : ℂ))) • dysonTerm T A₁' τ n (s - τ) x)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖T.realOperator (t - s)‖ * (‖A₁‖ * ‖Complex.exp (-(lam₀ * (s : ℂ))) •
                  dysonTerm T A₁' τ n (s - τ) x‖) := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ _ := by
                rw [norm_smul, Complex.norm_exp, hre2]
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
        calc ‖H (t, s)‖
            ≤ Real.exp (-(lam₀.re * (t - s))) * ((M * Real.exp (ω * (t - s))) * (‖A₁‖ *
                (Real.exp (-(lam₀.re * s)) * ((M * Real.exp ((ω + c) * (s - τ))) * ‖x‖)))) := by
              refine hnorm1.trans ?_; gcongr
              · exact hb.bound (t - s) (sub_nonneg.mpr hst.le)
              · simpa [hA1_norm, c] using
                  norm_dysonTerm_le_exp_of_nonneg T A₁' hτ hb n (by linarith)
          _ = M * ‖A₁‖ * M * ‖x‖ * (Real.exp (-(lam₀.re * s)) * Real.exp ((ω + c) * (s - τ))) *
                (Real.exp (-(lam₀.re * (t - s))) * Real.exp (ω * (t - s))) := by ring
          _ = (C₀ * Real.exp (-(lam₀.re - (ω + c)) * s)) *
                Real.exp (-(lam₀.re - ω) * (t - s)) := by
              rw [show Real.exp (-(lam₀.re * (t - s))) * Real.exp (ω * (t - s)) =
                    Real.exp (-(lam₀.re - ω) * (t - s)) by rw [← Real.exp_add]; congr 1; ring,
                  show Real.exp (-(lam₀.re * s)) * Real.exp ((ω + c) * (s - τ)) =
                    Real.exp (-((ω + c) * τ)) * Real.exp (-(lam₀.re - (ω + c)) * s) by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
              simp only [C₀]; ring
      have hslice_int : ∀ s ∈ Set.Ioi a,
          Integrable (fun t => S.indicator H (t, s)) μ ∧
          ∫ t, ‖S.indicator H (t, s)‖ ∂μ ≤
            (C₀ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(lam₀.re - ω) * u)) *
              Real.exp (-(lam₀.re - (ω + c)) * s) := by
        intro s hs
        obtain ⟨hdom_t, hdom_eq⟩ := integrableOn_exp_sub_Ioi (s := s)
          (C := C₀ * Real.exp (-(lam₀.re - (ω + c)) * s)) (sub_pos.mpr hlam_ω)
        have hdom_a : Integrable (fun t => (Set.Ioi s).indicator
            (fun t => (C₀ * Real.exp (-(lam₀.re - (ω + c)) * s)) *
              Real.exp (-(lam₀.re - ω) * (t - s))) t) μ :=
          ((integrable_indicator_iff measurableSet_Ioi).mpr hdom_t).mono_measure
            Measure.restrict_le_self
        have hmeas_t : AEStronglyMeasurable (fun t => S.indicator H (t, s)) μ := by
          refine (((hH_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun t ht => ⟨ht, hs⟩).aestronglyMeasurable measurableSet_Ioi).indicator
              (measurableSet_Ioi (a := s))).congr (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          by_cases hst : s < t
          · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hst),
              Set.indicator_of_mem (show (t, s) ∈ S from hst)]; rfl
          · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi s from hst),
              Set.indicator_of_notMem (show (t, s) ∉ S from hst)]
        have hle_ae : ∀ᵐ t ∂μ, ‖S.indicator H (t, s)‖ ≤ (Set.Ioi s).indicator
            (fun t => (C₀ * Real.exp (-(lam₀.re - (ω + c)) * s)) *
              Real.exp (-(lam₀.re - ω) * (t - s))) t := by
          filter_upwards with t
          by_cases hst : s < t
          · rw [Set.indicator_of_mem (show (t, s) ∈ S from hst),
              Set.indicator_of_mem (Set.mem_Ioi.mpr hst)]; exact hbound t s hs hst
          · rw [Set.indicator_of_notMem (show (t, s) ∉ S from hst),
              Set.indicator_of_notMem (show t ∉ Set.Ioi s from hst), norm_zero]
        have hint_t := hdom_a.mono' hmeas_t hle_ae
        refine ⟨hint_t, (integral_mono_ae hint_t.norm hdom_a hle_ae).trans_eq ?_⟩
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
          Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hs.out.le), hdom_eq]; ring
      refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using
          (hslice_int s hs).1, ?_⟩
      have hdom_s : Integrable
          (fun s => (C₀ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(lam₀.re - ω) * u)) *
            Real.exp (-(lam₀.re - (ω + c)) * s)) μ :=
        (integrableOn_exp_mul_Ioi (by linarith : -(lam₀.re - (ω + c)) < 0) a).const_mul _
      have hmeas_s : AEStronglyMeasurable (fun s => ∫ t, ‖S.indicator H (t, s)‖ ∂μ) μ :=
        (hmeas.norm.comp_quasiMeasurePreserving (Measure.measurePreserving_swap
          (μ := μ) (ν := μ)).quasiMeasurePreserving).integral_prod_right'
      refine hdom_s.mono' hmeas_s ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hslice_int s hs).2
    have hLHS : ∫ t in Set.Ioi a,
          Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ (n + 1) t x =
        ∫ t, ∫ s, S.indicator H (t, s) ∂μ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [dysonTerm_succ_apply T A₁' hτ n ht.out.le x,
        intervalIntegral.integral_of_le ht.out.le, ← integral_smul,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
      filter_upwards [hne] with s hne
      by_cases h1 : s ∈ Set.Ioc a t
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_Ioi.mpr h1.1),
          Set.indicator_of_mem (show (t, s) ∈ S from lt_of_le_of_ne h1.2 hne)]
        simp only [H]; rw [map_smul, hT.realOperator_map_smul, smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : a < s
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h2),
            Set.indicator_of_notMem (show (t, s) ∉ S from fun h => h1 ⟨h2, h.le⟩)]
        · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi a from h2)]
    rw [hLHS, MeasureTheory.integral_integral_swap hH_int]
    have hinner : ∀ s ∈ Set.Ioi a,
        ∫ t, S.indicator H (t, s) ∂μ =
          (R * A₁) (Complex.exp (-(lam₀ * (s : ℂ))) • dysonTerm T A₁' τ n (s - τ) x) := by
      intro s hs
      set y : X := A₁ (Complex.exp (-(lam₀ * (s : ℂ))) • dysonTerm T A₁' τ n (s - τ) x)
      rw [mul_apply_eq_comp, T.resolvent_complexGenerator_apply hT hb hlam_ω y,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_add_right_eq_self _ s]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith [hs.out] : a < u + s)),
          Set.indicator_of_mem (show (u + s, s) ∈ S by change s < u + s; linarith),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
        simp only [H, add_sub_cancel_right, y]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]
        by_cases h2 : a < u + s
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h2),
            Set.indicator_of_notMem (show (u + s, s) ∉ S by change ¬ s < u + s; linarith)]
        · rw [Set.indicator_of_notMem (show u + s ∉ Set.Ioi a from h2)]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    have hint_s : IntegrableOn
        (fun s : ℝ => Complex.exp (-(lam₀ * (s : ℂ))) • dysonTerm T A₁' τ n (s - τ) x)
        (Set.Ioi a) volume := by
      have hsh : IntegrableOn
          (fun s : ℝ => Complex.exp (-(lam₀ * ((s - τ : ℝ) : ℂ))) •
            dysonTerm T A₁' τ n (s - τ) x) (Set.Ioi τ) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        have h0 := (integrable_indicator_iff measurableSet_Ioi).mpr
          (integrableOn_laplace_dysonTerm T A₁ hτ hb hlam n x)
        refine (h0.comp_sub_right τ).congr (Filter.Eventually.of_forall fun s => ?_)
        dsimp only
        by_cases hs : τ < s
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (sub_pos.mpr hs)),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hs)]
        · rw [Set.indicator_of_notMem
              (show s - τ ∉ Set.Ioi (0 : ℝ) by simpa [Set.mem_Ioi] using hs),
            Set.indicator_of_notMem (show s ∉ Set.Ioi τ from hs)]
      refine ((hsh.mono_set (Set.Ioi_subset_Ioi htau_le)).smul
        (Complex.exp (-(lam₀ * (τ : ℂ))))).congr (Filter.Eventually.of_forall fun s => ?_)
      simp only [Pi.smul_apply, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [ContinuousLinearMap.integral_comp_comm (R * A₁) hint_s]
    have hshift_s : ∫ s in Set.Ioi a,
          Complex.exp (-(lam₀ * (s : ℂ))) • dysonTerm T A₁' τ n (s - τ) x =
        Complex.exp (-(lam₀ * (τ : ℂ))) •
          ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-(lam₀ * (v : ℂ))) • dysonTerm T A₁' τ n v x := by
      rw [← integral_smul, ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_add_right_eq_self _ τ]
      refine MeasureTheory.integral_congr_ae ?_
      have hne : ∀ᵐ v ∂volume, v ≠ (n : ℝ) * τ := by rw [ae_iff]; simp
      filter_upwards [hne] with v hne
      have ha_eq : a = (n : ℝ) * τ + τ := by simp only [a, Nat.cast_add, Nat.cast_one]; ring
      by_cases hv : (n : ℝ) * τ < v
      · have hv0 : 0 < v := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hτ.le) hv
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : a < v + τ)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv0), add_sub_cancel_right, smul_smul,
          ← Complex.exp_add]
        congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem
          (show v + τ ∉ Set.Ioi a by simp only [Set.mem_Ioi, ha_eq]; linarith)]
        by_cases hv0 : 0 < v
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv0),
            dysonTerm_of_lt T A₁' hτ n (lt_of_le_of_ne (not_lt.mp hv) hne),
            zero_apply, smul_zero, smul_zero]
        · rw [Set.indicator_of_notMem (show v ∉ Set.Ioi (0 : ℝ) from hv0)]
    rw [hshift_s, ih, map_smul, map_smul, smul_smul, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · simp only [pow_succ', ← mul_assoc, mul_apply_eq_comp]

/-- The Laplace transform of `dysonSeries` equals the perturbed resolvent: for
`Re(λ₀) > ω + M * ‖A₁‖ * exp(-ω * τ)`,
`∫₀^∞ exp(-λ₀ t) S(t; τ) x dt = R(λ₀; A₀ + exp(-λ₀ τ) A₁) x`. -/
theorem dysonSeries_laplace_eq_resolvent
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hT : T.IsComplexLinear)
    (A₁ : X →L[ℂ] X) {τ ω M : ℝ} (hτ : 0 < τ) (hb : T.HasGrowthBound ω M)
    {lam₀ : ℂ} (hlam : ω + M * ‖A₁‖ * Real.exp (-ω * τ) < lam₀.re) (x : X) :
    ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(lam₀ * (t : ℂ))) • dysonSeries T (A₁.restrictScalars ℝ) τ t x =
      LinearPMap.resolvent
        (((Complex.exp (-(lam₀ * (τ : ℂ))) • A₁ : X →L[ℂ] X) : X →ₗ[ℂ] X) +ᵥ
          (T.complexGenerator hT))
        lam₀ x := by
  set A₁' : X →L[ℝ] X := A₁.restrictScalars ℝ
  set R : X →L[ℂ] X := LinearPMap.resolvent (T.complexGenerator hT) lam₀
  set c : ℝ := M * ‖A₁‖ * Real.exp (-ω * τ)
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hc0 : 0 ≤ c := by positivity
  have hlam_ω : ω < lam₀.re := by linarith
  have hA1_norm : ‖A₁'‖ = ‖A₁‖ := ContinuousLinearMap.norm_restrictScalars A₁
  have hnorm_lt : ‖(Complex.exp (-(lam₀ * (τ : ℂ))) • A₁) * R‖ < 1 := by
    have hre : (-(lam₀ * (τ : ℂ))).re = -(lam₀.re * τ) := by simp [Complex.mul_re]
    have hexp_le : Real.exp (-(lam₀.re * τ)) ≤ Real.exp (-ω * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hR_le : ‖R‖ ≤ M / (lam₀.re - ω) := T.norm_resolvent_complexGenerator_le hT hb hlam_ω
    calc ‖(Complex.exp (-(lam₀ * (τ : ℂ))) • A₁) * R‖
        ≤ ‖Complex.exp (-(lam₀ * (τ : ℂ))) • A₁‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = Real.exp (-(lam₀.re * τ)) * ‖A₁‖ * ‖R‖ := by rw [norm_smul, Complex.norm_exp, hre]
      _ ≤ Real.exp (-ω * τ) * ‖A₁‖ * (M / (lam₀.re - ω)) := by gcongr
      _ = c / (lam₀.re - ω) := by simp only [c]; ring
      _ < 1 := (div_lt_one (sub_pos.mpr hlam_ω)).mpr (by linarith)
  have hL3 := lemma3_resolvent_perturbation (T.isClosed_complexGenerator hT) A₁ τ
    (T.mem_resolventSet_complexGenerator hT hb hlam_ω) hnorm_lt
  have hhasSum_x : HasSum
      (fun n : ℕ => Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) • (R * (A₁ * R) ^ n) x)
      ((((Complex.exp (-(lam₀ * (τ : ℂ))) • A₁ : X →L[ℂ] X) : X →ₗ[ℂ] X) +ᵥ
        (T.complexGenerator hT)).resolvent lam₀ x) := by
    have heval := (ContinuousLinearMap.apply ℂ X x).hasSum hL3.2.2.2
    simpa only [ContinuousLinearMap.apply_apply, smul_apply] using heval
  have hlim_rhs : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N,
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ n t x)
      atTop
      (𝓝 ((((Complex.exp (-(lam₀ * (τ : ℂ))) • A₁ : X →L[ℂ] X) : X →ₗ[ℂ] X) +ᵥ
        (T.complexGenerator hT)).resolvent lam₀ x)) :=
    hhasSum_x.tendsto_sum_nat.congr fun N =>
      Finset.sum_congr rfl fun n _ => (dysonTerm_laplace_eq T hT A₁ hτ hb hlam n x).symm
  have hdom : IntegrableOn (fun t : ℝ => (M * ‖x‖) * Real.exp ((-(lam₀.re - (ω + c))) * t))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(lam₀.re - (ω + c)) < 0) 0).const_mul (M * ‖x‖)
  have hlim_lhs : Tendsto
      (fun N : ℕ => ∫ t in Set.Ioi (0 : ℝ),
        ∑ n ∈ Finset.range N, Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ n t x)
      atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(lam₀ * (t : ℂ))) • dysonSeries T A₁' τ t x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t => (M * ‖x‖) * Real.exp ((-(lam₀.re - (ω + c))) * t)) ?_ hdom ?_ ?_
    · intro N
      have hcont : ContinuousOn
          (fun t : ℝ => ∑ n ∈ Finset.range N,
            Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ n t x) (Set.Ioi 0) := by
        induction N with
        | zero => simpa using continuousOn_const (c := (0 : X))
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal).neg).continuousOn).smul
            ((continuousOn_dysonTerm_apply_Ici_zero T A₁' hτ m x).mono Set.Ioi_subset_Ici_self))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hre : (-(lam₀ * (t : ℂ))).re = -(lam₀.re * t) := by simp [Complex.mul_re]
      calc ‖∑ n ∈ Finset.range N, Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ n t x‖
          ≤ ∑ n ∈ Finset.range N,
              ‖Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ n t x‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, Real.exp (-(lam₀.re * t)) *
              (M * ‖x‖ * Real.exp (ω * t) * ((c * t) ^ n / (n.factorial : ℝ))) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_smul, Complex.norm_exp, hre]
            by_cases hn : (n : ℝ) * τ ≤ t
            · have hsub_le : t - (n : ℝ) * τ ≤ t :=
                sub_le_self t (mul_nonneg (Nat.cast_nonneg n) hτ.le)
              calc Real.exp (-(lam₀.re * t)) * ‖dysonTerm T A₁' τ n t x‖
                  ≤ Real.exp (-(lam₀.re * t)) * (‖dysonTerm T A₁' τ n t‖ * ‖x‖) := by
                    gcongr; exact ContinuousLinearMap.le_opNorm _ _
                _ ≤ Real.exp (-(lam₀.re * t)) *
                      ((M * c ^ n * ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) *
                        Real.exp (ω * t)) * ‖x‖) := by
                    gcongr; simpa [hA1_norm, c] using norm_dysonTerm_le T A₁' hτ hb n hn
                _ ≤ Real.exp (-(lam₀.re * t)) *
                      ((M * c ^ n * (t ^ n / (n.factorial : ℝ)) * Real.exp (ω * t)) * ‖x‖) := by
                    gcongr
                _ = Real.exp (-(lam₀.re * t)) * (M * ‖x‖ * Real.exp (ω * t) *
                      ((c * t) ^ n / (n.factorial : ℝ))) := by rw [mul_pow]; ring
            · push Not at hn
              rw [dysonTerm_of_lt T A₁' hτ n hn, zero_apply, norm_zero, mul_zero]
              have ht0 : 0 ≤ t := ht.out.le; positivity
        _ = Real.exp (-(lam₀.re * t)) * (M * ‖x‖ * Real.exp (ω * t)) *
              ∑ n ∈ Finset.range N, (c * t) ^ n / (n.factorial : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Real.exp (-(lam₀.re * t)) * (M * ‖x‖ * Real.exp (ω * t)) * Real.exp (c * t) := by
            gcongr; exact Real.sum_le_exp_of_nonneg (mul_nonneg hc0 ht.out.le) N
        _ = (M * ‖x‖) * Real.exp ((-(lam₀.re - (ω + c))) * t) := by
            calc _ = (M * ‖x‖) * (Real.exp (-(lam₀.re * t)) * Real.exp (ω * t) *
                      Real.exp (c * t)) := by ring
              _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨N₀, hN₀⟩ := exists_nat_lt_succ_mul hτ t
      refine tendsto_atTop_of_eventually_const (i₀ := N₀ + 1) fun N hN => ?_
      obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      have htK : t ≤ ((K + 1 : ℕ) : ℝ) * τ :=
        le_trans hN₀.le (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hτ.le)
      rw [← Finset.smul_sum, dysonSeries_eq_sum T A₁' hτ ht.out.le htK,
        FunLike.coe_sum, Finset.sum_apply]
  have hsum_int : ∀ N : ℕ,
      ∫ t in Set.Ioi (0 : ℝ),
        ∑ n ∈ Finset.range N, Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ n t x =
      ∑ n ∈ Finset.range N,
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ n t x := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      have hm_int : IntegrableOn (fun t : ℝ => ∑ n ∈ Finset.range m,
          Complex.exp (-(lam₀ * (t : ℂ))) • dysonTerm T A₁' τ n t x) (Set.Ioi 0) volume := by
        clear ih
        induction m with
        | zero => simp
        | succ k ihk =>
          simp_rw [Finset.sum_range_succ]
          exact ihk.add (integrableOn_laplace_dysonTerm T A₁ hτ hb hlam k x)
      simp_rw [Finset.sum_range_succ]
      rw [MeasureTheory.integral_add hm_int
        (integrableOn_laplace_dysonTerm T A₁ hτ hb hlam m x), ih]
  exact tendsto_nhds_unique (hlim_lhs.congr hsum_int) hlim_rhs

end LaplaceTransform

/-! ## Section 5: Commuting $C_0$-Semigroups and $C_0$-Groups (Theorem 8, Corollaries 9–10) -/

section CommutingCase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Closed form of the `n`-th delayed Dyson–Phillips term when `A₁` commutes with `T`. -/
theorem dysonTerm_of_commute
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (hcomm : ∀ t ≥ 0, Commute (T.realOperator t) A₁)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (t : ℝ) :
    dysonTerm T A₁ τ n t =
      (((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t) •
        (A₁ ^ n * T.realOperator (t - (n : ℝ) * τ)) := by
  induction n generalizing t with
  | zero =>
    by_cases ht : 0 ≤ t
    · have hle : ((0 : ℕ) : ℝ) * τ ≤ t := by simpa using ht
      rw [dysonTerm_zero_of_nonneg T A₁ hτ ht, delayIndicator_of_le hle]; simp
    · push Not at ht
      have hlt : t < ((0 : ℕ) : ℝ) * τ := by simpa using ht
      rw [dysonTerm_of_lt T A₁ hτ 0 hlt, delayIndicator_of_lt hlt]; simp
  | succ n ih =>
    by_cases ht : ((n + 1 : ℕ) : ℝ) * τ ≤ t
    · rw [delayIndicator_of_le ht, mul_one]
      ext x
      rw [dysonTerm_succ_apply T A₁ hτ n ht x]
      set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
      have hcongr : ∀ s ∈ Set.uIcc a t,
          T.realOperator (t - s) (A₁ (dysonTerm T A₁ τ n (s - τ) x)) =
            ((s - a) ^ n / (n.factorial : ℝ)) • ((A₁ ^ (n + 1) * T.realOperator (t - a)) x) := by
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        have hsn : (n : ℝ) * τ ≤ s - τ := by
          have hs1 : a ≤ s := hs.1
          simp only [a, Nat.cast_add, Nat.cast_one] at hs1; linarith
        have hsub : s - τ - (n : ℝ) * τ = s - a := by
          simp only [a, Nat.cast_add, Nat.cast_one]; ring
        rw [ih (s - τ), delayIndicator_of_le hsn, mul_one, hsub, smul_apply, map_smul, map_smul]
        congr 1
        have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have hsa0 : 0 ≤ s - a := sub_nonneg.mpr hs.1
        have h1 : T.realOperator (t - s) (A₁ ((A₁ ^ n * T.realOperator (s - a)) x)) =
            (T.realOperator (t - s) * A₁ ^ (n + 1) * T.realOperator (s - a)) x := by
          simp only [pow_succ', mul_apply_eq_comp]
        rw [h1, ((hcomm (t - s) hts0).pow_right (n + 1)).eq, mul_assoc]
        have h0 := T.realOperator_add (t - s) (s - a) hts0 hsa0
        rw [show (t - s) + (s - a) = t - a by ring] at h0
        rw [← ContinuousLinearMap.mul_def] at h0
        rw [← h0]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u => u ^ n) a,
        sub_self, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, smul_apply]
      congr 1; field_simp
    · push Not at ht
      rw [dysonTerm_of_lt T A₁ hτ (n + 1) ht, delayIndicator_of_lt ht, mul_zero, zero_smul]

/-- Closed-form series formulas for `dysonSeries` when `A₁` commutes with the $C_0$-semigroup
`T`. -/
theorem corollary9_commuting_semigroup
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (hcomm : ∀ t ≥ 0, Commute (T.realOperator t) A₁)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    dysonSeries T A₁ τ t =
      ∑' n : ℕ, (((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t) •
        (A₁ ^ n * T.realOperator (t - (n : ℝ) * τ)) ∧
    dysonSeries T A₁ τ t =
      ∑' n : ℕ, (((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t) •
        (T.realOperator (t - (n : ℝ) * τ) * A₁ ^ n) := by
  have h1 : dysonSeries T A₁ τ t =
      ∑' n : ℕ, (((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t) •
        (A₁ ^ n * T.realOperator (t - (n : ℝ) * τ)) := by
    rw [dysonSeries_def, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht))]
    exact tsum_congr fun n => dysonTerm_of_commute T A₁ hcomm hτ n t
  refine ⟨h1, h1.trans (tsum_congr fun n => ?_)⟩
  by_cases hn : (n : ℝ) * τ ≤ t
  · rw [((hcomm (t - (n : ℝ) * τ) (sub_nonneg.mpr hn)).pow_right n).eq]
  · push Not at hn; rw [delayIndicator_of_lt hn, mul_zero, zero_smul, zero_smul]

omit [CompleteSpace X] in
/-- `G (-(n : ℝ) * τ) = (G (-τ)) ^ n` for a strongly continuous group `G`. -/
private theorem group_neg_nat_mul
    (G : TauCeti.Semigroups.StronglyContinuousGroup X) (τ : ℝ) (n : ℕ) :
    G (-((n : ℝ) * τ)) = (G (-τ)) ^ n := by
  induction n with
  | zero => simp [G.map_zero]; rfl
  | succ n ih =>
    have h1 : -(((n + 1 : ℕ) : ℝ) * τ) = -((n : ℝ) * τ) + (-τ) := by push_cast; ring
    rw [h1, G.map_add, pow_succ, ← ih]; rfl

/-- For a strongly continuous group `G` commuting with `A₁`, `dysonSeries G.toSemigroup A₁ τ t =
exp_τ(A₁ G(-τ) t) * G(t) = G(t) * exp_τ(A₁ G(-τ) t)`. -/
theorem theorem8_commuting_group
    (G : TauCeti.Semigroups.StronglyContinuousGroup X) (A₁ : X →L[ℝ] X)
    (hcomm : ∀ t : ℝ, Commute (G t) A₁)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    dysonSeries G.toSemigroup A₁ τ t =
      pureDelayedExpOp τ (A₁ * G (-τ)) t * G t ∧
    dysonSeries G.toSemigroup A₁ τ t =
      G t * pureDelayedExpOp τ (A₁ * G (-τ)) t := by
  have hcomm_semi : ∀ s ≥ 0, Commute (G.toSemigroup.realOperator s) A₁ := fun s hs => by
    rw [G.toSemigroup_realOperator_of_nonneg hs]; exact hcomm s
  obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul hτ t
  have hterm_eq : ∀ n : ℕ,
      dysonTerm G.toSemigroup A₁ τ n t =
        (((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t) •
          ((A₁ * G (-τ)) ^ n * G t) := by
    intro n
    rw [dysonTerm_of_commute G.toSemigroup A₁ hcomm_semi hτ n t]
    by_cases hn : (n : ℝ) * τ ≤ t
    · congr 1
      rw [G.toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hn),
        ((hcomm (-τ)).symm.mul_pow n), ← group_neg_nat_mul G τ n, mul_assoc]
      congr 1
      have h0 := G.map_add (-((n : ℝ) * τ)) t
      rw [show -((n : ℝ) * τ) + t = t - (n : ℝ) * τ by ring] at h0; exact h0
    · push Not at hn; rw [delayIndicator_of_lt hn, mul_zero, zero_smul, zero_smul]
  have hcomm_B : Commute (A₁ * G (-τ)) (G t) :=
    (hcomm t).symm.mul_left (by ext x; exact G.map_comm (-τ) t x)
  have h1 : dysonSeries G.toSemigroup A₁ τ t = pureDelayedExpOp τ (A₁ * G (-τ)) t * G t := by
    rw [dysonSeries_eq_sum G.toSemigroup A₁ hτ ht hN.le,
      pureDelayedExpOp_eq_sum (A₁ * G (-τ)) hτ ht hN.le, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hterm_eq n, Algebra.algebraMap_self, RingHom.id_apply, smul_mul_assoc]
  refine ⟨h1, h1.trans ?_⟩
  rw [pureDelayedExpOp_eq_sum (A₁ * G (-τ)) hτ ht hN.le, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.algebraMap_self, RingHom.id_apply, smul_mul_assoc, mul_smul_comm,
    (hcomm_B.pow_left n).eq]

/-- Piecewise finite-sum representation of `dysonSeries` on `n * τ < t ≤ (n + 1) * τ` for a
commuting $C_0$-group `G`. -/
theorem corollary10_commuting_group_piecewise
    (G : TauCeti.Semigroups.StronglyContinuousGroup X) (A₁ : X →L[ℝ] X)
    (hcomm : ∀ t : ℝ, Commute (G t) A₁)
    {τ t : ℝ} (hτ : 0 < τ) (n : ℕ)
    (ht : t ∈ Set.Ioc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) :
    dysonSeries G.toSemigroup A₁ τ t =
      (∑ k ∈ Finset.range (n + 1),
        ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) • ((A₁ * G (-τ)) ^ k)) * G t ∧
    dysonSeries G.toSemigroup A₁ τ t =
      G t * (∑ k ∈ Finset.range (n + 1),
        ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) • ((A₁ * G (-τ)) ^ k)) := by
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg n) hτ.le) ht.1.le
  have h8 := theorem8_commuting_group G A₁ hcomm hτ ht0
  have hp := pureDelayedExpOp_eq_sum_of_Ioc (A₁ * G (-τ)) hτ ht.1 ht.2
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hp
  rwa [hp] at h8

end CommutingCase

/-! ## Section 6: Disproofs of Jump Continuity at `t = 0` and Differentiability at `t = τ` -/

section Erratum1

/-- On the complex Banach space `ℂ` with the complex-linear trivial $C_0$-semigroup generated by
`A₀ = 0`, `A₁ = id`, and `τ = 1`, the fundamental solution `t ↦ dysonSeries T A₁ 1 t 1` jumps from
`0` on `[-1, 0)` to `1` at `0`, so it is not continuous on `[-1, ∞)`. -/
theorem erratum_theorem5_not_continuous_at_zero :
    let T := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (0 : ℂ →L[ℝ] ℂ)
    let A₁ := ContinuousLinearMap.id ℝ ℂ
    T.IsComplexLinear ∧
      ¬ ContinuousOn (fun t => dysonSeries T A₁ 1 t (1 : ℂ)) (Set.Ici (-1)) := by
  intro T A₁
  have hT_id : ∀ s : ℝ≥0, T s = ContinuousLinearMap.id ℝ ℂ := fun s => by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply, smul_zero,
      NormedSpace.exp_zero]; rfl
  refine ⟨T.isComplexLinear_iff.mpr fun t c x => by simp [hT_id t], fun hcont => ?_⟩
  have hlim1 : Tendsto (fun t => dysonSeries T A₁ 1 t (1 : ℂ)) (𝓝[Set.Ico (-1) 0] 0)
      (𝓝 (dysonSeries T A₁ 1 0 (1 : ℂ))) :=
    ((hcont 0 (by norm_num)).mono fun _ (hs : _ ∈ Set.Ico (-1 : ℝ) 0) => hs.1).tendsto
  rw [dysonSeries_zero T A₁ zero_lt_one, ContinuousLinearMap.id_apply] at hlim1
  have hlim0 : Tendsto (fun t => dysonSeries T A₁ 1 t (1 : ℂ)) (𝓝[Set.Ico (-1) 0] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [dysonSeries_of_neg T A₁ 1 ht.2, zero_apply]
  have : (𝓝[Set.Ico (-1 : ℝ) 0] 0).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT (by norm_num : (-1 : ℝ) < 0)]; infer_instance
  have hEq : (1 : ℂ) = 0 := tendsto_nhds_unique hlim1 hlim0
  exact one_ne_zero hEq

/-- On the complex Banach space `ℂ` with the complex-linear trivial $C_0$-semigroup generated by
`A₀ = 0`, `A₁ = id`, and `τ = 1`, the fundamental solution equals `1` on `[0, 1]` and `(t : ℂ)` on
`[1, 2]`, so its left and right derivatives at `t = 1` are `0` and `1`, and it is not two-sided
differentiable at `t = 1`. -/
theorem erratum_theorem5_not_differentiable_at_tau :
    let T := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (0 : ℂ →L[ℝ] ℂ)
    let A₁ := ContinuousLinearMap.id ℝ ℂ
    T.IsComplexLinear ∧
      ¬ DifferentiableAt ℝ (fun t => dysonSeries T A₁ 1 t (1 : ℂ)) 1 := by
  intro T A₁
  have hT_nn : ∀ s : ℝ≥0, T s = ContinuousLinearMap.id ℝ ℂ := fun s => by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply, smul_zero,
      NormedSpace.exp_zero]; rfl
  have hT_id : ∀ s ≥ 0, T.realOperator s = ContinuousLinearMap.id ℝ ℂ := fun s hs => by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ hs,
      smul_zero, NormedSpace.exp_zero]; rfl
  refine ⟨T.isComplexLinear_iff.mpr fun t c x => by simp [hT_nn t], fun hdiff => ?_⟩
  have hleft_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, dysonSeries T A₁ 1 t (1 : ℂ) = 1 := fun t ht => by
    rw [dysonSeries_eq_realOperator_of_Icc T A₁ zero_lt_one ht.1 ht.2, hT_id t ht.1,
      ContinuousLinearMap.id_apply]
  have hright_eq : ∀ t ∈ Set.Icc (1 : ℝ) 2, dysonSeries T A₁ 1 t (1 : ℂ) = (t : ℂ) := fun t ht => by
    rw [dysonSeries_eq_sum T A₁ zero_lt_one (by linarith [ht.1]) (N := 1)
        (by norm_num; linarith [ht.2]),
      FunLike.coe_sum, Finset.sum_apply, Finset.sum_range_succ, Finset.sum_range_one,
      dysonTerm_zero_of_nonneg T A₁ zero_lt_one (by linarith [ht.1]),
      hT_id t (by linarith [ht.1]), ContinuousLinearMap.id_apply,
      dysonTerm_succ_apply T A₁ zero_lt_one 0 (by norm_num; exact ht.1) (1 : ℂ)]
    have hcongr : ∀ s ∈ Set.uIcc (1 : ℝ) t,
        T.realOperator (t - s) (A₁ (dysonTerm T A₁ 1 0 (s - 1) (1 : ℂ))) = 1 := fun s hs => by
      rw [Set.uIcc_of_le ht.1] at hs
      rw [dysonTerm_zero_of_nonneg T A₁ zero_lt_one (sub_nonneg.mpr hs.1),
        hT_id (s - 1) (sub_nonneg.mpr hs.1), ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply, hT_id (t - s) (sub_nonneg.mpr hs.2),
        ContinuousLinearMap.id_apply]
    simp only [Nat.cast_one, zero_add, one_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, Complex.real_smul,
      mul_one, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hd_left : HasDerivWithinAt (fun t => dysonSeries T A₁ 1 t (1 : ℂ)) 0 (Set.Iic 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (1 : ℂ)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with t ht0 ht1 using hleft_eq t ⟨ht0.le, ht1⟩
    · exact hleft_eq 1 ⟨zero_le_one, le_rfl⟩
  have hd_right : HasDerivWithinAt (fun t => dysonSeries T A₁ 1 t (1 : ℂ)) 1 (Set.Ici 1) 1 := by
    have hofReal : HasDerivWithinAt (fun t : ℝ => (t : ℂ)) 1 (Set.Ici 1) 1 :=
      (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).hasDerivWithinAt
    refine hofReal.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with t ht2 ht1 using hright_eq t ⟨ht1, ht2.le⟩
    · exact hright_eq 1 ⟨le_rfl, by norm_num⟩
  have hL0 : deriv (fun t => dysonSeries T A₁ 1 t (1 : ℂ)) 1 = 0 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iic 1)).derivWithin
      (uniqueDiffWithinAt_Iic 1)).symm.trans (hd_left.derivWithin (uniqueDiffWithinAt_Iic 1))
  have hL1 : deriv (fun t => dysonSeries T A₁ 1 t (1 : ℂ)) 1 = 1 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici 1)).derivWithin
      (uniqueDiffWithinAt_Ici 1)).symm.trans (hd_right.derivWithin (uniqueDiffWithinAt_Ici 1))
  exact zero_ne_one (hL0.symm.trans hL1)

end Erratum1

end Papers.arxiv_2110_12515

end
