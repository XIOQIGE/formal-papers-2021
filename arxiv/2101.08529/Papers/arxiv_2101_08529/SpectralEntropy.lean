module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Gatto, "Information theoretic
   results for stationary time series and the Gaussian-generalized von Mises time series",
   arXiv:2101.08529, https://arxiv.org/abs/2101.08529. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08529.SpectralKL

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Entropy, Maximum-Entropy `GvM_k` Distributions, and Counterexamples

Formalization of the unshifted minimum-KL counterexamples, the maximum-entropy characterization
of the generalized von Mises (`GvM_k`) spectral distribution, the von Mises (`k = 1`)
specialization, and joint non-vacuity from Riccardo Gatto, *Information theoretic results for
stationary time series and the Gaussian-generalized von Mises time series*:

- Concrete counterexamples to the unshifted minimum-KL formula for non-uniform reference densities.
- Maximum-entropy characterization of the generalized von Mises (`GvM_k`) spectral distribution
  (all four parts: maximality and uniqueness, entropy upper bound, explicit entropy formula, and
  autocovariance function).
- Specialization to the von Mises (`k = 1`) spectrum, axial-symmetry characterization (with
  counterexample at `μ₁ = π` and repaired `μ₁ ∈ {0, π}` criterion), and a concrete non-vacuity
  witness for `k = 2`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_08529

open MeasureTheory Real Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

/-! ### Private continuity and trigonometric helpers -/

private lemma eqOn_Ioo_of_ae_eq_Ioc {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : f =ᵐ[volume.restrict (Ioc (-π) π)] g) :
    EqOn f g (Ioo (-π) π) := by
  intro x hx
  by_contra hne
  let U : Set ℝ := {y | f y ≠ g y} ∩ Ioo (-π) π
  have hU_open : IsOpen U := (isOpen_ne_fun hf hg).inter isOpen_Ioo
  have hU_ne : U.Nonempty := ⟨x, hne, hx⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_sub : U ⊆ Ioc (-π) π := fun y hy => ⟨hy.2.1, le_of_lt hy.2.2⟩
  have hU_sub_ne : U ⊆ {y | f y ≠ g y} := Set.inter_subset_left
  have hzero : volume.restrict (Ioc (-π) π) {y | f y ≠ g y} = 0 := ae_iff.1 h
  have hle : volume U ≤ volume.restrict (Ioc (-π) π) {y | f y ≠ g y} := by
    have hres : volume.restrict (Ioc (-π) π) U = volume U := by
      rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_eq_left.2 hU_sub]
    rw [← hres]
    exact measure_mono hU_sub_ne
  rw [hzero, nonpos_iff_eq_zero] at hle
  exact (ne_of_gt hU_pos) hle

private lemma eq_zero_or_pi_of_sin_eq_zero {x : ℝ} (hx : x ∈ Ioc (-π) π)
    (hsin : Real.sin x = 0) : x = 0 ∨ x = π := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by
    have : -π < (m : ℝ) * π := by linarith [hx.1]
    nlinarith [pi_pos]
  have hm_le : (m : ℝ) ≤ 1 := by
    have : (m : ℝ) * π ≤ π := by linarith [hx.2]
    nlinarith [pi_pos]
  have hm1 : (-1 : ℤ) < m := by exact_mod_cast hm_gt
  have hm2 : m ≤ 1 := by exact_mod_cast hm_le
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl
  · left; simpa using hm.symm
  · right; simpa using hm.symm

/-! ### Counterexamples to the unshifted formula for non-uniform reference densities -/

private noncomputable def counterexampleDensity (θ : ℝ) : ℝ :=
  (1 - 2⁻¹ * Real.cos θ) / (2 * π)

private lemma isCircularDensity_counterexampleDensity :
    IsCircularDensity counterexampleDensity := by
  change IsSpectralDensity 1 counterexampleDensity
  rw [isSpectralDensity_iff]
  refine ⟨zero_lt_one, fun θ => by simp [counterexampleDensity, Real.cos_add_two_pi], ?_, ?_, ?_⟩
  · unfold counterexampleDensity
    fun_prop
  · intro θ
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hnum : 0 ≤ 1 - 2⁻¹ * Real.cos θ := by linarith
    exact div_nonneg hnum (by positivity)
  · simp only [counterexampleDensity, one_pow, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos]
    simp only [smul_eq_mul, mul_one, Real.sin_pi, Real.sin_neg, neg_zero, sub_self, mul_zero,
      sub_zero]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hlen : π - -π = 2 * π := by ring
    rw [hlen, mul_inv_cancel₀ hpi]

private lemma gvmG_zero_counterexampleDensity (t : ℝ) :
    gvmG 0 (gvmDelta ![π]) ![t] counterexampleDensity =
      Real.besselI 0 t - 2⁻¹ * Real.besselI 1 t := by
  rw [gvmG_def]
  have hexp : ∀ θ, gvmExponent (gvmDelta ![π]) ![t] θ = t * Real.cos θ := fun θ => by
    simp [gvmExponent_def]
  simp_rw [hexp, Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, counterexampleDensity]
  have hper : Function.Periodic
      (fun θ => Real.exp (t * Real.cos θ) * ((1 - 2⁻¹ * Real.cos θ) / (2 * π))) (2 * π) :=
    fun θ => by dsimp only; rw [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-π)
  have h1 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  have h2 : -π + 2 * π = π := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hint0 : IntervalIntegrable (fun θ => Real.exp (t * Real.cos θ)) volume (-π) π :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  have hint1 : IntervalIntegrable
      (fun θ => Real.exp (t * Real.cos θ) * Real.cos θ) volume (-π) π :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      Real.continuous_cos).intervalIntegrable _ _
  have hpt : ∀ θ : ℝ,
      Real.exp (t * Real.cos θ) * ((1 - 2⁻¹ * Real.cos θ) / (2 * π)) =
        (2 * π)⁻¹ * (Real.exp (t * Real.cos θ) -
          2⁻¹ * (Real.exp (t * Real.cos θ) * Real.cos θ)) := fun θ => by ring
  rw [intervalIntegral.integral_congr fun θ _ => hpt θ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint0 (hint1.const_mul _), intervalIntegral.integral_const_mul]
  have hb0 : ∫ θ in -π..π, Real.exp (t * Real.cos θ) = 2 * π * Real.besselI 0 t := by
    simpa using Real.integral_exp_mul_cos_mul_cos t 0
  have hb1 : ∫ θ in -π..π, Real.exp (t * Real.cos θ) * Real.cos θ =
      2 * π * Real.besselI 1 t := by
    simpa using Real.integral_exp_mul_cos_mul_cos t 1
  rw [hb0, hb1]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

private lemma gvmG_one_counterexampleDensity (t : ℝ) :
    gvmG 1 (gvmDelta ![π]) ![t] counterexampleDensity =
      Real.besselI 1 t - 4⁻¹ * Real.besselI 0 t - 4⁻¹ * Real.besselI 2 t := by
  rw [gvmG_def]
  have hexp : ∀ θ, gvmExponent (gvmDelta ![π]) ![t] θ = t * Real.cos θ := fun θ => by
    simp [gvmExponent_def]
  simp_rw [hexp, Nat.cast_one, one_mul, counterexampleDensity]
  have hper : Function.Periodic
      (fun θ => Real.cos θ * Real.exp (t * Real.cos θ) * ((1 - 2⁻¹ * Real.cos θ) / (2 * π)))
      (2 * π) := fun θ => by dsimp only; rw [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-π)
  have h1 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  have h2 : -π + 2 * π = π := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hint0 : IntervalIntegrable (fun θ => Real.exp (t * Real.cos θ)) volume (-π) π :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  have hint1 : IntervalIntegrable
      (fun θ => Real.exp (t * Real.cos θ) * Real.cos θ) volume (-π) π :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      Real.continuous_cos).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ => Real.exp (t * Real.cos θ) * Real.cos (2 * θ)) volume (-π) π :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hpt : ∀ θ : ℝ,
      Real.cos θ * Real.exp (t * Real.cos θ) * ((1 - 2⁻¹ * Real.cos θ) / (2 * π)) =
        (2 * π)⁻¹ * ((Real.exp (t * Real.cos θ) * Real.cos θ -
          4⁻¹ * Real.exp (t * Real.cos θ)) -
          4⁻¹ * (Real.exp (t * Real.cos θ) * Real.cos (2 * θ))) := fun θ => by
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    rw [hcos2]
    ring
  rw [intervalIntegral.integral_congr fun θ _ => hpt θ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hint1.sub (hint0.const_mul _)) (hint2.const_mul _),
    intervalIntegral.integral_sub hint1 (hint0.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hb0 : ∫ θ in -π..π, Real.exp (t * Real.cos θ) = 2 * π * Real.besselI 0 t := by
    simpa using Real.integral_exp_mul_cos_mul_cos t 0
  have hb1 : ∫ θ in -π..π, Real.exp (t * Real.cos θ) * Real.cos θ =
      2 * π * Real.besselI 1 t := by
    simpa using Real.integral_exp_mul_cos_mul_cos t 1
  have hb2 : ∫ θ in -π..π, Real.exp (t * Real.cos θ) * Real.cos (2 * θ) =
      2 * π * Real.besselI 2 t := by
    simpa using Real.integral_exp_mul_cos_mul_cos t 2
  rw [hb0, hb1, hb2]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

private lemma gvmH_one_counterexampleDensity (t : ℝ) :
    gvmH 1 (gvmDelta ![π]) ![t] counterexampleDensity = 0 := by
  rw [gvmH_def]
  have hexp : ∀ θ, gvmExponent (gvmDelta ![π]) ![t] θ = t * Real.cos θ := fun θ => by
    simp [gvmExponent_def]
  simp_rw [hexp, Nat.cast_one, one_mul, counterexampleDensity]
  have hper : Function.Periodic
      (fun θ => Real.sin θ * Real.exp (t * Real.cos θ) * ((1 - 2⁻¹ * Real.cos θ) / (2 * π)))
      (2 * π) := fun θ => by dsimp only; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-π)
  have h1 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  have h2 : -π + 2 * π = π := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun θ => Real.sin θ * Real.exp (t * Real.cos θ) * ((1 - 2⁻¹ * Real.cos θ) / (2 * π)))
    (a := -π) (b := π)
  simp only [neg_neg, Real.sin_neg, Real.cos_neg, neg_mul, intervalIntegral.integral_neg] at hneg
  linarith

/-- Counterexample showing that the unshifted exponential tilt fails to integrate to `σ ^ 2` for a
non-uniform reference density `h₁(θ) = (1 - (1/2) cos θ) / (2π)` at `σ = 1, k = 1, μ = ![π],
κ = ![1]`. -/
theorem theorem_c100_unshifted_mass_counterexample :
    let h₁ : ℝ → ℝ := fun θ => (1 - 2⁻¹ * Real.cos θ) / (2 * π)
    let μ : Fin 1 → ℝ := ![π]
    let κ : Fin 1 → ℝ := ![1]
    IsCircularDensity h₁ ∧ ∫ θ in -π..π, expTiltDensityUnshifted 1 μ κ h₁ θ ≠ 1 := by
  refine ⟨isCircularDensity_counterexampleDensity, ?_⟩
  set h₁ : ℝ → ℝ := counterexampleDensity
  change ∫ θ in -π..π, expTiltDensityUnshifted 1 ![π] ![1] h₁ θ ≠ 1
  have hG_eq : gvmG 0 (gvmDelta ![π]) ![1] h₁ = Real.besselI 0 1 - 2⁻¹ * Real.besselI 1 1 :=
    gvmG_zero_counterexampleDensity 1
  have hG_pos : 0 < gvmG 0 (gvmDelta ![π]) ![1] h₁ :=
    gvmG_zero_pos _ _ isCircularDensity_counterexampleDensity
  have hnum_eq :
      (∫ θ in -π..π,
          Real.exp (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j *
            Real.cos (((j.1 : ℝ) + 1) * (θ - (![π] : Fin 1 → ℝ) j))) * (1 ^ 2 * h₁ θ)) =
        Real.besselI 0 1 + 2⁻¹ * Real.besselI 1 1 := by
    have hpt : ∀ θ : ℝ,
        Real.exp (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j *
          Real.cos (((j.1 : ℝ) + 1) * (θ - (![π] : Fin 1 → ℝ) j))) * (1 ^ 2 * h₁ θ) =
        Real.exp (Real.cos (θ - π)) * ((1 + 2⁻¹ * Real.cos (θ - π)) / (2 * π)) := fun θ => by
      simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_add, one_mul,
        Matrix.cons_val_zero, one_pow, h₁, counterexampleDensity, Real.cos_sub_pi]
      ring
    rw [intervalIntegral.integral_congr fun θ _ => hpt θ,
      intervalIntegral.integral_comp_sub_right
        (f := fun u => Real.exp (Real.cos u) * ((1 + 2⁻¹ * Real.cos u) / (2 * π)))
        (d := π)]
    have hper : Function.Periodic
        (fun u => Real.exp (Real.cos u) * ((1 + 2⁻¹ * Real.cos u) / (2 * π))) (2 * π) :=
      fun u => by dsimp only; rw [Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-π - π) (-π)
    have h1 : -π - π + 2 * π = π - π := by ring
    have h2 : -π + 2 * π = π := by ring
    rw [h1, h2] at hshift
    rw [hshift]
    have hint0 : IntervalIntegrable (fun u => Real.exp (Real.cos u)) volume (-π) π :=
      (Real.continuous_exp.comp Real.continuous_cos).intervalIntegrable _ _
    have hint1 : IntervalIntegrable
        (fun u => Real.exp (Real.cos u) * Real.cos u) volume (-π) π :=
      ((Real.continuous_exp.comp Real.continuous_cos).mul
        Real.continuous_cos).intervalIntegrable _ _
    have hpt2 : ∀ u : ℝ,
        Real.exp (Real.cos u) * ((1 + 2⁻¹ * Real.cos u) / (2 * π)) =
          (2 * π)⁻¹ * (Real.exp (Real.cos u) +
            2⁻¹ * (Real.exp (Real.cos u) * Real.cos u)) := fun u => by ring
    rw [intervalIntegral.integral_congr fun u _ => hpt2 u, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint0 (hint1.const_mul _), intervalIntegral.integral_const_mul]
    have hb0 : ∫ u in -π..π, Real.exp (Real.cos u) = 2 * π * Real.besselI 0 1 := by
      simpa using Real.integral_exp_mul_cos_mul_cos 1 0
    have hb1 : ∫ u in -π..π, Real.exp (Real.cos u) * Real.cos u =
        2 * π * Real.besselI 1 1 := by
      simpa using Real.integral_exp_mul_cos_mul_cos 1 1
    rw [hb0, hb1]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  have hint_eq :
      (∫ θ in -π..π, expTiltDensityUnshifted 1 ![π] ![1] h₁ θ) =
        (gvmG 0 (gvmDelta ![π]) ![1] h₁)⁻¹ * (Real.besselI 0 1 + 2⁻¹ * Real.besselI 1 1) := by
    rw [← hnum_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [expTiltDensityUnshifted_def, mul_assoc]
  rw [hint_eq]
  intro heq
  have h1 : Real.besselI 0 1 + 2⁻¹ * Real.besselI 1 1 = gvmG 0 (gvmDelta ![π]) ![1] h₁ := by
    have := congrArg (fun x => gvmG 0 (gvmDelta ![π]) ![1] h₁ * x) heq
    rw [mul_inv_cancel_left₀ (ne_of_gt hG_pos), mul_one] at this
    exact this
  rw [hG_eq] at h1
  have hb1_pos : 0 < Real.besselI 1 1 := Real.besselI_pos (by norm_num) zero_lt_one
  linarith

private lemma gvmA_counterexample_at_24_gt :
    (1 / 4 : ℝ) < gvmA 1 (gvmDelta ![π]) ![24] counterexampleDensity := by
  have hG0_pos : 0 < gvmG 0 (gvmDelta ![π]) ![24] counterexampleDensity :=
    gvmG_zero_pos _ _ isCircularDensity_counterexampleDensity
  rw [gvmA_def, lt_div_iff₀ hG0_pos]
  set F : ℝ → ℝ := fun θ =>
    Real.exp (24 * Real.cos θ) * (Real.cos θ - 4⁻¹) * counterexampleDensity θ
  have hF_cont : Continuous F := by
    dsimp only [F, counterexampleDensity]
    fun_prop
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
    hF_cont.intervalIntegrable a b
  have hdiff :
      gvmG 1 (gvmDelta ![π]) ![24] counterexampleDensity -
        4⁻¹ * gvmG 0 (gvmDelta ![π]) ![24] counterexampleDensity =
      ∫ θ in -π..π, F θ := by
    rw [gvmG_def, gvmG_def]
    have hexp : ∀ θ, gvmExponent (gvmDelta ![π]) ![24] θ = 24 * Real.cos θ := fun θ => by
      simp [gvmExponent_def]
    simp_rw [hexp, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, Real.cos_zero, one_mul]
    have hsub :
        (∫ θ in (0 : ℝ)..2 * π,
            Real.cos θ * Real.exp (24 * Real.cos θ) * counterexampleDensity θ) -
          4⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
            Real.exp (24 * Real.cos θ) * counterexampleDensity θ =
          ∫ θ in (0 : ℝ)..2 * π, F θ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun θ _ => ?_
        dsimp only [F]; ring
      · exact ((Real.continuous_cos.mul
          (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).mul
          (by unfold counterexampleDensity; fun_prop)).intervalIntegrable _ _
      · exact (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
          (by unfold counterexampleDensity; fun_prop)).const_mul _).intervalIntegrable _ _
    rw [hsub]
    have hper : Function.Periodic F (2 * π) := fun θ => by
      dsimp only [F, counterexampleDensity]
      rw [Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-π)
    have h1 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
    have h2 : -π + 2 * π = π := by ring
    rw [h1, h2] at hshift
    exact hshift
  suffices hpos : 0 < ∫ θ in -π..π, F θ by linarith
  have hsplit :
      (∫ θ in -π..π, F θ) =
        (∫ θ in -π..(-π / 3), F θ) +
        (∫ θ in (-π / 3)..(-π / 6), F θ) +
        (∫ θ in (-π / 6)..(π / 6), F θ) +
        (∫ θ in (π / 6)..(π / 3), F θ) +
        (∫ θ in (π / 3)..π, F θ) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals (hF_int (-π) (-π / 3))
      (hF_int (-π / 3) (-π / 6))
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hF_int (-π) (-π / 6))
      (hF_int (-π / 6) (π / 6))
    have h1234 := intervalIntegral.integral_add_adjacent_intervals (hF_int (-π) (π / 6))
      (hF_int (π / 6) (π / 3))
    have h12345 := intervalIntegral.integral_add_adjacent_intervals (hF_int (-π) (π / 3))
      (hF_int (π / 3) π)
    linarith
  have hcos_ge_three_quarters : ∀ θ ∈ Icc (-π / 6) (π / 6), (3 / 4 : ℝ) ≤ Real.cos θ := by
    intro θ hθ
    have habs : |θ| ≤ π / 6 := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
    have hle : Real.cos (π / 6) ≤ Real.cos |θ| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, by linarith [pi_pos]⟩
        ⟨by positivity, by linarith [pi_pos]⟩ habs
    rw [Real.cos_abs, Real.cos_pi_div_six] at hle
    have hsq : (3 / 4 : ℝ) ≤ √3 / 2 := by
      have : ((3 / 4 : ℝ) ^ 2) ≤ (√3 / 2) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 3]
    exact le_trans hsq hle
  have hcos_ge_half : ∀ θ ∈ Icc (-π / 3) (π / 3), (1 / 2 : ℝ) ≤ Real.cos θ := by
    intro θ hθ
    have habs : |θ| ≤ π / 3 := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
    have hle : Real.cos (π / 3) ≤ Real.cos |θ| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, by linarith [pi_pos]⟩
        ⟨by positivity, by linarith [pi_pos]⟩ habs
    rw [Real.cos_abs, Real.cos_pi_div_three] at hle
    exact hle
  have hcos_le_half_pos : ∀ θ ∈ Icc (π / 3) π, Real.cos θ ≤ 1 / 2 := by
    intro θ hθ
    have hle : Real.cos θ ≤ Real.cos (π / 3) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [pi_pos]⟩
        ⟨by linarith [hθ.1, pi_pos], hθ.2⟩ hθ.1
    rwa [Real.cos_pi_div_three] at hle
  have hcos_le_half_neg : ∀ θ ∈ Icc (-π) (-π / 3), Real.cos θ ≤ 1 / 2 := by
    intro θ hθ
    rw [← Real.cos_neg]
    exact hcos_le_half_pos (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hmid : Real.exp 18 / 24 ≤ ∫ θ in (-π / 6)..(π / 6), F θ := by
    have hle : (∫ θ in (-π / 6)..(π / 6), (Real.exp 18 / (8 * π) : ℝ)) ≤
        ∫ θ in (-π / 6)..(π / 6), F θ := by
      refine intervalIntegral.integral_mono_on (by linarith [pi_pos]) intervalIntegrable_const
        (hF_int _ _) fun θ hθ => ?_
      have hc := hcos_ge_three_quarters θ hθ
      have hexp_ge : Real.exp 18 ≤ Real.exp (24 * Real.cos θ) :=
        Real.exp_le_exp.2 (by linarith)
      have hd_ge : (1 / (4 * π) : ℝ) ≤ counterexampleDensity θ := by
        dsimp only [counterexampleDensity]
        have h1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        have h2 : (1 / 2 : ℝ) ≤ 1 - 2⁻¹ * Real.cos θ := by linarith
        have hpi : (0 : ℝ) < 2 * π := by positivity
        rw [show (1 / (4 * π) : ℝ) = (1 / 2) / (2 * π) by ring]
        exact div_le_div_of_nonneg_right h2 (le_of_lt hpi)
      have hterm1 : Real.exp 18 * (1 / 2) ≤ Real.exp (24 * Real.cos θ) * (Real.cos θ - 4⁻¹) :=
        mul_le_mul hexp_ge (by linarith) (by norm_num) (le_of_lt (Real.exp_pos _))
      have hterm2 := mul_le_mul hterm1 hd_ge (by positivity)
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith))
      dsimp only [F]
      calc Real.exp 18 / (8 * π) = Real.exp 18 * (1 / 2) * (1 / (4 * π)) := by ring
        _ ≤ Real.exp (24 * Real.cos θ) * (Real.cos θ - 4⁻¹) * counterexampleDensity θ := hterm2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hpi : (π : ℝ) ≠ 0 := ne_of_gt pi_pos
    have hval : (π / 6 - -π / 6) * (Real.exp 18 / (8 * π)) = Real.exp 18 / 24 := by
      field_simp [hpi]; ring
    linarith
  have hsh_l : 0 ≤ ∫ θ in (-π / 3)..(-π / 6), F θ := by
    refine intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ hθ => ?_
    have hc := hcos_ge_half θ ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
    exact mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith))
      (isCircularDensity_counterexampleDensity.nonneg θ)
  have hsh_r : 0 ≤ ∫ θ in (π / 6)..(π / 3), F θ := by
    refine intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ hθ => ?_
    have hc := hcos_ge_half θ ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    exact mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith))
      (isCircularDensity_counterexampleDensity.nonneg θ)
  have htail_bound : ∀ θ, Real.cos θ ≤ 1 / 2 → -(15 * Real.exp 12 / (16 * π)) ≤ F θ := by
    intro θ hc
    have hexp_le : Real.exp (24 * Real.cos θ) ≤ Real.exp 12 :=
      Real.exp_le_exp.2 (by linarith)
    have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hd_le : counterexampleDensity θ ≤ 3 / (4 * π) := by
      dsimp only [counterexampleDensity]
      have h2 : 1 - 2⁻¹ * Real.cos θ ≤ 3 / 2 := by linarith
      have hpi : (0 : ℝ) < 2 * π := by positivity
      rw [show (3 / (4 * π) : ℝ) = (3 / 2) / (2 * π) by ring]
      exact div_le_div_of_nonneg_right h2 (le_of_lt hpi)
    have hd_nn : 0 ≤ counterexampleDensity θ := isCircularDensity_counterexampleDensity.nonneg θ
    have h1 : -(5 / 4) * Real.exp 12 ≤ Real.exp (24 * Real.cos θ) * (Real.cos θ - 4⁻¹) := by
      nlinarith [Real.exp_pos (24 * Real.cos θ)]
    have h2 : -(5 / 4) * Real.exp 12 * (3 / (4 * π)) ≤
        Real.exp (24 * Real.cos θ) * (Real.cos θ - 4⁻¹) * counterexampleDensity θ := by
      have hneg_prod : -(5 / 4) * Real.exp 12 * (3 / (4 * π)) ≤
          -(5 / 4) * Real.exp 12 * counterexampleDensity θ := by
        nlinarith [Real.exp_pos 12]
      exact le_trans hneg_prod (mul_le_mul_of_nonneg_right h1 hd_nn)
    dsimp only [F]
    linarith [show -(15 * Real.exp 12 / (16 * π)) = -(5 / 4) * Real.exp 12 * (3 / (4 * π)) by ring]
  have htail_l : -(5 / 8) * Real.exp 12 ≤ ∫ θ in -π..(-π / 3), F θ := by
    have hle : (∫ θ in -π..(-π / 3), -(15 * Real.exp 12 / (16 * π))) ≤
        ∫ θ in -π..(-π / 3), F θ :=
      intervalIntegral.integral_mono_on (by linarith [pi_pos]) intervalIntegrable_const
        (hF_int _ _) fun θ hθ => htail_bound θ (hcos_le_half_neg θ hθ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hpi : (π : ℝ) ≠ 0 := ne_of_gt pi_pos
    have hval : (-π / 3 - -π) * -(15 * Real.exp 12 / (16 * π)) = -(5 / 8) * Real.exp 12 := by
      field_simp [hpi]; ring
    linarith
  have htail_r : -(5 / 8) * Real.exp 12 ≤ ∫ θ in (π / 3)..π, F θ := by
    have hle : (∫ θ in (π / 3)..π, -(15 * Real.exp 12 / (16 * π))) ≤
        ∫ θ in (π / 3)..π, F θ :=
      intervalIntegral.integral_mono_on (by linarith [pi_pos]) intervalIntegrable_const
        (hF_int _ _) fun θ hθ => htail_bound θ (hcos_le_half_pos θ hθ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hpi : (π : ℝ) ≠ 0 := ne_of_gt pi_pos
    have hval : (π - π / 3) * -(15 * Real.exp 12 / (16 * π)) = -(5 / 8) * Real.exp 12 := by
      field_simp [hpi]; ring
    linarith
  have hexp6 : (64 : ℝ) ≤ Real.exp 6 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h6 : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
    rw [← Real.exp_nat_mul] at h6
    norm_num at h6
    exact h6
  have hexp18 : 64 * Real.exp 12 ≤ Real.exp 18 := by
    have : Real.exp 18 = Real.exp 6 * Real.exp 12 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_pos 12]
  have htot : 0 < Real.exp 18 / 24 - (5 / 4) * Real.exp 12 := by
    nlinarith [Real.exp_pos 12]
  linarith

/-- Counterexample showing that the unshifted KL lower bound can be strictly positive even when
`g = h₁` (so `I(g | h₁) = 0`) and `(μ, κ)` solve the unshifted moment equation for
`h₁(θ) = (1 - (1/2) cos θ) / (2π)`, `σ = 1`, `k = 1`, `μ = ![π]`, `ψ₁ = -1/4`. -/
theorem theorem_c100_unshifted_kl_ineq_counterexample :
    let h₁ : ℝ → ℝ := fun θ => (1 - 2⁻¹ * Real.cos θ) / (2 * π)
    let μ : Fin 1 → ℝ := ![π]
    ∃ κ : Fin 1 → ℝ, 0 < κ 0 ∧
      SatisfiesConstraint h₁ 1 (-1 / 4 : ℂ) ∧
      (![(-1 / 4 : ℝ), 0] =
        (1 ^ 2 : ℝ) • (rotMatrix (1 * μ 0)).mulVec
          ![gvmA 1 (gvmDelta μ) κ h₁, gvmB 1 (gvmDelta μ) κ h₁]) ∧
      0 < -(1 ^ 2 : ℝ) * Real.log (gvmG 0 (gvmDelta μ) κ h₁) +
        κ 0 * ((-1 / 4 : ℝ) * Real.cos (1 * μ 0) + 0 * Real.sin (1 * μ 0)) := by
  dsimp only
  set h₁ : ℝ → ℝ := counterexampleDensity
  change ∃ κ : Fin 1 → ℝ, 0 < κ 0 ∧
    SatisfiesConstraint h₁ 1 (-1 / 4 : ℂ) ∧
    (![(-1 / 4 : ℝ), 0] =
      (1 ^ 2 : ℝ) • (rotMatrix (1 * (![π] : Fin 1 → ℝ) 0)).mulVec
        ![gvmA 1 (gvmDelta ![π]) κ h₁, gvmB 1 (gvmDelta ![π]) κ h₁]) ∧
    0 < -(1 ^ 2 : ℝ) * Real.log (gvmG 0 (gvmDelta ![π]) κ h₁) +
      κ 0 * ((-1 / 4 : ℝ) * Real.cos (1 * (![π] : Fin 1 → ℝ) 0) +
        0 * Real.sin (1 * (![π] : Fin 1 → ℝ) 0))
  have hh₁ : IsCircularDensity h₁ := isCircularDensity_counterexampleDensity
  have hC : SatisfiesConstraint h₁ 1 (-1 / 4 : ℂ) := by
    rw [satisfiesConstraint_iff_re_im hh₁ 1 (-1 / 4 : ℂ)]
    constructor
    · simp only [Nat.cast_one, one_mul, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re]
      have hpt : ∀ θ : ℝ,
          Real.cos θ * h₁ θ =
            (2 * π)⁻¹ * ((Real.cos θ - 4⁻¹) - 4⁻¹ * Real.cos (2 * θ)) := fun θ => by
        dsimp only [h₁, counterexampleDensity]
        rw [Real.cos_two_mul]
        ring
      rw [intervalIntegral.integral_congr fun θ _ => hpt θ, intervalIntegral.integral_const_mul]
      have hc1 : IntervalIntegrable Real.cos volume (-π) π :=
        Real.continuous_cos.intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun θ => Real.cos (2 * θ)) volume (-π) π :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hc1.sub intervalIntegrable_const) (hc2.const_mul _),
        intervalIntegral.integral_sub hc1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_cos, intervalIntegral.integral_const]
      have hcos2_int : ∫ θ in -π..π, Real.cos (2 * θ) = 0 := by
        have hcomp := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := -π) (b := π)
          (c := (2 : ℝ)) (by norm_num)
        rw [hcomp, integral_cos]
        simp [Real.sin_neg, Real.sin_two_mul]
      rw [hcos2_int]
      simp only [Real.sin_pi, Real.sin_neg, smul_eq_mul, mul_zero, sub_zero, zero_sub]
      have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      have hlen : π - -π = 2 * π := by ring
      rw [hlen]
      field_simp [hpi]
      ring
    · simp only [Nat.cast_one, one_mul, Complex.div_ofNat_im, Complex.neg_im, Complex.one_im,
        neg_zero, zero_div]
      have hneg_h1 : ∀ θ : ℝ, h₁ (-θ) = h₁ θ := fun θ => by
        simp [h₁, counterexampleDensity, Real.cos_neg]
      have hneg := intervalIntegral.integral_comp_neg
        (f := fun θ => Real.sin θ * h₁ θ) (a := -π) (b := π)
      simp only [neg_neg, Real.sin_neg, hneg_h1, neg_mul, intervalIntegral.integral_neg] at hneg
      linarith
  set F : ℝ → ℝ := fun t => gvmA 1 (gvmDelta ![π]) ![t] h₁
  have hF_eq : ∀ t : ℝ,
      F t = (Real.besselI 1 t - 4⁻¹ * Real.besselI 0 t - 4⁻¹ * Real.besselI 2 t) /
        (Real.besselI 0 t - 2⁻¹ * Real.besselI 1 t) := fun t => by
    dsimp only [F]
    rw [gvmA_def, gvmG_one_counterexampleDensity, gvmG_zero_counterexampleDensity]
  have hF_cont : Continuous F := by
    have hb0 : Continuous (Real.besselI (0 : ℝ)) := by
      simpa using Real.continuous_besselI_natCast 0
    have hb1 : Continuous (Real.besselI (1 : ℝ)) := by
      simpa using Real.continuous_besselI_natCast 1
    have hb2 : Continuous (Real.besselI (2 : ℝ)) := by
      simpa using Real.continuous_besselI_natCast 2
    have hnum : Continuous fun t : ℝ =>
        Real.besselI 1 t - 4⁻¹ * Real.besselI 0 t - 4⁻¹ * Real.besselI 2 t :=
      (hb1.sub (continuous_const.mul hb0)).sub (continuous_const.mul hb2)
    have hden : Continuous fun t : ℝ =>
        Real.besselI 0 t - 2⁻¹ * Real.besselI 1 t :=
      hb0.sub (continuous_const.mul hb1)
    have hden_ne : ∀ t : ℝ, Real.besselI 0 t - 2⁻¹ * Real.besselI 1 t ≠ 0 := fun t => by
      rw [← gvmG_zero_counterexampleDensity t]
      exact ne_of_gt (gvmG_zero_pos _ _ hh₁)
    rw [show F = fun t =>
        (Real.besselI 1 t - 4⁻¹ * Real.besselI 0 t - 4⁻¹ * Real.besselI 2 t) /
          (Real.besselI 0 t - 2⁻¹ * Real.besselI 1 t) from funext hF_eq]
    exact hnum.div hden hden_ne
  have hF0 : F 0 = -1 / 4 := by
    rw [hF_eq 0]
    simp [Real.besselI_zero]
    norm_num
  have hF24 : (1 / 4 : ℝ) < F 24 := gvmA_counterexample_at_24_gt
  have hmem : (1 / 4 : ℝ) ∈ Icc (F 0) (F 24) := ⟨by linarith, le_of_lt hF24⟩
  obtain ⟨κ₀, hκ₀_mem, hκ₀_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 24)
    hF_cont.continuousOn hmem
  have hκ₀_pos : 0 < κ₀ := by
    rcases eq_or_lt_of_le hκ₀_mem.1 with h0 | hpos
    · exfalso
      rw [← h0, hF0] at hκ₀_eq
      norm_num at hκ₀_eq
    · exact hpos
  refine ⟨![κ₀], by simpa using hκ₀_pos, hC, ?_, ?_⟩
  · have hB : gvmB 1 (gvmDelta ![π]) ![κ₀] h₁ = 0 := by
      rw [gvmB_def, gvmH_one_counterexampleDensity, zero_div]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
        rotMatrix_mulVec_0, one_pow, one_mul, Real.cos_pi, Real.sin_pi, hB, mul_zero, sub_zero]
      have : gvmA 1 (gvmDelta ![π]) ![κ₀] h₁ = 1 / 4 := hκ₀_eq
      linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
        smul_eq_mul, rotMatrix_mulVec_1, one_pow, one_mul, Real.sin_pi, Real.cos_pi, hB,
        zero_mul, mul_zero, add_zero]
  · simp only [Matrix.cons_val_zero, one_pow, one_mul, Real.cos_pi, Real.sin_pi, mul_zero,
      add_zero]
    set p : ℝ → ℝ := expTiltDensity 1 (le_refl 1) ![0] ![κ₀] h₁
    have hp : IsCircularDensity p :=
      isSpectralDensity_expTiltDensity zero_lt_one (le_refl 1) _ _ hh₁
    have hshift0 : (fun u : ℝ => h₁ (u + (![0] : Fin 1 → ℝ) ⟨0, by omega⟩)) = h₁ := by
      ext u; simp
    have hdelta : gvmDelta (![0] : Fin 1 → ℝ) = gvmDelta (![π] : Fin 1 → ℝ) := by
      ext j; exact Fin.elim0 j
    have hp_acvf : acvfOfSpectral p 1 = (1 / 4 : ℂ) := by
      dsimp only [p]
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
        acvfOfSpectral_expTiltDensity zero_lt_one (le_refl 1) ![0] ![κ₀] hh₁ 1]
      have hμ0 : (![0] : Fin 1 → ℝ) ⟨0, by omega⟩ = 0 := rfl
      rw [hshift0, hμ0]
      simp only [Nat.cast_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, hdelta]
      have hA : gvmA 1 (gvmDelta ![π]) ![κ₀] h₁ = 1 / 4 := hκ₀_eq
      have hB : gvmB 1 (gvmDelta ![π]) ![κ₀] h₁ = 0 := by
        rw [gvmB_def, gvmH_one_counterexampleDensity, zero_div]
      rw [hA, hB]
      norm_num
    have hpC : ∀ r : Fin 1,
        SatisfiesConstraint (expTiltDensity 1 (le_refl 1) ![0] ![κ₀] h₁) (r.1 + 1)
          ((![(1 / 4 : ℂ)] : Fin 1 → ℂ) r) :=
      fun r => by
        fin_cases r
        simpa [p, satisfiesConstraint_def] using hp_acvf
    have h1_fun : (fun θ : ℝ => (1 : ℝ) ^ 2 * h₁ θ) = h₁ := funext fun θ => by simp
    have hre_q : ((1 / 4 : ℂ)).re = 1 / 4 := by norm_num
    have hkl_val := toReal_spectralKL_expTiltDensity zero_lt_one (le_refl 1) ![0] ![κ₀] hh₁
      ![(1 / 4 : ℂ)] hpC
    rw [h1_fun] at hkl_val
    simp only [one_pow, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_add,
      Matrix.cons_val_zero, Real.cos_zero, Real.sin_zero, mul_zero, add_zero, mul_one,
      hre_q, hshift0, hdelta] at hkl_val
    change (spectralKL p h₁).toReal = _ at hkl_val
    have hkl_ne_top : spectralKL p h₁ ≠ ⊤ := by
      simpa only [h1_fun] using
        spectralKL_expTiltDensity_ne_top zero_lt_one (le_refl 1) ![0] ![κ₀] hh₁
    have hkl_ne_zero : spectralKL p h₁ ≠ 0 := by
      intro h0
      have hae := (spectralKL_eq_zero_iff hp hh₁).1 h0
      have hp_cont : Continuous p := by
        have hpeq : p = fun θ => (gvmG 0 (gvmDelta ![π]) ![κ₀] h₁)⁻¹ *
            Real.exp (κ₀ * Real.cos θ) * h₁ θ := by
          ext θ
          simp [p, expTiltDensity_def, hdelta]
        rw [hpeq]
        unfold h₁ counterexampleDensity
        fun_prop
      have hh_cont : Continuous h₁ := by
        unfold h₁ counterexampleDensity
        fun_prop
      have heqOn := eqOn_Ioo_of_ae_eq_Ioc hp_cont hh_cont hae
      have h0_eq := heqOn (show (0 : ℝ) ∈ Ioo (-π) π by constructor <;> linarith [pi_pos])
      have hpi2_eq := heqOn (show (π / 2 : ℝ) ∈ Ioo (-π) π by constructor <;> linarith [pi_pos])
      simp only [p, expTiltDensity_def, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_add,
        one_mul, Matrix.cons_val_zero, sub_zero, Real.cos_zero, Real.cos_pi_div_two, mul_one,
        mul_zero, Real.exp_zero, hdelta, one_pow] at h0_eq hpi2_eq
      have hh0_pos : 0 < h₁ 0 := by
        simp only [h₁, counterexampleDensity, Real.cos_zero]
        positivity
      have hhpi2_pos : 0 < h₁ (π / 2) := by
        simp only [h₁, counterexampleDensity, Real.cos_pi_div_two, mul_zero, sub_zero]
        positivity
      have hc0 : (gvmG 0 (gvmDelta ![π]) ![κ₀] h₁)⁻¹ * Real.exp κ₀ = 1 :=
        mul_right_cancel₀ (ne_of_gt hh0_pos) (by simpa using h0_eq)
      have hcpi2 : (gvmG 0 (gvmDelta ![π]) ![κ₀] h₁)⁻¹ = 1 :=
        mul_right_cancel₀ (ne_of_gt hhpi2_pos) (by simpa using hpi2_eq)
      rw [hcpi2, one_mul, Real.exp_eq_one_iff] at hc0
      linarith
    have hkl_pos : 0 < (spectralKL p h₁).toReal :=
      ENNReal.toReal_pos hkl_ne_zero hkl_ne_top
    linarith

/-! ### Part D: Maximum-Entropy `GvM_k` Spectral Distribution (Corollary) -/

/-- The `GvM_k` spectral density always has finite spectral KL information with respect to the
uniform spectral density `u_σ`. -/
theorem spectralKL_gvmSpectralDensity_ne_top {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) :
    spectralKL (gvmSpectralDensity σ μ κ) (uniformSpectralDensity σ) ≠ ⊤ := by
  have hp_eq : expTiltDensity σ hk μ κ (uniformSpectralDensity 1) = gvmSpectralDensity σ μ κ :=
    funext fun θ => expTiltDensity_uniform σ hk μ κ θ
  have hu_eq : (fun θ => σ ^ 2 * uniformSpectralDensity 1 θ) = uniformSpectralDensity σ :=
    funext fun θ => (uniformSpectralDensity_scale σ θ).symm
  simpa only [hp_eq, hu_eq] using
    spectralKL_expTiltDensity_ne_top hσ hk μ κ (isSpectralDensity_uniform zero_lt_one)

/-- Upper bound on Shannon's spectral entropy under autocovariance constraints `C_r`
(`r = 1, ..., k`), with equality if and only if `g` agrees a.e. with `gvmSpectralDensity`. -/
theorem corollary_c22_part2 {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) {g : ℝ → ℝ} (hg : IsSpectralDensity σ g)
    (hfin : spectralKL g (uniformSpectralDensity σ) ≠ ⊤)
    (ψ : Fin k → ℂ)
    (hgC : ∀ r : Fin k, SatisfiesConstraint g (r.1 + 1) (ψ r))
    (hfC : ∀ r : Fin k, SatisfiesConstraint (gvmSpectralDensity σ μ κ) (r.1 + 1) (ψ r)) :
    let U : ℝ :=
      σ ^ 2 * Real.log (gvmGUnif 0 (gvmDelta μ) κ) -
        ∑ r : Fin k,
          κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
            (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r))
    spectralEntropy σ g ≤ U ∧
      (spectralEntropy σ g = U ↔
        g =ᵐ[volume.restrict (Ioc (-π) π)] gvmSpectralDensity σ μ κ) := by
  intro U
  have hu1 : IsCircularDensity (uniformSpectralDensity 1) := isSpectralDensity_uniform zero_lt_one
  have hp_eq : expTiltDensity σ hk μ κ (uniformSpectralDensity 1) = gvmSpectralDensity σ μ κ :=
    funext fun θ => expTiltDensity_uniform σ hk μ κ θ
  have hu_eq : (fun θ => σ ^ 2 * uniformSpectralDensity 1 θ) = uniformSpectralDensity σ :=
    funext fun θ => (uniformSpectralDensity_scale σ θ).symm
  have hshift : (fun u => uniformSpectralDensity 1 (u + μ ⟨0, by omega⟩)) =
      uniformSpectralDensity 1 := funext fun u => by simp [uniformSpectralDensity_apply]
  have hfin' : spectralKL g (fun θ => σ ^ 2 * uniformSpectralDensity 1 θ) ≠ ⊤ := by
    rwa [hu_eq]
  have hpC' : ∀ r : Fin k,
      SatisfiesConstraint (expTiltDensity σ hk μ κ (uniformSpectralDensity 1)) (r.1 + 1) (ψ r) := by
    simpa only [hp_eq] using hfC
  obtain ⟨hle, hiff⟩ := theorem_c100_part2_real hσ hk μ κ hu1 hg hfin' ψ hgC hpC'
  rw [hu_eq, hshift, ← gvmGUnif_def] at hle hiff
  rw [hp_eq] at hiff
  rw [spectralEntropy_eq_neg_toReal_spectralKL hg hfin]
  have hU : -U = -σ ^ 2 * Real.log (gvmGUnif 0 (gvmDelta μ) κ) +
      ∑ r : Fin k,
        κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
          (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r)) := by
    dsimp only [U]; ring
  refine ⟨by linarith, ?_⟩
  rw [← hiff]
  constructor <;> intro h <;> linarith

/-- Maximum-entropy characterization of the `GvM_k` spectral density: under autocovariance
constraints `C_r` (`r = 1, ..., k`), `gvmSpectralDensity` uniquely maximizes `spectralEntropy` up
to a.e. equality on `(-π, π]`. -/
theorem corollary_c22_part1 {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) (ψ : Fin k → ℂ)
    (hfC : ∀ r : Fin k, SatisfiesConstraint (gvmSpectralDensity σ μ κ) (r.1 + 1) (ψ r)) :
    IsSpectralDensity σ (gvmSpectralDensity σ μ κ) ∧
      (∀ r : Fin k, SatisfiesConstraint (gvmSpectralDensity σ μ κ) (r.1 + 1) (ψ r)) ∧
      (∀ g : ℝ → ℝ, IsSpectralDensity σ g →
        spectralKL g (uniformSpectralDensity σ) ≠ ⊤ →
        (∀ r : Fin k, SatisfiesConstraint g (r.1 + 1) (ψ r)) →
        spectralEntropy σ g ≤ spectralEntropy σ (gvmSpectralDensity σ μ κ) ∧
        (spectralEntropy σ g = spectralEntropy σ (gvmSpectralDensity σ μ κ) ↔
          g =ᵐ[volume.restrict (Ioc (-π) π)] gvmSpectralDensity σ μ κ)) := by
  have hf := isSpectralDensity_gvmSpectralDensity hσ hk μ κ
  have hfin_f := spectralKL_gvmSpectralDensity_ne_top hσ hk μ κ
  have hval :
      spectralEntropy σ (gvmSpectralDensity σ μ κ) =
        σ ^ 2 * Real.log (gvmGUnif 0 (gvmDelta μ) κ) -
          ∑ r : Fin k,
            κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
              (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r)) :=
    (corollary_c22_part2 hσ hk μ κ hf hfin_f ψ hfC hfC).2.2 Filter.EventuallyEq.rfl
  refine ⟨hf, hfC, fun g hg hfin hgC => ?_⟩
  rw [hval]
  exact corollary_c22_part2 hσ hk μ κ hg hfin ψ hgC hfC

/-- Autocovariance function of the `GvM_k` spectral density in rotation-matrix form together with
Hermitian symmetry `ψ(-r) = conj(ψ(r))`. -/
theorem corollary_c22_part4 {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) (r : ℕ) :
    ![(acvfOfSpectral (gvmSpectralDensity σ μ κ) r).re,
      (acvfOfSpectral (gvmSpectralDensity σ μ κ) r).im] =
      σ ^ 2 • (rotMatrix ((r : ℝ) * μ ⟨0, by omega⟩)).mulVec
        ![gvmAUnif r (gvmDelta μ) κ, gvmBUnif r (gvmDelta μ) κ] ∧
    acvfOfSpectral (gvmSpectralDensity σ μ κ) (-(r : ℤ)) =
      conj (acvfOfSpectral (gvmSpectralDensity σ μ κ) r) := by
  have hp_eq : expTiltDensity σ hk μ κ (uniformSpectralDensity 1) = gvmSpectralDensity σ μ κ :=
    funext fun θ => expTiltDensity_uniform σ hk μ κ θ
  have hshift : (fun u => uniformSpectralDensity 1 (u + μ ⟨0, by omega⟩)) =
      uniformSpectralDensity 1 := funext fun u => by simp [uniformSpectralDensity_apply]
  refine ⟨?_, acvfOfSpectral_neg (isSpectralDensity_gvmSpectralDensity hσ hk μ κ) r⟩
  have hsat : SatisfiesConstraint (expTiltDensity σ hk μ κ (uniformSpectralDensity 1)) r
      (acvfOfSpectral (gvmSpectralDensity σ μ κ) r) := by
    rw [satisfiesConstraint_def, hp_eq]
  have h := (satisfiesConstraint_expTiltDensity_iff hσ hk μ κ
    (isSpectralDensity_uniform zero_lt_one) r _).1 hsat
  simpa only [hshift, ← gvmAUnif_def, ← gvmBUnif_def] using h

/-- Explicit formula for Shannon's spectral entropy of the `GvM_k` spectral density in terms of
`G_0^{(k)}`, `A_r^{(k)}`, `B_r^{(k)}`, and the phase differences `δ_j` (with the `r ≥ 2` sum
automatically empty when `k = 1`). -/
theorem corollary_c22_part3 {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) :
    spectralEntropy σ (gvmSpectralDensity σ μ κ) =
      σ ^ 2 * (Real.log (gvmGUnif 0 (gvmDelta μ) κ) -
        κ ⟨0, by omega⟩ * gvmAUnif 1 (gvmDelta μ) κ -
        ∑ j : Fin (k - 1),
          κ ⟨j.1 + 1, by omega⟩ *
            (gvmAUnif (j.1 + 2) (gvmDelta μ) κ * Real.cos (((j.1 : ℝ) + 2) * gvmDelta μ j) -
             gvmBUnif (j.1 + 2) (gvmDelta μ) κ * Real.sin (((j.1 : ℝ) + 2) * gvmDelta μ j))) := by
  set ψ : Fin k → ℂ := fun r => acvfOfSpectral (gvmSpectralDensity σ μ κ) (r.1 + 1)
  have hf := isSpectralDensity_gvmSpectralDensity hσ hk μ κ
  have hfin_f := spectralKL_gvmSpectralDensity_ne_top hσ hk μ κ
  have hfC : ∀ r : Fin k, SatisfiesConstraint (gvmSpectralDensity σ μ κ) (r.1 + 1) (ψ r) :=
    fun r => by rw [satisfiesConstraint_def]; push_cast; rfl
  have hbase :
      spectralEntropy σ (gvmSpectralDensity σ μ κ) =
        σ ^ 2 * Real.log (gvmGUnif 0 (gvmDelta μ) κ) -
          ∑ r : Fin k,
            κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
              (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r)) :=
    (corollary_c22_part2 hσ hk μ κ hf hfin_f ψ hfC hfC).2.2 Filter.EventuallyEq.rfl
  rw [hbase]
  have hterm : ∀ r : Fin k,
      (ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
        (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r) =
      σ ^ 2 * (gvmAUnif (r.1 + 1) (gvmDelta μ) κ *
          Real.cos (((r.1 : ℝ) + 1) * (μ ⟨0, by omega⟩ - μ r)) -
        gvmBUnif (r.1 + 1) (gvmDelta μ) κ *
          Real.sin (((r.1 : ℝ) + 1) * (μ ⟨0, by omega⟩ - μ r))) := by
    intro r
    have h4 := (corollary_c22_part4 hσ hk μ κ (r.1 + 1)).1
    have hre := congrFun h4 0
    have him := congrFun h4 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      rotMatrix_mulVec_0, rotMatrix_mulVec_1, Nat.cast_add, Nat.cast_one] at hre him
    change (ψ r).re = _ at hre
    change (ψ r).im = _ at him
    rw [hre, him, mul_sub ((r.1 : ℝ) + 1), Real.cos_sub, Real.sin_sub]
    ring
  have hsum_split :
      (∑ r : Fin k,
          κ r * ((ψ r).re * Real.cos (((r.1 : ℝ) + 1) * μ r) +
            (ψ r).im * Real.sin (((r.1 : ℝ) + 1) * μ r))) =
        σ ^ 2 * (κ ⟨0, by omega⟩ * gvmAUnif 1 (gvmDelta μ) κ +
          ∑ j : Fin (k - 1),
            κ ⟨j.1 + 1, by omega⟩ *
              (gvmAUnif (j.1 + 2) (gvmDelta μ) κ * Real.cos (((j.1 : ℝ) + 2) * gvmDelta μ j) -
               gvmBUnif (j.1 + 2) (gvmDelta μ) κ * Real.sin (((j.1 : ℝ) + 2) * gvmDelta μ j))) := by
    simp_rw [hterm]
    have hpull :
        (∑ r : Fin k,
            κ r * (σ ^ 2 * (gvmAUnif (r.1 + 1) (gvmDelta μ) κ *
                Real.cos (((r.1 : ℝ) + 1) * (μ ⟨0, by omega⟩ - μ r)) -
              gvmBUnif (r.1 + 1) (gvmDelta μ) κ *
                Real.sin (((r.1 : ℝ) + 1) * (μ ⟨0, by omega⟩ - μ r))))) =
          σ ^ 2 * ∑ r : Fin k,
            κ r * (gvmAUnif (r.1 + 1) (gvmDelta μ) κ *
                Real.cos (((r.1 : ℝ) + 1) * (μ ⟨0, by omega⟩ - μ r)) -
              gvmBUnif (r.1 + 1) (gvmDelta μ) κ *
                Real.sin (((r.1 : ℝ) + 1) * (μ ⟨0, by omega⟩ - μ r))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpull]
    congr 1
    set F : Fin k → ℝ := fun r =>
      κ r * (gvmAUnif (r.1 + 1) (gvmDelta μ) κ *
          Real.cos (((r.1 : ℝ) + 1) * (μ ⟨0, by omega⟩ - μ r)) -
        gvmBUnif (r.1 + 1) (gvmDelta μ) κ *
          Real.sin (((r.1 : ℝ) + 1) * (μ ⟨0, by omega⟩ - μ r)))
    have hsplit : ∑ r : Fin k, F r =
        F ⟨0, by omega⟩ + ∑ j : Fin (k - 1), F ⟨j.1 + 1, by omega⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
      congr 1
      symm
      refine Finset.sum_nbij (fun j : Fin (k - 1) => (⟨j.1 + 1, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro j _
        simp [Fin.ext_iff]
      · intro a _ b _ heq
        exact Fin.ext (by simpa [Fin.ext_iff] using heq)
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hr
        have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
        refine ⟨⟨r.1 - 1, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _),
          Fin.ext (by dsimp; omega)⟩
      · intro j _; rfl
    rw [hsplit]
    congr 1
    · simp [F]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [F]
      have hj : ((j.1 + 1 : ℕ) : ℝ) + 1 = (j.1 : ℝ) + 2 := by push_cast; ring
      rw [hj, cos_mul_gvmDelta, sin_mul_gvmDelta]
  rw [hsum_split]
  ring

/-! ### Part E: Von Mises (`k = 1`) Spectrum, Axial Symmetry, and Non-Vacuity -/

/-- Spectral entropy of the von Mises (`k = 1`) spectral density in terms of modified Bessel
functions `I_0` and `I_1`. -/
theorem example_vm_spectralEntropy {σ : ℝ} (hσ : 0 < σ) (μ κ : Fin 1 → ℝ) :
    spectralEntropy σ (gvmSpectralDensity σ μ κ) =
      σ ^ 2 * (Real.log (Real.besselI 0 (κ 0)) -
        κ 0 * (Real.besselI 1 (κ 0) / Real.besselI 0 (κ 0))) := by
  rw [corollary_c22_part3 hσ (le_refl 1) μ κ,
    Finset.sum_eq_zero (fun j _ => (Nat.not_lt_zero _ j.2).elim), sub_zero]
  rw [gvmGUnif_one_eq_besselI 0 (gvmDelta μ) κ, gvmAUnif_one_eq_div 1 (gvmDelta μ) κ]
  simp

/-- Autocovariance function of the von Mises (`k = 1`) spectral density in terms of modified Bessel
functions `I_r` and `I_0`. -/
theorem example_vm_acvf {σ : ℝ} (hσ : 0 < σ) (μ κ : Fin 1 → ℝ) (r : ℕ) :
    (acvfOfSpectral (gvmSpectralDensity σ μ κ) r).re =
      σ ^ 2 * (Real.besselI r (κ 0) / Real.besselI 0 (κ 0)) * Real.cos ((r : ℝ) * μ 0) ∧
    (acvfOfSpectral (gvmSpectralDensity σ μ κ) r).im =
      σ ^ 2 * (Real.besselI r (κ 0) / Real.besselI 0 (κ 0)) * Real.sin ((r : ℝ) * μ 0) ∧
    acvfOfSpectral (gvmSpectralDensity σ μ κ) (-(r : ℤ)) =
      conj (acvfOfSpectral (gvmSpectralDensity σ μ κ) r) := by
  obtain ⟨h4, hneg⟩ := corollary_c22_part4 hσ (le_refl 1) μ κ r
  have hre := congrFun h4 0
  have him := congrFun h4 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
    rotMatrix_mulVec_0, rotMatrix_mulVec_1, gvmAUnif_one_eq_div, gvmBUnif_one_eq_zero,
    mul_zero, sub_zero, add_zero] at hre him
  have hμ0 : μ ⟨0, by omega⟩ = μ 0 := rfl
  refine ⟨?_, ?_, hneg⟩
  · rw [hre, hμ0]; ring
  · rw [him, hμ0]; ring

/-- Counterexample refuting the printed claim that a von Mises (`k = 1`, `κ₁ > 0`) spectral density
is axially symmetric (or has real-valued autocovariance function) only when `μ₁ = 0`: at
`μ = ![π]`, `κ = ![1]`, `σ = 1`, the density is even and every autocovariance has zero imaginary
part, yet `μ 0 = π ≠ 0`. -/
theorem example_vm_axialSymmetry_counterexample :
    let μ : Fin 1 → ℝ := ![π]
    let κ : Fin 1 → ℝ := ![1]
    0 < κ 0 ∧ μ 0 ∈ Ioc (-π) π ∧
      (∀ θ, gvmSpectralDensity 1 μ κ (-θ) = gvmSpectralDensity 1 μ κ θ) ∧
      (∀ r : ℤ, (acvfOfSpectral (gvmSpectralDensity 1 μ κ) r).im = 0) ∧
      μ 0 ≠ 0 := by
  refine ⟨by norm_num, ⟨by simp; linarith [pi_pos], by simp⟩, ?_, ?_, by simp⟩
  · intro θ
    simp only [gvmSpectralDensity_def, gvmCircularDensity_def, Fin.sum_univ_one, Fin.val_zero,
      Nat.cast_zero, zero_add, one_mul, Matrix.cons_val_zero]
    congr 2
    rw [Real.cos_sub_pi, Real.cos_sub_pi, Real.cos_neg]
  · intro r
    rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
    · have him := (example_vm_acvf zero_lt_one ![π] ![1] n).2.1
      simp only [Matrix.cons_val_zero, Real.sin_nat_mul_pi, mul_zero] at him
      exact him
    · rw [acvfOfSpectral_neg (isSpectralDensity_gvmSpectralDensity zero_lt_one (le_refl 1) _ _),
        Complex.conj_im]
      have him := (example_vm_acvf zero_lt_one ![π] ![1] n).2.1
      simp only [Matrix.cons_val_zero, Real.sin_nat_mul_pi, mul_zero] at him
      rw [him, neg_zero]

/-- Corrected axial-symmetry and real-valued autocovariance characterization for the von Mises
(`k = 1`) spectral density with `κ 0 > 0` and `μ 0 ∈ (-π, π]`: both conditions hold if and only if
`μ 0 = 0 ∨ μ 0 = π`. -/
theorem example_vm_axialSymmetry_iff {σ : ℝ} (hσ : 0 < σ) (μ κ : Fin 1 → ℝ)
    (hκ : 0 < κ 0) (hμ : μ 0 ∈ Ioc (-π) π) :
    ((∀ θ, gvmSpectralDensity σ μ κ (-θ) = gvmSpectralDensity σ μ κ θ) ↔
      (μ 0 = 0 ∨ μ 0 = π)) ∧
    ((∀ r : ℤ, (acvfOfSpectral (gvmSpectralDensity σ μ κ) r).im = 0) ↔
      (μ 0 = 0 ∨ μ 0 = π)) := by
  have hG : 0 < gvmGUnif 0 (gvmDelta μ) κ := gvmGUnif_zero_pos _ _
  have hconst_ne : σ ^ 2 * (2 * π * gvmGUnif 0 (gvmDelta μ) κ)⁻¹ ≠ 0 := by positivity
  constructor
  · constructor
    · intro heven
      have hval := heven (π / 2)
      simp only [gvmSpectralDensity_def, gvmCircularDensity_def, Fin.sum_univ_one, Fin.val_zero,
        Nat.cast_zero, zero_add, one_mul, ← mul_assoc] at hval
      have hexp : Real.exp (κ 0 * Real.cos (-(π / 2) - μ 0)) =
          Real.exp (κ 0 * Real.cos (π / 2 - μ 0)) := mul_left_cancel₀ hconst_ne hval
      have harg : κ 0 * Real.cos (-(π / 2) - μ 0) = κ 0 * Real.cos (π / 2 - μ 0) :=
        Real.exp_injective hexp
      have hcos : Real.cos (-(π / 2) - μ 0) = Real.cos (π / 2 - μ 0) :=
        mul_left_cancel₀ (ne_of_gt hκ) harg
      have h1 : Real.cos (-(π / 2) - μ 0) = -Real.sin (μ 0) := by
        rw [show -(π / 2) - μ 0 = -(μ 0 + π / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]
      have h2 : Real.cos (π / 2 - μ 0) = Real.sin (μ 0) := Real.cos_pi_div_two_sub _
      rw [h1, h2] at hcos
      exact eq_zero_or_pi_of_sin_eq_zero hμ (by linarith)
    · rintro (h0 | hpi) θ
      · simp only [gvmSpectralDensity_def, gvmCircularDensity_def, Fin.sum_univ_one, Fin.val_zero,
          Nat.cast_zero, zero_add, one_mul, h0, sub_zero, Real.cos_neg]
      · simp only [gvmSpectralDensity_def, gvmCircularDensity_def, Fin.sum_univ_one, Fin.val_zero,
          Nat.cast_zero, zero_add, one_mul, hpi, Real.cos_sub_pi, Real.cos_neg]
  · constructor
    · intro him
      have h1 := him 1
      have hform := (example_vm_acvf hσ μ κ 1).2.1
      simp only [Nat.cast_one, one_mul] at hform
      rw [hform] at h1
      have hI0 : 0 < Real.besselI 0 (κ 0) := Real.besselI_zero_left_pos (κ 0)
      have hI1 : 0 < Real.besselI 1 (κ 0) := Real.besselI_pos (by norm_num) hκ
      have hcoef : σ ^ 2 * (Real.besselI 1 (κ 0) / Real.besselI 0 (κ 0)) ≠ 0 := by positivity
      have hsin : Real.sin (μ 0) = 0 := (mul_eq_zero.1 h1).resolve_left hcoef
      exact eq_zero_or_pi_of_sin_eq_zero hμ hsin
    · rintro (h0 | hpi) r
      · rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
        · have him := (example_vm_acvf hσ μ κ n).2.1
          rw [h0, mul_zero, Real.sin_zero, mul_zero] at him
          exact him
        · rw [acvfOfSpectral_neg (isSpectralDensity_gvmSpectralDensity hσ (le_refl 1) _ _),
            Complex.conj_im]
          have him := (example_vm_acvf hσ μ κ n).2.1
          rw [h0, mul_zero, Real.sin_zero, mul_zero] at him
          rw [him, neg_zero]
      · rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
        · have him := (example_vm_acvf hσ μ κ n).2.1
          rw [hpi, Real.sin_nat_mul_pi, mul_zero] at him
          exact him
        · rw [acvfOfSpectral_neg (isSpectralDensity_gvmSpectralDensity hσ (le_refl 1) _ _),
            Complex.conj_im]
          have him := (example_vm_acvf hσ μ κ n).2.1
          rw [hpi, Real.sin_nat_mul_pi, mul_zero] at him
          rw [him, neg_zero]

/-- Concrete non-vacuity witness (`k = 2`, `σ = 2`, `μ = ![π / 3, π / 6]`, `κ = ![1, 1 / 2]`)
demonstrating that all hypotheses of the minimum-KL and maximum-entropy theorems hold jointly on a
strictly non-uniform `GvM_2` spectral density with strictly negative spectral entropy. -/
theorem theorem_c100_corollary_c22_nonvacuous :
    let σ : ℝ := 2
    let μ : Fin 2 → ℝ := ![π / 3, π / 6]
    let κ : Fin 2 → ℝ := ![1, 1 / 2]
    let f : ℝ → ℝ := gvmSpectralDensity σ μ κ
    let ψ : Fin 2 → ℂ := fun r => acvfOfSpectral f (r.1 + 1)
    0 < σ ∧
      IsSpectralDensity σ f ∧
      spectralKL f (uniformSpectralDensity σ) ≠ ⊤ ∧
      (∀ r : Fin 2, SatisfiesConstraint f (r.1 + 1) (ψ r)) ∧
      spectralEntropy σ f < 0 := by
  set σ : ℝ := 2
  set μ : Fin 2 → ℝ := ![π / 3, π / 6]
  set κ : Fin 2 → ℝ := ![1, 1 / 2]
  set f : ℝ → ℝ := gvmSpectralDensity σ μ κ
  have hσ : 0 < σ := by norm_num
  have hf : IsSpectralDensity σ f := isSpectralDensity_gvmSpectralDensity hσ (by norm_num) μ κ
  have hfin : spectralKL f (uniformSpectralDensity σ) ≠ ⊤ :=
    spectralKL_gvmSpectralDensity_ne_top hσ (by norm_num) μ κ
  refine ⟨hσ, hf, hfin, fun _ => by rw [satisfiesConstraint_def]; push_cast; rfl, ?_⟩
  have hle : spectralEntropy σ f ≤ 0 := spectralEntropy_nonpos hf hfin
  refine lt_of_le_of_ne hle ?_
  intro h0
  have hae := (spectralEntropy_eq_zero_iff hf hfin).1 h0
  have hf_cont : Continuous f := by
    have hfeq : f = fun θ => σ ^ 2 * gvmCircularDensity μ κ θ := funext fun θ =>
      gvmSpectralDensity_def σ μ κ θ
    rw [hfeq]
    exact continuous_const.mul (continuous_gvmCircularDensity μ κ)
  have hu_cont : Continuous (uniformSpectralDensity σ) := by
    rw [uniformSpectralDensity_def]
    exact continuous_const
  have heqOn := eqOn_Ioo_of_ae_eq_Ioc hf_cont hu_cont hae
  have h0_eq := heqOn (show (0 : ℝ) ∈ Ioo (-π) π by constructor <;> linarith [pi_pos])
  have hpi3_eq := heqOn (show (π / 3 : ℝ) ∈ Ioo (-π) π by constructor <;> linarith [pi_pos])
  have hu_eq : uniformSpectralDensity σ (π / 3) = uniformSpectralDensity σ 0 := by
    simp [uniformSpectralDensity_apply]
  have hf_eq : f (π / 3) = f 0 := hpi3_eq.trans (hu_eq.trans h0_eq.symm)
  have hG : 0 < gvmGUnif 0 (gvmDelta μ) κ := gvmGUnif_zero_pos _ _
  have hconst_ne : σ ^ 2 * (2 * π * gvmGUnif 0 (gvmDelta μ) κ)⁻¹ ≠ 0 := by positivity
  simp only [f, gvmSpectralDensity_def, gvmCircularDensity_def, ← mul_assoc] at hf_eq
  have hexp := Real.exp_injective (mul_left_cancel₀ hconst_ne hf_eq)
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add,
    one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, μ, κ] at hexp
  have h1 : Real.cos (π / 3 - π / 3) = 1 := by simp
  have h2 : Real.cos ((1 + 1 : ℝ) * (π / 3 - π / 6)) = 1 / 2 := by
    rw [show (1 + 1 : ℝ) * (π / 3 - π / 6) = π / 3 by ring, Real.cos_pi_div_three]
  have h3 : Real.cos (0 - π / 3) = 1 / 2 := by
    rw [zero_sub, Real.cos_neg, Real.cos_pi_div_three]
  have h4 : Real.cos ((1 + 1 : ℝ) * (0 - π / 6)) = 1 / 2 := by
    rw [show (1 + 1 : ℝ) * (0 - π / 6) = -(π / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  rw [h1, h2, h3, h4] at hexp
  norm_num at hexp

end Papers.arxiv_2101_08529
