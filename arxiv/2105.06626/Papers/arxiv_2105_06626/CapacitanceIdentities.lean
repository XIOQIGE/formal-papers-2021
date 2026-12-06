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

public import Papers.arxiv_2105_06626.AsymptoticTheta

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double-Layer Capacitance Exact Representations and Super-Critical Asymptotics

This module establishes the exact integral-free and trigonometric representations of the
double-layer differential capacitance `Papers.arxiv_2105_06626.doubleLayerCapacitance` from
`(5.01)`, introduces the asymptotic coefficients of `(5.05)` and ``, and proves
the super-critical (`α > 1`) asymptotic expansions (`` (a)), together with the
sharp `λ⁻³` limit and counterexample at the canceling parameter pair `(α, p) = (3, 4 π²)`.

## Main declarations

* `Papers.arxiv_2105_06626.doubleLayerCapacitance_congr`,
  `Papers.arxiv_2105_06626.doubleLayerCapacitance_Icc_eq`,
  `Papers.arxiv_2105_06626.doubleLayerCapacitance_singleIonSol_eq_tan`,
  `Papers.arxiv_2105_06626.doubleLayerCapacitance_singleIonSol_eq_sin`,
  `Papers.arxiv_2105_06626.doubleLayerCapacitance_singleIonSol_eq`: exact closed-form and
  trigonometric representations of `C^+(u_λ; [a, 1])` for `a ∈ [0, 1)`.
* `Papers.arxiv_2105_06626.capacitanceChi1`, `Papers.arxiv_2105_06626.capacitanceChi2`,
  `Papers.arxiv_2105_06626.capacitanceCritLimit`,
  `Papers.arxiv_2105_06626.capacitanceSecondOrderCoeff`: the threshold indicators `χ₁, χ₂`, the
  critical-exponent limit `g(p)`, and the second-order coefficient `H(p)`.
* `Papers.arxiv_2105_06626.theorem_5_1_a_additive`,
  `Papers.arxiv_2105_06626.theorem_5_1_a_lt_three`,
  `Papers.arxiv_2105_06626.theorem_5_1_a_eq_three`,
  `Papers.arxiv_2105_06626.theorem_5_1_a_gt_three`,
  `Papers.arxiv_2105_06626.theorem_5_1_a_eq_three_critical`,
  `Papers.arxiv_2105_06626.theorem_5_1_a`,
  `Papers.arxiv_2105_06626.theorem_5_1_a_counterexample_critical`: super-critical (`α > 1`)
  asymptotic expansions, subcases, sharp `λ⁻³` critical-parameter limit, and disproof of the
  unrestricted multiplicative `(1 + o_λ)` form at `(α, p) = (3, 4 π²)`.

## Source correspondence

* Section 5 (`(5.01)`, `(5.05)`, `` (a)) in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

* In `` `(a)`, the literal multiplicative `(1 + o_λ)` expression at order `λ⁻²`
  has vanishing coefficient `-p / (8 λ²) + π² / (2 λ²) = 0` when `α = 3` and `p = 4 π²`,
  whereas `λ³ (C^+(u_λ; [r_{4π², 3}^λ, 1]) - 1 / 2) → -2 π² ≠ 0`
  (`theorem_5_1_a_eq_three_critical`, `theorem_5_1_a_counterexample_critical`). The additive
  expansion holds for all `α > 1, p > 0` (`theorem_5_1_a_additive`), and the multiplicative
  form holds whenever `α ≠ 3 ∨ p ≠ 4 π²` (`theorem_5_1_a`).
-/

@[expose] public section

open Asymptotics MeasureTheory Set Filter Topology
open scoped intervalIntegral

namespace Papers.arxiv_2105_06626

/-! ### Exact capacitance identities on `[a, 1]` -/

/-- Congruence of `doubleLayerCapacitance` for solutions agreeing on `[0, 1]` and regions
`K ⊆ [0, 1]`. -/
theorem doubleLayerCapacitance_congr {lam : ℝ} {u₁ u₂ : ℝ → ℝ} {K : Set ℝ}
    (hK : K ⊆ Icc (0 : ℝ) 1) (heq : EqOn u₁ u₂ (Icc 0 1)) :
    doubleLayerCapacitance lam u₁ K = doubleLayerCapacitance lam u₂ K := by
  have hclo : closure K ⊆ Icc (0 : ℝ) 1 := isClosed_Icc.closure_subset_iff.mpr hK
  have hint : ∫ r in K, singleIonDensity lam u₁ r / lam =
      ∫ r in K, singleIonDensity lam u₂ r / lam := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) 1)), r ∈ Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [ae_mono (Measure.restrict_mono hK le_rfl) hae] with r hr
    rw [singleIonDensity_congr heq hr]
  have hset : {d : ℝ | ∃ x ∈ closure K, ∃ y ∈ closure K, d = |u₁ x - u₁ y|} =
      {d : ℝ | ∃ x ∈ closure K, ∃ y ∈ closure K, d = |u₂ x - u₂ y|} := by
    ext d
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> refine ⟨x, hx, y, hy, ?_⟩
    · rw [heq (hclo hx), heq (hclo hy)]
    · rw [← heq (hclo hx), ← heq (hclo hy)]
  rw [doubleLayerCapacitance_def, doubleLayerCapacitance_def, hint, hset]

/-- Exact closed-form representation of `doubleLayerCapacitance lam u (Icc a 1)` for `lam > 0`,
`IsSingleIonSol lam u`, and `a ∈ [0, 1)`. -/
theorem doubleLayerCapacitance_Icc_eq {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : IsSingleIonSol lam u) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    doubleLayerCapacitance lam u (Icc a 1) =
      (1 + derivWithin u (Icc 0 1) a / lam) / (u a - u 1) := by
  have ha_Icc : a ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ha
  have hsub : Icc a 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 le_rfl
  have hcont_d : ContinuousOn (fun r ↦ -derivWithin u (Icc 0 1) r / lam) (Icc a 1) := by
    have h1 : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) :=
      (hu.contDiffOn.of_le one_le_two).continuousOn_derivWithin
        (uniqueDiffOn_Icc zero_lt_one) le_rfl
    exact (h1.mono hsub).neg.div_const lam
  have hcont_rho : ContinuousOn (fun r ↦ singleIonDensity lam u r / lam) (Icc a 1) := by
    have hrho : ContinuousOn (singleIonDensity lam u) (Icc 0 1) := by
      have hfn : singleIonDensity lam u =
          fun r ↦ singleIonChargeRatio lam u * Real.exp (-u r) :=
        funext (singleIonDensity_def lam u)
      rw [hfn]
      exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hu.continuousOn.neg)
    exact (hrho.mono hsub).div_const lam
  have hderiv : ∀ r ∈ Ioo a 1,
      HasDerivAt (fun x ↦ -derivWithin u (Icc 0 1) x / lam) (singleIonDensity lam u r / lam) r := by
    intro r hr
    have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hr.1, hr.2⟩
    have hd := (hu.hasDerivWithinAt_derivWithin (Ioo_subset_Icc_self hr01)).hasDerivAt
      (Icc_mem_nhds hr01.1 hr01.2)
    simpa using (hd.neg.div_const lam)
  have hint_eq : ∫ r in Icc a 1, singleIonDensity lam u r / lam =
      1 + derivWithin u (Icc 0 1) a / lam := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.2.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le hcont_d hderiv
      (hcont_rho.intervalIntegrable_of_Icc ha.2.le)
    rw [hftc, hu.derivWithin_one]
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne]
    ring
  have hint_nn : 0 ≤ ∫ r in Icc a 1, singleIonDensity lam u r / lam := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.2.le]
    refine intervalIntegral.integral_nonneg ha.2.le fun r _ ↦ ?_
    have hpos_den : 0 < singleIonDensity lam u r := by
      rw [singleIonDensity_def]
      exact mul_pos (hu.singleIonChargeRatio_pos hlam) (Real.exp_pos (-u r))
    exact (div_pos hpos_den hlam).le
  have hnum : |∫ r in Icc a 1, singleIonDensity lam u r / lam| =
      1 + derivWithin u (Icc 0 1) a / lam := by
    rw [abs_of_nonneg hint_nn, hint_eq]
  have hanti := hu.strictAntiOn hlam
  have h1_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hu_lt : u 1 < u a := hanti ha_Icc h1_Icc ha.2
  have hden : sSup {d : ℝ | ∃ x ∈ closure (Icc a 1), ∃ y ∈ closure (Icc a 1), d = |u x - u y|} =
      u a - u 1 := by
    rw [closure_Icc]
    have hmem : u a - u 1 ∈ {d : ℝ | ∃ x ∈ Icc a 1, ∃ y ∈ Icc a 1, d = |u x - u y|} :=
      ⟨a, left_mem_Icc.mpr ha.2.le, 1, right_mem_Icc.mpr ha.2.le,
        (abs_of_pos (sub_pos.mpr hu_lt)).symm⟩
    have hbd : ∀ d ∈ {d : ℝ | ∃ x ∈ Icc a 1, ∃ y ∈ Icc a 1, d = |u x - u y|}, d ≤ u a - u 1 := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hxa : u x ≤ u a := hanti.antitoneOn ha_Icc (hsub hx) hx.1
      have h1x : u 1 ≤ u x := hanti.antitoneOn (hsub hx) h1_Icc hx.2
      have hya : u y ≤ u a := hanti.antitoneOn ha_Icc (hsub hy) hy.1
      have h1y : u 1 ≤ u y := hanti.antitoneOn (hsub hy) h1_Icc hy.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hbd) (le_csSup ⟨u a - u 1, hbd⟩ hmem)
  rw [doubleLayerCapacitance_def, hnum, hden]

private lemma cos_singleIonTheta_mul_pos {lam a : ℝ} (hlam : 0 < lam) (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < Real.cos (singleIonTheta lam * a) := by
  have hθ := singleIonTheta_mem_Ioo hlam
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have : 0 ≤ singleIonTheta lam * a := mul_nonneg hθ.1.le ha.1
    linarith [Real.pi_pos]
  · calc
      singleIonTheta lam * a ≤ singleIonTheta lam * 1 := mul_le_mul_of_nonneg_left ha.2 hθ.1.le
      _ = singleIonTheta lam := mul_one _
      _ < Real.pi / 2 := hθ.2

/-- Exact tangent-and-sine representation of
`doubleLayerCapacitance lam (singleIonSol lam) (Icc a 1)` valid for all `a ∈ [0, 1)`. -/
theorem doubleLayerCapacitance_singleIonSol_eq_tan {lam : ℝ} (hlam : 0 < lam)
    {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    doubleLayerCapacitance lam (singleIonSol lam) (Icc a 1) =
      (1 - Real.tan (singleIonTheta lam * a) / Real.tan (singleIonTheta lam)) /
        (2 * Real.log (Real.sin (singleIonDelta lam + singleIonTheta lam * (1 - a)) /
          Real.sin (singleIonDelta lam))) := by
  have ha_Icc : a ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ha
  have h1_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hθ := singleIonTheta_mem_Ioo hlam
  have htan_θ : 0 < Real.tan (singleIonTheta lam) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hcos_a : 0 < Real.cos (singleIonTheta lam * a) := cos_singleIonTheta_mul_pos hlam ha_Icc
  have hcos_1 : 0 < Real.cos (singleIonTheta lam) := by
    simpa using cos_singleIonTheta_mul_pos hlam h1_Icc
  rw [doubleLayerCapacitance_Icc_eq hlam (singleIonSol_isSingleIonSol hlam) ha]
  rw [singleIonSol_derivWithin lam ha_Icc]
  have hnum : 1 + -2 * singleIonTheta lam * Real.tan (singleIonTheta lam * a) / lam =
      1 - Real.tan (singleIonTheta lam * a) / Real.tan (singleIonTheta lam) := by
    have hlam_eq : lam = 2 * singleIonTheta lam * Real.tan (singleIonTheta lam) :=
      (two_mul_singleIonTheta_mul_tan hlam).symm
    have hne1 : singleIonTheta lam ≠ 0 := hθ.1.ne'
    have hne2 : Real.tan (singleIonTheta lam) ≠ 0 := htan_θ.ne'
    have hmul : 2 * singleIonTheta lam * Real.tan (singleIonTheta lam * a) / lam =
        Real.tan (singleIonTheta lam * a) / Real.tan (singleIonTheta lam) := by
      have hdiv : lam = 2 * singleIonTheta lam * Real.tan (singleIonTheta lam) := hlam_eq
      rw [div_eq_div_iff hlam.ne' hne2]
      calc
        2 * singleIonTheta lam * Real.tan (singleIonTheta lam * a) * Real.tan (singleIonTheta lam)
            = Real.tan (singleIonTheta lam * a) *
                (2 * singleIonTheta lam * Real.tan (singleIonTheta lam)) := by ring
        _ = Real.tan (singleIonTheta lam * a) * lam := by rw [← hdiv]
    calc
      1 + -2 * singleIonTheta lam * Real.tan (singleIonTheta lam * a) / lam
          = 1 - 2 * singleIonTheta lam * Real.tan (singleIonTheta lam * a) / lam := by ring
      _ = 1 - Real.tan (singleIonTheta lam * a) / Real.tan (singleIonTheta lam) := by rw [hmul]
  have hden : singleIonSol lam a - singleIonSol lam 1 =
      2 * Real.log (Real.sin (singleIonDelta lam + singleIonTheta lam * (1 - a)) /
        Real.sin (singleIonDelta lam)) := by
    rw [singleIonSol_def, singleIonSol_def, mul_one]
    have hsin1 : Real.sin (singleIonDelta lam + singleIonTheta lam * (1 - a)) =
        Real.cos (singleIonTheta lam * a) := by
      rw [singleIonDelta_def, show Real.pi / 2 - singleIonTheta lam +
        singleIonTheta lam * (1 - a) = Real.pi / 2 - singleIonTheta lam * a by ring,
        Real.sin_pi_div_two_sub]
    have hsin2 : Real.sin (singleIonDelta lam) = Real.cos (singleIonTheta lam) := by
      rw [singleIonDelta_def, Real.sin_pi_div_two_sub]
    rw [hsin1, hsin2, Real.log_div hcos_a.ne' hcos_1.ne']
    ring
  rw [hnum, hden]

/-- Exact sine representation of `doubleLayerCapacitance lam (singleIonSol lam) (Icc a 1)`
valid for all `a ∈ [0, 1)`. -/
theorem doubleLayerCapacitance_singleIonSol_eq_sin {lam : ℝ} (hlam : 0 < lam)
    {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    doubleLayerCapacitance lam (singleIonSol lam) (Icc a 1) =
      (Real.sin (singleIonTheta lam * (1 - a)) /
        (Real.cos (singleIonDelta lam) *
          Real.sin (singleIonDelta lam + singleIonTheta lam * (1 - a)))) /
        (2 * Real.log (Real.sin (singleIonDelta lam + singleIonTheta lam * (1 - a)) /
          Real.sin (singleIonDelta lam))) := by
  rw [doubleLayerCapacitance_singleIonSol_eq_tan hlam ha]
  set θ := singleIonTheta lam
  set δ := singleIonDelta lam
  set ε := θ * (1 - a)
  have hθ := singleIonTheta_mem_Ioo hlam
  have hcos_a : 0 < Real.cos (θ * a) := cos_singleIonTheta_mul_pos hlam (Ico_subset_Icc_self ha)
  have hcos_1 : 0 < Real.cos θ := by
    simpa [θ] using cos_singleIonTheta_mul_pos hlam (right_mem_Icc.mpr zero_le_one)
  have hsin_θ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hsin_a : Real.sin (θ * a) = Real.cos (δ + ε) := by
    rw [show δ + ε = Real.pi / 2 - θ * a by simp only [δ, ε, θ, singleIonDelta_def]; ring,
      Real.cos_pi_div_two_sub]
  have hcos_a' : Real.cos (θ * a) = Real.sin (δ + ε) := by
    rw [show δ + ε = Real.pi / 2 - θ * a by simp only [δ, ε, θ, singleIonDelta_def]; ring,
      Real.sin_pi_div_two_sub]
  have hsin_θ' : Real.sin θ = Real.cos δ := by
    rw [show δ = Real.pi / 2 - θ by simp only [δ, θ, singleIonDelta_def],
      Real.cos_pi_div_two_sub]
  have hcos_θ' : Real.cos θ = Real.sin δ := by
    rw [show δ = Real.pi / 2 - θ by simp only [δ, θ, singleIonDelta_def],
      Real.sin_pi_div_two_sub]
  have hnum : 1 - Real.tan (θ * a) / Real.tan θ =
      Real.sin ε / (Real.cos δ * Real.sin (δ + ε)) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin_a, hcos_a', hsin_θ', hcos_θ']
    have h1 : Real.sin (δ + ε) ≠ 0 := by rw [← hcos_a']; exact hcos_a.ne'
    have h2 : Real.cos δ ≠ 0 := by rw [← hsin_θ']; exact hsin_θ.ne'
    have h3 : Real.sin δ ≠ 0 := by rw [← hcos_θ']; exact hcos_1.ne'
    have hsin_eps : Real.sin ε = Real.sin (δ + ε) * Real.cos δ - Real.cos (δ + ε) * Real.sin δ := by
      have hsub := Real.sin_sub (δ + ε) δ
      simpa [add_sub_cancel_left] using hsub
    rw [hsin_eps]
    field_simp [h1, h2, h3]
  rw [hnum]

/-- Exact delta-epsilon trigonometric representation of
`doubleLayerCapacitance lam (singleIonSol lam) (Icc a 1)` for `lam > 0` and `a ∈ (0, 1)`. -/
theorem doubleLayerCapacitance_singleIonSol_eq {lam : ℝ} (hlam : 0 < lam)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    doubleLayerCapacitance lam (singleIonSol lam) (Icc a 1) =
      (1 - Real.tan (singleIonDelta lam) /
          Real.tan (singleIonDelta lam + singleIonTheta lam * (1 - a))) /
        (2 * Real.log (Real.sin (singleIonDelta lam + singleIonTheta lam * (1 - a)) /
          Real.sin (singleIonDelta lam))) := by
  rw [doubleLayerCapacitance_singleIonSol_eq_tan hlam (Ioo_subset_Ico_self ha)]
  set θ := singleIonTheta lam
  set δ := singleIonDelta lam
  set ε := θ * (1 - a)
  have htan1 : Real.tan δ = (Real.tan θ)⁻¹ := by
    rw [show δ = Real.pi / 2 - θ by simp only [δ, θ, singleIonDelta_def],
      Real.tan_pi_div_two_sub]
  have htan2 : Real.tan (δ + ε) = (Real.tan (θ * a))⁻¹ := by
    rw [show δ + ε = Real.pi / 2 - θ * a by simp only [δ, ε, θ, singleIonDelta_def]; ring,
      Real.tan_pi_div_two_sub]
  rw [htan1, htan2, inv_div_inv]

/-! ### Theorem 5.1 coefficients and threshold indicators -/

/-- Threshold indicator `χ₁(α) = 1` for `α ≤ 3` and `0` for `α > 3`. -/
noncomputable def capacitanceChi1 (alpha : ℝ) : ℝ :=
  if alpha ≤ 3 then 1 else 0

theorem capacitanceChi1_def (alpha : ℝ) :
    capacitanceChi1 alpha = if alpha ≤ 3 then 1 else 0 :=
  rfl

/-- Threshold indicator `χ₂(α) = 1` for `3 ≤ α` and `0` for `α < 3`. -/
noncomputable def capacitanceChi2 (alpha : ℝ) : ℝ :=
  if 3 ≤ alpha then 1 else 0

theorem capacitanceChi2_def (alpha : ℝ) :
    capacitanceChi2 alpha = if 3 ≤ alpha then 1 else 0 :=
  rfl

/-- Leading-order capacitance limit `g(p) = p / (2 (p + 2) log (1 + p / 2))` for `α = 1`. -/
noncomputable def capacitanceCritLimit (p : ℝ) : ℝ :=
  p / (2 * (p + 2) * Real.log (1 + p / 2))

theorem capacitanceCritLimit_def (p : ℝ) :
    capacitanceCritLimit p = p / (2 * (p + 2) * Real.log (1 + p / 2)) :=
  rfl

/-- Second-order capacitance coefficient `H(p)` at `α = 1`. -/
noncomputable def capacitanceSecondOrderCoeff (p : ℝ) : ℝ :=
  Real.pi ^ 2 * (p ^ 2 + 6 * p + 12) / (6 * (p + 2)) +
    p ^ 2 * Real.pi ^ 2 * (p + 6) / (24 * (p + 2) * Real.log (1 + p / 2))

theorem capacitanceSecondOrderCoeff_def (p : ℝ) :
    capacitanceSecondOrderCoeff p =
      Real.pi ^ 2 * (p ^ 2 + 6 * p + 12) / (6 * (p + 2)) +
        p ^ 2 * Real.pi ^ 2 * (p + 6) / (24 * (p + 2) * Real.log (1 + p / 2)) :=
  rfl

/-- For `p > 0`, `0 < capacitanceCritLimit p`. -/
theorem capacitanceCritLimit_pos {p : ℝ} (hp : 0 < p) : 0 < capacitanceCritLimit p := by
  rw [capacitanceCritLimit_def]
  have hlog : 0 < Real.log (1 + p / 2) := Real.log_pos (by linarith)
  positivity

/-- For `p > 0`, `0 < capacitanceSecondOrderCoeff p`. -/
theorem capacitanceSecondOrderCoeff_pos {p : ℝ} (hp : 0 < p) :
    0 < capacitanceSecondOrderCoeff p := by
  rw [capacitanceSecondOrderCoeff_def]
  have hlog : 0 < Real.log (1 + p / 2) := Real.log_pos (by linarith)
  have h1 : 0 < Real.pi ^ 2 * (p ^ 2 + 6 * p + 12) / (6 * (p + 2)) := by positivity
  have h2 : 0 < p ^ 2 * Real.pi ^ 2 * (p + 6) / (24 * (p + 2) * Real.log (1 + p / 2)) := by
    positivity
  linarith

/-! ### Shared Taylor, asymptotic, and factorization helpers -/

lemma eventuallyEq_capacitance_singleIonSol {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) {a : ℝ → ℝ}
    (ha : ∀ᶠ lam in atTop, a lam ∈ Ico (0 : ℝ) 1) :
    (fun lam ↦ doubleLayerCapacitance lam (u lam) (Icc (a lam) 1)) =ᶠ[atTop]
      fun lam ↦ doubleLayerCapacitance lam (singleIonSol lam) (Icc (a lam) 1) := by
  filter_upwards [hu, ha, eventually_gt_atTop (0 : ℝ)] with lam hsol ha_mem hlam
  exact doubleLayerCapacitance_congr (Icc_subset_Icc ha_mem.1 le_rfl)
    (hsol.eqOn_singleIonSol hlam)

lemma tendsto_rpow_div_rpow_zero {r s : ℝ} (hrs : r < s) :
    Tendsto (fun lam : ℝ ↦ lam ^ r / lam ^ s) atTop (𝓝 0) := by
  have h0 : Tendsto (fun lam : ℝ ↦ (lam ^ (s - r))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (sub_pos.mpr hrs))
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [← Real.rpow_neg hlam.le, neg_sub, Real.rpow_sub hlam]

lemma abs_sin_div_sub_one_add_sq_div_six_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |Real.sin x / x - (1 - x ^ 2 / 6)| ≤ x ^ 4 / 100 := by
  have hb := Real.sin_bound (show |x| ≤ 1 by rwa [abs_of_pos hx0])
  rw [abs_of_pos hx0] at hb
  have hid : Real.sin x / x - (1 - x ^ 2 / 6) = (Real.sin x - (x - x ^ 3 / 6)) / x := by
    field_simp [hx0.ne']
  rw [hid, abs_div, abs_of_pos hx0]
  calc
    |Real.sin x - (x - x ^ 3 / 6)| / x ≤ (x ^ 5 / 100) / x :=
      div_le_div_of_nonneg_right hb hx0.le
    _ = x ^ 4 / 100 := by field_simp [hx0.ne']

lemma abs_sin_div_sub_one_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |Real.sin x / x - 1| ≤ x ^ 2 / 5 := by
  have hb := abs_sin_div_sub_one_add_sq_div_six_le hx0 hx1
  have h1 : |Real.sin x / x - 1| ≤ |Real.sin x / x - (1 - x ^ 2 / 6)| + x ^ 2 / 6 := by
    have htri := abs_sub_le (Real.sin x / x) (1 - x ^ 2 / 6) 1
    have hrew : |1 - x ^ 2 / 6 - 1| = x ^ 2 / 6 := by
      rw [show 1 - x ^ 2 / 6 - 1 = -(x ^ 2 / 6) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    linarith
  have h4 : x ^ 4 ≤ x ^ 2 := by
    have hsq1 : x ^ 2 ≤ 1 := by nlinarith [hx0, hx1]
    have hsq0 : 0 ≤ x ^ 2 := sq_nonneg x
    calc
      x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 hsq0
      _ = x ^ 2 := mul_one _
  calc
    |Real.sin x / x - 1| ≤ x ^ 4 / 100 + x ^ 2 / 6 := by linarith
    _ ≤ x ^ 2 / 100 + x ^ 2 / 6 := by gcongr
    _ ≤ x ^ 2 / 5 := by linarith [sq_nonneg x]

private lemma abs_cos_sub_one_add_sq_div_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 * (5 / 96) := by
  simpa [abs_of_nonneg hx0] using Real.cos_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx0])

lemma abs_cos_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.cos x - 1| ≤ x ^ 2 := by
  have hb := abs_cos_sub_one_add_sq_div_two_le hx0 hx1
  have h1 : |Real.cos x - 1| ≤ |Real.cos x - (1 - x ^ 2 / 2)| + x ^ 2 / 2 := by
    have htri := abs_sub_le (Real.cos x) (1 - x ^ 2 / 2) 1
    have hrew : |1 - x ^ 2 / 2 - 1| = x ^ 2 / 2 := by
      rw [show 1 - x ^ 2 / 2 - 1 = -(x ^ 2 / 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    linarith
  have h4 : x ^ 4 ≤ x ^ 2 := by
    have hsq1 : x ^ 2 ≤ 1 := by nlinarith [hx0, hx1]
    have hsq0 : 0 ≤ x ^ 2 := sq_nonneg x
    calc
      x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 hsq0
      _ = x ^ 2 := mul_one _
  calc
    |Real.cos x - 1| ≤ x ^ 4 * (5 / 96) + x ^ 2 / 2 := by linarith
    _ ≤ x ^ 2 * (5 / 96) + x ^ 2 / 2 := by gcongr
    _ ≤ x ^ 2 := by linarith [sq_nonneg x]

lemma abs_log_one_add_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - y| ≤ 2 * y ^ 2 := by
  have hlt : |-y| < 1 := by rw [abs_neg]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le hlt 1
  simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one,
    show 1 - -y = 1 + y by ring, abs_neg] at hb
  have hrew : |-y + Real.log (1 + y)| = |Real.log (1 + y) - y| := by
    rw [show -y + Real.log (1 + y) = Real.log (1 + y) - y by ring]
  rw [hrew, show (1 + 1 : ℕ) = 2 by rfl, sq_abs] at hb
  have hden : (1 : ℝ) / 2 ≤ 1 - |y| := by linarith
  calc
    |Real.log (1 + y) - y| ≤ y ^ 2 / (1 - |y|) := hb
    _ ≤ y ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg y) (by norm_num) hden
    _ = 2 * y ^ 2 := by ring

lemma abs_log_one_add_sub_sq_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - (y - y ^ 2 / 2)| ≤ 2 * |y| ^ 3 := by
  have hlt : |-y| < 1 := by rw [abs_neg]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le hlt 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, pow_one, div_one, show (1 : ℝ) + 1 = 2 by norm_num,
    show 1 - -y = 1 + y by ring, abs_neg] at hb
  have hrew : |-y + (-y) ^ 2 / 2 + Real.log (1 + y)| = |Real.log (1 + y) - (y - y ^ 2 / 2)| := by
    rw [show -y + (-y) ^ 2 / 2 + Real.log (1 + y) = Real.log (1 + y) - (y - y ^ 2 / 2) by ring]
  rw [hrew] at hb
  have hden : (1 : ℝ) / 2 ≤ 1 - |y| := by linarith
  calc
    |Real.log (1 + y) - (y - y ^ 2 / 2)| ≤ |y| ^ 3 / (1 - |y|) := by
      simpa only [show (2 + 1 : ℕ) = 3 by norm_num] using hb
    _ ≤ |y| ^ 3 / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 * |y| ^ 3 := by ring

lemma capacitance_product_eq {lam alpha p : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (ha : nearFieldPt p alpha lam ∈ Ico (0 : ℝ) 1) :
    let θ := singleIonTheta lam
    let ε := θ * (p / lam ^ alpha)
    let q := p / (2 * lam ^ (alpha - 1))
    let J := singleIonChargeRatio lam (singleIonSol lam)
    let B := Real.cos ε + q * (Real.sin ε / ε)
    doubleLayerCapacitance lam (singleIonSol lam) (Icc (nearFieldPt p alpha lam) 1) =
      (1 / 2 + J / lam ^ 2) * (Real.sin ε / ε) * (q / (B * Real.log B)) := by
  intro θ ε q J B
  set δ := singleIonDelta lam
  have hθ := singleIonTheta_mem_Ioo hlam
  have h1a : 1 - nearFieldPt p alpha lam = p / lam ^ alpha := by
    rw [nearFieldPt_def]; ring
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact mul_pos hθ.1 (div_pos hp (Real.rpow_pos_of_pos hlam alpha))
  have hδ_mem : δ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨singleIonDelta_pos lam, singleIonDelta_lt_pi_div_two hlam⟩
  have hcos_δ : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ_mem.1, Real.pi_pos], hδ_mem.2⟩
  have hsin_δ : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_mem.1 (by linarith [hδ_mem.2, Real.pi_pos])
  have htan_δ : Real.tan δ = 2 * θ / lam := by
    dsimp only [δ, θ]
    rw [singleIonDelta_def, tan_pi_div_two_sub_singleIonTheta hlam]
  have hq_eq : ε / Real.tan δ = q := by
    dsimp only [ε, q]
    rw [htan_δ, Real.rpow_sub hlam alpha 1]
    simp only [Real.rpow_one]
    have hθ_ne : θ ≠ 0 := hθ.1.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hpa_ne : lam ^ alpha ≠ 0 := (Real.rpow_pos_of_pos hlam alpha).ne'
    field_simp [hθ_ne, hlam_ne, hpa_ne]
  have hB_eq : Real.sin (δ + ε) / Real.sin δ = B := by
    dsimp only [B]
    rw [Real.sin_add]
    have hcos_div : Real.cos δ / Real.sin δ = (Real.tan δ)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, inv_div]
    calc
      (Real.sin δ * Real.cos ε + Real.cos δ * Real.sin ε) / Real.sin δ
          = Real.cos ε + (Real.cos δ / Real.sin δ) * Real.sin ε := by
              field_simp [hsin_δ.ne']
      _ = Real.cos ε + (ε / Real.tan δ) * (Real.sin ε / ε) := by
            rw [hcos_div]; field_simp [hε_pos.ne']
      _ = Real.cos ε + q * (Real.sin ε / ε) := by rw [hq_eq]
  have hcos_inv : 1 / 2 + J / lam ^ 2 = (1 / 2) * (Real.cos δ)⁻¹ ^ 2 := by
    have hid := Real.one_add_tan_sq_mul_cos_sq_eq_one hcos_δ.ne'
    have hJ : J = 2 * θ ^ 2 := singleIonChargeRatio_singleIonSol hlam
    have htan_sq : Real.tan δ ^ 2 = 2 * J / lam ^ 2 := by
      rw [htan_δ, hJ]; field_simp [hlam.ne']
    have hc2 : (Real.cos δ)⁻¹ ^ 2 = 1 + 2 * J / lam ^ 2 := by
      rw [← htan_sq]; field_simp [hcos_δ.ne']; linarith [hid]
    rw [hc2]; ring
  rw [doubleLayerCapacitance_singleIonSol_eq_sin hlam ha]
  simp only [h1a]
  change (Real.sin ε / (Real.cos δ * Real.sin (δ + ε))) /
      (2 * Real.log (Real.sin (δ + ε) / Real.sin δ)) = _
  rw [hB_eq, hcos_inv]
  have hsin_eps_eq : Real.sin (δ + ε) = B * Real.sin δ := by
    rw [← hB_eq, div_mul_cancel₀ _ hsin_δ.ne']
  have hε_eq : ε = q * (Real.sin δ / Real.cos δ) := by
    rw [← Real.tan_eq_sin_div_cos, ← hq_eq, div_mul_cancel₀ _]
    rw [htan_δ]
    exact div_ne_zero (mul_ne_zero two_ne_zero hθ.1.ne') hlam.ne'
  have hB_pos : 0 < B := by
    rw [← hB_eq]
    have h_sum_lt : δ + ε ≤ Real.pi / 2 := by
      have hsub : δ + ε = Real.pi / 2 - θ * nearFieldPt p alpha lam := by
        dsimp only [δ, ε, θ]
        rw [singleIonDelta_def, ← h1a]
        ring
      rw [hsub]
      nlinarith [hθ.1, ha.1]
    have hsin_sum : 0 < Real.sin (δ + ε) :=
      Real.sin_pos_of_pos_of_lt_pi (add_pos hδ_mem.1 hε_pos)
        (h_sum_lt.trans_lt (by linarith [Real.pi_pos]))
    exact div_pos hsin_sum hsin_δ
  rw [hsin_eps_eq]
  have hc_ne : Real.cos δ ≠ 0 := hcos_δ.ne'
  have hs_ne : Real.sin δ ≠ 0 := hsin_δ.ne'
  have hB_ne : B ≠ 0 := hB_pos.ne'
  have he_ne : ε ≠ 0 := hε_pos.ne'
  have hq_ne : q ≠ 0 := (div_pos hp (mul_pos two_pos (Real.rpow_pos_of_pos hlam (alpha - 1)))).ne'
  nth_rw 3 [hε_eq]
  field_simp [hc_ne, hs_ne, hB_ne, he_ne, hq_ne]

/-! ### Super-critical regime `α > 1` (`` (a)) -/

private lemma abs_q_div_B_log_sub_bound {q y η : ℝ} (hq_pos : 0 < q) (hq18 : q < 1 / 8)
    (hy_eq : y = q + η) (hη_half : |η| ≤ q / 2) :
    |q / ((1 + y) * Real.log (1 + y)) - (1 - q / 2)| ≤ 8 * (|η| / q) + 152 * q ^ 2 := by
  have hy_low : q / 2 ≤ y := by linarith [(abs_le.mp hη_half).1]
  have hy_high : y ≤ 3 / 2 * q := by linarith [(abs_le.mp hη_half).2]
  have hy_pos : 0 < y := by linarith
  have hy_abs : |y| ≤ 1 / 2 := by rw [abs_of_pos hy_pos]; linarith
  have hlog_ge : y / 2 ≤ Real.log (1 + y) := by
    have h1 := (abs_le.mp (abs_log_one_add_sub_le hy_abs)).1
    nlinarith
  have hB_ge1 : 1 ≤ 1 + y := by linarith
  have hBlog_ge : q / 4 ≤ (1 + y) * Real.log (1 + y) := by
    have hq4 : q / 4 ≤ y / 2 := by linarith
    have hlog_nn : 0 ≤ Real.log (1 + y) := by linarith
    calc
      q / 4 ≤ y / 2 := hq4
      _ ≤ 1 * Real.log (1 + y) := by linarith
      _ ≤ (1 + y) * Real.log (1 + y) := mul_le_mul_of_nonneg_right hB_ge1 hlog_nn
  have hBlog_pos : 0 < (1 + y) * Real.log (1 + y) :=
    lt_of_lt_of_le (by positivity) hBlog_ge
  set R_log := Real.log (1 + y) - (y - y ^ 2 / 2)
  have hR_log : |R_log| ≤ 2 * y ^ 3 := by
    simpa [R_log, abs_of_pos hy_pos] using abs_log_one_add_sub_sq_le hy_abs
  have hnum_id : q - (1 - q / 2) * (1 + y) * Real.log (1 + y) =
      -η + y ^ 3 / 4 - (η / 2) * (y + y ^ 2 / 2) +
        (1 - q / 2) * y ^ 3 / 2 - (1 - q / 2) * (1 + y) * R_log := by
    have hlog_eq : Real.log (1 + y) = y - y ^ 2 / 2 + R_log := by dsimp only [R_log]; ring
    rw [hlog_eq, show q = y - η by rw [hy_eq]; ring]
    ring
  have h1q2 : |1 - q / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hyy2 : |y + y ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hy3_q : y ^ 3 ≤ (2 * q) ^ 3 := pow_le_pow_left₀ hy_pos.le (by linarith) 3
  have hnum_le : |q - (1 - q / 2) * (1 + y) * Real.log (1 + y)| ≤ 2 * |η| + 38 * q ^ 3 := by
    rw [hnum_id]
    set T₁ := -η
    set T₂ := y ^ 3 / 4
    set T₃ := -((η / 2) * (y + y ^ 2 / 2))
    set T₄ := (1 - q / 2) * y ^ 3 / 2
    set T₅ := -((1 - q / 2) * (1 + y) * R_log)
    have hT₁ : |T₁| = |η| := abs_neg η
    have hT₂ : |T₂| ≤ 2 * q ^ 3 := by
      dsimp only [T₂]
      rw [abs_div, abs_of_nonneg (pow_nonneg hy_pos.le 3), show |(4 : ℝ)| = 4 by norm_num]
      exact (div_le_div_of_nonneg_right hy3_q (by norm_num)).trans (by ring_nf; rfl)
    have hT₃ : |T₃| ≤ |η| := by
      dsimp only [T₃]
      rw [abs_neg, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      calc
        |η| / 2 * |y + y ^ 2 / 2| ≤ |η| / 2 * 1 :=
          mul_le_mul_of_nonneg_left hyy2 (by positivity)
        _ ≤ |η| := by linarith [abs_nonneg η]
    have hT₄ : |T₄| ≤ 4 * q ^ 3 := by
      dsimp only [T₄]
      rw [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_nonneg (pow_nonneg hy_pos.le 3)]
      calc
        |1 - q / 2| * y ^ 3 / 2 ≤ 1 * (2 * q) ^ 3 / 2 := by gcongr
        _ = 4 * q ^ 3 := by ring
    have hT₅ : |T₅| ≤ 32 * q ^ 3 := by
      dsimp only [T₅]
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + y)]
      have h1y_le2 : 1 + y ≤ 2 := by linarith
      have h2y3 : 2 * y ^ 3 ≤ 2 * (2 * q) ^ 3 := by gcongr
      calc
        |1 - q / 2| * (1 + y) * |R_log| ≤ 1 * 2 * (2 * y ^ 3) := by gcongr
        _ ≤ 1 * 2 * (2 * (2 * q) ^ 3) := by gcongr
        _ = 32 * q ^ 3 := by ring
    have h_tri12 : |T₁ + T₂| ≤ |T₁| + |T₂| := abs_add_le T₁ T₂
    have h_tri123 : |T₁ + T₂ + T₃| ≤ |T₁| + |T₂| + |T₃| := by
      linarith [abs_add_le (T₁ + T₂) T₃]
    have h_tri1234 : |T₁ + T₂ + T₃ + T₄| ≤ |T₁| + |T₂| + |T₃| + |T₄| := by
      linarith [abs_add_le (T₁ + T₂ + T₃) T₄]
    have h_tri : |T₁ + T₂ + T₃ + T₄ + T₅| ≤ |T₁| + |T₂| + |T₃| + |T₄| + |T₅| := by
      linarith [abs_add_le (T₁ + T₂ + T₃ + T₄) T₅]
    have heq_t : -η + y ^ 3 / 4 - (η / 2) * (y + y ^ 2 / 2) + (1 - q / 2) * y ^ 3 / 2 -
        (1 - q / 2) * (1 + y) * R_log = T₁ + T₂ + T₃ + T₄ + T₅ := by
      dsimp only [T₁, T₂, T₃, T₄, T₅]; ring
    rw [heq_t]
    linarith [h_tri, hT₁, hT₂, hT₃, hT₄, hT₅]
  have hdiv_eq : q / ((1 + y) * Real.log (1 + y)) - (1 - q / 2) =
      (q - (1 - q / 2) * (1 + y) * Real.log (1 + y)) / ((1 + y) * Real.log (1 + y)) := by
    have hlog_ne : Real.log (1 + y) ≠ 0 := by linarith
    have h1y_ne : 1 + y ≠ 0 := by linarith
    field_simp [hlog_ne, h1y_ne]
  rw [hdiv_eq, abs_div, abs_of_pos hBlog_pos]
  calc
    |q - (1 - q / 2) * (1 + y) * Real.log (1 + y)| / ((1 + y) * Real.log (1 + y))
        ≤ (2 * |η| + 38 * q ^ 3) / (q / 4) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hBlog_ge
    _ = 8 * (|η| / q) + 152 * q ^ 2 := by field_simp [hq_pos.ne']; ring

private lemma alpha_gt_one_error_decomp {alpha p : ℝ} (ha : 1 < alpha) (hp : 0 < p) :
    ∃ C > 0, ∀ᶠ lam in atTop,
      let J := singleIonChargeRatio lam (singleIonSol lam)
      |doubleLayerCapacitance lam (singleIonSol lam) (Icc (nearFieldPt p alpha lam) 1) -
        (1 / 2 - p / (8 * lam ^ (alpha - 1)) + J / lam ^ 2)| ≤
        C * (1 / lam ^ (alpha + 1) + 1 / lam ^ (2 * alpha - 2) + 1 / lam ^ (2 * alpha)) := by
  have ha0 : 0 < alpha := zero_lt_one.trans ha
  have ha1 : 0 < alpha - 1 := sub_pos.mpr ha
  have hε_lim : Tendsto (fun lam : ℝ ↦ singleIonTheta lam * (p / lam ^ alpha)) atTop (𝓝 0) := by
    have hp_lim : Tendsto (fun lam : ℝ ↦ p / lam ^ alpha) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha0)
    simpa using tendsto_singleIonTheta_atTop.mul hp_lim
  have hq_lim : Tendsto (fun lam : ℝ ↦ p / (2 * lam ^ (alpha - 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop ha1).const_mul_atTop two_pos)
  have hηq_lim : Tendsto (fun lam : ℝ ↦ (4 * Real.pi ^ 2 * p) / lam ^ (alpha + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
  have hJ_lim : Tendsto (fun lam : ℝ ↦ singleIonChargeRatio lam (singleIonSol lam))
      atTop (𝓝 (Real.pi ^ 2 / 2)) :=
    tendsto_singleIonChargeRatio_atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
  let C_main : ℝ :=
    (Real.pi ^ 2 * p / 2 + 1) +
      (1 / 2 + Real.pi ^ 2) * (32 * Real.pi ^ 2 * p + 38 * p ^ 2) +
      4 * (1 / 2 + Real.pi ^ 2) * (Real.pi ^ 2 * p ^ 2)
  refine ⟨C_main, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), nearFieldPt_mem_Ioo hp ha0,
    hε_lim.eventually (Iio_mem_nhds one_pos),
    hq_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    hηq_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hJ_lim.eventually (Iio_mem_nhds (show Real.pi ^ 2 / 2 < Real.pi ^ 2 by
      have : (0 : ℝ) < Real.pi ^ 2 := by positivity
      linarith))]
    with lam hlam1 hpt hε1 hq18 hηq12 hJ_lt
  have hlam : 0 < lam := zero_lt_one.trans hlam1
  have hθ := singleIonTheta_mem_Ioo hlam
  set θ := singleIonTheta lam
  set ε := θ * (p / lam ^ alpha)
  set q := p / (2 * lam ^ (alpha - 1))
  set J := singleIonChargeRatio lam (singleIonSol lam)
  set B := Real.cos ε + q * (Real.sin ε / ε)
  have hε_pos : 0 < ε := mul_pos hθ.1 (div_pos hp (Real.rpow_pos_of_pos hlam alpha))
  have hq_pos : 0 < q := div_pos hp (mul_pos two_pos (Real.rpow_pos_of_pos hlam (alpha - 1)))
  have hJ_pos : 0 < J := (singleIonSol_isSingleIonSol hlam).singleIonChargeRatio_pos hlam
  have hprod := capacitance_product_eq hlam hp (Ioo_subset_Ico_self hpt)
  dsimp only at hprod ⊢
  rw [hprod]
  have hsin_bd := abs_sin_div_sub_one_le hε_pos hε1.le
  have hcos_bd := abs_cos_sub_one_le hε_pos.le hε1.le
  have hε_sq : ε ^ 2 ≤ Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha) := by
    have hε_le : ε ≤ Real.pi * p / lam ^ alpha := by
      dsimp only [ε]
      have hhalf : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
      calc
        θ * (p / lam ^ alpha) ≤ (Real.pi / 2) * (p / lam ^ alpha) :=
          mul_le_mul_of_nonneg_right hθ.2.le (by positivity)
        _ ≤ Real.pi * (p / lam ^ alpha) :=
          mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = Real.pi * p / lam ^ alpha := by ring
    have hpow2 : (lam ^ alpha) ^ 2 = lam ^ (2 * alpha) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, Nat.cast_ofNat, mul_comm]
    calc
      ε ^ 2 ≤ (Real.pi * p / lam ^ alpha) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le 2
      _ = Real.pi ^ 2 * p ^ 2 / (lam ^ alpha) ^ 2 := by ring
      _ = Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha) := by rw [hpow2]
  have hsin_lam : |Real.sin ε / ε - 1| ≤ Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha) :=
    hsin_bd.trans (by linarith [sq_nonneg ε]) |>.trans hε_sq
  set η := B - (1 + q)
  have hη_lam : |η| ≤ 2 * Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha) := by
    have hid : η = (Real.cos ε - 1) + q * (Real.sin ε / ε - 1) := by
      dsimp only [η, B]; ring
    rw [hid]
    calc
      |(Real.cos ε - 1) + q * (Real.sin ε / ε - 1)|
          ≤ |Real.cos ε - 1| + |q * (Real.sin ε / ε - 1)| := abs_add_le _ _
      _ = |Real.cos ε - 1| + q * |Real.sin ε / ε - 1| := by rw [abs_mul, abs_of_pos hq_pos]
      _ ≤ ε ^ 2 + q * (ε ^ 2 / 5) :=
            add_le_add hcos_bd (mul_le_mul_of_nonneg_left hsin_bd hq_pos.le)
      _ ≤ 2 * ε ^ 2 := by nlinarith [sq_nonneg ε]
      _ ≤ 2 * (Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha)) :=
            mul_le_mul_of_nonneg_left hε_sq (by norm_num)
      _ = 2 * Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha) := by ring
  have hη_div_q : |η| / q ≤ (4 * Real.pi ^ 2 * p) / lam ^ (alpha + 1) := by
    have hdiv : lam ^ (2 * alpha) / lam ^ (alpha - 1) = lam ^ (alpha + 1) := by
      rw [← Real.rpow_sub hlam]; congr 1; ring
    calc
      |η| / q ≤ (2 * Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha)) / q :=
        div_le_div_of_nonneg_right hη_lam hq_pos.le
      _ = (4 * Real.pi ^ 2 * p) / (lam ^ (2 * alpha) / lam ^ (alpha - 1)) := by
            dsimp only [q]
            have hpa_ne : lam ^ (2 * alpha) ≠ 0 := (Real.rpow_pos_of_pos hlam (2 * alpha)).ne'
            have hpm_ne : lam ^ (alpha - 1) ≠ 0 := (Real.rpow_pos_of_pos hlam (alpha - 1)).ne'
            field_simp [hp.ne', hpa_ne, hpm_ne]; ring
      _ = (4 * Real.pi ^ 2 * p) / lam ^ (alpha + 1) := by rw [hdiv]
  have hη_half_q : |η| ≤ q / 2 := by
    have := hη_div_q.trans hηq12.le
    rw [div_le_iff₀ hq_pos] at this
    linarith
  set y := B - 1
  have hy_eq : y = q + η := by dsimp only [y, η]; ring
  have hB1 : B = 1 + y := by dsimp only [y]; ring
  have hy_pos : 0 < y := by linarith [(abs_le.mp hη_half_q).1]
  have hy_high : y ≤ 3 / 2 * q := by linarith [(abs_le.mp hη_half_q).2]
  have hy_abs : |y| ≤ 1 / 2 := by rw [abs_of_pos hy_pos]; linarith
  have hlog_ge : y / 2 ≤ Real.log B := by
    rw [hB1]
    have h1 := (abs_le.mp (abs_log_one_add_sub_le hy_abs)).1
    nlinarith
  have hB_ge1 : 1 ≤ B := by dsimp only [y] at hy_pos; linarith
  have hBlog_ge : q / 4 ≤ B * Real.log B := by
    have hq4 : q / 4 ≤ y / 2 := by linarith [(abs_le.mp hη_half_q).1]
    have hlog_nn : 0 ≤ Real.log B := by linarith
    calc
      q / 4 ≤ y / 2 := hq4
      _ ≤ 1 * Real.log B := by linarith
      _ ≤ B * Real.log B := mul_le_mul_of_nonneg_right hB_ge1 hlog_nn
  have hBlog_pos : 0 < B * Real.log B := lt_of_lt_of_le (by positivity) hBlog_ge
  have hF3_bd : |q / (B * Real.log B) - (1 - q / 2)| ≤
      (32 * Real.pi ^ 2 * p) / lam ^ (alpha + 1) + 38 * p ^ 2 / lam ^ (2 * alpha - 2) := by
    have hq2_lam : q ^ 2 = p ^ 2 / (4 * lam ^ (2 * alpha - 2)) := by
      dsimp only [q]
      have hpow : (lam ^ (alpha - 1)) ^ 2 = lam ^ (2 * alpha - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, Nat.cast_ofNat]; congr 1; ring
      rw [div_pow, mul_pow, hpow]; ring
    have hraw := abs_q_div_B_log_sub_bound hq_pos hq18 hy_eq hη_half_q
    rw [← hB1] at hraw
    calc
      |q / (B * Real.log B) - (1 - q / 2)| ≤ 8 * (|η| / q) + 152 * q ^ 2 := hraw
      _ ≤ 8 * ((4 * Real.pi ^ 2 * p) / lam ^ (alpha + 1)) +
            152 * (p ^ 2 / (4 * lam ^ (2 * alpha - 2))) := by rw [hq2_lam]; gcongr
      _ = (32 * Real.pi ^ 2 * p) / lam ^ (alpha + 1) +
            38 * p ^ 2 / lam ^ (2 * alpha - 2) := by ring
  have hF3_le4 : |q / (B * Real.log B)| ≤ 4 := by
    rw [abs_of_pos (div_pos hq_pos hBlog_pos), div_le_iff₀ hBlog_pos]
    linarith
  have hF1_le : |1 / 2 + J / lam ^ 2| ≤ 1 / 2 + Real.pi ^ 2 := by
    rw [abs_of_pos (by positivity)]
    have hlam2 : 1 ≤ lam ^ 2 := one_le_pow₀ hlam1.le
    have : J / lam ^ 2 ≤ Real.pi ^ 2 / 1 := div_le_div₀ (by positivity) hJ_lt.le one_pos hlam2
    linarith
  have hdecomp : (1 / 2 + J / lam ^ 2) * (Real.sin ε / ε) * (q / (B * Real.log B)) -
      (1 / 2 - p / (8 * lam ^ (alpha - 1)) + J / lam ^ 2) =
      -(J / lam ^ 2) * (q / 2) +
        (1 / 2 + J / lam ^ 2) * (q / (B * Real.log B) - (1 - q / 2)) +
        (1 / 2 + J / lam ^ 2) * (Real.sin ε / ε - 1) * (q / (B * Real.log B)) := by
    have hq4 : p / (8 * lam ^ (alpha - 1)) = q / 4 := by dsimp only [q]; ring
    rw [hq4]; ring
  change |(1 / 2 + J / lam ^ 2) * (Real.sin ε / ε) * (q / (B * Real.log B)) -
      (1 / 2 - p / (8 * lam ^ (alpha - 1)) + J / lam ^ 2)| ≤ _
  rw [hdecomp]
  set T₁ := -(J / lam ^ 2) * (q / 2)
  set T₂ := (1 / 2 + J / lam ^ 2) * (q / (B * Real.log B) - (1 - q / 2))
  set T₃ := (1 / 2 + J / lam ^ 2) * (Real.sin ε / ε - 1) * (q / (B * Real.log B))
  have htri : |T₁ + T₂ + T₃| ≤ |T₁| + |T₂| + |T₃| := by
    linarith [abs_add_le (T₁ + T₂) T₃, abs_add_le T₁ T₂]
  have hterm1 : |T₁| ≤ (Real.pi ^ 2 * p / 2) / lam ^ (alpha + 1) := by
    have hdiv : lam ^ 2 * lam ^ (alpha - 1) = lam ^ (alpha + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlam, Nat.cast_ofNat]; congr 1; ring
    dsimp only [T₁]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc
      (J / lam ^ 2) * (q / 2) ≤ (Real.pi ^ 2 / lam ^ 2) * (p / (4 * lam ^ (alpha - 1))) := by
        dsimp only [q]
        have h1 : J / lam ^ 2 ≤ Real.pi ^ 2 / lam ^ 2 :=
          div_le_div_of_nonneg_right hJ_lt.le (by positivity)
        have h2 : p / (2 * lam ^ (alpha - 1)) / 2 = p / (4 * lam ^ (alpha - 1)) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.pi ^ 2 * p / 4) / lam ^ (alpha + 1) := by rw [← hdiv]; ring
      _ ≤ (Real.pi ^ 2 * p / 2) / lam ^ (alpha + 1) := by gcongr; linarith [Real.pi_pos, hp]
  have hterm2 : |T₂| ≤
      (1 / 2 + Real.pi ^ 2) *
        ((32 * Real.pi ^ 2 * p) / lam ^ (alpha + 1) + 38 * p ^ 2 / lam ^ (2 * alpha - 2)) := by
    dsimp only [T₂]; rw [abs_mul]; exact mul_le_mul hF1_le hF3_bd (abs_nonneg _) (by positivity)
  have hterm3 : |T₃| ≤ 4 * (1 / 2 + Real.pi ^ 2) * (Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha)) := by
    dsimp only [T₃]; rw [abs_mul, abs_mul]
    calc
      |1 / 2 + J / lam ^ 2| * |Real.sin ε / ε - 1| * |q / (B * Real.log B)|
          ≤ (1 / 2 + Real.pi ^ 2) * (Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha)) * 4 := by gcongr
      _ = 4 * (1 / 2 + Real.pi ^ 2) * (Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha)) := by ring
  let A₁ : ℝ := Real.pi ^ 2 * p / 2 + (1 / 2 + Real.pi ^ 2) * (32 * Real.pi ^ 2 * p)
  let A₂ : ℝ := (1 / 2 + Real.pi ^ 2) * (38 * p ^ 2)
  let A₃ : ℝ := 4 * (1 / 2 + Real.pi ^ 2) * (Real.pi ^ 2 * p ^ 2)
  have hle1 : A₁ ≤ C_main := by
    dsimp only [A₁, C_main]
    have hnn : 0 ≤ 1 + (1 / 2 + Real.pi ^ 2) * (38 * p ^ 2) +
        4 * (1 / 2 + Real.pi ^ 2) * (Real.pi ^ 2 * p ^ 2) := by positivity
    linarith
  have hle2 : A₂ ≤ C_main := by
    dsimp only [A₂, C_main]
    have hnn : 0 ≤ (Real.pi ^ 2 * p / 2 + 1) +
        (1 / 2 + Real.pi ^ 2) * (32 * Real.pi ^ 2 * p) +
        4 * (1 / 2 + Real.pi ^ 2) * (Real.pi ^ 2 * p ^ 2) := by positivity
    linarith
  have hle3 : A₃ ≤ C_main := by
    dsimp only [A₃, C_main]
    have hnn : 0 ≤ (Real.pi ^ 2 * p / 2 + 1) +
        (1 / 2 + Real.pi ^ 2) * (32 * Real.pi ^ 2 * p + 38 * p ^ 2) := by positivity
    linarith
  calc
    |T₁ + T₂ + T₃| ≤ |T₁| + |T₂| + |T₃| := htri
    _ ≤ A₁ * (1 / lam ^ (alpha + 1)) + A₂ * (1 / lam ^ (2 * alpha - 2)) +
          A₃ * (1 / lam ^ (2 * alpha)) := by
          dsimp only [A₁, A₂, A₃]
          linarith [hterm1, hterm2, hterm3,
            show (Real.pi ^ 2 * p / 2) / lam ^ (alpha + 1) =
              (Real.pi ^ 2 * p / 2) * (1 / lam ^ (alpha + 1)) by ring,
            show (1 / 2 + Real.pi ^ 2) *
              ((32 * Real.pi ^ 2 * p) / lam ^ (alpha + 1) + 38 * p ^ 2 / lam ^ (2 * alpha - 2)) =
              (1 / 2 + Real.pi ^ 2) * (32 * Real.pi ^ 2 * p) * (1 / lam ^ (alpha + 1)) +
              (1 / 2 + Real.pi ^ 2) * (38 * p ^ 2) * (1 / lam ^ (2 * alpha - 2)) by ring,
            show 4 * (1 / 2 + Real.pi ^ 2) * (Real.pi ^ 2 * p ^ 2 / lam ^ (2 * alpha)) =
              4 * (1 / 2 + Real.pi ^ 2) * (Real.pi ^ 2 * p ^ 2) * (1 / lam ^ (2 * alpha)) by ring]
    _ ≤ C_main * (1 / lam ^ (alpha + 1)) + C_main * (1 / lam ^ (2 * alpha - 2)) +
          C_main * (1 / lam ^ (2 * alpha)) := by gcongr
    _ = C_main * (1 / lam ^ (alpha + 1) + 1 / lam ^ (2 * alpha - 2) + 1 / lam ^ (2 * alpha)) := by
          ring

/-- Additive super-critical capacitance expansion for `α > 1`:
`C^+(u_λ; [r_{p, α}^λ, 1]) = 1/2 - (p / (8 λ^(α - 1))) χ₁(α) + (π² / (2 λ²)) χ₂(α) + o_λ / λ^s`
with `s = min (α - 1) 2`, valid for all `α > 1` and `p > 0`, including `(α, p) = (3, 4 π²)`. -/
theorem theorem_5_1_a_additive {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {alpha p : ℝ} (ha : 1 < alpha) (hp : 0 < p) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) =
          1 / 2 - (p / (8 * lam ^ (alpha - 1))) * capacitanceChi1 alpha +
            (Real.pi ^ 2 / (2 * lam ^ 2)) * capacitanceChi2 alpha +
            o lam / lam ^ (min (alpha - 1) 2) := by
  obtain ⟨C, _hC, hbd⟩ := alpha_gt_one_error_decomp ha hp
  let s : ℝ := min (alpha - 1) 2
  let err : ℝ → ℝ := fun lam ↦
    doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) -
      (1 / 2 - (p / (8 * lam ^ (alpha - 1))) * capacitanceChi1 alpha +
        (Real.pi ^ 2 / (2 * lam ^ 2)) * capacitanceChi2 alpha)
  let o : ℝ → ℝ := fun lam ↦ lam ^ s * err lam
  have hev_eq := eventuallyEq_capacitance_singleIonSol hu
    ((nearFieldPt_mem_Ioo hp (zero_lt_one.trans ha)).mono fun _ h ↦ Ioo_subset_Ico_self h)
  have ho_lim : Tendsto o atTop (𝓝 0) := by
    have h_part1 : Tendsto (fun lam ↦ lam ^ s *
        (doubleLayerCapacitance lam (singleIonSol lam) (Icc (nearFieldPt p alpha lam) 1) -
          (1 / 2 - p / (8 * lam ^ (alpha - 1)) +
            singleIonChargeRatio lam (singleIonSol lam) / lam ^ 2)))
        atTop (𝓝 0) := by
      have hrs1 : s < alpha + 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hrs2 : s < 2 * alpha - 2 :=
        lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hrs3 : s < 2 * alpha := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have h_upper : Tendsto (fun lam : ℝ ↦
          C * (lam ^ s / lam ^ (alpha + 1) + lam ^ s / lam ^ (2 * alpha - 2) +
            lam ^ s / lam ^ (2 * alpha))) atTop (𝓝 0) := by
        simpa using (((tendsto_rpow_div_rpow_zero hrs1).add
          (tendsto_rpow_div_rpow_zero hrs2)).add (tendsto_rpow_div_rpow_zero hrs3)).const_mul C
      refine squeeze_zero_norm' ?_ h_upper
      filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
      have hs_pos : 0 ≤ lam ^ s := (Real.rpow_pos_of_pos hlam s).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs_pos]
      calc
        lam ^ s * |doubleLayerCapacitance lam (singleIonSol lam)
            (Icc (nearFieldPt p alpha lam) 1) -
            (1 / 2 - p / (8 * lam ^ (alpha - 1)) +
              singleIonChargeRatio lam (singleIonSol lam) / lam ^ 2)|
            ≤ lam ^ s * (C * (1 / lam ^ (alpha + 1) + 1 / lam ^ (2 * alpha - 2) +
                1 / lam ^ (2 * alpha))) := mul_le_mul_of_nonneg_left hle hs_pos
        _ = C * (lam ^ s / lam ^ (alpha + 1) + lam ^ s / lam ^ (2 * alpha - 2) +
              lam ^ s / lam ^ (2 * alpha)) := by ring
    have h_part2 : Tendsto (fun lam ↦ lam ^ s *
        ((singleIonChargeRatio lam (singleIonSol lam) - Real.pi ^ 2 / 2) / lam ^ 2))
        atTop (𝓝 0) := by
      have h_lim_j := tendsto_chargeRatio_firstOrder
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
      have hrs : s < 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hprod := (tendsto_rpow_div_rpow_zero hrs).mul h_lim_j
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp [hlam.ne']
    have h_part3 : Tendsto (fun lam ↦ lam ^ s *
        ((p / (8 * lam ^ (alpha - 1))) * (capacitanceChi1 alpha - 1) +
          (Real.pi ^ 2 / (2 * lam ^ 2)) * (1 - capacitanceChi2 alpha))) atTop (𝓝 0) := by
      rcases lt_trichotomy alpha 3 with hlt | rfl | hgt
      · have hchi1 : capacitanceChi1 alpha = 1 := by simp [capacitanceChi1_def, hlt.le]
        have hchi2 : capacitanceChi2 alpha = 0 := by simp [capacitanceChi2_def, not_le.mpr hlt]
        have hrs : s < 2 := by rw [show s = alpha - 1 from min_eq_left (by linarith)]; linarith
        have hlim : Tendsto (fun lam : ℝ ↦ Real.pi ^ 2 / 2 * (lam ^ s / lam ^ (2 : ℝ)))
            atTop (𝓝 0) := by
          simpa using (tendsto_rpow_div_rpow_zero hrs).const_mul (Real.pi ^ 2 / 2)
        refine hlim.congr' ?_
        filter_upwards with lam
        rw [hchi1, hchi2, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        ring
      · have hchi1 : capacitanceChi1 3 = 1 := by simp [capacitanceChi1_def]
        have hchi2 : capacitanceChi2 3 = 1 := by simp [capacitanceChi2_def]
        simp only [hchi1, hchi2, sub_self, mul_zero, add_zero, tendsto_const_nhds_iff]
      · have hchi1 : capacitanceChi1 alpha = 0 := by simp [capacitanceChi1_def, not_le.mpr hgt]
        have hchi2 : capacitanceChi2 alpha = 1 := by simp [capacitanceChi2_def, hgt.le]
        have hrs : s < alpha - 1 := by rw [show s = 2 from min_eq_right (by linarith)]; linarith
        have hlim : Tendsto (fun lam : ℝ ↦ -(p / 8) * (lam ^ s / lam ^ (alpha - 1)))
            atTop (𝓝 0) := by
          simpa using (tendsto_rpow_div_rpow_zero hrs).const_mul (-(p / 8))
        refine hlim.congr' ?_
        filter_upwards with lam
        rw [hchi1, hchi2]
        ring
    have hsum := (h_part1.add h_part2).add h_part3
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hev_eq] with lam h_eq
    dsimp only [o, err]
    rw [h_eq]
    ring
  refine ⟨o, ho_lim, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hne : lam ^ s ≠ 0 := (Real.rpow_pos_of_pos hlam s).ne'
  dsimp only [o, err, s]
  rw [mul_div_cancel_left₀ _ hne]
  ring

/-- Super-critical capacitance limit for `1 < α < 3`:
`λ ^ (α - 1) * (C^+(u_λ; [r_{p, α}^λ, 1]) - 1 / 2) → -p / 8` as `λ → ∞`. -/
theorem theorem_5_1_a_lt_three {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {alpha p : ℝ} (ha1 : 1 < alpha) (ha3 : alpha < 3) (hp : 0 < p) :
    Tendsto
      (fun lam ↦ lam ^ (alpha - 1) *
        (doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) - 1 / 2))
      atTop (𝓝 (-p / 8)) := by
  obtain ⟨o, ho, hev⟩ := theorem_5_1_a_additive hu ha1 hp
  have hchi1 : capacitanceChi1 alpha = 1 := by simp [capacitanceChi1_def, ha3.le]
  have hchi2 : capacitanceChi2 alpha = 0 := by simp [capacitanceChi2_def, not_le.mpr ha3]
  have hmin : min (alpha - 1) 2 = alpha - 1 := min_eq_left (by linarith)
  have hlim : Tendsto (fun lam ↦ -(p / 8) + o lam) atTop (𝓝 (-p / 8)) := by
    simpa [show -(p / 8) = -p / 8 by ring] using (tendsto_const_nhds (x := -(p / 8))).add ho
  refine hlim.congr' ?_
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lam hform hlam
  have hne : lam ^ (alpha - 1) ≠ 0 := (Real.rpow_pos_of_pos hlam (alpha - 1)).ne'
  rw [hform, hchi1, hchi2, hmin]
  field_simp [hne]
  ring

/-- Super-critical capacitance limit for `α = 3`:
`λ ^ 2 * (C^+(u_λ; [r_{p, 3}^λ, 1]) - 1 / 2) → -p / 8 + π² / 2` as `λ → ∞`. -/
theorem theorem_5_1_a_eq_three {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {p : ℝ} (hp : 0 < p) :
    Tendsto
      (fun lam ↦ lam ^ 2 *
        (doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p 3 lam) 1) - 1 / 2))
      atTop (𝓝 (-p / 8 + Real.pi ^ 2 / 2)) := by
  obtain ⟨o, ho, hev⟩ := theorem_5_1_a_additive hu (alpha := 3) (by norm_num) hp
  have hchi1 : capacitanceChi1 3 = 1 := by simp [capacitanceChi1_def]
  have hchi2 : capacitanceChi2 3 = 1 := by simp [capacitanceChi2_def]
  have hmin : min ((3 : ℝ) - 1) 2 = 2 := by norm_num
  have hlim : Tendsto (fun lam ↦ (-p / 8 + Real.pi ^ 2 / 2) + o lam)
      atTop (𝓝 (-p / 8 + Real.pi ^ 2 / 2)) := by
    simpa using (tendsto_const_nhds (x := -p / 8 + Real.pi ^ 2 / 2)).add ho
  refine hlim.congr' ?_
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lam hform hlam
  have hne : lam ^ 2 ≠ 0 := (pow_pos hlam 2).ne'
  rw [hform, hchi1, hchi2, hmin, show (3 : ℝ) - 1 = 2 by norm_num,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hne]
  ring

/-- Super-critical capacitance limit for `α > 3`:
`λ ^ 2 * (C^+(u_λ; [r_{p, α}^λ, 1]) - 1 / 2) → π² / 2` as `λ → ∞`. -/
theorem theorem_5_1_a_gt_three {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {alpha p : ℝ} (ha3 : 3 < alpha) (hp : 0 < p) :
    Tendsto
      (fun lam ↦ lam ^ 2 *
        (doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) - 1 / 2))
      atTop (𝓝 (Real.pi ^ 2 / 2)) := by
  obtain ⟨o, ho, hev⟩ := theorem_5_1_a_additive hu (alpha := alpha) (by linarith) hp
  have hchi1 : capacitanceChi1 alpha = 0 := by simp [capacitanceChi1_def, not_le.mpr ha3]
  have hchi2 : capacitanceChi2 alpha = 1 := by simp [capacitanceChi2_def, ha3.le]
  have hmin : min (alpha - 1) 2 = 2 := min_eq_right (by linarith)
  have hlim : Tendsto (fun lam ↦ Real.pi ^ 2 / 2 + o lam) atTop (𝓝 (Real.pi ^ 2 / 2)) := by
    simpa using (tendsto_const_nhds (x := Real.pi ^ 2 / 2)).add ho
  refine hlim.congr' ?_
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lam hform hlam
  have hne : lam ^ 2 ≠ 0 := (pow_pos hlam 2).ne'
  rw [hform, hchi1, hchi2, hmin, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [hne]
  ring

/-- Sharp `λ⁻³` asymptotic limit in the canceling case `(α, p) = (3, 4 π²)`:
`λ³ * (C^+(u_λ; [r_{4π², 3}^λ, 1]) - 1 / 2) → -2 π²` as `λ → ∞`. -/
theorem theorem_5_1_a_eq_three_critical {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ lam ^ 3 *
        (doubleLayerCapacitance lam (u lam)
          (Icc (nearFieldPt (4 * Real.pi ^ 2) 3 lam) 1) - 1 / 2))
      atTop (𝓝 (-2 * Real.pi ^ 2)) := by
  have hp : 0 < 4 * Real.pi ^ 2 := by positivity
  obtain ⟨C, _hC, hbd⟩ := alpha_gt_one_error_decomp (alpha := 3) (p := 4 * Real.pi ^ 2)
    (by norm_num) hp
  have h_charge := tendsto_chargeRatio_firstOrder
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
  have hev_eq := eventuallyEq_capacitance_singleIonSol hu
    ((nearFieldPt_mem_Ioo hp (by norm_num : (0 : ℝ) < 3)).mono fun _ h ↦ Ioo_subset_Ico_self h)
  have h_err0 : Tendsto (fun lam : ℝ ↦ lam ^ 3 *
      (doubleLayerCapacitance lam (singleIonSol lam)
        (Icc (nearFieldPt (4 * Real.pi ^ 2) 3 lam) 1) -
        (1 / 2 - 4 * Real.pi ^ 2 / (8 * lam ^ ((3 : ℝ) - 1)) +
          singleIonChargeRatio lam (singleIonSol lam) / lam ^ 2))) atTop (𝓝 0) := by
    have hrs1 : (3 : ℝ) < (3 : ℝ) + 1 := by norm_num
    have hrs2 : (3 : ℝ) < 2 * (3 : ℝ) - 2 := by norm_num
    have hrs3 : (3 : ℝ) < 2 * (3 : ℝ) := by norm_num
    have h_upper : Tendsto (fun lam : ℝ ↦
        C * (lam ^ (3 : ℝ) / lam ^ ((3 : ℝ) + 1) +
          lam ^ (3 : ℝ) / lam ^ (2 * (3 : ℝ) - 2) +
          lam ^ (3 : ℝ) / lam ^ (2 * (3 : ℝ)))) atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_div_rpow_zero hrs1).add
        (tendsto_rpow_div_rpow_zero hrs2)).add (tendsto_rpow_div_rpow_zero hrs3)).const_mul C
    refine squeeze_zero_norm' ?_ h_upper
    filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
    have hlam3_pos : 0 ≤ lam ^ (3 : ℝ) := (Real.rpow_pos_of_pos hlam 3).le
    rw [Real.norm_eq_abs, show lam ^ 3 = lam ^ (3 : ℝ) by norm_cast, abs_mul,
      abs_of_nonneg hlam3_pos]
    calc
      lam ^ (3 : ℝ) * |doubleLayerCapacitance lam (singleIonSol lam)
          (Icc (nearFieldPt (4 * Real.pi ^ 2) 3 lam) 1) - _|
          ≤ lam ^ (3 : ℝ) * (C * (1 / lam ^ ((3 : ℝ) + 1) + 1 / lam ^ (2 * (3 : ℝ) - 2) +
              1 / lam ^ (2 * (3 : ℝ)))) := mul_le_mul_of_nonneg_left hle hlam3_pos
      _ = C * (lam ^ (3 : ℝ) / lam ^ ((3 : ℝ) + 1) +
            lam ^ (3 : ℝ) / lam ^ (2 * (3 : ℝ) - 2) +
            lam ^ (3 : ℝ) / lam ^ (2 * (3 : ℝ))) := by ring
  have hsum := h_err0.add h_charge
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev_eq, eventually_gt_atTop (0 : ℝ)] with lam h_eq hlam
  rw [h_eq, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [hlam.ne']
  ring

/-- Multiplicative super-critical capacitance expansion: for `α > 1`, `p > 0`, and
`(α, p) ≠ (3, 4 π²)`,
`C^+(u_λ; [r_{p, α}^λ, 1]) = 1/2 + (-p / (8 λ^(α - 1)) χ₁(α) + π² / (2 λ²) χ₂(α)) (1 + o_λ)`. -/
theorem theorem_5_1_a {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {alpha p : ℝ} (ha : 1 < alpha) (hp : 0 < p)
    (hne : alpha ≠ 3 ∨ p ≠ 4 * Real.pi ^ 2) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) =
          1 / 2 +
            (-(p / (8 * lam ^ (alpha - 1))) * capacitanceChi1 alpha +
              (Real.pi ^ 2 / (2 * lam ^ 2)) * capacitanceChi2 alpha) * (1 + o lam) := by
  rcases lt_trichotomy alpha 3 with hlt | rfl | hgt
  · have hlim := theorem_5_1_a_lt_three hu ha hlt hp
    have hchi1 : capacitanceChi1 alpha = 1 := by simp [capacitanceChi1_def, hlt.le]
    have hchi2 : capacitanceChi2 alpha = 0 := by simp [capacitanceChi2_def, not_le.mpr hlt]
    let c : ℝ := -p / 8
    have hc_ne : c ≠ 0 := by dsimp only [c]; linarith
    let o : ℝ → ℝ := fun lam ↦
      (lam ^ (alpha - 1) *
        (doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) - 1 / 2)) / c - 1
    have ho : Tendsto o atTop (𝓝 0) := by
      have ht := (hlim.div_const c).sub_const 1
      rw [div_self hc_ne, sub_self] at ht
      exact ht
    refine ⟨o, ho, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlam_ne : lam ^ (alpha - 1) ≠ 0 := (Real.rpow_pos_of_pos hlam (alpha - 1)).ne'
    rw [hchi1, hchi2]
    dsimp only [o, c]
    field_simp [hlam_ne, hc_ne]
    ring
  · have hp_ne : p ≠ 4 * Real.pi ^ 2 := by
      rcases hne with h | h
      · exact absurd rfl h
      · exact h
    have hlim := theorem_5_1_a_eq_three hu hp
    have hchi1 : capacitanceChi1 3 = 1 := by simp [capacitanceChi1_def]
    have hchi2 : capacitanceChi2 3 = 1 := by simp [capacitanceChi2_def]
    let c : ℝ := -p / 8 + Real.pi ^ 2 / 2
    have hc_ne : c ≠ 0 := by intro hc0; apply hp_ne; dsimp only [c] at hc0; linarith
    let o : ℝ → ℝ := fun lam ↦
      (lam ^ 2 *
        (doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p 3 lam) 1) - 1 / 2)) / c - 1
    have ho : Tendsto o atTop (𝓝 0) := by
      have ht := (hlim.div_const c).sub_const 1
      rw [div_self hc_ne, sub_self] at ht
      exact ht
    refine ⟨o, ho, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlam2_ne : lam ^ 2 ≠ 0 := (pow_pos hlam 2).ne'
    rw [hchi1, hchi2, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    dsimp only [o]
    have h_div : -(p / (8 * lam ^ 2)) * 1 + Real.pi ^ 2 / (2 * lam ^ 2) * 1 = c / lam ^ 2 := by
      dsimp only [c]; field_simp [hlam2_ne]
    rw [h_div]
    field_simp [hlam2_ne, hc_ne]
    ring
  · have hlim := theorem_5_1_a_gt_three hu hgt hp
    have hchi1 : capacitanceChi1 alpha = 0 := by simp [capacitanceChi1_def, not_le.mpr hgt]
    have hchi2 : capacitanceChi2 alpha = 1 := by simp [capacitanceChi2_def, hgt.le]
    let c : ℝ := Real.pi ^ 2 / 2
    have hc_ne : c ≠ 0 := by positivity
    let o : ℝ → ℝ := fun lam ↦
      (lam ^ 2 *
        (doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) - 1 / 2)) / c - 1
    have ho : Tendsto o atTop (𝓝 0) := by
      have ht := (hlim.div_const c).sub_const 1
      rw [div_self hc_ne, sub_self] at ht
      exact ht
    refine ⟨o, ho, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlam2_ne : lam ^ 2 ≠ 0 := (pow_pos hlam 2).ne'
    rw [hchi1, hchi2]
    dsimp only [o, c]
    field_simp [hlam2_ne, hc_ne]
    ring

/-- Counterexample showing that at `(α, p) = (3, 4 π²)`, the unrestricted multiplicative `(1 + o_λ)`
super-critical capacitance formula fails on `singleIonSol`. -/
theorem theorem_5_1_a_counterexample_critical :
    ¬ ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        doubleLayerCapacitance lam (singleIonSol lam)
            (Icc (nearFieldPt (4 * Real.pi ^ 2) 3 lam) 1) =
          1 / 2 +
            (-(4 * Real.pi ^ 2 / (8 * lam ^ ((3 : ℝ) - 1))) * capacitanceChi1 3 +
              (Real.pi ^ 2 / (2 * lam ^ 2)) * capacitanceChi2 3) * (1 + o lam) := by
  rintro ⟨o, _ho, hev⟩
  have hchi1 : capacitanceChi1 3 = 1 := by simp [capacitanceChi1_def]
  have hchi2 : capacitanceChi2 3 = 1 := by simp [capacitanceChi2_def]
  have hlim := theorem_5_1_a_eq_three_critical
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
  have hzero : ∀ᶠ lam in atTop,
      lam ^ 3 * (doubleLayerCapacitance lam (singleIonSol lam)
        (Icc (nearFieldPt (4 * Real.pi ^ 2) 3 lam) 1) - 1 / 2) = 0 := by
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with lam hform hlam
    rw [hform, hchi1, hchi2, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hcancel :
        -(4 * Real.pi ^ 2 / (8 * lam ^ 2)) * 1 + Real.pi ^ 2 / (2 * lam ^ 2) * 1 = 0 := by
      field_simp [(pow_pos hlam 2).ne']; ring
    rw [hcancel]; ring
  have hlim0 : Tendsto (fun lam ↦ lam ^ 3 *
      (doubleLayerCapacitance lam (singleIonSol lam)
        (Icc (nearFieldPt (4 * Real.pi ^ 2) 3 lam) 1) - 1 / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  have heq_lim := tendsto_nhds_unique hlim hlim0
  have hneg : 0 < 2 * Real.pi ^ 2 := by positivity
  linarith

end Papers.arxiv_2105_06626
