module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McMillan, Yin Lu Young, Mary
   Robinson, "Stability of a Parametrically Driven, Coupled Oscillator System: An Auxillary
   Function Method Approach", arXiv:2110.12021, https://arxiv.org/abs/2110.12021, DOI:
   https://doi.org/10.1063/5.0076248. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.AuxiliaryFunction.Basic
public import PaperLib.Dynamics.Flow.AuxiliaryFunction.SOSProgram
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2: Auxiliary Function Method for Long-Time Averages

Formalization of Section 2 ("Auxillary Function Method for Long-time Averages",
`template.tex`, lines 103–168, Eqs. (1)–(10)) on `EuclideanSpace ℝ
(Fin d)` and polynomial / semialgebraic state spaces:
1. Autonomous ODEs `IsAutoTrajectoryOn` and flow attainment of
`Dynamics.AuxiliaryFunction.maxLongTimeAvgOn`.
2. Vanishing Lie-derivative averages, cohomological invariance, pointwise upper bounds, convexity
in
   `V`, and Tobasco–Goluskin–Doering strong min-max and invariant-measure duality.
3. Nonnegativity bounds, polynomial Lie-derivative bridge `polyFieldVec`, Gram-matrix SDP
   equivalence for `Dynamics.AuxiliaryFunction.IsSOSSProcedureCert`,
   `Dynamics.AuxiliaryFunction.optimalSOSBound` antitonicity, and
   Putinar completeness.
4. Autonomous trigonometric (`Dynamics.AuxiliaryFunction.trigLiftField`, `(d + 2)`-variable
`trigLiftPolyField` with
   `trigCircleConstraint`), origin-exclusion, quasiperiodic, and Fourier polynomial
   (`fourierHarmonicPoly`) lifts.
5. Intended-domain witnesses: harmonic oscillator on `S¹ ⊆ ℝ^2` (`1 / 2 < 1` gap) and non-compact
   trapping witness on `ℝ^1`.

## Main declarations
- `IsAutoTrajectoryOn`, `isAutoTrajectoryOn_of_flow`, `maxLongTimeAvgOn_attained_euclidean`.
- `longTimeAvgReal_inner_gradient_eq_zero`, `longTimeAvgReal_add_inner_gradient`,
  `maxLongTimeAvgOn_le_sSup_add_inner_gradient`, `maxLongTimeAvgOn_le_iInf_inner_gradient`,
  `convexOn_sSup_add_inner_gradient`, `mem_semiflowInvariantProbMeasures_iff_integral_grad_zero`,
  `tobasco_goluskin_doering_duality`.
- `longTimeAvgReal_le_of_sub_inner_gradient_nonneg`,
  `maxLongTimeAvgOn_le_of_sub_inner_gradient_nonneg`, `polyFieldVec`,
  `inner_gradient_polyEval_eq_eval_polyLieDeriv`, `longTimeAvgReal_le_of_isSOSSProcedureCert`,
  `maxLongTimeAvgOn_le_of_isSOSSProcedureCert`, `maxLongTimeAvgOn_le_of_isEqualitySOSCert`,
  `isSOSSProcedureCert_iff_exists_posSemidef`, `optimalSOSBound_poly_hierarchy`.
- `trigLift_unit_circle_conservation`, `trigLift_equiv_nonautonomous`, `trigLiftPolyField`,
  `trigCircleConstraint`, `hasDerivAt_trigLiftPolyField_iff`, `trigLift_origin_exclusion_witness`,
  `quasiperiodicLift_torus_and_conservation`, `fourierHarmonicPoly`, `eval_fourierHarmonicPoly`,
  `totalDegree_fourierHarmonicPoly_le`, `hasDerivAt_trigLift_fourierPoly_iff`.
- `harmonicOsc_section2_witness`, `noncompact_trapping_witness`.

## Source correspondence
Corresponds to Section 2 of `template.tex` (lines 103–168):
- Eq. (1), Eq. (2), Eq. (3): `IsAutoTrajectoryOn`,
  `isAutoTrajectoryOn_of_flow`, `maxLongTimeAvgOn_attained_euclidean`.
- Eqs. (4)–(5), Eq. (6), Eq. (7):
  `longTimeAvgReal_inner_gradient_eq_zero`, `longTimeAvgReal_add_inner_gradient`,
  `maxLongTimeAvgOn_le_sSup_add_inner_gradient`, `maxLongTimeAvgOn_le_iInf_inner_gradient`,
  `convexOn_sSup_add_inner_gradient`, `mem_semiflowInvariantProbMeasures_iff_integral_grad_zero`,
  `tobasco_goluskin_doering_duality`.
- Eq. (8), SOS $\mathcal{S}$-procedure & SDP:
  `longTimeAvgReal_le_of_sub_inner_gradient_nonneg`,
  `maxLongTimeAvgOn_le_of_sub_inner_gradient_nonneg`, `polyFieldVec`,
  `inner_gradient_polyEval_eq_eval_polyLieDeriv`, `longTimeAvgReal_le_of_isSOSSProcedureCert`,
  `maxLongTimeAvgOn_le_of_isSOSSProcedureCert`, `maxLongTimeAvgOn_le_of_isEqualitySOSCert`,
  `isSOSSProcedureCert_iff_exists_posSemidef`, `optimalSOSBound_poly_hierarchy`.
- Eq. (9), Eq. (10), origin exclusion, quasiperiodic & Fourier
  lifts: `trigLift_unit_circle_conservation`, `trigLift_equiv_nonautonomous`, `trigLiftPolyField`,
  `trigCircleConstraint`, `hasDerivAt_trigLiftPolyField_iff`, `trigLift_origin_exclusion_witness`,
  `quasiperiodicLift_torus_and_conservation`, `fourierHarmonicPoly`, `eval_fourierHarmonicPoly`,
  `totalDegree_fourierHarmonicPoly_le`, `hasDerivAt_trigLift_fourierPoly_iff`.
-/

public section

open Filter MeasureTheory Set Topology MvPolynomial PaperLib
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2110_12021

/-! ### 1. Autonomous ODEs, Long-Time Averages, and Maximal Average -/

section AutonomousTrajectories
variable {d : ℕ}

/-- Forward trajectory `x : ℝ → EuclideanSpace ℝ (Fin d)` solving `x'(t) = f(x(t))` for `t ≥ 0`
and eventually remaining in `B ⊆ ℝ^d`. -/
@[expose, nolint defsWithUnderscore]
def IsAutoTrajectoryOn (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t) ∧ ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → x t ∈ B
/-- Definitional formula for `IsAutoTrajectoryOn`. -/
theorem isAutoTrajectoryOn_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAutoTrajectoryOn f B x = ((∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t) ∧
      ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → x t ∈ B) := rfl
/-- Characterization of `IsAutoTrajectoryOn` as a forward integral curve eventually in `B`. -/
@[simp, grind =] theorem isAutoTrajectoryOn_iff
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : Set (EuclideanSpace ℝ (Fin d))} {x : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsAutoTrajectoryOn f B x ↔ (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t) ∧
      ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → x t ∈ B := Iff.rfl

/-- Every orbit `t ↦ φ t x₀` (`x₀ ∈ B`) of a flow `φ` preserving `B` and solving `f` on `B`
satisfies `IsAutoTrajectoryOn f B`. -/
theorem isAutoTrajectoryOn_of_flow {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ B) :
    IsAutoTrajectoryOn f B (fun t ↦ φ t x₀) :=
  ⟨hφ_deriv x₀ hx₀, 0, le_rfl, fun t ht ↦ hB_inv t ht hx₀⟩

/-- On nonempty compact forward-invariant `B ⊆ ℝ^d` with `C^1` vector field `f`,
`Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ` is attained by an orbit `t ↦ φ t x₀` (`x₀ ∈ B`)
satisfying `IsAutoTrajectoryOn f B`, whose orbital averages converge to
`Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ`. -/
theorem maxLongTimeAvgOn_attained_euclidean {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContDiff ℝ 1 f) (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    ∃ x₀ ∈ B, IsAutoTrajectoryOn f B (fun t ↦ φ t x₀) ∧
      IsMaxOn (Dynamics.AuxiliaryFunction.flowLongTimeAvg φ Φ) B x₀ ∧
      Dynamics.AuxiliaryFunction.flowLongTimeAvg φ Φ x₀ =
        Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ ∧
      Tendsto (Dynamics.AuxiliaryFunction.orbitalTimeAvg Φ (fun t ↦ φ t x₀)) atTop
        (𝓝 (Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ)) := by
  borelize (EuclideanSpace ℝ (Fin d))
  obtain ⟨x₀, hx₀, hmax, heq, htend, -⟩ :=
    Dynamics.AuxiliaryFunction.exists_isMaxOn_flowLongTimeAvg_and_tendsto hf hB hB_ne hB_inv hΦ
    hφ_deriv
  exact ⟨x₀, hx₀, isAutoTrajectoryOn_of_flow hB_inv hφ_deriv hx₀, hmax, heq, htend⟩
end AutonomousTrajectories

/-! ### 2. Vanishing Lie-Derivative Averages, Invariance, Convexity, and Strong Duality -/

section AuxiliaryBoundsAndDuality
variable {d : ℕ}

/-- Along any `IsAutoTrajectoryOn f B x` in compact `B ⊆ ℝ^d` with continuous `f` and `C^1` `V`,
`(V(x(T)) - V(x(0))) / T → 0`, its `limsup` is `0`, and the long-time averages of `deriv (V ∘ x)`
and `⟪f, gradient V⟫_ℝ` both vanish. -/
theorem longTimeAvgReal_inner_gradient_eq_zero
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hB : IsCompact B) (hV : ContDiff ℝ 1 V) (hf : Continuous f)
    (hx : IsAutoTrajectoryOn f B x) :
    Tendsto (fun T : ℝ ↦ (V (x T) - V (x 0)) / T) atTop (𝓝 0) ∧
      Filter.limsup (fun T : ℝ ↦ (V (x T) - V (x 0)) / T) atTop = 0 ∧
      Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, deriv (fun s ↦ V (x s)) t) atTop = 0 ∧
      Dynamics.AuxiliaryFunction.longTimeAvgReal (fun y ↦ ⟪f y, gradient V y⟫_ℝ) x = 0 := by
  obtain ⟨hx_deriv, T₀, _, hx_mem⟩ := hx
  have htend : Tendsto (fun T : ℝ ↦ (V (x T) - V (x 0)) / T) atTop (𝓝 0) :=
    Dynamics.AuxiliaryFunction.tendsto_sub_div_atTop_zero_of_eventually_mem hB
    hV.continuous.continuousOn
      ⟨T₀, hx_mem⟩
  have hlie_zero :
      Dynamics.AuxiliaryFunction.longTimeAvgReal (Dynamics.AuxiliaryFunction.lieDeriv f V) x = 0 :=
    Dynamics.AuxiliaryFunction.longTimeAvgReal_lieDeriv_eq_zero hB hV hf hx_deriv ⟨T₀, hx_mem⟩
  have hgrad :
      Dynamics.AuxiliaryFunction.longTimeAvgReal (fun y ↦ ⟪f y, gradient V y⟫_ℝ) x = 0 := by
    simp_rw [← Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient]; exact hlie_zero
  have hderiv_tend :
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, deriv (fun s ↦ V (x s)) t) atTop (𝓝 0) := by
    refine (Dynamics.AuxiliaryFunction.tendsto_orbitalTimeAvg_lieDeriv_zero hB hV hf hx_deriv
      ⟨T₀, hx_mem⟩).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Dynamics.AuxiliaryFunction.orbitalTimeAvg_apply]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    exact (Dynamics.AuxiliaryFunction.hasDerivAt_comp_lieDeriv (hx_deriv t ht.1)
      (hV.differentiable one_ne_zero (x t))).deriv.symm
  exact ⟨htend, htend.limsup_eq, hderiv_tend.limsup_eq, hgrad⟩

/-- Cohomological invariance on `ℝ^d`: adding `⟪f y, gradient V y⟫_ℝ` (`V ∈ C^1`) leaves
`Dynamics.AuxiliaryFunction.longTimeAvgReal` unchanged along any `IsAutoTrajectoryOn f B x` in
compact `B`. -/
theorem longTimeAvgReal_add_inner_gradient
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ V : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hB : IsCompact B) (hΦ : Continuous Φ)
    (hV : ContDiff ℝ 1 V) (hf : Continuous f) (hx : IsAutoTrajectoryOn f B x) :
    Dynamics.AuxiliaryFunction.longTimeAvgReal (fun y ↦ Φ y + ⟪f y, gradient V y⟫_ℝ) x =
      Dynamics.AuxiliaryFunction.longTimeAvgReal Φ x := by
  obtain ⟨hx_deriv, T₀, hT₀, hx_mem⟩ := hx
  simp_rw [← Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient]
  exact Dynamics.AuxiliaryFunction.longTimeAvgReal_add_lieDeriv hB hΦ hV hf hx_deriv ⟨T₀, hT₀,
  hx_mem⟩

/-- Pointwise upper bound and attainment on `B`: for `V ∈ C^1(ℝ^d, ℝ)` on nonempty compact
forward-invariant `B ⊆ ℝ^d`, `Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ` is bounded by the
supremum (attained at some `xmax ∈ B`) of `Φ + ⟪f, gradient V⟫_ℝ` over `B`. -/
theorem maxLongTimeAvgOn_le_sSup_add_inner_gradient
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ V : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsCompact B) (hB_ne : B.Nonempty) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hΦ : ContinuousOn Φ B) (hV : ContDiff ℝ 1 V) (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ ≤
      sSup ((fun y ↦ Φ y + ⟪f y, gradient V y⟫_ℝ) '' B) ∧
      ∃ xmax ∈ B, IsMaxOn (fun y ↦ Φ y + ⟪f y, gradient V y⟫_ℝ) B xmax ∧
        Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ ≤
          Φ xmax + ⟪f xmax, gradient V xmax⟫_ℝ := by
  have hle : Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ ≤
      sSup ((fun y ↦ Φ y + ⟪f y, gradient V y⟫_ℝ) '' B) := by
    simp_rw [← Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient]
    exact Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_le_sSup_add_lieDeriv hB hB_ne hB_inv hΦ hV hf
      hφ_deriv
  have hcont : ContinuousOn (fun y ↦ Φ y + ⟪f y, gradient V y⟫_ℝ) B := by
    simp_rw [← Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient]
    exact fun y hy ↦ (hΦ y hy).add ((Dynamics.AuxiliaryFunction.continuousOn_lieDeriv hf hV) y hy)
  obtain ⟨xmax, hxmax, hismax⟩ := hB.exists_isMaxOn hB_ne hcont
  refine ⟨hle, xmax, hxmax, hismax, hle.trans (csSup_le (hB_ne.image _) ?_)⟩
  rintro _ ⟨y, hy, rfl⟩; exact hismax hy

/-- Weak duality over `V ∈ C^1(ℝ^d, ℝ)` expressed directly with `⟪f y, gradient V.1 y⟫_ℝ`. -/
theorem maxLongTimeAvgOn_le_iInf_inner_gradient
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsCompact B) (hB_ne : B.Nonempty) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hΦ : ContinuousOn Φ B) (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ ≤
      ⨅ V : {V : EuclideanSpace ℝ (Fin d) → ℝ // ContDiff ℝ 1 V},
        sSup ((fun y ↦ Φ y + ⟪f y, gradient V.1 y⟫_ℝ) '' B) := by
  simp_rw [← Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient]
  exact Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_le_iInf hB hB_ne hB_inv hΦ hf hφ_deriv

/-- Convexity of `V ↦ sSup ((fun y ↦ Φ y + ⟪f y, gradient V y⟫_ℝ) '' B)` on `C^1(ℝ^d, ℝ)`. -/
theorem convexOn_sSup_add_inner_gradient
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hΦ : ContinuousOn Φ B) (hf : ContinuousOn f B) :
    ConvexOn ℝ {V : EuclideanSpace ℝ (Fin d) → ℝ | ContDiff ℝ 1 V}
      (fun V ↦ sSup ((fun y ↦ Φ y + ⟪f y, gradient V y⟫_ℝ) '' B)) := by
  refine ⟨fun V₁ hV₁ V₂ hV₂ a b _ _ _ ↦ ?_, fun V₁ hV₁ V₂ hV₂ a b ha hb hab ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hV₁ hV₂ ⊢; exact (hV₁.const_smul a).add (hV₂.const_smul b)
  · rw [Set.mem_ofPred_eq] at hV₁ hV₂
    simpa only [Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient, smul_eq_mul] using
      Dynamics.AuxiliaryFunction.sSup_add_lieDeriv_combo_le hB hB_ne hΦ hf hV₁ hV₂ ha hb hab

/-- Infinitesimal invariance (Lagrange-multiplier characterization) on compact forward-invariant
`B ⊆ ℝ^d`: `μ` is semiflow-invariant iff `∫_B ⟪f x, gradient V x⟫_ℝ dμ = 0` for all `V ∈ C^1`. -/
theorem mem_semiflowInvariantProbMeasures_iff_integral_grad_zero
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContDiff ℝ 1 f) (hB : IsCompact B) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {μ : ProbabilityMeasure B} :
    μ ∈ Dynamics.AuxiliaryFunction.semiflowInvariantProbMeasures φ B ↔
      ∀ V : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 V →
        ∫ x : B, ⟪f x.1, gradient V x.1⟫_ℝ ∂(μ : Measure B) = 0 := by
  simp_rw [← Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient]
  exact Dynamics.AuxiliaryFunction.mem_semiflowInvariant_iff_integral_lieDeriv_eq_zero
    hf hB hB_inv hφ_deriv (μ := μ)

/-- **Tobasco–Goluskin–Doering Strong Min-Max and Invariant-Measure Duality on `ℝ^d`**: on
nonempty compact forward-invariant `B ⊆ ℝ^d` (`C^1` field `f`, continuous `Φ`),
`Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ` equals the `C^1` auxiliary-function infimum and
the supremum over `Dynamics.AuxiliaryFunction.semiflowInvariantProbMeasures φ B`, attained by an
invariant probability measure `μ₀`. -/
theorem tobasco_goluskin_doering_duality
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContDiff ℝ 1 f) (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ =
        ⨅ V : {V : EuclideanSpace ℝ (Fin d) → ℝ // ContDiff ℝ 1 V},
          sSup ((fun y ↦ Φ y + ⟪f y, gradient V.1 y⟫_ℝ) '' B) ∧
      Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ =
        sSup ((fun μ : ProbabilityMeasure B ↦ ∫ x : B, Φ x ∂(μ : Measure B)) ''
          Dynamics.AuxiliaryFunction.semiflowInvariantProbMeasures φ B) ∧
      ∃ μ₀ ∈ Dynamics.AuxiliaryFunction.semiflowInvariantProbMeasures φ B,
        ∫ x : B, Φ x ∂(μ₀ : Measure B) = Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ :=
  ⟨Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_euclidean_eq_iInf_sSup hf hB hB_ne hB_inv hΦ
  hφ_deriv,
    Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_eq_sSup_semiflowInvariantProbMeasures
      hf hB hB_ne hB_inv hΦ hφ_deriv,
    Dynamics.AuxiliaryFunction.exists_mem_semiflowInvariantProbMeasures_integral_eq
      hf hB hB_ne hB_inv hΦ hφ_deriv⟩
end AuxiliaryBoundsAndDuality

/-! ### 3. Nonnegativity Certificates, Polynomial Systems, and SOS $\mathcal{S}$-Procedure -/

section NonnegAndPolynomialSOS
variable {d : ℕ}

/-- Pointwise nonnegativity certificate `0 ≤ U - Φ y - ⟪f y, gradient V y⟫_ℝ` on compact `B ⊆ ℝ^d`
certifying `Dynamics.AuxiliaryFunction.longTimeAvgReal Φ x ≤ U` for every `IsAutoTrajectoryOn f B
x`. -/
theorem longTimeAvgReal_le_of_sub_inner_gradient_nonneg
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ V : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {U : ℝ} (hB : IsCompact B) (hΦ : Continuous Φ)
    (hV : ContDiff ℝ 1 V) (hf : Continuous f) (hx : IsAutoTrajectoryOn f B x)
    (hcert : ∀ y ∈ B, 0 ≤ U - Φ y - ⟪f y, gradient V y⟫_ℝ) :
    Dynamics.AuxiliaryFunction.longTimeAvgReal Φ x ≤ U := by
  obtain ⟨hx_deriv, T₀, hT₀, hx_mem⟩ := hx
  refine Dynamics.AuxiliaryFunction.longTimeAvgReal_le_of_eventually_mem_of_sub_nonneg hB hΦ hV hf
    hx_deriv
    ⟨T₀, hT₀, hx_mem⟩ fun y hy ↦ ?_
  rw [Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient]; exact hcert y hy

/-- Pointwise nonnegativity certificate `0 ≤ U - Φ y - ⟪f y, gradient V y⟫_ℝ` on compact nonempty
forward-invariant `B ⊆ ℝ^d` certifying `Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ ≤ U`. -/
theorem maxLongTimeAvgOn_le_of_sub_inner_gradient_nonneg
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ V : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))} {U : ℝ}
    (hB : IsCompact B) (hB_ne : B.Nonempty) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hΦ : ContinuousOn Φ B) (hV : ContDiff ℝ 1 V) (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    (hcert : ∀ y ∈ B, 0 ≤ U - Φ y - ⟪f y, gradient V y⟫_ℝ) :
    Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ ≤ U := by
  refine (maxLongTimeAvgOn_le_sSup_add_inner_gradient
    hB hB_ne hB_inv hΦ hV hf hφ_deriv).1.trans (csSup_le (hB_ne.image _) ?_)
  rintro _ ⟨y, hy, rfl⟩; linarith [hcert y hy]

/-- Euclidean vector field associated to `p : Fin d → MvPolynomial (Fin d) ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyFieldVec (p : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ eval x.ofLp (p i)
/-- Definitional formula for `polyFieldVec`. -/
theorem polyFieldVec_def (p : Fin d → MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyFieldVec p x = WithLp.toLp 2 (fun i ↦ eval x.ofLp (p i)) := rfl
/-- Coordinate evaluation of `polyFieldVec`. -/
@[simp, grind =] theorem polyFieldVec_apply (p : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : polyFieldVec p x i = eval x.ofLp (p i) := rfl

private lemma contDiff_mvPolynomial_eval_fun (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ 1 (fun y : Fin d → ℝ ↦ eval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ 1 (fun y : Fin d → ℝ ↦ y i) := contDiff_pi.mp contDiff_id i
    simpa only [map_mul, eval_X] using hp.mul hi

/-- Every multivariate real polynomial induces a `C^1` function on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_mvPolynomial_eval_euclidean (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ eval z.ofLp P) :=
  (contDiff_mvPolynomial_eval_fun P).comp (EuclideanSpace.equiv (Fin d) ℝ).contDiff

/-- Every polynomial vector field `p : Fin d → MvPolynomial (Fin d) ℝ` induces a `C^1` vector
field `polyFieldVec p` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_polyFieldVec (p : Fin d → MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ 1 (polyFieldVec p) := by
  let L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have hpi : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ fun i : Fin d ↦ eval x.ofLp (p i)) :=
    contDiff_pi.mpr fun i ↦ contDiff_mvPolynomial_eval_euclidean (p i)
  convert L.contDiff.comp hpi using 1
  ext x i; rfl

/-- Exact bridge between Euclidean Lie derivative along `polyFieldVec p` and formal
`Dynamics.AuxiliaryFunction.polyLieDeriv p V`: `⟪polyFieldVec p x, ∇(z ↦ eval z.ofLp V) x⟫_ℝ = eval
x.ofLp
(polyLieDeriv p V)`. -/
theorem inner_gradient_polyEval_eq_eval_polyLieDeriv (p : Fin d → MvPolynomial (Fin d) ℝ)
    (V : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪polyFieldVec p x, gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ eval z.ofLp V) x⟫_ℝ =
      eval x.ofLp (Dynamics.AuxiliaryFunction.polyLieDeriv p V) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ eval z.ofLp V
  let E := EuclideanSpace.equiv (Fin d) ℝ
  let L : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (eval x.ofLp (pderiv i V))
  have hg : HasFDerivAt g (L.comp (E : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) x :=
    (Dynamics.AuxiliaryFunction.hasFDerivAt_mvPolynomial_eval V x.ofLp).comp x
    E.toContinuousLinearMap.hasFDerivAt
  rw [← Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient (fun _ ↦ polyFieldVec p x) g x,
    Dynamics.AuxiliaryFunction.lieDeriv_apply, hg.fderiv]
  simp [L, E, Dynamics.AuxiliaryFunction.eval_polyLieDeriv]

/-- Any `Dynamics.AuxiliaryFunction.IsSOSSProcedureCert` bounds
`Dynamics.AuxiliaryFunction.longTimeAvgReal` of `eval · Φ` along
every `IsAutoTrajectoryOn (polyFieldVec p) B x` in compact `B ⊆ semialgebraicSet g h`. -/
theorem longTimeAvgReal_le_of_isSOSSProcedureCert {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : Fin d → MvPolynomial (Fin d) ℝ} {Φ : MvPolynomial (Fin d) ℝ}
    {g : ι → MvPolynomial (Fin d) ℝ} {h : κ → MvPolynomial (Fin d) ℝ}
    {dV dS dQ : ℕ} {U : ℝ} {V : MvPolynomial (Fin d) ℝ}
    (hcert : Dynamics.AuxiliaryFunction.IsSOSSProcedureCert p Φ g h dV dS dQ U V)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCompact B)
    (hB_sub : ∀ y ∈ B, y.ofLp ∈ Dynamics.AuxiliaryFunction.semialgebraicSet g h)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsAutoTrajectoryOn (polyFieldVec p) B x) :
    Dynamics.AuxiliaryFunction.longTimeAvgReal (fun y ↦ eval y.ofLp Φ) x ≤ U := by
  refine longTimeAvgReal_le_of_sub_inner_gradient_nonneg hB
    (contDiff_mvPolynomial_eval_euclidean Φ).continuous (contDiff_mvPolynomial_eval_euclidean V)
    (contDiff_polyFieldVec p).continuous hx fun y hy ↦ ?_
  rw [inner_gradient_polyEval_eq_eval_polyLieDeriv]
  linarith [hcert.eval_add_polyLieDeriv_le (hB_sub y hy)]

/-- Any `Dynamics.AuxiliaryFunction.IsSOSSProcedureCert` bounds
`Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B (eval · Φ)` on
compact nonempty forward-invariant `B` contained in `Dynamics.AuxiliaryFunction.semialgebraicSet g
h`. -/
theorem maxLongTimeAvgOn_le_of_isSOSSProcedureCert {ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} {p : Fin d → MvPolynomial (Fin d) ℝ}
    {Φ : MvPolynomial (Fin d) ℝ} {g : ι → MvPolynomial (Fin d) ℝ} {h : κ → MvPolynomial (Fin d) ℝ}
    {dV dS dQ : ℕ} {U : ℝ} {V : MvPolynomial (Fin d) ℝ}
    (hcert : Dynamics.AuxiliaryFunction.IsSOSSProcedureCert p Φ g h dV dS dQ U V)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hB_sub : ∀ y ∈ B, y.ofLp ∈ Dynamics.AuxiliaryFunction.semialgebraicSet g h)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (polyFieldVec p (φ t x)) t) :
    Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B (fun y ↦ eval y.ofLp Φ) ≤ U := by
  refine maxLongTimeAvgOn_le_of_sub_inner_gradient_nonneg hB hB_ne hB_inv
    (contDiff_mvPolynomial_eval_euclidean Φ).continuous.continuousOn
    (contDiff_mvPolynomial_eval_euclidean V)
    (contDiff_polyFieldVec p).continuous.continuousOn hφ_deriv fun y hy ↦ ?_
  rw [inner_gradient_polyEval_eq_eval_polyLieDeriv]
  linarith [hcert.eval_add_polyLieDeriv_le (hB_sub y hy)]

/-- Any single-equality certificate `Dynamics.AuxiliaryFunction.IsEqualitySOSCert p Φ h U V S`
bounds
`Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B (eval · Φ)` on compact nonempty forward-invariant
`B ⊆ {y | eval y.ofLp h = 0}`. -/
theorem maxLongTimeAvgOn_le_of_isEqualitySOSCert {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {p : Fin d → MvPolynomial (Fin d) ℝ} {Φ h : MvPolynomial (Fin d) ℝ} {U : ℝ}
    {V S : MvPolynomial (Fin d) ℝ} (hcert : Dynamics.AuxiliaryFunction.IsEqualitySOSCert p Φ h U V
    S)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hB_sub : ∀ y ∈ B, eval y.ofLp h = 0)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (polyFieldVec p (φ t x)) t) :
    Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B (fun y ↦ eval y.ofLp Φ) ≤ U := by
  obtain ⟨dS, hproc⟩ := hcert.exists_isSOSSProcedureCert
  exact maxLongTimeAvgOn_le_of_isSOSSProcedureCert hproc hB hB_ne hB_inv
    (fun y hy ↦ ⟨fun j ↦ j.elim0, fun _ ↦ hB_sub y hy⟩) hφ_deriv

/-- **Semidefinite Program Formulation of `IsSOSSProcedureCert`**:
`Dynamics.AuxiliaryFunction.IsSOSSProcedureCert`
is equivalent to existence of positive semidefinite Gram matrices `Q₀` and `Q j` representing the
SOS multipliers via `Optimization.SumOfSquares.gramPoly`. -/
theorem isSOSSProcedureCert_iff_exists_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : Fin d → MvPolynomial (Fin d) ℝ} {Φ : MvPolynomial (Fin d) ℝ}
    {g : ι → MvPolynomial (Fin d) ℝ} {h : κ → MvPolynomial (Fin d) ℝ}
    {dV dS dQ : ℕ} {U : ℝ} {V : MvPolynomial (Fin d) ℝ} :
    Dynamics.AuxiliaryFunction.IsSOSSProcedureCert p Φ g h dV dS dQ U V ↔ V.totalDegree ≤ dV ∧
      ∃ (Q₀ : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin d) dS)
            (Optimization.SumOfSquares.BoundedDegreeIndex (Fin d) dS) ℝ)
          (Q : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Fin d) dS)
            (Optimization.SumOfSquares.BoundedDegreeIndex (Fin d) dS) ℝ)
          (q : κ → MvPolynomial (Fin d) ℝ),
        Q₀.PosSemidef ∧ (∀ j, (Q j).PosSemidef) ∧ (∀ k, (q k).totalDegree ≤ dQ) ∧
        C U - Φ - Dynamics.AuxiliaryFunction.polyLieDeriv p V = Optimization.SumOfSquares.gramPoly
        Q₀ +
          ∑ j, Optimization.SumOfSquares.gramPoly (Q j) * g j + ∑ k, q k * h k := by
  rw [Dynamics.AuxiliaryFunction.isSOSSProcedureCert_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s₀, s, q, hs₀, hs, hq, heq⟩
    obtain ⟨Q₀, hQ₀, rfl⟩ :=
      Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp hs₀
    choose Q hQ hQeq using fun j ↦
      Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp (hs j)
    exact ⟨Q₀, Q, q, hQ₀, hQ, hq, by simpa only [hQeq] using heq⟩
  · rintro ⟨Q₀, Q, q, hQ₀, hQ, hq, heq⟩
    exact ⟨Optimization.SumOfSquares.gramPoly Q₀,
      fun j ↦ Optimization.SumOfSquares.gramPoly (Q j), q,
      Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hQ₀,
      fun j ↦ Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef (hQ j), hq, heq⟩

/-- **Convexity, Hierarchy Antitonicity, and Putinar Box Completeness for Polynomial Systems**:
fixed-degree SOS certificates `(U, V)` are convex; `Dynamics.AuxiliaryFunction.optimalSOSBound`
upper-bounds
`Dynamics.AuxiliaryFunction.maxLongTimeAvgOn` and is antitone in `(dV, dS, dQ)`; and under box
generators
`X i - C (-R)` and `C R - X i`, any polynomial bound `U` is approached within `U + ε`. -/
theorem optimalSOSBound_poly_hierarchy {ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} (p : Fin d → MvPolynomial (Fin d) ℝ)
    (Φ : MvPolynomial (Fin d) ℝ) (g : ι → MvPolynomial (Fin d) ℝ) (h : κ → MvPolynomial (Fin d) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hB_sub : ∀ y ∈ B, y.ofLp ∈ Dynamics.AuxiliaryFunction.semialgebraicSet g h)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (polyFieldVec p (φ t x)) t)
    {dV₁ dV₂ dS₁ dS₂ dQ₁ dQ₂ : ℕ} (hdV : dV₁ ≤ dV₂) (hdS : dS₁ ≤ dS₂) (hdQ : dQ₁ ≤ dQ₂)
    (hne : (Dynamics.AuxiliaryFunction.sosFeasibleBounds p Φ g h dV₁ dS₁ dQ₁).Nonempty) :
    Convex ℝ {UV : ℝ × MvPolynomial (Fin d) ℝ |
        Dynamics.AuxiliaryFunction.IsSOSSProcedureCert p Φ g h dV₁ dS₁ dQ₁ UV.1 UV.2} ∧
      Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B (fun y ↦ eval y.ofLp Φ) ≤
        Dynamics.AuxiliaryFunction.optimalSOSBound p Φ g h dV₂ dS₂ dQ₂ ∧
      Dynamics.AuxiliaryFunction.optimalSOSBound p Φ g h dV₂ dS₂ dQ₂ ≤
        Dynamics.AuxiliaryFunction.optimalSOSBound p Φ g h dV₁ dS₁ dQ₁ ∧
      ∀ {R : ℝ}, (∀ i : Fin d, ∃ j : ι, g j = X i - C (-R)) →
        (∀ i : Fin d, ∃ j : ι, g j = C R - X i) → ∀ {V : MvPolynomial (Fin d) ℝ} {U : ℝ},
        (∀ x ∈ Dynamics.AuxiliaryFunction.semialgebraicSet g h,
          eval x Φ + eval x (Dynamics.AuxiliaryFunction.polyLieDeriv p V) ≤ U) →
        ∀ {ε : ℝ}, 0 < ε → ∃ dS dQ : ℕ,
          Dynamics.AuxiliaryFunction.optimalSOSBound p Φ g h V.totalDegree dS dQ ≤ U + ε := by
  have hne₂ : (Dynamics.AuxiliaryFunction.sosFeasibleBounds p Φ g h dV₂ dS₂ dQ₂).Nonempty :=
    hne.mono (Dynamics.AuxiliaryFunction.sosFeasibleBounds_mono hdV hdS hdQ)
  have hbdd : ∀ dV dS dQ, BddBelow (
      Dynamics.AuxiliaryFunction.sosFeasibleBounds p Φ g h dV dS dQ) :=
    fun dV dS dQ ↦ ⟨
        Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B (fun y ↦ eval y.ofLp Φ), fun U hU ↦ by
      obtain ⟨V, hV⟩ := (Dynamics.AuxiliaryFunction.mem_sosFeasibleBounds_iff).mp hU
      exact maxLongTimeAvgOn_le_of_isSOSSProcedureCert hV hB hB_ne hB_inv hB_sub hφ_deriv⟩
  have hle₂ : Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B (fun y ↦ eval y.ofLp Φ) ≤
      Dynamics.AuxiliaryFunction.optimalSOSBound p Φ g h dV₂ dS₂ dQ₂ := by
    rw [Dynamics.AuxiliaryFunction.optimalSOSBound_def]
    refine le_csInf hne₂ fun U hU ↦ ?_
    obtain ⟨V, hV⟩ := (Dynamics.AuxiliaryFunction.mem_sosFeasibleBounds_iff).mp hU
    exact maxLongTimeAvgOn_le_of_isSOSSProcedureCert hV hB hB_ne hB_inv hB_sub hφ_deriv
  refine ⟨Dynamics.AuxiliaryFunction.convex_setOf_isSOSSProcedureCert p Φ g h dV₁ dS₁ dQ₁, hle₂,
    Dynamics.AuxiliaryFunction.optimalSOSBound_anti hdV hdS hdQ hne (hbdd dV₂ dS₂ dQ₂), ?_⟩
  intro R hlow hhigh V U hbound ε hε
  obtain ⟨dS, dQ, hcert⟩ :=
    Dynamics.AuxiliaryFunction.exists_isSOSSProcedureCert_of_semialgebraic_box_bound hlow hhigh
    hbound hε
  refine ⟨dS, dQ, ?_⟩; rw [Dynamics.AuxiliaryFunction.optimalSOSBound_def]
  exact csInf_le (hbdd V.totalDegree dS dQ)
    ((Dynamics.AuxiliaryFunction.mem_sosFeasibleBounds_iff).mpr ⟨V, hcert⟩)
end NonnegAndPolynomialSOS

/-! ### 4. Autonomous Trigonometric, Quasiperiodic, and Periodic Polynomial Lifts -/

section NonAutonomousLifting
variable {d : ℕ}

/-- Unit-circle conservation for `Dynamics.AuxiliaryFunction.trigLiftField` on `ℝ^d × ℝ × ℝ`: along
any lifted trajectory `(x, u, v)`, `u(t)^2 + v(t)^2 = u(0)^2 + v(0)^2` and unit-circle invariance
holds iff `u(0)^2 + v(0)^2 = 1`. -/
theorem trigLift_unit_circle_conservation
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {u v : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ (x s, u s, v s))
      (Dynamics.AuxiliaryFunction.trigLiftField F ω (x t, u t, v t)) t) :
    (∀ t : ℝ, u t ^ 2 + v t ^ 2 = u 0 ^ 2 + v 0 ^ 2) ∧
      ((∀ t : ℝ, u t ^ 2 + v t ^ 2 = 1) ↔ u 0 ^ 2 + v 0 ^ 2 = 1) := by
  have hu : ∀ t, HasDerivAt u (-ω * v t) t := fun t ↦ (hderiv t).snd.fst
  have hv : ∀ t, HasDerivAt v (ω * u t) t := fun t ↦ (hderiv t).snd.snd
  exact ⟨fun t ↦ Dynamics.AuxiliaryFunction.harmonic_add_sq_eq_initial hu hv t,
    Dynamics.AuxiliaryFunction.harmonic_unit_circle_iff_initial hu hv⟩

/-- Exact equivalence between non-autonomous systems `x'(t) = F(x(t), cos(ω t), sin(ω t))` on
`ℝ^d` and the autonomous lifted system `Dynamics.AuxiliaryFunction.trigLiftField F ω` on the unit
circle (at zero initial phase and arbitrary phase-shifted initial data), plus clockwise
`u' = γ v, v' = -γ u`. -/
theorem trigLift_equiv_nonautonomous
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (ω γ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (u v : ℝ → ℝ) :
    (((∀ t, HasDerivAt (fun s ↦ (x s, u s, v s))
        (Dynamics.AuxiliaryFunction.trigLiftField F ω (x t, u t, v t)) t) ∧ u 0 = 1 ∧ v 0 = 0) ↔
      (∀ t, HasDerivAt x (F (x t) (Real.cos (ω * t)) (Real.sin (ω * t))) t) ∧
        ∀ t, u t = Real.cos (ω * t) ∧ v t = Real.sin (ω * t)) ∧
    (((∀ t, HasDerivAt (fun s ↦ (x s, u s, v s))
        (Dynamics.AuxiliaryFunction.trigLiftField F ω (x t, u t, v t)) t) ∧ u 0 ^ 2 + v 0 ^ 2 = 1) ↔
      ∃ θ : ℝ, (∀ t, HasDerivAt x (F (x t) (Real.cos (ω * t + θ)) (Real.sin (ω * t + θ))) t) ∧
        ∀ t, u t = Real.cos (ω * t + θ) ∧ v t = Real.sin (ω * t + θ)) ∧
    (((∀ t, HasDerivAt u (γ * v t) t ∧ HasDerivAt v (-γ * u t) t) ∧ u 0 ^ 2 + v 0 ^ 2 = 1) ↔
      ∃ θ : ℝ, ∀ t : ℝ, u t = Real.sin (γ * t + θ) ∧ v t = Real.cos (γ * t + θ)) :=
  ⟨Dynamics.AuxiliaryFunction.hasDerivAt_trigLift_zero_phase_iff F ω,
    Dynamics.AuxiliaryFunction.trigLift_unit_circle_iff F ω,
    Dynamics.AuxiliaryFunction.harmonic_sin_cos_iff⟩

/-- `(d + 2)`-dimensional autonomous polynomial vector field lifting `p : Fin d → MvPolynomial
(Fin (d + 2)) ℝ` by appending `x_{d+1}' = -ω x_{d+2}`, `x_{d+2}' = ω x_{d+1}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def trigLiftPolyField (p : Fin d → MvPolynomial (Fin (d + 2)) ℝ) (ω : ℝ) :
    Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℝ :=
  Fin.append p ![-C ω * X (Fin.natAdd d 1), C ω * X (Fin.natAdd d 0)]
/-- Definitional formula for `trigLiftPolyField`. -/
theorem trigLiftPolyField_def (p : Fin d → MvPolynomial (Fin (d + 2)) ℝ) (ω : ℝ) :
    trigLiftPolyField p ω =
      Fin.append p ![-C ω * X (Fin.natAdd d 1), C ω * X (Fin.natAdd d 0)] := rfl
@[simp, grind =] theorem trigLiftPolyField_castAdd (p : Fin d → MvPolynomial (Fin (d + 2)) ℝ)
    (ω : ℝ) (i : Fin d) : trigLiftPolyField p ω (Fin.castAdd 2 i) = p i := by
  simp [trigLiftPolyField_def]
@[simp, grind =] theorem trigLiftPolyField_natAdd_zero (p : Fin d → MvPolynomial (Fin (d + 2)) ℝ)
    (ω : ℝ) : trigLiftPolyField p ω (Fin.natAdd d 0) = -C ω * X (Fin.natAdd d 1) := by
  simp [trigLiftPolyField_def]
@[simp, grind =] theorem trigLiftPolyField_natAdd_one (p : Fin d → MvPolynomial (Fin (d + 2)) ℝ)
    (ω : ℝ) : trigLiftPolyField p ω (Fin.natAdd d 1) = C ω * X (Fin.natAdd d 0) := by
  simp [trigLiftPolyField_def]

/-- Algebraic unit-circle constraint `1 - x_{d+1}^2 - x_{d+2}^2` in `MvPolynomial (Fin (d + 2)) ℝ`
for the `(d + 2)`-variable autonomous polynomial lift. -/
@[expose, nolint defsWithUnderscore]
noncomputable def trigCircleConstraint (d : ℕ) : MvPolynomial (Fin (d + 2)) ℝ :=
  1 - X (Fin.natAdd d 0) ^ 2 - X (Fin.natAdd d 1) ^ 2
/-- Definitional formula for `trigCircleConstraint`. -/
theorem trigCircleConstraint_def (d : ℕ) :
    trigCircleConstraint d = 1 - X (Fin.natAdd d 0) ^ 2 - X (Fin.natAdd d 1) ^ 2 := rfl
/-- Evaluation formula for `trigCircleConstraint`. -/
@[simp, grind =] theorem eval_trigCircleConstraint (d : ℕ) (z : Fin (d + 2) → ℝ) :
    eval z (trigCircleConstraint d) = 1 - z (Fin.natAdd d 0) ^ 2 - z (Fin.natAdd d 1) ^ 2 := by
  simp [trigCircleConstraint_def]

/-- Exact equivalence for the `(d + 2)`-variable polynomial differential-algebraic lift
`trigLiftPolyField p ω` with initial condition `(z 0 (natAdd d 0), z 0 (natAdd d 1)) = (1, 0)`. -/
theorem hasDerivAt_trigLiftPolyField_iff (p : Fin d → MvPolynomial (Fin (d + 2)) ℝ) (ω : ℝ)
    (z : ℝ → Fin (d + 2) → ℝ) :
    ((∀ t : ℝ, HasDerivAt z (fun k ↦ eval (z t) (trigLiftPolyField p ω k)) t) ∧
        z 0 (Fin.natAdd d 0) = 1 ∧ z 0 (Fin.natAdd d 1) = 0) ↔
      ((∀ t : ℝ, HasDerivAt (fun s (i : Fin d) ↦ z s (Fin.castAdd 2 i))
          (fun i ↦ eval (Fin.append (fun j : Fin d ↦ z t (Fin.castAdd 2 j))
            ![Real.cos (ω * t), Real.sin (ω * t)]) (p i)) t) ∧
        (∀ t : ℝ, z t (Fin.natAdd d 0) = Real.cos (ω * t) ∧
          z t (Fin.natAdd d 1) = Real.sin (ω * t))) := by
  let F : (Fin d → ℝ) → ℝ → ℝ → (Fin d → ℝ) := fun y u v i ↦ eval (Fin.append y ![u, v]) (p i)
  let x : ℝ → Fin d → ℝ := fun s i ↦ z s (Fin.castAdd 2 i)
  let u : ℝ → ℝ := fun s ↦ z s (Fin.natAdd d 0)
  let v : ℝ → ℝ := fun s ↦ z s (Fin.natAdd d 1)
  have hz_split : ∀ t : ℝ, Fin.append (x t) ![u t, v t] = z t := fun t ↦ by
    ext k; cases k using Fin.addCases with
    | left i => simp [x]
    | right j => fin_cases j <;> simp [u, v]
  have hpi : (∀ t : ℝ, HasDerivAt z (fun k ↦ eval (z t) (trigLiftPolyField p ω k)) t) ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ (x s, u s, v s))
        (Dynamics.AuxiliaryFunction.trigLiftField F ω (x t, u t, v t)) t := by
    refine forall_congr' fun t ↦ ?_
    rw [hasDerivAt_pi, Fin.forall_fin_add, Fin.forall_fin_two]
    have h1 : (∀ i : Fin d, HasDerivAt (fun s ↦ z s (Fin.castAdd 2 i))
          (eval (z t) (trigLiftPolyField p ω (Fin.castAdd 2 i))) t) ↔
        HasDerivAt x (F (x t) (u t) (v t)) t := by
      rw [hasDerivAt_pi]; refine forall_congr' fun i ↦ ?_
      simp only [trigLiftPolyField_castAdd, F, hz_split t]; dsimp only [x]; exact Iff.rfl
    have h2 : (HasDerivAt (fun s ↦ z s (Fin.natAdd d 0))
          (eval (z t) (trigLiftPolyField p ω (Fin.natAdd d 0))) t ∧
          HasDerivAt (fun s ↦ z s (Fin.natAdd d 1))
            (eval (z t) (trigLiftPolyField p ω (Fin.natAdd d 1))) t) ↔
        HasDerivAt (fun s ↦ (u s, v s)) (-ω * v t, ω * u t) t := by
      simp only [trigLiftPolyField_natAdd_zero, trigLiftPolyField_natAdd_one,
        map_mul, map_neg, eval_C, eval_X, u, v]
      exact ⟨fun ⟨ha, hb⟩ ↦ ha.prodMk hb, fun h ↦ ⟨h.fst, h.snd⟩⟩
    rw [h1, h2]; exact ⟨fun ⟨hx, huv⟩ ↦ hx.prodMk huv, fun h ↦ ⟨h.fst, h.snd⟩⟩
  rw [hpi]; exact Dynamics.AuxiliaryFunction.hasDerivAt_trigLift_zero_phase_iff F ω

/-- **Origin-exclusion necessity**: omitting the unit-circle constraint admits `(x, 0, 0)` as a
spurious autonomous trajectory of `Dynamics.AuxiliaryFunction.trigLiftField F ω` with `0^2 + 0^2 =
0 ≠ 1`, which cannot arise from any `(cos(ω t + θ), sin(ω t + θ))` forcing. -/
theorem trigLift_origin_exclusion_witness
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ t : ℝ, HasDerivAt x (F (x t) 0 0) t) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ (x s, (0 : ℝ → ℝ) s, (0 : ℝ → ℝ) s))
        (Dynamics.AuxiliaryFunction.trigLiftField F ω (x t, 0, 0)) t) ∧
      (∀ t : ℝ, (0 : ℝ → ℝ) t ^ 2 + (0 : ℝ → ℝ) t ^ 2 = 0) ∧
      ¬ ∃ θ : ℝ, ∀ t : ℝ, (0 : ℝ → ℝ) t = Real.cos (ω * t + θ) ∧
        (0 : ℝ → ℝ) t = Real.sin (ω * t + θ) := by
  obtain ⟨hderiv, hzero, hno⟩ :=
      Dynamics.AuxiliaryFunction.harmonic_zero_solution_not_unit_circle ω
  exact ⟨fun t ↦ (hx t).prodMk ((hderiv t).1.prodMk (hderiv t).2), hzero, hno⟩

/-- **Finite-frequency quasiperiodic autonomous lift**: for `m` independent frequencies
`ω : Fin m → ℝ` on `ℝ^d × (Fin m → ℝ × ℝ)`, `Dynamics.AuxiliaryFunction.quasiperiodicLiftField F ω`
preserves every torus radius and is equivalent on the invariant `m`-torus to the quasiperiodic ODE
`x'(t) = F(x(t), j ↦ (cos(ω_j t + θ_j), sin(ω_j t + θ_j)))`. -/
theorem quasiperiodicLift_torus_and_conservation
    {m : ℕ} (F : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ × ℝ) → EuclideanSpace ℝ (Fin d))
    (ω : Fin m → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) (w : ℝ → Fin m → ℝ × ℝ) :
    ((∀ t : ℝ, HasDerivAt (fun s ↦ (x s, w s))
        (Dynamics.AuxiliaryFunction.quasiperiodicLiftField F ω (x t, w t)) t) →
      ∀ t : ℝ, ∀ j : Fin m, (w t j).1 ^ 2 + (w t j).2 ^ 2 = (w 0 j).1 ^ 2 + (w 0 j).2 ^ 2) ∧
    (((∀ t : ℝ, HasDerivAt (fun s ↦ (x s, w s))
        (Dynamics.AuxiliaryFunction.quasiperiodicLiftField F ω (x t, w t)) t) ∧
        ∀ j : Fin m, (w 0 j).1 ^ 2 + (w 0 j).2 ^ 2 = 1) ↔
      ∃ θ : Fin m → ℝ,
        (∀ t : ℝ, HasDerivAt x (F (x t) (fun j ↦ (Real.cos (ω j * t + θ j),
            Real.sin (ω j * t + θ j)))) t) ∧
          ∀ t : ℝ, ∀ j : Fin m, w t j = (Real.cos (ω j * t + θ j), Real.sin (ω j * t + θ j))) := by
  refine ⟨fun hderiv t j ↦ ?_, Dynamics.AuxiliaryFunction.quasiperiodicLift_torus_iff F ω⟩
  have hwj : ∀ s : ℝ, HasDerivAt (fun r ↦ w r j) (-ω j * (w s j).2, ω j * (w s j).1) s :=
    fun s ↦ hasDerivAt_pi.mp (hderiv s).snd j
  exact Dynamics.AuxiliaryFunction.harmonic_add_sq_eq_initial (fun s ↦ (hwj s).fst)
    (fun s ↦ (hwj s).snd) t

/-- Bivariate polynomial in `(u, v) = (cos(ω t), sin(ω t))` representing a finite Fourier linear
combination `∑_{n ≤ N} (a n * cos(n ω t) + b n * sin(n ω t))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fourierHarmonicPoly (a b : ℕ → ℝ) (N : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    (C (a n) * Dynamics.AuxiliaryFunction.cosHarmonicPoly n + C (b n) *
    Dynamics.AuxiliaryFunction.sinHarmonicPoly n)
/-- Definitional formula for `fourierHarmonicPoly`. -/
theorem fourierHarmonicPoly_def (a b : ℕ → ℝ) (N : ℕ) :
    fourierHarmonicPoly a b N = ∑ n ∈ Finset.range (N + 1),
      (C (a n) * Dynamics.AuxiliaryFunction.cosHarmonicPoly n +
        C (b n) * Dynamics.AuxiliaryFunction.sinHarmonicPoly n) := rfl
/-- Evaluating `fourierHarmonicPoly a b N` at `![cos(ω t), sin(ω t)]` recovers the finite Fourier
sum `∑ n ∈ Finset.range (N + 1), (a n * cos(n * (ω * t)) + b n * sin(n * (ω * t)))`. -/
@[simp, grind =] theorem eval_fourierHarmonicPoly (a b : ℕ → ℝ) (N : ℕ) (ω t : ℝ) :
    eval ![Real.cos (ω * t), Real.sin (ω * t)] (fourierHarmonicPoly a b N) =
      ∑ n ∈ Finset.range (N + 1),
        (a n * Real.cos (n * (ω * t)) + b n * Real.sin (n * (ω * t))) := by
  rw [fourierHarmonicPoly_def, map_sum]; exact Finset.sum_congr rfl fun n _ ↦ by simp

/-- Total degree of `fourierHarmonicPoly a b N` is at most `N`. -/
theorem totalDegree_fourierHarmonicPoly_le (a b : ℕ → ℝ) (N : ℕ) :
    (fourierHarmonicPoly a b N).totalDegree ≤ N := by
  rw [fourierHarmonicPoly_def]
  induction N with
  | zero =>
    simp [Dynamics.AuxiliaryFunction.cosHarmonicPoly_zero,
      Dynamics.AuxiliaryFunction.sinHarmonicPoly_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    refine (totalDegree_add _ _).trans (max_le (ih.trans (Nat.le_succ N)) ?_)
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by
        simpa only [totalDegree_C, zero_add] using
            Dynamics.AuxiliaryFunction.totalDegree_cosHarmonicPoly_le (N + 1))
    · exact (totalDegree_mul _ _).trans (by
        simpa only [totalDegree_C, zero_add] using
            Dynamics.AuxiliaryFunction.totalDegree_sinHarmonicPoly_le (N + 1))

/-- Autonomous lifting of a non-autonomous ODE with finite `2π / ω`-periodic Fourier forcing
`∑_{n ≤ N} (a_n cos(n ω t) + b_n sin(n ω t))` to `Dynamics.AuxiliaryFunction.trigLiftField`. -/
theorem hasDerivAt_trigLift_fourierPoly_iff
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b : ℕ → ℝ) (N : ℕ) (ω : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) (u v : ℝ → ℝ) :
    ((∀ t : ℝ, HasDerivAt (fun s ↦ (x s, u s, v s))
        (Dynamics.AuxiliaryFunction.trigLiftField (fun y u' v' ↦ F y (eval ![u', v']
        (fourierHarmonicPoly a b N))) ω
          (x t, u t, v t)) t) ∧ u 0 = 1 ∧ v 0 = 0) ↔
      (∀ t : ℝ, HasDerivAt x (F (x t) (∑ n ∈ Finset.range (N + 1),
          (a n * Real.cos (n * (ω * t)) + b n * Real.sin (n * (ω * t))))) t) ∧
        ∀ t : ℝ, u t = Real.cos (ω * t) ∧ v t = Real.sin (ω * t) := by
  rw [Dynamics.AuxiliaryFunction.hasDerivAt_trigLift_zero_phase_iff]
  simp only [eval_fourierHarmonicPoly]
end NonAutonomousLifting

/-! ### 5. Intended-Domain Witnesses -/

section ConcreteWitnesses

private theorem mem_sosFeasibleBounds_unit_iff_finOne {σ ι : Type*} [Fintype σ] [Fintype ι]
    {p : σ → MvPolynomial σ ℝ} {Φ h : MvPolynomial σ ℝ} {g : ι → MvPolynomial σ ℝ}
    {dV dS dQ : ℕ} {U : ℝ} :
    U ∈ Dynamics.AuxiliaryFunction.sosFeasibleBounds p Φ g (fun _ : Unit ↦ h) dV dS dQ ↔
      U ∈ Dynamics.AuxiliaryFunction.sosFeasibleBounds p Φ g ![h] dV dS dQ := by
  simp only [Dynamics.AuxiliaryFunction.mem_sosFeasibleBounds_iff,
    Dynamics.AuxiliaryFunction.isSOSSProcedureCert_iff]
  constructor
  · rintro ⟨V, hdV, s₀, s, q, hs₀, hs, hq, heq⟩
    refine ⟨V, hdV, s₀, s, fun _ ↦ q (), hs₀, hs, fun _ ↦ hq (), ?_⟩
    simpa [Fin.sum_univ_one] using heq
  · rintro ⟨V, hdV, s₀, s, q, hs₀, hs, hq, heq⟩
    refine ⟨V, hdV, s₀, s, fun _ ↦ q 0, hs₀, hs, fun _ ↦ hq 0, ?_⟩
    simpa [Fin.sum_univ_one] using heq

/-- **Harmonic-oscillator witness on `S¹ ⊆ ℝ^2`**: ties together
`Dynamics.AuxiliaryFunction.harmonicOscFlow`,
`Dynamics.AuxiliaryFunction.harmonicCosSinField`, `IsAutoTrajectoryOn`, exact min-max duality
(`1 / 2`), and the strict degree-0 vs degree-2 SOS hierarchy gap `1 / 2 < 1`. -/
theorem harmonicOsc_section2_witness (dS dQ : ℕ) :
    polyFieldVec Dynamics.AuxiliaryFunction.harmonicCosSinField =
        Dynamics.AuxiliaryFunction.harmonicOscField ∧
      (∀ x₀ ∈ Dynamics.AuxiliaryFunction.unitCircleEuclidean, IsAutoTrajectoryOn
        Dynamics.AuxiliaryFunction.harmonicOscField
        Dynamics.AuxiliaryFunction.unitCircleEuclidean
        (fun t ↦ Dynamics.AuxiliaryFunction.harmonicOscFlow t x₀)) ∧
      Dynamics.AuxiliaryFunction.maxLongTimeAvgOn Dynamics.AuxiliaryFunction.harmonicOscFlow
      Dynamics.AuxiliaryFunction.unitCircleEuclidean
        (fun x ↦ (x 0) ^ 2) = 1 / 2 ∧
      (⨅ V : {V : EuclideanSpace ℝ (Fin 2) → ℝ // ContDiff ℝ 1 V},
        sSup ((fun y ↦ (y 0) ^ 2 + ⟪Dynamics.AuxiliaryFunction.harmonicOscField y, gradient V.1
        y⟫_ℝ) ''
          Dynamics.AuxiliaryFunction.unitCircleEuclidean)) = 1 / 2 ∧
      (1 / 2 : ℝ) ∈ Dynamics.AuxiliaryFunction.sosFeasibleBounds
      Dynamics.AuxiliaryFunction.harmonicCosSinField (X 0 ^ 2) Fin.elim0
        ![Dynamics.AuxiliaryFunction.unitCirclePoly] 2 dS dQ ∧
      (∀ U ∈ Dynamics.AuxiliaryFunction.sosFeasibleBounds
      Dynamics.AuxiliaryFunction.harmonicCosSinField (X 0 ^ 2) Fin.elim0
        ![Dynamics.AuxiliaryFunction.unitCirclePoly] 0 dS dQ, 1 ≤ U) ∧
      Dynamics.AuxiliaryFunction.maxLongTimeAvgOn Dynamics.AuxiliaryFunction.harmonicOscFlow
      Dynamics.AuxiliaryFunction.unitCircleEuclidean
        (fun x ↦ (x 0) ^ 2) < 1 := by
  have hpoly : polyFieldVec Dynamics.AuxiliaryFunction.harmonicCosSinField =
      Dynamics.AuxiliaryFunction.harmonicOscField := by
    ext x i; fin_cases i <;> simp [Dynamics.AuxiliaryFunction.harmonicCosSinField_def]
  have hmax : Dynamics.AuxiliaryFunction.maxLongTimeAvgOn
      Dynamics.AuxiliaryFunction.harmonicOscFlow Dynamics.AuxiliaryFunction.unitCircleEuclidean
      (fun x ↦ (x 0) ^ 2) = 1 / 2 :=
        Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_harmonicOscFlow_sq_eq_half
  have hdual := Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_euclidean_eq_iInf_sSup
    (Φ := fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2)
    Dynamics.AuxiliaryFunction.contDiff_harmonicOscField
    Dynamics.AuxiliaryFunction.isCompact_unitCircleEuclidean
    Dynamics.AuxiliaryFunction.nonempty_unitCircleEuclidean
    (fun t _ ↦ Dynamics.AuxiliaryFunction.mapsTo_harmonicOscFlow_unitCircleEuclidean t)
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).continuousOn)
    (fun x _ t _ ↦ Dynamics.AuxiliaryFunction.hasDerivAt_harmonicOscFlow x t)
  obtain ⟨hmem2, hge0, hlt⟩ :=
      Dynamics.AuxiliaryFunction.strict_degree_gap_unitCircle_X_zero_sq dS dQ
  refine ⟨hpoly, fun x₀ hx₀ ↦ isAutoTrajectoryOn_of_flow
      (fun t _ ↦ Dynamics.AuxiliaryFunction.mapsTo_harmonicOscFlow_unitCircleEuclidean t)
      (fun x _ t _ ↦ Dynamics.AuxiliaryFunction.hasDerivAt_harmonicOscFlow x t) hx₀,
    hmax, hdual.symm.trans hmax, mem_sosFeasibleBounds_unit_iff_finOne.mp hmem2,
    fun U hU ↦ hge0 U (mem_sosFeasibleBounds_unit_iff_finOne.mpr hU), hmax.symm ▸ hlt⟩

/-- **Non-compactness sharpness witness on `ℝ^1`**: along `x(t) = t • e₀` solving `x'(t) = e₀`
with `V(y) = y 0`, `⟪f y, gradient V y⟫_ℝ = 1` averages to `1 ≠ 0` (matching
`Dynamics.AuxiliaryFunction.longTimeAvgReal_lieDeriv_const_one_eq_one`), showing compact trapping
`B` is essential. -/
theorem noncompact_trapping_witness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
    (∀ t : ℝ, HasDerivAt x (f (x t)) t) ∧ ContDiff ℝ 1 V ∧
      Dynamics.AuxiliaryFunction.longTimeAvgReal (fun y ↦ ⟪f y, gradient V y⟫_ℝ) x = 1 ∧
      Dynamics.AuxiliaryFunction.longTimeAvgReal (fun y ↦ ⟪f y, gradient V y⟫_ℝ) x ≠ 0 := by
  intro f x V
  have hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t := fun t ↦ by
    convert ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) <;>
      simp [f]
  have hV : ContDiff ℝ 1 V := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin 1), ⟪f y, gradient V y⟫_ℝ = 1 := fun y ↦ by
    have hV_eq : V = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := rfl
    rw [← Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient,
      Dynamics.AuxiliaryFunction.lieDeriv_apply, hV_eq,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.fderiv]
    simp [f]
  have havg :
      Dynamics.AuxiliaryFunction.longTimeAvgReal (fun y ↦ ⟪f y, gradient V y⟫_ℝ) x = 1 := by
    simp_rw [hgrad]; exact Dynamics.AuxiliaryFunction.longTimeAvgReal_const 1 x
  exact ⟨hx, hV, havg, havg.symm ▸ one_ne_zero⟩
end ConcreteWitnesses
end Papers.arxiv_2110_12021
