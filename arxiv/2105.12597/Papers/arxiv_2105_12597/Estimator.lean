module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Li, Mohamad Assaad, "Distributed
   Zeroth-Order Stochastic Optimization in Time-varying Networks", arXiv:2105.12597 (v1),
   https://arxiv.org/abs/2105.12597. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import Papers.arxiv_2105_12597.Algorithm
public import TauCeti.Probability.Independence.CondExp

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Distributed Zeroth-Order Stochastic Optimization: Estimator Bias and Ball Smoothing

Conditional expectation identities for `singlePointGradEst`, Taylor bias bounds under coordinatewise
i.i.d. perturbations, the Pasch–Hausdorff convex Lipschitz extension, and unit-ball randomized
smoothing gradient identities for Wenjie Li and Mohamad Assaad (`arXiv:2105.12597v1`), under
standard Lean axioms.

## Main declarations

* `condExp_singlePointGradEst_ae_eq`, `condExp_singlePointGradEst_ae_eq_expectedLocalCost`,
  `integral_inner_sub_condExp_comap_singlePointGradEst_eq_zero`,
  `ae_norm_condExp_singlePointGradEst_le`
* `perturbationS1_of_iid_coords`, `integral_inner_smul_eq_self`, `abs_sub_linear_le_half_smooth`,
  `norm_integral_singlePoint_sub_gradient_le`, `condExp_singlePointGradEst_sub_gradient_norm_le`
* `convexLipschitzExtend`, `smoothedLocalCost_eq_ballSmoothedFun_extend`,
  `smoothedLocalCost_sub_le_inner_gradient_ballSmoothedFun_extend`,
  `sphere_integral_eq_beta_div_dim_gradient_smoothedLocalCost`,
  `sphere_integral_eq_beta_div_dim_gradient_smoothedLocalCost_of_nhds`,
  `condExp_singlePointGradEst_eq_inv_dim_gradient_ballSmoothedFun_extend`,
  `condExp_singlePointGradEst_eq_inv_dim_gradient_smoothedLocalCost`

## Source correspondence & errata

* Section III.A & Appendices A, H (`arxiv_siam.tex`, lines 329–388, 767–821, 1218–1227). In
  lines 335–336 and 380, S2
  requires uniform spherical law and `1 / β` before `\mathbb{E}[\widehat{g}_i(t) \mid \theta]`.
-/

public section
noncomputable section

open Finset Filter MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set
  TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2105_12597

/-! ### 1. Conditional Expectation and Martingale Orthogonality API -/

section ConditionalExpectationAPI

private lemma measurable_singlePointGradEst_comp {M : ℕ} {α Ξ : Type*} [MeasurableSpace α]
    [MeasurableSpace Ξ] {F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    (hF : Measurable (Function.uncurry F_i)) (β : ℝ) {X ν : α → EuclideanSpace ℝ (Fin M)}
    {ξ : α → Ξ} (hX : Measurable X) (hν : Measurable ν) (hξ : Measurable ξ) :
    Measurable (fun a ↦ singlePointGradEst F_i β (X a) (ν a) (ξ a)) := by
  simp_rw [singlePointGradEst_def]
  exact ((hF.comp ((hX.add (hν.const_smul β)).prodMk hξ)).div_const β).smul hν

private lemma ae_norm_singlePointGradEst_le_max {M : ℕ} {α Ξ : Type*} [MeasurableSpace α]
    {μ : Measure α} {F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {C Bν β : ℝ} (hβ : 0 < β)
    {X ν : α → EuclideanSpace ℝ (Fin M)} {ξ : α → Ξ} (hν : ∀ᵐ a ∂μ, ‖ν a‖ ≤ Bν)
    (hF : ∀ᵐ a ∂μ, |F_i (X a + β • ν a) (ξ a)| ≤ C) :
    ∀ᵐ a ∂μ, ‖singlePointGradEst F_i β (X a) (ν a) (ξ a)‖ ≤ (max C 0 / β) * max Bν 0 := by
  filter_upwards [hν, hF] with a hνa hFa
  exact (norm_singlePointGradEst_le hβ (hFa.trans (le_max_left C 0))).trans
    (mul_le_mul_of_nonneg_left (hνa.trans (le_max_left Bν 0)) (div_nonneg (le_max_right C 0) hβ.le))

/-- Almost-everywhere norm bound `‖μ[g_hat | m] ω‖ ≤ (C / β) * Bν` (`arxiv_siam.tex`, line 1220). -/
theorem ae_norm_condExp_singlePointGradEst_le {M : ℕ} {Ω Ξ : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] {μ : Measure Ω} {F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {C Bν β : ℝ}
    (hC : 0 ≤ C) (hβ : 0 < β) {X ν_it : Ω → EuclideanSpace ℝ (Fin M)} {ξ_it : Ω → Ξ}
    (hν_bdd : ∀ᵐ ω ∂μ, ‖ν_it ω‖ ≤ Bν) (hF_bdd : ∀ᵐ ω ∂μ, |F_i (X ω + β • ν_it ω) (ξ_it ω)| ≤ C) :
    ∀ᵐ ω ∂μ,
      ‖μ[fun ω' ↦ singlePointGradEst F_i β (X ω') (ν_it ω') (ξ_it ω') | m] ω‖ ≤ (C / β) * Bν :=
  ae_bdd_norm_condExp_of_ae_bdd_norm (by
    filter_upwards [hν_bdd, hF_bdd] with ω hνω hFω
    exact (norm_singlePointGradEst_le hβ hFω).trans
      (mul_le_mul_of_nonneg_left hνω (div_nonneg hC hβ.le)))

section SubSigma
variable {M : ℕ} {Ω Ξ : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace Ξ] {μ : Measure Ω} {F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
  {X ν_it : Ω → EuclideanSpace ℝ (Fin M)} {ξ_it : Ω → Ξ}

/-- Conditional expectation of `singlePointGradEst` given `m ≤ mΩ` (`arxiv_siam.tex`, 774–776). -/
theorem condExp_singlePointGradEst_ae_eq [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (hF_meas : Measurable (Function.uncurry F_i)) {C Bν β : ℝ} (hβ : 0 < β) (hX : Measurable[m] X)
    (hν : Measurable ν_it) (hξ : Measurable ξ_it)
    (hind_m : Indep (MeasurableSpace.comap (fun ω ↦ (ν_it ω, ξ_it ω)) inferInstance) m μ)
    (hind_νξ : IndepFun ν_it ξ_it μ) (hν_bdd : ∀ᵐ ω ∂μ, ‖ν_it ω‖ ≤ Bν)
    (hF_bdd : ∀ᵐ ω ∂μ, |F_i (X ω + β • ν_it ω) (ξ_it ω)| ≤ C) :
    μ[fun ω ↦ singlePointGradEst F_i β (X ω) (ν_it ω) (ξ_it ω) | m] =ᵐ[μ]
      fun ω ↦ β⁻¹ • ∫ v, (∫ z, F_i (X ω + β • v) z ∂(μ.map ξ_it)) • v ∂(μ.map ν_it) := by
  let E := EuclideanSpace ℝ (Fin M)
  have hX' : Measurable X := hX.mono hm le_rfl
  let g : E × (E × Ξ) → E := fun p ↦ singlePointGradEst F_i β p.1 p.2.1 p.2.2
  have hg_meas : Measurable g := measurable_singlePointGradEst_comp hF_meas β measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm hX (hν.prodMk hξ)
    hind_m hg_meas.stronglyMeasurable (Integrable.of_bound
      (hg_meas.comp (hX'.prodMk (hν.prodMk hξ))).aestronglyMeasurable
      ((max C 0 / β) * max Bν 0) (ae_norm_singlePointGradEst_le_max hβ hν_bdd hF_bdd))
  have hprod : μ.map (fun ω ↦ (ν_it ω, ξ_it ω)) = (μ.map ν_it).prod (μ.map ξ_it) :=
    (indepFun_iff_map_prod_eq_prod_map_map hν.aemeasurable hξ.aemeasurable).mp hind_νξ
  have hν_map : ∀ᵐ v ∂(μ.map ν_it), ‖v‖ ≤ Bν := (ae_map_iff hν.aemeasurable
    (isClosed_le continuous_norm continuous_const).measurableSet).mpr hν_bdd
  have hmap : μ.map (fun ω ↦ (X ω, (ν_it ω, ξ_it ω))) =
      (μ.map X).prod ((μ.map ν_it).prod (μ.map ξ_it)) := by
    simpa [Measure.restrict_univ, hprod] using
      TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep hm hX (hν.prodMk hξ) hind_m
        MeasurableSet.univ
  have hF_set : MeasurableSet {q : E × (E × Ξ) | |F_i (q.1 + β • q.2.1) q.2.2| ≤ C} :=
    measurableSet_le (hF_meas.comp ((measurable_fst.add
      ((measurable_fst.comp measurable_snd).const_smul β)).prodMk
      (measurable_snd.comp measurable_snd))).norm measurable_const
  have hF_ae : ∀ᵐ x ∂(μ.map X), ∀ᵐ p ∂((μ.map ν_it).prod (μ.map ξ_it)),
      |F_i (x + β • p.1) p.2| ≤ C := by
    rwa [← Measure.ae_prod_iff_ae_ae (p := fun q : E × (E × Ξ) ↦
        |F_i (q.1 + β • q.2.1) q.2.2| ≤ C) hF_set,
      ← hmap, ae_map_iff (hX'.prodMk (hν.prodMk hξ)).aemeasurable hF_set]
  filter_upwards [hce, ae_of_ae_map hX'.aemeasurable hF_ae] with ω hω hFω
  have hint_prod : Integrable (fun p : E × Ξ ↦ singlePointGradEst F_i β (X ω) p.1 p.2)
      ((μ.map ν_it).prod (μ.map ξ_it)) :=
    Integrable.of_bound (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((max C 0 / β) * max Bν 0)
      (ae_norm_singlePointGradEst_le_max hβ (Measure.quasiMeasurePreserving_fst.ae hν_map) hFω)
  rw [hω, hprod, integral_prod _ hint_prod]
  have hint_z : ∀ᵐ v ∂(μ.map ν_it), Integrable (fun z ↦ F_i (X ω + β • v) z) (μ.map ξ_it) :=
    (Measure.ae_ae_of_ae_prod hFω).mono fun v hv ↦ Integrable.of_bound
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (max C 0)
      (hv.mono fun _ hz ↦ hz.trans (le_max_left C 0))
  calc ∫ v, (∫ z, singlePointGradEst F_i β (X ω) v z ∂(μ.map ξ_it)) ∂(μ.map ν_it)
      = ∫ v, β⁻¹ • ((∫ z, F_i (X ω + β • v) z ∂(μ.map ξ_it)) • v) ∂(μ.map ν_it) :=
          integral_congr_ae (hint_z.mono fun v _ ↦ by
            dsimp only
            have heq : (fun z ↦ singlePointGradEst F_i β (X ω) v z) =
                fun z ↦ F_i (X ω + β • v) z • (β⁻¹ • v) := by
              ext1 z; rw [singlePointGradEst_def, div_eq_inv_mul, mul_smul, smul_comm]
            rw [heq, integral_smul_const (fun z ↦ F_i (X ω + β • v) z) (β⁻¹ • v),
              smul_comm _ β⁻¹ v])
    _ = β⁻¹ • ∫ v, (∫ z, F_i (X ω + β • v) z ∂(μ.map ξ_it)) • v ∂(μ.map ν_it) :=
          integral_smul β⁻¹ _

/-- Specialization of `condExp_singlePointGradEst_ae_eq` when `μ.map ξ_it = μξ i` (line 776). -/
theorem condExp_singlePointGradEst_ae_eq_expectedLocalCost {N : ℕ} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {μξ : Fin N → Measure Ξ}
    {i : Fin N} (hF_meas : Measurable (Function.uncurry (F i))) {C Bν β : ℝ} (hβ : 0 < β)
    (hX : Measurable[m] X) (hν : Measurable ν_it) (hξ : Measurable ξ_it)
    (hξ_law : μ.map ξ_it = μξ i)
    (hind_m : Indep (MeasurableSpace.comap (fun ω ↦ (ν_it ω, ξ_it ω)) inferInstance) m μ)
    (hind_νξ : IndepFun ν_it ξ_it μ) (hν_bdd : ∀ᵐ ω ∂μ, ‖ν_it ω‖ ≤ Bν)
    (hF_bdd : ∀ᵐ ω ∂μ, |F i (X ω + β • ν_it ω) (ξ_it ω)| ≤ C) :
    μ[fun ω ↦ singlePointGradEst (F i) β (X ω) (ν_it ω) (ξ_it ω) | m] =ᵐ[μ]
      fun ω ↦ β⁻¹ • ∫ v, expectedLocalCost F μξ i (X ω + β • v) • v ∂(μ.map ν_it) := by
  filter_upwards [condExp_singlePointGradEst_ae_eq hm hF_meas hβ hX hν hξ hind_m hind_νξ hν_bdd
    hF_bdd] with ω hω; simpa [hξ_law] using hω

/-- Conditioning `singlePointGradEst` on `X` coincides a.e. with conditioning on `m`, and its
residual is orthogonal to bounded `m`-measurable `Y` (`arxiv_siam.tex`, 1013–1015, 1212–1216). -/
theorem integral_inner_sub_condExp_comap_singlePointGradEst_eq_zero [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (hF_meas : Measurable (Function.uncurry F_i)) {C Bν β : ℝ} (hβ : 0 < β)
    (hX : Measurable[m] X) (hν : Measurable ν_it) (hξ : Measurable ξ_it)
    (hind_m : Indep (MeasurableSpace.comap (fun ω ↦ (ν_it ω, ξ_it ω)) inferInstance) m μ)
    (hind_νξ : IndepFun ν_it ξ_it μ) (hν_bdd : ∀ᵐ ω ∂μ, ‖ν_it ω‖ ≤ Bν)
    (hF_bdd : ∀ᵐ ω ∂μ, |F_i (X ω + β • ν_it ω) (ξ_it ω)| ≤ C)
    {Y : Ω → EuclideanSpace ℝ (Fin M)} (hY_meas : StronglyMeasurable[m] Y) {BY : ℝ}
    (hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ BY) :
    (μ[fun ω ↦ singlePointGradEst F_i β (X ω) (ν_it ω) (ξ_it ω) | m] =ᵐ[μ]
      μ[fun ω ↦ singlePointGradEst F_i β (X ω) (ν_it ω) (ξ_it ω) |
        MeasurableSpace.comap X inferInstance]) ∧
      (∫ ω, ⟪Y ω, singlePointGradEst F_i β (X ω) (ν_it ω) (ξ_it ω) -
        μ[fun ω' ↦ singlePointGradEst F_i β (X ω') (ν_it ω') (ξ_it ω') | m] ω⟫ ∂μ = 0) ∧
      (∫ ω, ⟪Y ω, singlePointGradEst F_i β (X ω) (ν_it ω) (ξ_it ω) -
        μ[fun ω' ↦ singlePointGradEst F_i β (X ω') (ν_it ω') (ξ_it ω') |
          MeasurableSpace.comap X inferInstance] ω⟫ ∂μ = 0) := by
  let g_hat := fun ω ↦ singlePointGradEst F_i β (X ω) (ν_it ω) (ξ_it ω)
  have hmX : MeasurableSpace.comap X inferInstance ≤ m := hX.comap_le
  have hce_eq : μ[g_hat | m] =ᵐ[μ] μ[g_hat | MeasurableSpace.comap X inferInstance] :=
    (condExp_singlePointGradEst_ae_eq hm hF_meas hβ hX hν hξ hind_m hind_νξ hν_bdd hF_bdd).trans
      (condExp_singlePointGradEst_ae_eq (hmX.trans hm) hF_meas hβ (Measurable.of_comap_le le_rfl)
        hν hξ (indep_of_indep_of_le_right hind_m hmX) hind_νξ hν_bdd hF_bdd).symm
  have hg_meas := measurable_singlePointGradEst_comp hF_meas β (hX.mono hm le_rfl) hν hξ
  let B := (max C 0 / β) * max Bν 0
  have hg_bdd : ∀ᵐ ω ∂μ, ‖g_hat ω‖ ≤ B := ae_norm_singlePointGradEst_le_max hβ hν_bdd hF_bdd
  have h_int (f : Ω → EuclideanSpace ℝ (Fin M)) (hf : StronglyMeasurable f)
      (hfb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ B) : Integrable (fun ω ↦ ⟪Y ω, f ω⟫) μ :=
    Integrable.of_bound ((hY_meas.mono hm).inner hf).aestronglyMeasurable (max BY 0 * B) (by
      filter_upwards [hY_bdd, hfb] with ω hYω hfω; rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hYω.trans (le_max_left BY 0)) hfω (norm_nonneg _) (le_max_right BY 0)))
  have hint_Yg := h_int g_hat hg_meas.stronglyMeasurable hg_bdd
  have hint_Yce := h_int (μ[g_hat | m]) (stronglyMeasurable_condExp.mono hm)
    (ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) hg_bdd)
  have hpull := condExp_bilin_of_stronglyMeasurable_left
    ((innerSL ℝ : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) (m := m)
    hY_meas hint_Yg (Integrable.of_bound hg_meas.aestronglyMeasurable B hg_bdd)
  have hint_eq : ∫ ω, ⟪Y ω, g_hat ω⟫ ∂μ = ∫ ω, ⟪Y ω, μ[g_hat | m] ω⟫ ∂μ :=
    (integral_condExp hm).symm.trans (integral_congr_ae (hpull.mono fun _ hω ↦ hω))
  have hzero_m : ∫ ω, ⟪Y ω, g_hat ω - μ[g_hat | m] ω⟫ ∂μ = 0 := by
    rw [show (fun ω ↦ ⟪Y ω, g_hat ω - μ[g_hat | m] ω⟫) =
        fun ω ↦ ⟪Y ω, g_hat ω⟫ - ⟪Y ω, μ[g_hat | m] ω⟫ from funext fun _ ↦ inner_sub_right _ _ _,
      integral_sub hint_Yg hint_Yce, hint_eq, sub_self]
  exact ⟨hce_eq, hzero_m, by
    rw [integral_congr_ae (hce_eq.symm.mono fun ω hω ↦ by rw [hω])]; exact hzero_m⟩

end SubSigma
end ConditionalExpectationAPI

/-! ### 2. Coordinate Perturbation Moments (S1) and Estimation Bias Bound -/

section BiasBound
variable {M : ℕ}

/-- Under mutually independent coordinates with zero mean and unit second moment (setting S1,
`arxiv_siam.tex`, lines 329–332), `∫ v, v ∂μν = 0`,
`∫ v, v m * v p ∂μν = if m = p then 1 else 0`, and `∫ v, ‖v‖ ^ 2 ∂μν = M`. -/
theorem perturbationS1_of_iid_coords {μν : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure μν]
    (hind : iIndepFun (fun (m : Fin M) (v : EuclideanSpace ℝ (Fin M)) ↦ v m) μν)
    (hmean : ∀ m : Fin M, ∫ v, v m ∂μν = 0) (hvar : ∀ m : Fin M, ∫ v, (v m) ^ 2 ∂μν = 1)
    (hint2 : ∀ m : Fin M, Integrable (fun v : EuclideanSpace ℝ (Fin M) ↦ (v m) ^ 2) μν) :
    (∫ v, v ∂μν = 0) ∧ (∀ m p : Fin M, ∫ v, v m * v p ∂μν = if m = p then 1 else 0) ∧
      (∫ v, ‖v‖ ^ 2 ∂μν = M) := by
  have hint1 : ∀ m : Fin M, Integrable (fun v : EuclideanSpace ℝ (Fin M) ↦ v m) μν := fun m ↦
    memLp_one_iff_integrable.mp (((memLp_two_iff_integrable_sq
      (EuclideanSpace.proj m).continuous.aestronglyMeasurable).mpr (hint2 m)).mono_exponent
      (by norm_num))
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) μν := by
    rw [show (id : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) =
        fun v ↦ ∑ m : Fin M, v m • EuclideanSpace.single m (1 : ℝ) from funext fun v ↦ by
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin M) ℝ).sum_repr v).symm]
    exact integrable_finsetSum univ fun m _ ↦ (hint1 m).smul_const _
  refine ⟨ext_inner_left ℝ fun w ↦ ?_, fun m p ↦ ?_, ?_⟩
  · rw [inner_zero_right, show ⟪w, ∫ v, v ∂μν⟫ = ∫ v, ⟪w, v⟫ ∂μν by
        simpa [Function.comp_def, innerSL_apply_apply] using
          (((innerSL ℝ w).restrictScalars ℝ).integral_comp_comm hint_id).symm,
      show (fun v : EuclideanSpace ℝ (Fin M) ↦ ⟪w, v⟫) = fun v ↦ ∑ m : Fin M, w m * v m from
        funext fun v ↦ by simp [PiLp.inner_apply, mul_comm],
      integral_finsetSum univ fun m _ ↦ (hint1 m).const_mul (w m)]
    simp_rw [integral_const_mul, hmean, mul_zero, sum_const_zero]
  · split_ifs with hmp
    · subst hmp; simpa [sq] using hvar m
    · rw [(hind.indepFun hmp).integral_fun_mul_eq_mul_integral
        (EuclideanSpace.proj m).continuous.aestronglyMeasurable
        (EuclideanSpace.proj p).continuous.aestronglyMeasurable, hmean m, hmean p, mul_zero]
  · rw [show (fun v : EuclideanSpace ℝ (Fin M) ↦ ‖v‖ ^ 2) = fun v ↦ ∑ m : Fin M, (v m) ^ 2 from
      funext EuclideanSpace.real_norm_sq_eq, integral_finsetSum univ fun m _ ↦ hint2 m]; simp [hvar]

private lemma integrable_inner_smul_of_memLp {μν : Measure (EuclideanSpace ℝ (Fin M))}
    (hmem2 : MemLp (id : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) 2 μν)
    (g : EuclideanSpace ℝ (Fin M)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin M) ↦ ⟪g, v⟫ • v) μν :=
  Integrable.mono' (hmem2.norm.integrable_sq.const_mul ‖g‖)
    (((innerSL ℝ g).continuous.comp_aestronglyMeasurable hmem2.aestronglyMeasurable).smul
      hmem2.aestronglyMeasurable) (Eventually.of_forall fun v ↦ by
      dsimp only [id]; rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g v) (norm_nonneg v)).trans_eq
        (by ring))

/-- Identity second-moment projection `∫ v, ⟪g, v⟫ • v ∂μν = g` and `∫ v, ‖v‖ ^ 2 ∂μν = M`
(`arxiv_siam.tex`, lines 778–779, 820). -/
theorem integral_inner_smul_eq_self {μν : Measure (EuclideanSpace ℝ (Fin M))}
    (hmem2 : MemLp (id : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) 2 μν)
    (hcov : ∀ m p : Fin M, ∫ v, v m * v p ∂μν = if m = p then 1 else 0)
    (g : EuclideanSpace ℝ (Fin M)) :
    (∫ v, ⟪g, v⟫ • v ∂μν = g) ∧ (∫ v, ‖v‖ ^ 2 ∂μν = M) := by
  have hmul_int : ∀ m p : Fin M, Integrable (fun v : EuclideanSpace ℝ (Fin M) ↦ v m * v p) μν :=
    fun m p ↦ (MemLp.mono' hmem2.norm
      (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ PiLp.norm_apply_le v m)).integrable_mul
      (MemLp.mono' hmem2.norm (EuclideanSpace.proj (𝕜 := ℝ) p).continuous.aestronglyMeasurable
        (Eventually.of_forall fun v ↦ PiLp.norm_apply_le v p))
  refine ⟨PiLp.ext fun p ↦ ?_, ?_⟩
  · change (EuclideanSpace.proj p) (∫ v, ⟪g, v⟫ • v ∂μν) = g p
    have hp : (fun v : EuclideanSpace ℝ (Fin M) ↦ (EuclideanSpace.proj p) (⟪g, v⟫ • v)) =
        fun v ↦ ∑ m : Fin M, g m * (v m * v p) := funext fun v ↦ by
      change (⟪g, v⟫ • v) p = ∑ m : Fin M, g m * (v m * v p)
      simp only [PiLp.smul_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
        sum_mul]; exact sum_congr rfl fun m _ ↦ by ring
    rw [← (EuclideanSpace.proj p).integral_comp_comm (integrable_inner_smul_of_memLp hmem2 g)]
    change ∫ v, (EuclideanSpace.proj p) (⟪g, v⟫ • v) ∂μν = g p
    rw [hp, integral_finsetSum univ fun m _ ↦ (hmul_int m p).const_mul (g m)]
    simp_rw [integral_const_mul, hcov]; simp
  · rw [show (fun v : EuclideanSpace ℝ (Fin M) ↦ ‖v‖ ^ 2) = fun v ↦ ∑ m : Fin M, v m * v m from
      funext fun v ↦ by simpa [sq] using EuclideanSpace.real_norm_sq_eq v,
      integral_finsetSum univ fun m _ ↦ hmul_int m m]; simp [hcov]

/-- Quadratic Taylor remainder bound `|f y - f x - ⟪gradient f x, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2`
on a convex set `K` (`arxiv_siam.tex`, lines 802–809). -/
theorem abs_sub_linear_le_half_smooth {K : Set (EuclideanSpace ℝ (Fin M))} (hK : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin M) → ℝ} {L : ℝ} (hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z)
    (hsmooth : ∀ x ∈ K, ∀ y ∈ K, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {x y : EuclideanSpace ℝ (Fin M)} (hx : x ∈ K) (hy : y ∈ K) :
    |f y - f x - ⟪gradient f x, y - x⟫| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  rcases eq_or_ne y x with rfl | hyx
  · simp
  have hxy_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hL_nn : 0 ≤ L :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hsmooth y hy x hx)) hxy_pos
  let γ : ℝ → EuclideanSpace ℝ (Fin M) := fun s ↦ x + s • (y - x)
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K := fun s hs ↦ by
    rw [show γ s = (1 - s) • x + s • y by dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact hK hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  let φ : ℝ → ℝ := fun s ↦ f (γ s) - s * ⟪gradient f x, y - x⟫
  let φ' : ℝ → ℝ := fun s ↦ ⟪gradient f (γ s) - gradient f x, y - x⟫
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := by
    rw [Set.uIcc_of_le zero_le_one]; intro s hs
    have hfd := ((hdiff (γ s) (hγ_mem s hs)).hasGradientAt.hasFDerivAt).comp_hasDerivAt s
      (by simpa [γ] using ((hasDerivAt_id s).smul_const (y - x)).const_add x)
    rw [Function.comp_def, InnerProductSpace.toDual_apply_apply] at hfd
    have hld := (hasDerivAt_id s).mul_const ⟪gradient f x, y - x⟫; rw [one_mul] at hld
    have hsub := hfd.sub hld; rwa [← inner_sub_left] at hsub
  let K_lip : ℝ≥0 := ⟨L * ‖y - x‖, mul_nonneg hL_nn hxy_pos.le⟩
  have hgrad_lip : LipschitzOnWith K_lip (fun s ↦ gradient f (γ s)) (Icc (0 : ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ by
      rw [dist_eq_norm, Real.dist_eq, show (K_lip : ℝ) = L * ‖y - x‖ from rfl]
      refine (hsmooth (γ t) (hγ_mem t ht) (γ s) (hγ_mem s hs)).trans_eq ?_
      rw [show γ t - γ s = (t - s) • (y - x) by dsimp only [γ]; rw [sub_smul]; abel,
        norm_smul, Real.norm_eq_abs]; ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hgrad_lip.continuousOn.sub continuousOn_const).inner
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  rw [show f y - f x - ⟪gradient f x, y - x⟫ = φ 1 - φ 0 by simp [φ, γ]; ring,
    ← hint_eq, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ Ioc (0 : ℝ) 1, ‖φ' s‖ ≤ (L * ‖y - x‖ ^ 2) * s := fun s hs ↦ by
    rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      (hsmooth (γ s) (hγ_mem s (Ioc_subset_Icc_self hs)) x hx) hxy_pos.le).trans_eq ?_)
    rw [show γ s - x = s • (y - x) by simp [γ], norm_smul, Real.norm_of_nonneg hs.1.le]; ring
  have hlin_int : IntervalIntegrable (fun s : ℝ ↦ (L * ‖y - x‖ ^ 2) * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hbound) hlin_int).trans_eq ?_
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (L * ‖y - x‖ ^ 2 / 2) * t ^ 2) ((L * ‖y - x‖ ^ 2) * s) s :=
    fun s _ ↦ by convert ((hasDerivAt_pow 2 s).const_mul (L * ‖y - x‖ ^ 2 / 2)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlin_int]; ring

/-- Deterministic bias bound for the single-point zeroth-order gradient estimator under S1
(`arxiv_siam.tex`, lines 350–362, 773–820). -/
theorem norm_integral_singlePoint_sub_gradient_le {μν : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure μν] (hmean : ∫ v, v ∂μν = 0)
    (hcov : ∀ m p : Fin M, ∫ v, v m * v p ∂μν = if m = p then 1 else 0)
    {V L_i β : ℝ} (hL : 0 ≤ L_i) (hβ : 0 < β)
    (hbdd : ∀ᵐ v ∂μν, ‖v‖ ≤ Real.sqrt M * V)
    {K : Set (EuclideanSpace ℝ (Fin M))} (hK : Convex ℝ K) {f_i : EuclideanSpace ℝ (Fin M) → ℝ}
    (hdiff : ∀ z ∈ K, DifferentiableAt ℝ f_i z)
    (hsmooth : ∀ x ∈ K, ∀ y ∈ K, ‖gradient f_i x - gradient f_i y‖ ≤ L_i * ‖x - y‖)
    {θ : EuclideanSpace ℝ (Fin M)} (hθ : θ ∈ K) (hmem : ∀ᵐ v ∂μν, θ + β • v ∈ K) :
    ‖β⁻¹ • ∫ v, f_i (θ + β • v) • v ∂μν - gradient f_i θ‖ ≤
      (1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * L_i * β := by
  have hmem2 : MemLp (id : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) 2 μν :=
    MemLp.of_bound measurable_id.aestronglyMeasurable (Real.sqrt M * V) hbdd
  obtain ⟨hgrad_eq, hnorm_sq⟩ := integral_inner_smul_eq_self hmem2 hcov (gradient f_i θ)
  let shift : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) := fun v ↦ θ + β • v
  have hshift_cont : Continuous shift := continuous_const.add (continuous_id.const_smul β)
  have hf_aesm : AEStronglyMeasurable (fun v ↦ f_i (θ + β • v)) μν := by
    have hS : ContinuousOn f_i {z | DifferentiableAt ℝ f_i z} :=
      fun _ hz ↦ hz.continuousAt.continuousWithinAt
    have hrest : AEStronglyMeasurable (fun v ↦ f_i (shift v))
        (μν.restrict (shift ⁻¹' {z | DifferentiableAt ℝ f_i z})) :=
      (hS.comp hshift_cont.continuousOn (fun _ hv ↦ hv)).aestronglyMeasurable
        (hshift_cont.measurable (measurableSet_of_differentiableAt ℝ f_i))
    rwa [Measure.restrict_eq_self_of_ae_mem (hmem.mono fun v hv ↦ hdiff (θ + β • v) hv)] at hrest
  let r : EuclideanSpace ℝ (Fin M) → ℝ := fun v ↦ f_i (θ + β • v) - f_i θ - ⟪gradient f_i θ, β • v⟫
  have hr_bdd : ∀ᵐ v ∂μν, |r v| ≤ (L_i / 2) * β ^ 2 * (M : ℝ) * V ^ 2 := by
    filter_upwards [hmem, hbdd] with v hvK hvB
    have h1 := abs_sub_linear_le_half_smooth hK hdiff hsmooth hθ hvK
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow] at h1
    have hv_sq : ‖v‖ ^ 2 ≤ (M : ℝ) * V ^ 2 := (pow_le_pow_left₀ (norm_nonneg v) hvB 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)])
    exact h1.trans ((by gcongr : (L_i / 2) * (β ^ 2 * ‖v‖ ^ 2) ≤
      (L_i / 2) * (β ^ 2 * ((M : ℝ) * V ^ 2))).trans_eq (by ring))
  let X : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) := fun v ↦ (β⁻¹ * r v) • v
  have hX_aesm : AEStronglyMeasurable X μν := (((hf_aesm.sub aestronglyMeasurable_const).sub
    (continuous_const.inner (continuous_id.const_smul β)).aestronglyMeasurable).const_mul β⁻¹).smul
    continuous_id.aestronglyMeasurable
  let c : ℝ := (1 / 2) * (M : ℝ) * V ^ 2 * L_i * β
  have hX_norm_le : ∀ᵐ v ∂μν, ‖X v‖ ≤ c * ‖v‖ := hr_bdd.mono fun v hrB ↦ by
    have hrB' : |r v| ≤ (L_i / 2) * β ^ 2 * (M : ℝ) * V ^ 2 := hrB
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hβ)]
    exact (by gcongr : β⁻¹ * |r v| * ‖v‖ ≤
      β⁻¹ * ((L_i / 2) * β ^ 2 * (M : ℝ) * V ^ 2) * ‖v‖).trans_eq
      (by dsimp only [c]; field_simp [hβ.ne'])
  have hX_lp2 : MemLp X 2 μν := MemLp.of_bound hX_aesm (c * (Real.sqrt M * V)) (by
    filter_upwards [hX_norm_le, hbdd] with v hXv hvB
    exact hXv.trans (mul_le_mul_of_nonneg_left hvB (by positivity)))
  have h1 : Integrable X μν := hX_lp2.integrable one_le_two
  have h2 : Integrable (fun v ↦ β⁻¹ • (f_i θ • v)) μν :=
    ((hmem2.integrable one_le_two).smul (f_i θ)).smul β⁻¹
  have h12 : Integrable (fun v ↦ X v + β⁻¹ • (f_i θ • v)) μν := h1.add h2
  have hfv_eq : (fun v ↦ β⁻¹ • (f_i (θ + β • v) • v)) =
      fun v ↦ (X v + β⁻¹ • (f_i θ • v)) + ⟪gradient f_i θ, v⟫ • v := by
    ext1 v; dsimp only [X, r]; rw [real_inner_smul_right, mul_sub, mul_sub,
      show β⁻¹ * (β * ⟪gradient f_i θ, v⟫) = ⟪gradient f_i θ, v⟫ by field_simp [hβ.ne'],
      sub_smul, sub_smul, mul_smul, mul_smul]; abel
  rw [show β⁻¹ • ∫ v, f_i (θ + β • v) • v ∂μν - gradient f_i θ = ∫ v, X v ∂μν by
    rw [← integral_smul, hfv_eq,
      integral_add h12 (integrable_inner_smul_of_memLp hmem2 (gradient f_i θ)),
      integral_add h1 h2, integral_smul, integral_smul, hmean, smul_zero, smul_zero, add_zero,
      hgrad_eq, add_sub_cancel_right]]
  have hmean_sq : ‖∫ v, X v ∂μν‖ ^ 2 ≤ ∫ v, ‖X v‖ ^ 2 ∂μν := by
    linarith [integral_norm_sub_mean_sq_eq hX_lp2,
      integral_nonneg (μ := μν) fun v ↦ sq_nonneg ‖X v - ∫ w, X w ∂μν‖]
  have hnorm_int : Integrable (fun v : EuclideanSpace ℝ (Fin M) ↦ ‖v‖ ^ 2) μν :=
    hmem2.norm.integrable_sq
  have hsq_mono : ∫ v, ‖X v‖ ^ 2 ∂μν ≤ c ^ 2 * (M : ℝ) := by
    have hmo := integral_mono_ae hX_lp2.norm.integrable_sq (hnorm_int.const_mul (c ^ 2))
      (hX_norm_le.mono fun v hXv ↦
        (pow_le_pow_left₀ (norm_nonneg _) hXv 2).trans_eq (mul_pow c ‖v‖ 2))
    rwa [integral_const_mul, hnorm_sq] at hmo
  let rhs : ℝ := (1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * L_i * β
  have hrhs_sq : c ^ 2 * (M : ℝ) = rhs ^ 2 := by
    have hm3 : ((M : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (M : ℝ) ^ 2 * (M : ℝ) := by
      rw [← Real.rpow_natCast ((M : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg M)]
      norm_num; ring
    dsimp only [c, rhs]; linear_combination ((1 / 4) * V ^ 4 * L_i ^ 2 * β ^ 2) * hm3.symm
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt (hmean_sq.trans (hsq_mono.trans_eq hrhs_sq))).trans_eq
      (Real.sqrt_sq (by positivity)))

/-- Conditional-expectation form of the single-point gradient estimator bias bound under S1
(`arxiv_siam.tex`, lines 355–360). -/
theorem condExp_singlePointGradEst_sub_gradient_norm_le {Ω Ξ : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    (hF_meas : Measurable (Function.uncurry F_i)) {C V L_i β : ℝ} (hL : 0 ≤ L_i)
    (hβ : 0 < β) {X ν_it : Ω → EuclideanSpace ℝ (Fin M)} {ξ_it : Ω → Ξ} (hX : Measurable[m] X)
    (hν : Measurable ν_it) (hξ : Measurable ξ_it)
    (hind_m : Indep (MeasurableSpace.comap (fun ω ↦ (ν_it ω, ξ_it ω)) inferInstance) m μ)
    (hind_νξ : IndepFun ν_it ξ_it μ) (hmean : ∫ v, v ∂(μ.map ν_it) = 0)
    (hcov : ∀ m' p : Fin M, ∫ v, v m' * v p ∂(μ.map ν_it) = if m' = p then 1 else 0)
    (hν_bdd : ∀ᵐ ω ∂μ, ‖ν_it ω‖ ≤ Real.sqrt M * V)
    (hF_bdd : ∀ᵐ ω ∂μ, |F_i (X ω + β • ν_it ω) (ξ_it ω)| ≤ C)
    {K : Set (EuclideanSpace ℝ (Fin M))} (hK : Convex ℝ K) {f_i : EuclideanSpace ℝ (Fin M) → ℝ}
    (hf_eq : ∀ θ ∈ K, ∫ z, F_i θ z ∂(μ.map ξ_it) = f_i θ)
    (hdiff : ∀ z ∈ K, DifferentiableAt ℝ f_i z)
    (hsmooth : ∀ x ∈ K, ∀ y ∈ K, ‖gradient f_i x - gradient f_i y‖ ≤ L_i * ‖x - y‖)
    (hX_mem : ∀ᵐ ω ∂μ, X ω ∈ K ∧ ∀ᵐ v ∂(μ.map ν_it), X ω + β • v ∈ K) :
    ∀ᵐ ω ∂μ,
      gradient f_i (X ω) =
        μ[fun ω' ↦ singlePointGradEst F_i β (X ω') (ν_it ω') (ξ_it ω') |
            MeasurableSpace.comap X inferInstance] ω -
          (μ[fun ω' ↦ singlePointGradEst F_i β (X ω') (ν_it ω') (ξ_it ω') |
              MeasurableSpace.comap X inferInstance] ω - gradient f_i (X ω)) ∧
      ‖μ[fun ω' ↦ singlePointGradEst F_i β (X ω') (ν_it ω') (ξ_it ω') |
          MeasurableSpace.comap X inferInstance] ω - gradient f_i (X ω)‖ ≤
        (1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * L_i * β ∧
      ‖μ[fun ω' ↦ singlePointGradEst F_i β (X ω') (ν_it ω') (ξ_it ω') | m] ω -
          gradient f_i (X ω)‖ ≤
        (1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * L_i * β := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ m := hX.comap_le
  have hce_m := condExp_singlePointGradEst_ae_eq hm hF_meas hβ hX hν hξ hind_m hind_νξ hν_bdd hF_bdd
  have hce_mX := condExp_singlePointGradEst_ae_eq (hmX.trans hm) hF_meas hβ
    (Measurable.of_comap_le le_rfl) hν hξ (indep_of_indep_of_le_right hind_m hmX) hind_νξ hν_bdd
    hF_bdd
  have : IsProbabilityMeasure (μ.map ν_it) :=
    (Measure.isProbabilityMeasure_map_iff hν.aemeasurable).mpr inferInstance
  have hν_map_bdd : ∀ᵐ v ∂(μ.map ν_it), ‖v‖ ≤ Real.sqrt M * V := (ae_map_iff hν.aemeasurable
    (isClosed_le continuous_norm continuous_const).measurableSet).mpr hν_bdd
  filter_upwards [hce_m, hce_mX, hX_mem] with ω hω_m hω_mX ⟨hXω, hpertω⟩
  have hint_eq : ∫ v, (∫ z, F_i (X ω + β • v) z ∂(μ.map ξ_it)) • v ∂(μ.map ν_it) =
      ∫ v, f_i (X ω + β • v) • v ∂(μ.map ν_it) :=
    integral_congr_ae (hpertω.mono fun v hv ↦ by dsimp only; rw [hf_eq _ hv])
  have hbound := norm_integral_singlePoint_sub_gradient_le hmean hcov hL hβ hν_map_bdd hK hdiff
    hsmooth hXω hpertω
  exact ⟨(sub_sub_cancel _ _).symm, by rwa [hω_mX, hint_eq], by rwa [hω_m, hint_eq]⟩

end BiasBound

/-! ### 3. Pasch–Hausdorff Extension and Randomized Ball-Smoothing Identity -/

section PaschHausdorff

/-- Pasch–Hausdorff infimal-convolution convex Lipschitz extension
`x ↦ sInf ((fun y ↦ f y + ℓ * ‖x - y‖) '' K)` from `K` to `EuclideanSpace ℝ (Fin M)`. -/
def convexLipschitzExtend {M : ℕ} (K : Set (EuclideanSpace ℝ (Fin M))) (ℓ : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin M) → ℝ) (x : EuclideanSpace ℝ (Fin M)) : ℝ :=
  sInf ((fun y ↦ f y + (ℓ : ℝ) * ‖x - y‖) '' K)

/-- Definitional unfolding of `convexLipschitzExtend`. -/
theorem convexLipschitzExtend_def {M : ℕ} (K : Set (EuclideanSpace ℝ (Fin M))) (ℓ : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin M) → ℝ) (x : EuclideanSpace ℝ (Fin M)) :
    convexLipschitzExtend K ℓ f x = sInf ((fun y ↦ f y + (ℓ : ℝ) * ‖x - y‖) '' K) := by rfl

variable {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} {ℓ : ℝ≥0} {f : EuclideanSpace ℝ (Fin M) → ℝ}

private lemma bddBelow_convexLipschitzExtend (hKne : K.Nonempty) (hf_lip : LipschitzOnWith ℓ f K)
    (x : EuclideanSpace ℝ (Fin M)) : BddBelow ((fun y ↦ f y + (ℓ : ℝ) * ‖x - y‖) '' K) := by
  obtain ⟨y₀, hy₀⟩ := hKne; refine ⟨f y₀ - (ℓ : ℝ) * ‖x - y₀‖, ?_⟩; rintro _ ⟨y, hy, rfl⟩
  have hd := hf_lip.dist_le_mul y₀ hy₀ y hy; rw [Real.dist_eq, dist_eq_norm] at hd
  have htri : ‖y₀ - y‖ ≤ ‖x - y‖ + ‖x - y₀‖ := by
    rw [show y₀ - y = (x - y) - (x - y₀) by abel]; exact norm_sub_le _ _
  linarith [(le_abs_self (f y₀ - f y)).trans hd,
    mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg ℓ)]

/-- `convexLipschitzExtend K ℓ f` agrees with `f` at every point `x ∈ K`. -/
theorem convexLipschitzExtend_eq_of_mem (hf_lip : LipschitzOnWith ℓ f K)
    {x : EuclideanSpace ℝ (Fin M)} (hx : x ∈ K) : convexLipschitzExtend K ℓ f x = f x := by
  rw [convexLipschitzExtend_def]
  refine le_antisymm (csInf_le (bddBelow_convexLipschitzExtend ⟨x, hx⟩ hf_lip x) ⟨x, hx, by simp⟩)
    (le_csInf ⟨f x, x, hx, by simp⟩ fun _ ⟨y, hy, hyeq⟩ ↦ ?_)
  subst hyeq; have hd := hf_lip.dist_le_mul x hx y hy
  rw [Real.dist_eq, dist_eq_norm] at hd; linarith [(le_abs_self (f x - f y)).trans hd]

/-- Global `ℓ`-Lipschitz continuity of `convexLipschitzExtend K ℓ f`. -/
theorem lipschitzWith_convexLipschitzExtend (hKne : K.Nonempty) (hf_lip : LipschitzOnWith ℓ f K) :
    LipschitzWith ℓ (convexLipschitzExtend K ℓ f) := by
  have hstep (x z : EuclideanSpace ℝ (Fin M)) :
      convexLipschitzExtend K ℓ f x - convexLipschitzExtend K ℓ f z ≤ (ℓ : ℝ) * ‖x - z‖ := by
    suffices convexLipschitzExtend K ℓ f x - (ℓ : ℝ) * ‖x - z‖ ≤ convexLipschitzExtend K ℓ f z by
      linarith
    rw [convexLipschitzExtend_def K ℓ f z]; refine le_csInf (hKne.image _) fun _ ⟨y, hy, hyeq⟩ ↦ ?_
    subst hyeq; have hx_le := convexLipschitzExtend_def K ℓ f x ▸
      csInf_le (bddBelow_convexLipschitzExtend hKne hf_lip x) ⟨y, hy, rfl⟩
    have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      rw [show x - y = (x - z) + (z - y) by abel]; exact norm_add_le _ _
    linarith [mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg ℓ)]
  refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_; rw [Real.dist_eq, dist_eq_norm, abs_le]
  have hzx := hstep z x; rw [norm_sub_rev z x] at hzx; exact ⟨by linarith, hstep x z⟩

/-- Global convexity of `convexLipschitzExtend K ℓ f` on `Set.univ`. -/
theorem convexOn_univ_convexLipschitzExtend (hKne : K.Nonempty) (hf_conv : ConvexOn ℝ K f)
    (hf_lip : LipschitzOnWith ℓ f K) : ConvexOn ℝ univ (convexLipschitzExtend K ℓ f) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt₁ : sInf ((fun y ↦ f y + (ℓ : ℝ) * ‖x₁ - y‖) '' K) <
      convexLipschitzExtend K ℓ f x₁ + ε / 2 := by rw [← convexLipschitzExtend_def]; linarith
  have hlt₂ : sInf ((fun y ↦ f y + (ℓ : ℝ) * ‖x₂ - y‖) '' K) <
      convexLipschitzExtend K ℓ f x₂ + ε / 2 := by rw [← convexLipschitzExtend_def]; linarith
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_lt⟩ := exists_lt_of_csInf_lt (hKne.image _) hlt₁
  obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hy₂_lt⟩ := exists_lt_of_csInf_lt (hKne.image _) hlt₂
  dsimp only at hy₁_lt hy₂_lt; let y := a • y₁ + b • y₂
  have hfy : f y ≤ a * f y₁ + b * f y₂ := by
    simpa [y, smul_eq_mul] using hf_conv.2 hy₁ hy₂ ha hb hab
  have hnorm : ‖(a • x₁ + b • x₂) - y‖ ≤ a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
    rw [show (a • x₁ + b • x₂) - y = a • (x₁ - y₁) + b • (x₂ - y₂) by
      dsimp only [y]; rw [smul_sub, smul_sub]; abel]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hcs := convexLipschitzExtend_def K ℓ f (a • x₁ + b • x₂) ▸
    csInf_le (bddBelow_convexLipschitzExtend hKne hf_lip _) ⟨y, hf_conv.1 hy₁ hy₂ ha hb hab, rfl⟩
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hy₁_lt.le ha)
    (mul_le_mul_of_nonneg_left hy₂_lt.le hb)
  have heps : a * (ε / 2) + b * (ε / 2) = ε / 2 := by linear_combination (ε / 2) * hab
  linarith [mul_le_mul_of_nonneg_left hnorm (NNReal.coe_nonneg ℓ)]

/-- Agreement of `smoothedLocalCost β f` with `ballSmoothedFun β (convexLipschitzExtend K ℓ f)` and
unit-sphere queries on `ballErodedSet K β`. -/
theorem smoothedLocalCost_eq_ballSmoothedFun_extend (hK : Convex ℝ K)
    (hf_lip : LipschitzOnWith ℓ f K) {β : ℝ} {θ : EuclideanSpace ℝ (Fin M)}
    (hθ : θ ∈ ballErodedSet K β) :
    smoothedLocalCost β f θ = ballSmoothedFun β (convexLipschitzExtend K ℓ f) θ ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin M)) 1,
        f (θ + β • u.val) = convexLipschitzExtend K ℓ f (θ + β • u.val) := by
  refine ⟨?_, fun u ↦ (convexLipschitzExtend_eq_of_mem hf_lip
    (add_smul_mem_of_mem_ballErodedSet hθ (norm_eq_of_mem_sphere u))).symm⟩
  rw [smoothedLocalCost_apply, ballSmoothedFun_def]; exact integral_congr_ae
    ((ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin M)) 1).mono fun w hw ↦
      (convexLipschitzExtend_eq_of_mem hf_lip
        (add_smul_mem_of_mem_ballErodedSet_of_norm_le_one hK hθ (by simpa using hw))).symm)

/-- Global convexity of `ballSmoothedFun β (convexLipschitzExtend K ℓ f)` (line 1229). -/
theorem convexOn_univ_ballSmoothedFun_extend (hKne : K.Nonempty) (hf_conv : ConvexOn ℝ K f)
    (hf_lip : LipschitzOnWith ℓ f K) (β : ℝ) :
    ConvexOn ℝ univ (ballSmoothedFun β (convexLipschitzExtend K ℓ f)) := by
  simpa using convexOn_ballSmoothedFun_add_half_norm_sq
    (lipschitzWith_convexLipschitzExtend hKne hf_lip).continuous (ρ := 0)
    (by simpa using convexOn_univ_convexLipschitzExtend hKne hf_conv hf_lip) β

/-- First-order convexity inequality on `ballErodedSet K β` relating `smoothedLocalCost β f` to the
gradient of `ballSmoothedFun β (convexLipschitzExtend K ℓ f)` (`arxiv_siam.tex`, 1218–1219). -/
theorem smoothedLocalCost_sub_le_inner_gradient_ballSmoothedFun_extend (hf_conv : ConvexOn ℝ K f)
    (hf_lip : LipschitzOnWith ℓ f K) {β : ℝ} (hβ : 0 < β) {x y : EuclideanSpace ℝ (Fin M)}
    (hx : x ∈ ballErodedSet K β) (hy : y ∈ ballErodedSet K β) :
    smoothedLocalCost β f x - smoothedLocalCost β f y ≤
      ⟪x - y, gradient (ballSmoothedFun β (convexLipschitzExtend K ℓ f)) x⟫ := by
  have hKne : K.Nonempty := ⟨x, (mem_ballErodedSet_iff.mp hx).1⟩
  let h := ballSmoothedFun β (convexLipschitzExtend K ℓ f)
  have hh_conv := convexOn_univ_ballSmoothedFun_extend hKne hf_conv hf_lip β
  have hh_diff := differentiable_ballSmoothedFun_of_continuous
    (lipschitzWith_convexLipschitzExtend hKne hf_lip).continuous hβ x
  rw [(smoothedLocalCost_eq_ballSmoothedFun_extend hf_conv.1 hf_lip hx).1,
    (smoothedLocalCost_eq_ballSmoothedFun_extend hf_conv.1 hf_lip hy).1]
  change h x - h y ≤ ⟪x - y, gradient h x⟫
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hf : HasFDerivAt h (InnerProductSpace.toDual ℝ _ (gradient h x))
      (x + (0 : ℝ) • (y - x)) := by simpa using hh_diff.hasGradientAt.hasFDerivAt
  have hderiv := hf.comp_hasDerivAt 0 hγ
  rw [Function.comp_def, InnerProductSpace.toDual_apply_apply] at hderiv
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (x + t • (y - x)) - h x)) (𝓝[>] 0)
      (𝓝 ⟪gradient h x, y - x⟫) := by
    simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (h (x + t • (y - x)) - h x) ≤ h y - h x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := hh_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by rw [sub_smul, one_smul, smul_sub]; abel] at hc
    simp only [smul_eq_mul] at hc; change h (x + t • (y - x)) ≤ (1 - t) * h x + t * h y at hc
    rw [inv_mul_le_iff₀ ht.1]; linarith
  have hineq := le_of_tendsto htend hle
  rw [real_inner_comm (gradient h x) (x - y), show x - y = -(y - x) by abel, inner_neg_right]
  linarith

end PaschHausdorff

section SphericalSmoothing

/-- Global continuous Flaxman–Kalai–McMahan spherical smoothing identity (`arxiv_siam.tex`,
lines 371–382). -/
theorem sphere_integral_eq_beta_div_dim_gradient_smoothedLocalCost {M : ℕ} (hM : 1 ≤ M) {β : ℝ}
    (hβ : 0 < β) {f_i : EuclideanSpace ℝ (Fin M) → ℝ} (hf_cont : Continuous f_i)
    (θ : EuclideanSpace ℝ (Fin M)) :
    (β / (M : ℝ)) • gradient (smoothedLocalCost β f_i) θ =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin M)) 1, f_i (θ + β • u.val) • u.val
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin M)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [smoothedLocalCost_def, gradient_ballSmoothedFun_onePoint_of_continuous hf_cont hβ θ,
    finrank_euclideanSpace_fin, smul_smul,
    show (β / (M : ℝ)) * ((M : ℝ) / β) = 1 by field_simp [hM_ne, hβ.ne'], one_smul]

/-- Local interior spherical smoothing identity when `closedBall θ β ⊆ interior K` and
`LipschitzOnWith ℓ f_i K` (`arxiv_siam.tex`, lines 371–382). -/
theorem sphere_integral_eq_beta_div_dim_gradient_smoothedLocalCost_of_nhds {M : ℕ} (hM : 1 ≤ M)
    {K : Set (EuclideanSpace ℝ (Fin M))} {ℓ : ℝ≥0} {f_i : EuclideanSpace ℝ (Fin M) → ℝ}
    (hf_lip : LipschitzOnWith ℓ f_i K) {β : ℝ} (hβ : 0 < β) {θ : EuclideanSpace ℝ (Fin M)}
    (hsub : closedBall θ β ⊆ interior K) :
    (β / (M : ℝ)) • gradient (smoothedLocalCost β f_i) θ =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin M)) 1, f_i (θ + β • u.val) • u.val
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin M)) := by
  have hKne : K.Nonempty := ⟨θ, interior_subset (hsub (mem_closedBall_self hβ.le))⟩
  have hcb (v : EuclideanSpace ℝ (Fin M)) (hv : ‖v‖ ≤ 1) : θ + β • v ∈ closedBall θ β := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hβ.le]
    exact (mul_le_mul_of_nonneg_left hv hβ.le).trans_eq (mul_one β)
  let g := convexLipschitzExtend K ℓ f_i
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBall θ β).exists_thickening_subset_open isOpen_interior hsub
  have hev : smoothedLocalCost β f_i =ᶠ[𝓝 θ] ballSmoothedFun β g := by
    filter_upwards [ball_mem_nhds θ hδ_pos] with z hz
    rw [smoothedLocalCost_apply, ballSmoothedFun_def]
    refine integral_congr_ae ((ae_mem_closedBall_uniformBallMeasure
      (0 : EuclideanSpace ℝ (Fin M)) 1).mono fun w hw ↦ ?_)
    exact (convexLipschitzExtend_eq_of_mem hf_lip (interior_subset (hthick (mem_thickening_iff.mpr
      ⟨θ + β • w, hcb w (by simpa using hw), by simpa [dist_eq_norm] using mem_ball.mp hz⟩)))).symm
  rw [show gradient (smoothedLocalCost β f_i) θ = gradient (ballSmoothedFun β g) θ by
      simp only [gradient, hev.fderiv_eq], ← smoothedLocalCost_def,
    sphere_integral_eq_beta_div_dim_gradient_smoothedLocalCost hM hβ
      (lipschitzWith_convexLipschitzExtend hKne hf_lip).continuous θ]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [g]
  rw [convexLipschitzExtend_eq_of_mem hf_lip (interior_subset (hsub (hcb u.val
    (norm_eq_of_mem_sphere u).le)))]

variable {M : ℕ} {Ω Ξ : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F_i : EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {X ν_it : Ω → EuclideanSpace ℝ (Fin M)} {ξ_it : Ω → Ξ}

private lemma condExp_singlePointGradEst_eq_inv_dim_gradient_of_sphere (hM : 1 ≤ M) (hm : m ≤ mΩ)
    (hF_meas : Measurable (Function.uncurry F_i)) {C β : ℝ} (hβ : 0 < β) (hX : Measurable[m] X)
    (hν : Measurable ν_it) (hξ : Measurable ξ_it)
    (hν_law : μ.map ν_it = (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).map Subtype.val)
    (hind_m : Indep (MeasurableSpace.comap (fun ω ↦ (ν_it ω, ξ_it ω)) inferInstance) m μ)
    (hind_νξ : IndepFun ν_it ξ_it μ) (hF_bdd : ∀ᵐ ω ∂μ, |F_i (X ω + β • ν_it ω) (ξ_it ω)| ≤ C)
    {g : EuclideanSpace ℝ (Fin M) → ℝ} (hg_cont : Continuous g)
    (hg_eq : ∀ᵐ ω ∂μ, ∀ u : sphere (0 : EuclideanSpace ℝ (Fin M)) 1,
      ∫ z, F_i (X ω + β • u.val) z ∂(μ.map ξ_it) = g (X ω + β • u.val)) :
    μ[fun ω ↦ singlePointGradEst F_i β (X ω) (ν_it ω) (ξ_it ω) | m] =ᵐ[μ]
      fun ω ↦ (M : ℝ)⁻¹ • gradient (ballSmoothedFun β g) (X ω) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hν_bdd : ∀ᵐ ω ∂μ, ‖ν_it ω‖ ≤ (1 : ℝ) := by
    rw [← ae_map_iff hν.aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet,
      hν_law, ae_map_iff measurable_subtype_coe.aemeasurable
        (isClosed_le continuous_norm continuous_const).measurableSet]
    exact Eventually.of_forall fun u ↦ (norm_eq_of_mem_sphere u).le
  have : IsProbabilityMeasure (μ.map ξ_it) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  set μS := uniformSphereMeasure (EuclideanSpace ℝ (Fin M))
  filter_upwards [condExp_singlePointGradEst_ae_eq hm hF_meas hβ hX hν hξ hind_m hind_νξ hν_bdd
    hF_bdd, hg_eq] with ω hω hgω
  have hh_sm : StronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin M) ↦ (∫ z, F_i (X ω + β • v) z ∂(μ.map ξ_it)) • v) :=
    ((hF_meas.comp ((measurable_const.add (measurable_fst.const_smul β)).prodMk
      measurable_snd)).stronglyMeasurable.integral_prod_right').smul stronglyMeasurable_id
  have hsp : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin M)) 1,
        (∫ z, F_i (X ω + β • u.val) z ∂(μ.map ξ_it)) • u.val ∂μS) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin M)) 1, g (X ω + β • u.val) • u.val ∂μS :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [hgω u])
  rw [hω, hν_law, integral_map measurable_subtype_coe.aemeasurable hh_sm.aestronglyMeasurable,
    hsp, gradient_ballSmoothedFun_onePoint_of_continuous hg_cont hβ (X ω),
    finrank_euclideanSpace_fin, smul_smul,
    show (M : ℝ)⁻¹ * ((M : ℝ) / β) = β⁻¹ by field_simp [hM_ne, hβ.ne']]

/-- Conditional expectation of `singlePointGradEst` under uniform spherical perturbations equals
`(M : ℝ)⁻¹ • gradient (ballSmoothedFun β (convexLipschitzExtend K ℓ f_i)) (X ω)` a.e. when
`X ω ∈ ballErodedSet K β` a.e. (`arxiv_siam.tex`, lines 1225–1226). -/
theorem condExp_singlePointGradEst_eq_inv_dim_gradient_ballSmoothedFun_extend (hM : 1 ≤ M)
    (hm : m ≤ mΩ) (hF_meas : Measurable (Function.uncurry F_i)) {C β : ℝ} (hβ : 0 < β)
    (hX : Measurable[m] X) (hν : Measurable ν_it) (hξ : Measurable ξ_it)
    (hν_law : μ.map ν_it = (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).map Subtype.val)
    (hind_m : Indep (MeasurableSpace.comap (fun ω ↦ (ν_it ω, ξ_it ω)) inferInstance) m μ)
    (hind_νξ : IndepFun ν_it ξ_it μ) (hF_bdd : ∀ᵐ ω ∂μ, |F_i (X ω + β • ν_it ω) (ξ_it ω)| ≤ C)
    {K : Set (EuclideanSpace ℝ (Fin M))} {ℓ : ℝ≥0} {f_i : EuclideanSpace ℝ (Fin M) → ℝ}
    (hf_lip : LipschitzOnWith ℓ f_i K) (hf_eq : ∀ θ ∈ K, ∫ z, F_i θ z ∂(μ.map ξ_it) = f_i θ)
    (hX_mem : ∀ᵐ ω ∂μ, X ω ∈ ballErodedSet K β) :
    μ[fun ω ↦ singlePointGradEst F_i β (X ω) (ν_it ω) (ξ_it ω) | m] =ᵐ[μ]
      fun ω ↦ (M : ℝ)⁻¹ • gradient (ballSmoothedFun β (convexLipschitzExtend K ℓ f_i)) (X ω) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact hX_mem.mono fun _ hω ↦ False.elim (mem_ballErodedSet_iff.mp hω).1
  · exact condExp_singlePointGradEst_eq_inv_dim_gradient_of_sphere hM hm hF_meas hβ hX hν hξ
      hν_law hind_m hind_νξ hF_bdd (lipschitzWith_convexLipschitzExtend hKne hf_lip).continuous
      (hX_mem.mono fun ω hXω u ↦ by
        have hm_u := add_smul_mem_of_mem_ballErodedSet hXω (norm_eq_of_mem_sphere u)
        rw [hf_eq _ hm_u, convexLipschitzExtend_eq_of_mem hf_lip hm_u])

/-- Conditional expectation of `singlePointGradEst` under uniform spherical perturbations for
continuous `f_i` equals `(M : ℝ)⁻¹ • gradient (smoothedLocalCost β f_i) (X ω)` a.e.
(`arxiv_siam.tex`, lines 380, 1225–1226). -/
theorem condExp_singlePointGradEst_eq_inv_dim_gradient_smoothedLocalCost (hM : 1 ≤ M)
    (hm : m ≤ mΩ) (hF_meas : Measurable (Function.uncurry F_i)) {C β : ℝ} (hβ : 0 < β)
    (hX : Measurable[m] X) (hν : Measurable ν_it) (hξ : Measurable ξ_it)
    (hν_law : μ.map ν_it = (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).map Subtype.val)
    (hind_m : Indep (MeasurableSpace.comap (fun ω ↦ (ν_it ω, ξ_it ω)) inferInstance) m μ)
    (hind_νξ : IndepFun ν_it ξ_it μ) (hF_bdd : ∀ᵐ ω ∂μ, |F_i (X ω + β • ν_it ω) (ξ_it ω)| ≤ C)
    {f_i : EuclideanSpace ℝ (Fin M) → ℝ} (hf_cont : Continuous f_i)
    (hf_eq : ∀ θ, ∫ z, F_i θ z ∂(μ.map ξ_it) = f_i θ) :
    μ[fun ω ↦ singlePointGradEst F_i β (X ω) (ν_it ω) (ξ_it ω) | m] =ᵐ[μ]
      fun ω ↦ (M : ℝ)⁻¹ • gradient (smoothedLocalCost β f_i) (X ω) :=
  smoothedLocalCost_def β f_i ▸ condExp_singlePointGradEst_eq_inv_dim_gradient_of_sphere hM hm
    hF_meas hβ hX hν hξ hν_law hind_m hind_νξ hF_bdd hf_cont
    (Eventually.of_forall fun _ _ ↦ hf_eq _)

end SphericalSmoothing

end Papers.arxiv_2105_12597
