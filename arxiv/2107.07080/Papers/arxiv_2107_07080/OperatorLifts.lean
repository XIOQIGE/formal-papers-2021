module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Leng, Xiaochuan Tian, Leszek Demkowicz,
   Hector Gomez, John T. Foster, "A Petrov-Galerkin method for nonlocal convection-dominated
   diffusion problems", arXiv:2107.07080v1, https://arxiv.org/abs/2107.07080v1, DOI:
   https://doi.org/10.1016/j.jcp.2021.110919. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalEnergy.Hilbert
public import Papers.arxiv_2107_07080.Operators

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous $L^2(\Omega)$ Lifts of Nonlocal Convection and Divergence Operators

This module constructs the bounded continuous linear operators lifting the pointwise nonlocal
convection and velocity-weighted divergence operators from `NonlocalPDE.NonlocalEnergySpace` into
$L^2(\Omega)$:

1. **Second-moment constant and convection lift (`nlConvSecondMomentConst`, `nlConvectCLM`)**:
   pointwise Cauchy-Schwarz bound comparing $\|\mathcal{G}_\delta u(x)\|^2$ against the nonlocal
   diffusive energy integrand, yielding `nlConvectCLM` and `norm_nlConvectCLM_le`.
2. **Poincaré-weighted divergence constant and lift (`nlDivBoundConst`, `nlDivProdLp`)**:
   $L^2(\Omega)$ bound combining uniform kernel/velocity estimates with
   `NonlocalEnergySpace.norm_toLp_le_poincare`, yielding `nlDivProdLp` and `norm_nlDivProdLp_le`.

## Main declarations

* `Papers.arxiv_2107_07080.nlConvSecondMomentConst`, `Papers.arxiv_2107_07080.nlConvectCLM`,
  `Papers.arxiv_2107_07080.nlConvectCLM_ae`, `Papers.arxiv_2107_07080.norm_nlConvectCLM_le`.
* `Papers.arxiv_2107_07080.nlDivBoundConst`, `Papers.arxiv_2107_07080.nlDivProdLp`,
  `Papers.arxiv_2107_07080.nlDivProdLp_ae`, `Papers.arxiv_2107_07080.norm_nlDivProdLp_le`.

## Source correspondence

* `main.tex` (`arXiv:2107.07080v1`, Section 3.1–3.2, lines 270–445):
  - Equations (12) and (16): `nlConvSecondMomentConst`, `nlConvectCLM`,
    `nlConvectCLM_ae`, `norm_nlConvectCLM_le`.
  - Equations (20) and (26): `nlDivBoundConst`, `nlDivProdLp`,
    `nlDivProdLp_ae`, `norm_nlDivProdLp_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07080

open _root_.MeasureTheory Set NonlocalPDE ContinuousLinearMap Module
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Second-Moment Constant and Ball Translation Helpers -/

section SecondMoment

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (δ η : ℝ) (γ_diff : ℝ → ℝ)

/-- Second-moment kernel constant $\int_{B_\delta(0)} \gamma^{\mathrm{diff}}_\delta(\|s\|)
(\|s\|/\eta)^2 \, ds$ bounding the $L^2(\Omega)$ operator norm of $\mathcal{G}_\delta$. -/
def nlConvSecondMomentConst : ℝ :=
  ∫ s in Metric.ball (0 : E) δ, nonlocalDiffKernelScaled E γ_diff δ ‖s‖ * (‖s‖ / η) ^ 2

/-- Definitional formula for `nlConvSecondMomentConst`. -/
lemma nlConvSecondMomentConst_def :
    nlConvSecondMomentConst E δ η γ_diff =
      ∫ s in Metric.ball (0 : E) δ, nonlocalDiffKernelScaled E γ_diff δ ‖s‖ * (‖s‖ / η) ^ 2 := by
  rfl

/-- Nonnegativity of `nlConvSecondMomentConst`. -/
lemma nlConvSecondMomentConst_nonneg [Fact (IsNonlocalDiffKernel E γ_diff)] :
    0 ≤ nlConvSecondMomentConst E δ η γ_diff :=
  setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦
    mul_nonneg (nonlocalDiffKernelScaled_nonneg E (Fact.out : IsNonlocalDiffKernel E γ_diff).nonneg
      δ _) (sq_nonneg _)

private lemma nlConvSecondMoment_ball_eq (x : E) :
    ∫ y in Metric.ball x δ,
      nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖ * (‖y - x‖ / η) ^ 2 =
      nlConvSecondMomentConst E δ η γ_diff := by
  let φ : E → ℝ := fun s ↦ nonlocalDiffKernelScaled E γ_diff δ ‖s‖ * (‖s‖ / η) ^ 2
  have hind : (fun y : E ↦ (Metric.ball x δ).indicator (fun z ↦ φ (z - x)) y) =
      fun y : E ↦ (Metric.ball (0 : E) δ).indicator φ (y - x) := by
    ext y; by_cases hy : y ∈ Metric.ball x δ
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_eq_norm]
        using hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy)]
  rw [← integral_indicator Metric.isOpen_ball.measurableSet, nlConvSecondMomentConst_def,
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  change ∫ y, (Metric.ball x δ).indicator (fun z ↦ φ (z - x)) y =
    ∫ s, (Metric.ball (0 : E) δ).indicator φ s
  rw [hind]
  simpa [sub_eq_add_neg] using integral_add_right_eq_self (μ := (volume : Measure E))
    (fun s ↦ (Metric.ball (0 : E) δ).indicator φ s) (-x)

private lemma volume_ball_eq_zero_center (x : E) :
    volume (Metric.ball x δ) = volume (Metric.ball (0 : E) δ) := by
  have heq : Metric.ball x δ = (fun y : E ↦ y + (-x)) ⁻¹' Metric.ball (0 : E) δ := by
    ext y; simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [heq, measure_preimage_add_right]

end SecondMoment

/-! ### 2. Continuous $L^2(\Omega)$ Lifts of Convection and Velocity-Weighted Divergence -/

section ContinuousLifts

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ η : ℝ) (γ_conv γ_diff : ℝ → ℝ) (H : E → Set E) (b : E → E)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ_diff)]

omit [Nontrivial E] [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ_diff)] in
private lemma indicator_toLp_linear_ae {S : Set E} (hS : S ⊆ extendedDomain Ω δ)
    (c₁ c₂ : ℝ) (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    ∀ᵐ y ∂volume.restrict S, Ω.indicator (c₁ • u + c₂ • v).toLp y =
      c₁ * Ω.indicator u.toLp y + c₂ * Ω.indicator v.toLp y := by
  filter_upwards [ae_mono (Measure.restrict_mono hS le_rfl)
      (Lp.coeFn_add (c₁ • u.toLp) (c₂ • v.toLp)),
    ae_mono (Measure.restrict_mono hS le_rfl) (Lp.coeFn_smul c₁ u.toLp),
    ae_mono (Measure.restrict_mono hS le_rfl) (Lp.coeFn_smul c₂ v.toLp)] with y hadd hsm1 hsm2
  by_cases hyΩ : y ∈ Ω
  · rw [Set.indicator_of_mem hyΩ, Set.indicator_of_mem hyΩ, Set.indicator_of_mem hyΩ,
      NonlocalEnergySpace.toLp_add, NonlocalEnergySpace.toLp_smul, NonlocalEnergySpace.toLp_smul,
      hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  · simp [Set.indicator_of_notMem hyΩ]

omit [Nontrivial E] in
private lemma nlGradient_norm_sq_le (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (u : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    ‖nlGradient γ_conv δ H u.toLp x‖ ^ 2 ≤
      nlConvSecondMomentConst E δ η γ_diff *
        ∫ y in extendedDomain Ω δ, nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖ *
          (Ω.indicator u.toLp y - Ω.indicator u.toLp x) ^ 2 := by
  obtain ⟨hH_sub, _, _, _⟩ := isInfluenceRegion_iff.mp hH
  have hΩ_meas : MeasurableSet Ω := Fact.out
  have hΩ_bdd : Bornology.IsBounded Ω := Fact.out
  have hδ : 0 < δ := Fact.out
  have hγd : IsNonlocalDiffKernel E γ_diff := Fact.out
  rw [nlGradient_indicator_eq hΩ_meas hH_sub u hx, nlGradient_def]
  have hint_ball := integrable_nlGradient_ball hΩ_meas hΩ_bdd hδ hη hγd hrel u hx
  have hnorm_le : ‖∫ y in H x, (nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
        (Ω.indicator u.toLp y - Ω.indicator u.toLp x)) • unitVec (y - x)‖ ≤
      ∫ y in Metric.ball x δ, nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
        |Ω.indicator u.toLp y - Ω.indicator u.toLp x| := by
    calc ‖∫ y in H x, _‖ ≤ ∫ y in H x, ‖(nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
            (Ω.indicator u.toLp y - Ω.indicator u.toLp x)) • unitVec (y - x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in H x, nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
            |Ω.indicator u.toLp y - Ω.indicator u.toLp x| := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_ball.mono_set (hH_sub x)) (Filter.Eventually.of_forall fun y ↦ ?_)
          have hK_nn := nonlocalConvKernelScaled_nonneg_of_rel hη hγd hrel (δ := δ)
            (norm_nonneg (y - x))
          dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
          exact mul_le_of_le_one_right (mul_nonneg hK_nn (abs_nonneg _)) (norm_unitVec_le _)
      _ ≤ ∫ y in Metric.ball x δ, nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
            |Ω.indicator u.toLp y - Ω.indicator u.toLp x| :=
          setIntegral_mono_set hint_ball (Filter.Eventually.of_forall fun _ ↦
            mul_nonneg (nonlocalConvKernelScaled_nonneg_of_rel hη hγd hrel (δ := δ)
              (norm_nonneg _)) (abs_nonneg _)) (hH_sub x).eventuallySubset
  let μ_ball : Measure E := volume.restrict (Metric.ball x δ)
  let f : E → ℝ := fun y ↦ Real.sqrt (nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖) * (‖y - x‖ / η)
  let g : E → ℝ := fun y ↦ Real.sqrt (nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖) *
    |Ω.indicator u.toLp y - Ω.indicator u.toLp x|
  have hprod_eq : ∀ y : E, nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
      |Ω.indicator u.toLp y - Ω.indicator u.toLp x| = f y * g y := fun y ↦ by
    dsimp only [f, g]; rw [nonlocalConvKernelScaled_eq_of_rel E hδ (norm_nonneg _) hrel]
    have hsq := Real.mul_self_sqrt (nonlocalDiffKernelScaled_nonneg E hγd.nonneg δ ‖y - x‖)
    calc ((‖y - x‖ / η) * nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖) * _
        = (‖y - x‖ / η) * (Real.sqrt _ * Real.sqrt _) * _ := by rw [hsq]
      _ = _ := by ring
  have hf2_eq : (fun y ↦ f y ^ 2) =
      fun y ↦ nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖ * (‖y - x‖ / η) ^ 2 := by
    ext y; dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (nonlocalDiffKernelScaled_nonneg E hγd.nonneg δ _)]
  have hg2_eq : (fun y ↦ g y ^ 2) = fun y ↦ nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖ *
      (Ω.indicator u.toLp y - Ω.indicator u.toLp x) ^ 2 := by
    ext y; dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (nonlocalDiffKernelScaled_nonneg E hγd.nonneg δ _), sq_abs]
  have _ : IsFiniteMeasure μ_ball := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hKd_meas : Measurable (fun y : E ↦ nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖) :=
    (hγd.measurable_comp_norm hδ).comp (continuous_id.sub continuous_const).measurable
  have hf2_int : Integrable (fun y ↦ f y ^ 2) μ_ball := by
    rw [hf2_eq]
    refine Integrable.mono' (integrable_const ((1 / δ ^ (Module.finrank ℝ E + 2)) * γ_diff 0 *
        (δ / η) ^ 2)) (hKd_meas.mul (((continuous_norm.measurable.div_const η).comp
          (continuous_id.sub continuous_const).measurable).pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    have hyn : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nonlocalDiffKernelScaled_nonneg E hγd.nonneg
      δ _) (sq_nonneg _))]
    exact mul_le_mul (nonlocalDiffKernelScaled_le_const hγd hδ (norm_nonneg _))
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hη.le) (div_le_div_of_nonneg_right hyn.le
        hη.le) 2) (sq_nonneg _) (mul_nonneg (one_div_nonneg.mpr (pow_nonneg hδ.le _))
        (hγd.nonneg 0))
  have hg2_int_ext : Integrable (fun y ↦ nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖ *
      (Ω.indicator u.toLp y - Ω.indicator u.toLp x) ^ 2)
      (volume.restrict (extendedDomain Ω δ)) := by
    have _ : IsFiniteMeasure (volume.restrict (extendedDomain Ω δ)) :=
      isFiniteMeasure_restrict.mpr (isBounded_extendedDomain hΩ_bdd δ).measure_lt_top.ne
    have hsq_dom : Integrable (fun y : E ↦ 2 * (Ω.indicator u.toLp y) ^ 2 +
        2 * (Ω.indicator u.toLp x) ^ 2) (volume.restrict (extendedDomain Ω δ)) :=
      ((integrable_indicator_sq_toLp hΩ_meas u).const_mul 2).add ((integrable_const _).const_mul 2)
    refine Integrable.mono' (hsq_dom.const_mul ((1 / δ ^ (Module.finrank ℝ E + 2)) * γ_diff 0))
      (hKd_meas.aestronglyMeasurable.mul
        (((indicator_aestronglyMeasurable hΩ_meas u).sub aestronglyMeasurable_const).pow 2))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nonlocalDiffKernelScaled_nonneg E hγd.nonneg
      δ _) (sq_nonneg _))]
    have hsq : (Ω.indicator u.toLp y - Ω.indicator u.toLp x) ^ 2 ≤
        2 * (Ω.indicator u.toLp y) ^ 2 + 2 * (Ω.indicator u.toLp x) ^ 2 := by
      nlinarith [sq_nonneg (Ω.indicator u.toLp y + Ω.indicator u.toLp x)]
    exact mul_le_mul (nonlocalDiffKernelScaled_le_const hγd hδ (norm_nonneg _)) hsq (sq_nonneg _)
      (mul_nonneg (one_div_nonneg.mpr (pow_nonneg hδ.le _)) (hγd.nonneg 0))
  have hg2_int : Integrable (fun y ↦ g y ^ 2) μ_ball := by
    rw [hg2_eq]
    exact hg2_int_ext.mono_measure (Measure.restrict_mono (ball_subset_extendedDomain hx) le_rfl)
  have hcs := integral_mul_sq_le hf2_int hg2_int (by simp_rw [← hprod_eq]; exact hint_ball)
  simp_rw [← hprod_eq] at hcs
  have hg_mono : ∫ y in Metric.ball x δ, g y ^ 2 ≤
      ∫ y in extendedDomain Ω δ, nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖ *
        (Ω.indicator u.toLp y - Ω.indicator u.toLp x) ^ 2 := by
    rw [hg2_eq]
    exact setIntegral_mono_set hg2_int_ext (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (nonlocalDiffKernelScaled_nonneg E hγd.nonneg δ _) (sq_nonneg _))
      (ball_subset_extendedDomain hx).eventuallySubset
  have hf_eq : ∫ y in Metric.ball x δ, f y ^ 2 = nlConvSecondMomentConst E δ η γ_diff := by
    rw [hf2_eq]; exact nlConvSecondMoment_ball_eq E δ η γ_diff x
  calc ‖∫ y in H x, _‖ ^ 2
      ≤ (∫ y in Metric.ball x δ, _ ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ (∫ y in Metric.ball x δ, f y ^ 2) * (∫ y in Metric.ball x δ, g y ^ 2) := hcs
    _ = nlConvSecondMomentConst E δ η γ_diff * (∫ y in Metric.ball x δ, g y ^ 2) := by rw [hf_eq]
    _ ≤ nlConvSecondMomentConst E δ η γ_diff * _ :=
        mul_le_mul_of_nonneg_left hg_mono (nlConvSecondMomentConst_nonneg E δ η γ_diff)

private lemma nlConvectField_memLp_and_bound (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (u : NonlocalEnergySpace E Ω δ γ_diff) :
    MemLp (nlConvectField γ_conv δ H b u.toLp) 2 (volume.restrict Ω) ∧
      eLpNorm (nlConvectField γ_conv δ H b u.toLp) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal
          (essSupBound b * Real.sqrt (nlConvSecondMomentConst E δ η γ_diff) * ‖u‖) := by
  obtain ⟨hH_sub, hH_meas, _, hH_prod⟩ := isInfluenceRegion_iff.mp hH
  have hΩ_meas : MeasurableSet Ω := Fact.out
  have hΩ_bdd : Bornology.IsBounded Ω := Fact.out
  have hδ : 0 < δ := Fact.out
  have hγd : IsNonlocalDiffKernel E γ_diff := Fact.out
  let μ_Ω : Measure E := volume.restrict Ω
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let G_c : E × E → ℝ := fun z ↦ (H z.1).indicator (fun _ ↦ (1 : ℝ)) z.2 *
    ⟪b z.1, unitVec (z.2 - z.1)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖ *
    (Ω.indicator u.toLp z.2 - Ω.indicator u.toLp z.1)
  have hμ_Ω_ac : μ_Ω ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hμ_ext_ac : μ_ext ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hG_meas : AEStronglyMeasurable G_c (μ_Ω.prod μ_ext) := by
    have h1 : AEStronglyMeasurable (fun z : E × E ↦
        (H z.1).indicator (fun _ ↦ (1 : ℝ)) z.2) (μ_Ω.prod μ_ext) :=
      (prod_indicator_aestronglyMeasurable hH_prod hμ_Ω_ac hμ_ext_ac).congr
        (Filter.Eventually.of_forall fun z ↦ by
          by_cases h : z.2 ∈ H z.1 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h])
    have hb1 : AEStronglyMeasurable (fun z : E × E ↦ b z.1) (μ_Ω.prod μ_ext) :=
      (hb.aestronglyMeasurable.mono_ac hμ_Ω_ac).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hvec : AEStronglyMeasurable (fun z : E × E ↦ unitVec (z.2 - z.1)) (μ_Ω.prod μ_ext) :=
      (measurable_unitVec.comp (continuous_snd.sub continuous_fst).measurable).aestronglyMeasurable
    have hKc : AEStronglyMeasurable
        (fun z : E × E ↦ nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖) (μ_Ω.prod μ_ext) :=
      (measurable_nonlocalConvKernelScaled_comp_norm_sub hγd hrel hδ).aestronglyMeasurable
    have hu_m := indicator_aestronglyMeasurable hΩ_meas u
    have hu_Ω := hu_m.mono_measure (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)
    exact (((h1.mul (hb1.inner hvec)).mul hKc).mul
      ((hu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
        (hu_Ω.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)))
  have hconv_ae : nlConvectField γ_conv δ H b u.toLp =ᵐ[μ_Ω] fun x ↦ ∫ y, G_c (x, y) ∂μ_ext := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    rw [nlConvectField_eq_H_integral hΩ_meas hΩ_bdd hδ hη hγd hrel hH b u hx]
    have hG_eq : (fun y ↦ G_c (x, y)) = (H x).indicator (fun y ↦ ⟪b x, unitVec (y - x)⟫_ℝ *
        nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
        (Ω.indicator u.toLp y - Ω.indicator u.toLp x)) := by
      ext y; by_cases hy : y ∈ H x <;>
        simp [G_c, Set.indicator_of_mem, Set.indicator_of_notMem, hy]
    have hHx_null : NullMeasurableSet (H x) μ_ext := (hH_meas x).mono_ac hμ_ext_ac
    rw [hG_eq, integral_indicator₀ hHx_null, Measure.restrict_restrict₀ hHx_null,
      Set.inter_eq_left.mpr ((hH_sub x).trans (ball_subset_extendedDomain hx))]
  have hf_meas := hG_meas.integral_prod_right'.congr hconv_ae.symm
  let C_sm := nlConvSecondMomentConst E δ η γ_diff
  let B₀ := essSupBound b
  have hpoint : ∀ᵐ x ∂μ_Ω, (nlConvectField γ_conv δ H b u.toLp x) ^ 2 ≤
      (B₀ ^ 2 * C_sm) * ∫ y in extendedDomain Ω δ,
        nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖ *
          (Ω.indicator u.toLp y - Ω.indicator u.toLp x) ^ 2 := by
    filter_upwards [ae_restrict_mem hΩ_meas, hμ_Ω_ac.ae_le (ae_norm_le_essSupBound hb)] with
      x hx hbx
    have hcs : (nlConvectField γ_conv δ H b u.toLp x) ^ 2 ≤
        ‖b x‖ ^ 2 * ‖nlGradient γ_conv δ H u.toLp x‖ ^ 2 := by
      rw [nlConvectField_apply, ← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have hgrad := nlGradient_norm_sq_le E Ω δ η γ_conv γ_diff H hη hrel hH u hx
    calc (nlConvectField γ_conv δ H b u.toLp x) ^ 2
        ≤ B₀ ^ 2 * ‖nlGradient γ_conv δ H u.toLp x‖ ^ 2 :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbx 2)
            (sq_nonneg _)).trans' hcs
      _ ≤ B₀ ^ 2 * (C_sm * ∫ y in extendedDomain Ω δ, _) :=
          mul_le_mul_of_nonneg_left hgrad (sq_nonneg B₀)
      _ = _ := by ring
  let Ψd : E × E → ℝ := fun z ↦ nonlocalDiffKernelScaled E γ_diff δ ‖z.2 - z.1‖ *
    (Ω.indicator u.toLp z.2 - Ω.indicator u.toLp z.1) ^ 2
  have hΨd_int : Integrable Ψd (μ_ext.prod μ_ext) := by
    have hu_ae := indicator_ae_eq_toLp hΩ_meas u
    exact (u.integrable_energy_sq hδ hγd).congr (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu_ae,
        Measure.quasiMeasurePreserving_snd.ae hu_ae] with z h1 h2
      dsimp only [Ψd]; rw [h1, h2])
  have houter_int : Integrable (fun x ↦ ∫ y in extendedDomain Ω δ, Ψd (x, y)) μ_Ω :=
    hΨd_int.integral_prod_left.mono_measure
      (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)
  have hsq_int : Integrable (fun x ↦ (nlConvectField γ_conv δ H b u.toLp x) ^ 2) μ_Ω :=
    Integrable.mono' (houter_int.const_mul (B₀ ^ 2 * C_sm)) (hf_meas.pow 2)
      (hpoint.mono fun _ hx ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx)
  have hmem := (memLp_two_iff_integrable_sq hf_meas).mpr hsq_int
  have hint_sq_le : ∫ x in Ω, (nlConvectField γ_conv δ H b u.toLp x) ^ 2 ≤
      (B₀ * Real.sqrt C_sm * ‖u‖) ^ 2 := by
    have h1 := integral_mono_ae hsq_int (houter_int.const_mul (B₀ ^ 2 * C_sm)) hpoint
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ω, ∫ y in extendedDomain Ω δ, Ψd (x, y) ≤
        ∫ x in extendedDomain Ω δ, ∫ y in extendedDomain Ω δ, Ψd (x, y) :=
      setIntegral_mono_set hΨd_int.integral_prod_left (Filter.Eventually.of_forall fun _ ↦
        setIntegral_nonneg (measurableSet_extendedDomain hΩ_meas δ) fun _ _ ↦
          mul_nonneg (nonlocalDiffKernelScaled_nonneg E hγd.nonneg δ _) (sq_nonneg _))
        (subset_extendedDomain Ω δ).eventuallySubset
    have h3 : ∫ x in extendedDomain Ω δ, ∫ y in extendedDomain Ω δ, Ψd (x, y) = ‖u‖ ^ 2 := by
      rw [← integral_prod Ψd hΨd_int, NonlocalEnergySpace.norm_sq_eq_nonlocalEnergyForm,
        nonlocalEnergyForm_def]
      have hu_ae := indicator_ae_eq_toLp hΩ_meas u
      exact integral_congr_ae (by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu_ae,
          Measure.quasiMeasurePreserving_snd.ae hu_ae] with z h1 h2
        dsimp only [Ψd]; rw [h1, h2]; ring)
    have h4 : (B₀ * Real.sqrt C_sm * ‖u‖) ^ 2 = (B₀ ^ 2 * C_sm) * ‖u‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (nlConvSecondMomentConst_nonneg E δ η γ_diff)]
    rw [h4]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq h3)
      (mul_nonneg (sq_nonneg _) (nlConvSecondMomentConst_nonneg E δ η γ_diff)))
  refine ⟨hmem, ?_⟩
  have hnorm_lp : (eLpNorm (nlConvectField γ_conv δ H b u.toLp) 2 μ_Ω).toReal ^ 2 =
      ∫ x in Ω, (nlConvectField γ_conv δ H b u.toLp x) ^ 2 := by
    rw [← Lp.norm_toLp _ hmem, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by
      change (hmem.toLp _) x * (hmem.toLp _) x = _; rw [hx, ← sq])
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal (le_of_sq_le_sq (hnorm_lp.symm ▸ hint_sq_le)
    (mul_nonneg (mul_nonneg (essSupBound_nonneg b) (Real.sqrt_nonneg _)) (norm_nonneg u)))

omit [Nontrivial E] in
private lemma nlConvectField_linear_ae (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (c₁ c₂ : ℝ) (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    ∀ᵐ x ∂volume.restrict Ω, nlConvectField γ_conv δ H b (c₁ • u + c₂ • v).toLp x =
      c₁ * nlConvectField γ_conv δ H b u.toLp x +
        c₂ * nlConvectField γ_conv δ H b v.toLp x := by
  obtain ⟨hH_sub, _, _, _⟩ := isInfluenceRegion_iff.mp hH
  have hΩ_meas : MeasurableSet Ω := Fact.out
  filter_upwards [ae_restrict_mem hΩ_meas,
    indicator_toLp_linear_ae E Ω δ γ_diff (subset_extendedDomain Ω δ) c₁ c₂ u v] with x hx hx_ind
  rw [nlConvectField_indicator_eq hΩ_meas hH_sub b u hx,
    nlConvectField_indicator_eq hΩ_meas hH_sub b v hx,
    nlConvectField_indicator_eq hΩ_meas hH_sub b (c₁ • u + c₂ • v) hx]
  simp only [nlConvectField_apply, nlGradient_def]
  have hcongr : (fun y : E ↦ (nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
      (Ω.indicator (c₁ • u + c₂ • v).toLp y - Ω.indicator (c₁ • u + c₂ • v).toLp x)) •
        unitVec (y - x)) =ᵐ[volume.restrict (H x)]
      fun y : E ↦
        c₁ • ((nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
          (Ω.indicator u.toLp y - Ω.indicator u.toLp x)) • unitVec (y - x)) +
        c₂ • ((nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
          (Ω.indicator v.toLp y - Ω.indicator v.toLp x)) • unitVec (y - x)) := by
    filter_upwards [indicator_toLp_linear_ae E Ω δ γ_diff
      ((hH_sub x).trans (ball_subset_extendedDomain hx)) c₁ c₂ u v] with y hy_ind
    rw [hy_ind, hx_ind, smul_smul, smul_smul, ← add_smul]; congr 1; ring
  have hu_int : Integrable (fun y : E ↦ c₁ • ((nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
      (Ω.indicator u.toLp y - Ω.indicator u.toLp x)) • unitVec (y - x))) (volume.restrict (H x)) :=
    (nlConvect_integrableOn_H hΩ_meas Fact.out Fact.out hη Fact.out hrel hH u hx).integrable.smul c₁
  have hv_int : Integrable (fun y : E ↦ c₂ • ((nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
      (Ω.indicator v.toLp y - Ω.indicator v.toLp x)) • unitVec (y - x))) (volume.restrict (H x)) :=
    (nlConvect_integrableOn_H hΩ_meas Fact.out Fact.out hη Fact.out hrel hH v hx).integrable.smul c₂
  rw [integral_congr_ae hcongr, integral_add hu_int hv_int,
    integral_smul, integral_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Continuous linear map lifting $u \mapsto \mathbf{b} \cdot \mathcal{G}_\delta u$ from
$S_\delta(\Omega)$ into $L^2(\Omega)$. -/
def nlConvectCLM (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) :
    NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (nlConvectField_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb
        u).1.toLp _
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        have hmem (w) :=
          (nlConvectField_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb w).1
        filter_upwards [(hmem u).coeFn_toLp, (hmem v).coeFn_toLp, (hmem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          nlConvectField_linear_ae E Ω δ η γ_conv γ_diff H b hη hrel hH 1 1 u v]
          with x hx1 hx2 hx12 hlp hlin
        rw [one_smul, one_smul, one_mul, one_mul] at hlin
        rw [hx12, hlin, hlp, Pi.add_apply, hx1, hx2]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        have hmem (w) :=
          (nlConvectField_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb w).1
        filter_upwards [(hmem u).coeFn_toLp, (hmem (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem u).toLp _),
          nlConvectField_linear_ae E Ω δ η γ_conv γ_diff H b hη hrel hH c 0 u u]
          with x hx1 hxcu hlp hlin
        rw [zero_smul, add_zero, zero_mul, add_zero] at hlin
        rw [RingHom.id_apply, hxcu, hlin, hlp, Pi.smul_apply, smul_eq_mul, hx1] }
    (essSupBound b * Real.sqrt (nlConvSecondMomentConst E δ η γ_diff))
    (fun u ↦ by
      have h := nlConvectField_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb u
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp _ h.1]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2).trans_eq (ENNReal.toReal_ofReal
        (mul_nonneg (mul_nonneg (essSupBound_nonneg b) (Real.sqrt_nonneg _)) (norm_nonneg u))))

/-- Almost-everywhere agreement of `nlConvectCLM` with `nlConvectField` on `Ω`. -/
theorem nlConvectCLM_ae (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (u : NonlocalEnergySpace E Ω δ γ_diff) :
    nlConvectCLM E Ω δ η γ_conv γ_diff H b hη hrel hH hb u =ᵐ[volume.restrict Ω]
      nlConvectField γ_conv δ H b u.toLp :=
  (nlConvectField_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb u).1.coeFn_toLp

/-- Operator-norm bound on `nlConvectCLM`. -/
theorem norm_nlConvectCLM_le (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (u : NonlocalEnergySpace E Ω δ γ_diff) :
    ‖nlConvectCLM E Ω δ η γ_conv γ_diff H b hη hrel hH hb u‖ ≤
      essSupBound b * Real.sqrt (nlConvSecondMomentConst E δ η γ_diff) * ‖u‖ :=
  (nlConvectCLM E Ω δ η γ_conv γ_diff H b hη hrel hH hb).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (mul_nonneg (essSupBound_nonneg b) (Real.sqrt_nonneg _)) _) u

/-- Explicit $L^2(\Omega)$ operator-norm bound constant for `nlDivProdLp`. -/
def nlDivBoundConst : ℝ :=
  let C_W := (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * essSupBound b
  let V_B := volume.real (Metric.ball (0 : E) δ)
  let V_Ω := volume.real Ω
  Real.sqrt (2 * C_W ^ 2 * V_B ^ 2 + 2 * C_W ^ 2 * V_B * V_Ω) *
    (Real.sqrt (NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff))⁻¹

/-- Definitional formula for `nlDivBoundConst`. -/
lemma nlDivBoundConst_def :
    nlDivBoundConst E Ω δ η γ_diff b =
      Real.sqrt (2 * ((1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 *
        essSupBound b) ^ 2 * (volume.real (Metric.ball (0 : E) δ)) ^ 2 +
        2 * ((1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * essSupBound b) ^ 2 *
        volume.real (Metric.ball (0 : E) δ) * volume.real Ω) *
      (Real.sqrt (NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff))⁻¹ := by rfl

/-- Nonnegativity of `nlDivBoundConst`. -/
lemma nlDivBoundConst_nonneg :
    0 ≤ nlDivBoundConst E Ω δ η γ_diff b :=
  mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

omit [Nontrivial E] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ_diff)] in
private lemma nlDivProd_eq_ball_integral (hH_sub : ∀ z, H z ⊆ Metric.ball z δ)
    (w : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    nlDivProd γ_conv δ H b w.toLp x =
      ∫ y in Metric.ball x δ,
        ⟪(H x).indicator (fun _ ↦ Ω.indicator w.toLp x • b x) y +
            (H y).indicator (fun _ ↦ Ω.indicator w.toLp y • b y) x,
          unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ := by
  have hΩ_meas : MeasurableSet Ω := Fact.out
  rw [nlDivProd_indicator_eq hΩ_meas hH_sub b w hx, nlDivProd_apply, nlDivergence_def]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  have hy1 : y ∉ H x := fun h ↦ hy (hH_sub x h)
  have hy2 : x ∉ H y := fun h ↦ hy (by simpa [Metric.mem_ball, dist_comm] using hH_sub y h)
  simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]

omit [Nontrivial E] [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] in
private lemma nlDivProd_integrand_le (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    {x y : E} {B : ℝ} (hB : 0 ≤ B) (hbx : ‖b x‖ ≤ B) (hby : ‖b y‖ ≤ B)
    (v : NonlocalEnergySpace E Ω δ γ_diff) :
    |⟪(H x).indicator (fun _ ↦ Ω.indicator v.toLp x • b x) y +
        (H y).indicator (fun _ ↦ Ω.indicator v.toLp y • b y) x,
      unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖| ≤
      ((1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * B) *
        (|Ω.indicator v.toLp x| + |Ω.indicator v.toLp y|) := by
  have hδ : 0 < δ := Fact.out
  have hγd : IsNonlocalDiffKernel E γ_diff := Fact.out
  have hK_nn := nonlocalConvKernelScaled_nonneg_of_rel hη hγd hrel (δ := δ) (norm_nonneg (y - x))
  have hK_le := nonlocalConvKernelScaled_le_const hη hγd hrel hδ (norm_nonneg (y - x))
  have hn1 : ‖(H x).indicator (fun _ ↦ Ω.indicator v.toLp x • b x) y‖ ≤
      B * |Ω.indicator v.toLp x| := by
    by_cases hy1 : y ∈ H x
    · rw [Set.indicator_of_mem hy1, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hbx (abs_nonneg _)
    · rw [Set.indicator_of_notMem hy1, norm_zero]; exact mul_nonneg hB (abs_nonneg _)
  have hn2 : ‖(H y).indicator (fun _ ↦ Ω.indicator v.toLp y • b y) x‖ ≤
      B * |Ω.indicator v.toLp y| := by
    by_cases hy2 : x ∈ H y
    · rw [Set.indicator_of_mem hy2, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hby (abs_nonneg _)
    · rw [Set.indicator_of_notMem hy2, norm_zero]; exact mul_nonneg hB (abs_nonneg _)
  have hin : |⟪(H x).indicator (fun _ ↦ Ω.indicator v.toLp x • b x) y +
      (H y).indicator (fun _ ↦ Ω.indicator v.toLp y • b y) x, unitVec (y - x)⟫_ℝ| ≤
      B * (|Ω.indicator v.toLp x| + |Ω.indicator v.toLp y|) :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((norm_add_le _ _).trans (add_le_add hn1 hn2))
      (norm_unitVec_le _) (norm_nonneg _) (add_nonneg (mul_nonneg hB (abs_nonneg _))
        (mul_nonneg hB (abs_nonneg _)))).trans_eq (by ring))
  rw [abs_mul, abs_of_nonneg hK_nn]
  exact (mul_le_mul hin hK_le hK_nn (mul_nonneg hB (add_nonneg (abs_nonneg _)
    (abs_nonneg _)))).trans_eq (by ring)

omit [Nontrivial E] [Fact (Bornology.IsBounded Ω)] in
private lemma nlDivProd_ball_aesm (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume)
    (v : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    AEStronglyMeasurable (fun y : E ↦
      ⟪(H x).indicator (fun _ ↦ Ω.indicator v.toLp x • b x) y +
          (H y).indicator (fun _ ↦ Ω.indicator v.toLp y • b y) x,
        unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖)
      (volume.restrict (Metric.ball x δ)) := by
  obtain ⟨_, hH_meas, hH_dual, _⟩ := isInfluenceRegion_iff.mp hH
  have hΩ_meas : MeasurableSet Ω := Fact.out
  have hδ : 0 < δ := Fact.out
  have hγd : IsNonlocalDiffKernel E γ_diff := Fact.out
  have hμ_ac : volume.restrict (Metric.ball x δ) ≪ volume :=
    Measure.restrict_le_self.absolutelyContinuous
  have h1 : AEStronglyMeasurable ((H x).indicator (fun _ : E ↦ Ω.indicator v.toLp x • b x))
      (volume.restrict (Metric.ball x δ)) :=
    aestronglyMeasurable_const.indicator₀ ((hH_meas x).mono_ac hμ_ac)
  have h2 := AEStronglyMeasurable.indicator₀
    (((indicator_aestronglyMeasurable hΩ_meas v).mono_measure
      (Measure.restrict_mono (ball_subset_extendedDomain hx) le_rfl)).smul
      (hb.aestronglyMeasurable.mono_ac hμ_ac))
    ((hH_dual x).mono_ac hμ_ac)
  simp_rw [show ∀ y, (H y).indicator (fun _ ↦ Ω.indicator v.toLp y • b y) x =
      {y | x ∈ H y}.indicator (fun y ↦ Ω.indicator v.toLp y • b y) y from fun y ↦ by
    by_cases hy : x ∈ H y <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]]
  exact ((h1.add h2).inner (measurable_unitVec.comp
    (continuous_id.sub continuous_const).measurable).aestronglyMeasurable).mul
    ((measurable_nonlocalConvKernelScaled_comp_norm hγd hrel hδ).comp
      (continuous_id.sub continuous_const).measurable).aestronglyMeasurable

omit [Nontrivial E] in
private lemma nlDivProd_ball_integrable (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (v : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    IntegrableOn (fun y : E ↦
      ⟪(H x).indicator (fun _ ↦ Ω.indicator v.toLp x • b x) y +
          (H y).indicator (fun _ ↦ Ω.indicator v.toLp y • b y) x,
        unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖)
      (Metric.ball x δ) volume := by
  have hΩ_meas : MeasurableSet Ω := Fact.out
  have hΩ_bdd : Bornology.IsBounded Ω := Fact.out
  have _ : IsFiniteMeasure (volume.restrict (Metric.ball x δ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let B_max := max ‖b x‖ (essSupBound b)
  let C_max := (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * B_max
  have hdom : Integrable (fun y : E ↦ C_max * (|Ω.indicator v.toLp x| + |Ω.indicator v.toLp y|))
      (volume.restrict (Metric.ball x δ)) :=
    ((integrable_const _).add ((integrable_indicator_toLp hΩ_meas hΩ_bdd v).mono_measure
      (Measure.restrict_mono (ball_subset_extendedDomain hx) le_rfl)).norm).const_mul C_max
  refine Integrable.mono' hdom (nlDivProd_ball_aesm E Ω δ η γ_conv γ_diff H b hrel hH hb v hx) ?_
  filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le
    (ae_norm_le_essSupBound hb)] with y hby
  rw [Real.norm_eq_abs]
  exact nlDivProd_integrand_le E Ω δ η γ_conv γ_diff H b hη hrel
    (le_trans (norm_nonneg _) (le_max_left _ _)) (le_max_left _ _)
    (hby.trans (le_max_right _ _)) v

private lemma nlDivProd_memLp_and_bound (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (v : NonlocalEnergySpace E Ω δ γ_diff) :
    MemLp (nlDivProd γ_conv δ H b v.toLp) 2 (volume.restrict Ω) ∧
      eLpNorm (nlDivProd γ_conv δ H b v.toLp) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal (nlDivBoundConst E Ω δ η γ_diff b * ‖v‖) := by
  obtain ⟨hH_sub, _, _, _⟩ := isInfluenceRegion_iff.mp hH
  have hΩ_meas : MeasurableSet Ω := Fact.out
  have hΩ_bdd : Bornology.IsBounded Ω := Fact.out
  let μ_Ω : Measure E := volume.restrict Ω
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let v₀ := Ω.indicator v.toLp
  obtain ⟨hW1_m, hW2_m, _⟩ := convWeights_meas_and_bdd (Ω := Ω) Fact.out hη Fact.out hrel hH hb
  have hμ_le : μ_Ω.prod μ_ext ≤ μ_ext.prod μ_ext :=
    Measure.prod_mono (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl) le_rfl
  have hv_m := indicator_aestronglyMeasurable hΩ_meas v
  have hv_Ω := hv_m.mono_measure (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)
  have hG_meas : AEStronglyMeasurable (fun z : E × E ↦
      convWeightL γ_conv δ H b z * v₀ z.1 + convWeightR γ_conv δ H b z * v₀ z.2)
      (μ_Ω.prod μ_ext) :=
    ((hW1_m.mono_measure hμ_le).mul
      (hv_Ω.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).add
      ((hW2_m.mono_measure hμ_le).mul
        (hv_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hdiv_ae_eq : nlDivProd γ_conv δ H b v.toLp =ᵐ[μ_Ω] fun x ↦ ∫ y,
      convWeightL γ_conv δ H b (x, y) * v₀ x + convWeightR γ_conv δ H b (x, y) * v₀ y ∂μ_ext := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    rw [nlDivProd_indicator_eq hΩ_meas hH_sub b v hx, nlDivProd_apply, nlDivergence_def]
    let g : E → ℝ := fun y ↦ ⟪(H x).indicator (fun _ ↦ v₀ x • b x) y +
        (H y).indicator (fun _ ↦ v₀ y • b y) x, unitVec (y - x)⟫_ℝ *
      nonlocalConvKernelScaled E γ_conv δ ‖y - x‖
    have hsupport : ∀ y, y ∉ extendedDomain Ω δ → g y = 0 := fun y hy ↦ by
      have hyb : y ∉ Metric.ball x δ := fun h ↦ hy (ball_subset_extendedDomain hx h)
      have hy1 : y ∉ H x := fun h ↦ hyb (hH_sub x h)
      have hy2 : x ∉ H y := fun h ↦ hyb (by simpa [Metric.mem_ball, dist_comm] using hH_sub y h)
      simp [g, Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
    have hcongr : g = fun y ↦ convWeightL γ_conv δ H b (x, y) * v₀ x +
        convWeightR γ_conv δ H b (x, y) * v₀ y := by
      ext y; dsimp only [g]; rw [convWeightL_def, convWeightR_def]
      by_cases h1 : y ∈ H x <;> by_cases h2 : x ∈ H y <;>
        simp only [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, not_false_eq_true,
          inner_add_left, real_inner_smul_left, inner_zero_left, add_zero, zero_add] <;> ring
    rw [← hcongr, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport]
  have hf_meas := hG_meas.integral_prod_right'.congr hdiv_ae_eq.symm
  let C_W := (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * essSupBound b
  let V_B := volume.real (Metric.ball (0 : E) δ)
  let V_Ω := volume.real Ω
  have hpoint : ∀ᵐ x ∂μ_Ω, (nlDivProd γ_conv δ H b v.toLp x) ^ 2 ≤
      2 * C_W ^ 2 * V_B ^ 2 * (v₀ x) ^ 2 + 2 * C_W ^ 2 * V_B * ‖v.toLp‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hΩ_meas,
      Measure.restrict_le_self.absolutelyContinuous.ae_le (ae_norm_le_essSupBound hb)] with
      x hx hbx
    rw [nlDivProd_eq_ball_integral E Ω δ γ_conv γ_diff H b hH_sub v hx]
    let g : E → ℝ := fun y ↦ ⟪(H x).indicator (fun _ ↦ v₀ x • b x) y +
        (H y).indicator (fun _ ↦ v₀ y • b y) x, unitVec (y - x)⟫_ℝ *
      nonlocalConvKernelScaled E γ_conv δ ‖y - x‖
    have hball_meas : volume.real (Metric.ball x δ) = V_B := by
      simp [V_B, measureReal_def, volume_ball_eq_zero_center]
    have _ : IsFiniteMeasure (volume.restrict (Metric.ball x δ)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hv_ball : Integrable (fun y ↦ |v₀ y|) (volume.restrict (Metric.ball x δ)) :=
      ((integrable_indicator_toLp hΩ_meas hΩ_bdd v).mono_measure
        (Measure.restrict_mono (ball_subset_extendedDomain hx) le_rfl)).norm
    have hdom_int : Integrable (fun y ↦ C_W * (|v₀ x| + |v₀ y|))
        (volume.restrict (Metric.ball x δ)) := ((integrable_const _).add hv_ball).const_mul C_W
    have hgb_ae : ∀ᵐ y ∂volume.restrict (Metric.ball x δ), |g y| ≤ C_W * (|v₀ x| + |v₀ y|) := by
      filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le
        (ae_norm_le_essSupBound hb)] with y hby
      exact nlDivProd_integrand_le E Ω δ η γ_conv γ_diff H b hη hrel (essSupBound_nonneg b) hbx
        hby v
    have hg_int := (nlDivProd_ball_integrable E Ω δ η γ_conv γ_diff H b hη hrel hH hb v hx).norm
    have hnorm_le : |∫ y in Metric.ball x δ, g y| ≤
        C_W * (V_B * |v₀ x| + ∫ y in Metric.ball x δ, |v₀ y|) :=
      abs_integral_le_integral_abs.trans ((integral_mono_ae hg_int hdom_int hgb_ae).trans_eq (by
        rw [integral_const_mul, integral_add (integrable_const _) hv_ball, setIntegral_const,
          hball_meas, smul_eq_mul]))
    have hcs_v : (∫ y in Metric.ball x δ, |v₀ y|) ^ 2 ≤ V_B * ‖v.toLp‖ ^ 2 := by
      have hv_sq_ball : Integrable (fun y ↦ |v₀ y| ^ 2) (volume.restrict (Metric.ball x δ)) :=
        ((integrable_indicator_sq_toLp hΩ_meas v).mono_measure
          (Measure.restrict_mono (ball_subset_extendedDomain hx) le_rfl)).congr
          (Filter.Eventually.of_forall fun _ ↦ (sq_abs _).symm)
      have hcs := integral_mul_sq_le (f := fun _ : E ↦ (1 : ℝ)) (g := fun y : E ↦ |v₀ y|)
        (integrable_const _) hv_sq_ball (by simpa only [one_mul] using hv_ball)
      simp only [one_pow, one_mul, setIntegral_const, smul_eq_mul, mul_one, hball_meas] at hcs
      have hle_norm : ∫ y in Metric.ball x δ, |v₀ y| ^ 2 ≤ ‖v.toLp‖ ^ 2 := by
        simp_rw [sq_abs]
        calc ∫ y in Metric.ball x δ, (v₀ y) ^ 2
            ≤ ∫ y in extendedDomain Ω δ, (v₀ y) ^ 2 :=
              setIntegral_mono_set (integrable_indicator_sq_toLp hΩ_meas v)
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                (ball_subset_extendedDomain hx).eventuallySubset
          _ = ‖v.toLp‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              refine integral_congr_ae ((indicator_ae_eq_toLp hΩ_meas v).mono fun y hy ↦ ?_)
              simp [v₀, hy, sq]
      exact hcs.trans (mul_le_mul_of_nonneg_left hle_norm measureReal_nonneg)
    have hsq1 : (∫ y in Metric.ball x δ, g y) ^ 2 ≤
        (C_W * (V_B * |v₀ x| + ∫ y in Metric.ball x δ, |v₀ y|)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
    have h1 : (V_B * |v₀ x| + ∫ y in Metric.ball x δ, |v₀ y|) ^ 2 ≤
        2 * V_B ^ 2 * (v₀ x) ^ 2 + 2 * (∫ y in Metric.ball x δ, |v₀ y|) ^ 2 := by
      nlinarith [sq_abs (v₀ x), sq_nonneg (V_B * |v₀ x| - ∫ y in Metric.ball x δ, |v₀ y|)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg C_W),
      mul_le_mul_of_nonneg_left hcs_v (mul_nonneg zero_le_two (sq_nonneg C_W))]
  have _ : IsFiniteMeasure μ_Ω := isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have hv_sq_Ω : Integrable (fun x ↦ (v₀ x) ^ 2) μ_Ω :=
    (integrable_indicator_sq_toLp hΩ_meas v).mono_measure
      (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)
  have hdom_Ω : Integrable (fun x ↦ 2 * C_W ^ 2 * V_B ^ 2 * (v₀ x) ^ 2 +
      2 * C_W ^ 2 * V_B * ‖v.toLp‖ ^ 2) μ_Ω := (hv_sq_Ω.const_mul _).add (integrable_const _)
  have hsq_int : Integrable (fun x ↦ (nlDivProd γ_conv δ H b v.toLp x) ^ 2) μ_Ω :=
    Integrable.mono' hdom_Ω (hf_meas.pow 2)
      (hpoint.mono fun _ hx ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx)
  have hmem := (memLp_two_iff_integrable_sq hf_meas).mpr hsq_int
  have hint_v₀ : ∫ x in Ω, (v₀ x) ^ 2 ≤ ‖v.toLp‖ ^ 2 := by
    rw [← v.norm_toLp_restrict_Omega_eq]
    refine (integral_congr_ae (Filter.Eventually.mono (ae_mono
      (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl) (indicator_ae_eq_toLp hΩ_meas v))
      fun x hx ↦ by dsimp only [v₀]; rw [hx])).le
  have hint_sq_le : ∫ x in Ω, (nlDivProd γ_conv δ H b v.toLp x) ^ 2 ≤
      (nlDivBoundConst E Ω δ η γ_diff b * ‖v‖) ^ 2 := by
    have h1 := integral_mono_ae hsq_int hdom_Ω hpoint
    rw [integral_add (hv_sq_Ω.const_mul _) (integrable_const _), integral_const_mul,
      setIntegral_const, smul_eq_mul] at h1
    have h2 : 2 * C_W ^ 2 * V_B ^ 2 * (∫ x in Ω, (v₀ x) ^ 2) +
          V_Ω * (2 * C_W ^ 2 * V_B * ‖v.toLp‖ ^ 2) ≤
        (2 * C_W ^ 2 * V_B ^ 2 + 2 * C_W ^ 2 * V_B * V_Ω) * ‖v.toLp‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hint_v₀
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg C_W)) (sq_nonneg V_B))]
    have hP := pow_le_pow_left₀ (norm_nonneg _)
      (NonlocalEnergySpace.norm_toLp_le_poincare E Ω δ γ_diff v) 2
    have hconst_nn : 0 ≤ 2 * C_W ^ 2 * V_B ^ 2 + 2 * C_W ^ 2 * V_B * V_Ω := by positivity
    have h3 : (nlDivBoundConst E Ω δ η γ_diff b * ‖v‖) ^ 2 =
        (2 * C_W ^ 2 * V_B ^ 2 + 2 * C_W ^ 2 * V_B * V_Ω) *
          ((Real.sqrt (NonlocalEnergySpace.nonlocalPoincareConst E Ω δ γ_diff))⁻¹ * ‖v‖) ^ 2 := by
      rw [nlDivBoundConst_def, mul_pow, mul_pow, Real.sq_sqrt hconst_nn]; ring
    rw [h3]
    exact (h1 : _ ≤ 2 * C_W ^ 2 * V_B ^ 2 * (∫ x in Ω, (v₀ x) ^ 2) +
      V_Ω * (2 * C_W ^ 2 * V_B * ‖v.toLp‖ ^ 2)).trans
      (h2.trans (mul_le_mul_of_nonneg_left hP hconst_nn))
  refine ⟨hmem, ?_⟩
  have hnorm_lp : (eLpNorm (nlDivProd γ_conv δ H b v.toLp) 2 μ_Ω).toReal ^ 2 =
      ∫ x in Ω, (nlDivProd γ_conv δ H b v.toLp x) ^ 2 := by
    rw [← Lp.norm_toLp _ hmem, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by
      change (hmem.toLp _) x * (hmem.toLp _) x = _; rw [hx, ← sq])
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal (le_of_sq_le_sq (hnorm_lp.symm ▸ hint_sq_le)
    (mul_nonneg (nlDivBoundConst_nonneg E Ω δ η γ_diff b) (norm_nonneg v)))

omit [Nontrivial E] in
private lemma nlDivProd_linear_ae (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (c₁ c₂ : ℝ) (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    ∀ᵐ x ∂volume.restrict Ω, nlDivProd γ_conv δ H b (c₁ • u + c₂ • v).toLp x =
      c₁ * nlDivProd γ_conv δ H b u.toLp x + c₂ * nlDivProd γ_conv δ H b v.toLp x := by
  obtain ⟨hH_sub, _, _, _⟩ := isInfluenceRegion_iff.mp hH
  have hΩ_meas : MeasurableSet Ω := Fact.out
  filter_upwards [ae_restrict_mem hΩ_meas,
    indicator_toLp_linear_ae E Ω δ γ_diff (subset_extendedDomain Ω δ) c₁ c₂ u v] with x hx hx_ind
  rw [nlDivProd_eq_ball_integral E Ω δ γ_conv γ_diff H b hH_sub (c₁ • u + c₂ • v) hx,
    nlDivProd_eq_ball_integral E Ω δ γ_conv γ_diff H b hH_sub u hx,
    nlDivProd_eq_ball_integral E Ω δ γ_conv γ_diff H b hH_sub v hx]
  have hcongr : (fun y : E ↦
      ⟪(H x).indicator (fun _ ↦ Ω.indicator (c₁ • u + c₂ • v).toLp x • b x) y +
          (H y).indicator (fun _ ↦ Ω.indicator (c₁ • u + c₂ • v).toLp y • b y) x,
        unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖) =ᵐ[
        volume.restrict (Metric.ball x δ)]
      fun y : E ↦
        c₁ * (⟪(H x).indicator (fun _ ↦ Ω.indicator u.toLp x • b x) y +
            (H y).indicator (fun _ ↦ Ω.indicator u.toLp y • b y) x,
          unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖) +
        c₂ * (⟪(H x).indicator (fun _ ↦ Ω.indicator v.toLp x • b x) y +
            (H y).indicator (fun _ ↦ Ω.indicator v.toLp y • b y) x,
          unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖) := by
    filter_upwards [indicator_toLp_linear_ae E Ω δ γ_diff (ball_subset_extendedDomain hx)
      c₁ c₂ u v] with y hy_ind
    rw [hy_ind, hx_ind]
    by_cases h1 : y ∈ H x <;> by_cases h2 : x ∈ H y <;>
      simp only [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, not_false_eq_true,
        add_smul, mul_smul, inner_add_left, real_inner_smul_left, inner_zero_left, add_zero,
        zero_add] <;> ring
  rw [setIntegral_congr_ae Metric.isOpen_ball.measurableSet
    ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hcongr),
    integral_add ((nlDivProd_ball_integrable E Ω δ η γ_conv γ_diff H b hη hrel hH hb u hx)
      |>.const_mul c₁)
      ((nlDivProd_ball_integrable E Ω δ η γ_conv γ_diff H b hη hrel hH hb v hx).const_mul c₂),
    integral_const_mul, integral_const_mul]

/-- Continuous linear map lifting $v \mapsto \mathcal{D}_\delta(\mathbf{b} v)$ from
$S_\delta(\Omega)$ into $L^2(\Omega)$. -/
def nlDivProdLp (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) :
    NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        (nlDivProd_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb v).1.toLp _
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        have hmem (w) := (nlDivProd_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb w).1
        filter_upwards [(hmem u).coeFn_toLp, (hmem v).coeFn_toLp, (hmem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          nlDivProd_linear_ae E Ω δ η γ_conv γ_diff H b hη hrel hH hb 1 1 u v]
          with x hx1 hx2 hx12 hlp hlin
        rw [one_smul, one_smul, one_mul, one_mul] at hlin
        rw [hx12, hlin, hlp, Pi.add_apply, hx1, hx2]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        have hmem (w) := (nlDivProd_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb w).1
        filter_upwards [(hmem u).coeFn_toLp, (hmem (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem u).toLp _),
          nlDivProd_linear_ae E Ω δ η γ_conv γ_diff H b hη hrel hH hb c 0 u u]
          with x hx1 hxcu hlp hlin
        rw [zero_smul, add_zero, zero_mul, add_zero] at hlin
        rw [RingHom.id_apply, hxcu, hlin, hlp, Pi.smul_apply, smul_eq_mul, hx1] }
    (nlDivBoundConst E Ω δ η γ_diff b)
    (fun v ↦ by
      have h := nlDivProd_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb v
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp _ h.1]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2).trans_eq (ENNReal.toReal_ofReal
        (mul_nonneg (nlDivBoundConst_nonneg E Ω δ η γ_diff b) (norm_nonneg v))))

/-- Almost-everywhere agreement of `nlDivProdLp` with `nlDivProd` on `Ω`. -/
theorem nlDivProdLp_ae (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (v : NonlocalEnergySpace E Ω δ γ_diff) :
    nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hH hb v =ᵐ[volume.restrict Ω]
      nlDivProd γ_conv δ H b v.toLp :=
  (nlDivProd_memLp_and_bound E Ω δ η γ_conv γ_diff H b hη hrel hH hb v).1.coeFn_toLp

/-- Operator-norm bound on `nlDivProdLp`. -/
theorem norm_nlDivProdLp_le (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) (hH : IsInfluenceRegion δ H)
    (hb : MemLp b ⊤ volume) (v : NonlocalEnergySpace E Ω δ γ_diff) :
    ‖nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hH hb v‖ ≤
      nlDivBoundConst E Ω δ η γ_diff b * ‖v‖ :=
  (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hH hb).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (nlDivBoundConst_nonneg E Ω δ η γ_diff b) _) v

end ContinuousLifts

end Papers.arxiv_2107_07080

end
