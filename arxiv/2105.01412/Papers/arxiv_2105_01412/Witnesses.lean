module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2105_01412.BootstrapConsistency
public import Papers.arxiv_2105_01412.ContinuitySets
public import Papers.arxiv_2105_01412.ContinuousOperatorEstimator
public import Papers.arxiv_2105_01412.ContinuousOperatorGauss
public import Papers.arxiv_2105_01412.GaussianConsistency
public import Papers.arxiv_2105_01412.GaussianCrossings
public import Papers.arxiv_2105_01412.HilbertOperatorConsistency
public import Papers.arxiv_2105_01412.Model
public import Papers.arxiv_2105_01412.OperatorEstimator
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Joint End-to-End Non-Vacuity Witnesses (`arXiv:2105.01412v1`)

Constructs non-degenerate end-to-end joint witnesses on both `ℓ²(ℕ, ℝ)` and `C(unitInterval, ℝ)`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `witness_hilbert_end_to_end` on `H₁ = H₂ = lp (fun _ : ℕ ↦ ℝ) 2`, simultaneously exercising
   `RegressionModel`, `IsErrorIndep`, `HilbertSetting`, `SampleEstimator`, `PredictionConsistency`
   (`p:main1`), `HilbertGaussConsistency` (`p:main2`), `tendstoInMeasure_hatPB` (`t:main1`), and
   `tendstoInMeasure_hatPGaussHilbert` (`t:main2`, Hilbert case).
2. `witness_continuous_end_to_end` on `H₁ = lp (fun _ : ℕ ↦ ℝ) 2`, `H₂ = C(unitInterval, ℝ)`,
   simultaneously exercising `ContinuousSetting`, `PredictionConsistency` (`p:mainc1`),
   `ContinuousGaussConsistency` (`p:mainc2`), `tendstoInMeasure_hatPB` (`t:main1`),
   `tendstoInMeasure_hatPGaussC` (`t:main2`, `C[0, 1]` case), and
   `measure_volume_eq_alpha_eq_zero` (`gauss-lemm`(i)).
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology Metric Set InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

public section

section WitnessHelpers

private noncomputable def stdGauss : Measure ℝ := ProbabilityTheory.gaussianReal 0 1

private instance isProbabilityMeasure_stdGauss : IsProbabilityMeasure stdGauss := by
  dsimp only [stdGauss]; infer_instance

private instance isGaussian_stdGauss : IsGaussian stdGauss := by
  dsimp only [stdGauss]; infer_instance

private lemma hasLaw_eval_infinitePi_stdGauss {ι : Type*} (i : ι) :
    HasLaw (fun ω : ι → ℝ ↦ ω i) stdGauss (Measure.infinitePi fun _ : ι ↦ stdGauss) :=
  ⟨(measurable_pi_apply i).aemeasurable,
    Measure.infinitePi_map_eval (μ := fun _ : ι ↦ stdGauss) i⟩

private lemma integral_of_hasLaw_stdGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X stdGauss P) : ∫ ω, X ω ∂P = 0 := by
  have h := integral_map hX.aemeasurable aestronglyMeasurable_id
  rw [hX.map_eq] at h; simpa [stdGauss] using h.symm

private lemma var_of_hasLaw_stdGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X stdGauss P) : Var[X; P] = 1 := by
  have hv := variance_map (μ := P) aemeasurable_id hX.aemeasurable
  rw [hX.map_eq] at hv; dsimp only [stdGauss] at hv
  rw [variance_id_gaussianReal] at hv; simpa using hv.symm

private lemma integral_sq_of_hasLaw_stdGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X stdGauss P) :
    ∫ ω, X ω ^ 2 ∂P = 1 := by
  have hv1 := var_of_hasLaw_stdGauss hX
  rw [variance_eq_sub hX.hasGaussianLaw.memLp_two, integral_of_hasLaw_stdGauss hX,
    zero_pow two_ne_zero, sub_zero] at hv1
  simpa only [Pi.pow_apply] using hv1

private lemma var_const_mul_of_hasLaw_stdGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X stdGauss P) (c : ℝ) :
    Var[fun ω ↦ c * X ω; P] = c ^ 2 := by
  have h := ProbabilityTheory.gaussianReal_const_mul hX c
  have hv := variance_map (μ := P) aemeasurable_id h.aemeasurable
  rw [h.map_eq, variance_id_gaussianReal] at hv
  simpa [stdGauss] using hv.symm

private lemma indepFun_pullback {Ω Ω' E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν)
    {X : Ω' → E} {Y : Ω' → F} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y ν) : IndepFun (X ∘ φ) (Y ∘ φ) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hXY ⊢
  intro s t hs ht
  have h1 : (X ∘ φ) ⁻¹' s ∩ (Y ∘ φ) ⁻¹' t = φ ⁻¹' (X ⁻¹' s ∩ Y ⁻¹' t) := rfl
  have h2 : (X ∘ φ) ⁻¹' s = φ ⁻¹' (X ⁻¹' s) := rfl
  have h3 : (Y ∘ φ) ⁻¹' t = φ ⁻¹' (Y ⁻¹' t) := rfl
  rw [h1, h2, h3, hφ.measure_preimage ((hX hs).inter (hY ht)).nullMeasurableSet,
    hφ.measure_preimage (hX hs).nullMeasurableSet, hφ.measure_preimage (hY ht).nullMeasurableSet]
  exact hXY s t hs ht

private lemma iIndepFun_pullback {Ω Ω' ι E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν)
    {X : ι → Ω' → E} (hX : ∀ i, Measurable (X i)) (hXi : iIndepFun X ν) :
    iIndepFun (fun i ↦ X i ∘ φ) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hXi ⊢
  intro s sets hsets
  have h1 : ⋂ i ∈ s, (X i ∘ φ) ⁻¹' sets i = φ ⁻¹' (⋂ i ∈ s, X i ⁻¹' sets i) := by ext ω; simp
  have hm : MeasurableSet (⋂ i ∈ s, X i ⁻¹' sets i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi ↦ hX i (hsets i hi)
  rw [h1, hφ.measure_preimage hm.nullMeasurableSet, hXi s hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact (hφ.measure_preimage (hX i (hsets i hi)).nullMeasurableSet).symm

private lemma indepFun_fst_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂) (P₁.prod P₂) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  simp [Measure.map_fst_prod, Measure.map_snd_prod]

private lemma indep_comap_fst_of_snd {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {g : Ω₂ → E} (hg : Measurable g) :
    Indep (MeasurableSpace.comap (Prod.fst : Ω₁ × Ω₂ → Ω₁) inferInstance)
      (MeasurableSpace.comap (fun p : Ω₁ × Ω₂ ↦ g p.2) inferInstance) (P₁.prod P₂) :=
  (indepFun_fst_snd_prod P₁ P₂).comp measurable_id hg

private lemma measurable_hatRho_uncurry_of_subSigma
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (mS : MeasurableSpace Ω) (ω₀ : Ω)
    {ρ : H₁ → H₂} (hρ : Measurable ρ)
    {X : ℤ → Ω → H₁} (hX : ∀ k, Measurable[mS] (X k)) (hX0 : ∀ k, X k ω₀ = 0)
    {ε : ℤ → Ω → H₂} (hε : ∀ k, Measurable[mS] (ε k)) (hε0 : ∀ k, ε k ω₀ = 0)
    (m : ℕ → ℝ) (n : ℕ) :
    @Measurable (Ω × H₁) H₂ (@Prod.instMeasurableSpace Ω H₁ mS _) _
      (Function.uncurry (fun ω x ↦ hatRho X (fun k ω ↦ ρ (X k ω) + ε k ω) m n ω x)) := by
  let _ : MeasurableSpace Ω := mS
  let P₀ : Measure Ω := Measure.dirac ω₀
  have hmap_X : ∀ k : ℤ, P₀.map (X k) = Measure.dirac (0 : H₁) := fun k ↦ by
    rw [Measure.map_dirac' (hX k) ω₀, hX0 k]
  have hmap_ε : ∀ k : ℤ, P₀.map (ε k) = Measure.dirac (0 : H₂) := fun k ↦ by
    rw [Measure.map_dirac' (hε k) ω₀, hε0 k]
  let M₀ : RegressionModel P₀ (H₁ := H₁) (H₂ := H₂) :=
    { ρ := ρ, X := X, ε := ε, Xstar := fun _ ↦ 0, εstar := fun _ ↦ 0
      measurable_ρ := hρ, measurable_X := hX, measurable_ε := hε
      measurable_Xstar := measurable_const, measurable_εstar := measurable_const
      stationary_X := fun k ↦
        ⟨(hX k).aemeasurable, measurable_const.aemeasurable, by
          rw [hmap_X k, Measure.map_const, measure_univ, one_smul]⟩
      iid_ε := by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro s sets hsets
        have hmeas_inter : MeasurableSet (⋂ i ∈ s, ε i ⁻¹' sets i) :=
          MeasurableSet.biInter s.countable_toSet fun i hi ↦ hε i (hsets i hi)
        rw [Measure.dirac_apply' ω₀ hmeas_inter]
        have hprod : ∀ i ∈ s, P₀ (ε i ⁻¹' sets i) =
            Set.indicator (ε i ⁻¹' sets i) (fun _ ↦ (1 : ℝ≥0∞)) ω₀ := fun i hi ↦
          Measure.dirac_apply' ω₀ (hε i (hsets i hi))
        rw [Finset.prod_congr rfl hprod]
        by_cases h : ∀ i ∈ s, ω₀ ∈ ε i ⁻¹' sets i
        · rw [Set.indicator_of_mem (Set.mem_iInter₂.mpr h),
            Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (h i hi) _]
          exact Pi.one_apply ω₀
        · push Not at h
          obtain ⟨i₀, hi₀, hnot⟩ := h
          rw [Set.indicator_of_notMem (fun hm ↦ hnot (Set.mem_iInter₂.mp hm i₀ hi₀)),
            Finset.prod_eq_zero hi₀ (Set.indicator_of_notMem hnot _)]
      identDistrib_ε := fun k ↦
        ⟨(hε k).aemeasurable, measurable_const.aemeasurable, by
          rw [hmap_ε k, Measure.map_const, measure_univ, one_smul]⟩
      indep_Xstar_εstar := indepFun_const_left 0 (fun _ ↦ (0 : H₂))
      indep_Xstar_ε := indepFun_const_left 0 (fun ω k ↦ ε k ω) }
  have hY : M₀.Y = fun k ω ↦ ρ (X k ω) + ε k ω := funext fun k ↦ funext fun ω ↦ M₀.Y_apply k ω
  simpa only [hY] using (measurable_hatRho_uncurry M₀ m n).mono
    (MeasurableSpace.prod_mono (sampleSigma_hatRho_le M₀ n) le_rfl) le_rfl

private lemma bandwidth_tendsto_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop

private lemma bandwidth_div_sqrt_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  refine hneg.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (Nat.cast_pos.mpr hn)]; norm_num

private noncomputable def e0L2 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)

private lemma norm_e0L2 : ‖e0L2‖ = 1 := by
  simp [e0L2, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private lemma e0L2_ne_zero : e0L2 ≠ 0 := by
  intro h; have := norm_e0L2; rw [h, norm_zero] at this; exact zero_ne_one this

private lemma isLpMApproximable_e0L2 :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    ProbabilityTheory.IsLpMApproximable (fun z : ℕ → ℝ ↦ z 0 • e0L2) stdGauss 4 := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  rw [ProbabilityTheory.isLpMApproximable_iff]
  let scaleL : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e0L2
  have hm0 : MemLp (causalFunProcess (fun z : ℕ → ℝ ↦ z 0 • e0L2) 0) 4
      (Measure.infinitePi fun _ : ℤ ↦ stdGauss) := by
    rw [show causalFunProcess (fun z : ℕ → ℝ ↦ z 0 • e0L2) 0 =
          scaleL ∘ (fun ω : ℤ → ℝ ↦ ω 0) by ext ω; simp [causalFunProcess_apply, scaleL]]
    exact scaleL.comp_memLp' ((hasLaw_eval_infinitePi_stdGauss (0 : ℤ)).hasGaussianLaw.memLp
      ENNReal.coe_ne_top)
  refine ⟨hm0, ?_⟩
  have hvanish : ∀ m : ℕ, m ≠ 0 →
      eLpNorm (fun z : (ℤ → ℝ) × (ℤ → ℝ) ↦
        causalFunProcess (fun w : ℕ → ℝ ↦ w 0 • e0L2) 0 z.1 -
          coupledApprox (fun w : ℕ → ℝ ↦ w 0 • e0L2) m 0 z) 4
        ((Measure.infinitePi fun _ : ℤ ↦ stdGauss).prod
          (Measure.infinitePi fun _ : ℤ ↦ stdGauss)) = 0 := fun m hm ↦ by
    have hpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [show (fun z : (ℤ → ℝ) × (ℤ → ℝ) ↦
          causalFunProcess (fun w : ℕ → ℝ ↦ w 0 • e0L2) 0 z.1 -
            coupledApprox (fun w : ℕ → ℝ ↦ w 0 • e0L2) m 0 z) = 0 by
        ext z; simp [causalFunProcess_apply, coupledApprox_apply, hpos], eLpNorm_zero]
  rw [tsum_eq_single 0 hvanish]
  have h1 := hm0.comp_measurePreserving (μ := (Measure.infinitePi fun _ : ℤ ↦ stdGauss).prod
    (Measure.infinitePi fun _ : ℤ ↦ stdGauss)) MeasureTheory.measurePreserving_fst
  have h2 := hm0.comp_measurePreserving (μ := (Measure.infinitePi fun _ : ℤ ↦ stdGauss).prod
    (Measure.infinitePi fun _ : ℤ ↦ stdGauss)) MeasureTheory.measurePreserving_snd
  rw [show (fun z : (ℤ → ℝ) × (ℤ → ℝ) ↦
        causalFunProcess (fun w : ℕ → ℝ ↦ w 0 • e0L2) 0 z.1 -
          coupledApprox (fun w : ℕ → ℝ ↦ w 0 • e0L2) 0 0 z) =
      causalFunProcess (fun z : ℕ → ℝ ↦ z 0 • e0L2) 0 ∘ Prod.fst -
        causalFunProcess (fun z : ℕ → ℝ ↦ z 0 • e0L2) 0 ∘ Prod.snd by
      ext z; simp]
  exact (h1.sub h2).eLpNorm_lt_top

private noncomputable def cosPath : C(unitInterval, ℝ) :=
  ⟨fun t ↦ Real.cos (t : ℝ), Real.continuous_cos.comp continuous_subtype_val⟩

private noncomputable def sinPath : C(unitInterval, ℝ) :=
  ⟨fun t ↦ Real.sin (t : ℝ), Real.continuous_sin.comp continuous_subtype_val⟩

private lemma cosPath_ne_zero : cosPath ≠ 0 := by
  intro h; have h0 := congrArg (fun f : C(unitInterval, ℝ) ↦ f 0) h; simp [cosPath] at h0

private lemma integral_cosPath_pos : 0 < ∫ t : unitInterval, cosPath t := by
  have hcos1_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hle : ∀ t : unitInterval, Real.cos 1 ≤ cosPath t := fun t ↦
    Real.antitoneOn_cos ⟨t.2.1, by linarith [t.2.2, Real.pi_gt_three]⟩
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ t.2.2
  have hmono : ∫ _t : unitInterval, Real.cos 1 ≤ ∫ t : unitInterval, cosPath t :=
    integral_mono (integrable_const _)
      (cosPath.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hle
  rw [integral_const, probReal_univ, one_smul] at hmono
  linarith

end WitnessHelpers

section HilbertWitness

/-- **End-to-end joint non-vacuity witness on `H₁ = H₂ = ℓ²(ℕ, ℝ)`:**
instantiates `RegressionModel`, `IsErrorIndep`, `HilbertSetting`, `SampleEstimator`,
`PredictionConsistency` (`p:main1`), `HilbertGaussConsistency` (`p:main2`),
`tendstoInMeasure_hatPB` (`t:main1`), and `tendstoInMeasure_hatPGaussHilbert` (`t:main2`, Hilbert
case) jointly on a non-degenerate `ℓ²(ℕ, ℝ)` model with nonzero Hilbert–Schmidt operator
`ρOp = rankOne ℝ e₀ e₀` and non-degenerate Gaussian covariate and error processes. -/
theorem witness_hilbert_end_to_end :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    let _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
    let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
      lp.separableSpace (by norm_num)
    let _ : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
    let _ : PolishSpace (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
    let _ : StandardBorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : RegressionModel P (H₁ := lp (fun _ : ℕ ↦ ℝ) 2) (H₂ := lp (fun _ : ℕ ↦ ℝ) 2))
      (hs : HilbertSetting P (ProbabilityTheory.gaussianReal 0 1) M)
      (E : SampleEstimator P M) (A : Set (lp (fun _ : ℕ ↦ ℝ) 2)),
      hs.ρOp ≠ 0 ∧
      hs.ρOp.IsHilbertSchmidt ∧
      IsGaussian (P.map M.εstar) ∧
      ∫ ω, M.εstar ω ∂P = 0 ∧
      0 < ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P ∧
      PredictionConsistency P M.ρ E.ρHat M.X M.Xstar ∧
      HilbertGaussConsistency P M.ρ E.ρHat M.X ∧
      MeasurableSet A ∧
      P {ω | M.Ystar ω ∈ frontier A} = 0 ∧
      TendstoInMeasure P (fun n ω ↦ hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω)) atTop
        (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) ∧
      TendstoInMeasure P (fun n ω ↦ hatPGaussHilbert E.ρHat M.X M.Y n ω A (M.Xstar ω)) atTop
        (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  let _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  let _ : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  let _ : PolishSpace (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  let _ : StandardBorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  let Ω₁ := (ℤ ⊕ ℤ) → ℝ
  let Ω₂ := Fin 2 → ℝ
  let Ω := Ω₁ × Ω₂
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℤ ⊕ ℤ ↦ stdGauss
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ : Fin 2 ↦ stdGauss
  let P : Measure Ω := P₁.prod P₂
  let scaleL : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e0L2
  have hm_scale : Measurable scaleL := scaleL.continuous.measurable
  let ρOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    InnerProductSpace.rankOne ℝ e0L2 e0L2
  let X : ℤ → Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ω ↦ scaleL (ω.1 (Sum.inl k))
  let ε : ℤ → Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ω ↦ scaleL (ω.1 (Sum.inr k))
  let Xstar : Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun ω ↦ scaleL (ω.2 0)
  let εstar : Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun ω ↦ scaleL (ω.2 1)
  have hm_X : ∀ k : ℤ, Measurable (X k) :=
    fun k ↦ hm_scale.comp ((measurable_pi_apply (Sum.inl k)).comp measurable_fst)
  have hm_ε : ∀ k : ℤ, Measurable (ε k) :=
    fun k ↦ hm_scale.comp ((measurable_pi_apply (Sum.inr k)).comp measurable_fst)
  have hm_Xstar : Measurable Xstar :=
    hm_scale.comp ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd)
  have hm_εstar : Measurable εstar :=
    hm_scale.comp ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)
  have hlaw_fst : ∀ i : ℤ ⊕ ℤ, HasLaw (fun ω : Ω ↦ ω.1 i) stdGauss P := fun i ↦
    ⟨((measurable_pi_apply i).comp measurable_fst).aemeasurable, by
      rw [show (fun ω : Ω ↦ ω.1 i) = (fun x : Ω₁ ↦ x i) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval (μ := fun _ : ℤ ⊕ ℤ ↦ stdGauss) i]⟩
  have hlaw_snd : ∀ i : Fin 2, HasLaw (fun ω : Ω ↦ ω.2 i) stdGauss P := fun i ↦
    ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable, by
      rw [show (fun ω : Ω ↦ ω.2 i) = (fun y : Ω₂ ↦ y i) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval (μ := fun _ : Fin 2 ↦ stdGauss) i]⟩
  let M : RegressionModel P (H₁ := lp (fun _ : ℕ ↦ ℝ) 2) (H₂ := lp (fun _ : ℕ ↦ ℝ) 2) :=
    { ρ := ρOp, X := X, ε := ε, Xstar := Xstar, εstar := εstar
      measurable_ρ := ρOp.continuous.measurable, measurable_X := hm_X, measurable_ε := hm_ε
      measurable_Xstar := hm_Xstar, measurable_εstar := hm_εstar
      stationary_X := fun k ↦ ⟨(hm_X k).aemeasurable, hm_Xstar.aemeasurable, by
        rw [show X k = scaleL ∘ (fun ω : Ω ↦ ω.1 (Sum.inl k)) from rfl,
          show Xstar = scaleL ∘ (fun ω : Ω ↦ ω.2 0) from rfl,
          ← Measure.map_map hm_scale ((measurable_pi_apply _).comp measurable_fst),
          ← Measure.map_map hm_scale ((measurable_pi_apply _).comp measurable_snd),
          (hlaw_fst (Sum.inl k)).map_eq, (hlaw_snd 0).map_eq]⟩
      iid_ε := iIndepFun_pullback MeasureTheory.measurePreserving_fst
        (fun k ↦ hm_scale.comp (measurable_pi_apply (Sum.inr k)))
        (((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ⊕ ℤ ↦ stdGauss)).precomp
          Sum.inr_injective).comp (fun _ ↦ scaleL) (fun _ ↦ hm_scale))
      identDistrib_ε := fun k ↦ ⟨(hm_ε k).aemeasurable, hm_εstar.aemeasurable, by
        rw [show ε k = scaleL ∘ (fun ω : Ω ↦ ω.1 (Sum.inr k)) from rfl,
          show εstar = scaleL ∘ (fun ω : Ω ↦ ω.2 1) from rfl,
          ← Measure.map_map hm_scale ((measurable_pi_apply _).comp measurable_fst),
          ← Measure.map_map hm_scale ((measurable_pi_apply _).comp measurable_snd),
          (hlaw_fst (Sum.inr k)).map_eq, (hlaw_snd 1).map_eq]⟩
      indep_Xstar_εstar := indepFun_pullback MeasureTheory.measurePreserving_snd
        (hm_scale.comp (measurable_pi_apply 0)) (hm_scale.comp (measurable_pi_apply 1))
        (((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin 2 ↦ stdGauss)).indepFun
          (by decide : (0 : Fin 2) ≠ 1)).comp hm_scale hm_scale)
      indep_Xstar_ε := (indepFun_fst_snd_prod P₁ P₂).symm.comp
        (hm_scale.comp (measurable_pi_apply (0 : Fin 2)))
        (measurable_pi_iff.mpr fun k ↦ hm_scale.comp (measurable_pi_apply (Sum.inr k))) }
  have herrInd : IsErrorIndep M := by
    rw [isErrorIndep_iff]
    refine ⟨fun k ↦ ⟨(hlaw_fst (Sum.inr k)).hasGaussianLaw.integrable.smul_const e0L2, ?_⟩,
      fun k ↦ ?_⟩
    · change ∫ ω, ω.1 (Sum.inr k) • e0L2 ∂P = 0
      rw [integral_smul_const, integral_of_hasLaw_stdGauss (hlaw_fst (Sum.inr k)), zero_smul]
    · let S : Set (ℤ ⊕ ℤ) := {Sum.inr k}
      let T : Set (ℤ ⊕ ℤ) := Set.range Sum.inl ∪ {x : ℤ ⊕ ℤ | ∃ i : ℤ, i < k ∧ x = Sum.inr i}
      have hdisj : Disjoint S T := by
        rw [Set.disjoint_left]; rintro _ rfl (⟨j, hj⟩ | ⟨i, hik, hi⟩)
        · cases hj
        · have := Sum.inr.inj hi; omega
      have hm1 : Measurable (fun f : S → ℝ ↦ scaleL (f ⟨Sum.inr k, rfl⟩)) :=
        hm_scale.comp (measurable_pi_apply _)
      have hm2 : Measurable (fun f : T → ℝ ↦
          (fun j : {j : ℤ // j ≤ k} ↦ scaleL (f ⟨Sum.inl j.1, Or.inl ⟨j.1, rfl⟩⟩),
           fun i : {i : ℤ // i < k} ↦ scaleL (f ⟨Sum.inr i.1, Or.inr ⟨i.1, i.2, rfl⟩⟩))) :=
        (measurable_pi_iff.mpr fun j ↦ hm_scale.comp (measurable_pi_apply _)).prodMk
          (measurable_pi_iff.mpr fun i ↦ hm_scale.comp (measurable_pi_apply _))
      exact indepFun_pullback MeasureTheory.measurePreserving_fst
        (hm1.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1))
        (hm2.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1))
        ((TauCeti.Probability.indepFun_domRestrict_infinitePi
          (fun _ : ℤ ⊕ ℤ ↦ stdGauss) hdisj).comp hm1 hm2)
  let fX : (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2 := fun z ↦ z 0 • e0L2
  have hm_fX : Measurable fX := hm_scale.comp (measurable_pi_apply 0)
  have hmap_X_eq : P.map (fun ω (k : ℤ) ↦ M.X k ω) =
      (Measure.infinitePi fun _ : ℤ ↦ stdGauss).map (fun z (k : ℤ) ↦ causalFunProcess fX k z) := by
    have hmap_inl : P.map (fun ω (k : ℤ) ↦ ω.1 (Sum.inl k)) =
        Measure.infinitePi fun _ : ℤ ↦ stdGauss := by
      rw [show (fun ω (k : ℤ) ↦ ω.1 (Sum.inl k)) =
            (fun (x : Ω₁) (k : ℤ) ↦ x (Sum.inl k)) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Sum.inl k))
          measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul,
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ⊕ ℤ ↦ stdGauss) Sum.inl_injective]
    rw [show (fun ω (k : ℤ) ↦ M.X k ω) =
          (fun z (k : ℤ) ↦ causalFunProcess fX k z) ∘ (fun ω (k : ℤ) ↦ ω.1 (Sum.inl k)) by
        ext ω k; simp [M, X, scaleL, fX, causalFunProcess_apply],
      ← Measure.map_map (measurable_pi_iff.mpr fun k ↦ measurable_causalFunProcess hm_fX k)
        (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (Sum.inl k)).comp measurable_fst),
      hmap_inl]
  have hmean_εstar : ∫ ω, M.εstar ω ∂P = 0 := by
    change ∫ ω, ω.2 1 • e0L2 ∂P = 0
    rw [integral_smul_const, integral_of_hasLaw_stdGauss (hlaw_snd 1), zero_smul]
  let hs : HilbertSetting P stdGauss M :=
    { ρOp := ρOp, hρ := rfl, fX := fX, measurable_fX := hm_fX, l4_mApprox := isLpMApproximable_e0L2
      map_X_eq := hmap_X_eq
      mean_Xstar := by
        change ∫ ω, ω.2 0 • e0L2 ∂P = 0
        rw [integral_smul_const, integral_of_hasLaw_stdGauss (hlaw_snd 0), zero_smul]
      memLp_εstar_four := scaleL.comp_memLp' ((hlaw_snd 1).hasGaussianLaw.memLp (by norm_num))
      errorIndep := herrInd }
  let m : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
  have hpi : ∀ i : ℤ ⊕ ℤ, Measurable (fun f : Ω₁ ↦ f i) := measurable_pi_apply
  have hmFst_X : ∀ k : ℤ,
      @Measurable _ _ (MeasurableSpace.comap Prod.fst inferInstance) _ (M.X k) := fun k ↦
    (hm_scale.comp (hpi (Sum.inl k))).comp (comap_measurable (Prod.fst : Ω → Ω₁))
  have hmFst_ε : ∀ k : ℤ,
      @Measurable _ _ (MeasurableSpace.comap Prod.fst inferInstance) _ (M.ε k) := fun k ↦
    (hm_scale.comp (hpi (Sum.inr k))).comp (comap_measurable (Prod.fst : Ω → Ω₁))
  have hMY : M.Y = fun k ω ↦ M.ρ (M.X k ω) + M.ε k ω :=
    funext fun k ↦ funext fun ω ↦ M.Y_apply k ω
  let E : SampleEstimator P M :=
    { sampleSigma := fun _ ↦ MeasurableSpace.comap Prod.fst inferInstance
      sampleSigma_le := fun _ ↦ measurable_fst.comap_le
      ρHat := fun n ω x ↦ hatRho M.X M.Y m n ω x
      measurable_ρHat_uncurry := fun n ↦ by
        simpa only [hMY] using measurable_hatRho_uncurry_of_subSigma
          (MeasurableSpace.comap Prod.fst inferInstance) (fun _ ↦ 0, fun _ ↦ 0) M.measurable_ρ
          hmFst_X (fun _ ↦ by simp [M, X]) hmFst_ε (fun _ ↦ by simp [M, ε]) m n
      measurable_X_sample := fun _ k _ ↦ hmFst_X (k : ℤ)
      measurable_ε_sample := fun _ k _ ↦ hmFst_ε (k : ℤ)
      indep_sample_Xstar := fun _ ↦
        indep_comap_fst_of_snd P₁ P₂ (hm_scale.comp (measurable_pi_apply (0 : Fin 2)))
      indep_sample_εstar := fun _ ↦
        indep_comap_fst_of_snd P₁ P₂ (hm_scale.comp (measurable_pi_apply (1 : Fin 2))) }
  have hρ_ne : hs.ρOp ≠ 0 := fun h ↦ e0L2_ne_zero <| by
    have he := congrArg (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦ T e0L2) h
    have he1 : hs.ρOp e0L2 = e0L2 := by
      simp [hs, ρOp, InnerProductSpace.rankOne_apply, norm_e0L2]
    rwa [he1, zero_apply] at he
  have hρ_hs : hs.ρOp.IsHilbertSchmidt := isHilbertSchmidt_rankOne e0L2 e0L2
  have hgauss_εstar : IsGaussian (P.map M.εstar) := by
    rw [show P.map M.εstar = (P.map fun ω : Ω ↦ ω.2 1).map scaleL by
        rw [Measure.map_map hm_scale ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)]; rfl,
      (hlaw_snd 1).map_eq]
    exact ProbabilityTheory.isGaussian_map scaleL
  have hXstar_pos : 0 < ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P := by
    rw [show (fun ω : Ω ↦ ‖M.Xstar ω‖ ^ 2) = fun ω : Ω ↦ (ω.2 0) ^ 2 by
        ext ω; change ‖ω.2 0 • e0L2‖ ^ 2 = (ω.2 0) ^ 2
        rw [norm_smul, norm_e0L2, mul_one, Real.norm_eq_abs, sq_abs],
      integral_sq_of_hasLaw_stdGauss (hlaw_snd 0)]
    exact zero_lt_one
  have hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar :=
    predictionConsistency_hatRho_hilbert hs bandwidth_tendsto_atTop bandwidth_div_sqrt_tendsto_zero
  have hgauss_cons : HilbertGaussConsistency P M.ρ E.ρHat M.X :=
    hilbertGaussConsistency_hatRho hs hρ_hs bandwidth_tendsto_atTop bandwidth_div_sqrt_tendsto_zero
  let A : Set (lp (fun _ : ℕ ↦ ℝ) 2) := contrastSet e0L2 0
  have hA_meas : MeasurableSet A := by
    rw [show A = (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ⟪y, e0L2⟫_ℝ) ⁻¹' Set.Ioi (0 : ℝ) by
      ext y; simp [A, mem_contrastSet_iff]]
    exact (isOpen_Ioi.preimage (continuous_id.inner continuous_const)).measurableSet
  have hfront_null : P {ω | M.Ystar ω ∈ frontier A} = 0 := by
    rw [frontier_contrastSet e0L2_ne_zero 0]
    have hinner : ∀ ω : Ω, ⟪M.Ystar ω, e0L2⟫_ℝ = ω.2 0 + ω.2 1 := fun ω ↦ by
      simp only [RegressionModel.Ystar_apply, M, ρOp, Xstar, εstar, scaleL,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_e0L2, one_pow, mul_one]
    rw [show {ω : Ω | M.Ystar ω ∈ {y : lp (fun _ : ℕ ↦ ℝ) 2 | ⟪y, e0L2⟫_ℝ = 0}} =
        {ω : Ω | ω.2 0 + ω.2 1 = 0} by ext ω; simp only [Set.mem_ofPred_eq, hinner ω]]
    have hind01 : IndepFun (fun ω : Ω ↦ ω.2 0) (fun ω : Ω ↦ ω.2 1) P :=
      indepFun_pullback MeasureTheory.measurePreserving_snd
        (measurable_pi_apply 0) (measurable_pi_apply 1)
        ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin 2 ↦ stdGauss)).indepFun
          (by decide : (0 : Fin 2) ≠ 1))
    have hvar_pos : 0 < Var[fun ω : Ω ↦ ω.2 0 + ω.2 1; P] := by
      change 0 < Var[(fun ω : Ω ↦ ω.2 0) + (fun ω : Ω ↦ ω.2 1); P]
      rw [IndepFun.variance_add (hlaw_snd 0).hasGaussianLaw.memLp_two
        (hlaw_snd 1).hasGaussianLaw.memLp_two hind01,
        var_of_hasLaw_stdGauss (hlaw_snd 0), var_of_hasLaw_stdGauss (hlaw_snd 1)]
      norm_num
    exact measure_eq_zero_of_hasGaussianLaw_posVar
      (ProbabilityTheory.iIndepFun.hasGaussianLaw_fun_add
        (hlaw_snd 0).hasGaussianLaw (hlaw_snd 1).hasGaussianLaw hind01) hvar_pos 0
  exact ⟨Ω, inferInstance, P, inferInstance, M, hs, E, A, hρ_ne, hρ_hs, hgauss_εstar,
    hmean_εstar, hXstar_pos, hcons, hgauss_cons, hA_meas, hfront_null,
    tendstoInMeasure_hatPB M E hcons hA_meas hfront_null,
    tendstoInMeasure_hatPGaussHilbert M E hmean_εstar hcons.outOfSample hgauss_cons
      hA_meas hfront_null⟩

end HilbertWitness

section ContinuousWitness

/-- **End-to-end joint non-vacuity witness on `H₁ = ℓ²(ℕ, ℝ)`, `H₂ = C(unitInterval, ℝ)`:**
instantiates `RegressionModel`, `IsErrorIndep`, `ContinuousSetting` (`α = 1`), `SampleEstimator`,
`PredictionConsistency` (`p:mainc1`), `ContinuousGaussConsistency` (`p:mainc2`),
`tendstoInMeasure_hatPB` (`t:main1`), `tendstoInMeasure_hatPGaussC` (`t:main2`), and
`measure_volume_eq_alpha_eq_zero` (`gauss-lemm`(i)) jointly on a non-degenerate continuous-path
regression model with nonzero Lipschitz operator `x ↦ ⟪e₀, x⟫ • cos` and non-degenerate smooth
Gaussian noise `ε_k(t) = η_{k,0} cos t + η_{k,1} sin t`. -/
theorem witness_continuous_end_to_end :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    let _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
    let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
      lp.separableSpace (by norm_num)
    let _ : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : RegressionModel P (H₁ := lp (fun _ : ℕ ↦ ℝ) 2) (H₂ := C(unitInterval, ℝ)))
      (cs : ContinuousSetting P (ProbabilityTheory.gaussianReal 0 1) M)
      (E : SampleEstimator P M) (A : Set C(unitInterval, ℝ)),
      cs.hs.ρOp ≠ 0 ∧
      IsGaussian (P.map M.εstar) ∧
      ∫ ω, M.εstar ω ∂P = 0 ∧
      0 < ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P ∧
      PredictionConsistency P M.ρ E.ρHat M.X M.Xstar ∧
      ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y ∧
      MeasurableSet A ∧
      P {ω | M.Ystar ω ∈ frontier A} = 0 ∧
      TendstoInMeasure P (fun n ω ↦ hatPB E.ρHat M.X M.Y n ω A (M.Xstar ω)) atTop
        (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) ∧
      TendstoInMeasure P (fun n ω ↦ hatPGaussC E.ρHat M.X M.Y n ω A (M.Xstar ω)) atTop
        (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) ∧
      ∀ α : ℝ,
        P {ω | 0 < (volume : Measure unitInterval) {t : unitInterval | M.Ystar ω t = α}} = 0 := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  let _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  let _ : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  let μ2 : Measure (ℝ × ℝ) := stdGauss.prod stdGauss
  let Ω₁ := (ℤ ⊕ ℤ) → (ℝ × ℝ)
  let Ω₂ := Fin 3 → ℝ
  let Ω := Ω₁ × Ω₂
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℤ ⊕ ℤ ↦ μ2
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ : Fin 3 ↦ stdGauss
  let P : Measure Ω := P₁.prod P₂
  let scaleL : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e0L2
  have hm_scale : Measurable scaleL := scaleL.continuous.measurable
  let noiseL : ℝ × ℝ →L[ℝ] C(unitInterval, ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight cosPath +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight sinPath
  have hnoiseL_apply : ∀ (a b : ℝ) (t : unitInterval),
      noiseL (a, b) t = a * Real.cos t + b * Real.sin t := fun a b t ↦ by
    simp [noiseL, cosPath, sinPath]
  have hm_noiseL : Measurable noiseL := noiseL.continuous.measurable
  let ρOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] C(unitInterval, ℝ) := (innerSL ℝ e0L2).smulRight cosPath
  let X : ℤ → Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ω ↦ scaleL (ω.1 (Sum.inl k)).1
  let ε : ℤ → Ω → C(unitInterval, ℝ) := fun k ω ↦ noiseL (ω.1 (Sum.inr k))
  let Xstar : Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun ω ↦ scaleL (ω.2 0)
  let εstar : Ω → C(unitInterval, ℝ) := fun ω ↦ noiseL (ω.2 1, ω.2 2)
  have hm_X : ∀ k : ℤ, Measurable (X k) := fun k ↦
    hm_scale.comp (measurable_fst.comp ((measurable_pi_apply (Sum.inl k)).comp measurable_fst))
  have hm_ε : ∀ k : ℤ, Measurable (ε k) := fun k ↦
    hm_noiseL.comp ((measurable_pi_apply (Sum.inr k)).comp measurable_fst)
  have hm_Xstar : Measurable Xstar :=
    hm_scale.comp ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd)
  have hm_εstar : Measurable εstar := hm_noiseL.comp
    (((measurable_pi_apply (1 : Fin 3)).comp measurable_snd).prodMk
      ((measurable_pi_apply (2 : Fin 3)).comp measurable_snd))
  have hlaw_fst_pair : ∀ i : ℤ ⊕ ℤ, HasLaw (fun ω : Ω ↦ ω.1 i) μ2 P := fun i ↦
    ⟨((measurable_pi_apply i).comp measurable_fst).aemeasurable, by
      rw [show (fun ω : Ω ↦ ω.1 i) = (fun x : Ω₁ ↦ x i) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval (μ := fun _ : ℤ ⊕ ℤ ↦ μ2) i]⟩
  have hlaw_fst1 : ∀ i : ℤ ⊕ ℤ, HasLaw (fun ω : Ω ↦ (ω.1 i).1) stdGauss P := fun i ↦
    ⟨(measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).aemeasurable, by
      rw [show (fun ω : Ω ↦ (ω.1 i).1) = Prod.fst ∘ (fun ω : Ω ↦ ω.1 i) from rfl,
        ← Measure.map_map measurable_fst ((measurable_pi_apply i).comp measurable_fst),
        (hlaw_fst_pair i).map_eq, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hlaw_fst2 : ∀ i : ℤ ⊕ ℤ, HasLaw (fun ω : Ω ↦ (ω.1 i).2) stdGauss P := fun i ↦
    ⟨(measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).aemeasurable, by
      rw [show (fun ω : Ω ↦ (ω.1 i).2) = Prod.snd ∘ (fun ω : Ω ↦ ω.1 i) from rfl,
        ← Measure.map_map measurable_snd ((measurable_pi_apply i).comp measurable_fst),
        (hlaw_fst_pair i).map_eq, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hlaw_snd : ∀ i : Fin 3, HasLaw (fun ω : Ω ↦ ω.2 i) stdGauss P := fun i ↦
    ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable, by
      rw [show (fun ω : Ω ↦ ω.2 i) = (fun y : Ω₂ ↦ y i) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval (μ := fun _ : Fin 3 ↦ stdGauss) i]⟩
  have hmap_snd12 : P.map (fun ω : Ω ↦ (ω.2 1, ω.2 2)) = μ2 := by
    rw [show (fun ω : Ω ↦ (ω.2 1, ω.2 2)) = (fun y : Ω₂ ↦ (y 1, y 2)) ∘ Prod.snd from rfl,
      ← Measure.map_map ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
    simpa [P₂, μ2] using Measure.infinitePi_map_eval_prod (P := fun _ : Fin 3 ↦ stdGauss)
      (by decide : (1 : Fin 3) ≠ 2)
  let M : RegressionModel P (H₁ := lp (fun _ : ℕ ↦ ℝ) 2) (H₂ := C(unitInterval, ℝ)) :=
    { ρ := ρOp, X := X, ε := ε, Xstar := Xstar, εstar := εstar
      measurable_ρ := ρOp.continuous.measurable, measurable_X := hm_X, measurable_ε := hm_ε
      measurable_Xstar := hm_Xstar, measurable_εstar := hm_εstar
      stationary_X := fun k ↦ ⟨(hm_X k).aemeasurable, hm_Xstar.aemeasurable, by
        have hm_xk : Measurable (fun ω : Ω ↦ (ω.1 (Sum.inl k)).1) :=
          measurable_fst.comp ((measurable_pi_apply (Sum.inl k)).comp measurable_fst)
        rw [show X k = scaleL ∘ (fun ω : Ω ↦ (ω.1 (Sum.inl k)).1) from rfl,
          show Xstar = scaleL ∘ (fun ω : Ω ↦ ω.2 0) from rfl,
          ← Measure.map_map hm_scale hm_xk,
          ← Measure.map_map hm_scale ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd),
          (hlaw_fst1 (Sum.inl k)).map_eq, (hlaw_snd 0).map_eq]⟩
      iid_ε := iIndepFun_pullback MeasureTheory.measurePreserving_fst
        (fun k ↦ hm_noiseL.comp (measurable_pi_apply (Sum.inr k)))
        (((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ⊕ ℤ ↦ μ2)).precomp
          Sum.inr_injective).comp (fun _ ↦ noiseL) (fun _ ↦ hm_noiseL))
      identDistrib_ε := fun k ↦ ⟨(hm_ε k).aemeasurable, hm_εstar.aemeasurable, by
        have hm_es : Measurable (fun ω : Ω ↦ (ω.2 1, ω.2 2)) :=
          ((measurable_pi_apply (1 : Fin 3)).comp measurable_snd).prodMk
            ((measurable_pi_apply (2 : Fin 3)).comp measurable_snd)
        rw [show ε k = noiseL ∘ (fun ω : Ω ↦ ω.1 (Sum.inr k)) from rfl,
          show εstar = noiseL ∘ (fun ω : Ω ↦ (ω.2 1, ω.2 2)) from rfl,
          ← Measure.map_map hm_noiseL ((measurable_pi_apply (Sum.inr k)).comp measurable_fst),
          ← Measure.map_map hm_noiseL hm_es, (hlaw_fst_pair (Sum.inr k)).map_eq, hmap_snd12]⟩
      indep_Xstar_εstar := by
        let S0 : Set (Fin 3) := {0}
        let S12 : Set (Fin 3) := {1, 2}
        have hdisj : Disjoint S0 S12 := by
          rw [Set.disjoint_left]; rintro x hx0 (h1 | h2)
          · rw [Set.mem_singleton_iff] at hx0; subst hx0; exact absurd h1 (by decide)
          · rw [Set.mem_singleton_iff] at hx0; subst hx0; exact absurd h2 (by decide)
        have hm1 : Measurable (fun f : S0 → ℝ ↦ scaleL (f ⟨0, rfl⟩)) :=
          hm_scale.comp (measurable_pi_apply _)
        have hm2 : Measurable (fun f : S12 → ℝ ↦ noiseL (f ⟨1, Or.inl rfl⟩, f ⟨2, Or.inr rfl⟩)) :=
          hm_noiseL.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
        exact indepFun_pullback MeasureTheory.measurePreserving_snd
          (hm1.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1))
          (hm2.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1))
          ((TauCeti.Probability.indepFun_domRestrict_infinitePi
            (fun _ : Fin 3 ↦ stdGauss) hdisj).comp hm1 hm2)
      indep_Xstar_ε := (indepFun_fst_snd_prod P₁ P₂).symm.comp
        (hm_scale.comp (measurable_pi_apply (0 : Fin 3)))
        (measurable_pi_iff.mpr fun k ↦ hm_noiseL.comp (measurable_pi_apply (Sum.inr k))) }
  have herrInd : IsErrorIndep M := by
    rw [isErrorIndep_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hi0 := (hlaw_fst1 (Sum.inr k)).hasGaussianLaw.integrable.smul_const cosPath
      have hi1 := (hlaw_fst2 (Sum.inr k)).hasGaussianLaw.integrable.smul_const sinPath
      have heq : M.ε k = fun ω ↦
          (ω.1 (Sum.inr k)).1 • cosPath + (ω.1 (Sum.inr k)).2 • sinPath := by
        ext ω t; simp [M, ε, hnoiseL_apply, cosPath, sinPath]
      rw [heq]
      refine ⟨hi0.add hi1, ?_⟩
      rw [integral_add hi0 hi1, integral_smul_const, integral_smul_const,
        integral_of_hasLaw_stdGauss (hlaw_fst1 (Sum.inr k)),
        integral_of_hasLaw_stdGauss (hlaw_fst2 (Sum.inr k)), zero_smul, zero_smul, add_zero]
    · let S : Set (ℤ ⊕ ℤ) := {Sum.inr k}
      let T : Set (ℤ ⊕ ℤ) := Set.range Sum.inl ∪ {x : ℤ ⊕ ℤ | ∃ i : ℤ, i < k ∧ x = Sum.inr i}
      have hdisj : Disjoint S T := by
        rw [Set.disjoint_left]; rintro _ rfl (⟨j, hj⟩ | ⟨i, hik, hi⟩)
        · cases hj
        · have := Sum.inr.inj hi; omega
      have hm1 : Measurable (fun f : S → ℝ × ℝ ↦ noiseL (f ⟨Sum.inr k, rfl⟩)) :=
        hm_noiseL.comp (measurable_pi_apply _)
      have hm2 : Measurable (fun f : T → ℝ × ℝ ↦
          (fun j : {j : ℤ // j ≤ k} ↦ scaleL (f ⟨Sum.inl j.1, Or.inl ⟨j.1, rfl⟩⟩).1,
           fun i : {i : ℤ // i < k} ↦ noiseL (f ⟨Sum.inr i.1, Or.inr ⟨i.1, i.2, rfl⟩⟩))) :=
        (measurable_pi_iff.mpr fun j ↦
          hm_scale.comp (measurable_fst.comp (measurable_pi_apply _))).prodMk
          (measurable_pi_iff.mpr fun i ↦ hm_noiseL.comp (measurable_pi_apply _))
      exact indepFun_pullback MeasureTheory.measurePreserving_fst
        (hm1.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1))
        (hm2.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1))
        ((TauCeti.Probability.indepFun_domRestrict_infinitePi
          (fun _ : ℤ ⊕ ℤ ↦ μ2) hdisj).comp hm1 hm2)
  let fX : (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2 := fun z ↦ z 0 • e0L2
  have hm_fX : Measurable fX := hm_scale.comp (measurable_pi_apply 0)
  have hmap_X_eq : P.map (fun ω (k : ℤ) ↦ M.X k ω) =
      (Measure.infinitePi fun _ : ℤ ↦ stdGauss).map (fun z (k : ℤ) ↦ causalFunProcess fX k z) := by
    have hm_inl1 : Measurable (fun (ω : Ω) (k : ℤ) ↦ (ω.1 (Sum.inl k)).1) :=
      measurable_pi_iff.mpr fun k ↦
        measurable_fst.comp ((measurable_pi_apply (Sum.inl k)).comp measurable_fst)
    have hmap_inl1 : P.map (fun ω (k : ℤ) ↦ (ω.1 (Sum.inl k)).1) =
        Measure.infinitePi fun _ : ℤ ↦ stdGauss := by
      have hm_proj : Measurable (fun (x : ℤ → ℝ × ℝ) (k : ℤ) ↦ (x k).1) :=
        measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
      have hm_inl : Measurable (fun (ω : Ω) (k : ℤ) ↦ ω.1 (Sum.inl k)) :=
        measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (Sum.inl k)).comp measurable_fst
      have h2 : P.map (fun (ω : Ω) (k : ℤ) ↦ ω.1 (Sum.inl k)) = Measure.infinitePi fun _ : ℤ ↦ μ2 :=
        by
          rw [show (fun (ω : Ω) (k : ℤ) ↦ ω.1 (Sum.inl k)) =
                (fun (x : Ω₁) (k : ℤ) ↦ x (Sum.inl k)) ∘ Prod.fst from rfl,
            ← Measure.map_map (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Sum.inl k))
              measurable_fst,
            Measure.map_fst_prod, measure_univ, one_smul,
            Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ⊕ ℤ ↦ μ2) Sum.inl_injective]
      rw [show (fun (ω : Ω) (k : ℤ) ↦ (ω.1 (Sum.inl k)).1) =
            (fun (x : ℤ → ℝ × ℝ) (k : ℤ) ↦ (x k).1) ∘ (fun ω k ↦ ω.1 (Sum.inl k)) from rfl,
        ← Measure.map_map hm_proj hm_inl, h2,
        Measure.infinitePi_map_pi (μ := fun _ : ℤ ↦ μ2) fun _ ↦ measurable_fst]
      simp [μ2, Measure.map_fst_prod]
    rw [show (fun ω (k : ℤ) ↦ M.X k ω) =
          (fun z (k : ℤ) ↦ causalFunProcess fX k z) ∘ (fun ω (k : ℤ) ↦ (ω.1 (Sum.inl k)).1) by
        ext ω k; simp [M, X, scaleL, fX, causalFunProcess_apply],
      ← Measure.map_map (measurable_pi_iff.mpr fun k ↦ measurable_causalFunProcess hm_fX k) hm_inl1,
      hmap_inl1]
  have hmean_εstar : ∫ ω, M.εstar ω ∂P = 0 := by
    have hi1 := (hlaw_snd 1).hasGaussianLaw.integrable.smul_const cosPath
    have hi2 := (hlaw_snd 2).hasGaussianLaw.integrable.smul_const sinPath
    rw [show M.εstar = fun ω ↦ ω.2 1 • cosPath + ω.2 2 • sinPath by
        ext ω t; simp [M, εstar, hnoiseL_apply, cosPath, sinPath],
      integral_add hi1 hi2, integral_smul_const, integral_smul_const,
      integral_of_hasLaw_stdGauss (hlaw_snd 1), integral_of_hasLaw_stdGauss (hlaw_snd 2),
      zero_smul, zero_smul, add_zero]
  have hmem_εstar : MemLp M.εstar 4 P := by
    let lCos : ℝ →L[ℝ] C(unitInterval, ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight cosPath
    let lSin : ℝ →L[ℝ] C(unitInterval, ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight sinPath
    rw [show M.εstar = fun ω ↦ lCos (ω.2 1) + lSin (ω.2 2) by
        ext ω t; simp [M, εstar, hnoiseL_apply, lCos, lSin, cosPath, sinPath]]
    exact (lCos.comp_memLp' ((hlaw_snd 1).hasGaussianLaw.memLp (by norm_num))).add
      (lSin.comp_memLp' ((hlaw_snd 2).hasGaussianLaw.memLp (by norm_num)))
  let hs : HilbertSetting P stdGauss M :=
    { ρOp := ρOp, hρ := rfl, fX := fX, measurable_fX := hm_fX, l4_mApprox := isLpMApproximable_e0L2
      map_X_eq := hmap_X_eq
      mean_Xstar := by
        change ∫ ω, ω.2 0 • e0L2 ∂P = 0
        rw [integral_smul_const, integral_of_hasLaw_stdGauss (hlaw_snd 0), zero_smul]
      memLp_εstar_four := hmem_εstar, errorIndep := herrInd }
  have herrHolder : ContinuousErrorHolder M 1 := by
    rw [continuousErrorHolder_iff]
    let g : ℝ × ℝ → ℝ := fun p ↦ 1 + |p.1| + |p.2|
    have hm_g : Measurable g :=
      (measurable_const.add (continuous_abs.measurable.comp measurable_fst)).add
        (continuous_abs.measurable.comp measurable_snd)
    let Mk : ℤ → Ω → ℝ := fun k ω ↦ g (ω.1 (Sum.inr k))
    refine ⟨Mk, fun k ω ↦ by dsimp only [Mk, g]; positivity,
      fun k ↦ hm_g.comp ((measurable_pi_apply (Sum.inr k)).comp measurable_fst),
      fun k ↦ ((memLp_const 1).add (hlaw_fst1 (Sum.inr k)).hasGaussianLaw.memLp_two.norm).add
        (hlaw_fst2 (Sum.inr k)).hasGaussianLaw.memLp_two.norm,
      fun k ↦ ⟨(hm_g.comp ((measurable_pi_apply _).comp measurable_fst)).aemeasurable,
        (hm_g.comp ((measurable_pi_apply _).comp measurable_fst)).aemeasurable, by
          change P.map (g ∘ fun ω : Ω ↦ ω.1 (Sum.inr k)) = P.map (g ∘ fun ω : Ω ↦ ω.1 (Sum.inr 0))
          rw [← Measure.map_map hm_g ((measurable_pi_apply _).comp measurable_fst),
            ← Measure.map_map hm_g ((measurable_pi_apply _).comp measurable_fst),
            (hlaw_fst_pair (Sum.inr k)).map_eq, (hlaw_fst_pair (Sum.inr 0)).map_eq]⟩,
      fun k ↦ indepFun_pullback MeasureTheory.measurePreserving_fst
        (hm_g.comp (measurable_pi_apply (Sum.inr k)))
        (hm_scale.comp (measurable_fst.comp (measurable_pi_apply (Sum.inl k))))
        (((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ⊕ ℤ ↦ μ2)).indepFun
          (show (Sum.inr k : ℤ ⊕ ℤ) ≠ Sum.inl k by intro h; cases h)).comp
          hm_g (hm_scale.comp measurable_fst)),
      fun k ↦ ae_of_all _ fun ω t s ↦ ?_⟩
    have hdiff : M.ε k ω t - M.ε k ω s =
        (ω.1 (Sum.inr k)).1 * (Real.cos t - Real.cos s) +
          (ω.1 (Sum.inr k)).2 * (Real.sin t - Real.sin s) := by
      simp only [M, ε, hnoiseL_apply]; ring
    rw [hdiff, Real.rpow_one]
    calc |(ω.1 (Sum.inr k)).1 * (Real.cos t - Real.cos s) +
            (ω.1 (Sum.inr k)).2 * (Real.sin t - Real.sin s)|
        ≤ |(ω.1 (Sum.inr k)).1 * (Real.cos t - Real.cos s)| +
            |(ω.1 (Sum.inr k)).2 * (Real.sin t - Real.sin s)| := abs_add_le _ _
      _ = |(ω.1 (Sum.inr k)).1| * |Real.cos t - Real.cos s| +
            |(ω.1 (Sum.inr k)).2| * |Real.sin t - Real.sin s| := by rw [abs_mul, abs_mul]
      _ ≤ |(ω.1 (Sum.inr k)).1| * |(t : ℝ) - (s : ℝ)| +
            |(ω.1 (Sum.inr k)).2| * |(t : ℝ) - (s : ℝ)| :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le t s) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le t s) (abs_nonneg _))
      _ ≤ Mk k ω * |(t : ℝ) - (s : ℝ)| := by
          dsimp only [Mk, g]; nlinarith [abs_nonneg ((t : ℝ) - (s : ℝ))]
  have hopHolder : ContinuousOperatorHolder hs.ρOp 1 := by
    rw [continuousOperatorHolder_iff]
    refine ⟨1, zero_le_one, fun x t s ↦ ?_⟩
    rw [Real.rpow_one, one_mul]
    have hdiff : hs.ρOp x t - hs.ρOp x s = ⟪e0L2, x⟫_ℝ * (Real.cos t - Real.cos s) := by
      simp only [hs, ρOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        ContinuousMap.smul_apply, smul_eq_mul, cosPath, ContinuousMap.coe_mk]; ring
    rw [hdiff, abs_mul]
    calc |⟪e0L2, x⟫_ℝ| * |Real.cos t - Real.cos s|
        ≤ (‖e0L2‖ * ‖x‖) * |(t : ℝ) - (s : ℝ)| :=
          mul_le_mul (abs_real_inner_le_norm e0L2 x) (Real.abs_cos_sub_cos_le t s)
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖x‖ * |(t : ℝ) - (s : ℝ)| := by rw [norm_e0L2, one_mul]
  let cs : ContinuousSetting P stdGauss M :=
    { hs := hs, α := 1, hα_pos := zero_lt_one, hα_le := le_rfl
      errHolder := herrHolder, opHolder := hopHolder }
  let m : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
  have hm_rate : Tendsto (fun n : ℕ ↦ m n / (n : ℝ) ^ (cs.α / 2)) atTop (𝓝 0) :=
    bandwidth_div_sqrt_tendsto_zero.congr fun n ↦ by simp [m, cs, Real.sqrt_eq_rpow]
  have hpi : ∀ i : ℤ ⊕ ℤ, Measurable (fun f : Ω₁ ↦ f i) := measurable_pi_apply
  have hmFst_X : ∀ k : ℤ,
      @Measurable _ _ (MeasurableSpace.comap Prod.fst inferInstance) _ (M.X k) := fun k ↦
    (hm_scale.comp (measurable_fst.comp (hpi (Sum.inl k)))).comp
      (comap_measurable (Prod.fst : Ω → Ω₁))
  have hmFst_ε : ∀ k : ℤ,
      @Measurable _ _ (MeasurableSpace.comap Prod.fst inferInstance) _ (M.ε k) := fun k ↦
    (hm_noiseL.comp (hpi (Sum.inr k))).comp (comap_measurable (Prod.fst : Ω → Ω₁))
  have hMY : M.Y = fun k ω ↦ M.ρ (M.X k ω) + M.ε k ω :=
    funext fun k ↦ funext fun ω ↦ M.Y_apply k ω
  let E : SampleEstimator P M :=
    { sampleSigma := fun _ ↦ MeasurableSpace.comap Prod.fst inferInstance
      sampleSigma_le := fun _ ↦ measurable_fst.comap_le
      ρHat := fun n ω x ↦ hatRho M.X M.Y m n ω x
      measurable_ρHat_uncurry := fun n ↦ by
        simpa only [hMY] using measurable_hatRho_uncurry_of_subSigma
          (MeasurableSpace.comap Prod.fst inferInstance) (fun _ ↦ (0, 0), fun _ ↦ 0)
          M.measurable_ρ hmFst_X (fun _ ↦ by simp [M, X]) hmFst_ε (fun _ ↦ map_zero noiseL) m n
      measurable_X_sample := fun _ k _ ↦ hmFst_X (k : ℤ)
      measurable_ε_sample := fun _ k _ ↦ hmFst_ε (k : ℤ)
      indep_sample_Xstar := fun _ ↦
        indep_comap_fst_of_snd P₁ P₂ (hm_scale.comp (measurable_pi_apply (0 : Fin 3)))
      indep_sample_εstar := fun _ ↦
        indep_comap_fst_of_snd P₁ P₂ (hm_noiseL.comp
          ((measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3)))) }
  have hρ_ne : cs.hs.ρOp ≠ 0 := fun h ↦ cosPath_ne_zero <| by
    have he := congrArg (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] C(unitInterval, ℝ) ↦ T e0L2) h
    have he1 : cs.hs.ρOp e0L2 = cosPath := by
      simp [cs, hs, ρOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_e0L2]
    rwa [he1, zero_apply] at he
  have hgauss_εstar : IsGaussian (P.map M.εstar) := by
    rw [show P.map M.εstar = (P.map fun ω : Ω ↦ (ω.2 1, ω.2 2)).map noiseL by
        rw [Measure.map_map hm_noiseL (((measurable_pi_apply 1).comp measurable_snd).prodMk
          ((measurable_pi_apply 2).comp measurable_snd))]; rfl,
      hmap_snd12]
    exact ProbabilityTheory.isGaussian_map noiseL
  have hXstar_pos : 0 < ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P := by
    rw [show (fun ω : Ω ↦ ‖M.Xstar ω‖ ^ 2) = fun ω : Ω ↦ (ω.2 0) ^ 2 by
        ext ω; change ‖ω.2 0 • e0L2‖ ^ 2 = (ω.2 0) ^ 2
        rw [norm_smul, norm_e0L2, mul_one, Real.norm_eq_abs, sq_abs],
      integral_sq_of_hasLaw_stdGauss (hlaw_snd 0)]
    exact zero_lt_one
  have hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar :=
    predictionConsistency_hatRho_continuous cs.hs cs.hα_pos cs.hα_le cs.errHolder
      bandwidth_tendsto_atTop hm_rate
  have hgauss_cons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y :=
    continuousGaussConsistency_hatRho cs bandwidth_tendsto_atTop hm_rate
  have hYstar_eval : ∀ (t : unitInterval) (ω : Ω),
      M.Ystar ω t = (ω.2 0 + ω.2 1) * Real.cos t + ω.2 2 * Real.sin t := fun t ω ↦ by
    simp only [RegressionModel.Ystar_apply, M, ρOp, Xstar, εstar, scaleL,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_e0L2, one_pow, mul_one,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hnoiseL_apply, cosPath,
      ContinuousMap.coe_mk]; ring
  have hind3 : iIndepFun (fun i : Fin 3 ↦ fun ω : Ω ↦ ω.2 i) P :=
    iIndepFun_pullback MeasureTheory.measurePreserving_snd (fun i ↦ measurable_pi_apply i)
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin 3 ↦ stdGauss))
  let A : Set C(unitInterval, ℝ) := contrastSetC (ContinuousMap.const unitInterval 1) 0
  have hconst1_ne : ContinuousMap.const unitInterval (1 : ℝ) ≠ 0 := by
    intro h; have h0 := congrArg (fun f : C(unitInterval, ℝ) ↦ f 0) h; simp at h0
  have hA_meas : MeasurableSet A := by
    rw [show A = ContinuousMap.unitIntegral ⁻¹' Set.Ioi (0 : ℝ) by
      ext y; simp [A, mem_contrastSetC_iff, ContinuousMap.unitIntegral_def]]
    exact (isOpen_Ioi.preimage ContinuousMap.continuous_unitIntegral).measurableSet
  have hfront_null : P {ω | M.Ystar ω ∈ frontier A} = 0 := by
    rw [frontier_contrastSetC hconst1_ne 0]
    let cCos : ℝ := ∫ t : unitInterval, cosPath t
    let cSin : ℝ := ∫ t : unitInterval, sinPath t
    have hint_Y : ∀ ω : Ω,
        ∫ t : unitInterval, (ContinuousMap.const unitInterval (1 : ℝ)) t * M.Ystar ω t =
          cCos * ω.2 0 + cCos * ω.2 1 + cSin * ω.2 2 := fun ω ↦ by
      have hfn : (fun t : unitInterval ↦
          (ContinuousMap.const unitInterval (1 : ℝ)) t * M.Ystar ω t) =
          fun t ↦ (ω.2 0 + ω.2 1) * cosPath t + ω.2 2 * sinPath t := by
        ext t; rw [ContinuousMap.const_apply, one_mul, hYstar_eval t ω]; rfl
      rw [hfn, integral_add
        ((cosPath.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
        ((sinPath.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _),
        integral_const_mul, integral_const_mul]
      change (ω.2 0 + ω.2 1) * cCos + ω.2 2 * cSin = _; ring
    let w : Fin 3 → ℝ := ![cCos, cCos, cSin]
    rw [show {ω : Ω | M.Ystar ω ∈ {y : C(unitInterval, ℝ) |
        ∫ t : unitInterval, (ContinuousMap.const unitInterval (1 : ℝ)) t * y t = 0}} =
        {ω : Ω | ∑ i : Fin 3, w i * ω.2 i = 0} by
      ext ω; simp only [Set.mem_ofPred_eq, hint_Y ω, Fin.sum_univ_three, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]]
    have hind_w := hind3.comp (fun i x ↦ w i * x) (fun _ ↦ measurable_const.mul measurable_id)
    have hgl_w : ∀ i : Fin 3, HasGaussianLaw (fun ω : Ω ↦ w i * ω.2 i) P := fun i ↦
      (ProbabilityTheory.gaussianReal_const_mul (hlaw_snd i) (w i)).hasGaussianLaw
    have hvar_pos : 0 < Var[fun ω : Ω ↦ ∑ i : Fin 3, w i * ω.2 i; P] := by
      rw [← Finset.sum_fn Finset.univ (fun i (ω : Ω) ↦ w i * ω.2 i),
        IndepFun.variance_sum (fun i _ ↦ (hgl_w i).memLp_two)
          (fun i _ j _ hij ↦ hind_w.indepFun hij)]
      simp_rw [var_const_mul_of_hasLaw_stdGauss (hlaw_snd _), Fin.sum_univ_three, w,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [integral_cosPath_pos, sq_nonneg cSin]
    exact measure_eq_zero_of_hasGaussianLaw_posVar (hind_w.hasGaussianLaw_fun_sum hgl_w) hvar_pos 0
  have hGP : IsGaussianProcess (fun t ω ↦ M.Ystar ω t) P := by
    have hbase : IsGaussianProcess (fun i : Fin 3 ↦ fun ω : Ω ↦ ω.2 i) P :=
      ⟨fun I ↦ (hind3.precomp Subtype.val_injective).hasGaussianLaw fun i ↦
        (hlaw_snd i.1).hasGaussianLaw⟩
    refine hbase.of_isGaussianProcess fun t ↦ ⟨Finset.univ,
      Real.cos (t : ℝ) • ContinuousLinearMap.proj (R := ℝ) (⟨0, Finset.mem_univ 0⟩ :
        (Finset.univ : Finset (Fin 3))) +
      Real.cos (t : ℝ) • ContinuousLinearMap.proj (R := ℝ) (⟨1, Finset.mem_univ 1⟩ :
        (Finset.univ : Finset (Fin 3))) +
      Real.sin (t : ℝ) • ContinuousLinearMap.proj (R := ℝ) (⟨2, Finset.mem_univ 2⟩ :
        (Finset.univ : Finset (Fin 3))), fun ω ↦ ?_⟩
    simp only [hYstar_eval t ω, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    change (ω.2 0 + ω.2 1) * Real.cos ↑t + ω.2 2 * Real.sin ↑t =
      Real.cos ↑t * ω.2 0 + Real.cos ↑t * ω.2 1 + Real.sin ↑t * ω.2 2; ring
  have hvar_Y : ∀ t : unitInterval, 0 < covKernel M.Ystar P t t := fun t ↦ by
    rw [covKernel_def, covariance_self (μ := P) (X := fun ω ↦ M.Ystar ω t)
      ((ContinuousMap.measurable_eval t).comp M.measurable_Ystar).aemeasurable]
    let w : Fin 3 → ℝ := ![Real.cos t, Real.cos t, Real.sin t]
    rw [show (fun ω : Ω ↦ M.Ystar ω t) = fun ω ↦ ∑ i : Fin 3, w i * ω.2 i by
      ext ω; simp only [hYstar_eval t ω, Fin.sum_univ_three, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring]
    have hind_w := hind3.comp (fun i x ↦ w i * x) (fun _ ↦ measurable_const.mul measurable_id)
    have hgl_w : ∀ i : Fin 3, HasGaussianLaw (fun ω : Ω ↦ w i * ω.2 i) P := fun i ↦
      (ProbabilityTheory.gaussianReal_const_mul (hlaw_snd i) (w i)).hasGaussianLaw
    rw [← Finset.sum_fn Finset.univ (fun i (ω : Ω) ↦ w i * ω.2 i),
      IndepFun.variance_sum (fun i _ ↦ (hgl_w i).memLp_two)
        (fun i _ j _ hij ↦ hind_w.indepFun hij)]
    simp_rw [var_const_mul_of_hasLaw_stdGauss (hlaw_snd _), Fin.sum_univ_three, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcs : Real.cos (t : ℝ) ^ 2 + Real.sin (t : ℝ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    nlinarith [sq_nonneg (Real.cos (t : ℝ))]
  exact ⟨Ω, inferInstance, P, inferInstance, M, cs, E, A, hρ_ne, hgauss_εstar, hmean_εstar,
    hXstar_pos, hcons, hgauss_cons, hA_meas, hfront_null,
    tendstoInMeasure_hatPB M E hcons hA_meas hfront_null,
    tendstoInMeasure_hatPGaussC M E hmean_εstar hcons.outOfSample hgauss_cons hA_meas hfront_null,
    fun α ↦ measure_volume_eq_alpha_eq_zero M.measurable_Ystar hGP hvar_Y α⟩

end ContinuousWitness

end

end Papers.arxiv_2105_01412
