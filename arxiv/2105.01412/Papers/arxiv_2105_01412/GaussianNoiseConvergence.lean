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

public import PaperLib.Probability.FunctionalLimit.HilbertTightness
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Papers.arxiv_2105_01412.Model

import PaperLib.Probability.FunctionalLimit.RealLinePaths
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Convergence of Conditional Gaussian Noise Distributions (`l:noiseconvD`, `l:noiseconvDcont`)

Formalizes the residual covariance consistency and conditional/unconditional Gaussian noise
weak-convergence lemmas of Hörmann, Kuenzer, and Rice (`arXiv:2105.01412v1`, Lemmas `l:noiseconvD`
and `l:noiseconvDcont`):

* `tendstoInMeasure_hatGammaNuclear`: nuclear-norm convergence in probability of `hatGammaNuclear`
  to the centered error covariance operator under `HilbertGaussConsistency`.
* `tendstoInMeasure_gaussNoiseLawHilbert`, `tendsto_bind_gaussNoiseLawHilbert`: conditional
  weak convergence in probability (via Lévy–Prokhorov distance) and unconditional weak
  convergence in a separable Hilbert space `H₂` (Lemma `l:noiseconvD`).
* `hatGammaKernelC`, `covKernelC`, `tendstoInMeasure_hatGammaC`: uniform sup-norm convergence in
  probability of the empirical residual covariance kernel on `[0, 1] × [0, 1]`.
* `tendstoInMeasure_gaussNoiseLawC`, `tendsto_bind_gaussNoiseLawC`: conditional and unconditional
  weak convergence in `C(unitInterval, ℝ)` via Kolmogorov–Chentsov tightness and finite-dimensional
  Gaussian convergence (Lemma `l:noiseconvDcont`).
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

public section

section CommonHelpers

private lemma tendsto_bind_of_tendstoInMeasure_levyProkhorov
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [StandardBorelSpace E]
    {ν : ℕ → Ω → ProbabilityMeasure E} {ν₀ : ProbabilityMeasure E}
    (hν_meas : ∀ n, Measurable (ν n))
    (hν : TendstoInMeasure P (fun n ω ↦ LevyProkhorov.ofMeasure (ν n ω)) atTop
      (fun _ ↦ LevyProkhorov.ofMeasure ν₀)) :
    have : ∀ n, IsProbabilityMeasure (P.bind (fun ω ↦ (ν n ω : Measure E))) := fun n ↦
      isProbabilityMeasure_bind
        (hν_meas n).subtype_val.aemeasurable
        (ae_of_all _ fun _ ↦ inferInstance)
    Tendsto (fun n ↦ (P.bind (fun ω ↦ (ν n ω : Measure E))).toProbabilityMeasure) atTop
      (𝓝 ν₀) := by
  have hK_aem (n : ℕ) : AEMeasurable (fun ω ↦ (ν n ω : Measure E)) P :=
    (hν_meas n).subtype_val.aemeasurable
  have hbind_prob (n : ℕ) : IsProbabilityMeasure (P.bind (fun ω ↦ (ν n ω : Measure E))) :=
    isProbabilityMeasure_bind (hK_aem n) (ae_of_all _ fun _ ↦ inferInstance)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g : ℕ → Ω → ℝ := fun n ω ↦ ∫ x, f x ∂(ν n ω : Measure E)
  let g₀ : ℝ := ∫ x, f x ∂(ν₀ : Measure E)
  have hg_cont : Continuous (fun μ : ProbabilityMeasure E ↦ ∫ x, f x ∂(μ : Measure E)) :=
    (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp continuous_id) f
  have hg_meas (n : ℕ) : Measurable (g n) := hg_cont.measurable.comp (hν_meas n)
  have hg_bd (n : ℕ) (ω : Ω) : ‖g n ω‖ ≤ ‖f‖ := by
    rw [Real.norm_eq_abs]
    calc |∫ x, f x ∂(ν n ω : Measure E)|
        ≤ ∫ x, |f x| ∂(ν n ω : Measure E) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, ‖f‖ ∂(ν n ω : Measure E) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      _ = ‖f‖ := by simp
  suffices h : Tendsto (fun n ↦ ∫ ω, g n ω ∂P) atTop (𝓝 g₀) by
    refine h.congr fun n ↦ ?_
    have := hbind_prob n
    rw [Measure.coe_toProbabilityMeasure]
    exact (Measure.integral_bind (hK_aem n) (f.integrable _)).symm
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hae⟩ := (hν.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hae_g : ∀ᵐ ω ∂P, Tendsto (fun k ↦ g (ns (ms k)) ω) atTop (𝓝 g₀) := by
    filter_upwards [hae] with ω hω
    exact (hg_cont.tendsto ν₀).comp
      ((LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp hω)
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun k ↦ (hg_meas (ns (ms k))).aestronglyMeasurable) (integrable_const _)
    (fun k ↦ ae_of_all _ (hg_bd (ns (ms k)))) hae_g
  simpa using hlim

private lemma tendstoInMeasure_of_quad_bound
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup α]
    {r : ℕ → Ω → ℝ} {e h : ℕ → Ω → α} {C₀ : α}
    (hr_nn : ∀ n ω, 0 ≤ r n ω)
    (hr : TendstoInMeasure P r atTop 0)
    (he : TendstoInMeasure P e atTop (fun _ ↦ C₀))
    (hbd : ∀ n ω, ‖h n ω - e n ω‖ ≤ r n ω + 2 * √(r n ω) * √‖e n ω‖) :
    TendstoInMeasure P h atTop (fun _ ↦ C₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let M₀ : ℝ := ‖C₀‖ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  let η : ℝ := min (ε / 4) ((ε / (8 * √M₀)) ^ 2)
  let δ : ℝ := min (ε / 2) 1
  have h1 := (tendstoInMeasure_iff_dist.mp hr) η (lt_min (by positivity) (by positivity))
  have h2 := (tendstoInMeasure_iff_dist.mp he) δ (lt_min (half_pos hε) one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {ω | ε ≤ dist (h n ω) C₀} ⊆
      {ω | η ≤ dist (r n ω) (0 : ℝ)} ∪ {ω | δ ≤ dist (e n ω) C₀} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hr_lt : r n ω < η := by
      simpa [Real.dist_eq, abs_of_nonneg (hr_nn n ω)] using hnot.1
    have he_lt : dist (e n ω) C₀ < δ := hnot.2
    have he_norm_le : ‖e n ω‖ ≤ M₀ := by
      have htri := norm_le_norm_add_norm_sub' (e n ω) C₀
      rw [← dist_eq_norm] at htri
      linarith [he_lt.trans_le (min_le_right _ _)]
    have hsqrt_r : √(r n ω) ≤ ε / (8 * √M₀) :=
      (Real.sqrt_le_sqrt (hr_lt.le.trans (min_le_right _ _))).trans_eq
        (Real.sqrt_sq (by positivity))
    have hsqrt_e : √‖e n ω‖ ≤ √M₀ := Real.sqrt_le_sqrt he_norm_le
    have hcross : 2 * √(r n ω) * √‖e n ω‖ ≤ ε / 4 := by
      calc 2 * √(r n ω) * √‖e n ω‖
          ≤ 2 * (ε / (8 * √M₀)) * √M₀ := by gcongr
        _ = ε / 4 := by field_simp [(Real.sqrt_pos.mpr hM₀_pos).ne']; ring
    have htri : dist (h n ω) C₀ < ε := by
      calc dist (h n ω) C₀
          ≤ dist (h n ω) (e n ω) + dist (e n ω) C₀ := dist_triangle _ _ _
        _ < (ε / 4 + ε / 4) + ε / 2 := by
            rw [dist_eq_norm]
            exact add_lt_add_of_le_of_lt
              ((hbd n ω).trans (add_le_add (hr_lt.le.trans (min_le_left _ _)) hcross))
              (he_lt.trans_le (min_le_left _ _))
        _ = ε := by ring
    exact htri.not_ge hω
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma sum_sub_mean_norm_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : ℕ → H) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖a k - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, a j‖ ^ 2 ≤
      ∑ k ∈ Finset.range n, ‖a k‖ ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let aBar : H := (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, a j
  have hs : ∑ k ∈ Finset.range n, a k = (n : ℝ) • aBar := by
    simp [aBar, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hn)]
  have hsum_inner : ∑ k ∈ Finset.range n, ⟪a k, aBar⟫_ℝ = (n : ℝ) * ‖aBar‖ ^ 2 := by
    rw [← sum_inner, hs, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hsum_eq : ∑ k ∈ Finset.range n, ‖a k - aBar‖ ^ 2 =
      (∑ k ∈ Finset.range n, ‖a k‖ ^ 2) - (n : ℝ) * ‖aBar‖ ^ 2 := by
    simp_rw [@norm_sub_sq_real H _ _ _ aBar, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  change ∑ k ∈ Finset.range n, ‖a k - aBar‖ ^ 2 ≤ ∑ k ∈ Finset.range n, ‖a k‖ ^ 2
  rw [hsum_eq]
  linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖aBar‖)]

private lemma inv_sum_mul_le_sqrt (a b : ℕ → ℝ) (n : ℕ) :
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a k| * |b k| ≤
      √((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k ^ 2) *
        √((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, b k ^ 2) := by
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun k ↦ |a k|) (fun k ↦ |b k|)
  simp_rw [sq_abs] at hsq
  have hsqrt : ∑ k ∈ Finset.range n, |a k| * |b k| ≤
      √(∑ k ∈ Finset.range n, a k ^ 2) * √(∑ k ∈ Finset.range n, b k ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a k| * |b k|
      ≤ (n : ℝ)⁻¹ * (√(∑ k ∈ Finset.range n, a k ^ 2) * √(∑ k ∈ Finset.range n, b k ^ 2)) :=
        mul_le_mul_of_nonneg_left hsqrt hn_nn
    _ = √((n : ℝ)⁻¹ ^ 2) *
          √((∑ k ∈ Finset.range n, a k ^ 2) * (∑ k ∈ Finset.range n, b k ^ 2)) := by
        rw [Real.sqrt_sq hn_nn, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    _ = √(((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k ^ 2) *
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, b k ^ 2)) := by
        rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; ring
    _ = _ := Real.sqrt_mul (by positivity) _

end CommonHelpers

section HilbertNoiseConvergence

private noncomputable def rankOneNuclearBilin (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    H →L[ℝ] H →L[ℝ] TauCeti.NuclearOperator ℝ H H :=
  LinearMap.mkContinuous₂
    { toFun u :=
        { toFun v := TauCeti.NuclearOperator.smulRight (innerSL ℝ u) v
          map_add' v₁ v₂ := TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
            ext x
            simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
              TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
              ContinuousLinearMap.smulRight_apply, smul_add]
          map_smul' c v := TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
            ext x
            rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
              TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
              TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
              ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
              RingHom.id_apply, smul_comm] }
      map_add' u₁ u₂ := LinearMap.ext fun v ↦
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
          ext x
          simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
            TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
            TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
            ContinuousLinearMap.smulRight_apply, map_add, add_smul]
      map_smul' c u := LinearMap.ext fun v ↦
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
          ext x
          simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
            TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
            TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
            ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, RingHom.id_apply,
            mul_smul] }
    1 fun u v ↦ by simp [TauCeti.NuclearOperator.norm_smulRight, innerSL_apply_norm]

private lemma rankOneNuclearBilin_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u v : H) :
    rankOneNuclearBilin H u v = TauCeti.NuclearOperator.smulRight (innerSL ℝ u) v := rfl

private lemma norm_avg_smulRight_nuclear
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : ℕ → H) (n : ℕ) :
    ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        TauCeti.NuclearOperator.smulRight (innerSL ℝ (u k)) (u k)‖ =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖u k‖ ^ 2 := by
  let A : TauCeti.NuclearOperator ℝ H H :=
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, TauCeti.NuclearOperator.smulRight (innerSL ℝ (u k)) (u k)
  refine le_antisymm ?_ ?_
  · calc ‖A‖
        = (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n,
            TauCeti.NuclearOperator.smulRight (innerSL ℝ (u k)) (u k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            ‖TauCeti.NuclearOperator.smulRight (innerSL ℝ (u k)) (u k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖u k‖ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [TauCeti.NuclearOperator.norm_smulRight, innerSL_apply_norm, sq]
  · have htc : A.toContinuousLinearMap ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
      TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 A.toContinuousLinearMap_mem
    have hnorm_A : A.toContinuousLinearMap.nuclearENorm.toReal = ‖A‖ := by
      have h1 : ‖TauCeti.NuclearOperator.traceClassEquiv ℝ H H A‖ = ‖A‖ :=
        (TauCeti.NuclearOperator.traceClassEquiv ℝ H H).norm_map A
      rwa [TauCeti.OperatorGauge.Carrier.norm_def,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass,
        TauCeti.NuclearOperator.toContinuousLinearMap_traceClassEquiv] at h1
    have htr_le : A.toContinuousLinearMap.operatorTrace ≤ ‖A‖ := by
      have h1 := ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm htc
      rw [hnorm_A, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans h1
    obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
    have htr_eq : A.toContinuousLinearMap.operatorTrace =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖u k‖ ^ 2 := by
      rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
      have hpt (i : ι) : ⟪b i, A.toContinuousLinearMap (b i)⟫_ℝ =
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ⟪u k, b i⟫_ℝ ^ 2 := by
        let L := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL (TauCeti.nuclearGauge ℝ H H)
        have hLA : A.toContinuousLinearMap = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
            (TauCeti.NuclearOperator.smulRight (innerSL ℝ (u k)) (u k)).toContinuousLinearMap :=
          by
          rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply A]
          change L A = _
          rw [show A = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
              TauCeti.NuclearOperator.smulRight (innerSL ℝ (u k)) (u k) from rfl,
            map_smul, map_sum]
          simp_rw [L, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
        rw [hLA, smul_apply, sum_apply, inner_smul_right, inner_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [TauCeti.NuclearOperator.toContinuousLinearMap_smulRight,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
          real_inner_comm (b i) (u k), sq]
      have hsum_k (k : ℕ) : Summable (fun i : ι ↦ (n : ℝ)⁻¹ * ⟪u k, b i⟫_ℝ ^ 2) := by
        have h1 : Summable (fun i : ι ↦ ⟪u k, b i⟫_ℝ * ⟪b i, u k⟫_ℝ) :=
          (b.hasSum_inner_mul_inner (u k) (u k)).summable
        refine Summable.mul_left _ (h1.congr fun i ↦ by rw [real_inner_comm (b i) (u k), sq])
      have htsum_k (k : ℕ) : ∑' i : ι, (n : ℝ)⁻¹ * ⟪u k, b i⟫_ℝ ^ 2 = (n : ℝ)⁻¹ * ‖u k‖ ^ 2 := by
        rw [tsum_mul_left]
        have hpar : ∑' i : ι, ⟪u k, b i⟫_ℝ ^ 2 = ‖u k‖ ^ 2 := by
          simpa [sq, real_inner_comm (b _), real_inner_self_eq_norm_sq] using
            b.tsum_inner_mul_inner (u k) (u k)
        rw [hpar]
      simp_rw [hpt, Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun k _ ↦ hsum_k k)]
      simp_rw [htsum_k]
    exact htr_eq ▸ htr_le

private lemma norm_hatGammaNuclear_sub_empiricalCovarianceNuclear_le
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (M_ρ : H₁ → H₂) (E_ρHat : ℕ → Ω → H₁ → H₂) (M_X : ℤ → Ω → H₁) (M_ε : ℤ → Ω → H₂)
    (M_Y : ℤ → Ω → H₂) (hY : ∀ k ω, M_Y k ω = M_ρ (M_X k ω) + M_ε k ω)
    (n : ℕ) (ω : Ω) :
    ‖hatGammaNuclear E_ρHat M_X M_Y n ω -
        empiricalCovarianceNuclear (fun k ω' ↦ M_ε (k : ℤ) ω') n ω‖ ≤
      ‖empiricalPredErrNuclear M_ρ E_ρHat M_X n ω‖ +
        2 * √‖empiricalPredErrNuclear M_ρ E_ρHat M_X n ω‖ *
          √‖empiricalCovarianceNuclear (fun k ω' ↦ M_ε (k : ℤ) ω') n ω‖ := by
  let B := rankOneNuclearBilin H₂
  let ε : ℕ → H₂ := fun k ↦ M_ε (k : ℤ) ω
  let δ : ℕ → H₂ := fun k ↦ E_ρHat n ω (M_X (k : ℤ) ω) - M_ρ (M_X (k : ℤ) ω)
  let εBar : H₂ := (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, ε j
  let δBar : H₂ := (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, δ j
  let u : ℕ → H₂ := fun k ↦ ε k - εBar
  let d : ℕ → H₂ := fun k ↦ δ k - δBar
  have hhat_eq : hatGammaNuclear E_ρHat M_X M_Y n ω =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, B (u k - d k) (u k - d k) := by
    rw [hatGammaNuclear_def, empiricalCovarianceNuclear_def]
    have hmean_eq : (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, hatEps E_ρHat M_X M_Y n j ω =
        εBar - δBar := by
      have hres (j : ℕ) : hatEps E_ρHat M_X M_Y n j ω = ε j - δ j := by
        simp only [hatEps_apply, hY, ε, δ]; abel
      simp only [εBar, δBar, hres, Finset.sum_sub_distrib, smul_sub]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : hatEps E_ρHat M_X M_Y n k ω -
        (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, hatEps E_ρHat M_X M_Y n j ω = u k - d k := by
      rw [hmean_eq, hatEps_apply, hY]; simp only [ε, δ, u, d]; abel
    rw [hterm, rankOneNuclearBilin_apply]
  have hdiff_eq : hatGammaNuclear E_ρHat M_X M_Y n ω -
      empiricalCovarianceNuclear (fun k ω' ↦ M_ε (k : ℤ) ω') n ω =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (B (d k) (d k) - B (u k) (d k) - B (d k) (u k)) := by
    rw [hhat_eq, empiricalCovarianceNuclear_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← show B (u k) (u k) = _ from rankOneNuclearBilin_apply (u k) (u k)]
    simp only [map_sub, sub_apply]; abel
  have hB_norm (x y : H₂) : ‖B x y‖ = ‖x‖ * ‖y‖ := by
    simp [B, rankOneNuclearBilin_apply, TauCeti.NuclearOperator.norm_smulRight, innerSL_apply_norm]
  have hdiff_le : ‖hatGammaNuclear E_ρHat M_X M_Y n ω -
      empiricalCovarianceNuclear (fun k ω' ↦ M_ε (k : ℤ) ω') n ω‖ ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖d k‖ ^ 2 +
        2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖u k‖ * ‖d k‖) := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum_le : ‖∑ k ∈ Finset.range n, (B (d k) (d k) - B (u k) (d k) - B (d k) (u k))‖ ≤
        (∑ k ∈ Finset.range n, ‖d k‖ ^ 2) + 2 * ∑ k ∈ Finset.range n, ‖u k‖ * ‖d k‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_le (k : ℕ) : ‖B (d k) (d k) - B (u k) (d k) - B (d k) (u k)‖ ≤
          ‖d k‖ ^ 2 + 2 * (‖u k‖ * ‖d k‖) := by
        calc ‖B (d k) (d k) - B (u k) (d k) - B (d k) (u k)‖
            ≤ ‖B (d k) (d k) - B (u k) (d k)‖ + ‖B (d k) (u k)‖ := norm_sub_le _ _
          _ ≤ (‖B (d k) (d k)‖ + ‖B (u k) (d k)‖) + ‖B (d k) (u k)‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ = ‖d k‖ ^ 2 + 2 * (‖u k‖ * ‖d k‖) := by
              rw [hB_norm, hB_norm, hB_norm, sq, mul_comm ‖d k‖ ‖u k‖]; ring
      refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, _‖
        ≤ (n : ℝ)⁻¹ * ((∑ k ∈ Finset.range n, ‖d k‖ ^ 2) +
            2 * ∑ k ∈ Finset.range n, ‖u k‖ * ‖d k‖) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = _ := by ring
  have hd_le : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖d k‖ ^ 2 ≤
      ‖empiricalPredErrNuclear M_ρ E_ρHat M_X n ω‖ := by
    rw [empiricalPredErrNuclear_def, norm_avg_smulRight_nuclear]
    exact mul_le_mul_of_nonneg_left (sum_sub_mean_norm_sq_le δ n)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hu_eq : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖u k‖ ^ 2 =
      ‖empiricalCovarianceNuclear (fun k ω' ↦ M_ε (k : ℤ) ω') n ω‖ := by
    rw [empiricalCovarianceNuclear_def]; exact (norm_avg_smulRight_nuclear u n).symm
  have hcs : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖u k‖ * ‖d k‖ ≤
      √‖empiricalPredErrNuclear M_ρ E_ρHat M_X n ω‖ *
        √‖empiricalCovarianceNuclear (fun k ω' ↦ M_ε (k : ℤ) ω') n ω‖ := by
    have h1 := inv_sum_mul_le_sqrt (fun k ↦ ‖u k‖) (fun k ↦ ‖d k‖) n
    simp only [abs_norm] at h1
    refine h1.trans ?_
    rw [hu_eq, mul_comm √‖empiricalPredErrNuclear M_ρ E_ρHat M_X n ω‖]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd_le) (Real.sqrt_nonneg _)
  linarith

private lemma stronglyMeasurable_empiricalCovarianceNuclear
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Ω] {X : ℕ → Ω → H} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    StronglyMeasurable (fun ω ↦ empiricalCovarianceNuclear X n ω) := by
  have houter_cont : Continuous (fun x : H ↦ rankOneNuclearBilin H x x) :=
    (rankOneNuclearBilin H).continuous₂.comp (continuous_id.prodMk continuous_id)
  have hX_sm (k : ℕ) : StronglyMeasurable (X k) := (hX k).stronglyMeasurable
  have hbar_sm : StronglyMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω) :=
    (Finset.stronglyMeasurable_fun_sum (Finset.range n) fun j _ ↦ hX_sm j).const_smul (n : ℝ)⁻¹
  have hterm_sm (k : ℕ) : StronglyMeasurable (fun ω ↦ rankOneNuclearBilin H
      (X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω)
      (X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω)) :=
    houter_cont.comp_stronglyMeasurable ((hX_sm k).sub hbar_sm)
  have hsm := (Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ hterm_sm k).const_smul
    (n : ℝ)⁻¹
  have heq : (fun ω ↦ empiricalCovarianceNuclear X n ω) =
      (n : ℝ)⁻¹ • fun ω ↦ ∑ k ∈ Finset.range n, rankOneNuclearBilin H
        (X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω)
        (X k ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω) := by
    ext1 ω
    exact empiricalCovarianceNuclear_def X n ω
  rwa [heq]

/-- **Residual covariance nuclear-norm consistency (`l:noiseconvD`, part 1):**
under `HilbertGaussConsistency` and Gaussian errors `εstar`, the empirical residual covariance
operator `hatGammaNuclear` converges in probability in nuclear norm to the nuclear operator of
`centeredCovarianceOperator (P.map M.εstar)`. -/
theorem tendstoInMeasure_hatGammaNuclear
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X) :
    TendstoInMeasure P (fun n ω ↦ hatGammaNuclear E.ρHat M.X M.Y n ω) atTop
      (fun _ ↦ TauCeti.NuclearOperator.mk'
        (TauCeti.mem_nuclearOperators_iff_mem_traceClass.2
          (centeredCovarianceOperator_mem_traceClass
            (IsGaussian.memLp_two_id (μ := P.map M.εstar))))) := by
  rw [hilbertGaussConsistency_iff] at hcons
  rcases hcons with ⟨hint_pred, hcons⟩
  let hLp_map : MemLp id 2 (P.map M.εstar) := IsGaussian.memLp_two_id
  let hLp_star : MemLp M.εstar 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id M.measurable_εstar.aemeasurable).1 hLp_map
  let hLp_0 : MemLp (fun ω ↦ M.ε (0 : ℤ) ω) 2 P :=
    ((M.identDistrib_ε 0).memLp_iff (p := 2)).mpr hLp_star
  let C_ε : TauCeti.NuclearOperator ℝ H₂ H₂ :=
    TauCeti.NuclearOperator.mk' (TauCeti.mem_nuclearOperators_iff_mem_traceClass.2
      (centeredCovarianceOperator_mem_traceClass
        ((memLp_map_measure_iff aestronglyMeasurable_id hLp_0.aemeasurable).2 hLp_0)))
  let C_target : TauCeti.NuclearOperator ℝ H₂ H₂ :=
    TauCeti.NuclearOperator.mk' (TauCeti.mem_nuclearOperators_iff_mem_traceClass.2
      (centeredCovarianceOperator_mem_traceClass hLp_map))
  have hC_eq : C_ε = C_target := by
    apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
    simp only [C_ε, C_target, TauCeti.NuclearOperator.toContinuousLinearMap_mk',
      (M.identDistrib_ε 0).map_eq]
  have h_emp_ae : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ empiricalCovarianceNuclear (fun k ω' ↦ M.ε (k : ℤ) ω') n ω) atTop (𝓝 C_ε) :=
    tendsto_empiricalCovariance_nuclear (fun k ω ↦ M.ε (k : ℤ) ω) hLp_0
      (fun _ _ hij ↦ M.iid_ε.indepFun (by exact_mod_cast hij))
      (fun i ↦ (M.identDistrib_ε (i : ℤ)).trans (M.identDistrib_ε 0).symm)
  have h_emp_prob : TendstoInMeasure P
      (fun n ω ↦ empiricalCovarianceNuclear (fun k ω' ↦ M.ε (k : ℤ) ω') n ω) atTop
      (fun _ ↦ C_target) := by
    rw [← hC_eq]
    refine tendstoInMeasure_of_tendsto_ae_of_measurable_edist (fun n ↦ ?_) h_emp_ae
    have hsm := stronglyMeasurable_empiricalCovarianceNuclear (fun k ↦ M.measurable_ε (k : ℤ)) n
    have hsub_sm : StronglyMeasurable
        (fun ω ↦ empiricalCovarianceNuclear (fun k ω' ↦ M.ε (k : ℤ) ω') n ω - C_ε) :=
      hsm.sub stronglyMeasurable_const
    simpa only [eDist_eq_eNorm_sub] using hsub_sm.eNorm.aemeasurable
  have h_pred_prob : TendstoInMeasure P
      (fun n ω ↦ ‖empiricalPredErrNuclear M.ρ E.ρHat M.X n ω‖) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hcons.const_mul ε⁻¹) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hint_pred] with n hn
    have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hn ε
    rw [← mul_le_mul_iff_right₀ hε]
    calc ε * P.real {ω | ε ≤ ‖‖empiricalPredErrNuclear M.ρ E.ρHat M.X n ω‖ - 0‖}
        = ε * P.real {ω | ε ≤ ‖empiricalPredErrNuclear M.ρ E.ρHat M.X n ω‖} := by
          simp only [sub_zero, norm_norm]
      _ ≤ ∫ ω, ‖empiricalPredErrNuclear M.ρ E.ρHat M.X n ω‖ ∂P := hmk
      _ = ε * (ε⁻¹ * ∫ ω, ‖empiricalPredErrNuclear M.ρ E.ρHat M.X n ω‖ ∂P) := by field_simp
  exact tendstoInMeasure_of_quad_bound (fun _ _ ↦ norm_nonneg _) h_pred_prob h_emp_prob
    (norm_hatGammaNuclear_sub_empiricalCovarianceNuclear_le M.ρ E.ρHat M.X M.ε M.Y
      (fun k ω ↦ M.Y_apply k ω))

theorem measurable_gaussNoiseLawHilbert
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (E : SampleEstimator P M) (n : ℕ) :
    Measurable (fun ω ↦ (gaussNoiseLawHilbert E.ρHat M.X M.Y n ω).toProbabilityMeasure) := by
  let _ : MeasurableSpace (TauCeti.NuclearOperator ℝ H₂ H₂) :=
    borel (TauCeti.NuclearOperator ℝ H₂ H₂)
  have : BorelSpace (TauCeti.NuclearOperator ℝ H₂ H₂) := ⟨rfl⟩
  let PosNuc := {C : TauCeti.NuclearOperator ℝ H₂ H₂ // C.toContinuousLinearMap.IsPositive}
  let φ : PosNuc → ProbabilityMeasure H₂ :=
    fun C ↦ (ProbabilityTheory.hilbertGaussian 0 C.1.toContinuousLinearMap).toProbabilityMeasure
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_seqContinuous]
    intro C C₀ hC
    exact ProbabilityTheory.tendsto_hilbertGaussian_of_tendsto_nuclear
      (fun k ↦ (C k).2) C₀.2 tendsto_const_nhds (continuous_subtype_val.tendsto C₀ |>.comp hC)
  have hρHat_X (k : ℕ) : Measurable (fun ω ↦ E.ρHat n ω (M.X (k : ℤ) ω)) :=
    ((E.measurable_ρHat_uncurry n).mono (MeasurableSpace.prod_mono (E.sampleSigma_le n) le_rfl)
      le_rfl).comp (measurable_id.prodMk (M.measurable_X (k : ℤ)))
  have hhatEps_sm (k : ℕ) : StronglyMeasurable (fun ω ↦ hatEps E.ρHat M.X M.Y n k ω) := by
    have hm : Measurable (fun ω ↦ hatEps E.ρHat M.X M.Y n k ω) := by
      convert (M.measurable_Y (k : ℤ)).sub (hρHat_X k) using 1
      ext ω; simp [hatEps_apply]
    exact hm.stronglyMeasurable
  have houter_cont : Continuous (fun x : H₂ ↦ rankOneNuclearBilin H₂ x x) :=
    (rankOneNuclearBilin H₂).continuous₂.comp (continuous_id.prodMk continuous_id)
  have hbar_sm : StronglyMeasurable
      (fun ω ↦ (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, hatEps E.ρHat M.X M.Y n j ω) := by
    convert (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ hhatEps_sm j).const_smul (n : ℝ)⁻¹
      using 1
  have hgam_sm : StronglyMeasurable (fun ω ↦ hatGammaNuclear E.ρHat M.X M.Y n ω) := by
    have hsm : StronglyMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        rankOneNuclearBilin H₂
          (hatEps E.ρHat M.X M.Y n k ω -
            (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, hatEps E.ρHat M.X M.Y n j ω)
          (hatEps E.ρHat M.X M.Y n k ω -
            (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, hatEps E.ρHat M.X M.Y n j ω)) := by
      convert (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        houter_cont.comp_stronglyMeasurable ((hhatEps_sm k).sub hbar_sm)).const_smul (n : ℝ)⁻¹
        using 1
    convert hsm using 1
    ext ω
    simp only [hatGammaNuclear_def, empiricalCovarianceNuclear_def, rankOneNuclearBilin_apply]
  have hpos (ω : Ω) : (hatGammaNuclear E.ρHat M.X M.Y n ω).toContinuousLinearMap.IsPositive := by
    rw [← hatGammaCLM_def]; exact isPositive_hatGammaCLM E.ρHat M.X M.Y n ω
  have heq : (fun ω ↦ (gaussNoiseLawHilbert E.ρHat M.X M.Y n ω).toProbabilityMeasure) =
      φ ∘ fun ω ↦ ⟨hatGammaNuclear E.ρHat M.X M.Y n ω, hpos ω⟩ := by
    ext1 ω
    exact ProbabilityMeasure.toMeasure_injective (by
      simp [φ, gaussNoiseLawHilbert_def, hatGammaCLM_def])
  rw [heq]
  exact hφ_cont.measurable_probabilityMeasure.comp (hgam_sm.measurable.subtype_mk (h := hpos))

theorem isProbabilityMeasure_bind_gaussNoiseLawHilbert
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (E : SampleEstimator P M) (n : ℕ) :
    IsProbabilityMeasure (P.bind (fun ω ↦ gaussNoiseLawHilbert E.ρHat M.X M.Y n ω)) :=
  isProbabilityMeasure_bind
    (measurable_gaussNoiseLawHilbert M E n).subtype_val.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- **Conditional Gaussian noise convergence in probability (`l:noiseconvD`, Hilbert `H₂`):**
in a separable Hilbert space `H₂`, the conditional Gaussian noise law `gaussNoiseLawHilbert`
converges in `P`-probability in the Lévy–Prokhorov metric to `P.map M.εstar`. -/
theorem tendstoInMeasure_gaussNoiseLawHilbert
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X) :
    TendstoInMeasure P
      (fun n ω ↦ LevyProkhorov.ofMeasure
        ((gaussNoiseLawHilbert E.ρHat M.X M.Y n ω).toProbabilityMeasure))
      atTop (fun _ ↦ LevyProkhorov.ofMeasure ((P.map M.εstar).toProbabilityMeasure)) := by
  let hLp_map : MemLp id 2 (P.map M.εstar) := IsGaussian.memLp_two_id
  let C_target : TauCeti.NuclearOperator ℝ H₂ H₂ :=
    TauCeti.NuclearOperator.mk' (TauCeti.mem_nuclearOperators_iff_mem_traceClass.2
      (centeredCovarianceOperator_mem_traceClass hLp_map))
  have hC_pos : C_target.toContinuousLinearMap.IsPositive := by
    rw [TauCeti.NuclearOperator.toContinuousLinearMap_mk']
    exact isPositive_centeredCovarianceOperator (P.map M.εstar)
  have hlim_eq : ProbabilityTheory.hilbertGaussian 0 C_target.toContinuousLinearMap =
      P.map M.εstar := by
    have htc := TauCeti.mem_nuclearOperators_iff_mem_traceClass.1 C_target.toContinuousLinearMap_mem
    refine IsGaussian.ext_centeredCovarianceOperator ?_ ?_
    · rw [integral_id_hilbertGaussian,
        integral_map M.measurable_εstar.aemeasurable aestronglyMeasurable_id]
      simp_rw [id_eq]
      exact hmean.symm
    · rw [centeredCovarianceOperator_hilbertGaussian 0 hC_pos htc,
        TauCeti.NuclearOperator.toContinuousLinearMap_mk']
  have hgam := tendstoInMeasure_hatGammaNuclear M E hcons
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n ↦
    (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp_stronglyMeasurable
      (measurable_gaussNoiseLawHilbert M E n).stronglyMeasurable).aestronglyMeasurable]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (hgam.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [hae] with ω hω
  have hprob_lim : Tendsto
      (fun i ↦ (gaussNoiseLawHilbert E.ρHat M.X M.Y (ns (ns' i)) ω).toProbabilityMeasure)
      atTop (𝓝 ((P.map M.εstar).toProbabilityMeasure)) := by
    have ht := ProbabilityTheory.tendsto_hilbertGaussian_of_tendsto_nuclear
      (m := fun _ ↦ (0 : H₂)) (m₀ := (0 : H₂))
      (fun i ↦ by
        dsimp only [Function.comp_def]
        rw [← hatGammaCLM_def]
        exact isPositive_hatGammaCLM E.ρHat M.X M.Y (ns (ns' i)) ω)
      hC_pos tendsto_const_nhds hω
    simpa only [Function.comp_apply, gaussNoiseLawHilbert_def, hatGammaCLM_def, hlim_eq] using ht
  exact (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto _).comp hprob_lim

/-- **Lemma `l:noiseconvD` (Hilbert `H₂`, unconditional weak convergence):**
under `HilbertGaussConsistency` and centered Gaussian errors, the unconditional
law of `ε^{(n)}` converges weakly in `H₂` to `P.map M.εstar`. -/
theorem tendsto_bind_gaussNoiseLawHilbert
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X) :
    have : ∀ n, IsProbabilityMeasure
        (P.bind (fun ω ↦ gaussNoiseLawHilbert E.ρHat M.X M.Y n ω)) :=
      isProbabilityMeasure_bind_gaussNoiseLawHilbert M E
    Tendsto (fun n ↦
        (P.bind (fun ω ↦ gaussNoiseLawHilbert E.ρHat M.X M.Y n ω)).toProbabilityMeasure)
      atTop (𝓝 ((P.map M.εstar).toProbabilityMeasure)) := by
  simpa only [Measure.coe_toProbabilityMeasure] using
    tendsto_bind_of_tendstoInMeasure_levyProkhorov (measurable_gaussNoiseLawHilbert M E)
      (tendstoInMeasure_gaussNoiseLawHilbert M E hmean hcons)

end HilbertNoiseConvergence

section ContinuousNoiseConvergence

private def tensorKernelC (f : C(unitInterval, ℝ)) : C(unitInterval × unitInterval, ℝ) where
  toFun p := f p.1 * f p.2
  continuous_toFun := (f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)

private lemma tensorKernelC_apply (f : C(unitInterval, ℝ)) (t s : unitInterval) :
    tensorKernelC f (t, s) = f t * f s := rfl

private lemma norm_tensorKernelC_le (f : C(unitInterval, ℝ)) : ‖tensorKernelC f‖ ≤ ‖f‖ ^ 2 := by
  refine (ContinuousMap.norm_le _ (sq_nonneg _)).mpr fun p ↦ ?_
  rw [tensorKernelC_apply, Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (f.norm_coe_le_norm p.1) (f.norm_coe_le_norm p.2) (abs_nonneg _) (norm_nonneg _)

private lemma continuous_tensorKernelC : Continuous tensorKernelC := by
  have heq : tensorKernelC =
      fun f ↦ f.comp ContinuousMap.fst * f.comp ContinuousMap.snd := by
    ext f p; rfl
  rw [heq]
  exact (ContinuousMap.continuous_precomp ContinuousMap.fst).mul
    (ContinuousMap.continuous_precomp ContinuousMap.snd)

/-- Empirical residual covariance kernel as an element of `C(unitInterval × unitInterval, ℝ)`. -/
noncomputable def hatGammaKernelC
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) : C(unitInterval × unitInterval, ℝ) where
  toFun p := hatGammaC r n p.1 p.2
  continuous_toFun := by
    have hc : Continuous (fun p : unitInterval × unitInterval ↦ ∑ k ∈ Finset.range n,
        (r k p.1 - hatMeanEpsC r n p.1) * (r k p.2 - hatMeanEpsC r n p.2)) :=
      continuous_finsetSum (Finset.range n) fun k _ ↦
        (((r k).continuous.comp continuous_fst).sub
          ((hatMeanEpsC r n).continuous.comp continuous_fst)).mul
        (((r k).continuous.comp continuous_snd).sub
          ((hatMeanEpsC r n).continuous.comp continuous_snd))
    have heq : (fun p : unitInterval × unitInterval ↦ hatGammaC r n p.1 p.2) =
        fun p ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (r k p.1 - hatMeanEpsC r n p.1) * (r k p.2 - hatMeanEpsC r n p.2) := by
      ext p; exact hatGammaC_def r n p.1 p.2
    rw [heq]
    exact continuous_const.mul hc

@[simp]
theorem hatGammaKernelC_apply (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t s : unitInterval) :
    hatGammaKernelC r n (t, s) = hatGammaC r n t s := by rfl

/-- Centered covariance kernel of a second-order measure on `C(unitInterval, ℝ)`. -/
noncomputable def covKernelC (νε : Measure C(unitInterval, ℝ)) :
    C(unitInterval × unitInterval, ℝ) :=
  @dite _ (IsFiniteMeasure νε ∧ MemLp (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) 2 νε)
    (Classical.propDecidable _)
    (fun _ ↦ ∫ γ : C(unitInterval, ℝ), tensorKernelC (γ - ∫ γ', γ' ∂νε) ∂νε)
    (fun _ ↦ 0)

private lemma integrable_tensorKernelC_sub
    (νε : Measure C(unitInterval, ℝ)) [IsFiniteMeasure νε]
    (hLp : MemLp (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) 2 νε) :
    Integrable (fun γ : C(unitInterval, ℝ) ↦ tensorKernelC (γ - ∫ γ', γ' ∂νε)) νε := by
  have hint_sq : Integrable (fun γ : C(unitInterval, ℝ) ↦ ‖γ - ∫ γ', γ' ∂νε‖ ^ 2) νε :=
    (hLp.sub (memLp_const _)).integrable_norm_pow (by norm_num)
  have hmeas : AEStronglyMeasurable
      (fun γ : C(unitInterval, ℝ) ↦ tensorKernelC (γ - ∫ γ', γ' ∂νε)) νε :=
    (continuous_tensorKernelC.comp (continuous_id.sub continuous_const)).measurable.aemeasurable
      |>.aestronglyMeasurable
  exact hint_sq.mono' hmeas (ae_of_all _ fun γ ↦ norm_tensorKernelC_le _)

@[simp]
theorem covKernelC_apply
    (νε : Measure C(unitInterval, ℝ)) [IsFiniteMeasure νε]
    (hLp : MemLp (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) 2 νε)
    (t s : unitInterval) :
    covKernelC νε (t, s) =
      ∫ γ : C(unitInterval, ℝ), (γ t - ∫ γ', γ' t ∂νε) * (γ s - ∫ γ', γ' s ∂νε) ∂νε := by
  rw [covKernelC, dite_eq_left ⟨inferInstance, hLp⟩]
  let ev : C(unitInterval × unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (t, s)
  change ev (∫ γ : C(unitInterval, ℝ), tensorKernelC (γ - ∫ γ', γ' ∂νε) ∂νε) = _
  rw [← ev.integral_comp_comm (integrable_tensorKernelC_sub νε hLp)]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  have hint : Integrable (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) νε :=
    hLp.integrable one_le_two
  have hm (u : unitInterval) : (∫ γ' : C(unitInterval, ℝ), γ' ∂νε) u = ∫ γ', γ' u ∂νε :=
    ((ContinuousMap.evalCLM ℝ u).integral_comp_comm hint).symm
  simp only [ev, ContinuousMap.evalCLM_apply, tensorKernelC_apply, ContinuousMap.sub_apply, hm]

theorem covKernelC_apply_of_mean_zero
    (νε : Measure C(unitInterval, ℝ)) [IsFiniteMeasure νε]
    (hLp : MemLp (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) 2 νε)
    (hmean : ∫ γ : C(unitInterval, ℝ), γ ∂νε = 0) (t s : unitInterval) :
    covKernelC νε (t, s) = ∫ γ : C(unitInterval, ℝ), γ t * γ s ∂νε := by
  have ht (u : unitInterval) : ∫ γ' : C(unitInterval, ℝ), γ' u ∂νε = 0 := by
    have h1 := (ContinuousMap.evalCLM ℝ u).integral_comp_comm (hLp.integrable one_le_two)
    simpa [ContinuousMap.evalCLM_apply, hmean] using h1
  simp [covKernelC_apply νε hLp t s, ht]

/-- **Residual covariance kernel consistency (`l:noiseconvDcont`, part 1):**
under `ContinuousGaussConsistency` part (a) and `IsGaussian (P.map M.εstar)`, `hatGammaKernelC`
converges uniformly in probability in `C(unitInterval × unitInterval, ℝ)` to `covKernelC`. -/
theorem tendstoInMeasure_hatGammaC
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hpred : TendstoInMeasure P
      (fun n ω ↦ ‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖) atTop 0) :
    TendstoInMeasure P
      (fun n ω ↦ hatGammaKernelC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n)
      atTop (fun _ ↦ covKernelC (P.map M.εstar)) := by
  let hLp_map : MemLp id 2 (P.map M.εstar) := IsGaussian.memLp_two_id
  let hLp_star : MemLp M.εstar 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id M.measurable_εstar.aemeasurable).1 hLp_map
  let m₀ : C(unitInterval, ℝ) := ∫ γ : C(unitInterval, ℝ), γ ∂(P.map M.εstar)
  let K : ℕ → Ω → C(unitInterval × unitInterval, ℝ) :=
    fun k ω ↦ tensorKernelC (M.ε (k : ℤ) ω - m₀)
  have hε_int : Integrable (fun ω ↦ M.ε (0 : ℤ) ω - m₀) P :=
    (((M.identDistrib_ε 0).memLp_iff (p := 2)).mpr hLp_star).integrable one_le_two |>.sub
      (integrable_const _)
  have hK_int : Integrable (K 0) P := by
    have hsub_lp : MemLp (fun ω ↦ M.ε (0 : ℤ) ω - m₀) 2 P :=
      (((M.identDistrib_ε 0).memLp_iff (p := 2)).mpr hLp_star).sub (memLp_const _)
    exact (hsub_lp.integrable_norm_pow (by norm_num)).mono'
      ((continuous_tensorKernelC.comp (continuous_id.sub continuous_const)).measurable.comp
        (M.measurable_ε 0)).aemeasurable.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ norm_tensorKernelC_le _)
  have hSLLN_K := strong_law_ae K hK_int
    (fun i j hij ↦ (M.iid_ε.indepFun (by exact_mod_cast hij)).comp
      (continuous_tensorKernelC.comp (continuous_id.sub continuous_const)).measurable
      (continuous_tensorKernelC.comp (continuous_id.sub continuous_const)).measurable)
    (fun i ↦ ((M.identDistrib_ε (i : ℤ)).trans (M.identDistrib_ε 0).symm).comp
      (continuous_tensorKernelC.comp (continuous_id.sub continuous_const)).measurable)
  have hSLLN_ε := strong_law_ae (fun k ω ↦ M.ε (k : ℤ) ω - m₀) hε_int
    (fun i j hij ↦ (M.iid_ε.indepFun (by exact_mod_cast hij)).comp
      (continuous_id.sub continuous_const).measurable
      (continuous_id.sub continuous_const).measurable)
    (fun i ↦ ((M.identDistrib_ε (i : ℤ)).trans (M.identDistrib_ε 0).symm).comp
      (continuous_id.sub continuous_const).measurable)
  have hK_mean : ∫ ω, K 0 ω ∂P = covKernelC (P.map M.εstar) := by
    rw [covKernelC, dite_eq_left ⟨inferInstance, hLp_map⟩]
    have haesm : AEStronglyMeasurable
        (fun γ : C(unitInterval, ℝ) ↦ tensorKernelC (γ - m₀))
        (P.map (fun ω ↦ M.ε (0 : ℤ) ω)) :=
      (continuous_tensorKernelC.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    have heq1 : ∫ ω, K 0 ω ∂P =
        ∫ γ : C(unitInterval, ℝ), tensorKernelC (γ - m₀) ∂(P.map (fun ω ↦ M.ε (0 : ℤ) ω)) := by
      dsimp only [K]
      exact (integral_map (M.measurable_ε 0).aemeasurable haesm).symm
    rw [heq1, (M.identDistrib_ε 0).map_eq]
  have hε_mean : ∫ ω, (M.ε ((0 : ℕ) : ℤ) ω - m₀) ∂P = 0 := by
    have h0 : Integrable (fun ω ↦ M.ε (0 : ℤ) ω) P :=
      (((M.identDistrib_ε 0).memLp_iff (p := 2)).mpr hLp_star).integrable one_le_two
    have heq : ∫ ω, M.ε (0 : ℤ) ω ∂P = m₀ := by
      have hm1 : (∫ ω, M.ε (0 : ℤ) ω ∂P) =
          ∫ γ : C(unitInterval, ℝ), id γ ∂(P.map (fun ω ↦ M.ε (0 : ℤ) ω)) :=
        (integral_map (M.measurable_ε 0).aemeasurable aestronglyMeasurable_id).symm
      rw [hm1, (M.identDistrib_ε 0).map_eq]
      rfl
    rw [Int.ofNat_zero, integral_sub h0 (integrable_const _), integral_const, probReal_univ,
      one_smul, heq, sub_self]
  have hemp_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ hatGammaKernelC (fun k ↦ M.ε (k : ℤ) ω) n)
      atTop (𝓝 (covKernelC (P.map M.εstar))) := by
    filter_upwards [hSLLN_K, hSLLN_ε] with ω hωK hωε
    rw [hK_mean] at hωK; rw [hε_mean] at hωε
    have hsub_lim := hωK.sub ((continuous_tensorKernelC.tendsto 0).comp hωε)
    rw [show tensorKernelC 0 = 0 from by ext p; simp [tensorKernelC], sub_zero] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    ext ⟨t, s⟩
    simp only [K, Function.comp_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.sum_apply, tensorKernelC_apply, hatGammaKernelC_apply, hatGammaC_def,
      hatMeanEpsC_apply, smul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    let b (u : unitInterval) := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, M.ε (j : ℤ) ω u
    have hsum_m (u : unitInterval) :
        ∑ j ∈ Finset.range n, (M.ε (j : ℤ) ω u - m₀ u) = (n : ℝ) * (b u - m₀ u) := by
      simp only [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hn_ne]
    rw [hsum_m t, hsum_m s]
    have hb (u : unitInterval) : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, M.ε (j : ℤ) ω u = b u := rfl
    simp_rw [hb t, hb s]
    have hpt (k : ℕ) : (M.ε (k : ℤ) ω t - b t) * (M.ε (k : ℤ) ω s - b s) =
        (M.ε (k : ℤ) ω t - m₀ t) * (M.ε (k : ℤ) ω s - m₀ s) -
          (M.ε (k : ℤ) ω t - m₀ t) * (b s - m₀ s) -
          (b t - m₀ t) * (M.ε (k : ℤ) ω s - m₀ s) + (b t - m₀ t) * (b s - m₀ s) := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_m, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_ne]; ring
  have hemp_meas (n : ℕ) : Measurable (fun ω ↦ hatGammaKernelC (fun k ↦ M.ε (k : ℤ) ω) n) := by
    rw [ContinuousMap.measurable_iff_eval]
    rintro ⟨t, s⟩
    simp only [hatGammaKernelC_apply, hatGammaC_def, hatMeanEpsC_apply]
    have hmt (u : unitInterval) (j : ℕ) : Measurable (fun ω ↦ M.ε (j : ℤ) ω u) :=
      (ContinuousMap.measurable_eval u).comp (M.measurable_ε (j : ℤ))
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      ((hmt t k).sub (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hmt t j))).mul
      ((hmt s k).sub (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hmt s j))))
  have hemp_prob := tendstoInMeasure_of_tendsto_ae (fun n ↦ (hemp_meas n).aestronglyMeasurable)
    hemp_ae
  have hdiff_bound (n : ℕ) (ω : Ω) :
      ‖hatGammaKernelC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n -
          hatGammaKernelC (fun k ↦ M.ε (k : ℤ) ω) n‖ ≤
        ‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ +
          2 * √‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ *
            √‖hatGammaKernelC (fun k ↦ M.ε (k : ℤ) ω) n‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨t, s⟩ ↦ ?_
    rw [ContinuousMap.sub_apply, hatGammaKernelC_apply, hatGammaKernelC_apply, Real.norm_eq_abs]
    let ε_k : ℕ → C(unitInterval, ℝ) := fun k ↦ M.ε (k : ℤ) ω
    let δ_k : ℕ → C(unitInterval, ℝ) := fun k ↦ E.ρHat n ω (M.X (k : ℤ) ω) - M.ρ (M.X (k : ℤ) ω)
    let u_k (k : ℕ) (x : unitInterval) : ℝ := ε_k k x - hatMeanEpsC ε_k n x
    let d_k (k : ℕ) (x : unitInterval) : ℝ := δ_k k x - hatMeanEpsC δ_k n x
    have hres (j : ℕ) : hatEps E.ρHat M.X M.Y n j ω = ε_k j - δ_k j := by
      ext x; simp only [hatEps_apply, RegressionModel.Y_apply, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, ε_k, δ_k]; ring
    have hmean_ts (x : unitInterval) :
        hatMeanEpsC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n x =
          hatMeanEpsC ε_k n x - hatMeanEpsC δ_k n x := by
      simp only [hatMeanEpsC_apply, hres, ContinuousMap.sub_apply, Finset.sum_sub_distrib, mul_sub]
    have hsplit : hatGammaC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n t s - hatGammaC ε_k n t s =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (d_k k t * d_k k s - u_k k t * d_k k s - d_k k t * u_k k s) := by
      simp only [hatGammaC_def]
      simp_rw [hmean_ts, hres, ContinuousMap.sub_apply]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [u_k, d_k]; ring
    have hd_sq (x : unitInterval) :
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, d_k k x ^ 2 ≤
          ‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ := by
      have h1 : ∑ k ∈ Finset.range n, d_k k x ^ 2 ≤ ∑ k ∈ Finset.range n, δ_k k x ^ 2 := by
        simpa only [d_k, hatMeanEpsC_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] using
          sum_sub_mean_norm_sq_le (fun k ↦ (δ_k k x : ℝ)) n
      calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, d_k k x ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, δ_k k x ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = empiricalPredErrKernelC M.ρ E.ρHat M.X n ω (x, x) := by
            rw [empiricalPredErrKernelC_apply]; congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [δ_k, ContinuousMap.sub_apply, sq]
        _ ≤ ‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ :=
            (le_abs_self _).trans ((empiricalPredErrKernelC M.ρ E.ρHat M.X n ω).norm_coe_le_norm _)
    have hu_sq (x : unitInterval) :
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u_k k x ^ 2 ≤ ‖hatGammaKernelC ε_k n‖ := by
      rw [show (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u_k k x ^ 2 = hatGammaKernelC ε_k n (x, x) by
        simp only [hatGammaKernelC_apply, hatGammaC_def, u_k, sq]]
      exact (le_abs_self _).trans ((hatGammaKernelC ε_k n).norm_coe_le_norm (x, x))
    have hsum_abs : |∑ k ∈ Finset.range n,
        (d_k k t * d_k k s - u_k k t * d_k k s - d_k k t * u_k k s)| ≤
        (∑ k ∈ Finset.range n, |d_k k t| * |d_k k s|) +
          (∑ k ∈ Finset.range n, |u_k k t| * |d_k k s|) +
          (∑ k ∈ Finset.range n, |d_k k t| * |u_k k s|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := abs_sub (d_k k t * d_k k s - u_k k t * d_k k s) (d_k k t * u_k k s)
      have h2 := abs_sub (d_k k t * d_k k s) (u_k k t * d_k k s)
      simp only [abs_mul] at h1 h2 ⊢; linarith
    have hcs1 : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |d_k k t| * |d_k k s| ≤
        ‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ := by
      have h2 := hd_sq t; have h3 := hd_sq s
      calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |d_k k t| * |d_k k s|
          ≤ √‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ *
              √‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ :=
            (inv_sum_mul_le_sqrt (fun k ↦ d_k k t) (fun k ↦ d_k k s) n).trans (by gcongr)
        _ = ‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ := Real.mul_self_sqrt (norm_nonneg _)
    have hcs2 : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |u_k k t| * |d_k k s| ≤
        √‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ * √‖hatGammaKernelC ε_k n‖ := by
      have h2 := hu_sq t; have h3 := hd_sq s
      rw [mul_comm √‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖]
      exact (inv_sum_mul_le_sqrt (fun k ↦ u_k k t) (fun k ↦ d_k k s) n).trans (by gcongr)
    have hcs3 : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |d_k k t| * |u_k k s| ≤
        √‖empiricalPredErrKernelC M.ρ E.ρHat M.X n ω‖ * √‖hatGammaKernelC ε_k n‖ := by
      have h2 := hd_sq t; have h3 := hu_sq s
      exact (inv_sum_mul_le_sqrt (fun k ↦ d_k k t) (fun k ↦ u_k k s) n).trans (by gcongr)
    rw [hsplit, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, _|
        ≤ (n : ℝ)⁻¹ * (_ + _ + _) :=
          mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |d_k k t| * |d_k k s|) +
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |u_k k t| * |d_k k s|) +
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |d_k k t| * |u_k k s|) := by ring
      _ ≤ _ := by linarith
  exact tendstoInMeasure_of_quad_bound (fun _ _ ↦ norm_nonneg _) hpred hemp_prob hdiff_bound

theorem measurable_gaussNoiseLawC
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M) (n : ℕ) :
    Measurable (fun ω ↦
      (gaussNoiseLawC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n).toProbabilityMeasure) := by
  have hρHat_X (k : ℕ) : Measurable (fun ω ↦ E.ρHat n ω (M.X (k : ℤ) ω)) :=
    ((E.measurable_ρHat_uncurry n).mono (MeasurableSpace.prod_mono (E.sampleSigma_le n) le_rfl)
      le_rfl).comp (measurable_id.prodMk (M.measurable_X (k : ℤ)))
  have hhatEps_meas (k : ℕ) : Measurable (fun ω ↦ hatEps E.ρHat M.X M.Y n k ω) := by
    simp only [hatEps_apply]; exact (M.measurable_Y (k : ℤ)).sub (hρHat_X k)
  let F : Ω × (Fin n → ℝ) → C(unitInterval, ℝ) :=
    fun p ↦ gaussResidualNoiseMapC (fun k ↦ hatEps E.ρHat M.X M.Y n k p.1) n p.2
  have hF_meas : Measurable F := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    have hterm (k : Fin n) : Measurable (fun p : Ω × (Fin n → ℝ) ↦
        p.2 k * (hatEps E.ρHat M.X M.Y n k.1 p.1 t -
          hatMeanEpsC (fun j ↦ hatEps E.ρHat M.X M.Y n j p.1) n t)) := by
      have hz : Measurable (fun p : Ω × (Fin n → ℝ) ↦ p.2 k) :=
        (measurable_pi_apply k).comp measurable_snd
      have hr : Measurable (fun p : Ω × (Fin n → ℝ) ↦ hatEps E.ρHat M.X M.Y n k.1 p.1 t) :=
        (ContinuousMap.measurable_eval t).comp ((hhatEps_meas k.1).comp measurable_fst)
      have hm : Measurable (fun p : Ω × (Fin n → ℝ) ↦
          hatMeanEpsC (fun j ↦ hatEps E.ρHat M.X M.Y n j p.1) n t) := by
        simp only [hatMeanEpsC_apply]
        exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          (ContinuousMap.measurable_eval t).comp ((hhatEps_meas j).comp measurable_fst))
      exact hz.mul (hr.sub hm)
    simp only [F, gaussResidualNoiseMapC_apply]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hterm k)
  refine (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_).subtype_mk
  have heq (ω : Ω) :
      gaussNoiseLawC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n s =
        ∫⁻ z : Fin n → ℝ, (F ⁻¹' s).indicator (fun _ ↦ 1) (ω, z) ∂stdNormalFinMeasure n := by
    rw [gaussNoiseLawC_def, Measure.map_apply (measurable_gaussResidualNoiseMapC _ n) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_gaussResidualNoiseMapC _ n))]
    rfl
  simp_rw [heq]
  exact (measurable_one.indicator (hs.preimage hF_meas)).lintegral_prod_right'

theorem isProbabilityMeasure_bind_gaussNoiseLawC
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M) (n : ℕ) :
    IsProbabilityMeasure
      (P.bind (fun ω ↦ gaussNoiseLawC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n)) :=
  isProbabilityMeasure_bind
    (measurable_gaussNoiseLawC M E n).subtype_val.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

private lemma integral_finset_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (I : Finset α) (f : α → ℝ) :
    IsFiniteMeasure (∑ j ∈ I, Measure.dirac j) ∧
      Integrable f (∑ j ∈ I, Measure.dirac j) ∧
      ∫ x, f x ∂(∑ j ∈ I, Measure.dirac j) = ∑ j ∈ I, f j := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨inferInstance, integrable_zero_measure, by simp⟩
  | @insert a s ha ih =>
    have : IsFiniteMeasure (∑ j ∈ s, Measure.dirac j) := ih.1
    rw [Finset.sum_insert ha]
    have hint_a : Integrable f (Measure.dirac a) := integrable_dirac (by simp : ‖f a‖ₑ < ∞)
    refine ⟨inferInstance, hint_a.add_measure ih.2.1, ?_⟩
    rw [integral_add_measure hint_a ih.2.1, integral_dirac, ih.2.2, Finset.sum_insert ha]

private lemma inner_indicatorConstLp_toLp_dirac
    (I : Finset unitInterval) {u : unitInterval} (hu : u ∈ I) (γ : C(unitInterval, ℝ))
    (hfin : IsFiniteMeasure (∑ j ∈ I, Measure.dirac j)) :
    let μ := ∑ j ∈ I, Measure.dirac j
    ⟪(indicatorConstLp 2 (measurableSet_singleton u) (measure_ne_top μ _) (1 : ℝ) :
        MeasureTheory.Lp ℝ 2 μ), ContinuousMap.toLp 2 μ ℝ γ⟫_ℝ = γ u := by
  classical
  intro μ
  rw [L2.inner_def]
  have hcongr : (fun t ↦ inner ℝ
      ((indicatorConstLp 2 (measurableSet_singleton u) (measure_ne_top μ _) (1 : ℝ) :
        MeasureTheory.Lp ℝ 2 μ) t)
      ((ContinuousMap.toLp 2 μ ℝ γ) t)) =ᵐ[μ]
      fun t ↦ ({u} : Set unitInterval).indicator (fun _ ↦ (1 : ℝ)) t * γ t := by
    filter_upwards [indicatorConstLp_coeFn (E := ℝ) (hs := measurableSet_singleton u)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) γ] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr, (integral_finset_dirac I _).2.2]
  rw [Finset.sum_eq_single u (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hu h)]
  simp

private lemma hatGammaC_self_nonneg (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t : unitInterval) :
    0 ≤ hatGammaC r n t t := by
  rw [hatGammaC_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

private lemma isPositive_empiricalCovarianceNuclear_const
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : ℕ → H) (n : ℕ) :
    (empiricalCovarianceNuclear (fun k (_ : Unit) ↦ v k) n ()).toContinuousLinearMap.IsPositive
    := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, toContinuousLinearMap_empiricalCovarianceNuclear_apply,
      inner_smul_left, inner_smul_right, sum_inner, inner_sum, Finset.mul_sum,
      RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm x, mul_comm (⟪_, y⟫_ℝ)]
  · change 0 ≤ ⟪(empiricalCovarianceNuclear (fun k (_ : Unit) ↦ v k) n ()).toContinuousLinearMap x,
      x⟫_ℝ
    simp only [toContinuousLinearMap_empiricalCovarianceNuclear_apply, inner_smul_left,
      RCLike.conj_to_real, sum_inner]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)

private lemma dirac_lp_gaussNoiseLawC_props
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (I : Finset unitInterval) :
    HasGaussianLaw (ContinuousMap.evalFinset I) (gaussNoiseLawC r n) ∧
      (∀ t ∈ I, ∫ γ : C(unitInterval, ℝ), γ t ∂(gaussNoiseLawC r n) = 0) ∧
      (∀ t ∈ I, ∀ s ∈ I,
        cov[fun γ : C(unitInterval, ℝ) ↦ γ t, fun γ : C(unitInterval, ℝ) ↦ γ s;
          gaussNoiseLawC r n] = hatGammaC r n t s) := by
  let μ : Measure unitInterval := ∑ j ∈ I, Measure.dirac j
  have hfin : IsFiniteMeasure μ := (integral_finset_dirac I (fun _ ↦ 0)).1
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : MeasurableSpace (MeasureTheory.Lp ℝ 2 μ) := borel (MeasureTheory.Lp ℝ 2 μ)
  have : BorelSpace (MeasureTheory.Lp ℝ 2 μ) := ⟨rfl⟩
  let L : C(unitInterval, ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let φ (u : unitInterval) : MeasureTheory.Lp ℝ 2 μ :=
    indicatorConstLp 2 (measurableSet_singleton u) (measure_ne_top μ _) (1 : ℝ)
  let N := empiricalCovarianceNuclear (fun k (_ : Unit) ↦ L (r k)) n ()
  let C : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ := N.toContinuousLinearMap
  have hpos : C.IsPositive := isPositive_empiricalCovarianceNuclear_const (fun k ↦ L (r k)) n
  have htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (MeasureTheory.Lp ℝ 2 μ) (MeasureTheory.Lp ℝ 2 μ)).finiteSubmodule :=
    (TauCeti.mem_nuclearOperators_iff_mem_traceClass (𝕜 := ℝ)
      (E := MeasureTheory.Lp ℝ 2 μ) (F := MeasureTheory.Lp ℝ 2 μ)).1 N.toContinuousLinearMap_mem
  have hpt (u : unitInterval) (hu : u ∈ I) (γ : C(unitInterval, ℝ)) : γ u = ⟪φ u, L γ⟫_ℝ :=
    (inner_indicatorConstLp_toLp_dirac I hu γ hfin).symm
  have hlaw : HasLaw L (ProbabilityTheory.hilbertGaussian 0 C) (gaussNoiseLawC r n) :=
    ⟨L.continuous.measurable.aemeasurable, map_toLp_gaussNoiseLawC_eq_hilbertGaussian μ r n⟩
  refine ⟨?_, ?_, ?_⟩
  · let Φ : MeasureTheory.Lp ℝ 2 μ →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i : I ↦ innerSL ℝ (φ i.1)
    have hL_gauss : HasGaussianLaw L (gaussNoiseLawC r n) :=
      ⟨hlaw.aemeasurable, by rw [hlaw.map_eq]; infer_instance⟩
    have hcomp : ContinuousMap.evalFinset I = Φ ∘ L := by
      ext γ i
      simp only [Function.comp_apply, ContinuousMap.evalFinset_apply, Φ,
        ContinuousLinearMap.pi_apply, innerSL_apply_apply]
      exact hpt i.1 i.2 γ
    rw [hcomp]
    exact hL_gauss.map Φ
  · intro t ht
    calc ∫ γ : C(unitInterval, ℝ), γ t ∂(gaussNoiseLawC r n)
        = ∫ γ : C(unitInterval, ℝ), ⟪φ t, L γ⟫_ℝ ∂(gaussNoiseLawC r n) :=
          integral_congr_ae (ae_of_all _ (hpt t ht))
      _ = ∫ u : MeasureTheory.Lp ℝ 2 μ, ⟪φ t, u⟫_ℝ ∂((gaussNoiseLawC r n).map L) :=
          (integral_map L.continuous.measurable.aemeasurable
            (innerSL ℝ (φ t)).continuous.measurable.aestronglyMeasurable).symm
      _ = 0 := by
          rw [hlaw.map_eq, show (fun u : MeasureTheory.Lp ℝ 2 μ ↦ ⟪φ t, u⟫_ℝ) =
              innerSL ℝ (φ t) from rfl,
            ContinuousLinearMap.integral_comp_id_comm
              (IsGaussian.memLp_two_id.integrable one_le_two) (innerSL ℝ (φ t)),
            integral_hilbertGaussian, map_zero]
  · intro t ht s hs
    have hcov_eq : cov[fun γ ↦ γ t, fun γ ↦ γ s; gaussNoiseLawC r n] =
        cov[fun u ↦ ⟪φ t, u⟫_ℝ, fun u ↦ ⟪φ s, u⟫_ℝ; ProbabilityTheory.hilbertGaussian 0 C] := by
      simp_rw [fun γ ↦ hpt t ht γ, fun γ ↦ hpt s hs γ]
      exact hlaw.covariance_fun_comp (f := fun u ↦ ⟪φ t, u⟫_ℝ) (g := fun u ↦ ⟪φ s, u⟫_ℝ)
        (innerSL ℝ (φ t)).continuous.measurable.aemeasurable
        (innerSL ℝ (φ s)).continuous.measurable.aemeasurable
    rw [hcov_eq, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      ← inner_centeredCovarianceOperator, centeredCovarianceOperator_hilbertGaussian 0 hpos htc]
    have hC_apply : ⟪C (φ t), φ s⟫_ℝ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ⟪φ t, L (r k) - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, L (r j)⟫_ℝ *
          ⟪φ s, L (r k) - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, L (r j)⟫_ℝ := by
      simp only [C, N, toContinuousLinearMap_empiricalCovarianceNuclear_apply, inner_smul_left,
        sum_inner, RCLike.conj_to_real]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (φ t), real_inner_comm (φ s)]
    have hL_diff (k : ℕ) (u : unitInterval) (hu : u ∈ I) :
        ⟪φ u, L (r k) - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, L (r j)⟫_ℝ =
          r k u - hatMeanEpsC r n u := by
      have hmean : (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, L (r j) = L (hatMeanEpsC r n) := by
        simp [hatMeanEpsC_def, map_smul, map_sum]
      rw [hmean, ← map_sub, ← hpt u hu, ContinuousMap.sub_apply]
    rw [hC_apply, hatGammaC_def]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hL_diff k t ht, hL_diff k s hs]

private lemma hasGaussianLaw_evalFinset_gaussNoiseLawC
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (I : Finset unitInterval) :
    HasGaussianLaw (ContinuousMap.evalFinset I) (gaussNoiseLawC r n) :=
  (dirac_lp_gaussNoiseLawC_props r n I).1

private lemma hasGaussianLaw_eval_gaussNoiseLawC
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t : unitInterval) :
    HasGaussianLaw (fun γ : C(unitInterval, ℝ) ↦ γ t) (gaussNoiseLawC r n) := by
  let I : Finset unitInterval := {t}
  have hcomp : (fun γ : C(unitInterval, ℝ) ↦ γ t) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨t, Finset.mem_singleton_self t⟩ ∘
        ContinuousMap.evalFinset I := by
    ext γ; simp [ContinuousMap.evalFinset_apply]
  rw [hcomp]
  exact (hasGaussianLaw_evalFinset_gaussNoiseLawC r n I).map _

private lemma integral_eval_gaussNoiseLawC
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t : unitInterval) :
    ∫ γ : C(unitInterval, ℝ), γ t ∂(gaussNoiseLawC r n) = 0 :=
  (dirac_lp_gaussNoiseLawC_props r n {t}).2.1 t (Finset.mem_singleton_self t)

private lemma cov_eval_gaussNoiseLawC
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t s : unitInterval) :
    cov[fun γ : C(unitInterval, ℝ) ↦ γ t, fun γ : C(unitInterval, ℝ) ↦ γ s;
      gaussNoiseLawC r n] = hatGammaC r n t s :=
  (dirac_lp_gaussNoiseLawC_props r n {t, s}).2.2 t (Finset.mem_insert_self t {s}) s
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self s))

private lemma map_eval_gaussNoiseLawC
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (t : unitInterval) :
    (gaussNoiseLawC r n).map (fun γ : C(unitInterval, ℝ) ↦ γ t) =
      ProbabilityTheory.gaussianReal 0 ⟨hatGammaC r n t t, hatGammaC_self_nonneg r n t⟩ := by
  have hg := hasGaussianLaw_eval_gaussNoiseLawC r n t
  rw [hg.map_eq_gaussianReal, integral_eval_gaussNoiseLawC,
    ← covariance_self (ContinuousMap.measurable_eval t).aemeasurable, cov_eval_gaussNoiseLawC]
  congr 1; exact NNReal.coe_injective (Real.coe_toNNReal _ (hatGammaC_self_nonneg r n t))

private lemma tendsto_gaussNoiseLawC_of_tendsto_kernel
    {r : ℕ → ℕ → C(unitInterval, ℝ)} {m : ℕ → ℕ}
    {ν₀ : ProbabilityMeasure C(unitInterval, ℝ)}
    {Γ : C(unitInterval × unitInterval, ℝ)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {εstar : Ω → C(unitInterval, ℝ)} (hε_meas : Measurable εstar)
    [IsGaussian (P.map εstar)] (hmean : ∫ ω, εstar ω ∂P = 0)
    (hν₀ : ν₀ = (P.map εstar).toProbabilityMeasure)
    (hΓ : Γ = covKernelC (P.map εstar))
    {R α : ℝ} (hα_pos : 0 < α)
    (hcov : Tendsto (fun k ↦ hatGammaKernelC (r k) (m k)) atTop (𝓝 Γ))
    (hhold : ∀ k (t s : unitInterval),
      varDiffHatGammaC (r k) (m k) t s ≤ R ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α)) :
    Tendsto (fun k ↦ (gaussNoiseLawC (r k) (m k)).toProbabilityMeasure) atTop (𝓝 ν₀) := by
  let μs : ℕ → ProbabilityMeasure C(unitInterval, ℝ) :=
    fun k ↦ (gaussNoiseLawC (r k) (m k)).toProbabilityMeasure
  obtain ⟨B, hB⟩ := hcov.norm.bddAbove_range
  let B₀ : ℝ := max B 0 + 1
  have hB₀_pos : 0 < B₀ := by positivity
  have h0_le (k : ℕ) : hatGammaC (r k) (m k) 0 0 ≤ B₀ := by
    have h1 := (hatGammaKernelC (r k) (m k)).norm_coe_le_norm (0, 0)
    have h2 : ‖hatGammaKernelC (r k) (m k)‖ ≤ B := hB ⟨k, rfl⟩
    rw [hatGammaKernelC_apply, Real.norm_eq_abs] at h1
    linarith [le_abs_self (hatGammaC (r k) (m k) 0 0), le_max_left B 0]
  have h0_tight : IsTightMeasureSet
      (Set.range fun k ↦ (gaussNoiseLawC (r k) (m k)).map (fun γ ↦ γ 0)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    let ε_r : ℝ := ε.toReal
    have hε_pos : 0 < ε_r := ENNReal.toReal_pos hε.ne' hε_top
    let M : ℝ := √(B₀ / ε_r)
    have hM_pos : 0 < M := Real.sqrt_pos.mpr (div_pos hB₀_pos hε_pos)
    refine ⟨Metric.closedBall (0 : ℝ) M, isCompact_closedBall 0 M, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [map_eval_gaussNoiseLawC]
    let v : ℝ≥0 := ⟨hatGammaC (r k) (m k) 0 0, hatGammaC_self_nonneg (r k) (m k) 0⟩
    change (gaussianReal 0 v) (Metric.closedBall (0 : ℝ) M)ᶜ ≤ ε
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((IsGaussian.memLp_two_id (μ := gaussianReal 0 v)).integrable_norm_pow (by norm_num)) (M ^ 2)
    have hsq_eq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = v := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
    simp only [id_eq, Real.norm_eq_abs, sq_abs] at hmk
    rw [hsq_eq] at hmk
    have hsub : (Metric.closedBall (0 : ℝ) M)ᶜ ⊆ {x : ℝ | M ^ 2 ≤ x ^ 2} := by
      intro x hx
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
      rw [Set.mem_ofPred_eq, ← sq_abs x]
      exact pow_le_pow_left₀ hM_pos.le hx.le 2
    have hreal : (gaussianReal 0 v).real (Metric.closedBall (0 : ℝ) M)ᶜ ≤ ε_r := by
      have h1 : M ^ 2 * (gaussianReal 0 v).real (Metric.closedBall (0 : ℝ) M)ᶜ ≤ B₀ :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg M)).trans
          (hmk.trans (h0_le k))
      rw [Real.sq_sqrt (div_pos hB₀_pos hε_pos).le] at h1
      have h2 := (le_div_iff₀' (div_pos hB₀_pos hε_pos)).mpr h1
      rwa [div_div_eq_mul_div, mul_comm B₀ ε_r, mul_div_cancel_right₀ _ hB₀_pos.ne'] at h2
    have : IsProbabilityMeasure (gaussianReal 0 v) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v
    rw [← ofReal_measureReal (measure_ne_top (gaussianReal 0 v) _)]
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal hε_top)
  let q : ℕ := ⌊1 / (2 * α)⌋₊ + 1
  have h2qα : 1 < (2 * q : ℝ) * α := by
    have h1 : 1 / (2 * α) < (q : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (1 / (2 * α))
    have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * α)).mp h1
    linarith
  let K : ℝ := R ^ (2 * q) * ((2 * q - 1).doubleFactorial : ℝ)
  have hK_nn : 0 ≤ K := mul_nonneg ((even_two_mul q).pow_nonneg R) (Nat.cast_nonneg _)
  have htight : IsTightMeasureSet (Set.range fun k ↦ (μs k : Measure C(unitInterval, ℝ))) := by
    have hrange : (Set.range fun k ↦ (μs k : Measure C(unitInterval, ℝ))) =
        Set.range fun k ↦ (gaussNoiseLawC (r k) (m k)).map id := by
      ext ν; simp [μs]
    rw [hrange]
    refine isTightMeasureSet_continuousMap_Icc_of_integral_moment_bound (a := 0) (b := 1)
      (β := ((2 * q : ℕ) : ℝ)) (γ := (2 * q : ℝ) * α) (K := K) zero_lt_one
      (by positivity) h2qα hK_nn 0
      (Ω := fun _ ↦ C(unitInterval, ℝ))
      (P := fun k ↦ gaussNoiseLawC (r k) (m k))
      (W := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id) h0_tight ?_ ?_
    · intro k s t
      have hm_diff : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ s - γ t) := by fun_prop
      have hgauss : HasGaussianLaw (fun γ : C(unitInterval, ℝ) ↦ γ s - γ t)
          (gaussNoiseLawC (r k) (m k)) :=
        ⟨hm_diff.aemeasurable, by
          rw [map_sub_eval_gaussNoiseLawC]
          exact ProbabilityTheory.isGaussian_gaussianReal 0 _⟩
      have hmem : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ s - γ t) ((2 * q : ℕ) : ℝ≥0∞)
          (gaussNoiseLawC (r k) (m k)) :=
        hgauss.memLp (ENNReal.natCast_ne_top (2 * q))
      simpa only [id_eq, Real.rpow_natCast, Real.norm_eq_abs] using
        hmem.integrable_norm_pow (by positivity : 2 * q ≠ 0)
    · intro k s t
      have hm_diff : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ s - γ t) := by fun_prop
      have hpow_eq : (fun γ : C(unitInterval, ℝ) ↦ |γ s - γ t| ^ ((2 * q : ℕ) : ℝ)) =
          fun γ ↦ (γ s - γ t) ^ (2 * q) := by
        ext γ; rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
      dsimp only [id_eq]
      rw [hpow_eq]
      have hmap_int : ∫ γ, (γ s - γ t) ^ (2 * q) ∂(gaussNoiseLawC (r k) (m k)) =
          ∫ x, (x - 0) ^ (2 * q) ∂((gaussNoiseLawC (r k) (m k)).map (fun γ ↦ γ s - γ t)) := by
        rw [integral_map hm_diff.aemeasurable (by fun_prop)]; simp
      have hrhs_eq :
          (R ^ 2 * |(s : ℝ) - (t : ℝ)| ^ (2 * α)) ^ q * ((2 * q - 1).doubleFactorial : ℝ) =
            K * |(s : ℝ) - (t : ℝ)| ^ ((2 * q : ℝ) * α) := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (|(s : ℝ) - (t : ℝ)| ^ (2 * α)) q,
          ← Real.rpow_mul (abs_nonneg _)]
        have hpow : (2 * α) * (q : ℝ) = (2 * q : ℝ) * α := by ring
        rw [hpow]
        dsimp only [K]
        ring
      let v : ℝ≥0 := ⟨varDiffHatGammaC (r k) (m k) s t, varDiffHatGammaC_nonneg _ _ _ _⟩
      have hsub_eq : (gaussNoiseLawC (r k) (m k)).map (fun γ ↦ γ s - γ t) = gaussianReal 0 v :=
        map_sub_eval_gaussNoiseLawC (r k) (m k) s t
      calc ∫ γ, (γ s - γ t) ^ (2 * q) ∂(gaussNoiseLawC (r k) (m k))
          = ∫ x, (x - 0) ^ (2 * q) ∂gaussianReal 0 v := by rw [hmap_int, hsub_eq]
        _ = (v : ℝ) ^ q * ((2 * q - 1).doubleFactorial : ℝ) :=
            TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v q
        _ ≤ (R ^ 2 * |(s : ℝ) - (t : ℝ)| ^ (2 * α)) ^ q * ((2 * q - 1).doubleFactorial : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (varDiffHatGammaC_nonneg _ _ _ _) (hhold k s t) q
        _ = K * |(s : ℝ) - (t : ℝ)| ^ ((2 * q : ℝ) * α) := hrhs_eq
  rw [hν₀, ProbabilityMeasure.tendsto_continuousMap_iff_isTightMeasureSet_and_forall_finset]
  refine ⟨htight, fun I ↦ ?_⟩
  let hLp_map : MemLp id 2 (P.map εstar) := IsGaussian.memLp_two_id
  have hmean_id : ∫ γ : C(unitInterval, ℝ), γ ∂(P.map εstar) = 0 := by
    change ∫ γ : C(unitInterval, ℝ), id γ ∂(P.map εstar) = 0
    rw [integral_map hε_meas.aemeasurable aestronglyMeasurable_id]
    simp_rw [id_eq]; exact hmean
  have hmean_star (i : unitInterval) : ∫ γ : C(unitInterval, ℝ), γ i ∂(P.map εstar) = 0 := by
    have h1 := (ContinuousMap.evalCLM ℝ i).integral_comp_comm (hLp_map.integrable one_le_two)
    simpa [ContinuousMap.evalCLM_apply, hmean_id] using h1
  have hmem_star (u : unitInterval) :
      MemLp (fun γ : C(unitInterval, ℝ) ↦ γ u) 2 (P.map εstar) :=
    ((IsGaussian.hasGaussianLaw_id (μ := P.map εstar)).map
      (ContinuousMap.evalCLM ℝ u)).memLp_two
  have hcov_star (i j : unitInterval) :
      cov[fun γ : C(unitInterval, ℝ) ↦ γ i, fun γ ↦ γ j; P.map εstar] = Γ (i, j) := by
    rw [covariance_eq_sub (hmem_star i) (hmem_star j)]
    simp_rw [Pi.mul_apply, hmean_star, mul_zero, sub_zero]
    rw [hΓ, covKernelC_apply_of_mean_zero (P.map εstar) hLp_map hmean_id]
  have hgauss_star : HasGaussianLaw (ContinuousMap.evalFinset I) (P.map εstar) := by
    let evI : C(unitInterval, ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i : I ↦ ContinuousMap.evalCLM ℝ i.1
    have hcomp : ContinuousMap.evalFinset I = evI ∘ id := by
      ext γ i; simp [evI, ContinuousMap.evalFinset_apply]
    rw [hcomp]
    exact (IsGaussian.hasGaussianLaw_id (μ := P.map εstar)).map evI
  have hcov_fdd (i j : I) :
      Tendsto (fun k ↦ cov[fun γ ↦ ContinuousMap.evalFinset I γ i,
        fun γ ↦ ContinuousMap.evalFinset I γ j; gaussNoiseLawC (r k) (m k)]) atTop
        (𝓝 cov[fun γ ↦ ContinuousMap.evalFinset I γ i,
          fun γ ↦ ContinuousMap.evalFinset I γ j; P.map εstar]) := by
    simp only [ContinuousMap.evalFinset_apply, cov_eval_gaussNoiseLawC, hcov_star]
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, hatGammaKernelC_apply] using
      ((ContinuousMap.evalCLM ℝ (i.1, j.1)).continuous.tendsto Γ).comp hcov
  have htend_fdd := ProbabilityTheory.tendsto_gaussian_finset_of_tendsto_covariance
    (fun k ↦ hasGaussianLaw_evalFinset_gaussNoiseLawC (r k) (m k) I) hgauss_star
    (fun k i ↦ by
      simpa only [ContinuousMap.evalFinset_apply] using
        integral_eval_gaussNoiseLawC (r k) (m k) i.1)
    (fun i ↦ by simpa only [ContinuousMap.evalFinset_apply] using hmean_star i.1) hcov_fdd
  have hmap_k (k : ℕ) : (μs k).map (ContinuousMap.evalFinset I) =
      ((gaussNoiseLawC (r k) (m k)).map (ContinuousMap.evalFinset I)).toProbabilityMeasure :=
    let _ : IsProbabilityMeasure ((gaussNoiseLawC (r k) (m k)).map (ContinuousMap.evalFinset I)) :=
      (Measure.isProbabilityMeasure_map_iff
        (ContinuousMap.measurable_evalFinset I).aemeasurable).mpr inferInstance
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        Measure.coe_toProbabilityMeasure]
  have hmap_0 : ((P.map εstar).toProbabilityMeasure).map (ContinuousMap.evalFinset I) =
      ((P.map εstar).map (ContinuousMap.evalFinset I)).toProbabilityMeasure :=
    let _ : IsProbabilityMeasure ((P.map εstar).map (ContinuousMap.evalFinset I)) :=
      (Measure.isProbabilityMeasure_map_iff
        (ContinuousMap.measurable_evalFinset I).aemeasurable).mpr inferInstance
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        Measure.coe_toProbabilityMeasure]
  rw [hmap_0]
  exact htend_fdd.congr fun k ↦ (hmap_k k).symm

/-- **Conditional Gaussian noise convergence in probability (`l:noiseconvDcont`, `C[0, 1]`):**
under `ContinuousGaussConsistency` and centered Gaussian errors in `C(unitInterval, ℝ)`, the
conditional path-space Gaussian law `gaussNoiseLawC` converges in `P`-probability in the
Lévy–Prokhorov metric to `P.map M.εstar`. -/
theorem tendstoInMeasure_gaussNoiseLawC
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y) :
    TendstoInMeasure P
      (fun n ω ↦ LevyProkhorov.ofMeasure
        ((gaussNoiseLawC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n).toProbabilityMeasure))
      atTop (fun _ ↦ LevyProkhorov.ofMeasure ((P.map M.εstar).toProbabilityMeasure)) := by
  rw [continuousGaussConsistency_iff] at hcons
  let ν₀ : ProbabilityMeasure C(unitInterval, ℝ) := (P.map M.εstar).toProbabilityMeasure
  let ν : ℕ → Ω → ProbabilityMeasure C(unitInterval, ℝ) :=
    fun n ω ↦ (gaussNoiseLawC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n).toProbabilityMeasure
  let Γ : C(unitInterval × unitInterval, ℝ) := covKernelC (P.map M.εstar)
  obtain ⟨α, M_V, C, hα_pos, _, hM_pos, hM_int, hM_bd, hhold⟩ := hcons.2
  have hgam := tendstoInMeasure_hatGammaC M E hcons.1
  have hnhds : ∀ U ∈ 𝓝 ν₀, Tendsto (fun n ↦ P {ω | ν n ω ∉ U}) atTop (𝓝 0) := by
    intro U hU
    obtain ⟨V, hVU, hV_open, hν₀V⟩ := mem_nhds_iff.mp hU
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨0, fun _ _ ↦ le_top⟩
    let η : ℝ := ε.toReal
    have hη_pos : 0 < η := ENNReal.toReal_pos hε.ne' hε_top
    let R : ℝ := (max C 0 + 1) / (η / 2)
    have hR_pos : 0 < R := by positivity
    have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
        ∀ (m : ℕ) (r : ℕ → C(unitInterval, ℝ)),
          dist (hatGammaKernelC r m) Γ < δ →
          (∀ t s : unitInterval, varDiffHatGammaC r m t s ≤ R ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α)) →
          (gaussNoiseLawC r m).toProbabilityMeasure ∈ V := by
      by_contra hnot
      push Not at hnot
      have hchoice (k : ℕ) : ∃ (m : ℕ) (r : ℕ → C(unitInterval, ℝ)),
          dist (hatGammaKernelC r m) Γ < 1 / ((k : ℝ) + 1) ∧
          (∀ t s : unitInterval,
            varDiffHatGammaC r m t s ≤ R ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α)) ∧
          (gaussNoiseLawC r m).toProbabilityMeasure ∉ V := hnot (1 / ((k : ℝ) + 1)) (by positivity)
      choose m_k r_k hk_dist hk_hold hk_out using hchoice
      have hconv : Tendsto (fun k ↦ hatGammaKernelC (r_k k) (m_k k)) atTop (𝓝 Γ) := by
        rw [Metric.tendsto_atTop]
        intro τ hτ
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hτ
        refine ⟨K, fun k hk ↦ (hk_dist k).trans_le ?_⟩
        exact (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hK.le
      have htend := tendsto_gaussNoiseLawC_of_tendsto_kernel M.measurable_εstar hmean rfl rfl
        hα_pos hconv hk_hold
      obtain ⟨k, hk⟩ := (htend.eventually (hV_open.mem_nhds hν₀V)).exists
      exact hk_out k hk
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := hδ_exists
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp ((tendstoInMeasure_iff_dist.mp hgam) δ hδ_pos))
      (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη_pos))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmarkov_MV : P {ω | R ≤ M_V n ω} ≤ ENNReal.ofReal (η / 2) := by
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ (hM_pos n ω).le) (hM_int n) R
      have hreal : P.real {ω | R ≤ M_V n ω} ≤ η / 2 := by
        have h1 : R * P.real {ω | R ≤ M_V n ω} ≤ max C 0 + 1 :=
          hmk.trans ((hM_bd n).trans (by linarith [le_max_left C 0]))
        have h2 := (le_div_iff₀' hR_pos).mpr h1
        have hR_eq : (max C 0 + 1) / R = η / 2 := by
          dsimp only [R]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity)]
        exact h2.trans_eq hR_eq
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hnull_hold : P {ω | ¬ ∀ t s : unitInterval,
        varDiffHatGammaC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n t s ≤
          M_V n ω ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α)} = 0 := ae_iff.mp (hhold n)
    have hsub : {ω | ν n ω ∉ U} ⊆ {ω | R ≤ M_V n ω} ∪
        {ω | δ ≤ dist (hatGammaKernelC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n) Γ} ∪
        {ω | ¬ ∀ t s : unitInterval,
          varDiffHatGammaC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n t s ≤
            M_V n ω ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α)} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hnot
      have hhold_ω (t s : unitInterval) :
          varDiffHatGammaC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n t s ≤
            R ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α) :=
        (hnot.2 t s).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hM_pos n ω).le hnot.1.1.le 2) (by positivity))
      exact hω (hVU (hδ_spec n _ hnot.1.2 hhold_ω))
    calc P {ω | ν n ω ∉ U}
        ≤ P (({ω | R ≤ M_V n ω} ∪ _) ∪ _) := measure_mono hsub
      _ ≤ P ({ω | R ≤ M_V n ω} ∪ _) + 0 := by rw [← hnull_hold]; exact measure_union_le _ _
      _ ≤ P {ω | R ≤ M_V n ω} + P {ω | δ ≤ dist (hatGammaKernelC _ n) Γ} := by
          rw [add_zero]; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hmarkov_MV (hN n hn)
      _ = ε := by
          rw [← ENNReal.ofReal_add (half_pos hη_pos).le (half_pos hη_pos).le, add_halves,
            ENNReal.ofReal_toReal hε_top]
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let U : Set (ProbabilityMeasure C(unitInterval, ℝ)) :=
    LevyProkhorov.ofMeasure ⁻¹' Metric.ball (LevyProkhorov.ofMeasure ν₀) ε
  have hU_nhds : U ∈ 𝓝 ν₀ :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hε)
  refine (hnhds U hU_nhds).congr' (Eventually.of_forall fun n ↦ ?_)
  congr 1; ext ω
  simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, not_lt, ν, ν₀]

/-- **Lemma `l:noiseconvDcont` (`C[0, 1]`, unconditional weak convergence):**
under `ContinuousGaussConsistency` and centered Gaussian errors in `C(unitInterval, ℝ)`, the
unconditional law of `ε^{(n)}` converges weakly in `C(unitInterval, ℝ)` to `P.map M.εstar`. -/
theorem tendsto_bind_gaussNoiseLawC
    {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ)))
    (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)]
    (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y) :
    have : ∀ n, IsProbabilityMeasure
        (P.bind (fun ω ↦ gaussNoiseLawC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n)) :=
      isProbabilityMeasure_bind_gaussNoiseLawC M E
    Tendsto (fun n ↦
        (P.bind (fun ω ↦
          gaussNoiseLawC (fun k ↦ hatEps E.ρHat M.X M.Y n k ω) n)).toProbabilityMeasure)
      atTop (𝓝 ((P.map M.εstar).toProbabilityMeasure)) := by
  simpa only [Measure.coe_toProbabilityMeasure] using
    tendsto_bind_of_tendstoInMeasure_levyProkhorov (measurable_gaussNoiseLawC M E)
      (tendstoInMeasure_gaussNoiseLawC M E hmean hcons)

end ContinuousNoiseConvergence

end

end Papers.arxiv_2105_01412
