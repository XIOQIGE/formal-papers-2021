module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Baccelli, Sanket S. Kalamkar,
   "Bandwidth Allocation and Service Differentiation in D2D Wireless Networks", arXiv:2108.11472
   (v1), https://arxiv.org/abs/2108.11472, DOI:
   https://doi.org/10.1109/INFOCOM41043.2020.9155469. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11472.BandwidthAllocation
public import Papers.arxiv_2108_11472.NetworkModel

import PaperLib.Probability.PointProcess.KingmanCharacteristic
import Papers.arxiv_2108_11472.RadialIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Success Probability Analysis for Adaptive Bandwidth Allocation

This module formalizes Section IV-A and Appendices A–B of Baccelli and Kalamkar
(`arXiv:2108.11472v1`):

1. **Product Decomposition (`lem:suc_prob_k`, `eq:suc_ki_inter`)**:
   `typeOnlySuccessProb` defines the per-type-`i` interference success probability
   $p_{\mathrm{s}}^{(k,i)}(\theta)$, and `lemma1_perTypeSuccessProb_eq_prod` proves
   $p_{\mathrm{s}}^{(k)}(\theta) = \prod_{i=1}^K p_{\mathrm{s}}^{(k,i)}(\theta)$ by applying the
   Poisson Laplace functional (`TauCeti.Probability.IsPoissonRandomMeasure.laplace_eq_neg`) and
   integrating out Rayleigh fading $h_x \sim \mathrm{Exp}(1)$.
2. **Closed-Form Power-Law Success Probability (`thm:suc_ki`, `eq:pt`, `eq:pt_cont`,
   `eq:int_suc`)**:
   `theorem1_powerLaw_typeOnlySuccessProb` evaluates the two-dimensional Laplace integral for
   $\ell(x) = \|x\|^{-\alpha}$ ($\alpha > 2$), with specializations
   `theorem1_randomBA_typeOnlySuccessProb` (Random BA),
   `theorem1_contiguousBA_typeOnlySuccessProb` (Contiguous BA), and
   `overallSuccessProb_powerLaw_eq`.
3. **Bounded Path-Loss Model and Singular Limit**:
   `boundedPathLoss_typeOnlySuccessProb` evaluates $p_{\mathrm{s}}^{(k,i)}(\theta)$ for
   $\ell(x) = (c_0 + \|x\|^\alpha)^{-1}$ ($c_0 > 0$), and
   `tendsto_boundedPathLoss_typeOnlySuccessProb_zero` proves convergence as $c_0 \to 0^+$ to the
   power-law expression.
-/

namespace Papers.arxiv_2108_11472

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Private Helpers for Marked PPP Expectation and Exponential Fading -/

private lemma ae_measure_eq_zero_of_intensity_eq_zero {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hΛ : Λ A = 0) :
    ∀ᵐ ω ∂P, N ω A = 0 := by
  have hfl := hN.hasLaw_natFloor hA (by simp [hΛ])
  have hpmf0 : ProbabilityTheory.poissonMeasure 0 {0} = 1 := by
    rw [ProbabilityTheory.poissonMeasure_singleton]
    simp
  have h0 : ∀ᵐ ω ∂P, ⌊(N ω A).toNNReal⌋₊ = 0 := by
    rw [ae_iff]
    refine (hfl.measure_eq (MeasurableSet.singleton 0).compl).trans ?_
    rw [hΛ, ENNReal.toNNReal_zero]
    change ProbabilityTheory.poissonMeasure 0 ({0} : Set ℕ)ᶜ = 0
    rw [MeasureTheory.prob_compl_eq_one_sub (MeasurableSet.singleton 0), hpmf0, tsub_self]
  filter_upwards [h0, hN.ae_natCast_natFloor_eq hA (by simp [hΛ])] with ω hω0 hωeq
  rw [← hωeq, hω0, Nat.cast_zero]

private lemma expMeasure_one_Iio_zero :
    ProbabilityTheory.expMeasure 1 (Set.Iio (0 : ℝ)) = 0 := by
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    MeasureTheory.withDensity_apply _ measurableSet_Iio]
  exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl

private lemma integral_one_sub_exp_neg_mul_expMeasure_one {a : ℝ} (ha : 0 ≤ a) :
    (∫ h : ℝ, (1 - Real.exp (-a * h)) ∂ProbabilityTheory.expMeasure 1) = 1 - (1 + a)⁻¹ := by
  have h1a : 0 < 1 + a := by linarith
  change (∫ h : ℝ, (1 - Real.exp (-a * h))
    ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal 1 x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
      (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun h : ℝ ↦
      (ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal 1 h)).toReal •
        (1 - Real.exp (-a * h))) =ᵐ[volume]
      Set.indicator (Set.Ioi 0) (fun h : ℝ ↦ Real.exp (-h) - Real.exp (-(1 + a) * h)) := by
    have hne : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with h hh
    change (ProbabilityTheory.exponentialPDF 1 h).toReal • (1 - Real.exp (-a * h)) =
      Set.indicator (Set.Ioi 0) (fun h : ℝ ↦ Real.exp (-h) - Real.exp (-(1 + a) * h)) h
    by_cases hpos : 0 < h
    · have hpdf : (ProbabilityTheory.exponentialPDF 1 h).toReal = Real.exp (-h) := by
        rw [ProbabilityTheory.exponentialPDF_of_nonneg hpos.le,
          ENNReal.toReal_ofReal (by positivity)]
        simp
      simp only [Set.mem_Ioi, hpos, Set.indicator_of_mem, hpdf, smul_eq_mul]
      calc Real.exp (-h) * (1 - Real.exp (-a * h))
          = Real.exp (-h) - Real.exp (-a * h) * Real.exp (-h) := by ring
        _ = Real.exp (-h) - Real.exp (-a * h + -h) := by rw [← Real.exp_add]
        _ = Real.exp (-h) - Real.exp (-(1 + a) * h) := by congr 2; ring
    · have hneg : h < 0 := lt_of_le_of_ne (not_lt.mp hpos) hh
      rw [ProbabilityTheory.exponentialPDF_of_neg hneg]
      simp [Set.mem_Ioi, hpos]
  rw [MeasureTheory.integral_congr_ae hcongr,
    MeasureTheory.integral_indicator measurableSet_Ioi,
    MeasureTheory.integral_sub (integrableOn_exp_neg_Ioi 0)
      (integrableOn_exp_mul_Ioi (a := -(1 + a)) (by linarith) 0),
    integral_exp_neg_Ioi_zero,
    integral_exp_mul_Ioi (a := -(1 + a)) (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [h1a.ne']

private lemma isFiniteMeasure_finsetSum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (hfin : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have : IsFiniteMeasure (μ a) := hfin a (Finset.mem_insert_self _ _)
    have : IsFiniteMeasure (∑ i ∈ s, μ i) :=
      ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    infer_instance

private lemma integrable_finsetSum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hint : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact MeasureTheory.integrable_add_measure.mpr
      ⟨hint a (Finset.mem_insert_self _ _),
        ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)⟩

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hfin : ∀ i ∈ s, IsFiniteMeasure (μ i))
    (hint : ∀ i ∈ s, Integrable f (μ i)) :
    (∫ x, f x ∂∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂μ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : IsFiniteMeasure (μ a) := hfin a (Finset.mem_insert_self _ _)
    have hfs : IsFiniteMeasure (∑ i ∈ s, μ i) :=
      isFiniteMeasure_finsetSum s μ fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hia : Integrable f (μ a) := hint a (Finset.mem_insert_self _ _)
    have his : Integrable f (∑ i ∈ s, μ i) :=
      integrable_finsetSum_measure s μ f fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, MeasureTheory.integral_add_measure hia his,
      Finset.sum_insert ha, ih
        (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))]

private lemma integral_typeOverlapDiscreteMeasure (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (φ : ℕ × ℕ → ℝ) :
    (∫ p : ℕ × ℕ, φ p ∂typeOverlapDiscreteMeasure net k) =
      ∑ i ∈ Finset.Icc 1 net.K, ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
        net.typeProb.prob i * net.scheme.overlapProb k i t * φ (i, t) := by
  have hmeas : Measurable φ := Measurable.of_discrete
  rw [typeOverlapDiscreteMeasure_def, integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [integral_finset_sum_measure]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hnonneg : 0 ≤ net.typeProb.prob i * net.scheme.overlapProb k i t :=
        mul_nonneg (net.typeProb.nonneg i hi.1 hi.2) (net.scheme.nonneg hk1 hkK hi.1 hi.2 t)
      rw [MeasureTheory.integral_smul_measure,
        MeasureTheory.integral_dirac' φ (i, t) hmeas.stronglyMeasurable,
        smul_eq_mul, ENNReal.toReal_ofReal hnonneg]
    · intro t _
      exact ⟨by simp [Measure.dirac_apply_of_mem (Set.mem_univ _)]⟩
    · intro t _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · intro i _
    refine ⟨?_⟩
    induction Finset.Icc (i + k - net.K) (min k i) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply]
      exact ENNReal.add_lt_top.mpr
        ⟨by simp [Measure.dirac_apply_of_mem (Set.mem_univ _)], ih⟩
  · intro i _
    induction Finset.Icc (i + k - net.K) (min k i) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact MeasureTheory.integrable_add_measure.mpr
        ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, ih⟩

private lemma tendsto_finset_sum_nhds {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {c : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (c i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_min_of_integrable_one_sub_inv
    {ℓ : ℂ → ℝ} (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    {a : ℝ} (ha : 0 < a)
    (hint : Integrable (fun x : ℂ ↦ 1 - (1 + a * ℓ x)⁻¹) volume) :
    Integrable (fun x : ℂ ↦ min (ℓ x) 1) volume := by
  refine (hint.const_mul ((1 + a) / a)).mono'
    ((hℓ_meas.min measurable_const).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hℓx : 0 ≤ ℓ x := hℓ_nonneg x
  have hmin_nn : 0 ≤ min (ℓ x) 1 := le_min hℓx zero_le_one
  rw [Real.norm_of_nonneg hmin_nn]
  have h1a : 0 < 1 + a := by linarith
  have h1ax : 0 < 1 + a * ℓ x := by positivity
  have hid : 1 - (1 + a * ℓ x)⁻¹ = (a * ℓ x) / (1 + a * ℓ x) := by
    field_simp [h1ax.ne']
    ring
  rw [hid]
  by_cases hle : ℓ x ≤ 1
  · rw [min_eq_left hle]
    have hden : 1 + a * ℓ x ≤ 1 + a := by nlinarith
    have hfrac : a / (1 + a) * ℓ x ≤ (a * ℓ x) / (1 + a * ℓ x) := by
      rw [show a / (1 + a) * ℓ x = (a * ℓ x) / (1 + a) by ring]
      exact div_le_div_of_nonneg_left (by positivity) h1ax hden
    calc ℓ x = ((1 + a) / a) * (a / (1 + a) * ℓ x) := by field_simp [ha.ne', h1a.ne']
      _ ≤ ((1 + a) / a) * ((a * ℓ x) / (1 + a * ℓ x)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
  · push Not at hle
    rw [min_eq_right hle.le]
    have hden : 1 + a ≤ 1 + a * ℓ x := by nlinarith
    have hfrac : a / (1 + a) ≤ (a * ℓ x) / (1 + a * ℓ x) := by
      rw [div_le_div_iff₀ h1a h1ax]
      nlinarith
    calc (1 : ℝ) = ((1 + a) / a) * (a / (1 + a)) := by field_simp [ha.ne', h1a.ne']
      _ ≤ ((1 + a) / a) * ((a * ℓ x) / (1 + a * ℓ x)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)

private lemma integrable_max_one_expMeasure_one :
    Integrable (fun h : ℝ ↦ max h 1) (ProbabilityTheory.expMeasure 1) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have h1 : Integrable (fun h : ℝ ↦ max h 0) (ProbabilityTheory.expMeasure 1) := by
    change Integrable (fun h : ℝ ↦ max h 0)
      (volume.withDensity (ENNReal.ofReal ∘ ProbabilityTheory.gammaPDFReal 1 1))
    rw [MeasureTheory.integrable_withDensity_iff
      (ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal 1 1))
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun x : ℝ ↦
          max x 0 * ((ENNReal.ofReal ∘ ProbabilityTheory.gammaPDFReal 1 1) x).toReal) =
        Set.indicator (Set.Ioi 0) (fun x : ℝ ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1)) by
        ext x; by_cases hx : 0 < x
        · simp [Function.comp_apply, ProbabilityTheory.gammaPDFReal, hx, hx.le,
            ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm, (by norm_num : (2 : ℝ) - 1 = 1)]
        · simp [Function.comp_apply, ProbabilityTheory.gammaPDFReal, hx,
            max_eq_right (not_lt.mp hx)],
      MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
    exact Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  refine (h1.add (integrable_const 1)).mono' (by fun_prop) (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_right h 1))]
  exact max_le (le_add_of_le_of_nonneg (le_max_left h 0) zero_le_one)
    (le_add_of_nonneg_left (le_max_right h 0))

private lemma measurable_typeOverlapKernel (Ptx : ℝ) {ℓ : ℂ → ℝ} (hℓ : Measurable ℓ)
    (i t : ℕ) : Measurable fun m : MarkedInterferer ↦ typeOverlapKernel Ptx ℓ i t m 0 := by
  simp_rw [typeOverlapKernel_def]
  refine Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton (i, t)))
    ?_ measurable_const
  exact ((measurable_const.mul (measurable_snd.comp measurable_snd)).mul
    (hℓ.comp measurable_fst))

private lemma measurable_typeInterference {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure MarkedInterferer} (hM : Measurable M) (Ptx : ℝ)
    {ℓ : ℂ → ℝ} (hℓ : Measurable ℓ) (K k i : ℕ) :
    Measurable (typeInterference M Ptx ℓ K k i) := by
  have heq : typeInterference M Ptx ℓ K k i = fun ω ↦
      ∑ t ∈ Finset.Icc (i + k - K) (min k i), ∫ m, typeOverlapKernel Ptx ℓ i t m 0 ∂(M ω) := by
    ext ω
    rw [typeInterference_def]
    simp_rw [ProbabilityTheory.shotNoise_def]
  rw [heq]
  exact Finset.measurable_sum _ fun t _ ↦
    (measurable_integral_measure (measurable_typeOverlapKernel Ptx hℓ i t)).comp hM

public section

noncomputable section

/-! ### Per-Type Interference Success Probability and Lemma 1 (`lem:suc_prob_k`) -/

/-- Per-type-`i` interference success probability `p_{\mathrm{s}}^{(k,i)}(\theta)` for a type-`k`
typical transmitter: `ℙ(S_k / I_{k,i} > θ)` with only type-`i` interferers active
(Lemma 1, `eq:suc_ki_inter` & Appendix B, `eq:suc_ki_int`). -/
def typeOnlySuccessProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure MarkedInterferer) (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ)
    (k i : ℕ) (θ : ℝ) : ℝ :=
  ((P.prod (ProbabilityTheory.expMeasure 1))
    {p : Ω × ℝ |
      ENNReal.ofReal θ <
        esir k net.P ℓ x₀ p.2 (typeInterference M net.P ℓ net.K k i p.1)}).toReal

theorem typeOnlySuccessProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure MarkedInterferer) (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ)
    (k i : ℕ) (θ : ℝ) :
    typeOnlySuccessProb P M net ℓ x₀ k i θ =
      ((P.prod (ProbabilityTheory.expMeasure 1))
        {p : Ω × ℝ |
          ENNReal.ofReal θ <
            esir k net.P ℓ x₀ p.2 (typeInterference M net.P ℓ net.K k i p.1)}).toReal := by
  unfold typeOnlySuccessProb
  rfl

/-- Equivalence between `typeOnlySuccessProb` and the real `SIR` tail probability
`ℙ(S_k / I_{k,i} > θ)` whenever `typeInterference` is `P`-almost surely positive. -/
theorem typeOnlySuccessProb_eq_prob_sir_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer}
    (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k i : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hI_pos : ∀ᵐ ω ∂P, 0 < typeInterference M net.P ℓ net.K k i ω) :
    typeOnlySuccessProb P M net ℓ x₀ k i θ =
      ((P.prod (ProbabilityTheory.expMeasure 1))
        {p : Ω × ℝ |
          θ < sir k net.P ℓ x₀ p.2 (typeInterference M net.P ℓ net.K k i p.1)}).toReal := by
  rw [typeOnlySuccessProb_def]
  congr 1
  refine measure_congr ?_
  have hae_fst : ∀ᵐ p : Ω × ℝ ∂(P.prod (ProbabilityTheory.expMeasure 1)),
      0 < typeInterference M net.P ℓ net.K k i p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hI_pos
  filter_upwards [hae_fst] with ⟨ω, h₀⟩ hω
  change (ENNReal.ofReal θ <
      esir k net.P ℓ x₀ h₀ (typeInterference M net.P ℓ net.K k i ω)) ↔
    (θ < sir k net.P ℓ x₀ h₀ (typeInterference M net.P ℓ net.K k i ω))
  rw [esir_gt_ofReal_iff k net.P ℓ x₀ h₀ hω.le hθ, sir_def, lt_div_iff₀ hω]

/-- Appendix A (`eq:suc_ki_inter`) & Appendix B (`eq:suc_ki_int`): integrating out the
desired-link Rayleigh fading `h₀ ~ Exp(1)` and applying the Poisson Laplace functional to the
type-`i` thinned marked interferer process `I_{k,i}` yields the PGFL product over overlap counts
`t ∈ [i + k - K, min k i]`. -/
theorem typeOnlySuccessProb_eq_prod_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {ℓ : ℂ → ℝ} (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀)
    {k i : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (hi1 : 1 ≤ i) (hiK : i ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k)))
    (hint : ∀ t ∈ Finset.Icc (i + k - net.K) (min k i),
      Integrable
        (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀))⁻¹) volume) :
    typeOnlySuccessProb P M net ℓ x₀ k i θ =
      ∏ t ∈ Finset.Icc (i + k - net.K) (min k i),
        Real.exp (-net.lam * net.typeProb.prob i * net.scheme.overlapProb k i t *
          ∫ x : ℂ, (1 - (1 + θ * (t : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀))⁻¹)) := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have : IsProbabilityMeasure (typeOverlapDiscreteMeasure net k) :=
    isProbabilityMeasure_typeOverlapDiscreteMeasure net hk1 hkK
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  let Λ : Measure MarkedInterferer :=
    net.intensityMeasure.prod (interfererMarkMeasure net k)
  let B : Set MarkedInterferer := {m : MarkedInterferer | m.2.2 < 0}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const
  have hΛB : Λ B = 0 := by
    have hB_prod : B = Set.univ ×ˢ (Set.univ ×ˢ Set.Iio (0 : ℝ)) := by
      ext ⟨x, ⟨p, h⟩⟩
      simp [B]
    rw [hB_prod]
    dsimp only [Λ]
    rw [Measure.prod_prod, interfererMarkMeasure_def, Measure.prod_prod,
      expMeasure_one_Iio_zero, mul_zero, mul_zero]
  have hae_pos : ∀ᵐ ω ∂P, ∀ᵐ m ∂M ω, 0 ≤ m.2.2 := by
    filter_upwards [ae_measure_eq_zero_of_intensity_eq_zero hM hB_meas hΛB] with ω hω
    rw [ae_iff]
    have hsub : {m : MarkedInterferer | ¬0 ≤ m.2.2} ⊆ B := fun m hm ↦ not_le.mp hm
    exact measure_mono_null hsub hω
  have hae_I_nn : ∀ᵐ ω ∂P, 0 ≤ typeInterference M net.P ℓ net.K k i ω := by
    filter_upwards [hae_pos] with ω hω
    rw [typeInterference_def]
    refine Finset.sum_nonneg fun t _ ↦ ?_
    rw [ProbabilityTheory.shotNoise_def]
    refine MeasureTheory.integral_nonneg_of_ae (hω.mono fun m hm ↦ ?_)
    dsimp only
    rw [typeOverlapKernel_def]
    split_ifs
    · have h1 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ ℓ m.1 := hℓ_nonneg m.1
      have h3 : 0 ≤ net.P := net.hP.le
      positivity
    · exact le_rfl
  have hmeas_I : Measurable (typeInterference M net.P ℓ net.K k i) :=
    measurable_typeInterference hM.measurable net.P hℓ_meas net.K k i
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) * ℓ x₀ := mul_pos hk_pos hℓx₀
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · simp only [zero_mul, zero_div, add_zero, inv_one, sub_self, integral_zero, mul_zero,
      Real.exp_zero, Finset.prod_const_one]
    rw [typeOnlySuccessProb_def]
    let S : Set (Ω × ℝ) :=
      {p : Ω × ℝ | ENNReal.ofReal 0 <
        esir k net.P ℓ x₀ p.2 (typeInterference M net.P ℓ net.K k i p.1)}
    let T : Set (Ω × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
    have hae_ST : (S : Set (Ω × ℝ)) =ᵐ[P.prod (ProbabilityTheory.expMeasure 1)] T := by
      have hae_fst : ∀ᵐ p : Ω × ℝ ∂(P.prod (ProbabilityTheory.expMeasure 1)),
          0 ≤ typeInterference M net.P ℓ net.K k i p.1 :=
        Measure.quasiMeasurePreserving_fst.ae hae_I_nn
      filter_upwards [hae_fst] with ⟨ω, h₀⟩ hω
      change (ENNReal.ofReal 0 <
          esir k net.P ℓ x₀ h₀ (typeInterference M net.P ℓ net.K k i ω)) ↔
        (ω, h₀) ∈ T
      rw [esir_gt_ofReal_iff k net.P ℓ x₀ h₀ hω le_rfl, zero_mul, signalPower_def]
      have hP : 0 < net.P := net.hP
      simp only [T, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and]
      constructor <;> intro h
      · by_contra hle
        push Not at hle
        have hbad : (k : ℝ) * net.P * h₀ * ℓ x₀ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk_pos.le hP.le) hle) hℓx₀.le
        linarith
      · positivity
    rw [measure_congr hae_ST, Measure.prod_prod, measure_univ, one_mul,
      expMeasure_one_Ioi le_rfl, neg_zero, Real.exp_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  · have ht₀_mem : min k i ∈ Finset.Icc (i + k - net.K) (min k i) := by
      rw [Finset.mem_Icc]
      exact ⟨by omega, le_rfl⟩
    have ht₀_pos : (0 : ℝ) < ((min k i : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (le_min hk1 hi1)
    have ha₀_pos : 0 < θ * ((min k i : ℕ) : ℝ) / ((k : ℝ) * ℓ x₀) := by positivity
    have hint_t₀ := hint (min k i) ht₀_mem
    have hcongr_t₀ :
        (fun x : ℂ ↦ 1 - (1 + θ * ((min k i : ℕ) : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀))⁻¹) =
        fun x : ℂ ↦ 1 - (1 + (θ * ((min k i : ℕ) : ℝ) / ((k : ℝ) * ℓ x₀)) * ℓ x)⁻¹ := by
      ext x; ring_nf
    have hℓ_min : Integrable (fun x : ℂ ↦ min (ℓ x) 1) volume :=
      integrable_min_of_integrable_one_sub_inv hℓ_meas hℓ_nonneg ha₀_pos
        (hcongr_t₀ ▸ hint_t₀)
    have hℓ_min_Λ : Integrable (fun x : ℂ ↦ min (ℓ x) 1) net.intensityMeasure := by
      rw [net.intensityMeasure_def]
      exact hℓ_min.smul_measure ENNReal.ofReal_ne_top
    have hmark_int :
        Integrable (fun z : InterfererMark ↦ max z.2 1) (interfererMarkMeasure net k) := by
      rw [interfererMarkMeasure_def]
      simpa using (integrable_const (1 : ℝ)).mul_prod integrable_max_one_expMeasure_one
    have hae_m_nn : ∀ᵐ m : MarkedInterferer ∂Λ, 0 ≤ m.2.2 := by
      rw [ae_iff]
      exact measure_mono_null (fun m hm ↦ not_le.mp hm) hΛB
    have hae_int : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc (i + k - net.K) (min k i),
        Integrable (fun m ↦ typeOverlapKernel net.P ℓ i t m 0) (M ω) := by
      rw [Filter.eventually_all_finset]
      intro t _
      refine hM.ae_integrable_of_integrable_min (measurable_typeOverlapKernel net.P hℓ_meas i t) ?_
      refine ((hℓ_min_Λ.mul_prod hmark_int).const_mul (max ((t : ℝ) * net.P) 1)).mono'
        (((measurable_typeOverlapKernel net.P hℓ_meas i t).norm.min
          measurable_const).aestronglyMeasurable) ?_
      filter_upwards [hae_m_nn] with m hm
      have hmin_nn : 0 ≤ min |typeOverlapKernel net.P ℓ i t m 0| 1 :=
        le_min (abs_nonneg _) zero_le_one
      rw [Real.norm_of_nonneg hmin_nn, typeOverlapKernel_def]
      split_ifs with hmt
      · have htnn : 0 ≤ (t : ℝ) * net.P := mul_nonneg (Nat.cast_nonneg _) net.hP.le
        have hℓnn : 0 ≤ ℓ m.1 := hℓ_nonneg m.1
        rw [abs_of_nonneg (by positivity)]
        by_cases hℓ1 : ℓ m.1 ≤ 1
        · rw [min_eq_left hℓ1]
          refine (min_le_left _ _).trans ?_
          calc (t : ℝ) * net.P * m.2.2 * ℓ m.1
              ≤ max ((t : ℝ) * net.P) 1 * max m.2.2 1 * ℓ m.1 :=
                mul_le_mul (mul_le_mul (le_max_left _ _) (le_max_left _ _) hm
                  (le_trans zero_le_one (le_max_right _ _))) le_rfl hℓnn
                  (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
                    (le_trans zero_le_one (le_max_right _ _)))
            _ = max ((t : ℝ) * net.P) 1 * (ℓ m.1 * max m.2.2 1) := by ring
        · push Not at hℓ1
          rw [min_eq_right hℓ1.le]
          refine (min_le_right _ _).trans ?_
          rw [show max ((t : ℝ) * net.P) 1 * (1 * max m.2.2 1) =
              max ((t : ℝ) * net.P) 1 * max m.2.2 1 by ring]
          exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
      · rw [abs_zero, min_eq_left zero_le_one]
        have h1 : 0 ≤ max ((t : ℝ) * net.P) 1 := le_trans zero_le_one (le_max_right _ _)
        have h2 : 0 ≤ min (ℓ m.1) 1 := le_min (hℓ_nonneg m.1) zero_le_one
        have h3 : 0 ≤ max m.2.2 1 := le_trans zero_le_one (le_max_right _ _)
        positivity
    let f_i : MarkedInterferer → ℝ := fun m ↦
      if m.2.1.1 = i ∧ i + k - net.K ≤ m.2.1.2 ∧ m.2.1.2 ≤ min k i then
        θ * (m.2.1.2 : ℝ) * max m.2.2 0 * ℓ m.1 / ((k : ℝ) * ℓ x₀)
      else 0
    have hf_i_meas : Measurable f_i := by
      have hpred : MeasurableSet {m : MarkedInterferer |
          m.2.1.1 = i ∧ i + k - net.K ≤ m.2.1.2 ∧ m.2.1.2 ≤ min k i} :=
        (measurable_fst.comp measurable_snd)
          (MeasurableSet.of_discrete (s :=
            {p : ℕ × ℕ | p.1 = i ∧ i + k - net.K ≤ p.2 ∧ p.2 ≤ min k i}))
      have ht_meas : Measurable fun m : MarkedInterferer ↦ (m.2.1.2 : ℝ) :=
        Measurable.of_discrete.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
      have hh_meas : Measurable fun m : MarkedInterferer ↦ max m.2.2 0 :=
        (measurable_snd.comp measurable_snd).max measurable_const
      exact Measurable.ite hpred
        ((((measurable_const.mul ht_meas).mul hh_meas).mul
          (hℓ_meas.comp measurable_fst)).div_const _)
        measurable_const
    have hf_i_nonneg : ∀ m : MarkedInterferer, 0 ≤ f_i m := fun m ↦ by
      dsimp only [f_i]
      split_ifs
      · have h1 : 0 ≤ (m.2.1.2 : ℝ) := Nat.cast_nonneg _
        have h2 : 0 ≤ max m.2.2 0 := le_max_right _ _
        have h3 : 0 ≤ ℓ m.1 := hℓ_nonneg m.1
        positivity
      · exact le_rfl
    have hprob_eq : typeOnlySuccessProb P M net ℓ x₀ k i θ =
        ∫ ω, Real.exp (-∫ m, f_i m ∂M ω) ∂P := by
      let S : Set (Ω × ℝ) :=
        {p : Ω × ℝ | ENNReal.ofReal θ <
          esir k net.P ℓ x₀ p.2 (typeInterference M net.P ℓ net.K k i p.1)}
      let T : Set (Ω × ℝ) :=
        {p : Ω × ℝ | θ * typeInterference M net.P ℓ net.K k i p.1 /
          (net.P * ((k : ℝ) * ℓ x₀)) < p.2}
      have hmeas_T : MeasurableSet T :=
        measurableSet_lt ((measurable_const.mul (hmeas_I.comp measurable_fst)).div_const _)
          measurable_snd
      have hae_ST : (S : Set (Ω × ℝ)) =ᵐ[P.prod (ProbabilityTheory.expMeasure 1)] T := by
        have hae_fst : ∀ᵐ p : Ω × ℝ ∂(P.prod (ProbabilityTheory.expMeasure 1)),
            0 ≤ typeInterference M net.P ℓ net.K k i p.1 :=
          Measure.quasiMeasurePreserving_fst.ae hae_I_nn
        filter_upwards [hae_fst] with ⟨ω, h₀⟩ hω
        change (ENNReal.ofReal θ <
            esir k net.P ℓ x₀ h₀ (typeInterference M net.P ℓ net.K k i ω)) ↔
          (θ * typeInterference M net.P ℓ net.K k i ω / (net.P * ((k : ℝ) * ℓ x₀)) < h₀)
        rw [esir_gt_ofReal_iff k net.P ℓ x₀ h₀ hω hθ_pos.le, signalPower_def]
        have hP : 0 < net.P := net.hP
        have hden2 : 0 < net.P * ((k : ℝ) * ℓ x₀) := mul_pos hP hden_pos
        rw [div_lt_iff₀ hden2]
        have heq_rhs : (k : ℝ) * net.P * h₀ * ℓ x₀ = h₀ * (net.P * ((k : ℝ) * ℓ x₀)) := by
          ring
        rw [heq_rhs]
      have hprod_S : (P.prod (ProbabilityTheory.expMeasure 1)) S =
          ENNReal.ofReal
            (∫ ω, Real.exp (-(θ * typeInterference M net.P ℓ net.K k i ω /
              (net.P * ((k : ℝ) * ℓ x₀)))) ∂P) := by
        rw [measure_congr hae_ST, MeasureTheory.Measure.prod_apply hmeas_T]
        have hfiber : ∀ᵐ ω ∂P,
            ProbabilityTheory.expMeasure 1 (Prod.mk ω ⁻¹' T) =
            ENNReal.ofReal
              (Real.exp (-(θ * typeInterference M net.P ℓ net.K k i ω /
                (net.P * ((k : ℝ) * ℓ x₀))))) := by
          filter_upwards [hae_I_nn] with ω hω
          have hpre : Prod.mk ω ⁻¹' T =
              Set.Ioi (θ * typeInterference M net.P ℓ net.K k i ω /
                (net.P * ((k : ℝ) * ℓ x₀))) := by
            ext h₀; simp [T]
          have hP : 0 < net.P := net.hP
          rw [hpre, expMeasure_one_Ioi (div_nonneg (mul_nonneg hθ_pos.le hω)
            (mul_pos hP hden_pos).le)]
        rw [lintegral_congr_ae hfiber]
        have hint_exp : Integrable
            (fun ω ↦ Real.exp (-(θ * typeInterference M net.P ℓ net.K k i ω /
              (net.P * ((k : ℝ) * ℓ x₀))))) P := by
          refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
          filter_upwards [hae_I_nn] with ω hω
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, Right.neg_nonpos_iff]
          have hP : 0 < net.P := net.hP
          exact div_nonneg (mul_nonneg hθ_pos.le hω) (mul_pos hP hden_pos).le
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_exp
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      rw [typeOnlySuccessProb_def]
      change ((P.prod (ProbabilityTheory.expMeasure 1)) S).toReal = _
      rw [hprod_S, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      refine integral_congr_ae ?_
      filter_upwards [hae_pos, hae_int] with ω hω_pos hω_int
      congr 2
      have hf_i_sum_ae : f_i =ᵐ[M ω] fun m ↦
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            (θ / (net.P * ((k : ℝ) * ℓ x₀))) * typeOverlapKernel net.P ℓ i t m 0 := by
        filter_upwards [hω_pos] with m hm
        dsimp only [f_i]
        by_cases hpred : m.2.1.1 = i ∧ i + k - net.K ≤ m.2.1.2 ∧ m.2.1.2 ≤ min k i
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hpred), max_eq_left hm]
          rw [Finset.sum_eq_single m.2.1.2]
          · have hpair : m.2.1 = (i, m.2.1.2) := Prod.ext hpred.1 rfl
            rw [typeOverlapKernel_def, ite_eq_left_of_eq_true _ _ (eq_true hpair)]
            have hP_ne : net.P ≠ 0 := net.hP.ne'
            field_simp [hP_ne, hden_pos.ne']
          · intro t _ hne
            have hpair : m.2.1 ≠ (i, t) := fun h ↦ hne (congrArg Prod.snd h).symm
            rw [typeOverlapKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hpair), mul_zero]
          · intro hnot
            exact absurd (Finset.mem_Icc.mpr ⟨hpred.2.1, hpred.2.2⟩) hnot
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpred)]
          symm
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          have hpair : m.2.1 ≠ (i, t) := by
            intro hpair
            have ht_mem := Finset.mem_Icc.mp ht
            apply hpred
            exact ⟨congrArg Prod.fst hpair, by rw [congrArg Prod.snd hpair]; exact ht_mem.1,
              by rw [congrArg Prod.snd hpair]; exact ht_mem.2⟩
          rw [typeOverlapKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hpair), mul_zero]
      rw [MeasureTheory.integral_congr_ae hf_i_sum_ae,
        MeasureTheory.integral_finsetSum _ fun t ht ↦ (hω_int t ht).const_mul _]
      simp_rw [MeasureTheory.integral_const_mul]
      rw [← Finset.mul_sum, typeInterference_eq_sum_shotNoise_thinnedMarkedProcess]
      have hshot_eq :
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            ProbabilityTheory.shotNoise (thinnedMarkedProcess M i t)
              (interferenceKernel net.P ℓ) ω 0 =
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            ∫ m, typeOverlapKernel net.P ℓ i t m 0 ∂M ω := by
        rw [← typeInterference_eq_sum_shotNoise_thinnedMarkedProcess, typeInterference_def]
        simp_rw [ProbabilityTheory.shotNoise_def]
      rw [hshot_eq]
      ring
    let g_i : MarkedInterferer → ℝ := fun m ↦ 1 - Real.exp (-f_i m)
    have hg_i_meas : Measurable g_i := measurable_const.sub hf_i_meas.neg.exp
    have hg_i_nonneg : ∀ m : MarkedInterferer, 0 ≤ g_i m := fun m ↦
      Real.one_sub_exp_neg_nonneg (hf_i_nonneg m)
    let Kker : ℕ → ℂ → ℝ := fun t x ↦
      1 - (1 + θ * (t : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀))⁻¹
    let G_i : ℂ → ℝ := fun x ↦
      ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
        net.typeProb.prob i * net.scheme.overlapProb k i t * Kker t x
    have hinner_i : ∀ x : ℂ,
        (∫ z : InterfererMark, g_i (x, z) ∂interfererMarkMeasure net k) = G_i x := by
      intro x
      have hslice : ∀ p : ℕ × ℕ,
          (∫ h : ℝ, g_i (x, (p, h)) ∂ProbabilityTheory.expMeasure 1) =
            if p.1 = i ∧ i + k - net.K ≤ p.2 ∧ p.2 ≤ min k i then Kker p.2 x else 0 := by
        intro p
        by_cases hpred : p.1 = i ∧ i + k - net.K ≤ p.2 ∧ p.2 ≤ min k i
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hpred)]
          let a : ℝ := θ * (p.2 : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀)
          have ha : 0 ≤ a := by
            dsimp only [a]
            have h1 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
            have h2 : 0 ≤ ℓ x := hℓ_nonneg x
            positivity
          have hae_h : (fun h : ℝ ↦ g_i (x, (p, h))) =ᵐ[ProbabilityTheory.expMeasure 1]
              fun h : ℝ ↦ 1 - Real.exp (-a * h) := by
            rw [Filter.EventuallyEq, ae_iff]
            have hsub : {h : ℝ | ¬g_i (x, (p, h)) = 1 - Real.exp (-a * h)} ⊆ Set.Iio (0 : ℝ) := by
              intro h hh
              by_contra hnot
              have hh0 : 0 ≤ h := not_lt.mp hnot
              apply hh
              dsimp only [g_i, f_i, a]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hpred), max_eq_left hh0]
              congr 2
              ring
            exact measure_mono_null hsub expMeasure_one_Iio_zero
          rw [integral_congr_ae hae_h, integral_one_sub_exp_neg_mul_expMeasure_one ha]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpred)]
          have hzero : (fun h : ℝ ↦ g_i (x, (p, h))) = fun _ ↦ 0 := by
            ext h; dsimp only [g_i, f_i]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hpred), neg_zero, Real.exp_zero, sub_self]
          rw [hzero, integral_zero]
      have hg_mark_int : ∀ x' : ℂ,
          Integrable (fun z : InterfererMark ↦ g_i (x', z))
            ((typeOverlapDiscreteMeasure net k).prod (ProbabilityTheory.expMeasure 1)) := by
        intro x'
        refine Integrable.of_bound
          ((hg_i_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
          (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (hg_i_nonneg _)]
        exact Real.one_sub_exp_neg_le_one _
      rw [interfererMarkMeasure_def, MeasureTheory.integral_prod _ (hg_mark_int x)]
      simp_rw [hslice]
      rw [integral_typeOverlapDiscreteMeasure net hk1 hkK]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htm := Finset.mem_Icc.mp ht
        have hpred : i = i ∧ i + k - net.K ≤ t ∧ t ≤ min k i := ⟨rfl, htm.1, htm.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpred)]
      · intro i' _ hne
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hpred : ¬(i' = i ∧ i + k - net.K ≤ t ∧ t ≤ min k i) := fun h ↦ hne h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hpred), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨hi1, hiK⟩) hnot
    have hG_i_int : Integrable G_i net.intensityMeasure := by
      rw [net.intensityMeasure_def]
      refine (integrable_finsetSum _ fun t ht ↦
        (hint t ht).const_mul _).smul_measure ENNReal.ofReal_ne_top
    have hg_i_int : Integrable g_i Λ := by
      dsimp only [Λ]
      rw [integrable_prod_iff hg_i_meas.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
      · refine Integrable.of_bound
          ((hg_i_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
          (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (hg_i_nonneg _)]
        exact Real.one_sub_exp_neg_le_one _
      · have hnorm_eq : (fun x : ℂ ↦
            ∫ z : InterfererMark, ‖g_i (x, z)‖ ∂interfererMarkMeasure net k) = G_i := by
          ext x
          simp_rw [Real.norm_of_nonneg (hg_i_nonneg _)]
          exact hinner_i x
        rw [hnorm_eq]
        exact hG_i_int
    have hf_i_min_int : Integrable (fun m : MarkedInterferer ↦ min |f_i m| 1) Λ := by
      refine (hg_i_int.const_mul 2).mono'
        ((hf_i_meas.norm.min measurable_const).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun m ↦ ?_)
      have hmin_nonneg : 0 ≤ min |f_i m| 1 := le_min (abs_nonneg _) zero_le_one
      rw [Real.norm_of_nonneg hmin_nonneg, abs_of_nonneg (hf_i_nonneg m)]
      exact Real.min_le_two_mul_one_sub_exp_neg (hf_i_nonneg m)
    rw [hprob_eq, hM.laplace_eq_neg hf_i_meas hf_i_nonneg hf_i_min_int]
    have hint_g : (∫ m : MarkedInterferer, g_i m ∂Λ) =
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.lam * net.typeProb.prob i * net.scheme.overlapProb k i t *
            ∫ x : ℂ, Kker t x := by
      dsimp only [Λ]
      rw [MeasureTheory.integral_prod g_i hg_i_int]
      simp_rw [hinner_i]
      rw [net.intensityMeasure_def, MeasureTheory.integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal net.hlam.le,
        MeasureTheory.integral_finsetSum _ fun t ht ↦ (hint t ht).const_mul _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      ring
    change Real.exp (-∫ m : MarkedInterferer, g_i m ∂Λ) = _
    rw [hint_g, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    congr 1
    dsimp only [Kker]
    ring

/-- **Lemma 1** (`lem:suc_prob_k` & Appendix A, `eq:suc_ki_inter`): conditioned on the typical
transmitter being of type `k`, the success probability `p_{\mathrm{s}}^{(k)}(\theta)` factors as
the product `∏_{i=1}^K p_{\mathrm{s}}^{(k,i)}(\theta)` over interferer types `i`. -/
theorem lemma1_perTypeSuccessProb_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {ℓ : ℂ → ℝ} (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k)))
    (hint : ∀ i ∈ Finset.Icc 1 net.K, ∀ t ∈ Finset.Icc (i + k - net.K) (min k i),
      Integrable
        (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀))⁻¹) volume) :
    perTypeSuccessProb P M ℓ x₀ k θ =
      ∏ i ∈ Finset.Icc 1 net.K, typeOnlySuccessProb P M net ℓ x₀ k i θ := by
  have : IsProbabilityMeasure (typeOverlapDiscreteMeasure net k) :=
    isProbabilityMeasure_typeOverlapDiscreteMeasure net hk1 hkK
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  let Λ : Measure MarkedInterferer :=
    net.intensityMeasure.prod (interfererMarkMeasure net k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) * ℓ x₀ := mul_pos hk_pos hℓx₀
  let f : MarkedInterferer → ℝ := fun m ↦
    θ * (m.2.1.2 : ℝ) * max m.2.2 0 * ℓ m.1 / ((k : ℝ) * ℓ x₀)
  have hf_meas : Measurable f := by
    have ht_meas : Measurable fun m : MarkedInterferer ↦ (m.2.1.2 : ℝ) :=
      Measurable.of_discrete.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
    have hh_meas : Measurable fun m : MarkedInterferer ↦ max m.2.2 0 :=
      (measurable_snd.comp measurable_snd).max measurable_const
    exact (((measurable_const.mul ht_meas).mul hh_meas).mul
      (hℓ_meas.comp measurable_fst)).div_const _
  have hf_nonneg : ∀ m : MarkedInterferer, 0 ≤ f m := fun m ↦ by
    dsimp only [f]
    have h1 : 0 ≤ (m.2.1.2 : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ max m.2.2 0 := le_max_right _ _
    have h3 : 0 ≤ ℓ m.1 := hℓ_nonneg m.1
    positivity
  let B : Set MarkedInterferer := {m : MarkedInterferer | m.2.2 < 0}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const
  have hΛB : Λ B = 0 := by
    have hB_prod : B = Set.univ ×ˢ (Set.univ ×ˢ Set.Iio (0 : ℝ)) := by
      ext ⟨x, ⟨p, h⟩⟩
      simp [B]
    rw [hB_prod]
    dsimp only [Λ]
    rw [Measure.prod_prod, interfererMarkMeasure_def, Measure.prod_prod,
      expMeasure_one_Iio_zero, mul_zero, mul_zero]
  have hae_pos : ∀ᵐ ω ∂P, ∀ᵐ m ∂M ω, 0 ≤ m.2.2 := by
    filter_upwards [ae_measure_eq_zero_of_intensity_eq_zero hM hB_meas hΛB] with ω hω
    rw [ae_iff]
    have hsub : {m : MarkedInterferer | ¬0 ≤ m.2.2} ⊆ B := fun m hm ↦ not_le.mp hm
    exact measure_mono_null hsub hω
  have hper_eq : perTypeSuccessProb P M ℓ x₀ k θ =
      ∫ ω, Real.exp (-∫ m, f m ∂M ω) ∂P := by
    rw [perTypeSuccessProb_def]
    refine integral_congr_ae (hae_pos.mono fun ω hω ↦ ?_)
    dsimp only
    congr 1
    have hint_eq : ∫ m, f m ∂M ω =
        (θ / ((k : ℝ) * ℓ x₀)) * normInterference M ℓ ω := by
      rw [normInterference_def, ProbabilityTheory.shotNoise_def, ← integral_const_mul]
      refine integral_congr_ae (hω.mono fun m hm ↦ ?_)
      dsimp only [f]
      rw [max_eq_left hm, normInterferenceKernel_def]
      ring
    rw [hint_eq]
    ring
  let g : MarkedInterferer → ℝ := fun m ↦ 1 - Real.exp (-f m)
  have hg_meas : Measurable g := measurable_const.sub hf_meas.neg.exp
  have hg_nonneg : ∀ m : MarkedInterferer, 0 ≤ g m := fun m ↦
    Real.one_sub_exp_neg_nonneg (hf_nonneg m)
  let Kker : ℕ → ℕ → ℂ → ℝ := fun i t x ↦
    1 - (1 + θ * (t : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀))⁻¹
  let G : ℂ → ℝ := fun x ↦
    ∑ i ∈ Finset.Icc 1 net.K, ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
      net.typeProb.prob i * net.scheme.overlapProb k i t * Kker i t x
  have hinner : ∀ x : ℂ,
      (∫ z : InterfererMark, g (x, z) ∂interfererMarkMeasure net k) = G x := by
    intro x
    have hslice : ∀ p : ℕ × ℕ,
        (∫ h : ℝ, g (x, (p, h)) ∂ProbabilityTheory.expMeasure 1) =
          Kker p.1 p.2 x := by
      intro p
      let a : ℝ := θ * (p.2 : ℝ) * ℓ x / ((k : ℝ) * ℓ x₀)
      have ha : 0 ≤ a := by
        dsimp only [a]
        have h1 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
        have h2 : 0 ≤ ℓ x := hℓ_nonneg x
        positivity
      have hae_h : (fun h : ℝ ↦ g (x, (p, h))) =ᵐ[ProbabilityTheory.expMeasure 1]
          fun h : ℝ ↦ 1 - Real.exp (-a * h) := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {h : ℝ | ¬g (x, (p, h)) = 1 - Real.exp (-a * h)} ⊆ Set.Iio (0 : ℝ) := by
          intro h hh
          by_contra hnot
          have hh0 : 0 ≤ h := not_lt.mp hnot
          apply hh
          dsimp only [g, f, a]
          rw [max_eq_left hh0]
          congr 2
          ring
        exact measure_mono_null hsub expMeasure_one_Iio_zero
      rw [integral_congr_ae hae_h, integral_one_sub_exp_neg_mul_expMeasure_one ha]
    have hg_mark_int : ∀ x' : ℂ,
        Integrable (fun z : InterfererMark ↦ g (x', z))
          ((typeOverlapDiscreteMeasure net k).prod (ProbabilityTheory.expMeasure 1)) := by
      intro x'
      refine Integrable.of_bound
        ((hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hg_nonneg _)]
      exact Real.one_sub_exp_neg_le_one _
    rw [interfererMarkMeasure_def, MeasureTheory.integral_prod _ (hg_mark_int x)]
    simp_rw [hslice]
    exact integral_typeOverlapDiscreteMeasure net hk1 hkK (fun p ↦ Kker p.1 p.2 x)
  have hG_int : Integrable G net.intensityMeasure := by
    rw [net.intensityMeasure_def]
    refine (integrable_finsetSum _ fun i hi ↦
      integrable_finsetSum _ fun t ht ↦
        (hint i hi t ht).const_mul _).smul_measure ENNReal.ofReal_ne_top
  have hg_int : Integrable g Λ := by
    dsimp only [Λ]
    rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · refine Integrable.of_bound
        ((hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hg_nonneg _)]
      exact Real.one_sub_exp_neg_le_one _
    · have hnorm_eq : (fun x : ℂ ↦
          ∫ z : InterfererMark, ‖g (x, z)‖ ∂interfererMarkMeasure net k) = G := by
        ext x
        simp_rw [Real.norm_of_nonneg (hg_nonneg _)]
        exact hinner x
      rw [hnorm_eq]
      exact hG_int
  have hf_min_int : Integrable (fun m : MarkedInterferer ↦ min |f m| 1) Λ := by
    refine (hg_int.const_mul 2).mono'
      ((hf_meas.norm.min measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun m ↦ ?_)
    have hmin_nonneg : 0 ≤ min |f m| 1 := le_min (abs_nonneg _) zero_le_one
    rw [Real.norm_of_nonneg hmin_nonneg, abs_of_nonneg (hf_nonneg m)]
    exact Real.min_le_two_mul_one_sub_exp_neg (hf_nonneg m)
  rw [hper_eq, hM.laplace_eq_neg hf_meas hf_nonneg hf_min_int]
  have hint_g : (∫ m : MarkedInterferer, g m ∂Λ) =
      ∑ i ∈ Finset.Icc 1 net.K, ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
        net.lam * net.typeProb.prob i * net.scheme.overlapProb k i t *
          ∫ x : ℂ, Kker i t x := by
    dsimp only [Λ]
    rw [MeasureTheory.integral_prod g hg_int]
    simp_rw [hinner]
    rw [net.intensityMeasure_def, MeasureTheory.integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal net.hlam.le,
      MeasureTheory.integral_finsetSum _ fun i hi ↦
        integrable_finsetSum _ fun t ht ↦ (hint i hi t ht).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun t ht ↦ (hint i hi t ht).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    ring
  change Real.exp (-∫ m : MarkedInterferer, g m ∂Λ) = _
  rw [hint_g, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi_mem := Finset.mem_Icc.mp hi
  rw [typeOnlySuccessProb_eq_prod_exp net hℓ_meas hℓ_nonneg hℓx₀ hk1 hkK hi_mem.1 hi_mem.2
      hθ hM (hint i hi),
    ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  congr 1
  dsimp only [Kker]
  ring

/-- **Theorem 1** (`thm:suc_ki`): closed-form per-type-`i` interference success probability
`p_{\mathrm{s}}^{(k,i)}(\theta)` for the standard power-law path-loss model
`\ell(x) = \|x\|^{-\alpha}` (`\alpha > 2`, `\delta = 2/\alpha`). -/
theorem theorem1_powerLaw_typeOnlySuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {k i : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (hi1 : 1 ≤ i) (hiK : i ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    typeOnlySuccessProb P M net (powerLawPathLoss net.alpha) net.typicalTx k i θ =
      Real.exp (-net.lam * net.typeProb.prob i *
        (Real.pi * net.R ^ 2 * Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) *
        θ ^ net.delta *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) ^ net.delta) := by
  have hint : ∀ t ∈ Finset.Icc (i + k - net.K) (min k i),
      Integrable (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * powerLawPathLoss net.alpha x /
        ((k : ℝ) * powerLawPathLoss net.alpha net.typicalTx))⁻¹) volume := by
    intro t _
    let a : ℝ := θ * ((t : ℝ) / (k : ℝ)) * net.R ^ net.alpha
    have ha : 0 ≤ a := by
      dsimp only [a]
      have h1 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ net.R ^ net.alpha := Real.rpow_nonneg net.hR.le _
      positivity
    have hcongr :
        (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * powerLawPathLoss net.alpha x /
          ((k : ℝ) * powerLawPathLoss net.alpha net.typicalTx))⁻¹) =
        fun x : ℂ ↦ 1 - (1 + a * ‖x‖ ^ (-net.alpha))⁻¹ := by
      ext x
      rw [powerLawPathLoss_def, powerLawPathLoss_typicalTx, Real.rpow_neg net.hR.le]
      dsimp only [a]
      congr 3
      have hR : 0 < net.R ^ net.alpha := Real.rpow_pos_of_pos net.hR _
      field_simp [hR.ne']
    rw [hcongr]
    exact integrable_complex_powerLaw_kernel net.halpha ha
  rw [typeOnlySuccessProb_eq_prod_exp net (measurable_powerLawPathLoss net.alpha)
    (powerLawPathLoss_nonneg net.alpha)
    (powerLawPathLoss_pos net.alpha net.typicalTx_ne_zero)
    hk1 hkK hi1 hiK hθ hM hint, ← Real.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let a : ℝ := θ * ((t : ℝ) / (k : ℝ)) * net.R ^ net.alpha
  have ha : 0 ≤ a := by
    dsimp only [a]
    have h1 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ net.R ^ net.alpha := Real.rpow_nonneg net.hR.le _
    positivity
  have hcongr :
      (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * powerLawPathLoss net.alpha x /
        ((k : ℝ) * powerLawPathLoss net.alpha net.typicalTx))⁻¹) =
      fun x : ℂ ↦ 1 - (1 + a * ‖x‖ ^ (-net.alpha))⁻¹ := by
    ext x
    rw [powerLawPathLoss_def, powerLawPathLoss_typicalTx, Real.rpow_neg net.hR.le]
    dsimp only [a]
    congr 3
    have hR : 0 < net.R ^ net.alpha := Real.rpow_pos_of_pos net.hR _
    field_simp [hR.ne']
  have hadelta : a ^ net.delta =
      θ ^ net.delta * ((t : ℝ) / (k : ℝ)) ^ net.delta * net.R ^ 2 := by
    dsimp only [a]
    have h1 : 0 ≤ (t : ℝ) / (k : ℝ) := by positivity
    have h2 : 0 ≤ net.R ^ net.alpha := Real.rpow_nonneg net.hR.le _
    rw [Real.mul_rpow (mul_nonneg hθ h1) h2, Real.mul_rpow hθ h1,
      ← Real.rpow_mul net.hR.le, net.delta_def]
    have hexp : net.alpha * (2 / net.alpha) = 2 := by
      have hα0 : net.alpha ≠ 0 := by linarith [net.halpha]
      field_simp [hα0]
    rw [hexp, Real.rpow_two]
  rw [hcongr, integral_complex_powerLaw_kernel net.halpha ha, ← net.delta_def, hadelta]
  ring

/-- Theorem 1 (`eq:pt`): specialization of `theorem1_powerLaw_typeOnlySuccessProb` to the
Random BA scheme `p_{k,i}^{(t)} = \binom{k}{t}\binom{K-k}{i-t} / \binom{K}{i}`. -/
theorem theorem1_randomBA_typeOnlySuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    (hscheme : net.scheme = randomBAScheme net.K)
    {k i : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (hi1 : 1 ≤ i) (hiK : i ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    typeOnlySuccessProb P M net (powerLawPathLoss net.alpha) net.typicalTx k i θ =
      Real.exp (-net.lam * net.typeProb.prob i *
        (Real.pi * net.R ^ 2 * Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) *
        θ ^ net.delta *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          randomOverlapProb net.K k i t * ((t : ℝ) / (k : ℝ)) ^ net.delta) := by
  rw [theorem1_powerLaw_typeOnlySuccessProb net hk1 hkK hi1 hiK hθ hM, hscheme]
  simp

/-- Theorem 1 (`eq:pt_cont`): specialization of `theorem1_powerLaw_typeOnlySuccessProb` to the
Contiguous BA scheme. -/
theorem theorem1_contiguousBA_typeOnlySuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    (hscheme : net.scheme = contiguousBAScheme net.K)
    {k i : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (hi1 : 1 ≤ i) (hiK : i ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    typeOnlySuccessProb P M net (powerLawPathLoss net.alpha) net.typicalTx k i θ =
      Real.exp (-net.lam * net.typeProb.prob i *
        (Real.pi * net.R ^ 2 * Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) *
        θ ^ net.delta *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          contiguousOverlapProb net.K k i t * ((t : ℝ) / (k : ℝ)) ^ net.delta) := by
  rw [theorem1_powerLaw_typeOnlySuccessProb net hk1 hkK hi1 hiK hθ hM, hscheme]
  simp

/-- Closed-form overall success probability `p_{\mathrm{s}}(\theta)` for the power-law path-loss
model (`eq:int_suc`, Section IV-A). -/
theorem overallSuccessProb_powerLaw_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {M : ℕ → Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : ∀ k ∈ Finset.Icc 1 net.K,
      IsPoissonRandomMeasure P (M k)
        (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    overallSuccessProb net
      (fun k θ' ↦ perTypeSuccessProb P (M k) (powerLawPathLoss net.alpha) net.typicalTx k θ') θ =
      ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k *
        Real.exp (-net.lam *
          (Real.pi * net.R ^ 2 * Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) *
          θ ^ net.delta *
          ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
            ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
              net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) ^ net.delta) := by
  rw [overallSuccessProb_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mem := Finset.mem_Icc.mp hk
  have hint_k : ∀ i ∈ Finset.Icc 1 net.K, ∀ t ∈ Finset.Icc (i + k - net.K) (min k i),
      Integrable (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * powerLawPathLoss net.alpha x /
        ((k : ℝ) * powerLawPathLoss net.alpha net.typicalTx))⁻¹) volume := by
    intro i _ t _
    let a : ℝ := θ * ((t : ℝ) / (k : ℝ)) * net.R ^ net.alpha
    have ha : 0 ≤ a := by
      dsimp only [a]
      have h1 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ net.R ^ net.alpha := Real.rpow_nonneg net.hR.le _
      positivity
    have hcongr :
        (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * powerLawPathLoss net.alpha x /
          ((k : ℝ) * powerLawPathLoss net.alpha net.typicalTx))⁻¹) =
        fun x : ℂ ↦ 1 - (1 + a * ‖x‖ ^ (-net.alpha))⁻¹ := by
      ext x
      rw [powerLawPathLoss_def, powerLawPathLoss_typicalTx, Real.rpow_neg net.hR.le]
      dsimp only [a]
      congr 3
      have hR : 0 < net.R ^ net.alpha := Real.rpow_pos_of_pos net.hR _
      field_simp [hR.ne']
    rw [hcongr]
    exact integrable_complex_powerLaw_kernel net.halpha ha
  rw [lemma1_perTypeSuccessProb_eq_prod net (measurable_powerLawPathLoss net.alpha)
    (powerLawPathLoss_nonneg net.alpha)
    (powerLawPathLoss_pos net.alpha net.typicalTx_ne_zero)
    hk_mem.1 hk_mem.2 hθ (hM k hk) hint_k]
  have hprod_eq :
      ∏ i ∈ Finset.Icc 1 net.K,
        typeOnlySuccessProb P (M k) net (powerLawPathLoss net.alpha) net.typicalTx k i θ =
      ∏ i ∈ Finset.Icc 1 net.K,
        Real.exp (-net.lam * net.typeProb.prob i *
          (Real.pi * net.R ^ 2 * Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) *
          θ ^ net.delta *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) ^ net.delta) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_mem := Finset.mem_Icc.mp hi
    exact theorem1_powerLaw_typeOnlySuccessProb net hk_mem.1 hk_mem.2 hi_mem.1 hi_mem.2 hθ
      (hM k hk)
  rw [hprod_eq, ← Real.exp_sum, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### Bounded Path-Loss Model and Singular Limit `c₀ → 0⁺` (Section IV-A) -/

/-- Closed-form per-type-`i` interference success probability `p_{\mathrm{s}}^{(k,i)}(\theta)`
for the bounded path-loss function `\ell(x) = (c_0 + \|x\|^\alpha)^{-1}` with `c_0 > 0`
(Section IV-A). -/
theorem boundedPathLoss_typeOnlySuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    {k i : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (hi1 : 1 ≤ i) (hiK : i ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    typeOnlySuccessProb P M net (boundedPathLoss c₀ net.alpha) net.typicalTx k i θ =
      Real.exp (-net.typeProb.prob i *
        (net.lam * Real.pi * (c₀ + net.R ^ net.alpha) *
          Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) * θ *
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) *
            (θ * ((t : ℝ) / (k : ℝ)) * (c₀ + net.R ^ net.alpha) + c₀) ^ (net.delta - 1)) := by
  have hint : ∀ t ∈ Finset.Icc (i + k - net.K) (min k i),
      Integrable (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * boundedPathLoss c₀ net.alpha x /
        ((k : ℝ) * boundedPathLoss c₀ net.alpha net.typicalTx))⁻¹) volume := by
    intro t _
    let A : ℝ := θ * ((t : ℝ) / (k : ℝ)) * (c₀ + net.R ^ net.alpha)
    have hA : 0 ≤ A := by
      dsimp only [A]
      have h1 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ net.R ^ net.alpha := Real.rpow_nonneg net.hR.le _
      positivity
    have hcongr :
        (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * boundedPathLoss c₀ net.alpha x /
          ((k : ℝ) * boundedPathLoss c₀ net.alpha net.typicalTx))⁻¹) =
        fun x : ℂ ↦ 1 - (1 + A / (c₀ + ‖x‖ ^ net.alpha))⁻¹ := by
      ext x
      rw [boundedPathLoss_def, boundedPathLoss_typicalTx]
      dsimp only [A]
      congr 3
      have h1 : 0 < c₀ + ‖x‖ ^ net.alpha := by
        have : 0 ≤ ‖x‖ ^ net.alpha := Real.rpow_nonneg (norm_nonneg x) _
        linarith
      have h2 : 0 < c₀ + net.R ^ net.alpha := by
        have : 0 ≤ net.R ^ net.alpha := Real.rpow_nonneg net.hR.le _
        linarith
      field_simp [h1.ne', h2.ne']
    rw [hcongr]
    exact integrable_complex_boundedPathLoss_kernel hc₀ net.halpha hA
  rw [typeOnlySuccessProb_eq_prod_exp net (measurable_boundedPathLoss c₀ net.alpha)
    (boundedPathLoss_nonneg hc₀.le net.alpha)
    (boundedPathLoss_pos hc₀ net.alpha net.typicalTx)
    hk1 hkK hi1 hiK hθ hM hint, ← Real.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let A : ℝ := θ * ((t : ℝ) / (k : ℝ)) * (c₀ + net.R ^ net.alpha)
  have hA : 0 ≤ A := by
    dsimp only [A]
    have h1 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ net.R ^ net.alpha := Real.rpow_nonneg net.hR.le _
    positivity
  have hcongr :
      (fun x : ℂ ↦ 1 - (1 + θ * (t : ℝ) * boundedPathLoss c₀ net.alpha x /
        ((k : ℝ) * boundedPathLoss c₀ net.alpha net.typicalTx))⁻¹) =
      fun x : ℂ ↦ 1 - (1 + A / (c₀ + ‖x‖ ^ net.alpha))⁻¹ := by
    ext x
    rw [boundedPathLoss_def, boundedPathLoss_typicalTx]
    dsimp only [A]
    congr 3
    have h1 : 0 < c₀ + ‖x‖ ^ net.alpha := by
      have : 0 ≤ ‖x‖ ^ net.alpha := Real.rpow_nonneg (norm_nonneg x) _
      linarith
    have h2 : 0 < c₀ + net.R ^ net.alpha := by
      have : 0 ≤ net.R ^ net.alpha := Real.rpow_nonneg net.hR.le _
      linarith
    field_simp [h1.ne', h2.ne']
  rw [hcongr, integral_complex_boundedPathLoss_kernel hc₀ net.halpha hA, ← net.delta_def]
  dsimp only [A]
  have hcomm : c₀ + θ * ((t : ℝ) / (k : ℝ)) * (c₀ + net.R ^ net.alpha) =
      θ * ((t : ℝ) / (k : ℝ)) * (c₀ + net.R ^ net.alpha) + c₀ := add_comm _ _
  rw [hcomm]
  ring

/-- Convergence as `c₀ → 0⁺` of the bounded path-loss success probability to the singular
power-law success probability (Section IV-A, line 350). -/
theorem tendsto_boundedPathLoss_typeOnlySuccessProb_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {k i : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (hi1 : 1 ≤ i) (hiK : i ≤ net.K)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    Filter.Tendsto
      (fun c₀ : ℝ ↦
        typeOnlySuccessProb P M net (boundedPathLoss c₀ net.alpha) net.typicalTx k i θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (typeOnlySuccessProb P M net (powerLawPathLoss net.alpha) net.typicalTx k i θ)) := by
  have hev : (fun c₀ : ℝ ↦
      typeOnlySuccessProb P M net (boundedPathLoss c₀ net.alpha) net.typicalTx k i θ) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)]
      fun c₀ : ℝ ↦
        Real.exp (-net.typeProb.prob i *
          (net.lam * Real.pi * (c₀ + net.R ^ net.alpha) *
            Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) * θ *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) *
              (θ * ((t : ℝ) / (k : ℝ)) * (c₀ + net.R ^ net.alpha) + c₀) ^ (net.delta - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with c₀ hc₀
    exact boundedPathLoss_typeOnlySuccessProb net hc₀ hk1 hkK hi1 hiK hθ hM
  rw [Filter.tendsto_congr' hev,
    theorem1_powerLaw_typeOnlySuccessProb net hk1 hkK hi1 hiK hθ hM]
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · simp [Real.zero_rpow net.delta_pos.ne']
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRα_pos : 0 < net.R ^ net.alpha := Real.rpow_pos_of_pos net.hR _
    have hcont_id : Filter.Tendsto (fun c₀ : ℝ ↦ c₀) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      continuousWithinAt_id
    have hCb : Filter.Tendsto
        (fun c₀ : ℝ ↦ net.lam * Real.pi * (c₀ + net.R ^ net.alpha) *
          Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (net.lam * Real.pi * (0 + net.R ^ net.alpha) *
          Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta))) :=
      (((tendsto_const_nhds.mul (hcont_id.add tendsto_const_nhds)).mul
        tendsto_const_nhds).mul tendsto_const_nhds)
    have hsum : Filter.Tendsto
        (fun c₀ : ℝ ↦ ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) *
            (θ * ((t : ℝ) / (k : ℝ)) * (c₀ + net.R ^ net.alpha) + c₀) ^ (net.delta - 1))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.scheme.overlapProb k i t * θ⁻¹ *
            (θ * ((t : ℝ) / (k : ℝ)) * net.R ^ net.alpha) ^ net.delta *
            (net.R ^ net.alpha)⁻¹)) := by
      refine tendsto_finset_sum_nhds _ fun t _ ↦ ?_
      rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
      · simp [Real.zero_rpow net.delta_pos.ne']
      · have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
        let r : ℝ := θ * ((t : ℝ) / (k : ℝ))
        have hr_pos : 0 < r := by
          dsimp only [r]
          positivity
        have hbase_tend : Filter.Tendsto
            (fun c₀ : ℝ ↦ r * (c₀ + net.R ^ net.alpha) + c₀)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (r * (0 + net.R ^ net.alpha) + 0)) :=
          (tendsto_const_nhds.mul (hcont_id.add tendsto_const_nhds)).add hcont_id
        have hbase_pos : r * (0 + net.R ^ net.alpha) + 0 ≠ 0 := by positivity
        have hrpow_tend : Filter.Tendsto
            (fun c₀ : ℝ ↦ (r * (c₀ + net.R ^ net.alpha) + c₀) ^ (net.delta - 1))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds ((r * (0 + net.R ^ net.alpha) + 0) ^ (net.delta - 1))) :=
          (Real.continuousAt_rpow_const _ _ (Or.inl hbase_pos)).tendsto.comp hbase_tend
        have hterm_tend := (tendsto_const_nhds (x := net.scheme.overlapProb k i t *
          ((t : ℝ) / (k : ℝ)))).mul hrpow_tend
        have hlim_eq :
            net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) *
              (r * (0 + net.R ^ net.alpha) + 0) ^ (net.delta - 1) =
            net.scheme.overlapProb k i t * θ⁻¹ *
              (θ * ((t : ℝ) / (k : ℝ)) * net.R ^ net.alpha) ^ net.delta *
              (net.R ^ net.alpha)⁻¹ := by
          rw [zero_add, add_zero]
          have htk_eq : (t : ℝ) / (k : ℝ) = θ⁻¹ * r := by
            dsimp only [r]
            rw [inv_mul_cancel_left₀ hθ_pos.ne']
          have h1 : (r * net.R ^ net.alpha) ^ (net.delta - 1) =
              r ^ (net.delta - 1) * (net.R ^ net.alpha) ^ (net.delta - 1) :=
            Real.mul_rpow hr_pos.le hRα_pos.le
          have h2 : r * r ^ (net.delta - 1) = r ^ net.delta := by
            rw [← Real.rpow_one_add' hr_pos.le (by linarith [net.delta_pos] :
              (1 : ℝ) + (net.delta - 1) ≠ 0)]
            ring_nf
          have h3 : (net.R ^ net.alpha) ^ (net.delta - 1) =
              (net.R ^ net.alpha) ^ net.delta * (net.R ^ net.alpha)⁻¹ := by
            rw [Real.rpow_sub hRα_pos, Real.rpow_one, div_eq_mul_inv]
          have h4 : (r * net.R ^ net.alpha) ^ net.delta =
              r ^ net.delta * (net.R ^ net.alpha) ^ net.delta :=
            Real.mul_rpow hr_pos.le hRα_pos.le
          rw [htk_eq, mul_inv_cancel_left₀ hθ_pos.ne', h1]
          calc net.scheme.overlapProb k i t * (θ⁻¹ * r) *
                (r ^ (net.delta - 1) * (net.R ^ net.alpha) ^ (net.delta - 1))
              = net.scheme.overlapProb k i t * θ⁻¹ * (r * r ^ (net.delta - 1)) *
                  (net.R ^ net.alpha) ^ (net.delta - 1) := by ring
            _ = net.scheme.overlapProb k i t * θ⁻¹ *
                  (r * net.R ^ net.alpha) ^ net.delta * (net.R ^ net.alpha)⁻¹ := by
                rw [h2, h3, h4]
                ring
        rwa [hlim_eq] at hterm_tend
    have hexp_tend : Filter.Tendsto
        (fun c₀ : ℝ ↦ -net.typeProb.prob i *
          (net.lam * Real.pi * (c₀ + net.R ^ net.alpha) *
            Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) * θ *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) *
              (θ * ((t : ℝ) / (k : ℝ)) * (c₀ + net.R ^ net.alpha) + c₀) ^ (net.delta - 1))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-net.typeProb.prob i *
          (net.lam * Real.pi * (0 + net.R ^ net.alpha) *
            Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) * θ *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            net.scheme.overlapProb k i t * θ⁻¹ *
              (θ * ((t : ℝ) / (k : ℝ)) * net.R ^ net.alpha) ^ net.delta *
              (net.R ^ net.alpha)⁻¹)) :=
      (((tendsto_const_nhds.mul hCb).mul tendsto_const_nhds).mul hsum)
    have hlim_tot :
        -net.typeProb.prob i *
          (net.lam * Real.pi * (0 + net.R ^ net.alpha) *
            Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) * θ *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            net.scheme.overlapProb k i t * θ⁻¹ *
              (θ * ((t : ℝ) / (k : ℝ)) * net.R ^ net.alpha) ^ net.delta *
              (net.R ^ net.alpha)⁻¹ =
        -net.lam * net.typeProb.prob i *
          (Real.pi * net.R ^ 2 * Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) *
          θ ^ net.delta *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) ^ net.delta := by
      rw [zero_add, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h1 : (θ * ((t : ℝ) / (k : ℝ)) * net.R ^ net.alpha) ^ net.delta =
          θ ^ net.delta * ((t : ℝ) / (k : ℝ)) ^ net.delta * net.R ^ 2 := by
        have htk : 0 ≤ (t : ℝ) / (k : ℝ) := by positivity
        rw [Real.mul_rpow (mul_nonneg hθ_pos.le htk) hRα_pos.le,
          Real.mul_rpow hθ_pos.le htk, ← Real.rpow_mul net.hR.le, net.delta_def]
        have hexp : net.alpha * (2 / net.alpha) = 2 := by
          have hα0 : net.alpha ≠ 0 := by linarith [net.halpha]
          field_simp [hα0]
        rw [hexp, Real.rpow_two]
      rw [h1]
      calc -net.typeProb.prob i *
            (net.lam * Real.pi * net.R ^ net.alpha *
              Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) * θ *
            (net.scheme.overlapProb k i t * θ⁻¹ *
              (θ ^ net.delta * ((t : ℝ) / (k : ℝ)) ^ net.delta * net.R ^ 2) *
              (net.R ^ net.alpha)⁻¹)
          = -net.lam * net.typeProb.prob i *
              (Real.pi * net.R ^ 2 * Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) *
              θ ^ net.delta *
              (net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) ^ net.delta) *
              (θ * θ⁻¹) * (net.R ^ net.alpha * (net.R ^ net.alpha)⁻¹) := by ring
        _ = -net.lam * net.typeProb.prob i *
              (Real.pi * net.R ^ 2 * Real.Gamma (1 + net.delta) * Real.Gamma (1 - net.delta)) *
              θ ^ net.delta *
              (net.scheme.overlapProb k i t * ((t : ℝ) / (k : ℝ)) ^ net.delta) := by
            rw [mul_inv_cancel₀ hθ_pos.ne', mul_inv_cancel₀ hRα_pos.ne', mul_one, mul_one]
    rw [hlim_tot] at hexp_tend
    exact Real.continuous_exp.continuousAt.tendsto.comp hexp_tend

end

end

end Papers.arxiv_2108_11472
