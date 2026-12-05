module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.DistortionRiskMeasures
public import Papers.arxiv_2112_09959.QuantileRiskCoeffs
public import PaperLib.Analysis.Convex.NonconvexEnvelope

import PaperLib.Probability.Decision.SpectralRiskMeasure
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Stieltjes
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Quantile.Map

/-!
# Closed-Form Standard Risk Coefficients for Distortion Risk Measures

Formalization of Section 4.3 (`sec:standard-risk`) Proposition 12 (`proposition:distortion`) of
Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"*
(`arXiv:2112.09959v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Spectral/Kusuoka risk measures (Definitions 15–16, Propositions 10–11) are in
`SpectralRiskCoeffs.lean`, and Definition 17 / `eq:rep` are in `DistortionRiskMeasures.lean`.

## Main declarations

1. **Proposition 12 (`proposition:distortion`, `arxiv.tex:802–804, 2036–2038`)**:
   `intrinsicStandardRiskCoeff_distortion_M2`, `standardRiskCoeff_distortion_M2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 0. Shared 1D Standardized Projection, Partition, and Spectral Helpers -/

section Shared1DHelpers

variable {n : ℕ}

private lemma neZero_of_inner_pos {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) : NeZero n :=
  ⟨fun hn ↦ by subst hn; rw [Subsingleton.elim w 0, inner_zero_left] at hw; exact lt_irrefl 0 hw⟩

private def unitBasisE0 [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (1 : ℝ)

private lemma inner_unitBasisE0_smul [NeZero n] (t : ℝ) :
    ⟪(unitBasisE0 (n := n)), t • unitBasisE0⟫ = t := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq]; simp [unitBasisE0]

private def embedE0 [NeZero n] (ν : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ν.map (fun t : ℝ ↦ t • unitBasisE0)

private lemma embedE0_mem_M2 [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) : embedE0 (n := n) ν ∈ M2 n := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.id ℝ ℝ).smulRight unitBasisE0
  have hL : (fun t : ℝ ↦ t • unitBasisE0 (n := n)) = L := by ext t i; simp [L]
  refine ⟨isProb_map_meas_of_prob (by fun_prop), ?_⟩
  rw [embedE0, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop), hL]
  exact L.comp_memLp' hν_lp

private lemma embedE0_map_inner [NeZero n] (ν : Measure ℝ) :
    (embedE0 (n := n) ν).map (fun x ↦ ⟪unitBasisE0, x⟫) = ν := by
  rw [embedE0, Measure.map_map (by fun_prop) (by fun_prop),
    show (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪unitBasisE0, x⟫) ∘
      (fun t : ℝ ↦ t • unitBasisE0) = id by ext t; exact inner_unitBasisE0_smul t, Measure.map_id]

private lemma embedE0_covMatrix_ne_zero [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hm : ∫ t, t ∂ν = 0) (hs : ∫ t, t ^ 2 ∂ν = 1) :
    TauCeti.covMatrix (embedE0 (n := n) ν) ≠ 0 := by
  have hmean : ∫ x, x ∂embedE0 (n := n) ν = 0 := by
    change ∫ x, id x ∂(embedE0 (n := n) ν) = 0
    rw [embedE0, integral_map (by fun_prop) continuous_id.aestronglyMeasurable]
    simp only [id_eq, integral_smul_const, hm, zero_smul]
  intro hcov0
  have h1 := integral_inner_sub_sq_eq_of_mem_M2 (embedE0_mem_M2 (n := n) hν_lp) unitBasisE0
  simp only [hmean, hcov0, sub_zero, map_zero, LinearMap.zero_apply, inner_zero_right] at h1
  rw [embedE0, integral_map (by fun_prop) (by fun_prop)] at h1
  simp_rw [inner_unitBasisE0_smul] at h1; rw [hs] at h1; norm_num at h1

private lemma mem_M2_proj_moments {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (v : EuclideanSpace ℝ (Fin n)) (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) (hs : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1) :
    let ν := Q.map (fun x ↦ ⟪v, x⟫)
    IsProbabilityMeasure ν ∧ MemLp (id : ℝ → ℝ) 2 ν ∧ ∫ t, t ∂ν = 0 ∧ ∫ t, t ^ 2 ∂ν = 1 := by
  have _ := hQ.1
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫) := by fun_prop
  refine ⟨isProb_map_meas_of_prob hmeas,
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable).mpr
      ((innerSL ℝ v).comp_memLp' hQ.2),
    by change ∫ t, id t ∂(Q.map (fun x ↦ ⟪v, x⟫)) = 0
       rwa [integral_map hmeas.aemeasurable continuous_id.aestronglyMeasurable],
    by rw [integral_map hmeas.aemeasurable (by fun_prop)]; exact hs⟩

private lemma mem_intrinsic_embedE0 [NeZero n] (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    {ν : Measure ℝ} (hνS : embedE0 (n := n) ν ∈ S) (hm : ∫ t, t ∂ν = 0)
    (hs : ∫ t, t ^ 2 ∂ν = 1) :
    R (embedE0 (n := n) ν) (fun x ↦ ⟪unitBasisE0, x⟫) ∈ intrinsicStandardRiskSet S R :=
  ⟨embedE0 (n := n) ν, unitBasisE0, hνS,
    by rw [embedE0, integral_map (by fun_prop) (by fun_prop)]; simpa [inner_unitBasisE0_smul],
    by rw [embedE0, integral_map (by fun_prop) (by fun_prop)]; simpa [inner_unitBasisE0_smul], rfl⟩

private lemma distortionRiskFamily_eq_of_map {m : ℕ} (h : ℝ → ℝ)
    {Q₁ : Measure (EuclideanSpace ℝ (Fin n))} {ℓ₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q₂ : Measure (EuclideanSpace ℝ (Fin m))} {ℓ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (heq : Q₁.map ℓ₁ = Q₂.map ℓ₂) :
    distortionRiskFamily h Q₁ ℓ₁ = distortionRiskFamily h Q₂ ℓ₂ := by
  by_cases h_int : IntegrableOn (fun τ ↦ 1 - h (cdf (Q₁.map ℓ₁) τ)) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun τ ↦ h (cdf (Q₁.map ℓ₁) τ)) (Set.Iic (0 : ℝ))
  · rw [distortionRiskFamily_eq_of_integrableOn _ _ _ h_int.1 h_int.2,
      distortionRiskFamily_eq_of_integrableOn _ _ _ (heq ▸ h_int.1) (heq ▸ h_int.2), heq]
  · rw [distortionRiskFamily_eq_zero_of_not_integrableOn _ _ _ h_int,
      distortionRiskFamily_eq_zero_of_not_integrableOn _ _ _ (heq ▸ h_int)]

private def radamacherDist : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ)

private lemma radamacherDist_basic :
    IsProbabilityMeasure radamacherDist ∧ MemLp (id : ℝ → ℝ) 2 radamacherDist ∧
      ∫ t, t ∂radamacherDist = 0 ∧ ∫ t, t ^ 2 ∂radamacherDist = 1 := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hdir : ∀ x : ℝ, MemLp (id : ℝ → ℝ) 2 (ENNReal.ofReal (1 / 2) • Measure.dirac x) := fun x ↦
    ((memLp_congr_ae ((ae_dirac_iff isClosed_singleton.measurableSet).mpr rfl)).mpr
      (memLp_const _)).smul_measure ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure radamacherDist := ⟨by
    simp only [radamacherDist, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h12 h12]; norm_num⟩
  refine ⟨hprob, memLp_add_measure.mpr ⟨hdir 1, hdir (-1)⟩, ?_, ?_⟩ <;>
  · simp only [radamacherDist]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal h12]; norm_num

private lemma isProbabilityMeasure_volume_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]; norm_num⟩

private lemma integral_sub_one_sq_Ioo {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1))
    (hf1 : ∫ τ in Set.Ioo (0 : ℝ) 1, f τ = 1)
    (hf2 : IntegrableOn (fun τ ↦ f τ ^ 2) (Set.Ioo (0 : ℝ) 1)) :
    ∫ τ in Set.Ioo (0 : ℝ) 1, (f τ - 1) ^ 2 = (∫ τ in Set.Ioo (0 : ℝ) 1, f τ ^ 2) - 1 := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hsub : IntegrableOn (fun τ ↦ f τ ^ 2 - 2 * f τ) (Set.Ioo (0 : ℝ) 1) :=
    hf2.sub (hf_int.const_mul 2)
  have heq : (fun τ : ℝ ↦ (f τ - 1) ^ 2) = fun τ ↦ (f τ ^ 2 - 2 * f τ) + 1 := by ext τ; ring
  rw [heq, integral_add hsub h1, integral_sub hf2 (hf_int.const_mul 2), integral_const_mul,
    hf1, setIntegral_const, Measure.real, Real.volume_Ioo]; norm_num; ring

private lemma spectral_upper_1D {ψ : ℝ → ℝ} (hψ : IsRiskSpectrum ψ)
    (hψ_sq : IntegrableOn (fun τ ↦ ψ τ ^ 2) (Set.Ioo (0 : ℝ) 1))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_lp : MemLp (id : ℝ → ℝ) 2 ν)
    (hm : ∫ t, t ∂ν = 0) (hs : ∫ t, t ^ 2 ∂ν = 1) :
    spectralRiskMeasure ψ ν ≤ Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1, ψ τ ^ 2) - 1) := by
  have _ := isProbabilityMeasure_volume_Ioo_zero_one
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hmp : MeasurePreserving ν.quantile μ₀ ν := Measure.measurePreserving_quantile ν
  have hq_lp : MemLp ν.quantile 2 μ₀ := hν_lp.comp_measurePreserving hmp
  have hq_sq : ∫ u, ν.quantile u ^ 2 ∂μ₀ = 1 := by
    conv_rhs => rw [← hs, ← hmp.map_eq]
    exact (integral_map (Measure.measurable_quantile ν).aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm
  have hψ_lp : MemLp ψ 2 μ₀ :=
    (memLp_two_iff_integrable_sq hψ.integrableOn.aestronglyMeasurable).mpr hψ_sq
  have hg_lp : MemLp (fun τ ↦ ψ τ - 1) 2 μ₀ := hψ_lp.sub (memLp_const 1)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg_lp hq_lp
  have hprod : Integrable (fun u ↦ ψ u * ν.quantile u) μ₀ := hψ_lp.integrable_mul hq_lp
  have hcross : ∫ u, (ψ u - 1) * ν.quantile u ∂μ₀ = spectralRiskMeasure ψ ν := by
    have hsub : (fun u ↦ (ψ u - 1) * ν.quantile u) = fun u ↦ ψ u * ν.quantile u - ν.quantile u := by
      ext u; ring
    rw [hsub, integral_sub hprod (hq_lp.integrable one_le_two),
      Measure.setIntegral_quantile_eq_integral, hm, sub_zero, spectralRiskMeasure_apply]
  rw [hcross, hq_sq, mul_one,
    integral_sub_one_sq_Ioo hψ.integrableOn hψ.setIntegral_eq_one hψ_sq] at hcs
  exact Real.le_sqrt_of_sq_le hcs

private lemma sum_fin_succ_sub_castSucc {K : ℕ} (f : Fin (K + 1) → ℝ) :
    ∑ i : Fin K, (f i.succ - f i.castSucc) = f (Fin.last K) - f 0 := by
  have := Fin.sum_univ_succ f; have := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]; linarith

private lemma sum_fin_lt_eq {K : ℕ} (U : Fin (K + 1) → ℝ) (m : ℕ) (hm : m ≤ K) :
    ∑ i : Fin K, (if (i : ℕ) < m then U i.succ - U i.castSucc else 0) =
      U ⟨m, Nat.lt_succ_of_le hm⟩ - U 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ K := Nat.le_of_succ_le hm
    have hsplit : ∀ i : Fin K, (if (i : ℕ) < m + 1 then U i.succ - U i.castSucc else 0) =
        (if (i : ℕ) < m then U i.succ - U i.castSucc else 0) +
          if i = ⟨m, hm⟩ then U i.succ - U i.castSucc else 0 := fun i ↦ by
      by_cases hi : (i : ℕ) = m
      · simp [show i = ⟨m, hm⟩ from Fin.ext hi]
      · simp [show (i : ℕ) < m + 1 ↔ (i : ℕ) < m by omega,
          show i ≠ ⟨m, hm⟩ from fun h ↦ hi (congrArg Fin.val h)]
    simp_rw [hsplit, Finset.sum_add_distrib, ih hm', Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    change U ⟨m, _⟩ - U 0 + (U (⟨m, hm⟩ : Fin K).succ - U (⟨m, hm⟩ : Fin K).castSucc) = _
    rw [show (⟨m, hm⟩ : Fin K).castSucc = ⟨m, Nat.lt_succ_of_le hm'⟩ from rfl,
      show (⟨m, hm⟩ : Fin K).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ from rfl]; ring

private lemma Ioc_partition_pairwise_and_iUnion {K : ℕ} {u : Fin (K + 1) → ℝ}
    (hu_mono : StrictMono u) (hu0 : u 0 = 0) (huK : u (Fin.last K) = 1) :
    Pairwise (Function.onFun Disjoint fun i : Fin K ↦ Set.Ioc (u i.castSucc) (u i.succ)) ∧
      ⋃ i : Fin K, Set.Ioc (u i.castSucc) (u i.succ) = Set.Ioc (0 : ℝ) 1 := by
  refine ⟨fun i j hij ↦ ?_, Set.Subset.antisymm (Set.iUnion_subset fun i x hx ↦ ?_) fun x hx ↦ ?_⟩
  · rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : i.succ ≤ j.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
      linarith [hu_mono.monotone hle, hxi.2, hxj.1]
    · have hle : j.succ ≤ i.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
      linarith [hu_mono.monotone hle, hxi.1, hxj.2]
  · exact ⟨(hu0 ▸ hu_mono.monotone (Fin.zero_le i.castSucc)).trans_lt hx.1,
      hx.2.trans (huK ▸ hu_mono.monotone (Fin.le_last i.succ))⟩
  · have hex : ∃ m : ℕ, ∃ hm : m < K + 1, x ≤ u ⟨m, hm⟩ :=
      ⟨K, Nat.lt_succ_self K, hx.2.trans_eq huK.symm⟩
    let j0 : ℕ := Nat.find hex; obtain ⟨hj0_lt, hxj0⟩ := Nat.find_spec hex
    have hj0_pos : 0 < j0 := by
      by_contra h0; have h0' : j0 = 0 := by omega
      rw [show (⟨j0, hj0_lt⟩ : Fin (K + 1)) = 0 from Fin.ext h0', hu0] at hxj0; linarith [hx.1]
    let i : Fin K := ⟨j0 - 1, by omega⟩
    have hx_gt : u i.castSucc < x := by
      by_contra hle; push Not at hle
      exact Nat.find_min hex (show i.1 < j0 by simp [i]; omega) ⟨i.castSucc.2, hle⟩
    exact Set.mem_iUnion.mpr ⟨i, hx_gt,
      (show (⟨j0, hj0_lt⟩ : Fin (K + 1)) = i.succ from Fin.ext (by simp [i]; omega)) ▸ hxj0⟩

end Shared1DHelpers

/-! ### 1. Proposition 12 (`proposition:distortion`): Convex Envelope Formula -/

section PropositionDistortion

variable {n : ℕ}

private lemma bddBelow_Icc_distortion {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) :
    BddBelow (h '' Set.Icc (0 : ℝ) 1) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact ha.nonneg ht⟩

private lemma convexOn_hCvx {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) := by
  have hc := Convex.convexOn_convexEnvelopeOf (bddBelow_Icc_distortion ha)
  rwa [(convex_Icc (0 : ℝ) 1).convexHull_eq] at hc

private lemma hCvx_nonneg_le_h {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t ∧
      Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t ≤ h t ∧
      Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t ≤ 1 := by
  have h0 := Convex.le_convexEnvelopeOf_of_mem
    (Convex.IsConvexMinorantOf.const fun _ hx ↦ ha.nonneg hx)
    (by rw [(convex_Icc (0 : ℝ) 1).convexHull_eq]; exact ht)
  have hle := Convex.convexEnvelopeOf_le_of_mem (bddBelow_Icc_distortion ha) ht
  exact ⟨h0, hle, hle.trans (ha.le_one ht)⟩

private lemma hCvx_zero {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) :
    Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h 0 = 0 := by
  have h0 := hCvx_nonneg_le_h ha ⟨le_rfl, zero_le_one⟩; linarith [ha.apply_zero]

private lemma hCvx_tendsto_nhdsLT_one {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) :
    Tendsto (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (𝓝[<] 1) (𝓝 1) ∧
      Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h 1 = 1 := by
  have hb : ∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc δ 1,
      1 - ε ≤ Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t := by
    intro ε hε; set ε' : ℝ := min (ε / 2) (1 / 2 : ℝ)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
    have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (ha.tendsto_nhdsLT_one.eventually (Ioi_mem_nhds (by linarith : 1 - ε' < 1))))
    set δ : ℝ := max (1 / 2 : ℝ) (1 - min (r / 2) (1 / 4 : ℝ))
    have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hδ1 : δ < 1 := max_lt (by norm_num)
      (by linarith [lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 4)])
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    let a : ℝ := (1 - ε') / (1 - δ); let c : ℝ := -(1 - ε') * δ / (1 - δ)
    have hval : ∀ y : ℝ, a * y + c = (1 - ε') * ((y - δ) / (1 - δ)) := fun y ↦ by
      dsimp only [a, c]; field_simp [h1δ.ne']; ring
    have hmin : Convex.IsConvexMinorantOf (Set.Icc (0 : ℝ) 1) h
        (fun t ↦ (a • ContinuousLinearMap.id ℝ ℝ) t + c) := by
      refine Convex.isConvexMinorantOf_affine fun y hy ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hval y]
      by_cases hyδ : y ≤ δ
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) h1δ.le)).trans (ha.nonneg hy)
      · have hle1 : (1 - ε') * ((y - δ) / (1 - δ)) ≤ 1 - ε' :=
          mul_le_of_le_one_right (by linarith) ((div_le_one h1δ).mpr (by linarith [hy.2]))
        rcases eq_or_lt_of_le hy.2 with rfl | hy1
        · rw [ha.apply_one]; linarith
        · have hdist : dist y 1 < r := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy1), neg_sub]
            linarith [le_max_right (1 / 2 : ℝ) (1 - min (r / 2) (1 / 4 : ℝ)),
              min_le_left (r / 2) (1 / 4 : ℝ), not_le.mp hyδ]
          exact hle1.trans (hr hdist hy1).le
    set θ : ℝ := (1 - ε) / (1 - ε'); set δ' := δ + max 0 θ * (1 - δ)
    have hθ_lt : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith [min_le_left (ε / 2) (1 / 2)])
    have hδ'0 : 0 < δ' := by nlinarith [le_max_left (0 : ℝ) θ]
    refine ⟨δ', ⟨hδ'0, by nlinarith [max_lt zero_lt_one hθ_lt]⟩, fun t ht ↦ ?_⟩
    have h_mem := Convex.le_convexEnvelopeOf_of_mem hmin
      (by rw [(convex_Icc (0 : ℝ) 1).convexHull_eq]; exact ⟨hδ'0.le.trans ht.1, ht.2⟩)
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hval t] at h_mem
    have hmx_le : θ ≤ (t - δ) / (1 - δ) :=
      (le_max_right 0 θ).trans ((le_div_iff₀ h1δ).mpr (by dsimp only [δ'] at ht; linarith [ht.1]))
    calc 1 - ε = (1 - ε') * θ := by dsimp only [θ]; field_simp [(by linarith : (1 : ℝ) - ε' ≠ 0)]
      _ ≤ (1 - ε') * ((t - δ) / (1 - δ)) := mul_le_mul_of_nonneg_left hmx_le (by linarith)
      _ ≤ Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t := h_mem
  have h1 : Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h 1 = 1 :=
    le_antisymm (hCvx_nonneg_le_h ha ⟨zero_le_one, le_rfl⟩).2.2
      (le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨δ, hδ, hlo⟩ := hb ε hε; linarith [hlo 1 ⟨hδ.2.le, le_rfl⟩])
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, h1⟩
  obtain ⟨δ, hδ, hlo⟩ := hb (ε / 2) (half_pos hε); rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_gt_nhds hδ.2] with t ht ht1
  have hup := (hCvx_nonneg_le_h ha ⟨hδ.1.le.trans ht.le, ht1.le⟩).2.2
  have hlo' := hlo t ⟨ht.le, ht1.le⟩; rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith

private lemma hCvx_continuousOn {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) :
    ContinuousOn (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Icc (0 : ℝ) 1) := by
  have h0 : ContinuousWithinAt (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]; change Tendsto _ (𝓝[>] 0) (𝓝 _); rw [hCvx_zero ha]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha.tendsto_nhdsGT_zero
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        fun _ ht ↦ (hCvx_nonneg_le_h ha ⟨ht.1.le, ht.2.le⟩).1)
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        fun _ ht ↦ (hCvx_nonneg_le_h ha ⟨ht.1.le, ht.2.le⟩).2.1)
  have h1 : ContinuousWithinAt (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Iic 1) 1 := by
    rw [← continuousWithinAt_Iio_iff_Iic]; change Tendsto _ (𝓝[<] 1) (𝓝 _)
    rw [(hCvx_tendsto_nhdsLT_one ha).2]; exact (hCvx_tendsto_nhdsLT_one ha).1
  exact (convexOn_hCvx ha).continuousOn_Icc h0 h1

private lemma hCvx_monotoneOn {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) :
    MonotoneOn (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [hCvx_zero ha]; exact (hCvx_nonneg_le_h ha hy).1
  · have hy0 : 0 < y := hx0.trans_le hxy
    have hineq := (convexOn_hCvx ha).2 ⟨le_rfl, zero_le_one⟩ hy
      (sub_nonneg.mpr ((div_le_one hy0).mpr hxy)) (div_nonneg hx0.le hy0.le) (by ring)
    rw [show (1 - x / y) • (0 : ℝ) + (x / y) • y = x by
      simp only [smul_eq_mul, zero_add, mul_zero]; field_simp [hy0.ne'],
      smul_eq_mul, smul_eq_mul, hCvx_zero ha, mul_zero, zero_add] at hineq
    exact hineq.trans (mul_le_of_le_one_left (hCvx_nonneg_le_h ha hy).1 ((div_le_one hy0).mpr hxy))

private lemma hCvx_isRightContinuousDistortion {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) :
    IsRightContinuousDistortion (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) := by
  have hcont := hCvx_continuousOn ha; have h1 := hCvx_tendsto_nhdsLT_one ha
  refine ⟨⟨hCvx_monotoneOn ha, hCvx_zero ha, h1.2, ?_, h1.1⟩, fun t ht ↦ ?_⟩
  · have h0 := (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)))
    rwa [hCvx_zero ha] at h0
  · exact (hcont t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with _ hx1 hx2
      exact ⟨ht.1.trans hx1, hx2.le⟩)

private lemma hCvxDeriv_nonneg {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ := by
  have hderiv := (convexOn_hCvx ha).hasDerivWithinAt_rightDeriv_of_mem_interior
    (by rwa [interior_Icc])
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hderiv
  refine ge_of_tendsto hderiv ?_; filter_upwards [Ioo_mem_nhdsGT hτ.2] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hCvx_monotoneOn ha ⟨hτ.1.le, hτ.2.le⟩
    ⟨(hτ.1.trans ht.1).le, ht.2.le⟩ ht.1.le)) (sub_pos.mpr ht.1).le

private lemma hCvxDeriv_mono {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h) :
    MonotoneOn (fun τ ↦ derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ)
      (Set.Ioo (0 : ℝ) 1) := by
  have hm := (convexOn_hCvx ha).monotoneOn_rightDeriv; rwa [interior_Icc] at hm

private lemma hCvxDeriv_integrableOn {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h)
    (hCvx_sq : IntegrableOn
      (fun τ ↦ (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2)
      (Set.Ioo (0 : ℝ) 1)) :
    IntegrableOn
      (fun τ ↦ derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ)
      (Set.Ioo (0 : ℝ) 1) := by
  have _ := isProbabilityMeasure_volume_Ioo_zero_one
  exact ((memLp_two_iff_integrable_sq (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    (hCvxDeriv_mono ha)).aestronglyMeasurable).mpr hCvx_sq).integrable one_le_two

private lemma hCvxDeriv_setIntegral_Ioo {h : ℝ → ℝ} (ha : IsAdmissibleDistortion h)
    (hint : IntegrableOn
      (fun τ ↦ derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ)
      (Set.Ioo (0 : ℝ) 1))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ τ in Set.Ioo a b, derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ =
      Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h b -
        Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set g := Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h
  set g' := fun τ ↦ derivWithin g (Set.Ioi τ) τ
  have hcont := hCvx_continuousOn ha; have hba_pos : 0 < b - a := sub_pos.mpr hlt
  let δ : ℕ → ℝ := fun k ↦ (b - a) / ((k : ℝ) + 3)
  let s : ℕ → Set ℝ := fun k ↦ Set.Ioo (a + δ k) (b - δ k)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hstep : ∀ k : ℕ, 2 * δ k < b - a := fun k ↦ by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hs_sub : ∀ k, s k ⊆ Set.Ioo a b := fun k _ hx ↦
    ⟨by linarith [hx.1, hδ_pos k], by linarith [hx.2, hδ_pos k]⟩
  have hs_mono : Monotone s := fun i j hij _ hx ↦
    have hle : δ j ≤ δ i := div_le_div_of_nonneg_left hba_pos.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 3)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs_union : ⋃ k, s k = Set.Ioo a b := by
    refine Set.Subset.antisymm (Set.iUnion_subset hs_sub) fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
      hba_pos)
    have hk1 : (1 : ℝ) / ((k : ℝ) + 3) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hlt_min : δ k < min (x - a) (b - x) := by
      rw [show δ k = (b - a) * (1 / ((k : ℝ) + 3)) by dsimp only [δ]; ring]
      exact (mul_lt_mul_of_pos_left (hk1.trans hk) hba_pos).trans_eq (mul_div_cancel₀ _ hba_pos.ne')
    exact Set.mem_iUnion.mpr ⟨k, ⟨by linarith [lt_of_lt_of_le hlt_min (min_le_left _ _)],
      by linarith [lt_of_lt_of_le hlt_min (min_le_right _ _)]⟩⟩
  have htend_int : Tendsto (fun k ↦ ∫ τ in s k, g' τ) atTop (𝓝 (∫ τ in Set.Ioo a b, g' τ)) := by
    rw [← hs_union]; exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioo) hs_mono
      (hs_union.symm ▸ hint.mono_set (Set.Ioo_subset_Ioo ha0 hb1))
  have hval_k : ∀ k : ℕ, ∫ τ in s k, g' τ = g (b - δ k) - g (a + δ k) := fun k ↦ by
    have hak_lt : a + δ k < b - δ k := by linarith [hstep k]
    have hIcc_sub : Set.Icc (a + δ k) (b - δ k) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [hx.1, hδ_pos k], by linarith [hx.2, hδ_pos k]⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hak_lt.le]
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real hak_lt.le
      (hcont.mono (hIcc_sub.trans Set.Ioo_subset_Icc_self))
      (fun x hx ↦ (convexOn_hCvx ha).hasDerivWithinAt_rightDeriv_of_mem_interior
        (by rw [interior_Icc]; exact hIcc_sub ⟨hx.1.le, hx.2.le⟩)) (hint.mono_set hIcc_sub)
  have htend_0 : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have htend_rhs : Tendsto (fun k ↦ g (b - δ k) - g (a + δ k)) atTop (𝓝 (g b - g a)) :=
    ((hcont b ⟨ha0.trans hab, hb1⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.sub htend_0)
        (.of_forall fun k ↦ ⟨by linarith [hstep k], by linarith [hδ_pos k]⟩))).sub
    ((hcont a ⟨ha0, hab.trans hb1⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.add htend_0)
        (.of_forall fun k ↦ ⟨by linarith [hδ_pos k], by linarith [hstep k]⟩)))
  exact tendsto_nhds_unique htend_int (by simpa only [hval_k] using htend_rhs)

private lemma distortion_upper_1D {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h)
    (hCvx_sq : IntegrableOn
      (fun τ ↦ (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2)
      (Set.Ioo (0 : ℝ) 1))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_lp : MemLp (id : ℝ → ℝ) 2 ν)
    (hm : ∫ t, t ∂ν = 0) (hs : ∫ t, t ^ 2 ∂ν = 1) :
    distortionRiskFamily h (embedE0 (n := 1) ν) (fun x ↦ ⟪(unitBasisE0 (n := 1)), x⟫) ≤
      Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1,
        (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2) - 1) := by
  have ha := hh.isAdmissibleDistortion
  set g := Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h
  set g' := fun τ ↦ derivWithin g (Set.Ioi τ) τ
  have hint : IntegrableOn g' (Set.Ioo (0 : ℝ) 1) := hCvxDeriv_integrableOn ha hCvx_sq
  have hI1 : ∫ τ in Set.Ioo (0 : ℝ) 1, g' τ = 1 := by
    rw [hCvxDeriv_setIntegral_Ioo ha hint le_rfl zero_le_one le_rfl,
      (hCvx_tendsto_nhdsLT_one ha).2, hCvx_zero ha, sub_zero]
  by_cases hint_h : IntegrableOn (fun τ ↦ 1 - h (cdf ν τ)) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun τ ↦ h (cdf ν τ)) (Set.Iic (0 : ℝ))
  swap
  · rw [distortionRiskFamily_eq_zero_of_not_integrableOn _ _ _
      (by rw [embedE0_map_inner]; exact hint_h)]
    exact Real.sqrt_nonneg _
  rw [distortionRiskFamily_eq_of_integrableOn _ _ _ (by rw [embedE0_map_inner]; exact hint_h.1)
    (by rw [embedE0_map_inner]; exact hint_h.2), embedE0_map_inner]
  let ψ₀ : ℝ → ℝ := fun τ ↦ if τ ≤ 0 then 0 else g' τ
  have hψ₀_Ioo : Set.EqOn ψ₀ g' (Set.Ioo (0 : ℝ) 1) := fun τ hτ ↦
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hτ.1.not_ge
  have hψ₀_spec : IsRiskSpectrum ψ₀ := by
    rw [isRiskSpectrum_iff]
    refine ⟨fun τ hτ ↦ ?_, fun x hx y hy hxy ↦ ?_,
      by rw [setIntegral_congr_fun measurableSet_Ioo hψ₀_Ioo, hI1]⟩
    · dsimp only [ψ₀]; split_ifs with h0
      exacts [le_rfl, hCvxDeriv_nonneg ha ⟨lt_of_not_ge h0, hτ.2⟩]
    · dsimp only [ψ₀]; split_ifs with h0x h0y h0y
      · exact le_rfl
      · exact hCvxDeriv_nonneg ha ⟨lt_of_not_ge h0y, hy.2⟩
      · exact absurd (h0y.trans_lt (lt_of_not_ge h0x)) hxy.not_gt
      · exact hCvxDeriv_mono ha ⟨lt_of_not_ge h0x, hx.2⟩ ⟨lt_of_not_ge h0y, hy.2⟩ hxy
  have hψ₀_sq : IntegrableOn (fun τ ↦ ψ₀ τ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    hCvx_sq.congr_fun (fun τ hτ ↦ by rw [hψ₀_Ioo hτ]) measurableSet_Ioo
  have h_spec_ub := spectral_upper_1D hψ₀_spec hψ₀_sq hν_lp hm hs
  rw [setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [hψ₀_Ioo hτ]] at h_spec_ub
  have hrc_g := hCvx_isRightContinuousDistortion ha
  have hcdf_g := extendDistortion01_isCdf hrc_g; set μ_g := hcdf_g.toStieltjesFunction.measure
  have _ := hcdf_g.isProbabilityMeasure_measure
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let dens : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (g' τ)
  let μ_dens : Measure ℝ := μ₀.withDensity dens
  have hdens_meas : AEMeasurable dens μ₀ :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (hCvxDeriv_mono ha)).ennreal_ofReal
  have hdens_top : ∀ᵐ τ ∂μ₀, dens τ < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hdens_Iic : ∀ x : ℝ, μ_dens (Set.Iic x) = ENNReal.ofReal (extendDistortion01 g x) :=
    fun x ↦ by
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      rcases le_or_gt x 0 with hx0 | hx0
      · have h0 : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ by
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo] at ht; linarith
        rw [h0, setLIntegral_empty, extendDistortion01_apply,
          ite_eq_left_iff.mpr fun h0 ↦ absurd hx0 h0, ENNReal.ofReal_zero]
      · by_cases hx1 : 1 ≤ x
        · have hinter : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 :=
            Set.inter_eq_right.mpr fun _ ht ↦ ht.2.le.trans hx1
          rw [hinter, extendDistortion01_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx0.not_ge,
            ite_eq_left_iff.mpr fun h1' ↦ absurd hx1 h1',
            ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo
              fun τ hτ ↦ hCvxDeriv_nonneg ha hτ), hI1]
        · have h01 : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) x :=
            Set.ext fun _ ↦ ⟨fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt (not_le.mp hx1)⟩⟩
          rw [h01, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
            ← ofReal_integral_eq_lintegral_ofReal
              (hint.mono_set (Set.Ioo_subset_Ioo le_rfl (not_le.mp hx1).le))
              (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
                hCvxDeriv_nonneg ha ⟨hτ.1, hτ.2.trans (not_le.mp hx1)⟩),
            hCvxDeriv_setIntegral_Ioo ha hint le_rfl hx0.le (not_le.mp hx1).le, hCvx_zero ha,
            sub_zero, extendDistortion01_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx0.not_ge,
            ite_eq_right_iff.mpr fun h1' ↦ absurd h1' hx1]
  have hprob_dens : IsProbabilityMeasure μ_dens := ⟨by
    have hsub : μ_dens Set.univ = μ_dens (Set.Iic 1) := by
      rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iic,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_Iic_self)]
    rw [hsub, hdens_Iic 1, extendDistortion01_apply]; simp⟩
  have hμ_eq : μ_g = μ_dens := Measure.eq_of_cdf μ_g μ_dens (by
    ext x; rw [hcdf_g.cdf_measure, cdf_eq_real, Measure.real, hdens_Iic x,
      ENNReal.toReal_ofReal (hcdf_g.nonneg x)])
  have _ := isProbabilityMeasure_volume_Ioo_zero_one
  have hψ₀_lp : MemLp ψ₀ 2 μ₀ :=
    (memLp_two_iff_integrable_sq hψ₀_spec.integrableOn.aestronglyMeasurable).mpr hψ₀_sq
  have hq_lp := hν_lp.comp_measurePreserving (Measure.measurePreserving_quantile ν)
  have hprod_int : Integrable (fun τ ↦ g' τ * ν.quantile τ) μ₀ :=
    (hψ₀_lp.integrable_mul hq_lp).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]; rw [hψ₀_Ioo hτ])
  have hq_g_int : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) μ_g := by
    rw [hμ_eq]; refine Integrable.integrableOn ?_
    rw [integrable_withDensity_iff_integrable_smul₀' hdens_meas hdens_top]
    refine hprod_int.congr ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    dsimp only [dens]; rw [ENNReal.toReal_ofReal (hCvxDeriv_nonneg ha hτ), smul_eq_mul]
  have htail_g := (integrableOn_distortion_iff_integrable_quantile hrc_g ν).mpr hq_g_int
  have hle_pos := setIntegral_mono_on hint_h.1 htail_g.1 measurableSet_Ioi fun τ _ ↦
    sub_le_sub_left (hCvx_nonneg_le_h ha ⟨cdf_nonneg ν τ, cdf_le_one ν τ⟩).2.1 1
  have hle_neg := setIntegral_mono_on htail_g.2 hint_h.2 measurableSet_Iic fun τ _ ↦
    (hCvx_nonneg_le_h ha ⟨cdf_nonneg ν τ, cdf_le_one ν τ⟩).2.1
  have h_st := (distortionRiskFamily_eq_stieltjes hrc_g (embedE0 (n := 1) ν)
    (fun x ↦ ⟪(unitBasisE0 (n := 1)), x⟫)).1
  rw [embedE0_map_inner, distortionRiskFamily_eq_of_integrableOn g _ _
    (by rw [embedE0_map_inner]; exact htail_g.1) (by rw [embedE0_map_inner]; exact htail_g.2),
    embedE0_map_inner] at h_st
  change _ = ∫ τ in Set.Ioo (0 : ℝ) 1, ν.quantile τ ∂μ_g at h_st
  have h_g_eq : (∫ τ in Set.Ioi (0 : ℝ), 1 - g (cdf ν τ)) - (∫ τ in Set.Iic (0 : ℝ), g (cdf ν τ)) =
      spectralRiskMeasure ψ₀ ν := by
    rw [h_st, hμ_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (hdens_meas.mono_measure Measure.restrict_le_self) (ae_restrict_of_ae hdens_top) _
      measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, Set.inter_self,
      spectralRiskMeasure_apply]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    dsimp only [dens]; rw [ENNReal.toReal_ofReal (hCvxDeriv_nonneg ha hτ), smul_eq_mul, hψ₀_Ioo hτ]
  linarith

private lemma discrete_quantile_and_distortion {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h)
    {K : ℕ} {U : Fin (K + 1) → ℝ} (hU_mono : StrictMono U)
    (hU0 : U 0 = 0) (hUK : U (Fin.last K) = 1) {c : Fin K → ℝ} (hc_mono : StrictMono c)
    (hm : ∑ i : Fin K, (U i.succ - U i.castSucc) * c i = 0)
    (hs : ∑ i : Fin K, (U i.succ - U i.castSucc) * c i ^ 2 = 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp (id : ℝ → ℝ) 2 ν ∧
      ∫ t, t ∂ν = 0 ∧ ∫ t, t ^ 2 ∂ν = 1 ∧
      distortionRiskFamily h (embedE0 (n := 1) ν) (fun x ↦ ⟪(unitBasisE0 (n := 1)), x⟫) =
        ∑ i : Fin K, (h (U i.succ) - h (U i.castSucc)) * c i := by
  let q : Fin K → ℝ := fun i ↦ U i.succ - U i.castSucc
  have hq_pos : ∀ i : Fin K, 0 < q i := fun i ↦ sub_pos.mpr (hU_mono Fin.castSucc_lt_succ)
  have hq_sum : ∑ i : Fin K, q i = 1 := by rw [sum_fin_succ_sub_castSucc, hUK, hU0, sub_zero]
  let ν : Measure ℝ := ∑ i : Fin K, ENNReal.ofReal (q i) • Measure.dirac (c i)
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hq_pos i).le), hq_sum, ENNReal.ofReal_one]⟩
  have hlp : MemLp (id : ℝ → ℝ) 2 ν := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hint_sum : ∀ f : ℝ → ℝ, (∀ i, Integrable f (Measure.dirac (c i))) →
      ∫ t, f t ∂ν = ∑ i : Fin K, q i * f (c i) := fun f hf ↦ by
    rw [integral_finsetSum_measure fun i _ ↦ (hf i).smul_measure ENNReal.ofReal_ne_top]
    simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (hq_pos _).le]
  have hm_ν : ∫ t, t ∂ν = 0 := (hint_sum id fun _ ↦ integrable_dirac (by simp)).trans hm
  have hs_ν : ∫ t, t ^ 2 ∂ν = 1 := (hint_sum _ fun _ ↦ integrable_dirac (by simp)).trans hs
  have hcdf_eq : ∀ x : ℝ, cdf ν x = ∑ i : Fin K, if c i ≤ x then q i else 0 := fun x ↦ by
    rw [cdf_eq_real, Measure.real]
    simp only [ν, sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    rw [ENNReal.toReal_sum fun i _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [ENNReal.toReal_ofReal (hq_pos i).le]
  have hcdf_at : ∀ i : Fin K, cdf ν (c i) = U i.succ := fun i ↦ by
    rw [hcdf_eq (c i)]
    have hcongr : ∀ j : Fin K, (if c j ≤ c i then q j else 0) =
        (if (j : ℕ) < i.1 + 1 then U j.succ - U j.castSucc else 0) := fun j ↦ by
      have hiff : c j ≤ c i ↔ (j : ℕ) < i.1 + 1 := by rw [hc_mono.le_iff_le, Fin.le_def]; omega
      by_cases hj : c j ≤ c i
      · simp [hj, hiff.mp hj, q]
      · simp [hj, show ¬ (j : ℕ) < i.1 + 1 from fun h ↦ hj (hiff.mpr h)]
    simp_rw [hcongr, sum_fin_lt_eq U (i.1 + 1) (Nat.succ_le_of_lt i.2)]
    change U i.succ - U 0 = U i.succ; rw [hU0, sub_zero]
  have hcdf_lt : ∀ (i : Fin K) {x : ℝ}, x < c i → cdf ν x ≤ U i.castSucc := fun i x hx ↦ by
    rw [hcdf_eq x]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [sum_fin_lt_eq U i.1 (Nat.le_of_lt i.2), hU0, sub_zero]; rfl)
    by_cases hcj : c j ≤ x
    · simp [hcj, hc_mono.lt_iff_lt.mp (hcj.trans_lt hx), q]
    · simp only [hcj, ↓reduceIte]; split_ifs; exacts [(hq_pos j).le, le_rfl]
  have hcdf := extendDistortion01_isCdf hh; set μ_h := hcdf.toStieltjesFunction.measure
  have _ := hcdf.isProbabilityMeasure_measure; have ha := hh.isAdmissibleDistortion
  have hae_Ioo := ae_mem_Ioo_extendDistortion_measure hh
  have hst := (distortionRiskFamily_eq_stieltjes hh (embedE0 (n := 1) ν)
    (fun x ↦ ⟪(unitBasisE0 (n := 1)), x⟫)).1
  rw [embedE0_map_inner] at hst
  change distortionRiskFamily h (embedE0 (n := 1) ν) (fun x ↦ ⟪unitBasisE0, x⟫) =
    ∫ τ in Set.Ioo (0 : ℝ) 1, ν.quantile τ ∂μ_h at hst
  let Jset : Fin K → Set ℝ := fun i ↦ Set.Ioc (U i.castSucc) (U i.succ)
  obtain ⟨hJ_pair, hJ_union⟩ := Ioc_partition_pairwise_and_iUnion hU_mono hU0 hUK
  have hq_ae_i : ∀ i : Fin K, ∀ᵐ τ ∂(μ_h.restrict (Jset i)), ν.quantile τ = c i := fun i ↦ by
    filter_upwards [ae_restrict_of_ae hae_Ioo, ae_restrict_mem measurableSet_Ioc] with τ hτ1 hτ2
    refine le_antisymm ((Measure.quantile_le_iff ν hτ1.1 hτ1.2).mpr
      (by rw [hcdf_at i]; exact hτ2.2)) ?_
    by_contra hlt; push Not at hlt
    linarith [(Measure.quantile_le_iff ν hτ1.1 hτ1.2).mp le_rfl, hcdf_lt i hlt, hτ2.1]
  have h_Ioo_Ioc : Set.Ioo (0 : ℝ) 1 =ᵐ[μ_h] Set.Ioc (0 : ℝ) 1 :=
    hae_Ioo.mono fun _ hτ ↦ ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun _ ↦ hτ⟩
  have h_eval_i : ∀ i : Fin K,
      ∫ τ in Jset i, ν.quantile τ ∂μ_h = (h (U i.succ) - h (U i.castSucc)) * c i := fun i ↦ by
    rw [integral_congr_ae (hq_ae_i i), setIntegral_const, smul_eq_mul, Measure.real,
      StieltjesFunction.measure_Ioc _ (U i.castSucc) (U i.succ), hcdf.coe_toStieltjesFunction]
    have h0i : U i.castSucc ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hU0 ▸ hU_mono.monotone (Fin.zero_le _), hUK ▸ hU_mono.monotone (Fin.le_last _)⟩
    have h1i : U i.succ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hU0 ▸ hU_mono.monotone (Fin.zero_le _), hUK ▸ hU_mono.monotone (Fin.le_last _)⟩
    rw [extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one h1i,
      extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one h0i,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (ha.monotoneOn h0i h1i
        (hU_mono Fin.castSucc_lt_succ).le))]
  refine ⟨ν, hprob, hlp, hm_ν, hs_ν, ?_⟩
  rw [hst, Measure.restrict_congr_set h_Ioo_Ioc, ← hJ_union,
    integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hJ_pair fun i ↦
      (integrableOn_const (measure_ne_top μ_h _)).congr_fun_ae ((hq_ae_i i).mono fun _ h ↦ h.symm)]
  exact Finset.sum_congr rfl fun i _ ↦ h_eval_i i

private lemma distortion_lower_eq_one {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp (id : ℝ → ℝ) 2 ν ∧
      ∫ t, t ∂ν = 0 ∧ ∫ t, t ^ 2 ∂ν = 1 ∧
      -ε < distortionRiskFamily h (embedE0 (n := 1) ν) (fun x ↦ ⟪(unitBasisE0 (n := 1)), x⟫) := by
  have ha := hh.isAdmissibleDistortion
  set c : ℝ := (ε / 2) ^ 2; set q : ℝ := min (1 / 4 : ℝ) (c / (1 + c))
  have hc_pos : 0 < c := sq_pos_of_pos (half_pos hε)
  have hq_pos : 0 < q := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have h1q_pos : 0 < 1 - q := by linarith [min_le_left (1 / 4 : ℝ) (c / (1 + c))]
  have hq_div_le : q / (1 - q) ≤ c := by
    rw [div_le_iff₀ h1q_pos]
    linarith [(le_div_iff₀ (by positivity : 0 < 1 + c)).mp (min_le_right (1 / 4 : ℝ) (c / (1 + c)))]
  set a : ℝ := -Real.sqrt (q / (1 - q)); set b : ℝ := Real.sqrt ((1 - q) / q)
  have ha_neg : a < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (div_pos hq_pos h1q_pos))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos h1q_pos hq_pos)
  let U : Fin 3 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 1 - q | 2 => 1
  let cpt : Fin 2 → ℝ := fun i ↦ match i with | 0 => a | 1 => b
  have hU_mono : StrictMono U := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> dsimp [U] <;> linarith
  have hc_mono : StrictMono cpt := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; exact ha_neg.trans hb_pos
  have h1 : (1 - q) * Real.sqrt (q / (1 - q)) = Real.sqrt ((1 - q) * q) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq h1q_pos.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [h1q_pos.ne']
  have h2 : q * Real.sqrt ((1 - q) / q) = Real.sqrt ((1 - q) * q) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq hq_pos.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hq_pos.ne']
  have hm : ∑ i : Fin 2, (U i.succ - U i.castSucc) * cpt i = 0 := by
    simp only [Fin.sum_univ_two]; change (1 - q - 0) * a + (1 - (1 - q)) * b = 0
    dsimp only [a, b]; linarith
  have hs : ∑ i : Fin 2, (U i.succ - U i.castSucc) * cpt i ^ 2 = 1 := by
    simp only [Fin.sum_univ_two]; change (1 - q - 0) * a ^ 2 + (1 - (1 - q)) * b ^ 2 = 1
    rw [show a ^ 2 = q / (1 - q) by dsimp only [a]; rw [neg_sq, Real.sq_sqrt (by positivity)],
      show b ^ 2 = (1 - q) / q by dsimp only [b]; rw [Real.sq_sqrt (by positivity)],
      sub_zero, sub_sub_cancel, mul_div_cancel₀ _ h1q_pos.ne', mul_div_cancel₀ _ hq_pos.ne']; ring
  obtain ⟨ν, hprob, hlp, hm_ν, hs_ν, hval⟩ :=
    discrete_quantile_and_distortion hh hU_mono rfl rfl hc_mono hm hs
  refine ⟨ν, hprob, hlp, hm_ν, hs_ν, ?_⟩
  rw [hval, Fin.sum_univ_two]; change -ε < (h (1 - q) - h 0) * a + (h 1 - h (1 - q)) * b
  rw [ha.apply_zero, ha.apply_one, sub_zero]
  have hh_mem := ha.mem_Icc (show 1 - q ∈ Set.Icc (0 : ℝ) 1 from ⟨h1q_pos.le, by linarith⟩)
  have h_prod1 : a ≤ h (1 - q) * a := by nlinarith [hh_mem.2, ha_neg]
  have h_prod2 : 0 ≤ (1 - h (1 - q)) * b := mul_nonneg (sub_nonneg.mpr hh_mem.2) hb_pos.le
  have hsqrt : Real.sqrt (q / (1 - q)) ≤ ε / 2 := Real.sqrt_le_iff.mpr ⟨(half_pos hε).le, hq_div_le⟩
  have ha_gt : -ε < a := by dsimp only [a]; linarith
  linarith

private def leftLimDist (h : ℝ → ℝ) (t : ℝ) : ℝ := Function.leftLim (extendDistortion01 h) t

private lemma leftLimDist_basic {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h) :
    Monotone (leftLimDist h) ∧ LowerSemicontinuous (leftLimDist h) ∧
      leftLimDist h 0 = 0 ∧ leftLimDist h 1 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, leftLimDist h t ≤ h t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t ≤ leftLimDist h t) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, Tendsto h (𝓝[<] t) (𝓝 (leftLimDist h t))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) (leftLimDist h) t =
          Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t) := by
  have ha := hh.isAdmissibleDistortion; have hF_mono := (extendDistortion01_isCdf hh).monotone
  have hmono : Monotone (leftLimDist h) := fun x y hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · rfl
    · obtain ⟨z, hxz, hzy⟩ := exists_between hlt
      exact (hF_mono.leftLim_le hxz.le).trans (hF_mono.le_leftLim hzy)
  have hlsc : LowerSemicontinuous (leftLimDist h) := fun t r hr ↦ by
    obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((hF_mono.tendsto_leftLim t).eventually (Ioi_mem_nhds hr)))
    have hru := hδ (by rw [Real.dist_eq, abs_of_neg (by linarith : t - δ / 2 - t < 0)]; linarith)
      (by linarith : t - δ / 2 < t)
    filter_upwards [Ioi_mem_nhds (by linarith : t - δ / 2 < t)] with s hs
    exact hru.trans_le (hF_mono.le_leftLim hs)
  have h0 : leftLimDist h 0 = 0 := leftLim_eq_of_tendsto (tendsto_const_nhds.congr'
    (by filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
        rw [extendDistortion01_apply, ite_eq_left_iff.mpr fun h0 ↦ absurd ht.2.le h0]))
  have h1 : leftLimDist h 1 = 1 := leftLim_eq_of_tendsto (ha.tendsto_nhdsLT_one.congr'
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact (extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one ⟨ht.1.le, ht.2.le⟩).symm))
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, leftLimDist h t ≤ h t := fun t ht ↦ by
    have := hF_mono.leftLim_le (le_rfl : t ≤ t)
    rwa [extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one ht] at this
  have htend : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Tendsto h (𝓝[<] t) (𝓝 (leftLimDist h t)) := fun t ht ↦
    (hF_mono.tendsto_leftLim t).congr' (by
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hcvx_le_hm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t ≤ leftLimDist h t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hCvx_zero ha, h0]
    · have htend_cvx := ((hCvx_continuousOn ha) t ht).tendsto.mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ht0)
          fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩)))
      refine le_of_tendsto htend_cvx ?_; filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
      exact (hCvx_nonneg_le_h ha ⟨hs.1.le, hs.2.le.trans ht.2⟩).2.1.trans
        ((extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one
          ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm ▸ hF_mono.le_leftLim hs.2)
  have h_env : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) (leftLimDist h) t =
        Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t := fun t ht ↦ by
    have hbdd_m : BddBelow (leftLimDist h '' Set.Icc (0 : ℝ) 1) :=
      ⟨0, by rintro _ ⟨s, hs, rfl⟩; rw [← h0]; exact hmono hs.1⟩
    have hle1 := Convex.convexEnvelopeOf_mono_fun hbdd_m hle
      (by rw [(convex_Icc (0 : ℝ) 1).convexHull_eq]; exact ht)
    have hmin : Convex.IsConvexMinorantOf (Set.Icc (0 : ℝ) 1) (leftLimDist h)
        (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) :=
      ⟨by rw [(convex_Icc (0 : ℝ) 1).convexHull_eq]; exact convexOn_hCvx ha, hcvx_le_hm⟩
    exact le_antisymm hle1 (Convex.le_convexEnvelopeOf_of_mem hmin
      (by rw [(convex_Icc (0 : ℝ) 1).convexHull_eq]; exact ht))
  exact ⟨hmono, hlsc, h0, h1, hle, hcvx_le_hm, htend, h_env⟩

private def contactSet (h : ℝ → ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) 1 | Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h t = leftLimDist h t}

private lemma contactSet_basic {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h) :
    (0 : ℝ) ∈ contactSet h ∧ (1 : ℝ) ∈ contactSet h ∧ IsClosed (contactSet h) := by
  have ha := hh.isAdmissibleDistortion
  obtain ⟨_, hlsc, h0, h1, _, hcvx_le_hm, _, _⟩ := leftLimDist_basic hh
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, by rw [hCvx_zero ha, h0]⟩,
    ⟨⟨zero_le_one, le_rfl⟩, by rw [(hCvx_tendsto_nhdsLT_one ha).2, h1]⟩, ?_⟩
  rw [← isSeqClosed_iff_isClosed]; intro seq p hseq hlim
  have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hlim (.of_forall fun k ↦ (hseq k).1)
  have h_lim_cvx := ((hCvx_continuousOn ha) p hp_Icc).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (.of_forall fun k ↦ (hseq k).1))
  have hm_le_cvx : leftLimDist h p ≤ Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h p := by
    by_contra hlt; obtain ⟨r, _, hr2⟩ := exists_between (not_le.mp hlt)
    have hle : r ≤ Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h p := ge_of_tendsto h_lim_cvx
      ((hlim.eventually (hlsc p r hr2)).mono fun k hk ↦ by
        dsimp only [Function.comp_apply]; rw [(hseq k).2]; exact hk.le)
    linarith
  exact ⟨hp_Icc, le_antisymm (hcvx_le_hm p hp_Icc) hm_le_cvx⟩

private lemma convexOn_eq_affine_of_mem_Ioo {g : ℝ → ℝ} {p₀ p₁ x w₀ w₁ : ℝ}
    (hg : ConvexOn ℝ (Set.Icc p₀ p₁) g) (hp₀x : p₀ < x) (hxp₁ : x < p₁)
    (hw_sum : w₀ + w₁ = 1) (hx_comb : w₀ * p₀ + w₁ * p₁ = x) (hgx : g x = w₀ * g p₀ + w₁ * g p₁)
    {y : ℝ} (hy : y ∈ Set.Icc p₀ p₁) :
    g y = g p₀ + ((g p₁ - g p₀) / (p₁ - p₀)) * (y - p₀) := by
  have hp₀₁ : p₀ ≤ p₁ := (hp₀x.trans hxp₁).le
  have hp01 : 0 < p₁ - p₀ := sub_pos.mpr (hp₀x.trans hxp₁)
  set m := (g p₁ - g p₀) / (p₁ - p₀)
  have hx_eq : g x = g p₀ + m * (x - p₀) := by
    have hxw : x - p₀ = w₁ * (p₁ - p₀) := by rw [← hx_comb, show w₀ = 1 - w₁ by linarith]; ring
    have hgxw : g x - g p₀ = w₁ * (g p₁ - g p₀) := by rw [hgx, show w₀ = 1 - w₁ by linarith]; ring
    rw [show g x = g p₀ + (g x - g p₀) by ring, hgxw, hxw]; dsimp only [m]; field_simp [hp01.ne']
  have hy_ub : g y ≤ g p₀ + m * (y - p₀) := by
    let t := (y - p₀) / (p₁ - p₀)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hp01.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hp01).mpr (by linarith [hy.2]))
    have hconv := hg.2 ⟨le_rfl, hp₀₁⟩ ⟨hp₀₁, le_rfl⟩ ht1 ht0 (by ring)
    rw [show (1 - t) • p₀ + t • p₁ = y by simp only [smul_eq_mul, t]; field_simp [hp01.ne']; ring,
      smul_eq_mul, smul_eq_mul] at hconv
    exact hconv.trans_eq (by dsimp only [t, m]; field_simp [hp01.ne']; ring)
  have hy_lb : g p₀ + m * (y - p₀) ≤ g y := by
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hyp₁ : 0 < p₁ - y := sub_pos.mpr (hyx.trans hxp₁)
      let α := (p₁ - x) / (p₁ - y); have hα_pos : 0 < α := div_pos (sub_pos.mpr hxp₁) hyp₁
      have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr ((div_le_one hyp₁).mpr (by linarith))
      have hconv := hg.2 hy ⟨hp₀₁, le_rfl⟩ hα_pos.le hα1 (by ring)
      rw [show α • y + (1 - α) • p₁ = x by simp only [smul_eq_mul, α]; field_simp [hyp₁.ne']; ring,
        smul_eq_mul, smul_eq_mul, hx_eq] at hconv
      have gp1_eq : g p₁ = g p₀ + m * (p₁ - p₀) := by dsimp only [m]; field_simp [hp01.ne']; ring
      have hid : α * (g p₀ + m * (y - p₀)) = g p₀ + m * (x - p₀) - (1 - α) * g p₁ := by
        rw [gp1_eq]; dsimp only [α]; field_simp [hyp₁.ne']; ring
      exact le_of_mul_le_mul_left (by linarith) hα_pos
    · exact hx_eq.ge
    · have hyp₀ : 0 < y - p₀ := sub_pos.mpr (hp₀x.trans hxy)
      let β := (y - x) / (y - p₀)
      have hβ0 : 0 ≤ β := div_nonneg (sub_pos.mpr hxy).le hyp₀.le
      have h1β : 0 < 1 - β := sub_pos.mpr ((div_lt_one hyp₀).mpr (by linarith))
      have hconv := hg.2 ⟨le_rfl, hp₀₁⟩ hy hβ0 h1β.le (by ring)
      rw [show β • p₀ + (1 - β) • y = x by simp only [smul_eq_mul, β]; field_simp [hyp₀.ne']; ring,
        smul_eq_mul, smul_eq_mul, hx_eq] at hconv
      have hid : (1 - β) * (g p₀ + m * (y - p₀)) = g p₀ + m * (x - p₀) - β * g p₀ := by
        dsimp only [β]; field_simp [hyp₀.ne']; ring
      exact le_of_mul_le_mul_left (by linarith) h1β
  exact le_antisymm hy_ub hy_lb

private lemma hCvxDeriv_eq_on_gap {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h)
    {a b : ℝ} (haE : a ∈ contactSet h) (hbE : b ∈ contactSet h) (hab : a < b)
    (hgap : Set.Ioo a b ∩ contactSet h = ∅) :
    ∀ τ ∈ Set.Ioo a b,
      derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ =
        (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h b -
          Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h a) / (b - a) := by
  have ha := hh.isAdmissibleDistortion
  obtain ⟨_, hlsc, _, _, _, hcvx_le_hm, _, h_env⟩ := leftLimDist_basic hh
  set g := Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h; set x₀ := (a + b) / 2
  have hx₀_ab : x₀ ∈ Set.Ioo a b := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
  have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨haE.1.1.trans hx₀_ab.1.le, hx₀_ab.2.le.trans hbE.1.2⟩
  have hx₀_notE : x₀ ∉ contactSet h := fun hm ↦ by
    have : x₀ ∈ Set.Ioo a b ∩ contactSet h := ⟨hx₀_ab, hm⟩; rwa [hgap] at this
  obtain ⟨w', p', hw0', hw1', hp_Icc', hcomb', hval'⟩ :=
    Convex.exists_caratheodory_convexEnvelopeOf (f := leftLimDist h)
      isCompact_Icc (hlsc.lowerSemicontinuousOn (Set.Icc (0 : ℝ) 1))
      (by rw [(convex_Icc (0 : ℝ) 1).convexHull_eq]; exact hx₀_Icc)
  let e : Fin 2 ≃ Fin (Module.finrank ℝ ℝ + 1) := finCongr (by simp)
  let w : Fin 2 → ℝ := w' ∘ e; let p : Fin 2 → ℝ := p' ∘ e
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ hw0' (e i)
  have hp_Icc : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hp_Icc' (e i)
  have hw_sum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two, w] using (e.sum_comp w').trans hw1'
  have hx_comb : w 0 * p 0 + w 1 * p 1 = x₀ := by
    simpa [Fin.sum_univ_two, smul_eq_mul, w, p] using (e.sum_comp fun i ↦ w' i • p' i).trans hcomb'
  have hm_val : w 0 * leftLimDist h (p 0) + w 1 * leftLimDist h (p 1) = g x₀ := by
    rw [← h_env x₀ hx₀_Icc]; simpa [Fin.sum_univ_two, w, p] using
      (e.sum_comp fun i ↦ w' i * leftLimDist h (p' i)).trans hval'
  have hchain_le : g x₀ ≤ w 0 * g (p 0) + w 1 * g (p 1) := by
    simpa [smul_eq_mul, hx_comb] using
      (convexOn_hCvx ha).2 (hp_Icc 0) (hp_Icc 1) (hw0 0) (hw0 1) hw_sum
  have hchain_up : w 0 * g (p 0) + w 1 * g (p 1) ≤
      w 0 * leftLimDist h (p 0) + w 1 * leftLimDist h (p 1) :=
    add_le_add (mul_le_mul_of_nonneg_left (hcvx_le_hm (p 0) (hp_Icc 0)) (hw0 0))
      (mul_le_mul_of_nonneg_left (hcvx_le_hm (p 1) (hp_Icc 1)) (hw0 1))
  have hg_eq_comb : g x₀ = w 0 * g (p 0) + w 1 * g (p 1) := by linarith
  have hw0_pos : 0 < w 0 := lt_of_le_of_ne (hw0 0) fun heq ↦ hx₀_notE ⟨hx₀_Icc, by
    rw [← heq, show w 1 = 1 by linarith, zero_mul, one_mul, zero_add] at hx_comb hg_eq_comb hm_val
    change g x₀ = leftLimDist h x₀; rw [← hx_comb, ← hg_eq_comb, hm_val]⟩
  have hw1_pos : 0 < w 1 := lt_of_le_of_ne (hw0 1) fun heq ↦ hx₀_notE ⟨hx₀_Icc, by
    rw [← heq, show w 0 = 1 by linarith, zero_mul, one_mul, add_zero] at hx_comb hg_eq_comb hm_val
    change g x₀ = leftLimDist h x₀; rw [← hx_comb, ← hg_eq_comb, hm_val]⟩
  have hp0E : p 0 ∈ contactSet h :=
    ⟨hp_Icc 0, by nlinarith [hcvx_le_hm (p 0) (hp_Icc 0), hcvx_le_hm (p 1) (hp_Icc 1)]⟩
  have hp1E : p 1 ∈ contactSet h :=
    ⟨hp_Icc 1, by nlinarith [hcvx_le_hm (p 0) (hp_Icc 0), hcvx_le_hm (p 1) (hp_Icc 1)]⟩
  have hp_ne : p 0 ≠ p 1 := fun heq ↦ hx₀_notE (by
    have : (w 0 + w 1) * p 0 = x₀ := by rw [← hx_comb, ← heq]; ring
    rw [hw_sum, one_mul] at this; exact this ▸ hp0E)
  have haff : ∀ q₀ q₁ v₀ v₁ : ℝ, q₀ ∈ contactSet h → q₁ ∈ contactSet h → q₀ < q₁ →
      0 < v₀ → 0 < v₁ → v₀ + v₁ = 1 → v₀ * q₀ + v₁ * q₁ = x₀ → g x₀ = v₀ * g q₀ + v₁ * g q₁ →
      ∀ τ ∈ Set.Ioo a b, derivWithin g (Set.Ioi τ) τ = (g b - g a) / (b - a) := by
    intro q₀ q₁ v₀ v₁ hq₀E hq₁E hq01 hv₀ hv₁ hv_sum hqx hgv τ hτ
    have hq₀x : q₀ < x₀ := by
      have : x₀ - q₀ = v₁ * (q₁ - q₀) := by rw [← hqx, show v₀ = 1 - v₁ by linarith]; ring
      linarith [mul_pos hv₁ (sub_pos.mpr hq01)]
    have hxq₁ : x₀ < q₁ := by
      have : q₁ - x₀ = v₀ * (q₁ - q₀) := by rw [← hqx, show v₁ = 1 - v₀ by linarith]; ring
      linarith [mul_pos hv₀ (sub_pos.mpr hq01)]
    have hq₀a : q₀ ≤ a := by
      by_contra hlt
      have hmem : q₀ ∈ Set.Ioo a b ∩ contactSet h := ⟨⟨not_le.mp hlt, hq₀x.trans hx₀_ab.2⟩, hq₀E⟩
      rwa [hgap] at hmem
    have hbq₁ : b ≤ q₁ := by
      by_contra hlt
      have hmem : q₁ ∈ Set.Ioo a b ∩ contactSet h := ⟨⟨hx₀_ab.1.trans hxq₁, not_le.mp hlt⟩, hq₁E⟩
      rwa [hgap] at hmem
    have hlin : ∀ y ∈ Set.Icc q₀ q₁, g y = g q₀ + ((g q₁ - g q₀) / (q₁ - q₀)) * (y - q₀) :=
      fun y hy ↦ convexOn_eq_affine_of_mem_Ioo ((convexOn_hCvx ha).subset
        (fun z hz ↦ ⟨hq₀E.1.1.trans hz.1, hz.2.trans hq₁E.1.2⟩) (convex_Icc q₀ q₁))
        hq₀x hxq₁ hv_sum hqx hgv hy
    set m := (g q₁ - g q₀) / (q₁ - q₀)
    have hm_eq : (g b - g a) / (b - a) = m := by
      rw [hlin a ⟨hq₀a, hab.le.trans hbq₁⟩, hlin b ⟨hq₀a.trans hab.le, hbq₁⟩]
      field_simp [(sub_pos.mpr hab).ne']; ring
    rw [hm_eq]
    have hderiv_at : HasDerivAt g m τ := by
      have hev : g =ᶠ[𝓝 τ] fun y ↦ g q₀ + m * (y - q₀) := by
        filter_upwards [Ioo_mem_nhds (lt_of_le_of_lt hq₀a hτ.1) (lt_of_lt_of_le hτ.2 hbq₁)]
          with y hy; exact hlin y ⟨hy.1.le, hy.2.le⟩
      exact (by simpa using ((hasDerivAt_id τ).sub_const q₀ |>.const_mul m).const_add (g q₀) :
        HasDerivAt (fun y ↦ g q₀ + m * (y - q₀)) m τ).congr_of_eventuallyEq hev
    exact hderiv_at.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi τ)
  rcases lt_or_gt_of_ne hp_ne with hp01 | hp10
  · exact haff (p 0) (p 1) (w 0) (w 1) hp0E hp1E hp01 hw0_pos hw1_pos hw_sum hx_comb hg_eq_comb
  · exact haff (p 1) (p 0) (w 1) (w 0) hp1E hp0E hp10 hw1_pos hw0_pos (by linarith) (by linarith)
      (by linarith)

private lemma exists_partition_approx_hCvxDeriv {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h)
    (hCvx_sq : IntegrableOn
      (fun τ ↦ (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2)
      (Set.Ioo (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 1 ≤ K) (u : Fin (K + 1) → ℝ),
      StrictMono u ∧ u 0 = 0 ∧ u (Fin.last K) = 1 ∧ (∀ j, u j ∈ contactSet h) ∧
      (∫ τ in Set.Ioo (0 : ℝ) 1,
        (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2) - ε <
        ∑ i : Fin K, (u i.succ - u i.castSucc) *
          ((Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h (u i.succ) -
            Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h (u i.castSucc)) /
            (u i.succ - u i.castSucc)) ^ 2 := by
  have ha := hh.isAdmissibleDistortion; obtain ⟨h0E, h1E, hE_closed⟩ := contactSet_basic hh
  set g := Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h
  set g' := fun τ ↦ derivWithin g (Set.Ioi τ) τ; have hint := hCvxDeriv_integrableOn ha hCvx_sq
  let tail : ℕ → Set ℝ := fun k ↦ Set.Ioo (1 - 1 / ((k : ℝ) + 3)) 1
  have htail_anti : Antitone tail := fun i j hij x hx ↦
    ⟨by have h1 : (1 : ℝ) / ((j : ℝ) + 3) ≤ 1 / ((i : ℝ) + 3) := one_div_le_one_div_of_le
          (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 3)
        dsimp only [tail] at hx ⊢; linarith [hx.1], hx.2⟩
  have htail_empty : ⋂ k, tail k = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
    rw [Set.mem_iInter] at hx; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (hx 0).2)
    linarith [(one_div_lt_one_div_of_lt (by positivity)
      (by linarith : (k : ℝ) + 1 < k + 3)).trans hk, (hx k).1]
  have htail_tend : Tendsto (fun k ↦ ∫ τ in tail k, g' τ ^ 2) atTop (𝓝 0) := by
    have h0 := tendsto_setIntegral_of_antitone (f := fun τ ↦ g' τ ^ 2)
      (fun _ ↦ measurableSet_Ioo) htail_anti
      ⟨0, hCvx_sq.mono_set (Set.Ioo_subset_Ioo (by norm_num) le_rfl)⟩
    rwa [htail_empty, setIntegral_empty] at h0
  obtain ⟨k₀, hk₀⟩ := (htail_tend.eventually (Iio_mem_nhds (half_pos hε))).exists
  set η : ℝ := 1 / ((k₀ : ℝ) + 3); have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 / 2 := by
    dsimp only [η]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k₀]
  let g'_ext : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else g' t
  have hg'_ext_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 - η / 2), 0 ≤ g'_ext t := fun t ht ↦ by
    dsimp only [g'_ext]; split_ifs with h0
    exacts [le_rfl, hCvxDeriv_nonneg ha ⟨lt_of_not_ge h0, by linarith [ht.2]⟩]
  have hg'_ext_mono : MonotoneOn g'_ext (Set.Icc (0 : ℝ) (1 - η / 2)) := fun x hx y hy hxy ↦ by
    dsimp only [g'_ext]; split_ifs with h0x h0y h0y
    · exact le_rfl
    · exact hCvxDeriv_nonneg ha ⟨lt_of_not_ge h0y, by linarith [hy.2]⟩
    · exact absurd (h0y.trans_lt (lt_of_not_ge h0x)) hxy.not_gt
    · exact hCvxDeriv_mono ha ⟨lt_of_not_ge h0x, by linarith [hx.2]⟩
        ⟨lt_of_not_ge h0y, by linarith [hy.2]⟩ hxy
  set M_bd : ℝ := g'_ext (1 - η / 2) ^ 2 + 1; have hM_pos : 0 < M_bd := by positivity
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_one_div_lt (lt_min (half_pos hη_pos) (div_pos (half_pos hε) hM_pos))
  set N : ℕ := max 2 (N₀ + 1); have hN_pos : (0 : ℝ) < N := by positivity
  have hN_inv_lt : 1 / (N : ℝ) < min (η / 2) ((ε / 2) / M_bd) :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_right 2 (N₀ + 1))).trans_lt
      hN₀
  have hN_η : 1 / (N : ℝ) < η / 2 := lt_of_lt_of_le hN_inv_lt (min_le_left _ _)
  have hN_ε : (1 / (N : ℝ)) * g'_ext (1 - η / 2) ^ 2 < ε / 2 :=
    (mul_le_mul_of_nonneg_left (by dsimp only [M_bd]; linarith) (by positivity)).trans_lt
      ((lt_div_iff₀ hM_pos).mp (lt_of_lt_of_le hN_inv_lt (min_le_right _ _)))
  let leftEnd : ℝ → ℝ := fun x ↦ sSup (contactSet h ∩ Set.Iic x)
  let rightEnd : ℝ → ℝ := fun x ↦ sInf (contactSet h ∩ Set.Ici x)
  have hleftEnd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      leftEnd x ∈ contactSet h ∧ leftEnd x ≤ x ∧ (x ∉ contactSet h → leftEnd x < x) :=
    fun x hx ↦
      have hm := (hE_closed.inter isClosed_Iic).csSup_mem ⟨0, h0E, hx.1⟩ ⟨x, fun _ hy ↦ hy.2⟩
      ⟨hm.1, hm.2, fun hnot ↦ lt_of_le_of_ne hm.2 fun heq ↦ hnot (heq ▸ hm.1)⟩
  have hrightEnd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      rightEnd x ∈ contactSet h ∧ x ≤ rightEnd x ∧ (x ∉ contactSet h → x < rightEnd x) :=
    fun x hx ↦
      have hm := (hE_closed.inter isClosed_Ici).csInf_mem ⟨1, h1E, hx.2⟩ ⟨x, fun _ hy ↦ hy.2⟩
      ⟨hm.1, hm.2, fun hnot ↦ lt_of_le_of_ne hm.2 fun heq ↦ hnot (heq.symm ▸ hm.1)⟩
  have hgap_LR : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∉ contactSet h →
      Set.Ioo (leftEnd x) (rightEnd x) ∩ contactSet h = ∅ := fun x _ _ ↦
    Set.eq_empty_of_forall_notMem fun y hy ↦ by
      rcases le_or_gt y x with hyx | hxy
      · exact absurd (le_csSup ⟨x, fun _ (hz : _ ∈ contactSet h ∩ Set.Iic x) ↦ hz.2⟩
          ⟨hy.2, hyx⟩) hy.1.1.not_ge
      · exact absurd (csInf_le ⟨x, fun _ (hz : _ ∈ contactSet h ∩ Set.Ici x) ↦ hz.2⟩
          ⟨hy.2, hxy.le⟩) hy.1.2.not_ge
  let grid : Fin (N + 1) → ℝ := fun k ↦ (k : ℝ) / N
  let SN : Finset ℝ :=
    Finset.univ.image (fun k ↦ leftEnd (grid k)) ∪ Finset.univ.image (fun k ↦ rightEnd (grid k))
  have h0_SN : (0 : ℝ) ∈ SN := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _,
    by have h0L := hleftEnd 0 ⟨le_rfl, zero_le_one⟩
       simpa [grid] using le_antisymm h0L.2.1 h0L.1.1.1⟩)
  have h1_SN : (1 : ℝ) ∈ SN := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨Fin.last N, Finset.mem_univ _, by
      have h1R := hrightEnd 1 ⟨zero_le_one, le_rfl⟩
      rw [show grid (Fin.last N) = 1 by simp [grid, hN_pos.ne']]
      exact le_antisymm h1R.1.1.2 h1R.2.1⟩)
  have hSN_E : ∀ x ∈ SN, x ∈ contactSet h := fun x hx ↦ by
    have hgrid_Icc : ∀ k : Fin (N + 1), grid k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨by dsimp only [grid]; positivity,
       (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)⟩
    rcases Finset.mem_union.mp hx with hL | hR <;> obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ‹_›
    exacts [(hleftEnd _ (hgrid_Icc k)).1, (hrightEnd _ (hgrid_Icc k)).1]
  have hSN_card : 2 ≤ SN.card :=
    (Finset.card_pair (zero_ne_one (α := ℝ))) ▸ Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  set K : ℕ := SN.card - 1; have hK : 1 ≤ K := by omega
  have hSK : SN.card = K + 1 := by omega
  let uEmb := SN.orderEmbOfFin hSK; let u : Fin (K + 1) → ℝ := uEmb
  have hu_mono : StrictMono u := uEmb.strictMono
  have hu_E : ∀ j, u j ∈ contactSet h := fun j ↦ hSN_E _ (SN.orderEmbOfFin_mem hSK j)
  have hu0 : u 0 = 0 := le_antisymm (by
    have h0m : (0 : ℝ) ∈ Set.range uEmb := (Finset.range_orderEmbOfFin SN hSK).symm ▸ h0_SN
    obtain ⟨j, hj⟩ := h0m; exact hj ▸ hu_mono.monotone (Fin.zero_le j)) (hu_E 0).1.1
  have huK : u (Fin.last K) = 1 := le_antisymm (hu_E (Fin.last K)).1.2 (by
    have h1m : (1 : ℝ) ∈ Set.range uEmb := (Finset.range_orderEmbOfFin SN hSK).symm ▸ h1_SN
    obtain ⟨j, hj⟩ := h1m; exact hj ▸ hu_mono.monotone (Fin.le_last j))
  have hu_adj : ∀ i : Fin K, ∀ z ∈ SN, ¬ (u i.castSucc < z ∧ z < u i.succ) := by
    intro i z hz ⟨h1, h2⟩
    have hmem : z ∈ Set.range uEmb := (Finset.range_orderEmbOfFin SN hSK).symm ▸ hz
    obtain ⟨j, rfl⟩ := hmem
    have hlt1 := hu_mono.lt_iff_lt.mp h1; have hlt2 := hu_mono.lt_iff_lt.mp h2
    rw [Fin.lt_def, Fin.val_castSucc] at hlt1; rw [Fin.lt_def, Fin.val_succ] at hlt2; omega
  have hdich : ∀ i : Fin K, u i.succ - u i.castSucc ≤ 1 / (N : ℝ) ∨
      Set.Ioo (u i.castSucc) (u i.succ) ∩ contactSet h = ∅ := by
    intro i; by_cases hle : u i.succ - u i.castSucc ≤ 1 / (N : ℝ)
    · exact Or.inl hle
    · right; have hgt : 1 / (N : ℝ) < u i.succ - u i.castSucc := not_le.mp hle
      have hui_lt1 := (hu_mono (Fin.castSucc_lt_last i)).trans_eq huK
      have hui_nn := (hu_E i.castSucc).1.1; set k : ℕ := Nat.floor (u i.castSucc * N)
      have hk_le := Nat.floor_le (by positivity : 0 ≤ u i.castSucc * N)
      have hk1_le : k + 1 ≤ N := by
        have hlt_nat : k < N := by
          exact_mod_cast hk_le.trans_lt (by nlinarith : u i.castSucc * N < N)
        omega
      let k1 : Fin (N + 1) := ⟨k + 1, by omega⟩
      have hgk1_gt : u i.castSucc < grid k1 := by
        simpa [grid, k1] using (lt_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (u i.castSucc * N))
      have hgk1_lt : grid k1 < u i.succ := by
        have := (div_le_iff₀ hN_pos).mpr hk_le
        rw [show grid k1 = (k : ℝ) / N + 1 / N by simp [grid, k1]; ring]; linarith
      have hgk1_Icc : grid k1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp only [grid]; positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk1_le)⟩
      have hnotE : grid k1 ∉ contactSet h := fun hmemE ↦ by
        have hL_eq : leftEnd (grid k1) = grid k1 := le_antisymm (hleftEnd _ hgk1_Icc).2.1
          (le_csSup ⟨grid k1, fun _ (hz : _ ∈ contactSet h ∩ Set.Iic (grid k1)) ↦ hz.2⟩
            ⟨hmemE, le_rfl⟩)
        exact hu_adj i (grid k1) (hL_eq ▸ Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k1, Finset.mem_univ _, rfl⟩)) ⟨hgk1_gt, hgk1_lt⟩
      have hL_eq : leftEnd (grid k1) = u i.castSucc := le_antisymm
        (by by_contra hlt; push Not at hlt
            exact hu_adj i _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨k1, Finset.mem_univ _, rfl⟩)) ⟨hlt, ((hleftEnd _ hgk1_Icc).2.2 hnotE).trans hgk1_lt⟩)
        (le_csSup ⟨grid k1, fun _ (hz : _ ∈ contactSet h ∩ Set.Iic (grid k1)) ↦ hz.2⟩
          ⟨hu_E i.castSucc, hgk1_gt.le⟩)
      have hR_eq : rightEnd (grid k1) = u i.succ := le_antisymm
        (csInf_le ⟨grid k1, fun _ (hz : _ ∈ contactSet h ∩ Set.Ici (grid k1)) ↦ hz.2⟩
          ⟨hu_E i.succ, hgk1_lt.le⟩)
        (by by_contra hlt; push Not at hlt
            exact hu_adj i _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨k1, Finset.mem_univ _, rfl⟩))
              ⟨hgk1_gt.trans ((hrightEnd _ hgk1_Icc).2.2 hnotE), hlt⟩)
      rw [← hL_eq, ← hR_eq]; exact hgap_LR (grid k1) hgk1_Icc hnotE
  let p : Fin K → ℝ := fun i ↦ u i.succ - u i.castSucc
  let m : Fin K → ℝ := fun i ↦ (g (u i.succ) - g (u i.castSucc)) / p i
  have hp_pos : ∀ i : Fin K, 0 < p i := fun i ↦
    sub_pos.mpr (hu_mono (Fin.castSucc_lt_succ (i := i)))
  let Iset : Fin K → Set ℝ := fun i ↦ Set.Ioo (u i.castSucc) (u i.succ)
  obtain ⟨hJ_pair, hJ_union⟩ := Ioc_partition_pairwise_and_iUnion hu_mono hu0 huK
  have hsub_Ioo : ∀ i : Fin K, Iset i ⊆ Set.Ioo (0 : ℝ) 1 := fun i _ hx ↦
    ⟨(hu_E i.castSucc).1.1.trans_lt hx.1, lt_of_lt_of_le hx.2 (hu_E i.succ).1.2⟩
  have hg'_i : ∀ i : Fin K, ∫ τ in Iset i, g' τ = p i * m i := fun i ↦ by
    dsimp only [g', m]
    rw [hCvxDeriv_setIntegral_Ioo ha hint (hu_E i.castSucc).1.1
      (hu_mono (Fin.castSucc_lt_succ (i := i))).le (hu_E i.succ).1.2,
      mul_div_cancel₀ _ (hp_pos i).ne']
  have hsplit_sq : ∫ τ in Set.Ioo (0 : ℝ) 1, g' τ ^ 2 = ∑ i : Fin K, ∫ τ in Iset i, g' τ ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← hJ_union,
      integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hJ_pair (fun i ↦
        (hCvx_sq.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set fun x hx ↦
          ⟨(hu_E i.castSucc).1.1.trans_lt hx.1, hx.2.trans (hu_E i.succ).1.2⟩)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_Ioc_eq_integral_Ioo
  have hEi_eq : ∀ i : Fin K,
      ∫ τ in Iset i, (g' τ - m i) ^ 2 = (∫ τ in Iset i, g' τ ^ 2) - p i * m i ^ 2 := fun i ↦ by
    have hint2 : IntegrableOn (fun τ ↦ g' τ ^ 2) (Iset i) := hCvx_sq.mono_set (hsub_Ioo i)
    have hsub_int : IntegrableOn (fun τ ↦ g' τ ^ 2 - 2 * m i * g' τ) (Iset i) :=
      hint2.sub ((hint.mono_set (hsub_Ioo i)).const_mul _)
    rw [show (fun τ : ℝ ↦ (g' τ - m i) ^ 2) = fun τ ↦ (g' τ ^ 2 - 2 * m i * g' τ) + m i ^ 2
        by ext τ; ring,
      integral_add hsub_int (integrableOn_const (measure_Ioo_lt_top (a := u i.castSucc)
        (b := u i.succ)).ne),
      integral_sub hint2 ((hint.mono_set (hsub_Ioo i)).const_mul _), integral_const_mul, hg'_i i,
      setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (hp_pos i).le,
      smul_eq_mul]; dsimp only [p]; ring
  let S2 : Finset (Fin K) :=
    Finset.univ.filter fun i ↦ ¬ (u i.succ ≤ 1 - η / 2) ∧ p i ≤ 1 / (N : ℝ)
  have hEi_bd : ∀ i : Fin K,
      ∫ τ in Iset i, (g' τ - m i) ^ 2 ≤
        (1 / (N : ℝ)) * g'_ext (1 - η / 2) *
          (g'_ext (min (u i.succ) (1 - η / 2)) - g'_ext (min (u i.castSucc) (1 - η / 2))) +
        (if i ∈ S2 then ∫ τ in Iset i, g' τ ^ 2 else 0) := fun i ↦ by
    have hmin_le :=
      min_le_min (hu_mono (Fin.castSucc_lt_succ (i := i))).le (le_rfl : 1 - η / 2 ≤ 1 - η / 2)
    have hmin0 : min (u i.castSucc) (1 - η / 2) ∈ Set.Icc (0 : ℝ) (1 - η / 2) :=
      ⟨le_min (hu_E i.castSucc).1.1 (by linarith), min_le_right _ _⟩
    have hmin1 : min (u i.succ) (1 - η / 2) ∈ Set.Icc (0 : ℝ) (1 - η / 2) :=
      ⟨le_min (hu_E i.succ).1.1 (by linarith), min_le_right _ _⟩
    have ht1_nn : 0 ≤ (1 / (N : ℝ)) * g'_ext (1 - η / 2) *
        (g'_ext (min (u i.succ) (1 - η / 2)) - g'_ext (min (u i.castSucc) (1 - η / 2))) :=
      mul_nonneg (mul_nonneg (by positivity) (hg'_ext_nn _ ⟨by linarith, le_rfl⟩))
        (sub_nonneg.mpr (hg'_ext_mono hmin0 hmin1 hmin_le))
    have ht2_nn : 0 ≤ if i ∈ S2 then ∫ τ in Iset i, g' τ ^ 2 else 0 := by
      split_ifs; exacts [setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _, le_rfl]
    rcases hdich i with hlen | hgap
    · by_cases hup : u i.succ ≤ 1 - η / 2
      · have hnotS2 : i ∉ S2 := by simp [S2, hup]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotS2, add_zero, min_eq_left hup,
          min_eq_left ((hu_mono (Fin.castSucc_lt_succ (i := i))).le.trans hup)]
        have hui0 : u i.castSucc ∈ Set.Icc (0 : ℝ) (1 - η / 2) :=
          ⟨(hu_E i.castSucc).1.1, (hu_mono (Fin.castSucc_lt_succ (i := i))).le.trans hup⟩
        have hui1 : u i.succ ∈ Set.Icc (0 : ℝ) (1 - η / 2) := ⟨(hu_E i.succ).1.1, hup⟩
        have hg_rng : ∀ τ ∈ Iset i, g'_ext (u i.castSucc) ≤ g' τ ∧ g' τ ≤ g'_ext (u i.succ) :=
          fun τ hτ ↦ by
            have hτ_eq : g' τ = g'_ext τ := by
              symm; dsimp only [g'_ext]; rw [ite_eq_right_iff]; intro h0
              linarith [(hu_E i.castSucc).1.1.trans_lt hτ.1]
            have hτ_mem : τ ∈ Set.Icc (0 : ℝ) (1 - η / 2) :=
              ⟨(hu_E i.castSucc).1.1.trans hτ.1.le, hτ.2.le.trans hup⟩
            rw [hτ_eq]; exact ⟨hg'_ext_mono hui0 hτ_mem hτ.1.le, hg'_ext_mono hτ_mem hui1 hτ.2.le⟩
        have hI_top : (volume : Measure ℝ) (Iset i) ≠ ⊤ := measure_Ioo_lt_top.ne
        have hm_rng : g'_ext (u i.castSucc) ≤ m i ∧ m i ≤ g'_ext (u i.succ) := by
          have hlo := setIntegral_mono_on (integrableOn_const hI_top) (hint.mono_set (hsub_Ioo i))
            measurableSet_Ioo fun τ hτ ↦ (hg_rng τ hτ).1
          have hhi := setIntegral_mono_on (hint.mono_set (hsub_Ioo i)) (integrableOn_const hI_top)
            measurableSet_Ioo fun τ hτ ↦ (hg_rng τ hτ).2
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (hp_pos i).le, smul_eq_mul, hg'_i i] at hlo hhi
          exact ⟨le_of_mul_le_mul_left hlo (hp_pos i), le_of_mul_le_mul_left hhi (hp_pos i)⟩
        have hpt : ∀ τ ∈ Iset i,
            (g' τ - m i) ^ 2 ≤ g'_ext (1 - η / 2) * (g'_ext (u i.succ) - g'_ext (u i.castSucc)) :=
          fun τ hτ ↦ by
            have hdiff : |g' τ - m i| ≤ g'_ext (u i.succ) - g'_ext (u i.castSucc) :=
              abs_sub_le_iff.mpr ⟨by linarith [(hg_rng τ hτ).2, hm_rng.1],
                by linarith [(hg_rng τ hτ).1, hm_rng.2]⟩
            have hsq : (g' τ - m i) ^ 2 ≤ (g'_ext (u i.succ) - g'_ext (u i.castSucc)) ^ 2 :=
              sq_abs (g' τ - m i) ▸ pow_le_pow_left₀ (abs_nonneg _) hdiff 2
            have hle_M : g'_ext (u i.succ) - g'_ext (u i.castSucc) ≤ g'_ext (1 - η / 2) := by
              linarith [hg'_ext_mono hui1 ⟨by linarith, le_rfl⟩ hup, hg'_ext_nn _ hui0]
            rw [sq (g'_ext (u i.succ) - g'_ext (u i.castSucc))] at hsq
            exact hsq.trans (mul_le_mul_of_nonneg_right hle_M (sub_nonneg.mpr
              (hg'_ext_mono hui0 hui1 (hu_mono (Fin.castSucc_lt_succ (i := i))).le)))
        have hint_sub : IntegrableOn (fun τ ↦ (g' τ - m i) ^ 2) (Iset i) := by
          rw [show (fun τ : ℝ ↦ (g' τ - m i) ^ 2) = fun τ ↦ (g' τ ^ 2 - 2 * m i * g' τ) + m i ^ 2
            by ext τ; ring]
          exact ((hCvx_sq.mono_set (hsub_Ioo i)).sub
            ((hint.mono_set (hsub_Ioo i)).const_mul _)).add (integrableOn_const hI_top)
        have hmono_int := setIntegral_mono_on hint_sub (integrableOn_const hI_top) measurableSet_Ioo
          hpt
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (hp_pos i).le, smul_eq_mul] at hmono_int
        have hmul := mul_le_mul_of_nonneg_right hlen (mul_nonneg
          (hg'_ext_nn _ ⟨by linarith, le_rfl⟩)
          (sub_nonneg.mpr (hg'_ext_mono hui0 hui1 (hu_mono (Fin.castSucc_lt_succ (i := i))).le)))
        exact hmono_int.trans (by nlinarith [hlen])
      · have hinS2 : i ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup, hlen⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hinS2 h, hEi_eq i]
        linarith [ht1_nn, mul_nonneg (hp_pos i).le (sq_nonneg (m i))]
    · have hgap_val : ∀ τ ∈ Iset i, (g' τ - m i) ^ 2 = 0 := fun τ hτ ↦ by
        have := hCvxDeriv_eq_on_gap hh (hu_E i.castSucc) (hu_E i.succ)
          (hu_mono (Fin.castSucc_lt_succ (i := i))) hgap τ hτ
        change g' τ = m i at this; rw [this, sub_self, zero_pow two_ne_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hgap_val, integral_zero]; linarith
  have hsum_err : ∑ i : Fin K, ∫ τ in Iset i, (g' τ - m i) ^ 2 < ε := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hEi_bd i
    rw [Finset.sum_add_distrib] at h1
    have htele : ∑ i : Fin K, (g'_ext (min (u i.succ) (1 - η / 2)) -
        g'_ext (min (u i.castSucc) (1 - η / 2))) = g'_ext (1 - η / 2) := by
      rw [sum_fin_succ_sub_castSucc (fun j ↦ g'_ext (min (u j) (1 - η / 2))), huK, hu0,
        min_eq_right (by linarith : 1 - η / 2 ≤ 1), min_eq_left (by linarith : 0 ≤ 1 - η / 2)]
      simp [g'_ext]
    have hterm1 : ∑ i : Fin K, (1 / (N : ℝ)) * g'_ext (1 - η / 2) *
        (g'_ext (min (u i.succ) (1 - η / 2)) -
          g'_ext (min (u i.castSucc) (1 - η / 2))) < ε / 2 := by
      rw [← Finset.mul_sum, htele, mul_assoc, ← sq]; exact hN_ε
    have hS2_sub : ∀ i ∈ S2, Iset i ⊆ tail k₀ := fun i hi τ hτ ↦ by
      obtain ⟨_, hnot, hlen⟩ := Finset.mem_filter.mp hi
      have hgt : 1 - η / 2 < u i.succ := lt_of_not_ge hnot
      have h1_lt : 1 - η < u i.castSucc := by
        linarith [hN_η, show u i.succ - u i.castSucc ≤ 1 / (N : ℝ) from hlen]
      exact ⟨h1_lt.trans hτ.1, hτ.2.trans_le (hu_E i.succ).1.2⟩
    have hS2_pair : Set.Pairwise (S2 : Set (Fin K)) (Function.onFun Disjoint Iset) :=
      fun i _ j _ hij ↦ (hJ_pair hij).mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self
    have hterm2 : ∑ i : Fin K, (if i ∈ S2 then ∫ τ in Iset i, g' τ ^ 2 else 0) < ε / 2 := by
      rw [← Finset.sum_filter (p := fun i ↦ i ∈ S2),
        show Finset.univ.filter (fun i ↦ i ∈ S2) = S2 by ext i; simp,
        ← integral_biUnion_finset S2 (fun _ _ ↦ measurableSet_Ioo) hS2_pair (fun i hi ↦
          hCvx_sq.mono_set ((hS2_sub i hi).trans (Set.Ioo_subset_Ioo (by linarith) le_rfl)))]
      exact (setIntegral_mono_set (hCvx_sq.mono_set (Set.Ioo_subset_Ioo (by linarith) le_rfl))
        (.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall (Set.iUnion₂_subset hS2_sub))).trans_lt hk₀
    linarith
  refine ⟨K, hK, u, hu_mono, hu0, huK, hu_E, ?_⟩
  have hdiff : (∫ τ in Set.Ioo (0 : ℝ) 1, g' τ ^ 2) - ∑ i : Fin K, p i * m i ^ 2 =
      ∑ i : Fin K, ∫ τ in Iset i, (g' τ - m i) ^ 2 := by
    rw [hsplit_sq, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (hEi_eq i).symm
  dsimp only [p, m] at hdiff; linarith

private lemma distortion_lower_gt_one {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h)
    (hCvx_sq : IntegrableOn
      (fun τ ↦ (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2)
      (Set.Ioo (0 : ℝ) 1))
    (hI_gt : 1 < ∫ τ in Set.Ioo (0 : ℝ) 1,
      (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp (id : ℝ → ℝ) 2 ν ∧
      ∫ t, t ∂ν = 0 ∧ ∫ t, t ^ 2 ∂ν = 1 ∧
      Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1,
        (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2) - 1) - ε <
        distortionRiskFamily h (embedE0 (n := 1) ν) (fun x ↦ ⟪(unitBasisE0 (n := 1)), x⟫) := by
  have ha := hh.isAdmissibleDistortion
  set g := Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h
  set g' := fun τ ↦ derivWithin g (Set.Ioi τ) τ; set I := ∫ τ in Set.Ioo (0 : ℝ) 1, g' τ ^ 2
  set target : ℝ := max 0 (Real.sqrt (I - 1) - ε / 2)
  have htarget_sq : target ^ 2 < I - 1 := by
    have h := pow_lt_pow_left₀ (max_lt (Real.sqrt_pos.mpr (sub_pos.mpr hI_gt)) (by linarith) :
      target < Real.sqrt (I - 1)) (le_max_left _ _) two_ne_zero
    rwa [Real.sq_sqrt (sub_nonneg.mpr hI_gt.le)] at h
  obtain ⟨K, hK, u, hu_mono, hu0, huK, hu_E, happrox⟩ :=
    exists_partition_approx_hCvxDeriv hh hCvx_sq (by linarith : 0 < (I - 1 - target ^ 2) / 2)
  let p : Fin K → ℝ := fun i ↦ u i.succ - u i.castSucc
  let m : Fin K → ℝ := fun i ↦ (g (u i.succ) - g (u i.castSucc)) / p i
  have hp_pos : ∀ i : Fin K, 0 < p i := fun i ↦ sub_pos.mpr (hu_mono (Fin.castSucc_lt_succ))
  have hp_sum : ∑ i : Fin K, p i = 1 := by rw [sum_fin_succ_sub_castSucc, huK, hu0, sub_zero]
  have hpm_sum : ∑ i : Fin K, p i * m i = 1 := by
    simp_rw [show ∀ i : Fin K, p i * m i = g (u i.succ) - g (u i.castSucc) from
      fun i ↦ mul_div_cancel₀ _ (hp_pos i).ne', sum_fin_succ_sub_castSucc (fun j ↦ g (u j)),
      huK, hu0]; dsimp only [g]; rw [(hCvx_tendsto_nhdsLT_one ha).2, hCvx_zero ha, sub_zero]
  have hm_mono : Monotone m := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · have hij_le : i.succ ≤ j.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
      have hu_ij := hu_mono.monotone hij_le; have hint := hCvxDeriv_integrableOn ha hCvx_sq
      have hc_mem : u i.succ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨(hu_E i.castSucc).1.1.trans_lt (hu_mono Fin.castSucc_lt_succ),
          hu_ij.trans_lt ((hu_mono Fin.castSucc_lt_succ).trans_le (hu_E j.succ).1.2)⟩
      have hsub : ∀ k : Fin K, Set.Ioo (u k.castSucc) (u k.succ) ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun k x hx ↦ ⟨(hu_E k.castSucc).1.1.trans_lt hx.1, lt_of_lt_of_le hx.2 (hu_E k.succ).1.2⟩
      have hm_int : ∀ k : Fin K, p k * m k = ∫ τ in Set.Ioo (u k.castSucc) (u k.succ), g' τ :=
        fun k ↦ by
          dsimp only [g', m]
          rw [hCvxDeriv_setIntegral_Ioo ha hint (hu_E k.castSucc).1.1
            (hu_mono Fin.castSucc_lt_succ).le (hu_E k.succ).1.2, mul_div_cancel₀ _ (hp_pos k).ne']
      have hle_i := setIntegral_mono_on (hint.mono_set (hsub i))
        (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
        fun τ hτ ↦ hCvxDeriv_mono ha (hsub i hτ) hc_mem hτ.2.le
      have hge_j := setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
        (hint.mono_set (hsub j)) measurableSet_Ioo
        fun τ hτ ↦ hCvxDeriv_mono ha hc_mem (hsub j hτ) (hu_ij.trans hτ.1.le)
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (hp_pos i).le,
        smul_eq_mul, ← hm_int i] at hle_i
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (hp_pos j).le,
        smul_eq_mul, ← hm_int j] at hge_j
      exact (le_of_mul_le_mul_left hle_i (hp_pos i)).trans (le_of_mul_le_mul_left hge_j (hp_pos j))
  set S₀ : ℝ := ∑ i : Fin K, p i * (m i - 1) ^ 2
  have hS₀_eq : S₀ = (∑ i : Fin K, p i * m i ^ 2) - 1 := by
    simp_rw [S₀, show ∀ i : Fin K, p i * (m i - 1) ^ 2 = p i * m i ^ 2 - 2 * (p i * m i) + p i
      from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hpm_sum, hp_sum]; ring
  have hS₀_gt : target ^ 2 < S₀ := by change I - _ < ∑ i : Fin K, p i * m i ^ 2 at happrox; linarith
  have hS₀_pos : 0 < S₀ := lt_of_le_of_lt (sq_nonneg _) hS₀_gt
  have hL_lt_sqrt : Real.sqrt (I - 1) - ε < Real.sqrt S₀ :=
    (by linarith [le_max_right (0 : ℝ) (Real.sqrt (I - 1) - ε / 2)] :
      Real.sqrt (I - 1) - ε < target).trans (Real.lt_sqrt_of_sq_lt hS₀_gt)
  let m_δ : ℝ → Fin K → ℝ := fun δ i ↦ m i + δ * (i : ℝ)
  have hmδ_strict : ∀ {δ : ℝ}, 0 < δ → StrictMono (m_δ δ) := fun hδ i j hij ↦ by
    dsimp only [m_δ]; linarith [hm_mono hij.le,
      mul_lt_mul_of_pos_left (show (i : ℝ) < (j : ℝ) by exact_mod_cast hij) hδ]
  let μ0 : ℝ → ℝ := fun δ ↦ ∑ i : Fin K, p i * m_δ δ i
  let v20 : ℝ → ℝ := fun δ ↦ ∑ i : Fin K, p i * (m_δ δ i - μ0 δ) ^ 2
  let f : ℝ → ℝ := fun δ ↦ (∑ i : Fin K, p i * m i * (m_δ δ i - μ0 δ)) / Real.sqrt (v20 δ)
  have hμ0_zero : μ0 0 = 1 := by simp [μ0, m_δ, hpm_sum]
  have hv20_zero : v20 0 = S₀ := by simp [v20, m_δ, hμ0_zero, S₀]
  have hf_zero : f 0 = Real.sqrt S₀ := by
    dsimp only [f]; simp only [m_δ, zero_mul, add_zero, hμ0_zero, hv20_zero]
    have hnum : ∑ i : Fin K, p i * m i * (m i - 1) = S₀ := by
      simp_rw [show ∀ i : Fin K, p i * m i * (m i - 1) = p i * (m i - 1) ^ 2 + (p i * m i - p i)
        from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpm_sum, hp_sum, S₀]
      ring
    rw [hnum]; exact (div_eq_iff (Real.sqrt_pos.mpr hS₀_pos).ne').mpr
      (Real.mul_self_sqrt hS₀_pos.le).symm
  have hv20_cont : Continuous v20 := by fun_prop
  have hf_cont : ContinuousAt f 0 := ContinuousAt.div (by fun_prop) hv20_cont.sqrt.continuousAt
    (by rw [hv20_zero]; exact (Real.sqrt_pos.mpr hS₀_pos).ne')
  obtain ⟨r_δ, hr_δ_pos, hr_δ⟩ := Metric.eventually_nhds_iff.mp
    ((hv20_cont.continuousAt.tendsto.eventually (Ioi_mem_nhds (hv20_zero ▸ hS₀_pos))).and
      (hf_cont.tendsto.eventually (Ioi_mem_nhds (hf_zero ▸ hL_lt_sqrt))))
  set δ : ℝ := r_δ / 2; have hδ_pos : 0 < δ := half_pos hr_δ_pos
  obtain ⟨hv20_δ_pos, hf_δ_gt⟩ :=
    hr_δ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hr_δ_pos)
  let U : ℝ → Fin (K + 1) → ℝ := fun r j ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = K then u j else u j - r
  have hU0 : ∀ r, U r 0 = 0 := fun r ↦ by simp [U, hu0]
  have hUK : ∀ r, U r (Fin.last K) = 1 := fun r ↦ by simp [U, huK]
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp_pos i
  have hU_strict : ∀ {r : ℝ}, 0 < r → r < r_min → StrictMono (U r) := fun hr_pos hr_lt ↦
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      have hi_le : r_min ≤ p i := Finset.inf'_le p (Finset.mem_univ i)
      dsimp only [U]; simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Fin.val_castSucc, false_or, show (i : ℕ) ≠ K by omega, or_false]
      split_ifs <;> dsimp only [p] at hi_le <;> linarith
  let q : ℝ → Fin K → ℝ := fun r i ↦ U r i.succ - U r i.castSucc
  have hid0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hU_tend : ∀ j : Fin (K + 1), Tendsto (fun r ↦ U r j) (𝓝[>] (0 : ℝ)) (𝓝 (u j)) := fun j ↦ by
    by_cases hbd : (j : ℕ) = 0 ∨ (j : ℕ) = K
    · simp only [U, hbd, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [U, hbd, ↓reduceIte]; simpa using (tendsto_const_nhds (x := u j)).sub hid0
  have hq_tend : ∀ i : Fin K, Tendsto (fun r ↦ q r i) (𝓝[>] (0 : ℝ)) (𝓝 (p i)) := fun i ↦
    (hU_tend i.succ).sub (hU_tend i.castSucc)
  have hhU_tend : ∀ j : Fin (K + 1),
      Tendsto (fun r ↦ h (U r j)) (𝓝[>] (0 : ℝ)) (𝓝 (g (u j))) := fun j ↦ by
    by_cases hbd : (j : ℕ) = 0 ∨ (j : ℕ) = K
    · rw [show (fun r ↦ h (U r j)) = fun _ ↦ g (u j) by
        ext r; dsimp only [U, g]; rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd hbd h_abs]
        rcases hbd with h0 | hK'
        · rw [show j = 0 from Fin.ext h0, hu0, ha.apply_zero, hCvx_zero ha]
        · rw [show j = Fin.last K from Fin.ext hK', huK, ha.apply_one,
            (hCvx_tendsto_nhdsLT_one ha).2]]
      exact tendsto_const_nhds
    · have hj_gt : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hbd (Or.inl h0)
      rw [show (fun r ↦ h (U r j)) = fun r ↦ h (u j - r) by
        ext r; dsimp only [U]; rw [ite_eq_right_iff.mpr fun h_abs ↦ absurd h_abs hbd]]
      have h_left : Tendsto h (𝓝[<] (u j)) (𝓝 (g (u j))) := by
        have hlim := (leftLimDist_basic hh).2.2.2.2.2.2.1 (u j)
          ⟨hu0 ▸ hu_mono (show (0 : Fin (K + 1)) < j from hj_gt), (hu_E j).1.2⟩
        rwa [← (hu_E j).2] at hlim
      exact h_left.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := u j)).sub hid0)
        (eventually_nhdsWithin_iff.mpr (.of_forall fun r hr ↦ sub_lt_self (u j) hr)))
  let μ : ℝ → ℝ := fun r ↦ ∑ i : Fin K, q r i * m_δ δ i
  let v2 : ℝ → ℝ := fun r ↦ ∑ i : Fin K, q r i * (m_δ δ i - μ r) ^ 2
  let c : ℝ → Fin K → ℝ := fun r i ↦ (m_δ δ i - μ r) / Real.sqrt (v2 r)
  have hμ_tend : Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 (μ0 δ)) :=
    tendsto_finsetSum _ fun i _ ↦ (hq_tend i).mul tendsto_const_nhds
  have hv2_tend : Tendsto v2 (𝓝[>] (0 : ℝ)) (𝓝 (v20 δ)) :=
    tendsto_finsetSum _ fun i _ ↦ (hq_tend i).mul ((tendsto_const_nhds.sub hμ_tend).pow 2)
  have hrisk_tend : Tendsto (fun r ↦ ∑ i : Fin K, (h (U r i.succ) - h (U r i.castSucc)) * c r i)
      (𝓝[>] (0 : ℝ)) (𝓝 (f δ)) := by
    have hf_sum : ∑ i : Fin K, (g (u i.succ) - g (u i.castSucc)) *
        ((m_δ δ i - μ0 δ) / Real.sqrt (v20 δ)) = f δ := by
      simp_rw [show ∀ i : Fin K, g (u i.succ) - g (u i.castSucc) = p i * m i from fun i ↦ by
        dsimp only [m]; exact (mul_div_cancel₀ _ (hp_pos i).ne').symm, mul_div_assoc',
        ← Finset.sum_div]; rfl
    rw [← hf_sum]; exact tendsto_finsetSum _ fun i _ ↦ ((hhU_tend i.succ).sub
      (hhU_tend i.castSucc)).mul ((tendsto_const_nhds.sub hμ_tend).div hv2_tend.sqrt
        (Real.sqrt_pos.mpr hv20_δ_pos).ne')
  obtain ⟨r, hr_pos, hr_lt, hv2_pos, hrisk_gt⟩ :=
    ((eventually_nhdsWithin_iff.mpr (.of_forall fun _ h ↦ h)).and
      (((eventually_lt_nhds hr_min_pos).filter_mono nhdsWithin_le_nhds).and
        ((hv2_tend.eventually (Ioi_mem_nhds hv20_δ_pos)).and
          (hrisk_tend.eventually (Ioi_mem_nhds hf_δ_gt))))).exists
  have hc_strict : StrictMono (c r) := fun i j hij ↦
    div_lt_div_of_pos_right (sub_lt_sub_right (hmδ_strict hδ_pos hij) _) (Real.sqrt_pos.mpr hv2_pos)
  have hq_sum : ∑ i : Fin K, (U r i.succ - U r i.castSucc) = 1 := by
    rw [sum_fin_succ_sub_castSucc, hUK r, hU0 r, sub_zero]
  have hcm : ∑ i : Fin K, (U r i.succ - U r i.castSucc) * c r i = 0 := by
    change ∑ i : Fin K, q r i * ((m_δ δ i - μ r) / Real.sqrt (v2 r)) = 0
    simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (μ r - (∑ i : Fin K, q r i) * μ r) / Real.sqrt (v2 r) = 0
    change ∑ i : Fin K, q r i = 1 at hq_sum; rw [hq_sum, one_mul, sub_self, zero_div]
  have hcs : ∑ i : Fin K, (U r i.succ - U r i.castSucc) * c r i ^ 2 = 1 := by
    change ∑ i : Fin K, q r i * ((m_δ δ i - μ r) / Real.sqrt (v2 r)) ^ 2 = 1
    simp_rw [div_pow, mul_div_assoc', ← Finset.sum_div, Real.sq_sqrt hv2_pos.le]
    exact div_self hv2_pos.ne'
  obtain ⟨ν, hprob, hlp, hm_ν, hs_ν, hval⟩ :=
    discrete_quantile_and_distortion hh (hU_strict hr_pos hr_lt) (hU0 r) (hUK r) hc_strict hcm hcs
  exact ⟨ν, hprob, hlp, hm_ν, hs_ν, hval ▸ hrisk_gt⟩

/-- **Proposition 12 (`proposition:distortion`) — Intrinsic formula**:
for any right-continuous admissible distortion `h` whose convex envelope's right derivative is
square-integrable on `(0, 1)`, `intrinsicStandardRiskCoeff (M2 n) (distortionRiskFamily h) =
√(∫_{Ioo 0 1} (h_cvx'(τ))² dτ - 1)` where `h_cvx` is the convex envelope of `h` on `[0, 1]`. -/
theorem intrinsicStandardRiskCoeff_distortion_M2 [NeZero n] {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h)
    (hCvx_sq : IntegrableOn
      (fun τ ↦ (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2)
      (Set.Ioo (0 : ℝ) 1)) :
    intrinsicStandardRiskCoeff (M2 n) (distortionRiskFamily h) =
      Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1,
        (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2) - 1) := by
  have ha := hh.isAdmissibleDistortion
  set g := Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h
  set g' := fun τ ↦ derivWithin g (Set.Ioi τ) τ; set I := ∫ τ in Set.Ioo (0 : ℝ) 1, g' τ ^ 2
  have hint : IntegrableOn g' (Set.Ioo (0 : ℝ) 1) := hCvxDeriv_integrableOn ha hCvx_sq
  have hI1 : ∫ τ in Set.Ioo (0 : ℝ) 1, g' τ = 1 := by
    rw [hCvxDeriv_setIntegral_Ioo ha hint le_rfl zero_le_one le_rfl,
      (hCvx_tendsto_nhdsLT_one ha).2, hCvx_zero ha, sub_zero]
  have hI_ge1 : 1 ≤ I := by
    have hnn : 0 ≤ ∫ τ in Set.Ioo (0 : ℝ) 1, (g' τ - 1) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun τ _ ↦ sq_nonneg _
    linarith [integral_sub_one_sq_Ioo hint hI1 hCvx_sq]
  have hlhs_ne : (intrinsicStandardRiskSet (M2 n) (distortionRiskFamily h)).Nonempty := by
    obtain ⟨_, hlp, hm, hs⟩ := radamacherDist_basic
    exact ⟨_, mem_intrinsic_embedE0 (M2 n) (distortionRiskFamily h)
      (embedE0_mem_M2 (n := n) hlp) hm hs⟩
  have hlhs_ub : ∀ val ∈ intrinsicStandardRiskSet (M2 n) (distortionRiskFamily h),
      val ≤ Real.sqrt (I - 1) := by
    rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩
    obtain ⟨_, hlp', hm', hs'⟩ := mem_M2_proj_moments hQ v hm hs
    rw [distortionRiskFamily_eq_of_map h (embedE0_map_inner (n := 1) (Q.map fun x ↦ ⟪v, x⟫)).symm]
    exact distortion_upper_1D hh hCvx_sq hlp' hm' hs'
  have hlhs_bdd : BddAbove (intrinsicStandardRiskSet (M2 n) (distortionRiskFamily h)) :=
    ⟨Real.sqrt (I - 1), hlhs_ub⟩
  refine le_antisymm (csSup_le hlhs_ne hlhs_ub) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hlow : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp (id : ℝ → ℝ) 2 ν ∧
      ∫ t, t ∂ν = 0 ∧ ∫ t, t ^ 2 ∂ν = 1 ∧
      Real.sqrt (I - 1) - ε <
        distortionRiskFamily h (embedE0 (n := 1) ν) (fun x ↦ ⟪(unitBasisE0 (n := 1)), x⟫) := by
    rcases eq_or_lt_of_le hI_ge1 with hI_eq | hI_gt
    · rw [← hI_eq, sub_self, Real.sqrt_zero, zero_sub]; exact distortion_lower_eq_one hh hε
    · exact distortion_lower_gt_one hh hCvx_sq hI_gt hε
  obtain ⟨ν, _, hlp, hm, hs, hval_gt⟩ := hlow
  have hmem := mem_intrinsic_embedE0 (M2 n) (distortionRiskFamily h)
    (embedE0_mem_M2 (n := n) hlp) hm hs
  rw [distortionRiskFamily_eq_of_map h
    ((embedE0_map_inner (n := 1) ν).trans (embedE0_map_inner (n := n) ν).symm)] at hval_gt
  have hle_sup := le_csSup hlhs_bdd hmem
  rw [← intrinsicStandardRiskCoeff_def] at hle_sup; linarith

/-- **Proposition 12 (`proposition:distortion`) — Parameter-dependent form**:
for any right-continuous admissible distortion `h` whose convex envelope's right derivative is
square-integrable on `(0, 1)`, `μ : ℝⁿ`, `S₀ ≽ 0`, and `w` with `⟪w, S₀ w⟫ > 0`,
`standardRiskCoeff (M2 n) (distortionRiskFamily h) μ S₀ w = √(∫_{Ioo 0 1} (h_cvx'(τ))² dτ - 1)`.
-/
theorem standardRiskCoeff_distortion_M2 {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h)
    (hCvx_sq : IntegrableOn
      (fun τ ↦ (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2)
      (Set.Ioo (0 : ℝ) 1))
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff (M2 n) (distortionRiskFamily h) μ S₀ w =
      Real.sqrt ((∫ τ in Set.Ioo (0 : ℝ) 1,
        (derivWithin (Convex.convexEnvelopeOf (Set.Icc (0 : ℝ) 1) h) (Set.Ioi τ) τ) ^ 2) - 1) := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨_, hlp, hm, hs⟩ := radamacherDist_basic
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_M2 n)
      ⟨embedE0 radamacherDist, embedE0_mem_M2 (n := n) hlp, embedE0_covMatrix_ne_zero hlp hm hs⟩
      (isLawInvariantFamily_distortionRiskFamily h (M2 n)) μ hS₀ hw,
    intrinsicStandardRiskCoeff_distortion_M2 hh hCvx_sq]

end PropositionDistortion

end Papers.arxiv_2112_09959

end
