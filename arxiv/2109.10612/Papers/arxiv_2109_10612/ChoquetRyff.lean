module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.ChoquetOrliczAndo
public import Papers.arxiv_2109_10612.ChoquetRepresentation
public import TauCeti.MeasureTheory.Function.L1Space.Dual

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2109_10612.ChoquetRyffCoupling

/-!
# Ryff's Extreme-Point Theorem and Closed Convex Hulls for Choquet Risk Measures

This module formalizes Ryff's theorem and the coincidence of $L^\Phi$-closed and $L^1$-closed
convex hulls from Section 4 (`line 316`) of Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

1. **Ryff's theorem (`choquetScenarioSet_eq_L1_closed_convexHull`)**: On an atomless probability
   space $(\Omega, \mathcal{F}, P)$, $\mathcal{S}_f$ equals the $L^1(P)$-closed convex hull of
   random variables having the same distribution as $f'$.
2. **Equality of $L^\Phi$-closed and $L^1$-closed convex hulls**
   (`choquetScenarioSet_eq_orlicz_closed_convexHull`): When $f' \in L^\Phi(0, 1)$, $\mathcal{S}_f$
   coincides with the $L^\Phi(P)$-closed convex hull of random variables having the same
   distribution as $f'$.

## Main declarations

* `Papers.arxiv_2109_10612.isoLawDensities`
* `Papers.arxiv_2109_10612.choquetScenarioSet_eq_L1_closed_convexHull`
* `Papers.arxiv_2109_10612.choquetScenarioSet_eq_orlicz_closed_convexHull`

## Source correspondence

* `main.tex`, Section 4 (`line 316`).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2109_10612
section RyffTheorem

/-- Set of measurable densities on `(Ω, P)` having the same distribution as `distortionDeriv f`
on `((0, 1), unitProbMeasure)`. -/
def isoLawDensities {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℝ → ℝ) :
    Set (Ω → ℝ) :=
  {g : Ω → ℝ | Measurable g ∧ P.map g = unitProbMeasure.map (distortionDeriv f)}

private lemma isoLawDensities_properties {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) :
    (isoLawDensities P f).Nonempty ∧
      (∀ g ∈ isoLawDensities P f, Integrable g P) ∧
      (∀ g ∈ isoLawDensities P f, 0 ≤ᵐ[P] g) ∧
      (∀ g ∈ isoLawDensities P f, ∫ ω, g ω ∂P = 1) ∧
      isoLawDensities P f ⊆ (choquetScenarioSet P hf).densities := by
  obtain ⟨U, hU, -, hU_map⟩ := IsAtomless.exists_uniform_Ioo P
  rw [← unitProbMeasure_def] at hU_map
  let h₀ : Ω → ℝ := distortionDeriv f ∘ U
  have hh₀_meas : Measurable h₀ := hf.measurable_distortionDeriv.comp hU
  have hh₀_map : P.map h₀ = unitProbMeasure.map (distortionDeriv f) := by
    dsimp only [h₀]
    rw [← Measure.map_map hf.measurable_distortionDeriv hU, hU_map]
  have hh₀_mem_iso : h₀ ∈ isoLawDensities P f := ⟨hh₀_meas, hh₀_map⟩
  have hsub : isoLawDensities P f ⊆ (choquetScenarioSet P hf).densities := by
    rintro g ⟨hg_meas, hg_map⟩
    have hg_nn : ∀ᵐ ω ∂P, 0 ≤ g ω := by
      have hpre : P {ω | 0 ≤ g ω} = 1 := by
        calc P {ω | 0 ≤ g ω} = (P.map g) (Ici 0) :=
              (Measure.map_apply hg_meas measurableSet_Ici).symm
          _ = (unitProbMeasure.map (distortionDeriv f)) (Ici 0) := by rw [hg_map]
          _ = unitProbMeasure {t | 0 ≤ distortionDeriv f t} :=
              Measure.map_apply hf.measurable_distortionDeriv measurableSet_Ici
          _ = 1 := by
              have huniv : {t : ℝ | 0 ≤ distortionDeriv f t} = univ := by
                ext t; simp [hf.distortionDeriv_nonneg t]
              rw [huniv, measure_univ]
      rw [ae_iff]
      have hset : MeasurableSet {ω | 0 ≤ g ω} := measurableSet_le measurable_const hg_meas
      have hcompl : P {ω | 0 ≤ g ω} + P {ω | ¬ 0 ≤ g ω} = 1 := by
        have h1 := measure_add_measure_compl (μ := P) hset
        rwa [measure_univ] at h1
      rw [hpre] at hcompl
      by_contra hne
      have hgt : (1 : ℝ≥0∞) < 1 + P {ω | ¬ 0 ≤ g ω} :=
        ENNReal.lt_add_right ENNReal.one_ne_top hne
      exact hgt.ne' hcompl
    rw [mem_choquetScenarioSet_iff_convex_dominance hf hg_nn]
    intro β hβ_conv hβ_f
    let β₀ : ℝ → ℝ :=
      (Ioi (0 : ℝ)).indicator β + ({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ β 0)
    have hβ₀_meas : Measurable β₀ := by
      have hcont_ioi : ContinuousOn β (Ioi (0 : ℝ)) :=
        ConvexOn.continuousOn isOpen_Ioi
          (hβ_conv.subset Ioi_subset_Ici_self (convex_Ioi (0 : ℝ)))
      have hsub_meas : Measurable (fun x : Ioi (0 : ℝ) ↦ β x) :=
        (continuousOn_iff_continuous_domRestrict.mp hcont_ioi).measurable
      have hext_eq : (Ioi (0 : ℝ)).indicator β =
          Function.extend (Subtype.val : Ioi (0 : ℝ) → ℝ) (fun x : Ioi (0 : ℝ) ↦ β x)
            (fun _ : ℝ ↦ (0 : ℝ)) := by
        ext x
        by_cases hx : x ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hx, Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]
        · rw [indicator_of_notMem hx,
            Function.extend_apply' _ _ _ (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hx hy)]
      have hext_meas : Measurable ((Ioi (0 : ℝ)).indicator β) := by
        rw [hext_eq]
        exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend
          hsub_meas measurable_const
      exact hext_meas.add (measurable_const.indicator (measurableSet_singleton 0))
    have hβ₀_eq : ∀ {x : ℝ}, 0 ≤ x → β₀ x = β x := by
      intro x hx
      dsimp only [β₀]
      rw [Pi.add_apply]
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · have hx_ioi : x ∈ Ioi (0 : ℝ) := hx_pos
        have hx_ne0 : x ∉ ({(0 : ℝ)} : Set ℝ) := by simp [hx_pos.ne']
        simp [indicator_of_mem hx_ioi, indicator_of_notMem hx_ne0]
    have hβ₀_f_int : Integrable (fun t ↦ β₀ (distortionDeriv f t)) unitProbMeasure :=
      hβ_f.congr (Eventually.of_forall fun t ↦ (hβ₀_eq (hf.distortionDeriv_nonneg t)).symm)
    have hβ₀_map_int : Integrable β₀ (P.map g) := by
      rw [hg_map]
      exact (integrable_map_measure hβ₀_meas.aestronglyMeasurable
        hf.measurable_distortionDeriv.aemeasurable).mpr hβ₀_f_int
    have hβ₀_g_int : Integrable (fun ω ↦ β₀ (g ω)) P :=
      (integrable_map_measure hβ₀_meas.aestronglyMeasurable hg_meas.aemeasurable).mp hβ₀_map_int
    have hβ_g_int : Integrable (fun ω ↦ β (g ω)) P :=
      hβ₀_g_int.congr (hg_nn.mono fun ω hω ↦ hβ₀_eq hω)
    have hg_congr : ∫ ω, β (g ω) ∂P = ∫ ω, β₀ (g ω) ∂P :=
      integral_congr_ae (hg_nn.mono fun ω hω ↦ (hβ₀_eq hω).symm)
    have hf_congr : ∫ t, β (distortionDeriv f t) ∂unitProbMeasure =
        ∫ t, β₀ (distortionDeriv f t) ∂unitProbMeasure :=
      integral_congr_ae (Eventually.of_forall fun t ↦
        (hβ₀_eq (hf.distortionDeriv_nonneg t)).symm)
    have h1 : ∫ x, β₀ x ∂(P.map g) = ∫ ω, β₀ (g ω) ∂P :=
      integral_map hg_meas.aemeasurable hβ₀_meas.aestronglyMeasurable
    have h2 : ∫ x, β₀ x ∂(unitProbMeasure.map (distortionDeriv f)) =
        ∫ t, β₀ (distortionDeriv f t) ∂unitProbMeasure :=
      integral_map hf.measurable_distortionDeriv.aemeasurable hβ₀_meas.aestronglyMeasurable
    exact ⟨hβ_g_int, by rw [hg_congr, hf_congr, ← h1, hg_map, h2]⟩
  exact ⟨⟨h₀, hh₀_mem_iso⟩,
    fun g hg ↦ (choquetScenarioSet P hf).mem_L1 g (hsub hg),
    fun g hg ↦ (choquetScenarioSet P hf).nonneg g (hsub hg),
    fun g hg ↦ (choquetScenarioSet P hf).integral_one g (hsub hg),
    hsub⟩

/-- **Delbaen Section 4 (`line 316`, Ryff's theorem)**:
On an atomless probability space `(Ω, P)`, `choquetScenarioSet P hf` equals the $L^1(P)$-closed
convex hull of random variables having the same distribution as `distortionDeriv f`. -/
theorem choquetScenarioSet_eq_L1_closed_convexHull {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) {h : Ω → ℝ} :
    h ∈ (choquetScenarioSet P hf).densities ↔
      Integrable h P ∧
        ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (w : Fin n → ℝ) (g : Fin n → Ω → ℝ),
          (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, g i ∈ isoLawDensities P f) ∧
          ∫ ω, |h ω - ∑ i, w i * g i ω| ∂P < ε := by
  let S := choquetScenarioSet P hf
  obtain ⟨_, hF_int, _, _, hF_sub⟩ := isoLawDensities_properties (P := P) hf
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · -- `h ∈ S → h ∈ H` via Hahn–Banach separation in `Lp ℝ 1 P`
    let L1_iso : Set (Lp ℝ 1 P) :=
      {x : Lp ℝ 1 P | ∃ (g : Ω → ℝ) (hg : g ∈ isoLawDensities P f), x = (hF_int g hg).toL1 g}
    let K : Set (Lp ℝ 1 P) := closure (convexHull ℝ L1_iso)
    have hK_conv : Convex ℝ K := (convex_convexHull ℝ L1_iso).closure
    have hK_closed : IsClosed K := isClosed_closure
    let x₀ : Lp ℝ 1 P := (S.mem_L1 h hh).toL1 h
    have hx₀_mem : x₀ ∈ K := by
      by_contra hx₀_not
      obtain ⟨φ, u, hφ_lt, hφ_gt⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hx₀_not
      let ψ_inf : Lp ℝ ⊤ P := (Lp.dualOneEquiv ℝ P).symm φ
      let ξ_raw : Ω → ℝ := fun ω ↦ -(ψ_inf ω)
      have hξ_memLp : MemLp ξ_raw ⊤ P := (Lp.memLp ψ_inf).neg
      let M : ℝ := (eLpNorm ξ_raw ⊤ P).toReal
      let ξ : Ω → ℝ := fun ω ↦ max (-M) (min M (hξ_memLp.aestronglyMeasurable.mk ξ_raw ω))
      have hξ_meas : Measurable ξ :=
        measurable_const.max
          (measurable_const.min hξ_memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
      have hξ_bdd : ∀ ω, |ξ ω| ≤ M := by
        intro ω
        dsimp only [ξ]
        rw [abs_le]
        refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
        linarith [ENNReal.toReal_nonneg (a := eLpNorm ξ_raw ⊤ P)]
      have hξ_ae : ξ_raw =ᵐ[P] ξ := by
        have hae_bound : ∀ᵐ ω ∂P, ‖ξ_raw ω‖ ≤ M := by
          have h1 := ae_le_eLpNormEssSup (f := ξ_raw) (μ := P)
          filter_upwards [h1] with ω hω
          have hfin : eLpNormEssSup ξ_raw P ≠ ⊤ := by
            rw [← eLpNorm_exponent_top hξ_memLp.aestronglyMeasurable]
            exact hξ_memLp.eLpNorm_lt_top.ne
          have hM_eq : (eLpNormEssSup ξ_raw P).toReal = M := by
            dsimp only [M]; rw [eLpNorm_exponent_top hξ_memLp.aestronglyMeasurable]
          exact (ENNReal.toReal_mono hfin hω).trans_eq hM_eq
        filter_upwards [hξ_memLp.aestronglyMeasurable.ae_eq_mk, hae_bound] with ω hmk hb
        rw [Real.norm_eq_abs, abs_le] at hb
        dsimp only [ξ]
        rw [← hmk, min_eq_right hb.2, max_eq_right hb.1]
      have hpair : ∀ {g : Ω → ℝ} (hg_int : Integrable g P),
          ∫ ω, ξ ω * g ω ∂P = - φ (hg_int.toL1 g) := by
        intro g hg_int
        have h1 : (fun ω ↦ ξ ω * g ω) =ᵐ[P] fun ω ↦ -(ψ_inf ω * g ω) := by
          filter_upwards [hξ_ae] with ω hω
          rw [← hω]; dsimp only [ξ_raw]; ring
        have h2 : (fun ω ↦ ψ_inf ω * g ω) =ᵐ[P] fun ω ↦ ψ_inf ω * hg_int.toL1 g ω :=
          (Integrable.coeFn_toL1 hg_int).mono fun ω hω ↦ by dsimp only; rw [hω]
        rw [integral_congr_ae h1, integral_neg, integral_congr_ae h2,
          MeasureTheory.Lp.integral_dualOneEquiv_symm_mul]
      have h_strict : -u < ∫ ω, ξ ω * h ω ∂P := by
        rw [hpair (S.mem_L1 h hh)]
        linarith
      have hg_upper : ∀ g ∈ isoLawDensities P f, ∫ ω, ξ ω * g ω ∂P < -u := by
        intro g hg
        rw [hpair (hF_int g hg)]
        have hmem_K : (hF_int g hg).toL1 g ∈ K :=
          subset_closure (subset_convexHull ℝ L1_iso ⟨g, hg, rfl⟩)
        linarith [hφ_gt _ hmem_K]
      obtain ⟨U, hU, -, hU_map, hξ_quant_ae⟩ := IsAtomless.exists_uniform_quantile_ae_eq P hξ_meas
      rw [← unitProbMeasure_def] at hU_map
      let g_max : Ω → ℝ := distortionDeriv f ∘ U
      have hg_max_iso : g_max ∈ isoLawDensities P f := by
        refine ⟨hf.measurable_distortionDeriv.comp hU, ?_⟩
        dsimp only [g_max]
        rw [← Measure.map_map hf.measurable_distortionDeriv hU, hU_map]
      have hq_bdd : ∀ᵐ t ∂unitProbMeasure, ‖(P.map ξ).quantile t‖ ≤ M := by
        rw [unitProbMeasure_def]
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · refine le_of_forall_lt fun y hy ↦ ?_
          by_contra hlt
          push Not at hlt
          have hle_cdf := (Measure.quantile_le_iff (P.map ξ) ht.1 ht.2).mp hlt
          rw [cdf_eq_real, Measure.real, Measure.map_apply hξ_meas measurableSet_Iic] at hle_cdf
          have hemp : ξ ⁻¹' Iic y = ∅ := by
            ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
            linarith [(abs_le.mp (hξ_bdd ω)).1]
          rw [hemp, measure_empty, ENNReal.toReal_zero] at hle_cdf
          linarith [ht.1]
        · rw [Measure.quantile_le_iff (P.map ξ) ht.1 ht.2, cdf_eq_real, Measure.real,
            Measure.map_apply hξ_meas measurableSet_Iic]
          have huniv : ξ ⁻¹' Iic M = univ := by
            ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
            exact (abs_le.mp (hξ_bdd ω)).2
          rw [huniv, measure_univ, ENNReal.toReal_one]
          exact ht.2.le
      have hprod_unit : Integrable (fun t ↦ (P.map ξ).quantile t * distortionDeriv f t)
          unitProbMeasure :=
        hf.integrable_distortionDeriv_unit.bdd_mul
          (Measure.measurable_quantile _).aestronglyMeasurable hq_bdd
      have hattain : ∫ ω, ξ ω * g_max ω ∂P =
          ∫ t, (P.map ξ).quantile t * distortionDeriv f t ∂unitProbMeasure := by
        have h1 : ∫ ω, ξ ω * g_max ω ∂P =
            ∫ ω, ((P.map ξ).quantile (U ω)) * (distortionDeriv f (U ω)) ∂P :=
          integral_congr_ae (hξ_quant_ae.mono fun ω hω ↦ by simp [g_max, hω])
        rw [h1, ← hU_map]
        rw [← hU_map] at hprod_unit
        exact (integral_map hU.aemeasurable hprod_unit.1).symm
      have h_le_gmax : ∫ ω, ξ ω * h ω ∂P ≤ ∫ ω, ξ ω * g_max ω ∂P := by
        have hcomm_h : ∫ ω, ξ ω * h ω ∂P = ∫ ω, h ω * ξ ω ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
        rw [hcomm_h, hattain]
        exact integral_mul_quantile_le_of_bdd hf hh hξ_meas hξ_bdd
      linarith [hg_upper g_max hg_max_iso]
    refine ⟨S.mem_L1 h hh, fun ε hε ↦ ?_⟩
    rw [Metric.mem_closure_iff] at hx₀_mem
    obtain ⟨y, hy_hull, hy_dist⟩ := hx₀_mem ε hε
    rw [mem_convexHull_iff_exists_fintype] at hy_hull
    obtain ⟨ι, _, w₀, z, hw₀_nn, hw₀_sum, hz_mem, hy_eq⟩ := hy_hull
    let n : ℕ := Fintype.card ι
    let e : ι ≃ Fin n := Fintype.equivFin ι
    have hex : ∀ i : Fin n, ∃ (g : Ω → ℝ) (hg : g ∈ isoLawDensities P f),
        z (e.symm i) = (hF_int g hg).toL1 g := fun i ↦ hz_mem (e.symm i)
    choose g hg_iso hz_eq using hex
    let w : Fin n → ℝ := fun i ↦ w₀ (e.symm i)
    have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ hw₀_nn (e.symm i)
    have hw_sum : ∑ i, w i = 1 := by
      dsimp only [w]
      rw [Equiv.sum_comp e.symm w₀, hw₀_sum]
    have hcomb_int : Integrable (fun ω ↦ ∑ i, w i * g i ω) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hF_int (g i) (hg_iso i)).const_mul (w i)
    have hy_coe : (y : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ i, w i * g i ω := by
      have hy_sum : y = ∑ i : Fin n, w i • ((hF_int (g i) (hg_iso i)).toL1 (g i)) := by
        rw [← hy_eq]
        dsimp only [w]
        rw [← Equiv.sum_comp e.symm fun j ↦ w₀ j • z j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hz_eq i]
      have hae_term : ∀ i : Fin n,
          ((w i • ((hF_int (g i) (hg_iso i)).toL1 (g i)) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P]
            fun ω ↦ w i * g i ω := by
        intro i
        filter_upwards [Lp.coeFn_smul (w i) ((hF_int (g i) (hg_iso i)).toL1 (g i)),
          Integrable.coeFn_toL1 (hF_int (g i) (hg_iso i))] with ω h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      have hae_finset : ∀ s : Finset (Fin n),
          ((∑ i ∈ s, w i • ((hF_int (g i) (hg_iso i)).toL1 (g i)) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P]
            fun ω ↦ ∑ i ∈ s, w i * g i ω := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 1 P] with ω h0
          rw [Finset.sum_empty, h0, Pi.zero_apply, Finset.sum_empty]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add
              (w a • ((hF_int (g a) (hg_iso a)).toL1 (g a)))
              (∑ i ∈ s, w i • ((hF_int (g i) (hg_iso i)).toL1 (g i))),
            hae_term a, ih] with ω hadd ha1 hs1
          rw [hadd, Pi.add_apply, ha1, hs1, Finset.sum_insert ha]
      rw [hy_sum]
      exact hae_finset Finset.univ
    have hdist_eq : dist x₀ y = ∫ ω, |h ω - ∑ i, w i * g i ω| ∂P := by
      rw [dist_eq_norm, Lp.norm_def,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (x₀ - y))]
      have hae_diff : (fun ω ↦ ‖(x₀ - y : Lp ℝ 1 P) ω‖ₑ) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal |h ω - ∑ i, w i * g i ω| := by
        filter_upwards [Lp.coeFn_sub x₀ y, Integrable.coeFn_toL1 (S.mem_L1 h hh), hy_coe]
          with ω hsub hx hy
        dsimp only [x₀] at hsub
        rw [hsub, Pi.sub_apply, hx, hy, Real.eNorm_eq_ofReal_abs]
      have hdiff_abs : Integrable (fun ω ↦ |h ω - ∑ i, w i * g i ω|) P :=
        ((S.mem_L1 h hh).sub hcomb_int).abs
      rw [lintegral_congr_ae hae_diff,
        ← ofReal_integral_eq_lintegral_ofReal hdiff_abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    refine ⟨n, w, g, hw_nn, hw_sum, hg_iso, ?_⟩
    rwa [← hdist_eq]
  · refine S.closed_L1 h hh.1 fun ε hε ↦ ?_
    obtain ⟨n, w, g, hw_nn, hw_sum, hg_iso, hint⟩ := hh.2 ε hε
    have hs_mem : (fun ω ↦ ∑ i, w i * g i ω) ∈ S.densities := by
      have hcomb : (fun ω ↦ ∑ i, w i * g i ω) = ∑ i, w i • g i := by
        ext ω; simp [smul_eq_mul]
      rw [hcomb]
      exact S.convex.sum_mem (fun i _ ↦ hw_nn i) hw_sum (fun i _ ↦ hF_sub (hg_iso i))
    exact ⟨fun ω ↦ ∑ i, w i * g i ω, hs_mem, hint⟩

private noncomputable def negCutoffBCF (δ : ℝ) : ℝ →ᵇ ℝ where
  toFun x := max 0 (min 1 (-x / δ))
  continuous_toFun := by fun_prop
  map_bounded' := by
    refine ⟨1, fun a b ↦ ?_⟩
    rw [Real.dist_eq, abs_le]
    have ha0 : 0 ≤ max 0 (min 1 (-a / δ)) := le_max_left _ _
    have ha1 : max 0 (min 1 (-a / δ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hb0 : 0 ≤ max 0 (min 1 (-b / δ)) := le_max_left _ _
    have hb1 : max 0 (min 1 (-b / δ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    constructor <;> linarith

private lemma negCutoffBCF_nonneg (δ x : ℝ) : 0 ≤ negCutoffBCF δ x := le_max_left _ _

private lemma negCutoffBCF_eq_one {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : x ≤ -δ) :
    negCutoffBCF δ x = 1 := by
  change max 0 (min 1 (-x / δ)) = 1
  have h1 : 1 ≤ -x / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma negCutoffBCF_eq_zero {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) :
    negCutoffBCF δ x = 0 := by
  change max 0 (min 1 (-x / δ)) = 0
  have h0 : -x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private noncomputable def capBCF (Φ : ℝ → ℝ) (hΦ : IsNFunction Φ) (k₀ : ℝ) (M : ℕ) : ℝ →ᵇ ℝ where
  toFun x := min (Φ (k₀ * x)) (M : ℝ)
  continuous_toFun := by
    have := hΦ.continuous
    fun_prop
  map_bounded' := by
    refine ⟨(M : ℝ), fun a b ↦ ?_⟩
    rw [Real.dist_eq, abs_le]
    have ha0 : 0 ≤ min (Φ (k₀ * a)) (M : ℝ) :=
      le_min (hΦ.nonneg _) (Nat.cast_nonneg M)
    have ha1 : min (Φ (k₀ * a)) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
    have hb0 : 0 ≤ min (Φ (k₀ * b)) (M : ℝ) :=
      le_min (hΦ.nonneg _) (Nat.cast_nonneg M)
    have hb1 : min (Φ (k₀ * b)) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
    constructor <;> linarith

private lemma capBCF_apply (Φ : ℝ → ℝ) (hΦ : IsNFunction Φ) (k₀ : ℝ) (M : ℕ) (x : ℝ) :
    capBCF Φ hΦ k₀ M x = min (Φ (k₀ * x)) (M : ℝ) := rfl

private lemma cond_convexSum_prob_and_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {m : ℕ} {w : Fin m → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    {g : Fin m → Ω → ℝ} (hg : ∀ i, g i ∈ isoLawDensities P f)
    (hg_sub : ∀ i, g i ∈ (choquetScenarioSet P hf).densities)
    {A : Set Ω} (hp_ne : P A ≠ 0) :
    ∃ ν : ProbabilityMeasure ℝ,
      (ν : Measure ℝ) (Iio 0) = 0 ∧
      ∀ b : ℝ → ℝ, Measurable b → (∀ i, Integrable (fun ω ↦ b (g i ω)) P) →
        Integrable b (ν : Measure ℝ) ∧
          P.real A * ∫ x, b x ∂(ν : Measure ℝ) = ∑ i, w i * ∫ ω in A, b (g i ω) ∂P := by
  let S := choquetScenarioSet P hf
  have hP_top : P A ≠ ∞ := measure_ne_top P A
  have hp_pos : 0 < P.real A := ENNReal.toReal_pos hp_ne hP_top
  let μ_i : Fin m → Measure ℝ :=
    fun i ↦ ENNReal.ofReal (w i) • (ProbabilityTheory.cond P A).map (g i)
  let ν₀ : Measure ℝ := Measure.sum μ_i
  have hcond_prob : IsProbabilityMeasure (ProbabilityTheory.cond P A) :=
    ProbabilityTheory.cond_isProbabilityMeasure hp_ne
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hterm : ∀ i : Fin m, μ_i i univ = ENNReal.ofReal (w i) := by
      intro i
      dsimp only [μ_i]
      rw [smul_apply, smul_eq_mul, Measure.map_apply (hg i).1 MeasurableSet.univ, preimage_univ,
        measure_univ, mul_one]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i), hw_sum, ENNReal.ofReal_one]
  let ν : ProbabilityMeasure ℝ := ⟨ν₀, hν₀_prob⟩
  refine ⟨ν, ?_, fun b hb hb_int ↦ ?_⟩
  · change ν₀ (Iio 0) = 0
    rw [Measure.sum_apply _ measurableSet_Iio, tsum_fintype]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [μ_i]
    rw [smul_apply, smul_eq_mul, Measure.map_apply (hg i).1 measurableSet_Iio]
    have hae_nn : ∀ᵐ ω ∂ProbabilityTheory.cond P A, 0 ≤ g i ω :=
      ProbabilityTheory.cond_absolutelyContinuous (S.nonneg (g i) (hg_sub i))
    have hzero : (ProbabilityTheory.cond P A) (g i ⁻¹' Iio 0) = 0 := by
      rw [ae_iff] at hae_nn
      convert hae_nn using 2
      ext ω; simp
    rw [hzero, mul_zero]
  · have h_int_i : ∀ i : Fin m, Integrable b (μ_i i) := by
      intro i
      have h1 : Integrable (fun ω ↦ b (g i ω)) (ProbabilityTheory.cond P A) := by
        rw [ProbabilityTheory.cond]
        exact ((hb_int i).integrableOn).smul_measure (ENNReal.inv_ne_top.mpr hp_ne)
      have h2 : Integrable b ((ProbabilityTheory.cond P A).map (g i)) :=
        (integrable_map_measure hb.aestronglyMeasurable (hg i).1.aemeasurable).mpr h1
      exact h2.smul_measure ENNReal.ofReal_ne_top
    have hint_ν : Integrable b ν₀ := by
      refine ⟨hb.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_sum_measure, tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun i _ ↦ (hasFiniteIntegral_iff_eNorm).mp (h_int_i i).2
    refine ⟨hint_ν, ?_⟩
    change P.real A * ∫ x, b x ∂ν₀ = ∑ i, w i * ∫ ω in A, b (g i ω) ∂P
    rw [integral_sum_measure hint_ν, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_val : ∫ x, b x ∂μ_i i = w i * ((P.real A)⁻¹ * ∫ ω in A, b (g i ω) ∂P) := by
      dsimp only [μ_i]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nn i), smul_eq_mul,
        integral_map (hg i).1.aemeasurable hb.aestronglyMeasurable,
        ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        Measure.real_def]
    rw [hi_val]
    field_simp [hp_pos.ne']

/-- **Delbaen Section 4 (`line 316`, equality of $L^\Phi$-closed and $L^1$-closed convex hulls)**:
When `distortionDeriv f ∈ L^\Phi(0, 1)`, a density `h : Ω → ℝ` lies in `choquetScenarioSet P hf`
if and only if it belongs to the $L^\Phi(P)$-closed convex hull of random variables having the same
distribution as `distortionDeriv f`. -/
theorem choquetScenarioSet_eq_orlicz_closed_convexHull {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hf' : MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure)
    {h : Ω → ℝ} :
    h ∈ (choquetScenarioSet P hf).densities ↔
      MemOrlicz (toYoungFunction Φ) h P ∧
        ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (w : Fin n → ℝ) (g : Fin n → Ω → ℝ),
          (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, g i ∈ isoLawDensities P f) ∧
          luxemburgNorm Φ (fun ω ↦ h ω - ∑ i, w i * g i ω) P < ε := by
  let S := choquetScenarioSet P hf
  have hS_orlicz : S.InOrlicz Φ := choquetScenarioSet_inOrlicz_of_memOrlicz (P := P) hf hΦ hf'
  rw [ScenarioSet.inOrlicz_iff] at hS_orlicz
  obtain ⟨_, hF_int, hF_nn, hF_one, hF_sub⟩ := isoLawDensities_properties (P := P) hf
  refine ⟨fun hh ↦ ⟨hS_orlicz h hh, fun ε hε ↦ ?_⟩, fun ⟨hh_orlicz, horlicz_ap⟩ ↦ ?_⟩
  · -- Step 0: measurable nonnegative modification `h''` and `C_f`
    let r : ℝ := ε / 4
    have hr_pos : 0 < r := by positivity
    let c_r : ℝ≥0 := ⟨r, hr_pos.le⟩
    have hcr_pos : 0 < c_r := hr_pos
    have hh_orlicz : MemOrlicz (toYoungFunction Φ) h P := hS_orlicz h hh
    obtain ⟨k₀, hk₀, hint_f'⟩ := exists_integrable_mul_of_memOrlicz hΦ hf'
    let C_f : ℝ := ∫ t, Φ (k₀ * distortionDeriv f t) ∂unitProbMeasure
    have hCf_nn : 0 ≤ C_f := integral_nonneg fun _ ↦ hΦ.nonneg _
    let h_m : Ω → ℝ := hh_orlicz.aestronglyMeasurable.mk h
    have hh_m_meas : Measurable h_m :=
      hh_orlicz.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hh_m_ae : h =ᵐ[P] h_m := hh_orlicz.aestronglyMeasurable.ae_eq_mk
    let h'' : Ω → ℝ := fun ω ↦ max (h_m ω) 0
    have hh''_meas : Measurable h'' := hh_m_meas.max measurable_const
    have hh''_nn : ∀ ω, 0 ≤ h'' ω := fun _ ↦ le_max_right _ _
    have hh''_ae : h =ᵐ[P] h'' := by
      filter_upwards [S.nonneg h hh, hh_m_ae] with ω hpos hmk
      dsimp only [h'']
      have hpos' : 0 ≤ h_m ω := by simpa [hmk] using hpos
      rw [hmk, max_eq_left hpos']
    have hh''_mem : h'' ∈ S.densities := S.mem_of_ae_eq hh hh''_ae
    -- Step 1: level-set discretization `h_δ` with `‖h - h_δ‖_Φ ≤ r`
    have hcont0 : ContinuousAt (fun x : ℝ ↦ Φ (x / r)) 0 :=
      (hΦ.continuous.comp (continuous_id.div_const r)).continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ₀, hδ₀_pos, hδ₀_bound⟩ := hcont0 (1 / 2) (by norm_num)
    let δ : ℝ := δ₀ / 2
    have hδ_pos : 0 < δ := half_pos hδ₀_pos
    have hΦ_δ : Φ (δ / r) ≤ 1 := by
      have h1 := hδ₀_bound (x := δ)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hδ₀_pos)
      rw [Real.dist_eq, zero_div, hΦ.map_zero, sub_zero, abs_of_nonneg (hΦ.nonneg _)] at h1
      linarith
    let kOf : Ω → ℕ := fun ω ↦ Nat.floor (h'' ω / δ)
    have hkOf_meas : Measurable kOf := Nat.measurable_floor.comp (hh''_meas.div_const δ)
    let A : ℕ → Set Ω := fun k ↦ kOf ⁻¹' {k}
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ hkOf_meas (measurableSet_singleton k)
    have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hij ((mem_singleton_iff.mp h1).symm.trans (mem_singleton_iff.mp h2))
    have hA_union : (⋃ k : ℕ, A k) = univ :=
      eq_univ_iff_forall.mpr fun ω ↦ mem_iUnion.mpr ⟨kOf ω, rfl⟩
    have hP_sum : P = Measure.sum (fun k ↦ P.restrict (A k)) := by
      ext E hE
      rw [Measure.sum_apply _ hE]
      have hterm : ∀ k : ℕ, (P.restrict (A k)) E = P (A k ∩ E) := fun k ↦ by
        rw [Measure.restrict_apply' (hA_meas k), inter_comm]
      simp_rw [hterm]
      rw [← measure_iUnion (fun i j hij ↦ (hA_disj hij).mono inter_subset_left inter_subset_left)
        (fun k ↦ (hA_meas k).inter hE), ← iUnion_inter, hA_union, univ_inter]
    let p : ℕ → ℝ := fun k ↦ P.real (A k)
    have hp_nn : ∀ k, 0 ≤ p k := fun _ ↦ measureReal_nonneg
    have hp_ofReal : ∀ k, ENNReal.ofReal (p k) = P (A k) := fun k ↦ by
      dsimp only [p]; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P (A k))]
    have hp_sum_le : ∀ F : Finset ℕ, ∑ k ∈ F, p k ≤ 1 := by
      intro F
      have h1 : (∑ k ∈ F, p k) = P.real (⋃ k ∈ F, A k) := by
        have := measureReal_biUnion_finset (μ := P) (s := F)
          (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ hA_meas k)
        exact this.symm
      rw [h1]
      exact measureReal_le_one
    have hp_summable : Summable p := summable_of_sum_le hp_nn hp_sum_le
    have hp_sum_one : ∑' k, p k = 1 := by
      have heq : ENNReal.ofReal (∑' k, p k) = ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_tsum_of_nonneg hp_nn hp_summable]
        simp_rw [hp_ofReal]
        rw [← measure_iUnion hA_disj hA_meas, hA_union, measure_univ, ENNReal.ofReal_one]
      exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hp_nn) zero_le_one).mp heq
    let c : ℕ → ℝ := fun k ↦ if 0 < p k then (p k)⁻¹ * ∫ ω in A k, h'' ω ∂P else 0
    have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by
      dsimp only [c]
      split_ifs with hp
      · exact mul_nonneg (inv_nonneg.mpr hp.le)
          (setIntegral_nonneg (hA_meas k) fun ω _ ↦ hh''_nn ω)
      · exact le_rfl
    have hc_bounds : ∀ k : ℕ, 0 < p k → (k : ℝ) * δ ≤ c k ∧ c k ≤ ((k : ℝ) + 1) * δ := by
      intro k hk
      have hle_on : (k : ℝ) * δ * p k ≤ ∫ ω in A k, h'' ω ∂P := by
        calc (k : ℝ) * δ * p k
            = ∫ _ in A k, ((k : ℝ) * δ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in A k, h'' ω ∂P :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P (A k)))
                (S.mem_L1 h'' hh''_mem).integrableOn (hA_meas k) fun ω hω ↦ by
                  have hk_eq : Nat.floor (h'' ω / δ) = k := hω
                  have h1 : (k : ℝ) ≤ h'' ω / δ := by
                    rw [← hk_eq]
                    exact Nat.floor_le (div_nonneg (hh''_nn ω) hδ_pos.le)
                  exact (le_div_iff₀ hδ_pos).mp h1
      have hge_on : ∫ ω in A k, h'' ω ∂P ≤ ((k : ℝ) + 1) * δ * p k := by
        calc ∫ ω in A k, h'' ω ∂P
            ≤ ∫ _ in A k, (((k : ℝ) + 1) * δ) ∂P :=
              setIntegral_mono_on (S.mem_L1 h'' hh''_mem).integrableOn
                (integrableOn_const (hs := measure_ne_top P (A k))) (hA_meas k) fun ω hω ↦ by
                  have hk_eq : Nat.floor (h'' ω / δ) = k := hω
                  have h1 : h'' ω / δ < (k : ℝ) + 1 := by
                    rw [← hk_eq]
                    exact Nat.lt_floor_add_one (h'' ω / δ)
                  exact ((div_lt_iff₀ hδ_pos).mp h1).le
          _ = ((k : ℝ) + 1) * δ * p k := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      dsimp only [c]
      rw [ite_eq_left hk]
      refine ⟨?_, ?_⟩
      · calc (k : ℝ) * δ = (p k)⁻¹ * ((k : ℝ) * δ * p k) := by field_simp [hk.ne']
          _ ≤ (p k)⁻¹ * ∫ ω in A k, h'' ω ∂P :=
              mul_le_mul_of_nonneg_left hle_on (inv_nonneg.mpr hk.le)
      · calc (p k)⁻¹ * ∫ ω in A k, h'' ω ∂P ≤ (p k)⁻¹ * (((k : ℝ) + 1) * δ * p k) :=
              mul_le_mul_of_nonneg_left hge_on (inv_nonneg.mpr hk.le)
          _ = ((k : ℝ) + 1) * δ := by field_simp [hk.ne']
    let h_δ : Ω → ℝ := fun ω ↦ c (kOf ω)
    have hh_δ_meas : Measurable h_δ := (measurable_of_countable c).comp hkOf_meas
    have hae_pos_p : ∀ᵐ ω ∂P, 0 < p (kOf ω) := by
      rw [ae_iff]
      have hsub : {ω : Ω | ¬ 0 < p (kOf ω)} ⊆ ⋃ k : {k : ℕ // p k = 0}, A k.1 := by
        intro ω hω
        rw [Set.mem_ofPred_eq, not_lt] at hω
        have hp0 : p (kOf ω) = 0 := le_antisymm hω (hp_nn _)
        exact mem_iUnion.mpr ⟨⟨kOf ω, hp0⟩, rfl⟩
      refine measure_mono_null hsub (measure_iUnion_null fun ⟨k, hk⟩ ↦ ?_)
      exact (measureReal_eq_zero_iff (measure_ne_top P (A k))).mp hk
    have hae_h_δ : ∀ᵐ ω ∂P, |h ω - h_δ ω| ≤ δ := by
      filter_upwards [hh''_ae, hae_pos_p] with ω hω_eq hω_p
      rw [hω_eq]
      have hk_mem : ω ∈ A (kOf ω) := rfl
      have hk_eq : Nat.floor (h'' ω / δ) = kOf ω := rfl
      have hlo : (kOf ω : ℝ) * δ ≤ h'' ω :=
        (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg (hh''_nn ω) hδ_pos.le))
      have hhi : h'' ω ≤ ((kOf ω : ℝ) + 1) * δ :=
        ((div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (h'' ω / δ))).le
      obtain ⟨hclo, hchi⟩ := hc_bounds (kOf ω) hω_p
      dsimp only [h_δ]
      rw [abs_le]
      constructor <;> linarith
    have hdiff1_orlicz : MemOrlicz (toYoungFunction Φ) (fun ω ↦ h ω - h_δ ω) P ∧
        luxemburgNorm Φ (fun ω ↦ h ω - h_δ ω) P ≤ r := by
      have hmeas : AEStronglyMeasurable (fun ω ↦ h ω - h_δ ω) P :=
        (S.mem_L1 h hh).1.sub hh_δ_meas.aestronglyMeasurable
      have helux : eLuxemburgNorm (toYoungFunction Φ) (fun ω ↦ h ω - h_δ ω) P ≤ (c_r : ℝ≥0∞) := by
        rw [eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hmeas hcr_pos]
        have hae_le1 : ∀ᵐ ω ∂P, toYoungFunction Φ (‖h ω - h_δ ω‖₊ / c_r) ≤ 1 := by
          filter_upwards [hae_h_δ] with ω hω
          rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
            ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle_phi : Φ (|h ω - h_δ ω| / r) ≤ Φ (δ / r) :=
            hΦ.strictMonoOn_Ici.monotoneOn (div_nonneg (abs_nonneg _) hr_pos.le)
              (div_nonneg hδ_pos.le hr_pos.le) (div_le_div_of_nonneg_right hω hr_pos.le)
          exact hle_phi.trans hΦ_δ
        calc ∫⁻ ω, toYoungFunction Φ (‖h ω - h_δ ω‖₊ / c_r) ∂P
            ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono_ae hae_le1
          _ = 1 := by simp
      refine ⟨memOrlicz_iff.mpr ⟨hmeas, lt_of_le_of_lt helux ENNReal.coe_lt_top⟩, ?_⟩
      rw [luxemburgNorm_def]
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top helux).trans_eq rfl
    -- Step 2: Ryff $L^1$ approximants and conditional pushforward measures `μ n k`
    have hryff := (choquetScenarioSet_eq_L1_closed_convexHull hf).mp hh''_mem
    choose m w g hw_nn hw_sum hg_iso hL1_lt using
      fun n : ℕ ↦ hryff.2 (1 / ((n : ℝ) + 1)) (by positivity)
    let μ : ℕ → ℕ → ProbabilityMeasure ℝ := fun n k ↦
      if hp_ne : P (A k) = 0 then ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
      else Classical.choose (cond_convexSum_prob_and_integral hf (hw_nn n) (hw_sum n)
        (hg_iso n) (fun i ↦ hF_sub (hg_iso n i)) hp_ne)
    have hμ_nn : ∀ n k, (μ n k : Measure ℝ) (Iio 0) = 0 := by
      intro n k
      by_cases hp_ne : P (A k) = 0
      · have hμ_eq : μ n k = ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ := by
          dsimp only [μ]; exact dite_eq_left hp_ne
        rw [hμ_eq]
        change Measure.dirac (0 : ℝ) (Iio 0) = 0
        simp
      · have hμ_eq : μ n k = Classical.choose (cond_convexSum_prob_and_integral hf (hw_nn n)
            (hw_sum n) (hg_iso n) (fun i ↦ hF_sub (hg_iso n i)) hp_ne) := by
          dsimp only [μ]; exact dite_eq_right hp_ne
        rw [hμ_eq]
        exact (Classical.choose_spec (cond_convexSum_prob_and_integral hf (hw_nn n) (hw_sum n)
          (hg_iso n) (fun i ↦ hF_sub (hg_iso n i)) hp_ne)).1
    have hμ_int : ∀ n k (b : ℝ → ℝ), Measurable b → (∀ i, Integrable (fun ω ↦ b (g n i ω)) P) →
        Integrable b (μ n k : Measure ℝ) ∧
          p k * ∫ x, b x ∂(μ n k : Measure ℝ) = ∑ i, w n i * ∫ ω in A k, b (g n i ω) ∂P := by
      intro n k b hb hb_int
      by_cases hp_ne : P (A k) = 0
      · have hμ_eq : μ n k = ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ := by
          dsimp only [μ]; exact dite_eq_left hp_ne
        rw [hμ_eq]
        change Integrable b (Measure.dirac 0) ∧
          p k * ∫ x, b x ∂(Measure.dirac 0) = ∑ i, w n i * ∫ ω in A k, b (g n i ω) ∂P
        refine ⟨integrable_dirac eNorm_lt_top, ?_⟩
        have hpk0 : p k = 0 := (measureReal_eq_zero_iff (measure_ne_top P (A k))).mpr hp_ne
        simp [hpk0, setIntegral_measure_zero _ hp_ne]
      · have hμ_eq : μ n k = Classical.choose (cond_convexSum_prob_and_integral hf (hw_nn n)
            (hw_sum n) (hg_iso n) (fun i ↦ hF_sub (hg_iso n i)) hp_ne) := by
          dsimp only [μ]; exact dite_eq_right hp_ne
        rw [hμ_eq]
        exact (Classical.choose_spec (cond_convexSum_prob_and_integral hf (hw_nn n) (hw_sum n)
          (hg_iso n) (fun i ↦ hF_sub (hg_iso n i)) hp_ne)).2 b hb hb_int
    have hμ_orlicz : ∀ n k,
        Integrable (fun x ↦ Φ (k₀ * x)) (μ n k : Measure ℝ) ∧
          p k * ∫ x, Φ (k₀ * x) ∂(μ n k : Measure ℝ) ≤ C_f := by
      intro n k
      have hint_i : ∀ i, Integrable (fun ω ↦ Φ (k₀ * g n i ω)) P ∧
          ∫ ω, Φ (k₀ * g n i ω) ∂P ≤ C_f := fun i ↦
        integrable_and_integral_comp_youngPhi_le hf hΦ (hF_sub (hg_iso n i)) k₀ hint_f'
      have h1 := hμ_int n k (fun x ↦ Φ (k₀ * x))
        (hΦ.continuous.measurable.comp (measurable_const.mul measurable_id))
        (fun i ↦ (hint_i i).1)
      refine ⟨h1.1, ?_⟩
      rw [h1.2]
      calc ∑ i, w n i * ∫ ω in A k, Φ (k₀ * g n i ω) ∂P
          ≤ ∑ i, w n i * ∫ ω, Φ (k₀ * g n i ω) ∂P := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn n i)
            exact setIntegral_le_integral (hint_i i).1 (Eventually.of_forall fun _ ↦ hΦ.nonneg _)
        _ ≤ ∑ i, w n i * C_f :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hint_i i).2 (hw_nn n i)
        _ = C_f := by rw [← Finset.sum_mul, hw_sum n, one_mul]
    -- Step 3: Prokhorov tightness & Cantor diagonal subsequence
    let C_k : ℕ → ℝ := fun k ↦ if 0 < p k then C_f / p k else 0
    have hCk_nn : ∀ k, 0 ≤ C_k k := fun k ↦ by
      dsimp only [C_k]; split_ifs with hp
      · exact div_nonneg hCf_nn hp.le
      · exact le_rfl
    have hμ_Ck : ∀ k n, ∫ x, Φ (k₀ * x) ∂(μ n k : Measure ℝ) ≤ C_k k := fun k n ↦ by
      dsimp only [C_k]
      split_ifs with hp
      · exact (le_div_iff₀' hp).mpr (hμ_orlicz n k).2
      · have hp0 : p k = 0 := le_antisymm (not_lt.mp hp) (hp_nn k)
        have hPA0 : P (A k) = 0 := (measureReal_eq_zero_iff (measure_ne_top P (A k))).mp hp0
        have hdir : μ n k = ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ := by
          dsimp only [μ]
          exact dite_eq_left hPA0
        rw [hdir]
        simp [hΦ.map_zero]
    have hK_ex : ∀ k, ∃ K : Set (ProbabilityMeasure ℝ), IsCompact K ∧ ∀ n, μ n k ∈ K := by
      intro k
      obtain ⟨K, hK_comp, hK_mem⟩ :=
        tight_compactSet_of_nFunction_moment_bound hΦ hk₀ (hCk_nn k)
      exact ⟨K, hK_comp, fun n ↦ hK_mem (μ n k) (hμ_nn n k) (hμ_orlicz n k).1 (hμ_Ck k n)⟩
    choose K hK_comp hK_mem using hK_ex
    obtain ⟨φ, μ_inf, hφ_mono, _, hφ_tend⟩ :=
      exists_diagSubseq_tendsto_probabilityMeasure K hK_comp μ hK_mem
    -- Step 4a: `(μ_inf k) (Iio 0) = 0`
    have hμ_inf_nn : ∀ k, (μ_inf k : Measure ℝ) (Iio 0) = 0 := by
      intro k
      have hIio : Iio (0 : ℝ) = ⋃ M : ℕ, Iic (- (1 / ((M : ℝ) + 1))) := by
        ext x
        simp only [mem_Iio, mem_iUnion, mem_Iic]
        constructor
        · intro hx
          obtain ⟨M, hM⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
          exact ⟨M, by linarith⟩
        · rintro ⟨M, hM⟩
          have : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
          linarith
      rw [hIio]
      refine measure_iUnion_null fun M ↦ ?_
      let δ_M : ℝ := 1 / ((M : ℝ) + 1)
      have hδM_pos : 0 < δ_M := by positivity
      let b : ℝ →ᵇ ℝ := negCutoffBCF δ_M
      have hb_j : ∀ j : ℕ, ∫ x, b x ∂(μ (φ j) k : Measure ℝ) = 0 := fun j ↦ by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (hμ_nn (φ j) k)] with x hx
        exact negCutoffBCF_eq_zero hδM_pos (not_lt.mp hx)
      have htend_b := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hφ_tend k)) b
      simp_rw [hb_j] at htend_b
      have hb_0 : ∫ x, b x ∂(μ_inf k : Measure ℝ) = 0 :=
        tendsto_nhds_unique htend_b tendsto_const_nhds
      have hle_b :
          (μ_inf k : Measure ℝ).real (Iic (-δ_M)) ≤ ∫ x, b x ∂(μ_inf k : Measure ℝ) := by
        calc (μ_inf k : Measure ℝ).real (Iic (-δ_M))
            = ∫ _ in Iic (-δ_M), (1 : ℝ) ∂(μ_inf k : Measure ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ = ∫ x in Iic (-δ_M), b x ∂(μ_inf k : Measure ℝ) :=
              (setIntegral_congr_fun measurableSet_Iic fun x hx ↦
                negCutoffBCF_eq_one hδM_pos hx).symm
          _ ≤ ∫ x, b x ∂(μ_inf k : Measure ℝ) :=
              setIntegral_le_integral (b.integrable _)
                (Eventually.of_forall fun x ↦ negCutoffBCF_nonneg δ_M x)
      rw [hb_0] at hle_b
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
        (le_antisymm hle_b measureReal_nonneg)
    -- Step 4b: Orlicz integrability & uniform sum bound on `μ_inf k`
    have hsum_step : ∀ n (F : Finset ℕ),
        ∑ k ∈ F, p k * ∫ x, Φ (k₀ * x) ∂(μ n k : Measure ℝ) ≤ C_f := by
      intro n F
      have hterm : ∀ k : ℕ, p k * ∫ x, Φ (k₀ * x) ∂(μ n k : Measure ℝ) =
          ∑ i, w n i * ∫ ω in A k, Φ (k₀ * g n i ω) ∂P := fun k ↦
        (hμ_int n k (fun x ↦ Φ (k₀ * x))
          (hΦ.continuous.measurable.comp (measurable_const.mul measurable_id))
          (fun i ↦ (integrable_and_integral_comp_youngPhi_le hf hΦ (hF_sub (hg_iso n i))
            k₀ hint_f').1)).2
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc ∑ i : Fin (m n), ∑ k ∈ F, w n i * ∫ ω in A k, Φ (k₀ * g n i ω) ∂P
          = ∑ i : Fin (m n), w n i * ∑ k ∈ F, ∫ ω in A k, Φ (k₀ * g n i ω) ∂P := by
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin (m n), w n i * ∫ ω in ⋃ k ∈ F, A k, Φ (k₀ * g n i ω) ∂P := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hint_i := (integrable_and_integral_comp_youngPhi_le hf hΦ (hF_sub (hg_iso n i))
              k₀ hint_f').1
            rw [integral_biUnion_finset F (fun k _ ↦ hA_meas k) (fun a _ b _ hab ↦ hA_disj hab)
              (fun _ _ ↦ hint_i.integrableOn)]
        _ ≤ ∑ i : Fin (m n), w n i * ∫ ω, Φ (k₀ * g n i ω) ∂P := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn n i)
            have hint_i := (integrable_and_integral_comp_youngPhi_le hf hΦ (hF_sub (hg_iso n i))
              k₀ hint_f').1
            exact setIntegral_le_integral hint_i (Eventually.of_forall fun _ ↦ hΦ.nonneg _)
        _ ≤ ∑ i : Fin (m n), w n i * C_f := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn n i)
            exact (integrable_and_integral_comp_youngPhi_le hf hΦ (hF_sub (hg_iso n i))
              k₀ hint_f').2
        _ = C_f := by rw [← Finset.sum_mul, hw_sum n, one_mul]
    have hcap_fin : ∀ (F : Finset ℕ) (M : ℕ),
        ∑ k ∈ F, p k * ∫ x, capBCF Φ hΦ k₀ M x ∂(μ_inf k : Measure ℝ) ≤ C_f := by
      intro F M
      have htend_F : Tendsto (fun j ↦
          ∑ k ∈ F, p k * ∫ x, capBCF Φ hΦ k₀ M x ∂(μ (φ j) k : Measure ℝ)) atTop
          (𝓝 (∑ k ∈ F, p k * ∫ x, capBCF Φ hΦ k₀ M x ∂(μ_inf k : Measure ℝ))) :=
        tendsto_finsetSum F fun k _ ↦
          ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hφ_tend k))
            (capBCF Φ hΦ k₀ M)).const_mul (p k)
      refine le_of_tendsto htend_F (Eventually.of_forall fun j ↦ ?_)
      have hterm_le : ∀ k ∈ F,
          p k * ∫ x, capBCF Φ hΦ k₀ M x ∂(μ (φ j) k : Measure ℝ) ≤
            p k * ∫ x, Φ (k₀ * x) ∂(μ (φ j) k : Measure ℝ) := by
        intro k _
        refine mul_le_mul_of_nonneg_left ?_ (hp_nn k)
        refine integral_mono ((capBCF Φ hΦ k₀ M).integrable _) (hμ_orlicz (φ j) k).1 fun x ↦ ?_
        rw [capBCF_apply]; exact min_le_left _ _
      exact (Finset.sum_le_sum hterm_le).trans (hsum_step (φ j) F)
    have hμ_inf_orlicz : ∀ k,
        Integrable (fun x ↦ Φ (k₀ * x)) (μ_inf k : Measure ℝ) ∧
          ∫ x, Φ (k₀ * x) ∂(μ_inf k : Measure ℝ) ≤ C_k k := by
      intro k
      by_cases hk_pos : 0 < p k
      · have hM_bd : ∀ M : ℕ, ∫ x, capBCF Φ hΦ k₀ M x ∂(μ_inf k : Measure ℝ) ≤ C_f / p k := by
          intro M
          have h1 := hcap_fin {k} M
          simp only [Finset.sum_singleton] at h1
          exact (le_div_iff₀' hk_pos).mpr h1
        have hint_sup : ∫⁻ x, ENNReal.ofReal (Φ (k₀ * x)) ∂(μ_inf k : Measure ℝ) ≤
            ENNReal.ofReal (C_f / p k) := by
          have hmeas_seq : ∀ M : ℕ,
              Measurable (fun x ↦ ENNReal.ofReal (capBCF Φ hΦ k₀ M x)) :=
            fun M ↦ ENNReal.measurable_ofReal.comp (capBCF Φ hΦ k₀ M).continuous.measurable
          have hmono_seq :
              Monotone fun M : ℕ ↦ fun x ↦ ENNReal.ofReal (capBCF Φ hΦ k₀ M x) := by
            intro M₁ M₂ hM x
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [capBCF_apply]
            exact min_le_min le_rfl (Nat.cast_le.mpr hM)
          have hsup_eq : ∀ x,
              (⨆ M : ℕ, ENNReal.ofReal (capBCF Φ hΦ k₀ M x)) = ENNReal.ofReal (Φ (k₀ * x)) := by
            intro x
            have hmono_x : Monotone fun M : ℕ ↦ ENNReal.ofReal (capBCF Φ hΦ k₀ M x) :=
              fun _ _ hM ↦ hmono_seq hM x
            obtain ⟨M₀, hM₀⟩ := exists_nat_ge (Φ (k₀ * x))
            have htend_x : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (capBCF Φ hΦ k₀ M x)) atTop
                (𝓝 (ENNReal.ofReal (Φ (k₀ * x)))) :=
              tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ by
                rw [capBCF_apply, min_eq_left (hM₀.trans (Nat.cast_le.mpr hM))]
            exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_x) htend_x
          simp_rw [← hsup_eq]
          rw [lintegral_iSup hmeas_seq hmono_seq]
          refine iSup_le fun M ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal ((capBCF Φ hΦ k₀ M).integrable _)
            (Eventually.of_forall fun _ ↦ le_min (hΦ.nonneg _) (Nat.cast_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (hM_bd M)
        have hint_inf : Integrable (fun x ↦ Φ (k₀ * x)) (μ_inf k : Measure ℝ) :=
          (lintegral_ofReal_ne_top_iff_integrable
            ((hΦ.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
            (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).mp
            (ne_of_lt (lt_of_le_of_lt hint_sup ENNReal.ofReal_lt_top))
        have hbd_inf : ∫ x, Φ (k₀ * x) ∂(μ_inf k : Measure ℝ) ≤ C_k k := by
          dsimp only [C_k]; rw [ite_eq_left hk_pos]
          rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg hCf_nn hk_pos.le),
            ofReal_integral_eq_lintegral_ofReal hint_inf
              (Eventually.of_forall fun _ ↦ hΦ.nonneg _)]
          exact hint_sup
        exact ⟨hint_inf, hbd_inf⟩
      · have hp0 : p k = 0 := le_antisymm (not_lt.mp hk_pos) (hp_nn k)
        have hPA0 : P (A k) = 0 := (measureReal_eq_zero_iff (measure_ne_top P (A k))).mp hp0
        have hdir : ∀ j, μ (φ j) k = ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ := by
          intro j; dsimp only [μ]; exact dite_eq_left hPA0
        have hμ_eq : μ_inf k = ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ := by
          have ht := hφ_tend k
          simp_rw [hdir] at ht
          exact tendsto_nhds_unique ht tendsto_const_nhds
        rw [hμ_eq]
        refine ⟨integrable_dirac eNorm_lt_top, ?_⟩
        dsimp only [C_k]; rw [ite_eq_right hk_pos]
        simp [hΦ.map_zero]
    have hsum_inf_fin : ∀ F : Finset ℕ,
        ∑ k ∈ F, p k * ∫ x, Φ (k₀ * x) ∂(μ_inf k : Measure ℝ) ≤ C_f := by
      intro F
      have htend_F : Tendsto (fun M : ℕ ↦
          ∑ k ∈ F, p k * ∫ x, capBCF Φ hΦ k₀ M x ∂(μ_inf k : Measure ℝ)) atTop
          (𝓝 (∑ k ∈ F, p k * ∫ x, Φ (k₀ * x) ∂(μ_inf k : Measure ℝ))) := by
        refine tendsto_finsetSum F fun k _ ↦ Tendsto.const_mul (p k) ?_
        refine tendsto_integral_of_dominated_convergence (fun x ↦ Φ (k₀ * x))
          (fun M ↦ (capBCF Φ hΦ k₀ M).continuous.aestronglyMeasurable)
          (hμ_inf_orlicz k).1 (fun M ↦ Eventually.of_forall fun x ↦ ?_)
          (Eventually.of_forall fun x ↦ ?_)
        · rw [capBCF_apply, Real.norm_of_nonneg (le_min (hΦ.nonneg _) (Nat.cast_nonneg _))]
          exact min_le_left _ _
        · obtain ⟨M₀, hM₀⟩ := exists_nat_ge (Φ (k₀ * x))
          exact tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ by
            rw [capBCF_apply, min_eq_left (hM₀.trans (Nat.cast_le.mpr hM))]
      exact le_of_tendsto htend_F (Eventually.of_forall fun M ↦ hcap_fin F M)
    have hsum_inf_summable :
        Summable (fun k ↦ p k * ∫ x, Φ (k₀ * x) ∂(μ_inf k : Measure ℝ)) :=
      summable_of_sum_le
        (fun k ↦ mul_nonneg (hp_nn k) (integral_nonneg fun _ ↦ hΦ.nonneg _)) hsum_inf_fin
    -- Step 4c: conditional first moment `∫ x, x ∂(μ_inf k) = c k` when `0 < p k`
    have hμ_inf_mean : ∀ k, 0 < p k → ∫ x, x ∂(μ_inf k : Measure ℝ) = c k := by
      intro k hk_pos
      have htend_mean : Tendsto (fun j ↦ ∫ x, x ∂(μ (φ j) k : Measure ℝ)) atTop (𝓝 (c k)) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨J, hJ⟩ := exists_nat_one_div_lt (mul_pos hk_pos hη)
        refine ⟨J, fun j hj ↦ ?_⟩
        have hlin := hμ_int (φ j) k (fun x ↦ x) measurable_id (fun i ↦ hF_int _ (hg_iso (φ j) i))
        have hsum_int : ∑ i, w (φ j) i * ∫ ω in A k, g (φ j) i ω ∂P =
            ∫ ω in A k, (∑ i, w (φ j) i * g (φ j) i ω) ∂P := by
          rw [integral_finsetSum _ fun i _ ↦
            ((hF_int _ (hg_iso (φ j) i)).const_mul _).integrableOn]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul]
        have hpc : p k * c k = ∫ ω in A k, h'' ω ∂P := by
          dsimp only [c]; rw [ite_eq_left hk_pos]; field_simp [hk_pos.ne']
        have hcomb_int : Integrable (fun ω ↦ ∑ i, w (φ j) i * g (φ j) i ω) P :=
          integrable_finsetSum Finset.univ fun i _ ↦
            (hF_int _ (hg_iso (φ j) i)).const_mul (w (φ j) i)
        have hmul_eq : p k * (∫ x, x ∂(μ (φ j) k : Measure ℝ) - c k) =
            ∫ ω in A k, (∑ i, w (φ j) i * g (φ j) i ω - h'' ω) ∂P := by
          rw [mul_sub, hlin.2, hsum_int, hpc,
            ← integral_sub hcomb_int.integrableOn (S.mem_L1 h'' hh''_mem).integrableOn]
        have hdiff_le : p k * |∫ x, x ∂(μ (φ j) k : Measure ℝ) - c k| ≤
            ∫ ω, |h'' ω - ∑ i, w (φ j) i * g (φ j) i ω| ∂P := by
          calc p k * |∫ x, x ∂(μ (φ j) k : Measure ℝ) - c k|
              = |p k * (∫ x, x ∂(μ (φ j) k : Measure ℝ) - c k)| := by
                rw [abs_mul, abs_of_pos hk_pos]
            _ = |∫ ω in A k, (∑ i, w (φ j) i * g (φ j) i ω - h'' ω) ∂P| := by rw [hmul_eq]
            _ ≤ ∫ ω in A k, |∑ i, w (φ j) i * g (φ j) i ω - h'' ω| ∂P := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm
                    (fun ω ↦ ∑ i, w (φ j) i * g (φ j) i ω - h'' ω)
            _ = ∫ ω in A k, |h'' ω - ∑ i, w (φ j) i * g (φ j) i ω| ∂P :=
                setIntegral_congr_fun (hA_meas k) fun ω _ ↦ abs_sub_comm _ _
            _ ≤ ∫ ω, |h'' ω - ∑ i, w (φ j) i * g (φ j) i ω| ∂P :=
                setIntegral_le_integral ((S.mem_L1 h'' hh''_mem).sub hcomb_int).abs
                  (Eventually.of_forall fun _ ↦ abs_nonneg _)
        have hφ_ge : (J : ℝ) + 1 ≤ (φ j : ℝ) + 1 := by
          have hj_le : J ≤ φ j := hj.trans (hφ_mono.id_le j)
          exact_mod_cast Nat.succ_le_succ hj_le
        have hlt_inv : 1 / ((φ j : ℝ) + 1) < p k * η :=
          (one_div_le_one_div_of_le (by positivity) hφ_ge).trans_lt hJ
        have hlt_prod := hdiff_le.trans_lt ((hL1_lt (φ j)).trans hlt_inv)
        rw [Real.dist_eq]
        exact lt_of_mul_lt_mul_left hlt_prod hk_pos.le
      exact eq_mean_of_tendsto_and_uniform_nFunction_bound hΦ hk₀ (hφ_tend k)
        (fun j ↦ ⟨(hμ_orlicz (φ j) k).1, hμ_Ck k (φ j)⟩) (hμ_inf_orlicz k) htend_mean
    -- Step 4d: barycenter identity `∑ p_k • μ_inf k = unitProbMeasure.map (distortionDeriv f)`
    let ν_bary_inf : Measure ℝ := Measure.sum fun k ↦ ENNReal.ofReal (p k) • (μ_inf k : Measure ℝ)
    have hν_bary_prob : IsProbabilityMeasure ν_bary_inf := by
      refine ⟨?_⟩
      rw [Measure.sum_apply _ MeasurableSet.univ]
      have hterm : ∀ k : ℕ, (ENNReal.ofReal (p k) • (μ_inf k : Measure ℝ)) univ = P (A k) := by
        intro k
        rw [smul_apply, smul_eq_mul, measure_univ, mul_one, hp_ofReal]
      simp_rw [hterm]
      rw [← measure_iUnion hA_disj hA_meas, hA_union, measure_univ]
    let ν_baryP : ProbabilityMeasure ℝ := ⟨ν_bary_inf, hν_bary_prob⟩
    have hf'_prob_meas : IsProbabilityMeasure (unitProbMeasure.map (distortionDeriv f)) :=
      (Measure.isProbabilityMeasure_map_iff hf.measurable_distortionDeriv.aemeasurable).mpr
        inferInstance
    let ν_fP : ProbabilityMeasure ℝ := ⟨unitProbMeasure.map (distortionDeriv f), hf'_prob_meas⟩
    have hbary : ν_bary_inf = unitProbMeasure.map (distortionDeriv f) := by
      have hprob_eq : ν_baryP = ν_fP := by
        refine tendsto_nhds_unique (f := fun _ : ℕ ↦ ν_baryP) (l := atTop) tendsto_const_nhds ?_
        rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
        intro b
        have hb_n : ∀ n : ℕ,
            ∑' k, p k * ∫ x, b x ∂(μ n k : Measure ℝ) = ∫ x, b x ∂(ν_fP : Measure ℝ) := by
          intro n
          have hint_b : ∀ i, Integrable (fun ω ↦ b (g n i ω)) P := fun i ↦
            Integrable.of_bound (b.continuous.measurable.comp (hg_iso n i).1).aestronglyMeasurable
              ‖b‖ (Eventually.of_forall fun ω ↦ b.norm_coe_le_norm _)
          have hterm_b : ∀ k, p k * ∫ x, b x ∂(μ n k : Measure ℝ) =
              ∑ i, w n i * ∫ ω in A k, b (g n i ω) ∂P := fun k ↦
            (hμ_int n k b b.continuous.measurable hint_b).2
          simp_rw [hterm_b]
          have hhas : ∀ i : Fin (m n),
              HasSum (fun k ↦ w n i * ∫ ω in A k, b (g n i ω) ∂P)
                (w n i * ∫ x, b x ∂(ν_fP : Measure ℝ)) := by
            intro i
            have hsum_int :
                Integrable (fun ω ↦ b (g n i ω)) (Measure.sum fun k ↦ P.restrict (A k)) := by
              rw [← hP_sum]; exact hint_b i
            have hhas0 := hasSum_integral_measure hsum_int
            rw [← hP_sum] at hhas0
            have heq_f' : ∫ ω, b (g n i ω) ∂P = ∫ x, b x ∂(ν_fP : Measure ℝ) := by
              change ∫ ω, b (g n i ω) ∂P = ∫ x, b x ∂(unitProbMeasure.map (distortionDeriv f))
              rw [← (hg_iso n i).2,
                integral_map (hg_iso n i).1.aemeasurable b.continuous.aestronglyMeasurable]
            rw [heq_f'] at hhas0
            exact hhas0.mul_left (w n i)
          have hhas_sum := hasSum_sum (s := Finset.univ) fun i _ ↦ hhas i
          have hsum_rhs : ∑ i : Fin (m n), w n i * ∫ x, b x ∂(ν_fP : Measure ℝ) =
              ∫ x, b x ∂(ν_fP : Measure ℝ) := by
            rw [← Finset.sum_mul, hw_sum n, one_mul]
          rw [hsum_rhs] at hhas_sum
          exact hhas_sum.tsum_eq
        have hterm_tend : ∀ k, Tendsto (fun j ↦ p k * ∫ x, b x ∂(μ (φ j) k : Measure ℝ)) atTop
            (𝓝 (p k * ∫ x, b x ∂(μ_inf k : Measure ℝ))) := fun k ↦
          ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hφ_tend k)) b).const_mul
            (p k)
        have hdom : ∀ᶠ j in atTop, ∀ k,
            ‖p k * ∫ x, b x ∂(μ (φ j) k : Measure ℝ)‖ ≤ p k * ‖b‖ := by
          refine Eventually.of_forall fun j k ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn k)]
          refine mul_le_mul_of_nonneg_left ?_ (hp_nn k)
          calc |∫ x, b x ∂(μ (φ j) k : Measure ℝ)|
              ≤ ∫ x, ‖b x‖ ∂(μ (φ j) k : Measure ℝ) := by
                rw [← Real.norm_eq_abs]
                exact norm_integral_le_integral_norm (fun x ↦ b x)
            _ ≤ ∫ _ : ℝ, ‖b‖ ∂(μ (φ j) k : Measure ℝ) :=
                integral_mono (b.integrable _).norm (integrable_const _) fun x ↦
                  b.norm_coe_le_norm x
            _ = ‖b‖ := by simp
        have htsum_tend :=
          tendsto_tsum_of_dominated_convergence (hp_summable.mul_right ‖b‖) hterm_tend hdom
        have hb_inf_eq : ∫ x, b x ∂(ν_baryP : Measure ℝ) =
            ∑' k, p k * ∫ x, b x ∂(μ_inf k : Measure ℝ) := by
          change ∫ x, b x ∂ν_bary_inf = _
          rw [integral_sum_measure (b.integrable ν_bary_inf)]
          refine tsum_congr fun k ↦ ?_
          rw [integral_smul_measure, ENNReal.toReal_ofReal (hp_nn k), smul_eq_mul]
        have hconst_tend :
            Tendsto (fun j ↦ ∑' k, p k * ∫ x, b x ∂(μ (φ j) k : Measure ℝ)) atTop
              (𝓝 (∫ x, b x ∂(ν_fP : Measure ℝ))) := by
          simp_rw [hb_n]; exact tendsto_const_nhds
        have hlim_eq := tendsto_nhds_unique hconst_tend htsum_tend
        rw [← hb_inf_eq] at hlim_eq
        rw [hlim_eq]
        exact tendsto_const_nhds
      exact congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ)) hprob_eq
    -- Step 5: upper $1/N$-tail decay across `k` via Tannery dominated convergence
    let Z : ℕ → ℝ → ℝ := fun k t ↦ (μ_inf k : Measure ℝ).quantile t
    have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ Measure.measurable_quantile _
    have hZ_map : ∀ k, unitProbMeasure.map (Z k) = (μ_inf k : Measure ℝ) := fun k ↦ by
      rw [unitProbMeasure_def]; exact Measure.map_quantile_volume_Ioo _
    have hZ_Φ_int : ∀ k, Integrable (fun t ↦ Φ (k₀ * Z k t)) unitProbMeasure := fun k ↦ by
      have h1 : Integrable (fun x ↦ Φ (k₀ * x)) (unitProbMeasure.map (Z k)) := by
        rw [hZ_map k]; exact (hμ_inf_orlicz k).1
      exact (integrable_map_measure
        ((hΦ.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (hZ_meas k).aemeasurable).mp h1
    let tailTerm : ℕ → ℕ → ℝ := fun N₀ k ↦
      p k * ∫ t in Ioo ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) 1, Φ (k₀ * Z k t) ∂unitProbMeasure
    have htail_tend_k : ∀ k, Tendsto (fun N₀ : ℕ ↦ tailTerm N₀ k) atTop (𝓝 0) := by
      intro k
      have hint_zero :
          Tendsto (fun N₀ : ℕ ↦
            ∫ t in Ioo ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) 1, Φ (k₀ * Z k t) ∂unitProbMeasure)
            atTop (𝓝 0) := by
        have h0 : ∫ _ : ℝ, (0 : ℝ) ∂unitProbMeasure = 0 := integral_zero _ _
        rw [← h0]
        have hrewrite :
            (fun N₀ : ℕ ↦
              ∫ t in Ioo ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) 1, Φ (k₀ * Z k t) ∂unitProbMeasure) =
              fun N₀ : ℕ ↦
                ∫ t, (Ioo ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) 1).indicator
                  (fun u ↦ Φ (k₀ * Z k u)) t ∂unitProbMeasure := by
          ext N₀; rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
        rw [hrewrite]
        refine tendsto_integral_of_dominated_convergence (fun t ↦ Φ (k₀ * Z k t))
          (fun N₀ ↦ ?_) (hZ_Φ_int k) (fun N₀ ↦ Eventually.of_forall fun t ↦ ?_)
          (Eventually.of_forall fun t ↦ ?_)
        · exact ((hΦ.continuous.measurable.comp
            (measurable_const.mul (hZ_meas k))).indicator measurableSet_Ioo).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ hΦ.nonneg _) t)]
          by_cases ht : t ∈ Ioo ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) 1
          · simp [ht]
          · simp [ht, hΦ.nonneg]
        · by_cases ht : t < 1
          · obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
            refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun N₀ hN₀ ↦ ?_
            have h1 : 1 / ((N₀ : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.succ_le_succ hN₀)
            have hlt_cut : t < (N₀ : ℝ) / ((N₀ : ℝ) + 1) := by
              have h2 : 1 - 1 / ((N₀ : ℝ) + 1) = (N₀ : ℝ) / ((N₀ : ℝ) + 1) := by
                field_simp; ring
              linarith
            have hnot : t ∉ Ioo ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) 1 := fun h ↦ by linarith [h.1]
            simp [hnot]
          · have hnot : ∀ N₀ : ℕ, t ∉ Ioo ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) 1 := fun _ h ↦ ht h.2
            simp [hnot]
      simpa only [mul_zero] using hint_zero.const_mul (p k)
    have htail_bound : ∀ (N₀ k : ℕ),
        ‖tailTerm N₀ k‖ ≤ p k * ∫ x, Φ (k₀ * x) ∂(μ_inf k : Measure ℝ) := by
      intro N₀ k
      have hnn : 0 ≤ tailTerm N₀ k :=
        mul_nonneg (hp_nn k) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hΦ.nonneg _)
      rw [Real.norm_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_left ?_ (hp_nn k)
      have h1 := setIntegral_le_integral (s := Ioo ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) 1)
        (hZ_Φ_int k) (Eventually.of_forall fun _ ↦ hΦ.nonneg _)
      have h2 : ∫ t, Φ (k₀ * Z k t) ∂unitProbMeasure =
          ∫ x, Φ (k₀ * x) ∂(μ_inf k : Measure ℝ) := by
        rw [← hZ_map k]
        exact (integral_map (hZ_meas k).aemeasurable
          (hΦ.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).symm
      linarith
    have htail_sum_tend : Tendsto (fun N₀ : ℕ ↦ ∑' k, tailTerm N₀ k) atTop (𝓝 0) := by
      have h0 := tendsto_tsum_of_dominated_convergence hsum_inf_summable htail_tend_k
        (Eventually.of_forall htail_bound)
      simpa using h0
    have hscaled_tend : Tendsto (fun N₀ : ℕ ↦ (2 / (k₀ * r)) * ∑' k, tailTerm N₀ k) atTop (𝓝 0) :=
      by simpa only [mul_zero] using htail_sum_tend.const_mul (2 / (k₀ * r))
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (1 / (k₀ * (r / 2)))
    obtain ⟨N₂, hN₂⟩ :=
      eventually_atTop.mp (hscaled_tend.eventually (eventually_le_nhds zero_lt_one))
    let N₀ : ℕ := max N₁ N₂
    let N : ℕ := N₀ + 1
    have hN : 1 ≤ N := Nat.succ_pos N₀
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_scale : 1 ≤ (N : ℝ) * k₀ * (r / 2) := by
      have hle1 : (N₁ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (le_max_left N₁ N₂).trans (Nat.le_succ N₀)
      have h2 := (div_le_iff₀ (mul_pos hk₀ (half_pos hr_pos))).mp (hN₁.trans hle1)
      linarith
    have hN_tail_le : (2 / (k₀ * r)) * ∑' k, tailTerm N₀ k ≤ 1 := hN₂ N₀ (le_max_right N₁ N₂)
    -- Step 6: piecewise uniform coupling `V` and cyclic quantile shifts `g_j`
    obtain ⟨V, hV_meas, _, hV_cond⟩ := exists_piecewise_uniform_Ioo P hkOf_meas
    let g_j : Fin N → Ω → ℝ := fun j ω ↦ Z (kOf ω) (Int.fract (V ω + (j : ℝ) / (N : ℝ)))
    have hg_j_meas : ∀ j : Fin N, Measurable (g_j j) := by
      intro j B hB
      have hpre : g_j j ⁻¹' B =
          ⋃ k : ℕ, A k ∩ (fun ω ↦ Z k (Int.fract (V ω + (j : ℝ) / (N : ℝ)))) ⁻¹' B := by
        ext ω
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, g_j, A, mem_singleton_iff]
        constructor
        · intro hBω; exact ⟨kOf ω, rfl, hBω⟩
        · rintro ⟨k, rfl, hBω⟩; exact hBω
      rw [hpre]
      exact MeasurableSet.iUnion fun k ↦ (hA_meas k).inter
        (((hZ_meas k).comp (measurable_fract.comp (hV_meas.add measurable_const))) hB)
    have hg_j_iso : ∀ j : Fin N, g_j j ∈ isoLawDensities P f := by
      intro j
      refine ⟨hg_j_meas j, ?_⟩
      ext B hB
      rw [Measure.map_apply (hg_j_meas j) hB]
      conv_lhs => rw [hP_sum]
      rw [Measure.sum_apply _ (hg_j_meas j hB)]
      have hcell_eq : ∀ k : ℕ,
          (P.restrict (A k)) (g_j j ⁻¹' B) =
            (ENNReal.ofReal (p k) • (μ_inf k : Measure ℝ)) B := by
        intro k
        by_cases hp_ne : P (A k) = 0
        · have hres0 : P.restrict (A k) = 0 := Measure.restrict_eq_zero.mpr hp_ne
          have hpk0 : p k = 0 := (measureReal_eq_zero_iff (measure_ne_top P (A k))).mpr hp_ne
          simp [hres0, hpk0]
        · have hcond_map :
              (ProbabilityTheory.cond P (A k)).map (g_j j) = (μ_inf k : Measure ℝ) := by
            have hae : g_j j =ᵐ[ProbabilityTheory.cond P (A k)]
                fun ω ↦ Z k (Int.fract (V ω + (j : ℝ) / (N : ℝ))) := by
              filter_upwards [ProbabilityTheory.ae_cond_mem (μ := P) (hA_meas k)] with ω hω
              have hkω : kOf ω = k := hω
              simp [g_j, hkω]
            rw [Measure.map_congr hae]
            have hT_meas : Measurable (fun t : ℝ ↦ Int.fract (t + (j : ℝ) / (N : ℝ))) :=
              measurable_fract.comp (measurable_id.add measurable_const)
            rw [show (fun ω ↦ Z k (Int.fract (V ω + (j : ℝ) / (N : ℝ)))) =
                  (Z k ∘ fun t : ℝ ↦ Int.fract (t + (j : ℝ) / (N : ℝ))) ∘ V from rfl,
              ← Measure.map_map ((hZ_meas k).comp hT_meas) hV_meas, hV_cond k hp_ne,
              ← Measure.map_map (hZ_meas k) hT_meas,
              (measurePreserving_fract_add_unitProbMeasure _).map_eq, hZ_map k]
          have hcond_eval : (ProbabilityTheory.cond P (A k)) (g_j j ⁻¹' B) =
              (μ_inf k : Measure ℝ) B := by
            rw [← Measure.map_apply (hg_j_meas j) hB, hcond_map]
          rw [smul_apply, smul_eq_mul, hp_ofReal k, ← hcond_eval,
            ProbabilityTheory.cond, smul_apply, smul_eq_mul,
            Measure.restrict_apply (hg_j_meas j hB),
            ← mul_assoc, ENNReal.mul_inv_cancel hp_ne (measure_ne_top P (A k)), one_mul]
      simp_rw [hcell_eq]
      rw [← Measure.sum_apply _ hB]
      change ν_bary_inf B = (unitProbMeasure.map (distortionDeriv f)) B
      rw [hbary]
    -- Step 7: Orlicz norm bound on `h_δ - N⁻¹ ∑_j g_j` and triangle inequality
    let w_j : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    have hw_j_nn : ∀ j, 0 ≤ w_j j := fun _ ↦ by positivity
    have hw_j_sum : ∑ j : Fin N, w_j j = 1 := by
      simp [w_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    let g_avg : Ω → ℝ := fun ω ↦ ∑ j : Fin N, w_j j * g_j j ω
    have hg_avg_meas : Measurable g_avg :=
      Finset.measurable_sum _ fun j _ ↦ (hg_j_meas j).const_mul _
    have hdiff2_orlicz : MemOrlicz (toYoungFunction Φ) (fun ω ↦ h_δ ω - g_avg ω) P ∧
        luxemburgNorm Φ (fun ω ↦ h_δ ω - g_avg ω) P ≤ r := by
      have hmeas2 : AEStronglyMeasurable (fun ω ↦ h_δ ω - g_avg ω) P :=
        (hh_δ_meas.sub hg_avg_meas).aestronglyMeasurable
      have helux2 : eLuxemburgNorm (toYoungFunction Φ) (fun ω ↦ h_δ ω - g_avg ω) P ≤
          (c_r : ℝ≥0∞) := by
        rw [eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hmeas2 hcr_pos]
        have heq_fun : (fun ω ↦ toYoungFunction Φ (‖h_δ ω - g_avg ω‖₊ / c_r)) =
            fun ω ↦ ENNReal.ofReal (Φ ((h_δ ω - g_avg ω) / r)) := by
          ext ω
          rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
            show (c_r : ℝ) = r from rfl]
          conv_lhs => rw [← abs_of_pos hr_pos, ← abs_div, hΦ.abs]
        rw [heq_fun]
        conv_lhs => rw [hP_sum]
        rw [lintegral_sum_measure]
        have hcell_le : ∀ k : ℕ,
            ∫⁻ ω in A k, ENNReal.ofReal (Φ ((h_δ ω - g_avg ω) / r)) ∂P ≤
              ENNReal.ofReal ((2 / (k₀ * r)) * tailTerm N₀ k) := by
          intro k
          by_cases hp_ne : P (A k) = 0
          · rw [Measure.restrict_eq_zero.mpr hp_ne, lintegral_zero_measure]
            exact bot_le
          · have hk_pos : 0 < p k := ENNReal.toReal_pos hp_ne (measure_ne_top P (A k))
            let F_k : ℝ → ℝ := fun v ↦
              Φ (((N : ℝ)⁻¹ * ∑ j : Fin N, Z k (Int.fract (v + (j : ℝ) / (N : ℝ))) -
                ∫ x, x ∂(μ_inf k : Measure ℝ)) / r)
            obtain ⟨hcyc_int, hcyc_le⟩ := cyclicShift_quantile_orlicz_bound hΦ (μ_inf k)
              (hμ_inf_nn k) hk₀ (hμ_inf_orlicz k).1 hr_pos hN hN_scale
            have hres_eq : P.restrict (A k) =
                ENNReal.ofReal (p k) • ProbabilityTheory.cond P (A k) := by
              rw [hp_ofReal k, ProbabilityTheory.cond, smul_smul,
                ENNReal.mul_inv_cancel hp_ne (measure_ne_top P (A k)), one_smul]
            have hae_Fk : (fun ω ↦ ENNReal.ofReal (Φ ((h_δ ω - g_avg ω) / r))) =ᵐ[
                ProbabilityTheory.cond P (A k)] fun ω ↦ ENNReal.ofReal (F_k (V ω)) := by
              filter_upwards [ProbabilityTheory.ae_cond_mem (μ := P) (hA_meas k)] with ω hω
              have hkω : kOf ω = k := hω
              have hsub_eq : h_δ ω - g_avg ω =
                  -((N : ℝ)⁻¹ * ∑ j : Fin N, Z k (Int.fract (V ω + (j : ℝ) / (N : ℝ))) -
                    ∫ x, x ∂(μ_inf k : Measure ℝ)) := by
                have hg_eq : g_avg ω =
                    (N : ℝ)⁻¹ * ∑ j : Fin N, Z k (Int.fract (V ω + (j : ℝ) / (N : ℝ))) := by
                  dsimp only [g_avg, w_j, g_j]
                  rw [← Finset.mul_sum]
                  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
                  rw [hkω]
                have hc_eq : h_δ ω = ∫ x, x ∂(μ_inf k : Measure ℝ) := by
                  dsimp only [h_δ]; rw [hkω, hμ_inf_mean k hk_pos]
                rw [hc_eq, hg_eq]; ring
              rw [hsub_eq, neg_div, hΦ.map_neg]
            have hFk_meas : Measurable (fun v ↦ ENNReal.ofReal (F_k v)) := by
              refine ENNReal.measurable_ofReal.comp
                (hΦ.continuous.measurable.comp ?_)
              refine (((Finset.measurable_sum _ fun j _ ↦
                (hZ_meas k).comp (measurable_fract.comp
                  (measurable_id.add measurable_const))).const_mul _).sub
                measurable_const).div_const r
            rw [hres_eq, lintegral_smul_measure, lintegral_congr_ae hae_Fk,
              ← lintegral_map hFk_meas hV_meas, hV_cond k hp_ne,
              ← ofReal_integral_eq_lintegral_ofReal hcyc_int
                (Eventually.of_forall fun _ ↦ hΦ.nonneg _),
              smul_eq_mul, ← ENNReal.ofReal_mul (hp_nn k)]
            refine ENNReal.ofReal_le_ofReal ?_
            have htail_eq : (((N : ℝ) - 1) / (N : ℝ)) = (N₀ : ℝ) / ((N₀ : ℝ) + 1) := by
              have hN_cast : (N : ℝ) = (N₀ : ℝ) + 1 := by exact_mod_cast rfl
              rw [hN_cast]; ring
            have h1 := mul_le_mul_of_nonneg_left hcyc_le (hp_nn k)
            rw [htail_eq] at h1
            dsimp only [tailTerm]
            linarith
        calc ∑' k, ∫⁻ ω in A k, ENNReal.ofReal (Φ ((h_δ ω - g_avg ω) / r)) ∂P
            ≤ ∑' k, ENNReal.ofReal ((2 / (k₀ * r)) * tailTerm N₀ k) :=
              tsum_le_tsum hcell_le
          _ = ENNReal.ofReal (∑' k, (2 / (k₀ * r)) * tailTerm N₀ k) := by
              have htail_summable : Summable (fun k ↦ tailTerm N₀ k) :=
                Summable.of_nonneg_of_le
                  (fun k ↦ mul_nonneg (hp_nn k)
                    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hΦ.nonneg _))
                  (fun k ↦ by
                    have h1 := htail_bound N₀ k
                    rw [Real.norm_of_nonneg (mul_nonneg (hp_nn k)
                      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hΦ.nonneg _))] at h1
                    exact h1)
                  hsum_inf_summable
              rw [ENNReal.ofReal_tsum_of_nonneg
                (fun k ↦ mul_nonneg (by positivity) (mul_nonneg (hp_nn k)
                  (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hΦ.nonneg _)))
                (htail_summable.mul_left _)]
          _ = ENNReal.ofReal ((2 / (k₀ * r)) * ∑' k, tailTerm N₀ k) := by rw [tsum_mul_left]
          _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hN_tail_le
          _ = 1 := ENNReal.ofReal_one
      refine ⟨memOrlicz_iff.mpr ⟨hmeas2, lt_of_le_of_lt helux2 ENNReal.coe_lt_top⟩, ?_⟩
      rw [luxemburgNorm_def]
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top helux2).trans_eq rfl
    have htri : luxemburgNorm Φ (fun ω ↦ h ω - g_avg ω) P < ε := by
      have hfun_eq : (fun ω ↦ h ω - g_avg ω) =
          (fun ω ↦ h ω - h_δ ω) + fun ω ↦ h_δ ω - g_avg ω := by
        ext ω; simp [Pi.add_apply]
      rw [hfun_eq]
      have hadd := MeasureTheory.luxemburgNorm_add_le hΦ hdiff1_orlicz.1 hdiff2_orlicz.1
      have hle_sum := hadd.trans (add_le_add hdiff1_orlicz.2 hdiff2_orlicz.2)
      dsimp only [r] at hle_sum
      linarith
    exact ⟨N, w_j, g_j, hw_j_nn, hw_j_sum, hg_j_iso, htri⟩
  · rw [choquetScenarioSet_eq_L1_closed_convexHull hf]
    let h_m : Ω → ℝ := hh_orlicz.aestronglyMeasurable.mk h
    have hh_m_meas : Measurable h_m :=
      hh_orlicz.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hh_m_ae : h =ᵐ[P] h_m := hh_orlicz.aestronglyMeasurable.ae_eq_mk
    let C₁ : ℝ := max (luxemburgNorm (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P) 1
    have hC₁_pos : 0 < C₁ := by positivity
    have h1_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) (fun _ : Ω ↦ (1 : ℝ)) P :=
      (memSmallOrlicz_of_memLp_top hΦ.nComplement (memLp_const (1 : ℝ))).memOrlicz hΦ.nComplement
    obtain ⟨n₀, w₀, g₀, hw₀_nn, hw₀_sum, hg₀_iso, _⟩ := horlicz_ap 1 zero_lt_one
    have hh_int : Integrable h P := by
      let s₀ : Ω → ℝ := fun ω ↦ ∑ i, w₀ i * g₀ i ω
      have hs₀_mem : s₀ ∈ S.densities := by
        have hcomb : s₀ = ∑ i, w₀ i • g₀ i := by ext ω; simp [s₀, smul_eq_mul]
        rw [hcomb]
        exact S.convex.sum_mem (fun i _ ↦ hw₀_nn i) hw₀_sum (fun i _ ↦ hF_sub (hg₀_iso i))
      have hdiff₀ : MemOrlicz (toYoungFunction Φ) (fun ω ↦ h ω - s₀ ω) P :=
        hh_orlicz.sub hΦ.isYoungFunction (hS_orlicz s₀ hs₀_mem)
      have hdiff₀' : MemOrlicz (toYoungFunction (nComplement (nComplement Φ)))
          (fun ω ↦ h ω - s₀ ω) P := by
        rwa [MeasureTheory.IsNFunction.nComplement_nComplement hΦ]
      have hprod₀ := (integrable_mul_of_memOrlicz_nComplement hΦ.nComplement h1_orlicz hdiff₀').1
      have hsub_int : Integrable (fun ω ↦ h ω - s₀ ω) P := by
        simpa using hprod₀
      exact (hsub_int.add (S.mem_L1 s₀ hs₀_mem)).congr
        (Eventually.of_forall fun ω ↦ sub_add_cancel (h ω) (s₀ ω))
    refine ⟨hh_int, fun ε hε ↦ ?_⟩
    obtain ⟨n, w, g, hw_nn, hw_sum, hg_iso, hnorm_lt⟩ := horlicz_ap (ε / (4 * C₁)) (by positivity)
    refine ⟨n, w, g, hw_nn, hw_sum, hg_iso, ?_⟩
    let s : Ω → ℝ := fun ω ↦ ∑ i, w i * g i ω
    have hs_mem : s ∈ S.densities := by
      have hcomb : s = ∑ i, w i • g i := by ext ω; simp [s, smul_eq_mul]
      rw [hcomb]
      exact S.convex.sum_mem (fun i _ ↦ hw_nn i) hw_sum (fun i _ ↦ hF_sub (hg_iso i))
    have hs_meas : Measurable s :=
      Finset.measurable_sum _ fun i _ ↦ (hg_iso i).1.const_mul (w i)
    have hdiff_orlicz : MemOrlicz (toYoungFunction Φ) (fun ω ↦ h ω - s ω) P :=
      hh_orlicz.sub hΦ.isYoungFunction (hS_orlicz s hs_mem)
    have hdiff_orlicz' : MemOrlicz (toYoungFunction (nComplement (nComplement Φ)))
        (fun ω ↦ h ω - s ω) P := by
      rwa [MeasureTheory.IsNFunction.nComplement_nComplement hΦ]
    let sgn : Ω → ℝ := fun ω ↦ if 0 ≤ h_m ω - s ω then 1 else -1
    have hsgn_meas : Measurable sgn :=
      Measurable.ite (measurableSet_le measurable_const (hh_m_meas.sub hs_meas))
        measurable_const measurable_const
    have hsgn_nnnorm : ∀ ω, ‖sgn ω‖₊ = ‖(1 : ℝ)‖₊ := by
      intro ω; dsimp only [sgn]; split_ifs <;> simp
    have hsgn_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) sgn P := by
      rw [memOrlicz_iff] at h1_orlicz ⊢
      refine ⟨hsgn_meas.aestronglyMeasurable, ?_⟩
      have h1 := h1_orlicz.2
      rw [eLuxemburgNorm_def] at h1 ⊢
      simpa only [hsgn_nnnorm] using h1
    have hsgn_norm_eq : luxemburgNorm (nComplement Φ) sgn P =
        luxemburgNorm (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P := by
      simp only [luxemburgNorm_def, eLuxemburgNorm_def, hsgn_nnnorm]
    have hholder :=
      (integrable_mul_of_memOrlicz_nComplement hΦ.nComplement hsgn_orlicz hdiff_orlicz').2
    have hnorm_eq : luxemburgNorm (nComplement (nComplement Φ)) (fun ω ↦ h ω - s ω) P =
        luxemburgNorm Φ (fun ω ↦ h ω - s ω) P := by
      simp only [luxemburgNorm_def, MeasureTheory.IsNFunction.nComplement_nComplement hΦ]
    rw [hnorm_eq, hsgn_norm_eq] at hholder
    have h1_le : luxemburgNorm (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P ≤ C₁ := le_max_left _ _
    have habs_eq : ∫ ω, |h ω - s ω| ∂P = ∫ ω, sgn ω * (h ω - s ω) ∂P := by
      refine integral_congr_ae (hh_m_ae.mono fun ω hω ↦ ?_)
      dsimp only [sgn]
      rw [hω]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hle_abs_int : ∫ ω, |h ω - s ω| ∂P ≤ |∫ ω, sgn ω * (h ω - s ω) ∂P| := by
      rw [habs_eq]
      exact le_abs_self _
    have hprod_le : 2 * luxemburgNorm (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P *
        luxemburgNorm Φ (fun ω ↦ h ω - s ω) P ≤ 2 * C₁ * (ε / (4 * C₁)) := by
      have h1_nn : 0 ≤ luxemburgNorm (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P := by
        rw [luxemburgNorm_def]; exact ENNReal.toReal_nonneg
      have h0_nn : 0 ≤ 2 * luxemburgNorm (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P :=
        mul_nonneg zero_le_two h1_nn
      have h1 := mul_le_mul_of_nonneg_left hnorm_lt.le h0_nn
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1_le zero_le_two)
        (div_nonneg hε.le (by positivity) : 0 ≤ ε / (4 * C₁))
      exact h1.trans h2
    have hbound : 2 * C₁ * (ε / (4 * C₁)) = ε / 2 := by
      field_simp [hC₁_pos.ne']; norm_num
    linarith

end RyffTheorem

end Papers.arxiv_2109_10612
