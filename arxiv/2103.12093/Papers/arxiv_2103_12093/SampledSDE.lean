module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Lassalle, "Contraction criteria for
   Brownian filtrations samplings", arXiv:2103.12093, https://arxiv.org/abs/2103.12093. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12093.ContractionCriterion
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.Instances.CantorSet
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Martingale.NullAugmentation

/-!
# Sampled Stochastic Differential Equations and Time-Scale Examples

This module formalizes Section 6 of Rémi Lassalle, *Contraction criteria for Brownian filtrations
samplings* (`arXiv:2103.12093`):

* Path truncation `truncPath` and the Doob–Dynkin factorization
  `eq_comp_truncPath_of_measurable` for `naturalFiltration`-measurable functionals.
* The drift Cameron–Martin operator `driftCM`, its adapted bounded shift `driftShift`, and the
  nonlinear integral drift operator `driftOperator` on `AdaptedL2Shift 𝕋 h𝕋`.
* **Corollary 6.1 (`sdecorollary`)**: existence of strong solutions `X = F(B)` to sampled SDEs
  `X_t = B_t + ∫_{[0, t)_𝕋} β_s(X) λ_Δ(ds)` with filtration coincidence `(𝒢_t^X) = (𝒢_t^B)`
  and measure equivalence `P.map X ~ μ_𝕋`.
* **Corollary 6.2 (`corollaire2`)**: strong existence and filtration generation for the backward
  jump sine drift `sinJumpDrift` (`a * sin(X_s - X_{ρ(s)})`) when `a ∈ (-1, 1)`.
* **Examples 6.3 and 6.4**: explicit integration formulas for infinite countable time scales
  (`example_countable_timeScale`) and `[0, 1]` (`example_unitInterval_timeScale`), Cantor-set
  sampling of standard Brownian motion (`example_cantor_sde`), and a non-vacuity witness
  (`cantor_sde_nonvacuity_witness`).

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Topology
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology unitInterval
open scoped RealInnerProductSpace

namespace Papers.arxiv_2103_12093

open scoped Papers.arxiv_2103_12093

/-! ### 1. Path Truncation and Drift Operator -/

/-- Continuous linear truncation `ω ↦ (u ↦ ω(min u t))` on `ZeroPathSpace 𝕋 h𝕋`. -/
noncomputable def truncPath (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) :
    ZeroPathSpace 𝕋 h𝕋 →L[ℝ] ZeroPathSpace 𝕋 h𝕋 :=
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  ZeroPath.precomp ⟨fun u ↦ min u t, continuous_id.min continuous_const⟩
    (min_eq_left (h𝕋.t0_le t))

/-- Definitional formula for `truncPath`. -/
theorem truncPath_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) :
    have : CompactSpace 𝕋 := h𝕋.compactSpace
    truncPath 𝕋 h𝕋 t =
      ZeroPath.precomp ⟨fun u ↦ min u t, continuous_id.min continuous_const⟩
        (min_eq_left (h𝕋.t0_le t)) := by
  rfl

/-- Pointwise evaluation formula for `truncPath`. -/
@[simp, grind =]
theorem truncPath_apply (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋)
    (ω : ZeroPathSpace 𝕋 h𝕋) (u : 𝕋) :
    (truncPath 𝕋 h𝕋 t ω : C(𝕋, ℝ)) u = (ω : C(𝕋, ℝ)) (min u t) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  exact ZeroPath.precomp_apply _ _ ω u

private lemma measurable_continuousMap_eval_iff {T Z : Type*} [TopologicalSpace T]
    [SecondCountableTopology T] [LocallyCompactSpace T] [mZ : MeasurableSpace Z]
    {g : Z → C(T, ℝ)} :
    Measurable[mZ] g ↔ ∀ t : T, Measurable[mZ] (fun z ↦ g z t) := by
  simpa using ContinuousMap.measurable_iff_eval_of_dense (g := g) dense_univ

/-- `truncPath 𝕋 h𝕋 t` is measurable from `naturalFiltration 𝕋 h𝕋 t` to the Borel σ-algebra. -/
theorem measurable_truncPath (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) :
    Measurable[naturalFiltration 𝕋 h𝕋 t, inferInstance] (truncPath 𝕋 h𝕋 t) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  refine Measurable.subtype_mk (m := naturalFiltration 𝕋 h𝕋 t) ?_
  rw [@measurable_continuousMap_eval_iff 𝕋 (ZeroPathSpace 𝕋 h𝕋) _ _ _
    (naturalFiltration 𝕋 h𝕋 t) _]
  intro u
  have h_adapt := Filtration.stronglyAdapted_natural
    (fun r ↦ (continuous_eval_zeroPath 𝕋 h𝕋 r).stronglyMeasurable) (min u t)
  rw [← naturalFiltration_def] at h_adapt
  convert h_adapt.measurable.mono ((naturalFiltration 𝕋 h𝕋).mono (min_le_right u t)) le_rfl
    using 1
  ext ω
  exact truncPath_apply 𝕋 h𝕋 t ω u

/-- Any `naturalFiltration 𝕋 h𝕋 t`-measurable real function factors through `truncPath 𝕋 h𝕋 t`. -/
theorem eq_comp_truncPath_of_measurable {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋} {t : 𝕋}
    {f : ZeroPathSpace 𝕋 h𝕋 → ℝ} (hf : Measurable[naturalFiltration 𝕋 h𝕋 t] f)
    (ω : ZeroPathSpace 𝕋 h𝕋) :
    f ω = f (truncPath 𝕋 h𝕋 t ω) := by
  let mInv : MeasurableSpace (ZeroPathSpace 𝕋 h𝕋) :=
    { MeasurableSet' := fun A ↦ ∀ η : ZeroPathSpace 𝕋 h𝕋, η ∈ A ↔ truncPath 𝕋 h𝕋 t η ∈ A
      measurableSet_empty := fun _ ↦ Iff.rfl
      measurableSet_compl := fun _ hs η ↦ not_congr (hs η)
      measurableSet_iUnion := fun _ hfA η ↦ by
        simp only [Set.mem_iUnion]
        exact exists_congr fun i ↦ hfA i η }
  have hle : naturalFiltration 𝕋 h𝕋 t ≤ mInv := by
    rw [naturalFiltration_def, Filtration.natural]
    refine iSup₂_le fun s hs ↦ ?_
    rintro A ⟨B, _, rfl⟩ η
    simp only [Set.mem_preimage, truncPath_apply, min_eq_left hs]
  have hmeas : Measurable[mInv] f := hf.mono hle le_rfl
  have hmem := hmeas (MeasurableSet.singleton (f ω)) ω
  have hleft : ω ∈ f ⁻¹' {f ω} := rfl
  exact (hmem.mp hleft).symm

private lemma memLp_drift_aux (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M) (ω : ZeroPathSpace 𝕋 h𝕋) :
    MemLp (fun s : 𝕋 ↦ β (s, ω)) 2 𝕋.deltaSubMeasure := by
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  obtain ⟨M, hM⟩ := hβ_bdd
  have hmeas : Measurable (fun s : 𝕋 ↦ β (s, ω)) :=
    hβ_meas.comp (measurable_id.prodMk measurable_const)
  exact MemLp.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun s ↦ hM (s, ω))

/-- Cameron–Martin element `s ↦ ∫_{[0, s)_𝕋} β_u(ω) λ_Δ(du)` induced by a bounded jointly Borel
measurable drift `β`. -/
noncomputable def driftCM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M) (ω : ZeroPathSpace 𝕋 h𝕋) :
    SampledCameronMartin 𝕋 h𝕋 :=
  ⟨(memLp_drift_aux 𝕋 h𝕋 β hβ_meas hβ_bdd ω).toLp _⟩

/-- `λ_Δ`-almost everywhere, the derivative of `driftCM` at `ω` agrees with `s ↦ β (s, ω)`. -/
theorem driftCM_deriv_ae (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M) (ω : ZeroPathSpace 𝕋 h𝕋) :
    ((driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd ω).deriv : 𝕋 → ℝ) =ᵐ[𝕋.deltaSubMeasure]
      fun s ↦ β (s, ω) :=
  MemLp.coeFn_toLp (memLp_drift_aux 𝕋 h𝕋 β hβ_meas hβ_bdd ω)

/-- Path evaluation formula for `driftCM`:
`(toZeroPath (driftCM ... ω)) t = ∫_{[0, t)_𝕋} β_s(ω)`. -/
theorem toZeroPath_driftCM_apply (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M) (ω : ZeroPathSpace 𝕋 h𝕋) (t : 𝕋) :
    (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd ω) : C(𝕋, ℝ)) t =
      ∫ s in Set.Ico h𝕋.t0 t, β (s, ω) ∂𝕋.deltaSubMeasure := by
  rw [SampledCameronMartin.toZeroPath_apply]
  exact setIntegral_congr_ae measurableSet_Ico
    ((driftCM_deriv_ae 𝕋 h𝕋 β hβ_meas hβ_bdd ω).mono fun s hs _ ↦ hs)

/-- At every right-scattered point `t : 𝕋`, `(driftCM ... ω)^Δ(t) = β (t, ω)`. -/
theorem derivAtRS_driftCM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M) (ω : ZeroPathSpace 𝕋 h𝕋)
    {t : 𝕋} (ht : 𝕋.IsRightScattered t.1) :
    (driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd ω).derivAtRS t = β (t, ω) :=
  (SampledCameronMartin.derivAtRS_eq_of_ae_eq (driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd ω)
    (driftCM_deriv_ae 𝕋 h𝕋 β hβ_meas hβ_bdd ω).symm ht).symm

/-- `driftCM` is strongly measurable from `ZeroPathSpace 𝕋 h𝕋` to `SampledCameronMartin 𝕋 h𝕋`. -/
theorem stronglyMeasurable_driftCM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M) :
    StronglyMeasurable (driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd) := by
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  let mH : MeasurableSpace (SampledCameronMartin 𝕋 h𝕋) := borel (SampledCameronMartin 𝕋 h𝕋)
  have hO : @OpensMeasurableSpace (SampledCameronMartin 𝕋 h𝕋) _ mH := ⟨le_rfl⟩
  refine @Measurable.stronglyMeasurable _ _ _ _ mH _ _ _ hO ?_
  obtain ⟨D, _, hD_dense⟩ := TopologicalSpace.exists_countable_dense (SampledCameronMartin 𝕋 h𝕋)
  let balls : Set (Set (SampledCameronMartin 𝕋 h𝕋)) :=
    {U | ∃ d ∈ D, ∃ q : ℚ, 0 < q ∧ U = Metric.ball d (q : ℝ)}
  have hbasis : TopologicalSpace.IsTopologicalBasis balls := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro U ⟨d, _, q, _, rfl⟩; exact Metric.isOpen_ball) ?_
    intro x U hxU hU_open
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε_pos)
    have hq_pos : (0 : ℝ) < (q : ℝ) := hq0
    have hx_clos : x ∈ closure D := hD_dense.closure_eq ▸ Set.mem_univ x
    obtain ⟨d, hdD, hxd⟩ := Metric.mem_closure_iff.mp hx_clos (q : ℝ) hq_pos
    refine ⟨Metric.ball d (q : ℝ), ⟨d, hdD, q, Rat.cast_pos.mp hq_pos, rfl⟩,
      by simpa [Metric.mem_ball, dist_comm] using hxd, fun y hy ↦ hball ?_⟩
    have hdy : dist y d < (q : ℝ) := hy
    have hdx : dist d x < (q : ℝ) := by simpa [dist_comm] using hxd
    exact (dist_triangle y d x).trans_lt (by linarith)
  change @Measurable _ _ _ mH _
  rw [show mH = MeasurableSpace.generateFrom balls from hbasis.borel_eq_generateFrom]
  refine @measurable_generateFrom _ _ _ balls _ ?_
  rintro U ⟨d, _, q, hq_pos, rfl⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq_pos
  have h_dist_sq : ∀ ω : ZeroPathSpace 𝕋 h𝕋,
      ‖driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd ω - d‖ ^ 2 =
        ∫ s : 𝕋, (β (s, ω) - d.deriv s) ^ 2 ∂𝕋.deltaSubMeasure := fun ω ↦ by
    rw [SampledCameronMartin.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    have hsub := Lp.coeFn_sub (driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd ω).deriv d.deriv
    filter_upwards [hsub, driftCM_deriv_ae 𝕋 h𝕋 β hβ_meas hβ_bdd ω] with s hsub_s hs
    rw [SampledCameronMartin.sub_deriv, hsub_s, Pi.sub_apply, hs]
  have hsm_int : StronglyMeasurable
      (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦
        ∫ s : 𝕋, (β (s, ω) - d.deriv s) ^ 2 ∂𝕋.deltaSubMeasure) := by
    have hm2 : Measurable (fun p : 𝕋 × ZeroPathSpace 𝕋 h𝕋 ↦ (d.deriv : 𝕋 → ℝ) p.1) :=
      (Lp.stronglyMeasurable d.deriv).measurable.comp measurable_fst
    exact StronglyMeasurable.integral_prod_left' (μ := 𝕋.deltaSubMeasure)
      ((hβ_meas.sub hm2).pow_const 2).stronglyMeasurable
  have hpre : driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd ⁻¹' Metric.ball d (q : ℝ) =
      (fun ω ↦ ∫ s : 𝕋, (β (s, ω) - d.deriv s) ^ 2 ∂𝕋.deltaSubMeasure) ⁻¹'
        Set.Iio ((q : ℝ) ^ 2) := by
    ext ω
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_Iio, ← h_dist_sq ω]
    exact ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
      fun h ↦ lt_of_pow_lt_pow_left₀ 2 hqR.le h⟩
  rw [hpre]
  exact hsm_int.measurable measurableSet_Iio

private lemma driftCM_norm_le (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β) {M : ℝ}
    (hM : ∀ p, |β p| ≤ M) (ω : ZeroPathSpace 𝕋 h𝕋) :
    ‖driftCM 𝕋 h𝕋 β hβ_meas ⟨M, hM⟩ ω‖ ≤ max M 0 := by
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  have hsq : ‖driftCM 𝕋 h𝕋 β hβ_meas ⟨M, hM⟩ ω‖ ^ 2 ≤ (max M 0) ^ 2 := by
    rw [SampledCameronMartin.norm_sq_eq_integral]
    have h_ae :
        (fun s : 𝕋 ↦ ((driftCM 𝕋 h𝕋 β hβ_meas ⟨M, hM⟩ ω).deriv s) ^ 2) =ᵐ[𝕋.deltaSubMeasure]
          fun s : 𝕋 ↦ (β (s, ω)) ^ 2 := by
      filter_upwards [driftCM_deriv_ae 𝕋 h𝕋 β hβ_meas ⟨M, hM⟩ ω] with s hs
      rw [hs]
    rw [integral_congr_ae h_ae]
    have hint : Integrable (fun s : 𝕋 ↦ (β (s, ω)) ^ 2) 𝕋.deltaSubMeasure := by
      refine Integrable.of_bound ?_ ((max M 0) ^ 2) (ae_of_all _ fun s ↦ ?_)
      · exact ((hβ_meas.comp (measurable_id.prodMk measurable_const)).pow_const
          2).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (β (s, ω))]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hM (s, ω)).trans (le_max_left M 0)) 2
    calc
      ∫ s : 𝕋, (β (s, ω)) ^ 2 ∂𝕋.deltaSubMeasure
        ≤ ∫ _ : 𝕋, (max M 0) ^ 2 ∂𝕋.deltaSubMeasure := by
          refine integral_mono hint (integrable_const _) fun s ↦ ?_
          rw [← sq_abs (β (s, ω))]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hM (s, ω)).trans (le_max_left M 0)) 2
      _ = (max M 0) ^ 2 := by simp [measureReal_def]
  exact le_of_sq_le_sq hsq (le_max_right M 0)

private lemma driftCM_memLp (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M) :
    MemLp (driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd) 2 (sampledWienerMeasure 𝕋 h𝕋) := by
  rcases hβ_bdd with ⟨M, hM⟩
  exact MemLp.of_bound (stronglyMeasurable_driftCM 𝕋 h𝕋 β hβ_meas ⟨M, hM⟩).aestronglyMeasurable
    (max M 0) (ae_of_all _ fun ω ↦ driftCM_norm_le 𝕋 h𝕋 β hβ_meas hM ω)

/-- Adapted bounded `L²` shift `ω ↦ driftCM ... ω` associated to a bounded jointly Borel
measurable adapted drift `β`. -/
noncomputable def driftShift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M)
    (hβ_adap : ∀ t : 𝕋, Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ β (t, ω))) :
    AdaptedL2Shift 𝕋 h𝕋 := by
  refine ⟨(driftCM_memLp 𝕋 h𝕋 β hβ_meas hβ_bdd).toLp _, ?_⟩
  let μ := sampledWienerMeasure 𝕋 h𝕋
  let f := driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd
  have hf_ae :
      ((driftCM_memLp 𝕋 h𝕋 β hβ_meas hβ_bdd).toLp f :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[μ] f :=
    MemLp.coeFn_toLp _
  rw [mem_adaptedL2Submodule_iff]
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have h_ind_eq : ∀ ω : ZeroPathSpace 𝕋 h𝕋,
        (∫ s in Set.Ico h𝕋.t0 t, β (s, ω) ∂𝕋.deltaSubMeasure) =
          (fun η ↦ ∫ s in Set.Ico h𝕋.t0 t, β (s, η) ∂𝕋.deltaSubMeasure)
            (truncPath 𝕋 h𝕋 t ω) := fun ω ↦ by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_
      exact eq_comp_truncPath_of_measurable
        ((hβ_adap s).mono ((naturalFiltration 𝕋 h𝕋).mono hs.2.le) le_rfl) ω
    have h_outer_meas :
        Measurable (fun η : ZeroPathSpace 𝕋 h𝕋 ↦
          ∫ s in Set.Ico h𝕋.t0 t, β (s, η) ∂𝕋.deltaSubMeasure) := by
      have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
      have hprod : StronglyMeasurable (fun p : 𝕋 × ZeroPathSpace 𝕋 h𝕋 ↦
          (Set.Ico h𝕋.t0 t).indicator (fun s ↦ β (s, p.2)) p.1) :=
        (hβ_meas.indicator (measurableSet_Ico.preimage measurable_fst)).stronglyMeasurable
      have hint := StronglyMeasurable.integral_prod_left' (μ := 𝕋.deltaSubMeasure) hprod
      have heq_outer :
          (fun η : ZeroPathSpace 𝕋 h𝕋 ↦
            ∫ s in Set.Ico h𝕋.t0 t, β (s, η) ∂𝕋.deltaSubMeasure) =
          fun η : ZeroPathSpace 𝕋 h𝕋 ↦
            ∫ s : 𝕋, (Set.Ico h𝕋.t0 t).indicator (fun s ↦ β (s, η)) s ∂𝕋.deltaSubMeasure := by
        funext η
        rw [integral_indicator measurableSet_Ico]
      rw [heq_outer]
      exact hint.measurable
    have h_nat : Measurable[naturalFiltration 𝕋 h𝕋 t]
        (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω) : C(𝕋, ℝ)) t) := by
      have heq :
          (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω) : C(𝕋, ℝ)) t) =
            (fun η ↦ ∫ s in Set.Ico h𝕋.t0 t, β (s, η) ∂𝕋.deltaSubMeasure) ∘
              truncPath 𝕋 h𝕋 t := by
        funext ω
        rw [toZeroPath_driftCM_apply, h_ind_eq ω, Function.comp_apply]
      rw [heq]
      exact h_outer_meas.comp (measurable_truncPath 𝕋 h𝕋 t)
    have h_comp :
        Measurable[completedFiltration 𝕋 h𝕋 μ t]
          (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω) : C(𝕋, ℝ)) t) :=
      h_nat.mono
        (by rw [completedFiltration_def]; exact (naturalFiltration 𝕋 h𝕋).le_nullAugment μ t)
        le_rfl
    rw [completedFiltration_def, Filtration.nullAugment_apply] at h_comp ⊢
    intro A hA
    obtain ⟨B, hB, hAB⟩ := h_comp hA
    refine ⟨B, hB, ?_⟩
    have hpre :
        (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋
            (((driftCM_memLp 𝕋 h𝕋 β hβ_meas hβ_bdd).toLp f :
              Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω) : C(𝕋, ℝ)) t) ⁻¹' A =ᵐ[μ]
          (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω) : C(𝕋, ℝ)) t) ⁻¹' A := by
      filter_upwards [hf_ae] with ω hω; simp only [Set.mem_preimage, hω]
    exact hpre.trans hAB
  · have h_comp :
        Measurable[completedFiltration 𝕋 h𝕋 μ t] (fun ω ↦ (f ω).derivAtRS t) := by
      have heq : (fun ω ↦ (f ω).derivAtRS t) = fun ω ↦ β (t, ω) :=
        funext fun ω ↦ derivAtRS_driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd ω ht
      rw [heq]
      exact (hβ_adap t).mono
        (by rw [completedFiltration_def]; exact (naturalFiltration 𝕋 h𝕋).le_nullAugment μ t)
        le_rfl
    rw [completedFiltration_def, Filtration.nullAugment_apply] at h_comp ⊢
    intro A hA
    obtain ⟨B, hB, hAB⟩ := h_comp hA
    refine ⟨B, hB, ?_⟩
    have hpre :
        (fun ω ↦ (((driftCM_memLp 𝕋 h𝕋 β hβ_meas hβ_bdd).toLp f :
            Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω).derivAtRS t) ⁻¹' A =ᵐ[μ]
          (fun ω ↦ (f ω).derivAtRS t) ⁻¹' A := by
      filter_upwards [hf_ae] with ω hω; simp only [Set.mem_preimage, hω]
    exact hpre.trans hAB

/-- Almost-everywhere representative of `driftShift`. -/
theorem driftShift_ae_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M)
    (hβ_adap : ∀ t : 𝕋, Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ β (t, ω))) :
    ((driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd :=
  MemLp.coeFn_toLp (driftCM_memLp 𝕋 h𝕋 β hβ_meas hβ_bdd)

/-- `driftShift` is an element of `L∞_a(μ_𝕋, H_𝕋)`. -/
theorem isBoundedAdaptedShift_driftShift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M)
    (hβ_adap : ∀ t : 𝕋, Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ β (t, ω))) :
    IsBoundedAdaptedShift (driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap) := by
  rcases hβ_bdd with ⟨M, hM⟩
  refine (isBoundedAdaptedShift_iff _).mpr ⟨max M 0 + 1, by positivity, ?_⟩
  filter_upwards [driftShift_ae_eq 𝕋 h𝕋 β hβ_meas ⟨M, hM⟩ hβ_adap] with ω hω
  rw [hω]
  exact (driftCM_norm_le 𝕋 h𝕋 β hβ_meas hM ω).trans_lt (lt_add_one (max M 0))

/-- The drift operator `h ↦ ∫_{[0, ·)_𝕋} β_s ∘ τ_h λ_Δ(ds)` on `AdaptedL2Shift 𝕋 h𝕋`. -/
noncomputable def driftOperator (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M)
    (hβ_adap : ∀ t : 𝕋, Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ β (t, ω)))
    (h : AdaptedL2Shift 𝕋 h𝕋) : AdaptedL2Shift 𝕋 h𝕋 :=
  pullbackShift 𝕋 h𝕋 (driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap)
    (isBoundedAdaptedShift_driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap) h

/-- Definitional formula for `driftOperator`. -/
theorem driftOperator_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M)
    (hβ_adap : ∀ t : 𝕋, Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ β (t, ω))) :
    driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap =
      pullbackShift 𝕋 h𝕋 (driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap)
        (isBoundedAdaptedShift_driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap) := by
  rfl

/-- Pointwise application formula for `driftOperator`. -/
@[simp, grind =]
theorem driftOperator_apply (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M)
    (hβ_adap : ∀ t : 𝕋, Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ β (t, ω)))
    (h : AdaptedL2Shift 𝕋 h𝕋) :
    driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h =
      pullbackShift 𝕋 h𝕋 (driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap)
        (isBoundedAdaptedShift_driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap) h := by
  rfl

/-- Almost-everywhere representative of `driftOperator 𝕋 h𝕋 β ... h` in `H_𝕋`. -/
theorem driftOperator_ae_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M)
    (hβ_adap : ∀ t : 𝕋, Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ β (t, ω)))
    (h : AdaptedL2Shift 𝕋 h𝕋) :
    ((driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      fun ω ↦ driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd (shiftTransport 𝕋 h𝕋 h ω) :=
  (pullbackShift_congr_ae 𝕋 h𝕋 (driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap)
    (isBoundedAdaptedShift_driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap) h
    (driftShift_ae_eq 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap).symm Filter.EventuallyEq.rfl).symm

/-! ### 2. Corollary 6.1 (`sdecorollary`) -/

private lemma norm_sq_shift_eq_integral (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (g : AdaptedL2Shift 𝕋 h𝕋) :
    ‖g‖ ^ 2 = ∫ ω, ‖((g : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω)‖ ^ 2
      ∂sampledWienerMeasure 𝕋 h𝕋 := by
  let gLp : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋) := g
  have hnorm : ‖g‖ = ‖gLp‖ := rfl
  rw [hnorm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_self_eq_norm_sq _)

private lemma norm_sq_driftCM_sub_driftCM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M) (x y : ZeroPathSpace 𝕋 h𝕋) :
    ‖driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd x - driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd y‖ ^ 2 =
      ∫ s : 𝕋, (β (s, x) - β (s, y)) ^ 2 ∂𝕋.deltaSubMeasure := by
  rw [SampledCameronMartin.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  have hsub := Lp.coeFn_sub
    (driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd x).deriv (driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd y).deriv
  filter_upwards [hsub, driftCM_deriv_ae 𝕋 h𝕋 β hβ_meas hβ_bdd x,
    driftCM_deriv_ae 𝕋 h𝕋 β hβ_meas hβ_bdd y] with s hs hx hy
  rw [SampledCameronMartin.sub_deriv, hs, Pi.sub_apply, hx, hy]

private lemma norm_sq_driftCM_sub_cm (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M) (x : ZeroPathSpace 𝕋 h𝕋)
    (z : SampledCameronMartin 𝕋 h𝕋) :
    ‖driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd x - z‖ ^ 2 =
      ∫ s : 𝕋, (z.deriv s - β (s, x)) ^ 2 ∂𝕋.deltaSubMeasure := by
  rw [SampledCameronMartin.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  have hsub := Lp.coeFn_sub (driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd x).deriv z.deriv
  filter_upwards [hsub, driftCM_deriv_ae 𝕋 h𝕋 β hβ_meas hβ_bdd x] with s hs hx
  rw [SampledCameronMartin.sub_deriv, hs, Pi.sub_apply, hx]
  ring

private lemma adaptedShift_neg_ae {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    (((-u : AdaptedL2Shift 𝕋 h𝕋) :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      fun ω ↦ -(u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω := by
  filter_upwards [Lp.coeFn_neg
    (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))] with ω hn
  rw [Submodule.coe_neg, hn, Pi.neg_apply]

private lemma adaptedShift_sub_ae {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    (u v : AdaptedL2Shift 𝕋 h𝕋) :
    (((u - v : AdaptedL2Shift 𝕋 h𝕋) :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      fun ω ↦ (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω -
        (v : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω := by
  filter_upwards [Lp.coeFn_sub (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))
    (v : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))] with ω hs
  rw [Submodule.coe_sub, hs, Pi.sub_apply]

private lemma isBoundedAdaptedShift_neg_shift {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {u : AdaptedL2Shift 𝕋 h𝕋} (hu : IsBoundedAdaptedShift u) :
    IsBoundedAdaptedShift (-u) := by
  obtain ⟨c, hc, hbdd⟩ := (isBoundedAdaptedShift_iff u).mp hu
  refine (isBoundedAdaptedShift_iff (-u)).mpr ⟨c, hc, ?_⟩
  filter_upwards [hbdd, adaptedShift_neg_ae u] with ω hω hn
  rwa [hn, norm_neg]

private lemma pullbackShift_neg_driftShift_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M)
    (hβ_adap : ∀ t : 𝕋, Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ β (t, ω)))
    (hθ : IsBoundedAdaptedShift (-driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap))
    (h : AdaptedL2Shift 𝕋 h𝕋) :
    pullbackShift 𝕋 h𝕋 (-driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap) hθ h =
      -driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h := by
  ext1; refine Lp.ext ?_
  let μ := sampledWienerMeasure 𝕋 h𝕋
  let ψ := driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap
  have h1 : ((-ψ : AdaptedL2Shift 𝕋 h𝕋) : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) =ᵐ[μ]
      fun ω ↦ -shiftRep 𝕋 h𝕋 ψ ω := by
    filter_upwards [adaptedShift_neg_ae ψ, shiftRep_ae_eq 𝕋 h𝕋 ψ] with ω hn hs
    rw [hn, hs]
  have h_pull := (quasiMeasurePreserving_shiftTransport 𝕋 h𝕋 h).ae_eq_comp
    ((shiftRep_ae_eq 𝕋 h𝕋 (-ψ)).trans h1)
  have h_neg_op :
      (((-driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h : AdaptedL2Shift 𝕋 h𝕋) :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[μ]
        fun ω ↦ -shiftRep 𝕋 h𝕋 ψ (shiftTransport 𝕋 h𝕋 h ω) := by
    filter_upwards [adaptedShift_neg_ae (driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h),
      pullbackShift_ae_eq 𝕋 h𝕋 ψ
        (isBoundedAdaptedShift_driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap) h] with ω hn hp
    rw [hn, driftOperator_apply, hp]
  filter_upwards [pullbackShift_ae_eq 𝕋 h𝕋 (-ψ) hθ h, h_pull, h_neg_op] with ω ha hb hc
  exact ha.trans (hb.trans hc.symm)

private lemma measurableSet_of_ae_eq_filtration {ι : Type*} [Preorder ι] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (𝒜 : Filtration ι mΩ)
    (h𝒜_comp : ∀ t : ι, ∀ s : Set Ω, P s = 0 → MeasurableSet[𝒜 t] s)
    (t : ι) {A B : Set Ω} (hB : MeasurableSet[𝒜 t] B) (hAB : A =ᵐ[P] B) :
    MeasurableSet[𝒜 t] A := by
  have h1 : P (A \ B) = 0 :=
    measure_mono_null (fun _ ⟨hA, hnB⟩ ↦ by simp [hA, hnB]) (ae_iff.mp hAB)
  have h2 : P (B \ A) = 0 :=
    measure_mono_null (fun _ ⟨hB', hnA⟩ ↦ by simp [hB', hnA]) (ae_iff.mp hAB)
  have hA_eq : A = (B ∪ (A \ B)) \ (B \ A) := by
    ext ω; by_cases h1' : ω ∈ A <;> by_cases h2' : ω ∈ B <;> simp [h1', h2']
  rw [hA_eq]
  exact (hB.union (h𝒜_comp t _ h1)).diff (h𝒜_comp t _ h2)

private lemma adapted_of_completedFiltration_ae_eq {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (𝒜 : Filtration 𝕋 mΩ)
    (h𝒜_comp : ∀ t : 𝕋, ∀ s : Set Ω, P s = 0 → MeasurableSet[𝒜 t] s)
    {B : Ω → ZeroPathSpace 𝕋 h𝕋} (hB_meas : Measurable B)
    (hB_adap : ∀ t : 𝕋, Measurable[𝒜 t] (fun ω ↦ (B ω : C(𝕋, ℝ)) t))
    (hB_map : P.map B = sampledWienerMeasure 𝕋 h𝕋)
    {F : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋}
    (hF_filt : ∀ t : 𝕋, @Measurable _ _
      (completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t) (naturalFiltration 𝕋 h𝕋 t) F)
    {X : Ω → ZeroPathSpace 𝕋 h𝕋} (hXF : ∀ᵐ ω ∂P, X ω = F (B ω)) (t : 𝕋) :
    Measurable[𝒜 t] (fun ω ↦ (X ω : C(𝕋, ℝ)) t) := by
  let μ := sampledWienerMeasure 𝕋 h𝕋
  have hB_nat : Measurable[𝒜 t, naturalFiltration 𝕋 h𝕋 t] B := by
    rw [measurable_iff_comap_le, naturalFiltration_def, Filtration.natural]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun s hs ↦ ?_
    rw [← measurable_iff_comap_le]
    exact (hB_adap s).mono (𝒜.mono hs) le_rfl
  have h_eval_nat : Measurable[naturalFiltration 𝕋 h𝕋 t, inferInstance]
      (fun η : ZeroPathSpace 𝕋 h𝕋 ↦ (η : C(𝕋, ℝ)) t) := by
    have h_adapt := Filtration.stronglyAdapted_natural
      (fun r ↦ (continuous_eval_zeroPath 𝕋 h𝕋 r).stronglyMeasurable) t
    rw [← naturalFiltration_def] at h_adapt
    exact h_adapt.measurable
  have hFB_meas : Measurable[𝒜 t] (fun ω ↦ (F (B ω) : C(𝕋, ℝ)) t) := by
    intro E hE
    have hFE_comp : MeasurableSet[completedFiltration 𝕋 h𝕋 μ t]
        ((fun η ↦ (F η : C(𝕋, ℝ)) t) ⁻¹' E) :=
      (h_eval_nat.comp (hF_filt t)) hE
    rw [completedFiltration_def, Filtration.measurableSet_nullAugment_iff] at hFE_comp
    obtain ⟨C, hC, hEC⟩ := hFE_comp
    have hB_qmp : QuasiMeasurePreserving B P μ := ⟨hB_meas.aemeasurable, by rw [hB_map]⟩
    exact measurableSet_of_ae_eq_filtration 𝒜 h𝒜_comp t (hB_nat hC)
      (hB_qmp.preimage_ae_eq hEC)
  intro E hE
  have hpre : (fun ω ↦ (X ω : C(𝕋, ℝ)) t) ⁻¹' E =ᵐ[P]
      (fun ω ↦ (F (B ω) : C(𝕋, ℝ)) t) ⁻¹' E := by
    filter_upwards [hXF] with ω hω; simp only [Set.mem_preimage, hω]
  exact measurableSet_of_ae_eq_filtration 𝒜 h𝒜_comp t (hFB_meas hE) hpre

private lemma natural_comap_eq {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋} {Ω : Type*}
    [MeasurableSpace Ω] (Y : Ω → ZeroPathSpace 𝕋 h𝕋) (hY : Measurable Y) (t : 𝕋) :
    Filtration.natural (fun s ω ↦ (Y ω : C(𝕋, ℝ)) s)
        (fun s ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 s).measurable.comp hY).stronglyMeasurable) t =
      (naturalFiltration 𝕋 h𝕋 t).comap Y := by
  rw [naturalFiltration_def, Filtration.natural, Filtration.natural, MeasurableSpace.comap_iSup]
  refine iSup_congr fun s ↦ ?_
  rw [MeasurableSpace.comap_iSup]
  exact iSup_congr fun _ ↦ by rw [MeasurableSpace.comap_comp]; rfl

private lemma processFiltration_eq_of_inverse_transport {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X B : Ω → ZeroPathSpace 𝕋 h𝕋} (hX_meas : Measurable X) (hB_meas : Measurable B)
    (hB_map : P.map B = sampledWienerMeasure 𝕋 h𝕋)
    {F T : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋}
    (hF_qmp : QuasiMeasurePreserving F (sampledWienerMeasure 𝕋 h𝕋) (sampledWienerMeasure 𝕋 h𝕋))
    (hF_filt : ∀ t : 𝕋, @Measurable _ _
      (completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t) (naturalFiltration 𝕋 h𝕋 t) F)
    (hT_filt : ∀ t : 𝕋, @Measurable _ _
      (completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t) (naturalFiltration 𝕋 h𝕋 t) T)
    (hXB : ∀ᵐ ω ∂P, X ω = F (B ω))
    (hTF_ae : (fun η ↦ T (F η)) =ᵐ[sampledWienerMeasure 𝕋 h𝕋] id) (t : 𝕋) :
    processFiltration 𝕋 h𝕋 X hX_meas P t = processFiltration 𝕋 h𝕋 B hB_meas P t := by
  let μ := sampledWienerMeasure 𝕋 h𝕋
  let ℱX := Filtration.natural (fun s ω ↦ (X ω : C(𝕋, ℝ)) s)
    (fun s ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 s).measurable.comp hX_meas).stronglyMeasurable)
  let ℱB := Filtration.natural (fun s ω ↦ (B ω : C(𝕋, ℝ)) s)
    (fun s ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 s).measurable.comp hB_meas).stronglyMeasurable)
  have hnat_X : ℱX t = (naturalFiltration 𝕋 h𝕋 t).comap X := natural_comap_eq X hX_meas t
  have hnat_B : ℱB t = (naturalFiltration 𝕋 h𝕋 t).comap B := natural_comap_eq B hB_meas t
  have hB_qmp : QuasiMeasurePreserving B P μ := ⟨hB_meas.aemeasurable, by rw [hB_map]⟩
  have hTX_ae : ∀ᵐ ω ∂P, T (X ω) = B ω := by
    filter_upwards [hXB, hB_qmp.ae hTF_ae] with ω h1 h2; rw [h1, h2, id_eq]
  apply le_antisymm
  · rw [processFiltration_def, processFiltration_def]
    intro A hA
    obtain ⟨U, hU, hAU⟩ := (Filtration.measurableSet_nullAugment_iff ℱX P t A).mp hA
    rw [hnat_X] at hU; rcases hU with ⟨C, hC, rfl⟩
    have hFC : MeasurableSet[completedFiltration 𝕋 h𝕋 μ t] (F ⁻¹' C) := hF_filt t hC
    rw [completedFiltration_def, Filtration.measurableSet_nullAugment_iff] at hFC
    obtain ⟨D, hD, hFD⟩ := hFC
    have h1 : (X ⁻¹' C) =ᵐ[P] B ⁻¹' (F ⁻¹' C) := by
      filter_upwards [hXB] with ω hω; simp only [Set.mem_preimage, hω]
    exact (Filtration.measurableSet_nullAugment_iff ℱB P t A).mpr
      ⟨B ⁻¹' D, hnat_B ▸ ⟨D, hD, rfl⟩, hAU.trans (h1.trans (hB_qmp.preimage_ae_eq hFD))⟩
  · rw [processFiltration_def, processFiltration_def]
    intro A hA
    obtain ⟨U, hU, hAU⟩ := (Filtration.measurableSet_nullAugment_iff ℱB P t A).mp hA
    rw [hnat_B] at hU; rcases hU with ⟨C, hC, rfl⟩
    have hTC : MeasurableSet[completedFiltration 𝕋 h𝕋 μ t] (T ⁻¹' C) := hT_filt t hC
    rw [completedFiltration_def, Filtration.measurableSet_nullAugment_iff] at hTC
    obtain ⟨D, hD, hTD⟩ := hTC
    have h1 : (B ⁻¹' C) =ᵐ[P] B ⁻¹' (F ⁻¹' (T ⁻¹' C)) := by
      filter_upwards [hXB, hTX_ae] with ω h1 h2; simp only [Set.mem_preimage, ← h1, h2]
    have h3 : B ⁻¹' (F ⁻¹' D) =ᵐ[P] X ⁻¹' D := by
      filter_upwards [hXB] with ω hω; simp only [Set.mem_preimage, ← hω]
    exact (Filtration.measurableSet_nullAugment_iff ℱX P t A).mpr
      ⟨X ⁻¹' D, hnat_X ▸ ⟨D, hD, rfl⟩,
        hAU.trans (h1.trans ((hB_qmp.preimage_ae_eq (hF_qmp.preimage_ae_eq hTD)).trans h3))⟩

/-- **Corollary 6.1 (`sdecorollary`)**: strong existence, adaptedness, filtration coincidence
`(𝒢_t^X) = (𝒢_t^B)`, and law equivalence `P.map X ~ μ_𝕋` for a sampled stochastic differential
equation `X_t = B_t + ∫_{[0, t)_𝕋} β_s(X) λ_Δ(ds)` under continuity and Clarke-style integral
contraction of the drift operator. -/
theorem sdecorollary (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (β : 𝕋 × ZeroPathSpace 𝕋 h𝕋 → ℝ) (hβ_meas : Measurable β)
    (hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M)
    (hβ_adap : ∀ t : 𝕋, Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ β (t, ω)))
    (hcont : Continuous (driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap))
    (hcontract : ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ h : AdaptedL2Shift 𝕋 h𝕋,
      ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        let hε := (1 - ε) • h + ε • driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h
        ∫ ω, ∫ s : 𝕋,
          (β (s, ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 hε ω)) -
            β (s, ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 h ω))) ^ 2
          ∂𝕋.deltaSubMeasure ∂sampledWienerMeasure 𝕋 h𝕋 ≤
        K * ε ^ 2 * ∫ ω, ∫ s : 𝕋,
          (((h : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω).deriv s -
            β (s, ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 h ω))) ^ 2
          ∂𝕋.deltaSubMeasure ∂sampledWienerMeasure 𝕋 h𝕋)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒜 : Filtration 𝕋 mΩ)
    (h𝒜_comp : ∀ t : 𝕋, ∀ s : Set Ω, P s = 0 → MeasurableSet[𝒜 t] s)
    {B : Ω → ZeroPathSpace 𝕋 h𝕋} (hB : IsSampledBrownianMotion 𝕋 h𝕋 P 𝒜 B) :
    ∃ (X : Ω → ZeroPathSpace 𝕋 h𝕋) (F : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋)
      (hX_meas : Measurable X),
        Measurable F ∧
        (∀ t : 𝕋, Measurable[𝒜 t] (fun ω ↦ (X ω : C(𝕋, ℝ)) t)) ∧
        (∀ᵐ ω ∂P, ∀ t : 𝕋,
          (X ω : C(𝕋, ℝ)) t = (B ω : C(𝕋, ℝ)) t +
            ∫ s in Set.Ico h𝕋.t0 t, β (s, X ω) ∂𝕋.deltaSubMeasure) ∧
        (∀ t : 𝕋, ∀ A : Set (ZeroPathSpace 𝕋 h𝕋),
          MeasurableSet[naturalFiltration 𝕋 h𝕋 t] A →
            MeasurableSet[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t] (F ⁻¹' A)) ∧
        (∀ᵐ ω ∂P, X ω = F (B ω)) ∧
        (∀ t : 𝕋, processFiltration 𝕋 h𝕋 X hX_meas P t =
          processFiltration 𝕋 h𝕋 B ((isSampledBrownianMotion_iff 𝕋 h𝕋 P 𝒜 B).mp hB).1 P t) ∧
        (P.map X ≪ sampledWienerMeasure 𝕋 h𝕋 ∧ sampledWienerMeasure 𝕋 h𝕋 ≪ P.map X) ∧
        P.map B = sampledWienerMeasure 𝕋 h𝕋 := by
  let μ := sampledWienerMeasure 𝕋 h𝕋
  let ψ := driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap
  let θ := -ψ
  have hθ : IsBoundedAdaptedShift θ :=
    isBoundedAdaptedShift_neg_shift (isBoundedAdaptedShift_driftShift 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap)
  have hκ_eq : kappaMap 𝕋 h𝕋 θ hθ =
      fun h ↦ -h + driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h := by
    funext h
    rw [kappaMap_apply, pullbackShift_neg_driftShift_eq 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap hθ h]
    abel
  have hκ_cont : Continuous (kappaMap 𝕋 h𝕋 θ hθ) := by
    rw [hκ_eq]
    exact continuous_id.neg.add hcont
  have hκ_contract : ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ h : AdaptedL2Shift 𝕋 h𝕋,
      ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        ∫ ω, ‖((pullbackShift 𝕋 h𝕋 θ hθ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) -
          pullbackShift 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω‖ ^ 2 ∂μ ≤
        K * ε ^ 2 * ∫ ω, ‖((kappaMap 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω‖ ^ 2 ∂μ := by
    obtain ⟨K, hK, hdir⟩ := hcontract
    refine ⟨K, hK, fun h ↦ ?_⟩
    obtain ⟨ε, hε, hineq⟩ := hdir h
    refine ⟨ε, hε, ?_⟩
    let hε := (1 - ε) • h + ε • driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h
    have hhε_eq : h + ε • kappaMap 𝕋 h𝕋 θ hθ h = hε := by
      rw [hκ_eq]; dsimp only [hε]; module
    have h_lhs_eq :
        ∫ ω, ‖((pullbackShift 𝕋 h𝕋 θ hθ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) -
            pullbackShift 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
            Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω‖ ^ 2 ∂μ =
          ∫ ω, ∫ s : 𝕋,
            (β (s, ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 hε ω)) -
              β (s, ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 h ω))) ^ 2
            ∂𝕋.deltaSubMeasure ∂μ := by
      rw [hhε_eq, pullbackShift_neg_driftShift_eq, pullbackShift_neg_driftShift_eq]
      refine integral_congr_ae ?_
      filter_upwards [adaptedShift_sub_ae (-driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap hε)
          (-driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h),
        adaptedShift_neg_ae (driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap hε),
        adaptedShift_neg_ae (driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h),
        driftOperator_ae_eq 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap hε,
        driftOperator_ae_eq 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h] with ω hs hn1 hn2 ha1 ha2
      have hω :
          ((-driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap hε -
            -driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h : AdaptedL2Shift 𝕋 h𝕋) :
            Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω =
            driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd (shiftTransport 𝕋 h𝕋 h ω) -
              driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd (shiftTransport 𝕋 h𝕋 hε ω) := by
        rw [hs, hn1, hn2, ha1, ha2]; abel
      rw [hω, norm_sq_driftCM_sub_driftCM]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp only [shiftTransport_apply]; ring
    have h_rhs_eq :
        ∫ ω, ‖((kappaMap 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
            Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω‖ ^ 2 ∂μ =
          ∫ ω, ∫ s : 𝕋,
            (((h : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω).deriv s -
              β (s, ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 h ω))) ^ 2
            ∂𝕋.deltaSubMeasure ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [adaptedShift_sub_ae (driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h) h,
        driftOperator_ae_eq 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h] with ω hs ha
      have hk_eq : kappaMap 𝕋 h𝕋 θ hθ h = driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h - h := by
        rw [hκ_eq]; abel
      rw [hk_eq, hs, ha, norm_sq_driftCM_sub_cm, shiftTransport_apply]
    rw [h_lhs_eq, h_rhs_eq]
    exact hineq
  obtain ⟨u, _, _, ⟨hν_ac, hμ_ac⟩, hTF_ae, _, _, _, _, _⟩ :=
    exists_fixedPoint_transport_of_pullbackShift_contraction 𝕋 h𝕋 θ hθ hκ_cont hκ_contract
  obtain ⟨hB_meas, hB_adap, _⟩ := (isSampledBrownianMotion_iff 𝕋 h𝕋 P 𝒜 B).mp hB
  let T := shiftTransport 𝕋 h𝕋 θ
  let F := shiftTransport 𝕋 h𝕋 u
  let X := F ∘ B
  have hF_meas : Measurable F := measurable_shiftTransport 𝕋 h𝕋 u
  have hX_meas : Measurable X := hF_meas.comp hB_meas
  have hB_map : P.map B = μ := map_eq_sampledWienerMeasure_of_isSampledBrownianMotion 𝕋 h𝕋 hB
  have hB_qmp : QuasiMeasurePreserving B P μ := ⟨hB_meas.aemeasurable, by rw [hB_map]⟩
  have hF_qmp : QuasiMeasurePreserving F μ μ := quasiMeasurePreserving_shiftTransport 𝕋 h𝕋 u
  have hF_filt := measurable_shiftTransport_completedFiltration 𝕋 h𝕋 u
  have hT_filt := measurable_shiftTransport_completedFiltration 𝕋 h𝕋 θ
  have hX_adap : ∀ t : 𝕋, Measurable[𝒜 t] (fun ω ↦ (X ω : C(𝕋, ℝ)) t) :=
    fun t ↦ adapted_of_completedFiltration_ae_eq 𝒜 h𝒜_comp hB_meas hB_adap hB_map hF_filt
      (ae_of_all _ fun _ ↦ rfl) t
  have hSDE_F : ∀ᵐ η ∂μ, ∀ t : 𝕋,
      (F η : C(𝕋, ℝ)) t = (η : C(𝕋, ℝ)) t +
        ∫ s in Set.Ico h𝕋.t0 t, β (s, F η) ∂𝕋.deltaSubMeasure := by
    have hθ_rep : shiftRep 𝕋 h𝕋 θ =ᵐ[μ] fun y ↦ -driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd y := by
      have h1 :
          ((θ : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) :
            ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[μ]
            fun y ↦ -driftCM 𝕋 h𝕋 β hβ_meas hβ_bdd y := by
        filter_upwards [adaptedShift_neg_ae ψ,
          driftShift_ae_eq 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap] with y hn hd
        rw [hn, hd]
      exact (shiftRep_ae_eq 𝕋 h𝕋 θ).trans h1
    filter_upwards [hTF_ae, hF_qmp.ae hθ_rep] with η h1 h2 t
    have h1t : (T (F η) : C(𝕋, ℝ)) t = (η : C(𝕋, ℝ)) t := by
      dsimp only [T, F]; rw [h1, id_eq]
    have hT_eval : (T (F η) : C(𝕋, ℝ)) t = (F η : C(𝕋, ℝ)) t -
        ∫ s in Set.Ico h𝕋.t0 t, β (s, F η) ∂𝕋.deltaSubMeasure := by
      simp only [T, shiftTransport_apply, h2, map_neg, Submodule.coe_add, Submodule.coe_neg,
        ContinuousMap.add_apply, ContinuousMap.neg_apply, toZeroPath_driftCM_apply]
      ring
    linarith
  have hSDE : ∀ᵐ ω ∂P, ∀ t : 𝕋,
      (X ω : C(𝕋, ℝ)) t = (B ω : C(𝕋, ℝ)) t +
        ∫ s in Set.Ico h𝕋.t0 t, β (s, X ω) ∂𝕋.deltaSubMeasure :=
    hB_qmp.ae hSDE_F
  have hfilt : ∀ t : 𝕋, processFiltration 𝕋 h𝕋 X hX_meas P t =
      processFiltration 𝕋 h𝕋 B hB_meas P t :=
    fun t ↦ processFiltration_eq_of_inverse_transport hX_meas hB_meas hB_map hF_qmp hF_filt hT_filt
      (ae_of_all _ fun _ ↦ rfl) hTF_ae t
  have hX_map : P.map X = μ.map F := by
    change P.map (F ∘ B) = μ.map F
    rw [← Measure.map_map hF_meas hB_meas, hB_map]
  refine ⟨X, F, hX_meas, hF_meas, hX_adap, hSDE, fun t A hA ↦ hF_filt t hA,
    ae_of_all _ fun _ ↦ rfl, hfilt, ?_, hB_map⟩
  rw [hX_map]
  exact ⟨hν_ac, hμ_ac⟩

/-! ### 3. Corollary 6.2 (`corollaire2`) -/

/-- The backward-jump sine drift `β_t(ω) = a * sin(ω(t) - ω(ρ(t)))` on `𝕋 × ZeroPathSpace 𝕋 h𝕋`
(Equation `(exo1M)`). -/
noncomputable def sinJumpDrift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (a : ℝ)
    (p : 𝕋 × ZeroPathSpace 𝕋 h𝕋) : ℝ :=
  a * Real.sin ((p.2 : C(𝕋, ℝ)) p.1 - (p.2 : C(𝕋, ℝ)) ⟨𝕋.rho p.1.1, h𝕋.rho_mem p.1.2⟩)

/-- Definitional formula for `sinJumpDrift`. -/
theorem sinJumpDrift_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (a : ℝ) :
    sinJumpDrift 𝕋 h𝕋 a = fun p : 𝕋 × ZeroPathSpace 𝕋 h𝕋 ↦
      a * Real.sin ((p.2 : C(𝕋, ℝ)) p.1 - (p.2 : C(𝕋, ℝ)) ⟨𝕋.rho p.1.1, h𝕋.rho_mem p.1.2⟩) := by
  rfl

/-- Pointwise application formula for `sinJumpDrift`. -/
@[simp, grind =]
theorem sinJumpDrift_apply (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (a : ℝ)
    (p : 𝕋 × ZeroPathSpace 𝕋 h𝕋) :
    sinJumpDrift 𝕋 h𝕋 a p =
      a * Real.sin ((p.2 : C(𝕋, ℝ)) p.1 - (p.2 : C(𝕋, ℝ)) ⟨𝕋.rho p.1.1, h𝕋.rho_mem p.1.2⟩) := by
  rfl

/-- `sinJumpDrift 𝕋 h𝕋 a` is jointly Borel measurable on `𝕋 × ZeroPathSpace 𝕋 h𝕋`. -/
theorem measurable_sinJumpDrift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (a : ℝ) :
    Measurable (sinJumpDrift 𝕋 h𝕋 a) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  have heval_cont : Continuous (fun p : 𝕋 × ZeroPathSpace 𝕋 h𝕋 ↦ (p.2 : C(𝕋, ℝ)) p.1) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have hrho_meas : Measurable (fun s : 𝕋 ↦ (⟨𝕋.rho s.1, h𝕋.rho_mem s.2⟩ : 𝕋)) :=
    (𝕋.measurable_rho.comp continuous_subtype_val.measurable).subtype_mk
  have hm1 : Measurable (fun p : 𝕋 × ZeroPathSpace 𝕋 h𝕋 ↦ (p.2 : C(𝕋, ℝ)) p.1) :=
    heval_cont.measurable
  have hm2 : Measurable (fun p : 𝕋 × ZeroPathSpace 𝕋 h𝕋 ↦
      (p.2 : C(𝕋, ℝ)) ⟨𝕋.rho p.1.1, h𝕋.rho_mem p.1.2⟩) :=
    heval_cont.measurable.comp ((hrho_meas.comp measurable_fst).prodMk measurable_snd)
  exact measurable_const.mul (Real.continuous_sin.measurable.comp (hm1.sub hm2))

/-- Uniform bound `|sinJumpDrift 𝕋 h𝕋 a p| ≤ |a|`. -/
theorem abs_sinJumpDrift_le (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (a : ℝ)
    (p : 𝕋 × ZeroPathSpace 𝕋 h𝕋) :
    |sinJumpDrift 𝕋 h𝕋 a p| ≤ |a| := by
  rw [sinJumpDrift_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one _)

/-- At each `t : 𝕋`, `ω ↦ sinJumpDrift 𝕋 h𝕋 a (t, ω)` is `naturalFiltration 𝕋 h𝕋 t`-measurable. -/
theorem measurable_sinJumpDrift_naturalFiltration (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (a : ℝ) (t : 𝕋) :
    Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω ↦ sinJumpDrift 𝕋 h𝕋 a (t, ω)) := by
  have h_eval : ∀ s : 𝕋, s ≤ t →
      Measurable[naturalFiltration 𝕋 h𝕋 t] (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) s) := by
    intro s hst
    have h_adapt := Filtration.stronglyAdapted_natural
      (fun r ↦ (continuous_eval_zeroPath 𝕋 h𝕋 r).stronglyMeasurable) s
    rw [← naturalFiltration_def] at h_adapt
    exact h_adapt.measurable.mono ((naturalFiltration 𝕋 h𝕋).mono hst) le_rfl
  exact measurable_const.mul (Real.continuous_sin.measurable.comp
    ((h_eval t le_rfl).sub (h_eval ⟨𝕋.rho t.1, h𝕋.rho_mem t.2⟩ (𝕋.rho_le t.1))))

private lemma lipschitz_driftOperator_sinJumpDrift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (a : ℝ) :
    let β := sinJumpDrift 𝕋 h𝕋 a
    let op := driftOperator 𝕋 h𝕋 β (measurable_sinJumpDrift 𝕋 h𝕋 a)
      ⟨|a|, abs_sinJumpDrift_le 𝕋 h𝕋 a⟩ (measurable_sinJumpDrift_naturalFiltration 𝕋 h𝕋 a)
    ∀ h₁ h₂ : AdaptedL2Shift 𝕋 h𝕋, ‖op h₁ - op h₂‖ ≤ |a| * ‖h₁ - h₂‖ := by
  intro β op h₁ h₂
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  let μ := sampledWienerMeasure 𝕋 h𝕋
  have hsq : ‖op h₁ - op h₂‖ ^ 2 ≤ (|a| * ‖h₁ - h₂‖) ^ 2 := by
    have h_ae_op :
        (((op h₁ - op h₂ : AdaptedL2Shift 𝕋 h𝕋) : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) :
          ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[μ]
          fun ω ↦ driftCM 𝕋 h𝕋 β (measurable_sinJumpDrift 𝕋 h𝕋 a)
              ⟨|a|, abs_sinJumpDrift_le 𝕋 h𝕋 a⟩ (shiftTransport 𝕋 h𝕋 h₁ ω) -
            driftCM 𝕋 h𝕋 β (measurable_sinJumpDrift 𝕋 h𝕋 a)
              ⟨|a|, abs_sinJumpDrift_le 𝕋 h𝕋 a⟩ (shiftTransport 𝕋 h𝕋 h₂ ω) := by
      filter_upwards [adaptedShift_sub_ae (op h₁) (op h₂),
        driftOperator_ae_eq 𝕋 h𝕋 β (measurable_sinJumpDrift 𝕋 h𝕋 a)
          ⟨|a|, abs_sinJumpDrift_le 𝕋 h𝕋 a⟩
          (measurable_sinJumpDrift_naturalFiltration 𝕋 h𝕋 a) h₁,
        driftOperator_ae_eq 𝕋 h𝕋 β (measurable_sinJumpDrift 𝕋 h𝕋 a)
          ⟨|a|, abs_sinJumpDrift_le 𝕋 h𝕋 a⟩
          (measurable_sinJumpDrift_naturalFiltration 𝕋 h𝕋 a) h₂] with ω hs ha1 ha2
      rw [hs, ha1, ha2]
    have h_ae_diff :
        (((h₁ - h₂ : AdaptedL2Shift 𝕋 h𝕋) : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) :
          ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[μ]
          fun ω ↦ shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω := by
      filter_upwards [adaptedShift_sub_ae h₁ h₂, shiftRep_ae_eq 𝕋 h𝕋 h₁,
        shiftRep_ae_eq 𝕋 h𝕋 h₂] with ω hs h1 h2
      rw [hs, h1, h2]
    have hpt :
        (fun ω ↦ ‖(((op h₁ - op h₂ : AdaptedL2Shift 𝕋 h𝕋) :
            Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω)‖ ^ 2) ≤ᵐ[μ]
          fun ω ↦ a ^ 2 * ‖(((h₁ - h₂ : AdaptedL2Shift 𝕋 h𝕋) :
            Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω)‖ ^ 2 := by
      filter_upwards [h_ae_op, h_ae_diff] with ω hop hdiff
      rw [hop, hdiff, norm_sq_driftCM_sub_driftCM]
      have h_s_le : ∀ s : 𝕋,
          (β (s, shiftTransport 𝕋 h𝕋 h₁ ω) - β (s, shiftTransport 𝕋 h𝕋 h₂ ω)) ^ 2 ≤
            a ^ 2 * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖ ^ 2 := fun s ↦ by
        let s' : 𝕋 := ⟨𝕋.rho s.1, h𝕋.rho_mem s.2⟩
        have harg_eq :
            (((shiftTransport 𝕋 h𝕋 h₁ ω : C(𝕋, ℝ)) s -
                (shiftTransport 𝕋 h𝕋 h₁ ω : C(𝕋, ℝ)) s') -
              ((shiftTransport 𝕋 h𝕋 h₂ ω : C(𝕋, ℝ)) s -
                (shiftTransport 𝕋 h𝕋 h₂ ω : C(𝕋, ℝ)) s')) =
              (SampledCameronMartin.toZeroPath 𝕋 h𝕋
                (shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω) : C(𝕋, ℝ)) s -
              (SampledCameronMartin.toZeroPath 𝕋 h𝕋
                (shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω) : C(𝕋, ℝ)) s' := by
          simp only [shiftTransport_apply, map_sub, Submodule.coe_add, Submodule.coe_sub,
            ContinuousMap.add_apply, ContinuousMap.sub_apply]
          ring
        have h_hold := SampledCameronMartin.abs_toZeroPath_sub_le
          (shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω) s' s
        have h_s'_diff : |s.1 - s'.1| ≤ 1 := by
          have hs01 := h𝕋.mem_unitInterval s; have hs'01 := h𝕋.mem_unitInterval s'
          rw [abs_le]; constructor <;> linarith [hs01.1, hs01.2, hs'01.1, hs'01.2]
        have h_sqrt : Real.sqrt |s.1 - s'.1| ≤ 1 :=
          (Real.sqrt_le_sqrt h_s'_diff).trans_eq Real.sqrt_one
        have h_abs_le :
            |β (s, shiftTransport 𝕋 h𝕋 h₁ ω) - β (s, shiftTransport 𝕋 h𝕋 h₂ ω)| ≤
              |a| * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖ := by
          calc
            |β (s, shiftTransport 𝕋 h𝕋 h₁ ω) - β (s, shiftTransport 𝕋 h𝕋 h₂ ω)|
              ≤ |a| * |(SampledCameronMartin.toZeroPath 𝕋 h𝕋
                  (shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω) : C(𝕋, ℝ)) s -
                (SampledCameronMartin.toZeroPath 𝕋 h𝕋
                  (shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω) : C(𝕋, ℝ)) s'| := by
                simp only [β, sinJumpDrift_apply, ← mul_sub, abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (by simpa only [← harg_eq] using Real.abs_sin_sub_sin_le _ _) (abs_nonneg a)
            _ ≤ |a| * (Real.sqrt |s.1 - s'.1| * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖) :=
                mul_le_mul_of_nonneg_left h_hold (abs_nonneg a)
            _ ≤ |a| * (1 * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h_sqrt (norm_nonneg _)) (abs_nonneg a)
            _ = |a| * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖ := by ring
        rw [← sq_abs]
        calc
          |β (s, shiftTransport 𝕋 h𝕋 h₁ ω) - β (s, shiftTransport 𝕋 h𝕋 h₂ ω)| ^ 2
            ≤ (|a| * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h_abs_le 2
          _ = a ^ 2 * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖ ^ 2 := by rw [mul_pow, sq_abs]
      have hint_s : Integrable (fun s : 𝕋 ↦
          (β (s, shiftTransport 𝕋 h𝕋 h₁ ω) - β (s, shiftTransport 𝕋 h𝕋 h₂ ω)) ^ 2)
          𝕋.deltaSubMeasure := by
        refine Integrable.of_bound ?_ (a ^ 2 * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖ ^ 2)
          (ae_of_all _ fun s ↦ ?_)
        · have hm_b : ∀ z : ZeroPathSpace 𝕋 h𝕋, Measurable fun s : 𝕋 ↦ β (s, z) := fun z ↦
            (measurable_sinJumpDrift 𝕋 h𝕋 a).comp (measurable_id.prodMk measurable_const)
          exact (((hm_b _).sub (hm_b _)).pow_const 2).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact h_s_le s
      calc
        ∫ s : 𝕋, (β (s, shiftTransport 𝕋 h𝕋 h₁ ω) - β (s, shiftTransport 𝕋 h𝕋 h₂ ω)) ^ 2
            ∂𝕋.deltaSubMeasure
          ≤ ∫ _ : 𝕋, a ^ 2 * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖ ^ 2
              ∂𝕋.deltaSubMeasure :=
            integral_mono hint_s (integrable_const _) h_s_le
        _ = a ^ 2 * ‖shiftRep 𝕋 h𝕋 h₁ ω - shiftRep 𝕋 h𝕋 h₂ ω‖ ^ 2 := by simp [measureReal_def]
    have hint1 : Integrable (fun ω ↦ ‖(((op h₁ - op h₂ : AdaptedL2Shift 𝕋 h𝕋) :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω)‖ ^ 2) μ :=
      (Lp.memLp _).integrable_norm_pow (p := 2) two_ne_zero
    have hint2 : Integrable (fun ω ↦ a ^ 2 * ‖(((h₁ - h₂ : AdaptedL2Shift 𝕋 h𝕋) :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω)‖ ^ 2) μ :=
      ((Lp.memLp _).integrable_norm_pow (p := 2) two_ne_zero).const_mul _
    rw [norm_sq_shift_eq_integral, mul_pow, sq_abs, norm_sq_shift_eq_integral,
      ← integral_const_mul]
    exact integral_mono_ae hint1 hint2 hpt
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Corollary 6.2 (`corollaire2`)**: for any unit time scale `{0, 1} ⊆ 𝕋 ⊆ [0, 1]` and
`a ∈ (-1, 1)`, the backward-jump sine SDE
`X_t = B_t + ∫_{[0, t)_𝕋} a sin(X_s - X_{ρ(s)}) λ_Δ(ds)` admits a strong solution `X = F(B)`
generating the same completed filtration as `B` and having law equivalent to `μ_𝕋`. -/
theorem corollaire2 (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒜 : Filtration 𝕋 mΩ)
    (h𝒜_comp : ∀ t : 𝕋, ∀ s : Set Ω, P s = 0 → MeasurableSet[𝒜 t] s)
    {B : Ω → ZeroPathSpace 𝕋 h𝕋} (hB : IsSampledBrownianMotion 𝕋 h𝕋 P 𝒜 B) :
    ∃ (X : Ω → ZeroPathSpace 𝕋 h𝕋) (F : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋)
      (hX_meas : Measurable X),
        Measurable F ∧
        (∀ t : 𝕋, Measurable[𝒜 t] (fun ω ↦ (X ω : C(𝕋, ℝ)) t)) ∧
        (∀ᵐ ω ∂P, ∀ t : 𝕋,
          (X ω : C(𝕋, ℝ)) t = (B ω : C(𝕋, ℝ)) t +
            ∫ s in Set.Ico h𝕋.t0 t, sinJumpDrift 𝕋 h𝕋 a (s, X ω) ∂𝕋.deltaSubMeasure) ∧
        (∀ t : 𝕋, ∀ A : Set (ZeroPathSpace 𝕋 h𝕋),
          MeasurableSet[naturalFiltration 𝕋 h𝕋 t] A →
            MeasurableSet[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t] (F ⁻¹' A)) ∧
        (∀ᵐ ω ∂P, X ω = F (B ω)) ∧
        (∀ t : 𝕋, processFiltration 𝕋 h𝕋 X hX_meas P t =
          processFiltration 𝕋 h𝕋 B ((isSampledBrownianMotion_iff 𝕋 h𝕋 P 𝒜 B).mp hB).1 P t) ∧
        (P.map X ≪ sampledWienerMeasure 𝕋 h𝕋 ∧ sampledWienerMeasure 𝕋 h𝕋 ≪ P.map X) ∧
        P.map B = sampledWienerMeasure 𝕋 h𝕋 := by
  let β := sinJumpDrift 𝕋 h𝕋 a
  have hβ_meas := measurable_sinJumpDrift 𝕋 h𝕋 a
  have hβ_bdd : ∃ M : ℝ, ∀ p, |β p| ≤ M := ⟨|a|, abs_sinJumpDrift_le 𝕋 h𝕋 a⟩
  have hβ_adap := measurable_sinJumpDrift_naturalFiltration 𝕋 h𝕋 a
  have hlip := lipschitz_driftOperator_sinJumpDrift 𝕋 h𝕋 a
  let op := driftOperator 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap
  have hcont : Continuous op := by
    rw [Metric.continuous_iff]
    intro h₀ ε hε
    refine ⟨ε / (|a| + 1), by positivity, fun h hh ↦ ?_⟩
    rw [dist_eq_norm] at hh ⊢
    calc
      ‖op h - op h₀‖ ≤ |a| * ‖h - h₀‖ := hlip h h₀
      _ ≤ |a| * (ε / (|a| + 1)) := mul_le_mul_of_nonneg_left hh.le (abs_nonneg a)
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg a]
  have ha_abs : |a| < 1 := abs_lt.mpr ha
  have hK : a ^ 2 ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sq_nonneg a, by rw [← sq_abs a]; nlinarith [abs_nonneg a]⟩
  refine sdecorollary 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap hcont ?_ P 𝒜 h𝒜_comp hB
  refine ⟨a ^ 2, hK, fun h ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩⟩
  let μ := sampledWienerMeasure 𝕋 h𝕋
  have hhε : (1 - (1 : ℝ)) • h + (1 : ℝ) • op h = op h := by simp
  have h_lhs :
      ∫ ω, ∫ s : 𝕋,
        (β (s, ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 (op h) ω)) -
          β (s, ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 h ω))) ^ 2
        ∂𝕋.deltaSubMeasure ∂μ =
      ‖op (op h) - op h‖ ^ 2 := by
    rw [norm_sq_shift_eq_integral]
    refine (integral_congr_ae ?_).symm
    filter_upwards [adaptedShift_sub_ae (op (op h)) (op h),
      driftOperator_ae_eq 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap (op h),
      driftOperator_ae_eq 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h] with ω hs ha1 ha2
    rw [hs, ha1, ha2, norm_sq_driftCM_sub_driftCM, shiftTransport_apply, shiftTransport_apply]
  have h_rhs :
      ∫ ω, ∫ s : 𝕋,
        (((h : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω).deriv s -
          β (s, ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 h ω))) ^ 2
        ∂𝕋.deltaSubMeasure ∂μ =
      ‖op h - h‖ ^ 2 := by
    rw [norm_sq_shift_eq_integral]
    refine (integral_congr_ae ?_).symm
    filter_upwards [adaptedShift_sub_ae (op h) h,
      driftOperator_ae_eq 𝕋 h𝕋 β hβ_meas hβ_bdd hβ_adap h] with ω hs ha1
    rw [hs, ha1, norm_sq_driftCM_sub_cm, shiftTransport_apply]
  dsimp only
  rw [hhε, h_lhs, h_rhs, one_pow, mul_one]
  calc
    ‖op (op h) - op h‖ ^ 2 ≤ (|a| * ‖op h - h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hlip (op h) h) 2
    _ = a ^ 2 * ‖op h - h‖ ^ 2 := by rw [mul_pow, sq_abs]

/-! ### 4. Examples 6.3 and 6.4 -/

private lemma pos_of_strictAnti_tendsto_zero {t : ℕ → ℝ} (hanti : StrictAnti t)
    (htend : Tendsto t atTop (𝓝 0)) (n : ℕ) : 0 < t n := by
  have hle : 0 ≤ t (n + 1) :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨n + 1, fun _ hm ↦ hanti.antitone hm⟩)
  exact hle.trans_lt (hanti (Nat.lt_succ_self n))

/-- Infinite countable time scale `{0} ∪ {t n | n : ℕ}` associated to a strictly decreasing
sequence `t` converging to `0` (Example 6.3). -/
noncomputable def countableTimeScale (t : ℕ → ℝ) (hanti : StrictAnti t)
    (htend : Tendsto t atTop (𝓝 0)) : TimeScale where
  carrier := {0} ∪ Set.range t
  nonempty' := ⟨0, Or.inl rfl⟩
  isClosed' := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · refine ⟨Set.Iio 0, fun y hy hmem ↦ ?_, isOpen_Iio, hx0⟩
      rcases hmem with rfl | ⟨n, rfl⟩
      · exact lt_irrefl _ hy
      · exact not_lt_of_gt (pos_of_strictAnti_tendsto_zero hanti htend n) hy
    · exact absurd (Or.inl rfl) hx
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (half_pos hx0)))
      let fin : Set ℝ := (Finset.image t (Finset.range N) : Set ℝ)
      have hfin_closed : IsClosed fin := Finset.finite_toSet _ |>.isClosed
      refine ⟨Set.Ioo (x / 2) (x + 1) ∩ finᶜ, fun y ⟨hy1, hy2⟩ hmem ↦ ?_,
        isOpen_Ioo.inter hfin_closed.isOpen_compl, ⟨⟨half_lt_self hx0, by linarith⟩, ?_⟩⟩
      · rcases hmem with rfl | ⟨n, rfl⟩
        · linarith [hy1.1]
        · by_cases hn : n < N
          · exact hy2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
          · exact not_lt_of_gt hy1.1 (hN n (not_lt.mp hn))
      · intro hmem
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨n, _, htn⟩
        exact hx (Or.inr ⟨n, htn⟩)

/-- Carrier characterization for `countableTimeScale`. -/
@[simp, grind =]
theorem mem_countableTimeScale_iff {t : ℕ → ℝ} {hanti : StrictAnti t}
    {htend : Tendsto t atTop (𝓝 0)} (x : ℝ) :
    x ∈ countableTimeScale t hanti htend ↔ x = 0 ∨ x ∈ Set.range t :=
  Iff.rfl

/-- `countableTimeScale` is a unit time scale (`{0, 1} ⊆ 𝕋 ⊆ [0, 1]`). -/
theorem isUnitTimeScale_countableTimeScale {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (hanti : StrictAnti t) (htend : Tendsto t atTop (𝓝 0)) :
    IsUnitTimeScale (countableTimeScale t hanti htend) := by
  rw [isUnitTimeScale_iff]
  refine ⟨(mem_countableTimeScale_iff _).mpr (Or.inl rfl),
    (mem_countableTimeScale_iff _).mpr (Or.inr ⟨0, ht0⟩), fun x hx ↦ ?_⟩
  rcases (mem_countableTimeScale_iff _).mp hx with rfl | ⟨n, rfl⟩
  · exact Set.left_mem_Icc.mpr zero_le_one
  · exact ⟨(pos_of_strictAnti_tendsto_zero hanti htend n).le,
      ht0 ▸ hanti.antitone (Nat.zero_le n)⟩

/-- In `countableTimeScale`, the point `0` is right-dense and carries zero Guseinov mass
(`λ_Δ({0}) = 0`). -/
theorem isRightDense_zero_countableTimeScale {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (hanti : StrictAnti t) (htend : Tendsto t atTop (𝓝 0)) :
    let 𝕋 := countableTimeScale t hanti htend
    𝕋.IsRightDense 0 ∧ 𝕋.deltaMeasure {0} = 0 := by
  intro 𝕋
  have h𝕋 := isUnitTimeScale_countableTimeScale ht0 hanti htend
  have h_ex : ∃ s ∈ 𝕋, (0 : ℝ) < s :=
    ⟨t 0, (mem_countableTimeScale_iff _).mpr (Or.inr ⟨0, rfl⟩),
      pos_of_strictAnti_tendsto_zero hanti htend 0⟩
  have hsig : 𝕋.sigma 0 = 0 := by
    rw [TimeScale.sigma_eq_sInf_of_exists h_ex]
    refine le_antisymm ?_ (le_csInf h_ex fun _ hs ↦ hs.2.le)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_
    exact csInf_le ⟨0, fun _ hs ↦ hs.2.le⟩
      ⟨(mem_countableTimeScale_iff _).mpr (Or.inr ⟨n, rfl⟩),
        pos_of_strictAnti_tendsto_zero hanti htend n⟩
  have hmu : 𝕋.mu 0 = 0 := by rw [TimeScale.mu_def, hsig, sub_zero]
  refine ⟨(h𝕋.isRightDense_iff_mu_eq_zero h𝕋.zero_mem).mpr ⟨hmu, zero_ne_one⟩, ?_⟩
  rw [h𝕋.deltaMeasure_singleton_eq_mu h𝕋.zero_mem, hmu, ENNReal.ofReal_zero]

/-- **Example 6.3(a)**: on `countableTimeScale`, the stochastic-drift Guseinov integral over
`[0, t_n)_𝕋` reduces to the convergent infinite series
`∑' k, f (t_{n+1+k}) * (t_{n+k} - t_{n+1+k})`. -/
theorem example_countable_timeScale {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (hanti : StrictAnti t) (htend : Tendsto t atTop (𝓝 0))
    (n : ℕ) (f : countableTimeScale t hanti htend → ℝ)
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ s, |f s| ≤ M) :
    let 𝕋 := countableTimeScale t hanti htend
    let h𝕋 := isUnitTimeScale_countableTimeScale ht0 hanti htend
    ∫ s in Set.Ico h𝕋.t0 ⟨t n, (mem_countableTimeScale_iff _).mpr (Or.inr ⟨n, rfl⟩)⟩,
        f s ∂𝕋.deltaSubMeasure =
      ∑' k : ℕ,
        f ⟨t (n + 1 + k), (mem_countableTimeScale_iff _).mpr (Or.inr ⟨n + 1 + k, rfl⟩)⟩ *
          (t (n + k) - t (n + 1 + k)) := by
  intro 𝕋 h𝕋
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  let x : ℕ → 𝕋 := fun k ↦ ⟨t k, (mem_countableTimeScale_iff _).mpr (Or.inr ⟨k, rfl⟩)⟩
  have hmu_succ : ∀ k : ℕ, 𝕋.mu (t (k + 1)) = t k - t (k + 1) := fun k ↦ by
    have h_ex : ∃ s ∈ 𝕋, t (k + 1) < s :=
      ⟨t k, (mem_countableTimeScale_iff _).mpr (Or.inr ⟨k, rfl⟩), hanti (Nat.lt_succ_self k)⟩
    have hsig : 𝕋.sigma (t (k + 1)) = t k := by
      rw [TimeScale.sigma_eq_sInf_of_exists h_ex]
      refine le_antisymm (csInf_le ⟨t (k + 1), fun _ hs ↦ hs.2.le⟩
          ⟨(mem_countableTimeScale_iff _).mpr (Or.inr ⟨k, rfl⟩), hanti (Nat.lt_succ_self k)⟩)
        (le_csInf h_ex fun s ⟨hs, hlt⟩ ↦ ?_)
      rcases (mem_countableTimeScale_iff _).mp hs with rfl | ⟨j, rfl⟩
      · exact absurd hlt (not_lt_of_gt (pos_of_strictAnti_tendsto_zero hanti htend (k + 1)))
      · exact hanti.antitone (Nat.lt_succ_iff.mp (hanti.lt_iff_gt.mp hlt))
    rw [TimeScale.mu_def, hsig]
  have hIco_eq :
      (Set.Ico h𝕋.t0 (x n) : Set 𝕋) = {h𝕋.t0} ∪ ⋃ k : ℕ, {x (n + 1 + k)} := by
    ext s
    simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨_, hlt⟩
      rcases (mem_countableTimeScale_iff _).mp s.2 with h0 | ⟨m, hm⟩
      · left; exact Subtype.ext (by simpa [h𝕋.t0_val] using h0)
      · right
        have hnm : n < m := hanti.lt_iff_gt.mp (hm ▸ hlt)
        refine ⟨m - n - 1, Subtype.ext ?_⟩
        dsimp only [x]
        rw [← hm, show n + 1 + (m - n - 1) = m by omega]
    · rintro (rfl | ⟨k, rfl⟩)
      · refine ⟨le_rfl, ?_⟩
        change (h𝕋.t0 : ℝ) < (x n).1
        simpa [h𝕋.t0_val, x] using pos_of_strictAnti_tendsto_zero hanti htend n
      · exact ⟨h𝕋.t0_le _, hanti (by omega)⟩
  have hzero_t0 : 𝕋.deltaSubMeasure ({h𝕋.t0} : Set 𝕋) = 0 := by
    rw [TimeScale.deltaSubMeasure_singleton, h𝕋.t0_val]
    have h0 := (isRightDense_zero_countableTimeScale ht0 hanti htend).2
    rw [h𝕋.deltaMeasure_singleton_eq_mu h𝕋.zero_mem] at h0
    exact h0
  have hIco_ae :
      (Set.Ico h𝕋.t0 (x n) : Set 𝕋) =ᵐ[𝕋.deltaSubMeasure] ⋃ k : ℕ, {x (n + 1 + k)} := by
    rw [hIco_eq, ae_eq_set]
    refine ⟨measure_mono_null (fun s hs ↦ ?_) hzero_t0,
      measure_mono_null (fun s hs ↦ ?_) measure_empty⟩
    · simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff] at hs
      exact hs.1.resolve_right hs.2
    · simp only [Set.mem_sdiff, Set.mem_union] at hs
      exact absurd (Or.inr hs.1) hs.2
  rw [setIntegral_congr_set hIco_ae]
  have hpair : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ ({x (n + 1 + k)} : Set 𝕋)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_singleton]
    intro heq
    have hteq : t (n + 1 + i) = t (n + 1 + j) := congrArg Subtype.val heq
    have hinj := hanti.injective hteq
    exact hij (by omega)
  have hres : 𝕋.deltaSubMeasure.restrict (⋃ k : ℕ, {x (n + 1 + k)}) =
      Measure.sum fun k : ℕ ↦ 𝕋.deltaSubMeasure.restrict ({x (n + 1 + k)} : Set 𝕋) :=
    Measure.restrict_iUnion hpair (fun _ ↦ MeasurableSet.singleton _)
  rw [hres]
  obtain ⟨M, hM⟩ := hf_bdd
  have hint_all : Integrable f 𝕋.deltaSubMeasure :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ fun s ↦ hM s)
  have hint_sum :
      Integrable f (Measure.sum fun k : ℕ ↦
        𝕋.deltaSubMeasure.restrict ({x (n + 1 + k)} : Set 𝕋)) := by
    rw [← hres]; exact hint_all.restrict
  rw [integral_sum_measure hint_sum]
  refine tsum_congr fun k ↦ ?_
  have hmu_k : 𝕋.mu (x (n + 1 + k) : ℝ) = t (n + k) - t (n + 1 + k) := by
    change 𝕋.mu (t (n + 1 + k)) = t (n + k) - t (n + 1 + k)
    rw [Nat.add_right_comm n 1 k]
    exact hmu_succ (n + k)
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac,
    TimeScale.deltaSubMeasure_singleton, hmu_k,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hanti.antitone (by omega))),
    smul_eq_mul, mul_comm]

/-- The unit interval `[0, 1]` as a `TimeScale` (Example 6.3). -/
noncomputable def unitIntervalTimeScale : TimeScale where
  carrier := Set.Icc (0 : ℝ) 1
  nonempty' := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  isClosed' := isClosed_Icc

/-- Carrier characterization for `unitIntervalTimeScale`. -/
@[simp, grind =]
theorem mem_unitIntervalTimeScale_iff (x : ℝ) :
    x ∈ unitIntervalTimeScale ↔ x ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- `unitIntervalTimeScale` is a unit time scale. -/
theorem isUnitTimeScale_unitIntervalTimeScale : IsUnitTimeScale unitIntervalTimeScale := by
  rw [isUnitTimeScale_iff]
  exact ⟨Set.left_mem_Icc.mpr zero_le_one, Set.right_mem_Icc.mpr zero_le_one, Set.Subset.rfl⟩

/-- **Example 6.3(b)**: on `unitIntervalTimeScale`, the Guseinov integral over `[0, t)_𝕋` agrees
with the classical Lebesgue integral over `[0, t]`. -/
theorem example_unitInterval_timeScale (t : unitIntervalTimeScale) (f : ℝ → ℝ)
    (hf_meas : Measurable f) :
    ∫ s in Set.Ico isUnitTimeScale_unitIntervalTimeScale.t0 t,
        f s.1 ∂unitIntervalTimeScale.deltaSubMeasure =
      ∫ s in Set.Icc (0 : ℝ) t.1, f s := by
  have hU := isUnitTimeScale_unitIntervalTimeScale
  have : IsProbabilityMeasure unitIntervalTimeScale.deltaSubMeasure :=
    hU.isProbabilityMeasure_deltaSubMeasure
  have hmap : unitIntervalTimeScale.deltaSubMeasure.map Subtype.val =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [TimeScale.map_coe_deltaSubMeasure]
    exact TimeScale.deltaMeasure_eq_volume_restrict_Icc rfl
  have hres :
      (unitIntervalTimeScale.deltaSubMeasure.restrict (Set.Ico hU.t0 t)).map Subtype.val =
        volume.restrict (Set.Ico (0 : ℝ) t.1) := by
    have hpre : (Subtype.val : unitIntervalTimeScale → ℝ) ⁻¹' Set.Ico (0 : ℝ) t.1 =
        Set.Ico hU.t0 t := by
      ext s
      refine ⟨fun ⟨_, hst⟩ ↦ ⟨hU.t0_le s, hst⟩, fun ⟨hs0, hst⟩ ↦ ⟨?_, hst⟩⟩
      change (0 : ℝ) ≤ s.1
      rw [← hU.t0_val]
      exact hs0
    rw [← hpre, ← Measure.restrict_map continuous_subtype_val.measurable measurableSet_Ico,
      hmap, Measure.restrict_restrict measurableSet_Ico]
    have hinter : Set.Ico (0 : ℝ) t.1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) t.1 :=
      Set.inter_eq_left.mpr fun s hs ↦ ⟨hs.1, hs.2.le.trans (hU.mem_unitInterval t).2⟩
    rw [hinter]
  have h_ico :
      ∫ s in Set.Ico hU.t0 t, f s.1 ∂unitIntervalTimeScale.deltaSubMeasure =
        ∫ s in Set.Ico (0 : ℝ) t.1, f s := by
    rw [← hres, integral_map continuous_subtype_val.measurable.aemeasurable
      hf_meas.aestronglyMeasurable]
  rw [h_ico]
  exact setIntegral_congr_set Ico_ae_eq_Icc

private lemma one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp [preCantorSet_zero]
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

/-- `1` belongs to the ternary Cantor set. -/
private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet :=
  Set.mem_iInter.mpr one_mem_preCantorSet

/-- The ternary Cantor set `K_3` as a `TimeScale` (Example 6.4). -/
noncomputable def cantorTimeScale : TimeScale :=
  ⟨cantorSet, ⟨0, zero_mem_cantorSet⟩, isClosed_cantorSet⟩

/-- Carrier characterization for `cantorTimeScale`. -/
@[simp, grind =]
theorem mem_cantorTimeScale_iff (x : ℝ) : x ∈ cantorTimeScale ↔ x ∈ cantorSet :=
  Iff.rfl

/-- The Cantor time scale `K_3` is a unit time scale (`{0, 1} ⊆ K_3 ⊆ [0, 1]`). -/
theorem isUnitTimeScale_cantorTimeScale : IsUnitTimeScale cantorTimeScale := by
  rw [isUnitTimeScale_iff]
  exact ⟨zero_mem_cantorSet, one_mem_cantorSet, cantorSet_subset_unitInterval⟩

/-- **Example 6.4**: given a standard Brownian motion `(B_t)_{t ≥ 0}` on a complete probability
space `(Ω, mΩ, P)`, its restriction `B_cantor` to `K_3 = cantorTimeScale` drives a strong solution
`X` to the Cantor backward-jump sine SDE
`X_t = B_t + (1/2) ∫_{[0, t)_{K_3}} sin(X_s - X_{ρ(s)}) λ_Δ(ds)` generating the Cantor sampled
Brownian filtration `(𝒢_t^B)_{t ∈ K_3}` with law equivalent to `μ_{K_3}`. -/
theorem example_cantor_sde {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hP_comp : ∀ s : Set Ω, P s = 0 → MeasurableSet s)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    let hC := isUnitTimeScale_cantorTimeScale
    ∃ (B_cantor X : Ω → ZeroPathSpace cantorTimeScale hC)
      (hB_meas : Measurable B_cantor) (hX_meas : Measurable X),
        (∀ᵐ ω ∂P, ∀ t : cantorTimeScale,
          (B_cantor ω : C(cantorTimeScale, ℝ)) t =
            B ⟨t.1, (hC.mem_unitInterval t).1⟩ ω) ∧
        (∀ᵐ ω ∂P, ∀ t : cantorTimeScale,
          (X ω : C(cantorTimeScale, ℝ)) t =
            B ⟨t.1, (hC.mem_unitInterval t).1⟩ ω +
              (1 / 2 : ℝ) * ∫ s in Set.Ico hC.t0 t,
                Real.sin ((X ω : C(cantorTimeScale, ℝ)) s -
                  (X ω : C(cantorTimeScale, ℝ)) ⟨cantorTimeScale.rho s.1, hC.rho_mem s.2⟩)
                ∂cantorTimeScale.deltaSubMeasure) ∧
        (∀ t : cantorTimeScale,
          processFiltration cantorTimeScale hC X hX_meas P t =
            processFiltration cantorTimeScale hC B_cantor hB_meas P t) ∧
        (P.map X ≪ sampledWienerMeasure cantorTimeScale hC ∧
          sampledWienerMeasure cantorTimeScale hC ≪ P.map X) := by
  classical
  intro hC
  let B' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (fun s ↦ B s ω) then B t ω else 0
  have hB'_cont : ∀ ω, Continuous (fun t ↦ B' t ω) := fun ω ↦ by
    by_cases hc : Continuous (fun s ↦ B s ω)
    · simp [B', hc]
    · simpa [B', hc] using continuous_const
  have hB'_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B' t ω = B t ω := by
    filter_upwards [hB.cont] with ω hω t
    simp [B', hω]
  have hB'_pre : IsPreBrownianReal B' P := by
    refine ⟨fun J ↦ ?_⟩
    refine (hB.toIsPreBrownianReal.hasLaw J).congr ?_
    filter_upwards [hB'_ae] with ω hω
    ext i
    exact hω i.1
  have h_ui_law := hasLaw_toZeroPathUnitInterval_unitIntervalRestrict_stdWienerZeroMeasure
    hB'_pre hB'_cont
  let B0 : Ω → ZeroPathSpace cantorTimeScale hC :=
    fun ω ↦ restrictMap cantorTimeScale hC
      (toZeroPathUnitInterval (unitIntervalRestrict B' hB'_cont ω))
  have hB0_aemeas : AEMeasurable B0 P :=
    (restrictMap cantorTimeScale hC).continuous.measurable.comp_aemeasurable
      h_ui_law.aemeasurable
  let B_cantor : Ω → ZeroPathSpace cantorTimeScale hC := hB0_aemeas.mk B0
  have hB_meas : Measurable B_cantor := hB0_aemeas.measurable_mk
  have hB_ae_eq : B_cantor =ᵐ[P] B0 := hB0_aemeas.ae_eq_mk.symm
  have hB_map : P.map B_cantor = sampledWienerMeasure cantorTimeScale hC := by
    rw [Measure.map_congr hB_ae_eq]
    change Measure.map ((restrictMap cantorTimeScale hC) ∘
      (fun ω ↦ toZeroPathUnitInterval (unitIntervalRestrict B' hB'_cont ω))) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      (restrictMap cantorTimeScale hC).continuous.measurable.aemeasurable h_ui_law.aemeasurable,
      h_ui_law.map_eq, sampledWienerMeasure_def]
  let ℱ := Filtration.natural (fun t ω ↦ (B_cantor ω : C(cantorTimeScale, ℝ)) t)
    (fun t ↦ ((continuous_eval_zeroPath cantorTimeScale hC t).measurable.comp
      hB_meas).stronglyMeasurable)
  have h_aug_le : ∀ t : cantorTimeScale, ℱ.nullAugment P t ≤ mΩ := fun t s hs ↦ by
    obtain ⟨u, hu, hsu⟩ := (Filtration.measurableSet_nullAugment_iff ℱ P t s).mp hs
    have h1 : P (s \ u) = 0 :=
      measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2]) (ae_iff.mp hsu)
    have h2 : P (u \ s) = 0 :=
      measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2]) (ae_iff.mp hsu)
    have hs_eq : s = (u ∪ (s \ u)) \ (u \ s) := by
      ext ω
      by_cases hA : ω ∈ s <;> by_cases hB' : ω ∈ u <;> simp [hA, hB']
    rw [hs_eq]
    exact ((ℱ.le t u hu).union (hP_comp _ h1)).diff (hP_comp _ h2)
  let 𝒜 : Filtration cantorTimeScale mΩ :=
    { seq := fun t ↦ ℱ.nullAugment P t
      mono' := fun s t hst ↦ (ℱ.nullAugment P).mono hst
      le' := h_aug_le }
  have h𝒜_comp : ∀ t : cantorTimeScale, ∀ s : Set Ω, P s = 0 → MeasurableSet[𝒜 t] s :=
    fun t s hs ↦ (ℱ.measurableSet_nullAugment_of_null P t hs)
  have hbm_comp := isSampledBrownianMotion_of_map_eq cantorTimeScale hC hB_meas hB_map
  have hbm_fields := (isSampledBrownianMotion_iff cantorTimeScale hC P.completion
    (processFiltration cantorTimeScale hC B_cantor hB_meas P)
    (fun ω ↦ B_cantor ω)).mp hbm_comp
  have hB_sbm : IsSampledBrownianMotion cantorTimeScale hC P 𝒜 B_cantor := by
    rw [isSampledBrownianMotion_iff]
    refine ⟨hB_meas, fun t ↦ ?_, fun s t hst lam ↦ ?_⟩
    · exact (Filtration.stronglyAdapted_natural
        (fun u ↦ ((continuous_eval_zeroPath cantorTimeScale hC u).measurable.comp
          hB_meas).stronglyMeasurable) t).measurable.mono (ℱ.le_nullAugment P t) le_rfl
    · let f : Ω → ℂ := fun ω ↦
        Complex.exp (Complex.I * lam * ((B_cantor ω : C(cantorTimeScale, ℝ)) t -
          (B_cantor ω : C(cantorTimeScale, ℝ)) s))
      have hinc_meas : Measurable (fun ω ↦
          (B_cantor ω : C(cantorTimeScale, ℝ)) t - (B_cantor ω : C(cantorTimeScale, ℝ)) s) :=
        ((continuous_eval_zeroPath cantorTimeScale hC t).sub
          (continuous_eval_zeroPath cantorTimeScale hC s)).measurable.comp hB_meas
      have hf_cont : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hf_eq : f = (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x)) ∘
          (fun ω ↦ (B_cantor ω : C(cantorTimeScale, ℝ)) t -
            (B_cantor ω : C(cantorTimeScale, ℝ)) s) := by
        funext ω; simp [f]
      have hf_meas : Measurable f := hf_eq ▸ hf_cont.measurable.comp hinc_meas
      have h1 : @condExp Ω ℂ (𝒜 s) mΩ _ _ P f =ᵐ[P] P[f | ℱ s] :=
        TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq
          (ℱ.le_nullAugment P s) (𝒜.le s)
          (fun _ hu ↦ (Filtration.measurableSet_nullAugment_iff ℱ P s _).mp hu)
      have h2 := ℱ.condExp_nullAugment_completion (P := P) s hf_meas.aestronglyMeasurable
      have h3 :
          @condExp (NullMeasurableSpace Ω P) ℂ (processFiltration cantorTimeScale hC B_cantor
            hB_meas P s) _ _ _ P.completion f =ᵐ[P.completion]
            fun _ ↦ Complex.exp (-((t.1 - s.1 : ℝ) * lam ^ 2 / 2)) :=
        hbm_fields.2.2 s t hst lam
      have h_filt_eq : ℱ.nullAugment P =
          processFiltration cantorTimeScale hC B_cantor hB_meas P :=
        (processFiltration_def cantorTimeScale hC B_cantor hB_meas P).symm
      rw [h_filt_eq] at h2
      have h23 : P[f | ℱ s] =ᵐ[P] fun _ ↦ Complex.exp (-((t.1 - s.1 : ℝ) * lam ^ 2 / 2)) := by
        have h2' := h2.symm.trans h3
        rwa [P.ae_completion] at h2'
      exact h1.trans h23
  have ha : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨X, _, hX_meas, _, _, hSDE, _, _, hfilt, hequiv, _⟩ :=
    corollaire2 cantorTimeScale hC ha P 𝒜 h𝒜_comp hB_sbm
  have hB_cantor_ae : ∀ᵐ ω ∂P, ∀ t : cantorTimeScale,
      (B_cantor ω : C(cantorTimeScale, ℝ)) t = B ⟨t.1, (hC.mem_unitInterval t).1⟩ ω := by
    filter_upwards [hB_ae_eq, hB'_ae, hB.eval_zero_ae_eq_zero] with ω h1 h2 h0 t
    rw [h1]
    simp only [B0, restrictMap_apply, toZeroPathUnitInterval_apply, unitIntervalRestrict_apply]
    have h_eq1 :
        B' ⟨(hC.toUnitInterval t : ℝ), (hC.toUnitInterval t).2.1⟩ ω =
          B ⟨t.1, (hC.mem_unitInterval t).1⟩ ω :=
      (h2 _).trans (congrArg (fun r ↦ B r ω) (Subtype.ext (hC.toUnitInterval_apply t)))
    have h_eq2 : B' ⟨((0 : unitInterval) : ℝ), (0 : unitInterval).2.1⟩ ω = 0 :=
      (h2 _).trans ((congrArg (fun r ↦ B r ω) (Subtype.ext (by simp))).trans h0)
    linarith [h_eq1, h_eq2]
  refine ⟨B_cantor, X, hB_meas, hX_meas, hB_cantor_ae, ?_, hfilt, hequiv⟩
  filter_upwards [hB_cantor_ae, hSDE] with ω hBω hSω t
  have hSωt := hSω t
  rw [hBω t] at hSωt
  rw [hSωt]
  congr 1
  simp only [sinJumpDrift_apply, integral_const_mul]

/-- Non-vacuity witness: on the completed sampled Wiener space
`(NullMeasurableSpace (ZeroPathSpace cantorTimeScale _) (sampledWienerMeasure ...),`
`μ_{K_3}.completion)` with canonical coordinate process `id`, all hypotheses of `corollaire2`
(and hence `sdecorollary` and `theorem2`) hold jointly for `a = 1 / 2`. -/
theorem cantor_sde_nonvacuity_witness :
    let 𝕋 := cantorTimeScale
    let h𝕋 := isUnitTimeScale_cantorTimeScale
    let μ := sampledWienerMeasure 𝕋 h𝕋
    let Ω := NullMeasurableSpace (ZeroPathSpace 𝕋 h𝕋) μ
    let ι : Ω → ZeroPathSpace 𝕋 h𝕋 := id
    ∃ (X : Ω → ZeroPathSpace 𝕋 h𝕋) (hX_meas : Measurable X),
      (∀ᵐ ω ∂μ.completion, ∀ t : 𝕋,
        (X ω : C(𝕋, ℝ)) t = (ι ω : C(𝕋, ℝ)) t +
          (1 / 2 : ℝ) * ∫ s in Set.Ico h𝕋.t0 t,
            Real.sin ((X ω : C(𝕋, ℝ)) s -
              (X ω : C(𝕋, ℝ)) ⟨𝕋.rho s.1, h𝕋.rho_mem s.2⟩)
            ∂𝕋.deltaSubMeasure) ∧
      (∀ t : 𝕋, processFiltration 𝕋 h𝕋 X hX_meas μ.completion t =
        processFiltration 𝕋 h𝕋 ι (measurable_id'' le_eventuallyMeasurableSpace) μ.completion t) ∧
      ((μ.completion).map X ≪ μ ∧ μ ≪ (μ.completion).map X) := by
  intro 𝕋 h𝕋 μ Ω ι
  have : IsProbabilityMeasure μ.completion :=
    ⟨(Measure.completion_apply μ Set.univ).trans measure_univ⟩
  have hbm : IsSampledBrownianMotion 𝕋 h𝕋 μ.completion
      (processFiltration 𝕋 h𝕋 id measurable_id μ) ι :=
    isSampledBrownianMotion_of_map_eq 𝕋 h𝕋 measurable_id Measure.map_id
  have hcomp : ∀ t : 𝕋, ∀ s : Set Ω, μ.completion s = 0 →
      MeasurableSet[processFiltration 𝕋 h𝕋 id measurable_id μ t] s := by
    intro t s hs
    have hs0 : μ (s : Set (ZeroPathSpace 𝕋 h𝕋)) = 0 := by
      simpa [Measure.completion_apply] using hs
    rw [processFiltration_def]
    exact (Filtration.natural _ _).measurableSet_nullAugment_of_null μ t hs0
  have ha : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨X, _, hX_meas, _, _, hSDE, _, _, hfilt, hequiv, _⟩ :=
    corollaire2 𝕋 h𝕋 ha μ.completion (processFiltration 𝕋 h𝕋 id measurable_id μ) hcomp hbm
  refine ⟨X, hX_meas, ?_, hfilt, hequiv⟩
  filter_upwards [hSDE] with ω hω t
  have hωt := hω t
  rw [hωt]
  congr 1
  simp only [sinJumpDrift_apply, integral_const_mul]

end Papers.arxiv_2103_12093
