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

public import Papers.arxiv_2103_12093.KailathZakai
public import PaperLib.Topology.FixedPoint.ClarkeDirectional

/-!
# Clarke Contraction Criterion for Generating Sampled Brownian Motions

This module formalizes Section 5 of Rémi Lassalle, *Contraction criteria for Brownian filtrations
samplings* (`arXiv:2103.12093`):

* Pullbacks `pullbackShift` of bounded adapted shifts `θ ∈ L∞_a(μ_𝕋, H_𝕋)` along deterministic
  transports `τ_h` (`h ∈ L²_a(μ_𝕋, H_𝕋)`), justified by Lemma 4.2 (`Lemmabs`).
* The nonlinear operator `kappaMap` (`κ_X[h] = I_{C_𝕋} - X ∘ τ_h = -h - θ ∘ τ_h`, Equation
  `(kappadef)`).
* **Theorem 5.1 (`theorem2`)** and its full inverse-transport form
  `exists_fixedPoint_transport_of_contraction`, obtained by applying Clarke's directional
  contraction theorem (`Metric.exists_isFixedPt_of_normed_directionalContraction`) to
  `φ(h) = h + κ_X[h]` on the Hilbert space `AdaptedL2Shift 𝕋 h𝕋`.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Topology
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology unitInterval
open scoped RealInnerProductSpace

namespace Papers.arxiv_2103_12093

open scoped Papers.arxiv_2103_12093

/-! ### 1. Pullbacks of Bounded Adapted Shifts and the Operator `κ_X` -/

private lemma measurable_completedFiltration_congr_ae {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {ν : Measure (ZeroPathSpace 𝕋 h𝕋)} {t : 𝕋} {f g : ZeroPathSpace 𝕋 h𝕋 → ℝ}
    (hf : Measurable[completedFiltration 𝕋 h𝕋 ν t] f) (hfg : f =ᵐ[ν] g) :
    Measurable[completedFiltration 𝕋 h𝕋 ν t] g := by
  rw [completedFiltration_def, Filtration.nullAugment_apply] at hf ⊢
  intro s hs
  obtain ⟨A, hA, hAs⟩ := hf hs
  refine ⟨A, hA, ?_⟩
  have hpre : g ⁻¹' s =ᵐ[ν] f ⁻¹' s := by
    filter_upwards [hfg] with ω hω
    simp only [Set.mem_preimage, hω]
  exact hpre.trans hAs

private lemma pullbackShift_memLp_aux (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ) (h : AdaptedL2Shift 𝕋 h𝕋) :
    MemLp (fun ω ↦ shiftRep 𝕋 h𝕋 θ (shiftTransport 𝕋 h𝕋 h ω)) 2
      (sampledWienerMeasure 𝕋 h𝕋) := by
  let μ := sampledWienerMeasure 𝕋 h𝕋
  obtain ⟨c, _, hc_bdd⟩ := (isBoundedAdaptedShift_iff θ).mp hθ
  have h_rep_bdd : ∀ᵐ ω ∂μ, ‖shiftRep 𝕋 h𝕋 θ ω‖ < c := by
    filter_upwards [hc_bdd, shiftRep_ae_eq 𝕋 h𝕋 θ] with ω hω heq
    rwa [heq]
  have h_comp_bdd : ∀ᵐ ω ∂μ, ‖shiftRep 𝕋 h𝕋 θ (shiftTransport 𝕋 h𝕋 h ω)‖ ≤ c := by
    filter_upwards [(quasiMeasurePreserving_shiftTransport 𝕋 h𝕋 h).ae h_rep_bdd] with ω hω
    exact hω.le
  have hsm : StronglyMeasurable (fun ω ↦ shiftRep 𝕋 h𝕋 θ (shiftTransport 𝕋 h𝕋 h ω)) :=
    (stronglyMeasurable_shiftRep 𝕋 h𝕋 θ).comp_measurable (measurable_shiftTransport 𝕋 h𝕋 h)
  exact MemLp.of_bound hsm.aestronglyMeasurable c h_comp_bdd

/-- Pullback `θ ∘ τ_h` of a bounded adapted shift `θ ∈ L∞_a(μ_𝕋, H_𝕋)` along the transport
`shiftTransport 𝕋 h𝕋 h` for `h ∈ L²_a(μ_𝕋, H_𝕋)`, yielding an element of `L²_a(μ_𝕋, H_𝕋)`. -/
noncomputable def pullbackShift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ) (h : AdaptedL2Shift 𝕋 h𝕋) :
    AdaptedL2Shift 𝕋 h𝕋 := by
  refine ⟨(pullbackShift_memLp_aux 𝕋 h𝕋 θ hθ h).toLp _, ?_⟩
  let μ := sampledWienerMeasure 𝕋 h𝕋
  let f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋 :=
    fun ω ↦ shiftRep 𝕋 h𝕋 θ (shiftTransport 𝕋 h𝕋 h ω)
  have hf_ae :
      ((pullbackShift_memLp_aux 𝕋 h𝕋 θ hθ h).toLp f :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[μ] f :=
    MemLp.coeFn_toLp _
  obtain ⟨hθ_eval, hθ_deriv⟩ := (mem_adaptedL2Submodule_iff 𝕋 h𝕋 θ.1).mp θ.2
  rw [mem_adaptedL2Submodule_iff]
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have h_eval_rep :
        Measurable[completedFiltration 𝕋 h𝕋 μ t]
          (fun η ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 θ η) : C(𝕋, ℝ)) t) := by
      refine measurable_completedFiltration_congr_ae (hθ_eval t) ?_
      filter_upwards [shiftRep_ae_eq 𝕋 h𝕋 θ] with η hη
      rw [hη]
    have h_comp :
        Measurable[completedFiltration 𝕋 h𝕋 μ t]
          (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω) : C(𝕋, ℝ)) t) :=
      h_eval_rep.comp (measurable_shiftTransport_completedFiltration_self 𝕋 h𝕋 h t)
    refine measurable_completedFiltration_congr_ae h_comp ?_
    filter_upwards [hf_ae] with ω hω
    rw [hω]
  · have h_deriv_rep :
        Measurable[completedFiltration 𝕋 h𝕋 μ t]
          (fun η ↦ (shiftRep 𝕋 h𝕋 θ η).derivAtRS t) := by
      refine measurable_completedFiltration_congr_ae (hθ_deriv t ht) ?_
      filter_upwards [shiftRep_ae_eq 𝕋 h𝕋 θ] with η hη
      rw [hη]
    have h_comp :
        Measurable[completedFiltration 𝕋 h𝕋 μ t] (fun ω ↦ (f ω).derivAtRS t) :=
      h_deriv_rep.comp (measurable_shiftTransport_completedFiltration_self 𝕋 h𝕋 h t)
    refine measurable_completedFiltration_congr_ae h_comp ?_
    filter_upwards [hf_ae] with ω hω
    rw [hω]

/-- Almost-everywhere representative of `pullbackShift 𝕋 h𝕋 θ hθ h`. -/
theorem pullbackShift_ae_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ) (h : AdaptedL2Shift 𝕋 h𝕋) :
    ((pullbackShift 𝕋 h𝕋 θ hθ h :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      fun ω ↦ shiftRep 𝕋 h𝕋 θ (shiftTransport 𝕋 h𝕋 h ω) :=
  MemLp.coeFn_toLp (pullbackShift_memLp_aux 𝕋 h𝕋 θ hθ h)

/-- Pulling back a bounded adapted shift along any adapted `L²` shift produces a bounded adapted
shift. -/
theorem isBoundedAdaptedShift_pullbackShift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ) (h : AdaptedL2Shift 𝕋 h𝕋) :
    IsBoundedAdaptedShift (pullbackShift 𝕋 h𝕋 θ hθ h) := by
  let μ := sampledWienerMeasure 𝕋 h𝕋
  obtain ⟨c, hc, hc_bdd⟩ := (isBoundedAdaptedShift_iff θ).mp hθ
  refine (isBoundedAdaptedShift_iff _).mpr ⟨c, hc, ?_⟩
  have h_rep_bdd : ∀ᵐ ω ∂μ, ‖shiftRep 𝕋 h𝕋 θ ω‖ < c := by
    filter_upwards [hc_bdd, shiftRep_ae_eq 𝕋 h𝕋 θ] with ω hω heq
    rwa [heq]
  filter_upwards [(quasiMeasurePreserving_shiftTransport 𝕋 h𝕋 h).ae h_rep_bdd,
    pullbackShift_ae_eq 𝕋 h𝕋 θ hθ h] with ω hω heq
  rwa [heq]

/-- Congruence modulo `μ_𝕋`-null sets for `pullbackShift`: any representative `f` of `θ` composed
with any map `T` agreeing `μ_𝕋`-a.e. with `shiftTransport 𝕋 h𝕋 h` agrees `μ_𝕋`-a.e. with
`pullbackShift 𝕋 h𝕋 θ hθ h`. -/
theorem pullbackShift_congr_ae (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ) (h : AdaptedL2Shift 𝕋 h𝕋)
    {f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋}
    (hf : f =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      (θ : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)))
    {T : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋}
    (hT : T =ᵐ[sampledWienerMeasure 𝕋 h𝕋] shiftTransport 𝕋 h𝕋 h) :
    (fun ω ↦ f (T ω)) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      ((pullbackShift 𝕋 h𝕋 θ hθ h :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) := by
  have hf_rep : f =ᵐ[sampledWienerMeasure 𝕋 h𝕋] shiftRep 𝕋 h𝕋 θ :=
    hf.trans (shiftRep_ae_eq 𝕋 h𝕋 θ).symm
  have h_pull := (quasiMeasurePreserving_shiftTransport 𝕋 h𝕋 h).ae_eq_comp hf_rep
  filter_upwards [hT, h_pull, pullbackShift_ae_eq 𝕋 h𝕋 θ hθ h] with ω hω1 hω2 hω3
  rw [hω1]
  exact hω2.trans hω3.symm

/-- The nonlinear operator `κ_X(h) = I_{C_𝕋} - X ∘ τ_h = -h - θ ∘ τ_h` on `AdaptedL2Shift 𝕋 h𝕋`
associated to `X = I_{C_𝕋} + θ` (Equation `(kappadef)`). -/
noncomputable def kappaMap (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ)
    (h : AdaptedL2Shift 𝕋 h𝕋) : AdaptedL2Shift 𝕋 h𝕋 :=
  -h - pullbackShift 𝕋 h𝕋 θ hθ h

/-- Definitional formula for `kappaMap`. -/
theorem kappaMap_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ) :
    kappaMap 𝕋 h𝕋 θ hθ = fun h ↦ -h - pullbackShift 𝕋 h𝕋 θ hθ h := by
  rfl

/-- Pointwise application formula for `kappaMap`. -/
@[simp, grind =]
theorem kappaMap_apply (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ) (h : AdaptedL2Shift 𝕋 h𝕋) :
    kappaMap 𝕋 h𝕋 θ hθ h = -h - pullbackShift 𝕋 h𝕋 θ hθ h := by
  rfl

/-- Path-space representation of `kappaMap`: `toZeroPath ((κ_X[h]) ω) = ω - X(τ_h(ω))` for
`μ_𝕋`-a.e. `ω`. -/
theorem toZeroPath_kappaMap_ae (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ) (h : AdaptedL2Shift 𝕋 h𝕋) :
    (fun ω ↦ SampledCameronMartin.toZeroPath 𝕋 h𝕋
        ((kappaMap 𝕋 h𝕋 θ hθ h :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω)) =ᵐ[
        sampledWienerMeasure 𝕋 h𝕋]
      fun ω ↦ ω - shiftTransport 𝕋 h𝕋 θ (shiftTransport 𝕋 h𝕋 h ω) := by
  have hsub :
      ((kappaMap 𝕋 h𝕋 θ hθ h :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
          ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
        fun ω ↦ -shiftRep 𝕋 h𝕋 h ω - shiftRep 𝕋 h𝕋 θ (shiftTransport 𝕋 h𝕋 h ω) := by
    have hneg :
        (((-h : AdaptedL2Shift 𝕋 h𝕋) :
            Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
            ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
          fun ω ↦ -((h : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω) :=
      Lp.coeFn_neg (h : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))
    have hdiff :=
      Lp.coeFn_sub ((-h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))
        (pullbackShift 𝕋 h𝕋 θ hθ h :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))
    filter_upwards [hdiff, hneg, shiftRep_ae_eq 𝕋 h𝕋 h,
      pullbackShift_ae_eq 𝕋 h𝕋 θ hθ h] with ω hd hn hs hp
    rw [show (kappaMap 𝕋 h𝕋 θ hθ h :
        Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) =
      (-h : AdaptedL2Shift 𝕋 h𝕋) - pullbackShift 𝕋 h𝕋 θ hθ h from rfl]
    rw [hd, Pi.sub_apply, hn, hs, hp]
  filter_upwards [hsub] with ω hω
  rw [hω, map_sub, map_neg, shiftTransport_apply, shiftTransport_apply]
  abel

/-! ### 2. Clarke Contraction Criterion and Theorem 5.1 (`theorem2`) -/

/-- Algebraic simplification of the contraction integrand
`(h + ε κ + θ ∘ τ_{h + ε κ}) - (h + θ ∘ τ_h) - ε κ` to `θ ∘ τ_{h + ε κ} - θ ∘ τ_h`. -/
theorem add_smul_kappaMap_add_pullbackShift_sub_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ) (h : AdaptedL2Shift 𝕋 h𝕋)
    (ε : ℝ) :
    h + ε • kappaMap 𝕋 h𝕋 θ hθ h +
        pullbackShift 𝕋 h𝕋 θ hθ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) -
        (h + pullbackShift 𝕋 h𝕋 θ hθ h) - ε • kappaMap 𝕋 h𝕋 θ hθ h =
      pullbackShift 𝕋 h𝕋 θ hθ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) - pullbackShift 𝕋 h𝕋 θ hθ h := by
  abel

private lemma norm_sq_adaptedL2Shift_eq_integral (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (g : AdaptedL2Shift 𝕋 h𝕋) :
    ‖g‖ ^ 2 = ∫ ω, ‖((g : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω)‖ ^ 2
      ∂sampledWienerMeasure 𝕋 h𝕋 := by
  let gLp : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋) := g
  have hnorm : ‖g‖ = ‖gLp‖ := rfl
  rw [hnorm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact real_inner_self_eq_norm_sq (gLp ω)

private lemma isBoundedAdaptedShift_neg {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {u : AdaptedL2Shift 𝕋 h𝕋} (hu : IsBoundedAdaptedShift u) :
    IsBoundedAdaptedShift (-u) := by
  obtain ⟨c, hc, hbdd⟩ := (isBoundedAdaptedShift_iff u).mp hu
  refine (isBoundedAdaptedShift_iff (-u)).mpr ⟨c, hc, ?_⟩
  filter_upwards [hbdd,
    Lp.coeFn_neg (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))]
    with ω hω hn
  rw [show ((-u : AdaptedL2Shift 𝕋 h𝕋) :
      Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) =
    -(u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) from rfl, hn]
  simpa [Pi.neg_apply, norm_neg] using hω

private lemma processFiltration_eq_completedFiltration_of_inverse (𝕋 : TimeScale)
    (h𝕋 : IsUnitTimeScale 𝕋) {P : Measure (ZeroPathSpace 𝕋 h𝕋)}
    {T S : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋}
    (hT : Measurable T)
    (hP_ac : P ≪ sampledWienerMeasure 𝕋 h𝕋) (hW_ac : sampledWienerMeasure 𝕋 h𝕋 ≪ P)
    (hT_meas : ∀ t : 𝕋, @Measurable _ _
      (completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t)
      (naturalFiltration 𝕋 h𝕋 t) T)
    (hS_meas : ∀ t : 𝕋, @Measurable _ _
      (completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t)
      (naturalFiltration 𝕋 h𝕋 t) S)
    (hT_qmp : QuasiMeasurePreserving T P (sampledWienerMeasure 𝕋 h𝕋))
    (hST : (fun ω ↦ S (T ω)) =ᵐ[P] id) (t : 𝕋) :
    processFiltration 𝕋 h𝕋 T hT P t = completedFiltration 𝕋 h𝕋 P t := by
  let μ := sampledWienerMeasure 𝕋 h𝕋
  let ℱT := Filtration.natural (fun s ω ↦ (T ω : C(𝕋, ℝ)) s)
    (fun s ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 s).measurable.comp hT).stronglyMeasurable)
  have hcomp_eq : completedFiltration 𝕋 h𝕋 P t = completedFiltration 𝕋 h𝕋 μ t := by
    rw [completedFiltration_def, completedFiltration_def]
    exact (naturalFiltration 𝕋 h𝕋).nullAugment_apply_eq_of_absolutelyContinuous hP_ac hW_ac t
  have hnat_eq : ℱT t = (naturalFiltration 𝕋 h𝕋 t).comap T := by
    dsimp only [ℱT]
    rw [naturalFiltration_def, Filtration.natural, Filtration.natural, MeasurableSpace.comap_iSup]
    refine iSup_congr fun s ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  apply le_antisymm
  · rw [processFiltration_def, hcomp_eq]
    intro A hA
    obtain ⟨B, hB, hAB⟩ := (Filtration.measurableSet_nullAugment_iff ℱT P t A).mp hA
    rw [hnat_eq] at hB
    rcases hB with ⟨C, hC, rfl⟩
    have hTC : MeasurableSet[completedFiltration 𝕋 h𝕋 μ t] (T ⁻¹' C) := hT_meas t hC
    exact measurableSet_completedFiltration_congr hTC (hAB.filter_mono hW_ac.ae_le)
  · rw [hcomp_eq, processFiltration_def, completedFiltration_def]
    intro A hA
    obtain ⟨B, hB, hAB⟩ :=
      (Filtration.measurableSet_nullAugment_iff (naturalFiltration 𝕋 h𝕋) μ t A).mp hA
    have hSB : MeasurableSet[completedFiltration 𝕋 h𝕋 μ t] (S ⁻¹' B) := hS_meas t hB
    rw [completedFiltration_def] at hSB
    obtain ⟨C, hC, hSBC⟩ :=
      (Filtration.measurableSet_nullAugment_iff (naturalFiltration 𝕋 h𝕋) μ t (S ⁻¹' B)).mp hSB
    have hTSB : (T ⁻¹' (S ⁻¹' B)) =ᵐ[P] T ⁻¹' C := hT_qmp.preimage_ae_eq hSBC
    have hB_ae : (T ⁻¹' (S ⁻¹' B)) =ᵐ[P] B := by
      filter_upwards [hST] with ω hω
      simp only [Set.mem_preimage]
      rw [hω, id_eq]
    have hAC : A =ᵐ[P] T ⁻¹' C := (hAB.filter_mono hP_ac.ae_le).trans (hB_ae.symm.trans hTSB)
    refine (Filtration.measurableSet_nullAugment_iff ℱT P t A).mpr ⟨T ⁻¹' C, ?_, hAC⟩
    rw [hnat_eq]
    exact ⟨C, hC, rfl⟩
where
  measurableSet_completedFiltration_congr {t : 𝕋} {A B : Set (ZeroPathSpace 𝕋 h𝕋)}
      (hB : MeasurableSet[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t] B)
      (hAB : A =ᵐ[sampledWienerMeasure 𝕋 h𝕋] B) :
      MeasurableSet[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t] A := by
    let μ := sampledWienerMeasure 𝕋 h𝕋
    rw [completedFiltration_def] at hB ⊢
    obtain ⟨C, hC, hBC⟩ :=
      (Filtration.measurableSet_nullAugment_iff (naturalFiltration 𝕋 h𝕋) μ t B).mp hB
    exact (Filtration.measurableSet_nullAugment_iff (naturalFiltration 𝕋 h𝕋) μ t A).mpr
      ⟨C, hC, hAB.trans hBC⟩

/-- **Full Fixed-Point and Inverse-Transport Theorem (Theorem 5.1)**: under the continuity and
Clarke directional contraction hypotheses on `κ_X`, there exists a bounded adapted shift
`u ∈ L∞_a(μ_𝕋, H_𝕋)` whose transport `F = τ_u` induces an equivalent measure `ν = F_* μ_𝕋`
such that `X ∘ F = id` `μ_𝕋`-a.e., `F ∘ X = id` `ν`-a.e. and `μ_𝕋`-a.e., `X_* ν = μ_𝕋`, `X` is a
generating sampled Brownian motion on `(C_𝕋, ℬ(C_𝕋)^ν, ν)`, and `F` generates `ℱ^{μ_𝕋}`. -/
theorem exists_fixedPoint_transport_of_contraction (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ)
    (hcont : Continuous (kappaMap 𝕋 h𝕋 θ hθ))
    (hcontract : ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ h : AdaptedL2Shift 𝕋 h𝕋,
      ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        ∫ ω, ‖((h + ε • kappaMap 𝕋 h𝕋 θ hθ h +
          pullbackShift 𝕋 h𝕋 θ hθ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) -
          (h + pullbackShift 𝕋 h𝕋 θ hθ h) - ε • kappaMap 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω‖ ^ 2
          ∂sampledWienerMeasure 𝕋 h𝕋 ≤
        K * ε ^ 2 * ∫ ω, ‖((kappaMap 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω‖ ^ 2
          ∂sampledWienerMeasure 𝕋 h𝕋) :
    ∃ u : AdaptedL2Shift 𝕋 h𝕋, IsBoundedAdaptedShift u ∧
      let X := shiftTransport 𝕋 h𝕋 θ
      let F := shiftTransport 𝕋 h𝕋 u
      let ν := (sampledWienerMeasure 𝕋 h𝕋).map F
      IsProbabilityMeasure ν ∧
      (ν ≪ sampledWienerMeasure 𝕋 h𝕋 ∧ sampledWienerMeasure 𝕋 h𝕋 ≪ ν) ∧
      (fun ω ↦ X (F ω)) =ᵐ[sampledWienerMeasure 𝕋 h𝕋] id ∧
      (fun ω ↦ F (X ω)) =ᵐ[ν] id ∧
      (fun ω ↦ F (X ω)) =ᵐ[sampledWienerMeasure 𝕋 h𝕋] id ∧
      ν.map X = sampledWienerMeasure 𝕋 h𝕋 ∧
      IsGeneratingSampledBrownianMotion 𝕋 h𝕋 X ν ∧
      ∀ t : 𝕋, processFiltration 𝕋 h𝕋 F (measurable_shiftTransport 𝕋 h𝕋 u)
        (sampledWienerMeasure 𝕋 h𝕋) t = completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t := by
  let μ := sampledWienerMeasure 𝕋 h𝕋
  let φ : AdaptedL2Shift 𝕋 h𝕋 → AdaptedL2Shift 𝕋 h𝕋 := fun h ↦ h + kappaMap 𝕋 h𝕋 θ hθ h
  have hφ_eq : ∀ h : AdaptedL2Shift 𝕋 h𝕋, φ h = -pullbackShift 𝕋 h𝕋 θ hθ h := fun h ↦ by
    simp only [φ, kappaMap_apply]
    abel
  have hφ_cont : Continuous φ := continuous_id.add hcont
  obtain ⟨K, ⟨hK0, hK1⟩, hdir⟩ := hcontract
  have hclarke : ∀ h : AdaptedL2Shift 𝕋 h𝕋, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      ‖φ (h + ε • (φ h - h)) - φ h‖ ≤ Real.sqrt K * ‖ε • (φ h - h)‖ := by
    intro h
    obtain ⟨ε, hε, hineq⟩ := hdir h
    refine ⟨ε, hε, ?_⟩
    have hfh : φ h - h = kappaMap 𝕋 h𝕋 θ hθ h := by simp [φ]
    rw [hfh]
    have hdiff_eq : φ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) - φ h =
        -(pullbackShift 𝕋 h𝕋 θ hθ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) -
          pullbackShift 𝕋 h𝕋 θ hθ h) := by
      rw [hφ_eq, hφ_eq]
      abel
    have hsq_lhs : ‖φ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) - φ h‖ ^ 2 =
        ∫ ω, ‖((h + ε • kappaMap 𝕋 h𝕋 θ hθ h +
          pullbackShift 𝕋 h𝕋 θ hθ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) -
          (h + pullbackShift 𝕋 h𝕋 θ hθ h) - ε • kappaMap 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω‖ ^ 2 ∂μ := by
      rw [hdiff_eq, norm_neg, add_smul_kappaMap_add_pullbackShift_sub_eq,
        norm_sq_adaptedL2Shift_eq_integral]
    have hsq_rhs : (Real.sqrt K * ‖ε • kappaMap 𝕋 h𝕋 θ hθ h‖) ^ 2 =
        K * ε ^ 2 * ∫ ω, ‖((kappaMap 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) ω‖ ^ 2 ∂μ := by
      rw [← norm_sq_adaptedL2Shift_eq_integral, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1,
        mul_pow, mul_pow, Real.sq_sqrt hK0, mul_assoc]
    have hsq_le : ‖φ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) - φ h‖ ^ 2 ≤
        (Real.sqrt K * ‖ε • kappaMap 𝕋 h𝕋 θ hθ h‖) ^ 2 := by
      rw [hsq_lhs, hsq_rhs]
      exact hineq
    exact le_of_sq_le_sq hsq_le (by positivity)
  obtain ⟨u, hu_fix⟩ := Metric.exists_isFixedPt_of_normed_directionalContraction hφ_cont
    (Real.sqrt_nonneg K) ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using hK1)) hclarke
  have hu_eq : u = -pullbackShift 𝕋 h𝕋 θ hθ u := by
    have h1 : φ u = u := hu_fix
    rw [hφ_eq] at h1
    exact h1.symm
  have hu_bdd : IsBoundedAdaptedShift u := by
    rw [hu_eq]
    exact isBoundedAdaptedShift_neg (isBoundedAdaptedShift_pullbackShift 𝕋 h𝕋 θ hθ u)
  let X := shiftTransport 𝕋 h𝕋 θ
  let F := shiftTransport 𝕋 h𝕋 u
  let ν := μ.map F
  have hX_meas : Measurable X := measurable_shiftTransport 𝕋 h𝕋 θ
  have hF_meas : Measurable F := measurable_shiftTransport 𝕋 h𝕋 u
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hF_meas.aemeasurable).2 inferInstance
  obtain ⟨hν_ac, hμ_ac⟩ := map_shiftTransport_equivalent 𝕋 h𝕋 u hu_bdd
  have hXF : (fun ω ↦ X (F ω)) =ᵐ[μ] id := by
    have hu_ae :
        ((u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) :
          ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) =ᵐ[μ]
          fun ω ↦ -shiftRep 𝕋 h𝕋 θ (F ω) := by
      have hneg :=
        Lp.coeFn_neg (pullbackShift 𝕋 h𝕋 θ hθ u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ)
      filter_upwards [hneg, pullbackShift_ae_eq 𝕋 h𝕋 θ hθ u] with ω hn hp
      rw [show (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) =
          -(pullbackShift 𝕋 h𝕋 θ hθ u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 μ) from
        congrArg Subtype.val hu_eq, hn, Pi.neg_apply, hp]
    filter_upwards [hu_ae, shiftRep_ae_eq 𝕋 h𝕋 u] with ω h1 h2
    simp only [X, shiftTransport_apply, id_eq]
    have hFω : ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u ω) = F ω :=
      (shiftTransport_apply 𝕋 h𝕋 u ω).symm
    have hsum : shiftRep 𝕋 h𝕋 u ω + shiftRep 𝕋 h𝕋 θ (F ω) = 0 := by
      rw [h2, h1, neg_add_cancel]
    conv_lhs => arg 1; rw [← hFω]
    rw [add_assoc, ← map_add, hsum, map_zero, add_zero]
  have hνX_map : ν.map X = μ := by
    calc
      ν.map X = (μ.map F).map X := rfl
      _ = μ.map (X ∘ F) := Measure.map_map hX_meas hF_meas
      _ = μ.map id := Measure.map_congr hXF
      _ = μ := Measure.map_id
  have hFX_ν : (fun ω ↦ F (X ω)) =ᵐ[ν] id := by
    have : CompactSpace 𝕋 := h𝕋.compactSpace
    have hdiag : MeasurableSet {y : ZeroPathSpace 𝕋 h𝕋 | F (X y) = y} :=
      measurableSet_eq_fun (hF_meas.comp hX_meas) measurable_id
    rw [Filter.EventuallyEq, ae_iff]
    change ν {y : ZeroPathSpace 𝕋 h𝕋 | F (X y) ≠ y} = 0
    have hcompl : {y : ZeroPathSpace 𝕋 h𝕋 | F (X y) ≠ y} =
        {y : ZeroPathSpace 𝕋 h𝕋 | F (X y) = y}ᶜ := rfl
    rw [hcompl, Measure.map_apply hF_meas hdiag.compl, Set.preimage_compl]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hXF)
    intro hfix
    apply hω
    change F (X (F ω)) = F ω
    rw [show X (F ω) = ω from hfix]
  have hFX_μ : (fun ω ↦ F (X ω)) =ᵐ[μ] id := hμ_ac.ae_eq hFX_ν
  have hX_qmp_ν : QuasiMeasurePreserving X ν μ :=
    ⟨hX_meas.aemeasurable, by rw [hνX_map]⟩
  have hcoinc_X : ∀ t : 𝕋, processFiltration 𝕋 h𝕋 X hX_meas ν t = completedFiltration 𝕋 h𝕋 ν t :=
    fun t ↦ processFiltration_eq_completedFiltration_of_inverse 𝕋 h𝕋 hX_meas hν_ac hμ_ac
      (measurable_shiftTransport_completedFiltration 𝕋 h𝕋 θ)
      (measurable_shiftTransport_completedFiltration 𝕋 h𝕋 u)
      hX_qmp_ν hFX_ν t
  have hcoinc_F : ∀ t : 𝕋, processFiltration 𝕋 h𝕋 F hF_meas μ t = completedFiltration 𝕋 h𝕋 μ t :=
    fun t ↦ processFiltration_eq_completedFiltration_of_inverse 𝕋 h𝕋 hF_meas
      Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl
      (measurable_shiftTransport_completedFiltration 𝕋 h𝕋 u)
      (measurable_shiftTransport_completedFiltration 𝕋 h𝕋 θ)
      (quasiMeasurePreserving_shiftTransport 𝕋 h𝕋 u) hXF t
  have hgen_X : IsGeneratingSampledBrownianMotion 𝕋 h𝕋 X ν := by
    rw [isGeneratingSampledBrownianMotion_iff]
    refine ⟨hX_meas, ?_, hcoinc_X⟩
    have hbm := isSampledBrownianMotion_of_map_eq 𝕋 h𝕋 hX_meas hνX_map
    have hfilt_eq : processFiltration 𝕋 h𝕋 X hX_meas ν = completedFiltration 𝕋 h𝕋 ν :=
      Filtration.ext (funext hcoinc_X)
    rwa [← hfilt_eq]
  exact ⟨u, hu_bdd, hν_prob, ⟨hν_ac, hμ_ac⟩, hXF, hFX_ν, hFX_μ, hνX_map, hgen_X, hcoinc_F⟩

/-- Convenience version of `exists_fixedPoint_transport_of_contraction` taking the simplified
`pullbackShift` difference contraction inequality directly. -/
theorem exists_fixedPoint_transport_of_pullbackShift_contraction (𝕋 : TimeScale)
    (h𝕋 : IsUnitTimeScale 𝕋) (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ)
    (hcont : Continuous (kappaMap 𝕋 h𝕋 θ hθ))
    (hcontract : ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ h : AdaptedL2Shift 𝕋 h𝕋,
      ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        ∫ ω, ‖((pullbackShift 𝕋 h𝕋 θ hθ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) -
          pullbackShift 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω‖ ^ 2
          ∂sampledWienerMeasure 𝕋 h𝕋 ≤
        K * ε ^ 2 * ∫ ω, ‖((kappaMap 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω‖ ^ 2
          ∂sampledWienerMeasure 𝕋 h𝕋) :
    ∃ u : AdaptedL2Shift 𝕋 h𝕋, IsBoundedAdaptedShift u ∧
      let X := shiftTransport 𝕋 h𝕋 θ
      let F := shiftTransport 𝕋 h𝕋 u
      let ν := (sampledWienerMeasure 𝕋 h𝕋).map F
      IsProbabilityMeasure ν ∧
      (ν ≪ sampledWienerMeasure 𝕋 h𝕋 ∧ sampledWienerMeasure 𝕋 h𝕋 ≪ ν) ∧
      (fun ω ↦ X (F ω)) =ᵐ[sampledWienerMeasure 𝕋 h𝕋] id ∧
      (fun ω ↦ F (X ω)) =ᵐ[ν] id ∧
      (fun ω ↦ F (X ω)) =ᵐ[sampledWienerMeasure 𝕋 h𝕋] id ∧
      ν.map X = sampledWienerMeasure 𝕋 h𝕋 ∧
      IsGeneratingSampledBrownianMotion 𝕋 h𝕋 X ν ∧
      ∀ t : 𝕋, processFiltration 𝕋 h𝕋 F (measurable_shiftTransport 𝕋 h𝕋 u)
        (sampledWienerMeasure 𝕋 h𝕋) t = completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t := by
  refine exists_fixedPoint_transport_of_contraction 𝕋 h𝕋 θ hθ hcont ?_
  obtain ⟨K, hK, hdir⟩ := hcontract
  refine ⟨K, hK, fun h ↦ ?_⟩
  obtain ⟨ε, hε, hineq⟩ := hdir h
  refine ⟨ε, hε, ?_⟩
  simpa only [add_smul_kappaMap_add_pullbackShift_sub_eq] using hineq

/-- **Theorem 5.1 (`theorem2`)**: given `X = I_{C_𝕋} + θ` with `θ ∈ L∞_a(μ_𝕋, H_𝕋)` such that
`κ_X` is continuous and satisfies the `L²`-directional contraction inequality with constant
`K ∈ [0, 1)`, there exists a Borel probability measure `ν` equivalent to `μ_𝕋` such that `X` is a
generating sampled Brownian motion on `(C_𝕋, ℬ(C_𝕋)^ν, ν)` (in particular `𝒢_t^X = ℱ_t^ν` for
all `t ∈ 𝕋`). -/
theorem theorem2 (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (θ : AdaptedL2Shift 𝕋 h𝕋) (hθ : IsBoundedAdaptedShift θ)
    (hcont : Continuous (kappaMap 𝕋 h𝕋 θ hθ))
    (hcontract : ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ h : AdaptedL2Shift 𝕋 h𝕋,
      ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        ∫ ω, ‖((h + ε • kappaMap 𝕋 h𝕋 θ hθ h +
          pullbackShift 𝕋 h𝕋 θ hθ (h + ε • kappaMap 𝕋 h𝕋 θ hθ h) -
          (h + pullbackShift 𝕋 h𝕋 θ hθ h) - ε • kappaMap 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω‖ ^ 2
          ∂sampledWienerMeasure 𝕋 h𝕋 ≤
        K * ε ^ 2 * ∫ ω, ‖((kappaMap 𝕋 h𝕋 θ hθ h : AdaptedL2Shift 𝕋 h𝕋) :
          Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) ω‖ ^ 2
          ∂sampledWienerMeasure 𝕋 h𝕋) :
    ∃ ν : Measure (ZeroPathSpace 𝕋 h𝕋), IsProbabilityMeasure ν ∧
      (ν ≪ sampledWienerMeasure 𝕋 h𝕋 ∧ sampledWienerMeasure 𝕋 h𝕋 ≪ ν) ∧
      IsGeneratingSampledBrownianMotion 𝕋 h𝕋 (shiftTransport 𝕋 h𝕋 θ) ν := by
  obtain ⟨u, _, hprob, heq, _, _, _, _, hgen, _⟩ :=
    exists_fixedPoint_transport_of_contraction 𝕋 h𝕋 θ hθ hcont hcontract
  exact ⟨(sampledWienerMeasure 𝕋 h𝕋).map (shiftTransport 𝕋 h𝕋 u), hprob, heq, hgen⟩

end Papers.arxiv_2103_12093
