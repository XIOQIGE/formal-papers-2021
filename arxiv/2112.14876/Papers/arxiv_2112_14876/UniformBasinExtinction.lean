module

public import Papers.arxiv_2112_14876.UniformBasinSteering
public import Papers.arxiv_2112_14876.UniformBasinTrap

import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Sub-σ-Algebra Zero-One Approximation and Unconditional Subcritical Extinction

This module combines the finite-horizon uniform steering event (`UniformBasinSteering.lean`) and the
uniform Giry-space basin trap (`UniformBasinTrap.lean`) via an increasing-sub-σ-algebra symmetric-
difference approximation (`exists_symmDiff_lt_of_measurableSet_iSup`) to prove unconditional almost-
sure extinction (`ae_tendsto_infected_zero_of_stochRepro_lt_one_uncond`) for `arXiv:2112.14876`
(`Theorem 6`, `\label{Exit-thr}`) without any jump-drift monotonicity hypothesis.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal symmDiff

namespace Papers.arxiv_2112_14876

/-! ### 1. Sub-σ-Algebra Approximation and Unconditional Subcritical Extinction -/

section UnconditionalExtinction

private lemma measurable_measure_restrict {X : Type*} [MeasurableSpace X] {W : Set X}
    (hW : MeasurableSet W) : Measurable (fun μ : Measure X ↦ μ.restrict W) :=
  Measure.measurable_of_measurable_coe _ fun E hE ↦ by
    simp_rw [Measure.restrict_apply hE]
    exact Measure.measurable_coe (hE.inter hW)

/-- **Increasing sub-σ-algebra symmetric-difference approximation**: for any finite measure `P` on
`(Ω, m₀)` and monotone sequence of sub-σ-algebras `m : ℕ → MeasurableSpace Ω` (`∀ n, m n ≤ m₀`),
every `(⨆ n, m n)`-measurable set `B` can be approximated in symmetric difference arbitrarily
closely by an `m n`-measurable set `A`. -/
theorem exists_symmDiff_lt_of_measurableSet_iSup {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {m : ℕ → MeasurableSpace Ω} (hm_mono : Monotone m)
    (hm_le : ∀ n, m n ≤ m₀) {B : Set Ω} (hB : MeasurableSet[⨆ n, m n] B)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ A : Set Ω, MeasurableSet[m n] A ∧ P (A ∆ B) < δ := by
  let m_sup : MeasurableSpace Ω := ⨆ n, m n
  have hm_sup_le : m_sup ≤ m₀ := iSup_le hm_le
  let P_sup : @Measure Ω m_sup := P.trim hm_sup_le
  have hP_sup_fin : @IsFiniteMeasure Ω m_sup P_sup :=
    ⟨by
      change P.trim hm_sup_le Set.univ < ⊤
      rw [trim_measurableSet_eq hm_sup_le (@MeasurableSet.univ Ω m_sup)]
      exact measure_lt_top P Set.univ⟩
  let C : Set (Set Ω) := {s | ∃ n : ℕ, MeasurableSet[m n] s}
  have hC_ring : IsSetRing C := by
    refine ⟨⟨0, @MeasurableSet.empty Ω (m 0)⟩, ?_, ?_⟩
    · rintro s t ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
      refine ⟨max n₁ n₂, ?_⟩
      exact (hm_mono (le_max_left n₁ n₂) s hn₁).union (hm_mono (le_max_right n₁ n₂) t hn₂)
    · rintro s t ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
      refine ⟨max n₁ n₂, ?_⟩
      exact (hm_mono (le_max_left n₁ n₂) s hn₁).diff (hm_mono (le_max_right n₁ n₂) t hn₂)
  have hC_cover : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ P_sup (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    exact ⟨0, @MeasurableSet.univ Ω (m 0)⟩
  have hgen : m_sup = MeasurableSpace.generateFrom C :=
    MeasurableSpace.measurableSpace_iSup_eq m
  obtain ⟨A, ⟨n, hAn⟩, hlt⟩ :=
    @exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω m_sup P_sup hP_sup_fin C hC_ring
      hC_cover hgen B hB δ hδ
  have hA_sup : MeasurableSet[m_sup] A := le_iSup m n A hAn
  have hdiff_sup : MeasurableSet[m_sup] (A ∆ B) :=
    @MeasurableSet.symmDiff Ω m_sup A B hA_sup hB
  have htrim_eq : P_sup (A ∆ B) = P (A ∆ B) := trim_measurableSet_eq hm_sup_le hdiff_sup
  exact ⟨n, A, hAn, htrim_eq ▸ hlt⟩

private lemma shiftJumpMeasure_add {Z : Type*} [MeasurableSpace Z] (T₁ T₂ : ℝ≥0)
    (μ : Measure (ℝ≥0 × Z)) :
    shiftJumpMeasure T₂ (shiftJumpMeasure T₁ μ) = shiftJumpMeasure (T₁ + T₂) μ := by
  have hm1 : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - T₁, q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hm2 : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - T₂, q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hm12 : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - (T₁ + T₂), q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  ext E hE
  rw [shiftJumpMeasure_def, shiftJumpMeasure_def, shiftJumpMeasure_def,
    Measure.map_apply hm2 hE, Measure.restrict_apply (hm2 hE),
    Measure.map_apply hm1 ((hm2 hE).inter (measurableSet_Ioi.prod MeasurableSet.univ)),
    Measure.restrict_apply (hm1 ((hm2 hE).inter (measurableSet_Ioi.prod MeasurableSet.univ))),
    Measure.map_apply hm12 hE, Measure.restrict_apply (hm12 hE)]
  congr 1
  ext ⟨t, u⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_univ,
    and_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hgt : T₁ + T₂ < t := by
      have hle : T₁ ≤ t := h3.le
      rw [← NNReal.coe_lt_coe, NNReal.coe_add]
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle] at h2
      linarith
    refine ⟨?_, hgt⟩
    simpa only [tsub_tsub] using h1
  · rintro ⟨h1, h2⟩
    have hT1_lt : T₁ < t := lt_of_le_of_lt le_self_add h2
    have hT2_lt : T₂ < t - T₁ := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub hT1_lt.le]
      rw [← NNReal.coe_lt_coe, NNReal.coe_add] at h2
      linarith
    refine ⟨⟨?_, hT2_lt⟩, hT1_lt⟩
    simpa only [tsub_tsub] using h1

private lemma tendsto_zero_iff_rat_of_rightCont {X : ℝ → ℝ}
    (hX_nn : ∀ t ≥ (0 : ℝ), 0 ≤ X t)
    (hX_rc : ∀ t ≥ (0 : ℝ), ContinuousWithinAt X (Ici t) t) :
    Tendsto X atTop (𝓝 0) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ (q : ℝ) → X (q : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
  constructor
  · intro hlim k
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually
      (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
    refine ⟨Nat.ceil (max T 0), fun q hq ↦ hT (q : ℝ) ?_⟩
    exact ((le_max_left T 0).trans (Nat.le_ceil _)).trans hq
  · intro hrat
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hrat k
    refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := (Nat.cast_nonneg N).trans ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hX_nn t ht_nn)]
    have hle : X t ≤ 1 / ((k : ℝ) + 1) := by
      have hrc := hX_rc t ht_nn
      by_contra! hgt
      have hev := hrc.eventually (Ioi_mem_nhds hgt)
      rw [nhdsWithin, eventually_inf_principal] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show t < t + δ by linarith)
      have hq_dist : dist (q : ℝ) t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
        linarith
      have h1 := hδ hq_dist hq_gt.le
      have h2 := hN q (ht.trans hq_gt.le)
      linarith
    exact hle.trans_lt hk

/-- **Unconditional subcritical almost-sure extinction (`Theorem 6`, `\label{Exit-thr}`)**:
for every strictly positive parameter vector `p`, finite mark measure `ν` on a standard Borel
space `Z`, positivity-preserving jump kernel `ε`, initial state `x₀ ∈ posOrthant3`, and marked
Poisson random measure `Prm` with intensity `nnvolume.prod ν`, if `stochRepro p ν ε < 1` then
`sirJumpSol p ν ε (Prm ω) x₀ t 1 → 0` as `t → ∞` almost surely, with zero extra monotonicity
assumptions on the jump log-drift. -/
theorem ae_tendsto_infected_zero_of_stochRepro_lt_one_uncond {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    (hpsi : stochRepro p ν ε < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε (Prm ω) x₀ t 1) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
  have hx₀_nn := posOrthant3_subset_nonnegOrthant3 hx₀
  obtain ⟨δ_S, δ_I, δ_R, H_fail_trap, hδS, hδI, hδR, hH_meas, hH_prob, hH_trap⟩ :=
    exists_uniform_extinction_basin_trap hp x₀ hbound hpsi
  obtain ⟨T_steer, p_steer, E_steer_set, _, hp_steer_pos, hE_meas, hE_loc, hE_prob, hE_steer⟩ :=
    exists_uniform_basin_steering (Ω := Ω) hp x₀ hbound hpsi hδS hδI hδR
  have hp_steer_le1 : p_steer ≤ 1 := by
    have hprob_eq := hE_prob hPrm
    have hle1 : P {ω | Prm ω ∈ E_steer_set} ≤ 1 := prob_le_one
    rw [hprob_eq, ← ENNReal.ofReal_one] at hle1
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle1
  let m : ℕ → MeasurableSpace Ω := fun n ↦
    MeasurableSpace.comap (fun ω ↦ (Prm ω).restrict (Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ Set.univ))
      inferInstance
  have hm_le (n : ℕ) : m n ≤ ‹MeasurableSpace Ω› :=
    ((measurable_measure_restrict (measurableSet_Ioc.prod MeasurableSet.univ)).comp
      hPrm.measurable).comap_le
  have hm_mono : Monotone m := by
    intro a b hab
    let res : Measure (ℝ≥0 × Z) → Measure (ℝ≥0 × Z) :=
      fun μ ↦ μ.restrict (Ioc (0 : ℝ≥0) (a : ℝ≥0) ×ˢ Set.univ)
    have hres_m : Measurable res :=
      measurable_measure_restrict (measurableSet_Ioc.prod MeasurableSet.univ)
    have hcomp : (fun ω ↦ (Prm ω).restrict (Ioc (0 : ℝ≥0) (a : ℝ≥0) ×ˢ Set.univ)) =
        res ∘ fun ω ↦ (Prm ω).restrict (Ioc (0 : ℝ≥0) (b : ℝ≥0) ×ˢ Set.univ) := by
      funext ω
      dsimp only [Function.comp_def, res]
      rw [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
        Set.prod_inter_prod, Set.univ_inter,
        show Ioc (0 : ℝ≥0) (a : ℝ≥0) ∩ Ioc (0 : ℝ≥0) (b : ℝ≥0) = Ioc 0 (a : ℝ≥0) by
          ext x; simp only [mem_inter_iff, mem_Ioc, and_iff_left_iff_imp]
          exact fun h ↦ ⟨h.1, h.2.trans (Nat.cast_le.mpr hab)⟩]
    dsimp only [m]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres_m.comap_le
  let X_trunc (q : ℚ) (ω : Ω) : ℝ :=
    sirJumpSol p ν ε
      ((Prm ω).restrict (Ioc (0 : ℝ≥0) ((Nat.ceil (max (q : ℝ) 0) : ℕ) : ℝ≥0) ×ˢ Set.univ))
      x₀ (q : ℝ) 1
  let D_lim : Set Ω :=
    ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (q : ℚ), ⋂ (_ : (N : ℝ) ≤ (q : ℝ)),
      {ω | X_trunc q ω ≤ 1 / ((k : ℝ) + 1)}
  let B : Set Ω := D_limᶜ
  have hX_trunc_meas (q : ℚ) :
      Measurable[⨆ n, m n] (X_trunc q) := by
    let Nq : ℕ := Nat.ceil (max (q : ℝ) 0)
    have hf : Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ sirJumpSol p ν ε μ x₀ (q : ℝ) 1) :=
      (continuous_apply 1).measurable.comp (measurable_sirJumpSol hp.isNonneg ν hbound.1 x₀ (q : ℝ))
    have hm_Nq : Measurable[m Nq] (X_trunc q) :=
      hf.comp (comap_measurable _)
    exact hm_Nq.mono (le_iSup m Nq) le_rfl
  have hD_meas : MeasurableSet[⨆ n, m n] D_lim := by
    let : MeasurableSpace Ω := ⨆ n, m n
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (hX_trunc_meas q) measurable_const
  have hB_meas : MeasurableSet[⨆ n, m n] B := hD_meas.compl
  have hsimp_ae := IsPoissonRandomMeasure.ae_isSimpleJumpMeasure hPrm
  have hD_iff_tendsto : ∀ ω, IsSimpleJumpMeasure (Prm ω) →
      (ω ∈ D_lim ↔ Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε (Prm ω) x₀ t 1) atTop (𝓝 0)) := by
    intro ω hω
    have hX_nn : ∀ t ≥ (0 : ℝ), 0 ≤ sirJumpSol p ν ε (Prm ω) x₀ t 1 := fun t ht ↦
      (hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound ht).1 1
    have hX_rc : ∀ t ≥ (0 : ℝ),
        ContinuousWithinAt (fun r ↦ sirJumpSol p ν ε (Prm ω) x₀ r 1) (Ici t) t := fun t ht ↦
      (continuous_apply 1).continuousAt.comp_continuousWithinAt
        (hω.continuousWithinAt_sirJumpSol_Ici hp.isNonneg ν hx₀_nn hbound ht)
    rw [tendsto_zero_iff_rat_of_rightCont hX_nn hX_rc]
    simp only [D_lim, mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine forall_congr' fun k ↦ exists_congr fun N ↦ forall_congr' fun q ↦
      forall_congr' fun hq ↦ ?_
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := (Nat.cast_nonneg N).trans hq
    have hq_le : (q : ℝ) ≤ (((Nat.ceil (max (q : ℝ) 0) : ℕ) : ℝ≥0) : ℝ) := by
      push_cast
      exact (le_max_left (q : ℝ) 0).trans (Nat.le_ceil _)
    have heq_q : X_trunc q ω = sirJumpSol p ν ε (Prm ω) x₀ (q : ℝ) 1 :=
      congrFun (sirJumpSol_restrict_Ioc p ν ε x₀ hω _ ⟨hq_nn, hq_le⟩) 1
    rw [heq_q]
  have hA_shrink : ∀ (n : ℕ) (A : Set Ω), MeasurableSet[m n] A →
      P (A ∩ B) ≤ ENNReal.ofReal (1 - p_steer / 2) * P A := by
    intro n A hAn
    obtain ⟨A_giry, hAg_meas, rfl⟩ := hAn
    let G_good : Set (Measure (ℝ≥0 × Z)) :=
      E_steer_set ∩ (shiftJumpMeasure T_steer ⁻¹' H_fail_trapᶜ)
    have hG_meas : MeasurableSet G_good :=
      hE_meas.inter (hH_meas.compl.preimage (measurable_shiftJumpMeasure T_steer))
    have hsub_compl :
        ((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry ∩ B) ∩
            {ω | IsSimpleJumpMeasure (Prm ω)} ⊆
          ((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry) ∩
            ((fun ω ↦ shiftJumpMeasure (n : ℝ≥0) (Prm ω)) ⁻¹' G_goodᶜ) := by
      rintro ω ⟨⟨hωA, hωB⟩, hω_simp⟩
      refine ⟨hωA, ?_⟩
      intro hmemG
      rcases hmemG with ⟨hsteer, htrap⟩
      have hμn_simp : IsSimpleJumpMeasure (shiftJumpMeasure (n : ℝ≥0) (Prm ω)) :=
        hω_simp.isSimpleJumpMeasure_shiftJumpMeasure (n : ℝ≥0)
      have hμnT_simp : IsSimpleJumpMeasure (shiftJumpMeasure ((n : ℝ≥0) + T_steer) (Prm ω)) :=
        hω_simp.isSimpleJumpMeasure_shiftJumpMeasure ((n : ℝ≥0) + T_steer)
      let y_n := sirJumpSol p ν ε (Prm ω) x₀ ((n : ℝ≥0) : ℝ)
      have hyn_pos : y_n ∈ posOrthant3 :=
        hω_simp.sirJumpSol_mem_posOrthant3 hp.isNonneg ν hx₀ hbound (NNReal.coe_nonneg _)
      have hyn_M : totalPop y_n ≤ max (totalPop x₀) (p.θ / p.η) :=
        (hω_simp.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound (NNReal.coe_nonneg _)).2
      have hz_props :=
        hE_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω)) hμn_simp hsteer y_n hyn_pos hyn_M
      let z := sirJumpSol p ν ε (shiftJumpMeasure (n : ℝ≥0) (Prm ω)) y_n (T_steer : ℝ)
      have hshift_eq : shiftJumpMeasure T_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω)) =
          shiftJumpMeasure ((n : ℝ≥0) + T_steer) (Prm ω) :=
        shiftJumpMeasure_add (n : ℝ≥0) T_steer (Prm ω)
      have htrap' : shiftJumpMeasure ((n : ℝ≥0) + T_steer) (Prm ω) ∉ H_fail_trap := by
        rwa [← hshift_eq]
      have hlim_z : Tendsto
          (fun t : ℝ ↦ sirJumpSol p ν ε (shiftJumpMeasure ((n : ℝ≥0) + T_steer) (Prm ω)) z t 1)
          atTop (𝓝 0) :=
        hH_trap _ hμnT_simp htrap' z hz_props.1 hz_props.2.1 hz_props.2.2.1 hz_props.2.2.2.1
          hz_props.2.2.2.2
      have hz_eq : z = sirJumpSol p ν ε (Prm ω) x₀ (((n : ℝ≥0) + T_steer : ℝ≥0) : ℝ) := by
        dsimp only [z, y_n]
        rw [NNReal.coe_add, hω_simp.sirJumpSol_add hp.isNonneg hx₀_nn hbound (n : ℝ≥0)
          T_steer.coe_nonneg]
      have hlim_X : Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε (Prm ω) x₀ t 1) atTop (𝓝 0) := by
        let T_tot : ℝ≥0 := (n : ℝ≥0) + T_steer
        have hcomp : Tendsto
            (fun t : ℝ ↦ sirJumpSol p ν ε (shiftJumpMeasure T_tot (Prm ω)) z (t - (T_tot : ℝ)) 1)
            atTop (𝓝 0) :=
          hlim_z.comp (tendsto_id.atTop_add tendsto_const_nhds)
        refine hcomp.congr' ((eventually_ge_atTop (T_tot : ℝ)).mono fun t ht ↦ ?_)
        have hsub_nn : 0 ≤ t - (T_tot : ℝ) := sub_nonneg.mpr ht
        have hadd_eq : (T_tot : ℝ) + (t - (T_tot : ℝ)) = t := by ring
        rw [hz_eq, ← hω_simp.sirJumpSol_add hp.isNonneg hx₀_nn hbound T_tot hsub_nn, hadd_eq]
      exact hωB ((hD_iff_tendsto ω hω_simp).mpr hlim_X)
    have hPrm_n : IsPoissonRandomMeasure P (fun ω ↦ shiftJumpMeasure (n : ℝ≥0) (Prm ω))
        (nnvolume.prod ν) := isPoissonRandomMeasure_shiftJumpMeasure hPrm (n : ℝ≥0)
    have hPrm_nT : IsPoissonRandomMeasure P
        (fun ω ↦ shiftJumpMeasure T_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω)))
        (nnvolume.prod ν) := isPoissonRandomMeasure_shiftJumpMeasure hPrm_n T_steer
    have hind_outer := indepFun_restrict_shiftJumpMeasure hPrm (n : ℝ≥0)
    have hind_inner := indepFun_restrict_shiftJumpMeasure hPrm_n T_steer
    have hG_prob_ge : ENNReal.ofReal (p_steer / 2) ≤
        P ((fun ω ↦ shiftJumpMeasure (n : ℝ≥0) (Prm ω)) ⁻¹' G_good) := by
      have hG_pre : (fun ω ↦ shiftJumpMeasure (n : ℝ≥0) (Prm ω)) ⁻¹' G_good =
          ((fun ω ↦ (shiftJumpMeasure (n : ℝ≥0) (Prm ω)).restrict
              (Ioc 0 T_steer ×ˢ Set.univ)) ⁻¹' E_steer_set) ∩
          ((fun ω ↦ shiftJumpMeasure T_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω))) ⁻¹'
              H_fail_trapᶜ) := by
        ext ω
        simp only [G_good, mem_preimage, mem_inter_iff, hE_loc]
      rw [hG_pre, indepFun_iff_measure_inter_preimage_eq_mul.mp hind_inner E_steer_set H_fail_trapᶜ
        hE_meas hH_meas.compl]
      have hE_eq : P ((fun ω ↦ (shiftJumpMeasure (n : ℝ≥0) (Prm ω)).restrict
            (Ioc 0 T_steer ×ˢ Set.univ)) ⁻¹' E_steer_set) = ENNReal.ofReal p_steer := by
        have hset : (fun ω ↦ (shiftJumpMeasure (n : ℝ≥0) (Prm ω)).restrict
            (Ioc 0 T_steer ×ˢ Set.univ)) ⁻¹' E_steer_set =
            {ω | shiftJumpMeasure (n : ℝ≥0) (Prm ω) ∈ E_steer_set} := by
          ext ω; simp [hE_loc]
        rw [hset]
        exact hE_prob hPrm_n
      have hHc_ge : ENNReal.ofReal (1 / 2) ≤
          P ((fun ω ↦ shiftJumpMeasure T_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω))) ⁻¹'
            H_fail_trapᶜ) := by
        have hm_H : MeasurableSet
            ((fun ω ↦ shiftJumpMeasure T_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω))) ⁻¹'
              H_fail_trap) :=
          hH_meas.preimage ((measurable_shiftJumpMeasure T_steer).comp
            ((measurable_shiftJumpMeasure (n : ℝ≥0)).comp hPrm.measurable))
        have hcomp_eq :
            P ((fun ω ↦ shiftJumpMeasure T_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω))) ⁻¹'
              H_fail_trapᶜ) =
            1 - P ((fun ω ↦ shiftJumpMeasure T_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω))) ⁻¹'
              H_fail_trap) := by
          rw [Set.preimage_compl, prob_compl_eq_one_sub hm_H]
        rw [hcomp_eq]
        have hle := hH_prob hPrm_nT
        calc
          ENNReal.ofReal (1 / 2) = 1 - ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
          _ ≤ 1 - P ((fun ω ↦ shiftJumpMeasure T_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω))) ⁻¹'
                H_fail_trap) := tsub_le_tsub_left hle 1
      rw [hE_eq]
      calc
        ENNReal.ofReal (p_steer / 2) = ENNReal.ofReal p_steer * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul hp_steer_pos.le, div_eq_mul_inv, one_div]
        _ ≤ ENNReal.ofReal p_steer *
              P ((fun ω ↦ shiftJumpMeasure T_steer (shiftJumpMeasure (n : ℝ≥0) (Prm ω))) ⁻¹'
                H_fail_trapᶜ) := mul_le_mul_right hHc_ge _
    have hGc_le : P ((fun ω ↦ shiftJumpMeasure (n : ℝ≥0) (Prm ω)) ⁻¹' G_goodᶜ) ≤
        ENNReal.ofReal (1 - p_steer / 2) := by
      have hm_G : MeasurableSet ((fun ω ↦ shiftJumpMeasure (n : ℝ≥0) (Prm ω)) ⁻¹' G_good) :=
        hG_meas.preimage ((measurable_shiftJumpMeasure (n : ℝ≥0)).comp hPrm.measurable)
      rw [Set.preimage_compl, prob_compl_eq_one_sub hm_G]
      calc
        1 - P ((fun ω ↦ shiftJumpMeasure (n : ℝ≥0) (Prm ω)) ⁻¹' G_good)
          ≤ 1 - ENNReal.ofReal (p_steer / 2) := tsub_le_tsub_left hG_prob_ge 1
        _ = ENNReal.ofReal (1 - p_steer / 2) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    have hdrop_simp :
        P (((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry) ∩ B) =
        P ((((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry) ∩ B) ∩
            {ω | IsSimpleJumpMeasure (Prm ω)}) := by
      refine measure_congr ?_
      filter_upwards [hsimp_ae] with ω hω
      exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
    calc
      P (((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry) ∩ B)
        = P ((((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry) ∩ B) ∩
            {ω | IsSimpleJumpMeasure (Prm ω)}) := hdrop_simp
      _ ≤ P (((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry) ∩
            ((fun ω ↦ shiftJumpMeasure (n : ℝ≥0) (Prm ω)) ⁻¹' G_goodᶜ)) :=
          measure_mono hsub_compl
      _ = P ((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry) *
            P ((fun ω ↦ shiftJumpMeasure (n : ℝ≥0) (Prm ω)) ⁻¹' G_goodᶜ) :=
          indepFun_iff_measure_inter_preimage_eq_mul.mp hind_outer A_giry G_goodᶜ
            hAg_meas hG_meas.compl
      _ ≤ P ((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry) *
            ENNReal.ofReal (1 - p_steer / 2) := mul_le_mul_right hGc_le _
      _ = ENNReal.ofReal (1 - p_steer / 2) *
            P ((fun ω ↦ (Prm ω).restrict (Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ⁻¹' A_giry) :=
          mul_comm _ _
  have hPB_zero : P B = 0 := by
    by_contra hPB_ne
    have hPB_real_pos : 0 < P.real B :=
      ENNReal.toReal_pos hPB_ne (measure_ne_top P B)
    let δ_r : ℝ := (p_steer / 4) * P.real B / 2
    have hδr_pos : 0 < δ_r := by positivity
    obtain ⟨n, A, hAn, hdiff_lt⟩ :=
      exists_symmDiff_lt_of_measurableSet_iSup P hm_mono hm_le hB_meas
        (ENNReal.ofReal_pos.mpr hδr_pos)
    have hdiff_real : P.real (A ∆ B) < δ_r := by
      have h1 : P (A ∆ B) < ENNReal.ofReal δ_r := hdiff_lt
      rw [Measure.real_def]
      exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr h1 |>.trans_eq
        (ENNReal.toReal_ofReal hδr_pos.le)
    have hBA_le : P.real (B \ A) ≤ P.real (A ∆ B) :=
      measureReal_mono (Set.subset_union_right (s := A \ B) (t := B \ A))
    have hAB_le : P.real (A \ B) ≤ P.real (A ∆ B) :=
      measureReal_mono (Set.subset_union_left (s := A \ B) (t := B \ A))
    have hPB_le_inter : P.real B ≤ P.real (A ∩ B) + P.real (B \ A) := by
      have hsub : B ⊆ (A ∩ B) ∪ (B \ A) := fun ω hω ↦ by
        by_cases h : ω ∈ A
        · exact Or.inl ⟨h, hω⟩
        · exact Or.inr ⟨hω, h⟩
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have hPA_le : P.real A ≤ P.real B + P.real (A \ B) := by
      have hsub : A ⊆ B ∪ (A \ B) := fun ω hω ↦ by
        by_cases h : ω ∈ B
        · exact Or.inl h
        · exact Or.inr ⟨hω, h⟩
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have hshrink_r : P.real (A ∩ B) ≤ (1 - p_steer / 2) * P.real A := by
      have h1 := hA_shrink n A hAn
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P A)) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h2
      exact h2
    have hcoeff_nn : 0 ≤ 1 - p_steer / 2 := by linarith
    have hcomb : P.real B ≤ (1 - p_steer / 2) * (P.real B + δ_r) + δ_r := by
      nlinarith [hcoeff_nn, hPB_le_inter, hPA_le, hshrink_r, hBA_le, hAB_le, hdiff_real]
    have hbound_contr : (p_steer / 2) * P.real B ≤ 2 * δ_r := by nlinarith
    dsimp only [δ_r] at hbound_contr
    linarith [mul_pos hp_steer_pos hPB_real_pos]
  have hD_ae : ∀ᵐ ω ∂P, ω ∈ D_lim := ae_iff.mpr hPB_zero
  filter_upwards [hsimp_ae, hD_ae] with ω hω hωD
  exact (hD_iff_tendsto ω hω).mp hωD

end UnconditionalExtinction

end Papers.arxiv_2112_14876
