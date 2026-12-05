module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v2, 2021-11-30), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.AgentFlowSemigroup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Section 3: Multi-Crossing Flow Jacobian and Haar Volume Pullback Bound

This module computes the Fréchet derivative and Jacobian determinant of the fixed-time flow
`agentFlowMap K τ` across arbitrarily many transverse iso-rank crossings:
$$|\det D\Phi_\tau(z_0)| = \exp(-d N \gamma_N \tau)$$
for Lebesgue-almost-every $z_0 \in \mathrm{agentFlowDomain}(K, \tau)$, and deduces the exact Haar
volume pullback inequality `volume_agentFlowDomain_inter_preimage_le`.

## Main declarations

* `volume_agentFlowDomain_inter_preimage_le`
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev AgentPos (N d : ℕ) := Fin N → Space d
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

section MultiCrossingJacobian

private lemma neg_of_abs_sub_le_half {val d c : ℝ} (hd : d < 0) (hc : 0 < c)
    (h : |val - d * c| ≤ c / 2 * |d|) : val < 0 := by
  rw [abs_of_neg hd] at h
  have h1 := (abs_le.mp h).2
  have h2 : 0 < (-d) * c := mul_pos (neg_pos.mpr hd) hc
  have h3 : d * c + c / 2 * (-d) = -((-d) * c / 2) := by ring
  linarith

private lemma pos_of_abs_sub_le_half {val d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h : |val - d * c| ≤ c / 2 * d) : 0 < val := by
  have h1 := (abs_le.mp h).1
  have h2 : 0 < d * c := mul_pos hd hc
  have h3 : d * c - c / 2 * d = d * c / 2 := by ring
  linarith

private lemma agentLinearFieldCLM_fst {N d : ℕ} (w : Fin N → Fin N → ℝ)
    (z : AgentState N d) :
    (agentLinearFieldCLM w z).1 = z.2 :=
  congrArg Prod.fst (agentLinearFieldCLM_apply w z)

private lemma resolvedAgentVelField_eq_snd_of_clm_eq {N d : ℕ} (K : ℝ → ℝ)
    (z : AgentState N d) {A : AgentState N d →L[ℝ] AgentState N d}
    (h : agentLinearFieldCLM (d := d) (resolvedWeightMatrix K z.1 z.2 1) = A) :
    resolvedAgentVelField K z.1 z.2 1 = (A z).2 := by
  rw [← h, agentLinearFieldCLM_apply]
  ext i
  rw [resolvedAgentVelField_def]

private lemma exp_isAgentTrajectory_of_linearField_eq {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    {a b : ℝ} {A : AgentState N d →L[ℝ] AgentState N d} (y : AgentState N d)
    (hA_fst : ∀ z : AgentState N d, (A z).1 = z.2)
    (hreg : ∀ t ∈ Ioo a b,
      isRegularAgentState (NormedSpace.exp (t • A) y).1 (NormedSpace.exp (t • A) y).2 ∧
      resolvedAgentVelField K
        (NormedSpace.exp (t • A) y).1 (NormedSpace.exp (t • A) y).2 1 =
        (A (NormedSpace.exp (t • A) y)).2) :
    IsAgentTrajectory K (Ioo a b)
      (fun t ↦ (NormedSpace.exp (t • A) y).1)
      (fun t ↦ (NormedSpace.exp (t • A) y).2) := by
  let γ (t : ℝ) : AgentState N d := NormedSpace.exp (t • A) y
  have hγ_deriv (t : ℝ) : HasDerivAt γ (A (γ t)) t := hasDerivAt_exp_smul_apply A y t
  have hγ_cont : Continuous γ := Differentiable.continuous fun t ↦ (hγ_deriv t).differentiableAt
  rw [isAgentTrajectory_iff, interior_Ioo]
  refine ⟨fun i ↦ ⟨(((continuous_apply i).comp continuous_fst).comp hγ_cont).continuousOn,
      (((continuous_apply i).comp continuous_snd).comp hγ_cont).continuousOn⟩,
    fun i t _ ↦ ?_, fun t ht ↦ Or.inl (hreg t ht).1, fun i t ht ↦ ?_⟩
  · have hd := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space d) i).comp
      (ContinuousLinearMap.fst ℝ (AgentPos N d) (AgentPos N d))).hasFDerivAt).comp_hasDerivAt t
      (hγ_deriv t)
    simpa [Function.comp_def, hA_fst (γ t)] using hd
  · obtain ⟨hreg_t, hvel_eq⟩ := hreg t ht
    have hd := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space d) i).comp
      (ContinuousLinearMap.snd ℝ (AgentPos N d) (AgentPos N d))).hasFDerivAt).comp_hasDerivAt t
      (hγ_deriv t)
    have hvel1 : (A (γ t)).2 i = resolvedAgentVelField K (γ t).1 (γ t).2 1 i :=
      congrFun hvel_eq.symm i
    have hvel_neg : resolvedAgentVelField K (γ t).1 (γ t).2 (-1) i =
        resolvedAgentVelField K (γ t).1 (γ t).2 1 i :=
      (resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState K hreg_t (-1) i).trans
        (resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState K hreg_t 1 i).symm
    have hd_i : HasDerivAt (fun s ↦ (γ s).2 i) (resolvedAgentVelField K (γ t).1 (γ t).2 1 i) t := by
      simpa [Function.comp_def, hvel1] using hd
    exact ⟨hd_i.hasDerivWithinAt, hvel_neg ▸ hd_i.hasDerivWithinAt⟩

private lemma hasFDerivAt_agentFlowMap_zero {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    {z₀ : AgentState N d}
    (hz₀ : isRegularAgentState z₀.1 z₀.2 ∨ isIsoRankRegularStateExt z₀.1 z₀.2) :
    HasFDerivAt (agentFlowMap K 0) (ContinuousLinearMap.id ℝ (AgentState N d)) z₀ := by
  have hev : agentFlowMap K 0 =ᶠ[𝓝 z₀] id := by
    filter_upwards [isOpen_regularOrIsoRankRegularExt.mem_nhds hz₀] with z hz
    exact (mem_agentFlowDomain_zero hz).2
  exact (hasFDerivAt_id z₀).congr_of_eventuallyEq hev

private lemma exists_open_tube_Icc {E : Type*} [TopologicalSpace E] {a b : ℝ}
    {U : Set (ℝ × E)} (hU : IsOpen U) (z₀ : E) (hcov : ∀ t ∈ Icc a b, (t, z₀) ∈ U) :
    ∃ W : Set E, IsOpen W ∧ z₀ ∈ W ∧ Icc a b ×ˢ W ⊆ U := by
  have hpt : ∀ t : ℝ, ∃ (V_t : Set ℝ) (W_t : Set E),
      IsOpen V_t ∧ IsOpen W_t ∧ (t ∈ Icc a b → t ∈ V_t ∧ z₀ ∈ W_t ∧ V_t ×ˢ W_t ⊆ U) := by
    intro t
    by_cases ht : t ∈ Icc a b
    · obtain ⟨V_t, W_t, hVo, hWo, htV, hzW, hsubU⟩ := isOpen_prod_iff.mp hU t z₀ (hcov t ht)
      exact ⟨V_t, W_t, hVo, hWo, fun _ ↦ ⟨htV, hzW, hsubU⟩⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun ht' ↦ absurd ht' ht⟩
  choose V_t W_t hVo hWo hprop using hpt
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (b := Icc a b) (c := V_t) (fun t _ ↦ hVo t)
    fun t ht ↦ mem_biUnion ht (hprop t ht).1
  refine ⟨⋂ t ∈ F, W_t t, hF_fin.isOpen_biInter fun t _ ↦ hWo t,
    mem_iInter₂.mpr fun t ht ↦ (hprop t (hF_sub ht)).2.1, ?_⟩
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  obtain ⟨s, hsF, htVs⟩ := mem_iUnion₂.mp (hF_cov ht)
  exact (hprop s (hF_sub hsF)).2.2 ⟨htVs, mem_iInter₂.mp hz s hsF⟩

private lemma continuous_exp_smul_apply {N d : ℕ} (A : AgentState N d →L[ℝ] AgentState N d) :
    Continuous fun p : ℝ × AgentState N d ↦ NormedSpace.exp (p.1 • A) p.2 :=
  Differentiable.continuous fun p ↦
    (hasStrictFDerivAt_exp_smul_apply A p.1 p.2).hasFDerivAt.differentiableAt

private lemma eq_exp_smul_of_linear_deriv_Icc {N d : ℕ}
    {A : AgentState N d →L[ℝ] AgentState N d} {γ : ℝ → AgentState N d} {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hcont : ContinuousOn γ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (A (γ t)) t) :
    ∀ t ∈ Icc a b, γ t = NormedSpace.exp (t • A) (γ 0) := by
  let Y (t : ℝ) : AgentState N d := NormedSpace.exp ((-t) • A) (γ t)
  have hY_cont : ContinuousOn Y (Icc a b) :=
    (continuous_exp_smul_apply A).comp_continuousOn (continuousOn_id.neg.prodMk hcont)
  have hY_deriv : ∀ t ∈ Ioo a b, HasDerivAt Y 0 t := fun t ht ↦ by
    have h1 := hasStrictFDerivAt_exp_smul_apply A (-t) (γ t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (-s, γ s)) (-1, A (γ t)) t :=
      (hasDerivAt_id t).neg.prodMk (hderiv t ht)
    refine (h1.hasFDerivAt.comp_hasDerivAt t h2).congr_deriv ?_
    change NormedSpace.exp ((-t) • A) (A (γ t) + (-1 : ℝ) • A (γ t)) = 0
    simp
  have hlip := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le (ha.trans hb) le_rfl hY_cont
    fun t ht ↦ ⟨0, (hY_deriv t ht).hasDerivWithinAt, by simp⟩
  intro t ht
  have hYt : Y t = Y 0 := by simpa using hlip.dist_le_mul t ht 0 ⟨ha, hb⟩
  dsimp only [Y] at hYt
  rw [neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hYt
  calc γ t = NormedSpace.exp (t • A) (NormedSpace.exp ((-t) • A) (γ t)) := by
        rw [neg_smul, exp_apply_exp_neg_apply]
    _ = NormedSpace.exp (t • A) (γ 0) := by rw [hYt]

private lemma hasDerivAt_traj_of_linearField_eq {N d : ℕ} [NeZero N] {K : ℝ → ℝ}
    {a b : ℝ} {X V : ℝ → AgentPos N d} (htraj : IsAgentTrajectory K (Ioo a b) X V)
    {A : AgentState N d →L[ℝ] AgentState N d} (hA_fst : ∀ z : AgentState N d, (A z).1 = z.2)
    {t : ℝ} (ht : t ∈ Ioo a b) (hreg : isRegularAgentState (X t) (V t))
    (hvel_eq : resolvedAgentVelField K (X t) (V t) 1 = (A (X t, V t)).2) :
    HasDerivAt (fun s ↦ (X s, V s)) (A (X t, V t)) t := by
  have ht_int : t ∈ interior (Ioo a b) := by rw [interior_Ioo]; exact ht
  have h1 : HasDerivAt X (A (X t, V t)).1 t := by
    rw [hA_fst (X t, V t)]
    exact hasDerivAt_pi.mpr fun i ↦ htraj.2.1 i t ht_int
  have h2 : HasDerivAt V (A (X t, V t)).2 t := by
    rw [← hvel_eq]
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hd := htraj.hasDerivAt_vel_of_isRegularAgentState ht_int hreg i
    dsimp only at hd ⊢
    rwa [← resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState K hreg 1 i] at hd
  exact h1.prodMk h2

private lemma hasFDerivAt_agentFlowMap_regular_step {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    {Δ δ : ℝ} (hΔ : 0 ≤ Δ) (hδ : 0 < δ) {z₀ : AgentState N d}
    {X V : ℝ → AgentPos N d} (htraj : IsAgentTrajectory K (Ioo (-δ) (Δ + δ)) X V)
    (hX0 : X 0 = z₀.1) (hV0 : V 0 = z₀.2)
    (hreg_all : ∀ s ∈ Icc 0 Δ, isRegularAgentState (X s) (V s)) :
    ∃ DΦ : AgentState N d →L[ℝ] AgentState N d,
      HasFDerivAt (agentFlowMap K Δ) DΦ z₀ ∧
      |DΦ.det| = Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * Δ) := by
  have hreg₀ : isRegularAgentState z₀.1 z₀.2 := hX0 ▸ hV0 ▸ hreg_all 0 ⟨le_rfl, hΔ⟩
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · refine ⟨ContinuousLinearMap.id ℝ (AgentState N d),
      hasFDerivAt_agentFlowMap_zero K (Or.inl hreg₀), ?_⟩
    change |(LinearMap.id : AgentState N d →ₗ[ℝ] AgentState N d).det| = _
    simp
  let w₀ : Fin N → Fin N → ℝ := resolvedWeightMatrix K z₀.1 z₀.2 1
  let A₀ : AgentState N d →L[ℝ] AgentState N d := agentLinearFieldCLM w₀
  let U₀ : Set (AgentState N d) :=
    ⋂ (m : Fin N) (j : Fin N) (i : Fin N) (_ : m ≠ j) (_ : m ≠ i) (_ : j ≠ i)
      (_ : dist (z₀.1 m) (z₀.1 i) < dist (z₀.1 j) (z₀.1 i)),
      {p : AgentState N d | dist (p.1 m) (p.1 i) < dist (p.1 j) (p.1 i)}
  have hU₀_open : IsOpen U₀ := by
    refine isOpen_iInter_of_finite fun m ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt
        (((continuous_apply m).comp continuous_fst).dist
          ((continuous_apply i).comp continuous_fst))
        (((continuous_apply j).comp continuous_fst).dist
          ((continuous_apply i).comp continuous_fst))
  have hU₀_prop : ∀ z ∈ U₀,
      isRegularAgentState z.1 z.2 ∧
      agentLinearFieldCLM (resolvedWeightMatrix K z.1 z.2 1) = A₀ := by
    intro z hz
    simp only [U₀, mem_iInter, Set.mem_ofPred_eq] at hz
    have hreg_z : isRegularAgentState z.1 z.2 := fun m j i hmj hmi hji ↦ by
      rcases lt_or_gt_of_ne (hreg₀ m j i hmj hmi hji) with hlt | hgt
      · exact (hz m j i hmj hmi hji hlt).ne
      · exact (hz j m i hmj.symm hji hmi hgt).ne'
    refine ⟨hreg_z, agentLinearFieldCLM_congr_offDiag fun i j hji ↦ ?_⟩
    dsimp only [w₀]
    rw [resolvedWeightMatrix_def, resolvedWeightMatrix_def]
    dsimp only
    rw [resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg_z,
      resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg₀,
      rankMass_empiricalMeasureOfFintype, rankMass_empiricalMeasureOfFintype,
      dist_comm (z.1 i) (z.1 j), dist_comm (z₀.1 i) (z₀.1 j)]
    congr 4; ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hmi : m = i
    · subst hmi; simp [dist_nonneg]
    · by_cases hmj : m = j
      · subst hmj; simp
      · refine ⟨fun hle ↦ ?_, fun hle ↦
            (hz m j i hmj hmi hji (lt_of_le_of_ne hle (hreg₀ m j i hmj hmi hji))).le⟩
        have hlt_z := lt_of_le_of_ne hle (hreg_z m j i hmj hmi hji)
        by_contra hnot_le
        have hgt₀ : dist (z₀.1 j) (z₀.1 i) < dist (z₀.1 m) (z₀.1 i) := not_le.mp hnot_le
        linarith [hz j m i (Ne.symm hmj) hji hmi hgt₀]
  have hdet_A₀ : ∀ t : ℝ,
      (NormedSpace.exp (t • A₀)).toLinearMap.det =
        Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * t) :=
    fun t ↦ det_exp_smul_agentLinearFieldCLM_of_isRegularAgentState K hreg₀ 1 t
  have hA₀_fst : ∀ z : AgentState N d, (A₀ z).1 = z.2 := agentLinearFieldCLM_fst w₀
  generalize hA₀_gen : A₀ = B₀ at hU₀_prop hdet_A₀ hA₀_fst
  have htraj_cont : ContinuousOn (fun t ↦ (X t, V t)) (Ioo (-δ) (Δ + δ)) :=
    (continuousOn_pi.mpr fun i ↦ (htraj.1 i).1).prodMk
      (continuousOn_pi.mpr fun i ↦ (htraj.1 i).2)
  have hIcc_U₀ : ∀ s ∈ Icc 0 Δ, (X s, V s) ∈ U₀ := by
    intro s hs
    simp only [U₀, mem_iInter, Set.mem_ofPred_eq]
    intro m j i hmj hmi hji hlt₀
    by_contra hnot_lt
    have hge_s : 0 ≤ dist (X s m) (X s i) - dist (X s j) (X s i) :=
      sub_nonneg.mpr (not_lt.mp hnot_lt)
    have hlt_0 : dist (X 0 m) (X 0 i) - dist (X 0 j) (X 0 i) < 0 := by
      rw [hX0]; exact sub_neg.mpr hlt₀
    have hsub_s : Icc 0 s ⊆ Ioo (-δ) (Δ + δ) := fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
    have hd_cont : ContinuousOn (fun u ↦ dist (X u m) (X u i) - dist (X u j) (X u i)) (Icc 0 s) :=
      (continuous_dist.comp_continuousOn
        (((htraj.1 m).1.mono hsub_s).prodMk ((htraj.1 i).1.mono hsub_s))).sub
        (continuous_dist.comp_continuousOn
          (((htraj.1 j).1.mono hsub_s).prodMk ((htraj.1 i).1.mono hsub_s)))
    obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc hs.1 hd_cont ⟨hlt_0.le, hge_s⟩
    exact hreg_all u ⟨hu_Icc.1, hu_Icc.2.trans hs.2⟩ m j i hmj hmi hji (sub_eq_zero.mp hu_eq)
  have hc0 : ContinuousAt (fun t ↦ (X t, V t)) 0 :=
    htraj_cont.continuousAt (Ioo_mem_nhds (neg_lt_zero.mpr hδ) (by linarith))
  have hcΔ : ContinuousAt (fun t ↦ (X t, V t)) Δ :=
    htraj_cont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨η₁, hη₁, hb₁⟩ := Metric.eventually_nhds_iff.mp
    (hc0.preimage_mem_nhds (hU₀_open.mem_nhds (hIcc_U₀ 0 ⟨le_rfl, hΔ_pos.le⟩)))
  obtain ⟨η₂, hη₂, hb₂⟩ := Metric.eventually_nhds_iff.mp
    (hcΔ.preimage_mem_nhds (hU₀_open.mem_nhds (hIcc_U₀ Δ ⟨hΔ_pos.le, le_rfl⟩)))
  let η : ℝ := min (δ / 2) (min (η₁ / 2) (η₂ / 2))
  have hη_pos : 0 < η := lt_min (half_pos hδ) (lt_min (half_pos hη₁) (half_pos hη₂))
  have hwide_U₀ : ∀ s ∈ Icc (-η) (Δ + η), (X s, V s) ∈ U₀ := by
    intro s hs
    by_cases hs0 : s < 0
    · refine hb₁ ?_
      rw [Real.dist_eq, sub_zero, abs_of_neg hs0]
      have hle : η ≤ η₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hs.1]
    · by_cases hsΔ : Δ < s
      · refine hb₂ ?_
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsΔ)]
        have hle : η ≤ η₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith [hs.2]
      · exact hIcc_U₀ s ⟨not_lt.mp hs0, not_lt.mp hsΔ⟩
  have hexp_eq : ∀ s ∈ Icc (-η) (Δ + η), (X s, V s) = NormedSpace.exp (s • B₀) z₀ := by
    have hsub : Icc (-η) (Δ + η) ⊆ Ioo (-δ) (Δ + δ) := fun s hs ↦
      ⟨by linarith [hs.1, min_le_left (δ / 2) (min (η₁ / 2) (η₂ / 2))],
        by linarith [hs.2, min_le_left (δ / 2) (min (η₁ / 2) (η₂ / 2))]⟩
    have hd_sub : ∀ s ∈ Ioo (-η) (Δ + η),
        HasDerivAt (fun u ↦ (X u, V u)) (B₀ (X s, V s)) s := fun s hs ↦
      hasDerivAt_traj_of_linearField_eq htraj hA₀_fst
        (hsub (Ioo_subset_Icc_self hs)) (hU₀_prop _ (hwide_U₀ s (Ioo_subset_Icc_self hs))).1
        (resolvedAgentVelField_eq_snd_of_clm_eq K (X s, V s)
          (hU₀_prop (X s, V s) (hwide_U₀ s (Ioo_subset_Icc_self hs))).2)
    have heq := eq_exp_smul_of_linear_deriv_Icc (A := B₀) (γ := fun s ↦ (X s, V s))
      (neg_nonpos.mpr hη_pos.le) (by linarith) (htraj_cont.mono hsub) hd_sub
    intro s hs
    have hs_eq := heq s hs
    rwa [hX0, hV0] at hs_eq
  let Ψ : ℝ × AgentState N d → AgentState N d := fun p ↦ NormedSpace.exp (p.1 • B₀) p.2
  have hΨ_cont : Continuous Ψ := continuous_exp_smul_apply B₀
  obtain ⟨W, hW_open, hz₀_W, hW_tube⟩ := exists_open_tube_Icc (a := -η) (b := Δ + η)
    (hU₀_open.preimage hΨ_cont) z₀ fun s hs ↦ by
      change NormedSpace.exp (s • B₀) z₀ ∈ U₀
      rw [← hexp_eq s hs]
      exact hwide_U₀ s hs
  have hev : agentFlowMap K Δ =ᶠ[𝓝 z₀] fun z ↦ NormedSpace.exp (Δ • B₀) z := by
    filter_upwards [hW_open.mem_nhds hz₀_W] with z hz
    have htr_z : IsAgentTrajectory K (Ioo (-η) (Δ + η))
        (fun t ↦ (NormedSpace.exp (t • B₀) z).1)
        (fun t ↦ (NormedSpace.exp (t • B₀) z).2) :=
      exp_isAgentTrajectory_of_linearField_eq K z hA₀_fst fun t ht ↦
        ⟨(hU₀_prop _ (@hW_tube (t, z) ⟨Ioo_subset_Icc_self ht, hz⟩)).1,
          resolvedAgentVelField_eq_snd_of_clm_eq K (NormedSpace.exp (t • B₀) z)
            (hU₀_prop (NormedSpace.exp (t • B₀) z)
              (@hW_tube (t, z) ⟨Ioo_subset_Icc_self ht, hz⟩)).2⟩
    exact (agentFlowMap_apply_of_trajectory hΔ_pos.le (neg_lt_zero.mpr hη_pos)
      (by linarith) htr_z
      (by rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self])
      (by rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self])).2
  refine ⟨NormedSpace.exp (Δ • B₀),
    (NormedSpace.exp (Δ • B₀)).hasFDerivAt.congr_of_eventuallyEq hev, ?_⟩
  change |(NormedSpace.exp (Δ • B₀)).toLinearMap.det| = _
  rw [hdet_A₀ Δ, abs_of_pos (Real.exp_pos _)]

private lemma single_crossing_reference_data {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {Δ δ τ₀ r_c : ℝ} (hδ : 0 < δ) (hτ₀ : τ₀ ∈ Ioo 0 Δ)
    {z₀ z_c : AgentState N d} {X V : ℝ → AgentPos N d}
    (htraj : IsAgentTrajectory K (Ioo (-δ) (Δ + δ)) X V)
    (hX0 : X 0 = z₀.1) (hV0 : V 0 = z₀.2)
    (hz_c_eq : (X τ₀, V τ₀) = z_c) (hr_c : 0 < r_c)
    (htraj_in_ball : ∀ s ∈ Icc 0 Δ, (X s, V s) ∈ Metric.ball z_c (r_c / 2))
    (hreg_off : ∀ s ∈ Icc 0 Δ, s ≠ τ₀ → isRegularAgentState (X s) (V s))
    {h : AgentState N d → ℝ} {dh : AgentState N d →L[ℝ] ℝ}
    {A₁ A₂ : AgentState N d →L[ℝ] AgentState N d}
    (hA₁_fst : ∀ z : AgentState N d, (A₁ z).1 = z.2)
    (hA₂_fst : ∀ z : AgentState N d, (A₂ z).1 = z.2)
    (hh0 : h z_c = 0) (hh_cont : Continuous h) (hh_strict : HasStrictFDerivAt h dh z_c)
    (hA₁_ne : dh (A₁ z_c) ≠ 0)
    (htrans_val : ∀ w, dh (agentLinearFieldCLM w z_c) = dh (A₁ z_c))
    (hreg_iff : ∀ z ∈ Metric.ball z_c r_c, isRegularAgentState z.1 z.2 ↔ h z ≠ 0)
    (hvel_neg : ∀ z ∈ Metric.ball z_c r_c, h z < 0 →
      resolvedAgentVelField K z.1 z.2 1 = (A₁ z).2)
    (hvel_pos : ∀ z ∈ Metric.ball z_c r_c, 0 < h z →
      resolvedAgentVelField K z.1 z.2 1 = (A₂ z).2)
    (hz₀_neg : h z₀ < 0) :
    (∀ s ∈ Ico 0 τ₀, h (X s, V s) < 0) ∧
    (∀ s ∈ Icc 0 τ₀, (X s, V s) = NormedSpace.exp (s • A₁) z₀) ∧
    NormedSpace.exp (τ₀ • A₁) z₀ = z_c ∧
    0 < dh (A₁ z_c) ∧
    (∀ s ∈ Ioc τ₀ Δ, 0 < h (X s, V s)) ∧
    (∀ u ∈ Icc 0 (Δ - τ₀), (X (τ₀ + u), V (τ₀ + u)) = NormedSpace.exp (u • A₂) z_c) := by
  have htraj_cont : ContinuousOn (fun t ↦ (X t, V t)) (Ioo (-δ) (Δ + δ)) :=
    (continuousOn_pi.mpr fun i ↦ (htraj.1 i).1).prodMk
      (continuousOn_pi.mpr fun i ↦ (htraj.1 i).2)
  have hball_sub (z : AgentState N d) (hz : z ∈ Metric.ball z_c (r_c / 2)) :
      z ∈ Metric.ball z_c r_c :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (half_lt_self hr_c))
  have hh_lt_left : ∀ s ∈ Ico 0 τ₀, h (X s, V s) < 0 := by
    intro s hs
    by_contra hge
    have h0_s : h (X 0, V 0) < 0 := by rwa [hX0, hV0]
    have hsub : Icc 0 s ⊆ Ioo (-δ) (Δ + δ) := fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2, hs.2, hτ₀.2]⟩
    obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc hs.1
      (hh_cont.comp_continuousOn (htraj_cont.mono hsub)) ⟨h0_s.le, not_lt.mp hge⟩
    have hu_in0 : u ∈ Icc 0 Δ := ⟨hu_Icc.1, hu_Icc.2.trans (hs.2.le.trans hτ₀.2.le)⟩
    exact (hreg_iff _ (hball_sub _ (htraj_in_ball u hu_in0))).mp
      (hreg_off u hu_in0 (hu_Icc.2.trans_lt hs.2).ne) hu_eq
  have hexp_left : ∀ s ∈ Icc 0 τ₀, (X s, V s) = NormedSpace.exp (s • A₁) z₀ := by
    have hsub : Icc 0 τ₀ ⊆ Ioo (-δ) (Δ + δ) := fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2, hτ₀.2]⟩
    have hd_left : ∀ s ∈ Ioo 0 τ₀,
        HasDerivAt (fun u ↦ (X u, V u)) (A₁ (X s, V s)) s := fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 Δ := ⟨hs.1.le, hs.2.le.trans hτ₀.2.le⟩
      exact hasDerivAt_traj_of_linearField_eq htraj hA₁_fst
        (hsub (Ioo_subset_Icc_self hs)) (hreg_off s hs_Icc hs.2.ne)
        (hvel_neg (X s, V s) (hball_sub _ (htraj_in_ball s hs_Icc)) (hh_lt_left s ⟨hs.1.le, hs.2⟩))
    have heq := eq_exp_smul_of_linear_deriv_Icc (A := A₁) (γ := fun s ↦ (X s, V s))
      le_rfl hτ₀.1.le (htraj_cont.mono hsub) hd_left
    intro s hs
    have hs_eq := heq s hs
    rwa [hX0, hV0] at hs_eq
  have hz_c_exp : NormedSpace.exp (τ₀ • A₁) z₀ = z_c :=
    (hexp_left τ₀ ⟨hτ₀.1.le, le_rfl⟩).symm.trans hz_c_eq
  have hc_pos : 0 < dh (A₁ z_c) := by
    have hd_curve : HasDerivAt (fun s : ℝ ↦ h (NormedSpace.exp (s • A₁) z₀)) (dh (A₁ z_c)) τ₀ := by
      have hf : HasFDerivAt h dh (NormedSpace.exp (τ₀ • A₁) z₀) := by
        rw [hz_c_exp]; exact hh_strict.hasFDerivAt
      have hg : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A₁) z₀) (A₁ z_c) τ₀ := by
        have hg0 := hasDerivAt_exp_smul_apply A₁ z₀ τ₀
        rwa [hz_c_exp] at hg0
      exact hf.comp_hasDerivAt τ₀ hg
    have hnonneg : 0 ≤ dh (A₁ z_c) := by
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hd_curve.hasDerivWithinAt).mono_left
        (nhdsWithin_mono τ₀ fun s (hs : s ∈ Iio τ₀) ↦
          ⟨Set.mem_Iic.mpr hs.le, Set.mem_compl_singleton_iff.mpr hs.ne⟩)
      have : (𝓝[<] τ₀).NeBot := nhdsWithin_Iio_neBot le_rfl
      refine ge_of_tendsto hsl ?_
      filter_upwards [Ioo_mem_nhdsLT hτ₀.1] with s hs
      rw [slope_def_field, hz_c_exp, hh0, sub_zero, ← hexp_left s ⟨hs.1.le, hs.2.le⟩]
      exact div_nonneg_of_nonpos (hh_lt_left s ⟨hs.1.le, hs.2⟩).le (sub_neg.mpr hs.2).le
    exact lt_of_le_of_ne hnonneg hA₁_ne.symm
  set c_vel : ℝ := dh (A₁ z_c)
  have hh_gt_right : ∀ s ∈ Ioc τ₀ Δ, 0 < h (X s, V s) := by
    obtain ⟨δ_r, hδ_r, _, hreg_r⟩ := eventually_right_const_weights_of_isAgentTrajectory htraj
      (t₀ := τ₀) ⟨by linarith [hτ₀.1, hδ], by linarith [hτ₀.2, hδ]⟩
    have hdh_r : dh (agentLinearFieldCLM (resolvedWeightMatrix K (X τ₀) (V τ₀) 1) z_c) = c_vel :=
      htrans_val _
    generalize hAr_gen :
      agentLinearFieldCLM (d := d) (resolvedWeightMatrix K (X τ₀) (V τ₀) 1) = A_r at hreg_r hdh_r
    have hd_r0 : HasDerivAt (fun u : ℝ ↦ h (NormedSpace.exp (u • A_r) z_c)) c_vel 0 := by
      have hf : HasFDerivAt h dh (NormedSpace.exp ((0 : ℝ) • A_r) z_c) := by
        rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
        exact hh_strict.hasFDerivAt
      have hg : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A_r) z_c) (A_r z_c) 0 := by
        have hg0 := hasDerivAt_exp_smul_apply A_r z_c 0
        rwa [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hg0
      exact hdh_r ▸ hf.comp_hasDerivAt 0 hg
    obtain ⟨ε_r, hε_r, hb_r⟩ := Metric.eventually_nhds_iff.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp hd_r0 |>.eventually
        (Ioi_mem_nhds (half_lt_self hc_pos)) |> eventually_nhdsWithin_iff.mp)
    let η_r : ℝ := min (min (δ_r / 2) (ε_r / 2)) ((Δ - τ₀) / 2)
    have hη_r : 0 < η_r :=
      lt_min (lt_min (half_pos hδ_r) (half_pos hε_r)) (half_pos (sub_pos.mpr hτ₀.2))
    have hη_lt_δr : η_r < δ_r :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_r)
    have hη_lt_Δ : τ₀ + η_r ≤ Δ := by
      have hle : η_r ≤ (Δ - τ₀) / 2 := min_le_right _ _
      linarith [hτ₀.2]
    have heq_r : (X (τ₀ + η_r), V (τ₀ + η_r)) = NormedSpace.exp (η_r • A_r) z_c := by
      have hsub_r : Icc τ₀ (τ₀ + η_r) ⊆ Ioo (-δ) (Δ + δ) := fun u hu ↦
        ⟨by linarith [hu.1, hτ₀.1], by linarith [hu.2, hη_lt_Δ]⟩
      have hc_sh : ContinuousOn (fun u ↦ (X (τ₀ + u), V (τ₀ + u))) (Icc 0 η_r) :=
        htraj_cont.comp (continuous_const.add continuous_id).continuousOn fun u hu ↦
          hsub_r ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hd_sh : ∀ u ∈ Ioo 0 η_r,
          HasDerivAt (fun v ↦ (X (τ₀ + v), V (τ₀ + v))) (A_r (X (τ₀ + u), V (τ₀ + u))) u := by
        intro u hu
        have hd1 := (hreg_r (τ₀ + u) ⟨by linarith [hu.1], by linarith [hu.2, hη_lt_δr]⟩).2
        have hd2 : HasDerivAt (fun v : ℝ ↦ τ₀ + v) 1 u := by
          simpa using (hasDerivAt_id u).const_add τ₀
        simpa [Function.comp_def, one_smul] using HasDerivAt.scomp u hd1 hd2
      have heq_e :=
        eq_exp_smul_of_linear_deriv_Icc le_rfl hη_r.le hc_sh hd_sh η_r ⟨hη_r.le, le_rfl⟩
      rwa [add_zero, hz_c_eq] at heq_e
    have hs₁_gt : 0 < h (X (τ₀ + η_r), V (τ₀ + η_r)) := by
      rw [heq_r]
      have hsl := hb_r (y := η_r) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη_r]
        exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε_r)) hη_r.ne'
      simp only [zero_add, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hh0,
        sub_zero, smul_eq_mul] at hsl
      have hmul := mul_lt_mul_of_pos_left hsl hη_r
      rw [← mul_assoc, mul_inv_cancel₀ hη_r.ne', one_mul] at hmul
      linarith [mul_pos hη_r (half_pos hc_pos)]
    intro s hs
    by_contra hle0
    have hs_np : h (X s, V s) ≤ 0 := not_lt.mp hle0
    rcases le_total s (τ₀ + η_r) with hle_s | hge_s
    · have hsub : Icc s (τ₀ + η_r) ⊆ Ioo (-δ) (Δ + δ) := fun u hu ↦
        ⟨by linarith [hu.1, hs.1, hτ₀.1], by linarith [hu.2, hη_lt_Δ]⟩
      obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc hle_s
        (hh_cont.comp_continuousOn (htraj_cont.mono hsub)) ⟨hs_np, hs₁_gt.le⟩
      have hu_Icc0 : u ∈ Icc 0 Δ := ⟨by linarith [hu_Icc.1, hs.1, hτ₀.1], hu_Icc.2.trans hη_lt_Δ⟩
      exact (hreg_iff _ (hball_sub _ (htraj_in_ball u hu_Icc0))).mp
        (hreg_off u hu_Icc0 (hs.1.trans_le hu_Icc.1).ne') hu_eq
    · have hsub : Icc (τ₀ + η_r) s ⊆ Ioo (-δ) (Δ + δ) := fun u hu ↦
        ⟨by linarith [hu.1, hτ₀.1, hη_r], by linarith [hu.2, hs.2]⟩
      obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc' hge_s
        (hh_cont.comp_continuousOn (htraj_cont.mono hsub)) ⟨hs_np, hs₁_gt.le⟩
      have hu_Icc0 : u ∈ Icc 0 Δ :=
        ⟨by linarith [hu_Icc.1, hτ₀.1, hη_r], hu_Icc.2.trans hs.2⟩
      exact (hreg_iff _ (hball_sub _ (htraj_in_ball u hu_Icc0))).mp
        (hreg_off u hu_Icc0 (by linarith [hu_Icc.1, hη_r])) hu_eq
  have hexp_right : ∀ u ∈ Icc 0 (Δ - τ₀),
      (X (τ₀ + u), V (τ₀ + u)) = NormedSpace.exp (u • A₂) z_c := by
    have hsub : Icc τ₀ Δ ⊆ Ioo (-δ) (Δ + δ) := fun s hs ↦
      ⟨by linarith [hs.1, hτ₀.1], by linarith [hs.2]⟩
    have hc_sh : ContinuousOn (fun u ↦ (X (τ₀ + u), V (τ₀ + u))) (Icc 0 (Δ - τ₀)) :=
      htraj_cont.comp (continuous_const.add continuous_id).continuousOn fun u hu ↦
        hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hd_sh : ∀ u ∈ Ioo 0 (Δ - τ₀),
        HasDerivAt (fun v ↦ (X (τ₀ + v), V (τ₀ + v))) (A₂ (X (τ₀ + u), V (τ₀ + u))) u := by
      intro u hu
      have hs_Ioc : τ₀ + u ∈ Ioc τ₀ Δ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hd1 := hasDerivAt_traj_of_linearField_eq htraj hA₂_fst
        (hsub ⟨hs_Ioc.1.le, hs_Ioc.2⟩) (hreg_off _ ⟨by linarith [hs_Ioc.1, hτ₀.1], hs_Ioc.2⟩
          hs_Ioc.1.ne')
        (hvel_pos (X (τ₀ + u), V (τ₀ + u))
          (hball_sub _ (htraj_in_ball _ ⟨by linarith [hs_Ioc.1, hτ₀.1], hs_Ioc.2⟩))
          (hh_gt_right _ hs_Ioc))
      have hd2 : HasDerivAt (fun v : ℝ ↦ τ₀ + v) 1 u := by
        simpa using (hasDerivAt_id u).const_add τ₀
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp u hd1 hd2
    intro u hu
    have heq_e :=
      eq_exp_smul_of_linear_deriv_Icc le_rfl (sub_pos.mpr hτ₀.2).le hc_sh hd_sh u hu
    rwa [add_zero, hz_c_eq] at heq_e
  exact ⟨hh_lt_left, hexp_left, hz_c_exp, hc_pos, hh_gt_right, hexp_right⟩

private lemma switchedExp_glue_at_y {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    {Δ η₀ δ_loc τ_y r_c : ℝ} (hΔ : 0 < Δ) (hη₀ : 0 < η₀) (hδ_loc : 0 < δ_loc)
    (hτ_pos : 0 < τ_y) (hτ_lt_Δ : τ_y < Δ)
    {y z_c : AgentState N d} {h : AgentState N d → ℝ}
    {A₁ A₂ : AgentState N d →L[ℝ] AgentState N d}
    (hA₁_fst : ∀ z : AgentState N d, (A₁ z).1 = z.2)
    (hA₂_fst : ∀ z : AgentState N d, (A₂ z).1 = z.2)
    (hh_cont : Continuous h)
    (hball_om : ∀ z ∈ Metric.ball z_c r_c,
      isRegularAgentState z.1 z.2 ∨ isIsoRankRegularStateExt z.1 z.2)
    (hreg_iff : ∀ z ∈ Metric.ball z_c r_c, isRegularAgentState z.1 z.2 ↔ h z ≠ 0)
    (hvel_neg : ∀ z ∈ Metric.ball z_c r_c, h z < 0 →
      resolvedAgentVelField K z.1 z.2 1 = (A₁ z).2)
    (hvel_pos : ∀ z ∈ Metric.ball z_c r_c, 0 < h z →
      resolvedAgentVelField K z.1 z.2 1 = (A₂ z).2)
    (htr_pre : IsAgentTrajectory K (Ioo (-η₀) τ_y)
      (fun s ↦ (NormedSpace.exp (s • A₁) y).1) (fun s ↦ (NormedSpace.exp (s • A₁) y).2))
    (hz_sw_ball : NormedSpace.exp (τ_y • A₁) y ∈ Metric.ball z_c r_c)
    (hΦ₁_pos_after : ∀ u : ℝ, 0 < u → u ≤ δ_loc / 2 →
      0 < h (NormedSpace.exp ((τ_y + u) • A₁) y))
    (htr_post : IsAgentTrajectory K (Ioo τ_y (Δ + η₀))
      (fun t ↦ (NormedSpace.exp ((t - τ_y) • A₂) (NormedSpace.exp (τ_y • A₁) y)).1)
      (fun t ↦ (NormedSpace.exp ((t - τ_y) • A₂) (NormedSpace.exp (τ_y • A₁) y)).2)) :
    agentFlowMap K Δ y =
      NormedSpace.exp ((Δ - τ_y) • A₂) (NormedSpace.exp (τ_y • A₁) y) := by
  let Φ₁ (p : ℝ × AgentState N d) : AgentState N d := NormedSpace.exp (p.1 • A₁) p.2
  let Φ₂ (p : ℝ × AgentState N d) : AgentState N d := NormedSpace.exp (p.1 • A₂) p.2
  let z_sw : AgentState N d := Φ₁ (τ_y, y)
  have htend_pre : Tendsto (fun s ↦ Φ₁ (s, y)) (𝓝[<] τ_y) (𝓝 z_sw) :=
    ((continuous_exp_smul_apply A₁).continuousAt.comp
      (continuousAt_id.prodMk continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨δ_ext, hδ_ext, X_ext, V_ext, htr_ext, hag_ext, hX_sw, hV_sw⟩ :=
    agentTrajectory_extend_right_of_tendsto (by linarith) htr_pre htend_pre
      (hball_om _ hz_sw_ball)
  have hext_cont : ContinuousAt (fun t ↦ (X_ext t, V_ext t)) τ_y :=
    ((continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).1).prodMk
      (continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).2)).continuousAt
      (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ_eb, hδ_eb, hb_eb⟩ := Metric.eventually_nhds_iff.mp
    (hext_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by rw [hX_sw, hV_sw]; exact hz_sw_ball)))
  obtain ⟨δ_er, hδ_er, _, hreg_er0⟩ := eventually_right_const_weights_of_isAgentTrajectory htr_ext
    (t₀ := τ_y) ⟨by linarith, by linarith⟩
  have hreg_er : ∀ t ∈ Ioo τ_y (τ_y + δ_er), isRegularAgentState (X_ext t) (V_ext t) :=
    fun t ht ↦ (hreg_er0 t ht).1
  clear hreg_er0
  let η_ov : ℝ := min (min (δ_ext / 2) (δ_eb / 2))
    (min (δ_er / 2) ((Δ + η₀ - τ_y) / 2))
  have hη_ov : 0 < η_ov :=
    lt_min (lt_min (half_pos hδ_ext) (half_pos hδ_eb))
      (lt_min (half_pos hδ_er) (half_pos (by linarith)))
  have hη_ov_ext : η_ov < δ_ext :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_ext)
  have hη_ov_post : τ_y + η_ov < Δ + η₀ := by
    have hle : η_ov ≤ (Δ + η₀ - τ_y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hη_le_eb : η_ov ≤ δ_eb / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_er : η_ov ≤ δ_er / 2 := (min_le_right _ _).trans (min_le_left _ _)
  let u₁ : ℝ := min (η_ov / 2) (δ_loc / 2)
  have hu₁_pos : 0 < u₁ := lt_min (half_pos hη_ov) (half_pos hδ_loc)
  have hu₁_le_ov : u₁ ≤ η_ov := (min_le_left _ _).trans (half_lt_self hη_ov).le
  have hh_ext_pos : ∀ u ∈ Ioc 0 u₁, 0 < h (X_ext (τ_y + u), V_ext (τ_y + u)) := by
    by_contra hnot_all
    push Not at hnot_all
    obtain ⟨u_bad, hu_bad, hle_bad⟩ := hnot_all
    have hall_neg : ∀ u ∈ Ioc 0 u₁, h (X_ext (τ_y + u), V_ext (τ_y + u)) < 0 := by
      intro u hu
      have hne_0 : ∀ v ∈ Ioc 0 u₁, h (X_ext (τ_y + v), V_ext (τ_y + v)) ≠ 0 := by
        intro v hv
        have hv_er : τ_y + v ∈ Ioo τ_y (τ_y + δ_er) :=
          ⟨lt_add_of_pos_right τ_y hv.1, by linarith [hv.2, hu₁_le_ov, hη_le_er, hδ_er]⟩
        have hv_eb : dist (τ_y + v) τ_y < δ_eb := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hv.1]
          linarith [hv.2, hu₁_le_ov, hη_le_eb, hδ_eb]
        exact (hreg_iff _ (hb_eb hv_eb)).mp (hreg_er _ hv_er)
      have hbad_lt : h (X_ext (τ_y + u_bad), V_ext (τ_y + u_bad)) < 0 :=
        lt_of_le_of_ne hle_bad (hne_0 u_bad hu_bad)
      by_contra hge0
      have hu_gt : 0 < h (X_ext (τ_y + u), V_ext (τ_y + u)) :=
        lt_of_le_of_ne (not_lt.mp hge0) (hne_0 u hu).symm
      rcases le_total u_bad u with hbu | hub
      · have hc : ContinuousOn (fun v ↦ h (X_ext (τ_y + v), V_ext (τ_y + v)))
            (Icc u_bad u) :=
          hh_cont.comp_continuousOn
            (((continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).1).prodMk
              (continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).2)).comp
              (continuous_const.add continuous_id).continuousOn fun v hv ↦
                ⟨by linarith [hv.1, hu_bad.1], by linarith [hv.2, hu.2, hu₁_le_ov, hη_ov_ext]⟩)
        obtain ⟨v, hv_Icc, hv_eq⟩ := intermediate_value_Icc hbu hc ⟨hbad_lt.le, hu_gt.le⟩
        exact hne_0 v ⟨hu_bad.1.trans_le hv_Icc.1, hv_Icc.2.trans hu.2⟩ hv_eq
      · have hc : ContinuousOn (fun v ↦ h (X_ext (τ_y + v), V_ext (τ_y + v)))
            (Icc u u_bad) :=
          hh_cont.comp_continuousOn
            (((continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).1).prodMk
              (continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).2)).comp
              (continuous_const.add continuous_id).continuousOn fun v hv ↦
                ⟨by linarith [hv.1, hu.1], by linarith [hv.2, hu_bad.2, hu₁_le_ov, hη_ov_ext]⟩)
        obtain ⟨v, hv_Icc, hv_eq⟩ := intermediate_value_Icc' hub hc ⟨hbad_lt.le, hu_gt.le⟩
        exact hne_0 v ⟨hu.1.trans_le hv_Icc.1, hv_Icc.2.trans hu_bad.2⟩ hv_eq
    have heq_A₁ : (X_ext (τ_y + u₁), V_ext (τ_y + u₁)) = Φ₁ (τ_y + u₁, y) := by
      have hc_u₁ : ContinuousOn (fun u ↦ (X_ext (τ_y + u), V_ext (τ_y + u))) (Icc 0 u₁) :=
        ((continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).1).prodMk
          (continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).2)).comp
          (continuous_const.add continuous_id).continuousOn fun u hu ↦
            ⟨by linarith [hu.1], by linarith [hu.2, hu₁_le_ov, hη_ov_ext]⟩
      have hd_u₁ : ∀ u ∈ Ioo 0 u₁, HasDerivAt
          (fun v ↦ (X_ext (τ_y + v), V_ext (τ_y + v)))
          (A₁ (X_ext (τ_y + u), V_ext (τ_y + u))) u := by
        intro u hu
        have hu_er : τ_y + u ∈ Ioo τ_y (τ_y + δ_er) :=
          ⟨lt_add_of_pos_right τ_y hu.1, by linarith [hu.2, hu₁_le_ov, hη_le_er, hδ_er]⟩
        have hu_eb : dist (τ_y + u) τ_y < δ_eb := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu.1]
          linarith [hu.2, hu₁_le_ov, hη_le_eb, hδ_eb]
        have hd1 := hasDerivAt_traj_of_linearField_eq htr_ext hA₁_fst
          ⟨by linarith [hu.1], by linarith [hu.2, hu₁_le_ov, hη_ov_ext]⟩
          (hreg_er _ hu_er)
          (hvel_neg (X_ext (τ_y + u), V_ext (τ_y + u))
            (hb_eb hu_eb) (hall_neg u ⟨hu.1, hu.2.le⟩))
        have hd2 : HasDerivAt (fun v : ℝ ↦ τ_y + v) 1 u := by
          simpa using (hasDerivAt_id u).const_add τ_y
        simpa [Function.comp_def, one_smul] using HasDerivAt.scomp u hd1 hd2
      have hexp1 := eq_exp_smul_of_linear_deriv_Icc le_rfl hu₁_pos.le hc_u₁ hd_u₁
        u₁ ⟨hu₁_pos.le, le_rfl⟩
      rw [add_zero, hX_sw, hV_sw] at hexp1
      rw [hexp1]
      dsimp only [z_sw, Φ₁]
      have hrad (B : AgentState N d →L[ℝ] AgentState N d) :
          B ∈ Metric.eball (0 : AgentState N d →L[ℝ] AgentState N d)
            (NormedSpace.expSeries ℝ (AgentState N d →L[ℝ] AgentState N d)).radius :=
        (NormedSpace.expSeries_radius_eq_top ℝ (AgentState N d →L[ℝ] AgentState N d)).symm ▸
          edist_lt_top _ _
      have hmul := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
        (((Commute.refl A₁).smul_left u₁).smul_right τ_y) (hrad _) (hrad _)
      rw [← add_smul, add_comm] at hmul
      exact (DFunLike.congr_fun hmul y).symm
    have hpos_u₁ := hΦ₁_pos_after u₁ hu₁_pos (min_le_right _ _)
    have hneg_u₁ : h (NormedSpace.exp ((τ_y + u₁) • A₁) y) < 0 := by
      change h (Φ₁ (τ_y + u₁, y)) < 0
      rw [← heq_A₁]
      exact hall_neg u₁ ⟨hu₁_pos, le_rfl⟩
    linarith
  have heq_mid : (X_ext (τ_y + u₁ / 2), V_ext (τ_y + u₁ / 2)) =
      Φ₂ (u₁ / 2, z_sw) := by
    have hc_u₁ : ContinuousOn (fun u ↦ (X_ext (τ_y + u), V_ext (τ_y + u))) (Icc 0 u₁) :=
      ((continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).1).prodMk
        (continuousOn_pi.mpr fun i ↦ (htr_ext.1 i).2)).comp
        (continuous_const.add continuous_id).continuousOn fun u hu ↦
          ⟨by linarith [hu.1], by linarith [hu.2, hu₁_le_ov, hη_ov_ext]⟩
    have hd_u₁ : ∀ u ∈ Ioo 0 u₁, HasDerivAt
        (fun v ↦ (X_ext (τ_y + v), V_ext (τ_y + v)))
        (A₂ (X_ext (τ_y + u), V_ext (τ_y + u))) u := by
      intro u hu
      have hu_er : τ_y + u ∈ Ioo τ_y (τ_y + δ_er) :=
        ⟨lt_add_of_pos_right τ_y hu.1, by linarith [hu.2, hu₁_le_ov, hη_le_er, hδ_er]⟩
      have hu_eb : dist (τ_y + u) τ_y < δ_eb := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu.1]
        linarith [hu.2, hu₁_le_ov, hη_le_eb, hδ_eb]
      have hd1 := hasDerivAt_traj_of_linearField_eq htr_ext hA₂_fst
        ⟨by linarith [hu.1], by linarith [hu.2, hu₁_le_ov, hη_ov_ext]⟩
        (hreg_er _ hu_er)
        (hvel_pos (X_ext (τ_y + u), V_ext (τ_y + u))
          (hb_eb hu_eb) (hh_ext_pos u ⟨hu.1, hu.2.le⟩))
      have hd2 : HasDerivAt (fun v : ℝ ↦ τ_y + v) 1 u := by
        simpa using (hasDerivAt_id u).const_add τ_y
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp u hd1 hd2
    have heq_e := eq_exp_smul_of_linear_deriv_Icc le_rfl hu₁_pos.le hc_u₁ hd_u₁
      (u₁ / 2) ⟨(half_pos hu₁_pos).le, (half_lt_self hu₁_pos).le⟩
    rwa [add_zero, hX_sw, hV_sw] at heq_e
  have htr_ext_r :=
    agentTrajectory_restr_Ioo (a₂ := -η₀) (b₂ := τ_y + u₁) le_rfl (by linarith) htr_ext
  obtain ⟨hgl, hag1, hag2⟩ := agentTrajectory_glue_Ioo
    (a := -η₀) (b := τ_y + u₁) (c := τ_y) (d_end := Δ + η₀)
    (by linarith) (by linarith) (by linarith [hu₁_le_ov, hη_ov_post])
    htr_ext_r htr_post (t₀ := τ_y + u₁ / 2)
    ⟨by linarith, by linarith⟩
    ((congrArg Prod.fst heq_mid).trans (by dsimp only [Φ₂]; rw [add_sub_cancel_left]))
    ((congrArg Prod.snd heq_mid).trans (by dsimp only [Φ₂]; rw [add_sub_cancel_left]))
  have h0_gl := hag1 0 ⟨neg_lt_zero.mpr hη₀, by linarith⟩
  have h0_pre := hag_ext 0 ⟨neg_lt_zero.mpr hη₀, hτ_pos⟩
  have hΔ_gl := hag2 Δ ⟨hτ_lt_Δ, lt_add_of_pos_right Δ hη₀⟩
  have hmap_y := (agentFlowMap_apply_of_trajectory (z₀ := y) hΔ.le (neg_lt_zero.mpr hη₀)
    (lt_add_of_pos_right Δ hη₀) hgl
    (h0_gl.1.trans (h0_pre.1.trans
      (by rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self])))
    (h0_gl.2.trans (h0_pre.2.trans
      (by rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self])))).2
  dsimp only at hΔ_gl
  rw [hmap_y, hΔ_gl.1, hΔ_gl.2]

private lemma eventuallyEq_agentFlowMap_switchedExp {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {Δ τ₀ r_c : ℝ} (hΔ : 0 < Δ) (hτ₀ : τ₀ ∈ Ioo 0 Δ)
    {z₀ z_c : AgentState N d} {X V : ℝ → AgentPos N d}
    (hX0 : X 0 = z₀.1) (hV0 : V 0 = z₀.2) (hr_c : 0 < r_c)
    (hball_om : ∀ z ∈ Metric.ball z_c r_c,
      isRegularAgentState z.1 z.2 ∨ isIsoRankRegularStateExt z.1 z.2)
    (htraj_in_ball : ∀ s ∈ Icc 0 Δ, (X s, V s) ∈ Metric.ball z_c (r_c / 2))
    {h : AgentState N d → ℝ} {dh : AgentState N d →L[ℝ] ℝ}
    {A₁ A₂ : AgentState N d →L[ℝ] AgentState N d}
    (hA₁_fst : ∀ z : AgentState N d, (A₁ z).1 = z.2)
    (hA₂_fst : ∀ z : AgentState N d, (A₂ z).1 = z.2)
    (hh_cont : Continuous h) (hh_strict : HasStrictFDerivAt h dh z_c)
    (hreg_iff : ∀ z ∈ Metric.ball z_c r_c, isRegularAgentState z.1 z.2 ↔ h z ≠ 0)
    (hvel_neg : ∀ z ∈ Metric.ball z_c r_c, h z < 0 →
      resolvedAgentVelField K z.1 z.2 1 = (A₁ z).2)
    (hvel_pos : ∀ z ∈ Metric.ball z_c r_c, 0 < h z →
      resolvedAgentVelField K z.1 z.2 1 = (A₂ z).2)
    (hz₀_neg : h z₀ < 0)
    (hh_lt_left : ∀ s ∈ Ico 0 τ₀, h (X s, V s) < 0)
    (hexp_left : ∀ s ∈ Icc 0 τ₀, (X s, V s) = NormedSpace.exp (s • A₁) z₀)
    (hz_c_exp : NormedSpace.exp (τ₀ • A₁) z₀ = z_c)
    (hc_pos : 0 < dh (A₁ z_c))
    (hc_eq : dh (A₁ z_c) = dh (A₂ z_c))
    (hh_gt_right : ∀ s ∈ Ioc τ₀ Δ, 0 < h (X s, V s))
    (hexp_right : ∀ u ∈ Icc 0 (Δ - τ₀),
      (X (τ₀ + u), V (τ₀ + u)) = NormedSpace.exp (u • A₂) z_c)
    (hDΦ₁_vel :
      ((NormedSpace.exp (τ₀ • A₁)).comp
        (ContinuousLinearMap.snd ℝ ℝ (AgentState N d) +
          (ContinuousLinearMap.fst ℝ ℝ (AgentState N d)).smulRight (A₁ z₀))) (1, 0) = A₁ z_c)
    {τ_sw : AgentState N d → ℝ} {U_sw : Set (AgentState N d)}
    (hU_sw_open : IsOpen U_sw) (hz₀_U_sw : z₀ ∈ U_sw)
    (hτ_z₀ : τ_sw z₀ = τ₀) (hτ_cont : ContinuousAt τ_sw z₀)
    (hτ_zero_on : ∀ y ∈ U_sw, h (NormedSpace.exp (τ_sw y • A₁) y) = 0) :
    agentFlowMap K Δ =ᶠ[𝓝 z₀]
      fun y ↦ NormedSpace.exp ((Δ - τ_sw y) • A₂) (NormedSpace.exp (τ_sw y • A₁) y) := by
  have hball_sub (z : AgentState N d) (hz : z ∈ Metric.ball z_c (r_c / 2)) :
      z ∈ Metric.ball z_c r_c :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (half_lt_self hr_c))
  set c_vel : ℝ := dh (A₁ z_c)
  let Φ₁ (p : ℝ × AgentState N d) : AgentState N d := NormedSpace.exp (p.1 • A₁) p.2
  let Φ₂ (p : ℝ × AgentState N d) : AgentState N d := NormedSpace.exp (p.1 • A₂) p.2
  have hΦ₁_strict := hasStrictFDerivAt_exp_smul_apply A₁ τ₀ z₀
  let F₁ (p : ℝ × AgentState N d) : ℝ := h (Φ₁ p)
  let DF₁ := dh.comp ((NormedSpace.exp (τ₀ • A₁)).comp
    (ContinuousLinearMap.snd ℝ ℝ (AgentState N d) +
      (ContinuousLinearMap.fst ℝ ℝ (AgentState N d)).smulRight (A₁ z₀)))
  have hF₁_strict : HasStrictFDerivAt F₁ DF₁ (τ₀, z₀) :=
    (show HasStrictFDerivAt h dh (Φ₁ (τ₀, z₀)) by
      dsimp only [Φ₁]; rwa [hz_c_exp]).comp (τ₀, z₀) hΦ₁_strict
  have hDF₁_vel : DF₁ (1, 0) = c_vel := by
    change dh (((NormedSpace.exp (τ₀ • A₁)).comp _) (1, 0)) = c_vel
    rw [hDΦ₁_vel]
  generalize DF₁ = L₁ at hF₁_strict hDF₁_vel
  obtain ⟨δ_F₁, hδ_F₁, hb_F₁⟩ := Metric.eventually_nhds_iff.mp
    (isLittleO_iff.mp hF₁_strict.isLittleO (half_pos hc_pos))
  clear hΦ₁_strict hF₁_strict
  let F₂ (p : ℝ × AgentState N d) : ℝ := h (Φ₂ p)
  have hΦ₂_strict0 := hasStrictFDerivAt_exp_smul_apply A₂ 0 z_c
  let DF₂ := dh.comp ((NormedSpace.exp ((0 : ℝ) • A₂)).comp
    (ContinuousLinearMap.snd ℝ ℝ (AgentState N d) +
      (ContinuousLinearMap.fst ℝ ℝ (AgentState N d)).smulRight (A₂ z_c)))
  have hF₂_strict : HasStrictFDerivAt F₂ DF₂ (0, z_c) :=
    (show HasStrictFDerivAt h dh (Φ₂ (0, z_c)) by
      dsimp only [Φ₂]; rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
      exact hh_strict).comp (0, z_c) hΦ₂_strict0
  have hDF₂_vel : DF₂ (1, 0) = c_vel := by
    change dh (NormedSpace.exp ((0 : ℝ) • A₂) ((0 : AgentState N d) + (1 : ℝ) • A₂ z_c)) = c_vel
    rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self, zero_add, one_smul, ← hc_eq]
  generalize DF₂ = L₂ at hF₂_strict hDF₂_vel
  obtain ⟨δ_F₂, hδ_F₂, hb_F₂⟩ := Metric.eventually_nhds_iff.mp
    (isLittleO_iff.mp hF₂_strict.isLittleO (half_pos hc_pos))
  clear hΦ₂_strict0 hF₂_strict
  have hΦ₁_cont : Continuous Φ₁ := continuous_exp_smul_apply A₁
  have hΦ₂_cont : Continuous Φ₂ := continuous_exp_smul_apply A₂
  let U_neg_ball : Set (AgentState N d) := Metric.ball z_c r_c ∩ {z | h z < 0}
  have hU_neg_open : IsOpen U_neg_ball :=
    Metric.isOpen_ball.inter (isOpen_lt hh_cont continuous_const)
  let U_pos_ball : Set (AgentState N d) := Metric.ball z_c r_c ∩ {z | 0 < h z}
  have hU_pos_open : IsOpen U_pos_ball :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const hh_cont)
  have hc_exp1_0 : ContinuousAt (fun s : ℝ ↦ Φ₁ (s, z₀)) 0 :=
    hΦ₁_cont.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  have hz₀_neg_ball : Φ₁ (0, z₀) ∈ U_neg_ball := by
    dsimp only [Φ₁]; rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    have h0_in := htraj_in_ball 0 ⟨le_rfl, hΔ.le⟩
    rw [hX0, hV0] at h0_in; exact ⟨hball_sub z₀ h0_in, hz₀_neg⟩
  obtain ⟨η_l, hη_l, hb_l⟩ := Metric.eventually_nhds_iff.mp
    (hc_exp1_0.preimage_mem_nhds (hU_neg_open.mem_nhds hz₀_neg_ball))
  have hc_exp2_end : ContinuousAt (fun u : ℝ ↦ Φ₂ (u, z_c)) (Δ - τ₀) :=
    hΦ₂_cont.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  have hzc_end_pos : Φ₂ (Δ - τ₀, z_c) ∈ U_pos_ball := by
    have heq_Δ := hexp_right (Δ - τ₀) ⟨(sub_pos.mpr hτ₀.2).le, le_rfl⟩
    rw [add_sub_cancel] at heq_Δ
    change NormedSpace.exp ((Δ - τ₀) • A₂) z_c ∈ U_pos_ball
    rw [← heq_Δ]
    exact ⟨hball_sub _ (htraj_in_ball Δ ⟨hΔ.le, le_rfl⟩), hh_gt_right Δ ⟨hτ₀.2, le_rfl⟩⟩
  obtain ⟨η_u, hη_u, hb_u⟩ := Metric.eventually_nhds_iff.mp
    (hc_exp2_end.preimage_mem_nhds (hU_pos_open.mem_nhds hzc_end_pos))
  have hc_exp1_τ₀ : ContinuousAt (fun s : ℝ ↦ Φ₁ (s, z₀)) τ₀ :=
    hΦ₁_cont.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨η_c1, hη_c1, hb_c1⟩ := Metric.eventually_nhds_iff.mp
    (hc_exp1_τ₀.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by dsimp only [Φ₁]; rw [hz_c_exp]; exact Metric.mem_ball_self hr_c)))
  have hc_exp2_0 : ContinuousAt (fun u : ℝ ↦ Φ₂ (u, z_c)) 0 :=
    hΦ₂_cont.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨η_c2, hη_c2, hb_c2⟩ := Metric.eventually_nhds_iff.mp
    (hc_exp2_0.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by dsimp only [Φ₂]; rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
          exact Metric.mem_ball_self hr_c)))
  let η₀ : ℝ := min (η_l / 2) (η_u / 3)
  have hη₀ : 0 < η₀ := lt_min (half_pos hη_l) (by positivity)
  have hη₀_le_l : η₀ ≤ η_l / 2 := min_le_left _ _
  have hη₀_le_u : η₀ ≤ η_u / 3 := min_le_right _ _
  generalize η₀ = e₀ at hη₀ hη₀_le_l hη₀_le_u
  let δ_loc : ℝ := min (min (δ_F₁ / 3) (δ_F₂ / 3))
    (min (min (τ₀ / 2) ((Δ - τ₀) / 2)) (min (η_c1 / 2) (min (η_c2 / 2) (η_u / 3))))
  have hδ_loc : 0 < δ_loc :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (half_pos hτ₀.1) (half_pos (sub_pos.mpr hτ₀.2)))
        (lt_min (half_pos hη_c1) (lt_min (half_pos hη_c2) (by positivity))))
  have hδ_le_F₁ : δ_loc ≤ δ_F₁ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_F₂ : δ_loc ≤ δ_F₂ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_τ₀ : δ_loc ≤ τ₀ / 2 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_le_Δ : δ_loc ≤ (Δ - τ₀) / 2 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_le_c1 : δ_loc ≤ η_c1 / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_c2 : δ_loc ≤ η_c2 / 2 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_ηu : δ_loc ≤ η_u / 3 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  generalize δ_loc = d_loc at hδ_loc hδ_le_F₁ hδ_le_F₂ hδ_le_τ₀ hδ_le_Δ hδ_le_c1 hδ_le_c2 hδ_le_ηu
  obtain ⟨W₁a, hW₁a_open, hz₀_W₁a, hW₁a_tube⟩ := exists_open_tube_Icc
    (a := -e₀) (b := τ₀ - d_loc) (hU_neg_open.preimage hΦ₁_cont) z₀ fun s hs ↦ by
      by_cases hs0 : s < 0
      · refine hb_l ?_
        rw [Real.dist_eq, sub_zero, abs_of_neg hs0]; linarith [hs.1, hη₀_le_l]
      · have hs_Ico : s ∈ Ico 0 τ₀ := ⟨not_lt.mp hs0, by linarith [hs.2]⟩
        change NormedSpace.exp (s • A₁) z₀ ∈ U_neg_ball
        rw [← hexp_left s ⟨hs_Ico.1, hs_Ico.2.le⟩]
        exact ⟨hball_sub _ (htraj_in_ball s ⟨hs_Ico.1, hs_Ico.2.le.trans hτ₀.2.le⟩),
          hh_lt_left s hs_Ico⟩
  obtain ⟨W₁b, hW₁b_open, hz₀_W₁b, hW₁b_tube⟩ := exists_open_tube_Icc
    (a := -e₀) (b := τ₀ + d_loc) (Metric.isOpen_ball.preimage hΦ₁_cont) z₀ fun s hs ↦ by
      by_cases hs0 : s < 0
      · refine (hb_l ?_).1
        rw [Real.dist_eq, sub_zero, abs_of_neg hs0]; linarith [hs.1, hη₀_le_l]
      · by_cases hsτ : s ≤ τ₀
        · change NormedSpace.exp (s • A₁) z₀ ∈ Metric.ball z_c r_c
          rw [← hexp_left s ⟨not_lt.mp hs0, hsτ⟩]
          exact hball_sub _ (htraj_in_ball s ⟨not_lt.mp hs0, hsτ.trans hτ₀.2.le⟩)
        · refine hb_c1 ?_
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp hsτ))]; linarith [hs.2]
  obtain ⟨W₂a, hW₂a_open, hzc_W₂a, hW₂a_tube⟩ := exists_open_tube_Icc
    (a := d_loc / 2) (b := Δ - τ₀ + e₀ + d_loc)
    (hU_pos_open.preimage hΦ₂_cont) z_c fun u hu ↦ by
      by_cases hu_end : u ≤ Δ - τ₀
      · have heq_u := hexp_right u ⟨by linarith [hu.1], hu_end⟩
        change NormedSpace.exp (u • A₂) z_c ∈ U_pos_ball
        rw [← heq_u]
        exact ⟨hball_sub _ (htraj_in_ball (τ₀ + u) ⟨by linarith [hu.1, hτ₀.1], by linarith⟩),
          hh_gt_right (τ₀ + u) ⟨by linarith [hu.1], by linarith⟩⟩
      · refine hb_u ?_
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp hu_end))]; linarith [hu.2, hη₀_le_u]
  obtain ⟨W₂b, hW₂b_open, hzc_W₂b, hW₂b_tube⟩ := exists_open_tube_Icc
    (a := 0) (b := Δ - τ₀ + e₀ + d_loc)
    (Metric.isOpen_ball.preimage hΦ₂_cont) z_c fun u hu ↦ by
      by_cases hu0 : u < d_loc / 2
      · refine hb_c2 ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu0]
      · exact (hW₂a_tube ⟨⟨not_lt.mp hu0, hu.2⟩, hzc_W₂a⟩).1
  clear hb_l hb_u hb_c1 hb_c2 hc_exp1_0 hc_exp2_end hc_exp1_τ₀ hc_exp2_0 hz₀_neg_ball hzc_end_pos
    hη₀_le_l hη₀_le_u hδ_le_c1 hδ_le_c2 hδ_le_ηu
  let z_sw (y : AgentState N d) : AgentState N d := Φ₁ (τ_sw y, y)
  have hz_sw_cont : ContinuousAt z_sw z₀ :=
    hΦ₁_cont.continuousAt.comp (hτ_cont.prodMk continuousAt_id)
  have hz_sw_z₀ : z_sw z₀ = z_c := by dsimp only [z_sw, Φ₁]; rw [hτ_z₀, hz_c_exp]
  have htarget_zc : W₂a ∩ W₂b ∩ Metric.ball z_c d_loc ∈ 𝓝 (z_sw z₀) := by
    rw [hz_sw_z₀]
    exact ((hW₂a_open.inter hW₂b_open).inter Metric.isOpen_ball).mem_nhds
      ⟨⟨hzc_W₂a, hzc_W₂b⟩, Metric.mem_ball_self hδ_loc⟩
  have hτ_ball_nhds : Metric.ball τ₀ (d_loc / 2) ∈ 𝓝 (τ_sw z₀) := by
    rw [hτ_z₀]; exact Metric.ball_mem_nhds τ₀ (half_pos hδ_loc)
  have hd_F₁ : d_loc < δ_F₁ := by linarith [hδ_le_F₁, hδ_F₁]
  have hd_F₂ : d_loc < δ_F₂ := by linarith [hδ_le_F₂, hδ_F₂]
  have hev_W : ∀ᶠ y in 𝓝 z₀,
      y ∈ U_sw ∧ y ∈ W₁a ∧ y ∈ W₁b ∧ dist y z₀ < d_loc ∧
      |τ_sw y - τ₀| < d_loc / 2 ∧
      z_sw y ∈ W₂a ∧ z_sw y ∈ W₂b ∧ dist (z_sw y) z_c < d_loc := by
    filter_upwards [hU_sw_open.mem_nhds hz₀_U_sw, hW₁a_open.mem_nhds hz₀_W₁a,
      hW₁b_open.mem_nhds hz₀_W₁b, Metric.ball_mem_nhds z₀ hδ_loc,
      hτ_cont.preimage_mem_nhds hτ_ball_nhds,
      hz_sw_cont.preimage_mem_nhds htarget_zc] with y hyU hy1a hy1b hyB hτB hzB
    exact ⟨hyU, hy1a, hy1b, Metric.mem_ball.mp hyB,
      by simpa [Metric.mem_ball, Real.dist_eq] using hτB,
      hzB.1.1, hzB.1.2, Metric.mem_ball.mp hzB.2⟩
  filter_upwards [hev_W] with y ⟨hyU, hy1a, hy1b, hy_dist, hτ_diff, hz2a, hz2b, hz_dist⟩
  have hτ_pos_y : 0 < τ_sw y := by linarith [(abs_lt.mp hτ_diff).1]
  have hτ_lt_Δ_y : τ_sw y < Δ := by linarith [(abs_lt.mp hτ_diff).2]
  have hzero_y : h (z_sw y) = 0 := hτ_zero_on y hyU
  have hF₁_tay : ∀ s : ℝ, |s - τ₀| ≤ d_loc →
      |h (Φ₁ (s, y)) - (s - τ_sw y) * c_vel| ≤ c_vel / 2 * |s - τ_sw y| := fun s hs_near ↦ by
    have hp_d : dist ((s, y), (τ_sw y, y)) ((τ₀, z₀), (τ₀, z₀)) < δ_F₁ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Prod.dist_eq]
        exact max_lt (by rw [Real.dist_eq]; linarith [hδ_F₁]) (hy_dist.trans hd_F₁)
      · rw [Prod.dist_eq]
        exact max_lt (by rw [Real.dist_eq]; linarith [hδ_F₁]) (hy_dist.trans hd_F₁)
    have hlo := hb_F₁ hp_d
    have hlin : L₁ ((s, y) - (τ_sw y, y)) = (s - τ_sw y) * c_vel := by
      have h1 : (s, y) - (τ_sw y, y) = (s - τ_sw y) • ((1 : ℝ), (0 : AgentState N d)) := by
        ext <;> simp
      rw [h1, map_smul, hDF₁_vel, smul_eq_mul]
    have hnorm_p : ‖(s, y) - (τ_sw y, y)‖ = |s - τ_sw y| := by simp [Prod.norm_def]
    rw [show F₁ (τ_sw y, y) = 0 from hzero_y, sub_zero, hlin, hnorm_p, Real.norm_eq_abs] at hlo
    simpa [F₁] using hlo
  have hpre_neg : ∀ s ∈ Ioo (-e₀) (τ_sw y),
      Φ₁ (s, y) ∈ Metric.ball z_c r_c ∧ h (Φ₁ (s, y)) < 0 := fun s hs ↦ by
    refine ⟨@hW₁b_tube (s, y) ⟨⟨hs.1.le, by linarith [hs.2, (abs_lt.mp hτ_diff).2]⟩, hy1b⟩, ?_⟩
    by_cases hs_left : s ≤ τ₀ - d_loc
    · exact (@hW₁a_tube (s, y) ⟨⟨hs.1.le, hs_left⟩, hy1a⟩).2
    · have htay := hF₁_tay s (abs_le.mpr
        ⟨by linarith [not_le.mp hs_left], by linarith [hs.2, (abs_lt.mp hτ_diff).2]⟩)
      exact neg_of_abs_sub_le_half (sub_neg.mpr hs.2) hc_pos htay
  have htr_pre : IsAgentTrajectory K (Ioo (-e₀) (τ_sw y))
      (fun s ↦ (Φ₁ (s, y)).1) (fun s ↦ (Φ₁ (s, y)).2) :=
    exp_isAgentTrajectory_of_linearField_eq K y hA₁_fst fun s hs ↦
      ⟨(hreg_iff _ (hpre_neg s hs).1).mpr (hpre_neg s hs).2.ne,
        hvel_neg (Φ₁ (s, y)) (hpre_neg s hs).1 (hpre_neg s hs).2⟩
  have hz_sw_ball : z_sw y ∈ Metric.ball z_c r_c :=
    @hW₁b_tube (τ_sw y, y) ⟨⟨by linarith, by linarith [(abs_lt.mp hτ_diff).2]⟩, hy1b⟩
  have hpost_pos : ∀ t ∈ Ioo (τ_sw y) (Δ + e₀),
      Φ₂ (t - τ_sw y, z_sw y) ∈ Metric.ball z_c r_c ∧ 0 < h (Φ₂ (t - τ_sw y, z_sw y)) := by
    intro t ht
    have hu_pos : 0 < t - τ_sw y := sub_pos.mpr ht.1
    have hu_hi : t - τ_sw y ≤ Δ - τ₀ + e₀ + d_loc := by linarith [ht.2, (abs_lt.mp hτ_diff).1]
    refine ⟨@hW₂b_tube (t - τ_sw y, z_sw y) ⟨⟨hu_pos.le, hu_hi⟩, hz2b⟩, ?_⟩
    by_cases hu_ge : d_loc / 2 ≤ t - τ_sw y
    · exact (@hW₂a_tube (t - τ_sw y, z_sw y) ⟨⟨hu_ge, hu_hi⟩, hz2a⟩).2
    · have hp_d : dist ((t - τ_sw y, z_sw y), ((0 : ℝ), z_sw y))
          ((0, z_c), (0, z_c)) < δ_F₂ := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Prod.dist_eq]
          exact max_lt
            (by rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; linarith [not_le.mp hu_ge])
            (hz_dist.trans hd_F₂)
        · rw [Prod.dist_eq]
          exact max_lt (by simp [hδ_F₂]) (hz_dist.trans hd_F₂)
      have hlo := hb_F₂ hp_d
      have hlin : L₂ ((t - τ_sw y, z_sw y) - (0, z_sw y)) = (t - τ_sw y) * c_vel := by
        have h1 : (t - τ_sw y, z_sw y) - (0, z_sw y) =
            (t - τ_sw y) • ((1 : ℝ), (0 : AgentState N d)) := by ext <;> simp
        rw [h1, map_smul, hDF₂_vel, smul_eq_mul]
      have hnorm_p : ‖(t - τ_sw y, z_sw y) - ((0 : ℝ), z_sw y)‖ = t - τ_sw y := by
        simp [Prod.norm_def, abs_of_pos hu_pos, ht.1.le]
      have hF₂_sw : F₂ (0, z_sw y) = 0 := by
        dsimp only [F₂, Φ₂]; rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]; exact hzero_y
      rw [hF₂_sw, sub_zero, hlin, hnorm_p, Real.norm_eq_abs] at hlo
      dsimp only [F₂] at hlo
      exact pos_of_abs_sub_le_half hu_pos hc_pos hlo
  have htr_post_u : IsAgentTrajectory K (Ioo 0 (Δ + e₀ - τ_sw y))
      (fun u ↦ (Φ₂ (u, z_sw y)).1) (fun u ↦ (Φ₂ (u, z_sw y)).2) :=
    exp_isAgentTrajectory_of_linearField_eq K (z_sw y) hA₂_fst fun u hu ↦ by
      have hp := hpost_pos (τ_sw y + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [add_sub_cancel_left] at hp
      exact ⟨(hreg_iff _ hp.1).mpr hp.2.ne', hvel_pos (Φ₂ (u, z_sw y)) hp.1 hp.2⟩
  have htr_post : IsAgentTrajectory K (Ioo (τ_sw y) (Δ + e₀))
      (fun t ↦ (Φ₂ (t - τ_sw y, z_sw y)).1) (fun t ↦ (Φ₂ (t - τ_sw y, z_sw y)).2) := by
    have hsh := htr_post_u.shift_Ioo (-τ_sw y)
    have hI : Ioo (0 - -τ_sw y) (Δ + e₀ - τ_sw y - -τ_sw y) = Ioo (τ_sw y) (Δ + e₀) := by
      congr 1 <;> ring
    have hf1 : (fun t ↦ (Φ₂ (-τ_sw y + t, z_sw y)).1) =
        (fun t ↦ (Φ₂ (t - τ_sw y, z_sw y)).1) := funext fun t ↦ by congr 3; ring
    have hf2 : (fun t ↦ (Φ₂ (-τ_sw y + t, z_sw y)).2) =
        (fun t ↦ (Φ₂ (t - τ_sw y, z_sw y)).2) := funext fun t ↦ by congr 3; ring
    rwa [hI, hf1, hf2] at hsh
  have hΦ₁_pos_after : ∀ u : ℝ, 0 < u → u ≤ d_loc / 2 →
      0 < h (NormedSpace.exp ((τ_sw y + u) • A₁) y) := fun u hu_pos hu_le ↦ by
    have htay := hF₁_tay (τ_sw y + u) (abs_le.mpr
      ⟨by linarith [(abs_lt.mp hτ_diff).1], by linarith [(abs_lt.mp hτ_diff).2]⟩)
    rw [add_sub_cancel_left, abs_of_pos hu_pos] at htay
    dsimp only [Φ₁] at htay
    exact pos_of_abs_sub_le_half hu_pos hc_pos htay
  exact switchedExp_glue_at_y K hΔ hη₀ hδ_loc hτ_pos_y hτ_lt_Δ_y hA₁_fst hA₂_fst hh_cont
    hball_om hreg_iff hvel_neg hvel_pos htr_pre hz_sw_ball hΦ₁_pos_after htr_post

private lemma hasFDerivAt_agentFlowMap_single_crossing_neg {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {Δ δ τ₀ r_c : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (hτ₀ : τ₀ ∈ Ioo 0 Δ)
    {z₀ z_c : AgentState N d} {X V : ℝ → AgentPos N d}
    (htraj : IsAgentTrajectory K (Ioo (-δ) (Δ + δ)) X V)
    (hX0 : X 0 = z₀.1) (hV0 : V 0 = z₀.2)
    (hz_c_eq : (X τ₀, V τ₀) = z_c) (hr_c : 0 < r_c)
    (hball_om : ∀ z ∈ Metric.ball z_c r_c,
      isRegularAgentState z.1 z.2 ∨ isIsoRankRegularStateExt z.1 z.2)
    (htraj_in_ball : ∀ s ∈ Icc 0 Δ, (X s, V s) ∈ Metric.ball z_c (r_c / 2))
    (hreg_off : ∀ s ∈ Icc 0 Δ, s ≠ τ₀ → isRegularAgentState (X s) (V s))
    {h : AgentState N d → ℝ} {dh : AgentState N d →L[ℝ] ℝ}
    {w_neg w_pos : Fin N → Fin N → ℝ}
    (hh0 : h z_c = 0) (hh_cont : Continuous h) (hh_strict : HasStrictFDerivAt h dh z_c)
    (htrans : ∀ w, dh (agentLinearFieldCLM w z_c) ≠ 0 ∧
      dh (agentLinearFieldCLM w z_c) = dh (z_c.2, 0))
    (htr_neg : LinearMap.trace ℝ (AgentState N d) (agentLinearFieldCLM (d := d) w_neg).toLinearMap =
      -(d : ℝ) * (N : ℝ) * gammaN K N)
    (htr_pos : LinearMap.trace ℝ (AgentState N d) (agentLinearFieldCLM (d := d) w_pos).toLinearMap =
      -(d : ℝ) * (N : ℝ) * gammaN K N)
    (hreg_iff : ∀ z ∈ Metric.ball z_c r_c, isRegularAgentState z.1 z.2 ↔ h z ≠ 0)
    (hfield_neg : ∀ z ∈ Metric.ball z_c r_c, h z < 0 →
      agentLinearFieldCLM (d := d) (resolvedWeightMatrix K z.1 z.2 1) = agentLinearFieldCLM w_neg)
    (hfield_pos : ∀ z ∈ Metric.ball z_c r_c, 0 < h z →
      agentLinearFieldCLM (d := d) (resolvedWeightMatrix K z.1 z.2 1) = agentLinearFieldCLM w_pos)
    (hz₀_neg : h z₀ < 0) :
    ∃ DΦ : AgentState N d →L[ℝ] AgentState N d,
      HasFDerivAt (agentFlowMap K Δ) DΦ z₀ ∧
      |DΦ.det| = Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * Δ) := by
  have hA₁_fst : ∀ z : AgentState N d, (agentLinearFieldCLM (d := d) w_neg z).1 = z.2 :=
    agentLinearFieldCLM_fst w_neg
  have hA₂_fst : ∀ z : AgentState N d, (agentLinearFieldCLM (d := d) w_pos z).1 = z.2 :=
    agentLinearFieldCLM_fst w_pos
  have hA₁_ne : dh (agentLinearFieldCLM w_neg z_c) ≠ 0 := (htrans w_neg).1
  have hc_eq : dh (agentLinearFieldCLM w_neg z_c) = dh (agentLinearFieldCLM w_pos z_c) :=
    (htrans w_neg).2.trans (htrans w_pos).2.symm
  have htv : ∀ w, dh (agentLinearFieldCLM w z_c) = dh (agentLinearFieldCLM w_neg z_c) :=
    fun w ↦ (htrans w).2.trans (htrans w_neg).2.symm
  have hvel_neg : ∀ z ∈ Metric.ball z_c r_c, h z < 0 →
      resolvedAgentVelField K z.1 z.2 1 = (agentLinearFieldCLM (d := d) w_neg z).2 :=
    fun z hz hn ↦ resolvedAgentVelField_eq_snd_of_clm_eq K z (hfield_neg z hz hn)
  have hvel_pos : ∀ z ∈ Metric.ball z_c r_c, 0 < h z →
      resolvedAgentVelField K z.1 z.2 1 = (agentLinearFieldCLM (d := d) w_pos z).2 :=
    fun z hz hp ↦ resolvedAgentVelField_eq_snd_of_clm_eq K z (hfield_pos z hz hp)
  generalize agentLinearFieldCLM (d := d) w_neg = A₁ at htr_neg hvel_neg hA₁_fst hA₁_ne hc_eq htv
  generalize agentLinearFieldCLM (d := d) w_pos = A₂ at htr_pos hvel_pos hA₂_fst hc_eq
  obtain ⟨hh_lt_left, hexp_left, hz_c_exp, hc_pos, hh_gt_right, hexp_right⟩ :=
    single_crossing_reference_data K hδ hτ₀ htraj hX0 hV0 hz_c_eq hr_c htraj_in_ball hreg_off
      hA₁_fst hA₂_fst hh0 hh_cont hh_strict hA₁_ne htv hreg_iff
      hvel_neg hvel_pos hz₀_neg
  let Φ₁ (p : ℝ × AgentState N d) : AgentState N d := NormedSpace.exp (p.1 • A₁) p.2
  let Φ₂ (p : ℝ × AgentState N d) : AgentState N d := NormedSpace.exp (p.1 • A₂) p.2
  have hΦ₁_strict := hasStrictFDerivAt_exp_smul_apply A₁ τ₀ z₀
  have hDΦ₁_vel :
      ((NormedSpace.exp (τ₀ • A₁)).comp
        (ContinuousLinearMap.snd ℝ ℝ (AgentState N d) +
          (ContinuousLinearMap.fst ℝ ℝ (AgentState N d)).smulRight (A₁ z₀))) (1, 0) = A₁ z_c := by
    have hcomm := DFunLike.congr_fun
      ((hasDerivAt_exp_smul_const A₁ τ₀).unique (hasDerivAt_exp_smul_const' A₁ τ₀)) z₀
    simpa [hz_c_exp] using hcomm
  obtain ⟨τ_sw, U_sw, _, hU_sw_open, hz₀_U_sw, _, hτ_z₀, hτ_zero_on, _, hτ_strict⟩ :=
    exists_switchingTime_hasStrictFDerivAt (Φ₁ := Φ₁) (h := h)
      (by dsimp only [Φ₁]; rwa [hz_c_exp]) hΦ₁_strict
      (by dsimp only [Φ₁]; rwa [hz_c_exp])
      (by rw [hDΦ₁_vel]; exact hc_pos.ne')
  have hτ_cont : ContinuousAt τ_sw z₀ := hτ_strict.hasFDerivAt.continuousAt
  have hev_flow := eventuallyEq_agentFlowMap_switchedExp K hΔ hτ₀ hX0 hV0 hr_c hball_om
    htraj_in_ball hA₁_fst hA₂_fst hh_cont hh_strict hreg_iff hvel_neg hvel_pos
    hz₀_neg hh_lt_left hexp_left hz_c_exp hc_pos hc_eq hh_gt_right hexp_right hDΦ₁_vel
    hU_sw_open hz₀_U_sw hτ_z₀ hτ_cont (fun y hy ↦ (hτ_zero_on y hy).2)
  have hΦ₂_strict := hasStrictFDerivAt_exp_smul_apply A₂ (Δ - τ₀) (Φ₁ (τ₀, z₀))
  have hF_sw_strict := hasStrictFDerivAt_switchedFlow
    (Φ₁ := Φ₁) (Φ₂ := Φ₂) (t := Δ) hτ_z₀ hτ_strict hΦ₁_strict hΦ₂_strict
  have hF_sw_fd := hF_sw_strict.hasFDerivAt
  have habs := abs_det_fderiv_switchedExp_eq (A₁ := A₁) (A₂ := A₂) (h := h) (dh := dh)
    (τ := τ_sw) (t := Δ) (τ₀ := τ₀) (z₀ := z₀)
    (by rw [hz_c_exp]; exact hh0)
    (by rw [hz_c_exp]; exact hh_strict)
    (by rw [hz_c_exp]; exact hc_pos.ne')
    (by rw [hz_c_exp]; exact hc_eq)
    hτ_z₀ hτ_cont
    (by filter_upwards [hU_sw_open.mem_nhds hz₀_U_sw] with y hy; exact (hτ_zero_on y hy).2)
  rw [hF_sw_fd.fderiv] at habs
  refine ⟨_, hF_sw_fd.congr_of_eventuallyEq hev_flow, habs.trans ?_⟩
  rw [htr_pos, htr_neg]
  congr 1; ring

private lemma hasFDerivAt_agentFlowMap_single_crossing {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {Δ δ τ₀ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (hτ₀ : τ₀ ∈ Ioo 0 Δ)
    {z₀ z_c : AgentState N d} {X V : ℝ → AgentPos N d}
    (htraj : IsAgentTrajectory K (Ioo (-δ) (Δ + δ)) X V)
    (hX0 : X 0 = z₀.1) (hV0 : V 0 = z₀.2)
    (hz_c_eq : (X τ₀, V τ₀) = z_c)
    {r_c : ℝ} (hr_c : 0 < r_c)
    (hball_om : ∀ z ∈ Metric.ball z_c r_c,
      isRegularAgentState z.1 z.2 ∨ isIsoRankRegularStateExt z.1 z.2)
    (htraj_in_ball : ∀ s ∈ Icc 0 Δ, (X s, V s) ∈ Metric.ball z_c (r_c / 2))
    (hreg_off : ∀ s ∈ Icc 0 Δ, s ≠ τ₀ → isRegularAgentState (X s) (V s))
    {h : AgentState N d → ℝ} {dh : AgentState N d →L[ℝ] ℝ}
    {w_neg w_pos : Fin N → Fin N → ℝ}
    (hh0 : h z_c = 0) (hh_cont : Continuous h) (hh_strict : HasStrictFDerivAt h dh z_c)
    (htrans : ∀ w, dh (agentLinearFieldCLM w z_c) ≠ 0 ∧
      dh (agentLinearFieldCLM w z_c) = dh (z_c.2, 0))
    (htr_neg : LinearMap.trace ℝ (AgentState N d) (agentLinearFieldCLM (d := d) w_neg).toLinearMap =
      -(d : ℝ) * (N : ℝ) * gammaN K N)
    (htr_pos : LinearMap.trace ℝ (AgentState N d) (agentLinearFieldCLM (d := d) w_pos).toLinearMap =
      -(d : ℝ) * (N : ℝ) * gammaN K N)
    (hreg_iff : ∀ z ∈ Metric.ball z_c r_c, isRegularAgentState z.1 z.2 ↔ h z ≠ 0)
    (hfield_neg : ∀ z ∈ Metric.ball z_c r_c, h z < 0 →
      agentLinearFieldCLM (d := d) (resolvedWeightMatrix K z.1 z.2 1) = agentLinearFieldCLM w_neg)
    (hfield_pos : ∀ z ∈ Metric.ball z_c r_c, 0 < h z →
      agentLinearFieldCLM (d := d) (resolvedWeightMatrix K z.1 z.2 1) = agentLinearFieldCLM w_pos) :
    ∃ DΦ : AgentState N d →L[ℝ] AgentState N d,
      HasFDerivAt (agentFlowMap K Δ) DΦ z₀ ∧
      |DΦ.det| = Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * Δ) := by
  have hz₀_ball : z₀ ∈ Metric.ball z_c r_c := by
    have h0_half : (X 0, V 0) ∈ Metric.ball z_c (r_c / 2) := htraj_in_ball 0 ⟨le_rfl, hΔ.le⟩
    rw [hX0, hV0] at h0_half
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp h0_half).trans (half_lt_self hr_c))
  have hz₀_ne : h z₀ ≠ 0 :=
    (hreg_iff z₀ hz₀_ball).mp (hX0 ▸ hV0 ▸ hreg_off 0 ⟨le_rfl, hΔ.le⟩ hτ₀.1.ne)
  rcases lt_or_gt_of_ne hz₀_ne with hz₀_neg | hz₀_pos
  · exact hasFDerivAt_agentFlowMap_single_crossing_neg K hΔ hδ hτ₀ htraj hX0 hV0 hz_c_eq hr_c
      hball_om htraj_in_ball hreg_off hh0 hh_cont hh_strict htrans htr_neg htr_pos hreg_iff
      hfield_neg hfield_pos hz₀_neg
  · exact hasFDerivAt_agentFlowMap_single_crossing_neg K hΔ hδ hτ₀ htraj hX0 hV0 hz_c_eq hr_c
      hball_om htraj_in_ball hreg_off (h := -h) (dh := -dh) (w_neg := w_pos) (w_pos := w_neg)
      (by simp [hh0]) hh_cont.neg hh_strict.neg
      (fun w ↦ ⟨neg_ne_zero.mpr (htrans w).1, congrArg Neg.neg (htrans w).2⟩)
      htr_pos htr_neg
      (fun z hz ↦ (hreg_iff z hz).trans neg_ne_zero.symm)
      (fun z hz hn ↦ hfield_pos z hz (neg_neg_iff_pos.mp hn))
      (fun z hz hp ↦ hfield_neg z hz (neg_pos.mp hp))
      (neg_neg_of_pos hz₀_pos)

private lemma hasFDerivAt_agentFlowMap_of_good_aux {N d : ℕ} [NeZero N] [NeZero d]
    (K : ℝ → ℝ) (m : ℕ) :
    ∀ {τ δ : ℝ}, 0 ≤ τ → 0 < δ → ∀ {z₀ : AgentState N d}
      {X V : ℝ → AgentPos N d}, IsAgentTrajectory K (Ioo (-δ) (τ + δ)) X V →
      X 0 = z₀.1 → V 0 = z₀.2 →
      isRegularAgentState (X τ) (V τ) →
      (∀ s ∈ Icc 0 τ, ¬ isDoubleIsoRankState (X s, V s)) →
      ∀ (S_fin : Finset ℝ), S_fin.card = m →
      (∀ s ∈ S_fin, s ∈ Ioo 0 τ ∧ isIsoRankState (X s) (V s)) →
      (∀ s ∈ Icc 0 τ, isIsoRankState (X s) (V s) → s ∈ S_fin) →
      ∃ DΦ : AgentState N d →L[ℝ] AgentState N d,
        HasFDerivAt (agentFlowMap K τ) DΦ z₀ ∧
        |DΦ.det| = Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * τ) := by
  induction m with
  | zero =>
      intro τ δ hτ hδ z₀ X V htraj hX0 hV0 _ _ S_fin hcard _ hS_cov
      have hS_emp : S_fin = ∅ := Finset.card_eq_zero.mp hcard
      refine hasFDerivAt_agentFlowMap_regular_step K hτ hδ htraj hX0 hV0 fun s hs ↦ ?_
      by_contra hnot_reg
      have hiso : isIsoRankState (X s) (V s) :=
        Classical.not_not.mp
          (mt (isRegularAgentState_iff_not_isIsoRankState (X s) (V s)).mpr hnot_reg)
      have hmem := hS_cov s hs hiso
      rw [hS_emp] at hmem
      exact Finset.notMem_empty s hmem
  | succ m ih =>
      intro τ δ _ hδ z₀ X V htraj hX0 hV0 hreg_τ hno_double S_fin hcard hS_sub hS_cov
      have hne : S_fin.Nonempty := Finset.card_pos.mp (by omega)
      let t₁ : ℝ := S_fin.min' hne
      have ht₁_mem : t₁ ∈ S_fin := S_fin.min'_mem hne
      obtain ⟨ht₁_Ioo, ht₁_iso⟩ := hS_sub t₁ ht₁_mem
      let S' : Finset ℝ := S_fin.erase t₁
      have hS'_card : S'.card = m := by
        rw [Finset.card_erase_of_mem ht₁_mem, hcard, Nat.add_sub_cancel]
      have hS'_gt : ∀ s ∈ S', t₁ < s := fun s hs ↦
        lt_of_le_of_ne (S_fin.min'_le s (Finset.mem_of_mem_erase hs))
          (Finset.ne_of_mem_erase hs).symm
      let t_next : ℝ := if hS' : S'.Nonempty then S'.min' hS' else τ
      have ht₁_lt_next : t₁ < t_next := by
        dsimp only [t_next]
        split_ifs with hS'
        · exact hS'_gt _ (S'.min'_mem hS')
        · exact ht₁_Ioo.2
      have hnext_le_τ : t_next ≤ τ := by
        dsimp only [t_next]
        split_ifs with hS'
        · exact (hS_sub _ (Finset.mem_of_mem_erase (S'.min'_mem hS'))).1.2.le
        · exact le_rfl
      let z_c : AgentState N d := (X t₁, V t₁)
      have hzc_om : isRegularAgentState z_c.1 z_c.2 ∨ isIsoRankRegularStateExt z_c.1 z_c.2 :=
        htraj.2.2.1 t₁
          (by rw [interior_Ioo]; exact ⟨by linarith [ht₁_Ioo.1], by linarith [ht₁_Ioo.2]⟩)
      have hzc_ext : isIsoRankRegularStateExt z_c.1 z_c.2 :=
        hzc_om.resolve_left fun hreg_c ↦
          (isRegularAgentState_iff_not_isIsoRankState z_c.1 z_c.2).mp hreg_c ht₁_iso
      obtain ⟨h, dh, r_c0, w_neg, w_pos, hrc0_pos, hh0, hh_cont, hh_strict, htrans,
        htr_neg, htr_pos, hreg_iff0, hfield_neg0, hfield_pos0⟩ :=
        single_hypersurface_of_isoRankRegularExt_not_double K hzc_ext
          (hno_double t₁ ⟨ht₁_Ioo.1.le, ht₁_Ioo.2.le⟩)
      obtain ⟨r_om, hr_om_pos, hball_om0⟩ :=
        Metric.isOpen_iff.mp isOpen_regularOrIsoRankRegularExt z_c hzc_om
      let r_c : ℝ := min r_c0 r_om
      have hr_c : 0 < r_c := lt_min hrc0_pos hr_om_pos
      have hball_sub0 {z : AgentState N d} (hz : z ∈ Metric.ball z_c r_c) :
          z ∈ Metric.ball z_c r_c0 :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
      have hball_om : ∀ z ∈ Metric.ball z_c r_c,
          isRegularAgentState z.1 z.2 ∨ isIsoRankRegularStateExt z.1 z.2 :=
        fun z hz ↦ hball_om0 (Metric.mem_ball.mpr
          ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _)))
      have htraj_cont : ContinuousOn (fun t ↦ (X t, V t)) (Ioo (-δ) (τ + δ)) :=
        (continuousOn_pi.mpr fun i ↦ (htraj.1 i).1).prodMk
          (continuousOn_pi.mpr fun i ↦ (htraj.1 i).2)
      have hc_t₁ : ContinuousAt (fun t ↦ (X t, V t)) t₁ :=
        htraj_cont.continuousAt (Ioo_mem_nhds (by linarith [ht₁_Ioo.1]) (by linarith [ht₁_Ioo.2]))
      obtain ⟨η_c, hη_c, hb_c⟩ := Metric.eventually_nhds_iff.mp
        (hc_t₁.preimage_mem_nhds (Metric.ball_mem_nhds z_c (half_pos hr_c)))
      let η : ℝ := min (η_c / 2) (min (t₁ / 2) ((t_next - t₁) / 2))
      have hη_pos : 0 < η :=
        lt_min (half_pos hη_c) (lt_min (half_pos ht₁_Ioo.1) (half_pos (sub_pos.mpr ht₁_lt_next)))
      let a : ℝ := t₁ - η
      let b : ℝ := t₁ + η
      have ha_pos : 0 < a := by
        have hle : η ≤ t₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [a]; linarith
      have hab : a < b := by dsimp [a, b]; linarith
      have hb_lt_next : b < t_next := by
        have hle : η ≤ (t_next - t₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        dsimp [b]; linarith
      have hb_lt_τ : b < τ := hb_lt_next.trans_le hnext_le_τ
      have hreg_before_next : ∀ s ∈ Icc 0 b, s ≠ t₁ → isRegularAgentState (X s) (V s) := by
        intro s hs hne_s
        by_contra hnot_reg
        have hiso : isIsoRankState (X s) (V s) :=
          Classical.not_not.mp
            (mt (isRegularAgentState_iff_not_isIsoRankState (X s) (V s)).mpr hnot_reg)
        have hs_S : s ∈ S_fin := hS_cov s ⟨hs.1, hs.2.trans hb_lt_τ.le⟩ hiso
        have hs_S' : s ∈ S' := Finset.mem_erase.mpr ⟨hne_s, hs_S⟩
        have hS'_ne : S'.Nonempty := ⟨s, hs_S'⟩
        have hge_next : t_next ≤ s := by
          dsimp only [t_next]
          split_ifs
          exact S'.min'_le s hs_S'
        linarith [hs.2, hb_lt_next]
      -- Step 1: `[0, a]` (zero crossings)
      obtain ⟨D₁, hFD₁, hdet₁⟩ := hasFDerivAt_agentFlowMap_regular_step K ha_pos.le hδ
        (agentTrajectory_restr_Ioo le_rfl (by linarith [hab, hb_lt_τ]) htraj) hX0 hV0
        fun s hs ↦ hreg_before_next s ⟨hs.1, hs.2.trans hab.le⟩
          (fun heq ↦ by have hs2 : s ≤ t₁ - η := hs.2; linarith [hη_pos])
      -- Step 2: `[a, b]` shifted by `a` (single crossing at `t₁ - a`)
      let z_a : AgentState N d := (X a, V a)
      have hmap_a : agentFlowMap K a z₀ = z_a :=
        (agentFlowMap_apply_of_trajectory ha_pos.le (neg_lt_zero.mpr hδ)
          (by linarith [hab, hb_lt_τ]) htraj hX0 hV0).2
      let δ_ab : ℝ := min a (τ - b + δ)
      have hδ_ab : 0 < δ_ab := lt_min ha_pos (by linarith)
      have htr_ab : IsAgentTrajectory K (Ioo (-δ_ab) (b - a + δ_ab))
          (fun u ↦ X (a + u)) (fun u ↦ V (a + u)) :=
        agentTrajectory_restr_Ioo
          (by dsimp [δ_ab]; linarith [min_le_left a (τ - b + δ), hδ])
          (by dsimp [δ_ab]; linarith [min_le_right a (τ - b + δ)])
          (htraj.shift_Ioo a)
      obtain ⟨D₂, hFD₂, hdet₂⟩ := hasFDerivAt_agentFlowMap_single_crossing K
        (sub_pos.mpr hab) hδ_ab (τ₀ := t₁ - a)
        ⟨by dsimp [a]; linarith, by dsimp [a, b]; linarith⟩
        (z₀ := z_a) (z_c := z_c) htr_ab
        (by simp [z_a]) (by simp [z_a])
        (by simp [add_sub_cancel]; rfl) hr_c hball_om
        (fun u hu ↦ hb_c (by
          rw [Real.dist_eq]
          have hle : η ≤ η_c / 2 := min_le_left _ _
          exact abs_lt.mpr ⟨by dsimp [a] at hu ⊢; linarith [hu.1],
            by dsimp [a, b] at hu; linarith [hu.2]⟩))
        (fun u hu hne_u ↦ hreg_before_next (a + u)
          ⟨by linarith [hu.1, ha_pos], by linarith [hu.2]⟩
          (fun heq ↦ hne_u (by linarith)))
        hh0 hh_cont hh_strict htrans htr_neg htr_pos
        (fun z hz ↦ hreg_iff0 z (hball_sub0 hz))
        (fun z hz hn ↦ hfield_neg0 z (hball_sub0 hz) hn)
        (fun z hz hp ↦ hfield_pos0 z (hball_sub0 hz) hp)
      -- Step 3: `[b, τ]` shifted by `b` (`m` crossings by IH!)
      let z_b : AgentState N d := (X b, V b)
      have hmap_ba : agentFlowMap K (b - a) z_a = z_b := by
        have hm := (agentFlowMap_apply_of_trajectory (sub_pos.mpr hab).le
          (neg_lt_zero.mpr hδ_ab) (by linarith) htr_ab (z₀ := z_a)
          (by simp [z_a]) (by simp [z_a])).2
        simpa [add_sub_cancel, z_b] using hm
      let δ_bτ : ℝ := min b δ
      have hδ_bτ : 0 < δ_bτ := lt_min (ha_pos.trans hab) hδ
      have htr_bτ : IsAgentTrajectory K (Ioo (-δ_bτ) (τ - b + δ_bτ))
          (fun u ↦ X (b + u)) (fun u ↦ V (b + u)) :=
        agentTrajectory_restr_Ioo
          (by dsimp [δ_bτ]; linarith [min_le_left b δ, hδ])
          (by dsimp [δ_bτ]; linarith [min_le_right b δ])
          (htraj.shift_Ioo b)
      let S_sh : Finset ℝ := S'.image (fun s ↦ s - b)
      have hS_sh_card : S_sh.card = m := by
        rw [Finset.card_image_of_injective _ (sub_left_injective), hS'_card]
      obtain ⟨D₃, hFD₃, hdet₃⟩ := ih
        (sub_pos.mpr hb_lt_τ).le hδ_bτ (z₀ := z_b) htr_bτ (by simp [z_b]) (by simp [z_b])
        (by simpa [add_sub_cancel] using hreg_τ)
        (fun u hu ↦ hno_double (b + u) ⟨by linarith [hu.1, ha_pos, hab], by linarith [hu.2]⟩)
        S_sh hS_sh_card
        (fun u hu ↦ by
          obtain ⟨s, hsS', rfl⟩ := Finset.mem_image.mp hu
          have hS'_ne : S'.Nonempty := ⟨s, hsS'⟩
          have hs_gt_next : t_next ≤ s := by
            dsimp only [t_next]
            split_ifs
            exact S'.min'_le s hsS'
          have hs_sub := hS_sub s (Finset.mem_of_mem_erase hsS')
          exact ⟨⟨by linarith [hb_lt_next, hs_gt_next], by linarith [hs_sub.1.2]⟩,
            by simpa [add_sub_cancel] using hs_sub.2⟩)
        (fun u hu hiso_u ↦ by
          have hs_S : b + u ∈ S_fin := hS_cov (b + u)
            ⟨by linarith [hu.1, ha_pos, hab], by linarith [hu.2]⟩ hiso_u
          have hs_ne : b + u ≠ t₁ := by dsimp [b]; linarith [hu.1]
          exact Finset.mem_image.mpr ⟨b + u, Finset.mem_erase.mpr ⟨hs_ne, hs_S⟩,
            add_sub_cancel_left b u⟩)
      -- Compose `D₁`, `D₂`, `D₃` near `z₀`
      have hdom_a_open : IsOpen (agentFlowDomain (N := N) (d := d) K a) :=
        isOpen_agentFlowDomain K ha_pos.le
      have hdom_ba_open : IsOpen (agentFlowDomain (N := N) (d := d) K (b - a)) :=
        isOpen_agentFlowDomain K (sub_pos.mpr hab).le
      have hdom_bτ_open : IsOpen (agentFlowDomain (N := N) (d := d) K (τ - b)) :=
        isOpen_agentFlowDomain K (sub_pos.mpr hb_lt_τ).le
      have hz₀_dom_a : z₀ ∈ agentFlowDomain K a :=
        (agentFlowMap_apply_of_trajectory ha_pos.le (neg_lt_zero.mpr hδ)
          (by linarith [hab, hb_lt_τ]) htraj hX0 hV0).1
      have hza_dom_ba : z_a ∈ agentFlowDomain K (b - a) :=
        (agentFlowMap_apply_of_trajectory (sub_pos.mpr hab).le (neg_lt_zero.mpr hδ_ab)
          (by linarith) htr_ab (by simp [z_a]) (by simp [z_a])).1
      have hzb_dom_bτ : z_b ∈ agentFlowDomain K (τ - b) :=
        (agentFlowMap_apply_of_trajectory (sub_pos.mpr hb_lt_τ).le (neg_lt_zero.mpr hδ_bτ)
          (by linarith) htr_bτ (by simp [z_b]) (by simp [z_b])).1
      have hcont_a : ContinuousAt (agentFlowMap K a) z₀ := hFD₁.continuousAt
      have hFD₂' : HasFDerivAt (agentFlowMap K (b - a)) D₂ (agentFlowMap K a z₀) :=
        hmap_a.symm ▸ hFD₂
      have hcomp12 : HasFDerivAt (agentFlowMap K (b - a) ∘ agentFlowMap K a)
          (D₂.comp D₁) z₀ :=
        HasFDerivAt.comp z₀ hFD₂' hFD₁
      have hFD₃' : HasFDerivAt (agentFlowMap K (τ - b)) D₃
          ((agentFlowMap K (b - a) ∘ agentFlowMap K a) z₀) := by
        change HasFDerivAt (agentFlowMap K (τ - b)) D₃
          (agentFlowMap K (b - a) (agentFlowMap K a z₀))
        rw [hmap_a, hmap_ba]; exact hFD₃
      have hcomp123 : HasFDerivAt
          (agentFlowMap K (τ - b) ∘ (agentFlowMap K (b - a) ∘ agentFlowMap K a))
          (D₃.comp (D₂.comp D₁)) z₀ :=
        HasFDerivAt.comp z₀ hFD₃' hcomp12
      have hev_comp : agentFlowMap K τ =ᶠ[𝓝 z₀]
          agentFlowMap K (τ - b) ∘ (agentFlowMap K (b - a) ∘ agentFlowMap K a) := by
        have h1 : agentFlowDomain K a ∈ 𝓝 z₀ := hdom_a_open.mem_nhds hz₀_dom_a
        have h2 : agentFlowMap K a ⁻¹' agentFlowDomain K (b - a) ∈ 𝓝 z₀ :=
          hcont_a.preimage_mem_nhds (hdom_ba_open.mem_nhds (hmap_a.symm ▸ hza_dom_ba))
        have h3 : (agentFlowMap K (b - a) ∘ agentFlowMap K a) ⁻¹'
            agentFlowDomain K (τ - b) ∈ 𝓝 z₀ :=
          hcomp12.continuousAt.preimage_mem_nhds
            (hdom_bτ_open.mem_nhds
              (by change agentFlowMap K (b - a) (agentFlowMap K a z₀) ∈ _; rwa [hmap_a, hmap_ba]))
        filter_upwards [h1, h2, h3] with z hza hzba hzbτ
        obtain ⟨hz_b, heq_b⟩ := agentFlowMap_add_of_mem ha_pos.le (sub_pos.mpr hab).le hza hzba
        rw [add_sub_cancel] at hz_b heq_b
        have hzbτ' : agentFlowMap K b z ∈ agentFlowDomain K (τ - b) := by
          rw [heq_b]; exact hzbτ
        obtain ⟨_, heq_τ⟩ := agentFlowMap_add_of_mem (ha_pos.trans hab).le
          (sub_pos.mpr hb_lt_τ).le hz_b hzbτ'
        rw [add_sub_cancel] at heq_τ
        change agentFlowMap K τ z =
          agentFlowMap K (τ - b) (agentFlowMap K (b - a) (agentFlowMap K a z))
        rw [heq_τ, heq_b]
      refine ⟨D₃.comp (D₂.comp D₁), hcomp123.congr_of_eventuallyEq hev_comp, ?_⟩
      change |(D₃.toLinearMap.comp (D₂.toLinearMap.comp D₁.toLinearMap)).det| = _
      rw [LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul]
      change |D₃.det| * (|D₂.det| * |D₁.det|) = _
      rw [hdet₃, hdet₂, hdet₁, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring

private lemma hasFDerivAt_agentFlowMap_of_good {N d : ℕ} [NeZero N] [NeZero d]
    (K : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {z₀ : AgentState N d}
    (hz₀_dom : z₀ ∈ agentFlowDomain K τ)
    (hnot_iso₀ : ¬ isIsoRankState z₀.1 z₀.2)
    (hnot_iso_τ : ¬ isIsoRankState (agentFlowMap K τ z₀).1 (agentFlowMap K τ z₀).2)
    (hnot_double : ¬ ∃ s ∈ Icc 0 τ, isDoubleIsoRankState (agentFlowMap K s z₀)) :
    ∃ DΦ : AgentState N d →L[ℝ] AgentState N d,
      HasFDerivAt (agentFlowMap K τ) DΦ z₀ ∧
      |DΦ.det| = Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * τ) := by
  classical
  obtain ⟨_, δ, hδ, X, V, htraj, hX0, hV0⟩ := hz₀_dom
  have hmap_τ := (agentFlowMap_apply_of_trajectory hτ (neg_lt_zero.mpr hδ)
    (by linarith) htraj hX0 hV0).2
  have hreg_τ : isRegularAgentState (X τ) (V τ) :=
    (isRegularAgentState_iff_not_isIsoRankState (X τ) (V τ)).mpr
      (fun hiso ↦ hnot_iso_τ (by rwa [hmap_τ]))
  have hno_d : ∀ s ∈ Icc 0 τ, ¬ isDoubleIsoRankState (X s, V s) := by
    intro s hs hd_s
    have hmap_s := (agentFlowMap_apply_of_trajectory hs.1 (neg_lt_zero.mpr hδ)
      (by linarith [hs.2]) htraj hX0 hV0).2
    exact hnot_double ⟨s, hs, hmap_s.symm ▸ hd_s⟩
  have hfin := finite_crossings_on_Icc (τ := τ) (neg_lt_zero.mpr hδ) (by linarith) htraj
  let S_fin : Finset ℝ := hfin.toFinset
  exact hasFDerivAt_agentFlowMap_of_good_aux K S_fin.card hτ hδ htraj hX0 hV0 hreg_τ
    hno_d S_fin rfl
    (fun s hs ↦ by
      obtain ⟨hs_Icc, hs_iso⟩ := hfin.mem_toFinset.mp hs
      have hs_ne0 : s ≠ 0 := fun h0 ↦ hnot_iso₀ (hX0 ▸ hV0 ▸ h0 ▸ hs_iso)
      have hs_neτ : s ≠ τ := fun h1 ↦
        (isRegularAgentState_iff_not_isIsoRankState (X τ) (V τ)).mp hreg_τ (h1 ▸ hs_iso)
      exact ⟨⟨lt_of_le_of_ne hs_Icc.1 hs_ne0.symm, lt_of_le_of_ne hs_Icc.2 hs_neτ⟩, hs_iso⟩)
    (fun s hs hiso ↦ hfin.mem_toFinset.mpr ⟨hs, hiso⟩)

/-- **Multi-crossing Haar volume pullback bound (``, `main.tex:859-866`)**:
for every $N \ge 1$, $d \ge 1$, kernel $K$, time $\tau \ge 0$, and measurable set $W$,
$$\mathrm{volume}(\mathrm{agentFlowDomain}(K, \tau) \cap \Phi_\tau^{-1}(W))
  \le \exp(d N \gamma_N \tau) \, \mathrm{volume}(W).$$ -/
theorem volume_agentFlowDomain_inter_preimage_le {N d : ℕ} [NeZero N] [NeZero d]
    (K : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {W : Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    (hW : MeasurableSet W) :
    volume (agentFlowDomain K τ ∩ agentFlowMap K τ ⁻¹' W) ≤
      ENNReal.ofReal (Real.exp ((d : ℝ) * (N : ℝ) * gammaN K N * τ)) * volume W := by
  classical
  let D : Set (AgentState N d) := agentFlowDomain K τ
  have hD_meas : MeasurableSet D := (isOpen_agentFlowDomain K hτ).measurableSet
  let Φ_pw : AgentState N d → AgentState N d := D.piecewise (agentFlowMap K τ) id
  have hΦ_pw_meas : Measurable Φ_pw :=
    ContinuousOn.measurable_piecewise (continuousOn_agentFlowMap K hτ) continuous_id.continuousOn
      hD_meas
  let S₀ : Set (AgentState N d) := D ∩ agentFlowMap K τ ⁻¹' W
  have hS₀_eq : S₀ = D ∩ Φ_pw ⁻¹' W := by
    ext z
    refine ⟨fun ⟨hzD, hzW⟩ ↦ ⟨hzD, ?_⟩, fun ⟨hzD, hzW⟩ ↦ ⟨hzD, ?_⟩⟩
    · simpa [Φ_pw, Set.piecewise_eq_of_mem _ _ _ hzD] using hzW
    · simpa [Φ_pw, Set.piecewise_eq_of_mem _ _ _ hzD] using hzW
  have hS₀_meas : MeasurableSet S₀ := hS₀_eq ▸ hD_meas.inter (hW.preimage hΦ_pw_meas)
  let E_null : Set (AgentState N d) :=
    {z ∈ D | isIsoRankState z.1 z.2} ∪
    {z ∈ D | isIsoRankState (agentFlowMap K τ z).1 (agentFlowMap K τ z).2} ∪
    {z ∈ D | ∃ s ∈ Icc 0 τ, isDoubleIsoRankState (agentFlowMap K s z)}
  have hE_vol : volume E_null = 0 :=
    measure_union_null
      (measure_union_null
        (measure_mono_null (fun _ hz ↦ hz.2) volume_isIsoRankState_eq_zero)
        (volume_agentFlowMap_preimage_isoRank_eq_zero K hτ))
      (volume_agentFlowDomain_hitting_double_eq_zero K τ)
  let N_sup : Set (AgentState N d) := toMeasurable volume E_null
  have hN_meas : MeasurableSet N_sup := measurableSet_toMeasurable volume E_null
  have hN_vol : volume N_sup = 0 := (measure_toMeasurable E_null).trans hE_vol
  let S : Set (AgentState N d) := S₀ \ N_sup
  have hS_meas : MeasurableSet S := hS₀_meas.diff hN_meas
  have hvol_eq : volume S₀ = volume S := by
    have hsub : S₀ ⊆ S ∪ N_sup := fun z hz ↦ by
      by_cases hzN : z ∈ N_sup
      · exact Or.inr hzN
      · exact Or.inl ⟨hz, hzN⟩
    exact le_antisymm
      ((measure_mono hsub).trans ((measure_union_le S N_sup).trans (by rw [hN_vol, add_zero])))
      (measure_mono sdiff_subset)
  have hgood_on_S : ∀ z ∈ S,
      HasFDerivWithinAt (agentFlowMap K τ) (fderiv ℝ (agentFlowMap K τ) z) S z ∧
      |(fderiv ℝ (agentFlowMap K τ) z).det| =
        Real.exp (-(d : ℝ) * (N : ℝ) * gammaN K N * τ) := by
    intro z ⟨⟨hzD, _⟩, hz_notN⟩
    have hz_notE : z ∉ E_null := fun hzE ↦ hz_notN (subset_toMeasurable volume E_null hzE)
    obtain ⟨DΦ, hFD, hdet⟩ := hasFDerivAt_agentFlowMap_of_good K hτ hzD
      (fun h1 ↦ hz_notE (Or.inl (Or.inl ⟨hzD, h1⟩)))
      (fun h2 ↦ hz_notE (Or.inl (Or.inr ⟨hzD, h2⟩)))
      (fun h3 ↦ hz_notE (Or.inr ⟨hzD, h3⟩))
    rw [hFD.fderiv]
    exact ⟨hFD.hasFDerivWithinAt, hdet⟩
  have : Measure.IsAddHaarMeasure (volume : Measure (AgentState N d)) :=
    (Measure.volume_eq_prod (AgentPos N d) (AgentPos N d)).symm ▸
      Measure.prod.instIsAddHaarMeasure volume volume
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hS_meas
    (fun z hz ↦ (hgood_on_S z hz).1)
    ((injOn_agentFlowMap K hτ).mono (sdiff_subset.trans inter_subset_left))
  let c_exp : ℝ := (d : ℝ) * (N : ℝ) * gammaN K N * τ
  have hconst_int :
      (∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ (agentFlowMap K τ) z).det| ∂volume) =
        ENNReal.ofReal (Real.exp (-c_exp)) * volume S := by
    have hcongr : EqOn (fun z ↦ ENNReal.ofReal |(fderiv ℝ (agentFlowMap K τ) z).det|)
        (fun _ ↦ ENNReal.ofReal (Real.exp (-c_exp))) S := fun z hz ↦ by
      dsimp only
      rw [(hgood_on_S z hz).2]
      dsimp only [c_exp]
      congr 2; ring
    rw [setLIntegral_congr_fun hS_meas hcongr, setLIntegral_const]
  have himg_le : volume (agentFlowMap K τ '' S) ≤ volume W :=
    measure_mono (by rintro _ ⟨z, ⟨⟨_, hzW⟩, _⟩, rfl⟩; exact hzW)
  have hprod_le : ENNReal.ofReal (Real.exp (-c_exp)) * volume S ≤ volume W :=
    (hconst_int.symm.trans hjac).trans_le himg_le
  rw [hvol_eq]
  calc volume S
      = (ENNReal.ofReal (Real.exp c_exp) * ENNReal.ofReal (Real.exp (-c_exp))) * volume S := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (Real.exp c_exp) * (ENNReal.ofReal (Real.exp (-c_exp)) * volume S) :=
        mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (Real.exp c_exp) * volume W := by gcongr

end MultiCrossingJacobian

end Papers.arxiv_2110_08099
end
