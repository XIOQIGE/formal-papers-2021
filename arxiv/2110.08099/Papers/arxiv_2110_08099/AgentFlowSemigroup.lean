module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.AgentLocalLipschitz
public import Papers.arxiv_2110_08099.AgentDoubleIsoRank


/-!
# Section 3: Fixed-Time Multi-Crossing Flow Semigroup, Openness, and Pullback Nullity

This module constructs the fixed-time multi-crossing phase-space flow `agentFlowMap K τ` on its
open domain `agentFlowDomain K τ ⊆ \mathcal{R} \cup \mathcal{S}_r^*` for all $N \ge 1$, $d \ge 1$,
and $\tau \ge 0$, proves its semigroup law, joint local Lipschitz continuity, and time-reversal
injectivity, and computes its Fréchet Jacobian determinant across arbitrarily many transverse
iso-rank crossings:
$$|\det D\Phi_\tau(z_0)| = \exp(-d N \gamma_N \tau)$$
for Lebesgue-almost-every $z_0 \in \mathrm{agentFlowDomain}(K, \tau)$, yielding the exact Haar
volume pullback inequality
$$\mathrm{volume}(\mathrm{agentFlowDomain}(K, \tau) \cap \Phi_\tau^{-1}(W))
  \le \exp(d N \gamma_N \tau) \, \mathrm{volume}(W)$$
for every measurable set $W$.

## Main declarations

* `agentFlowDomain`
* `agentFlowMap`
* `isOpen_agentFlowDomain`
* `injOn_agentFlowMap`
* `finite_crossings_on_Icc`
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev AgentPos (N d : ℕ) := Fin N → Space d
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

section FixedTimeFlow

/-- Time-translation of an `IsAgentTrajectory` on an open interval `Ioo a b`. -/
theorem IsAgentTrajectory.shift_Ioo {N d : ℕ} {K : ℝ → ℝ}
    {a b : ℝ} {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K (Ioo a b) X V) (t₀ : ℝ) :
    IsAgentTrajectory K (Ioo (a - t₀) (b - t₀))
      (fun s ↦ X (t₀ + s)) (fun s ↦ V (t₀ + s)) := by
  have hpre : (fun s ↦ t₀ + s) ⁻¹' Ioo a b = Ioo (a - t₀) (b - t₀) := by
    ext s; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  simpa only [hpre] using htraj.shift t₀

/-- Restriction of an `IsAgentTrajectory` to a sub-open interval. -/
theorem agentTrajectory_restr_Ioo {N d : ℕ} {K : ℝ → ℝ}
    {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁)
    {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (h : IsAgentTrajectory K (Ioo a₁ b₁) X V) :
    IsAgentTrajectory K (Ioo a₂ b₂) X V := by
  have hsub : Ioo a₂ b₂ ⊆ Ioo a₁ b₁ := Ioo_subset_Ioo ha hb
  have hsub_int : Ioo a₂ b₂ ⊆ interior (Ioo a₁ b₁) := by rw [interior_Ioo]; exact hsub
  rw [isAgentTrajectory_iff, interior_Ioo]
  exact ⟨fun i ↦ ⟨(h.1 i).1.mono hsub, (h.1 i).2.mono hsub⟩,
    fun i t ht ↦ h.2.1 i t (hsub_int ht),
    fun t ht ↦ h.2.2.1 t (hsub_int ht),
    fun i t ht ↦ h.2.2.2 i t (hsub_int ht)⟩

/-- Domain of initial states $z_0 \in \mathcal{R} \cup \mathcal{S}_r^*$ admitting a valid
`IsAgentTrajectory` on an open interval $(-\delta, \tau + \delta)$ covering $[0, \tau]$. -/
def agentFlowDomain {N d : ℕ} (K : ℝ → ℝ) (τ : ℝ) :
    Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  {z₀ | (isRegularAgentState z₀.1 z₀.2 ∨ isIsoRankRegularStateExt z₀.1 z₀.2) ∧
    ∃ δ > 0, ∃ X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsAgentTrajectory K (Ioo (-δ) (τ + δ)) X V ∧ X 0 = z₀.1 ∧ V 0 = z₀.2}

/-- Fixed-time multi-crossing phase-space flow map $\Phi_\tau(z_0) = (X(\tau), V(\tau))$ for
$\tau \ge 0$ and $z_0 \in \mathrm{agentFlowDomain}(K, \tau)$ (defaulting to $z_0$ outside). -/
def agentFlowMap {N d : ℕ} (K : ℝ → ℝ) (τ : ℝ)
    (z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : 0 ≤ τ ∧ z₀ ∈ agentFlowDomain K τ then
    (h.2.2.choose_spec.2.choose τ, h.2.2.choose_spec.2.choose_spec.choose τ)
  else z₀

/-- Evaluation of `agentFlowMap K τ` along any witnessing `IsAgentTrajectory`. -/
theorem agentFlowMap_apply_of_trajectory {N d : ℕ} [NeZero N] {K : ℝ → ℝ}
    {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : a < 0) (hb : τ < b)
    {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K (Ioo a b) X V)
    {z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hX0 : X 0 = z₀.1) (hV0 : V 0 = z₀.2) :
    z₀ ∈ agentFlowDomain K τ ∧ agentFlowMap K τ z₀ = (X τ, V τ) := by
  have h0_int : (0 : ℝ) ∈ interior (Ioo a b) := by
    rw [interior_Ioo]; exact ⟨ha, hτ.trans_lt hb⟩
  have hz₀_om : isRegularAgentState z₀.1 z₀.2 ∨ isIsoRankRegularStateExt z₀.1 z₀.2 := by
    rw [← hX0, ← hV0]; exact htraj.2.2.1 0 h0_int
  let δ : ℝ := min (-a) (b - τ)
  have hδ_pos : 0 < δ := lt_min (neg_pos.mpr ha) (sub_pos.mpr hb)
  have hrestr : IsAgentTrajectory K (Ioo (-δ) (τ + δ)) X V :=
    agentTrajectory_restr_Ioo (by dsimp [δ]; linarith [min_le_left (-a) (b - τ)])
      (by dsimp [δ]; linarith [min_le_right (-a) (b - τ)]) htraj
  have hmem : z₀ ∈ agentFlowDomain K τ := ⟨hz₀_om, δ, hδ_pos, X, V, hrestr, hX0, hV0⟩
  refine ⟨hmem, ?_⟩
  have hcond : 0 ≤ τ ∧ z₀ ∈ agentFlowDomain K τ := ⟨hτ, hmem⟩
  classical
  dsimp only [agentFlowMap]
  split_ifs
  set δ₁ := hcond.2.2.choose
  have hδ₁ : 0 < δ₁ := hcond.2.2.choose_spec.1
  set X₁ := hcond.2.2.choose_spec.2.choose
  set V₁ := hcond.2.2.choose_spec.2.choose_spec.choose
  obtain ⟨htraj₁, hX₁0, hV₁0⟩ := hcond.2.2.choose_spec.2.choose_spec.choose_spec
  let δ_min : ℝ := min δ δ₁
  have hδm : 0 < δ_min := lt_min hδ_pos hδ₁
  have h1 := agentTrajectory_restr_Ioo (a₂ := -δ_min) (b₂ := τ + δ_min)
    (neg_le_neg (min_le_right δ δ₁)) (by dsimp [δ_min]; linarith [min_le_right δ δ₁]) htraj₁
  have h2 := agentTrajectory_restr_Ioo (a₂ := -δ_min) (b₂ := τ + δ_min)
    (neg_le_neg (min_le_left δ δ₁)) (by dsimp [δ_min]; linarith [min_le_left δ δ₁]) hrestr
  have hag := agentTrajectory_unique_on_Ioo h1 h2
    (t₀ := 0) ⟨neg_lt_zero.mpr hδm, by linarith⟩
    (hX₁0.trans hX0.symm) (hV₁0.trans hV0.symm)
    τ ⟨by linarith, by linarith⟩
  exact Prod.ext hag.1 hag.2

/-- Time-zero identity for `agentFlowDomain` and `agentFlowMap`. -/
theorem mem_agentFlowDomain_zero {N d : ℕ} [NeZero N] {K : ℝ → ℝ}
    {z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (h0 : isRegularAgentState z₀.1 z₀.2 ∨ isIsoRankRegularStateExt z₀.1 z₀.2) :
    z₀ ∈ agentFlowDomain K 0 ∧ agentFlowMap K 0 z₀ = z₀ := by
  obtain ⟨δ, hδ, X, V, htraj, hX0, hV0, _, _⟩ := exists_unique_local_agentTrajectory K h0
  obtain ⟨hm, heq⟩ := agentFlowMap_apply_of_trajectory le_rfl (neg_lt_zero.mpr hδ) hδ
    htraj hX0 hV0
  exact ⟨hm, heq.trans (Prod.ext hX0 hV0)⟩

/-- Downward monotonicity of `agentFlowDomain` in time. -/
theorem mem_agentFlowDomain_of_le {N d : ℕ} [NeZero N] {K : ℝ → ℝ}
    {s τ : ℝ} (hs : 0 ≤ s) (hsτ : s ≤ τ)
    {z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hz₀ : z₀ ∈ agentFlowDomain K τ) :
    z₀ ∈ agentFlowDomain K s := by
  obtain ⟨_, δ, hδ, X, V, htraj, hX0, hV0⟩ := hz₀
  exact (agentFlowMap_apply_of_trajectory hs (neg_lt_zero.mpr hδ) (by linarith) htraj hX0 hV0).1

/-- Semigroup composition law for `agentFlowDomain` and `agentFlowMap`. -/
theorem agentFlowMap_add_of_mem {N d : ℕ} [NeZero N] {K : ℝ → ℝ}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hz_s : z₀ ∈ agentFlowDomain K s) (hz_t : agentFlowMap K s z₀ ∈ agentFlowDomain K t) :
    z₀ ∈ agentFlowDomain K (s + t) ∧
    agentFlowMap K (s + t) z₀ = agentFlowMap K t (agentFlowMap K s z₀) := by
  obtain ⟨_, δ₁, hδ₁, X₁, V₁, htr₁, hX₁0, hV₁0⟩ := hz_s
  have hmap_s := (agentFlowMap_apply_of_trajectory hs (neg_lt_zero.mpr hδ₁)
    (by linarith) htr₁ hX₁0 hV₁0).2
  obtain ⟨_, δ₂, hδ₂, X₂, V₂, htr₂, hX₂0, hV₂0⟩ := hz_t
  have hmap_t := (agentFlowMap_apply_of_trajectory ht (neg_lt_zero.mpr hδ₂)
    (by linarith) htr₂ hX₂0 hV₂0).2
  have hsh : IsAgentTrajectory K (Ioo (s - δ₂) (s + t + δ₂))
      (fun u ↦ X₂ (u - s)) (fun u ↦ V₂ (u - s)) := by
    have h1 := htr₂.shift_Ioo (-s)
    have hI : Ioo (-δ₂ - -s) (t + δ₂ - -s) = Ioo (s - δ₂) (s + t + δ₂) := by
      congr 1 <;> ring
    have hfX : (fun u ↦ X₂ (-s + u)) = (fun u ↦ X₂ (u - s)) :=
      funext fun u ↦ congrArg X₂ (by ring)
    have hfV : (fun u ↦ V₂ (-s + u)) = (fun u ↦ V₂ (u - s)) :=
      funext fun u ↦ congrArg V₂ (by ring)
    rwa [hI, hfX, hfV] at h1
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hr₁ := agentTrajectory_restr_Ioo (a₂ := -δ) (b₂ := s + δ)
    (neg_le_neg (min_le_left δ₁ δ₂)) (by dsimp [δ]; linarith [min_le_left δ₁ δ₂]) htr₁
  have hr₂ := agentTrajectory_restr_Ioo (a₂ := s - δ) (b₂ := s + t + δ)
    (by dsimp [δ]; linarith [min_le_right δ₁ δ₂])
    (by dsimp [δ]; linarith [min_le_right δ₁ δ₂]) hsh
  obtain ⟨hgl, hag₁, hag₂⟩ := agentTrajectory_glue_Ioo
    (a := -δ) (b := s + δ) (c := s - δ) (d_end := s + t + δ)
    (by linarith) (by linarith) (by linarith) hr₁ hr₂
    (t₀ := s) ⟨by linarith, by linarith⟩
    ((congrArg Prod.fst hmap_s).symm.trans (by simp [sub_self, hX₂0]))
    ((congrArg Prod.snd hmap_s).symm.trans (by simp [sub_self, hV₂0]))
  have h0_ag := hag₁ 0 ⟨neg_lt_zero.mpr hδ, by linarith⟩
  have hst_ag := hag₂ (s + t) ⟨by linarith, by linarith⟩
  obtain ⟨hmem_st, hmap_st⟩ := agentFlowMap_apply_of_trajectory (add_nonneg hs ht)
    (neg_lt_zero.mpr hδ) (by linarith) hgl (h0_ag.1.trans hX₁0) (h0_ag.2.trans hV₁0)
  refine ⟨hmem_st, ?_⟩
  dsimp only at hst_ag
  rw [hmap_st, hst_ag.1, hst_ag.2, add_sub_cancel_left, ← hmap_t]

private lemma exists_lipschitz_agentFlowMap_around {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {z₀ : AgentState N d} (hz₀ : z₀ ∈ agentFlowDomain K τ) :
    ∃ (η : ℝ) (U : Set (AgentState N d)) (L : ℝ≥0),
      0 < η ∧ IsOpen U ∧ z₀ ∈ U ∧
      (∀ s ∈ Ioo (τ - η) (τ + η), 0 ≤ s → U ⊆ agentFlowDomain K s) ∧
      LipschitzOnWith L
        (fun p : ℝ × AgentState N d ↦ agentFlowMap K p.1 p.2)
        ((Ioo (τ - η) (τ + η) ∩ Ici 0) ×ˢ U) := by
  obtain ⟨hz₀_om, δ₀, hδ₀, X₀, V₀, htraj₀, hX₀0, hV₀0⟩ := hz₀
  let P_good (T : ℝ) : Prop :=
    ∃ (η : ℝ) (U : Set (AgentState N d)) (L : ℝ≥0),
      0 < η ∧ IsOpen U ∧ z₀ ∈ U ∧
      (∀ s ∈ Ioo (T - η) (T + η), 0 ≤ s → U ⊆ agentFlowDomain K s) ∧
      LipschitzOnWith L
        (fun p : ℝ × AgentState N d ↦ agentFlowMap K p.1 p.2)
        ((Ioo (T - η) (T + η) ∩ Ici 0) ×ˢ U)
  have hP0 : P_good 0 := by
    obtain ⟨τ_l, U_l, Φ_l, L_l, hτ_l, hU_open, hz₀_U, _, htr_l, hlip_l⟩ :=
      exists_localFlow_lipschitzOnWith K hz₀_om
    refine ⟨τ_l / 2, U_l, L_l, half_pos hτ_l, hU_open, hz₀_U, fun s hs hs0 z hz ↦ ?_, ?_⟩
    · exact (agentFlowMap_apply_of_trajectory hs0 (neg_lt_zero.mpr hτ_l)
        (by linarith [hs.2]) (htr_l z hz).2
        (congrArg Prod.fst (htr_l z hz).1) (congrArg Prod.snd (htr_l z hz).1)).1
    · refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
      have heq_l (r : ℝ × AgentState N d)
          (hr : r ∈ (Ioo (0 - τ_l / 2) (0 + τ_l / 2) ∩ Ici 0) ×ˢ U_l) :
          r ∈ Ioo (-τ_l) τ_l ×ˢ U_l ∧ agentFlowMap K r.1 r.2 = Φ_l r.1 r.2 :=
        ⟨⟨⟨by linarith [hr.1.1.1, hτ_l], by linarith [hr.1.1.2, hτ_l]⟩, hr.2⟩,
          (agentFlowMap_apply_of_trajectory hr.1.2 (neg_lt_zero.mpr hτ_l)
            (by linarith [hr.1.1.2, hτ_l]) (htr_l r.2 hr.2).2
            (congrArg Prod.fst (htr_l r.2 hr.2).1)
            (congrArg Prod.snd (htr_l r.2 hr.2).1)).2⟩
      rw [(heq_l p hp).2, (heq_l q hq).2]
      exact hlip_l.dist_le_mul p (heq_l p hp).1 q (heq_l q hq).1
  have hP_open : ∀ T, P_good T → ∃ η > 0, ∀ T' ∈ Ioo (T - η) (T + η), P_good T' := by
    rintro T ⟨η, U, L, hη, hU_o, hzU, hdom, hlip⟩
    refine ⟨η / 2, half_pos hη, fun T' hT' ↦ ⟨η / 2, U, L, half_pos hη, hU_o, hzU, ?_, ?_⟩⟩
    · intro s hs hs0
      exact hdom s ⟨by linarith [hs.1, hT'.1], by linarith [hs.2, hT'.2]⟩ hs0
    · exact hlip.mono (prod_mono_left (inter_subset_inter_left _ fun s hs ↦
        ⟨by linarith [hs.1, hT'.1], by linarith [hs.2, hT'.2]⟩))
  by_contra hnot_τ
  let B_bad : Set ℝ := {t ∈ Icc 0 τ | ¬ P_good t}
  have hB_ne : B_bad.Nonempty := ⟨τ, ⟨hτ, le_rfl⟩, hnot_τ⟩
  have hB_bdd : BddBelow B_bad := ⟨0, fun _ ht ↦ ht.1.1⟩
  let T_star : ℝ := sInf B_bad
  have hT_nn : 0 ≤ T_star := le_csInf hB_ne fun _ ht ↦ ht.1.1
  have hT_le : T_star ≤ τ := (csInf_le hB_bdd ⟨⟨hτ, le_rfl⟩, hnot_τ⟩)
  have hT_pos : 0 < T_star := by
    obtain ⟨η₀, hη₀, h0_nb⟩ := hP_open 0 hP0
    have hle : min (η₀ / 2) τ ≤ T_star := le_csInf hB_ne fun t ht ↦ by
      by_contra hlt
      push Not at hlt
      exact ht.2 (h0_nb t ⟨by linarith [ht.1.1], by linarith [min_le_left (η₀ / 2) τ, hlt]⟩)
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · exact absurd hP0 hnot_τ
    · exact (lt_min (half_pos hη₀) hτ_pos).trans_le hle
  -- Prove `P_good T_star`, contradicting `T_star = sInf B_bad` + `hP_open`
  have hw_om : isRegularAgentState (X₀ T_star) (V₀ T_star) ∨
      isIsoRankRegularStateExt (X₀ T_star) (V₀ T_star) :=
    htraj₀.2.2.1 T_star (by rw [interior_Ioo]; exact ⟨by linarith, by linarith⟩)
  obtain ⟨τ_w, U_w, Φ_w, L_w, hτ_w, hUw_open, hw_Uw, _, htr_w, hlip_w⟩ :=
    exists_localFlow_lipschitzOnWith K hw_om
  have hcont₀ : ContinuousAt (fun t ↦ (X₀ t, V₀ t)) T_star :=
    ((continuousOn_pi.mpr fun i ↦ (htraj₀.1 i).1).prodMk
      (continuousOn_pi.mpr fun i ↦ (htraj₀.1 i).2)).continuousAt
      (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ_c, hδ_c, hball_c⟩ := Metric.continuousAt_iff.mp hcont₀
    (Metric.isOpen_iff.mp hUw_open _ hw_Uw).choose
    (Metric.isOpen_iff.mp hUw_open _ hw_Uw).choose_spec.1
  let step : ℝ := min (T_star / 2) (min (τ_w / 3) (δ_c / 2))
  have hstep_pos : 0 < step := lt_min (half_pos hT_pos) (lt_min (by positivity) (half_pos hδ_c))
  let T₁ : ℝ := T_star - step
  have hT₁_pos : 0 < T₁ := by
    have hle : step ≤ T_star / 2 := min_le_left _ _
    dsimp [T₁]; linarith
  have hT₁_lt : T₁ < T_star := sub_lt_self T_star hstep_pos
  have hP_T₁ : P_good T₁ := by
    by_contra hnot₁
    exact not_le_of_gt hT₁_lt (csInf_le hB_bdd ⟨⟨hT₁_pos.le, hT₁_lt.le.trans hT_le⟩, hnot₁⟩)
  obtain ⟨η₁, U₁, L₁, hη₁, hU₁_open, hz₀_U₁, hdom₁, hlip₁⟩ := hP_T₁
  have hmap_T₁_z₀ : agentFlowMap K T₁ z₀ = (X₀ T₁, V₀ T₁) :=
    (agentFlowMap_apply_of_trajectory hT₁_pos.le (neg_lt_zero.mpr hδ₀)
      (by linarith) htraj₀ hX₀0 hV₀0).2
  have hw₁_Uw : (X₀ T₁, V₀ T₁) ∈ U_w := by
    refine (Metric.isOpen_iff.mp hUw_open _ hw_Uw).choose_spec.2 (hball_c ?_)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hT₁_lt)]
    have hle : step ≤ δ_c / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [T₁]; linarith
  have hlip_T₁ : LipschitzOnWith L₁ (agentFlowMap K T₁) U₁ := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hm1 : (T₁, z₁) ∈ (Ioo (T₁ - η₁) (T₁ + η₁) ∩ Ici 0) ×ˢ U₁ :=
      ⟨⟨⟨sub_lt_self T₁ hη₁, lt_add_of_pos_right T₁ hη₁⟩, hT₁_pos.le⟩, hz₁⟩
    have hm2 : (T₁, z₂) ∈ (Ioo (T₁ - η₁) (T₁ + η₁) ∩ Ici 0) ×ˢ U₁ :=
      ⟨⟨⟨sub_lt_self T₁ hη₁, lt_add_of_pos_right T₁ hη₁⟩, hT₁_pos.le⟩, hz₂⟩
    simpa [Prod.dist_eq] using hlip₁.dist_le_mul (T₁, z₁) hm1 (T₁, z₂) hm2
  obtain ⟨r_u, hr_u, hball_u⟩ := Metric.isOpen_iff.mp hU₁_open z₀ hz₀_U₁
  obtain ⟨r_w, hr_w, hball_w⟩ := Metric.isOpen_iff.mp hUw_open (agentFlowMap K T₁ z₀)
    (hmap_T₁_z₀.symm ▸ hw₁_Uw)
  let r_U' : ℝ := min r_u (r_w / ((L₁ : ℝ) + 1))
  have hr_U'_pos : 0 < r_U' := lt_min hr_u (div_pos hr_w (by positivity))
  let U' : Set (AgentState N d) := Metric.ball z₀ r_U'
  have hU'_sub_U₁ : U' ⊆ U₁ := fun z hz ↦
    hball_u (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _)))
  have hU'_maps : ∀ z ∈ U', agentFlowMap K T₁ z ∈ U_w := fun z hz ↦ by
    refine hball_w (Metric.mem_ball.mpr ?_)
    have hd := hlip_T₁.dist_le_mul z (hU'_sub_U₁ hz) z₀ hz₀_U₁
    have hz_lt : dist z z₀ < r_w / ((L₁ : ℝ) + 1) :=
      (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    calc dist (agentFlowMap K T₁ z) (agentFlowMap K T₁ z₀)
        ≤ (L₁ : ℝ) * dist z z₀ := hd
      _ ≤ ((L₁ : ℝ) + 1) * dist z z₀ :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((L₁ : ℝ) + 1) * (r_w / ((L₁ : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hz_lt (by positivity)
      _ = r_w := by field_simp [(by positivity : ((L₁ : ℝ) + 1) ≠ 0)]
  let η_star : ℝ := step / 2
  have hη_star : 0 < η_star := half_pos hstep_pos
  have hP_Tstar : P_good T_star := by
    refine ⟨η_star, U', L_w * (1 + L₁), hη_star, Metric.isOpen_ball,
      Metric.mem_ball_self hr_U'_pos, fun s hs _ z hz ↦ ?_,
      LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
    · have hs_gt : T₁ < s := by dsimp [T₁, η_star] at hs ⊢; linarith [hs.1]
      have hs_diff_lt : s - T₁ < τ_w := by
        have hle : step ≤ τ_w / 3 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [T₁, η_star] at hs ⊢; linarith [hs.2]
      have hz_T₁ : z ∈ agentFlowDomain K T₁ :=
        hdom₁ T₁ ⟨sub_lt_self T₁ hη₁, lt_add_of_pos_right T₁ hη₁⟩ hT₁_pos.le (hU'_sub_U₁ hz)
      have hw_z := hU'_maps z hz
      have hw_dom : agentFlowMap K T₁ z ∈ agentFlowDomain K (s - T₁) :=
        (agentFlowMap_apply_of_trajectory (sub_pos.mpr hs_gt).le (neg_lt_zero.mpr hτ_w)
          hs_diff_lt (htr_w _ hw_z).2
          (congrArg Prod.fst (htr_w _ hw_z).1) (congrArg Prod.snd (htr_w _ hw_z).1)).1
      simpa [add_sub_cancel] using (agentFlowMap_add_of_mem hT₁_pos.le
        (sub_pos.mpr hs_gt).le hz_T₁ hw_dom).1
    · have hrepr (r : ℝ × AgentState N d)
          (hr : r ∈ (Ioo (T_star - η_star) (T_star + η_star) ∩ Ici 0) ×ˢ U') :
          r.1 - T₁ ∈ Ioo (-τ_w) τ_w ∧ agentFlowMap K T₁ r.2 ∈ U_w ∧
          agentFlowMap K r.1 r.2 = Φ_w (r.1 - T₁) (agentFlowMap K T₁ r.2) := by
        have hr_gt : T₁ < r.1 := by dsimp [T₁, η_star] at hr ⊢; linarith [hr.1.1.1]
        have hr_lt : r.1 - T₁ < τ_w := by
          have hle : step ≤ τ_w / 3 := (min_le_right _ _).trans (min_le_left _ _)
          dsimp [T₁, η_star] at hr ⊢; linarith [hr.1.1.2]
        have hz_T₁ : r.2 ∈ agentFlowDomain K T₁ :=
          hdom₁ T₁ ⟨sub_lt_self T₁ hη₁, lt_add_of_pos_right T₁ hη₁⟩ hT₁_pos.le (hU'_sub_U₁ hr.2)
        have hw_z := hU'_maps r.2 hr.2
        obtain ⟨hw_dom, hw_eq⟩ := agentFlowMap_apply_of_trajectory (sub_pos.mpr hr_gt).le
          (neg_lt_zero.mpr hτ_w) hr_lt (htr_w _ hw_z).2
          (congrArg Prod.fst (htr_w _ hw_z).1) (congrArg Prod.snd (htr_w _ hw_z).1)
        have hadd := (agentFlowMap_add_of_mem hT₁_pos.le (sub_pos.mpr hr_gt).le hz_T₁ hw_dom).2
        rw [add_sub_cancel] at hadd
        exact ⟨⟨by linarith [hτ_w], hr_lt⟩, hw_z, hadd.trans hw_eq⟩
      obtain ⟨hp1, hp2, hp3⟩ := hrepr p hp
      obtain ⟨hq1, hq2, hq3⟩ := hrepr q hq
      rw [hp3, hq3]
      have hd_w := hlip_w.dist_le_mul (p.1 - T₁, agentFlowMap K T₁ p.2) ⟨hp1, hp2⟩
        (q.1 - T₁, agentFlowMap K T₁ q.2) ⟨hq1, hq2⟩
      have hd_z : dist (agentFlowMap K T₁ p.2) (agentFlowMap K T₁ q.2) ≤
          (L₁ : ℝ) * dist p q :=
        (hlip_T₁.dist_le_mul p.2 (hU'_sub_U₁ hp.2) q.2 (hU'_sub_U₁ hq.2)).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) L₁.coe_nonneg)
      have hd_t : dist (p.1 - T₁) (q.1 - T₁) ≤ dist p q := by
        rw [dist_sub_right]; exact le_max_left _ _
      have hd_pair : dist (p.1 - T₁, agentFlowMap K T₁ p.2) (q.1 - T₁, agentFlowMap K T₁ q.2) ≤
          (1 + (L₁ : ℝ)) * dist p q :=
        max_le (hd_t.trans (by nlinarith [ (dist_nonneg : 0 ≤ dist p q), L₁.coe_nonneg]))
          (hd_z.trans (by nlinarith [ (dist_nonneg : 0 ≤ dist p q)]))
      push_cast
      calc dist (Φ_w (p.1 - T₁) (agentFlowMap K T₁ p.2))
            (Φ_w (q.1 - T₁) (agentFlowMap K T₁ q.2))
          ≤ (L_w : ℝ) *
              dist (p.1 - T₁, agentFlowMap K T₁ p.2) (q.1 - T₁, agentFlowMap K T₁ q.2) := hd_w
        _ ≤ (L_w : ℝ) * ((1 + (L₁ : ℝ)) * dist p q) :=
            mul_le_mul_of_nonneg_left hd_pair L_w.coe_nonneg
        _ = (L_w : ℝ) * (1 + (L₁ : ℝ)) * dist p q := by ring
  obtain ⟨η_s, hη_s, hnb_s⟩ := hP_open T_star hP_Tstar
  rcases eq_or_lt_of_le hT_le with hT_eq | hT_lt_τ
  · rw [hT_eq] at hP_Tstar
    exact hnot_τ hP_Tstar
  · have hlt_inf : T_star < T_star + min (η_s / 2) (τ - T_star) :=
      lt_add_of_pos_right T_star (lt_min (half_pos hη_s) (sub_pos.mpr hT_lt_τ))
    obtain ⟨t_b, ht_b_mem, ht_b_lt⟩ := exists_lt_of_csInf_lt hB_ne hlt_inf
    have ht_b_ge : T_star ≤ t_b := csInf_le hB_bdd ht_b_mem
    exact ht_b_mem.2 (hnb_s t_b ⟨by linarith,
      by linarith [min_le_left (η_s / 2) (τ - T_star), ht_b_lt]⟩)

/-- For every $\tau \ge 0$, `agentFlowDomain K τ` is an open subset of phase space. -/
theorem isOpen_agentFlowDomain {N d : ℕ} [NeZero N] (K : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsOpen (agentFlowDomain (N := N) (d := d) K τ) := by
  rw [isOpen_iff_forall_mem_open]
  intro z₀ hz₀
  obtain ⟨η, U, _, hη, hU_open, hz₀_U, hdom, _⟩ :=
    exists_lipschitz_agentFlowMap_around K hτ hz₀
  exact ⟨U, hdom τ ⟨sub_lt_self τ hη, lt_add_of_pos_right τ hη⟩ hτ, hU_open, hz₀_U⟩

/-- On `agentFlowDomain K τ`, `agentFlowMap K τ` is continuous. -/
theorem continuousOn_agentFlowMap {N d : ℕ} [NeZero N] (K : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (agentFlowMap (N := N) (d := d) K τ) (agentFlowDomain K τ) := by
  intro z₀ hz₀
  obtain ⟨η, U, L, hη, hU_open, hz₀_U, _, hlip⟩ :=
    exists_lipschitz_agentFlowMap_around K hτ hz₀
  have hlip_U : LipschitzOnWith L (agentFlowMap K τ) U :=
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa [Prod.dist_eq] using hlip.dist_le_mul (τ, z₁)
        ⟨⟨⟨sub_lt_self τ hη, lt_add_of_pos_right τ hη⟩, hτ⟩, hz₁⟩
        (τ, z₂) ⟨⟨⟨sub_lt_self τ hη, lt_add_of_pos_right τ hη⟩, hτ⟩, hz₂⟩
  exact (hlip_U.continuousOn.continuousAt (hU_open.mem_nhds hz₀_U)).continuousWithinAt

private def negVelState {N d : ℕ} (z : AgentState N d) : AgentState N d := (z.1, -z.2)

private lemma negVelState_involutive {N d : ℕ} (z : AgentState N d) :
    negVelState (negVelState z) = z := by
  simp [negVelState]

private lemma dist_negVelState {N d : ℕ} (z₁ z₂ : AgentState N d) :
    dist (negVelState z₁) (negVelState z₂) = dist z₁ z₂ := by
  simp [negVelState, Prod.dist_eq, dist_neg_neg]

private lemma agentFlowMap_time_rev {N d : ℕ} [NeZero N] {K : ℝ → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {z₀ : AgentState N d} (hz₀ : z₀ ∈ agentFlowDomain K τ) :
    negVelState (agentFlowMap K τ z₀) ∈ agentFlowDomain (-K) τ ∧
    negVelState (agentFlowMap (-K) τ (negVelState (agentFlowMap K τ z₀))) = z₀ := by
  obtain ⟨_, δ, hδ, X, V, htraj, hX0, hV0⟩ := hz₀
  have hmap := (agentFlowMap_apply_of_trajectory hτ (neg_lt_zero.mpr hδ)
    (by linarith) htraj hX0 hV0).2
  have hrev_sh : IsAgentTrajectory (-K) (Ioo (-δ) (τ + δ))
      (fun u ↦ X (τ - u)) (fun u ↦ -V (τ - u)) := by
    have h1 := (htraj.shift_Ioo τ).time_rev
    have hI : Ioo (-(τ + δ - τ)) (-(-δ - τ)) = Ioo (-δ) (τ + δ) := by congr 1 <;> ring
    have hfX : (fun u ↦ X (τ + -u)) = (fun u ↦ X (τ - u)) :=
      funext fun u ↦ congrArg X (by ring)
    have hfV : (fun u ↦ -V (τ + -u)) = (fun u ↦ -V (τ - u)) :=
      funext fun u ↦ congrArg (fun v ↦ -V v) (by ring)
    rwa [hI, hfX, hfV] at h1
  obtain ⟨hm_rev, heq_rev⟩ := agentFlowMap_apply_of_trajectory hτ (neg_lt_zero.mpr hδ)
    (by linarith) hrev_sh (z₀ := negVelState (agentFlowMap K τ z₀))
    (by simp [negVelState, hmap]) (by simp [negVelState, hmap])
  refine ⟨hm_rev, ?_⟩
  rw [heq_rev]
  simp [negVelState, hX0, hV0]

/-- Time-reversal implies `agentFlowMap K τ` is injective on `agentFlowDomain K τ`. -/
theorem injOn_agentFlowMap {N d : ℕ} [NeZero N] (K : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    InjOn (agentFlowMap (N := N) (d := d) K τ) (agentFlowDomain K τ) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 := (agentFlowMap_time_rev hτ hz₁).2
  have h2 := (agentFlowMap_time_rev hτ hz₂).2
  exact h1.symm.trans
    ((congrArg (fun w ↦ negVelState (agentFlowMap (-K) τ (negVelState w))) heq).trans h2)

/-- Lebesgue nullity of initial states in `agentFlowDomain K τ` landing on $\mathcal{S}$ at
time $\tau$. -/
theorem volume_agentFlowMap_preimage_isoRank_eq_zero {N d : ℕ} [NeZero N] [NeZero d]
    (K : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    volume {z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      z₀ ∈ agentFlowDomain K τ ∧
        isIsoRankState (agentFlowMap K τ z₀).1 (agentFlowMap K τ z₀).2} = 0 := by
  let G_rev : Set (AgentState N d) := negVelState ⁻¹' agentFlowDomain (-K) τ
  let Ψ : AgentState N d → AgentState N d := fun w ↦
    negVelState (agentFlowMap (-K) τ (negVelState w))
  have hsub : {z₀ : AgentState N d | z₀ ∈ agentFlowDomain K τ ∧
      isIsoRankState (agentFlowMap K τ z₀).1 (agentFlowMap K τ z₀).2} ⊆
      Ψ '' {w ∈ G_rev | isIsoRankState w.1 w.2} := by
    rintro z₀ ⟨hz₀, hiso⟩
    obtain ⟨hm_rev, hinv_rev⟩ := agentFlowMap_time_rev hτ hz₀
    exact ⟨agentFlowMap K τ z₀, ⟨hm_rev, hiso⟩, hinv_rev⟩
  refine measure_mono_null hsub (volume_locallyLipschitz_image_isIsoRankState_eq_zero ?_)
  intro w hw
  obtain ⟨η, U, L, hη, hU_open, hw_U, _, hlip⟩ :=
    exists_lipschitz_agentFlowMap_around (-K) hτ hw
  let W : Set (AgentState N d) := negVelState ⁻¹' U
  have hW_open : IsOpen W := hU_open.preimage (continuous_fst.prodMk continuous_snd.neg)
  refine ⟨L, W, mem_nhdsWithin_of_mem_nhds (hW_open.mem_nhds hw_U),
    LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [dist_negVelState]
  have hd := hlip.dist_le_mul (τ, negVelState y₁)
    ⟨⟨⟨sub_lt_self τ hη, lt_add_of_pos_right τ hη⟩, hτ⟩, hy₁⟩
    (τ, negVelState y₂) ⟨⟨⟨sub_lt_self τ hη, lt_add_of_pos_right τ hη⟩, hτ⟩, hy₂⟩
  have hd_rhs : dist (τ, negVelState y₁) (τ, negVelState y₂) = dist y₁ y₂ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_negVelState]
  exact hd.trans_eq (congrArg ((L : ℝ) * ·) hd_rhs)

private lemma isDoubleIsoRankState_negVelState {N d : ℕ} (z : AgentState N d) :
    isDoubleIsoRankState (negVelState z) ↔ isDoubleIsoRankState z :=
  Iff.rfl

/-- Lebesgue nullity of initial states in `agentFlowDomain K τ` hitting $Z_{\mathrm{double}}$ on
$[0, \tau]$. -/
theorem volume_agentFlowDomain_hitting_double_eq_zero {N d : ℕ} [NeZero N] [NeZero d]
    (K : ℝ → ℝ) (τ : ℝ) :
    volume {z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      z₀ ∈ agentFlowDomain K τ ∧
        ∃ s ∈ Icc 0 τ, isDoubleIsoRankState (agentFlowMap K s z₀)} = 0 := by
  let 𝒟 : Set (ℝ × AgentState N d) :=
    {p | 0 < p.1 ∧ negVelState p.2 ∈ agentFlowDomain (-K) p.1}
  let Ψ : ℝ × AgentState N d → AgentState N d :=
    fun p ↦ negVelState (agentFlowMap (-K) p.1 (negVelState p.2))
  have h𝒟_lip : ∀ p ∈ 𝒟, ∃ C : ℝ≥0, ∃ W ∈ 𝓝[𝒟] p, LipschitzOnWith C Ψ W := by
    rintro ⟨s₀, w₀⟩ ⟨hs₀_pos, hw₀_dom⟩
    obtain ⟨η, U, L, hη, hU_open, hw₀_U, hdom, hlip⟩ :=
      exists_lipschitz_agentFlowMap_around (-K) hs₀_pos.le hw₀_dom
    let η' : ℝ := min η (s₀ / 2)
    have hη' : 0 < η' := lt_min hη (half_pos hs₀_pos)
    let V_p : Set (ℝ × AgentState N d) :=
      Ioo (s₀ - η') (s₀ + η') ×ˢ (negVelState ⁻¹' U)
    have hVp_open : IsOpen V_p :=
      isOpen_Ioo.prod (hU_open.preimage (continuous_fst.prodMk continuous_snd.neg))
    have hp_Vp : (s₀, w₀) ∈ V_p := ⟨⟨sub_lt_self s₀ hη', lt_add_of_pos_right s₀ hη'⟩, hw₀_U⟩
    have hVp_sub : V_p ⊆ 𝒟 := by
      rintro ⟨s, w⟩ ⟨hs_Ioo, hwU⟩
      have hs_pos : 0 < s := by
        have hle : η' ≤ s₀ / 2 := min_le_right _ _
        linarith [hs_Ioo.1]
      have hs_η : s ∈ Ioo (s₀ - η) (s₀ + η) :=
        ⟨by linarith [hs_Ioo.1, min_le_left η (s₀ / 2)],
          by linarith [hs_Ioo.2, min_le_left η (s₀ / 2)]⟩
      exact ⟨hs_pos, hdom s hs_η hs_pos.le hwU⟩
    have hlip_Vp : LipschitzOnWith L Ψ V_p :=
      LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ by
        rw [dist_negVelState]
        have hm (q : ℝ × AgentState N d) (hq : q ∈ V_p) :
            (q.1, negVelState q.2) ∈ (Ioo (s₀ - η) (s₀ + η) ∩ Ici 0) ×ˢ U :=
          ⟨⟨⟨by linarith [hq.1.1, min_le_left η (s₀ / 2)],
              by linarith [hq.1.2, min_le_left η (s₀ / 2)]⟩,
            (hVp_sub hq).1.le⟩, hq.2⟩
        have hd := hlip.dist_le_mul _ (hm q₁ hq₁) _ (hm q₂ hq₂)
        have hd_rhs : dist (q₁.1, negVelState q₁.2) (q₂.1, negVelState q₂.2) = dist q₁ q₂ := by
          simp only [Prod.dist_eq, negVelState, dist_neg_neg]
        exact hd.trans_eq (congrArg ((L : ℝ) * ·) hd_rhs)
    exact ⟨L, V_p, mem_nhdsWithin_of_mem_nhds (hVp_open.mem_nhds hp_Vp), hlip_Vp⟩
  have hsub : {z₀ : AgentState N d | z₀ ∈ agentFlowDomain K τ ∧
      ∃ s ∈ Icc 0 τ, isDoubleIsoRankState (agentFlowMap K s z₀)} ⊆
      {z₀ : AgentState N d | isDoubleIsoRankState z₀} ∪
        Ψ '' {p ∈ 𝒟 | isDoubleIsoRankState p.2} := by
    rintro z₀ ⟨hz₀, s, hs, hdouble⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · left
      have h0 := (mem_agentFlowDomain_zero (K := K) hz₀.1).2
      rwa [h0] at hdouble
    · right
      have hz_s := mem_agentFlowDomain_of_le hs_pos.le hs.2 hz₀
      obtain ⟨hm_rev, hinv_rev⟩ := agentFlowMap_time_rev hs_pos.le hz_s
      exact ⟨(s, agentFlowMap K s z₀), ⟨⟨hs_pos, hm_rev⟩, hdouble⟩, hinv_rev⟩
  have hnull0 : volume {z₀ : AgentState N d | isDoubleIsoRankState z₀} = 0 := by
    have h := volume_locallyLipschitz_pullback_doubleIsoRankState_eq_zero
      (𝒟 := univ) (Ψ := fun p : ℝ × AgentState N d ↦ p.2)
      fun _ _ ↦ ⟨1, univ, Filter.univ_mem, LipschitzWith.prod_snd.lipschitzOnWith⟩
    have heq : (fun p : ℝ × AgentState N d ↦ p.2) ''
        {p ∈ (univ : Set (ℝ × AgentState N d)) | isDoubleIsoRankState p.2} =
        {z₀ : AgentState N d | isDoubleIsoRankState z₀} := by
      ext z₀
      exact ⟨fun ⟨p, hp, heq_z⟩ ↦ heq_z ▸ hp.2, fun hz ↦ ⟨(0, z₀), ⟨trivial, hz⟩, rfl⟩⟩
    rwa [heq] at h
  exact measure_mono_null hsub (measure_union_null hnull0
    (volume_locallyLipschitz_pullback_doubleIsoRankState_eq_zero h𝒟_lip))

end FixedTimeFlow

/-- Along any `IsAgentTrajectory` on an open interval containing `[0, τ]`, the set of iso-rank
crossing times in `[0, τ]` is finite. -/
theorem finite_crossings_on_Icc {N d : ℕ} [NeZero N] {K : ℝ → ℝ}
    {a b τ : ℝ} (ha : a < 0) (hb : τ < b)
    {X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAgentTrajectory K (Ioo a b) X V) :
    {t ∈ Icc 0 τ | isIsoRankState (X t) (V t)}.Finite := by
  have hopen_cover : ∀ t : ℝ, ∃ η > 0, t ∈ Icc 0 τ →
      ∀ s ∈ Ioo (t - η) (t + η), s ≠ t → isRegularAgentState (X s) (V s) := by
    intro t
    by_cases ht : t ∈ Icc 0 τ
    · have ht_Ioo : t ∈ Ioo a b := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
      obtain ⟨δ_r, hδ_r, _, hreg_r⟩ :=
        eventually_right_const_weights_of_isAgentTrajectory htraj ht_Ioo
      have ht_rev : -t ∈ Ioo (-b) (-a) := ⟨neg_lt_neg ht_Ioo.2, neg_lt_neg ht_Ioo.1⟩
      obtain ⟨δ_l, hδ_l, _, hreg_l⟩ :=
        eventually_right_const_weights_of_isAgentTrajectory htraj.time_rev ht_rev
      refine ⟨min δ_r δ_l, lt_min hδ_r hδ_l, fun _ s hs hne ↦ ?_⟩
      rcases lt_or_gt_of_ne hne with hslt | hsgt
      · have h1 := (hreg_l (-s) ⟨neg_lt_neg hslt,
          by linarith [hs.1, min_le_right δ_r δ_l]⟩).1
        simpa [isRegularAgentState_iff] using h1
      · exact (hreg_r s ⟨hsgt, by linarith [hs.2, min_le_left δ_r δ_l]⟩).1
    · exact ⟨1, zero_lt_one, fun ht' ↦ absurd ht' ht⟩
  choose η hη_pos hη_reg using hopen_cover
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (b := Icc 0 τ) (c := fun t ↦ Ioo (t - η t) (t + η t))
    (fun t _ ↦ isOpen_Ioo)
    fun t ht ↦ mem_biUnion ht ⟨sub_lt_self t (hη_pos t), lt_add_of_pos_right t (hη_pos t)⟩
  refine hF_fin.subset fun s ⟨hs_Icc, hs_iso⟩ ↦ ?_
  obtain ⟨t, htF, hs_ball⟩ := mem_iUnion₂.mp (hF_cov hs_Icc)
  by_contra hne
  have hs_ne_t : s ≠ t := fun heq ↦ hne (heq ▸ htF)
  have hreg_s := hη_reg t (hF_sub htF) s hs_ball hs_ne_t
  exact (isRegularAgentState_iff_not_isIsoRankState (X s) (V s)).mp hreg_s hs_iso


end Papers.arxiv_2110_08099
end
