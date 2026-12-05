module
/- Source paper attribution (adapted work):
   Adapted from: Hsin-Lun Li, "Mixed Deffuant Dynamics", arXiv:2112.02956v1,
   https://arxiv.org/abs/2112.02956v1. Copyright (c) 2021 Hsin-Lun Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2112_02956.Geometry
public import Papers.arxiv_2112_02956.Settling
public import Papers.arxiv_2112_02956.Stability

/-!
# Mixed Deffuant Dynamics: Probability of Consensus and Concrete Examples

Almost-sure finiteness of the social-graph-connected settling time $T_\delta$, the anchor-based
consensus inclusion, the dimension- and graph-size-independent consensus probability lower bound,
the full-consensus diameter criterion, uniform open-ball and unit-interval corollaries, and a
concrete non-degenerate multi-agent witness in $\mathbb{R}^2$.

## Main declarations

- **Almost-sure finiteness of repaired settling time**:
  `Papers.arxiv_2112_02956.ae_socialProfileSettlingTime_lt_top`,
  `Papers.arxiv_2112_02956.ae_socialProfileSettlingTime_lt_top_euclidean`.
- **Consensus inclusion (Lemma 4)**:
  `Papers.arxiv_2112_02956.socialProfileSettlingTime_anchorEvent_ae_le_consensusEvent`,
  `Papers.arxiv_2112_02956.ae_consensusEvent_of_socialProfileSettlingTime`,
  `Papers.arxiv_2112_02956.lemma_consensus_euclidean`,
  `Papers.arxiv_2112_02956.literalProfileSettlingTime_anchorEvent_ae_le_consensusEvent`.
- **Consensus probability lower bound and full-consensus criterion**:
  `Papers.arxiv_2112_02956.one_sub_integral_div_le_measureReal_consensusEvent`,
  `Papers.arxiv_2112_02956.consensus_prob_ge_one_sub_div_euclidean`,
  `Papers.arxiv_2112_02956.measure_consensusEvent_eq_one_of_diam_le`,
  `Papers.arxiv_2112_02956.measureReal_consensusEvent_eq_one_of_diam_le`,
  `Papers.arxiv_2112_02956.consensus_prob_eq_one_of_diam_le_euclidean`.
- **Open-ball and unit-interval examples**:
  `Papers.arxiv_2112_02956.consensus_prob_ball_euclidean_ge`,
  `Papers.arxiv_2112_02956.consensus_prob_ball_fin_one_ge`,
  `Papers.arxiv_2112_02956.consensus_prob_unitInterval_fin_one_ge`.
- **Concrete non-degenerate two-dimensional witness**:
  `Papers.arxiv_2112_02956.witnessSocialGraph`, `Papers.arxiv_2112_02956.witnessRate`,
  `Papers.arxiv_2112_02956.witnessLaw2D`, `Papers.arxiv_2112_02956.witnessSampleMeasure`,
  `Papers.arxiv_2112_02956.witness_joint_nonvacuity`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02956v1`), lines 171–224.

- Almost-sure finiteness of $T_\delta$ (`main.tex`, line 178):
  `Papers.arxiv_2112_02956.ae_socialProfileSettlingTime_lt_top`,
  `Papers.arxiv_2112_02956.ae_socialProfileSettlingTime_lt_top_euclidean`.
- Lemma 4 (`main.tex`, lines 180–196):
  `Papers.arxiv_2112_02956.socialProfileSettlingTime_anchorEvent_ae_le_consensusEvent`,
  `Papers.arxiv_2112_02956.ae_consensusEvent_of_socialProfileSettlingTime`,
  `Papers.arxiv_2112_02956.lemma_consensus_euclidean`,
  `Papers.arxiv_2112_02956.literalProfileSettlingTime_anchorEvent_ae_le_consensusEvent`.
  Notice that `x₀ ω j ∈ Δ` already implies `‖x₀ ω j - c‖ ≤ r` via
  `Metric.dist_le_circumradius` without requiring convexity of `Δ` because closed metric balls are
  convex, and `η ∈ Set.Ioo 0 (ε - r)` already subsumes `r < ε`.
- Consensus probability lower bound and full-consensus diameter bound (`main.tex`, lines 200–215):
  `Papers.arxiv_2112_02956.one_sub_integral_div_le_measureReal_consensusEvent`,
  `Papers.arxiv_2112_02956.consensus_prob_ge_one_sub_div_euclidean`,
  `Papers.arxiv_2112_02956.measure_consensusEvent_eq_one_of_diam_le`,
  `Papers.arxiv_2112_02956.measureReal_consensusEvent_eq_one_of_diam_le`,
  `Papers.arxiv_2112_02956.consensus_prob_eq_one_of_diam_le_euclidean`.
- Uniform open-ball and `[0, 1]` examples (`main.tex`, lines 219–222):
  `Papers.arxiv_2112_02956.consensus_prob_ball_fin_one_ge`,
  `Papers.arxiv_2112_02956.consensus_prob_unitInterval_fin_one_ge`,
  `Papers.arxiv_2112_02956.consensus_prob_ball_euclidean_ge`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Sym2 Topology

namespace Papers.arxiv_2112_02956

universe u v

/-! ### 1. Almost-sure finiteness of `socialProfileSettlingTime` -/

section FiniteSocialSettlingTime

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [Finite V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `∀ t, μ t ∈ [0, 1 / 2]`, `0 < ⨅ t, μ t`, and `(G t).Connected` infinitely often, for every
`δ > 0` the social-graph-connected settling time `socialProfileSettlingTime G ε μ x₀ sel δ` is
almost surely finite. -/
theorem ae_socialProfileSettlingTime_lt_top {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    (hconn : ∃ᶠ t in atTop, (G t).Connected) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, socialProfileSettlingTime G ε μ x₀ sel δ ω < ⊤ := by
  filter_upwards [ae_eventually_profileGraph_norm_sub_le hproc ε hμ hinf hδ] with ω ⟨t₀, ht₀⟩
  obtain ⟨n, htn, hGn⟩ := frequently_atTop.mp hconn t₀
  exact socialProfileSettlingTime_lt_top_iff.mpr ⟨n, hGn, fun s hs ↦ ht₀ s (htn.trans hs)⟩

end FiniteSocialSettlingTime

section FiniteSocialSettlingTimeEuclidean

/-- Specialization of `ae_socialProfileSettlingTime_lt_top` to Euclidean space
`EuclideanSpace ℝ (Fin d)`. -/
theorem ae_socialProfileSettlingTime_lt_top_euclidean {Ω : Type*} {V : Type} {d : ℕ}
    [MeasurableSpace Ω] [Finite V] {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    (hconn : ∃ᶠ t in atTop, (G t).Connected) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, socialProfileSettlingTime G ε μ x₀ sel δ ω < ⊤ :=
  ae_socialProfileSettlingTime_lt_top hproc ε hμ hinf hconn hδ

end FiniteSocialSettlingTimeEuclidean

/-! ### 2. Anchor consensus inclusion and literal settling inclusion -/

section ConsensusInclusion

private lemma ae_forall_eventually_profileGraph_norm_sub_le
    {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ t_m : ℕ, ∀ s ≥ t_m, ∀ u v : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj u v →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω u -
          mixedDeffuantTrajectory ε μ x₀ sel s ω v‖ ≤
          ((m : ℝ) + 1)⁻¹ / (max 1 (Fintype.card V) : ℕ) :=
  ae_all_iff.mpr fun m ↦
    ae_eventually_profileGraph_norm_sub_le hproc ε hμ hinf (by positivity)

private lemma mem_consensusEvent_of_isDeltaTrivial_at
    {Ω : Type v} {V E : Type u} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2))
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {ω : Ω}
    (hprof : ∀ m : ℕ, ∃ t_m : ℕ, ∀ s ≥ t_m, ∀ u v : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj u v →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω u -
          mixedDeffuantTrajectory ε μ x₀ sel s ω v‖ ≤
          ((m : ℝ) + 1)⁻¹ / (max 1 (Fintype.card V) : ℕ))
    {n : ℕ} (htriv : IsDeltaTrivial ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)) :
    ω ∈ consensusEvent ε μ x₀ sel := by
  rw [mem_consensusEvent_iff_forall_pos_exists hμ]
  intro γ hγ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hγ
  rw [one_div] at hm
  obtain ⟨t_m, ht_m⟩ := hprof m
  obtain ⟨s, hs, hGs_conn⟩ := frequently_atTop.mp hconn (max n t_m)
  have hns : n ≤ s := (le_max_left n t_m).trans hs
  have hts : t_m ≤ s := (le_max_right n t_m).trans hs
  have htriv_s : IsDeltaTrivial ε (mixedDeffuantTrajectory ε μ x₀ sel s ω) :=
    isDeltaTrivial_mixedDeffuantTrajectory_of_le ε
      (fun k ↦ ⟨(hμ k).1, (hμ k).2.trans (by norm_num)⟩) hns htriv
  have hprof_eq :
      profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω) = G s :=
    profileGraph_eq_of_isDeltaTrivial (G s) htriv_s
  refine ⟨s, ?_⟩
  rw [isDeltaTrivial_iff]
  intro j k
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨j⟩
  have hcard_real : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hcard_pos
  have hmax : max 1 (Fintype.card V) = Fintype.card V := max_eq_right hcard_pos
  have hadj_le : ∀ u v : V, (G s).Adj u v →
      ‖mixedDeffuantTrajectory ε μ x₀ sel s ω u -
        mixedDeffuantTrajectory ε μ x₀ sel s ω v‖ ≤
        ((m : ℝ) + 1)⁻¹ / Fintype.card V := by
    intro u v huv
    rw [← hprof_eq] at huv
    simpa [hmax] using ht_m s hts u v huv
  have hbound := norm_sub_le_of_connected_of_adj_le (G s) hGs_conn
    (mixedDeffuantTrajectory ε μ x₀ sel s ω) (by positivity) hadj_le j k
  have hsub_le : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Nat.sub_le (Fintype.card V) 1
  calc
    ‖mixedDeffuantTrajectory ε μ x₀ sel s ω j -
        mixedDeffuantTrajectory ε μ x₀ sel s ω k‖
      ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (((m : ℝ) + 1)⁻¹ / Fintype.card V) := hbound
    _ ≤ (Fintype.card V : ℝ) * (((m : ℝ) + 1)⁻¹ / Fintype.card V) :=
        mul_le_mul_of_nonneg_right hsub_le (by positivity)
    _ = ((m : ℝ) + 1)⁻¹ := mul_div_cancel₀ _ hcard_real.ne'
    _ ≤ γ := hm.le

private lemma literalProfileSettlingTime_spec {Ω : Type v} {V E : Type u}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} {n : ℕ}
    (hT : literalProfileSettlingTime G ε μ x₀ sel δ ω = n) :
    (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Connected ∧
      ∀ s ≥ n, ∀ i j : V,
        (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
            mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ := by
  let S : Set ℕ := {k : ℕ |
    (profileGraph (G k) ε (mixedDeffuantTrajectory ε μ x₀ sel k ω)).Connected ∧
    ∀ s ≥ k, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ}
  have hlt : literalProfileSettlingTime G ε μ x₀ sel δ ω < ⊤ :=
    hT ▸ WithTop.coe_lt_top n
  have hne : S.Nonempty := literalProfileSettlingTime_lt_top_iff.mp hlt
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hInf_eq :
      literalProfileSettlingTime G ε μ x₀ sel δ ω = ((sInf S : ℕ) : WithTop ℕ) := by
    apply le_antisymm
    · rw [literalProfileSettlingTime_def]
      exact sInf_le ⟨sInf S, rfl, hmem.1, hmem.2⟩
    · rw [literalProfileSettlingTime_def]
      refine le_sInf ?_
      rintro _ ⟨k, rfl, hk⟩
      have hkS : k ∈ S := hk
      exact Nat.cast_le.mpr (Nat.sInf_le hkS)
  have hn_eq : sInf S = n := Nat.cast_inj.mp (hInf_eq.symm.trans hT)
  exact hn_eq ▸ hmem

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [Fintype V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Explicit `δ = η / Fintype.card V` anchor inclusion: when all initial opinions almost surely lie
within radius `r` of `c`, `∀ t, μ t ∈ [0, 1 / 2]`, `0 < ⨅ t, μ t`, `(G t).Connected` infinitely
often, and `0 < η`, almost surely every outcome reaching finite `socialProfileSettlingTime` at
scale `η / Fintype.card V` with some agent within `ε - r - η` of `c` belongs to `consensusEvent`.
-/
theorem socialProfileSettlingTime_anchorEvent_ae_le_consensusEvent
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {c : E} {ε r η : ℝ} (hη_pos : 0 < η)
    (hx₀_ball : ∀ j : V, ∀ᵐ ω ∂P, ‖x₀ ω j - c‖ ≤ r) :
    {ω | ∃ n : ℕ,
      socialProfileSettlingTime G ε μ x₀ sel (η / Fintype.card V) ω = n ∧
      ∃ i : V, ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i - c‖ ≤ ε - r - η} ≤ᵐ[P]
      consensusEvent ε μ x₀ sel := by
  have hae_ball : ∀ᵐ ω ∂P, ∀ j : V, ‖x₀ ω j - c‖ ≤ r := ae_all_iff.mpr hx₀_ball
  have hae_prof := ae_forall_eventually_profileGraph_norm_sub_le hproc ε hμ hinf
  filter_upwards [hae_ball, hae_prof] with ω hball hprof
  rintro ⟨n, hTn, i, hi⟩
  obtain ⟨hGn_conn, hGn_prof⟩ := socialProfileSettlingTime_spec hTn
  have hrad_n : ∀ j : V, ‖mixedDeffuantTrajectory ε μ x₀ sel n ω j - c‖ ≤ r :=
    norm_mixedDeffuantTrajectory_sub_le_of_init ε hμ sel hball n
  have htriv_n : IsDeltaTrivial ε (mixedDeffuantTrajectory ε μ x₀ sel n ω) :=
    isDeltaTrivial_eps_of_connected_of_profile_le (G n) hGn_conn
      (mixedDeffuantTrajectory ε μ x₀ sel n ω) hη_pos hrad_n (hGn_prof n le_rfl) hi
  exact mem_consensusEvent_of_isDeltaTrivial_at hconn hμ hprof htriv_n

/-- Existential anchor consensus inclusion: for every `η ∈ Set.Ioo (0 : ℝ) (ε - r)`, there exists
`δ > 0` such that the finite-`socialProfileSettlingTime` anchor event is almost surely contained in
`consensusEvent ε μ x₀ sel`. -/
theorem ae_consensusEvent_of_socialProfileSettlingTime [Nonempty V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {c : E} {ε r : ℝ} (hx₀_ball : ∀ j : V, ∀ᵐ ω ∂P, ‖x₀ ω j - c‖ ≤ r) :
    ∀ η ∈ Set.Ioo (0 : ℝ) (ε - r), ∃ δ > 0,
      {ω | ∃ n : ℕ, socialProfileSettlingTime G ε μ x₀ sel δ ω = n ∧
        ∃ i : V, ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i - c‖ ≤ ε - r - η} ≤ᵐ[P]
        consensusEvent ε μ x₀ sel := by
  intro η hη
  have hδ_pos : 0 < η / Fintype.card V :=
    div_pos hη.1 (Nat.cast_pos.mpr Fintype.card_pos)
  exact ⟨η / Fintype.card V, hδ_pos,
    socialProfileSettlingTime_anchorEvent_ae_le_consensusEvent hproc hconn hμ hinf hη.1 hx₀_ball⟩

/-- When `0 < η ≤ ε`, almost surely every sample point where `literalProfileSettlingTime` at scale
`η / Fintype.card V` is finite belongs to `consensusEvent ε μ x₀ sel`. -/
theorem literalProfileSettlingTime_anchorEvent_ae_le_consensusEvent
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {ε η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ ε) :
    {ω | ∃ n : ℕ,
      literalProfileSettlingTime G ε μ x₀ sel (η / Fintype.card V) ω = n} ≤ᵐ[P]
      consensusEvent ε μ x₀ sel := by
  filter_upwards [ae_forall_eventually_profileGraph_norm_sub_le hproc ε hμ hinf] with ω hprof
  rintro ⟨n, hTn⟩
  obtain ⟨hprof_conn, hprof_le⟩ := literalProfileSettlingTime_spec hTn
  have hneV : Nonempty V := hprof_conn.nonempty
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  have hcard_real : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hcard_pos
  have htriv_n : IsDeltaTrivial ε (mixedDeffuantTrajectory ε μ x₀ sel n ω) := by
    rw [isDeltaTrivial_iff]
    intro j k
    have hbound := norm_sub_le_of_connected_of_adj_le
      (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)) hprof_conn
      (mixedDeffuantTrajectory ε μ x₀ sel n ω)
      (div_nonneg hη_pos.le hcard_real.le) (hprof_le n le_rfl) j k
    have hsub_le : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Nat.sub_le (Fintype.card V) 1
    calc
      ‖mixedDeffuantTrajectory ε μ x₀ sel n ω j -
          mixedDeffuantTrajectory ε μ x₀ sel n ω k‖
        ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (η / Fintype.card V) := hbound
      _ ≤ (Fintype.card V : ℝ) * (η / Fintype.card V) :=
          mul_le_mul_of_nonneg_right hsub_le (div_nonneg hη_pos.le hcard_real.le)
      _ = η := mul_div_cancel₀ η hcard_real.ne'
      _ ≤ ε := hη_le
  exact mem_consensusEvent_of_isDeltaTrivial_at hconn hμ hprof htriv_n

end ConsensusInclusion

section ConsensusInclusionEuclidean

/-- Specialization of `ae_consensusEvent_of_socialProfileSettlingTime` to a nonempty bounded
subset `Δ ⊆ EuclideanSpace ℝ (Fin d)` around its Chebyshev circumcenter without requiring
convexity of `Δ`. -/
theorem lemma_consensus_euclidean {Ω : Type*} {V : Type} {d : ℕ}
    [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (hΔ_ne : Δ.Nonempty)
    (hΔ_bdd : Bornology.IsBounded Δ)
    (hx₀_mem : ∀ j : V, ∀ᵐ ω ∂P, x₀ ω j ∈ Δ) (ε : ℝ) :
    ∀ η ∈ Set.Ioo (0 : ℝ) (ε - Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd)),
      ∃ δ > 0,
        {ω | ∃ n : ℕ, socialProfileSettlingTime G ε μ x₀ sel δ ω = n ∧
          ∃ i : V, ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
            Metric.circumcenter hΔ_ne hΔ_bdd‖ ≤
            ε - Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd) - η} ≤ᵐ[P]
          consensusEvent ε μ x₀ sel := by
  have hx₀_ball : ∀ j : V, ∀ᵐ ω ∂P,
      ‖x₀ ω j - Metric.circumcenter hΔ_ne hΔ_bdd‖ ≤
        Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd) := fun j ↦ by
    filter_upwards [hx₀_mem j] with ω hω
    rw [← dist_eq_norm, dist_comm]
    exact Metric.dist_le_circumradius hΔ_bdd hω (Metric.circumcenter hΔ_ne hΔ_bdd)
  exact ae_consensusEvent_of_socialProfileSettlingTime hproc hconn hμ hinf hx₀_ball

end ConsensusInclusionEuclidean

/-! ### 3. Consensus probability lower bound and full-consensus diameter criterion -/

section ConsensusProbability

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [Fintype V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Dimension- and graph-size-independent consensus probability lower bound in finite-dimensional
real normed spaces `E`: if initial opinions are identically distributed with law `lawX` supported in
the closed ball `Metric.closedBall c r` (`r < ε`), `∀ t, μ t ∈ [0, 1 / 2]`, `0 < ⨅ t, μ t`, and
`(G t).Connected` infinitely often, then
`1 - (∫ z, ‖z - c‖ ∂lawX) / (ε - r) ≤ P.real (consensusEvent ε μ x₀ sel)`. -/
theorem one_sub_integral_div_le_measureReal_consensusEvent [Nonempty V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {c : E} {ε r : ℝ} (hr_lt : r < ε) {lawX : Measure E}
    (hlaw_supp : ∀ᵐ z ∂lawX, ‖z - c‖ ≤ r)
    (hlaw_x₀ : ∀ i : V, HasLaw (fun ω ↦ x₀ ω i) lawX P) :
    1 - (∫ z, ‖z - c‖ ∂lawX) / (ε - r) ≤ P.real (consensusEvent ε μ x₀ sel) := by
  let hP : IsProbabilityMeasure P := hproc.isProbabilityMeasure
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hlaw_prob : IsProbabilityMeasure lawX := by
    rw [← (hlaw_x₀ i₀).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hlaw_x₀ i₀).aemeasurable).mpr hP
  have hf_meas : AEStronglyMeasurable (fun z : E ↦ ‖z - c‖) lawX :=
    (continuous_sub_right c).norm.aestronglyMeasurable
  have hint_law : Integrable (fun z : E ↦ ‖z - c‖) lawX := by
    refine (integrable_const r).mono' hf_meas ?_
    filter_upwards [hlaw_supp] with z hz
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hint_coord : ∀ i : V, Integrable (fun ω ↦ ‖x₀ ω i - c‖) P := fun i ↦ by
    have hae : AEMeasurable (fun ω ↦ x₀ ω i) P := (hlaw_x₀ i).aemeasurable
    have hf_map : AEStronglyMeasurable (fun z : E ↦ ‖z - c‖) (P.map fun ω ↦ x₀ ω i) := by
      rwa [(hlaw_x₀ i).map_eq]
    exact (integrable_map_measure hf_map hae).mp (by rwa [(hlaw_x₀ i).map_eq])
  have hint_coord_eq : ∀ i : V, ∫ ω, ‖x₀ ω i - c‖ ∂P = ∫ z, ‖z - c‖ ∂lawX := fun i ↦ by
    have hae : AEMeasurable (fun ω ↦ x₀ ω i) P := (hlaw_x₀ i).aemeasurable
    have hf_map : AEStronglyMeasurable (fun z : E ↦ ‖z - c‖) (P.map fun ω ↦ x₀ ω i) := by
      rwa [(hlaw_x₀ i).map_eq]
    rw [← (hlaw_x₀ i).map_eq, integral_map hae hf_map]
  have hint_Z0 : Integrable (fun ω ↦ lyapunovZ c (x₀ ω)) P := by
    simp_rw [lyapunovZ_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i
  have hint_Z0_eq : ∫ ω, lyapunovZ c (x₀ ω) ∂P =
      (Fintype.card V : ℝ) * ∫ z, ‖z - c‖ ∂lawX := by
    simp_rw [lyapunovZ_def]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    simp_rw [hint_coord_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hx₀_ball : ∀ j : V, ∀ᵐ ω ∂P, ‖x₀ ω j - c‖ ≤ r := fun j ↦ by
    have hae := hlaw_supp
    rw [← (hlaw_x₀ j).map_eq] at hae
    exact ae_of_ae_map (hlaw_x₀ j).aemeasurable hae
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hη_bound : ∀ η ∈ Set.Ioo (0 : ℝ) (ε - r),
      1 - (∫ z, ‖z - c‖ ∂lawX) / (ε - r - η) ≤ P.real (consensusEvent ε μ x₀ sel) := by
    intro η hη
    have hη_pos : 0 < η := hη.1
    have hεrη_pos : 0 < ε - r - η := sub_pos.mpr hη.2
    let δ : ℝ := η / Fintype.card V
    have hδ_pos : 0 < δ := div_pos hη_pos hcard_pos
    let T := socialProfileSettlingTime G ε μ x₀ sel δ
    let A : Set Ω := {ω | ∃ n : ℕ, T ω = n ∧
      ∃ i : V, ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i - c‖ ≤ ε - r - η}
    have hA_eq : A = ⋃ n : ℕ, {ω | T ω = n} ∩
        ⋃ i : V, {ω | ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i - c‖ ≤ ε - r - η} := by
      ext ω
      simp [A]
    have hA_meas : MeasurableSet A := by
      rw [hA_eq]
      refine MeasurableSet.iUnion fun n ↦ ?_
      refine (measurableSet_socialProfileSettlingTime_eq_coe G ε μ
        hproc.measurable_x₀ hproc.measurable_sel δ n).inter ?_
      refine MeasurableSet.iUnion fun i ↦ ?_
      have hXn : Measurable (mixedDeffuantTrajectory ε μ x₀ sel n) :=
        (measurable_mixedDeffuantTrajectory ε μ hproc.measurable_x₀ hproc.measurable_sel n).mono
          ((mixedDeffuantFiltration hproc.measurable_x₀ hproc.measurable_sel).le n) le_rfl
      have hnorm : Measurable (fun ω ↦
          ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i - c‖) :=
        (continuous_sub_right c).norm.measurable.comp ((measurable_pi_apply i).comp hXn)
      exact hnorm measurableSet_Iic
    let F : Set Ω := {ω | T ω < ⊤}
    have hF_meas : MeasurableSet F :=
      measurableSet_socialProfileSettlingTime_lt_top G ε μ
        hproc.measurable_x₀ hproc.measurable_sel δ
    have hF_ae : ∀ᵐ ω ∂P, ω ∈ F :=
      ae_socialProfileSettlingTime_lt_top hproc ε hμ hinf hconn hδ_pos
    have hFc_null : P Fᶜ = 0 := ae_iff.mp hF_ae
    let B : Set Ω := Aᶜ ∩ F
    have hB_meas : MeasurableSet B := hA_meas.compl.inter hF_meas
    have hB_real : P.real B = 1 - P.real A := by
      have hdiff_null : P (Aᶜ \ B) = 0 :=
        measure_mono_null (fun ω ⟨hAc, hnotB⟩ ↦ fun hF ↦ hnotB ⟨hAc, hF⟩) hFc_null
      have hPB_eq : P B = P Aᶜ := by
        refine le_antisymm (measure_mono Set.inter_subset_left) ?_
        calc
          P Aᶜ ≤ P (B ∪ (Aᶜ \ B)) := measure_mono (fun ω hω ↦ by
            by_cases hB : ω ∈ B
            · exact Or.inl hB
            · exact Or.inr ⟨hω, hB⟩)
          _ ≤ P B + P (Aᶜ \ B) := measure_union_le B (Aᶜ \ B)
          _ = P B := by rw [hdiff_null, add_zero]
      rw [measureReal_def, hPB_eq, prob_compl_eq_one_sub hA_meas,
        ENNReal.toReal_sub_of_le (prob_le_one) (by simp), ENNReal.toReal_one, measureReal_def]
    have hpt : B.indicator (fun _ ↦ (Fintype.card V : ℝ) * (ε - r - η)) ≤
        fun ω ↦ lyapunovZ c (x₀ ω) := by
      intro ω
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB]
        obtain ⟨hnotA, hlt⟩ := hωB
        have hlt' : T ω < ⊤ := hlt
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt'.ne
        have hTn : T ω = n := hn.symm
        have hall_gt : ∀ i : V,
            ε - r - η < ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i - c‖ := by
          intro i
          by_contra hle
          exact hnotA ⟨n, hTn, i, not_lt.mp hle⟩
        have hsum_le : (Fintype.card V : ℝ) * (ε - r - η) ≤
            lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel n ω) := by
          rw [lyapunovZ_def, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
          exact Finset.sum_le_sum fun i _ ↦ (hall_gt i).le
        have hanti := antitone_lyapunovZ_mixedDeffuantTrajectory ε hμ c x₀ sel ω (Nat.zero_le n)
        dsimp only at hanti
        rw [mixedDeffuantTrajectory_zero] at hanti
        exact hsum_le.trans hanti
      · rw [Set.indicator_of_notMem hωB]
        exact lyapunovZ_nonneg c (x₀ ω)
    have hint_B : Integrable (B.indicator (fun _ ↦ (Fintype.card V : ℝ) * (ε - r - η))) P :=
      (integrable_const _).indicator hB_meas
    have hint_le := integral_mono hint_B hint_Z0 hpt
    rw [integral_indicator_const _ hB_meas, smul_eq_mul, hB_real, hint_Z0_eq] at hint_le
    have hdiv_card : (1 - P.real A) * (ε - r - η) ≤ ∫ z, ‖z - c‖ ∂lawX := by
      have hmul : (Fintype.card V : ℝ) * ((1 - P.real A) * (ε - r - η)) ≤
          (Fintype.card V : ℝ) * ∫ z, ‖z - c‖ ∂lawX := by
        linarith
      exact le_of_mul_le_mul_left hmul hcard_pos
    have hone_sub_le : 1 - (∫ z, ‖z - c‖ ∂lawX) / (ε - r - η) ≤ P.real A := by
      have hdiv_le : (1 - P.real A) ≤ (∫ z, ‖z - c‖ ∂lawX) / (ε - r - η) :=
        (le_div_iff₀ hεrη_pos).mpr hdiv_card
      linarith
    have hA_ae_le : A ≤ᵐ[P] consensusEvent ε μ x₀ sel :=
      socialProfileSettlingTime_anchorEvent_ae_le_consensusEvent
        hproc hconn hμ hinf hη_pos hx₀_ball
    have hPA_le : P.real A ≤ P.real (consensusEvent ε μ x₀ sel) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hA_ae_le)
    exact hone_sub_le.trans hPA_le
  have hεr_pos : 0 < ε - r := sub_pos.mpr hr_lt
  let η : ℕ → ℝ := fun k ↦ (ε - r) / ((k : ℝ) + 2)
  have hη_mem : ∀ k : ℕ, η k ∈ Set.Ioo (0 : ℝ) (ε - r) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_gt : (1 : ℝ) < (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    exact ⟨div_pos hεr_pos hk_pos, div_lt_self hεr_pos hk_gt⟩
  have hη_tendsto : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hden_tendsto : Tendsto (fun k ↦ ε - r - η k) atTop (𝓝 (ε - r)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hη_tendsto
  have hlim : Tendsto (fun k ↦ 1 - (∫ z, ‖z - c‖ ∂lawX) / (ε - r - η k)) atTop
      (𝓝 (1 - (∫ z, ‖z - c‖ ∂lawX) / (ε - r))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div hden_tendsto hεr_pos.ne')
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ hη_bound (η k) (hη_mem k))

/-- Full-consensus diameter theorem: when `∀ t, μ t ∈ [0, 1 / 2]`, `0 < ⨅ t, μ t`,
`(G t).Connected` infinitely often, and all initial opinions almost surely lie in a bounded set `Δ`
with `Metric.diam Δ ≤ ε`, consensus occurs with measure `1`. -/
theorem measure_consensusEvent_eq_one_of_diam_le
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    (Δ : Set E) (hΔ_bdd : Bornology.IsBounded Δ)
    (hx₀_mem : ∀ i : V, ∀ᵐ ω ∂P, x₀ ω i ∈ Δ) {ε : ℝ} (hdiam : Metric.diam Δ ≤ ε) :
    P (consensusEvent ε μ x₀ sel) = 1 := by
  let hP : IsProbabilityMeasure P := hproc.isProbabilityMeasure
  have hae_mem : ∀ᵐ ω ∂P, ∀ i : V, x₀ ω i ∈ Δ := ae_all_iff.mpr hx₀_mem
  have hae_prof := ae_forall_eventually_profileGraph_norm_sub_le hproc ε hμ hinf
  have hae_cons : ∀ᵐ ω ∂P, ω ∈ consensusEvent ε μ x₀ sel := by
    filter_upwards [hae_mem, hae_prof] with ω hωΔ hprof
    have htriv0 : IsDeltaTrivial ε (mixedDeffuantTrajectory ε μ x₀ sel 0 ω) := by
      rw [mixedDeffuantTrajectory_zero, isDeltaTrivial_iff]
      intro i j
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hΔ_bdd (hωΔ i) (hωΔ j)).trans hdiam
    exact mem_consensusEvent_of_isDeltaTrivial_at hconn hμ hprof htriv0
  have hcompl_zero : P (consensusEvent ε μ x₀ sel)ᶜ = 0 := ae_iff.mp hae_cons
  have hsum : P (consensusEvent ε μ x₀ sel) + P (consensusEvent ε μ x₀ sel)ᶜ = 1 := by
    rw [measure_add_measure_compl
      (measurableSet_consensusEvent ε hμ hproc.measurable_x₀ hproc.measurable_sel),
      measure_univ]
  rwa [hcompl_zero, add_zero] at hsum

/-- Real-valued probability version of `measure_consensusEvent_eq_one_of_diam_le`. -/
theorem measureReal_consensusEvent_eq_one_of_diam_le
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    (Δ : Set E) (hΔ_bdd : Bornology.IsBounded Δ)
    (hx₀_mem : ∀ i : V, ∀ᵐ ω ∂P, x₀ ω i ∈ Δ) {ε : ℝ} (hdiam : Metric.diam Δ ≤ ε) :
    P.real (consensusEvent ε μ x₀ sel) = 1 := by
  rw [measureReal_def,
    measure_consensusEvent_eq_one_of_diam_le hproc hconn hμ hinf Δ hΔ_bdd hx₀_mem hdiam,
    ENNReal.toReal_one]

end ConsensusProbability

section ConsensusProbabilityEuclidean

/-- Euclidean specialization of `one_sub_integral_div_le_measureReal_consensusEvent`: for a nonempty
bounded subset `Δ ⊆ EuclideanSpace ℝ (Fin d)` with Chebyshev circumcenter `c` and circumradius
`r < ε`,
`1 - (∫ z, ‖z - c‖ ∂lawX) / (ε - r) ≤ P.real (consensusEvent ε μ x₀ sel)`. -/
theorem consensus_prob_ge_one_sub_div_euclidean {Ω : Type*} {V : Type} {d : ℕ}
    [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (hΔ_ne : Δ.Nonempty)
    (hΔ_bdd : Bornology.IsBounded Δ)
    (lawX : Measure (EuclideanSpace ℝ (Fin d)))
    (hlaw_supp : ∀ᵐ z ∂lawX, z ∈ Δ)
    (hlaw_x₀ : ∀ i : V, HasLaw (fun ω ↦ x₀ ω i) lawX P)
    {ε : ℝ} (hr_lt : Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd) < ε) :
    1 - (∫ z, ‖z - Metric.circumcenter hΔ_ne hΔ_bdd‖ ∂lawX) /
        (ε - Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd)) ≤
      P.real (consensusEvent ε μ x₀ sel) := by
  have hlaw_ball : ∀ᵐ z ∂lawX,
      ‖z - Metric.circumcenter hΔ_ne hΔ_bdd‖ ≤
        Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd) := by
    filter_upwards [hlaw_supp] with z hz
    rw [← dist_eq_norm, dist_comm]
    exact Metric.dist_le_circumradius hΔ_bdd hz (Metric.circumcenter hΔ_ne hΔ_bdd)
  exact one_sub_integral_div_le_measureReal_consensusEvent hproc hconn hμ hinf hr_lt
    hlaw_ball hlaw_x₀

/-- Euclidean specialization of the full-consensus diameter criterion. -/
theorem consensus_prob_eq_one_of_diam_le_euclidean {Ω : Type*} {V : Type} {d : ℕ}
    [MeasurableSpace Ω] [Fintype V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (hΔ_bdd : Bornology.IsBounded Δ)
    (hx₀_mem : ∀ i : V, ∀ᵐ ω ∂P, x₀ ω i ∈ Δ) {ε : ℝ} (hdiam : Metric.diam Δ ≤ ε) :
    P (consensusEvent ε μ x₀ sel) = 1 ∧ P.real (consensusEvent ε μ x₀ sel) = 1 :=
  ⟨measure_consensusEvent_eq_one_of_diam_le hproc hconn hμ hinf Δ hΔ_bdd hx₀_mem hdiam,
    measureReal_consensusEvent_eq_one_of_diam_le hproc hconn hμ hinf Δ hΔ_bdd hx₀_mem hdiam⟩

end ConsensusProbabilityEuclidean

/-! ### 4. Uniform open-ball and `[0, 1]` consensus probability bounds -/

section BallAndIntervalExamples

/-- Sharp general-dimension uniform open-ball consensus lower bound in `EuclideanSpace ℝ (Fin d)`
(`1 ≤ d`, `0 < r < ε`):
`(((d : ℝ) + 1) * ε - (2 * (d : ℝ) + 1) * r) / (((d : ℝ) + 1) * (ε - r))` is a lower bound on
`P.real (consensusEvent ε μ x₀ sel)`. -/
theorem consensus_prob_ball_euclidean_ge {Ω : Type*} {V : Type} {d : ℕ}
    [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    (hd : 1 ≤ d) {ε r : ℝ} (hr_pos : 0 < r) (hr_lt : r < ε)
    (hlaw_x₀ : ∀ i : V, HasLaw (fun ω ↦ x₀ ω i)
      (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]) P) :
    (((d : ℝ) + 1) * ε - (2 * (d : ℝ) + 1) * r) /
        (((d : ℝ) + 1) * (ε - r)) ≤
      P.real (consensusEvent ε μ x₀ sel) := by
  let Δ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r
  have hΔ_ne : Δ.Nonempty := ⟨0, Metric.mem_ball_self hr_pos⟩
  have hΔ_bdd : Bornology.IsBounded Δ := Metric.isBounded_ball
  have hcc : Metric.circumcenter hΔ_ne hΔ_bdd = 0 := circumcenter_ball_zero hΔ_ne hΔ_bdd
  have hcr0 : Metric.circumradius Δ 0 = r := circumradius_ball_zero hd hr_pos
  have hcr : Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd) = r := by
    rw [hcc]; exact hcr0
  have hbound := consensus_prob_ge_one_sub_div_euclidean hproc hconn hμ hinf Δ hΔ_ne hΔ_bdd
    (MeasureTheory.volume[|Δ]) (ae_mem_ball_cond_volume_ball r) hlaw_x₀ (hcr ▸ hr_lt)
  rw [hcc, hcr0, integral_norm_sub_zero_cond_volume_ball hr_pos] at hbound
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hεr_ne : ε - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have heq :
      1 - ((d : ℝ) / ((d : ℝ) + 1) * r) / (ε - r) =
        (((d : ℝ) + 1) * ε - (2 * (d : ℝ) + 1) * r) / (((d : ℝ) + 1) * (ε - r)) := by
    field_simp
    ring
  rwa [heq] at hbound

/-- One-dimensional uniform open-ball consensus lower bound (`0 < r < ε`):
`(2 * ε - 3 * r) / (2 * ε - 2 * r) ≤ P.real (consensusEvent ε μ x₀ sel)`. -/
theorem consensus_prob_ball_fin_one_ge {Ω : Type*} {V : Type}
    [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin 1)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {ε r : ℝ} (hr_pos : 0 < r) (hr_lt : r < ε)
    (hlaw_x₀ : ∀ i : V, HasLaw (fun ω ↦ x₀ ω i)
      (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r]) P) :
    (2 * ε - 3 * r) / (2 * ε - 2 * r) ≤ P.real (consensusEvent ε μ x₀ sel) := by
  have h := consensus_prob_ball_euclidean_ge hproc hconn hμ hinf le_rfl hr_pos hr_lt hlaw_x₀
  have heq :
      ((((1 : ℕ) : ℝ) + 1) * ε - (2 * ((1 : ℕ) : ℝ) + 1) * r) /
          ((((1 : ℕ) : ℝ) + 1) * (ε - r)) =
        (2 * ε - 3 * r) / (2 * ε - 2 * r) := by
    norm_num; ring
  rwa [heq] at h

/-- One-dimensional unit-interval consensus lower bound (`1 / 2 < ε`):
`(4 * ε - 3) / (4 * ε - 2) ≤ P.real (consensusEvent ε μ x₀ sel)`. -/
theorem consensus_prob_unitInterval_fin_one_ge {Ω : Type*} {V : Type}
    [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin 1)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (hconn : ∃ᶠ t in atTop, (G t).Connected)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {ε : ℝ} (hε : 1 / 2 < ε)
    (hlaw_x₀ : ∀ i : V, HasLaw (fun ω ↦ x₀ ω i)
      (MeasureTheory.volume[|unitIntervalEuclidean1D]) P) :
    (4 * ε - 3) / (4 * ε - 2) ≤ P.real (consensusEvent ε μ x₀ sel) := by
  have hcr : Metric.circumradius unitIntervalEuclidean1D
      (Metric.circumcenter nonempty_unitIntervalEuclidean1D isBounded_unitIntervalEuclidean1D) =
      1 / 2 :=
    circumradius_unitIntervalEuclidean1D
  have hbound := consensus_prob_ge_one_sub_div_euclidean hproc hconn hμ hinf
    unitIntervalEuclidean1D nonempty_unitIntervalEuclidean1D isBounded_unitIntervalEuclidean1D
    (MeasureTheory.volume[|unitIntervalEuclidean1D])
    ae_mem_unitIntervalEuclidean1D_cond_volume hlaw_x₀ (hcr ▸ hε)
  rw [hcr, integral_norm_sub_circumcenter_cond_volume_unitIntervalEuclidean1D] at hbound
  have heq : 1 - (1 / 4 : ℝ) / (ε - 1 / 2) = (4 * ε - 3) / (4 * ε - 2) := by
    rw [one_sub_div (by linarith : ε - 1 / 2 ≠ 0),
      div_eq_div_iff (by linarith : ε - 1 / 2 ≠ 0) (by linarith : 4 * ε - 2 ≠ 0)]
    ring
  rwa [heq] at hbound

end BallAndIntervalExamples

/-! ### 5. Concrete non-degenerate multi-agent witness in `ℝ²` -/

section ConcreteWitness

/-- Time-varying social graph on `Fin 4` that is empty (`⊥`) at even times and the connected
4-vertex path graph `SimpleGraph.pathGraph 4` at odd times. -/
def witnessSocialGraph : ℕ → SimpleGraph (Fin 4) :=
  fun t ↦ if Even t then ⊥ else SimpleGraph.pathGraph 4

/-- Explicit definition of `witnessSocialGraph`. -/
theorem witnessSocialGraph_def (t : ℕ) :
    witnessSocialGraph t = if Even t then ⊥ else SimpleGraph.pathGraph 4 := by rfl

/-- Time-varying convergence rate `t ↦ 1 / 4 + 1 / (8 * (t + 1))` bounded away from `0` in
`[0, 1 / 2]`. -/
noncomputable def witnessRate : ℕ → ℝ :=
  fun t ↦ 1 / 4 + 1 / (8 * ((t : ℝ) + 1))

/-- Explicit definition of `witnessRate`. -/
theorem witnessRate_def (t : ℕ) :
    witnessRate t = 1 / 4 + 1 / (8 * ((t : ℝ) + 1)) := by rfl

/-- Uniform probability measure on the two-dimensional unit open Euclidean ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
noncomputable def witnessLaw2D : Measure (EuclideanSpace ℝ (Fin 2)) :=
  MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1]

/-- Explicit definition of `witnessLaw2D`. -/
theorem witnessLaw2D_def :
    witnessLaw2D = MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1] := by rfl

/-- Canonical Kolmogorov product probability measure on `MixedDeffuantSample (Fin 4) (ℝ²)` driven
by `witnessSocialGraph` and i.i.d. `witnessLaw2D` initial opinions. -/
noncomputable def witnessSampleMeasure :
    Measure (MixedDeffuantSample (Fin 4) (EuclideanSpace ℝ (Fin 2))) :=
  mixedDeffuantMeasure witnessSocialGraph (fun _ : Fin 4 ↦ witnessLaw2D)

/-- Explicit definition of `witnessSampleMeasure`. -/
theorem witnessSampleMeasure_def :
    witnessSampleMeasure =
      mixedDeffuantMeasure witnessSocialGraph (fun _ : Fin 4 ↦ witnessLaw2D) := by rfl

/-- Joint non-vacuity witness on 4 agents in `EuclideanSpace ℝ (Fin 2)` with time-varying social
graph `witnessSocialGraph`, time-varying rate `witnessRate`, threshold `ε = 3`, and i.i.d.
uniform initial opinions on `Metric.ball 0 1`, simultaneously verifying the process specification,
alternating social connectivity, rate bounds, finite profile hitting time, asymptotic stability, and
consensus probability lower bound `2 / 3`. -/
theorem witness_joint_nonvacuity :
    IsMixedDeffuantProcess witnessSocialGraph witnessSampleMeasure
      canonicalInitOpinion canonicalEdgeSel ∧
    ((∃ᶠ t in atTop, ¬ (witnessSocialGraph t).Connected) ∧
      (∃ᶠ t in atTop, (witnessSocialGraph t).Connected)) ∧
    ((∀ t, witnessRate t ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
      witnessRate 0 ≠ witnessRate 1 ∧
      0 < ⨅ t, witnessRate t ∧
      0 < liminf witnessRate atTop) ∧
    (∀ᵐ ω ∂witnessSampleMeasure,
      profileHittingTime witnessSocialGraph 3 witnessRate
        canonicalInitOpinion canonicalEdgeSel (1 / 10) ω < ⊤) ∧
    (∀ᵐ ω ∂witnessSampleMeasure,
      ∃ x_lim : Fin 4 → EuclideanSpace ℝ (Fin 2), ∀ i : Fin 4,
        Tendsto (fun t ↦ mixedDeffuantTrajectory 3 witnessRate
          canonicalInitOpinion canonicalEdgeSel t ω i) atTop (𝓝 (x_lim i))) ∧
    2 / 3 ≤ witnessSampleMeasure.real
      (consensusEvent 3 witnessRate canonicalInitOpinion canonicalEdgeSel) := by
  let _ : IsProbabilityMeasure witnessLaw2D := by
    rw [witnessLaw2D_def]
    exact isProbabilityMeasure_cond_volume_ball zero_lt_one
  have hproc :
      IsMixedDeffuantProcess witnessSocialGraph witnessSampleMeasure
        canonicalInitOpinion canonicalEdgeSel := by
    rw [witnessSampleMeasure_def]
    exact isMixedDeffuantProcess_mixedDeffuantMeasure
      witnessSocialGraph (fun _ : Fin 4 ↦ witnessLaw2D)
  have hnot_conn : ∃ᶠ t in atTop, ¬ (witnessSocialGraph t).Connected := by
    rw [frequently_atTop]
    intro N
    refine ⟨2 * N, by omega, fun hconn ↦ ?_⟩
    have hev : Even (2 * N) := even_two_mul N
    simp only [witnessSocialGraph_def, hev, ↓reduceIte] at hconn
    obtain ⟨w⟩ := hconn (0 : Fin 4) 1
    cases w with
    | cons hadj _ => simp at hadj
  have hconn : ∃ᶠ t in atTop, (witnessSocialGraph t).Connected := by
    rw [frequently_atTop]
    intro N
    refine ⟨2 * N + 1, by omega, ?_⟩
    have hodd : ¬ Even (2 * N + 1) := Nat.not_even_two_mul_add_one N
    simp only [witnessSocialGraph_def, hodd, ↓reduceIte]
    exact SimpleGraph.connected_pathGraph.mpr (by decide)
  have hrate_low : ∀ t : ℕ, (1 / 4 : ℝ) ≤ witnessRate t := fun t ↦ by
    rw [witnessRate_def]
    have hpos : (0 : ℝ) < 1 / (8 * ((t : ℝ) + 1)) := by positivity
    linarith
  have hrate_mem : ∀ t : ℕ, witnessRate t ∈ Set.Icc (0 : ℝ) (1 / 2) := fun t ↦ by
    rw [witnessRate_def]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]
    have h8 : (8 : ℝ) ≤ 8 * ((t : ℝ) + 1) := by linarith
    have hle : 1 / (8 * ((t : ℝ) + 1)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) h8
    have hpos : (0 : ℝ) < 1 / (8 * ((t : ℝ) + 1)) := by positivity
    constructor <;> linarith
  have hrate_ne : witnessRate 0 ≠ witnessRate 1 := by
    simp only [witnessRate_def, Nat.cast_zero, zero_add, mul_one, Nat.cast_one]
    norm_num
  have hinf : 0 < ⨅ t, witnessRate t := by
    have hle : (1 / 4 : ℝ) ≤ ⨅ t, witnessRate t := le_ciInf hrate_low
    linarith
  have hliminf : 0 < liminf witnessRate atTop := by
    have hbdd_above : IsBoundedUnder (· ≤ ·) atTop witnessRate :=
      ⟨1 / 2, eventually_map.mpr (Eventually.of_forall fun t ↦ (hrate_mem t).2)⟩
    have hle : (1 / 4 : ℝ) ≤ liminf witnessRate atTop :=
      le_liminf_of_le hbdd_above.isCobounded_flip (Eventually.of_forall hrate_low)
    linarith
  have hhit : ∀ᵐ ω ∂witnessSampleMeasure,
      profileHittingTime witnessSocialGraph 3 witnessRate
        canonicalInitOpinion canonicalEdgeSel (1 / 10) ω < ⊤ :=
    ae_profileHittingTime_lt_top hproc 3 hrate_mem hliminf (by norm_num)
  have hstab : ∀ᵐ ω ∂witnessSampleMeasure,
      ∃ x_lim : Fin 4 → EuclideanSpace ℝ (Fin 2), ∀ i : Fin 4,
        Tendsto (fun t ↦ mixedDeffuantTrajectory 3 witnessRate
          canonicalInitOpinion canonicalEdgeSel t ω i) atTop (𝓝 (x_lim i)) :=
    ae_exists_tendsto_mixedDeffuantTrajectory hproc 3 hrate_mem hinf
  have hcons : 2 / 3 ≤ witnessSampleMeasure.real
      (consensusEvent 3 witnessRate canonicalInitOpinion canonicalEdgeSel) := by
    have hlaw : ∀ i : Fin 4, HasLaw (fun ω ↦ canonicalInitOpinion ω i)
        (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1])
        witnessSampleMeasure := fun i ↦ by
      rw [witnessSampleMeasure_def, ← witnessLaw2D_def]
      exact hasLaw_canonicalInitOpinion_apply witnessSocialGraph (fun _ : Fin 4 ↦ witnessLaw2D) i
    have hge := consensus_prob_ball_euclidean_ge hproc hconn hrate_mem hinf
      (d := 2) (by decide) (r := 1) zero_lt_one (by norm_num : (1 : ℝ) < 3) hlaw
    have hval :
        ((((2 : ℕ) : ℝ) + 1) * 3 - (2 * ((2 : ℕ) : ℝ) + 1) * 1) /
            ((((2 : ℕ) : ℝ) + 1) * (3 - 1)) =
          (2 / 3 : ℝ) := by
      norm_num
    rwa [hval] at hge
  exact ⟨hproc, ⟨hnot_conn, hconn⟩, ⟨hrate_mem, hrate_ne, hinf, hliminf⟩, hhit, hstab, hcons⟩

end ConcreteWitness

end Papers.arxiv_2112_02956
