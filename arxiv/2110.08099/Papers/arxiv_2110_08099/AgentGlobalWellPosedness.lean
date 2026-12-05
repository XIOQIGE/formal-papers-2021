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

public import Papers.arxiv_2110_08099.AgentMultiCrossingFlow
public import Papers.arxiv_2110_08099.MeanFieldWellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Papers.arxiv_2110_08099.AgentBadSetVolume

/-!
# Section 3: Multi-Crossing Lemma 3.2, Lemma 3.3, and Global Agent Well-Posedness (Theorem 3.1)

This module completes Section 3 of Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`,
`main.tex:868-936`):

1. **Multi-crossing Lemma 3.2 (``)**:
   * `volume_reachesIsoRankSingularExt_eq_zero`: for every $N \ge 1$, $d \ge 1$, and kernel $K$,
     the set of initial states in $\mathcal{R} \cup \mathcal{S}_r^*$ whose trajectory reaches
     $\mathcal{S} \setminus \mathcal{S}_r^*$ at any finite future or past time (possibly across
     finitely many regular iso-rank crossings) has Lebesgue measure zero.
   * `volume_reachesIsoRankSingular_eq_zero_of_two_le_dim`: when $2 \le d$, the set of initial
     states whose trajectory reaches literal $\mathcal{S} \setminus \mathcal{S}_r$ (or any pairwise
     spatial collision) at any finite future or past time also has Lebesgue measure zero.
2. **Lemma 3.3 (``, `main.tex:883-909`)**:
   * `volume_infiniteCrossings_eq_zero` and `volume_infiniteLiteralCrossings_eq_zero`: the set of
     initial states in $\mathcal{R}$ whose trajectory intersects $\mathcal{S}_r^*$ (or literal
     $\mathcal{S}_r$) infinitely many times in finite time has Lebesgue measure zero.
3. **Theorem 3.1 (``, `main.tex:913-936`)**:
   * `exists_ae_global_agentTrajectory` (all $d \ge 1$, remaining in $\mathcal{R} \cup
     \mathcal{S}_r^*$) and `exists_ae_global_agentTrajectory_of_two_le_dim` ($2 \le d$, remaining
     in literal $\mathcal{R} \cup \mathcal{S}_r$ with zero collisions): for Lebesgue-almost-every
     initial datum $(X_0, V_0) \in \mathbb{R}^{Nd} \times \mathbb{R}^{Nd}$, there exists a unique
     global trajectory $(X, V) \in C^1([0, \infty)) \times C([0, \infty))$ with $X(0) = X_0$,
     $V(0) = V_0$, satisfying the support and velocity bounds $\|X_i(t)\| \le R_x + t R_v$,
     $\|V_i(t)\| \le R_v$, and $\mathrm{Lip}(V_i) \le 2 R_v K(0)$ under
     `StandingKernelAssumptions`.
   * `exists_global_agentTrajectory_witness`: joint non-vacuity witness for Theorem 3.1.

## Main declarations

* `reachesSingularSet`
* `volume_reachesIsoRankSingularExt_eq_zero`
* `volume_reachesIsoRankSingular_eq_zero_of_two_le_dim`
* `hasInfiniteCrossingsInFiniteTime`
* `volume_infiniteCrossings_eq_zero`
* `volume_infiniteLiteralCrossings_eq_zero`
* `exists_ae_global_agentTrajectory`
* `exists_ae_global_agentTrajectory_of_two_le_dim`
* `exists_global_agentTrajectory_witness`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev AgentPos (N d : ℕ) := Fin N → Space d
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

section UniformTrajectoryBounds

private def kernelMaxBound (K : ℝ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun c ↦ |K ((c : ℝ) / N)|

private lemma kernelMaxBound_nonneg (K : ℝ → ℝ) (N : ℕ) : 0 ≤ kernelMaxBound K N :=
  (abs_nonneg (K ((0 : ℕ) / (N : ℝ)))).trans
    (Finset.le_sup' (fun c : ℕ ↦ |K ((c : ℝ) / N)|) (Finset.mem_range.mpr (Nat.succ_pos N)))

private lemma norm_resolvedVelField_le_kernelMaxBound {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) (X V : AgentPos N d) (i : Fin N) :
    ‖resolvedAgentVelField K X V 1 i‖ ≤ 2 * kernelMaxBound K N * ‖V‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hMK : 0 ≤ kernelMaxBound K N := kernelMaxBound_nonneg K N
  rw [resolvedAgentVelField_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, resolvedWeightMatrix K X V 1 i j • (V j - V i)‖
      ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖resolvedWeightMatrix K X V 1 i j • (V j - V i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, kernelMaxBound K N * (2 * ‖V‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (inv_nonneg.mpr hN_pos.le)
        rw [norm_smul, Real.norm_eq_abs]
        have hw : |resolvedWeightMatrix K X V 1 i j| ≤ kernelMaxBound K N := by
          simp only [resolvedWeightMatrix_def, resolvedRankMass_def, kernelMaxBound]
          exact Finset.le_sup' (fun c : ℕ ↦ |K ((c : ℝ) / N)|)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))))
        exact mul_le_mul hw
          ((norm_sub_le _ _).trans (by linarith [norm_le_pi_norm V j, norm_le_pi_norm V i]))
          (norm_nonneg _) hMK
    _ = 2 * kernelMaxBound K N * ‖V‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

private lemma trajectory_uniform_bound_on_Ico {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    {R₀ M_T : ℝ} (hR₀ : 1 ≤ R₀) (hMT : 1 ≤ M_T) :
    ∃ (R_max L_lip : ℝ), 1 ≤ R_max ∧ 1 ≤ L_lip ∧
      ∀ {δ TStar : ℝ} {X V : ℝ → AgentPos N d} {z₀ : AgentState N d},
        0 < δ → 0 < TStar → TStar ≤ M_T →
        IsAgentTrajectory K (Ioo (-δ) TStar) X V →
        X 0 = z₀.1 → V 0 = z₀.2 → ‖z₀‖ ≤ R₀ →
        (∀ t ∈ Ico 0 TStar, ‖(X t, V t)‖ ≤ R_max) ∧
        (∀ t₁ ∈ Ico 0 TStar, ∀ t₂ ∈ Ico 0 TStar,
          dist (X t₁, V t₁) (X t₂, V t₂) ≤ L_lip * |t₁ - t₂|) := by
  let M_K : ℝ := kernelMaxBound K N
  have hMK : 0 ≤ M_K := kernelMaxBound_nonneg K N
  let m_grid : ℕ := ⌈4 * (M_K + 1) * M_T⌉₊ + 1
  have hm_pos : 0 < m_grid := Nat.succ_pos _
  have hm_cast_pos : (0 : ℝ) < (m_grid : ℝ) := Nat.cast_pos.mpr hm_pos
  let V_max : ℝ := (2 : ℝ) ^ m_grid * R₀
  have hVmax_ge1 : 1 ≤ V_max := by
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ (2 : ℝ) ^ m_grid * R₀ :=
        mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hR₀ zero_le_one (by positivity)
  let R_max : ℝ := R₀ + M_T * V_max
  let L_lip : ℝ := V_max + 2 * M_K * V_max + 1
  refine ⟨R_max, L_lip, by linarith [mul_nonneg (by linarith : 0 ≤ M_T) (by linarith : 0 ≤ V_max)],
    by linarith [mul_nonneg hMK (by linarith : 0 ≤ V_max)],
    fun {δ TStar X V z₀} hδ hTStar hT_le htraj hX0 hV0 hz₀_norm ↦ ?_⟩
  have hX0_norm : ‖X 0‖ ≤ R₀ := hX0.symm ▸ (le_max_left ‖z₀.1‖ ‖z₀.2‖).trans hz₀_norm
  have hV0_norm : ‖V 0‖ ≤ R₀ := hV0.symm ▸ (le_max_right ‖z₀.1‖ ‖z₀.2‖).trans hz₀_norm
  have hV_cont : ContinuousOn V (Ioo (-δ) TStar) := continuousOn_pi.mpr fun i ↦ (htraj.1 i).2
  have hV_bound : ∀ t ∈ Ico 0 TStar, ‖V t‖ ≤ V_max := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hV0_norm.trans (by
        calc R₀ = 1 * R₀ := (one_mul R₀).symm
          _ ≤ (2 : ℝ) ^ m_grid * R₀ :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by linarith))
    · let h : ℝ := t / (m_grid : ℝ)
      have hh_pos : 0 < h := div_pos ht_pos hm_cast_pos
      have hm_h : (m_grid : ℝ) * h = t := mul_div_cancel₀ t hm_cast_pos.ne'
      have hsmall : 2 * M_K * h ≤ 1 / 2 := by
        have hceil : 4 * (M_K + 1) * M_T ≤ (m_grid : ℝ) := by
          dsimp only [m_grid]; push_cast
          linarith [Nat.le_ceil (4 * (M_K + 1) * M_T)]
        have hprod : (2 * (2 * M_K * h)) * (m_grid : ℝ) ≤ 1 * (m_grid : ℝ) := by
          calc (2 * (2 * M_K * h)) * (m_grid : ℝ)
              = 4 * M_K * ((m_grid : ℝ) * h) := by ring
            _ = 4 * M_K * t := by rw [hm_h]
            _ ≤ 4 * (M_K + 1) * M_T := by nlinarith [ht.2, hT_le, ht_pos]
            _ ≤ 1 * (m_grid : ℝ) := by rw [one_mul]; exact hceil
        linarith [le_of_mul_le_mul_right hprod hm_cast_pos]
      have hstep : ∀ k < m_grid,
          ‖V (((k + 1 : ℕ) : ℝ) * h)‖ ≤ 2 * ‖V ((k : ℝ) * h)‖ := by
        intro k hk
        set p : ℝ := (k : ℝ) * h
        set q : ℝ := ((k + 1 : ℕ) : ℝ) * h
        have hpq : p ≤ q := by dsimp only [p, q]; push_cast; linarith [hh_pos]
        have hq_sub : q - p = h := by dsimp only [p, q]; push_cast; ring
        have hp_nn : 0 ≤ p := by positivity
        have hq_le_t : q ≤ t := by
          have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (m_grid : ℝ) := by exact_mod_cast hk
          calc ((k + 1 : ℕ) : ℝ) * h ≤ (m_grid : ℝ) * h :=
                mul_le_mul_of_nonneg_right hk_le hh_pos.le
            _ = t := hm_h
        have hsub_pq : Icc p q ⊆ Ioo (-δ) TStar := fun u hu ↦
          ⟨by linarith [hu.1, hp_nn], hu.2.trans_lt (hq_le_t.trans_lt ht.2)⟩
        obtain ⟨r_star, hr_mem, hr_max⟩ := isCompact_Icc.exists_isMaxOn ⟨p, le_rfl, hpq⟩
          ((hV_cont.mono hsub_pq).norm)
        set B_k : ℝ := ‖V r_star‖
        have hBk_nn : 0 ≤ B_k := norm_nonneg _
        have hi_le (i : Fin N) : ‖V r_star i‖ ≤ ‖V p‖ + (1 / 2) * B_k := by
          have hlip_i := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hr_mem.1
            (by positivity : 0 ≤ 2 * M_K * B_k)
            ((htraj.1 i).2.mono (fun u hu ↦ hsub_pq ⟨hu.1, hu.2.trans hr_mem.2⟩))
            fun u hu ↦ ⟨resolvedAgentVelField K (X u) (V u) 1 i,
              (htraj.2.2.2 i u (by
                rw [interior_Ioo]
                exact hsub_pq ⟨hu.1.le, hu.2.le.trans hr_mem.2⟩)).1,
              (norm_resolvedVelField_le_kernelMaxBound K (X u) (V u) i).trans
                (mul_le_mul_of_nonneg_left (hr_max ⟨hu.1.le, hu.2.le.trans hr_mem.2⟩)
                  (by positivity))⟩
          have hd := hlip_i.dist_le_mul r_star ⟨hr_mem.1, le_rfl⟩ p ⟨le_rfl, hr_mem.1⟩
          rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_mem.1),
            Real.coe_toNNReal _ (by positivity)] at hd
          have hsub_le : ‖V r_star i - V p i‖ ≤ (1 / 2) * B_k := by
            calc ‖V r_star i - V p i‖ ≤ (2 * M_K * B_k) * (r_star - p) := hd
              _ ≤ (2 * M_K * B_k) * h :=
                mul_le_mul_of_nonneg_left (by linarith [hr_mem.2, hq_sub]) (by positivity)
              _ = B_k * (2 * M_K * h) := by ring
              _ ≤ B_k * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hBk_nn
              _ = (1 / 2) * B_k := mul_comm _ _
          calc ‖V r_star i‖ = ‖V p i + (V r_star i - V p i)‖ := by rw [add_sub_cancel]
            _ ≤ ‖V p i‖ + ‖V r_star i - V p i‖ := norm_add_le _ _
            _ ≤ ‖V p‖ + (1 / 2) * B_k := add_le_add (norm_le_pi_norm (V p) i) hsub_le
        have hBk_bound : B_k ≤ ‖V p‖ + (1 / 2) * B_k :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr hi_le
        have hq_le_Bk : ‖V q‖ ≤ B_k := hr_max ⟨hpq, le_rfl⟩
        linarith
      have hgrid : ∀ k ≤ m_grid, ‖V ((k : ℝ) * h)‖ ≤ (2 : ℝ) ^ k * R₀ := by
        intro k
        induction k with
        | zero => intro _; simpa using hV0_norm
        | succ k ih =>
            intro hk1
            calc ‖V (((k + 1 : ℕ) : ℝ) * h)‖
                ≤ 2 * ‖V ((k : ℝ) * h)‖ := hstep k hk1
              _ ≤ 2 * ((2 : ℝ) ^ k * R₀) :=
                  mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk1)) zero_le_two
              _ = (2 : ℝ) ^ (k + 1) * R₀ := by rw [pow_succ']; ring
      simpa [hm_h] using hgrid m_grid le_rfl
  have hlip_pair : ∀ t₁ ∈ Ico 0 TStar, ∀ t₂ ∈ Ico 0 TStar,
      dist (X t₁, V t₁) (X t₂, V t₂) ≤ L_lip * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    let b : ℝ := max t₁ t₂
    have hb_nn : 0 ≤ b := ht₁.1.trans (le_max_left t₁ t₂)
    have hb_lt : b < TStar := max_lt ht₁.2 ht₂.2
    have hsub_b : Icc 0 b ⊆ Ioo (-δ) TStar := fun u hu ↦
      ⟨by linarith [hu.1], hu.2.trans_lt hb_lt⟩
    have ht₁_b : t₁ ∈ Icc 0 b := ⟨ht₁.1, le_max_left t₁ t₂⟩
    have ht₂_b : t₂ ∈ Icc 0 b := ⟨ht₂.1, le_max_right t₁ t₂⟩
    have hX_dist : dist (X t₁) (X t₂) ≤ V_max * |t₁ - t₂| := by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      have hlip_X := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hb_nn
        (by linarith : 0 ≤ V_max) ((htraj.1 i).1.mono hsub_b) fun u hu ↦
          ⟨V u i, (htraj.2.1 i u (by rw [interior_Ioo]; exact hsub_b (Ioo_subset_Icc_self hu)))
            |>.hasDerivWithinAt,
            (norm_le_pi_norm (V u) i).trans (hV_bound u ⟨hu.1.le, hu.2.trans hb_lt⟩)⟩
      have hd := hlip_X.dist_le_mul t₁ ht₁_b t₂ ht₂_b
      rwa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by linarith : 0 ≤ V_max)] at hd
    have hV_dist : dist (V t₁) (V t₂) ≤ (2 * M_K * V_max) * |t₁ - t₂| := by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      have hlip_V := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le hb_nn
        (by positivity : 0 ≤ 2 * M_K * V_max) ((htraj.1 i).2.mono hsub_b) fun u hu ↦
          ⟨resolvedAgentVelField K (X u) (V u) 1 i,
            (htraj.2.2.2 i u (by rw [interior_Ioo]; exact hsub_b (Ioo_subset_Icc_self hu))).1,
            (norm_resolvedVelField_le_kernelMaxBound K (X u) (V u) i).trans
              (mul_le_mul_of_nonneg_left (hV_bound u ⟨hu.1.le, hu.2.trans hb_lt⟩)
                (by positivity))⟩
      have hd := hlip_V.dist_le_mul t₁ ht₁_b t₂ ht₂_b
      rwa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hd
    rw [Prod.dist_eq]
    exact max_le
      (hX_dist.trans (mul_le_mul_of_nonneg_right
        (by dsimp [L_lip]; linarith [mul_nonneg hMK (by linarith : 0 ≤ V_max)]) (abs_nonneg _)))
      (hV_dist.trans (mul_le_mul_of_nonneg_right
        (by dsimp [L_lip]; linarith) (abs_nonneg _)))
  refine ⟨fun t ht ↦ ?_, hlip_pair⟩
  have hX_le : ‖X t‖ ≤ R_max := by
    let b : ℝ := t
    have hsub_b : Icc 0 t ⊆ Ioo (-δ) TStar := fun u hu ↦
      ⟨by linarith [hu.1], hu.2.trans_lt ht.2⟩
    have hX_diff : ‖X t - X 0‖ ≤ V_max * t := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) ht.1)).mpr fun i ↦ ?_
      have hlip_X := lipschitzOnWith_of_hasDerivWithinAt_Ici_norm_le ht.1
        (by linarith : 0 ≤ V_max) ((htraj.1 i).1.mono hsub_b) fun u hu ↦
          ⟨V u i, (htraj.2.1 i u (by rw [interior_Ioo]; exact hsub_b (Ioo_subset_Icc_self hu)))
            |>.hasDerivWithinAt,
            (norm_le_pi_norm (V u) i).trans (hV_bound u ⟨hu.1.le, hu.2.trans ht.2⟩)⟩
      have hd := hlip_X.dist_le_mul t ⟨ht.1, le_rfl⟩ 0 ⟨le_rfl, ht.1⟩
      rwa [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg ht.1,
        Real.coe_toNNReal _ (by linarith : 0 ≤ V_max)] at hd
    calc ‖X t‖ = ‖X 0 + (X t - X 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖X 0‖ + ‖X t - X 0‖ := norm_add_le _ _
      _ ≤ R₀ + V_max * t := add_le_add hX0_norm hX_diff
      _ ≤ R₀ + M_T * V_max := by nlinarith [ht.2, hT_le, hVmax_ge1]
  exact max_le hX_le ((hV_bound t ht).trans (by dsimp [R_max]; nlinarith [hR₀, hMT, hVmax_ge1]))

private lemma measure_eq_zero_of_le_div_nat {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} {C : ℝ} (hC : 0 ≤ C) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hle : ∀ m : ℕ, μ s ≤ ENNReal.ofReal (C / ((m + N₀ : ℕ) : ℝ))) :
    μ s = 0 := by
  have hfin : μ s ≠ ⊤ := ((hle 0).trans_lt ENNReal.ofReal_lt_top).ne
  have hzero : (μ s).toReal = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    by_contra hpos_not
    have hx_pos : 0 < (μ s).toReal := lt_of_not_ge hpos_not
    let m : ℕ := ⌈C / (μ s).toReal⌉₊ + 1
    have hm_pos : (0 : ℝ) < ((m + N₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + N₀)
    have hbound : (μ s).toReal ≤ C / ((m + N₀ : ℕ) : ℝ) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle m)
      rwa [ENNReal.toReal_ofReal (div_nonneg hC hm_pos.le)] at h1
    have hgt : C / (μ s).toReal < ((m + N₀ : ℕ) : ℝ) := by
      have hc := Nat.le_ceil (C / (μ s).toReal)
      dsimp only [m]; push_cast; linarith
    have hmul1 : C < ((m + N₀ : ℕ) : ℝ) * (μ s).toReal := (div_lt_iff₀ hx_pos).mp hgt
    have hmul2 : (μ s).toReal * ((m + N₀ : ℕ) : ℝ) ≤ C := (le_div_iff₀ hm_pos).mp hbound
    rw [mul_comm] at hmul1
    linarith
  rw [← ENNReal.ofReal_toReal hfin, hzero, ENNReal.ofReal_zero]

end UniformTrajectoryBounds

section MultiCrossingLemma32And33

/-- Initial phase-space states $z_0 \in \mathcal{R} \cup \mathcal{S}_r^*$ admitting a valid
`IsAgentTrajectory` (possibly across finitely many regular iso-rank crossings) that approaches a
target set $Z$ at a finite future or past endpoint $T_* \ne 0$. -/
def reachesSingularSet {N d : ℕ} (K : ℝ → ℝ)
    (Z : Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))) :
    Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  {z₀ | (isRegularAgentState z₀.1 z₀.2 ∨ isIsoRankRegularStateExt z₀.1 z₀.2) ∧
    ((∃ (δ TStar : ℝ) (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
        (zStar : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))),
        0 < δ ∧ 0 < TStar ∧ IsAgentTrajectory K (Ioo (-δ) TStar) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧ zStar ∈ Z ∧
        Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)) ∨
     (∃ (δ TStar : ℝ) (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
        (zStar : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))),
        0 < δ ∧ TStar < 0 ∧ IsAgentTrajectory K (Ioo TStar δ) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧ zStar ∈ Z ∧
        Tendsto (fun s ↦ (X s, V s)) (𝓝[>] TStar) (𝓝 zStar)))}

private lemma reachesFuture_norm_and_dist_zStar {N d : ℕ}
    {TStar R_max L_lip : ℝ} (hTStar : 0 < TStar)
    {X V : ℝ → AgentPos N d} {zStar : AgentState N d}
    (hnorm : ∀ t ∈ Ico 0 TStar, ‖(X t, V t)‖ ≤ R_max)
    (hlip : ∀ t₁ ∈ Ico 0 TStar, ∀ t₂ ∈ Ico 0 TStar,
      dist (X t₁, V t₁) (X t₂, V t₂) ≤ L_lip * |t₁ - t₂|)
    (htend : Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)) :
    ‖zStar‖ ≤ R_max ∧ ∀ τ ∈ Ico 0 TStar, dist (X τ, V τ) zStar ≤ L_lip * (TStar - τ) := by
  have : (𝓝[<] TStar).NeBot := nhdsWithin_Iio_neBot le_rfl
  refine ⟨le_of_tendsto htend.norm ?_, fun τ hτ ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hTStar] with s hs
    exact hnorm s ⟨hs.1.le, hs.2⟩
  · have htend_d : Tendsto (fun s ↦ dist (X τ, V τ) (X s, V s) - L_lip * (s - τ))
        (𝓝[<] TStar) (𝓝 (dist (X τ, V τ) zStar - L_lip * (TStar - τ))) :=
      (tendsto_const_nhds.dist htend).sub
        (tendsto_const_nhds.mul
          ((continuous_id.tendsto TStar |>.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds))
    have hle0 : dist (X τ, V τ) zStar - L_lip * (TStar - τ) ≤ 0 := by
      refine le_of_tendsto htend_d ?_
      filter_upwards [Ioo_mem_nhdsLT hτ.2] with s hs
      have hd := hlip τ hτ s ⟨hτ.1.trans hs.1.le, hs.2⟩
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)] at hd
      linarith
    linarith

private lemma exists_slice_index {TStar M_T : ℝ} {K_grid : ℕ}
    (hTStar : 0 < TStar) (hT_le : TStar ≤ M_T) (hMT : 0 < M_T) (hK : 0 < K_grid) :
    let h_n := M_T / (K_grid : ℝ)
    ∃ j ∈ Finset.range K_grid,
      0 ≤ (j : ℝ) * h_n ∧ (j : ℝ) * h_n < TStar ∧ TStar - (j : ℝ) * h_n ≤ h_n := by
  intro h_n
  have hK_pos : (0 : ℝ) < (K_grid : ℝ) := Nat.cast_pos.mpr hK
  have hhn_pos : 0 < h_n := div_pos hMT hK_pos
  have hdiv_pos : 0 < TStar / h_n := div_pos hTStar hhn_pos
  let c : ℕ := ⌈TStar / h_n⌉₊
  have hc_pos : 1 ≤ c := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hdiv_pos)
  have hc_le : c ≤ K_grid := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hhn_pos]
    dsimp only [h_n]
    rw [mul_div_cancel₀ M_T hK_pos.ne']
    exact hT_le
  let j : ℕ := c - 1
  have hj_lt : j < K_grid := by omega
  have hj_cast : (j : ℝ) + 1 = (c : ℝ) := by
    have h1 : j + 1 = c := by omega
    exact_mod_cast h1
  refine ⟨j, Finset.mem_range.mpr hj_lt, by positivity, ?_, ?_⟩
  · have hlt_c : (c : ℝ) < TStar / h_n + 1 := Nat.ceil_lt_add_one hdiv_pos.le
    have hj_div : (j : ℝ) < TStar / h_n := by linarith [hj_cast]
    exact (lt_div_iff₀ hhn_pos).mp hj_div
  · have hle_c : TStar / h_n ≤ (c : ℝ) := Nat.le_ceil (TStar / h_n)
    have hle_mul : TStar ≤ ((j : ℝ) + 1) * h_n := by
      rw [hj_cast]; exact (div_le_iff₀ hhn_pos).mp hle_c
    linarith

private lemma volume_reachesIsoRankSingularExt_future_eq_zero {N d : ℕ} [NeZero N] [NeZero d]
    (K : ℝ → ℝ) :
    volume {z₀ : AgentState N d |
      ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
        0 < δ ∧ 0 < TStar ∧ IsAgentTrajectory K (Ioo (-δ) TStar) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
        (isIsoRankState zStar.1 zStar.2 ∧ ¬ isIsoRankRegularStateExt zStar.1 zStar.2) ∧
        Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)} = 0 := by
  let F_RM (R M : ℕ) : Set (AgentState N d) :=
    {z₀ : AgentState N d | ‖z₀‖ ≤ (R : ℝ) + 1 ∧
      ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
        0 < δ ∧ 0 < TStar ∧ TStar ≤ (M : ℝ) + 1 ∧
        IsAgentTrajectory K (Ioo (-δ) TStar) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
        (isIsoRankState zStar.1 zStar.2 ∧ ¬ isIsoRankRegularStateExt zStar.1 zStar.2) ∧
        Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)}
  have hcov : {z₀ : AgentState N d |
      ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
        0 < δ ∧ 0 < TStar ∧ IsAgentTrajectory K (Ioo (-δ) TStar) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
        (isIsoRankState zStar.1 zStar.2 ∧ ¬ isIsoRankRegularStateExt zStar.1 zStar.2) ∧
        Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)} ⊆
      ⋃ (R : ℕ) (M : ℕ), F_RM R M := by
    rintro z₀ ⟨δ, TStar, X, V, zStar, hδ, hTStar, htraj, hX0, hV0, hzS, htend⟩
    refine mem_iUnion.mpr ⟨⌈‖z₀‖⌉₊, mem_iUnion.mpr ⟨⌈TStar⌉₊, ?_,
      δ, TStar, X, V, zStar, hδ, hTStar, ?_, htraj, hX0, hV0, hzS, htend⟩⟩
    · linarith [Nat.le_ceil ‖z₀‖]
    · linarith [Nat.le_ceil TStar]
  refine measure_mono_null hcov (measure_iUnion_null fun R ↦ measure_iUnion_null fun M ↦ ?_)
  set R₀ : ℝ := (R : ℝ) + 1
  set M_T : ℝ := (M : ℝ) + 1
  have hR₀ : 1 ≤ R₀ := by dsimp [R₀]; linarith [Nat.cast_nonneg (α := ℝ) R]
  have hMT : 1 ≤ M_T := by dsimp [M_T]; linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨R_max, L_lip, hR_max, hL_lip, hunif⟩ :=
    trajectory_uniform_bound_on_Ico (N := N) (d := d) K hR₀ hMT
  obtain ⟨C_bad, hC_bad, hbad_nbhd⟩ :=
    exists_badSetNeighborhood_volume_le (N := N) (d := d) hR_max
  let C_jac : ℝ := Real.exp (|(d : ℝ) * (N : ℝ) * gammaN K N| * M_T)
  have hC_jac_pos : 0 < C_jac := Real.exp_pos _
  let A_coef : ℝ := C_jac * C_bad * ((4 * L_lip * M_T) ^ 2 + L_lip * M_T / 4)
  let N₀ : ℕ := ⌈4 * L_lip * M_T⌉₊ + 1
  refine measure_eq_zero_of_le_div_nat volume (C := A_coef) (by positivity) (N₀ := N₀)
    (Nat.succ_pos _) fun m ↦ ?_
  set n : ℕ := m + N₀
  have hn_pos : 0 < n := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ge_4LM : 4 * L_lip * M_T ≤ (n : ℝ) := by
    have hc := Nat.le_ceil (4 * L_lip * M_T)
    dsimp only [n, N₀]; push_cast; linarith
  let h_n : ℝ := M_T / (n : ℝ) ^ 3
  let r_n : ℝ := L_lip * h_n
  let ρ_n : ℝ := 4 * L_lip * M_T / (n : ℝ) ^ 2
  have hr_pos : 0 < r_n := by dsimp [r_n, h_n]; positivity
  have h4r_le_ρ : 4 * r_n ≤ ρ_n := by
    dsimp only [r_n, h_n, ρ_n]
    have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [hn_ge1]
    calc 4 * (L_lip * (M_T / (n : ℝ) ^ 3))
        = (4 * L_lip * M_T) / (n : ℝ) ^ 3 := by ring
      _ ≤ (4 * L_lip * M_T) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn23
  have hρ_le1 : ρ_n ≤ 1 := by
    dsimp only [ρ_n]
    rw [div_le_one (by positivity)]
    nlinarith [hn_ge1, hn_ge_4LM]
  obtain ⟨W_n, hWn_meas, hWn_cov, hWn_vol⟩ := hbad_nbhd hr_pos h4r_le_ρ hρ_le1
  have hsub_slices : F_RM R M ⊆
      ⋃ j ∈ Finset.range (n ^ 3),
        (agentFlowDomain K ((j : ℝ) * h_n) ∩ agentFlowMap K ((j : ℝ) * h_n) ⁻¹' W_n) := by
    rintro z₀ ⟨hz₀_norm, δ, TStar, X, V, zStar, hδ, hTStar, hT_le, htraj, hX0, hV0, hzS, htend⟩
    obtain ⟨hnorm_Ico, hlip_Ico⟩ := hunif hδ hTStar hT_le htraj hX0 hV0 hz₀_norm
    obtain ⟨hzStar_norm, hdist_zStar⟩ :=
      reachesFuture_norm_and_dist_zStar hTStar hnorm_Ico hlip_Ico htend
    obtain ⟨j, hj_mem, hτ_nn, hτ_lt, hτ_gap⟩ :=
      exists_slice_index hTStar hT_le (by linarith) (pow_pos hn_pos 3)
    have hhn_eq : M_T / ((n ^ 3 : ℕ) : ℝ) = h_n := by push_cast; rfl
    rw [hhn_eq] at hτ_nn hτ_lt hτ_gap
    obtain ⟨hz_dom, hmap_eq⟩ := agentFlowMap_apply_of_trajectory hτ_nn (neg_lt_zero.mpr hδ)
      hτ_lt htraj hX0 hV0
    refine mem_biUnion hj_mem ⟨hz_dom, hWn_cov _ zStar hzStar_norm ?_ hzS.1 hzS.2⟩
    rw [hmap_eq]
    exact (hdist_zStar _ ⟨hτ_nn, hτ_lt⟩).trans
      (mul_le_mul_of_nonneg_left hτ_gap (by linarith))
  have hslice_vol : ∀ j ∈ Finset.range (n ^ 3),
      volume (agentFlowDomain K ((j : ℝ) * h_n) ∩ agentFlowMap K ((j : ℝ) * h_n) ⁻¹' W_n) ≤
        ENNReal.ofReal C_jac * ENNReal.ofReal (C_bad * (ρ_n ^ 2 + r_n ^ 2 / ρ_n)) := by
    intro j hj
    have hj_lt : j < n ^ 3 := Finset.mem_range.mp hj
    have hτ_nn : 0 ≤ (j : ℝ) * h_n := by dsimp [h_n]; positivity
    have hτ_le_MT : (j : ℝ) * h_n ≤ M_T := by
      have hj_le : (j : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hj_lt.le
      calc (j : ℝ) * (M_T / (n : ℝ) ^ 3)
          ≤ (n : ℝ) ^ 3 * (M_T / (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hj_le (by positivity)
        _ = M_T := mul_div_cancel₀ M_T (by positivity)
    have hexp_le : Real.exp ((d : ℝ) * (N : ℝ) * gammaN K N * ((j : ℝ) * h_n)) ≤ C_jac := by
      refine Real.exp_le_exp.mpr ?_
      calc (d : ℝ) * (N : ℝ) * gammaN K N * ((j : ℝ) * h_n)
          ≤ |(d : ℝ) * (N : ℝ) * gammaN K N * ((j : ℝ) * h_n)| := le_abs_self _
        _ = |(d : ℝ) * (N : ℝ) * gammaN K N| * ((j : ℝ) * h_n) := by
            rw [abs_mul, abs_of_nonneg hτ_nn]
        _ ≤ |(d : ℝ) * (N : ℝ) * gammaN K N| * M_T :=
            mul_le_mul_of_nonneg_left hτ_le_MT (abs_nonneg _)
    exact (volume_agentFlowDomain_inter_preimage_le K hτ_nn hWn_meas).trans
      (mul_le_mul (ENNReal.ofReal_le_ofReal hexp_le) hWn_vol zero_le zero_le)
  calc volume (F_RM R M)
      ≤ ∑ j ∈ Finset.range (n ^ 3),
          volume (agentFlowDomain K ((j : ℝ) * h_n) ∩
            agentFlowMap K ((j : ℝ) * h_n) ⁻¹' W_n) :=
        (measure_mono hsub_slices).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _ ∈ Finset.range (n ^ 3),
          ENNReal.ofReal C_jac * ENNReal.ofReal (C_bad * (ρ_n ^ 2 + r_n ^ 2 / ρ_n)) :=
        Finset.sum_le_sum hslice_vol
    _ = ENNReal.ofReal (A_coef / (n : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC_jac_pos.le,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        dsimp only [A_coef, ρ_n, r_n, h_n]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hL_ne : L_lip ≠ 0 := by positivity
        have hM_ne : M_T ≠ 0 := by positivity
        field_simp [hn_ne, hL_ne, hM_ne]

private lemma tendsto_neg_nhdsLT_to_nhdsGT (a : ℝ) :
    Tendsto (fun s : ℝ ↦ -s) (𝓝[<] (-a)) (𝓝[>] a) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_neg.tendsto (-a) |>.mono_left nhdsWithin_le_nhds).trans (by rw [neg_neg]),
      Filter.Eventually.mono self_mem_nhdsWithin fun s (hs : s < -a) ↦ by
        change a < -s; linarith⟩

/-- **Multi-crossing Lemma 3.2 in all dimensions $d \ge 1$ (``)**:
for every $N \ge 1$, $d \ge 1$, and kernel $K$, the set of initial states in
$\mathcal{R} \cup \mathcal{S}_r^*$ whose trajectory reaches $\mathcal{S} \setminus \mathcal{S}_r^*$
at any finite future or past time has Lebesgue measure zero. -/
theorem volume_reachesIsoRankSingularExt_eq_zero {N d : ℕ} [NeZero N] [NeZero d]
    (K : ℝ → ℝ) :
    volume (reachesSingularSet (N := N) (d := d) K
      {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2}) = 0 := by
  let Z_ext : Set (AgentState N d) :=
    {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2}
  let negVelCLE : AgentState N d ≃L[ℝ] AgentState N d :=
    (ContinuousLinearEquiv.refl ℝ (AgentPos N d)).prodCongr
      (ContinuousLinearEquiv.neg ℝ : AgentPos N d ≃L[ℝ] AgentPos N d)
  have hZ_inv : ∀ z ∈ Z_ext, negVelCLE z ∈ Z_ext := by
    rintro z ⟨hiso, hnot_ext⟩
    refine ⟨hiso, fun hext_neg ↦ hnot_ext ⟨hiso, fun i j k hij hik hjk hd ↦ ?_⟩⟩
    obtain ⟨hik_ne, hjk_ne, hv_ne⟩ := hext_neg.2 i j k hij hik hjk hd
    refine ⟨hik_ne, hjk_ne, fun hv_eq ↦ hv_ne ?_⟩
    simp only [negVelCLE, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.neg_apply, Pi.neg_apply]
    have hsub (a b : Fin N) : -z.2 a - -z.2 b = -(z.2 a - z.2 b) := by abel
    rw [hsub i k, hsub j k, inner_neg_left, inner_neg_left, hv_eq]
  have hsub : reachesSingularSet K Z_ext ⊆
      {z₀ : AgentState N d |
        ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
          0 < δ ∧ 0 < TStar ∧ IsAgentTrajectory K (Ioo (-δ) TStar) X V ∧
          X 0 = z₀.1 ∧ V 0 = z₀.2 ∧ zStar ∈ Z_ext ∧
          Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)} ∪
      negVelCLE '' {w₀ : AgentState N d |
        ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
          0 < δ ∧ 0 < TStar ∧ IsAgentTrajectory (-K) (Ioo (-δ) TStar) X V ∧
          X 0 = w₀.1 ∧ V 0 = w₀.2 ∧ zStar ∈ Z_ext ∧
          Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)} := by
    rintro z₀ ⟨_, hfut | hpast⟩
    · exact Or.inl hfut
    · obtain ⟨δ, TStar, X, V, zStar, hδ, hT_neg, htraj, hX0, hV0, hzZ, htend⟩ := hpast
      right
      refine ⟨negVelCLE z₀, ⟨δ, -TStar, fun s ↦ X (-s), fun s ↦ -V (-s), negVelCLE zStar,
        hδ, neg_pos.mpr hT_neg, htraj.time_rev,
        by simpa [negVelCLE] using hX0, by simpa [negVelCLE] using congrArg Neg.neg hV0,
        hZ_inv zStar hzZ,
        (negVelCLE.continuous.tendsto zStar).comp
          (htend.comp (tendsto_neg_nhdsLT_to_nhdsGT TStar))⟩,
        by simp [negVelCLE]⟩
  refine measure_mono_null hsub
    (measure_union_null (volume_reachesIsoRankSingularExt_future_eq_zero K) ?_)
  have : Measure.IsAddHaarMeasure (volume : Measure (AgentState N d)) :=
    (Measure.volume_eq_prod (AgentPos N d) (AgentPos N d)).symm ▸
      Measure.prod.instIsAddHaarMeasure volume volume
  rw [Measure.addHaar_image_continuousLinearEquiv]
  simp only [Z_ext, Set.mem_ofPred_eq]
  rw [volume_reachesIsoRankSingularExt_future_eq_zero (-K), mul_zero]

private lemma volume_reachesCollision_future_eq_zero_of_two_le_dim {N d : ℕ} [NeZero N]
    (hd2 : 2 ≤ d) (K : ℝ → ℝ) :
    volume {z₀ : AgentState N d |
      ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
        0 < δ ∧ 0 < TStar ∧ IsAgentTrajectory K (Ioo (-δ) TStar) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
        (∃ a b : Fin N, a ≠ b ∧ zStar.1 a = zStar.1 b) ∧
        Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)} = 0 := by
  have : NeZero d := ⟨by omega⟩
  let F_RM (R M : ℕ) : Set (AgentState N d) :=
    {z₀ : AgentState N d | ‖z₀‖ ≤ (R : ℝ) + 1 ∧
      ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
        0 < δ ∧ 0 < TStar ∧ TStar ≤ (M : ℝ) + 1 ∧
        IsAgentTrajectory K (Ioo (-δ) TStar) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
        (∃ a b : Fin N, a ≠ b ∧ zStar.1 a = zStar.1 b) ∧
        Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)}
  have hcov : {z₀ : AgentState N d |
      ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
        0 < δ ∧ 0 < TStar ∧ IsAgentTrajectory K (Ioo (-δ) TStar) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
        (∃ a b : Fin N, a ≠ b ∧ zStar.1 a = zStar.1 b) ∧
        Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)} ⊆
      ⋃ (R : ℕ) (M : ℕ), F_RM R M := by
    rintro z₀ ⟨δ, TStar, X, V, zStar, hδ, hTStar, htraj, hX0, hV0, hzC, htend⟩
    exact mem_iUnion.mpr ⟨⌈‖z₀‖⌉₊, mem_iUnion.mpr ⟨⌈TStar⌉₊,
      by linarith [Nat.le_ceil ‖z₀‖],
      δ, TStar, X, V, zStar, hδ, hTStar, by linarith [Nat.le_ceil TStar],
      htraj, hX0, hV0, hzC, htend⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun R ↦ measure_iUnion_null fun M ↦ ?_)
  set R₀ : ℝ := (R : ℝ) + 1
  set M_T : ℝ := (M : ℝ) + 1
  have hR₀ : 1 ≤ R₀ := by dsimp [R₀]; linarith [Nat.cast_nonneg (α := ℝ) R]
  have hMT : 1 ≤ M_T := by dsimp [M_T]; linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨R_max, L_lip, hR_max, hL_lip, hunif⟩ :=
    trajectory_uniform_bound_on_Ico (N := N) (d := d) K hR₀ hMT
  obtain ⟨C_col, hC_col, hcol_nbhd⟩ :=
    exists_collisionNeighborhood_volume_le_of_two_le_dim (N := N) hd2 hR_max
  let C_jac : ℝ := Real.exp (|(d : ℝ) * (N : ℝ) * gammaN K N| * M_T)
  have hC_jac_pos : 0 < C_jac := Real.exp_pos _
  let A_col : ℝ := C_jac * C_col * (L_lip * M_T) ^ 2
  let N₀ : ℕ := ⌈2 * L_lip * M_T⌉₊ + 1
  refine measure_eq_zero_of_le_div_nat volume (C := A_col) (by positivity) (N₀ := N₀)
    (Nat.succ_pos _) fun m ↦ ?_
  set n : ℕ := m + N₀
  have hn_pos : 0 < n := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ge_2LM : 2 * L_lip * M_T ≤ (n : ℝ) := by
    have hc := Nat.le_ceil (2 * L_lip * M_T)
    dsimp only [n, N₀]; push_cast; linarith
  let h_n : ℝ := M_T / (n : ℝ) ^ 3
  let r_n : ℝ := L_lip * h_n
  have hr_pos : 0 < r_n := by dsimp [r_n, h_n]; positivity
  have h2r_le1 : 2 * r_n ≤ 1 := by
    dsimp only [r_n, h_n]
    have h1 : 2 * (L_lip * (M_T / (n : ℝ) ^ 3)) = (2 * L_lip * M_T) / (n : ℝ) ^ 3 := by ring
    rw [h1, div_le_one (by positivity)]
    have hn13 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hn_ge1) (by linarith)
        _ = (n : ℝ) ^ 3 := by ring
    exact hn_ge_2LM.trans hn13
  obtain ⟨W_col, hWc_meas, hWc_cov, hWc_vol⟩ := hcol_nbhd hr_pos h2r_le1
  have hsub_slices : F_RM R M ⊆
      ⋃ j ∈ Finset.range (n ^ 3),
        (agentFlowDomain K ((j : ℝ) * h_n) ∩ agentFlowMap K ((j : ℝ) * h_n) ⁻¹' W_col) := by
    rintro z₀ ⟨hz₀_norm, δ, TStar, X, V, zStar, hδ, hTStar, hT_le, htraj, hX0, hV0, hzC, htend⟩
    obtain ⟨hnorm_Ico, hlip_Ico⟩ := hunif hδ hTStar hT_le htraj hX0 hV0 hz₀_norm
    obtain ⟨hzStar_norm, hdist_zStar⟩ :=
      reachesFuture_norm_and_dist_zStar hTStar hnorm_Ico hlip_Ico htend
    obtain ⟨j, hj_mem, hτ_nn, hτ_lt, hτ_gap⟩ :=
      exists_slice_index hTStar hT_le (by linarith) (pow_pos hn_pos 3)
    have hhn_eq : M_T / ((n ^ 3 : ℕ) : ℝ) = h_n := by push_cast; rfl
    rw [hhn_eq] at hτ_nn hτ_lt hτ_gap
    obtain ⟨hz_dom, hmap_eq⟩ := agentFlowMap_apply_of_trajectory hτ_nn (neg_lt_zero.mpr hδ)
      hτ_lt htraj hX0 hV0
    refine mem_biUnion hj_mem ⟨hz_dom, hWc_cov _ zStar hzStar_norm ?_ hzC⟩
    rw [hmap_eq]
    exact (hdist_zStar _ ⟨hτ_nn, hτ_lt⟩).trans
      (mul_le_mul_of_nonneg_left hτ_gap (by linarith))
  have hslice_vol : ∀ j ∈ Finset.range (n ^ 3),
      volume (agentFlowDomain K ((j : ℝ) * h_n) ∩ agentFlowMap K ((j : ℝ) * h_n) ⁻¹' W_col) ≤
        ENNReal.ofReal C_jac * ENNReal.ofReal (C_col * r_n ^ 2) := by
    intro j hj
    have hj_lt : j < n ^ 3 := Finset.mem_range.mp hj
    have hτ_nn : 0 ≤ (j : ℝ) * h_n := by dsimp [h_n]; positivity
    have hτ_le_MT : (j : ℝ) * h_n ≤ M_T := by
      have hj_le : (j : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hj_lt.le
      calc (j : ℝ) * (M_T / (n : ℝ) ^ 3)
          ≤ (n : ℝ) ^ 3 * (M_T / (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hj_le (by positivity)
        _ = M_T := mul_div_cancel₀ M_T (by positivity)
    have hexp_le : Real.exp ((d : ℝ) * (N : ℝ) * gammaN K N * ((j : ℝ) * h_n)) ≤ C_jac := by
      refine Real.exp_le_exp.mpr ?_
      calc (d : ℝ) * (N : ℝ) * gammaN K N * ((j : ℝ) * h_n)
          ≤ |(d : ℝ) * (N : ℝ) * gammaN K N * ((j : ℝ) * h_n)| := le_abs_self _
        _ = |(d : ℝ) * (N : ℝ) * gammaN K N| * ((j : ℝ) * h_n) := by
            rw [abs_mul, abs_of_nonneg hτ_nn]
        _ ≤ |(d : ℝ) * (N : ℝ) * gammaN K N| * M_T :=
            mul_le_mul_of_nonneg_left hτ_le_MT (abs_nonneg _)
    exact (volume_agentFlowDomain_inter_preimage_le K hτ_nn hWc_meas).trans
      (mul_le_mul (ENNReal.ofReal_le_ofReal hexp_le) hWc_vol zero_le zero_le)
  calc volume (F_RM R M)
      ≤ ∑ j ∈ Finset.range (n ^ 3),
          volume (agentFlowDomain K ((j : ℝ) * h_n) ∩
            agentFlowMap K ((j : ℝ) * h_n) ⁻¹' W_col) :=
        (measure_mono hsub_slices).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _ ∈ Finset.range (n ^ 3),
          ENNReal.ofReal C_jac * ENNReal.ofReal (C_col * r_n ^ 2) :=
        Finset.sum_le_sum hslice_vol
    _ = ENNReal.ofReal (A_col / (n : ℝ) ^ 3) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC_jac_pos.le,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; push_cast
        dsimp only [A_col, r_n, h_n]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn_ne]
    _ ≤ ENNReal.ofReal (A_col / (n : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hn13 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
          calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hn_ge1) (by linarith)
            _ = (n : ℝ) ^ 3 := by ring
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn13

/-- Pairwise spatial collisions have Lebesgue measure zero of reaching states in $d \ge 2$. -/
theorem volume_reachesCollision_eq_zero_of_two_le_dim {N d : ℕ} [NeZero N]
    (hd2 : 2 ≤ d) (K : ℝ → ℝ) :
    volume (reachesSingularSet (N := N) (d := d) K
      {z | ∃ a b : Fin N, a ≠ b ∧ z.1 a = z.1 b}) = 0 := by
  have : NeZero d := ⟨by omega⟩
  let Z_col : Set (AgentState N d) := {z | ∃ a b : Fin N, a ≠ b ∧ z.1 a = z.1 b}
  let negVelCLE : AgentState N d ≃L[ℝ] AgentState N d :=
    (ContinuousLinearEquiv.refl ℝ (AgentPos N d)).prodCongr
      (ContinuousLinearEquiv.neg ℝ : AgentPos N d ≃L[ℝ] AgentPos N d)
  have hsub : reachesSingularSet K Z_col ⊆
      {z₀ : AgentState N d |
        ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
          0 < δ ∧ 0 < TStar ∧ IsAgentTrajectory K (Ioo (-δ) TStar) X V ∧
          X 0 = z₀.1 ∧ V 0 = z₀.2 ∧ zStar ∈ Z_col ∧
          Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)} ∪
      negVelCLE '' {w₀ : AgentState N d |
        ∃ (δ TStar : ℝ) (X V : ℝ → AgentPos N d) (zStar : AgentState N d),
          0 < δ ∧ 0 < TStar ∧ IsAgentTrajectory (-K) (Ioo (-δ) TStar) X V ∧
          X 0 = w₀.1 ∧ V 0 = w₀.2 ∧ zStar ∈ Z_col ∧
          Tendsto (fun s ↦ (X s, V s)) (𝓝[<] TStar) (𝓝 zStar)} := by
    rintro z₀ ⟨_, hfut | hpast⟩
    · exact Or.inl hfut
    · obtain ⟨δ, TStar, X, V, zStar, hδ, hT_neg, htraj, hX0, hV0, hzC, htend⟩ := hpast
      exact Or.inr ⟨negVelCLE z₀, ⟨δ, -TStar, fun s ↦ X (-s), fun s ↦ -V (-s), negVelCLE zStar,
        hδ, neg_pos.mpr hT_neg, htraj.time_rev,
        by simpa [negVelCLE] using hX0, by simpa [negVelCLE] using congrArg Neg.neg hV0,
        hzC, (negVelCLE.continuous.tendsto zStar).comp
          (htend.comp (tendsto_neg_nhdsLT_to_nhdsGT TStar))⟩, by simp [negVelCLE]⟩
  refine measure_mono_null hsub
    (measure_union_null (volume_reachesCollision_future_eq_zero_of_two_le_dim hd2 K) ?_)
  have : Measure.IsAddHaarMeasure (volume : Measure (AgentState N d)) :=
    (Measure.volume_eq_prod (AgentPos N d) (AgentPos N d)).symm ▸
      Measure.prod.instIsAddHaarMeasure volume volume
  rw [Measure.addHaar_image_continuousLinearEquiv]
  simp only [Z_col, Set.mem_ofPred_eq]
  rw [volume_reachesCollision_future_eq_zero_of_two_le_dim hd2 (-K), mul_zero]

/-- **Multi-crossing Lemma 3.2 in dimension $d \ge 2$ for literal $\mathcal{S} \setminus
\mathcal{S}_r$ (``, `main.tex:868-874`)**:
when $2 \le d$, the set of initial states in $\mathcal{R} \cup \mathcal{S}_r^*$ whose trajectory
reaches literal $\mathcal{S} \setminus \mathcal{S}_r$ at any finite future or past time has
Lebesgue measure zero. -/
theorem volume_reachesIsoRankSingular_eq_zero_of_two_le_dim {N d : ℕ} [NeZero N]
    (hd2 : 2 ≤ d) (K : ℝ → ℝ) :
    volume (reachesSingularSet (N := N) (d := d) K
      {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularState z.1 z.2}) = 0 := by
  have : NeZero d := ⟨by omega⟩
  have hpoint : ∀ z : AgentState N d,
      (isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularState z.1 z.2) →
      (isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2) ∨
        (∃ a b : Fin N, a ≠ b ∧ z.1 a = z.1 b) := by
    rintro z ⟨hiso, hnot_sr⟩
    by_cases hcol : ∃ a b : Fin N, a ≠ b ∧ z.1 a = z.1 b
    · exact Or.inr hcol
    · push Not at hcol
      refine Or.inl ⟨hiso, fun hext ↦ hnot_sr ⟨hiso, fun i j k hij hik hjk hd ↦ ?_⟩⟩
      obtain ⟨hik_ne, hjk_ne, hv_ne⟩ := hext.2 i j k hij hik hjk hd
      exact ⟨hcol i j hij, hik_ne, hjk_ne, hv_ne⟩
  have hsub : reachesSingularSet (N := N) (d := d) K
        {z : AgentState N d | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularState z.1 z.2} ⊆
      reachesSingularSet (N := N) (d := d) K
        {z : AgentState N d | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2} ∪
      reachesSingularSet (N := N) (d := d) K
        {z : AgentState N d | ∃ a b : Fin N, a ≠ b ∧ z.1 a = z.1 b} := by
    rintro z₀ ⟨hz_om, (⟨δ, TStar, X, V, zStar, hδ, hT, htr, hX0, hV0, hz, htend⟩ |
      ⟨δ, TStar, X, V, zStar, hδ, hT, htr, hX0, hV0, hz, htend⟩)⟩
    · rcases hpoint zStar hz with h1 | h2
      · exact Or.inl ⟨hz_om, Or.inl ⟨δ, TStar, X, V, zStar, hδ, hT, htr, hX0, hV0, h1, htend⟩⟩
      · exact Or.inr ⟨hz_om, Or.inl ⟨δ, TStar, X, V, zStar, hδ, hT, htr, hX0, hV0, h2, htend⟩⟩
    · rcases hpoint zStar hz with h1 | h2
      · exact Or.inl ⟨hz_om, Or.inr ⟨δ, TStar, X, V, zStar, hδ, hT, htr, hX0, hV0, h1, htend⟩⟩
      · exact Or.inr ⟨hz_om, Or.inr ⟨δ, TStar, X, V, zStar, hδ, hT, htr, hX0, hV0, h2, htend⟩⟩
  exact measure_mono_null hsub (measure_union_null
    (volume_reachesIsoRankSingularExt_eq_zero K)
    (volume_reachesCollision_eq_zero_of_two_le_dim hd2 K))

/-- Initial states in $\mathcal{R}$ admitting a valid `IsAgentTrajectory` on $(-\delta, T)$
($T > 0$) with infinitely many iso-rank crossings in $[0, T)$. -/
def hasInfiniteCrossingsInFiniteTime {N d : ℕ} (K : ℝ → ℝ) :
    Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  {z₀ | isRegularAgentState z₀.1 z₀.2 ∧
    ∃ (δ T : ℝ) (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
      0 < δ ∧ 0 < T ∧ IsAgentTrajectory K (Ioo (-δ) T) X V ∧
      X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
      {t ∈ Ico 0 T | isIsoRankState (X t) (V t)}.Infinite}

/-- **Lemma 3.3 (``, `main.tex:883-909`)**:
for every $N \ge 1$, $d \ge 1$, and kernel $K$, the set of initial data $(X, V) \in \mathcal{R}$
whose trajectory intersects $\mathcal{S}$ (hence $\mathcal{S}_r^*$) infinitely many times in finite
time has Lebesgue measure zero. -/
theorem volume_infiniteCrossings_eq_zero {N d : ℕ} [NeZero N] [NeZero d] (K : ℝ → ℝ) :
    volume (hasInfiniteCrossingsInFiniteTime (N := N) (d := d) K) = 0 := by
  have hsub : hasInfiniteCrossingsInFiniteTime (N := N) (d := d) K ⊆
      reachesSingularSet (N := N) (d := d) K
        {z : AgentState N d | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2} := by
    rintro z₀ ⟨hreg₀, δ, T, X, V, hδ, hT, htraj, hX0, hV0, hinf⟩
    obtain ⟨R_max, L_lip, _, hL_lip, hunif⟩ :=
      trajectory_uniform_bound_on_Ico (N := N) (d := d) K
        (R₀ := max 1 ‖z₀‖) (M_T := max 1 T) (le_max_left _ _) (le_max_left _ _)
    obtain ⟨_, hlip⟩ := hunif hδ hT (le_max_right 1 T) htraj hX0 hV0 (le_max_right 1 ‖z₀‖)
    obtain ⟨zStar, htend⟩ :=
      exists_tendsto_nhdsLT_of_dist_le hT (by linarith : 0 ≤ L_lip) hlip
    have hnot_om : ¬ (isRegularAgentState zStar.1 zStar.2 ∨
        isIsoRankRegularStateExt zStar.1 zStar.2) := by
      intro hz_om
      obtain ⟨δ_ext, hδ_ext, X_ext, V_ext, htr_ext, hag_ext, _, _⟩ :=
        agentTrajectory_extend_right_of_tendsto (by linarith) htraj htend hz_om
      have hfin := finite_crossings_on_Icc (τ := T) (neg_lt_zero.mpr hδ)
        (lt_add_of_pos_right T hδ_ext) htr_ext
      refine hinf (hfin.subset fun t ⟨ht_Ico, ht_iso⟩ ↦ ⟨⟨ht_Ico.1, ht_Ico.2.le⟩, ?_⟩)
      obtain ⟨hXt, hVt⟩ := hag_ext t ⟨by linarith [ht_Ico.1], ht_Ico.2⟩
      rwa [hXt, hVt]
    have hiso_star : isIsoRankState zStar.1 zStar.2 :=
      Classical.not_not.mp
        (mt (isRegularAgentState_iff_not_isIsoRankState zStar.1 zStar.2).mpr
          fun hreg_s ↦ hnot_om (Or.inl hreg_s))
    exact ⟨Or.inl hreg₀, Or.inl ⟨δ, T, X, V, zStar, hδ, hT, htraj, hX0, hV0,
      ⟨hiso_star, fun hext_s ↦ hnot_om (Or.inr hext_s)⟩, htend⟩⟩
  exact measure_mono_null hsub (volume_reachesIsoRankSingularExt_eq_zero K)

/-- **Lemma 3.3 for literal $\mathcal{S}_r$ (``, `main.tex:883-888`)**:
the subset of initial data $(X, V) \in \mathcal{R}$ whose trajectory intersects literal
$\mathcal{S}_r$ infinitely many times in finite time has Lebesgue measure zero. -/
theorem volume_infiniteLiteralCrossings_eq_zero {N d : ℕ} [NeZero N] [NeZero d] (K : ℝ → ℝ) :
    volume {z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      isRegularAgentState z₀.1 z₀.2 ∧
      ∃ (δ T : ℝ) (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        0 < δ ∧ 0 < T ∧ IsAgentTrajectory K (Ioo (-δ) T) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
        {t ∈ Ico 0 T | isIsoRankRegularState (X t) (V t)}.Infinite} = 0 := by
  refine measure_mono_null (fun z₀ hz₀ ↦ ?_)
    (volume_infiniteCrossings_eq_zero (N := N) (d := d) K)
  obtain ⟨hreg₀, δ, T, X, V, hδ, hT, htraj, hX0, hV0, hinf⟩ := hz₀
  exact ⟨hreg₀, δ, T, X, V, hδ, hT, htraj, hX0, hV0,
    fun hfin ↦ hinf (hfin.subset fun t hmem ↦ ⟨hmem.1, hmem.2.1⟩)⟩

end MultiCrossingLemma32And33

section GlobalWellPosednessTheorem31

private lemma isAgentTrajectory_of_local_agree {N d : ℕ} {K : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) {X V : ℝ → AgentPos N d}
    (hloc : ∀ t ∈ U, ∃ a b : ℝ, a < t ∧ t < b ∧ Ioo a b ⊆ U ∧
      ∃ X' V' : ℝ → AgentPos N d, IsAgentTrajectory K (Ioo a b) X' V' ∧
        ∀ s ∈ Ioo a b, X s = X' s ∧ V s = V' s) :
    IsAgentTrajectory K U X V := by
  rw [isAgentTrajectory_iff, hU.interior_eq]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i t ht ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · intro t ht
    obtain ⟨a, b, hat, htb, _, X', _, htr', hag⟩ := hloc t ht
    exact (((htr'.1 i).1.continuousAt (Ioo_mem_nhds hat htb)).congr
      (Filter.Eventually.mono (Ioo_mem_nhds hat htb) fun s hs ↦
        (congrFun (hag s hs).1 i).symm)).continuousWithinAt
  · intro t ht
    obtain ⟨a, b, hat, htb, _, _, V', htr', hag⟩ := hloc t ht
    exact (((htr'.1 i).2.continuousAt (Ioo_mem_nhds hat htb)).congr
      (Filter.Eventually.mono (Ioo_mem_nhds hat htb) fun s hs ↦
        (congrFun (hag s hs).2 i).symm)).continuousWithinAt
  · obtain ⟨a, b, hat, htb, _, X', V', htr', hag⟩ := hloc t ht
    have hd := htr'.2.1 i t (by rw [interior_Ioo]; exact ⟨hat, htb⟩)
    rw [(hag t ⟨hat, htb⟩).2]
    exact hd.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds hat htb) fun s hs ↦ congrFun (hag s hs).1 i)
  · obtain ⟨a, b, hat, htb, _, X', V', htr', hag⟩ := hloc t ht
    rw [(hag t ⟨hat, htb⟩).1, (hag t ⟨hat, htb⟩).2]
    exact htr'.2.2.1 t (by rw [interior_Ioo]; exact ⟨hat, htb⟩)
  · obtain ⟨a, b, hat, htb, _, X', V', htr', hag⟩ := hloc t ht
    obtain ⟨hr, hl⟩ := htr'.2.2.2 i t (by rw [interior_Ioo]; exact ⟨hat, htb⟩)
    have hev : (fun s ↦ V s i) =ᶠ[𝓝 t] fun s ↦ V' s i :=
      Filter.Eventually.mono (Ioo_mem_nhds hat htb) fun s hs ↦ congrFun (hag s hs).2 i
    rw [(hag t ⟨hat, htb⟩).1, (hag t ⟨hat, htb⟩).2]
    exact ⟨hr.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds,
      hl.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds⟩

private lemma global_flowDomain_of_not_reaches {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    {z₀ : AgentState N d} (hreg₀ : isRegularAgentState z₀.1 z₀.2)
    (hnot_reach : z₀ ∉ reachesSingularSet K
      {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2}) :
    ∀ T : ℝ, 0 ≤ T → z₀ ∈ agentFlowDomain K T := by
  obtain ⟨δ₀, hδ₀, X_loc, V_loc, htr_loc, hXl0, hVl0, _, _⟩ :=
    exists_unique_local_agentTrajectory K (Or.inl hreg₀)
  intro T_hi hThi
  by_contra hnot_Thi
  let S_ok : Set ℝ := {t ∈ Icc 0 T_hi | z₀ ∈ agentFlowDomain K t}
  have h0_ok : (0 : ℝ) ∈ S_ok :=
    ⟨⟨le_rfl, hThi⟩, (mem_agentFlowDomain_zero (K := K) (Or.inl hreg₀)).1⟩
  have hThi_pos : 0 < T_hi := lt_of_le_of_ne hThi fun h0 ↦ hnot_Thi (h0 ▸ h0_ok.2)
  have hS_bdd : BddAbove S_ok := ⟨T_hi, fun _ ht ↦ ht.1.2⟩
  let TStar : ℝ := sSup S_ok
  have hTStar_le : TStar ≤ T_hi := csSup_le ⟨0, h0_ok⟩ fun _ ht ↦ ht.1.2
  have hTStar_pos : 0 < TStar := by
    let t₁ : ℝ := min (δ₀ / 2) T_hi
    have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ₀) hThi_pos
    have ht₁_ok : t₁ ∈ S_ok :=
      ⟨⟨ht₁_pos.le, min_le_right _ _⟩,
        (agentFlowMap_apply_of_trajectory ht₁_pos.le (neg_lt_zero.mpr hδ₀)
          (by dsimp [t₁]; linarith [min_le_left (δ₀ / 2) T_hi]) htr_loc hXl0 hVl0).1⟩
    exact ht₁_pos.trans_le (le_csSup hS_bdd ht₁_ok)
  have hIco_dom : ∀ s ∈ Ico 0 TStar, z₀ ∈ agentFlowDomain K s := by
    intro s hs
    obtain ⟨t, ht_S, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0_ok⟩ hs.2
    exact mem_agentFlowDomain_of_le hs.1 hst.le ht_S.2
  let X_lim (t : ℝ) : AgentPos N d := if t < 0 then X_loc t else (agentFlowMap K t z₀).1
  let V_lim (t : ℝ) : AgentPos N d := if t < 0 then V_loc t else (agentFlowMap K t z₀).2
  have hX_lim0 : X_lim 0 = z₀.1 := by
    simp [X_lim, (mem_agentFlowDomain_zero (K := K) (Or.inl hreg₀)).2]
  have hV_lim0 : V_lim 0 = z₀.2 := by
    simp [V_lim, (mem_agentFlowDomain_zero (K := K) (Or.inl hreg₀)).2]
  have htraj_lim : IsAgentTrajectory K (Ioo (-(δ₀ / 2)) TStar) X_lim V_lim := by
    refine isAgentTrajectory_of_local_agree isOpen_Ioo fun t ht ↦ ?_
    by_cases ht_pos : t ≤ 0
    · let r : ℝ := min (δ₀ / 2) (TStar / 2)
      have hr_pos : 0 < r := lt_min (half_pos hδ₀) (half_pos hTStar_pos)
      obtain ⟨_, δ_r, hδ_r, X_r, V_r, htr_r, hXr0, hVr0⟩ :=
        hIco_dom r ⟨hr_pos.le, (min_le_right _ _).trans_lt (half_lt_self hTStar_pos)⟩
      let η : ℝ := min (δ₀ / 2) (min δ_r r)
      have hη_pos : 0 < η := lt_min (half_pos hδ₀) (lt_min hδ_r hr_pos)
      by_cases ht_lt0 : t < 0
      · refine ⟨-(δ₀ / 2), 0, ht.1, ht_lt0, fun s hs ↦ ⟨hs.1, hs.2.trans hTStar_pos⟩,
          X_loc, V_loc, agentTrajectory_restr_Ioo (by linarith) (by linarith) htr_loc,
          fun s hs ↦ by simp [X_lim, V_lim, hs.2]⟩
      · have ht0 : t = 0 := le_antisymm ht_pos (not_lt.mp ht_lt0)
        subst ht0
        refine ⟨-η, η, neg_lt_zero.mpr hη_pos, hη_pos, fun s hs ↦
            ⟨by linarith [hs.1, min_le_left (δ₀ / 2) (min δ_r r)],
              by linarith [hs.2, (min_le_right (δ₀ / 2) (min δ_r r)).trans (min_le_right δ_r r),
                (min_le_right (δ₀ / 2) (TStar / 2))]⟩,
          X_r, V_r,
          agentTrajectory_restr_Ioo
            (by linarith [(min_le_right (δ₀ / 2) (min δ_r r)).trans (min_le_left δ_r r)])
            (by linarith [hr_pos, (min_le_right (δ₀ / 2) (min δ_r r)).trans (min_le_left δ_r r)])
            htr_r,
          fun s hs ↦ ?_⟩
        by_cases hs0 : s < 0
        · have hag := agentTrajectory_unique_on_Ioo
            (agentTrajectory_restr_Ioo (a₂ := -η) (b₂ := η)
              (by linarith [min_le_left (δ₀ / 2) (min δ_r r)])
              (by linarith [min_le_left (δ₀ / 2) (min δ_r r)]) htr_loc)
            (agentTrajectory_restr_Ioo (a₂ := -η) (b₂ := η)
              (by linarith [(min_le_right (δ₀ / 2) (min δ_r r)).trans (min_le_left δ_r r)])
              (by linarith [hr_pos,
                (min_le_right (δ₀ / 2) (min δ_r r)).trans (min_le_left δ_r r)]) htr_r)
            (t₀ := 0) ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩
            (hXl0.trans hXr0.symm) (hVl0.trans hVr0.symm) s hs
          simp [X_lim, V_lim, hs0, hag.1, hag.2]
        · have hs_nn : 0 ≤ s := not_lt.mp hs0
          have hmap := (agentFlowMap_apply_of_trajectory hs_nn (neg_lt_zero.mpr hδ_r)
            (by linarith [hs.2, (min_le_right (δ₀ / 2) (min δ_r r)).trans (min_le_right δ_r r),
              hδ_r]) htr_r hXr0 hVr0).2
          simp [X_lim, V_lim, hs0, hmap]
    · have ht_gt0 : 0 < t := not_le.mp ht_pos
      let τ : ℝ := (t + TStar) / 2
      have hτ_Ico : τ ∈ Ico 0 TStar := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith [ht.2]⟩
      obtain ⟨_, δ_τ, hδ_τ, X_τ, V_τ, htr_τ, hXτ0, hVτ0⟩ := hIco_dom τ hτ_Ico
      refine ⟨0, τ, ht_gt0, by dsimp [τ]; linarith [ht.2],
        fun s hs ↦ ⟨by linarith [hs.1, hδ₀], hs.2.trans hτ_Ico.2⟩,
        X_τ, V_τ,
        agentTrajectory_restr_Ioo (by linarith) (by linarith) htr_τ,
        fun s hs ↦ ?_⟩
      have hmap := (agentFlowMap_apply_of_trajectory hs.1.le (neg_lt_zero.mpr hδ_τ)
        (by linarith [hs.2]) htr_τ hXτ0 hVτ0).2
      simp [X_lim, V_lim, not_lt.mpr hs.1.le, hmap]
  obtain ⟨_, L_lip, _, hL_lip, hunif⟩ :=
    trajectory_uniform_bound_on_Ico (N := N) (d := d) K
      (R₀ := max 1 ‖z₀‖) (M_T := max 1 TStar) (le_max_left _ _) (le_max_left _ _)
  obtain ⟨_, hlip⟩ := hunif (half_pos hδ₀) hTStar_pos (le_max_right 1 TStar)
    htraj_lim hX_lim0 hV_lim0 (le_max_right 1 ‖z₀‖)
  obtain ⟨zStar, htend⟩ :=
    exists_tendsto_nhdsLT_of_dist_le hTStar_pos (by linarith : 0 ≤ L_lip) hlip
  by_cases hz_om : isRegularAgentState zStar.1 zStar.2 ∨ isIsoRankRegularStateExt zStar.1 zStar.2
  · obtain ⟨δ_ext, hδ_ext, X_ext, V_ext, htr_ext, hag_ext, _, _⟩ :=
      agentTrajectory_extend_right_of_tendsto (by linarith [hδ₀, hTStar_pos])
        htraj_lim htend hz_om
    have h0_ext := hag_ext 0 ⟨neg_lt_zero.mpr (half_pos hδ₀), hTStar_pos⟩
    rcases eq_or_lt_of_le hTStar_le with hT_eq | hT_lt
    · rw [hT_eq] at htr_ext
      exact hnot_Thi (agentFlowMap_apply_of_trajectory hThi (neg_lt_zero.mpr (half_pos hδ₀))
        (lt_add_of_pos_right T_hi hδ_ext) htr_ext
        (h0_ext.1.trans hX_lim0) (h0_ext.2.trans hV_lim0)).1
    · let t' : ℝ := min (TStar + δ_ext / 2) T_hi
      have ht'_gt : TStar < t' := lt_min (by linarith) hT_lt
      have ht'_lt : t' < TStar + δ_ext := (min_le_left _ _).trans_lt (by linarith)
      have ht'_ok : t' ∈ S_ok :=
        ⟨⟨(hTStar_pos.trans ht'_gt).le, min_le_right _ _⟩,
          (agentFlowMap_apply_of_trajectory (hTStar_pos.trans ht'_gt).le
            (neg_lt_zero.mpr (half_pos hδ₀)) ht'_lt htr_ext
            (h0_ext.1.trans hX_lim0) (h0_ext.2.trans hV_lim0)).1⟩
      exact not_lt_of_ge (le_csSup hS_bdd ht'_ok) ht'_gt
  · have hiso_star : isIsoRankState zStar.1 zStar.2 :=
      Classical.not_not.mp
        (mt (isRegularAgentState_iff_not_isIsoRankState zStar.1 zStar.2).mpr
          fun hreg_s ↦ hz_om (Or.inl hreg_s))
    exact hnot_reach ⟨Or.inl hreg₀, Or.inl ⟨δ₀ / 2, TStar, X_lim, V_lim, zStar,
      half_pos hδ₀, hTStar_pos, htraj_lim, hX_lim0, hV_lim0,
      ⟨hiso_star, fun hext_s ↦ hz_om (Or.inr hext_s)⟩, htend⟩⟩

private lemma exists_global_traj_of_forall_flowDomain {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    {z₀ : AgentState N d} (hreg₀ : isRegularAgentState z₀.1 z₀.2)
    (hall_dom : ∀ T : ℝ, 0 ≤ T → z₀ ∈ agentFlowDomain K T) :
    ∃ (δ₀ : ℝ) (X V : ℝ → AgentPos N d),
      0 < δ₀ ∧ IsAgentTrajectory K (Ioi (-δ₀)) X V ∧
      X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
      ContDiffOn ℝ 1 X (Ici 0) ∧ ContinuousOn V (Ici 0) ∧
      (∀ t ≥ 0, (X t, V t) = agentFlowMap K t z₀) ∧
      (∀ (a : ℝ) (X' V' : ℝ → AgentPos N d), a < 0 →
        IsAgentTrajectory K (Ioi a) X' V' → X' 0 = z₀.1 → V' 0 = z₀.2 →
        ∀ t ≥ 0, X' t = X t ∧ V' t = V t) := by
  obtain ⟨δ_l, hδ_l, X_loc, V_loc, htr_loc, hXl0, hVl0, _, _⟩ :=
    exists_unique_local_agentTrajectory K (Or.inl hreg₀)
  let δ₀ : ℝ := δ_l / 2
  have hδ₀ : 0 < δ₀ := half_pos hδ_l
  let X (t : ℝ) : AgentPos N d := if t < 0 then X_loc t else (agentFlowMap K t z₀).1
  let V (t : ℝ) : AgentPos N d := if t < 0 then V_loc t else (agentFlowMap K t z₀).2
  have hmap0 : agentFlowMap K 0 z₀ = z₀ := (mem_agentFlowDomain_zero (K := K) (Or.inl hreg₀)).2
  have hX0 : X 0 = z₀.1 := by simp [X, hmap0]
  have hV0 : V 0 = z₀.2 := by simp [V, hmap0]
  have hmap_ge0 : ∀ t ≥ 0, (X t, V t) = agentFlowMap K t z₀ := fun t ht ↦ by
    simp [X, V, not_lt.mpr ht]
  have htraj : IsAgentTrajectory K (Ioi (-δ₀)) X V := by
    refine isAgentTrajectory_of_local_agree isOpen_Ioi fun t ht ↦ ?_
    by_cases ht_lt0 : t < 0
    · refine ⟨-δ₀, 0, ht, ht_lt0, fun s hs ↦ hs.1, X_loc, V_loc,
        agentTrajectory_restr_Ioo (by dsimp [δ₀]; linarith) (by linarith) htr_loc,
        fun s hs ↦ by simp [X, V, hs.2]⟩
    · have ht_nn : 0 ≤ t := not_lt.mp ht_lt0
      obtain ⟨_, δ_t, hδ_t, X_t, V_t, htr_t, hXt0, hVt0⟩ :=
        hall_dom (t + 1) (by linarith)
      let η : ℝ := min δ₀ δ_t
      have hη : 0 < η := lt_min hδ₀ hδ_t
      have hδ₀_def : δ₀ = δ_l / 2 := rfl
      refine ⟨-η, t + 1, by linarith, by linarith,
        fun s hs ↦ show -δ₀ < s by linarith [hs.1, min_le_left δ₀ δ_t],
        X_t, V_t,
        agentTrajectory_restr_Ioo (by linarith [min_le_right δ₀ δ_t])
          (by linarith) htr_t,
        fun s hs ↦ ?_⟩
      by_cases hs0 : s < 0
      · have hag := agentTrajectory_unique_on_Ioo
          (agentTrajectory_restr_Ioo (a₂ := -η) (b₂ := η)
            (by linarith [hδ₀_def, min_le_left δ₀ δ_t])
            (by linarith [hδ₀_def, min_le_left δ₀ δ_t]) htr_loc)
          (agentTrajectory_restr_Ioo (a₂ := -η) (b₂ := η)
            (by linarith [min_le_right δ₀ δ_t])
            (by linarith [ht_nn, min_le_right δ₀ δ_t]) htr_t)
          (t₀ := 0) ⟨neg_lt_zero.mpr hη, hη⟩
          (hXl0.trans hXt0.symm) (hVl0.trans hVt0.symm)
          s ⟨hs.1, hs0.trans hη⟩
        simp [X, V, hs0, hag.1, hag.2]
      · have hs_nn : 0 ≤ s := not_lt.mp hs0
        have hmap := (agentFlowMap_apply_of_trajectory hs_nn (neg_lt_zero.mpr hδ_t)
          (by linarith [hs.2]) htr_t hXt0 hVt0).2
        simp [X, V, hs0, hmap]
  have hsub_Ici : Ici (0 : ℝ) ⊆ Ioi (-δ₀) := fun t (ht : 0 ≤ t) ↦
    (neg_lt_zero.mpr hδ₀).trans_le ht
  have hV_cont : ContinuousOn V (Ici 0) :=
    continuousOn_pi.mpr fun i ↦ (htraj.1 i).2.mono hsub_Ici
  have hX_c1 : ContDiffOn ℝ 1 X (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    have hd_all : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (V t) (Ici 0) t := fun t ht ↦
      (hasDerivAt_pi.mpr fun i ↦
        htraj.2.1 i t (by rw [isOpen_Ioi.interior_eq]; exact hsub_Ici ht)).hasDerivWithinAt
    refine ⟨fun t ht ↦ (hd_all t ht).differentiableWithinAt, ?_⟩
    exact hV_cont.congr fun t ht ↦ (hd_all t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨δ₀, X, V, hδ₀, htraj, hX0, hV0, hX_c1, hV_cont, hmap_ge0,
    fun a X' V' ha htr' hX'0 hV'0 t ht ↦ ?_⟩
  let a_m : ℝ := max a (-δ₀)
  have ham_lt : a_m < 0 := max_lt ha (neg_lt_zero.mpr hδ₀)
  have htr1 : IsAgentTrajectory K (Ioo a_m (t + 1)) X' V' := by
    rw [isAgentTrajectory_iff, interior_Ioo]
    have hsub' : Ioo a_m (t + 1) ⊆ Ioi a := fun s hs ↦ (le_max_left a (-δ₀)).trans_lt hs.1
    have hsub_int : Ioo a_m (t + 1) ⊆ interior (Ioi a) := by
      rw [isOpen_Ioi.interior_eq]; exact hsub'
    exact ⟨fun i ↦ ⟨(htr'.1 i).1.mono hsub', (htr'.1 i).2.mono hsub'⟩,
      fun i s hs ↦ htr'.2.1 i s (hsub_int hs),
      fun s hs ↦ htr'.2.2.1 s (hsub_int hs),
      fun i s hs ↦ htr'.2.2.2 i s (hsub_int hs)⟩
  have htr2 : IsAgentTrajectory K (Ioo a_m (t + 1)) X V := by
    rw [isAgentTrajectory_iff, interior_Ioo]
    have hsub' : Ioo a_m (t + 1) ⊆ Ioi (-δ₀) := fun s hs ↦ (le_max_right a (-δ₀)).trans_lt hs.1
    have hsub_int : Ioo a_m (t + 1) ⊆ interior (Ioi (-δ₀)) := by
      rw [isOpen_Ioi.interior_eq]; exact hsub'
    exact ⟨fun i ↦ ⟨(htraj.1 i).1.mono hsub', (htraj.1 i).2.mono hsub'⟩,
      fun i s hs ↦ htraj.2.1 i s (hsub_int hs),
      fun s hs ↦ htraj.2.2.1 s (hsub_int hs),
      fun i s hs ↦ htraj.2.2.2 i s (hsub_int hs)⟩
  exact agentTrajectory_unique_on_Ioo htr1 htr2 (t₀ := 0) ⟨ham_lt, by linarith⟩
    (hX'0.trans hX0.symm) (hV'0.trans hV0.symm) t ⟨ham_lt.trans_le ht, by linarith⟩

/-- **Theorem 3.1 (``, `main.tex:913-936`) in all dimensions $d \ge 1$**:
under `StandingKernelAssumptions K L_K γ`, for Lebesgue-almost-every initial state
$z_0 = (X_0, V_0) \in \mathbb{R}^{Nd} \times \mathbb{R}^{Nd}$, there exist $\delta_0 > 0$ and a
unique global trajectory $(X, V)$ on $(-\delta_0, \infty)$ (remaining in $\mathcal{R} \cup
\mathcal{S}_r^*$) with $X(0) = X_0$, $V(0) = V_0$, $X \in C^1([0, \infty))$, $V \in C([0,
\infty))$, and satisfying the support, velocity, and Lipschitz bounds of Theorem 3.1. -/
theorem exists_ae_global_agentTrajectory {N d : ℕ} [NeZero N] [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ) :
    ∀ᵐ z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) ∂volume,
      ∃ (δ₀ : ℝ) (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        0 < δ₀ ∧ IsAgentTrajectory K (Ioi (-δ₀)) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
        ContDiffOn ℝ 1 X (Ici 0) ∧ ContinuousOn V (Ici 0) ∧
        (∀ (a : ℝ) (X' V' : ℝ → Fin N → EuclideanSpace ℝ (Fin d)), a < 0 →
          IsAgentTrajectory K (Ioi a) X' V' → X' 0 = z₀.1 → V' 0 = z₀.2 →
          ∀ t ≥ 0, X' t = X t ∧ V' t = V t) ∧
        (∀ Rx Rv : ℝ, (∀ i, ‖z₀.1 i‖ ≤ Rx) → (∀ i, ‖z₀.2 i‖ ≤ Rv) →
          (∀ t ≥ 0, ∀ i, ‖X t i‖ ≤ Rx + t * Rv ∧ ‖V t i‖ ≤ Rv) ∧
          (∀ i, LipschitzOnWith (Real.toNNReal (2 * Rv * K 0)) (fun t ↦ V t i) (Ici 0))) := by
  let E_bad : Set (AgentState N d) :=
    {z₀ | isIsoRankState z₀.1 z₀.2} ∪
    reachesSingularSet K {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2}
  have hE_null : volume E_bad = 0 :=
    measure_union_null volume_isIsoRankState_eq_zero
      (volume_reachesIsoRankSingularExt_eq_zero K)
  rw [ae_iff]
  refine measure_mono_null (fun z₀ hnot_ex ↦ ?_) hE_null
  by_contra hz_not_bad
  have hreg₀ : isRegularAgentState z₀.1 z₀.2 :=
    (isRegularAgentState_iff_not_isIsoRankState z₀.1 z₀.2).mpr
      fun hiso ↦ hz_not_bad (Or.inl hiso)
  have hnot_reach : z₀ ∉ reachesSingularSet K
      {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2} :=
    fun hr ↦ hz_not_bad (Or.inr hr)
  obtain ⟨δ₀, X, V, hδ₀, htraj, hX0, hV0, hXc1, hVcont, _, huniq⟩ :=
    exists_global_traj_of_forall_flowDomain K hreg₀
      (global_flowDomain_of_not_reaches K hreg₀ hnot_reach)
  refine hnot_ex ⟨δ₀, X, V, hδ₀, htraj, hX0, hV0, hXc1, hVcont, huniq,
    fun Rx Rv hRx hRv ↦ ⟨fun t ht i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hsub_t : Icc 0 t ⊆ Ioi (-δ₀) := fun s hs ↦ (neg_lt_zero.mpr hδ₀).trans_le hs.1
    exact ⟨norm_agentPos_le_of_isAgentTrajectory hK htraj hsub_t
        (fun j ↦ hX0.symm ▸ hRx j) (fun j ↦ hV0.symm ▸ hRv j) ⟨ht, le_rfl⟩ i,
      norm_agentVel_le_of_isAgentTrajectory hK htraj hsub_t
        (fun j ↦ hV0.symm ▸ hRv j) ⟨ht, le_rfl⟩ i⟩
  · refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    let T : ℝ := max t₁ t₂
    have hT : 0 ≤ T := ht₁.trans (le_max_left t₁ t₂)
    have hsub_T : Icc 0 T ⊆ Ioi (-δ₀) := fun s hs ↦ (neg_lt_zero.mpr hδ₀).trans_le hs.1
    exact (lipschitzOnWith_agentVel_of_isAgentTrajectory hK htraj hT hsub_T
      (fun j ↦ hV0.symm ▸ hRv j) i).dist_le_mul t₁ ⟨ht₁, le_max_left t₁ t₂⟩
      t₂ ⟨ht₂, le_max_right t₁ t₂⟩

/-- **Theorem 3.1 (``, `main.tex:913-936`) in dimension $d \ge 2$ with literal
$\mathcal{R} \cup \mathcal{S}_r$ and zero pairwise collisions**:
when $2 \le d$, for Lebesgue-almost-every initial state $z_0 \in \mathbb{R}^{Nd} \times
\mathbb{R}^{Nd}$, the unique global trajectory additionally stays strictly inside literal
$\mathcal{R} \cup \mathcal{S}_r$ and avoids all pairwise spatial collisions for all $t \ge 0$. -/
theorem exists_ae_global_agentTrajectory_of_two_le_dim {N d : ℕ} [NeZero N]
    (hd2 : 2 ≤ d) {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ}
    (hK : StandingKernelAssumptions K L_K γ) :
    ∀ᵐ z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) ∂volume,
      ∃ (δ₀ : ℝ) (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        0 < δ₀ ∧ IsAgentTrajectory K (Ioi (-δ₀)) X V ∧
        X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
        ContDiffOn ℝ 1 X (Ici 0) ∧ ContinuousOn V (Ici 0) ∧
        (∀ t ≥ 0, (isRegularAgentState (X t) (V t) ∨ isIsoRankRegularState (X t) (V t)) ∧
          ∀ a b : Fin N, a ≠ b → X t a ≠ X t b) ∧
        (∀ (a : ℝ) (X' V' : ℝ → Fin N → EuclideanSpace ℝ (Fin d)), a < 0 →
          IsAgentTrajectory K (Ioi a) X' V' → X' 0 = z₀.1 → V' 0 = z₀.2 →
          ∀ t ≥ 0, X' t = X t ∧ V' t = V t) ∧
        (∀ Rx Rv : ℝ, (∀ i, ‖z₀.1 i‖ ≤ Rx) → (∀ i, ‖z₀.2 i‖ ≤ Rv) →
          (∀ t ≥ 0, ∀ i, ‖X t i‖ ≤ Rx + t * Rv ∧ ‖V t i‖ ≤ Rv) ∧
          (∀ i, LipschitzOnWith (Real.toNNReal (2 * Rv * K 0)) (fun t ↦ V t i) (Ici 0))) := by
  have : NeZero d := ⟨by omega⟩
  have hpair_null : volume {z₀ : AgentState N d | ∃ a b : Fin N, a ≠ b ∧ z₀.1 a = z₀.1 b} = 0 := by
    let Pairs : Set (AgentState N d) :=
      ⋃ (a : Fin N) (b : Fin N), if a ≠ b then {z₀ | z₀.1 a = z₀.1 b} else ∅
    have hsub : {z₀ : AgentState N d | ∃ a b : Fin N, a ≠ b ∧ z₀.1 a = z₀.1 b} ⊆ Pairs := by
      rintro z₀ ⟨a, b, hab, heq⟩
      exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, by simp [hab, heq]⟩⟩
    refine measure_mono_null hsub
      (measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦ ?_)
    split_ifs with hab
    · let L_ab : AgentState N d →L[ℝ] Space d :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space d) a) -
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space d) b)).comp
          (ContinuousLinearMap.fst ℝ (AgentPos N d) (AgentPos N d))
      have hker : {z₀ : AgentState N d | z₀.1 a = z₀.1 b} =
          (LinearMap.ker L_ab.toLinearMap : Set _) := by
        ext z₀; simp [L_ab, sub_eq_zero]
      rw [hker]
      have : Measure.IsAddHaarMeasure (volume : Measure (AgentState N d)) :=
        (Measure.volume_eq_prod (AgentPos N d) (AgentPos N d)).symm ▸
          Measure.prod.instIsAddHaarMeasure volume volume
      refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
      let v : Space d := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
      have hv_ne : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
        simpa [v] using congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩)
      let z_test : AgentState N d := (fun m ↦ if m = a then v else 0, 0)
      have hz_mem : z_test ∈ LinearMap.ker L_ab.toLinearMap := htop.symm ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hz_mem
      change z_test.1 a - z_test.1 b = 0 at hz_mem
      have hb_ne : b ≠ a := Ne.symm hab
      simp only [z_test, ↓reduceIte, hb_ne] at hz_mem
      rw [sub_zero] at hz_mem
      exact hv_ne hz_mem
    · simp
  let E_bad2 : Set (AgentState N d) :=
    {z₀ | isIsoRankState z₀.1 z₀.2} ∪
    {z₀ | ∃ a b : Fin N, a ≠ b ∧ z₀.1 a = z₀.1 b} ∪
    reachesSingularSet (N := N) (d := d) K
      {z : AgentState N d | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularState z.1 z.2} ∪
    reachesSingularSet (N := N) (d := d) K
      {z : AgentState N d | ∃ a b : Fin N, a ≠ b ∧ z.1 a = z.1 b}
  have hE2_null : volume E_bad2 = 0 :=
    measure_union_null
      (measure_union_null
        (measure_union_null volume_isIsoRankState_eq_zero hpair_null)
        (volume_reachesIsoRankSingular_eq_zero_of_two_le_dim hd2 K))
      (volume_reachesCollision_eq_zero_of_two_le_dim hd2 K)
  filter_upwards [exists_ae_global_agentTrajectory (N := N) (d := d) hK,
    compl_mem_ae_iff.mpr hE2_null] with z₀ ⟨δ₀, X, V, hδ₀, htraj, hX0, hV0, hXc1, hVcont,
      huniq, hapriori⟩ hz_good
  refine ⟨δ₀, X, V, hδ₀, htraj, hX0, hV0, hXc1, hVcont, fun t ht ↦ ?_, huniq, hapriori⟩
  have hreg₀ : isRegularAgentState z₀.1 z₀.2 :=
    (isRegularAgentState_iff_not_isIsoRankState z₀.1 z₀.2).mpr
      fun hiso ↦ hz_good (Or.inl (Or.inl (Or.inl hiso)))
  have hnocol : ∀ a b : Fin N, a ≠ b → X t a ≠ X t b := by
    intro a b hab heq_ab
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hz_good (Or.inl (Or.inl (Or.inr ⟨a, b, hab, by simpa [hX0] using heq_ab⟩)))
    · have htr_t : IsAgentTrajectory K (Ioo (-δ₀) t) X V := by
        rw [isAgentTrajectory_iff, interior_Ioo]
        have hsub' : Ioo (-δ₀) t ⊆ Ioi (-δ₀) := fun s hs ↦ hs.1
        have hsub_int : Ioo (-δ₀) t ⊆ interior (Ioi (-δ₀)) := by
          rw [isOpen_Ioi.interior_eq]; exact hsub'
        exact ⟨fun i ↦ ⟨(htraj.1 i).1.mono hsub', (htraj.1 i).2.mono hsub'⟩,
          fun i s hs ↦ htraj.2.1 i s (hsub_int hs),
          fun s hs ↦ htraj.2.2.1 s (hsub_int hs),
          fun i s hs ↦ htraj.2.2.2 i s (hsub_int hs)⟩
      have hcont_t : ContinuousAt (fun s ↦ (X s, V s)) t :=
        ((continuousOn_pi.mpr fun i ↦ (htraj.1 i).1).prodMk
          (continuousOn_pi.mpr fun i ↦ (htraj.1 i).2)).continuousAt
          (Ioi_mem_nhds ((neg_lt_zero.mpr hδ₀).trans ht_pos))
      exact hz_good (Or.inr ⟨Or.inl hreg₀, Or.inl ⟨δ₀, t, X, V, (X t, V t),
        hδ₀, ht_pos, htr_t, hX0, hV0, ⟨a, b, hab, heq_ab⟩,
        hcont_t.tendsto.mono_left nhdsWithin_le_nhds⟩⟩)
  refine ⟨?_, hnocol⟩
  have hom_t := htraj.2.2.1 t (by
    rw [isOpen_Ioi.interior_eq]; exact (neg_lt_zero.mpr hδ₀).trans_le ht)
  rcases hom_t with hreg_t | hext_t
  · exact Or.inl hreg_t
  · refine Or.inr ⟨hext_t.1, fun i j k hij hik hjk hd ↦ ?_⟩
    obtain ⟨hik_ne, hjk_ne, hv_ne⟩ := hext_t.2 i j k hij hik hjk hd
    exact ⟨hnocol i j hij, hik_ne, hjk_ne, hv_ne⟩

/-- **Joint non-vacuity witness for Theorem 3.1 (`exists_ae_global_agentTrajectory`)**:
for every $N \ge 1$ and $d \ge 1$, the smooth kernel `erratumKernel` ($K(z) = 2 - z / 10$) admits a
non-stationary initial configuration $(X_0, V_0)$ in the unit phase-space ball with a unique global
$C^1 \times C^0$ agent trajectory satisfying all conclusions of Theorem 3.1. -/
theorem exists_global_agentTrajectory_witness (N d : ℕ) [NeZero N] [NeZero d] :
    ∃ (z₀ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
      (δ₀ : ℝ) (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
      z₀.2 ≠ 0 ∧ (∀ i, ‖z₀.1 i‖ ≤ 1) ∧ (∀ i, ‖z₀.2 i‖ ≤ 1) ∧
      0 < δ₀ ∧ IsAgentTrajectory erratumKernel (Ioi (-δ₀)) X V ∧
      X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
      ContDiffOn ℝ 1 X (Ici 0) ∧ ContinuousOn V (Ici 0) ∧
      (∀ t ≥ 0, ∀ i, ‖X t i‖ ≤ 1 + t * 1 ∧ ‖V t i‖ ≤ 1) ∧
      (∀ i, LipschitzOnWith (Real.toNNReal (2 * 1 * erratumKernel 0))
        (fun t ↦ V t i) (Ici 0)) := by
  have hae :=
    exists_ae_global_agentTrajectory (N := N) (d := d) standingKernelAssumptions_erratumKernel
  let U_open : Set (AgentState N d) :=
    Metric.ball 0 1 ∩ (Prod.snd ⁻¹' ({0} : Set (AgentPos N d))ᶜ)
  have hU_open : IsOpen U_open :=
    Metric.isOpen_ball.inter (isOpen_compl_singleton.preimage continuous_snd)
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let w_raw : Space d := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hw_ne : w_raw ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
    simpa [w_raw] using congrFun (congrArg WithLp.ofLp h0) i₀)
  have hw_pos : 0 < ‖w_raw‖ := norm_pos_iff.mpr hw_ne
  let v₀ : Space d := (2 * ‖w_raw‖)⁻¹ • w_raw
  have hv₀_norm : ‖v₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hw_pos.ne']
  let z_w : AgentState N d := (0, fun _ ↦ v₀)
  have hzw_U : z_w ∈ U_open := by
    refine ⟨Metric.mem_ball.mpr ?_, fun h0 ↦ ?_⟩
    · rw [dist_zero_right, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
        fun _ ↦ hv₀_norm.le).trans_lt (by norm_num)
    · have h1 : (fun _ : Fin N ↦ v₀) ⟨0, NeZero.pos N⟩ = 0 :=
        congrFun (Set.mem_singleton_iff.mp h0) ⟨0, NeZero.pos N⟩
      have hn : ‖v₀‖ = 0 := by dsimp at h1; rw [h1, norm_zero]
      linarith [hv₀_norm]
  have : Measure.IsAddHaarMeasure (volume : Measure (AgentState N d)) :=
    (Measure.volume_eq_prod (AgentPos N d) (AgentPos N d)).symm ▸
      Measure.prod.instIsAddHaarMeasure volume volume
  have hU_pos : 0 < volume U_open := hU_open.measure_pos volume ⟨z_w, hzw_U⟩
  have hex : ∃ z₀ ∈ U_open, ∃ (δ₀ : ℝ) (X V : ℝ → AgentPos N d),
      0 < δ₀ ∧ IsAgentTrajectory erratumKernel (Ioi (-δ₀)) X V ∧
      X 0 = z₀.1 ∧ V 0 = z₀.2 ∧ ContDiffOn ℝ 1 X (Ici 0) ∧ ContinuousOn V (Ici 0) ∧
      (∀ (a : ℝ) (X' V' : ℝ → AgentPos N d), a < 0 →
        IsAgentTrajectory erratumKernel (Ioi a) X' V' → X' 0 = z₀.1 → V' 0 = z₀.2 →
        ∀ t ≥ 0, X' t = X t ∧ V' t = V t) ∧
      (∀ Rx Rv : ℝ, (∀ i, ‖z₀.1 i‖ ≤ Rx) → (∀ i, ‖z₀.2 i‖ ≤ Rv) →
        (∀ t ≥ 0, ∀ i, ‖X t i‖ ≤ Rx + t * Rv ∧ ‖V t i‖ ≤ Rv) ∧
        (∀ i, LipschitzOnWith (Real.toNNReal (2 * Rv * erratumKernel 0))
          (fun t ↦ V t i) (Ici 0))) := by
    by_contra hnone
    refine hU_pos.ne' (measure_mono_null ?_ (ae_iff.mp hae))
    intro z hz hP
    exact hnone ⟨z, hz, hP⟩
  obtain ⟨z₀, hz₀_U, δ₀, X, V, hδ₀, htraj, hX0, hV0, hXc1, hVcont, _, hapriori⟩ := hex
  have hzn : ‖z₀‖ ≤ 1 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hz₀_U.1).le
  have hz₀_X : ∀ i, ‖z₀.1 i‖ ≤ 1 := fun i ↦
    (norm_le_pi_norm z₀.1 i).trans ((le_max_left ‖z₀.1‖ ‖z₀.2‖).trans hzn)
  have hz₀_V : ∀ i, ‖z₀.2 i‖ ≤ 1 := fun i ↦
    (norm_le_pi_norm z₀.2 i).trans ((le_max_right ‖z₀.1‖ ‖z₀.2‖).trans hzn)
  obtain ⟨hbds, hlip⟩ := hapriori 1 1 hz₀_X hz₀_V
  exact ⟨z₀, δ₀, X, V, hz₀_U.2, hz₀_X, hz₀_V, hδ₀, htraj, hX0, hV0, hXc1, hVcont, hbds, hlip⟩

end GlobalWellPosednessTheorem31

end Papers.arxiv_2110_08099
end
