module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philip Trautmann and Daniel Walter,
"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$",
arXiv:2106.00633 (arXiv:2106.00633v1), https://arxiv.org/abs/2106.00633.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_00633.IterateEstimates

/-!
# Linear Convergence of Iterates in the Strict BV Topology

Formalizes the concluding estimates of Section 5.2 and the Section 5.2
overview theorem (Theorem 14) of Trautmann–Walter:

- Joint residual bound for constant offset and lumped jump weights (Proposition 26)
  in `constOffset_and_weight_le_sqrt_auxResidual`, plus the unscaled $L^1$ iterate error bound
  (Lemma 25) in `toL1_sub_norm_le_unscaled`.
- Linear convergence of iterates in the strict BV metric (Theorem 27, eq. (5.16)) in
  `strictDist_iterates_le_linear`, and the Section 5.2 overview theorem (Theorem 14)
  `primalResidual_add_strictDist_le_linear` / `pdaj_finite_termination_or_linear_convergence`.

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 5.2, lines 996–1002 and 1306–1385):

- Proposition 26 — `constOffset_and_weight_le_sqrt_auxResidual`.
- Lemma 25 (unscaled RHS under Section 5.2 assumptions) —
  `toL1_sub_norm_le_unscaled`.
- Theorem 27, eq. (5.16) — `strictDist_iterates_le_linear`.
- Theorem 14 (lines 996–1002) — `primalResidual_add_strictDist_le_linear`,
  `pdaj_finite_termination_or_linear_convergence`.

Notation note: lines 1335 and 1341 print `\mu^k_i` for `\mu^k_j` and line 1339 prints
`K(u_k - \bar{u})` for `K(\tilde{u}_k - \bar{u})`. See `Papers/arxiv_2106_00633/README.md`
(Formalization Note #4) for the repair to line 1349 in Proposition 26 and the counterexample
`prop_convofjumpheights_step_false` in `ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Constant-offset and lumped-weight convergence (`prop:convofjumpheights`) -/

section WeightAndOffsetConvergence

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

private lemma toL1_sum' {ι : Type*} (s : Finset ι) (u : ι → BVSpace T d) :
    (∑ i ∈ s, u i).toL1 = ∑ i ∈ s, (u i).toL1 := by
  simp_rw [← VectorIntervalBV.toL1CLM_apply]
  exact map_sum VectorIntervalBV.toL1CLM u s

private lemma norm_toL1_uTilde_sub_iterate_le (hT : 0 < T) (A_k : ActiveSet T d)
    (c_k : EuclideanSpace ℝ (Fin d)) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (vBar : Fin N → EuclideanSpace ℝ (Fin d))
    (huniv : (Finset.univ : Finset (Fin A_k.size)) =
      Finset.univ.biUnion (localActiveIdx A_k tBar R))
    (hdisj : Pairwise fun i₁ i₂ : Fin N ↦
      Disjoint (localActiveIdx A_k tBar R i₁) (localActiveIdx A_k tBar R i₂)) :
    ‖((VectorIntervalBV.constBV 0 T (activeConstOffset T A_k c_k) +
        ∑ i : Fin N, localizedWeight A_k tBar R i •
          VectorIntervalBV.jumpIndicator hT (tBar i).2 (vBar i)) -
      A_k.iterate hT c_k).toL1‖ ≤
      max 1 T * ∑ i : Fin N, ∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j *
        (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| + ‖(A_k.jump j).dir - vBar i‖) := by
  have hu_k_eq : A_k.iterate hT c_k = VectorIntervalBV.constBV 0 T (activeConstOffset T A_k c_k) +
      ∑ i : Fin N, ∑ j ∈ localActiveIdx A_k tBar R i,
        A_k.weight j • VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2
          (A_k.jump j).dir := by
    rw [iterate_eq_constBV_add_sum_jumpIndicator]
    congr 1
    exact sum_over_active_eq_sum_localActiveIdx huniv hdisj _
  have huTilde_sub_eq :
      (VectorIntervalBV.constBV 0 T (activeConstOffset T A_k c_k) +
        ∑ i : Fin N, localizedWeight A_k tBar R i •
          VectorIntervalBV.jumpIndicator hT (tBar i).2 (vBar i)) - A_k.iterate hT c_k =
      ∑ i : Fin N, ∑ j ∈ localActiveIdx A_k tBar R i,
        A_k.weight j •
          (VectorIntervalBV.jumpIndicator hT (tBar i).2 (vBar i) -
           VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir) := by
    have h_each : ∀ i : Fin N,
        localizedWeight A_k tBar R i • VectorIntervalBV.jumpIndicator hT (tBar i).2 (vBar i) -
          ∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j •
            VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir =
        ∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j •
          (VectorIntervalBV.jumpIndicator hT (tBar i).2 (vBar i) -
           VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir) := fun i ↦ by
      rw [localizedWeight_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    conv_lhs => arg 2; rw [hu_k_eq]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ h_each i
  rw [huTilde_sub_eq, toL1_sum']
  calc ‖∑ i : Fin N, (∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j •
            (VectorIntervalBV.jumpIndicator hT (tBar i).2 (vBar i) -
             VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir)).toL1‖
      ≤ ∑ i : Fin N, ‖(∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j •
            (VectorIntervalBV.jumpIndicator hT (tBar i).2 (vBar i) -
             VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir)).toL1‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j ∈ localActiveIdx A_k tBar R i,
          A_k.weight j *
            ‖(VectorIntervalBV.jumpIndicator hT ((A_k.jump j).pos).2 (A_k.jump j).dir).toL1 -
             (VectorIntervalBV.jumpIndicator hT (tBar i).2 (vBar i)).toL1‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [toL1_sum']
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [VectorIntervalBV.toL1_smul, norm_smul, Real.norm_of_nonneg (A_k.weight_pos j).le,
            VectorIntervalBV.toL1_sub, norm_sub_rev]
    _ ≤ ∑ i : Fin N, ∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j * (max 1 T *
          (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| + ‖(A_k.jump j).dir - vBar i‖)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (A_k.weight_pos j).le
          have h_ind := VectorIntervalBV.toL1_norm_jumpIndicator_sub hT
            ((A_k.jump j).pos).2 (tBar i).2 (A_k.jump j).dir (vBar i)
          rw [(A_k.jump j).dir_norm, mul_one, sub_zero] at h_ind
          have h1' : |((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| ≤
              max 1 T * |((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| :=
            le_mul_of_one_le_left (abs_nonneg _) (le_max_left 1 T)
          have h2' : T * ‖(A_k.jump j).dir - vBar i‖ ≤ max 1 T * ‖(A_k.jump j).dir - vBar i‖ :=
            mul_le_mul_of_nonneg_right (le_max_right 1 T) (norm_nonneg _)
          linarith
    _ = max 1 T * ∑ i : Fin N, ∑ j ∈ localActiveIdx A_k tBar R i, A_k.weight j *
          (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| + ‖(A_k.jump j).dir - vBar i‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quantitative convergence of constant offsets and lumped jump weights: for all sufficiently large
`k`,
$$\lVert C^k - \bar{C} \rVert + \sum_{i=1}^N \Bigl| \sum_{j \in A^i_k} \mu^k_j - \bar{\mu}_i
\Bigr| \le c_1 \sqrt{\widehat{r}_j(u_k)}.$$ -/
theorem constOffset_and_weight_le_sqrt_auxResidual {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N_set : Set Y} {γ₀ : ℝ} (hA2 : IsLocallyStronglyConvexAt F (obsOp hT K uBar) N_set γ₀)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ c₁ > 0, ∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k →
      ‖activeConstOffset T (A k) (c k) - optConstOffset T uBar tBar‖ +
          ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| ≤
        c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
  obtain ⟨_, _, _, hK_inf⟩ :=
    (nondegenerateSourceAssump2_iff hT K F β uBar tBar R θ₀ K_adj_inf).mp h2
  obtain ⟨_, _, _, hu_eq⟩ := coroll_uniqueness_decomp hβ hF_strict.convexOn hF_diff huBar h1
  obtain ⟨cK, hcK_pos, hcK⟩ := h1.exists_cK_le_norm_khatOp hβ.ne'
  obtain ⟨K_st, _, hK_st⟩ := obsOp_and_dualCurveC0_le_sqrt_primalResidual hT hβ K hF_strict
    hF_diff h_unbdd hL huBar hA2 hseq
  obtain ⟨K_part, _, hK_part⟩ := eventually_localActiveIdx_biUnion hβ hF_strict hF_diff
    h_unbdd hL huBar hIsol hseq
  obtain ⟨c_q, hc_q_pos, K_q, _, hK_q⟩ := localized_jump_dist_le_sqrt_auxResidual hβ hF_strict
    hF_diff h_unbdd hL huBar h1 hIsol h2 hseq
  let C_st : ℝ := (1 + 2 * Real.sqrt T * ‖K.adjoint‖ * L) / Real.sqrt γ₀
  let c₁ : ℝ := cK * (C_st + ‖K_adj_inf‖ * (max 1 T * c_q)) + 1
  obtain ⟨_, hγ₀_pos, _⟩ := (isLocallyStronglyConvexAt_iff F (obsOp hT K uBar) N_set γ₀).mp hA2
  obtain ⟨hL_pos, _⟩ := (hasLipschitzGrad_iff F L).mp hL
  have hC_st_nn : 0 ≤ C_st := by positivity
  have hc₁_pos : 0 < c₁ := by positivity
  let K₀ : ℕ := max (max K_st K_part) (max K_q 1)
  have hK₀_ge : 1 ≤ K₀ := (le_max_right K_q 1).trans (le_max_right _ _)
  refine ⟨c₁, hc₁_pos, K₀, hK₀_ge, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hK₀_ge.trans hk
  obtain ⟨huniv, hdisj⟩ := hK_part k ((le_max_right K_st K_part).trans ((le_max_left _ _).trans hk))
  let u_k := (A k).iterate hT (c k)
  let C_k := activeConstOffset T (A k) (c k)
  let CBar := optConstOffset T uBar tBar
  let uTilde : BVSpace T d := VectorIntervalBV.constBV 0 T C_k +
    ∑ i : Fin N, localizedWeight (A k) tBar R i •
      VectorIntervalBV.jumpIndicator hT (tBar i).2 (optJumpDir hT K F β uBar tBar i)
  have hkhat_eq : khatOp hT K β uBar F tBar
      (fun i ↦ localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i, C_k - CBar) =
      obsOp hT K (uTilde - uBar) := by
    rw [khatOp_apply]
    congr 1
    conv_rhs => arg 2; rw [hu_eq]
    dsimp only [uTilde]
    rw [VectorIntervalBV.constBV_sub]
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    abel
  have hkhat_bd := hcK (fun i ↦ localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i)
    (C_k - CBar)
  rw [hkhat_eq] at hkhat_bd
  have h_y_k : ‖obsOp hT K (u_k - uBar)‖ ≤ C_st * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
    have hst := hK_st k hk1 ((le_max_left K_st K_part).trans ((le_max_left _ _).trans hk))
    dsimp only at hst
    have h_res_le : Real.sqrt (primalResidual hT K F β u_k) ≤
        Real.sqrt (auxResidual hT K F β (A k) (c k)) :=
      Real.sqrt_le_sqrt (primalResidual_le_auxResidual hT K F hβ.le (A k) (c k))
    have hy : ‖obsOp hT K u_k - obsOp hT K uBar‖ ≤
        C_st * Real.sqrt (primalResidual hT K F β u_k) := by
      have h1' := norm_nonneg (dualCurveC0 hT K F u_k
        (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk1) -
        dualCurveC0 hT K F uBar
          (((isBVMinimizer_iff_firstOrder hT hβ K hF_strict.convexOn hF_diff uBar).mp huBar).1))
      have h2' := abs_nonneg (‖dualCurveC0 hT K F u_k
        (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk1)‖ -
        ‖dualCurveC0 hT K F uBar
          (((isBVMinimizer_iff_firstOrder hT hβ K hF_strict.convexOn hF_diff uBar).mp huBar).1)‖)
      linarith
    rw [map_sub]
    exact hy.trans (mul_le_mul_of_nonneg_left h_res_le hC_st_nn)
  have h_l1_tilde : ‖(uTilde - u_k).toL1‖ ≤
      max 1 T * c_q * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
    have h_bd := norm_toL1_uTilde_sub_iterate_le hT (A k) (c k) tBar R
      (optJumpDir hT K F β uBar tBar) huniv hdisj
    have h_q := mul_le_mul_of_nonneg_left
      (hK_q k ((le_max_left K_q 1).trans ((le_max_right _ _).trans hk)))
      (le_trans zero_le_one (le_max_left 1 T))
    exact h_bd.trans (h_q.trans_eq (by ring))
  have h_y_tilde : ‖obsOp hT K (uTilde - u_k)‖ ≤
      ‖K_adj_inf‖ * (max 1 T * c_q) * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
    calc ‖obsOp hT K (uTilde - u_k)‖
        ≤ ‖K_adj_inf‖ * ‖(uTilde - u_k).toL1‖ := norm_obsOp_le_adjointLInfty_mul_toL1 hK_inf _
      _ ≤ ‖K_adj_inf‖ * (max 1 T * c_q * Real.sqrt (auxResidual hT K F β (A k) (c k))) :=
          mul_le_mul_of_nonneg_left h_l1_tilde (norm_nonneg _)
      _ = ‖K_adj_inf‖ * (max 1 T * c_q) * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by ring
  have h_y_tot : ‖obsOp hT K (uTilde - uBar)‖ ≤
      (C_st + ‖K_adj_inf‖ * (max 1 T * c_q)) * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
    have htri : ‖obsOp hT K (uTilde - uBar)‖ ≤
        ‖obsOp hT K (uTilde - u_k)‖ + ‖obsOp hT K (u_k - uBar)‖ := by
      have hsub : uTilde - uBar = (uTilde - u_k) + (u_k - uBar) := by abel
      rw [hsub, map_add]
      exact norm_add_le _ _
    linarith
  have h_sqrt_nn : 0 ≤ Real.sqrt (auxResidual hT K F β (A k) (c k)) := Real.sqrt_nonneg _
  calc ‖C_k - CBar‖ + ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i|
      ≤ cK * ‖obsOp hT K (uTilde - uBar)‖ := hkhat_bd
    _ ≤ cK * ((C_st + ‖K_adj_inf‖ * (max 1 T * c_q)) *
          Real.sqrt (auxResidual hT K F β (A k) (c k))) :=
        mul_le_mul_of_nonneg_left h_y_tot hcK_pos.le
    _ = (cK * (C_st + ‖K_adj_inf‖ * (max 1 T * c_q))) *
          Real.sqrt (auxResidual hT K F β (A k) (c k)) := by ring
    _ ≤ c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
        have hle : cK * (C_st + ‖K_adj_inf‖ * (max 1 T * c_q)) ≤ c₁ := by
          dsimp only [c₁]; linarith
        exact mul_le_mul_of_nonneg_right hle h_sqrt_nn

/-- Unscaled $L^1$ iterate error estimate under the full nondegeneracy and local strong convexity
hypotheses: for all sufficiently large `k`,
$$\lVert u_k - \bar{u} \rVert_{L^1} \le c_1 \sqrt{\widehat{r}_j(u_k)} +
T \lVert C^k - \bar{C} \rVert +
\sum_{i=1}^N \Bigl| \sum_{j \in A^i_k} \mu^k_j - \bar{\mu}_i \Bigr|.$$ -/
theorem toL1_sub_norm_le_unscaled {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N_set : Set Y} {γ₀ : ℝ} (hA2 : IsLocallyStronglyConvexAt F (obsOp hT K uBar) N_set γ₀)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ c₁ > 0, ∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k →
      ‖((A k).iterate hT (c k)).toL1 - uBar.toL1‖ ≤
        c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) +
          T * ‖activeConstOffset T (A k) (c k) - optConstOffset T uBar tBar‖ +
          ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| := by
  obtain ⟨c_l1, hc_l1_pos, K_l1, hK_l1_ge, hK_l1⟩ := toL1_sub_norm_le_of_localActiveIdx hβ
    hF_strict hF_diff h_unbdd hL huBar h1 hIsol h2 hseq
  obtain ⟨c_ht, hc_ht_pos, K_ht, _, hK_ht⟩ := constOffset_and_weight_le_sqrt_auxResidual hβ
    hF_strict hF_diff h_unbdd hL huBar hA2 h1 hIsol h2 hseq
  let c₁ : ℝ := c_l1 + max (T - 1) 0 * c_ht
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, max K_l1 K_ht, hK_l1_ge.trans (le_max_left _ _), fun k hk ↦ ?_⟩
  have h_l1 := hK_l1 k ((le_max_left K_l1 K_ht).trans hk)
  have h_ht := hK_ht k ((le_max_right K_l1 K_ht).trans hk)
  let S : ℝ := ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hS_le : S ≤ c_ht * Real.sqrt (auxResidual hT K F β (A k) (c k)) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans h_ht
  have hT_S :
      T * S ≤ max (T - 1) 0 * (c_ht * Real.sqrt (auxResidual hT K F β (A k) (c k))) + S := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (T - 1) 0) hS_nn
    have h2 := mul_le_mul_of_nonneg_left hS_le (le_max_right (T - 1) 0)
    linarith
  change ‖((A k).iterate hT (c k)).toL1 - uBar.toL1‖ ≤
    c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) +
      T * ‖activeConstOffset T (A k) (c k) - optConstOffset T uBar tBar‖ + S
  have hc₁_eq : c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) =
      c_l1 * Real.sqrt (auxResidual hT K F β (A k) (c k)) +
        max (T - 1) 0 * (c_ht * Real.sqrt (auxResidual hT K F β (A k) (c k))) := by
    dsimp only [c₁]; ring
  linarith

end WeightAndOffsetConvergence

/-! ### 2. Linear convergence in the strict BV topology (`thm:confofiterates`) -/

section StrictLinearConvergence

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

/-- **Linear convergence of iterates in the strict BV topology**: under strict convexity, radial
unboundedness, Lipschitz gradient, local strong convexity around `K uBar`, and both nondegeneracy
source conditions, there exist `ζ₂ ∈ (0, 1)`, `C₂ > 0`, and `K₀ ≥ 1` such that
$$\lVert u_k - \bar{u} \rVert_{L^1} +
\bigl| \lVert u'_k \rVert_{\mathcal{M}} - \lVert \bar{u}' \rVert_{\mathcal{M}} \bigr|
\le C_2 \zeta_2^k \quad \forall k \ge K_0.$$ -/
theorem strictDist_iterates_le_linear {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N_set : Set Y} {γ₀ : ℝ} (hA2 : IsLocallyStronglyConvexAt F (obsOp hT K uBar) N_set γ₀)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ (ζ₂ : ℝ) (C₂ : ℝ) (K₀ : ℕ), 0 < ζ₂ ∧ ζ₂ < 1 ∧ 0 < C₂ ∧ 1 ≤ K₀ ∧
      ∀ k : ℕ, K₀ ≤ k →
        VectorIntervalBV.strictDist ((A k).iterate hT (c k)) uBar ≤ C₂ * ζ₂ ^ k := by
  obtain ⟨ζ, C_lin, K_lin, hζ_pos, hζ_lt, hC_lin_pos, hK_lin_ge, hK_lin⟩ :=
    auxResidual_le_linear_of_nondegenerate hβ hF_strict hF_diff h_unbdd hL huBar hA2 h1 hIsol h2
      hseq
  obtain ⟨c_norm, _, K_norm, _, hK_norm⟩ := norm_derivMeasure_sub_le_of_localActiveIdx hβ
    hF_strict hF_diff h_unbdd hL huBar h1 hIsol h2 hseq
  obtain ⟨c_l1, _, K_l1, _, hK_l1⟩ := toL1_sub_norm_le_of_localActiveIdx hβ hF_strict
    hF_diff h_unbdd hL huBar h1 hIsol h2 hseq
  obtain ⟨c_ht, _, K_ht, _, hK_ht⟩ := constOffset_and_weight_le_sqrt_auxResidual hβ
    hF_strict hF_diff h_unbdd hL huBar hA2 h1 hIsol h2 hseq
  let ζ₂ : ℝ := Real.sqrt ζ
  have hζ₂_pos : 0 < ζ₂ := Real.sqrt_pos.mpr hζ_pos
  have hζ₂_lt : ζ₂ < 1 := Real.sqrt_lt' (one_pos) |>.mpr (by simpa only [one_pow] using hζ_lt)
  let C_total : ℝ := (c_norm + c_l1 + (1 + 2 * T) * c_ht) * Real.sqrt C_lin + 1
  have hC_total_pos : 0 < C_total := by positivity
  let K₀ : ℕ := max (max K_lin K_norm) (max K_l1 K_ht)
  have hK₀_ge : 1 ≤ K₀ := hK_lin_ge.trans ((le_max_left K_lin K_norm).trans (le_max_left _ _))
  refine ⟨ζ₂, C_total, K₀, hζ₂_pos, hζ₂_lt, hC_total_pos, hK₀_ge, fun k hk ↦ ?_⟩
  have h_lin := (hK_lin k ((le_max_left K_lin K_norm).trans ((le_max_left _ _).trans hk))).2
  have h_sqrt_res : Real.sqrt (auxResidual hT K F β (A k) (c k)) ≤
      Real.sqrt C_lin * ζ₂ ^ k := by
    calc Real.sqrt (auxResidual hT K F β (A k) (c k))
        ≤ Real.sqrt (C_lin * ζ ^ k) := Real.sqrt_le_sqrt h_lin
      _ = Real.sqrt C_lin * Real.sqrt (ζ ^ k) := Real.sqrt_mul hC_lin_pos.le _
      _ = Real.sqrt C_lin * ζ₂ ^ k := by rw [sqrt_pow_nonneg hζ_pos.le k]
  have h_n := hK_norm k ((le_max_right K_lin K_norm).trans ((le_max_left _ _).trans hk))
  have h_l1 := hK_l1 k ((le_max_left K_l1 K_ht).trans ((le_max_right _ _).trans hk))
  have h_ht := hK_ht k ((le_max_right K_l1 K_ht).trans ((le_max_right _ _).trans hk))
  have h_C_le : ‖activeConstOffset T (A k) (c k) - optConstOffset T uBar tBar‖ ≤
      c_ht * Real.sqrt (auxResidual hT K F β (A k) (c k)) :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)).trans h_ht
  have h_w_le : ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| ≤
      c_ht * Real.sqrt (auxResidual hT K F β (A k) (c k)) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans h_ht
  rw [VectorIntervalBV.strictDist_def]
  have h_comb : ‖((A k).iterate hT (c k)).toL1 - uBar.toL1‖ +
        |‖((A k).iterate hT (c k)).derivMeasure‖ - ‖uBar.derivMeasure‖| ≤
      (c_norm + c_l1 + (1 + 2 * T) * c_ht) *
        Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
    have hT_C : T * ‖activeConstOffset T (A k) (c k) - optConstOffset T uBar tBar‖ ≤
        T * (c_ht * Real.sqrt (auxResidual hT K F β (A k) (c k))) :=
      mul_le_mul_of_nonneg_left h_C_le hT.le
    have hT_w : T * ∑ i : Fin N, |localizedWeight (A k) tBar R i - optJumpWeight uBar tBar i| ≤
        T * (c_ht * Real.sqrt (auxResidual hT K F β (A k) (c k))) :=
      mul_le_mul_of_nonneg_left h_w_le hT.le
    linarith
  have h_coeff_nn : 0 ≤ c_norm + c_l1 + (1 + 2 * T) * c_ht := by positivity
  calc ‖((A k).iterate hT (c k)).toL1 - uBar.toL1‖ +
        |‖((A k).iterate hT (c k)).derivMeasure‖ - ‖uBar.derivMeasure‖|
      ≤ (c_norm + c_l1 + (1 + 2 * T) * c_ht) *
          Real.sqrt (auxResidual hT K F β (A k) (c k)) := h_comb
    _ ≤ (c_norm + c_l1 + (1 + 2 * T) * c_ht) * (Real.sqrt C_lin * ζ₂ ^ k) :=
        mul_le_mul_of_nonneg_left h_sqrt_res h_coeff_nn
    _ ≤ C_total * ζ₂ ^ k := by
        have hle : (c_norm + c_l1 + (1 + 2 * T) * c_ht) * Real.sqrt C_lin ≤ C_total := by
          dsimp only [C_total]; linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg hζ₂_pos.le k)

/-- Combined linear convergence of `primalResidual` and `strictDist` for PDAJ under strict
convexity, radial unboundedness, Lipschitz gradient, local strong convexity around `K uBar`, and
both nondegeneracy source conditions. -/
theorem primalResidual_add_strictDist_le_linear {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N_set : Set Y} {γ₀ : ℝ} (hA2 : IsLocallyStronglyConvexAt F (obsOp hT K uBar) N_set γ₀)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ (ζ : ℝ) (C : ℝ) (K₀ : ℕ), 0 < ζ ∧ ζ < 1 ∧ 0 < C ∧ 1 ≤ K₀ ∧
      ∀ k : ℕ, K₀ ≤ k →
        primalResidual hT K F β ((A k).iterate hT (c k)) +
          VectorIntervalBV.strictDist ((A k).iterate hT (c k)) uBar ≤ C * ζ ^ k := by
  obtain ⟨ζ₁, C₁, K₁, hζ₁_pos, hζ₁_lt, hC₁_pos, hK₁_ge, hK₁⟩ :=
    auxResidual_le_linear_of_nondegenerate hβ hF_strict hF_diff h_unbdd hL huBar hA2 h1 hIsol h2
      hseq
  obtain ⟨ζ₂, C₂, K₂, hζ₂_pos, hζ₂_lt, hC₂_pos, hK₂_ge, hK₂⟩ :=
    strictDist_iterates_le_linear hβ hF_strict hF_diff h_unbdd hL huBar hA2 h1 hIsol h2 hseq
  let ζ : ℝ := max ζ₁ ζ₂
  have hζ_pos : 0 < ζ := lt_of_lt_of_le hζ₁_pos (le_max_left _ _)
  have hζ_lt : ζ < 1 := max_lt hζ₁_lt hζ₂_lt
  refine ⟨ζ, C₁ + C₂, max K₁ K₂, hζ_pos, hζ_lt, add_pos hC₁_pos hC₂_pos,
    le_trans hK₁_ge (le_max_left _ _), fun k hk ↦ ?_⟩
  have h1' := hK₁ k ((le_max_left K₁ K₂).trans hk)
  have h_pr : primalResidual hT K F β ((A k).iterate hT (c k)) ≤ C₁ * ζ ^ k :=
    (h1'.1.trans h1'.2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hζ₁_pos.le (le_max_left _ _) k) hC₁_pos.le)
  have h_sd : VectorIntervalBV.strictDist ((A k).iterate hT (c k)) uBar ≤ C₂ * ζ ^ k :=
    (hK₂ k ((le_max_right K₁ K₂).trans hk)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hζ₂_pos.le (le_max_right _ _) k) hC₂_pos.le)
  calc primalResidual hT K F β ((A k).iterate hT (c k)) +
        VectorIntervalBV.strictDist ((A k).iterate hT (c k)) uBar
      ≤ C₁ * ζ ^ k + C₂ * ζ ^ k := add_le_add h_pr h_sd
    _ = (C₁ + C₂) * ζ ^ k := by ring

/-- **Finite termination or R-linear convergence of PDAJ**: under strict convexity, radial
unboundedness, Lipschitz gradient, local strong convexity around `K uBar`, and both nondegeneracy
source conditions, a PDAJ sequence either stabilizes after finitely many steps at the unique
minimizer `uBar`, or satisfies
$$r_j(u_k) + \lVert u_k - \bar{u} \rVert_{L^1} +
\bigl| \lVert u'_k \rVert_{\mathcal{M}} - \lVert \bar{u}' \rVert_{\mathcal{M}} \bigr|
\le C \zeta^k$$
for some `ζ ∈ (0, 1)`, `C > 0`, and all sufficiently large `k`. -/
theorem pdaj_finite_termination_or_linear_convergence {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N_set : Set Y} {γ₀ : ℝ} (hA2 : IsLocallyStronglyConvexAt F (obsOp hT K uBar) N_set γ₀)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    (∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k → (A k).iterate hT (c k) = uBar) ∨
      ∃ (ζ : ℝ) (C : ℝ) (K₀ : ℕ), 0 < ζ ∧ ζ < 1 ∧ 0 < C ∧ 1 ≤ K₀ ∧
        ∀ k : ℕ, K₀ ≤ k →
          primalResidual hT K F β ((A k).iterate hT (c k)) +
            VectorIntervalBV.strictDist ((A k).iterate hT (c k)) uBar ≤ C * ζ ^ k := by
  by_cases h_term : ∃ k ≥ 1, IsBVMinimizer hT K F β ((A k).iterate hT (c k))
  · left
    obtain ⟨k₀, hk₀_ge, hk₀_min⟩ := h_term
    have h_uniq := exists_unique_minimizer_of_nondegenerateSource1 hβ hF_strict hF_diff huBar h1
    have h_u_eq : (A k₀).iterate hT (c k₀) = uBar := h_uniq _ hk₀_min
    have h_stay : ∀ n : ℕ, A (k₀ + n) = A k₀ ∧ c (k₀ + n) = c k₀ := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        have hkn_ge : 1 ≤ k₀ + n := hk₀_ge.trans (Nat.le_add_right k₀ n)
        have h_eq_u : (A (k₀ + n)).iterate hT (c (k₀ + n)) = uBar := by
          rw [ih.1, ih.2, h_u_eq]
        obtain ⟨hT0_bar, hnorm_bar, _, _⟩ :=
          (nondegenerateSourceAssump1_iff hT K F β uBar tBar).mp h1
        have h_le : ‖dualCurveC0 hT K F ((A (k₀ + n)).iterate hT (c (k₀ + n)))
            (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hkn_ge)‖ ≤
            β := by
          have h_ext : dualCurveC0 hT K F ((A (k₀ + n)).iterate hT (c (k₀ + n)))
              (dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hkn_ge) =
              dualCurveC0 hT K F uBar hT0_bar := by
            ext t; simp [dualCurveC0_apply, h_eq_u]
          rw [h_ext, hnorm_bar]
        obtain ⟨hA_next, hc_next⟩ := step_eq_of_norm_le hF_strict.convexOn hF_diff hseq hkn_ge h_le
        exact ⟨hA_next.trans ih.1, hc_next.trans ih.2⟩
    refine ⟨k₀, hk₀_ge, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [(h_stay n).1, (h_stay n).2, h_u_eq]
  · right
    exact primalResidual_add_strictDist_le_linear hβ hF_strict hF_diff h_unbdd hL huBar hA2 h1
      hIsol h2 hseq

end StrictLinearConvergence

end Papers.arxiv_2106_00633

end
