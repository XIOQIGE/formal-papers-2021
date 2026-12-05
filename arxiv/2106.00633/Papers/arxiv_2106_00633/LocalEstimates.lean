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

public import Papers.arxiv_2106_00633.Localization

/-!
# Quantitative Localization Bounds and Locally Lumped Auxiliary Iterates

Formalizes the quantitative localization estimates and auxiliary locally lumped update from the
middle of Section 5.2 of Trautmann–Walter:

- Weighted active-jump localization bound in terms of `Real.sqrt (auxResidual ...)`
  (Lemma 19) in `localized_jump_dist_le_sqrt_auxResidual`.
- Localization and quantitative proximity of the PDAJ candidate maximizer `vHat_k` to some optimal
  atom `(tBar i, vBar i)` in terms of `Real.sqrt (primalResidual ...)`
  (Proposition 20) in `exists_idx_tHat_dist_le_sqrt_primalResidual`.
- Locally lumped weights `lumpedLocalWeight`, measure `lumpedMeas`, iterate `lumpedIterate`, weight
  conservation `sum_lumpedLocalWeight`, measure difference `sub_lumpedMeas`, and dual-pairing
  identity `toC0Dual_sub_lumpedMeas` (eq. (5.14), Lemma 21).

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 5.2, lines 1087–1173):

- Lemma 19 — `localized_jump_dist_le_sqrt_auxResidual`.
- Proposition 20 — `exists_idx_tHat_dist_le_sqrt_primalResidual`.
- Eq. (5.14), Lemma 21 — `lumpedLocalWeight`, `lumpedMeas`,
  `lumpedIterate`, `lumpedLocalWeight_nonneg`, `sum_lumpedLocalWeight`, `sub_lumpedMeas`,
  `toC0Dual_sub_lumpedMeas`.

Notation note: line 1113 prints `\bar{u}_i` in place of `\bar{\mathbf{v}}_i`, and line 1119
prints `\hat{t}_k \in A^{\hat{\imath}}_k` instead of `\hat{t}_k \in (\bar{t}_{\hat{\imath}} - R,
\bar{t}_{\hat{\imath}} + R)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

section QuantitativeLocalization

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

private lemma weighted_sum_sq_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, w x * a x) ^ 2 ≤ (∑ x ∈ s, w x) * ∑ x ∈ s, w x * (a x) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun x ↦ Real.sqrt (w x))
    (fun x ↦ Real.sqrt (w x) * a x)
  have h1 : ∑ x ∈ s, Real.sqrt (w x) * (Real.sqrt (w x) * a x) = ∑ x ∈ s, w x * a x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw x hx)]
  have h2 : ∑ x ∈ s, Real.sqrt (w x) ^ 2 = ∑ x ∈ s, w x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact Real.sq_sqrt (hw x hx)
  have h3 : ∑ x ∈ s, (Real.sqrt (w x) * a x) ^ 2 = ∑ x ∈ s, w x * (a x) ^ 2 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw x hx)]
  rw [h1, h2, h3] at hcs
  exact hcs

private lemma dual_gap_le_auxResidual {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    (hT0_bar : dualCurve hT K F uBar T = 0)
    (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d)) :
    β * A.totalWeight -
      VectorMeasure.toC0Dual (A.iterate hT c).derivMeasure (dualCurveC0 hT K F uBar hT0_bar) ≤
      auxResidual hT K F β A c := by
  let u_k := A.iterate hT c
  let pBar := dualCurveC0 hT K F uBar hT0_bar
  have hF1 : Differentiable ℝ F := (contDiff_one_iff_fderiv.mp hF_diff).1
  have hmin_eq : bvMinVal hT K F β = bvObjective hT K F β uBar :=
    (bvObjective_eq_bvMinVal_of_isBVMinimizer hT K huBar).symm
  rw [auxResidual_def, hmin_eq, bvObjective_def]
  have hconv := gradF_sub_le hF_conv hF1 (obsOp hT K uBar) (obsOp hT K u_k)
  have h_diff_calK : obsOp hT K u_k - obsOp hT K uBar =
      calK hT K (u_k.derivMeasure - uBar.derivMeasure, u_k.meanValue - uBar.meanValue) := by
    have h1' : obsOp hT K u_k = calK hT K (u_k.derivMeasure, u_k.meanValue) := by
      rw [calK_apply, VectorIntervalBV.operatorB_derivMeasure_meanValue]
    have h2' : obsOp hT K uBar = calK hT K (uBar.derivMeasure, uBar.meanValue) := by
      rw [calK_apply, VectorIntervalBV.operatorB_derivMeasure_meanValue]
    rw [h1', h2', ← map_sub]
    rfl
  have hsplit : calK hT K (u_k.derivMeasure - uBar.derivMeasure, u_k.meanValue - uBar.meanValue) =
      calK hT K (u_k.derivMeasure - uBar.derivMeasure, 0) +
        calK hT K (0, u_k.meanValue - uBar.meanValue) := by
    have hp : (u_k.derivMeasure - uBar.derivMeasure, u_k.meanValue - uBar.meanValue) =
        (u_k.derivMeasure - uBar.derivMeasure, (0 : EuclideanSpace ℝ (Fin d))) +
          (0, u_k.meanValue - uBar.meanValue) := by ext <;> simp
    rw [hp, map_add]
  rw [h_diff_calK, hsplit, inner_add_right, inner_gradF_calK_zero_left, hT0_bar,
    inner_zero_right, add_zero, inner_gradF_calK_zero_eq_neg_toC0Dual hT K F uBar hT0_bar,
    VectorMeasure.toC0Dual_sub, sub_apply] at hconv
  have h_bar_pair := ((isBVMinimizer_iff_firstOrder hT hβ K hF_conv hF_diff uBar).mp huBar).2.2
  have hpBar_eq : VectorMeasure.toC0Dual uBar.derivMeasure pBar = β * ‖uBar.derivMeasure‖ := by
    simpa only [pBar] using h_bar_pair
  linarith

/-- Quantitative localization of active jumps around optimal atoms: for all sufficiently large `k`,
$$\sum_{i=1}^N \sum_{j \in A^i_k} \mu^k_j \bigl(|t^k_j - \bar{t}_i| +
  \lVert \mathbf{v}^k_j - \bar{\mathbf{v}}_i \rVert\bigr) \le c_1 \sqrt{\widehat{r}_j(u_k)}.$$ -/
theorem localized_jump_dist_le_sqrt_auxResidual {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar : BVSpace T d} (huBar : IsBVMinimizer hT K F β uBar)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∃ c₁ > 0, ∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k →
      ∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i,
        (A k).weight j * (|(((A k).jump j).pos : ℝ) - (tBar i : ℝ)| +
          ‖((A k).jump j).dir - optJumpDir hT K F β uBar tBar i‖) ≤
        c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) := by
  classical
  obtain ⟨γ₁, hγ₁_pos, h_quad⟩ := quadGrowth_dualPairing hβ h1 hIsol h2
  have h_bar_pos : 0 < ‖uBar.derivMeasure‖ :=
    norm_derivMeasure_pos_of_nondegenerateSource2 hβ hF_strict.convexOn hF_diff huBar h1 h2
  obtain ⟨_, _, _, h_tot_lim⟩ := tendsto_localizedMeas_and_weight hβ hF_strict hF_diff h_unbdd hL
    huBar h1 hIsol h2 hseq
  obtain ⟨K_part, hK_part_ge, hK_part⟩ := eventually_localActiveIdx_biUnion hβ hF_strict hF_diff
    h_unbdd hL huBar hIsol hseq
  have h_ev_tot : ∀ᶠ k in atTop, (A k).totalWeight ≤ 2 * ‖uBar.derivMeasure‖ :=
    (h_tot_lim.eventually (Iio_mem_nhds (by linarith))).mono fun _ hk ↦ hk.le
  obtain ⟨K_tot, hK_tot⟩ := eventually_atTop.mp h_ev_tot
  let c₁ : ℝ := Real.sqrt (4 * ‖uBar.derivMeasure‖ / γ₁)
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨c₁, hc₁_pos, max K_part K_tot, le_trans hK_part_ge (le_max_left _ _), fun k hk ↦ ?_⟩
  obtain ⟨huniv, hdisj⟩ := hK_part k ((le_max_left _ _).trans hk)
  have htot_le : (A k).totalWeight ≤ 2 * ‖uBar.derivMeasure‖ :=
    hK_tot k ((le_max_right _ _).trans hk)
  let s_sig : Finset (Σ _ : Fin N, Fin (A k).size) :=
    Finset.univ.sigma (localActiveIdx (A k) tBar R)
  let a : (Σ _ : Fin N, Fin (A k).size) → ℝ := fun p ↦
    |(((A k).jump p.2).pos : ℝ) - (tBar p.1 : ℝ)| +
      ‖((A k).jump p.2).dir - optJumpDir hT K F β uBar tBar p.1‖
  have h_sum_eq :
      ∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i, (A k).weight j * a ⟨i, j⟩ =
        ∑ p ∈ s_sig, (A k).weight p.2 * a p :=
    (Finset.sum_sigma (s := (Finset.univ : Finset (Fin N)))
      (t := localActiveIdx (A k) tBar R) (f := fun p ↦ (A k).weight p.2 * a p)).symm
  have h_w_sum : ∑ p ∈ s_sig, (A k).weight p.2 = (A k).totalWeight := by
    dsimp only [s_sig]
    rw [Finset.sum_sigma]
    dsimp only
    rw [← sum_over_active_eq_sum_localActiveIdx huniv hdisj, ActiveSet.totalWeight_def]
  have h_cs := weighted_sum_sq_le s_sig (fun p ↦ (A k).weight p.2) a
    fun p _ ↦ ((A k).weight_pos p.2).le
  rw [← h_sum_eq, h_w_sum] at h_cs
  have hT0_bar :=
    ((isBVMinimizer_iff_firstOrder hT hβ K hF_strict.convexOn hF_diff uBar).mp huBar).1
  let pBar := dualCurveC0 hT K F uBar hT0_bar
  have h_quad_sum : γ₁ * ∑ p ∈ s_sig, (A k).weight p.2 * (a p) ^ 2 ≤
      2 * (β * (A k).totalWeight - VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure
        pBar) := by
    have h_term : ∀ p ∈ s_sig, γ₁ * ((A k).weight p.2 * (a p) ^ 2) ≤
        2 * ((A k).weight p.2 * (β - ⟪pBar ((A k).jump p.2).pos, ((A k).jump p.2).dir⟫_ℝ)) := by
      intro ⟨i, j⟩ hp
      have hj : j ∈ localActiveIdx (A k) tBar R i := Finset.mem_sigma.mp hp |>.2
      rw [mem_localActiveIdx] at hj
      have hq := h_quad i (((A k).jump j).pos : ℝ) hj ((A k).jump j).dir ((A k).jump j).dir_norm
      have ha_sq : (a ⟨i, j⟩) ^ 2 ≤ 2 * (|(((A k).jump j).pos : ℝ) - (tBar i : ℝ)| ^ 2 +
          ‖((A k).jump j).dir - optJumpDir hT K F β uBar tBar i‖ ^ 2) := by
        dsimp only [a]
        nlinarith [sq_nonneg (|(((A k).jump j).pos : ℝ) - (tBar i : ℝ)| -
          ‖((A k).jump j).dir - optJumpDir hT K F β uBar tBar i‖)]
      have hw_nn := ((A k).weight_pos j).le
      rw [dualCurveC0_apply]
      nlinarith [mul_le_mul_of_nonneg_left ha_sq (mul_nonneg hγ₁_pos.le hw_nn),
        mul_le_mul_of_nonneg_left hq hw_nn]
    calc γ₁ * ∑ p ∈ s_sig, (A k).weight p.2 * (a p) ^ 2
        = ∑ p ∈ s_sig, γ₁ * ((A k).weight p.2 * (a p) ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ s_sig, 2 * ((A k).weight p.2 *
            (β - ⟪pBar ((A k).jump p.2).pos, ((A k).jump p.2).dir⟫_ℝ)) :=
          Finset.sum_le_sum h_term
      _ = 2 * ∑ p ∈ s_sig, ((A k).weight p.2 * β -
            (A k).weight p.2 * ⟪pBar ((A k).jump p.2).pos, ((A k).jump p.2).dir⟫_ℝ) := by
          rw [← Finset.mul_sum]
          refine congrArg (2 * ·) (Finset.sum_congr rfl fun p _ ↦ by ring)
      _ = 2 * ((∑ p ∈ s_sig, (A k).weight p.2 * β) -
            ∑ p ∈ s_sig,
              (A k).weight p.2 * ⟪pBar ((A k).jump p.2).pos, ((A k).jump p.2).dir⟫_ℝ) := by
          rw [Finset.sum_sub_distrib]
      _ = 2 * (β * (A k).totalWeight -
            VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure pBar) := by
          have hs1 : ∑ p ∈ s_sig, (A k).weight p.2 * β = β * (A k).totalWeight := by
            rw [← Finset.sum_mul, h_w_sum, mul_comm]
          have hs2 :
              ∑ p ∈ s_sig, (A k).weight p.2 * ⟪pBar ((A k).jump p.2).pos, ((A k).jump p.2).dir⟫_ℝ =
                VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure pBar := by
            dsimp only [s_sig]
            rw [Finset.sum_sigma]
            dsimp only
            rw [← sum_over_active_eq_sum_localActiveIdx huniv hdisj, ActiveSet.derivMeasure_iterate,
              ActiveSet.measure_def, VectorMeasure.toC0Dual_sum]
            simp only [VectorMeasure.toC0Dual_smul, sum_apply, smul_apply, smul_eq_mul,
              ActiveJump.toC0Dual_toMeasure]
          rw [hs1, hs2]
  have h_gap_le := dual_gap_le_auxResidual hβ hF_strict.convexOn hF_diff huBar hT0_bar (A k) (c k)
  have h_sq_bound :
      (∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i, (A k).weight j * a ⟨i, j⟩) ^ 2 ≤
        (4 * ‖uBar.derivMeasure‖ / γ₁) * auxResidual hT K F β (A k) (c k) := by
    have h2' : ∑ p ∈ s_sig, (A k).weight p.2 * (a p) ^ 2 ≤
        (2 / γ₁) * auxResidual hT K F β (A k) (c k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hγ₁_pos]; linarith
    have h_sum_nn : 0 ≤ ∑ p ∈ s_sig, (A k).weight p.2 * (a p) ^ 2 :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg ((A k).weight_pos p.2).le (sq_nonneg _)
    calc (∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i, (A k).weight j * a ⟨i, j⟩) ^ 2
        ≤ (A k).totalWeight * ∑ p ∈ s_sig, (A k).weight p.2 * (a p) ^ 2 := h_cs
      _ ≤ (2 * ‖uBar.derivMeasure‖) * ((2 / γ₁) * auxResidual hT K F β (A k) (c k)) :=
          mul_le_mul htot_le h2' h_sum_nn (by positivity)
      _ = (4 * ‖uBar.derivMeasure‖ / γ₁) * auxResidual hT K F β (A k) (c k) := by ring
  have h_lhs_nn : 0 ≤ ∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i, (A k).weight j * a ⟨i, j⟩ :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg ((A k).weight_pos j).le (add_nonneg (abs_nonneg _) (norm_nonneg _))
  calc ∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i, (A k).weight j * a ⟨i, j⟩
      = Real.sqrt ((∑ i : Fin N, ∑ j ∈ localActiveIdx (A k) tBar R i,
          (A k).weight j * a ⟨i, j⟩) ^ 2) := (Real.sqrt_sq h_lhs_nn).symm
    _ ≤ Real.sqrt ((4 * ‖uBar.derivMeasure‖ / γ₁) * auxResidual hT K F β (A k) (c k)) :=
        Real.sqrt_le_sqrt h_sq_bound
    _ = c₁ * Real.sqrt (auxResidual hT K F β (A k) (c k)) := Real.sqrt_mul (by positivity) _

private lemma vHat_dist_le_sqrt_primalResidual_of_quadGrowth {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {L : ℝ} (hL : HasLipschitzGrad F L)
    {uBar u_k : BVSpace T d} (hT0_bar : dualCurve hT K F uBar T = 0)
    (hT0_k : dualCurve hT K F u_k T = 0)
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {R : ℝ}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    {γ₁ c_lip C_st : ℝ} (hγ₁_pos : 0 < γ₁) (hc_lip_pos : 0 < c_lip) (hC_st_nn : 0 ≤ C_st)
    (h_quad : ∀ (i : Fin N) (t : ℝ), t ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) →
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        γ₁ * (|t - (tBar i : ℝ)| ^ 2 + ‖v - optJumpDir hT K F β uBar tBar i‖ ^ 2) ≤
          β - ⟪dualCurve hT K F uBar t, v⟫_ℝ)
    (h_lip_calK : ∀ (t₁ t₂ : Ioo (0 : ℝ) T) (v₁ v₂ : EuclideanSpace ℝ (Fin d)),
      ‖v₁‖ = 1 → ‖v₂‖ = 1 →
        ‖calK hT K (VectorMeasure.bvDirac t₁ v₁ - VectorMeasure.bvDirac t₂ v₂, 0)‖ ≤
          c_lip * (|(t₁ : ℝ) - (t₂ : ℝ)| + ‖v₁ - v₂‖))
    {tHat_k : Ioo (0 : ℝ) T} {i : Fin N}
    (hi : (tHat_k : ℝ) ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R))
    (hpos_k : 0 < ‖dualCurve hT K F u_k (tHat_k : ℝ)‖)
    (hp_norm_eq : ‖dualCurveC0 hT K F u_k hT0_k‖ = ‖dualCurve hT K F u_k (tHat_k : ℝ)‖)
    (hy_bd : ‖obsOp hT K u_k - obsOp hT K uBar‖ ≤
      C_st * Real.sqrt (primalResidual hT K F β u_k)) :
    |(tHat_k : ℝ) - (tBar i : ℝ)| +
      ‖‖dualCurve hT K F u_k (tHat_k : ℝ)‖⁻¹ • dualCurve hT K F u_k (tHat_k : ℝ) -
        optJumpDir hT K F β uBar tBar i‖ ≤
      (2 * L * c_lip * (C_st + 1) / γ₁) * Real.sqrt (primalResidual hT K F β u_k) := by
  obtain ⟨hL_pos, hL_lip⟩ := (hasLipschitzGrad_iff F L).mp hL
  let p_k := dualCurveC0 hT K F u_k hT0_k
  let pBar := dualCurveC0 hT K F uBar hT0_bar
  let vHat : EuclideanSpace ℝ (Fin d) :=
    ‖dualCurve hT K F u_k (tHat_k : ℝ)‖⁻¹ • dualCurve hT K F u_k (tHat_k : ℝ)
  have hvHat_norm : ‖vHat‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos_k.le), inv_mul_cancel₀ hpos_k.ne']
  let vBar_i := optJumpDir hT K F β uBar tBar i
  have hvBar_norm : ‖vBar_i‖ = 1 := h1.norm_optJumpDir hβ i
  let c₀ : ℝ := 2 * L * c_lip * (C_st + 1) / γ₁
  have hc₀_pos : 0 < c₀ := by positivity
  let D : ℝ := |(tHat_k : ℝ) - (tBar i : ℝ)| + ‖vHat - vBar_i‖
  change D ≤ c₀ * Real.sqrt (primalResidual hT K F β u_k)
  have hD_nn : 0 ≤ D := add_nonneg (abs_nonneg _) (norm_nonneg _)
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · rw [← hD0]; exact mul_nonneg hc₀_pos.le (Real.sqrt_nonneg _)
  · have h_quad_D : (γ₁ / 2) * D ^ 2 ≤ β - ⟪dualCurve hT K F uBar (tHat_k : ℝ), vHat⟫_ℝ := by
      have hsq : D ^ 2 ≤ 2 * (|(tHat_k : ℝ) - (tBar i : ℝ)| ^ 2 + ‖vHat - vBar_i‖ ^ 2) := by
        dsimp only [D]
        nlinarith [sq_nonneg (|(tHat_k : ℝ) - (tBar i : ℝ)| - ‖vHat - vBar_i‖)]
      have hq := h_quad i (tHat_k : ℝ) hi vHat hvHat_norm
      linarith [mul_le_mul_of_nonneg_left hsq (half_pos hγ₁_pos).le]
    have h_inner_bar : β = ⟪pBar (tBar i), vBar_i⟫_ℝ := by
      dsimp only [vBar_i]
      rw [dualCurveC0_apply, optJumpDir_def, inner_smul_right, real_inner_self_eq_norm_sq]
      obtain ⟨_, _, hrange, _⟩ := (nondegenerateSourceAssump1_iff hT K F β uBar tBar).mp h1
      have hnorm_i : ‖dualCurve hT K F uBar (tBar i : ℝ)‖ = β := by
        have hm : tBar i ∈ Set.range tBar := Set.mem_range_self i
        rw [hrange] at hm; exact hm
      rw [hnorm_i]
      field_simp [hβ.ne']
    have h_inner_k : ⟪p_k (tBar i), vBar_i⟫_ℝ ≤ ⟪p_k tHat_k, vHat⟫_ℝ := by
      have h1' : ⟪p_k (tBar i), vBar_i⟫_ℝ ≤ ‖p_k‖ := by
        calc ⟪p_k (tBar i), vBar_i⟫_ℝ
            ≤ ‖p_k (tBar i)‖ * ‖vBar_i‖ := real_inner_le_norm _ _
          _ = ‖p_k (tBar i)‖ := by rw [hvBar_norm, mul_one]
          _ ≤ ‖p_k‖ := p_k.norm_coe_le_norm (tBar i)
      have h2' : ⟪p_k tHat_k, vHat⟫_ℝ = ‖p_k‖ := by
        rw [dualCurveC0_apply]
        dsimp only [vHat]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos_k.ne', one_mul, hp_norm_eq]
      exact h1'.trans_eq h2'.symm
    let q_diff : BVMeas T d :=
      VectorMeasure.bvDirac (tBar i) vBar_i - VectorMeasure.bvDirac tHat_k vHat
    have h_gap_pairing : β - ⟪dualCurve hT K F uBar (tHat_k : ℝ), vHat⟫_ℝ ≤
        VectorMeasure.toC0Dual q_diff (pBar - p_k) := by
      rw [← dualCurveC0_apply hT K F uBar hT0_bar tHat_k, h_inner_bar]
      have h_eval : VectorMeasure.toC0Dual q_diff (pBar - p_k) =
          ⟪pBar (tBar i), vBar_i⟫_ℝ - ⟪pBar tHat_k, vHat⟫_ℝ +
            (⟪p_k tHat_k, vHat⟫_ℝ - ⟪p_k (tBar i), vBar_i⟫_ℝ) := by
        rw [map_sub]
        simp only [q_diff, VectorMeasure.toC0Dual_sub, sub_apply,
          VectorMeasure.toC0Dual_bvDirac_apply]
        ring
      linarith
    have h_inner_calK : VectorMeasure.toC0Dual q_diff (pBar - p_k) =
        ⟪gradF F (obsOp hT K u_k) - gradF F (obsOp hT K uBar), calK hT K (q_diff, 0)⟫_ℝ := by
      rw [inner_sub_left, inner_gradF_calK_zero_eq_neg_toC0Dual hT K F u_k hT0_k,
        inner_gradF_calK_zero_eq_neg_toC0Dual hT K F uBar hT0_bar, map_sub]
      ring
    have h_calK_bd : ‖calK hT K (q_diff, 0)‖ ≤ c_lip * D := by
      have h_symm : calK hT K (q_diff, 0) =
          -calK hT K (VectorMeasure.bvDirac tHat_k vHat - VectorMeasure.bvDirac (tBar i) vBar_i,
            0) := by
        rw [← map_neg]
        congr 1
        ext1
        · dsimp only [q_diff]; simp only [Prod.fst_neg]; abel
        · simp
      rw [h_symm, norm_neg]
      exact h_lip_calK tHat_k (tBar i) vHat vBar_i hvHat_norm hvBar_norm
    have h_rhs : VectorMeasure.toC0Dual q_diff (pBar - p_k) ≤
        L * c_lip * (C_st + 1) * Real.sqrt (primalResidual hT K F β u_k) * D := by
      rw [h_inner_calK]
      calc ⟪gradF F (obsOp hT K u_k) - gradF F (obsOp hT K uBar), calK hT K (q_diff, 0)⟫_ℝ
          ≤ ‖gradF F (obsOp hT K u_k) - gradF F (obsOp hT K uBar)‖ * ‖calK hT K (q_diff, 0)‖ :=
            real_inner_le_norm _ _
        _ ≤ (L * ‖obsOp hT K u_k - obsOp hT K uBar‖) * (c_lip * D) :=
            mul_le_mul (hL_lip _ _) h_calK_bd (norm_nonneg _)
              (mul_nonneg hL_pos.le (norm_nonneg _))
        _ ≤ (L * ((C_st + 1) * Real.sqrt (primalResidual hT K F β u_k))) * (c_lip * D) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hL_pos.le)
              (mul_nonneg hc_lip_pos.le hD_nn)
            linarith [Real.sqrt_nonneg (primalResidual hT K F β u_k)]
        _ = L * c_lip * (C_st + 1) * Real.sqrt (primalResidual hT K F β u_k) * D := by ring
    have h_comb : (γ₁ / 2 * D) * D ≤
        (L * c_lip * (C_st + 1) * Real.sqrt (primalResidual hT K F β u_k)) * D := by
      linarith [h_quad_D.trans (h_gap_pairing.trans h_rhs)]
    have h_div := le_of_mul_le_mul_right h_comb hD_pos
    dsimp only [c₀]
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ₁_pos]
    linarith

/-- Candidate jump proximity: for all sufficiently large `k`, there is `i : Fin N` such that
`(tHat k : ℝ) ∈ Ioo (tBar i - R) (tBar i + R)`, `0 < ‖p_k (tHat k)‖`, and
`|(tHat k : ℝ) - (tBar i : ℝ)| + ‖vHat_k - optJumpDir hT K F β uBar tBar i‖ ≤ c₀ * √(r_j(u_k))`.
-/
theorem exists_idx_tHat_dist_le_sqrt_primalResidual {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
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
    ∃ c₀ > 0, ∃ K₀ ≥ 1, ∀ k : ℕ, 1 ≤ k → K₀ ≤ k →
      ∃ i : Fin N, 0 < ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖ ∧
        ((tHat k : ℝ) ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R)) ∧
        |(tHat k : ℝ) - (tBar i : ℝ)| +
          ‖‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖⁻¹ •
              dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ) -
            optJumpDir hT K F β uBar tBar i‖ ≤
          c₀ * Real.sqrt (primalResidual hT K F β ((A k).iterate hT (c k))) := by
  obtain ⟨γ₁, hγ₁_pos, h_quad⟩ := quadGrowth_dualPairing hβ h1 hIsol h2
  obtain ⟨c_lip, hc_lip_pos, h_lip_calK⟩ :=
    calK_bvDirac_sub_bvDirac_norm_le (hT := hT)
      ((nondegenerateSourceAssump2_iff hT K F β uBar tBar R θ₀ K_adj_inf).mp h2).2.2.2
  obtain ⟨hL_pos, _⟩ := (hasLipschitzGrad_iff F L).mp hL
  obtain ⟨_, hγ₀_pos, _⟩ := (isLocallyStronglyConvexAt_iff F (obsOp hT K uBar) N_set γ₀).mp hA2
  obtain ⟨K_st, _, hK_st⟩ := obsOp_and_dualCurveC0_le_sqrt_primalResidual hT hβ K hF_strict hF_diff
    h_unbdd hL huBar hA2 hseq
  obtain ⟨K_out, _, hK_out⟩ := eventually_norm_dualCurve_le_outside_balls hβ hF_strict hF_diff
    h_unbdd hL huBar hIsol hseq
  obtain ⟨hσ, _, _, _, _⟩ :=
    (isIsolatedMaximizers_iff hT K F β uBar tBar σ R).mp hIsol
  obtain ⟨hT0_bar, hnorm_bar, _, _⟩ :=
    (nondegenerateSourceAssump1_iff hT K F β uBar tBar).mp h1
  have hp_lim :=
    (tendsto_obsOp_and_dualCurveC0 hT hβ K hF_strict hF_diff h_unbdd hL hseq huBar).2
  let ε_dual : ℝ := min (σ / 2) (β / 2)
  have hε_pos : 0 < ε_dual := lt_min (half_pos hσ) (half_pos hβ)
  rw [Metric.tendsto_atTop] at hp_lim
  obtain ⟨⟨K_dual, _⟩, hK_dual⟩ := hp_lim ε_dual hε_pos
  let C_st : ℝ := (1 + 2 * Real.sqrt T * ‖K.adjoint‖ * L) / Real.sqrt γ₀
  let c₀ : ℝ := 2 * L * c_lip * (C_st + 1) / γ₁
  have hC_st_nn : 0 ≤ C_st := by positivity
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀_pos, max (max K_st K_out) (max K_dual 1),
    le_trans (le_max_right K_dual 1) (le_max_right _ _), fun k hk hk_ge ↦ ?_⟩
  let u_k := (A k).iterate hT (c k)
  let hT0_k := dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk
  let p_k := dualCurveC0 hT K F u_k hT0_k
  let pBar := dualCurveC0 hT K F uBar hT0_bar
  have hpk_dist : ‖p_k - pBar‖ < ε_dual := by
    have h1' := hK_dual ⟨k, hk⟩ ((le_max_left K_dual 1).trans ((le_max_right _ _).trans hk_ge))
    simpa only [dist_eq_norm] using h1'
  have hp_norm_eq : ‖p_k‖ = ‖dualCurve hT K F u_k (tHat k : ℝ)‖ :=
    norm_dualCurveC0_eq_tHat hF_strict.convexOn hF_diff hseq hk
  have htri_p : β ≤ ‖p_k‖ + ‖p_k - pBar‖ := by
    calc β = ‖pBar‖ := hnorm_bar.symm
      _ = ‖p_k - (p_k - pBar)‖ := by congr 1; abel
      _ ≤ ‖p_k‖ + ‖p_k - pBar‖ := norm_sub_le _ _
  have hp_gt_sigma : β - σ / 2 < ‖dualCurve hT K F u_k (tHat k : ℝ)‖ := by
    have h1' : ‖p_k - pBar‖ < σ / 2 := hpk_dist.trans_le (min_le_left _ _)
    rw [← hp_norm_eq]; linarith
  have hpos_k : 0 < ‖dualCurve hT K F u_k (tHat k : ℝ)‖ := by
    have h1' : ‖p_k - pBar‖ < β / 2 := hpk_dist.trans_le (min_le_right _ _)
    rw [← hp_norm_eq]; linarith
  have hex_i : ∃ i : Fin N, (tHat k : ℝ) ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) := by
    by_contra hnot
    push Not at hnot
    have hle_out := hK_out k ((le_max_right K_st K_out).trans ((le_max_left _ _).trans hk_ge))
      (tHat k : ℝ) (Ioo_subset_Icc_self (tHat k).2) hnot
    linarith
  obtain ⟨i, hi⟩ := hex_i
  have h_st := hK_st k hk ((le_max_left K_st K_out).trans ((le_max_left _ _).trans hk_ge))
  dsimp only at h_st
  have hy_bd : ‖obsOp hT K u_k - obsOp hT K uBar‖ ≤
      C_st * Real.sqrt (primalResidual hT K F β u_k) := by
    linarith [norm_nonneg (p_k - pBar), abs_nonneg (‖p_k‖ - ‖pBar‖)]
  exact ⟨i, hpos_k, hi, vHat_dist_le_sqrt_primalResidual_of_quadGrowth hβ hL hT0_bar hT0_k h1
    hγ₁_pos hc_lip_pos hC_st_nn h_quad h_lip_calK hi hpos_k hp_norm_eq hy_bd⟩

end QuantitativeLocalization

/-! ### 3. Locally lumped auxiliary iterates (`def:optcoeffs`, `lem:propsofhatu`) -/

section LocallyLumped

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Locally lumped nonnegative weight vector `\widehat{\mu}^k_s \in \mathbb{R}^{N_k + 1}`:
takes a fraction `s` of the mass from jumps in `localActiveIdx A tBar R i` and moves it to the
appended candidate slot `Fin.last A.size`. -/
def lumpedLocalWeight (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (i : Fin N) (s : ℝ) : Fin (A.size + 1) → ℝ :=
  by
    classical
    exact Fin.snoc
      (fun j : Fin A.size ↦ if j ∈ localActiveIdx A tBar R i then (1 - s) * A.weight j
        else A.weight j)
      (s * localizedWeight A tBar R i)

@[simp]
theorem lumpedLocalWeight_castSucc (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (R : ℝ) (i : Fin N) (s : ℝ) (j : Fin A.size) :
    lumpedLocalWeight A tBar R i s j.castSucc =
      if j ∈ localActiveIdx A tBar R i then (1 - s) * A.weight j else A.weight j := by
  classical
  simp [lumpedLocalWeight, Fin.snoc_castSucc]

@[simp]
theorem lumpedLocalWeight_last (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (R : ℝ) (i : Fin N) (s : ℝ) :
    lumpedLocalWeight A tBar R i s (Fin.last A.size) = s * localizedWeight A tBar R i := by
  classical
  simp [lumpedLocalWeight, Fin.snoc_last]

/-- Nonnegativity of `lumpedLocalWeight` for `s ∈ [0, 1]`. -/
theorem lumpedLocalWeight_nonneg (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (R : ℝ) (i : Fin N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (j : Fin (A.size + 1)) :
    0 ≤ lumpedLocalWeight A tBar R i s j := by
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [lumpedLocalWeight_last]
    exact mul_nonneg hs.1 (localizedWeight_nonneg A tBar R i)
  · rw [lumpedLocalWeight_castSucc]
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr hs.2) (A.weight_pos j').le
    · exact (A.weight_pos j').le

/-- Conservation of total jump weight:
`∑ j, lumpedLocalWeight A tBar R i s j = A.totalWeight`. -/
theorem sum_lumpedLocalWeight (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T)
    (R : ℝ) (i : Fin N) (s : ℝ) :
    ∑ j : Fin (A.size + 1), lumpedLocalWeight A tBar R i s j = A.totalWeight := by
  rw [Fin.sum_univ_castSucc, lumpedLocalWeight_last]
  simp_rw [lumpedLocalWeight_castSucc]
  have hsplit :
      ∑ j : Fin A.size, (if j ∈ localActiveIdx A tBar R i then (1 - s) * A.weight j
        else A.weight j) =
      (∑ j : Fin A.size, A.weight j) -
        s * ∑ j ∈ localActiveIdx A tBar R i, A.weight j := by
    have h_each : ∀ j : Fin A.size,
        (if j ∈ localActiveIdx A tBar R i then (1 - s) * A.weight j else A.weight j) =
          A.weight j - if j ∈ localActiveIdx A tBar R i then s * A.weight j else 0 := fun j ↦ by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ h_each j, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  rw [hsplit, localizedWeight_def, ActiveSet.totalWeight_def]
  ring

/-- Locally lumped jump measure `\widehat{u}'_{k,s}`. -/
def lumpedMeas (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (i : Fin N) (vHat : ActiveJump T d) (s : ℝ) : BVMeas T d :=
  activeCombo (Fin.snoc A.jump vHat) (lumpedLocalWeight A tBar R i s)

theorem lumpedMeas_def (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (i : Fin N) (vHat : ActiveJump T d) (s : ℝ) :
    lumpedMeas A tBar R i vHat s =
      activeCombo (Fin.snoc A.jump vHat) (lumpedLocalWeight A tBar R i s) := by rfl

/-- Locally lumped BV iterate `\widehat{u}_{k,s} = B(\widehat{u}'_{k,s}, c)`. -/
def lumpedIterate (hT : 0 < T) (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ) (i : Fin N)
    (vHat : ActiveJump T d) (s : ℝ) : BVSpace T d :=
  VectorIntervalBV.operatorB hT (lumpedMeas A tBar R i vHat s, c)

theorem lumpedIterate_def (hT : 0 < T) (A : ActiveSet T d) (c : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ) (i : Fin N)
    (vHat : ActiveJump T d) (s : ℝ) :
    lumpedIterate hT A c tBar R i vHat s =
      VectorIntervalBV.operatorB hT (lumpedMeas A tBar R i vHat s, c) := by rfl

/-- Exact formula for `A.measure - lumpedMeas A tBar R i vHat s`. -/
theorem sub_lumpedMeas (A : ActiveSet T d) {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ)
    (i : Fin N) (vHat : ActiveJump T d) (s : ℝ) :
    A.measure - lumpedMeas A tBar R i vHat s =
      s • (localizedMeas A tBar R i - localizedWeight A tBar R i • vHat.toMeasure) := by
  rw [lumpedMeas_def, activeCombo_def, Fin.sum_univ_castSucc, lumpedLocalWeight_last,
    Fin.snoc_last, ActiveSet.measure_def]
  have h_left : ∑ j : Fin A.size,
      lumpedLocalWeight A tBar R i s j.castSucc •
        (Fin.snoc (α := fun _ ↦ ActiveJump T d) A.jump vHat j.castSucc).toMeasure =
      (∑ j : Fin A.size, A.weight j • (A.jump j).toMeasure) -
        s • localizedMeas A tBar R i := by
    have h_each : ∀ j : Fin A.size,
        lumpedLocalWeight A tBar R i s j.castSucc •
            (Fin.snoc (α := fun _ ↦ ActiveJump T d) A.jump vHat j.castSucc).toMeasure =
          A.weight j • (A.jump j).toMeasure -
            (if j ∈ localActiveIdx A tBar R i then (s * A.weight j) • (A.jump j).toMeasure
              else 0) := fun j ↦ by
      rw [lumpedLocalWeight_castSucc, Fin.snoc_castSucc]
      split_ifs
      · rw [sub_mul, one_mul, sub_smul]
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ h_each j, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, localizedMeas_def,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  rw [h_left, smul_sub, ← smul_assoc, smul_eq_mul]
  abel

/-- Dual pairing identity for the locally lumped measure update:
`⟨p_k, u'_k - \widehat{u}'_{k,s}⟩ = -s * localizedWeight (A k) tBar R i * (‖p_k‖ - β)`. -/
theorem toC0Dual_sub_lumpedMeas {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖)
    {N : ℕ} (tBar : Fin N → Ioo (0 : ℝ) T) (R : ℝ) (i : Fin N) (s : ℝ) :
    let u_k := (A k).iterate hT (c k)
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F u_k hT0
    let vHat : ActiveJump T d :=
      ⟨tHat k, ‖dualCurve hT K F u_k (tHat k : ℝ)‖⁻¹ • dualCurve hT K F u_k (tHat k : ℝ), by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
    VectorMeasure.toC0Dual (u_k.derivMeasure - lumpedMeas (A k) tBar R i vHat s) p_k =
      -s * localizedWeight (A k) tBar R i * (‖p_k‖ - β) := by
  intro u_k hT0 p_k vHat
  rw [show u_k.derivMeasure = (A k).measure from ActiveSet.derivMeasure_iterate hT (A k) (c k),
    sub_lumpedMeas, VectorMeasure.toC0Dual_smul, smul_apply, smul_eq_mul,
    VectorMeasure.toC0Dual_sub, sub_apply]
  have h_loc_pair : VectorMeasure.toC0Dual (localizedMeas (A k) tBar R i) p_k =
      β * localizedWeight (A k) tBar R i := by
    rw [localizedMeas_def, localizedWeight_def, VectorMeasure.toC0Dual_sum]
    simp only [VectorMeasure.toC0Dual_smul, sum_apply, smul_apply, smul_eq_mul,
      ActiveJump.toC0Dual_toMeasure]
    have h_each : ∀ j ∈ localActiveIdx (A k) tBar R i,
        (A k).weight j * ⟪p_k ((A k).jump j).pos, ((A k).jump j).dir⟫_ℝ = (A k).weight j * β :=
      fun j _ ↦ by rw [dualCurveC0_apply, inner_dualCurve_dir_eq_beta hF_conv hF_diff hseq hk j]
    rw [Finset.sum_congr rfl h_each, ← Finset.sum_mul, mul_comm]
  have h_vhat_pair : VectorMeasure.toC0Dual (localizedWeight (A k) tBar R i • vHat.toMeasure) p_k =
      localizedWeight (A k) tBar R i * ‖p_k‖ := by
    rw [VectorMeasure.toC0Dual_smul, smul_apply, smul_eq_mul, ActiveJump.toC0Dual_toMeasure]
    congr 1
    have hp_norm_eq : ‖p_k‖ = ‖dualCurve hT K F u_k (tHat k : ℝ)‖ :=
      norm_dualCurveC0_eq_tHat hF_conv hF_diff hseq hk
    rw [dualCurveC0_apply]
    dsimp only [vHat]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul, hp_norm_eq]
  rw [h_loc_pair, h_vhat_pair]
  ring

end LocallyLumped

end Papers.arxiv_2106_00633

end
