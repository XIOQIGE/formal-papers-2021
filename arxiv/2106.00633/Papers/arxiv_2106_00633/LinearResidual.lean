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

public import Papers.arxiv_2106_00633.LocalEstimates

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refined Descent Lemma and Linear Residual Convergence

Formalizes the linear convergence of `primalResidual` and `auxResidual` in Section 5.2
of Trautmann–Walter:

- `L¹`-to-`Y` observation operator bound `norm_obsOp_le_adjointLInfty_mul_toL1` using
  `K^* ∈ L(Y; L^∞((0, T); ℝ^d))`.
- Refined local descent lemma (Lemma 22) in
  `auxResidual_sub_le_lumped` and `auxResidual_sub_le_min_lumped`.
- Q-linear/R-linear convergence of `primalResidual` and `auxResidual`
  (Theorem 23) in `auxResidual_le_linear_of_nondegenerate`.

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 5.2, lines 1190–1256):

- Lemma 22 — `auxResidual_sub_le_lumped`, `auxResidual_sub_le_min_lumped`.
- Theorem 23 — `auxResidual_le_linear_of_nondegenerate`.

Notation note: line 1218 omits the Lipschitz factor `c` and writes `\bar{t}_i` for
`\bar{t}_{\hat{\imath}}`, and line 1253 prints `\widehat{r}_j(u_{k+1})` in the middle inequality
while the theorem statement (Theorem 23, line 1234) correctly uses `\widehat{r}_j(u_k)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

section RefinedDescentAndLinearRate

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

private lemma ae_norm_le_of_lpTop' {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (g : Lp E ⊤ μ) :
    ∀ᵐ x ∂μ, ‖(g : α → E) x‖ ≤ ‖g‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (g : α → E)) (μ := μ)] with x hx
  rw [← toReal_eNorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (hx.trans eLpNormEssSup_le_eLpNorm_top)

/-- Under `HasAdjointLInfty T K K_adj_inf`, the observation operator extends continuously to `L¹`:
`‖obsOp hT K w‖ ≤ ‖K_adj_inf‖ * ‖w.toL1‖`. -/
theorem norm_obsOp_le_adjointLInfty_mul_toL1 {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (hK_inf : HasAdjointLInfty T K K_adj_inf) (w : BVSpace T d) :
    ‖obsOp hT K w‖ ≤ ‖K_adj_inf‖ * ‖w.toL1‖ := by
  let z : Y := obsOp hT K w
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hz_pos
  · change ‖z‖ ≤ ‖K_adj_inf‖ * ‖w.toL1‖
    rw [← h0]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · let y : Y := ‖z‖⁻¹ • z
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    have hz_inner : ‖z‖ = ⟪VectorIntervalBV.toLp2 hT w, K.adjoint y⟫_ℝ := by
      have h1' : ‖z‖ = ⟪z, y⟫_ℝ := by
        rw [show y = ‖z‖⁻¹ • z from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hz_pos.ne', one_mul]
      have hz_K : z = K (VectorIntervalBV.toLp2 hT w) := by dsimp only [z]; rw [obsOp_apply]
      rw [h1', hz_K]
      exact (ContinuousLinearMap.adjoint_inner_right K (VectorIntervalBV.toLp2 hT w) y).symm
    change ‖z‖ ≤ ‖K_adj_inf‖ * ‖w.toL1‖
    rw [hz_inner, L2.inner_def]
    let g₂ := K.adjoint y
    let gInf := K_adj_inf y
    have h_int_eq : ∫ t in Ioo 0 T,
          ⟪(VectorIntervalBV.toLp2 hT w : ℝ → EuclideanSpace ℝ (Fin d)) t,
            (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ =
        ∫ t in Ioo 0 T,
          ⟪(w : ℝ → EuclideanSpace ℝ (Fin d)) t,
            (gInf : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [VectorIntervalBV.coeFn_toLp2 hT w,
        (hasAdjointLInfty_iff T K K_adj_inf).mp hK_inf y] with s hs1 hs2
      rw [hs1, hs2]
    have h_ae_bd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
        ‖⟪(w : ℝ → EuclideanSpace ℝ (Fin d)) s,
          (gInf : ℝ → EuclideanSpace ℝ (Fin d)) s⟫_ℝ‖ ≤
          ‖gInf‖ * ‖(w : ℝ → EuclideanSpace ℝ (Fin d)) s‖ := by
      filter_upwards [ae_norm_le_of_lpTop' gInf] with s hs
      rw [Real.norm_eq_abs]
      calc |⟪(w : ℝ → EuclideanSpace ℝ (Fin d)) s, (gInf : ℝ → EuclideanSpace ℝ (Fin d)) s⟫_ℝ|
          ≤ ‖(w : ℝ → EuclideanSpace ℝ (Fin d)) s‖ * ‖(gInf : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖(w : ℝ → EuclideanSpace ℝ (Fin d)) s‖ * ‖gInf‖ :=
            mul_le_mul_of_nonneg_left hs (norm_nonneg _)
        _ = ‖gInf‖ * ‖(w : ℝ → EuclideanSpace ℝ (Fin d)) s‖ := mul_comm _ _
    have hint_lhs : IntegrableOn (fun s ↦ ⟪(w : ℝ → EuclideanSpace ℝ (Fin d)) s,
          (gInf : ℝ → EuclideanSpace ℝ (Fin d)) s⟫_ℝ) (Ioo 0 T) volume :=
      Integrable.mono' (w.integrableOn.norm.const_mul ‖gInf‖)
        (w.integrableOn.aestronglyMeasurable.inner (Lp.aestronglyMeasurable gInf)) h_ae_bd
    calc ∫ t in Ioo 0 T,
          ⟪(VectorIntervalBV.toLp2 hT w : ℝ → EuclideanSpace ℝ (Fin d)) t,
            (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ
        = ∫ t in Ioo 0 T,
            ⟪(w : ℝ → EuclideanSpace ℝ (Fin d)) t,
              (gInf : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ := h_int_eq
      _ ≤ ‖∫ t in Ioo 0 T, ⟪(w : ℝ → EuclideanSpace ℝ (Fin d)) t,
            (gInf : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ‖ := le_abs_self _
      _ ≤ ∫ t in Ioo 0 T, ‖⟪(w : ℝ → EuclideanSpace ℝ (Fin d)) t,
            (gInf : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo 0 T, ‖gInf‖ * ‖(w : ℝ → EuclideanSpace ℝ (Fin d)) t‖ :=
          integral_mono_ae hint_lhs.norm (w.integrableOn.norm.const_mul _) h_ae_bd
      _ = ‖gInf‖ * ∫ t in Ioo 0 T, ‖(w : ℝ → EuclideanSpace ℝ (Fin d)) t‖ :=
          integral_const_mul _ _
      _ = ‖gInf‖ * ‖w.toL1‖ := by rw [L1.norm_eq_integral_norm]
      _ ≤ (‖K_adj_inf‖ * ‖y‖) * ‖w.toL1‖ :=
          mul_le_mul_of_nonneg_right (K_adj_inf.le_opNorm y) (norm_nonneg _)
      _ = ‖K_adj_inf‖ * ‖w.toL1‖ := by rw [hy_norm, mul_one]

private lemma taylor_upper_bound' {F : Y → ℝ} {L : ℝ}
    (hF_diff : ContDiff ℝ 1 F) (hL : HasLipschitzGrad F L) (y w : Y) :
    F (y + w) - F y ≤ ⟪gradF F y, w⟫_ℝ + (L / 2) * ‖w‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ F (y + t • w)
  let g' : ℝ → ℝ := fun t ↦ ⟪gradF F (y + t • w), w⟫_ℝ
  have hF1 : Differentiable ℝ F := (contDiff_one_iff_fderiv.mp hF_diff).1
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ y + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add y
    dsimp only [g, g']
    rw [inner_gradF_eq_fderiv]
    exact (hF1 (y + t • w)).hasFDerivAt.comp_hasDerivAt t hγ
  have hg'_cont : Continuous g' :=
    ((continuous_gradF hF_diff).comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have h_ftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg'_cont.intervalIntegrable 0 1)
  let b : ℝ → ℝ := fun t ↦ ⟪gradF F y, w⟫_ℝ + L * ‖w‖ ^ 2 * t
  have hb_cont : Continuous b := by fun_prop
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ b t := fun t ht ↦ by
    have h_diff : g' t - ⟪gradF F y, w⟫_ℝ = ⟪gradF F (y + t • w) - gradF F y, w⟫_ℝ :=
      (inner_sub_left _ _ _).symm
    have h_cs : ⟪gradF F (y + t • w) - gradF F y, w⟫_ℝ ≤
        ‖gradF F (y + t • w) - gradF F y‖ * ‖w‖ := real_inner_le_norm _ _
    have h_lip : ‖gradF F (y + t • w) - gradF F y‖ ≤ L * (t * ‖w‖) := by
      refine (((hasLipschitzGrad_iff F L).mp hL).2 (y + t • w) y).trans ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have h_mul : ‖gradF F (y + t • w) - gradF F y‖ * ‖w‖ ≤ L * ‖w‖ ^ 2 * t := by
      calc ‖gradF F (y + t • w) - gradF F y‖ * ‖w‖
          ≤ (L * (t * ‖w‖)) * ‖w‖ := mul_le_mul_of_nonneg_right h_lip (norm_nonneg w)
        _ = L * ‖w‖ ^ 2 * t := by ring
    dsimp only [b]; linarith
  have h_int_le : (∫ t in (0 : ℝ)..1, g' t) ≤ ∫ t in (0 : ℝ)..1, b t :=
    intervalIntegral.integral_mono_on zero_le_one (hg'_cont.intervalIntegrable 0 1)
      (hb_cont.intervalIntegrable 0 1) hbound
  have hb_int : ∫ t in (0 : ℝ)..1, b t = ⟪gradF F y, w⟫_ℝ + (L / 2) * ‖w‖ ^ 2 := by
    let Fb : ℝ → ℝ := fun t ↦ ⟪gradF F y, w⟫_ℝ * t + (L / 2) * ‖w‖ ^ 2 * t ^ 2
    have hFb : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Fb (b t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ⟪gradF F y, w⟫_ℝ * s) ⟪gradF F y, w⟫_ℝ t := by
        simpa using (hasDerivAt_id t).const_mul ⟪gradF F y, w⟫_ℝ
      have h2 : HasDerivAt (fun s : ℝ ↦ (L / 2) * ‖w‖ ^ 2 * s ^ 2) (L * ‖w‖ ^ 2 * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa [sq, two_mul] using (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
        convert hsq.const_mul ((L / 2) * ‖w‖ ^ 2) using 1
        ring
      exact h1.add h2
    have h_ftc_b := intervalIntegral.integral_eq_sub_of_hasDerivAt hFb
      (hb_cont.intervalIntegrable 0 1)
    have hFb0 : Fb 0 = 0 := by simp [Fb]
    have hFb1 : Fb 1 = ⟪gradF F y, w⟫_ℝ + (L / 2) * ‖w‖ ^ 2 := by simp [Fb]
    linarith
  have hg0 : g 0 = F y := by simp [g]
  have hg1 : g 1 = F (y + w) := by simp [g]
  linarith

private lemma norm_obsOp_lumpedIterate_sub_le {hT : 0 < T} {β : ℝ} (hβ : 0 ≤ β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d} {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {R : ℝ}
    {c_lip c_q c₀_hat : ℝ} (hc_lip_pos : 0 < c_lip) (hc₀_hat_pos : 0 < c₀_hat)
    (h_lip_calK : ∀ (t₁ t₂ : Ioo (0 : ℝ) T) (v₁ v₂ : EuclideanSpace ℝ (Fin d)),
      ‖v₁‖ = 1 → ‖v₂‖ = 1 →
        ‖calK hT K (VectorMeasure.bvDirac t₁ v₁ - VectorMeasure.bvDirac t₂ v₂, 0)‖ ≤
          c_lip * (|(t₁ : ℝ) - (t₂ : ℝ)| + ‖v₁ - v₂‖))
    {A_k : ActiveSet T d} {c_k : EuclideanSpace ℝ (Fin d)}
    {i : Fin N} {vHat : ActiveJump T d} {s : ℝ} (hs_nn : 0 ≤ s)
    (h_q : ∑ i' : Fin N, ∑ j ∈ localActiveIdx A_k tBar R i',
        A_k.weight j * (|((A_k.jump j).pos : ℝ) - (tBar i' : ℝ)| +
          ‖(A_k.jump j).dir - optJumpDir hT K F β uBar tBar i'‖) ≤
      c_q * Real.sqrt (auxResidual hT K F β A_k c_k))
    (h_tot : A_k.totalWeight ≤ 2 * ‖uBar.derivMeasure‖)
    (h_tHat_bd : |(vHat.pos : ℝ) - (tBar i : ℝ)| +
        ‖vHat.dir - optJumpDir hT K F β uBar tBar i‖ ≤
      c₀_hat * Real.sqrt (primalResidual hT K F β (A_k.iterate hT c_k))) :
    ‖obsOp hT K (lumpedIterate hT A_k c_k tBar R i vHat s) -
      obsOp hT K (A_k.iterate hT c_k)‖ ≤
      s * (c_lip * (c_q + 2 * ‖uBar.derivMeasure‖ * c₀_hat)) *
        Real.sqrt (auxResidual hT K F β A_k c_k) := by
  let u_k := A_k.iterate hT c_k
  let uHat := lumpedIterate hT A_k c_k tBar R i vHat s
  let w_obs : Y := obsOp hT K uHat - obsOp hT K u_k
  have h_calK_w : w_obs = -calK hT K (u_k.derivMeasure - lumpedMeas A_k tBar R i vHat s, 0) := by
    have hu_rec : obsOp hT K u_k = calK hT K (u_k.derivMeasure, c_k) := by
      rw [calK_apply]
      have h1' : u_k = VectorIntervalBV.operatorB hT (u_k.derivMeasure, c_k) := by
        rw [← ActiveSet.meanValue_iterate hT A_k c_k,
          VectorIntervalBV.operatorB_derivMeasure_meanValue]
      rw [← h1']
    have huHat_rec : obsOp hT K uHat = calK hT K (lumpedMeas A_k tBar R i vHat s, c_k) := by
      dsimp only [uHat]; rw [calK_apply, lumpedIterate_def]
    dsimp only [w_obs]
    rw [huHat_rec, hu_rec, ← map_neg, ← map_sub]
    congr 1; ext1 <;> simp
  have h_eq_sum : u_k.derivMeasure - lumpedMeas A_k tBar R i vHat s =
      s • ∑ j ∈ localActiveIdx A_k tBar R i,
        A_k.weight j • ((A_k.jump j).toMeasure - vHat.toMeasure) := by
    rw [show u_k.derivMeasure = A_k.measure from ActiveSet.derivMeasure_iterate hT A_k c_k,
      sub_lumpedMeas]
    congr 1
    rw [localizedMeas_def, localizedWeight_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have h_calK_sum : w_obs = -s • ∑ j ∈ localActiveIdx A_k tBar R i,
      A_k.weight j • calK hT K ((A_k.jump j).toMeasure - vHat.toMeasure, 0) := by
    rw [h_calK_w, h_eq_sum]
    have h_pair1 : (s • ∑ j ∈ localActiveIdx A_k tBar R i,
          A_k.weight j • ((A_k.jump j).toMeasure - vHat.toMeasure),
          (0 : EuclideanSpace ℝ (Fin d))) =
        s • (∑ j ∈ localActiveIdx A_k tBar R i,
          A_k.weight j • ((A_k.jump j).toMeasure - vHat.toMeasure),
          (0 : EuclideanSpace ℝ (Fin d))) := by ext <;> simp
    rw [h_pair1, map_smul, neg_smul]
    congr 1
    have h_pair2 : (∑ j ∈ localActiveIdx A_k tBar R i,
          A_k.weight j • ((A_k.jump j).toMeasure - vHat.toMeasure),
          (0 : EuclideanSpace ℝ (Fin d))) =
        ∑ j ∈ localActiveIdx A_k tBar R i,
          A_k.weight j • (((A_k.jump j).toMeasure - vHat.toMeasure),
            (0 : EuclideanSpace ℝ (Fin d))) := by
      ext1
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rw [h_pair2, map_sum]
    exact congrArg (s • ·) (Finset.sum_congr rfl fun j _ ↦ map_smul (calK hT K) _ _)
  have h_each_lip : ∀ j ∈ localActiveIdx A_k tBar R i,
      ‖calK hT K ((A_k.jump j).toMeasure - vHat.toMeasure, 0)‖ ≤
        c_lip * ((|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| +
            ‖(A_k.jump j).dir - optJumpDir hT K F β uBar tBar i‖) +
          (|(vHat.pos : ℝ) - (tBar i : ℝ)| +
            ‖vHat.dir - optJumpDir hT K F β uBar tBar i‖)) := by
    intro j _
    have h_d : ‖calK hT K ((A_k.jump j).toMeasure - vHat.toMeasure, 0)‖ ≤
        c_lip * (|((A_k.jump j).pos : ℝ) - (vHat.pos : ℝ)| + ‖(A_k.jump j).dir - vHat.dir‖) := by
      simpa only [ActiveJump.toMeasure_def] using
        h_lip_calK (A_k.jump j).pos vHat.pos (A_k.jump j).dir vHat.dir
          (A_k.jump j).dir_norm vHat.dir_norm
    have ht_tri : |((A_k.jump j).pos : ℝ) - (vHat.pos : ℝ)| ≤
        |((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| + |(vHat.pos : ℝ) - (tBar i : ℝ)| := by
      rw [abs_sub_comm (vHat.pos : ℝ) (tBar i : ℝ)]
      exact abs_sub_le _ _ _
    have hv_tri : ‖(A_k.jump j).dir - vHat.dir‖ ≤
        ‖(A_k.jump j).dir - optJumpDir hT K F β uBar tBar i‖ +
          ‖vHat.dir - optJumpDir hT K F β uBar tBar i‖ := by
      rw [norm_sub_rev vHat.dir]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    exact h_d.trans (mul_le_mul_of_nonneg_left (by linarith) hc_lip_pos.le)
  have h_sum_lip : ‖∑ j ∈ localActiveIdx A_k tBar R i,
        A_k.weight j • calK hT K ((A_k.jump j).toMeasure - vHat.toMeasure, 0)‖ ≤
      c_lip * ((∑ j ∈ localActiveIdx A_k tBar R i,
          A_k.weight j * (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| +
            ‖(A_k.jump j).dir - optJumpDir hT K F β uBar tBar i‖)) +
        localizedWeight A_k tBar R i * (|(vHat.pos : ℝ) - (tBar i : ℝ)| +
          ‖vHat.dir - optJumpDir hT K F β uBar tBar i‖)) := by
    calc ‖∑ j ∈ localActiveIdx A_k tBar R i,
            A_k.weight j • calK hT K ((A_k.jump j).toMeasure - vHat.toMeasure, 0)‖
        ≤ ∑ j ∈ localActiveIdx A_k tBar R i,
            ‖A_k.weight j • calK hT K ((A_k.jump j).toMeasure - vHat.toMeasure, 0)‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ localActiveIdx A_k tBar R i,
            A_k.weight j * ‖calK hT K ((A_k.jump j).toMeasure - vHat.toMeasure, 0)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (A_k.weight_pos j).le]
      _ ≤ ∑ j ∈ localActiveIdx A_k tBar R i,
            A_k.weight j * (c_lip * ((|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| +
              ‖(A_k.jump j).dir - optJumpDir hT K F β uBar tBar i‖) +
            (|(vHat.pos : ℝ) - (tBar i : ℝ)| +
              ‖vHat.dir - optJumpDir hT K F β uBar tBar i‖))) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (h_each_lip j hj)
            (A_k.weight_pos j).le
      _ = c_lip * ((∑ j ∈ localActiveIdx A_k tBar R i,
              A_k.weight j * (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| +
                ‖(A_k.jump j).dir - optJumpDir hT K F β uBar tBar i‖)) +
            localizedWeight A_k tBar R i * (|(vHat.pos : ℝ) - (tBar i : ℝ)| +
              ‖vHat.dir - optJumpDir hT K F β uBar tBar i‖)) := by
          rw [localizedWeight_def, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h_single_le : ∑ j ∈ localActiveIdx A_k tBar R i,
        A_k.weight j * (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| +
          ‖(A_k.jump j).dir - optJumpDir hT K F β uBar tBar i‖) ≤
      c_q * Real.sqrt (auxResidual hT K F β A_k c_k) := by
    refine le_trans (Finset.single_le_sum
      (f := fun i' : Fin N ↦ ∑ j ∈ localActiveIdx A_k tBar R i',
        A_k.weight j * (|((A_k.jump j).pos : ℝ) - (tBar i' : ℝ)| +
          ‖(A_k.jump j).dir - optJumpDir hT K F β uBar tBar i'‖))
      (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (A_k.weight_pos j).le (add_nonneg (abs_nonneg _) (norm_nonneg _)))
      (Finset.mem_univ i)) h_q
  have h_loc_w_le : localizedWeight A_k tBar R i ≤ 2 * ‖uBar.derivMeasure‖ := by
    have h_sub : localizedWeight A_k tBar R i ≤ A_k.totalWeight := by
      rw [localizedWeight_def, ActiveSet.totalWeight_def]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ (A_k.weight_pos j).le
    exact h_sub.trans h_tot
  have h_tHat_bd' : |(vHat.pos : ℝ) - (tBar i : ℝ)| +
      ‖vHat.dir - optJumpDir hT K F β uBar tBar i‖ ≤
      c₀_hat * Real.sqrt (auxResidual hT K F β A_k c_k) :=
    h_tHat_bd.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (primalResidual_le_auxResidual hT K F hβ A_k c_k)) hc₀_hat_pos.le)
  have h_w_s : ‖w_obs‖ = s * ‖∑ j ∈ localActiveIdx A_k tBar R i,
      A_k.weight j • calK hT K ((A_k.jump j).toMeasure - vHat.toMeasure, 0)‖ := by
    rw [h_calK_sum, norm_smul, norm_neg, Real.norm_of_nonneg hs_nn]
  have h_comb1 : (∑ j ∈ localActiveIdx A_k tBar R i,
          A_k.weight j * (|((A_k.jump j).pos : ℝ) - (tBar i : ℝ)| +
            ‖(A_k.jump j).dir - optJumpDir hT K F β uBar tBar i‖)) +
        localizedWeight A_k tBar R i * (|(vHat.pos : ℝ) - (tBar i : ℝ)| +
          ‖vHat.dir - optJumpDir hT K F β uBar tBar i‖) ≤
      (c_q + 2 * ‖uBar.derivMeasure‖ * c₀_hat) * Real.sqrt (auxResidual hT K F β A_k c_k) := by
    have h_mul2 := mul_le_mul h_loc_w_le h_tHat_bd' (add_nonneg (abs_nonneg _) (norm_nonneg _))
      (mul_nonneg zero_le_two (norm_nonneg _))
    linarith
  change ‖w_obs‖ ≤ _
  rw [h_w_s]
  calc s * ‖∑ j ∈ localActiveIdx A_k tBar R i,
          A_k.weight j • calK hT K ((A_k.jump j).toMeasure - vHat.toMeasure, 0)‖
      ≤ s * (c_lip * ((c_q + 2 * ‖uBar.derivMeasure‖ * c₀_hat) *
          Real.sqrt (auxResidual hT K F β A_k c_k))) :=
        mul_le_mul_of_nonneg_left
          (h_sum_lip.trans (mul_le_mul_of_nonneg_left h_comb1 hc_lip_pos.le)) hs_nn
    _ = s * (c_lip * (c_q + 2 * ‖uBar.derivMeasure‖ * c₀_hat)) *
          Real.sqrt (auxResidual hT K F β A_k c_k) := by ring

/-- Refined local descent inequality: for all sufficiently large `k` and every `s ∈ [0, 1]`,
$$\widehat{r}_j(u_{k+1}) - \widehat{r}_j(u_k) \le \bigl(s^2 c_1 - s c_2\bigr) \widehat{r}_j(u_k),
\qquad c_2 = \frac{\min_i \bar{\mu}_i}{2 M_0}.$$ -/
theorem auxResidual_sub_le_lumped {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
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
    let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
    let μ_min := Finset.univ.inf' ⟨⟨0, h1.pos_N⟩, Finset.mem_univ _⟩ (optJumpWeight uBar tBar)
    let c₂ := μ_min / (2 * M₀)
    ∃ c₁ > 0, ∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k → ∀ s ∈ Icc (0 : ℝ) 1,
      auxResidual hT K F β (A (k + 1)) (c (k + 1)) - auxResidual hT K F β (A k) (c k) ≤
        (s ^ 2 * c₁ - s * c₂) * auxResidual hT K F β (A k) (c k) := by
  intro M₀ μ_min c₂
  have hM₀_pos : 0 < M₀ := sublevelNormBound_pos hT K F β h_unbdd (A 1) (c 1)
  obtain ⟨_, hμ_pos, _, hK_inf⟩ :=
    (nondegenerateSourceAssump2_iff hT K F β uBar tBar R θ₀ K_adj_inf).mp h2
  have hμ_min_pos : 0 < μ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hμ_pos i
  have hc₂_pos : 0 < c₂ := div_pos hμ_min_pos (by positivity)
  have h_bar_pos : 0 < ‖uBar.derivMeasure‖ :=
    norm_derivMeasure_pos_of_nondegenerateSource2 hβ hF_strict.convexOn hF_diff huBar h1 h2
  obtain ⟨c_lip, hc_lip_pos, h_lip_calK⟩ := calK_bvDirac_sub_bvDirac_norm_le (hT := hT) hK_inf
  obtain ⟨c_q, hc_q_pos, K_q, _, hK_q⟩ := localized_jump_dist_le_sqrt_auxResidual hβ hF_strict
    hF_diff h_unbdd hL huBar h1 hIsol h2 hseq
  obtain ⟨c₀_hat, hc₀_hat_pos, K_hat, _, hK_hat⟩ := exists_idx_tHat_dist_le_sqrt_primalResidual hβ
    hF_strict hF_diff h_unbdd hL huBar hA2 h1 hIsol h2 hseq
  obtain ⟨_, h_w_lim, _, h_tot_lim⟩ := tendsto_localizedMeas_and_weight hβ hF_strict hF_diff
    h_unbdd hL huBar h1 hIsol h2 hseq
  have h_ev_w : ∀ i : Fin N, ∀ᶠ k in atTop, μ_min / 2 ≤ localizedWeight (A k) tBar R i :=
    fun i ↦ ((h_w_lim i).eventually (Ioi_mem_nhds (by
      have hi_le : μ_min ≤ optJumpWeight uBar tBar i := Finset.inf'_le _ (Finset.mem_univ i)
      linarith))).mono fun _ hk ↦ hk.le
  obtain ⟨K_w, hK_w⟩ := eventually_atTop.mp (Filter.eventually_all.mpr h_ev_w)
  have h_ev_tot : ∀ᶠ k in atTop, (A k).totalWeight ≤ 2 * ‖uBar.derivMeasure‖ :=
    (h_tot_lim.eventually (Iio_mem_nhds (by linarith))).mono fun _ hk ↦ hk.le
  obtain ⟨K_tot, hK_tot⟩ := eventually_atTop.mp h_ev_tot
  have hL_pos : 0 < L := ((hasLipschitzGrad_iff F L).mp hL).1
  let C_obs : ℝ := c_lip * (c_q + 2 * ‖uBar.derivMeasure‖ * c₀_hat)
  let c₁ : ℝ := (L / 2) * C_obs ^ 2 + 1
  have hc₁_pos : 0 < c₁ := by positivity
  let K₀ : ℕ := max (max K_q K_hat) (max K_w (max K_tot 1))
  have hK₀_ge : 1 ≤ K₀ := (le_max_right K_tot 1).trans ((le_max_right K_w _).trans
    (le_max_right _ _))
  refine ⟨c₁, hc₁_pos, K₀, hK₀_ge, fun k hk s hs ↦ ?_⟩
  have hk1 : 1 ≤ k := hK₀_ge.trans hk
  let u_k := (A k).iterate hT (c k)
  let hT0_k := dualCurve_T_eq_zero_of_isPDAJSequence hF_strict.convexOn hF_diff hseq hk1
  let p_k := dualCurveC0 hT K F u_k hT0_k
  by_cases hle : ‖p_k‖ ≤ β
  · obtain ⟨hA_eq, hc_eq⟩ := step_eq_of_norm_le hF_strict.convexOn hF_diff hseq hk1 hle
    have hmin_k := isBVMinimizer_of_norm_dualCurve_le hβ hF_strict.convexOn hF_diff hseq hk1 hle
    have h_pair := toC0Dual_derivMeasure_eq hF_strict.convexOn hF_diff hseq hk1
    dsimp only at h_pair
    have h_dual_le : VectorMeasure.toC0Dual u_k.derivMeasure p_k ≤ ‖u_k.derivMeasure‖ * ‖p_k‖ :=
      (le_abs_self _).trans ((VectorMeasure.toC0Dual u_k.derivMeasure).le_opNorm p_k |>.trans_eq
        (by rw [VectorMeasure.norm_toC0Dual]))
    have h_chain : β * (A k).totalWeight ≤ β * ‖u_k.derivMeasure‖ := by
      calc β * (A k).totalWeight = VectorMeasure.toC0Dual u_k.derivMeasure p_k := h_pair.symm
        _ ≤ ‖u_k.derivMeasure‖ * ‖p_k‖ := h_dual_le
        _ ≤ ‖u_k.derivMeasure‖ * β := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = β * ‖u_k.derivMeasure‖ := mul_comm _ _
    have h_w_eq : ‖u_k.derivMeasure‖ = (A k).totalWeight :=
      le_antisymm (by rw [ActiveSet.derivMeasure_iterate]; exact (A k).norm_measure_le)
        (le_of_mul_le_mul_left h_chain hβ)
    have hr0 : auxResidual hT K F β (A k) (c k) = 0 := by
      rw [auxResidual_def, ← h_w_eq, ← bvObjective_def hT K F β u_k,
        bvObjective_eq_bvMinVal_of_isBVMinimizer hT K hmin_k, sub_self]
    rw [hA_eq, hc_eq, sub_self, hr0, mul_zero]
  · have hgt : β < ‖p_k‖ := lt_of_not_ge hle
    obtain ⟨hpos', μ_next, hmin, hA_eq⟩ :=
      step_subproblemMin_of_beta_lt hF_strict.convexOn hF_diff hseq hk1 hgt
    obtain ⟨i, hpos_k, _, h_tHat_bd⟩ :=
      hK_hat k hk1 ((le_max_right K_q K_hat).trans ((le_max_left _ _).trans hk))
    let vHat : ActiveJump T d :=
      ⟨tHat k, ‖dualCurve hT K F u_k (tHat k : ℝ)‖⁻¹ • dualCurve hT K F u_k (tHat k : ℝ), by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos_k.le), inv_mul_cancel₀ hpos_k.ne']⟩
    let vHat' : ActiveJump T d :=
      ⟨tHat k, ‖dualCurve hT K F u_k (tHat k : ℝ)‖⁻¹ • dualCurve hT K F u_k (tHat k : ℝ), by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos'.le), inv_mul_cancel₀ hpos'.ne']⟩
    have hvHat_eq : vHat' = vHat := rfl
    let μ_s := lumpedLocalWeight (A k) tBar R i s
    have hmin_le := ((isSubproblemMin_iff hT K F β _ _ _).mp hmin).2 μ_s (c k)
      (lumpedLocalWeight_nonneg (A k) tBar R i hs)
    have hμ_nn : ∀ j, 0 ≤ μ_next j := ((isSubproblemMin_iff hT K F β _ _ _).mp hmin).1
    have h_lhs_sub : subproblemObj hT K F β (Fin.snoc (A k).jump vHat') μ_next (c (k + 1)) =
        F (obsOp hT K ((A (k + 1)).iterate hT (c (k + 1)))) + β * (A (k + 1)).totalWeight := by
      rw [subproblemObj_def, hA_eq, totalWeight_pruneActiveSet _ hμ_nn, ActiveSet.iterate_def,
        measure_pruneActiveSet _ hμ_nn, calK_apply]
    have h_rhs_sub : subproblemObj hT K F β (Fin.snoc (A k).jump vHat') μ_s (c k) =
        F (obsOp hT K (lumpedIterate hT (A k) (c k) tBar R i vHat s)) + β * (A k).totalWeight := by
      rw [subproblemObj_def, hvHat_eq, sum_lumpedLocalWeight, lumpedIterate_def, lumpedMeas_def,
        calK_apply]
    let uHat := lumpedIterate hT (A k) (c k) tBar R i vHat s
    have h_diff_aux : auxResidual hT K F β (A (k + 1)) (c (k + 1)) -
        auxResidual hT K F β (A k) (c k) ≤ F (obsOp hT K uHat) - F (obsOp hT K u_k) := by
      rw [auxResidual_def, auxResidual_def]; linarith
    let w_obs : Y := obsOp hT K uHat - obsOp hT K u_k
    have h_taylor := taylor_upper_bound' hF_diff hL (obsOp hT K u_k) w_obs
    rw [show obsOp hT K u_k + w_obs = obsOp hT K uHat by simp [w_obs]] at h_taylor
    have h_calK_w : w_obs =
        -calK hT K (u_k.derivMeasure - lumpedMeas (A k) tBar R i vHat s, 0) := by
      have hu_rec : obsOp hT K u_k = calK hT K (u_k.derivMeasure, c k) := by
        rw [calK_apply]
        have h1' : u_k = VectorIntervalBV.operatorB hT (u_k.derivMeasure, c k) := by
          rw [← ActiveSet.meanValue_iterate hT (A k) (c k),
            VectorIntervalBV.operatorB_derivMeasure_meanValue]
        rw [← h1']
      have huHat_rec : obsOp hT K uHat = calK hT K (lumpedMeas (A k) tBar R i vHat s, c k) := by
        dsimp only [uHat]; rw [calK_apply, lumpedIterate_def]
      dsimp only [w_obs]; rw [huHat_rec, hu_rec, ← map_neg, ← map_sub]
      congr 1; ext1 <;> simp
    have h_lin_term : ⟪gradF F (obsOp hT K u_k), w_obs⟫_ℝ =
        -s * localizedWeight (A k) tBar R i * (‖p_k‖ - β) := by
      rw [h_calK_w, inner_neg_right, inner_gradF_calK_zero_eq_neg_toC0Dual hT K F u_k hT0_k,
        neg_neg]
      exact toC0Dual_sub_lumpedMeas hF_strict.convexOn hF_diff hseq hk1 hpos_k tBar R i s
    have hbdd := bddBelow_range_bvObjective hT hβ.le K hF_strict.convexOn hF_diff h_unbdd
    have hr_nn := auxResidual_nonneg hT K hβ.le hbdd (A k) (c k)
    have h_gap := auxResidual_le_mul_norm_dualCurve_sub hT hβ K hF_strict.convexOn hF_diff h_unbdd
      hseq hk1
    dsimp only at h_gap
    have h_gap' : auxResidual hT K F β (A k) (c k) ≤ M₀ * (‖p_k‖ - β) :=
      h_gap.2.trans_eq (by rw [max_eq_left (sub_nonneg.mpr hgt.le)])
    have hw_loc_ge : μ_min / 2 ≤ localizedWeight (A k) tBar R i :=
      hK_w k ((le_max_left K_w _).trans ((le_max_right _ _).trans hk)) i
    have h_lin_bound : -s * localizedWeight (A k) tBar R i * (‖p_k‖ - β) ≤
        -s * c₂ * auxResidual hT K F β (A k) (c k) := by
      have h1' := mul_le_mul_of_nonneg_right hw_loc_ge (sub_nonneg.mpr hgt.le)
      have h2' : auxResidual hT K F β (A k) (c k) / M₀ ≤ ‖p_k‖ - β :=
        (div_le_iff₀' hM₀_pos).mpr h_gap'
      have h3' : c₂ * auxResidual hT K F β (A k) (c k) ≤
          localizedWeight (A k) tBar R i * (‖p_k‖ - β) := by
        calc c₂ * auxResidual hT K F β (A k) (c k)
            = (μ_min / 2) * (auxResidual hT K F β (A k) (c k) / M₀) := by dsimp only [c₂]; ring
          _ ≤ (μ_min / 2) * (‖p_k‖ - β) := mul_le_mul_of_nonneg_left h2' (by positivity)
          _ ≤ localizedWeight (A k) tBar R i * (‖p_k‖ - β) := h1'
      linarith [mul_le_mul_of_nonneg_left h3' hs.1]
    have h_w_norm : ‖w_obs‖ ≤ s * C_obs * Real.sqrt (auxResidual hT K F β (A k) (c k)) :=
      norm_obsOp_lumpedIterate_sub_le hβ.le hc_lip_pos hc₀_hat_pos h_lip_calK hs.1
        (hK_q k ((le_max_left K_q K_hat).trans ((le_max_left _ _).trans hk)))
        (hK_tot k ((le_max_left K_tot 1).trans ((le_max_right K_w _).trans
          ((le_max_right _ _).trans hk))))
        h_tHat_bd
    have h_quad_bound : (L / 2) * ‖w_obs‖ ^ 2 ≤
        (s ^ 2 * c₁) * auxResidual hT K F β (A k) (c k) := by
      have h_sq1 := pow_le_pow_left₀ (norm_nonneg _) h_w_norm 2
      rw [mul_pow, Real.sq_sqrt hr_nn] at h_sq1
      have h_sq2 := mul_le_mul_of_nonneg_left h_sq1 (div_nonneg hL_pos.le zero_le_two)
      have hle_c1 : (L / 2) * C_obs ^ 2 ≤ c₁ := by dsimp only [c₁]; linarith
      calc (L / 2) * ‖w_obs‖ ^ 2
          ≤ (L / 2) * ((s * C_obs) ^ 2 * auxResidual hT K F β (A k) (c k)) := h_sq2
        _ = s ^ 2 * ((L / 2) * C_obs ^ 2) * auxResidual hT K F β (A k) (c k) := by ring
        _ ≤ (s ^ 2 * c₁) * auxResidual hT K F β (A k) (c k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_c1 (sq_nonneg s)) hr_nn
    calc auxResidual hT K F β (A (k + 1)) (c (k + 1)) - auxResidual hT K F β (A k) (c k)
        ≤ F (obsOp hT K uHat) - F (obsOp hT K u_k) := h_diff_aux
      _ ≤ ⟪gradF F (obsOp hT K u_k), w_obs⟫_ℝ + (L / 2) * ‖w_obs‖ ^ 2 := h_taylor
      _ ≤ -s * c₂ * auxResidual hT K F β (A k) (c k) +
            (s ^ 2 * c₁) * auxResidual hT K F β (A k) (c k) := by
          rw [h_lin_term]; exact add_le_add h_lin_bound h_quad_bound
      _ = (s ^ 2 * c₁ - s * c₂) * auxResidual hT K F β (A k) (c k) := by ring

/-- Minimized form of the refined local descent inequality over `s ∈ [0, 1]`. -/
theorem auxResidual_sub_le_min_lumped {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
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
    let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
    let μ_min := Finset.univ.inf' ⟨⟨0, h1.pos_N⟩, Finset.mem_univ _⟩ (optJumpWeight uBar tBar)
    let c₂ := μ_min / (2 * M₀)
    ∃ c₁ > 0, ∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k →
      auxResidual hT K F β (A (k + 1)) (c (k + 1)) - auxResidual hT K F β (A k) (c k) ≤
        sInf ((fun s : ℝ ↦ (s ^ 2 * c₁ - s * c₂) * auxResidual hT K F β (A k) (c k)) ''
          Icc (0 : ℝ) 1) := by
  intro M₀ μ_min c₂
  obtain ⟨c₁, hc₁, K₀, hK₀_ge, hK₀⟩ := auxResidual_sub_le_lumped hβ hF_strict hF_diff h_unbdd hL
    huBar hA2 h1 hIsol h2 hseq
  refine ⟨c₁, hc₁, K₀, hK₀_ge, fun k hk ↦ ?_⟩
  refine le_csInf ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hK₀ k hk s hs

/-- **Linear convergence of residuals**: under strict convexity, radial unboundedness, Lipschitz
gradient, local strong convexity around `K uBar`, and both nondegeneracy source conditions, there
exist `ζ ∈ (0, 1)`, `C_lin > 0`, and `K₀ ≥ 1` such that
$$r_j(u_k) \le \widehat{r}_j(u_k) \le C_{\mathrm{lin}} \zeta^k \quad \forall k \ge K_0.$$ -/
theorem auxResidual_le_linear_of_nondegenerate {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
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
    ∃ (ζ : ℝ) (C_lin : ℝ) (K₀ : ℕ), 0 < ζ ∧ ζ < 1 ∧ 0 < C_lin ∧ 1 ≤ K₀ ∧
      ∀ k : ℕ, K₀ ≤ k →
        primalResidual hT K F β ((A k).iterate hT (c k)) ≤ auxResidual hT K F β (A k) (c k) ∧
        auxResidual hT K F β (A k) (c k) ≤ C_lin * ζ ^ k := by
  let M₀ := sublevelNormBound hT K F β h_unbdd (A 1) (c 1)
  let μ_min := Finset.univ.inf' ⟨⟨0, h1.pos_N⟩, Finset.mem_univ _⟩ (optJumpWeight uBar tBar)
  let c₂ := μ_min / (2 * M₀)
  have hM₀_pos : 0 < M₀ := sublevelNormBound_pos hT K F β h_unbdd (A 1) (c 1)
  obtain ⟨_, hμ_pos, _, _⟩ :=
    (nondegenerateSourceAssump2_iff hT K F β uBar tBar R θ₀ K_adj_inf).mp h2
  have hμ_min_pos : 0 < μ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hμ_pos i
  have hc₂_pos : 0 < c₂ := div_pos hμ_min_pos (by positivity)
  obtain ⟨c₁, hc₁_pos, K₀, hK₀_ge, hK₀⟩ := auxResidual_sub_le_lumped hβ hF_strict hF_diff h_unbdd hL
    huBar hA2 h1 hIsol h2 hseq
  let s₀ : ℝ := min 1 (c₂ / (2 * c₁))
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  let γ_step : ℝ := (c₂ / 2) * s₀
  have hγ_pos : 0 < γ_step := mul_pos (half_pos hc₂_pos) (lt_min zero_lt_one (by positivity))
  let ζ : ℝ := max (1 / 2) (1 - γ_step)
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hζ_lt : ζ < 1 := max_lt (by norm_num) (by linarith)
  let Δ : ℕ → ℝ := fun k ↦ auxResidual hT K F β (A k) (c k)
  have hbdd : BddBelow (Set.range (bvObjective hT K F β)) :=
    bddBelow_range_bvObjective hT hβ.le K hF_strict.convexOn hF_diff h_unbdd
  have hΔ_nn : ∀ j ≥ K₀, 0 ≤ Δ j := fun j _ ↦ auxResidual_nonneg hT K hβ.le hbdd (A j) (c j)
  have h_quad_val : s₀ ^ 2 * c₁ - s₀ * c₂ ≤ -γ_step := by
    rcases le_or_gt (1 : ℝ) (c₂ / (2 * c₁)) with hle | hgt
    · have hs_eq : s₀ = 1 := min_eq_left hle
      have hc1_le : c₁ ≤ c₂ / 2 := by
        rw [le_div_iff₀ (by positivity)] at hle
        linarith
      have hγ_eq : γ_step = c₂ / 2 := by dsimp only [γ_step]; rw [hs_eq, mul_one]
      rw [hs_eq, hγ_eq]; linarith
    · have hs_eq : s₀ = c₂ / (2 * c₁) := min_eq_right hgt.le
      have halg : s₀ ^ 2 * c₁ - s₀ * c₂ = -(c₂ / 2) * s₀ := by
        rw [hs_eq]; field_simp [hc₁_pos.ne']; ring
      rw [halg]; dsimp only [γ_step]; linarith
  have h_step : ∀ j ≥ K₀, (1 - ζ) * Δ j ≤ Δ j - Δ (j + 1) := fun j hj ↦ by
    have h1' := hK₀ j hj s₀ hs₀
    have h2' : (s₀ ^ 2 * c₁ - s₀ * c₂) * Δ j ≤ -γ_step * Δ j :=
      mul_le_mul_of_nonneg_right h_quad_val (hΔ_nn j hj)
    have h3' : 1 - ζ ≤ γ_step := by
      have hle : 1 - γ_step ≤ ζ := le_max_right _ _
      linarith
    have h4' : -γ_step * Δ j ≤ -(1 - ζ) * Δ j := by
      have := mul_le_mul_of_nonneg_right h3' (hΔ_nn j hj)
      linarith
    change Δ (j + 1) - Δ j ≤ (s₀ ^ 2 * c₁ - s₀ * c₂) * Δ j at h1'
    linarith
  let C_lin : ℝ := max (Δ K₀) 1 / ζ ^ K₀
  have hC_pos : 0 < C_lin := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (pow_pos hζ_pos K₀)
  refine ⟨ζ, C_lin, K₀, hζ_pos, hζ_lt, hC_pos, hK₀_ge, fun k hk ↦ ?_⟩
  refine ⟨primalResidual_le_auxResidual hT K F hβ.le (A k) (c k), ?_⟩
  have hdesc := Optimization.linear_descent_le_pow hΔ_nn h_step hk
  rw [sub_sub_cancel] at hdesc
  have hpow_eq : ζ ^ (k - K₀) * ζ ^ K₀ = ζ ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  calc Δ k ≤ ζ ^ (k - K₀) * Δ K₀ := hdesc
    _ ≤ ζ ^ (k - K₀) * max (Δ K₀) 1 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hζ_pos.le _)
    _ = C_lin * ζ ^ k := by
        dsimp only [C_lin]
        rw [div_mul_eq_mul_div, ← hpow_eq, ← mul_assoc, mul_div_assoc,
          div_self (pow_pos hζ_pos K₀).ne', mul_one, mul_comm]

end RefinedDescentAndLinearRate

end Papers.arxiv_2106_00633

end
