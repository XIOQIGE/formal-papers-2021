module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "A Unified Convergence Rate
   Analysis of The Accelerated Smoothed Gap Reduction Algorithm", arXiv:2104.01314 (v2),
   https://arxiv.org/abs/2104.01314. Original paper copyright (c) 2021 Quoc Tran-Dinh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01314.SaddleSmoothing
public import Papers.arxiv_2104_01314.SequenceLemmas

/-!
# Unified ASGARD+ Primal-Dual Algorithm, One-Step Descent, and Lyapunov Reduction

Formalization of Section 3.1 and Appendix 2 of Quoc Tran-Dinh, *A Unified Convergence Rate
Analysis of The Accelerated Smoothed Gap Reduction Algorithm* (`arXiv:2104.01314v2`), on real
inner product and Hilbert spaces `E` and `F`.

## Main declarations

* **Primal–dual proximal update & one-step descent**:
  `Papers.arxiv_2104_01314.asgardDualStep`,
  `Papers.arxiv_2104_01314.asgardDualStep_eq_smoothedGrad`,
  `Papers.arxiv_2104_01314.fenchelConjugate_asgardDualStep_ne_top`,
  `Papers.arxiv_2104_01314.asgardPrimalStep`,
  `Papers.arxiv_2104_01314.apply_asgardPrimalStep_ne_top`,
  `Papers.arxiv_2104_01314.smul_sub_mem_subdifferential_asgardPrimalStep`,
  `Papers.arxiv_2104_01314.smoothedPrimal_asgardPrimalStep_le_same_beta`,
  `Papers.arxiv_2104_01314.smoothedPrimal_asgardPrimalStep_le`,
  `Papers.arxiv_2104_01314.smoothedPrimal_asgardPrimalStep_le_div`.
* **ASGARD+ parameter schedules, state trajectory & feasibility invariance**:
  `Papers.arxiv_2104_01314.asgardL`, `Papers.arxiv_2104_01314.asgardL_zero`,
  `Papers.arxiv_2104_01314.asgardL_pos`,
  `Papers.arxiv_2104_01314.one_div_mul_norm_apply_sq_le_asgardL`,
  `Papers.arxiv_2104_01314.asgardL_le_asgardL_succ`,
  `Papers.arxiv_2104_01314.asgardMSucc`, `Papers.arxiv_2104_01314.one_le_asgardMSucc`,
  `Papers.arxiv_2104_01314.asgardEtaSucc`, `Papers.arxiv_2104_01314.AsgardState`,
  `Papers.arxiv_2104_01314.asgardState`, `Papers.arxiv_2104_01314.asgardState_x_ne_top`,
  `Papers.arxiv_2104_01314.asgardState_y_ne_top`,
  `Papers.arxiv_2104_01314.asgardState_yTilde_ne_top`.
* **Lyapunov function, recursive contraction & convergence conversions**:
  `Papers.arxiv_2104_01314.asgardLyapunov`,
  `Papers.arxiv_2104_01314.asgardLyapunov_eq_div`,
  `Papers.arxiv_2104_01314.smoothedPrimal_sub_saddleLagrangian_le_asgardLyapunov`,
  `Papers.arxiv_2104_01314.asgardLyapunov_one_le`,
  `Papers.arxiv_2104_01314.asgardLyapunov_one_le_of_tau_zero_eq_one`,
  `Papers.arxiv_2104_01314.asgardLyapunov_one_le_of_tau_zero_eq_one_mu_zero`,
  `Papers.arxiv_2104_01314.asgardLyapunov_succ_le`,
  `Papers.arxiv_2104_01314.asgardLyapunov_le_stepProdOneSub_mul_one`,
  `Papers.arxiv_2104_01314.saddleLagrangian_sub_le_asgardLyapunov_add`,
  `Papers.arxiv_2104_01314.gapFunc_asgardState_le_add_sup_norm_sq`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_le_asgardLyapunov_add`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_le_asgardLyapunov_add`,
  `Papers.arxiv_2104_01314.neg_saddleLagrangian_le_toReal_dualObj`,
  `Papers.arxiv_2104_01314.exists_subgrad_and_toReal_dualObj_sub_le_asgardLyapunov_add`.

## Source correspondence

Anchored to `OptLetter2021_Revision_June.tex` (`arXiv:2104.01314v2`):
* `\eqref{eq:prox_grad_step0}` (Section 3.1, lines 355–360):
  `Papers.arxiv_2104_01314.asgardDualStep`, `Papers.arxiv_2104_01314.asgardPrimalStep`.
* `\label{le:descent_pro}`, `\eqref{eq:key_est00_a}` (Section 3.1, lines 369–384) and Appendix
  2, `\eqref{eq:proof_est1}`–`\eqref{eq:proof4}` (lines 1074–1189):
  `Papers.arxiv_2104_01314.smoothedPrimal_asgardPrimalStep_le_same_beta`,
  `Papers.arxiv_2104_01314.smoothedPrimal_asgardPrimalStep_le`,
  `Papers.arxiv_2104_01314.smoothedPrimal_asgardPrimalStep_le_div`.
* `\eqref{eq:prox_grad_scheme}`, `\eqref{eq:Lk_m_k}`, and `\label{alg:A1}` (Section 3.1,
  lines 389–395, 412–416, 439–468): `Papers.arxiv_2104_01314.asgardL`,
  `Papers.arxiv_2104_01314.asgardMSucc`, `Papers.arxiv_2104_01314.asgardEtaSucc`,
  `Papers.arxiv_2104_01314.AsgardState`, `Papers.arxiv_2104_01314.asgardState`,
  `Papers.arxiv_2104_01314.asgardState_x_ne_top`,
  `Papers.arxiv_2104_01314.asgardState_y_ne_top`,
  `Papers.arxiv_2104_01314.asgardState_yTilde_ne_top`.
* `\eqref{eq:lyapunov_func1}`, `\eqref{eq:param_cond}`,
  `\eqref{eq:key_est1_ncvx}` (Section 3.1, lines 398–431) and Appendix 2,
  `\label{apdx:le:maintain_gap_reduction1}` (lines 1194–1232):
  `Papers.arxiv_2104_01314.asgardLyapunov`,
  `Papers.arxiv_2104_01314.asgardLyapunov_eq_div`,
  `Papers.arxiv_2104_01314.asgardLyapunov_one_le`,
  `Papers.arxiv_2104_01314.asgardLyapunov_succ_le`,
  `Papers.arxiv_2104_01314.asgardLyapunov_le_stepProdOneSub_mul_one`.
* Lyapunov-to-criterion reductions in Section 3.2–3.4 (`lines 520–557, 615–624, 675–687`):
  `Papers.arxiv_2104_01314.saddleLagrangian_sub_le_asgardLyapunov_add`,
  `Papers.arxiv_2104_01314.gapFunc_asgardState_le_add_sup_norm_sq`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_le_asgardLyapunov_add`,
  `Papers.arxiv_2104_01314.exists_subgrad_and_toReal_dualObj_sub_le_asgardLyapunov_add`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2104_01314

/-! ### Primal–dual proximal update and one-iteration descent estimate -/

section PrimalDualStep

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Dual proximal update `y⁺ = prox_{g⋆ / β}(yDot + (1 / β) • K xHat)` of ASGARD+. -/
def asgardDualStep (g : F → EReal) (K : E →L[ℝ] F) (yDot : F) (β : ℝ) (xHat : E) : F :=
  TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ F) g) (Real.toNNReal (1 / β))
    (yDot + (1 / β) • K xHat)

theorem asgardDualStep_def (g : F → EReal) (K : E →L[ℝ] F) (yDot : F) (β : ℝ) (xHat : E) :
    asgardDualStep g K yDot β xHat =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ F) g) (Real.toNNReal (1 / β))
        (yDot + (1 / β) • K xHat) := by rfl

@[simp, grind =]
theorem asgardDualStep_eq_smoothedGrad (g : F → EReal) (K : E →L[ℝ] F) (yDot : F) (β : ℝ)
    (xHat : E) :
    asgardDualStep g K yDot β xHat = smoothedGrad g β yDot (K xHat) := by
  rw [asgardDualStep_def, ← smoothedGrad_def]

/-- Dual domain feasibility `g⋆(y⁺) ≠ ⊤` of the ASGARD+ dual proximal step when `g` is proper,
closed, and convex and `β > 0`. -/
theorem fenchelConjugate_asgardDualStep_ne_top [CompleteSpace F] {g : F → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F) (yDot : F) {β : ℝ} (hβ : 0 < β)
    (xHat : E) :
    TauCeti.fenchelConjugate (innerₗ F) g (asgardDualStep g K yDot β xHat) ≠ ⊤ := by
  rw [asgardDualStep_eq_smoothedGrad]
  exact fenchelConjugate_smoothedGrad_ne_top hg hβ yDot (K xHat)

/-- Primal proximal-gradient update `x⁺ = prox_{f / L}(xHat - (1 / L) • K† yNext)` of ASGARD+. -/
def asgardPrimalStep [CompleteSpace E] [CompleteSpace F] (f : E → EReal) (K : E →L[ℝ] F)
    (L : ℝ) (xHat : E) (yNext : F) : E :=
  TauCeti.proximalMap f (Real.toNNReal (1 / L))
    (xHat - (1 / L) • ContinuousLinearMap.adjoint K yNext)

theorem asgardPrimalStep_def [CompleteSpace E] [CompleteSpace F] (f : E → EReal)
    (K : E →L[ℝ] F) (L : ℝ) (xHat : E) (yNext : F) :
    asgardPrimalStep f K L xHat yNext =
      TauCeti.proximalMap f (Real.toNNReal (1 / L))
        (xHat - (1 / L) • ContinuousLinearMap.adjoint K yNext) := by rfl

/-- Primal domain feasibility `f(x⁺) ≠ ⊤` of `asgardPrimalStep` when `f` is proper, closed, and
convex and `L > 0`. -/
theorem apply_asgardPrimalStep_ne_top [CompleteSpace E] [CompleteSpace F] {f : E → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (K : E →L[ℝ] F) {L : ℝ} (hL : 0 < L) (xHat : E)
    (yNext : F) :
    f (asgardPrimalStep f K L xHat yNext) ≠ ⊤ := by
  have hγ : 0 < Real.toNNReal (1 / L) := by simp [hL]
  rw [asgardPrimalStep_def]
  exact TauCeti.apply_proximalMap_ne_top (isProper_of_inGamma0 hf) hf.convex_epigraph
    hf.lowerSemicontinuous hγ (xHat - (1 / L) • ContinuousLinearMap.adjoint K yNext)

/-- First-order subdifferential optimality `L • (xHat - x⁺) - K† yNext ∈ ∂f(x⁺)` for the primal
proximal update when `f` is proper, closed, and convex and `L > 0`. -/
theorem smul_sub_mem_subdifferential_asgardPrimalStep [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} (hf : VariationalAnalysis.InGamma0 f) (K : E →L[ℝ] F) {L : ℝ} (hL : 0 < L)
    (xHat : E) (yNext : F) :
    L • (xHat - asgardPrimalStep f K L xHat yNext) - ContinuousLinearMap.adjoint K yNext ∈
      TauCeti.subdifferential (innerₗ E) f (asgardPrimalStep f K L xHat yNext) := by
  have hγ : 0 < Real.toNNReal (1 / L) := by simp [hL]
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential (isProper_of_inGamma0 hf)
    hf.convex_epigraph hf.lowerSemicontinuous hγ
    (xHat - (1 / L) • ContinuousLinearMap.adjoint K yNext)
  rw [← asgardPrimalStep_def, Real.coe_toNNReal (1 / L) (by positivity), one_div, inv_inv] at hmem
  have heq :
      L • (xHat - L⁻¹ • ContinuousLinearMap.adjoint K yNext -
          asgardPrimalStep f K L xHat yNext) =
        L • (xHat - asgardPrimalStep f K L xHat yNext) - ContinuousLinearMap.adjoint K yNext := by
    rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]; module
  exact heq ▸ hmem

private lemma mul_inner_combo_sub_norm_sq (L τ : ℝ) (xNext xHat xCurr x : E) :
    L * ((1 - τ) * ⟪xNext - xHat, xCurr - xHat⟫ + τ * ⟪xNext - xHat, x - xHat⟫) -
        L * ‖xNext - xHat‖ ^ 2 =
      L / 2 * ‖xHat - (1 - τ) • xCurr - τ • x‖ ^ 2 -
        L / 2 * ‖xNext - (1 - τ) • xCurr - τ • x‖ ^ 2 -
        L / 2 * ‖xNext - xHat‖ ^ 2 := by
  set a : E := xNext - xHat
  set b : E := xHat - (1 - τ) • xCurr - τ • x
  have hcomb : (1 - τ) • (xCurr - xHat) + τ • (x - xHat) = -b := by
    simp only [b, smul_sub, sub_smul, one_smul]; abel
  have hab : a + b = xNext - (1 - τ) • xCurr - τ • x := by
    simp only [a, b]; abel
  have hinner :
      (1 - τ) * ⟪a, xCurr - xHat⟫ + τ * ⟪a, x - xHat⟫ = -⟪a, b⟫ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_neg_right]
  have hsq : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_add_sq_real a b
  rw [hinner, ← hab]
  linear_combination (L / 2) * hsq

private lemma mul_sq_norm_one_div_smul_sub_eq {τ : ℝ} (hτ : τ ≠ 0) (u x : E) :
    τ ^ 2 * ‖(1 / τ) • u - x‖ ^ 2 = ‖u - τ • x‖ ^ 2 := by
  have hx : (1 / τ) • u - x = (1 / τ) • (u - τ • x) := by
    rw [smul_sub, smul_smul, one_div_mul_cancel hτ, one_smul]
  rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div_pow, ← mul_assoc,
    mul_one_div_cancel (pow_ne_zero 2 hτ), one_mul]

private lemma smoothedPrimal_asgardPrimalStep_le_pointwise [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : E →L[ℝ] F) {μf μg : ℝ}
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (yDot : F) {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) (xHat : E) {z : E} (hz : f z ≠ ⊤) :
    smoothedPrimal f g K β yDot
        (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat)) ≤
      (f z).toReal + smoothedFunc g β yDot (K xHat) +
        ⟪smoothedGrad g β yDot (K xHat), K z - K xHat⟫ +
        L * ⟪asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - xHat, z - xHat⟫ -
        L * ‖asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - xHat‖ ^ 2 +
        1 / (2 * (μg + β)) *
          ‖K (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - xHat)‖ ^ 2 -
        μf / 2 * ‖z - asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat)‖ ^ 2 := by
  set yNext := asgardDualStep g K yDot β xHat
  set xNext := asgardPrimalStep f K L xHat yNext
  have hy_eq : yNext = smoothedGrad g β yDot (K xHat) :=
    asgardDualStep_eq_smoothedGrad g K yDot β xHat
  have hsub := smul_sub_mem_subdifferential_asgardPrimalStep hf K hL xHat yNext
  have hf_ineq := hf_sc.toReal_add_inner_add_sq_le hsub hz
  have hinner_f :
      ⟪z - xNext, L • (xHat - xNext) - ContinuousLinearMap.adjoint K yNext⟫ =
        -L * ⟪xNext - xHat, z - xHat⟫ + L * ‖xNext - xHat‖ ^ 2 -
          ⟪smoothedGrad g β yDot (K xHat), K z - K xNext⟫ := by
    rw [inner_sub_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      map_sub, hy_eq, real_inner_comm (K z - K xNext) (smoothedGrad g β yDot (K xHat))]
    have hsplit : z - xNext = (z - xHat) - (xNext - xHat) := by abel
    have hxh : xHat - xNext = -(xNext - xHat) := by abel
    rw [hsplit, hxh, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm (z - xHat) (xNext - xHat)]
    ring
  have hg_ineq := smoothedFunc_le_add_inner_add_sq hg hβ hμg hg_sc yDot (K xHat) (K xNext)
  rw [← map_sub, show β + μg = μg + β by ring] at hg_ineq
  have hinner_g :
      ⟪smoothedGrad g β yDot (K xHat), K z - K xNext⟫ +
          ⟪smoothedGrad g β yDot (K xHat), K (xNext - xHat)⟫ =
        ⟪smoothedGrad g β yDot (K xHat), K z - K xHat⟫ := by
    rw [← inner_add_right, map_sub, sub_add_sub_cancel]
  rw [smoothedPrimal_apply]
  change (f xNext).toReal + smoothedFunc g β yDot (K xNext) ≤ _
  linarith

/-- **Same-`β` one-step primal–dual descent inequality**: for proper closed convex `f` and `g`,
`μf`-strongly convex `f`, `μg`-strongly convex `g⋆` (`μg ≥ 0`), `β > 0`, `L > 0`, `τ ∈ [0, 1]`,
and `xCurr, x ∈ dom(f)`, the primal–dual proximal step `(y⁺, x⁺)` satisfies the one-iteration upper
bound retaining both the primal gradient residual `‖∇_u g_β(K xHat, yDot) - yDot‖ ^ 2` and the
two-point gradient difference `‖∇_u g_β(K xHat, yDot) - ∇_u g_β(K xCurr, yDot)‖ ^ 2`. -/
theorem smoothedPrimal_asgardPrimalStep_le_same_beta [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : E →L[ℝ] F) {μf μg : ℝ}
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (yDot : F) {β L τ : ℝ} (hβ : 0 < β) (hL : 0 < L) (hτ : τ ∈ Set.Icc 0 1)
    (xHat : E) {xCurr x : E} (hxCurr : f xCurr ≠ ⊤) (hx : f x ≠ ⊤) :
    smoothedPrimal f g K β yDot
        (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat)) ≤
      (1 - τ) * smoothedPrimal f g K β yDot xCurr +
        τ * saddleLagrangian f g K x (asgardDualStep g K yDot β xHat) +
        L / 2 * ‖xHat - (1 - τ) • xCurr - τ • x‖ ^ 2 -
        μf * (1 - τ) * τ / 2 * ‖x - xCurr‖ ^ 2 -
        (L + μf) / 2 *
          ‖asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) -
              (1 - τ) • xCurr - τ • x‖ ^ 2 -
        L / 2 *
          ‖asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - xHat‖ ^ 2 +
        1 / (2 * (μg + β)) *
          ‖K (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - xHat)‖ ^ 2 -
        τ * β / 2 * ‖smoothedGrad g β yDot (K xHat) - yDot‖ ^ 2 -
        (1 - τ) * (μg + β) / 2 *
          ‖smoothedGrad g β yDot (K xHat) - smoothedGrad g β yDot (K xCurr)‖ ^ 2 := by
  set yNext := asgardDualStep g K yDot β xHat
  set xNext := asgardPrimalStep f K L xHat yNext
  have hτ0 : 0 ≤ τ := hτ.1
  have hτ1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have hp_curr := smoothedPrimal_asgardPrimalStep_le_pointwise hf hg K hf_sc hμg hg_sc yDot
    hβ hL xHat hxCurr
  have hp_x := smoothedPrimal_asgardPrimalStep_le_pointwise hf hg K hf_sc hμg hg_sc yDot
    hβ hL xHat hx
  have hg_curr := smoothedFunc_add_inner_add_le hg hβ hg_sc yDot (K xHat) (K xCurr)
  rw [show β + μg = μg + β by ring] at hg_curr
  have hg_x :
      (f x).toReal + smoothedFunc g β yDot (K xHat) +
          ⟪smoothedGrad g β yDot (K xHat), K x - K xHat⟫ =
        saddleLagrangian f g K x yNext -
          β / 2 * ‖smoothedGrad g β yDot (K xHat) - yDot‖ ^ 2 := by
    have hlin := smoothedFunc_add_inner_eq_smoothedLinearModel_sub hg hβ yDot (K xHat) (K x)
    have hlag := toReal_add_smoothedLinearModel_eq_saddleLagrangian f g K β yDot (K xHat) x
    have hy : yNext = smoothedGrad g β yDot (K xHat) :=
      asgardDualStep_eq_smoothedGrad g K yDot β xHat
    rw [hy]; linarith
  have hc1 :
      smoothedPrimal f g K β yDot xNext ≤
        smoothedPrimal f g K β yDot xCurr -
          (μg + β) / 2 * ‖smoothedGrad g β yDot (K xHat) - smoothedGrad g β yDot (K xCurr)‖ ^ 2 +
          L * ⟪xNext - xHat, xCurr - xHat⟫ - L * ‖xNext - xHat‖ ^ 2 +
          1 / (2 * (μg + β)) * ‖K (xNext - xHat)‖ ^ 2 - μf / 2 * ‖xCurr - xNext‖ ^ 2 := by
    have hpr : smoothedPrimal f g K β yDot xCurr =
        (f xCurr).toReal + smoothedFunc g β yDot (K xCurr) :=
      smoothedPrimal_apply f g K β yDot xCurr
    dsimp only [xNext, yNext] at hp_curr ⊢
    linarith
  have hc2 :
      smoothedPrimal f g K β yDot xNext ≤
        saddleLagrangian f g K x yNext -
          β / 2 * ‖smoothedGrad g β yDot (K xHat) - yDot‖ ^ 2 +
          L * ⟪xNext - xHat, x - xHat⟫ - L * ‖xNext - xHat‖ ^ 2 +
          1 / (2 * (μg + β)) * ‖K (xNext - xHat)‖ ^ 2 - μf / 2 * ‖x - xNext‖ ^ 2 := by
    dsimp only [xNext, yNext] at hp_x hg_x ⊢
    linarith
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hc1 hτ1) (mul_le_mul_of_nonneg_left hc2 hτ0)
  have hL_id := mul_inner_combo_sub_norm_sq L τ xNext xHat xCurr x
  have hμf_id :
      (1 - τ) * ‖xCurr - xNext‖ ^ 2 + τ * ‖x - xNext‖ ^ 2 =
        ‖xNext - (1 - τ) • xCurr - τ • x‖ ^ 2 + (1 - τ) * τ * ‖x - xCurr‖ ^ 2 := by
    have h3 := mul_norm_sub_sq_add_mul_norm_sub_sq xCurr x xNext
      (t₁ := 1 - τ) (t₂ := τ) (by linarith)
    have hsum1 : (1 - τ) + τ = 1 := sub_add_cancel 1 τ
    rw [hsum1, div_one, one_smul, one_mul, div_one, sub_add_eq_sub_sub,
      norm_sub_rev xCurr x] at h3
    exact h3
  have hlhs : (1 - τ) * smoothedPrimal f g K β yDot xNext +
      τ * smoothedPrimal f g K β yDot xNext = smoothedPrimal f g K β yDot xNext := by ring
  rw [hlhs] at hcomb
  have hμf_mul :
      (1 - τ) * (μf / 2 * ‖xCurr - xNext‖ ^ 2) + τ * (μf / 2 * ‖x - xNext‖ ^ 2) =
        μf / 2 * ‖xNext - (1 - τ) • xCurr - τ • x‖ ^ 2 +
          μf * (1 - τ) * τ / 2 * ‖x - xCurr‖ ^ 2 := by
    linear_combination (μf / 2) * hμf_id
  dsimp only [xNext, yNext] at hcomb hL_id hμf_mul ⊢
  linarith

/-- **Division-free one-step smoothed primal descent inequality** across two positive smoothing
parameters `βPrev, β > 0`, valid for every `τ ∈ [0, 1]` (including the boundary `τ = 0`). -/
theorem smoothedPrimal_asgardPrimalStep_le [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : E →L[ℝ] F) {μf μg : ℝ}
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (yDot : F) {βPrev β L τ : ℝ} (hβPrev : 0 < βPrev) (hβ : 0 < β) (hL : 0 < L)
    (hτ : τ ∈ Set.Icc 0 1) (xHat : E) {xCurr x : E} (hxCurr : f xCurr ≠ ⊤) (hx : f x ≠ ⊤) :
    smoothedPrimal f g K β yDot
        (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat)) ≤
      (1 - τ) * smoothedPrimal f g K βPrev yDot xCurr +
        τ * saddleLagrangian f g K x (asgardDualStep g K yDot β xHat) +
        L / 2 * ‖xHat - (1 - τ) • xCurr - τ • x‖ ^ 2 -
        μf * (1 - τ) * τ / 2 * ‖x - xCurr‖ ^ 2 -
        (L + μf) / 2 *
          ‖asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) -
              (1 - τ) • xCurr - τ • x‖ ^ 2 -
        L / 2 *
          ‖asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - xHat‖ ^ 2 +
        1 / (2 * (μg + β)) *
          ‖K (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - xHat)‖ ^ 2 -
        (1 - τ) / 2 * (τ * β - (βPrev - β)) *
          ‖smoothedGrad g β yDot (K xCurr) - yDot‖ ^ 2 := by
  have hsame := smoothedPrimal_asgardPrimalStep_le_same_beta hf hg K hf_sc hμg hg_sc yDot
    hβ hL hτ xHat hxCurr hx
  have hτ1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have hβ_shift :
      smoothedPrimal f g K β yDot xCurr ≤
        smoothedPrimal f g K βPrev yDot xCurr +
          (βPrev - β) / 2 * ‖smoothedGrad g β yDot (K xCurr) - yDot‖ ^ 2 := by
    rw [smoothedPrimal_apply, smoothedPrimal_apply]
    linarith [smoothedFunc_le_smoothedFunc_add hg hβ hβPrev yDot (K xCurr)]
  have hβ_mul := mul_le_mul_of_nonneg_left hβ_shift hτ1
  set w : F := smoothedGrad g β yDot (K xHat) - yDot
  set z : F := smoothedGrad g β yDot (K xCurr) - yDot
  have hwz : w - z = smoothedGrad g β yDot (K xHat) - smoothedGrad g β yDot (K xCurr) := by
    simp only [w, z]; abel
  have hid := mul_one_sub_norm_sub_sq_add_eq τ βPrev β w z
  have hdrop₁ : 0 ≤ β / 2 * ‖w - (1 - τ) • z‖ ^ 2 := by positivity
  have hdrop₂ : 0 ≤ (1 - τ) * μg / 2 * ‖w - z‖ ^ 2 := by positivity
  rw [← hwz] at hsame
  dsimp only [w, z] at hsame hβ_mul hid hdrop₁ hdrop₂
  linarith

/-- **Divided `1 / τ` form of the one-step smoothed primal descent inequality** for
`τ ∈ (0, 1]`, matching the rescaled squared-norm representation with `(1 / τ) • (...) - x`. -/
theorem smoothedPrimal_asgardPrimalStep_le_div [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : E →L[ℝ] F) {μf μg : ℝ}
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (yDot : F) {βPrev β L τ : ℝ} (hβPrev : 0 < βPrev) (hβ : 0 < β) (hL : 0 < L)
    (hτ : τ ∈ Set.Ioc 0 1) (xHat : E) {xCurr x : E} (hxCurr : f xCurr ≠ ⊤) (hx : f x ≠ ⊤) :
    smoothedPrimal f g K β yDot
        (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat)) ≤
      (1 - τ) * smoothedPrimal f g K βPrev yDot xCurr +
        τ * saddleLagrangian f g K x (asgardDualStep g K yDot β xHat) +
        L * τ ^ 2 / 2 * ‖(1 / τ) • (xHat - (1 - τ) • xCurr) - x‖ ^ 2 -
        μf * (1 - τ) * τ / 2 * ‖x - xCurr‖ ^ 2 -
        τ ^ 2 / 2 * (L + μf) *
          ‖(1 / τ) •
              (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) -
                (1 - τ) • xCurr) - x‖ ^ 2 -
        L / 2 *
          ‖asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - xHat‖ ^ 2 +
        1 / (2 * (μg + β)) *
          ‖K (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - xHat)‖ ^ 2 -
        (1 - τ) / 2 * (τ * β - (βPrev - β)) *
          ‖smoothedGrad g β yDot (K xCurr) - yDot‖ ^ 2 := by
  have hbase := smoothedPrimal_asgardPrimalStep_le hf hg K hf_sc hμg hg_sc yDot
    hβPrev hβ hL ⟨hτ.1.le, hτ.2⟩ xHat hxCurr hx
  have h1 := mul_sq_norm_one_div_smul_sub_eq hτ.1.ne' (xHat - (1 - τ) • xCurr) x
  have h2 := mul_sq_norm_one_div_smul_sub_eq hτ.1.ne'
    (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) - (1 - τ) • xCurr) x
  have heq₁ :
      L * τ ^ 2 / 2 * ‖(1 / τ) • (xHat - (1 - τ) • xCurr) - x‖ ^ 2 =
        L / 2 * ‖xHat - (1 - τ) • xCurr - τ • x‖ ^ 2 := by
    linear_combination (L / 2) * h1
  have heq₂ :
      τ ^ 2 / 2 * (L + μf) *
          ‖(1 / τ) •
              (asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) -
                (1 - τ) • xCurr) - x‖ ^ 2 =
        (L + μf) / 2 *
          ‖asgardPrimalStep f K L xHat (asgardDualStep g K yDot β xHat) -
              (1 - τ) • xCurr - τ • x‖ ^ 2 := by
    linear_combination ((L + μf) / 2) * h2
  rw [heq₁, heq₂]
  exact hbase

end PrimalDualStep

/-! ### ASGARD+ parameter schedules, iterate trajectory, and domain feasibility -/

section AlgorithmParametersAndState

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Primal Lipschitz parameter sequence `L_k = ‖K‖ ^ 2 / (μg + β_k)` of ASGARD+. -/
def asgardL (K : E →L[ℝ] F) (μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ) (k : ℕ) : ℝ :=
  ‖K‖ ^ 2 / (μg + asgardBeta τ β₀ k)

theorem asgardL_def (K : E →L[ℝ] F) (μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ) (k : ℕ) :
    asgardL K μg τ β₀ k = ‖K‖ ^ 2 / (μg + asgardBeta τ β₀ k) := by rfl

@[simp, grind =]
theorem asgardL_zero (K : E →L[ℝ] F) (μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ) :
    asgardL K μg τ β₀ 0 = ‖K‖ ^ 2 / (μg + β₀) := by
  rw [asgardL_def, asgardBeta_zero]

/-- Nonnegativity of `asgardL` whenever `μg + β_k ≥ 0`. -/
theorem asgardL_nonneg_of_add_nonneg (K : E →L[ℝ] F) {μg : ℝ} {τ : ℕ → ℝ} {β₀ : ℝ} {k : ℕ}
    (hden : 0 ≤ μg + asgardBeta τ β₀ k) :
    0 ≤ asgardL K μg τ β₀ k := by
  rw [asgardL_def]
  exact div_nonneg (sq_nonneg ‖K‖) hden

/-- Strict positivity of `asgardL` at step `k` when `K ≠ 0`, `μg ≥ 0`, and `β_k > 0`. -/
theorem asgardL_pos_of_asgardBeta_pos {K : E →L[ℝ] F} (hK : K ≠ 0) {μg : ℝ} (hμg : 0 ≤ μg)
    {τ : ℕ → ℝ} {β₀ : ℝ} {k : ℕ} (hβ : 0 < asgardBeta τ β₀ k) :
    0 < asgardL K μg τ β₀ k := by
  rw [asgardL_def]
  have hKn : 0 < ‖K‖ := norm_pos_iff.mpr hK
  exact div_pos (pow_pos hKn 2) (by linarith)

/-- Strict positivity of `asgardL K μg τ β₀ k` for all `k` when `K ≠ 0`, `β₀ > 0`, `μg ≥ 0`, and
`τ (j + 1) > -1` for all `j`. -/
theorem asgardL_pos {K : E →L[ℝ] F} (hK : K ≠ 0) {μg : ℝ} (hμg : 0 ≤ μg) {τ : ℕ → ℝ}
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hτ : ∀ j, -1 < τ (j + 1)) (k : ℕ) :
    0 < asgardL K μg τ β₀ k :=
  asgardL_pos_of_asgardBeta_pos hK hμg (asgardBeta_pos hβ₀ hτ k)

/-- Operator-norm quadratic bound `1 / (2 * (μg + β_k)) * ‖K v‖ ^ 2 ≤ (L_k / 2) * ‖v‖ ^ 2`
whenever `μg + β_k ≥ 0`. -/
theorem one_div_mul_norm_apply_sq_le_asgardL (K : E →L[ℝ] F) {μg : ℝ} {τ : ℕ → ℝ} {β₀ : ℝ}
    {k : ℕ} (hden : 0 ≤ μg + asgardBeta τ β₀ k) (v : E) :
    1 / (2 * (μg + asgardBeta τ β₀ k)) * ‖K v‖ ^ 2 ≤ asgardL K μg τ β₀ k / 2 * ‖v‖ ^ 2 := by
  have hop : ‖K v‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖v‖ ^ 2 := by
    calc ‖K v‖ ^ 2 ≤ (‖K‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm v) 2
      _ = ‖K‖ ^ 2 * ‖v‖ ^ 2 := mul_pow ‖K‖ ‖v‖ 2
  have hcoef_nn : 0 ≤ 1 / (2 * (μg + asgardBeta τ β₀ k)) :=
    one_div_nonneg.mpr (mul_nonneg zero_le_two hden)
  calc 1 / (2 * (μg + asgardBeta τ β₀ k)) * ‖K v‖ ^ 2
      ≤ 1 / (2 * (μg + asgardBeta τ β₀ k)) * (‖K‖ ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hop hcoef_nn
    _ = asgardL K μg τ β₀ k / 2 * ‖v‖ ^ 2 := by
        rw [asgardL_def, one_div, mul_inv]
        ring

/-- Monotonicity step `L_k ≤ L_{k + 1}` when `β_k > 0`, `μg ≥ 0`, and `τ (k + 1) ≥ 0`. -/
theorem asgardL_le_asgardL_succ (K : E →L[ℝ] F) {μg : ℝ} (hμg : 0 ≤ μg) {τ : ℕ → ℝ} {β₀ : ℝ}
    {k : ℕ} (hβk : 0 < asgardBeta τ β₀ k) (hτ_succ : 0 ≤ τ (k + 1)) :
    asgardL K μg τ β₀ k ≤ asgardL K μg τ β₀ (k + 1) := by
  rw [asgardL_def, asgardL_def, asgardBeta_succ]
  have hβ_succ_pos : 0 < asgardBeta τ β₀ k / (1 + τ (k + 1)) :=
    div_pos hβk (by linarith)
  have hβ_succ_le : asgardBeta τ β₀ k / (1 + τ (k + 1)) ≤ asgardBeta τ β₀ k :=
    div_le_self hβk.le (by linarith)
  exact div_le_div_of_nonneg_left (sq_nonneg ‖K‖) (by linarith) (by linarith)

/-- Ratio sequence `m_{k + 1} = (L_{k + 1} + μf) / (L_k + μf)` in Step 5 of ASGARD+. -/
def asgardMSucc (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ) (k : ℕ) : ℝ :=
  (asgardL K μg τ β₀ (k + 1) + μf) / (asgardL K μg τ β₀ k + μf)

theorem asgardMSucc_def (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ) (k : ℕ) :
    asgardMSucc K μf μg τ β₀ k =
      (asgardL K μg τ β₀ (k + 1) + μf) / (asgardL K μg τ β₀ k + μf) := by rfl

/-- Lower bound `1 ≤ m_{k + 1}` when `β_k > 0`, `μg ≥ 0`, `τ (k + 1) ≥ 0`, and `L_k + μf > 0`. -/
theorem one_le_asgardMSucc {K : E →L[ℝ] F} {μf μg : ℝ} {τ : ℕ → ℝ} {β₀ : ℝ} {k : ℕ}
    (hβk : 0 < asgardBeta τ β₀ k) (hμg : 0 ≤ μg) (hτ_succ : 0 ≤ τ (k + 1))
    (hLμ : 0 < asgardL K μg τ β₀ k + μf) :
    1 ≤ asgardMSucc K μf μg τ β₀ k := by
  rw [asgardMSucc_def, one_le_div hLμ]
  linarith [asgardL_le_asgardL_succ K hμg hβk hτ_succ]

/-- Nesterov momentum extrapolation step size
`η_{k + 1} = (1 - τ_k) * τ_k / (τ_k ^ 2 + m_{k + 1} * τ_{k + 1})` in Step 5 of ASGARD+. -/
def asgardEtaSucc (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ) (k : ℕ) : ℝ :=
  (1 - τ k) * τ k / ((τ k) ^ 2 + asgardMSucc K μf μg τ β₀ k * τ (k + 1))

theorem asgardEtaSucc_def (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ) (k : ℕ) :
    asgardEtaSucc K μf μg τ β₀ k =
      (1 - τ k) * τ k / ((τ k) ^ 2 + asgardMSucc K μf μg τ β₀ k * τ (k + 1)) := by rfl

/-- Primal–dual iterate quadruple `(x^k, x̂^k, y^k, ỹ^k)` of the unified ASGARD+ algorithm. -/
@[ext]
structure AsgardState (E F : Type*) where
  /-- Primary primal iterate `x^k`. -/
  x : E
  /-- Extrapolated primal iterate `x̂^k`. -/
  xHat : E
  /-- Proximal dual iterate `y^k`. -/
  y : F
  /-- Averaged dual iterate `ỹ^k`. -/
  yTilde : F

/-- Recursive primal–dual state trajectory `(x^k, x̂^k, y^k, ỹ^k)` generated by ASGARD+ from
initial primal point `x₀`, initial dual point `yTilde₀`, and fixed dual center `yDot`. -/
def asgardState [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ)
    (x₀ : E) (yTilde₀ yDot : F) : ℕ → AsgardState E F
  | 0 => { x := x₀, xHat := x₀, y := yTilde₀, yTilde := yTilde₀ }
  | k + 1 =>
    let s := asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k
    let yNext := asgardDualStep g K yDot (asgardBeta τ β₀ k) s.xHat
    let xNext := asgardPrimalStep f K (asgardL K μg τ β₀ k) s.xHat yNext
    { x := xNext
      xHat := xNext + asgardEtaSucc K μf μg τ β₀ k • (xNext - s.x)
      y := yNext
      yTilde := (1 - τ k) • s.yTilde + τ k • yNext }

theorem asgardState_def [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ)
    (x₀ : E) (yTilde₀ yDot : F) (k : ℕ) :
    asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k =
      match k with
      | 0 => { x := x₀, xHat := x₀, y := yTilde₀, yTilde := yTilde₀ }
      | k + 1 =>
        let s := asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k
        let yNext := asgardDualStep g K yDot (asgardBeta τ β₀ k) s.xHat
        let xNext := asgardPrimalStep f K (asgardL K μg τ β₀ k) s.xHat yNext
        { x := xNext
          xHat := xNext + asgardEtaSucc K μf μg τ β₀ k • (xNext - s.x)
          y := yNext
          yTilde := (1 - τ k) • s.yTilde + τ k • yNext } := by
  cases k <;> rfl

@[simp, grind =]
theorem asgardState_zero [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ)
    (x₀ : E) (yTilde₀ yDot : F) :
    asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot 0 =
      { x := x₀, xHat := x₀, y := yTilde₀, yTilde := yTilde₀ } := by rfl

@[simp, grind =]
theorem asgardState_succ [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ)
    (x₀ : E) (yTilde₀ yDot : F) (k : ℕ) :
    asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1) =
      let s := asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k
      let yNext := asgardDualStep g K yDot (asgardBeta τ β₀ k) s.xHat
      let xNext := asgardPrimalStep f K (asgardL K μg τ β₀ k) s.xHat yNext
      { x := xNext
        xHat := xNext + asgardEtaSucc K μf μg τ β₀ k • (xNext - s.x)
        y := yNext
        yTilde := (1 - τ k) • s.yTilde + τ k • yNext } := by rfl

theorem asgardState_succ_x [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ)
    (x₀ : E) (yTilde₀ yDot : F) (k : ℕ) :
    (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1)).x =
      asgardPrimalStep f K (asgardL K μg τ β₀ k)
        (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).xHat
        (asgardDualStep g K yDot (asgardBeta τ β₀ k)
          (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).xHat) := by rfl

theorem asgardState_succ_xHat [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ)
    (x₀ : E) (yTilde₀ yDot : F) (k : ℕ) :
    (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1)).xHat =
      (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1)).x +
        asgardEtaSucc K μf μg τ β₀ k •
          ((asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1)).x -
            (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x) := by rfl

theorem asgardState_succ_y [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ)
    (x₀ : E) (yTilde₀ yDot : F) (k : ℕ) :
    (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1)).y =
      asgardDualStep g K yDot (asgardBeta τ β₀ k)
        (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).xHat := by rfl

theorem asgardState_succ_yTilde [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ) (β₀ : ℝ)
    (x₀ : E) (yTilde₀ yDot : F) (k : ℕ) :
    (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1)).yTilde =
      (1 - τ k) • (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde +
        τ k • (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1)).y := by rfl

/-- Positivity of `asgardBeta τ β₀ j` on a finite prefix `j ≤ k` when `β₀ > 0` and `τ j > -1`
for all `j ≤ k`. -/
theorem asgardBeta_pos_of_le {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) {k : ℕ}
    (hτ : ∀ j ≤ k, -1 < τ j) :
    ∀ j ≤ k, 0 < asgardBeta τ β₀ j
  | 0, _ => by simpa using hβ₀
  | j + 1, hjk => by
    rw [asgardBeta_succ]
    exact div_pos (asgardBeta_pos_of_le hβ₀ hτ j (Nat.le_of_succ_le hjk))
      (by linarith [hτ (j + 1) hjk])

/-- Positive-step primal feasibility `f(x^{k + 1}) ≠ ⊤` whenever `β_k > 0`. -/
theorem asgardState_x_succ_ne_top [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} (hf : VariationalAnalysis.InGamma0 f) (g : F → EReal)
    {K : E →L[ℝ] F} (hK : K ≠ 0) (μf : ℝ) {μg : ℝ} (hμg : 0 ≤ μg) {τ : ℕ → ℝ} {β₀ : ℝ} {k : ℕ}
    (hβk : 0 < asgardBeta τ β₀ k) (x₀ : E) (yTilde₀ yDot : F) :
    f (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1)).x ≠ ⊤ := by
  rw [asgardState_succ_x]
  exact apply_asgardPrimalStep_ne_top hf K (asgardL_pos_of_asgardBeta_pos hK hμg hβk) _ _

/-- Primal domain invariance `f(x^k) ≠ ⊤` for all `k ∈ ℕ` along the ASGARD+ trajectory. -/
theorem asgardState_x_ne_top [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} (hf : VariationalAnalysis.InGamma0 f) (g : F → EReal)
    {K : E →L[ℝ] F} (hK : K ≠ 0) (μf : ℝ) {μg : ℝ} (hμg : 0 ≤ μg) {τ : ℕ → ℝ} {β₀ : ℝ}
    (hβ₀ : 0 < β₀) (hτ : ∀ j, τ j ∈ Set.Ioc 0 1) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    (yTilde₀ yDot : F) :
    ∀ k : ℕ, f (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x ≠ ⊤
  | 0 => by simpa using hx₀
  | k + 1 =>
    asgardState_x_succ_ne_top hf g hK μf hμg
      (asgardBeta_pos hβ₀ (fun j ↦ by linarith [(hτ (j + 1)).1]) k) x₀ yTilde₀ yDot

/-- Positive-step dual feasibility `g⋆(y^{k + 1}) ≠ ⊤` whenever `β_k > 0`. -/
theorem asgardState_y_succ_ne_top [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F)
    (μf μg : ℝ) {τ : ℕ → ℝ} {β₀ : ℝ} {k : ℕ} (hβk : 0 < asgardBeta τ β₀ k)
    (x₀ : E) (yTilde₀ yDot : F) :
    TauCeti.fenchelConjugate (innerₗ F) g
      (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1)).y ≠ ⊤ := by
  rw [asgardState_succ_y]
  exact fenchelConjugate_asgardDualStep_ne_top hg K yDot hβk _

/-- Dual domain invariance `g⋆(y^k) ≠ ⊤` for all `k ∈ ℕ` along the ASGARD+ trajectory. -/
theorem asgardState_y_ne_top [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F)
    (μf μg : ℝ) {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (hτ : ∀ j, τ j ∈ Set.Ioc 0 1)
    (x₀ : E) {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) :
    ∀ k : ℕ, TauCeti.fenchelConjugate (innerₗ F) g
      (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).y ≠ ⊤
  | 0 => by simpa using hyTilde₀
  | k + 1 =>
    asgardState_y_succ_ne_top f hg K μf μg
      (asgardBeta_pos hβ₀ (fun j ↦ by linarith [(hτ (j + 1)).1]) k) x₀ yTilde₀ yDot

/-- Finite-prefix averaged dual feasibility `g⋆(ỹ^j) ≠ ⊤` for all `j ≤ k` when `β₀ > 0`,
`yTilde₀ ∈ dom(g⋆)`, and `τ j ∈ (0, 1]` for all `j < k`. -/
theorem asgardState_yTilde_ne_top_of_le [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F)
    (μf μg : ℝ) {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) {k : ℕ}
    (hτ : ∀ j < k, τ j ∈ Set.Ioc 0 1) (x₀ : E) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤) (yDot : F) :
    ∀ j ≤ k, TauCeti.fenchelConjugate (innerₗ F) g
      (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot j).yTilde ≠ ⊤
  | 0, _ => by simpa using hyTilde₀
  | j + 1, hjk => by
    have hjk' : j < k := Nat.lt_of_succ_le hjk
    have ih := asgardState_yTilde_ne_top_of_le f hg K μf μg hβ₀ hτ x₀ hyTilde₀ yDot j hjk'.le
    have hβj : 0 < asgardBeta τ β₀ j :=
      asgardBeta_pos_of_le hβ₀ (fun i hi ↦ by linarith [(hτ i (lt_of_le_of_lt hi hjk')).1]) j le_rfl
    have hy_next := asgardState_y_succ_ne_top f hg K μf μg hβj x₀ yTilde₀ yDot
    have hτj := hτ j hjk'
    rw [asgardState_succ_yTilde]
    exact convex_effDom_of_inGamma0 hg.fenchelConjugate ih hy_next
      (sub_nonneg.mpr hτj.2) hτj.1.le (sub_add_cancel 1 (τ j))

/-- Averaged dual domain invariance `g⋆(ỹ^k) ≠ ⊤` for all `k ∈ ℕ` along the ASGARD+ trajectory. -/
theorem asgardState_yTilde_ne_top [CompleteSpace E] [CompleteSpace F]
    (f : E → EReal) {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F)
    (μf μg : ℝ) {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (hτ : ∀ j, τ j ∈ Set.Ioc 0 1)
    (x₀ : E) {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) (k : ℕ) :
    TauCeti.fenchelConjugate (innerₗ F) g
      (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde ≠ ⊤ :=
  asgardState_yTilde_ne_top_of_le f hg K μf μg hβ₀ (fun j _ ↦ hτ j) x₀ hyTilde₀ yDot k le_rfl

end AlgorithmParametersAndState

/-! ### Lyapunov potential function, recursive contraction, and convergence conversions -/

section LyapunovAndConversions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Division-free Lyapunov potential function
`𝒱_k(x) = F_{β_{k - 1}}(x^k, yDot) - ℒ(x, ỹ^k) + ((L_{k - 1} + μf) / 2) *
‖x^k - (1 - τ_{k - 1}) • x^{k - 1} - τ_{k - 1} • x‖ ^ 2` for `k ≥ 1`. -/
def asgardLyapunov (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ) (τ : ℕ → ℝ)
    (β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (k : ℕ) (x : E) : ℝ :=
  smoothedPrimal f g K (asgardBeta τ β₀ (k - 1)) yDot
      (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x -
    saddleLagrangian f g K x (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde +
    (asgardL K μg τ β₀ (k - 1) + μf) / 2 *
      ‖(asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x -
        (1 - τ (k - 1)) • (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k - 1)).x -
        τ (k - 1) • x‖ ^ 2

theorem asgardLyapunov_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ)
    (τ : ℕ → ℝ) (β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (k : ℕ) (x : E) :
    asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k x =
      smoothedPrimal f g K (asgardBeta τ β₀ (k - 1)) yDot
          (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x -
        saddleLagrangian f g K x (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde +
        (asgardL K μg τ β₀ (k - 1) + μf) / 2 *
          ‖(asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x -
            (1 - τ (k - 1)) • (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k - 1)).x -
            τ (k - 1) • x‖ ^ 2 := by rfl

/-- Equivalence between `asgardLyapunov` and the divided `1 / τ_{k - 1}` representation whenever
`τ (k - 1) ≠ 0`. -/
theorem asgardLyapunov_eq_div (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (μf μg : ℝ)
    {τ : ℕ → ℝ} (β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) {k : ℕ} (hτ : τ (k - 1) ≠ 0) (x : E) :
    asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k x =
      smoothedPrimal f g K (asgardBeta τ β₀ (k - 1)) yDot
          (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x -
        saddleLagrangian f g K x (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde +
        (asgardL K μg τ β₀ (k - 1) + μf) * (τ (k - 1)) ^ 2 / 2 *
          ‖(1 / τ (k - 1)) •
              ((asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x -
                (1 - τ (k - 1)) • (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k - 1)).x) -
            x‖ ^ 2 := by
  rw [asgardLyapunov_def]
  have hsq := mul_sq_norm_one_div_smul_sub_eq hτ
    ((asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x -
      (1 - τ (k - 1)) • (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k - 1)).x) x
  linear_combination -((asgardL K μg τ β₀ (k - 1) + μf) / 2) * hsq

/-- Dropping the nonnegative quadratic anchor term from `asgardLyapunov` yields
`F_{β_{k - 1}}(x^k, yDot) - ℒ(x, ỹ^k) ≤ 𝒱_k(x)` whenever `μf ≥ 0`, `μg ≥ 0`, and
`β_{k - 1} > 0`. -/
theorem smoothedPrimal_sub_saddleLagrangian_le_asgardLyapunov (f : E → EReal) (g : F → EReal)
    (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 ≤ μf) (hμg : 0 ≤ μg) {τ : ℕ → ℝ} {β₀ : ℝ}
    (x₀ : E) (yTilde₀ yDot : F) {k : ℕ} (hβ : 0 < asgardBeta τ β₀ (k - 1)) (x : E) :
    smoothedPrimal f g K (asgardBeta τ β₀ (k - 1)) yDot
        (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x -
      saddleLagrangian f g K x (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde ≤
      asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k x := by
  rw [asgardLyapunov_def]
  have hL_nn : 0 ≤ asgardL K μg τ β₀ (k - 1) :=
    asgardL_nonneg_of_add_nonneg K (add_nonneg hμg hβ.le)
  have hterm : 0 ≤ (asgardL K μg τ β₀ (k - 1) + μf) / 2 *
      ‖(asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x -
        (1 - τ (k - 1)) • (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (k - 1)).x -
        τ (k - 1) • x‖ ^ 2 :=
    mul_nonneg (div_nonneg (add_nonneg hL_nn hμf) zero_le_two) (sq_nonneg _)
  linarith

/-- **Initial `k = 1` Lyapunov bound**: for `τ 0 ∈ (0, 1]`, `β₀ > 0`, `K ≠ 0`, `x₀, x ∈ dom(f)`,
and `yTilde₀ ∈ dom(g⋆)`,
`𝒱_1(x) ≤ (1 - τ_0) * (F_{β_0}(x₀, yDot) - ℒ(x, yTilde₀)) + (L_0 * τ_0 ^ 2 / 2) * ‖x₀ - x‖ ^ 2`. -/
theorem asgardLyapunov_one_le
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 ≤ μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (hτ₀ : τ 0 ∈ Set.Ioc 0 1)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot 1 x ≤
      (1 - τ 0) * (smoothedPrimal f g K β₀ yDot x₀ - saddleLagrangian f g K x yTilde₀) +
        asgardL K μg τ β₀ 0 * (τ 0) ^ 2 / 2 * ‖x₀ - x‖ ^ 2 := by
  have hL₀_pos : 0 < asgardL K μg τ β₀ 0 :=
    asgardL_pos_of_asgardBeta_pos hK hμg (by simpa using hβ₀)
  have hτ_icc : τ 0 ∈ Set.Icc 0 1 := ⟨hτ₀.1.le, hτ₀.2⟩
  have hτ0_nn : 0 ≤ τ 0 := hτ₀.1.le
  have hτ1_nn : 0 ≤ 1 - τ 0 := sub_nonneg.mpr hτ₀.2
  have hstep := smoothedPrimal_asgardPrimalStep_le hf hg K hf_sc hμg hg_sc yDot
    hβ₀ hβ₀ hL₀_pos hτ_icc x₀ hx₀ hx
  have hy₁_top :
      TauCeti.fenchelConjugate (innerₗ F) g (asgardDualStep g K yDot β₀ x₀) ≠ ⊤ :=
    fenchelConjugate_asgardDualStep_ne_top hg K yDot hβ₀ x₀
  have hlag := saddleLagrangian_convexCombo_right_ge f K hg.fenchelConjugate.ne_bot hg_sc x
    hyTilde₀ hy₁_top hτ_icc
  have hop := one_div_mul_norm_apply_sq_le_asgardL K (μg := μg) (τ := τ) (β₀ := β₀) (k := 0)
    (by rw [asgardBeta_zero]; linarith)
    (asgardPrimalStep f K (asgardL K μg τ β₀ 0) x₀ (asgardDualStep g K yDot β₀ x₀) - x₀)
  rw [asgardBeta_zero] at hop
  have hx₀_sub : x₀ - (1 - τ 0) • x₀ - τ 0 • x = τ 0 • (x₀ - x) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hx₀_norm :
      asgardL K μg τ β₀ 0 / 2 * ‖x₀ - (1 - τ 0) • x₀ - τ 0 • x‖ ^ 2 =
        asgardL K μg τ β₀ 0 * (τ 0) ^ 2 / 2 * ‖x₀ - x‖ ^ 2 := by
    rw [hx₀_sub, norm_smul, Real.norm_of_nonneg hτ0_nn, mul_pow]; ring
  have hdrop_μf : 0 ≤ μf * (1 - τ 0) * τ 0 / 2 * ‖x - x₀‖ ^ 2 := by positivity
  have hdrop_μg :
      0 ≤ μg * τ 0 * (1 - τ 0) / 2 * ‖asgardDualStep g K yDot β₀ x₀ - yTilde₀‖ ^ 2 := by
    positivity
  have hdrop_grad :
      0 ≤ (1 - τ 0) / 2 * (τ 0 * β₀ - (β₀ - β₀)) *
        ‖smoothedGrad g β₀ yDot (K x₀) - yDot‖ ^ 2 := by
    rw [sub_self, sub_zero]; positivity
  rw [asgardLyapunov_def]
  simp only [Nat.sub_self, asgardBeta_zero, asgardState_zero, asgardState_succ_x,
    asgardState_succ_yTilde, asgardState_succ_y]
  rw [hx₀_norm] at hstep
  linarith

/-- Specialization of `asgardLyapunov_one_le` at unit initial step size `τ 0 = 1`:
`𝒱_1(x) ≤ ‖K‖ ^ 2 / (2 * (μg + β₀)) * ‖x₀ - x‖ ^ 2`. -/
theorem asgardLyapunov_one_le_of_tau_zero_eq_one
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 ≤ μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (hτ₀ : τ 0 = 1)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot 1 x ≤
      ‖K‖ ^ 2 / (2 * (μg + β₀)) * ‖x₀ - x‖ ^ 2 := by
  have hτ₀_mem : τ 0 ∈ Set.Ioc 0 1 := by rw [hτ₀]; exact ⟨zero_lt_one, le_rfl⟩
  have h1 := asgardLyapunov_one_le hf hg hK hμf hf_sc hμg hg_sc hβ₀ hτ₀_mem hx₀ hyTilde₀ yDot hx
  rw [hτ₀, sub_self, zero_mul, zero_add, one_pow, mul_one, asgardL_zero] at h1
  have hden : μg + β₀ ≠ 0 := by linarith
  have hcoef : ‖K‖ ^ 2 / (μg + β₀) / 2 = ‖K‖ ^ 2 / (2 * (μg + β₀)) := by
    field_simp [hden]
  rwa [hcoef] at h1

/-- Specialization of `asgardLyapunov_one_le_of_tau_zero_eq_one` when `τ 0 = 1` and `μg = 0`:
`𝒱_1(x) ≤ ‖K‖ ^ 2 / (2 * β₀) * ‖x₀ - x‖ ^ 2`. -/
theorem asgardLyapunov_one_le_of_tau_zero_eq_one_mu_zero
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {μf : ℝ} (hμf : 0 ≤ μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith 0 (TauCeti.fenchelConjugate (innerₗ F) g))
    {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (hτ₀ : τ 0 = 1)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K μf 0 τ β₀ x₀ yTilde₀ yDot 1 x ≤
      ‖K‖ ^ 2 / (2 * β₀) * ‖x₀ - x‖ ^ 2 := by
  simpa using asgardLyapunov_one_le_of_tau_zero_eq_one hf hg hK hμf hf_sc le_rfl hg_sc hβ₀ hτ₀
    hx₀ hyTilde₀ yDot hx

/-- **One-step Lyapunov contraction** for `k ≥ 1`: under the two unified ASGARD+ parameter
conditions at step `k`, for every `x ∈ dom(f)`, `𝒱_{k + 1}(x) ≤ (1 - τ_k) * 𝒱_k(x)`. -/
theorem asgardLyapunov_succ_le
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 ≤ μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) {k : ℕ} (hk : 1 ≤ k)
    (hτ : ∀ j ≤ k, τ j ∈ Set.Ioc 0 1) (x₀ : E) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤) (yDot : F)
    (hcond₁ :
      asgardL K μg τ β₀ k * (τ k) ^ 2 ≤
        (asgardL K μg τ β₀ (k - 1) + μf) * (1 - τ k) * (τ (k - 1)) ^ 2 +
          μf * (1 - τ k) * τ k)
    (hcond₂ :
      (asgardL K μg τ β₀ (k - 1) + μf) * asgardL K μg τ β₀ k * (τ (k - 1)) ^ 2 ≤
        (asgardL K μg τ β₀ (k - 1) + μf) * (asgardL K μg τ β₀ k + μf) * τ k * (τ (k - 1)) ^ 2 +
          (asgardL K μg τ β₀ k + μf) ^ 2 * (τ k) ^ 2)
    {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot (k + 1) x ≤
      (1 - τ k) * asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k x := by
  rcases k with _ | m
  · exact absurd hk (by omega)
  · simp only [Nat.add_sub_cancel] at hcond₁ hcond₂ ⊢
    have hτ_m : τ m ∈ Set.Ioc 0 1 := hτ m (Nat.le_succ m)
    have hτ_k : τ (m + 1) ∈ Set.Ioc 0 1 := hτ (m + 1) le_rfl
    have hτ_k_icc : τ (m + 1) ∈ Set.Icc 0 1 := ⟨hτ_k.1.le, hτ_k.2⟩
    have hβ_le : ∀ j ≤ m + 1, 0 < asgardBeta τ β₀ j :=
      asgardBeta_pos_of_le hβ₀ fun j hj ↦ by linarith [(hτ j hj).1]
    have hβ_m : 0 < asgardBeta τ β₀ m := hβ_le m (Nat.le_succ m)
    have hβ_k : 0 < asgardBeta τ β₀ (m + 1) := hβ_le (m + 1) le_rfl
    have hL_m : 0 < asgardL K μg τ β₀ m := asgardL_pos_of_asgardBeta_pos hK hμg hβ_m
    have hL_k : 0 < asgardL K μg τ β₀ (m + 1) := asgardL_pos_of_asgardBeta_pos hK hμg hβ_k
    set sPrev := asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot m
    set sCurr := asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (m + 1)
    set sNext := asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot (m + 2)
    have hxk_top : f sCurr.x ≠ ⊤ :=
      asgardState_x_succ_ne_top hf g hK μf hμg hβ_m x₀ yTilde₀ yDot
    have hyTilde_k : TauCeti.fenchelConjugate (innerₗ F) g sCurr.yTilde ≠ ⊤ :=
      asgardState_yTilde_ne_top_of_le f hg K μf μg hβ₀
        (fun j hj ↦ hτ j hj.le) x₀ hyTilde₀ yDot (m + 1) le_rfl
    have hy_next_top : TauCeti.fenchelConjugate (innerₗ F) g sNext.y ≠ ⊤ :=
      asgardState_y_succ_ne_top f hg K μf μg hβ_k x₀ yTilde₀ yDot
    have hdesc := smoothedPrimal_asgardPrimalStep_le hf hg K hf_sc hμg hg_sc yDot
      hβ_m hβ_k hL_k hτ_k_icc sCurr.xHat hxk_top hx
    have hlag := saddleLagrangian_convexCombo_right_ge f K hg.fenchelConjugate.ne_bot hg_sc x
      hyTilde_k hy_next_top hτ_k_icc
    have hβ_cancel :
        τ (m + 1) * asgardBeta τ β₀ (m + 1) -
          (asgardBeta τ β₀ m - asgardBeta τ β₀ (m + 1)) = 0 := by
      have hden : 1 + τ (m + 1) ≠ 0 := by linarith [hτ_k.1]
      rw [asgardBeta_succ τ β₀ m]
      field_simp [hden]; ring
    have hop := one_div_mul_norm_apply_sq_le_asgardL K (τ := τ) (β₀ := β₀) (k := m + 1)
      (add_nonneg hμg hβ_k.le) (sNext.x - sCurr.xHat)
    have hmom := momentum_norm_sq_sub_le_of_eta hL_k.le hμf
      (add_pos_of_pos_of_nonneg hL_m hμf) hτ_m hτ_k hcond₁ hcond₂ sPrev.x sCurr.x x
    have hxHat_eq :
        sCurr.xHat =
          sCurr.x +
            ((1 - τ m) * τ m /
              ((τ m) ^ 2 + (asgardL K μg τ β₀ (m + 1) + μf) / (asgardL K μg τ β₀ m + μf) *
                τ (m + 1))) • (sCurr.x - sPrev.x) := by
      dsimp only [sCurr, sPrev]
      rw [asgardState_succ_xHat, asgardEtaSucc_def, asgardMSucc_def]
    rw [← hxHat_eq] at hmom
    have hmom_half :
        asgardL K μg τ β₀ (m + 1) / 2 *
            ‖sCurr.xHat - (1 - τ (m + 1)) • sCurr.x - τ (m + 1) • x‖ ^ 2 -
          μf * (1 - τ (m + 1)) * τ (m + 1) / 2 * ‖x - sCurr.x‖ ^ 2 ≤
          (1 - τ (m + 1)) * ((asgardL K μg τ β₀ m + μf) / 2 *
            ‖sCurr.x - (1 - τ m) • sPrev.x - τ m • x‖ ^ 2) := by
      rw [norm_sub_rev x sCurr.x]
      linarith
    have hdrop_μg :
        0 ≤ μg * τ (m + 1) * (1 - τ (m + 1)) / 2 * ‖sNext.y - sCurr.yTilde‖ ^ 2 := by
      have : 0 ≤ 1 - τ (m + 1) := sub_nonneg.mpr hτ_k.2
      have : 0 ≤ τ (m + 1) := hτ_k.1.le
      positivity
    have hsNext_x :
        sNext.x = asgardPrimalStep f K (asgardL K μg τ β₀ (m + 1)) sCurr.xHat
          (asgardDualStep g K yDot (asgardBeta τ β₀ (m + 1)) sCurr.xHat) :=
      asgardState_succ_x f g K μf μg τ β₀ x₀ yTilde₀ yDot (m + 1)
    have hsNext_y :
        sNext.y = asgardDualStep g K yDot (asgardBeta τ β₀ (m + 1)) sCurr.xHat :=
      asgardState_succ_y f g K μf μg τ β₀ x₀ yTilde₀ yDot (m + 1)
    have hsNext_yTilde :
        sNext.yTilde = (1 - τ (m + 1)) • sCurr.yTilde + τ (m + 1) • sNext.y :=
      asgardState_succ_yTilde f g K μf μg τ β₀ x₀ yTilde₀ yDot (m + 1)
    rw [← hsNext_x, ← hsNext_y, hβ_cancel, mul_zero, zero_mul, sub_zero] at hdesc
    rw [← hsNext_yTilde] at hlag
    rw [asgardLyapunov_def, asgardLyapunov_def]
    simp only [Nat.add_sub_cancel]
    change smoothedPrimal f g K (asgardBeta τ β₀ (m + 1)) yDot sNext.x -
        saddleLagrangian f g K x sNext.yTilde +
        (asgardL K μg τ β₀ (m + 1) + μf) / 2 *
          ‖sNext.x - (1 - τ (m + 1)) • sCurr.x - τ (m + 1) • x‖ ^ 2 ≤
      (1 - τ (m + 1)) *
        (smoothedPrimal f g K (asgardBeta τ β₀ m) yDot sCurr.x -
          saddleLagrangian f g K x sCurr.yTilde +
          (asgardL K μg τ β₀ m + μf) / 2 *
            ‖sCurr.x - (1 - τ m) • sPrev.x - τ m • x‖ ^ 2)
    linarith

/-- **Multi-step inductive Lyapunov contraction** `𝒱_k(x) ≤ Θ_{1, k - 1} * 𝒱_1(x)` for `k ≥ 1`,
whenever `τ i ∈ (0, 1]` for `i < k` and the ASGARD+ parameter conditions hold at every step `j`
with `1 ≤ j < k`. -/
theorem asgardLyapunov_le_stepProdOneSub_mul_one
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 ≤ μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {τ : ℕ → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) {k : ℕ} (hk : 1 ≤ k)
    (hτ : ∀ i < k, τ i ∈ Set.Ioc 0 1) (x₀ : E) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤) (yDot : F)
    (hcond₁ : ∀ j, 1 ≤ j → j < k →
      asgardL K μg τ β₀ j * (τ j) ^ 2 ≤
        (asgardL K μg τ β₀ (j - 1) + μf) * (1 - τ j) * (τ (j - 1)) ^ 2 +
          μf * (1 - τ j) * τ j)
    (hcond₂ : ∀ j, 1 ≤ j → j < k →
      (asgardL K μg τ β₀ (j - 1) + μf) * asgardL K μg τ β₀ j * (τ (j - 1)) ^ 2 ≤
        (asgardL K μg τ β₀ (j - 1) + μf) * (asgardL K μg τ β₀ j + μf) * τ j * (τ (j - 1)) ^ 2 +
          (asgardL K μg τ β₀ j + μf) ^ 2 * (τ j) ^ 2)
    {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k x ≤
      stepProdOneSub τ 1 (k - 1) * asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot 1 x := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, stepProdOneSub_of_lt τ zero_lt_one, one_mul]
  | succ m h1m ih =>
    have ih' := ih (fun i hi ↦ hτ i (Nat.lt_succ_of_lt hi))
      (fun j h1j hjm ↦ hcond₁ j h1j (Nat.lt_succ_of_lt hjm))
      (fun j h1j hjm ↦ hcond₂ j h1j (Nat.lt_succ_of_lt hjm))
    have hstep := asgardLyapunov_succ_le hf hg hK hμf hf_sc hμg hg_sc hβ₀ h1m
      (fun j hj ↦ hτ j (Nat.lt_succ_of_le hj)) x₀ hyTilde₀ yDot
      (hcond₁ m h1m (Nat.lt_succ_self m)) (hcond₂ m h1m (Nat.lt_succ_self m)) hx
    have h1m_sub : 1 ≤ (m - 1) + 1 := by omega
    have hprod :
        stepProdOneSub τ 1 m = stepProdOneSub τ 1 (m - 1) * (1 - τ m) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq]
      rw [stepProdOneSub_succ_right τ h1m_sub, ← hm_eq]
    have h1_sub_nn : 0 ≤ 1 - τ m := sub_nonneg.mpr (hτ m (Nat.lt_succ_self m)).2
    rw [Nat.add_sub_cancel, hprod]
    calc asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot (m + 1) x
        ≤ (1 - τ m) * asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot m x := hstep
      _ ≤ (1 - τ m) *
          (stepProdOneSub τ 1 (m - 1) * asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot 1 x) :=
        mul_le_mul_of_nonneg_left ih' h1_sub_nn
      _ = stepProdOneSub τ 1 (m - 1) * (1 - τ m) *
          asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot 1 x := by ring

/-- **Pointwise saddle-Lagrangian conversion**: for `y ∈ dom(g⋆)` and `β_{k - 1} > 0`,
`ℒ(x^k, y) - ℒ(x, ỹ^k) ≤ 𝒱_k(x) + (β_{k - 1} / 2) * ‖y - yDot‖ ^ 2`. -/
theorem saddleLagrangian_sub_le_asgardLyapunov_add
    (f : E → EReal) {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F)
    {μf μg : ℝ} (hμf : 0 ≤ μf) (hμg : 0 ≤ μg) {τ : ℕ → ℝ} {β₀ : ℝ}
    (x₀ : E) (yTilde₀ yDot : F) {k : ℕ} (hβ : 0 < asgardBeta τ β₀ (k - 1))
    (x : E) {y : F} (hy : TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤) :
    saddleLagrangian f g K (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x y -
      saddleLagrangian f g K x (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde ≤
      asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k x +
        asgardBeta τ β₀ (k - 1) / 2 * ‖y - yDot‖ ^ 2 := by
  have h1 := saddleLagrangian_le_smoothedPrimal_add f hg K hβ yDot
    (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x hy
  have h2 := smoothedPrimal_sub_saddleLagrangian_le_asgardLyapunov f g K hμf hμg x₀ yTilde₀ yDot
    hβ x
  linarith

/-- **Restricted gap function conversion** over bounded nonempty sets `X` and `Y ⊆ dom(g⋆)`
whenever `𝒱_k(x) ≤ A * ‖x₀ - x‖ ^ 2` for all `x ∈ X` and `β_{k - 1} / 2 ≤ B`. -/
theorem gapFunc_asgardState_le_add_sup_norm_sq
    (f : E → EReal) {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F)
    {μf μg : ℝ} (hμf : 0 ≤ μf) (hμg : 0 ≤ μg) {τ : ℕ → ℝ} {β₀ : ℝ}
    (x₀ : E) (yTilde₀ yDot : F) {k : ℕ} (hβ : 0 < asgardBeta τ β₀ (k - 1))
    {X : Set E} {Y : Set F} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXb : IsBounded X) (hYb : IsBounded Y)
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤})
    {A B : ℝ} (hA : 0 ≤ A) (hV : ∀ x ∈ X,
      asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k x ≤ A * ‖x₀ - x‖ ^ 2)
    (hB : asgardBeta τ β₀ (k - 1) / 2 ≤ B) :
    gapFunc f g K X Y
        (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde ≤
      A * sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' X) + B * sSup ((fun z ↦ ‖z - yDot‖ ^ 2) '' Y) := by
  have hB_nn : 0 ≤ B := le_trans (by positivity) hB
  refine gapFunc_le_add_sup_norm_sq hX hY hXb hYb hA hB_nn fun xTilde hxTilde yTilde hyTilde ↦ ?_
  have hlag := saddleLagrangian_sub_le_asgardLyapunov_add f hg K hμf hμg x₀ yTilde₀ yDot hβ
    xTilde (hY_dom hyTilde)
  have hVx := hV xTilde hxTilde
  have hBy : asgardBeta τ β₀ (k - 1) / 2 * ‖yTilde - yDot‖ ^ 2 ≤ B * ‖yTilde - yDot‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  linarith

/-- **Primal objective residual conversion**: when `g` is finite-valued and `Mg`-Lipschitz and
`(xStar, yStar)` is a saddle point, `F(x^k) ≠ ⊤`, `F⋆ = F(xStar)`, and
`F(x^k) - F(xStar) ≤ 𝒱_k(xStar) + (β_{k - 1} / 2) * (‖yDot‖ + Mg) ^ 2`. -/
theorem toReal_primalObj_sub_le_asgardLyapunov_add
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 ≤ μf) (hμg : 0 ≤ μg)
    (hg_fin : ∀ u : F, g u ≠ ⊤) {Mg : ℝ≥0} (hg_Lip : LipschitzWith Mg (fun u ↦ (g u).toReal))
    {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {τ : ℕ → ℝ} {β₀ : ℝ} (x₀ : E) (yTilde₀ yDot : F) {k : ℕ}
    (hβ : 0 < asgardBeta τ β₀ (k - 1))
    (hxk : f (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x ≠ ⊤)
    (hyTilde : TauCeti.fenchelConjugate (innerₗ F) g
      (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde ≠ ⊤) :
    primalObj f g K (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x ≠ ⊤ ∧
      primalOptVal f g K = primalObj f g K xStar ∧
      (primalObj f g K (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x).toReal -
          (primalObj f g K xStar).toReal ≤
        asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k xStar +
          asgardBeta τ β₀ (k - 1) / 2 * (‖yDot‖ + (Mg : ℝ)) ^ 2 := by
  obtain ⟨hpr_top, hpr_le⟩ := toReal_primalObj_le_smoothedPrimal_add hg hg_fin hg_Lip K hβ yDot
    hxk (hf.ne_bot _)
  have hopt_eq : primalOptVal f g K = primalObj f g K xStar :=
    (hsp.primalOptVal_eq_coe_saddleLagrangian hf hg).trans
      (hsp.primalObj_eq_coe_saddleLagrangian hf hg).symm
  have hStar_val : (primalObj f g K xStar).toReal = saddleLagrangian f g K xStar yStar := by
    rw [hsp.primalObj_eq_coe_saddleLagrangian hf hg, EReal.toReal_coe]
  obtain ⟨hxStar, -, hsp_ineq⟩ := isSaddlePoint_iff.mp hsp
  have hlag_le :
      saddleLagrangian f g K xStar
          (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde ≤
        saddleLagrangian f g K xStar yStar :=
    (hsp_ineq hxStar hyTilde).1
  have hlyap := smoothedPrimal_sub_saddleLagrangian_le_asgardLyapunov f g K hμf hμg x₀ yTilde₀
    yDot hβ xStar
  refine ⟨hpr_top, hopt_eq, ?_⟩
  rw [hStar_val]
  linarith

/-- Primal residual conversion stated directly against `(primalOptVal f g K).toReal`. -/
theorem toReal_primalObj_sub_primalOptVal_le_asgardLyapunov_add
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 ≤ μf) (hμg : 0 ≤ μg)
    (hg_fin : ∀ u : F, g u ≠ ⊤) {Mg : ℝ≥0} (hg_Lip : LipschitzWith Mg (fun u ↦ (g u).toReal))
    {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {τ : ℕ → ℝ} {β₀ : ℝ} (x₀ : E) (yTilde₀ yDot : F) {k : ℕ}
    (hβ : 0 < asgardBeta τ β₀ (k - 1))
    (hxk : f (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x ≠ ⊤)
    (hyTilde : TauCeti.fenchelConjugate (innerₗ F) g
      (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde ≠ ⊤) :
    (primalObj f g K (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x).toReal -
        (primalOptVal f g K).toReal ≤
      asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k xStar +
        asgardBeta τ β₀ (k - 1) / 2 * (‖yDot‖ + (Mg : ℝ)) ^ 2 := by
  obtain ⟨-, hopt_eq, hle⟩ := toReal_primalObj_sub_le_asgardLyapunov_add hf hg K hμf hμg hg_fin
    hg_Lip hsp x₀ yTilde₀ yDot hβ hxk hyTilde
  rwa [hopt_eq]

/-- Fenchel–Young upper bound `-ℒ(x, y) ≤ D(y)` whenever `f x ≠ ⊤`, `f⋆(-K† y) ≠ ⊤`, and
`g⋆ y ≠ ⊤` (with `g` proper, closed, and convex). -/
theorem neg_saddleLagrangian_le_toReal_dualObj
    {f : E → EReal} {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F)
    {x : E} (hx : f x ≠ ⊤) {y : F}
    (hfc : TauCeti.fenchelConjugate (innerₗ E) f (-ContinuousLinearMap.adjoint K y) ≠ ⊤)
    (hgc : TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤) :
    -saddleLagrangian f g K x y ≤ (dualObj f g K y).toReal := by
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E) hx hfc
  simp only [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hfy
  have hfb := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx (-ContinuousLinearMap.adjoint K y)
  have hgb := hg.fenchelConjugate.ne_bot y
  rw [dualObj_apply, EReal.toReal_add hfc hfb hgc hgb, saddleLagrangian_apply]
  linarith

/-- **Dual objective residual conversion**: when `f⋆` is finite-valued and `MfStar`-Lipschitz and
`(xStar, yStar)` is a saddle point, `D(ỹ^k) ≠ ⊤`, `D⋆ = D(yStar)`, and there exists a conjugate
subgradient witness `xTilde ∈ dom(f)` with `‖xTilde‖ ≤ MfStar`, `‖x₀ - xTilde‖ ≤ ‖x₀‖ + MfStar`,
and `D(ỹ^k) - D(yStar) ≤ 𝒱_k(xTilde) + (β_{k - 1} / 2) * ‖yDot - yStar‖ ^ 2`. -/
theorem exists_subgrad_and_toReal_dualObj_sub_le_asgardLyapunov_add
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 ≤ μf) (hμg : 0 ≤ μg)
    (hfc_fin : ∀ z : E, TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤)
    {MfStar : ℝ≥0}
    (hfc_Lip : LipschitzWith MfStar (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal))
    {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {τ : ℕ → ℝ} {β₀ : ℝ} (x₀ : E) (yTilde₀ yDot : F) {k : ℕ}
    (hβ : 0 < asgardBeta τ β₀ (k - 1))
    (hxk : f (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).x ≠ ⊤)
    (hyTilde : TauCeti.fenchelConjugate (innerₗ F) g
      (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde ≠ ⊤) :
    dualObj f g K (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde ≠ ⊤ ∧
      dualOptVal f g K = dualObj f g K yStar ∧
      ∃ xTilde : E, f xTilde ≠ ⊤ ∧ ‖xTilde‖ ≤ (MfStar : ℝ) ∧
        ‖x₀ - xTilde‖ ≤ ‖x₀‖ + (MfStar : ℝ) ∧
        (dualObj f g K (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde).toReal -
            (dualObj f g K yStar).toReal ≤
          asgardLyapunov f g K μf μg τ β₀ x₀ yTilde₀ yDot k xTilde +
            asgardBeta τ β₀ (k - 1) / 2 * ‖yDot - yStar‖ ^ 2 := by
  set yTildeK := (asgardState f g K μf μg τ β₀ x₀ yTilde₀ yDot k).yTilde
  obtain ⟨⟨xTilde, hxTilde_sub⟩, hxTilde_bd⟩ :=
    exists_mem_subdifferential_and_norm_le_of_lipschitzWith
      hf.fenchelConjugate hfc_fin hfc_Lip (-ContinuousLinearMap.adjoint K yTildeK)
  have hxTilde_norm : ‖xTilde‖ ≤ (MfStar : ℝ) := hxTilde_bd xTilde hxTilde_sub
  have hx₀_sub_norm : ‖x₀ - xTilde‖ ≤ ‖x₀‖ + (MfStar : ℝ) :=
    (norm_sub_le x₀ xTilde).trans (by linarith)
  obtain ⟨hd_top, hxTilde_dom, hd_le⟩ := toReal_dualObj_sub_le_smoothedPrimal_sub hf hg K hsp hβ
    yDot hxk hyTilde hxTilde_sub
  have hd_opt_eq : dualOptVal f g K = dualObj f g K yStar :=
    (hsp.dualOptVal_eq_coe_neg_saddleLagrangian hf hg).trans
      (hsp.dualObj_eq_coe_neg_saddleLagrangian hf hg).symm
  have hlyap := smoothedPrimal_sub_saddleLagrangian_le_asgardLyapunov f g K hμf hμg x₀ yTilde₀
    yDot hβ xTilde
  rw [norm_sub_rev yStar yDot] at hd_le
  refine ⟨hd_top, hd_opt_eq, xTilde, hxTilde_dom, hxTilde_norm, hx₀_sub_norm, ?_⟩
  dsimp only [yTildeK] at hd_le ⊢
  linarith

end LyapunovAndConversions

end Papers.arxiv_2104_01314

end
