module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12989.LyapunovLemmas
public import Papers.arxiv_2102_12989.SlaterProperties

/-!
# Lyapunov Function `R(k)` and Objective Descent Lemma 3 (`lemma:boundedsumF`)

Formalizes Lemma 3 (`lemma:boundedsumF`, `(32)` `eq:sumPhiykystarupperbound`) and its proof in
Appendix B (`ssec:proofoflemmaboundedsumF`, `(45)`–`(57)`) of Wu, Wang, and Lu (`arXiv:2102.12989`).

## Main declarations

- `Papers.«arxiv-2102.12989».SeparatedProblem.lyapunovR`: Lyapunov potential `R(k)`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.lyapunovR_nonneg`: nonnegativity `0 ≤ R(k)`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.liftObjReal_succ_sub_le_lyapunovR_sub`: one-step
  descent `(45)` (`eq:FandRk`).
- `Papers.«arxiv-2102.12989».SeparatedProblem.sum_liftObjReal_sub_le_lyapunovR`: Lemma 3 `(32)`
  (`eq:sumPhiykystarupperbound`).

## Source correspondence

- `lemma:boundedsumF`, `(32)`, `(45)`–`(57)`
  (`nonseparable_JL08_arxiv.tex:645-651,849-886,1015-1022`): `lyapunovR`, `lyapunovR_nonneg`,
  `liftObjReal_succ_sub_le_lyapunovR_sub`, `sum_liftObjReal_sub_le_lyapunovR`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2102_12989

section LyapunovDescent

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-- Lyapunov function `R(k)` in `lemma:boundedsumF` (`nonseparable_JL08_arxiv.tex:650`). -/
noncomputable def SeparatedProblem.lyapunovR {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yStar : YSpace V d pTilde)
    (y v : ℕ → YSpace V d pTilde) (u z : ℕ → USpace V mTilde pTilde)
    (q : ℕ → QSpace V P.V_in pTilde pS) (k : ℕ) : ℝ :=
  let H := WA.HMat mTilde pTilde
  let HPin := H.moorePenrose (isClosed_range_uSpace H)
  let Ms := P.sparseB.adjoint.comp P.sparseB
  let MsPin := Ms.moorePenrose (isClosed_range_ySpace Ms)
  let zStar := P.denseB yStar - P.denseC
  (2 * params.rho)⁻¹ * quadNormSq HPin (z k - zStar) +
    (params.rho / 2) * quadNormSq (WA.WMat mTilde pTilde) (u k) +
    (2 * params.gamma)⁻¹ * quadNormSq MsPin (v k) +
    ((params.gamma * params.lam ^ 2 + params.alpha) / 2) * ‖y k - yStar‖ ^ 2 +
    (1 / 2 : ℝ) * ‖q k‖ ^ 2 - (1 / 2 : ℝ) * ‖P.liftG (y k)‖ ^ 2

theorem SeparatedProblem.lyapunovR_def {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yStar : YSpace V d pTilde)
    (y v : ℕ → YSpace V d pTilde) (u z : ℕ → USpace V mTilde pTilde)
    (q : ℕ → QSpace V P.V_in pTilde pS) (k : ℕ) :
    P.lyapunovR WA params yStar y v u z q k =
      (2 * params.rho)⁻¹ *
          quadNormSq ((WA.HMat mTilde pTilde).moorePenrose
            (isClosed_range_uSpace (WA.HMat mTilde pTilde)))
            (z k - (P.denseB yStar - P.denseC)) +
        (params.rho / 2) * quadNormSq (WA.WMat mTilde pTilde) (u k) +
        (2 * params.gamma)⁻¹ *
          quadNormSq ((P.sparseB.adjoint.comp P.sparseB).moorePenrose
            (isClosed_range_ySpace (P.sparseB.adjoint.comp P.sparseB))) (v k) +
        ((params.gamma * params.lam ^ 2 + params.alpha) / 2) * ‖y k - yStar‖ ^ 2 +
        (1 / 2 : ℝ) * ‖q k‖ ^ 2 - (1 / 2 : ℝ) * ‖P.liftG (y k)‖ ^ 2 := by
  rw [SeparatedProblem.lyapunovR]

private lemma z_mem_range_HMat {G : SimpleGraph V} {WA : WeightMatrixAssm V G}
    {params : IpluxParams} {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q) (k : ℕ) :
    z k ∈ (WA.HMat mTilde pTilde).range := by
  induction k with
  | zero =>
    rw [hseq.z0_eq]
    exact Submodule.smul_mem _ _ ⟨u 0, rfl⟩
  | succ k ih =>
    rw [hseq.z_step k]
    exact Submodule.add_mem _ ih (Submodule.smul_mem _ _ ⟨u (k + 1), rfl⟩)

private lemma norm_liftG_zero_sq_le
    {yStar : YSpace V d pTilde} (hyStar : P.IsLiftedFeasible yStar)
    {y0 : YSpace V d pTilde} (q0 : QSpace V P.V_in pTilde pS)
    (hq0 : q0 = QSpace.max (-P.liftG y0) 0) :
    ‖P.liftG y0‖ ^ 2 ≤ ‖q0‖ ^ 2 + ‖P.liftG y0 - P.liftG yStar‖ ^ 2 := by
  have hgStar : QSpace.le (P.liftG yStar) 0 := (P.isLiftedFeasible_iff.1 hyStar).2.1
  have hcoord : ∀ g gStar : ℝ, gStar ≤ 0 → g ^ 2 ≤ max (-g) 0 ^ 2 + (g - gStar) ^ 2 :=
    fun g gStar hgs ↦ by
      rcases le_total 0 g with hg | hg
      · have hle : g ≤ g - gStar := by linarith
        nlinarith [sq_nonneg (max (-g) 0)]
      · have hle : -g ≤ max (-g) 0 := le_max_left (-g) 0
        nlinarith [sq_nonneg (g - gStar), show 0 ≤ -g by linarith]
  have hgs := QSpace.le_iff.1 hgStar
  rw [PiLp.norm_sq_eq_of_L2 (x := P.liftG y0), PiLp.norm_sq_eq_of_L2 (x := q0),
    PiLp.norm_sq_eq_of_L2 (x := P.liftG y0 - P.liftG yStar), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2 ((P.liftG y0 - P.liftG yStar) i),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have h1 : ∑ j : Fin pTilde, ((P.liftG y0 i).fst.ofLp j) ^ 2 ≤
      ∑ j : Fin pTilde, ((q0 i).fst.ofLp j) ^ 2 +
        ∑ j : Fin pTilde, (((P.liftG y0 - P.liftG yStar) i).fst.ofLp j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hq0, QSpace.max_apply]
    simpa [PiLp.sub_apply, WithLp.sub_fst] using
      hcoord ((P.liftG y0 i).fst.ofLp j) ((P.liftG yStar i).fst.ofLp j)
        (by simpa using coordLE_iff.1 (hgs i).1 j)
  have h2 : ∑ j : Fin (qExtraDim P.V_in pS i), ((P.liftG y0 i).snd.ofLp j) ^ 2 ≤
      ∑ j : Fin (qExtraDim P.V_in pS i), ((q0 i).snd.ofLp j) ^ 2 +
        ∑ j : Fin (qExtraDim P.V_in pS i),
          (((P.liftG y0 - P.liftG yStar) i).snd.ofLp j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hq0, QSpace.max_apply]
    simpa [PiLp.sub_apply, WithLp.sub_snd] using
      hcoord ((P.liftG y0 i).snd.ofLp j) ((P.liftG yStar i).snd.ofLp j)
        (by simpa using coordLE_iff.1 (hgs i).2 j)
  simp only [Real.norm_eq_abs, sq_abs]
  linarith only [h1, h2]

/-- Nonnegativity `0 ≤ R(k)` for all `k ≥ 0` (`nonseparable_JL08_arxiv.tex:650,1017-1022`). -/
theorem SeparatedProblem.lyapunovR_nonneg [Nonempty V] (PA : P.ProbAssm)
    {G : SimpleGraph V} {WA : WeightMatrixAssm V G} {params : IpluxParams}
    {yStar : YSpace V d pTilde} (hyStar : P.IsLiftedFeasible yStar)
    {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q)
    (hL2 : (P.liftGLipConst PA) ^ 2 ≤ params.alpha) (k : ℕ) :
    0 ≤ P.lyapunovR WA params yStar y v u z q k := by
  let H := WA.HMat mTilde pTilde
  let HPin := H.moorePenrose (isClosed_range_uSpace H)
  let Ms := P.sparseB.adjoint.comp P.sparseB
  let MsPin := Ms.moorePenrose (isClosed_range_ySpace Ms)
  have hMs_adj : Ms.adjoint = Ms := by
    dsimp only [Ms]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hMs_psd : ∀ x : YSpace V d pTilde, 0 ≤ ⟪x, Ms x⟫_ℝ := fun x ↦ by
    change 0 ≤ ⟪x, P.sparseB.adjoint (P.sparseB x)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hHPin_psd : ∀ x, 0 ≤ quadNormSq HPin x := fun x ↦
    quadNormSq_nonneg (inner_moorePenrose_nonneg (WA.HMat_adjoint mTilde pTilde)
      WA.inner_HMat_nonneg (isClosed_range_uSpace H)) x
  have hW_psd : ∀ x, 0 ≤ quadNormSq (WA.WMat mTilde pTilde) x := fun x ↦
    quadNormSq_nonneg WA.inner_WMat_nonneg x
  have hMsPin_psd : ∀ x, 0 ≤ quadNormSq MsPin x := fun x ↦
    quadNormSq_nonneg (inner_moorePenrose_nonneg hMs_adj hMs_psd (isClosed_range_ySpace Ms)) x
  have h1 : 0 ≤ (2 * params.rho)⁻¹ * quadNormSq HPin (z k - (P.denseB yStar - P.denseC)) :=
    mul_nonneg (inv_nonneg.2 (mul_nonneg (by norm_num) params.rho_pos.le)) (hHPin_psd _)
  have h2 : 0 ≤ (params.rho / 2) * quadNormSq (WA.WMat mTilde pTilde) (u k) :=
    mul_nonneg (div_nonneg params.rho_pos.le (by norm_num)) (hW_psd _)
  have h3 : 0 ≤ (2 * params.gamma)⁻¹ * quadNormSq MsPin (v k) :=
    mul_nonneg (inv_nonneg.2 (mul_nonneg (by norm_num) params.gamma_pos.le)) (hMsPin_psd _)
  rw [P.lyapunovR_def]
  cases k with
  | zero =>
    have hy0_dom : y 0 ∈ P.liftDom := hseq.y0_dom
    have hyS_dom : yStar ∈ P.liftDom := (P.isLiftedFeasible_iff.1 hyStar).1
    have hG_lip := P.liftG_lipschitz PA hy0_dom hyS_dom
    have hG_sq : ‖P.liftG (y 0) - P.liftG yStar‖ ^ 2 ≤ params.alpha * ‖y 0 - yStar‖ ^ 2 := by
      have h1' : ‖P.liftG (y 0) - P.liftG yStar‖ ^ 2 ≤ (P.liftGLipConst PA * ‖y 0 - yStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hG_lip 2
      have h2' : (P.liftGLipConst PA * ‖y 0 - yStar‖) ^ 2 ≤ params.alpha * ‖y 0 - yStar‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hL2 (sq_nonneg _)
      exact h1'.trans h2'
    have hqG := norm_liftG_zero_sq_le P hyStar (q 0) hseq.q0_eq
    have hgl_nn : 0 ≤ (params.gamma * params.lam ^ 2 / 2) * ‖y 0 - yStar‖ ^ 2 := by
      have hg := params.gamma_pos
      positivity
    have hsplit : ((params.gamma * params.lam ^ 2 + params.alpha) / 2) * ‖y 0 - yStar‖ ^ 2 =
        (params.gamma * params.lam ^ 2 / 2) * ‖y 0 - yStar‖ ^ 2 +
          (1 / 2 : ℝ) * (params.alpha * ‖y 0 - yStar‖ ^ 2) := by
      ring
    dsimp only [HPin, H, MsPin, Ms] at h1 h3
    linarith only [h1, h2, h3, hqG, hG_sq, hgl_nn, hsplit]
  | succ m =>
    have hq_ge := hseq.norm_liftG_le_norm_q_succ m
    have hq_sq : ‖P.liftG (y (m + 1))‖ ^ 2 ≤ ‖q (m + 1)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hq_ge 2
    have hy_nn : 0 ≤
        ((params.gamma * params.lam ^ 2 + params.alpha) / 2) * ‖y (m + 1) - yStar‖ ^ 2 := by
      have hg := params.gamma_pos
      have ha := params.alpha_pos
      positivity
    dsimp only [HPin, H, MsPin, Ms] at h1 h3
    linarith only [h1, h2, h3, hq_sq, hy_nn]

/-- One-step Lyapunov descent `(45)` (`eq:FandRk`, lines 853, 1015–1016):
`Φ(y(ℓ+1)) - Φ(y*) ≤ R(ℓ) - R(ℓ+1)` whenever `α ≥ L_f + L²` and `λ ≥ ‖B^s‖`. -/
theorem SeparatedProblem.liftObjReal_succ_sub_le_lyapunovR_sub [Nonempty V] (PA : P.ProbAssm)
    {G : SimpleGraph V} {WA : WeightMatrixAssm V G} {params : IpluxParams}
    (hα : PA.Lf + (P.liftGLipConst PA) ^ 2 ≤ params.alpha) (hlam : ‖P.sparseB‖ ≤ params.lam)
    {yStar : YSpace V d pTilde} (hyStar : P.IsLiftedFeasible yStar)
    {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q) (ℓ : ℕ) :
    P.liftObjReal (y (ℓ + 1)) - P.liftObjReal yStar ≤
      P.lyapunovR WA params yStar y v u z q ℓ -
        P.lyapunovR WA params yStar y v u z q (ℓ + 1) := by
  have hyk : y ℓ ∈ P.liftDom := SeparatedProblem.IsIpluxSeq.y_mem_liftDom P hseq ℓ
  have hyNew : y (ℓ + 1) ∈ P.liftDom := (hseq.y_step ℓ).1
  have hyS : yStar ∈ P.liftDom := (P.isLiftedFeasible_iff.1 hyStar).1
  have h46 := P.ipluxObjReal_sub_denseQuad_step_le WA PA.h_ne_bot PA.dom_convex PA.h_convex
    PA.g_convex PA.gS_convex params (y ℓ) (v ℓ) (u ℓ) (z ℓ) (q ℓ)
    (SeparatedProblem.IsIpluxSeq.q_nonneg_add_G P hseq ℓ) hyNew hyS (hseq.y_step ℓ).2
  have hgrad : (∑ i : V, ⟪∇ (P.f i) (yToX (y ℓ) i), yToX yStar i - yToX (y ℓ) i⟫_ℝ) -
      (∑ i : V, ⟪∇ (P.f i) (yToX (y ℓ) i), yToX (y (ℓ + 1)) i - yToX (y ℓ) i⟫_ℝ) =
      -⟪∇ P.liftF (y ℓ), y (ℓ + 1) - yStar⟫_ℝ := by
    rw [P.gradient_liftF_eq PA hyk, ySpace_inner_eq, yToX_mkY, yToT_mkY, inner_zero_left, add_zero,
      PiLp.inner_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.toLp_apply, ← inner_sub_right, ← inner_neg_right]
    congr 1
    simp only [map_sub, PiLp.sub_apply]
    abel
  have h47 : P.liftF (y (ℓ + 1)) - P.liftF yStar - (PA.Lf / 2) * ‖y (ℓ + 1) - y ℓ‖ ^ 2 ≤
      -⟪∇ P.liftF (y ℓ), yStar - y (ℓ + 1)⟫_ℝ := by
    have h1 := P.liftF_le_add_inner_add_quad PA hyk hyNew
    have h2 := P.liftF_sub_add_inner_le PA hyk hyS
    have h3 : ⟪∇ P.liftF (y ℓ), y (ℓ + 1) - y ℓ⟫_ℝ - ⟪∇ P.liftF (y ℓ), yStar - y ℓ⟫_ℝ =
        -⟪∇ P.liftF (y ℓ), yStar - y (ℓ + 1)⟫_ℝ := by
      rw [← inner_sub_right, ← inner_neg_right]
      congr 1; abel
    linarith only [h1, h2, h3]
  have h47' : P.liftF (y (ℓ + 1)) - P.liftF yStar - (PA.Lf / 2) * ‖y (ℓ + 1) - y ℓ‖ ^ 2 ≤
      ⟪∇ P.liftF (y ℓ), y (ℓ + 1) - yStar⟫_ℝ := by
    rwa [show -⟪∇ P.liftF (y ℓ), yStar - y (ℓ + 1)⟫_ℝ = ⟪∇ P.liftF (y ℓ), y (ℓ + 1) - yStar⟫_ℝ
      by rw [← inner_neg_right]; congr 1; abel] at h47
  have hexp : ∀ y' : YSpace V d pTilde,
      P.ipluxObjReal WA params (y ℓ) (v ℓ) (u ℓ) (z ℓ) (q ℓ) y' -
          (2 * params.rho)⁻¹ * ‖P.denseB y' - P.denseC‖ ^ 2 =
        (∑ i : V, ⟪∇ (P.f i) (yToX (y ℓ) i), yToX y' i - yToX (y ℓ) i⟫_ℝ) +
          P.Delta1 params.gamma params.lam (v ℓ) (y ℓ) y' +
          P.tildeDelta2 WA params.rho (u ℓ) (z ℓ) y' -
          (2 * params.rho)⁻¹ * ‖P.denseB y' - P.denseC‖ ^ 2 +
          P.tildeDelta3 params.alpha (q ℓ) (y ℓ) y' + (P.liftH y').toReal := fun y' ↦ by
    rw [P.ipluxObjReal_def, P.ipluxSmoothPart_eq_tildeDelta]
    ring
  rw [hexp yStar, hexp (y (ℓ + 1))] at h46
  have h48 : P.liftObjReal (y (ℓ + 1)) - P.liftObjReal yStar ≤
      (P.Delta1 params.gamma params.lam (v ℓ) (y ℓ) yStar -
          P.Delta1 params.gamma params.lam (v ℓ) (y ℓ) (y (ℓ + 1))) +
        (P.tildeDelta2 WA params.rho (u ℓ) (z ℓ) yStar -
          P.tildeDelta2 WA params.rho (u ℓ) (z ℓ) (y (ℓ + 1))) +
        (P.tildeDelta3 params.alpha (q ℓ) (y ℓ) yStar -
          P.tildeDelta3 params.alpha (q ℓ) (y ℓ) (y (ℓ + 1))) +
        (2 * params.rho)⁻¹ * ‖P.denseB (y (ℓ + 1)) - P.denseC‖ ^ 2 -
        (2 * params.rho)⁻¹ * ‖P.denseB yStar - P.denseC‖ ^ 2 +
        params.rho⁻¹ * ⟪P.denseB (y (ℓ + 1)) - P.denseC, P.denseB (yStar - y (ℓ + 1))⟫_ℝ -
        ((params.alpha + params.gamma * params.lam ^ 2) / 2) * ‖yStar - y (ℓ + 1)‖ ^ 2 +
        (PA.Lf / 2) * ‖y (ℓ + 1) - y ℓ‖ ^ 2 := by
    rw [P.liftObjReal_def, P.liftObjReal_def]
    linarith only [h46, h47', hgrad]
  have hyS_sparse : P.sparseB yStar = P.sparseC :=
    sub_eq_zero.1 (P.isLiftedFeasible_iff.1 hyStar).2.2.2
  have hzS_range : P.denseB yStar - P.denseC ∈ (WA.HMat mTilde pTilde).range :=
    (WA.mem_range_HMat_iff _).2 (P.isLiftedFeasible_iff.1 hyStar).2.2.1
  have h51 := P.delta1_sub_le params hlam (yk := y ℓ)
    (SeparatedProblem.IsIpluxSeq.v_mem_range P hseq ℓ) (hseq.v_step ℓ) hyS_sparse
  have h54 := P.tildeDelta2_sub_le WA params (hseq.u_step ℓ) (hseq.z_step ℓ) rfl
    (z_mem_range_HMat P hseq ℓ) hzS_range
  have h56 := P.tildeDelta3_sub_le params (SeparatedProblem.IsIpluxSeq.q_nonneg_add_G P hseq ℓ)
    (P.isLiftedFeasible_iff.1 hyStar).2.1 (P.liftG_lipschitz PA hyNew hyk)
    (hseq.inner_q_liftG_ge ℓ)
  have hrem : (PA.Lf / 2) * ‖y (ℓ + 1) - y ℓ‖ ^ 2 +
      (((P.liftGLipConst PA) ^ 2 - params.alpha) / 2) * ‖y (ℓ + 1) - y ℓ‖ ^ 2 ≤ 0 := by
    nlinarith only [hα, sq_nonneg ‖y (ℓ + 1) - y ℓ‖]
  have hyn1 : ((params.alpha + params.gamma * params.lam ^ 2) / 2) * ‖yStar - y (ℓ + 1)‖ ^ 2 =
      ((params.gamma * params.lam ^ 2 + params.alpha) / 2) * ‖y (ℓ + 1) - yStar‖ ^ 2 := by
    rw [norm_sub_rev, add_comm params.alpha]
  have hyn0 : (params.gamma * params.lam ^ 2 / 2) * ‖y ℓ - yStar‖ ^ 2 +
      (params.alpha / 2) * ‖yStar - y ℓ‖ ^ 2 =
      ((params.gamma * params.lam ^ 2 + params.alpha) / 2) * ‖y ℓ - yStar‖ ^ 2 := by
    rw [norm_sub_rev yStar (y ℓ)]
    ring
  dsimp only at h51 h54
  simp only [mul_sub] at h51 h54 h56
  rw [P.lyapunovR_def, P.lyapunovR_def]
  linarith only [h48, h51, h54, h56, hrem, hyn1, hyn0]

/-- Lemma 3 (`lemma:boundedsumF`, `(32)` `eq:sumPhiykystarupperbound`, lines 645–651):
For `k ≥ 1` (and indeed all `k : ℕ`), `∑_{ℓ=1}^k (Φ(y(ℓ)) - Φ(y*)) ≤ R(0) - R(k)`. -/
theorem SeparatedProblem.sum_liftObjReal_sub_le_lyapunovR [Nonempty V] (PA : P.ProbAssm)
    {G : SimpleGraph V} {WA : WeightMatrixAssm V G} {params : IpluxParams}
    (hα : PA.Lf + (P.liftGLipConst PA) ^ 2 ≤ params.alpha) (hlam : ‖P.sparseB‖ ≤ params.lam)
    {yStar : YSpace V d pTilde} (hyStar : P.IsLiftedFeasible yStar)
    {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q) (k : ℕ) :
    ∑ ℓ ∈ Finset.range k, (P.liftObjReal (y (ℓ + 1)) - P.liftObjReal yStar) ≤
      P.lyapunovR WA params yStar y v u z q 0 -
        P.lyapunovR WA params yStar y v u z q k := by
  have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.range k) ↦
    P.liftObjReal_succ_sub_le_lyapunovR_sub PA hα hlam hyStar hseq ℓ
  rw [Finset.sum_range_sub' (P.lyapunovR WA params yStar y v u z q) k] at hsum
  exact hsum

/-- `Icc 1 k`-indexed form of Lemma 3 (`(32)` `eq:sumPhiykystarupperbound`, line 648). -/
theorem SeparatedProblem.sum_Icc_liftObjReal_sub_le_lyapunovR [Nonempty V] (PA : P.ProbAssm)
    {G : SimpleGraph V} {WA : WeightMatrixAssm V G} {params : IpluxParams}
    (hα : PA.Lf + (P.liftGLipConst PA) ^ 2 ≤ params.alpha) (hlam : ‖P.sparseB‖ ≤ params.lam)
    {yStar : YSpace V d pTilde} (hyStar : P.IsLiftedFeasible yStar)
    {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q) (k : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 k, (P.liftObjReal (y ℓ) - P.liftObjReal yStar) ≤
      P.lyapunovR WA params yStar y v u z q 0 -
        P.lyapunovR WA params yStar y v u z q k := by
  have heq : ∑ ℓ ∈ Finset.Icc 1 k, (P.liftObjReal (y ℓ) - P.liftObjReal yStar) =
      ∑ ℓ ∈ Finset.range k, (P.liftObjReal (y (ℓ + 1)) - P.liftObjReal yStar) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  rw [heq]
  exact P.sum_liftObjReal_sub_le_lyapunovR PA hα hlam hyStar hseq k

end LyapunovDescent

end Papers.arxiv_2102_12989
