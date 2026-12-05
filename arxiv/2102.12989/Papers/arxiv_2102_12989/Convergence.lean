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

public import Papers.arxiv_2102_12989.DistAlgorithm
public import Papers.arxiv_2102_12989.Feasibility

/-!
# `O(1/k)` Convergence Rates (`theo:funcval` and `cor:originalprobconv`)

Formalizes Section 4.1 (`theo:funcval` `(32')`–`(35')`, `cor:originalprobconv` `(36)`–`(40)`)
and Appendices D–E (`ssec:proofoffuncval`, `ssec:proofofcororiginprob`) of Wu, Wang, and Lu
(`arXiv:2102.12989`), proving the `O(1/k)` objective error and constraint-violation convergence
rates for both centralized IPLUX and distributed Algorithm 1 (`IsDistIpluxSeq`).

## Main declarations

- `Papers.«arxiv-2102.12989».SeparatedProblem.convC`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.convVq`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.convVu`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.convVv`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.convRPhi`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.convRPhi'`: exact constants of `theo:funcval`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.convergence_rate_lifted`:
  Theorem 1 (`theo:funcval`, `(32')`–`(35')`).
- `Papers.«arxiv-2102.12989».SeparatedProblem.convergence_rate_centralized`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.convergence_rate_dist`:
  Corollary 1 (`cor:originalprobconv`, `(36)`–`(40)`).

## Source correspondence

- `theo:funcval`, `(32')`–`(35')` (`nonseparable_JL08_arxiv.tex:680-698,1055-1128`):
  `convC`, `convVq`, `convVu`, `convVv`, `convRPhi`, `convRPhi'`, `convergence_rate_lifted`.
- `cor:originalprobconv`, `(36)`–`(40)` (`nonseparable_JL08_arxiv.tex:706-716,1129-1145`):
  `convergence_rate_centralized`, `convergence_rate_dist`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2102_12989

/-! ### 1. Convergence Rate Constants (`theo:funcval`) -/

section ConvergenceConstants

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-- Constant `C` in `theo:funcval` (`nonseparable_JL08_arxiv.tex:695-696`). -/
noncomputable def SeparatedProblem.convC {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yStar : YSpace V d pTilde)
    (qStar : QSpace V P.V_in pTilde pS) (uStar : LocalU mTilde pTilde)
    (vTildeStar : VSeqSpace V P.V_eq mS) (y v : ℕ → YSpace V d pTilde)
    (u z : ℕ → USpace V mTilde pTilde) (q : ℕ → QSpace V P.V_in pTilde pS) : ℝ :=
  let Ms := P.sparseB.adjoint.comp P.sparseB
  let MsPin := Ms.moorePenrose (isClosed_range_ySpace Ms)
  P.lyapunovR WA params yStar y v u z q 0 +
    params.rho * Real.sqrt (Fintype.card V) * ‖uStar‖ *
      quadNorm (WA.WMat mTilde pTilde) (u 0) +
    params.gamma⁻¹ * ‖vTildeStar‖ * quadNorm MsPin (v 0) +
    (params.rho * (Fintype.card V : ℝ) / 2) * ‖uStar‖ ^ 2 +
    (2 * params.gamma)⁻¹ * ‖vTildeStar‖ ^ 2 +
    ‖qStar‖ ^ 2 + (1 / 2 : ℝ) * ‖P.liftG yStar‖ ^ 2

/-- Constant `V_q = 2(‖q*‖ + √C)` in `theo:funcval` (`line 690`). -/
noncomputable def SeparatedProblem.convVq {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yStar : YSpace V d pTilde)
    (qStar : QSpace V P.V_in pTilde pS) (uStar : LocalU mTilde pTilde)
    (vTildeStar : VSeqSpace V P.V_eq mS) (y v : ℕ → YSpace V d pTilde)
    (u z : ℕ → USpace V mTilde pTilde) (q : ℕ → QSpace V P.V_in pTilde pS) : ℝ :=
  2 * (‖qStar‖ + Real.sqrt (P.convC WA params yStar qStar uStar vTildeStar y v u z q))

/-- Constant `V_u = √n (‖u(0)‖_W + √n ‖u*‖ + √(2 C / ρ))` in `theo:funcval` (`line 691`). -/
noncomputable def SeparatedProblem.convVu {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yStar : YSpace V d pTilde)
    (qStar : QSpace V P.V_in pTilde pS) (uStar : LocalU mTilde pTilde)
    (vTildeStar : VSeqSpace V P.V_eq mS) (y v : ℕ → YSpace V d pTilde)
    (u z : ℕ → USpace V mTilde pTilde) (q : ℕ → QSpace V P.V_in pTilde pS) : ℝ :=
  Real.sqrt (Fintype.card V) *
    (quadNorm (WA.WMat mTilde pTilde) (u 0) + Real.sqrt (Fintype.card V) * ‖uStar‖ +
      Real.sqrt (2 * P.convC WA params yStar qStar uStar vTildeStar y v u z q / params.rho))

/-- Constant `V_v = ‖v(0)‖_{((B^s)^T B^s)†} + ‖ṽ*‖ + √(2 γ C)` in `theo:funcval` (`line 692`). -/
noncomputable def SeparatedProblem.convVv {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yStar : YSpace V d pTilde)
    (qStar : QSpace V P.V_in pTilde pS) (uStar : LocalU mTilde pTilde)
    (vTildeStar : VSeqSpace V P.V_eq mS) (y v : ℕ → YSpace V d pTilde)
    (u z : ℕ → USpace V mTilde pTilde) (q : ℕ → QSpace V P.V_in pTilde pS) : ℝ :=
  let Ms := P.sparseB.adjoint.comp P.sparseB
  let MsPin := Ms.moorePenrose (isClosed_range_ySpace Ms)
  quadNorm MsPin (v 0) + ‖vTildeStar‖ +
    Real.sqrt (2 * params.gamma * P.convC WA params yStar qStar uStar vTildeStar y v u z q)

/-- Constant `R_Φ` in `theo:funcval` (`line 693`). -/
noncomputable def SeparatedProblem.convRPhi {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yStar : YSpace V d pTilde)
    (qStar : QSpace V P.V_in pTilde pS) (uStar : LocalU mTilde pTilde)
    (vTildeStar : VSeqSpace V P.V_eq mS) (y v : ℕ → YSpace V d pTilde)
    (u z : ℕ → USpace V mTilde pTilde) (q : ℕ → QSpace V P.V_in pTilde pS) : ℝ :=
  P.convVq WA params yStar qStar uStar vTildeStar y v u z q *
      ⟪QSpace.ones V P.V_in pTilde pS, qStar⟫_ℝ +
    params.rho * P.convVu WA params yStar qStar uStar vTildeStar y v u z q * ‖uStar‖ +
    P.convVv WA params yStar qStar uStar vTildeStar y v u z q * ‖vTildeStar‖ / params.gamma

/-- Constant `R_Φ' = R(0)` in `theo:funcval` (`line 694`). -/
noncomputable def SeparatedProblem.convRPhi' {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yStar : YSpace V d pTilde)
    (y v : ℕ → YSpace V d pTilde) (u z : ℕ → USpace V mTilde pTilde)
    (q : ℕ → QSpace V P.V_in pTilde pS) : ℝ :=
  P.lyapunovR WA params yStar y v u z q 0

end ConvergenceConstants

/-! ### 2. Theorem 1 (`theo:funcval`, `(32')`–`(35')`) -/

section TheoremFuncVal

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  nlinarith [sq_nonneg ‖a - b‖]

private lemma sum_Icc_obj_sub_le_of_geomMult [Nonempty V]
    {G : SimpleGraph V} {WA : WeightMatrixAssm V G} {params : IpluxParams}
    {yStar : YSpace V d pTilde} {qStar : QSpace V P.V_in pTilde pS}
    {uStar : LocalU mTilde pTilde} {vTildeStar : VSeqSpace V P.V_eq mS}
    (hgm : P.IsGeometricMultiplier yStar qStar uStar vTildeStar)
    {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q)
    (hyStar : P.IsLiftedFeasible yStar) {k : ℕ} (hk : 1 ≤ k) :
    let Ms := P.sparseB.adjoint.comp P.sparseB
    let MsPin := Ms.moorePenrose (isClosed_range_ySpace Ms)
    ∑ ℓ ∈ Finset.Icc 1 k, (P.liftObjReal yStar - P.liftObjReal (y ℓ)) ≤
      params.rho * Real.sqrt (Fintype.card V) * ‖uStar‖ *
          (quadNorm (WA.WMat mTilde pTilde) (u k) + quadNorm (WA.WMat mTilde pTilde) (u 0)) +
        ‖qStar‖ * ‖q k‖ +
        params.gamma⁻¹ * ‖vTildeStar‖ * (quadNorm MsPin (v k) + quadNorm MsPin (v 0)) := by
  intro Ms MsPin
  have hMs_adj : Ms.adjoint = Ms := by
    dsimp only [Ms]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hMs_psd : ∀ x : YSpace V d pTilde, 0 ≤ ⟪x, Ms x⟫_ℝ := fun x ↦ by
    change 0 ≤ ⟪x, P.sparseB.adjoint (P.sparseB x)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hMsPin_adj := moorePenrose_adjoint_of_selfAdjoint hMs_adj (isClosed_range_ySpace Ms)
  have hMsPin_psd := inner_moorePenrose_nonneg hMs_adj hMs_psd (isClosed_range_ySpace Ms)
  rcases P.isGeometricMultiplier_iff.1 hgm with ⟨hqS_nn, hmin⟩
  have hsum_gm : ∑ ℓ ∈ Finset.Icc 1 k, (P.liftObjReal yStar - P.liftObjReal (y ℓ)) ≤
      ⟪uStar, ∑ ℓ ∈ Finset.Icc 1 k, kronOnesT V mTilde pTilde (P.denseB (y ℓ) - P.denseC)⟫_ℝ +
        ⟪qStar, ∑ ℓ ∈ Finset.Icc 1 k, P.liftG (y ℓ)⟫_ℝ +
        ⟪vTildeStar, ∑ ℓ ∈ Finset.Icc 1 k, (P.sparseB (y ℓ) - P.sparseC)⟫_ℝ := by
    rw [inner_sum, inner_sum, inner_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    linarith [hmin (y ℓ) (SeparatedProblem.IsIpluxSeq.y_mem_liftDom P hseq ℓ)]
  have hB_cs : ⟪uStar, ∑ ℓ ∈ Finset.Icc 1 k, kronOnesT V mTilde pTilde
        (P.denseB (y ℓ) - P.denseC)⟫_ℝ ≤
      params.rho * Real.sqrt (Fintype.card V) * ‖uStar‖ *
        (quadNorm (WA.WMat mTilde pTilde) (u k) + quadNorm (WA.WMat mTilde pTilde) (u 0)) := by
    have hsum_eq : ∑ ℓ ∈ Finset.Icc 1 k, kronOnesT V mTilde pTilde (P.denseB (y ℓ) - P.denseC) =
        params.rho • kronOnesT V mTilde pTilde (u k - u 0) := by
      rw [← map_sum, P.sum_Icc_kronOnesT_denseB_sub_denseC hseq k]
    rw [hsum_eq, inner_smul_right]
    have hcs := real_inner_le_norm uStar (kronOnesT V mTilde pTilde (u k - u 0))
    have hnorm_u : ‖kronOnesT V mTilde pTilde (u k - u 0)‖ ≤
        Real.sqrt (Fintype.card V) *
          (quadNorm (WA.WMat mTilde pTilde) (u k) + quadNorm (WA.WMat mTilde pTilde) (u 0)) := by
      have hsq : ‖kronOnesT V mTilde pTilde (u k - u 0)‖ ^ 2 ≤
          (Real.sqrt (Fintype.card V) * quadNorm (WA.WMat mTilde pTilde) (u k - u 0)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          quadNorm_sq WA.inner_WMat_nonneg, quadNormSq_def]
        exact WA.norm_kronOnesT_sq_le_card_mul_inner_WMat (u k - u 0)
      have hle1 : ‖kronOnesT V mTilde pTilde (u k - u 0)‖ ≤
          Real.sqrt (Fintype.card V) * quadNorm (WA.WMat mTilde pTilde) (u k - u 0) :=
        le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (quadNorm_nonneg _ _))
      have htri := quadNorm_sub_le (WA.WMat_adjoint mTilde pTilde) WA.inner_WMat_nonneg (u k) (u 0)
      exact hle1.trans (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _))
    have hmul : ⟪uStar, kronOnesT V mTilde pTilde (u k - u 0)⟫_ℝ ≤
        ‖uStar‖ * (Real.sqrt (Fintype.card V) *
          (quadNorm (WA.WMat mTilde pTilde) (u k) + quadNorm (WA.WMat mTilde pTilde) (u 0))) :=
      hcs.trans (mul_le_mul_of_nonneg_left hnorm_u (norm_nonneg _))
    nlinarith [params.rho_pos]
  have hq_cs : ⟪qStar, ∑ ℓ ∈ Finset.Icc 1 k, P.liftG (y ℓ)⟫_ℝ ≤ ‖qStar‖ * ‖q k‖ :=
    (QSpace.inner_le_inner_of_le_right hqS_nn (P.sum_Icc_liftG_le_q hseq k)).trans
      (real_inner_le_norm qStar (q k))
  have hBs_cs : ⟪vTildeStar, ∑ ℓ ∈ Finset.Icc 1 k, (P.sparseB (y ℓ) - P.sparseC)⟫_ℝ ≤
      params.gamma⁻¹ * ‖vTildeStar‖ * (quadNorm MsPin (v k) + quadNorm MsPin (v 0)) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hsum_eq : ∑ ℓ ∈ Finset.Icc 1 k, (P.sparseB (y ℓ) - P.sparseC) =
        (k : ℝ) • (P.sparseB (yBar y k) - P.sparseC) := by
      rw [yBar_def, map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show k + 1 - 1 = k by omega, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        mul_inv_cancel₀ hk_pos.ne', one_smul]
    have hnorm_sum : ‖∑ ℓ ∈ Finset.Icc 1 k, (P.sparseB (y ℓ) - P.sparseC)‖ =
        params.gamma⁻¹ * quadNorm MsPin (v k - v 0) := by
      have hsp := P.norm_sparseB_yBar_sub_sparseC hseq hyStar hk
      change ‖P.sparseB (yBar y k) - P.sparseC‖ = quadNorm MsPin (v k - v 0) / (params.gamma * k)
        at hsp
      rw [hsum_eq, norm_smul, Real.norm_of_nonneg hk_pos.le, hsp]
      field_simp [hk_pos.ne', params.gamma_pos.ne']
    have htri := quadNorm_sub_le hMsPin_adj hMsPin_psd (v k) (v 0)
    have hcs := real_inner_le_norm vTildeStar (∑ ℓ ∈ Finset.Icc 1 k, (P.sparseB (y ℓ) - P.sparseC))
    rw [hnorm_sum] at hcs
    have hmul : ‖vTildeStar‖ * (params.gamma⁻¹ * quadNorm MsPin (v k - v 0)) ≤
        params.gamma⁻¹ * ‖vTildeStar‖ * (quadNorm MsPin (v k) + quadNorm MsPin (v 0)) := by
      calc ‖vTildeStar‖ * (params.gamma⁻¹ * quadNorm MsPin (v k - v 0))
          = (params.gamma⁻¹ * ‖vTildeStar‖) * quadNorm MsPin (v k - v 0) := by ring
        _ ≤ (params.gamma⁻¹ * ‖vTildeStar‖) * (quadNorm MsPin (v k) + quadNorm MsPin (v 0)) :=
          mul_le_mul_of_nonneg_left htri
            (mul_nonneg (inv_nonneg.2 params.gamma_pos.le) (norm_nonneg _))
    exact hcs.trans hmul
  linarith only [hsum_gm, hB_cs, hq_cs, hBs_cs]

/-- Theorem 1 (`theo:funcval`, `(32')`–`(35')`, `nonseparable_JL08_arxiv.tex:680-698,1055-1128`).
-/
theorem SeparatedProblem.convergence_rate_lifted [Nonempty V] (PA : P.ProbAssm)
    {G : SimpleGraph V} {WA : WeightMatrixAssm V G} {params : IpluxParams}
    (hα : PA.Lf + (P.liftGLipConst PA) ^ 2 ≤ params.alpha) (hlam : ‖P.sparseB‖ ≤ params.lam)
    {yStar : YSpace V d pTilde} {qStar : QSpace V P.V_in pTilde pS}
    {uStar : LocalU mTilde pTilde} {vTildeStar : VSeqSpace V P.V_eq mS}
    (hyStar : P.IsLiftedFeasible yStar)
    (hgm : P.IsGeometricMultiplier yStar qStar uStar vTildeStar)
    {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q)
    {k : ℕ} (hk : 1 ≤ k) :
    let Vq := P.convVq WA params yStar qStar uStar vTildeStar y v u z q
    let Vu := P.convVu WA params yStar qStar uStar vTildeStar y v u z q
    let Vv := P.convVv WA params yStar qStar uStar vTildeStar y v u z q
    let RPhi := P.convRPhi WA params yStar qStar uStar vTildeStar y v u z q
    let RPhi' := P.convRPhi' WA params yStar y v u z q
    0 ≤ Vq ∧ 0 ≤ Vu ∧ 0 ≤ Vv ∧ 0 ≤ RPhi ∧ 0 ≤ RPhi' ∧
      QSpace.le (P.liftG (yBar y k)) ((Vq / (k : ℝ)) • QSpace.ones V P.V_in pTilde pS) ∧
      ‖kronOnesT V mTilde pTilde (P.denseB (yBar y k) - P.denseC)‖ ≤ params.rho * Vu / (k : ℝ) ∧
      ‖P.sparseB (yBar y k) - P.sparseC‖ ≤ Vv / (params.gamma * (k : ℝ)) ∧
      -(RPhi / (k : ℝ)) ≤ P.liftObjReal (yBar y k) - P.liftObjReal yStar ∧
      P.liftObjReal (yBar y k) - P.liftObjReal yStar ≤ RPhi' / (k : ℝ) := by
  intro Vq Vu Vv RPhi RPhi'
  let C := P.convC WA params yStar qStar uStar vTildeStar y v u z q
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
  have hMsPin_adj := moorePenrose_adjoint_of_selfAdjoint hMs_adj (isClosed_range_ySpace Ms)
  have hMsPin_psd := inner_moorePenrose_nonneg hMs_adj hMs_psd (isClosed_range_ySpace Ms)
  have hHPin_psd : ∀ x, 0 ≤ quadNormSq HPin x := fun x ↦ by
    rw [quadNormSq_def]
    exact inner_moorePenrose_nonneg (WA.HMat_adjoint mTilde pTilde) WA.inner_HMat_nonneg
      (isClosed_range_uSpace H) x
  have hL2 : (P.liftGLipConst PA) ^ 2 ≤ params.alpha := by
    linarith only [hα, PA.Lf_pos]
  have hR0_nn : 0 ≤ P.lyapunovR WA params yStar y v u z q 0 :=
    P.lyapunovR_nonneg PA hyStar hseq hL2 0
  have hRk_nn : 0 ≤ P.lyapunovR WA params yStar y v u z q k :=
    P.lyapunovR_nonneg PA hyStar hseq hL2 k
  have hC_nn : 0 ≤ C := by
    dsimp only [C, SeparatedProblem.convC]
    have hr := params.rho_pos
    have hg := params.gamma_pos
    have hq0 := quadNorm_nonneg (WA.WMat mTilde pTilde) (u 0)
    have hv0 := quadNorm_nonneg MsPin (v 0)
    positivity
  have hVq_nn : 0 ≤ Vq := by
    dsimp only [Vq, SeparatedProblem.convVq]; positivity
  have hVu_nn : 0 ≤ Vu := by
    dsimp only [Vu, SeparatedProblem.convVu]
    have hq0 := quadNorm_nonneg (WA.WMat mTilde pTilde) (u 0)
    have hr := params.rho_pos
    positivity
  have hVv_nn : 0 ≤ Vv := by
    dsimp only [Vv, SeparatedProblem.convVv]
    have hv0 := quadNorm_nonneg MsPin (v 0)
    have hg := params.gamma_pos
    positivity
  have hRPhi_nn : 0 ≤ RPhi := by
    dsimp only [RPhi, SeparatedProblem.convRPhi]
    have h1q : 0 ≤ ⟪QSpace.ones V P.V_in pTilde pS, qStar⟫_ℝ := by
      refine QSpace.inner_nonneg_of_le (QSpace.le_iff.2 fun i ↦
        ⟨coordLE_iff.2 fun _ ↦ by simp, coordLE_iff.2 fun _ ↦ by simp⟩)
        (P.isGeometricMultiplier_iff.1 hgm).1
    have hr := params.rho_pos
    have hg := params.gamma_pos
    positivity
  have hsum_bd := P.sum_Icc_liftObjReal_sub_le_lyapunovR PA hα hlam hyStar hseq k
  have hsum_neg : ∑ ℓ ∈ Finset.Icc 1 k, (P.liftObjReal yStar - P.liftObjReal (y ℓ)) =
      -∑ ℓ ∈ Finset.Icc 1 k, (P.liftObjReal (y ℓ) - P.liftObjReal yStar) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hRk_upper : P.lyapunovR WA params yStar y v u z q k ≤
      P.lyapunovR WA params yStar y v u z q 0 + ‖qStar‖ * ‖q k‖ +
        params.rho * Real.sqrt (Fintype.card V) * ‖uStar‖ *
          (quadNorm (WA.WMat mTilde pTilde) (u k) + quadNorm (WA.WMat mTilde pTilde) (u 0)) +
        params.gamma⁻¹ * ‖vTildeStar‖ * (quadNorm MsPin (v k) + quadNorm MsPin (v 0)) := by
    have hgm_sum := sum_Icc_obj_sub_le_of_geomMult P hgm hseq hyStar hk
    linarith only [hsum_bd, hsum_neg, hgm_sum]
  have hRk_lower : (params.rho / 2) * quadNorm (WA.WMat mTilde pTilde) (u k) ^ 2 +
      (2 * params.gamma)⁻¹ * quadNorm MsPin (v k) ^ 2 +
      (1 / 4 : ℝ) * ‖q k‖ ^ 2 - (1 / 2 : ℝ) * ‖P.liftG yStar‖ ^ 2 ≤
      P.lyapunovR WA params yStar y v u z q k := by
    have hG_norm : ‖P.liftG (y k)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q k‖ ^ 2 +
        params.alpha * ‖y k - yStar‖ ^ 2 + ‖P.liftG yStar‖ ^ 2 := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hq_ge : ‖P.liftG (y k)‖ ≤ ‖q k‖ := by
        rw [hk_eq]
        exact hseq.norm_liftG_le_norm_q_succ (k - 1)
      have hq_sq : (1 / 2 : ℝ) * ‖P.liftG (y k)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q k‖ ^ 2 := by
        nlinarith [norm_nonneg (P.liftG (y k))]
      have htri := norm_add_sq_le_two_mul (P.liftG (y k) - P.liftG yStar) (P.liftG yStar)
      have hsplit : (P.liftG (y k) - P.liftG yStar) + P.liftG yStar = P.liftG (y k) := by abel
      rw [hsplit] at htri
      have hG_lip : ‖P.liftG (y k) - P.liftG yStar‖ ^ 2 ≤ params.alpha * ‖y k - yStar‖ ^ 2 := by
        have h1 := P.liftG_lipschitz PA (SeparatedProblem.IsIpluxSeq.y_mem_liftDom P hseq k)
          (P.isLiftedFeasible_iff.1 hyStar).1
        have h2 : ‖P.liftG (y k) - P.liftG yStar‖ ^ 2 ≤
            (P.liftGLipConst PA * ‖y k - yStar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hL2 (sq_nonneg _))
      linarith only [htri, hq_sq, hG_lip]
    have hH_nn : 0 ≤ (2 * params.rho)⁻¹ *
        quadNormSq HPin (z k - (P.denseB yStar - P.denseC)) :=
      mul_nonneg (inv_nonneg.2 (mul_nonneg (by norm_num) params.rho_pos.le)) (hHPin_psd _)
    have hy_nn : 0 ≤ (params.gamma * params.lam ^ 2 / 2) * ‖y k - yStar‖ ^ 2 := by
      have hg := params.gamma_pos
      positivity
    rw [P.lyapunovR_def, quadNorm_sq WA.inner_WMat_nonneg, quadNorm_sq hMsPin_psd]
    linarith only [hG_norm, hH_nn, hy_nn]
  have hcomp_sq : (1 / 4 : ℝ) * (‖q k‖ - 2 * ‖qStar‖) ^ 2 +
      (params.rho / 2) * (quadNorm (WA.WMat mTilde pTilde) (u k) -
        Real.sqrt (Fintype.card V) * ‖uStar‖) ^ 2 +
      (2 * params.gamma)⁻¹ * (quadNorm MsPin (v k) - ‖vTildeStar‖) ^ 2 ≤ C := by
    have hsq_n : Real.sqrt (Fintype.card V) ^ 2 = (Fintype.card V : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hid1 : (params.rho / 2) * (Real.sqrt (Fintype.card V) * ‖uStar‖) ^ 2 =
        (params.rho * (Fintype.card V : ℝ) / 2) * ‖uStar‖ ^ 2 := by
      rw [mul_pow, hsq_n]; ring
    have hg_ne : params.gamma ≠ 0 := params.gamma_pos.ne'
    have hid2 : (2 * params.gamma)⁻¹ * (2 * quadNorm MsPin (v k) * ‖vTildeStar‖) =
        params.gamma⁻¹ * ‖vTildeStar‖ * quadNorm MsPin (v k) := by
      field_simp [hg_ne]
    have hquad_exp : (1 / 4 : ℝ) * (‖q k‖ - 2 * ‖qStar‖) ^ 2 +
        (params.rho / 2) * (quadNorm (WA.WMat mTilde pTilde) (u k) -
          Real.sqrt (Fintype.card V) * ‖uStar‖) ^ 2 +
        (2 * params.gamma)⁻¹ * (quadNorm MsPin (v k) - ‖vTildeStar‖) ^ 2 =
        ((params.rho / 2) * quadNorm (WA.WMat mTilde pTilde) (u k) ^ 2 +
          (2 * params.gamma)⁻¹ * quadNorm MsPin (v k) ^ 2 +
          (1 / 4 : ℝ) * ‖q k‖ ^ 2 - (1 / 2 : ℝ) * ‖P.liftG yStar‖ ^ 2) -
          (‖qStar‖ * ‖q k‖ +
            params.rho * Real.sqrt (Fintype.card V) * ‖uStar‖ *
              quadNorm (WA.WMat mTilde pTilde) (u k) +
            params.gamma⁻¹ * ‖vTildeStar‖ * quadNorm MsPin (v k)) +
          (‖qStar‖ ^ 2 + (params.rho * (Fintype.card V : ℝ) / 2) * ‖uStar‖ ^ 2 +
            (2 * params.gamma)⁻¹ * ‖vTildeStar‖ ^ 2 + (1 / 2 : ℝ) * ‖P.liftG yStar‖ ^ 2) := by
      calc (1 / 4 : ℝ) * (‖q k‖ - 2 * ‖qStar‖) ^ 2 +
            (params.rho / 2) * (quadNorm (WA.WMat mTilde pTilde) (u k) -
              Real.sqrt (Fintype.card V) * ‖uStar‖) ^ 2 +
            (2 * params.gamma)⁻¹ * (quadNorm MsPin (v k) - ‖vTildeStar‖) ^ 2
          = (1 / 4 : ℝ) * ‖q k‖ ^ 2 - ‖qStar‖ * ‖q k‖ + ‖qStar‖ ^ 2 +
              ((params.rho / 2) * quadNorm (WA.WMat mTilde pTilde) (u k) ^ 2 -
                params.rho * Real.sqrt (Fintype.card V) * ‖uStar‖ *
                  quadNorm (WA.WMat mTilde pTilde) (u k) +
                (params.rho / 2) * (Real.sqrt (Fintype.card V) * ‖uStar‖) ^ 2) +
              ((2 * params.gamma)⁻¹ * quadNorm MsPin (v k) ^ 2 -
                (2 * params.gamma)⁻¹ * (2 * quadNorm MsPin (v k) * ‖vTildeStar‖) +
                (2 * params.gamma)⁻¹ * ‖vTildeStar‖ ^ 2) := by ring
        _ = _ := by rw [hid1, hid2]; ring
    have hC_eq : C = P.lyapunovR WA params yStar y v u z q 0 +
        params.rho * Real.sqrt (Fintype.card V) * ‖uStar‖ *
          quadNorm (WA.WMat mTilde pTilde) (u 0) +
        params.gamma⁻¹ * ‖vTildeStar‖ * quadNorm MsPin (v 0) +
        (params.rho * (Fintype.card V : ℝ) / 2) * ‖uStar‖ ^ 2 +
        (2 * params.gamma)⁻¹ * ‖vTildeStar‖ ^ 2 +
        ‖qStar‖ ^ 2 + (1 / 2 : ℝ) * ‖P.liftG yStar‖ ^ 2 := rfl
    linarith only [hquad_exp, hRk_lower, hRk_upper, hC_eq]
  have hsq1_nn : 0 ≤ (1 / 4 : ℝ) * (‖q k‖ - 2 * ‖qStar‖) ^ 2 := by positivity
  have hsq2_nn : 0 ≤ (params.rho / 2) * (quadNorm (WA.WMat mTilde pTilde) (u k) -
      Real.sqrt (Fintype.card V) * ‖uStar‖) ^ 2 := by
    have hr := params.rho_pos; positivity
  have hsq3_nn : 0 ≤ (2 * params.gamma)⁻¹ * (quadNorm MsPin (v k) - ‖vTildeStar‖) ^ 2 := by
    have hg := params.gamma_pos; positivity
  have hq_bd : ‖q k‖ ≤ Vq := by
    have h1 : (‖q k‖ - 2 * ‖qStar‖) ^ 2 ≤ (2 * Real.sqrt C) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC_nn]
      linarith
    have h2 : ‖q k‖ - 2 * ‖qStar‖ ≤ 2 * Real.sqrt C :=
      le_of_sq_le_sq h1 (by positivity)
    dsimp only [Vq, SeparatedProblem.convVq]
    linarith
  have hu_bd : ‖kronOnesT V mTilde pTilde (u k - u 0)‖ ≤ Vu := by
    have h1 : (quadNorm (WA.WMat mTilde pTilde) (u k) -
        Real.sqrt (Fintype.card V) * ‖uStar‖) ^ 2 ≤ Real.sqrt (2 * C / params.rho) ^ 2 := by
      have hr := params.rho_pos
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ hr]
      linarith
    have h2 : quadNorm (WA.WMat mTilde pTilde) (u k) ≤
        Real.sqrt (Fintype.card V) * ‖uStar‖ + Real.sqrt (2 * C / params.rho) := by
      have hle := le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
      linarith
    have htri := quadNorm_sub_le (WA.WMat_adjoint mTilde pTilde) WA.inner_WMat_nonneg (u k) (u 0)
    have hsq : ‖kronOnesT V mTilde pTilde (u k - u 0)‖ ^ 2 ≤
        (Real.sqrt (Fintype.card V) * quadNorm (WA.WMat mTilde pTilde) (u k - u 0)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), quadNorm_sq WA.inner_WMat_nonneg,
        quadNormSq_def]
      exact WA.norm_kronOnesT_sq_le_card_mul_inner_WMat (u k - u 0)
    have hle1 : ‖kronOnesT V mTilde pTilde (u k - u 0)‖ ≤
        Real.sqrt (Fintype.card V) * quadNorm (WA.WMat mTilde pTilde) (u k - u 0) :=
      le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (quadNorm_nonneg _ _))
    dsimp only [Vu, SeparatedProblem.convVu]
    exact hle1.trans (mul_le_mul_of_nonneg_left (htri.trans (by linarith)) (Real.sqrt_nonneg _))
  have hv_bd : quadNorm MsPin (v k - v 0) ≤ Vv := by
    have h1 : (quadNorm MsPin (v k) - ‖vTildeStar‖) ^ 2 ≤
        Real.sqrt (2 * params.gamma * C) ^ 2 := by
      have hg := params.gamma_pos
      rw [Real.sq_sqrt (by positivity)]
      have hle : (2 * params.gamma)⁻¹ * (quadNorm MsPin (v k) - ‖vTildeStar‖) ^ 2 ≤ C := by
        linarith
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * params.gamma)
      rwa [mul_inv_cancel_left₀ (by positivity)] at hm
    have h2 : quadNorm MsPin (v k) ≤ ‖vTildeStar‖ + Real.sqrt (2 * params.gamma * C) := by
      have hle := le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
      linarith
    have htri := quadNorm_sub_le hMsPin_adj hMsPin_psd (v k) (v 0)
    dsimp only [Vv, SeparatedProblem.convVv]
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hG_err : QSpace.le (P.liftG (yBar y k))
      ((Vq / (k : ℝ)) • QSpace.ones V P.V_in pTilde pS) := by
    refine QSpace.le_trans (P.liftG_yBar_le_div PA hseq hk) ?_
    refine QSpace.le_trans
      (QSpace.le_smul (inv_nonneg.2 hk_pos.le) (QSpace.le_norm_smul_ones (q k))) ?_
    rw [smul_smul, div_eq_inv_mul]
    have hc : (k : ℝ)⁻¹ * ‖q k‖ ≤ (k : ℝ)⁻¹ * Vq :=
      mul_le_mul_of_nonneg_left hq_bd (inv_nonneg.2 hk_pos.le)
    refine QSpace.le_iff.2 fun i ↦ ⟨coordLE_iff.2 fun ℓ ↦ ?_, coordLE_iff.2 fun ℓ ↦ ?_⟩
    · simpa [PiLp.smul_apply] using hc
    · simpa [PiLp.smul_apply] using hc
  have hB_err : ‖kronOnesT V mTilde pTilde (P.denseB (yBar y k) - P.denseC)‖ ≤
      params.rho * Vu / (k : ℝ) := by
    rw [P.kronOnesT_denseB_yBar_sub_denseC hseq hk, norm_smul,
      Real.norm_of_nonneg (div_nonneg params.rho_pos.le hk_pos.le), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu_bd params.rho_pos.le) hk_pos.le
  have hBs_err : ‖P.sparseB (yBar y k) - P.sparseC‖ ≤ Vv / (params.gamma * (k : ℝ)) := by
    rw [P.norm_sparseB_yBar_sub_sparseC hseq hyStar hk]
    exact div_le_div_of_nonneg_right hv_bd (mul_nonneg params.gamma_pos.le hk_pos.le)
  have hPhi_upper : P.liftObjReal (yBar y k) - P.liftObjReal yStar ≤ RPhi' / (k : ℝ) := by
    have havg := P.liftObjReal_yBar_le PA (SeparatedProblem.IsIpluxSeq.y_mem_liftDom P hseq) hk
    have hsum_k : ∑ ℓ ∈ Finset.Icc 1 k, P.liftObjReal (y ℓ) - (k : ℝ) * P.liftObjReal yStar =
        ∑ ℓ ∈ Finset.Icc 1 k, (P.liftObjReal (y ℓ) - P.liftObjReal yStar) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show k + 1 - 1 = k by omega, nsmul_eq_mul]
    have hmul : (k : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 k, (P.liftObjReal (y ℓ) - P.liftObjReal yStar) ≤
        (k : ℝ)⁻¹ * RPhi' :=
      mul_le_mul_of_nonneg_left
        (by dsimp only [RPhi', SeparatedProblem.convRPhi']; linarith only [hsum_bd, hRk_nn])
        (inv_nonneg.2 hk_pos.le)
    rw [← hsum_k, mul_sub, inv_mul_cancel_left₀ hk_pos.ne', inv_mul_eq_div, inv_mul_eq_div] at hmul
    rw [inv_mul_eq_div] at havg
    linarith only [havg, hmul]
  have hPhi_lower : -(RPhi / (k : ℝ)) ≤ P.liftObjReal (yBar y k) - P.liftObjReal yStar := by
    have hmin := (P.isGeometricMultiplier_iff.1 hgm).2 (yBar y k)
      (P.yBar_mem_liftDom PA (SeparatedProblem.IsIpluxSeq.y_mem_liftDom P hseq) hk)
    have h1 : ⟪qStar, P.liftG (yBar y k)⟫_ℝ ≤
        (Vq / (k : ℝ)) * ⟪QSpace.ones V P.V_in pTilde pS, qStar⟫_ℝ := by
      have hle := QSpace.inner_le_inner_of_le_right (P.isGeometricMultiplier_iff.1 hgm).1 hG_err
      rw [inner_smul_right] at hle
      exact hle.trans_eq (by rw [real_inner_comm])
    have h2 : ⟪uStar, kronOnesT V mTilde pTilde (P.denseB (yBar y k) - P.denseC)⟫_ℝ ≤
        (params.rho * Vu / (k : ℝ)) * ‖uStar‖ := by
      have hcs := real_inner_le_norm uStar
        (kronOnesT V mTilde pTilde (P.denseB (yBar y k) - P.denseC))
      rw [mul_comm]
      exact hcs.trans (mul_le_mul_of_nonneg_left hB_err (norm_nonneg _))
    have h3 : ⟪vTildeStar, P.sparseB (yBar y k) - P.sparseC⟫_ℝ ≤
        (Vv / (params.gamma * (k : ℝ))) * ‖vTildeStar‖ := by
      have hcs := real_inner_le_norm vTildeStar (P.sparseB (yBar y k) - P.sparseC)
      rw [mul_comm]
      exact hcs.trans (mul_le_mul_of_nonneg_left hBs_err (norm_nonneg _))
    have hrhs : (Vq / (k : ℝ)) * ⟪QSpace.ones V P.V_in pTilde pS, qStar⟫_ℝ +
        (params.rho * Vu / (k : ℝ)) * ‖uStar‖ +
        (Vv / (params.gamma * (k : ℝ))) * ‖vTildeStar‖ = RPhi / (k : ℝ) := by
      dsimp only [RPhi, SeparatedProblem.convRPhi]
      ring
    linarith only [hmin, h1, h2, h3, hrhs]
  exact ⟨hVq_nn, hVu_nn, hVv_nn, hRPhi_nn, hR0_nn, hG_err, hB_err, hBs_err, hPhi_lower, hPhi_upper⟩

end TheoremFuncVal

/-! ### 3. Corollary 1 (`cor:originalprobconv`, `(36)`–`(40)`) -/

section CorollaryOriginal

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-- Corollary 1 (`cor:originalprobconv`, `(36)`–`(40)`, `nonseparable_JL08_arxiv.tex:706-716`)
for any centralized IPLUX trajectory `IsIpluxSeq`. -/
theorem SeparatedProblem.convergence_rate_centralized [Nonempty V] (PA : P.ProbAssm)
    {G : SimpleGraph V} {WA : WeightMatrixAssm V G} {params : IpluxParams}
    (hα : PA.Lf + (P.liftGLipConst PA) ^ 2 ≤ params.alpha) (hlam : ‖P.sparseB‖ ≤ params.lam)
    {qStar : QSpace V P.V_in pTilde pS} {uStar : LocalU mTilde pTilde}
    {vTildeStar : VSeqSpace V P.V_eq mS}
    (hgm : P.IsGeometricMultiplier (P.yStar PA) qStar uStar vTildeStar)
    {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q)
    {k : ℕ} (hk : 1 ≤ k) :
    let yS := P.yStar PA
    let Vq := P.convVq WA params yS qStar uStar vTildeStar y v u z q
    let Vu := P.convVu WA params yS qStar uStar vTildeStar y v u z q
    let Vv := P.convVv WA params yS qStar uStar vTildeStar y v u z q
    let RPhi := P.convRPhi WA params yS qStar uStar vTildeStar y v u z q
    let RPhi' := P.convRPhi' WA params yS y v u z q
    let xb := xBar (fun ℓ ↦ yToX (y ℓ)) k
    coordLE (∑ i : V, P.g i (xb i))
      ((((Fintype.card V : ℝ) * Vq + params.rho * Vu) / (k : ℝ)) • onesVec pTilde) ∧
    (∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (xb j))
      ((Vq / (k : ℝ)) • onesVec (pS i))) ∧
    ‖∑ i : V, (Matrix.toEuclideanLin (P.A i) (xb i) - P.b i)‖ ≤ params.rho * Vu / (k : ℝ) ∧
    (∀ i ∈ P.V_eq, ‖(∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (xb j)) - P.bS i‖ ≤
      Vv / (params.gamma * (k : ℝ))) ∧
    -(RPhi / (k : ℝ)) ≤ P.objReal xb - P.objReal PA.xStar ∧
    P.objReal xb - P.objReal PA.xStar ≤ RPhi' / (k : ℝ) := by
  intro yS Vq Vu Vv RPhi RPhi' xb
  obtain ⟨_, _, _, _, _, hG_err, hB_err, hBs_err, hPhi_lo, hPhi_hi⟩ :=
    P.convergence_rate_lifted PA hα hlam (P.yStar_isLiftedFeasible PA) hgm hseq hk
  have hxb_eq : xb = yToX (yBar y k) := (yToX_yBar y k).symm
  let tb := yToT (yBar y k)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hB_sq : ‖kronOnesT V mTilde pTilde (P.denseB (yBar y k) - P.denseC)‖ ^ 2 =
      ‖∑ i : V, (Matrix.toEuclideanLin (P.A i) (xb i) - P.b i)‖ ^ 2 +
        ‖∑ i : V, tb i‖ ^ 2 := by
    rw [P.kronOnesT_denseB_sub_denseC, WithLp.prod_norm_sq_eq_of_L2]
    simp [xb, tb, hxb_eq]
  have hA_bd : ‖∑ i : V, (Matrix.toEuclideanLin (P.A i) (xb i) - P.b i)‖ ≤
      params.rho * Vu / (k : ℝ) := by
    have hnn : 0 ≤ ‖∑ i : V, tb i‖ ^ 2 := sq_nonneg _
    have h1 : ‖∑ i : V, (Matrix.toEuclideanLin (P.A i) (xb i) - P.b i)‖ ≤
        ‖kronOnesT V mTilde pTilde (P.denseB (yBar y k) - P.denseC)‖ :=
      le_of_sq_le_sq (by linarith only [hB_sq, hnn]) (norm_nonneg _)
    exact h1.trans hB_err
  have ht_bd : ‖∑ i : V, tb i‖ ≤ params.rho * Vu / (k : ℝ) := by
    have hnn : 0 ≤ ‖∑ i : V, (Matrix.toEuclideanLin (P.A i) (xb i) - P.b i)‖ ^ 2 := sq_nonneg _
    have h1 : ‖∑ i : V, tb i‖ ≤
        ‖kronOnesT V mTilde pTilde (P.denseB (yBar y k) - P.denseC)‖ :=
      le_of_sq_le_sq (by linarith only [hB_sq, hnn]) (norm_nonneg _)
    exact h1.trans hB_err
  have hg_diff : ∀ i : V, coordLE (P.g i (xb i) - tb i) ((Vq / (k : ℝ)) • onesVec pTilde) :=
    fun i ↦ coordLE_iff.2 fun ℓ ↦ by
      have h1 := coordLE_iff.1 (QSpace.le_iff.1 hG_err i).1 ℓ
      simpa [hxb_eq, tb, P.liftG_apply, P.liftGi_fst] using h1
  have hg_sum : coordLE (∑ i : V, P.g i (xb i))
      ((((Fintype.card V : ℝ) * Vq + params.rho * Vu) / (k : ℝ)) • onesVec pTilde) := by
    refine coordLE_iff.2 fun ℓ ↦ ?_
    have hdiff_sum : (∑ i : V, P.g i (xb i) - ∑ i : V, tb i).ofLp ℓ ≤
        (Fintype.card V : ℝ) * (Vq / (k : ℝ)) := by
      have hs : (∑ i : V, P.g i (xb i) - ∑ i : V, tb i).ofLp ℓ =
          ∑ i : V, (P.g i (xb i) - tb i).ofLp ℓ := by
        simp [WithLp.ofLp_sum, Finset.sum_sub_distrib]
      rw [hs]
      calc ∑ i : V, (P.g i (xb i) - tb i).ofLp ℓ
          ≤ ∑ _ : V, (Vq / (k : ℝ)) := Finset.sum_le_sum fun i _ ↦ by
              simpa using coordLE_iff.1 (hg_diff i) ℓ
        _ = (Fintype.card V : ℝ) * (Vq / (k : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have ht_comp : (∑ i : V, tb i).ofLp ℓ ≤ params.rho * Vu / (k : ℝ) := by
      have hcomp : |(∑ i : V, tb i).ofLp ℓ| ≤ ‖∑ i : V, tb i‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∑ i : V, tb i) ℓ
      exact (le_abs_self _).trans (hcomp.trans ht_bd)
    simp only [PiLp.sub_apply] at hdiff_sum
    simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    have hadd : ((Fintype.card V : ℝ) * Vq + params.rho * Vu) / (k : ℝ) =
        (Fintype.card V : ℝ) * (Vq / (k : ℝ)) + params.rho * Vu / (k : ℝ) := by
      ring
    linarith only [hdiff_sum, ht_comp, hadd]
  have hgs_bd : ∀ i ∈ P.V_in,
      coordLE (∑ j ∈ P.S_in i, P.gS i j (xb j)) ((Vq / (k : ℝ)) • onesVec (pS i)) :=
    fun i hi ↦ coordLE_iff.2 fun ℓ ↦ by
      have h1 := coordLE_iff.1 (QSpace.le_iff.1 hG_err i).2 (Fin.cast (qExtraDim_of_mem hi).symm ℓ)
      simp only [P.liftG_apply, P.liftGi_snd_of_mem hi, PiLp.smul_apply, QSpace.ones_apply,
        smul_eq_mul, onesVec_apply, mul_one] at h1 ⊢
      simpa [hxb_eq] using h1
  have hAs_bd : ∀ i ∈ P.V_eq,
      ‖(∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (xb j)) - P.bS i‖ ≤
        Vv / (params.gamma * (k : ℝ)) := fun i hi ↦ by
    have hsq : ‖(∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (xb j)) - P.bS i‖ ^ 2 ≤
        ‖P.sparseB (yBar y k) - P.sparseC‖ ^ 2 := by
      rw [P.sparseB_sub_sparseC_norm_sq (yBar y k)]
      simpa [hxb_eq] using Finset.single_le_sum
        (fun j _ ↦ sq_nonneg
          ‖(∑ ℓ ∈ P.S_eq j, Matrix.toEuclideanLin (P.AS j ℓ) (yToX (yBar y k) ℓ)) - P.bS j‖) hi
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hBs_err
  have hobj_eq : P.objReal xb - P.objReal PA.xStar =
      P.liftObjReal (yBar y k) - P.liftObjReal yS := by
    have hfeas_yS : yS ∈ P.liftDom :=
      (P.isLiftedFeasible_iff.1 (P.yStar_isLiftedFeasible PA)).1
    have hyS_obj : P.objReal PA.xStar = P.liftObjReal yS := by
      rw [P.liftObjReal_eq_objReal PA.h_ne_bot hfeas_yS]
      dsimp only [yS]
      rw [P.yStar_def, P.yToX_liftState]
    rw [hxb_eq, ← P.liftObjReal_eq_objReal PA.h_ne_bot
      (P.yBar_mem_liftDom PA (SeparatedProblem.IsIpluxSeq.y_mem_liftDom P hseq) hk), hyS_obj]
  rw [hobj_eq]
  exact ⟨hg_sum, hgs_bd, hA_bd, hAs_bd, hPhi_lo, hPhi_hi⟩

/-- Corollary 1 (`cor:originalprobconv`, `(36)`–`(40)`, `nonseparable_JL08_arxiv.tex:706-716`)
directly stated for distributed Algorithm 1 trajectories `IsDistIpluxSeq`. -/
theorem SeparatedProblem.convergence_rate_dist [Nonempty V] (PA : P.ProbAssm)
    {G : SimpleGraph V} {WA : WeightMatrixAssm V G} {params : IpluxParams}
    (hα : PA.Lf + (P.liftGLipConst PA) ^ 2 ≤ params.alpha) (hlam : ‖P.sparseB‖ ≤ params.lam)
    {qStar : QSpace V P.V_in pTilde pS} {uStar : LocalU mTilde pTilde}
    {vTildeStar : VSeqSpace V P.V_eq mS}
    (hgm : P.IsGeometricMultiplier (P.yStar PA) qStar uStar vTildeStar)
    {x : ℕ → XSpace V d} {t : ℕ → TSpace V pTilde} {vx : ℕ → XSpace V d}
    {u z : ℕ → USpace V mTilde pTilde} {q s : ℕ → QSpace V P.V_in pTilde pS}
    {r : ℕ → XSpace V d} (hdist : P.IsDistIpluxSeq WA params x t vx u z q s r)
    {k : ℕ} (hk : 1 ≤ k) :
    let y := fun ℓ ↦ mkY (x ℓ, t ℓ)
    let v := fun ℓ ↦ mkY (vx ℓ, 0)
    let yS := P.yStar PA
    let Vq := P.convVq WA params yS qStar uStar vTildeStar y v u z q
    let Vu := P.convVu WA params yS qStar uStar vTildeStar y v u z q
    let Vv := P.convVv WA params yS qStar uStar vTildeStar y v u z q
    let RPhi := P.convRPhi WA params yS qStar uStar vTildeStar y v u z q
    let RPhi' := P.convRPhi' WA params yS y v u z q
    let xb := xBar x k
    coordLE (∑ i : V, P.g i (xb i))
      ((((Fintype.card V : ℝ) * Vq + params.rho * Vu) / (k : ℝ)) • onesVec pTilde) ∧
    (∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (xb j))
      ((Vq / (k : ℝ)) • onesVec (pS i))) ∧
    ‖∑ i : V, (Matrix.toEuclideanLin (P.A i) (xb i) - P.b i)‖ ≤ params.rho * Vu / (k : ℝ) ∧
    (∀ i ∈ P.V_eq, ‖(∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (xb j)) - P.bS i‖ ≤
      Vv / (params.gamma * (k : ℝ))) ∧
    -(RPhi / (k : ℝ)) ≤ P.objReal xb - P.objReal PA.xStar ∧
    P.objReal xb - P.objReal PA.xStar ≤ RPhi' / (k : ℝ) := by
  have hseq := SeparatedProblem.IsDistIpluxSeq.toIsIpluxSeq P PA.h_ne_bot hdist
  have hconv := P.convergence_rate_centralized PA hα hlam hgm hseq hk
  have hx_eq : xBar (fun ℓ ↦ yToX (mkY (x ℓ, t ℓ))) k = xBar x k := by
    simp only [xBar_def, yToX_mkY]
  simpa only [hx_eq] using hconv

end CorollaryOriginal

end Papers.arxiv_2102_12989
