module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan
   Li, Qiao-Li Dong, "Convergence Analysis of Projection Method for Variational Inequalities",
   arXiv:2101.09081 (v1), https://arxiv.org/abs/2101.09081, DOI:
   https://doi.org/10.1007/s40314-019-0955-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09081.Algorithm

/-!
# Boundedness, Step Vanishing, and Null Residual Estimates

This module formalizes the Step 1 ambient-start counterexample, Lemma 4.1 (`\label{nece1}`), and
Lemma 4.2 (`\label{nece3}`) from Section 4 (`\label{Sec:Convergence}`) of Yekini Shehu,
Olaniyi S. Iyiola, Xiao-Huan Li, and Qiao-Li Dong, *Convergence Analysis of Projection Method for
Variational Inequalities* (`arXiv:2101.09081v1`). It establishes a counterexample showing that
initializing $x_0 = x_1 \notin C$ can leave the Armijo backtracking set empty at $n = 1$,
Lyapunov dissipation and summability of squared consecutive iterate differences, vanishing of
consecutive and inertial step norms, convergence of solution distances and boundedness of all
generated sequences (`algSeq`, `rawAlgSeq`, `algW`, `algZ`, `algY`, and their operator images),
and vanishing of both weighted and unweighted projected residuals `η_n ‖w_n - z_n‖^2 → 0` and
`‖w_n - z_n‖ → 0`.

## Main declarations

- **Step 1 ambient-start counterexample**:
  `Papers.«arxiv-2101.09081».exists_counterexample_armijo_outside_affine`.
- **Asymptotic step estimates and boundedness (Lemma 4.1 `\label{nece1}`)**:
  `Papers.«arxiv-2101.09081».summable_norm_algSeq_succ_sub_sq_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».summable_norm_algSeq_succ_sub_sq`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algSeq_succ_sub_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algSeq_succ_sub`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algW_sub_algSeq_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algW_sub_algSeq`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algSeq_succ_sub_algW_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algSeq_succ_sub_algW`,
  `Papers.«arxiv-2101.09081».exists_tendsto_norm_algSeq_sub_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».exists_tendsto_norm_algSeq_sub`,
  `Papers.«arxiv-2101.09081».isBounded_range_algSeq_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_range_algSeq`,
  `Papers.«arxiv-2101.09081».isBounded_range_rawAlgSeq`,
  `Papers.«arxiv-2101.09081».isBounded_range_algW_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_image_algW_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_range_algZ_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_range_algY_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_image_algY_of_pseudoMonotone`.
- **Null residual and Armijo step-size estimates (Lemma 4.2 `\label{nece3}`)**:
  `Papers.«arxiv-2101.09081».tendsto_algEta_mul_norm_algW_sub_algZ_sq_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_algEta_mul_norm_algW_sub_algZ_sq`,
  `Papers.«arxiv-2101.09081».tendsto_rawAlgEta_mul_norm_rawAlgW_sub_rawAlgZ_sq`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algW_sub_algZ_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algW_sub_algZ`,
  `Papers.«arxiv-2101.09081».tendsto_norm_rawAlgW_sub_rawAlgZ`.

## Source correspondence

Anchored to `YN_Weak-PseudoVI_012018__1_.tex` (`arXiv:2101.09081v1`,
Section 4 `\label{Sec:Convergence}`):

- Lemma 4.1 (`\label{nece1}`, lines 422–555):
  `Papers.«arxiv-2101.09081».summable_norm_algSeq_succ_sub_sq_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».summable_norm_algSeq_succ_sub_sq`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algSeq_succ_sub_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algSeq_succ_sub`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algW_sub_algSeq_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algW_sub_algSeq`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algSeq_succ_sub_algW_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algSeq_succ_sub_algW`,
  `Papers.«arxiv-2101.09081».exists_tendsto_norm_algSeq_sub_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».exists_tendsto_norm_algSeq_sub`,
  `Papers.«arxiv-2101.09081».isBounded_range_algSeq_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_range_algSeq`,
  `Papers.«arxiv-2101.09081».isBounded_range_rawAlgSeq`,
  `Papers.«arxiv-2101.09081».isBounded_range_algW_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_image_algW_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_range_algZ_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_range_algY_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».isBounded_image_algY_of_pseudoMonotone`.
- Lemma 4.2 (`\label{nece3}`, lines 563–662):
  `Papers.«arxiv-2101.09081».tendsto_algEta_mul_norm_algW_sub_algZ_sq_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_algEta_mul_norm_algW_sub_algZ_sq`,
  `Papers.«arxiv-2101.09081».tendsto_rawAlgEta_mul_norm_rawAlgW_sub_rawAlgZ_sq`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algW_sub_algZ_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».tendsto_norm_algW_sub_algZ`,
  `Papers.«arxiv-2101.09081».tendsto_norm_rawAlgW_sub_rawAlgZ`.

## Formalization notes

- **Statement discrepancy in Algorithm 1 Step 1 (`\label{Alg:AlgL}`, `arXiv:2101.09081v1`,
  line 333)**:
  Step 1 initializes $x_0 = x_1 \in H$ rather than $x_0 = x_1 \in C$, while Step 3 searches along
  $w_n - \gamma^m r(w_n)$. When $C$ is a proper closed affine subspace and $x_0 = x_1 \notin C$, the
  feasible residual inequality `\eqref{load2}` ($\langle F(w), r(w)\rangle \ge \|r(w)\|^2$ for
  $w \in C$) need not hold at $w_1 = x_1 \notin C$, leaving the Armijo backtracking set in Step 3
  empty at $n = 1$ despite $r(w_1) \neq 0$, even when $F$ is globally monotone, uniformly
  continuous, and sequentially weakly continuous on $H$ with nonempty $\mathrm{SOL}$
  (`Papers.«arxiv-2101.09081».exists_counterexample_armijo_outside_affine`). Initializing
  $x_0 = x_1 \in C$ and projecting onto $C \cap C_n$ (`Papers.«arxiv-2101.09081».algSeq`) keeps all
  iterates in $C$ and yields Lemma 4.1 and Lemma 4.2.
-/

public section

namespace Papers.arxiv_2101_09081

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Step 1 Ambient Starting Point Counterexample -/

section Step1Counterexample

private abbrev E2' := EuclideanSpace ℝ (Fin 2)

private lemma inner_e2' (u v : E2') : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` showing that if the starting point `x₀` lies
outside a proper closed affine subspace `C`, then even for a globally monotone, uniformly
continuous, sequentially weakly continuous operator `F` with
`(0 : _) ∈ GameTheory.viSolSet (C : Set _) F`, admissible parameters
`IsAdmissibleParamSchedule αSeq α β δ σ`, `αSeq n ∈ (0, 1)`, `σ ∈ (0, 1)`, and `γ ∈ (0, 1)`, at
step `n = 1` the residual `viResidual (C : Set _) F (algW ... x₀ 1)` is nonzero while
`armijoSet (C : Set _) F σ γ (algW ... x₀ 1) = ∅`. -/
theorem exists_counterexample_armijo_outside_affine :
    ∃ (C : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (αSeq : ℕ → ℝ) (α β δ σ γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      (C : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      IsClosed (C : Set (EuclideanSpace ℝ (Fin 2))) ∧
      GameTheory.IsMonotoneOperatorOn univ F ∧
      UniformContinuous F ∧
      IsUniformContinuousOnBounded univ F ∧
      IsSeqWeaklyContinuous F ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ GameTheory.viSolSet (C : Set (EuclideanSpace ℝ (Fin 2))) F ∧
      IsAdmissibleParamSchedule αSeq α β δ σ ∧
      (∀ n, αSeq n ∈ Ioo 0 1) ∧
      σ ∈ Ioo 0 1 ∧
      γ ∈ Ioo 0 1 ∧
      x₀ ∉ (C : Set (EuclideanSpace ℝ (Fin 2))) ∧
      viResidual (C : Set (EuclideanSpace ℝ (Fin 2))) F
        (algW (C : Set (EuclideanSpace ℝ (Fin 2))) F αSeq σ γ x₀ 1) ≠ 0 ∧
      armijoSet (C : Set (EuclideanSpace ℝ (Fin 2))) F σ γ
        (algW (C : Set (EuclideanSpace ℝ (Fin 2))) F αSeq σ γ x₀ 1) = ∅ := by
  let S : Submodule ℝ E2' :=
    { carrier := {u : E2' | u 1 = 0}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢; linarith
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }
  let C : AffineSubspace ℝ E2' := S.toAffineSubspace
  have hC_coe : (C : Set E2') = {u : E2' | u 1 = 0} := Submodule.coe_toAffineSubspace S
  have hC_closed : IsClosed (C : Set E2') := by
    rw [hC_coe]; exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
  have hC_ne : (C : Set E2').Nonempty := ⟨0, by simp [hC_coe]⟩
  let c₀ : E2' := WithLp.toLp 2 ![0, -1]
  let F : E2' → E2' := fun _ ↦ c₀
  have hF_mon : GameTheory.IsMonotoneOperatorOn univ F :=
    GameTheory.isMonotoneOperatorOn_iff.mpr fun _ _ _ _ ↦ by simp [F]
  have h0_sol : (0 : E2') ∈ GameTheory.viSolSet (C : Set E2') F := by
    refine mem_viSolSet_iff.mpr ⟨by simp [hC_coe], fun y hy ↦ ?_⟩
    rw [hC_coe, mem_ofPred_eq] at hy; rw [sub_zero, inner_e2']; simp [F, c₀, hy]
  have hproj_C (u : E2') : Metric.nearestPointProj (C : Set E2') u = WithLp.toLp 2 ![u 0, 0] := by
    symm
    refine (eq_nearestPointProj_iff_inner_le_zero hC_ne hC_closed C.convex).mpr ⟨by simp [hC_coe],
      fun y hy ↦ ?_⟩
    rw [hC_coe, mem_ofPred_eq] at hy; rw [inner_e2']; simp [hy]
  let αSeq : ℕ → ℝ := fun _ ↦ 1 / 5
  let x₀ : E2' := WithLp.toLp 2 ![0, 2]
  have hw₁ : algW (C : Set E2') F αSeq (1 / 2) (1 / 2) x₀ 1 = x₀ := algW_one _ _ _ _ _ _
  have hr₁ : viResidual (C : Set E2') F x₀ = WithLp.toLp 2 ![0, 2] := by
    rw [viResidual_def, hproj_C]; ext i; fin_cases i <;> simp [x₀, F, c₀]
  have hr₁_ne :
      viResidual (C : Set E2') F (algW (C : Set E2') F αSeq (1 / 2) (1 / 2) x₀ 1) ≠ 0 := by
    rw [hw₁, hr₁]; intro h0
    have h1 : (WithLp.toLp 2 ![0, 2] : E2') 1 = (0 : E2') 1 := congrArg (fun u : E2' ↦ u 1) h0
    norm_num at h1
  have harmijo_empty :
      armijoSet (C : Set E2') F (1 / 2) (1 / 2)
        (algW (C : Set E2') F αSeq (1 / 2) (1 / 2) x₀ 1) = ∅ := by
    rw [hw₁]; refine eq_empty_iff_forall_notMem.mpr fun m hm ↦ ?_
    rw [mem_armijoSet_iff_viResidual, hr₁] at hm
    change ((1 / 2 : ℝ) / 2) * ‖(WithLp.toLp 2 ![0, 2] : E2')‖ ^ 2 ≤
      ⟪c₀, WithLp.toLp 2 ![0, 2]⟫_ℝ at hm
    have hlhs : 0 ≤ ((1 / 2 : ℝ) / 2) * ‖(WithLp.toLp 2 ![0, 2] : E2')‖ ^ 2 := by positivity
    rw [inner_e2'] at hm; simp [c₀] at hm; linarith
  have hparam := isAdmissibleParamSchedule_one_fifth
  exact ⟨C, F, αSeq, 1 / 5, 1 / 5, 8 / 5, 1 / 2, 1 / 2, x₀, hC_ne, hC_closed, hF_mon,
    uniformContinuous_const, fun _ _ _ ↦ uniformContinuous_const.uniformContinuousOn,
    isSeqWeaklyContinuous_iff.mpr fun _ _ _ ↦ tendsto_const_nhds,
    h0_sol, hparam.2.2, hparam.1, hparam.2.1, by norm_num, by simp [hC_coe, x₀], hr₁_ne,
    harmijo_empty⟩

end Step1Counterexample

/-! ### Section 4: Asymptotic Step Estimates and Boundedness -/

section BoundednessAndStepVanishing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_algSeq_succ_sub_sq_le_inertial_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F) {αSeq : ℕ → ℝ}
    {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {x₀ xStar : H} (hx₀ : x₀ ∈ C)
    (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {n : ℕ} (hn : 1 ≤ n) :
    ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - xStar‖ ^ 2 -
        (1 + αSeq n) * ‖algSeq (C : Set H) F αSeq σ γ x₀ n - xStar‖ ^ 2 +
        αSeq n * ‖algSeq (C : Set H) F αSeq σ γ x₀ (n - 1) - xStar‖ ^ 2 ≤
      (αSeq n * inertialRho (αSeq n) δ σ - 1) *
          ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) -
            algSeq (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 +
        inertialLambda (αSeq n) δ σ *
          ‖algSeq (C : Set H) F αSeq σ γ x₀ n -
            algSeq (C : Set H) F αSeq σ γ x₀ (n - 1)‖ ^ 2 := by
  set x := algSeq (C : Set H) F αSeq σ γ x₀
  set w := algW (C : Set H) F αSeq σ γ x₀
  set ρ := inertialRho (αSeq n) δ σ
  have hfejer : ‖x (n + 1) - xStar‖ ^ 2 ≤ ‖w n - xStar‖ ^ 2 - ‖x (n + 1) - w n‖ ^ 2 := by
    have hproj := norm_nearestPointProj_sub_sq_le
      (inter_algHalfspace_nonempty hC_closed (F := F) (αSeq := αSeq) (σ := σ) hγ₀ hγ₁ hx₀ n)
      (hC_closed.inter (isClosed_algHalfspace _ _ _ _ _ _ n))
      (C.convex.inter (convex_algHalfspace _ _ _ _ _ _ n)) (w n)
      (mem_inter_algHalfspace_of_mem_viSolSet_of_pseudoMonotone hC_closed hF_pmon
        (αSeq := αSeq) (σ := σ) hγ₀ hγ₁ hx₀ hxStar n)
    rw [← algSeq_succ_of_one_le _ _ _ _ _ _ hn] at hproj
    rwa [norm_sub_rev (w n) (x (n + 1))] at hproj
  have hw_combo : w n - xStar =
      (1 + αSeq n) • (x n - xStar) + (1 - (1 + αSeq n)) • (x (n - 1) - xStar) := by
    dsimp only [w]; rw [algW_def]; module
  have hw_sq : ‖w n - xStar‖ ^ 2 =
      (1 + αSeq n) * ‖x n - xStar‖ ^ 2 - αSeq n * ‖x (n - 1) - xStar‖ ^ 2 +
        αSeq n * (1 + αSeq n) * ‖x n - x (n - 1)‖ ^ 2 := by
    have hsub : (x n - xStar) - (x (n - 1) - xStar) = x n - x (n - 1) := by abel
    rw [hw_combo, norm_affine_combo_sq_eq (1 + αSeq n), hsub]; ring
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]; rw [inertialRho_def]
    exact one_div_pos.mpr (hparam.alphaSeq_add_delta_sigma_pos n)
  have hαn : 0 ≤ αSeq n := hparam.alphaSeq_nonneg n
  have hyoung : 2 * ⟪x (n + 1) - x n, x n - x (n - 1)⟫_ℝ ≤
      ρ * ‖x (n + 1) - x n‖ ^ 2 + ρ⁻¹ * ‖x n - x (n - 1)‖ ^ 2 := by
    have hsq : 0 ≤ ‖Real.sqrt ρ • (x (n + 1) - x n) -
        (Real.sqrt ρ)⁻¹ • (x n - x (n - 1))‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ρ),
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ρ)), mul_pow, mul_pow,
      Real.sq_sqrt hρ_pos.le, inv_pow, Real.sq_sqrt hρ_pos.le,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc (Real.sqrt ρ),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hρ_pos).ne', one_mul] at hsq
    linarith
  have hxw_sq : ‖x (n + 1) - w n‖ ^ 2 ≥
      (1 - αSeq n * ρ) * ‖x (n + 1) - x n‖ ^ 2 +
        (αSeq n ^ 2 - αSeq n * ρ⁻¹) * ‖x n - x (n - 1)‖ ^ 2 := by
    have hdiff : x (n + 1) - w n = (x (n + 1) - x n) + (-(αSeq n • (x n - x (n - 1)))) := by
      dsimp only [w]; rw [algW_def]; abel
    rw [hdiff, norm_add_sq_eq, norm_neg, norm_smul, Real.norm_of_nonneg hαn, inner_neg_right,
      real_inner_smul_right, mul_pow]
    have hmul : 2 * αSeq n * ⟪x (n + 1) - x n, x n - x (n - 1)⟫_ℝ ≤
        αSeq n * ρ * ‖x (n + 1) - x n‖ ^ 2 + αSeq n * ρ⁻¹ * ‖x n - x (n - 1)‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hyoung hαn; linarith
    linarith
  have hlam : inertialLambda (αSeq n) δ σ =
      αSeq n * (1 + αSeq n) + αSeq n * ρ⁻¹ - αSeq n ^ 2 := by
    rw [inertialLambda_def]
    change αSeq n * (1 + αSeq n) + αSeq n * ((1 - αSeq n * ρ) / ρ) = _
    field_simp [hρ_pos.ne']; ring
  calc ‖x (n + 1) - xStar‖ ^ 2 - (1 + αSeq n) * ‖x n - xStar‖ ^ 2 +
          αSeq n * ‖x (n - 1) - xStar‖ ^ 2
      ≤ (‖w n - xStar‖ ^ 2 - ‖x (n + 1) - w n‖ ^ 2) - (1 + αSeq n) * ‖x n - xStar‖ ^ 2 +
          αSeq n * ‖x (n - 1) - xStar‖ ^ 2 := by linarith
    _ = αSeq n * (1 + αSeq n) * ‖x n - x (n - 1)‖ ^ 2 - ‖x (n + 1) - w n‖ ^ 2 := by
        rw [hw_sq]; ring
    _ ≤ (αSeq n * ρ - 1) * ‖x (n + 1) - x n‖ ^ 2 +
          inertialLambda (αSeq n) δ σ * ‖x n - x (n - 1)‖ ^ 2 := by
        rw [hlam]; linarith

private lemma lyapunov_step_le_neg_beta_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F) {αSeq : ℕ → ℝ}
    {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {x₀ xStar : H} (hx₀ : x₀ ∈ C)
    (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {n : ℕ} (hn : 1 ≤ n) :
    let ψ : ℕ → ℝ := fun k ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ k - xStar‖ ^ 2
    let ε : ℕ → ℝ := fun k ↦
      ψ k - αSeq k * ψ (k - 1) +
        inertialLambda (αSeq k) δ σ *
          ‖algSeq (C : Set H) F αSeq σ γ x₀ k - algSeq (C : Set H) F αSeq σ γ x₀ (k - 1)‖ ^ 2
    ε (n + 1) - ε n ≤
      -β * ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 := by
  dsimp only
  have hstep := norm_algSeq_succ_sub_sq_le_inertial_of_pseudoMonotone hC_closed hF_pmon hparam
    hγ₀ hγ₁ hx₀ hxStar hn
  have hmono : αSeq n * ‖algSeq (C : Set H) F αSeq σ γ x₀ n - xStar‖ ^ 2 ≤
      αSeq (n + 1) * ‖algSeq (C : Set H) F αSeq σ γ x₀ n - xStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hparam.alphaSeq_mono n) (sq_nonneg _)
  have hmul : (αSeq n * inertialRho (αSeq n) δ σ - 1 + inertialLambda (αSeq (n + 1)) δ σ) *
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 ≤
      -β * ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hparam.step_dissipation_le_neg_beta n) (sq_nonneg _)
  simp only [Nat.add_sub_cancel]
  linarith

/-- Summability of squared successive differences
`∑' n, ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq ... n‖ ^ 2` when `F` is
pseudo-monotone on `C`. -/
theorem summable_norm_algSeq_succ_sub_sq_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Summable fun n ↦
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 := by
  obtain ⟨xStar, hxStar⟩ := hsol
  let x := algSeq (C : Set H) F αSeq σ γ x₀
  let ψ : ℕ → ℝ := fun k ↦ ‖x k - xStar‖ ^ 2
  let ε : ℕ → ℝ := fun k ↦
    ψ k - αSeq k * ψ (k - 1) + inertialLambda (αSeq k) δ σ * ‖x k - x (k - 1)‖ ^ 2
  have hdec : ∀ k, ε (k + 2) - ε (k + 1) ≤ -β * ‖x (k + 2) - x (k + 1)‖ ^ 2 := fun k ↦
    lyapunov_step_le_neg_beta_of_pseudoMonotone hC_closed hF_pmon hparam hγ₀ hγ₁ hx₀ hxStar
      (Nat.le_add_left 1 k)
  have hε_anti : Antitone (fun k ↦ ε (k + 1)) := antitone_nat_of_succ_le fun k ↦ by
    have hβ : 0 ≤ β * ‖x (k + 2) - x (k + 1)‖ ^ 2 := mul_nonneg hparam.beta_pos.le (sq_nonneg _)
    linarith [hdec k]
  have hε_lower : ∀ n, -α * ψ n ≤ ε (n + 1) := fun n ↦ by
    have hlam : 0 ≤ inertialLambda (αSeq (n + 1)) δ σ * ‖x (n + 1) - x n‖ ^ 2 :=
      mul_nonneg (hparam.inertialLambda_nonneg (n + 1)) (sq_nonneg _)
    have hα_mul := mul_le_mul_of_nonneg_right (hparam.alphaSeq_le (n + 1)) (sq_nonneg ‖x n - xStar‖)
    change -α * ψ n ≤ ψ (n + 1) - αSeq (n + 1) * ψ n +
      inertialLambda (αSeq (n + 1)) δ σ * ‖x (n + 1) - x n‖ ^ 2
    linarith [sq_nonneg ‖x (n + 1) - xStar‖]
  have hψ_rec : ∀ n, ψ (n + 1) ≤ α * ψ n + ε 1 := fun n ↦ by
    have h2 : ε (n + 1) ≤ ε 1 := hε_anti (Nat.zero_le n)
    have hlam : 0 ≤ inertialLambda (αSeq (n + 1)) δ σ * ‖x (n + 1) - x n‖ ^ 2 :=
      mul_nonneg (hparam.inertialLambda_nonneg (n + 1)) (sq_nonneg _)
    have hα_mul := mul_le_mul_of_nonneg_right (hparam.alphaSeq_le (n + 1)) (sq_nonneg ‖x n - xStar‖)
    change ψ (n + 1) - αSeq (n + 1) * ψ n +
      inertialLambda (αSeq (n + 1)) δ σ * ‖x (n + 1) - x n‖ ^ 2 ≤ ε 1 at h2
    linarith
  have h1α : 0 < 1 - α := hparam.one_sub_alpha_pos
  have hψ_bdd : ∀ n, ψ n ≤ ψ 0 + max (ε 1) 0 / (1 - α) := fun n ↦ by
    induction n with
    | zero => linarith [div_nonneg (le_max_right (ε 1) 0) h1α.le]
    | succ n ih =>
      have hid : α * (ψ 0 + max (ε 1) 0 / (1 - α)) + max (ε 1) 0 =
          α * ψ 0 + max (ε 1) 0 / (1 - α) := by field_simp [h1α.ne']; ring
      have hαψ : α * ψ 0 ≤ ψ 0 := mul_le_of_le_one_left (sq_nonneg _) hparam.alpha_lt_one.le
      nlinarith [hψ_rec n, le_max_left (ε 1) 0, hparam.alpha_nonneg]
  set M : ℝ := (ε 1 + α * (ψ 0 + max (ε 1) 0 / (1 - α))) / β
  have hsum_shift : Summable (fun k ↦ ‖x (k + 2) - x (k + 1)‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := M) fun n ↦ ?_
    have htel := Finset.sum_range_sub' (fun k ↦ ε (k + 1)) n
    have hβsum : β * ∑ k ∈ Finset.range n, ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ ε 1 - ε (n + 1) := by
      rw [Finset.mul_sum, ← htel]
      exact Finset.sum_le_sum fun k _ ↦ by linarith [hdec k]
    have h2 : α * ψ n ≤ α * (ψ 0 + max (ε 1) 0 / (1 - α)) :=
      mul_le_mul_of_nonneg_left (hψ_bdd n) hparam.alpha_nonneg
    exact (le_div_iff₀' hparam.beta_pos).mpr (by linarith [hε_lower n])
  exact (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hsum_shift)

/-- Summability of squared successive differences
`∑' n, ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq ... n‖ ^ 2` for monotone `F`. -/
theorem summable_norm_algSeq_succ_sub_sq
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Summable fun n ↦
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 :=
  summable_norm_algSeq_succ_sub_sq_of_pseudoMonotone hC_closed hF_mon.isPseudoMonotoneOperatorOn
    hsol hparam hγ₀ hγ₁ hx₀

/-- Vanishing of consecutive iterate steps `‖x_{n+1} - x_n‖ → 0` when `F` is pseudo-monotone
on `C`. -/
theorem tendsto_norm_algSeq_succ_sub_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖)
      atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖ ^ 2)
      atTop (𝓝 0) :=
    (summable_norm_algSeq_succ_sub_sq_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀ hγ₁
      hx₀).tendsto_atTop_zero
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- Vanishing of consecutive iterate steps `‖x_{n+1} - x_n‖ → 0` for monotone `F`. -/
theorem tendsto_norm_algSeq_succ_sub
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖)
      atTop (𝓝 0) :=
  tendsto_norm_algSeq_succ_sub_of_pseudoMonotone hC_closed hF_mon.isPseudoMonotoneOperatorOn
    hsol hparam hγ₀ hγ₁ hx₀

/-- Vanishing of inertial perturbation `‖w_n - x_n‖ → 0` when `F` is pseudo-monotone on `C`. -/
theorem tendsto_norm_algW_sub_algSeq_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦ ‖algW (C : Set H) F αSeq σ γ x₀ n - algSeq (C : Set H) F αSeq σ γ x₀ n‖)
      atTop (𝓝 0) := by
  have hshift : Tendsto (fun n ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ n -
      algSeq (C : Set H) F αSeq σ γ x₀ (n - 1)‖) atTop (𝓝 0) := by
    have h1 := (tendsto_norm_algSeq_succ_sub_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀ hγ₁
      hx₀).comp (tendsto_sub_atTop_nat 1)
    refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only [Function.comp_def]; rw [Nat.sub_add_cancel hn]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hshift.const_mul α)
  have hdiff : algW (C : Set H) F αSeq σ γ x₀ n - algSeq (C : Set H) F αSeq σ γ x₀ n =
      αSeq n • (algSeq (C : Set H) F αSeq σ γ x₀ n - algSeq (C : Set H) F αSeq σ γ x₀ (n - 1)) := by
    rw [algW_def, add_sub_cancel_left]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (hparam.alphaSeq_nonneg n)]
  exact mul_le_mul_of_nonneg_right (hparam.alphaSeq_le n) (norm_nonneg _)

/-- Vanishing of inertial perturbation `‖w_n - x_n‖ → 0` for monotone `F`. -/
theorem tendsto_norm_algW_sub_algSeq
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦ ‖algW (C : Set H) F αSeq σ γ x₀ n - algSeq (C : Set H) F αSeq σ γ x₀ n‖)
      atTop (𝓝 0) :=
  tendsto_norm_algW_sub_algSeq_of_pseudoMonotone hC_closed hF_mon.isPseudoMonotoneOperatorOn
    hsol hparam hγ₀ hγ₁ hx₀

/-- Vanishing of half-space projection step `‖x_{n+1} - w_n‖ → 0` when `F` is pseudo-monotone
on `C`. -/
theorem tendsto_norm_algSeq_succ_sub_algW_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algW (C : Set H) F αSeq σ γ x₀ n‖)
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun n ↦
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖ +
        ‖algW (C : Set H) F αSeq σ γ x₀ n - algSeq (C : Set H) F αSeq σ γ x₀ n‖) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_norm_algSeq_succ_sub_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀ hγ₁
        hx₀).add
      (tendsto_norm_algW_sub_algSeq_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀ hγ₁ hx₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  calc ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algW (C : Set H) F αSeq σ γ x₀ n‖
      = ‖(algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n) -
          (algW (C : Set H) F αSeq σ γ x₀ n - algSeq (C : Set H) F αSeq σ γ x₀ n)‖ := by
        congr 1; abel
    _ ≤ _ := norm_sub_le _ _

/-- Vanishing of half-space projection step `‖x_{n+1} - w_n‖ → 0` for monotone `F`. -/
theorem tendsto_norm_algSeq_succ_sub_algW
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algW (C : Set H) F αSeq σ γ x₀ n‖)
      atTop (𝓝 0) :=
  tendsto_norm_algSeq_succ_sub_algW_of_pseudoMonotone hC_closed hF_mon.isPseudoMonotoneOperatorOn
    hsol hparam hγ₀ hγ₁ hx₀

/-- Convergence of distances `‖x_n - xStar‖` for every solution
`xStar ∈ GameTheory.viSolSet (C : Set H) F` when `F` is pseudo-monotone on `C`. -/
theorem exists_tendsto_norm_algSeq_sub_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ xStar : H} (hx₀ : x₀ ∈ C)
    (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) :
    ∃ l ≥ 0, Tendsto (fun n ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ n - xStar‖) atTop (𝓝 l) := by
  have hsum_step := summable_norm_algSeq_succ_sub_sq_of_pseudoMonotone hC_closed hF_pmon
    ⟨xStar, hxStar⟩ hparam hγ₀ hγ₁ hx₀
  have hδ_sum : Summable (fun n ↦ inertialLambda (αSeq (n + 1)) δ σ *
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algSeq (C : Set H) F αSeq σ γ x₀ n‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hparam.inertialLambda_nonneg (n + 1)) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right (hparam.inertialLambda_le (n + 1)) (sq_nonneg _))
      (hsum_step.mul_left _)
  have hrec : ∀ n, 1 ≤ n →
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - xStar‖ ^ 2 ≤
        ‖algSeq (C : Set H) F αSeq σ γ x₀ n - xStar‖ ^ 2 +
          αSeq n * (‖algSeq (C : Set H) F αSeq σ γ x₀ n - xStar‖ ^ 2 -
            ‖algSeq (C : Set H) F αSeq σ γ x₀ (n - 1) - xStar‖ ^ 2) +
          inertialLambda (αSeq n) δ σ *
            ‖algSeq (C : Set H) F αSeq σ γ x₀ n -
              algSeq (C : Set H) F αSeq σ γ x₀ (n - 1)‖ ^ 2 := by
    intro n hn
    have hstep := norm_algSeq_succ_sub_sq_le_inertial_of_pseudoMonotone hC_closed hF_pmon hparam
      hγ₀ hγ₁ hx₀ hxStar hn
    have hαρ_le : αSeq n * inertialRho (αSeq n) δ σ ≤ 1 := by
      rw [inertialRho_def, mul_one_div]
      exact div_le_one_of_le₀
        (by linarith [mul_nonneg hparam.delta_pos.le hparam.sigma_pos.le])
        (hparam.alphaSeq_add_delta_sigma_pos n).le
    have hneg_term : (αSeq n * inertialRho (αSeq n) δ σ - 1) *
        ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) -
          algSeq (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hαρ_le) (sq_nonneg _)
    linarith
  have hal := alvarez_inertial_convergence
    (ψ := fun n ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ n - xStar‖ ^ 2)
    (δSeq := fun n ↦ inertialLambda (αSeq n) δ σ *
      ‖algSeq (C : Set H) F αSeq σ γ x₀ n - algSeq (C : Set H) F αSeq σ γ x₀ (n - 1)‖ ^ 2)
    (fun _ ↦ sq_nonneg _) (fun n _ ↦ mul_nonneg (hparam.inertialLambda_nonneg n) (sq_nonneg _))
    (fun n _ ↦ hparam.alphaSeq_nonneg n) (fun n _ ↦ hparam.alphaSeq_le n)
    hparam.alpha_lt_one hrec hδ_sum
  rcases hal with ⟨-, ψStar, hψStar, hlim_sq⟩
  refine ⟨Real.sqrt ψStar, Real.sqrt_nonneg _, ?_⟩
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hlim_sq.sqrt

/-- Convergence of distances `‖x_n - xStar‖` for every solution
`xStar ∈ GameTheory.viSolSet (C : Set H) F` when `F` is monotone on `C`. -/
theorem exists_tendsto_norm_algSeq_sub
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ xStar : H} (hx₀ : x₀ ∈ C)
    (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) :
    ∃ l ≥ 0, Tendsto (fun n ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ n - xStar‖) atTop (𝓝 l) :=
  exists_tendsto_norm_algSeq_sub_of_pseudoMonotone hC_closed hF_mon.isPseudoMonotoneOperatorOn
    hparam hγ₀ hγ₁ hx₀ hxStar

private lemma isBounded_range_of_exists_tendsto_norm_sub {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {xStar : E} {l : ℝ} (hl : Tendsto (fun n ↦ ‖u n - xStar‖) atTop (𝓝 l)) :
    Bornology.IsBounded (range u) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl 1 one_pos
  set M := max (|l| + 1) (∑ k ∈ Finset.range N, ‖u k - xStar‖)
  refine isBounded_iff_forall_norm_le.mpr ⟨M + ‖xStar‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have htri : ‖u n‖ ≤ ‖xStar‖ + ‖u n - xStar‖ := norm_le_insert' (u n) xStar
  have hun : ‖u n - xStar‖ ≤ M := by
    rcases lt_or_ge n N with hn | hn
    · exact (Finset.single_le_sum (f := fun k ↦ ‖u k - xStar‖) (fun k _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have hd := hN n hn; rw [Real.dist_eq] at hd
      have h1 := le_abs_self (‖u n - xStar‖ - l); have h2 := le_abs_self l
      exact (by linarith : ‖u n - xStar‖ ≤ |l| + 1).trans (le_max_left _ _)
  linarith

/-- Boundedness of `range (algSeq (C : Set H) F αSeq σ γ x₀)` when `F` is pseudo-monotone
on `C`. -/
theorem isBounded_range_algSeq_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Bornology.IsBounded (range (algSeq (C : Set H) F αSeq σ γ x₀)) := by
  obtain ⟨xStar, hxStar⟩ := hsol
  obtain ⟨_, -, hl⟩ :=
    exists_tendsto_norm_algSeq_sub_of_pseudoMonotone hC_closed hF_pmon hparam hγ₀ hγ₁ hx₀ hxStar
  exact isBounded_range_of_exists_tendsto_norm_sub hl

/-- Boundedness of `range (algSeq (C : Set H) F αSeq σ γ x₀)` when `F` is monotone on `C`. -/
theorem isBounded_range_algSeq
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Bornology.IsBounded (range (algSeq (C : Set H) F αSeq σ γ x₀)) :=
  isBounded_range_algSeq_of_pseudoMonotone hC_closed hF_mon.isPseudoMonotoneOperatorOn
    hsol hparam hγ₀ hγ₁ hx₀

/-- Unconstrained ambient corollary: boundedness of `range (rawAlgSeq univ F αSeq σ γ x₀)` when
`F` is monotone on `Set.univ` with nonempty solution set. -/
theorem isBounded_range_rawAlgSeq
    {F : H → H} (hF_mon : GameTheory.IsMonotoneOperatorOn univ F)
    (hsol : (GameTheory.viSolSet univ F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (x₀ : H) :
    Bornology.IsBounded (range (rawAlgSeq univ F αSeq σ γ x₀)) := by
  rw [← algSeq_univ_eq_rawAlgSeq]
  exact isBounded_range_algSeq (C := (⊤ : AffineSubspace ℝ H)) isClosed_univ hF_mon hsol hparam
    hγ₀ hγ₁ (AffineSubspace.mem_top ℝ H x₀)

/-- Boundedness of the inertial extrapolation sequence `range (algW ...)` when `F` is
pseudo-monotone on `C`. -/
theorem isBounded_range_algW_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Bornology.IsBounded (range (algW (C : Set H) F αSeq σ γ x₀)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_algSeq_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀ hγ₁ hx₀)
  refine isBounded_iff_forall_norm_le.mpr ⟨(1 + 2 * α) * R, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [algW_def]
  have hsub : ‖algSeq (C : Set H) F αSeq σ γ x₀ n -
      algSeq (C : Set H) F αSeq σ γ x₀ (n - 1)‖ ≤ R + R :=
    (norm_sub_le _ _).trans (add_le_add (hR _ (mem_range_self n)) (hR _ (mem_range_self (n - 1))))
  have hmul : αSeq n * ‖algSeq (C : Set H) F αSeq σ γ x₀ n -
      algSeq (C : Set H) F αSeq σ γ x₀ (n - 1)‖ ≤ α * (R + R) :=
    mul_le_mul (hparam.alphaSeq_le n) hsub (norm_nonneg _) hparam.alpha_nonneg
  have htri : ‖algSeq (C : Set H) F αSeq σ γ x₀ n +
      αSeq n • (algSeq (C : Set H) F αSeq σ γ x₀ n -
        algSeq (C : Set H) F αSeq σ γ x₀ (n - 1))‖ ≤
      ‖algSeq (C : Set H) F αSeq σ γ x₀ n‖ +
        αSeq n * ‖algSeq (C : Set H) F αSeq σ γ x₀ n -
          algSeq (C : Set H) F αSeq σ γ x₀ (n - 1)‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (hparam.alphaSeq_nonneg n)]
  linarith [hR _ (mem_range_self n)]

/-- Boundedness of `F '' range (algW ...)` when `F` is pseudo-monotone and uniformly continuous on
bounded subsets of `C`. -/
theorem isBounded_image_algW_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Bornology.IsBounded (F '' range (algW (C : Set H) F αSeq σ γ x₀)) :=
  isBounded_image_of_uniformContinuousOn_bounded_convex C.convex hF_uc
    (range_subset_iff.mpr fun n ↦ algW_mem hC_closed hγ₀ hγ₁ hx₀ n)
    (isBounded_range_algW_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀ hγ₁ hx₀)

/-- Boundedness of the projected forward sequence `range (algZ ...)` when `F` is pseudo-monotone
and uniformly continuous on bounded subsets of `C`. -/
theorem isBounded_range_algZ_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Bornology.IsBounded (range (algZ (C : Set H) F αSeq σ γ x₀)) := by
  obtain ⟨Rw, hRw⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_algW_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀ hγ₁ hx₀)
  obtain ⟨RF, hRF⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_image_algW_of_pseudoMonotone hC_closed hF_pmon hF_uc hsol hparam hγ₀ hγ₁ hx₀)
  have hlip := lipschitzWith_one_nearestPointProj ⟨x₀, hx₀⟩ hC_closed C.convex
  refine isBounded_iff_forall_norm_le.mpr
    ⟨‖Metric.nearestPointProj (C : Set H) 0‖ + (Rw + RF), ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [algZ_def]
  have hdist : ‖Metric.nearestPointProj (C : Set H) (algW (C : Set H) F αSeq σ γ x₀ n -
      F (algW (C : Set H) F αSeq σ γ x₀ n)) - Metric.nearestPointProj (C : Set H) 0‖ ≤
      ‖algW (C : Set H) F αSeq σ γ x₀ n - F (algW (C : Set H) F αSeq σ γ x₀ n)‖ := by
    simpa [dist_eq_norm] using hlip.dist_le_mul (algW (C : Set H) F αSeq σ γ x₀ n -
      F (algW (C : Set H) F αSeq σ γ x₀ n)) 0
  have hsub : ‖algW (C : Set H) F αSeq σ γ x₀ n - F (algW (C : Set H) F αSeq σ γ x₀ n)‖ ≤
      Rw + RF :=
    (norm_sub_le _ _).trans (add_le_add (hRw _ (mem_range_self n))
      (hRF _ ⟨_, mem_range_self n, rfl⟩))
  linarith [norm_le_insert'
    (Metric.nearestPointProj (C : Set H) (algW (C : Set H) F αSeq σ γ x₀ n -
      F (algW (C : Set H) F αSeq σ γ x₀ n)))
    (Metric.nearestPointProj (C : Set H) 0)]

/-- Boundedness of the Armijo anchor sequence `range (algY ...)` when `F` is pseudo-monotone and
uniformly continuous on bounded subsets of `C`. -/
theorem isBounded_range_algY_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Bornology.IsBounded (range (algY (C : Set H) F αSeq σ γ x₀)) := by
  obtain ⟨Rw, hRw⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_algW_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀ hγ₁ hx₀)
  obtain ⟨Rz, hRz⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_algZ_of_pseudoMonotone hC_closed hF_pmon hF_uc hsol hparam hγ₀ hγ₁ hx₀)
  refine isBounded_iff_forall_norm_le.mpr ⟨Rw + (Rw + Rz), ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [algY_eq_sub_smul]
  have hsub : ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖ ≤
      Rw + Rz :=
    (norm_sub_le _ _).trans (add_le_add (hRw _ (mem_range_self n)) (hRz _ (mem_range_self n)))
  have hmul : algEta (C : Set H) F αSeq σ γ x₀ n *
      ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖ ≤ 1 * (Rw + Rz) := by
    rw [algEta_def]
    exact mul_le_mul (armijoStepSize_le_one hγ₀ hγ₁ _) hsub (norm_nonneg _) zero_le_one
  have htri : ‖algW (C : Set H) F αSeq σ γ x₀ n - algEta (C : Set H) F αSeq σ γ x₀ n •
        (algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n)‖ ≤
      ‖algW (C : Set H) F αSeq σ γ x₀ n‖ + algEta (C : Set H) F αSeq σ γ x₀ n *
        ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, algEta_def, Real.norm_of_nonneg (armijoStepSize_nonneg hγ₀ _)]
  linarith [hRw _ (mem_range_self n)]

/-- Boundedness of `F '' range (algY ...)` when `F` is pseudo-monotone and uniformly continuous on
bounded subsets of `C`. -/
theorem isBounded_image_algY_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Bornology.IsBounded (F '' range (algY (C : Set H) F αSeq σ γ x₀)) :=
  isBounded_image_of_uniformContinuousOn_bounded_convex C.convex hF_uc
    (range_subset_iff.mpr fun n ↦ algY_mem hC_closed hγ₀ hγ₁ hx₀ n)
    (isBounded_range_algY_of_pseudoMonotone hC_closed hF_pmon hF_uc hsol hparam hγ₀ hγ₁ hx₀)

end BoundednessAndStepVanishing

/-! ### Section 4: Null Residual and Step-Size Estimates -/

section NullSubsequences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Convergence `η_n ‖w_n - z_n‖^2 → 0` when `F` is pseudo-monotone and uniformly continuous on
bounded subsets of `C`, with `σ < 2` and `0 ≤ γ < 1`. -/
theorem tendsto_algEta_mul_norm_algW_sub_algZ_sq_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦
        algEta (C : Set H) F αSeq σ γ x₀ n *
          ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_image_algY_of_pseudoMonotone hC_closed hF_pmon hF_uc hsol hparam hγ₀ hγ₁.le hx₀)
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hFy_le : ∀ n, ‖F (algY (C : Set H) F αSeq σ γ x₀ n)‖ ≤ M := fun n ↦
    (hM₀ _ ⟨_, mem_range_self n, rfl⟩).trans (le_max_left _ _)
  have hstep_le : ∀ n, 1 ≤ n →
      algEta (C : Set H) F αSeq σ γ x₀ n *
          ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 ≤
        (2 * M / σ) *
          ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algW (C : Set H) F αSeq σ γ x₀ n‖ := by
    intro n hn
    set w := algW (C : Set H) F αSeq σ γ x₀ n
    set z := algZ (C : Set H) F αSeq σ γ x₀ n
    set η := algEta (C : Set H) F αSeq σ γ x₀ n
    set y := algY (C : Set H) F αSeq σ γ x₀ n
    have hK_ne := inter_algHalfspace_nonempty hC_closed (F := F) (αSeq := αSeq) (σ := σ) hγ₀
      hγ₁.le hx₀ n
    have hdist_eq :
        Metric.infDist w ((C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ n) =
          ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - w‖ := by
      rw [infDist_eq_norm_sub_nearestPointProj hK_ne
        (hC_closed.inter (isClosed_algHalfspace _ _ _ _ _ _ n))
        (C.convex.inter (convex_algHalfspace _ _ _ _ _ _ n)),
        ← algSeq_succ_of_one_le _ _ _ _ _ _ hn, norm_sub_rev]
    have hsublevel : M⁻¹ * max (sepFunc F y w) 0 ≤
        Metric.infDist w (algHalfspace (C : Set H) F αSeq σ γ x₀ n) := by
      rw [algHalfspace_def, sepHalfspaceAt_def]
      exact inv_mul_max_le_infDist_sublevel hM_pos ⟨y, self_mem_sepHalfspaceAt F y⟩
        (fun u v ↦ (abs_sepFunc_sub_le F y u v).trans
          (mul_le_mul_of_nonneg_right (hFy_le n) (norm_nonneg _))) w
    have hmax_ge : (σ * η / 2) * ‖w - z‖ ^ 2 ≤ max (sepFunc F y w) 0 :=
      (half_mul_norm_sub_sq_le_sepFunc_algW hC_closed hF_uc.continuousOn hσ₂ hγ₀ hγ₁ hx₀ n).trans
        (le_max_left _ _)
    have hchain : M⁻¹ * ((σ * η / 2) * ‖w - z‖ ^ 2) ≤
        ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - w‖ :=
      (mul_le_mul_of_nonneg_left hmax_ge (inv_nonneg.mpr hM_pos.le)).trans
        (hsublevel.trans ((Metric.infDist_le_infDist_of_subset inter_subset_right hK_ne).trans_eq
          hdist_eq))
    have hmul := mul_le_mul_of_nonneg_left hchain
      (div_nonneg (mul_nonneg zero_le_two hM_pos.le) hparam.sigma_pos.le)
    have hident : (2 * M / σ) * (M⁻¹ * ((σ * η / 2) * ‖w - z‖ ^ 2)) = η * ‖w - z‖ ^ 2 := by
      field_simp [hM_pos.ne', hparam.sigma_pos.ne']
    linarith [hident]
  have hrhs : Tendsto
      (fun n ↦ (2 * M / σ) *
        ‖algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) - algW (C : Set H) F αSeq σ γ x₀ n‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_norm_algSeq_succ_sub_algW_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀
        hγ₁.le hx₀).const_mul (2 * M / σ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun n ↦ by
      rw [algEta_def]; exact mul_nonneg (armijoStepSize_nonneg hγ₀ _) (sq_nonneg _))
    ((eventually_ge_atTop 1).mono hstep_le)

/-- Convergence `η_n ‖w_n - z_n‖^2 → 0` for monotone `F`. -/
theorem tendsto_algEta_mul_norm_algW_sub_algZ_sq
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦
        algEta (C : Set H) F αSeq σ γ x₀ n *
          ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖ ^ 2)
      atTop (𝓝 0) :=
  tendsto_algEta_mul_norm_algW_sub_algZ_sq_of_pseudoMonotone hC_closed
    hF_mon.isPseudoMonotoneOperatorOn hF_uc hsol hparam hσ₂ hγ₀ hγ₁ hx₀

/-- Unconstrained ambient corollary: `η_n ‖w_n - z_n‖^2 → 0` along `rawAlgW` for monotone `F` on
`Set.univ`. -/
theorem tendsto_rawAlgEta_mul_norm_rawAlgW_sub_rawAlgZ_sq
    {F : H → H} (hF_mon : GameTheory.IsMonotoneOperatorOn univ F)
    (hF_uc : IsUniformContinuousOnBounded univ F)
    (hsol : (GameTheory.viSolSet univ F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (x₀ : H) :
    Tendsto
      (fun n ↦
        armijoStepSize univ F σ γ (rawAlgW univ F αSeq σ γ x₀ n) *
          ‖rawAlgW univ F αSeq σ γ x₀ n -
            Metric.nearestPointProj univ
              (rawAlgW univ F αSeq σ γ x₀ n - F (rawAlgW univ F αSeq σ γ x₀ n))‖ ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_algEta_mul_norm_algW_sub_algZ_sq (C := (⊤ : AffineSubspace ℝ H)) isClosed_univ
    hF_mon hF_uc hsol hparam hσ₂ hγ₀ hγ₁ (AffineSubspace.mem_top ℝ H x₀)
  simpa [algEta_def, algZ_def, algW_univ_eq_rawAlgW] using h

/-- Vanishing of the projected residual `‖w_n - z_n‖ → 0` when `F` is pseudo-monotone and
uniformly continuous on bounded subsets of `C`, with `σ < 2` and `0 < γ < 1`. -/
theorem tendsto_norm_algW_sub_algZ_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦ ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖)
      atTop (𝓝 0) := by
  set w := algW (C : Set H) F αSeq σ γ x₀
  set z := algZ (C : Set H) F αSeq σ γ x₀
  set η := algEta (C : Set H) F αSeq σ γ x₀
  set m := algM (C : Set H) F αSeq σ γ x₀
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀_pos, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ n ≥ N, ε₀ ≤ ‖w n - z n‖ := fun N ↦ by
    obtain ⟨n, hnN, hne⟩ := hfreq N
    exact ⟨n, hnN, by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hne⟩
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ prev ↦ (hex (prev + 1)).choose)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hex (φ k + 1)).choose_spec.1
  have hφ_ge : ∀ k, ε₀ ≤ ‖w (φ k) - z (φ k)‖ := fun k ↦ by
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ k => exact (hex (φ k + 1)).choose_spec.2
  have hη_sq_lim : Tendsto (fun k ↦ η (φ k) * ‖w (φ k) - z (φ k)‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_algEta_mul_norm_algW_sub_algZ_sq_of_pseudoMonotone hC_closed hF_pmon hF_uc hsol hparam
      hσ₂ hγ₀.le hγ₁ hx₀).comp hφ_mono.tendsto_atTop
  have hη_lim : Tendsto (fun k ↦ η (φ k)) atTop (𝓝 0) := by
    have hε₀_sq : 0 < ε₀ ^ 2 := sq_pos_of_pos hε₀_pos
    have hbound : ∀ k, η (φ k) ≤ (η (φ k) * ‖w (φ k) - z (φ k)‖ ^ 2) / ε₀ ^ 2 := fun k ↦ by
      dsimp only [η]; rw [algEta_def]
      exact (le_div_iff₀ hε₀_sq).mpr (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε₀_pos.le (hφ_ge k) 2) (armijoStepSize_nonneg hγ₀.le _))
    exact squeeze_zero
      (fun k ↦ by dsimp only [η]; rw [algEta_def]; exact armijoStepSize_nonneg hγ₀.le _)
      hbound (by simpa only [zero_div] using hη_sq_lim.div_const (ε₀ ^ 2))
  have hm_ge_one : ∀ᶠ k in atTop, 1 ≤ m (φ k) := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hη_lim 1 one_pos
    refine (eventually_ge_atTop K).mono fun k hk ↦ ?_
    have hlt1 : η (φ k) < 1 :=
      (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hK k hk)
    by_contra hm0
    have hm_zero : m (φ k) = 0 := Nat.lt_one_iff.mp (lt_of_not_ge hm0)
    have hη_one : η (φ k) = 1 := by
      dsimp only [η]; rw [algEta_apply, ← algM_def]; change γ ^ m (φ k) = 1; rw [hm_zero, pow_zero]
    linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hm_ge_one
  let yBar : ℕ → H := fun k ↦ w (φ k) - (γ ^ (m (φ k) - 1)) • (w (φ k) - z (φ k))
  obtain ⟨Rw, hRw⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_algW_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀.le hγ₁.le hx₀)
  obtain ⟨Rz, hRz⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_algZ_of_pseudoMonotone hC_closed hF_pmon hF_uc hsol hparam hγ₀.le hγ₁.le hx₀)
  let B : Set H := range (fun k ↦ w (φ k)) ∪ range yBar
  have hBC : B ⊆ (C : Set H) := by
    rintro u (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact algW_mem hC_closed hγ₀.le hγ₁.le hx₀ _
    · dsimp only [yBar]
      rw [← viResidual_algW]
      exact armijoTrial_mem hC_closed C.convex hγ₀.le hγ₁.le
        (algW_mem hC_closed hγ₀.le hγ₁.le hx₀ _) _
  have hB_bdd : Bornology.IsBounded B := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Rw + (Rw + Rz), ?_⟩
    rintro u (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · have hRz_nn : 0 ≤ Rz := (norm_nonneg _).trans (hRz _ (mem_range_self 0))
      linarith [hRw _ (mem_range_self (φ k)), norm_nonneg (w (φ k))]
    · have hwz : ‖w (φ k) - z (φ k)‖ ≤ Rw + Rz :=
        (norm_sub_le _ _).trans (add_le_add (hRw _ (mem_range_self _)) (hRz _ (mem_range_self _)))
      have hm : γ ^ (m (φ k) - 1) * ‖w (φ k) - z (φ k)‖ ≤ 1 * (Rw + Rz) :=
        mul_le_mul (pow_le_one₀ hγ₀.le hγ₁.le) hwz (norm_nonneg _) zero_le_one
      have htri : ‖yBar k‖ ≤ ‖w (φ k)‖ + ‖(γ ^ (m (φ k) - 1)) • (w (φ k) - z (φ k))‖ :=
        norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ₀.le _)] at htri
      linarith [hRw _ (mem_range_self (φ k))]
  have hyBar_diff_lim : Tendsto (fun k ↦ ‖yBar k - w (φ k)‖) atTop (𝓝 0) := by
    have hmul_lim : Tendsto (fun k ↦ (γ⁻¹ * (Rw + Rz)) * η (φ k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hη_lim.const_mul (γ⁻¹ * (Rw + Rz))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop K₀).mono fun k hk ↦ ?_)
    have hη_pow : η (φ k) = γ ^ m (φ k) := by
      dsimp only [η]; rw [algEta_apply, ← algM_def]
    have hpow_eq : γ ^ (m (φ k) - 1) = γ⁻¹ * η (φ k) := by
      rw [hη_pow]
      conv_rhs => rw [← Nat.sub_add_cancel (hK₀ k hk), pow_succ', ← mul_assoc,
        inv_mul_cancel₀ hγ₀.ne', one_mul]
    have hsub : yBar k - w (φ k) = -(γ ^ (m (φ k) - 1) • (w (φ k) - z (φ k))) := by
      dsimp only [yBar]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (pow_nonneg hγ₀.le _), hpow_eq, mul_assoc]
    have hwz : ‖w (φ k) - z (φ k)‖ ≤ Rw + Rz :=
      (norm_sub_le _ _).trans (add_le_add (hRw _ (mem_range_self _)) (hRz _ (mem_range_self _)))
    have h1 : γ⁻¹ * (η (φ k) * ‖w (φ k) - z (φ k)‖) ≤ γ⁻¹ * (η (φ k) * (Rw + Rz)) := by
      dsimp only [η]; rw [algEta_def]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hwz (armijoStepSize_nonneg hγ₀.le _)) (inv_nonneg.mpr hγ₀.le)
    linarith [h1]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp (hF_uc hBC hB_bdd)
    ((1 - σ / 2) * ε₀) (mul_pos (by linarith) hε₀_pos)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hyBar_diff_lim δ₀ hδ₀_pos
  set k : ℕ := max K₀ K₁
  have hlt_dist : dist (w (φ k)) (yBar k) < δ₀ := by
    have hk := hK₁ k (le_max_right K₀ K₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk; rwa [dist_comm, dist_eq_norm]
  have hF_diff : ‖F (w (φ k)) - F (yBar k)‖ < (1 - σ / 2) * ε₀ := by
    simpa only [dist_eq_norm] using
      hδ₀ (w (φ k)) (Or.inl (mem_range_self k)) (yBar k) (Or.inr (mem_range_self k)) hlt_dist
  have harmijo_lt : ⟪F (yBar k), w (φ k) - z (φ k)⟫_ℝ < (σ / 2) * ‖w (φ k) - z (φ k)‖ ^ 2 := by
    have hk0 : m (φ k) - 1 < armijoExp (C : Set H) F σ γ (w (φ k)) := by
      rw [← algM_def]
      exact Nat.sub_lt (hK₀ k (le_max_left K₀ K₁)) one_pos
    have hlt := lt_of_lt_armijoExp hk0
    dsimp only [yBar]
    rwa [viResidual_algW] at hlt
  have hres_le : ‖w (φ k) - z (φ k)‖ ^ 2 ≤ ⟪F (w (φ k)), w (φ k) - z (φ k)⟫_ℝ := by
    have hle := norm_viResidual_sq_le_inner hC_closed C.convex (F := F)
      (algW_mem hC_closed (F := F) (αSeq := αSeq) (σ := σ) hγ₀.le hγ₁.le hx₀ (φ k))
    rwa [viResidual_algW] at hle
  have hdiff_inner : (1 - σ / 2) * ‖w (φ k) - z (φ k)‖ ^ 2 <
      ⟪F (w (φ k)) - F (yBar k), w (φ k) - z (φ k)⟫_ℝ := by rw [inner_sub_left]; linarith
  have hcs := real_inner_le_norm (F (w (φ k)) - F (yBar k)) (w (φ k) - z (φ k))
  have hnorm_pos : 0 < ‖w (φ k) - z (φ k)‖ := hε₀_pos.trans_le (hφ_ge k)
  have hlt_mul : (1 - σ / 2) * ‖w (φ k) - z (φ k)‖ < ‖F (w (φ k)) - F (yBar k)‖ :=
    lt_of_mul_lt_mul_right (by nlinarith) hnorm_pos.le
  have hle_lhs : (1 - σ / 2) * ε₀ ≤ (1 - σ / 2) * ‖w (φ k) - z (φ k)‖ :=
    mul_le_mul_of_nonneg_left (hφ_ge k) (by linarith)
  linarith

/-- Vanishing of the projected residual `‖w_n - z_n‖ → 0` for monotone `F`. -/
theorem tendsto_norm_algW_sub_algZ
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    Tendsto
      (fun n ↦ ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖)
      atTop (𝓝 0) :=
  tendsto_norm_algW_sub_algZ_of_pseudoMonotone hC_closed hF_mon.isPseudoMonotoneOperatorOn hF_uc
    hsol hparam hσ₂ hγ₀ hγ₁ hx₀

/-- Unconstrained ambient corollary: `‖rawAlgW ... n - rawAlgZ ... n‖ → 0` for monotone `F` on
`Set.univ`. -/
theorem tendsto_norm_rawAlgW_sub_rawAlgZ
    {F : H → H} (hF_mon : GameTheory.IsMonotoneOperatorOn univ F)
    (hF_uc : IsUniformContinuousOnBounded univ F)
    (hsol : (GameTheory.viSolSet univ F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x₀ : H) :
    Tendsto
      (fun n ↦ ‖rawAlgW univ F αSeq σ γ x₀ n - Metric.nearestPointProj univ
        (rawAlgW univ F αSeq σ γ x₀ n - F (rawAlgW univ F αSeq σ γ x₀ n))‖) atTop (𝓝 0) := by
  have h := tendsto_norm_algW_sub_algZ (C := (⊤ : AffineSubspace ℝ H)) isClosed_univ hF_mon hF_uc
    hsol hparam hσ₂ hγ₀ hγ₁ (AffineSubspace.mem_top ℝ H x₀)
  simpa [algZ_def, algW_univ_eq_rawAlgW] using h

end NullSubsequences

end Papers.arxiv_2101_09081
