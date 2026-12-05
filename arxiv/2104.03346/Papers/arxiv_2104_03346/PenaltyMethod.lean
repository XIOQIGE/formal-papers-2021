module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Xu, Vahid Jamali, Xianghao Yu,
   Derrick Wing Kwan Ng, Robert Schober, "Optimal Resource Allocation Design for Large
   IRS-Assisted SWIPT Systems: A Scalable Optimization Framework", arXiv:2104.03346 (v1),
   https://arxiv.org/abs/2104.03346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03346.ProblemTransform

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Penalty Reformulation and Theorem 2 Convergence (`arXiv:2104.03346v1`, Section IV-C)

Formalization of the difference-of-convex binary penalty reformulation `(prob5)`, feasible-set
compactness, and Theorem 2 exact penalty convergence (`(prob5) → (prob2)` as `χ_i → ∞`) for
*Optimal Resource Allocation Design for Large IRS-Assisted SWIPT Systems: A Scalable Optimization
Framework* (`arXiv:2104.03346v1`) under standard Lean axioms:

- **Difference-of-convex binary reformulation `C4 ↔ C4a ∧ C4b`** (Eq. (32)):
  `binaryPenalty_nonneg_of_Icc`, `binaryPenalty_nonneg_of_prob3RelaxedFeasible`,
  `binaryPenalty_eq_zero_iff_isBinary`, `binary_iff_box_and_penalty_nonpos`, and
  `prob2Feasible_eq_penaltyFeasibleSet`.
- **Continuity, closedness, compactness, and Weierstrass attainment**:
  `continuous_prob2Obj`, `continuous_binaryPenalty`, `continuous_prob5Obj`,
  `isClosed_prob3RelaxedFeasible`, `isClosed_prob3Feasible`, `isCompact_prob3RelaxedFeasible`,
  `isCompact_prob3Feasible`, `isCompact_prob2Feasible`, and `exists_isMinOn_prob5`.
- **Theorem 2 — Exact penalty convergence `(prob5) → (prob2)`**:
  `theorem2_clusterPt_optimal`, `theorem2_subseq_limit_optimal`,
  `theorem2_exists_optimal_clusterPt`, `theorem2_b_limit_extends_to_optimal`, and
  `theorem2_tendsto_penalty_zero_and_values`.
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix
open PaperLib

/-! ## Section IV-C.1: DC Binary Reformulation `C4 ↔ C4a ∧ C4b` (Eq. (32)) -/

/-- Under `C4b` (`0 ≤ b_{s,t} ≤ 1`), the penalty `binaryPenalty x` is nonnegative. -/
theorem binaryPenalty_nonneg_of_Icc {ιA ιI ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    {x : LiftedAllocation ιA ιI ιS ιT} (hb : ∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1) :
    0 ≤ binaryPenalty x := by
  rw [binaryPenalty_def]
  exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ by nlinarith [hb s t]

/-- On `Prob3RelaxedFeasible` allocations, `binaryPenalty` is nonnegative. -/
theorem binaryPenalty_nonneg_of_prob3RelaxedFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    (hx : Prob3RelaxedFeasible P x) : 0 ≤ binaryPenalty x :=
  binaryPenalty_nonneg_of_Icc ((prob3RelaxedFeasible_iff P x).mp hx).2.2.2.2.1

/-- Under `C4b` (`0 ≤ b_{s,t} ≤ 1`), `binaryPenalty x = 0` iff every `b_{s,t}` is binary (`C4`).
-/
theorem binaryPenalty_eq_zero_iff_isBinary {ιA ιI ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    {x : LiftedAllocation ιA ιI ιS ιT} (hb : ∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1) :
    binaryPenalty x = 0 ↔ ∀ s t, Optimization.IsBinary (x.b s t) := by
  rw [binaryPenalty_def]
  constructor
  · intro hsum s t
    have hnn : ∀ p q, 0 ≤ x.b p q - x.b p q ^ 2 := fun p q ↦ by nlinarith [hb p q]
    have hle1 : x.b s t - x.b s t ^ 2 ≤ ∑ q : Option ιT, (x.b s q - x.b s q ^ 2) :=
      Finset.single_le_sum (fun q _ ↦ hnn s q) (Finset.mem_univ t)
    have hle2 : (∑ q : Option ιT, (x.b s q - x.b s q ^ 2)) ≤
        ∑ p : ιS, ∑ q : Option ιT, (x.b p q - x.b p q ^ 2) :=
      Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hnn p q) (Finset.mem_univ s)
    have hterm : x.b s t - x.b s t ^ 2 = 0 := by linarith [hnn s t]
    have hfac : x.b s t * (1 - x.b s t) = 0 := by linarith
    rw [Optimization.isBinary_iff]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · intro hbin
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rcases (Optimization.isBinary_iff _).mp (hbin s t) with h | h <;> simp [h]

/-- Exact equivalence between the binary constraint `C4` and `C4a ∧ C4b` in Eq. (32). -/
theorem binary_iff_box_and_penalty_nonpos {ιA ιI ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (x : LiftedAllocation ιA ιI ιS ιT) : (∀ s t, Optimization.IsBinary (x.b s t)) ↔
      (∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1) ∧ binaryPenalty x ≤ 0 := by
  constructor
  · intro hb
    have hIcc : ∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1 :=
      fun s t ↦ ⟨(hb s t).nonneg, (hb s t).le_one⟩
    exact ⟨hIcc, le_of_eq ((binaryPenalty_eq_zero_iff_isBinary hIcc).mpr hb)⟩
  · rintro ⟨hIcc, hle⟩
    exact (binaryPenalty_eq_zero_iff_isBinary hIcc).mp
      (le_antisymm hle (binaryPenalty_nonneg_of_Icc hIcc))

/-- Exact identification of the `(prob2)` feasible set as `penaltyFeasibleSet` of `(prob3)`
under `binaryPenalty`. -/
theorem prob2Feasible_eq_penaltyFeasibleSet {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) : {x | Prob2Feasible P x} =
      Optimization.penaltyFeasibleSet {x | Prob3Feasible P x} binaryPenalty := by
  ext x
  simp only [Set.mem_ofPred_eq, Optimization.mem_penaltyFeasibleSet_iff, prob2Feasible_iff]
  constructor <;> rintro ⟨h3, h⟩ <;>
    have hIcc := ((prob3RelaxedFeasible_iff P x).mp ((prob3Feasible_iff P x).mp h3).1).2.2.2.2.1
  · exact ⟨h3, (binaryPenalty_eq_zero_iff_isBinary hIcc).mpr h⟩
  · exact ⟨h3, (binaryPenalty_eq_zero_iff_isBinary hIcc).mp h⟩

/-! ## Section IV-C.2: Continuity, Closedness, Compactness, and Attainment -/

private lemma continuous_liftedErPower {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (j : ιE) :
    Continuous (fun x : LiftedAllocation ιA ιI ιS ιT ↦ liftedErPower P x j) := by
  simp_rw [liftedErPower_def]
  refine continuous_sum Finset.univ _ fun s _ ↦ continuous_sum Finset.univ _ fun t _ ↦
    continuous_sum Finset.univ _ fun p _ ↦ continuous_sum Finset.univ _ fun q _ ↦
    continuous_channelTraceTerm_comp (P.hE j s t) (P.hE j p q) ?_
  exact (continuous_sum Finset.univ _ fun k _ ↦
    LiftedAllocation.continuous_W_hat_apply k s t p q).add
    (LiftedAllocation.continuous_V_hat_apply s t p q)

private lemma prob5Obj_eq_penalizedObj {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] (χ : ℝ) :
    prob5Obj (ιA := ιA) (ιI := ιI) (ιS := ιS) (ιT := ιT) χ =
      Optimization.penalizedObj prob2Obj binaryPenalty χ :=
  funext fun x ↦ by rw [prob5Obj_def, Optimization.penalizedObj_def]

/-- Continuity of `prob2Obj` on `LiftedAllocation`. -/
theorem continuous_prob2Obj {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] :
    Continuous (prob2Obj (ιA := ιA) (ιI := ιI) (ιS := ιS) (ιT := ιT)) := by
  rw [show (prob2Obj (ιA := ιA) (ιI := ιI) (ιS := ιS) (ιT := ιT)) = fun x ↦
      ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
        (((∑ k : ιI, x.W_hat k s t p q) + x.V_hat s t p q).trace).re
    from funext prob2Obj_def]
  refine continuous_sum Finset.univ _ fun s _ ↦ continuous_sum Finset.univ _ fun t _ ↦
    continuous_sum Finset.univ _ fun p _ ↦ continuous_sum Finset.univ _ fun q _ ↦
    Complex.continuous_re.comp ?_
  simp_rw [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.sum_apply]
  exact continuous_sum Finset.univ _ fun i _ ↦ (continuous_sum Finset.univ _ fun k _ ↦
    continuous_matrix_entry i i (LiftedAllocation.continuous_W_hat_apply k s t p q)).add
    (continuous_matrix_entry i i (LiftedAllocation.continuous_V_hat_apply s t p q))

/-- Continuity of `binaryPenalty` on `LiftedAllocation`. -/
theorem continuous_binaryPenalty {ιA ιI ιS ιT : Type*} [Fintype ιS] [Fintype ιT] :
    Continuous (binaryPenalty (ιA := ιA) (ιI := ιI) (ιS := ιS) (ιT := ιT)) := by
  rw [show (binaryPenalty (ιA := ιA) (ιI := ιI) (ιS := ιS) (ιT := ιT)) =
      fun x ↦ ∑ s : ιS, ∑ t : Option ιT, (x.b s t - x.b s t ^ 2) from funext binaryPenalty_def]
  exact continuous_sum Finset.univ _ fun s _ ↦ continuous_sum Finset.univ _ fun t _ ↦
    (LiftedAllocation.continuous_b_apply s t).sub
      ((LiftedAllocation.continuous_b_apply s t).pow 2)

/-- Continuity of the `(prob5)` penalized objective `prob5Obj χ` on `LiftedAllocation`. -/
theorem continuous_prob5Obj {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] (χ : ℝ) :
    Continuous (prob5Obj (ιA := ιA) (ιI := ιI) (ιS := ιS) (ιT := ιT) χ) := by
  rw [prob5Obj_eq_penalizedObj]
  exact Optimization.continuous_penalizedObj χ continuous_prob2Obj continuous_binaryPenalty

section CompactAndTheorem2

variable {ιA ιI ιE ιS ιT : Type*} [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
  [DecidableEq ιA] [DecidableEq ιI]

/-- Closedness of the rank-relaxed `(prob3)` feasible set `{x | Prob3RelaxedFeasible P x}`. -/
theorem isClosed_prob3RelaxedFeasible (P : SwiptProblem ιA ιI ιE ιS ιT) :
    IsClosed {x | Prob3RelaxedFeasible P x} := by
  have hC1 : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | C1Hat P x} := by
    simp_rw [c1Hat_iff]
    refine isClosed_forall fun k ↦ isClosed_le continuous_const (Continuous.sub ?_ ?_)
    · refine continuous_const.mul (continuous_sum Finset.univ _ fun s _ ↦
        continuous_sum Finset.univ _ fun t _ ↦ continuous_sum Finset.univ _ fun p _ ↦
        continuous_sum Finset.univ _ fun q _ ↦
        continuous_channelTraceTerm_comp (P.hI k s t) (P.hI k p q)
          (LiftedAllocation.continuous_W_hat_apply k s t p q))
    · refine continuous_sum Finset.univ _ fun s _ ↦ continuous_sum Finset.univ _ fun t _ ↦
        continuous_sum Finset.univ _ fun p _ ↦ continuous_sum Finset.univ _ fun q _ ↦
        continuous_channelTraceTerm_comp (P.hI k s t) (P.hI k p q)
          ((continuous_sum (Finset.univ.erase k) _ fun r _ ↦
            LiftedAllocation.continuous_W_hat_apply r s t p q).add
            (LiftedAllocation.continuous_V_hat_apply s t p q))
  have hC2 : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | C2Hat P x} := by
    simp_rw [c2Hat_iff]
    exact isClosed_forall fun j ↦ isClosed_le
      (Real.continuous_exp.comp (continuous_const.mul (continuous_liftedErPower P j)))
      continuous_const
  have hV : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | x.V.PosSemidef} :=
    isClosed_posSemidef LiftedAllocation.continuous_V
  have hWHerm : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | ∀ k, (x.W k).IsHermitian} :=
    isClosed_forall fun k ↦ isClosed_isHermitian (LiftedAllocation.continuous_W_apply k)
  have hbBnd : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | ∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1} :=
    isClosed_forall fun s ↦ isClosed_forall fun t ↦
      isClosed_and (isClosed_le continuous_const (LiftedAllocation.continuous_b_apply s t))
        (isClosed_le (LiftedAllocation.continuous_b_apply s t) continuous_const)
  have hbSum : IsClosed
      {x : LiftedAllocation ιA ιI ιS ιT | ∀ t : Option ιT, ∑ s : ιS, x.b s t = 1} :=
    isClosed_forall fun t ↦ isClosed_eq
      (continuous_sum Finset.univ _ fun s _ ↦ LiftedAllocation.continuous_b_apply s t)
      continuous_const
  have hC6 : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | C6 x.b x.beta} := by
    simp_rw [c6_iff, Optimization.isMcCormickBound_iff]
    exact isClosed_forall fun s ↦ isClosed_forall fun t ↦ isClosed_forall fun p ↦
      isClosed_forall fun q ↦ isClosed_and (isClosed_and
        (isClosed_le (LiftedAllocation.continuous_beta_apply s t p q)
          (continuous_const.mul (LiftedAllocation.continuous_b_apply s t)))
        (isClosed_and (isClosed_le (LiftedAllocation.continuous_beta_apply s t p q)
            (LiftedAllocation.continuous_b_apply p q))
          (isClosed_and
            (isClosed_le ((LiftedAllocation.continuous_b_apply p q).sub
              (continuous_const.mul
                (continuous_const.sub (LiftedAllocation.continuous_b_apply s t))))
              (LiftedAllocation.continuous_beta_apply s t p q))
            (isClosed_le continuous_const (LiftedAllocation.continuous_beta_apply s t p q)))))
        (isClosed_le (LiftedAllocation.continuous_beta_apply s t p q) continuous_const)
  have hC7 : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | C7 P.pMax x.W x.W_hat x.beta} := by
    simp_rw [c7_iff]
    exact isClosed_forall fun k ↦ isClosed_forall fun s ↦ isClosed_forall fun t ↦
      isClosed_forall fun p ↦ isClosed_forall fun q ↦
      isClosed_bigM_cell P.pMax (LiftedAllocation.continuous_W_apply k)
        (LiftedAllocation.continuous_W_hat_apply k s t p q)
        (LiftedAllocation.continuous_beta_apply s t p q)
  have hC8 : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | C8 P.pMax x.V x.V_hat x.beta} := by
    simp_rw [c8_iff]
    exact isClosed_forall fun s ↦ isClosed_forall fun t ↦ isClosed_forall fun p ↦
      isClosed_forall fun q ↦ isClosed_bigM_cell P.pMax LiftedAllocation.continuous_V
        (LiftedAllocation.continuous_V_hat_apply s t p q)
        (LiftedAllocation.continuous_beta_apply s t p q)
  simp_rw [prob3RelaxedFeasible_iff]
  exact isClosed_and hC1 (isClosed_and hC2 (isClosed_and hV (isClosed_and hWHerm
    (isClosed_and hbBnd (isClosed_and hbSum (isClosed_and hC6 (isClosed_and hC7 hC8)))))))

/-- Closedness of the `(prob3)` / `(prob5)` feasible set `{x | Prob3Feasible P x}`. -/
theorem isClosed_prob3Feasible (P : SwiptProblem ιA ιI ιE ιS ιT) :
    IsClosed {x | Prob3Feasible P x} := by
  have hC9 : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | C9 x.W} := by
    simp_rw [c9_iff, matrix_rank_le_one_iff]
    exact isClosed_forall fun k ↦ isClosed_forall fun i₁ ↦ isClosed_forall fun i₂ ↦
      isClosed_forall fun j₁ ↦ isClosed_forall fun j₂ ↦ isClosed_eq
      ((continuous_matrix_entry i₁ j₁ (LiftedAllocation.continuous_W_apply k)).mul
        (continuous_matrix_entry i₂ j₂ (LiftedAllocation.continuous_W_apply k)))
      ((continuous_matrix_entry i₁ j₂ (LiftedAllocation.continuous_W_apply k)).mul
        (continuous_matrix_entry i₂ j₁ (LiftedAllocation.continuous_W_apply k)))
  simp_rw [prob3Feasible_iff]
  exact isClosed_and (isClosed_prob3RelaxedFeasible P) hC9

/-- Compactness of `{x | Prob3RelaxedFeasible P x}`, via `LiftedAllocation.toProdHomeomorph` and
big-M PSD entry bounds. -/
theorem isCompact_prob3RelaxedFeasible (P : SwiptProblem ιA ιI ιE ιS ιT) :
    IsCompact {x | Prob3RelaxedFeasible P x} := by
  let R : ℝ := 2 * max 0 P.pMax
  let ballMat : Set (Matrix ιA ιA ℂ) :=
    Set.pi Set.univ fun _ : ιA ↦ Set.pi Set.univ fun _ : ιA ↦ Metric.closedBall (0 : ℂ) R
  have hBall : IsCompact ballMat :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
  let KProd :=
    (Set.pi Set.univ fun _ : ιI ↦ ballMat) ×ˢ
    (Set.pi Set.univ fun _ : ιI × ιS × Option ιT × ιS × Option ιT ↦ ballMat) ×ˢ ballMat ×ˢ
    (Set.pi Set.univ fun _ : ιS × Option ιT × ιS × Option ιT ↦ ballMat) ×ˢ
    (Set.pi Set.univ fun _ : ιS × Option ιT ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.pi Set.univ fun _ : ιS × Option ιT × ιS × Option ιT ↦ Set.Icc (0 : ℝ) 1)
  have hKProd : IsCompact KProd := (isCompact_univ_pi fun _ ↦ hBall).prod
    ((isCompact_univ_pi fun _ ↦ hBall).prod (hBall.prod ((isCompact_univ_pi fun _ ↦ hBall).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)))))
  let H := LiftedAllocation.toProdHomeomorph ιA ιI ιS ιT
  have hK : IsCompact (H.symm '' KProd) := hKProd.image H.symm.continuous
  have hMatMem : ∀ {M : Matrix ιA ιA ℂ}, M.PosSemidef →
      (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M).PosSemidef → M ∈ ballMat := by
    intro M h0 h1 i _ j _
    have hb := entry_bounds_of_posSemidef_le_smul_one h0 h1 i j
    simp only [Metric.mem_closedBall, dist_zero_right]
    dsimp only [R]; linarith [Complex.norm_le_abs_re_add_abs_im (M i j), hb.1, hb.2]
  refine IsCompact.of_isClosed_subset hK (isClosed_prob3RelaxedFeasible P) fun x hx ↦ ?_
  obtain ⟨hWb, hWhb, ⟨hV0, hVp⟩, hVhb⟩ := prob3RelaxedFeasible_bounds hx
  obtain ⟨_, _, _, _, hbBnd, _, hC6, _, _⟩ := (prob3RelaxedFeasible_iff P x).mp hx
  refine ⟨H x, ?_, H.symm_apply_apply x⟩
  dsimp only [H, KProd]
  rw [LiftedAllocation.toProdHomeomorph_apply]
  refine ⟨fun k _ ↦ hMatMem (hWb k).1 (hWb k).2,
    fun q _ ↦ hMatMem (hWhb q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).1
      (hWhb q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).2,
    hMatMem hV0 hVp,
    fun q _ ↦ hMatMem (hVhb q.1 q.2.1 q.2.2.1 q.2.2.2).1 (hVhb q.1 q.2.1 q.2.2.1 q.2.2.2).2,
    fun q _ ↦ hbBnd q.1 q.2, fun q _ ↦ ?_⟩
  have hmc := (c6_iff _ _).mp hC6 q.1 q.2.1 q.2.2.1 q.2.2.2
  exact ⟨((Optimization.isMcCormickBound_iff _ _ _ _).mp hmc.1).2.2.2, hmc.2⟩

/-- Compactness of the `(prob3)` / `(prob5)` feasible set `{x | Prob3Feasible P x}`. -/
theorem isCompact_prob3Feasible (P : SwiptProblem ιA ιI ιE ιS ιT) :
    IsCompact {x | Prob3Feasible P x} :=
  IsCompact.of_isClosed_subset (isCompact_prob3RelaxedFeasible P) (isClosed_prob3Feasible P)
    fun _ hx ↦ ((prob3Feasible_iff P _).mp hx).1

/-- Compactness of the exact mixed-integer `(prob2)` feasible set `{x | Prob2Feasible P x}`. -/
theorem isCompact_prob2Feasible (P : SwiptProblem ιA ιI ιE ιS ιT) :
    IsCompact {x | Prob2Feasible P x} := by
  rw [prob2Feasible_eq_penaltyFeasibleSet]
  exact Optimization.isCompact_penaltyFeasibleSet (isCompact_prob3Feasible P)
    continuous_binaryPenalty.continuousOn

/-- Weierstrass attainment: whenever `{x | Prob3Feasible P x}` is nonempty, `(prob5)` admits a
global minimizer for every penalty parameter `χ : ℝ`. -/
theorem exists_isMinOn_prob5 {P : SwiptProblem ιA ιI ιE ιS ιT}
    (hne : {x | Prob3Feasible P x}.Nonempty) (χ : ℝ) :
    ∃ xStar ∈ {x | Prob3Feasible P x}, IsMinOn (prob5Obj χ) {x | Prob3Feasible P x} xStar := by
  rw [prob5Obj_eq_penalizedObj]
  exact Optimization.exists_isMinOn_penalizedObj_of_isCompact χ (isCompact_prob3Feasible P) hne
    continuous_prob2Obj.continuousOn continuous_binaryPenalty.continuousOn

private lemma prob3_penalty_nonneg {P : SwiptProblem ιA ιI ιE ιS ιT} :
    ∀ y ∈ {y | Prob3Feasible P y}, 0 ≤ binaryPenalty y :=
  fun y hy ↦ binaryPenalty_nonneg_of_prob3RelaxedFeasible ((prob3Feasible_iff P y).mp hy).1

/-! ## Section IV-C.3: Theorem 2 — Exact Penalty Convergence `(prob5) → (prob2)` -/

/-- **Theorem 2 (Cluster-point form, Section IV-C)**: for `χ i ≥ 0` with `χ i → ∞` and global
minimizers `x i` of `(prob5)` with penalty `χ i`, every cluster point `xHat` of `x` solves
`(prob2)`. -/
theorem theorem2_clusterPt_optimal {P : SwiptProblem ιA ιI ιE ιS ιT}
    {χ : ℕ → ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT} {xHat : LiftedAllocation ιA ιI ιS ιT}
    (hχ0 : ∀ i, 0 ≤ χ i) (hχTop : Filter.Tendsto χ Filter.atTop Filter.atTop)
    (h2ne : {y | Prob2Feasible P y}.Nonempty) (hx : ∀ i, Prob3Feasible P (x i))
    (hmin : ∀ i, IsMinOn (prob5Obj (χ i)) {y | Prob3Feasible P y} (x i))
    (hclust : MapClusterPt xHat Filter.atTop x) :
    Prob2Feasible P xHat ∧ IsMinOn prob2Obj {y | Prob2Feasible P y} xHat := by
  simp_rw [prob5Obj_eq_penalizedObj] at hmin
  have hres := Optimization.isMinOn_of_mapClusterPt_of_tendsto_atTop (isClosed_prob3Feasible P)
    continuous_prob2Obj.continuousOn continuous_binaryPenalty.continuousOn
    prob3_penalty_nonneg ((prob2Feasible_eq_penaltyFeasibleSet P) ▸ h2ne) hx hχ0 hχTop
    hmin hclust
  rwa [← prob2Feasible_eq_penaltyFeasibleSet P] at hres

/-- **Theorem 2 (Subsequential limit form, Section IV-C)**: every subsequential limit of global
minimizers of `(prob5)` as `χ i → ∞` solves `(prob2)`. -/
theorem theorem2_subseq_limit_optimal {P : SwiptProblem ιA ιI ιE ιS ιT}
    {χ : ℕ → ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT} {φ : ℕ → ℕ}
    {xHat : LiftedAllocation ιA ιI ιS ιT}
    (hχ0 : ∀ i, 0 ≤ χ i) (hχTop : Filter.Tendsto χ Filter.atTop Filter.atTop)
    (h2ne : {y | Prob2Feasible P y}.Nonempty) (hx : ∀ i, Prob3Feasible P (x i))
    (hmin : ∀ i, IsMinOn (prob5Obj (χ i)) {y | Prob3Feasible P y} (x i))
    (hφ : StrictMono φ) (hlim : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xHat)) :
    Prob2Feasible P xHat ∧ IsMinOn prob2Obj {y | Prob2Feasible P y} xHat := by
  simp_rw [prob5Obj_eq_penalizedObj] at hmin
  have hres := Optimization.isMinOn_of_subseq_tendsto_of_tendsto_atTop (isClosed_prob3Feasible P)
    continuous_prob2Obj.continuousOn continuous_binaryPenalty.continuousOn
    prob3_penalty_nonneg ((prob2Feasible_eq_penaltyFeasibleSet P) ▸ h2ne) hx hχ0 hχTop
    hmin hφ hlim
  rwa [← prob2Feasible_eq_penaltyFeasibleSet P] at hres

/-- **Theorem 2 (Existence of an optimal cluster point)**: whenever `(prob2)` is feasible and
`χ i → ∞`, `x` admits at least one cluster point `xHat`, which globally solves `(prob2)`. -/
theorem theorem2_exists_optimal_clusterPt {P : SwiptProblem ιA ιI ιE ιS ιT}
    {χ : ℕ → ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT}
    (hχ0 : ∀ i, 0 ≤ χ i) (hχTop : Filter.Tendsto χ Filter.atTop Filter.atTop)
    (h2ne : {y | Prob2Feasible P y}.Nonempty) (hx : ∀ i, Prob3Feasible P (x i))
    (hmin : ∀ i, IsMinOn (prob5Obj (χ i)) {y | Prob3Feasible P y} (x i)) :
    ∃ xHat, Prob2Feasible P xHat ∧ MapClusterPt xHat Filter.atTop x ∧
      IsMinOn prob2Obj {y | Prob2Feasible P y} xHat := by
  simp_rw [prob5Obj_eq_penalizedObj] at hmin
  obtain ⟨xHat, hmem, hclust, hopt⟩ := Optimization.exists_mapClusterPt_isMinOn_of_isCompact
    (isCompact_prob3Feasible P) (isClosed_prob3Feasible P) continuous_prob2Obj.continuousOn
    continuous_binaryPenalty.continuousOn prob3_penalty_nonneg
    ((prob2Feasible_eq_penaltyFeasibleSet P) ▸ h2ne) hx hχ0 hχTop hmin
  rw [← prob2Feasible_eq_penaltyFeasibleSet P] at hmem hopt
  exact ⟨xHat, hmem, hclust, hopt⟩

/-- **Theorem 2 (Projected `(b_{s,t})` limit extension, Section IV-C)**: if `(x (φ n)).b → bHat`
along a subsequence of global minimizers of `(prob5)` as `χ i → ∞`, there exists a full optimal
solution `xHat` of `(prob2)` with `xHat.b = bHat`. -/
theorem theorem2_b_limit_extends_to_optimal {P : SwiptProblem ιA ιI ιE ιS ιT}
    {χ : ℕ → ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT} {φ : ℕ → ℕ}
    {bHat : ιS → Option ιT → ℝ}
    (hχ0 : ∀ i, 0 ≤ χ i) (hχTop : Filter.Tendsto χ Filter.atTop Filter.atTop)
    (h2ne : {y | Prob2Feasible P y}.Nonempty) (hx : ∀ i, Prob3Feasible P (x i))
    (hmin : ∀ i, IsMinOn (prob5Obj (χ i)) {y | Prob3Feasible P y} (x i))
    (hφ : StrictMono φ)
    (hlimB : Filter.Tendsto (fun n ↦ (x (φ n)).b) Filter.atTop (nhds bHat)) :
    ∃ xHat, xHat.b = bHat ∧ Prob2Feasible P xHat ∧
      MapClusterPt xHat Filter.atTop x ∧ IsMinOn prob2Obj {y | Prob2Feasible P y} xHat := by
  have hle : Filter.map (x ∘ φ) Filter.atTop ≤ Filter.principal {y | Prob3Feasible P y} :=
    Filter.le_principal_iff.mpr <|
      Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ hx (φ n))
  obtain ⟨xHat, _, hclustSub⟩ := (isCompact_prob3Feasible P).exists_mapClusterPt hle
  have hclust : MapClusterPt xHat Filter.atTop x := ClusterPt.mono hclustSub
    (by rw [← Filter.map_map]; exact Filter.map_mono hφ.tendsto_atTop)
  have hbCont : Continuous (fun y : LiftedAllocation ιA ιI ιS ιT ↦ y.b) :=
    continuous_pi fun s ↦ continuous_pi fun t ↦ LiftedAllocation.continuous_b_apply s t
  have hbClust : MapClusterPt xHat.b Filter.atTop (fun n ↦ (x (φ n)).b) := by
    rw [mapClusterPt_iff_frequently] at hclustSub ⊢
    exact fun U hU ↦ hclustSub _ (hbCont.continuousAt.preimage_mem_nhds hU)
  have hbEq : xHat.b = bHat := by
    have hne : (nhds xHat.b ⊓ Filter.map (fun n ↦ (x (φ n)).b) Filter.atTop).NeBot := hbClust
    exact tendsto_nhds_unique (f := id)
      (Filter.tendsto_id.mono_left inf_le_left)
      (Filter.tendsto_id.mono_left (inf_le_right.trans hlimB))
  obtain ⟨h2, hopt⟩ := theorem2_clusterPt_optimal hχ0 hχTop h2ne hx hmin hclust
  exact ⟨xHat, hbEq, h2, hclust, hopt⟩

/-- Under a strictly increasing positive schedule `χ i → ∞`, `binaryPenalty (x i) → 0` and both
`prob2Obj (x i)` and `prob5Obj (χ i) (x i)` converge to the optimal value of `(prob2)`. -/
theorem theorem2_tendsto_penalty_zero_and_values {P : SwiptProblem ιA ιI ιE ιS ιT}
    {χ : ℕ → ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT} {xOpt : LiftedAllocation ιA ιI ιS ιT}
    (hχ : StrictMono χ) (hχPos : ∀ i, 0 < χ i)
    (hχTop : Filter.Tendsto χ Filter.atTop Filter.atTop) (hx : ∀ i, Prob3Feasible P (x i))
    (hmin : ∀ i, IsMinOn (prob5Obj (χ i)) {y | Prob3Feasible P y} (x i))
    (hxOpt : Prob2Feasible P xOpt) (hOpt : IsMinOn prob2Obj {y | Prob2Feasible P y} xOpt) :
    Filter.Tendsto (fun i ↦ binaryPenalty (x i)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun i ↦ prob2Obj (x i)) Filter.atTop (nhds (prob2Obj xOpt)) ∧
    Filter.Tendsto (fun i ↦ prob5Obj (χ i) (x i)) Filter.atTop (nhds (prob2Obj xOpt)) := by
  have hFne : (Optimization.penaltyFeasibleSet {y | Prob3Feasible P y} binaryPenalty).Nonempty :=
    ⟨xOpt, (prob2Feasible_eq_penaltyFeasibleSet P) ▸ hxOpt⟩
  simp_rw [prob5Obj_eq_penalizedObj] at hmin ⊢
  refine ⟨Optimization.tendsto_penalty_zero_of_strictMono_tendsto_atTop prob3_penalty_nonneg hFne
    hx hχ hχPos hχTop hmin, ?_⟩
  exact Optimization.tendsto_obj_and_penalizedObj_of_strictMono_tendsto_atTop
    (isCompact_prob3Feasible P) (isClosed_prob3Feasible P) continuous_prob2Obj.continuousOn
    continuous_binaryPenalty.continuousOn prob3_penalty_nonneg hx hχ hχPos hχTop hmin
    ((prob2Feasible_eq_penaltyFeasibleSet P) ▸ hxOpt)
    ((prob2Feasible_eq_penaltyFeasibleSet P) ▸ hOpt)

end CompactAndTheorem2

end Papers.arxiv_2104_03346
