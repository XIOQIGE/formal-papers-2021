module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, Yuhua Zhu, "Operator
   Shifting for Model-based Policy Evaluation", arXiv:2110.12658 (v3),
   https://arxiv.org/abs/2110.12658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12658.Defs
public import Papers.arxiv_2110_12658.Asymptotics
import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Counterexamples (`arXiv:2110.12658v3`)

Explicit counterexamples to the three source discrepancies in Xun Tang, Lexing Ying, and Yuhua Zhu,
*"Operator Shifting for Model-based Policy Evaluation"* (`arXiv:2110.12658v3`, `doc_cms.tex`),
all verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main results

1. **Counterexample 1 (`counterexample_alg1_sign`, `counterexample_alg1_Ghat_negSemidef`)**:
   Disproves Algorithm 1 (`doc_cms.tex` line 878), whose sign-reversed covariance yields a negative
   semidefinite `Ghat` and wrong plug-in parameter `algoPlugInRaw`.
2. **Counterexample 2 (`counterexample_def_Z_Y_sign`)**: Disproves eq. `(def of Z Y)`
   (`doc_cms.tex` line 546), where $\widehat{Z} = A - \widehat{A}$ is written as
   $\gamma(P - \widehat{P})$ rather than $\gamma(\widehat{P} - P)$, breaking
   $(I - \widehat{Y}) = \widehat{A} A^{-1}$.
3. **Counterexample 3 (`counterexample_corollary_error_reduction_pos`, via 5-state family
   `ceP`, `ceQ`, `ceB`)**: Disproves the unconditional positivity claim of Corollary 2.1
   (`corollary: structure of error reduction`, `doc_cms.tex` line 698) under all standing
   hypotheses when $b^\top (G_1 + \tfrac{1}{2} H_1) b + \mathrm{tr}(\Sigma_b M) = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12658

open scoped BigOperators Matrix
open ProbabilityTheory

/-! ### 1. Explicit 5-State Family for Corollary 2.1 Counterexample -/

section CorollaryErrorReductionHelpers

/-- Family of row-stochastic transition matrices on `Fin (M ^ 2 + 1)` with an absorbing state `0`
and transitions `(2 / 5, 3 / 5)` from each state `i ≥ 1` to `{0, i}`. -/
def ceP (M : ℕ) : Matrix (Fin (M ^ 2 + 1)) (Fin (M ^ 2 + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0)
    else if j = 0 then 2 / 5 else if j = i then 3 / 5 else 0

/-- Definitional formula for `ceP`. -/
lemma ceP_def (M : ℕ) : ceP M = Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0)
    else if j = 0 then 2 / 5 else if j = i then 3 / 5 else 0 := (rfl)

/-- Entrywise evaluation of `ceP`. -/
@[simp] lemma ceP_apply (M : ℕ) (i j : Fin (M ^ 2 + 1)) : ceP M i j = if i = 0 then
    (if j = 0 then 1 else 0) else if j = 0 then 2 / 5 else if j = i then 3 / 5 else 0 := (rfl)

/-- Explicit inverse `ceQ M` of `bellmanOp (ceP M) (1 / 3)`. -/
def ceQ (M : ℕ) : Matrix (Fin (M ^ 2 + 1)) (Fin (M ^ 2 + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 / 2 else 0)
    else if j = 0 then 1 / 4 else if j = i then 5 / 4 else 0

/-- Definitional formula for `ceQ`. -/
lemma ceQ_def (M : ℕ) : ceQ M = Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 / 2 else 0)
    else if j = 0 then 1 / 4 else if j = i then 5 / 4 else 0 := (rfl)

/-- Entrywise evaluation of `ceQ`. -/
@[simp] lemma ceQ_apply (M : ℕ) (i j : Fin (M ^ 2 + 1)) : ceQ M i j = if i = 0 then
    (if j = 0 then 3 / 2 else 0) else if j = 0 then 1 / 4 else if j = i then 5 / 4 else 0 := (rfl)

/-- Reward vector `ceB M` taking value `M` at state `0` and `1` at every state `i ≥ 1`. -/
def ceB (M : ℕ) (i : Fin (M ^ 2 + 1)) : ℝ := if i = 0 then (M : ℝ) else 1

/-- Definitional formula for `ceB`. -/
lemma ceB_def (M : ℕ) : ceB M = fun i : Fin (M ^ 2 + 1) ↦ if i = 0 then (M : ℝ) else 1 := (rfl)

/-- Coordinatewise evaluation of `ceB`. -/
@[simp] lemma ceB_apply (M : ℕ) (i : Fin (M ^ 2 + 1)) :
    ceB M i = if i = 0 then (M : ℝ) else 1 := (rfl)

private lemma zero_ne_succ_fin {N : ℕ} (i : Fin N) : (0 : Fin (N + 1)) ≠ i.succ :=
  (Fin.succ_ne_zero i).symm

/-- `ceP M` is row-stochastic for every `M : ℕ`. -/
theorem isStochasticMatrix_ceP (M : ℕ) : IsStochasticMatrix (ceP M) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [ceP_apply]; split_ifs <;> norm_num
  · rw [Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ i' => simp [Fin.succ_ne_zero, Fin.succ_inj]; norm_num

/-- `ceB M` is nonzero for `M ≥ 1`. -/
theorem ceB_ne_zero (M : ℕ) (hM : 1 ≤ M) : ceB M ≠ 0 := by
  intro h0; have hval := congr_fun h0 0; have hpos : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [ceB_apply, ↓reduceIte, Pi.zero_apply] at hval; linarith

/-- Right-inverse verification `bellmanOp (ceP M) (1 / 3) * ceQ M = 1`. -/
theorem bellmanOp_ceP_mul_ceQ (M : ℕ) : bellmanOp (ceP M) (1 / 3) * ceQ M = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero =>
    have h0 : ∑ k : Fin (M ^ 2), bellmanOp (ceP M) (1 / 3) 0 k.succ * ceQ M k.succ j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [bellmanOp_apply, zero_ne_succ_fin]
    rw [h0, add_zero]
    induction j using Fin.cases with
    | zero => simp [bellmanOp_apply]; norm_num
    | succ j' => simp [bellmanOp_apply, zero_ne_succ_fin]
  | succ i' =>
    rw [Finset.sum_eq_single i'
      (fun k _ hki ↦ by simp [bellmanOp_apply, Fin.succ_ne_zero, Fin.succ_inj, hki, hki.symm])
      (by simp)]
    induction j using Fin.cases with
    | zero => simp [bellmanOp_apply, Fin.succ_ne_zero]; norm_num
    | succ j' =>
      by_cases hij : i' = j'
      · subst hij; simp [bellmanOp_apply, Fin.succ_ne_zero]; norm_num
      · simp [bellmanOp_apply, Fin.succ_ne_zero, Fin.succ_inj, hij, Ne.symm hij]

/-- Exact formula `(bellmanOp (ceP M) (1 / 3))⁻¹ = ceQ M`. -/
theorem bellmanOp_ceP_inv_eq (M : ℕ) : (bellmanOp (ceP M) (1 / 3))⁻¹ = ceQ M :=
  Matrix.inv_eq_right_inv (bellmanOp_ceP_mul_ceQ M)

/-- Euclidean squared norm `ceB M ⬝ᵥ ceB M = 2 * M ^ 2`. -/
theorem ceB_dot_ceB (M : ℕ) : ceB M ⬝ᵥ ceB M = 2 * (M : ℝ) ^ 2 := by
  rw [dotProduct, Fin.sum_univ_succ]
  have hsucc : ∑ i : Fin (M ^ 2), ceB M i.succ * ceB M i.succ = (M : ℝ) ^ 2 := by
    simp [ceB_apply, Fin.succ_ne_zero]
  rw [hsucc]; simp [ceB_apply]; ring

private lemma ceQ_mulVec_ceB_apply (M : ℕ) (i : Fin (M ^ 2 + 1)) :
    (ceQ M *ᵥ ceB M) i = if i = 0 then (3 / 2 : ℝ) * (M : ℝ) else ((M : ℝ) + 5) / 4 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero =>
    have h0 : ∑ j : Fin (M ^ 2), ceQ M 0 j.succ * ceB M j.succ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [h0]; simp
  | succ i' =>
    rw [Finset.sum_eq_single i' (fun j _ hji ↦ by simp [Fin.succ_ne_zero, Fin.succ_inj, hji])
      (by simp)]
    simp [Fin.succ_ne_zero]; ring

private lemma sum_ceP_succ_mul (M : ℕ) (k : Fin (M ^ 2)) (f : Fin (M ^ 2 + 1) → ℝ) :
    ∑ j : Fin (M ^ 2 + 1), ceP M k.succ j * f j = (2 / 5 : ℝ) * f 0 + (3 / 5 : ℝ) * f k.succ := by
  rw [Fin.sum_univ_succ, Finset.sum_eq_single k
    (fun j _ hjk ↦ by simp [Fin.succ_ne_zero, Fin.succ_inj, hjk]) (by simp)]
  simp [Fin.succ_ne_zero]

private lemma multinomialRowCov_ceP_zero (M n : ℕ) : multinomialRowCov (ceP M 0) n = 0 := by
  ext j k; simp only [multinomialRowCov_apply, ceP_apply, ↓reduceIte, Matrix.zero_apply]
  induction j using Fin.cases <;> induction k using Fin.cases <;>
    simp [Fin.succ_ne_zero, zero_ne_succ_fin]

private lemma quad_multinomialRowCov_ceP_succ (M n : ℕ) (k : Fin (M ^ 2)) :
    (ceQ M *ᵥ ceB M) ⬝ᵥ (multinomialRowCov (ceP M k.succ) n *ᵥ (ceQ M *ᵥ ceB M)) =
      (n : ℝ)⁻¹ * (3 / 8 * ((M : ℝ) - 1) ^ 2) := by
  rw [dotProduct_multinomialRowCov_mulVec, sum_ceP_succ_mul, sum_ceP_succ_mul]
  simp only [ceQ_mulVec_ceB_apply, ↓reduceIte, Fin.succ_ne_zero]; ring

/-- Closed-form quadratic form `ceB M ⬝ᵥ (GMat (ceP M) (1 / 3) 1 n *ᵥ ceB M)` for all `M, n`. -/
theorem ceB_dot_GMat_ceP (M n : ℕ) :
    ceB M ⬝ᵥ (GMat (ceP M) (1 / 3) 1 n *ᵥ ceB M) =
      (n : ℝ)⁻¹ * ((M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ 2 / 24) := by
  rw [GMat_def, GMatOfCov_def, bellmanOp_ceP_inv_eq, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec, dotProduct_sum]
  have hsum : ∑ k : Fin (M ^ 2 + 1), (ceQ M *ᵥ ceB M) ⬝ᵥ
      (((1 : Matrix _ _ ℝ) k k • multinomialRowCov (ceP M k) n) *ᵥ (ceQ M *ᵥ ceB M)) =
      ∑ k : Fin (M ^ 2 + 1), (ceQ M *ᵥ ceB M) ⬝ᵥ
        (multinomialRowCov (ceP M k) n *ᵥ (ceQ M *ᵥ ceB M)) :=
    Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hsum, Fin.sum_univ_succ, multinomialRowCov_ceP_zero, Matrix.zero_mulVec, dotProduct_zero,
    zero_add]
  simp_rw [quad_multinomialRowCov_ceP_succ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

private lemma ceQ_mulVec_stateDiag_succ_ceB (M : ℕ) (k : Fin (M ^ 2)) (j : Fin (M ^ 2 + 1)) :
    (ceQ M *ᵥ (stateDiag k.succ *ᵥ ceB M)) j = if j = k.succ then 5 / 4 else 0 := by
  have hsd : stateDiag k.succ *ᵥ ceB M = Pi.single k.succ (1 : ℝ) := by
    ext l; rw [stateDiag_def, Matrix.mulVec_diagonal]
    by_cases hlk : l = k.succ <;> simp [hlk, Fin.succ_ne_zero]
  rw [hsd, Matrix.mulVec, dotProduct, Finset.sum_eq_single k.succ
    (fun l _ hlk ↦ by simp [hlk]) (by simp)]
  simp only [Pi.single_eq_same, mul_one, ceQ_apply, Fin.succ_ne_zero, ↓reduceIte]
  by_cases hj : j = k.succ
  · subst hj; simp [Fin.succ_ne_zero]
  · by_cases hj0 : j = 0 <;> simp [hj, hj0, Ne.symm hj, zero_ne_succ_fin]

private lemma term_HMat_ceP_succ (M n : ℕ) (k : Fin (M ^ 2)) :
    (ceQ M *ᵥ ceB M) ⬝ᵥ
      (multinomialRowCov (ceP M k.succ) n *ᵥ (ceQ M *ᵥ (stateDiag k.succ *ᵥ ceB M))) =
      (n : ℝ)⁻¹ * (-3 * ((M : ℝ) - 1) / 8) := by
  have hBv : ∀ j : Fin (M ^ 2 + 1),
      (multinomialRowCov (ceP M k.succ) n *ᵥ (ceQ M *ᵥ (stateDiag k.succ *ᵥ ceB M))) j =
      multinomialRowCov (ceP M k.succ) n j k.succ * (5 / 4 : ℝ) := fun j ↦ by
    rw [Matrix.mulVec, dotProduct,
      Finset.sum_congr rfl fun l _ ↦ by rw [ceQ_mulVec_stateDiag_succ_ceB]]; simp
  rw [dotProduct, Finset.sum_congr rfl fun j _ ↦ by rw [hBv j], Fin.sum_univ_succ,
    Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [multinomialRowCov_apply, Fin.succ_ne_zero, Fin.succ_inj, hjk])
      (by simp)]
  simp only [ceQ_mulVec_ceB_apply, ↓reduceIte, Fin.succ_ne_zero, multinomialRowCov_apply,
    ceP_apply, zero_ne_succ_fin]; ring

/-- Closed-form quadratic form `ceB M ⬝ᵥ (HMat (ceP M) (1 / 3) 1 n *ᵥ ceB M)` for all `M, n`. -/
theorem ceB_dot_HMat_ceP (M n : ℕ) :
    ceB M ⬝ᵥ (HMat (ceP M) (1 / 3) 1 n *ᵥ ceB M) =
      -(n : ℝ)⁻¹ * ((M : ℝ) ^ 2 * ((M : ℝ) - 1) / 12) := by
  rw [HMat_def, HMatOfCov_def, bellmanOp_ceP_inv_eq, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.mul_one, Matrix.one_mul, Matrix.add_mulVec, dotProduct_add]
  set S₁ : Matrix (Fin (M ^ 2 + 1)) (Fin (M ^ 2 + 1)) ℝ :=
    ∑ k : Fin (M ^ 2 + 1), (ceQ M)ᵀ * multinomialRowCov (ceP M k) n * ceQ M * stateDiag k
  have hS_tr : (∑ k : Fin (M ^ 2 + 1), stateDiag k * (ceQ M)ᵀ * multinomialRowCov (ceP M k) n *
      ceQ M) = S₁ᵀ := by
    simp only [S₁, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsymm := isSymm_multinomialRowCov (ceP M k) n
    have hst : (stateDiag k).IsSymm := by
      ext a b; by_cases hab : a = b <;> by_cases hak : a = k <;> simp [hab, hak, eq_comm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsymm.eq, hst.eq, Matrix.mul_assoc]
  have h2 : ceB M ⬝ᵥ (S₁ᵀ *ᵥ ceB M) = ceB M ⬝ᵥ (S₁ *ᵥ ceB M) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have h1 : ceB M ⬝ᵥ (S₁ *ᵥ ceB M) = ∑ k : Fin (M ^ 2 + 1), (ceQ M *ᵥ ceB M) ⬝ᵥ
      (multinomialRowCov (ceP M k) n *ᵥ (ceQ M *ᵥ (stateDiag k *ᵥ ceB M))) := by
    simp only [S₁, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hS_tr, h2, h1, Fin.sum_univ_succ, multinomialRowCov_ceP_zero, Matrix.zero_mulVec,
    dotProduct_zero, zero_add]
  simp_rw [term_HMat_ceP_succ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end CorollaryErrorReductionHelpers

/-! ### 2. Counterexample 1: Sign Error in Algorithm 1 (`doc_cms.tex:878`) -/

section Counterexample1

private lemma isStochasticMatrix_fin2 {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hnn : 0 ≤ P 0 0 ∧ 0 ≤ P 0 1 ∧ 0 ≤ P 1 0 ∧ 0 ≤ P 1 1)
    (hrs : P 0 0 + P 0 1 = 1 ∧ P 1 0 + P 1 1 = 1) : IsStochasticMatrix P := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hnn]
  · fin_cases i <;> simp [Fin.sum_univ_two, hrs]

private lemma bellmanOp_alg1_inv_eq :
    (bellmanOp !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2] (1 / 2))⁻¹ =
      !![(3 / 2 : ℝ), 1 / 2; 1 / 2, 3 / 2] := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, bellmanOp_apply, Fin.sum_univ_two] <;> norm_num

/-- Counterexample 1 (Algorithm 1, `doc_cms.tex` line 878): on `P = !![1/2, 1/2; 1/2, 1/2]`,
`b = ![1, -1]`, `γ = 1/2`, `M = 1`, `covB = 0`, `n = 1`, `algoPlugInRaw` outputs `7 / 4` whereas
`epsApprox` and `algoPlugIn` equal `3 / 4`. -/
theorem counterexample_alg1_sign :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    let b : Fin 2 → ℝ := ![1, -1]
    IsStochasticMatrix P ∧ algoPlugInRaw P b (1 / 2) 1 0 1 = 7 / 4 ∧
    epsApprox P b (1 / 2) 1 0 1 = 3 / 4 ∧ algoPlugIn P b (1 / 2) 1 0 1 = 3 / 4 ∧
    algoPlugInRaw P b (1 / 2) 1 0 1 ≠ epsApprox P b (1 / 2) 1 0 1 := by
  intro P b
  have hP : IsStochasticMatrix P :=
    isStochasticMatrix_fin2 (by dsimp only [P]; norm_num) (by dsimp only [P]; norm_num)
  have hraw : algoPlugInRaw P b (1 / 2) 1 0 1 = 7 / 4 := by
    rw [algoPlugInRaw_def]; dsimp only [P, b]; rw [bellmanOp_alg1_inv_eq]
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, stateDiag_apply, Fin.sum_univ_two]; norm_num
  have heps : epsApprox P b (1 / 2) 1 0 1 = 3 / 4 := by
    rw [epsApprox_def, GMat_def, HMat_def, GMatOfCov_def, HMatOfCov_def]
    dsimp only [P, b]; rw [bellmanOp_alg1_inv_eq]
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, multinomialRowCov_apply, stateDiag_apply,
      Fin.sum_univ_two]; norm_num
  have halg : algoPlugIn P b (1 / 2) 1 0 1 = 3 / 4 := by
    rw [algoPlugIn_def]; dsimp only [P, b]; rw [bellmanOp_alg1_inv_eq]
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, multinomialRowCov_apply, stateDiag_apply,
      Fin.sum_univ_two]; norm_num
  refine ⟨hP, hraw, heps, halg, ?_⟩; rw [hraw, heps]; norm_num

/-- In Counterexample 1, `Ghat` constructed by `algoPlugInRaw` is negative semidefinite (`-Ghat` is
positive semidefinite) and evaluates to `-1 / 2 < 0` on `b = ![1, -1]`. -/
theorem counterexample_alg1_Ghat_negSemidef :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    let b : Fin 2 → ℝ := ![1, -1]
    let Ghat := GMatOfCov P (1 / 2) 1 fun i ↦
      (1 : ℝ)⁻¹ • (Matrix.vecMulVec (P i) (P i) - Matrix.diagonal (P i))
    (-Ghat).PosSemidef ∧ ¬ Ghat.PosSemidef ∧
    b ⬝ᵥ (Ghat *ᵥ b) = -1 / 2 ∧ b ⬝ᵥ (GMat P (1 / 2) 1 1 *ᵥ b) = 1 / 2 := by
  intro P b Ghat
  have hGhat_eq : Ghat = !![(-1 / 8 : ℝ), 1 / 8; 1 / 8, -1 / 8] := by
    dsimp only [Ghat, P]; rw [GMatOfCov_def, bellmanOp_alg1_inv_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
      norm_num
  have hG_eq : GMat P (1 / 2) 1 1 = !![(1 / 8 : ℝ), -1 / 8; -1 / 8, 1 / 8] := by
    dsimp only [P]; rw [GMat_def, GMatOfCov_def, bellmanOp_alg1_inv_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, multinomialRowCov_apply, Fin.sum_univ_two] <;> norm_num
  have hneg_psd : (-Ghat).PosSemidef := by
    have hsymm : (-Ghat).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [hGhat_eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
    have hval : star x ⬝ᵥ ((-Ghat) *ᵥ x) = (1 / 8 : ℝ) * (x 0 - x 1) ^ 2 := by
      rw [star_trivial]; simp [dotProduct, Matrix.mulVec, hGhat_eq, Fin.sum_univ_two]; ring
    rw [hval]; positivity
  have hqb : b ⬝ᵥ (Ghat *ᵥ b) = -1 / 2 := by
    simp [b, hGhat_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hnot_psd : ¬ Ghat.PosSemidef := by
    intro hpsd; have hnn := hpsd.dotProduct_mulVec_nonneg b; rw [star_trivial] at hnn; linarith
  have hqG : b ⬝ᵥ (GMat P (1 / 2) 1 1 *ᵥ b) = 1 / 2 := by
    rw [hG_eq]; simp [b, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  exact ⟨hneg_psd, hnot_psd, hqb, hqG⟩

end Counterexample1

/-! ### 3. Counterexample 2: Sign Error in Eq. `(def of Z Y)` (`doc_cms.tex:546`) -/

section Counterexample2

private lemma bellmanOp_ce3_P_inv_eq :
    (bellmanOp !![(1 : ℝ), 0; 0, 1] (1 / 2))⁻¹ = !![(2 : ℝ), 0; 0, 2] := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, bellmanOp_apply, Fin.sum_univ_two] <;> norm_num

private lemma bellmanOp_ce3_Phat_inv_eq :
    (bellmanOp !![(0 : ℝ), 1; 1, 0] (1 / 2))⁻¹ = !![(4 / 3 : ℝ), 2 / 3; 2 / 3, 4 / 3] := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, bellmanOp_apply, Fin.sum_univ_two] <;> norm_num

/-- Counterexample 2 (eq. `(def of Z Y)`, `doc_cms.tex` line 546): with `P = I`,
`Phat = !![0, 1; 1, 0]`, and `γ = 1 / 2`, the sign `γ • (P - Phat)` differs from
`A - Ahat = Zhat P Phat γ` and breaks `(I - Y) * (A * Ahat⁻¹ * b) = b`. -/
theorem counterexample_def_Z_Y_sign :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let Phat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let Ypaper := ((1 / 2 : ℝ) • (P - Phat)) * (bellmanOp P (1 / 2))⁻¹
    IsStochasticMatrix P ∧ IsStochasticMatrix Phat ∧
    bellmanOp P (1 / 2) - bellmanOp Phat (1 / 2) ≠ (1 / 2 : ℝ) • (P - Phat) ∧
    (1 - Ypaper) *ᵥ
      (bellmanOp P (1 / 2) *ᵥ (bellmanOp Phat (1 / 2))⁻¹ *ᵥ ![1, 0]) ≠ ![1, 0] ∧
    (1 - Yhat P Phat (1 / 2)) *ᵥ
      (bellmanOp P (1 / 2) *ᵥ (bellmanOp Phat (1 / 2))⁻¹ *ᵥ ![1, 0]) = ![1, 0] := by
  intro P Phat Ypaper
  have hP : IsStochasticMatrix P :=
    isStochasticMatrix_fin2 (by dsimp only [P]; norm_num) (by dsimp only [P]; norm_num)
  have hPhat : IsStochasticMatrix Phat :=
    isStochasticMatrix_fin2 (by dsimp only [Phat]; norm_num) (by dsimp only [Phat]; norm_num)
  have hZne : bellmanOp P (1 / 2) - bellmanOp Phat (1 / 2) ≠ (1 / 2 : ℝ) • (P - Phat) := by
    intro heq; have h00 := congr_fun (congr_fun heq 0) 0
    simp [P, Phat, bellmanOp_apply] at h00; norm_num at h00
  have hYne :
      (1 - Ypaper) *ᵥ (bellmanOp P (1 / 2) *ᵥ (bellmanOp Phat (1 / 2))⁻¹ *ᵥ ![1, 0]) ≠
        ![1, 0] := by
    intro heq; have h0 := congr_fun heq 0; dsimp only [Ypaper, P, Phat] at h0
    rw [bellmanOp_ce3_P_inv_eq, bellmanOp_ce3_Phat_inv_eq] at h0
    simp [Matrix.mulVec, bellmanOp_apply] at h0; norm_num at h0
  have hYeq :
      (1 - Yhat P Phat (1 / 2)) *ᵥ
        (bellmanOp P (1 / 2) *ᵥ (bellmanOp Phat (1 / 2))⁻¹ *ᵥ ![1, 0]) = ![1, 0] := by
    rw [bellmanOp_mulVec_naiveSol_eq hP hPhat (by norm_num) (by norm_num), Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_one_sub_Yhat hP hPhat (by norm_num) (by norm_num))), Matrix.one_mulVec]
  exact ⟨hP, hPhat, hZne, hYne, hYeq⟩

end Counterexample2

/-! ### 4. Counterexample 3: Unqualified Positivity in Corollary 2.1 (`doc_cms.tex:698`) -/

section Counterexample3

open MeasureTheory Filter in
/-- Counterexample 3 (Corollary 2.1, `doc_cms.tex` line 698): on `Fin (2 ^ 2 + 1)` with
`P = ceP 2`, `b = ceB 2`, `γ = 1 / 3`, `M = 1`, and `bhat = b` (`covMatrixRV = 0`), all standing
hypotheses hold (`IsStochasticMatrix P`, `b ≠ 0`, `M.PosDef`, `0 < bᵀ G₁ b`, and eventually
`c * n⁻¹ ≤ empMSE 1`), yet `bᵀ G₁ b = 1 / 6` and `bᵀ H₁ b = -1 / 3` cancel in
`bᵀ (G₁ + H₁ / 2) b = 0`, giving `epsApprox = 1` and `etaFactor = 0` for all `n ≥ 1`, refuting
unconditional eventual positivity `∀ᶠ n, 0 < etaFactor`. -/
theorem counterexample_corollary_error_reduction_pos :
    let P := ceP 2
    let b := ceB 2
    let γ : ℝ := 1 / 3
    let M : Matrix (Fin (2 ^ 2 + 1)) (Fin (2 ^ 2 + 1)) ℝ := 1
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (μ : ∀ n, Measure (Ω n))
      (Phat : ∀ n, Ω n → Matrix (Fin (2 ^ 2 + 1)) (Fin (2 ^ 2 + 1)) ℝ)
      (bhat : ∀ n, Ω n → Fin (2 ^ 2 + 1) → ℝ)
      (hP : IsStochasticMatrix P),
      b ≠ 0 ∧ (∃ s₁ s₂ : Fin (2 ^ 2 + 1), b s₁ ≠ b s₂) ∧
      0 < γ ∧ γ < 1 ∧ M.PosDef ∧
      (∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)) ∧
      (∀ n : ℕ, 1 ≤ n → covMatrixRV (bhat n) (μ n) = 0) ∧
      0 < b ⬝ᵥ (GMat P γ M 1 *ᵥ b) ∧
      b ⬝ᵥ (GMat P γ M 1 *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M 1 *ᵥ b) = 0 ∧
      (∃ c > 0, ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ)⁻¹ ≤ empMSE P b γ M (Phat n) (bhat n) (μ n) 1) ∧
      (∀ n : ℕ, 1 ≤ n → epsApprox P b γ M (covMatrixRV (bhat n) (μ n)) n = 1) ∧
      (∀ n : ℕ, 1 ≤ n → etaFactor P b γ M (Phat n) (bhat n) (μ n) n = 0) ∧
      ¬ (∀ᶠ n : ℕ in atTop, 0 < etaFactor P b γ M (Phat n) (bhat n) (μ n) n) := by
  intro P b γ M
  have hP : IsStochasticMatrix P := isStochasticMatrix_ceP 2
  have hb : b ≠ 0 := ceB_ne_zero 2 (by omega)
  have hb_nc : ∃ s₁ s₂ : Fin (2 ^ 2 + 1), b s₁ ≠ b s₂ := ⟨0, 1, by simp [b, ceB_apply]⟩
  have hM_pd : M.PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_one) fun x hx ↦ by
        rw [star_trivial, Matrix.one_mulVec, dotProduct]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        have hpos : 0 < x i * x i := mul_self_pos.mpr hi
        have hle := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
        linarith
  have hex (n : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Phat : Ω → Matrix (Fin (2 ^ 2 + 1)) (Fin (2 ^ 2 + 1)) ℝ)
      (bhat : Ω → Fin (2 ^ 2 + 1) → ℝ),
      1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) Phat bhat μ := by
    by_cases hn : 1 ≤ n
    · obtain ⟨Ω, instΩ, μ, Phat, bhat, hm⟩ :=
        exists_isMultinomialModel_pi (S := Fin (2 ^ 2 + 1)) hP b (n := fun _ ↦ n) (fun _ ↦ hn)
      exact ⟨Ω, instΩ, μ, Phat, bhat, fun _ ↦ hm⟩
    · exact ⟨PUnit, inferInstance, 0, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ absurd h hn⟩
  let Ω : ℕ → Type := fun n ↦ (hex n).choose
  let instΩ : ∀ n, MeasurableSpace (Ω n) := fun n ↦ (hex n).choose_spec.choose
  let _ : ∀ n, MeasurableSpace (Ω n) := instΩ
  let μ : ∀ n, Measure (Ω n) := fun n ↦ (hex n).choose_spec.choose_spec.choose
  let Phat : ∀ n, Ω n → Matrix (Fin (2 ^ 2 + 1)) (Fin (2 ^ 2 + 1)) ℝ :=
    fun n ↦ (hex n).choose_spec.choose_spec.choose_spec.choose
  let bhat : ∀ n, Ω n → Fin (2 ^ 2 + 1) → ℝ := fun _ _ ↦ b
  have hmodel : ∀ n : ℕ, 1 ≤ n →
      IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n) := fun n hn ↦ by
    obtain ⟨bhat₀, hm₀⟩ := (hex n).choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hprob, hn_pos, hPhat, hPhat_meas, _, _, hrow_ind, _, hmult⟩ :=
      (isMultinomialModel_iff hP b (fun _ ↦ n) (Phat n) bhat₀ (μ n)).mp (hm₀ hn)
    have : IsProbabilityMeasure (μ n) := hprob
    exact (isMultinomialModel_iff hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)).mpr
      ⟨hprob, hn_pos, hPhat, hPhat_meas, fun _ ↦ memLp_const _,
        fun s ↦ by rw [integral_const, probReal_univ, smul_eq_mul, one_mul],
        hrow_ind, indepFun_const_right _ b, hmult⟩
  have hcov_0 : ∀ n : ℕ, 1 ≤ n → covMatrixRV (bhat n) (μ n) = 0 := fun n hn ↦ by
    obtain ⟨hprob, _, _, _, _, _, _, _, _⟩ :=
      (isMultinomialModel_iff hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)).mp (hmodel n hn)
    have : IsProbabilityMeasure (μ n) := hprob
    ext i j; simp only [covMatrixRV_apply, bhat, Matrix.zero_apply]
    exact covariance_const_left (b i)
  have hG1 : b ⬝ᵥ (GMat P γ M 1 *ᵥ b) = 1 / 6 := by
    dsimp only [P, b, γ, M]; rw [ceB_dot_GMat_ceP]; norm_num
  have hH1 : b ⬝ᵥ (HMat P γ M 1 *ᵥ b) = -1 / 3 := by
    dsimp only [P, b, γ, M]; rw [ceB_dot_HMat_ceP]; norm_num
  have hG_pos : 0 < b ⬝ᵥ (GMat P γ M 1 *ᵥ b) := by linarith
  have hcancel : b ⬝ᵥ (GMat P γ M 1 *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M 1 *ᵥ b) = 0 := by
    linarith
  have hcov_bd :
      ∃ C_cov : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov := by
    refine ⟨0, fun n hn i j ↦ ?_⟩
    rw [hcov_0 n hn, Matrix.zero_apply, abs_zero]
  have hnd := eventually_inv_le_empMSE_one hP (by norm_num : (0 : ℝ) ≤ γ)
    (by norm_num : γ < 1) hM_pd hmodel hG_pos hcov_bd
  have heps_one : ∀ n : ℕ, 1 ≤ n →
      epsApprox P b γ M (covMatrixRV (bhat n) (μ n)) n = 1 := fun n hn ↦ by
    rw [hcov_0 n hn, epsApprox_def, Matrix.zero_mul, Matrix.trace_zero, add_zero]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, M, Matrix.one_mulVec]
    dsimp only [P, b, γ]; rw [ceB_dot_ceB, ceB_dot_GMat_ceP, ceB_dot_HMat_ceP]
    push_cast
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
    have hden_ne : (2 * (2 : ℝ) ^ 2 + (n : ℝ)⁻¹ * ((2 : ℝ) ^ 2 * ((2 : ℝ) - 1) ^ 2 / 24) +
        -(n : ℝ)⁻¹ * ((2 : ℝ) ^ 2 * ((2 : ℝ) - 1) / 12)) ≠ 0 := by linarith
    rw [div_eq_one_iff_eq hden_ne]
    ring
  have heta_zero : ∀ n : ℕ, 1 ≤ n → etaFactor P b γ M (Phat n) (bhat n) (μ n) n = 0 :=
    fun n hn ↦ by rw [etaFactor_def, heps_one n hn, sub_self, zero_div]
  have hnot_pos : ¬ (∀ᶠ n : ℕ in atTop, 0 < etaFactor P b γ M (Phat n) (bhat n) (μ n) n) := by
    intro hpos
    obtain ⟨n, hn_pos, hn1⟩ := (hpos.and (eventually_ge_atTop 1)).exists
    rw [heta_zero n hn1] at hn_pos
    exact lt_irrefl 0 hn_pos
  exact ⟨Ω, instΩ, μ, Phat, bhat, hP, hb, hb_nc, by norm_num, by norm_num, hM_pd, hmodel, hcov_0,
    hG_pos, hcancel, hnd, heps_one, heta_zero, hnot_pos⟩

end Counterexample3

end Papers.arxiv_2110_12658
