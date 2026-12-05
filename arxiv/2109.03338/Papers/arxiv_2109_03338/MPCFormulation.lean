module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Pfeiffer, Ludovic Righetti,
   "$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model
   Predictive Control", arXiv:2109.03338, https://arxiv.org/abs/2109.03338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Linear Model Predictive Control as a Structured Quadratic Program

This module formalizes the linear time-invariant receding-horizon Model Predictive Control (MPC)
problem and its block-structured quadratic program (QP) transcription from Section 2 of Kai Pfeiffer
and Ludovic Righetti (`arXiv:2109.03338`):

1. **Problem data and variable layout**: stacked optimization variable index
   `MPCVarIdx T nu nx` (representing $y = [u(0), x(1), \dots, u(T-1), x(T)]$), inequality row
   index `MPCIneqIdx T mi` (covering the $T$ stage inequalities $\tau = 0, \dots, T - 1$ together
   with the terminal inequality $A_{x,i} x(T) \ge b_{xu,i,f}$), parameter bundle `MPCProblem`,
   and the block stage cost weight `MPCProblem.stageWeightBlock`.
2. **Trajectory objective and feasibility**: quadratic stage cost `stageCost`, terminal cost
   `terminalCost`, horizon objective `mpcObj`, trajectory feasibility predicate
   `IsMPCTrajectoryFeasible`, and stacking/unstacking maps `stackedVar`, `unstackControl`,
   `unstackState` with exact round-trip identities.
3. **Stacked QP representation and structural properties**: Hessian `mpcHessian`, linear cost
   gradient `mpcGrad`, equality constraint matrix and right-hand side `mpcEqMat`, `mpcEqVec`,
   inequality constraint matrix and lower bound `mpcIneqMat`, `mpcIneqVec`, stacked QP objective
   `mpcObjStacked`, symmetry (`isSymm_stageWeightBlock`, `isSymm_mpcHessian`), positive
   definiteness (`posDef_mpcHessian`), objective equivalence (`mpcObj_eq_stacked`), dynamics,
   trajectory feasibility, and global optimality equivalences (`mpcEqMat_mulVec_stackedVar_eq_iff`,
   `isMPCTrajectoryFeasible_iff_stacked`, `isMPCTrajectoryFeasible_unstack_iff`,
   `isMinOn_mpcObj_iff_stacked`), and unconditional full row rank of `mpcEqMat`
   (`hasFullRowRank_mpcEqMat`).
4. **Double-integrator witness**: concrete non-degenerate `T = 2, nx = 2, nu = 1, mi = 2`
   double-integrator witness `sampleMPCProblem` verifying positive definiteness of `mpcHessian`,
   full row rank of `mpcEqMat`, trajectory feasibility, and objective equality.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- `MPCVarIdx`, `MPCIneqIdx`, `MPCProblem`, `MPCProblem.stageWeightBlock`, `isSymm_stageWeightBlock`.
- `stageCost`, `terminalCost`, `mpcObj`, `IsMPCTrajectoryFeasible`.
- `stackedVar`, `unstackControl`, `unstackState`, `unstackControl_stackedVar`,
  `unstackState_stackedVar`, `stackedVar_unstack`.
- `mpcHessian`, `mpcGrad`, `mpcEqMat`, `mpcEqVec`, `mpcIneqMat`, `mpcIneqVec`, `mpcObjStacked`.
- `isSymm_mpcHessian`, `posDef_mpcHessian`, `mpcObj_eq_stacked`, `mpcObj_unstack`,
  `mpcEqMat_mulVec_stackedVar_eq_iff`, `isMPCTrajectoryFeasible_iff_stacked`,
  `isMPCTrajectoryFeasible_unstack_iff`, `isMinOn_mpcObj_iff_stacked`, `hasFullRowRank_mpcEqMat`.
- `sampleMPCProblem`, `sampleInitialState`, `sampleControl`, `sampleState`,
  `posDef_sampleStageWeightBlock`, `posDef_sampleTerminalWeight`, `posDef_sampleHessian`,
  `hasFullRowRank_sampleEqMat`, `isMPCTrajectoryFeasible_sample`, `sample_stacked_feasible`,
  `sample_obj_eq`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`), Section 2
(``, ``, lines 83–185), together with the terminal inequality block
matching line 407:
- Dynamics and receding-horizon problem (lines 86–118): `MPCProblem`, `stageWeightBlock`,
  `stageCost`, `terminalCost`, `mpcObj`, `IsMPCTrajectoryFeasible`. Note that the source writes
  `V` in Eq. (3) and `R` in later sections for the stage control weight matrix denoted `U` in
  line 117 and Eq. (6).
- Stacked QP data (lines 122–185, 407): `MPCVarIdx`, `MPCIneqIdx`, `stackedVar`,
  `unstackControl`, `unstackState`, `mpcHessian`, `mpcGrad`, `mpcEqMat`, `mpcEqVec`,
  `mpcIneqMat`, `mpcIneqVec`, `mpcObjStacked`, `isSymm_mpcHessian`, `posDef_mpcHessian`,
  `mpcObj_eq_stacked`, `mpcEqMat_mulVec_stackedVar_eq_iff`,
  `isMPCTrajectoryFeasible_iff_stacked`, `isMinOn_mpcObj_iff_stacked`, `hasFullRowRank_mpcEqMat`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2109_03338

/-! ### 1. Index Types and MPC Problem Parameters -/

section ProblemDef

/-- Stacked primal optimization variable index for horizon `T`, control dimension `nu`, and state
dimension `nx`, ordering blocks as `[u(0), x(1), ..., u(T - 1), x(T)]`. -/
abbrev MPCVarIdx (T nu nx : ℕ) := Fin T × (Fin nu ⊕ Fin nx)

/-- Stacked inequality constraint row index for horizon `T` and per-step inequality dimension
`mi`, covering stage rows `τ = 0, ..., T - 1` and the terminal state constraint `A_{x,i} x(T) ≥
b_{xu,i,f}` at row `T`. -/
abbrev MPCIneqIdx (T mi : ℕ) := Fin (T + 1) × Fin mi

/-- Linear time-invariant receding-horizon Model Predictive Control problem parameters for horizon
length `T`, state dimension `nx`, control dimension `nu`, and per-step inequality dimension `mi`.
-/
@[ext]
structure MPCProblem (T nx nu mi : ℕ) where
  /-- State transition matrix `A_{x,e}`. -/
  aXe : Matrix (Fin nx) (Fin nx) ℝ
  /-- Control transfer matrix `B_{u,e}`. -/
  bUe : Matrix (Fin nx) (Fin nu) ℝ
  /-- Stage state quadratic weight `Q`. -/
  Q : Matrix (Fin nx) (Fin nx) ℝ
  /-- Stage state-control cross weight `S`. -/
  S : Matrix (Fin nx) (Fin nu) ℝ
  /-- Stage control quadratic weight `U` (also denoted `V` or `R` in quadratic cost forms). -/
  U : Matrix (Fin nu) (Fin nu) ℝ
  /-- Terminal state quadratic weight `Q_f`. -/
  qTerm : Matrix (Fin nx) (Fin nx) ℝ
  /-- Stage state linear cost vector `q`. -/
  q : Fin nx → ℝ
  /-- Stage control linear cost vector `r`. -/
  r : Fin nu → ℝ
  /-- Terminal state linear cost vector `q_f`. -/
  qLinTerm : Fin nx → ℝ
  /-- Stage affine dynamics disturbances `c(τ)` for `τ = 0, ..., T - 1`. -/
  c : Fin T → Fin nx → ℝ
  /-- State inequality constraint matrix `A_{x,i}`. -/
  aXi : Matrix (Fin mi) (Fin nx) ℝ
  /-- Control inequality constraint matrix `B_{u,i}`. -/
  bUi : Matrix (Fin mi) (Fin nu) ℝ
  /-- Stage inequality lower-bound vector `b_{xu,i}`. -/
  bXui : Fin mi → ℝ
  /-- Terminal inequality lower-bound vector `b_{xu,i,f}`. -/
  bXuif : Fin mi → ℝ

namespace MPCProblem

variable {T nx nu mi : ℕ}

/-- Joint stage quadratic weight block `[[Q, S], [Sᵀ, U]]` on `Fin nx ⊕ Fin nu`. -/
noncomputable def stageWeightBlock (P : MPCProblem T nx nu mi) :
    Matrix (Fin nx ⊕ Fin nu) (Fin nx ⊕ Fin nu) ℝ :=
  Matrix.fromBlocks P.Q P.S P.Sᵀ P.U

/-- Definitional unfolding of `MPCProblem.stageWeightBlock`. -/
theorem stageWeightBlock_def (P : MPCProblem T nx nu mi) :
    P.stageWeightBlock = Matrix.fromBlocks P.Q P.S P.Sᵀ P.U := rfl

@[simp, grind =]
theorem stageWeightBlock_apply_inl_inl (P : MPCProblem T nx nu mi) (i j : Fin nx) :
    P.stageWeightBlock (Sum.inl i) (Sum.inl j) = P.Q i j := rfl

@[simp, grind =]
theorem stageWeightBlock_apply_inl_inr (P : MPCProblem T nx nu mi) (i : Fin nx) (j : Fin nu) :
    P.stageWeightBlock (Sum.inl i) (Sum.inr j) = P.S i j := rfl

@[simp, grind =]
theorem stageWeightBlock_apply_inr_inl (P : MPCProblem T nx nu mi) (i : Fin nu) (j : Fin nx) :
    P.stageWeightBlock (Sum.inr i) (Sum.inl j) = P.Sᵀ i j := rfl

@[simp, grind =]
theorem stageWeightBlock_apply_inr_inr (P : MPCProblem T nx nu mi) (i j : Fin nu) :
    P.stageWeightBlock (Sum.inr i) (Sum.inr j) = P.U i j := rfl

@[simp, grind =]
theorem stageWeightBlock_submatrix_inl (P : MPCProblem T nx nu mi) :
    P.stageWeightBlock.submatrix Sum.inl Sum.inl = P.Q := by
  ext i j; rfl

@[simp, grind =]
theorem stageWeightBlock_submatrix_inr (P : MPCProblem T nx nu mi) :
    P.stageWeightBlock.submatrix Sum.inr Sum.inr = P.U := by
  ext i j; rfl

/-- Block matrix-vector product of `MPCProblem.stageWeightBlock` with `Sum.elim x u`. -/
theorem stageWeightBlock_mulVec_sumElim (P : MPCProblem T nx nu mi) (x : Fin nx → ℝ)
    (u : Fin nu → ℝ) :
    P.stageWeightBlock *ᵥ Sum.elim x u = Sum.elim (P.Q *ᵥ x + P.S *ᵥ u) (P.Sᵀ *ᵥ x + P.U *ᵥ u) := by
  ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

end MPCProblem

section StageWeightSymmPosDef

variable {T nx nu mi : ℕ} {P : MPCProblem T nx nu mi}

/-- `P.stageWeightBlock` is symmetric whenever both `P.Q` and `P.U` are symmetric. -/
theorem isSymm_stageWeightBlock (hQ : P.Q.IsSymm) (hU : P.U.IsSymm) :
    P.stageWeightBlock.IsSymm := by
  rw [MPCProblem.stageWeightBlock_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hQ.eq, hU.eq,
    Matrix.transpose_transpose]

/-- Positive definiteness of `P.stageWeightBlock` implies positive definiteness of `P.Q`. -/
theorem posDef_Q_of_posDef_stageWeightBlock (hW : P.stageWeightBlock.PosDef) : P.Q.PosDef := by
  simpa only [MPCProblem.stageWeightBlock_submatrix_inl] using hW.submatrix Sum.inl_injective

/-- Positive definiteness of `P.stageWeightBlock` implies positive definiteness of `P.U`. -/
theorem posDef_U_of_posDef_stageWeightBlock (hW : P.stageWeightBlock.PosDef) : P.U.PosDef := by
  simpa only [MPCProblem.stageWeightBlock_submatrix_inr] using hW.submatrix Sum.inr_injective

end StageWeightSymmPosDef

end ProblemDef

/-! ### 2. Trajectory Objective and Feasibility -/

section Trajectory

variable {T nx nu mi : ℕ}

private lemma dotProduct_mulVec_eq_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (Mᵀ *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- Quadratic stage cost `l(x, u) = [x; u]ᵀ [[Q, S], [Sᵀ, U]] [x; u] + qᵀ x + rᵀ u`. -/
noncomputable def stageCost (P : MPCProblem T nx nu mi) (x : Fin nx → ℝ) (u : Fin nu → ℝ) : ℝ :=
  (Sum.elim x u) ⬝ᵥ (P.stageWeightBlock *ᵥ Sum.elim x u) + P.q ⬝ᵥ x + P.r ⬝ᵥ u

/-- Definitional unfolding of `stageCost`. -/
theorem stageCost_def (P : MPCProblem T nx nu mi) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    stageCost P x u =
      (Sum.elim x u) ⬝ᵥ (P.stageWeightBlock *ᵥ Sum.elim x u) + P.q ⬝ᵥ x + P.r ⬝ᵥ u := rfl

/-- Expanded quadratic-and-linear formula for `stageCost`. -/
theorem stageCost_eq (P : MPCProblem T nx nu mi) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    stageCost P x u =
      x ⬝ᵥ (P.Q *ᵥ x) + 2 * (u ⬝ᵥ (P.Sᵀ *ᵥ x)) + u ⬝ᵥ (P.U *ᵥ u) + P.q ⬝ᵥ x + P.r ⬝ᵥ u := by
  rw [stageCost_def, MPCProblem.stageWeightBlock_mulVec_sumElim]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]
  have hcross :
      (∑ i : Fin nx, x i * (P.S *ᵥ u) i) = ∑ j : Fin nu, u j * (P.Sᵀ *ᵥ x) j :=
    dotProduct_mulVec_eq_transpose P.S x u
  linarith

@[simp, grind =]
theorem stageCost_zero_zero (P : MPCProblem T nx nu mi) : stageCost P 0 0 = 0 := by
  have hz : Sum.elim (0 : Fin nx → ℝ) (0 : Fin nu → ℝ) = 0 := by ext (i | i) <;> rfl
  simp [stageCost_def, hz]

/-- Terminal quadratic cost `l_f(x) = xᵀ Q_f x + q_fᵀ x`. -/
noncomputable def terminalCost (P : MPCProblem T nx nu mi) (x : Fin nx → ℝ) : ℝ :=
  x ⬝ᵥ (P.qTerm *ᵥ x) + P.qLinTerm ⬝ᵥ x

/-- Definitional unfolding of `terminalCost`. -/
theorem terminalCost_def (P : MPCProblem T nx nu mi) (x : Fin nx → ℝ) :
    terminalCost P x = x ⬝ᵥ (P.qTerm *ᵥ x) + P.qLinTerm ⬝ᵥ x := rfl

@[simp, grind =]
theorem terminalCost_zero (P : MPCProblem T nx nu mi) : terminalCost P 0 = 0 := by
  simp [terminalCost_def]

/-- Total receding-horizon MPC objective `J(u, x) = l_f(x(T)) + ∑_{τ = 0}^{T - 1} l(x(τ), u(τ))`.
-/
noncomputable def mpcObj (P : MPCProblem T nx nu mi) (u : Fin T → Fin nu → ℝ)
    (x : Fin (T + 1) → Fin nx → ℝ) : ℝ :=
  terminalCost P (x (Fin.last T)) + ∑ k : Fin T, stageCost P (x k.castSucc) (u k)

/-- Definitional unfolding of `mpcObj`. -/
theorem mpcObj_def (P : MPCProblem T nx nu mi) (u : Fin T → Fin nu → ℝ)
    (x : Fin (T + 1) → Fin nx → ℝ) :
    mpcObj P u x =
      terminalCost P (x (Fin.last T)) + ∑ k : Fin T, stageCost P (x k.castSucc) (u k) := rfl

@[simp, grind =]
theorem mpcObj_zero_zero (P : MPCProblem T nx nu mi) :
    mpcObj P (0 : Fin T → Fin nu → ℝ) (0 : Fin (T + 1) → Fin nx → ℝ) = 0 := by
  simp [mpcObj_def]

/-- Feasibility of a state-control trajectory `(u, x)` from initial state `x0`: initial condition
`x 0 = x0`, linear time-invariant dynamics `x(k + 1) = A_{x,e} x(k) + B_{u,e} u(k) + c(k)`,
stage inequality constraints `A_{x,i} x(k) + B_{u,i} u(k) ≥ b_{xu,i}`, and terminal state
inequality `A_{x,i} x(T) ≥ b_{xu,i,f}`. -/
def IsMPCTrajectoryFeasible (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) : Prop :=
  x 0 = x0 ∧
    (∀ k : Fin T, x k.succ = P.aXe *ᵥ x k.castSucc + P.bUe *ᵥ u k + P.c k) ∧
    (∀ k : Fin T, ∀ j : Fin mi, P.bXui j ≤ (P.aXi *ᵥ x k.castSucc + P.bUi *ᵥ u k) j) ∧
    (∀ j : Fin mi, P.bXuif j ≤ (P.aXi *ᵥ x (Fin.last T)) j)

/-- Definitional unfolding of `IsMPCTrajectoryFeasible`. -/
theorem isMPCTrajectoryFeasible_def (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) :
    IsMPCTrajectoryFeasible P x0 u x ↔
      x 0 = x0 ∧
        (∀ k : Fin T, x k.succ = P.aXe *ᵥ x k.castSucc + P.bUe *ᵥ u k + P.c k) ∧
        (∀ k : Fin T, ∀ j : Fin mi, P.bXui j ≤ (P.aXi *ᵥ x k.castSucc + P.bUi *ᵥ u k) j) ∧
        (∀ j : Fin mi, P.bXuif j ≤ (P.aXi *ᵥ x (Fin.last T)) j) := Iff.rfl

end Trajectory

/-! ### 3. Stacking and Unstacking Maps -/

section Stacking

variable {T nx nu : ℕ}

/-- Stack controls `u(0), ..., u(T - 1)` and future states `x(1), ..., x(T)` into a single QP
decision vector `y : MPCVarIdx T nu nx → ℝ`. -/
def stackedVar (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) :
    MPCVarIdx T nu nx → ℝ
  | (k, Sum.inl a) => u k a
  | (k, Sum.inr b) => x k.succ b

/-- Definitional unfolding of `stackedVar`. -/
theorem stackedVar_def (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ)
    (p : MPCVarIdx T nu nx) :
    stackedVar u x p = match p with
      | (k, Sum.inl a) => u k a
      | (k, Sum.inr b) => x k.succ b := rfl

@[simp, grind =]
theorem stackedVar_inl (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) (k : Fin T)
    (a : Fin nu) :
    stackedVar u x (k, Sum.inl a) = u k a := rfl

@[simp, grind =]
theorem stackedVar_inr (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) (k : Fin T)
    (b : Fin nx) :
    stackedVar u x (k, Sum.inr b) = x k.succ b := rfl

@[simp, grind =]
theorem stackedVar_zero_zero :
    stackedVar (0 : Fin T → Fin nu → ℝ) (0 : Fin (T + 1) → Fin nx → ℝ) = 0 := by
  ext ⟨k, a | b⟩ <;> rfl

/-- Extract the control sequence `u(0), ..., u(T - 1)` from a stacked QP vector `y`. -/
def unstackControl (y : MPCVarIdx T nu nx → ℝ) : Fin T → Fin nu → ℝ :=
  fun k a ↦ y (k, Sum.inl a)

/-- Definitional unfolding of `unstackControl`. -/
theorem unstackControl_def (y : MPCVarIdx T nu nx → ℝ) :
    unstackControl y = fun k a ↦ y (k, Sum.inl a) := rfl

@[simp, grind =]
theorem unstackControl_apply (y : MPCVarIdx T nu nx → ℝ) (k : Fin T) (a : Fin nu) :
    unstackControl y k a = y (k, Sum.inl a) := rfl

@[simp, grind =]
theorem unstackControl_zero : unstackControl (0 : MPCVarIdx T nu nx → ℝ) = 0 := rfl

/-- Reconstruct the full state trajectory `x(0), x(1), ..., x(T)` from initial state `x0` and
stacked QP vector `y`. -/
def unstackState (x0 : Fin nx → ℝ) (y : MPCVarIdx T nu nx → ℝ) : Fin (T + 1) → Fin nx → ℝ :=
  Fin.cases x0 (fun k b ↦ y (k, Sum.inr b))

/-- Definitional unfolding of `unstackState`. -/
theorem unstackState_def (x0 : Fin nx → ℝ) (y : MPCVarIdx T nu nx → ℝ) :
    unstackState x0 y = Fin.cases x0 (fun k b ↦ y (k, Sum.inr b)) := rfl

@[simp, grind =]
theorem unstackState_zero (x0 : Fin nx → ℝ) (y : MPCVarIdx T nu nx → ℝ) :
    unstackState x0 y 0 = x0 := rfl

@[simp, grind =]
theorem unstackState_succ (x0 : Fin nx → ℝ) (y : MPCVarIdx T nu nx → ℝ) (k : Fin T) :
    unstackState x0 y k.succ = fun b ↦ y (k, Sum.inr b) := rfl

@[simp, grind =]
theorem unstackControl_stackedVar (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) :
    unstackControl (stackedVar u x) = u := rfl

@[simp, grind =]
theorem unstackState_stackedVar_self (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) :
    unstackState (x 0) (stackedVar u x) = x := by
  ext t b
  induction t using Fin.cases with
  | zero => rfl
  | succ k => rfl

/-- Round-trip recovery of the state trajectory from `stackedVar u x` given `x 0 = x0`. -/
theorem unstackState_stackedVar {u : Fin T → Fin nu → ℝ} {x : Fin (T + 1) → Fin nx → ℝ}
    {x0 : Fin nx → ℝ} (hx0 : x 0 = x0) :
    unstackState x0 (stackedVar u x) = x := by
  rw [← hx0, unstackState_stackedVar_self]

/-- Combined round-trip recovery of `(u, x)` from `stackedVar u x` given `x 0 = x0`. -/
theorem unstack_stackedVar {u : Fin T → Fin nu → ℝ} {x : Fin (T + 1) → Fin nx → ℝ}
    {x0 : Fin nx → ℝ} (hx0 : x 0 = x0) :
    unstackControl (stackedVar u x) = u ∧ unstackState x0 (stackedVar u x) = x :=
  ⟨unstackControl_stackedVar u x, unstackState_stackedVar hx0⟩

@[simp, grind =]
theorem stackedVar_unstack (x0 : Fin nx → ℝ) (y : MPCVarIdx T nu nx → ℝ) :
    stackedVar (unstackControl y) (unstackState x0 y) = y := by
  ext ⟨k, a | b⟩
  · rfl
  · rfl

end Stacking

/-! ### 4. Stacked QP Matrices, Vectors, and Objective -/

section StackedQP

variable {T nx nu mi : ℕ}

/-- Block-tridiagonal Hessian matrix `H` of the stacked MPC quadratic program. -/
noncomputable def mpcHessian (P : MPCProblem T nx nu mi) :
    Matrix (MPCVarIdx T nu nx) (MPCVarIdx T nu nx) ℝ :=
  Matrix.of fun ⟨k, sk⟩ ⟨j, sj⟩ ↦
    match sk, sj with
    | Sum.inl a, Sum.inl b => if k = j then P.U a b else 0
    | Sum.inr a, Sum.inr b =>
        if k = j then (if k.1 + 1 = T then P.qTerm a b else P.Q a b) else 0
    | Sum.inr a, Sum.inl b => if k.1 + 1 = j.1 then P.S a b else 0
    | Sum.inl a, Sum.inr b => if j.1 + 1 = k.1 then P.Sᵀ a b else 0

/-- Definitional unfolding of `mpcHessian`. -/
theorem mpcHessian_def (P : MPCProblem T nx nu mi) :
    mpcHessian P =
      Matrix.of fun ⟨k, sk⟩ ⟨j, sj⟩ ↦
        match sk, sj with
        | Sum.inl a, Sum.inl b => if k = j then P.U a b else 0
        | Sum.inr a, Sum.inr b =>
            if k = j then (if k.1 + 1 = T then P.qTerm a b else P.Q a b) else 0
        | Sum.inr a, Sum.inl b => if k.1 + 1 = j.1 then P.S a b else 0
        | Sum.inl a, Sum.inr b => if j.1 + 1 = k.1 then P.Sᵀ a b else 0 := rfl

@[simp, grind =]
theorem mpcHessian_inl_inl (P : MPCProblem T nx nu mi) (k j : Fin T) (a b : Fin nu) :
    mpcHessian P (k, Sum.inl a) (j, Sum.inl b) = if k = j then P.U a b else 0 := rfl

@[simp, grind =]
theorem mpcHessian_inr_inr (P : MPCProblem T nx nu mi) (k j : Fin T) (a b : Fin nx) :
    mpcHessian P (k, Sum.inr a) (j, Sum.inr b) =
      if k = j then (if k.1 + 1 = T then P.qTerm a b else P.Q a b) else 0 := rfl

@[simp, grind =]
theorem mpcHessian_inr_inl (P : MPCProblem T nx nu mi) (k j : Fin T) (a : Fin nx) (b : Fin nu) :
    mpcHessian P (k, Sum.inr a) (j, Sum.inl b) = if k.1 + 1 = j.1 then P.S a b else 0 := rfl

@[simp, grind =]
theorem mpcHessian_inl_inr (P : MPCProblem T nx nu mi) (j k : Fin T) (a : Fin nu) (b : Fin nx) :
    mpcHessian P (j, Sum.inl a) (k, Sum.inr b) = if k.1 + 1 = j.1 then P.Sᵀ a b else 0 := rfl

/-- Linear cost vector `g` of the stacked MPC quadratic program for initial state `x0`. -/
noncomputable def mpcGrad (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) :
    MPCVarIdx T nu nx → ℝ
  | (k, Sum.inl a) => if k.1 = 0 then (P.r + (2 : ℝ) • (P.Sᵀ *ᵥ x0)) a else P.r a
  | (k, Sum.inr a) => if k.1 + 1 = T then P.qLinTerm a else P.q a

/-- Definitional unfolding of `mpcGrad`. -/
theorem mpcGrad_def (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (p : MPCVarIdx T nu nx) :
    mpcGrad P x0 p = match p with
      | (k, Sum.inl a) => if k.1 = 0 then (P.r + (2 : ℝ) • (P.Sᵀ *ᵥ x0)) a else P.r a
      | (k, Sum.inr a) => if k.1 + 1 = T then P.qLinTerm a else P.q a := rfl

@[simp, grind =]
theorem mpcGrad_inl (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (k : Fin T) (a : Fin nu) :
    mpcGrad P x0 (k, Sum.inl a) =
      if k.1 = 0 then (P.r + (2 : ℝ) • (P.Sᵀ *ᵥ x0)) a else P.r a := rfl

@[simp, grind =]
theorem mpcGrad_inr (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (k : Fin T) (a : Fin nx) :
    mpcGrad P x0 (k, Sum.inr a) = if k.1 + 1 = T then P.qLinTerm a else P.q a := rfl

/-- Block-bidiagonal equality constraint matrix `A_e` encoding the linear dynamics. -/
noncomputable def mpcEqMat (P : MPCProblem T nx nu mi) :
    Matrix (Fin T × Fin nx) (MPCVarIdx T nu nx) ℝ :=
  Matrix.of fun ⟨k, a⟩ ⟨j, sj⟩ ↦
    match sj with
    | Sum.inl b => if j = k then -P.bUe a b else 0
    | Sum.inr b =>
        if j = k then (if a = b then 1 else 0)
        else if j.1 + 1 = k.1 then -P.aXe a b
        else 0

/-- Definitional unfolding of `mpcEqMat`. -/
theorem mpcEqMat_def (P : MPCProblem T nx nu mi) :
    mpcEqMat P =
      Matrix.of fun ⟨k, a⟩ ⟨j, sj⟩ ↦
        match sj with
        | Sum.inl b => if j = k then -P.bUe a b else 0
        | Sum.inr b =>
            if j = k then (if a = b then 1 else 0)
            else if j.1 + 1 = k.1 then -P.aXe a b
            else 0 := rfl

@[simp, grind =]
theorem mpcEqMat_inl (P : MPCProblem T nx nu mi) (k j : Fin T) (a : Fin nx) (b : Fin nu) :
    mpcEqMat P (k, a) (j, Sum.inl b) = if j = k then -P.bUe a b else 0 := rfl

@[simp, grind =]
theorem mpcEqMat_inr (P : MPCProblem T nx nu mi) (k j : Fin T) (a b : Fin nx) :
    mpcEqMat P (k, a) (j, Sum.inr b) =
      if j = k then (if a = b then 1 else 0)
      else if j.1 + 1 = k.1 then -P.aXe a b
      else 0 := rfl

/-- Equality constraint right-hand side `b_e` for initial state `x0`. -/
noncomputable def mpcEqVec (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) :
    Fin T × Fin nx → ℝ
  | (k, a) => if k.1 = 0 then (P.aXe *ᵥ x0 + P.c k) a else P.c k a

/-- Definitional unfolding of `mpcEqVec`. -/
theorem mpcEqVec_def (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (r : Fin T × Fin nx) :
    mpcEqVec P x0 r = match r with
      | (k, a) => if k.1 = 0 then (P.aXe *ᵥ x0 + P.c k) a else P.c k a := rfl

@[simp, grind =]
theorem mpcEqVec_apply (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (k : Fin T) (a : Fin nx) :
    mpcEqVec P x0 (k, a) = if k.1 = 0 then (P.aXe *ᵥ x0 + P.c k) a else P.c k a := rfl

/-- Block-bidiagonal inequality constraint matrix `A_i` for stage and terminal constraints. -/
noncomputable def mpcIneqMat (P : MPCProblem T nx nu mi) :
    Matrix (MPCIneqIdx T mi) (MPCVarIdx T nu nx) ℝ :=
  Matrix.of fun ⟨k, a⟩ ⟨j, sj⟩ ↦
    match sj with
    | Sum.inl b => if j.1 = k.1 then P.bUi a b else 0
    | Sum.inr b => if j.1 + 1 = k.1 then P.aXi a b else 0

/-- Definitional unfolding of `mpcIneqMat`. -/
theorem mpcIneqMat_def (P : MPCProblem T nx nu mi) :
    mpcIneqMat P =
      Matrix.of fun ⟨k, a⟩ ⟨j, sj⟩ ↦
        match sj with
        | Sum.inl b => if j.1 = k.1 then P.bUi a b else 0
        | Sum.inr b => if j.1 + 1 = k.1 then P.aXi a b else 0 := rfl

@[simp, grind =]
theorem mpcIneqMat_inl (P : MPCProblem T nx nu mi) (k : Fin (T + 1)) (a : Fin mi)
    (j : Fin T) (b : Fin nu) :
    mpcIneqMat P (k, a) (j, Sum.inl b) = if j.1 = k.1 then P.bUi a b else 0 := rfl

@[simp, grind =]
theorem mpcIneqMat_inr (P : MPCProblem T nx nu mi) (k : Fin (T + 1)) (a : Fin mi)
    (j : Fin T) (b : Fin nx) :
    mpcIneqMat P (k, a) (j, Sum.inr b) = if j.1 + 1 = k.1 then P.aXi a b else 0 := rfl

/-- Inequality lower-bound vector `b_i` for initial state `x0`: `(b_xui - A_{x,i} x0)` at stage
`0`, `b_xui` at stages `1 ≤ k < T`, and `b_xuif` (or `b_xuif - A_{x,i} x0` when `T = 0`) at the
terminal index `T`. -/
noncomputable def mpcIneqVec (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) :
    MPCIneqIdx T mi → ℝ
  | (k, a) =>
      if k.1 = T then
        if T = 0 then (P.bXuif - P.aXi *ᵥ x0) a else P.bXuif a
      else if k.1 = 0 then (P.bXui - P.aXi *ᵥ x0) a
      else P.bXui a

/-- Definitional unfolding of `mpcIneqVec`. -/
theorem mpcIneqVec_def (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (r : MPCIneqIdx T mi) :
    mpcIneqVec P x0 r = match r with
      | (k, a) =>
          if k.1 = T then
            if T = 0 then (P.bXuif - P.aXi *ᵥ x0) a else P.bXuif a
          else if k.1 = 0 then (P.bXui - P.aXi *ᵥ x0) a
          else P.bXui a := rfl

@[simp, grind =]
theorem mpcIneqVec_apply (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (k : Fin (T + 1))
    (a : Fin mi) :
    mpcIneqVec P x0 (k, a) =
      if k.1 = T then
        if T = 0 then (P.bXuif - P.aXi *ᵥ x0) a else P.bXuif a
      else if k.1 = 0 then (P.bXui - P.aXi *ᵥ x0) a
      else P.bXui a := rfl

/-- Stage inequality bound `mpcIneqVec` at `k.castSucc` for `k : Fin T`. -/
theorem mpcIneqVec_castSucc (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (k : Fin T)
    (a : Fin mi) :
    mpcIneqVec P x0 (k.castSucc, a) =
      if k.1 = 0 then (P.bXui - P.aXi *ᵥ x0) a else P.bXui a := by
  have hne : k.1 ≠ T := k.isLt.ne
  simp [mpcIneqVec_apply, hne]

/-- Initial stage inequality bound `mpcIneqVec` at row `0` when `0 < T`. -/
theorem mpcIneqVec_zero_of_pos (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (hT : 0 < T)
    (a : Fin mi) :
    mpcIneqVec P x0 (0, a) = (P.bXui - P.aXi *ᵥ x0) a := by
  simp [mpcIneqVec_apply, hT.ne]

/-- Terminal inequality bound `mpcIneqVec` at `Fin.last T` when `0 < T`. -/
theorem mpcIneqVec_last_of_pos (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) (hT : 0 < T)
    (a : Fin mi) :
    mpcIneqVec P x0 (Fin.last T, a) = P.bXuif a := by
  simp [mpcIneqVec_apply, hT.ne']

/-- Stacked QP quadratic objective `yᵀ H y + gᵀ y`. -/
noncomputable def mpcObjStacked (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) : ℝ :=
  y ⬝ᵥ (mpcHessian P *ᵥ y) + mpcGrad P x0 ⬝ᵥ y

/-- Definitional unfolding of `mpcObjStacked`. -/
theorem mpcObjStacked_def (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) :
    mpcObjStacked P x0 y = y ⬝ᵥ (mpcHessian P *ᵥ y) + mpcGrad P x0 ⬝ᵥ y := rfl

@[simp, grind =]
theorem mpcObjStacked_zero (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ) :
    mpcObjStacked P x0 0 = 0 := by
  simp [mpcObjStacked_def]

end StackedQP

/-! ### 5. Symmetry, Positive Definiteness, Objective Equivalence, and Full Row Rank -/

section MainTheorems

variable {T nx nu mi : ℕ}

/-- Symmetry of the stacked QP Hessian `mpcHessian P` under symmetry of `Q`, `U`, and `Q_f`. -/
theorem isSymm_mpcHessian {P : MPCProblem T nx nu mi} (hQ : P.Q.IsSymm) (hU : P.U.IsSymm)
    (hQf : P.qTerm.IsSymm) : (mpcHessian P).IsSymm := by
  ext ⟨k, sk⟩ ⟨j, sj⟩
  rcases sk with a | a <;> rcases sj with b | b
  · simp only [Matrix.transpose_apply, mpcHessian_inl_inl]
    by_cases h : j = k
    · subst h; simp [hU.apply a b]
    · simp [h, Ne.symm h]
  · simp only [Matrix.transpose_apply, mpcHessian_inr_inl, mpcHessian_inl_inr]
  · simp only [Matrix.transpose_apply, mpcHessian_inl_inr, mpcHessian_inr_inl]
  · simp only [Matrix.transpose_apply, mpcHessian_inr_inr]
    by_cases h : j = k
    · subst h; simp [hQ.apply a b, hQf.apply a b]
    · simp [h, Ne.symm h]

private lemma sum_ite_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → Prop)
    [DecidablePred p] (f : ι → κ → ℝ) :
    (∑ j : ι, ∑ b : κ, if p j then f j b else 0) =
      ∑ j : ι, if p j then (∑ b : κ, f j b) else 0 :=
  Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma mpcHessian_mulVec_inl_zero {m : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (y : MPCVarIdx (m + 1) nu nx → ℝ) (a : Fin nu) :
    (mpcHessian P *ᵥ y) (0, Sum.inl a) = (P.U *ᵥ unstackControl y 0) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    mpcHessian_inl_inl, mpcHessian_inl_inr, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
  rw [sum_ite_sum (fun j : Fin (m + 1) ↦ (0 : Fin (m + 1)) = j)]
  simp [unstackControl_apply]

private lemma mpcHessian_mulVec_inl_succ {m : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (y : MPCVarIdx (m + 1) nu nx → ℝ) (x0 : Fin nx → ℝ) (j : Fin m) (a : Fin nu) :
    (mpcHessian P *ᵥ y) (j.succ, Sum.inl a) =
      (P.U *ᵥ unstackControl y j.succ + P.Sᵀ *ᵥ unstackState x0 y j.castSucc.succ) a := by
  have hcast : ∀ k : Fin (m + 1), k.1 = j.1 ↔ k = j.castSucc := by
    intro k
    simp [Fin.ext_iff, Fin.val_castSucc]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    mpcHessian_inl_inl, mpcHessian_inl_inr, ite_mul, zero_mul, Fin.val_succ, add_left_inj, hcast]
  rw [Finset.sum_add_distrib, sum_ite_sum (fun k : Fin (m + 1) ↦ j.succ = k),
    sum_ite_sum (fun k : Fin (m + 1) ↦ k = j.castSucc)]
  simp [Matrix.mulVec, dotProduct, unstackControl_apply, unstackState_succ]

private lemma mpcHessian_mulVec_inr_castSucc {m : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (y : MPCVarIdx (m + 1) nu nx → ℝ) (x0 : Fin nx → ℝ) (j : Fin m) (a : Fin nx) :
    (mpcHessian P *ᵥ y) (j.castSucc, Sum.inr a) =
      (P.S *ᵥ unstackControl y j.succ + P.Q *ᵥ unstackState x0 y j.castSucc.succ) a := by
  have hjne : j.castSucc.1 + 1 ≠ m + 1 := by
    simpa [Fin.val_castSucc] using j.isLt.ne
  have hsucc : ∀ k : Fin (m + 1), j.castSucc.1 + 1 = k.1 ↔ k = j.succ := by
    intro k
    simp [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, eq_comm]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    mpcHessian_inr_inl, mpcHessian_inr_inr, hsucc, hjne, ↓reduceIte, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, sum_ite_sum (fun k : Fin (m + 1) ↦ k = j.succ),
    sum_ite_sum (fun k : Fin (m + 1) ↦ j.castSucc = k)]
  simp [Matrix.mulVec, dotProduct, unstackControl_apply, unstackState_succ]

private lemma mpcHessian_mulVec_inr_last {m : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (y : MPCVarIdx (m + 1) nu nx → ℝ) (x0 : Fin nx → ℝ) (a : Fin nx) :
    (mpcHessian P *ᵥ y) (Fin.last m, Sum.inr a) =
      (P.qTerm *ᵥ unstackState x0 y (Fin.last (m + 1))) a := by
  have hne : ∀ k : Fin (m + 1), m + 1 ≠ k.1 := fun k h ↦ by omega
  have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    mpcHessian_inr_inl, mpcHessian_inr_inr, Fin.val_last, ↓reduceIte, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, sum_ite_sum (fun k : Fin (m + 1) ↦ m + 1 = k.1),
    sum_ite_sum (fun k : Fin (m + 1) ↦ Fin.last m = k)]
  rw [hlast, unstackState_succ]
  simp only [hne, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, zero_add]

/-- Exact block-diagonal quadratic-form decomposition of `y ⬝ᵥ (mpcHessian P *ᵥ y)` for positive
horizon `T = m + 1`. -/
theorem dotProduct_mpcHessian_mulVec_succ {m : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (x0 : Fin nx → ℝ) (y : MPCVarIdx (m + 1) nu nx → ℝ) :
    y ⬝ᵥ (mpcHessian P *ᵥ y) =
      unstackControl y 0 ⬝ᵥ (P.U *ᵥ unstackControl y 0) +
        (∑ j : Fin m,
          Sum.elim (unstackState x0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
            (P.stageWeightBlock *ᵥ
              Sum.elim (unstackState x0 y j.castSucc.succ) (unstackControl y j.succ))) +
        unstackState x0 y (Fin.last (m + 1)) ⬝ᵥ
          (P.qTerm *ᵥ unstackState x0 y (Fin.last (m + 1))) := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp_rw [mpcHessian_mulVec_inl_zero, mpcHessian_mulVec_inl_succ P y x0,
    mpcHessian_mulVec_inr_castSucc P y x0, mpcHessian_mulVec_inr_last P y x0]
  have hmid :
      (∑ j : Fin m, ∑ b : Fin nu,
          y (j.succ, Sum.inl b) *
            (P.U *ᵥ unstackControl y j.succ + P.Sᵀ *ᵥ unstackState x0 y j.castSucc.succ) b) +
        (∑ j : Fin m, ∑ b : Fin nx,
          y (j.castSucc, Sum.inr b) *
            (P.S *ᵥ unstackControl y j.succ + P.Q *ᵥ unstackState x0 y j.castSucc.succ) b) =
        ∑ j : Fin m,
          Sum.elim (unstackState x0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
            (P.stageWeightBlock *ᵥ
              Sum.elim (unstackState x0 y j.castSucc.succ) (unstackControl y j.succ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MPCProblem.stageWeightBlock_mulVec_sumElim]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      unstackState_succ, unstackControl_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hlast :
      ∑ b : Fin nx,
          y (Fin.last m, Sum.inr b) * (P.qTerm *ᵥ unstackState x0 y (Fin.last (m + 1))) b =
        unstackState x0 y (Fin.last (m + 1)) ⬝ᵥ
          (P.qTerm *ᵥ unstackState x0 y (Fin.last (m + 1))) := by
    have hfl : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [hfl, unstackState_succ]
    rfl
  have h0 :
      ∑ b : Fin nu, y (0, Sum.inl b) * (P.U *ᵥ unstackControl y 0) b =
        unstackControl y 0 ⬝ᵥ (P.U *ᵥ unstackControl y 0) := rfl
  rw [h0, hlast, ← hmid]
  ring

/-- Positive definiteness of the stacked QP Hessian `mpcHessian P` when `P.stageWeightBlock` and
`P.qTerm` are positive definite. -/
theorem posDef_mpcHessian {P : MPCProblem T nx nu mi} (hW : P.stageWeightBlock.PosDef)
    (hQf : P.qTerm.PosDef) : (mpcHessian P).PosDef := by
  have hQ : P.Q.IsSymm := by
    simpa [Matrix.IsSymm] using (posDef_Q_of_posDef_stageWeightBlock hW).isHermitian.eq
  have hU_pd : P.U.PosDef := posDef_U_of_posDef_stageWeightBlock hW
  have hU : P.U.IsSymm := by simpa [Matrix.IsSymm] using hU_pd.isHermitian.eq
  have hQf_symm : P.qTerm.IsSymm := by simpa [Matrix.IsSymm] using hQf.isHermitian.eq
  have hsymm : (mpcHessian P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_mpcHessian hQ hU hQf_symm).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun y hy ↦ ?_
  rcases T with _ | m
  · exfalso
    apply hy
    ext ⟨k, _⟩
    exact Fin.elim0 k
  · simp only [star_trivial, dotProduct_mpcHessian_mulVec_succ (x0 := 0)]
    have h0_nn : 0 ≤ unstackControl y 0 ⬝ᵥ (P.U *ᵥ unstackControl y 0) := by
      simpa only [star_trivial] using hU_pd.posSemidef.dotProduct_mulVec_nonneg (unstackControl y 0)
    have hmid_nn :
        ∀ j : Fin m,
          0 ≤ Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
            (P.stageWeightBlock *ᵥ
              Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ)) :=
      fun j ↦ by
        simpa only [star_trivial] using
          hW.posSemidef.dotProduct_mulVec_nonneg
            (Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ))
    have hlast_nn :
        0 ≤ unstackState 0 y (Fin.last (m + 1)) ⬝ᵥ
          (P.qTerm *ᵥ unstackState 0 y (Fin.last (m + 1))) := by
        simpa only [star_trivial] using
          hQf.posSemidef.dotProduct_mulVec_nonneg (unstackState 0 y (Fin.last (m + 1)))
    have hsum_nn :
        0 ≤ ∑ j : Fin m,
          Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
            (P.stageWeightBlock *ᵥ
              Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ)) :=
      Finset.sum_nonneg fun j _ ↦ hmid_nn j
    have hex : ∃ p : MPCVarIdx (m + 1) nu nx, y p ≠ 0 := by
      by_contra hnone
      apply hy
      ext p
      by_contra hp
      exact hnone ⟨p, hp⟩
    obtain ⟨⟨k, a | b⟩, hk⟩ := hex
    · induction k using Fin.cases with
      | zero =>
        have hne : unstackControl y 0 ≠ 0 := fun hz ↦ hk (congrFun hz a)
        have hpos : 0 < unstackControl y 0 ⬝ᵥ (P.U *ᵥ unstackControl y 0) := by
          simpa only [star_trivial] using hU_pd.dotProduct_mulVec_pos hne
        linarith
      | succ j =>
        have hne : Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ≠ 0 :=
          fun hz ↦ hk (congrFun hz (Sum.inr a))
        have hpos :
            0 < Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
              (P.stageWeightBlock *ᵥ
                Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ)) := by
          simpa only [star_trivial] using hW.dotProduct_mulVec_pos hne
        have hle :
            Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
                (P.stageWeightBlock *ᵥ
                  Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ)) ≤
              ∑ j' : Fin m,
                Sum.elim (unstackState 0 y j'.castSucc.succ) (unstackControl y j'.succ) ⬝ᵥ
                  (P.stageWeightBlock *ᵥ
                    Sum.elim (unstackState 0 y j'.castSucc.succ) (unstackControl y j'.succ)) :=
          Finset.single_le_sum (fun j' _ ↦ hmid_nn j') (Finset.mem_univ j)
        linarith
    · induction k using Fin.lastCases with
      | last =>
        have hne : unstackState 0 y (Fin.last (m + 1)) ≠ 0 := by
          intro hz
          have hfl : Fin.last (m + 1) = (Fin.last m).succ := rfl
          have hb := congrFun hz b
          rw [hfl, unstackState_succ] at hb
          exact hk hb
        have hpos :
            0 < unstackState 0 y (Fin.last (m + 1)) ⬝ᵥ
              (P.qTerm *ᵥ unstackState 0 y (Fin.last (m + 1))) := by
          simpa only [star_trivial] using hQf.dotProduct_mulVec_pos hne
        linarith
      | cast j =>
        have hne : Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ≠ 0 := by
          intro hz
          have hb := congrFun hz (Sum.inl b)
          rw [Sum.elim_inl, unstackState_succ] at hb
          exact hk hb
        have hpos :
            0 < Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
              (P.stageWeightBlock *ᵥ
                Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ)) := by
          simpa only [star_trivial] using hW.dotProduct_mulVec_pos hne
        have hle :
            Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
                (P.stageWeightBlock *ᵥ
                  Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ)) ≤
              ∑ j' : Fin m,
                Sum.elim (unstackState 0 y j'.castSucc.succ) (unstackControl y j'.succ) ⬝ᵥ
                  (P.stageWeightBlock *ᵥ
                    Sum.elim (unstackState 0 y j'.castSucc.succ) (unstackControl y j'.succ)) :=
          Finset.single_le_sum (fun j' _ ↦ hmid_nn j') (Finset.mem_univ j)
        linarith

private lemma dotProduct_mpcGrad_succ {m : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (x0 : Fin nx → ℝ) (y : MPCVarIdx (m + 1) nu nx → ℝ) :
    mpcGrad P x0 ⬝ᵥ y =
      P.r ⬝ᵥ unstackControl y 0 + 2 * (unstackControl y 0 ⬝ᵥ (P.Sᵀ *ᵥ x0)) +
        (∑ j : Fin m,
          (P.q ⬝ᵥ unstackState x0 y j.castSucc.succ + P.r ⬝ᵥ unstackControl y j.succ)) +
        P.qLinTerm ⬝ᵥ unstackState x0 y (Fin.last (m + 1)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 :
      (∑ a : Fin nu, mpcGrad P x0 (0, Sum.inl a) * y (0, Sum.inl a)) =
        P.r ⬝ᵥ unstackControl y 0 + 2 * (unstackControl y 0 ⬝ᵥ (P.Sᵀ *ᵥ x0)) := by
    simp only [mpcGrad_inl, Fin.val_zero, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, dotProduct, unstackControl_apply]
    have hcomm :
        (∑ i : Fin nu, 2 * (P.Sᵀ *ᵥ x0) i * y (0, Sum.inl i)) =
          2 * ∑ i : Fin nu, y (0, Sum.inl i) * (P.Sᵀ *ᵥ x0) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith [hcomm]
  have hmid_u :
      (∑ j : Fin m, ∑ a : Fin nu, mpcGrad P x0 (j.succ, Sum.inl a) * y (j.succ, Sum.inl a)) =
        ∑ j : Fin m, P.r ⬝ᵥ unstackControl y j.succ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mpcGrad_inl, Fin.val_succ, dotProduct, unstackControl_apply]
  have hmid_x :
      (∑ j : Fin m, ∑ a : Fin nx,
          mpcGrad P x0 (j.castSucc, Sum.inr a) * y (j.castSucc, Sum.inr a)) =
        ∑ j : Fin m, P.q ⬝ᵥ unstackState x0 y j.castSucc.succ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjne : j.1 ≠ m := j.isLt.ne
    simp [mpcGrad_inr, hjne, dotProduct]
  have hlast :
      (∑ a : Fin nx, mpcGrad P x0 (Fin.last m, Sum.inr a) * y (Fin.last m, Sum.inr a)) =
        P.qLinTerm ⬝ᵥ unstackState x0 y (Fin.last (m + 1)) := by
    have hfl : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [hfl, unstackState_succ]
    simp [dotProduct]
  rw [h0, hmid_u, hmid_x, hlast, Finset.sum_add_distrib]
  ring

/-- Equivalence between the unstacked objective `mpcObj P (unstackControl y) (unstackState x0 y)`
and `mpcObjStacked P x0 y + (x0 ⬝ᵥ (P.Q *ᵥ x0) + P.q ⬝ᵥ x0)` for positive horizon `0 < T`. -/
theorem mpcObj_unstack (P : MPCProblem T nx nu mi) (hT : 0 < T) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) :
    mpcObj P (unstackControl y) (unstackState x0 y) =
      mpcObjStacked P x0 y + (x0 ⬝ᵥ (P.Q *ᵥ x0) + P.q ⬝ᵥ x0) := by
  rcases Nat.exists_eq_succ_of_ne_zero hT.ne' with ⟨m, rfl⟩
  rw [mpcObj_def, Fin.sum_univ_succ, mpcObjStacked_def,
    dotProduct_mpcHessian_mulVec_succ P x0 y, dotProduct_mpcGrad_succ P x0 y]
  have h0 :
      stageCost P (unstackState x0 y (0 : Fin (m + 1)).castSucc) (unstackControl y 0) =
        x0 ⬝ᵥ (P.Q *ᵥ x0) + 2 * (unstackControl y 0 ⬝ᵥ (P.Sᵀ *ᵥ x0)) +
          unstackControl y 0 ⬝ᵥ (P.U *ᵥ unstackControl y 0) + P.q ⬝ᵥ x0 +
          P.r ⬝ᵥ unstackControl y 0 := by
    have hcast0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
    rw [hcast0, unstackState_zero, stageCost_eq]
  have hmid :
      (∑ j : Fin m, stageCost P (unstackState x0 y j.succ.castSucc) (unstackControl y j.succ)) =
        ∑ j : Fin m,
          (Sum.elim (unstackState x0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
            (P.stageWeightBlock *ᵥ
              Sum.elim (unstackState x0 y j.castSucc.succ) (unstackControl y j.succ)) +
            P.q ⬝ᵥ unstackState x0 y j.castSucc.succ + P.r ⬝ᵥ unstackControl y j.succ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : j.succ.castSucc = j.castSucc.succ := rfl
    rw [hidx, stageCost_def]
  rw [h0, hmid, terminalCost_def]
  simp only [Finset.sum_add_distrib]
  ring

/-- Equivalence between the trajectory objective `mpcObj P u x` and the stacked QP objective
`mpcObjStacked P x0 (stackedVar u x) + (x0 ⬝ᵥ (P.Q *ᵥ x0) + P.q ⬝ᵥ x0)` whenever `0 < T` and
`x 0 = x0`. -/
theorem mpcObj_eq_stacked (P : MPCProblem T nx nu mi) (hT : 0 < T) {x0 : Fin nx → ℝ}
    {u : Fin T → Fin nu → ℝ} {x : Fin (T + 1) → Fin nx → ℝ} (hx0 : x 0 = x0) :
    mpcObj P u x =
      mpcObjStacked P x0 (stackedVar u x) + (x0 ⬝ᵥ (P.Q *ᵥ x0) + P.q ⬝ᵥ x0) := by
  have h := mpcObj_unstack P hT x0 (stackedVar u x)
  rwa [unstackControl_stackedVar, unstackState_stackedVar hx0] at h

private lemma mpcEqMat_mulVec_apply (P : MPCProblem T nx nu mi) (y : MPCVarIdx T nu nx → ℝ)
    (k : Fin T) (a : Fin nx) :
    (mpcEqMat P *ᵥ y) (k, a) =
      y (k, Sum.inr a) - (P.bUe *ᵥ unstackControl y k) a -
        if k.1 = 0 then 0
        else (P.aXe *ᵥ
          fun b ↦ y (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩, Sum.inr b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, mpcEqMat_inl, mpcEqMat_inr]
  rw [Finset.sum_add_distrib]
  have hu :
      (∑ j : Fin T, ∑ b : Fin nu, (if j = k then -P.bUe a b else 0) * y (j, Sum.inl b)) =
        -(P.bUe *ᵥ unstackControl y k) a := by
    have hstep :
        ∀ j : Fin T,
          (∑ b : Fin nu, (if j = k then -P.bUe a b else 0) * y (j, Sum.inl b)) =
            if j = k then -(P.bUe *ᵥ unstackControl y k) a else 0 := by
      intro j
      split_ifs with hj
      · subst hj
        simp [Matrix.mulVec, dotProduct, unstackControl_apply, neg_mul, Finset.sum_neg_distrib]
      · simp
    simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hx_split :
      (∑ j : Fin T, ∑ b : Fin nx,
          (if j = k then (if a = b then (1 : ℝ) else 0)
            else if j.1 + 1 = k.1 then -P.aXe a b else 0) * y (j, Sum.inr b)) =
        y (k, Sum.inr a) -
          if k.1 = 0 then 0
          else (P.aXe *ᵥ
            fun b ↦ y (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩, Sum.inr b)) a := by
    have hsplit_fn :
        ∀ j : Fin T,
          (∑ b : Fin nx,
              (if j = k then (if a = b then (1 : ℝ) else 0)
                else if j.1 + 1 = k.1 then -P.aXe a b else 0) * y (j, Sum.inr b)) =
            (if j = k then y (j, Sum.inr a) else 0) +
              (if j.1 + 1 = k.1 then -(P.aXe *ᵥ fun b ↦ y (j, Sum.inr b)) a else 0) := by
      intro j
      by_cases hjk : j = k
      · simp [hjk, ite_mul]
      · by_cases hsucc : j.1 + 1 = k.1
        · simp [hjk, hsucc, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
        · simp [hjk, hsucc]
    simp only [hsplit_fn, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hk : k.1 = 0
    · simp [hk]
    · let k' : Fin T := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      have heq : ∀ j : Fin T, j.1 + 1 = k.1 ↔ j = k' := by
        intro j
        simp only [k', Fin.ext_iff]
        omega
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hk]
      dsimp only [k']
      ring
  rw [hu, hx_split]
  ring

/-- Equivalence between `mpcEqMat P *ᵥ stackedVar u x = mpcEqVec P x0` and the discrete-time
affine dynamics `x k.succ = A_{x,e} x k.castSucc + B_{u,e} u k + c k` given `x 0 = x0`. -/
theorem mpcEqMat_mulVec_stackedVar_eq_iff (P : MPCProblem T nx nu mi) {x0 : Fin nx → ℝ}
    {u : Fin T → Fin nu → ℝ} {x : Fin (T + 1) → Fin nx → ℝ} (hx0 : x 0 = x0) :
    mpcEqMat P *ᵥ stackedVar u x = mpcEqVec P x0 ↔
      ∀ k : Fin T, x k.succ = P.aXe *ᵥ x k.castSucc + P.bUe *ᵥ u k + P.c k := by
  constructor
  · intro heq k
    ext a
    have ha := congrFun heq (k, a)
    rw [mpcEqMat_mulVec_apply, mpcEqVec_apply] at ha
    simp only [stackedVar_inr, unstackControl_stackedVar] at ha
    by_cases hk : k.1 = 0
    · have hk0 : k.castSucc = 0 := Fin.ext (by simpa [Fin.val_castSucc] using hk)
      simp only [hk, ↓reduceIte, sub_zero, Pi.add_apply] at ha ⊢
      rw [hk0, hx0]
      linarith
    · have hkcast :
          (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin T).succ = k.castSucc := by
        ext
        simp [Fin.val_castSucc]
        omega
      simp only [hk, ↓reduceIte, hkcast, Pi.add_apply] at ha ⊢
      linarith
  · intro hdyn
    ext ⟨k, a⟩
    rw [mpcEqMat_mulVec_apply, mpcEqVec_apply]
    simp only [stackedVar_inr, unstackControl_stackedVar]
    have hka := congrFun (hdyn k) a
    simp only [Pi.add_apply] at hka
    by_cases hk : k.1 = 0
    · have hk0 : k.castSucc = 0 := Fin.ext (by simpa [Fin.val_castSucc] using hk)
      rw [hk0, hx0] at hka
      simp only [hk, ↓reduceIte, sub_zero, Pi.add_apply]
      linarith
    · have hkcast :
          (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin T).succ = k.castSucc := by
        ext
        simp [Fin.val_castSucc]
        omega
      simp only [hk, ↓reduceIte, hkcast]
      linarith

private lemma mpcIneqMat_mulVec_apply (P : MPCProblem T nx nu mi) (y : MPCVarIdx T nu nx → ℝ)
    (k : Fin (T + 1)) (a : Fin mi) :
    (mpcIneqMat P *ᵥ y) (k, a) =
      (if hk : k.1 < T then (P.bUi *ᵥ unstackControl y ⟨k.1, hk⟩) a else 0) +
        (if hk0 : 0 < k.1 then
          (P.aXi *ᵥ
            fun b ↦ y (⟨k.1 - 1, by have := k.isLt; omega⟩, Sum.inr b)) a
        else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, mpcIneqMat_inl, mpcIneqMat_inr]
  rw [Finset.sum_add_distrib]
  have hu :
      (∑ j : Fin T, ∑ b : Fin nu, (if j.1 = k.1 then P.bUi a b else 0) * y (j, Sum.inl b)) =
        if hk : k.1 < T then (P.bUi *ᵥ unstackControl y ⟨k.1, hk⟩) a else 0 := by
    have hstep :
        ∀ j : Fin T,
          (∑ b : Fin nu, (if j.1 = k.1 then P.bUi a b else 0) * y (j, Sum.inl b)) =
            if j.1 = k.1 then (P.bUi *ᵥ unstackControl y j) a else 0 := by
      intro j
      split_ifs with h
      · simp [Matrix.mulVec, dotProduct, unstackControl_apply]
      · simp
    simp_rw [hstep]
    by_cases hk : k.1 < T
    · let ku : Fin T := ⟨k.1, hk⟩
      have heq : ∀ j : Fin T, j.1 = k.1 ↔ j = ku := fun j ↦ by simp [ku, Fin.ext_iff]
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hk, ↓reduceDIte]
      dsimp only [ku]
    · have hfalse : ∀ j : Fin T, j.1 ≠ k.1 := fun j h ↦ hk (h ▸ j.isLt)
      simp [hk, hfalse]
  have hx :
      (∑ j : Fin T, ∑ b : Fin nx,
          (if j.1 + 1 = k.1 then P.aXi a b else 0) * y (j, Sum.inr b)) =
        if hk0 : 0 < k.1 then
          (P.aXi *ᵥ
            fun b ↦ y (⟨k.1 - 1, by have := k.isLt; omega⟩, Sum.inr b)) a
        else 0 := by
    have hstep :
        ∀ j : Fin T,
          (∑ b : Fin nx, (if j.1 + 1 = k.1 then P.aXi a b else 0) * y (j, Sum.inr b)) =
            if j.1 + 1 = k.1 then (P.aXi *ᵥ fun b ↦ y (j, Sum.inr b)) a else 0 := by
      intro j
      split_ifs with h
      · simp [Matrix.mulVec, dotProduct]
      · simp
    simp_rw [hstep]
    by_cases hk0 : 0 < k.1
    · let kx : Fin T := ⟨k.1 - 1, by have := k.isLt; omega⟩
      have heq : ∀ j : Fin T, j.1 + 1 = k.1 ↔ j = kx := by
        intro j
        simp only [kx, Fin.ext_iff]
        omega
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hk0, ↓reduceDIte]
      dsimp only [kx]
    · have hfalse : ∀ j : Fin T, j.1 + 1 ≠ k.1 := fun j h ↦ hk0 (by omega)
      simp [hk0, hfalse]
  rw [hu, hx]

private lemma mpcIneqVec_le_mulVec_iff (P : MPCProblem T nx nu mi) {x0 : Fin nx → ℝ}
    {u : Fin T → Fin nu → ℝ} {x : Fin (T + 1) → Fin nx → ℝ} (hx0 : x 0 = x0) :
    (∀ r : MPCIneqIdx T mi, mpcIneqVec P x0 r ≤ (mpcIneqMat P *ᵥ stackedVar u x) r) ↔
      (∀ k : Fin T, ∀ j : Fin mi, P.bXui j ≤ (P.aXi *ᵥ x k.castSucc + P.bUi *ᵥ u k) j) ∧
        (∀ j : Fin mi, P.bXuif j ≤ (P.aXi *ᵥ x (Fin.last T)) j) := by
  constructor
  · intro hineq
    refine ⟨fun k j ↦ ?_, fun j ↦ ?_⟩
    · have hj := hineq (k.castSucc, j)
      rw [mpcIneqVec_castSucc, mpcIneqMat_mulVec_apply] at hj
      simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte, unstackControl_stackedVar] at hj
      by_cases hk : k.1 = 0
      · have hk0 : k.castSucc = 0 := Fin.ext (by simpa [Fin.val_castSucc] using hk)
        have hket : (⟨k.1, k.isLt⟩ : Fin T) = k := Fin.eta k k.isLt
        have hk0' : ¬ 0 < k.1 := by omega
        rw [hket] at hj
        simp only [hk0', ↓reduceDIte] at hj
        simp only [hk, ↓reduceIte, add_zero] at hj
        rw [hk0, hx0]
        simpa [Pi.add_apply] using sub_le_iff_le_add'.mp hj
      · have hk0' : 0 < k.1 := Nat.pos_of_ne_zero hk
        have hsucc :
            (⟨k.1 - 1, by have := k.isLt; omega⟩ : Fin T).succ = k.castSucc := by
          ext; simp [Fin.val_castSucc]; omega
        simp only [hk, ↓reduceIte, hk0', ↓reduceDIte, stackedVar_inr, hsucc] at hj
        simpa [Pi.add_apply, add_comm] using hj
    · have hj := hineq (Fin.last T, j)
      rw [mpcIneqVec_apply, mpcIneqMat_mulVec_apply] at hj
      have hnotlt : ¬ T < T := lt_irrefl T
      simp only [Fin.val_last, ↓reduceIte, hnotlt, ↓reduceDIte, zero_add] at hj
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp only [↓reduceIte, lt_irrefl, ↓reduceDIte, Pi.sub_apply] at hj
        rw [Fin.last_zero, hx0]
        exact sub_nonpos.mp hj
      · have hsucc :
            (⟨T - 1, by omega⟩ : Fin T).succ = Fin.last T := by
          ext; simp [Fin.val_last]; omega
        simp only [hT.ne', ↓reduceIte, hT, ↓reduceDIte, stackedVar_inr, hsucc] at hj
        exact hj
  · rintro ⟨hstage, hterm⟩ ⟨k, j⟩
    induction k using Fin.lastCases with
    | last =>
      rw [mpcIneqVec_apply, mpcIneqMat_mulVec_apply]
      have hnotlt : ¬ T < T := lt_irrefl T
      simp only [Fin.val_last, ↓reduceIte, hnotlt, ↓reduceDIte, zero_add]
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · have ht := hterm j
        rw [Fin.last_zero, hx0] at ht
        simp [ht]
      · have hsucc :
            (⟨T - 1, by omega⟩ : Fin T).succ = Fin.last T := by
          ext; simp [Fin.val_last]; omega
        simp only [hT.ne', ↓reduceIte, hT, ↓reduceDIte, stackedVar_inr, hsucc]
        exact hterm j
    | cast k =>
      rw [mpcIneqVec_castSucc, mpcIneqMat_mulVec_apply]
      simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte, unstackControl_stackedVar]
      have hs := hstage k j
      simp only [Pi.add_apply] at hs
      by_cases hk : k.1 = 0
      · have hk0 : k.castSucc = 0 := Fin.ext (by simpa [Fin.val_castSucc] using hk)
        have hket : (⟨k.1, k.isLt⟩ : Fin T) = k := Fin.eta k k.isLt
        have hk0' : ¬ 0 < k.1 := by omega
        rw [hk0, hx0] at hs
        rw [hket]
        simp only [hk0', ↓reduceDIte]
        simp only [hk, ↓reduceIte, add_zero, Pi.sub_apply]
        linarith
      · have hk0' : 0 < k.1 := Nat.pos_of_ne_zero hk
        have hsucc :
            (⟨k.1 - 1, by have := k.isLt; omega⟩ : Fin T).succ = k.castSucc := by
          ext; simp [Fin.val_castSucc]; omega
        simp only [hk, ↓reduceIte, hk0', ↓reduceDIte, stackedVar_inr, hsucc]
        linarith

/-- Equivalence between trajectory feasibility `IsMPCTrajectoryFeasible P x0 u x` and the stacked
QP equality and inequality constraints on `stackedVar u x` given `x 0 = x0`. -/
theorem isMPCTrajectoryFeasible_iff_stacked (P : MPCProblem T nx nu mi) {x0 : Fin nx → ℝ}
    {u : Fin T → Fin nu → ℝ} {x : Fin (T + 1) → Fin nx → ℝ} (hx0 : x 0 = x0) :
    IsMPCTrajectoryFeasible P x0 u x ↔
      mpcEqMat P *ᵥ stackedVar u x = mpcEqVec P x0 ∧
        ∀ r : MPCIneqIdx T mi, mpcIneqVec P x0 r ≤ (mpcIneqMat P *ᵥ stackedVar u x) r := by
  rw [isMPCTrajectoryFeasible_def, mpcEqMat_mulVec_stackedVar_eq_iff P hx0,
    mpcIneqVec_le_mulVec_iff P hx0]
  tauto

/-- Equivalence between trajectory feasibility of `(unstackControl y, unstackState x0 y)` and
the stacked QP constraints `mpcEqMat P *ᵥ y = mpcEqVec P x0` and
`mpcIneqVec P x0 ≤ mpcIneqMat P *ᵥ y`. -/
theorem isMPCTrajectoryFeasible_unstack_iff (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) :
    IsMPCTrajectoryFeasible P x0 (unstackControl y) (unstackState x0 y) ↔
      mpcEqMat P *ᵥ y = mpcEqVec P x0 ∧
        ∀ r : MPCIneqIdx T mi, mpcIneqVec P x0 r ≤ (mpcIneqMat P *ᵥ y) r := by
  have h := isMPCTrajectoryFeasible_iff_stacked P (u := unstackControl y) (unstackState_zero x0 y)
  rwa [stackedVar_unstack] at h

private def forwardSolveState (P : MPCProblem T nx nu mi) (rhs : Fin T × Fin nx → ℝ) :
    ℕ → Fin nx → ℝ
  | 0 => if h0 : 0 < T then fun a ↦ rhs (⟨0, h0⟩, a) else 0
  | m + 1 =>
      if hm : m + 1 < T then (fun a ↦ rhs (⟨m + 1, hm⟩, a)) + P.aXe *ᵥ forwardSolveState P rhs m
      else 0

private lemma forwardSolveState_zero (P : MPCProblem T nx nu mi) (rhs : Fin T × Fin nx → ℝ)
    (h0 : 0 < T) (a : Fin nx) :
    forwardSolveState P rhs 0 a = rhs (⟨0, h0⟩, a) := by
  simp [forwardSolveState, h0]

private lemma forwardSolveState_succ (P : MPCProblem T nx nu mi) (rhs : Fin T × Fin nx → ℝ)
    (m : ℕ) (hm : m + 1 < T) (a : Fin nx) :
    forwardSolveState P rhs (m + 1) a =
      rhs (⟨m + 1, hm⟩, a) + (P.aXe *ᵥ forwardSolveState P rhs m) a := by
  simp [forwardSolveState, hm]

/-- The equality constraint matrix `mpcEqMat P` unconditionally has full row rank, proven by an
explicit block-bidiagonal forward solve on the state columns with zero controls. -/
theorem hasFullRowRank_mpcEqMat (P : MPCProblem T nx nu mi) : (mpcEqMat P).HasFullRowRank := by
  refine Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun rhs ↦ ?_
  let y : MPCVarIdx T nu nx → ℝ := fun ⟨k, sk⟩ ↦
    match sk with
    | Sum.inl _ => 0
    | Sum.inr a => forwardSolveState P rhs k.1 a
  refine ⟨y, ?_⟩
  ext ⟨k, a⟩
  rw [mpcEqMat_mulVec_apply]
  have hu0 : unstackControl y k = 0 := rfl
  rw [hu0, Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hidx : (⟨0, by omega⟩ : Fin T) = k := Fin.ext hk0.symm
    simp only [hk0, ↓reduceIte, sub_zero, y]
    rw [forwardSolveState_zero P rhs (by omega) a]
    exact congrArg (fun idx ↦ rhs (idx, a)) hidx
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    have hm_lt : m + 1 < T := by omega
    have hidx : (⟨m + 1, hm_lt⟩ : Fin T) = k := Fin.ext hm.symm
    have hsub : k.1 - 1 = m := by omega
    simp only [hkpos.ne', ↓reduceIte, y]
    have h1 : forwardSolveState P rhs k.1 a =
        rhs (⟨m + 1, hm_lt⟩, a) + (P.aXe *ᵥ forwardSolveState P rhs m) a := by
      rw [hm]
      exact forwardSolveState_succ P rhs m hm_lt a
    have h2 :
        (fun b ↦ forwardSolveState P rhs (k.1 - 1) b) = forwardSolveState P rhs m := by
      funext b
      rw [hsub]
    rw [h1, h2, hidx]
    ring

/-- Equivalence between global optimality of a feasible trajectory `(u, x)` for `mpcObj P` and
global optimality of `stackedVar u x` for `mpcObjStacked P x0` over the stacked QP equality and
inequality constraints, whenever `0 < T` and `x 0 = x0`. -/
theorem isMinOn_mpcObj_iff_stacked (P : MPCProblem T nx nu mi) (hT : 0 < T)
    {x0 : Fin nx → ℝ} {u : Fin T → Fin nu → ℝ} {x : Fin (T + 1) → Fin nx → ℝ}
    (hx0 : x 0 = x0) :
    (IsMPCTrajectoryFeasible P x0 u x ∧
        IsMinOn (fun p : (Fin T → Fin nu → ℝ) × (Fin (T + 1) → Fin nx → ℝ) ↦
          mpcObj P p.1 p.2)
          { p | IsMPCTrajectoryFeasible P x0 p.1 p.2 } (u, x)) ↔
      ((mpcEqMat P *ᵥ stackedVar u x = mpcEqVec P x0 ∧
          ∀ r : MPCIneqIdx T mi, mpcIneqVec P x0 r ≤ (mpcIneqMat P *ᵥ stackedVar u x) r) ∧
        IsMinOn (mpcObjStacked P x0)
          { y | mpcEqMat P *ᵥ y = mpcEqVec P x0 ∧
            ∀ r : MPCIneqIdx T mi, mpcIneqVec P x0 r ≤ (mpcIneqMat P *ᵥ y) r }
          (stackedVar u x)) := by
  let c0 : ℝ := x0 ⬝ᵥ (P.Q *ᵥ x0) + P.q ⬝ᵥ x0
  have hobj : mpcObj P u x = mpcObjStacked P x0 (stackedVar u x) + c0 :=
    mpcObj_eq_stacked P hT hx0
  rw [isMPCTrajectoryFeasible_iff_stacked P hx0, isMinOn_iff, isMinOn_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun y hy ↦ ?_⟩
    have htraj : (unstackControl y, unstackState x0 y) ∈
        { p : (Fin T → Fin nu → ℝ) × (Fin (T + 1) → Fin nx → ℝ) |
          IsMPCTrajectoryFeasible P x0 p.1 p.2 } :=
      (isMPCTrajectoryFeasible_unstack_iff P x0 y).mpr hy
    have hle := hmin (unstackControl y, unstackState x0 y) htraj
    dsimp only at hle
    rw [hobj, mpcObj_unstack P hT x0 y] at hle
    exact le_of_add_le_add_right hle
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun ⟨u', x'⟩ hp ↦ ?_⟩
    have hx0' : x' 0 = x0 := hp.1
    have hp_stk : stackedVar u' x' ∈
        { y | mpcEqMat P *ᵥ y = mpcEqVec P x0 ∧
          ∀ r : MPCIneqIdx T mi, mpcIneqVec P x0 r ≤ (mpcIneqMat P *ᵥ y) r } :=
      (isMPCTrajectoryFeasible_iff_stacked P hx0').mp hp
    have hle := hmin (stackedVar u' x') hp_stk
    dsimp only
    rw [hobj, mpcObj_eq_stacked P hT hx0']
    exact add_le_add_left hle c0

end MainTheorems

/-! ### 6. Concrete Double-Integrator Witness -/

section Witness

/-- Concrete non-degenerate double-integrator MPC problem with horizon `T = 2`, state dimension
`nx = 2`, control dimension `nu = 1`, per-step inequality dimension `mi = 2`, non-diagonal `Q` and
`Q_f`, nonzero coupling `S`, nonzero affine disturbance `c`, and linear costs. -/
noncomputable def sampleMPCProblem : MPCProblem 2 2 1 2 where
  aXe := Matrix.of ![![1, 1], ![0, 1]]
  bUe := Matrix.of ![![0], ![1]]
  Q := Matrix.of ![![4, 1], ![1, 4]]
  S := Matrix.of ![![1], ![1]]
  U := Matrix.of ![![3]]
  qTerm := Matrix.of ![![3, 1], ![1, 3]]
  q := ![1, 2]
  r := ![1]
  qLinTerm := ![2, 1]
  c := ![ ![0, 1], ![1, 0]]
  aXi := Matrix.of ![![1, 0], ![0, 1]]
  bUi := Matrix.of ![![1], ![-1]]
  bXui := ![-1, -1]
  bXuif := ![0, 0]

/-- Nonzero initial state for the double-integrator MPC witness. -/
def sampleInitialState : Fin 2 → ℝ := ![1, 0]

/-- Feasible control sequence for the double-integrator MPC witness. -/
def sampleControl : Fin 2 → Fin 1 → ℝ := ![ ![1], ![-1]]

/-- Feasible state trajectory generated by `sampleControl` from `sampleInitialState`. -/
def sampleState : Fin 3 → Fin 2 → ℝ := ![ ![1, 0], ![1, 2], ![4, 1]]

/-- Positive definiteness of the stage cost weight block `sampleMPCProblem.stageWeightBlock`. -/
theorem posDef_sampleStageWeightBlock : sampleMPCProblem.stageWeightBlock.PosDef := by
  have hsymm : sampleMPCProblem.stageWeightBlock.IsHermitian := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sampleMPCProblem]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hexp :
      star v ⬝ᵥ sampleMPCProblem.stageWeightBlock *ᵥ v =
        (v (Sum.inl 0) + v (Sum.inl 1) + v (Sum.inr 0)) ^ 2 +
          3 * v (Sum.inl 0) ^ 2 + 3 * v (Sum.inl 1) ^ 2 + 2 * v (Sum.inr 0) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, MPCProblem.stageWeightBlock_apply_inl_inl,
      MPCProblem.stageWeightBlock_apply_inl_inr, MPCProblem.stageWeightBlock_apply_inr_inl,
      MPCProblem.stageWeightBlock_apply_inr_inr, Matrix.transpose_apply, sampleMPCProblem,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hexp]
  have hne :
      v (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 1) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hv
    ext (i | i) <;> fin_cases i
    · exact hnone.1
    · exact hnone.2.1
    · exact hnone.2.2
  have hsq : 0 ≤ (v (Sum.inl 0) + v (Sum.inl 1) + v (Sum.inr 0)) ^ 2 := sq_nonneg _
  rcases hne with h0 | h1 | h2
  · have hpos : 0 < 3 * v (Sum.inl 0) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h0)
    nlinarith [sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 0))]
  · have hpos : 0 < 3 * v (Sum.inl 1) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h1)
    nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inr 0))]
  · have hpos : 0 < 2 * v (Sum.inr 0) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h2)
    nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1))]

/-- Positive definiteness of the terminal state weight matrix `sampleMPCProblem.qTerm`. -/
theorem posDef_sampleTerminalWeight : sampleMPCProblem.qTerm.PosDef := by
  have hsymm : sampleMPCProblem.qTerm.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sampleMPCProblem]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hexp :
      star v ⬝ᵥ sampleMPCProblem.qTerm *ᵥ v =
        (v 0 + v 1) ^ 2 + 2 * v 0 ^ 2 + 2 * v 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      sampleMPCProblem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hexp]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hv
    ext i; fin_cases i
    · exact hnone.1
    · exact hnone.2
  have hsq : 0 ≤ (v 0 + v 1) ^ 2 := sq_nonneg _
  rcases hne with h0 | h1
  · have hpos : 0 < 2 * v 0 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h0)
    nlinarith [sq_nonneg (v 1)]
  · have hpos : 0 < 2 * v 1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h1)
    nlinarith [sq_nonneg (v 0)]

/-- Positive definiteness of the Hessian `mpcHessian sampleMPCProblem` for the double-integrator
witness. -/
theorem posDef_sampleHessian : (mpcHessian sampleMPCProblem).PosDef :=
  posDef_mpcHessian posDef_sampleStageWeightBlock posDef_sampleTerminalWeight

/-- Full row rank of `mpcEqMat sampleMPCProblem` for the double-integrator witness. -/
theorem hasFullRowRank_sampleEqMat : (mpcEqMat sampleMPCProblem).HasFullRowRank :=
  hasFullRowRank_mpcEqMat sampleMPCProblem

/-- Trajectory feasibility of `(sampleControl, sampleState)` from `sampleInitialState`. -/
theorem isMPCTrajectoryFeasible_sample :
    IsMPCTrajectoryFeasible sampleMPCProblem sampleInitialState sampleControl sampleState := by
  rw [isMPCTrajectoryFeasible_def]
  refine ⟨rfl, fun k ↦ ?_, fun k j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases k <;> ext i <;> fin_cases i <;>
      simp [sampleMPCProblem, sampleControl, sampleState] <;> norm_num
  · fin_cases k <;> fin_cases j <;>
      simp [sampleMPCProblem, sampleControl, sampleState] <;> norm_num
  · fin_cases j <;>
      simp [sampleMPCProblem, sampleState, Matrix.mulVec, dotProduct]

/-- Equivalent stacked QP feasibility of `stackedVar sampleControl sampleState` for the
double-integrator witness. -/
theorem sample_stacked_feasible :
    mpcEqMat sampleMPCProblem *ᵥ stackedVar sampleControl sampleState =
        mpcEqVec sampleMPCProblem sampleInitialState ∧
      ∀ r : MPCIneqIdx 2 2,
        mpcIneqVec sampleMPCProblem sampleInitialState r ≤
          (mpcIneqMat sampleMPCProblem *ᵥ stackedVar sampleControl sampleState) r :=
  (isMPCTrajectoryFeasible_iff_stacked sampleMPCProblem rfl).mp isMPCTrajectoryFeasible_sample

/-- Objective equivalence `mpcObj = mpcObjStacked + const` on the double-integrator witness. -/
theorem sample_obj_eq :
    mpcObj sampleMPCProblem sampleControl sampleState =
      mpcObjStacked sampleMPCProblem sampleInitialState (stackedVar sampleControl sampleState) +
        (sampleInitialState ⬝ᵥ (sampleMPCProblem.Q *ᵥ sampleInitialState) +
          sampleMPCProblem.q ⬝ᵥ sampleInitialState) :=
  mpcObj_eq_stacked sampleMPCProblem (by norm_num) rfl

end Witness

end Papers.arxiv_2109_03338
