module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Sheng Soh, Antonios Varvitsiotis, "A
   Non-commutative Extension of Lee-Seung's Algorithm for Positive Semidefinite Factorizations",
   arXiv:2106.00293 (v1), https://arxiv.org/abs/2106.00293. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2106_00293.Domination
public import Papers.arxiv_2106_00293.Factorization

import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Matrix Multiplicative Update Algorithm, Trajectory Monotonicity, and Alternating Updates

This module formalizes the Matrix Multiplicative Update (MMU) algorithm for computing approximate
positive semidefinite (PSD) factorizations from Section 3 of Soh and Varvitsiotis
(`arXiv:2106.00293v1`) under standard Lean axioms:

1. **MMU Scaling Weight, Single-Column Step, and Riccati Cancellation**: the geometric-mean scaling
   matrix `mmuWeight A B_old = (normalMatrix A B_old)⁻¹ # B_old`, its inverse identity
   `(mmuWeight A B_old)⁻¹ = (normalMatrix A B_old) # B_old⁻¹`, the Riccati cancellation
   `mmuWeight A B_old * normalMatrix A B_old * mmuWeight A B_old = B_old`, the single-column update
   `mmuStep A x B_old = mmuWeight A B_old * adjointMatrix A x * mmuWeight A B_old`, and its
   iterates `mmuIter`.
2. **Quadratic Taylor Expansion, Auxiliary Majorizer, and Closed-Form Global Minimizer**: the
   symmetric gradient matrix `subproblemGrad` and its Fréchet gradient bridge
   `hasGradientAt_subproblemLoss` on `Matrix.SymmFrobenius κ`, the exact second-order Taylor
   identities `subproblemLoss_taylor` and `subproblemLoss_taylor_symmFrobenius`, the curvature
   operator `mmuQuadOp` (`T(Z) = W⁻¹ Z W⁻¹`), the auxiliary majorizer `mmuAux`, global domination
   `subproblemLoss_le_mmuAux` over all symmetric matrices via `domination_general`, packaging into
   `IsMajorizerOn` (`isMajorizerOn_mmuAux_posDef`), the gradient-step rewrite
   `mmuStep_eq_sub_inv_quadOp`, completion of the square `mmuAux_eq_mmuAux_mmuStep_add`, and unique
   global minimization of `mmuAux` over symmetric matrices (`isMinOn_mmuAux_symm`,
   `isMinOn_mmuAux_symmFrobenius_univ`, `mmuAux_mmuStep_lt_of_ne`).
3. **Single-Column Trajectory Monotonicity, Sharp `PosDef` Characterization, and Boundary
   Counterexample**: unconditional single-step objective decrease `subproblemLoss_mmuStep_le` and
   strict decrease `subproblemLoss_mmuStep_lt_of_ne` away from fixed points, PSD preservation and
   objective monotonicity along iterates for all `x ∈ ℝ₊^ι`
   (`mmuIter_posSemidef_and_antitone_of_nonneg`), the sharp characterization
   `posDef_mmuStep_iff_ne_zero` (`(mmuStep A x B_old).PosDef ↔ x ≠ 0`), the concrete non-commuting
   `2 × 2` boundary counterexample `not_posDef_mmuStep_zero_fin_two` at `x = 0`, and the positive
   definite trajectory and objective-convergence theorems `posDef_mmuIter`,
   `antitone_subproblemLoss_mmuIter`, `mmuIter_posDef_and_antitone_subproblemLoss`,
   `exists_tendsto_subproblemLoss_mmuIter`, and `mmuIter_posDef_and_antitone_of_pos`.
4. **Alternating MMU Updates for Full PSD Factorization**: row and column vector slices `rowVec`
   and `colVec`, block factor updates `mmuUpdateA` and `mmuUpdateB`, Gauss–Seidel alternating step
   `mmuAltStep` and its fixed-point characterization `mmuAltStep_eq_self_iff`, iterates
   `mmuAltIter`, half-step and full-step objective monotonicity, strict decrease away from fixed
   points, positive-definite preservation under nonzero rows and columns, and objective-value
   convergence (`mmuAltIter_posDef_and_antitone_loss`,
   `exists_tendsto_psdFactorizationLoss_mmuAltIter`,
   `mmuAltIter_posDef_and_antitone_loss_of_pos`).

## Main declarations

- **Scaling weight and single-column MMU step**:
  `Papers.arxiv_2106_00293.mmuWeight`, `Papers.arxiv_2106_00293.inv_mmuWeight`,
  `Papers.arxiv_2106_00293.mmuWeight_mul_normalMatrix_mul_mmuWeight`,
  `Papers.arxiv_2106_00293.mmuStep`, `Papers.arxiv_2106_00293.mmuIter`.
- **Gradient, Taylor expansion, auxiliary majorizer, and closed-form minimizer**:
  `Papers.arxiv_2106_00293.subproblemGrad`,
  `Papers.arxiv_2106_00293.hasGradientAt_subproblemLoss`,
  `Papers.arxiv_2106_00293.subproblemLoss_taylor`,
  `Papers.arxiv_2106_00293.subproblemLoss_taylor_symmFrobenius`,
  `Papers.arxiv_2106_00293.mmuQuadOp`, `Papers.arxiv_2106_00293.mmuAux`,
  `Papers.arxiv_2106_00293.subproblemLoss_le_mmuAux`,
  `Papers.arxiv_2106_00293.isMajorizerOn_mmuAux_posDef`,
  `Papers.arxiv_2106_00293.mmuStep_eq_sub_inv_quadOp`,
  `Papers.arxiv_2106_00293.mmuAux_eq_mmuAux_mmuStep_add`,
  `Papers.arxiv_2106_00293.isMinOn_mmuAux_symm`,
  `Papers.arxiv_2106_00293.isMinOn_mmuAux_symmFrobenius_univ`,
  `Papers.arxiv_2106_00293.mmuAux_mmuStep_lt_of_ne`.
- **Single-column trajectory theorems, `PosDef` characterization, and boundary counterexample**:
  `Papers.arxiv_2106_00293.subproblemLoss_mmuStep_le`,
  `Papers.arxiv_2106_00293.subproblemLoss_mmuStep_lt_of_ne`,
  `Papers.arxiv_2106_00293.posDef_mmuStep`,
  `Papers.arxiv_2106_00293.posDef_mmuStep_iff_ne_zero`,
  `Papers.arxiv_2106_00293.errataA`, `Papers.arxiv_2106_00293.errataB`,
  `Papers.arxiv_2106_00293.not_posDef_mmuStep_zero_fin_two`,
  `Papers.arxiv_2106_00293.posDef_mmuIter`,
  `Papers.arxiv_2106_00293.antitone_subproblemLoss_mmuIter`,
  `Papers.arxiv_2106_00293.mmuIter_posDef_and_antitone_subproblemLoss`,
  `Papers.arxiv_2106_00293.exists_tendsto_subproblemLoss_mmuIter`,
  `Papers.arxiv_2106_00293.mmuIter_posDef_and_antitone_of_pos`,
  `Papers.arxiv_2106_00293.mmuIter_posSemidef_and_antitone_of_nonneg`.
- **Alternating MMU block updates**:
  `Papers.arxiv_2106_00293.rowVec`, `Papers.arxiv_2106_00293.colVec`,
  `Papers.arxiv_2106_00293.mmuUpdateA`, `Papers.arxiv_2106_00293.mmuUpdateB`,
  `Papers.arxiv_2106_00293.mmuAltStep`, `Papers.arxiv_2106_00293.mmuAltStep_eq_self_iff`,
  `Papers.arxiv_2106_00293.mmuAltIter`,
  `Papers.arxiv_2106_00293.psdFactorizationLoss_mmuUpdateB_le`,
  `Papers.arxiv_2106_00293.psdFactorizationLoss_mmuUpdateA_le`,
  `Papers.arxiv_2106_00293.mmuAltIter_posDef_and_antitone_loss`,
  `Papers.arxiv_2106_00293.exists_tendsto_psdFactorizationLoss_mmuAltIter`,
  `Papers.arxiv_2106_00293.mmuAltIter_posDef_and_antitone_loss_of_pos`.

## Source correspondence

- Section 3 (`sec_framework_CURRENT.tex`, ``, ``): geometric-mean
  scaling weight `mmuWeight`, Riccati cancellation `mmuWeight_mul_normalMatrix_mul_mmuWeight`, and
  single-column update `mmuStep`.
- Section 3 (`sec_framework_CURRENT.tex`, ``, ``,
  ``, ``): gradient `subproblemGrad`, exact Taylor expansion
  `subproblemLoss_taylor`, curvature operator `mmuQuadOp`, auxiliary majorizer `mmuAux`, global
  domination `subproblemLoss_le_mmuAux`, stationary-point rewrite `mmuStep_eq_sub_inv_quadOp`, and
  unique minimization `isMinOn_mmuAux_symm` / `mmuAux_mmuStep_lt_of_ne`.
- Section 3 (`sec_framework_CURRENT.tex`, ``): Theorem 1 single-step and
  trajectory monotonicity, positive-definite invariance for nonzero `x ∈ ℝ₊^m`, and objective
  convergence.
- Section 3 (`sec_framework_CURRENT.tex`, ``, ``): Algorithm 1
  alternating updates `mmuUpdateA`, `mmuUpdateB`, `mmuAltStep`, and `mmuAltIter`.

## Formalization Notes

- In `sec_framework_CURRENT.tex`, Theorem 1 (``, lines 60–68 and 105) states for
  an arbitrary vector $x \in \mathbb{R}_+^m$ (which includes $x = 0$) that if initialized with a
  positive definite matrix $B_{\mathrm{old}}$, the iterates $B_{\mathrm{new}} =
  W (\mathcal{A}^\top x) W$ remain positive definite. When $x = 0$, $\mathcal{A}^\top x =
  \sum_{i=1}^m x_i A_i = 0$ and therefore $B_{\mathrm{new}} = 0$, which is positive semidefinite
  (and achieves optimal objective value $0$) rather than positive definite for $r \ge 1$. This
  boundary case is witnessed on non-commuting $2 \times 2$ positive definite matrices in
  `not_posDef_mmuStep_zero_fin_two`, characterized sharply by `posDef_mmuStep_iff_ne_zero`
  ($B_{\mathrm{new}} \succ 0 \iff x \ne 0$), and repaired in
  `mmuIter_posDef_and_antitone_subproblemLoss` (assuming $x \ne 0$, and correspondingly nonzero
  rows and columns of $X$ in `mmuAltIter_posDef_and_antitone_loss`). Note also that in the proof
  prose on line 83 of `sec_framework_CURRENT.tex`, the domination inequality is briefly written with
  reversed inequality direction before being stated in its intended direction $F(B) \le
  u_{B_{\mathrm{old}}}(B)$ on line 87 (`subproblemLoss_le_mmuAux`).
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators Gradient MatrixOrder

namespace Papers.arxiv_2106_00293

/-! ### 1. MMU Scaling Weight, Single-Column Step, and Riccati Cancellation -/

private lemma inv_inv_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.PosDef) : M⁻¹⁻¹ = M := by
  let _ : Invertible M := hM.isUnit.invertible
  let _ : Invertible M⁻¹ := hM.inv.isUnit.invertible
  calc M⁻¹⁻¹
      = (M * M⁻¹) * M⁻¹⁻¹ := by rw [Matrix.mul_inv_of_invertible, Matrix.one_mul]
    _ = M * (M⁻¹ * M⁻¹⁻¹) := by rw [Matrix.mul_assoc]
    _ = M := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]

private lemma isSymm_sandwich {κ : Type*} [Fintype κ]
    {M W : Matrix κ κ ℝ} (hM : M.IsSymm) (hW : W.IsSymm) : (W * M * W).IsSymm := by
  change (W * M * W)ᵀ = W * M * W
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hW.eq, hM.eq, Matrix.mul_assoc]

private lemma nonempty_of_ne_zero {ι : Type*} {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hx (Subsingleton.elim x 0)

/-- The geometric-mean scaling matrix $W = ([\mathcal{A}^\top \mathcal{A}](B_{\mathrm{old}}))^{-1}
\# B_{\mathrm{old}}$ used in the single-column Matrix Multiplicative Update step. -/
def mmuWeight {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  TauCeti.geometricMean (normalMatrix A B_old)⁻¹ B_old

/-- Definitional formula for `mmuWeight`. -/
lemma mmuWeight_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) :
    mmuWeight A B_old = TauCeti.geometricMean (normalMatrix A B_old)⁻¹ B_old := rfl

/-- `mmuWeight A B_old` is always a symmetric real matrix. -/
theorem isSymm_mmuWeight {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) : (mmuWeight A B_old).IsSymm :=
  isSymm_geometricMean (normalMatrix A B_old)⁻¹ B_old

/-- `mmuWeight A B_old` is always positive semidefinite. -/
theorem posSemidef_mmuWeight {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) : (mmuWeight A B_old).PosSemidef :=
  posSemidef_geometricMean (normalMatrix A B_old)⁻¹ B_old

/-- When `ι` is nonempty and every `A i` as well as `B_old` is positive definite, the scaling
matrix `mmuWeight A B_old` is positive definite. -/
theorem posDef_mmuWeight {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) :
    (mmuWeight A B_old).PosDef :=
  posDef_geometricMean (posDef_normalMatrix hA hB).inv hB

/-- For nonempty `ι` and positive definite `A i` and `B_old`, the inverse of `mmuWeight A B_old`
equals the dual geometric mean `(normalMatrix A B_old) # B_old⁻¹`. -/
theorem inv_mmuWeight {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) :
    (mmuWeight A B_old)⁻¹ = TauCeti.geometricMean (normalMatrix A B_old) B_old⁻¹ := by
  have hG : (normalMatrix A B_old).PosDef := posDef_normalMatrix hA hB
  rw [mmuWeight_def, inv_geometricMean hG.inv hB, inv_inv_of_posDef hG]

/-- Algebraic Riccati cancellation for `mmuWeight`: when `ι` is nonempty and `A i` and `B_old` are
positive definite, `W * normalMatrix A B_old * W = B_old` where `W = mmuWeight A B_old`. -/
theorem mmuWeight_mul_normalMatrix_mul_mmuWeight
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) :
    mmuWeight A B_old * normalMatrix A B_old * mmuWeight A B_old = B_old := by
  have hG : (normalMatrix A B_old).PosDef := posDef_normalMatrix hA hB
  have hricc := geometricMean_mul_inv_mul_geometricMean hG.inv hB.posSemidef
  rwa [inv_inv_of_posDef hG, ← mmuWeight_def] at hricc

/-- Single-column Matrix Multiplicative Update map $B_{\mathrm{new}} = W (\mathcal{A}^\top x) W$,
where $W = ([\mathcal{A}^\top \mathcal{A}](B_{\mathrm{old}}))^{-1} \# B_{\mathrm{old}}$. -/
def mmuStep {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B_old : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  mmuWeight A B_old * adjointMatrix A x * mmuWeight A B_old

/-- Definitional formula for `mmuStep`. -/
lemma mmuStep_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B_old : Matrix κ κ ℝ) :
    mmuStep A x B_old = mmuWeight A B_old * adjointMatrix A x * mmuWeight A B_old := rfl

/-- At `x = 0`, `adjointMatrix A 0` vanishes and therefore `mmuStep A 0 B_old = 0`. -/
@[simp] theorem mmuStep_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) : mmuStep A 0 B_old = 0 := by
  have hadj : adjointMatrix A 0 = 0 := by ext p q; simp [adjointMatrix_apply]
  rw [mmuStep_def, hadj, Matrix.mul_zero, Matrix.zero_mul]

/-- When every `A i` is symmetric, `mmuStep A x B_old` is symmetric for any `x` and `B_old`. -/
theorem isSymm_mmuStep {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    (x : EuclideanSpace ℝ ι) (B_old : Matrix κ κ ℝ) : (mmuStep A x B_old).IsSymm :=
  isSymm_sandwich (isSymm_adjointMatrix hA x) (isSymm_mmuWeight A B_old)

/-- When every `A i` is positive semidefinite and `x` has nonnegative coordinates, `mmuStep A x
B_old` is positive semidefinite for any `B_old`. -/
theorem posSemidef_mmuStep {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosSemidef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) (B_old : Matrix κ κ ℝ) :
    (mmuStep A x B_old).PosSemidef := by
  let W := mmuWeight A B_old
  have hWH : Wᴴ = W := (Matrix.isHermitian_iff_isSymm.mpr (isSymm_mmuWeight A B_old)).eq
  simpa only [mmuStep_def, W, hWH] using
    (posSemidef_adjointMatrix hA hx).conjTranspose_mul_mul_same W

/-- Trajectory `(mmuStep A x)^[t] B₀` generated by iterating the single-column MMU step from initial
matrix `B₀`. -/
def mmuIter {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B₀ : Matrix κ κ ℝ) (t : ℕ) : Matrix κ κ ℝ :=
  (mmuStep A x)^[t] B₀

/-- Definitional formula for `mmuIter`. -/
lemma mmuIter_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B₀ : Matrix κ κ ℝ) (t : ℕ) :
    mmuIter A x B₀ t = (mmuStep A x)^[t] B₀ := rfl

/-- Initial iterate `mmuIter A x B₀ 0 = B₀`. -/
@[simp, grind =] lemma mmuIter_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B₀ : Matrix κ κ ℝ) :
    mmuIter A x B₀ 0 = B₀ := rfl

/-- One-step recurrence `mmuIter A x B₀ (t + 1) = mmuStep A x (mmuIter A x B₀ t)`. -/
theorem mmuIter_succ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B₀ : Matrix κ κ ℝ) (t : ℕ) :
    mmuIter A x B₀ (t + 1) = mmuStep A x (mmuIter A x B₀ t) :=
  Function.iterate_succ_apply' (mmuStep A x) t B₀

/-- When `x = 0`, every iterate `mmuIter A 0 B₀ (t + 1)` for `t : ℕ` equals `0`. -/
@[simp] theorem mmuIter_zero_vec_succ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B₀ : Matrix κ κ ℝ) (t : ℕ) : mmuIter A 0 B₀ (t + 1) = 0 := by
  rw [mmuIter_succ, mmuStep_zero]

/-! ### 2. Quadratic Taylor Expansion, Auxiliary Majorizer, and Closed-Form Global Minimizer -/

/-- Gradient matrix $2 ([\mathcal{A}^\top \mathcal{A}](B) - \mathcal{A}^\top(x))$ of the
single-column squared-loss objective `subproblemLoss A x` at `B`. -/
def subproblemGrad {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  2 • (normalMatrix A B - adjointMatrix A x)

/-- Definitional formula for `subproblemGrad`. -/
lemma subproblemGrad_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix κ κ ℝ) :
    subproblemGrad A x B = 2 • (normalMatrix A B - adjointMatrix A x) := rfl

/-- When every `A i` is symmetric, `subproblemGrad A x B` is symmetric. -/
theorem isSymm_subproblemGrad {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    (x : EuclideanSpace ℝ ι) (B : Matrix κ κ ℝ) : (subproblemGrad A x B).IsSymm :=
  ((isSymm_normalMatrix hA B).sub (isSymm_adjointMatrix hA x)).smul 2

/-- Exact second-order Taylor expansion of `subproblemLoss A x` around `B_old`:
`F(B) = F(B_old) + tr(subproblemGrad A x B_old * (B - B_old)) + ∑ i, tr(A i * (B - B_old)) ^ 2`. -/
theorem subproblemLoss_taylor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B_old B : Matrix κ κ ℝ) :
    subproblemLoss A x B =
      subproblemLoss A x B_old + (subproblemGrad A x B_old * (B - B_old)).trace +
        ∑ i, (A i * (B - B_old)).trace ^ 2 := by
  have hgrad : (subproblemGrad A x B_old * (B - B_old)).trace =
      ∑ i, 2 * ((A i * B_old).trace - x.ofLp i) * (A i * (B - B_old)).trace := by
    rw [subproblemGrad_def, Matrix.smul_mul, Matrix.trace_smul, nsmul_eq_mul, Nat.cast_ofNat,
      Matrix.sub_mul, Matrix.trace_sub, normalMatrix_def, adjointMatrix_def, Matrix.sum_mul,
      Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hgrad, subproblemLoss_def, subproblemLoss_def, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htr : (A i * B).trace = (A i * B_old).trace + (A i * (B - B_old)).trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel]
  rw [htr]
  ring

/-- Exact second-order Taylor expansion of `Z ↦ subproblemLoss A x Z.toMatrix` on the Frobenius
symmetric matrix Hilbert space `Matrix.SymmFrobenius κ`. -/
theorem subproblemLoss_taylor_symmFrobenius {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    (x : EuclideanSpace ℝ ι) (B_old B : Matrix.SymmFrobenius κ) :
    subproblemLoss A x B.toMatrix =
      subproblemLoss A x B_old.toMatrix +
        inner ℝ (Matrix.SymmFrobenius.ofIsSymm (subproblemGrad A x B_old.toMatrix)
          (isSymm_subproblemGrad hA x B_old.toMatrix)) (B - B_old) +
        ‖traceMeasurementMap A (B - B_old)‖ ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    map_sub, EuclideanSpace.norm_sq_eq]
  have hnorm : (∑ i, ‖(traceMeasurementMap A (B - B_old)).ofLp i‖ ^ 2) =
      ∑ i, (A i * (B.toMatrix - B_old.toMatrix)).trace ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [traceMeasurementMap_apply, map_sub, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact subproblemLoss_taylor A x B_old.toMatrix B.toMatrix

/-- On `Matrix.SymmFrobenius κ`, the squared-loss objective `Z ↦ subproblemLoss A x Z.toMatrix`
has Fréchet gradient `subproblemGrad A x B_old.toMatrix` at every `B_old`. -/
theorem hasGradientAt_subproblemLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    (x : EuclideanSpace ℝ ι) (B_old : Matrix.SymmFrobenius κ) :
    HasGradientAt (fun Z : Matrix.SymmFrobenius κ ↦ subproblemLoss A x Z.toMatrix)
      (Matrix.SymmFrobenius.ofIsSymm (subproblemGrad A x B_old.toMatrix)
        (isSymm_subproblemGrad hA x B_old.toMatrix)) B_old := by
  rw [hasGradientAt_iff_tendsto]
  let L : Matrix.SymmFrobenius κ →L[ℝ] EuclideanSpace ℝ ι :=
    (traceMeasurementMap A).toContinuousLinearMap
  let G : Matrix.SymmFrobenius κ :=
    Matrix.SymmFrobenius.ofIsSymm (subproblemGrad A x B_old.toMatrix)
      (isSymm_subproblemGrad hA x B_old.toMatrix)
  have hupper_tendsto :
      Tendsto (fun Z : Matrix.SymmFrobenius κ ↦ ‖L‖ ^ 2 * ‖Z - B_old‖) (𝓝 B_old) (𝓝 0) := by
    have hcont : Continuous (fun Z : Matrix.SymmFrobenius κ ↦ ‖L‖ ^ 2 * ‖Z - B_old‖) :=
      continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))
    simpa using hcont.tendsto B_old
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
    (fun Z ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) fun Z ↦ ?_
  have hrem : subproblemLoss A x Z.toMatrix - subproblemLoss A x B_old.toMatrix -
      inner ℝ G (Z - B_old) = ‖L (Z - B_old)‖ ^ 2 := by
    have ht := subproblemLoss_taylor_symmFrobenius hA x B_old Z
    change subproblemLoss A x Z.toMatrix =
      subproblemLoss A x B_old.toMatrix + inner ℝ G (Z - B_old) + ‖L (Z - B_old)‖ ^ 2 at ht
    linarith
  rw [hrem, Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hZ : Z = B_old
  · subst hZ; simp
  · have hpos : 0 < ‖Z - B_old‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hZ)
    have hle : ‖L (Z - B_old)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖Z - B_old‖ ^ 2 := by
      nlinarith [L.le_opNorm (Z - B_old), norm_nonneg (L (Z - B_old)), norm_nonneg L]
    calc ‖Z - B_old‖⁻¹ * ‖L (Z - B_old)‖ ^ 2
        ≤ ‖Z - B_old‖⁻¹ * (‖L‖ ^ 2 * ‖Z - B_old‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = ‖L‖ ^ 2 * (‖Z - B_old‖⁻¹ * ‖Z - B_old‖) * ‖Z - B_old‖ := by ring
      _ = ‖L‖ ^ 2 * ‖Z - B_old‖ := by rw [inv_mul_cancel₀ hpos.ne', mul_one]

/-- Underlying matrix of the Hilbert-space `gradient` of `Z ↦ subproblemLoss A x Z.toMatrix` at
`B_old` equals `subproblemGrad A x B_old.toMatrix`. -/
theorem gradient_subproblemLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    (x : EuclideanSpace ℝ ι) (B_old : Matrix.SymmFrobenius κ) :
    (∇ (fun Z : Matrix.SymmFrobenius κ ↦ subproblemLoss A x Z.toMatrix) B_old).toMatrix =
      subproblemGrad A x B_old.toMatrix := by
  rw [(hasGradientAt_subproblemLoss hA x B_old).gradient, Matrix.SymmFrobenius.toMatrix_ofIsSymm]

/-- Curvature operator $T(Z) = W^{-1} Z W^{-1}$ of the MMU quadratic majorizer around `B_old`,
where $W = \mathrm{mmuWeight}\ A\ B_{\mathrm{old}}$. -/
def mmuQuadOp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old Z : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (mmuWeight A B_old)⁻¹ * Z * (mmuWeight A B_old)⁻¹

/-- Definitional formula for `mmuQuadOp`. -/
lemma mmuQuadOp_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old Z : Matrix κ κ ℝ) :
    mmuQuadOp A B_old Z = (mmuWeight A B_old)⁻¹ * Z * (mmuWeight A B_old)⁻¹ := rfl

/-- `mmuQuadOp A B_old` maps `0` to `0`. -/
@[simp] lemma mmuQuadOp_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) : mmuQuadOp A B_old 0 = 0 := by
  rw [mmuQuadOp_def, Matrix.mul_zero, Matrix.zero_mul]

/-- Additivity of `mmuQuadOp A B_old` in `Z`. -/
lemma mmuQuadOp_add {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old Z₁ Z₂ : Matrix κ κ ℝ) :
    mmuQuadOp A B_old (Z₁ + Z₂) = mmuQuadOp A B_old Z₁ + mmuQuadOp A B_old Z₂ := by
  simp only [mmuQuadOp_def, Matrix.mul_add, Matrix.add_mul]

/-- Subtraction linearity of `mmuQuadOp A B_old` in `Z`. -/
lemma mmuQuadOp_sub {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old Z₁ Z₂ : Matrix κ κ ℝ) :
    mmuQuadOp A B_old (Z₁ - Z₂) = mmuQuadOp A B_old Z₁ - mmuQuadOp A B_old Z₂ := by
  simp only [mmuQuadOp_def, Matrix.mul_sub, Matrix.sub_mul]

/-- Scalar linearity of `mmuQuadOp A B_old` in `Z`. -/
lemma mmuQuadOp_smul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) (c : ℝ) (Z : Matrix κ κ ℝ) :
    mmuQuadOp A B_old (c • Z) = c • mmuQuadOp A B_old Z := by
  simp only [mmuQuadOp_def, Matrix.mul_smul, Matrix.smul_mul]

/-- `mmuQuadOp A B_old Z` is symmetric whenever `Z` is symmetric. -/
theorem isSymm_mmuQuadOp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    (mmuQuadOp A B_old Z).IsSymm := by
  have hWinv : (mmuWeight A B_old)⁻¹.IsSymm := by
    change ((mmuWeight A B_old)⁻¹)ᵀ = (mmuWeight A B_old)⁻¹
    rw [Matrix.transpose_nonsing_inv, (isSymm_mmuWeight A B_old).eq]
  exact isSymm_sandwich hZ hWinv

/-- Left-inverse identity `mmuQuadOp A B_old (W * Z * W) = Z` when `ι` is nonempty and `A i`,
`B_old` are positive definite. -/
theorem mmuQuadOp_mmuWeight_mul_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) (Z : Matrix κ κ ℝ) :
    mmuQuadOp A B_old (mmuWeight A B_old * Z * mmuWeight A B_old) = Z := by
  let W := mmuWeight A B_old
  let _ : Invertible W := (posDef_mmuWeight hA hB).isUnit.invertible
  change W⁻¹ * (W * Z * W) * W⁻¹ = Z
  calc W⁻¹ * (W * Z * W) * W⁻¹
      = (W⁻¹ * W) * Z * (W * W⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Z := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
        Matrix.mul_one]

/-- Right-inverse identity `W * mmuQuadOp A B_old Z * W = Z` when `ι` is nonempty and `A i`,
`B_old` are positive definite. -/
theorem mmuWeight_mul_mmuQuadOp_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) (Z : Matrix κ κ ℝ) :
    mmuWeight A B_old * mmuQuadOp A B_old Z * mmuWeight A B_old = Z := by
  let W := mmuWeight A B_old
  let _ : Invertible W := (posDef_mmuWeight hA hB).isUnit.invertible
  change W * (W⁻¹ * Z * W⁻¹) * W = Z
  calc W * (W⁻¹ * Z * W⁻¹) * W
      = (W * W⁻¹) * Z * (W⁻¹ * W) := by simp only [Matrix.mul_assoc]
    _ = Z := by rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_one]

private lemma trace_mul_mmuQuadOp_eq_trace_conjTranspose_mul_self
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    let S := CFC.sqrt (mmuWeight A B_old)⁻¹
    (Z * mmuQuadOp A B_old Z).trace = ((S * Z * S)ᴴ * (S * Z * S)).trace := by
  intro S
  have hWinv_nn : 0 ≤ (mmuWeight A B_old)⁻¹ := (posSemidef_mmuWeight A B_old).inv.nonneg
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian
  have hSS : S * S = (mmuWeight A B_old)⁻¹ := CFC.sqrt_mul_sqrt_self (mmuWeight A B_old)⁻¹
  have hSZS_H : (S * Z * S)ᴴ = S * Z * S :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_sandwich hZ hS_symm)).eq
  rw [hSZS_H, mmuQuadOp_def, ← hSS]
  calc (Z * ((S * S) * Z * (S * S))).trace
      = ((Z * (S * S) * Z * S) * S).trace := by simp only [Matrix.mul_assoc]
    _ = (S * (Z * (S * S) * Z * S)).trace := Matrix.trace_mul_comm _ S
    _ = ((S * Z * S) * (S * Z * S)).trace := by simp only [Matrix.mul_assoc]

/-- Positivity of the curvature operator `mmuQuadOp`: for every symmetric matrix `Z`,
`0 ≤ (Z * mmuQuadOp A B_old Z).trace`. -/
theorem trace_mul_mmuQuadOp_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (B_old : Matrix κ κ ℝ) {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    0 ≤ (Z * mmuQuadOp A B_old Z).trace := by
  rw [trace_mul_mmuQuadOp_eq_trace_conjTranspose_mul_self A B_old hZ]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- Strict positivity of `mmuQuadOp` on nonzero symmetric matrices when `ι` is nonempty and `A i`,
`B_old` are positive definite: `0 < (Z * mmuQuadOp A B_old Z).trace` for `Z ≠ 0`. -/
theorem trace_mul_mmuQuadOp_pos_of_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef)
    {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) (hZ_ne : Z ≠ 0) :
    0 < (Z * mmuQuadOp A B_old Z).trace := by
  refine lt_of_le_of_ne (trace_mul_mmuQuadOp_nonneg A B_old hZ) fun h0 ↦ hZ_ne ?_
  rw [trace_mul_mmuQuadOp_eq_trace_conjTranspose_mul_self A B_old hZ] at h0
  let S : Matrix κ κ ℝ := CFC.sqrt (mmuWeight A B_old)⁻¹
  have hSZS : S * Z * S = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0.symm
  have hS_pd : S.PosDef := by
    change (CFC.sqrt (mmuWeight A B_old)⁻¹).PosDef
    rw [CFC.sqrt_eq_rpow]
    exact (posDef_mmuWeight hA hB).inv.rpow_posDef (1 / 2)
  let _ : Invertible S := hS_pd.isUnit.invertible
  calc Z
      = (S⁻¹ * S) * Z * (S * S⁻¹) := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
            Matrix.mul_one]
    _ = S⁻¹ * (S * Z * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hSZS, Matrix.mul_zero, Matrix.zero_mul]

/-- Auxiliary quadratic majorizer
$u_{B_{\mathrm{old}}}(B) = F(B_{\mathrm{old}}) + \langle \nabla F(B_{\mathrm{old}}),
B - B_{\mathrm{old}} \rangle + \langle B - B_{\mathrm{old}}, T(B - B_{\mathrm{old}}) \rangle$
for the single-column squared-loss objective. -/
def mmuAux {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B_old B : Matrix κ κ ℝ) : ℝ :=
  subproblemLoss A x B_old + (subproblemGrad A x B_old * (B - B_old)).trace +
    ((B - B_old) * mmuQuadOp A B_old (B - B_old)).trace

/-- Definitional formula for `mmuAux`. -/
lemma mmuAux_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B_old B : Matrix κ κ ℝ) :
    mmuAux A x B_old B =
      subproblemLoss A x B_old + (subproblemGrad A x B_old * (B - B_old)).trace +
        ((B - B_old) * mmuQuadOp A B_old (B - B_old)).trace := rfl

/-- Tangent-touching property of `mmuAux`: `mmuAux A x B_old B_old = subproblemLoss A x B_old`. -/
@[simp, grind =] lemma mmuAux_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B_old : Matrix κ κ ℝ) :
    mmuAux A x B_old B_old = subproblemLoss A x B_old := by
  simp [mmuAux_def]

/-- Global domination over all symmetric matrices: when `ι` is nonempty and `A i` and `B_old` are
positive definite, `subproblemLoss A x B ≤ mmuAux A x B_old B` holds for every symmetric matrix
`B`. -/
theorem subproblemLoss_le_mmuAux {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB_old : B_old.PosDef)
    (x : EuclideanSpace ℝ ι) {B : Matrix κ κ ℝ} (hB : B.IsSymm) :
    subproblemLoss A x B ≤ mmuAux A x B_old B := by
  rw [subproblemLoss_taylor A x B_old B, mmuAux_def]
  have hZ : (B - B_old).IsSymm := hB.sub (Matrix.isHermitian_iff_isSymm.mp hB_old.isHermitian)
  have hdom := domination_general hA hB_old hZ
  have hquad : mmuQuadOp A B_old (B - B_old) =
      TauCeti.geometricMean (normalMatrix A B_old) B_old⁻¹ * (B - B_old) *
        TauCeti.geometricMean (normalMatrix A B_old) B_old⁻¹ := by
    rw [mmuQuadOp_def, inv_mmuWeight hA hB_old]
  rw [hquad, normalMatrix_def]
  linarith

/-- Hilbert-space domination on `Matrix.SymmFrobenius κ`: for positive definite `B_old.toMatrix`,
`mmuAux` upper-bounds `subproblemLoss` across the entire space `Matrix.SymmFrobenius κ`. -/
theorem subproblemLoss_le_mmuAux_symmFrobenius
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix.SymmFrobenius κ} (hB_old : B_old.toMatrix.PosDef)
    (x : EuclideanSpace ℝ ι) (B : Matrix.SymmFrobenius κ) :
    subproblemLoss A x B.toMatrix ≤ mmuAux A x B_old.toMatrix B.toMatrix :=
  subproblemLoss_le_mmuAux hA hB_old x B.isSymm_toMatrix

/-- On the open cone `{Z : Matrix.SymmFrobenius κ | Z.toMatrix.PosDef}` of positive definite
symmetric matrices, `(B_old, B) ↦ mmuAux A x B_old.toMatrix B.toMatrix` satisfies `IsMajorizerOn`
for `Z ↦ subproblemLoss A x Z.toMatrix`. -/
theorem isMajorizerOn_mmuAux_posDef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) (x : EuclideanSpace ℝ ι) :
    IsMajorizerOn (fun Z : Matrix.SymmFrobenius κ ↦ subproblemLoss A x Z.toMatrix)
      {Z : Matrix.SymmFrobenius κ | Z.toMatrix.PosDef}
      (fun B_old B ↦ mmuAux A x B_old.toMatrix B.toMatrix) :=
  isMajorizerOn_iff.mpr
    ⟨fun _ hB_old B _ ↦ subproblemLoss_le_mmuAux_symmFrobenius hA hB_old x B,
      fun B_old _ ↦ mmuAux_self A x B_old.toMatrix⟩

/-- Stationary-point / inverse-curvature form of the MMU step:
`mmuStep A x B_old = B_old - W * (normalMatrix A B_old - adjointMatrix A x) * W` where
`W = mmuWeight A B_old`. -/
theorem mmuStep_eq_sub_inv_quadOp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) (x : EuclideanSpace ℝ ι) :
    mmuStep A x B_old =
      B_old - mmuWeight A B_old * (normalMatrix A B_old - adjointMatrix A x) * mmuWeight A B_old :=
  by
  rw [Matrix.mul_sub, Matrix.sub_mul, mmuWeight_mul_normalMatrix_mul_mmuWeight hA hB,
    sub_sub_cancel, mmuStep_def]

/-- Evaluating `mmuQuadOp A B_old` at `B_old` recovers `normalMatrix A B_old`. -/
theorem mmuQuadOp_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) :
    mmuQuadOp A B_old B_old = normalMatrix A B_old := by
  have h := mmuQuadOp_mmuWeight_mul_mul hA hB (normalMatrix A B_old)
  rwa [mmuWeight_mul_normalMatrix_mul_mmuWeight hA hB] at h

/-- Evaluating `mmuQuadOp A B_old` at `mmuStep A x B_old` recovers `adjointMatrix A x`. -/
theorem mmuQuadOp_mmuStep {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) (x : EuclideanSpace ℝ ι) :
    mmuQuadOp A B_old (mmuStep A x B_old) = adjointMatrix A x := by
  rw [mmuStep_def]
  exact mmuQuadOp_mmuWeight_mul_mul hA hB (adjointMatrix A x)

/-- Exact completion of the square for `mmuAux` around `mmuStep A x B_old`:
`mmuAux A x B_old B = mmuAux A x B_old (mmuStep A x B_old) +
tr((B - mmuStep A x B_old) * mmuQuadOp A B_old (B - mmuStep A x B_old))`. -/
theorem mmuAux_eq_mmuAux_mmuStep_add {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB_old : B_old.PosDef)
    (x : EuclideanSpace ℝ ι) (B : Matrix κ κ ℝ) :
    mmuAux A x B_old B =
      mmuAux A x B_old (mmuStep A x B_old) +
        ((B - mmuStep A x B_old) * mmuQuadOp A B_old (B - mmuStep A x B_old)).trace := by
  let B_new := mmuStep A x B_old
  let Δ := B - B_new
  let Δ₀ := B_new - B_old
  have hsplit : B - B_old = Δ + Δ₀ := by simp [Δ, Δ₀]
  have hT_Δ₀ : mmuQuadOp A B_old Δ₀ = adjointMatrix A x - normalMatrix A B_old := by
    dsimp only [Δ₀, B_new]
    rw [mmuQuadOp_sub, mmuQuadOp_mmuStep hA hB_old x, mmuQuadOp_self hA hB_old]
  have hstat : subproblemGrad A x B_old + 2 • mmuQuadOp A B_old Δ₀ = 0 := by
    rw [subproblemGrad_def, hT_Δ₀, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
  have hcomm : (Δ * mmuQuadOp A B_old Δ₀).trace = (Δ₀ * mmuQuadOp A B_old Δ).trace := by
    simp only [mmuQuadOp_def]
    calc (Δ * ((mmuWeight A B_old)⁻¹ * Δ₀ * (mmuWeight A B_old)⁻¹)).trace
        = ((Δ * (mmuWeight A B_old)⁻¹) * (Δ₀ * (mmuWeight A B_old)⁻¹)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Δ₀ * (mmuWeight A B_old)⁻¹) * (Δ * (mmuWeight A B_old)⁻¹)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Δ₀ * ((mmuWeight A B_old)⁻¹ * Δ * (mmuWeight A B_old)⁻¹)).trace := by
            simp only [Matrix.mul_assoc]
  have hcross : (Δ * mmuQuadOp A B_old Δ₀).trace + (Δ₀ * mmuQuadOp A B_old Δ).trace =
      ((2 • mmuQuadOp A B_old Δ₀) * Δ).trace := by
    rw [← hcomm, Matrix.smul_mul, Matrix.trace_smul, two_smul, Matrix.trace_mul_comm _ Δ]
  rw [mmuAux_def A x B_old B, mmuAux_def A x B_old B_new, hsplit, Matrix.mul_add, Matrix.trace_add,
    mmuQuadOp_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add]
  have hlin : (subproblemGrad A x B_old * Δ).trace +
      ((Δ * mmuQuadOp A B_old Δ₀).trace + (Δ₀ * mmuQuadOp A B_old Δ).trace) = 0 := by
    rw [hcross, ← Matrix.trace_add, ← Matrix.add_mul, hstat, Matrix.zero_mul, Matrix.trace_zero]
  linarith

/-- For every symmetric matrix `B`, `mmuStep A x B_old` achieves a value of `mmuAux A x B_old` no
greater than `mmuAux A x B_old B`. -/
theorem mmuAux_mmuStep_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB_old : B_old.PosDef)
    (x : EuclideanSpace ℝ ι) {B : Matrix κ κ ℝ} (hB : B.IsSymm) :
    mmuAux A x B_old (mmuStep A x B_old) ≤ mmuAux A x B_old B := by
  rw [mmuAux_eq_mmuAux_mmuStep_add hA hB_old x B]
  have hA_symm : ∀ i, (A i).IsSymm := fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian
  linarith [trace_mul_mmuQuadOp_nonneg A B_old (hB.sub (isSymm_mmuStep hA_symm x B_old))]

/-- `mmuStep A x B_old` globally minimizes `mmuAux A x B_old` over the set of all symmetric
matrices `{B : Matrix κ κ ℝ | B.IsSymm}`. -/
theorem isMinOn_mmuAux_symm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB_old : B_old.PosDef) (x : EuclideanSpace ℝ ι) :
    IsMinOn (mmuAux A x B_old) {B : Matrix κ κ ℝ | B.IsSymm} (mmuStep A x B_old) :=
  fun _ hB ↦ mmuAux_mmuStep_le hA hB_old x hB

/-- Bundled `Matrix.SymmFrobenius κ` form of global minimization: `mmuStep A x B_old` minimizes
`Z ↦ mmuAux A x B_old Z.toMatrix` across `Set.univ : Set (Matrix.SymmFrobenius κ)`. -/
theorem isMinOn_mmuAux_symmFrobenius_univ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB_old : B_old.PosDef) (x : EuclideanSpace ℝ ι) :
    IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦ mmuAux A x B_old Z.toMatrix) Set.univ
      (Matrix.SymmFrobenius.ofIsSymm (mmuStep A x B_old)
        (isSymm_mmuStep (fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian) x B_old)) :=
  fun Z _ ↦ mmuAux_mmuStep_le hA hB_old x Z.isSymm_toMatrix

/-- Strict global minimization of `mmuAux A x B_old` over symmetric matrices: for every symmetric
`B ≠ mmuStep A x B_old`, `mmuAux A x B_old (mmuStep A x B_old) < mmuAux A x B_old B`. -/
theorem mmuAux_mmuStep_lt_of_ne {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB_old : B_old.PosDef)
    (x : EuclideanSpace ℝ ι) {B : Matrix κ κ ℝ} (hB : B.IsSymm) (hne : B ≠ mmuStep A x B_old) :
    mmuAux A x B_old (mmuStep A x B_old) < mmuAux A x B_old B := by
  rw [mmuAux_eq_mmuAux_mmuStep_add hA hB_old x B]
  have hA_symm : ∀ i, (A i).IsSymm := fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian
  have hdiff_symm : (B - mmuStep A x B_old).IsSymm := hB.sub (isSymm_mmuStep hA_symm x B_old)
  linarith [trace_mul_mmuQuadOp_pos_of_ne_zero hA hB_old hdiff_symm (sub_ne_zero.mpr hne)]

/-! ### 3. Trajectory Monotonicity, Sharp `PosDef` Characterization, and Boundary Counterexample -/

/-- Full single-step MM chain of inequalities for `mmuStep`:
`subproblemLoss A x (mmuStep A x B_old) ≤ mmuAux A x B_old (mmuStep A x B_old) ≤
mmuAux A x B_old B_old = subproblemLoss A x B_old`. -/
theorem mm_chain_mmuStep {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) (x : EuclideanSpace ℝ ι) :
    subproblemLoss A x (mmuStep A x B_old) ≤ mmuAux A x B_old (mmuStep A x B_old) ∧
      mmuAux A x B_old (mmuStep A x B_old) ≤ mmuAux A x B_old B_old ∧
      mmuAux A x B_old B_old = subproblemLoss A x B_old := by
  have hA_symm : ∀ i, (A i).IsSymm := fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian
  have hB_symm : B_old.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  exact ⟨subproblemLoss_le_mmuAux hA hB x (isSymm_mmuStep hA_symm x B_old),
    mmuAux_mmuStep_le hA hB x hB_symm, mmuAux_self A x B_old⟩

/-- Single-step objective monotonicity of `mmuStep`: when `ι` is nonempty and `A i` and `B_old` are
positive definite, `subproblemLoss A x (mmuStep A x B_old) ≤ subproblemLoss A x B_old` for every
`x : EuclideanSpace ℝ ι`. -/
theorem subproblemLoss_mmuStep_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) (x : EuclideanSpace ℝ ι) :
    subproblemLoss A x (mmuStep A x B_old) ≤ subproblemLoss A x B_old := by
  obtain ⟨h1, h2, h3⟩ := mm_chain_mmuStep hA hB x
  exact h1.trans (h2.trans_eq h3)

/-- Strict single-step objective decrease whenever `mmuStep A x B_old ≠ B_old`. -/
theorem subproblemLoss_mmuStep_lt_of_ne {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) (x : EuclideanSpace ℝ ι)
    (hne : mmuStep A x B_old ≠ B_old) :
    subproblemLoss A x (mmuStep A x B_old) < subproblemLoss A x B_old := by
  have hA_symm : ∀ i, (A i).IsSymm := fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian
  have hB_symm : B_old.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  exact (subproblemLoss_le_mmuAux hA hB x (isSymm_mmuStep hA_symm x B_old)).trans_lt
    ((mmuAux_mmuStep_lt_of_ne hA hB x hB_symm hne.symm).trans_eq (mmuAux_self A x B_old))

/-- Combined single-step PSD preservation and objective decrease for every entrywise nonnegative
vector `x : EuclideanSpace ℝ ι`. -/
theorem posSemidef_and_subproblemLoss_mmuStep_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) :
    (mmuStep A x B_old).PosSemidef ∧
      subproblemLoss A x (mmuStep A x B_old) ≤ subproblemLoss A x B_old :=
  ⟨posSemidef_mmuStep (fun i ↦ (hA i).posSemidef) hx B_old, subproblemLoss_mmuStep_le hA hB x⟩

/-- Positive-definite preservation of `mmuStep`: when every `A i` and `B_old` is positive definite
and `x` is a nonzero vector with nonnegative coordinates, `mmuStep A x B_old` is positive
definite. -/
theorem posDef_mmuStep {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) (hx_ne : x ≠ 0) :
    (mmuStep A x B_old).PosDef := by
  have : Nonempty ι := nonempty_of_ne_zero hx_ne
  let W := mmuWeight A B_old
  have hW : W.PosDef := posDef_mmuWeight hA hB
  simpa only [mmuStep_def, W, hW.isHermitian.eq] using
    (posDef_adjointMatrix hA hx hx_ne).conjTranspose_mul_mul_same hW.mulVec_injective

/-- Sharp characterization of positive definiteness of `mmuStep A x B_old` when `κ` is nonempty:
for positive definite `A i` and `B_old` and nonnegative `x`, `(mmuStep A x B_old).PosDef` holds if
and only if `x ≠ 0`. -/
theorem posDef_mmuStep_iff_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B_old : Matrix κ κ ℝ} (hB : B_old.PosDef) {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) :
    (mmuStep A x B_old).PosDef ↔ x ≠ 0 := by
  refine ⟨fun hpd hx0 ↦ ?_, posDef_mmuStep hA hB hx⟩
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  rw [hx0, mmuStep_zero] at hpd
  exact (lt_irrefl (0 : ℝ)) (hpd.diag_pos (i := k₀))

/-- Concrete family of two non-commuting `2 × 2` positive definite real matrices
$A_0 = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ and
$A_1 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ witnessing the `x = 0` boundary behavior of
`mmuStep`. -/
def errataA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then 2 else if p = 1 ∧ q = 1 then 1 else 0
  | 1 => Matrix.of fun p q ↦ if p = q then 2 else 1

/-- Definitional formula for `errataA 0`. -/
lemma errataA_zero_def :
    errataA 0 =
      Matrix.of fun p q : Fin 2 ↦ if p = 0 ∧ q = 0 then 2 else if p = 1 ∧ q = 1 then 1 else 0 :=
  rfl

/-- Definitional formula for `errataA 1`. -/
lemma errataA_one_def : errataA 1 = Matrix.of fun p q : Fin 2 ↦ if p = q then 2 else 1 := rfl

/-- Concrete `2 × 2` non-scalar positive definite initial matrix
$B_{\mathrm{old}} = \begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def errataB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then 3 else if p = 1 ∧ q = 1 then 2 else 1

/-- Definitional formula for `errataB`. -/
lemma errataB_def :
    errataB = Matrix.of fun p q : Fin 2 ↦
      if p = 0 ∧ q = 0 then 3 else if p = 1 ∧ q = 1 then 2 else 1 := rfl

private lemma sum_sq_pos_of_ne_zero_fin_two {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 := by
  have hor : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hall
    exact hv (funext fun k ↦ by fin_cases k; exacts [hall.1, hall.2])
  rcases hor with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  · linarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1]

/-- Both matrices `errataA 0` and `errataA 1` are positive definite. -/
theorem posDef_errataA : ∀ i : Fin 2, (errataA i).PosDef := by
  intro i
  fin_cases i
  · change (errataA 0).PosDef
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext p q; fin_cases p <;> fin_cases q <;> simp [errataA_zero_def]
    · have hpos := sum_sq_pos_of_ne_zero_fin_two hv
      have hq : star v ⬝ᵥ (errataA 0 *ᵥ v) = 2 * v 0 ^ 2 + v 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, errataA_zero_def,
          Matrix.of_apply]
        norm_num; ring
      rw [hq]; nlinarith [sq_nonneg (v 0)]
  · change (errataA 1).PosDef
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext p q; fin_cases p <;> fin_cases q <;> simp [errataA_one_def]
    · have hpos := sum_sq_pos_of_ne_zero_fin_two hv
      have hq : star v ⬝ᵥ (errataA 1 *ᵥ v) = v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, errataA_one_def,
          Matrix.of_apply]
        norm_num; ring
      rw [hq]; nlinarith [sq_nonneg (v 0 + v 1)]

/-- The initial matrix `errataB` is positive definite. -/
theorem posDef_errataB : errataB.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext p q; fin_cases p <;> fin_cases q <;> simp [errataB_def]
  · have hpos := sum_sq_pos_of_ne_zero_fin_two hv
    have hq : star v ⬝ᵥ (errataB *ᵥ v) = 2 * v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, errataB_def,
        Matrix.of_apply]
      norm_num; ring
    rw [hq]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]

/-- `errataA 0` and `errataA 1` do not commute (`(errataA 0 * errataA 1) 0 1 = 2 ≠ 1 =
(errataA 1 * errataA 0) 0 1`). -/
theorem not_commute_errataA : ¬ Commute (errataA 0) (errataA 1) := by
  intro hcomm
  have h01 : (errataA 0 * errataA 1) 0 1 = (errataA 1 * errataA 0) 0 1 :=
    congrFun (congrFun hcomm.eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, errataA_zero_def, errataA_one_def,
    Matrix.of_apply] at h01
  norm_num at h01

/-- Concrete non-commutative `2 × 2` positive definite counterexample at `x = 0 ∈ ℝ₊^2`:
`errataA 0`, `errataA 1`, and `errataB` are positive definite with `¬ Commute (errataA 0)
(errataA 1)` and `x = 0` is entrywise nonnegative, yet `mmuStep errataA 0 errataB` is not positive
definite. -/
theorem not_posDef_mmuStep_zero_fin_two :
    (∀ i, (errataA i).PosDef) ∧ errataB.PosDef ∧ ¬ Commute (errataA 0) (errataA 1) ∧
      (∀ i : Fin 2, 0 ≤ (0 : EuclideanSpace ℝ (Fin 2)).ofLp i) ∧
      ¬ (mmuStep errataA (0 : EuclideanSpace ℝ (Fin 2)) errataB).PosDef :=
  ⟨posDef_errataA, posDef_errataB, not_commute_errataA, fun _ ↦ le_rfl,
    fun hpd ↦ (posDef_mmuStep_iff_ne_zero posDef_errataA posDef_errataB (fun _ ↦ le_rfl)).mp hpd
      rfl⟩

/-- When every `A i` and `B₀` is positive definite and `x` is a nonzero vector with nonnegative
coordinates, every iterate `mmuIter A x B₀ t` is positive definite. -/
theorem posDef_mmuIter {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B₀ : Matrix κ κ ℝ} (hB₀ : B₀.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) (hx_ne : x ≠ 0) (t : ℕ) :
    (mmuIter A x B₀ t).PosDef := by
  induction t with
  | zero => exact hB₀
  | succ t ih => rw [mmuIter_succ]; exact posDef_mmuStep hA ih hx hx_ne

private def mmuStepSymm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    (x : EuclideanSpace ℝ ι) (Z : Matrix.SymmFrobenius κ) : Matrix.SymmFrobenius κ :=
  Matrix.SymmFrobenius.ofIsSymm (mmuStep A x Z.toMatrix) (isSymm_mmuStep hA x Z.toMatrix)

private lemma toMatrix_iterate_mmuStepSymm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    (x : EuclideanSpace ℝ ι) (B₀ : Matrix.SymmFrobenius κ) (t : ℕ) :
    ((mmuStepSymm hA x)^[t] B₀).toMatrix = mmuIter A x B₀.toMatrix t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', mmuIter_succ, mmuStepSymm,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, ih]

/-- Objective values `t ↦ subproblemLoss A x (mmuIter A x B₀ t)` are nonincreasing (`Antitone`)
when `A i` and `B₀` are positive definite and `x` is a nonzero vector with nonnegative
coordinates. -/
theorem antitone_subproblemLoss_mmuIter {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B₀ : Matrix κ κ ℝ} (hB₀ : B₀.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) (hx_ne : x ≠ 0) :
    Antitone (fun t : ℕ ↦ subproblemLoss A x (mmuIter A x B₀ t)) := by
  have : Nonempty ι := nonempty_of_ne_zero hx_ne
  have hA_symm : ∀ i, (A i).IsSymm := fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian
  let B₀S : Matrix.SymmFrobenius κ :=
    Matrix.SymmFrobenius.ofIsSymm B₀ (Matrix.isHermitian_iff_isSymm.mp hB₀.isHermitian)
  have hanti := (isMajorizerOn_mmuAux_posDef hA x).antitone_iterate_of_isMinOn
    (step := mmuStepSymm hA_symm x) (fun _ hZ ↦ posDef_mmuStep hA hZ hx hx_ne)
    (fun _ hZ B _ ↦ mmuAux_mmuStep_le hA hZ x B.isSymm_toMatrix) (x₀ := B₀S) hB₀
  simpa only [B₀S, toMatrix_iterate_mmuStepSymm hA_symm x B₀S,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hanti

/-- Repaired trajectory theorem for the single-column MMU algorithm: when every `A i` and `B₀` is
positive definite and `x` is a nonzero vector with nonnegative coordinates, all iterates remain
positive definite and the squared-loss objective sequence is nonincreasing. -/
theorem mmuIter_posDef_and_antitone_subproblemLoss
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B₀ : Matrix κ κ ℝ} (hB₀ : B₀.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) (hx_ne : x ≠ 0) :
    (∀ t : ℕ, (mmuIter A x B₀ t).PosDef) ∧
      Antitone (fun t : ℕ ↦ subproblemLoss A x (mmuIter A x B₀ t)) :=
  ⟨posDef_mmuIter hA hB₀ hx hx_ne, antitone_subproblemLoss_mmuIter hA hB₀ hx hx_ne⟩

/-- Convergence of the objective value sequence `subproblemLoss A x (mmuIter A x B₀ t)` to a
nonnegative limit `L ≥ 0`. -/
theorem exists_tendsto_subproblemLoss_mmuIter
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B₀ : Matrix κ κ ℝ} (hB₀ : B₀.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) (hx_ne : x ≠ 0) :
    ∃ L ≥ 0, Tendsto (fun t : ℕ ↦ subproblemLoss A x (mmuIter A x B₀ t)) atTop (𝓝 L) := by
  have : Nonempty ι := nonempty_of_ne_zero hx_ne
  have hA_symm : ∀ i, (A i).IsSymm := fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian
  let B₀S : Matrix.SymmFrobenius κ :=
    Matrix.SymmFrobenius.ofIsSymm B₀ (Matrix.isHermitian_iff_isSymm.mp hB₀.isHermitian)
  have hconv := (isMajorizerOn_mmuAux_posDef hA x).exists_tendsto_iterate_of_nonneg
    (step := mmuStepSymm hA_symm x) (fun _ hZ ↦ posDef_mmuStep hA hZ hx hx_ne)
    (fun _ hZ B _ ↦ mmuAux_mmuStep_le hA hZ x B.isSymm_toMatrix)
    (fun Z _ ↦ subproblemLoss_nonneg A x Z.toMatrix) (x₀ := B₀S) hB₀
  simpa only [B₀S, toMatrix_iterate_mmuStepSymm hA_symm x B₀S,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hconv

/-- Trajectory corollary for strictly positive vectors `x` (`∀ i, 0 < x.ofLp i`) on nonempty `ι`:
all iterates `mmuIter A x B₀ t` remain positive definite and `subproblemLoss` is nonincreasing. -/
theorem mmuIter_posDef_and_antitone_of_pos
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B₀ : Matrix κ κ ℝ} (hB₀ : B₀.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x.ofLp i) :
    (∀ t : ℕ, (mmuIter A x B₀ t).PosDef) ∧
      Antitone (fun t : ℕ ↦ subproblemLoss A x (mmuIter A x B₀ t)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact mmuIter_posDef_and_antitone_subproblemLoss hA hB₀ (fun i ↦ (hx i).le)
    fun h0 ↦ (hx i₀).ne' (by simp [h0])

/-- Unconditional trajectory PSD preservation and objective monotonicity for all nonnegative vectors
`x` (`∀ i, 0 ≤ x.ofLp i`, including `x = 0`): every iterate `mmuIter A x B₀ t` is positive
semidefinite and `t ↦ subproblemLoss A x (mmuIter A x B₀ t)` is nonincreasing. -/
theorem mmuIter_posSemidef_and_antitone_of_nonneg
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {B₀ : Matrix κ κ ℝ} (hB₀ : B₀.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x.ofLp i) :
    (∀ t : ℕ, (mmuIter A x B₀ t).PosSemidef) ∧
      Antitone (fun t : ℕ ↦ subproblemLoss A x (mmuIter A x B₀ t)) := by
  rcases eq_or_ne x 0 with rfl | hx_ne
  · refine ⟨fun t ↦ ?_, antitone_nat_of_succ_le fun t ↦ ?_⟩
    · cases t with
      | zero => exact hB₀.posSemidef
      | succ t => rw [mmuIter_zero_vec_succ]; exact Matrix.PosSemidef.zero
    · rw [mmuIter_zero_vec_succ]
      have hloss0 : subproblemLoss A 0 (0 : Matrix κ κ ℝ) = 0 := by simp [subproblemLoss_def]
      rw [hloss0]
      exact subproblemLoss_nonneg A 0 _
  · obtain ⟨hpd, hanti⟩ := mmuIter_posDef_and_antitone_subproblemLoss hA hB₀ hx hx_ne
    exact ⟨fun t ↦ (hpd t).posSemidef, hanti⟩

/-! ### 4. Alternating MMU Updates for Full PSD Factorization -/

/-- Row `i` of `X : Matrix m n ℝ` packaged as a vector in `EuclideanSpace ℝ n`. -/
def rowVec {m n : Type*} (X : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun j ↦ X i j

/-- Definitional formula for `rowVec`. -/
lemma rowVec_def {m n : Type*} (X : Matrix m n ℝ) (i : m) :
    rowVec X i = WithLp.toLp 2 fun j ↦ X i j := rfl

/-- Coordinate `j` of `rowVec X i` equals `X i j`. -/
@[simp, grind =] lemma rowVec_apply {m n : Type*} (X : Matrix m n ℝ) (i : m) (j : n) :
    (rowVec X i).ofLp j = X i j := rfl

/-- Column `j` of `X : Matrix m n ℝ` packaged as a vector in `EuclideanSpace ℝ m`. -/
def colVec {m n : Type*} (X : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 fun i ↦ X i j

/-- Definitional formula for `colVec`. -/
lemma colVec_def {m n : Type*} (X : Matrix m n ℝ) (j : n) :
    colVec X j = WithLp.toLp 2 fun i ↦ X i j := rfl

/-- Coordinate `i` of `colVec X j` equals `X i j`. -/
@[simp, grind =] lemma colVec_apply {m n : Type*} (X : Matrix m n ℝ) (j : n) (i : m) :
    (colVec X j).ofLp i = X i j := rfl

/-- Row `j` of `Xᵀ` equals column `j` of `X`. -/
@[simp] theorem rowVec_transpose {m n : Type*} (X : Matrix m n ℝ) (j : n) :
    rowVec Xᵀ j = colVec X j := rfl

/-- Column `i` of `Xᵀ` equals row `i` of `X`. -/
@[simp] theorem colVec_transpose {m n : Type*} (X : Matrix m n ℝ) (i : m) :
    colVec Xᵀ i = rowVec X i := rfl

/-- `rowVec X i` is nonzero if and only if row `i` of `X` has a nonzero entry. -/
theorem rowVec_ne_zero_iff {m n : Type*} {X : Matrix m n ℝ} {i : m} :
    rowVec X i ≠ 0 ↔ ∃ j, X i j ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ h0 ↦ hj (by simpa using congrFun (congrArg WithLp.ofLp h0) j)⟩
  by_contra! hall
  exact h (PiLp.ext hall)

/-- `colVec X j` is nonzero if and only if column `j` of `X` has a nonzero entry. -/
theorem colVec_ne_zero_iff {m n : Type*} {X : Matrix m n ℝ} {j : n} :
    colVec X j ≠ 0 ↔ ∃ i, X i j ≠ 0 :=
  rowVec_ne_zero_iff (X := Xᵀ) (i := j)

/-- Separable column decomposition of `psdFactorizationLoss` in terms of `colVec`. -/
theorem psdFactorizationLoss_eq_sum_subproblemLoss_col
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    psdFactorizationLoss X A B = ∑ j, subproblemLoss A (colVec X j) (B j) :=
  psdFactorizationLoss_eq_sum_col X A B

/-- Separable row decomposition of `psdFactorizationLoss` in terms of `rowVec`. -/
theorem psdFactorizationLoss_eq_sum_subproblemLoss_row
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    psdFactorizationLoss X A B = ∑ i, subproblemLoss B (rowVec X i) (A i) :=
  psdFactorizationLoss_eq_sum_row X A B

/-- Parallel MMU update of all row factors `A i` given fixed column factors `B` and data matrix
`X`. -/
def mmuUpdateA {m n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (B : n → Matrix κ κ ℝ) (A : m → Matrix κ κ ℝ) : m → Matrix κ κ ℝ :=
  fun i ↦ mmuStep B (rowVec X i) (A i)

/-- Definitional formula for `mmuUpdateA`. -/
lemma mmuUpdateA_def {m n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (B : n → Matrix κ κ ℝ) (A : m → Matrix κ κ ℝ) :
    mmuUpdateA X B A = fun i ↦ mmuStep B (rowVec X i) (A i) := rfl

/-- Evaluation of `mmuUpdateA` at row index `i`. -/
@[simp, grind =] lemma mmuUpdateA_apply {m n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (B : n → Matrix κ κ ℝ) (A : m → Matrix κ κ ℝ) (i : m) :
    mmuUpdateA X B A i = mmuStep B (rowVec X i) (A i) := rfl

/-- Parallel MMU update of all column factors `B j` given fixed row factors `A` and data matrix
`X`. -/
def mmuUpdateB {m n κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) : n → Matrix κ κ ℝ :=
  fun j ↦ mmuStep A (colVec X j) (B j)

/-- Definitional formula for `mmuUpdateB`. -/
lemma mmuUpdateB_def {m n κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    mmuUpdateB X A B = fun j ↦ mmuStep A (colVec X j) (B j) := rfl

/-- Evaluation of `mmuUpdateB` at column index `j`. -/
@[simp, grind =] lemma mmuUpdateB_apply {m n κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) (j : n) :
    mmuUpdateB X A B j = mmuStep A (colVec X j) (B j) := rfl

/-- Transpose duality between `mmuUpdateA` and `mmuUpdateB`: updating `A` for `X` coincides with
updating `B` for `Xᵀ`. -/
theorem mmuUpdateA_eq_mmuUpdateB_transpose {m n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (B : n → Matrix κ κ ℝ) (A : m → Matrix κ κ ℝ) :
    mmuUpdateA X B A = mmuUpdateB Xᵀ B A := rfl

/-- Symmetric transpose duality: updating `B` for `X` coincides with updating `A` for `Xᵀ`. -/
theorem mmuUpdateB_eq_mmuUpdateA_transpose {m n κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    mmuUpdateB X A B = mmuUpdateA Xᵀ A B := rfl

/-- One full Gauss–Seidel alternating MMU iteration `(A, B) ↦ (A_new, B_new)` updating `A` via
`mmuUpdateA X B A` and then updating `B` via `mmuUpdateB X A_new B`. -/
def mmuAltStep {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (AB : (m → Matrix κ κ ℝ) × (n → Matrix κ κ ℝ)) :
    (m → Matrix κ κ ℝ) × (n → Matrix κ κ ℝ) :=
  let A_new := mmuUpdateA X AB.2 AB.1
  (A_new, mmuUpdateB X A_new AB.2)

/-- Definitional formula for `mmuAltStep`. -/
lemma mmuAltStep_def {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (AB : (m → Matrix κ κ ℝ) × (n → Matrix κ κ ℝ)) :
    mmuAltStep X AB =
      (mmuUpdateA X AB.2 AB.1, mmuUpdateB X (mmuUpdateA X AB.2 AB.1) AB.2) := rfl

/-- First component of `mmuAltStep X AB`. -/
@[simp, grind =] lemma mmuAltStep_fst {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    [DecidableEq κ] (X : Matrix m n ℝ) (AB : (m → Matrix κ κ ℝ) × (n → Matrix κ κ ℝ)) :
    (mmuAltStep X AB).1 = mmuUpdateA X AB.2 AB.1 := rfl

/-- Second component of `mmuAltStep X AB`. -/
@[simp, grind =] lemma mmuAltStep_snd {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    [DecidableEq κ] (X : Matrix m n ℝ) (AB : (m → Matrix κ κ ℝ) × (n → Matrix κ κ ℝ)) :
    (mmuAltStep X AB).2 = mmuUpdateB X (mmuUpdateA X AB.2 AB.1) AB.2 := rfl

/-- Fixed-point characterization of `mmuAltStep`: `(A, B)` is a fixed point of `mmuAltStep X` if
and only if `A` is fixed by `mmuUpdateA X B` and `B` is fixed by `mmuUpdateB X A`. -/
theorem mmuAltStep_eq_self_iff {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ} :
    mmuAltStep X (A, B) = (A, B) ↔ mmuUpdateA X B A = A ∧ mmuUpdateB X A B = B := by
  rw [mmuAltStep_def, Prod.mk.injEq]
  exact ⟨fun ⟨hA, hB⟩ ↦ ⟨hA, hA ▸ hB⟩, fun ⟨hA, hB⟩ ↦ ⟨hA, hA.symm ▸ hB⟩⟩

/-- Trajectory `(mmuAltStep X)^[t] (A₀, B₀)` of alternating MMU factor pairs starting from
`(A₀, B₀)`. -/
def mmuAltIter {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (A₀ : m → Matrix κ κ ℝ) (B₀ : n → Matrix κ κ ℝ) (t : ℕ) :
    (m → Matrix κ κ ℝ) × (n → Matrix κ κ ℝ) :=
  (mmuAltStep X)^[t] (A₀, B₀)

/-- Definitional formula for `mmuAltIter`. -/
lemma mmuAltIter_def {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (A₀ : m → Matrix κ κ ℝ) (B₀ : n → Matrix κ κ ℝ) (t : ℕ) :
    mmuAltIter X A₀ B₀ t = (mmuAltStep X)^[t] (A₀, B₀) := rfl

/-- Initial alternating iterate `mmuAltIter X A₀ B₀ 0 = (A₀, B₀)`. -/
@[simp, grind =] lemma mmuAltIter_zero {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    [DecidableEq κ] (X : Matrix m n ℝ) (A₀ : m → Matrix κ κ ℝ) (B₀ : n → Matrix κ κ ℝ) :
    mmuAltIter X A₀ B₀ 0 = (A₀, B₀) := rfl

/-- One-step recurrence `mmuAltIter X A₀ B₀ (t + 1) = mmuAltStep X (mmuAltIter X A₀ B₀ t)`. -/
theorem mmuAltIter_succ {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (A₀ : m → Matrix κ κ ℝ) (B₀ : n → Matrix κ κ ℝ) (t : ℕ) :
    mmuAltIter X A₀ B₀ (t + 1) = mmuAltStep X (mmuAltIter X A₀ B₀ t) :=
  Function.iterate_succ_apply' (mmuAltStep X) t (A₀, B₀)

/-- Half-step objective monotonicity for `mmuUpdateB`: when `m` is nonempty and every `A i` and
`B j` is positive definite, updating `B` does not increase `psdFactorizationLoss`. -/
theorem psdFactorizationLoss_mmuUpdateB_le {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    [DecidableEq κ] [Nonempty m] (X : Matrix m n ℝ)
    {A : m → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B : n → Matrix κ κ ℝ} (hB : ∀ j, (B j).PosDef) :
    psdFactorizationLoss X A (mmuUpdateB X A B) ≤ psdFactorizationLoss X A B := by
  rw [psdFactorizationLoss_eq_sum_subproblemLoss_col,
    psdFactorizationLoss_eq_sum_subproblemLoss_col]
  exact Finset.sum_le_sum fun j _ ↦ subproblemLoss_mmuStep_le hA (hB j) (colVec X j)

/-- Half-step objective monotonicity for `mmuUpdateA`: when `n` is nonempty and every `A i` and
`B j` is positive definite, updating `A` does not increase `psdFactorizationLoss`. -/
theorem psdFactorizationLoss_mmuUpdateA_le {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    [DecidableEq κ] [Nonempty n] (X : Matrix m n ℝ)
    {A : m → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B : n → Matrix κ κ ℝ} (hB : ∀ j, (B j).PosDef) :
    psdFactorizationLoss X (mmuUpdateA X B A) B ≤ psdFactorizationLoss X A B := by
  rw [← psdFactorizationLoss_transpose X (mmuUpdateA X B A) B,
    ← psdFactorizationLoss_transpose X A B, mmuUpdateA_eq_mmuUpdateB_transpose]
  exact psdFactorizationLoss_mmuUpdateB_le Xᵀ hB hA

/-- Strict half-step decrease for `mmuUpdateB` whenever `mmuUpdateB X A B ≠ B`. -/
theorem psdFactorizationLoss_mmuUpdateB_lt_of_ne
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] [Nonempty m]
    (X : Matrix m n ℝ) {A : m → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B : n → Matrix κ κ ℝ} (hB : ∀ j, (B j).PosDef) (hne : mmuUpdateB X A B ≠ B) :
    psdFactorizationLoss X A (mmuUpdateB X A B) < psdFactorizationLoss X A B := by
  have hex : ∃ j₀, mmuUpdateB X A B j₀ ≠ B j₀ := by
    by_contra! hall; exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  rw [psdFactorizationLoss_eq_sum_subproblemLoss_col,
    psdFactorizationLoss_eq_sum_subproblemLoss_col]
  exact Finset.sum_lt_sum (fun j _ ↦ subproblemLoss_mmuStep_le hA (hB j) (colVec X j))
    ⟨j₀, Finset.mem_univ j₀, subproblemLoss_mmuStep_lt_of_ne hA (hB j₀) (colVec X j₀) hj₀⟩

/-- Strict half-step decrease for `mmuUpdateA` whenever `mmuUpdateA X B A ≠ A`. -/
theorem psdFactorizationLoss_mmuUpdateA_lt_of_ne
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] [Nonempty n]
    (X : Matrix m n ℝ) {A : m → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B : n → Matrix κ κ ℝ} (hB : ∀ j, (B j).PosDef) (hne : mmuUpdateA X B A ≠ A) :
    psdFactorizationLoss X (mmuUpdateA X B A) B < psdFactorizationLoss X A B := by
  rw [← psdFactorizationLoss_transpose X (mmuUpdateA X B A) B,
    ← psdFactorizationLoss_transpose X A B, mmuUpdateA_eq_mmuUpdateB_transpose]
  exact psdFactorizationLoss_mmuUpdateB_lt_of_ne Xᵀ hB hA hne

/-- Positive-semidefinite preservation of `mmuUpdateB` when `X` is entrywise nonnegative and every
`A i` is positive semidefinite. -/
theorem posSemidef_mmuUpdateB {m n κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X)
    {A : m → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosSemidef) (B : n → Matrix κ κ ℝ) (j : n) :
    (mmuUpdateB X A B j).PosSemidef :=
  posSemidef_mmuStep hA (fun i ↦ isEntrywiseNonneg_iff.mp hX i j) (B j)

/-- Positive-semidefinite preservation of `mmuUpdateA` when `X` is entrywise nonnegative and every
`B j` is positive semidefinite. -/
theorem posSemidef_mmuUpdateA {m n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X)
    {B : n → Matrix κ κ ℝ} (hB : ∀ j, (B j).PosSemidef) (A : m → Matrix κ κ ℝ) (i : m) :
    (mmuUpdateA X B A i).PosSemidef :=
  posSemidef_mmuUpdateB (isEntrywiseNonneg_transpose.mpr hX) hB A i

/-- Positive-definite preservation of `mmuUpdateB` when `X` is entrywise nonnegative with no zero
columns and every `A i` and `B j` is positive definite. -/
theorem posDef_mmuUpdateB {m n κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hcol : ∀ j, ∃ i, X i j ≠ 0)
    {A : m → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B : n → Matrix κ κ ℝ} (hB : ∀ j, (B j).PosDef) (j : n) :
    (mmuUpdateB X A B j).PosDef :=
  posDef_mmuStep hA (hB j) (fun i ↦ isEntrywiseNonneg_iff.mp hX i j)
    (colVec_ne_zero_iff.mpr (hcol j))

/-- Positive-definite preservation of `mmuUpdateA` when `X` is entrywise nonnegative with no zero
rows and every `A i` and `B j` is positive definite. -/
theorem posDef_mmuUpdateA {m n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hrow : ∀ i, ∃ j, X i j ≠ 0)
    {A : m → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B : n → Matrix κ κ ℝ} (hB : ∀ j, (B j).PosDef) (i : m) :
    (mmuUpdateA X B A i).PosDef :=
  posDef_mmuUpdateB (isEntrywiseNonneg_transpose.mpr hX) hrow hB hA i

/-- Single-iteration objective decrease for `mmuAltStep`. -/
theorem psdFactorizationLoss_mmuAltStep_le {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    [DecidableEq κ] {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hrow : ∀ i, ∃ j, X i j ≠ 0)
    {A : m → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B : n → Matrix κ κ ℝ} (hB : ∀ j, (B j).PosDef) :
    psdFactorizationLoss X (mmuAltStep X (A, B)).1 (mmuAltStep X (A, B)).2 ≤
      psdFactorizationLoss X A B := by
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [psdFactorizationLoss_def]
  · have : Nonempty m := hm
    obtain ⟨i₀⟩ := hm
    obtain ⟨j₀, _⟩ := hrow i₀
    have : Nonempty n := ⟨j₀⟩
    have hA_new : ∀ i, (mmuUpdateA X B A i).PosDef := posDef_mmuUpdateA hX hrow hA hB
    exact (psdFactorizationLoss_mmuUpdateB_le X hA_new hB).trans
      (psdFactorizationLoss_mmuUpdateA_le X hA hB)

/-- Strict objective decrease of `mmuAltStep` whenever `(A, B)` is not a fixed point of
`mmuAltStep X` (under entrywise nonnegativity and nonzero rows and columns). -/
theorem psdFactorizationLoss_mmuAltStep_lt_of_ne
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X)
    (hrow : ∀ i, ∃ j, X i j ≠ 0) (hcol : ∀ j, ∃ i, X i j ≠ 0)
    {A : m → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {B : n → Matrix κ κ ℝ} (hB : ∀ j, (B j).PosDef) (hne : mmuAltStep X (A, B) ≠ (A, B)) :
    psdFactorizationLoss X (mmuAltStep X (A, B)).1 (mmuAltStep X (A, B)).2 <
      psdFactorizationLoss X A B := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exfalso
    rcases isEmpty_or_nonempty n with hn | hn
    · exact hne (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    · obtain ⟨j₀⟩ := hn
      obtain ⟨i₀, _⟩ := hcol j₀
      exact isEmptyElim i₀
  · have : Nonempty m := hm
    obtain ⟨i₀⟩ := hm
    obtain ⟨j₀, _⟩ := hrow i₀
    have : Nonempty n := ⟨j₀⟩
    have hA_new : ∀ i, (mmuUpdateA X B A i).PosDef := posDef_mmuUpdateA hX hrow hA hB
    by_cases hA_eq : mmuUpdateA X B A = A
    · have hB_ne : mmuUpdateB X A B ≠ B := fun hB_eq ↦
        hne (mmuAltStep_eq_self_iff.mpr ⟨hA_eq, hB_eq⟩)
      simp only [mmuAltStep_fst, mmuAltStep_snd, hA_eq]
      exact psdFactorizationLoss_mmuUpdateB_lt_of_ne X hA hB hB_ne
    · exact (psdFactorizationLoss_mmuUpdateB_le X hA_new hB).trans_lt
        (psdFactorizationLoss_mmuUpdateA_lt_of_ne X hA hB hA_eq)

/-- Positive-definite preservation along all alternating MMU iterates `mmuAltIter X A₀ B₀ t` when
`X` is entrywise nonnegative with no zero rows and no zero columns and `A₀`, `B₀` are positive
definite. -/
theorem posDef_mmuAltIter {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X)
    (hrow : ∀ i, ∃ j, X i j ≠ 0) (hcol : ∀ j, ∃ i, X i j ≠ 0)
    {A₀ : m → Matrix κ κ ℝ} (hA₀ : ∀ i, (A₀ i).PosDef)
    {B₀ : n → Matrix κ κ ℝ} (hB₀ : ∀ j, (B₀ j).PosDef) (t : ℕ) :
    (∀ i, ((mmuAltIter X A₀ B₀ t).1 i).PosDef) ∧ (∀ j, ((mmuAltIter X A₀ B₀ t).2 j).PosDef) := by
  induction t with
  | zero => exact ⟨hA₀, hB₀⟩
  | succ t ih =>
    rw [mmuAltIter_succ]
    have hA_next : ∀ i, (mmuUpdateA X (mmuAltIter X A₀ B₀ t).2 (mmuAltIter X A₀ B₀ t).1 i).PosDef :=
      posDef_mmuUpdateA hX hrow ih.1 ih.2
    exact ⟨hA_next, posDef_mmuUpdateB hX hcol hA_next ih.2⟩

/-- Full trajectory theorem for the alternating MMU algorithm: when `X` is entrywise nonnegative
with no zero rows and no zero columns and every initial factor `A₀ i` and `B₀ j` is positive
definite, all iterates `(A_t, B_t) = mmuAltIter X A₀ B₀ t` remain positive definite and the full
squared-loss sequence `t ↦ psdFactorizationLoss X A_t B_t` is nonincreasing. -/
theorem mmuAltIter_posDef_and_antitone_loss
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X)
    (hrow : ∀ i, ∃ j, X i j ≠ 0) (hcol : ∀ j, ∃ i, X i j ≠ 0)
    {A₀ : m → Matrix κ κ ℝ} (hA₀ : ∀ i, (A₀ i).PosDef)
    {B₀ : n → Matrix κ κ ℝ} (hB₀ : ∀ j, (B₀ j).PosDef) :
    (∀ t, (∀ i, ((mmuAltIter X A₀ B₀ t).1 i).PosDef) ∧
        (∀ j, ((mmuAltIter X A₀ B₀ t).2 j).PosDef)) ∧
      Antitone (fun t : ℕ ↦
        psdFactorizationLoss X (mmuAltIter X A₀ B₀ t).1 (mmuAltIter X A₀ B₀ t).2) := by
  have hpd := posDef_mmuAltIter hX hrow hcol hA₀ hB₀
  refine ⟨hpd, antitone_nat_of_succ_le fun t ↦ ?_⟩
  rw [mmuAltIter_succ]
  obtain ⟨hAt, hBt⟩ := hpd t
  simpa only [Prod.mk.eta] using psdFactorizationLoss_mmuAltStep_le hX hrow hAt hBt

/-- Convergence of the full squared-loss objective values along `mmuAltIter X A₀ B₀` to a
nonnegative limit `L ≥ 0`. -/
theorem exists_tendsto_psdFactorizationLoss_mmuAltIter
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X)
    (hrow : ∀ i, ∃ j, X i j ≠ 0) (hcol : ∀ j, ∃ i, X i j ≠ 0)
    {A₀ : m → Matrix κ κ ℝ} (hA₀ : ∀ i, (A₀ i).PosDef)
    {B₀ : n → Matrix κ κ ℝ} (hB₀ : ∀ j, (B₀ j).PosDef) :
    ∃ L ≥ 0, Tendsto (fun t : ℕ ↦
        psdFactorizationLoss X (mmuAltIter X A₀ B₀ t).1 (mmuAltIter X A₀ B₀ t).2)
      atTop (𝓝 L) := by
  obtain ⟨_, hanti⟩ := mmuAltIter_posDef_and_antitone_loss hX hrow hcol hA₀ hB₀
  have hbdd : BddBelow (Set.range fun t : ℕ ↦
      psdFactorizationLoss X (mmuAltIter X A₀ B₀ t).1 (mmuAltIter X A₀ B₀ t).2) := by
    refine ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; exact psdFactorizationLoss_nonneg X _ _
  exact ⟨_, le_ciInf fun _ ↦ psdFactorizationLoss_nonneg X _ _, tendsto_atTop_ciInf hanti hbdd⟩

/-- Strictly positive data matrix corollary: when `m` and `n` are nonempty, `X` is entrywise
strictly positive (`IsEntrywisePos X`), and `A₀`, `B₀` are positive definite, all iterates of
`mmuAltIter X A₀ B₀` remain positive definite and `psdFactorizationLoss` is nonincreasing. -/
theorem mmuAltIter_posDef_and_antitone_loss_of_pos
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] [Nonempty m] [Nonempty n]
    {X : Matrix m n ℝ} (hX : IsEntrywisePos X)
    {A₀ : m → Matrix κ κ ℝ} (hA₀ : ∀ i, (A₀ i).PosDef)
    {B₀ : n → Matrix κ κ ℝ} (hB₀ : ∀ j, (B₀ j).PosDef) :
    (∀ t, (∀ i, ((mmuAltIter X A₀ B₀ t).1 i).PosDef) ∧
        (∀ j, ((mmuAltIter X A₀ B₀ t).2 j).PosDef)) ∧
      Antitone (fun t : ℕ ↦
        psdFactorizationLoss X (mmuAltIter X A₀ B₀ t).1 (mmuAltIter X A₀ B₀ t).2) := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  exact mmuAltIter_posDef_and_antitone_loss hX.isEntrywiseNonneg
    (fun i ↦ ⟨j₀, (isEntrywisePos_iff.mp hX i j₀).ne'⟩)
    (fun j ↦ ⟨i₀, (isEntrywisePos_iff.mp hX i₀ j).ne'⟩) hA₀ hB₀

end Papers.arxiv_2106_00293
