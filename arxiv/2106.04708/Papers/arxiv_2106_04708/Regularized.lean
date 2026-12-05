module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc P. Truong, Erik Skau, Derek Desantis,
   Boian Alexandrov, "Boolean Matrix Factorization via Nonnegative Auxiliary Optimization",
   arXiv:2106.04708 (v1), https://arxiv.org/abs/2106.04708, DOI:
   https://doi.org/10.1109/ACCESS.2021.3107189. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2106_04708.Convergence

/-!
# Regularized Boolean Auxiliary Nonnegative Matrix Factorization

This file formalizes Section 3.2.2 of Duc P. Truong, Erik Skau, Derek Desantis, and Boian
Alexandrov, *Boolean Matrix Factorization via Nonnegative Auxiliary Optimization*
(`arXiv:2106.04708v1`), under standard Lean axioms. It covers the $x^2 - x$ binary-penalty
regularized optimization problem (`\label{eqn: reg_mc}`), the regularized exact-solution
equivalence theorems extending Theorems 1 and 2, the regularized BANMF multiplicative update rules
and iteration (`\label{alg:reg_mc}`), feasibility and strict-positivity preservation, fixed-point
stability at exact binary solutions, and concrete witnesses showing that the regularized update
rules do not preserve objective monotonicity.

In `\label{eqn: reg_mc}`, the $x^2 - x$ binary penalties on the rectangular factors $W$ and $H$ are
expressed via entrywise Hadamard squares $W \odot W - W$ and $H \odot H - H$. In
`\label{alg:reg_mc}`, `regNmfUpdateW` and `regNmfUpdateH` formalize the exact multiplicative update
formulas printed in the source (`+ 2 \lambda W_{ij}^3 + \lambda W_{ij}^2` in the denominator, which
coincides with the gradient-split denominator `+ 2 \lambda W_{ij}^3 + \lambda W_{ij}` on all binary
entries $W_{ij} \in \{0, 1\}$; see `reg_denom_sub_grad_denom_eq_zero_iff`).

## Main declarations

- `Papers.arxiv_2106_04708.hadamard_self_sub_self_eq_zero_iff` and
  `Papers.arxiv_2106_04708.sq_norm_hadamard_self_sub_self_eq_zero_iff`: characterization of
  Boolean matrices (`Matrix.IsZeroOne`) by the vanishing of the Hadamard binary residual
  $A \odot A - A$ and its squared Frobenius norm $\|A \odot A - A\|_F^2$.
- `Papers.arxiv_2106_04708.regNAOObjective`: regularized BANMF objective
  $\|Y - W H\|_F + \frac{1}{2} \lambda \|W \odot W - W\|_F^2 +
  \frac{1}{2} \lambda \|H \odot H - H\|_F^2$.
- `Papers.arxiv_2106_04708.IsExactRegNAOSolution`: exact solution predicate for the regularized
  BANMF problem combining `IsNAOFeasible X Y W H` with `regNAOObjective lam Y W H = 0`.
- `Papers.arxiv_2106_04708.regNAOObjective_eq_zero_iff`: for $\lambda > 0$,
  `regNAOObjective lam Y W H = 0` holds if and only if $Y = W H$ and both $W$ and $H$ are
  `{0, 1}`-matrices.
- `Papers.arxiv_2106_04708.isExactRegNAOSolution_mul_of_isExactBMFSolution`,
  `Papers.arxiv_2106_04708.exists_isExactRegNAOSolution_of_isExactBMFSolution`,
  `Papers.arxiv_2106_04708.isExactBMFSolution_thresholdMatrix_of_isExactRegNAOSolution`, and
  `Papers.arxiv_2106_04708.exists_isExactBMFSolution_iff_exists_isExactRegNAOSolution`:
  exact-solution equivalence theorems for regularized BANMF.
- `Papers.arxiv_2106_04708.regNmfUpdateW`, `Papers.arxiv_2106_04708.regNmfUpdateH`,
  `Papers.arxiv_2106_04708.regBanmfStep`, and `Papers.arxiv_2106_04708.regBanmfIter`:
  multiplicative factor updates, one full cycle, and $t$-step iteration of regularized BANMF.
- `Papers.arxiv_2106_04708.transpose_regNmfUpdateW`,
  `Papers.arxiv_2106_04708.isEntrywiseNonneg_regNmfUpdateH`,
  `Papers.arxiv_2106_04708.isEntrywiseNonneg_regNmfUpdateW`,
  `Papers.arxiv_2106_04708.isNAOFeasible_regBanmfStep`, and
  `Papers.arxiv_2106_04708.isNAOFeasible_regBanmfIter`: transpose duality and NAO-feasibility
  invariance along regularized BANMF trajectories for $\lambda \ge 0$.
- `Papers.arxiv_2106_04708.reg_penalty_ratio_eq_one` and
  `Papers.arxiv_2106_04708.regBanmfStep_eq_self_of_isExactRegNAOSolution`: unit regularization
  ratio at entry value $1$ and fixed-point stability of exact regularized solutions for
  $\lambda > 0$.
- `Papers.arxiv_2106_04708.exists_regNAOObjective_lt_regBanmfStep` and
  `Papers.arxiv_2106_04708.exists_naoObjective_lt_regBanmfStep`: concrete NAO-feasible witnesses
  verifying that regularized BANMF updates can strictly increase both the regularized and
  unregularized objectives.

## Source correspondence

- Equation `\label{eqn: reg_mc}` (`main_text.tex:199-211`): `regNAOObjective`,
  `IsExactRegNAOSolution`, `hadamard_self_sub_self_eq_zero_iff`,
  `sq_norm_hadamard_self_sub_self`.
- Regularized exact-solution equivalence and non-monotonicity discussion (`main_text.tex:212`):
  `regNAOObjective_eq_zero_iff`, `isExactRegNAOSolution_mul_of_isExactBMFSolution`,
  `exists_isExactRegNAOSolution_of_isExactBMFSolution`,
  `isExactBMFSolution_thresholdMatrix_of_isExactRegNAOSolution`,
  `exists_isExactBMFSolution_iff_exists_isExactRegNAOSolution`,
  `exists_regNAOObjective_lt_regBanmfStep`, `exists_naoObjective_lt_regBanmfStep`.
- Algorithm 3 (`\label{alg:reg_mc}`, `main_text.tex:214-235`): `regNmfUpdateW`, `regNmfUpdateH`,
  `regBanmfStep`, `regBanmfIter`, `transpose_regNmfUpdateW`,
  `isEntrywiseNonneg_regNmfUpdateH`, `isEntrywiseNonneg_regNmfUpdateW`,
  `isNAOFeasible_regBanmfStep`, `isNAOFeasible_regBanmfIter`, `reg_penalty_ratio_eq_one`,
  `regBanmfStep_eq_self_of_isExactRegNAOSolution`,
  `isExactBMFSolution_of_isGridBooleanizationOptimal_of_isExactRegNAOSolution`.
-/

public section

namespace Papers.arxiv_2106_04708

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

variable {m n κ : Type*}

/-! ### Entrywise $x^2 - x$ Hadamard penalty and Frobenius norm characterizations -/

private theorem hadamard_self_sub_self_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    (A ⊙ A - A) i j = A i j ^ 2 - A i j := by
  simp [sq]

/-- The Hadamard binary residual $A \odot A - A$ vanishes if and only if $A$ is a `{0, 1}`-matrix
(`Matrix.IsZeroOne`). -/
theorem hadamard_self_sub_self_eq_zero_iff (A : Matrix m n ℝ) :
    A ⊙ A - A = 0 ↔ A.IsZeroOne := by
  rw [isZeroOne_iff_sq_sub_self_eq_zero]
  constructor
  · intro h i j
    have hij := congr_fun (congr_fun h i) j
    simpa [sq] using hij
  · intro h
    ext i j
    simpa [sq] using h i j

/-- Frobenius norm squared of any finite real matrix as the sum of squared entries. -/
private theorem frobenius_norm_sq [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  have hsqrt : ‖A‖ = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hsqrt]
  exact Real.sq_sqrt
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Explicit entrywise sum representation of the squared Frobenius binary penalty:
$\|A \odot A - A\|_F^2 = \sum_{i,j} (A_{ij}^2 - A_{ij})^2$. -/
theorem sq_norm_hadamard_self_sub_self [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A ⊙ A - A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j ^ 2 - A i j) ^ 2 := by
  rw [frobenius_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hadamard_self_sub_self_apply]

private theorem norm_hadamard_self_sub_self_eq_zero_iff [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A ⊙ A - A‖ = 0 ↔ A.IsZeroOne := by
  rw [norm_eq_zero, hadamard_self_sub_self_eq_zero_iff]

/-- The squared Frobenius binary penalty $\|A \odot A - A\|_F^2$ vanishes if and only if $A$ is a
`{0, 1}`-matrix. -/
theorem sq_norm_hadamard_self_sub_self_eq_zero_iff [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A ⊙ A - A‖ ^ 2 = 0 ↔ A.IsZeroOne := by
  rw [sq_eq_zero_iff, norm_hadamard_self_sub_self_eq_zero_iff]

/-! ### Regularized BANMF objective and exact solutions -/

/-- Objective function
$\|Y - W H\|_F + \frac{1}{2} \lambda \|W \odot W - W\|_F^2 +
\frac{1}{2} \lambda \|H \odot H - H\|_F^2$
of the regularized BANMF optimization problem. -/
noncomputable def regNAOObjective [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : ℝ :=
  ‖Y - W * H‖ + (1 / 2) * lam * ‖W ⊙ W - W‖ ^ 2 + (1 / 2) * lam * ‖H ⊙ H - H‖ ^ 2

theorem regNAOObjective_def [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    regNAOObjective lam Y W H =
      ‖Y - W * H‖ + (1 / 2) * lam * ‖W ⊙ W - W‖ ^ 2 + (1 / 2) * lam * ‖H ⊙ H - H‖ ^ 2 := by
  rfl

/-- At regularization parameter $\lambda = 0$, `regNAOObjective` reduces to the unregularized NAO
objective `naoObjective`. -/
@[simp]
theorem regNAOObjective_zero [Fintype m] [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    regNAOObjective 0 Y W H = naoObjective Y W H := by
  rw [regNAOObjective_def, naoObjective_def]
  ring

/-- On Boolean factor pairs $(W, H)$, the Hadamard binary penalties vanish and `regNAOObjective`
coincides with `naoObjective` for every $\lambda \in \mathbb{R}$. -/
theorem regNAOObjective_eq_naoObjective_of_isBMFFeasible [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hWH : IsBMFFeasible W H) :
    regNAOObjective lam Y W H = naoObjective Y W H := by
  rcases (isBMFFeasible_iff W H).mp hWH with ⟨hW, hH⟩
  rw [regNAOObjective_def, naoObjective_def,
    (sq_norm_hadamard_self_sub_self_eq_zero_iff W).mpr hW,
    (sq_norm_hadamard_self_sub_self_eq_zero_iff H).mpr hH]
  ring

/-- For any $\lambda \ge 0$, the unregularized objective `naoObjective` is bounded above by
`regNAOObjective lam`. -/
theorem naoObjective_le_regNAOObjective [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    naoObjective Y W H ≤ regNAOObjective lam Y W H := by
  rw [regNAOObjective_def, naoObjective_def]
  have hW : 0 ≤ (1 / 2 : ℝ) * lam * ‖W ⊙ W - W‖ ^ 2 := by positivity
  have hH : 0 ≤ (1 / 2 : ℝ) * lam * ‖H ⊙ H - H‖ ^ 2 := by positivity
  linarith

/-- For any $\lambda \ge 0$, the regularized BANMF objective `regNAOObjective lam` is always
nonnegative. -/
theorem regNAOObjective_nonneg [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    0 ≤ regNAOObjective lam Y W H :=
  le_trans (naoObjective_nonneg Y W H) (naoObjective_le_regNAOObjective hlam Y W H)

/-- Exact decomposition solution $(Y, W, H)$ to the regularized BANMF problem: $(Y, W, H)$
satisfies `IsNAOFeasible X Y W H` and achieves zero regularized objective
`regNAOObjective lam Y W H = 0`. -/
def IsExactRegNAOSolution [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (X : Matrix m n ℝ) (Y : Matrix m n ℝ)
    (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Prop :=
  IsNAOFeasible X Y W H ∧ regNAOObjective lam Y W H = 0

theorem isExactRegNAOSolution_def [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (X : Matrix m n ℝ) (Y : Matrix m n ℝ)
    (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsExactRegNAOSolution lam X Y W H ↔
      IsNAOFeasible X Y W H ∧ regNAOObjective lam Y W H = 0 :=
  Iff.rfl

@[simp]
theorem isExactRegNAOSolution_iff [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ} :
    IsExactRegNAOSolution lam X Y W H ↔
      IsNAOFeasible X Y W H ∧ regNAOObjective lam Y W H = 0 :=
  Iff.rfl

/-- At regularization parameter $\lambda = 0$, exact regularized BANMF solutions coincide with
exact unregularized NAO solutions. -/
theorem isExactRegNAOSolution_zero_iff [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsExactRegNAOSolution 0 X Y W H ↔ IsExactNAOSolution X Y W H := by
  rw [isExactRegNAOSolution_def, regNAOObjective_zero, isExactNAOSolution_iff_naoObjective_eq_zero]

/-- For $\lambda \ge 0$, any exact regularized BANMF solution $(Y, W, H)$ globally minimizes
`regNAOObjective lam` over all triples $(Y', W', H')$. -/
theorem regNAOObjective_le_of_isExactRegNAOSolution [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactRegNAOSolution lam X Y W H)
    (Y' : Matrix m n ℝ) (W' : Matrix m κ ℝ) (H' : Matrix κ n ℝ) :
    regNAOObjective lam Y W H ≤ regNAOObjective lam Y' W' H' := by
  rw [h.2]
  exact regNAOObjective_nonneg hlam Y' W' H'

/-! ### Exact-solution equivalence theorems for regularized BANMF -/

/-- For strictly positive regularization parameter $\lambda > 0$, the regularized BANMF objective
vanishes if and only if $Y = W H$ and both $W$ and $H$ are `{0, 1}`-matrices. -/
theorem regNAOObjective_eq_zero_iff [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    regNAOObjective lam Y W H = 0 ↔ Y = W * H ∧ W.IsZeroOne ∧ H.IsZeroOne := by
  rw [regNAOObjective_def]
  have h1 : 0 ≤ ‖Y - W * H‖ := norm_nonneg _
  have h2 : 0 ≤ (1 / 2 : ℝ) * lam * ‖W ⊙ W - W‖ ^ 2 := by positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) * lam * ‖H ⊙ H - H‖ ^ 2 := by positivity
  have hhalf_ne : (1 / 2 : ℝ) * lam ≠ 0 := by positivity
  constructor
  · intro hsum
    have hn0 : ‖Y - W * H‖ = 0 := by linarith
    have hW0 : (1 / 2 : ℝ) * lam * ‖W ⊙ W - W‖ ^ 2 = 0 := by linarith
    have hH0 : (1 / 2 : ℝ) * lam * ‖H ⊙ H - H‖ ^ 2 = 0 := by linarith
    have hWsq : ‖W ⊙ W - W‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hW0).resolve_left hhalf_ne
    have hHsq : ‖H ⊙ H - H‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hH0).resolve_left hhalf_ne
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hn0),
      (sq_norm_hadamard_self_sub_self_eq_zero_iff W).mp hWsq,
      (sq_norm_hadamard_self_sub_self_eq_zero_iff H).mp hHsq⟩
  · rintro ⟨hY, hW, hH⟩
    rw [hY, sub_self, norm_zero,
      (sq_norm_hadamard_self_sub_self_eq_zero_iff W).mpr hW,
      (sq_norm_hadamard_self_sub_self_eq_zero_iff H).mpr hH]
    ring

/-- For $\lambda > 0$, $(Y, W, H)$ is an exact regularized BANMF solution if and only if it is an
exact unregularized NAO solution whose factors $W$ and $H$ are `{0, 1}`-matrices. -/
theorem isExactRegNAOSolution_iff_of_pos [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix m n ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsExactRegNAOSolution lam X Y W H ↔
      IsExactNAOSolution X Y W H ∧ W.IsZeroOne ∧ H.IsZeroOne := by
  rw [isExactRegNAOSolution_def, regNAOObjective_eq_zero_iff hlam, isExactNAOSolution_def]
  tauto

/-- Every exact regularized BANMF solution with $\lambda \ge 0$ is also an exact unregularized NAO
solution (`IsExactNAOSolution`). -/
theorem isExactNAOSolution_of_isExactRegNAOSolution [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactRegNAOSolution lam X Y W H) :
    IsExactNAOSolution X Y W H := by
  rw [isExactRegNAOSolution_def] at h
  rw [isExactNAOSolution_iff_naoObjective_eq_zero]
  refine ⟨h.1, le_antisymm ?_ (naoObjective_nonneg Y W H)⟩
  calc
    naoObjective Y W H ≤ regNAOObjective lam Y W H :=
      naoObjective_le_regNAOObjective hlam Y W H
    _ = 0 := h.2

/-- Exact BMF-to-regularized-BANMF direction (explicit witness form): given an exact BMF
decomposition $(W, H)$ of $X$, the product $Y = W H \in \mathbb{R}_+^{m \times n}$ makes
$(Y, W, H)$ an exact regularized BANMF solution for every $\lambda \in \mathbb{R}$. -/
theorem isExactRegNAOSolution_mul_of_isExactBMFSolution [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) {X : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactBMFSolution X W H) :
    (W * H).IsEntrywiseNonneg ∧ IsExactRegNAOSolution lam X (W * H) W H := by
  obtain ⟨hWH_nn, hNAO⟩ := isExactNAOSolution_mul_of_isExactBMFSolution h
  refine ⟨hWH_nn, ?_⟩
  rw [isExactRegNAOSolution_def]
  have hNAO0 := (isExactNAOSolution_iff_naoObjective_eq_zero X (W * H) W H).mp hNAO
  refine ⟨hNAO0.1, ?_⟩
  rw [regNAOObjective_eq_naoObjective_of_isBMFFeasible lam (W * H)
    ((isExactBMFSolution_def X W H).mp h).1]
  exact hNAO0.2

/-- Exact BMF-to-regularized-BANMF direction (existential form): given an exact BMF decomposition
$(W, H)$ of $X$, there exists $Y \in \mathbb{R}_+^{m \times n}$ such that $(Y, W, H)$ is an exact
regularized BANMF solution for every $\lambda \in \mathbb{R}$. -/
theorem exists_isExactRegNAOSolution_of_isExactBMFSolution [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) {X : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactBMFSolution X W H) :
    ∃ Y : Matrix m n ℝ, Y.IsEntrywiseNonneg ∧ IsExactRegNAOSolution lam X Y W H :=
  ⟨W * H, isExactRegNAOSolution_mul_of_isExactBMFSolution lam h⟩

/-- Regularized-BANMF-to-BMF direction: for any $\lambda \ge 0$, `{0, 1}`-matrix $X$, and exact
regularized BANMF solution $(Y, W, H)$, thresholding $W$ and $H$ at $\delta = 0$ yields an exact
BMF decomposition $(\hat{W}, \hat{H})$ of $X$. -/
theorem isExactBMFSolution_thresholdMatrix_of_isExactRegNAOSolution
    [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hX : X.IsZeroOne) (h : IsExactRegNAOSolution lam X Y W H) :
    IsExactBMFSolution X (thresholdMatrix 0 W) (thresholdMatrix 0 H) :=
  isExactBMFSolution_thresholdMatrix_of_isExactNAOSolution hX
    (isExactNAOSolution_of_isExactRegNAOSolution hlam h)

/-- When $\lambda > 0$ and $X$ is a `{0, 1}`-matrix, the factors $(W, H)$ of any exact regularized
BANMF solution $(Y, W, H)$ already form an exact BMF solution directly without thresholding, and
coincide with their thresholded counterparts for every threshold in $[0, 1)$. -/
theorem isExactBMFSolution_of_isExactRegNAOSolution_pos [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hX : X.IsZeroOne) (h : IsExactRegNAOSolution lam X Y W H) :
    IsExactBMFSolution X W H := by
  obtain ⟨hNAO, hW, hH⟩ := (isExactRegNAOSolution_iff_of_pos hlam X Y W H).mp h
  have hthresh : IsExactBMFSolution X (thresholdMatrix 0 W) (thresholdMatrix 0 H) :=
    isExactBMFSolution_thresholdMatrix_of_isExactNAOSolution hX hNAO
  rwa [thresholdMatrix_eq_self_of_isZeroOne hW le_rfl zero_lt_one,
    thresholdMatrix_eq_self_of_isZeroOne hH le_rfl zero_lt_one] at hthresh

/-- Exact solution space equivalence for regularized BANMF: for any $\lambda \ge 0$ and any
`{0, 1}`-matrix $X$, $X$ admits an exact rank-$k$ BMF decomposition if and only if it admits an
exact rank-$k$ regularized BANMF decomposition. -/
theorem exists_isExactBMFSolution_iff_exists_isExactRegNAOSolution
    [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    (∃ W : Matrix m κ ℝ, ∃ H : Matrix κ n ℝ, IsExactBMFSolution X W H) ↔
      (∃ Y : Matrix m n ℝ, ∃ W : Matrix m κ ℝ, ∃ H : Matrix κ n ℝ,
        IsExactRegNAOSolution lam X Y W H) := by
  constructor
  · rintro ⟨W, H, hBMF⟩
    exact ⟨W * H, W, H, (isExactRegNAOSolution_mul_of_isExactBMFSolution lam hBMF).2⟩
  · rintro ⟨Y, W, H, hReg⟩
    exact ⟨thresholdMatrix 0 W, thresholdMatrix 0 H,
      isExactBMFSolution_thresholdMatrix_of_isExactRegNAOSolution hlam hX hReg⟩

/-! ### Regularized BANMF multiplicative updates and trajectory feasibility -/

/-- Regularized NMF multiplicative update for $W$:
$$W'_{ia} = W_{ia} \frac{(Y H^T)_{ia} + 3 \lambda W_{ia}^2}
  {(W H H^T)_{ia} + 2 \lambda W_{ia}^3 + \lambda W_{ia}^2}.$$ -/
noncomputable def regNmfUpdateW [Fintype n] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Matrix m κ ℝ :=
  Matrix.of fun i a ↦
    W i a * (((Y * Hᵀ) i a + 3 * lam * W i a ^ 2) /
      ((W * H * Hᵀ) i a + 2 * lam * W i a ^ 3 + lam * W i a ^ 2))

theorem regNmfUpdateW_def [Fintype n] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    regNmfUpdateW lam Y W H =
      Matrix.of fun i a ↦
        W i a * (((Y * Hᵀ) i a + 3 * lam * W i a ^ 2) /
          ((W * H * Hᵀ) i a + 2 * lam * W i a ^ 3 + lam * W i a ^ 2)) := by
  rfl

@[simp]
theorem regNmfUpdateW_apply [Fintype n] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) (i : m) (a : κ) :
    regNmfUpdateW lam Y W H i a =
      W i a * (((Y * Hᵀ) i a + 3 * lam * W i a ^ 2) /
        ((W * H * Hᵀ) i a + 2 * lam * W i a ^ 3 + lam * W i a ^ 2)) := by
  rfl

/-- Regularized NMF multiplicative update for $H$:
$$H'_{aj} = H_{aj} \frac{(W^T Y)_{aj} + 3 \lambda H_{aj}^2}
  {(W^T W H)_{aj} + 2 \lambda H_{aj}^3 + \lambda H_{aj}^2}.$$ -/
noncomputable def regNmfUpdateH [Fintype m] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Matrix κ n ℝ :=
  Matrix.of fun a j ↦
    H a j * (((Wᵀ * Y) a j + 3 * lam * H a j ^ 2) /
      ((Wᵀ * W * H) a j + 2 * lam * H a j ^ 3 + lam * H a j ^ 2))

theorem regNmfUpdateH_def [Fintype m] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    regNmfUpdateH lam Y W H =
      Matrix.of fun a j ↦
        H a j * (((Wᵀ * Y) a j + 3 * lam * H a j ^ 2) /
          ((Wᵀ * W * H) a j + 2 * lam * H a j ^ 3 + lam * H a j ^ 2)) := by
  rfl

@[simp]
theorem regNmfUpdateH_apply [Fintype m] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) (a : κ) (j : n) :
    regNmfUpdateH lam Y W H a j =
      H a j * (((Wᵀ * Y) a j + 3 * lam * H a j ^ 2) /
        ((Wᵀ * W * H) a j + 2 * lam * H a j ^ 3 + lam * H a j ^ 2)) := by
  rfl

/-- At $\lambda = 0$, `regNmfUpdateW` reduces to the unregularized NMF update `nmfUpdateW`. -/
@[simp]
theorem regNmfUpdateW_zero [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    regNmfUpdateW 0 Y W H = nmfUpdateW Y W H := by
  ext i a
  simp

/-- At $\lambda = 0$, `regNmfUpdateH` reduces to the unregularized NMF update `nmfUpdateH`. -/
@[simp]
theorem regNmfUpdateH_zero [Fintype m] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    regNmfUpdateH 0 Y W H = nmfUpdateH Y W H := by
  ext a j
  simp

/-- Transpose duality between `regNmfUpdateW` and `regNmfUpdateH`: updating $W$ for $(Y, W, H)$ is
transposed to updating $H$ for $(Y^T, H^T, W^T)$. -/
theorem transpose_regNmfUpdateW [Fintype n] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    (regNmfUpdateW lam Y W H)ᵀ = regNmfUpdateH lam Yᵀ Hᵀ Wᵀ := by
  ext a i
  simp only [transpose_apply, regNmfUpdateW_apply, regNmfUpdateH_apply, transpose_transpose]
  have h1 : (H * Yᵀ) a i = (Y * Hᵀ) i a := by
    rw [← transpose_apply (Y * Hᵀ) a i, transpose_mul, transpose_transpose]
  have h2 : (H * Hᵀ * Wᵀ) a i = (W * H * Hᵀ) i a := by
    rw [← transpose_apply (W * H * Hᵀ) a i, transpose_mul, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  rw [h1, h2]

/-- For $\lambda \ge 0$, the regularized multiplicative update `regNmfUpdateH` preserves entrywise
nonnegativity. -/
theorem isEntrywiseNonneg_regNmfUpdateH [Fintype m] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hY : Y.IsEntrywiseNonneg) (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) :
    (regNmfUpdateH lam Y W H).IsEntrywiseNonneg := by
  intro a j
  rw [regNmfUpdateH_apply]
  have hHaj : 0 ≤ H a j := hH a j
  have hWY : 0 ≤ (Wᵀ * Y) a j := (hW.transpose.mul hY) a j
  have hWWH : 0 ≤ (Wᵀ * W * H) a j := ((hW.transpose.mul hW).mul hH) a j
  have hnum : 0 ≤ (Wᵀ * Y) a j + 3 * lam * H a j ^ 2 := by positivity
  have hden : 0 ≤ (Wᵀ * W * H) a j + 2 * lam * H a j ^ 3 + lam * H a j ^ 2 := by positivity
  exact mul_nonneg hHaj (div_nonneg hnum hden)

/-- For $\lambda \ge 0$, the regularized multiplicative update `regNmfUpdateW` preserves entrywise
nonnegativity. -/
theorem isEntrywiseNonneg_regNmfUpdateW [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hY : Y.IsEntrywiseNonneg) (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) :
    (regNmfUpdateW lam Y W H).IsEntrywiseNonneg := by
  intro i a
  rw [← transpose_apply (regNmfUpdateW lam Y W H) a i, transpose_regNmfUpdateW]
  exact isEntrywiseNonneg_regNmfUpdateH hlam hY.transpose hH.transpose hW.transpose a i

/-- Division-denominator guard for `regNmfUpdateH`: whenever $\lambda > 0$, $W$ and $H$ are
entrywise nonnegative, and $H_{aj} > 0$, the denominator of `regNmfUpdateH lam Y W H a j` is
strictly positive (so totalized division by zero never occurs), while at $H_{aj} = 0$ the outer
factor vanishes directly. -/
theorem regNmfUpdateH_denom_pos [Fintype m] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) {a : κ} {j : n}
    (hHaj : 0 < H a j) :
    0 < (Wᵀ * W * H) a j + 2 * lam * H a j ^ 3 + lam * H a j ^ 2 := by
  have hWWH : 0 ≤ (Wᵀ * W * H) a j := ((hW.transpose.mul hW).mul hH) a j
  have hcub : 0 ≤ 2 * lam * H a j ^ 3 := by positivity
  have hsq : 0 < lam * H a j ^ 2 := by positivity
  linarith

/-- Division-denominator guard for `regNmfUpdateW`: whenever $\lambda > 0$, $W$ and $H$ are
entrywise nonnegative, and $W_{ia} > 0$, the denominator of `regNmfUpdateW lam Y W H i a` is
strictly positive. -/
theorem regNmfUpdateW_denom_pos [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) {i : m} {a : κ}
    (hWia : 0 < W i a) :
    0 < (W * H * Hᵀ) i a + 2 * lam * W i a ^ 3 + lam * W i a ^ 2 := by
  have hWHH : 0 ≤ (W * H * Hᵀ) i a := ((hW.mul hH).mul hH.transpose) i a
  have hcub : 0 ≤ 2 * lam * W i a ^ 3 := by positivity
  have hsq : 0 < lam * W i a ^ 2 := by positivity
  linarith

/-- For $\lambda > 0$ and entrywise nonnegative $Y, W, H$, `regNmfUpdateH` preserves strict
positivity of every positive entry $H_{aj} > 0$. -/
theorem regNmfUpdateH_apply_pos [Fintype m] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hY : Y.IsEntrywiseNonneg) (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg)
    {a : κ} {j : n} (hHaj : 0 < H a j) :
    0 < regNmfUpdateH lam Y W H a j := by
  rw [regNmfUpdateH_apply]
  have hWY : 0 ≤ (Wᵀ * Y) a j := (hW.transpose.mul hY) a j
  have hpen : 0 < 3 * lam * H a j ^ 2 := by positivity
  have hnum : 0 < (Wᵀ * Y) a j + 3 * lam * H a j ^ 2 := by linarith
  have hden : 0 < (Wᵀ * W * H) a j + 2 * lam * H a j ^ 3 + lam * H a j ^ 2 :=
    regNmfUpdateH_denom_pos hlam hW hH hHaj
  exact mul_pos hHaj (div_pos hnum hden)

/-- For $\lambda > 0$ and entrywise nonnegative $Y, W, H$, `regNmfUpdateW` preserves strict
positivity of every positive entry $W_{ia} > 0$. -/
theorem regNmfUpdateW_apply_pos [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hY : Y.IsEntrywiseNonneg) (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg)
    {i : m} {a : κ} (hWia : 0 < W i a) :
    0 < regNmfUpdateW lam Y W H i a := by
  rw [← transpose_apply (regNmfUpdateW lam Y W H) a i, transpose_regNmfUpdateW]
  exact regNmfUpdateH_apply_pos hlam hY.transpose hH.transpose hW.transpose hWia

/-- One full iteration cycle of regularized BANMF:
(1) update $W$ via `regNmfUpdateW`, (2) update $H$ via `regNmfUpdateH` using the updated $W$, and
(3) update $Y$ on $\mathrm{support}(X)$ via `updateAuxiliaryY`. -/
noncomputable def regBanmfStep [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (X : Matrix m n ℝ)
    (state : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) :
    Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ :=
  let Y := state.1
  let W := state.2.1
  let H := state.2.2
  let W' := regNmfUpdateW lam Y W H
  let H' := regNmfUpdateH lam Y W' H
  let Y' := updateAuxiliaryY X Y W' H'
  (Y', W', H')

theorem regBanmfStep_def [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (X : Matrix m n ℝ)
    (state : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) :
    regBanmfStep lam X state =
      let Y := state.1
      let W := state.2.1
      let H := state.2.2
      let W' := regNmfUpdateW lam Y W H
      let H' := regNmfUpdateH lam Y W' H
      let Y' := updateAuxiliaryY X Y W' H'
      (Y', W', H') := by
  rfl

/-- At $\lambda = 0$, one step of regularized BANMF coincides with one step of unregularized BANMF
(`banmfStep`). -/
@[simp]
theorem regBanmfStep_zero [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (state : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) :
    regBanmfStep 0 X state = banmfStep X state := by
  rw [regBanmfStep_def, banmfStep_def]
  simp

/-- The $t$-th iterate $(Y_t, W_t, H_t)$ of regularized BANMF starting from an initial triple
`init = (Y_0, W_0, H_0)`. -/
noncomputable def regBanmfIter [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (X : Matrix m n ℝ)
    (init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) (t : ℕ) :
    Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ :=
  (regBanmfStep lam X)^[t] init

theorem regBanmfIter_def [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (X : Matrix m n ℝ)
    (init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) (t : ℕ) :
    regBanmfIter lam X init t = (regBanmfStep lam X)^[t] init := by
  rfl

@[simp]
theorem regBanmfIter_zero [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (X : Matrix m n ℝ)
    (init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) :
    regBanmfIter lam X init 0 = init := by
  rfl

/-- Stepwise unfolding of `regBanmfIter` at `t + 1`. -/
theorem regBanmfIter_succ [Fintype m] [Fintype n] [Fintype κ]
    (lam : ℝ) (X : Matrix m n ℝ)
    (init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) (t : ℕ) :
    regBanmfIter lam X init (t + 1) = regBanmfStep lam X (regBanmfIter lam X init t) :=
  Function.iterate_succ_apply' (regBanmfStep lam X) t init

/-- At $\lambda = 0$, all iterates of `regBanmfIter` coincide with `banmfIter`. -/
@[simp]
theorem regBanmfIter_zero_lam [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) (t : ℕ) :
    regBanmfIter 0 X init t = banmfIter X init t := by
  induction t with
  | zero => simp
  | succ t ih => rw [regBanmfIter_succ, banmfIter_succ, ih, regBanmfStep_zero]

/-- For $\lambda \ge 0$ and a `{0, 1}`-matrix $X$, `regBanmfStep` preserves NAO feasibility
(`IsNAOFeasible`). -/
theorem isNAOFeasible_regBanmfStep [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix m n ℝ} (hX : X.IsZeroOne)
    {state : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ}
    (hfeas : IsNAOFeasible X state.1 state.2.1 state.2.2) :
    IsNAOFeasible X (regBanmfStep lam X state).1
      (regBanmfStep lam X state).2.1 (regBanmfStep lam X state).2.2 := by
  rcases state with ⟨Y, W, H⟩
  rw [isNAOFeasible_def] at hfeas ⊢
  rcases hfeas with ⟨hY, hW, hH⟩
  have hY_nn : Y.IsEntrywiseNonneg := isEntrywiseNonneg_of_isAuxiliaryFeasible hX hY
  have hW' : (regNmfUpdateW lam Y W H).IsEntrywiseNonneg :=
    isEntrywiseNonneg_regNmfUpdateW hlam hY_nn hW hH
  have hH' : (regNmfUpdateH lam Y (regNmfUpdateW lam Y W H) H).IsEntrywiseNonneg :=
    isEntrywiseNonneg_regNmfUpdateH hlam hY_nn hW' hH
  exact ⟨isAuxiliaryFeasible_updateAuxiliaryY _ _ hY, hW', hH'⟩

/-- For $\lambda \ge 0$ and a `{0, 1}`-matrix $X$, every iterate of `regBanmfIter` starting from a
feasible initial triple (such as `banmfInit X W₀ H₀` when $\kappa$ is nonempty) remains
NAO-feasible. -/
theorem isNAOFeasible_regBanmfIter [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix m n ℝ} (hX : X.IsZeroOne)
    {init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ}
    (hinit : IsNAOFeasible X init.1 init.2.1 init.2.2) (t : ℕ) :
    IsNAOFeasible X (regBanmfIter lam X init t).1
      (regBanmfIter lam X init t).2.1 (regBanmfIter lam X init t).2.2 := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    rw [regBanmfIter_succ]
    exact isNAOFeasible_regBanmfStep hlam hX ih

/-- When $\lambda > 0$, $X$ is a `{0, 1}`-matrix, and the initial triple `init` is NAO-feasible with
strictly positive factor entries, every iterate of `regBanmfIter` maintains strictly positive
factor entries (and hence strictly positive update denominators at every step). -/
theorem factor_pos_regBanmfIter [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {X : Matrix m n ℝ} (hX : X.IsZeroOne)
    {init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ}
    (hinit : IsNAOFeasible X init.1 init.2.1 init.2.2)
    (hW₀ : ∀ i a, 0 < init.2.1 i a) (hH₀ : ∀ a j, 0 < init.2.2 a j) (t : ℕ) :
    (∀ i a, 0 < (regBanmfIter lam X init t).2.1 i a) ∧
      (∀ a j, 0 < (regBanmfIter lam X init t).2.2 a j) := by
  induction t with
  | zero => exact ⟨hW₀, hH₀⟩
  | succ t ih =>
    have hfeas := isNAOFeasible_regBanmfIter hlam.le hX hinit t
    rw [isNAOFeasible_def] at hfeas
    rcases hfeas with ⟨hY, hW, hH⟩
    have hY_nn : (regBanmfIter lam X init t).1.IsEntrywiseNonneg :=
      isEntrywiseNonneg_of_isAuxiliaryFeasible hX hY
    have hW'_nn :
        (regNmfUpdateW lam (regBanmfIter lam X init t).1
          (regBanmfIter lam X init t).2.1 (regBanmfIter lam X init t).2.2).IsEntrywiseNonneg :=
      isEntrywiseNonneg_regNmfUpdateW hlam.le hY_nn hW hH
    rw [regBanmfIter_succ, regBanmfStep_def]
    refine ⟨fun i a ↦ regNmfUpdateW_apply_pos hlam hY_nn hW hH (ih.1 i a),
      fun a j ↦ regNmfUpdateH_apply_pos hlam hY_nn hW'_nn hH (ih.2 a j)⟩

/-! ### Binary fixed-point stability and grid-search Booleanization bridge -/

/-- At a unit factor entry $w = 1$ and any nonzero regularization parameter $\lambda \ne 0$, the
regularization penalty ratio $(3 \lambda w^2) / (2 \lambda w^3 + \lambda w^2)$ equals `1`. -/
theorem reg_penalty_ratio_eq_one {lam w : ℝ} (hw : w = 1) (hlam : lam ≠ 0) :
    (3 * lam * w ^ 2) / (2 * lam * w ^ 3 + lam * w ^ 2) = 1 := by
  subst hw
  have hden : 2 * lam * (1 : ℝ) ^ 3 + lam * (1 : ℝ) ^ 2 = 3 * lam * (1 : ℝ) ^ 2 := by ring
  have hne : 3 * lam * (1 : ℝ) ^ 2 ≠ 0 := by
    simpa using mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hlam
  rw [hden]
  exact div_self hne

/-- Comparison between the denominator penalty term $2 \lambda w^3 + \lambda w^2$ and the positive
gradient-split term $2 \lambda w^3 + \lambda w$ of $\frac{1}{2} \lambda (w^2 - w)^2$: the two
expressions coincide if and only if $\lambda = 0$, $w = 0$, or $w = 1$. -/
theorem reg_denom_sub_grad_denom_eq_zero_iff (lam w : ℝ) :
    (2 * lam * w ^ 3 + lam * w ^ 2) - (2 * lam * w ^ 3 + lam * w) = 0 ↔
      lam = 0 ∨ w = 0 ∨ w = 1 := by
  have hfac :
      (2 * lam * w ^ 3 + lam * w ^ 2) - (2 * lam * w ^ 3 + lam * w) =
        lam * (w * (w - 1)) := by
    ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero]

/-- Any zero entry $W_{ia} = 0$ remains zero under `regNmfUpdateW`. -/
theorem regNmfUpdateW_apply_eq_zero_of_eq_zero [Fintype n] [Fintype κ]
    (lam : ℝ) (Y : Matrix m n ℝ) {W : Matrix m κ ℝ} (H : Matrix κ n ℝ)
    {i : m} {a : κ} (h0 : W i a = 0) :
    regNmfUpdateW lam Y W H i a = 0 := by
  simp [h0]

/-- When $Y = W H$, $\lambda > 0$, and $W, H$ are entrywise nonnegative, any unit entry
$W_{ia} = 1$ is fixed by `regNmfUpdateW`. -/
theorem regNmfUpdateW_apply_eq_one_of_mul_eq [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) (hY : Y = W * H)
    {i : m} {a : κ} (h1 : W i a = 1) :
    regNmfUpdateW lam Y W H i a = 1 := by
  subst hY
  rw [regNmfUpdateW_apply, h1]
  have hWHH : 0 ≤ (W * H * Hᵀ) i a := ((hW.mul hH).mul hH.transpose) i a
  have hden_eq :
      (W * H * Hᵀ) i a + 2 * lam * (1 : ℝ) ^ 3 + lam * (1 : ℝ) ^ 2 =
        (W * H * Hᵀ) i a + 3 * lam * (1 : ℝ) ^ 2 := by
    ring
  have hne : (W * H * Hᵀ) i a + 3 * lam * (1 : ℝ) ^ 2 ≠ 0 := by linarith
  rw [hden_eq, one_mul]
  exact div_self hne

/-- For $\lambda > 0$, if $Y = W H$, $W$ is a `{0, 1}`-matrix, and $H$ is entrywise nonnegative,
then $W$ is a fixed point of `regNmfUpdateW lam Y W H`. -/
theorem regNmfUpdateW_eq_self_of_isZeroOne [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsZeroOne) (hH : H.IsEntrywiseNonneg) (hY : Y = W * H) :
    regNmfUpdateW lam Y W H = W := by
  ext i a
  rcases hW i a with h0 | h1
  · rw [regNmfUpdateW_apply_eq_zero_of_eq_zero lam Y H h0, h0]
  · rw [regNmfUpdateW_apply_eq_one_of_mul_eq hlam (isEntrywiseNonneg_of_isZeroOne hW) hH hY h1,
      h1]

/-- For $\lambda > 0$, if $Y = W H$, $W$ is entrywise nonnegative, and $H$ is a `{0, 1}`-matrix,
then $H$ is a fixed point of `regNmfUpdateH lam Y W H`. -/
theorem regNmfUpdateH_eq_self_of_isZeroOne [Fintype m] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsZeroOne) (hY : Y = W * H) :
    regNmfUpdateH lam Y W H = H := by
  have hYT : Yᵀ = Hᵀ * Wᵀ := by rw [hY, transpose_mul]
  have hHT_zo : Hᵀ.IsZeroOne := fun j a ↦ hH a j
  have hupd := regNmfUpdateW_eq_self_of_isZeroOne hlam hHT_zo hW.transpose hYT
  have htr := congr_arg Matrix.transpose hupd
  rwa [transpose_regNmfUpdateW, transpose_transpose, transpose_transpose,
    transpose_transpose] at htr

/-- If $Y$ satisfies `IsAuxiliaryFeasible X (Fintype.card κ) Y` and $Y = W H$, then the auxiliary
projection `updateAuxiliaryY X Y W H` leaves $Y$ unchanged. -/
theorem updateAuxiliaryY_eq_self_of_mul_eq [Fintype κ]
    {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hY : IsAuxiliaryFeasible X (Fintype.card κ) Y) (hmul : Y = W * H) :
    updateAuxiliaryY X Y W H = Y := by
  subst hmul
  rw [isAuxiliaryFeasible_def] at hY
  ext i j
  rw [updateAuxiliaryY_apply]
  split_ifs with hij
  · obtain ⟨h1, hk⟩ := hY.1 i j hij
    rw [clampAuxiliaryEntry_def]
    split_ifs <;> linarith
  · rfl

/-- Every exact regularized BANMF solution $(Y, W, H)$ with $\lambda > 0$ is a fixed point of
`regBanmfStep lam X`. -/
theorem regBanmfStep_eq_self_of_isExactRegNAOSolution [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactRegNAOSolution lam X Y W H) :
    regBanmfStep lam X (Y, W, H) = (Y, W, H) := by
  obtain ⟨hNAO, hW, hH⟩ := (isExactRegNAOSolution_iff_of_pos hlam X Y W H).mp h
  rcases (isExactNAOSolution_def X Y W H).mp hNAO with ⟨hfeas, hY⟩
  rcases (isNAOFeasible_def X Y W H).mp hfeas with ⟨hYfeas, hW_nn, hH_nn⟩
  have hW' : regNmfUpdateW lam Y W H = W :=
    regNmfUpdateW_eq_self_of_isZeroOne hlam hW hH_nn hY
  have hH' : regNmfUpdateH lam Y W H = H :=
    regNmfUpdateH_eq_self_of_isZeroOne hlam hW_nn hH hY
  have hY' : updateAuxiliaryY X Y W H = Y :=
    updateAuxiliaryY_eq_self_of_mul_eq hYfeas hY
  rw [regBanmfStep_def]
  dsimp only
  rw [hW', hH', hY']

/-- Every exact regularized BANMF solution $(Y, W, H)$ with $\lambda > 0$ is stationary across all
iterations $t \in \mathbb{N}$ of `regBanmfIter lam X`. -/
theorem regBanmfIter_eq_self_of_isExactRegNAOSolution [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 < lam) {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactRegNAOSolution lam X Y W H) (t : ℕ) :
    regBanmfIter lam X (Y, W, H) t = (Y, W, H) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [regBanmfIter_succ, ih, regBanmfStep_eq_self_of_isExactRegNAOSolution hlam h]

/-- Grid-search Booleanization recovery for regularized BANMF: if $\lambda \ge 0$, $(Y, W, H)$ is
an exact regularized BANMF solution for a `{0, 1}`-matrix $X$, and `0` belongs to both candidate
threshold grids $W_{\mathrm{point}}$ and $H_{\mathrm{point}}$, then any optimal threshold pair
$(\delta_W, \delta_H)$ selected by grid-search Booleanization produces an exact BMF
decomposition. -/
theorem isExactBMFSolution_of_isGridBooleanizationOptimal_of_isExactRegNAOSolution
    [Fintype m] [Fintype n] [Fintype κ]
    {lam : ℝ} (hlam : 0 ≤ lam) {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    {Wpoint Hpoint : Finset ℝ} {δW δH : ℝ}
    (hX : X.IsZeroOne) (hReg : IsExactRegNAOSolution lam X Y W H)
    (h0W : (0 : ℝ) ∈ Wpoint) (h0H : (0 : ℝ) ∈ Hpoint)
    (hopt : IsGridBooleanizationOptimal X W H Wpoint Hpoint δW δH) :
    IsExactBMFSolution X (thresholdMatrix δW W) (thresholdMatrix δH H) :=
  isExactBMFSolution_of_isGridBooleanizationOptimal hX
    (isExactNAOSolution_of_isExactRegNAOSolution hlam hReg) h0W h0H hopt

/-! ### Non-monotonicity of the regularized BANMF update rules -/

private theorem frobenius_norm_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    ‖A‖ = |A 0 0| := by
  have hsq := frobenius_norm_sq A
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton] at hsq
  have hsqrt : ‖A‖ = Real.sqrt (‖A‖ ^ 2) := (Real.sqrt_sq (norm_nonneg A)).symm
  rw [hsqrt, hsq, Real.sqrt_sq_eq_abs]

private theorem sq_norm_hadamard_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    ‖A ⊙ A - A‖ ^ 2 = (A 0 0 ^ 2 - A 0 0) ^ 2 := by
  rw [sq_norm_hadamard_self_sub_self, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Finset.sum_singleton]

private theorem isNAOFeasible_const_fin_one {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    IsNAOFeasible (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ w)
      (Matrix.of fun _ _ : Fin 1 ↦ h) := by
  rw [isNAOFeasible_def, isAuxiliaryFeasible_def]
  refine ⟨⟨fun _ _ _ ↦ by simp, fun _ _ hij ↦ by simp at hij⟩, fun _ _ ↦ hw, fun _ _ ↦ hh⟩

/-- Concrete verification that regularized BANMF does not satisfy the nonincreasing property on
`regNAOObjective`: for every positive regularization parameter $\lambda > 0$, there exist a
nonzero `{0, 1}`-matrix $X$ and an NAO-feasible triple $(Y, W, H)$ with strictly positive factors
$W_{ia} > 0$, $H_{aj} > 0$ (so every update denominator is strictly positive) such that one cycle
of `regBanmfStep lam X` strictly increases `regNAOObjective lam`. -/
theorem exists_regNAOObjective_lt_regBanmfStep {lam : ℝ} (hlam : 0 < lam) :
    ∃ (X Y W H : Matrix (Fin 1) (Fin 1) ℝ),
      X ≠ 0 ∧ X.IsZeroOne ∧ IsNAOFeasible X Y W H ∧
        (∀ i a, 0 < W i a) ∧ (∀ a j, 0 < H a j) ∧
        regNAOObjective lam Y W H <
          regNAOObjective lam (regBanmfStep lam X (Y, W, H)).1
            (regBanmfStep lam X (Y, W, H)).2.1 (regBanmfStep lam X (Y, W, H)).2.2 := by
  set ε : ℝ := 1 / (4000 * (1 + lam) ^ 2) with hε_def
  have h1lam_pos : 0 < 1 + lam := by linarith
  have h1lam_sq_pos : 0 < (1 + lam) ^ 2 := sq_pos_of_pos h1lam_pos
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_lt_one : ε < 1 := by
    rw [hε_def, div_lt_one (by positivity)]
    nlinarith
  set w : ℝ := 1 + ε with hw_def
  set h : ℝ := w⁻¹ with hh_def
  have hw_gt_one : 1 < w := by rw [hw_def]; linarith
  have hw_pos : 0 < w := by linarith
  have hw_lt_two : w < 2 := by rw [hw_def]; linarith
  have hh_pos : 0 < h := by rw [hh_def]; exact inv_pos.mpr hw_pos
  have hh_lt_one : h < 1 := by rw [hh_def]; exact inv_lt_one_of_one_lt₀ hw_gt_one
  have hh_gt_half : (1 / 2 : ℝ) < h := by
    rw [hh_def, one_div]
    exact inv_strictAnti₀ hw_pos hw_lt_two
  have hwh : w * h = 1 := by rw [hh_def]; exact mul_inv_cancel₀ hw_pos.ne'
  have hw2_lt : w ^ 2 < 4 := by nlinarith only [hw_pos, hw_lt_two]
  have hw3_lt : w ^ 3 < 8 := by
    have hpow : w ^ 3 = w * w ^ 2 := by ring
    nlinarith only [hpow, hw_pos, hw_lt_two, hw2_lt]
  have hw4_lt : w ^ 4 < 16 := by
    have hpow : w ^ 4 = w * w ^ 3 := by ring
    nlinarith only [hpow, hw_pos, hw_lt_two, hw3_lt]
  have hh2_lt : h ^ 2 < 1 := by nlinarith only [hh_pos, hh_lt_one]
  have hh3_lt : h ^ 3 < 1 := by
    have hpow : h ^ 3 = h * h ^ 2 := by ring
    nlinarith only [hpow, hh_pos, hh_lt_one, hh2_lt]
  have hh4_lt : h ^ 4 < 1 := by
    have hpow : h ^ 4 = h * h ^ 3 := by ring
    nlinarith only [hpow, hh_pos, hh_lt_one, hh3_lt]
  have hh2_gt : (1 / 4 : ℝ) < h ^ 2 := by nlinarith only [hh_gt_half]
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ w
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ h
  have hX_ne : X ≠ 0 := by
    intro h0
    have h1 := congr_fun (congr_fun h0 0) 0
    simp [X] at h1
  refine ⟨X, Y, W, H, hX_ne, fun _ _ ↦ Or.inr rfl,
    isNAOFeasible_const_fin_one hw_pos.le hh_pos.le,
    fun _ _ ↦ hw_pos, fun _ _ ↦ hh_pos, ?_⟩
  set D₁ : ℝ := h + 2 * lam * w ^ 3 + lam * w ^ 2 with hD₁_def
  have hD₁_pos : 0 < D₁ := by rw [hD₁_def]; positivity
  set w' : ℝ := w * ((h + 3 * lam * w ^ 2) / D₁) with hw'_def
  have hw'_pos : 0 < w' := by rw [hw'_def]; positivity
  have hw'_lt_w : w' < w := by
    rw [hw'_def]
    have hcube : w ^ 2 < w ^ 3 := by
      have hdiff : w ^ 3 - w ^ 2 = w ^ 2 * (w - 1) := by ring
      have hpos : 0 < w ^ 2 * (w - 1) := mul_pos (sq_pos_of_pos hw_pos) (by linarith)
      linarith
    have hnum_lt : h + 3 * lam * w ^ 2 < D₁ := by rw [hD₁_def]; nlinarith only [hlam, hcube]
    have hrat_lt : (h + 3 * lam * w ^ 2) / D₁ < 1 := (div_lt_one hD₁_pos).mpr hnum_lt
    nlinarith only [hw_pos, hrat_lt]
  have hw'_lt_two : w' < 2 := lt_trans hw'_lt_w hw_lt_two
  set D₂ : ℝ := w' ^ 2 * h + 2 * lam * h ^ 3 + lam * h ^ 2 with hD₂_def
  have hD₂_pos : 0 < D₂ := by rw [hD₂_def]; positivity
  set h' : ℝ := h * ((w' + 3 * lam * h ^ 2) / D₂) with hh'_def
  have hW'_eq : regNmfUpdateW lam Y W H = Matrix.of fun _ _ ↦ w' := by
    ext i a; fin_cases i; fin_cases a
    rw [regNmfUpdateW_apply]
    simp only [Matrix.of_apply, Y, W, H, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply, one_mul]
    rw [hw'_def, hD₁_def]
    have hwh2 : w * h * h = h := by rw [hwh, one_mul]
    rw [hwh2]
  have hH'_eq : regNmfUpdateH lam Y (Matrix.of fun _ _ ↦ w') H = Matrix.of fun _ _ ↦ h' := by
    ext a j; fin_cases a; fin_cases j
    rw [regNmfUpdateH_apply]
    simp only [Matrix.of_apply, Y, H, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply, mul_one]
    rw [hh'_def, hD₂_def]
    ring
  have h3wh_ident :
      3 * (w' * h) - 1 - 2 * h = 2 * ε * (1 - lam * w ^ 3 * ε) / (w ^ 2 * D₁) := by
    have hwh'_eq : w' * h = (h + 3 * lam * w ^ 2) / D₁ := by
      rw [hw'_def]
      calc
        w * ((h + 3 * lam * w ^ 2) / D₁) * h =
            (w * h) * ((h + 3 * lam * w ^ 2) / D₁) := by ring
        _ = (h + 3 * lam * w ^ 2) / D₁ := by rw [hwh, one_mul]
    rw [hwh'_eq, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hw_pos.ne') hD₁_pos.ne')]
    have hstep1 :
        (3 * ((h + 3 * lam * w ^ 2) / D₁) - 1 - 2 * h) * (w ^ 2 * D₁) =
          3 * w ^ 2 * h + 9 * lam * w ^ 4 - (w ^ 2 + 2 * w ^ 2 * h) * D₁ := by
      field_simp [hD₁_pos.ne']
      ring
    have hw2h : w ^ 2 * h = w := by
      calc
        w ^ 2 * h = w * (w * h) := by ring
        _ = w := by rw [hwh, mul_one]
    have hw2h2 : w ^ 2 * h ^ 2 = 1 := by
      calc
        w ^ 2 * h ^ 2 = (w * h) ^ 2 := by ring
        _ = 1 := by rw [hwh]; norm_num
    rw [hstep1, hD₁_def]
    calc
      3 * w ^ 2 * h + 9 * lam * w ^ 4 -
          (w ^ 2 + 2 * w ^ 2 * h) * (h + 2 * lam * w ^ 3 + lam * w ^ 2) =
          3 * (w ^ 2 * h) + 9 * lam * w ^ 4 - (w ^ 2 * h) - 2 * lam * w ^ 5 - lam * w ^ 4 -
            2 * (w ^ 2 * h ^ 2) - 4 * lam * w ^ 3 * (w ^ 2 * h) -
              2 * lam * w ^ 2 * (w ^ 2 * h) := by ring
      _ = 3 * w + 9 * lam * w ^ 4 - w - 2 * lam * w ^ 5 - lam * w ^ 4 -
            2 * 1 - 4 * lam * w ^ 3 * w - 2 * lam * w ^ 2 * w := by rw [hw2h, hw2h2]
      _ = 2 * (w - 1) * (1 - lam * w ^ 3 * (w - 1)) := by ring
      _ = 2 * ε * (1 - lam * w ^ 3 * ε) := by rw [hw_def]; ring
  have hlam_eps : lam * w ^ 3 * ε < 1 / 2 := by
    have hlam_lt : lam < (1 + lam) ^ 2 := by nlinarith only [hlam]
    have h1 : lam * w ^ 3 < (1 + lam) ^ 2 * 8 :=
      mul_lt_mul hlam_lt hw3_lt.le (by positivity) h1lam_sq_pos.le
    have hle : lam * w ^ 3 * ε < (1 + lam) ^ 2 * 8 * ε :=
      mul_lt_mul_of_pos_right h1 hε_pos
    have hval : (1 + lam) ^ 2 * 8 * ε = 8 / 4000 := by
      rw [hε_def]
      field_simp [h1lam_pos.ne']
    linarith
  have hw2D₁_lt : w ^ 2 * D₁ < 80 * (1 + lam) := by
    have hwD₁_eq : w * D₁ = 1 + 2 * lam * w ^ 4 + lam * w ^ 3 := by
      rw [hD₁_def]
      calc
        w * (h + 2 * lam * w ^ 3 + lam * w ^ 2) =
            w * h + 2 * lam * w ^ 4 + lam * w ^ 3 := by ring
        _ = 1 + 2 * lam * w ^ 4 + lam * w ^ 3 := by rw [hwh]
    have hwD₁_lt : w * D₁ < 40 * (1 + lam) := by
      rw [hwD₁_eq]
      nlinarith only [hlam, hw3_lt, hw4_lt]
    have hmul : w * (w * D₁) < 2 * (40 * (1 + lam)) :=
      mul_lt_mul hw_lt_two hwD₁_lt.le (mul_pos hw_pos hD₁_pos) (by norm_num)
    linarith [show w ^ 2 * D₁ = w * (w * D₁) by ring]
  have h3wh_lb : ε / (80 * (1 + lam)) < 3 * (w' * h) - 1 - 2 * h := by
    rw [h3wh_ident]
    have hnum_gt : ε < 2 * ε * (1 - lam * w ^ 3 * ε) := by nlinarith only [hε_pos, hlam_eps]
    have hw2D₁_pos : 0 < w ^ 2 * D₁ := mul_pos (sq_pos_of_pos hw_pos) hD₁_pos
    calc
      ε / (80 * (1 + lam)) < ε / (w ^ 2 * D₁) :=
        div_lt_div_of_pos_left hε_pos hw2D₁_pos hw2D₁_lt
      _ < 2 * ε * (1 - lam * w ^ 3 * ε) / (w ^ 2 * D₁) :=
        div_lt_div_of_pos_right hnum_gt hw2D₁_pos
  have hwh'_sub_one :
      w' * h' - 1 = lam * h ^ 2 * (3 * (w' * h) - 1 - 2 * h) / D₂ := by
    rw [hh'_def, hD₂_def]
    have hD₂_ne : w' ^ 2 * h + 2 * lam * h ^ 3 + lam * h ^ 2 ≠ 0 := by
      simpa [hD₂_def] using hD₂_pos.ne'
    field_simp [hD₂_ne]
    ring
  have hD₂_lt : D₂ < 4 * (1 + lam) := by
    rw [hD₂_def]
    have hw'2_lt : w' ^ 2 < 4 := by nlinarith only [hw'_pos, hw'_lt_two]
    have hw'2h_lt : w' ^ 2 * h < 4 := by nlinarith only [hw'2_lt, hh_pos, hh_lt_one]
    nlinarith only [hlam, hw'2h_lt, hh2_lt, hh3_lt]
  have hwh'_lb : lam * ε / (1280 * (1 + lam) ^ 2) < w' * h' - 1 := by
    rw [hwh'_sub_one]
    have h1 : lam * (1 / 4) < lam * h ^ 2 := mul_lt_mul_of_pos_left hh2_gt hlam
    have hq_pos : 0 < ε / (80 * (1 + lam)) := div_pos hε_pos (by positivity)
    have hnum_gt : lam * (1 / 4) * (ε / (80 * (1 + lam))) <
        lam * h ^ 2 * (3 * (w' * h) - 1 - 2 * h) :=
      mul_lt_mul h1 h3wh_lb.le hq_pos (by positivity)
    have hstep1 : lam * (1 / 4) * (ε / (80 * (1 + lam))) / (4 * (1 + lam)) <
        lam * h ^ 2 * (3 * (w' * h) - 1 - 2 * h) / D₂ := by
      calc
        lam * (1 / 4) * (ε / (80 * (1 + lam))) / (4 * (1 + lam)) <
            lam * (1 / 4) * (ε / (80 * (1 + lam))) / D₂ :=
          div_lt_div_of_pos_left (mul_pos (by positivity) hq_pos) hD₂_pos hD₂_lt
        _ < lam * h ^ 2 * (3 * (w' * h) - 1 - 2 * h) / D₂ :=
          div_lt_div_of_pos_right hnum_gt hD₂_pos
    have hsim : lam * (1 / 4) * (ε / (80 * (1 + lam))) / (4 * (1 + lam)) =
        lam * ε / (1280 * (1 + lam) ^ 2) := by
      field_simp [h1lam_pos.ne']
      ring
    rwa [hsim] at hstep1
  have hwh'_gt_one : 1 < w' * h' := by
    have hpos : 0 < lam * ε / (1280 * (1 + lam) ^ 2) := by positivity
    linarith
  have hY'_eq :
      updateAuxiliaryY X Y (Matrix.of fun _ _ : Fin 1 ↦ w') (Matrix.of fun _ _ : Fin 1 ↦ h') =
        Y := by
    ext i j; fin_cases i; fin_cases j
    rw [updateAuxiliaryY_apply]
    simp only [X, Y, Matrix.of_apply, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_one,
      Fintype.card_unique, Nat.cast_one, clampAuxiliaryEntry_def]
    split_ifs <;> linarith
  have hstep : regBanmfStep lam X (Y, W, H) =
      (Y, Matrix.of fun _ _ ↦ w', Matrix.of fun _ _ ↦ h') := by
    rw [regBanmfStep_def]
    dsimp only
    rw [hW'_eq, hH'_eq, hY'_eq]
  rw [hstep]
  dsimp only
  have hinit_nao : ‖Y - W * H‖ = 0 := by
    rw [frobenius_norm_fin_one]
    simp [Y, W, H, Matrix.mul_apply, hwh]
  have hinit_penW : ‖W ⊙ W - W‖ ^ 2 = w ^ 2 * ε ^ 2 := by
    rw [sq_norm_hadamard_fin_one]
    simp only [W, Matrix.of_apply]
    rw [hw_def]
    ring
  have hinit_penH : ‖H ⊙ H - H‖ ^ 2 = h ^ 4 * ε ^ 2 := by
    rw [sq_norm_hadamard_fin_one]
    simp only [H, Matrix.of_apply]
    have hsub : h ^ 2 - h = -(h ^ 2 * ε) := by
      have h1h : h - 1 = -(h * ε) := by
        calc
          h - 1 = h - w * h := by rw [hwh]
          _ = -(h * ε) := by rw [hw_def]; ring
      calc
        h ^ 2 - h = h * (h - 1) := by ring
        _ = h * (-(h * ε)) := by rw [h1h]
        _ = -(h ^ 2 * ε) := by ring
    rw [hsub]
    ring
  have hinit_ub : regNAOObjective lam Y W H < lam * ε / (1280 * (1 + lam) ^ 2) := by
    rw [regNAOObjective_def, hinit_nao, hinit_penW, hinit_penH, zero_add]
    have hsum_lt : (1 / 2) * lam * (w ^ 2 * ε ^ 2) + (1 / 2) * lam * (h ^ 4 * ε ^ 2) <
        (5 / 2) * lam * ε ^ 2 := by
      have hlε2 : 0 < lam * ε ^ 2 := mul_pos hlam (sq_pos_of_pos hε_pos)
      have hcoeff : (1 / 2) * (w ^ 2 + h ^ 4) < 5 / 2 := by linarith only [hw2_lt, hh4_lt]
      have hlhs : (1 / 2) * lam * (w ^ 2 * ε ^ 2) + (1 / 2) * lam * (h ^ 4 * ε ^ 2) =
          (1 / 2) * (w ^ 2 + h ^ 4) * (lam * ε ^ 2) := by ring
      rw [hlhs]
      nlinarith only [hlε2, hcoeff]
    have h52 : (5 / 2) * lam * ε ^ 2 = lam * ε / (1600 * (1 + lam) ^ 2) := by
      rw [hε_def]
      field_simp [h1lam_pos.ne']
      ring
    have h1600 : lam * ε / (1600 * (1 + lam) ^ 2) < lam * ε / (1280 * (1 + lam) ^ 2) := by
      apply div_lt_div_of_pos_left (mul_pos hlam hε_pos) (by positivity)
      nlinarith only [h1lam_sq_pos]
    linarith only [hsum_lt, h52, h1600]
  have hfinal_nao :
      naoObjective Y (Matrix.of fun _ _ : Fin 1 ↦ w') (Matrix.of fun _ _ : Fin 1 ↦ h') =
        w' * h' - 1 := by
    rw [naoObjective_def, frobenius_norm_fin_one]
    simp only [Y, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one]
    rw [abs_of_neg (by linarith only [hwh'_gt_one])]
    ring
  calc
    regNAOObjective lam Y W H < lam * ε / (1280 * (1 + lam) ^ 2) := hinit_ub
    _ < w' * h' - 1 := hwh'_lb
    _ = naoObjective Y (Matrix.of fun _ _ ↦ w') (Matrix.of fun _ _ ↦ h') := hfinal_nao.symm
    _ ≤ regNAOObjective lam Y (Matrix.of fun _ _ ↦ w') (Matrix.of fun _ _ ↦ h') :=
      naoObjective_le_regNAOObjective hlam.le Y _ _

/-- Concrete verification with strictly positive initial factors $W_{ia} > 0$, $H_{aj} > 0$ that
regularized BANMF can also strictly increase the unregularized reconstruction error
`naoObjective`. -/
theorem exists_naoObjective_lt_regBanmfStep :
    ∃ (lam : ℝ) (X Y W H : Matrix (Fin 1) (Fin 1) ℝ),
      0 < lam ∧ X ≠ 0 ∧ X.IsZeroOne ∧ IsNAOFeasible X Y W H ∧
        (∀ i a, 0 < W i a) ∧ (∀ a j, 0 < H a j) ∧
        naoObjective Y W H <
          naoObjective (regBanmfStep lam X (Y, W, H)).1
            (regBanmfStep lam X (Y, W, H)).2.1 (regBanmfStep lam X (Y, W, H)).2.2 := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  have hX_ne : X ≠ 0 := by
    intro h0
    have h1 := congr_fun (congr_fun h0 0) 0
    simp [X] at h1
  refine ⟨1, X, Y, W, H, zero_lt_one, hX_ne, fun _ _ ↦ Or.inr rfl,
    isNAOFeasible_const_fin_one (by norm_num) (by norm_num),
    fun _ _ ↦ by norm_num [W], fun _ _ ↦ by norm_num [H], ?_⟩
  have hinit0 : naoObjective Y W H = 0 := by
    rw [naoObjective_def, frobenius_norm_fin_one]; simp [Y, W, H, Matrix.mul_apply]
  let W' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 11 / 20
  have hW' : regNmfUpdateW 1 Y W H = W' := by
    ext i a; fin_cases i; fin_cases a
    rw [regNmfUpdateW_apply]; simp [Y, W, H, W', Matrix.mul_apply]; norm_num
  let H' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 5020 / 4121
  have hH' : regNmfUpdateH 1 Y W' H = H' := by
    ext a j; fin_cases a; fin_cases j
    rw [regNmfUpdateH_apply]; simp [Y, W', H, H', Matrix.mul_apply, Function.swap]; norm_num
  have hY' : updateAuxiliaryY X Y W' H' = Y := by
    ext i j; fin_cases i; fin_cases j
    rw [updateAuxiliaryY_apply]; simp [X, Y, W', H', Matrix.mul_apply, clampAuxiliaryEntry_def]
    norm_num
  rw [hinit0, regBanmfStep_def]
  dsimp only
  rw [hW', hH', hY', naoObjective_def, frobenius_norm_fin_one]
  simp [Y, W', H', Matrix.mul_apply]
  norm_num

end Papers.arxiv_2106_04708
