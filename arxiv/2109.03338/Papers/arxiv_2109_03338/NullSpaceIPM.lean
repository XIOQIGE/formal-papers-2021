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

public import PaperLib.Optimization.InteriorPoint.StandardFormQP

/-!
# Null-Space Method Based Primal–Dual Interior-Point Method

This module formalizes Section 3 (``) and the associated convergence-criterion
analysis for Algorithm 1 of Kai Pfeiffer and Ludovic Righetti (`arXiv:2109.03338`).

Over finite index types `n`, `m_e`, `m_i`, the primal–dual interior-point formulation treats the
convex quadratic program
$$\min_y \tfrac{1}{2} y^\top H y + g^\top y \quad \text{s.t.} \quad A_e y = b_e,\; A_i y \ge b_i$$
with inequality slacks $w_i \ge 0$, multipliers $\lambda_e, \lambda_i$, and barrier parameter
$\sigma \mu$. Note that a Section 2 MPC objective $y^\top H_{\mathrm{MPC}} y + g^\top y$ maps into
this form via $H = 2 \cdot H_{\mathrm{MPC}}$.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- **KKT system, feasibility, and linearized Newton equations**:
  `kktK1`, `kktK2`, `kktK3`, `kktK4`, `IsKKTZero`, `IsInequalityFeas`, `IsLinearizedKKTStep`.
- **Augmented KKT system, SPD matrices, and predictor/corrector right-hand sides**:
  `phiMatrix`, `isSymm_phiMatrix`, `posDef_phiMatrix_of_posDef`, `posDef_projectedPhi`,
  `posDef_projectedPhi_of_posDef`, `ipmAugmentedMat`, `isSymm_ipmAugmentedMat`,
  `isUnit_ipmAugmentedMat`, `predictorF`, `correctorF`, `rhsR1FromF`, `rhsR1Raw`, `rhsR2`,
  `rhsR1Raw_predictor_eq`, `rhsR1Raw_corrector_eq`, `IsAugmentedStep`,
  `isLinearizedKKTStep_iff_isAugmentedStep`, `existsUnique_isAugmentedStep`.
- **Classical and projected normal equations & dual recovery**:
  `IsClassicalNormalStep`, `isAugmentedStep_iff_isClassicalNormalStep`,
  `existsUnique_classicalNormalStep`, `IsProjectedNormalStep`, `IsDualRecoveryStep`,
  `nullSpace_rhsR1FromF_eq`, `nullSpace_rhsR1FromF_eq_of_lamE`, `eqFeasible_add_smul_nullSpace`,
  `isAugmentedStep_iff_isProjectedNormalStep`,
  `isAugmentedStep_rhsR2_iff_existsUnique_projectedNormalStep`, `existsUnique_projectedNormalStep`,
  `exists_isDualRecoveryStep_of_isProjectedNormalStep`, `existsUnique_isDualRecoveryStep`,
  `unique_isDualRecoveryStep`.
- **Convergence-criterion discrepancy and sharp repair**:
  `predictor_projected_r1_zero_non_kkt_witness`,
  `predictor_projected_r1_zero_infeasible_witness`,
  `predictor_projected_r1_bounded_below_along_kkt_limit`,
  `exists_lamE_isKKTZero_iff_nullSpace_kkt`,
  `exists_isProjectedNormalStep_and_isAugmentedStep_fin_two`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`, Section 3
`` lines 188–350, and Algorithm 1 lines 641–642, 658):
- ``: `kktK1`, `kktK2`, `kktK3`, `kktK4`, `IsKKTZero`.
- ``: `IsInequalityFeas`.
- ``: `phiMatrix`, `ipmAugmentedMat`, `rhsR1Raw`, `rhsR1FromF`, `rhsR2`,
  `IsLinearizedKKTStep`, `IsAugmentedStep`, `isLinearizedKKTStep_iff_isAugmentedStep`,
  `isSymm_ipmAugmentedMat`, `isUnit_ipmAugmentedMat`.
- ``: `predictorF`, `rhsR1Raw_predictor_eq`.
- ``: `correctorF`, `rhsR1Raw_corrector_eq`.
- ``: `IsClassicalNormalStep`, `isAugmentedStep_iff_isClassicalNormalStep`,
  `existsUnique_classicalNormalStep`.
- `` and ``: `eqFeasible_add_smul_nullSpace`,
  `isAugmentedStep_iff_isProjectedNormalStep`.
- ``: `IsProjectedNormalStep`, `posDef_projectedPhi`,
  `existsUnique_projectedNormalStep`, `nullSpace_rhsR1FromF_eq`.
- ``: `IsDualRecoveryStep`,
  `exists_isDualRecoveryStep_of_isProjectedNormalStep`, `existsUnique_isDualRecoveryStep`,
  `unique_isDualRecoveryStep`.

## Formalization Notes

Section 3 (line 349) and Algorithm 1 (lines 641–642, 658) of `mpcIntPt.tex` (`arXiv:2109.03338`)
replace the KKT convergence check $\Vert K \Vert < \epsilon$ by $\Vert N^\top r_1 \Vert < \epsilon$
evaluated with the predictor vector $F$ from ``. On strictly interior points
with $w_i = A_i y - b_i > 0$, one has $F = 0$ identically regardless of $\lambda_i > 0$, so
$N^\top r_1 = 0$ holds at points with $\lambda_i \odot w_i > 0$
(`predictor_projected_r1_zero_non_kkt_witness`) as well as at inequality-infeasible points
$A_i y - b_i < 0$ (`predictor_projected_r1_zero_infeasible_witness`). Conversely, along an
equality-feasible sequence converging to an active-constraint KKT point, $N^\top r_1$ with
predictor $F$ can remain constant and nonzero
(`predictor_projected_r1_bounded_below_along_kkt_limit`).
The sharp dual-multiplier-free characterization is given by
`exists_lamE_isKKTZero_iff_nullSpace_kkt`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2109_03338

/-! ### 1. KKT System, Feasibility Conditions, and Linearized Newton Equations -/

section KKT4AndFeas

variable {m_i : Type*}

/-- Fourth KKT perturbed-complementarity residual `k_4 j = lamI j * wI j - sigMu`, where
`sigMu = σ * μ`. -/
noncomputable def kktK4 (lamI wI : m_i → ℝ) (sigMu : ℝ) : m_i → ℝ :=
  fun j ↦ lamI j * wI j - sigMu

/-- Definitional unfolding of `kktK4`. -/
theorem kktK4_def (lamI wI : m_i → ℝ) (sigMu : ℝ) :
    kktK4 lamI wI sigMu = fun j ↦ lamI j * wI j - sigMu := rfl

@[simp, grind =] theorem kktK4_apply (lamI wI : m_i → ℝ) (sigMu : ℝ) (j : m_i) :
    kktK4 lamI wI sigMu j = lamI j * wI j - sigMu := rfl

/-- `kktK4 lamI wI sigMu = 0` if and only if `lamI j * wI j = sigMu` for all `j`. -/
theorem kktK4_eq_zero_iff {lamI wI : m_i → ℝ} {sigMu : ℝ} :
    kktK4 lamI wI sigMu = 0 ↔ ∀ j, lamI j * wI j = sigMu := by
  simp only [kktK4_def, funext_iff, Pi.zero_apply, sub_eq_zero]

/-- Nonnegativity feasibility conditions `w_i ≥ 0` and `λ_i ≥ 0` for the inequality slacks and
dual multipliers. -/
def IsInequalityFeas (lamI wI : m_i → ℝ) : Prop := (∀ j, 0 ≤ wI j) ∧ (∀ j, 0 ≤ lamI j)

/-- Definitional unfolding of `IsInequalityFeas`. -/
theorem isInequalityFeas_def (lamI wI : m_i → ℝ) :
    IsInequalityFeas lamI wI = ((∀ j, 0 ≤ wI j) ∧ (∀ j, 0 ≤ lamI j)) := rfl

@[simp, grind =] theorem isInequalityFeas_iff {lamI wI : m_i → ℝ} :
    IsInequalityFeas lamI wI ↔ (∀ j, 0 ≤ wI j) ∧ (∀ j, 0 ≤ lamI j) := Iff.rfl

/-- Every slack coordinate in `IsInequalityFeas` is nonnegative. -/
theorem IsInequalityFeas.wI_nonneg {lamI wI : m_i → ℝ} (h : IsInequalityFeas lamI wI) (j : m_i) :
    0 ≤ wI j := h.1 j

/-- Every multiplier coordinate in `IsInequalityFeas` is nonnegative. -/
theorem IsInequalityFeas.lamI_nonneg {lamI wI : m_i → ℝ} (h : IsInequalityFeas lamI wI) (j : m_i) :
    0 ≤ lamI j := h.2 j

end KKT4AndFeas

section KKT2

variable {n m_e : Type*} [Fintype n]

/-- Second KKT equality-constraint residual `k_2 = b_e - A_e *ᵥ y`. -/
noncomputable def kktK2 (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (y : n → ℝ) : m_e → ℝ :=
  b_e - A_e *ᵥ y

/-- Definitional unfolding of `kktK2`. -/
theorem kktK2_def (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (y : n → ℝ) :
    kktK2 A_e b_e y = b_e - A_e *ᵥ y := rfl

@[simp, grind =] theorem kktK2_apply (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (y : n → ℝ)
    (i : m_e) : kktK2 A_e b_e y i = b_e i - (A_e *ᵥ y) i := rfl

/-- `kktK2 A_e b_e y = 0` if and only if `A_e *ᵥ y = b_e`. -/
theorem kktK2_eq_zero_iff {A_e : Matrix m_e n ℝ} {b_e : m_e → ℝ} {y : n → ℝ} :
    kktK2 A_e b_e y = 0 ↔ A_e *ᵥ y = b_e := by
  rw [kktK2_def, sub_eq_zero, eq_comm]

/-- `kktK2` coincides with `Optimization.InteriorPoint.primalResidual`. -/
theorem kktK2_eq_primalResidual (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (y : n → ℝ) :
    kktK2 A_e b_e y = Optimization.InteriorPoint.primalResidual A_e b_e y := by
  rw [kktK2_def, Optimization.InteriorPoint.primalResidual_def]

end KKT2

section KKT3

variable {n m_i : Type*} [Fintype n]

/-- Third KKT inequality-slack residual `k_3 = b_i - A_i *ᵥ y + wI`. -/
noncomputable def kktK3 (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (wI : m_i → ℝ) :
    m_i → ℝ := b_i - A_i *ᵥ y + wI

/-- Definitional unfolding of `kktK3`. -/
theorem kktK3_def (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (wI : m_i → ℝ) :
    kktK3 A_i b_i y wI = b_i - A_i *ᵥ y + wI := rfl

@[simp, grind =] theorem kktK3_apply (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ)
    (wI : m_i → ℝ) (j : m_i) : kktK3 A_i b_i y wI j = b_i j - (A_i *ᵥ y) j + wI j := rfl

/-- `kktK3 A_i b_i y wI = 0` if and only if `wI = A_i *ᵥ y - b_i`. -/
theorem kktK3_eq_zero_iff {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ} {y : n → ℝ} {wI : m_i → ℝ} :
    kktK3 A_i b_i y wI = 0 ↔ wI = A_i *ᵥ y - b_i := by
  rw [kktK3_def, funext_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  constructor <;> intro h <;> linarith

end KKT3

section KKT1AndLinearized

variable {n m_e m_i : Type*} [Fintype n] [Fintype m_e] [Fintype m_i]

/-- First KKT stationarity residual `k_1 = H *ᵥ y + g - A_eᵀ *ᵥ lamE - A_iᵀ *ᵥ lamI` for the QP
`1/2 yᵀ H y + gᵀ y` subject to `A_e y = b_e` and `A_i y ≥ b_i`. Note that an unscaled MPC
objective `yᵀ H_MPC y + gᵀ y` corresponds to `H = 2 • H_MPC`. -/
noncomputable def kktK1 (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (lamI : m_i → ℝ) : n → ℝ :=
  H *ᵥ y + g - A_eᵀ *ᵥ lamE - A_iᵀ *ᵥ lamI

/-- Definitional unfolding of `kktK1`. -/
theorem kktK1_def (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ) (A_i : Matrix m_i n ℝ)
    (y : n → ℝ) (lamE : m_e → ℝ) (lamI : m_i → ℝ) :
    kktK1 H g A_e A_i y lamE lamI = H *ᵥ y + g - A_eᵀ *ᵥ lamE - A_iᵀ *ᵥ lamI := rfl

@[simp, grind =] theorem kktK1_apply (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (lamI : m_i → ℝ) (i : n) :
    kktK1 H g A_e A_i y lamE lamI i =
      (H *ᵥ y) i + g i - (A_eᵀ *ᵥ lamE) i - (A_iᵀ *ᵥ lamI) i := rfl

/-- Vanishing of the full KKT residual vector `K = (k_1, k_2, k_3, k_4)` at `(y, lamE, lamI, wI)`
with barrier target `sigMu = σ * μ`. -/
def IsKKTZero (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ)
    (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ)
    (lamI wI : m_i → ℝ) (sigMu : ℝ) : Prop :=
  kktK1 H g A_e A_i y lamE lamI = 0 ∧ kktK2 A_e b_e y = 0 ∧
    kktK3 A_i b_i y wI = 0 ∧ kktK4 lamI wI sigMu = 0

/-- Definitional unfolding of `IsKKTZero`. -/
theorem isKKTZero_def (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ)
    (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ)
    (lamI wI : m_i → ℝ) (sigMu : ℝ) :
    IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu =
      (kktK1 H g A_e A_i y lamE lamI = 0 ∧ kktK2 A_e b_e y = 0 ∧
        kktK3 A_i b_i y wI = 0 ∧ kktK4 lamI wI sigMu = 0) := rfl

@[simp, grind =] theorem isKKTZero_iff {H : Matrix n n ℝ} {g : n → ℝ} {A_e : Matrix m_e n ℝ}
    {b_e : m_e → ℝ} {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ} {y : n → ℝ} {lamE : m_e → ℝ}
    {lamI wI : m_i → ℝ} {sigMu : ℝ} :
    IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu ↔
      kktK1 H g A_e A_i y lamE lamI = 0 ∧ kktK2 A_e b_e y = 0 ∧
        kktK3 A_i b_i y wI = 0 ∧ kktK4 lamI wI sigMu = 0 := Iff.rfl

/-- First KKT residual vanishes for a solution of `IsKKTZero`. -/
theorem IsKKTZero.k1_eq_zero {H : Matrix n n ℝ} {g : n → ℝ} {A_e : Matrix m_e n ℝ}
    {b_e : m_e → ℝ} {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ} {y : n → ℝ} {lamE : m_e → ℝ}
    {lamI wI : m_i → ℝ} {sigMu : ℝ} (h : IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu) :
    kktK1 H g A_e A_i y lamE lamI = 0 := h.1

/-- Second KKT residual vanishes for a solution of `IsKKTZero`. -/
theorem IsKKTZero.k2_eq_zero {H : Matrix n n ℝ} {g : n → ℝ} {A_e : Matrix m_e n ℝ}
    {b_e : m_e → ℝ} {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ} {y : n → ℝ} {lamE : m_e → ℝ}
    {lamI wI : m_i → ℝ} {sigMu : ℝ} (h : IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu) :
    kktK2 A_e b_e y = 0 := h.2.1

/-- Third KKT residual vanishes for a solution of `IsKKTZero`. -/
theorem IsKKTZero.k3_eq_zero {H : Matrix n n ℝ} {g : n → ℝ} {A_e : Matrix m_e n ℝ}
    {b_e : m_e → ℝ} {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ} {y : n → ℝ} {lamE : m_e → ℝ}
    {lamI wI : m_i → ℝ} {sigMu : ℝ} (h : IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu) :
    kktK3 A_i b_i y wI = 0 := h.2.2.1

/-- Fourth KKT residual vanishes for a solution of `IsKKTZero`. -/
theorem IsKKTZero.k4_eq_zero {H : Matrix n n ℝ} {g : n → ℝ} {A_e : Matrix m_e n ℝ}
    {b_e : m_e → ℝ} {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ} {y : n → ℝ} {lamE : m_e → ℝ}
    {lamI wI : m_i → ℝ} {sigMu : ℝ} (h : IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu) :
    kktK4 lamI wI sigMu = 0 := h.2.2.2

/-- Full 4-block linearized Newton system `∇_q K Δq = (-k_1, -k_2, -k_3, -k4rhs)` unifying the
predictor (`k4rhs = fun j ↦ lamI j * wI j`) and corrector
(`k4rhs = fun j ↦ lamI j * wI j - sigMu + dLamI_aff j * dWI_aff j`) steps. -/
def IsLinearizedKKTStep (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ)
    (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ)
    (lamI wI k4rhs : m_i → ℝ) (dX : n → ℝ) (dLamE : m_e → ℝ) (dLamI dWI : m_i → ℝ) : Prop :=
  H *ᵥ dX - A_eᵀ *ᵥ dLamE - A_iᵀ *ᵥ dLamI = -(kktK1 H g A_e A_i y lamE lamI) ∧
    (-A_e) *ᵥ dX = -(kktK2 A_e b_e y) ∧ (-A_i) *ᵥ dX + dWI = -(kktK3 A_i b_i y wI) ∧
    (fun j ↦ wI j * dLamI j + lamI j * dWI j) = -k4rhs

/-- Definitional unfolding of `IsLinearizedKKTStep`. -/
theorem isLinearizedKKTStep_def (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ)
    (lamI wI k4rhs : m_i → ℝ) (dX : n → ℝ) (dLamE : m_e → ℝ) (dLamI dWI : m_i → ℝ) :
    IsLinearizedKKTStep H g A_e b_e A_i b_i y lamE lamI wI k4rhs dX dLamE dLamI dWI =
      (H *ᵥ dX - A_eᵀ *ᵥ dLamE - A_iᵀ *ᵥ dLamI = -(kktK1 H g A_e A_i y lamE lamI) ∧
        (-A_e) *ᵥ dX = -(kktK2 A_e b_e y) ∧ (-A_i) *ᵥ dX + dWI = -(kktK3 A_i b_i y wI) ∧
        (fun j ↦ wI j * dLamI j + lamI j * dWI j) = -k4rhs) := rfl

@[simp, grind =] theorem isLinearizedKKTStep_iff {H : Matrix n n ℝ} {g : n → ℝ}
    {A_e : Matrix m_e n ℝ} {b_e : m_e → ℝ} {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ}
    {y : n → ℝ} {lamE : m_e → ℝ} {lamI wI k4rhs : m_i → ℝ}
    {dX : n → ℝ} {dLamE : m_e → ℝ} {dLamI dWI : m_i → ℝ} :
    IsLinearizedKKTStep H g A_e b_e A_i b_i y lamE lamI wI k4rhs dX dLamE dLamI dWI ↔
      H *ᵥ dX - A_eᵀ *ᵥ dLamE - A_iᵀ *ᵥ dLamI = -(kktK1 H g A_e A_i y lamE lamI) ∧
        (-A_e) *ᵥ dX = -(kktK2 A_e b_e y) ∧ (-A_i) *ᵥ dX + dWI = -(kktK3 A_i b_i y wI) ∧
        (fun j ↦ wI j * dLamI j + lamI j * dWI j) = -k4rhs := Iff.rfl

end KKT1AndLinearized

/-! ### 2. Augmented KKT Matrix, SPD Properties, and Predictor/Corrector RHS -/

section PhiMatrix

variable {n m_i : Type*}

/-- Barrier-regularized Hessian `Φ = H + A_iᵀ * W_i⁻¹ Λ_i * A_i`, constructed using
`Optimization.InteriorPoint.ipmScalingInvDiag wI lamI`. -/
noncomputable def phiMatrix [Fintype m_i] [DecidableEq m_i]
    (H : Matrix n n ℝ) (A_i : Matrix m_i n ℝ) (wI lamI : m_i → ℝ) : Matrix n n ℝ :=
  H + A_iᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI * A_i

/-- Definitional unfolding of `phiMatrix`. -/
theorem phiMatrix_def [Fintype m_i] [DecidableEq m_i]
    (H : Matrix n n ℝ) (A_i : Matrix m_i n ℝ) (wI lamI : m_i → ℝ) :
    phiMatrix H A_i wI lamI =
      H + A_iᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI * A_i := rfl

/-- Action of `phiMatrix H A_i wI lamI` on a vector `v`. -/
theorem phiMatrix_mulVec [Fintype n] [Fintype m_i] [DecidableEq m_i]
    (H : Matrix n n ℝ) (A_i : Matrix m_i n ℝ) (wI lamI : m_i → ℝ) (v : n → ℝ) :
    phiMatrix H A_i wI lamI *ᵥ v =
      H *ᵥ v + A_iᵀ *ᵥ (Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *ᵥ (A_i *ᵥ v)) := by
  rw [phiMatrix_def, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

@[simp, grind =] theorem phiMatrix_zero_lamI [Fintype m_i] [DecidableEq m_i]
    (H : Matrix n n ℝ) (A_i : Matrix m_i n ℝ) (wI : m_i → ℝ) :
    phiMatrix H A_i wI 0 = H := by
  have hdiag : Optimization.InteriorPoint.ipmScalingInvDiag wI 0 = 0 := by
    rw [Optimization.InteriorPoint.ipmScalingInvDiag_def]
    simp only [Pi.zero_apply, zero_div, Matrix.diagonal_zero]
  rw [phiMatrix_def, hdiag, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- `phiMatrix H A_i wI lamI` is symmetric whenever `H` is symmetric. -/
theorem isSymm_phiMatrix [Fintype m_i] [DecidableEq m_i]
    {H : Matrix n n ℝ} (hH : H.IsSymm) (A_i : Matrix m_i n ℝ) (wI lamI : m_i → ℝ) :
    (phiMatrix H A_i wI lamI).IsSymm := by
  rw [phiMatrix_def, Matrix.IsSymm, Matrix.transpose_add, hH.eq, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    (Optimization.InteriorPoint.isSymm_ipmScalingInvDiag wI lamI).eq, Matrix.mul_assoc]

private lemma posSemidef_ipmScalingInvDiag [DecidableEq m_i]
    {wI lamI : m_i → ℝ} (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    (Optimization.InteriorPoint.ipmScalingInvDiag wI lamI).PosSemidef := by
  rw [Optimization.InteriorPoint.ipmScalingInvDiag_def, Matrix.posSemidef_diagonal_iff]
  exact fun j ↦ div_nonneg (hwlam j).2 (hwlam j).1.le

/-- `phiMatrix H A_i wI lamI` is positive definite whenever `H` is positive definite, `wI > 0`,
and `lamI ≥ 0`. -/
theorem posDef_phiMatrix_of_posDef [Finite n] [Fintype m_i] [DecidableEq m_i]
    {H : Matrix n n ℝ} {A_i : Matrix m_i n ℝ} {wI lamI : m_i → ℝ}
    (hH : H.PosDef) (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    (phiMatrix H A_i wI lamI).PosDef := by
  have hD := posSemidef_ipmScalingInvDiag hwlam
  have hAD : (A_iᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI * A_i).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.conjTranspose_mul_mul_same A_i
  rw [phiMatrix_def]
  exact hH.add_posSemidef hAD

/-- Projected matrix `Nᵀ * phiMatrix H A_i wI lamI * N` is positive definite whenever
`Nᵀ * H * N` is positive definite, `wI > 0`, and `lamI ≥ 0`. -/
theorem posDef_projectedPhi {n_z : Type*} [Fintype n] [Fintype m_i] [Finite n_z]
    [DecidableEq m_i] {H : Matrix n n ℝ} {A_i : Matrix m_i n ℝ} {N : Matrix n n_z ℝ}
    {wI lamI : m_i → ℝ}
    (hNHN : (Nᵀ * H * N).PosDef) (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    (Nᵀ * phiMatrix H A_i wI lamI * N).PosDef := by
  have hD := posSemidef_ipmScalingInvDiag hwlam
  have hproj : Nᵀ * phiMatrix H A_i wI lamI * N =
      Nᵀ * H * N +
        (A_i * N)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI * (A_i * N) := by
    rw [phiMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hNAD :
      ((A_i * N)ᵀ * Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *
        (A_i * N)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.conjTranspose_mul_mul_same (A_i * N)
  rw [hproj]
  exact hNHN.add_posSemidef hNAD

/-- If `Φ` is positive definite and `N.mulVec` is injective, then `Nᵀ * Φ * N` is positive
definite. -/
theorem posDef_projectedPhi_of_posDef {n_z : Type*} [Fintype n] [Fintype n_z]
    {Φ : Matrix n n ℝ} {N : Matrix n n_z ℝ}
    (hPhi : Φ.PosDef) (hN : Function.Injective N.mulVec) :
    (Nᵀ * Φ * N).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hPhi.conjTranspose_mul_mul_same hN

end PhiMatrix

section AugMatrixAndStep

variable {n m_e : Type*}

/-- Indefinite symmetric augmented KKT matrix `[[Φ, -A_eᵀ], [-A_e, 0]]`. -/
def ipmAugmentedMat (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ) :
    Matrix (n ⊕ m_e) (n ⊕ m_e) ℝ :=
  Matrix.fromBlocks Φ (-A_eᵀ) (-A_e) 0

/-- Definitional unfolding of `ipmAugmentedMat`. -/
theorem ipmAugmentedMat_def (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ) :
    ipmAugmentedMat Φ A_e = Matrix.fromBlocks Φ (-A_eᵀ) (-A_e) 0 := rfl

@[simp, grind =] theorem ipmAugmentedMat_apply_inl_inl (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ)
    (i j : n) : ipmAugmentedMat Φ A_e (Sum.inl i) (Sum.inl j) = Φ i j := rfl

@[simp, grind =] theorem ipmAugmentedMat_apply_inl_inr (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ)
    (i : n) (j : m_e) : ipmAugmentedMat Φ A_e (Sum.inl i) (Sum.inr j) = (-A_eᵀ) i j := rfl

@[simp, grind =] theorem ipmAugmentedMat_apply_inr_inl (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ)
    (i : m_e) (j : n) : ipmAugmentedMat Φ A_e (Sum.inr i) (Sum.inl j) = (-A_e) i j := rfl

@[simp, grind =] theorem ipmAugmentedMat_apply_inr_inr (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ)
    (i j : m_e) : ipmAugmentedMat Φ A_e (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- `ipmAugmentedMat Φ A_e` is symmetric whenever `Φ` is symmetric. -/
theorem isSymm_ipmAugmentedMat {Φ : Matrix n n ℝ} (hPhi : Φ.IsSymm) (A_e : Matrix m_e n ℝ) :
    (ipmAugmentedMat Φ A_e).IsSymm := by
  rw [ipmAugmentedMat_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hPhi.eq,
    Matrix.transpose_neg, Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.transpose_zero]

section FiniteAug

variable [Fintype n] [Fintype m_e]

/-- Action of `ipmAugmentedMat Φ A_e` on a block vector `Sum.elim dX dLamE`. -/
theorem ipmAugmentedMat_mulVec_sumElim (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ)
    (dX : n → ℝ) (dLamE : m_e → ℝ) :
    ipmAugmentedMat Φ A_e *ᵥ Sum.elim dX dLamE =
      Sum.elim (Φ *ᵥ dX - A_eᵀ *ᵥ dLamE) (-(A_e *ᵥ dX)) := by
  rw [ipmAugmentedMat_def, Matrix.fromBlocks_mulVec]
  have h1 : Sum.elim dX dLamE ∘ Sum.inl = dX := by ext i; rfl
  have h2 : Sum.elim dX dLamE ∘ Sum.inr = dLamE := by ext j; rfl
  rw [h1, h2, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero, sub_eq_add_neg]

/-- `ipmAugmentedMat Φ A_e` is invertible whenever `Φ` is positive definite and `A_e` has full
row rank. -/
theorem isUnit_ipmAugmentedMat [DecidableEq n] [DecidableEq m_e]
    {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ} (hPhi : Φ.PosDef) (hAe : A_e.HasFullRowRank) :
    IsUnit (ipmAugmentedMat Φ A_e) := by
  have hPhiUnit : IsUnit Φ := hPhi.isUnit
  let _ := hPhiUnit.invertible
  rw [ipmAugmentedMat_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
  have hschur : (0 : Matrix m_e m_e ℝ) - (-A_e) * ⅟Φ * (-A_eᵀ) = -(A_e * Φ⁻¹ * A_eᵀ) := by
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      zero_sub]
  rw [hschur]
  exact (hAe.posDef_mul_inv_mul_transpose hPhi).isUnit.neg

/-- Augmented KKT Newton system `[[Φ, -A_eᵀ], [-A_e, 0]] *ᵥ [dX; dLamE] = [r1; r2]`. -/
def IsAugmentedStep (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ) (r1 : n → ℝ) (r2 : m_e → ℝ)
    (dX : n → ℝ) (dLamE : m_e → ℝ) : Prop :=
  ipmAugmentedMat Φ A_e *ᵥ Sum.elim dX dLamE = Sum.elim r1 r2

/-- Definitional unfolding of `IsAugmentedStep`. -/
theorem isAugmentedStep_def (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ) (r1 : n → ℝ) (r2 : m_e → ℝ)
    (dX : n → ℝ) (dLamE : m_e → ℝ) :
    IsAugmentedStep Φ A_e r1 r2 dX dLamE =
      (ipmAugmentedMat Φ A_e *ᵥ Sum.elim dX dLamE = Sum.elim r1 r2) := rfl

private theorem sum_elim_eq_iff {α₁ α₂ β : Type*} {f₁ g₁ : α₁ → β} {f₂ g₂ : α₂ → β} :
    Sum.elim f₁ f₂ = Sum.elim g₁ g₂ ↔ f₁ = g₁ ∧ f₂ = g₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

@[simp, grind =] theorem isAugmentedStep_iff {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ}
    {r1 : n → ℝ} {r2 : m_e → ℝ} {dX : n → ℝ} {dLamE : m_e → ℝ} :
    IsAugmentedStep Φ A_e r1 r2 dX dLamE ↔
      Φ *ᵥ dX - A_eᵀ *ᵥ dLamE = r1 ∧ -(A_e *ᵥ dX) = r2 := by
  rw [isAugmentedStep_def, ipmAugmentedMat_mulVec_sumElim, sum_elim_eq_iff]

/-- Existence and uniqueness of the augmented KKT step `(dX, dLamE)` when `Φ` is positive definite
and `A_e` has full row rank. -/
theorem existsUnique_isAugmentedStep {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ}
    (hPhi : Φ.PosDef) (hAe : A_e.HasFullRowRank) (r1 : n → ℝ) (r2 : m_e → ℝ) :
    ∃! sol : (n → ℝ) × (m_e → ℝ), IsAugmentedStep Φ A_e r1 r2 sol.1 sol.2 := by
  classical
  have hK : IsUnit (ipmAugmentedMat Φ A_e) := isUnit_ipmAugmentedMat hPhi hAe
  have hKdet : IsUnit (ipmAugmentedMat Φ A_e).det := (Matrix.isUnit_iff_isUnit_det _).mp hK
  set z : n ⊕ m_e → ℝ := (ipmAugmentedMat Φ A_e)⁻¹ *ᵥ Sum.elim r1 r2
  set dX : n → ℝ := z ∘ Sum.inl
  set dLamE : m_e → ℝ := z ∘ Sum.inr
  have hz_elim : Sum.elim dX dLamE = z := by ext (i | j) <;> rfl
  have hsol : IsAugmentedStep Φ A_e r1 r2 dX dLamE := by
    rw [isAugmentedStep_def, hz_elim, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKdet,
      Matrix.one_mulVec]
  refine ⟨(dX, dLamE), hsol, ?_⟩
  rintro ⟨dX', dLamE'⟩ h'
  rw [isAugmentedStep_def] at h'
  have hz' : Sum.elim dX' dLamE' = z := by
    calc
      Sum.elim dX' dLamE' =
          (ipmAugmentedMat Φ A_e)⁻¹ *ᵥ (ipmAugmentedMat Φ A_e *ᵥ Sum.elim dX' dLamE') := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKdet, Matrix.one_mulVec]
      _ = z := by rw [h']
  exact Prod.ext (funext fun i ↦ congrFun hz' (Sum.inl i))
    (funext fun j ↦ congrFun hz' (Sum.inr j))

end FiniteAug

end AugMatrixAndStep

section PredictorCorrectorRHS

section FUpdates

variable {n m_i : Type*} [Fintype n]

/-- Predictor multiplier update vector
`F_pred j = lamI j + (lamI j / wI j) * (b_i j - (A_i *ᵥ y) j)`. -/
noncomputable def predictorF (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ)
    (lamI wI : m_i → ℝ) : m_i → ℝ :=
  fun j ↦ lamI j + (lamI j / wI j) * (b_i j - (A_i *ᵥ y) j)

/-- Definitional unfolding of `predictorF`. -/
theorem predictorF_def (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamI wI : m_i → ℝ) :
    predictorF A_i b_i y lamI wI =
      fun j ↦ lamI j + (lamI j / wI j) * (b_i j - (A_i *ᵥ y) j) := rfl

@[simp, grind =] theorem predictorF_apply (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ)
    (lamI wI : m_i → ℝ) (j : m_i) :
    predictorF A_i b_i y lamI wI j = lamI j + (lamI j / wI j) * (b_i j - (A_i *ᵥ y) j) := rfl

/-- Mehrotra corrector multiplier update vector
`F_corr j = lamI j + (lamI j * (b_i j - (A_i *ᵥ y) j) - dLamI j * dWI j + sigMu) / wI j`. -/
noncomputable def correctorF (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ)
    (lamI wI dLamI dWI : m_i → ℝ) (sigMu : ℝ) : m_i → ℝ :=
  fun j ↦ lamI j + (lamI j * (b_i j - (A_i *ᵥ y) j) - dLamI j * dWI j + sigMu) / wI j

/-- Definitional unfolding of `correctorF`. -/
theorem correctorF_def (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ)
    (lamI wI dLamI dWI : m_i → ℝ) (sigMu : ℝ) :
    correctorF A_i b_i y lamI wI dLamI dWI sigMu =
      fun j ↦ lamI j + (lamI j * (b_i j - (A_i *ᵥ y) j) - dLamI j * dWI j + sigMu) / wI j :=
  rfl

@[simp, grind =] theorem correctorF_apply (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ)
    (lamI wI dLamI dWI : m_i → ℝ) (sigMu : ℝ) (j : m_i) :
    correctorF A_i b_i y lamI wI dLamI dWI sigMu j =
      lamI j + (lamI j * (b_i j - (A_i *ᵥ y) j) - dLamI j * dWI j + sigMu) / wI j := rfl

/-- Setting the Mehrotra second-order and centering terms to zero in `correctorF` recovers
`predictorF`. -/
@[simp, grind =] theorem correctorF_zero (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ)
    (lamI wI dWI : m_i → ℝ) :
    correctorF A_i b_i y lamI wI 0 dWI 0 = predictorF A_i b_i y lamI wI := by
  ext j
  simp only [correctorF_apply, predictorF_apply, Pi.zero_apply, zero_mul, sub_zero, add_zero]
  ring

end FUpdates

section R2Section

variable {n m_e : Type*} [Fintype n]

/-- Second augmented right-hand side `r_2 = A_e *ᵥ y - b_e = -k_2`. -/
noncomputable def rhsR2 (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (y : n → ℝ) : m_e → ℝ :=
  A_e *ᵥ y - b_e

/-- Definitional unfolding of `rhsR2`. -/
theorem rhsR2_def (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (y : n → ℝ) :
    rhsR2 A_e b_e y = A_e *ᵥ y - b_e := rfl

@[simp, grind =] theorem rhsR2_apply (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (y : n → ℝ)
    (i : m_e) :
    rhsR2 A_e b_e y i = (A_e *ᵥ y) i - b_e i := rfl

/-- `rhsR2 A_e b_e y` is the negation of `kktK2 A_e b_e y`. -/
theorem rhsR2_eq_neg_kktK2 (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (y : n → ℝ) :
    rhsR2 A_e b_e y = -(kktK2 A_e b_e y) := by
  ext i
  simp only [rhsR2_apply, Pi.neg_apply, kktK2_apply, neg_sub]

/-- `rhsR2 A_e b_e y = 0` if and only if `A_e *ᵥ y = b_e`. -/
theorem rhsR2_eq_zero_iff {A_e : Matrix m_e n ℝ} {b_e : m_e → ℝ} {y : n → ℝ} :
    rhsR2 A_e b_e y = 0 ↔ A_e *ᵥ y = b_e := by
  rw [rhsR2_def, sub_eq_zero]

end R2Section

section R1Section

variable {n m_e m_i : Type*} [Fintype n] [Fintype m_e] [Fintype m_i]

/-- First augmented right-hand side `r_1 = -(H *ᵥ y) - g + A_eᵀ *ᵥ lamE + A_iᵀ *ᵥ F` expressed in
terms of the predictor/corrector vector `F`. -/
noncomputable def rhsR1FromF (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (F : m_i → ℝ) : n → ℝ :=
  -(H *ᵥ y) - g + A_eᵀ *ᵥ lamE + A_iᵀ *ᵥ F

/-- Definitional unfolding of `rhsR1FromF`. -/
theorem rhsR1FromF_def (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (F : m_i → ℝ) :
    rhsR1FromF H g A_e A_i y lamE F = -(H *ᵥ y) - g + A_eᵀ *ᵥ lamE + A_iᵀ *ᵥ F := rfl

@[simp, grind =] theorem rhsR1FromF_apply (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (F : m_i → ℝ) (i : n) :
    rhsR1FromF H g A_e A_i y lamE F i =
      -(H *ᵥ y) i - g i + (A_eᵀ *ᵥ lamE) i + (A_iᵀ *ᵥ F) i := rfl

section R1RawAndEquiv

variable [DecidableEq m_i]

/-- Raw eliminated first augmented right-hand side
`r_1 = -k_1 + A_iᵀ *ᵥ (W_i⁻¹ Λ_i *ᵥ k_3 - W_i⁻¹ *ᵥ k4rhs)`. -/
noncomputable def rhsR1Raw (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ)
    (lamI wI k4rhs : m_i → ℝ) : n → ℝ :=
  -(kktK1 H g A_e A_i y lamE lamI) +
    A_iᵀ *ᵥ (Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *ᵥ kktK3 A_i b_i y wI -
      fun j ↦ k4rhs j / wI j)

/-- Definitional unfolding of `rhsR1Raw`. -/
theorem rhsR1Raw_def (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ)
    (lamI wI k4rhs : m_i → ℝ) :
    rhsR1Raw H g A_e A_i b_i y lamE lamI wI k4rhs =
      -(kktK1 H g A_e A_i y lamE lamI) +
        A_iᵀ *ᵥ (Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *ᵥ kktK3 A_i b_i y wI -
          fun j ↦ k4rhs j / wI j) := rfl

@[simp, grind =] theorem rhsR1Raw_apply (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ)
    (lamI wI k4rhs : m_i → ℝ) (i : n) :
    rhsR1Raw H g A_e A_i b_i y lamE lamI wI k4rhs i =
      -(kktK1 H g A_e A_i y lamE lamI i) +
        (A_iᵀ *ᵥ (Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *ᵥ kktK3 A_i b_i y wI -
          fun j ↦ k4rhs j / wI j)) i := rfl

private lemma rhsR1Raw_eq_rhsR1FromF_aux (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ)
    (lamI wI k4rhs F : m_i → ℝ)
    (hF : ∀ j, F j = lamI j + (lamI j / wI j) * (b_i j - (A_i *ᵥ y) j + wI j) -
      k4rhs j / wI j) :
    rhsR1Raw H g A_e A_i b_i y lamE lamI wI k4rhs = rhsR1FromF H g A_e A_i y lamE F := by
  have hvec : lamI + (Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *ᵥ kktK3 A_i b_i y wI -
      fun j ↦ k4rhs j / wI j) = F := by
    ext j
    rw [Pi.add_apply, Pi.sub_apply, Optimization.InteriorPoint.ipmScalingInvDiag_def,
      Matrix.mulVec_diagonal, kktK3_apply, hF j]
    ring
  rw [rhsR1Raw_def, kktK1_def, rhsR1FromF_def]
  ext i
  have hmul := congrFun (Matrix.mulVec_add A_iᵀ lamI
    (Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *ᵥ kktK3 A_i b_i y wI -
      fun j ↦ k4rhs j / wI j)) i
  rw [hvec] at hmul
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply] at hmul ⊢
  linarith

/-- For the predictor step (`k4rhs j = lamI j * wI j`) with `wI j ≠ 0` everywhere, `rhsR1Raw`
coincides with `rhsR1FromF` evaluated at `predictorF`. -/
theorem rhsR1Raw_predictor_eq (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ) {lamI wI : m_i → ℝ}
    (hw : ∀ j, wI j ≠ 0) :
    rhsR1Raw H g A_e A_i b_i y lamE lamI wI (fun j ↦ lamI j * wI j) =
      rhsR1FromF H g A_e A_i y lamE (predictorF A_i b_i y lamI wI) := by
  refine rhsR1Raw_eq_rhsR1FromF_aux H g A_e A_i b_i y lamE lamI wI _ _ fun j ↦ ?_
  have hwj : wI j ≠ 0 := hw j
  rw [predictorF_apply]
  field_simp
  ring

/-- For the Mehrotra corrector step (`k4rhs j = lamI j * wI j - sigMu + dLamI j * dWI j`) with
`wI j ≠ 0` everywhere, `rhsR1Raw` coincides with `rhsR1FromF` evaluated at `correctorF`. -/
theorem rhsR1Raw_corrector_eq (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (y : n → ℝ) (lamE : m_e → ℝ) {lamI wI : m_i → ℝ}
    (dLamI dWI : m_i → ℝ) (sigMu : ℝ) (hw : ∀ j, wI j ≠ 0) :
    rhsR1Raw H g A_e A_i b_i y lamE lamI wI
        (fun j ↦ lamI j * wI j - sigMu + dLamI j * dWI j) =
      rhsR1FromF H g A_e A_i y lamE (correctorF A_i b_i y lamI wI dLamI dWI sigMu) := by
  refine rhsR1Raw_eq_rhsR1FromF_aux H g A_e A_i b_i y lamE lamI wI _ _ fun j ↦ ?_
  have hwj : wI j ≠ 0 := hw j
  rw [correctorF_apply]
  field_simp
  ring

/-- Exact equivalence between the 4-block linearized Newton system `IsLinearizedKKTStep` and the
reduced 2-block augmented KKT system `IsAugmentedStep` together with explicit recovery formulas for
`dWI` and `dLamI`, assuming `wI j ≠ 0` for all `j`. -/
theorem isLinearizedKKTStep_iff_isAugmentedStep
    {H : Matrix n n ℝ} {g : n → ℝ} {A_e : Matrix m_e n ℝ} {b_e : m_e → ℝ}
    {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ} {y : n → ℝ} {lamE : m_e → ℝ}
    {lamI wI k4rhs : m_i → ℝ} (hw : ∀ j, wI j ≠ 0)
    {dX : n → ℝ} {dLamE : m_e → ℝ} {dLamI dWI : m_i → ℝ} :
    IsLinearizedKKTStep H g A_e b_e A_i b_i y lamE lamI wI k4rhs dX dLamE dLamI dWI ↔
      IsAugmentedStep (phiMatrix H A_i wI lamI) A_e
          (rhsR1Raw H g A_e A_i b_i y lamE lamI wI k4rhs) (rhsR2 A_e b_e y) dX dLamE ∧
        dWI = A_i *ᵥ dX - kktK3 A_i b_i y wI ∧
        dLamI = fun j ↦
          (lamI j * (kktK3 A_i b_i y wI j - (A_i *ᵥ dX) j) - k4rhs j) / wI j := by
  rw [isLinearizedKKTStep_iff, isAugmentedStep_iff]
  have h2 : ((-A_e) *ᵥ dX = -(kktK2 A_e b_e y)) ↔ -(A_e *ᵥ dX) = rhsR2 A_e b_e y := by
    rw [Matrix.neg_mulVec, rhsR2_eq_neg_kktK2]
  have h3 : ((-A_i) *ᵥ dX + dWI = -(kktK3 A_i b_i y wI)) ↔
      dWI = A_i *ᵥ dX - kktK3 A_i b_i y wI := by
    rw [Matrix.neg_mulVec, funext_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    constructor <;> intro h <;> linarith
  have h4_given_h3 : dWI = A_i *ᵥ dX - kktK3 A_i b_i y wI →
      (((fun j ↦ wI j * dLamI j + lamI j * dWI j) = -k4rhs) ↔
        dLamI = fun j ↦
          (lamI j * (kktK3 A_i b_i y wI j - (A_i *ᵥ dX) j) - k4rhs j) / wI j) := by
    intro hdwi
    rw [hdwi, funext_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    have hwj : wI j ≠ 0 := hw j
    simp only [Pi.neg_apply, Pi.sub_apply]
    constructor <;> intro h
    · field_simp; linarith
    · rw [h]; field_simp; ring
  have h1_given_h4 :
      dLamI = (fun j ↦
        (lamI j * (kktK3 A_i b_i y wI j - (A_i *ᵥ dX) j) - k4rhs j) / wI j) →
      ((H *ᵥ dX - A_eᵀ *ᵥ dLamE - A_iᵀ *ᵥ dLamI = -(kktK1 H g A_e A_i y lamE lamI)) ↔
        phiMatrix H A_i wI lamI *ᵥ dX - A_eᵀ *ᵥ dLamE =
          rhsR1Raw H g A_e A_i b_i y lamE lamI wI k4rhs) := by
    intro hdlam
    have hsplit : dLamI =
        (Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *ᵥ kktK3 A_i b_i y wI -
          fun j ↦ k4rhs j / wI j) -
        Optimization.InteriorPoint.ipmScalingInvDiag wI lamI *ᵥ (A_i *ᵥ dX) := by
      ext j
      rw [hdlam]
      simp only [Pi.sub_apply]
      rw [Optimization.InteriorPoint.ipmScalingInvDiag_def, Matrix.mulVec_diagonal,
        Matrix.mulVec_diagonal]
      have hwj : wI j ≠ 0 := hw j
      field_simp
      ring
    rw [hsplit, Matrix.mulVec_sub, phiMatrix_mulVec, rhsR1Raw_def, funext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hk1, hk2, hk3, hk4⟩
    have hdwi := h3.mp hk3
    have hdlam := (h4_given_h3 hdwi).mp hk4
    exact ⟨⟨(h1_given_h4 hdlam).mp hk1, h2.mp hk2⟩, hdwi, hdlam⟩
  · rintro ⟨⟨ha1, ha2⟩, hdwi, hdlam⟩
    exact ⟨(h1_given_h4 hdlam).mpr ha1, h2.mpr ha2, h3.mpr hdwi,
      (h4_given_h3 hdwi).mpr hdlam⟩

end R1RawAndEquiv

end R1Section

end PredictorCorrectorRHS

/-! ### 3. Classical Normal Equations, Projected Normal Equations, and Dual Recovery -/

section NormalAndProjectedSystems

variable {n m_e n_z : Type*}

private theorem isUnit_mulVec_eq_iff [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : IsUnit M) {u v : n → ℝ} : M *ᵥ u = v ↔ u = M⁻¹ *ᵥ v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  constructor <;> intro h
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Classical normal-equations system `(A_e * Φ⁻¹ * A_eᵀ) *ᵥ dLamE = -r2 - A_e *ᵥ (Φ⁻¹ *ᵥ r1)`
for the equality-constraint multiplier step `dLamE`. -/
noncomputable def IsClassicalNormalStep [Fintype n] [Fintype m_e] [DecidableEq n]
    (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ) (r1 : n → ℝ) (r2 : m_e → ℝ)
    (dLamE : m_e → ℝ) : Prop :=
  (A_e * Φ⁻¹ * A_eᵀ) *ᵥ dLamE = -r2 - A_e *ᵥ (Φ⁻¹ *ᵥ r1)

/-- Definitional unfolding of `IsClassicalNormalStep`. -/
theorem isClassicalNormalStep_def [Fintype n] [Fintype m_e] [DecidableEq n]
    (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ) (r1 : n → ℝ) (r2 : m_e → ℝ)
    (dLamE : m_e → ℝ) :
    IsClassicalNormalStep Φ A_e r1 r2 dLamE =
      ((A_e * Φ⁻¹ * A_eᵀ) *ᵥ dLamE = -r2 - A_e *ᵥ (Φ⁻¹ *ᵥ r1)) := rfl

@[simp, grind =] theorem isClassicalNormalStep_iff [Fintype n] [Fintype m_e] [DecidableEq n]
    {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ} {r1 : n → ℝ} {r2 : m_e → ℝ}
    {dLamE : m_e → ℝ} :
    IsClassicalNormalStep Φ A_e r1 r2 dLamE ↔
      (A_e * Φ⁻¹ * A_eᵀ) *ᵥ dLamE = -r2 - A_e *ᵥ (Φ⁻¹ *ᵥ r1) := Iff.rfl

/-- Exact equivalence between the augmented KKT system `IsAugmentedStep` and the classical normal
equations `IsClassicalNormalStep` together with the primal recovery formula
`dX = Φ⁻¹ *ᵥ (r1 + A_eᵀ *ᵥ dLamE)`, when `Φ` is positive definite. -/
theorem isAugmentedStep_iff_isClassicalNormalStep [Fintype n] [Fintype m_e] [DecidableEq n]
    {Φ : Matrix n n ℝ} (hPhi : Φ.PosDef) {A_e : Matrix m_e n ℝ}
    {r1 : n → ℝ} {r2 : m_e → ℝ} {dX : n → ℝ} {dLamE : m_e → ℝ} :
    IsAugmentedStep Φ A_e r1 r2 dX dLamE ↔
      IsClassicalNormalStep Φ A_e r1 r2 dLamE ∧ dX = Φ⁻¹ *ᵥ (r1 + A_eᵀ *ᵥ dLamE) := by
  rw [isAugmentedStep_iff, isClassicalNormalStep_iff]
  have hrow1 : Φ *ᵥ dX - A_eᵀ *ᵥ dLamE = r1 ↔ dX = Φ⁻¹ *ᵥ (r1 + A_eᵀ *ᵥ dLamE) := by
    have h1 : Φ *ᵥ dX - A_eᵀ *ᵥ dLamE = r1 ↔ Φ *ᵥ dX = r1 + A_eᵀ *ᵥ dLamE := by
      rw [funext_iff, funext_iff]
      refine forall_congr' fun i ↦ ?_
      simp only [Pi.sub_apply, Pi.add_apply]
      constructor <;> intro h <;> linarith
    exact h1.trans (isUnit_mulVec_eq_iff hPhi.isUnit)
  have hcalc : -(A_e *ᵥ (Φ⁻¹ *ᵥ (r1 + A_eᵀ *ᵥ dLamE))) =
      -(A_e *ᵥ (Φ⁻¹ *ᵥ r1)) - (A_e * Φ⁻¹ * A_eᵀ) *ᵥ dLamE := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    ring
  constructor
  · rintro ⟨h1, h2⟩
    have hdX := hrow1.mp h1
    refine ⟨?_, hdX⟩
    rw [hdX, hcalc] at h2
    ext i; have h2i := congrFun h2 i; simp only [Pi.sub_apply, Pi.neg_apply] at h2i ⊢; linarith
  · rintro ⟨hc, hdX⟩
    refine ⟨hrow1.mpr hdX, ?_⟩
    rw [hdX, hcalc]
    ext i; have hci := congrFun hc i; simp only [Pi.sub_apply, Pi.neg_apply] at hci ⊢; linarith

/-- Unique solvability of the classical normal equations when `Φ` is positive definite and `A_e` has
full row rank. -/
theorem existsUnique_classicalNormalStep [Fintype n] [Fintype m_e] [DecidableEq n]
    {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ} (hPhi : Φ.PosDef) (hAe : A_e.HasFullRowRank)
    (r1 : n → ℝ) (r2 : m_e → ℝ) :
    ∃! dLamE : m_e → ℝ, IsClassicalNormalStep Φ A_e r1 r2 dLamE := by
  classical
  have hS : IsUnit (A_e * Φ⁻¹ * A_eᵀ) := (hAe.posDef_mul_inv_mul_transpose hPhi).isUnit
  refine ⟨(A_e * Φ⁻¹ * A_eᵀ)⁻¹ *ᵥ (-r2 - A_e *ᵥ (Φ⁻¹ *ᵥ r1)), ?_, fun dLamE h ↦ ?_⟩
  · dsimp only; rw [isClassicalNormalStep_iff]; exact (isUnit_mulVec_eq_iff hS).mpr rfl
  · dsimp only at h; rw [isClassicalNormalStep_iff] at h; exact (isUnit_mulVec_eq_iff hS).mp h

/-- Projected normal equations `(Nᵀ * Φ * N) *ᵥ dZ = Nᵀ *ᵥ r1` in the null-space variable `dZ`. -/
def IsProjectedNormalStep [Fintype n] [Fintype n_z] (Φ : Matrix n n ℝ) (N : Matrix n n_z ℝ)
    (r1 : n → ℝ) (dZ : n_z → ℝ) : Prop := (Nᵀ * Φ * N) *ᵥ dZ = Nᵀ *ᵥ r1

/-- Definitional unfolding of `IsProjectedNormalStep`. -/
theorem isProjectedNormalStep_def [Fintype n] [Fintype n_z] (Φ : Matrix n n ℝ)
    (N : Matrix n n_z ℝ) (r1 : n → ℝ) (dZ : n_z → ℝ) :
    IsProjectedNormalStep Φ N r1 dZ = ((Nᵀ * Φ * N) *ᵥ dZ = Nᵀ *ᵥ r1) := rfl

@[simp, grind =] theorem isProjectedNormalStep_iff [Fintype n] [Fintype n_z]
    {Φ : Matrix n n ℝ} {N : Matrix n n_z ℝ} {r1 : n → ℝ} {dZ : n_z → ℝ} :
    IsProjectedNormalStep Φ N r1 dZ ↔ (Nᵀ * Φ * N) *ᵥ dZ = Nᵀ *ᵥ r1 := Iff.rfl

/-- Dual-multiplier recovery equation `A_eᵀ *ᵥ dLamE = Φ *ᵥ dX - r1`. -/
def IsDualRecoveryStep [Fintype n] [Fintype m_e] (Φ : Matrix n n ℝ) (A_e : Matrix m_e n ℝ)
    (r1 : n → ℝ) (dX : n → ℝ) (dLamE : m_e → ℝ) : Prop := A_eᵀ *ᵥ dLamE = Φ *ᵥ dX - r1

/-- Definitional unfolding of `IsDualRecoveryStep`. -/
theorem isDualRecoveryStep_def [Fintype n] [Fintype m_e] (Φ : Matrix n n ℝ)
    (A_e : Matrix m_e n ℝ) (r1 : n → ℝ) (dX : n → ℝ) (dLamE : m_e → ℝ) :
    IsDualRecoveryStep Φ A_e r1 dX dLamE = (A_eᵀ *ᵥ dLamE = Φ *ᵥ dX - r1) := rfl

@[simp, grind =] theorem isDualRecoveryStep_iff [Fintype n] [Fintype m_e]
    {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ} {r1 : n → ℝ} {dX : n → ℝ} {dLamE : m_e → ℝ} :
    IsDualRecoveryStep Φ A_e r1 dX dLamE ↔ A_eᵀ *ᵥ dLamE = Φ *ᵥ dX - r1 := Iff.rfl

/-- When `A_e * N = 0`, the projected right-hand side `Nᵀ *ᵥ rhsR1FromF H g A_e A_i y lamE F`
eliminates `A_eᵀ *ᵥ lamE` and equals `Nᵀ *ᵥ (-(H *ᵥ y) - g + A_iᵀ *ᵥ F)`, independent of
`lamE`. -/
theorem nullSpace_rhsR1FromF_eq {m_i : Type*} [Fintype n] [Fintype m_e] [Fintype m_i]
    {A_e : Matrix m_e n ℝ} {N : Matrix n n_z ℝ} (hAN : A_e * N = 0)
    (H : Matrix n n ℝ) (g : n → ℝ) (A_i : Matrix m_i n ℝ)
    (y : n → ℝ) (lamE : m_e → ℝ) (F : m_i → ℝ) :
    Nᵀ *ᵥ rhsR1FromF H g A_e A_i y lamE F = Nᵀ *ᵥ (-(H *ᵥ y) - g + A_iᵀ *ᵥ F) := by
  have hNT : Nᵀ * A_eᵀ = 0 := by rw [← Matrix.transpose_mul, hAN, Matrix.transpose_zero]
  rw [rhsR1FromF_def]
  have hreord : -(H *ᵥ y) - g + A_eᵀ *ᵥ lamE + A_iᵀ *ᵥ F =
      (-(H *ᵥ y) - g + A_iᵀ *ᵥ F) + A_eᵀ *ᵥ lamE := by abel
  rw [hreord, Matrix.mulVec_add, Matrix.mulVec_mulVec, hNT, Matrix.zero_mulVec, add_zero]

/-- Explicit `lamE`-independence of `Nᵀ *ᵥ rhsR1FromF ...` whenever `A_e * N = 0`. -/
theorem nullSpace_rhsR1FromF_eq_of_lamE {m_i : Type*} [Fintype n] [Fintype m_e] [Fintype m_i]
    {A_e : Matrix m_e n ℝ} {N : Matrix n n_z ℝ} (hAN : A_e * N = 0)
    (H : Matrix n n ℝ) (g : n → ℝ) (A_i : Matrix m_i n ℝ)
    (y : n → ℝ) (lamE₁ lamE₂ : m_e → ℝ) (F : m_i → ℝ) :
    Nᵀ *ᵥ rhsR1FromF H g A_e A_i y lamE₁ F = Nᵀ *ᵥ rhsR1FromF H g A_e A_i y lamE₂ F := by
  rw [nullSpace_rhsR1FromF_eq hAN, nullSpace_rhsR1FromF_eq hAN]

/-- Any null-space step `y + α • (N *ᵥ dZ)` with `A_e * N = 0` preserves equality feasibility
`A_e *ᵥ y = b_e` (so `r_2 = 0` continues to hold). -/
theorem eqFeasible_add_smul_nullSpace [Fintype n] [Fintype n_z]
    {A_e : Matrix m_e n ℝ} {N : Matrix n n_z ℝ} {b_e : m_e → ℝ} {y : n → ℝ}
    (hy : A_e *ᵥ y = b_e) (hAN : A_e * N = 0) (α : ℝ) (dZ : n_z → ℝ) :
    A_e *ᵥ (y + α • (N *ᵥ dZ)) = b_e := by
  rw [Matrix.mulVec_add, hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAN, Matrix.zero_mulVec,
    smul_zero, add_zero]

private lemma mul_eq_zero_of_range_le_ker [Fintype n] [Fintype n_z]
    {A_e : Matrix m_e n ℝ} {N : Matrix n n_z ℝ}
    (hSub : LinearMap.range N.mulVecLin ≤ LinearMap.ker A_e.mulVecLin) :
    A_e * N = 0 := by
  classical
  ext i k
  have hcol : N *ᵥ (fun j ↦ if j = k then (1 : ℝ) else 0) ∈ LinearMap.range N.mulVecLin :=
    ⟨_, rfl⟩
  have hker := hSub hcol
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at hker
  have hi := congrFun hker i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi

private lemma ker_transpose_mulVecLin_eq_range_transpose_mulVecLin
    [Fintype n] [Fintype m_e] [Fintype n_z]
    {A_e : Matrix m_e n ℝ} {N : Matrix n n_z ℝ}
    (hRange : LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin) :
    LinearMap.ker Nᵀ.mulVecLin = LinearMap.range A_eᵀ.mulVecLin := by
  classical
  have hAN : A_e * N = 0 := mul_eq_zero_of_range_le_ker hRange.le
  have hNT : Nᵀ * A_eᵀ = 0 := by rw [← Matrix.transpose_mul, hAN, Matrix.transpose_zero]
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    set W : Submodule ℝ (n → ℝ) := LinearMap.range A_eᵀ.mulVecLin
    set K : Submodule ℝ (n → ℝ) := LinearMap.ker A_e.mulVecLin
    have hdisj : W ⊓ K = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases hx with ⟨⟨u, hu⟩, hk⟩
      change x ∈ LinearMap.ker A_e.mulVecLin at hk
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hk
      change A_eᵀ *ᵥ u = x at hu
      have hdot : x ⬝ᵥ x = 0 := by
        calc
          x ⬝ᵥ x = (A_eᵀ *ᵥ u) ⬝ᵥ x := by rw [hu]
          _ = u ⬝ᵥ (A_e *ᵥ x) := by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
          _ = 0 := by rw [hk, dotProduct_zero]
      exact (Submodule.mem_bot ℝ).mpr (dotProduct_self_eq_zero.mp hdot)
    have hrankW : Module.finrank ℝ ↥W = A_e.rank := by
      change A_eᵀ.rank = A_e.rank
      exact Matrix.rank_transpose A_e
    have hrankK : A_e.rank + Module.finrank ℝ ↥K = Module.finrank ℝ (n → ℝ) := by
      have h := LinearMap.finrank_range_add_finrank_ker A_e.mulVecLin
      simpa only [Matrix.rank, K] using h
    have hsup_rank : Module.finrank ℝ ↥(W ⊔ K) = Module.finrank ℝ (n → ℝ) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W K
      rw [hdisj, finrank_bot, add_zero, hrankW] at h
      exact h.trans hrankK
    have htop : W ⊔ K = ⊤ := Submodule.eq_top_of_finrank_eq hsup_rank
    have hv_mem : v ∈ W ⊔ K := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp hv_mem with ⟨w, hw, k, hk, hwk⟩
    rcases hw with ⟨dLamE, rfl⟩
    have hk_range : k ∈ LinearMap.range N.mulVecLin := by rw [hRange]; exact hk
    rcases hk_range with ⟨z, hz⟩
    change N *ᵥ z = k at hz
    change A_eᵀ *ᵥ dLamE + k = v at hwk
    have hNz : Nᵀ *ᵥ (N *ᵥ z) = 0 := by
      have h1 : Nᵀ *ᵥ (A_eᵀ *ᵥ dLamE) = 0 := by
        rw [Matrix.mulVec_mulVec, hNT, Matrix.zero_mulVec]
      rw [← hwk, Matrix.mulVec_add, h1, zero_add, ← hz] at hv
      exact hv
    have hkdot : k ⬝ᵥ k = 0 := by
      calc
        k ⬝ᵥ k = (N *ᵥ z) ⬝ᵥ k := by rw [hz]
        _ = (z ᵥ* Nᵀ) ⬝ᵥ k := by rw [Matrix.vecMul_transpose]
        _ = z ⬝ᵥ (Nᵀ *ᵥ k) := by rw [Matrix.dotProduct_mulVec]
        _ = 0 := by rw [← hz, hNz, dotProduct_zero]
    have hk0 : k = 0 := dotProduct_self_eq_zero.mp hkdot
    refine ⟨dLamE, ?_⟩
    rw [Matrix.mulVecLin_apply, ← hwk, hk0, add_zero]
  · intro v hv
    rcases hv with ⟨u, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hNT, Matrix.zero_mulVec]

/-- Equivalence between the equality-feasible augmented KKT system `IsAugmentedStep ... 0` and
the null-space projected normal system together with dual recovery, when
`LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin`. -/
theorem isAugmentedStep_iff_isProjectedNormalStep [Fintype n] [Fintype m_e] [Fintype n_z]
    {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ} {N : Matrix n n_z ℝ}
    (hRange : LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin)
    {r1 : n → ℝ} {dX : n → ℝ} {dLamE : m_e → ℝ} :
    IsAugmentedStep Φ A_e r1 0 dX dLamE ↔
      ∃ dZ : n_z → ℝ, dX = N *ᵥ dZ ∧
        IsProjectedNormalStep Φ N r1 dZ ∧
        IsDualRecoveryStep Φ A_e r1 dX dLamE := by
  have hAN : A_e * N = 0 := mul_eq_zero_of_range_le_ker hRange.le
  have hNT : Nᵀ * A_eᵀ = 0 := by rw [← Matrix.transpose_mul, hAN, Matrix.transpose_zero]
  rw [isAugmentedStep_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hAe0 : A_e *ᵥ dX = 0 := neg_eq_zero.mp h2
    have hker : dX ∈ LinearMap.ker A_e.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hAe0
    have hmem : dX ∈ LinearMap.range N.mulVecLin := by rw [hRange]; exact hker
    rcases hmem with ⟨dZ, hdZ⟩
    change N *ᵥ dZ = dX at hdZ
    refine ⟨dZ, hdZ.symm, ?_, ?_⟩
    · rw [isProjectedNormalStep_iff, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hdZ]
      have hPhiX : Φ *ᵥ dX = r1 + A_eᵀ *ᵥ dLamE := sub_eq_iff_eq_add.mp h1
      rw [hPhiX, Matrix.mulVec_add, Matrix.mulVec_mulVec, hNT, Matrix.zero_mulVec, add_zero]
    · rw [isDualRecoveryStep_iff]
      ext i
      have h1i := congrFun h1 i
      simp only [Pi.sub_apply] at h1i ⊢
      linarith
  · rintro ⟨dZ, hdX, _, hdual⟩
    rw [isDualRecoveryStep_iff] at hdual
    refine ⟨?_, ?_⟩
    · ext i
      have hi := congrFun hdual i
      simp only [Pi.sub_apply] at hi ⊢
      linarith
    · rw [hdX, Matrix.mulVec_mulVec, hAN, Matrix.zero_mulVec, neg_zero]

/-- Under equality feasibility `A_e *ᵥ y = b_e` (`rhsR2 = 0`), injectivity of `N.mulVec`, and
`LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin`, a pair `(dX, dLamE)` solves the
augmented system if and only if there is a unique `dZ` with `dX = N *ᵥ dZ` solving the projected
normal equations and `dLamE` solving the dual recovery equation. -/
theorem isAugmentedStep_rhsR2_iff_existsUnique_projectedNormalStep
    [Fintype n] [Fintype m_e] [Fintype n_z]
    {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ} {b_e : m_e → ℝ} {y : n → ℝ}
    {N : Matrix n n_z ℝ}
    (hy : A_e *ᵥ y = b_e)
    (hN : Function.Injective N.mulVec)
    (hRange : LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin)
    {r1 : n → ℝ} {dX : n → ℝ} {dLamE : m_e → ℝ} :
    IsAugmentedStep Φ A_e r1 (rhsR2 A_e b_e y) dX dLamE ↔
      ∃! dZ : n_z → ℝ, dX = N *ᵥ dZ ∧
        IsProjectedNormalStep Φ N r1 dZ ∧
        IsDualRecoveryStep Φ A_e r1 dX dLamE := by
  have hr2 : rhsR2 A_e b_e y = 0 := rhsR2_eq_zero_iff.mpr hy
  rw [hr2, isAugmentedStep_iff_isProjectedNormalStep hRange]
  constructor
  · rintro ⟨dZ, hdX, hp, hd⟩
    refine ⟨dZ, ⟨hdX, hp, hd⟩, fun dZ' ⟨hdX', _, _⟩ ↦ hN (hdX'.symm.trans hdX)⟩
  · rintro ⟨dZ, hprops, _⟩
    exact ⟨dZ, hprops⟩

/-- Unique solvability of the projected normal equations `IsProjectedNormalStep` when
`Nᵀ * Φ * N` is positive definite. -/
theorem existsUnique_projectedNormalStep [Fintype n] [Fintype n_z]
    {Φ : Matrix n n ℝ} {N : Matrix n n_z ℝ}
    (hPhiN : (Nᵀ * Φ * N).PosDef) (r1 : n → ℝ) :
    ∃! dZ : n_z → ℝ, IsProjectedNormalStep Φ N r1 dZ := by
  classical
  have hS : IsUnit (Nᵀ * Φ * N) := hPhiN.isUnit
  refine ⟨(Nᵀ * Φ * N)⁻¹ *ᵥ (Nᵀ *ᵥ r1), ?_, fun dZ hdZ ↦ ?_⟩
  · dsimp only
    rw [isProjectedNormalStep_iff]
    exact (isUnit_mulVec_eq_iff hS).mpr rfl
  · dsimp only at hdZ
    rw [isProjectedNormalStep_iff] at hdZ
    exact (isUnit_mulVec_eq_iff hS).mp hdZ

/-- Whenever `LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin` and `dZ` solves
`IsProjectedNormalStep Φ N r1 dZ`, there exists an equality multiplier step `dLamE` solving
`IsDualRecoveryStep Φ A_e r1 (N *ᵥ dZ) dLamE`. -/
theorem exists_isDualRecoveryStep_of_isProjectedNormalStep [Fintype n] [Fintype m_e] [Fintype n_z]
    {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ} {N : Matrix n n_z ℝ}
    (hRange : LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin)
    {r1 : n → ℝ} {dZ : n_z → ℝ} (hp : IsProjectedNormalStep Φ N r1 dZ) :
    ∃ dLamE : m_e → ℝ, IsDualRecoveryStep Φ A_e r1 (N *ᵥ dZ) dLamE := by
  rw [isProjectedNormalStep_iff] at hp
  have hker : Φ *ᵥ (N *ᵥ dZ) - r1 ∈ LinearMap.ker Nᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hp, sub_self]
  rw [ker_transpose_mulVecLin_eq_range_transpose_mulVecLin hRange, LinearMap.mem_range] at hker
  rcases hker with ⟨dLamE, hdLamE⟩
  exact ⟨dLamE, isDualRecoveryStep_iff.mpr hdLamE⟩

/-- Uniqueness of the dual recovery step `dLamE` when `A_e` has full row rank. -/
theorem unique_isDualRecoveryStep [Fintype n] [Fintype m_e]
    {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ} (hAe : A_e.HasFullRowRank)
    {r1 dX : n → ℝ} {dLamE₁ dLamE₂ : m_e → ℝ}
    (h₁ : IsDualRecoveryStep Φ A_e r1 dX dLamE₁)
    (h₂ : IsDualRecoveryStep Φ A_e r1 dX dLamE₂) :
    dLamE₁ = dLamE₂ := by
  rw [isDualRecoveryStep_iff] at h₁ h₂
  exact hAe.transpose_mulVec_injective (h₁.trans h₂.symm)

/-- Existence and uniqueness of the dual recovery step `dLamE` from a solution `dZ` of the
projected normal equations when `A_e` has full row rank and
`LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin`. -/
theorem existsUnique_isDualRecoveryStep [Fintype n] [Fintype m_e] [Fintype n_z]
    {Φ : Matrix n n ℝ} {A_e : Matrix m_e n ℝ} {N : Matrix n n_z ℝ}
    (hAe : A_e.HasFullRowRank)
    (hRange : LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin)
    {r1 : n → ℝ} {dZ : n_z → ℝ} (hp : IsProjectedNormalStep Φ N r1 dZ) :
    ∃! dLamE : m_e → ℝ, IsDualRecoveryStep Φ A_e r1 (N *ᵥ dZ) dLamE := by
  obtain ⟨dLamE, hd⟩ := exists_isDualRecoveryStep_of_isProjectedNormalStep hRange hp
  exact ⟨dLamE, hd, fun dLamE' hd' ↦ unique_isDualRecoveryStep hAe hd' hd⟩

end NormalAndProjectedSystems

/-! ### 4. Convergence-Criterion Discrepancy (Section 3, Line 349 & Algorithm 1) and Repair -/

section ConvergenceCriterionErratum

private noncomputable def sampleH : Matrix (Fin 2) (Fin 2) ℝ := 1
private noncomputable def sampleAe : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else -1
private noncomputable def sampleAi : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
private noncomputable def sampleN : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)

private lemma sampleH_mulVec (v : Fin 2 → ℝ) : sampleH *ᵥ v = v := Matrix.one_mulVec v

private lemma sampleAe_mulVec (v : Fin 2 → ℝ) (i : Fin 1) : (sampleAe *ᵥ v) i = v 0 - v 1 := by
  fin_cases i
  simp only [sampleAe, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, one_mul]
  norm_num; ring

private lemma sampleAi_mulVec (v : Fin 2 → ℝ) (i : Fin 1) : (sampleAi *ᵥ v) i = v 0 := by
  fin_cases i; simp [sampleAi, Matrix.mulVec, dotProduct]

private lemma sampleAe_transpose_mulVec (u : Fin 1 → ℝ) (i : Fin 2) :
    (sampleAeᵀ *ᵥ u) i = if i = 0 then u 0 else -u 0 := by
  fin_cases i <;> simp [sampleAe, Matrix.mulVec, dotProduct]

private lemma sampleAi_transpose_mulVec (u : Fin 1 → ℝ) (i : Fin 2) :
    (sampleAiᵀ *ᵥ u) i = if i = 0 then u 0 else 0 := by
  fin_cases i <;> simp [sampleAi, Matrix.mulVec, dotProduct]

private lemma sampleN_transpose_mulVec (v : Fin 2 → ℝ) (j : Fin 1) :
    (sampleNᵀ *ᵥ v) j = v 0 + v 1 := by
  fin_cases j; simp [sampleN, Matrix.mulVec, dotProduct]

private lemma sampleH_posDef : sampleH.PosDef := Matrix.PosDef.one

private lemma sampleAe_hasFullRowRank : sampleAe.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
  intro v
  refine ⟨fun j ↦ if j = 0 then v 0 else 0, ?_⟩
  ext i; fin_cases i; rw [sampleAe_mulVec]; simp

private lemma sampleAe_mul_sampleN : sampleAe * sampleN = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [sampleAe, sampleN, Matrix.mul_apply]

private lemma sampleN_injective : Function.Injective sampleN.mulVec := by
  intro z₁ z₂ hz; ext j; fin_cases j
  simpa [sampleN, Matrix.mulVec, dotProduct] using congrFun hz 0

private lemma sampleN_range_eq_ker :
    LinearMap.range sampleN.mulVecLin = LinearMap.ker sampleAe.mulVecLin := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨z, rfl⟩; rw [Matrix.mulVec_mulVec, sampleAe_mul_sampleN, Matrix.zero_mulVec]
  · intro hx
    have h0 := congrFun hx 0
    rw [sampleAe_mulVec, Pi.zero_apply] at h0
    refine ⟨fun _ ↦ x 0, ?_⟩
    ext i; fin_cases i
    · simp [sampleN, Matrix.mulVec, dotProduct]
    · simp [sampleN, Matrix.mulVec, dotProduct]; linarith

/-- Discrepancy witness 1a (strictly feasible non-complementarity): on a concrete
full-row-rank SPD convex QP with `A_e *ᵥ y = b_e`, `wI = A_i *ᵥ y - b_i > 0`, and `lamI > 0`,
the predictor vector `predictorF` vanishes identically so `Nᵀ *ᵥ rhsR1FromF ... predictorF = 0`
for every `lamE`, yet `lamI j * wI j > 0` and `¬ IsKKTZero ... 0`. -/
theorem predictor_projected_r1_zero_non_kkt_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (A_e : Matrix (Fin 1) (Fin 2) ℝ)
      (b_e : Fin 1 → ℝ) (A_i : Matrix (Fin 1) (Fin 2) ℝ) (b_i : Fin 1 → ℝ)
      (N : Matrix (Fin 2) (Fin 1) ℝ) (y : Fin 2 → ℝ) (lamI wI : Fin 1 → ℝ),
      H.PosDef ∧ A_e.HasFullRowRank ∧ A_e * N = 0 ∧ Function.Injective N.mulVec ∧
      LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin ∧
      A_e *ᵥ y = b_e ∧ wI = A_i *ᵥ y - b_i ∧ (∀ j, 0 < wI j ∧ 0 < lamI j) ∧
      (∀ lamE, Nᵀ *ᵥ rhsR1FromF H g A_e A_i y lamE (predictorF A_i b_i y lamI wI) = 0) ∧
      (∀ j, 0 < lamI j * wI j) ∧
      (∀ lamE, ¬ IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI 0) := by
  let g : Fin 2 → ℝ := 0; let b_e : Fin 1 → ℝ := 0; let b_i : Fin 1 → ℝ := fun _ ↦ -1
  let y : Fin 2 → ℝ := 0; let wI : Fin 1 → ℝ := fun _ ↦ 1; let lamI : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨sampleH, g, sampleAe, b_e, sampleAi, b_i, sampleN, y, lamI, wI,
    sampleH_posDef, sampleAe_hasFullRowRank, sampleAe_mul_sampleN, sampleN_injective,
    sampleN_range_eq_ker, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [b_e, y]
  · ext j; rw [Pi.sub_apply, sampleAi_mulVec]; simp [y, wI, b_i]
  · exact fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩
  · intro lamE
    rw [nullSpace_rhsR1FromF_eq sampleAe_mul_sampleN]
    have hF : predictorF sampleAi b_i y lamI wI = 0 := by
      ext j; rw [predictorF_apply, sampleAi_mulVec]; simp [y, b_i, lamI, wI]
    simp [hF, g, y]
  · intro j; norm_num [lamI, wI]
  · intro lamE hkkt; have h4 := kktK4_eq_zero_iff.mp hkkt.k4_eq_zero 0; norm_num [lamI, wI] at h4

/-- Discrepancy witness 1b (inequality-infeasible false positive): on a concrete
full-row-rank SPD convex QP with `A_e *ᵥ y = b_e`, `wI > 0`, `lamI > 0`, and strictly violated
inequality constraint `(A_i *ᵥ y) j < b_i j`, the projected predictor residual
`Nᵀ *ᵥ rhsR1FromF ... predictorF` vanishes identically for every `lamE`, yet `¬ IsKKTZero ... 0`. -/
theorem predictor_projected_r1_zero_infeasible_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (A_e : Matrix (Fin 1) (Fin 2) ℝ)
      (b_e : Fin 1 → ℝ) (A_i : Matrix (Fin 1) (Fin 2) ℝ) (b_i : Fin 1 → ℝ)
      (N : Matrix (Fin 2) (Fin 1) ℝ) (y : Fin 2 → ℝ) (lamI wI : Fin 1 → ℝ),
      H.PosDef ∧ A_e.HasFullRowRank ∧ A_e * N = 0 ∧ Function.Injective N.mulVec ∧
      LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin ∧
      A_e *ᵥ y = b_e ∧ (∀ j, (A_i *ᵥ y) j < b_i j) ∧ (∀ j, 0 < wI j ∧ 0 < lamI j) ∧
      (∀ lamE, Nᵀ *ᵥ rhsR1FromF H g A_e A_i y lamE (predictorF A_i b_i y lamI wI) = 0) ∧
      (∀ lamE, ¬ IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI 0) := by
  let g : Fin 2 → ℝ := 0; let b_e : Fin 1 → ℝ := 0; let b_i : Fin 1 → ℝ := fun _ ↦ 2
  let y : Fin 2 → ℝ := fun _ ↦ 1; let wI : Fin 1 → ℝ := fun _ ↦ 1
  let lamI : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨sampleH, g, sampleAe, b_e, sampleAi, b_i, sampleN, y, lamI, wI,
    sampleH_posDef, sampleAe_hasFullRowRank, sampleAe_mul_sampleN, sampleN_injective,
    sampleN_range_eq_ker, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; rw [sampleAe_mulVec]; simp [b_e, y]
  · intro j; rw [sampleAi_mulVec]; norm_num [y, b_i]
  · exact fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩
  · intro lamE
    rw [nullSpace_rhsR1FromF_eq sampleAe_mul_sampleN]
    have hF : predictorF sampleAi b_i y lamI wI = fun _ ↦ 2 := by
      ext j; rw [predictorF_apply, sampleAi_mulVec]; norm_num [y, b_i, lamI, wI]
    rw [hF]; ext k; rw [sampleN_transpose_mulVec, Pi.zero_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sampleH_mulVec, sampleAi_transpose_mulVec]
    norm_num [g, y]
  · intro lamE hkkt; have h4 := kktK4_eq_zero_iff.mp hkkt.k4_eq_zero 0; norm_num [lamI, wI] at h4

/-- Discrepancy witness 2 (failure of convergence along an active-constraint KKT limit): on a
concrete full-row-rank SPD convex QP, there exists an explicit sequence
`(ySeq, lamESeq, lamSeq, wSeq)` with `wSeq > 0`, `lamSeq > 0`, `kktK1 = 0`, `kktK2 = 0`,
converging to an active-constraint KKT point `(yStar, lamEStar, lamStar, 0)` with `kktK3 → 0` and
`kktK4 → 0` as `k → ∞`, while `Nᵀ *ᵥ rhsR1FromF ... predictorF` stays constant and nonzero for
all `k`. -/
theorem predictor_projected_r1_bounded_below_along_kkt_limit :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (A_e : Matrix (Fin 1) (Fin 2) ℝ)
      (b_e : Fin 1 → ℝ) (A_i : Matrix (Fin 1) (Fin 2) ℝ) (b_i : Fin 1 → ℝ)
      (N : Matrix (Fin 2) (Fin 1) ℝ) (yStar : Fin 2 → ℝ) (lamEStar lamStar : Fin 1 → ℝ)
      (ySeq : ℕ → Fin 2 → ℝ) (lamESeq lamSeq wSeq : ℕ → Fin 1 → ℝ) (c : Fin 1 → ℝ),
      H.PosDef ∧ A_e.HasFullRowRank ∧ A_e * N = 0 ∧ Function.Injective N.mulVec ∧
      LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin ∧
      IsKKTZero H g A_e b_e A_i b_i yStar lamEStar lamStar 0 0 ∧
      A_i *ᵥ yStar = b_i ∧ (∀ j, 0 < lamStar j) ∧
      (∀ k, (∀ j, 0 < wSeq k j ∧ 0 < lamSeq k j) ∧
        kktK1 H g A_e A_i (ySeq k) (lamESeq k) (lamSeq k) = 0 ∧
        kktK2 A_e b_e (ySeq k) = 0) ∧
      Filter.Tendsto ySeq Filter.atTop (nhds yStar) ∧
      Filter.Tendsto lamESeq Filter.atTop (nhds lamEStar) ∧
      Filter.Tendsto lamSeq Filter.atTop (nhds lamStar) ∧
      Filter.Tendsto wSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ kktK3 A_i b_i (ySeq k) (wSeq k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ kktK4 (lamSeq k) (wSeq k) 0) Filter.atTop (nhds 0) ∧
      c ≠ 0 ∧
      (∀ k lamE,
        Nᵀ *ᵥ rhsR1FromF H g A_e A_i (ySeq k) lamE
          (predictorF A_i b_i (ySeq k) (lamSeq k) (wSeq k)) = c) := by
  let g : Fin 2 → ℝ := 0
  let b_e : Fin 1 → ℝ := 0
  let b_i : Fin 1 → ℝ := fun _ ↦ 1
  let yStar : Fin 2 → ℝ := fun _ ↦ 1
  let lamEStar : Fin 1 → ℝ := fun _ ↦ -1
  let lamStar : Fin 1 → ℝ := fun _ ↦ 2
  let eps : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let ySeq : ℕ → Fin 2 → ℝ := fun k _ ↦ 1 + eps k
  let lamESeq : ℕ → Fin 1 → ℝ := fun k _ ↦ -(1 + eps k)
  let lamSeq : ℕ → Fin 1 → ℝ := fun k _ ↦ 2 + 2 * eps k
  let wSeq : ℕ → Fin 1 → ℝ := fun k _ ↦ (1 + eps k) * eps k
  let c : Fin 1 → ℝ := fun _ ↦ -2
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ div_pos zero_lt_one (by positivity)
  have heps_lim : Filter.Tendsto eps Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨sampleH, g, sampleAe, b_e, sampleAi, b_i, sampleN,
    yStar, lamEStar, lamStar, ySeq, lamESeq, lamSeq, wSeq, c,
    sampleH_posDef, sampleAe_hasFullRowRank, sampleAe_mul_sampleN, sampleN_injective,
    sampleN_range_eq_ker, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isKKTZero_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      rw [kktK1_apply, sampleH_mulVec, sampleAe_transpose_mulVec, sampleAi_transpose_mulVec]
      fin_cases i <;> norm_num [g, yStar, lamEStar, lamStar]
    · ext i; rw [kktK2_apply, sampleAe_mulVec]; simp [b_e, yStar]
    · ext j; rw [kktK3_apply, sampleAi_mulVec]; simp [b_i, yStar]
    · ext j; simp [kktK4_apply]
  · ext j; rw [sampleAi_mulVec]
  · intro j; norm_num [lamStar]
  · intro k
    have hk : 0 < eps k := heps_pos k
    refine ⟨fun j ↦ ⟨mul_pos (by linarith) hk, by linarith⟩, ?_, ?_⟩
    · ext i
      rw [kktK1_apply, sampleH_mulVec, sampleAe_transpose_mulVec, sampleAi_transpose_mulVec]
      fin_cases i
      · simp [g, ySeq, lamESeq, lamSeq]; ring
      · simp [g, ySeq, lamESeq, lamSeq]
    · ext i; rw [kktK2_apply, sampleAe_mulVec]; simp [b_e, ySeq]
  · rw [tendsto_pi_nhds]; intro i
    simpa only [ySeq, yStar, add_zero] using tendsto_const_nhds.add heps_lim
  · rw [tendsto_pi_nhds]; intro i
    simpa only [lamESeq, lamEStar, add_zero] using (tendsto_const_nhds.add heps_lim).neg
  · rw [tendsto_pi_nhds]; intro i
    simpa only [lamSeq, lamStar, mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul heps_lim)
  · rw [tendsto_pi_nhds]; intro i
    simpa only [wSeq, Pi.zero_apply, mul_zero] using
      (tendsto_const_nhds.add heps_lim).mul heps_lim
  · rw [tendsto_pi_nhds]; intro j
    have hk3_eq : (fun k ↦ kktK3 sampleAi b_i (ySeq k) (wSeq k) j) = fun k ↦ eps k * eps k := by
      ext k; rw [kktK3_apply, sampleAi_mulVec]; simp only [ySeq, b_i, wSeq]; ring
    rw [hk3_eq]
    simpa only [Pi.zero_apply, mul_zero] using heps_lim.mul heps_lim
  · rw [tendsto_pi_nhds]; intro j
    have hk4_eq : (fun k ↦ kktK4 (lamSeq k) (wSeq k) 0 j) =
        fun k ↦ (2 + 2 * eps k) * ((1 + eps k) * eps k) := by
      ext k; simp [kktK4_apply, lamSeq, wSeq]
    rw [hk4_eq]
    simpa only [Pi.zero_apply, mul_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul heps_lim)).mul
        ((tendsto_const_nhds.add heps_lim).mul heps_lim)
  · intro hc0; have h0 := congrFun hc0 0; norm_num [c] at h0
  · intro k lamE
    rw [nullSpace_rhsR1FromF_eq sampleAe_mul_sampleN]
    have hne1 : 1 + eps k ≠ 0 := by linarith [heps_pos k]
    have hne_eps : eps k ≠ 0 := (heps_pos k).ne'
    have hF : predictorF sampleAi b_i (ySeq k) (lamSeq k) (wSeq k) = fun _ ↦ 2 * eps k := by
      ext j; rw [predictorF_apply, sampleAi_mulVec]; simp only [ySeq, b_i, lamSeq, wSeq]
      field_simp; ring
    rw [hF]
    ext i
    rw [sampleN_transpose_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sampleH_mulVec, sampleAi_transpose_mulVec]
    simp [g, ySeq, c]; ring

/-- Sharp repaired convergence characterization without evaluating `lamE`: when
`LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin`, there exists an equality multiplier
`lamE` achieving `IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI 0` if and only if the true
null-space stationarity residual `Nᵀ *ᵥ (H *ᵥ y + g - A_iᵀ *ᵥ lamI)`, equality feasibility
`kktK2`, inequality slack consistency `kktK3`, and complementarity `lamI j * wI j` all vanish. -/
theorem exists_lamE_isKKTZero_iff_nullSpace_kkt {n m_e m_i n_z : Type*}
    [Fintype n] [Fintype m_e] [Fintype m_i] [Fintype n_z]
    {H : Matrix n n ℝ} {g : n → ℝ} {A_e : Matrix m_e n ℝ} {b_e : m_e → ℝ}
    {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ} {N : Matrix n n_z ℝ}
    (hRange : LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin)
    {y : n → ℝ} {lamI wI : m_i → ℝ} :
    (∃ lamE : m_e → ℝ, IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI 0) ↔
      Nᵀ *ᵥ (H *ᵥ y + g - A_iᵀ *ᵥ lamI) = 0 ∧
        kktK2 A_e b_e y = 0 ∧
        kktK3 A_i b_i y wI = 0 ∧
        (∀ j, lamI j * wI j = 0) := by
  have hk1_iff : (∃ lamE : m_e → ℝ, kktK1 H g A_e A_i y lamE lamI = 0) ↔
      Nᵀ *ᵥ (H *ᵥ y + g - A_iᵀ *ᵥ lamI) = 0 := by
    have hmem : (∃ lamE : m_e → ℝ, kktK1 H g A_e A_i y lamE lamI = 0) ↔
        H *ᵥ y + g - A_iᵀ *ᵥ lamI ∈ LinearMap.range A_eᵀ.mulVecLin := by
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, kktK1_def]
      constructor <;> rintro ⟨lamE, h⟩ <;> refine ⟨lamE, ?_⟩ <;> ext i <;>
        have hi := congrFun h i <;>
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢ <;> linarith
    rw [hmem, ← ker_transpose_mulVecLin_eq_range_transpose_mulVecLin hRange,
      LinearMap.mem_ker, Matrix.mulVecLin_apply]
  simp only [isKKTZero_iff, kktK4_eq_zero_iff]
  constructor
  · rintro ⟨lamE, hk1, hk2, hk3, hk4⟩
    exact ⟨hk1_iff.mp ⟨lamE, hk1⟩, hk2, hk3, hk4⟩
  · rintro ⟨hstat, hk2, hk3, hk4⟩
    obtain ⟨lamE, hk1⟩ := hk1_iff.mpr hstat
    exact ⟨lamE, hk1, hk2, hk3, hk4⟩

/-- Non-vacuity witness on `Fin 2`, `Fin 1`, `Fin 1`: joint inhabitation of a full-row-rank SPD QP
at an equality-feasible interior point, with matching unique solutions of the linearized KKT,
augmented, classical normal, projected normal, and dual recovery systems. -/
theorem exists_isProjectedNormalStep_and_isAugmentedStep_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (A_e : Matrix (Fin 1) (Fin 2) ℝ)
      (b_e : Fin 1 → ℝ) (A_i : Matrix (Fin 1) (Fin 2) ℝ) (b_i : Fin 1 → ℝ)
      (N : Matrix (Fin 2) (Fin 1) ℝ) (y : Fin 2 → ℝ) (lamE lamI wI : Fin 1 → ℝ)
      (dX : Fin 2 → ℝ) (dLamE dLamI dWI dZ : Fin 1 → ℝ),
      H.PosDef ∧ A_e.HasFullRowRank ∧
      LinearMap.range N.mulVecLin = LinearMap.ker A_e.mulVecLin ∧
      A_e *ᵥ y = b_e ∧ (∀ j, 0 < wI j ∧ 0 < lamI j) ∧
      IsLinearizedKKTStep H g A_e b_e A_i b_i y lamE lamI wI (fun j ↦ lamI j * wI j)
        dX dLamE dLamI dWI ∧
      IsAugmentedStep (phiMatrix H A_i wI lamI) A_e
        (rhsR1FromF H g A_e A_i y lamE (predictorF A_i b_i y lamI wI))
        (rhsR2 A_e b_e y) dX dLamE ∧
      IsClassicalNormalStep (phiMatrix H A_i wI lamI) A_e
        (rhsR1FromF H g A_e A_i y lamE (predictorF A_i b_i y lamI wI))
        (rhsR2 A_e b_e y) dLamE ∧
      dX = N *ᵥ dZ ∧
      IsProjectedNormalStep (phiMatrix H A_i wI lamI) N
        (rhsR1FromF H g A_e A_i y lamE (predictorF A_i b_i y lamI wI)) dZ ∧
      IsDualRecoveryStep (phiMatrix H A_i wI lamI) A_e
        (rhsR1FromF H g A_e A_i y lamE (predictorF A_i b_i y lamI wI)) dX dLamE := by
  let g : Fin 2 → ℝ := 0
  let b_e : Fin 1 → ℝ := 0
  let b_i : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := 0
  let lamE : Fin 1 → ℝ := 0
  let lamI : Fin 1 → ℝ := fun _ ↦ 1
  let wI : Fin 1 → ℝ := fun _ ↦ 1
  let r1 := rhsR1FromF sampleH g sampleAe sampleAi y lamE (predictorF sampleAi b_i y lamI wI)
  have hPhi : (phiMatrix sampleH sampleAi wI lamI).PosDef :=
    posDef_phiMatrix_of_posDef sampleH_posDef fun _ ↦ ⟨zero_lt_one, zero_le_one⟩
  have hPhiN : (sampleNᵀ * phiMatrix sampleH sampleAi wI lamI * sampleN).PosDef :=
    posDef_projectedPhi_of_posDef hPhi sampleN_injective
  obtain ⟨dZ, hdZ, _⟩ := existsUnique_projectedNormalStep hPhiN r1
  obtain ⟨dLamE, hdLamE⟩ :=
    exists_isDualRecoveryStep_of_isProjectedNormalStep sampleN_range_eq_ker hdZ
  let dX := sampleN *ᵥ dZ
  have haug0 : IsAugmentedStep (phiMatrix sampleH sampleAi wI lamI) sampleAe r1 0 dX dLamE :=
    (isAugmentedStep_iff_isProjectedNormalStep sampleN_range_eq_ker).mpr ⟨dZ, rfl, hdZ, hdLamE⟩
  have hy : sampleAe *ᵥ y = b_e := by simp [y, b_e]
  have haug : IsAugmentedStep (phiMatrix sampleH sampleAi wI lamI) sampleAe r1
      (rhsR2 sampleAe b_e y) dX dLamE := by
    rwa [rhsR2_eq_zero_iff.mpr hy]
  have hraw : rhsR1Raw sampleH g sampleAe sampleAi b_i y lamE lamI wI (fun j ↦ lamI j * wI j) =
      r1 := rhsR1Raw_predictor_eq sampleH g sampleAe sampleAi b_i y lamE fun _ ↦ one_ne_zero
  have haug_raw : IsAugmentedStep (phiMatrix sampleH sampleAi wI lamI) sampleAe
      (rhsR1Raw sampleH g sampleAe sampleAi b_i y lamE lamI wI (fun j ↦ lamI j * wI j))
      (rhsR2 sampleAe b_e y) dX dLamE := by rwa [hraw]
  let dWI := sampleAi *ᵥ dX - kktK3 sampleAi b_i y wI
  let dLamI := fun j ↦
    (lamI j * (kktK3 sampleAi b_i y wI j - (sampleAi *ᵥ dX) j) - lamI j * wI j) / wI j
  have hlin := (isLinearizedKKTStep_iff_isAugmentedStep fun _ ↦ one_ne_zero).mpr
    ⟨haug_raw, rfl, rfl⟩
  have hclas := (isAugmentedStep_iff_isClassicalNormalStep hPhi).mp haug
  exact ⟨sampleH, g, sampleAe, b_e, sampleAi, b_i, sampleN, y, lamE, lamI, wI,
    dX, dLamE, dLamI, dWI, dZ, sampleH_posDef, sampleAe_hasFullRowRank, sampleN_range_eq_ker,
    hy, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, hlin, haug, hclas.1, rfl, hdZ, hdLamE⟩

end ConvergenceCriterionErratum

end Papers.arxiv_2109_03338
