module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Mou Sun, and Wotao Yin,
   "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs",
   arXiv:2102.11980 (2021-02-23), https://arxiv.org/abs/2102.11980. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Optimization.LinearProgramming.BlockAngular
public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.Defs
public import TauCeti.Analysis.Convex.L1Ball

/-!
# Definitions and Structural Lemmas for Two-Block MILP Decomposition

Foundational definitions, algebraic and topological properties, and block-angular decomposition
bridges for two-block MILPs formalized from Kaizhao Sun, Mou Sun, and Wotao Yin,
"Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs"
(`arXiv:2102.11980`, 2021-02-23).

## Main declarations

- **Norms, balls, diameters**: `l1Norm`, `matrixL1OpNorm`, `closedL1Ball`, `diamLinfty`,
  `l1Norm_mulVec_le`, `closedL1Ball_eq_vadd_smul_l1Ball`, `dotProduct_sub_le_l1Norm_mul_diamLinfty`.
- **Two-block MILP & standing assumptions**: `TwoBlockMILP`, `TwoBlockMILP.residual`,
  `TwoBlockMILP.obj`, `trailingCoords`, `milConstraintSet`, `IsMILRepresentable`,
  `TwoBlockMILP.CouplingFeasible`, `TwoBlockMILP.optVal`, `TwoBlockMILP.IsPrimalOptimal`,
  `TwoBlockMILP.primalArgmin`, `TwoBlockMILP.IsEpsSolution`, `TwoBlockMILP.pPerturbEReal`,
  `TwoBlockMILP.IsAssumption21`, and attainment/compactness consequences.
- **AL, duality, value functions, cuts**: `TwoBlockMILP.alFun`, `TwoBlockMILP.alDualFun`,
  `TwoBlockMILP.alDualOptVal`, `TwoBlockMILP.alArgmin`, `TwoBlockMILP.dualOptSet`,
  `TwoBlockMILP.PairSupportsExactPenalization`, `TwoBlockMILP.SupportsExactPenalization`,
  `TwoBlockMILP.valueFun`, `TwoBlockMILP.penaltyValueFun`, `TwoBlockMILP.alRelaxFun`,
  `dualConstraintSet`, `reverseNormCut`, `lowerApprox`, `TwoBlockMILP.alCut`,
  `alDualFun_attained`, `concaveOn_alDualFun`, `isClosed_dualOptSet`,
  `alDualFun_eq_sInf_valueFun`, `valueFun_lipschitz`, `alRelaxFun_eq_valueFun_sub`,
  `alRelaxFun_lipschitz`.
- **Block-angular structure**: `blockRowEquiv`, `blockColEquiv`, `blockAngularMILP`,
  `blockAngularMILP_mem_X_iff`, `blockAngularMILP_residual_l1Norm_eq_sum`,
  `blockAngularMILP_valueFun_eq_sum`, `blockAngularMILP_alRelaxFun_eq_sum`,
  `blockAngularMILP_isBlockAngularPrimalFeasible_iff`.

## Source correspondence

- `S1_Introduction.tex`: `\label{eq: MIP}`, `\label{eq: block}`, `\label{eq: AL}`,
  `\label{eq: dual function}`, `\label{eq: dual problem}`, Section 1.4.
- `S2_Literature.tex`: `\label{assumption: mip}`, `\label{eq: XZ MIP}`, `\label{def: approximate}`,
  `\label{def: exact penalization}`, `\label{thm: exact}`, `\label{def: reversed norm}`,
  `\label{eq: lower approx}`, `\label{eq: R_rho}`, `\label{eq: further_relax}`,
  `dualConstraintSet`, `\label{eq: generalized cut}`.
- `S3_ALM.tex`: `\label{eq: value function}`, `\label{eq: primal subproblem z}`,
  `\label{lemma: value function}`, `TwoBlockMILP.dualOptSet`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_11980

open Optimization
open scoped Matrix

private lemma continuous_of_le_mul_norm {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (C : ℝ) (hf : ∀ u v, |f u - f v| ≤ C * ‖u - v‖) : Continuous f := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hy
  calc |f y - f x| ≤ C * ‖y - x‖ := hf y x
    _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hy hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma continuous_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous fun x : n → ℝ ↦ A *ᵥ x :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const : Continuous fun _ : n → ℝ ↦ A i j).mul (continuous_apply j)

private lemma continuous_dotProduct_const {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous fun x : n → ℝ ↦ c ⬝ᵥ x :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma mulVec_dotProduct_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) : y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-! ### 1. Norms, Balls, and Diameters -/

section NormsAndBalls
variable {ι : Type*} [Fintype ι]

/-- The $\ell_1$ norm $\sum_i |x_i|$ on finite-dimensional real coordinate spaces. -/
noncomputable def l1Norm (x : ι → ℝ) : ℝ := ∑ i, |x i|
lemma l1Norm_def (x : ι → ℝ) : l1Norm x = ∑ i, |x i| := rfl
@[simp] lemma l1Norm_zero : l1Norm (0 : ι → ℝ) = 0 := by simp [l1Norm_def]
@[simp] lemma l1Norm_neg (x : ι → ℝ) : l1Norm (-x) = l1Norm x := by simp [l1Norm_def]
lemma l1Norm_nonneg (x : ι → ℝ) : 0 ≤ l1Norm x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
lemma l1Norm_eq_zero {x : ι → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)]; simp [funext_iff]
lemma l1Norm_add_le (x y : ι → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
lemma l1Norm_sub_le (x y : ι → ℝ) : l1Norm (x - y) ≤ l1Norm x + l1Norm y := by
  simpa [sub_eq_add_neg] using l1Norm_add_le x (-y)
lemma l1Norm_sub_comm (x y : ι → ℝ) : l1Norm (x - y) = l1Norm (y - x) := by
  rw [← l1Norm_neg, neg_sub]
lemma l1Norm_smul (a : ℝ) (x : ι → ℝ) : l1Norm (a • x) = |a| * l1Norm x := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
lemma abs_l1Norm_sub_le (x y : ι → ℝ) : |l1Norm x - l1Norm y| ≤ l1Norm (x - y) :=
  abs_sub_le_iff.mpr
    ⟨by have h := l1Norm_add_le (x - y) y; rw [sub_add_cancel] at h; linarith,
     by have h := l1Norm_add_le (y - x) x; rw [sub_add_cancel, l1Norm_sub_comm] at h; linarith⟩
/-- Continuity of `l1Norm` on `ι → ℝ`. -/
theorem continuous_l1Norm : Continuous (l1Norm : (ι → ℝ) → ℝ) := by
  rw [show (l1Norm : (ι → ℝ) → ℝ) = fun x ↦ ∑ i : ι, |x i| from funext l1Norm_def]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).abs
/-- The ambient $\ell_\infty$ norm on `ι → ℝ` is bounded above by `l1Norm`. -/
theorem norm_le_l1Norm (x : ι → ℝ) : ‖x‖ ≤ l1Norm x :=
  (pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)).mpr fun i ↦ by
    rw [Real.norm_eq_abs, l1Norm_def]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
/-- The $\ell_1$ norm is bounded by `card ι` times the ambient $\ell_\infty$ norm. -/
theorem l1Norm_le_card_mul_norm (x : ι → ℝ) : l1Norm x ≤ (Fintype.card ι : ℝ) * ‖x‖ :=
  (Finset.sum_le_sum fun i _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i).trans_eq
    (by simp)
/-- The squared Euclidean norm $\sum_i x_i^2$ is at most `(l1Norm x)^2`. -/
theorem sum_sq_le_l1Norm_sq (x : ι → ℝ) : ∑ i, (x i) ^ 2 ≤ (l1Norm x) ^ 2 := by
  rw [l1Norm_def, sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq_abs (x i), sq]; exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)) (abs_nonneg _)
/-- Hölder inequality pairing the ambient $\ell_\infty$ norm and `l1Norm`. -/
theorem abs_dotProduct_le_norm_mul_l1Norm (u v : ι → ℝ) : |u ⬝ᵥ v| ≤ ‖u‖ * l1Norm v := by
  rw [l1Norm_def, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i) (abs_nonneg _)
/-- Symmetric Hölder inequality `|u ⬝ᵥ v| ≤ l1Norm u * ‖v‖`. -/
theorem abs_dotProduct_le_l1Norm_mul_norm (u v : ι → ℝ) : |u ⬝ᵥ v| ≤ l1Norm u * ‖v‖ := by
  rw [dotProduct_comm, mul_comm]; exact abs_dotProduct_le_norm_mul_l1Norm v u

/-- The induced $\ell_1$ operator norm $\max_j \sum_i |B_{i j}|$ of a real matrix `B`. -/
noncomputable def matrixL1OpNorm {m d : Type*} [Fintype m] [Fintype d] (B : Matrix m d ℝ) : ℝ :=
  ((Finset.univ.sup fun j : d ↦ ∑ i : m, ‖B i j‖₊ : NNReal) : ℝ)
lemma matrixL1OpNorm_def {m d : Type*} [Fintype m] [Fintype d] (B : Matrix m d ℝ) :
    matrixL1OpNorm B = ((Finset.univ.sup fun j : d ↦ ∑ i : m, ‖B i j‖₊ : NNReal) : ℝ) := rfl
lemma matrixL1OpNorm_nonneg {m d : Type*} [Fintype m] [Fintype d] (B : Matrix m d ℝ) :
    0 ≤ matrixL1OpNorm B := NNReal.coe_nonneg _
@[simp] lemma matrixL1OpNorm_zero {m d : Type*} [Fintype m] [Fintype d] :
    matrixL1OpNorm (0 : Matrix m d ℝ) = 0 := by simp [matrixL1OpNorm_def]
/-- Every column's $\ell_1$ norm is bounded above by `matrixL1OpNorm B`. -/
theorem col_l1Norm_le_matrixL1OpNorm {m d : Type*} [Fintype m] [Fintype d]
    (B : Matrix m d ℝ) (j : d) : l1Norm (fun i ↦ B i j) ≤ matrixL1OpNorm B := by
  rw [l1Norm_def, matrixL1OpNorm_def]
  have h : (∑ i : m, ‖B i j‖₊) ≤ Finset.univ.sup fun k : d ↦ ∑ i : m, ‖B i k‖₊ :=
    Finset.le_sup (f := fun k : d ↦ ∑ i : m, ‖B i k‖₊) (Finset.mem_univ j)
  simpa [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr h
/-- Operator norm bound `l1Norm (B *ᵥ z) ≤ matrixL1OpNorm B * l1Norm z`. -/
theorem l1Norm_mulVec_le {m d : Type*} [Fintype m] [Fintype d]
    (B : Matrix m d ℝ) (z : d → ℝ) : l1Norm (B *ᵥ z) ≤ matrixL1OpNorm B * l1Norm z := by
  rw [l1Norm_def, l1Norm_def]
  calc ∑ i : m, |(B *ᵥ z) i| ≤ ∑ i : m, ∑ j : d, |B i j * z j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : d, (∑ i : m, |B i j|) * |z j| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ j : d, matrixL1OpNorm B * |z j| := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (by simpa [l1Norm_def] using col_l1Norm_le_matrixL1OpNorm B j) (abs_nonneg _)
    _ = matrixL1OpNorm B * ∑ j : d, |z j| := (Finset.mul_sum _ _ _).symm

/-- Closed $\ell_1$ ball `{y | l1Norm (y - c) ≤ R}` centered at `c` with radius `R`. -/
noncomputable def closedL1Ball (c : ι → ℝ) (R : ℝ) : Set (ι → ℝ) := {y | l1Norm (y - c) ≤ R}
lemma closedL1Ball_def (c : ι → ℝ) (R : ℝ) : closedL1Ball c R = {y | l1Norm (y - c) ≤ R} := rfl
@[simp, grind =] lemma mem_closedL1Ball_iff {c y : ι → ℝ} {R : ℝ} :
    y ∈ closedL1Ball c R ↔ l1Norm (y - c) ≤ R := Iff.rfl
lemma mem_closedL1Ball_self (c : ι → ℝ) {R : ℝ} (hR : 0 ≤ R) : c ∈ closedL1Ball c R := by
  simpa using hR
lemma closedL1Ball_mono (c : ι → ℝ) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    closedL1Ball c R₁ ⊆ closedL1Ball c R₂ := fun _ hy ↦ hy.trans h
/-- Every closed $\ell_1$ ball is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_closedL1Ball (c : ι → ℝ) (R : ℝ) : IsClosed (closedL1Ball c R) :=
  isClosed_le (continuous_l1Norm.comp (continuous_id.sub continuous_const)) continuous_const
/-- Every closed $\ell_1$ ball is compact in `ι → ℝ`. -/
theorem isCompact_closedL1Ball (c : ι → ℝ) (R : ℝ) : IsCompact (closedL1Ball c R) :=
  (isCompact_closedBall c R).of_isClosed_subset (isClosed_closedL1Ball c R) fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_le_l1Norm (y - c)).trans hy
/-- Scaled-translation identity relating `closedL1Ball` to `TauCeti.l1Ball` for `0 ≤ R`. -/
theorem closedL1Ball_eq_vadd_smul_l1Ball {c : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) :
    closedL1Ball c R = (fun u ↦ c + R • u) '' TauCeti.l1Ball ι := by
  ext y; simp only [mem_closedL1Ball_iff, Set.mem_image, TauCeti.mem_l1Ball]; constructor
  · intro hy; rcases hR.eq_or_lt with rfl | hRpos
    · exact ⟨0, by simp, by
        simp [sub_eq_zero.mp (l1Norm_eq_zero.mp (le_antisymm hy (l1Norm_nonneg _)))]⟩
    · refine ⟨R⁻¹ • (y - c), ?_, by rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul,
        add_sub_cancel]⟩
      have hsmul := l1Norm_smul R⁻¹ (y - c)
      rw [l1Norm_def, abs_of_nonneg (inv_nonneg.mpr hRpos.le)] at hsmul; rw [hsmul]
      exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hRpos.le)).trans_eq
        (inv_mul_cancel₀ hRpos.ne')
  · rintro ⟨u, hu, rfl⟩; rw [← l1Norm_def] at hu
    rw [add_sub_cancel_left, l1Norm_smul, abs_of_nonneg hR]; exact mul_le_of_le_one_right hR hu

/-- The $\ell_\infty$ diameter `D_\infty(S) = \sup \{\|x - y\|_\infty : x, y \in S\}` of `S`. -/
noncomputable def diamLinfty (S : Set (ι → ℝ)) : ℝ :=
  sSup ((fun p : (ι → ℝ) × (ι → ℝ) ↦ ‖p.1 - p.2‖) '' (S ×ˢ S))
lemma diamLinfty_def (S : Set (ι → ℝ)) :
    diamLinfty S = sSup ((fun p : (ι → ℝ) × (ι → ℝ) ↦ ‖p.1 - p.2‖) '' (S ×ˢ S)) := rfl
lemma diamLinfty_nonneg (S : Set (ι → ℝ)) : 0 ≤ diamLinfty S :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
/-- Any two points of a bounded set `S` satisfy `‖x - y‖ ≤ diamLinfty S`. -/
theorem norm_sub_le_diamLinfty {S : Set (ι → ℝ)} (hS : Bornology.IsBounded S)
    {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∈ S) : ‖x - y‖ ≤ diamLinfty S := by
  rw [diamLinfty_def]; obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hS
  exact le_csSup ⟨C, fun _ ⟨p, hp, hpeq⟩ ↦
    hpeq ▸ by dsimp only; rw [← dist_eq_norm]; exact hC hp.1 hp.2⟩ ⟨(x, y), ⟨hx, hy⟩, rfl⟩
/-- Pairing bound `c ⬝ᵥ (x - y) ≤ l1Norm c * diamLinfty S` for `x, y` in a bounded set `S`. -/
theorem dotProduct_sub_le_l1Norm_mul_diamLinfty {S : Set (ι → ℝ)} (hS : Bornology.IsBounded S)
    (c : ι → ℝ) {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    c ⬝ᵥ (x - y) ≤ l1Norm c * diamLinfty S :=
  (le_abs_self _).trans <| (abs_dotProduct_le_l1Norm_mul_norm c (x - y)).trans <|
    mul_le_mul_of_nonneg_left (norm_sub_le_diamLinfty hS hx hy) (l1Norm_nonneg c)

end NormsAndBalls

/-! ### 2. Two-Block MILP, MIL-Representability, and Standing Assumptions -/

section TwoBlockMILPDefs

/-- Generic two-block mixed-integer linear program (MILP) with rational objective and coupling
data and constrained block sets `X ⊆ ℝⁿ` and `Z ⊆ ℝᵈ`. -/
@[ext] structure TwoBlockMILP (m n d : ℕ) where
  /-- Rational objective vector for the `x` block. -/
  c : Fin n → ℚ
  /-- Rational objective vector for the `z` block. -/
  g : Fin d → ℚ
  /-- Rational coupling matrix for the `x` block. -/
  A : Matrix (Fin m) (Fin n) ℚ
  /-- Rational coupling matrix for the `z` block. -/
  B : Matrix (Fin m) (Fin d) ℚ
  /-- Constraint set for the `x` block. -/
  X : Set (Fin n → ℝ)
  /-- Constraint set for the `z` block. -/
  Z : Set (Fin d → ℝ)

namespace TwoBlockMILP
section RealCast
variable {m n d : ℕ} (P : TwoBlockMILP m n d)
/-- Real-valued cast of the coupling matrix `P.A`. -/
noncomputable def aReal : Matrix (Fin m) (Fin n) ℝ := P.A.map (Rat.cast : ℚ → ℝ)
lemma aReal_def : P.aReal = P.A.map (Rat.cast : ℚ → ℝ) := rfl
@[simp, grind =] lemma aReal_apply (i : Fin m) (j : Fin n) : P.aReal i j = (P.A i j : ℝ) := rfl
/-- Real-valued cast of the coupling matrix `P.B`. -/
noncomputable def bReal : Matrix (Fin m) (Fin d) ℝ := P.B.map (Rat.cast : ℚ → ℝ)
lemma bReal_def : P.bReal = P.B.map (Rat.cast : ℚ → ℝ) := rfl
@[simp, grind =] lemma bReal_apply (i : Fin m) (j : Fin d) : P.bReal i j = (P.B i j : ℝ) := rfl
/-- Real-valued cast of the objective vector `P.c`. -/
noncomputable def cReal : Fin n → ℝ := fun j ↦ (P.c j : ℝ)
lemma cReal_def : P.cReal = fun j ↦ (P.c j : ℝ) := rfl
@[simp, grind =] lemma cReal_apply (j : Fin n) : P.cReal j = (P.c j : ℝ) := rfl
/-- Real-valued cast of the objective vector `P.g`. -/
noncomputable def gReal : Fin d → ℝ := fun j ↦ (P.g j : ℝ)
lemma gReal_def : P.gReal = fun j ↦ (P.g j : ℝ) := rfl
@[simp, grind =] lemma gReal_apply (j : Fin d) : P.gReal j = (P.g j : ℝ) := rfl
/-- Coupling residual `P.aReal *ᵥ x + P.bReal *ᵥ z`. -/
noncomputable def residual (x : Fin n → ℝ) (z : Fin d → ℝ) : Fin m → ℝ :=
  P.aReal *ᵥ x + P.bReal *ᵥ z
lemma residual_def (x : Fin n → ℝ) (z : Fin d → ℝ) :
    P.residual x z = P.aReal *ᵥ x + P.bReal *ᵥ z := rfl
@[simp, grind =] lemma residual_apply (x : Fin n → ℝ) (z : Fin d → ℝ) (i : Fin m) :
    P.residual x z i = (P.aReal *ᵥ x) i + (P.bReal *ᵥ z) i := rfl
/-- Linear objective `P.cReal ⬝ᵥ x + P.gReal ⬝ᵥ z`. -/
noncomputable def obj (x : Fin n → ℝ) (z : Fin d → ℝ) : ℝ := P.cReal ⬝ᵥ x + P.gReal ⬝ᵥ z
lemma obj_def (x : Fin n → ℝ) (z : Fin d → ℝ) : P.obj x z = P.cReal ⬝ᵥ x + P.gReal ⬝ᵥ z := rfl
@[simp, grind =] lemma obj_apply (x : Fin n → ℝ) (z : Fin d → ℝ) :
    P.obj x z = P.cReal ⬝ᵥ x + P.gReal ⬝ᵥ z := rfl
private lemma continuous_residual :
    Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.residual p.1 p.2 := by
  simp only [residual_def]; exact ((continuous_mulVec P.aReal).comp continuous_fst).add
    ((continuous_mulVec P.bReal).comp continuous_snd)
private lemma continuous_obj :
    Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.obj p.1 p.2 := by
  simp only [obj_def]; exact ((continuous_dotProduct_const P.cReal).comp continuous_fst).add
    ((continuous_dotProduct_const P.gReal).comp continuous_snd)
end RealCast
end TwoBlockMILP

/-- Trailing coordinate indices `{j : Fin n | n₁ ≤ j.val}` constrained to be integral. -/
def trailingCoords (n n₁ : ℕ) : Set (Fin n) := {j | n₁ ≤ j.val}
lemma trailingCoords_def (n n₁ : ℕ) : trailingCoords n n₁ = {j : Fin n | n₁ ≤ j.val} := rfl
@[simp, grind =] lemma mem_trailingCoords_iff {n n₁ : ℕ} {j : Fin n} :
    j ∈ trailingCoords n n₁ ↔ n₁ ≤ j.val := Iff.rfl

/-- Mixed-integer linear constraint set `{x ≥ 0 | x ∈ mixedIntPoints I ∧ E x = f}`. -/
def milConstraintSet {k n : ℕ} (E : Matrix (Fin k) (Fin n) ℚ) (f : Fin k → ℚ)
    (I : Set (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ x ∈ mixedIntPoints I ∧ E.map (Rat.cast : ℚ → ℝ) *ᵥ x = fun i ↦ (f i : ℝ)}
lemma milConstraintSet_def {k n : ℕ} (E : Matrix (Fin k) (Fin n) ℚ) (f : Fin k → ℚ)
    (I : Set (Fin n)) : milConstraintSet E f I = {x | (∀ j, 0 ≤ x j) ∧
      x ∈ mixedIntPoints I ∧ E.map (Rat.cast : ℚ → ℝ) *ᵥ x = fun i ↦ (f i : ℝ)} := rfl
@[simp, grind =] lemma mem_milConstraintSet_iff {k n : ℕ} {E : Matrix (Fin k) (Fin n) ℚ}
    {f : Fin k → ℚ} {I : Set (Fin n)} {x : Fin n → ℝ} : x ∈ milConstraintSet E f I ↔
      (∀ j, 0 ≤ x j) ∧ x ∈ mixedIntPoints I ∧
        E.map (Rat.cast : ℚ → ℝ) *ᵥ x = fun i ↦ (f i : ℝ) := Iff.rfl
/-- Every `milConstraintSet` is closed in `Fin n → ℝ`. -/
theorem isClosed_milConstraintSet {k n : ℕ} (E : Matrix (Fin k) (Fin n) ℚ) (f : Fin k → ℚ)
    (I : Set (Fin n)) : IsClosed (milConstraintSet E f I) := by
  rw [show milConstraintSet E f I = (⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j}) ∩
      mixedIntPoints I ∩ {x : Fin n → ℝ | E.map (Rat.cast : ℚ → ℝ) *ᵥ x = fun i ↦ (f i : ℝ)} from
    Set.ext fun x ↦ by simp [mem_milConstraintSet_iff, and_assoc]]
  exact ((isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
    (PaperLib.Optimization.isClosed_mixedIntPoints I)).inter
    (isClosed_eq (continuous_mulVec (E.map (Rat.cast : ℚ → ℝ))) continuous_const)

/-- Mixed-integer linear representability: `S ⊆ ℝⁿ` has the form
`{x ∈ ℝ₊^{n₁} × ℤ₊^{n - n₁} | E x = f}` for rational data `(E, f)` and `n₁ ≤ n`. -/
def IsMILRepresentable {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (n₁ k : ℕ) (E : Matrix (Fin k) (Fin n) ℚ) (f : Fin k → ℚ),
    n₁ ≤ n ∧ S = milConstraintSet E f (trailingCoords n n₁)
lemma isMILRepresentable_def {n : ℕ} (S : Set (Fin n → ℝ)) : IsMILRepresentable S =
    (∃ (n₁ k : ℕ) (E : Matrix (Fin k) (Fin n) ℚ) (f : Fin k → ℚ),
      n₁ ≤ n ∧ S = milConstraintSet E f (trailingCoords n n₁)) := rfl
@[simp, grind =] lemma isMILRepresentable_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsMILRepresentable S ↔ ∃ (n₁ k : ℕ) (E : Matrix (Fin k) (Fin n) ℚ) (f : Fin k → ℚ),
      n₁ ≤ n ∧ S = milConstraintSet E f (trailingCoords n n₁) := Iff.rfl
/-- Every MIL-representable set is closed. -/
theorem IsMILRepresentable.isClosed {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsMILRepresentable S) :
    IsClosed S := by rcases hS with ⟨_, _, E, f, _, rfl⟩; exact isClosed_milConstraintSet E f _

namespace TwoBlockMILP
section SolutionDefs
variable {m n d : ℕ} {P : TwoBlockMILP m n d} {x x' : Fin n → ℝ} {z z' : Fin d → ℝ} {eps : ℝ}
/-- Primal feasible set `{(x, z) ∈ X × Z | A x + B z = 0}` of a two-block MILP. -/
def CouplingFeasible (P : TwoBlockMILP m n d) : Set ((Fin n → ℝ) × (Fin d → ℝ)) :=
  {p | p.1 ∈ P.X ∧ p.2 ∈ P.Z ∧ P.residual p.1 p.2 = 0}
lemma couplingFeasible_def (P : TwoBlockMILP m n d) :
    P.CouplingFeasible = {p | p.1 ∈ P.X ∧ p.2 ∈ P.Z ∧ P.residual p.1 p.2 = 0} := rfl
@[simp, grind =] lemma mem_couplingFeasible_iff :
    (x, z) ∈ P.CouplingFeasible ↔ x ∈ P.X ∧ z ∈ P.Z ∧ P.residual x z = 0 := Iff.rfl
/-- Primal optimal objective value `p^*` of a two-block MILP. -/
noncomputable def optVal (P : TwoBlockMILP m n d) : ℝ :=
  sInf ((fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.obj p.1 p.2) '' P.CouplingFeasible)
lemma optVal_def (P : TwoBlockMILP m n d) : P.optVal =
    sInf ((fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.obj p.1 p.2) '' P.CouplingFeasible) := rfl
/-- Primal global optimality predicate for `(x, z)` in `P.CouplingFeasible`. -/
def IsPrimalOptimal (P : TwoBlockMILP m n d) (x : Fin n → ℝ) (z : Fin d → ℝ) : Prop :=
  (x, z) ∈ P.CouplingFeasible ∧ ∀ x' z', (x', z') ∈ P.CouplingFeasible → P.obj x z ≤ P.obj x' z'
lemma isPrimalOptimal_def (P : TwoBlockMILP m n d) (x : Fin n → ℝ) (z : Fin d → ℝ) :
    P.IsPrimalOptimal x z = ((x, z) ∈ P.CouplingFeasible ∧
      ∀ x' z', (x', z') ∈ P.CouplingFeasible → P.obj x z ≤ P.obj x' z') := rfl
@[simp, grind =] lemma isPrimalOptimal_iff : P.IsPrimalOptimal x z ↔ (x, z) ∈ P.CouplingFeasible ∧
    ∀ x' z', (x', z') ∈ P.CouplingFeasible → P.obj x z ≤ P.obj x' z' := Iff.rfl
lemma IsPrimalOptimal.feasible (h : P.IsPrimalOptimal x z) : (x, z) ∈ P.CouplingFeasible := h.1
lemma IsPrimalOptimal.mem_X (h : P.IsPrimalOptimal x z) : x ∈ P.X := h.1.1
lemma IsPrimalOptimal.mem_Z (h : P.IsPrimalOptimal x z) : z ∈ P.Z := h.1.2.1
lemma IsPrimalOptimal.residual_eq (h : P.IsPrimalOptimal x z) : P.residual x z = 0 := h.1.2.2
lemma IsPrimalOptimal.le_of_feasible (h : P.IsPrimalOptimal x z)
    (hf : (x', z') ∈ P.CouplingFeasible) : P.obj x z ≤ P.obj x' z' := h.2 x' z' hf
/-- Set of primal optimal pairs `(x, z)` of `P`. -/
def primalArgmin (P : TwoBlockMILP m n d) : Set ((Fin n → ℝ) × (Fin d → ℝ)) :=
  {p | P.IsPrimalOptimal p.1 p.2}
lemma primalArgmin_def (P : TwoBlockMILP m n d) :
    P.primalArgmin = {p | P.IsPrimalOptimal p.1 p.2} := rfl
@[simp, grind =] lemma mem_primalArgmin_iff :
    (x, z) ∈ P.primalArgmin ↔ P.IsPrimalOptimal x z := Iff.rfl
/-- Approximate $\varepsilon$-solution `(x, z) ∈ X × Z`. -/
noncomputable def IsEpsSolution (P : TwoBlockMILP m n d) (x : Fin n → ℝ) (z : Fin d → ℝ)
    (eps : ℝ) : Prop :=
  x ∈ P.X ∧ z ∈ P.Z ∧ P.obj x z ≤ P.optVal + eps ∧ l1Norm (P.residual x z) ≤ eps
lemma isEpsSolution_def (P : TwoBlockMILP m n d) (x : Fin n → ℝ) (z : Fin d → ℝ) (eps : ℝ) :
    P.IsEpsSolution x z eps = (x ∈ P.X ∧ z ∈ P.Z ∧ P.obj x z ≤ P.optVal + eps ∧
      l1Norm (P.residual x z) ≤ eps) := rfl
@[simp, grind =] lemma isEpsSolution_iff : P.IsEpsSolution x z eps ↔
    x ∈ P.X ∧ z ∈ P.Z ∧ P.obj x z ≤ P.optVal + eps ∧ l1Norm (P.residual x z) ≤ eps := Iff.rfl
lemma IsEpsSolution.mem_X (h : P.IsEpsSolution x z eps) : x ∈ P.X := h.1
lemma IsEpsSolution.mem_Z (h : P.IsEpsSolution x z eps) : z ∈ P.Z := h.2.1
lemma IsEpsSolution.obj_le (h : P.IsEpsSolution x z eps) : P.obj x z ≤ P.optVal + eps := h.2.2.1
lemma IsEpsSolution.residual_le (h : P.IsEpsSolution x z eps) :
    l1Norm (P.residual x z) ≤ eps := h.2.2.2
/-- Extended-real optimal value perturbation function `p(u)` taking values in `EReal`. -/
noncomputable def pPerturbEReal (P : TwoBlockMILP m n d) (u : Fin m → ℝ) : EReal :=
  ⨅ p ∈ {p : (Fin n → ℝ) × (Fin d → ℝ) | p.1 ∈ P.X ∧ p.2 ∈ P.Z ∧ P.residual p.1 p.2 + u = 0},
    (P.obj p.1 p.2 : EReal)
lemma pPerturbEReal_def (P : TwoBlockMILP m n d) (u : Fin m → ℝ) : P.pPerturbEReal u =
    ⨅ p ∈ {p : (Fin n → ℝ) × (Fin d → ℝ) | p.1 ∈ P.X ∧ p.2 ∈ P.Z ∧ P.residual p.1 p.2 + u = 0},
      (P.obj p.1 p.2 : EReal) := rfl
/-- Universal lower-bound characterization of `TwoBlockMILP.pPerturbEReal`. -/
theorem le_pPerturbEReal_iff (P : TwoBlockMILP m n d) (u : Fin m → ℝ) (a : EReal) :
    a ≤ P.pPerturbEReal u ↔
      ∀ x ∈ P.X, ∀ z ∈ P.Z, P.residual x z + u = 0 → a ≤ (P.obj x z : EReal) := by
  rw [pPerturbEReal_def]; simp only [le_iInf_iff, Set.mem_ofPred_eq, Prod.forall, and_imp]
  exact ⟨fun h x hx z hz hr ↦ h x z hx hz hr, fun h x z hx hz hr ↦ h x hx z hz hr⟩
end SolutionDefs

/-- Standing assumption bundle: feasibility, compactness, and MIL-representability. -/
structure IsAssumption21 {m n d : ℕ} (P : TwoBlockMILP m n d) : Prop where
  /-- The coupled MILP has at least one feasible point. -/
  feasible : P.CouplingFeasible.Nonempty
  /-- The `x`-block constraint set is compact. -/
  compact_X : IsCompact P.X
  /-- The `z`-block constraint set is compact. -/
  compact_Z : IsCompact P.Z
  /-- The `x`-block constraint set is mixed-integer linear representable. -/
  mil_X : IsMILRepresentable P.X
  /-- The `z`-block constraint set is mixed-integer linear representable. -/
  mil_Z : IsMILRepresentable P.Z

lemma isAssumption21_iff {m n d : ℕ} {P : TwoBlockMILP m n d} : P.IsAssumption21 ↔
    P.CouplingFeasible.Nonempty ∧ IsCompact P.X ∧ IsCompact P.Z ∧
      IsMILRepresentable P.X ∧ IsMILRepresentable P.Z :=
  ⟨fun h ↦ ⟨h.feasible, h.compact_X, h.compact_Z, h.mil_X, h.mil_Z⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

section Assumption21Consequences
variable {m n d : ℕ} (P : TwoBlockMILP m n d)
lemma nonempty_X (hA : P.IsAssumption21) : P.X.Nonempty := let ⟨p, hp⟩ := hA.feasible; ⟨p.1, hp.1⟩
lemma nonempty_Z (hA : P.IsAssumption21) : P.Z.Nonempty := let ⟨p, hp⟩ := hA.feasible; ⟨p.2, hp.2.1⟩
lemma isClosed_X (hA : P.IsAssumption21) : IsClosed P.X := hA.compact_X.isClosed
lemma isClosed_Z (hA : P.IsAssumption21) : IsClosed P.Z := hA.compact_Z.isClosed
/-- Under the standing assumption, `P.CouplingFeasible` is compact. -/
theorem isCompact_couplingFeasible (hA : P.IsAssumption21) : IsCompact P.CouplingFeasible := by
  rw [show P.CouplingFeasible = (P.X ×ˢ P.Z) ∩
      {p : (Fin n → ℝ) × (Fin d → ℝ) | P.residual p.1 p.2 = 0} from
    Set.ext fun ⟨x, z⟩ ↦ by simp [and_assoc]]
  exact (hA.compact_X.prod hA.compact_Z).inter_right
    (isClosed_eq P.continuous_residual continuous_const)
/-- Under the standing assumption, `P.obj '' P.CouplingFeasible` is bounded below. -/
theorem bddBelow_obj_couplingFeasible (hA : P.IsAssumption21) :
    BddBelow ((fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.obj p.1 p.2) '' P.CouplingFeasible) :=
  (P.isCompact_couplingFeasible hA).bddBelow_image P.continuous_obj.continuousOn
/-- Under the standing assumption, the two-block MILP attains its primal optimal value. -/
theorem exists_isPrimalOptimal (hA : P.IsAssumption21) : ∃ x z, P.IsPrimalOptimal x z :=
  let ⟨⟨x, z⟩, hxz, hmin⟩ :=
    (P.isCompact_couplingFeasible hA).exists_isMinOn hA.feasible P.continuous_obj.continuousOn
  ⟨x, z, hxz, fun _ _ hf ↦ hmin hf⟩
/-- Under the standing assumption, `P.optVal ≤ P.obj x z` for every feasible pair `(x, z)`. -/
theorem optVal_le_of_feasible (hA : P.IsAssumption21) {x : Fin n → ℝ} {z : Fin d → ℝ}
    (hf : (x, z) ∈ P.CouplingFeasible) : P.optVal ≤ P.obj x z :=
  csInf_le (P.bddBelow_obj_couplingFeasible hA) ⟨(x, z), hf, rfl⟩
/-- Under the standing assumption, any uniform lower bound bounds `P.optVal` from below. -/
theorem le_optVal_of_forall (hA : P.IsAssumption21) {a : ℝ}
    (ha : ∀ x z, (x, z) ∈ P.CouplingFeasible → a ≤ P.obj x z) : a ≤ P.optVal :=
  le_csInf (hA.feasible.image _) fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ ha p.1 p.2 hp
/-- Under the standing assumption, `(x, z)` is primal optimal iff feasible with `obj = optVal`. -/
theorem isPrimalOptimal_iff_obj_eq_optVal (hA : P.IsAssumption21) {x : Fin n → ℝ}
    {z : Fin d → ℝ} : P.IsPrimalOptimal x z ↔ (x, z) ∈ P.CouplingFeasible ∧ P.obj x z = P.optVal :=
  ⟨fun h ↦ ⟨h.feasible, le_antisymm (P.le_optVal_of_forall hA fun _ _ hf ↦ h.le_of_feasible hf)
      (P.optVal_le_of_feasible hA h.feasible)⟩,
   fun ⟨hf, heq⟩ ↦ ⟨hf, fun _ _ hf' ↦ heq ▸ P.optVal_le_of_feasible hA hf'⟩⟩
lemma isEpsSolution_mono {x : Fin n → ℝ} {z : Fin d → ℝ} {eps₁ eps₂ : ℝ} (hle : eps₁ ≤ eps₂)
    (h : P.IsEpsSolution x z eps₁) : P.IsEpsSolution x z eps₂ :=
  ⟨h.mem_X, h.mem_Z, h.obj_le.trans (by linarith), h.residual_le.trans hle⟩
/-- Under the standing assumption, primal optimality coincides with `0`-approximate optimality. -/
theorem isPrimalOptimal_iff_isEpsSolution_zero (hA : P.IsAssumption21) {x : Fin n → ℝ}
    {z : Fin d → ℝ} : P.IsPrimalOptimal x z ↔ P.IsEpsSolution x z 0 := by
  rw [P.isPrimalOptimal_iff_obj_eq_optVal hA, isEpsSolution_iff, mem_couplingFeasible_iff]
  refine ⟨fun ⟨⟨hx, hz, hres⟩, hobj⟩ ↦ ⟨hx, hz, by linarith, by simp [hres]⟩, ?_⟩
  rintro ⟨hx, hz, hobj, hres⟩
  have hres0 : P.residual x z = 0 :=
    l1Norm_eq_zero.mp (le_antisymm (by simpa using hres) (l1Norm_nonneg _))
  exact ⟨⟨hx, hz, hres0⟩, le_antisymm (by simpa using hobj)
    (P.optVal_le_of_feasible hA ⟨hx, hz, hres0⟩)⟩
end Assumption21Consequences
end TwoBlockMILP
end TwoBlockMILPDefs

/-! ### 3. Augmented Lagrangian, Dual, Value Functions, Exact Penalization, and Cuts -/

section ALAndCuts
namespace TwoBlockMILP
section ALDefs
variable {m n d : ℕ} (P : TwoBlockMILP m n d)

/-- The $\ell_1$ augmented Lagrangian function `L(x, z, lam, rho)`. -/
noncomputable def alFun (x : Fin n → ℝ) (z : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) : ℝ :=
  P.obj x z + lam ⬝ᵥ P.residual x z + rho * l1Norm (P.residual x z)
lemma alFun_def (x : Fin n → ℝ) (z : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) :
    P.alFun x z lam rho = P.obj x z + lam ⬝ᵥ P.residual x z + rho * l1Norm (P.residual x z) := rfl
lemma alFun_apply (x : Fin n → ℝ) (z : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) :
    P.alFun x z lam rho = P.obj x z + lam ⬝ᵥ P.residual x z + rho * l1Norm (P.residual x z) := rfl
private lemma continuous_alFun_primal (lam : Fin m → ℝ) (rho : ℝ) :
    Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.alFun p.1 p.2 lam rho := by
  simp only [alFun_def]
  exact (P.continuous_obj.add ((continuous_dotProduct_const lam).comp P.continuous_residual)).add
    (continuous_const.mul (continuous_l1Norm.comp P.continuous_residual))
/-- The augmented Lagrangian dual function `d(lam, rho) = inf_{x ∈ X, z ∈ Z} L(x, z, lam, rho)`. -/
noncomputable def alDualFun (lam : Fin m → ℝ) (rho : ℝ) : ℝ :=
  sInf ((fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.alFun p.1 p.2 lam rho) '' (P.X ×ˢ P.Z))
lemma alDualFun_def (lam : Fin m → ℝ) (rho : ℝ) : P.alDualFun lam rho =
    sInf ((fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.alFun p.1 p.2 lam rho) '' (P.X ×ˢ P.Z)) := rfl
/-- The augmented Lagrangian dual optimal value `sup_{lam, rho > 0} d(lam, rho)`. -/
noncomputable def alDualOptVal : ℝ :=
  sSup {v | ∃ lam : Fin m → ℝ, ∃ rho : ℝ, 0 < rho ∧ v = P.alDualFun lam rho}
lemma alDualOptVal_def : P.alDualOptVal =
    sSup {v | ∃ lam : Fin m → ℝ, ∃ rho : ℝ, 0 < rho ∧ v = P.alDualFun lam rho} := rfl
/-- Primal minimizers of the augmented Lagrangian relaxation at `(lam, rho)`. -/
def alArgmin (lam : Fin m → ℝ) (rho : ℝ) : Set ((Fin n → ℝ) × (Fin d → ℝ)) :=
  {p | p.1 ∈ P.X ∧ p.2 ∈ P.Z ∧
    ∀ x' ∈ P.X, ∀ z' ∈ P.Z, P.alFun p.1 p.2 lam rho ≤ P.alFun x' z' lam rho}
lemma alArgmin_def (lam : Fin m → ℝ) (rho : ℝ) : P.alArgmin lam rho =
    {p | p.1 ∈ P.X ∧ p.2 ∈ P.Z ∧
      ∀ x' ∈ P.X, ∀ z' ∈ P.Z, P.alFun p.1 p.2 lam rho ≤ P.alFun x' z' lam rho} := rfl
@[simp, grind =] lemma mem_alArgmin_iff {P : TwoBlockMILP m n d} {lam : Fin m → ℝ} {rho : ℝ}
    {x : Fin n → ℝ} {z : Fin d → ℝ} : (x, z) ∈ P.alArgmin lam rho ↔ x ∈ P.X ∧ z ∈ P.Z ∧
      ∀ x' ∈ P.X, ∀ z' ∈ P.Z, P.alFun x z lam rho ≤ P.alFun x' z' lam rho := Iff.rfl
/-- Set of augmented Lagrangian dual maximizers `D^* = argmax_{lam, rho ≥ 0} d(lam, rho)`. -/
def dualOptSet : Set ((Fin m → ℝ) × ℝ) := {w : (Fin m → ℝ) × ℝ |
  0 ≤ w.2 ∧ ∀ lam' : Fin m → ℝ, ∀ rho' : ℝ, 0 ≤ rho' → P.alDualFun lam' rho' ≤ P.alDualFun w.1 w.2}
lemma dualOptSet_def : P.dualOptSet = {w : (Fin m → ℝ) × ℝ | 0 ≤ w.2 ∧
    ∀ lam' : Fin m → ℝ, ∀ rho' : ℝ, 0 ≤ rho' → P.alDualFun lam' rho' ≤ P.alDualFun w.1 w.2} := rfl
@[simp, grind =] lemma mem_dualOptSet_iff {P : TwoBlockMILP m n d} {w : (Fin m → ℝ) × ℝ} :
    w ∈ P.dualOptSet ↔ 0 ≤ w.2 ∧ ∀ lam' : Fin m → ℝ, ∀ rho' : ℝ, 0 ≤ rho' →
      P.alDualFun lam' rho' ≤ P.alDualFun w.1 w.2 := Iff.rfl
/-- Exact penalization predicate for `(lam, rho)`: primal and AL argmins coincide. -/
def PairSupportsExactPenalization (lam : Fin m → ℝ) (rho : ℝ) : Prop :=
  P.primalArgmin = P.alArgmin lam rho
lemma pairSupportsExactPenalization_def (lam : Fin m → ℝ) (rho : ℝ) :
    P.PairSupportsExactPenalization lam rho = (P.primalArgmin = P.alArgmin lam rho) := rfl
@[simp, grind =] lemma pairSupportsExactPenalization_iff {P : TwoBlockMILP m n d}
    {lam : Fin m → ℝ} {rho : ℝ} :
    P.PairSupportsExactPenalization lam rho ↔ P.primalArgmin = P.alArgmin lam rho := Iff.rfl
/-- Exact penalization support predicate for `lam`. -/
def SupportsExactPenalization (lam : Fin m → ℝ) : Prop :=
  ∃ rho₀ > 0, ∀ rho ≥ rho₀, P.PairSupportsExactPenalization lam rho
lemma supportsExactPenalization_def (lam : Fin m → ℝ) : P.SupportsExactPenalization lam =
    (∃ rho₀ > 0, ∀ rho ≥ rho₀, P.PairSupportsExactPenalization lam rho) := rfl
@[simp, grind =] lemma supportsExactPenalization_iff {P : TwoBlockMILP m n d} {lam : Fin m → ℝ} :
    P.SupportsExactPenalization lam ↔
      ∃ rho₀ > 0, ∀ rho ≥ rho₀, P.PairSupportsExactPenalization lam rho := Iff.rfl
/-- Second-stage value function `R(z; lam, rho) = inf_{x ∈ X} ⟨c + Aᵀ lam, x⟩ + rho ‖Ax + Bz‖₁`. -/
noncomputable def valueFun (z : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) : ℝ :=
  sInf ((fun x ↦ (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x +
    rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) '' P.X)
lemma valueFun_def (z : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) : P.valueFun z lam rho =
    sInf ((fun x ↦ (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x +
      rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) '' P.X) := rfl
/-- Penalty value function `R_rho(z) = R(z; 0, rho)`. -/
noncomputable def penaltyValueFun (rho : ℝ) (z : Fin d → ℝ) : ℝ := P.valueFun z 0 rho
lemma penaltyValueFun_def (rho : ℝ) (z : Fin d → ℝ) :
    P.penaltyValueFun rho z = P.valueFun z 0 rho := rfl
@[simp, grind =] lemma penaltyValueFun_apply (rho : ℝ) (z : Fin d → ℝ) :
    P.penaltyValueFun rho z = P.valueFun z 0 rho := rfl
/-- Augmented Lagrangian relaxation value function
`P(z, mu, beta) = inf_{x ∈ X} cᵀ x + ⟨mu, Ax + Bz⟩ + beta ‖Ax + Bz‖₁`. -/
noncomputable def alRelaxFun (z : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) : ℝ :=
  sInf ((fun x ↦ P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
    beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) '' P.X)
lemma alRelaxFun_def (z : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) : P.alRelaxFun z mu beta =
    sInf ((fun x ↦ P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
      beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) '' P.X) := rfl
/-- Augmented Lagrangian cut minorant at `zBar` parameterized by `(mu, beta)`. -/
noncomputable def alCut (zBar : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) (z : Fin d → ℝ) : ℝ :=
  P.alRelaxFun zBar mu beta + mu ⬝ᵥ (P.bReal *ᵥ (z - zBar)) -
    beta * l1Norm (P.bReal *ᵥ (z - zBar))
lemma alCut_def (zBar : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) (z : Fin d → ℝ) :
    P.alCut zBar mu beta z = P.alRelaxFun zBar mu beta + mu ⬝ᵥ (P.bReal *ᵥ (z - zBar)) -
      beta * l1Norm (P.bReal *ᵥ (z - zBar)) := rfl
lemma alCut_apply (zBar : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) (z : Fin d → ℝ) :
    P.alCut zBar mu beta z = P.alRelaxFun zBar mu beta + mu ⬝ᵥ (P.bReal *ᵥ (z - zBar)) -
      beta * l1Norm (P.bReal *ᵥ (z - zBar)) := rfl
end ALDefs
end TwoBlockMILP

/-- Dual feasible region `Λ(rho) = {(mu, beta) | 0 ≤ beta ∧ beta + ‖mu‖_∞ ≤ rho}`. -/
def dualConstraintSet (m : ℕ) (rho : ℝ) : Set ((Fin m → ℝ) × ℝ) :=
  {w | 0 ≤ w.2 ∧ w.2 + ‖w.1‖ ≤ rho}
lemma dualConstraintSet_def (m : ℕ) (rho : ℝ) :
    dualConstraintSet m rho = {w : (Fin m → ℝ) × ℝ | 0 ≤ w.2 ∧ w.2 + ‖w.1‖ ≤ rho} := rfl
@[simp, grind =] lemma mem_dualConstraintSet_iff {m : ℕ} {rho : ℝ} {w : (Fin m → ℝ) × ℝ} :
    w ∈ dualConstraintSet m rho ↔ 0 ≤ w.2 ∧ w.2 + ‖w.1‖ ≤ rho := Iff.rfl

section ReverseNormCuts
variable {d : ℕ} (Q : (Fin d → ℝ) → ℝ) (K : ℝ)
/-- Reverse norm cut `r(z; zBar) = Q zBar - K * l1Norm (z - zBar)`. -/
noncomputable def reverseNormCut (zBar z : Fin d → ℝ) : ℝ := Q zBar - K * l1Norm (z - zBar)
lemma reverseNormCut_def (zBar z : Fin d → ℝ) :
    reverseNormCut Q K zBar z = Q zBar - K * l1Norm (z - zBar) := rfl
lemma reverseNormCut_apply (zBar z : Fin d → ℝ) :
    reverseNormCut Q K zBar z = Q zBar - K * l1Norm (z - zBar) := rfl
/-- Continuity of `z ↦ reverseNormCut Q K zBar z`. -/
theorem continuous_reverseNormCut (zBar : Fin d → ℝ) : Continuous (reverseNormCut Q K zBar) := by
  rw [show reverseNormCut Q K zBar = fun z ↦ Q zBar - K * l1Norm (z - zBar) from rfl]
  exact continuous_const.sub
    (continuous_const.mul (continuous_l1Norm.comp (continuous_id.sub continuous_const)))
/-- Pointwise supremum `sup_{zBar ∈ ZBar} reverseNormCut Q K zBar z` of reverse norm cuts. -/
noncomputable def lowerApprox (ZBar : Finset (Fin d → ℝ)) (z : Fin d → ℝ) : ℝ :=
  if h : ZBar.Nonempty then ZBar.sup' h (fun zBar ↦ reverseNormCut Q K zBar z) else 0
lemma lowerApprox_def (ZBar : Finset (Fin d → ℝ)) (z : Fin d → ℝ) : lowerApprox Q K ZBar z =
    if h : ZBar.Nonempty then ZBar.sup' h (fun zBar ↦ reverseNormCut Q K zBar z) else 0 := rfl
@[simp] lemma lowerApprox_of_nonempty {Q : (Fin d → ℝ) → ℝ} {K : ℝ} {ZBar : Finset (Fin d → ℝ)}
    (h : ZBar.Nonempty) (z : Fin d → ℝ) :
    lowerApprox Q K ZBar z = ZBar.sup' h (fun zBar ↦ reverseNormCut Q K zBar z) := by
  simp [lowerApprox_def, h]
lemma reverseNormCut_le_lowerApprox {ZBar : Finset (Fin d → ℝ)} {zBar : Fin d → ℝ}
    (hz : zBar ∈ ZBar) (z : Fin d → ℝ) :
    reverseNormCut Q K zBar z ≤ lowerApprox Q K ZBar z := by
  rw [lowerApprox_of_nonempty ⟨zBar, hz⟩]; exact Finset.le_sup' (fun w ↦ reverseNormCut Q K w z) hz
theorem le_lowerApprox_iff {ZBar : Finset (Fin d → ℝ)} (h : ZBar.Nonempty) {a : ℝ}
    {z : Fin d → ℝ} :
    a ≤ lowerApprox Q K ZBar z ↔ ∃ zBar ∈ ZBar, a ≤ reverseNormCut Q K zBar z := by
  rw [lowerApprox_of_nonempty h, Finset.le_sup'_iff]
theorem lowerApprox_le_iff {ZBar : Finset (Fin d → ℝ)} (h : ZBar.Nonempty) {a : ℝ}
    {z : Fin d → ℝ} :
    lowerApprox Q K ZBar z ≤ a ↔ ∀ zBar ∈ ZBar, reverseNormCut Q K zBar z ≤ a := by
  rw [lowerApprox_of_nonempty h, Finset.sup'_le_iff]
lemma lowerApprox_mono_finset {Z₁ Z₂ : Finset (Fin d → ℝ)} (h₁ : Z₁.Nonempty) (hsub : Z₁ ⊆ Z₂)
    (z : Fin d → ℝ) : lowerApprox Q K Z₁ z ≤ lowerApprox Q K Z₂ z := by
  rw [lowerApprox_le_iff Q K h₁]; exact fun zBar hz ↦ reverseNormCut_le_lowerApprox Q K (hsub hz) z
private lemma continuous_sup'_reverseNormCut {ZBar : Finset (Fin d → ℝ)} (h : ZBar.Nonempty) :
    Continuous fun z ↦ ZBar.sup' h (fun zBar ↦ reverseNormCut Q K zBar z) := by
  induction h using Finset.Nonempty.cons_induction with
  | singleton a => simpa using continuous_reverseNormCut Q K a
  | cons a s ha hs ih =>
    rw [show (fun z ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
        (fun zBar ↦ reverseNormCut Q K zBar z)) = fun z ↦ max (reverseNormCut Q K a z)
          (s.sup' hs (fun zBar ↦ reverseNormCut Q K zBar z)) from
      funext fun z ↦ Finset.sup'_cons (H := hs) (f := fun zBar ↦ reverseNormCut Q K zBar z)]
    exact (continuous_reverseNormCut Q K a).max ih
/-- Continuity of `lowerApprox Q K ZBar`. -/
theorem continuous_lowerApprox (ZBar : Finset (Fin d → ℝ)) :
    Continuous (lowerApprox Q K ZBar) := by
  by_cases h : ZBar.Nonempty
  · rw [show lowerApprox Q K ZBar = fun z ↦ ZBar.sup' h (fun zBar ↦ reverseNormCut Q K zBar z) from
      funext fun z ↦ lowerApprox_of_nonempty h z]; exact continuous_sup'_reverseNormCut Q K h
  · rw [show lowerApprox Q K ZBar = fun _ ↦ 0 from funext fun z ↦ by simp [lowerApprox_def, h]]
    exact continuous_const
/-- Validity of `lowerApprox` as a global lower minorant under reverse Lipschitz bounds. -/
theorem lowerApprox_le_of_lipschitz {ZBar : Finset (Fin d → ℝ)} (hZ : ZBar.Nonempty) (z : Fin d → ℝ)
    (hLip : ∀ zBar ∈ ZBar, |Q z - Q zBar| ≤ K * l1Norm (z - zBar)) :
    lowerApprox Q K ZBar z ≤ Q z := by
  rw [lowerApprox_le_iff Q K hZ]
  intro zBar hz; rw [reverseNormCut_def]; linarith [(abs_sub_le_iff.mp (hLip zBar hz)).2]
end ReverseNormCuts

namespace TwoBlockMILP
variable {m n d : ℕ} (P : TwoBlockMILP m n d)

private lemma continuous_value_inner (z : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) :
    Continuous fun x : Fin n → ℝ ↦ (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x +
      rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) :=
  (continuous_dotProduct_const _).add (continuous_const.mul
    (continuous_l1Norm.comp ((continuous_mulVec P.aReal).add continuous_const)))
private lemma alFun_eq_value_split (x : Fin n → ℝ) (z : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) :
    P.alFun x z lam rho = (P.gReal + P.bRealᵀ *ᵥ lam) ⬝ᵥ z +
      ((P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x + rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) := by
  rw [alFun_def, obj_def, residual_def, dotProduct_add, add_dotProduct, add_dotProduct,
    mulVec_dotProduct_eq_transpose P.aReal x lam, mulVec_dotProduct_eq_transpose P.bReal z lam]
  ring
private lemma alRelax_inner_eq_value_inner_add (x : Fin n → ℝ) (z : Fin d → ℝ)
    (mu : Fin m → ℝ) (beta : ℝ) : P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
      beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) =
    ((P.cReal + P.aRealᵀ *ᵥ mu) ⬝ᵥ x + beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) +
      mu ⬝ᵥ (P.bReal *ᵥ z) := by
  rw [dotProduct_add, add_dotProduct, mulVec_dotProduct_eq_transpose P.aReal x mu]; ring
private lemma continuous_alRelax_inner (z : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) :
    Continuous fun x : Fin n → ℝ ↦ P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
      beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := by
  simp_rw [P.alRelax_inner_eq_value_inner_add _ z mu beta]
  exact (P.continuous_value_inner z mu beta).add continuous_const
/-- On nonempty compact `X` and `Z`, `P.alDualFun lam rho` is attained on `P.X × P.Z`. -/
theorem alDualFun_attained (hX : P.X.Nonempty) (hXc : IsCompact P.X) (hZ : P.Z.Nonempty)
    (hZc : IsCompact P.Z) (lam : Fin m → ℝ) (rho : ℝ) :
    ∃ x ∈ P.X, ∃ z ∈ P.Z, P.alFun x z lam rho = P.alDualFun lam rho :=
  let ⟨⟨x, z⟩, ⟨hx, hz⟩, hmin, _⟩ := (hXc.prod hZc).exists_sInf_image_eq_and_le
    (hX.prod hZ) (P.continuous_alFun_primal lam rho).continuousOn
  ⟨x, hx, z, hz, hmin.symm⟩
/-- Pointwise lower bound `P.alDualFun lam rho ≤ P.alFun x z lam rho` on compact `X` and `Z`. -/
theorem alDualFun_le_alFun (hXc : IsCompact P.X) (hZc : IsCompact P.Z) {x : Fin n → ℝ}
    {z : Fin d → ℝ} (hx : x ∈ P.X) (hz : z ∈ P.Z) (lam : Fin m → ℝ) (rho : ℝ) :
    P.alDualFun lam rho ≤ P.alFun x z lam rho :=
  csInf_le ((hXc.prod hZc).bddBelow_image (P.continuous_alFun_primal lam rho).continuousOn)
    ⟨(x, z), ⟨hx, hz⟩, rfl⟩
/-- Uniform lower-bound criterion for `P.alDualFun lam rho`. -/
theorem le_alDualFun_of_forall (hX : P.X.Nonempty) (hZ : P.Z.Nonempty) {lam : Fin m → ℝ}
    {rho a : ℝ} (ha : ∀ x ∈ P.X, ∀ z ∈ P.Z, a ≤ P.alFun x z lam rho) :
    a ≤ P.alDualFun lam rho :=
  le_csInf ((hX.prod hZ).image _) fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ ha p.1 hp.1 p.2 hp.2
/-- Weak duality: `P.alDualFun lam rho ≤ P.optVal` whenever feasible and `X, Z` compact. -/
theorem alDualFun_le_optVal (hcf : P.CouplingFeasible.Nonempty) (hXc : IsCompact P.X)
    (hZc : IsCompact P.Z) (lam : Fin m → ℝ) (rho : ℝ) : P.alDualFun lam rho ≤ P.optVal := by
  refine le_csInf (hcf.image _) fun _ ⟨⟨x, z⟩, ⟨hx, hz, hres⟩, hobj⟩ ↦ ?_; rw [← hobj]
  exact (P.alDualFun_le_alFun hXc hZc hx hz lam rho).trans_eq (by simp [alFun_def, hres])
/-- Monotonicity of `P.alDualFun lam rho` with respect to `rho`. -/
theorem alDualFun_mono_rho (hX : P.X.Nonempty) (hXc : IsCompact P.X) (hZ : P.Z.Nonempty)
    (hZc : IsCompact P.Z) (lam : Fin m → ℝ) {rho₁ rho₂ : ℝ} (h : rho₁ ≤ rho₂) :
    P.alDualFun lam rho₁ ≤ P.alDualFun lam rho₂ := by
  refine P.le_alDualFun_of_forall hX hZ fun x hx z hz ↦
    (P.alDualFun_le_alFun hXc hZc hx hz lam rho₁).trans ?_
  rw [alFun_def, alFun_def]; gcongr; exact l1Norm_nonneg _
/-- Joint continuity of `(lam, rho) ↦ P.alDualFun lam rho` on nonempty compact `X` and `Z`. -/
theorem continuous_alDualFun (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (hZ : P.Z.Nonempty) (hZc : IsCompact P.Z) :
    Continuous fun w : (Fin m → ℝ) × ℝ ↦ P.alDualFun w.1 w.2 := by
  obtain ⟨⟨x₀, z₀⟩, _, _, hmax⟩ := (hXc.prod hZc).exists_sSup_image_eq_and_ge (hX.prod hZ)
    (continuous_l1Norm.comp P.continuous_residual).continuousOn
  let M : ℝ := l1Norm (P.residual x₀ z₀)
  refine continuous_of_le_mul_norm (2 * M) fun w₁ w₂ ↦ ?_
  have hdiff : ∀ u v : (Fin m → ℝ) × ℝ,
      P.alDualFun u.1 u.2 - P.alDualFun v.1 v.2 ≤ 2 * M * ‖u - v‖ := fun u v ↦ by
    obtain ⟨x, hx, z, hz, hat⟩ := P.alDualFun_attained hX hXc hZ hZc v.1 v.2
    have hle := P.alDualFun_le_alFun hXc hZc hx hz u.1 u.2
    have hres_le : l1Norm (P.residual x z) ≤ M := hmax (x, z) ⟨hx, hz⟩
    have h1 : (u.1 - v.1) ⬝ᵥ P.residual x z ≤ ‖u - v‖ * M := (le_abs_self _).trans <|
      (abs_dotProduct_le_norm_mul_l1Norm _ _).trans <|
        mul_le_mul (norm_fst_le (u - v)) hres_le (l1Norm_nonneg _) (norm_nonneg _)
    have h2 : (u.2 - v.2) * l1Norm (P.residual x z) ≤ ‖u - v‖ * M := (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg (l1Norm_nonneg _)]; exact mul_le_mul
        (by simpa [Real.norm_eq_abs] using norm_snd_le (u - v)) hres_le (l1Norm_nonneg _)
        (norm_nonneg _)
    have hexpr : P.alFun x z u.1 u.2 - P.alFun x z v.1 v.2 =
        (u.1 - v.1) ⬝ᵥ P.residual x z + (u.2 - v.2) * l1Norm (P.residual x z) := by
      rw [alFun_def, alFun_def, sub_dotProduct]; ring
    linarith
  exact abs_sub_le_iff.mpr ⟨hdiff w₁ w₂, by rw [norm_sub_rev]; exact hdiff w₂ w₁⟩
/-- Concavity of the augmented Lagrangian dual function `(lam, rho) ↦ P.alDualFun lam rho`. -/
theorem concaveOn_alDualFun (hX : P.X.Nonempty) (hXc : IsCompact P.X) (hZ : P.Z.Nonempty)
    (hZc : IsCompact P.Z) :
    ConcaveOn ℝ Set.univ fun w : (Fin m → ℝ) × ℝ ↦ P.alDualFun w.1 w.2 := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦
      P.le_alDualFun_of_forall hX hZ fun x hx z hz ↦ ?_⟩
  have h1 := P.alDualFun_le_alFun hXc hZc hx hz w₁.1 w₁.2
  have h2 := P.alDualFun_le_alFun hXc hZc hx hz w₂.1 w₂.2
  have haff : a * P.alFun x z w₁.1 w₁.2 + b * P.alFun x z w₂.1 w₂.2 =
      P.alFun x z (a • w₁ + b • w₂).1 (a • w₁ + b • w₂).2 := by
    simp only [alFun_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_dotProduct, smul_dotProduct, smul_eq_mul]; linear_combination P.obj x z * hab
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
/-- Closedness of `P.dualOptSet` when `X` and `Z` are nonempty and compact. -/
theorem isClosed_dualOptSet (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (hZ : P.Z.Nonempty) (hZc : IsCompact P.Z) : IsClosed P.dualOptSet := by
  rw [show P.dualOptSet = {w : (Fin m → ℝ) × ℝ | 0 ≤ w.2} ∩ ⋂ (lam' : Fin m → ℝ) (rho' : ℝ)
      (_ : 0 ≤ rho'), {w : (Fin m → ℝ) × ℝ | P.alDualFun lam' rho' ≤ P.alDualFun w.1 w.2} from
    Set.ext fun w ↦ by simp [mem_dualOptSet_iff]]
  exact (isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (P.continuous_alDualFun hX hXc hZ hZc))
/-- On nonempty compact `X`, `P.valueFun z lam rho` is attained at some `x ∈ P.X`. -/
theorem valueFun_attained (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (z : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) : ∃ x ∈ P.X, (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x +
      rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) = P.valueFun z lam rho :=
  let ⟨x, hx, hmin, _⟩ :=
    hXc.exists_sInf_image_eq_and_le hX (P.continuous_value_inner z lam rho).continuousOn
  ⟨x, hx, hmin.symm⟩
/-- Pointwise upper bound on `P.valueFun z lam rho` for `x ∈ P.X` when `P.X` is compact. -/
theorem valueFun_le_of_mem (hXc : IsCompact P.X) {x : Fin n → ℝ} (hx : x ∈ P.X)
    (z : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) : P.valueFun z lam rho ≤
      (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x + rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) :=
  csInf_le (hXc.bddBelow_image (P.continuous_value_inner z lam rho).continuousOn) ⟨x, hx, rfl⟩
/-- Uniform lower-bound criterion for `P.valueFun z lam rho` when `P.X` is nonempty. -/
theorem le_valueFun_of_forall (hX : P.X.Nonempty) {z : Fin d → ℝ} {lam : Fin m → ℝ}
    {rho a : ℝ} (ha : ∀ x ∈ P.X, a ≤ (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x +
      rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) : a ≤ P.valueFun z lam rho :=
  le_csInf (hX.image _) fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ ha x hx
/-- Two-stage decomposition `d(lam, rho) = inf_{z ∈ Z} ⟨g + Bᵀ lam, z⟩ + R(z; lam, rho)`. -/
theorem alDualFun_eq_sInf_valueFun (hX : P.X.Nonempty) (hXc : IsCompact P.X) (hZ : P.Z.Nonempty)
    (hZc : IsCompact P.Z) (lam : Fin m → ℝ) (rho : ℝ) : P.alDualFun lam rho =
      sInf ((fun z ↦ (P.gReal + P.bRealᵀ *ᵥ lam) ⬝ᵥ z + P.valueFun z lam rho) '' P.Z) := by
  let φ : (Fin d → ℝ) → ℝ := fun z ↦ (P.gReal + P.bRealᵀ *ᵥ lam) ⬝ᵥ z + P.valueFun z lam rho
  have hle_phi : ∀ z ∈ P.Z, P.alDualFun lam rho ≤ φ z := fun z hz ↦ by
    obtain ⟨x, hx, hval⟩ := P.valueFun_attained hX hXc z lam rho
    have hal := P.alDualFun_le_alFun hXc hZc hx hz lam rho
    rwa [P.alFun_eq_value_split, hval] at hal
  refine le_antisymm (le_csInf (hZ.image _) fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ hle_phi z hz) ?_
  refine P.le_alDualFun_of_forall hX hZ fun x hx z hz ↦ ?_
  have hsInf : sInf (φ '' P.Z) ≤ φ z := csInf_le
    ⟨P.alDualFun lam rho, fun _ ⟨z', hz', hzeq⟩ ↦ hzeq ▸ hle_phi z' hz'⟩ ⟨z, hz, rfl⟩
  linarith [P.valueFun_le_of_mem hXc hx z lam rho, P.alFun_eq_value_split x z lam rho]
private lemma valueFun_lipschitz_abs (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (z₁ z₂ : Fin d → ℝ) (lam : Fin m → ℝ) (rho : ℝ) :
    |P.valueFun z₁ lam rho - P.valueFun z₂ lam rho| ≤
      |rho| * matrixL1OpNorm P.bReal * l1Norm (z₁ - z₂) := by
  have hdiff : ∀ u v : Fin d → ℝ, P.valueFun u lam rho - P.valueFun v lam rho ≤
      |rho| * matrixL1OpNorm P.bReal * l1Norm (u - v) := fun u v ↦ by
    obtain ⟨x, hx, hat⟩ := P.valueFun_attained hX hXc v lam rho
    have hle := P.valueFun_le_of_mem hXc hx u lam rho
    have hsub : (P.aReal *ᵥ x + P.bReal *ᵥ u) - (P.aReal *ᵥ x + P.bReal *ᵥ v) =
        P.bReal *ᵥ (u - v) := by rw [Matrix.mulVec_sub]; abel
    calc P.valueFun u lam rho - P.valueFun v lam rho
        ≤ rho * (l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ u) -
            l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ v)) := by rw [← hat]; linarith
      _ ≤ |rho| * |l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ u) -
            l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ v)| := (le_abs_self _).trans_eq (abs_mul rho _)
      _ ≤ |rho| * l1Norm (P.bReal *ᵥ (u - v)) := by
          rw [← hsub]; exact mul_le_mul_of_nonneg_left (abs_l1Norm_sub_le _ _) (abs_nonneg _)
      _ ≤ |rho| * matrixL1OpNorm P.bReal * l1Norm (u - v) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (l1Norm_mulVec_le P.bReal _) (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨hdiff z₁ z₂, by rw [l1Norm_sub_comm]; exact hdiff z₂ z₁⟩
/-- Lipschitz continuity of `z ↦ P.valueFun z lam rho` with respect to `l1Norm` for `0 ≤ rho`. -/
theorem valueFun_lipschitz (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (z₁ z₂ : Fin d → ℝ) (lam : Fin m → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) :
    |P.valueFun z₁ lam rho - P.valueFun z₂ lam rho| ≤
      rho * matrixL1OpNorm P.bReal * l1Norm (z₁ - z₂) := by
  simpa [abs_of_nonneg hrho] using P.valueFun_lipschitz_abs hX hXc z₁ z₂ lam rho
/-- Continuity of `z ↦ P.valueFun z lam rho` when `P.X` is nonempty and compact. -/
theorem continuous_valueFun (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (lam : Fin m → ℝ) (rho : ℝ) : Continuous (fun z ↦ P.valueFun z lam rho) :=
  continuous_of_le_mul_norm (|rho| * matrixL1OpNorm P.bReal * (Fintype.card (Fin d) : ℝ))
    fun z₁ z₂ ↦ (P.valueFun_lipschitz_abs hX hXc z₁ z₂ lam rho).trans <| by
      rw [mul_assoc _ ((Fintype.card (Fin d) : ℝ)) ‖z₁ - z₂‖]
      exact mul_le_mul_of_nonneg_left (l1Norm_le_card_mul_norm (z₁ - z₂))
        (mul_nonneg (abs_nonneg _) (matrixL1OpNorm_nonneg P.bReal))
/-- On nonempty compact `X`, `P.alRelaxFun z mu beta` is attained at some `x ∈ P.X`. -/
theorem alRelaxFun_attained (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (z : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) : ∃ x ∈ P.X,
      P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
        beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) = P.alRelaxFun z mu beta :=
  let ⟨x, hx, hmin, _⟩ :=
    hXc.exists_sInf_image_eq_and_le hX (P.continuous_alRelax_inner z mu beta).continuousOn
  ⟨x, hx, hmin.symm⟩
/-- Pointwise upper bound on `P.alRelaxFun z mu beta` for `x ∈ P.X` when `P.X` is compact. -/
theorem alRelaxFun_le_of_mem (hXc : IsCompact P.X) {x : Fin n → ℝ} (hx : x ∈ P.X)
    (z : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) : P.alRelaxFun z mu beta ≤
      P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
        beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) :=
  csInf_le (hXc.bddBelow_image (P.continuous_alRelax_inner z mu beta).continuousOn) ⟨x, hx, rfl⟩
/-- Uniform lower-bound criterion for `P.alRelaxFun z mu beta` when `P.X` is nonempty. -/
theorem le_alRelaxFun_of_forall (hX : P.X.Nonempty) {z : Fin d → ℝ} {mu : Fin m → ℝ}
    {beta a : ℝ} (ha : ∀ x ∈ P.X, a ≤ P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
      beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) : a ≤ P.alRelaxFun z mu beta :=
  le_csInf (hX.image _) fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ ha x hx
/-- Shift identity `P.alRelaxFun z mu beta = P.valueFun z mu beta + mu ⬝ᵥ (P.bReal *ᵥ z)`. -/
theorem alRelaxFun_eq_valueFun_sub (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (z : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) :
    P.alRelaxFun z mu beta = P.valueFun z mu beta + mu ⬝ᵥ (P.bReal *ᵥ z) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hval⟩ := P.valueFun_attained hX hXc z mu beta
    have hle := P.alRelaxFun_le_of_mem hXc hx z mu beta
    rwa [P.alRelax_inner_eq_value_inner_add, hval] at hle
  · refine P.le_alRelaxFun_of_forall hX fun x hx ↦ ?_
    rw [P.alRelax_inner_eq_value_inner_add]; linarith [P.valueFun_le_of_mem hXc hx z mu beta]
/-- Lipschitz continuity of `z ↦ P.alRelaxFun z mu beta` with respect to `l1Norm` for `0 ≤ beta`. -/
theorem alRelaxFun_lipschitz (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (z₁ z₂ : Fin d → ℝ) (mu : Fin m → ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) :
    |P.alRelaxFun z₁ mu beta - P.alRelaxFun z₂ mu beta| ≤
      (beta + ‖mu‖) * matrixL1OpNorm P.bReal * l1Norm (z₁ - z₂) := by
  rw [P.alRelaxFun_eq_valueFun_sub hX hXc z₁ mu beta,
    P.alRelaxFun_eq_valueFun_sub hX hXc z₂ mu beta]
  have hlin : (P.valueFun z₁ mu beta + mu ⬝ᵥ (P.bReal *ᵥ z₁)) -
      (P.valueFun z₂ mu beta + mu ⬝ᵥ (P.bReal *ᵥ z₂)) =
      (P.valueFun z₁ mu beta - P.valueFun z₂ mu beta) + mu ⬝ᵥ (P.bReal *ᵥ (z₁ - z₂)) := by
    rw [Matrix.mulVec_sub, dotProduct_sub]; ring
  have hval := P.valueFun_lipschitz hX hXc z₁ z₂ mu hbeta
  have hdot : |mu ⬝ᵥ (P.bReal *ᵥ (z₁ - z₂))| ≤ ‖mu‖ * matrixL1OpNorm P.bReal * l1Norm (z₁ - z₂) :=
    (abs_dotProduct_le_norm_mul_l1Norm mu _).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (l1Norm_mulVec_le P.bReal _) (norm_nonneg _)
  rw [hlin]; exact (abs_add_le _ _).trans (by linarith)
/-- Continuity of `z ↦ P.alRelaxFun z mu beta` when `P.X` is nonempty and compact. -/
theorem continuous_alRelaxFun (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (mu : Fin m → ℝ) (beta : ℝ) : Continuous (fun z ↦ P.alRelaxFun z mu beta) := by
  rw [show (fun z ↦ P.alRelaxFun z mu beta) = fun z ↦ P.valueFun z mu beta + mu ⬝ᵥ (P.bReal *ᵥ z)
    from funext fun z ↦ P.alRelaxFun_eq_valueFun_sub hX hXc z mu beta]
  exact (P.continuous_valueFun hX hXc mu beta).add
    ((continuous_dotProduct_const mu).comp (continuous_mulVec P.bReal))
/-- Continuity of `z ↦ P.alCut zBar mu beta z`. -/
theorem continuous_alCut (zBar : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) :
    Continuous (fun z ↦ P.alCut zBar mu beta z) := by
  rw [show (fun z ↦ P.alCut zBar mu beta z) = fun z ↦ P.alRelaxFun zBar mu beta +
      mu ⬝ᵥ (P.bReal *ᵥ (z - zBar)) - beta * l1Norm (P.bReal *ᵥ (z - zBar)) from
    funext fun z ↦ P.alCut_def zBar mu beta z]
  have hres : Continuous fun z : Fin d → ℝ ↦ P.bReal *ᵥ (z - zBar) :=
    (continuous_mulVec P.bReal).comp (continuous_id.sub continuous_const)
  exact (continuous_const.add ((continuous_dotProduct_const mu).comp hres)).sub
    (continuous_const.mul (continuous_l1Norm.comp hres))

end TwoBlockMILP
end ALAndCuts

/-! ### 4. Block-Angular Structure -/

section BlockAngular

/-- Equivalence flattening `(Σ i, Fin (m_i i))` into `Fin (∑ i, m_i i)`. -/
noncomputable def blockRowEquiv {P_blocks : ℕ} (m_i : Fin P_blocks → ℕ) :
    (Σ i, Fin (m_i i)) ≃ Fin (∑ i, m_i i) := Fintype.equivFinOfCardEq (by simp)
lemma blockRowEquiv_def {P_blocks : ℕ} (m_i : Fin P_blocks → ℕ) :
    blockRowEquiv m_i = Fintype.equivFinOfCardEq (by simp) := rfl
/-- Equivalence flattening `(Σ i, Fin (n_i i))` into `Fin (∑ i, n_i i)`. -/
noncomputable def blockColEquiv {P_blocks : ℕ} (n_i : Fin P_blocks → ℕ) :
    (Σ i, Fin (n_i i)) ≃ Fin (∑ i, n_i i) := Fintype.equivFinOfCardEq (by simp)
lemma blockColEquiv_def {P_blocks : ℕ} (n_i : Fin P_blocks → ℕ) :
    blockColEquiv n_i = Fintype.equivFinOfCardEq (by simp) := rfl

/-- Constructs a `TwoBlockMILP` from `P_blocks` decoupled `x_i`-blocks with block-diagonal
coupling matrices `A_i`, linking blocks `B_i`, costs `c_i` and `g`, and block sets `X_i`, `Z`. -/
noncomputable def blockAngularMILP {P_blocks : ℕ} (m_i n_i : Fin P_blocks → ℕ) (d : ℕ)
    (A_i : ∀ i, Matrix (Fin (m_i i)) (Fin (n_i i)) ℚ)
    (B_i : ∀ i, Matrix (Fin (m_i i)) (Fin d) ℚ) (c_i : ∀ i, Fin (n_i i) → ℚ) (g : Fin d → ℚ)
    (X_i : ∀ i, Set (Fin (n_i i) → ℝ)) (Z : Set (Fin d → ℝ)) :
    TwoBlockMILP (∑ i, m_i i) (∑ i, n_i i) d where
  c j := (fun p : Σ i, Fin (n_i i) ↦ c_i p.1 p.2) ((blockColEquiv n_i).symm j)
  g := g
  A := Matrix.of fun row col ↦ (fun (r : Σ i, Fin (m_i i)) (k : Σ i, Fin (n_i i)) ↦
      if h : r.1 = k.1 then A_i r.1 r.2 (Fin.cast (congrArg n_i h.symm) k.2) else 0)
      ((blockRowEquiv m_i).symm row) ((blockColEquiv n_i).symm col)
  B := Matrix.of fun row j ↦
    (fun r : Σ i, Fin (m_i i) ↦ B_i r.1 r.2 j) ((blockRowEquiv m_i).symm row)
  X := {x | ∀ i, (fun j ↦ x (blockColEquiv n_i ⟨i, j⟩)) ∈ X_i i}
  Z := Z

section BlockAngularAPI
variable {P_blocks : ℕ} {m_i n_i : Fin P_blocks → ℕ} {d : ℕ}
  {A_i : ∀ i, Matrix (Fin (m_i i)) (Fin (n_i i)) ℚ} {B_i : ∀ i, Matrix (Fin (m_i i)) (Fin d) ℚ}
  {c_i : ∀ i, Fin (n_i i) → ℚ} {g : Fin d → ℚ}
  {X_i : ∀ i, Set (Fin (n_i i) → ℝ)} {Z : Set (Fin d → ℝ)}

@[simp, grind =] lemma blockAngularMILP_mem_X_iff (x : Fin (∑ i, n_i i) → ℝ) :
    x ∈ (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).X ↔
      ∀ i, (fun j ↦ x (blockColEquiv n_i ⟨i, j⟩)) ∈ X_i i := Iff.rfl
@[simp, grind =] lemma blockAngularMILP_Z :
    (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).Z = Z := rfl
@[simp, grind =] lemma blockAngularMILP_g :
    (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).g = g := rfl

private noncomputable def blockSubMILP {P_blocks : ℕ} {m_i n_i : Fin P_blocks → ℕ} {d : ℕ}
    (A_i : ∀ i, Matrix (Fin (m_i i)) (Fin (n_i i)) ℚ)
    (B_i : ∀ i, Matrix (Fin (m_i i)) (Fin d) ℚ) (c_i : ∀ i, Fin (n_i i) → ℚ) (g : Fin d → ℚ)
    (X_i : ∀ i, Set (Fin (n_i i) → ℝ)) (Z : Set (Fin d → ℝ)) (i : Fin P_blocks) :
    TwoBlockMILP (m_i i) (n_i i) d := ⟨c_i i, g, A_i i, B_i i, X_i i, Z⟩
private noncomputable def blockSplit (n_i : Fin P_blocks → ℕ) (x : Fin (∑ i, n_i i) → ℝ)
    (i : Fin P_blocks) : Fin (n_i i) → ℝ := fun j ↦ x (blockColEquiv n_i ⟨i, j⟩)
private noncomputable def blockAssemble (n_i : Fin P_blocks → ℕ) (xs : ∀ i, Fin (n_i i) → ℝ) :
    Fin (∑ i, n_i i) → ℝ :=
  fun col ↦ (fun p : Σ i, Fin (n_i i) ↦ xs p.1 p.2) ((blockColEquiv n_i).symm col)
private lemma blockSplit_blockAssemble (n_i : Fin P_blocks → ℕ) (xs : ∀ i, Fin (n_i i) → ℝ)
    (i : Fin P_blocks) : blockSplit n_i (blockAssemble n_i xs) i = xs i :=
  funext fun j ↦ congrArg (fun p : Σ i, Fin (n_i i) ↦ xs p.1 p.2)
    (Equiv.symm_apply_apply (blockColEquiv n_i) ⟨i, j⟩)
private lemma blockAngularMILP_cReal_apply (i : Fin P_blocks) (j : Fin (n_i i)) :
    (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).cReal (blockColEquiv n_i ⟨i, j⟩) =
      (c_i i j : ℝ) := congrArg (fun p : Σ i, Fin (n_i i) ↦ (c_i p.1 p.2 : ℝ))
  (Equiv.symm_apply_apply (blockColEquiv n_i) ⟨i, j⟩)
private lemma blockAngularMILP_aReal_apply (i i' : Fin P_blocks) (r : Fin (m_i i))
    (k : Fin (n_i i')) : (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).aReal
      (blockRowEquiv m_i ⟨i, r⟩) (blockColEquiv n_i ⟨i', k⟩) =
      if h : i = i' then ((A_i i r (Fin.cast (congrArg n_i h.symm) k) : ℚ) : ℝ) else 0 := by
  let f : (Σ i, Fin (m_i i)) → (Σ i, Fin (n_i i)) → ℝ := fun a b ↦
    ((if h : a.1 = b.1 then A_i a.1 a.2 (Fin.cast (congrArg n_i h.symm) b.2) else 0 : ℚ) : ℝ)
  change f ((blockRowEquiv m_i).symm _) ((blockColEquiv n_i).symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; dsimp only [f]; split_ifs <;> simp
private lemma blockAngularMILP_bReal_apply (i : Fin P_blocks) (r : Fin (m_i i)) (j : Fin d) :
    (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).bReal
        (blockRowEquiv m_i ⟨i, r⟩) j = (B_i i r j : ℝ) :=
  congrArg (fun p : Σ i, Fin (m_i i) ↦ (B_i p.1 p.2 j : ℝ))
    (Equiv.symm_apply_apply (blockRowEquiv m_i) ⟨i, r⟩)
private lemma blockAngularMILP_mulVec_A_apply (x : Fin (∑ i, n_i i) → ℝ)
    (i : Fin P_blocks) (r : Fin (m_i i)) :
    ((blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).aReal *ᵥ x) (blockRowEquiv m_i ⟨i, r⟩) =
      ((A_i i).map (Rat.cast : ℚ → ℝ) *ᵥ blockSplit n_i x i) r := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (blockColEquiv n_i) fun col ↦
      (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).aReal
        (blockRowEquiv m_i ⟨i, r⟩) col * x col, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [blockAngularMILP_aReal_apply]; simp [blockSplit]
  · intro i' _ hne; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [blockAngularMILP_aReal_apply]; simp [hne.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
private lemma blockAngularMILP_mulVec_B_apply (z : Fin d → ℝ) (i : Fin P_blocks)
    (r : Fin (m_i i)) :
    ((blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).bReal *ᵥ z) (blockRowEquiv m_i ⟨i, r⟩) =
      ((B_i i).map (Rat.cast : ℚ → ℝ) *ᵥ z) r := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [blockAngularMILP_bReal_apply]; rfl
private lemma blockAngularMILP_residual_apply (x : Fin (∑ i, n_i i) → ℝ) (z : Fin d → ℝ)
    (i : Fin P_blocks) (r : Fin (m_i i)) :
    (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).residual x z (blockRowEquiv m_i ⟨i, r⟩) =
      ((A_i i).map (Rat.cast : ℚ → ℝ) *ᵥ blockSplit n_i x i +
        (B_i i).map (Rat.cast : ℚ → ℝ) *ᵥ z) r := by
  rw [TwoBlockMILP.residual_apply, blockAngularMILP_mulVec_A_apply, blockAngularMILP_mulVec_B_apply,
    Pi.add_apply]

/-- The $\ell_1$ residual norm of `blockAngularMILP` decomposes as the sum of block $\ell_1$
residual norms. -/
theorem blockAngularMILP_residual_l1Norm_eq_sum (x : Fin (∑ i, n_i i) → ℝ) (z : Fin d → ℝ) :
    l1Norm ((blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).residual x z) =
      ∑ i : Fin P_blocks, l1Norm ((A_i i).map (Rat.cast : ℚ → ℝ) *ᵥ
        (fun j ↦ x (blockColEquiv n_i ⟨i, j⟩)) + (B_i i).map (Rat.cast : ℚ → ℝ) *ᵥ z) := by
  rw [l1Norm_def, ← Equiv.sum_comp (blockRowEquiv m_i) fun row ↦
      |(blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).residual x z row|, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [l1Norm_def]; exact Finset.sum_congr rfl fun r _ ↦ by rw [blockAngularMILP_residual_apply]; rfl

private lemma dotProduct_blockRowEquiv (u v : Fin (∑ i, m_i i) → ℝ) :
    u ⬝ᵥ v = ∑ i : Fin P_blocks,
      (fun r ↦ u (blockRowEquiv m_i ⟨i, r⟩)) ⬝ᵥ (fun r ↦ v (blockRowEquiv m_i ⟨i, r⟩)) := by
  rw [dotProduct, ← Equiv.sum_comp (blockRowEquiv m_i) fun row ↦ u row * v row,
    Fintype.sum_sigma]; rfl

private lemma blockAngularMILP_split_sums (x : Fin (∑ i, n_i i) → ℝ) (z : Fin d → ℝ)
    (lam : Fin (∑ i, m_i i) → ℝ) (rho : ℝ) :
    let P := blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z
    let B := blockSubMILP A_i B_i c_i g X_i Z
    ((P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x + rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) =
      ∑ i : Fin P_blocks, (((B i).cReal + (B i).aRealᵀ *ᵥ
        (fun r ↦ lam (blockRowEquiv m_i ⟨i, r⟩))) ⬝ᵥ blockSplit n_i x i +
        rho * l1Norm ((B i).aReal *ᵥ blockSplit n_i x i + (B i).bReal *ᵥ z))) ∧
    (P.cReal ⬝ᵥ x + lam ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
        rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) =
      ∑ i : Fin P_blocks, ((B i).cReal ⬝ᵥ blockSplit n_i x i +
        (fun r ↦ lam (blockRowEquiv m_i ⟨i, r⟩)) ⬝ᵥ
          ((B i).aReal *ᵥ blockSplit n_i x i + (B i).bReal *ᵥ z) +
        rho * l1Norm ((B i).aReal *ᵥ blockSplit n_i x i + (B i).bReal *ᵥ z))) := by
  intro P B
  have hc : P.cReal ⬝ᵥ x = ∑ i : Fin P_blocks, (B i).cReal ⬝ᵥ blockSplit n_i x i := by
    rw [dotProduct, ← Equiv.sum_comp (blockColEquiv n_i) fun col ↦ P.cReal col * x col,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [blockAngularMILP_cReal_apply]; rfl
  have hlamA : lam ⬝ᵥ (P.aReal *ᵥ x) = ∑ i : Fin P_blocks,
      (fun r ↦ lam (blockRowEquiv m_i ⟨i, r⟩)) ⬝ᵥ ((B i).aReal *ᵥ blockSplit n_i x i) := by
    rw [dotProduct_blockRowEquiv]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [P]; rw [blockAngularMILP_mulVec_A_apply]; rfl
  have hlamB : lam ⬝ᵥ (P.bReal *ᵥ z) = ∑ i : Fin P_blocks,
      (fun r ↦ lam (blockRowEquiv m_i ⟨i, r⟩)) ⬝ᵥ ((B i).bReal *ᵥ z) := by
    rw [dotProduct_blockRowEquiv]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [P]; rw [blockAngularMILP_mulVec_B_apply]; rfl
  have hl1 : l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) =
      ∑ i : Fin P_blocks, l1Norm ((B i).aReal *ᵥ blockSplit n_i x i + (B i).bReal *ᵥ z) := by
    have h0 := blockAngularMILP_residual_l1Norm_eq_sum (A_i := A_i) (B_i := B_i) (c_i := c_i)
      (g := g) (X_i := X_i) (Z := Z) x z
    rw [TwoBlockMILP.residual_def] at h0; exact h0
  have hval : (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x + rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) =
      ∑ i : Fin P_blocks, (((B i).cReal + (B i).aRealᵀ *ᵥ
        (fun r ↦ lam (blockRowEquiv m_i ⟨i, r⟩))) ⬝ᵥ blockSplit n_i x i +
        rho * l1Norm ((B i).aReal *ᵥ blockSplit n_i x i + (B i).bReal *ᵥ z)) := by
    rw [add_dotProduct, ← mulVec_dotProduct_eq_transpose, hc, hlamA, hl1, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_dotProduct, ← mulVec_dotProduct_eq_transpose]
  refine ⟨hval, ?_⟩
  rw [P.alRelax_inner_eq_value_inner_add x z lam rho, hval, hlamB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    ((B i).alRelax_inner_eq_value_inner_add (blockSplit n_i x i) z _ rho).symm

private lemma block_sInf_eq_sum (hXne : ∀ i, (X_i i).Nonempty) (hXcp : ∀ i, IsCompact (X_i i))
    {f : (Fin (∑ i, n_i i) → ℝ) → ℝ} {fi : ∀ i, (Fin (n_i i) → ℝ) → ℝ}
    (hfi_cont : ∀ i, Continuous (fi i)) (hf_eq : ∀ x, f x = ∑ i, fi i (blockSplit n_i x i)) :
    sInf (f '' {x | ∀ i, blockSplit n_i x i ∈ X_i i}) = ∑ i, sInf (fi i '' X_i i) := by
  let S : Set (Fin (∑ i, n_i i) → ℝ) := {x | ∀ i, blockSplit n_i x i ∈ X_i i}
  have hasm_mem : ∀ {xs}, (∀ i, xs i ∈ X_i i) → blockAssemble n_i xs ∈ S :=
    fun {xs} hxs i ↦ (blockSplit_blockAssemble n_i xs i).symm ▸ hxs i
  have hSne : S.Nonempty :=
    ⟨blockAssemble n_i fun i ↦ (hXne i).some, hasm_mem fun i ↦ (hXne i).some_mem⟩
  have hlow : ∀ x ∈ S, ∑ i, sInf (fi i '' X_i i) ≤ f x := fun x hx ↦ (hf_eq x).symm ▸
    Finset.sum_le_sum fun i _ ↦ csInf_le ((hXcp i).bddBelow_image (hfi_cont i).continuousOn)
      ⟨blockSplit n_i x i, hx i, rfl⟩
  have hge : ∑ i, sInf (fi i '' X_i i) ≤ sInf (f '' S) :=
    le_csInf (hSne.image _) fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hlow x hx
  have hle : sInf (f '' S) ≤ ∑ i, sInf (fi i '' X_i i) := by
    have hatt : ∀ i, ∃ x ∈ X_i i, fi i x = sInf (fi i '' X_i i) := fun i ↦
      let ⟨x, hx, hmin, _⟩ := (hXcp i).exists_sInf_image_eq_and_le (hXne i)
        (hfi_cont i).continuousOn
      ⟨x, hx, hmin.symm⟩
    choose xs hxs_mem hxs_eq using hatt
    have hbdd : BddBelow (f '' S) := ⟨∑ i, sInf (fi i '' X_i i), fun _ ⟨x, hx, hxeq⟩ ↦
      hxeq ▸ hlow x hx⟩
    refine (csInf_le hbdd ⟨blockAssemble n_i xs, hasm_mem hxs_mem, rfl⟩).trans_eq ?_
    rw [hf_eq (blockAssemble n_i xs)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [blockSplit_blockAssemble]; exact hxs_eq i
  exact le_antisymm hle hge

/-- For block-angular MILPs with nonempty compact block sets `X_i`, `valueFun` decomposes as the
sum of the `P_blocks` independent block value functions. -/
theorem blockAngularMILP_valueFun_eq_sum (hXne : ∀ i, (X_i i).Nonempty)
    (hXcp : ∀ i, IsCompact (X_i i)) (z : Fin d → ℝ) (lam : Fin (∑ i, m_i i) → ℝ) (rho : ℝ) :
    (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).valueFun z lam rho =
      ∑ i : Fin P_blocks,
        (⟨c_i i, g, A_i i, B_i i, X_i i, Z⟩ : TwoBlockMILP (m_i i) (n_i i) d).valueFun
          z (fun r ↦ lam (blockRowEquiv m_i ⟨i, r⟩)) rho := by
  rw [TwoBlockMILP.valueFun_def]
  exact block_sInf_eq_sum hXne hXcp
    (fun i ↦ (blockSubMILP A_i B_i c_i g X_i Z i).continuous_value_inner z _ rho)
    (fun x ↦ (blockAngularMILP_split_sums x z lam rho).1)

/-- For block-angular MILPs with nonempty compact block sets `X_i`, `alRelaxFun` decomposes as the
sum of the `P_blocks` independent block relaxation functions. -/
theorem blockAngularMILP_alRelaxFun_eq_sum (hXne : ∀ i, (X_i i).Nonempty)
    (hXcp : ∀ i, IsCompact (X_i i)) (z : Fin d → ℝ) (mu : Fin (∑ i, m_i i) → ℝ) (beta : ℝ) :
    (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).alRelaxFun z mu beta =
      ∑ i : Fin P_blocks,
        (⟨c_i i, g, A_i i, B_i i, X_i i, Z⟩ : TwoBlockMILP (m_i i) (n_i i) d).alRelaxFun
          z (fun r ↦ mu (blockRowEquiv m_i ⟨i, r⟩)) beta := by
  rw [TwoBlockMILP.alRelaxFun_def]
  exact block_sInf_eq_sum hXne hXcp
    (fun i ↦ (blockSubMILP A_i B_i c_i g X_i Z i).continuous_alRelax_inner z _ beta)
    (fun x ↦ (blockAngularMILP_split_sums x z mu beta).2)

/-- Equivalence between `LinearProgramming.IsBlockAngularPrimalFeasible` (with zero linking-row
block) and vanishing coupling residual together with nonnegativity on `blockAngularMILP`. -/
theorem blockAngularMILP_isBlockAngularPrimalFeasible_iff (x : Fin (∑ i, n_i i) → ℝ)
    (z : Fin d → ℝ) :
    LinearProgramming.IsBlockAngularPrimalFeasible
        (fun i ↦ (A_i i).map (Rat.cast : ℚ → ℝ)) (fun i ↦ (B_i i).map (Rat.cast : ℚ → ℝ))
        (0 : ∀ i, Matrix (Fin 0) (Fin (n_i i)) ℝ) (0 : Matrix (Fin 0) (Fin d) ℝ)
        (0 : Fin 0 → ℝ) (0 : ∀ i, Fin (m_i i) → ℝ)
        z (fun i j ↦ x (blockColEquiv n_i ⟨i, j⟩)) ↔
      (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).residual x z = 0 ∧
        (∀ j, 0 ≤ z j) ∧ (∀ j, 0 ≤ x j) := by
  rw [LinearProgramming.isBlockAngularPrimalFeasible_iff]
  have hlink : (0 : Matrix (Fin 0) (Fin d) ℝ) *ᵥ z +
      (∑ i : Fin P_blocks, (0 : Matrix (Fin 0) (Fin (n_i i)) ℝ) *ᵥ
        fun j ↦ x (blockColEquiv n_i ⟨i, j⟩)) = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
  have hres : (∀ i : Fin P_blocks, (B_i i).map (Rat.cast : ℚ → ℝ) *ᵥ z +
      (A_i i).map (Rat.cast : ℚ → ℝ) *ᵥ (fun j ↦ x (blockColEquiv n_i ⟨i, j⟩)) = 0) ↔
      (blockAngularMILP m_i n_i d A_i B_i c_i g X_i Z).residual x z = 0 := by
    refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
    · ext row; obtain ⟨⟨i, r⟩, rfl⟩ := (blockRowEquiv m_i).surjective row
      rw [blockAngularMILP_residual_apply, Pi.add_apply, Pi.zero_apply, add_comm]
      exact congrFun (h i) r
    · ext r; have hr := congrFun h (blockRowEquiv m_i ⟨i, r⟩)
      rw [blockAngularMILP_residual_apply, Pi.add_apply, Pi.zero_apply, add_comm] at hr; exact hr
  have hx_nonneg : (∀ i j, 0 ≤ x (blockColEquiv n_i ⟨i, j⟩)) ↔ ∀ j, 0 ≤ x j :=
    ⟨fun h j ↦ let ⟨⟨i, k⟩, hk⟩ := (blockColEquiv n_i).surjective j; hk ▸ h i k, fun h _ _ ↦ h _⟩
  simp only [hlink, true_and, Pi.zero_apply, hres, hx_nonneg]

end BlockAngularAPI
end BlockAngular
end Papers.arxiv_2102_11980
