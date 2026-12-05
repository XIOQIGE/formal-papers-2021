module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Om Aggrawal, Jan Modersitzki, "Hessian
   Initialization Strategies for L-BFGS Solving Non-linear Inverse Problems", arXiv:2103.10010,
   https://arxiv.org/abs/2103.10010. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothNewton
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2103_10010.QuasiNewton
public import Papers.arxiv_2103_10010.ScalingFactors

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Secant-Based Hessian Initialization and Regularizer-Equipped $\ell$-BFGS Algorithms

This module formalizes under standard Lean axioms the search-direction scaling analysis,
composite-objective discrepancy witnesses, secant-based Hessian initialization routine, and
curvature-guarded $\ell$-BFGS iteration with Armijo backtracking line search on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

* **Zero-regularization Oren–Luenberger duality and search-direction spectral geometry**:
  `Papers.arxiv_2103_10010.tauDpUnconstrained_zero_reg_eq_inv_orenLuenbergerLSp`,
  `Papers.arxiv_2103_10010.tauDzUnconstrained_zero_reg_eq_inv_orenLuenbergerLSy`,
  `Papers.arxiv_2103_10010.tauDpUnconstrained_zero_reg_mul_orenLuenbergerLSp`,
  `Papers.arxiv_2103_10010.tauDzUnconstrained_zero_reg_mul_orenLuenbergerLSy`,
  `Papers.arxiv_2103_10010.regInitSearchDir`,
  `Papers.arxiv_2103_10010.norm_regInitSearchDir_bounds`,
  `Papers.arxiv_2103_10010.norm_regInitSearchDir_strictAnti`,
  `Papers.arxiv_2103_10010.simpleScaledSearchDir_unit_eq`,
  `Papers.arxiv_2103_10010.simpleScaledSearchDir_unit_mem_sphere`,
  `Papers.arxiv_2103_10010.regInitSearchDir_pos_collinear_iff_eigenvector`.
* **Standing-assumption-packaged geometric-mean discrepancy counterexamples**:
  `Papers.arxiv_2103_10010.erratum_eq_gm_clamped_ne_closed_form`,
  `Papers.arxiv_2103_10010.erratum_eq_gm_upper_bound_counterexample`.
* **Secant-based Hessian initialization routine**:
  `Papers.arxiv_2103_10010.InitScheme`,
  `Papers.arxiv_2103_10010.selectTau`, `Papers.arxiv_2103_10010.le_selectTau`,
  `Papers.arxiv_2103_10010.abs_tauDp_le_abs_selectTau`,
  `Papers.arxiv_2103_10010.selectTau_mem_Icc_of_inner_pos`,
  `Papers.arxiv_2103_10010.algoHInitTau`, `Papers.arxiv_2103_10010.le_algoHInitTau`,
  `Papers.arxiv_2103_10010.algoHInitHessian`,
  `Papers.arxiv_2103_10010.posDef_algoHInitHessian_practical`,
  `Papers.arxiv_2103_10010.posDef_algoHInitHessian_exact`.
* **Regularizer-initialized $\ell$-BFGS iteration, Armijo backtracking, and `Fin 2` witness**:
  `Papers.arxiv_2103_10010.LBFGSState`, `Papers.arxiv_2103_10010.LBFGSState.init`,
  `Papers.arxiv_2103_10010.algoLBFGSInitHessian`,
  `Papers.arxiv_2103_10010.algoLBFGSInvHessian`,
  `Papers.arxiv_2103_10010.algoLBFGSSearchDir`,
  `Papers.arxiv_2103_10010.algoLBFGSSearchDir_eq_neg_euclideanLin`,
  `Papers.arxiv_2103_10010.algoLBFGSStep`, `Papers.arxiv_2103_10010.algoLBFGSIter`,
  `Papers.arxiv_2103_10010.length_history_algoLBFGSIter_le`,
  `Papers.arxiv_2103_10010.forall_curv_history_algoLBFGSIter`,
  `Papers.arxiv_2103_10010.posDef_algoLBFGSInitHessian_iter`,
  `Papers.arxiv_2103_10010.posDef_algoLBFGSInvHessian_iter`,
  `Papers.arxiv_2103_10010.inner_gradient_algoLBFGSSearchDir_iter_lt_zero`,
  `Papers.arxiv_2103_10010.armijoStepLen`, `Papers.arxiv_2103_10010.algoLBFGSArmijoStepLen`,
  `Papers.arxiv_2103_10010.objective_algoLBFGSIter_armijo_le`,
  `Papers.arxiv_2103_10010.antitone_objective_algoLBFGSIter_armijo`,
  `Papers.arxiv_2103_10010.objective_algoLBFGSIter_armijo_lt_of_gradient_ne_zero`,
  `Papers.arxiv_2103_10010.exists_algoLBFGS_finTwo_witness`.

## Source correspondence

Anchored to `02-initmethods.tex` and
`03-experiments.tex`:
* `02-initmethods.tex` (lines 88–96, remarks on scaling parameters, inverse-Hessian Oren–Luenberger
  duality when $A_k = 0$, angle invariance of scalar scaling vs. eigenvector characterization of
  $(\tau I + A)^{-1} g$, and inverse dependence of step length on $\tau$):
  `tauDpUnconstrained_zero_reg_eq_inv_orenLuenbergerLSp`,
  `tauDzUnconstrained_zero_reg_eq_inv_orenLuenbergerLSy`, `regInitSearchDir`,
  `norm_regInitSearchDir_bounds`, `norm_regInitSearchDir_strictAnti`,
  `simpleScaledSearchDir_unit_eq`, `regInitSearchDir_pos_collinear_iff_eigenvector`.
* `` (`02-initmethods.tex`, lines 123–150): `InitScheme`, `selectTau`,
  `le_selectTau`, `abs_tauDp_le_abs_selectTau`, `selectTau_mem_Icc_of_inner_pos`, `algoHInitTau`,
  `algoHInitHessian`, `posDef_algoHInitHessian_practical`, `posDef_algoHInitHessian_exact`.
* `` (`02-initmethods.tex`, lines 103–119) and `03-experiments.tex` (line 41,
  curvature-guarded history update and Armijo backtracking line search): `LBFGSState`,
  `algoLBFGSInitHessian`, `algoLBFGSInvHessian`, `algoLBFGSSearchDir`, `algoLBFGSStep`,
  `algoLBFGSIter`, `armijoStepLen`, `algoLBFGSArmijoStepLen`,
  `objective_algoLBFGSIter_armijo_le`, `objective_algoLBFGSIter_armijo_lt_of_gradient_ne_zero`,
  `exists_algoLBFGS_finTwo_witness`.

## Formalization Notes

* `` (`02-initmethods.tex:83`): `erratum_eq_gm_clamped_ne_closed_form` packages the
  discrepancy between $\max\{(\tau^{\mathrm{Dp}} \tau^{\mathrm{Dz}})^{1/2}, \tau_{\min}\}$ and
  $\max\{(\|z\|^2 / \|p\|^2)^{1/2}, \tau_{\min}\}$ on $\mathbb{R}^2$ with an explicit SPSD
  regularizer Hessian $A = \mathrm{diag}(0, 1)$, $\tau_{\min} = \varepsilon - \mu_{\min}(A) =
  10^{-6}$, $p^\top y > 0$, and $p^\top z > 0$.
* `` (`02-initmethods.tex:85`): `erratum_eq_gm_upper_bound_counterexample` packages
  the failure of $\tau^{\mathrm{GM}} \le |\tau^{\mathrm{Dz}}|$ on $\mathbb{R}^2$ with an explicit
  SPD regularizer Hessian $A = (4 + 10^{-6}) I_2$, strict BFGS curvature $p^\top y > 0$, and
  non-zero modified secant inner product $p^\top z = -3 \ne 0$, under both the exact spectral
  safeguard $\tau_{\min} = \varepsilon - \mu_{\min}(A) = -4$ and the practical safeguard
  $\tau_{\min} = \varepsilon = 10^{-6}$.
-/

@[expose] public section

open Filter InnerProductSpace Matrix Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2103_10010

/-! ### 1. Oren–Luenberger Duality and Search-Direction Spectral Geometry -/

section SearchDirectionScaling

variable {n : ℕ}

/-- When the regularizer Hessian vanishes ($A = 0$), the unconstrained primal direct-Hessian
scaling ratio `tauDpUnconstrained` equals the reciprocal of the Oren–Luenberger inverse-Hessian
scaling factor `orenLuenbergerLSp`. -/
theorem tauDpUnconstrained_zero_reg_eq_inv_orenLuenbergerLSp
    (p y : EuclideanSpace ℝ (Fin n)) :
    tauDpUnconstrained p (modifiedSecantVec (0 : Matrix (Fin n) (Fin n) ℝ) p y) =
      (orenLuenbergerLSp p y)⁻¹ := by
  rw [modifiedSecantVec_zero_matrix, tauDpUnconstrained_def, orenLuenbergerLSp_def, inv_div,
    real_inner_comm p y]

/-- When the regularizer Hessian vanishes ($A = 0$), the unconstrained dual direct-Hessian scaling
ratio `tauDzUnconstrained` equals the reciprocal of the Oren–Luenberger inverse-Hessian scaling
factor `orenLuenbergerLSy`. -/
theorem tauDzUnconstrained_zero_reg_eq_inv_orenLuenbergerLSy
    (p y : EuclideanSpace ℝ (Fin n)) :
    tauDzUnconstrained p (modifiedSecantVec (0 : Matrix (Fin n) (Fin n) ℝ) p y) =
      (orenLuenbergerLSy p y)⁻¹ := by
  rw [modifiedSecantVec_zero_matrix, tauDzUnconstrained_def, orenLuenbergerLSy_def, inv_div,
    real_inner_comm p y]

/-- Exact multiplicative duality `tauDpUnconstrained * orenLuenbergerLSp = 1` at zero
regularization whenever $\langle p, y \rangle \ne 0$. -/
theorem tauDpUnconstrained_zero_reg_mul_orenLuenbergerLSp {p y : EuclideanSpace ℝ (Fin n)}
    (hpy : ⟪p, y⟫_ℝ ≠ 0) :
    tauDpUnconstrained p (modifiedSecantVec (0 : Matrix (Fin n) (Fin n) ℝ) p y) *
      orenLuenbergerLSp p y = 1 := by
  have hp : p ≠ 0 := fun hp0 ↦ hpy (by rw [hp0, inner_zero_left])
  have hpp : ⟪p, p⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hp)).ne'
  have hyp : ⟪y, p⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
  rw [tauDpUnconstrained_zero_reg_eq_inv_orenLuenbergerLSp]
  exact inv_mul_cancel₀ (div_ne_zero hpp hyp)

/-- Exact multiplicative duality `tauDzUnconstrained * orenLuenbergerLSy = 1` at zero
regularization whenever $\langle p, y \rangle \ne 0$. -/
theorem tauDzUnconstrained_zero_reg_mul_orenLuenbergerLSy {p y : EuclideanSpace ℝ (Fin n)}
    (hpy : ⟪p, y⟫_ℝ ≠ 0) :
    tauDzUnconstrained p (modifiedSecantVec (0 : Matrix (Fin n) (Fin n) ℝ) p y) *
      orenLuenbergerLSy p y = 1 := by
  have hy : y ≠ 0 := fun hy0 ↦ hpy (by rw [hy0, inner_zero_right])
  have hyy : ⟪y, y⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hy)).ne'
  have hyp : ⟪y, p⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
  rw [tauDzUnconstrained_zero_reg_eq_inv_orenLuenbergerLSy]
  exact inv_mul_cancel₀ (div_ne_zero hyp hyy)

/-- Initial preconditioned search direction $d = -(\tau I + A)^{-1} g$ associated with the
regularizer-augmented initial Hessian $B_0 = \tau I + A$ and gradient $g \in \mathbb{R}^n$. -/
noncomputable def regInitSearchDir (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -Optimization.euclideanLin (regInitHessian τ A)⁻¹ g

/-- Definitional unfolding of `regInitSearchDir`. -/
theorem regInitSearchDir_def (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    regInitSearchDir τ A g = -Optimization.euclideanLin (regInitHessian τ A)⁻¹ g := rfl

/-- Vanishing of `regInitSearchDir` at a zero gradient. -/
@[simp, grind =]
theorem regInitSearchDir_zero_grad (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    regInitSearchDir τ A 0 = 0 := by
  simp [regInitSearchDir_def]

/-- When `regInitHessian τ A` is positive definite, `regInitSearchDir τ A g` solves the symmetric
positive-definite linear system $(\tau I + A) d = -g$. -/
theorem euclideanLin_regInitHessian_regInitSearchDir {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hB : (regInitHessian τ A).PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    Optimization.euclideanLin (regInitHessian τ A) (regInitSearchDir τ A g) = -g := by
  rw [regInitSearchDir_def, map_neg, Optimization.euclideanLin_euclideanLin_inv_of_posDef hB]

/-- Spectral coordinate formula for the inverse regularizer-augmented Hessian in the orthonormal
eigenbasis of a symmetric matrix $A$: when $-\mu_{\min}(A) < \tau$, the squared norm of
`regInitSearchDir τ A g` expands as $\sum_i (\langle b_i, g \rangle / (\tau + \lambda_i))^2$. -/
private lemma norm_sq_regInitSearchDir_eq_sum_eigenbasis [NeZero n] {τ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hτ : -hA.minEigenvalue < τ)
    (g : EuclideanSpace ℝ (Fin n)) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let b := hH.eigenvectorBasis
    ‖g‖ ^ 2 = ∑ i : Fin n, (b.repr g i) ^ 2 ∧
      ‖regInitSearchDir τ A g‖ ^ 2 =
        ∑ i : Fin n, (b.repr g i) ^ 2 / (τ + hH.eigenvalues i) ^ 2 := by
  intro hH b
  have hPD : (regInitHessian τ A).PosDef := (posDef_regInitHessian_iff τ hA).mpr hτ
  have hBinv_sym : (regInitHessian τ A)⁻¹.IsSymm := hPD.inv.isSymm_real
  have hnorm_g : ‖g‖ ^ 2 = ∑ i : Fin n, (b.repr g i) ^ 2 := by
    rw [← b.repr.norm_map g, EuclideanSpace.real_norm_sq_eq]
  have heig_ge : ∀ i : Fin n, hA.minEigenvalue ≤ hH.eigenvalues i := fun i ↦ by
    rw [Matrix.IsSymm.minEigenvalue_def]
    exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  have hrepr_inv : ∀ i : Fin n,
      b.repr (Optimization.euclideanLin (regInitHessian τ A)⁻¹ g) i =
        (τ + hH.eigenvalues i)⁻¹ * b.repr g i := by
    intro i
    have hAb : Optimization.euclideanLin A (b i) = hH.eigenvalues i • b i := by
      ext j
      rw [Optimization.euclideanLin_ofLp, hH.mulVec_eigenvectorBasis i]
      rfl
    have hBb : Optimization.euclideanLin (regInitHessian τ A) (b i) =
        (τ + hH.eigenvalues i) • b i := by
      rw [euclideanLin_regInitHessian, hAb, add_smul]
    have hpos_i : 0 < τ + hH.eigenvalues i := by linarith [heig_ge i]
    have hinv_bi : Optimization.euclideanLin (regInitHessian τ A)⁻¹ (b i) =
        (τ + hH.eigenvalues i)⁻¹ • b i :=
      Optimization.euclideanLin_inv_of_eigenvector hPD hpos_i.ne' hBb
    rw [b.repr_apply_apply, Optimization.inner_euclideanLin_symm hBinv_sym, hinv_bi,
      real_inner_smul_left, ← b.repr_apply_apply]
  refine ⟨hnorm_g, ?_⟩
  rw [regInitSearchDir_def, norm_neg, ← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hrepr_inv i, mul_pow, inv_pow, inv_mul_eq_div]

/-- Two-sided spectral step-length bounds for `regInitSearchDir`: for any symmetric regularizer
Hessian $A$ and any $\tau > -\mu_{\min}(A)$,
$\|g\| / (\tau + \mu_{\max}(A)) \le \|d(\tau)\| \le \|g\| / (\tau + \mu_{\min}(A))$. -/
theorem norm_regInitSearchDir_bounds {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hτ : -hA.minEigenvalue < τ) (g : EuclideanSpace ℝ (Fin n)) :
    ‖g‖ / (τ + hA.maxEigenvalue) ≤ ‖regInitSearchDir τ A g‖ ∧
      ‖regInitSearchDir τ A g‖ ≤ ‖g‖ / (τ + hA.minEigenvalue) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hg0 : g = 0 := Subsingleton.elim _ _
    simp [hg0]
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨hnorm_g, hnorm_d⟩ := norm_sq_regInitSearchDir_eq_sum_eigenbasis hA hτ g
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let b := hH.eigenvectorBasis
    have hlo_pos : 0 < τ + hA.minEigenvalue := by linarith
    have hmin_le_max : hA.minEigenvalue ≤ hA.maxEigenvalue := hA.minEigenvalue_le_maxEigenvalue
    have hhi_pos : 0 < τ + hA.maxEigenvalue := by linarith
    have heig_lo : ∀ i : Fin n, hA.minEigenvalue ≤ hH.eigenvalues i := fun i ↦ by
      rw [Matrix.IsSymm.minEigenvalue_def]
      exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    have heig_hi : ∀ i : Fin n, hH.eigenvalues i ≤ hA.maxEigenvalue := fun i ↦ by
      rw [Matrix.IsSymm.maxEigenvalue_def]
      exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    have hsq_lo : (‖g‖ / (τ + hA.maxEigenvalue)) ^ 2 ≤ ‖regInitSearchDir τ A g‖ ^ 2 := by
      rw [div_pow, hnorm_g, hnorm_d, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpos_i : 0 < τ + hH.eigenvalues i := by linarith [heig_lo i]
      have hle_i : (τ + hH.eigenvalues i) ^ 2 ≤ (τ + hA.maxEigenvalue) ^ 2 :=
        pow_le_pow_left₀ hpos_i.le (by linarith [heig_hi i]) 2
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos_i) hle_i
    have hsq_hi : ‖regInitSearchDir τ A g‖ ^ 2 ≤ (‖g‖ / (τ + hA.minEigenvalue)) ^ 2 := by
      rw [div_pow, hnorm_g, hnorm_d, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_i : (τ + hA.minEigenvalue) ^ 2 ≤ (τ + hH.eigenvalues i) ^ 2 :=
        pow_le_pow_left₀ hlo_pos.le (by linarith [heig_lo i]) 2
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hlo_pos) hle_i
    exact ⟨(sq_le_sq₀ (div_nonneg (norm_nonneg g) hhi_pos.le) (norm_nonneg _)).mp hsq_lo,
      (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg g) hlo_pos.le)).mp hsq_hi⟩

/-- Strict inverse monotonicity of the search-direction length in the scaling parameter $\tau$:
for symmetric $A$, $-\mu_{\min}(A) < \tau_1 < \tau_2$, and nonzero gradient $g \ne 0$,
$\|\mathrm{regInitSearchDir}(\tau_2, A, g)\| < \|\mathrm{regInitSearchDir}(\tau_1, A, g)\|$. -/
theorem norm_regInitSearchDir_strictAnti {τ₁ τ₂ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hτ₁ : -hA.minEigenvalue < τ₁) (h12 : τ₁ < τ₂)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ‖regInitSearchDir τ₂ A g‖ < ‖regInitSearchDir τ₁ A g‖ := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hg (Subsingleton.elim _ _)
  have : NeZero n := ⟨hn⟩
  have hτ₂ : -hA.minEigenvalue < τ₂ := hτ₁.trans h12
  obtain ⟨hnorm_g, hnorm_d1⟩ := norm_sq_regInitSearchDir_eq_sum_eigenbasis hA hτ₁ g
  obtain ⟨_, hnorm_d2⟩ := norm_sq_regInitSearchDir_eq_sum_eigenbasis hA hτ₂ g
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let b := hH.eigenvectorBasis
  have heig_lo : ∀ i : Fin n, hA.minEigenvalue ≤ hH.eigenvalues i := fun i ↦ by
    rw [Matrix.IsSymm.minEigenvalue_def]
    exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  have hex_i : ∃ i₀ : Fin n, b.repr g i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hg_sq : ‖g‖ ^ 2 = 0 := by
      rw [hnorm_g]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_pow two_ne_zero]
    exact (norm_pos_iff.mpr hg).ne' (sq_eq_zero_iff.mp hg_sq)
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hsq_lt : ‖regInitSearchDir τ₂ A g‖ ^ 2 < ‖regInitSearchDir τ₁ A g‖ ^ 2 := by
    rw [hnorm_d2, hnorm_d1]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have h1_pos : 0 < τ₁ + hH.eigenvalues i := by linarith [heig_lo i]
      have hle : (τ₁ + hH.eigenvalues i) ^ 2 ≤ (τ₂ + hH.eigenvalues i) ^ 2 :=
        pow_le_pow_left₀ h1_pos.le (by linarith) 2
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h1_pos) hle
    · have h1_pos : 0 < τ₁ + hH.eigenvalues i₀ := by linarith [heig_lo i₀]
      have h2_pos : 0 < τ₂ + hH.eigenvalues i₀ := by linarith [heig_lo i₀]
      have hlt : (τ₁ + hH.eigenvalues i₀) ^ 2 < (τ₂ + hH.eigenvalues i₀) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) h1_pos.le two_ne_zero
      exact (div_lt_div_iff_of_pos_left (sq_pos_of_ne_zero hi₀)
        (sq_pos_of_pos h2_pos) (sq_pos_of_pos h1_pos)).mpr hlt
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt

/-- Simple positive scalar Hessian scaling $d = -(\sigma g)$ ($\sigma > 0$) preserves the
normalized search direction identically, changing only the step length while leaving the angle
unchanged. -/
theorem simpleScaledSearchDir_unit_eq {σ : ℝ} (hσ : 0 < σ)
    (g : EuclideanSpace ℝ (Fin n)) :
    ‖-(σ • g)‖⁻¹ • (-(σ • g)) = -‖g‖⁻¹ • g := by
  have hscalar : (σ * ‖g‖)⁻¹ * σ = ‖g‖⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hσ.ne', one_mul]
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hσ.le, smul_neg, smul_smul, hscalar, neg_smul]

/-- For every $\sigma > 0$ and $g \ne 0$, the unit-normalized simple-scaled search direction lies
on the unit sphere and equals $-\|g\|^{-1} g$. -/
theorem simpleScaledSearchDir_unit_mem_sphere {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ‖-(σ • g)‖⁻¹ • (-(σ • g)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      ‖-(σ • g)‖⁻¹ • (-(σ • g)) = -‖g‖⁻¹ • g := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  refine ⟨?_, simpleScaledSearchDir_unit_eq hσ g⟩
  rw [simpleScaledSearchDir_unit_eq hσ g, Metric.mem_sphere, dist_zero_right, neg_smul, norm_neg,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']

/-- **Angle vs. Eigenvector Characterization for Regularizer-Initialized Search Directions**:
for symmetric $A$, $-\mu_{\min}(A) < \tau_1 < \tau_2$, and nonzero gradient $g \ne 0$, the search
directions `regInitSearchDir τ₁ A g` and `regInitSearchDir τ₂ A g` are positively collinear if and
only if $g$ is an eigenvector of $A$. Consequently, tuning $\tau$ strictly rotates the search
direction whenever $g$ is not an eigenvector of $A$. -/
theorem regInitSearchDir_pos_collinear_iff_eigenvector {τ₁ τ₂ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hτ₁ : -hA.minEigenvalue < τ₁)
    (h12 : τ₁ < τ₂) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    (∃ c : ℝ, 0 < c ∧ regInitSearchDir τ₁ A g = c • regInitSearchDir τ₂ A g) ↔
      ∃ μ : ℝ, Optimization.euclideanLin A g = μ • g := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hg (Subsingleton.elim _ _)
  have : NeZero n := ⟨hn⟩
  have hPD₁ : (regInitHessian τ₁ A).PosDef := (posDef_regInitHessian_iff τ₁ hA).mpr hτ₁
  have hPD₂ : (regInitHessian τ₂ A).PosDef :=
    (posDef_regInitHessian_iff τ₂ hA).mpr (hτ₁.trans h12)
  constructor
  · rintro ⟨c, _, hcol⟩
    set d₂ := regInitSearchDir τ₂ A g
    have hd₂_eq : Optimization.euclideanLin (regInitHessian τ₂ A) d₂ = -g :=
      euclideanLin_regInitHessian_regInitSearchDir hPD₂ g
    have hd₁_eq : c • Optimization.euclideanLin (regInitHessian τ₁ A) d₂ = -g := by
      rw [← map_smul, ← hcol]
      exact euclideanLin_regInitHessian_regInitSearchDir hPD₁ g
    have hcomb : (c - 1) • Optimization.euclideanLin A d₂ = (τ₂ - c * τ₁) • d₂ := by
      have heq : c • Optimization.euclideanLin (regInitHessian τ₁ A) d₂ =
          Optimization.euclideanLin (regInitHessian τ₂ A) d₂ := hd₁_eq.trans hd₂_eq.symm
      rw [euclideanLin_regInitHessian, euclideanLin_regInitHessian, smul_add, smul_smul] at heq
      calc (c - 1) • Optimization.euclideanLin A d₂
          = c • Optimization.euclideanLin A d₂ - Optimization.euclideanLin A d₂ := by
            rw [sub_smul, one_smul]
        _ = ((c * τ₁) • d₂ + c • Optimization.euclideanLin A d₂) -
              ((c * τ₁) • d₂ + Optimization.euclideanLin A d₂) := by abel
        _ = (τ₂ • d₂ + Optimization.euclideanLin A d₂) -
              ((c * τ₁) • d₂ + Optimization.euclideanLin A d₂) := by rw [heq]
        _ = τ₂ • d₂ - (c * τ₁) • d₂ := by abel
        _ = (τ₂ - c * τ₁) • d₂ := (sub_smul τ₂ (c * τ₁) d₂).symm
    have hc1 : c - 1 ≠ 0 := by
      intro hc0
      have hc_eq : c = 1 := sub_eq_zero.mp hc0
      rw [hc_eq, sub_self, zero_smul, one_mul] at hcomb
      have hd₂_zero : d₂ = 0 :=
        (smul_eq_zero.mp hcomb.symm).resolve_left (sub_ne_zero.mpr h12.ne')
      rw [hd₂_zero, map_zero] at hd₂_eq
      exact hg (neg_eq_zero.mp hd₂_eq.symm)
    let μ : ℝ := (τ₂ - c * τ₁) / (c - 1)
    have hAd₂ : Optimization.euclideanLin A d₂ = μ • d₂ := by
      calc Optimization.euclideanLin A d₂
          = (c - 1)⁻¹ • ((c - 1) • Optimization.euclideanLin A d₂) := by
            rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
        _ = μ • d₂ := by
            rw [hcomb, smul_smul]
            simp only [μ, div_eq_inv_mul]
    refine ⟨μ, ?_⟩
    have hneg_g : g = -((τ₂ + μ) • d₂) := by
      have h1 : Optimization.euclideanLin (regInitHessian τ₂ A) d₂ = (τ₂ + μ) • d₂ := by
        rw [euclideanLin_regInitHessian, hAd₂, add_smul]
      rw [hd₂_eq] at h1
      exact neg_eq_iff_eq_neg.mp h1
    rw [hneg_g, map_neg, map_smul, hAd₂, smul_neg, smul_comm]
  · rintro ⟨μ, heig⟩
    have hg_ofLp_ne : g.ofLp ≠ 0 := fun h0 ↦ hg (WithLp.ofLp_injective 2 h0)
    have heig_mv : A *ᵥ g.ofLp = μ • g.ofLp := by
      simpa only [Optimization.euclideanLin_ofLp, WithLp.ofLp_smul] using
        congr_arg WithLp.ofLp heig
    have hμ_ge : hA.minEigenvalue ≤ μ :=
      (hA.eigenvalue_mem_Icc_of_mulVec_eq_smul hg_ofLp_ne heig_mv).1
    have hτ₁μ : 0 < τ₁ + μ := by linarith
    have hτ₂μ : 0 < τ₂ + μ := by linarith
    have hB₁g : Optimization.euclideanLin (regInitHessian τ₁ A) g = (τ₁ + μ) • g := by
      rw [euclideanLin_regInitHessian, heig, add_smul]
    have hB₂g : Optimization.euclideanLin (regInitHessian τ₂ A) g = (τ₂ + μ) • g := by
      rw [euclideanLin_regInitHessian, heig, add_smul]
    have hd₁ : regInitSearchDir τ₁ A g = -(τ₁ + μ)⁻¹ • g := by
      rw [regInitSearchDir_def, Optimization.euclideanLin_inv_of_eigenvector hPD₁ hτ₁μ.ne' hB₁g,
        neg_smul]
    have hd₂ : regInitSearchDir τ₂ A g = -(τ₂ + μ)⁻¹ • g := by
      rw [regInitSearchDir_def, Optimization.euclideanLin_inv_of_eigenvector hPD₂ hτ₂μ.ne' hB₂g,
        neg_smul]
    refine ⟨(τ₂ + μ) / (τ₁ + μ), div_pos hτ₂μ hτ₁μ, ?_⟩
    rw [hd₁, hd₂, smul_smul]
    congr 1
    field_simp [hτ₁μ.ne', hτ₂μ.ne']

end SearchDirectionScaling

/-! ### 2. Standing-Assumption-Packaged Geometric-Mean Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Standing-assumption-packaged counterexample on $\mathbb{R}^2$ demonstrating that with the
symmetric positive-semidefinite regularizer Hessian $A = \mathrm{diag}(0, 1)$, tolerance
$\varepsilon = 10^{-6}$, spectral threshold $\tau_{\min} = \varepsilon - \mu_{\min}(A) =
\varepsilon$, strict BFGS curvature $\langle p, y \rangle > 0$, and positive modified curvature
$\langle p, z \rangle > 0$ ($z = y - A p$), the clamped-product expression
`tauGMFromClamped p z ε` and the closed-form norm-ratio expression `tauGM p z ε` are strictly
unequal. -/
theorem erratum_eq_gm_clamped_ne_closed_form :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let hA_psd : A.PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 6
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![49 * 10 ^ 6, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![36, 48]
    let z : EuclideanSpace ℝ (Fin 2) := modifiedSecantVec A p y
    A.PosSemidef ∧
      spdThreshold ε hA_psd.isHermitian.isSymm = ε ∧
      0 < ⟪p, y⟫_ℝ ∧
      0 < ⟪p, z⟫_ℝ ∧
      tauGMFromClamped p z ε ≠ tauGM p z ε := by
  intro A hA_psd ε p y z
  have hmin : hA_psd.isHermitian.isSymm.minEigenvalue = 0 := by
    refine le_antisymm ?_ ?_
    · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num at this
      have heig : A *ᵥ ![1, 0] = (0 : ℝ) • ![1, 0] := by
        ext i; fin_cases i <;> simp [A, Matrix.mulVec_diagonal]
      exact (hA_psd.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
    · refine hA_psd.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      rw [zero_mul]
      simpa only [star_trivial] using hA_psd.dotProduct_mulVec_nonneg c
  have hspd : spdThreshold ε hA_psd.isHermitian.isSymm = ε := by
    rw [spdThreshold_def, hmin, sub_zero]
  have hAp : Optimization.euclideanLin A p = 0 := by
    ext i
    fin_cases i <;> simp [A, p, Optimization.euclideanLin_diagonal]
  have hzy : z = y := by
    change modifiedSecantVec A p y = y
    rw [modifiedSecantVec_def, hAp, sub_zero]
  obtain ⟨hpy_pos, _, _, hne⟩ := tauGMFromClamped_ne_tauGM_finTwo
  exact ⟨hA_psd, hspd, hpy_pos, hzy ▸ hpy_pos, hzy ▸ hne⟩

/-- Standing-assumption-packaged counterexample on $\mathbb{R}^2$ demonstrating that with the
symmetric positive-definite regularizer Hessian $A = (4 + 10^{-6}) I_2$, tolerance
$\varepsilon = 10^{-6}$, strict BFGS curvature $\langle p, y \rangle > 0$, and modified secant
vector $z = y - A p$ satisfying $\langle p, z \rangle \ne 0$, the upper bound
$\tau^{\mathrm{GM}} \le |\tau^{\mathrm{Dz}}|$ fails both at the exact spectral threshold
$\tau_{\min} = \varepsilon - \mu_{\min}(A) = -4$ and at the practical safeguard
$\tau_{\min} = \varepsilon$. -/
theorem erratum_eq_gm_upper_bound_counterexample :
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 6
    let A : Matrix (Fin 2) (Fin 2) ℝ := (4 + ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let hA_pd : A.PosDef :=
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num [ε])
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + ε, 4]
    let z : EuclideanSpace ℝ (Fin 2) := modifiedSecantVec A p y
    A.PosDef ∧
      0 < ⟪p, y⟫_ℝ ∧
      ⟪p, z⟫_ℝ ≠ 0 ∧
      spdThreshold ε hA_pd.isHermitian.isSymm = -4 ∧
      |tauDz p z (spdThreshold ε hA_pd.isHermitian.isSymm)| <
        tauGM p z (spdThreshold ε hA_pd.isHermitian.isSymm) ∧
      |tauDz p z ε| < tauGM p z ε := by
  intro ε A hA_pd p y z
  have hmin : hA_pd.isHermitian.isSymm.minEigenvalue = 4 + ε := by
    refine le_antisymm ?_ ?_
    · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num at this
      have heig : A *ᵥ ![1, 0] = (4 + ε) • ![1, 0] := by
        simp [A, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact (hA_pd.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
    · refine hA_pd.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      simp [A, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hspd : spdThreshold ε hA_pd.isHermitian.isSymm = -4 := by
    rw [spdThreshold_def, hmin]; ring
  have hpy_pos : 0 < ⟪p, y⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [p, y, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [ε]
  have hz_eq : z = WithLp.toLp 2 ![-3, 4] := by
    ext i
    fin_cases i
    · simp [z, modifiedSecantVec_def, A, p, y, Optimization.euclideanLin_smul,
        Optimization.euclideanLin_one]
      ring
    · simp [z, modifiedSecantVec_def, A, p, y, Optimization.euclideanLin_smul,
        Optimization.euclideanLin_one]
  obtain ⟨hpz_val, hlt_eps, hlt_neg4⟩ := tauGM_gt_abs_tauDz_finTwo
  have hpz_ne : ⟪p, z⟫_ℝ ≠ 0 := by rw [hz_eq, hpz_val]; norm_num
  refine ⟨hA_pd, hpy_pos, hpz_ne, hspd, ?_, ?_⟩
  · rw [hspd, hz_eq]; exact hlt_neg4
  · rw [hz_eq]; exact hlt_eps

end ErrataCounterexamples

/-! ### 3. Secant-Based Hessian Initialization Routine -/

section AlgoHInit

variable {n : ℕ}

/-- Enumeration of the four proposed secant-based scalar initialization schemes for the
regularizer-augmented initial Hessian $B_0^k = \tau_k I + A_k$: primal ordinary least squares
(`dp`), total least squares (`du`), dual/residual ordinary least squares (`dz`), and geometric mean
regression (`gm`). -/
inductive InitScheme where
  /-- Primal ordinary least squares scaling $\tau^{\mathrm{Dp}}$. -/
  | dp
  /-- Unbiased total least squares scaling $\tau^{\mathrm{Du}}$. -/
  | du
  /-- Dual/residual ordinary least squares scaling $\tau^{\mathrm{Dz}}$. -/
  | dz
  /-- Geometric mean regression scaling $\tau^{\mathrm{GM}}$. -/
  | gm
  deriving DecidableEq, Repr

/-- Unified selector evaluating the safeguarded scaling parameter $\tau_k$ for a chosen
`InitScheme` from the step vector $p$, modified secant vector $z$, and safeguard $\tau_{\min}$. -/
noncomputable def selectTau (scheme : InitScheme) (p z : EuclideanSpace ℝ (Fin n))
    (τ_min : ℝ) : ℝ :=
  match scheme with
  | .dp => tauDp p z τ_min
  | .du => tauDu p z τ_min
  | .dz => tauDz p z τ_min
  | .gm => tauGM p z τ_min

/-- Definitional unfolding of `selectTau`. -/
theorem selectTau_def (scheme : InitScheme) (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    selectTau scheme p z τ_min =
      match scheme with
      | .dp => tauDp p z τ_min
      | .du => tauDu p z τ_min
      | .dz => tauDz p z τ_min
      | .gm => tauGM p z τ_min := rfl

@[simp, grind =]
theorem selectTau_dp (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    selectTau .dp p z τ_min = tauDp p z τ_min := rfl

@[simp, grind =]
theorem selectTau_du (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    selectTau .du p z τ_min = tauDu p z τ_min := rfl

@[simp, grind =]
theorem selectTau_dz (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    selectTau .dz p z τ_min = tauDz p z τ_min := rfl

@[simp, grind =]
theorem selectTau_gm (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    selectTau .gm p z τ_min = tauGM p z τ_min := rfl

/-- Uniform lower-safeguard guarantee $\tau_{\min} \le \mathrm{selectTau}(\mathrm{scheme}, p, z,
\tau_{\min})$ across all four initialization schemes. -/
@[simp, grind <=]
theorem le_selectTau (scheme : InitScheme) (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    τ_min ≤ selectTau scheme p z τ_min := by
  cases scheme
  · exact le_tauDp p z τ_min
  · exact le_tauDu p z τ_min
  · exact le_tauDz p z τ_min
  · exact le_tauGM p z τ_min

/-- Unconditional lower magnitude bound $|\tau^{\mathrm{Dp}}| \le |\mathrm{selectTau}|$ across all
four schemes whenever $\langle p, z \rangle \ne 0$. -/
theorem abs_tauDp_le_abs_selectTau {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0)
    (scheme : InitScheme) (τ_min : ℝ) :
    |tauDp p z τ_min| ≤ |selectTau scheme p z τ_min| := by
  cases scheme
  · exact le_rfl
  · exact abs_tauDp_le_abs_tauDu hpz τ_min
  · exact abs_tauDp_le_abs_tauDz hpz τ_min
  · exact (abs_tauDp_le_tauGM hpz τ_min).trans (le_abs_self _)

/-- Under positive modified curvature $\langle p, z \rangle > 0$, all four initialization schemes
lie in the closed interval $[\tau^{\mathrm{Dp}}, \tau^{\mathrm{Dz}}]$ with
$0 < \tau^{\mathrm{Dp}}$. -/
theorem selectTau_mem_Icc_of_inner_pos {p z : EuclideanSpace ℝ (Fin n)} (hpz : 0 < ⟪p, z⟫_ℝ)
    (scheme : InitScheme) (τ_min : ℝ) :
    selectTau scheme p z τ_min ∈ Set.Icc (tauDp p z τ_min) (tauDz p z τ_min) := by
  obtain ⟨hdp_pos, hdp_le_gm, hgm_le_cl, hcl_le_dz, _⟩ :=
    tauGM_le_abs_tauDz_of_inner_pos hpz τ_min
  have hdp_le_dz : tauDp p z τ_min ≤ tauDz p z τ_min :=
    hdp_le_gm.trans (hgm_le_cl.trans hcl_le_dz)
  have hdz_pos : 0 < tauDz p z τ_min := hdp_pos.trans_le hdp_le_dz
  cases scheme
  · exact ⟨le_rfl, hdp_le_dz⟩
  · have hdu_pos : 0 < tauDu p z τ_min := by
      have hunc_pos : 0 < tauDuUnconstrained p z := by
        rw [tauDuUnconstrained_def]
        exact div_pos (norm_sq_right_sub_tlsLambda_pos hpz.ne') hpz
      exact hunc_pos.trans_le (tauDuUnconstrained_le_tauDu p z τ_min)
    obtain ⟨hlo, hhi⟩ := lemma_tls_bounds hpz.ne' τ_min
    rw [abs_of_pos hdp_pos, abs_of_pos hdu_pos] at hlo
    rw [abs_of_pos hdu_pos, abs_of_pos hdz_pos] at hhi
    exact ⟨hlo, hhi⟩
  · exact ⟨hdp_le_dz, le_rfl⟩
  · exact ⟨hdp_le_gm, hgm_le_cl.trans hcl_le_dz⟩

/-- Iteration-dependent scalar parameter $\tau_k$ of the secant-based Hessian initialization
routine: uses the safeguard $\tau_{\min}$ on the initial iteration $k = 0$ (where no prior secant
pair exists) and `selectTau scheme p (modifiedSecantVec A p y) τ_min` for $k \ge 1$. -/
noncomputable def algoHInitTau (scheme : InitScheme) (τ_min : ℝ) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if k = 0 then τ_min else selectTau scheme p (modifiedSecantVec A p y) τ_min

/-- Definitional unfolding of `algoHInitTau`. -/
theorem algoHInitTau_def (scheme : InitScheme) (τ_min : ℝ) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p y : EuclideanSpace ℝ (Fin n)) :
    algoHInitTau scheme τ_min k A p y =
      if k = 0 then τ_min else selectTau scheme p (modifiedSecantVec A p y) τ_min := rfl

@[simp, grind =]
theorem algoHInitTau_zero (scheme : InitScheme) (τ_min : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    algoHInitTau scheme τ_min 0 A p y = τ_min := rfl

@[simp, grind =]
theorem algoHInitTau_succ (scheme : InitScheme) (τ_min : ℝ) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p y : EuclideanSpace ℝ (Fin n)) :
    algoHInitTau scheme τ_min (k + 1) A p y =
      selectTau scheme p (modifiedSecantVec A p y) τ_min := rfl

/-- Uniform lower-safeguard guarantee $\tau_{\min} \le \mathrm{algoHInitTau}$ at every iteration
$k \in \mathbb{N}$. -/
@[simp, grind <=]
theorem le_algoHInitTau (scheme : InitScheme) (τ_min : ℝ) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p y : EuclideanSpace ℝ (Fin n)) :
    τ_min ≤ algoHInitTau scheme τ_min k A p y := by
  rw [algoHInitTau_def]
  split_ifs
  · exact le_rfl
  · exact le_selectTau scheme p (modifiedSecantVec A p y) τ_min

/-- Strict positivity of `algoHInitTau` whenever $\tau_{\min} > 0$. -/
theorem algoHInitTau_pos (scheme : InitScheme) {τ_min : ℝ} (hτ : 0 < τ_min) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p y : EuclideanSpace ℝ (Fin n)) :
    0 < algoHInitTau scheme τ_min k A p y :=
  hτ.trans_le (le_algoHInitTau scheme τ_min k A p y)

/-- Regularizer-augmented initial Hessian matrix $B_0^k = \tau_k I + A_k$ produced by the
secant-based Hessian initialization routine at iteration $k$. -/
noncomputable def algoHInitHessian (scheme : InitScheme) (τ_min : ℝ) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  regInitHessian (algoHInitTau scheme τ_min k A p y) A

/-- Definitional unfolding of `algoHInitHessian`. -/
theorem algoHInitHessian_def (scheme : InitScheme) (τ_min : ℝ) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p y : EuclideanSpace ℝ (Fin n)) :
    algoHInitHessian scheme τ_min k A p y =
      regInitHessian (algoHInitTau scheme τ_min k A p y) A := rfl

@[simp, grind =]
theorem algoHInitHessian_zero (scheme : InitScheme) (τ_min : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    algoHInitHessian scheme τ_min 0 A p y = regInitHessian τ_min A := rfl

@[simp, grind =]
theorem algoHInitHessian_succ (scheme : InitScheme) (τ_min : ℝ) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (p y : EuclideanSpace ℝ (Fin n)) :
    algoHInitHessian scheme τ_min (k + 1) A p y =
      regInitHessian (selectTau scheme p (modifiedSecantVec A p y) τ_min) A := rfl

/-- Symmetry of `algoHInitHessian` whenever the regularizer Hessian $A$ is symmetric. -/
theorem isSymm_algoHInitHessian (scheme : InitScheme) (τ_min : ℝ) (k : ℕ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (p y : EuclideanSpace ℝ (Fin n)) :
    (algoHInitHessian scheme τ_min k A p y).IsSymm :=
  isSymm_regInitHessian _ hA

/-- **Practical Safeguard SPD Guarantee**: for any symmetric positive-semidefinite regularizer
Hessian $A$ and tolerance $\varepsilon > 0$, setting $\tau_{\min} = \varepsilon$ guarantees that
`algoHInitHessian scheme ε k A p y` is symmetric positive definite at every iteration $k \in
\mathbb{N}$ and for all vectors $p, y \in \mathbb{R}^n$ (without computing $\mu_{\min}(A)$). -/
theorem posDef_algoHInitHessian_practical {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) (scheme : InitScheme) (k : ℕ) (p y : EuclideanSpace ℝ (Fin n)) :
    (algoHInitHessian scheme ε k A p y).PosDef :=
  posDef_regInitHessian_of_posSemidef hA (algoHInitTau_pos scheme hε k A p y)

/-- **Exact Spectral Safeguard SPD Guarantee**: for any symmetric (possibly indefinite) regularizer
Hessian $A$ and tolerance $\varepsilon > 0$, setting $\tau_{\min} = \varepsilon - \mu_{\min}(A)$
(`spdThreshold ε hA`) guarantees that `algoHInitHessian` is symmetric positive definite at every
iteration $k \in \mathbb{N}$ and for all vectors $p, y \in \mathbb{R}^n$. -/
theorem posDef_algoHInitHessian_exact {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {ε : ℝ} (hε : 0 < ε) (scheme : InitScheme) (k : ℕ) (p y : EuclideanSpace ℝ (Fin n)) :
    (algoHInitHessian scheme (spdThreshold ε hA) k A p y).PosDef :=
  posDef_regInitHessian_of_ge_spdThreshold hA hε
    (le_algoHInitTau scheme (spdThreshold ε hA) k A p y)

/-- Uniform $\varepsilon$-coercivity of `algoHInitHessian` under the exact spectral threshold
`spdThreshold ε hA`. -/
theorem rayleigh_algoHInitHessian_exact_ge {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (ε : ℝ) (scheme : InitScheme) (k : ℕ) (p y v : EuclideanSpace ℝ (Fin n)) :
    ε * ‖v‖ ^ 2 ≤
      ⟪v, Optimization.euclideanLin
        (algoHInitHessian scheme (spdThreshold ε hA) k A p y) v⟫_ℝ :=
  rayleigh_regInitHessian_ge_of_ge_spdThreshold hA
    (le_algoHInitTau scheme (spdThreshold ε hA) k A p y) v

end AlgoHInit

/-! ### 4. Regularizer-Initialized $\ell$-BFGS Iteration and Armijo Backtracking -/

section AlgoLBFGS

variable {n : ℕ}

/-- Iteration state of the regularizer-initialized $\ell$-BFGS optimizer on
`EuclideanSpace ℝ (Fin n)`, recording the current iterate `x`, iteration counter `iter`, most recent
displacement `lastStep` and gradient difference `lastGradDiff` (for initializing $B_0^k$), and the
bounded-memory newest-first curvature queue `history` (for the two-loop recursion). -/
@[ext]
structure LBFGSState (n : ℕ) where
  /-- Current iterate $x_k \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current iteration index $k \in \mathbb{N}$. -/
  iter : ℕ
  /-- Previous step vector $p_{k-1} = x_k - x_{k-1}$. -/
  lastStep : EuclideanSpace ℝ (Fin n)
  /-- Previous gradient difference $y_{k-1} = \nabla J(x_k) - \nabla J(x_{k-1})$. -/
  lastGradDiff : EuclideanSpace ℝ (Fin n)
  /-- Bounded-memory newest-first list of curvature pairs $(p_j, y_j)$ satisfying $y_j^\top p_j >
  0$. -/
  history : List ((Fin n → ℝ) × (Fin n → ℝ))

/-- Initial $\ell$-BFGS state at starting guess $x_0 \in \mathbb{R}^n$ ($k = 0$, empty curvature
history). -/
def LBFGSState.init (x₀ : EuclideanSpace ℝ (Fin n)) : LBFGSState n :=
  ⟨x₀, 0, 0, 0, []⟩

/-- Definitional unfolding of `LBFGSState.init`. -/
theorem LBFGSState.init_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    LBFGSState.init x₀ = ⟨x₀, 0, 0, 0, []⟩ := rfl

@[simp, grind =]
theorem LBFGSState.init_x (x₀ : EuclideanSpace ℝ (Fin n)) : (LBFGSState.init x₀).x = x₀ := rfl

@[simp, grind =]
theorem LBFGSState.init_iter (x₀ : EuclideanSpace ℝ (Fin n)) : (LBFGSState.init x₀).iter = 0 := rfl

@[simp, grind =]
theorem LBFGSState.init_lastStep (x₀ : EuclideanSpace ℝ (Fin n)) :
    (LBFGSState.init x₀).lastStep = 0 := rfl

@[simp, grind =]
theorem LBFGSState.init_lastGradDiff (x₀ : EuclideanSpace ℝ (Fin n)) :
    (LBFGSState.init x₀).lastGradDiff = 0 := rfl

@[simp, grind =]
theorem LBFGSState.init_history (x₀ : EuclideanSpace ℝ (Fin n)) :
    (LBFGSState.init x₀).history = [] := rfl

/-- Direct initial Hessian approximation $B_0^k = \tau_k I + A(x_k)$ at state `st`. -/
noncomputable def algoLBFGSInitHessian (scheme : InitScheme) (ε : ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (st : LBFGSState n) : Matrix (Fin n) (Fin n) ℝ :=
  algoHInitHessian scheme ε st.iter (regHess st.x) st.lastStep st.lastGradDiff

/-- Definitional unfolding of `algoLBFGSInitHessian`. -/
theorem algoLBFGSInitHessian_def (scheme : InitScheme) (ε : ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (st : LBFGSState n) :
    algoLBFGSInitHessian scheme ε regHess st =
      algoHInitHessian scheme ε st.iter (regHess st.x) st.lastStep st.lastGradDiff := rfl

@[simp, grind =]
theorem algoLBFGSInitHessian_init (scheme : InitScheme) (ε : ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    algoLBFGSInitHessian scheme ε regHess (LBFGSState.init x₀) =
      regInitHessian ε (regHess x₀) := rfl

/-- Dense inverse $\ell$-BFGS Hessian approximation $H_k$ formed by applying the stored curvature
updates in `st.history` to $(B_0^k)^{-1}$. -/
noncomputable def algoLBFGSInvHessian (scheme : InitScheme) (ε : ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (st : LBFGSState n) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.lbfgsInvMatrix (algoLBFGSInitHessian scheme ε regHess st)⁻¹ st.history

/-- Definitional unfolding of `algoLBFGSInvHessian`. -/
theorem algoLBFGSInvHessian_def (scheme : InitScheme) (ε : ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (st : LBFGSState n) :
    algoLBFGSInvHessian scheme ε regHess st =
      Optimization.lbfgsInvMatrix (algoLBFGSInitHessian scheme ε regHess st)⁻¹ st.history := rfl

@[simp, grind =]
theorem algoLBFGSInvHessian_init (scheme : InitScheme) (ε : ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    algoLBFGSInvHessian scheme ε regHess (LBFGSState.init x₀) =
      (regInitHessian ε (regHess x₀))⁻¹ := rfl

/-- Exact bridge identifying `algoLBFGSInvHessian` with the chronological oldest-to-newest matrix
recursion `lbfgsMatrixRecurrence` on `(algoLBFGSInitHessian scheme ε regHess st)⁻¹`. -/
theorem algoLBFGSInvHessian_eq_lbfgsMatrixRecurrence (scheme : InitScheme) (ε : ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (st : LBFGSState n) :
    algoLBFGSInvHessian scheme ε regHess st =
      lbfgsMatrixRecurrence (algoLBFGSInitHessian scheme ε regHess st)⁻¹
        (st.history.reverse.map fun py ↦ (WithLp.toLp 2 py.1, WithLp.toLp 2 py.2)) := by
  simp [lbfgsMatrixRecurrence_eq_lbfgsInvMatrix, algoLBFGSInvHessian_def, Function.comp_def]

/-- Matrix-free two-loop $\ell$-BFGS search direction $d_k = -H_k \nabla J(x_k)$ initialized with
$(B_0^k)^{-1} = (\tau_k I + A(x_k))^{-1}$. -/
noncomputable def algoLBFGSSearchDir (scheme : InitScheme) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (st : LBFGSState n) : EuclideanSpace ℝ (Fin n) :=
  -WithLp.toLp 2
    (Optimization.lbfgsTwoLoop (algoLBFGSInitHessian scheme ε regHess st)⁻¹
      st.history (gradient J st.x).ofLp)

/-- Definitional unfolding of `algoLBFGSSearchDir`. -/
theorem algoLBFGSSearchDir_def (scheme : InitScheme) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (st : LBFGSState n) :
    algoLBFGSSearchDir scheme ε J regHess st =
      -WithLp.toLp 2
        (Optimization.lbfgsTwoLoop (algoLBFGSInitHessian scheme ε regHess st)⁻¹
          st.history (gradient J st.x).ofLp) := rfl

/-- Exact equivalence between the matrix-free two-loop search direction `algoLBFGSSearchDir` and
the dense inverse-Hessian action `-Optimization.euclideanLin (algoLBFGSInvHessian ...)
(∇J(x_k))`. -/
theorem algoLBFGSSearchDir_eq_neg_euclideanLin (scheme : InitScheme) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (st : LBFGSState n) :
    algoLBFGSSearchDir scheme ε J regHess st =
      -Optimization.euclideanLin (algoLBFGSInvHessian scheme ε regHess st) (gradient J st.x) := by
  rw [algoLBFGSSearchDir_def, algoLBFGSInvHessian_def,
    Optimization.lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec, ← Optimization.euclideanLin_def]

/-- On the initial state `LBFGSState.init x₀`, `algoLBFGSSearchDir` reduces to
`regInitSearchDir ε (regHess x₀) (gradient J x₀)`. -/
@[simp, grind =]
theorem algoLBFGSSearchDir_init (scheme : InitScheme) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    algoLBFGSSearchDir scheme ε J regHess (LBFGSState.init x₀) =
      regInitSearchDir ε (regHess x₀) (gradient J x₀) := by
  rw [algoLBFGSSearchDir_eq_neg_euclideanLin, algoLBFGSInvHessian_init, LBFGSState.init_x,
    regInitSearchDir_def]

/-- Vanishing of `algoLBFGSSearchDir` at a stationary point $\nabla J(x_k) = 0$. -/
theorem algoLBFGSSearchDir_eq_zero_of_gradient_eq_zero (scheme : InitScheme) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) {st : LBFGSState n}
    (hg : gradient J st.x = 0) :
    algoLBFGSSearchDir scheme ε J regHess st = 0 := by
  rw [algoLBFGSSearchDir_eq_neg_euclideanLin, hg, map_zero, neg_zero]

/-- Positive definiteness of `algoLBFGSInitHessian` at any state `st` when $\varepsilon > 0$ and
`regHess st.x` is symmetric positive semidefinite. -/
theorem posDef_algoLBFGSInitHessian (scheme : InitScheme) {ε : ℝ} (hε : 0 < ε)
    {regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {st : LBFGSState n}
    (hA : (regHess st.x).PosSemidef) :
    (algoLBFGSInitHessian scheme ε regHess st).PosDef :=
  posDef_algoHInitHessian_practical hA hε scheme st.iter st.lastStep st.lastGradDiff

/-- Positive definiteness of `algoLBFGSInvHessian` at any state `st` when $\varepsilon > 0$,
`regHess st.x` is symmetric positive semidefinite, and every stored curvature pair in `st.history`
satisfies $y_j^\top p_j > 0$. -/
theorem posDef_algoLBFGSInvHessian (scheme : InitScheme) {ε : ℝ} (hε : 0 < ε)
    {regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {st : LBFGSState n}
    (hA : (regHess st.x).PosSemidef) (hcurv : ∀ py ∈ st.history, 0 < py.2 ⬝ᵥ py.1) :
    (algoLBFGSInvHessian scheme ε regHess st).PosDef :=
  Optimization.posDef_lbfgsInvMatrix (posDef_algoLBFGSInitHessian scheme hε hA).inv hcurv

/-- State-level strict descent property: whenever $\varepsilon > 0$, `regHess st.x` is SPSD, all
pairs in `st.history` have positive curvature, and $\nabla J(x_k) \ne 0$, the search direction
satisfies $\langle \nabla J(x_k), d_k \rangle < 0$. -/
theorem inner_gradient_algoLBFGSSearchDir_lt_zero (scheme : InitScheme) {ε : ℝ} (hε : 0 < ε)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    {regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {st : LBFGSState n}
    (hA : (regHess st.x).PosSemidef) (hcurv : ∀ py ∈ st.history, 0 < py.2 ⬝ᵥ py.1)
    (hg : gradient J st.x ≠ 0) :
    ⟪gradient J st.x, algoLBFGSSearchDir scheme ε J regHess st⟫_ℝ < 0 := by
  rw [algoLBFGSSearchDir_eq_neg_euclideanLin, inner_neg_right]
  exact neg_lt_zero.mpr
    (Optimization.inner_euclideanLin_pos_of_posDef
      (posDef_algoLBFGSInvHessian scheme hε hA hcurv) hg)

/-- Single curvature-guarded $\ell$-BFGS step with memory bound $\ell \in \mathbb{N}$, tolerance
$\varepsilon \in \mathbb{R}$, objective $J$, regularizer Hessian map `regHess`, and step-length
oracle `stepLen`: updates $x_{k+1} = x_k + \alpha_k d_k$, records $p_k = x_{k+1} - x_k$ and
$y_k = \nabla J(x_{k+1}) - \nabla J(x_k)$, and pushes $(p_k, y_k)$ onto the bounded-memory queue of
capacity $\ell$ when the strict BFGS curvature guard $y_k^\top p_k > 0$ holds (skipping the history
update otherwise). -/
noncomputable def algoLBFGSStep (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) (st : LBFGSState n) : LBFGSState n :=
  let d := algoLBFGSSearchDir scheme ε J regHess st
  let x_next := st.x + stepLen st • d
  let p := x_next - st.x
  let y := gradient J x_next - gradient J st.x
  let hist_next :=
    if 0 < y.ofLp ⬝ᵥ p.ofLp then Optimization.lbfgsPushPair ℓ p.ofLp y.ofLp st.history
    else st.history
  ⟨x_next, st.iter + 1, p, y, hist_next⟩

/-- Definitional unfolding of `algoLBFGSStep`. -/
theorem algoLBFGSStep_def (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) (st : LBFGSState n) :
    algoLBFGSStep scheme ℓ ε J regHess stepLen st =
      let d := algoLBFGSSearchDir scheme ε J regHess st
      let x_next := st.x + stepLen st • d
      let p := x_next - st.x
      let y := gradient J x_next - gradient J st.x
      let hist_next :=
        if 0 < y.ofLp ⬝ᵥ p.ofLp then Optimization.lbfgsPushPair ℓ p.ofLp y.ofLp st.history
        else st.history
      ⟨x_next, st.iter + 1, p, y, hist_next⟩ := rfl

@[simp, grind =]
theorem algoLBFGSStep_x (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) (st : LBFGSState n) :
    (algoLBFGSStep scheme ℓ ε J regHess stepLen st).x =
      st.x + stepLen st • algoLBFGSSearchDir scheme ε J regHess st := rfl

@[simp, grind =]
theorem algoLBFGSStep_iter (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) (st : LBFGSState n) :
    (algoLBFGSStep scheme ℓ ε J regHess stepLen st).iter = st.iter + 1 := rfl

/-- Full $\ell$-BFGS trajectory running $k$ iterations of `algoLBFGSStep` from starting guess
$x_0 \in \mathbb{R}^n$. -/
noncomputable def algoLBFGSIter (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) : ℕ → EuclideanSpace ℝ (Fin n) → LBFGSState n
  | 0, x₀ => LBFGSState.init x₀
  | k + 1, x₀ =>
      algoLBFGSStep scheme ℓ ε J regHess stepLen
        (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀)

@[simp, grind =]
theorem algoLBFGSIter_zero (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    algoLBFGSIter scheme ℓ ε J regHess stepLen 0 x₀ = LBFGSState.init x₀ := rfl

@[simp, grind =]
theorem algoLBFGSIter_succ (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    algoLBFGSIter scheme ℓ ε J regHess stepLen (k + 1) x₀ =
      algoLBFGSStep scheme ℓ ε J regHess stepLen
        (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀) := rfl

/-- Exact iteration counter invariant `(algoLBFGSIter ... k x₀).iter = k`. -/
@[simp, grind =]
theorem iter_algoLBFGSIter (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀).iter = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Bounded-memory invariant: at every iteration $k \in \mathbb{N}$, the curvature history of
`algoLBFGSIter` stores at most $\ell$ vector pairs. -/
theorem length_history_algoLBFGSIter_le (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀).history.length ≤ ℓ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [algoLBFGSIter_succ, algoLBFGSStep_def]
    dsimp only
    split_ifs
    · exact Optimization.length_lbfgsPushPair_le ℓ _ _ _
    · exact ih

/-- Positive-curvature history invariant: at every iteration $k \in \mathbb{N}$, every stored pair
$(p_j, y_j)$ in `(algoLBFGSIter ... k x₀).history` satisfies $0 < y_j^\top p_j$. -/
theorem forall_curv_history_algoLBFGSIter (scheme : InitScheme) (ℓ : ℕ) (ε : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (stepLen : LBFGSState n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ py ∈ (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀).history, 0 < py.2 ⬝ᵥ py.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [algoLBFGSIter_succ, algoLBFGSStep_def]
    dsimp only
    split_ifs with hcurv
    · exact Optimization.forall_curv_lbfgsPushPair ℓ hcurv ih
    · exact ih

/-- Trajectory-wide SPD invariant for the initial Hessian $B_0^k$: whenever $\varepsilon > 0$ and
every regularizer Hessian `regHess x` is SPSD, `algoLBFGSInitHessian` is positive definite at every
iteration $k \in \mathbb{N}$. -/
theorem posDef_algoLBFGSInitHessian_iter (scheme : InitScheme) (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    {regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hReg : ∀ x, (regHess x).PosSemidef) (stepLen : LBFGSState n → ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (algoLBFGSInitHessian scheme ε regHess
      (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀)).PosDef :=
  posDef_algoLBFGSInitHessian scheme hε (hReg _)

/-- Trajectory-wide SPD invariant for the inverse $\ell$-BFGS Hessian $H_k$: whenever
$\varepsilon > 0$ and every regularizer Hessian `regHess x` is SPSD, `algoLBFGSInvHessian` is
positive definite at every iteration $k \in \mathbb{N}$. -/
theorem posDef_algoLBFGSInvHessian_iter (scheme : InitScheme) (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    {regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hReg : ∀ x, (regHess x).PosSemidef) (stepLen : LBFGSState n → ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (algoLBFGSInvHessian scheme ε regHess
      (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀)).PosDef :=
  posDef_algoLBFGSInvHessian scheme hε (hReg _)
    (forall_curv_history_algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀)

/-- Trajectory-wide strict descent guarantee: at every iteration $k \in \mathbb{N}$ where
$\nabla J(x_k) \ne 0$, the regularizer-initialized $\ell$-BFGS search direction satisfies
$\langle \nabla J(x_k), d_k \rangle < 0$. -/
theorem inner_gradient_algoLBFGSSearchDir_iter_lt_zero (scheme : InitScheme) (ℓ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (J : EuclideanSpace ℝ (Fin n) → ℝ)
    {regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hReg : ∀ x, (regHess x).PosSemidef) (stepLen : LBFGSState n → ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hg : gradient J (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀).x ≠ 0) :
    ⟪gradient J (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀).x,
      algoLBFGSSearchDir scheme ε J regHess
        (algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀)⟫_ℝ < 0 :=
  inner_gradient_algoLBFGSSearchDir_lt_zero scheme hε J (hReg _)
    (forall_curv_history_algoLBFGSIter scheme ℓ ε J regHess stepLen k x₀) hg

/-! ### 5. Armijo Backtracking Line-Search Integration -/

/-- Armijo backtracking step length $\alpha = \beta^m$ with contraction factor $\beta$ and
sufficient-decrease parameter $\sigma$, where $m$ is the smallest nonnegative integer satisfying
$J(x + \beta^m d) \le J(x) + \sigma \beta^m \langle \nabla J(x), d \rangle$. -/
noncomputable def armijoStepLen (β σ : ℝ) (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  β ^ Optimization.armijoExp J (gradient J) β σ x d

/-- Definitional unfolding of `armijoStepLen`. -/
theorem armijoStepLen_def (β σ : ℝ) (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    armijoStepLen β σ J x d = β ^ Optimization.armijoExp J (gradient J) β σ x d := rfl

/-- Strict positivity of `armijoStepLen` when $\beta > 0$. -/
theorem armijoStepLen_pos {β : ℝ} (hβ : 0 < β) (σ : ℝ) (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    0 < armijoStepLen β σ J x d :=
  pow_pos hβ _

/-- Upper bound `armijoStepLen β σ J x d ≤ 1` when $\beta \in (0, 1]$. -/
theorem armijoStepLen_le_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (σ : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    armijoStepLen β σ J x d ≤ 1 :=
  pow_le_one₀ hβ0 hβ1

/-- Unit step acceptance $\alpha = 1$ whenever $d$ already satisfies the Armijo decrease inequality
at step size $1$. -/
theorem armijoStepLen_eq_one_of_sufficient_decrease (β : ℝ) {σ : ℝ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (h0 : J (x + d) ≤ J x + σ * ⟪gradient J x, d⟫_ℝ) :
    armijoStepLen β σ J x d = 1 := by
  rw [armijoStepLen_def, Optimization.armijoExp_eq_zero h0, pow_zero]

/-- Sufficient-decrease inequality satisfied by `armijoStepLen` whenever $J$ is differentiable at
$x$, $\beta \in (0, 1)$, $\sigma < 1$, and $\langle \nabla J(x), d \rangle < 0$. -/
theorem armijoStepLen_sufficient_decrease {β σ : ℝ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hJ : DifferentiableAt ℝ J x)
    (hβ : β ∈ Set.Ioo 0 1) (hσ1 : σ < 1) (hdesc : ⟪gradient J x, d⟫_ℝ < 0) :
    J (x + armijoStepLen β σ J x d • d) ≤
      J x + σ * armijoStepLen β σ J x d * ⟪gradient J x, d⟫_ℝ := by
  have hfderiv : HasFDerivAt J (innerSL ℝ (gradient J x)) x := hJ.hasGradientAt.hasFDerivAt
  rw [armijoStepLen_def]
  exact Optimization.armijoExp_spec (Optimization.exists_armijo hfderiv hβ.1 hβ.2 hσ1 hdesc)

/-- Exact bridge to `Optimization.SatisfiesArmijo` along the directional slice
$\varphi(\alpha) = J(x + \alpha d)$. -/
theorem satisfiesArmijo_armijoStepLen {β σ : ℝ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hJ : DifferentiableAt ℝ J x)
    (hβ : β ∈ Set.Ioo 0 1) (hσ1 : σ < 1) (hdesc : ⟪gradient J x, d⟫_ℝ < 0) :
    Optimization.SatisfiesArmijo (fun α : ℝ ↦ J (x + α • d)) σ (armijoStepLen β σ J x d) := by
  have hline : HasDerivAt (fun α : ℝ ↦ x + α • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hfderiv : HasFDerivAt J (innerSL ℝ (gradient J x)) x := hJ.hasGradientAt.hasFDerivAt
  have hfderiv0 : HasFDerivAt J (innerSL ℝ (gradient J x)) (x + (0 : ℝ) • d) := by
    rwa [zero_smul, add_zero]
  have hφ0 : HasDerivAt (fun α : ℝ ↦ J (x + α • d)) ⟪gradient J x, d⟫_ℝ 0 := by
    have hcomp := hfderiv0.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def, innerSL_apply_apply] using hcomp
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hφ0]
  refine ⟨armijoStepLen_pos hβ.1 σ J x d, ?_⟩
  simpa using armijoStepLen_sufficient_decrease hJ hβ hσ1 hdesc

/-- State-level Armijo step-size selector for `algoLBFGSStep` and `algoLBFGSIter`. -/
noncomputable def algoLBFGSArmijoStepLen (scheme : InitScheme) (ε β σ : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (st : LBFGSState n) : ℝ :=
  armijoStepLen β σ J st.x (algoLBFGSSearchDir scheme ε J regHess st)

/-- Definitional unfolding of `algoLBFGSArmijoStepLen`. -/
theorem algoLBFGSArmijoStepLen_def (scheme : InitScheme) (ε β σ : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (st : LBFGSState n) :
    algoLBFGSArmijoStepLen scheme ε β σ J regHess st =
      armijoStepLen β σ J st.x (algoLBFGSSearchDir scheme ε J regHess st) := rfl

/-- **Strict Objective Decrease of Armijo-Stepped $\ell$-BFGS**: for differentiable $J$,
$\beta \in (0, 1)$, $\sigma \in (0, 1)$, $\varepsilon > 0$, and SPSD regularizer Hessians
`regHess`, whenever $\nabla J(x_k) \ne 0$, the Armijo-stepped $\ell$-BFGS trajectory strictly
decreases the objective: $J(x_{k+1}) < J(x_k)$. -/
theorem objective_algoLBFGSIter_armijo_lt_of_gradient_ne_zero (scheme : InitScheme) (ℓ : ℕ)
    {ε β σ : ℝ} (hε : 0 < ε) (hβ : β ∈ Set.Ioo 0 1) (hσ : σ ∈ Set.Ioo 0 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : Differentiable ℝ J)
    {regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hReg : ∀ x, (regHess x).PosSemidef) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (hg : gradient J
      (algoLBFGSIter scheme ℓ ε J regHess
        (algoLBFGSArmijoStepLen scheme ε β σ J regHess) k x₀).x ≠ 0) :
    J (algoLBFGSIter scheme ℓ ε J regHess
        (algoLBFGSArmijoStepLen scheme ε β σ J regHess) (k + 1) x₀).x <
      J (algoLBFGSIter scheme ℓ ε J regHess
        (algoLBFGSArmijoStepLen scheme ε β σ J regHess) k x₀).x := by
  set stepFn := algoLBFGSArmijoStepLen scheme ε β σ J regHess
  set st := algoLBFGSIter scheme ℓ ε J regHess stepFn k x₀
  have hdesc : ⟪gradient J st.x, algoLBFGSSearchDir scheme ε J regHess st⟫_ℝ < 0 :=
    inner_gradient_algoLBFGSSearchDir_iter_lt_zero scheme ℓ hε J hReg stepFn k x₀ hg
  have harm := armijoStepLen_sufficient_decrease (β := β) (σ := σ)
    (d := algoLBFGSSearchDir scheme ε J regHess st) (hJ st.x) hβ hσ.2 hdesc
  have hα_pos : 0 < armijoStepLen β σ J st.x (algoLBFGSSearchDir scheme ε J regHess st) :=
    armijoStepLen_pos hβ.1 σ J st.x _
  have hneg :
      σ * armijoStepLen β σ J st.x (algoLBFGSSearchDir scheme ε J regHess st) *
        ⟪gradient J st.x, algoLBFGSSearchDir scheme ε J regHess st⟫_ℝ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hσ.1 hα_pos) hdesc
  rw [algoLBFGSIter_succ, algoLBFGSStep_x]
  change J (st.x + armijoStepLen β σ J st.x (algoLBFGSSearchDir scheme ε J regHess st) •
    algoLBFGSSearchDir scheme ε J regHess st) < J st.x
  linarith

/-- **Monotone Nonincreasing Objective Along Armijo-Stepped $\ell$-BFGS**: for differentiable $J$,
$\beta \in (0, 1)$, $\sigma \in (0, 1)$, $\varepsilon > 0$, and SPSD regularizer Hessians
`regHess`, $J(x_{k+1}) \le J(x_k)$ holds at every iteration $k \in \mathbb{N}$. -/
theorem objective_algoLBFGSIter_armijo_le (scheme : InitScheme) (ℓ : ℕ)
    {ε β σ : ℝ} (hε : 0 < ε) (hβ : β ∈ Set.Ioo 0 1) (hσ : σ ∈ Set.Ioo 0 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : Differentiable ℝ J)
    {regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hReg : ∀ x, (regHess x).PosSemidef) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    J (algoLBFGSIter scheme ℓ ε J regHess
        (algoLBFGSArmijoStepLen scheme ε β σ J regHess) (k + 1) x₀).x ≤
      J (algoLBFGSIter scheme ℓ ε J regHess
        (algoLBFGSArmijoStepLen scheme ε β σ J regHess) k x₀).x := by
  set stepFn := algoLBFGSArmijoStepLen scheme ε β σ J regHess
  set st := algoLBFGSIter scheme ℓ ε J regHess stepFn k x₀
  by_cases hg : gradient J st.x = 0
  · rw [algoLBFGSIter_succ, algoLBFGSStep_x,
      algoLBFGSSearchDir_eq_zero_of_gradient_eq_zero scheme ε J regHess hg, smul_zero, add_zero]
  · exact (objective_algoLBFGSIter_armijo_lt_of_gradient_ne_zero scheme ℓ hε hβ hσ hJ hReg k x₀
      hg).le

/-- Global monotonicity `Antitone (fun k ↦ J (st_k.x))` of the Armijo-stepped $\ell$-BFGS
trajectory across all $k \in \mathbb{N}$. -/
theorem antitone_objective_algoLBFGSIter_armijo (scheme : InitScheme) (ℓ : ℕ)
    {ε β σ : ℝ} (hε : 0 < ε) (hβ : β ∈ Set.Ioo 0 1) (hσ : σ ∈ Set.Ioo 0 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : Differentiable ℝ J)
    {regHess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hReg : ∀ x, (regHess x).PosSemidef) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k : ℕ ↦
      J (algoLBFGSIter scheme ℓ ε J regHess
        (algoLBFGSArmijoStepLen scheme ε β σ J regHess) k x₀).x) :=
  antitone_nat_of_succ_le fun k ↦
    objective_algoLBFGSIter_armijo_le scheme ℓ hε hβ hσ hJ hReg k x₀

end AlgoLBFGS

/-! ### 6. Concrete Non-Degenerate `Fin 2` Composite-Objective Trajectory Witness -/

section FinTwoTrajectoryWitness

/-- Exact identification of `hessianMatrix` for any symmetric quadratic objective
`Optimization.quadSteepestObj A c` on `EuclideanSpace ℝ (Fin n)`. -/
private lemma hessianMatrix_quadSteepestObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (c x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (Optimization.quadSteepestObj A c) x = A := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Optimization.euclideanLin A).toContinuousLinearMap
  have hgrad_eq : gradient (Optimization.quadSteepestObj A c) = fun y ↦ L y - c := by
    funext y
    rw [Optimization.gradient_quadSteepestObj hA c y, Optimization.quadGrad_def]
    rfl
  have hfderiv : fderiv ℝ (gradient (Optimization.quadSteepestObj A c)) x = L := by
    rw [hgrad_eq]
    exact (L.hasFDerivAt.sub_const c).fderiv
  have hhess : TauCeti.hessianOperator (Optimization.quadSteepestObj A c) x = L := by
    rw [← TauCeti.fderiv_gradient, hfderiv]
  ext i j
  have hv := euclideanLin_hessianMatrix (Optimization.quadSteepestObj A c) x
    (WithLp.toLp 2 (Pi.single j 1))
  rw [hhess] at hv
  have hv_coord := congr_fun (congr_arg WithLp.ofLp hv) i
  simpa only [L, ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap',
    Optimization.euclideanLin_ofLp, Matrix.mulVec_single_one, Matrix.col_apply] using hv_coord

/-- Concrete non-degenerate `Fin 2` trajectory witness exercising `compositeObj`, `hessianMatrix`,
`LBFGSState`, `algoLBFGSIter`, `armijoStepLen` (with genuine backtracking $m = 1$ at step $0$), and
all four `InitScheme` values (`dp`, `du`, `dz`, `gm`):
for $D(x) = \frac{1}{2} x^\top \mathrm{diag}(4, 5/4) x$,
$S(x) = \frac{1}{2} x^\top \mathrm{diag}(1, 3/4) x$, $J = D + S$, memory $\ell = 5$, $\varepsilon =
1$, $\beta = 1/4$, $\sigma = 1/4$, and $x_0 = (24/5, 14)$, every scheme produces a non-empty
positive-curvature history after step $1$, strictly distinct ordered scaling factors
$\tau^{\mathrm{Dp}} = 56/25 < \tau^{\mathrm{GM}} = 13/5 < \tau^{\mathrm{Dz}} = 169/56$ (with
$\tau^{\mathrm{Dp}} \le \tau^{\mathrm{Du}} \le \tau^{\mathrm{Dz}}$) at $k = 1$, positive-definite
initial and inverse Hessians, and strict two-step objective decrease
$J(x_2) < J(x_1) < J(x_0)$. -/
theorem exists_algoLBFGS_finTwo_witness :
    let MD : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 5 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3 / 4]
    let D : EuclideanSpace ℝ (Fin 2) → ℝ := Optimization.quadSteepestObj MD 0
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := Optimization.quadSteepestObj A 0
    let J : EuclideanSpace ℝ (Fin 2) → ℝ := compositeObj D S
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![24 / 5, 14]
    let run := fun (scheme : InitScheme) (k : ℕ) ↦
      algoLBFGSIter scheme 5 1 J (hessianMatrix S)
        (algoLBFGSArmijoStepLen scheme 1 (1 / 4) (1 / 4) J (hessianMatrix S)) k x₀
    (∀ x, hessianMatrix S x = A ∧ (hessianMatrix S x).PosDef) ∧
      (∀ scheme : InitScheme,
        (run scheme 1).x = WithLp.toLp 2 ![9 / 5, 10] ∧
        (run scheme 1).history ≠ [] ∧
        (run scheme 1).history.length = 1 ∧
        (∀ py ∈ (run scheme 1).history, 0 < py.2 ⬝ᵥ py.1) ∧
        (algoLBFGSInitHessian scheme 1 (hessianMatrix S) (run scheme 1)).PosDef ∧
        (algoLBFGSInvHessian scheme 1 (hessianMatrix S) (run scheme 2)).PosDef ∧
        J (run scheme 2).x < J (run scheme 1).x ∧
        J (run scheme 1).x < J (run scheme 0).x) ∧
      algoHInitTau .dp 1 1 A (run .dp 1).lastStep (run .dp 1).lastGradDiff = 56 / 25 ∧
      algoHInitTau .gm 1 1 A (run .gm 1).lastStep (run .gm 1).lastGradDiff = 13 / 5 ∧
      algoHInitTau .dz 1 1 A (run .dz 1).lastStep (run .dz 1).lastGradDiff = 169 / 56 ∧
      56 / 25 ≤ algoHInitTau .du 1 1 A (run .du 1).lastStep (run .du 1).lastGradDiff ∧
      algoHInitTau .du 1 1 A (run .du 1).lastStep (run .du 1).lastGradDiff ≤ 169 / 56 := by
  intro MD A D S J x₀ run
  have hMD_sym : MD.IsSymm := Matrix.isSymm_diagonal _
  have hA_pd : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_sym : A.IsSymm := hA_pd.isSymm_real
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 2]
  have hM_sym : M.IsSymm := Matrix.isSymm_diagonal _
  have hJ_eq : J = Optimization.quadSteepestObj M 0 := by
    funext x
    change Optimization.quadSteepestObj MD 0 x + Optimization.quadSteepestObj A 0 x =
      Optimization.quadSteepestObj M 0 x
    rw [Optimization.quadSteepestObj_zero_rhs, Optimization.quadSteepestObj_zero_rhs,
      Optimization.quadSteepestObj_zero_rhs, Optimization.inner_euclideanLin_diagonal,
      Optimization.inner_euclideanLin_diagonal, Optimization.inner_euclideanLin_diagonal,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hJ_diff : Differentiable ℝ J := by
    rw [hJ_eq]
    exact fun x ↦ (Optimization.hasGradientAt_quadSteepestObj hM_sym 0 x).differentiableAt
  have hgradJ : ∀ x, gradient J x = WithLp.toLp 2 ![5 * x.ofLp 0, 2 * x.ofLp 1] := fun x ↦ by
    rw [hJ_eq, Optimization.gradient_quadSteepestObj hM_sym 0 x, Optimization.quadGrad_zero_rhs]
    ext i
    fin_cases i <;> simp [M, Optimization.euclideanLin_diagonal]
  have hhessS : ∀ x, hessianMatrix S x = A := fun x ↦ hessianMatrix_quadSteepestObj hA_sym 0 x
  have hReg_psd : ∀ x, (hessianMatrix S x).PosSemidef := fun x ↦ by
    rw [hhessS x]; exact hA_pd.posSemidef
  have hJ_formula : ∀ x : EuclideanSpace ℝ (Fin 2),
      J x = (5 / 2) * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := fun x ↦ by
    rw [hJ_eq, Optimization.quadSteepestObj_zero_rhs, Optimization.inner_euclideanLin_diagonal,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  let d₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-12, -16]
  have hd₀_eq : ∀ scheme : InitScheme,
      algoLBFGSSearchDir scheme 1 J (hessianMatrix S) (LBFGSState.init x₀) = d₀ := by
    intro scheme
    rw [algoLBFGSSearchDir_init, hhessS x₀, hgradJ x₀]
    have hB0 : regInitHessian 1 A = Matrix.diagonal ![2, 7 / 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [regInitHessian_def, A]
    have hB0_pd : (Matrix.diagonal (![2, 7 / 4] : Fin 2 → ℝ)).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hcheck : Optimization.euclideanLin (Matrix.diagonal ![2, 7 / 4]) (-d₀) =
        WithLp.toLp 2 ![5 * x₀.ofLp 0, 2 * x₀.ofLp 1] := by
      ext i
      fin_cases i <;> simp [d₀, x₀, Optimization.euclideanLin_diagonal] <;> norm_num
    rw [regInitSearchDir_def, hB0, ← hcheck,
      Optimization.euclideanLin_inv_euclideanLin_of_posDef hB0_pd, neg_neg]
  have hstep0 : armijoStepLen (1 / 4) (1 / 4) J x₀ d₀ = 1 / 4 := by
    have hinner : ⟪gradient J x₀, d₀⟫_ℝ = -736 := by
      rw [hgradJ x₀, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [x₀, d₀, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hfail0 : ¬ (J (x₀ + (1 / 4 : ℝ) ^ (0 : ℕ) • d₀) ≤
        J x₀ + (1 / 4) * (1 / 4 : ℝ) ^ (0 : ℕ) * ⟪gradient J x₀, d₀⟫_ℝ) := by
      rw [hJ_formula, hJ_formula, hinner]
      simp only [x₀, d₀, pow_zero, one_smul, PiLp.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hpass1 : J (x₀ + (1 / 4 : ℝ) ^ (1 : ℕ) • d₀) ≤
        J x₀ + (1 / 4) * (1 / 4 : ℝ) ^ (1 : ℕ) * ⟪gradient J x₀, d₀⟫_ℝ := by
      rw [hJ_formula, hJ_formula, hinner]
      simp only [x₀, d₀, pow_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hexp : Optimization.armijoExp J (gradient J) (1 / 4) (1 / 4) x₀ d₀ = 1 := by
      classical
      have hex : ∃ m : ℕ,
          J (x₀ + (1 / 4 : ℝ) ^ m • d₀) ≤
            J x₀ + (1 / 4) * (1 / 4 : ℝ) ^ m * ⟪gradient J x₀, d₀⟫_ℝ := ⟨1, hpass1⟩
      have hle1 : Optimization.armijoExp J (gradient J) (1 / 4) (1 / 4) x₀ d₀ ≤ 1 := by
        simp only [Optimization.armijoExp_def, hex, ↓reduceDIte]
        exact Nat.find_min' hex hpass1
      have hne0 : Optimization.armijoExp J (gradient J) (1 / 4) (1 / 4) x₀ d₀ ≠ 0 := by
        intro h0
        have hspec := Optimization.armijoExp_spec hex
        rw [h0] at hspec
        exact hfail0 hspec
      omega
    rw [armijoStepLen_def, hexp, pow_one]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 5, 10]
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, -4]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-15, -8]
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-12, -5]
  have hx₁_eq : x₀ + (1 / 4 : ℝ) • d₀ = x₁ := by
    ext i; fin_cases i <;> simp [x₀, d₀, x₁] <;> norm_num
  have hp₀_eq : x₁ - x₀ = p₀ := by
    ext i; fin_cases i <;> simp [x₁, x₀, p₀] <;> norm_num
  have hy₀_eq : gradient J x₁ - gradient J x₀ = y₀ := by
    rw [hgradJ x₁, hgradJ x₀]
    ext i; fin_cases i <;> simp [x₁, x₀, y₀] <;> norm_num
  have hy₀p₀_pos : 0 < y₀.ofLp ⬝ᵥ p₀.ofLp := by
    norm_num [y₀, p₀, dotProduct, Fin.sum_univ_two]
  have hrun1 : ∀ scheme : InitScheme,
      run scheme 1 = ⟨x₁, 1, p₀, y₀, [(p₀.ofLp, y₀.ofLp)]⟩ := by
    intro scheme
    change algoLBFGSStep scheme 5 1 J (hessianMatrix S)
      (algoLBFGSArmijoStepLen scheme 1 (1 / 4) (1 / 4) J (hessianMatrix S))
      (LBFGSState.init x₀) = _
    rw [algoLBFGSStep_def, algoLBFGSArmijoStepLen_def, LBFGSState.init_x, LBFGSState.init_iter,
      LBFGSState.init_history, hd₀_eq scheme, hstep0]
    dsimp only
    rw [hx₁_eq, hp₀_eq, hy₀_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy₀p₀_pos h]
    rfl
  have hz₀_eq : modifiedSecantVec A p₀ y₀ = z₀ := by
    ext i
    fin_cases i <;> simp [modifiedSecantVec_def, A, p₀, y₀, z₀, Optimization.euclideanLin_diagonal]
      <;> norm_num
  have hpz₀ : ⟪p₀, z₀⟫_ℝ = 56 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [p₀, z₀, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpp₀ : ⟪p₀, p₀⟫_ℝ = 25 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [p₀, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hzz₀ : ⟪z₀, z₀⟫_ℝ = 169 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [z₀, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hp₀_norm : ‖p₀‖ = 5 := by
    have hsq : ‖p₀‖ ^ 2 = (5 : ℝ) ^ 2 := by rw [← real_inner_self_eq_norm_sq, hpp₀]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg p₀) (by norm_num)).mp hsq
  have hz₀_norm : ‖z₀‖ = 13 := by
    have hsq : ‖z₀‖ ^ 2 = (13 : ℝ) ^ 2 := by rw [← real_inner_self_eq_norm_sq, hzz₀]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg z₀) (by norm_num)).mp hsq
  have htau_dp : tauDp p₀ z₀ 1 = 56 / 25 := by rw [tauDp_def, hpz₀, hpp₀]; norm_num
  have htau_gm : tauGM p₀ z₀ 1 = 13 / 5 := by
    rw [tauGM_eq_max_norm_div, hz₀_norm, hp₀_norm]; norm_num
  have htau_dz : tauDz p₀ z₀ 1 = 169 / 56 := by rw [tauDz_def, hzz₀, hpz₀]; norm_num
  have hdu_mem := selectTau_mem_Icc_of_inner_pos (by linarith [hpz₀] : 0 < ⟪p₀, z₀⟫_ℝ) .du 1
  simp only [selectTau_du, htau_dp, htau_dz, Set.mem_Icc] at hdu_mem
  have hβ_mem : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hσ_mem : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  refine ⟨fun x ↦ ⟨hhessS x, (hhessS x).symm ▸ hA_pd⟩, fun scheme ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hr1 := hrun1 scheme
    have hg1_ne : gradient J (run scheme 1).x ≠ 0 := by
      rw [hr1, hgradJ x₁]
      intro h0
      have h := congr_fun (congr_arg WithLp.ofLp h0) 0
      simp [x₁] at h
    have hj_lt_21 : J (run scheme 2).x < J (run scheme 1).x :=
      objective_algoLBFGSIter_armijo_lt_of_gradient_ne_zero scheme 5 zero_lt_one hβ_mem hσ_mem
        hJ_diff hReg_psd 1 x₀ hg1_ne
    have hj_lt_10 : J (run scheme 1).x < J (run scheme 0).x := by
      have hg0_ne : gradient J (run scheme 0).x ≠ 0 := by
        change gradient J x₀ ≠ 0
        rw [hgradJ x₀]
        intro h0
        have h := congr_fun (congr_arg WithLp.ofLp h0) 0
        simp [x₀] at h
      exact objective_algoLBFGSIter_armijo_lt_of_gradient_ne_zero scheme 5 zero_lt_one hβ_mem
        hσ_mem hJ_diff hReg_psd 0 x₀ hg0_ne
    refine ⟨by rw [hr1], by rw [hr1]; simp, by rw [hr1]; simp,
      forall_curv_history_algoLBFGSIter scheme 5 1 J (hessianMatrix S) _ 1 x₀,
      posDef_algoLBFGSInitHessian_iter scheme 5 zero_lt_one J hReg_psd _ 1 x₀,
      posDef_algoLBFGSInvHessian_iter scheme 5 zero_lt_one J hReg_psd _ 2 x₀,
      hj_lt_21, hj_lt_10⟩
  · rw [hrun1 .dp, algoHInitTau_succ, selectTau_dp, hz₀_eq, htau_dp]
  · rw [hrun1 .gm, algoHInitTau_succ, selectTau_gm, hz₀_eq, htau_gm]
  · rw [hrun1 .dz, algoHInitTau_succ, selectTau_dz, hz₀_eq, htau_dz]
  · rw [hrun1 .du, algoHInitTau_succ, selectTau_du, hz₀_eq]; exact hdu_mem.1
  · rw [hrun1 .du, algoHInitTau_succ, selectTau_du, hz₀_eq]; exact hdu_mem.2

end FinTwoTrajectoryWitness

end Papers.arxiv_2103_10010
