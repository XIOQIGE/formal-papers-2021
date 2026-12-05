module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2101_01466.MisoKld

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optimum Watermarking Signal Design and Simplex Extreme-Point Optimization for MISO Systems

Lean 4 formalization of spectral covariance parameterization $\Sigma_e = V_e \Lambda_e V_e^\top$,
optimal and sub-optimal MISO CUSUM eigenvalue objectives, exact partial derivatives and rank-one
positive semidefinite Hessian $H_s$, simplex convexity and Jensen extreme-point maximization,
rank-one covariance reduction $\Sigma_e = v_\lambda v_\lambda^\top$, and concrete `Fin 2` MISO LQG
counterexamples from `arXiv:2101.01466v1` (Subsection IV-C and Appendix G), proved under standard
Lean axioms.

## Main declarations

- **Spectral Decomposition & Diagonalized LQG Budget**: `posSemidef_spectral_decomposition`,
  `posSemidef_mul_diagonal_mul_transpose`, `trace_mul_orthogonal_diagonal`,
  `deltaLQG_mul_diagonal_mul_transpose`, `diag_transpose_mul_pos_of_posDef`,
  `diag_transpose_mul_lqgWatermarkWeight_pos`.
- **Optimal CUSUM Eigenvalue Objective & Convexity**: `misoHkld`,
  `misoHkld_eq_misoWatermarkGainMe`, `posSemidef_misoHkld`, `misoHkld_of_lyapunov`,
  `misoHkld_of_mul_eq_zero`, `trace_misoHkld_eq`, `trace_misoHkld_mul_diagonal_mul_transpose`,
  `misoOptKld_mul_diagonal_mul_transpose`, `convexOn_misoOptKld_eigenvalues`,
  `concaveOn_misoOptKld_eigenvalues`.
- **Sub-Optimal CUSUM Objective, Partial Derivatives, Rank-1 Hessian & Convexity**: `misoDiagMem`,
  `misoDiagMem_eq_conj`, `misoDiagMem_diag_nonneg`, `misoDiagMelam`, `misoDiagMelam_eq_conj`,
  `misoDiagMelam_diag_nonneg`, `misoSuboptKld_mul_diagonal_mul_transpose`,
  `misoSuboptDiagInvDenom`, `misoSuboptDiagInvDenom_pos`,
  `hasDerivAt_misoSuboptKld_coord_update`, `hasDerivAt_misoSuboptKld_single`,
  `misoSuboptDiagHessian`, `misoSuboptDiagHessian_eq_smul_vecMulVec`,
  `hasDerivAt_deriv_misoSuboptKld_coord_update`, `isSymm_misoSuboptDiagHessian`,
  `posSemidef_misoSuboptDiagHessian`, `minor_two_misoSuboptDiagHessian_eq_zero`,
  `det_submatrix_two_misoSuboptDiagHessian`, `convexOn_misoSuboptKld_eigenvalues`.
- **Simplex Extreme-Point Maximization, Rank-One Reduction & Counterexamples**:
  `jensen_weighted_simplex_le`, `exists_extreme_maximizer_of_convexOn_simplex`,
  `exists_axisVertex_maximizer_of_convexOn_simplex`, `exists_single_nonzero_maximizer_misoOptKld`,
  `unique_maximizer_misoOptKld_of_ratio_lt`, `exists_atMostOne_nonzero_maximizer_misoSuboptKld`,
  `exists_single_nonzero_maximizer_misoSuboptKld_of_gt_zero`,
  `mul_diagonal_single_mul_transpose_eq_vecMulVec`, `exists_rankOne_dominating_misoOptKld`,
  `exists_rankOne_dominating_misoSuboptKld`,
  `exists_theorem4_subopt_unique_zero_maximizer_counterexample`,
  `exists_theorem4_opt_two_nonzero_maximizer_counterexample`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{subsec:opt_e}`, `\label{eqn:sigma_e_eig_apn}`, `\label{eqn:const_lambda_apn}`,
  `\label{eqn:const_lambda_i_apn}`: `posSemidef_spectral_decomposition`,
  `posSemidef_mul_diagonal_mul_transpose`, `deltaLQG_mul_diagonal_mul_transpose`,
  `diag_transpose_mul_pos_of_posDef`, `diag_transpose_mul_lqgWatermarkWeight_pos`.
- `\label{eqn:H_KLD_apn}`, `\label{eqn:Le}`, `\label{eqn:fun_opt_d_cusum_apn}`,
  `\label{eqn:fun_opt_d_cusum_apn_2}`, `\label{eqn:cal_L_e_apn}`, `\label{eqn:Hkld_apn}`:
  `misoHkld`, `misoHkld_of_lyapunov`, `misoHkld_of_mul_eq_zero`, `trace_misoHkld_eq`,
  `trace_misoHkld_mul_diagonal_mul_transpose`, `convexOn_misoOptKld_eigenvalues`.
- `\label{eqn:f_lambda_e}`, `\label{eqn:M2_lambda}`, `\label{eqn:first_derivative_f}`,
  `\label{eqn:Hs_ij}`: `misoDiagMem`, `misoDiagMelam`, `misoSuboptKld_mul_diagonal_mul_transpose`,
  `misoSuboptDiagInvDenom`, `hasDerivAt_misoSuboptKld_coord_update`, `misoSuboptDiagHessian`,
  `hasDerivAt_deriv_misoSuboptKld_coord_update`, `posSemidef_misoSuboptDiagHessian`,
  `minor_two_misoSuboptDiagHessian_eq_zero`, `convexOn_misoSuboptKld_eigenvalues`.
- `\label{th:opt_diagonal_Sigma_e}`, `\label{apdx:optimization}`, `\label{eqn:sigma_e_rank_1}`,
  `\label{eqn:sigma_e_rank_1_2nd}`, `\label{eqn:cost_fun_v}`, `\label{eqn:const_fun_v}`:
  `exists_single_nonzero_maximizer_misoOptKld`, `exists_atMostOne_nonzero_maximizer_misoSuboptKld`,
  `exists_single_nonzero_maximizer_misoSuboptKld_of_gt_zero`,
  `exists_rankOne_dominating_misoOptKld`, `exists_rankOne_dominating_misoSuboptKld`.

## Formalization notes

- Statement notes on `\label{th:opt_diagonal_Sigma_e}`: on controllable, observable MISO LQG plants
  satisfying all standing assumptions with $J > 0$, (i) under the sub-optimal CUSUM test at small
  $\sigma_z^2 > 0$, $\Lambda_e = 0$ can be the strict unique global maximizer
  (`exists_theorem4_subopt_unique_zero_maximizer_counterexample`), and (ii) under channel ties on
  the optimal CUSUM test, interior combinations with two non-zero diagonal entries also attain the
  global maximum (`exists_theorem4_opt_two_nonzero_maximizer_counterexample`). Repaired to
  existence of an extreme-point global maximizer with at most one non-zero entry in general (and
  exactly one non-zero entry for `misoOptKld` when $J > 0$, or for `misoSuboptKld` when an axis
  vertex matches or exceeds zero watermarking), preserving the global rank-one PSD reduction.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

section PrivateHelpers

private lemma posSemidef_conj_transpose {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_diagonal_of_nonneg {n : Type*} [Finite n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := by
  cases nonempty_fintype n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)) fun x ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hd i, sq_nonneg (x i)]

private lemma sum_mul_update_eq {n : Type*} [Fintype n] [DecidableEq n]
    (d lam : n → ℝ) (j : n) (t : ℝ) :
    (∑ i : n, d i * Function.update lam j t i) = (∑ i : n, d i * lam i) + d j * (t - lam j) := by
  have hsum : ∑ i : n, (d i * Function.update lam j t i - d i * lam i) =
      ∑ i : n, if i = j then d j * (t - lam j) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hij : i = j
      · subst hij; simp [mul_sub]
      · simp [hij]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum; linarith

private lemma update_add_eq_add_smul_single {n : Type*} [DecidableEq n]
    (lam : n → ℝ) (j : n) (t : ℝ) :
    Function.update lam j (lam j + t) = lam + t • Pi.single j (1 : ℝ) := by
  ext i; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma div_one_add_lt_log {u : ℝ} (hu : 0 < u) : u / (1 + u) < Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hexp := Real.add_one_lt_exp (neg_ne_zero.mpr hlog_pos.ne')
  rw [Real.exp_neg, Real.exp_log h1u] at hexp
  have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
  linarith

private lemma mul_diagonal_zero_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) : V * Matrix.diagonal (0 : n → ℝ) * Vᵀ = 0 := by
  have h0 : Matrix.diagonal (0 : n → ℝ) = 0 := by ext; simp
  rw [h0, Matrix.mul_zero, Matrix.zero_mul]

private lemma sum_mul_affine_comb {n : Type*} [Fintype n] (d x y : n → ℝ) (a b : ℝ) :
    (∑ i : n, d i * (a * x i + b * y i)) =
      a * (∑ i : n, d i * x i) + b * (∑ i : n, d i * y i) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma convex_nonneg_orthant {n : Type*} : Convex ℝ {x : n → ℝ | ∀ i, 0 ≤ x i} :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

end PrivateHelpers

/-! ### Spectral Decomposition of PSD Covariances and Diagonalized LQG Budget -/

section SpectralAndBudget
variable {nx np : Type*} [Fintype np]

/-- Orthonormal eigenvalue decomposition $\Sigma_e = V_e \mathrm{diag}(\lambda)\, V_e^\top$ of a
symmetric positive semidefinite watermark covariance matrix over $\mathbb{R}$. -/
theorem posSemidef_spectral_decomposition [DecidableEq np] {Se : Matrix np np ℝ}
    (hSe : Se.PosSemidef) :
    let Ve : Matrix np np ℝ := hSe.isHermitian.eigenvectorUnitary
    let lam : np → ℝ := hSe.isHermitian.eigenvalues
    Ve ∈ Matrix.orthogonalGroup np ℝ ∧ Ve * Veᵀ = 1 ∧ Veᵀ * Ve = 1 ∧
      (∀ i, 0 ≤ lam i) ∧ Se = Ve * Matrix.diagonal lam * Veᵀ := by
  intro Ve lam
  have hstar : star Ve = Veᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmul_right : Ve * Veᵀ = 1 := by
    rw [← hstar]; exact Unitary.coe_mul_star_self hSe.isHermitian.eigenvectorUnitary
  have horth : Ve ∈ Matrix.orthogonalGroup np ℝ :=
    (Matrix.mem_orthogonalGroup_iff np ℝ).mpr hmul_right
  have hmul_left : Veᵀ * Ve = 1 := (Matrix.mem_orthogonalGroup_iff' np ℝ).mp horth
  have hspec := hSe.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  change Se = Ve * Matrix.diagonal (RCLike.ofReal ∘ lam) * star Ve at hspec
  rw [hstar, show (RCLike.ofReal ∘ lam : np → ℝ) = lam from rfl] at hspec
  exact ⟨horth, hmul_right, hmul_left, hSe.eigenvalues_nonneg, hspec⟩

/-- Any matrix $V_e \mathrm{diag}(\lambda)\, V_e^\top$ with $\lambda_i \ge 0$ is positive
semidefinite. -/
theorem posSemidef_mul_diagonal_mul_transpose [DecidableEq np] (Ve : Matrix np np ℝ)
    {lam : np → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (Ve * Matrix.diagonal lam * Veᵀ).PosSemidef := by
  have heq : Ve * Matrix.diagonal lam * Veᵀ = (Veᵀ)ᵀ * Matrix.diagonal lam * Veᵀ := by
    rw [Matrix.transpose_transpose]
  rw [heq]; exact posSemidef_conj_transpose Veᵀ (posSemidef_diagonal_of_nonneg hlam)

/-- Trace cyclicity identity $\mathrm{tr}(M (V_e \mathrm{diag}(\lambda) V_e^\top)) =
\mathrm{tr}((V_e^\top M V_e) \mathrm{diag}(\lambda)) = \sum_i (V_e^\top M V_e)_{ii} \lambda_i$. -/
theorem trace_mul_orthogonal_diagonal [DecidableEq np] (M Ve : Matrix np np ℝ) (lam : np → ℝ) :
    (M * (Ve * Matrix.diagonal lam * Veᵀ)).trace =
        (Veᵀ * M * Ve * Matrix.diagonal lam).trace ∧
      (M * (Ve * Matrix.diagonal lam * Veᵀ)).trace =
        ∑ i : np, (Veᵀ * M * Ve) i i * lam i := by
  have h1 : (M * (Ve * Matrix.diagonal lam * Veᵀ)).trace =
      (Veᵀ * M * Ve * Matrix.diagonal lam).trace := by
    calc (M * (Ve * Matrix.diagonal lam * Veᵀ)).trace
        = ((M * Ve * Matrix.diagonal lam) * Veᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Veᵀ * (M * Ve * Matrix.diagonal lam)).trace := Matrix.trace_mul_comm _ Veᵀ
      _ = (Veᵀ * M * Ve * Matrix.diagonal lam).trace := by simp only [Matrix.mul_assoc]
  exact ⟨h1, h1.trans (by simp [Matrix.trace, Matrix.mul_diagonal])⟩

/-- Diagonalized LQG control-cost increase $\Delta\mathrm{LQG}(V_e \mathrm{diag}(\lambda) V_e^\top)
= \sum_i (V_e^\top H V_e)_{ii} \lambda_i$. -/
theorem deltaLQG_mul_diagonal_mul_transpose [Fintype nx] [DecidableEq nx] [DecidableEq np]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (L : Matrix np nx ℝ)
    (W : Matrix nx nx ℝ) (U Ve : Matrix np np ℝ) (lam : np → ℝ) :
    deltaLQG A B L W U (Ve * Matrix.diagonal lam * Veᵀ) =
      ∑ i : np, (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i i * lam i := by
  rw [deltaLQG_def, (trace_mul_orthogonal_diagonal _ Ve lam).2]

/-- Strict positivity $(V_e^\top H V_e)_{ii} > 0$ of every diagonal cost weight when $H > 0$ and
$V_e^\top V_e = I$. -/
theorem diag_transpose_mul_pos_of_posDef [DecidableEq np] {H Ve : Matrix np np ℝ}
    (hH : H.PosDef) (hVe : Veᵀ * Ve = 1) (i : np) :
    0 < (Veᵀ * H * Ve) i i := by
  let ei : np → ℝ := Pi.single i (1 : ℝ)
  have hne : Ve *ᵥ ei ≠ 0 := fun h0 ↦ by
    have h1 : ((Veᵀ * Ve) *ᵥ ei) i = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]; rfl
    rw [hVe, Matrix.one_mulVec] at h1; simp [ei] at h1
  have hquad : (Veᵀ * H * Ve) i i = (Ve *ᵥ ei) ⬝ᵥ (H *ᵥ (Ve *ᵥ ei)) := by
    have hve : Ve *ᵥ ei = fun r ↦ Ve r i := funext fun r ↦ by simp [ei, Matrix.mulVec]
    rw [hve]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hquad]; exact hH.dotProduct_mulVec_pos hne

/-- Strict positivity of every diagonal LQG weight $(V_e^\top H V_e)_{ii} > 0$ when $A + B L$ is
Schur stable, $W \ge 0$, $U > 0$, and $V_e^\top V_e = I$. -/
theorem diag_transpose_mul_lqgWatermarkWeight_pos [Fintype nx] [DecidableEq nx] [DecidableEq np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {L : Matrix np nx ℝ}
    {W : Matrix nx nx ℝ} {U Ve : Matrix np np ℝ}
    (hABL : (A + B * L).IsSchurStable) (hW : W.PosSemidef) (hU : U.PosDef)
    (hVe : Veᵀ * Ve = 1) (i : np) :
    0 < (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i i :=
  diag_transpose_mul_pos_of_posDef (posDef_lqgWatermarkWeight hABL hW hU) hVe i

end SpectralAndBudget

/-! ### Optimal CUSUM Eigenvalue Objective and Convexity -/

section OptCusumObjective
variable {nx np : Type*} [Fintype nx] [DecidableEq nx] [Fintype np]

/-- Optimal CUSUM watermark KLD-gain matrix
$H_{\mathrm{KLD}} = B^\top (I - K C)^\top \mathcal{L}_e (I - K C) B + B^\top C^\top C B$. -/
noncomputable def misoHkld (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) : Matrix np np ℝ :=
  Bᵀ * ((1 : Matrix nx nx ℝ) - K * C)ᵀ * misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L *
    ((1 : Matrix nx nx ℝ) - K * C) * B + Bᵀ * Cᵀ * C * B

/-- Definitional unfolding of `misoHkld`. -/
theorem misoHkld_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) :
    misoHkld A B C K L = Bᵀ * ((1 : Matrix nx nx ℝ) - K * C)ᵀ *
      misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L *
      ((1 : Matrix nx nx ℝ) - K * C) * B + Bᵀ * Cᵀ * C * B := by rfl

@[simp, grind =] lemma misoHkld_apply (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (i j : np) :
    misoHkld A B C K L i j = (Bᵀ * ((1 : Matrix nx nx ℝ) - K * C)ᵀ *
      misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L *
      ((1 : Matrix nx nx ℝ) - K * C) * B) i j + (Bᵀ * Cᵀ * C * B) i j := by rfl

/-- Exact equality `misoHkld A B C K L = misoWatermarkGainMe A B C K L`. -/
theorem misoHkld_eq_misoWatermarkGainMe (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) :
    misoHkld A B C K L = misoWatermarkGainMe A B C K L := by
  rw [misoHkld_def, misoWatermarkGainMe_def, misoWatermarkCoreMev_def]

/-- Positive semidefiniteness of `misoHkld` when $\mathcal{A}$ is Schur stable. -/
theorem posSemidef_misoHkld {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) : (misoHkld A B C K L).PosSemidef := by
  rw [misoHkld_eq_misoWatermarkGainMe]; exact posSemidef_misoWatermarkGainMe hcalA

/-- Unique Lyapunov characterization of `misoHkld` via any solution $\mathcal{L}_e$ of
$\mathcal{A}^\top \mathcal{L}_e \mathcal{A} - \mathcal{L}_e + (A + B L)^\top C^\top C (A + B L)
= 0$. -/
theorem misoHkld_of_lyapunov {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {Le : Matrix nx nx ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hLe : (attackFilterMatrix A B C K L)ᵀ * Le * attackFilterMatrix A B C K L - Le +
      (A + B * L)ᵀ * Cᵀ * C * (A + B * L) = 0) :
    Le = misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L ∧
      misoHkld A B C K L = Bᵀ * ((1 : Matrix nx nx ℝ) - K * C)ᵀ * Le *
        ((1 : Matrix nx nx ℝ) - K * C) * B + Bᵀ * Cᵀ * C * B := by
  have hEq := eq_misoStateCovEUnit_of_lyapunov hcalA hLe
  exact ⟨hEq, by rw [hEq, misoHkld_def]⟩

/-- Relative-degree $> 1$ simplification: when $C B = 0$, `misoHkld` equals
`misoWatermarkCoreMev`. -/
theorem misoHkld_of_mul_eq_zero (A : Matrix nx nx ℝ) {B : Matrix nx np ℝ}
    {C : Matrix (Fin 1) nx ℝ} (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (hCB : C * B = 0) :
    misoHkld A B C K L = misoWatermarkCoreMev A B C K L := by
  have h0 : Bᵀ * Cᵀ * C * B = 0 := by
    calc Bᵀ * Cᵀ * C * B = (C * B)ᵀ * (C * B) := by
          rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hCB, Matrix.mul_zero]
  rw [misoHkld_eq_misoWatermarkGainMe, misoWatermarkGainMe_def, h0, add_zero]

/-- Trace representation $(C(A + B L)\Sigma_{x^F e}(A + B L)^\top C^\top + C B \Sigma_e B^\top
C^\top)_{0,0} = \mathrm{tr}(H_{\mathrm{KLD}} \Sigma_e)$ under Schur stability of $\mathcal{A}$. -/
theorem trace_misoHkld_eq {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (Se : Matrix np np ℝ) :
    let calA := attackFilterMatrix A B C K L
    (C * (A + B * L) * attackStateCovE calA B C K Se * (A + B * L)ᵀ * Cᵀ +
      C * B * Se * Bᵀ * Cᵀ) 0 0 = (misoHkld A B C K L * Se).trace := by
  rw [misoHkld_eq_misoWatermarkGainMe]; exact trace_misoWatermarkGainMe_eq hcalA Se

/-- Eigenvalue-diagonalized trace expansion
$\mathrm{tr}(H_{\mathrm{KLD}} V_e \mathrm{diag}(\lambda) V_e^\top) =
\mathrm{tr}(V_e^\top H_{\mathrm{KLD}} V_e \mathrm{diag}(\lambda)) =
\sum_i (V_e^\top H_{\mathrm{KLD}} V_e)_{ii} \lambda_i$. -/
theorem trace_misoHkld_mul_diagonal_mul_transpose [DecidableEq np] (A : Matrix nx nx ℝ)
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ)
    (L : Matrix np nx ℝ) (Ve : Matrix np np ℝ) (lam : np → ℝ) :
    (misoHkld A B C K L * (Ve * Matrix.diagonal lam * Veᵀ)).trace =
        (Veᵀ * misoHkld A B C K L * Ve * Matrix.diagonal lam).trace ∧
      (misoHkld A B C K L * (Ve * Matrix.diagonal lam * Veᵀ)).trace =
        ∑ i : np, (Veᵀ * misoHkld A B C K L * Ve) i i * lam i :=
  trace_mul_orthogonal_diagonal (misoHkld A B C K L) Ve lam

/-- Affine eigenvalue expansion of `misoOptKld` on $\Sigma_e = V_e \mathrm{diag}(\lambda)
V_e^\top$. -/
theorem misoOptKld_mul_diagonal_mul_transpose [DecidableEq np] (A : Matrix nx nx ℝ)
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (Ve : Matrix np np ℝ)
    (lam : np → ℝ) :
    misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ) =
      2⁻¹ * ((misoAttackGainMz A B C K L ρ * σz_sq +
          ∑ i : np, (Veᵀ * misoHkld A B C K L * Ve) i i * lam i) / misoNormalInnovVar C R P - 1 -
        Real.log ((1 - ρ ^ 2) * σz_sq / misoNormalInnovVar C R P)) := by
  rw [misoOptKld_def, misoAttackInnovVar_def, ← misoHkld_eq_misoWatermarkGainMe,
    (trace_misoHkld_mul_diagonal_mul_transpose A B C K L Ve lam).2]

private lemma misoOptKld_eigenvalues_affine_comb [DecidableEq np] (A : Matrix nx nx ℝ)
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (Ve : Matrix np np ℝ)
    (x y : np → ℝ) {a b : ℝ} (hab : a + b = 1) :
    misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal (a • x + b • y) * Veᵀ) =
      a • misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal x * Veᵀ) +
        b • misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal y * Veᵀ) := by
  simp only [misoOptKld_mul_diagonal_mul_transpose, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sum_mul_affine_comb]
  have hb1 : b = 1 - a := by linarith
  rw [hb1]; ring

/-- Convexity of `misoOptKld` with respect to the eigenvalue vector $\lambda$ on `Set.univ`. -/
theorem convexOn_misoOptKld_eigenvalues [DecidableEq np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (Ve : Matrix np np ℝ) :
    ConvexOn ℝ Set.univ (fun lam : np → ℝ ↦
      misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ)) :=
  ⟨convex_univ, fun x _ y _ _ _ _ _ hab ↦
    (misoOptKld_eigenvalues_affine_comb A B C K L R P ρ σz_sq Ve x y hab).le⟩

/-- Concavity of `misoOptKld` with respect to the eigenvalue vector $\lambda$ on `Set.univ`. -/
theorem concaveOn_misoOptKld_eigenvalues [DecidableEq np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (Ve : Matrix np np ℝ) :
    ConcaveOn ℝ Set.univ (fun lam : np → ℝ ↦
      misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ)) :=
  ⟨convex_univ, fun x _ y _ _ _ _ _ hab ↦
    (misoOptKld_eigenvalues_affine_comb A B C K L R P ρ σz_sq Ve x y hab).ge⟩

end OptCusumObjective

/-! ### Sub-Optimal CUSUM Eigenvalue Objective, Partial Derivatives, Hessian, and Convexity -/

section SuboptCusumObjective
variable {nx np : Type*} [Fintype nx] [DecidableEq nx] [Fintype np]

/-- Rotated filtered-state watermark core matrix
$M_{em} = B_e^\top (I - K C)^\top \Sigma^e_{x^F} (I - K C) B_e$ where $B_e = B V_e$. -/
noncomputable def misoDiagMem (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (Ve : Matrix np np ℝ) : Matrix np np ℝ :=
  (B * Ve)ᵀ * ((1 : Matrix nx nx ℝ) - K * C)ᵀ *
    misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L * ((1 : Matrix nx nx ℝ) - K * C) *
    (B * Ve)

/-- Definitional unfolding of `misoDiagMem`. -/
theorem misoDiagMem_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (Ve : Matrix np np ℝ) :
    misoDiagMem A B C K L Ve = (B * Ve)ᵀ * ((1 : Matrix nx nx ℝ) - K * C)ᵀ *
      misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L * ((1 : Matrix nx nx ℝ) - K * C) *
      (B * Ve) := by rfl

@[simp, grind =] lemma misoDiagMem_apply (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (Ve : Matrix np np ℝ)
    (i j : np) :
    misoDiagMem A B C K L Ve i j = ((B * Ve)ᵀ * ((1 : Matrix nx nx ℝ) - K * C)ᵀ *
      misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L * ((1 : Matrix nx nx ℝ) - K * C) *
      (B * Ve)) i j := by rfl

/-- Congruence identity $M_{em} = V_e^\top M_{ev} V_e$. -/
theorem misoDiagMem_eq_conj (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (Ve : Matrix np np ℝ) :
    misoDiagMem A B C K L Ve = Veᵀ * misoWatermarkCoreMev A B C K L * Ve := by
  rw [misoDiagMem_def, misoWatermarkCoreMev_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Nonnegativity $[M_{em}]_{ii} \ge 0$ under Schur stability of $\mathcal{A}$. -/
theorem misoDiagMem_diag_nonneg {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} (Ve : Matrix np np ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (i : np) :
    0 ≤ misoDiagMem A B C K L Ve i i := by
  rw [misoDiagMem_eq_conj]
  exact (posSemidef_conj_transpose Ve (posSemidef_misoWatermarkCoreMev hcalA)).diag_nonneg

/-- Rotated total watermark KLD-gain matrix $M_{e\lambda} = M_{em} + B_e^\top C^\top C B_e$ where
$B_e = B V_e$. -/
noncomputable def misoDiagMelam (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (Ve : Matrix np np ℝ) : Matrix np np ℝ :=
  misoDiagMem A B C K L Ve + (B * Ve)ᵀ * Cᵀ * C * (B * Ve)

/-- Definitional unfolding of `misoDiagMelam`. -/
theorem misoDiagMelam_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (Ve : Matrix np np ℝ) :
    misoDiagMelam A B C K L Ve = misoDiagMem A B C K L Ve + (B * Ve)ᵀ * Cᵀ * C * (B * Ve) := by rfl

@[simp, grind =] lemma misoDiagMelam_apply (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (Ve : Matrix np np ℝ)
    (i j : np) :
    misoDiagMelam A B C K L Ve i j =
      misoDiagMem A B C K L Ve i j + ((B * Ve)ᵀ * Cᵀ * C * (B * Ve)) i j := by rfl

/-- Congruence identity $M_{e\lambda} = V_e^\top M_e V_e$. -/
theorem misoDiagMelam_eq_conj (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (Ve : Matrix np np ℝ) :
    misoDiagMelam A B C K L Ve = Veᵀ * misoWatermarkGainMe A B C K L * Ve := by
  rw [misoDiagMelam_def, misoDiagMem_eq_conj, misoWatermarkGainMe_def, Matrix.mul_add,
    Matrix.add_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Nonnegativity $[M_{e\lambda}]_{ii} \ge 0$ under Schur stability of $\mathcal{A}$. -/
theorem misoDiagMelam_diag_nonneg {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} (Ve : Matrix np np ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (i : np) :
    0 ≤ misoDiagMelam A B C K L Ve i i := by
  rw [misoDiagMelam_eq_conj]
  exact (posSemidef_conj_transpose Ve (posSemidef_misoWatermarkGainMe hcalA)).diag_nonneg

/-- Closed-form eigenvalue representation of `misoSuboptKld` on
$\Sigma_e = V_e \mathrm{diag}(\lambda)\, V_e^\top$. -/
theorem misoSuboptKld_mul_diagonal_mul_transpose [DecidableEq np] (A : Matrix nx nx ℝ)
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (Ve : Matrix np np ℝ)
    (lam : np → ℝ) :
    misoSuboptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ) =
      2⁻¹ * ((misoAttackGainMz A B C K L ρ * σz_sq +
          ∑ i : np, misoDiagMelam A B C K L Ve i i * lam i) / misoNormalInnovVar C R P - 1 -
        Real.log ((misoAttackGainMz A B C K L ρ * σz_sq +
          ∑ i : np, misoDiagMem A B C K L Ve i i * lam i) / misoNormalInnovVar C R P)) := by
  rw [misoSuboptKld_def, misoAttackInnovVar_sub_direct_eq, misoAttackInnovVar_def,
    (trace_mul_orthogonal_diagonal (misoWatermarkGainMe A B C K L) Ve lam).2,
    (trace_mul_orthogonal_diagonal (misoWatermarkCoreMev A B C K L) Ve lam).2,
    ← misoDiagMelam_eq_conj, ← misoDiagMem_eq_conj]

/-- Reciprocal log-denominator factor
$t_f = (M_z \sigma_z^2 + \sum_i [M_{em}]_{ii} \lambda_i)^{-1}$ of the sub-optimal CUSUM eigenvalue
objective. -/
noncomputable def misoSuboptDiagInvDenom (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) : ℝ :=
  (misoAttackGainMz A B C K L ρ * σz_sq + ∑ i : np, misoDiagMem A B C K L Ve i i * lam i)⁻¹

/-- Definitional unfolding of `misoSuboptDiagInvDenom`. -/
theorem misoSuboptDiagInvDenom_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) :
    misoSuboptDiagInvDenom A B C K L ρ σz_sq Ve lam =
      (misoAttackGainMz A B C K L ρ * σz_sq +
        ∑ i : np, misoDiagMem A B C K L Ve i i * lam i)⁻¹ := by rfl

/-- Strict positivity $t_f > 0$ when $\mathcal{A}$ is Schur stable, $|\rho| < 1$, $\sigma_z^2 > 0$,
and $\lambda_i \ge 0$. -/
theorem misoSuboptDiagInvDenom_pos {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {ρ σz_sq : ℝ}
    (Ve : Matrix np np ℝ) {lam : np → ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hρ : |ρ| < 1) (hσz : 0 < σz_sq) (hlam : ∀ i, 0 ≤ lam i) :
    0 < misoAttackGainMz A B C K L ρ * σz_sq + ∑ i : np, misoDiagMem A B C K L Ve i i * lam i ∧
      0 < misoSuboptDiagInvDenom A B C K L ρ σz_sq Ve lam := by
  have hden : 0 < misoAttackGainMz A B C K L ρ * σz_sq +
      ∑ i : np, misoDiagMem A B C K L Ve i i * lam i :=
    add_pos_of_pos_of_nonneg (mul_pos (misoAttackGainMz_pos hcalA hρ) hσz)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (misoDiagMem_diag_nonneg Ve hcalA i) (hlam i))
  exact ⟨hden, by rw [misoSuboptDiagInvDenom_def]; exact inv_pos.mpr hden⟩

/-- Exact first partial derivative of `misoSuboptKld` with respect to coordinate $\lambda_j$
(along `Function.update lam j`). -/
theorem hasDerivAt_misoSuboptKld_coord_update [DecidableEq np] {A : Matrix nx nx ℝ}
    {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    {R : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix nx nx ℝ} {ρ σz_sq : ℝ} (Ve : Matrix np np ℝ)
    {lam : np → ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) (hlam : ∀ k, 0 ≤ lam k) (j : np) :
    HasDerivAt (fun t ↦ misoSuboptKld A B C K L R P ρ σz_sq
        (Ve * Matrix.diagonal (Function.update lam j t) * Veᵀ))
      (2⁻¹ * (misoDiagMelam A B C K L Ve j j / misoNormalInnovVar C R P -
        misoDiagMem A B C K L Ve j j / (misoAttackGainMz A B C K L ρ * σz_sq +
          ∑ k : np, misoDiagMem A B C K L Ve k k * lam k))) (lam j) := by
  let Mz := misoAttackGainMz A B C K L ρ; let σγ := misoNormalInnovVar C R P
  let dem : np → ℝ := fun k ↦ misoDiagMem A B C K L Ve k k
  let delam : np → ℝ := fun k ↦ misoDiagMelam A B C K L Ve k k
  let N₀ : ℝ := Mz * σz_sq + ∑ k : np, delam k * lam k
  let D₀ : ℝ := Mz * σz_sq + ∑ k : np, dem k * lam k
  have hD₀ : 0 < D₀ := (misoSuboptDiagInvDenom_pos Ve hcalA hρ hσz hlam).1
  have hfun : (fun t ↦ misoSuboptKld A B C K L R P ρ σz_sq
        (Ve * Matrix.diagonal (Function.update lam j t) * Veᵀ)) =
      fun t ↦ 2⁻¹ * ((N₀ + delam j * (t - lam j)) / σγ - 1 -
        Real.log ((D₀ + dem j * (t - lam j)) / σγ)) := by
    ext t; rw [misoSuboptKld_mul_diagonal_mul_transpose, sum_mul_update_eq delam,
      sum_mul_update_eq dem]; dsimp only [N₀, D₀, Mz, σγ, delam, dem]; ring_nf
  rw [hfun]
  have hsub : HasDerivAt (fun t ↦ t - lam j) 1 (lam j) := (hasDerivAt_id (lam j)).sub_const (lam j)
  have hlin : HasDerivAt (fun t ↦ (N₀ + delam j * (t - lam j)) / σγ - 1) (delam j / σγ) (lam j) :=
    by simpa [mul_one] using (((hsub.const_mul (delam j)).const_add N₀).div_const σγ).sub_const 1
  have hinner : HasDerivAt (fun t ↦ (D₀ + dem j * (t - lam j)) / σγ) (dem j / σγ) (lam j) := by
    simpa [mul_one] using ((hsub.const_mul (dem j)).const_add D₀).div_const σγ
  have hval : (D₀ + dem j * (lam j - lam j)) / σγ = D₀ / σγ := by ring
  have hlog : HasDerivAt (fun t ↦ Real.log ((D₀ + dem j * (t - lam j)) / σγ)) (dem j / D₀)
      (lam j) := (hinner.log (by rw [hval]; exact (div_pos hD₀ hSγ).ne')).congr_deriv
    (by rw [hval, div_div_div_cancel_right₀ hSγ.ne'])
  exact (hlin.sub hlog).const_mul 2⁻¹

/-- Directional partial derivative of `misoSuboptKld` along `t ↦ lam + t • Pi.single j 1` at
`t = 0`. -/
theorem hasDerivAt_misoSuboptKld_single [DecidableEq np] {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    {R : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix nx nx ℝ} {ρ σz_sq : ℝ} (Ve : Matrix np np ℝ)
    {lam : np → ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) (hlam : ∀ k, 0 ≤ lam k) (j : np) :
    HasDerivAt (fun t : ℝ ↦ misoSuboptKld A B C K L R P ρ σz_sq
        (Ve * Matrix.diagonal (lam + t • Pi.single j (1 : ℝ)) * Veᵀ))
      (2⁻¹ * (misoDiagMelam A B C K L Ve j j / misoNormalInnovVar C R P -
        misoDiagMem A B C K L Ve j j / (misoAttackGainMz A B C K L ρ * σz_sq +
          ∑ k : np, misoDiagMem A B C K L Ve k k * lam k))) 0 := by
  have h0 := hasDerivAt_misoSuboptKld_coord_update Ve hcalA hρ hσz hSγ hlam j
  rw [← add_zero (lam j)] at h0
  exact ((h0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (lam j))).congr_deriv
    (mul_one _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_def]; rw [update_add_eq_add_smul_single])

/-- Hessian matrix $[H_s]_{ij} = \frac{1}{2} [M_{em}]_{ii} [M_{em}]_{jj} t_f^2$ of the sub-optimal
CUSUM eigenvalue objective. -/
noncomputable def misoSuboptDiagHessian (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) : Matrix np np ℝ :=
  Matrix.of fun i j ↦ 2⁻¹ * misoDiagMem A B C K L Ve i i * misoDiagMem A B C K L Ve j j *
    misoSuboptDiagInvDenom A B C K L ρ σz_sq Ve lam ^ 2

/-- Definitional unfolding of `misoSuboptDiagHessian`. -/
theorem misoSuboptDiagHessian_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) :
    misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam = Matrix.of fun i j ↦
      2⁻¹ * misoDiagMem A B C K L Ve i i * misoDiagMem A B C K L Ve j j *
        misoSuboptDiagInvDenom A B C K L ρ σz_sq Ve lam ^ 2 := by rfl

@[simp, grind =] lemma misoSuboptDiagHessian_apply (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) (i j : np) :
    misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam i j =
      2⁻¹ * misoDiagMem A B C K L Ve i i * misoDiagMem A B C K L Ve j j *
        misoSuboptDiagInvDenom A B C K L ρ σz_sq Ve lam ^ 2 := by rfl

/-- Rank-one outer-product factorization $H_s = (\frac{1}{2} t_f^2)\, d d^\top$ where
$d_i = [M_{em}]_{ii}$. -/
theorem misoSuboptDiagHessian_eq_smul_vecMulVec (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) :
    let d : np → ℝ := fun i ↦ misoDiagMem A B C K L Ve i i
    misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam =
      (2⁻¹ * misoSuboptDiagInvDenom A B C K L ρ σz_sq Ve lam ^ 2) • Matrix.vecMulVec d d := by
  intro d; ext i j
  simp only [misoSuboptDiagHessian_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, d]
  ring

/-- Exact second partial derivative $\frac{\partial}{\partial \lambda_i}
\frac{\partial f}{\partial \lambda_j} = [H_s]_{ij}$ of the sub-optimal CUSUM eigenvalue
objective. -/
theorem hasDerivAt_deriv_misoSuboptKld_coord_update [DecidableEq np] {A : Matrix nx nx ℝ}
    {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) {ρ σz_sq : ℝ} (Ve : Matrix np np ℝ)
    {lam : np → ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hlam : ∀ k, 0 ≤ lam k) (i j : np) :
    HasDerivAt (fun t ↦ 2⁻¹ * (misoDiagMelam A B C K L Ve j j / misoNormalInnovVar C R P -
        misoDiagMem A B C K L Ve j j / (misoAttackGainMz A B C K L ρ * σz_sq +
          ∑ k : np, misoDiagMem A B C K L Ve k k * Function.update lam i t k)))
      (misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam i j) (lam i) := by
  let Mz := misoAttackGainMz A B C K L ρ
  let dem : np → ℝ := fun k ↦ misoDiagMem A B C K L Ve k k
  let D₀ : ℝ := Mz * σz_sq + ∑ k : np, dem k * lam k
  have hD₀ : 0 < D₀ := (misoSuboptDiagInvDenom_pos Ve hcalA hρ hσz hlam).1
  have hden : HasDerivAt
      (fun t ↦ Mz * σz_sq + ∑ k : np, dem k * Function.update lam i t k) (dem i) (lam i) := by
    have hfun : (fun t ↦ Mz * σz_sq + ∑ k : np, dem k * Function.update lam i t k) =
        fun t ↦ D₀ + dem i * (t - lam i) := by
      ext t; rw [sum_mul_update_eq dem]; dsimp only [D₀]; ring
    rw [hfun]
    simpa [mul_one] using
      (((hasDerivAt_id (lam i)).sub_const (lam i)).const_mul (dem i)).const_add D₀
  have hval : Mz * σz_sq + ∑ k : np, dem k * Function.update lam i (lam i) k = D₀ := by
    rw [Function.update_eq_self]
  have hquot : HasDerivAt
      (fun t ↦ dem j / (Mz * σz_sq + ∑ k : np, dem k * Function.update lam i t k))
      (-(dem j * dem i) / D₀ ^ 2) (lam i) := by
    simp_rw [div_eq_mul_inv]
    convert (hden.inv (by rw [hval]; exact hD₀.ne')).const_mul (dem j) using 1
    rw [hval]; ring
  convert ((hasDerivAt_const (lam i)
      (misoDiagMelam A B C K L Ve j j / misoNormalInnovVar C R P)).sub hquot).const_mul 2⁻¹ using 1
  rw [misoSuboptDiagHessian_apply, misoSuboptDiagInvDenom_def]
  dsimp only [D₀, Mz, dem]; field_simp [hD₀.ne']; ring

/-- Symmetry $H_s^\top = H_s$ of `misoSuboptDiagHessian`. -/
theorem isSymm_misoSuboptDiagHessian (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) :
    (misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, misoSuboptDiagHessian_apply]; ring

/-- Positive semidefiniteness of `misoSuboptDiagHessian`. -/
theorem posSemidef_misoSuboptDiagHessian (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) :
    (misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam)) fun x ↦ ?_
  rw [misoSuboptDiagHessian_eq_smul_vecMulVec]
  let d : np → ℝ := fun i ↦ misoDiagMem A B C K L Ve i i
  let tf := misoSuboptDiagInvDenom A B C K L ρ σz_sq Ve lam
  have hquad : star x ⬝ᵥ (((2⁻¹ * tf ^ 2) • Matrix.vecMulVec d d) *ᵥ x) =
      (2⁻¹ * tf ^ 2) * (d ⬝ᵥ x) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, sq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; positivity

/-- Vanishing of every $2 \times 2$ minor determinant of the rank-one Hessian $H_s$. -/
theorem minor_two_misoSuboptDiagHessian_eq_zero (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) (i₁ i₂ j₁ j₂ : np) :
    misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam i₁ j₁ *
        misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam i₂ j₂ -
      misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam i₁ j₂ *
        misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam i₂ j₁ = 0 := by
  simp only [misoSuboptDiagHessian_apply]; ring

/-- Determinant of any $2 \times 2$ submatrix of `misoSuboptDiagHessian` equals zero. -/
theorem det_submatrix_two_misoSuboptDiagHessian (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ σz_sq : ℝ)
    (Ve : Matrix np np ℝ) (lam : np → ℝ) (r c : Fin 2 → np) :
    ((misoSuboptDiagHessian A B C K L ρ σz_sq Ve lam).submatrix r c).det = 0 := by
  rw [Matrix.det_fin_two]
  exact minor_two_misoSuboptDiagHessian_eq_zero A B C K L ρ σz_sq Ve lam (r 0) (r 1) (c 0) (c 1)

/-- Convexity of `misoSuboptKld` with respect to $\lambda$ on the nonnegative orthant
$\{\lambda \mid \forall i,\, \lambda_i \ge 0\}$ when $\mathcal{A}$ is Schur stable, $|\rho| < 1$,
$\sigma_z^2 > 0$, and $\sigma_\gamma^2 > 0$. -/
theorem convexOn_misoSuboptKld_eigenvalues [DecidableEq np] {A : Matrix nx nx ℝ}
    {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    {R : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix nx nx ℝ} {ρ σz_sq : ℝ} (Ve : Matrix np np ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) :
    ConvexOn ℝ {lam : np → ℝ | ∀ i, 0 ≤ lam i}
      (fun lam ↦ misoSuboptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ)) := by
  refine ⟨convex_nonneg_orthant, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let Mz := misoAttackGainMz A B C K L ρ; let σγ := misoNormalInnovVar C R P
  let dem : np → ℝ := fun i ↦ misoDiagMem A B C K L Ve i i
  let delam : np → ℝ := fun i ↦ misoDiagMelam A B C K L Ve i i
  let g : (np → ℝ) → ℝ := fun lam ↦ (Mz * σz_sq + ∑ i : np, dem i * lam i) / σγ
  have hg_pos : ∀ {lam : np → ℝ}, (∀ i, 0 ≤ lam i) → 0 < g lam := fun hlam ↦
    div_pos (misoSuboptDiagInvDenom_pos Ve hcalA hρ hσz hlam).1 hSγ
  have hb1 : b = 1 - a := by linarith
  have hg_aff : g (a • x + b • y) = a * g x + b * g y := by
    dsimp only [g]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_mul_affine_comb]
    rw [hb1]; ring
  have hlog_conc : a * Real.log (g x) + b * Real.log (g y) ≤ Real.log (g (a • x + b • y)) := by
    rw [hg_aff]; exact strictConcaveOn_log_Ioi.concaveOn.2 (hg_pos hx) (hg_pos hy) ha hb hab
  simp only [misoSuboptKld_mul_diagonal_mul_transpose, smul_eq_mul]
  change 2⁻¹ * ((Mz * σz_sq + ∑ i, delam i * (a • x + b • y) i) / σγ - 1 -
        Real.log (g (a • x + b • y))) ≤
      a * (2⁻¹ * ((Mz * σz_sq + ∑ i, delam i * x i) / σγ - 1 - Real.log (g x))) +
        b * (2⁻¹ * ((Mz * σz_sq + ∑ i, delam i * y i) / σγ - 1 - Real.log (g y)))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_mul_affine_comb]
  have hlin_aff : (Mz * σz_sq + (a * ∑ i, delam i * x i + b * ∑ i, delam i * y i)) / σγ - 1 =
      a * ((Mz * σz_sq + ∑ i, delam i * x i) / σγ - 1) +
        b * ((Mz * σz_sq + ∑ i, delam i * y i) / σγ - 1) := by rw [hb1]; ring
  linarith

end SuboptCusumObjective

/-! ### Simplex Extreme-Point Maximization, Rank-One Reduction, and Counterexamples -/

section SimplexExtremePointAndRankOne
variable {nx np : Type*} [Fintype np] [DecidableEq np]

private lemma axisVertex_props {h : np → ℝ} {J : ℝ} (hh : ∀ i, 0 < h i) (hJ : 0 ≤ J) (i : np) :
    let v : np → ℝ := (J / h i) • Pi.single i (1 : ℝ)
    (∀ k, 0 ≤ v k) ∧ (∑ k : np, h k * v k = J) ∧ {k : np | v k ≠ 0}.Subsingleton := by
  intro v
  refine ⟨fun k ↦ ?_, ?_, fun a ha b hb ↦ ?_⟩
  · dsimp only [v]; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki; simp [div_nonneg hJ (hh k).le]
    · simp [hki]
  · have hterm : ∀ k : np, h k * v k = if k = i then J else 0 := fun k ↦ by
      dsimp only [v]; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hki : k = i
      · subst hki; simp only [Pi.single_eq_same, mul_one, ↓reduceIte]
        exact mul_div_cancel₀ J (hh k).ne'
      · simp [hki]
    simp_rw [hterm]; simp
  · rw [Set.mem_ofPred_eq] at ha hb
    have hai : a = i := by by_contra hne; exact ha (by simp [v, hne])
    have hbi : b = i := by by_contra hne; exact hb (by simp [v, hne])
    exact hai.trans hbi.symm

/-- Weighted-simplex Jensen bound: for any function `f` convex on the nonnegative orthant, every
point $\lambda \ge 0$ satisfying $\sum_i h_i \lambda_i \le J$ ($h_i > 0$, $J > 0$) obeys
$f(\lambda) \le (1 - \sum_i w_i) f(0) + \sum_i w_i f((J / h_i) e_i)$ where
$w_i = h_i \lambda_i / J$. -/
theorem jensen_weighted_simplex_le {h : np → ℝ} {J : ℝ} {f : (np → ℝ) → ℝ}
    (hh : ∀ i, 0 < h i) (hJ : 0 < J)
    (hf : ConvexOn ℝ {lam : np → ℝ | ∀ i, 0 ≤ lam i} f)
    {lam : np → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : np, h i * lam i ≤ J) :
    f lam ≤ (1 - ∑ i : np, h i * lam i / J) * f 0 +
      ∑ i : np, (h i * lam i / J) * f ((J / h i) • Pi.single i (1 : ℝ)) := by
  let w : np → ℝ := fun i ↦ h i * lam i / J
  let wt : Option np → ℝ
    | none => 1 - ∑ i : np, w i
    | some i => w i
  let pt : Option np → np → ℝ
    | none => 0
    | some i => (J / h i) • Pi.single i (1 : ℝ)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (mul_nonneg (hh i).le (hlam i)) hJ.le
  have hsum_w : ∑ i : np, w i ≤ 1 := by
    dsimp only [w]; rw [← Finset.sum_div]; exact (div_le_one hJ).mpr hsum
  have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option np)), 0 ≤ wt o := by
    rintro (_ | i) _
    · exact sub_nonneg.mpr hsum_w
    · exact hw_nn i
  have hwt_sum : ∑ o ∈ (Finset.univ : Finset (Option np)), wt o = 1 := by
    rw [Fintype.sum_option]; dsimp only [wt]; ring
  have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option np)),
      pt o ∈ {x : np → ℝ | ∀ k, 0 ≤ x k} := by
    rintro (_ | i) _
    · exact fun _ ↦ le_rfl
    · exact (axisVertex_props hh hJ.le i).1
  have hcomb : ∑ o ∈ (Finset.univ : Finset (Option np)), wt o • pt o = lam := by
    rw [Fintype.sum_option]; dsimp only [wt, pt]; rw [smul_zero, zero_add]
    ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i : np, w i * ((J / h i) * (Pi.single i (1 : ℝ) : np → ℝ) k) =
        if i = k then lam k else 0 := fun i ↦ by
      by_cases hik : i = k
      · subst hik
        have hhi := (hh i).ne'; have hJne := hJ.ne'
        simp only [Pi.single_eq_same, ↓reduceIte, w]; field_simp
      · simp [hik]
    simp_rw [hterm]; simp
  have hj := hf.map_sum_le hwt_nn hwt_sum hpt_mem
  rw [hcomb, Fintype.sum_option] at hj
  simpa only [wt, pt, w, smul_eq_mul] using hj

private lemma strict_max_zero_of_convexOn_simplex {h : np → ℝ} {J : ℝ} {f : (np → ℝ) → ℝ}
    (hh : ∀ i, 0 < h i) (hJ : 0 < J)
    (hf : ConvexOn ℝ {lam : np → ℝ | ∀ i, 0 ≤ lam i} f)
    (h0_gt : ∀ i : np, f ((J / h i) • Pi.single i (1 : ℝ)) < f 0)
    {lam : np → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : np, h i * lam i ≤ J) (hne : lam ≠ 0) :
    f lam < f 0 := by
  have hj := jensen_weighted_simplex_le hh hJ hf hlam hsum
  have hex : ∃ i₀ : np, lam i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hw_nn : ∀ i, 0 ≤ h i * lam i / J := fun i ↦
    div_nonneg (mul_nonneg (hh i).le (hlam i)) hJ.le
  have hw_pos : 0 < h i₀ * lam i₀ / J :=
    div_pos (mul_pos (hh i₀) (lt_of_le_of_ne (hlam i₀) (Ne.symm hi₀))) hJ
  have hlt := Finset.sum_lt_sum
    (fun i _ ↦ mul_le_mul_of_nonneg_left (h0_gt i).le (hw_nn i))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (h0_gt i₀) hw_pos⟩
  rw [← Finset.sum_mul] at hlt
  linarith

/-- Extreme-point global maximization on a weighted simplex: for any `f` convex on
$\{\lambda \mid \forall i,\, \lambda_i \ge 0\}$, $h_i > 0$, and $J \ge 0$, there exists a global
maximizer $\lambda^*$ over $\{\lambda \mid (\forall i,\, \lambda_i \ge 0) \wedge \sum_i h_i
\lambda_i \le J\}$ with at most one non-zero coordinate ($\lambda^* = 0$ or
$\lambda^* = (J / h_i) e_i$). -/
theorem exists_extreme_maximizer_of_convexOn_simplex {h : np → ℝ} {J : ℝ} {f : (np → ℝ) → ℝ}
    (hh : ∀ i, 0 < h i) (hJ : 0 ≤ J)
    (hf : ConvexOn ℝ {lam : np → ℝ | ∀ i, 0 ≤ lam i} f) :
    ∃ lam_star : np → ℝ,
      ((∀ i, 0 ≤ lam_star i) ∧ ∑ i : np, h i * lam_star i ≤ J) ∧
      {i : np | lam_star i ≠ 0}.Subsingleton ∧
      (lam_star = 0 ∨ ∃ i : np, lam_star = (J / h i) • Pi.single i (1 : ℝ)) ∧
      ∀ lam : np → ℝ, (∀ i, 0 ≤ lam i) → ∑ i : np, h i * lam i ≤ J → f lam ≤ f lam_star := by
  rcases hJ.eq_or_lt with rfl | hJ_pos
  · refine ⟨0, ⟨fun _ ↦ le_rfl, by simp⟩, by simp, Or.inl rfl, fun lam hlam hsum ↦ ?_⟩
    have h0 : lam = 0 := funext fun i ↦ by
      have hle : h i * lam i ≤ 0 :=
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hh k).le (hlam k))
          (Finset.mem_univ i)).trans hsum
      exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg (hh i).le (hlam i)))).resolve_left
        (hh i).ne'
    rw [h0]
  · let pt : Option np → np → ℝ
      | none => 0
      | some i => (J / h i) • Pi.single i (1 : ℝ)
    obtain ⟨o_star, _, ho_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Option np))
      (fun o ↦ f (pt o)) ⟨none, Finset.mem_univ _⟩
    refine ⟨pt o_star, ?_, ?_, ?_, fun lam hlam hsum ↦ ?_⟩
    · cases o_star with
      | none => exact ⟨fun _ ↦ le_rfl, by simp [pt, hJ_pos.le]⟩
      | some i =>
        obtain ⟨hnn, heq, _⟩ := axisVertex_props hh hJ_pos.le i
        exact ⟨hnn, heq.le⟩
    · cases o_star with
      | none => simp [pt]
      | some i => exact (axisVertex_props hh hJ_pos.le i).2.2
    · cases o_star with
      | none => exact Or.inl rfl
      | some i => exact Or.inr ⟨i, rfl⟩
    · have hj := jensen_weighted_simplex_le hh hJ_pos hf hlam hsum
      have hw_nn : ∀ i, 0 ≤ h i * lam i / J := fun i ↦
        div_nonneg (mul_nonneg (hh i).le (hlam i)) hJ_pos.le
      have hsum_w : ∑ i : np, h i * lam i / J ≤ 1 := by
        rw [← Finset.sum_div]; exact (div_le_one hJ_pos).mpr hsum
      have h1 : (1 - ∑ i : np, h i * lam i / J) * f 0 ≤
          (1 - ∑ i : np, h i * lam i / J) * f (pt o_star) :=
        mul_le_mul_of_nonneg_left (ho_max none (Finset.mem_univ _)) (sub_nonneg.mpr hsum_w)
      have h2 : ∑ i : np, (h i * lam i / J) * f ((J / h i) • Pi.single i (1 : ℝ)) ≤
          (∑ i : np, h i * lam i / J) * f (pt o_star) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (ho_max (some i) (Finset.mem_univ _)) (hw_nn i)
      linarith

/-- Axis-vertex global maximization on a weighted simplex: when $J > 0$, $h_i > 0$, and at least
one axis vertex matches or exceeds $f(0)$, there exists $i^* \in \mathrm{np}$ such that
$\lambda^* = (J / h_{i^*}) e_{i^*}$ is feasible, has a unique non-zero entry, and globally maximizes
`f`. -/
theorem exists_axisVertex_maximizer_of_convexOn_simplex {h : np → ℝ} {J : ℝ} {f : (np → ℝ) → ℝ}
    (hh : ∀ i, 0 < h i) (hJ : 0 < J)
    (hf : ConvexOn ℝ {lam : np → ℝ | ∀ i, 0 ≤ lam i} f)
    (hbeat : ∃ i₀ : np, f 0 ≤ f ((J / h i₀) • Pi.single i₀ (1 : ℝ))) :
    ∃ i_star : np,
      let lam_star : np → ℝ := (J / h i_star) • Pi.single i_star (1 : ℝ)
      (∀ i, 0 ≤ lam_star i) ∧ (∑ i : np, h i * lam_star i = J) ∧
      (∃! i : np, lam_star i ≠ 0) ∧
      ∀ lam : np → ℝ, (∀ i, 0 ≤ lam i) → ∑ i : np, h i * lam i ≤ J → f lam ≤ f lam_star := by
  obtain ⟨i₀, hi₀⟩ := hbeat
  obtain ⟨lam_s, _, _, hor, hmax⟩ := exists_extreme_maximizer_of_convexOn_simplex hh hJ.le hf
  have hpick : ∃ i_star : np, ∀ lam : np → ℝ, (∀ i, 0 ≤ lam i) → ∑ i : np, h i * lam i ≤ J →
      f lam ≤ f ((J / h i_star) • Pi.single i_star (1 : ℝ)) := by
    rcases hor with rfl | ⟨i_star, rfl⟩
    · exact ⟨i₀, fun lam hlam hsum ↦ (hmax lam hlam hsum).trans hi₀⟩
    · exact ⟨i_star, hmax⟩
  obtain ⟨i_star, hi_max⟩ := hpick
  obtain ⟨hnn, hsum_eq, _⟩ := axisVertex_props hh hJ.le i_star
  refine ⟨i_star, hnn, hsum_eq, ⟨i_star, ?_, fun k hk ↦ ?_⟩, hi_max⟩
  · simp [(div_pos hJ (hh i_star)).ne']
  · by_contra hne; exact hk (by simp [hne])

section MisoMaximizers
variable [Fintype nx] [DecidableEq nx]

/-- **Optimal CUSUM Single-Channel Eigenvalue Maximizer**: for any nonempty input space `np`,
Schur-stable $\mathcal{A}$, $\sigma_\gamma^2 > 0$, $H > 0$, $V_e^\top V_e = I$, and budget $J > 0$,
there exists a channel $i^*$ such that $\lambda^* = (J / (V_e^\top H V_e)_{i^* i^*}) e_{i^*}$
attains full budget $\Delta\mathrm{LQG} = J$, has a unique non-zero diagonal entry, and globally
maximizes `misoOptKld` over all feasible nonnegative $\lambda$. -/
theorem exists_single_nonzero_maximizer_misoOptKld [Nonempty np] {A : Matrix nx nx ℝ}
    {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    {R : Matrix (Fin 1) (Fin 1) ℝ} {P W : Matrix nx nx ℝ} {U Ve : Matrix np np ℝ} {ρ σz_sq J : ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hSγ : 0 < misoNormalInnovVar C R P)
    (hH : (lqgWatermarkWeight A B L W U).PosDef) (hVe : Veᵀ * Ve = 1) (hJ : 0 < J) :
    ∃ i_star : np,
      let h : np → ℝ := fun i ↦ (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i i
      let lam_star : np → ℝ := (J / h i_star) • Pi.single i_star (1 : ℝ)
      (∀ i, 0 ≤ lam_star i) ∧ deltaLQG A B L W U (Ve * Matrix.diagonal lam_star * Veᵀ) = J ∧
      (∃! i : np, lam_star i ≠ 0) ∧
      ∀ lam : np → ℝ, (∀ i, 0 ≤ lam i) →
        deltaLQG A B L W U (Ve * Matrix.diagonal lam * Veᵀ) ≤ J →
        misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ) ≤
          misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam_star * Veᵀ) := by
  let h : np → ℝ := fun i ↦ (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i i
  have hh : ∀ i, 0 < h i := diag_transpose_mul_pos_of_posDef hH hVe
  let f : (np → ℝ) → ℝ := fun lam ↦
    misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ)
  have hf : ConvexOn ℝ {lam : np → ℝ | ∀ i, 0 ≤ lam i} f :=
    (convexOn_misoOptKld_eigenvalues A B C K L R P ρ σz_sq Ve).subset (Set.subset_univ _)
      convex_nonneg_orthant
  obtain ⟨i₀⟩ := ‹Nonempty np›
  have hbeat : ∃ i : np, f 0 ≤ f ((J / h i) • Pi.single i (1 : ℝ)) := by
    refine ⟨i₀, ?_⟩; dsimp only [f]
    rw [misoOptKld_mul_diagonal_mul_transpose, misoOptKld_mul_diagonal_mul_transpose]
    have hnn : 0 ≤ ∑ i : np, (Veᵀ * misoHkld A B C K L * Ve) i i *
        ((J / h i₀) • Pi.single i₀ (1 : ℝ)) i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (posSemidef_conj_transpose Ve (posSemidef_misoHkld hcalA)).diag_nonneg
        ((axisVertex_props hh hJ.le i₀).1 i)
    have h0 : (∑ i : np, (Veᵀ * misoHkld A B C K L * Ve) i i * (0 : np → ℝ) i) = 0 := by simp
    rw [h0, add_zero]
    linarith [div_le_div_of_nonneg_right
      (show misoAttackGainMz A B C K L ρ * σz_sq ≤ misoAttackGainMz A B C K L ρ * σz_sq +
        ∑ i, (Veᵀ * misoHkld A B C K L * Ve) i i * ((J / h i₀) • Pi.single i₀ (1 : ℝ)) i by
          linarith) hSγ.le]
  obtain ⟨i_star, hnn, hsum_eq, huniq, hmax⟩ :=
    exists_axisVertex_maximizer_of_convexOn_simplex hh hJ hf hbeat
  refine ⟨i_star, hnn, ?_, huniq, fun lam hlam hbud ↦ hmax lam hlam ?_⟩
  · rw [deltaLQG_mul_diagonal_mul_transpose]; exact hsum_eq
  · rwa [deltaLQG_mul_diagonal_mul_transpose] at hbud

/-- **Strict Uniqueness of the Optimal CUSUM Single-Channel Maximizer**: when channel $i^*$ has
strictly positive KLD gain $(V_e^\top H_{\mathrm{KLD}} V_e)_{i^* i^*} > 0$ and strictly dominates
every other channel in gain-to-cost ratio, $\lambda^* = (J / h_{i^*}) e_{i^*}$ is the strict unique
global maximizer of `misoOptKld`. -/
theorem unique_maximizer_misoOptKld_of_ratio_lt {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    {R : Matrix (Fin 1) (Fin 1) ℝ} {P W : Matrix nx nx ℝ} {U Ve : Matrix np np ℝ}
    {ρ σz_sq J : ℝ} {i_star : np} (hSγ : 0 < misoNormalInnovVar C R P)
    (hH : (lqgWatermarkWeight A B L W U).PosDef) (hVe : Veᵀ * Ve = 1) (hJ : 0 < J)
    (hpos : 0 < (Veᵀ * misoHkld A B C K L * Ve) i_star i_star)
    (hratio : ∀ j : np, j ≠ i_star →
      (Veᵀ * misoHkld A B C K L * Ve) j j / (Veᵀ * lqgWatermarkWeight A B L W U * Ve) j j <
        (Veᵀ * misoHkld A B C K L * Ve) i_star i_star /
          (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i_star i_star)
    {lam : np → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hbud : deltaLQG A B L W U (Ve * Matrix.diagonal lam * Veᵀ) ≤ J)
    (hne : lam ≠ (J / (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i_star i_star) •
      Pi.single i_star (1 : ℝ)) :
    let h_star := (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i_star i_star
    let lam_star : np → ℝ := (J / h_star) • Pi.single i_star (1 : ℝ)
    misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ) <
      misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam_star * Veᵀ) := by
  intro h_star lam_star
  let h : np → ℝ := fun j ↦ (Veᵀ * lqgWatermarkWeight A B L W U * Ve) j j
  let g : np → ℝ := fun j ↦ (Veᵀ * misoHkld A B C K L * Ve) j j
  have hh : ∀ j, 0 < h j := diag_transpose_mul_pos_of_posDef hH hVe
  rw [deltaLQG_mul_diagonal_mul_transpose] at hbud; change ∑ j : np, h j * lam j ≤ J at hbud
  let r_star : ℝ := g i_star / h i_star
  have hr_pos : 0 < r_star := div_pos hpos (hh i_star)
  have hterm_le : ∀ j : np, g j * lam j ≤ r_star * (h j * lam j) := fun j ↦ by
    by_cases hj : j = i_star
    · subst hj; exact le_of_eq (by dsimp only [r_star]; field_simp [(hh j).ne'])
    · rw [show g j * lam j = (g j / h j) * (h j * lam j) by field_simp [(hh j).ne']]
      exact mul_le_mul_of_nonneg_right (hratio j hj).le (mul_nonneg (hh j).le (hlam j))
  have hsum_strict : ∑ j : np, g j * lam j < r_star * J := by
    by_cases hall_zero : ∀ j : np, j ≠ i_star → lam j = 0
    · have hsingle : ∀ d : np → ℝ, ∑ j : np, d j * lam j = d i_star * lam i_star := fun d ↦
        Finset.sum_eq_single i_star (fun j _ hj ↦ by rw [hall_zero j hj, mul_zero])
          (fun hc ↦ absurd (Finset.mem_univ _) hc)
      have hlt_J : h i_star * lam i_star < J := by
        refine lt_of_le_of_ne (hsingle h ▸ hbud) fun heq ↦ hne ?_
        ext j; by_cases hj : j = i_star
        · subst hj; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at heq ⊢
          exact eq_div_of_mul_eq (hh j).ne' (by dsimp only [h_star, h] at heq ⊢; linarith)
        · rw [hall_zero j hj]; simp only [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul,
            mul_zero]
      rw [hsingle g, show g i_star * lam i_star = r_star * (h i_star * lam i_star) by
        dsimp only [r_star]; field_simp [(hh i_star).ne']]
      exact mul_lt_mul_of_pos_left hlt_J hr_pos
    · push Not at hall_zero; obtain ⟨j₀, hj₀_ne, hj₀_nz⟩ := hall_zero
      have hj₀_strict : g j₀ * lam j₀ < r_star * (h j₀ * lam j₀) := by
        rw [show g j₀ * lam j₀ = (g j₀ / h j₀) * (h j₀ * lam j₀) by field_simp [(hh j₀).ne']]
        exact mul_lt_mul_of_pos_right (hratio j₀ hj₀_ne)
          (mul_pos (hh j₀) (lt_of_le_of_ne (hlam j₀) (Ne.symm hj₀_nz)))
      have hlt_sum := Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨j₀, Finset.mem_univ j₀, hj₀_strict⟩
      rw [← Finset.mul_sum] at hlt_sum
      exact hlt_sum.trans_le (mul_le_mul_of_nonneg_left hbud hr_pos.le)
  have hstar_sum : ∑ j : np, g j * lam_star j = r_star * J := by
    rw [Finset.sum_eq_single i_star]
    · simp only [lam_star, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      dsimp only [h_star, r_star, h]; field_simp [(hh i_star).ne']
    · intro j _ hj
      simp only [lam_star, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [misoOptKld_mul_diagonal_mul_transpose, misoOptKld_mul_diagonal_mul_transpose]
  change 2⁻¹ * ((misoAttackGainMz A B C K L ρ * σz_sq + ∑ j, g j * lam j) /
        misoNormalInnovVar C R P - 1 - _) <
      2⁻¹ * ((misoAttackGainMz A B C K L ρ * σz_sq + ∑ j, g j * lam_star j) /
        misoNormalInnovVar C R P - 1 - _)
  rw [hstar_sum]
  linarith [div_lt_div_of_pos_right (show misoAttackGainMz A B C K L ρ * σz_sq + ∑ j, g j * lam j <
    misoAttackGainMz A B C K L ρ * σz_sq + r_star * J by linarith) hSγ]

/-- **Sub-Optimal CUSUM Repaired Extreme-Point Maximizer**: under Schur-stable $\mathcal{A}$,
$|\rho| < 1$, $\sigma_z^2 > 0$, $\sigma_\gamma^2 > 0$, $H > 0$, $V_e^\top V_e = I$, and $J \ge 0$,
there exists a global maximizer $\lambda^*$ of `misoSuboptKld` with at most one non-zero diagonal
entry ($\lambda^* = 0$ or $\lambda^* = (J / h_i) e_i$). -/
theorem exists_atMostOne_nonzero_maximizer_misoSuboptKld {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    {R : Matrix (Fin 1) (Fin 1) ℝ} {P W : Matrix nx nx ℝ} {U Ve : Matrix np np ℝ} {ρ σz_sq J : ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1) (hσz : 0 < σz_sq)
    (hSγ : 0 < misoNormalInnovVar C R P) (hH : (lqgWatermarkWeight A B L W U).PosDef)
    (hVe : Veᵀ * Ve = 1) (hJ : 0 ≤ J) :
    let h : np → ℝ := fun i ↦ (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i i
    ∃ lam_star : np → ℝ,
      ((∀ i, 0 ≤ lam_star i) ∧ deltaLQG A B L W U (Ve * Matrix.diagonal lam_star * Veᵀ) ≤ J) ∧
      {i : np | lam_star i ≠ 0}.Subsingleton ∧
      (lam_star = 0 ∨ ∃ i : np, lam_star = (J / h i) • Pi.single i (1 : ℝ)) ∧
      ∀ lam : np → ℝ, (∀ i, 0 ≤ lam i) →
        deltaLQG A B L W U (Ve * Matrix.diagonal lam * Veᵀ) ≤ J →
        misoSuboptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ) ≤
          misoSuboptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam_star * Veᵀ) := by
  intro h
  obtain ⟨lam_star, ⟨hnn, hsum⟩, hsub, hor, hmax⟩ := exists_extreme_maximizer_of_convexOn_simplex
    (diag_transpose_mul_pos_of_posDef hH hVe) hJ
    (convexOn_misoSuboptKld_eigenvalues (R := R) (P := P) Ve hcalA hρ hσz hSγ)
  refine ⟨lam_star, ⟨hnn, ?_⟩, hsub, hor, fun lam hlam hbud ↦ hmax lam hlam ?_⟩
  · rwa [deltaLQG_mul_diagonal_mul_transpose]
  · rwa [deltaLQG_mul_diagonal_mul_transpose] at hbud

/-- **Sub-Optimal CUSUM Single-Channel Maximizer under Positive Axis Gain**: when $J > 0$ and at
least one single-channel vertex matches or exceeds the zero-watermark sub-optimal KLD, there exists
a channel $i^*$ such that $\lambda^* = (J / h_{i^*}) e_{i^*}$ has a unique non-zero diagonal entry
and globally maximizes `misoSuboptKld`. -/
theorem exists_single_nonzero_maximizer_misoSuboptKld_of_gt_zero
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ}
    {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ} {P W : Matrix nx nx ℝ}
    {U Ve : Matrix np np ℝ} {ρ σz_sq J : ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hρ : |ρ| < 1) (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P)
    (hH : (lqgWatermarkWeight A B L W U).PosDef) (hVe : Veᵀ * Ve = 1) (hJ : 0 < J)
    (hbeat : ∃ i₀ : np, misoSuboptKld A B C K L R P ρ σz_sq 0 ≤
      misoSuboptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal
        ((J / (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i₀ i₀) • Pi.single i₀ (1 : ℝ)) * Veᵀ)) :
    ∃ i_star : np,
      let h : np → ℝ := fun i ↦ (Veᵀ * lqgWatermarkWeight A B L W U * Ve) i i
      let lam_star : np → ℝ := (J / h i_star) • Pi.single i_star (1 : ℝ)
      (∀ i, 0 ≤ lam_star i) ∧ deltaLQG A B L W U (Ve * Matrix.diagonal lam_star * Veᵀ) = J ∧
      (∃! i : np, lam_star i ≠ 0) ∧
      ∀ lam : np → ℝ, (∀ i, 0 ≤ lam i) →
        deltaLQG A B L W U (Ve * Matrix.diagonal lam * Veᵀ) ≤ J →
        misoSuboptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ) ≤
          misoSuboptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam_star * Veᵀ) := by
  obtain ⟨i₀, hi₀⟩ := hbeat
  have hf0 : misoSuboptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal 0 * Veᵀ) =
      misoSuboptKld A B C K L R P ρ σz_sq 0 :=
    congrArg (misoSuboptKld A B C K L R P ρ σz_sq) (mul_diagonal_zero_mul_transpose Ve)
  obtain ⟨i_star, hnn, hsum_eq, huniq, hmax⟩ := exists_axisVertex_maximizer_of_convexOn_simplex
    (diag_transpose_mul_pos_of_posDef hH hVe) hJ
    (convexOn_misoSuboptKld_eigenvalues (R := R) (P := P) Ve hcalA hρ hσz hSγ)
    ⟨i₀, hf0.le.trans hi₀⟩
  refine ⟨i_star, hnn, ?_, huniq, fun lam hlam hbud ↦ hmax lam hlam ?_⟩
  · rw [deltaLQG_mul_diagonal_mul_transpose]; exact hsum_eq
  · rwa [deltaLQG_mul_diagonal_mul_transpose] at hbud

/-- Rank-one covariance identity $V_e \mathrm{diag}(c\, e_i) V_e^\top = c\, v_e v_e^\top =
v_\lambda v_\lambda^\top$ for $v_e = V_e e_i$ and $v_\lambda = \sqrt{c}\, v_e$ ($c \ge 0$). -/
theorem mul_diagonal_single_mul_transpose_eq_vecMulVec (Ve : Matrix np np ℝ) {c : ℝ} (hc : 0 ≤ c)
    (i : np) :
    let ve : np → ℝ := Ve *ᵥ Pi.single i (1 : ℝ)
    let vlam : np → ℝ := Real.sqrt c • ve
    Ve * Matrix.diagonal (c • Pi.single i (1 : ℝ)) * Veᵀ = c • Matrix.vecMulVec ve ve ∧
      Ve * Matrix.diagonal (c • Pi.single i (1 : ℝ)) * Veᵀ = Matrix.vecMulVec vlam vlam := by
  intro ve vlam
  have hve : ∀ r : np, ve r = Ve r i := fun r ↦ by simp [ve]
  have h1 : Ve * Matrix.diagonal (c • Pi.single i (1 : ℝ)) * Veᵀ = c • Matrix.vecMulVec ve ve := by
    ext r s; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Pi.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hve]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hki
      rw [Finset.sum_eq_zero fun l _ ↦ ?_, zero_mul]
      by_cases hlk : l = k
      · subst hlk; simp [hki]
      · simp [hlk]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨h1, h1.trans ?_⟩
  ext r s; simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, vlam]
  calc c * (ve r * ve s) = (Real.sqrt c * Real.sqrt c) * (ve r * ve s) := by
        rw [Real.mul_self_sqrt hc]
    _ = Real.sqrt c * ve r * (Real.sqrt c * ve s) := by ring

private lemma exists_vecMulVec_of_extreme_or (Ve : Matrix np np ℝ) {h : np → ℝ} {J : ℝ}
    (hh : ∀ i, 0 < h i) (hJ : 0 ≤ J) {lam_star : np → ℝ}
    (hor : lam_star = 0 ∨ ∃ i : np, lam_star = (J / h i) • Pi.single i (1 : ℝ)) :
    ∃ vlam : np → ℝ, Ve * Matrix.diagonal lam_star * Veᵀ = Matrix.vecMulVec vlam vlam := by
  rcases hor with rfl | ⟨i, rfl⟩
  · exact ⟨0, (mul_diagonal_zero_mul_transpose Ve).trans (by ext; simp)⟩
  · exact ⟨Real.sqrt (J / h i) • (Ve *ᵥ Pi.single i (1 : ℝ)),
      (mul_diagonal_single_mul_transpose_eq_vecMulVec Ve (div_nonneg hJ (hh i).le) i).2⟩

end MisoMaximizers
end SimplexExtremePointAndRankOne

section RankOneReduction
variable {nx np : Type*} [Fintype nx] [DecidableEq nx] [Fintype np]

/-- **Global Rank-One PSD Reduction for Optimal CUSUM**: for every symmetric positive semidefinite
watermark covariance $\Sigma_e \ge 0$ satisfying $\Delta\mathrm{LQG}(\Sigma_e) \le J$, there exists
a vector $v_\lambda \in \mathbb{R}^{\mathrm{np}}$ such that $v_\lambda v_\lambda^\top \ge 0$,
$\Delta\mathrm{LQG}(v_\lambda v_\lambda^\top) \le J$, and
`misoOptKld ... Se ≤ misoOptKld ... (Matrix.vecMulVec vlam vlam)`. -/
theorem exists_rankOne_dominating_misoOptKld {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    {R : Matrix (Fin 1) (Fin 1) ℝ} {P W : Matrix nx nx ℝ} {U Se : Matrix np np ℝ} {ρ σz_sq J : ℝ}
    (hH : (lqgWatermarkWeight A B L W U).PosDef) (hJ : 0 ≤ J) (hSe : Se.PosSemidef)
    (hbud : deltaLQG A B L W U Se ≤ J) :
    ∃ vlam : np → ℝ, (Matrix.vecMulVec vlam vlam).PosSemidef ∧
      deltaLQG A B L W U (Matrix.vecMulVec vlam vlam) ≤ J ∧
      misoOptKld A B C K L R P ρ σz_sq Se ≤
        misoOptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec vlam vlam) := by
  classical
  let Ve : Matrix np np ℝ := hSe.isHermitian.eigenvectorUnitary
  let lam : np → ℝ := hSe.isHermitian.eigenvalues
  obtain ⟨_, _, hVe, hlam_nn, hSe_eq⟩ := posSemidef_spectral_decomposition hSe
  change Veᵀ * Ve = 1 at hVe; change ∀ i, 0 ≤ lam i at hlam_nn
  change Se = Ve * Matrix.diagonal lam * Veᵀ at hSe_eq
  have hh := diag_transpose_mul_pos_of_posDef hH hVe
  have hf := (convexOn_misoOptKld_eigenvalues A B C K L R P ρ σz_sq Ve).subset (Set.subset_univ _)
    convex_nonneg_orthant
  obtain ⟨lam_star, ⟨hnn_star, hsum_star⟩, _, hor, hmax⟩ :=
    exists_extreme_maximizer_of_convexOn_simplex hh hJ hf
  obtain ⟨vlam, hvlam⟩ := exists_vecMulVec_of_extreme_or Ve hh hJ hor
  refine ⟨vlam, hvlam ▸ posSemidef_mul_diagonal_mul_transpose Ve hnn_star, ?_, ?_⟩
  · rw [← hvlam, deltaLQG_mul_diagonal_mul_transpose]; exact hsum_star
  · rw [hSe_eq, ← hvlam]
    exact hmax lam hlam_nn (by rwa [hSe_eq, deltaLQG_mul_diagonal_mul_transpose] at hbud)

/-- **Global Rank-One PSD Reduction for Sub-Optimal CUSUM**: for every symmetric positive
semidefinite $\Sigma_e \ge 0$ satisfying $\Delta\mathrm{LQG}(\Sigma_e) \le J$, there exists a vector
$v_\lambda \in \mathbb{R}^{\mathrm{np}}$ such that $v_\lambda v_\lambda^\top \ge 0$,
$\Delta\mathrm{LQG}(v_\lambda v_\lambda^\top) \le J$, and
`misoSuboptKld ... Se ≤ misoSuboptKld ... (Matrix.vecMulVec vlam vlam)`. -/
theorem exists_rankOne_dominating_misoSuboptKld {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {C : Matrix (Fin 1) nx ℝ} {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    {R : Matrix (Fin 1) (Fin 1) ℝ} {P W : Matrix nx nx ℝ} {U Se : Matrix np np ℝ} {ρ σz_sq J : ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1) (hσz : 0 < σz_sq)
    (hSγ : 0 < misoNormalInnovVar C R P) (hH : (lqgWatermarkWeight A B L W U).PosDef) (hJ : 0 ≤ J)
    (hSe : Se.PosSemidef) (hbud : deltaLQG A B L W U Se ≤ J) :
    ∃ vlam : np → ℝ, (Matrix.vecMulVec vlam vlam).PosSemidef ∧
      deltaLQG A B L W U (Matrix.vecMulVec vlam vlam) ≤ J ∧
      misoSuboptKld A B C K L R P ρ σz_sq Se ≤
        misoSuboptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec vlam vlam) := by
  classical
  let Ve : Matrix np np ℝ := hSe.isHermitian.eigenvectorUnitary
  let lam : np → ℝ := hSe.isHermitian.eigenvalues
  obtain ⟨_, _, hVe, hlam_nn, hSe_eq⟩ := posSemidef_spectral_decomposition hSe
  change Veᵀ * Ve = 1 at hVe; change ∀ i, 0 ≤ lam i at hlam_nn
  change Se = Ve * Matrix.diagonal lam * Veᵀ at hSe_eq
  obtain ⟨lam_star, ⟨hnn_star, hbud_star⟩, _, hor, hmax⟩ :=
    exists_atMostOne_nonzero_maximizer_misoSuboptKld (R := R) (P := P) hcalA hρ hσz hSγ hH hVe hJ
  obtain ⟨vlam, hvlam⟩ :=
    exists_vecMulVec_of_extreme_or Ve (diag_transpose_mul_pos_of_posDef hH hVe) hJ hor
  refine ⟨vlam, hvlam ▸ posSemidef_mul_diagonal_mul_transpose Ve hnn_star, hvlam ▸ hbud_star, ?_⟩
  rw [hSe_eq, ← hvlam]; exact hmax lam hlam_nn (by rwa [← hSe_eq])

end RankOneReduction

/-! ### Genuine-Carrier `Fin 2` MISO LQG Counterexamples -/

section DiscrepancyCounterexamples

private lemma posDef_diagonal_fin2 {d : Fin 2 → ℝ} (h0 : 0 < d 0) (h1 : 0 < d 1) :
    (Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  rcases hne with hx0 | hx1
  · nlinarith [mul_self_pos.mpr hx0, sq_nonneg (x 1)]
  · nlinarith [mul_self_pos.mpr hx1, sq_nonneg (x 0)]

private lemma isSchurStable_of_sq_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M * M = 0) : M.IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [pow_add, sq, hM, Matrix.mul_zero]

private noncomputable def ceA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 / 2 else 0
private noncomputable def ceC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0
private noncomputable def ceQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 4, 1]
private noncomputable def ceW : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 7 / 8]

private lemma conj_diagonal_fin2_apply (V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ) (i : Fin 2) :
    (Vᵀ * Matrix.diagonal d * V) i i = d 0 * V 0 i ^ 2 + d 1 * V 1 i ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  fin_cases i <;> simp <;> ring

private lemma nilpotent_fin2_miso_plant_props :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1; let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1; let K := kalmanFilterGain ceC R P
    let L := watermarkLqrGain ceA B U S; let calA := attackFilterMatrix ceA B ceC K L
    Matrix.IsControllable ceA B ∧ Matrix.IsObservable ceA ceC ∧
      ceQ.PosDef ∧ R.PosDef ∧ ceW.PosDef ∧ U.PosDef ∧
      IsStabilizingFilterDARE ceA ceC ceQ R P ∧ Matrix.IsStabilizingDARE ceA B ceW U S ∧
      calA.IsSchurStable ∧ misoNormalInnovVar ceC R P = 2 ∧
      misoAttackGainMz ceA B ceC K L 0 = 1 ∧
      misoWatermarkCoreMev ceA B ceC K L = Matrix.diagonal ![0, 1 / 16] ∧
      misoWatermarkGainMe ceA B ceC K L = Matrix.diagonal ![1, 1 / 16] ∧
      lqgWatermarkWeight ceA B L ceW U = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  dsimp only
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1; let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hI₂_pos : I₂.PosDef := by
    simpa only [I₂, ← Matrix.diagonal_one] using posDef_diagonal_fin2 one_pos one_pos
  have hQ_pos : ceQ.PosDef := posDef_diagonal_fin2 (by norm_num) (by norm_num)
  have hW_pos : ceW.PosDef := posDef_diagonal_fin2 (by norm_num) (by norm_num)
  have hctrl : Matrix.IsControllable ceA I₂ :=
    Matrix.isControllable_iff_exists_posDef_controllabilityGramian.mpr
      ⟨1, by simpa [Matrix.controllabilityGramian_succ, Matrix.controllabilityGramian_zero, I₂]
        using hI₂_pos⟩
  have hobs : Matrix.IsObservable ceA ceC := by
    refine Matrix.isObservable_iff_exists_posDef_observabilityGramian.mpr ⟨2, ?_⟩
    have hgram : Matrix.observabilityGramian ceA ceC 2 = Matrix.diagonal ![1, 1 / 4] := by
      rw [Matrix.observabilityGramian_succ, Matrix.observabilityGramian_succ,
        Matrix.observabilityGramian_zero, zero_add, pow_zero, pow_one, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [ceA, ceC, Matrix.diagonal_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hgram]; exact posDef_diagonal_fin2 (by norm_num) (by norm_num)
  have hSγ_eq : kalmanInnovCov ceC I₁ I₂ = (2 : ℝ) • I₁ := by
    rw [kalmanInnovCov_def]; ext i j; fin_cases i; fin_cases j
    norm_num [ceC, I₁, I₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
  have hSγ_inv : (kalmanInnovCov ceC I₁ I₂)⁻¹ = (2⁻¹ : ℝ) • I₁ := by
    rw [hSγ_eq, matrix_inv_smul_real (by norm_num : (2 : ℝ) ≠ 0), inv_one]
  let K₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 2 else 0
  have hK_eq : kalmanFilterGain ceC I₁ I₂ = K₀ := by
    rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, hSγ_inv]; ext i j; fin_cases i <;> fin_cases j
      <;> norm_num [ceC, K₀, I₁, I₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  have hhess : Matrix.lqrControlHessian I₂ I₂ I₂ = (2 : ℝ) • I₂ := by
    rw [Matrix.lqrControlHessian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [I₂] <;>
      norm_num
  have hhess_inv : (Matrix.lqrControlHessian I₂ I₂ I₂)⁻¹ = (2⁻¹ : ℝ) • I₂ := by
    rw [hhess, matrix_inv_smul_real (by norm_num : (2 : ℝ) ≠ 0), inv_one]
  let L₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -(1 / 4) else 0
  have hL_eq : watermarkLqrGain ceA I₂ I₂ I₂ = L₀ := by
    rw [watermarkLqrGain_def, Matrix.lqrGain_def, hhess_inv]; ext i j; fin_cases i <;> fin_cases j
      <;> norm_num [ceA, L₀, I₂, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
  have hP_dare : IsStabilizingFilterDARE ceA ceC ceQ I₁ I₂ := by
    rw [isStabilizingFilterDARE_iff]; refine ⟨hI₂_pos.posSemidef, ?_, ?_⟩
    · rw [kalmanCovarianceStep_def]
      have hAC : ceA * I₂ * ceCᵀ = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [ceA, ceC, I₂, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
      rw [hAC, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [ceA, ceQ, I₂, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_two]
    · rw [hK_eq]; refine isSchurStable_of_sq_eq_zero ?_
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [ceA, ceC, K₀, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  have hS_dare : Matrix.IsStabilizingDARE ceA I₂ ceW I₂ I₂ := by
    rw [Matrix.isStabilizingDARE_iff]; refine ⟨hI₂_pos.posSemidef, ?_, ?_⟩
    · rw [Matrix.riccatiStep_def, hhess_inv]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [ceA, ceW, I₂, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
          Matrix.of_apply, Fin.sum_univ_two]
    · rw [← add_mul_watermarkLqrGain, hL_eq]; refine isSchurStable_of_sq_eq_zero ?_
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [ceA, L₀, I₂, Matrix.add_apply,
        Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
  set K := kalmanFilterGain ceC I₁ I₂; set L := watermarkLqrGain ceA I₂ I₂ I₂
  set calA := attackFilterMatrix ceA I₂ ceC K L
  let calA₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 / 8 else 0
  have hcalA_eq : calA = calA₀ := by
    rw [show calA = attackFilterMatrix ceA I₂ ceC K L from rfl, attackFilterMatrix_def,
      hK_eq, hL_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [ceA, ceC, K₀, L₀, calA₀, I₂,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]
  have hcalA_schur : calA.IsSchurStable := by
    rw [hcalA_eq]; refine isSchurStable_of_sq_eq_zero ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [calA₀, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  have hLe_eq : misoStateCovEUnit calA ceA I₂ ceC L = Matrix.diagonal ![0, 1 / 16] := by
    symm; refine eq_misoStateCovEUnit_of_lyapunov hcalA_schur ?_
    rw [hcalA_eq, hL_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [ceA, ceC, L₀, calA₀, I₂, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply,
        Function.swap, Fin.sum_univ_two, Fin.sum_univ_one]
  have hLz_eq : misoStateCovZUnit calA K 0 = Matrix.diagonal ![1 / 4, 0] := by
    symm; refine eq_misoStateCovZUnit_of_lyapunov hcalA_schur ?_
    rw [hcalA_eq, hK_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [K₀, calA₀, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.sum_univ_one]
  have hMev_eq : misoWatermarkCoreMev ceA I₂ ceC K L = Matrix.diagonal ![0, 1 / 16] := by
    rw [misoWatermarkCoreMev_def, show attackFilterMatrix ceA I₂ ceC K L = calA from rfl,
      hLe_eq, hK_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [ceC, K₀, I₂, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  have hMe_eq : misoWatermarkGainMe ceA I₂ ceC K L = Matrix.diagonal ![1, 1 / 16] := by
    rw [misoWatermarkGainMe_def, hMev_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [ceC, I₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.sum_univ_one]
  have hMz_eq : misoAttackGainMz ceA I₂ ceC K L 0 = 1 := by
    rw [misoAttackGainMz_def]
    change 1 - 2 * 0 * _ + (ceC * (ceA + I₂ * L) * misoStateCovZUnit calA K 0 *
      (ceA + I₂ * L)ᵀ * ceCᵀ) 0 0 = 1
    rw [hLz_eq, hL_eq]
    norm_num [ceA, ceC, L₀, I₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
  have hH_eq : lqgWatermarkWeight ceA I₂ L ceW I₂ = (2 : ℝ) • I₂ := by
    rw [lqgWatermarkWeight_watermarkLqrGain hW_pos.posSemidef hI₂_pos hS_dare, hhess]
  exact ⟨hctrl, hobs, hQ_pos, Matrix.PosDef.one, hW_pos, hI₂_pos, hP_dare, hS_dare, hcalA_schur,
    by rw [misoNormalInnovVar_def, hSγ_eq]; simp [I₁], hMz_eq, hMev_eq, hMe_eq, hH_eq⟩

private noncomputable def ceVeSubopt : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
private noncomputable def ceSuboptClosedForm (lam : Fin 2 → ℝ) : ℝ :=
  2⁻¹ * (((1 / 100 : ℝ) + (2 / 5 * lam 0 + 53 / 80 * lam 1)) / 2 - 1 -
    Real.log (((1 / 100 : ℝ) + (1 / 25 * lam 0 + 9 / 400 * lam 1)) / 2))

private lemma subopt_fin2_closed_form_lt (i : Fin 2) :
    ceSuboptClosedForm (((1 / 100 : ℝ) / (fun _ : Fin 2 ↦ (2 : ℝ)) i) • Pi.single i (1 : ℝ)) <
      ceSuboptClosedForm 0 := by
  dsimp only [ceSuboptClosedForm]; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Pi.single_eq_same]
    rw [show (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 by simp]
    have hlog : Real.log (((1 / 100 : ℝ) + (1 / 25 * (1 / 100 / 2 * 1) +
          9 / 400 * (1 / 100 / 2 * 0))) / 2) -
        Real.log (((1 / 100 : ℝ) + (1 / 25 * 0 + 9 / 400 * 0)) / 2) = Real.log (1 + 1 / 50) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    linarith [div_one_add_lt_log (by norm_num : (0 : ℝ) < 1 / 50)]
  · simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Pi.single_eq_same]
    rw [show (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 by simp]
    have hlog : Real.log (((1 / 100 : ℝ) + (1 / 25 * (1 / 100 / 2 * 0) +
          9 / 400 * (1 / 100 / 2 * 1))) / 2) -
        Real.log (((1 / 100 : ℝ) + (1 / 25 * 0 + 9 / 400 * 0)) / 2) = Real.log (1 + 9 / 800) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    linarith [div_one_add_lt_log (by norm_num : (0 : ℝ) < 9 / 800)]

private lemma subopt_fin2_ve_props :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1; let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K := kalmanFilterGain ceC I₁ I₂; let L := watermarkLqrGain ceA I₂ I₂ I₂
    ceVeSubopt ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ i : Fin 2, (ceVeSuboptᵀ * lqgWatermarkWeight ceA I₂ L ceW I₂ * ceVeSubopt) i i = 2) ∧
      ∀ lam : Fin 2 → ℝ, misoSuboptKld ceA I₂ ceC K L I₁ I₂ 0 (1 / 100)
        (ceVeSubopt * Matrix.diagonal lam * ceVeSuboptᵀ) = ceSuboptClosedForm lam := by
  dsimp only; let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1; let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  obtain ⟨_, _, _, _, _, _, _, _, _, hσγ, hMz, hMev, hMe, hH⟩ := nilpotent_fin2_miso_plant_props
  set K := kalmanFilterGain ceC I₁ I₂; set L := watermarkLqrGain ceA I₂ I₂ I₂
  have hVe_orth : ceVeSubopt ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [ceVeSubopt, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_two]
  have hVe_left := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hVe_orth
  have hH_diag : ∀ i : Fin 2,
      (ceVeSuboptᵀ * lqgWatermarkWeight ceA I₂ L ceW I₂ * ceVeSubopt) i i = 2 := fun i ↦ by
    rw [hH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVe_left]; simp
  have hMem0 : misoDiagMem ceA I₂ ceC K L ceVeSubopt 0 0 = 1 / 25 := by
    rw [misoDiagMem_eq_conj, hMev, conj_diagonal_fin2_apply]; norm_num [ceVeSubopt]
  have hMem1 : misoDiagMem ceA I₂ ceC K L ceVeSubopt 1 1 = 9 / 400 := by
    rw [misoDiagMem_eq_conj, hMev, conj_diagonal_fin2_apply]; norm_num [ceVeSubopt]
  have hMelam0 : misoDiagMelam ceA I₂ ceC K L ceVeSubopt 0 0 = 2 / 5 := by
    rw [misoDiagMelam_eq_conj, hMe, conj_diagonal_fin2_apply]; norm_num [ceVeSubopt]
  have hMelam1 : misoDiagMelam ceA I₂ ceC K L ceVeSubopt 1 1 = 53 / 80 := by
    rw [misoDiagMelam_eq_conj, hMe, conj_diagonal_fin2_apply]; norm_num [ceVeSubopt]
  refine ⟨hVe_orth, hH_diag, fun lam ↦ ?_⟩
  rw [misoSuboptKld_mul_diagonal_mul_transpose, hMz, hσγ, Fin.sum_univ_two, Fin.sum_univ_two,
    hMelam0, hMelam1, hMem0, hMem1, one_mul]; rfl

/-- **Sub-optimal CUSUM unique-zero-maximizer counterexample**: on a controllable, observable
`Fin 2`-state, `Fin 2`-input, `Fin 1`-output MISO LQG plant satisfying all standing DARE and
stability assumptions with $J > 0$ and orthogonal $V_e$, $\lambda = 0$ is the strict unique global
maximizer of `misoSuboptKld` over all feasible $\lambda \ge 0$ with $\Delta\mathrm{LQG} \le J$. -/
theorem exists_theorem4_subopt_unique_zero_maximizer_counterexample :
    ∃ (A B Q W P S Ve : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ) (ρ σz_sq J : ℝ),
      let K := kalmanFilterGain C R P; let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧
        Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧
        IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
        calA.IsSchurStable ∧ |ρ| < 1 ∧ 0 < σz_sq ∧ 0 < J ∧
        Ve ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        ∀ lam : Fin 2 → ℝ, (∀ i, 0 ≤ lam i) →
          deltaLQG A B L W U (Ve * Matrix.diagonal lam * Veᵀ) ≤ J → lam ≠ 0 →
          misoSuboptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ) <
            misoSuboptKld A B C K L R P ρ σz_sq 0 := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1; let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  refine ⟨ceA, I₂, ceQ, ceW, I₂, I₂, ceVeSubopt, ceC, I₁, I₂, 0, 1 / 100, 1 / 100, ?_⟩; dsimp only
  obtain ⟨hctrl, hobs, hQ, hR, hW, hU, hPdare, hSdare, hcalA, hσγ, _, _, _, _⟩ :=
    nilpotent_fin2_miso_plant_props
  obtain ⟨hVe_orth, hH_diag, hf_eval⟩ := subopt_fin2_ve_props
  have hg_conv : ConvexOn ℝ {lam : Fin 2 → ℝ | ∀ i, 0 ≤ lam i} ceSuboptClosedForm := by
    rw [← funext hf_eval]; exact convexOn_misoSuboptKld_eigenvalues ceVeSubopt hcalA
      (by norm_num) (by norm_num) (by rw [hσγ]; norm_num)
  have hf0 : misoSuboptKld ceA I₂ ceC (kalmanFilterGain ceC I₁ I₂) (watermarkLqrGain ceA I₂ I₂ I₂)
      I₁ I₂ 0 (1 / 100) 0 = ceSuboptClosedForm 0 :=
    (congrArg (misoSuboptKld ceA I₂ ceC (kalmanFilterGain ceC I₁ I₂)
        (watermarkLqrGain ceA I₂ I₂ I₂) I₁ I₂ 0 (1 / 100))
      (mul_diagonal_zero_mul_transpose ceVeSubopt).symm).trans (hf_eval 0)
  refine ⟨hctrl, hobs, hQ, hR, hW, hU, hPdare, hSdare, hcalA, by norm_num, by norm_num,
    by norm_num, hVe_orth, fun lam hlam hbud hne ↦ ?_⟩
  rw [deltaLQG_mul_diagonal_mul_transpose, Fin.sum_univ_two, hH_diag 0, hH_diag 1] at hbud
  exact (hf_eval lam).trans_lt (lt_of_lt_of_eq
    (strict_max_zero_of_convexOn_simplex (fun _ ↦ by norm_num) (by norm_num) hg_conv
      subopt_fin2_closed_form_lt hlam ((Fin.sum_univ_two _).trans_le hbud) hne) hf0.symm)

/-- **Optimal CUSUM two-nonzero-maximizer counterexample under channel ties**: on a controllable,
observable `Fin 2`-state, `Fin 2`-input, `Fin 1`-output MISO LQG plant satisfying all standing
assumptions with $J > 0$ and orthogonal $V_e$, there exists a feasible diagonal vector
$\lambda^* = (\frac{1}{2}, \frac{1}{2})$ with **both** entries strictly positive that strictly
exceeds the zero-watermark KLD and globally maximizes `misoOptKld`. -/
theorem exists_theorem4_opt_two_nonzero_maximizer_counterexample :
    ∃ (A B Q W P S Ve : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ)
      (ρ σz_sq J : ℝ) (lam_two : Fin 2 → ℝ),
      let K := kalmanFilterGain C R P; let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧
        Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧
        IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
        calA.IsSchurStable ∧ |ρ| < 1 ∧ 0 < σz_sq ∧ 0 < J ∧
        Ve ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ 0 < lam_two 0 ∧ 0 < lam_two 1 ∧
        deltaLQG A B L W U (Ve * Matrix.diagonal lam_two * Veᵀ) = J ∧
        misoOptKld A B C K L R P ρ σz_sq 0 <
          misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam_two * Veᵀ) ∧
        ∀ lam : Fin 2 → ℝ, (∀ i, 0 ≤ lam i) →
          deltaLQG A B L W U (Ve * Matrix.diagonal lam * Veᵀ) ≤ J →
          misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam * Veᵀ) ≤
            misoOptKld A B C K L R P ρ σz_sq (Ve * Matrix.diagonal lam_two * Veᵀ) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1; let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let s : ℝ := (Real.sqrt 2)⁻¹; let Ve : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![s, -s], ![s, s]]
  let lam_two : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  refine ⟨ceA, I₂, ceQ, ceW, I₂, I₂, Ve, ceC, I₁, I₂, 0, 1, 2, lam_two, ?_⟩; dsimp only
  obtain ⟨hctrl, hobs, hQ, hR, hW, hU, hPdare, hSdare, hcalA, hσγ, hMz, _, hMe, hH⟩ :=
    nilpotent_fin2_miso_plant_props
  set K := kalmanFilterGain ceC I₁ I₂; set L := watermarkLqrGain ceA I₂ I₂ I₂
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs_mul : s * s = 1 / 2 := by simpa only [sq] using hs_sq
  have hVe_orth : Ve ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ve, Matrix.mul_apply, Fin.sum_univ_two, hs_mul] <;> norm_num
  have hVe_left := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hVe_orth
  have hH_diag : ∀ i : Fin 2, (Veᵀ * lqgWatermarkWeight ceA I₂ L ceW I₂ * Ve) i i = 2 := fun i ↦ by
    rw [hH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVe_left]; simp
  have hHkld_diag : ∀ i : Fin 2, (Veᵀ * misoHkld ceA I₂ ceC K L * Ve) i i = 17 / 32 := fun i ↦ by
    rw [misoHkld_eq_misoWatermarkGainMe, hMe, conj_diagonal_fin2_apply]
    fin_cases i <;> simp [Ve] <;> linarith [hs_sq]
  have hbud_two : deltaLQG ceA I₂ L ceW I₂ (Ve * Matrix.diagonal lam_two * Veᵀ) = 2 := by
    rw [deltaLQG_mul_diagonal_mul_transpose, Fin.sum_univ_two, hH_diag 0, hH_diag 1]
    simp [lam_two]; norm_num
  have hf_eval : ∀ lam : Fin 2 → ℝ,
      misoOptKld ceA I₂ ceC K L I₁ I₂ 0 1 (Ve * Matrix.diagonal lam * Veᵀ) =
        2⁻¹ * ((1 + (17 / 32) * (lam 0 + lam 1)) / 2 - 1 - Real.log ((1 - 0 ^ 2) * 1 / 2)) :=
    fun lam ↦ by
      rw [misoOptKld_mul_diagonal_mul_transpose, hMz, hσγ, Fin.sum_univ_two,
        hHkld_diag 0, hHkld_diag 1]; ring_nf
  have hf0 : misoOptKld ceA I₂ ceC K L I₁ I₂ 0 1 0 =
      misoOptKld ceA I₂ ceC K L I₁ I₂ 0 1 (Ve * Matrix.diagonal 0 * Veᵀ) :=
    congrArg (misoOptKld ceA I₂ ceC K L I₁ I₂ 0 1) (mul_diagonal_zero_mul_transpose Ve).symm
  refine ⟨hctrl, hobs, hQ, hR, hW, hU, hPdare, hSdare, hcalA, by norm_num, by norm_num,
    by norm_num, hVe_orth, by simp [lam_two], by simp [lam_two], hbud_two, ?_, fun lam _ hbud ↦ ?_⟩
  · rw [hf0, hf_eval 0, hf_eval lam_two]; simp [lam_two]; norm_num
  · rw [deltaLQG_mul_diagonal_mul_transpose, Fin.sum_univ_two, hH_diag 0, hH_diag 1] at hbud
    rw [hf_eval lam, hf_eval lam_two]; simp only [lam_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

end DiscrepancyCounterexamples

end Papers.arxiv_2101_01466

end
