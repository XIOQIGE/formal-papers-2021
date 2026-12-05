module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Khosravi and Roy S. Smith, "On Robustness of Kernel-Based Regularized System
Identification", arXiv:2105.12516, https://arxiv.org/abs/2105.12516. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_12516.Notation
public import Papers.arxiv_2105_12516.SystemIdentification
public import Papers.arxiv_2105_12516.MatrixMaximization
public import Papers.arxiv_2105_12516.SOCPDuality

/-!
# Robustness of Kernel-Based Regularized System Identification

This module formalizes Section 4 (`sec_04_RobustnessRegSysID.tex`) of Khosravi and Smith, *On
Robustness of Kernel-Based Regularized
System Identification* (`arXiv:2105.12516`), establishing that the kernel-regularized least-squares
estimator `Papers.arxiv_2105_12516.gReg` is a global minimizer of a worst-case robust
least-squares problem over a kernel-weighted matrix perturbation ball, together with its epigraph
SOCP reformulation and strong conic duality via `Papers.arxiv_2105_12516.HasSocpPrimalSlater` and
`Papers.arxiv_2105_12516.HasSocpDualSlater`.

## Main declarations

- **Kernel-ball robust least-squares objective**:
  `Papers.arxiv_2105_12516.kernelBall`, `Papers.arxiv_2105_12516.kernelBall_def`,
  `Papers.arxiv_2105_12516.mem_kernelBall_iff`, `Papers.arxiv_2105_12516.zero_mem_kernelBall`,
  `Papers.arxiv_2105_12516.neg_mem_kernelBall_iff`,
  `Papers.arxiv_2105_12516.kernelBall_eq_frobBall`,
  `Papers.arxiv_2105_12516.kernelRobustObjective`,
  `Papers.arxiv_2105_12516.kernelRobustObjective_def`,
  `Papers.arxiv_2105_12516.kernelRobustObjective_nonneg`,
  `Papers.arxiv_2105_12516.isGreatest_kernelRobust_image_of_mul_transpose_eq`,
  `Papers.arxiv_2105_12516.isGreatest_kernelRobust_image`,
  `Papers.arxiv_2105_12516.kernelRobustObjective_eq`,
  `Papers.arxiv_2105_12516.isGreatest_kernelRobust_sq_image`,
  `Papers.arxiv_2105_12516.kernelRobustObjective_sq_eq`,
  `Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_sq_iff`.
- **Main equivalence theorem and explicit robustness radius**:
  `Papers.arxiv_2105_12516.rhoReg`, `Papers.arxiv_2105_12516.rhoReg_def`,
  `Papers.arxiv_2105_12516.phi_transpose_mulVec_ne_zero_iff_gReg_ne_zero`,
  `Papers.arxiv_2105_12516.phi_mulVec_sub_ne_zero_of_gReg_ne_zero`,
  `Papers.arxiv_2105_12516.rhoReg_pos`,
  `Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_rhoReg`,
  `Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_of_eq_zero`,
  `Papers.arxiv_2105_12516.thm_RegLS_is_KRLS`,
  `Papers.arxiv_2105_12516.thm_RegLS_is_KRLS_sq`.
- **Epigraph SOCP reformulation and strong duality**:
  `Papers.arxiv_2105_12516.isLeast_epigraph_sum`,
  `Papers.arxiv_2105_12516.epigraph_min_eq_sum`,
  `Papers.arxiv_2105_12516.regSocpPack`, `Papers.arxiv_2105_12516.regSocpPack_def`,
  `Papers.arxiv_2105_12516.regSocpHead`, `Papers.arxiv_2105_12516.regSocpHead_def`,
  `Papers.arxiv_2105_12516.regSocpPack_eta`, `Papers.arxiv_2105_12516.regSocpA`,
  `Papers.arxiv_2105_12516.regSocpB`, `Papers.arxiv_2105_12516.regSocpVecA`,
  `Papers.arxiv_2105_12516.regSocpVecB`, `Papers.arxiv_2105_12516.regSocpVecC`,
  `Papers.arxiv_2105_12516.regSocpVecD`,
  `Papers.arxiv_2105_12516.mem_socpPrimalFeasible_regSocp_iff`,
  `Papers.arxiv_2105_12516.strictlyFeasible_regSocp_witness`,
  `Papers.arxiv_2105_12516.hasSocpPrimalSlater_regSocp`,
  `Papers.arxiv_2105_12516.socpPrimalFeasible_regSocp_bddBelow`,
  `Papers.arxiv_2105_12516.mem_socpDualFeasible_regSocp_iff`,
  `Papers.arxiv_2105_12516.hasSocpDualSlater_regSocp`,
  `Papers.arxiv_2105_12516.socpDualFeasible_regSocp_bddAbove`,
  `Papers.arxiv_2105_12516.socpPrimalOptVal_regSocp_eq`,
  `Papers.arxiv_2105_12516.exists_isSocpDualOptimal_regSocp`,
  `Papers.arxiv_2105_12516.isSocpPrimalOptimal_regSocp_iff`,
  `Papers.arxiv_2105_12516.exists_isSocpPrimalOptimal_regSocp`,
  `Papers.arxiv_2105_12516.isSocpPrimalOptimal_regSocp_gReg`.
- **Errata counterexamples and `Fin 2` non-vacuity witness**:
  `Papers.arxiv_2105_12516.erratum_thm1_nonunique_counterexample`,
  `Papers.arxiv_2105_12516.erratum_remark1_zero_gReg`,
  `Papers.arxiv_2105_12516.thm_RegLS_is_KRLS_witness_fin_two`.

## Source correspondence

- `sec_04_RobustnessRegSysID.tex`:
  - Robust least-squares objective `\eqref{eqn:thm_robust_LS_1}` and inner maximization
    `\eqref{eqn:thm_robust_LS_2}` (lines 22–36): `Papers.arxiv_2105_12516.kernelBall`,
    `Papers.arxiv_2105_12516.kernelRobustObjective`,
    `Papers.arxiv_2105_12516.isGreatest_kernelRobust_image`,
    `Papers.arxiv_2105_12516.kernelRobustObjective_eq`,
    `Papers.arxiv_2105_12516.kernelRobustObjective_sq_eq`,
    `Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_sq_iff`.
  - Main theorem `\label{thm:RegLS_is_KRLS}` (lines 19–27) and dual-certificate derivation
    `\eqref{eqn:thm_robust_LS_8}`–`\eqref{eqn:thm_robust_LS_12}` (lines 124–177):
    `Papers.arxiv_2105_12516.phi_transpose_mulVec_ne_zero_iff_gReg_ne_zero`,
    `Papers.arxiv_2105_12516.phi_mulVec_sub_ne_zero_of_gReg_ne_zero`,
    `Papers.arxiv_2105_12516.rhoReg_pos`,
    `Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_rhoReg`,
    `Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_of_eq_zero`,
    `Papers.arxiv_2105_12516.thm_RegLS_is_KRLS`,
    `Papers.arxiv_2105_12516.thm_RegLS_is_KRLS_sq`,
    `Papers.arxiv_2105_12516.isSocpPrimalOptimal_regSocp_gReg`.
  - Epigraph reformulation and SOCP `\eqref{eqn:thm_robust_LS_3}`–`\eqref{eqn:thm_robust_LS_7}`,
    Slater witness (line 85), and strong duality (lines 37–124):
    `Papers.arxiv_2105_12516.epigraph_min_eq_sum`, `Papers.arxiv_2105_12516.regSocpA`,
    `Papers.arxiv_2105_12516.regSocpB`, `Papers.arxiv_2105_12516.regSocpVecA`,
    `Papers.arxiv_2105_12516.regSocpVecB`, `Papers.arxiv_2105_12516.regSocpVecC`,
    `Papers.arxiv_2105_12516.regSocpVecD`,
    `Papers.arxiv_2105_12516.mem_socpPrimalFeasible_regSocp_iff`,
    `Papers.arxiv_2105_12516.strictlyFeasible_regSocp_witness`,
    `Papers.arxiv_2105_12516.hasSocpPrimalSlater_regSocp`,
    `Papers.arxiv_2105_12516.mem_socpDualFeasible_regSocp_iff`,
    `Papers.arxiv_2105_12516.hasSocpDualSlater_regSocp`,
    `Papers.arxiv_2105_12516.socpDualFeasible_regSocp_bddAbove`,
    `Papers.arxiv_2105_12516.socpPrimalOptVal_regSocp_eq`,
    `Papers.arxiv_2105_12516.exists_isSocpDualOptimal_regSocp`,
    `Papers.arxiv_2105_12516.isSocpPrimalOptimal_regSocp_iff`,
    `Papers.arxiv_2105_12516.exists_isSocpPrimalOptimal_regSocp`.
  - Remark 1 explicit formula (lines 178–189) and Remark 2 terminology (lines 190–192):
    `Papers.arxiv_2105_12516.rhoReg`, `Papers.arxiv_2105_12516.rhoReg_pos`,
    `Papers.arxiv_2105_12516.thm_RegLS_is_KRLS_witness_fin_two`.

## Formalization Notes

- `sec_04_RobustnessRegSysID.tex:19–27, 138–176`
  (`\label{thm:RegLS_is_KRLS}` and proof): the derivation characterizes Cauchy–Schwarz equality
  in `\eqref{eqn:thm_robust_LS_8}` as an unconditional equivalence and divides by
  `‖y - Φ g*‖` and `‖R⁻¹ g*‖` without separating the case `Φᵀ y = 0` (where `g* = 0`), and
  subsequently concludes `g* = gReg` as if the robust least-squares minimizer were uniquely
  determined. In fact, even when `Φᵀ y ≠ 0`, `kernelRobustObjective` need not have a unique
  minimizer at the matching radius: in `nd = 1, ng = 1, Φ = 1, y = 1, K = 1, λ = 1`
  (`Papers.arxiv_2105_12516.erratum_thm1_nonunique_counterexample`), `ρ = 1` is the unique
  positive radius at which `gReg = 1 / 2` minimizes `kernelRobustObjective`, yet `0`, `1 / 2`, and
  `1` are all global minimizers. The proof is repaired here by checking the dual certificate
  directly via Cauchy–Schwarz when `Φᵀ y ≠ 0`
  (`Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_rhoReg`) and handling `Φᵀ y = 0`
  separately (`Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_of_eq_zero`).
- `sec_04_RobustnessRegSysID.tex:181–186` (Remark 1): the explicit
  formula `ρ = λ (gRegᵀ K⁻¹ gReg)^{1/2} / ‖Φ gReg - y‖` evaluates to `0` whenever `Φᵀ y = 0`
  (`gReg = 0`), even when `‖Φ gReg - y‖ ≠ 0`: in `nd = 2, ng = 1, Φ = ![![1], ![0]], y = ![0, 1]`,
  `K = 1, λ = 1` (`Papers.arxiv_2105_12516.erratum_remark1_zero_gReg`), we have `Φᵀ y = 0`,
  `gReg = 0`, `‖Φ gReg - y‖ = 1 ≠ 0`, and `rhoReg = 0`, whereas every `ρ > 0` makes `gReg = 0` a
  global minimizer.
-/

@[expose] public section

namespace Papers.arxiv_2105_12516

open scoped Matrix InnerProductSpace RealInnerProductSpace MatrixOrder Matrix.Norms.Frobenius

noncomputable section

/-! ### Kernel-Ball Robust Least-Squares Objective -/

section KernelRobustObjective

/-- The kernel-weighted matrix perturbation ball `{Δ : Matrix (Fin nd) (Fin ng) ℝ | ‖Δ‖_K ≤ ρ}`.
-/
def kernelBall {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ) (ρ : ℝ) :
    Set (Matrix (Fin nd) (Fin ng) ℝ) :=
  {Δ | kernelMatNorm K Δ ≤ ρ}

/-- Unfolded set equality for `Papers.arxiv_2105_12516.kernelBall`. -/
theorem kernelBall_def {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ) (ρ : ℝ) :
    kernelBall K nd ρ = {Δ | kernelMatNorm K Δ ≤ ρ} := rfl

/-- Membership in `Papers.arxiv_2105_12516.kernelBall K nd ρ` means `kernelMatNorm K Δ ≤ ρ`. -/
@[simp, grind =]
theorem mem_kernelBall_iff {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ) (ρ : ℝ)
    (Δ : Matrix (Fin nd) (Fin ng) ℝ) :
    Δ ∈ kernelBall K nd ρ ↔ kernelMatNorm K Δ ≤ ρ := Iff.rfl

/-- The zero perturbation matrix lies in `kernelBall K nd ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_kernelBall {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Matrix (Fin nd) (Fin ng) ℝ) ∈ kernelBall K nd ρ := by
  simpa only [mem_kernelBall_iff, kernelMatNorm_zero] using hρ

/-- Negation invariance of membership in `Papers.arxiv_2105_12516.kernelBall`. -/
theorem neg_mem_kernelBall_iff {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ) (ρ : ℝ)
    (Δ : Matrix (Fin nd) (Fin ng) ℝ) :
    -Δ ∈ kernelBall K nd ρ ↔ Δ ∈ kernelBall K nd ρ := by
  rw [mem_kernelBall_iff, mem_kernelBall_iff, kernelMatNorm_neg]

/-- Identification of `Papers.arxiv_2105_12516.kernelBall K nd ρ` with
`Papers.arxiv_2105_12516.frobBall R ρ` under any factorization `R * Rᵀ = K`. -/
theorem kernelBall_eq_frobBall {nd ng : ℕ} {K R : Matrix (Fin ng) (Fin ng) ℝ}
    (hKR : R * Rᵀ = K) (ρ : ℝ) :
    kernelBall K nd ρ = frobBall (m := nd) R ρ := by
  ext Δ
  rw [mem_kernelBall_iff, mem_frobBall_iff, kernelMatNorm_eq_norm_mul hKR]

/-- Worst-case residual norm `sSup ((fun Δ ↦ ‖(Φ + Δ) g - y‖) '' kernelBall K nd ρ)` of the
kernel-based robust least-squares problem. -/
def kernelRobustObjective {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  sSup ((fun Δ ↦ ‖(Φ + Δ).toEuclideanLin g - y‖) '' kernelBall K nd ρ)

/-- Unfolded definition of `Papers.arxiv_2105_12516.kernelRobustObjective`. -/
theorem kernelRobustObjective_def {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    kernelRobustObjective Φ y K ρ g =
      sSup ((fun Δ ↦ ‖(Φ + Δ).toEuclideanLin g - y‖) '' kernelBall K nd ρ) := rfl

/-- Nonnegativity of `Papers.arxiv_2105_12516.kernelRobustObjective` when `K.PosDef` and
`0 ≤ ρ`. -/
theorem kernelRobustObjective_nonneg {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ kernelRobustObjective Φ y K ρ g := by
  let R := CFC.sqrt K
  have hKR : R * Rᵀ = K := cfcSqrt_mul_transpose_eq hK.posSemidef
  have hR : IsUnit R := isUnit_cfcSqrt hK
  have hbdd : BddAbove ((fun Δ ↦ ‖(Φ + Δ).toEuclideanLin g - y‖) '' kernelBall K nd ρ) := by
    refine ⟨‖Φ.toEuclideanLin g - y‖ +
      ‖(EuclideanSpace.equiv (Fin ng) ℝ).symm ((ρ • R⁻¹) *ᵥ g.ofLp)‖, ?_⟩
    rintro _ ⟨Δ, hΔ, rfl⟩
    have hΔf : Δ ∈ frobBall (m := nd) R ρ := by rwa [← kernelBall_eq_frobBall hKR ρ]
    have hpert := pertNorm_le_of_mem_frobBall hR hΔf (a := g) (b := Φ.toEuclideanLin g - y)
    rw [pertNorm_eq_norm_toEuclideanLin_add] at hpert
    have heq : (Φ + Δ).toEuclideanLin g - y = Δ.toEuclideanLin g + (Φ.toEuclideanLin g - y) := by
      rw [map_add Matrix.toEuclideanLin Φ Δ, LinearMap.add_apply]
      abel
    dsimp only
    rwa [heq]
  have hmem : ‖Φ.toEuclideanLin g - y‖ ∈
      (fun Δ ↦ ‖(Φ + Δ).toEuclideanLin g - y‖) '' kernelBall K nd ρ := by
    refine ⟨0, zero_mem_kernelBall K nd hρ, ?_⟩
    dsimp only
    rw [add_zero]
  exact (norm_nonneg (Φ.toEuclideanLin g - y)).trans (le_csSup hbdd hmem)

/-- Exact attainment (`IsGreatest`) of the inner maximization over `kernelBall K nd ρ` via any
invertible factorization `R * Rᵀ = K` when `0 < nd`, `0 < ρ`, and `K.PosDef`. -/
theorem isGreatest_kernelRobust_image_of_mul_transpose_eq {nd ng : ℕ} (hnd : 0 < nd) {ρ : ℝ}
    (hρ : 0 < ρ) {K R : Matrix (Fin ng) (Fin ng) ℝ} (hKR : R * Rᵀ = K) (hK : K.PosDef)
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (g : EuclideanSpace ℝ (Fin ng)) :
    IsGreatest ((fun Δ ↦ ‖(Φ + Δ).toEuclideanLin g - y‖) '' kernelBall K nd ρ)
      (‖Φ.toEuclideanLin g - y‖ + ρ * kernelVecNorm K⁻¹ g) := by
  have hR : IsUnit R := (isUnit_iff_posDef_of_mul_transpose_eq hKR).mpr hK
  have himg : (fun Δ ↦ ‖(Φ + Δ).toEuclideanLin g - y‖) '' kernelBall K nd ρ =
      (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦
        ‖Δ.toEuclideanLin g + (Φ.toEuclideanLin g - y)‖) '' frobBall R ρ := by
    rw [kernelBall_eq_frobBall hKR ρ]
    congr 1
    ext Δ
    rw [map_add Matrix.toEuclideanLin Φ Δ, LinearMap.add_apply]
    have heq : Φ.toEuclideanLin g + Δ.toEuclideanLin g - y =
        Δ.toEuclideanLin g + (Φ.toEuclideanLin g - y) := by abel
    rw [heq]
  have hnorm : ‖(ρ • R⁻¹).toEuclideanLin g‖ = ρ * kernelVecNorm K⁻¹ g := by
    rw [map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ, kernelVecNorm_inv_eq_norm_inv_mulVec hKR g]
    rfl
  rw [himg, ← hnorm]
  exact isGreatest_norm_toEuclideanLin_add_image_frobBall hnd hρ g (Φ.toEuclideanLin g - y) hR

/-- Exact attainment (`IsGreatest`) of the inner maximization over `kernelBall K nd ρ` when
`0 < nd`, `0 < ρ`, and `K.PosDef`. -/
theorem isGreatest_kernelRobust_image {nd ng : ℕ} (hnd : 0 < nd) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) :
    IsGreatest ((fun Δ ↦ ‖(Φ + Δ).toEuclideanLin g - y‖) '' kernelBall K nd ρ)
      (‖Φ.toEuclideanLin g - y‖ + ρ * kernelVecNorm K⁻¹ g) :=
  isGreatest_kernelRobust_image_of_mul_transpose_eq hnd hρ (cfcSqrt_mul_transpose_eq hK.posSemidef)
    hK Φ y g

/-- Closed-form evaluation of `Papers.arxiv_2105_12516.kernelRobustObjective` for `0 < nd`,
`0 < ρ`, and `K.PosDef`: `kernelRobustObjective Φ y K ρ g = ‖Φ g - y‖ + ρ * kernelVecNorm K⁻¹ g`.
-/
theorem kernelRobustObjective_eq {nd ng : ℕ} (hnd : 0 < nd) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) :
    kernelRobustObjective Φ y K ρ g = ‖Φ.toEuclideanLin g - y‖ + ρ * kernelVecNorm K⁻¹ g :=
  (isGreatest_kernelRobust_image hnd hρ hK Φ y g).csSup_eq

/-- Exact attainment (`IsGreatest`) of the squared worst-case residual norm
`‖y - (Φ - Δ) g‖ ^ 2` over `kernelBall K nd ρ` when `0 < nd`, `0 < ρ`, and `K.PosDef`. -/
theorem isGreatest_kernelRobust_sq_image {nd ng : ℕ} (hnd : 0 < nd) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) :
    IsGreatest ((fun Δ ↦ ‖y - (Φ - Δ).toEuclideanLin g‖ ^ 2) '' kernelBall K nd ρ)
      (kernelRobustObjective Φ y K ρ g ^ 2) := by
  have hG := isGreatest_kernelRobust_image hnd hρ hK Φ y g
  have hM : kernelRobustObjective Φ y K ρ g = ‖Φ.toEuclideanLin g - y‖ + ρ * kernelVecNorm K⁻¹ g :=
    kernelRobustObjective_eq hnd hρ hK Φ y g
  rw [hM]
  refine ⟨?_, ?_⟩
  · obtain ⟨Δ₀, hΔ₀, hval⟩ := hG.1
    refine ⟨-Δ₀, (neg_mem_kernelBall_iff K nd ρ Δ₀).mpr hΔ₀, ?_⟩
    have heq : y - (Φ - -Δ₀).toEuclideanLin g = -((Φ + Δ₀).toEuclideanLin g - y) := by
      rw [sub_neg_eq_add, map_add Matrix.toEuclideanLin Φ Δ₀, LinearMap.add_apply]
      abel
    dsimp only at hval ⊢
    rw [heq, norm_neg, hval]
  · rintro _ ⟨Δ, hΔ, rfl⟩
    have hneg : -Δ ∈ kernelBall K nd ρ := (neg_mem_kernelBall_iff K nd ρ Δ).mpr hΔ
    have heq : y - (Φ - Δ).toEuclideanLin g = -((Φ + -Δ).toEuclideanLin g - y) := by
      rw [map_sub Matrix.toEuclideanLin Φ Δ, map_add Matrix.toEuclideanLin Φ (-Δ),
        map_neg Matrix.toEuclideanLin Δ, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.neg_apply]
      abel
    dsimp only
    rw [heq, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hG.2 ⟨-Δ, hneg, rfl⟩) 2

/-- Squared worst-case robust objective equals `kernelRobustObjective Φ y K ρ g ^ 2`. -/
theorem kernelRobustObjective_sq_eq {nd ng : ℕ} (hnd : 0 < nd) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) :
    sSup ((fun Δ ↦ ‖y - (Φ - Δ).toEuclideanLin g‖ ^ 2) '' kernelBall K nd ρ) =
      kernelRobustObjective Φ y K ρ g ^ 2 :=
  (isGreatest_kernelRobust_sq_image hnd hρ hK Φ y g).csSup_eq

/-- Minimizing `(kernelRobustObjective Φ y K ρ) ^ 2` globally is equivalent to minimizing
`kernelRobustObjective Φ y K ρ` when `K.PosDef` and `0 ≤ ρ`. -/
theorem isMinOn_kernelRobustObjective_sq_iff {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (g : EuclideanSpace ℝ (Fin ng)) :
    IsMinOn (fun g' ↦ kernelRobustObjective Φ y K ρ g' ^ 2) Set.univ g ↔
      IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ g := by
  refine forall₂_congr fun g' _ ↦ ?_
  exact sq_le_sq₀ (kernelRobustObjective_nonneg Φ y hK hρ g)
    (kernelRobustObjective_nonneg Φ y hK hρ g')

end KernelRobustObjective

/-! ### Main Robustness Theorem and Explicit Radius Formula -/

section MainTheorem

/-- The robustness radius `ρ_Reg := lam * ‖gReg‖_{K⁻¹} / ‖Φ gReg - y‖`. -/
def rhoReg {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ) : ℝ :=
  lam * kernelVecNorm K⁻¹ (gReg Φ y K lam) / ‖Φ.toEuclideanLin (gReg Φ y K lam) - y‖

/-- Unfolded definition of `Papers.arxiv_2105_12516.rhoReg`. -/
theorem rhoReg_def {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ) :
    rhoReg Φ y K lam =
      lam * kernelVecNorm K⁻¹ (gReg Φ y K lam) / ‖Φ.toEuclideanLin (gReg Φ y K lam) - y‖ := rfl

/-- For `K.PosDef` and `0 < lam`, `Φᵀ *ᵥ y.ofLp ≠ 0` if and only if `gReg Φ y K lam ≠ 0`. -/
theorem phi_transpose_mulVec_ne_zero_iff_gReg_ne_zero {nd ng : ℕ}
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    Φᵀ *ᵥ y.ofLp ≠ 0 ↔ gReg Φ y K lam ≠ 0 := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply WithLp.ofLp_injective 2
    rw [gReg_def]
    change (Φᵀ * Φ + lam • K⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ y.ofLp) = 0
    rw [h, Matrix.mulVec_zero]
  · rw [← normalEq_gReg Φ y hK hlam, h, WithLp.ofLp_zero, Matrix.mulVec_zero]

/-- For `K.PosDef` and `0 < lam`, if `gReg Φ y K lam ≠ 0`, then the residual
`Φ.toEuclideanLin (gReg Φ y K lam) - y` is nonzero. -/
theorem phi_mulVec_sub_ne_zero_of_gReg_ne_zero {nd ng : ℕ}
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hg : gReg Φ y K lam ≠ 0) :
    Φ.toEuclideanLin (gReg Φ y K lam) - y ≠ 0 := by
  intro hzero
  have hy_eq : Φ *ᵥ (gReg Φ y K lam).ofLp = y.ofLp := by
    have h0 := congrArg WithLp.ofLp (sub_eq_zero.mp hzero)
    exact h0
  have hnorm := normalEq_gReg Φ y hK hlam
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hy_eq, Matrix.smul_mulVec] at hnorm
  have hsmul : lam • (K⁻¹ *ᵥ (gReg Φ y K lam).ofLp) = 0 := by
    have hsub := congrArg (fun v ↦ v - Φᵀ *ᵥ y.ofLp) hnorm
    simpa only [add_sub_cancel_left, sub_self] using hsub
  have hKmul : K⁻¹ *ᵥ (gReg Φ y K lam).ofLp = 0 :=
    (smul_eq_zero.mp hsmul).resolve_left hlam.ne'
  have hKinv : IsUnit K⁻¹ := hK.inv.isUnit
  have hg_of : (gReg Φ y K lam).ofLp = 0 := by
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hKinv
    exact hinj (by rw [hKmul, Matrix.mulVec_zero])
  exact hg (WithLp.ofLp_injective 2 hg_of)

/-- When `K.PosDef`, `0 < lam`, and `Φᵀ *ᵥ y.ofLp ≠ 0`, the explicit robustness radius
`Papers.arxiv_2105_12516.rhoReg Φ y K lam` is strictly positive. -/
theorem rhoReg_pos {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hPhiY : Φᵀ *ᵥ y.ofLp ≠ 0) :
    0 < rhoReg Φ y K lam := by
  have hg_ne : gReg Φ y K lam ≠ 0 :=
    (phi_transpose_mulVec_ne_zero_iff_gReg_ne_zero Φ y hK hlam).mp hPhiY
  have hk_ne : kernelVecNorm K⁻¹ (gReg Φ y K lam) ≠ 0 :=
    fun h ↦ hg_ne ((kernelVecNorm_eq_zero_iff_of_posDef hK.inv).mp h)
  have hk_pos : 0 < kernelVecNorm K⁻¹ (gReg Φ y K lam) :=
    lt_of_le_of_ne (kernelVecNorm_nonneg K⁻¹ _) hk_ne.symm
  have hr_ne : Φ.toEuclideanLin (gReg Φ y K lam) - y ≠ 0 :=
    phi_mulVec_sub_ne_zero_of_gReg_ne_zero Φ y hK hlam hg_ne
  have hr_pos : 0 < ‖Φ.toEuclideanLin (gReg Φ y K lam) - y‖ :=
    norm_pos_iff.mpr hr_ne
  rw [rhoReg_def]
  exact div_pos (mul_pos hlam hk_pos) hr_pos

private lemma regDualCert_spec {nd ng : ℕ} (hnd : 0 < nd) (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (hPhiY : Φᵀ *ᵥ y.ofLp ≠ 0) :
    let gStar := gReg Φ y K lam
    let ρ := rhoReg Φ y K lam
    let r := y - Φ.toEuclideanLin gStar
    let v := (CFC.sqrt K)⁻¹.toEuclideanLin gStar
    let zStar : EuclideanSpace ℝ (Fin nd) := ‖r‖⁻¹ • r
    let wStar : EuclideanSpace ℝ (Fin ng) := -(‖v‖⁻¹ • v)
    0 < ρ ∧ 0 < ‖r‖ ∧ 0 < ‖v‖ ∧ ‖v‖ = kernelVecNorm K⁻¹ gStar ∧
      ‖zStar‖ = 1 ∧ ‖wStar‖ = 1 ∧
      Φᵀ.toEuclideanLin zStar + ρ • (CFC.sqrt K)⁻¹ᵀ.toEuclideanLin wStar = 0 ∧
      ⟪y, zStar⟫_ℝ = kernelRobustObjective Φ y K ρ gStar ∧
      ⟪r, zStar⟫_ℝ = ‖r‖ ∧ ⟪v, wStar⟫_ℝ = -‖v‖ := by
  dsimp only
  set gStar := gReg Φ y K lam
  set ρ := rhoReg Φ y K lam
  have hρ_pos : 0 < ρ := rhoReg_pos Φ y hK hlam hPhiY
  set R := CFC.sqrt K
  have hKR : R * Rᵀ = K := cfcSqrt_mul_transpose_eq hK.posSemidef
  set r : EuclideanSpace ℝ (Fin nd) := y - Φ.toEuclideanLin gStar
  set v : EuclideanSpace ℝ (Fin ng) := R⁻¹.toEuclideanLin gStar
  have hg_ne : gStar ≠ 0 :=
    (phi_transpose_mulVec_ne_zero_iff_gReg_ne_zero Φ y hK hlam).mp hPhiY
  have hr_ne : r ≠ 0 := by
    have hsub := phi_mulVec_sub_ne_zero_of_gReg_ne_zero Φ y hK hlam hg_ne
    intro hr0
    apply hsub
    have heq : Φ.toEuclideanLin gStar - y = -r := by dsimp only [r]; abel
    rw [heq, hr0, neg_zero]
  have hr_norm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
  have hv_norm_eq : ‖v‖ = kernelVecNorm K⁻¹ gStar := by
    have hv_def : v = (EuclideanSpace.equiv (Fin ng) ℝ).symm (R⁻¹ *ᵥ gStar.ofLp) := rfl
    rw [hv_def, kernelVecNorm_inv_eq_norm_inv_mulVec hKR gStar]
  have hv_norm_pos : 0 < ‖v‖ := by
    rw [hv_norm_eq]
    exact lt_of_le_of_ne (kernelVecNorm_nonneg K⁻¹ gStar)
      (fun h ↦ hg_ne ((kernelVecNorm_eq_zero_iff_of_posDef hK.inv).mp h.symm))
  let zStar : EuclideanSpace ℝ (Fin nd) := ‖r‖⁻¹ • r
  let wStar : EuclideanSpace ℝ (Fin ng) := -(‖v‖⁻¹ • v)
  have hz_norm : ‖zStar‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hr_norm_pos.ne']
  have hw_norm : ‖wStar‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm_pos.ne']
  have hρ_inv_v : ρ * ‖v‖⁻¹ = lam / ‖r‖ := by
    have hr_norm_sub : ‖Φ.toEuclideanLin gStar - y‖ = ‖r‖ := by
      have heq : Φ.toEuclideanLin gStar - y = -r := by dsimp only [r]; abel
      rw [heq, norm_neg]
    dsimp only [ρ]
    rw [rhoReg_def, hr_norm_sub, ← hv_norm_eq]
    field_simp [hr_norm_pos.ne', hv_norm_pos.ne']
  have hdual_eq : Φᵀ.toEuclideanLin zStar + ρ • R⁻¹ᵀ.toEuclideanLin wStar = 0 := by
    apply WithLp.ofLp_injective 2
    have hleft : (Φᵀ.toEuclideanLin zStar + ρ • R⁻¹ᵀ.toEuclideanLin wStar).ofLp =
        ‖r‖⁻¹ • (Φᵀ *ᵥ y.ofLp - (Φᵀ * Φ + lam • K⁻¹) *ᵥ gStar.ofLp) := by
      have hw_of : wStar.ofLp = -(‖v‖⁻¹ • (R⁻¹ *ᵥ gStar.ofLp)) := rfl
      have hz_of : zStar.ofLp = ‖r‖⁻¹ • (y.ofLp - Φ *ᵥ gStar.ofLp) := rfl
      change Φᵀ *ᵥ zStar.ofLp + ρ • (R⁻¹ᵀ *ᵥ wStar.ofLp) = _
      rw [hz_of, hw_of, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.transpose_nonsing_inv,
        transpose_inv_mulVec_inv_eq_inv_mulVec hKR gStar, smul_neg, smul_smul, hρ_inv_v,
        Matrix.add_mulVec, Matrix.smul_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        div_eq_mul_inv]
      ring
    rw [hleft, normalEq_gReg Φ y hK hlam, sub_self, smul_zero, WithLp.ofLp_zero]
  have hr_inner_self : ⟪r, zStar⟫_ℝ = ‖r‖ := by
    dsimp only [zStar]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hr_norm_pos.ne', one_mul]
  have hv_inner_self : ⟪v, wStar⟫_ℝ = -‖v‖ := by
    dsimp only [wStar]
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hv_norm_pos.ne', one_mul]
  have hy_val : ⟪y, zStar⟫_ℝ = kernelRobustObjective Φ y K ρ gStar := by
    have hsplit : ⟪y, zStar⟫_ℝ = ⟪r, zStar⟫_ℝ + ⟪Φ.toEuclideanLin gStar, zStar⟫_ℝ := by
      have hy_eq : y = r + Φ.toEuclideanLin gStar := by dsimp only [r]; abel
      calc ⟪y, zStar⟫_ℝ = ⟪r + Φ.toEuclideanLin gStar, zStar⟫_ℝ := by rw [← hy_eq]
        _ = ⟪r, zStar⟫_ℝ + ⟪Φ.toEuclideanLin gStar, zStar⟫_ℝ := inner_add_left _ _ _
    have hr_inner : ⟪r, zStar⟫_ℝ = ‖Φ.toEuclideanLin gStar - y‖ := by
      have heq : Φ.toEuclideanLin gStar - y = -r := by dsimp only [r]; abel
      rw [heq, norm_neg, hr_inner_self]
    have hPhi_inner : ⟪Φ.toEuclideanLin gStar, zStar⟫_ℝ = ρ * kernelVecNorm K⁻¹ gStar := by
      have hadj : ⟪Φ.toEuclideanLin gStar, zStar⟫_ℝ = ⟪gStar, Φᵀ.toEuclideanLin zStar⟫_ℝ := by
        rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
      have hneg_dual : Φᵀ.toEuclideanLin zStar = -(ρ • R⁻¹ᵀ.toEuclideanLin wStar) :=
        eq_neg_of_add_eq_zero_left hdual_eq
      rw [hadj, hneg_dual, inner_neg_right, inner_smul_right,
        Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose]
      change -(ρ * ⟪v, wStar⟫_ℝ) = _
      rw [hv_inner_self, mul_neg, neg_neg, hv_norm_eq]
    rw [hsplit, hr_inner, hPhi_inner, kernelRobustObjective_eq hnd hρ_pos hK Φ y gStar]
  exact ⟨hρ_pos, hr_norm_pos, hv_norm_pos, hv_norm_eq, hz_norm, hw_norm, hdual_eq, hy_val,
    hr_inner_self, hv_inner_self⟩

/-- When `0 < nd`, `K.PosDef`, `0 < lam`, and `Φᵀ *ᵥ y.ofLp ≠ 0`, `gReg Φ y K lam` is a global
minimizer of `kernelRobustObjective Φ y K (rhoReg Φ y K lam)`. -/
theorem isMinOn_kernelRobustObjective_rhoReg {nd ng : ℕ} (hnd : 0 < nd)
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hPhiY : Φᵀ *ᵥ y.ofLp ≠ 0) :
    IsMinOn (kernelRobustObjective Φ y K (rhoReg Φ y K lam)) Set.univ (gReg Φ y K lam) := by
  set gStar := gReg Φ y K lam
  set ρ := rhoReg Φ y K lam
  set R := CFC.sqrt K
  have hKR : R * Rᵀ = K := cfcSqrt_mul_transpose_eq hK.posSemidef
  set r : EuclideanSpace ℝ (Fin nd) := y - Φ.toEuclideanLin gStar
  set v : EuclideanSpace ℝ (Fin ng) := R⁻¹.toEuclideanLin gStar
  set zStar : EuclideanSpace ℝ (Fin nd) := ‖r‖⁻¹ • r
  set wStar : EuclideanSpace ℝ (Fin ng) := -(‖v‖⁻¹ • v)
  obtain ⟨hρ_pos, _, _, _, hz_norm, hw_norm, hdual_eq, hy_val, _, _⟩ :=
    regDualCert_spec hnd Φ y hK hlam hPhiY
  intro g _
  change kernelRobustObjective Φ y K ρ gStar ≤ kernelRobustObjective Φ y K ρ g
  rw [← hy_val, kernelRobustObjective_eq hnd hρ_pos hK Φ y g]
  have hsplit : ⟪y, zStar⟫_ℝ =
      ⟪y - Φ.toEuclideanLin g, zStar⟫_ℝ + ⟪Φ.toEuclideanLin g, zStar⟫_ℝ := by
    have hy_eq : y = (y - Φ.toEuclideanLin g) + Φ.toEuclideanLin g := by abel
    calc ⟪y, zStar⟫_ℝ = ⟪(y - Φ.toEuclideanLin g) + Φ.toEuclideanLin g, zStar⟫_ℝ := by
          rw [← hy_eq]
      _ = ⟪y - Φ.toEuclideanLin g, zStar⟫_ℝ + ⟪Φ.toEuclideanLin g, zStar⟫_ℝ :=
          inner_add_left _ _ _
  have h1 : ⟪y - Φ.toEuclideanLin g, zStar⟫_ℝ ≤ ‖Φ.toEuclideanLin g - y‖ := by
    have hnorm_eq : ‖y - Φ.toEuclideanLin g‖ = ‖Φ.toEuclideanLin g - y‖ := norm_sub_rev _ _
    calc ⟪y - Φ.toEuclideanLin g, zStar⟫_ℝ
        ≤ |⟪y - Φ.toEuclideanLin g, zStar⟫_ℝ| := le_abs_self _
      _ ≤ ‖y - Φ.toEuclideanLin g‖ * ‖zStar‖ := abs_real_inner_le_norm _ _
      _ = ‖Φ.toEuclideanLin g - y‖ := by rw [hz_norm, mul_one, hnorm_eq]
  have h2 : ⟪Φ.toEuclideanLin g, zStar⟫_ℝ ≤ ρ * kernelVecNorm K⁻¹ g := by
    have hadj : ⟪Φ.toEuclideanLin g, zStar⟫_ℝ = ⟪g, Φᵀ.toEuclideanLin zStar⟫_ℝ := by
      rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
    have hneg_dual : Φᵀ.toEuclideanLin zStar = -(ρ • R⁻¹ᵀ.toEuclideanLin wStar) :=
      eq_neg_of_add_eq_zero_left hdual_eq
    have hRin : R⁻¹.toEuclideanLin g =
        (EuclideanSpace.equiv (Fin ng) ℝ).symm (R⁻¹ *ᵥ g.ofLp) := rfl
    rw [hadj, hneg_dual, inner_neg_right, inner_smul_right,
      Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose]
    have hcs : -⟪R⁻¹.toEuclideanLin g, wStar⟫_ℝ ≤ ‖R⁻¹.toEuclideanLin g‖ * ‖wStar‖ := by
      calc -⟪R⁻¹.toEuclideanLin g, wStar⟫_ℝ
          ≤ |⟪R⁻¹.toEuclideanLin g, wStar⟫_ℝ| := neg_le_abs _
        _ ≤ ‖R⁻¹.toEuclideanLin g‖ * ‖wStar‖ := abs_real_inner_le_norm _ _
    calc -(ρ * ⟪R⁻¹.toEuclideanLin g, wStar⟫_ℝ)
        = ρ * (-⟪R⁻¹.toEuclideanLin g, wStar⟫_ℝ) := by ring
      _ ≤ ρ * (‖R⁻¹.toEuclideanLin g‖ * ‖wStar‖) := mul_le_mul_of_nonneg_left hcs hρ_pos.le
      _ = ρ * kernelVecNorm K⁻¹ g := by
          rw [hw_norm, mul_one, hRin, ← kernelVecNorm_inv_eq_norm_inv_mulVec hKR g]
  linarith

/-- When `0 < nd`, `K.PosDef`, `0 < lam`, and `Φᵀ *ᵥ y.ofLp = 0`, we have `gReg Φ y K lam = 0`,
and it globally minimizes `kernelRobustObjective Φ y K ρ` for **every** radius `ρ > 0`. -/
theorem isMinOn_kernelRobustObjective_of_eq_zero {nd ng : ℕ} (hnd : 0 < nd)
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hPhiY : Φᵀ *ᵥ y.ofLp = 0) :
    ∀ ρ > 0, IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ (gReg Φ y K lam) := by
  have hg0 : gReg Φ y K lam = 0 := by
    by_contra hne
    exact ((phi_transpose_mulVec_ne_zero_iff_gReg_ne_zero Φ y hK hlam).mpr hne) hPhiY
  intro ρ hρ g _
  change kernelRobustObjective Φ y K ρ (gReg Φ y K lam) ≤ kernelRobustObjective Φ y K ρ g
  rw [hg0, kernelRobustObjective_eq hnd hρ hK Φ y 0, kernelRobustObjective_eq hnd hρ hK Φ y g,
    map_zero, zero_sub, norm_neg, kernelVecNorm_zero, mul_zero, add_zero]
  have horth : ⟪Φ.toEuclideanLin g, y⟫_ℝ = 0 := by
    rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose]
    have hPhiTy : Φᵀ.toEuclideanLin y = 0 := by
      apply WithLp.ofLp_injective 2
      exact hPhiY
    rw [hPhiTy, inner_zero_left]
  have hnorm_le : ‖y‖ ≤ ‖Φ.toEuclideanLin g - y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg y) (norm_nonneg _), norm_sub_sq_real, horth]
    linarith [sq_nonneg ‖Φ.toEuclideanLin g‖]
  linarith [mul_nonneg hρ.le (kernelVecNorm_nonneg K⁻¹ g)]

/-- **Equivalence of kernel-regularized and robust least squares**: for any `0 < nd`, `K.PosDef`,
`0 < lam`, `Φ`, and `y`, there exists `ρ > 0` such that `gReg Φ y K lam` globally minimizes
`kernelRobustObjective Φ y K ρ`. -/
theorem thm_RegLS_is_KRLS {nd ng : ℕ} (hnd : 0 < nd) (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ ρ > 0, IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ (gReg Φ y K lam) := by
  by_cases hPhiY : Φᵀ *ᵥ y.ofLp = 0
  · exact ⟨1, zero_lt_one, isMinOn_kernelRobustObjective_of_eq_zero hnd Φ y hK hlam hPhiY 1
      zero_lt_one⟩
  · exact ⟨rhoReg Φ y K lam, rhoReg_pos Φ y hK hlam hPhiY,
      isMinOn_kernelRobustObjective_rhoReg hnd Φ y hK hlam hPhiY⟩

/-- Squared-objective version of `Papers.arxiv_2105_12516.thm_RegLS_is_KRLS`. -/
theorem thm_RegLS_is_KRLS_sq {nd ng : ℕ} (hnd : 0 < nd) (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ ρ > 0, IsMinOn (fun g ↦ kernelRobustObjective Φ y K ρ g ^ 2) Set.univ (gReg Φ y K lam) := by
  obtain ⟨ρ, hρ, hmin⟩ := thm_RegLS_is_KRLS hnd Φ y hK hlam
  exact ⟨ρ, hρ, (isMinOn_kernelRobustObjective_sq_iff Φ y hK hρ.le _).mpr hmin⟩

end MainTheorem

/-! ### Epigraph SOCP Reformulation and Strong Duality -/

section SocpReformulation

/-- Epigraph attainment for addition: `u + v` is the least element of
`{a : ℝ | ∃ b : ℝ, u ≤ a - b ∧ v ≤ b}`, attained at `b = v`. -/
theorem isLeast_epigraph_sum (u v : ℝ) :
    IsLeast {a : ℝ | ∃ b : ℝ, u ≤ a - b ∧ v ≤ b} (u + v) := by
  refine ⟨⟨v, by simp, le_rfl⟩, ?_⟩
  rintro a ⟨b, hub, hvb⟩
  linarith

/-- Epigraph infimum identity: `u + v = sInf {a : ℝ | ∃ b : ℝ, u ≤ a - b ∧ v ≤ b}`. -/
theorem epigraph_min_eq_sum (u v : ℝ) :
    u + v = sInf {a : ℝ | ∃ b : ℝ, u ≤ a - b ∧ v ≤ b} :=
  (isLeast_epigraph_sum u v).csInf_eq.symm

/-- Packs `(g, a, b)` into `EuclideanSpace ℝ (Fin (ng + 2))` via `Fin.append g.ofLp ![a, b]`. -/
def regSocpPack {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    EuclideanSpace ℝ (Fin (ng + 2)) :=
  WithLp.toLp 2 (Fin.append g.ofLp ![a, b])

/-- Unfolded definition of `Papers.arxiv_2105_12516.regSocpPack`. -/
theorem regSocpPack_def {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    regSocpPack g a b = WithLp.toLp 2 (Fin.append g.ofLp ![a, b]) := rfl

@[simp, grind =]
theorem regSocpPack_castAdd {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) (i : Fin ng) :
    regSocpPack g a b (Fin.castAdd 2 i) = g i := by
  rw [regSocpPack_def]
  exact Fin.append_left g.ofLp ![a, b] i

@[simp, grind =]
theorem regSocpPack_natAdd_zero {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    regSocpPack g a b (Fin.natAdd ng 0) = a := by
  rw [regSocpPack_def]
  exact Fin.append_right g.ofLp ![a, b] 0

@[simp, grind =]
theorem regSocpPack_natAdd_one {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    regSocpPack g a b (Fin.natAdd ng 1) = b := by
  rw [regSocpPack_def]
  exact Fin.append_right g.ofLp ![a, b] 1

/-- Extracts the first `ng` coordinates of `x : EuclideanSpace ℝ (Fin (ng + 2))`. -/
def regSocpHead {ng : ℕ} (x : EuclideanSpace ℝ (Fin (ng + 2))) : EuclideanSpace ℝ (Fin ng) :=
  WithLp.toLp 2 fun i ↦ x.ofLp (Fin.castAdd 2 i)

/-- Unfolded definition of `Papers.arxiv_2105_12516.regSocpHead`. -/
theorem regSocpHead_def {ng : ℕ} (x : EuclideanSpace ℝ (Fin (ng + 2))) :
    regSocpHead x = WithLp.toLp 2 fun i ↦ x.ofLp (Fin.castAdd 2 i) := rfl

@[simp, grind =]
theorem regSocpHead_apply {ng : ℕ} (x : EuclideanSpace ℝ (Fin (ng + 2))) (i : Fin ng) :
    regSocpHead x i = x (Fin.castAdd 2 i) := rfl

@[simp, grind =]
theorem regSocpHead_regSocpPack {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    regSocpHead (regSocpPack g a b) = g := by
  ext i
  rw [regSocpHead_apply, regSocpPack_castAdd]

/-- Every `x : EuclideanSpace ℝ (Fin (ng + 2))` decomposes as
`regSocpPack (regSocpHead x) (x (Fin.natAdd ng 0)) (x (Fin.natAdd ng 1))`. -/
theorem regSocpPack_eta {ng : ℕ} (x : EuclideanSpace ℝ (Fin (ng + 2))) :
    regSocpPack (regSocpHead x) (x (Fin.natAdd ng 0)) (x (Fin.natAdd ng 1)) = x := by
  rw [regSocpPack_def]
  apply WithLp.ofLp_injective 2
  have h2 : ![x (Fin.natAdd ng 0), x (Fin.natAdd ng 1)] =
      fun j : Fin 2 ↦ x.ofLp (Fin.natAdd ng j) := by
    ext j
    fin_cases j <;> rfl
  rw [h2]
  exact Fin.append_castAdd_natAdd

private lemma regSocpPack_ext_iff {ng : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin ng)} {a₁ a₂ b₁ b₂ : ℝ} :
    regSocpPack g₁ a₁ b₁ = regSocpPack g₂ a₂ b₂ ↔ g₁ = g₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · have hg := congrArg regSocpHead h
    simpa only [regSocpHead_regSocpPack] using hg
  · have ha := congrArg (fun x : EuclideanSpace ℝ (Fin (ng + 2)) ↦ x (Fin.natAdd ng 0)) h
    simpa only [regSocpPack_natAdd_zero] using ha
  · have hb := congrArg (fun x : EuclideanSpace ℝ (Fin (ng + 2)) ↦ x (Fin.natAdd ng 1)) h
    simpa only [regSocpPack_natAdd_one] using hb
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma regSocpPack_add {ng : ℕ} (g₁ g₂ : EuclideanSpace ℝ (Fin ng)) (a₁ a₂ b₁ b₂ : ℝ) :
    regSocpPack g₁ a₁ b₁ + regSocpPack g₂ a₂ b₂ = regSocpPack (g₁ + g₂) (a₁ + a₂) (b₁ + b₂) := by
  rw [← regSocpPack_eta (regSocpPack g₁ a₁ b₁ + regSocpPack g₂ a₂ b₂)]
  congr 1
  · ext i; simp
  · simp
  · simp

private lemma regSocpPack_smul {ng : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    c • regSocpPack g a b = regSocpPack (c • g) (c * a) (c * b) := by
  rw [← regSocpPack_eta (c • regSocpPack g a b)]
  congr 1
  · ext i; simp [smul_eq_mul]
  · simp [smul_eq_mul]
  · simp [smul_eq_mul]

private lemma inner_regSocpPack {ng : ℕ} (g₁ g₂ : EuclideanSpace ℝ (Fin ng))
    (a₁ a₂ b₁ b₂ : ℝ) :
    ⟪regSocpPack g₁ a₁ b₁, regSocpPack g₂ a₂ b₂⟫_ℝ = ⟪g₁, g₂⟫_ℝ + a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, regSocpPack_castAdd, regSocpPack_natAdd_zero,
    regSocpPack_natAdd_one, PiLp.inner_apply]
  ring

/-- Block matrix `[Φ  0  0] : Matrix (Fin nd) (Fin (ng + 2)) ℝ` in the SOCP reformulation. -/
def regSocpA {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ) :
    Matrix (Fin nd) (Fin (ng + 2)) ℝ :=
  Matrix.of fun i ↦ Fin.append (Φ i) 0

/-- Unfolded definition of `Papers.arxiv_2105_12516.regSocpA`. -/
theorem regSocpA_def {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ) :
    regSocpA Φ = Matrix.of fun i ↦ Fin.append (Φ i) 0 := rfl

/-- Block matrix `[ρ • (CFC.sqrt K)⁻¹  0  0] : Matrix (Fin ng) (Fin (ng + 2)) ℝ` in the SOCP
reformulation. -/
def regSocpB {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ) :
    Matrix (Fin ng) (Fin (ng + 2)) ℝ :=
  Matrix.of fun i ↦ Fin.append ((ρ • (CFC.sqrt K)⁻¹) i) 0

/-- Unfolded definition of `Papers.arxiv_2105_12516.regSocpB`. -/
theorem regSocpB_def {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ) :
    regSocpB K ρ = Matrix.of fun i ↦ Fin.append ((ρ • (CFC.sqrt K)⁻¹) i) 0 := rfl

/-- First SOCP cone linear functional vector `[0ᵀ, 1, -1]ᵀ`. -/
def regSocpVecA (ng : ℕ) : EuclideanSpace ℝ (Fin (ng + 2)) :=
  regSocpPack 0 1 (-1)

/-- Unfolded definition of `Papers.arxiv_2105_12516.regSocpVecA`. -/
theorem regSocpVecA_def (ng : ℕ) : regSocpVecA ng = regSocpPack 0 1 (-1) := rfl

/-- Second SOCP cone linear functional vector `[0ᵀ, 0, 1]ᵀ`. -/
def regSocpVecB (ng : ℕ) : EuclideanSpace ℝ (Fin (ng + 2)) :=
  regSocpPack 0 0 1

/-- Unfolded definition of `Papers.arxiv_2105_12516.regSocpVecB`. -/
theorem regSocpVecB_def (ng : ℕ) : regSocpVecB ng = regSocpPack 0 0 1 := rfl

/-- Primal SOCP objective vector `[0ᵀ, 1, 0]ᵀ`. -/
def regSocpVecC (ng : ℕ) : EuclideanSpace ℝ (Fin (ng + 2)) :=
  regSocpPack 0 1 0

/-- Unfolded definition of `Papers.arxiv_2105_12516.regSocpVecC`. -/
theorem regSocpVecC_def (ng : ℕ) : regSocpVecC ng = regSocpPack 0 1 0 := rfl

/-- Primal SOCP data shift vector `y`. -/
def regSocpVecD {nd : ℕ} (y : EuclideanSpace ℝ (Fin nd)) : EuclideanSpace ℝ (Fin nd) := y

/-- Unfolded definition of `Papers.arxiv_2105_12516.regSocpVecD`. -/
theorem regSocpVecD_def {nd : ℕ} (y : EuclideanSpace ℝ (Fin nd)) : regSocpVecD y = y := rfl

private lemma toEuclideanLin_padCols_regSocpPack {m ng : ℕ} (M : Matrix (Fin m) (Fin ng) ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    (Matrix.of fun i ↦ Fin.append (M i) (0 : Fin 2 → ℝ)).toEuclideanLin (regSocpPack g a b) =
      M.toEuclideanLin g := by
  apply WithLp.ofLp_injective 2
  ext i
  change ((Matrix.of fun r ↦ Fin.append (M r) (0 : Fin 2 → ℝ)) *ᵥ (regSocpPack g a b).ofLp) i =
    (M *ᵥ g.ofLp) i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add, Fin.sum_univ_two,
    regSocpPack_def, WithLp.ofLp_toLp, Fin.append_left, Fin.append_right, Pi.zero_apply,
    zero_mul, add_zero]

private lemma toEuclideanLin_transpose_padCols {m ng : ℕ} (M : Matrix (Fin m) (Fin ng) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    (Matrix.of fun i ↦ Fin.append (M i) (0 : Fin 2 → ℝ))ᵀ.toEuclideanLin z =
      regSocpPack (Mᵀ.toEuclideanLin z) 0 0 := by
  rw [← regSocpPack_eta ((Matrix.of fun i ↦ Fin.append (M i) (0 : Fin 2 → ℝ))ᵀ.toEuclideanLin z)]
  congr 1
  · apply WithLp.ofLp_injective 2
    ext j
    change ((Matrix.of fun i ↦ Fin.append (M i) (0 : Fin 2 → ℝ))ᵀ *ᵥ z.ofLp)
        (Fin.castAdd 2 j) = (Mᵀ *ᵥ z.ofLp) j
    simp [Matrix.mulVec, dotProduct, Fin.append_left]
  · change ((Matrix.of fun i ↦ Fin.append (M i) (0 : Fin 2 → ℝ))ᵀ *ᵥ z.ofLp)
        (Fin.natAdd ng 0) = 0
    simp [Matrix.mulVec, dotProduct, Fin.append_right]
  · change ((Matrix.of fun i ↦ Fin.append (M i) (0 : Fin 2 → ℝ))ᵀ *ᵥ z.ofLp)
        (Fin.natAdd ng 1) = 0
    simp [Matrix.mulVec, dotProduct, Fin.append_right]

private lemma regSocpA_toEuclideanLin {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    (regSocpA Φ).toEuclideanLin (regSocpPack g a b) = Φ.toEuclideanLin g := by
  rw [regSocpA_def]
  exact toEuclideanLin_padCols_regSocpPack Φ g a b

private lemma regSocpB_toEuclideanLin {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    (regSocpB K ρ).toEuclideanLin (regSocpPack g a b) = (ρ • (CFC.sqrt K)⁻¹).toEuclideanLin g := by
  rw [regSocpB_def]
  exact toEuclideanLin_padCols_regSocpPack (ρ • (CFC.sqrt K)⁻¹) g a b

private lemma inner_regSocpVecA {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    ⟪regSocpVecA ng, regSocpPack g a b⟫_ℝ = a - b := by
  rw [regSocpVecA_def, inner_regSocpPack]
  simp only [inner_zero_left, zero_add]
  ring

private lemma inner_regSocpVecB {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    ⟪regSocpVecB ng, regSocpPack g a b⟫_ℝ = b := by
  rw [regSocpVecB_def, inner_regSocpPack]
  simp only [inner_zero_left, zero_add, zero_mul, one_mul, add_zero]

private lemma inner_regSocpVecC {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    ⟪regSocpVecC ng, regSocpPack g a b⟫_ℝ = a := by
  rw [regSocpVecC_def, inner_regSocpPack]
  simp only [inner_zero_left, zero_add, one_mul, zero_mul, add_zero]

private lemma norm_regSocpB_toEuclideanLin {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ}
    (hK : K.PosDef) {ρ : ℝ} (hρ : 0 ≤ ρ) (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    ‖(regSocpB K ρ).toEuclideanLin (regSocpPack g a b)‖ = ρ * kernelVecNorm K⁻¹ g := by
  rw [regSocpB_toEuclideanLin, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hρ,
    kernelVecNorm_inv_eq_norm_inv_mulVec (cfcSqrt_mul_transpose_eq hK.posSemidef) g]
  rfl

/-- Exact equivalence between primal SOCP feasibility of `regSocpPack g a b` and the epigraph
second-order cone constraints `‖Φ g - y‖ ≤ a - b ∧ ρ * kernelVecNorm K⁻¹ g ≤ b`. -/
theorem mem_socpPrimalFeasible_regSocp_iff {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    regSocpPack g a b ∈
        socpPrimalFeasible (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
          (regSocpVecD y) ↔
      ‖Φ.toEuclideanLin g - y‖ ≤ a - b ∧ ρ * kernelVecNorm K⁻¹ g ≤ b := by
  rw [mem_socpPrimalFeasible_iff, regSocpA_toEuclideanLin, regSocpVecD_def,
    norm_regSocpB_toEuclideanLin hK hρ, inner_regSocpVecA, inner_regSocpVecB]

/-- Strict primal Slater witness `(0, ‖y‖ + 1 + ε, 1)` for any `ε > 0`. -/
theorem strictlyFeasible_regSocp_witness {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let x := regSocpPack (0 : EuclideanSpace ℝ (Fin ng)) (‖y‖ + 1 + ε) 1
    ‖(regSocpA Φ).toEuclideanLin x - regSocpVecD y‖ < ⟪regSocpVecA ng, x⟫_ℝ ∧
      ‖(regSocpB K ρ).toEuclideanLin x‖ < ⟪regSocpVecB ng, x⟫_ℝ := by
  dsimp only
  rw [regSocpA_toEuclideanLin, regSocpB_toEuclideanLin, regSocpVecD_def, inner_regSocpVecA,
    inner_regSocpVecB, map_zero, map_zero, zero_sub, norm_neg, norm_zero]
  exact ⟨by linarith, zero_lt_one⟩

/-- Primal Slater strict feasibility holds unconditionally for the SOCP reformulation. -/
theorem hasSocpPrimalSlater_regSocp {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ) :
    HasSocpPrimalSlater (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
      (regSocpVecD y) := by
  rw [hasSocpPrimalSlater_iff]
  exact ⟨regSocpPack (0 : EuclideanSpace ℝ (Fin ng)) (‖y‖ + 1 + 1) 1,
    strictlyFeasible_regSocp_witness Φ y K ρ zero_lt_one⟩

/-- The primal SOCP objective `⟪regSocpVecC ng, x⟫_ℝ` is bounded below by `0` on the primal
feasible set. -/
theorem socpPrimalFeasible_regSocp_bddBelow {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ) :
    ∀ x ∈ socpPrimalFeasible (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecD y),
      0 ≤ ⟪regSocpVecC ng, x⟫_ℝ := by
  intro x hx
  rw [mem_socpPrimalFeasible_iff] at hx
  have h1 : 0 ≤ ⟪regSocpVecA ng, x⟫_ℝ := (norm_nonneg _).trans hx.1
  have h2 : 0 ≤ ⟪regSocpVecB ng, x⟫_ℝ := (norm_nonneg _).trans hx.2
  rw [← regSocpPack_eta x] at h1 h2 ⊢
  rw [inner_regSocpVecA] at h1
  rw [inner_regSocpVecB] at h2
  rw [inner_regSocpVecC]
  linarith

/-- Dual feasibility characterization corresponding to the simplified dual SOCP:
`s = 1`, `t = 1`, `Φᵀ z + ρ (CFC.sqrt K)⁻¹ᵀ w = 0`, `‖z‖ ≤ 1`, and `‖w‖ ≤ 1`. -/
theorem mem_socpDualFeasible_regSocp_iff {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ) (u : SocpConeSpace nd ng) :
    u ∈ socpDualFeasible (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) ↔
      u.fst.fst = 1 ∧ u.snd.fst = 1 ∧
        Φᵀ.toEuclideanLin u.fst.snd + ρ • (CFC.sqrt K)⁻¹ᵀ.toEuclideanLin u.snd.snd = 0 ∧
        ‖u.fst.snd‖ ≤ 1 ∧ ‖u.snd.snd‖ ≤ 1 := by
  rw [mem_socpDualFeasible_iff_coords, regSocpA_def, regSocpB_def,
    toEuclideanLin_transpose_padCols Φ u.fst.snd,
    toEuclideanLin_transpose_padCols (ρ • (CFC.sqrt K)⁻¹) u.snd.snd,
    Matrix.transpose_smul, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
    regSocpVecA_def, regSocpVecB_def, regSocpVecC_def,
    regSocpPack_smul, regSocpPack_smul,
    regSocpPack_add, regSocpPack_add, regSocpPack_add,
    regSocpPack_ext_iff]
  simp only [smul_zero, mul_zero, add_zero, zero_add, mul_one, mul_neg]
  constructor
  · rintro ⟨⟨heq, hs, hst⟩, hz, hw⟩
    have hs1 : u.fst.fst = 1 := hs
    have ht1 : u.snd.fst = 1 := by linarith
    refine ⟨hs1, ht1, heq, ?_, ?_⟩
    · rwa [hs1] at hz
    · rwa [ht1] at hw
  · rintro ⟨hs1, ht1, heq, hz, hw⟩
    refine ⟨⟨heq, hs1, by linarith⟩, ?_, ?_⟩
    · rwa [hs1]
    · rwa [ht1]

/-- Dual Slater strict feasibility holds unconditionally for the SOCP reformulation via
`((1, 0), (1, 0))`, since `‖0‖ < 1` and `regSocpVecA ng + regSocpVecB ng = regSocpVecC ng`. -/
theorem hasSocpDualSlater_regSocp {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ) :
    HasSocpDualSlater (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
      (regSocpVecC ng) := by
  rw [hasSocpDualSlater_iff_coords]
  refine ⟨1, 1, 0, 0, ?_, by simp, by simp⟩
  rw [map_zero, map_zero, zero_add, zero_add, one_smul, one_smul,
    regSocpVecA_def, regSocpVecB_def, regSocpVecC_def, regSocpPack_add]
  simp

/-- The dual SOCP objective `⟪regSocpVecD y, u.fst.snd⟫_ℝ` is bounded above by `‖y‖` on the dual
feasible set. -/
theorem socpDualFeasible_regSocp_bddAbove {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ) :
    ∀ u ∈ socpDualFeasible (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng),
      ⟪regSocpVecD y, u.fst.snd⟫_ℝ ≤ ‖y‖ := by
  intro u hu
  rw [mem_socpDualFeasible_regSocp_iff] at hu
  rw [regSocpVecD_def]
  calc ⟪y, u.fst.snd⟫_ℝ
      ≤ |⟪y, u.fst.snd⟫_ℝ| := le_abs_self _
    _ ≤ ‖y‖ * ‖u.fst.snd‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hu.2.2.2.1 (norm_nonneg y)
    _ = ‖y‖ := mul_one _

/-- Exact equality in `EReal` between the SOCP primal optimal value and the infimum of
`kernelRobustObjective Φ y K ρ` when `0 < nd`, `0 < ρ`, and `K.PosDef`. -/
theorem socpPrimalOptVal_regSocp_eq {nd ng : ℕ} (hnd : 0 < nd)
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {ρ : ℝ} (hρ : 0 < ρ) :
    socpPrimalOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) (regSocpVecD y) =
      sInf ((fun g ↦ (kernelRobustObjective Φ y K ρ g : EReal)) '' Set.univ) := by
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff]
    rintro _ ⟨g, _, rfl⟩
    let a := kernelRobustObjective Φ y K ρ g
    let b := ρ * kernelVecNorm K⁻¹ g
    have hfeas : regSocpPack g a b ∈ socpPrimalFeasible (regSocpA Φ) (regSocpB K ρ)
        (regSocpVecA ng) (regSocpVecB ng) (regSocpVecD y) := by
      rw [mem_socpPrimalFeasible_regSocp_iff Φ y hK hρ.le]
      refine ⟨?_, le_rfl⟩
      have heq := kernelRobustObjective_eq hnd hρ hK Φ y g
      dsimp only [a, b]
      linarith
    calc socpPrimalOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
          (regSocpVecC ng) (regSocpVecD y)
        ≤ (⟪regSocpVecC ng, regSocpPack g a b⟫_ℝ : EReal) :=
            socpPrimalOptVal_le_of_mem hfeas
      _ = (kernelRobustObjective Φ y K ρ g : EReal) := by
            rw [inner_regSocpVecC]
  · rw [le_socpPrimalOptVal_iff]
    intro x hx
    let g := regSocpHead x
    let a := x (Fin.natAdd ng 0)
    let b := x (Fin.natAdd ng 1)
    have hfeas : regSocpPack g a b ∈ socpPrimalFeasible (regSocpA Φ) (regSocpB K ρ)
        (regSocpVecA ng) (regSocpVecB ng) (regSocpVecD y) := by
      rwa [regSocpPack_eta]
    rw [mem_socpPrimalFeasible_regSocp_iff Φ y hK hρ.le] at hfeas
    have hobj : kernelRobustObjective Φ y K ρ g ≤ a := by
      rw [kernelRobustObjective_eq hnd hρ hK Φ y g]
      linarith [hfeas.1, hfeas.2]
    have hc : ⟪regSocpVecC ng, x⟫_ℝ = a := by
      rw [← regSocpPack_eta x, inner_regSocpVecC]
    rw [hc]
    exact le_trans (sInf_le (s := (fun g ↦ (kernelRobustObjective Φ y K ρ g : EReal)) '' Set.univ)
      ⟨g, Set.mem_univ g, rfl⟩) (EReal.coe_le_coe_iff.mpr hobj)

/-- Strong SOCP duality and dual attainment via `Papers.arxiv_2105_12516.HasSocpPrimalSlater`:
zero duality gap holds unconditionally, and there exists a dual optimal solution `u` satisfying the
simplified dual constraints `u.fst.fst = 1`, `u.snd.fst = 1`,
`Φᵀ u.fst.snd + ρ • (CFC.sqrt K)⁻¹ᵀ u.snd.snd = 0`, `‖u.fst.snd‖ ≤ 1`, and `‖u.snd.snd‖ ≤ 1`. -/
theorem exists_isSocpDualOptimal_regSocp {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ) :
    socpDualOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) (regSocpVecD y) =
      socpPrimalOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) (regSocpVecD y) ∧
      ∃ u : SocpConeSpace nd ng,
        IsSocpDualOptimal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
          (regSocpVecC ng) (regSocpVecD y) u ∧
          (⟪regSocpVecD y, u.fst.snd⟫_ℝ : EReal) =
            socpPrimalOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
              (regSocpVecC ng) (regSocpVecD y) ∧
          u.fst.fst = 1 ∧ u.snd.fst = 1 ∧
          Φᵀ.toEuclideanLin u.fst.snd + ρ • (CFC.sqrt K)⁻¹ᵀ.toEuclideanLin u.snd.snd = 0 ∧
          ‖u.fst.snd‖ ≤ 1 ∧ ‖u.snd.snd‖ ≤ 1 := by
  have hP := hasSocpPrimalSlater_regSocp Φ y K ρ
  have hbdd : ∃ m₀ : ℝ, ∀ x ∈ socpPrimalFeasible (regSocpA Φ) (regSocpB K ρ)
      (regSocpVecA ng) (regSocpVecB ng) (regSocpVecD y), m₀ ≤ ⟪regSocpVecC ng, x⟫_ℝ :=
    ⟨0, socpPrimalFeasible_regSocp_bddBelow Φ y K ρ⟩
  obtain ⟨u, huOpt, huVal⟩ := hP.exists_isSocpDualOptimal_of_bddBelow hbdd
  rw [isSocpDualOptimal_iff] at huOpt
  obtain ⟨hs1, ht1, heq, hz, hw⟩ := (mem_socpDualFeasible_regSocp_iff Φ K ρ u).mp huOpt.1
  exact ⟨hP.socpDualOptVal_eq_socpPrimalOptVal, u,
    (isSocpDualOptimal_iff _ _ _ _ _ _ _).mpr huOpt, huVal, hs1, ht1, heq, hz, hw⟩

/-- Exact characterization of primal SOCP optimality for `regSocpPack g a b` when `0 < nd`,
`K.PosDef`, and `0 < ρ`: `regSocpPack g a b` is primal optimal iff `g` globally minimizes
`kernelRobustObjective Φ y K ρ`, `a = kernelRobustObjective Φ y K ρ g`, and
`b = ρ * kernelVecNorm K⁻¹ g`. -/
theorem isSocpPrimalOptimal_regSocp_iff {nd ng : ℕ} (hnd : 0 < nd)
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {ρ : ℝ} (hρ : 0 < ρ)
    (g : EuclideanSpace ℝ (Fin ng)) (a b : ℝ) :
    IsSocpPrimalOptimal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) (regSocpVecD y) (regSocpPack g a b) ↔
      IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ g ∧
        a = kernelRobustObjective Φ y K ρ g ∧ b = ρ * kernelVecNorm K⁻¹ g := by
  have hfeas_of (g' : EuclideanSpace ℝ (Fin ng)) :
      regSocpPack g' (kernelRobustObjective Φ y K ρ g') (ρ * kernelVecNorm K⁻¹ g') ∈
        socpPrimalFeasible (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
          (regSocpVecD y) := by
    rw [mem_socpPrimalFeasible_regSocp_iff Φ y hK hρ.le]
    exact ⟨le_of_eq (by rw [kernelRobustObjective_eq hnd hρ hK Φ y g']; ring), le_rfl⟩
  rw [isSocpPrimalOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    rw [mem_socpPrimalFeasible_regSocp_iff Φ y hK hρ.le] at hfeas
    have hobj_le : kernelRobustObjective Φ y K ρ g ≤ a := by
      rw [kernelRobustObjective_eq hnd hρ hK Φ y g]
      linarith [hfeas.1, hfeas.2]
    have hle_obj : a ≤ kernelRobustObjective Φ y K ρ g := by
      have hcmp := hmin _ (hfeas_of g)
      rwa [inner_regSocpVecC, inner_regSocpVecC] at hcmp
    have ha_eq : a = kernelRobustObjective Φ y K ρ g := le_antisymm hle_obj hobj_le
    have hb_eq : b = ρ * kernelVecNorm K⁻¹ g := by
      have heq := kernelRobustObjective_eq hnd hρ hK Φ y g
      linarith [hfeas.1, hfeas.2, ha_eq, heq]
    refine ⟨fun g' _ ↦ ?_, ha_eq, hb_eq⟩
    change kernelRobustObjective Φ y K ρ g ≤ kernelRobustObjective Φ y K ρ g'
    have hcmp := hmin _ (hfeas_of g')
    rwa [inner_regSocpVecC, inner_regSocpVecC, ha_eq] at hcmp
  · rintro ⟨hg, rfl, rfl⟩
    refine ⟨hfeas_of g, fun x' hx' ↦ ?_⟩
    rw [← regSocpPack_eta x'] at hx' ⊢
    rw [mem_socpPrimalFeasible_regSocp_iff Φ y hK hρ.le] at hx'
    rw [inner_regSocpVecC, inner_regSocpVecC]
    have hmin_g : kernelRobustObjective Φ y K ρ g ≤
        kernelRobustObjective Φ y K ρ (regSocpHead x') := hg (Set.mem_univ _)
    have heq' := kernelRobustObjective_eq hnd hρ hK Φ y (regSocpHead x')
    linarith [hx'.1, hx'.2, hmin_g, heq']

/-- Strong SOCP duality and primal attainment via `Papers.arxiv_2105_12516.HasSocpDualSlater`:
when `0 < nd`, `K.PosDef`, and `0 < ρ`, zero duality gap holds and there exists a primal optimal
solution `x` attaining both `socpDualOptVal` and the minimum of `kernelRobustObjective Φ y K ρ`,
with epigraph coordinates `a = kernelRobustObjective Φ y K ρ (regSocpHead x)` and
`b = ρ * kernelVecNorm K⁻¹ (regSocpHead x)`. -/
theorem exists_isSocpPrimalOptimal_regSocp {nd ng : ℕ} (hnd : 0 < nd)
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {ρ : ℝ} (hρ : 0 < ρ) :
    socpDualOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) (regSocpVecD y) =
      socpPrimalOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) (regSocpVecD y) ∧
      ∃ x : EuclideanSpace ℝ (Fin (ng + 2)),
        IsSocpPrimalOptimal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
          (regSocpVecC ng) (regSocpVecD y) x ∧
          (⟪regSocpVecC ng, x⟫_ℝ : EReal) =
            socpDualOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
              (regSocpVecC ng) (regSocpVecD y) ∧
          IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ (regSocpHead x) ∧
          x (Fin.natAdd ng 0) = kernelRobustObjective Φ y K ρ (regSocpHead x) ∧
          x (Fin.natAdd ng 1) = ρ * kernelVecNorm K⁻¹ (regSocpHead x) := by
  have hD := hasSocpDualSlater_regSocp Φ K ρ
  have hbdd : ∃ M : ℝ, ∀ u ∈ socpDualFeasible (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng)
      (regSocpVecB ng) (regSocpVecC ng), ⟪regSocpVecD y, u.fst.snd⟫_ℝ ≤ M :=
    ⟨‖y‖, socpDualFeasible_regSocp_bddAbove Φ y K ρ⟩
  obtain ⟨_, _, hgap, x, hxOpt, hxVal⟩ := hD.exists_isSocpPrimalOptimal_of_bddAbove hbdd
  have hxPack : IsSocpPrimalOptimal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
      (regSocpVecC ng) (regSocpVecD y)
      (regSocpPack (regSocpHead x) (x (Fin.natAdd ng 0)) (x (Fin.natAdd ng 1))) := by
    rwa [regSocpPack_eta]
  obtain ⟨hmin, ha, hb⟩ :=
    (isSocpPrimalOptimal_regSocp_iff hnd Φ y hK hρ _ _ _).mp hxPack
  exact ⟨hgap, x, hxOpt, hxVal, hmin, ha, hb⟩

/-- Explicit primal-dual SOCP optimal pair and KKT certificate at `gReg Φ y K lam` when `0 < nd`,
`K.PosDef`, `0 < lam`, and `Φᵀ *ᵥ y.ofLp ≠ 0`: setting `ρ = rhoReg Φ y K lam`,
`x* = regSocpPack g* (kernelRobustObjective Φ y K ρ g*) (ρ * kernelVecNorm K⁻¹ g*)` is primal
optimal and `u* = ((1, ‖r‖⁻¹ • r), (1, -(‖v‖⁻¹ • v)))` (with `r = y - Φ g*` and
`v = (CFC.sqrt K)⁻¹ g*`) is dual optimal with equal objective value
`kernelRobustObjective Φ y K ρ g*`. -/
theorem isSocpPrimalOptimal_regSocp_gReg {nd ng : ℕ} (hnd : 0 < nd)
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hPhiY : Φᵀ *ᵥ y.ofLp ≠ 0) :
    let gStar := gReg Φ y K lam
    let ρ := rhoReg Φ y K lam
    let xStar := regSocpPack gStar (kernelRobustObjective Φ y K ρ gStar)
      (ρ * kernelVecNorm K⁻¹ gStar)
    let r := y - Φ.toEuclideanLin gStar
    let v := (CFC.sqrt K)⁻¹.toEuclideanLin gStar
    let zStar : EuclideanSpace ℝ (Fin nd) := ‖r‖⁻¹ • r
    let wStar : EuclideanSpace ℝ (Fin ng) := -(‖v‖⁻¹ • v)
    let uStar : SocpConeSpace nd ng :=
      WithLp.toLp 2 (WithLp.toLp 2 (1, zStar), WithLp.toLp 2 (1, wStar))
    IsSocpPrimalOptimal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) (regSocpVecD y) xStar ∧
      IsSocpDualOptimal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) (regSocpVecD y) uStar ∧
      socpDualOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
        (regSocpVecC ng) (regSocpVecD y) =
        socpPrimalOptVal (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng) (regSocpVecB ng)
          (regSocpVecC ng) (regSocpVecD y) ∧
      ‖zStar‖ = 1 ∧ ‖wStar‖ = 1 ∧
      ⟪regSocpVecD y, uStar.fst.snd⟫_ℝ = kernelRobustObjective Φ y K ρ gStar ∧
      ⟪regSocpVecC ng, xStar⟫_ℝ = kernelRobustObjective Φ y K ρ gStar := by
  dsimp only
  set gStar := gReg Φ y K lam
  set ρ := rhoReg Φ y K lam
  set xStar := regSocpPack gStar (kernelRobustObjective Φ y K ρ gStar)
    (ρ * kernelVecNorm K⁻¹ gStar)
  set r := y - Φ.toEuclideanLin gStar
  set v := (CFC.sqrt K)⁻¹.toEuclideanLin gStar
  set zStar : EuclideanSpace ℝ (Fin nd) := ‖r‖⁻¹ • r
  set wStar : EuclideanSpace ℝ (Fin ng) := -(‖v‖⁻¹ • v)
  set uStar : SocpConeSpace nd ng :=
    WithLp.toLp 2 (WithLp.toLp 2 (1, zStar), WithLp.toLp 2 (1, wStar))
  obtain ⟨hρ_pos, _, _, hv_norm_eq, hz_norm, hw_norm, hdual_eq, hy_val, hr_inner, hv_inner⟩ :=
    regDualCert_spec hnd Φ y hK hlam hPhiY
  have hx_feas : xStar ∈ socpPrimalFeasible (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng)
      (regSocpVecB ng) (regSocpVecD y) := by
    rw [mem_socpPrimalFeasible_regSocp_iff Φ y hK hρ_pos.le]
    exact ⟨le_of_eq (by rw [kernelRobustObjective_eq hnd hρ_pos hK Φ y gStar]; ring), le_rfl⟩
  have hu_feas : uStar ∈ socpDualFeasible (regSocpA Φ) (regSocpB K ρ) (regSocpVecA ng)
      (regSocpVecB ng) (regSocpVecC ng) := by
    rw [mem_socpDualFeasible_regSocp_iff]
    exact ⟨rfl, rfl, hdual_eq, hz_norm.le, hw_norm.le⟩
  have hslack1 : uStar.fst.fst * ⟪regSocpVecA ng, xStar⟫_ℝ +
      ⟪(regSocpA Φ).toEuclideanLin xStar - regSocpVecD y, uStar.fst.snd⟫_ℝ = 0 := by
    have hfst : uStar.fst.fst = 1 := rfl
    have hsnd : uStar.fst.snd = zStar := rfl
    have hsub : Φ.toEuclideanLin gStar - y = -r := by dsimp only [r]; abel
    rw [hfst, hsnd, one_mul, regSocpA_toEuclideanLin, regSocpVecD_def, inner_regSocpVecA,
      kernelRobustObjective_eq hnd hρ_pos hK Φ y gStar, hsub, norm_neg, inner_neg_left, hr_inner]
    ring
  have hslack2 : uStar.snd.fst * ⟪regSocpVecB ng, xStar⟫_ℝ +
      ⟪(regSocpB K ρ).toEuclideanLin xStar, uStar.snd.snd⟫_ℝ = 0 := by
    have hfst : uStar.snd.fst = 1 := rfl
    have hsnd : uStar.snd.snd = wStar := rfl
    rw [hfst, hsnd, one_mul, regSocpB_toEuclideanLin, inner_regSocpVecB,
      map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, inner_smul_left]
    change ρ * kernelVecNorm K⁻¹ gStar + ρ * ⟪v, wStar⟫_ℝ = 0
    rw [← hv_norm_eq, hv_inner]
    ring
  obtain ⟨hxOpt, huOpt, hgap⟩ :=
    socp_kkt_split_iff.mpr ⟨hx_feas, hu_feas, hslack1, hslack2⟩
  refine ⟨hxOpt, huOpt, hgap, hz_norm, hw_norm, ?_, inner_regSocpVecC gStar _ _⟩
  exact hy_val

end SocpReformulation

/-! ### Erratum Counterexamples and `Fin 2` Non-Vacuity Witness -/

section CounterexamplesAndWitness

private lemma kernelRobustObjective_fin_one {Φ : Matrix (Fin 1) (Fin 1) ℝ} (hΦ : Φ = 1)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y = WithLp.toLp 2 ![1])
    {K : Matrix (Fin 1) (Fin 1) ℝ} (hK1 : K = 1) {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    kernelRobustObjective Φ y K ρ (WithLp.toLp 2 ![c]) = |c - 1| + ρ * |c| := by
  subst hΦ hy hK1
  rw [kernelRobustObjective_eq zero_lt_one hρ Matrix.PosDef.one]
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (WithLp.toLp 2 ![c]) -
      WithLp.toLp 2 ![1]‖ = |c - 1| := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have hnorm2 : kernelVecNorm (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ (WithLp.toLp 2 ![c]) = |c| := by
    rw [inv_one, kernelVecNorm_one, PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  rw [hnorm1, hnorm2]

/-- Counterexample showing non-uniqueness of robust minimizers and non-existence of a radius
selecting `gReg` uniquely: on `nd = 1, ng = 1, Φ = 1, y = ![1], K = 1, lam = 1`, `gReg = ![1 / 2]`,
at `ρ = 1` the vectors `0`, `![1 / 2]`, and `![1]` are all global minimizers of
`kernelRobustObjective Φ y K 1`, and for every `ρ > 0` with `ρ ≠ 1`, `gReg` is not a global
minimizer of `kernelRobustObjective Φ y K ρ`. -/
theorem erratum_thm1_nonunique_counterexample :
    let Φ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : ℝ := 1
    K.PosDef ∧ 0 < lam ∧ gReg Φ y K lam = WithLp.toLp 2 ![1 / 2] ∧
      IsMinOn (kernelRobustObjective Φ y K 1) Set.univ (0 : EuclideanSpace ℝ (Fin 1)) ∧
      IsMinOn (kernelRobustObjective Φ y K 1) Set.univ (WithLp.toLp 2 ![1 / 2]) ∧
      IsMinOn (kernelRobustObjective Φ y K 1) Set.univ (WithLp.toLp 2 ![1]) ∧
      (∀ ρ > 0, ρ ≠ 1 → ¬ IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ (gReg Φ y K lam)) ∧
      ¬ ∃ ρ > 0, IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ (gReg Φ y K lam) ∧
        ∀ g, IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ g → g = gReg Φ y K lam := by
  dsimp only
  set Φ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set K : Matrix (Fin 1) (Fin 1) ℝ := 1
  set lam : ℝ := 1
  have hK : K.PosDef := Matrix.PosDef.one
  have hlam : (0 : ℝ) < lam := zero_lt_one
  have hmat : Φᵀ * Φ + lam • K⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [Φ, K, lam, two_smul]
  have hinv_mat : (Φᵀ * Φ + lam • K⁻¹)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hmat]
    refine Matrix.inv_eq_right_inv ?_
    simp [smul_smul]
  have hgReg : gReg Φ y K lam = WithLp.toLp 2 ![1 / 2] := by
    rw [gReg_def]
    apply WithLp.ofLp_injective 2
    change (Φᵀ * Φ + lam • K⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ y.ofLp) = ![1 / 2]
    rw [hinv_mat, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; fin_cases i
    simp [Φ, y]
  have heval : ∀ (ρ : ℝ), 0 < ρ → ∀ g : EuclideanSpace ℝ (Fin 1),
      kernelRobustObjective Φ y K ρ g = |g 0 - 1| + ρ * |g 0| := by
    intro ρ hρ g
    have hg_eq : g = WithLp.toLp 2 ![g 0] := by
      ext i; fin_cases i; rfl
    conv_lhs => rw [hg_eq]
    exact kernelRobustObjective_fin_one rfl rfl rfl hρ (g 0)
  have hmin_ge_one : ∀ g : EuclideanSpace ℝ (Fin 1), 1 ≤ kernelRobustObjective Φ y K 1 g := by
    intro g
    rw [heval 1 zero_lt_one g, one_mul]
    have htri : |(1 : ℝ)| ≤ |1 - g 0| + |g 0| := by
      calc |(1 : ℝ)| = |(1 - g 0) + g 0| := by congr 1; ring
        _ ≤ |1 - g 0| + |g 0| := abs_add_le _ _
    rw [abs_one, abs_sub_comm 1 (g 0)] at htri
    exact htri
  have hmin0 : IsMinOn (kernelRobustObjective Φ y K 1) Set.univ (0 : EuclideanSpace ℝ (Fin 1)) := by
    intro g _
    change kernelRobustObjective Φ y K 1 0 ≤ kernelRobustObjective Φ y K 1 g
    rw [heval 1 zero_lt_one 0]
    simpa only [PiLp.zero_apply, zero_sub, abs_neg, abs_zero, mul_zero, add_zero, abs_one] using
      hmin_ge_one g
  have hmin_half : IsMinOn (kernelRobustObjective Φ y K 1) Set.univ (WithLp.toLp 2 ![1 / 2]) := by
    intro g _
    change kernelRobustObjective Φ y K 1 (WithLp.toLp 2 ![1 / 2]) ≤ kernelRobustObjective Φ y K 1 g
    rw [heval 1 zero_lt_one (WithLp.toLp 2 ![1 / 2])]
    have h1 : |((WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1)) 0) - 1| +
        1 * |(WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      simp only [Matrix.cons_val_fin_one]
      norm_num
    rw [h1]
    exact hmin_ge_one g
  have hmin1 : IsMinOn (kernelRobustObjective Φ y K 1) Set.univ (WithLp.toLp 2 ![1]) := by
    intro g _
    change kernelRobustObjective Φ y K 1 (WithLp.toLp 2 ![1]) ≤ kernelRobustObjective Φ y K 1 g
    rw [heval 1 zero_lt_one (WithLp.toLp 2 ![1])]
    have h1 : |((WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0) - 1| +
        1 * |(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      simp only [Matrix.cons_val_fin_one]
      norm_num
    rw [h1]
    exact hmin_ge_one g
  have hnot_other : ∀ ρ > 0, ρ ≠ 1 →
      ¬ IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ (gReg Φ y K lam) := by
    intro ρ hρ hne hmin
    rw [hgReg] at hmin
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : kernelRobustObjective Φ y K ρ (WithLp.toLp 2 ![1 / 2]) ≤
          kernelRobustObjective Φ y K ρ (WithLp.toLp 2 ![1]) := hmin (Set.mem_univ _)
      rw [heval ρ hρ (WithLp.toLp 2 ![1 / 2]), heval ρ hρ (WithLp.toLp 2 ![1])] at hle
      simp only [Matrix.cons_val_fin_one] at hle
      have hval1 : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
      have hval2 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have hval3 : |(1 : ℝ) - 1| = 0 := by norm_num
      have hval4 : |(1 : ℝ)| = 1 := abs_one
      rw [hval1, hval2, hval3, hval4] at hle
      linarith
    · have hle : kernelRobustObjective Φ y K ρ (WithLp.toLp 2 ![1 / 2]) ≤
          kernelRobustObjective Φ y K ρ (0 : EuclideanSpace ℝ (Fin 1)) := hmin (Set.mem_univ _)
      rw [heval ρ hρ (WithLp.toLp 2 ![1 / 2]), heval ρ hρ 0] at hle
      simp only [Matrix.cons_val_fin_one, PiLp.zero_apply, zero_sub, abs_neg,
        abs_one, abs_zero, mul_zero, add_zero] at hle
      have hval1 : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
      have hval2 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [hval1, hval2] at hle
      linarith
  have hnot_uniq : ¬ ∃ ρ > 0, IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ (gReg Φ y K lam) ∧
      ∀ g, IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ g → g = gReg Φ y K lam := by
    rintro ⟨ρ, hρ, hmin, huniq⟩
    have hρ1 : ρ = 1 := by
      by_contra hne
      exact hnot_other ρ hρ hne hmin
    subst hρ1
    have h0eq : (0 : EuclideanSpace ℝ (Fin 1)) = gReg Φ y K lam := huniq 0 hmin0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0eq
    rw [hgReg] at h0
    simp only [PiLp.zero_apply, Matrix.cons_val_fin_one] at h0
    norm_num at h0
  exact ⟨hK, hlam, hgReg, hmin0, hmin_half, hmin1, hnot_other, hnot_uniq⟩

/-- Counterexample showing the degenerate case of the explicit radius formula
`Papers.arxiv_2105_12516.rhoReg` without `0 / 0` division: when `nd = 2, ng = 1`,
`Φ = Matrix.of ![![1], ![0]]`, `y = WithLp.toLp 2 ![0, 1]`, `K = 1`, `lam = 1`, we have
`Φᵀ *ᵥ y.ofLp = 0`, `gReg Φ y K lam = 0`, `‖Φ.toEuclideanLin (gReg Φ y K lam) - y‖ = 1 ≠ 0`, and
`rhoReg Φ y K lam = 0`, whereas every `ρ > 0` yields
`IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ (gReg Φ y K lam)`. -/
theorem erratum_remark1_zero_gReg :
    let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : ℝ := 1
    K.PosDef ∧ 0 < lam ∧ Φᵀ *ᵥ y.ofLp = 0 ∧ gReg Φ y K lam = 0 ∧
      ‖Φ.toEuclideanLin (gReg Φ y K lam) - y‖ = 1 ∧
      ‖Φ.toEuclideanLin (gReg Φ y K lam) - y‖ ≠ 0 ∧
      rhoReg Φ y K lam = 0 ∧
      ∀ ρ > 0, IsMinOn (kernelRobustObjective Φ y K ρ) Set.univ (gReg Φ y K lam) := by
  dsimp only
  set Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set K : Matrix (Fin 1) (Fin 1) ℝ := 1
  set lam : ℝ := 1
  have hK : K.PosDef := Matrix.PosDef.one
  have hlam : (0 : ℝ) < lam := zero_lt_one
  have hPhiY : Φᵀ *ᵥ y.ofLp = 0 := by
    ext i
    fin_cases i
    simp [Φ, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hgReg0 : gReg Φ y K lam = 0 := by
    by_contra hne
    exact ((phi_transpose_mulVec_ne_zero_iff_gReg_ne_zero Φ y hK hlam).mpr hne) hPhiY
  have hnorm1 : ‖Φ.toEuclideanLin (gReg Φ y K lam) - y‖ = 1 := by
    rw [hgReg0, map_zero, zero_sub, norm_neg,
      ← sq_eq_sq₀ (norm_nonneg y) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [y]
  have hnorm_ne : ‖Φ.toEuclideanLin (gReg Φ y K lam) - y‖ ≠ 0 := by
    rw [hnorm1]
    exact one_ne_zero
  have hrho0 : rhoReg Φ y K lam = 0 := by
    rw [rhoReg_def, hgReg0, kernelVecNorm_zero, mul_zero, zero_div]
  exact ⟨hK, hlam, hPhiY, hgReg0, hnorm1, hnorm_ne, hrho0,
    isMinOn_kernelRobustObjective_of_eq_zero zero_lt_two Φ y hK hlam hPhiY⟩

/-- Concrete `2 × 2` non-vacuity witness for the robust-regularized equivalence using the
non-diagonal kernel `witnessKernelFinTwo`, `Φ = Matrix.of ![![1, 0], ![1, 1]]`,
`y = WithLp.toLp 2 ![2, 1]`, and `lam = 1`: `Φᵀ *ᵥ y.ofLp ≠ 0`, `0 < rhoReg Φ y K lam`, and
`gReg Φ y K lam` globally minimizes `kernelRobustObjective Φ y K (rhoReg Φ y K lam)`. -/
theorem thm_RegLS_is_KRLS_witness_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := witnessKernelFinTwo
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let lam : ℝ := 1
    K.PosDef ∧ 0 < lam ∧ Φᵀ *ᵥ y.ofLp ≠ 0 ∧ 0 < rhoReg Φ y K lam ∧
      IsMinOn (kernelRobustObjective Φ y K (rhoReg Φ y K lam)) Set.univ (gReg Φ y K lam) := by
  dsimp only
  set K : Matrix (Fin 2) (Fin 2) ℝ := witnessKernelFinTwo
  set Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  set lam : ℝ := 1
  have hK : K.PosDef := witnessKernelFinTwo_posDef
  have hlam : (0 : ℝ) < lam := zero_lt_one
  have hPhiY : Φᵀ *ᵥ y.ofLp ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero 0
    simp only [Φ, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨hK, hlam, hPhiY, rhoReg_pos Φ y hK hlam hPhiY,
    isMinOn_kernelRobustObjective_rhoReg zero_lt_two Φ y hK hlam hPhiY⟩

end CounterexamplesAndWitness

end

end Papers.arxiv_2105_12516

end
