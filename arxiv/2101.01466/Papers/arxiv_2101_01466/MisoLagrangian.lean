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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2101_01466.MisoKld

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# MISO Rank-One Watermark Parameterization and Optimal CUSUM Lagrangian

Lean 4 formalization of the rank-one physical watermark parameterization
$\Sigma_e = \lambda_e v_e v_e^\top = v_\lambda v_\lambda^\top$, the quadratic KLD reduction for the
optimal MISO CUSUM detector, and the exact first- and second-order Fréchet calculus and KKT global
optimality sufficiency for the optimal CUSUM Lagrangian from `arXiv:2101.01466v1` (Subsection IV-C
and Appendix H), proved under standard Lean axioms.

## Main declarations

- **Rank-One Watermark Parameterization & Quadratic Reduction**: `vecMulVec_sqrt_smul`,
  `isSymm_vecMulVec`, `posSemidef_vecMulVec`, `posSemidef_smul_vecMulVec`,
  `deltaLQG_smul_vecMulVec`, `trace_mul_vecMulVec`, `direct_watermark_vecMulVec_apply`,
  `isSymm_misoStateCovEUnit`, `isSymm_misoWatermarkCoreMev`, `isSymm_misoWatermarkGainMe`,
  `misoAttackInnovVar_vecMulVec`, `misoOptKld_vecMulVec`, `misoOptKld_vecMulVec_le_iff`,
  `misoOptKld_vecMulVec_lt_iff`.
- **Optimal CUSUM Lagrangian, Calculus & KKT Global Sufficiency**: `hasFDerivAt_dotProduct_mulVec`,
  `isSymm_hasFDerivAt_dotProduct_mulVec`, `optWatermarkLagrangian`, `optLagrangianMatrix`,
  `isSymm_optLagrangianMatrix`, `hasFDerivAt_optWatermarkLagrangian`,
  `fderiv_optWatermarkLagrangian_apply`, `hasDerivAt_optWatermarkLagrangian_dir`,
  `hasDerivAt_optWatermarkLagrangian_coord`, `hasDerivAt_optWatermarkLagrangian_mu`,
  `hasFDerivAt_optLagrangianGrad`, `hasFDerivAt_optLagrangianGrad_transpose`,
  `optWatermarkLagrangian_global_max_of_kkt`, `misoOptKld_vecMulVec_global_max_of_kkt`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{eqn:sigma_e_rank_1}`, `\label{eqn:sigma_e_rank_1_2nd}`, `\label{eqn:cost_fun_v}`,
  `\label{eqn:const_fun_v}`, `\label{eqn:H_KLD_apn}`, `\label{eqn:Le}`: `vecMulVec_sqrt_smul`,
  `posSemidef_vecMulVec`, `deltaLQG_smul_vecMulVec`, `trace_mul_vecMulVec`,
  `direct_watermark_vecMulVec_apply`, `misoAttackInnovVar_vecMulVec`,
  `misoOptKld_vecMulVec_le_iff`.
- `\label{apdx:opt_algo}`, `\label{enq:L_v_opt}`: `optWatermarkLagrangian`, `optLagrangianMatrix`,
  `hasFDerivAt_optWatermarkLagrangian`, `hasDerivAt_optWatermarkLagrangian_mu`,
  `hasFDerivAt_optLagrangianGrad_transpose`, `optWatermarkLagrangian_global_max_of_kkt`,
  `misoOptKld_vecMulVec_global_max_of_kkt`.

## Formalization notes

None.
-/

public section

open Filter ProbabilityTheory Set
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

section PrivateHelpers

private lemma trace_direct_watermark_eq {nx np : Type*} [Fintype nx] [Fintype np]
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (Se : Matrix np np ℝ) :
    ((Bᵀ * Cᵀ * C * B) * Se).trace = (C * B * Se * Bᵀ * Cᵀ) 0 0 := by
  have htr : (C * B * Se * Bᵀ * Cᵀ).trace = (C * B * Se * Bᵀ * Cᵀ) 0 0 := by simp [Matrix.trace]
  have h1 : (Bᵀ * Cᵀ * C * B) * Se = (C * B)ᵀ * ((C * B) * Se) := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have h2 : C * B * Se * Bᵀ * Cᵀ = ((C * B) * Se) * (C * B)ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [← htr, h1, h2, Matrix.trace_mul_comm]

private lemma hasDerivAt_line_zero {np : Type*} [Finite np] (v u : np → ℝ) :
    HasDerivAt (fun t : ℝ ↦ v + t • u) u (0 : ℝ) := by
  cases nonempty_fintype np
  simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v

end PrivateHelpers

/-! ### 1. Rank-One Watermark Parameterization and Quadratic KLD Reduction -/

section RankOneParameterization

/-- Reparameterization identity $(\sqrt{\lambda_e}\, v_e)(\sqrt{\lambda_e}\, v_e)^\top =
\lambda_e v_e v_e^\top$ for $\lambda_e \ge 0$. -/
theorem vecMulVec_sqrt_smul {np : Type*} {lam : ℝ} (hlam : 0 ≤ lam) (ve : np → ℝ) :
    Matrix.vecMulVec (√lam • ve) (√lam • ve) = lam • Matrix.vecMulVec ve ve := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  calc (√lam * ve i) * (√lam * ve j) = (√lam * √lam) * (ve i * ve j) := by ring
    _ = lam * (ve i * ve j) := by rw [Real.mul_self_sqrt hlam]

/-- Symmetry of a symmetric rank-one outer product $v v^\top$. -/
theorem isSymm_vecMulVec {np : Type*} (v : np → ℝ) : (Matrix.vecMulVec v v).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Positive semidefiniteness of a symmetric rank-one outer product $v v^\top$. -/
theorem posSemidef_vecMulVec {np : Type*} [Finite np] (v : np → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  cases nonempty_fintype np
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vecMulVec v)) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hquad ▸ sq_nonneg (x ⬝ᵥ v)

/-- Positive semidefiniteness of $\lambda_e v_e v_e^\top$ for $\lambda_e \ge 0$. -/
theorem posSemidef_smul_vecMulVec {np : Type*} [Finite np] {lam : ℝ} (hlam : 0 ≤ lam)
    (ve : np → ℝ) : (lam • Matrix.vecMulVec ve ve).PosSemidef :=
  (posSemidef_vecMulVec ve).smul hlam

/-- Trace of $M (v v^\top)$ equals the quadratic form $v^\top M v$. -/
theorem trace_mul_vecMulVec {np : Type*} [Fintype np] (M : Matrix np np ℝ) (v : np → ℝ) :
    (M * Matrix.vecMulVec v v).trace = v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Scalar direct-feedthrough variance $(C B (v v^\top) B^\top C^\top)_{0,0}$ equals
$v^\top (B^\top C^\top C B) v$. -/
theorem direct_watermark_vecMulVec_apply {nx np : Type*} [Fintype nx] [Fintype np]
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (v : np → ℝ) :
    (C * B * Matrix.vecMulVec v v * Bᵀ * Cᵀ) 0 0 = v ⬝ᵥ ((Bᵀ * Cᵀ * C * B) *ᵥ v) := by
  rw [← trace_direct_watermark_eq, trace_mul_vecMulVec]

section MisoRankOne
variable {nx np : Type*} [Fintype nx] [DecidableEq nx] [Fintype np]

/-- Rank-one LQG control cost increase under $\Sigma_e = \lambda_e v_e v_e^\top =
v_\lambda v_\lambda^\top$ with $v_\lambda = \sqrt{\lambda_e}\, v_e$ ($\lambda_e \ge 0$). -/
theorem deltaLQG_smul_vecMulVec (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (ve : np → ℝ) :
    deltaLQG A B L W U (lam • Matrix.vecMulVec ve ve) =
      (√lam • ve) ⬝ᵥ (lqgWatermarkWeight A B L W U *ᵥ (√lam • ve)) := by
  rw [← vecMulVec_sqrt_smul hlam ve, deltaLQG_vecMulVec]

/-- Symmetry of `misoStateCovEUnit` under Schur stability of `calA`. -/
theorem isSymm_misoStateCovEUnit {calA : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (L : Matrix np nx ℝ) :
    (misoStateCovEUnit calA A B C L).IsSymm :=
  (posSemidef_misoStateCovEUnit hcalA A B C L).isHermitian.isSymm

/-- Symmetry of `misoWatermarkCoreMev` ($M_{ev}$) when $\mathcal{A}$ is Schur stable. -/
theorem isSymm_misoWatermarkCoreMev
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) :
    (misoWatermarkCoreMev A B C K L).IsSymm :=
  (posSemidef_misoWatermarkCoreMev hcalA).isHermitian.isSymm

/-- Symmetry of `misoWatermarkGainMe` ($M_e = H_{\mathrm{KLD}}$) when $\mathcal{A}$ is Schur
stable. -/
theorem isSymm_misoWatermarkGainMe
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) :
    (misoWatermarkGainMe A B C K L).IsSymm :=
  (posSemidef_misoWatermarkGainMe hcalA).isHermitian.isSymm

/-- Post-attack innovation variance for a rank-one watermark covariance $\Sigma_e = v v^\top$:
$\sigma_{\widetilde{\gamma}}^2 = M_z \sigma_z^2 + v^\top M_e v$. -/
theorem misoAttackInnovVar_vecMulVec (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (ρ σz_sq : ℝ) (v : np → ℝ) :
    misoAttackInnovVar A B C K L ρ σz_sq (Matrix.vecMulVec v v) =
      misoAttackGainMz A B C K L ρ * σz_sq + v ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v) := by
  rw [misoAttackInnovVar_def, trace_mul_vecMulVec]

/-- Closed-form optimal MISO CUSUM expected KLD on a rank-one watermark $\Sigma_e = v v^\top$. -/
theorem misoOptKld_vecMulVec (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (v : np → ℝ) :
    misoOptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v v) =
      2⁻¹ * ((misoAttackGainMz A B C K L ρ * σz_sq +
          v ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v)) / misoNormalInnovVar C R P - 1 -
        Real.log ((1 - ρ ^ 2) * σz_sq / misoNormalInnovVar C R P)) := by
  rw [misoOptKld_def, misoAttackInnovVar_vecMulVec]

/-- **Order equivalence of optimal MISO CUSUM KLD maximization and $v^\top H_{\mathrm{KLD}} v$**:
for $\sigma_\gamma^2 > 0$, `misoOptKld` at $\Sigma_e = v_1 v_1^\top$ is at most `misoOptKld` at
$\Sigma_e = v_2 v_2^\top$ if and only if $v_1^\top M_e v_1 \le v_2^\top M_e v_2$. -/
theorem misoOptKld_vecMulVec_le_iff
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} (ρ σz_sq : ℝ) (hSγ : 0 < misoNormalInnovVar C R P) (v₁ v₂ : np → ℝ) :
    misoOptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v₁ v₁) ≤
        misoOptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v₂ v₂) ↔
      v₁ ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v₁) ≤
        v₂ ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v₂) := by
  rw [misoOptKld_vecMulVec, misoOptKld_vecMulVec]
  constructor <;> intro h
  · have hdiv : (misoAttackGainMz A B C K L ρ * σz_sq +
        v₁ ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v₁)) / misoNormalInnovVar C R P ≤
      (misoAttackGainMz A B C K L ρ * σz_sq +
        v₂ ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v₂)) / misoNormalInnovVar C R P := by linarith
    linarith [(div_le_div_iff_of_pos_right hSγ).mp hdiv]
  · have hdiv := (div_le_div_iff_of_pos_right hSγ).mpr
      (show misoAttackGainMz A B C K L ρ * σz_sq + v₁ ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v₁) ≤
        misoAttackGainMz A B C K L ρ * σz_sq + v₂ ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v₂) by
          linarith)
    linarith

/-- Strict order equivalence between `misoOptKld` on rank-one watermarks and the quadratic form
$v^\top H_{\mathrm{KLD}} v$ when $\sigma_\gamma^2 > 0$. -/
theorem misoOptKld_vecMulVec_lt_iff
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} (ρ σz_sq : ℝ) (hSγ : 0 < misoNormalInnovVar C R P) (v₁ v₂ : np → ℝ) :
    misoOptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v₁ v₁) <
        misoOptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v₂ v₂) ↔
      v₁ ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v₁) <
        v₂ ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v₂) := by
  rw [lt_iff_not_ge, lt_iff_not_ge, misoOptKld_vecMulVec_le_iff ρ σz_sq hSγ]

end MisoRankOne
end RankOneParameterization

/-! ### 2. Optimal CUSUM Lagrangian, Fréchet Derivatives, Hessian, and KKT Sufficiency -/

section OptimalCusumLagrangian

section MatrixCoeff
variable {np : Type*}

/-- Optimal CUSUM Lagrangian coefficient matrix $C_c = -2 H_{\mathrm{KLD}} + 2 \mu H$. -/
def optLagrangianMatrix (Hkld H : Matrix np np ℝ) (μ : ℝ) : Matrix np np ℝ :=
  (-2 : ℝ) • Hkld + (2 * μ) • H

/-- Definitional unfolding of `optLagrangianMatrix`. -/
theorem optLagrangianMatrix_def (Hkld H : Matrix np np ℝ) (μ : ℝ) :
    optLagrangianMatrix Hkld H μ = (-2 : ℝ) • Hkld + (2 * μ) • H := by rfl

@[simp, grind =] lemma optLagrangianMatrix_apply (Hkld H : Matrix np np ℝ) (μ : ℝ) (i j : np) :
    optLagrangianMatrix Hkld H μ i j = -2 * Hkld i j + 2 * μ * H i j := by
  simp [optLagrangianMatrix_def]

/-- Symmetry of `optLagrangianMatrix Hkld H μ` when `Hkld` and `H` are symmetric. -/
theorem isSymm_optLagrangianMatrix {Hkld H : Matrix np np ℝ} (hHkld : Hkld.IsSymm)
    (hH : H.IsSymm) (μ : ℝ) : (optLagrangianMatrix Hkld H μ).IsSymm := by
  rw [optLagrangianMatrix_def]; exact (hHkld.smul (-2 : ℝ)).add (hH.smul (2 * μ))

end MatrixCoeff

section FintypeInput
variable {np : Type*} [Fintype np]

/-- Fréchet derivative of the general quadratic form $v' \mapsto v'^\top M v'$ at $v$, given by
the continuous linear functional $u \mapsto ((M + M^\top) v)^\top u$. -/
theorem hasFDerivAt_dotProduct_mulVec (M : Matrix np np ℝ) (v : np → ℝ) :
    HasFDerivAt (fun v' : np → ℝ ↦ v' ⬝ᵥ (M *ᵥ v'))
      ((dotProductBilin ℝ ℝ ((M + Mᵀ) *ᵥ v)).toContinuousLinearMap) v := by
  have hfun : (fun v' : np → ℝ ↦ v' ⬝ᵥ (M *ᵥ v')) =
      fun v' : np → ℝ ↦ ∑ i : np, ∑ j : np, M i j * (v' i * v' j) := by
    ext v'
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  let proj : np → (np → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : np ↦ ℝ) k
  have hsum : HasFDerivAt (fun v' : np → ℝ ↦ ∑ i : np, ∑ j : np, M i j * (v' i * v' j))
      (∑ i : np, ∑ j : np, M i j • (v i • proj j + v j • proj i)) v := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hi : HasFDerivAt (fun v' : np → ℝ ↦ v' i) (proj i) v := (proj i).hasFDerivAt
    have hj : HasFDerivAt (fun v' : np → ℝ ↦ v' j) (proj j) v := (proj j).hasFDerivAt
    have hij : HasFDerivAt (fun v' : np → ℝ ↦ v' i * v' j) (v i • proj j + v j • proj i) v := by
      simpa [add_comm] using hi.fun_mul hj
    exact hij.const_mul (M i j)
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [proj, sum_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, dotProduct, Matrix.mulVec,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, add_comm]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Fréchet derivative of $v' \mapsto v'^\top M v'$ for symmetric $M$:
$u \mapsto (2 M v)^\top u$. -/
theorem isSymm_hasFDerivAt_dotProduct_mulVec {M : Matrix np np ℝ} (hM : M.IsSymm) (v : np → ℝ) :
    HasFDerivAt (fun v' : np → ℝ ↦ v' ⬝ᵥ (M *ᵥ v'))
      ((dotProductBilin ℝ ℝ ((2 : ℝ) • (M *ᵥ v))).toContinuousLinearMap) v := by
  refine (hasFDerivAt_dotProduct_mulVec M v).congr_fderiv ?_
  congr 2; rw [hM.eq, ← two_smul ℝ M, Matrix.smul_mulVec]

/-- Optimal CUSUM rank-one watermark Lagrangian
$L(v_\lambda, \mu) = -v_\lambda^\top H_{\mathrm{KLD}} v_\lambda + \mu (v_\lambda^\top H v_\lambda -
J)$. -/
def optWatermarkLagrangian (Hkld H : Matrix np np ℝ) (J : ℝ) (v : np → ℝ) (μ : ℝ) : ℝ :=
  -(v ⬝ᵥ (Hkld *ᵥ v)) + μ * (v ⬝ᵥ (H *ᵥ v) - J)

/-- Definitional unfolding of `optWatermarkLagrangian`. -/
theorem optWatermarkLagrangian_def (Hkld H : Matrix np np ℝ) (J : ℝ) (v : np → ℝ) (μ : ℝ) :
    optWatermarkLagrangian Hkld H J v μ = -(v ⬝ᵥ (Hkld *ᵥ v)) + μ * (v ⬝ᵥ (H *ᵥ v) - J) := by rfl

@[simp, grind =] lemma optWatermarkLagrangian_zero_left (Hkld H : Matrix np np ℝ) (J μ : ℝ) :
    optWatermarkLagrangian Hkld H J 0 μ = -(μ * J) := by simp [optWatermarkLagrangian_def]

@[simp, grind =] lemma optWatermarkLagrangian_zero_right (Hkld H : Matrix np np ℝ) (J : ℝ)
    (v : np → ℝ) : optWatermarkLagrangian Hkld H J v 0 = -(v ⬝ᵥ (Hkld *ᵥ v)) := by
  simp [optWatermarkLagrangian_def]

/-- Action of `optLagrangianMatrix` on a vector `v`. -/
theorem optLagrangianMatrix_mulVec (Hkld H : Matrix np np ℝ) (μ : ℝ) (v : np → ℝ) :
    optLagrangianMatrix Hkld H μ *ᵥ v = (-2 : ℝ) • (Hkld *ᵥ v) + (2 * μ) • (H *ᵥ v) := by
  rw [optLagrangianMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]

/-- **Fréchet derivative of `optWatermarkLagrangian` with respect to $v_\lambda$**: for symmetric
`Hkld` and `H`, the gradient vector is `optLagrangianMatrix Hkld H μ *ᵥ v`. -/
theorem hasFDerivAt_optWatermarkLagrangian {Hkld H : Matrix np np ℝ}
    (hHkld : Hkld.IsSymm) (hH : H.IsSymm) (J : ℝ) (v : np → ℝ) (μ : ℝ) :
    HasFDerivAt (fun v' : np → ℝ ↦ optWatermarkLagrangian Hkld H J v' μ)
      ((dotProductBilin ℝ ℝ (optLagrangianMatrix Hkld H μ *ᵥ v)).toContinuousLinearMap) v := by
  have h1 := (isSymm_hasFDerivAt_dotProduct_mulVec hHkld v).neg
  have h2 := ((isSymm_hasFDerivAt_dotProduct_mulVec hH v).sub_const J).const_mul μ
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [add_apply, neg_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
    dotProductBilin_apply_apply, optLagrangianMatrix_mulVec, add_dotProduct, smul_dotProduct,
    smul_eq_mul]
  ring

/-- Evaluation of `fderiv` of `optWatermarkLagrangian` at direction `u`. -/
theorem fderiv_optWatermarkLagrangian_apply {Hkld H : Matrix np np ℝ}
    (hHkld : Hkld.IsSymm) (hH : H.IsSymm) (J : ℝ) (v : np → ℝ) (μ : ℝ) (u : np → ℝ) :
    fderiv ℝ (fun v' : np → ℝ ↦ optWatermarkLagrangian Hkld H J v' μ) v u =
      (optLagrangianMatrix Hkld H μ *ᵥ v) ⬝ᵥ u := by
  rw [(hasFDerivAt_optWatermarkLagrangian hHkld hH J v μ).fderiv]; rfl

/-- Directional derivative of `optWatermarkLagrangian` along `t ↦ v + t • u` at `0`. -/
theorem hasDerivAt_optWatermarkLagrangian_dir {Hkld H : Matrix np np ℝ}
    (hHkld : Hkld.IsSymm) (hH : H.IsSymm) (J : ℝ) (v : np → ℝ) (μ : ℝ) (u : np → ℝ) :
    HasDerivAt (fun t : ℝ ↦ optWatermarkLagrangian Hkld H J (v + t • u) μ)
      ((optLagrangianMatrix Hkld H μ *ᵥ v) ⬝ᵥ u) 0 := by
  have hv0 : v + (0 : ℝ) • u = v := by simp
  have hf : HasFDerivAt (fun v' : np → ℝ ↦ optWatermarkLagrangian Hkld H J v' μ)
      ((dotProductBilin ℝ ℝ (optLagrangianMatrix Hkld H μ *ᵥ v)).toContinuousLinearMap)
      (v + (0 : ℝ) • u) := by
    rw [hv0]; exact hasFDerivAt_optWatermarkLagrangian hHkld hH J v μ
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    dotProductBilin_apply_apply] using hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_zero v u)

/-- Coordinate partial derivative of `optWatermarkLagrangian` along the `j`-th standard basis
vector `Pi.single j 1`. -/
theorem hasDerivAt_optWatermarkLagrangian_coord [DecidableEq np] {Hkld H : Matrix np np ℝ}
    (hHkld : Hkld.IsSymm) (hH : H.IsSymm) (J : ℝ) (v : np → ℝ) (μ : ℝ) (j : np) :
    HasDerivAt (fun t : ℝ ↦ optWatermarkLagrangian Hkld H J (v + t • Pi.single j 1) μ)
      ((optLagrangianMatrix Hkld H μ *ᵥ v) j) 0 := by
  simpa [dotProduct_single, mul_one] using
    hasDerivAt_optWatermarkLagrangian_dir hHkld hH J v μ (Pi.single j 1)

/-- Partial derivative of `optWatermarkLagrangian` with respect to the multiplier $\mu$. -/
theorem hasDerivAt_optWatermarkLagrangian_mu (Hkld H : Matrix np np ℝ) (J : ℝ)
    (v : np → ℝ) (μ : ℝ) :
    HasDerivAt (fun μ' : ℝ ↦ optWatermarkLagrangian Hkld H J v μ')
      (v ⬝ᵥ (H *ᵥ v) - J) μ := by
  simp_rw [optWatermarkLagrangian_def]
  simpa [one_mul] using
    ((hasDerivAt_id μ).mul_const (v ⬝ᵥ (H *ᵥ v) - J)).const_add (-(v ⬝ᵥ (Hkld *ᵥ v)))

/-- Fréchet derivative of the optimal Lagrangian gradient map $v' \mapsto C_c v'$ at $v$. -/
theorem hasFDerivAt_optLagrangianGrad (Hkld H : Matrix np np ℝ) (μ : ℝ) (v : np → ℝ) :
    HasFDerivAt (fun v' : np → ℝ ↦ optLagrangianMatrix Hkld H μ *ᵥ v')
      (optLagrangianMatrix Hkld H μ).mulVecLin.toContinuousLinearMap v :=
  (optLagrangianMatrix Hkld H μ).mulVecLin.toContinuousLinearMap.hasFDerivAt

/-- For symmetric `Hkld` and `H`, the Hessian operator of `optWatermarkLagrangian` equals
`(optLagrangianMatrix Hkld H μ)ᵀ.mulVecLin.toContinuousLinearMap` ($H_s = C_c^\top = C_c$). -/
theorem hasFDerivAt_optLagrangianGrad_transpose {Hkld H : Matrix np np ℝ}
    (hHkld : Hkld.IsSymm) (hH : H.IsSymm) (μ : ℝ) (v : np → ℝ) :
    (optLagrangianMatrix Hkld H μ)ᵀ = optLagrangianMatrix Hkld H μ ∧
      HasFDerivAt (fun v' : np → ℝ ↦ optLagrangianMatrix Hkld H μ *ᵥ v')
        (optLagrangianMatrix Hkld H μ)ᵀ.mulVecLin.toContinuousLinearMap v := by
  have hsymm : (optLagrangianMatrix Hkld H μ)ᵀ = optLagrangianMatrix Hkld H μ :=
    isSymm_optLagrangianMatrix hHkld hH μ
  exact ⟨hsymm, hsymm.symm ▸ hasFDerivAt_optLagrangianGrad Hkld H μ v⟩

/-- **Global optimality sufficiency for the optimal CUSUM Lagrangian**: if `(v_star, μ)` satisfies
primal stationarity `optLagrangianMatrix Hkld H μ *ᵥ v_star = 0`, dual equality
`v_star ⬝ᵥ (H *ᵥ v_star) - J = 0` with `0 ≤ μ`, and positive semidefinite Hessian
`(optLagrangianMatrix Hkld H μ).PosSemidef`, then `v_star` globally maximizes `v ⬝ᵥ (Hkld *ᵥ v)`
over all `v` satisfying `v ⬝ᵥ (H *ᵥ v) ≤ J`. -/
theorem optWatermarkLagrangian_global_max_of_kkt {Hkld H : Matrix np np ℝ} {J μ : ℝ}
    {v_star : np → ℝ} (hgrad : optLagrangianMatrix Hkld H μ *ᵥ v_star = 0)
    (hfeas : v_star ⬝ᵥ (H *ᵥ v_star) - J = 0)
    (hpsd : (optLagrangianMatrix Hkld H μ).PosSemidef) (hμ : 0 ≤ μ)
    {v : np → ℝ} (hv : v ⬝ᵥ (H *ᵥ v) ≤ J) :
    v ⬝ᵥ (Hkld *ᵥ v) ≤ v_star ⬝ᵥ (Hkld *ᵥ v_star) := by
  have hquad_eq : ∀ x : np → ℝ, x ⬝ᵥ (optLagrangianMatrix Hkld H μ *ᵥ x) =
      -2 * (x ⬝ᵥ (Hkld *ᵥ x)) + 2 * μ * (x ⬝ᵥ (H *ᵥ x)) := fun x ↦ by
    rw [optLagrangianMatrix_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  have hstar_val : v_star ⬝ᵥ (Hkld *ᵥ v_star) = μ * J := by
    have h1 := hquad_eq v_star
    have hJ : v_star ⬝ᵥ (H *ᵥ v_star) = J := sub_eq_zero.mp hfeas
    rw [hgrad, dotProduct_zero, hJ] at h1
    linarith
  have hv_nonneg : 0 ≤ v ⬝ᵥ (optLagrangianMatrix Hkld H μ *ᵥ v) := by
    simpa using hpsd.dotProduct_mulVec_nonneg v
  rw [hquad_eq v] at hv_nonneg
  nlinarith

/-- **Global rank-one optimality for MISO optimal CUSUM KLD**: when `(v_star, μ)` satisfies KKT
stationarity and positive semidefinite Hessian for `Hkld = misoWatermarkGainMe A B C K L` and
`H = lqgWatermarkWeight A B L W U` with `0 ≤ μ` and `0 < misoNormalInnovVar C R P`, the rank-one
covariance `Matrix.vecMulVec v_star v_star` achieves exact budget `deltaLQG = J` and globally
maximizes `misoOptKld` over all rank-one watermarks with `deltaLQG ≤ J`. -/
theorem misoOptKld_vecMulVec_global_max_of_kkt {nx : Type*} [Fintype nx] [DecidableEq nx]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P W : Matrix nx nx ℝ} {U : Matrix np np ℝ} {ρ σz_sq J μ : ℝ} {v_star : np → ℝ}
    (hSγ : 0 < misoNormalInnovVar C R P)
    (hgrad : optLagrangianMatrix (misoWatermarkGainMe A B C K L)
      (lqgWatermarkWeight A B L W U) μ *ᵥ v_star = 0)
    (hfeas : v_star ⬝ᵥ (lqgWatermarkWeight A B L W U *ᵥ v_star) - J = 0)
    (hpsd : (optLagrangianMatrix (misoWatermarkGainMe A B C K L)
      (lqgWatermarkWeight A B L W U) μ).PosSemidef)
    (hμ : 0 ≤ μ) :
    deltaLQG A B L W U (Matrix.vecMulVec v_star v_star) = J ∧
      ∀ v : np → ℝ, deltaLQG A B L W U (Matrix.vecMulVec v v) ≤ J →
        misoOptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v v) ≤
          misoOptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v_star v_star) := by
  refine ⟨by rw [deltaLQG_vecMulVec]; exact sub_eq_zero.mp hfeas, fun v hv ↦ ?_⟩
  rw [deltaLQG_vecMulVec] at hv
  exact (misoOptKld_vecMulVec_le_iff ρ σz_sq hSγ v v_star).mpr
    (optWatermarkLagrangian_global_max_of_kkt hgrad hfeas hpsd hμ hv)

end FintypeInput
end OptimalCusumLagrangian

end Papers.arxiv_2101_01466

end
