module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Ling Liang, Luca Carlone,
   Kim-Chuan Toh, "An inexact projected gradient method with rounding and lifting by nonlinear
   programming for solving rank-one semidefinite relaxation of polynomial optimization",
   arXiv:2105.14033, https://arxiv.org/abs/2105.14033, DOI:
   https://doi.org/10.1007/s10107-022-01912-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.DualProjection
public import PaperLib.Optimization.Conic.SymmetricADMM.Basic
public import PaperLib.Optimization.FirstOrder.VariableMetricAccelerated
public import Papers.arxiv_2105_14033.Basic

/-!
# Projection Subproblem and Phase-One sGS-Based Accelerated Proximal Gradient Method

This module formalizes the projection subproblem introduction and Phase-One symmetric block
Gauss--Seidel accelerated proximal gradient (`sGS-APG`) method of Yang, Liang, Carlone, and Toh
(*STRIDE*, `arXiv:2105.14033`) over `Matrix.SymmFrobenius n` and `ProperCone.psdCone n`:

1. **Projection SDP, Lagrangian dual, KKT conditions, primal reconstruction, and relative
   residual**: specialization of `ProperCone.conicProjObj`, `ProperCone.conicDualProjSmooth`,
   `ProperCone.conicDualPhi`, and `ProperCone.IsConicProjKKT` to `ProperCone.psdCone n`; primal
   reconstruction `sdpProjPrimal`; normalized KKT residual `sdpProjRelRes` with nonnegativity,
   guarded denominators (`sdpProjRelRes_denom_left_pos`, `sdpProjRelRes_denom_right_pos`),
   tolerance equivalence, zero-residual equivalence with `ProperCone.IsConicProjKKT`,
   first-order optimality sufficiency, and Slater strong duality.
2. **Composite quadratic model and sGS operator decomposition**: block quadratic operator
   `sdpDualProjQ`, linear term `sdpDualProjLin`, exact quadratic expansion of
   `ProperCone.conicDualProjSmooth`, left sGS proximal operator `sdpSgsProxOp`, augmented metric
   `sdpSgsMetric`, exact block Cholesky factorization, strict positive definiteness under
   surjectivity, positive semidefiniteness of `sdpDualProjQ`, and proximal map identification for
   the PSD cone indicator.
3. **sGS decomposition theorem**: closed-form three-step sGS sweep maps `sgsProjStepXi` and
   `sgsProjStepW`, Moreau equivalence `sgsProjStepW_eq_proj_sub`, and exact equivalence of the
   three-step sweep with the sGS-proximal surrogate subproblem (`thm_sGS`,
   `thm_sGS_of_surjective`, and `thm_sGS_of_bijective`).
4. **sGS-APG algorithm and accelerated convergence rate**: iterates `sgsApgSdpW`,
   `sgsApgSdpWTilde`, `sgsApgSdpXi`, and `sgsApgSdpXiTilde`, exact step recurrences and PSD
   feasibility, and the $O(1 / (k + 1)^2)$ convergence theorem (`thm_converg_sgs_apg`,
   `thm_converg_sgs_apg_of_surjective`, and `thm_converg_sgs_apg_one_based`).
5. **Non-vacuity `Fin 2` witness**: concrete trace-constrained `2 × 2` SDP projection instance
   verifying `IsSPD (A.comp A.adjoint)`, exact KKT optimality with zero `sdpProjRelRes`,
   `thm_sGS`, and `thm_converg_sgs_apg`.

## Main declarations

- `Papers.arxiv_2105_14033.sdpProjPrimal`,
  `Papers.arxiv_2105_14033.sdpProjRelRes`,
  `Papers.arxiv_2105_14033.sdpProjRelRes_denom_left_pos`,
  `Papers.arxiv_2105_14033.sdpProjRelRes_denom_right_pos`,
  `Papers.arxiv_2105_14033.sdpProjRelRes_eq_zero_iff`,
  `Papers.arxiv_2105_14033.sdpProjRelRes_eq_zero_iff_isConicProjKKT`,
  `Papers.arxiv_2105_14033.sdpProjRelRes_eq_zero_of_first_order_opt`,
  `Papers.arxiv_2105_14033.exists_isConicProjKKT_psdCone_of_hasPrimalSlater`,
  `Papers.arxiv_2105_14033.sdpProj_strong_duality_of_hasPrimalSlater`.
- `Papers.arxiv_2105_14033.sdpDualProjQ`, `Papers.arxiv_2105_14033.sdpDualProjLin`,
  `Papers.arxiv_2105_14033.sdpDualProjQuadObj`, `Papers.arxiv_2105_14033.sdpDualProjQuadGrad`,
  `Papers.arxiv_2105_14033.sdpDualProjIndicator`,
  `Papers.arxiv_2105_14033.sdpDualProjSmooth_eq_quad`,
  `Papers.arxiv_2105_14033.sdpSgsProxOp`, `Papers.arxiv_2105_14033.sdpSgsMetric`,
  `Papers.arxiv_2105_14033.sdpSgsMetric_eq_factorization`,
  `Papers.arxiv_2105_14033.isSPD_sdpSgsMetric`,
  `Papers.arxiv_2105_14033.inner_sdpDualProjQ_nonneg`,
  `Papers.arxiv_2105_14033.proximalMap_charIndicator_psdCone_one`.
- `Papers.arxiv_2105_14033.sgsProjStepXi`, `Papers.arxiv_2105_14033.sgsProjStepW`,
  `Papers.arxiv_2105_14033.sgsProjStepW_eq_proj_sub`,
  `Papers.arxiv_2105_14033.thm_sGS`, `Papers.arxiv_2105_14033.thm_sGS_of_surjective`,
  `Papers.arxiv_2105_14033.thm_sGS_of_bijective`.
- `Papers.arxiv_2105_14033.sgsApgSdpW`, `Papers.arxiv_2105_14033.sgsApgSdpWTilde`,
  `Papers.arxiv_2105_14033.sgsApgSdpXi`, `Papers.arxiv_2105_14033.sgsApgSdpXiTilde`,
  `Papers.arxiv_2105_14033.thm_converg_sgs_apg`,
  `Papers.arxiv_2105_14033.thm_converg_sgs_apg_of_surjective`,
  `Papers.arxiv_2105_14033.thm_converg_sgs_apg_one_based`.
- `Papers.arxiv_2105_14033.finTwo_sdpProj_sgsApg_witness`.

## Source correspondence

- `apgsubproblem.tex`:
  - `\label{prob:projection}`, `\label{eq:KKT-proj}`:
    `Papers.arxiv_2105_14033.exists_isConicProjKKT_psdCone_of_hasPrimalSlater`,
    `Papers.arxiv_2105_14033.sdpProj_strong_duality_of_hasPrimalSlater`.
  - `\label{eq:XfromSandy}`, `\label{eq:relative-KKT-proj}`:
    `Papers.arxiv_2105_14033.sdpProjPrimal`, `Papers.arxiv_2105_14033.sdpProjRelRes`,
    `Papers.arxiv_2105_14033.sdpProjRelRes_eq_zero_iff`,
    `Papers.arxiv_2105_14033.sdpProjRelRes_eq_zero_iff_isConicProjKKT`,
    `Papers.arxiv_2105_14033.sdpProjRelRes_eq_zero_of_first_order_opt`.
  - `\label{prob:composite}`, `\label{prob:sgs-decomp}`:
    `Papers.arxiv_2105_14033.sdpDualProjQ`, `Papers.arxiv_2105_14033.sdpDualProjLin`,
    `Papers.arxiv_2105_14033.sdpDualProjQuadObj`,
    `Papers.arxiv_2105_14033.sdpDualProjQuadGrad`,
    `Papers.arxiv_2105_14033.sdpDualProjIndicator`,
    `Papers.arxiv_2105_14033.sdpDualProjSmooth_eq_quad`,
    `Papers.arxiv_2105_14033.sdpSgsProxOp`, `Papers.arxiv_2105_14033.sdpSgsMetric`,
    `Papers.arxiv_2105_14033.sdpSgsMetric_eq_factorization`,
    `Papers.arxiv_2105_14033.isSPD_sdpSgsMetric`,
    `Papers.arxiv_2105_14033.inner_sdpDualProjQ_nonneg`,
    `Papers.arxiv_2105_14033.proximalMap_charIndicator_psdCone_one`.
  - `\label{thm:sGS}`, `\label{eq:thm-SGS}`:
    `Papers.arxiv_2105_14033.sgsProjStepXi`, `Papers.arxiv_2105_14033.sgsProjStepW`,
    `Papers.arxiv_2105_14033.thm_sGS`, `Papers.arxiv_2105_14033.thm_sGS_of_surjective`,
    `Papers.arxiv_2105_14033.thm_sGS_of_bijective`.
  - `\label{converg-thm-sgs-apg}`:
    `Papers.arxiv_2105_14033.thm_converg_sgs_apg`,
    `Papers.arxiv_2105_14033.thm_converg_sgs_apg_of_surjective`,
    `Papers.arxiv_2105_14033.thm_converg_sgs_apg_one_based`.
- `alg-sgspgm.tex`:
  - `\label{alg:sgs-apg}`, `\label{eq:sgs-apg-1}`:
    `Papers.arxiv_2105_14033.sgsProjStepW_eq_proj_sub`,
    `Papers.arxiv_2105_14033.sgsApgSdpW`, `Papers.arxiv_2105_14033.sgsApgSdpWTilde`,
    `Papers.arxiv_2105_14033.sgsApgSdpXi`, `Papers.arxiv_2105_14033.sgsApgSdpXiTilde`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_14033

open scoped RealInnerProductSpace

/-! ### 1. Projection SDP, primal reconstruction, relative residual, and Slater duality -/

section ProjectionIntro

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal reconstruction `X(W, ξ) = A* ξ + W + Z` for the SDP projection subproblem. -/
noncomputable def sdpProjPrimal (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (Z W : Matrix.SymmFrobenius n) (ξ : Y) : Matrix.SymmFrobenius n :=
  A.adjoint ξ + W + Z

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpProjPrimal`. -/
lemma sdpProjPrimal_def (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (Z W : Matrix.SymmFrobenius n) (ξ : Y) :
    sdpProjPrimal A Z W ξ = A.adjoint ξ + W + Z := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpProjPrimal`. -/
@[simp, grind =]
lemma sdpProjPrimal_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (Z W : Matrix.SymmFrobenius n) (ξ : Y) :
    sdpProjPrimal A Z W ξ = A.adjoint ξ + W + Z := by
  rfl

/-- Relative KKT residual for the SDP projection subproblem. -/
noncomputable def sdpProjRelRes (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W : Matrix.SymmFrobenius n) (ξ : Y) : ℝ :=
  max (‖A (sdpProjPrimal A Z W ξ) - b‖ / (1 + ‖b‖))
    (‖sdpProjPrimal A Z W ξ - (ProperCone.psdCone n).proj (A.adjoint ξ + Z)‖ /
      (1 + ‖sdpProjPrimal A Z W ξ‖ + ‖W‖))

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpProjRelRes`. -/
lemma sdpProjRelRes_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W : Matrix.SymmFrobenius n) (ξ : Y) :
    sdpProjRelRes A b Z W ξ =
      max (‖A (sdpProjPrimal A Z W ξ) - b‖ / (1 + ‖b‖))
        (‖sdpProjPrimal A Z W ξ - (ProperCone.psdCone n).proj (A.adjoint ξ + Z)‖ /
          (1 + ‖sdpProjPrimal A Z W ξ‖ + ‖W‖)) := by
  rfl

omit [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Guarded positivity of the primal-feasibility denominator `1 + ‖b‖`. -/
theorem sdpProjRelRes_denom_left_pos (b : Y) : 0 < 1 + ‖b‖ := by positivity

/-- Guarded positivity of the complementarity denominator `1 + ‖X(W, ξ)‖ + ‖W‖`. -/
theorem sdpProjRelRes_denom_right_pos (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (Z W : Matrix.SymmFrobenius n) (ξ : Y) :
    0 < 1 + ‖sdpProjPrimal A Z W ξ‖ + ‖W‖ := by positivity

/-- Nonnegativity of `Papers.arxiv_2105_14033.sdpProjRelRes`. -/
theorem sdpProjRelRes_nonneg (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W : Matrix.SymmFrobenius n) (ξ : Y) :
    0 ≤ sdpProjRelRes A b Z W ξ := by
  rw [sdpProjRelRes_def]
  exact le_max_of_le_left (by positivity)

/-- Tolerance characterization for `Papers.arxiv_2105_14033.sdpProjRelRes`. -/
theorem sdpProjRelRes_le_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {Z W : Matrix.SymmFrobenius n} {ξ : Y} {tol : ℝ} :
    sdpProjRelRes A b Z W ξ ≤ tol ↔
      ‖A (sdpProjPrimal A Z W ξ) - b‖ ≤ tol * (1 + ‖b‖) ∧
        ‖sdpProjPrimal A Z W ξ - (ProperCone.psdCone n).proj (A.adjoint ξ + Z)‖ ≤
          tol * (1 + ‖sdpProjPrimal A Z W ξ‖ + ‖W‖) := by
  rw [sdpProjRelRes_def, max_le_iff, div_le_iff₀ (sdpProjRelRes_denom_left_pos b),
    div_le_iff₀ (sdpProjRelRes_denom_right_pos A Z W ξ)]

/-- Vanishing of `sdpProjRelRes A b Z W ξ` is equivalent to primal equality feasibility and
exact PSD cone projection recovery of `sdpProjPrimal A Z W ξ`. -/
@[simp]
theorem sdpProjRelRes_eq_zero_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {Z W : Matrix.SymmFrobenius n} {ξ : Y} :
    sdpProjRelRes A b Z W ξ = 0 ↔
      A (sdpProjPrimal A Z W ξ) = b ∧
        sdpProjPrimal A Z W ξ = (ProperCone.psdCone n).proj (A.adjoint ξ + Z) := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hP⟩ ↦ ?_⟩
  · have hle : sdpProjRelRes A b Z W ξ ≤ 0 := h.le
    rw [sdpProjRelRes_le_iff, zero_mul, zero_mul] at hle
    exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp hle.1),
      sub_eq_zero.mp (norm_le_zero_iff.mp hle.2)⟩
  · rw [sdpProjRelRes_def, hA, sub_self, norm_zero, zero_div, hP, sub_self, norm_zero,
      zero_div, max_self]

/-- `sdpProjRelRes A b Z W ξ = 0` holds if and only if `(sdpProjPrimal A Z W ξ, W, ξ)` satisfies
`ProperCone.IsConicProjKKT (ProperCone.psdCone n)` (in particular, vanishing residual
automatically implies `W ∈ ProperCone.psdCone n`). -/
theorem sdpProjRelRes_eq_zero_iff_isConicProjKKT {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {Z W : Matrix.SymmFrobenius n} {ξ : Y} :
    sdpProjRelRes A b Z W ξ = 0 ↔
      ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z (sdpProjPrimal A Z W ξ) W ξ := by
  rw [sdpProjRelRes_eq_zero_iff, ProperCone.isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi,
    ProperCone.isMinOn_conicDualPhi_iff_apply_proj_eq, ProperCone.innerDual_psdCone]
  refine ⟨fun ⟨hA, hP⟩ ↦ ?_, fun ⟨hP, _, hA⟩ ↦ ⟨hP.symm ▸ hA, hP⟩⟩
  refine ⟨hP, ?_, hP ▸ hA⟩
  have hpol : (ProperCone.psdCone n).polar.proj (A.adjoint ξ + Z) = -W := by
    have hadd := (ProperCone.psdCone n).add_polar_proj_eq_self (A.adjoint ξ + Z)
    rw [← hP, sdpProjPrimal_apply] at hadd
    have hsum : W + (ProperCone.psdCone n).polar.proj (A.adjoint ξ + Z) = 0 := by
      have h' : (A.adjoint ξ + Z) + (W + (ProperCone.psdCone n).polar.proj (A.adjoint ξ + Z)) =
          (A.adjoint ξ + Z) + 0 := by
        calc
          (A.adjoint ξ + Z) + (W + (ProperCone.psdCone n).polar.proj (A.adjoint ξ + Z))
              = (A.adjoint ξ + W + Z) + (ProperCone.psdCone n).polar.proj (A.adjoint ξ + Z) := by
                  abel
          _ = A.adjoint ξ + Z := hadd
          _ = (A.adjoint ξ + Z) + 0 := (add_zero _).symm
      exact add_left_cancel h'
    exact eq_neg_of_add_eq_zero_right hsum
  have hrel := (ProperCone.psdCone n).polar_proj_eq_neg_innerDual_proj_neg (A.adjoint ξ + Z)
  rw [ProperCone.innerDual_psdCone, hpol] at hrel
  exact neg_inj.mp hrel

/-- First-order optimality sufficiency for the dual projection problem: if
`-X(W, ξ) ∈ ∂ δ_{𝕊₊ⁿ}(W)` and `A (X(W, ξ)) = b`, then `X(W, ξ)` equals the PSD projection of
`A* ξ + Z`, `sdpProjRelRes A b Z W ξ = 0`, and `(X(W, ξ), W, ξ)` is a KKT point. -/
theorem sdpProjRelRes_eq_zero_of_first_order_opt {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {Z W : Matrix.SymmFrobenius n} {ξ : Y}
    (hsub : -(sdpProjPrimal A Z W ξ) ∈
      TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
        (VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
        W)
    (hA : A (sdpProjPrimal A Z W ξ) = b) :
    sdpProjPrimal A Z W ξ = (ProperCone.psdCone n).proj (A.adjoint ξ + Z) ∧
      sdpProjRelRes A b Z W ξ = 0 ∧
      ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z (sdpProjPrimal A Z W ξ) W ξ := by
  have hsupp : (ProperCone.psdCone n).conicDualSupport =
      VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    funext fun S ↦ ProperCone.conicDualSupport_eq_charIndicator_self
      (ProperCone.isSelfDual_psdCone n) S
  rw [← hsupp, ProperCone.neg_mem_subdifferential_conicDualSupport_iff,
    ProperCone.innerDual_psdCone] at hsub
  obtain ⟨hX_psd, hW_psd, hcomp⟩ := hsub
  have hkkt : ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z
      (sdpProjPrimal A Z W ξ) W ξ := by
    rw [ProperCone.isConicProjKKT_iff, ProperCone.mem_primalFeasible_iff,
      ProperCone.innerDual_psdCone]
    refine ⟨⟨hX_psd, hA⟩, hW_psd, hcomp, ?_⟩
    rw [sdpProjPrimal_apply]
    abel
  have hres : sdpProjRelRes A b Z W ξ = 0 :=
    sdpProjRelRes_eq_zero_iff_isConicProjKKT.mpr hkkt
  exact ⟨hkkt.primal_eq_proj, hres, hkkt⟩

/-- Under primal Slater and surjectivity of `A` (with finite-dimensional `Y`), the SDP projection
KKT system admits a solution. -/
theorem exists_isConicProjKKT_psdCone_of_hasPrimalSlater [FiniteDimensional ℝ Y]
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    (hS : (ProperCone.psdCone n).HasPrimalSlater A b) (hsurj : Function.Surjective A)
    (Z : Matrix.SymmFrobenius n) :
    ∃ X W ξ, ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z X W ξ :=
  ProperCone.exists_isConicProjKKT_of_hasPrimalSlater hS hsurj Z

/-- Strong zero-gap duality and primal-dual attainment for the SDP projection subproblem under
primal Slater and surjectivity of `A` (with finite-dimensional `Y`). -/
theorem sdpProj_strong_duality_of_hasPrimalSlater [FiniteDimensional ℝ Y]
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    (hS : (ProperCone.psdCone n).HasPrimalSlater A b) (hsurj : Function.Surjective A)
    (Z : Matrix.SymmFrobenius n) :
    ∃ X ξ, X ∈ (ProperCone.psdCone n).primalFeasible A b ∧
      IsMinOn (ProperCone.conicProjObj Z) ((ProperCone.psdCone n).primalFeasible A b) X ∧
      IsMinOn (ProperCone.conicDualPhi (ProperCone.psdCone n) A b Z) Set.univ ξ ∧
      ProperCone.conicProjObj Z X =
        (1 / 2 : ℝ) * ‖Z‖ ^ 2 - ProperCone.conicDualPhi (ProperCone.psdCone n) A b Z ξ :=
  ProperCone.conicProj_strong_duality_of_hasPrimalSlater hS hsurj Z

end ProjectionIntro

/-! ### 2. Composite quadratic model, sGS operator decomposition, and PSD proximal map -/

section CompositeAndSgsOp

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Block quadratic Hessian operator `Q = [[I, A*], [A, A A*]]` of the dual SDP projection
objective on `WithLp 2 (Matrix.SymmFrobenius n × Y)`. -/
noncomputable def sdpDualProjQ (A : Matrix.SymmFrobenius n →L[ℝ] Y) :
    WithLp 2 (Matrix.SymmFrobenius n × Y) →L[ℝ] WithLp 2 (Matrix.SymmFrobenius n × Y) :=
  Optimization.blockQuadOp (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius n)) A.adjoint
    (A.comp A.adjoint)

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpDualProjQ`. -/
lemma sdpDualProjQ_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) :
    sdpDualProjQ A =
      Optimization.blockQuadOp (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius n)) A.adjoint
        (A.comp A.adjoint) := by
  rfl

/-- First block evaluation of `sdpDualProjQ`. -/
@[simp, grind =]
lemma sdpDualProjQ_apply_fst (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    (sdpDualProjQ A u).fst = u.fst + A.adjoint u.snd := by
  rw [sdpDualProjQ_def, Optimization.blockQuadOp_apply_fst, ContinuousLinearMap.id_apply]

/-- Second block evaluation of `sdpDualProjQ`. -/
@[simp, grind =]
lemma sdpDualProjQ_apply_snd (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    (sdpDualProjQ A u).snd = A u.fst + A (A.adjoint u.snd) := by
  rw [sdpDualProjQ_def, Optimization.blockQuadOp_apply_snd, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply]

/-- Linear term `(Z, A Z - b)` of the dual SDP projection quadratic objective. -/
noncomputable def sdpDualProjLin (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) : WithLp 2 (Matrix.SymmFrobenius n × Y) :=
  WithLp.toLp 2 (Z, A Z - b)

omit [FiniteDimensional ℝ Y] in
/-- Definitional formula for `Papers.arxiv_2105_14033.sdpDualProjLin`. -/
lemma sdpDualProjLin_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) :
    sdpDualProjLin A b Z = WithLp.toLp 2 (Z, A Z - b) := by
  rfl

omit [FiniteDimensional ℝ Y] in
/-- First component of `sdpDualProjLin`. -/
@[simp, grind =]
lemma sdpDualProjLin_fst (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) : (sdpDualProjLin A b Z).fst = Z := by
  rfl

omit [FiniteDimensional ℝ Y] in
/-- Second component of `sdpDualProjLin`. -/
@[simp, grind =]
lemma sdpDualProjLin_snd (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) : (sdpDualProjLin A b Z).snd = A Z - b := by
  rfl

/-- Exact quadratic representation of `ProperCone.conicDualProjSmooth` in terms of `sdpDualProjQ`
and `sdpDualProjLin` (tracking the additive constant `(1 / 2) * ‖Z‖ ^ 2`). -/
theorem sdpDualProjSmooth_eq_quad (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W : Matrix.SymmFrobenius n) (ξ : Y) :
    let u : WithLp 2 (Matrix.SymmFrobenius n × Y) := WithLp.toLp 2 (W, ξ)
    ProperCone.conicDualProjSmooth A b Z W ξ =
      (1 / 2 : ℝ) * ⟪u, sdpDualProjQ A u⟫ + ⟪sdpDualProjLin A b Z, u⟫ +
        (1 / 2 : ℝ) * ‖Z‖ ^ 2 := by
  dsimp only
  set u : WithLp 2 (Matrix.SymmFrobenius n × Y) := WithLp.toLp 2 (W, ξ)
  have hu1 : u.fst = W := rfl
  have hu2 : u.snd = ξ := rfl
  have hQ : ⟪u, sdpDualProjQ A u⟫ = ‖W + A.adjoint ξ‖ ^ 2 := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, sdpDualProjQ_apply_fst, sdpDualProjQ_apply_snd,
      hu1, hu2]
    rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      ← A.adjoint_inner_left W ξ, ← A.adjoint_inner_left (A.adjoint ξ) ξ,
      real_inner_self_eq_norm_sq, norm_add_sq_real, real_inner_comm (A.adjoint ξ) W]
    ring
  have hL : ⟪sdpDualProjLin A b Z, u⟫ = ⟪Z, W + A.adjoint ξ⟫ - ⟪b, ξ⟫ := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, sdpDualProjLin_fst, sdpDualProjLin_snd,
      hu1, hu2]
    rw [inner_sub_left, inner_add_right, A.adjoint_inner_right Z ξ]
    ring
  rw [ProperCone.conicDualProjSmooth_def, hQ, hL, norm_add_sq_real (W + A.adjoint ξ) Z,
    real_inner_comm (W + A.adjoint ξ) Z]
  ring

/-- Left sGS proximal operator `T_Q = U D⁻¹ U* = [[A* (A A*)⁻¹ A, 0], [0, 0]]`. -/
noncomputable def sdpSgsProxOp (A : Matrix.SymmFrobenius n →L[ℝ] Y) :
    WithLp 2 (Matrix.SymmFrobenius n × Y) →L[ℝ] WithLp 2 (Matrix.SymmFrobenius n × Y) :=
  Optimization.sgsLeftProxOp A.adjoint (A.comp A.adjoint)

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpSgsProxOp`. -/
lemma sdpSgsProxOp_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) :
    sdpSgsProxOp A = Optimization.sgsLeftProxOp A.adjoint (A.comp A.adjoint) := by
  rfl

/-- First block evaluation of `sdpSgsProxOp`. -/
@[simp, grind =]
lemma sdpSgsProxOp_apply_fst (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    (sdpSgsProxOp A u).fst = A.adjoint (Optimization.spdInv (A.comp A.adjoint) (A u.fst)) := by
  rw [sdpSgsProxOp_def, Optimization.sgsLeftProxOp_apply_fst, ContinuousLinearMap.adjoint_adjoint]

/-- Second block evaluation of `sdpSgsProxOp`. -/
@[simp, grind =]
lemma sdpSgsProxOp_apply_snd (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    (sdpSgsProxOp A u).snd = 0 := by
  rw [sdpSgsProxOp_def, Optimization.sgsLeftProxOp_apply_snd]

/-- Augmented sGS metric operator `H_k = Q + T_Q`. -/
noncomputable def sdpSgsMetric (A : Matrix.SymmFrobenius n →L[ℝ] Y) :
    WithLp 2 (Matrix.SymmFrobenius n × Y) →L[ℝ] WithLp 2 (Matrix.SymmFrobenius n × Y) :=
  sdpDualProjQ A + sdpSgsProxOp A

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpSgsMetric`. -/
lemma sdpSgsMetric_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) :
    sdpSgsMetric A = sdpDualProjQ A + sdpSgsProxOp A := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpSgsMetric`. -/
@[simp, grind =]
lemma sdpSgsMetric_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    sdpSgsMetric A u = sdpDualProjQ A u + sdpSgsProxOp A u := by
  rfl

/-- Block Cholesky factorization of the sGS metric `H_k = (D + U) D⁻¹ (D + U*)` whenever
`A A*` is SPD. -/
theorem sdpSgsMetric_eq_factorization_of_isSPD {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hAA : Optimization.IsSPD (A.comp A.adjoint)) :
    sdpSgsMetric A =
      (Optimization.sgsLeftUpperFactor A.adjoint (A.comp A.adjoint)).comp
        ((Optimization.sgsDiagFactor (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius n))
            (A.comp A.adjoint)).comp
          (Optimization.sgsLeftLowerFactor A.adjoint (A.comp A.adjoint))) := by
  rw [sdpSgsMetric_def, sdpDualProjQ_def, sdpSgsProxOp_def]
  exact Optimization.blockQuadOp_add_sgsLeftProxOp_eq_cholesky
    (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius n)) A.adjoint hAA

/-- Block Cholesky factorization of the sGS metric `H_k` whenever `A` is surjective. -/
theorem sdpSgsMetric_eq_factorization {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) :
    sdpSgsMetric A =
      (Optimization.sgsLeftUpperFactor A.adjoint (A.comp A.adjoint)).comp
        ((Optimization.sgsDiagFactor (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius n))
            (A.comp A.adjoint)).comp
          (Optimization.sgsLeftLowerFactor A.adjoint (A.comp A.adjoint))) :=
  sdpSgsMetric_eq_factorization_of_isSPD (ProperCone.isSPD_comp_adjoint_iff_surjective.mpr hsurj)

/-- Strict positive definiteness of `sdpSgsMetric A` whenever `A A*` is SPD. -/
theorem isSPD_sdpSgsMetric_of_isSPD {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hAA : Optimization.IsSPD (A.comp A.adjoint)) :
    Optimization.IsSPD (sdpSgsMetric A) := by
  rw [sdpSgsMetric_def, sdpDualProjQ_def, sdpSgsProxOp_def]
  exact Optimization.isSPD_blockQuadOp_add_sgsLeftProxOp Optimization.isSPD_id A.adjoint hAA

/-- Strict positive definiteness of `sdpSgsMetric A` whenever `A` is surjective. -/
theorem isSPD_sdpSgsMetric {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) :
    Optimization.IsSPD (sdpSgsMetric A) :=
  isSPD_sdpSgsMetric_of_isSPD (ProperCone.isSPD_comp_adjoint_iff_surjective.mpr hsurj)

/-- Positive semidefiniteness of the block quadratic operator `sdpDualProjQ A`. -/
theorem inner_sdpDualProjQ_nonneg (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    0 ≤ ⟪u, sdpDualProjQ A u⟫ := by
  rw [sdpDualProjQ_def]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    Optimization.inner_blockQuadOp_id_nonneg_of_comp A.adjoint u

/-- `sdpDualProjQ A` is self-adjoint for every continuous linear map `A`. -/
theorem isSelfAdjoint_sdpDualProjQ (A : Matrix.SymmFrobenius n →L[ℝ] Y) :
    IsSelfAdjoint (sdpDualProjQ A) := by
  rw [sdpDualProjQ_def]
  refine Optimization.isSelfAdjoint_blockQuadOp Optimization.isSPD_id.isSelfAdjoint A.adjoint ?_
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change inner ℝ (A (A.adjoint u)) v = inner ℝ u (A (A.adjoint v))
  rw [← A.adjoint_inner_right, A.adjoint_inner_left]

end CompositeAndSgsOp

section PsdConeIndicatorProx

variable {n : Type*} [Fintype n]

/-- Regularity triple for the characteristic indicator of `ProperCone.psdCone n`. -/
theorem charIndicator_psdCone_regular :
    let g := VariationalAnalysis.charIndicator
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))
    TauCeti.IsProper g ∧
      Convex ℝ {p : Matrix.SymmFrobenius n × ℝ | g p.1 ≤ p.2} ∧
      LowerSemicontinuous g := by
  have hsupp : (ProperCone.psdCone n).conicDualSupport =
      VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    funext fun S ↦ ProperCone.conicDualSupport_eq_charIndicator_self
      (ProperCone.isSelfDual_psdCone n) S
  dsimp only
  rw [← hsupp]
  exact ⟨ProperCone.isProper_conicDualSupport (ProperCone.psdCone n),
    ProperCone.convex_epigraph_conicDualSupport (ProperCone.psdCone n),
    ProperCone.lowerSemicontinuous_conicDualSupport (ProperCone.psdCone n)⟩

/-- The proximal map of `δ_{𝕊₊ⁿ}` with parameter `1` equals the metric projection
`(ProperCone.psdCone n).proj`. -/
@[simp, grind =]
theorem proximalMap_charIndicator_psdCone_one (U : Matrix.SymmFrobenius n) :
    TauCeti.proximalMap
        (VariationalAnalysis.charIndicator
          (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
        1 U =
      (ProperCone.psdCone n).proj U := by
  obtain ⟨hprop, hconv, hlsc⟩ := charIndicator_psdCone_regular (n := n)
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc one_pos,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro W
  by_cases hW : W ∈ ProperCone.psdCone n
  · simp only [VariationalAnalysis.charIndicator_of_mem ((ProperCone.psdCone n).proj_mem U),
      VariationalAnalysis.charIndicator_of_mem hW, zero_add,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div one_pos, dist_eq_norm, NNReal.coe_one,
      mul_one, EReal.coe_le_coe_iff]
    have hproj := ProperCone.inner_sub_proj_le_zero (K := ProperCone.psdCone n) (z := U) hW
    have hsplit : U - W = (U - (ProperCone.psdCone n).proj U) -
        (W - (ProperCone.psdCone n).proj U) := by abel
    have hsq : ‖U - W‖ ^ 2 = ‖U - (ProperCone.psdCone n).proj U‖ ^ 2 -
        2 * ⟪U - (ProperCone.psdCone n).proj U, W - (ProperCone.psdCone n).proj U⟫ +
        ‖W - (ProperCone.psdCone n).proj U‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real]
    have hdiff_nn : 0 ≤ ‖W - (ProperCone.psdCone n).proj U‖ ^ 2 := sq_nonneg _
    linarith
  · simp [VariationalAnalysis.charIndicator_of_notMem hW]

end PsdConeIndicatorProx

/-! ### 3. Three-step sGS sweep and sGS decomposition theorem -/

section SgsTheorem

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Closed-form `ξ`-update `(A A*)⁻¹ (b - A Z - A W)` for the sGS projection sweep. -/
noncomputable def sgsProjStepXi (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W : Matrix.SymmFrobenius n) : Y :=
  Optimization.spdInv (A.comp A.adjoint) (b - A Z - A W)

/-- Definitional formula for `Papers.arxiv_2105_14033.sgsProjStepXi`. -/
lemma sgsProjStepXi_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W : Matrix.SymmFrobenius n) :
    sgsProjStepXi A b Z W = Optimization.spdInv (A.comp A.adjoint) (b - A Z - A W) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sgsProjStepXi`. -/
@[simp, grind =]
lemma sgsProjStepXi_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W : Matrix.SymmFrobenius n) :
    sgsProjStepXi A b Z W = Optimization.spdInv (A.comp A.adjoint) (b - A Z - A W) := by
  rfl

/-- Closed-form `W`-update `Π_{𝕊₊ⁿ}(-(A* ξ̃ + Z))` for the sGS projection sweep. -/
noncomputable def sgsProjStepW (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z WTilde : Matrix.SymmFrobenius n) : Matrix.SymmFrobenius n :=
  (ProperCone.psdCone n).proj (-(A.adjoint (sgsProjStepXi A b Z WTilde) + Z))

/-- Definitional formula for `Papers.arxiv_2105_14033.sgsProjStepW`. -/
lemma sgsProjStepW_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z WTilde : Matrix.SymmFrobenius n) :
    sgsProjStepW A b Z WTilde =
      (ProperCone.psdCone n).proj (-(A.adjoint (sgsProjStepXi A b Z WTilde) + Z)) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sgsProjStepW`. -/
@[simp, grind =]
lemma sgsProjStepW_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z WTilde : Matrix.SymmFrobenius n) :
    sgsProjStepW A b Z WTilde =
      (ProperCone.psdCone n).proj (-(A.adjoint (sgsProjStepXi A b Z WTilde) + Z)) := by
  rfl

/-- Every `sgsProjStepW` iterate belongs to `ProperCone.psdCone n`. -/
theorem sgsProjStepW_mem_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z WTilde : Matrix.SymmFrobenius n) :
    sgsProjStepW A b Z WTilde ∈ ProperCone.psdCone n :=
  (ProperCone.psdCone n).proj_mem _

/-- Moreau decomposition identity for `sgsProjStepW`:
`Π_{𝕊₊ⁿ}(-(A* ξ̃ + Z)) = Π_{𝕊₊ⁿ}(A* ξ̃ + Z) - (A* ξ̃ + Z)`. -/
theorem sgsProjStepW_eq_proj_sub (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z WTilde : Matrix.SymmFrobenius n) :
    sgsProjStepW A b Z WTilde =
      (ProperCone.psdCone n).proj (A.adjoint (sgsProjStepXi A b Z WTilde) + Z) -
        (A.adjoint (sgsProjStepXi A b Z WTilde) + Z) := by
  set U : Matrix.SymmFrobenius n := A.adjoint (sgsProjStepXi A b Z WTilde) + Z
  have hpol := (ProperCone.psdCone n).polar_proj_eq_neg_innerDual_proj_neg U
  rw [ProperCone.innerDual_psdCone] at hpol
  have hadd := (ProperCone.psdCone n).add_polar_proj_eq_self U
  rw [hpol, ← sub_eq_add_neg] at hadd
  rw [sgsProjStepW_apply]
  change (ProperCone.psdCone n).proj (-U) = (ProperCone.psdCone n).proj U - U
  have hsum : (ProperCone.psdCone n).proj (-U) + U = (ProperCone.psdCone n).proj U := by
    rw [add_comm]
    exact (sub_eq_iff_eq_add.mp hadd).symm
  exact eq_sub_of_add_eq hsum

/-- Identification of `sgsProjStepXi` with `Optimization.sgsCompositeStepY`. -/
theorem sgsProjStepXi_eq_sgsCompositeStepY (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W : Matrix.SymmFrobenius n) :
    sgsProjStepXi A b Z W =
      Optimization.sgsCompositeStepY A.adjoint (A.comp A.adjoint) (A Z - b) W := by
  rw [sgsProjStepXi_apply, Optimization.sgsCompositeStepY_def, ContinuousLinearMap.adjoint_adjoint,
    ← map_neg]
  congr 1
  abel

/-- Identification of `sgsProjStepW` with `Optimization.sgsIdStepW` for the PSD cone indicator. -/
theorem sgsProjStepW_eq_sgsIdStepW (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z WTilde : Matrix.SymmFrobenius n) :
    sgsProjStepW A b Z WTilde =
      Optimization.sgsIdStepW A.adjoint (A.comp A.adjoint) Z (A Z - b)
        (VariationalAnalysis.charIndicator
          (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
        WTilde := by
  rw [Optimization.sgsIdStepW_def, ← sgsProjStepXi_eq_sgsCompositeStepY,
    proximalMap_charIndicator_psdCone_one, sgsProjStepW_apply]

/-- Quadratic optimality characterization for fixed `W`: when `A A*` is SPD, `sgsProjStepXi A b Z W`
is the unique global minimizer of `ξ ↦ conicDualProjSmooth A b Z W ξ` over `Y`. -/
theorem isMinOn_conicDualProjSmooth_xi_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hAA : Optimization.IsSPD (A.comp A.adjoint)) (b : Y) (Z W : Matrix.SymmFrobenius n)
    (ξ : Y) :
    IsMinOn (fun η : Y ↦ ProperCone.conicDualProjSmooth A b Z W η) Set.univ ξ ↔
      ξ = sgsProjStepXi A b Z W := by
  set ξOpt : Y := sgsProjStepXi A b Z W
  have hlin : A (A.adjoint ξOpt) = b - A Z - A W := by
    dsimp only [ξOpt]
    rw [sgsProjStepXi_apply]
    exact Optimization.apply_spdInv hAA (b - A Z - A W)
  have hexp (η : Y) :
      ProperCone.conicDualProjSmooth A b Z W η -
          ProperCone.conicDualProjSmooth A b Z W ξOpt =
        (1 / 2 : ℝ) * ⟪η - ξOpt, (A.comp A.adjoint) (η - ξOpt)⟫ := by
    have hsplit : W + A.adjoint η + Z = (W + A.adjoint ξOpt + Z) + A.adjoint (η - ξOpt) := by
      rw [map_sub]; abel
    have hcross : ⟪W + A.adjoint ξOpt + Z, A.adjoint (η - ξOpt)⟫ = ⟪b, η - ξOpt⟫ := by
      rw [A.adjoint_inner_right, map_add, map_add, hlin]
      have hsum : A W + (b - A Z - A W) + A Z = b := by abel
      rw [hsum]
    have hquad : ‖A.adjoint (η - ξOpt)‖ ^ 2 =
        ⟪η - ξOpt, (A.comp A.adjoint) (η - ξOpt)⟫ := by
      rw [ContinuousLinearMap.comp_apply, ← A.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [ProperCone.conicDualProjSmooth_def, ProperCone.conicDualProjSmooth_def, hsplit,
      norm_add_sq_real, hcross, hquad, inner_sub_right]
    ring
  refine ⟨fun hmin ↦ ?_, fun hEq ↦ ?_⟩
  · have hle : ProperCone.conicDualProjSmooth A b Z W ξ ≤
        ProperCone.conicDualProjSmooth A b Z W ξOpt := hmin (Set.mem_univ ξOpt)
    have hsub := hexp ξ
    by_contra hne
    have hpos : 0 < ⟪ξ - ξOpt, (A.comp A.adjoint) (ξ - ξOpt)⟫ :=
      hAA.inner_pos (sub_ne_zero.mpr hne)
    linarith
  · subst hEq
    intro η _
    change ProperCone.conicDualProjSmooth A b Z W ξOpt ≤
      ProperCone.conicDualProjSmooth A b Z W η
    have hnn : 0 ≤ ⟪η - ξOpt, (A.comp A.adjoint) (η - ξOpt)⟫ := hAA.inner_nonneg _
    linarith [hexp η]

/-- Smooth composite quadratic objective `f(W, ξ) = (1/2) ⟪u, Q u⟫ + ⟪c, u⟫` of the dual SDP
projection problem (`u = (W, ξ)`). -/
noncomputable def sdpDualProjQuadObj (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) : ℝ :=
  (1 / 2 : ℝ) * ⟪u, sdpDualProjQ A u⟫ + ⟪sdpDualProjLin A b Z, u⟫

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpDualProjQuadObj`. -/
lemma sdpDualProjQuadObj_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    sdpDualProjQuadObj A b Z u =
      (1 / 2 : ℝ) * ⟪u, sdpDualProjQ A u⟫ + ⟪sdpDualProjLin A b Z, u⟫ := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpDualProjQuadObj`. -/
@[simp, grind =]
lemma sdpDualProjQuadObj_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    sdpDualProjQuadObj A b Z u =
      (1 / 2 : ℝ) * ⟪u, sdpDualProjQ A u⟫ + ⟪sdpDualProjLin A b Z, u⟫ := by
  rfl

/-- Gradient `∇f(u) = Q u + c` of `sdpDualProjQuadObj A b Z`. -/
noncomputable def sdpDualProjQuadGrad (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    WithLp 2 (Matrix.SymmFrobenius n × Y) :=
  sdpDualProjQ A u + sdpDualProjLin A b Z

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpDualProjQuadGrad`. -/
lemma sdpDualProjQuadGrad_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    sdpDualProjQuadGrad A b Z u = sdpDualProjQ A u + sdpDualProjLin A b Z := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpDualProjQuadGrad`. -/
@[simp, grind =]
lemma sdpDualProjQuadGrad_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    sdpDualProjQuadGrad A b Z u = sdpDualProjQ A u + sdpDualProjLin A b Z := by
  rfl

/-- Nonsmooth indicator `g(W, ξ) = δ_{𝕊₊ⁿ}(W)` on `WithLp 2 (Matrix.SymmFrobenius n × Y)`. -/
noncomputable def sdpDualProjIndicator (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) : EReal :=
  VariationalAnalysis.charIndicator
    (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) (WithLp.ofLp u).1

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- Definitional formula for `Papers.arxiv_2105_14033.sdpDualProjIndicator`. -/
lemma sdpDualProjIndicator_def (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    sdpDualProjIndicator u =
      VariationalAnalysis.charIndicator
        (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) (WithLp.ofLp u).1 := by
  rfl

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpDualProjIndicator`. -/
@[simp, grind =]
lemma sdpDualProjIndicator_apply (u : WithLp 2 (Matrix.SymmFrobenius n × Y)) :
    sdpDualProjIndicator u =
      VariationalAnalysis.charIndicator
        (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) (WithLp.ofLp u).1 := by
  rfl

/-- **sGS decomposition theorem for the SDP projection subproblem** (general SPD form): when
`A A*` is SPD, the three-step sweep `ξDagger → WPlus → ξPlus` uniquely solves each block
subproblem and yields the exact minimizer of the sGS-proximal surrogate subproblem. -/
theorem thm_sGS {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hAA : Optimization.IsSPD (A.comp A.adjoint)) (b : Y) (Z WTilde : Matrix.SymmFrobenius n)
    (ξTilde : Y) :
    (∀ ξ : Y, IsMinOn (fun η : Y ↦ ProperCone.conicDualProjSmooth A b Z WTilde η) Set.univ ξ ↔
        ξ = sgsProjStepXi A b Z WTilde) ∧
      (∀ W : Matrix.SymmFrobenius n,
        (W ∈ ProperCone.psdCone n ∧
          IsMinOn (fun V : Matrix.SymmFrobenius n ↦
            ProperCone.conicDualProjSmooth A b Z V (sgsProjStepXi A b Z WTilde))
            (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) W) ↔
        W = sgsProjStepW A b Z WTilde) ∧
      (∀ ξ : Y,
        IsMinOn (fun η : Y ↦
          ProperCone.conicDualProjSmooth A b Z (sgsProjStepW A b Z WTilde) η) Set.univ ξ ↔
        ξ = sgsProjStepXi A b Z (sgsProjStepW A b Z WTilde)) ∧
      Optimization.IsVmProxStep (sdpSgsMetric A) (sdpDualProjQuadObj A b Z)
        (sdpDualProjQuadGrad A b Z) sdpDualProjIndicator
        (WithLp.toLp 2 (WTilde, ξTilde))
        (WithLp.toLp 2 (sgsProjStepW A b Z WTilde,
          sgsProjStepXi A b Z (sgsProjStepW A b Z WTilde))) := by
  refine ⟨fun ξ ↦ isMinOn_conicDualProjSmooth_xi_iff hAA b Z WTilde ξ, fun W ↦ ?_,
    fun ξ ↦ isMinOn_conicDualProjSmooth_xi_iff hAA b Z (sgsProjStepW A b Z WTilde) ξ, ?_⟩
  · constructor
    · rintro ⟨hW, hmin⟩
      have hle : ProperCone.conicDualProjSmooth A b Z W (sgsProjStepXi A b Z WTilde) ≤
          ProperCone.conicDualPhi (ProperCone.psdCone n) A b Z (sgsProjStepXi A b Z WTilde) := by
        have hstep := hmin (sgsProjStepW_mem_psdCone A b Z WTilde)
        change ProperCone.conicDualProjSmooth A b Z W (sgsProjStepXi A b Z WTilde) ≤
          ProperCone.conicDualProjSmooth A b Z (sgsProjStepW A b Z WTilde)
            (sgsProjStepXi A b Z WTilde) at hstep
        rwa [sgsProjStepW_apply, ProperCone.conicDualProjSmooth_proj_eq_conicDualPhi_of_isSelfDual
          (ProperCone.isSelfDual_psdCone n)] at hstep
      have hge := ProperCone.conicDualPhi_le_conicDualProjSmooth_of_isSelfDual
        (ProperCone.isSelfDual_psdCone n) (A := A) (b := b) (Z := Z)
        (ξ := sgsProjStepXi A b Z WTilde) hW
      have heq := le_antisymm hle hge
      have hW_dual : W ∈ ProperCone.innerDual
          (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
        rwa [ProperCone.innerDual_psdCone]
      rw [ProperCone.conicDualProjSmooth_eq_conicDualPhi_iff
        (K := ProperCone.psdCone n) hW_dual, ProperCone.innerDual_psdCone] at heq
      exact heq
    · rintro rfl
      refine ⟨sgsProjStepW_mem_psdCone A b Z WTilde, fun V hV ↦ ?_⟩
      change ProperCone.conicDualProjSmooth A b Z (sgsProjStepW A b Z WTilde)
          (sgsProjStepXi A b Z WTilde) ≤
        ProperCone.conicDualProjSmooth A b Z V (sgsProjStepXi A b Z WTilde)
      rw [sgsProjStepW_apply, ProperCone.conicDualProjSmooth_proj_eq_conicDualPhi_of_isSelfDual
        (ProperCone.isSelfDual_psdCone n)]
      exact ProperCone.conicDualPhi_le_conicDualProjSmooth_of_isSelfDual
        (ProperCone.isSelfDual_psdCone n) hV
  · obtain ⟨hprop, hconv, hlsc⟩ := charIndicator_psdCone_regular (n := n)
    have hsweep := Optimization.isSgsCompositeSweep_sgsIdStepW A.adjoint (A.comp A.adjoint)
      Z (A Z - b) hprop hconv hlsc WTilde
    have hvm := Optimization.isVmProxStep_of_isSgsCompositeSweep
      Optimization.isSPD_id.isSelfAdjoint A.adjoint hAA Z (A Z - b) hsweep ξTilde
    have hf : (fun u : WithLp 2 (Matrix.SymmFrobenius n × Y) ↦
        (1 / 2 : ℝ) * ⟪u, sdpDualProjQ A u⟫ + ⟪sdpDualProjLin A b Z, u⟫) =
        sdpDualProjQuadObj A b Z := funext fun _ ↦ rfl
    have hgrad : (fun u : WithLp 2 (Matrix.SymmFrobenius n × Y) ↦
        sdpDualProjQ A u + sdpDualProjLin A b Z) =
        sdpDualProjQuadGrad A b Z := funext fun _ ↦ rfl
    have hg : (fun u : WithLp 2 (Matrix.SymmFrobenius n × Y) ↦
        VariationalAnalysis.charIndicator
          (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) (WithLp.ofLp u).1) =
        sdpDualProjIndicator := funext fun _ ↦ rfl
    simpa only [← sgsProjStepW_eq_sgsIdStepW, ← sgsProjStepXi_eq_sgsCompositeStepY,
      ← sdpDualProjQ_def, ← sdpDualProjLin_def, ← sdpSgsProxOp_def, ← sdpSgsMetric_def,
      hf, hgrad, hg] using hvm

/-- Surjective-operator corollary of `thm_sGS`. -/
theorem thm_sGS_of_surjective {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (Z WTilde : Matrix.SymmFrobenius n) (ξTilde : Y) :
    (∀ ξ : Y, IsMinOn (fun η : Y ↦ ProperCone.conicDualProjSmooth A b Z WTilde η) Set.univ ξ ↔
        ξ = sgsProjStepXi A b Z WTilde) ∧
      (∀ W : Matrix.SymmFrobenius n,
        (W ∈ ProperCone.psdCone n ∧
          IsMinOn (fun V : Matrix.SymmFrobenius n ↦
            ProperCone.conicDualProjSmooth A b Z V (sgsProjStepXi A b Z WTilde))
            (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) W) ↔
        W = sgsProjStepW A b Z WTilde) ∧
      (∀ ξ : Y,
        IsMinOn (fun η : Y ↦
          ProperCone.conicDualProjSmooth A b Z (sgsProjStepW A b Z WTilde) η) Set.univ ξ ↔
        ξ = sgsProjStepXi A b Z (sgsProjStepW A b Z WTilde)) ∧
      Optimization.IsVmProxStep (sdpSgsMetric A) (sdpDualProjQuadObj A b Z)
        (sdpDualProjQuadGrad A b Z) sdpDualProjIndicator
        (WithLp.toLp 2 (WTilde, ξTilde))
        (WithLp.toLp 2 (sgsProjStepW A b Z WTilde,
          sgsProjStepXi A b Z (sgsProjStepW A b Z WTilde))) :=
  thm_sGS (ProperCone.isSPD_comp_adjoint_iff_surjective.mpr hsurj) b Z WTilde ξTilde

/-- Bijective normal-operator corollary of `thm_sGS`, matching the paper's assumption that
`A A*` is nonsingular. -/
theorem thm_sGS_of_bijective {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hbij : Function.Bijective (A.comp A.adjoint)) (b : Y) (Z WTilde : Matrix.SymmFrobenius n)
    (ξTilde : Y) :
    (∀ ξ : Y, IsMinOn (fun η : Y ↦ ProperCone.conicDualProjSmooth A b Z WTilde η) Set.univ ξ ↔
        ξ = sgsProjStepXi A b Z WTilde) ∧
      (∀ W : Matrix.SymmFrobenius n,
        (W ∈ ProperCone.psdCone n ∧
          IsMinOn (fun V : Matrix.SymmFrobenius n ↦
            ProperCone.conicDualProjSmooth A b Z V (sgsProjStepXi A b Z WTilde))
            (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) W) ↔
        W = sgsProjStepW A b Z WTilde) ∧
      (∀ ξ : Y,
        IsMinOn (fun η : Y ↦
          ProperCone.conicDualProjSmooth A b Z (sgsProjStepW A b Z WTilde) η) Set.univ ξ ↔
        ξ = sgsProjStepXi A b Z (sgsProjStepW A b Z WTilde)) ∧
      Optimization.IsVmProxStep (sdpSgsMetric A) (sdpDualProjQuadObj A b Z)
        (sdpDualProjQuadGrad A b Z) sdpDualProjIndicator
        (WithLp.toLp 2 (WTilde, ξTilde))
        (WithLp.toLp 2 (sgsProjStepW A b Z WTilde,
          sgsProjStepXi A b Z (sgsProjStepW A b Z WTilde))) :=
  thm_sGS_of_surjective (ProperCone.bijective_comp_adjoint_iff_surjective.mp hbij) b Z WTilde ξTilde

end SgsTheorem

/-! ### 4. sGS-APG algorithm and `O(1 / (k + 1)^2)` convergence theorem -/

section SgsApgAlgorithm

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Dual PSD-cone iterate `W^k` of the sGS-APG projection algorithm. -/
noncomputable def sgsApgSdpW (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) : Matrix.SymmFrobenius n :=
  Optimization.sgsApgW A.adjoint (A.comp A.adjoint) Z (A Z - b)
    (VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
    TauCeti.nesterovWeight W₀ k

/-- Definitional formula for `Papers.arxiv_2105_14033.sgsApgSdpW`. -/
lemma sgsApgSdpW_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) :
    sgsApgSdpW A b Z W₀ k =
      Optimization.sgsApgW A.adjoint (A.comp A.adjoint) Z (A Z - b)
        (VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
        TauCeti.nesterovWeight W₀ k := by
  rfl

/-- Extrapolated iterate `W̃^{k+1}` of the sGS-APG projection algorithm (indexed `0`-based so
`sgsApgSdpWTilde ... 0 = W₀` corresponds to `W̃^1 = W^0` in the paper). -/
noncomputable def sgsApgSdpWTilde (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) : Matrix.SymmFrobenius n :=
  Optimization.sgsApgWTilde A.adjoint (A.comp A.adjoint) Z (A Z - b)
    (VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
    TauCeti.nesterovWeight W₀ k

/-- Definitional formula for `Papers.arxiv_2105_14033.sgsApgSdpWTilde`. -/
lemma sgsApgSdpWTilde_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) :
    sgsApgSdpWTilde A b Z W₀ k =
      Optimization.sgsApgWTilde A.adjoint (A.comp A.adjoint) Z (A Z - b)
        (VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
        TauCeti.nesterovWeight W₀ k := by
  rfl

/-- Dual multiplier iterate `ξ^k` of the sGS-APG projection algorithm. -/
noncomputable def sgsApgSdpXi (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) : Y :=
  Optimization.sgsApgY A.adjoint (A.comp A.adjoint) Z (A Z - b)
    (VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
    TauCeti.nesterovWeight W₀ k

/-- Definitional formula for `Papers.arxiv_2105_14033.sgsApgSdpXi`. -/
lemma sgsApgSdpXi_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) :
    sgsApgSdpXi A b Z W₀ k =
      Optimization.sgsApgY A.adjoint (A.comp A.adjoint) Z (A Z - b)
        (VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)))
        TauCeti.nesterovWeight W₀ k := by
  rfl

/-- Intermediate sGS multiplier `ξ̃^{k+1} = (A A*)⁻¹ (b - A Z - A W̃^{k+1})`. -/
noncomputable def sgsApgSdpXiTilde (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) : Y :=
  sgsProjStepXi A b Z (sgsApgSdpWTilde A b Z W₀ k)

/-- Definitional formula for `Papers.arxiv_2105_14033.sgsApgSdpXiTilde`. -/
lemma sgsApgSdpXiTilde_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) :
    sgsApgSdpXiTilde A b Z W₀ k = sgsProjStepXi A b Z (sgsApgSdpWTilde A b Z W₀ k) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sgsApgSdpXiTilde`. -/
@[simp, grind =]
lemma sgsApgSdpXiTilde_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) :
    sgsApgSdpXiTilde A b Z W₀ k = sgsProjStepXi A b Z (sgsApgSdpWTilde A b Z W₀ k) := by
  rfl

/-- Initial iterate `sgsApgSdpW A b Z W₀ 0 = W₀`. -/
@[simp, grind =]
theorem sgsApgSdpW_zero (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) :
    sgsApgSdpW A b Z W₀ 0 = W₀ := by
  rw [sgsApgSdpW_def, Optimization.sgsApgW_zero]

/-- Initial extrapolated iterate `sgsApgSdpWTilde A b Z W₀ 0 = W₀`. -/
@[simp, grind =]
theorem sgsApgSdpWTilde_zero (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) :
    sgsApgSdpWTilde A b Z W₀ 0 = W₀ := by
  rw [sgsApgSdpWTilde_def, Optimization.sgsApgWTilde_zero]

/-- Closed-form `W`-step recurrence matching Step 1 of the sGS-APG algorithm. -/
@[simp, grind =]
theorem sgsApgSdpW_succ (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) :
    sgsApgSdpW A b Z W₀ (k + 1) = sgsProjStepW A b Z (sgsApgSdpWTilde A b Z W₀ k) := by
  rw [sgsApgSdpW_def, Optimization.sgsApgW_succ, ← sgsApgSdpWTilde_def,
    ← sgsProjStepW_eq_sgsIdStepW]

/-- Explicit projection form of `sgsApgSdpW A b Z W₀ (k + 1)` in terms of `sgsApgSdpXiTilde`. -/
theorem sgsApgSdpW_succ_eq_proj (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) :
    sgsApgSdpW A b Z W₀ (k + 1) =
      (ProperCone.psdCone n).proj (-(A.adjoint (sgsApgSdpXiTilde A b Z W₀ k) + Z)) := by
  rw [sgsApgSdpW_succ, sgsProjStepW_apply, sgsApgSdpXiTilde_apply]

/-- Closed-form `ξ`-step identity matching Step 1 of the sGS-APG algorithm. -/
theorem sgsApgSdpXi_eq (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) :
    sgsApgSdpXi A b Z W₀ k = sgsProjStepXi A b Z (sgsApgSdpW A b Z W₀ k) := by
  rw [sgsApgSdpXi_def, Optimization.sgsApgY_def, ← sgsApgSdpW_def,
    ← sgsProjStepXi_eq_sgsCompositeStepY]

/-- Nesterov extrapolation recurrence for `sgsApgSdpWTilde`, matching Step 2 of the sGS-APG
algorithm. -/
@[simp, grind =]
theorem sgsApgSdpWTilde_succ (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) (k : ℕ) :
    sgsApgSdpWTilde A b Z W₀ (k + 1) =
      sgsApgSdpW A b Z W₀ (k + 1) +
        ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
          (sgsApgSdpW A b Z W₀ (k + 1) - sgsApgSdpW A b Z W₀ k) := by
  rw [sgsApgSdpWTilde_def, Optimization.sgsApgWTilde_succ, ← sgsApgSdpW_def, ← sgsApgSdpW_def]

/-- Every positive-index iterate `sgsApgSdpW A b Z W₀ k` (`1 ≤ k`) belongs to
`ProperCone.psdCone n`. -/
theorem sgsApgSdpW_mem_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z W₀ : Matrix.SymmFrobenius n) {k : ℕ} (hk : 1 ≤ k) :
    sgsApgSdpW A b Z W₀ k ∈ ProperCone.psdCone n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [sgsApgSdpW_succ]
  exact sgsProjStepW_mem_psdCone A b Z _

/-- **Accelerated `O(1 / (k + 2)^2)` convergence rate of sGS-APG** (general SPD form): whenever
`(WStar, ξStar)` minimizes `conicDualProjSmooth A b Z` over `ProperCone.psdCone n ×ˢ Set.univ`
and `A A*` is SPD, there exists `c ≥ 0` (explicitly
`2 * ⟪x₀ - zStar, sdpSgsMetric A (x₀ - zStar)⟫`) such that for all `k : ℕ`, the suboptimality at
`(W^{k+1}, ξ^{k+1})` is bounded between `0` and `c / (k + 2)^2` (and hence `≤ c / (k + 1)^2`). -/
theorem thm_converg_sgs_apg {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hAA : Optimization.IsSPD (A.comp A.adjoint)) (b : Y) (Z W₀ : Matrix.SymmFrobenius n)
    {WStar : Matrix.SymmFrobenius n} {ξStar : Y}
    (hWStar : WStar ∈ ProperCone.psdCone n)
    (hmin : IsMinOn (fun p : Matrix.SymmFrobenius n × Y ↦
        ProperCone.conicDualProjSmooth A b Z p.1 p.2)
      ((ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ×ˢ Set.univ) (WStar, ξStar)) :
    let x₀ : WithLp 2 (Matrix.SymmFrobenius n × Y) :=
      WithLp.toLp 2 (W₀, sgsProjStepXi A b Z W₀)
    let zStar : WithLp 2 (Matrix.SymmFrobenius n × Y) := WithLp.toLp 2 (WStar, ξStar)
    let c : ℝ := 2 * ⟪x₀ - zStar, sdpSgsMetric A (x₀ - zStar)⟫
    0 ≤ c ∧ ∀ k : ℕ,
      let WNext := sgsApgSdpW A b Z W₀ (k + 1)
      let ξNext := sgsApgSdpXi A b Z W₀ (k + 1)
      0 ≤ ProperCone.conicDualProjSmooth A b Z WNext ξNext -
          ProperCone.conicDualProjSmooth A b Z WStar ξStar ∧
        ProperCone.conicDualProjSmooth A b Z WNext ξNext -
            ProperCone.conicDualProjSmooth A b Z WStar ξStar ≤
          c / ((k : ℝ) + 2) ^ 2 := by
  dsimp only
  set x₀ : WithLp 2 (Matrix.SymmFrobenius n × Y) := WithLp.toLp 2 (W₀, sgsProjStepXi A b Z W₀)
  set zStar : WithLp 2 (Matrix.SymmFrobenius n × Y) := WithLp.toLp 2 (WStar, ξStar)
  have hc_nn : 0 ≤ 2 * ⟪x₀ - zStar, sdpSgsMetric A (x₀ - zStar)⟫ :=
    mul_nonneg (by positivity) ((isSPD_sdpSgsMetric_of_isSPD hAA).inner_nonneg _)
  refine ⟨hc_nn, fun k ↦ ?_⟩
  set WNext := sgsApgSdpW A b Z W₀ (k + 1)
  set ξNext := sgsApgSdpXi A b Z W₀ (k + 1)
  have hWNext_mem : WNext ∈ ProperCone.psdCone n :=
    sgsApgSdpW_mem_psdCone A b Z W₀ (Nat.succ_pos k)
  have hlb : 0 ≤ ProperCone.conicDualProjSmooth A b Z WNext ξNext -
      ProperCone.conicDualProjSmooth A b Z WStar ξStar := by
    have hle := hmin (Set.mk_mem_prod hWNext_mem (Set.mem_univ ξNext))
    change ProperCone.conicDualProjSmooth A b Z WStar ξStar ≤
      ProperCone.conicDualProjSmooth A b Z WNext ξNext at hle
    linarith
  obtain ⟨hprop, hconv, hlsc⟩ := charIndicator_psdCone_regular (n := n)
  have hQ_psd : ∀ u : WithLp 2 (Matrix.SymmFrobenius n × Y),
      0 ≤ ⟪u, Optimization.blockQuadOp (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius n))
        A.adjoint (A.comp A.adjoint) u⟫ := fun u ↦ by
    simpa only [← sdpDualProjQ_def] using inner_sdpDualProjQ_nonneg A u
  have hz_ne_top : VariationalAnalysis.charIndicator
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) (WithLp.ofLp zStar).1 ≠ ⊤ := by
    change VariationalAnalysis.charIndicator
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) WStar ≠ ⊤
    rw [VariationalAnalysis.charIndicator_of_mem hWStar]
    exact EReal.zero_ne_top
  have hrate := Optimization.compositeObj_sub_le_sgsApg A.adjoint hAA hQ_psd Z (A Z - b)
    hprop hconv hlsc W₀ hz_ne_top k
  dsimp only at hrate
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def, ← sgsApgSdpW_def, ← sgsApgSdpXi_def]
    at hrate
  have hnext_ind : (VariationalAnalysis.charIndicator
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))
        (WithLp.ofLp (WithLp.toLp 2 (WNext, ξNext))).1).toReal = 0 := by
    change (VariationalAnalysis.charIndicator
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) WNext).toReal = 0
    rw [VariationalAnalysis.charIndicator_of_mem hWNext_mem, EReal.toReal_zero]
  have hstar_ind : (VariationalAnalysis.charIndicator
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) (WithLp.ofLp zStar).1).toReal = 0 := by
    change (VariationalAnalysis.charIndicator
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) WStar).toReal = 0
    rw [VariationalAnalysis.charIndicator_of_mem hWStar, EReal.toReal_zero]
  have hdiff :
      ProperCone.conicDualProjSmooth A b Z WNext ξNext -
          ProperCone.conicDualProjSmooth A b Z WStar ξStar =
        ((1 / 2 : ℝ) * ⟪WithLp.toLp 2 (WNext, ξNext),
            sdpDualProjQ A (WithLp.toLp 2 (WNext, ξNext))⟫ +
          ⟪sdpDualProjLin A b Z, WithLp.toLp 2 (WNext, ξNext)⟫) -
        ((1 / 2 : ℝ) * ⟪zStar, sdpDualProjQ A zStar⟫ + ⟪sdpDualProjLin A b Z, zStar⟫) := by
    rw [sdpDualProjSmooth_eq_quad A b Z WNext ξNext, sdpDualProjSmooth_eq_quad A b Z WStar ξStar]
    dsimp only [zStar]
    ring
  rw [show sgsApgSdpW A b Z W₀ (k + 1) = WNext from rfl,
    show sgsApgSdpXi A b Z W₀ (k + 1) = ξNext from rfl,
    hnext_ind, hstar_ind, add_zero, add_zero, ← sgsProjStepXi_eq_sgsCompositeStepY,
    ← sdpDualProjQ_def, ← sdpDualProjLin_def, ← sdpSgsProxOp_def, ← sdpSgsMetric_def] at hrate
  have hub : ProperCone.conicDualProjSmooth A b Z WNext ξNext -
      ProperCone.conicDualProjSmooth A b Z WStar ξStar ≤
      2 * ⟪x₀ - zStar, sdpSgsMetric A (x₀ - zStar)⟫ / ((k : ℝ) + 2) ^ 2 := by
    rw [hdiff]
    have hrew : (2 / ((k : ℝ) + 2) ^ 2) * ⟪x₀ - zStar, sdpSgsMetric A (x₀ - zStar)⟫ =
        2 * ⟪x₀ - zStar, sdpSgsMetric A (x₀ - zStar)⟫ / ((k : ℝ) + 2) ^ 2 := by ring
    change _ ≤ (2 / ((k : ℝ) + 2) ^ 2) * ⟪x₀ - zStar, sdpSgsMetric A (x₀ - zStar)⟫ at hrate
    rwa [hrew] at hrate
  exact ⟨hlb, hub⟩

/-- Surjective-operator corollary of `thm_converg_sgs_apg`. -/
theorem thm_converg_sgs_apg_of_surjective {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (Z W₀ : Matrix.SymmFrobenius n)
    {WStar : Matrix.SymmFrobenius n} {ξStar : Y}
    (hWStar : WStar ∈ ProperCone.psdCone n)
    (hmin : IsMinOn (fun p : Matrix.SymmFrobenius n × Y ↦
        ProperCone.conicDualProjSmooth A b Z p.1 p.2)
      ((ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ×ˢ Set.univ) (WStar, ξStar)) :
    let x₀ : WithLp 2 (Matrix.SymmFrobenius n × Y) :=
      WithLp.toLp 2 (W₀, sgsProjStepXi A b Z W₀)
    let zStar : WithLp 2 (Matrix.SymmFrobenius n × Y) := WithLp.toLp 2 (WStar, ξStar)
    let c : ℝ := 2 * ⟪x₀ - zStar, sdpSgsMetric A (x₀ - zStar)⟫
    0 ≤ c ∧ ∀ k : ℕ,
      let WNext := sgsApgSdpW A b Z W₀ (k + 1)
      let ξNext := sgsApgSdpXi A b Z W₀ (k + 1)
      0 ≤ ProperCone.conicDualProjSmooth A b Z WNext ξNext -
          ProperCone.conicDualProjSmooth A b Z WStar ξStar ∧
        ProperCone.conicDualProjSmooth A b Z WNext ξNext -
            ProperCone.conicDualProjSmooth A b Z WStar ξStar ≤
          c / ((k : ℝ) + 2) ^ 2 :=
  thm_converg_sgs_apg (ProperCone.isSPD_comp_adjoint_iff_surjective.mpr hsurj) b Z W₀ hWStar hmin

/-- One-based convergence statement matching `converg-thm-sgs-apg` verbatim: when `A A*` is
bijective (nonsingular), there exists `c ≥ 0` such that for all `k ≥ 1`,
`0 ≤ f(W^k, ξ^k) - f(WStar, ξStar) ≤ c / (k + 1)^2`. -/
theorem thm_converg_sgs_apg_one_based {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hbij : Function.Bijective (A.comp A.adjoint)) (b : Y) (Z W₀ : Matrix.SymmFrobenius n)
    {WStar : Matrix.SymmFrobenius n} {ξStar : Y}
    (hWStar : WStar ∈ ProperCone.psdCone n)
    (hmin : IsMinOn (fun p : Matrix.SymmFrobenius n × Y ↦
        ProperCone.conicDualProjSmooth A b Z p.1 p.2)
      ((ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ×ˢ Set.univ) (WStar, ξStar)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, 1 ≤ k →
      0 ≤ ProperCone.conicDualProjSmooth A b Z (sgsApgSdpW A b Z W₀ k)
            (sgsApgSdpXi A b Z W₀ k) -
          ProperCone.conicDualProjSmooth A b Z WStar ξStar ∧
        ProperCone.conicDualProjSmooth A b Z (sgsApgSdpW A b Z W₀ k)
            (sgsApgSdpXi A b Z W₀ k) -
          ProperCone.conicDualProjSmooth A b Z WStar ξStar ≤ c / ((k : ℝ) + 1) ^ 2 := by
  have hsurj : Function.Surjective A := ProperCone.bijective_comp_adjoint_iff_surjective.mp hbij
  obtain ⟨hc_nn, hbound⟩ := thm_converg_sgs_apg_of_surjective hsurj b Z W₀ hWStar hmin
  refine ⟨_, hc_nn, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hm := hbound m
  have hcast : ((m.succ : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by
    push_cast
    ring
  rwa [hcast]

end SgsApgAlgorithm

/-! ### 5. Non-vacuity `Fin 2` SDP projection witness -/

section FinTwoWitness

/-- Concrete `Fin 2` SDP projection witness on `finTwoTraceFamily`, `b = !₂[1]`, and
`Z = 2 • E₀₀`:
- `A.comp A.adjoint` is SPD (equivalently `A` is surjective and `A.comp A.adjoint` is bijective),
- the exact projection KKT point `(XStar, WStar, ξStar) = (E₀₀, E₁₁, !₂[-1])` satisfies
  `ProperCone.IsConicProjKKT`, `sdpProjRelRes = 0`, and global optimality of `conicDualProjSmooth`,
- both `thm_sGS` and `thm_converg_sgs_apg` apply nontrivially from `W₀ = 0`. -/
theorem finTwo_sdpProj_sgsApg_witness :
    let A := sdpConstraintOp finTwoTraceFamily
    let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let Z : Matrix.SymmFrobenius (Fin 2) := (2 : ℝ) • E₀
    let ξStar : EuclideanSpace ℝ (Fin 1) := !₂[-1]
    Optimization.IsSPD (A.comp A.adjoint) ∧
      ProperCone.IsConicProjKKT (ProperCone.psdCone (Fin 2)) A b Z E₀ E₁ ξStar ∧
      sdpProjRelRes A b Z E₁ ξStar = 0 ∧
      (∀ k : ℕ, 1 ≤ k →
        0 ≤ ProperCone.conicDualProjSmooth A b Z (sgsApgSdpW A b Z 0 k)
              (sgsApgSdpXi A b Z 0 k) -
            ProperCone.conicDualProjSmooth A b Z E₁ ξStar) ∧
      (∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, 1 ≤ k →
        ProperCone.conicDualProjSmooth A b Z (sgsApgSdpW A b Z 0 k)
            (sgsApgSdpXi A b Z 0 k) -
          ProperCone.conicDualProjSmooth A b Z E₁ ξStar ≤ c / ((k : ℝ) + 1) ^ 2) ∧
      Optimization.IsVmProxStep (sdpSgsMetric A) (sdpDualProjQuadObj A b Z)
        (sdpDualProjQuadGrad A b Z) sdpDualProjIndicator
        (WithLp.toLp 2 (0, 0))
        (WithLp.toLp 2 (sgsProjStepW A b Z 0, sgsProjStepXi A b Z (sgsProjStepW A b Z 0))) := by
  dsimp only
  let A := sdpConstraintOp finTwoTraceFamily
  let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let Z : Matrix.SymmFrobenius (Fin 2) := (2 : ℝ) • E₀
  let ξStar : EuclideanSpace ℝ (Fin 1) := !₂[-1]
  have hsurj : Function.Surjective A := finTwo_sdp_kkt_and_slater_witness.1
  have hAA : Optimization.IsSPD (A.comp A.adjoint) :=
    ProperCone.isSPD_comp_adjoint_iff_surjective.mpr hsurj
  have hbij : Function.Bijective (A.comp A.adjoint) :=
    ProperCone.bijective_comp_adjoint_iff_surjective.mpr hsurj
  have hE₀_psd : E₀ ∈ ProperCone.psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 0
  have hE₁_psd : E₁ ∈ ProperCone.psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 1
  have hAE₀ : A E₀ = b := finTwo_sdp_kkt_and_slater_witness.2.2.2.1.1
  have hAdj : A.adjoint ξStar + E₁ = E₀ - Z := by
    rw [adjoint_sdpConstraintOp, Fin.sum_univ_one, finTwoTraceFamily_apply]
    change (ξStar.ofLp 0) • (E₀ + E₁) + E₁ = E₀ - (2 : ℝ) • E₀
    have hξ0 : ξStar.ofLp 0 = -1 := rfl
    rw [hξ0]
    module
  have hcompl : ⟪E₀, E₁⟫ = 0 := finTwo_sdp_kkt_and_slater_witness.2.2.2.1.2.2.1
  have hkkt : ProperCone.IsConicProjKKT (ProperCone.psdCone (Fin 2)) A b Z E₀ E₁ ξStar := by
    rw [ProperCone.isConicProjKKT_iff, ProperCone.mem_primalFeasible_iff,
      ProperCone.innerDual_psdCone]
    exact ⟨⟨hE₀_psd, hAE₀⟩, hE₁_psd, hcompl, hAdj⟩
  have hprimal : sdpProjPrimal A Z E₁ ξStar = E₀ := by
    rw [sdpProjPrimal_apply, hAdj]
    abel
  have hres : sdpProjRelRes A b Z E₁ ξStar = 0 := by
    rw [sdpProjRelRes_eq_zero_iff_isConicProjKKT, hprimal]
    exact hkkt
  have hmin : IsMinOn (fun p : Matrix.SymmFrobenius (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      ProperCone.conicDualProjSmooth A b Z p.1 p.2)
      ((ProperCone.psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) ×ˢ Set.univ)
      (E₁, ξStar) := by
    have h := (ProperCone.isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualProjSmooth.mp hkkt).2.2
    rwa [ProperCone.innerDual_psdCone] at h
  obtain ⟨c, hc_nn, hrate⟩ := thm_converg_sgs_apg_one_based hbij b Z 0 hE₁_psd hmin
  have hsgs := (thm_sGS hAA b Z 0 0).2.2.2
  exact ⟨hAA, hkkt, hres, fun k hk ↦ (hrate k hk).1, ⟨c, hc_nn, fun k hk ↦ (hrate k hk).2⟩, hsgs⟩

end FinTwoWitness

end Papers.arxiv_2105_14033
