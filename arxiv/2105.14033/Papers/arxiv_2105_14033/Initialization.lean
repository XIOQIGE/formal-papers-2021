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

public import PaperLib.Optimization.Conic.SymmetricADMM.Basic
public import Papers.arxiv_2105_14033.Basic

import PaperLib.Optimization.Conic.SymmetricADMM.Convergence

/-!
# Rank-One Lift and Semi-Proximal ADMM Initialization for Standard-Form SDPs

This module formalizes the initialization methodology of Yang, Liang, Carlone, and Toh (*STRIDE*,
`arxiv-2105.14033`) over `Matrix.SymmFrobenius n` and `ProperCone.psdCone n` by specializing the
general Hilbert-space symmetric two-step conic ADMM (`ProperCone.symAdmmIter`) to the Fejér
self-dual positive semidefinite cone:

1. **Dual SDP reformulation and augmented Lagrangian**: specialization of
   `ProperCone.conicDualSupport`, `ProperCone.conicDualEqObj`, and `ProperCone.conicAugLag` to
   `ProperCone.psdCone n` via Fejér self-duality (`ProperCone.isSelfDual_psdCone`), equivalence of
   `ProperCone.IsConicAdmmKKT` and `ProperCone.IsConicAugLagSaddle` with `IsSdpKKT`, and dual
   optimality characterization via minimization of `conicDualEqObj` over the equality-constrained
   dual space `{p | A.adjoint p.1 + p.2 = C}`.
2. **Semi-proximal ADMM (`sPADMM`) steps, subproblem optimality, warm-start projection, and
   rank-one primal lift initialization**: closed-form updates `spadmmStepY`, `spadmmStepS` (in
   both metric projection and Frobenius positive-spectral-part `.posPart` forms), `spadmmStepX`,
   `spadmmStep`, `spadmmIter`, and `spadmmYHatIter`, exact `IsMinOn` subproblem characterizations,
   fixed-point equivalence with `IsSdpKKT`, the PSD warm-start map `spadmmWarmStart`, cone
   membership guarantees, and heuristic rank-one moment lifting `rankOneLiftInit`.
3. **Global convergence of `sPADMM` for `γ ∈ (0, 2)`**: continuity of `sdpRelKKTRes` and global
   convergence `tendsto_spadmmIter` / `tendsto_spadmmIter_of_slater` of `spadmmIter`,
   `spadmmYHatIter`, `spadmmWarmStart ∘ spadmmIter`, and the relative KKT residual `sdpRelKKTRes`
   to zero.
4. **Nontrivial `Fin 2` SDP witnesses**: active extended step-length convergence witness at
   `γ = 7 / 4 ∈ ((1 + √5) / 2, 2)` initialized at `(0, 0, 0)` on the `Fin 2` trace-constrained
   SDP, negative non-fixed-point witness at `(0, 0, 0)`, and rank-one primal lift optimality vs.
   suboptimality witnesses.

## Main declarations

- `Papers.arxiv_2105_14033.conicDualSupport_psdCone`,
  `Papers.arxiv_2105_14033.conicDualEqObj_psdCone`,
  `Papers.arxiv_2105_14033.conicAugLag_psdCone`,
  `Papers.arxiv_2105_14033.isConicAdmmKKT_psdCone_iff_isSdpKKT`,
  `Papers.arxiv_2105_14033.isConicAugLagSaddle_psdCone_iff_isSdpKKT`,
  `Papers.arxiv_2105_14033.isDualOptimal_psdCone_iff_isMinOn_conicDualEqObj`,
  `Papers.arxiv_2105_14033.isMinOn_conicDualEqObj_psdCone_iff_isDualOptimal`.
- `Papers.arxiv_2105_14033.spadmmStepS`, `Papers.arxiv_2105_14033.spadmmStepX`,
  `Papers.arxiv_2105_14033.spadmmStepY`, `Papers.arxiv_2105_14033.spadmmStep`,
  `Papers.arxiv_2105_14033.spadmmIter`, `Papers.arxiv_2105_14033.spadmmYHatIter`,
  `Papers.arxiv_2105_14033.isMinOn_conicAugLag_spadmmStepS_iff`,
  `Papers.arxiv_2105_14033.isMinOn_conicAugLag_spadmmStepY_iff`,
  `Papers.arxiv_2105_14033.isMinOn_conicAugLag_step3_iff`,
  `Papers.arxiv_2105_14033.spadmmStep_eq_self_iff_isSdpKKT`.
- `Papers.arxiv_2105_14033.spadmmWarmStart`,
  `Papers.arxiv_2105_14033.spadmmWarmStart_spadmmIter_mem_psdCone`,
  `Papers.arxiv_2105_14033.spadmmWarmStart_spadmmIter_zero_init_mem_psdCone`,
  `Papers.arxiv_2105_14033.rankOneLiftInit`,
  `Papers.arxiv_2105_14033.rankOneLiftInit_mem_psdCone`,
  `Papers.arxiv_2105_14033.rankOneLiftInit_mem_primalFeasible_iff`,
  `Papers.arxiv_2105_14033.isPrimalOptimal_rankOneLiftInit_iff`.
- `Papers.arxiv_2105_14033.continuous_sdpRelKKTRes`,
  `Papers.arxiv_2105_14033.tendsto_spadmmIter`,
  `Papers.arxiv_2105_14033.tendsto_spadmmIter_of_slater`.
- `Papers.arxiv_2105_14033.finTwo_spadmm_extended_gamma_witness`,
  `Papers.arxiv_2105_14033.finTwo_spadmm_zero_not_fixedPoint_witness`,
  `Papers.arxiv_2105_14033.finTwo_rankOneLiftInit_witness`.

## Source correspondence

- `initialization.tex`:
  - `\label{subsec:initialpoints}`: `Papers.arxiv_2105_14033.rankOneLiftInit`,
    `Papers.arxiv_2105_14033.rankOneLiftInit_mem_psdCone`,
    `Papers.arxiv_2105_14033.rankOneLiftInit_mem_primalFeasible_iff`,
    `Papers.arxiv_2105_14033.primalOptVal_le_of_rankOneLiftInit`,
    `Papers.arxiv_2105_14033.isPrimalOptimal_rankOneLiftInit_iff`,
    `Papers.arxiv_2105_14033.spadmmWarmStart`,
    `Papers.arxiv_2105_14033.spadmmWarmStart_spadmmIter_mem_psdCone`,
    `Papers.arxiv_2105_14033.spadmmWarmStart_spadmmIter_zero_init_mem_psdCone`.
  - `\label{prob:DSDP-ADMM}`: `Papers.arxiv_2105_14033.conicDualSupport_psdCone`,
    `Papers.arxiv_2105_14033.conicDualEqObj_psdCone`,
    `Papers.arxiv_2105_14033.conicAugLag_psdCone`,
    `Papers.arxiv_2105_14033.isConicAdmmKKT_psdCone_iff_isSdpKKT`,
    `Papers.arxiv_2105_14033.isConicAugLagSaddle_psdCone_iff_isSdpKKT`,
    `Papers.arxiv_2105_14033.isDualOptimal_psdCone_iff_isMinOn_conicDualEqObj`,
    `Papers.arxiv_2105_14033.isMinOn_conicDualEqObj_psdCone_iff_isDualOptimal`.
  - `\label{alg:ADMM}`: `Papers.arxiv_2105_14033.spadmmStepY`,
    `Papers.arxiv_2105_14033.spadmmStepS`, `Papers.arxiv_2105_14033.spadmmStepX`,
    `Papers.arxiv_2105_14033.spadmmStep`, `Papers.arxiv_2105_14033.spadmmIter`,
    `Papers.arxiv_2105_14033.spadmmYHatIter`,
    `Papers.arxiv_2105_14033.isMinOn_conicAugLag_spadmmStepS_iff`,
    `Papers.arxiv_2105_14033.isMinOn_conicAugLag_spadmmStepY_iff`,
    `Papers.arxiv_2105_14033.isMinOn_conicAugLag_step3_iff`,
    `Papers.arxiv_2105_14033.spadmmStep_eq_self_iff_isSdpKKT`,
    `Papers.arxiv_2105_14033.tendsto_spadmmIter`,
    `Papers.arxiv_2105_14033.tendsto_spadmmIter_of_slater`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2105_14033

/-! ### 1. Dual SDP reformulation and augmented Lagrangian -/

section DualSupportPsdCone

variable {n : Type*} [Fintype n]

/-- By Fejér self-duality of `ProperCone.psdCone n`, the dual support functional
`δ^*_{\mathbb{S}^n_+}(-S)` coincides with the `EReal` indicator of `ProperCone.psdCone n` at `S`. -/
theorem conicDualSupport_psdCone (S : Matrix.SymmFrobenius n) :
    (ProperCone.psdCone n).conicDualSupport S =
      VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) S :=
  ProperCone.conicDualSupport_eq_charIndicator_self (ProperCone.isSelfDual_psdCone n) S

/-- On `ProperCone.psdCone n`, `(ProperCone.psdCone n).conicDualSupport` vanishes. -/
theorem conicDualSupport_psdCone_of_mem {S : Matrix.SymmFrobenius n}
    (hS : S ∈ ProperCone.psdCone n) : (ProperCone.psdCone n).conicDualSupport S = 0 := by
  rw [conicDualSupport_psdCone, VariationalAnalysis.charIndicator_of_mem hS]

/-- Outside `ProperCone.psdCone n`, `(ProperCone.psdCone n).conicDualSupport` equals `⊤`. -/
theorem conicDualSupport_psdCone_of_notMem {S : Matrix.SymmFrobenius n}
    (hS : S ∉ ProperCone.psdCone n) : (ProperCone.psdCone n).conicDualSupport S = ⊤ := by
  rw [conicDualSupport_psdCone, VariationalAnalysis.charIndicator_of_notMem hS]

end DualSupportPsdCone

section DualEqObjPsdCone

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Explicit `EReal` formula for `(ProperCone.psdCone n).conicDualEqObj b y S` via the indicator
of `ProperCone.psdCone n`. -/
theorem conicDualEqObj_psdCone (b y : Y) (S : Matrix.SymmFrobenius n) :
    (ProperCone.psdCone n).conicDualEqObj b y S =
      VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) S -
        ((inner ℝ b y : ℝ) : EReal) := by
  rw [ProperCone.conicDualEqObj_apply, ProperCone.innerDual_psdCone]

/-- When `S ∈ ProperCone.psdCone n`, `(ProperCone.psdCone n).conicDualEqObj b y S` evaluates to
`(-inner ℝ b y : EReal)`. -/
theorem conicDualEqObj_psdCone_of_mem (b y : Y) {S : Matrix.SymmFrobenius n}
    (hS : S ∈ ProperCone.psdCone n) :
    (ProperCone.psdCone n).conicDualEqObj b y S = ((-inner ℝ b y : ℝ) : EReal) :=
  (ProperCone.psdCone n).conicDualEqObj_eq_coe_of_mem b y (by rwa [ProperCone.innerDual_psdCone])

/-- When `S ∉ ProperCone.psdCone n`, `(ProperCone.psdCone n).conicDualEqObj b y S` equals `⊤`. -/
theorem conicDualEqObj_psdCone_of_notMem (b y : Y) {S : Matrix.SymmFrobenius n}
    (hS : S ∉ ProperCone.psdCone n) : (ProperCone.psdCone n).conicDualEqObj b y S = ⊤ :=
  (ProperCone.psdCone n).conicDualEqObj_eq_top_of_notMem b y (by rwa [ProperCone.innerDual_psdCone])

end DualEqObjPsdCone

section AugLagAndDualOptPsdCone

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Explicit `EReal` formula for the SDP augmented Lagrangian
`ℒ_σ(y, S; X) = ι_{\mathbb{S}^n_+}(S) - ⟨b, y⟩ + ⟨X, A^* y + S - C⟩ + (σ / 2) ‖A^* y + S - C‖²`. -/
theorem conicAugLag_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (y : Y) (S X : Matrix.SymmFrobenius n) :
    (ProperCone.psdCone n).conicAugLag A b C σ y S X =
      VariationalAnalysis.charIndicator (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) S +
        (((-inner ℝ b y + inner ℝ X (A.adjoint y + S - C) +
          (σ / 2) * ‖A.adjoint y + S - C‖ ^ 2 : ℝ)) : EReal) := by
  rw [ProperCone.conicAugLag_apply, ProperCone.innerDual_psdCone,
    ProperCone.conicAugLagSmooth_apply]

/-- On `ProperCone.psdCone n`, `(ProperCone.psdCone n).conicAugLag` reduces to the finite smooth
part `ProperCone.conicAugLagSmooth`. -/
theorem conicAugLag_psdCone_of_mem (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (y : Y) {S : Matrix.SymmFrobenius n}
    (hS : S ∈ ProperCone.psdCone n) (X : Matrix.SymmFrobenius n) :
    (ProperCone.psdCone n).conicAugLag A b C σ y S X =
      (ProperCone.conicAugLagSmooth A b C σ y S X : EReal) :=
  (ProperCone.psdCone n).conicAugLag_eq_coe_of_mem A b C σ y
    (by rwa [ProperCone.innerDual_psdCone]) X

/-- Outside `ProperCone.psdCone n`, `(ProperCone.psdCone n).conicAugLag` equals `⊤`. -/
theorem conicAugLag_psdCone_of_notMem (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (y : Y) {S : Matrix.SymmFrobenius n}
    (hS : S ∉ ProperCone.psdCone n) (X : Matrix.SymmFrobenius n) :
    (ProperCone.psdCone n).conicAugLag A b C σ y S X = ⊤ :=
  (ProperCone.psdCone n).conicAugLag_eq_top_of_notMem A b C σ y
    (by rwa [ProperCone.innerDual_psdCone]) X

/-- Equivalence between `ProperCone.IsConicAdmmKKT` over `ProperCone.psdCone n` and standard-form
SDP KKT optimality `IsSdpKKT`. -/
theorem isConicAdmmKKT_psdCone_iff_isSdpKKT {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n} :
    (ProperCone.psdCone n).IsConicAdmmKKT A b C X y S ↔ IsSdpKKT A b C X y S := by
  rw [ProperCone.isConicAdmmKKT_iff, ProperCone.innerDual_psdCone, isSdpKKT_iff]; tauto

/-- For any nonnegative penalty `0 ≤ σ` (in particular `0 < σ`), `(X, y, S)` is a saddle point of
`(ProperCone.psdCone n).conicAugLag A b C σ` if and only if `IsSdpKKT A b C X y S`. -/
theorem isConicAugLagSaddle_psdCone_iff_isSdpKKT {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ : ℝ} (hσ : 0 ≤ σ) {X : Matrix.SymmFrobenius n} {y : Y}
    {S : Matrix.SymmFrobenius n} :
    (ProperCone.psdCone n).IsConicAugLagSaddle A b C σ X y S ↔ IsSdpKKT A b C X y S :=
  (ProperCone.isConicAugLagSaddle_iff_isConicAdmmKKT hσ).trans isConicAdmmKKT_psdCone_iff_isSdpKKT

/-- Unconditional dual optimality characterization: `y` is dual optimal for `(psdCone n, A, b, C)`
if and only if `C - A.adjoint y ∈ ProperCone.psdCone n` and `(y, C - A.adjoint y)` minimizes
`(ProperCone.psdCone n).conicDualEqObj b` over `{p | A.adjoint p.1 + p.2 = C}`. -/
theorem isDualOptimal_psdCone_iff_isMinOn_conicDualEqObj
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n} {y : Y} :
    (ProperCone.psdCone n).IsDualOptimal A b C y ↔
      C - A.adjoint y ∈ ProperCone.psdCone n ∧
        IsMinOn (fun p : Y × Matrix.SymmFrobenius n ↦
          (ProperCone.psdCone n).conicDualEqObj b p.1 p.2)
          {p : Y × Matrix.SymmFrobenius n | A.adjoint p.1 + p.2 = C} (y, C - A.adjoint y) := by
  rw [ProperCone.isDualOptimal_iff_isMinOn_conicDualEqObj, ProperCone.innerDual_psdCone,
    isMinOn_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h p hp ↦ h p.1 p.2 hp, fun h y' S' hfeas ↦ h (y', S') hfeas⟩

/-- When the dual feasible set `(ProperCone.psdCone n).dualFeasible A C` is nonempty,
`(y, C - A.adjoint y)` minimizes `(ProperCone.psdCone n).conicDualEqObj b` over
`{p : Y × Matrix.SymmFrobenius n | A.adjoint p.1 + p.2 = C}` if and only if
`(ProperCone.psdCone n).IsDualOptimal A b C y`. -/
theorem isMinOn_conicDualEqObj_psdCone_iff_isDualOptimal
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n}
    (hD : ((ProperCone.psdCone n).dualFeasible A C).Nonempty) {y : Y} :
    IsMinOn (fun p : Y × Matrix.SymmFrobenius n ↦
      (ProperCone.psdCone n).conicDualEqObj b p.1 p.2)
      {p : Y × Matrix.SymmFrobenius n | A.adjoint p.1 + p.2 = C} (y, C - A.adjoint y) ↔
      (ProperCone.psdCone n).IsDualOptimal A b C y := by
  rw [isDualOptimal_psdCone_iff_isMinOn_conicDualEqObj]
  refine ⟨fun hmin ↦ ⟨?_, hmin⟩, fun h ↦ h.2⟩
  obtain ⟨y₀, hy₀⟩ := hD
  rw [mem_dualFeasible_psdCone_iff] at hy₀
  by_contra hnot
  have hfeas₀ : A.adjoint y₀ + (C - A.adjoint y₀) = C := add_sub_cancel _ _
  have hle : (ProperCone.psdCone n).conicDualEqObj b y (C - A.adjoint y) ≤
      (ProperCone.psdCone n).conicDualEqObj b y₀ (C - A.adjoint y₀) :=
    (isMinOn_iff.mp hmin) (y₀, C - A.adjoint y₀) hfeas₀
  rw [conicDualEqObj_psdCone_of_notMem b y hnot,
    conicDualEqObj_psdCone_of_mem b y₀ hy₀] at hle
  exact EReal.coe_ne_top _ (top_le_iff.mp hle)

end AugLagAndDualOptPsdCone

/-! ### 2. Semi-proximal ADMM (`sPADMM`), warm-start projection, and rank-one lift -/

section SpadmmConeAndMultiplierSteps

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Closed-form `S`-subproblem update of semi-proximal ADMM (`sPADMM`) over `ProperCone.psdCone n`:
`σ⁻¹ • ((ProperCone.psdCone n).proj u - u)` with `u = X + σ • (A.adjoint yHat - C)`. -/
noncomputable def spadmmStepS (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (X : Matrix.SymmFrobenius n) (yHat : Y) :
    Matrix.SymmFrobenius n :=
  (ProperCone.psdCone n).symAdmmStepS A C σ X yHat

/-- Definitional wrapper equality for `Papers.arxiv_2105_14033.spadmmStepS`. -/
lemma spadmmStepS_def (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (X : Matrix.SymmFrobenius n) (yHat : Y) :
    spadmmStepS A C σ X yHat = (ProperCone.psdCone n).symAdmmStepS A C σ X yHat := rfl

/-- Metric cone-projection formula for `Papers.arxiv_2105_14033.spadmmStepS`. -/
theorem spadmmStepS_eq_proj (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (X : Matrix.SymmFrobenius n) (yHat : Y) :
    spadmmStepS A C σ X yHat =
      σ⁻¹ • ((ProperCone.psdCone n).proj (X + σ • (A.adjoint yHat - C)) -
        (X + σ • (A.adjoint yHat - C))) := by
  rw [spadmmStepS_def, ProperCone.symAdmmStepS_apply]

/-- Spectral positive-part formula for `Papers.arxiv_2105_14033.spadmmStepS` via
Moreau–Eckart–Young projection `ProperCone.psdCone_proj_eq_posPart`. -/
@[simp, grind =] theorem spadmmStepS_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (X : Matrix.SymmFrobenius n) (yHat : Y) :
    spadmmStepS A C σ X yHat =
      σ⁻¹ • ((X + σ • (A.adjoint yHat - C)).posPart - (X + σ • (A.adjoint yHat - C))) := by
  rw [spadmmStepS_eq_proj, ProperCone.psdCone_proj_eq_posPart]

/-- Spectral negative-part representation `spadmmStepS A C σ X yHat = -(σ⁻¹ • u.negPart)` where
`u = X + σ • (A.adjoint yHat - C)`. -/
theorem spadmmStepS_eq_neg_negPart (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (X : Matrix.SymmFrobenius n) (yHat : Y) :
    spadmmStepS A C σ X yHat = -(σ⁻¹ • (X + σ • (A.adjoint yHat - C)).negPart) := by
  set u := X + σ • (A.adjoint yHat - C)
  have hsub : u.posPart - u = -u.negPart := by
    calc u.posPart - u = u.posPart - (u.posPart + u.negPart) := by rw [u.posPart_add_negPart]
      _ = -u.negPart := by abel
  rw [spadmmStepS_apply, hsub, smul_neg]

/-- For `0 ≤ σ`, the `S`-subproblem update `spadmmStepS A C σ X yHat` belongs to
`ProperCone.psdCone n`. -/
theorem spadmmStepS_mem_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 ≤ σ) (X : Matrix.SymmFrobenius n) (yHat : Y) :
    spadmmStepS A C σ X yHat ∈ ProperCone.psdCone n := by
  have hmem := (ProperCone.psdCone n).symAdmmStepS_mem_innerDual A C hσ X yHat
  rwa [ProperCone.innerDual_psdCone, ← spadmmStepS_def] at hmem

/-- For `0 < σ`, `S` globally minimizes `S' ↦ (ProperCone.psdCone n).conicAugLag A b C σ yHat S' X`
over `Matrix.SymmFrobenius n` if and only if `S = spadmmStepS A C σ X yHat`. -/
theorem isMinOn_conicAugLag_spadmmStepS_iff (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 < σ) (X : Matrix.SymmFrobenius n) (yHat : Y)
    (S : Matrix.SymmFrobenius n) :
    IsMinOn (fun S' : Matrix.SymmFrobenius n ↦
      (ProperCone.psdCone n).conicAugLag A b C σ yHat S' X) Set.univ S ↔
      S = spadmmStepS A C σ X yHat :=
  (ProperCone.psdCone n).isMinOn_conicAugLag_S_iff A b C hσ X yHat S

/-- Closed-form dual multiplier update of semi-proximal ADMM (`sPADMM`):
`X⁺ = X + (γ * σ) • (SNext + A.adjoint yNext - C)`. -/
noncomputable def spadmmStepX (A : Matrix.SymmFrobenius n →L[ℝ] Y) (C : Matrix.SymmFrobenius n)
    (σ γ : ℝ) (X : Matrix.SymmFrobenius n) (yNext : Y) (SNext : Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius n := ProperCone.symAdmmStepX A C σ γ X yNext SNext

/-- Definitional wrapper equality for `Papers.arxiv_2105_14033.spadmmStepX`. -/
lemma spadmmStepX_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (C : Matrix.SymmFrobenius n) (σ γ : ℝ)
    (X : Matrix.SymmFrobenius n) (yNext : Y) (SNext : Matrix.SymmFrobenius n) :
    spadmmStepX A C σ γ X yNext SNext = ProperCone.symAdmmStepX A C σ γ X yNext SNext := rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.spadmmStepX`. -/
@[simp, grind =] theorem spadmmStepX_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) (σ γ : ℝ) (X : Matrix.SymmFrobenius n) (yNext : Y)
    (SNext : Matrix.SymmFrobenius n) :
    spadmmStepX A C σ γ X yNext SNext = X + (γ * σ) • (SNext + A.adjoint yNext - C) := rfl

end SpadmmConeAndMultiplierSteps

section SpadmmFullIteration

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- Closed-form `y`-subproblem update of semi-proximal ADMM (`sPADMM`):
`(A A^*)⁻¹ (σ⁻¹ • b - A (σ⁻¹ • X + S - C))`. -/
noncomputable def spadmmStepY (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (X S : Matrix.SymmFrobenius n) : Y :=
  ProperCone.symAdmmStepY A b C σ X S

/-- Definitional wrapper equality for `Papers.arxiv_2105_14033.spadmmStepY`. -/
lemma spadmmStepY_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (X S : Matrix.SymmFrobenius n) :
    spadmmStepY A b C σ X S = ProperCone.symAdmmStepY A b C σ X S := rfl

/-- Explicit normal-equation inverse formula for `Papers.arxiv_2105_14033.spadmmStepY`. -/
@[grind =] theorem spadmmStepY_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ : ℝ) (X S : Matrix.SymmFrobenius n) :
    spadmmStepY A b C σ X S =
      Optimization.spdInv (A.comp A.adjoint) (σ⁻¹ • b - A (σ⁻¹ • X + S - C)) := rfl

/-- At zero right-hand side, cost, primal multiplier, and slack, `spadmmStepY` vanishes. -/
@[simp] theorem spadmmStepY_zero (A : Matrix.SymmFrobenius n →L[ℝ] Y) (σ : ℝ) :
    spadmmStepY A 0 0 σ 0 0 = 0 := by
  simp [spadmmStepY_apply]

/-- Normal equation `A (A.adjoint (spadmmStepY A b C σ X S)) = σ⁻¹ • b - A (σ⁻¹ • X + S - C)` when
`A` is surjective. -/
theorem spadmmStepY_comp_adjoint {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (C : Matrix.SymmFrobenius n) (σ : ℝ)
    (X S : Matrix.SymmFrobenius n) :
    A (A.adjoint (spadmmStepY A b C σ X S)) = σ⁻¹ • b - A (σ⁻¹ • X + S - C) :=
  ProperCone.symAdmmStepY_comp_adjoint hsurj b C σ X S

/-- Smooth `y`-subproblem optimality: when `A` is surjective and `0 < σ`, `y` minimizes
`y' ↦ ProperCone.conicAugLagSmooth A b C σ y' S X` over `Y` iff `y = spadmmStepY A b C σ X S`. -/
theorem isMinOn_conicAugLagSmooth_spadmmStepY_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 < σ)
    (X S : Matrix.SymmFrobenius n) (y : Y) :
    IsMinOn (fun y' : Y ↦ ProperCone.conicAugLagSmooth A b C σ y' S X) Set.univ y ↔
      y = spadmmStepY A b C σ X S :=
  ProperCone.isMinOn_conicAugLagSmooth_y_iff hsurj b C hσ X S y

/-- Full augmented-Lagrangian `y`-subproblem optimality: when `A` is surjective, `0 < σ`, and
`S ∈ ProperCone.psdCone n`, `y` minimizes `y' ↦ (ProperCone.psdCone n).conicAugLag A b C σ y' S X`
over `Y` if and only if `y = spadmmStepY A b C σ X S`. -/
theorem isMinOn_conicAugLag_spadmmStepY_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 < σ)
    (X : Matrix.SymmFrobenius n) {S : Matrix.SymmFrobenius n} (hS : S ∈ ProperCone.psdCone n)
    (y : Y) :
    IsMinOn (fun y' : Y ↦ (ProperCone.psdCone n).conicAugLag A b C σ y' S X) Set.univ y ↔
      y = spadmmStepY A b C σ X S :=
  (ProperCone.psdCone n).isMinOn_conicAugLag_y_iff hsurj b C hσ X
    (by rwa [ProperCone.innerDual_psdCone]) y

/-- Unconditional Step-3 `argmin` characterization: when `A` is surjective and `0 < σ`, `y`
minimizes `y' ↦ (ProperCone.psdCone n).conicAugLag A b C σ y' (spadmmStepS A C σ X yHat) X` over
`Y` if and only if `y = spadmmStepY A b C σ X (spadmmStepS A C σ X yHat)`. -/
theorem isMinOn_conicAugLag_step3_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 < σ)
    (X : Matrix.SymmFrobenius n) (yHat y : Y) :
    IsMinOn (fun y' : Y ↦
      (ProperCone.psdCone n).conicAugLag A b C σ y' (spadmmStepS A C σ X yHat) X) Set.univ y ↔
      y = spadmmStepY A b C σ X (spadmmStepS A C σ X yHat) :=
  isMinOn_conicAugLag_spadmmStepY_iff hsurj b C hσ X
    (spadmmStepS_mem_psdCone A C hσ.le X yHat) y

/-- One full four-substep iteration of semi-proximal ADMM (`sPADMM`) on
`(X, y, S) : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n`. -/
noncomputable def spadmmStep (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ γ : ℝ)
    (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n :=
  (ProperCone.psdCone n).symAdmmStep A b C σ γ s

/-- Definitional wrapper equality for `Papers.arxiv_2105_14033.spadmmStep`. -/
lemma spadmmStep_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ γ : ℝ)
    (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    spadmmStep A b C σ γ s = (ProperCone.psdCone n).symAdmmStep A b C σ γ s := rfl

/-- Explicit four-step decomposition of `Papers.arxiv_2105_14033.spadmmStep` in terms of
`spadmmStepY`, `spadmmStepS`, and `spadmmStepX`. -/
@[grind =] theorem spadmmStep_eq_steps (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ γ : ℝ)
    (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    spadmmStep A b C σ γ s =
      let yHat := spadmmStepY A b C σ s.1 s.2.2
      let SNext := spadmmStepS A C σ s.1 yHat
      let yNext := spadmmStepY A b C σ s.1 SNext
      (spadmmStepX A C σ γ s.1 yNext SNext, yNext, SNext) := rfl

/-- At zero problem data `(b, C) = (0, 0)` and zero state `(0, 0, 0)`, `spadmmStep` fixes `0`. -/
@[simp] theorem spadmmStep_zero (A : Matrix.SymmFrobenius n →L[ℝ] Y) (σ γ : ℝ) :
    spadmmStep A 0 0 σ γ 0 = 0 := by
  change spadmmStep A 0 0 σ γ (0, 0, 0) = (0, 0, 0)
  simp [spadmmStep_eq_steps]

/-- Fixed-point characterization of `spadmmStep`: when `A` is surjective, `0 < σ`, and `γ ≠ 0`,
`spadmmStep A b C σ γ s = s` holds if and only if `IsSdpKKT A b C s.1 s.2.1 s.2.2`. -/
theorem spadmmStep_eq_self_iff_isSdpKKT {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (C : Matrix.SymmFrobenius n) {σ γ : ℝ}
    (hσ : 0 < σ) (hγ : γ ≠ 0) (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    spadmmStep A b C σ γ s = s ↔ IsSdpKKT A b C s.1 s.2.1 s.2.2 :=
  ((ProperCone.psdCone n).symAdmmStep_eq_self_iff_isConicAdmmKKT hsurj b C hσ hγ s).trans
    isConicAdmmKKT_psdCone_iff_isSdpKKT

/-- Iterate sequence `(X^k, y^k, S^k)` of semi-proximal ADMM (`sPADMM`) starting from `s₀`. -/
noncomputable def spadmmIter (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ γ : ℝ)
    (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) :
    Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n :=
  (ProperCone.psdCone n).symAdmmIter A b C σ γ s₀ k

/-- Definitional wrapper equality for `Papers.arxiv_2105_14033.spadmmIter`. -/
lemma spadmmIter_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n)
    (σ γ : ℝ) (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) :
    spadmmIter A b C σ γ s₀ k = (ProperCone.psdCone n).symAdmmIter A b C σ γ s₀ k := rfl

/-- Iterate representation `spadmmIter A b C σ γ s₀ k = (spadmmStep A b C σ γ)^[k] s₀`. -/
theorem spadmmIter_eq_iterate (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ γ : ℝ)
    (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) :
    spadmmIter A b C σ γ s₀ k = (spadmmStep A b C σ γ)^[k] s₀ := rfl

/-- Initial iterate `spadmmIter A b C σ γ s₀ 0 = s₀`. -/
@[simp, grind =] theorem spadmmIter_zero (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ γ : ℝ)
    (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    spadmmIter A b C σ γ s₀ 0 = s₀ := rfl

/-- One-step recurrence `spadmmIter A b C σ γ s₀ (k + 1) = spadmmStep ... (spadmmIter ... k)`. -/
theorem spadmmIter_succ (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n)
    (σ γ : ℝ) (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) :
    spadmmIter A b C σ γ s₀ (k + 1) = spadmmStep A b C σ γ (spadmmIter A b C σ γ s₀ k) :=
  (ProperCone.psdCone n).symAdmmIter_succ A b C σ γ s₀ k

/-- Intermediate predictor sequence `yHat^{k+1}` computed in the first substep of `sPADMM`. -/
noncomputable def spadmmYHatIter (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ γ : ℝ)
    (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) : Y :=
  (ProperCone.psdCone n).symAdmmYHatIter A b C σ γ s₀ k

/-- Definitional wrapper equality for `Papers.arxiv_2105_14033.spadmmYHatIter`. -/
lemma spadmmYHatIter_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n)
    (σ γ : ℝ) (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) :
    spadmmYHatIter A b C σ γ s₀ k = (ProperCone.psdCone n).symAdmmYHatIter A b C σ γ s₀ k := rfl

/-- Evaluation formula expressing `spadmmYHatIter` in terms of `spadmmStepY` and `spadmmIter`. -/
@[simp, grind =] theorem spadmmYHatIter_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ γ : ℝ)
    (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) :
    spadmmYHatIter A b C σ γ s₀ k =
      spadmmStepY A b C σ (spadmmIter A b C σ γ s₀ k).1 (spadmmIter A b C σ γ s₀ k).2.2 := rfl

/-- Explicit `S`-update recurrence `(spadmmIter ... (k + 1)).2.2 = spadmmStepS ...` along
`spadmmIter`. -/
theorem spadmmIter_succ_S (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n)
    (σ γ : ℝ) (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) :
    (spadmmIter A b C σ γ s₀ (k + 1)).2.2 =
      spadmmStepS A C σ (spadmmIter A b C σ γ s₀ k).1 (spadmmYHatIter A b C σ γ s₀ k) := by
  rw [spadmmIter_succ, spadmmStep_eq_steps, spadmmYHatIter_apply]

/-- Explicit `y`-update recurrence `(spadmmIter ... (k + 1)).2.1 = spadmmStepY ...` along
`spadmmIter`. -/
theorem spadmmIter_succ_y (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n)
    (σ γ : ℝ) (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) :
    (spadmmIter A b C σ γ s₀ (k + 1)).2.1 =
      spadmmStepY A b C σ (spadmmIter A b C σ γ s₀ k).1 (spadmmIter A b C σ γ s₀ (k + 1)).2.2 := by
  rw [spadmmIter_succ_S, spadmmIter_succ, spadmmStep_eq_steps, spadmmYHatIter_apply]

/-- Explicit `X`-multiplier recurrence `(spadmmIter ... (k + 1)).1 = spadmmStepX ...` along
`spadmmIter`. -/
theorem spadmmIter_succ_X (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n)
    (σ γ : ℝ) (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) (k : ℕ) :
    (spadmmIter A b C σ γ s₀ (k + 1)).1 =
      spadmmStepX A C σ γ (spadmmIter A b C σ γ s₀ k).1
        (spadmmIter A b C σ γ s₀ (k + 1)).2.1 (spadmmIter A b C σ γ s₀ (k + 1)).2.2 := by
  rw [spadmmIter_succ_y, spadmmIter_succ_S, spadmmIter_succ, spadmmStep_eq_steps,
    spadmmYHatIter_apply]

/-- For `0 ≤ σ` and `1 ≤ k`, the dual slack iterate `(spadmmIter A b C σ γ s₀ k).2.2` belongs to
`ProperCone.psdCone n` for any initial state `s₀`. -/
theorem spadmmIter_S_mem_psdCone_of_one_le (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 ≤ σ) (γ : ℝ)
    (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) {k : ℕ} (hk : 1 ≤ k) :
    (spadmmIter A b C σ γ s₀ k).2.2 ∈ ProperCone.psdCone n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [spadmmIter_succ_S]; exact spadmmStepS_mem_psdCone A C hσ _ _

/-- For `0 ≤ σ` and `s₀.2.2 ∈ ProperCone.psdCone n`, every dual slack iterate
`(spadmmIter A b C σ γ s₀ k).2.2` belongs to `ProperCone.psdCone n`. -/
theorem spadmmIter_S_mem_psdCone_of_init (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 ≤ σ) (γ : ℝ)
    {s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n}
    (hs₀ : s₀.2.2 ∈ ProperCone.psdCone n) (k : ℕ) :
    (spadmmIter A b C σ γ s₀ k).2.2 ∈ ProperCone.psdCone n := by
  cases k with
  | zero => simpa only [spadmmIter_zero] using hs₀
  | succ m => exact spadmmIter_S_mem_psdCone_of_one_le A b C hσ γ s₀ (Nat.succ_pos m)

end SpadmmFullIteration

section SpadmmWarmStart

variable {n Y : Type*} [Fintype n]

/-- Warm-start output map `s ↦ ((ProperCone.psdCone n).proj s.1, s.2.1, s.2.2)` projecting the
primal `sPADMM` iterate onto `ProperCone.psdCone n` while preserving `(y, S)`. -/
noncomputable def spadmmWarmStart (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n :=
  ((ProperCone.psdCone n).proj s.1, s.2.1, s.2.2)

/-- Definitional formula for `Papers.arxiv_2105_14033.spadmmWarmStart`. -/
lemma spadmmWarmStart_def (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    spadmmWarmStart s = ((ProperCone.psdCone n).proj s.1, s.2.1, s.2.2) := rfl

/-- First component of `spadmmWarmStart s` as `(ProperCone.psdCone n).proj s.1`. -/
lemma spadmmWarmStart_fst_eq_proj (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    (spadmmWarmStart s).1 = (ProperCone.psdCone n).proj s.1 := rfl

/-- First component of `spadmmWarmStart s` equals the positive spectral part `s.1.posPart`. -/
@[simp, grind =] lemma spadmmWarmStart_fst
    (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    (spadmmWarmStart s).1 = s.1.posPart := ProperCone.psdCone_proj_eq_posPart s.1

/-- Second (`Y × Matrix.SymmFrobenius n`) component of `spadmmWarmStart s` equals `s.2`. -/
@[simp, grind =] lemma spadmmWarmStart_snd
    (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) : (spadmmWarmStart s).2 = s.2 := rfl

/-- The primal component `(spadmmWarmStart s).1` always belongs to `ProperCone.psdCone n`. -/
theorem spadmmWarmStart_fst_mem_psdCone
    (s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    (spadmmWarmStart s).1 ∈ ProperCone.psdCone n := (ProperCone.psdCone n).proj_mem s.1

/-- When `s.1 ∈ ProperCone.psdCone n`, `spadmmWarmStart s` equals `s`. -/
theorem spadmmWarmStart_eq_self_of_mem {s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n}
    (hX : s.1 ∈ ProperCone.psdCone n) : spadmmWarmStart s = s := by
  rcases s with ⟨X, y, S⟩; rw [spadmmWarmStart_def, (ProperCone.psdCone n).proj_of_mem hX]

/-- At `(0, 0, 0)`, `spadmmWarmStart` evaluates to `(0, 0, 0)`. -/
@[simp] lemma spadmmWarmStart_zero [Zero Y] :
    spadmmWarmStart (0 : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) = 0 :=
  spadmmWarmStart_eq_self_of_mem (ProperCone.psdCone n).zero_mem

/-- Continuity of `spadmmWarmStart` on `Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n`. -/
theorem continuous_spadmmWarmStart [TopologicalSpace Y] :
    Continuous (spadmmWarmStart (n := n) (Y := Y)) :=
  ((ProperCone.psdCone n).continuous_proj.comp continuous_fst).prodMk continuous_snd

end SpadmmWarmStart

section SpadmmWarmStartIter

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- For `0 ≤ σ` and `1 ≤ k`, both matrix components of
`spadmmWarmStart (spadmmIter A b C σ γ s₀ k)` lie in `ProperCone.psdCone n`. -/
theorem spadmmWarmStart_spadmmIter_mem_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 ≤ σ) (γ : ℝ)
    (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) {k : ℕ} (hk : 1 ≤ k) :
    (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).1 ∈ ProperCone.psdCone n ∧
      (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).2.2 ∈ ProperCone.psdCone n :=
  ⟨spadmmWarmStart_fst_mem_psdCone _, spadmmIter_S_mem_psdCone_of_one_le A b C hσ γ s₀ hk⟩

/-- For `0 ≤ σ` and `s₀.2.2 ∈ ProperCone.psdCone n`, both matrix components of
`spadmmWarmStart (spadmmIter A b C σ γ s₀ k)` lie in `ProperCone.psdCone n` for all `k : ℕ`. -/
theorem spadmmWarmStart_spadmmIter_mem_psdCone_of_init (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 ≤ σ) (γ : ℝ)
    {s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n}
    (hs₀ : s₀.2.2 ∈ ProperCone.psdCone n) (k : ℕ) :
    (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).1 ∈ ProperCone.psdCone n ∧
      (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).2.2 ∈ ProperCone.psdCone n :=
  ⟨spadmmWarmStart_fst_mem_psdCone _, spadmmIter_S_mem_psdCone_of_init A b C hσ γ hs₀ k⟩

/-- When initialized at `(0, 0, 0)` with `0 ≤ σ`, both matrix components of
`spadmmWarmStart (spadmmIter A b C σ γ (0, 0, 0) k)` lie in `ProperCone.psdCone n` for every
`k : ℕ` (including `k = 0`). -/
theorem spadmmWarmStart_spadmmIter_zero_init_mem_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (b : Y) (C : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 ≤ σ) (γ : ℝ) (k : ℕ) :
    (spadmmWarmStart (spadmmIter A b C σ γ (0, 0, 0) k)).1 ∈ ProperCone.psdCone n ∧
      (spadmmWarmStart (spadmmIter A b C σ γ (0, 0, 0) k)).2.2 ∈ ProperCone.psdCone n :=
  spadmmWarmStart_spadmmIter_mem_psdCone_of_init A b C hσ γ (ProperCone.psdCone n).zero_mem k

end SpadmmWarmStartIter

section RankOneLiftBasic

variable {E n : Type*}

/-- Heuristic rank-one primal lift initialization `X⁰ = v(x⁰) v(x⁰)ᵀ` formed from a lifting map
`v : E → EuclideanSpace ℝ n` and a candidate point `x₀ : E`. -/
def rankOneLiftInit (v : E → EuclideanSpace ℝ n) (x₀ : E) : Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.outerSelf (v x₀)

/-- Definitional function equality for `Papers.arxiv_2105_14033.rankOneLiftInit`. -/
lemma rankOneLiftInit_def (v : E → EuclideanSpace ℝ n) :
    rankOneLiftInit v = fun x₀ ↦ Matrix.SymmFrobenius.outerSelf (v x₀) := rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.rankOneLiftInit`. -/
@[simp, grind =] lemma rankOneLiftInit_apply (v : E → EuclideanSpace ℝ n) (x₀ : E) :
    rankOneLiftInit v x₀ = Matrix.SymmFrobenius.outerSelf (v x₀) := rfl

end RankOneLiftBasic

section RankOneLiftFeasible

variable {E n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every rank-one lift `rankOneLiftInit v x₀` belongs to `ProperCone.psdCone n`. -/
theorem rankOneLiftInit_mem_psdCone (v : E → EuclideanSpace ℝ n) (x₀ : E) :
    rankOneLiftInit v x₀ ∈ ProperCone.psdCone n :=
  ProperCone.outerSelf_mem_psdCone (v x₀)

/-- `rankOneLiftInit v x₀` belongs to `(ProperCone.psdCone n).primalFeasible A b` if and only if
`A (Matrix.SymmFrobenius.outerSelf (v x₀)) = b`. -/
theorem rankOneLiftInit_mem_primalFeasible_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    (v : E → EuclideanSpace ℝ n) (x₀ : E) :
    rankOneLiftInit v x₀ ∈ (ProperCone.psdCone n).primalFeasible A b ↔
      A (Matrix.SymmFrobenius.outerSelf (v x₀)) = b := by
  rw [ProperCone.mem_primalFeasible_iff, and_iff_right (rankOneLiftInit_mem_psdCone v x₀),
    rankOneLiftInit_apply]

/-- When `A (Matrix.SymmFrobenius.outerSelf (v x₀)) = b`, `rankOneLiftInit v x₀` is primal
feasible for `(ProperCone.psdCone n, A, b)`. -/
theorem rankOneLiftInit_mem_primalFeasible {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {v : E → EuclideanSpace ℝ n} {x₀ : E}
    (hA : A (Matrix.SymmFrobenius.outerSelf (v x₀)) = b) :
    rankOneLiftInit v x₀ ∈ (ProperCone.psdCone n).primalFeasible A b :=
  (rankOneLiftInit_mem_primalFeasible_iff v x₀).mpr hA

/-- When `A (outerSelf (v x₀)) = b` and `inner ℝ C (outerSelf (v x₀)) = p x₀`, `rankOneLiftInit`
is primal feasible with SDP objective `p x₀` and bounds `primalOptVal A b C` above by `p x₀`. -/
theorem primalOptVal_le_of_rankOneLiftInit {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {v : E → EuclideanSpace ℝ n} {p : E → ℝ} {x₀ : E}
    (hA : A (Matrix.SymmFrobenius.outerSelf (v x₀)) = b)
    (hp : inner ℝ C (Matrix.SymmFrobenius.outerSelf (v x₀)) = p x₀) :
    rankOneLiftInit v x₀ ∈ (ProperCone.psdCone n).primalFeasible A b ∧
      inner ℝ C (rankOneLiftInit v x₀) = p x₀ ∧
      (ProperCone.psdCone n).primalOptVal A b C ≤ (p x₀ : EReal) := by
  have hfeas := rankOneLiftInit_mem_primalFeasible hA
  have hobj : inner ℝ C (rankOneLiftInit v x₀) = p x₀ := by rwa [rankOneLiftInit_apply]
  exact ⟨hfeas, hobj, hobj ▸ ProperCone.primalOptVal_le_of_mem hfeas⟩

/-- Tight-relaxation optimality characterization: when `A (outerSelf (v x₀)) = b` and
`inner ℝ C (outerSelf (v x₀)) = p x₀`, `rankOneLiftInit v x₀` is primal optimal for
`(ProperCone.psdCone n, A, b, C)` if and only if `(ProperCone.psdCone n).primalOptVal A b C`
equals `(p x₀ : EReal)`. -/
theorem isPrimalOptimal_rankOneLiftInit_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {v : E → EuclideanSpace ℝ n} {p : E → ℝ} {x₀ : E}
    (hA : A (Matrix.SymmFrobenius.outerSelf (v x₀)) = b)
    (hp : inner ℝ C (Matrix.SymmFrobenius.outerSelf (v x₀)) = p x₀) :
    (ProperCone.psdCone n).IsPrimalOptimal A b C (rankOneLiftInit v x₀) ↔
      (ProperCone.psdCone n).primalOptVal A b C = (p x₀ : EReal) := by
  rw [ProperCone.isPrimalOptimal_iff_primalOptVal_eq,
    and_iff_right (rankOneLiftInit_mem_primalFeasible hA), rankOneLiftInit_apply, hp]

end RankOneLiftFeasible

/-! ### 3. Global convergence of SDP `sPADMM` for `γ ∈ (0, 2)` -/

section RelKKTContinuity

variable {n Y : Type*} [Fintype n]

/-- Continuity of `X ↦ sdpRelPrimalRes A b X`. -/
theorem continuous_sdpRelPrimalRes [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) :
    Continuous (sdpRelPrimalRes A b) := by
  have hfun : sdpRelPrimalRes A b = fun X ↦ ‖A X - b‖ / (1 + ‖b‖) :=
    funext (sdpRelPrimalRes_def A b)
  rw [hfun]
  exact (continuous_norm.comp (A.continuous.sub continuous_const)).div_const _

/-- Joint continuity of `p ↦ sdpRelGapRes b C p.1 p.2` on `Matrix.SymmFrobenius n × Y`. -/
theorem continuous_sdpRelGapRes [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (b : Y) (C : Matrix.SymmFrobenius n) :
    Continuous (fun p : Matrix.SymmFrobenius n × Y ↦ sdpRelGapRes b C p.1 p.2) := by
  simp_rw [sdpRelGapRes_def]
  refine Continuous.div
    (continuous_abs.comp ((continuous_const.inner continuous_fst).sub
      (continuous_const.inner continuous_snd)))
    (((continuous_const.add (continuous_abs.comp (continuous_const.inner continuous_fst))).add
      (continuous_abs.comp (continuous_const.inner continuous_snd))))
    fun p ↦ (sdpRelGapRes_denom_pos b C p.1 p.2).ne'

/-- Joint continuity of `p ↦ sdpRelDualRes A C p.1 p.2` on `Y × Matrix.SymmFrobenius n`. -/
theorem continuous_sdpRelDualRes [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : Matrix.SymmFrobenius n →L[ℝ] Y) (C : Matrix.SymmFrobenius n) :
    Continuous (fun p : Y × Matrix.SymmFrobenius n ↦ sdpRelDualRes A C p.1 p.2) := by
  simp_rw [sdpRelDualRes_def]
  exact (continuous_norm.comp
    (((A.adjoint.continuous.comp continuous_fst).add continuous_snd).sub
      continuous_const)).div_const _

/-- Joint continuity of `s ↦ sdpRelKKTRes A b C s.1 s.2.1 s.2.2` on
`Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n`. -/
theorem continuous_sdpRelKKTRes [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (C : Matrix.SymmFrobenius n) :
    Continuous (fun s : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n ↦
      sdpRelKKTRes A b C s.1 s.2.1 s.2.2) := by
  simp_rw [sdpRelKKTRes_def]
  refine ((continuous_sdpRelPrimalRes A b).comp continuous_fst).max ?_
  exact ((continuous_sdpRelDualRes A C).comp continuous_snd).max
    ((continuous_sdpRelGapRes b C).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

end RelKKTContinuity

section GlobalConvergence

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- **Global convergence of SDP `sPADMM` for `γ ∈ (0, 2)`**: if `A` is surjective, `0 < σ`,
`0 < γ < 2`, and a standard-form SDP KKT triple exists, then from any initial state `s₀` there
exists a KKT solution `(XStar, yStar, SStar)` to which `spadmmIter`, `spadmmYHatIter`, and
`spadmmWarmStart ∘ spadmmIter` converge, with `sdpRelKKTRes` along the warm-start trajectory
converging to `0`. -/
theorem tendsto_spadmmIter {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (C : Matrix.SymmFrobenius n) {σ γ : ℝ}
    (hσ : 0 < σ) (hγ₀ : 0 < γ) (hγ₂ : γ < 2)
    (hkkt_ex : ∃ X₀ y₀ S₀, IsSdpKKT A b C X₀ y₀ S₀)
    (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    ∃ (XStar : Matrix.SymmFrobenius n) (yStar : Y) (SStar : Matrix.SymmFrobenius n),
      IsSdpKKT A b C XStar yStar SStar ∧
        (ProperCone.psdCone n).IsPrimalOptimal A b C XStar ∧
        (ProperCone.psdCone n).IsDualOptimal A b C yStar ∧
        (ProperCone.psdCone n).primalOptVal A b C = (ProperCone.psdCone n).dualOptVal A b C ∧
        Tendsto (spadmmIter A b C σ γ s₀) atTop (𝓝 (XStar, yStar, SStar)) ∧
        Tendsto (spadmmYHatIter A b C σ γ s₀) atTop (𝓝 yStar) ∧
        Tendsto (fun k ↦ spadmmWarmStart (spadmmIter A b C σ γ s₀ k)) atTop
          (𝓝 (XStar, yStar, SStar)) ∧
        Tendsto (fun k ↦ sdpRelKKTRes A b C
          (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).1
          (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).2.1
          (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).2.2) atTop (𝓝 0) := by
  obtain ⟨X₀, y₀, S₀, hkkt₀⟩ := hkkt_ex
  obtain ⟨XStar, yStar, SStar, hkktC, hP, hD, hgap, hconv, hyHat, _⟩ :=
    (ProperCone.psdCone n).tendsto_symAdmmIter hsurj b C hσ hγ₀ hγ₂
      ⟨X₀, y₀, S₀, isConicAdmmKKT_psdCone_iff_isSdpKKT.mpr hkkt₀⟩ s₀
  have hkkt : IsSdpKKT A b C XStar yStar SStar := isConicAdmmKKT_psdCone_iff_isSdpKKT.mp hkktC
  have hconv' : Tendsto (spadmmIter A b C σ γ s₀) atTop (𝓝 (XStar, yStar, SStar)) := hconv
  have hyHat' : Tendsto (spadmmYHatIter A b C σ γ s₀) atTop (𝓝 yStar) := hyHat
  have hwarm_lim : spadmmWarmStart (XStar, yStar, SStar) = (XStar, yStar, SStar) :=
    spadmmWarmStart_eq_self_of_mem hkkt.2.2.2.1
  have hwarm : Tendsto (fun k ↦ spadmmWarmStart (spadmmIter A b C σ γ s₀ k)) atTop
      (𝓝 (XStar, yStar, SStar)) := by
    simpa only [Function.comp_def, hwarm_lim] using
      continuous_spadmmWarmStart.continuousAt.tendsto.comp hconv'
  have hres_star : sdpRelKKTRes A b C XStar yStar SStar = 0 :=
    (sdpRelKKTRes_eq_zero_iff_isSdpKKT hkkt.2.2.2.1 hkkt.2.2.2.2).mpr hkkt
  have hres : Tendsto (fun k ↦ sdpRelKKTRes A b C
      (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).1
      (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).2.1
      (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).2.2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hres_star] using
      (continuous_sdpRelKKTRes A b C).continuousAt.tendsto.comp hwarm
  exact ⟨XStar, yStar, SStar, hkkt, hP, hD, hgap, hconv', hyHat', hwarm, hres⟩

/-- **Slater-guaranteed global convergence of SDP `sPADMM` for `γ ∈ (0, 2)`**: under surjectivity
of `A`, primal Slater strict feasibility, and dual Slater strict feasibility, `spadmmIter`,
`spadmmYHatIter`, and `spadmmWarmStart ∘ spadmmIter` converge from any initial state `s₀` to a
standard-form SDP KKT triple `(XStar, yStar, SStar)` with `sdpRelKKTRes → 0`. -/
theorem tendsto_spadmmIter_of_slater {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    (hsurj : Function.Surjective A) {b : Y} {C : Matrix.SymmFrobenius n} {σ γ : ℝ}
    (hσ : 0 < σ) (hγ₀ : 0 < γ) (hγ₂ : γ < 2)
    (hP : (ProperCone.psdCone n).HasPrimalSlater A b)
    (hD : (ProperCone.psdCone n).HasDualSlater A C)
    (s₀ : Matrix.SymmFrobenius n × Y × Matrix.SymmFrobenius n) :
    ∃ (XStar : Matrix.SymmFrobenius n) (yStar : Y) (SStar : Matrix.SymmFrobenius n),
      IsSdpKKT A b C XStar yStar SStar ∧
        (ProperCone.psdCone n).IsPrimalOptimal A b C XStar ∧
        (ProperCone.psdCone n).IsDualOptimal A b C yStar ∧
        (ProperCone.psdCone n).primalOptVal A b C = (ProperCone.psdCone n).dualOptVal A b C ∧
        Tendsto (spadmmIter A b C σ γ s₀) atTop (𝓝 (XStar, yStar, SStar)) ∧
        Tendsto (spadmmYHatIter A b C σ γ s₀) atTop (𝓝 yStar) ∧
        Tendsto (fun k ↦ spadmmWarmStart (spadmmIter A b C σ γ s₀ k)) atTop
          (𝓝 (XStar, yStar, SStar)) ∧
        Tendsto (fun k ↦ sdpRelKKTRes A b C
          (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).1
          (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).2.1
          (spadmmWarmStart (spadmmIter A b C σ γ s₀ k)).2.2) atTop (𝓝 0) :=
  tendsto_spadmmIter hsurj b C hσ hγ₀ hγ₂ (exists_isSdpKKT_of_slater hP hD) s₀

end GlobalConvergence

/-! ### 4. Nontrivial `Fin 2` SDP witnesses -/

section FinTwoWitnesses

private lemma eq_of_isSdpKKT_finTwoTrace {X : Matrix.SymmFrobenius (Fin 2)}
    {y : EuclideanSpace ℝ (Fin 1)} {S : Matrix.SymmFrobenius (Fin 2)}
    (hkkt : IsSdpKKT (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
      finTwoDiagCost X y S) :
    X = Matrix.SymmFrobenius.symmSingle 0 0 ∧
      y = (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∧
      S = Matrix.SymmFrobenius.symmSingle 1 1 := by
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  have hmul0 := hkkt.toMatrix_mul_eq_zero
  rw [isSdpKKT_iff] at hkkt
  rcases hkkt with ⟨hAX, hAdj, hcompl, hXpsd, hSpsd⟩
  have htr : X.toMatrix 0 0 + X.toMatrix 1 1 = 1 := by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hAX
    simpa only [sdpConstraintOp_ofLp_apply, finTwoTraceFamily_apply, inner_add_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_left, Matrix.cons_val_zero] using h0
  have hS_eq : S = (1 - y.ofLp 0) • E₀ + (2 - y.ofLp 0) • E₁ := by
    have hAdj' := hAdj
    rw [adjoint_sdpConstraintOp, Fin.sum_univ_one, finTwoTraceFamily_apply,
      finTwoDiagCost_def] at hAdj'
    change y.ofLp 0 • (E₀ + E₁) + S = E₀ + (2 : ℝ) • E₁ at hAdj'
    calc S = (E₀ + (2 : ℝ) • E₁) - y.ofLp 0 • (E₀ + E₁) := eq_sub_of_add_eq' hAdj'
      _ = (1 - y.ofLp 0) • E₀ + (2 - y.ofLp 0) • E₁ := by module
  have hX00_nn : 0 ≤ X.toMatrix 0 0 := by
    rw [← Matrix.SymmFrobenius.inner_symmSingle_self_left]
    exact ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.symmSingle_self_mem_psdCone 0) hXpsd
  have hX11_nn : 0 ≤ X.toMatrix 1 1 := by
    rw [← Matrix.SymmFrobenius.inner_symmSingle_self_left]
    exact ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.symmSingle_self_mem_psdCone 1) hXpsd
  have hS00_nn : 0 ≤ 1 - y.ofLp 0 := by
    have h0 : 0 ≤ inner ℝ E₀ S :=
      ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.symmSingle_self_mem_psdCone 0) hSpsd
    rw [hS_eq, inner_add_right, inner_smul_right, inner_smul_right,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_left] at h0
    simp only [E₀, E₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at h0
    norm_num at h0
    linarith
  have hcompl' : (1 - y.ofLp 0) * X.toMatrix 0 0 + (2 - y.ofLp 0) * X.toMatrix 1 1 = 0 := by
    rw [real_inner_comm, hS_eq, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_left] at hcompl
    exact hcompl
  have h2y_pos : 0 < 2 - y.ofLp 0 := by linarith
  have hterm0_nn : 0 ≤ (1 - y.ofLp 0) * X.toMatrix 0 0 := mul_nonneg hS00_nn hX00_nn
  have hterm1_nn : 0 ≤ (2 - y.ofLp 0) * X.toMatrix 1 1 := mul_nonneg h2y_pos.le hX11_nn
  have hX11 : X.toMatrix 1 1 = 0 :=
    (mul_eq_zero.mp (by linarith : (2 - y.ofLp 0) * X.toMatrix 1 1 = 0)).resolve_left h2y_pos.ne'
  have hX00 : X.toMatrix 0 0 = 1 := by linarith
  have hy0 : y.ofLp 0 = 1 := by
    have h0 : (1 - y.ofLp 0) * X.toMatrix 0 0 = 0 := by linarith
    rw [hX00, mul_one] at h0
    linarith
  have hy : y = !₂[1] := by ext i; fin_cases i; exact hy0
  have hS : S = E₁ := by rw [hS_eq, hy0]; norm_num
  have hX01 : X.toMatrix 0 1 = 0 := by
    have h01 := congrFun (congrFun hmul0 0) 1
    rw [hS, Matrix.mul_apply, Fin.sum_univ_two] at h01
    simp only [E₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Matrix.zero_apply] at h01
    norm_num at h01
    exact h01
  have hX10 : X.toMatrix 1 0 = 0 := (X.toMatrix_apply_comm 1 0).trans hX01
  have hX : X = E₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply, hX00, hX01, hX10, hX11]
  exact ⟨hX, hy, hS⟩

/-- Active `Fin 2` SDP `sPADMM` convergence witness with extended step length
`γ = 7 / 4 ∈ ((1 + √5) / 2, 2)` and initialization `(0, 0, 0)`: `spadmmIter` and
`spadmmWarmStart ∘ spadmmIter` converge to `(symmSingle 0 0, !₂[1], symmSingle 1 1)`,
`spadmmYHatIter` converges to `!₂[1]`, and `sdpRelKKTRes` converges to `0`. -/
theorem finTwo_spadmm_extended_gamma_witness :
    let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let C := finTwoDiagCost; let γ : ℝ := 7 / 4
    let XStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    (1 + Real.sqrt 5) / 2 < γ ∧ γ < 2 ∧
      (∀ k : ℕ,
        (spadmmWarmStart (spadmmIter A b C 1 γ (0, 0, 0) k)).1 ∈ ProperCone.psdCone (Fin 2) ∧
        (spadmmWarmStart (spadmmIter A b C 1 γ (0, 0, 0) k)).2.2 ∈ ProperCone.psdCone (Fin 2)) ∧
      Tendsto (spadmmIter A b C 1 γ (0, 0, 0)) atTop (𝓝 (XStar, b, SStar)) ∧
      Tendsto (spadmmYHatIter A b C 1 γ (0, 0, 0)) atTop (𝓝 b) ∧
      Tendsto (fun k ↦ spadmmWarmStart (spadmmIter A b C 1 γ (0, 0, 0) k)) atTop
        (𝓝 (XStar, b, SStar)) ∧
      Tendsto (fun k ↦ sdpRelKKTRes A b C
        (spadmmWarmStart (spadmmIter A b C 1 γ (0, 0, 0) k)).1
        (spadmmWarmStart (spadmmIter A b C 1 γ (0, 0, 0) k)).2.1
        (spadmmWarmStart (spadmmIter A b C 1 γ (0, 0, 0) k)).2.2) atTop (𝓝 0) := by
  let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let C := finTwoDiagCost; let γ : ℝ := 7 / 4
  have hsqrt : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hγ_gt : (1 + Real.sqrt 5) / 2 < γ := by dsimp only [γ]; linarith
  have hγ_lt : γ < 2 := by dsimp only [γ]; norm_num
  obtain ⟨hsurj, hP, hD, _, _⟩ := finTwo_sdp_kkt_and_slater_witness
  obtain ⟨XLim, yLim, SLim, hkktLim, _, _, _, hconv, hyHat, hwarm, hres⟩ :=
    tendsto_spadmmIter_of_slater hsurj one_pos (by dsimp only [γ]; norm_num) hγ_lt hP hD (0, 0, 0)
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_isSdpKKT_finTwoTrace hkktLim
  exact ⟨hγ_gt, hγ_lt, spadmmWarmStart_spadmmIter_zero_init_mem_psdCone A b C zero_le_one γ,
    hconv, hyHat, hwarm, hres⟩

/-- Negative witness on the `Fin 2` trace-constrained SDP: `(0, 0, 0)` is neither a fixed point of
`spadmmStep` (for any `0 < σ` and `γ ≠ 0`), nor an augmented-Lagrangian saddle point, nor a KKT
triple, and has strictly positive `sdpRelKKTRes`. -/
theorem finTwo_spadmm_zero_not_fixedPoint_witness :
    let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let C := finTwoDiagCost
    ¬ IsSdpKKT A b C 0 0 0 ∧
      ¬ (ProperCone.psdCone (Fin 2)).IsConicAugLagSaddle A b C 1 0 0 0 ∧
      spadmmStep A b C 1 (7 / 4) (0, 0, 0) ≠ (0, 0, 0) ∧
      0 < sdpRelKKTRes A b C 0 0 0 := by
  let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let C := finTwoDiagCost
  obtain ⟨hsurj, _, _, _, _⟩ := finTwo_sdp_kkt_and_slater_witness
  have hnot_kkt : ¬ IsSdpKKT A b C 0 0 0 := by
    intro hkkt
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hkkt.1
    rw [map_zero] at h0
    simp only [b, WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero, zero_ne_one] at h0
  have hnot_saddle : ¬ (ProperCone.psdCone (Fin 2)).IsConicAugLagSaddle A b C 1 0 0 0 :=
    mt (isConicAugLagSaddle_psdCone_iff_isSdpKKT zero_le_one).mp hnot_kkt
  have hnot_fix : spadmmStep A b C 1 (7 / 4) (0, 0, 0) ≠ (0, 0, 0) :=
    mt (spadmmStep_eq_self_iff_isSdpKKT hsurj b C one_pos (by norm_num) (0, 0, 0)).mp hnot_kkt
  have hpos_res : 0 < sdpRelKKTRes A b C 0 0 0 :=
    lt_of_le_of_ne (sdpRelKKTRes_nonneg A b C 0 0 0) fun h0 ↦ hnot_kkt <|
      (sdpRelKKTRes_eq_zero_iff_isSdpKKT (ProperCone.psdCone (Fin 2)).zero_mem
        (ProperCone.psdCone (Fin 2)).zero_mem).mp h0.symm
  exact ⟨hnot_kkt, hnot_saddle, hnot_fix, hpos_res⟩

/-- Active and negative `Fin 2` witnesses for `rankOneLiftInit`: lifting `!₂[1, 0]` via `id` yields
the primal-optimal rank-one solution `symmSingle 0 0`, whereas lifting `!₂[0, 1]` yields a
primal-feasible rank-one matrix `symmSingle 1 1` that is not primal optimal. -/
theorem finTwo_rankOneLiftInit_witness :
    let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let C := finTwoDiagCost
    let xOpt : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let xSub : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    rankOneLiftInit id xOpt = Matrix.SymmFrobenius.symmSingle 0 0 ∧
      rankOneLiftInit id xOpt ∈ (ProperCone.psdCone (Fin 2)).primalFeasible A b ∧
      (ProperCone.psdCone (Fin 2)).IsPrimalOptimal A b C (rankOneLiftInit id xOpt) ∧
      rankOneLiftInit id xSub = Matrix.SymmFrobenius.symmSingle 1 1 ∧
      rankOneLiftInit id xSub ∈ (ProperCone.psdCone (Fin 2)).primalFeasible A b ∧
      ¬ (ProperCone.psdCone (Fin 2)).IsPrimalOptimal A b C (rankOneLiftInit id xSub) := by
  let A := sdpConstraintOp finTwoTraceFamily; let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let C := finTwoDiagCost
  let xOpt : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let xSub : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  obtain ⟨_, _, _, hkkt, _⟩ := finTwo_sdp_kkt_and_slater_witness
  have hxOpt_eq : rankOneLiftInit id xOpt = Matrix.SymmFrobenius.symmSingle 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [xOpt, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hxSub_eq : rankOneLiftInit id xSub = Matrix.SymmFrobenius.symmSingle 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [xSub, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hxOpt_opt :
      (ProperCone.psdCone (Fin 2)).IsPrimalOptimal A b C (rankOneLiftInit id xOpt) :=
    hxOpt_eq ▸ hkkt.isPrimalOptimal
  have hxSub_feas : rankOneLiftInit id xSub ∈ (ProperCone.psdCone (Fin 2)).primalFeasible A b := by
    rw [hxSub_eq, ProperCone.mem_primalFeasible_iff]
    refine ⟨ProperCone.symmSingle_self_mem_psdCone 1, ?_⟩
    ext i; fin_cases i
    simp only [A, b, sdpConstraintOp_ofLp_apply, finTwoTraceFamily_apply, inner_add_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    norm_num
  have hxSub_not_opt :
      ¬ (ProperCone.psdCone (Fin 2)).IsPrimalOptimal A b C (rankOneLiftInit id xSub) := by
    intro hopt
    have hle := hopt.2 (Matrix.SymmFrobenius.symmSingle 0 0) hkkt.primalFeasible
    rw [hxSub_eq] at hle
    simp only [C, inner_finTwoDiagCost_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at hle
    norm_num at hle
  exact ⟨hxOpt_eq, hxOpt_opt.1, hxOpt_opt, hxSub_eq, hxSub_feas, hxSub_not_opt⟩

end FinTwoWitnesses

end Papers.arxiv_2105_14033

