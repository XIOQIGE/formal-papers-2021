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

public import PaperLib.Optimization.FirstOrder.SafeguardedLBFGS
public import Papers.arxiv_2105_14033.IPGM
public import Papers.arxiv_2105_14033.ProjectionSgsApg

/-!
# Phase-Two Modified L-BFGS Projection Method and Connection to the Original SDP

This module formalizes Phase Two of the projection subproblem solver (modified limited-memory
BFGS) and the exact bridge connecting the projection SDP solution back to Step 1 of the inexact
projected gradient method (`alg-iPGM` / `alg-iPGMnlp`) in Yang, Liang, Carlone, and Toh
(*STRIDE*, `arXiv:2105.14033`) over `Matrix.SymmFrobenius n` and `ProperCone.psdCone n`:

1. **Moreau-reduced unconstrained dual objective $\phi(\xi)$**: specialization of the partial
   minimizer `sdpProjDualW`, Moreau-reduced dual objective `sdpProjDualPhi`, and exact Fréchet
   gradient `sdpProjDualGrad`; Moreau decomposition `sdpProjDualW_add_eq_proj`, PSD cone
   membership and complementarity, partial minimization optimality
   (`sdpProjDualPhi_eq_min_smooth`), exact Fréchet differentiability
   (`hasGradientAt_sdpProjDualPhi`), convexity, continuous Lipschitz gradient, global minimizer
   characterization (`isMinOn_sdpProjDualPhi_iff_grad_eq_zero`), and projection KKT recovery
   (`isConicProjKKT_of_isMinOn_sdpProjDualPhi`).
2. **Modified L-BFGS algorithm and global convergence**: constructive modified L-BFGS trajectory
   `sdpProjLbfgsIter` and guarded inverse-Hessian approximation `sdpProjLbfgsOp` seeded at
   `ContinuousLinearMap.id ℝ Y`, strict SPD guarantee (`isSPD_sdpProjLbfgsOp`), strict descent and
   Armijo line-search well-definedness (`sdpProjLbfgs_well_defined`), and full global convergence
   under nonsingularity of $\mathcal{A}\mathcal{A}^*$ and primal Slater
   (`thm_convergence_lbfgs`, `thm_convergence_lbfgs_iter`): step well-definedness, sublevel
   compactness and sequence boundedness, existence and global optimality + KKT recovery of every
   accumulation point, and full-sequence gradient-norm and objective convergence.
3. **Connection between the projection SDP and the original SDP**: reconstruction maps
   `projToIpgmPrimal`, `projToIpgmDualY`, and `projToIpgmDualS` at `Z = XPrev - σ • C`, exact
   primal/dual stationarity (`projToIpgm_stationarity`), complementarity
   (`projToIpgm_compl_slack`), primal residual identification with `sdpProjDualGrad`
   (`projToIpgm_primal_residual_eq_grad`), the main bridge theorem
   `isIpgmStep_of_projDual_grad_le`, and end-to-end finite-iteration L-BFGS termination to an
   inexact projected gradient step (`exists_lbfgs_iterate_isIpgmStep`).
4. **Non-vacuity `Fin 2` witness**: concrete trace-constrained `2 × 2` SDP instance verifying
   `thm_convergence_lbfgs_iter`, `exists_lbfgs_iterate_isIpgmStep`, and exact `IsIpgmStep`
   satisfaction.

## Main declarations

- `Papers.arxiv_2105_14033.sdpProjDualW`, `Papers.arxiv_2105_14033.sdpProjDualPhi`,
  `Papers.arxiv_2105_14033.sdpProjDualGrad`,
  `Papers.arxiv_2105_14033.sdpProjDualW_add_eq_proj`,
  `Papers.arxiv_2105_14033.sdpProjDualW_mem_psdCone`,
  `Papers.arxiv_2105_14033.inner_proj_sdpProjDualW_eq_zero`,
  `Papers.arxiv_2105_14033.sdpProjDualPhi_eq_min_smooth`,
  `Papers.arxiv_2105_14033.hasGradientAt_sdpProjDualPhi`,
  `Papers.arxiv_2105_14033.convexOn_sdpProjDualPhi`,
  `Papers.arxiv_2105_14033.continuous_sdpProjDualGrad`,
  `Papers.arxiv_2105_14033.lipschitzWith_sdpProjDualGrad`,
  `Papers.arxiv_2105_14033.isMinOn_sdpProjDualPhi_iff_grad_eq_zero`,
  `Papers.arxiv_2105_14033.isConicProjKKT_of_isMinOn_sdpProjDualPhi`,
  `Papers.arxiv_2105_14033.sdpProjRelRes_sdpProjDualW_eq`,
  `Papers.arxiv_2105_14033.isCompact_sublevel_sdpProjDualPhi`.
- `Papers.arxiv_2105_14033.sdpProjLbfgsIter`, `Papers.arxiv_2105_14033.sdpProjLbfgsOp`,
  `Papers.arxiv_2105_14033.isSPD_sdpProjLbfgsOp`,
  `Papers.arxiv_2105_14033.isSPD_lbfgsBeta_smul_id_add`,
  `Papers.arxiv_2105_14033.isModifiedLbfgsSeq_sdpProjLbfgsIter`,
  `Papers.arxiv_2105_14033.sdpProjLbfgs_well_defined`,
  `Papers.arxiv_2105_14033.thm_convergence_lbfgs`,
  `Papers.arxiv_2105_14033.thm_convergence_lbfgs_iter`.
- `Papers.arxiv_2105_14033.projToIpgmPrimal`, `Papers.arxiv_2105_14033.projToIpgmDualY`,
  `Papers.arxiv_2105_14033.projToIpgmDualS`,
  `Papers.arxiv_2105_14033.projToIpgmPrimal_eq_sdpProjPrimal`,
  `Papers.arxiv_2105_14033.projToIpgm_stationarity`,
  `Papers.arxiv_2105_14033.projToIpgm_compl_slack`,
  `Papers.arxiv_2105_14033.projToIpgm_primal_residual_eq_grad`,
  `Papers.arxiv_2105_14033.isIpgmStep_of_projDual_grad_le`,
  `Papers.arxiv_2105_14033.exists_lbfgs_iterate_isIpgmStep`.
- `Papers.arxiv_2105_14033.finTwo_lbfgs_and_ipgm_bridge_witness`.

## Source correspondence

- `apgsubproblem.tex`:
  - `\label{eq:Sofy}`, `\label{eq:grad-phi}`:
    `Papers.arxiv_2105_14033.sdpProjDualW`, `Papers.arxiv_2105_14033.sdpProjDualPhi`,
    `Papers.arxiv_2105_14033.sdpProjDualGrad`,
    `Papers.arxiv_2105_14033.sdpProjDualW_add_eq_proj`,
    `Papers.arxiv_2105_14033.sdpProjDualPhi_eq_min_smooth`,
    `Papers.arxiv_2105_14033.hasGradientAt_sdpProjDualPhi`,
    `Papers.arxiv_2105_14033.isMinOn_sdpProjDualPhi_iff_grad_eq_zero`,
    `Papers.arxiv_2105_14033.isConicProjKKT_of_isMinOn_sdpProjDualPhi`.
  - `\label{thm:convergence-lbfgs}`:
    `Papers.arxiv_2105_14033.sdpProjLbfgs_well_defined`,
    `Papers.arxiv_2105_14033.thm_convergence_lbfgs`,
    `Papers.arxiv_2105_14033.thm_convergence_lbfgs_iter`.
  - `\label{sec:connectprojectsdpandoriginalsdp}`:
    `Papers.arxiv_2105_14033.projToIpgmPrimal`, `Papers.arxiv_2105_14033.projToIpgmDualY`,
    `Papers.arxiv_2105_14033.projToIpgmDualS`,
    `Papers.arxiv_2105_14033.projToIpgmPrimal_eq_sdpProjPrimal`,
    `Papers.arxiv_2105_14033.projToIpgm_stationarity`,
    `Papers.arxiv_2105_14033.projToIpgm_compl_slack`,
    `Papers.arxiv_2105_14033.projToIpgm_primal_residual_eq_grad`,
    `Papers.arxiv_2105_14033.isIpgmStep_of_projDual_grad_le`,
    `Papers.arxiv_2105_14033.exists_lbfgs_iterate_isIpgmStep`.
- `alg-lbfgs-new.tex`:
  - `\label{alg:lbfgs}`: `Papers.arxiv_2105_14033.sdpProjLbfgsIter`,
    `Papers.arxiv_2105_14033.sdpProjLbfgsOp`,
    `Papers.arxiv_2105_14033.isSPD_sdpProjLbfgsOp`,
    `Papers.arxiv_2105_14033.sdpProjLbfgs_well_defined`.
- `proof-theorem-lbfgs-new.tex`:
  - `\label{sec:proof:theorem-lbfgs}`, `\label{eq-pf-lbfgs-1}`:
    `Papers.arxiv_2105_14033.sdpProjLbfgs_well_defined`,
    `Papers.arxiv_2105_14033.thm_convergence_lbfgs`,
    `Papers.arxiv_2105_14033.thm_convergence_lbfgs_iter`.

## Formalization notes

In `alg-lbfgs-new.tex`, the Armijo line-search display in Step 2
prints `\phi(\xi^k + \rho^k d^k)` on the left-hand side where the preceding sentence specifies
that `m_k` is the smallest nonnegative integer `m` and the proof in
`proof-theorem-lbfgs-new.tex` uses `\rho^{m_k - 1}`, confirming the
intended exponent is `\rho^m`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_14033

open Filter Topology
open scoped RealInnerProductSpace

/-! ### 1. Moreau-reduced unconstrained dual objective -/

section MoreauDualObjective

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Closed-form partial dual minimizer `W(ξ) = Π_{𝕊₊ⁿ}(-(A* ξ + Z))` for fixed `ξ`. -/
noncomputable def sdpProjDualW (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) : Matrix.SymmFrobenius n :=
  (ProperCone.psdCone n).proj (-(A.adjoint ξ + Z))

/-- Definitional equality for `Papers.arxiv_2105_14033.sdpProjDualW`. -/
lemma sdpProjDualW_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (Z : Matrix.SymmFrobenius n) :
    sdpProjDualW A Z = fun ξ ↦ (ProperCone.psdCone n).proj (-(A.adjoint ξ + Z)) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpProjDualW`. -/
@[simp, grind =]
lemma sdpProjDualW_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) :
    sdpProjDualW A Z ξ = (ProperCone.psdCone n).proj (-(A.adjoint ξ + Z)) := by
  rfl

/-- Moreau-reduced unconstrained smooth dual objective
`φ(ξ) = (1 / 2) * ‖Π_{𝕊₊ⁿ}(A* ξ + Z)‖ ^ 2 - ⟪b, ξ⟫`. -/
noncomputable def sdpProjDualPhi (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) : ℝ :=
  ProperCone.conicDualPhi (ProperCone.psdCone n) A b Z ξ

/-- Definitional equality for `Papers.arxiv_2105_14033.sdpProjDualPhi`. -/
lemma sdpProjDualPhi_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) :
    sdpProjDualPhi A b Z = ProperCone.conicDualPhi (ProperCone.psdCone n) A b Z := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpProjDualPhi`. -/
@[simp, grind =]
lemma sdpProjDualPhi_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) :
    sdpProjDualPhi A b Z ξ = ProperCone.conicDualPhi (ProperCone.psdCone n) A b Z ξ := by
  rfl

/-- Exact Fréchet gradient `∇φ(ξ) = A (Π_{𝕊₊ⁿ}(A* ξ + Z)) - b` of `sdpProjDualPhi`. -/
noncomputable def sdpProjDualGrad (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) : Y :=
  A ((ProperCone.psdCone n).proj (A.adjoint ξ + Z)) - b

/-- Definitional equality for `Papers.arxiv_2105_14033.sdpProjDualGrad`. -/
lemma sdpProjDualGrad_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) :
    sdpProjDualGrad A b Z = fun ξ ↦ A ((ProperCone.psdCone n).proj (A.adjoint ξ + Z)) - b := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpProjDualGrad`. -/
@[simp, grind =]
lemma sdpProjDualGrad_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) :
    sdpProjDualGrad A b Z ξ = A ((ProperCone.psdCone n).proj (A.adjoint ξ + Z)) - b := by
  rfl

/-- Moreau identity for the PSD cone:
`sdpProjDualW A Z ξ + A.adjoint ξ + Z = (ProperCone.psdCone n).proj (A.adjoint ξ + Z)`. -/
theorem sdpProjDualW_add_eq_proj (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) :
    sdpProjDualW A Z ξ + A.adjoint ξ + Z = (ProperCone.psdCone n).proj (A.adjoint ξ + Z) := by
  set u : Matrix.SymmFrobenius n := A.adjoint ξ + Z
  have hpol : (ProperCone.psdCone n).polar.proj u = -(ProperCone.psdCone n).proj (-u) := by
    simpa [ProperCone.innerDual_psdCone] using
      (ProperCone.psdCone n).polar_proj_eq_neg_innerDual_proj_neg u
  have hmoreau := (ProperCone.psdCone n).add_polar_proj_eq_self u
  rw [hpol] at hmoreau
  have hsum : (ProperCone.psdCone n).proj (-u) + u = (ProperCone.psdCone n).proj u := by
    calc (ProperCone.psdCone n).proj (-u) + u
        = (ProperCone.psdCone n).proj (-u) +
            ((ProperCone.psdCone n).proj u + -(ProperCone.psdCone n).proj (-u)) := by
          rw [hmoreau]
      _ = (ProperCone.psdCone n).proj u := by abel
  simpa only [sdpProjDualW_apply, add_assoc] using hsum

/-- The closed-form dual variable `sdpProjDualW A Z ξ` always lies in `ProperCone.psdCone n`. -/
theorem sdpProjDualW_mem_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) :
    sdpProjDualW A Z ξ ∈ ProperCone.psdCone n :=
  (ProperCone.psdCone n).proj_mem _

/-- Orthogonality (complementarity) between the PSD projection of `A* ξ + Z` and
`sdpProjDualW A Z ξ`. -/
theorem inner_proj_sdpProjDualW_eq_zero (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) :
    inner ℝ ((ProperCone.psdCone n).proj (A.adjoint ξ + Z)) (sdpProjDualW A Z ξ) = 0 := by
  set u : Matrix.SymmFrobenius n := A.adjoint ξ + Z
  have hpol : (ProperCone.psdCone n).polar.proj u = -(ProperCone.psdCone n).proj (-u) := by
    simpa [ProperCone.innerDual_psdCone] using
      (ProperCone.psdCone n).polar_proj_eq_neg_innerDual_proj_neg u
  have horth := (ProperCone.psdCone n).inner_proj_polar_proj u
  rw [hpol, inner_neg_right, neg_eq_zero] at horth
  exact horth

/-- Partial minimization identity: for fixed `ξ`, `sdpProjDualPhi A b Z ξ` is the exact minimum
of `ProperCone.conicDualProjSmooth A b Z · ξ` over `W ∈ ProperCone.psdCone n`. -/
theorem sdpProjDualPhi_eq_min_smooth (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) :
    IsLeast ((fun W ↦ ProperCone.conicDualProjSmooth A b Z W ξ) ''
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))) (sdpProjDualPhi A b Z ξ) := by
  simpa [sdpProjDualPhi_apply, ProperCone.innerDual_psdCone] using
    ProperCone.isLeast_conicDualProjSmooth_innerDual (ProperCone.psdCone n) A b Z ξ

/-- Exact Fréchet gradient of `sdpProjDualPhi A b Z` at every `ξ : Y`. -/
theorem hasGradientAt_sdpProjDualPhi (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) :
    HasGradientAt (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z ξ) ξ := by
  simpa only [sdpProjDualPhi_def, sdpProjDualGrad_apply] using
    ProperCone.hasGradientAt_conicDualPhi (ProperCone.psdCone n) A b Z ξ

/-- Global convexity of `sdpProjDualPhi A b Z` on `Set.univ`. -/
theorem convexOn_sdpProjDualPhi (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) :
    ConvexOn ℝ Set.univ (sdpProjDualPhi A b Z) :=
  ProperCone.convexOn_conicDualPhi (ProperCone.psdCone n) A b Z

/-- Global Lipschitz continuity of `sdpProjDualGrad A b Z` with constant `‖A‖₊ ^ 2`. -/
theorem lipschitzWith_sdpProjDualGrad (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) :
    LipschitzWith (‖A‖₊ ^ 2) (sdpProjDualGrad A b Z) := by
  simpa only [sdpProjDualGrad_def] using
    ProperCone.lipschitzWith_grad_conicDualPhi (ProperCone.psdCone n) A b Z

/-- Continuity of `sdpProjDualGrad A b Z`. -/
theorem continuous_sdpProjDualGrad (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) :
    Continuous (sdpProjDualGrad A b Z) :=
  (lipschitzWith_sdpProjDualGrad A b Z).continuous

/-- Global optimality characterization: `ξ` minimizes `sdpProjDualPhi A b Z` over `Set.univ`
if and only if `sdpProjDualGrad A b Z ξ = 0`. -/
theorem isMinOn_sdpProjDualPhi_iff_grad_eq_zero {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {Z : Matrix.SymmFrobenius n} {ξ : Y} :
    IsMinOn (sdpProjDualPhi A b Z) Set.univ ξ ↔ sdpProjDualGrad A b Z ξ = 0 := by
  rw [sdpProjDualPhi_def, ProperCone.isMinOn_conicDualPhi_iff_apply_proj_eq,
    sdpProjDualGrad_apply, sub_eq_zero]

/-- Recovery of a projection SDP KKT triple `(XStar, WStar, ξStar)` from any global minimizer
`ξStar` of `sdpProjDualPhi A b Z`. -/
theorem isConicProjKKT_of_isMinOn_sdpProjDualPhi {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {Z : Matrix.SymmFrobenius n} {ξStar : Y}
    (hmin : IsMinOn (sdpProjDualPhi A b Z) Set.univ ξStar) :
    ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z
      ((ProperCone.psdCone n).proj (A.adjoint ξStar + Z))
      (sdpProjDualW A Z ξStar) ξStar := by
  have hkkt := (ProperCone.isMinOn_conicDualPhi_implies_kkt (K := ProperCone.psdCone n) hmin).1
  simpa only [ProperCone.innerDual_psdCone, sdpProjDualW_apply] using hkkt

/-- Exact evaluation of the projection KKT residual `sdpProjRelRes` at the closed-form dual
variable `W = sdpProjDualW A Z ξ`: the complementarity residual vanishes identically by the
Moreau identity, leaving `‖sdpProjDualGrad A b Z ξ‖ / (1 + ‖b‖)`. -/
theorem sdpProjRelRes_sdpProjDualW_eq (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (ξ : Y) :
    sdpProjRelRes A b Z (sdpProjDualW A Z ξ) ξ =
      ‖sdpProjDualGrad A b Z ξ‖ / (1 + ‖b‖) := by
  have hprimal : sdpProjPrimal A Z (sdpProjDualW A Z ξ) ξ =
      (ProperCone.psdCone n).proj (A.adjoint ξ + Z) := by
    rw [sdpProjPrimal_apply, ← sdpProjDualW_add_eq_proj A Z ξ]
    abel
  rw [sdpProjRelRes_def, hprimal, sub_self, norm_zero, zero_div, sdpProjDualGrad_apply]
  exact max_eq_left (by positivity)

end MoreauDualObjective

section MoreauDualObjectiveFiniteDim

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Compactness of every sublevel set `{ξ | sdpProjDualPhi A b Z ξ ≤ c}` in finite dimensions
when `A A*` is bijective and the primal Slater condition holds. -/
theorem isCompact_sublevel_sdpProjDualPhi
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    (hbij : Function.Bijective (A.comp A.adjoint))
    (hS : (ProperCone.psdCone n).HasPrimalSlater A b)
    (Z : Matrix.SymmFrobenius n) (c : ℝ) :
    IsCompact {ξ : Y | sdpProjDualPhi A b Z ξ ≤ c} := by
  have hsurj : Function.Surjective A :=
    ProperCone.bijective_comp_adjoint_iff_surjective.mp hbij
  simpa only [sdpProjDualPhi_def] using
    ProperCone.isCompact_sublevel_conicDualPhi_of_hasPrimalSlater hS hsurj Z c

end MoreauDualObjectiveFiniteDim

/-! ### 2. Modified L-BFGS algorithm and global convergence -/

section ModifiedLbfgs

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Constructive modified L-BFGS iterate sequence for the Moreau-reduced SDP projection dual
objective `sdpProjDualPhi A b Z`, initialized with seed operator `Q₀ = ContinuousLinearMap.id ℝ Y`
and history length `mem`. -/
noncomputable def sdpProjLbfgsIter (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (ξ₀ : Y) (k : ℕ) : Y :=
  Optimization.modifiedLbfgsIter (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z)
    (ContinuousLinearMap.id ℝ Y) mem K τ₁ τ₂ ρ μ ξ₀ k

/-- Definitional equality for `Papers.arxiv_2105_14033.sdpProjLbfgsIter`. -/
lemma sdpProjLbfgsIter_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (ξ₀ : Y) :
    sdpProjLbfgsIter A b Z mem K τ₁ τ₂ ρ μ ξ₀ =
      Optimization.modifiedLbfgsIter (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z)
        (ContinuousLinearMap.id ℝ Y) mem K τ₁ τ₂ ρ μ ξ₀ := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpProjLbfgsIter`. -/
@[simp, grind =]
lemma sdpProjLbfgsIter_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (ξ₀ : Y) (k : ℕ) :
    sdpProjLbfgsIter A b Z mem K τ₁ τ₂ ρ μ ξ₀ k =
      Optimization.modifiedLbfgsIter (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z)
        (ContinuousLinearMap.id ℝ Y) mem K τ₁ τ₂ ρ μ ξ₀ k := by
  rfl

/-- Initial iterate of `sdpProjLbfgsIter`. -/
theorem sdpProjLbfgsIter_zero (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (ξ₀ : Y) :
    sdpProjLbfgsIter A b Z mem K τ₁ τ₂ ρ μ ξ₀ 0 = ξ₀ := by
  rw [sdpProjLbfgsIter_apply, Optimization.modifiedLbfgsIter_zero]

/-- Guarded L-BFGS inverse-Hessian approximation `Q_k` along the constructive trajectory
`sdpProjLbfgsIter`, seeded at `Q₀ = ContinuousLinearMap.id ℝ Y`. -/
noncomputable def sdpProjLbfgsOp (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (ξ₀ : Y) (k : ℕ) : Y →L[ℝ] Y :=
  Optimization.guardedLbfgsOp (ContinuousLinearMap.id ℝ Y)
    (Optimization.modifiedLbfgsState (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z)
      (ContinuousLinearMap.id ℝ Y) mem K τ₁ τ₂ ρ μ ξ₀ k).2

/-- Definitional equality for `Papers.arxiv_2105_14033.sdpProjLbfgsOp`. -/
lemma sdpProjLbfgsOp_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (ξ₀ : Y) :
    sdpProjLbfgsOp A b Z mem K τ₁ τ₂ ρ μ ξ₀ = fun k ↦
      Optimization.guardedLbfgsOp (ContinuousLinearMap.id ℝ Y)
        (Optimization.modifiedLbfgsState (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z)
          (ContinuousLinearMap.id ℝ Y) mem K τ₁ τ₂ ρ μ ξ₀ k).2 := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpProjLbfgsOp`. -/
@[simp, grind =]
lemma sdpProjLbfgsOp_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (ξ₀ : Y) (k : ℕ) :
    sdpProjLbfgsOp A b Z mem K τ₁ τ₂ ρ μ ξ₀ k =
      Optimization.guardedLbfgsOp (ContinuousLinearMap.id ℝ Y)
        (Optimization.modifiedLbfgsState (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z)
          (ContinuousLinearMap.id ℝ Y) mem K τ₁ τ₂ ρ μ ξ₀ k).2 := by
  rfl

/-- Every guarded L-BFGS inverse-Hessian operator `sdpProjLbfgsOp ... k` is symmetric positive
definite (`Q_k ≻ 0`), hence positive semidefinite (`Q_k ⪰ 0`). -/
theorem isSPD_sdpProjLbfgsOp (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (ξ₀ : Y) (k : ℕ) :
    Optimization.IsSPD (sdpProjLbfgsOp A b Z mem K τ₁ τ₂ ρ μ ξ₀ k) :=
  Optimization.isSPD_guardedLbfgsOp_modifiedLbfgsState (sdpProjDualPhi A b Z)
    (sdpProjDualGrad A b Z) Optimization.isSPD_id mem K τ₁ τ₂ ρ μ ξ₀ k

/-- For every nonstationary point `ξ` (`sdpProjDualGrad A b Z ξ ≠ 0`) and any self-adjoint PSD
operator `Q`, the regularized operator `β_k I + Q` is strictly SPD whenever `0 < τ₁`. -/
theorem isSPD_lbfgsBeta_smul_id_add {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {Z : Matrix.SymmFrobenius n} {Q : Y →L[ℝ] Y} {τ₁ τ₂ : ℝ} {ξ : Y}
    (hQ_sa : IsSelfAdjoint Q) (hQ_nn : ∀ v : Y, 0 ≤ ⟪v, Q v⟫)
    (hτ₁ : 0 < τ₁) (hg : sdpProjDualGrad A b Z ξ ≠ 0) :
    Optimization.IsSPD
      (Optimization.lbfgsBeta τ₁ τ₂ (sdpProjDualGrad A b Z ξ) •
        ContinuousLinearMap.id ℝ Y + Q) := by
  set β : ℝ := Optimization.lbfgsBeta τ₁ τ₂ (sdpProjDualGrad A b Z ξ)
  have hβ : 0 < β := Optimization.lbfgsBeta_pos hτ₁ τ₂ hg
  rw [Optimization.isSPD_def]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · have hid_sa : IsSelfAdjoint (β • ContinuousLinearMap.id ℝ Y) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u w
      simp [inner_smul_left, inner_smul_right]
    exact hid_sa.add hQ_sa
  · simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : 0 < β * ‖v‖ ^ 2 := mul_pos hβ (sq_pos_of_pos (norm_pos_iff.mpr hv))
    linarith [hQ_nn v]

/-- The constructive trajectory `(sdpProjLbfgsIter, sdpProjLbfgsOp)` satisfies the abstract
modified L-BFGS trajectory predicate `Optimization.IsModifiedLbfgsSeq`. -/
theorem isModifiedLbfgsSeq_sdpProjLbfgsIter (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (Z : Matrix.SymmFrobenius n) (mem : ℕ) (K τ₁ τ₂ ρ μ : ℝ) (ξ₀ : Y) :
    Optimization.IsModifiedLbfgsSeq (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z) K τ₁ τ₂ ρ μ
      (sdpProjLbfgsIter A b Z mem K τ₁ τ₂ ρ μ ξ₀)
      (sdpProjLbfgsOp A b Z mem K τ₁ τ₂ ρ μ ξ₀) :=
  Optimization.isModifiedLbfgsSeq_modifiedLbfgsIter (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z)
    Optimization.isSPD_id.isSelfAdjoint Optimization.isSPD_id.inner_nonneg mem K τ₁ τ₂ ρ μ ξ₀

/-- **Well-definedness of one modified L-BFGS step**: whenever `Q` is positive semidefinite,
`sdpProjDualGrad A b Z ξ ≠ 0`, `0 < τ₁`, `0 ≤ τ₂`, `0 < ρ < 1`, and `0 < μ < 1`, the safeguarded
search direction `d` obeys the quantitative strict descent inequality
`⟪∇φ(ξ), d⟫ ≤ -(τ₁ * ‖∇φ(ξ)‖ ^ (2 + τ₂)) < 0` and the Armijo backtracking line search terminates
in finitely many steps at a smallest nonnegative integer `m`. -/
theorem sdpProjLbfgs_well_defined {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {Z : Matrix.SymmFrobenius n} {Q : Y →L[ℝ] Y} {K τ₁ τ₂ ρ μ : ℝ} {ξ : Y}
    (hQ : ∀ v : Y, 0 ≤ ⟪v, Q v⟫) (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ1 : μ < 1) (hg : sdpProjDualGrad A b Z ξ ≠ 0) :
    let d := Optimization.lbfgsSafeguardDir Q K τ₁ τ₂ (sdpProjDualGrad A b Z ξ)
    ⟪sdpProjDualGrad A b Z ξ, d⟫ ≤ -(τ₁ * ‖sdpProjDualGrad A b Z ξ‖ ^ (2 + τ₂)) ∧
      ⟪sdpProjDualGrad A b Z ξ, d⟫ < 0 ∧
      ∃ m : ℕ,
        sdpProjDualPhi A b Z (ξ + ρ ^ m • d) ≤
          sdpProjDualPhi A b Z ξ + μ * ρ ^ m * ⟪sdpProjDualGrad A b Z ξ, d⟫ := by
  dsimp only
  set d := Optimization.lbfgsSafeguardDir Q K τ₁ τ₂ (sdpProjDualGrad A b Z ξ)
  have hle : ⟪sdpProjDualGrad A b Z ξ, d⟫ ≤ -(τ₁ * ‖sdpProjDualGrad A b Z ξ‖ ^ (2 + τ₂)) :=
    Optimization.inner_lbfgsSafeguardDir_le (K := K) (τ₁ := τ₁) hτ₂ hQ (sdpProjDualGrad A b Z ξ)
  have hlt : ⟪sdpProjDualGrad A b Z ξ, d⟫ < 0 :=
    Optimization.inner_lbfgsSafeguardDir_lt_zero (K := K) hτ₁ hτ₂ hQ hg
  have hfd : HasFDerivAt (sdpProjDualPhi A b Z) (innerSL ℝ (sdpProjDualGrad A b Z ξ)) ξ := by
    have hgrad := (hasGradientAt_sdpProjDualPhi A b Z ξ).hasFDerivAt
    convert hgrad using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hex : ∃ m : ℕ,
      sdpProjDualPhi A b Z (ξ + ρ ^ m • d) ≤
        sdpProjDualPhi A b Z ξ + μ * ρ ^ m * ⟪sdpProjDualGrad A b Z ξ, d⟫ :=
    Optimization.exists_lbfgsArmijo hfd hρ0 hρ1 hμ1 hlt
  exact ⟨hle, hlt, hex⟩

end ModifiedLbfgs

section ModifiedLbfgsFiniteDim

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Global convergence of the modified L-BFGS method** for any trajectory satisfying
`Optimization.IsModifiedLbfgsSeq`: under `[FiniteDimensional ℝ Y]`, nonsingularity
`Function.Bijective (A.comp A.adjoint)`, primal Slater
`(ProperCone.psdCone n).HasPrimalSlater A b`, and step parameters `0 < τ₁`, `0 ≤ τ₂`, `0 < ρ < 1`,
`0 < μ < 1`:
- every nonstationary step has strict descent and finite Armijo line-search termination at the
  smallest admissible exponent `lbfgsArmijoExp`;
- the initial sublevel set is compact, every iterate lies in it, the sequence is bounded, and an
  accumulation point exists;
- every accumulation point `ξHat` (both as a `MapClusterPt` and as a subsequential limit)
  satisfies `sdpProjDualGrad A b Z ξHat = 0`, global optimality
  `IsMinOn (sdpProjDualPhi A b Z) Set.univ ξHat`, and full projection KKT optimality at
  `(Π_{𝕊₊ⁿ}(A* ξHat + Z), sdpProjDualW A Z ξHat, ξHat)`;
- along the full sequence, `‖sdpProjDualGrad A b Z (ξ k)‖ → 0` and
  `sdpProjDualPhi A b Z (ξ k) → sdpProjDualPhi A b Z ξHat` for every accumulation point
  `ξHat`. -/
theorem thm_convergence_lbfgs {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    {b : Y} {Z : Matrix.SymmFrobenius n} {K τ₁ τ₂ ρ μ : ℝ}
    {ξ : ℕ → Y} {Q : ℕ → Y →L[ℝ] Y}
    (hbij : Function.Bijective (A.comp A.adjoint))
    (hS : (ProperCone.psdCone n).HasPrimalSlater A b)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hseq : Optimization.IsModifiedLbfgsSeq (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z)
      K τ₁ τ₂ ρ μ ξ Q) :
    (∀ k : ℕ, sdpProjDualGrad A b Z (ξ k) ≠ 0 →
      let d := Optimization.lbfgsSafeguardDir (Q k) K τ₁ τ₂ (sdpProjDualGrad A b Z (ξ k))
      let m :=
        Optimization.lbfgsArmijoExp (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z) ρ μ (ξ k) d
      ⟪sdpProjDualGrad A b Z (ξ k), d⟫ ≤ -(τ₁ * ‖sdpProjDualGrad A b Z (ξ k)‖ ^ (2 + τ₂)) ∧
        ⟪sdpProjDualGrad A b Z (ξ k), d⟫ < 0 ∧
        sdpProjDualPhi A b Z (ξ k + ρ ^ m • d) ≤
          sdpProjDualPhi A b Z (ξ k) + μ * ρ ^ m * ⟪sdpProjDualGrad A b Z (ξ k), d⟫ ∧
        ∀ j : ℕ, j < m →
          sdpProjDualPhi A b Z (ξ k) + μ * ρ ^ j * ⟪sdpProjDualGrad A b Z (ξ k), d⟫ <
            sdpProjDualPhi A b Z (ξ k + ρ ^ j • d)) ∧
      (∀ k : ℕ, ξ k ∈ {y : Y | sdpProjDualPhi A b Z y ≤ sdpProjDualPhi A b Z (ξ 0)}) ∧
      Bornology.IsBounded (Set.range ξ) ∧
      (∃ ξHat : Y, MapClusterPt ξHat atTop ξ) ∧
      (∀ ξHat : Y, MapClusterPt ξHat atTop ξ →
        sdpProjDualGrad A b Z ξHat = 0 ∧
          IsMinOn (sdpProjDualPhi A b Z) Set.univ ξHat ∧
          ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z
            ((ProperCone.psdCone n).proj (A.adjoint ξHat + Z))
            (sdpProjDualW A Z ξHat) ξHat ∧
          Tendsto (fun k ↦ sdpProjDualPhi A b Z (ξ k)) atTop
            (𝓝 (sdpProjDualPhi A b Z ξHat))) ∧
      (∀ {φ : ℕ → ℕ} {ξHat : Y}, StrictMono φ →
        Tendsto (ξ ∘ φ) atTop (𝓝 ξHat) →
        sdpProjDualGrad A b Z ξHat = 0 ∧
          IsMinOn (sdpProjDualPhi A b Z) Set.univ ξHat ∧
          ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z
            ((ProperCone.psdCone n).proj (A.adjoint ξHat + Z))
            (sdpProjDualW A Z ξHat) ξHat ∧
          Tendsto (fun k ↦ sdpProjDualPhi A b Z (ξ k)) atTop
            (𝓝 (sdpProjDualPhi A b Z ξHat))) ∧
      Tendsto (fun k ↦ ‖sdpProjDualGrad A b Z (ξ k)‖) atTop (𝓝 0) := by
  have hcomp : IsCompact {y : Y | sdpProjDualPhi A b Z y ≤ sdpProjDualPhi A b Z (ξ 0)} :=
    isCompact_sublevel_sdpProjDualPhi hbij hS Z (sdpProjDualPhi A b Z (ξ 0))
  have hg : ∀ y : Y, HasGradientAt (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z y) y :=
    hasGradientAt_sdpProjDualPhi A b Z
  have hg_cont : Continuous (sdpProjDualGrad A b Z) := continuous_sdpProjDualGrad A b Z
  have hconv : ConvexOn ℝ Set.univ (sdpProjDualPhi A b Z) := convexOn_sdpProjDualPhi A b Z
  have hwell : ∀ k : ℕ, sdpProjDualGrad A b Z (ξ k) ≠ 0 →
      let d := Optimization.lbfgsSafeguardDir (Q k) K τ₁ τ₂ (sdpProjDualGrad A b Z (ξ k))
      let m :=
        Optimization.lbfgsArmijoExp (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z) ρ μ (ξ k) d
      ⟪sdpProjDualGrad A b Z (ξ k), d⟫ ≤ -(τ₁ * ‖sdpProjDualGrad A b Z (ξ k)‖ ^ (2 + τ₂)) ∧
        ⟪sdpProjDualGrad A b Z (ξ k), d⟫ < 0 ∧
        sdpProjDualPhi A b Z (ξ k + ρ ^ m • d) ≤
          sdpProjDualPhi A b Z (ξ k) + μ * ρ ^ m * ⟪sdpProjDualGrad A b Z (ξ k), d⟫ ∧
        ∀ j : ℕ, j < m →
          sdpProjDualPhi A b Z (ξ k) + μ * ρ ^ j * ⟪sdpProjDualGrad A b Z (ξ k), d⟫ <
            sdpProjDualPhi A b Z (ξ k + ρ ^ j • d) := by
    intro k hgk
    dsimp only
    obtain ⟨hle, hlt, hex⟩ :=
      sdpProjLbfgs_well_defined (K := K) (hseq.1 k).2 hτ₁ hτ₂ hρ0 hρ1 hμ1 hgk
    exact ⟨hle, hlt, Optimization.lbfgsArmijoExp_spec hex,
      fun _ hj ↦ Optimization.lbfgsArmijoExp_min hj⟩
  have hsub : ∀ k : ℕ, ξ k ∈ {y : Y | sdpProjDualPhi A b Z y ≤ sdpProjDualPhi A b Z (ξ 0)} :=
    Optimization.mem_sublevel_of_isModifiedLbfgsSeq hseq (fun k ↦ hg (ξ k))
      hρ0 hρ1 hμ0.le hμ1 hτ₁ hτ₂
  have hbdd : Bornology.IsBounded (Set.range ξ) :=
    hcomp.isBounded.subset (by rintro _ ⟨k, rfl⟩; exact hsub k)
  have hex_acc : ∃ ξHat : Y, MapClusterPt ξHat atTop ξ := by
    obtain ⟨ξHat, _, φ, hφ, hlim⟩ :=
      Optimization.exists_subseq_of_isModifiedLbfgsSeq hseq (fun k ↦ hg (ξ k))
        hρ0 hρ1 hμ0.le hμ1 hτ₁ hτ₂ hcomp
    refine ⟨ξHat, mapClusterPt_iff_frequently.mpr fun s hs ↦ ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually hs)
    exact ⟨φ (max N M), le_trans (le_max_left N M) (hφ.id_le _), hM _ (le_max_right N M)⟩
  have hsubseq_opt : ∀ {φ : ℕ → ℕ} {ξHat : Y}, StrictMono φ →
      Tendsto (ξ ∘ φ) atTop (𝓝 ξHat) →
      sdpProjDualGrad A b Z ξHat = 0 ∧
        IsMinOn (sdpProjDualPhi A b Z) Set.univ ξHat ∧
        ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z
          ((ProperCone.psdCone n).proj (A.adjoint ξHat + Z))
          (sdpProjDualW A Z ξHat) ξHat ∧
        Tendsto (fun k ↦ sdpProjDualPhi A b Z (ξ k)) atTop
          (𝓝 (sdpProjDualPhi A b Z ξHat)) := by
    intro φ ξHat hφ hlim
    have hg0 : sdpProjDualGrad A b Z ξHat = 0 :=
      Optimization.grad_eq_zero_of_subseq_isModifiedLbfgsSeq hseq hg hg_cont hτ₁ hτ₂
        hρ0 hρ1 hμ0 hμ1 hφ.tendsto_atTop hlim
    have hmin : IsMinOn (sdpProjDualPhi A b Z) Set.univ ξHat :=
      isMinOn_sdpProjDualPhi_iff_grad_eq_zero.mpr hg0
    have hkkt : ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z
        ((ProperCone.psdCone n).proj (A.adjoint ξHat + Z))
        (sdpProjDualW A Z ξHat) ξHat :=
      isConicProjKKT_of_isMinOn_sdpProjDualPhi hmin
    have hobj : Tendsto (fun k ↦ sdpProjDualPhi A b Z (ξ k)) atTop
        (𝓝 (sdpProjDualPhi A b Z ξHat)) :=
      Optimization.tendsto_obj_isMinOn_of_convexOn_of_isModifiedLbfgsSeq hseq hconv hg hg_cont
        hτ₁ hτ₂ hρ0 hρ1 hμ0 hμ1 hcomp hmin
    exact ⟨hg0, hmin, hkkt, hobj⟩
  have hcluster_opt : ∀ ξHat : Y, MapClusterPt ξHat atTop ξ →
      sdpProjDualGrad A b Z ξHat = 0 ∧
        IsMinOn (sdpProjDualPhi A b Z) Set.univ ξHat ∧
        ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z
          ((ProperCone.psdCone n).proj (A.adjoint ξHat + Z))
          (sdpProjDualW A Z ξHat) ξHat ∧
        Tendsto (fun k ↦ sdpProjDualPhi A b Z (ξ k)) atTop
          (𝓝 (sdpProjDualPhi A b Z ξHat)) := by
    intro ξHat hcl
    obtain ⟨φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded_or_mapClusterPt hcl
    exact hsubseq_opt hφ hlim
  have hgrad : Tendsto (fun k ↦ ‖sdpProjDualGrad A b Z (ξ k)‖) atTop (𝓝 0) :=
    Optimization.tendsto_grad_norm_zero_of_isModifiedLbfgsSeq hseq hg hg_cont hτ₁ hτ₂
      hρ0 hρ1 hμ0 hμ1 hcomp
  exact ⟨hwell, hsub, hbdd, hex_acc, hcluster_opt, hsubseq_opt, hgrad⟩
where
  tendsto_subseq_of_frequently_bounded_or_mapClusterPt {ξ : ℕ → Y} {ξHat : Y}
      (hcl : MapClusterPt ξHat atTop ξ) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ξ ∘ φ) atTop (𝓝 ξHat) := by
    have hfreq : ∀ n : ℕ, ∀ N : ℕ, ∃ k > N, dist (ξ k) ξHat < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n N
      have hmem : Metric.ball ξHat ((1 : ℝ) / ((n : ℝ) + 1)) ∈ 𝓝 ξHat :=
        Metric.ball_mem_nhds ξHat (by positivity)
      have hf := (mapClusterPt_iff_frequently.mp hcl) _ hmem
      obtain ⟨k, hkN, hkball⟩ := (Filter.frequently_atTop.mp hf) (N + 1)
      exact ⟨k, by omega, Metric.mem_ball.mp hkball⟩
    choose next hnext_gt hnext_dist using hfreq
    let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun n prev ↦ next (n + 1) prev)
    have hφ : StrictMono φ :=
      strictMono_nat_of_lt_succ fun n ↦ hnext_gt (n + 1) (φ n)
    have hdist : ∀ n : ℕ, dist (ξ (φ n)) ξHat < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n
      cases n with
      | zero => exact hnext_dist 0 0
      | succ m => exact hnext_dist (m + 1) (φ m)
    have hlim : Tendsto (ξ ∘ φ) atTop (𝓝 ξHat) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ (hdist n).trans_le ?_⟩
      have hcast : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      exact (one_div_le_one_div_of_le (by positivity) hcast).trans hN.le
    exact ⟨φ, hφ, hlim⟩

/-- **Constructive global convergence theorem for `sdpProjLbfgsIter`**: specializes
`thm_convergence_lbfgs` to the canonical sliding-window modified L-BFGS trajectory initialized at
`Q₀ = ContinuousLinearMap.id ℝ Y`, additionally certifying `Optimization.IsSPD` of every
inverse-Hessian operator `sdpProjLbfgsOp ... k`. -/
theorem thm_convergence_lbfgs_iter {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    {b : Y} {Z : Matrix.SymmFrobenius n} (mem : ℕ) {K τ₁ τ₂ ρ μ : ℝ} (ξ₀ : Y)
    (hbij : Function.Bijective (A.comp A.adjoint))
    (hS : (ProperCone.psdCone n).HasPrimalSlater A b)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let ξ := sdpProjLbfgsIter A b Z mem K τ₁ τ₂ ρ μ ξ₀
    let Q := sdpProjLbfgsOp A b Z mem K τ₁ τ₂ ρ μ ξ₀
    (∀ k : ℕ, Optimization.IsSPD (Q k)) ∧
      (∀ k : ℕ, sdpProjDualGrad A b Z (ξ k) ≠ 0 →
        let d := Optimization.lbfgsSafeguardDir (Q k) K τ₁ τ₂ (sdpProjDualGrad A b Z (ξ k))
        let m :=
          Optimization.lbfgsArmijoExp (sdpProjDualPhi A b Z) (sdpProjDualGrad A b Z) ρ μ (ξ k) d
        ⟪sdpProjDualGrad A b Z (ξ k), d⟫ ≤ -(τ₁ * ‖sdpProjDualGrad A b Z (ξ k)‖ ^ (2 + τ₂)) ∧
          ⟪sdpProjDualGrad A b Z (ξ k), d⟫ < 0 ∧
          sdpProjDualPhi A b Z (ξ k + ρ ^ m • d) ≤
            sdpProjDualPhi A b Z (ξ k) + μ * ρ ^ m * ⟪sdpProjDualGrad A b Z (ξ k), d⟫ ∧
          ∀ j : ℕ, j < m →
            sdpProjDualPhi A b Z (ξ k) + μ * ρ ^ j * ⟪sdpProjDualGrad A b Z (ξ k), d⟫ <
              sdpProjDualPhi A b Z (ξ k + ρ ^ j • d)) ∧
      (∀ k : ℕ, ξ k ∈ {y : Y | sdpProjDualPhi A b Z y ≤ sdpProjDualPhi A b Z ξ₀}) ∧
      Bornology.IsBounded (Set.range ξ) ∧
      (∃ ξHat : Y, MapClusterPt ξHat atTop ξ) ∧
      (∀ ξHat : Y, MapClusterPt ξHat atTop ξ →
        sdpProjDualGrad A b Z ξHat = 0 ∧
          IsMinOn (sdpProjDualPhi A b Z) Set.univ ξHat ∧
          ProperCone.IsConicProjKKT (ProperCone.psdCone n) A b Z
            ((ProperCone.psdCone n).proj (A.adjoint ξHat + Z))
            (sdpProjDualW A Z ξHat) ξHat ∧
          Tendsto (fun k ↦ sdpProjDualPhi A b Z (ξ k)) atTop
            (𝓝 (sdpProjDualPhi A b Z ξHat))) ∧
      Tendsto (fun k ↦ ‖sdpProjDualGrad A b Z (ξ k)‖) atTop (𝓝 0) := by
  dsimp only
  have hconv := thm_convergence_lbfgs hbij hS hτ₁ hτ₂ hρ0 hρ1 hμ0 hμ1
    (isModifiedLbfgsSeq_sdpProjLbfgsIter A b Z mem K τ₁ τ₂ ρ μ ξ₀)
  exact ⟨isSPD_sdpProjLbfgsOp A b Z mem K τ₁ τ₂ ρ μ ξ₀,
    hconv.1, hconv.2.1, hconv.2.2.1, hconv.2.2.2.1, hconv.2.2.2.2.1, hconv.2.2.2.2.2.2⟩

end ModifiedLbfgsFiniteDim

/-! ### 3. Connection between the projection SDP and the original SDP -/

section ConnectProjectionToOriginalSdp

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal iterate reconstruction `X̄ = Π_{𝕊₊ⁿ}(A* ξ + (XPrev - σ C))` from a dual projection
vector `ξ` at step size `σ`. -/
noncomputable def projToIpgmPrimal (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) (ξ : Y) : Matrix.SymmFrobenius n :=
  (ProperCone.psdCone n).proj (A.adjoint ξ + (XPrev - σ • C))

/-- Definitional equality for `Papers.arxiv_2105_14033.projToIpgmPrimal`. -/
lemma projToIpgmPrimal_def (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) :
    projToIpgmPrimal A C XPrev σ =
      fun ξ ↦ (ProperCone.psdCone n).proj (A.adjoint ξ + (XPrev - σ • C)) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.projToIpgmPrimal`. -/
@[simp, grind =]
lemma projToIpgmPrimal_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) (ξ : Y) :
    projToIpgmPrimal A C XPrev σ ξ =
      (ProperCone.psdCone n).proj (A.adjoint ξ + (XPrev - σ • C)) := by
  rfl

/-- Original-SDP dual multiplier reconstruction `y = (1 / σ) • ξ` from a dual projection vector
`ξ` at step size `σ`. -/
noncomputable def projToIpgmDualY (σ : ℝ) (ξ : Y) : Y :=
  (1 / σ) • ξ

omit [CompleteSpace Y] in
/-- Definitional equality for `Papers.arxiv_2105_14033.projToIpgmDualY`. -/
lemma projToIpgmDualY_def (σ : ℝ) :
    projToIpgmDualY (Y := Y) σ = fun ξ ↦ (1 / σ) • ξ := by
  rfl

omit [CompleteSpace Y] in
/-- Evaluation formula for `Papers.arxiv_2105_14033.projToIpgmDualY`. -/
@[simp, grind =]
lemma projToIpgmDualY_apply (σ : ℝ) (ξ : Y) :
    projToIpgmDualY σ ξ = (1 / σ) • ξ := by
  rfl

/-- Original-SDP dual slack reconstruction `S = (1 / σ) • W(ξ)` at `Z = XPrev - σ • C`. -/
noncomputable def projToIpgmDualS (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) (ξ : Y) : Matrix.SymmFrobenius n :=
  (1 / σ) • sdpProjDualW A (XPrev - σ • C) ξ

/-- Definitional equality for `Papers.arxiv_2105_14033.projToIpgmDualS`. -/
lemma projToIpgmDualS_def (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) :
    projToIpgmDualS A C XPrev σ = fun ξ ↦ (1 / σ) • sdpProjDualW A (XPrev - σ • C) ξ := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.projToIpgmDualS`. -/
@[simp, grind =]
lemma projToIpgmDualS_apply (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) (ξ : Y) :
    projToIpgmDualS A C XPrev σ ξ = (1 / σ) • sdpProjDualW A (XPrev - σ • C) ξ := by
  rfl

/-- Primal reconstruction `projToIpgmPrimal` agrees identically with `sdpProjPrimal` evaluated at
`Z = XPrev - σ • C` and `W = sdpProjDualW A (XPrev - σ • C) ξ`. -/
theorem projToIpgmPrimal_eq_sdpProjPrimal (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) (ξ : Y) :
    projToIpgmPrimal A C XPrev σ ξ =
      sdpProjPrimal A (XPrev - σ • C) (sdpProjDualW A (XPrev - σ • C) ξ) ξ := by
  rw [projToIpgmPrimal_apply, sdpProjPrimal_apply, ← sdpProjDualW_add_eq_proj A (XPrev - σ • C) ξ]
  abel

/-- PSD cone membership of the reconstructed primal iterate `projToIpgmPrimal`. -/
theorem projToIpgmPrimal_mem_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) (ξ : Y) :
    projToIpgmPrimal A C XPrev σ ξ ∈ ProperCone.psdCone n :=
  (ProperCone.psdCone n).proj_mem _

/-- PSD cone membership of the reconstructed dual slack `projToIpgmDualS` when `0 < σ`. -/
theorem projToIpgmDualS_mem_psdCone (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : 0 < σ) (ξ : Y) :
    projToIpgmDualS A C XPrev σ ξ ∈ ProperCone.psdCone n :=
  (ProperCone.psdCone n).smul_mem (sdpProjDualW_mem_psdCone A (XPrev - σ • C) ξ) (by positivity)

/-- Exact dual stationarity equation linking the projection SDP to the original SDP for `σ ≠ 0`:
`(1 / σ) • (X̄ - XPrev) = A* y + S - C`. -/
theorem projToIpgm_stationarity (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) {σ : ℝ} (hσ : σ ≠ 0) (ξ : Y) :
    (1 / σ) • (projToIpgmPrimal A C XPrev σ ξ - XPrev) =
      A.adjoint (projToIpgmDualY σ ξ) + projToIpgmDualS A C XPrev σ ξ - C := by
  have hX : projToIpgmPrimal A C XPrev σ ξ - XPrev =
      A.adjoint ξ + sdpProjDualW A (XPrev - σ • C) ξ - σ • C := by
    rw [projToIpgmPrimal_eq_sdpProjPrimal, sdpProjPrimal_apply]
    abel
  rw [hX, projToIpgmDualY_apply, projToIpgmDualS_apply, map_smul, smul_sub, smul_add, smul_smul,
    one_div_mul_cancel hσ, one_smul]

/-- Exact complementary slackness `⟪X̄, S⟫ = 0` between the reconstructed primal iterate and dual
slack. -/
theorem projToIpgm_compl_slack (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) (ξ : Y) :
    inner ℝ (projToIpgmPrimal A C XPrev σ ξ) (projToIpgmDualS A C XPrev σ ξ) = 0 := by
  rw [projToIpgmPrimal_apply, projToIpgmDualS_apply, real_inner_smul_right,
    inner_proj_sdpProjDualW_eq_zero, mul_zero]

/-- Exact identification of the original-SDP primal residual `A X̄ - b` with the Moreau-reduced
projection dual gradient `sdpProjDualGrad A b (XPrev - σ • C) ξ`. -/
theorem projToIpgm_primal_residual_eq_grad (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C XPrev : Matrix.SymmFrobenius n) (σ : ℝ) (ξ : Y) :
    A (projToIpgmPrimal A C XPrev σ ξ) - b = sdpProjDualGrad A b (XPrev - σ • C) ξ := by
  rw [projToIpgmPrimal_apply, sdpProjDualGrad_apply]

/-- **Main Bridge Theorem**: for `0 < σ`, any dual projection point `ξ` with
`‖sdpProjDualGrad A b (XPrev - σ • C) ξ‖ ≤ ε` produces an exact `IsIpgmStep` triple
`(projToIpgmPrimal, projToIpgmDualY, projToIpgmDualS)` for the projection step of `iPGM`. -/
theorem isIpgmStep_of_projDual_grad_le {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XPrev : Matrix.SymmFrobenius n} {σ ε : ℝ} {ξ : Y}
    (hσ : 0 < σ) (hgrad : ‖sdpProjDualGrad A b (XPrev - σ • C) ξ‖ ≤ ε) :
    IsIpgmStep A b C σ ε XPrev
      (projToIpgmPrimal A C XPrev σ ξ)
      (projToIpgmDualY σ ξ)
      (projToIpgmDualS A C XPrev σ ξ) := by
  rw [isIpgmStep_iff]
  refine ⟨projToIpgmPrimal_mem_psdCone A C XPrev σ ξ,
    projToIpgmDualS_mem_psdCone A C XPrev hσ ξ,
    ?_, ?_, projToIpgm_compl_slack A C XPrev σ ξ⟩
  · simpa only [projToIpgm_primal_residual_eq_grad] using hgrad
  · rw [projToIpgm_stationarity A C XPrev hσ.ne' ξ, sub_self]

end ConnectProjectionToOriginalSdp

section ConnectProjectionToOriginalSdpFiniteDim

variable {n Y : Type*} [Fintype n]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **End-to-End Subproblem Termination Corollary**: under `[FiniteDimensional ℝ Y]`,
nonsingularity `Function.Bijective (A.comp A.adjoint)`, primal Slater
`(ProperCone.psdCone n).HasPrimalSlater A b`, `0 < σ`, `0 < ε`, and valid modified L-BFGS
parameters, there exists a finite iteration index `k : ℕ` at which the `k`-th iterate
`ξ_k = sdpProjLbfgsIter A b (XPrev - σ • C) mem K τ₁ τ₂ ρ μ ξ₀ k` satisfies
`‖sdpProjDualGrad A b (XPrev - σ • C) ξ_k‖ ≤ ε`, and the reconstructed triple
`(projToIpgmPrimal, projToIpgmDualY, projToIpgmDualS)` satisfies `IsIpgmStep A b C σ ε XPrev`. -/
theorem exists_lbfgs_iterate_isIpgmStep
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XPrev : Matrix.SymmFrobenius n} {σ ε : ℝ}
    (mem : ℕ) {K τ₁ τ₂ ρ μ : ℝ} (ξ₀ : Y)
    (hbij : Function.Bijective (A.comp A.adjoint))
    (hS : (ProperCone.psdCone n).HasPrimalSlater A b)
    (hσ : 0 < σ) (hε : 0 < ε)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ k : ℕ,
      let ξk := sdpProjLbfgsIter A b (XPrev - σ • C) mem K τ₁ τ₂ ρ μ ξ₀ k
      ‖sdpProjDualGrad A b (XPrev - σ • C) ξk‖ ≤ ε ∧
        IsIpgmStep A b C σ ε XPrev
          (projToIpgmPrimal A C XPrev σ ξk)
          (projToIpgmDualY σ ξk)
          (projToIpgmDualS A C XPrev σ ξk) := by
  have hconv := thm_convergence_lbfgs_iter (A := A) (b := b) (Z := XPrev - σ • C) mem (K := K)
    (τ₁ := τ₁) (τ₂ := τ₂) (ρ := ρ) (μ := μ) ξ₀ hbij hS hτ₁ hτ₂ hρ0 hρ1 hμ0 hμ1
  have hgrad_lim := hconv.2.2.2.2.2.2
  obtain ⟨k, hk⟩ := (hgrad_lim.eventually (Iio_mem_nhds hε)).exists
  refine ⟨k, hk.le, isIpgmStep_of_projDual_grad_le hσ hk.le⟩

end ConnectProjectionToOriginalSdpFiniteDim

/-! ### 4. Non-vacuity `Fin 2` witness -/

section FinTwoWitness

/-- Concrete `Fin 2` non-vacuity witness on `(sdpConstraintOp finTwoTraceFamily, !₂[1],
finTwoDiagCost)` at `XPrev = (1 / 2) • (E₀₀ + E₁₁)`, `σ = 1`, `ε = 1 / 10`, verifying
non-optimality at `ξ₀ = 0`, `thm_convergence_lbfgs_iter`, `exists_lbfgs_iterate_isIpgmStep`, and
exact `IsIpgmStep` satisfaction at the closed-form dual optimizer `ξStar = !₂[3 / 2]`. -/
theorem finTwo_lbfgs_and_ipgm_bridge_witness :
    let A := sdpConstraintOp finTwoTraceFamily
    let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let C : Matrix.SymmFrobenius (Fin 2) := finTwoDiagCost
    let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let XPrev : Matrix.SymmFrobenius (Fin 2) := (1 / 2 : ℝ) • (E₀ + E₁)
    let σ : ℝ := 1
    let ε : ℝ := 1 / 10
    let Z : Matrix.SymmFrobenius (Fin 2) := XPrev - σ • C
    let ξStar : EuclideanSpace ℝ (Fin 1) := !₂[3 / 2]
    let ξ := sdpProjLbfgsIter A b Z 5 10 1 1 (1 / 2) (1 / 4) 0
    Function.Bijective (A.comp A.adjoint) ∧
      (ProperCone.psdCone (Fin 2)).HasPrimalSlater A b ∧
      sdpProjDualGrad A b Z 0 ≠ 0 ∧
      sdpProjDualGrad A b Z ξStar = 0 ∧
      IsMinOn (sdpProjDualPhi A b Z) Set.univ ξStar ∧
      ProperCone.IsConicProjKKT (ProperCone.psdCone (Fin 2)) A b Z E₀ 0 ξStar ∧
      IsIpgmStep A b C σ ε XPrev
        (projToIpgmPrimal A C XPrev σ ξStar)
        (projToIpgmDualY σ ξStar)
        (projToIpgmDualS A C XPrev σ ξStar) ∧
      Bornology.IsBounded (Set.range ξ) ∧
      Tendsto (fun k ↦ ‖sdpProjDualGrad A b Z (ξ k)‖) atTop (𝓝 0) ∧
      ∃ k : ℕ,
        ‖sdpProjDualGrad A b Z (ξ k)‖ ≤ ε ∧
          IsIpgmStep A b C σ ε XPrev
            (projToIpgmPrimal A C XPrev σ (ξ k))
            (projToIpgmDualY σ (ξ k))
            (projToIpgmDualS A C XPrev σ (ξ k)) := by
  dsimp only
  let A := sdpConstraintOp finTwoTraceFamily
  let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let C : Matrix.SymmFrobenius (Fin 2) := finTwoDiagCost
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let XPrev : Matrix.SymmFrobenius (Fin 2) := (1 / 2 : ℝ) • (E₀ + E₁)
  let σ : ℝ := 1
  let ε : ℝ := 1 / 10
  let Z : Matrix.SymmFrobenius (Fin 2) := XPrev - σ • C
  let ξStar : EuclideanSpace ℝ (Fin 1) := !₂[3 / 2]
  have hsurj : Function.Surjective A := finTwo_sdp_kkt_and_slater_witness.1
  have hbij : Function.Bijective (A.comp A.adjoint) :=
    ProperCone.bijective_comp_adjoint_iff_surjective.mpr hsurj
  have hS : (ProperCone.psdCone (Fin 2)).HasPrimalSlater A b :=
    finTwo_sdp_kkt_and_slater_witness.2.1
  have hE₀_psd : E₀ ∈ ProperCone.psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 0
  have hE₁_psd : E₁ ∈ ProperCone.psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 1
  have hAE₀ : A E₀ = b := finTwo_sdp_kkt_and_slater_witness.2.2.2.1.1
  have hnegZ_psd : -Z ∈ ProperCone.psdCone (Fin 2) := by
    have hnegZ_eq : -Z = (1 / 2 : ℝ) • E₀ + (3 / 2 : ℝ) • E₁ := by
      dsimp only [Z, XPrev, σ, C]
      rw [finTwoDiagCost_def]
      change -((1 / 2 : ℝ) • (E₀ + E₁) - (1 : ℝ) • (E₀ + (2 : ℝ) • E₁)) =
        (1 / 2 : ℝ) • E₀ + (3 / 2 : ℝ) • E₁
      module
    rw [hnegZ_eq]
    exact (ProperCone.psdCone (Fin 2)).add_mem
      ((ProperCone.psdCone (Fin 2)).smul_mem hE₀_psd (by norm_num))
      ((ProperCone.psdCone (Fin 2)).smul_mem hE₁_psd (by norm_num))
  have hgrad_zero_ne : sdpProjDualGrad A b Z 0 ≠ 0 := by
    have hprojZ : (ProperCone.psdCone (Fin 2)).proj Z = 0 :=
      ProperCone.proj_eq_zero_iff.mpr (ProperCone.mem_polar_psdCone_iff.mpr hnegZ_psd)
    rw [sdpProjDualGrad_apply, map_zero, zero_add, hprojZ, map_zero, zero_sub, neg_ne_zero]
    intro hb0
    have h0 : b.ofLp 0 = (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) hb0
    norm_num [b] at h0
  have hAdj : A.adjoint ξStar + 0 = E₀ - Z := by
    rw [add_zero, adjoint_sdpConstraintOp, Fin.sum_univ_one, finTwoTraceFamily_apply]
    dsimp only [Z, XPrev, σ, C]
    rw [finTwoDiagCost_def]
    change (ξStar.ofLp 0) • (E₀ + E₁) =
      E₀ - ((1 / 2 : ℝ) • (E₀ + E₁) - (1 : ℝ) • (E₀ + (2 : ℝ) • E₁))
    have hξ0 : ξStar.ofLp 0 = 3 / 2 := rfl
    rw [hξ0]
    module
  have hkkt : ProperCone.IsConicProjKKT (ProperCone.psdCone (Fin 2)) A b Z E₀ 0 ξStar := by
    rw [ProperCone.isConicProjKKT_iff, ProperCone.mem_primalFeasible_iff,
      ProperCone.innerDual_psdCone]
    exact ⟨⟨hE₀_psd, hAE₀⟩, (ProperCone.psdCone (Fin 2)).zero_mem, inner_zero_right E₀, hAdj⟩
  have hmin : IsMinOn (sdpProjDualPhi A b Z) Set.univ ξStar :=
    (ProperCone.isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi.mp hkkt).2.2
  have hgrad0 : sdpProjDualGrad A b Z ξStar = 0 :=
    isMinOn_sdpProjDualPhi_iff_grad_eq_zero.mp hmin
  have hipgm_star : IsIpgmStep A b C σ ε XPrev
      (projToIpgmPrimal A C XPrev σ ξStar)
      (projToIpgmDualY σ ξStar)
      (projToIpgmDualS A C XPrev σ ξStar) := by
    refine isIpgmStep_of_projDual_grad_le (by norm_num : (0 : ℝ) < σ) ?_
    rw [hgrad0, norm_zero]
    norm_num [ε]
  have hconv := thm_convergence_lbfgs_iter (A := A) (b := b) (Z := Z) 5
    (K := 10) (τ₁ := 1) (τ₂ := 1) (ρ := 1 / 2) (μ := 1 / 4) (0 : EuclideanSpace ℝ (Fin 1))
    hbij hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hex_step := exists_lbfgs_iterate_isIpgmStep (A := A) (b := b) (C := C) (XPrev := XPrev)
    (σ := σ) (ε := ε) 5 (K := 10) (τ₁ := 1) (τ₂ := 1) (ρ := 1 / 2) (μ := 1 / 4)
    (0 : EuclideanSpace ℝ (Fin 1)) hbij hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hbij, hS, hgrad_zero_ne, hgrad0, hmin, hkkt, hipgm_star, hconv.2.2.2.1,
    hconv.2.2.2.2.2.2, hex_step⟩

end FinTwoWitness

end Papers.arxiv_2105_14033
