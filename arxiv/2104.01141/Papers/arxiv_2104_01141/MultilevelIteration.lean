module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, "Multilevel
   Iteration Method for Binary Stochastic Transport Problems", arXiv:2104.01141,
   https://arxiv.org/abs/2104.01141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01141.Level1Contraction

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multilevel V-Cycle Method, Prolongation Conservation Laws, and Fixed-Point Theory

Formalization of Section 3 (Level 2 downward coupled LOYM Gauss–Seidel sweeps, Level 3 coarse
ensemble LOQD solve and prolongation, Level 2 upward decoupled modified LOYM solve, prolongation
of material scalar/partial/angular fluxes, full 5-stage $V$-cycle transition, pre-convergence
conservation laws, and bidirectional fixed-point equivalence with the high-order LP BSM transport
equations) of Dmitriy Y. Anistratov, *Multilevel Iteration Method for Binary Stochastic Transport
Problems*, arXiv:2104.01141, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_01141.IsSingleMaterialLOYMStep`, `IsLevel2LOYMGSStep`:
  downward Level 2 single-sweep Gauss–Seidel step solving the coupled material LOYM equations
  (`IsBSMTransportSolution.isLevel2LOYMGSStep`).
* `Papers.arxiv_2104_01141.prolongMaterialScalarFlux`, `prolongMaterialPartialPos`,
  `prolongMaterialPartialNeg`, `prolongAngularFlux`:
  nonlinear multiplicative prolongation operators back from Level 3 / Level 2 to the material
  fluxes $\phi_\ell^{(s+1)}$, $\tilde\phi_\ell^{\pm(s+1)}$, and $\psi_\ell^{(s+1)}$, together with
  exact pre-convergence ensemble conservation (`prolongMaterialScalarFlux_ensemble_eq`,
  `prolongMaterialPartialPos_ensemble_eq`, `prolongMaterialPartialNeg_ensemble_eq`,
  `prolongAngularFlux_partialScalar`, `prolongAngularFlux_scalarFluxMoment`,
  `prolongAngularFlux_ensembleScalarFluxMoment`), half-range closure invariance
  (`prolongAngularFlux_half_closures_invariant`), positivity preservation, and identity at fixed
  points.
* `Papers.arxiv_2104_01141.IsVCycleTrace`, `IsVCycleStep`:
  complete 5-stage multilevel $V$-cycle transition combining Level 1 inner GS sweeps, high-order
  closures, downward Level 2 LOYM GS sweep, Level 3 LOQD ensemble solve and prolongation, upward
  Level 2 modified LOYM solve, recomputed $(s+1)$ prolongation, and conservation / closure
  invariance along traces (`IsVCycleTrace.ensemble_scalar_conservation`,
  `IsVCycleTrace.half_closures_invariant`).
* `Papers.arxiv_2104_01141.IsBSMTransportSolution.isVCycleFixedPoint`,
  `IsVCycleTrace.isBSMTransportSolution_of_stationary`:
  bidirectional fixed-point theorem proving that every positive classical LP BSM transport
  solution is an exact zero-bias $V$-cycle fixed point, and conversely every positive stationary
  $V$-cycle fixed point satisfies `IsBSMTransportSolution`, instantiated on
  `linearAnisotropicWitness_isSolution` and `heterogeneousAbsorberWitness_isSolution`.

## Source correspondence

* Section 3 (Figure 1, Algorithm 1):
  - Level 2 downward LOYM Gauss–Seidel sweep: `IsSingleMaterialLOYMStep`, `IsLevel2LOYMGSStep`.
  - Level 3 coarse ensemble LOQD & prolongation: `IsLOQDSolution`, `prolongPhiPos`,
    `prolongPhiNeg`, `prolongJPos`, `prolongJNeg`.
  - Level 2 upward decoupled modified LOYM: `IsModifiedLOYMSolution`.
  - Prolongation to material scalar, partial scalar, and angular fluxes:
    `prolongMaterialScalarFlux`, `prolongMaterialPartialPos`, `prolongMaterialPartialNeg`,
    `prolongAngularFlux`, `IsVCycleTrace`, `IsVCycleStep`.

## Formalization notes

* Minor pseudocode loop-guard convention in Algorithm 1: initializing `n = 0` followed by
  `while n ≤ n_max do n = n + 1 ...` would execute `n_max + 1` inner sweeps if read literally,
  whereas the surrounding text ("The number of GS cycles equals $n_{\max}$", assignment
  $\psi_\ell^{(s+1/3)} \leftarrow \psi_\ell^{(n_{\max}, s+1/3)}$, and Section 4 testing one and two
  inner GS iterations $n_{\max} = 1, 2$) specifies executing `n_max` sweeps; `IsLevel1GSCycles`,
  `level1GSCycles`, `IsVCycleTrace`, and `IsVCycleStep` are parameterized directly by the exact
  inner cycle count `nCycles : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2104_01141

open MeasureTheory Set Filter
open scoped Topology

/-! ### Level 2 Downward Coupled LOYM Gauss–Seidel Step -/

/-- Single-material half-range LOYM boundary-value problem in the downward Level 2 Gauss–Seidel
sweep: solving for material $\ell$'s partial scalar fluxes $(\phi_\ell^+, \phi_\ell^-)$ given
closures `cf`, cross-material partial scalar fluxes `φOtherPos`, `φOtherNeg`, and boundary
conditions `bc`. -/
structure IsSingleMaterialLOYMStep (M : BinaryStochasticMedium)
    (q : BinaryMaterial → ℝ → ℝ) (bc : SlabBoundaryCond)
    (cf : LOYMClosureFactors) (φOtherPos φOtherNeg : ℝ → ℝ)
    (ℓ : BinaryMaterial) (φPos φNeg : ℝ → ℝ) : Prop where
  /-- Interior differentiability of $p_\ell (C_\ell^+ \phi_\ell^+ + C_\ell^- \phi_\ell^-)$. -/
  diff_current : ∀ x ∈ Ioo 0 M.slabWidth,
    DifferentiableAt ℝ (fun y ↦ M.prob ℓ * (cf.cPlus ℓ y * φPos y + cf.cNeg ℓ y * φNeg y)) x
  /-- Interior differentiability of $p_\ell (E_\ell^+ \phi_\ell^+ + E_\ell^- \phi_\ell^-)$. -/
  diff_second : ∀ x ∈ Ioo 0 M.slabWidth,
    DifferentiableAt ℝ (fun y ↦ M.prob ℓ * (cf.ePlus ℓ y * φPos y + cf.eNeg ℓ y * φNeg y)) x
  /-- Zeroth-moment LOYM balance equation for material $\ell$ with lagged cross-material flux. -/
  loym0 : ∀ x ∈ Ioo 0 M.slabWidth,
    deriv (fun y ↦ M.prob ℓ * (cf.cPlus ℓ y * φPos y + cf.cNeg ℓ y * φNeg y)) x +
      (M.sigmaA ℓ + cf.cPlus ℓ x / M.chordLength ℓ) * M.prob ℓ * φPos x +
      (M.sigmaA ℓ - cf.cNeg ℓ x / M.chordLength ℓ) * M.prob ℓ * φNeg x =
      (M.prob ℓ.other / M.chordLength ℓ.other) *
        (cf.cPlus ℓ.other x * φOtherPos x - cf.cNeg ℓ.other x * φOtherNeg x) +
        M.prob ℓ * q ℓ x
  /-- First-moment LOYM equation for material $\ell$ with lagged cross-material flux. -/
  loym1 : ∀ x ∈ Ioo 0 M.slabWidth,
    deriv (fun y ↦ M.prob ℓ * (cf.ePlus ℓ y * φPos y + cf.eNeg ℓ y * φNeg y)) x +
      (M.sigmaT ℓ * cf.cPlus ℓ x + cf.ePlus ℓ x / M.chordLength ℓ) * M.prob ℓ * φPos x +
      (M.sigmaT ℓ * cf.cNeg ℓ x - cf.eNeg ℓ x / M.chordLength ℓ) * M.prob ℓ * φNeg x =
      (M.prob ℓ.other / M.chordLength ℓ.other) *
        (cf.ePlus ℓ.other x * φOtherPos x - cf.eNeg ℓ.other x * φOtherNeg x)
  /-- Left inflow boundary condition $\phi_\ell^+(0) = \phi_\ell^{in,+}$. -/
  bc_left : φPos 0 = bc.phiInPos ℓ
  /-- Right inflow boundary condition $\phi_\ell^-(X) = \phi_\ell^{in,-}$. -/
  bc_right : φNeg M.slabWidth = bc.phiInNeg ℓ

/-- Single downward Level 2 Gauss–Seidel sweep over the coupled LOYM equations: first solve for
material 1 using `ΦPrev.pos .mat2`, `ΦPrev.neg .mat2`, then solve for material 2 using the updated
`ΦNext.pos .mat1`, `ΦNext.neg .mat1`. -/
structure IsLevel2LOYMGSStep (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (cf : LOYMClosureFactors)
    (ΦPrev ΦNext : PartialScalarFluxes) : Prop where
  /-- Material 1 downward LOYM solve using lagged material 2 partial fluxes. -/
  step_mat1 : IsSingleMaterialLOYMStep M q bc cf (ΦPrev.pos .mat2) (ΦPrev.neg .mat2)
    .mat1 (ΦNext.pos .mat1) (ΦNext.neg .mat1)
  /-- Material 2 downward LOYM solve using newly updated material 1 partial fluxes. -/
  step_mat2 : IsSingleMaterialLOYMStep M q bc cf (ΦNext.pos .mat1) (ΦNext.neg .mat1)
    .mat2 (ΦNext.pos .mat2) (ΦNext.neg .mat2)

/-- Equivalence between `IsLOYMSolution` and a stationary fixed point of `IsLevel2LOYMGSStep`. -/
theorem isLOYMSolution_iff_isLevel2LOYMGSStep_self (M : BinaryStochasticMedium)
    (q : BinaryMaterial → ℝ → ℝ) (bc : SlabBoundaryCond) (cf : LOYMClosureFactors)
    (Φ : PartialScalarFluxes) :
    IsLOYMSolution M q bc cf Φ ↔ IsLevel2LOYMGSStep M q bc cf Φ Φ := by
  constructor
  · intro h
    refine ⟨⟨h.diff_current .mat1, h.diff_second .mat1,
        fun x hx ↦ by simpa using h.loym0 .mat1 x hx,
        fun x hx ↦ by simpa using h.loym1 .mat1 x hx,
        h.bc_left .mat1, h.bc_right .mat1⟩,
      ⟨h.diff_current .mat2, h.diff_second .mat2,
        fun x hx ↦ by simpa using h.loym0 .mat2 x hx,
        fun x hx ↦ by simpa using h.loym1 .mat2 x hx,
        h.bc_left .mat2, h.bc_right .mat2⟩⟩
  · intro h
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩ <;>
      cases ℓ
    · exact h.step_mat1.diff_current
    · exact h.step_mat2.diff_current
    · exact h.step_mat1.diff_second
    · exact h.step_mat2.diff_second
    · exact h.step_mat1.loym0
    · exact h.step_mat2.loym0
    · exact h.step_mat1.loym1
    · exact h.step_mat2.loym1
    · exact h.step_mat1.bc_left
    · exact h.step_mat2.bc_left
    · exact h.step_mat1.bc_right
    · exact h.step_mat2.bc_right

/-- Every classical LP BSM transport solution with nonvanishing half-range partial fluxes is a
stationary fixed point of `IsLevel2LOYMGSStep`. -/
theorem IsBSMTransportSolution.isLevel2LOYMGSStep {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxPos (ψ ℓ x) ≠ 0)
    (hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxNeg (ψ ℓ x) ≠ 0) :
    IsLevel2LOYMGSStep M q bc (.ofAngularFlux ψ) (.ofAngularFlux ψ) (.ofAngularFlux ψ) :=
  (isLOYMSolution_iff_isLevel2LOYMGSStep_self M q bc _ _).mp (hsol.isLOYMSolution hpos hneg)

/-! ### Prolongation Operators Back to Material Scalar, Partial, and Angular Fluxes -/

/-- Nonlinear multiplicative prolongation of the material scalar flux from Level 2 / Level 3:
$\phi_\ell^{(s+1)}(x) = (\phi_\ell^{-(s+1)}(x) + \phi_\ell^{+(s+1)}(x))
\frac{\langle\phi\rangle^{(s+1)}(x)}{\sum_{\ell'=1}^2 p_{\ell'}(\phi_{\ell'}^{-(s+1)}(x) +
\phi_{\ell'}^{+(s+1)}(x))}$, using the upward modified LOYM scalar flux
$\phi_\ell^{(s+1,\mathrm{mod})} = \phi_\ell^{+(s+1)} + \phi_\ell^{-(s+1)}$ and the Level 3
coarse scalar flux $\langle\phi\rangle^{(s+1)}$. -/
noncomputable def prolongMaterialScalarFlux (M : BinaryStochasticMedium)
    (ΦMod : PartialScalarFluxes) (avgPhiCoarse : ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) : ℝ :=
  ΦMod.scalarFlux ℓ x *
    (avgPhiCoarse x / M.ensembleAvg (fun m ↦ ΦMod.scalarFlux m x))

/-- Nonlinear half-range positive prolongation factor (used to rescale $\psi_\ell^{(s+1/3)}$ for
$\mu \ge 0$): $\tilde\phi_\ell^{+(s+1)}(x) = \phi_\ell^{+(s+1)}(x)
\frac{\langle\phi^+\rangle^{(s+1)}(x)}{\sum_{\ell'=1}^2 p_{\ell'}\phi_{\ell'}^{+(s+1)}(x)}$. -/
noncomputable def prolongMaterialPartialPos (M : BinaryStochasticMedium)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext : ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) : ℝ :=
  ΦMod.pos ℓ x * (avgPhiPosNext x / M.ensembleAvg (fun m ↦ ΦMod.pos m x))

/-- Nonlinear half-range negative prolongation factor (used to rescale $\psi_\ell^{(s+1/3)}$ for
$\mu < 0$): $\tilde\phi_\ell^{-(s+1)}(x) = \phi_\ell^{-(s+1)}(x)
\frac{\langle\phi^-\rangle^{(s+1)}(x)}{\sum_{\ell'=1}^2 p_{\ell'}\phi_{\ell'}^{-(s+1)}(x)}$. -/
noncomputable def prolongMaterialPartialNeg (M : BinaryStochasticMedium)
    (ΦMod : PartialScalarFluxes) (avgPhiNegNext : ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) : ℝ :=
  ΦMod.neg ℓ x * (avgPhiNegNext x / M.ensembleAvg (fun m ↦ ΦMod.neg m x))

/-- Nonlinear multiplicative prolongation of the high-order material angular flux
$\psi_\ell^{(s+1)}$ from the inner Level 1 iterate $\psi_\ell^{(s+1/3)}$ using the prolonged
half-range partial fluxes $\tilde\phi_\ell^{\pm(s+1)}$:
$\psi_\ell^{(s+1)}(x, \mu) = \psi_\ell^{(s+1/3)}(x, \mu)
\frac{\tilde\phi_\ell^{\pm(s+1)}(x)}{\phi_\ell^{\pm(s+1/3)}(x)}$ on $\mu \ge 0$ and $\mu < 0$
respectively. -/
noncomputable def prolongAngularFlux (M : BinaryStochasticMedium)
    (ψHigh : BinaryMaterial → ℝ → ℝ → ℝ)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext avgPhiNegNext : ℝ → ℝ)
    (ℓ : BinaryMaterial) (x μ : ℝ) : ℝ :=
  if 0 ≤ μ then
    ψHigh ℓ x μ *
      (prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x / partialFluxPos (ψHigh ℓ x))
  else
    ψHigh ℓ x μ *
      (prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x / partialFluxNeg (ψHigh ℓ x))

lemma prolongMaterialScalarFlux_def (M : BinaryStochasticMedium)
    (ΦMod : PartialScalarFluxes) (avgPhiCoarse : ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    prolongMaterialScalarFlux M ΦMod avgPhiCoarse ℓ x =
      ΦMod.scalarFlux ℓ x *
        (avgPhiCoarse x / M.ensembleAvg (fun m ↦ ΦMod.scalarFlux m x)) := rfl

lemma prolongMaterialPartialPos_def (M : BinaryStochasticMedium)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext : ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x =
      ΦMod.pos ℓ x * (avgPhiPosNext x / M.ensembleAvg (fun m ↦ ΦMod.pos m x)) := rfl

lemma prolongMaterialPartialNeg_def (M : BinaryStochasticMedium)
    (ΦMod : PartialScalarFluxes) (avgPhiNegNext : ℝ → ℝ) (ℓ : BinaryMaterial) (x : ℝ) :
    prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x =
      ΦMod.neg ℓ x * (avgPhiNegNext x / M.ensembleAvg (fun m ↦ ΦMod.neg m x)) := rfl

lemma prolongAngularFlux_of_nonneg (M : BinaryStochasticMedium)
    (ψHigh : BinaryMaterial → ℝ → ℝ → ℝ)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext avgPhiNegNext : ℝ → ℝ)
    (ℓ : BinaryMaterial) (x : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ =
      ψHigh ℓ x μ *
        (prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x / partialFluxPos (ψHigh ℓ x)) := by
  simp [prolongAngularFlux, hμ]

lemma prolongAngularFlux_of_neg (M : BinaryStochasticMedium)
    (ψHigh : BinaryMaterial → ℝ → ℝ → ℝ)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext avgPhiNegNext : ℝ → ℝ)
    (ℓ : BinaryMaterial) (x : ℝ) {μ : ℝ} (hμ : μ < 0) :
    prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ =
      ψHigh ℓ x μ *
        (prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x / partialFluxNeg (ψHigh ℓ x)) := by
  have hnl : ¬ 0 ≤ μ := not_le.mpr hμ
  simp [prolongAngularFlux, hnl]

/-- **Pre-convergence ensemble scalar flux conservation**: regardless of convergence stage, the
prolonged material scalar fluxes $\phi_\ell^{(s+1)}$ sum with Markov probabilities $p_\ell$ to
the Level 3 coarse ensemble scalar flux $\langle\phi\rangle^{(s+1)}(x)$ whenever
$\sum_\ell p_\ell(\phi_\ell^{+(s+1)} + \phi_\ell^{-(s+1)}) \neq 0$. -/
theorem prolongMaterialScalarFlux_ensemble_eq (M : BinaryStochasticMedium)
    (ΦMod : PartialScalarFluxes) (avgPhiCoarse : ℝ → ℝ) {x : ℝ}
    (hne : M.ensembleAvg (fun m ↦ ΦMod.scalarFlux m x) ≠ 0) :
    M.ensembleAvg (fun ℓ ↦ prolongMaterialScalarFlux M ΦMod avgPhiCoarse ℓ x) =
      avgPhiCoarse x := by
  simp only [BinaryStochasticMedium.ensembleAvg_def, prolongMaterialScalarFlux_def] at hne ⊢
  set D := M.prob .mat1 * ΦMod.scalarFlux .mat1 x + M.prob .mat2 * ΦMod.scalarFlux .mat2 x
  have hD : D ≠ 0 := hne
  calc M.prob .mat1 * (ΦMod.scalarFlux .mat1 x * (avgPhiCoarse x / D)) +
        M.prob .mat2 * (ΦMod.scalarFlux .mat2 x * (avgPhiCoarse x / D))
      = D * (avgPhiCoarse x / D) := by ring
    _ = avgPhiCoarse x := mul_div_cancel₀ _ hD

/-- **Pre-convergence positive half-range ensemble conservation**: the prolonged positive partial
fluxes $\tilde\phi_\ell^{+(s+1)}$ sum with Markov probabilities $p_\ell$ to
$\langle\phi^+\rangle^{(s+1)}(x)$ whenever $\sum_\ell p_\ell \phi_\ell^{+(s+1)}(x) \neq 0$. -/
theorem prolongMaterialPartialPos_ensemble_eq (M : BinaryStochasticMedium)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext : ℝ → ℝ) {x : ℝ}
    (hne : M.ensembleAvg (fun m ↦ ΦMod.pos m x) ≠ 0) :
    M.ensembleAvg (fun ℓ ↦ prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x) =
      avgPhiPosNext x := by
  simp only [BinaryStochasticMedium.ensembleAvg_def, prolongMaterialPartialPos_def] at hne ⊢
  set D := M.prob .mat1 * ΦMod.pos .mat1 x + M.prob .mat2 * ΦMod.pos .mat2 x
  have hD : D ≠ 0 := hne
  calc M.prob .mat1 * (ΦMod.pos .mat1 x * (avgPhiPosNext x / D)) +
        M.prob .mat2 * (ΦMod.pos .mat2 x * (avgPhiPosNext x / D))
      = D * (avgPhiPosNext x / D) := by ring
    _ = avgPhiPosNext x := mul_div_cancel₀ _ hD

/-- **Pre-convergence negative half-range ensemble conservation**: the prolonged negative partial
fluxes $\tilde\phi_\ell^{-(s+1)}$ sum with Markov probabilities $p_\ell$ to
$\langle\phi^-\rangle^{(s+1)}(x)$ whenever $\sum_\ell p_\ell \phi_\ell^{-(s+1)}(x) \neq 0$. -/
theorem prolongMaterialPartialNeg_ensemble_eq (M : BinaryStochasticMedium)
    (ΦMod : PartialScalarFluxes) (avgPhiNegNext : ℝ → ℝ) {x : ℝ}
    (hne : M.ensembleAvg (fun m ↦ ΦMod.neg m x) ≠ 0) :
    M.ensembleAvg (fun ℓ ↦ prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x) =
      avgPhiNegNext x := by
  simp only [BinaryStochasticMedium.ensembleAvg_def, prolongMaterialPartialNeg_def] at hne ⊢
  set D := M.prob .mat1 * ΦMod.neg .mat1 x + M.prob .mat2 * ΦMod.neg .mat2 x
  have hD : D ≠ 0 := hne
  calc M.prob .mat1 * (ΦMod.neg .mat1 x * (avgPhiNegNext x / D)) +
        M.prob .mat2 * (ΦMod.neg .mat2 x * (avgPhiNegNext x / D))
      = D * (avgPhiNegNext x / D) := by ring
    _ = avgPhiNegNext x := mul_div_cancel₀ _ hD

/-- **Exact half-range partial flux matching under angular prolongation**: at any stage, the
half-range moments of `prolongAngularFlux` reproduce the prolonged partial scalar fluxes
$\tilde\phi_\ell^{+(s+1)}(x)$ and $\tilde\phi_\ell^{-(s+1)}(x)$ whenever the inner Level 1 partial
fluxes are nonzero. -/
theorem prolongAngularFlux_partialScalar (M : BinaryStochasticMedium)
    (ψHigh : BinaryMaterial → ℝ → ℝ → ℝ)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext avgPhiNegNext : ℝ → ℝ)
    {ℓ : BinaryMaterial} {x : ℝ}
    (hpos : partialFluxPos (ψHigh ℓ x) ≠ 0) (hneg : partialFluxNeg (ψHigh ℓ x) ≠ 0) :
    partialFluxPos (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
        prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x ∧
      partialFluxNeg (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
        prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x := by
  constructor
  · rw [partialFluxPos_def]
    have heq : (∫ μ in (0 : ℝ)..1,
          prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ) =
        ∫ μ in (0 : ℝ)..1, ψHigh ℓ x μ *
          (prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x / partialFluxPos (ψHigh ℓ x)) :=
      intervalIntegral.integral_congr fun μ hμ ↦ by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hμ
        exact prolongAngularFlux_of_nonneg M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x hμ.1
    rw [heq, intervalIntegral.integral_mul_const, ← partialFluxPos_def, mul_div_cancel₀ _ hpos]
  · rw [partialFluxNeg_def]
    have hcon : ∀ᵐ μ ∂volume, μ ∈ uIoc (-1 : ℝ) 0 →
        prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ =
          ψHigh ℓ x μ *
            (prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x / partialFluxNeg (ψHigh ℓ x)) := by
      have hne0 : ({0} : Set ℝ)ᶜ ∈ ae volume := by
        rw [compl_mem_ae_iff]; exact measure_singleton 0
      filter_upwards [hne0] with μ hμ0 hμ
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hμ
      exact prolongAngularFlux_of_neg M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x
        (lt_of_le_of_ne hμ.2 (by simpa using hμ0))
    rw [intervalIntegral.integral_congr_ae hcon, intervalIntegral.integral_mul_const,
      ← partialFluxNeg_def, mul_div_cancel₀ _ hneg]

/-- **Exact material scalar-flux evaluation under angular prolongation**: integrating
`prolongAngularFlux` over $\mu \in [-1, 1]$ yields
$\tilde\phi_\ell^{+(s+1)}(x) + \tilde\phi_\ell^{-(s+1)}(x)$. -/
theorem prolongAngularFlux_scalarFluxMoment (M : BinaryStochasticMedium)
    (ψHigh : BinaryMaterial → ℝ → ℝ → ℝ)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext avgPhiNegNext : ℝ → ℝ)
    {ℓ : BinaryMaterial} {x : ℝ}
    (hint : IntervalIntegrable (fun μ ↦ ψHigh ℓ x μ) volume (-1) 1)
    (hpos : partialFluxPos (ψHigh ℓ x) ≠ 0) (hneg : partialFluxNeg (ψHigh ℓ x) ≠ 0) :
    scalarFluxMoment (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
      prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x +
        prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x := by
  have h1 : IntervalIntegrable
      (fun μ ↦ prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ)
      volume (-1) 0 := by
    have hmul : IntervalIntegrable (fun μ ↦ ψHigh ℓ x μ *
        (prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x / partialFluxNeg (ψHigh ℓ x)))
        volume (-1) 0 :=
      (hint.mono_set (uIcc_subset_uIcc_left (by norm_num))).mul_const _
    refine hmul.congr_ae ?_
    have hne0 : ({0} : Set ℝ)ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff]; exact measure_singleton 0
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne0] with μ hμ0 hμ
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hμ
    exact (prolongAngularFlux_of_neg M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x
      (lt_of_le_of_ne hμ.2 (by simpa using hμ0))).symm
  have h2 : IntervalIntegrable
      (fun μ ↦ prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ)
      volume 0 1 :=
    ((hint.mono_set (uIcc_subset_uIcc_right (by norm_num))).mul_const _).congr
      fun μ hμ ↦ by
        rw [uIoc_of_le zero_le_one] at hμ
        exact (prolongAngularFlux_of_nonneg M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x
          hμ.1.le).symm
  have hint_p : IntervalIntegrable
      (fun μ ↦ prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ)
      volume (-1) 1 := h1.trans h2
  rw [scalarFluxMoment_eq_add_partials hint_p,
    (prolongAngularFlux_partialScalar M ψHigh ΦMod avgPhiPosNext avgPhiNegNext hpos hneg).1,
    (prolongAngularFlux_partialScalar M ψHigh ΦMod avgPhiPosNext avgPhiNegNext hpos hneg).2]

/-- **Ensemble scalar flux conservation of prolonged angular flux**: the Markov ensemble average
of $\int_{-1}^1 \psi_\ell^{(s+1)}(x, \mu)\,d\mu$ equals
$\langle\phi^+\rangle^{(s+1)}(x) + \langle\phi^-\rangle^{(s+1)}(x)$. -/
theorem prolongAngularFlux_ensembleScalarFluxMoment (M : BinaryStochasticMedium)
    (ψHigh : BinaryMaterial → ℝ → ℝ → ℝ)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext avgPhiNegNext : ℝ → ℝ) {x : ℝ}
    (hint : ∀ ℓ, IntervalIntegrable (fun μ ↦ ψHigh ℓ x μ) volume (-1) 1)
    (hpos : ∀ ℓ, partialFluxPos (ψHigh ℓ x) ≠ 0)
    (hneg : ∀ ℓ, partialFluxNeg (ψHigh ℓ x) ≠ 0)
    (hm_pos : M.ensembleAvg (fun m ↦ ΦMod.pos m x) ≠ 0)
    (hm_neg : M.ensembleAvg (fun m ↦ ΦMod.neg m x) ≠ 0) :
    M.ensembleAvg (fun ℓ ↦
        scalarFluxMoment (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x)) =
      avgPhiPosNext x + avgPhiNegNext x := by
  have heq : ∀ ℓ,
      scalarFluxMoment (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
        prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x +
          prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x := fun ℓ ↦
    prolongAngularFlux_scalarFluxMoment M ψHigh ΦMod avgPhiPosNext avgPhiNegNext
      (hint ℓ) (hpos ℓ) (hneg ℓ)
  simp_rw [heq]
  rw [M.ensembleAvg_add,
    prolongMaterialPartialPos_ensemble_eq M ΦMod avgPhiPosNext hm_pos,
    prolongMaterialPartialNeg_ensemble_eq M ΦMod avgPhiNegNext hm_neg]

/-- **Half-range linear-fractional closure invariance under prolongation**: multiplicative
rescaling by nonzero factors on $[0, 1]$ and $[-1, 0)$ leaves all four half-range LOYM closure
factors $(C_\ell^+, C_\ell^-, E_\ell^+, E_\ell^-)$ strictly invariant. -/
theorem prolongAngularFlux_half_closures_invariant (M : BinaryStochasticMedium)
    (ψHigh : BinaryMaterial → ℝ → ℝ → ℝ)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext avgPhiNegNext : ℝ → ℝ)
    {ℓ : BinaryMaterial} {x : ℝ}
    (hpos : partialFluxPos (ψHigh ℓ x) ≠ 0) (hneg : partialFluxNeg (ψHigh ℓ x) ≠ 0)
    (hcp_nz : prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x ≠ 0)
    (hcn_nz : prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x ≠ 0) :
    factorCPlus (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
        factorCPlus (ψHigh ℓ x) ∧
      factorCNeg (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
        factorCNeg (ψHigh ℓ x) ∧
      factorEPlus (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
        factorEPlus (ψHigh ℓ x) ∧
      factorENeg (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
        factorENeg (ψHigh ℓ x) := by
  have hp_match :=
    prolongAngularFlux_partialScalar M ψHigh ΦMod avgPhiPosNext avgPhiNegNext hpos hneg
  set α := prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x / partialFluxPos (ψHigh ℓ x)
  set β := prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x / partialFluxNeg (ψHigh ℓ x)
  have hpos_scale : ∀ w : ℝ → ℝ,
      (∫ μ in (0 : ℝ)..1,
          w μ * prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ) =
        α * ∫ μ in (0 : ℝ)..1, w μ * ψHigh ℓ x μ := fun w ↦ by
    have hc : (∫ μ in (0 : ℝ)..1,
          w μ * prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ) =
        ∫ μ in (0 : ℝ)..1, α * (w μ * ψHigh ℓ x μ) :=
      intervalIntegral.integral_congr fun μ hμ ↦ by
        rw [uIcc_of_le zero_le_one] at hμ
        rw [prolongAngularFlux_of_nonneg M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x hμ.1]; ring
    rw [hc, intervalIntegral.integral_const_mul]
  have hneg_scale : ∀ w : ℝ → ℝ,
      (∫ μ in (-1 : ℝ)..0,
          w μ * prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ) =
        β * ∫ μ in (-1 : ℝ)..0, w μ * ψHigh ℓ x μ := fun w ↦ by
    have hne0 : ({0} : Set ℝ)ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff]; exact measure_singleton 0
    have hc : ∀ᵐ μ ∂volume, μ ∈ uIoc (-1 : ℝ) 0 →
        w μ * prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ =
          β * (w μ * ψHigh ℓ x μ) := by
      filter_upwards [hne0] with μ hμ0 hμ
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hμ
      rw [prolongAngularFlux_of_neg M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x
        (lt_of_le_of_ne hμ.2 (by simpa using hμ0))]; ring
    rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_const_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [factorCPlus_def, hp_match.1, factorCPlus_def, partialCurrentPos_def,
      partialCurrentPos_def, hpos_scale (fun μ ↦ μ)]
    dsimp only [α]
    field_simp [hpos, hcp_nz]
  · rw [factorCNeg_def, hp_match.2, factorCNeg_def, partialCurrentNeg_def,
      partialCurrentNeg_def, hneg_scale (fun μ ↦ μ)]
    dsimp only [β]
    field_simp [hneg, hcn_nz]
  · rw [factorEPlus_def, hp_match.1, factorEPlus_def, partialSecondMomentPos_def,
      partialSecondMomentPos_def, hpos_scale (fun μ ↦ μ ^ 2)]
    dsimp only [α]
    field_simp [hpos, hcp_nz]
  · rw [factorENeg_def, hp_match.2, factorENeg_def, partialSecondMomentNeg_def,
      partialSecondMomentNeg_def, hneg_scale (fun μ ↦ μ ^ 2)]
    dsimp only [β]
    field_simp [hneg, hcn_nz]

/-- Positivity preservation under prolongation: positive $\psi_\ell^{(s+1/3)}$, positive modified
LOYM partial fluxes $\phi_\ell^{\pm(s+1)}$, and positive prolonged ensemble partial fluxes
$\langle\phi^\pm\rangle^{(s+1)}$ yield strictly positive $\psi_\ell^{(s+1)}$. -/
lemma prolongAngularFlux_pos (M : BinaryStochasticMedium)
    (ψHigh : BinaryMaterial → ℝ → ℝ → ℝ)
    (ΦMod : PartialScalarFluxes) (avgPhiPosNext avgPhiNegNext : ℝ → ℝ)
    {ℓ : BinaryMaterial} {x μ : ℝ}
    (hψ : 0 < ψHigh ℓ x μ) (hpos_mod : ∀ m, 0 < ΦMod.pos m x) (hneg_mod : ∀ m, 0 < ΦMod.neg m x)
    (hp_next : 0 < avgPhiPosNext x) (hn_next : 0 < avgPhiNegNext x)
    (hpos_hi : 0 < partialFluxPos (ψHigh ℓ x)) (hneg_hi : 0 < partialFluxNeg (ψHigh ℓ x)) :
    0 < prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x μ := by
  rcases le_or_gt 0 μ with hμ | hμ
  · have havg_pos : 0 < M.ensembleAvg (fun m ↦ ΦMod.pos m x) := M.ensembleAvg_pos hpos_mod
    have hratio : 0 < avgPhiPosNext x / M.ensembleAvg (fun m ↦ ΦMod.pos m x) :=
      div_pos hp_next havg_pos
    rw [prolongAngularFlux_of_nonneg M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x hμ,
      prolongMaterialPartialPos_def]
    exact mul_pos hψ (div_pos (mul_pos (hpos_mod ℓ) hratio) hpos_hi)
  · have havg_pos : 0 < M.ensembleAvg (fun m ↦ ΦMod.neg m x) := M.ensembleAvg_pos hneg_mod
    have hratio : 0 < avgPhiNegNext x / M.ensembleAvg (fun m ↦ ΦMod.neg m x) :=
      div_pos hn_next havg_pos
    rw [prolongAngularFlux_of_neg M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x hμ,
      prolongMaterialPartialNeg_def]
    exact mul_pos hψ (div_pos (mul_pos (hneg_mod ℓ) hratio) hneg_hi)

/-! ### Complete 5-Stage Multilevel V-Cycle Transition and Fixed-Point Equivalence -/

/-- Explicit trace witness recording all intermediate levels of one complete outer $V$-cycle
iteration `(s) → (s+1)` from `(φPrev, ψPrev)` to `(φNext, ψNext)` with inner GS count `nCycles`:
1. Level 1 inner Gauss–Seidel sweeps driven by `φPrev` and `ψPrev`: `ψPrev ↦ ψHigh`
2. Half-range closures `cf := LOYMClosureFactors.ofAngularFlux ψHigh`
3. Downward Level 2 LOYM Gauss–Seidel sweep: `(cf, ψHigh) ↦ ΦDown` (`IsLevel2LOYMGSStep`)
4. Level 3 coarse LOQD solve: `(cf, ΦDown) ↦ (avgPhiCoarse, avgJCoarse)` (`IsLOQDSolution`) +
   $(s+2/3)$ prolongation factors from `(cf, ΦDown)`
5. Upward Level 2 decoupled modified LOYM solve (`IsModifiedLOYMSolution`) ↦ `ΦMod`
6. Recomputed $(s+1)$ prolongation operators `prolongPhiPos`/`prolongPhiNeg` on `(cf, ΦMod)`,
   yielding `φNext = prolongMaterialScalarFlux M ΦMod avgPhiCoarse` and
   `ψNext = prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext`. -/
structure IsVCycleTrace (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (nCycles : ℕ)
    (φPrev : BinaryMaterial → ℝ → ℝ) (ψPrev ψHigh : BinaryMaterial → ℝ → ℝ → ℝ)
    (ΦDown : PartialScalarFluxes) (avgPhiCoarse avgJCoarse : ℝ → ℝ)
    (ΦMod : PartialScalarFluxes) (φNext : BinaryMaterial → ℝ → ℝ)
    (ψNext : BinaryMaterial → ℝ → ℝ → ℝ) : Prop where
  /-- Stage 1: `nCycles` inner Level 1 Gauss–Seidel sweeps driven by `φPrev` and `ψPrev`. -/
  level1 : IsLevel1GSCycles M q bc nCycles φPrev ψPrev ψHigh
  /-- Stage 2: Downward Level 2 coupled LOYM Gauss–Seidel sweep using closures from `ψHigh`. -/
  level2_down : IsLevel2LOYMGSStep M q bc (.ofAngularFlux ψHigh)
    (.ofAngularFlux ψHigh) ΦDown
  /-- Stage 3: Level 3 coarse ensemble LOQD equation solved for `(avgPhiCoarse, avgJCoarse)`
  (representing $\langle\phi\rangle^{(s+1)}$ and $\langle J\rangle^{(s+1)}$). -/
  level3_loqd : IsLOQDSolution M q bc (.ofAngularFlux ψHigh) ΦDown avgPhiCoarse avgJCoarse
  /-- Stage 4: Upward Level 2 decoupled modified LOYM solve driven by $(s+2/3)$ prolonged
  coarse moments. -/
  level2_up : ∀ ℓ, IsModifiedLOYMSolution M q bc (.ofAngularFlux ψHigh)
    (fun x ↦ prolongPhiPos M (.ofAngularFlux ψHigh) ΦDown avgPhiCoarse avgJCoarse x)
    (fun x ↦ prolongPhiNeg M (.ofAngularFlux ψHigh) ΦDown avgPhiCoarse avgJCoarse x)
    (fun x ↦ prolongJPos M (.ofAngularFlux ψHigh) ΦDown avgPhiCoarse avgJCoarse x)
    (fun x ↦ prolongJNeg M (.ofAngularFlux ψHigh) ΦDown avgPhiCoarse avgJCoarse x)
    (effEPlus M (.ofAngularFlux ψHigh) ΦDown)
    (effENeg M (.ofAngularFlux ψHigh) ΦDown)
    ℓ (ΦMod.pos ℓ) (ΦMod.neg ℓ)
  /-- Stage 5a: Multiplicative prolongation to material scalar fluxes $\phi_\ell^{(s+1)}$. -/
  prolong_scalar_eq : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth,
    φNext ℓ x = prolongMaterialScalarFlux M ΦMod avgPhiCoarse ℓ x
  /-- Stage 5b: Prolongation back to material angular fluxes $\psi_\ell^{(s+1)}$ using
  recomputed $(s+1)$ ensemble partial fluxes $\langle\phi^\pm\rangle^{(s+1)}$. -/
  prolong_eq : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
    ψNext ℓ x μ = prolongAngularFlux M ψHigh ΦMod
      (fun y ↦ prolongPhiPos M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse y)
      (fun y ↦ prolongPhiNeg M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse y)
      ℓ x μ

/-- Existential one-step outer $V$-cycle transition relation
$(\phi^{(s)}, \psi^{(s)}) \mapsto (\phi^{(s+1)}, \psi^{(s+1)})$. -/
def IsVCycleStep (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (nCycles : ℕ)
    (φPrev : BinaryMaterial → ℝ → ℝ) (ψPrev : BinaryMaterial → ℝ → ℝ → ℝ)
    (φNext : BinaryMaterial → ℝ → ℝ) (ψNext : BinaryMaterial → ℝ → ℝ → ℝ) : Prop :=
  ∃ ψHigh ΦDown avgPhiCoarse avgJCoarse ΦMod,
    IsVCycleTrace M q bc nCycles φPrev ψPrev ψHigh ΦDown avgPhiCoarse avgJCoarse ΦMod φNext ψNext

/-- **Pre-convergence conservation properties of a $V$-cycle trace**: at any step `(s) → (s+1)`
with nonzero prolongation denominators, the prolonged material scalar fluxes `φNext` recover the
coarse LOQD scalar flux `avgPhiCoarse`, and the prolonged angular fluxes `ψNext` recover the
$(s+1)$ ensemble partial scalar fluxes $\langle\phi^\pm\rangle^{(s+1)}$. -/
theorem IsVCycleTrace.ensemble_scalar_conservation {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {nCycles : ℕ}
    {φPrev : BinaryMaterial → ℝ → ℝ} {ψPrev ψHigh : BinaryMaterial → ℝ → ℝ → ℝ}
    {ΦDown : PartialScalarFluxes} {avgPhiCoarse avgJCoarse : ℝ → ℝ}
    {ΦMod : PartialScalarFluxes} {φNext : BinaryMaterial → ℝ → ℝ}
    {ψNext : BinaryMaterial → ℝ → ℝ → ℝ}
    (htrace : IsVCycleTrace M q bc nCycles φPrev ψPrev ψHigh ΦDown avgPhiCoarse avgJCoarse
      ΦMod φNext ψNext)
    {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth)
    (hsum_nz : M.ensembleAvg (fun m ↦ ΦMod.scalarFlux m x) ≠ 0)
    (hm_pos : M.ensembleAvg (fun m ↦ ΦMod.pos m x) ≠ 0)
    (hm_neg : M.ensembleAvg (fun m ↦ ΦMod.neg m x) ≠ 0)
    (hpos_hi : ∀ ℓ, partialFluxPos (ψHigh ℓ x) ≠ 0)
    (hneg_hi : ∀ ℓ, partialFluxNeg (ψHigh ℓ x) ≠ 0) :
    M.ensembleAvg (fun ℓ ↦ φNext ℓ x) = avgPhiCoarse x ∧
      M.ensembleAvg (fun ℓ ↦ partialFluxPos (ψNext ℓ x)) =
        prolongPhiPos M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse x ∧
      M.ensembleAvg (fun ℓ ↦ partialFluxNeg (ψNext ℓ x)) =
        prolongPhiNeg M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse x := by
  set avgPhiPosNext :=
    fun y ↦ prolongPhiPos M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse y
  set avgPhiNegNext :=
    fun y ↦ prolongPhiNeg M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse y
  have hφ : ∀ ℓ, φNext ℓ x = prolongMaterialScalarFlux M ΦMod avgPhiCoarse ℓ x :=
    fun ℓ ↦ htrace.prolong_scalar_eq ℓ x hx
  have hpp : ∀ ℓ, partialFluxPos (ψNext ℓ x) =
      partialFluxPos (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) :=
    fun ℓ ↦ by
      rw [partialFluxPos_def, partialFluxPos_def]
      exact intervalIntegral.integral_congr fun μ hμ ↦ by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hμ
        exact htrace.prolong_eq ℓ x hx μ ⟨by linarith [hμ.1], hμ.2⟩
  have hpn : ∀ ℓ, partialFluxNeg (ψNext ℓ x) =
      partialFluxNeg (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) :=
    fun ℓ ↦ by
      rw [partialFluxNeg_def, partialFluxNeg_def]
      exact intervalIntegral.integral_congr fun μ hμ ↦ by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hμ
        exact htrace.prolong_eq ℓ x hx μ ⟨hμ.1, by linarith [hμ.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hφ]
    exact prolongMaterialScalarFlux_ensemble_eq M ΦMod avgPhiCoarse hsum_nz
  · simp_rw [hpp]
    have hps : ∀ ℓ,
        partialFluxPos (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
          prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x := fun ℓ ↦
      (prolongAngularFlux_partialScalar M ψHigh ΦMod avgPhiPosNext avgPhiNegNext
        (hpos_hi ℓ) (hneg_hi ℓ)).1
    simp_rw [hps]
    exact prolongMaterialPartialPos_ensemble_eq M ΦMod avgPhiPosNext hm_pos
  · simp_rw [hpn]
    have hns : ∀ ℓ,
        partialFluxNeg (prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext ℓ x) =
          prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x := fun ℓ ↦
      (prolongAngularFlux_partialScalar M ψHigh ΦMod avgPhiPosNext avgPhiNegNext
        (hpos_hi ℓ) (hneg_hi ℓ)).2
    simp_rw [hns]
    exact prolongMaterialPartialNeg_ensemble_eq M ΦMod avgPhiNegNext hm_neg

/-- **Half-range closure invariance across a full $V$-cycle prolongation step**: the half-range
LOYM closure factors of `ψNext` match those of `ψHigh` whenever all prolongation denominators
and numerators are nonzero. -/
theorem IsVCycleTrace.half_closures_invariant {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {nCycles : ℕ}
    {φPrev : BinaryMaterial → ℝ → ℝ} {ψPrev ψHigh : BinaryMaterial → ℝ → ℝ → ℝ}
    {ΦDown : PartialScalarFluxes} {avgPhiCoarse avgJCoarse : ℝ → ℝ}
    {ΦMod : PartialScalarFluxes} {φNext : BinaryMaterial → ℝ → ℝ}
    {ψNext : BinaryMaterial → ℝ → ℝ → ℝ}
    (htrace : IsVCycleTrace M q bc nCycles φPrev ψPrev ψHigh ΦDown avgPhiCoarse avgJCoarse
      ΦMod φNext ψNext)
    {ℓ : BinaryMaterial} {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth)
    (hpos_hi : partialFluxPos (ψHigh ℓ x) ≠ 0) (hneg_hi : partialFluxNeg (ψHigh ℓ x) ≠ 0)
    (hpos_mod : ΦMod.pos ℓ x ≠ 0) (hneg_mod : ΦMod.neg ℓ x ≠ 0)
    (hm_pos : M.ensembleAvg (fun m ↦ ΦMod.pos m x) ≠ 0)
    (hm_neg : M.ensembleAvg (fun m ↦ ΦMod.neg m x) ≠ 0)
    (hp_nz : prolongPhiPos M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse x ≠ 0)
    (hn_nz : prolongPhiNeg M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse x ≠ 0) :
    factorCPlus (ψNext ℓ x) = factorCPlus (ψHigh ℓ x) ∧
      factorCNeg (ψNext ℓ x) = factorCNeg (ψHigh ℓ x) ∧
      factorEPlus (ψNext ℓ x) = factorEPlus (ψHigh ℓ x) ∧
      factorENeg (ψNext ℓ x) = factorENeg (ψHigh ℓ x) := by
  set avgPhiPosNext :=
    fun y ↦ prolongPhiPos M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse y
  set avgPhiNegNext :=
    fun y ↦ prolongPhiNeg M (.ofAngularFlux ψHigh) ΦMod avgPhiCoarse avgJCoarse y
  set ψP := prolongAngularFlux M ψHigh ΦMod avgPhiPosNext avgPhiNegNext
  have hcp_nz : prolongMaterialPartialPos M ΦMod avgPhiPosNext ℓ x ≠ 0 := by
    rw [prolongMaterialPartialPos_def]
    exact mul_ne_zero hpos_mod (div_ne_zero hp_nz hm_pos)
  have hcn_nz : prolongMaterialPartialNeg M ΦMod avgPhiNegNext ℓ x ≠ 0 := by
    rw [prolongMaterialPartialNeg_def]
    exact mul_ne_zero hneg_mod (div_ne_zero hn_nz hm_neg)
  have hpos_int : ∀ w : ℝ → ℝ,
      (∫ μ in (0 : ℝ)..1, w μ * ψNext ℓ x μ) = ∫ μ in (0 : ℝ)..1, w μ * ψP ℓ x μ := fun w ↦
    intervalIntegral.integral_congr fun μ hμ ↦ by
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hμ
      rw [htrace.prolong_eq ℓ x hx μ ⟨by linarith [hμ.1], hμ.2⟩]
  have hneg_int : ∀ w : ℝ → ℝ,
      (∫ μ in (-1 : ℝ)..0, w μ * ψNext ℓ x μ) = ∫ μ in (-1 : ℝ)..0, w μ * ψP ℓ x μ := fun w ↦
    intervalIntegral.integral_congr fun μ hμ ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hμ
      rw [htrace.prolong_eq ℓ x hx μ ⟨hμ.1, by linarith [hμ.2]⟩]
  have hfp : partialFluxPos (ψNext ℓ x) = partialFluxPos (ψP ℓ x) := by
    simpa only [partialFluxPos_def, one_mul] using hpos_int (fun _ ↦ 1)
  have hfn : partialFluxNeg (ψNext ℓ x) = partialFluxNeg (ψP ℓ x) := by
    simpa only [partialFluxNeg_def, one_mul] using hneg_int (fun _ ↦ 1)
  have hinv := prolongAngularFlux_half_closures_invariant M ψHigh ΦMod
    avgPhiPosNext avgPhiNegNext hpos_hi hneg_hi hcp_nz hcn_nz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [factorCPlus_def, partialCurrentPos_def, hfp, hpos_int (fun μ ↦ μ),
      ← partialCurrentPos_def, ← factorCPlus_def, hinv.1]
  · rw [factorCNeg_def, partialCurrentNeg_def, hfn, hneg_int (fun μ ↦ μ),
      ← partialCurrentNeg_def, ← factorCNeg_def, hinv.2.1]
  · rw [factorEPlus_def, partialSecondMomentPos_def, hfp, hpos_int (fun μ ↦ μ ^ 2),
      ← partialSecondMomentPos_def, ← factorEPlus_def, hinv.2.2.1]
  · rw [factorENeg_def, partialSecondMomentNeg_def, hfn, hneg_int (fun μ ↦ μ ^ 2),
      ← partialSecondMomentNeg_def, ← factorENeg_def, hinv.2.2.2]

/-- **Zero-bias consistency / exact fixed-point theorem**: every classical LP BSM transport
solution `ψ` with strictly positive half-range partial scalar fluxes (`0 < partialFluxPos (ψ ℓ x)`
and `0 < partialFluxNeg (ψ ℓ x)`) and separated half-range current factors is an exact stationary
fixed point of the complete 5-stage multilevel $V$-cycle for every inner cycle count `nCycles : ℕ`
(with zero iteration residual). -/
theorem IsBSMTransportSolution.isVCycleFixedPoint {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxPos (ψ ℓ x))
    (hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxNeg (ψ ℓ x))
    (hcp : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < factorCPlus (ψ ℓ x))
    (hcn : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, factorCNeg (ψ ℓ x) < 0)
    (nCycles : ℕ) :
    IsVCycleTrace M q bc nCycles (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ψ (.ofAngularFlux ψ)
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ scalarFluxMoment (ψ ℓ x)))
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ currentMoment (ψ ℓ x)))
      (.ofAngularFlux ψ) (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ∧
    IsVCycleStep M q bc nCycles
      (fun m y ↦ scalarFluxMoment (ψ m y)) ψ (fun m y ↦ scalarFluxMoment (ψ m y)) ψ := by
  have hpos_nz : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxPos (ψ ℓ x) ≠ 0 :=
    fun ℓ x hx ↦ (hpos ℓ x hx).ne'
  have hneg_nz : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, partialFluxNeg (ψ ℓ x) ≠ 0 :=
    fun ℓ x hx ↦ (hneg ℓ x hx).ne'
  have havg_pos_nz : ∀ x ∈ Ioo 0 M.slabWidth,
      M.ensembleAvg (fun ℓ ↦ partialFluxPos (ψ ℓ x)) ≠ 0 := fun x hx ↦
    (M.ensembleAvg_pos fun ℓ ↦ hpos ℓ x (Ioo_subset_Icc_self hx)).ne'
  have havg_neg_nz : ∀ x ∈ Ioo 0 M.slabWidth,
      M.ensembleAvg (fun ℓ ↦ partialFluxNeg (ψ ℓ x)) ≠ 0 := fun x hx ↦
    (M.ensembleAvg_pos fun ℓ ↦ hneg ℓ x (Ioo_subset_Icc_self hx)).ne'
  have hup_orig := hsol.isModifiedLOYMSolution hpos_nz hneg_nz havg_pos_nz havg_neg_nz
  have hup_prolong : ∀ ℓ, IsModifiedLOYMSolution M q bc (.ofAngularFlux ψ)
      (fun x ↦ prolongPhiPos M (.ofAngularFlux ψ) (.ofAngularFlux ψ)
        (fun y ↦ M.ensembleAvg (fun m ↦ scalarFluxMoment (ψ m y)))
        (fun y ↦ M.ensembleAvg (fun m ↦ currentMoment (ψ m y))) x)
      (fun x ↦ prolongPhiNeg M (.ofAngularFlux ψ) (.ofAngularFlux ψ)
        (fun y ↦ M.ensembleAvg (fun m ↦ scalarFluxMoment (ψ m y)))
        (fun y ↦ M.ensembleAvg (fun m ↦ currentMoment (ψ m y))) x)
      (fun x ↦ prolongJPos M (.ofAngularFlux ψ) (.ofAngularFlux ψ)
        (fun y ↦ M.ensembleAvg (fun m ↦ scalarFluxMoment (ψ m y)))
        (fun y ↦ M.ensembleAvg (fun m ↦ currentMoment (ψ m y))) x)
      (fun x ↦ prolongJNeg M (.ofAngularFlux ψ) (.ofAngularFlux ψ)
        (fun y ↦ M.ensembleAvg (fun m ↦ scalarFluxMoment (ψ m y)))
        (fun y ↦ M.ensembleAvg (fun m ↦ currentMoment (ψ m y))) x)
      (effEPlus M (.ofAngularFlux ψ) (.ofAngularFlux ψ))
      (effENeg M (.ofAngularFlux ψ) (.ofAngularFlux ψ))
      ℓ (fun x ↦ partialFluxPos (ψ ℓ x)) (fun x ↦ partialFluxNeg (ψ ℓ x)) := fun ℓ ↦ by
    have hrec := hup_orig ℓ
    refine ⟨hrec.diff_current, hrec.diff_second, fun x hx ↦ ?_, fun x hx ↦ ?_,
      hrec.bc_left, hrec.bc_right⟩
    · have hp := hsol.prolong_recovery hpos hneg hcp hcn (Ioo_subset_Icc_self hx)
      rw [hp.2.2.1, hp.2.2.2]
      have hjp : ∀ m, partialCurrentPos (ψ m x) =
          factorCPlus (ψ m x) * partialFluxPos (ψ m x) := fun m ↦
        partialCurrentPos_eq_factorCPlus_mul (hpos_nz m x (Ioo_subset_Icc_self hx))
      have hjn : ∀ m, partialCurrentNeg (ψ m x) =
          factorCNeg (ψ m x) * partialFluxNeg (ψ m x) := fun m ↦
        partialCurrentNeg_eq_factorCNeg_mul (hneg_nz m x (Ioo_subset_Icc_self hx))
      simp_rw [hjp, hjn]
      exact hrec.mod_loym0 x hx
    · have hp := hsol.prolong_recovery hpos hneg hcp hcn (Ioo_subset_Icc_self hx)
      rw [hp.1, hp.2.1]
      exact hrec.mod_loym1 x hx
  have hprolong_scalar_id : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth,
      scalarFluxMoment (ψ ℓ x) = prolongMaterialScalarFlux M (.ofAngularFlux ψ)
        (fun y ↦ M.ensembleAvg (fun m ↦ scalarFluxMoment (ψ m y))) ℓ x := by
    intro ℓ x hx
    have hscalar_eq : ∀ m, (PartialScalarFluxes.ofAngularFlux ψ).scalarFlux m x =
        scalarFluxMoment (ψ m x) := fun m ↦
      PartialScalarFluxes.scalarFlux_ofAngularFlux (hsol.intervalIntegrable_flux m hx)
    have havg_eq : M.ensembleAvg (fun m ↦ (PartialScalarFluxes.ofAngularFlux ψ).scalarFlux m x) =
        M.ensembleAvg (fun m ↦ scalarFluxMoment (ψ m x)) :=
      congrArg M.ensembleAvg (funext hscalar_eq)
    have havg_nz : M.ensembleAvg (fun m ↦ scalarFluxMoment (ψ m x)) ≠ 0 := by
      refine (M.ensembleAvg_pos fun m ↦ ?_).ne'
      rw [← hscalar_eq m, PartialScalarFluxes.scalarFlux_def,
        PartialScalarFluxes.ofAngularFlux_pos, PartialScalarFluxes.ofAngularFlux_neg]
      exact add_pos (hpos m x hx) (hneg m x hx)
    rw [prolongMaterialScalarFlux_def, havg_eq, div_self havg_nz, mul_one, hscalar_eq ℓ]
  have hprolong_id : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
      ψ ℓ x μ = prolongAngularFlux M ψ (.ofAngularFlux ψ)
        (fun y ↦ prolongPhiPos M (.ofAngularFlux ψ) (.ofAngularFlux ψ)
          (fun z ↦ M.ensembleAvg (fun m ↦ scalarFluxMoment (ψ m z)))
          (fun z ↦ M.ensembleAvg (fun m ↦ currentMoment (ψ m z))) y)
        (fun y ↦ prolongPhiNeg M (.ofAngularFlux ψ) (.ofAngularFlux ψ)
          (fun z ↦ M.ensembleAvg (fun m ↦ scalarFluxMoment (ψ m z)))
          (fun z ↦ M.ensembleAvg (fun m ↦ currentMoment (ψ m z))) y)
        ℓ x μ := by
    intro ℓ x hx μ _
    have hp := hsol.prolong_recovery hpos hneg hcp hcn hx
    have hm_pos : M.ensembleAvg (fun m ↦ (PartialScalarFluxes.ofAngularFlux ψ).pos m x) ≠ 0 :=
      (M.ensembleAvg_pos fun m ↦ by
        rw [PartialScalarFluxes.ofAngularFlux_pos]; exact hpos m x hx).ne'
    have hm_neg : M.ensembleAvg (fun m ↦ (PartialScalarFluxes.ofAngularFlux ψ).neg m x) ≠ 0 :=
      (M.ensembleAvg_pos fun m ↦ by
        rw [PartialScalarFluxes.ofAngularFlux_neg]; exact hneg m x hx).ne'
    rcases le_or_gt 0 μ with hμ | hμ
    · rw [prolongAngularFlux_of_nonneg M ψ (.ofAngularFlux ψ) _ _ ℓ x hμ,
        prolongMaterialPartialPos_def, hp.1]
      have hrat : M.ensembleAvg (fun m ↦ partialFluxPos (ψ m x)) /
          M.ensembleAvg (fun m ↦ (PartialScalarFluxes.ofAngularFlux ψ).pos m x) = 1 := by
        simpa only [PartialScalarFluxes.ofAngularFlux_pos] using div_self hm_pos
      rw [hrat, mul_one, PartialScalarFluxes.ofAngularFlux_pos, div_self (hpos_nz ℓ x hx),
        mul_one]
    · rw [prolongAngularFlux_of_neg M ψ (.ofAngularFlux ψ) _ _ ℓ x hμ,
        prolongMaterialPartialNeg_def, hp.2.1]
      have hrat : M.ensembleAvg (fun m ↦ partialFluxNeg (ψ m x)) /
          M.ensembleAvg (fun m ↦ (PartialScalarFluxes.ofAngularFlux ψ).neg m x) = 1 := by
        simpa only [PartialScalarFluxes.ofAngularFlux_neg] using div_self hm_neg
      rw [hrat, mul_one, PartialScalarFluxes.ofAngularFlux_neg, div_self (hneg_nz ℓ x hx),
        mul_one]
  have htrace : IsVCycleTrace M q bc nCycles (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ψ
      (.ofAngularFlux ψ)
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ scalarFluxMoment (ψ ℓ x)))
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ currentMoment (ψ ℓ x)))
      (.ofAngularFlux ψ) (fun m y ↦ scalarFluxMoment (ψ m y)) ψ :=
    ⟨hsol.isLevel1GSCycles nCycles, hsol.isLevel2LOYMGSStep hpos_nz hneg_nz,
      hsol.isLOQDSolution_of_pos hpos hneg, hup_prolong, hprolong_scalar_id, hprolong_id⟩
  exact ⟨htrace, _, _, _, _, _, htrace⟩

/-- Any relational `IsLevel1GSCycles` witness agrees identically on $[0, X] \times [-1, 1]$ with the
explicit Duhamel operator `level1GSCycles` whenever $\sigma_{t,1}, \sigma_{t,2} > 0$ and the
inputs have continuous spatial slices. -/
theorem IsLevel1GSCycles.eq_level1GSCycles {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {n : ℕ}
    {φStage : BinaryMaterial → ℝ → ℝ} {ψInit ψOut : BinaryMaterial → ℝ → ℝ → ℝ}
    (hcyc : IsLevel1GSCycles M q bc n φStage ψInit ψOut)
    (hσ : ∀ ℓ, 0 < M.sigmaT ℓ)
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ∀ ℓ, ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    (hψInit : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ ψInit .mat2 x μ) (Icc 0 M.slabWidth))
    {ℓ : BinaryMaterial} {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    ψOut ℓ x μ = level1GSCycles M q bc n φStage ψInit ℓ x μ := by
  induction n generalizing ψOut ℓ x μ with
  | zero => exact hcyc ℓ x hx μ hμ
  | succ k ihk =>
    rcases hcyc with ⟨ψMid, hmid, hsweep⟩
    have hmid_eq : ∀ y ∈ Icc 0 M.slabWidth, ∀ ν ∈ Icc (-1 : ℝ) 1,
        ψMid .mat2 y ν = level1GSCycles M q bc k φStage ψInit .mat2 y ν := fun y hy ν hν ↦
      ihk hmid hy hν
    have hcont_k : ∀ ν ∈ Icc (-1 : ℝ) 1, ContinuousOn
        (fun y ↦ level1GSCycles M q bc k φStage ψInit .mat2 y ν) (Icc 0 M.slabWidth) := by
      intro ν hν
      rw [level1GSCycles_mat2_eq_iterate]
      clear ℓ x hx μ hμ hmid_eq hsweep ihk hmid ψOut ψMid
      induction k with
      | zero => exact hψInit ν hν
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact continuousOn_level1GSUpdateMat2_x M bc hq hφ ihm
    have h1 : ∀ y ∈ Icc 0 M.slabWidth, ∀ ν ∈ Icc (-1 : ℝ) 1,
        ψOut .mat1 y ν = level1GSCycles M q bc (k + 1) φStage ψInit .mat1 y ν := by
      intro y hy ν hν
      have hs1' : IsSingleMaterialHighOrderSubproblem M q bc φStage
          (level1GSCycles M q bc k φStage ψInit .mat2) .mat1 (ψOut .mat1) :=
        ⟨hsweep.step_mat1.continuousOn_x, hsweep.step_mat1.differentiableAt_x,
          fun z hz ω hω ↦ by
            rw [← hmid_eq z (Ioo_subset_Icc_self hz) ω hω]
            exact hsweep.step_mat1.highOrder_eq z hz ω hω,
          hsweep.step_mat1.bc_left, hsweep.step_mat1.bc_right⟩
      rw [hs1'.eq_duhamelTransportSolve (hσ .mat1) (hq .mat1) (hφ .mat1) hcont_k hy hν]
      change duhamelTransportSolve M bc .mat1
          (highOrderSource M q φStage (level1GSCycles M q bc k φStage ψInit .mat2) .mat1) y ν =
        level1GSOp M q bc φStage ((level1GSUpdateMat2 M q bc φStage)^[k] (ψInit .mat2)) .mat1 y ν
      rw [level1GSOp_mat1, level1GSCycles_mat2_eq_iterate]
    cases ℓ with
    | mat1 => exact h1 x hx μ hμ
    | mat2 =>
      have hcont_1 : ∀ ν ∈ Icc (-1 : ℝ) 1, ContinuousOn
          (fun y ↦ level1GSCycles M q bc (k + 1) φStage ψInit .mat1 y ν) (Icc 0 M.slabWidth) :=
        fun ν hν ↦ by
          change ContinuousOn (fun y ↦ level1GSOp M q bc φStage
            ((level1GSUpdateMat2 M q bc φStage)^[k] (ψInit .mat2)) .mat1 y ν) (Icc 0 M.slabWidth)
          rw [level1GSOp_mat1, ← level1GSCycles_mat2_eq_iterate]
          exact continuousOn_duhamelTransportSolve_x M bc .mat1
            (continuousOn_highOrderSource_x M (hq .mat1) (hφ .mat1) (hcont_k ν hν))
      have hs2' : IsSingleMaterialHighOrderSubproblem M q bc φStage
          (level1GSCycles M q bc (k + 1) φStage ψInit .mat1) .mat2 (ψOut .mat2) :=
        ⟨hsweep.step_mat2.continuousOn_x, hsweep.step_mat2.differentiableAt_x,
          fun z hz ω hω ↦ by
            rw [← h1 z (Ioo_subset_Icc_self hz) ω hω]
            exact hsweep.step_mat2.highOrder_eq z hz ω hω,
          hsweep.step_mat2.bc_left, hsweep.step_mat2.bc_right⟩
      rw [hs2'.eq_duhamelTransportSolve (hσ .mat2) (hq .mat2) (hφ .mat2) hcont_1 hx hμ]
      change duhamelTransportSolve M bc .mat2 (highOrderSource M q φStage
          (level1GSCycles M q bc (k + 1) φStage ψInit .mat1) .mat2) x μ =
        level1GSOp M q bc φStage ((level1GSUpdateMat2 M q bc φStage)^[k] (ψInit .mat2)) .mat2 x μ
      rw [level1GSOp_mat2]
      refine duhamelTransportSolve_congr_on M bc .mat2 (fun y _ ↦ ?_) hx
      simp only [highOrderSource_def, add_assoc]
      rfl

private lemma continuousOn_scalarFluxMoment {X : ℝ} (_hX : 0 ≤ X) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 X ×ˢ Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun x ↦ scalarFluxMoment (f x)) (Icc 0 X) := by
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 X ×ˢ Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 4) (by linarith)
  refine ⟨δ, hδpos, fun z hz hxz ↦ ?_⟩
  have hfx : IntervalIntegrable (f x) volume (-1) 1 :=
    (hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hμ ↦ ⟨hx, hμ⟩)
      |>.intervalIntegrable_of_Icc (by norm_num)
  have hfz : IntervalIntegrable (f z) volume (-1) 1 :=
    (hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hμ ↦ ⟨hz, hμ⟩)
      |>.intervalIntegrable_of_Icc (by norm_num)
  have hsub : scalarFluxMoment (f z) - scalarFluxMoment (f x) =
      ∫ μ in (-1 : ℝ)..1, (f z μ - f x μ) := by
    rw [scalarFluxMoment_def, scalarFluxMoment_def, intervalIntegral.integral_sub hfz hfx]
  have hnorm : ‖∫ μ in (-1 : ℝ)..1, (f z μ - f x μ)‖ ≤ (ε / 4) * |1 - (-1 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun μ hμ ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    have hμ' : μ ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hμ
    have hd : dist (z, μ) (x, μ) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxz
    exact (hδ (z, μ) ⟨hz, hμ'⟩ (x, μ) ⟨hx, hμ'⟩ hd).le
  rw [Real.dist_eq, hsub]
  rw [Real.norm_eq_abs] at hnorm
  have htwo : |(1 : ℝ) - (-1 : ℝ)| = 2 := by norm_num
  rw [htwo] at hnorm
  linarith

/-- **Converse stationary $V$-cycle fixed-point soundness**: if a $C^{1,0}$ angular flux field
$\psi$ on $[0, X] \times [-1, 1]$ satisfies the Level 1 stationarity condition
$\psi = \mathcal{T}_{\mathrm{GS}}^{(n)}(\psi)$ for some `nCycles ≥ 1` with positive total cross
sections and continuous sources, then $\psi$ is an exact classical solution of the high-order LP
BSM transport problem (`IsBSMTransportSolution`). -/
theorem isBSMTransportSolution_of_isLevel1GSCycles_self
    {M : BinaryStochasticMedium} {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond}
    {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hσ : ∀ ℓ, 0 < M.sigmaT ℓ)
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hψ_cont : ∀ ℓ, ContinuousOn (fun p : ℝ × ℝ ↦ ψ ℓ p.1 p.2)
      (Icc 0 M.slabWidth ×ˢ Icc (-1 : ℝ) 1))
    (hψ_diff : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
      DifferentiableAt ℝ (fun y ↦ ψ ℓ y μ) x)
    (hψ_deriv : ∀ ℓ, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ ℓ y p.2) p.1)
      (Icc 0 M.slabWidth ×ˢ Icc (-1 : ℝ) 1))
    {nCycles : ℕ} (hn : 1 ≤ nCycles)
    (hcyc : IsLevel1GSCycles M q bc nCycles (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ψ) :
    IsBSMTransportSolution M q bc ψ := by
  set φ : BinaryMaterial → ℝ → ℝ := fun m y ↦ scalarFluxMoment (ψ m y)
  have hφ : ∀ m, ContinuousOn (φ m) (Icc 0 M.slabWidth) := fun m ↦
    continuousOn_scalarFluxMoment M.slabWidth_pos.le (hψ_cont m)
  have hψ_slice : ∀ m, ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ ψ m x μ) (Icc 0 M.slabWidth) :=
    fun m μ hμ ↦ (hψ_cont m).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hx ↦ ⟨hx, hμ⟩
  have heq_cyc : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
      level1GSCycles M q bc nCycles φ ψ ℓ x μ = ψ ℓ x μ := fun ℓ x hx μ hμ ↦
    (hcyc.eq_level1GSCycles hσ hq hφ (hψ_slice .mat2) hx hμ).symm
  let T : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) := level1GSUpdateMat2 M q bc φ
  have hT_cont : ∀ {g : ℝ → ℝ → ℝ},
      (∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ g x μ) (Icc 0 M.slabWidth)) →
      ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ T g x μ) (Icc 0 M.slabWidth) :=
    fun hg μ hμ ↦ continuousOn_level1GSUpdateMat2_x M bc hq hφ (hg μ hμ)
  have hT_fixed : ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
      T (ψ .mat2) x μ = ψ .mat2 x μ := by
    intro x hx μ hμ
    have hTn : ∀ y ∈ Icc 0 M.slabWidth,
        T^[nCycles] (ψ .mat2) y μ = ψ .mat2 y μ := fun y hy ↦ by
      rw [← level1GSCycles_mat2_eq_iterate]; exact heq_cyc .mat2 y hy μ hμ
    have hTTn : ∀ y ∈ Icc 0 M.slabWidth,
        T^[nCycles] (T (ψ .mat2)) y μ = T (ψ .mat2) y μ := fun y hy ↦ by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact level1GSOp_congr_on M q bc φ hTn .mat2 hy
    let ψA : BinaryMaterial → ℝ → ℝ → ℝ := fun _ ↦ ψ .mat2
    let ψB : BinaryMaterial → ℝ → ℝ → ℝ := fun _ ↦ T (ψ .mat2)
    have hbd := slabSupNorm_level1GSCycles_mat2_sub_le M bc hq hφ ψA ψB hμ
      (hψ_slice .mat2 μ hμ) (hT_cont (hψ_slice .mat2) μ hμ) nCycles
    have hnorm_lhs : slabSupNorm M.slabWidth (fun y ↦
        level1GSCycles M q bc nCycles φ ψA .mat2 y μ -
          level1GSCycles M q bc nCycles φ ψB .mat2 y μ) =
        slabSupNorm M.slabWidth (fun y ↦ ψ .mat2 y μ - T (ψ .mat2) y μ) := by
      simp only [slabSupNorm_def]
      congr 1; ext v; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by
          simp only [level1GSCycles_mat2_eq_iterate, ψA, ψB]
          rw [hTn y hy, hTTn y hy]⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by
          simp only [level1GSCycles_mat2_eq_iterate, ψA, ψB]
          rw [hTn y hy, hTTn y hy]⟩
    rw [hnorm_lhs] at hbd
    set D := slabSupNorm M.slabWidth (fun y ↦ ψ .mat2 y μ - T (ψ .mat2) y μ)
    have hD0 : 0 ≤ D :=
      slabSupNorm_nonneg M.slabWidth_pos.le
        ((hψ_slice .mat2 μ hμ).sub (hT_cont (hψ_slice .mat2) μ hμ))
    have hκ0 : 0 ≤ level1GSContractionFactor M := (level1GSContractionFactor_pos M).le
    have hκ1 : level1GSContractionFactor M < 1 :=
      level1GSContractionFactor_lt_one M (Or.inl (hσ .mat1))
    have hpow_lt : level1GSContractionFactor M ^ nCycles < 1 :=
      pow_lt_one₀ hκ0 hκ1 (by omega)
    have hD_zero : D = 0 := by nlinarith
    have hpt : |ψ .mat2 x μ - T (ψ .mat2) x μ| ≤ D :=
      abs_le_slabSupNorm ((hψ_slice .mat2 μ hμ).sub (hT_cont (hψ_slice .mat2) μ hμ)) hx
    rw [hD_zero] at hpt
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hpt)).symm
  have hTk : ∀ k : ℕ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
      T^[k] (ψ .mat2) x μ = ψ .mat2 x μ := fun k ↦ by
    induction k with
    | zero => exact fun _ _ _ _ ↦ rfl
    | succ m ihm =>
      intro x hx μ hμ
      rw [Function.iterate_succ_apply']
      calc T (T^[m] (ψ .mat2)) x μ
          = T (ψ .mat2) x μ := level1GSOp_congr_on M q bc φ (fun y hy ↦ ihm y hy μ hμ) .mat2 hx
        _ = ψ .mat2 x μ := hT_fixed x hx μ hμ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hψ1_eq : ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
      ψ .mat1 x μ = duhamelTransportSolve M bc .mat1 (highOrderSource M q φ (ψ .mat2) .mat1) x μ :=
    fun x hx μ hμ ↦ by
      have h1 := (heq_cyc .mat1 x hx μ hμ).symm
      change ψ .mat1 x μ = level1GSOp M q bc φ (T^[m] (ψ .mat2)) .mat1 x μ at h1
      rw [h1]
      exact level1GSOp_congr_on M q bc φ (fun y hy ↦ hTk m y hy μ hμ) .mat1 hx
  have hψ2_eq : ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
      ψ .mat2 x μ = duhamelTransportSolve M bc .mat2 (highOrderSource M q φ (ψ .mat1) .mat2) x μ :=
    fun x hx μ hμ ↦ by
      have h2 := (hT_fixed x hx μ hμ).symm
      change ψ .mat2 x μ = duhamelTransportSolve M bc .mat2
        (highOrderSource M q φ (level1GSOp M q bc φ (ψ .mat2) .mat1) .mat2) x μ at h2
      rw [h2]
      refine duhamelTransportSolve_congr_on M bc .mat2 (fun y hy ↦ ?_) hx
      simp only [highOrderSource_def]
      have hg : level1GSOp M q bc φ (ψ .mat2) .mat1 y μ = ψ .mat1 y μ := by
        rw [level1GSOp_mat1, ← hψ1_eq y hy μ hμ]
      rw [hg]
  have hsub : ∀ ℓ, IsSingleMaterialHighOrderSubproblem M q bc φ (ψ ℓ.other) ℓ (ψ ℓ) := by
    intro ℓ
    have hdu := duhamelTransportSolve_isSingleMaterialHighOrderSubproblem M bc (hσ ℓ) (hq ℓ) (hφ ℓ)
      (hψ_slice ℓ.other)
    have hmatch : ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
        ψ ℓ x μ = duhamelTransportSolve M bc ℓ (highOrderSource M q φ (ψ ℓ.other) ℓ) x μ := by
      cases ℓ
      · exact hψ1_eq
      · exact hψ2_eq
    refine ⟨hψ_slice ℓ, fun x hx μ hμ _ ↦ hψ_diff ℓ x (Ioo_subset_Icc_self hx) μ hμ,
      fun x hx μ hμ ↦ ?_,
      fun μ hμ ↦ by
        rw [hmatch 0 ⟨le_rfl, M.slabWidth_pos.le⟩ μ ⟨by linarith [hμ.1], hμ.2⟩]
        exact hdu.bc_left μ hμ,
      fun μ hμ ↦ by
        rw [hmatch M.slabWidth ⟨M.slabWidth_pos.le, le_rfl⟩ μ ⟨hμ.1, by linarith [hμ.2]⟩]
        exact hdu.bc_right μ hμ⟩
    have hcont_nb : (fun y ↦ M.prob ℓ * ψ ℓ y μ) =ᶠ[𝓝 x]
        fun y ↦ M.prob ℓ * duhamelTransportSolve M bc ℓ
          (highOrderSource M q φ (ψ ℓ.other) ℓ) y μ :=
      Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy ↦ by
        dsimp only; rw [hmatch y hy μ hμ]
    rw [transportOpL_def, hcont_nb.deriv_eq, hmatch x (Ioo_subset_Icc_self hx) μ hμ]
    exact hdu.highOrder_eq x hx μ hμ
  refine ⟨hψ_cont, hψ_diff, hψ_deriv, fun ℓ x hx μ hμ ↦ ?_,
    fun ℓ μ hμ ↦ (hsub ℓ).bc_left μ hμ, fun ℓ μ hμ ↦ (hsub ℓ).bc_right μ hμ⟩
  rw [bsm_te_iff_highOrder, transportOpL_def]
  have hioo : ∀ y ∈ Ioo 0 M.slabWidth,
      μ * deriv (fun z ↦ M.prob ℓ * ψ ℓ z μ) y +
          (M.sigmaT ℓ + |μ| / M.chordLength ℓ) * (M.prob ℓ * ψ ℓ y μ) -
        ((1 / 2) * M.sigmaS ℓ * M.prob ℓ * φ ℓ y +
          (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other y μ +
          (1 / 2) * M.prob ℓ * q ℓ y) = 0 := fun y hy ↦ by
    have he := (hsub ℓ).highOrder_eq y hy μ hμ
    rw [transportOpL_def] at he
    linarith
  have hdiff_res : ContinuousOn (fun y ↦
      μ * deriv (fun z ↦ M.prob ℓ * ψ ℓ z μ) y +
          (M.sigmaT ℓ + |μ| / M.chordLength ℓ) * (M.prob ℓ * ψ ℓ y μ) -
        ((1 / 2) * M.sigmaS ℓ * M.prob ℓ * φ ℓ y +
          (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other y μ +
          (1 / 2) * M.prob ℓ * q ℓ y)) (Icc 0 M.slabWidth) := by
    have hc_deriv : ContinuousOn (fun y ↦ deriv (fun z ↦ M.prob ℓ * ψ ℓ z μ) y)
        (Icc 0 M.slabWidth) := by
      have hds : ContinuousOn (fun y ↦ M.prob ℓ * deriv (fun z ↦ ψ ℓ z μ) y)
          (Icc 0 M.slabWidth) :=
        continuousOn_const.mul ((hψ_deriv ℓ).comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hy ↦ ⟨hy, hμ⟩)
      exact hds.congr fun y _ ↦ by rw [deriv_const_mul_field]
    have hL : ContinuousOn (fun y ↦
        μ * deriv (fun z ↦ M.prob ℓ * ψ ℓ z μ) y +
          (M.sigmaT ℓ + |μ| / M.chordLength ℓ) * (M.prob ℓ * ψ ℓ y μ)) (Icc 0 M.slabWidth) :=
      (continuousOn_const.mul hc_deriv).add
        (continuousOn_const.mul (continuousOn_const.mul (hψ_slice ℓ μ hμ)))
    have hR : ContinuousOn (fun y ↦
        (1 / 2) * M.sigmaS ℓ * M.prob ℓ * φ ℓ y +
          (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other y μ +
          (1 / 2) * M.prob ℓ * q ℓ y) (Icc 0 M.slabWidth) :=
      ((continuousOn_const.mul (hφ ℓ)).add
        (continuousOn_const.mul (hψ_slice ℓ.other μ hμ))).add (continuousOn_const.mul (hq ℓ))
    exact hL.sub hR
  have hlim1 : Tendsto (fun y ↦
      μ * deriv (fun z ↦ M.prob ℓ * ψ ℓ z μ) y +
          (M.sigmaT ℓ + |μ| / M.chordLength ℓ) * (M.prob ℓ * ψ ℓ y μ) -
        ((1 / 2) * M.sigmaS ℓ * M.prob ℓ * φ ℓ y +
          (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other y μ +
          (1 / 2) * M.prob ℓ * q ℓ y)) (𝓝[Ioo 0 M.slabWidth] x)
      (𝓝 (μ * deriv (fun z ↦ M.prob ℓ * ψ ℓ z μ) x +
          (M.sigmaT ℓ + |μ| / M.chordLength ℓ) * (M.prob ℓ * ψ ℓ x μ) -
        ((1 / 2) * M.sigmaS ℓ * M.prob ℓ * φ ℓ x +
          (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other x μ +
          (1 / 2) * M.prob ℓ * q ℓ x))) :=
    (hdiff_res.continuousWithinAt hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have hlim0 : Tendsto (fun y ↦
      μ * deriv (fun z ↦ M.prob ℓ * ψ ℓ z μ) y +
          (M.sigmaT ℓ + |μ| / M.chordLength ℓ) * (M.prob ℓ * ψ ℓ y μ) -
        ((1 / 2) * M.sigmaS ℓ * M.prob ℓ * φ ℓ y +
          (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other y μ +
          (1 / 2) * M.prob ℓ * q ℓ y)) (𝓝[Ioo 0 M.slabWidth] x) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hioo y hy).symm)
  have : (𝓝[Ioo 0 M.slabWidth] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo M.slabWidth_pos.ne]
    exact hx
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)

/-- Any stationary $C^{1,0}$ multilevel $V$-cycle trace (`ψHigh = ψ`, `ψNext = ψ`, and
`φPrev = φNext = fun m y ↦ scalarFluxMoment (ψ m y)` with `nCycles ≥ 1`) satisfies the full
coupled LP BSM transport equations `IsBSMTransportSolution`. -/
theorem IsVCycleTrace.isBSMTransportSolution_of_stationary
    {M : BinaryStochasticMedium} {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond}
    {nCycles : ℕ} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    {ΦDown : PartialScalarFluxes} {avgPhiCoarse avgJCoarse : ℝ → ℝ}
    {ΦMod : PartialScalarFluxes}
    (htrace : IsVCycleTrace M q bc nCycles (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ψ
      ΦDown avgPhiCoarse avgJCoarse ΦMod (fun m y ↦ scalarFluxMoment (ψ m y)) ψ)
    (hn : 1 ≤ nCycles) (hσ : ∀ ℓ, 0 < M.sigmaT ℓ)
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hψ_cont : ∀ ℓ, ContinuousOn (fun p : ℝ × ℝ ↦ ψ ℓ p.1 p.2)
      (Icc 0 M.slabWidth ×ˢ Icc (-1 : ℝ) 1))
    (hψ_diff : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
      DifferentiableAt ℝ (fun y ↦ ψ ℓ y μ) x)
    (hψ_deriv : ∀ ℓ, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ ℓ y p.2) p.1)
      (Icc 0 M.slabWidth ×ˢ Icc (-1 : ℝ) 1)) :
    IsBSMTransportSolution M q bc ψ :=
  isBSMTransportSolution_of_isLevel1GSCycles_self hσ hq hψ_cont hψ_diff hψ_deriv hn htrace.level1

/-- **Bidirectional multilevel $V$-cycle fixed-point equivalence**: for any positive $C^{1,0}$
angular flux field $\psi$ with $\sigma_{t,1}, \sigma_{t,2} > 0$ and continuous sources $q_\ell$,
$(\phi, \psi)$ with $\phi_\ell = \int_{-1}^1 \psi_\ell\,d\mu$ is a stationary fixed point of the
complete 5-stage $V$-cycle trace for `nCycles ≥ 1` if and only if $\psi$ solves the full
high-order LP BSM transport problem (`IsBSMTransportSolution`). -/
theorem isVCycleTrace_self_iff_isBSMTransportSolution
    {M : BinaryStochasticMedium} {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond}
    {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hσ : ∀ ℓ, 0 < M.sigmaT ℓ)
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hψ_cont : ∀ ℓ, ContinuousOn (fun p : ℝ × ℝ ↦ ψ ℓ p.1 p.2)
      (Icc 0 M.slabWidth ×ˢ Icc (-1 : ℝ) 1))
    (hψ_diff : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
      DifferentiableAt ℝ (fun y ↦ ψ ℓ y μ) x)
    (hψ_deriv : ∀ ℓ, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ ℓ y p.2) p.1)
      (Icc 0 M.slabWidth ×ˢ Icc (-1 : ℝ) 1))
    (hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxPos (ψ ℓ x))
    (hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxNeg (ψ ℓ x))
    (hcp : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < factorCPlus (ψ ℓ x))
    (hcn : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, factorCNeg (ψ ℓ x) < 0)
    {nCycles : ℕ} (hn : 1 ≤ nCycles) :
    (∃ ΦDown avgPhiCoarse avgJCoarse ΦMod,
      IsVCycleTrace M q bc nCycles (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ψ
        ΦDown avgPhiCoarse avgJCoarse ΦMod (fun m y ↦ scalarFluxMoment (ψ m y)) ψ) ↔
      IsBSMTransportSolution M q bc ψ := by
  constructor
  · rintro ⟨ΦDown, avgPhiCoarse, avgJCoarse, ΦMod, htrace⟩
    exact htrace.isBSMTransportSolution_of_stationary hn hσ hq hψ_cont hψ_diff hψ_deriv
  · intro hsol
    exact ⟨_, _, _, _, (hsol.isVCycleFixedPoint hpos hneg hcp hcn nCycles).1⟩

/-! ### Joint Non-Vacuity Witnesses on Exact Transport Solutions -/

private lemma integral_pos_of_pos_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hnn : ∀ μ ∈ Icc a b, 0 ≤ f μ)
    (hpos : ∀ μ ∈ Ioo a b, 0 < f μ) : 0 < ∫ μ in a..b, f μ := by
  have h1 : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab.le
  have hnn_ae : 0 ≤ᵐ[volume.restrict (uIoc a b)] f := by
    rw [uIoc_of_le hab.le, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun μ hμ ↦ hnn μ (Ioc_subset_Icc_self hμ)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn_ae h1]
  refine ⟨hab, ?_⟩
  have hsub : Ioo a b ⊆ Function.support f ∩ Ioc a b := fun μ hμ ↦
    ⟨(hpos μ hμ).ne', Ioo_subset_Ioc_self hμ⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    (measure_mono hsub)

/-- Any strictly positive classical LP BSM transport solution satisfies the full multilevel
$V$-cycle fixed-point trace `IsVCycleTrace` and `IsVCycleStep` for every inner cycle count
`nCycles : ℕ`. -/
theorem IsBSMTransportSolution.isVCycleFixedPoint_of_flux_pos {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ)
    (hflux : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, 0 < ψ ℓ x μ)
    (nCycles : ℕ) :
    IsVCycleTrace M q bc nCycles (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ψ (.ofAngularFlux ψ)
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ scalarFluxMoment (ψ ℓ x)))
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ currentMoment (ψ ℓ x)))
      (.ofAngularFlux ψ) (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ∧
    IsVCycleStep M q bc nCycles
      (fun m y ↦ scalarFluxMoment (ψ m y)) ψ (fun m y ↦ scalarFluxMoment (ψ m y)) ψ := by
  have hpos : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxPos (ψ ℓ x) := fun ℓ x hx ↦
    integral_pos_of_pos_on_Icc zero_lt_one
      ((hsol.continuousOn_flux ℓ).comp (continuousOn_const.prodMk continuousOn_id)
        fun μ hμ ↦ ⟨hx, by change -1 ≤ μ; linarith [hμ.1], hμ.2⟩)
      (fun μ hμ ↦ (hflux ℓ x hx μ ⟨by linarith [hμ.1], hμ.2⟩).le)
      (fun μ hμ ↦ hflux ℓ x hx μ ⟨by linarith [hμ.1], hμ.2.le⟩)
  have hneg : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < partialFluxNeg (ψ ℓ x) := fun ℓ x hx ↦
    integral_pos_of_pos_on_Icc (by norm_num)
      ((hsol.continuousOn_flux ℓ).comp (continuousOn_const.prodMk continuousOn_id)
        fun μ hμ ↦ ⟨hx, hμ.1, by change μ ≤ 1; linarith [hμ.2]⟩)
      (fun μ hμ ↦ (hflux ℓ x hx μ ⟨hμ.1, by linarith [hμ.2]⟩).le)
      (fun μ hμ ↦ hflux ℓ x hx μ ⟨hμ.1.le, by linarith [hμ.2]⟩)
  have hcp : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, 0 < factorCPlus (ψ ℓ x) := fun ℓ x hx ↦
    factorCPlus_pos (intervalIntegrable_zero_one_of_neg_one_one (hsol.intervalIntegrable_flux ℓ hx))
      (fun μ hμ ↦ (hflux ℓ x hx μ ⟨by linarith [hμ.1], hμ.2⟩).le) (hpos ℓ x hx)
  have hcn : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, factorCNeg (ψ ℓ x) < 0 := fun ℓ x hx ↦
    factorCNeg_neg
      (intervalIntegrable_neg_one_zero_of_neg_one_one (hsol.intervalIntegrable_flux ℓ hx))
      (fun μ hμ ↦ (hflux ℓ x hx μ ⟨hμ.1, by linarith [hμ.2]⟩).le) (hneg ℓ x hx)
  exact hsol.isVCycleFixedPoint hpos hneg hcp hcn nCycles

/-- Joint non-vacuity of the complete 5-stage multilevel $V$-cycle fixed point on the exact
linearly anisotropic non-symmetric transport solution `linearAnisotropicWitness_isSolution`. -/
theorem linearAnisotropicWitness_vCycleFixedPoint (nCycles : ℕ) :
    let M := linearAnisotropicWitnessMedium
    let q := linearAnisotropicSource 2 (1 / 2) (3 / 2) 4 1
    let bc := linearAnisotropicBC 4 1 2 2
    let ψ := linearAnisotropicFlux 4 1 2
    let φ := fun m y ↦ scalarFluxMoment (ψ m y)
    IsVCycleTrace M q bc nCycles φ ψ ψ (.ofAngularFlux ψ)
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ scalarFluxMoment (ψ ℓ x)))
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ currentMoment (ψ ℓ x)))
      (.ofAngularFlux ψ) φ ψ ∧
    IsVCycleStep M q bc nCycles φ ψ φ ψ :=
  linearAnisotropicWitness_isSolution.isVCycleFixedPoint_of_flux_pos
    (fun ℓ _ hx _ hμ ↦ linearAnisotropicWitness_flux_pos ℓ hx hμ) nCycles

/-- Joint non-vacuity of the complete 5-stage multilevel $V$-cycle fixed point on the exact
exponentially heterogeneous absorber transport solution
`heterogeneousAbsorberWitness_isSolution`. -/
theorem heterogeneousAbsorberWitness_vCycleFixedPoint (nCycles : ℕ) :
    let M := heterogeneousAbsorberWitnessMedium
    let q := heterogeneousAbsorberSource 1 2
    let bc := heterogeneousAbsorberBC 1 2 1 3 1 2
    let ψ := heterogeneousAbsorberFlux 1 2 1 3 1 2
    let φ := fun m y ↦ scalarFluxMoment (ψ m y)
    IsVCycleTrace M q bc nCycles φ ψ ψ (.ofAngularFlux ψ)
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ scalarFluxMoment (ψ ℓ x)))
      (fun x ↦ M.ensembleAvg (fun ℓ ↦ currentMoment (ψ ℓ x)))
      (.ofAngularFlux ψ) φ ψ ∧
    IsVCycleStep M q bc nCycles φ ψ φ ψ :=
  heterogeneousAbsorberWitness_isSolution.isVCycleFixedPoint_of_flux_pos
    (fun ℓ x _ μ _ ↦ heterogeneousAbsorberWitness_flux_pos ℓ x μ) nCycles

end Papers.arxiv_2104_01141
