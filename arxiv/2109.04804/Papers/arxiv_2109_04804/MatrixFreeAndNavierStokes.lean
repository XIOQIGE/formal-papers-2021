module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Zeifang, Jochen Schuetz,
   "Two-derivative deferred correction time discretization for the discontinuous Galerkin
   method", arXiv:2109.04804 (v1), https://arxiv.org/abs/2109.04804, DOI:
   https://doi.org/10.1016/j.jcp.2022.111353. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04804.ExtendedSystemAndPreconditioners

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix-Free Discretization, Hyperbolic Test Models, and Navier–Stokes BR2 Lifting

Formalization of Sections 4.1–4.2 (`numres.tex`, lines 6–85 and 295–338) and Section 5.1
(`applications.tex`, lines 1–118) of Zeifang and Schuetz (`arXiv:2109.04804v1`):

* **Matrix-free Jacobian-vector product (`eq:MatrixFree_nonlinear`, `eq:MatrixFree_linear`)**:
  `epsFDChoice`, `matrixFreeAction`, exact agreement with `𝒥 ΔX` for linear operators
  (`matrixFreeAction_linear_eq`), Lipschitz-Fréchet finite-difference truncation error bounds
  (`matrixFreeAction_nonlinear_error_le`), and the scaled perturbation bound for `epsFDChoice`
  (`matrixFreeAction_epsFDChoice_error_le`).
* **Hyperbolic model PDEs (`numres.tex:7–14, 67–84`)**: 2D linear scalar advection flux
  `scalarAdvFluxCLM` and exact traveling sine wave `linAdvWave_solves_pde` (`eq:linadv_ini`); 2D
  non-dimensional compressible Euler pressure `eulerPressure`, flux `eulerFlux` (`eq:Euler`),
  Lax–Friedrichs matrix `eulerLam`, exact nonlinear entropy-wave PDE solution verification
  `eulerEntropyWave_solves_pde` (`eq:euler_convtest`), pointwise positive-density `C^2`
  regularity (`contDiffAt_eulerPressure`, `contDiffAt_eulerFlux`, `differentiableAt_eulerFlux`),
  and physical Euler instantiations of `w_{tt} = R^(2)(w, R^(1)(w))`, `∂R^(2)_h/∂σ = ∂R^(1)_h/∂w`,
  and `∂R^(2)_h/∂w = D²F` (`eulerEntropyWave_second_time_deriv`,
  `fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1_euler`, `fderiv_dgsemR2_w_eq_dgsemHessianOp_euler`).
* **Navier–Stokes BR2 lifting operators (`applications.tex:1–55, 69–103`)**: ideal-gas transport
  relations, symmetric viscous stress tensor `viscousStressTensor2D`, viscous flux
  `nsViscousFlux2D` (`eq:NavierStokes`) with positive-density `w`- and joint `(w, d)`-
  differentiability (`differentiableAt_nsViscousFlux2D_w`,
  `differentiableAt_uncurry_nsViscousFlux2D`) and continuous linear map `nsViscousFlux2DCLM`,
  collocated strong/weak global and local BR2 edge lifting operators (`dgsemStrongGradCLM`,
  `br2FaceJumpCLM`, `br2GlobalLiftingCLM`, `br2LocalLiftingCLM`, `br2FullLiftingCLM`) with
  strong-weak equivalence and Cartesian constant free-stream preservation, and the general
  lifted-gradient chain rule `∂d/∂w = ∂η/∂σ` (`fderiv_liftedGrad_eq_fderiv_liftedGradDeriv_sigma`).
  For the four-face viscous DGSEM operators `nsDgsemR1` and `nsDgsemR2` and full Navier–Stokes
  Jacobian identities, see `NavierStokesOperators.lean`.

## Main declarations

* `Papers.arxiv_2109_04804.epsFDChoice`, `Papers.arxiv_2109_04804.matrixFreeAction`,
  `Papers.arxiv_2109_04804.matrixFreeAction_linear_eq`,
  `Papers.arxiv_2109_04804.matrixFreeAction_nonlinear_error_le`,
  `Papers.arxiv_2109_04804.matrixFreeAction_epsFDChoice_error_le`.
* `Papers.arxiv_2109_04804.scalarAdvFluxCLM`, `Papers.arxiv_2109_04804.linAdvWave`,
  `Papers.arxiv_2109_04804.linAdvWave_solves_pde`,
  `Papers.arxiv_2109_04804.eulerPressure`, `Papers.arxiv_2109_04804.eulerFlux`,
  `Papers.arxiv_2109_04804.eulerLam`, `Papers.arxiv_2109_04804.eulerEntropyWave`,
  `Papers.arxiv_2109_04804.eulerEntropyWave_primitives`,
  `Papers.arxiv_2109_04804.eulerEntropyWave_solves_pde`,
  `Papers.arxiv_2109_04804.contDiffAt_eulerPressure`,
  `Papers.arxiv_2109_04804.contDiffAt_eulerFlux`,
  `Papers.arxiv_2109_04804.differentiableAt_eulerFlux`,
  `Papers.arxiv_2109_04804.eulerEntropyWave_second_time_deriv`,
  `Papers.arxiv_2109_04804.fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1_euler`,
  `Papers.arxiv_2109_04804.fderiv_dgsemR2_w_eq_dgsemHessianOp_euler`.
* `Papers.arxiv_2109_04804.nsWGrad`, `Papers.arxiv_2109_04804.differentiableAt_nsWGrad`,
  `Papers.arxiv_2109_04804.viscousStressTensor2D`,
  `Papers.arxiv_2109_04804.viscousStressTensor2D_symm`,
  `Papers.arxiv_2109_04804.nsViscousFlux2D`, `Papers.arxiv_2109_04804.nsViscousFlux2DCLM`,
  `Papers.arxiv_2109_04804.differentiableAt_nsViscousFlux2D_w`,
  `Papers.arxiv_2109_04804.differentiableAt_uncurry_nsViscousFlux2D`,
  `Papers.arxiv_2109_04804.br2GlobalLiftingCLM`, `Papers.arxiv_2109_04804.br2LocalLiftingCLM`,
  `Papers.arxiv_2109_04804.br2FullLiftingCLM`,
  `Papers.arxiv_2109_04804.br2GlobalLiftingCLM_eq_strong_add_jumps`,
  `Papers.arxiv_2109_04804.br2FullLiftingCLM_cartesian_const_eq_zero`,
  `Papers.arxiv_2109_04804.liftedGrad`, `Papers.arxiv_2109_04804.liftedGradDeriv`,
  `Papers.arxiv_2109_04804.fderiv_liftedGrad_eq_fderiv_liftedGradDeriv_sigma`.

## Source correspondence

* `numres.tex` (Sections 4.1–4.2, `arXiv:2109.04804v1`):
  - `\label{eq:linadv_ini}` (`numres.tex:7–14`): `scalarAdvFluxCLM`, `linAdvWave`,
    `linAdvWave_solves_pde`.
  - `\label{eq:Euler}`, `\label{eq:euler_convtest}` (`numres.tex:67–84`): `eulerPressure`,
    `eulerFlux`, `eulerLam`, `eulerEntropyWave`, `eulerEntropyWave_primitives`,
    `eulerEntropyWave_solves_pde`, `contDiffAt_eulerPressure`, `contDiffAt_eulerFlux`,
    `differentiableAt_eulerFlux`, `eulerEntropyWave_second_time_deriv`,
    `fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1_euler`, `fderiv_dgsemR2_w_eq_dgsemHessianOp_euler`.
  - `\label{eq:MatrixFree_nonlinear}`, `\label{eq:MatrixFree_linear}` (`numres.tex:299–338`):
    `epsFDChoice`, `matrixFreeAction`, `matrixFreeAction_linear_eq`,
    `matrixFreeAction_nonlinear_error_le`, `matrixFreeAction_epsFDChoice_error_le`.
* `applications.tex` (Section 5.1, `arXiv:2109.04804v1`):
  - `\label{eq:NavierStokes}`, `\label{eq:LiftingEq}` (`applications.tex:2–20`):
    `specificGasConstant`, `specificHeatCp`, `thermalConductivity`, `idealGasTemp`, `nsWGrad`,
    `viscousStressTensor2D`, `viscousStressTensor2D_symm`, `nsViscousFlux2D`,
    `nsViscousFlux2DCLM`, `differentiableAt_nsViscousFlux2D_w`,
    `differentiableAt_uncurry_nsViscousFlux2D`.
  - `\label{eq:Lifting}`, `\label{eq:Lifting_eta}` and local BR2 edge
    lifting (`applications.tex:37–55, 92–103`): `dgsemStrongGradCLM`, `br2FaceJumpCLM`,
    `br2GlobalLiftingCLM`, `br2LocalLiftingCLM`, `br2FullLiftingCLM`,
    `br2GlobalLiftingCLM_eq_strong_add_jumps`, `liftedGrad`, `liftedGradDeriv`,
    `fderiv_liftedGrad_eq_fderiv_liftedGradDeriv_sigma`.

## Formalization Notes

* Inherits the repaired Gauss–Legendre collocation derivative matrix `collocDiffMatrix`
  (`MD-DGSEM.tex:42`), repaired Lax–Friedrichs flux `dgsemLaxFriedrichs` (`MD-DGSEM.tex:51,87`),
  and repaired `extendedResidual` (`MD-DGSEM.tex:96`); see `Errata.lean` and `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2109_04804

open scoped BigOperators
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

/-! ### Matrix-Free Jacobian-Vector Approximation (`numres.tex`, Eqs. (20)–(21)) -/

section MatrixFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-difference perturbation parameter `ε_FD = √ε_machine / (ε ‖Δ(•)‖)` (`numres.tex:313`).
-/
noncomputable def epsFDChoice (epsMachine mach : ℝ) (Δv : E) : ℝ :=
  Real.sqrt epsMachine / (mach * ‖Δv‖)

/-- Matrix-free finite-difference approximation of `𝒥 ΔX` (`numres.tex`, `eq:MatrixFree_nonlinear`):
approximates the block Jacobian-vector product `(𝒥 (dw, dσ))` using one evaluation of `R₁` and two
perturbed evaluations of `R₂`. -/
noncomputable def matrixFreeAction (α₁ α₂ dt epsW epsSigma : ℝ) (R₁ : E → E) (R₂ : E → E → E)
    (w σ dw dσ : E) : E × E :=
  let fdR₁ := epsW⁻¹ • (R₁ (w + epsW • dw) - R₁ w)
  let fdR₂w := epsW⁻¹ • (R₂ (w + epsW • dw) σ - R₂ w σ)
  let fdR₂σ := epsSigma⁻¹ • (R₂ w (σ + epsSigma • dσ) - R₂ w σ)
  (dw - (α₁ * dt) • fdR₁ + (α₂ * dt ^ 2 / 2) • fdR₂w + (α₂ * dt ^ 2 / 2) • fdR₂σ,
   -fdR₁ + dσ)

/-- **Exactness of matrix-free action for linear systems (`numres.tex`, `eq:MatrixFree_linear`)**:
whenever `R₁` is linear and `R₂(w, σ) = R₁(σ)` (the linear-flux relation), `matrixFreeAction`
reproduces the exact Jacobian-vector product for all nonzero `epsW, epsSigma`. -/
theorem matrixFreeAction_linear_eq (α₁ α₂ dt epsW epsSigma : ℝ)
    (hepsW : epsW ≠ 0) (hepsS : epsSigma ≠ 0)
    (R₁ : E →L[ℝ] E) (w σ dw dσ : E) :
    matrixFreeAction α₁ α₂ dt epsW epsSigma R₁ (fun _ s ↦ R₁ s) w σ dw dσ =
      (dw - (α₁ * dt) • R₁ dw + (α₂ * dt ^ 2 / 2) • R₁ dσ, -R₁ dw + dσ) := by
  have h1 : epsW⁻¹ • (R₁ (w + epsW • dw) - R₁ w) = R₁ dw := by
    rw [map_add, map_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hepsW, one_smul]
  have h2 : epsW⁻¹ • (R₁ σ - R₁ σ) = (0 : E) := by rw [sub_self, smul_zero]
  have h3 : epsSigma⁻¹ • (R₁ (σ + epsSigma • dσ) - R₁ σ) = R₁ dσ := by
    rw [map_add, map_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hepsS, one_smul]
  simp only [matrixFreeAction, h1, h2, h3, smul_zero, add_zero]

private lemma norm_fd_sub_fderiv_le {f : E → E} {x v : E} {ε L : ℝ} (hε : ε ≠ 0)
    (hf : ∀ z ∈ segment ℝ x (x + ε • v), DifferentiableAt ℝ f z)
    (hLip : ∀ z ∈ segment ℝ x (x + ε • v), ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * ‖z - x‖) :
    ‖ε⁻¹ • (f (x + ε • v) - f x) - fderiv ℝ f x v‖ ≤ L * |ε| * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hbound' : ∀ z ∈ segment ℝ x (x + ε • v),
        ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * (|ε| * ‖v‖) := by
      intro z hz
      have hseg : ‖z - x‖ ≤ |ε| * ‖v‖ := by
        rcases mem_segment_iff_div.mp hz with ⟨a, b, _, hb, hab, hz_eq⟩
        set α := a / (a + b)
        set β := b / (a + b)
        have hβ0 : 0 ≤ β := div_nonneg hb hab.le
        have hβ1 : β ≤ 1 := (div_le_one hab).mpr (by linarith)
        have hαβ : α + β = 1 := by rw [← add_div, div_self hab.ne']
        have hzx : z - x = β • (ε • v) := by
          calc z - x = z - (α + β) • x := by rw [hαβ, one_smul]
            _ = (α • x + β • (x + ε • v)) - (α • x + β • x) := by rw [← hz_eq, add_smul]
            _ = β • (x + ε • v) - β • x := by abel
            _ = β • (ε • v) := by rw [← smul_sub, add_sub_cancel_left]
        rw [hzx, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hβ0]
        exact mul_le_of_le_one_left (by positivity) hβ1
      have hpos : 0 < ‖(x + ε • v) - x‖ := by
        rw [add_sub_cancel_left, norm_pos_iff]
        exact smul_ne_zero hε hv
      have hL0 : 0 ≤ L := nonneg_of_mul_nonneg_left
        ((norm_nonneg _).trans (hLip (x + ε • v) (right_mem_segment ℝ x (x + ε • v)))) hpos
      exact (hLip z hz).trans (mul_le_mul_of_nonneg_left hseg hL0)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le' hf hbound'
      (convex_segment x (x + ε • v)) (left_mem_segment ℝ x (x + ε • v))
      (right_mem_segment ℝ x (x + ε • v))
    have hmvt' : ‖(f (x + ε • v) - f x) - ε • fderiv ℝ f x v‖ ≤
        L * (|ε| * ‖v‖) * (|ε| * ‖v‖) := by
      simpa only [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs] using hmvt
    have hinv : ε⁻¹ • (f (x + ε • v) - f x) - fderiv ℝ f x v =
        ε⁻¹ • ((f (x + ε • v) - f x) - ε • fderiv ℝ f x v) := by
      symm
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hε, one_smul]
    rw [hinv, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |ε|⁻¹ * ‖(f (x + ε • v) - f x) - ε • fderiv ℝ f x v‖
        ≤ |ε|⁻¹ * (L * (|ε| * ‖v‖) * (|ε| * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hmvt' (inv_nonneg.mpr (abs_nonneg _))
      _ = L * |ε| * ‖v‖ ^ 2 := by
          have hpos : |ε| ≠ 0 := abs_ne_zero.mpr hε
          field_simp [hpos]

/-- **Nonlinear finite-difference approximation bound (`numres.tex`, `eq:MatrixFree_nonlinear`)**:
under Lipschitz Fréchet derivatives along the perturbation segments, the matrix-free action
approximates the exact extended Jacobian-vector product to `O(|ε_W| ‖dw‖² + |ε_σ| ‖dσ‖²)`. -/
theorem matrixFreeAction_nonlinear_error_le (α₁ α₂ dt epsW epsSigma L₁ L₂w L₂σ : ℝ)
    (hepsW : epsW ≠ 0) (hepsS : epsSigma ≠ 0)
    (R₁ : E → E) (R₂ : E → E → E) (w σ dw dσ : E)
    (hR₁_diff : ∀ z ∈ segment ℝ w (w + epsW • dw), DifferentiableAt ℝ R₁ z)
    (hR₁_lip : ∀ z ∈ segment ℝ w (w + epsW • dw),
      ‖fderiv ℝ R₁ z - fderiv ℝ R₁ w‖ ≤ L₁ * ‖z - w‖)
    (hR₂w_diff : ∀ z ∈ segment ℝ w (w + epsW • dw), DifferentiableAt ℝ (fun u ↦ R₂ u σ) z)
    (hR₂w_lip : ∀ z ∈ segment ℝ w (w + epsW • dw),
      ‖fderiv ℝ (fun u ↦ R₂ u σ) z - fderiv ℝ (fun u ↦ R₂ u σ) w‖ ≤ L₂w * ‖z - w‖)
    (hR₂σ_diff : ∀ s ∈ segment ℝ σ (σ + epsSigma • dσ), DifferentiableAt ℝ (R₂ w) s)
    (hR₂σ_lip : ∀ s ∈ segment ℝ σ (σ + epsSigma • dσ),
      ‖fderiv ℝ (R₂ w) s - fderiv ℝ (R₂ w) σ‖ ≤ L₂σ * ‖s - σ‖) :
    let J₁ := fderiv ℝ R₁ w
    let H := fderiv ℝ (fun u ↦ R₂ u σ) w
    let J₂σ := fderiv ℝ (R₂ w) σ
    let mf := matrixFreeAction α₁ α₂ dt epsW epsSigma R₁ R₂ w σ dw dσ
    let exact₁ := dw - (α₁ * dt) • J₁ dw + (α₂ * dt ^ 2 / 2) • (H dw + J₂σ dσ)
    let exact₂ := -J₁ dw + dσ
    ‖mf.1 - exact₁‖ ≤
        (|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂w) * |epsW| * ‖dw‖ ^ 2 +
          |α₂ * dt ^ 2 / 2| * L₂σ * |epsSigma| * ‖dσ‖ ^ 2 ∧
      ‖mf.2 - exact₂‖ ≤ L₁ * |epsW| * ‖dw‖ ^ 2 := by
  have e1 := norm_fd_sub_fderiv_le hepsW hR₁_diff hR₁_lip
  have e2 := norm_fd_sub_fderiv_le hepsW hR₂w_diff hR₂w_lip
  have e3 := norm_fd_sub_fderiv_le hepsS hR₂σ_diff hR₂σ_lip
  refine ⟨?_, ?_⟩
  · have hsplit : (matrixFreeAction α₁ α₂ dt epsW epsSigma R₁ R₂ w σ dw dσ).1 -
        (dw - (α₁ * dt) • fderiv ℝ R₁ w dw +
          (α₂ * dt ^ 2 / 2) • (fderiv ℝ (fun u ↦ R₂ u σ) w dw + fderiv ℝ (R₂ w) σ dσ)) =
        -(α₁ * dt) • (epsW⁻¹ • (R₁ (w + epsW • dw) - R₁ w) - fderiv ℝ R₁ w dw) +
        (α₂ * dt ^ 2 / 2) • (epsW⁻¹ • (R₂ (w + epsW • dw) σ - R₂ w σ) -
          fderiv ℝ (fun u ↦ R₂ u σ) w dw) +
        (α₂ * dt ^ 2 / 2) • (epsSigma⁻¹ • (R₂ w (σ + epsSigma • dσ) - R₂ w σ) -
          fderiv ℝ (R₂ w) σ dσ) := by
      simp only [matrixFreeAction]; module
    rw [hsplit]
    have b1 : ‖-(α₁ * dt) • (epsW⁻¹ • (R₁ (w + epsW • dw) - R₁ w) - fderiv ℝ R₁ w dw)‖ ≤
        |α₁ * dt| * (L₁ * |epsW| * ‖dw‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
    have b2 : ‖(α₂ * dt ^ 2 / 2) • (epsW⁻¹ • (R₂ (w + epsW • dw) σ - R₂ w σ) -
          fderiv ℝ (fun u ↦ R₂ u σ) w dw)‖ ≤
        |α₂ * dt ^ 2 / 2| * (L₂w * |epsW| * ‖dw‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
    have b3 : ‖(α₂ * dt ^ 2 / 2) • (epsSigma⁻¹ • (R₂ w (σ + epsSigma • dσ) - R₂ w σ) -
          fderiv ℝ (R₂ w) σ dσ)‖ ≤
        |α₂ * dt ^ 2 / 2| * (L₂σ * |epsSigma| * ‖dσ‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
    have htri := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)
    exact htri.trans_eq (by ring)
  · have hsplit2 : (matrixFreeAction α₁ α₂ dt epsW epsSigma R₁ R₂ w σ dw dσ).2 -
        (-fderiv ℝ R₁ w dw + dσ) =
        -(epsW⁻¹ • (R₁ (w + epsW • dw) - R₁ w) - fderiv ℝ R₁ w dw) := by
      simp only [matrixFreeAction]; module
    rw [hsplit2, norm_neg]
    exact e1

/-- **Scaled truncation error bound for `epsFDChoice` (`numres.tex:313`)**: choosing
`epsW = epsFDChoice epsMachine mach dw` and `epsSigma = epsFDChoice epsMachine mach dσ` cancels one
power of `‖dw‖` and `‖dσ‖`, yielding an `O(√ε_machine / ε)` relative Jacobian-vector error. -/
theorem matrixFreeAction_epsFDChoice_error_le (α₁ α₂ dt epsMachine mach L₁ L₂w L₂σ : ℝ)
    (hepsM : 0 < epsMachine) (hmach : 0 < mach)
    (R₁ : E → E) (R₂ : E → E → E) (w σ dw dσ : E)
    (hdw : dw ≠ 0) (hdσ : dσ ≠ 0)
    (hR₁_diff : ∀ z ∈ segment ℝ w (w + epsFDChoice epsMachine mach dw • dw),
      DifferentiableAt ℝ R₁ z)
    (hR₁_lip : ∀ z ∈ segment ℝ w (w + epsFDChoice epsMachine mach dw • dw),
      ‖fderiv ℝ R₁ z - fderiv ℝ R₁ w‖ ≤ L₁ * ‖z - w‖)
    (hR₂w_diff : ∀ z ∈ segment ℝ w (w + epsFDChoice epsMachine mach dw • dw),
      DifferentiableAt ℝ (fun u ↦ R₂ u σ) z)
    (hR₂w_lip : ∀ z ∈ segment ℝ w (w + epsFDChoice epsMachine mach dw • dw),
      ‖fderiv ℝ (fun u ↦ R₂ u σ) z - fderiv ℝ (fun u ↦ R₂ u σ) w‖ ≤ L₂w * ‖z - w‖)
    (hR₂σ_diff : ∀ s ∈ segment ℝ σ (σ + epsFDChoice epsMachine mach dσ • dσ),
      DifferentiableAt ℝ (R₂ w) s)
    (hR₂σ_lip : ∀ s ∈ segment ℝ σ (σ + epsFDChoice epsMachine mach dσ • dσ),
      ‖fderiv ℝ (R₂ w) s - fderiv ℝ (R₂ w) σ‖ ≤ L₂σ * ‖s - σ‖) :
    let J₁ := fderiv ℝ R₁ w
    let H := fderiv ℝ (fun u ↦ R₂ u σ) w
    let J₂σ := fderiv ℝ (R₂ w) σ
    let mf := matrixFreeAction α₁ α₂ dt (epsFDChoice epsMachine mach dw)
      (epsFDChoice epsMachine mach dσ) R₁ R₂ w σ dw dσ
    let exact₁ := dw - (α₁ * dt) • J₁ dw + (α₂ * dt ^ 2 / 2) • (H dw + J₂σ dσ)
    let exact₂ := -J₁ dw + dσ
    ‖mf.1 - exact₁‖ ≤
        (Real.sqrt epsMachine / mach) *
          ((|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂w) * ‖dw‖ +
            |α₂ * dt ^ 2 / 2| * L₂σ * ‖dσ‖) ∧
      ‖mf.2 - exact₂‖ ≤ (Real.sqrt epsMachine / mach) * (L₁ * ‖dw‖) := by
  have hsqrt : 0 < Real.sqrt epsMachine := Real.sqrt_pos.mpr hepsM
  have hdw_pos : 0 < ‖dw‖ := norm_pos_iff.mpr hdw
  have hdσ_pos : 0 < ‖dσ‖ := norm_pos_iff.mpr hdσ
  have hepsW_pos : 0 < epsFDChoice epsMachine mach dw := div_pos hsqrt (mul_pos hmach hdw_pos)
  have hepsS_pos : 0 < epsFDChoice epsMachine mach dσ := div_pos hsqrt (mul_pos hmach hdσ_pos)
  obtain ⟨h1, h2⟩ := matrixFreeAction_nonlinear_error_le α₁ α₂ dt
    (epsFDChoice epsMachine mach dw) (epsFDChoice epsMachine mach dσ) L₁ L₂w L₂σ
    hepsW_pos.ne' hepsS_pos.ne' R₁ R₂ w σ dw dσ
    hR₁_diff hR₁_lip hR₂w_diff hR₂w_lip hR₂σ_diff hR₂σ_lip
  have hcW : |epsFDChoice epsMachine mach dw| * ‖dw‖ ^ 2 =
      (Real.sqrt epsMachine / mach) * ‖dw‖ := by
    rw [abs_of_pos hepsW_pos, epsFDChoice]
    have hm : mach ≠ 0 := hmach.ne'
    have hn : ‖dw‖ ≠ 0 := hdw_pos.ne'
    field_simp [hm, hn]
  have hcS : |epsFDChoice epsMachine mach dσ| * ‖dσ‖ ^ 2 =
      (Real.sqrt epsMachine / mach) * ‖dσ‖ := by
    rw [abs_of_pos hepsS_pos, epsFDChoice]
    have hm : mach ≠ 0 := hmach.ne'
    have hn : ‖dσ‖ ≠ 0 := hdσ_pos.ne'
    field_simp [hm, hn]
  refine ⟨h1.trans_eq ?_, h2.trans_eq ?_⟩
  · calc (|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂w) * |epsFDChoice epsMachine mach dw| * ‖dw‖ ^ 2 +
            |α₂ * dt ^ 2 / 2| * L₂σ * |epsFDChoice epsMachine mach dσ| * ‖dσ‖ ^ 2
        = (|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂w) *
            (|epsFDChoice epsMachine mach dw| * ‖dw‖ ^ 2) +
          |α₂ * dt ^ 2 / 2| * L₂σ *
            (|epsFDChoice epsMachine mach dσ| * ‖dσ‖ ^ 2) := by ring
      _ = (Real.sqrt epsMachine / mach) *
            ((|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂w) * ‖dw‖ +
              |α₂ * dt ^ 2 / 2| * L₂σ * ‖dσ‖) := by rw [hcW, hcS]; ring
  · calc L₁ * |epsFDChoice epsMachine mach dw| * ‖dw‖ ^ 2
        = L₁ * (|epsFDChoice epsMachine mach dw| * ‖dw‖ ^ 2) := by ring
      _ = (Real.sqrt epsMachine / mach) * (L₁ * ‖dw‖) := by rw [hcW]; ring

end MatrixFree

/-! ### Linear Scalar Advection and Compressible Euler Models (`numres.tex:7–84`) -/

section TestModels

/-- Linear scalar advection flux `F(w) = a w` (`numres.tex:7`) packaged as a `ContinuousLinearMap`.
-/
noncomputable def scalarAdvFluxCLM (a : Fin 2 → ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → Fin 1 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w d _ ↦ a d * w 0
      map_add' := fun u v ↦ by ext d i; simp [mul_add]
      map_smul' := fun c u ↦ by ext d i; simp; ring }

/-- Exact sine-wave solution `w(x, t) = sin(π (x₁ + x₂ - (a₁ + a₂) t))` (`numres.tex`,
`eq:linadv_ini`). -/
noncomputable def linAdvWave (a : Fin 2 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  Real.sin (Real.pi * ((x 0 + x 1) - (a 0 + a 1) * t))

private lemma hasDerivAt_linAdvWave_t (a x : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ linAdvWave a x τ)
      (Real.cos (Real.pi * ((x 0 + x 1) - (a 0 + a 1) * t)) *
        (-(Real.pi * (a 0 + a 1)))) t := by
  have ha : HasDerivAt (fun τ ↦ Real.pi * ((x 0 + x 1) - (a 0 + a 1) * τ))
      (-(Real.pi * (a 0 + a 1))) t := by
    have hlin := ((hasDerivAt_id t).const_mul (a 0 + a 1)).const_sub (x 0 + x 1)
    simpa using (hlin.const_mul Real.pi).congr_deriv (by ring)
  exact (Real.hasDerivAt_sin _).comp t ha

private lemma hasDerivAt_linAdvWave_x0 (a x : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ linAdvWave a ![s, x 1] t)
      (Real.cos (Real.pi * ((x 0 + x 1) - (a 0 + a 1) * t)) * Real.pi) (x 0) := by
  have ha : HasDerivAt (fun s ↦ Real.pi * ((s + x 1) - (a 0 + a 1) * t)) Real.pi (x 0) := by
    have hlin := (((hasDerivAt_id (x 0)).add_const (x 1)).sub_const
      ((a 0 + a 1) * t)).const_mul Real.pi
    simpa using hlin.congr_deriv (by ring)
  exact (Real.hasDerivAt_sin _).comp (x 0) ha

private lemma hasDerivAt_linAdvWave_x1 (a x : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ linAdvWave a ![x 0, s] t)
      (Real.cos (Real.pi * ((x 0 + x 1) - (a 0 + a 1) * t)) * Real.pi) (x 1) := by
  have ha : HasDerivAt (fun s ↦ Real.pi * ((x 0 + s) - (a 0 + a 1) * t)) Real.pi (x 1) := by
    have hlin := (((hasDerivAt_const (x 1) (x 0)).add (hasDerivAt_id (x 1))).sub_const
      ((a 0 + a 1) * t)).const_mul Real.pi
    simpa using hlin.congr_deriv (by ring)
  exact (Real.hasDerivAt_sin _).comp (x 1) ha

/-- Traveling-wave PDE verification: `linAdvWave a` solves `w_t + a₀ ∂_{x₀} w + a₁ ∂_{x₁} w = 0`.
-/
theorem linAdvWave_solves_pde (a x : Fin 2 → ℝ) (t : ℝ) :
    deriv (fun τ ↦ linAdvWave a x τ) t +
        a 0 * deriv (fun s ↦ linAdvWave a ![s, x 1] t) (x 0) +
        a 1 * deriv (fun s ↦ linAdvWave a ![x 0, s] t) (x 1) = 0 := by
  rw [(hasDerivAt_linAdvWave_t a x t).deriv, (hasDerivAt_linAdvWave_x0 a x t).deriv,
    (hasDerivAt_linAdvWave_x1 a x t).deriv]
  ring

/-- Non-dimensional equation of state `p = (γ - 1)(E - (ε² / 2) ρ ‖v‖²)` (`numres.tex:73`). -/
noncomputable def eulerPressure (γ eps : ℝ) (w : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (w 3 - (eps ^ 2 / 2) * ((w 1 ^ 2 + w 2 ^ 2) / w 0))

/-- 2D non-dimensional compressible Euler flux `F(w)` (`numres.tex`, `eq:Euler`). -/
noncomputable def eulerFlux (γ eps : ℝ) (w : Fin 4 → ℝ) : Fin 2 → Fin 4 → ℝ :=
  let ρ := w 0
  let m₁ := w 1
  let m₂ := w 2
  let E := w 3
  let p := eulerPressure γ eps w
  fun dir ↦
    if dir = 0 then ![m₁, m₁ ^ 2 / ρ + p / eps ^ 2, m₁ * m₂ / ρ, (m₁ / ρ) * (E + p)]
    else ![m₂, m₁ * m₂ / ρ, m₂ ^ 2 / ρ + p / eps ^ 2, (m₂ / ρ) * (E + p)]

/-- Global Lax–Friedrichs dissipation matrix `λ = diag(1/ε, 1, 1, 1/ε)` (`numres.tex:75`). -/
noncomputable def eulerLam (eps : ℝ) : (Fin 2 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  fun _ ↦ Matrix.diagonal ![1 / eps, 1, 1, 1 / eps]

/-- Exact density wave `ρ(x, t) = 1 + 0.3 sin(π (x₁ + x₂ - (a₁ + a₂) t))` (`numres.tex:80`,
`eq:euler_convtest`). -/
noncomputable def eulerEntropyDensity (a x : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  1 + (3 / 10 : ℝ) * linAdvWave a x t

/-- Strict positivity `0 < eulerEntropyDensity a x t` everywhere on `ℝ² × ℝ`. -/
theorem eulerEntropyDensity_pos (a x : Fin 2 → ℝ) (t : ℝ) :
    0 < eulerEntropyDensity a x t := by
  have hsin : -1 ≤ linAdvWave a x t := Real.neg_one_le_sin _
  unfold eulerEntropyDensity
  linarith

/-- Conservative state vector `w(x, t) = (ρ, ρ a₁, ρ a₂, E)` of the 2D nonlinear Euler entropy-wave
convergence test (`numres.tex:78–84`, `eq:euler_convtest`) with velocity `v = a` and unit pressure
`p = 1`. -/
noncomputable def eulerEntropyWave (γ eps : ℝ) (a x : Fin 2 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let ρ := eulerEntropyDensity a x t
  ![ρ, ρ * a 0, ρ * a 1, 1 / (γ - 1) + (eps ^ 2 / 2) * ρ * (a 0 ^ 2 + a 1 ^ 2)]

@[simp]
lemma eulerEntropyWave_zero (γ eps : ℝ) (a x : Fin 2 → ℝ) (t : ℝ) :
    eulerEntropyWave γ eps a x t 0 = eulerEntropyDensity a x t := rfl

@[simp]
lemma eulerEntropyWave_one (γ eps : ℝ) (a x : Fin 2 → ℝ) (t : ℝ) :
    eulerEntropyWave γ eps a x t 1 = eulerEntropyDensity a x t * a 0 := rfl

@[simp]
lemma eulerEntropyWave_two (γ eps : ℝ) (a x : Fin 2 → ℝ) (t : ℝ) :
    eulerEntropyWave γ eps a x t 2 = eulerEntropyDensity a x t * a 1 := rfl

@[simp]
lemma eulerEntropyWave_three (γ eps : ℝ) (a x : Fin 2 → ℝ) (t : ℝ) :
    eulerEntropyWave γ eps a x t 3 =
      1 / (γ - 1) + (eps ^ 2 / 2) * eulerEntropyDensity a x t * (a 0 ^ 2 + a 1 ^ 2) := rfl

/-- Primitive-variable recovery for `eulerEntropyWave`: whenever `γ ≠ 1`, its density is
`eulerEntropyDensity a x t`, its velocity is `a`, and its pressure `eulerPressure` is `1`. -/
theorem eulerEntropyWave_primitives {γ : ℝ} (hγ : γ ≠ 1) (eps : ℝ) (a x : Fin 2 → ℝ) (t : ℝ) :
    let w := eulerEntropyWave γ eps a x t
    w 0 = eulerEntropyDensity a x t ∧
      w 1 / w 0 = a 0 ∧
      w 2 / w 0 = a 1 ∧
      eulerPressure γ eps w = 1 := by
  have hρ : eulerEntropyDensity a x t ≠ 0 := (eulerEntropyDensity_pos a x t).ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [eulerEntropyWave_zero, eulerEntropyWave_one]
    exact mul_div_cancel_left₀ (a 0) hρ
  · simp only [eulerEntropyWave_zero, eulerEntropyWave_two]
    exact mul_div_cancel_left₀ (a 1) hρ
  · simp only [eulerPressure, eulerEntropyWave_zero, eulerEntropyWave_one, eulerEntropyWave_two,
      eulerEntropyWave_three]
    field_simp [hρ, hγ1]
    ring

private lemma affine_eulerDensity_pde (a x : Fin 2 → ℝ) (t α₀ α₁ β₀ γ₀ : ℝ)
    {ft fx0 fx1 : ℝ → ℝ}
    (hft : ∀ τ, ft τ = α₀ + α₁ * eulerEntropyDensity a x τ)
    (hfx0 : ∀ s, fx0 s = β₀ + (a 0 * α₁) * eulerEntropyDensity a ![s, x 1] t)
    (hfx1 : ∀ s, fx1 s = γ₀ + (a 1 * α₁) * eulerEntropyDensity a ![x 0, s] t) :
    deriv ft t + deriv fx0 (x 0) + deriv fx1 (x 1) = 0 := by
  have hdt_ρ : HasDerivAt (fun τ ↦ eulerEntropyDensity a x τ)
      ((3 / 10 : ℝ) * (Real.cos (Real.pi * ((x 0 + x 1) - (a 0 + a 1) * t)) *
        (-(Real.pi * (a 0 + a 1))))) t :=
    ((hasDerivAt_linAdvWave_t a x t).const_mul (3 / 10 : ℝ)).const_add 1
  have hdx0_ρ : HasDerivAt (fun s ↦ eulerEntropyDensity a ![s, x 1] t)
      ((3 / 10 : ℝ) * (Real.cos (Real.pi * ((x 0 + x 1) - (a 0 + a 1) * t)) * Real.pi)) (x 0) :=
    ((hasDerivAt_linAdvWave_x0 a x t).const_mul (3 / 10 : ℝ)).const_add 1
  have hdx1_ρ : HasDerivAt (fun s ↦ eulerEntropyDensity a ![x 0, s] t)
      ((3 / 10 : ℝ) * (Real.cos (Real.pi * ((x 0 + x 1) - (a 0 + a 1) * t)) * Real.pi)) (x 1) :=
    ((hasDerivAt_linAdvWave_x1 a x t).const_mul (3 / 10 : ℝ)).const_add 1
  rw [funext hft, funext hfx0, funext hfx1,
    ((hdt_ρ.const_mul α₁).const_add α₀).deriv,
    ((hdx0_ρ.const_mul (a 0 * α₁)).const_add β₀).deriv,
    ((hdx1_ρ.const_mul (a 1 * α₁)).const_add γ₀).deriv]
  ring

/-- **Exact nonlinear 2D Euler PDE verification (`numres.tex:67–84`, `eq:Euler`,
`eq:euler_convtest`)**: whenever `γ ≠ 1`, `eulerEntropyWave γ eps a` is an exact classical solution
of `w_t + ∂_{x₁} F₁(w) + ∂_{x₂} F₂(w) = 0` across all four conservation components. -/
theorem eulerEntropyWave_solves_pde {γ : ℝ} (hγ : γ ≠ 1) (eps : ℝ) (a x : Fin 2 → ℝ)
    (t : ℝ) (c : Fin 4) :
    deriv (fun τ ↦ eulerEntropyWave γ eps a x τ c) t +
        deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![s, x 1] t) 0 c) (x 0) +
        deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![x 0, s] t) 1 c) (x 1) = 0 := by
  fin_cases c
  · change deriv (fun τ ↦ eulerEntropyWave γ eps a x τ 0) t +
      deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![s, x 1] t) 0 0) (x 0) +
      deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![x 0, s] t) 1 0) (x 1) = 0
    refine affine_eulerDensity_pde a x t 0 1 0 0
      (fun τ ↦ by simp)
      (fun s ↦ by simp [eulerFlux]; ring)
      (fun s ↦ by simp [eulerFlux]; ring)
  · change deriv (fun τ ↦ eulerEntropyWave γ eps a x τ 1) t +
      deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![s, x 1] t) 0 1) (x 0) +
      deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![x 0, s] t) 1 1) (x 1) = 0
    refine affine_eulerDensity_pde a x t 0 (a 0) (1 / eps ^ 2) 0
      (fun τ ↦ by simp; ring)
      (fun s ↦ ?_)
      (fun s ↦ ?_)
    · have hp := (eulerEntropyWave_primitives hγ eps a ![s, x 1] t).2.2.2
      have hρ : eulerEntropyDensity a ![s, x 1] t ≠ 0 :=
        (eulerEntropyDensity_pos a ![s, x 1] t).ne'
      have hf : eulerFlux γ eps (eulerEntropyWave γ eps a ![s, x 1] t) 0 1 =
          (eulerEntropyWave γ eps a ![s, x 1] t 1) ^ 2 /
            eulerEntropyWave γ eps a ![s, x 1] t 0 +
            eulerPressure γ eps (eulerEntropyWave γ eps a ![s, x 1] t) / eps ^ 2 := rfl
      rw [hf, hp, eulerEntropyWave_zero, eulerEntropyWave_one]
      field_simp [hρ]
      ring
    · have hρ : eulerEntropyDensity a ![x 0, s] t ≠ 0 :=
        (eulerEntropyDensity_pos a ![x 0, s] t).ne'
      have hf : eulerFlux γ eps (eulerEntropyWave γ eps a ![x 0, s] t) 1 1 =
          eulerEntropyWave γ eps a ![x 0, s] t 1 *
            eulerEntropyWave γ eps a ![x 0, s] t 2 /
            eulerEntropyWave γ eps a ![x 0, s] t 0 := rfl
      rw [hf, eulerEntropyWave_zero, eulerEntropyWave_one, eulerEntropyWave_two]
      field_simp [hρ]
      ring
  · change deriv (fun τ ↦ eulerEntropyWave γ eps a x τ 2) t +
      deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![s, x 1] t) 0 2) (x 0) +
      deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![x 0, s] t) 1 2) (x 1) = 0
    refine affine_eulerDensity_pde a x t 0 (a 1) 0 (1 / eps ^ 2)
      (fun τ ↦ by simp; ring)
      (fun s ↦ ?_)
      (fun s ↦ ?_)
    · have hρ : eulerEntropyDensity a ![s, x 1] t ≠ 0 :=
        (eulerEntropyDensity_pos a ![s, x 1] t).ne'
      have hf : eulerFlux γ eps (eulerEntropyWave γ eps a ![s, x 1] t) 0 2 =
          eulerEntropyWave γ eps a ![s, x 1] t 1 *
            eulerEntropyWave γ eps a ![s, x 1] t 2 /
            eulerEntropyWave γ eps a ![s, x 1] t 0 := rfl
      rw [hf, eulerEntropyWave_zero, eulerEntropyWave_one, eulerEntropyWave_two]
      field_simp [hρ]
      ring
    · have hp := (eulerEntropyWave_primitives hγ eps a ![x 0, s] t).2.2.2
      have hρ : eulerEntropyDensity a ![x 0, s] t ≠ 0 :=
        (eulerEntropyDensity_pos a ![x 0, s] t).ne'
      have hf : eulerFlux γ eps (eulerEntropyWave γ eps a ![x 0, s] t) 1 2 =
          (eulerEntropyWave γ eps a ![x 0, s] t 2) ^ 2 /
            eulerEntropyWave γ eps a ![x 0, s] t 0 +
            eulerPressure γ eps (eulerEntropyWave γ eps a ![x 0, s] t) / eps ^ 2 := rfl
      rw [hf, hp, eulerEntropyWave_zero, eulerEntropyWave_two]
      field_simp [hρ]
      ring
  · change deriv (fun τ ↦ eulerEntropyWave γ eps a x τ 3) t +
      deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![s, x 1] t) 0 3) (x 0) +
      deriv (fun s ↦ eulerFlux γ eps (eulerEntropyWave γ eps a ![x 0, s] t) 1 3) (x 1) = 0
    refine affine_eulerDensity_pde a x t (1 / (γ - 1))
      ((eps ^ 2 / 2) * (a 0 ^ 2 + a 1 ^ 2))
      (a 0 * (1 / (γ - 1) + 1))
      (a 1 * (1 / (γ - 1) + 1))
      (fun τ ↦ by simp; ring)
      (fun s ↦ ?_)
      (fun s ↦ ?_)
    · obtain ⟨_, hv0, _, hp⟩ := eulerEntropyWave_primitives hγ eps a ![s, x 1] t
      have hf : eulerFlux γ eps (eulerEntropyWave γ eps a ![s, x 1] t) 0 3 =
          (eulerEntropyWave γ eps a ![s, x 1] t 1 /
            eulerEntropyWave γ eps a ![s, x 1] t 0) *
            (eulerEntropyWave γ eps a ![s, x 1] t 3 +
              eulerPressure γ eps (eulerEntropyWave γ eps a ![s, x 1] t)) := rfl
      rw [hf, hv0, hp, eulerEntropyWave_three]
      ring
    · obtain ⟨_, _, hv1, hp⟩ := eulerEntropyWave_primitives hγ eps a ![x 0, s] t
      have hf : eulerFlux γ eps (eulerEntropyWave γ eps a ![x 0, s] t) 1 3 =
          (eulerEntropyWave γ eps a ![x 0, s] t 2 /
            eulerEntropyWave γ eps a ![x 0, s] t 0) *
            (eulerEntropyWave γ eps a ![x 0, s] t 3 +
              eulerPressure γ eps (eulerEntropyWave γ eps a ![x 0, s] t)) := rfl
      rw [hf, hv1, hp, eulerEntropyWave_three]
      ring

/-- Pointwise `C^2` regularity of `eulerPressure γ eps` at every positive-density state
`w 0 ≠ 0`. -/
theorem contDiffAt_eulerPressure (γ eps : ℝ) {w : Fin 4 → ℝ} (hw0 : w 0 ≠ 0) :
    ContDiffAt ℝ 2 (eulerPressure γ eps) w := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun u : Fin 4 → ℝ ↦ u i) w :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.contDiffAt
  have hkin : ContDiffAt ℝ 2 (fun u : Fin 4 → ℝ ↦ (u 1 ^ 2 + u 2 ^ 2) / u 0) w :=
    (((hc 1).pow 2).add ((hc 2).pow 2)).fun_div (hc 0) hw0
  exact contDiffAt_const.mul ((hc 3).sub (contDiffAt_const.mul hkin))

/-- Pointwise `C^2` regularity of `eulerFlux γ eps` at every positive-density state `w 0 ≠ 0`. -/
theorem contDiffAt_eulerFlux (γ eps : ℝ) {w : Fin 4 → ℝ} (hw0 : w 0 ≠ 0) :
    ContDiffAt ℝ 2 (eulerFlux γ eps) w := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun u : Fin 4 → ℝ ↦ u i) w :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.contDiffAt
  have hp : ContDiffAt ℝ 2 (eulerPressure γ eps) w := contDiffAt_eulerPressure γ eps hw0
  rw [contDiffAt_pi]
  intro dir
  rw [contDiffAt_pi]
  intro c
  fin_cases dir <;> fin_cases c
  · exact hc 1
  · exact (((hc 1).pow 2).fun_div (hc 0) hw0).add (hp.div_const (eps ^ 2))
  · exact ((hc 1).mul (hc 2)).fun_div (hc 0) hw0
  · exact ((hc 1).fun_div (hc 0) hw0).mul ((hc 3).add hp)
  · exact hc 2
  · exact ((hc 1).mul (hc 2)).fun_div (hc 0) hw0
  · exact (((hc 2).pow 2).fun_div (hc 0) hw0).add (hp.div_const (eps ^ 2))
  · exact ((hc 2).fun_div (hc 0) hw0).mul ((hc 3).add hp)

/-- Pointwise differentiability of `eulerFlux γ eps` at every positive-density state `w 0 ≠ 0`.
-/
theorem differentiableAt_eulerFlux (γ eps : ℝ) {w : Fin 4 → ℝ} (hw0 : w 0 ≠ 0) :
    DifferentiableAt ℝ (eulerFlux γ eps) w :=
  (contDiffAt_eulerFlux γ eps hw0).differentiableAt (by norm_num)

/-- Physical Euler instantiation of `second_time_deriv_eq_pdeSecondDerivOp` (`introduction.tex`,
Eqs. (1)–(4), and `numres.tex`, `eq:euler_convtest`): the smooth entropy-wave solution
`eulerEntropyWave γ eps a` has `w 0 > 0` everywhere, hence satisfies
`w_{tt} = R^(2)(w, R^(1)(w))` for the singular-at-`ρ = 0` flux `eulerFlux γ eps`. -/
theorem eulerEntropyWave_second_time_deriv {γ : ℝ} (hγ : γ ≠ 1) (eps : ℝ)
    (a x : Fin 2 → ℝ) (t : ℝ) :
    deriv (fun τ ↦ deriv (fun s ↦ eulerEntropyWave γ eps a x s) τ) t =
      pdeSecondDerivOp (eulerFlux γ eps) (fun y ↦ eulerEntropyWave γ eps a y t)
        (pdeFirstDerivOp (eulerFlux γ eps) (fun y ↦ eulerEntropyWave γ eps a y t)) x := by
  let w : ℝ → (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun τ y ↦ eulerEntropyWave γ eps a y τ
  have hw_cd_all : ContDiff ℝ 2 (Function.uncurry w) := by
    have ht : ContDiff ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ q.1) := contDiff_fst
    have hx0 : ContDiff ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ q.2 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp contDiff_snd
    have hx1 : ContDiff ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ q.2 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp contDiff_snd
    have hρ : ContDiff ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ eulerEntropyDensity a q.2 q.1) :=
      contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul ((hx0.add hx1).sub (contDiff_const.mul ht)))))
    rw [contDiff_pi]
    intro c
    fin_cases c
    · exact hρ
    · exact hρ.mul contDiff_const
    · exact hρ.mul contDiff_const
    · exact contDiff_const.add ((contDiff_const.mul hρ).mul contDiff_const)
  have hw_pde : ∀ τ y, deriv (fun s ↦ w s y) τ = pdeFirstDerivOp (eulerFlux γ eps) (w τ) y := by
    intro τ y
    have hw_diff : DifferentiableAt ℝ (Function.uncurry w) (τ, y) :=
      hw_cd_all.contDiffAt.differentiableAt (by norm_num)
    have hw_t : DifferentiableAt ℝ (fun s ↦ w s y) τ :=
      hw_diff.comp (f := fun s ↦ (s, y)) τ (differentiableAt_id.prodMk (differentiableAt_const y))
    have hw_y : DifferentiableAt ℝ (fun z ↦ w τ z) y :=
      hw_diff.comp (f := fun z ↦ (τ, z)) y ((differentiableAt_const τ).prodMk differentiableAt_id)
    have hF_y : DifferentiableAt ℝ (eulerFlux γ eps) (w τ y) :=
      differentiableAt_eulerFlux γ eps (eulerEntropyDensity_pos a y τ).ne'
    ext c
    have ht_c : deriv (fun s ↦ w s y c) τ = (deriv (fun s ↦ w s y) τ) c := by
      let projC : (Fin 4 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c
      exact (projC.hasFDerivAt.comp_hasDerivAt τ hw_t.hasDerivAt).deriv
    have hdir_diff : ∀ dir : Fin 2,
        DifferentiableAt ℝ (fun z ↦ eulerFlux γ eps (w τ z) dir c) y := by
      intro dir
      let projDC : (Fin 2 → Fin 4 → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 4 → ℝ) dir)
      exact (projDC.differentiableAt.comp (w τ y) hF_y).comp y hw_y
    have hx0_c : deriv (fun s ↦ eulerFlux γ eps (w τ ![s, y 1]) 0 c) (y 0) =
        fderiv ℝ (fun z ↦ eulerFlux γ eps (w τ z) 0 c) y (Pi.single 0 1) := by
      let φ₀ : ℝ → Fin 2 → ℝ := fun s ↦ ![s, y 1]
      have hφ₀_eq : φ₀ (y 0) = y := by
        ext i; fin_cases i <;> rfl
      have hφ₀_deriv : HasDerivAt φ₀ (Pi.single 0 1) (y 0) := by
        have hpi : HasFDerivAt φ₀
            (ContinuousLinearMap.pi fun i : Fin 2 ↦
              if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0) (y 0) := by
          refine hasFDerivAt_pi.mpr fun i ↦ ?_
          fin_cases i
          · dsimp; exact hasFDerivAt_id (y 0)
          · dsimp; exact hasFDerivAt_const (y 1) (y 0)
        refine hpi.hasDerivAt.congr_deriv ?_
        ext i
        fin_cases i <;> simp
      have hcomp := ((hφ₀_eq ▸ (hdir_diff 0).hasFDerivAt).comp_hasDerivAt (y 0) hφ₀_deriv).deriv
      simpa only [Function.comp_def, φ₀, hφ₀_eq] using hcomp
    have hx1_c : deriv (fun s ↦ eulerFlux γ eps (w τ ![y 0, s]) 1 c) (y 1) =
        fderiv ℝ (fun z ↦ eulerFlux γ eps (w τ z) 1 c) y (Pi.single 1 1) := by
      let φ₁ : ℝ → Fin 2 → ℝ := fun s ↦ ![y 0, s]
      have hφ₁_eq : φ₁ (y 1) = y := by
        ext i; fin_cases i <;> rfl
      have hφ₁_deriv : HasDerivAt φ₁ (Pi.single 1 1) (y 1) := by
        have hpi : HasFDerivAt φ₁
            (ContinuousLinearMap.pi fun i : Fin 2 ↦
              if i = 0 then 0 else ContinuousLinearMap.id ℝ ℝ) (y 1) := by
          refine hasFDerivAt_pi.mpr fun i ↦ ?_
          fin_cases i
          · dsimp; exact hasFDerivAt_const (y 0) (y 1)
          · dsimp; exact hasFDerivAt_id (y 1)
        refine hpi.hasDerivAt.congr_deriv ?_
        ext i
        fin_cases i <;> simp
      have hcomp := ((hφ₁_eq ▸ (hdir_diff 1).hasFDerivAt).comp_hasDerivAt (y 1) hφ₁_deriv).deriv
      simpa only [Function.comp_def, φ₁, hφ₁_eq] using hcomp
    have hpde := eulerEntropyWave_solves_pde hγ eps a y τ c
    have hrhs : pdeFirstDerivOp (eulerFlux γ eps) (w τ) y c =
        -(∑ dir : Fin 2,
          fderiv ℝ (fun z ↦ eulerFlux γ eps (w τ z) dir c) y (Pi.single dir 1)) := rfl
    rw [← ht_c, hrhs, Fin.sum_univ_two, ← hx0_c, ← hx1_c]
    dsimp only [w] at hpde ⊢
    linarith
  exact second_time_deriv_eq_pdeSecondDerivOp (eulerFlux γ eps) w t x
    (contDiffAt_eulerFlux γ eps (eulerEntropyDensity_pos a x t).ne') hw_cd_all.contDiffAt hw_pde

/-- Physical Euler instantiation of `fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1`
(`MD-DGSEM.tex:116`, `numres.tex`, `eq:Euler`): for any volume- and face-positive-density state
`w`, `∂R^(2)_h/∂σ(w, σ) = ∂R^(1)_h/∂w(w)` holds for `eulerFlux γ eps` and `eulerLam eps`. -/
theorem fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1_euler {nE N : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N) (γ eps : ℝ)
    (w σ : GlobalDof nE N 4 → ℝ)
    (hρ_vol : ∀ e i j, w (e, i, j, 0) ≠ 0)
    (hρ_face : ∀ e dir isPos q, faceLeftState w e dir isPos q 0 ≠ 0) :
    fderiv ℝ (fun s ↦ dgsemR2 mesh (eulerFlux γ eps) (eulerLam eps) w s) σ =
      fderiv ℝ (dgsemR1 mesh (eulerFlux γ eps) (eulerLam eps)) w :=
  fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1 mesh (eulerFlux γ eps) (eulerLam eps) w σ
    (fun e i j ↦ differentiableAt_eulerFlux γ eps (hρ_vol e i j))
    (fun e dir isPos q ↦ differentiableAt_eulerFlux γ eps (hρ_face e dir isPos q))

/-- Physical Euler instantiation of `fderiv_dgsemR2_w_eq_dgsemHessianOp`
(`MD-DGSEM.tex:122`, `numres.tex`, `eq:Euler`): for any volume- and face-positive-density state
`w`, `∂R^(2)_h/∂w(w, σ) δw` equals `dgsemHessianOp` evaluated at `D²(eulerFlux γ eps)`. -/
theorem fderiv_dgsemR2_w_eq_dgsemHessianOp_euler {nE N : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N) (γ eps : ℝ)
    (w σ δw : GlobalDof nE N 4 → ℝ)
    (hρ_vol : ∀ e i j, w (e, i, j, 0) ≠ 0)
    (hρ_face : ∀ e dir isPos q, faceLeftState w e dir isPos q 0 ≠ 0) :
    fderiv ℝ (fun u ↦ dgsemR2 mesh (eulerFlux γ eps) (eulerLam eps) u σ) w δw =
      dgsemHessianOp mesh (fderiv ℝ (fderiv ℝ (eulerFlux γ eps))) w σ δw :=
  fderiv_dgsemR2_w_eq_dgsemHessianOp mesh (eulerFlux γ eps) (eulerLam eps) w σ δw
    (fun e i j ↦ contDiffAt_eulerFlux γ eps (hρ_vol e i j))
    (fun e dir isPos q ↦ contDiffAt_eulerFlux γ eps (hρ_face e dir isPos q))

end TestModels

/-! ### Compressible Navier–Stokes and BR2 Lifting Extension (`applications.tex`, §5.1) -/

section NavierStokesBR2

/-- Specific gas constant `R = 1 / (γ ε²)` (`applications.tex:10`). -/
noncomputable def specificGasConstant (γ eps : ℝ) : ℝ := 1 / (γ * eps ^ 2)

/-- Specific heat capacity at constant pressure `c_p = R γ / (γ - 1)` (`applications.tex:10`). -/
noncomputable def specificHeatCp (γ eps : ℝ) : ℝ := specificGasConstant γ eps * γ / (γ - 1)

/-- Thermal conductivity `λ = c_p μ / Pr` (`applications.tex:10`). -/
noncomputable def thermalConductivity (γ eps μ pr : ℝ) : ℝ := specificHeatCp γ eps * μ / pr

/-- Ideal-gas temperature `T = p / (ρ R)` (`applications.tex:10`). -/
noncomputable def idealGasTemp (γ eps : ℝ) (w : Fin 4 → ℝ) : ℝ :=
  eulerPressure γ eps w / (w 0 * specificGasConstant γ eps)

/-- Gradient variable vector `w_grad = (v₁, v₂, T)^T` (`applications.tex`, `eq:LiftingEq`). -/
noncomputable def nsWGrad (γ eps : ℝ) (w : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![w 1 / w 0, w 2 / w 0, idealGasTemp γ eps w]

/-- Pointwise differentiability of `nsWGrad γ eps` at every positive-density state `u 0 ≠ 0`. -/
theorem differentiableAt_nsWGrad (γ eps : ℝ) {u : Fin 4 → ℝ} (hu0 : u 0 ≠ 0) :
    DifferentiableAt ℝ (nsWGrad γ eps) u := by
  rw [differentiableAt_pi]
  intro k
  have hc : ∀ i : Fin 4, DifferentiableAt ℝ (fun v : Fin 4 → ℝ ↦ v i) u :=
    fun i ↦ differentiableAt_pi.mp differentiableAt_id i
  have hinv0 : DifferentiableAt ℝ (fun v : Fin 4 → ℝ ↦ (v 0)⁻¹) u := (hc 0).inv hu0
  have hp : DifferentiableAt ℝ (eulerPressure γ eps) u := by
    have hpeq : eulerPressure γ eps = fun v : Fin 4 → ℝ ↦
        (γ - 1) * (v 3 - (eps ^ 2 / 2) * (((v 1 * v 1) + (v 2 * v 2)) * (v 0)⁻¹)) := by
      ext v
      simp only [eulerPressure, sq, div_eq_mul_inv]
    rw [hpeq]
    exact (((hc 3).sub (((((hc 1).mul (hc 1)).add
      ((hc 2).mul (hc 2))).mul hinv0).const_mul (eps ^ 2 / 2)))).const_mul (γ - 1)
  fin_cases k
  · change DifferentiableAt ℝ (fun v : Fin 4 → ℝ ↦ v 1 / v 0) u
    simp_rw [div_eq_mul_inv]
    exact (hc 1).mul hinv0
  · change DifferentiableAt ℝ (fun v : Fin 4 → ℝ ↦ v 2 / v 0) u
    simp_rw [div_eq_mul_inv]
    exact (hc 2).mul hinv0
  · change DifferentiableAt ℝ (fun v : Fin 4 → ℝ ↦ idealGasTemp γ eps v) u
    have hT : (fun v : Fin 4 → ℝ ↦ idealGasTemp γ eps v) =
        fun v ↦ (eulerPressure γ eps v * (v 0)⁻¹) * (specificGasConstant γ eps)⁻¹ := by
      ext v
      simp only [idealGasTemp, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hT]
    exact (hp.mul hinv0).mul_const (specificGasConstant γ eps)⁻¹

/-- Viscous stress tensor `τ = μ (∇v + (∇v)^T - (2/3) (∇·v) I)` (`applications.tex:8`). -/
noncomputable def viscousStressTensor2D (μ : ℝ) (dv : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ μ * (dv i j + dv j i - if i = j then (2 / 3 : ℝ) * (dv 0 0 + dv 1 1) else 0)

/-- Exact symmetry `τ_{ij} = τ_{ji}` of the 2D viscous stress tensor (`applications.tex:8`). -/
theorem viscousStressTensor2D_symm (μ : ℝ) (dv : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    viscousStressTensor2D μ dv i j = viscousStressTensor2D μ dv j i := by
  fin_cases i <;> fin_cases j <;>
    simp only [viscousStressTensor2D, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one,
      one_ne_zero] <;>
    ring

/-- 2D compressible Navier–Stokes viscous flux `F^v(w, d)` (`applications.tex`, `eq:NavierStokes`),
where `d : Fin 2 → Fin 3 → ℝ` supplies `(∂_dir v₁, ∂_dir v₂, ∂_dir T)`. -/
noncomputable def nsViscousFlux2D (γ eps μ pr : ℝ) (w : Fin 4 → ℝ) (d : Fin 2 → Fin 3 → ℝ) :
    Fin 2 → Fin 4 → ℝ :=
  let v : Fin 2 → ℝ := ![w 1 / w 0, w 2 / w 0]
  let dv : Fin 2 → Fin 2 → ℝ := fun a b ↦ d b ⟨a.val, by omega⟩
  let tau := viscousStressTensor2D μ dv
  let lam := thermalConductivity γ eps μ pr
  fun dir ↦
    ![0,
      tau dir 0,
      tau dir 1,
      (tau dir 0 * v 0 + tau dir 1 * v 1) + lam * d dir 2]

/-- Continuous linear map packaging `d ↦ nsViscousFlux2D γ eps μ pr w d` for any fixed conservative
state `w`. -/
noncomputable def nsViscousFlux2DCLM (γ eps μ pr : ℝ) (w : Fin 4 → ℝ) :
    (Fin 2 → Fin 3 → ℝ) →L[ℝ] (Fin 2 → Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := nsViscousFlux2D γ eps μ pr w
      map_add' := fun d₁ d₂ ↦ by
        ext dir c
        fin_cases dir <;> fin_cases c <;>
          simp [nsViscousFlux2D, viscousStressTensor2D] <;> ring
      map_smul' := fun a d ↦ by
        ext dir c
        fin_cases dir <;> fin_cases c <;>
          simp [nsViscousFlux2D, viscousStressTensor2D] <;> ring }

@[simp]
lemma nsViscousFlux2DCLM_apply (γ eps μ pr : ℝ) (w : Fin 4 → ℝ) (d : Fin 2 → Fin 3 → ℝ) :
    nsViscousFlux2DCLM γ eps μ pr w d = nsViscousFlux2D γ eps μ pr w d := rfl

/-- Exact global differentiability of `nsViscousFlux2D γ eps μ pr w` in the gradient argument `d`.
-/
theorem differentiable_nsViscousFlux2D_d (γ eps μ pr : ℝ) (w : Fin 4 → ℝ) :
    Differentiable ℝ (nsViscousFlux2D γ eps μ pr w) :=
  (nsViscousFlux2DCLM γ eps μ pr w).differentiable

/-- Joint pointwise differentiability of `Function.uncurry (nsViscousFlux2D γ eps μ pr)` at every
positive-density state-gradient pair `(w, d)` with `w 0 ≠ 0`. -/
theorem differentiableAt_uncurry_nsViscousFlux2D (γ eps μ pr : ℝ) {w : Fin 4 → ℝ}
    (hw0 : w 0 ≠ 0) (d : Fin 2 → Fin 3 → ℝ) :
    DifferentiableAt ℝ (Function.uncurry (nsViscousFlux2D γ eps μ pr)) (w, d) := by
  have hw : ∀ i : Fin 4,
      DifferentiableAt ℝ (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.1 i) (w, d) :=
    fun i ↦ differentiableAt_pi.mp differentiableAt_fst i
  have hd : ∀ (a : Fin 2) (b : Fin 3),
      DifferentiableAt ℝ (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.2 a b) (w, d) :=
    fun a b ↦ differentiableAt_pi.mp (differentiableAt_pi.mp differentiableAt_snd a) b
  have hdv : ∀ a b : Fin 2, DifferentiableAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.2 b ⟨a.val, by omega⟩) (w, d) :=
    fun a b ↦ hd b ⟨a.val, by omega⟩
  have htau : ∀ i j : Fin 2, DifferentiableAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦
        viscousStressTensor2D μ (fun a b ↦ p.2 b ⟨a.val, by omega⟩) i j) (w, d) := by
    intro i j
    unfold viscousStressTensor2D
    split_ifs
    · exact (((hdv i j).fun_add (hdv j i)).fun_sub
        (((hdv 0 0).fun_add (hdv 1 1)).const_mul (2 / 3 : ℝ))).const_mul μ
    · exact (((hdv i j).fun_add (hdv j i)).sub_const 0).const_mul μ
  have hinv0 : DifferentiableAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ (p.1 0)⁻¹) (w, d) :=
    (hw 0).inv hw0
  have hv0 : DifferentiableAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.1 1 / p.1 0) (w, d) := by
    simp_rw [div_eq_mul_inv]
    exact (hw 1).fun_mul hinv0
  have hv1 : DifferentiableAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.1 2 / p.1 0) (w, d) := by
    simp_rw [div_eq_mul_inv]
    exact (hw 2).fun_mul hinv0
  rw [differentiableAt_pi]
  intro dir
  rw [differentiableAt_pi]
  intro c
  fin_cases c
  · exact differentiableAt_const (0 : ℝ)
  · exact htau dir 0
  · exact htau dir 1
  · exact (((htau dir 0).fun_mul hv0).fun_add ((htau dir 1).fun_mul hv1)).fun_add
      ((hd dir 2).const_mul (thermalConductivity γ eps μ pr))

/-- Pointwise differentiability of `u ↦ nsViscousFlux2D γ eps μ pr u d` at every positive-density
state `w 0 ≠ 0`. -/
theorem differentiableAt_nsViscousFlux2D_w (γ eps μ pr : ℝ) {w : Fin 4 → ℝ} (hw0 : w 0 ≠ 0)
    (d : Fin 2 → Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun u ↦ nsViscousFlux2D γ eps μ pr u d) w :=
  (differentiableAt_uncurry_nsViscousFlux2D γ eps μ pr hw0 d).comp (f := fun u ↦ (u, d)) w
    (differentiableAt_id.prodMk (differentiableAt_const d))

/-! #### BR2 Global and Local Edge Lifting Operators (`applications.tex:37–55, 92–103`) -/

/-- Element-face degree-of-freedom index `(e, faceDir, faceIsPos, q, k)` for local BR2 edge
gradients `d^{L/R}` and `η^{L/R}`. -/
abbrev FaceDof (nE N mGrad : ℕ) : Type := Fin nE × Fin 2 × Bool × Fin (N + 1) × Fin mGrad

/-- Combined volume and face-edge lifted gradient carrier `(d_vol, d_face)`, storing the global
volume lifted polynomial at Gauss–Legendre nodes together with the local BR2 edge-lifted traces on
all four element faces (`applications.tex:37, 48–55`). -/
abbrev ViscousGradField (nE N mGrad : ℕ) : Type :=
  (Fin 2 → GlobalDof nE N mGrad → ℝ) × (Fin 2 → FaceDof nE N mGrad → ℝ)

/-- Extract the local volume gradient `d(e, i, j) : Fin 2 → Fin mGrad → ℝ`. -/
def volGrad {nE N mGrad : ℕ} (d : ViscousGradField nE N mGrad) (e : Fin nE)
    (i j : Fin (N + 1)) : Fin 2 → Fin mGrad → ℝ :=
  fun dir k ↦ d.1 dir (e, i, j, k)

/-- Continuous linear map extracting `volGrad d e i j`. -/
noncomputable def volGradCLM {nE N mGrad : ℕ} (e : Fin nE) (i j : Fin (N + 1)) :
    ViscousGradField nE N mGrad →L[ℝ] (Fin 2 → Fin mGrad → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ volGrad d e i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Extract the interior edge-lifted gradient `d^L` at face `(e, dir, isPos, q)`. -/
def faceLeftGrad {nE N mGrad : ℕ} (d : ViscousGradField nE N mGrad) (e : Fin nE)
    (dir : Fin 2) (isPos : Bool) (q : Fin (N + 1)) : Fin 2 → Fin mGrad → ℝ :=
  fun gdir k ↦ d.2 gdir (e, dir, isPos, q, k)

/-- Continuous linear map extracting `faceLeftGrad d e dir isPos q`. -/
noncomputable def faceLeftGradCLM {nE N mGrad : ℕ} (e : Fin nE) (dir : Fin 2) (isPos : Bool)
    (q : Fin (N + 1)) : ViscousGradField nE N mGrad →L[ℝ] (Fin 2 → Fin mGrad → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ faceLeftGrad d e dir isPos q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Extract the neighbor exterior edge-lifted gradient `d^R` across face `(e, dir, isPos, q)`. -/
def faceRightGrad {nE N mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (d : ViscousGradField nE N mGrad) (e : Fin nE) (dir : Fin 2) (isPos : Bool)
    (q : Fin (N + 1)) : Fin 2 → Fin mGrad → ℝ :=
  let p := mesh.partner e dir isPos q
  faceLeftGrad d p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Strong-form interior discrete DGSEM gradient `∇_h g` (equivalently the collocated weak gradient
evaluated with interior boundary traces `g^L` on all four element edges, `applications.tex:38,55`).
-/
noncomputable def dgsemStrongGradCLM {nE N mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N) :
    (GlobalDof nE N mGrad → ℝ) →L[ℝ] (Fin 2 → GlobalDof nE N mGrad → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g dir dof ↦
        let e := dof.1
        let i := dof.2.1
        let j := dof.2.2.1
        let c := dof.2.2.2
        let ξ := glRefNodes N
        let ω := glRefWeights N
        let Dhat := collocDiffMatrix ξ ω
        let vol1 := ∑ l : Fin (N + 1), Dhat i l * (mesh.metric e 0 l j dir * g (e, l, j, c))
        let tr := fun d' isPos q ↦
          faceLeftState g e d' isPos q c *
            mesh.normal e d' isPos q dir * mesh.surfElem e d' isPos q
        let surfPos1 := tr 0 true j * scaledLagrange ξ ω i 1
        let surfNeg1 := tr 0 false j * scaledLagrange ξ ω i (-1)
        let vol2 := ∑ μ : Fin (N + 1), Dhat j μ * (mesh.metric e 1 i μ dir * g (e, i, μ, c))
        let surfPos2 := tr 1 true i * scaledLagrange ξ ω j 1
        let surfNeg2 := tr 1 false i * scaledLagrange ξ ω j (-1)
        (mesh.jGeo e i j)⁻¹ * (vol1 + (surfPos1 + surfNeg1) + vol2 + (surfPos2 + surfNeg2))
      map_add' := fun g₁ g₂ ↦ by
        ext dir ⟨e, i, j, c⟩
        have hL : ∀ d' isPos q,
            faceLeftState (g₁ + g₂) e d' isPos q c =
              faceLeftState g₁ e d' isPos q c + faceLeftState g₂ e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceLeftStateCLM e d' isPos q).map_add g₁ g₂) c
        simp only [Pi.add_apply, hL, mul_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun a g ↦ by
        ext dir ⟨e, i, j, c⟩
        have hL : ∀ d' isPos q,
            faceLeftState (a • g) e d' isPos q c = a * faceLeftState g e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceLeftStateCLM e d' isPos q).map_smul a g) c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hL]
        have hv1 : (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
            (mesh.metric e 0 l j dir * (a * g (e, l, j, c)))) =
            a * ∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
              (mesh.metric e 0 l j dir * g (e, l, j, c)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        have hv2 : (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
            (mesh.metric e 1 i μ dir * (a * g (e, i, μ, c)))) =
            a * ∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
              (mesh.metric e 1 i μ dir * g (e, i, μ, c)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ ↦ by ring
        rw [hv1, hv2]
        ring }

/-- Single-edge BR2 interface jump lifting operator `r_f(g)` for face `(faceDir, faceIsPos)`,
lifting `(g^* - g^L) · n = (1/2)(g^R - g^L) · n` onto the element polynomial space
(`applications.tex:38, 48–55`). -/
noncomputable def br2FaceJumpCLM {nE N mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (faceDir : Fin 2) (faceIsPos : Bool) :
    (GlobalDof nE N mGrad → ℝ) →L[ℝ] (Fin 2 → GlobalDof nE N mGrad → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g dir dof ↦
        let e := dof.1
        let i := dof.2.1
        let j := dof.2.2.1
        let c := dof.2.2.2
        let ξ := glRefNodes N
        let ω := glRefWeights N
        let jmp := fun d' isPos q ↦
          (1 / 2 : ℝ) * (faceRightState mesh g e d' isPos q c -
            faceLeftState g e d' isPos q c) *
            mesh.normal e d' isPos q dir * mesh.surfElem e d' isPos q
        (mesh.jGeo e i j)⁻¹ *
          if faceDir = 0 then jmp 0 faceIsPos j * scaledLagrange ξ ω i (faceCoord faceIsPos)
          else jmp 1 faceIsPos i * scaledLagrange ξ ω j (faceCoord faceIsPos)
      map_add' := fun g₁ g₂ ↦ by
        ext dir ⟨e, i, j, c⟩
        have hL : ∀ d' isPos q,
            faceLeftState (g₁ + g₂) e d' isPos q c =
              faceLeftState g₁ e d' isPos q c + faceLeftState g₂ e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceLeftStateCLM e d' isPos q).map_add g₁ g₂) c
        have hR : ∀ d' isPos q,
            faceRightState mesh (g₁ + g₂) e d' isPos q c =
              faceRightState mesh g₁ e d' isPos q c + faceRightState mesh g₂ e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceRightStateCLM mesh e d' isPos q).map_add g₁ g₂) c
        simp only [Pi.add_apply, hL, hR]
        split_ifs <;> ring
      map_smul' := fun a g ↦ by
        ext dir ⟨e, i, j, c⟩
        have hL : ∀ d' isPos q,
            faceLeftState (a • g) e d' isPos q c = a * faceLeftState g e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceLeftStateCLM e d' isPos q).map_smul a g) c
        have hR : ∀ d' isPos q,
            faceRightState mesh (a • g) e d' isPos q c = a * faceRightState mesh g e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceRightStateCLM mesh e d' isPos q).map_smul a g) c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hL, hR]
        split_ifs <;> ring }

/-- Collocated 2D Gauss–Legendre BR2 global lifting operator `L_lift(u)` solving
`eq:Lifting` (`applications.tex:37`) as a continuous linear map in the nodal field `u`. -/
noncomputable def br2GlobalLiftingCLM {nE N mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N) :
    (GlobalDof nE N mGrad → ℝ) →L[ℝ] (Fin 2 → GlobalDof nE N mGrad → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g dir dof ↦
        let e := dof.1
        let i := dof.2.1
        let j := dof.2.2.1
        let c := dof.2.2.2
        let ξ := glRefNodes N
        let ω := glRefWeights N
        let Dhat := collocDiffMatrix ξ ω
        let vol1 := ∑ l : Fin (N + 1), Dhat i l * (mesh.metric e 0 l j dir * g (e, l, j, c))
        let avg := fun d' isPos q ↦
          (1 / 2 : ℝ) * (faceLeftState g e d' isPos q c +
            faceRightState mesh g e d' isPos q c) *
            mesh.normal e d' isPos q dir * mesh.surfElem e d' isPos q
        let surfPos1 := avg 0 true j * scaledLagrange ξ ω i 1
        let surfNeg1 := avg 0 false j * scaledLagrange ξ ω i (-1)
        let vol2 := ∑ μ : Fin (N + 1), Dhat j μ * (mesh.metric e 1 i μ dir * g (e, i, μ, c))
        let surfPos2 := avg 1 true i * scaledLagrange ξ ω j 1
        let surfNeg2 := avg 1 false i * scaledLagrange ξ ω j (-1)
        (mesh.jGeo e i j)⁻¹ * (vol1 + (surfPos1 + surfNeg1) + vol2 + (surfPos2 + surfNeg2))
      map_add' := fun g₁ g₂ ↦ by
        ext dir ⟨e, i, j, c⟩
        have hL : ∀ d' isPos q,
            faceLeftState (g₁ + g₂) e d' isPos q c =
              faceLeftState g₁ e d' isPos q c + faceLeftState g₂ e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceLeftStateCLM e d' isPos q).map_add g₁ g₂) c
        have hR : ∀ d' isPos q,
            faceRightState mesh (g₁ + g₂) e d' isPos q c =
              faceRightState mesh g₁ e d' isPos q c + faceRightState mesh g₂ e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceRightStateCLM mesh e d' isPos q).map_add g₁ g₂) c
        simp only [Pi.add_apply, hL, hR, mul_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun a g ↦ by
        ext dir ⟨e, i, j, c⟩
        have hL : ∀ d' isPos q,
            faceLeftState (a • g) e d' isPos q c = a * faceLeftState g e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceLeftStateCLM e d' isPos q).map_smul a g) c
        have hR : ∀ d' isPos q,
            faceRightState mesh (a • g) e d' isPos q c = a * faceRightState mesh g e d' isPos q c :=
          fun d' isPos q ↦ congrFun ((faceRightStateCLM mesh e d' isPos q).map_smul a g) c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hL, hR]
        have hv1 : (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
            (mesh.metric e 0 l j dir * (a * g (e, l, j, c)))) =
            a * ∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
              (mesh.metric e 0 l j dir * g (e, l, j, c)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        have hv2 : (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
            (mesh.metric e 1 i μ dir * (a * g (e, i, μ, c)))) =
            a * ∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
              (mesh.metric e 1 i μ dir * g (e, i, μ, c)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ ↦ by ring
        rw [hv1, hv2]
        ring }

/-- **Strong-to-weak equivalence of BR2 global lifting (`applications.tex:37–38, 55`)**: the weak
global lifting `br2GlobalLiftingCLM` equals the strong-form discrete gradient `dgsemStrongGradCLM`
plus the sum of the four face jump liftings `br2FaceJumpCLM`. -/
theorem br2GlobalLiftingCLM_eq_strong_add_jumps {nE N mGrad : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N) :
    br2GlobalLiftingCLM (mGrad := mGrad) mesh =
      dgsemStrongGradCLM mesh +
        (br2FaceJumpCLM mesh 0 true + br2FaceJumpCLM mesh 0 false +
          br2FaceJumpCLM mesh 1 true + br2FaceJumpCLM mesh 1 false) := by
  ext g dir ⟨e, i, j, c⟩
  have hfc_t : faceCoord true = 1 := rfl
  have hfc_f : faceCoord false = -1 := rfl
  simp only [add_apply, Pi.add_apply, br2GlobalLiftingCLM, dgsemStrongGradCLM,
    br2FaceJumpCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ↓reduceIte, one_ne_zero, hfc_t, hfc_f]
  ring

/-- Local BR2 lifting operator `d^{loc, f} = ∇_h g + η_BR2 r_f(g)` for element edge
`(faceDir, faceIsPos)` with stabilization parameter `ηBR2` (`applications.tex:48–55`). -/
noncomputable def br2LocalLiftingCLM {nE N mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (ηBR2 : ℝ) (faceDir : Fin 2) (faceIsPos : Bool) :
    (GlobalDof nE N mGrad → ℝ) →L[ℝ] (Fin 2 → GlobalDof nE N mGrad → ℝ) :=
  dgsemStrongGradCLM mesh + ηBR2 • br2FaceJumpCLM mesh faceDir faceIsPos

/-- Full BR2 lifting operator pairing the global volume lifted gradient `br2GlobalLiftingCLM` with
the edge traces of each edge's local BR2 lifted polynomial `br2LocalLiftingCLM mesh ηBR2`
(`applications.tex:37, 48–55, 93, 98`). -/
noncomputable def br2FullLiftingCLM {nE N mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (ηBR2 : ℝ) : (GlobalDof nE N mGrad → ℝ) →L[ℝ] ViscousGradField nE N mGrad :=
  (br2GlobalLiftingCLM mesh).prod
    (LinearMap.toContinuousLinearMap
      { toFun := fun g gdir idx ↦
          faceLeftState (br2LocalLiftingCLM mesh ηBR2 idx.2.1 idx.2.2.1 g gdir)
            idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2
        map_add' := fun g₁ g₂ ↦ by
          ext gdir ⟨e, fDir, fPos, q, k⟩
          dsimp only [Pi.add_apply]
          have hm : br2LocalLiftingCLM mesh ηBR2 fDir fPos (g₁ + g₂) gdir =
              br2LocalLiftingCLM mesh ηBR2 fDir fPos g₁ gdir +
                br2LocalLiftingCLM mesh ηBR2 fDir fPos g₂ gdir := by
            rw [map_add]; rfl
          rw [hm]
          exact congrFun ((faceLeftStateCLM e fDir fPos q).map_add _ _) k
        map_smul' := fun a g ↦ by
          ext gdir ⟨e, fDir, fPos, q, k⟩
          dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hm : br2LocalLiftingCLM mesh ηBR2 fDir fPos (a • g) gdir =
              a • br2LocalLiftingCLM mesh ηBR2 fDir fPos g gdir := by
            rw [map_smul]; rfl
          rw [hm]
          exact congrFun ((faceLeftStateCLM e fDir fPos q).map_smul a _) k })

/-- On a periodic Cartesian mesh, `dgsemStrongGradCLM` maps every spatially constant field to `0`.
-/
theorem dgsemStrongGradCLM_cartesian_const_eq_zero {nx ny N mGrad : ℕ} [NeZero nx] [NeZero ny]
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (g₀ : Fin mGrad → ℝ) :
    dgsemStrongGradCLM (cartesianQuadMesh2D nx ny N hhx hhy) (fun d ↦ g₀ d.2.2.2) = 0 := by
  ext dir ⟨e, i, j, c⟩
  have hL : ∀ d' isPos q,
      faceLeftState (fun d : GlobalDof (nx * ny) N mGrad ↦ g₀ d.2.2.2) e d' isPos q c = g₀ c :=
    fun d' isPos q ↦ congrFun (faceLeftState_const g₀ e d' isPos q).2 c
  have hs1 := sum_collocDiffMatrix_add_boundary_gl N i
  have hs2 := sum_collocDiffMatrix_add_boundary_gl N j
  simp only [dgsemStrongGradCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, hL, cartesianQuadMesh2D_metric, cartesianQuadMesh2D_surfElem,
    cartesianQuadMesh2D_normal, Pi.zero_apply]
  fin_cases dir
  · simp only [Fin.zero_eta, zero_ne_one, one_ne_zero, ↓reduceIte, Bool.false_eq_true,
      Matrix.cons_val_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    have h1 : (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
          (hy / 2 * g₀ c)) +
        (g₀ c * 1 * (hy / 2) * scaledLagrange (glRefNodes N) (glRefWeights N) i 1 +
         g₀ c * (-1) * (hy / 2) * scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) =
        (hy / 2 * g₀ c) *
          (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l +
            scaledLagrange (glRefNodes N) (glRefWeights N) i 1 -
            scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) := by
      rw [← Finset.sum_mul]; ring
    rw [h1, hs1, mul_zero, mul_zero]
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Bool.false_eq_true, Matrix.cons_val_one,
      Matrix.cons_val_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
    have h2 : (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
          (hx / 2 * g₀ c)) +
        (g₀ c * 1 * (hx / 2) * scaledLagrange (glRefNodes N) (glRefWeights N) j 1 +
         g₀ c * (-1) * (hx / 2) * scaledLagrange (glRefNodes N) (glRefWeights N) j (-1)) =
        (hx / 2 * g₀ c) *
          (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ +
            scaledLagrange (glRefNodes N) (glRefWeights N) j 1 -
            scaledLagrange (glRefNodes N) (glRefWeights N) j (-1)) := by
      rw [← Finset.sum_mul]; ring
    rw [h2, hs2, mul_zero, mul_zero]

/-- `br2FaceJumpCLM` vanishes identically on any spatially constant field across any conforming
mesh. -/
theorem br2FaceJumpCLM_const_eq_zero {nE N mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (faceDir : Fin 2) (faceIsPos : Bool) (g₀ : Fin mGrad → ℝ) :
    br2FaceJumpCLM mesh faceDir faceIsPos (fun d ↦ g₀ d.2.2.2) = 0 := by
  ext dir ⟨e, i, j, c⟩
  have hL : ∀ e' d' isPos q,
      faceLeftState (fun d : GlobalDof nE N mGrad ↦ g₀ d.2.2.2) e' d' isPos q c = g₀ c :=
    fun e' d' isPos q ↦ congrFun (faceLeftState_const g₀ e' d' isPos q).2 c
  have hR : ∀ d' isPos q,
      faceRightState mesh (fun d : GlobalDof nE N mGrad ↦ g₀ d.2.2.2) e d' isPos q c = g₀ c :=
    fun d' isPos q ↦
      let p := mesh.partner e d' isPos q
      hL p.1 p.2.1 p.2.2.1 p.2.2.2
  simp only [br2FaceJumpCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    hL, hR, sub_self, mul_zero, zero_mul, ite_self, Pi.zero_apply]

/-- **Constant-gradient annihilation for full BR2 lifting**: on `cartesianQuadMesh2D`, both the
global volume lifting and all local edge-stabilized BR2 traces in `br2FullLiftingCLM` vanish
identically on spatially constant fields for every stabilization parameter `ηBR2`. -/
theorem br2FullLiftingCLM_cartesian_const_eq_zero {nx ny N mGrad : ℕ} [NeZero nx] [NeZero ny]
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (ηBR2 : ℝ) (g₀ : Fin mGrad → ℝ) :
    br2FullLiftingCLM (cartesianQuadMesh2D nx ny N hhx hhy) ηBR2 (fun d ↦ g₀ d.2.2.2) = 0 := by
  let mesh := cartesianQuadMesh2D nx ny N hhx hhy
  have hstrong := dgsemStrongGradCLM_cartesian_const_eq_zero (nx := nx) (ny := ny) (N := N)
    hhx hhy g₀
  have hjump := fun fDir fPos ↦ br2FaceJumpCLM_const_eq_zero mesh fDir fPos g₀
  have hglob : br2GlobalLiftingCLM mesh (fun d ↦ g₀ d.2.2.2) = 0 := by
    rw [br2GlobalLiftingCLM_eq_strong_add_jumps]
    simp [mesh, hstrong, hjump]
  have hloc : ∀ fDir fPos, br2LocalLiftingCLM mesh ηBR2 fDir fPos (fun d ↦ g₀ d.2.2.2) = 0 := by
    intro fDir fPos
    simp [br2LocalLiftingCLM, mesh, hstrong, hjump]
  refine Prod.ext hglob ?_
  ext gdir ⟨e, fDir, fPos, q, k⟩
  change faceLeftState (br2LocalLiftingCLM mesh ηBR2 fDir fPos (fun d ↦ g₀ d.2.2.2) gdir)
    e fDir fPos q k = 0
  rw [hloc fDir fPos]
  exact congrFun (faceLeftState_const (0 : Fin mGrad → ℝ) e fDir fPos q).1 k

/-! #### General Lifted Gradient Chain Rule (`∂d/∂w = ∂η/∂σ`) -/

/-- Lift nodal conservative state `w` through `wGrad` nodewise and then apply any continuous linear
lifting operator `liftOp` (`eq:Lifting`, `applications.tex:37, 48–55`). -/
noncomputable def liftedGrad {nE N m mGrad : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] G)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (w : GlobalDof nE N m → ℝ) : G :=
  liftOp (fun idx ↦ wGrad (nodeState w idx.1 idx.2.1 idx.2.2.1) idx.2.2.2)

/-- Auxiliary lifted gradient time derivative `η(w, σ) = L_lift((∂w_grad/∂w)(w) σ)`
(`applications.tex:69, 93, 98`, `eq:Lifting_eta`). -/
noncomputable def liftedGradDeriv {nE N m mGrad : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] G)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (w σ : GlobalDof nE N m → ℝ) : G :=
  liftOp (fun idx ↦
    (fderiv ℝ wGrad (nodeState w idx.1 idx.2.1 idx.2.2.1)
      (nodeState σ idx.1 idx.2.1 idx.2.2.1)) idx.2.2.2)

/-- Continuous linear map packaging `σ ↦ liftedGradDeriv liftOp wGrad w σ`. -/
noncomputable def liftedGradDerivCLM {nE N m mGrad : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] G)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (w : GlobalDof nE N m → ℝ) : (GlobalDof nE N m → ℝ) →L[ℝ] G :=
  liftOp.comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun s idx ↦
          (fderiv ℝ wGrad (nodeState w idx.1 idx.2.1 idx.2.2.1)
            (nodeState s idx.1 idx.2.1 idx.2.2.1)) idx.2.2.2
        map_add' := fun s₁ s₂ ↦ by
          ext ⟨e, i, j, k⟩
          dsimp only [Pi.add_apply]
          have hs : nodeState (s₁ + s₂) e i j = nodeState s₁ e i j + nodeState s₂ e i j := rfl
          rw [hs, map_add]; rfl
        map_smul' := fun a s ↦ by
          ext ⟨e, i, j, k⟩
          dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hs : nodeState (a • s) e i j = a • nodeState s e i j := rfl
          rw [hs, map_smul]; rfl })

/-- Exact Fréchet derivative of `liftedGrad` under pointwise differentiability of `wGrad` at the
nodal states `nodeState w e i j`. -/
theorem hasFDerivAt_liftedGrad {nE N m mGrad : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] G)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (w : GlobalDof nE N m → ℝ)
    (hwGrad : ∀ e i j, DifferentiableAt ℝ wGrad (nodeState w e i j)) :
    HasFDerivAt (liftedGrad liftOp wGrad) (liftedGradDerivCLM liftOp wGrad w) w := by
  have h1 := hasFDerivAt_pi.mpr fun idx : GlobalDof nE N mGrad ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin mGrad ↦ ℝ) idx.2.2.2).hasFDerivAt.comp w
      ((hwGrad idx.1 idx.2.1 idx.2.2.1).hasFDerivAt.comp w
        (hasFDerivAt_nodeState w idx.1 idx.2.1 idx.2.2.1))
  refine (liftOp.hasFDerivAt.comp w h1).congr_fderiv ?_
  ext s
  dsimp only [liftedGradDerivCLM, ContinuousLinearMap.comp_apply]
  congr 1

/-- **BR2 lifting chain-rule identity**: for any continuous linear lifting operator `liftOp` (global
or full volume+edge BR2) and pointwise differentiable `wGrad`, `∂d/∂w(w) = ∂η/∂σ(w, σ)`. -/
theorem fderiv_liftedGrad_eq_fderiv_liftedGradDeriv_sigma {nE N m mGrad : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] G)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (w σ : GlobalDof nE N m → ℝ)
    (hwGrad : ∀ e i j, DifferentiableAt ℝ wGrad (nodeState w e i j)) :
    fderiv ℝ (liftedGrad liftOp wGrad) w =
      fderiv ℝ (fun s ↦ liftedGradDeriv liftOp wGrad w s) σ := by
  have hL := hasFDerivAt_liftedGrad liftOp wGrad w hwGrad
  have hR : HasFDerivAt (fun s ↦ liftedGradDeriv liftOp wGrad w s)
      (liftedGradDerivCLM liftOp wGrad w) σ :=
    (liftedGradDerivCLM liftOp wGrad w).hasFDerivAt
  rw [hL.fderiv, hR.fderiv]

end NavierStokesBR2

end Papers.arxiv_2109_04804
