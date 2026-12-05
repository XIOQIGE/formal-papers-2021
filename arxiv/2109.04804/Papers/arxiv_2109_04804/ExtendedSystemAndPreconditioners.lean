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

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2109_04804.DgsemOperators
public import Papers.arxiv_2109_04804.HbpcTimeDiscretization

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extended Nonlinear System, Block-Jacobi Preconditioners, and Schur Complement

Formalization of Section 3.2 (`MD-DGSEM.tex`, lines 92–192; Figure `fig:precond`) and
Sections 4.1–4.2 (`numres.tex`, lines 18–19 and 347–355) of Zeifang and Schuetz
(`arXiv:2109.04804v1`):

* **Extended Newton residual and Jacobian**: `extendedResidual` (using the repaired first component
  `g_h(W, σ) - b`), `extendedJacobian`, equivalence to stage residual + `σ = R₁(W)`, and exact
  DGSEM Hessian-reuse identity when substituting physical flux Hessian `D²F` for flux Jacobian `DF`.
* **Element-wise extended block-Jacobi preconditioners (`BJ^H_ext` and `BJ_ext`)**:
  block-diagonal assembly `blockDiagElem` and extraction `extractBlockDiag`, explicit preconditioner
  matrices `precondBJH` and `precondBJ` and their exact block inverses `precondBJHInv`
  (`D^H_i, E^H_i, F^H_i, G^H_i`) and `precondBJInv` (`D_i, E_i, F_i, G_i`). Proves `P * P⁻¹ = 1`,
  `P⁻¹ * P = 1`, commutativity `A_i B_i = B_i A_i` and `B_i C_i = C_i B_i`, parallel element-wise
  matrix-vector action, and a non-commuting Hessian sharpness witness.
* **Global Schur complement reduction**: `schurJacobian`, equivalence of solving
  `𝒥 (ΔW, Δσ) = (-G₁, -G₂)` and the reduced Schur system, determinant identity, and predictor
  specialization.

## Main declarations

* `Papers.arxiv_2109_04804.extendedResidual`,
  `Papers.arxiv_2109_04804.extendedResidual_eq_zero_iff`,
  `Papers.arxiv_2109_04804.hasFDerivAt_extendedResidual`,
  `Papers.arxiv_2109_04804.dgsemHessianOp`,
  `Papers.arxiv_2109_04804.fderiv_dgsemR2_w_eq_dgsemHessianOp`.
* `Papers.arxiv_2109_04804.blockDiagElem`, `Papers.arxiv_2109_04804.extractBlockDiag`,
  `Papers.arxiv_2109_04804.extractBlockDiag_blockDiagElem`,
  `Papers.arxiv_2109_04804.extendedJacobian`, `Papers.arxiv_2109_04804.schurJacobian`,
  `Papers.arxiv_2109_04804.schurComplement_extendedJacobian_eq`,
  `Papers.arxiv_2109_04804.extendedJacobian_mulVec_iff_schur`,
  `Papers.arxiv_2109_04804.det_extendedJacobian_eq_det_schur`,
  `Papers.arxiv_2109_04804.predictor_extendedJacobian_and_schur`.
* `Papers.arxiv_2109_04804.bjhBlockA`, `Papers.arxiv_2109_04804.bjBlockB`,
  `Papers.arxiv_2109_04804.bjBlockC`, `Papers.arxiv_2109_04804.bjhSchur`,
  `Papers.arxiv_2109_04804.precondBJH`, `Papers.arxiv_2109_04804.precondBJHInv`,
  `Papers.arxiv_2109_04804.precondBJH_mul_inv`, `Papers.arxiv_2109_04804.precondBJH_inv_eq`.
* `Papers.arxiv_2109_04804.bjBlockA`, `Papers.arxiv_2109_04804.bjSchur`,
  `Papers.arxiv_2109_04804.bjBlock_comm`, `Papers.arxiv_2109_04804.precondBJ`,
  `Papers.arxiv_2109_04804.precondBJInv`,
  `Papers.arxiv_2109_04804.precondBJInv_eq_precondBJHInv_zero`,
  `Papers.arxiv_2109_04804.precondBJ_mul_inv`,
  `Papers.arxiv_2109_04804.precondBJInv_mulVec_apply`,
  `Papers.arxiv_2109_04804.witness_bjh_noncommuting_hessian`.

## Source correspondence

* `MD-DGSEM.tex` (Section 3.2, `arXiv:2109.04804v1`):
  - `\label{eq:Newton}`, `\label{eq:nonlinear_eqsys}` (`MD-DGSEM.tex:94–113`):
    `extendedResidual`, `extendedResidual_eq_zero_iff`, `hasFDerivAt_extendedResidual`,
    `extendedJacobian`.
  - Practical Hessian reuse (`MD-DGSEM.tex:121–123`): `dgsemHessianOp`,
    `fderiv_dgsemR2_w_eq_dgsemHessianOp`.
  - `\label{fig:precond}` and `BJ^H_ext` / `BJ_ext` preconditioners (`MD-DGSEM.tex:129–177`):
    `precondBJH`, `precondBJHInv`, `precondBJH_mul_inv`, `bjBlock_comm`, `precondBJ`,
    `precondBJInv`, `precondBJInv_eq_precondBJHInv_zero`, `precondBJ_mul_inv`,
    `witness_bjh_noncommuting_hessian`.
  - `\label{eq:nonlinear_eqsys_Schur}` (`MD-DGSEM.tex:179–191`): `schurJacobian`,
    `schurComplement_extendedJacobian_eq`, `extendedJacobian_mulVec_iff_schur`,
    `det_extendedJacobian_eq_det_schur`.
* `numres.tex` (`arXiv:2109.04804v1`):
  - Predictor linear system (`numres.tex:18–19`): `predictor_extendedJacobian_and_schur`.
  - Parallel preconditioner action (`numres.tex:347–355`): `precondBJInv_mulVec_apply`.

## Formalization Notes

* `MD-DGSEM.tex:96`: writes `\mathbfcal{G}_1(\boldsymbol{X}) := W - b - g(W)` instead of
  `g(W) - b`, cancelling `W`; `extendedResidual` uses the consistent formula matching
  `\label{eq:nonlinear_eqsys}`, and the literal cancellation is formalized in
  `erratum_literal_extendedG1_cancels_w` (`Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2109_04804

open scoped BigOperators
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

/-! ### Extended Residual, Newton Jacobian, and DGSEM Hessian Reuse -/

section ExtendedResidual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Repaired extended Newton residual `G(W, σ) = (W - α₁ Δt R₁(W) + (α₂ Δt² / 2) R₂(W, σ) - b,
σ - R₁(W))`. -/
noncomputable def extendedResidual (α₁ α₂ dt : ℝ) (R₁ : E → E) (R₂ : E → E → E)
    (b w σ : E) : E × E :=
  ((w - (α₁ * dt) • R₁ w + (α₂ * dt ^ 2 / 2) • R₂ w σ) - b, σ - R₁ w)

@[simp]
lemma extendedResidual_apply (α₁ α₂ dt : ℝ) (R₁ : E → E) (R₂ : E → E → E) (b w σ : E) :
    extendedResidual α₁ α₂ dt R₁ R₂ b w σ =
      ((w - (α₁ * dt) • R₁ w + (α₂ * dt ^ 2 / 2) • R₂ w σ) - b, σ - R₁ w) := rfl

/-- Vanishing of `extendedResidual` is equivalent to `σ = R₁ w` together with vanishing of the
unextended `newtonStageResidual`. -/
theorem extendedResidual_eq_zero_iff (α₁ α₂ dt : ℝ) (R₁ : E → E) (R₂ : E → E → E)
    (b w σ : E) :
    extendedResidual α₁ α₂ dt R₁ R₂ b w σ = 0 ↔
      σ = R₁ w ∧ newtonStageResidual α₁ α₂ dt R₁ (fun u ↦ R₂ u (R₁ u)) b w = 0 := by
  simp only [extendedResidual_apply, Prod.mk_eq_zero, sub_eq_zero, newtonStageResidual_apply]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h1⟩
    exact ⟨h1, rfl⟩

/-- Exact Fréchet derivative of `extendedResidual` matching the block linear system
`eq:nonlinear_eqsys` (`MD-DGSEM.tex:110`). -/
theorem hasFDerivAt_extendedResidual (α₁ α₂ dt : ℝ) (R₁ : E → E) (R₂ : E → E → E)
    (b w σ : E) {J₁ H J₂σ : E →L[ℝ] E}
    (hR₁ : HasFDerivAt R₁ J₁ w)
    (hR₂ : HasFDerivAt (Function.uncurry R₂) (H.coprod J₂σ) (w, σ)) :
    HasFDerivAt (fun x : E × E ↦ extendedResidual α₁ α₂ dt R₁ R₂ b x.1 x.2)
      ((ContinuousLinearMap.fst ℝ E E - (α₁ * dt) • J₁.comp (ContinuousLinearMap.fst ℝ E E) +
          (α₂ * dt ^ 2 / 2) • (H.comp (ContinuousLinearMap.fst ℝ E E) +
            J₂σ.comp (ContinuousLinearMap.snd ℝ E E))).prod
        (ContinuousLinearMap.snd ℝ E E - J₁.comp (ContinuousLinearMap.fst ℝ E E)))
      (w, σ) := by
  have h1 : HasFDerivAt (fun x : E × E ↦ R₁ x.1) (J₁.comp (ContinuousLinearMap.fst ℝ E E))
      (w, σ) :=
    hR₁.comp (w, σ) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : E × E ↦ R₂ x.1 x.2)
      (H.comp (ContinuousLinearMap.fst ℝ E E) + J₂σ.comp (ContinuousLinearMap.snd ℝ E E))
      (w, σ) := by
    have hp : (H.coprod J₂σ).comp (ContinuousLinearMap.id ℝ (E × E)) =
        H.comp (ContinuousLinearMap.fst ℝ E E) + J₂σ.comp (ContinuousLinearMap.snd ℝ E E) := by
      ext v <;> simp
    rw [← hp]
    exact hR₂.comp (w, σ) (hasFDerivAt_id (w, σ))
  have g1 := ((hasFDerivAt_fst.sub (h1.const_smul (α₁ * dt))).add
    (h2.const_smul (α₂ * dt ^ 2 / 2))).sub_const b
  have g2 := hasFDerivAt_snd.sub h1
  exact g1.prodMk g2

end ExtendedResidual

section HessianReuse

/-- Hessian-only directional DGSEM operator obtained by replacing physical flux Jacobians in
`dgsemLinearizedOp` with physical flux Hessians `D²F(w)(δw, σ)` and dropping the linear
Lax–Friedrichs dissipation jump `lam` (whose `w`-derivative vanishes) (`MD-DGSEM.tex:122`). -/
noncomputable def dgsemHessianOp {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (H : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] (Fin 2 → Fin m → ℝ))
    (w σ δw : GlobalDof nE N m → ℝ) (dof : GlobalDof nE N m) : ℝ :=
  let e := dof.1
  let i := dof.2.1
  let j := dof.2.2.1
  let c := dof.2.2.2
  let ξ := glRefNodes N
  let ω := glRefWeights N
  let Dhat := collocDiffMatrix ξ ω
  let cFlux := fun l' j' ↦ ∑ d : Fin 2, mesh.metric e 0 l' j' d *
    H (nodeState w e l' j') (nodeState δw e l' j') (nodeState σ e l' j') d c
  let vol1 := ∑ l : Fin (N + 1), Dhat i l * cFlux l j
  let fFlux := fun isPos ↦
    let wL := faceLeftState w e 0 isPos j
    let wR := faceRightState mesh w e 0 isPos j
    let σL := faceLeftState σ e 0 isPos j
    let σR := faceRightState mesh σ e 0 isPos j
    let δwL := faceLeftState δw e 0 isPos j
    let δwR := faceRightState mesh δw e 0 isPos j
    let n := mesh.normal e 0 isPos j
    (1 / 2 : ℝ) * ∑ d : Fin 2, (H wL δwL σL d c + H wR δwR σR d c) * n d
  let surfPos1 := fFlux true * mesh.surfElem e 0 true j * scaledLagrange ξ ω i 1
  let surfNeg1 := fFlux false * mesh.surfElem e 0 false j * scaledLagrange ξ ω i (-1)
  let cFlux2 := fun i' μ' ↦ ∑ d : Fin 2, mesh.metric e 1 i' μ' d *
    H (nodeState w e i' μ') (nodeState δw e i' μ') (nodeState σ e i' μ') d c
  let vol2 := ∑ μ : Fin (N + 1), Dhat j μ * cFlux2 i μ
  let fFlux2 := fun isPos ↦
    let wL := faceLeftState w e 1 isPos i
    let wR := faceRightState mesh w e 1 isPos i
    let σL := faceLeftState σ e 1 isPos i
    let σR := faceRightState mesh σ e 1 isPos i
    let δwL := faceLeftState δw e 1 isPos i
    let δwR := faceRightState mesh δw e 1 isPos i
    let n := mesh.normal e 1 isPos i
    (1 / 2 : ℝ) * ∑ d : Fin 2, (H wL δwL σL d c + H wR δwR σR d c) * n d
  let surfPos2 := fFlux2 true * mesh.surfElem e 1 true i * scaledLagrange ξ ω j 1
  let surfNeg2 := fFlux2 false * mesh.surfElem e 1 false i * scaledLagrange ξ ω j (-1)
  (-(mesh.jGeo e i j)⁻¹) * (vol1 + (surfPos1 + surfNeg1) + vol2 + (surfPos2 + surfNeg2))

/-- **DGSEM Hessian reuse identity (`MD-DGSEM.tex`, line 122)**:
whenever the physical flux `F` is pointwise `C^2` at every volume node `nodeState w e i j` and
face trace `faceLeftState w e dir isPos q` (covering `faceRightState` via `mesh.partner`),
`∂R^(2)_h/∂W (W, σ) δW` equals `dgsemHessianOp` evaluated at the physical flux second derivative
`fderiv ℝ (fderiv ℝ F)`. -/
theorem fderiv_dgsemR2_w_eq_dgsemHessianOp {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ δw : GlobalDof nE N m → ℝ)
    (hF_vol : ∀ e i j, ContDiffAt ℝ 2 F (nodeState w e i j))
    (hF_face : ∀ e dir isPos q, ContDiffAt ℝ 2 F (faceLeftState w e dir isPos q)) :
    fderiv ℝ (fun u ↦ dgsemR2 mesh F lam u σ) w δw =
      dgsemHessianOp mesh (fderiv ℝ (fderiv ℝ F)) w σ δw := by
  let H := fderiv ℝ (fderiv ℝ F)
  have happly : ∀ (g : (GlobalDof nE N m → ℝ) → Fin m → ℝ)
      (Lg : (GlobalDof nE N m → ℝ) →L[ℝ] Fin m → ℝ) (v : Fin m → ℝ),
      DifferentiableAt ℝ (fderiv ℝ F) (g w) →
      HasFDerivAt g Lg w →
      HasFDerivAt (fun u ↦ fderiv ℝ F (g u) v)
        (((ContinuousLinearMap.apply ℝ (Fin 2 → Fin m → ℝ) v).comp
          (H (g w))).comp Lg) w :=
    fun g Lg v hDF_g hg ↦
      ((ContinuousLinearMap.apply ℝ (Fin 2 → Fin m → ℝ) v).hasFDerivAt).comp w
        (hDF_g.hasFDerivAt.comp w hg)
  let proj (d : Fin 2) (c : Fin m) : (Fin 2 → Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin m → ℝ) d)
  have hpi : ∀ dof : GlobalDof nE N m,
      ∃ L : (GlobalDof nE N m → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun u ↦ dgsemR2 mesh F lam u σ dof) L w ∧
          L δw = dgsemHessianOp mesh H w σ δw dof := by
    intro ⟨e, i, j, c⟩
    let ξ := glRefNodes N
    let ω := glRefWeights N
    let Dhat := collocDiffMatrix ξ ω
    have hcf : ∀ (dir : Fin 2) (ii jj : Fin (N + 1)),
        ∃ Lc : (GlobalDof nE N m → ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun u ↦ contraLinearizedFlux mesh (fderiv ℝ F) u σ e dir ii jj c) Lc w ∧
            Lc δw = ∑ d : Fin 2, mesh.metric e dir ii jj d *
              H (nodeState w e ii jj) (nodeState δw e ii jj) (nodeState σ e ii jj) d c := by
      intro dir ii jj
      have hg := hasFDerivAt_nodeState w e ii jj
      have hDF_vol : DifferentiableAt ℝ (fderiv ℝ F) (nodeState w e ii jj) :=
        ((hF_vol e ii jj).fderiv_right (by norm_num)).differentiableAt one_ne_zero
      have hfd := happly (fun u ↦ nodeState u e ii jj) _ (nodeState σ e ii jj) hDF_vol hg
      refine ⟨_, HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun d _ ↦
        ((proj d c).hasFDerivAt.comp w hfd).const_mul (mesh.metric e dir ii jj d), ?_⟩
      simp [proj, H, nodeStateCLM_apply]
    choose Lcf hcf_deriv hcf_val using hcf
    have hlf : ∀ (dir : Fin 2) (isPos : Bool) (q : Fin (N + 1)),
        ∃ Lf : (GlobalDof nE N m → ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun u ↦ dgsemLinearizedFlux (fderiv ℝ F) lam
            (faceLeftState u e dir isPos q) (faceRightState mesh u e dir isPos q)
            (faceLeftState σ e dir isPos q) (faceRightState mesh σ e dir isPos q)
            (mesh.normal e dir isPos q) c) Lf w ∧
            Lf δw = (1 / 2 : ℝ) * ∑ d : Fin 2,
              (H (faceLeftState w e dir isPos q) (faceLeftState δw e dir isPos q)
                  (faceLeftState σ e dir isPos q) d c +
               H (faceRightState mesh w e dir isPos q) (faceRightState mesh δw e dir isPos q)
                  (faceRightState mesh σ e dir isPos q) d c) * mesh.normal e dir isPos q d := by
      intro dir isPos q
      have hDF_L : DifferentiableAt ℝ (fderiv ℝ F) (faceLeftState w e dir isPos q) :=
        ((hF_face e dir isPos q).fderiv_right (by norm_num)).differentiableAt one_ne_zero
      let p := mesh.partner e dir isPos q
      have hDF_R : DifferentiableAt ℝ (fderiv ℝ F) (faceRightState mesh w e dir isPos q) :=
        ((hF_face p.1 p.2.1 p.2.2.1 p.2.2.2).fderiv_right (by norm_num)).differentiableAt
          one_ne_zero
      have hL := happly (fun u ↦ faceLeftState u e dir isPos q)
        (faceLeftStateCLM e dir isPos q) (faceLeftState σ e dir isPos q)
        hDF_L (hasFDerivAt_faceLeftState e dir isPos q w)
      have hR := happly (fun u ↦ faceRightState mesh u e dir isPos q)
        (faceRightStateCLM mesh e dir isPos q) (faceRightState mesh σ e dir isPos q)
        hDF_R (hasFDerivAt_faceRightState mesh e dir isPos q w)
      have havg := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun d _ ↦
        (((proj d c).hasFDerivAt.comp w hL).fun_add
          ((proj d c).hasFDerivAt.comp w hR)).mul_const
            (mesh.normal e dir isPos q d)).const_mul (1 / 2 : ℝ)
      have hconst := havg.add_const
        (Matrix.mulVec (lam (mesh.normal e dir isPos q))
          (faceLeftState σ e dir isPos q - faceRightState mesh σ e dir isPos q) c)
      refine ⟨_, hconst, ?_⟩
      simp [proj, H, faceLeftStateCLM_apply, faceRightStateCLM_apply]
      ring
    choose Llf hlf_deriv hlf_val using hlf
    have hv1 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (N + 1)))) fun l _ ↦
      (hcf_deriv 0 l j).const_mul (Dhat i l)
    have hv2 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (N + 1)))) fun μ _ ↦
      (hcf_deriv 1 i μ).const_mul (Dhat j μ)
    have hsP1 := ((hlf_deriv 0 true j).mul_const (mesh.surfElem e 0 true j)).mul_const
      (scaledLagrange ξ ω i 1)
    have hsN1 := ((hlf_deriv 0 false j).mul_const (mesh.surfElem e 0 false j)).mul_const
      (scaledLagrange ξ ω i (-1))
    have hsP2 := ((hlf_deriv 1 true i).mul_const (mesh.surfElem e 1 true i)).mul_const
      (scaledLagrange ξ ω j 1)
    have hsN2 := ((hlf_deriv 1 false i).mul_const (mesh.surfElem e 1 false i)).mul_const
      (scaledLagrange ξ ω j (-1))
    have htot := (((hv1.fun_add (hsP1.fun_add hsN1)).fun_add hv2).fun_add
      (hsP2.fun_add hsN2)).const_mul (-(mesh.jGeo e i j)⁻¹)
    refine ⟨_, htot, ?_⟩
    simp only [smul_apply, add_apply, sum_apply, smul_eq_mul, hcf_val, hlf_val, dgsemHessianOp, H,
      ξ, ω, Dhat]
    ring
  choose L hL_deriv hL_val using hpi
  have hcomp : HasFDerivAt (fun u ↦ dgsemR2 mesh F lam u σ)
      (ContinuousLinearMap.pi L) w :=
    hasFDerivAt_pi.mpr hL_deriv
  rw [hcomp.fderiv]
  ext dof
  simp only [ContinuousLinearMap.pi_apply]
  exact hL_val dof

end HessianReuse

/-! ### Element-wise Block-Diagonal Matrices and Preconditioners (`fig:precond`) -/

section BlockDiagonal

/-- Embed an element-indexed family `A : ι → Matrix κ κ R` as a block-diagonal matrix on `ι × κ`.
-/
def blockDiagElem {ι κ R : Type*} [DecidableEq ι] [Zero R] (A : ι → Matrix κ κ R) :
    Matrix (ι × κ) (ι × κ) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then A p.1 p.2 q.2 else 0

@[simp]
theorem blockDiagElem_apply {ι κ R : Type*} [DecidableEq ι] [Zero R]
    (A : ι → Matrix κ κ R) (i j : ι) (a b : κ) :
    blockDiagElem A (i, a) (j, b) = if i = j then A i a b else 0 := rfl

/-- Extract the `i`-th element-internal diagonal block of a matrix on `ι × κ`. -/
def extractBlockDiag {ι κ R : Type*} (M : Matrix (ι × κ) (ι × κ) R) (i : ι) : Matrix κ κ R :=
  Matrix.of fun a b ↦ M (i, a) (i, b)

@[simp]
theorem extractBlockDiag_blockDiagElem {ι κ R : Type*} [DecidableEq ι] [Zero R]
    (A : ι → Matrix κ κ R) (i : ι) :
    extractBlockDiag (blockDiagElem A) i = A i := by
  ext a b
  simp [extractBlockDiag]

@[simp]
theorem blockDiagElem_one {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R] [One R] :
    blockDiagElem (fun _ : ι ↦ (1 : Matrix κ κ R)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

@[simp]
theorem blockDiagElem_zero {ι κ R : Type*} [DecidableEq ι] [Zero R] :
    blockDiagElem (fun _ : ι ↦ (0 : Matrix κ κ R)) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp

/-- Element-wise addition of block-diagonal matrices. -/
theorem blockDiagElem_add {ι κ R : Type*} [DecidableEq ι] [AddZeroClass R]
    (A B : ι → Matrix κ κ R) :
    blockDiagElem A + blockDiagElem B = blockDiagElem (fun i ↦ A i + B i) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]

/-- Element-wise subtraction of block-diagonal matrices. -/
theorem blockDiagElem_sub {ι κ R : Type*} [DecidableEq ι] [AddGroup R]
    (A B : ι → Matrix κ κ R) :
    blockDiagElem A - blockDiagElem B = blockDiagElem (fun i ↦ A i - B i) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]

/-- Element-wise negation of block-diagonal matrices. -/
theorem blockDiagElem_neg {ι κ R : Type*} [DecidableEq ι] [AddGroup R]
    (A : ι → Matrix κ κ R) :
    -blockDiagElem A = blockDiagElem (fun i ↦ -A i) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]

/-- Element-wise scalar multiplication of block-diagonal matrices. -/
theorem blockDiagElem_smul {ι κ S R : Type*} [DecidableEq ι] [Zero R] [SMulZeroClass S R]
    (c : S) (A : ι → Matrix κ κ R) :
    c • blockDiagElem A = blockDiagElem (fun i ↦ c • A i) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]

/-- Element-wise matrix multiplication of block-diagonal matrices. -/
theorem blockDiagElem_mul {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NonUnitalNonAssocSemiring R] (A B : ι → Matrix κ κ R) :
    blockDiagElem A * blockDiagElem B = blockDiagElem (fun i ↦ A i * B i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, blockDiagElem_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hij]
    · simp [hik]

/-- Element-wise independent action of `blockDiagElem A` (`numres.tex:347–355`). -/
theorem blockDiagElem_mulVec {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NonUnitalNonAssocSemiring R] (A : ι → Matrix κ κ R)
    (x : ι × κ → R) (i : ι) (a : κ) :
    Matrix.mulVec (blockDiagElem A) x (i, a) = Matrix.mulVec (A i) (fun b ↦ x (i, b)) a := by
  simp only [Matrix.mulVec, dotProduct, blockDiagElem_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

end BlockDiagonal

section ExtendedAndPreconditioners

variable {nE : ℕ} {κ m : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]

/-- Extended block Jacobian matrix `𝒥` (`MD-DGSEM.tex`, `eq:nonlinear_eqsys`):
`[[I - α₁ Δt J₁ + (α₂ Δt² / 2) H, (α₂ Δt² / 2) J₁], [-J₁, I]]`. -/
noncomputable def extendedJacobian (α₁ α₂ dt : ℝ) (J₁ H : Matrix m m ℝ) :
    Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  Matrix.fromBlocks
    (1 - (α₁ * dt) • J₁ + (α₂ * dt ^ 2 / 2) • H) ((α₂ * dt ^ 2 / 2) • J₁)
    (-J₁) 1

/-- Global Schur complement system matrix `𝒥_Schur` (`MD-DGSEM.tex`, `eq:nonlinear_eqsys_Schur`):
`I - α₁ Δt J₁ + (α₂ Δt² / 2) H + (α₂ Δt² / 2) J₁²`. -/
noncomputable def schurJacobian (α₁ α₂ dt : ℝ) (J₁ H : Matrix m m ℝ) : Matrix m m ℝ :=
  1 - (α₁ * dt) • J₁ + (α₂ * dt ^ 2 / 2) • H + (α₂ * dt ^ 2 / 2) • (J₁ * J₁)

/-- Exact identity of the Schur complement `A - B * I⁻¹ * C` of `extendedJacobian` with
`schurJacobian` (`eq:nonlinear_eqsys_Schur`). -/
theorem schurComplement_extendedJacobian_eq (α₁ α₂ dt : ℝ) (J₁ H : Matrix m m ℝ) :
    (1 - (α₁ * dt) • J₁ + (α₂ * dt ^ 2 / 2) • H) -
        ((α₂ * dt ^ 2 / 2) • J₁) * (1 : Matrix m m ℝ)⁻¹ * (-J₁) =
      schurJacobian α₁ α₂ dt J₁ H := by
  have h1 : (1 : Matrix m m ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rw [h1, Matrix.mul_one]
  simp only [Matrix.smul_mul, Matrix.mul_neg, sub_neg_eq_add, schurJacobian]

/-- **Schur complement linear-system equivalence (`MD-DGSEM.tex:182–190`)**:
solving `𝒥 (Δw, Δσ) = (-g₁, -g₂)` is equivalent to solving the half-sized Schur system
`𝒥_Schur Δw = -g₁ + (α₂ Δt² / 2) J₁ g₂` and back-substituting `Δσ = -g₂ + J₁ Δw`. -/
theorem extendedJacobian_mulVec_iff_schur (α₁ α₂ dt : ℝ) (J₁ H : Matrix m m ℝ)
    (Δw Δσ g₁ g₂ : m → ℝ) :
    Matrix.mulVec (extendedJacobian α₁ α₂ dt J₁ H) (Sum.elim Δw Δσ) = Sum.elim (-g₁) (-g₂) ↔
      Matrix.mulVec (schurJacobian α₁ α₂ dt J₁ H) Δw =
          -g₁ + (α₂ * dt ^ 2 / 2) • Matrix.mulVec J₁ g₂ ∧
        Δσ = -g₂ + Matrix.mulVec J₁ Δw := by
  have helim : ∀ u₁ u₂ v₁ v₂ : m → ℝ,
      Sum.elim u₁ u₂ = Sum.elim v₁ v₂ ↔ u₁ = v₁ ∧ u₂ = v₂ := fun u₁ u₂ v₁ v₂ ↦ by
    constructor
    · intro h
      exact ⟨funext fun x ↦ congrFun h (Sum.inl x), funext fun x ↦ congrFun h (Sum.inr x)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [extendedJacobian, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, helim]
  constructor
  · rintro ⟨h1, h2⟩
    have hσ : Δσ = -g₂ + Matrix.mulVec J₁ Δw := by
      rw [Matrix.neg_mulVec, Matrix.one_mulVec] at h2
      calc Δσ = (-Matrix.mulVec J₁ Δw + Δσ) + Matrix.mulVec J₁ Δw := by abel
        _ = -g₂ + Matrix.mulVec J₁ Δw := by rw [h2]
    refine ⟨?_, hσ⟩
    rw [schurJacobian, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have h1' : Matrix.mulVec (1 - (α₁ * dt) • J₁ + (α₂ * dt ^ 2 / 2) • H) Δw +
        (α₂ * dt ^ 2 / 2) • (-Matrix.mulVec J₁ g₂ + Matrix.mulVec J₁ (Matrix.mulVec J₁ Δw)) =
        -g₁ := by
      simpa [hσ, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.smul_mulVec] using h1
    rw [← h1', smul_add, smul_neg]
    abel
  · rintro ⟨hw, hσ⟩
    refine ⟨?_, ?_⟩
    · rw [hσ, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, smul_add, smul_neg]
      rw [schurJacobian, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hw
      have hsum : Matrix.mulVec (1 - (α₁ * dt) • J₁ + (α₂ * dt ^ 2 / 2) • H) Δw +
          ((α₂ * dt ^ 2 / 2) • Matrix.mulVec J₁ (Matrix.mulVec J₁ Δw) -
            (α₂ * dt ^ 2 / 2) • Matrix.mulVec J₁ g₂) = -g₁ := by
        calc Matrix.mulVec (1 - (α₁ * dt) • J₁ + (α₂ * dt ^ 2 / 2) • H) Δw +
              ((α₂ * dt ^ 2 / 2) • Matrix.mulVec J₁ (Matrix.mulVec J₁ Δw) -
                (α₂ * dt ^ 2 / 2) • Matrix.mulVec J₁ g₂)
            = (Matrix.mulVec (1 - (α₁ * dt) • J₁ + (α₂ * dt ^ 2 / 2) • H) Δw +
                (α₂ * dt ^ 2 / 2) • Matrix.mulVec J₁ (Matrix.mulVec J₁ Δw)) -
                (α₂ * dt ^ 2 / 2) • Matrix.mulVec J₁ g₂ := by abel
          _ = (-g₁ + (α₂ * dt ^ 2 / 2) • Matrix.mulVec J₁ g₂) -
                (α₂ * dt ^ 2 / 2) • Matrix.mulVec J₁ g₂ := by rw [hw]
          _ = -g₁ := by abel
      rw [← hsum]
      abel
    · rw [Matrix.neg_mulVec, Matrix.one_mulVec, hσ]
      abel

/-- Determinant identity `det 𝒥 = det 𝒥_Schur` and unit equivalence `IsUnit 𝒥 ↔ IsUnit 𝒥_Schur`.
-/
theorem det_extendedJacobian_eq_det_schur (α₁ α₂ dt : ℝ) (J₁ H : Matrix m m ℝ) :
    (extendedJacobian α₁ α₂ dt J₁ H).det = (schurJacobian α₁ α₂ dt J₁ H).det ∧
      (IsUnit (extendedJacobian α₁ α₂ dt J₁ H) ↔ IsUnit (schurJacobian α₁ α₂ dt J₁ H)) := by
  let _ : Invertible (1 : Matrix m m ℝ) := invertibleOne
  have h1 : (1 : Matrix m m ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hS : (1 - (α₁ * dt) • J₁ + (α₂ * dt ^ 2 / 2) • H) -
      ((α₂ * dt ^ 2 / 2) • J₁) * ⅟(1 : Matrix m m ℝ) * (-J₁) =
      schurJacobian α₁ α₂ dt J₁ H := by
    have h := schurComplement_extendedJacobian_eq α₁ α₂ dt J₁ H
    rwa [h1, ← invOf_one] at h
  refine ⟨?_, ?_⟩
  · rw [extendedJacobian, Matrix.det_fromBlocks₂₂, Matrix.det_one, one_mul, hS]
  · rw [extendedJacobian, Matrix.isUnit_fromBlocks_iff_of_invertible₂₂, hS]

/-- Linear advection predictor Jacobian & Schur specialization (`numres.tex`, lines 18–19:
`α₁ = 1/2`, `α₂ = 1/6`, `H = 0`). -/
theorem predictor_extendedJacobian_and_schur (dt : ℝ) (J₁ : Matrix m m ℝ) :
    extendedJacobian (1 / 2) (1 / 6) dt J₁ 0 =
      Matrix.fromBlocks (1 - (dt / 2) • J₁) ((dt ^ 2 / 12) • J₁) (-J₁) 1 ∧
      schurJacobian (1 / 2) (1 / 6) dt J₁ 0 =
        1 - (dt / 2) • J₁ + (dt ^ 2 / 12) • (J₁ * J₁) := by
  have h1 : (1 / 2 : ℝ) * dt = dt / 2 := by ring
  have h2 : (1 / 6 : ℝ) * dt ^ 2 / 2 = dt ^ 2 / 12 := by ring
  rw [extendedJacobian, schurJacobian, h1, h2]
  simp

/-! #### `BJ^H_ext` Preconditioner (with element-wise Hessian, `MD-DGSEM.tex:137–156`) -/

section BJH

/-- Element-wise upper-left block `A^H_i = I - α₁ Δt J₁,i + (α₂ Δt² / 2) H_i` (`MD-DGSEM.tex:139`).
-/
noncomputable def bjhBlockA (α₁ α₂ dt : ℝ) (J₁i Hi : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  1 - (α₁ * dt) • J₁i + (α₂ * dt ^ 2 / 2) • Hi

/-- Element-wise upper-right block `B_i = (α₂ Δt² / 2) J₁,i` (`MD-DGSEM.tex:140`). -/
noncomputable def bjBlockB (α₂ dt : ℝ) (J₁i : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (α₂ * dt ^ 2 / 2) • J₁i

/-- Element-wise lower-left block `C_i = -J₁,i` (`MD-DGSEM.tex:141`). -/
def bjBlockC (J₁i : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  -J₁i

/-- Local Schur complement `S^H_i = A^H_i - B_i C_i`. -/
noncomputable def bjhSchur (α₁ α₂ dt : ℝ) (J₁i Hi : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  bjhBlockA α₁ α₂ dt J₁i Hi - bjBlockB α₂ dt J₁i * bjBlockC J₁i

/-- Expanded polynomial form of `bjhSchur`. -/
theorem bjhSchur_eq (α₁ α₂ dt : ℝ) (J₁i Hi : Matrix κ κ ℝ) :
    bjhSchur α₁ α₂ dt J₁i Hi =
      1 - (α₁ * dt) • J₁i + (α₂ * dt ^ 2 / 2) • Hi + (α₂ * dt ^ 2 / 2) • (J₁i * J₁i) := by
  simp only [bjhSchur, bjhBlockA, bjBlockB, bjBlockC, Matrix.smul_mul, Matrix.mul_neg,
    sub_neg_eq_add]

/-- Extended block-Jacobi preconditioner `P` for `BJ^H_ext` (`fig:precond` left). -/
noncomputable def precondBJH (α₁ α₂ dt : ℝ) (J₁ H : Fin nE → Matrix κ κ ℝ) :
    Matrix ((Fin nE × κ) ⊕ (Fin nE × κ)) ((Fin nE × κ) ⊕ (Fin nE × κ)) ℝ :=
  Matrix.fromBlocks
    (blockDiagElem fun i ↦ bjhBlockA α₁ α₂ dt (J₁ i) (H i))
    (blockDiagElem fun i ↦ bjBlockB α₂ dt (J₁ i))
    (blockDiagElem fun i ↦ bjBlockC (J₁ i))
    1

/-- Explicit block inverse `P⁻¹` of `BJ^H_ext` (`MD-DGSEM.tex:146–149`, `fig:precond` right):
`D^H_i = S_i⁻¹`, `E^H_i = -S_i⁻¹ B_i`, `F^H_i = -C_i S_i⁻¹`, `G^H_i = I + C_i S_i⁻¹ B_i`. -/
noncomputable def precondBJHInv (α₁ α₂ dt : ℝ) (J₁ H : Fin nE → Matrix κ κ ℝ) :
    Matrix ((Fin nE × κ) ⊕ (Fin nE × κ)) ((Fin nE × κ) ⊕ (Fin nE × κ)) ℝ :=
  let S := fun i ↦ bjhSchur α₁ α₂ dt (J₁ i) (H i)
  Matrix.fromBlocks
    (blockDiagElem fun i ↦ (S i)⁻¹)
    (blockDiagElem fun i ↦ -(S i)⁻¹ * bjBlockB α₂ dt (J₁ i))
    (blockDiagElem fun i ↦ -bjBlockC (J₁ i) * (S i)⁻¹)
    (blockDiagElem fun i ↦ 1 + bjBlockC (J₁ i) * (S i)⁻¹ * bjBlockB α₂ dt (J₁ i))

/-- **Exact inverse theorem for `BJ^H_ext` (`MD-DGSEM.tex:145–155`)**:
assuming each local element Schur block `S^H_i` is invertible, `precondBJH * precondBJHInv = 1`
and `precondBJHInv * precondBJH = 1`, hence `precondBJH⁻¹ = precondBJHInv`. -/
theorem precondBJH_mul_inv (α₁ α₂ dt : ℝ) (J₁ H : Fin nE → Matrix κ κ ℝ)
    (hS : ∀ i : Fin nE, IsUnit (bjhSchur α₁ α₂ dt (J₁ i) (H i))) :
    precondBJH α₁ α₂ dt J₁ H * precondBJHInv α₁ α₂ dt J₁ H = 1 ∧
      precondBJHInv α₁ α₂ dt J₁ H * precondBJH α₁ α₂ dt J₁ H = 1 := by
  have hmulR : ∀ i, bjhSchur α₁ α₂ dt (J₁ i) (H i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ = 1 :=
    fun i ↦ Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hS i))
  have hmulL : ∀ i, (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjhSchur α₁ α₂ dt (J₁ i) (H i) = 1 :=
    fun i ↦ Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hS i))
  refine ⟨?_, ?_⟩
  · simp only [precondBJH, precondBJHInv, Matrix.fromBlocks_multiply, blockDiagElem_mul,
      Matrix.one_mul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    have h11 : blockDiagElem (fun i ↦ bjhBlockA α₁ α₂ dt (J₁ i) (H i) *
          (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹) +
        blockDiagElem (fun i ↦ bjBlockB α₂ dt (J₁ i) *
          (-bjBlockC (J₁ i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹)) = 1 := by
      rw [blockDiagElem_add, ← blockDiagElem_one]
      congr 1; funext i
      calc bjhBlockA α₁ α₂ dt (J₁ i) (H i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ +
            bjBlockB α₂ dt (J₁ i) * (-bjBlockC (J₁ i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹)
          = (bjhBlockA α₁ α₂ dt (J₁ i) (H i) - bjBlockB α₂ dt (J₁ i) * bjBlockC (J₁ i)) *
              (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ := by
            rw [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
        _ = 1 := by rw [← bjhSchur, hmulR i]
    have h12 : blockDiagElem (fun i ↦ bjhBlockA α₁ α₂ dt (J₁ i) (H i) *
          (-(bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i))) +
        blockDiagElem (fun i ↦ bjBlockB α₂ dt (J₁ i) *
          (1 + bjBlockC (J₁ i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i))) =
        0 := by
      rw [blockDiagElem_add, ← blockDiagElem_zero]
      congr 1; funext i
      calc bjhBlockA α₁ α₂ dt (J₁ i) (H i) *
              (-(bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i)) +
            bjBlockB α₂ dt (J₁ i) *
              (1 + bjBlockC (J₁ i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i))
          = bjBlockB α₂ dt (J₁ i) -
              (bjhBlockA α₁ α₂ dt (J₁ i) (H i) - bjBlockB α₂ dt (J₁ i) * bjBlockC (J₁ i)) *
                (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i) := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.neg_mul,
              Matrix.mul_neg]
            simp only [Matrix.mul_assoc, sub_eq_add_neg]
            abel
        _ = 0 := by rw [← bjhSchur, hmulR i, Matrix.one_mul, sub_self]
    have h21 : blockDiagElem (fun i ↦ bjBlockC (J₁ i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹) +
        blockDiagElem (fun i ↦ -bjBlockC (J₁ i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹) = 0 := by
      rw [blockDiagElem_add, ← blockDiagElem_zero]
      congr 1; funext i; simp
    have h22 : blockDiagElem (fun i ↦ bjBlockC (J₁ i) *
          (-(bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i))) +
        blockDiagElem (fun i ↦ 1 + bjBlockC (J₁ i) *
          (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i)) = 1 := by
      rw [blockDiagElem_add, ← blockDiagElem_one]
      congr 1; funext i; simp [Matrix.mul_assoc]
    exact ⟨h11, h12, h21, h22⟩
  · simp only [precondBJH, precondBJHInv, Matrix.fromBlocks_multiply, blockDiagElem_mul,
      Matrix.mul_one, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    have h11 : blockDiagElem (fun i ↦ (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ *
          bjhBlockA α₁ α₂ dt (J₁ i) (H i)) +
        blockDiagElem (fun i ↦ -(bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i) *
          bjBlockC (J₁ i)) = 1 := by
      rw [blockDiagElem_add, ← blockDiagElem_one]
      congr 1; funext i
      calc (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjhBlockA α₁ α₂ dt (J₁ i) (H i) +
            -(bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i) * bjBlockC (J₁ i)
          = (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ *
              (bjhBlockA α₁ α₂ dt (J₁ i) (H i) - bjBlockB α₂ dt (J₁ i) * bjBlockC (J₁ i)) := by
            rw [Matrix.mul_sub, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
        _ = 1 := by rw [← bjhSchur, hmulL i]
    have h12 : blockDiagElem (fun i ↦ (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ *
          bjBlockB α₂ dt (J₁ i)) +
        blockDiagElem (fun i ↦ -(bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ *
          bjBlockB α₂ dt (J₁ i)) = 0 := by
      rw [blockDiagElem_add, ← blockDiagElem_zero]
      congr 1; funext i; simp
    have h21 : blockDiagElem (fun i ↦ -bjBlockC (J₁ i) *
          (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjhBlockA α₁ α₂ dt (J₁ i) (H i)) +
        blockDiagElem (fun i ↦ (1 + bjBlockC (J₁ i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ *
          bjBlockB α₂ dt (J₁ i)) * bjBlockC (J₁ i)) = 0 := by
      rw [blockDiagElem_add, ← blockDiagElem_zero]
      congr 1; funext i
      calc -bjBlockC (J₁ i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ *
              bjhBlockA α₁ α₂ dt (J₁ i) (H i) +
            (1 + bjBlockC (J₁ i) * (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ *
              bjBlockB α₂ dt (J₁ i)) * bjBlockC (J₁ i)
          = bjBlockC (J₁ i) - bjBlockC (J₁ i) *
              ((bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ *
                (bjhBlockA α₁ α₂ dt (J₁ i) (H i) - bjBlockB α₂ dt (J₁ i) * bjBlockC (J₁ i))) := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.neg_mul,
              Matrix.neg_mul]
            simp only [Matrix.mul_assoc, sub_eq_add_neg]
            abel
        _ = 0 := by rw [← bjhSchur, hmulL i, Matrix.mul_one, sub_self]
    have h22 : blockDiagElem (fun i ↦ -bjBlockC (J₁ i) *
          (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i)) +
        blockDiagElem (fun i ↦ 1 + bjBlockC (J₁ i) *
          (bjhSchur α₁ α₂ dt (J₁ i) (H i))⁻¹ * bjBlockB α₂ dt (J₁ i)) = 1 := by
      rw [blockDiagElem_add, ← blockDiagElem_one]
      congr 1; funext i; simp [Matrix.mul_assoc]
    exact ⟨h11, h12, h21, h22⟩

/-- Nonsingular matrix inverse equality `(precondBJH)⁻¹ = precondBJHInv`. -/
theorem precondBJH_inv_eq (α₁ α₂ dt : ℝ) (J₁ H : Fin nE → Matrix κ κ ℝ)
    (hS : ∀ i : Fin nE, IsUnit (bjhSchur α₁ α₂ dt (J₁ i) (H i))) :
    (precondBJH α₁ α₂ dt J₁ H)⁻¹ = precondBJHInv α₁ α₂ dt J₁ H :=
  Matrix.inv_eq_right_inv (precondBJH_mul_inv α₁ α₂ dt J₁ H hS).1

end BJH

/-! #### `BJ_ext` Preconditioner (Hessian-free) -/

section BJ

/-- Hessian-free element-wise upper-left block `A_i = I - α₁ Δt J₁,i`. -/
def bjBlockA (α₁ dt : ℝ) (J₁i : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  1 - (α₁ * dt) • J₁i

/-- Hessian-free local Schur complement `S_i = A_i - B_i C_i = I - α₁ Δt J₁,i + (α₂ Δt² / 2) J₁,i²`.
-/
noncomputable def bjSchur (α₁ α₂ dt : ℝ) (J₁i : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  bjBlockA α₁ dt J₁i - bjBlockB α₂ dt J₁i * bjBlockC J₁i

/-- Identification of `bjSchur` with `bjhSchur` at `H_i = 0`. -/
theorem bjSchur_eq_bjhSchur_zero (α₁ α₂ dt : ℝ) (J₁i : Matrix κ κ ℝ) :
    bjSchur α₁ α₂ dt J₁i = bjhSchur α₁ α₂ dt J₁i 0 := by
  simp [bjSchur, bjhSchur, bjBlockA, bjhBlockA]

/-- Expanded quadratic polynomial form of `bjSchur`. -/
theorem bjSchur_eq (α₁ α₂ dt : ℝ) (J₁i : Matrix κ κ ℝ) :
    bjSchur α₁ α₂ dt J₁i = 1 - (α₁ * dt) • J₁i + (α₂ * dt ^ 2 / 2) • (J₁i * J₁i) := by
  rw [bjSchur_eq_bjhSchur_zero, bjhSchur_eq, smul_zero, add_zero]

/-- **Commutativity properties (`MD-DGSEM.tex`, line 171)**:
neglecting the Hessian guarantees `A_i B_i = B_i A_i` and `B_i C_i = C_i B_i`. -/
theorem bjBlock_comm (α₁ α₂ dt : ℝ) (J₁i : Matrix κ κ ℝ) :
    bjBlockA α₁ dt J₁i * bjBlockB α₂ dt J₁i = bjBlockB α₂ dt J₁i * bjBlockA α₁ dt J₁i ∧
      bjBlockB α₂ dt J₁i * bjBlockC J₁i = bjBlockC J₁i * bjBlockB α₂ dt J₁i := by
  simp only [bjBlockA, bjBlockB, bjBlockC, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg,
    smul_sub, smul_smul]
  rw [mul_comm (α₂ * dt ^ 2 / 2) (α₁ * dt)]
  exact ⟨rfl, trivial⟩

/-- When `S_i` is invertible, `S_i⁻¹` commutes with any matrix commuting with `S_i`, and in
particular commutes with `J₁,i`, `A_i`, `B_i`, and `C_i`. -/
private theorem inv_comm_of_comm {S X : Matrix κ κ ℝ} (hS : IsUnit S) (hcomm : S * X = X * S) :
    S⁻¹ * X = X * S⁻¹ := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  calc S⁻¹ * X = S⁻¹ * X * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv S hdet, Matrix.mul_one]
    _ = S⁻¹ * (X * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S⁻¹ * (S * X) * S⁻¹ := by rw [hcomm]
    _ = (S⁻¹ * S) * X * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = X * S⁻¹ := by rw [Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]

/-- Extended Hessian-free block-Jacobi preconditioner `P` (`BJ_ext`, `MD-DGSEM.tex:159–162`). -/
noncomputable def precondBJ (α₁ α₂ dt : ℝ) (J₁ : Fin nE → Matrix κ κ ℝ) :
    Matrix ((Fin nE × κ) ⊕ (Fin nE × κ)) ((Fin nE × κ) ⊕ (Fin nE × κ)) ℝ :=
  precondBJH α₁ α₂ dt J₁ 0

/-- Simplified block inverse `P⁻¹` of `BJ_ext` (`MD-DGSEM.tex:166–169`):
`D_i = S_i⁻¹`, `E_i = -B_i S_i⁻¹`, `F_i = -C_i S_i⁻¹`, `G_i = A_i S_i⁻¹`. -/
noncomputable def precondBJInv (α₁ α₂ dt : ℝ) (J₁ : Fin nE → Matrix κ κ ℝ) :
    Matrix ((Fin nE × κ) ⊕ (Fin nE × κ)) ((Fin nE × κ) ⊕ (Fin nE × κ)) ℝ :=
  let S := fun i ↦ bjSchur α₁ α₂ dt (J₁ i)
  Matrix.fromBlocks
    (blockDiagElem fun i ↦ (S i)⁻¹)
    (blockDiagElem fun i ↦ -bjBlockB α₂ dt (J₁ i) * (S i)⁻¹)
    (blockDiagElem fun i ↦ -bjBlockC (J₁ i) * (S i)⁻¹)
    (blockDiagElem fun i ↦ bjBlockA α₁ dt (J₁ i) * (S i)⁻¹)

/-- When `S_i` is invertible, the simplified Hessian-free blocks `E_i, G_i` match the general Schur
inverse blocks `E^H_i, G^H_i` (with `H_i = 0`), reducing one matrix multiplication each! -/
theorem precondBJInv_eq_precondBJHInv_zero (α₁ α₂ dt : ℝ) (J₁ : Fin nE → Matrix κ κ ℝ)
    (hS : ∀ i : Fin nE, IsUnit (bjSchur α₁ α₂ dt (J₁ i))) :
    precondBJInv α₁ α₂ dt J₁ = precondBJHInv α₁ α₂ dt J₁ 0 := by
  have hS_comm_J : ∀ i, bjSchur α₁ α₂ dt (J₁ i) * J₁ i = J₁ i * bjSchur α₁ α₂ dt (J₁ i) := by
    intro i
    simp [bjSchur_eq, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
  have hinv_J : ∀ i, (bjSchur α₁ α₂ dt (J₁ i))⁻¹ * J₁ i = J₁ i * (bjSchur α₁ α₂ dt (J₁ i))⁻¹ :=
    fun i ↦ inv_comm_of_comm (hS i) (hS_comm_J i)
  have hinv_B : ∀ i, (bjSchur α₁ α₂ dt (J₁ i))⁻¹ * bjBlockB α₂ dt (J₁ i) =
      bjBlockB α₂ dt (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹ := fun i ↦ by
    simp only [bjBlockB, Matrix.mul_smul, Matrix.smul_mul, hinv_J i]
  have hG : ∀ i, bjBlockA α₁ dt (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹ =
      1 + bjBlockC (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹ * bjBlockB α₂ dt (J₁ i) := fun i ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hS i)
    have hmul : bjSchur α₁ α₂ dt (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hdet
    have heq : bjBlockA α₁ dt (J₁ i) =
        bjSchur α₁ α₂ dt (J₁ i) + bjBlockC (J₁ i) * bjBlockB α₂ dt (J₁ i) := by
      rw [bjSchur, (bjBlock_comm α₁ α₂ dt (J₁ i)).2]
      abel
    calc bjBlockA α₁ dt (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹
        = (bjSchur α₁ α₂ dt (J₁ i) + bjBlockC (J₁ i) * bjBlockB α₂ dt (J₁ i)) *
            (bjSchur α₁ α₂ dt (J₁ i))⁻¹ := by rw [heq]
      _ = 1 + bjBlockC (J₁ i) * (bjBlockB α₂ dt (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹) := by
          rw [Matrix.add_mul, hmul, Matrix.mul_assoc]
      _ = 1 + bjBlockC (J₁ i) * ((bjSchur α₁ α₂ dt (J₁ i))⁻¹ * bjBlockB α₂ dt (J₁ i)) := by
          rw [← hinv_B i]
      _ = 1 + bjBlockC (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹ * bjBlockB α₂ dt (J₁ i) := by
          simp only [Matrix.mul_assoc]
  simp only [precondBJInv, precondBJHInv, Pi.zero_apply, ← bjSchur_eq_bjhSchur_zero]
  have hE : (blockDiagElem fun i ↦ -bjBlockB α₂ dt (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹) =
      blockDiagElem fun i ↦ -(bjSchur α₁ α₂ dt (J₁ i))⁻¹ * bjBlockB α₂ dt (J₁ i) := by
    congr 1; funext i
    rw [Matrix.neg_mul, Matrix.neg_mul, hinv_B i]
  have hG' : (blockDiagElem fun i ↦ bjBlockA α₁ dt (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹) =
      blockDiagElem fun i ↦ 1 + bjBlockC (J₁ i) * (bjSchur α₁ α₂ dt (J₁ i))⁻¹ *
        bjBlockB α₂ dt (J₁ i) := by
    congr 1; funext i
    exact hG i
  rw [hE, hG']

/-- **Exact inverse theorem for `BJ_ext` (`MD-DGSEM.tex:164–175`)**:
`precondBJ * precondBJInv = 1` and `precondBJInv * precondBJ = 1`. -/
theorem precondBJ_mul_inv (α₁ α₂ dt : ℝ) (J₁ : Fin nE → Matrix κ κ ℝ)
    (hS : ∀ i : Fin nE, IsUnit (bjSchur α₁ α₂ dt (J₁ i))) :
    precondBJ α₁ α₂ dt J₁ * precondBJInv α₁ α₂ dt J₁ = 1 ∧
      precondBJInv α₁ α₂ dt J₁ * precondBJ α₁ α₂ dt J₁ = 1 := by
  have hS' : ∀ i : Fin nE, IsUnit (bjhSchur α₁ α₂ dt (J₁ i) 0) :=
    fun i ↦ bjSchur_eq_bjhSchur_zero α₁ α₂ dt (J₁ i) ▸ hS i
  rw [precondBJ, precondBJInv_eq_precondBJHInv_zero α₁ α₂ dt J₁ hS]
  exact precondBJH_mul_inv α₁ α₂ dt J₁ 0 hS'

/-- Parallel element-wise action of `precondBJInv` (`numres.tex:347–355`):
applying `P⁻¹` to `Sum.elim w σ` decomposes independently on each element `i : Fin nE` as
`(D_i w_i + E_i σ_i, F_i w_i + G_i σ_i)`. -/
theorem precondBJInv_mulVec_apply (α₁ α₂ dt : ℝ) (J₁ : Fin nE → Matrix κ κ ℝ)
    (w σ : Fin nE × κ → ℝ) (i : Fin nE) (a : κ) :
    let S := bjSchur α₁ α₂ dt (J₁ i)
    let Di := S⁻¹
    let Ei := -bjBlockB α₂ dt (J₁ i) * S⁻¹
    let Fi := -bjBlockC (J₁ i) * S⁻¹
    let Gi := bjBlockA α₁ dt (J₁ i) * S⁻¹
    Matrix.mulVec (precondBJInv α₁ α₂ dt J₁) (Sum.elim w σ) (Sum.inl (i, a)) =
        (Matrix.mulVec Di (fun b ↦ w (i, b)) + Matrix.mulVec Ei (fun b ↦ σ (i, b))) a ∧
      Matrix.mulVec (precondBJInv α₁ α₂ dt J₁) (Sum.elim w σ) (Sum.inr (i, a)) =
        (Matrix.mulVec Fi (fun b ↦ w (i, b)) + Matrix.mulVec Gi (fun b ↦ σ (i, b))) a := by
  simp only [precondBJInv, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, blockDiagElem_mulVec]
  exact ⟨rfl, rfl⟩

/-- Sharpness witness: when the Hessian `H` does not commute with `J₁`, `A^H * B ≠ B * A^H` and
the simplified Hessian-free block `A^H * (A^H - B * C)⁻¹` fails to equal the true `(2,2)` inverse
block `I + C * (A^H - B * C)⁻¹ * B` of `BJ^H_ext`. -/
theorem witness_bjh_noncommuting_hessian :
    let J₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
    let A := bjhBlockA 0 1 1 J₁ H
    let B := bjBlockB 1 1 J₁
    let C := bjBlockC J₁
    let S := bjhSchur 0 1 1 J₁ H
    A * B ≠ B * A ∧ A * S⁻¹ ≠ 1 + C * S⁻¹ * B := by
  intro J₁ H A B C S
  have hA : A = Matrix.of ![![(1 : ℝ), 0], ![1 / 2, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, bjhBlockA, J₁, H]
  have hB : B = Matrix.of ![![(0 : ℝ), 1 / 2], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, bjBlockB, J₁]
  have hC : C = Matrix.of ![![(0 : ℝ), -1], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, bjBlockC, J₁]
  have hAB00 : (A * B) 0 0 = 0 := by
    rw [hA, hB]; simp
  have hBA00 : (B * A) 0 0 = 1 / 4 := by
    rw [hB, hA]; simp; norm_num
  have hS_eq : S = Matrix.of ![![(1 : ℝ), 0], ![1 / 2, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, bjhSchur_eq, J₁, H]
  have hS_inv : S⁻¹ = Matrix.of ![![(1 : ℝ), 0], ![-(1 / 2), 1]] := by
    apply Matrix.inv_eq_right_inv
    rw [hS_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    rw [hAB00, hBA00] at h00
    norm_num at h00
  · have hLHS : (A * S⁻¹) 0 1 = 0 := by
      rw [hA, hS_inv]; simp
    have hRHS : (1 + C * S⁻¹ * B) 0 1 = 1 / 4 := by
      rw [hC, hS_inv, hB]; simp; norm_num
    have h01 := congrFun (congrFun h 0) 1
    rw [hLHS, hRHS] at h01
    norm_num at h01

end BJ

end ExtendedAndPreconditioners

end Papers.arxiv_2109_04804
