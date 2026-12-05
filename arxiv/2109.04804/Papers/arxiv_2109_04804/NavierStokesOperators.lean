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

public import Papers.arxiv_2109_04804.MatrixFreeAndNavierStokes

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Compressible Navier–Stokes Two-Derivative DGSEM Operators and Jacobian Identities

Formalization of Sections 5.1.1–5.1.3 (`applications.tex`, lines 22–118) of Zeifang and Schuetz
(`arXiv:2109.04804v1`):

* **Viscous numerical flux (`eq:Riemann_visc`, `applications.tex:44`)**: arithmetic-mean surface
  viscous flux `viscousNumFlux` with consistency (`viscousNumFlux_consistent`) and normal-flip
  interface conservation (`viscousNumFlux_conservative`).
* **Four-face viscous DGSEM operators (`applications.tex:36, 80–87`)**: continuous linear viscous
  divergence `dgsemViscousDivCLM`, first-derivative Navier–Stokes operator `nsDgsemR1` with
  Cartesian constant free-stream preservation (`nsDgsemR1_cartesian_const_eq_zero`), directional
  viscous linearizations `nsViscousLinearWCLM` and `nsViscousLinearDCLM`, and second-derivative
  Navier–Stokes operator `nsDgsemR2`.
* **Exact Fréchet derivatives and structural Jacobian identities (`applications.tex:108–115`)**:
  partial gradient-Jacobian equality `∂R^(1)_h/∂d = ∂R^(2)_h/∂η`
  (`fderiv_nsDgsemR1_d_eq_fderiv_nsDgsemR2_eta`), the key BR2 lifting Jacobian identity
  `(∂R^(1)_h/∂d)(∂d/∂w) = (∂R^(2)_h/∂η)(∂η/∂σ)` (`ns_lifting_jacobian_identity`) instantiated
  unconditionally on the physical Navier–Stokes operators
  (`ns_lifting_jacobian_identity_navierStokes`), total `σ`- vs `w`-Jacobian equality
  `∂R^(2)_{h,tot}/∂σ = ∂R^(1)_{h,tot}/∂w` (`fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w`), the
  full Navier–Stokes extended Newton Jacobian (`hasFDerivAt_nsExtendedResidual`), and physical
  Navier–Stokes instantiations at positive-density states (`hasFDerivAt_nsDgsemR1_w_navierStokes`,
  `hasFDerivAt_nsTotalR1_navierStokes`,
  `fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w_navierStokes`,
  `hasFDerivAt_nsExtendedResidual_navierStokes`).

## Main declarations

* `Papers.arxiv_2109_04804.viscousNumFlux`, `Papers.arxiv_2109_04804.viscousNumFlux_consistent`,
  `Papers.arxiv_2109_04804.viscousNumFlux_conservative`,
  `Papers.arxiv_2109_04804.dgsemViscousDivCLM`.
* `Papers.arxiv_2109_04804.nsDgsemR1`,
  `Papers.arxiv_2109_04804.nsDgsemR1_cartesian_const_eq_zero`,
  `Papers.arxiv_2109_04804.nsViscousLinearWCLM`, `Papers.arxiv_2109_04804.nsViscousLinearDCLM`,
  `Papers.arxiv_2109_04804.nsDgsemR2`.
* `Papers.arxiv_2109_04804.hasFDerivAt_nsDgsemR1_d`,
  `Papers.arxiv_2109_04804.hasFDerivAt_nsDgsemR2_eta`,
  `Papers.arxiv_2109_04804.fderiv_nsDgsemR1_d_eq_fderiv_nsDgsemR2_eta`,
  `Papers.arxiv_2109_04804.ns_lifting_jacobian_identity`,
  `Papers.arxiv_2109_04804.ns_lifting_jacobian_identity_navierStokes`,
  `Papers.arxiv_2109_04804.hasFDerivAt_nsDgsemR1_w`,
  `Papers.arxiv_2109_04804.hasFDerivAt_nsDgsemR1_w_navierStokes`.
* `Papers.arxiv_2109_04804.nsTotalR1`, `Papers.arxiv_2109_04804.nsTotalR2`,
  `Papers.arxiv_2109_04804.hasFDerivAt_nsTotalR1`,
  `Papers.arxiv_2109_04804.hasFDerivAt_nsTotalR1_navierStokes`,
  `Papers.arxiv_2109_04804.hasFDerivAt_nsTotalR2_sigma`,
  `Papers.arxiv_2109_04804.fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w`,
  `Papers.arxiv_2109_04804.fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w_navierStokes`,
  `Papers.arxiv_2109_04804.hasFDerivAt_nsExtendedResidual`,
  `Papers.arxiv_2109_04804.hasFDerivAt_nsExtendedResidual_navierStokes`.

## Source correspondence

* `applications.tex` (Sections 5.1.1–5.1.3, `arXiv:2109.04804v1`):
  - `\label{eq:NS_System}`, `\label{eq:Riemann_visc}` (`applications.tex:24–47`):
    `viscousNumFlux`, `dgsemViscousDivCLM`, `nsDgsemR1`, `nsDgsemR1_cartesian_const_eq_zero`,
    `nsTotalR1`.
  - `\label{eq:NS_System2}`, `\label{eq:NS_System3}` (`applications.tex:59–97`):
    `nsViscousLinearWCLM`, `nsViscousLinearDCLM`, `nsDgsemR2`, `nsTotalR2`.
  - Block Newton Jacobian and lifting Jacobian identity (`applications.tex:108–115`):
    `fderiv_nsDgsemR1_d_eq_fderiv_nsDgsemR2_eta`, `ns_lifting_jacobian_identity`,
    `ns_lifting_jacobian_identity_navierStokes`, `hasFDerivAt_nsDgsemR1_w_navierStokes`,
    `hasFDerivAt_nsTotalR1_navierStokes`, `fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w`,
    `fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w_navierStokes`, `hasFDerivAt_nsExtendedResidual`,
    `hasFDerivAt_nsExtendedResidual_navierStokes`.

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

section NavierStokesOperators

/-- Arithmetic-mean viscous numerical flux `${F^v}^*(w^L, w^R, d^L, d^R) · n`
(`applications.tex:44`, `eq:Riemann_visc`). -/
noncomputable def viscousNumFlux {m mGrad : ℕ}
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (wL wR : Fin m → ℝ) (dL dR : Fin 2 → Fin mGrad → ℝ) (n : Fin 2 → ℝ) : Fin m → ℝ :=
  fun c ↦ (1 / 2 : ℝ) * ∑ d_idx : Fin 2, (Fv wL dL d_idx c + Fv wR dR d_idx c) * n d_idx

/-- Consistency of `viscousNumFlux`: when `(wL, dL) = (wR, dR) = (w, d)`, it reduces to
`Fv(w, d) · n`. -/
theorem viscousNumFlux_consistent {m mGrad : ℕ}
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (w : Fin m → ℝ) (d : Fin 2 → Fin mGrad → ℝ) (n : Fin 2 → ℝ) :
    viscousNumFlux Fv w w d d n = fun c ↦ ∑ d_idx : Fin 2, Fv w d d_idx c * n d_idx := by
  ext c
  simp only [viscousNumFlux, Fin.sum_univ_two]
  ring

/-- Interface conservation of `viscousNumFlux` under state/gradient swap and normal flip. -/
theorem viscousNumFlux_conservative {m mGrad : ℕ}
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (wL wR : Fin m → ℝ) (dL dR : Fin 2 → Fin mGrad → ℝ) (n : Fin 2 → ℝ) :
    viscousNumFlux Fv wL wR dL dR n + viscousNumFlux Fv wR wL dR dL (-n) = 0 := by
  ext c
  simp only [viscousNumFlux, Pi.add_apply, Pi.zero_apply, Pi.neg_apply, Fin.sum_univ_two]
  ring

/-- Flat index for nodal physical viscous flux components `(e, i, j, d_idx, c)`. -/
abbrev VolFluxIdx (nE N m : ℕ) : Type := Fin nE × Fin (N + 1) × Fin (N + 1) × Fin 2 × Fin m

/-- Flat index for boundary-face physical viscous flux components `(e, dir, isPos, q, d_idx, c)`. -/
abbrev FaceFluxIdx (nE N m : ℕ) : Type := Fin nE × Fin 2 × Bool × Fin (N + 1) × Fin 2 × Fin m

/-- Combined nodal volume and boundary-face physical viscous flux array. -/
abbrev ViscousFluxArray (nE N m : ℕ) : Type :=
  (VolFluxIdx nE N m → ℝ) × (FaceFluxIdx nE N m → ℝ)

/-- Continuous linear 2D collocated viscous divergence operator mapping a pair `(fvVol, fvFace)` of
interior and boundary-face viscous fluxes to the viscous DGSEM contribution on all four element
faces with arithmetic-mean interface fluxes (`applications.tex:36, 44, 81–87`). -/
noncomputable def dgsemViscousDivCLM {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N) :
    ViscousFluxArray nE N m →L[ℝ] (GlobalDof nE N m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun fv ⟨e, i, j, c⟩ ↦
        let ξ := glRefNodes N
        let ω := glRefWeights N
        let Dhat := collocDiffMatrix ξ ω
        let cFlux := fun dir i' j' ↦
          ∑ d_idx : Fin 2, mesh.metric e dir i' j' d_idx * fv.1 (e, i', j', d_idx, c)
        let sFlux := fun dir isPos q ↦
          let p := mesh.partner e dir isPos q
          (1 / 2 : ℝ) * (∑ d_idx : Fin 2,
            (fv.2 (e, dir, isPos, q, d_idx, c) +
              fv.2 (p.1, p.2.1, p.2.2.1, p.2.2.2, d_idx, c)) *
              mesh.normal e dir isPos q d_idx) * mesh.surfElem e dir isPos q
        let vol1 := ∑ l : Fin (N + 1), Dhat i l * cFlux 0 l j
        let surfPos1 := sFlux 0 true j * scaledLagrange ξ ω i 1
        let surfNeg1 := sFlux 0 false j * scaledLagrange ξ ω i (-1)
        let vol2 := ∑ μ : Fin (N + 1), Dhat j μ * cFlux 1 i μ
        let surfPos2 := sFlux 1 true i * scaledLagrange ξ ω j 1
        let surfNeg2 := sFlux 1 false i * scaledLagrange ξ ω j (-1)
        (mesh.jGeo e i j)⁻¹ * (vol1 + (surfPos1 + surfNeg1) + vol2 + (surfPos2 + surfNeg2))
      map_add' := fun fv₁ fv₂ ↦ by
        ext ⟨e, i, j, c⟩
        dsimp only [Pi.add_apply]
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun a fv ↦ by
        ext ⟨e, i, j, c⟩
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        have hv1 : (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
            (mesh.metric e 0 l j 0 * (a * fv.1 (e, l, j, 0, c)) +
              mesh.metric e 0 l j 1 * (a * fv.1 (e, l, j, 1, c)))) =
            a * ∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
              (mesh.metric e 0 l j 0 * fv.1 (e, l, j, 0, c) +
                mesh.metric e 0 l j 1 * fv.1 (e, l, j, 1, c)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        have hv2 : (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
            (mesh.metric e 1 i μ 0 * (a * fv.1 (e, i, μ, 0, c)) +
              mesh.metric e 1 i μ 1 * (a * fv.1 (e, i, μ, 1, c)))) =
            a * ∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
              (mesh.metric e 1 i μ 0 * fv.1 (e, i, μ, 0, c) +
                mesh.metric e 1 i μ 1 * fv.1 (e, i, μ, 1, c)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ ↦ by ring
        rw [hv1, hv2]
        ring }

/-- Combined Navier–Stokes first-derivative DGSEM operator `R^(1)_{h,NS}(w, d)` adding the four-face
viscous divergence of `Fv(w, d)` to the inviscid operator `dgsemR1` (`applications.tex:36`). -/
noncomputable def nsDgsemR1 {nE N m mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) (d : ViscousGradField nE N mGrad) :
    GlobalDof nE N m → ℝ :=
  dgsemR1 mesh F lam w +
    dgsemViscousDivCLM mesh
      (fun idx ↦ Fv (nodeState w idx.1 idx.2.1 idx.2.2.1)
          (volGrad d idx.1 idx.2.1 idx.2.2.1) idx.2.2.2.1 idx.2.2.2.2,
       fun idx ↦ Fv (faceLeftState w idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
          (faceLeftGrad d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) idx.2.2.2.2.1 idx.2.2.2.2.2)

/-- **Constant free-stream preservation of the full Navier–Stokes BR2 DGSEM operator**: on
`cartesianQuadMesh2D`, for any spatially constant conservative state `w₀`, `nsDgsemR1` coupled with
`br2FullLiftingCLM` vanishes identically at every degree of freedom. -/
theorem nsDgsemR1_cartesian_const_eq_zero {nx ny N m mGrad : ℕ} [NeZero nx] [NeZero ny]
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (ηBR2 : ℝ)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w₀ : Fin m → ℝ) (dof : GlobalDof (nx * ny) N m) :
    let mesh := cartesianQuadMesh2D nx ny N hhx hhy
    let w : GlobalDof (nx * ny) N m → ℝ := fun idx ↦ w₀ idx.2.2.2
    nsDgsemR1 mesh F Fv lam w (liftedGrad (br2FullLiftingCLM mesh ηBR2) wGrad w) dof = 0 := by
  intro mesh w
  have hd0 : liftedGrad (br2FullLiftingCLM mesh ηBR2) wGrad w = 0 :=
    br2FullLiftingCLM_cartesian_const_eq_zero (nx := nx) (ny := ny) (N := N)
      hhx hhy ηBR2 (wGrad w₀)
  have hinv := dgsemR1_cartesian_const_eq_zero (nx := nx) (ny := ny) (N := N)
    hhx hhy F lam w₀ dof
  rcases dof with ⟨e, i, j, c⟩
  change dgsemR1 mesh F lam w (e, i, j, c) + _ = 0
  rw [hinv, zero_add, hd0]
  have hL : ∀ e' dir isPos q,
      faceLeftState (fun idx : GlobalDof (nx * ny) N m ↦ w₀ idx.2.2.2) e' dir isPos q = w₀ :=
    fun e' dir isPos q ↦ (faceLeftState_const w₀ e' dir isPos q).2
  have hv : ∀ e' i' j', volGrad (0 : ViscousGradField (nx * ny) N mGrad) e' i' j' = 0 :=
    fun _ _ _ ↦ rfl
  have hf : ∀ e' dir isPos q,
      faceLeftGrad (0 : ViscousGradField (nx * ny) N mGrad) e' dir isPos q = 0 :=
    fun _ _ _ _ ↦ rfl
  have hs1 := sum_collocDiffMatrix_add_boundary_gl N i
  have hs2 := sum_collocDiffMatrix_add_boundary_gl N j
  simp only [dgsemViscousDivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, hv, hf, w, hL,
    show ∀ e' i' j', nodeState (fun idx : GlobalDof (nx * ny) N m ↦ w₀ idx.2.2.2) e' i' j' = w₀
      from fun _ _ _ ↦ rfl,
    mesh, cartesianQuadMesh2D_metric, cartesianQuadMesh2D_surfElem, cartesianQuadMesh2D_normal,
    Fin.sum_univ_two, zero_ne_one, one_ne_zero, Bool.false_eq_true, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
        (hy / 2 * Fv w₀ 0 0 c + 0 * Fv w₀ 0 1 c)) +
      (1 / 2 * ((Fv w₀ 0 0 c + Fv w₀ 0 0 c) * 1 + (Fv w₀ 0 1 c + Fv w₀ 0 1 c) * 0) * (hy / 2) *
          scaledLagrange (glRefNodes N) (glRefWeights N) i 1 +
       1 / 2 * ((Fv w₀ 0 0 c + Fv w₀ 0 0 c) * (-1) + (Fv w₀ 0 1 c + Fv w₀ 0 1 c) * 0) * (hy / 2) *
          scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) =
      (hy / 2 * Fv w₀ 0 0 c) *
        (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l +
          scaledLagrange (glRefNodes N) (glRefWeights N) i 1 -
          scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) := by
    simp_rw [zero_mul, add_zero]
    rw [← Finset.sum_mul]
    ring
  have h2 : (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
        (0 * Fv w₀ 0 0 c + hx / 2 * Fv w₀ 0 1 c)) +
      (1 / 2 * ((Fv w₀ 0 0 c + Fv w₀ 0 0 c) * 0 + (Fv w₀ 0 1 c + Fv w₀ 0 1 c) * 1) * (hx / 2) *
          scaledLagrange (glRefNodes N) (glRefWeights N) j 1 +
       1 / 2 * ((Fv w₀ 0 0 c + Fv w₀ 0 0 c) * 0 + (Fv w₀ 0 1 c + Fv w₀ 0 1 c) * (-1)) * (hx / 2) *
          scaledLagrange (glRefNodes N) (glRefWeights N) j (-1)) =
      (hx / 2 * Fv w₀ 0 1 c) *
        (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ +
          scaledLagrange (glRefNodes N) (glRefWeights N) j 1 -
          scaledLagrange (glRefNodes N) (glRefWeights N) j (-1)) := by
    simp_rw [zero_mul, zero_add]
    rw [← Finset.sum_mul]
    ring
  rw [show ∀ a b s d : ℝ, a + b + s + d = (a + b) + (s + d) from fun _ _ _ _ ↦ by ring,
    h1, h2, hs1, hs2, mul_zero, mul_zero, add_zero, mul_zero]

/-- Continuous linear map evaluating the directional viscous `w`-derivative divergence
`∇_{DG} ((∂Fv/∂w)(w, d) σ)` across volume and all four element faces (`applications.tex:82, 85`). -/
noncomputable def nsViscousLinearWCLM {nE N m mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (w : GlobalDof nE N m → ℝ) (d : ViscousGradField nE N mGrad) :
    (GlobalDof nE N m → ℝ) →L[ℝ] (GlobalDof nE N m → ℝ) :=
  (dgsemViscousDivCLM mesh).comp
    ((LinearMap.toContinuousLinearMap
        { toFun := fun σ idx ↦
            fderiv ℝ (fun u ↦ Fv u (volGrad d idx.1 idx.2.1 idx.2.2.1))
              (nodeState w idx.1 idx.2.1 idx.2.2.1)
              (nodeState σ idx.1 idx.2.1 idx.2.2.1) idx.2.2.2.1 idx.2.2.2.2
          map_add' := fun σ₁ σ₂ ↦ by
            ext ⟨e, i, j, d_idx, c⟩
            dsimp only [Pi.add_apply]
            have hs : nodeState (σ₁ + σ₂) e i j = nodeState σ₁ e i j + nodeState σ₂ e i j := rfl
            rw [hs, map_add]; rfl
          map_smul' := fun a σ ↦ by
            ext ⟨e, i, j, d_idx, c⟩
            dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hs : nodeState (a • σ) e i j = a • nodeState σ e i j := rfl
            rw [hs, map_smul]; rfl }).prod
      (LinearMap.toContinuousLinearMap
        { toFun := fun σ idx ↦
            fderiv ℝ (fun u ↦ Fv u (faceLeftGrad d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1))
              (faceLeftState w idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
              (faceLeftState σ idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) idx.2.2.2.2.1 idx.2.2.2.2.2
          map_add' := fun σ₁ σ₂ ↦ by
            ext ⟨e, dir, isPos, q, d_idx, c⟩
            dsimp only [Pi.add_apply]
            have hs : faceLeftState (σ₁ + σ₂) e dir isPos q =
                faceLeftState σ₁ e dir isPos q + faceLeftState σ₂ e dir isPos q :=
              (faceLeftStateCLM e dir isPos q).map_add σ₁ σ₂
            rw [hs, map_add]; rfl
          map_smul' := fun a σ ↦ by
            ext ⟨e, dir, isPos, q, d_idx, c⟩
            dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hs : faceLeftState (a • σ) e dir isPos q =
                a • faceLeftState σ e dir isPos q :=
              (faceLeftStateCLM e dir isPos q).map_smul a σ
            rw [hs, map_smul]; rfl }))

/-- Continuous linear map evaluating the directional viscous `d`-derivative divergence
`∇_{DG} ((∂Fv/∂d)(w, d) η)` across volume and all four element faces (`applications.tex:83, 86`). -/
noncomputable def nsViscousLinearDCLM {nE N m mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (w : GlobalDof nE N m → ℝ) (d : ViscousGradField nE N mGrad) :
    ViscousGradField nE N mGrad →L[ℝ] (GlobalDof nE N m → ℝ) :=
  (dgsemViscousDivCLM mesh).comp
    ((LinearMap.toContinuousLinearMap
        { toFun := fun η idx ↦
            fderiv ℝ (Fv (nodeState w idx.1 idx.2.1 idx.2.2.1))
              (volGrad d idx.1 idx.2.1 idx.2.2.1)
              (volGrad η idx.1 idx.2.1 idx.2.2.1) idx.2.2.2.1 idx.2.2.2.2
          map_add' := fun η₁ η₂ ↦ by
            ext ⟨e, i, j, d_idx, c⟩
            dsimp only [Pi.add_apply]
            have hs : volGrad (η₁ + η₂) e i j = volGrad η₁ e i j + volGrad η₂ e i j := rfl
            rw [hs, map_add]; rfl
          map_smul' := fun a η ↦ by
            ext ⟨e, i, j, d_idx, c⟩
            dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hs : volGrad (a • η) e i j = a • volGrad η e i j := rfl
            rw [hs, map_smul]; rfl }).prod
      (LinearMap.toContinuousLinearMap
        { toFun := fun η idx ↦
            fderiv ℝ (Fv (faceLeftState w idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1))
              (faceLeftGrad d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
              (faceLeftGrad η idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) idx.2.2.2.2.1 idx.2.2.2.2.2
          map_add' := fun η₁ η₂ ↦ by
            ext ⟨e, dir, isPos, q, d_idx, c⟩
            dsimp only [Pi.add_apply]
            have hs : faceLeftGrad (η₁ + η₂) e dir isPos q =
                faceLeftGrad η₁ e dir isPos q + faceLeftGrad η₂ e dir isPos q := rfl
            rw [hs, map_add]; rfl
          map_smul' := fun a η ↦ by
            ext ⟨e, dir, isPos, q, d_idx, c⟩
            dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hs : faceLeftGrad (a • η) e dir isPos q =
                a • faceLeftGrad η e dir isPos q := rfl
            rw [hs, map_smul]; rfl }))

/-- Combined Navier–Stokes second-derivative DGSEM operator `R^(2)_{h,NS}(w, d, σ, η)`
(`applications.tex:80–87`), summing the inviscid second-derivative operator `dgsemR2`, the viscous
`w`-linearization `nsViscousLinearWCLM`, and the viscous `d`-linearization `nsViscousLinearDCLM`. -/
noncomputable def nsDgsemR2 {nE N m mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) (d : ViscousGradField nE N mGrad)
    (σ : GlobalDof nE N m → ℝ) (η : ViscousGradField nE N mGrad) :
    GlobalDof nE N m → ℝ :=
  dgsemR2 mesh F lam w σ + nsViscousLinearWCLM mesh Fv w d σ + nsViscousLinearDCLM mesh Fv w d η

/-! ### Exact Fréchet Derivatives and Navier–Stokes Lifting Jacobian Identity -/

/-- Exact Fréchet derivative of `nsDgsemR1` with respect to the lifted gradient field `d`. -/
theorem hasFDerivAt_nsDgsemR1_d {nE N m mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) (d : ViscousGradField nE N mGrad)
    (hFv_vol : ∀ e i j, DifferentiableAt ℝ (Fv (nodeState w e i j)) (volGrad d e i j))
    (hFv_face : ∀ e dir isPos q,
      DifferentiableAt ℝ (Fv (faceLeftState w e dir isPos q)) (faceLeftGrad d e dir isPos q)) :
    HasFDerivAt (fun d' ↦ nsDgsemR1 mesh F Fv lam w d') (nsViscousLinearDCLM mesh Fv w d) d := by
  let proj (d_idx : Fin 2) (c : Fin m) : (Fin 2 → Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin m → ℝ) d_idx)
  have h1 := hasFDerivAt_pi.mpr fun idx : VolFluxIdx nE N m ↦
    (proj idx.2.2.2.1 idx.2.2.2.2).hasFDerivAt.comp d
      ((hFv_vol idx.1 idx.2.1 idx.2.2.1).hasFDerivAt.comp d
        (volGradCLM idx.1 idx.2.1 idx.2.2.1).hasFDerivAt)
  have h2 := hasFDerivAt_pi.mpr fun idx : FaceFluxIdx nE N m ↦
    (proj idx.2.2.2.2.1 idx.2.2.2.2.2).hasFDerivAt.comp d
      ((hFv_face idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1).hasFDerivAt.comp d
        (faceLeftGradCLM idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1).hasFDerivAt)
  have hvisc : HasFDerivAt
      (fun d' ↦ dgsemViscousDivCLM mesh
        (fun idx ↦ Fv (nodeState w idx.1 idx.2.1 idx.2.2.1)
            (volGrad d' idx.1 idx.2.1 idx.2.2.1) idx.2.2.2.1 idx.2.2.2.2,
         fun idx ↦ Fv (faceLeftState w idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
            (faceLeftGrad d' idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) idx.2.2.2.2.1 idx.2.2.2.2.2))
      (nsViscousLinearDCLM mesh Fv w d) d := by
    refine ((dgsemViscousDivCLM mesh).hasFDerivAt.comp d (h1.prodMk h2)).congr_fderiv ?_
    ext η dof <;> rfl
  exact hvisc.const_add (dgsemR1 mesh F lam w)

/-- Exact Fréchet derivative of `nsDgsemR2` with respect to the auxiliary gradient rate `η`. -/
theorem hasFDerivAt_nsDgsemR2_eta {nE N m mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) (d : ViscousGradField nE N mGrad)
    (σ : GlobalDof nE N m → ℝ) (η : ViscousGradField nE N mGrad) :
    HasFDerivAt (fun η' ↦ nsDgsemR2 mesh F Fv lam w d σ η') (nsViscousLinearDCLM mesh Fv w d) η :=
  (nsViscousLinearDCLM mesh Fv w d).hasFDerivAt.const_add
    (dgsemR2 mesh F lam w σ + nsViscousLinearWCLM mesh Fv w d σ)

/-- Partial gradient-Jacobian equality `∂R^(1)_{h,NS}/∂d = ∂R^(2)_{h,NS}/∂η`. -/
theorem fderiv_nsDgsemR1_d_eq_fderiv_nsDgsemR2_eta {nE N m mGrad : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) (d : ViscousGradField nE N mGrad)
    (σ : GlobalDof nE N m → ℝ) (η : ViscousGradField nE N mGrad)
    (hFv_vol : ∀ e i j, DifferentiableAt ℝ (Fv (nodeState w e i j)) (volGrad d e i j))
    (hFv_face : ∀ e dir isPos q,
      DifferentiableAt ℝ (Fv (faceLeftState w e dir isPos q)) (faceLeftGrad d e dir isPos q)) :
    fderiv ℝ (fun d' ↦ nsDgsemR1 mesh F Fv lam w d') d =
      fderiv ℝ (fun η' ↦ nsDgsemR2 mesh F Fv lam w d σ η') η := by
  rw [(hasFDerivAt_nsDgsemR1_d mesh F Fv lam w d hFv_vol hFv_face).fderiv,
    (hasFDerivAt_nsDgsemR2_eta mesh F Fv lam w d σ η).fderiv]

/-- **Structural Navier–Stokes BR2 lifting Jacobian identity (`applications.tex:115`)**:
`(∂R^(1)_h / ∂d)(∂d / ∂w) = (∂R^(2)_h / ∂η)(∂η / ∂σ)` holds identically for every continuous linear
lifting operator `liftOp` (including `br2FullLiftingCLM mesh ηBR2`). -/
theorem ns_lifting_jacobian_identity {nE N m mGrad : ℕ}
    (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] ViscousGradField nE N mGrad)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ)
    (hwGrad : ∀ e i j, DifferentiableAt ℝ wGrad (nodeState w e i j))
    (hFv_vol : ∀ e i j, DifferentiableAt ℝ (Fv (nodeState w e i j))
      (volGrad (liftedGrad liftOp wGrad w) e i j))
    (hFv_face : ∀ e dir isPos q,
      DifferentiableAt ℝ (Fv (faceLeftState w e dir isPos q))
        (faceLeftGrad (liftedGrad liftOp wGrad w) e dir isPos q)) :
    let d := liftedGrad liftOp wGrad w
    let η := liftedGradDeriv liftOp wGrad w σ
    (fderiv ℝ (fun d' ↦ nsDgsemR1 mesh F Fv lam w d') d).comp
        (fderiv ℝ (liftedGrad liftOp wGrad) w) =
      (fderiv ℝ (fun η' ↦ nsDgsemR2 mesh F Fv lam w d σ η') η).comp
        (fderiv ℝ (fun s ↦ liftedGradDeriv liftOp wGrad w s) σ) := by
  dsimp only
  rw [fderiv_nsDgsemR1_d_eq_fderiv_nsDgsemR2_eta mesh F Fv lam w _ σ _ hFv_vol hFv_face,
    fderiv_liftedGrad_eq_fderiv_liftedGradDeriv_sigma liftOp wGrad w σ hwGrad]

/-- **Unconditional physical Navier–Stokes witness of `applications.tex:115`**: instantiated
directly to `eulerFlux`, `nsViscousFlux2D`, `nsWGrad`, `eulerLam`, and `br2FullLiftingCLM mesh ηBR2`
on any positive-density state `∀ e i j, w (e, i, j, 0) ≠ 0`, with zero unproved differentiability
hypotheses. -/
theorem ns_lifting_jacobian_identity_navierStokes {nE N : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N) (γ eps μ pr ηBR2 : ℝ)
    (w σ : GlobalDof nE N 4 → ℝ)
    (hρ : ∀ e i j, w (e, i, j, 0) ≠ 0) :
    let liftOp := br2FullLiftingCLM (mGrad := 3) mesh ηBR2
    let wGrad := nsWGrad γ eps
    let F := eulerFlux γ eps
    let Fv := nsViscousFlux2D γ eps μ pr
    let lam := eulerLam eps
    let d := liftedGrad liftOp wGrad w
    let η := liftedGradDeriv liftOp wGrad w σ
    (fderiv ℝ (fun d' ↦ nsDgsemR1 mesh F Fv lam w d') d).comp
        (fderiv ℝ (liftedGrad liftOp wGrad) w) =
      (fderiv ℝ (fun η' ↦ nsDgsemR2 mesh F Fv lam w d σ η') η).comp
        (fderiv ℝ (fun s ↦ liftedGradDeriv liftOp wGrad w s) σ) :=
  ns_lifting_jacobian_identity
    (br2FullLiftingCLM mesh ηBR2) (nsWGrad γ eps) mesh (eulerFlux γ eps)
    (nsViscousFlux2D γ eps μ pr) (eulerLam eps) w σ
    (fun e i j ↦ differentiableAt_nsWGrad γ eps (hρ e i j))
    (fun e i j ↦ differentiable_nsViscousFlux2D_d γ eps μ pr (nodeState w e i j) _)
    (fun e dir isPos q ↦
      differentiable_nsViscousFlux2D_d γ eps μ pr (faceLeftState w e dir isPos q) _)

/-- Exact Fréchet derivative of `nsDgsemR1` with respect to `w` (holding `d` fixed). -/
theorem hasFDerivAt_nsDgsemR1_w {nE N m mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) (d : ViscousGradField nE N mGrad)
    (hF_vol : ∀ e i j, DifferentiableAt ℝ F (nodeState w e i j))
    (hF_face : ∀ e dir isPos q, DifferentiableAt ℝ F (faceLeftState w e dir isPos q))
    (hFv_w_vol : ∀ e i j,
      DifferentiableAt ℝ (fun u ↦ Fv u (volGrad d e i j)) (nodeState w e i j))
    (hFv_w_face : ∀ e dir isPos q,
      DifferentiableAt ℝ (fun u ↦ Fv u (faceLeftGrad d e dir isPos q))
        (faceLeftState w e dir isPos q)) :
    HasFDerivAt (fun w' ↦ nsDgsemR1 mesh F Fv lam w' d)
      (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w + nsViscousLinearWCLM mesh Fv w d) w := by
  let proj (d_idx : Fin 2) (c : Fin m) : (Fin 2 → Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin m → ℝ) d_idx)
  have h1 := hasFDerivAt_pi.mpr fun idx : VolFluxIdx nE N m ↦
    (proj idx.2.2.2.1 idx.2.2.2.2).hasFDerivAt.comp w
      ((hFv_w_vol idx.1 idx.2.1 idx.2.2.1).hasFDerivAt.comp w
        (hasFDerivAt_nodeState w idx.1 idx.2.1 idx.2.2.1))
  have h2 := hasFDerivAt_pi.mpr fun idx : FaceFluxIdx nE N m ↦
    (proj idx.2.2.2.2.1 idx.2.2.2.2.2).hasFDerivAt.comp w
      ((hFv_w_face idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1).hasFDerivAt.comp w
        (hasFDerivAt_faceLeftState idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 w))
  have hvisc : HasFDerivAt
      (fun w' ↦ dgsemViscousDivCLM mesh
        (fun idx ↦ Fv (nodeState w' idx.1 idx.2.1 idx.2.2.1)
            (volGrad d idx.1 idx.2.1 idx.2.2.1) idx.2.2.2.1 idx.2.2.2.2,
         fun idx ↦ Fv (faceLeftState w' idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
            (faceLeftGrad d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) idx.2.2.2.2.1 idx.2.2.2.2.2))
      (nsViscousLinearWCLM mesh Fv w d) w := by
    refine ((dgsemViscousDivCLM mesh).hasFDerivAt.comp w (h1.prodMk h2)).congr_fderiv ?_
    ext σ dof
    rfl
  exact (hasFDerivAt_dgsemR1 mesh F lam w hF_vol hF_face).add hvisc

/-- Exact Fréchet derivative of `nsDgsemR2` with respect to `σ` (holding `w, d, η` fixed). -/
theorem hasFDerivAt_nsDgsemR2_sigma {nE N m mGrad : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) (d : ViscousGradField nE N mGrad)
    (σ : GlobalDof nE N m → ℝ) (η : ViscousGradField nE N mGrad) :
    HasFDerivAt (fun σ' ↦ nsDgsemR2 mesh F Fv lam w d σ' η)
      (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w + nsViscousLinearWCLM mesh Fv w d) σ := by
  have h1 : HasFDerivAt (fun σ' ↦ dgsemR2 mesh F lam w σ')
      (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w) σ :=
    (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w).hasFDerivAt
  have h2 : HasFDerivAt (fun σ' ↦ nsViscousLinearWCLM mesh Fv w d σ')
      (nsViscousLinearWCLM mesh Fv w d) σ :=
    (nsViscousLinearWCLM mesh Fv w d).hasFDerivAt
  exact (h1.fun_add h2).add_const (nsViscousLinearDCLM mesh Fv w d η)

/-- Composed first-derivative Navier–Stokes DGSEM operator `R^(1)_h(w, d(w))`
(`applications.tex:34`). -/
noncomputable def nsTotalR1 {nE N m mGrad : ℕ}
    (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] ViscousGradField nE N mGrad)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) : GlobalDof nE N m → ℝ :=
  nsDgsemR1 mesh F Fv lam w (liftedGrad liftOp wGrad w)

/-- Composed second-derivative Navier–Stokes DGSEM operator `R^(2)_h(w, d(w), σ, η(σ, w))`
(`applications.tex:79`). -/
noncomputable def nsTotalR2 {nE N m mGrad : ℕ}
    (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] ViscousGradField nE N mGrad)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ) : GlobalDof nE N m → ℝ :=
  nsDgsemR2 mesh F Fv lam w (liftedGrad liftOp wGrad w) σ (liftedGradDeriv liftOp wGrad w σ)

/-- Exact Fréchet derivative of `nsTotalR1`:
`∂R^(1)_{h,tot}/∂w = ∂R^(1)_h/∂w + (∂R^(1)_h/∂d)(∂d/∂w)`. -/
theorem hasFDerivAt_nsTotalR1 {nE N m mGrad : ℕ}
    (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] ViscousGradField nE N mGrad)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ)
    (hwGrad : ∀ e i j, DifferentiableAt ℝ wGrad (nodeState w e i j))
    (hF_vol : ∀ e i j, DifferentiableAt ℝ F (nodeState w e i j))
    (hF_face : ∀ e dir isPos q, DifferentiableAt ℝ F (faceLeftState w e dir isPos q))
    (hFv_vol : ∀ e i j,
      DifferentiableAt ℝ (Function.uncurry Fv)
        (nodeState w e i j, volGrad (liftedGrad liftOp wGrad w) e i j))
    (hFv_face : ∀ e dir isPos q,
      DifferentiableAt ℝ (Function.uncurry Fv)
        (faceLeftState w e dir isPos q,
          faceLeftGrad (liftedGrad liftOp wGrad w) e dir isPos q)) :
    let d := liftedGrad liftOp wGrad w
    HasFDerivAt (nsTotalR1 liftOp wGrad mesh F Fv lam)
      ((dgsemLinearizedCLM mesh (fderiv ℝ F) lam w + nsViscousLinearWCLM mesh Fv w d) +
        (nsViscousLinearDCLM mesh Fv w d).comp (liftedGradDerivCLM liftOp wGrad w)) w := by
  let d := liftedGrad liftOp wGrad w
  let proj (d_idx : Fin 2) (c : Fin m) : (Fin 2 → Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin m → ℝ) d_idx)
  have hd := hasFDerivAt_liftedGrad liftOp wGrad w hwGrad
  have hvol : ∀ idx : VolFluxIdx nE N m,
      ∃ L : (GlobalDof nE N m → ℝ) →L[ℝ] ℝ,
        HasFDerivAt
          (fun w' ↦ Fv (nodeState w' idx.1 idx.2.1 idx.2.2.1)
            (volGrad (liftedGrad liftOp wGrad w') idx.1 idx.2.1 idx.2.2.1)
            idx.2.2.2.1 idx.2.2.2.2) L w ∧
          ∀ δw, L δw =
            fderiv ℝ (fun u ↦ Fv u (volGrad d idx.1 idx.2.1 idx.2.2.1))
              (nodeState w idx.1 idx.2.1 idx.2.2.1)
              (nodeState δw idx.1 idx.2.1 idx.2.2.1) idx.2.2.2.1 idx.2.2.2.2 +
            fderiv ℝ (Fv (nodeState w idx.1 idx.2.1 idx.2.2.1))
              (volGrad d idx.1 idx.2.1 idx.2.2.1)
              (volGrad (liftedGradDerivCLM liftOp wGrad w δw) idx.1 idx.2.1 idx.2.2.1)
              idx.2.2.2.1 idx.2.2.2.2 := by
    rintro ⟨e, i, j, d_idx, c⟩
    let p₀ := (nodeState w e i j, volGrad d e i j)
    have hp := (hasFDerivAt_nodeState w e i j).prodMk ((volGradCLM e i j).hasFDerivAt.comp w hd)
    have hcomp := (proj d_idx c).hasFDerivAt.comp w ((hFv_vol e i j).hasFDerivAt.comp w hp)
    have hinl : HasFDerivAt (fun u ↦ Fv u (volGrad d e i j))
        ((fderiv ℝ (Function.uncurry Fv) p₀).comp
          (ContinuousLinearMap.inl ℝ (Fin m → ℝ) (Fin 2 → Fin mGrad → ℝ)))
        (nodeState w e i j) := by
      have hi : HasFDerivAt (fun u : Fin m → ℝ ↦ (u, volGrad d e i j))
          (ContinuousLinearMap.inl ℝ (Fin m → ℝ) (Fin 2 → Fin mGrad → ℝ)) (nodeState w e i j) :=
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)).congr_fderiv (by ext v <;> simp)
      exact (hFv_vol e i j).hasFDerivAt.comp (nodeState w e i j) hi
    have hinr : HasFDerivAt (Fv (nodeState w e i j))
        ((fderiv ℝ (Function.uncurry Fv) p₀).comp
          (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin 2 → Fin mGrad → ℝ)))
        (volGrad d e i j) := by
      have hi : HasFDerivAt (fun g : Fin 2 → Fin mGrad → ℝ ↦ (nodeState w e i j, g))
          (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin 2 → Fin mGrad → ℝ)) (volGrad d e i j) :=
        ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).congr_fderiv (by ext v <;> simp)
      exact (hFv_vol e i j).hasFDerivAt.comp (volGrad d e i j) hi
    refine ⟨_, hcomp, fun δw ↦ ?_⟩
    simp only [proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, hinl.fderiv, hinr.fderiv, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    have hsplit : (nodeStateCLM e i j δw,
        volGradCLM e i j (liftedGradDerivCLM liftOp wGrad w δw)) =
        (nodeState δw e i j, 0) +
          (0, volGrad (liftedGradDerivCLM liftOp wGrad w δw) e i j) :=
      Prod.ext (by simp [nodeStateCLM_apply])
        (by change volGrad _ e i j = 0 + _; simp)
    rw [hsplit, map_add]
    rfl
  choose Lvol hvol_d hvol_val using hvol
  have hface : ∀ idx : FaceFluxIdx nE N m,
      ∃ L : (GlobalDof nE N m → ℝ) →L[ℝ] ℝ,
        HasFDerivAt
          (fun w' ↦ Fv (faceLeftState w' idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
            (faceLeftGrad (liftedGrad liftOp wGrad w') idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
            idx.2.2.2.2.1 idx.2.2.2.2.2) L w ∧
          ∀ δw, L δw =
            fderiv ℝ (fun u ↦ Fv u (faceLeftGrad d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1))
              (faceLeftState w idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
              (faceLeftState δw idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) idx.2.2.2.2.1 idx.2.2.2.2.2 +
            fderiv ℝ (Fv (faceLeftState w idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1))
              (faceLeftGrad d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
              (faceLeftGrad (liftedGradDerivCLM liftOp wGrad w δw)
                idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
              idx.2.2.2.2.1 idx.2.2.2.2.2 := by
    rintro ⟨e, dir, isPos, q, d_idx, c⟩
    let p₀ := (faceLeftState w e dir isPos q, faceLeftGrad d e dir isPos q)
    have hp := (hasFDerivAt_faceLeftState e dir isPos q w).prodMk
      ((faceLeftGradCLM e dir isPos q).hasFDerivAt.comp w hd)
    have hcomp := (proj d_idx c).hasFDerivAt.comp w ((hFv_face e dir isPos q).hasFDerivAt.comp w hp)
    have hinl : HasFDerivAt (fun u ↦ Fv u (faceLeftGrad d e dir isPos q))
        ((fderiv ℝ (Function.uncurry Fv) p₀).comp
          (ContinuousLinearMap.inl ℝ (Fin m → ℝ) (Fin 2 → Fin mGrad → ℝ)))
        (faceLeftState w e dir isPos q) := by
      have hi : HasFDerivAt (fun u : Fin m → ℝ ↦ (u, faceLeftGrad d e dir isPos q))
          (ContinuousLinearMap.inl ℝ (Fin m → ℝ) (Fin 2 → Fin mGrad → ℝ))
          (faceLeftState w e dir isPos q) :=
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)).congr_fderiv (by ext v <;> simp)
      exact (hFv_face e dir isPos q).hasFDerivAt.comp (faceLeftState w e dir isPos q) hi
    have hinr : HasFDerivAt (Fv (faceLeftState w e dir isPos q))
        ((fderiv ℝ (Function.uncurry Fv) p₀).comp
          (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin 2 → Fin mGrad → ℝ)))
        (faceLeftGrad d e dir isPos q) := by
      have hi : HasFDerivAt (fun g : Fin 2 → Fin mGrad → ℝ ↦ (faceLeftState w e dir isPos q, g))
          (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin 2 → Fin mGrad → ℝ))
          (faceLeftGrad d e dir isPos q) :=
        ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).congr_fderiv (by ext v <;> simp)
      exact (hFv_face e dir isPos q).hasFDerivAt.comp (faceLeftGrad d e dir isPos q) hi
    refine ⟨_, hcomp, fun δw ↦ ?_⟩
    simp only [proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, hinl.fderiv, hinr.fderiv, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    have hsplit : (faceLeftStateCLM e dir isPos q δw,
        faceLeftGradCLM e dir isPos q (liftedGradDerivCLM liftOp wGrad w δw)) =
        (faceLeftState δw e dir isPos q, 0) +
          (0, faceLeftGrad (liftedGradDerivCLM liftOp wGrad w δw) e dir isPos q) :=
      Prod.ext (by simp [faceLeftStateCLM_apply])
        (by change faceLeftGrad _ e dir isPos q = 0 + _; simp)
    rw [hsplit, map_add]
    rfl
  choose Lface hface_d hface_val using hface
  have htot := (hasFDerivAt_dgsemR1 mesh F lam w hF_vol hF_face).add
    ((dgsemViscousDivCLM mesh).hasFDerivAt.comp w
      ((hasFDerivAt_pi.mpr hvol_d).prodMk (hasFDerivAt_pi.mpr hface_d)))
  refine htot.congr_fderiv ?_
  ext δw dof
  have hpair :
      (ContinuousLinearMap.pi Lvol δw, ContinuousLinearMap.pi Lface δw) =
      (fun idx ↦
          fderiv ℝ (fun u ↦ Fv u (volGrad d idx.1 idx.2.1 idx.2.2.1))
            (nodeState w idx.1 idx.2.1 idx.2.2.1)
            (nodeState δw idx.1 idx.2.1 idx.2.2.1) idx.2.2.2.1 idx.2.2.2.2,
       fun idx ↦
          fderiv ℝ (fun u ↦ Fv u (faceLeftGrad d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1))
            (faceLeftState w idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
            (faceLeftState δw idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) idx.2.2.2.2.1 idx.2.2.2.2.2) +
      (fun idx ↦
          fderiv ℝ (Fv (nodeState w idx.1 idx.2.1 idx.2.2.1))
            (volGrad d idx.1 idx.2.1 idx.2.2.1)
            (volGrad (liftedGradDerivCLM liftOp wGrad w δw) idx.1 idx.2.1 idx.2.2.1)
            idx.2.2.2.1 idx.2.2.2.2,
       fun idx ↦
          fderiv ℝ (Fv (faceLeftState w idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1))
            (faceLeftGrad d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
            (faceLeftGrad (liftedGradDerivCLM liftOp wGrad w δw)
              idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
            idx.2.2.2.2.1 idx.2.2.2.2.2) := by
    ext idx
    · exact hvol_val idx δw
    · exact hface_val idx δw
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, Pi.add_apply]
  rw [hpair, (dgsemViscousDivCLM mesh).map_add]
  simp only [nsViscousLinearWCLM, nsViscousLinearDCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, Pi.add_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Exact Fréchet derivative of `nsTotalR2` with respect to `σ`:
`∂R^(2)_{h,tot}/∂σ = ∂R^(2)_h/∂σ + (∂R^(2)_h/∂η)(∂η/∂σ)`. -/
theorem hasFDerivAt_nsTotalR2_sigma {nE N m mGrad : ℕ}
    (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] ViscousGradField nE N mGrad)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ) :
    let d := liftedGrad liftOp wGrad w
    HasFDerivAt (fun s ↦ nsTotalR2 liftOp wGrad mesh F Fv lam w s)
      ((dgsemLinearizedCLM mesh (fderiv ℝ F) lam w + nsViscousLinearWCLM mesh Fv w d) +
        (nsViscousLinearDCLM mesh Fv w d).comp (liftedGradDerivCLM liftOp wGrad w)) σ := by
  let d := liftedGrad liftOp wGrad w
  have h1 : HasFDerivAt (fun s ↦ dgsemR2 mesh F lam w s)
      (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w) σ :=
    (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w).hasFDerivAt
  have h2 : HasFDerivAt (fun s ↦ nsViscousLinearWCLM mesh Fv w d s)
      (nsViscousLinearWCLM mesh Fv w d) σ :=
    (nsViscousLinearWCLM mesh Fv w d).hasFDerivAt
  have h3 : HasFDerivAt (fun s ↦ nsViscousLinearDCLM mesh Fv w d (liftedGradDeriv liftOp wGrad w s))
      ((nsViscousLinearDCLM mesh Fv w d).comp (liftedGradDerivCLM liftOp wGrad w)) σ :=
    ((nsViscousLinearDCLM mesh Fv w d).comp (liftedGradDerivCLM liftOp wGrad w)).hasFDerivAt
  exact (h1.add h2).add h3

/-- **Total Navier–Stokes Jacobian reuse identity (`applications.tex:108–115`)**: the total
`σ`-derivative of `nsTotalR2` equals the total `w`-derivative of `nsTotalR1`:
`∂(R^(2)_h(w, d(w), σ, η(σ, w)))/∂σ = ∂(R^(1)_h(w, d(w)))/∂w`. -/
theorem fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w {nE N m mGrad : ℕ}
    (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] ViscousGradField nE N mGrad)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ)
    (hwGrad : ∀ e i j, DifferentiableAt ℝ wGrad (nodeState w e i j))
    (hF_vol : ∀ e i j, DifferentiableAt ℝ F (nodeState w e i j))
    (hF_face : ∀ e dir isPos q, DifferentiableAt ℝ F (faceLeftState w e dir isPos q))
    (hFv_vol : ∀ e i j,
      DifferentiableAt ℝ (Function.uncurry Fv)
        (nodeState w e i j, volGrad (liftedGrad liftOp wGrad w) e i j))
    (hFv_face : ∀ e dir isPos q,
      DifferentiableAt ℝ (Function.uncurry Fv)
        (faceLeftState w e dir isPos q,
          faceLeftGrad (liftedGrad liftOp wGrad w) e dir isPos q)) :
    fderiv ℝ (fun s ↦ nsTotalR2 liftOp wGrad mesh F Fv lam w s) σ =
      fderiv ℝ (nsTotalR1 liftOp wGrad mesh F Fv lam) w := by
  rw [(hasFDerivAt_nsTotalR2_sigma liftOp wGrad mesh F Fv lam w σ).fderiv,
    (hasFDerivAt_nsTotalR1 liftOp wGrad mesh F Fv lam w hwGrad
      hF_vol hF_face hFv_vol hFv_face).fderiv]

/-- **Exact block Newton Jacobian of the Navier–Stokes extended system
(`applications.tex:108–111`)**: combines `hasFDerivAt_extendedResidual` with `hasFDerivAt_nsTotalR1`
and `hasFDerivAt_nsTotalR2_sigma` so the `(1, 1)`, `(1, 2)`, and `(2, 1)` blocks share the exact
total first-derivative Jacobian `J_tot`. -/
theorem hasFDerivAt_nsExtendedResidual {nE N m mGrad : ℕ}
    (α₁ α₂ dt : ℝ)
    (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] ViscousGradField nE N mGrad)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (b w σ : GlobalDof nE N m → ℝ)
    (hwGrad : ∀ e i j, DifferentiableAt ℝ wGrad (nodeState w e i j))
    (hF_vol : ∀ e i j, DifferentiableAt ℝ F (nodeState w e i j))
    (hF_face : ∀ e dir isPos q, DifferentiableAt ℝ F (faceLeftState w e dir isPos q))
    (hFv_vol : ∀ e i j,
      DifferentiableAt ℝ (Function.uncurry Fv)
        (nodeState w e i j, volGrad (liftedGrad liftOp wGrad w) e i j))
    (hFv_face : ∀ e dir isPos q,
      DifferentiableAt ℝ (Function.uncurry Fv)
        (faceLeftState w e dir isPos q,
          faceLeftGrad (liftedGrad liftOp wGrad w) e dir isPos q))
    (hR₂ : DifferentiableAt ℝ (Function.uncurry (nsTotalR2 liftOp wGrad mesh F Fv lam)) (w, σ)) :
    let E := GlobalDof nE N m → ℝ
    let d := liftedGrad liftOp wGrad w
    let J_tot := (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w + nsViscousLinearWCLM mesh Fv w d) +
      (nsViscousLinearDCLM mesh Fv w d).comp (liftedGradDerivCLM liftOp wGrad w)
    let H_tot := fderiv ℝ (fun u ↦ nsTotalR2 liftOp wGrad mesh F Fv lam u σ) w
    HasFDerivAt
      (fun x : E × E ↦ extendedResidual α₁ α₂ dt
        (nsTotalR1 liftOp wGrad mesh F Fv lam) (nsTotalR2 liftOp wGrad mesh F Fv lam) b x.1 x.2)
      ((ContinuousLinearMap.fst ℝ E E - (α₁ * dt) • J_tot.comp (ContinuousLinearMap.fst ℝ E E) +
          (α₂ * dt ^ 2 / 2) • (H_tot.comp (ContinuousLinearMap.fst ℝ E E) +
            J_tot.comp (ContinuousLinearMap.snd ℝ E E))).prod
        (ContinuousLinearMap.snd ℝ E E - J_tot.comp (ContinuousLinearMap.fst ℝ E E)))
      (w, σ) := by
  let E := GlobalDof nE N m → ℝ
  let d := liftedGrad liftOp wGrad w
  let J_tot := (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w + nsViscousLinearWCLM mesh Fv w d) +
    (nsViscousLinearDCLM mesh Fv w d).comp (liftedGradDerivCLM liftOp wGrad w)
  let H_tot := fderiv ℝ (fun u ↦ nsTotalR2 liftOp wGrad mesh F Fv lam u σ) w
  let D₂ := fderiv ℝ (Function.uncurry (nsTotalR2 liftOp wGrad mesh F Fv lam)) (w, σ)
  have hInl : HasFDerivAt (fun u : E ↦ nsTotalR2 liftOp wGrad mesh F Fv lam u σ)
      (D₂.comp (ContinuousLinearMap.inl ℝ E E)) w :=
    hR₂.hasFDerivAt.comp (f := fun u : E ↦ (u, σ)) w (hasFDerivAt_prodMk_left w σ)
  have hD₂_inl : D₂.comp (ContinuousLinearMap.inl ℝ E E) = H_tot := hInl.fderiv.symm
  have hD₂_inr : D₂.comp (ContinuousLinearMap.inr ℝ E E) = J_tot :=
    (hR₂.hasFDerivAt.comp σ (hasFDerivAt_prodMk_right w σ)).unique
      (hasFDerivAt_nsTotalR2_sigma liftOp wGrad mesh F Fv lam w σ)
  have hD₂_eq : D₂ = H_tot.coprod J_tot := by
    calc D₂ = D₂.comp (ContinuousLinearMap.id ℝ (E × E)) := D₂.comp_id.symm
      _ = D₂.comp ((ContinuousLinearMap.inl ℝ E E).coprod (ContinuousLinearMap.inr ℝ E E)) := by
        rw [ContinuousLinearMap.coprod_inl_inr]
      _ = (D₂.comp (ContinuousLinearMap.inl ℝ E E)).coprod
            (D₂.comp (ContinuousLinearMap.inr ℝ E E)) :=
        ContinuousLinearMap.comp_coprod _ _ _
      _ = H_tot.coprod J_tot := by rw [hD₂_inl, hD₂_inr]
  have hR₂' : HasFDerivAt (Function.uncurry (nsTotalR2 liftOp wGrad mesh F Fv lam))
      (H_tot.coprod J_tot) (w, σ) :=
    hD₂_eq ▸ hR₂.hasFDerivAt
  exact hasFDerivAt_extendedResidual α₁ α₂ dt (nsTotalR1 liftOp wGrad mesh F Fv lam)
    (nsTotalR2 liftOp wGrad mesh F Fv lam) b w σ
    (hasFDerivAt_nsTotalR1 liftOp wGrad mesh F Fv lam w hwGrad hF_vol hF_face hFv_vol hFv_face)
    hR₂'

private lemma contDiffAt_nsWGrad (γ eps : ℝ) {w : Fin 4 → ℝ} (hw0 : w 0 ≠ 0) :
    ContDiffAt ℝ 2 (nsWGrad γ eps) w := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun u : Fin 4 → ℝ ↦ u i) w :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.contDiffAt
  have hp : ContDiffAt ℝ 2 (eulerPressure γ eps) w := contDiffAt_eulerPressure γ eps hw0
  rw [contDiffAt_pi]
  intro k
  fin_cases k
  · exact (hc 1).fun_div (hc 0) hw0
  · exact (hc 2).fun_div (hc 0) hw0
  · have hT : (fun u : Fin 4 → ℝ ↦ idealGasTemp γ eps u) =
        fun u ↦ (eulerPressure γ eps u / u 0) * (specificGasConstant γ eps)⁻¹ := by
      ext u
      change eulerPressure γ eps u / (u 0 * specificGasConstant γ eps) = _
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    change ContDiffAt ℝ 2 (fun u : Fin 4 → ℝ ↦ idealGasTemp γ eps u) w
    rw [hT]
    exact (hp.fun_div (hc 0) hw0).mul contDiffAt_const

private lemma contDiffAt_uncurry_nsViscousFlux2D (γ eps μ pr : ℝ) {w : Fin 4 → ℝ}
    (hw0 : w 0 ≠ 0) (d : Fin 2 → Fin 3 → ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (nsViscousFlux2D γ eps μ pr)) (w, d) := by
  have hw : ∀ i : Fin 4,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.1 i) (w, d) :=
    fun i ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.comp
      contDiff_fst).contDiffAt
  have hd : ∀ (a : Fin 2) (b : Fin 3),
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.2 a b) (w, d) :=
    fun a b ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 3 → ℝ) a).contDiff.comp
        contDiff_snd)).contDiffAt
  have hdv : ∀ a b : Fin 2,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.2 b ⟨a.val, by omega⟩)
        (w, d) :=
    fun a b ↦ hd b ⟨a.val, by omega⟩
  have htau : ∀ i j : Fin 2, ContDiffAt ℝ 2
      (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦
        viscousStressTensor2D μ (fun a b ↦ p.2 b ⟨a.val, by omega⟩) i j) (w, d) := by
    intro i j
    change ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦
        μ * (p.2 j ⟨i.val, by omega⟩ + p.2 i ⟨j.val, by omega⟩ -
          if i = j then (2 / 3 : ℝ) * (p.2 0 ⟨0, by omega⟩ + p.2 1 ⟨1, by omega⟩) else 0))
      (w, d)
    split_ifs
    · exact contDiffAt_const.mul
        (((hdv i j).add (hdv j i)).sub (contDiffAt_const.mul ((hdv 0 0).add (hdv 1 1))))
    · exact contDiffAt_const.mul (((hdv i j).add (hdv j i)).sub contDiffAt_const)
  have hv0 : ContDiffAt ℝ 2
      (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.1 1 / p.1 0) (w, d) :=
    (hw 1).fun_div (hw 0) hw0
  have hv1 : ContDiffAt ℝ 2
      (fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ) ↦ p.1 2 / p.1 0) (w, d) :=
    (hw 2).fun_div (hw 0) hw0
  rw [contDiffAt_pi]
  intro dir
  rw [contDiffAt_pi]
  intro c
  fin_cases c
  · exact contDiffAt_const
  · exact htau dir 0
  · exact htau dir 1
  · exact (((htau dir 0).mul hv0).add ((htau dir 1).mul hv1)).add (contDiffAt_const.mul (hd dir 2))

private lemma differentiableAt_fderiv_apply {E A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : A → B} (L₁ L₂ : E → A) (w σ : E)
    (hG : ContDiffAt ℝ 2 G (L₁ w))
    (hL₁ : DifferentiableAt ℝ L₁ w) (hL₂ : DifferentiableAt ℝ L₂ σ) :
    DifferentiableAt ℝ (fun p : E × E ↦ fderiv ℝ G (L₁ p.1) (L₂ p.2)) (w, σ) := by
  have hDG : DifferentiableAt ℝ (fderiv ℝ G) (L₁ w) :=
    (hG.fderiv_right one_add_one_eq_two.le).differentiableAt one_ne_zero
  have h1 : DifferentiableAt ℝ (fun p : E × E ↦ fderiv ℝ G (L₁ p.1)) (w, σ) :=
    hDG.comp (f := fun p : E × E ↦ L₁ p.1) (w, σ) (hL₁.comp (f := Prod.fst) (w, σ)
      differentiableAt_fst)
  have h2 : DifferentiableAt ℝ (fun p : E × E ↦ L₂ p.2) (w, σ) :=
    hL₂.comp (f := Prod.snd) (w, σ) differentiableAt_snd
  exact h1.clm_apply h2

private lemma differentiableAt_fderiv_uncurry_left_apply {E A B C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Fv : A → B → C} (x : E → A) (g : E → B) (y : E × E → A) {w σ : E}
    (hFv : ContDiffAt ℝ 2 (Function.uncurry Fv) (x w, g w))
    (hx : DifferentiableAt ℝ x w) (hg : DifferentiableAt ℝ g w)
    (hy : DifferentiableAt ℝ y (w, σ)) :
    DifferentiableAt ℝ (fun p : E × E ↦ fderiv ℝ (fun u ↦ Fv u (g p.1)) (x p.1) (y p))
      (w, σ) := by
  have hPair : DifferentiableAt ℝ (fun p : E × E ↦ (x p.1, g p.1)) (w, σ) :=
    (hx.comp (f := Prod.fst) (w, σ) differentiableAt_fst).prodMk
      (hg.comp (f := Prod.fst) (w, σ) differentiableAt_fst)
  have hEv : ∀ᶠ p : E × E in nhds (w, σ),
      DifferentiableAt ℝ (Function.uncurry Fv) (x p.1, g p.1) :=
    (hPair.continuousAt.tendsto.eventually (hFv.eventually (by simp))).mono fun p hp ↦
      hp.differentiableAt (by simp)
  have hEq : (fun p : E × E ↦ fderiv ℝ (fun u ↦ Fv u (g p.1)) (x p.1) (y p)) =ᶠ[nhds (w, σ)]
      (fun p : E × E ↦ fderiv ℝ (Function.uncurry Fv) (x p.1, g p.1) (y p, 0)) := by
    refine hEv.mono fun p hp ↦ ?_
    have hd : HasFDerivAt (fun u ↦ Fv u (g p.1))
        ((fderiv ℝ (Function.uncurry Fv) (x p.1, g p.1)).comp (ContinuousLinearMap.inl ℝ A B))
        (x p.1) :=
      hp.hasFDerivAt.comp (f := fun u : A ↦ (u, g p.1)) (x p.1)
        (hasFDerivAt_prodMk_left (x p.1) (g p.1))
    change (fderiv ℝ (fun u ↦ Fv u (g p.1)) (x p.1)) (y p) = _
    rw [hd.fderiv]
    rfl
  have hDF : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry Fv)) (x w, g w) :=
    (hFv.fderiv_right one_add_one_eq_two.le).differentiableAt one_ne_zero
  have h1 : DifferentiableAt ℝ (fun p : E × E ↦ fderiv ℝ (Function.uncurry Fv) (x p.1, g p.1))
      (w, σ) :=
    hDF.comp (f := fun p : E × E ↦ (x p.1, g p.1)) (w, σ) hPair
  have hDiff : DifferentiableAt ℝ
      (fun p : E × E ↦ fderiv ℝ (Function.uncurry Fv) (x p.1, g p.1) (y p, (0 : B))) (w, σ) :=
    h1.clm_apply (hy.prodMk (differentiableAt_const (0 : B)))
  exact hDiff.congr_of_eventuallyEq hEq

private lemma differentiableAt_fderiv_uncurry_right_apply {E A B C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Fv : A → B → C} (x : E → A) (g : E → B) (z : E × E → B) {w σ : E}
    (hFv : ContDiffAt ℝ 2 (Function.uncurry Fv) (x w, g w))
    (hx : DifferentiableAt ℝ x w) (hg : DifferentiableAt ℝ g w)
    (hz : DifferentiableAt ℝ z (w, σ)) :
    DifferentiableAt ℝ (fun p : E × E ↦ fderiv ℝ (Fv (x p.1)) (g p.1) (z p)) (w, σ) := by
  have hPair : DifferentiableAt ℝ (fun p : E × E ↦ (x p.1, g p.1)) (w, σ) :=
    (hx.comp (f := Prod.fst) (w, σ) differentiableAt_fst).prodMk
      (hg.comp (f := Prod.fst) (w, σ) differentiableAt_fst)
  have hEv : ∀ᶠ p : E × E in nhds (w, σ),
      DifferentiableAt ℝ (Function.uncurry Fv) (x p.1, g p.1) :=
    (hPair.continuousAt.tendsto.eventually (hFv.eventually (by simp))).mono fun p hp ↦
      hp.differentiableAt (by simp)
  have hEq : (fun p : E × E ↦ fderiv ℝ (Fv (x p.1)) (g p.1) (z p)) =ᶠ[nhds (w, σ)]
      (fun p : E × E ↦ fderiv ℝ (Function.uncurry Fv) (x p.1, g p.1) (0, z p)) := by
    refine hEv.mono fun p hp ↦ ?_
    have hd : HasFDerivAt (Fv (x p.1))
        ((fderiv ℝ (Function.uncurry Fv) (x p.1, g p.1)).comp (ContinuousLinearMap.inr ℝ A B))
        (g p.1) :=
      hp.hasFDerivAt.comp (f := fun v : B ↦ (x p.1, v)) (g p.1)
        (hasFDerivAt_prodMk_right (x p.1) (g p.1))
    change (fderiv ℝ (Fv (x p.1)) (g p.1)) (z p) = _
    rw [hd.fderiv]
    rfl
  have hDF : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry Fv)) (x w, g w) :=
    (hFv.fderiv_right one_add_one_eq_two.le).differentiableAt one_ne_zero
  have h1 : DifferentiableAt ℝ (fun p : E × E ↦ fderiv ℝ (Function.uncurry Fv) (x p.1, g p.1))
      (w, σ) :=
    hDF.comp (f := fun p : E × E ↦ (x p.1, g p.1)) (w, σ) hPair
  have hDiff : DifferentiableAt ℝ
      (fun p : E × E ↦ fderiv ℝ (Function.uncurry Fv) (x p.1, g p.1) ((0 : A), z p)) (w, σ) :=
    h1.clm_apply ((differentiableAt_const (0 : A)).prodMk hz)
  exact hDiff.congr_of_eventuallyEq hEq

private lemma differentiableAt_uncurry_dgsemR2 {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ)
    (hF_vol : ∀ e i j, ContDiffAt ℝ 2 F (nodeState w e i j))
    (hF_face : ∀ e dir isPos q, ContDiffAt ℝ 2 F (faceLeftState w e dir isPos q)) :
    DifferentiableAt ℝ (fun p : (GlobalDof nE N m → ℝ) × (GlobalDof nE N m → ℝ) ↦
      dgsemR2 mesh F lam p.1 p.2) (w, σ) := by
  let E := GlobalDof nE N m → ℝ
  let proj (d : Fin 2) (c : Fin m) : (Fin 2 → Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin m → ℝ) d)
  rw [differentiableAt_pi]
  rintro ⟨e, i, j, c⟩
  let ξ := glRefNodes N
  let ω := glRefWeights N
  let Dhat := collocDiffMatrix ξ ω
  have hcf : ∀ (dir : Fin 2) (ii jj : Fin (N + 1)),
      DifferentiableAt ℝ (fun p : E × E ↦
        contraLinearizedFlux mesh (fderiv ℝ F) p.1 p.2 e dir ii jj c) (w, σ) := by
    intro dir ii jj
    have hDF := differentiableAt_fderiv_apply (nodeStateCLM e ii jj) (nodeStateCLM e ii jj) w σ
      (hF_vol e ii jj) (nodeStateCLM e ii jj).differentiableAt
      (nodeStateCLM e ii jj).differentiableAt
    exact DifferentiableAt.fun_sum fun d _ ↦
      ((proj d c).differentiableAt.comp (w, σ) hDF).const_mul (mesh.metric e dir ii jj d)
  have hlf : ∀ (dir : Fin 2) (isPos : Bool) (q : Fin (N + 1)),
      DifferentiableAt ℝ (fun p : E × E ↦ dgsemLinearizedFlux (fderiv ℝ F) lam
        (faceLeftState p.1 e dir isPos q) (faceRightState mesh p.1 e dir isPos q)
        (faceLeftState p.2 e dir isPos q) (faceRightState mesh p.2 e dir isPos q)
        (mesh.normal e dir isPos q) c) (w, σ) := by
    intro dir isPos q
    let partner := mesh.partner e dir isPos q
    have hL := differentiableAt_fderiv_apply (faceLeftStateCLM e dir isPos q)
      (faceLeftStateCLM e dir isPos q) w σ (hF_face e dir isPos q)
      (faceLeftStateCLM e dir isPos q).differentiableAt
      (faceLeftStateCLM e dir isPos q).differentiableAt
    have hR := differentiableAt_fderiv_apply (faceRightStateCLM mesh e dir isPos q)
      (faceRightStateCLM mesh e dir isPos q) w σ
      (hF_face partner.1 partner.2.1 partner.2.2.1 partner.2.2.2)
      (faceRightStateCLM mesh e dir isPos q).differentiableAt
      (faceRightStateCLM mesh e dir isPos q).differentiableAt
    have havg : DifferentiableAt ℝ (fun p : E × E ↦ (1 / 2 : ℝ) * ∑ d : Fin 2,
        (fderiv ℝ F (faceLeftState p.1 e dir isPos q) (faceLeftState p.2 e dir isPos q) d c +
          fderiv ℝ F (faceRightState mesh p.1 e dir isPos q)
            (faceRightState mesh p.2 e dir isPos q) d c) *
          mesh.normal e dir isPos q d) (w, σ) :=
      (DifferentiableAt.fun_sum fun d _ ↦
        (((proj d c).differentiableAt.comp (w, σ) hL).fun_add
          ((proj d c).differentiableAt.comp (w, σ) hR)).mul_const
            (mesh.normal e dir isPos q d)).const_mul (1 / 2 : ℝ)
    let lamCLM : (Fin m → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ({ toFun := fun v ↦ Matrix.mulVec (lam (mesh.normal e dir isPos q)) v c
         map_add' := fun u₁ u₂ ↦ by rw [Matrix.mulVec_add, Pi.add_apply]
         map_smul' := fun a u ↦ by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; rfl } :
        (Fin m → ℝ) →ₗ[ℝ] ℝ)
    have hdiss : DifferentiableAt ℝ (fun p : E × E ↦ Matrix.mulVec (lam (mesh.normal e dir isPos q))
        (faceLeftState p.2 e dir isPos q - faceRightState mesh p.2 e dir isPos q) c) (w, σ) :=
      lamCLM.differentiableAt.comp (w, σ)
        ((faceLeftStateCLM e dir isPos q -
          faceRightStateCLM mesh e dir isPos q).differentiableAt.comp (w, σ)
            differentiableAt_snd)
    exact havg.fun_add hdiss
  have hv1 : DifferentiableAt ℝ (fun p : E × E ↦ ∑ l : Fin (N + 1),
      Dhat i l * contraLinearizedFlux mesh (fderiv ℝ F) p.1 p.2 e 0 l j c) (w, σ) :=
    DifferentiableAt.fun_sum fun l _ ↦ (hcf 0 l j).const_mul (Dhat i l)
  have hv2 : DifferentiableAt ℝ (fun p : E × E ↦ ∑ μ : Fin (N + 1),
      Dhat j μ * contraLinearizedFlux mesh (fderiv ℝ F) p.1 p.2 e 1 i μ c) (w, σ) :=
    DifferentiableAt.fun_sum fun μ _ ↦ (hcf 1 i μ).const_mul (Dhat j μ)
  have hsP1 := ((hlf 0 true j).mul_const (mesh.surfElem e 0 true j)).mul_const
    (scaledLagrange ξ ω i 1)
  have hsN1 := ((hlf 0 false j).mul_const (mesh.surfElem e 0 false j)).mul_const
    (scaledLagrange ξ ω i (-1))
  have hsP2 := ((hlf 1 true i).mul_const (mesh.surfElem e 1 true i)).mul_const
    (scaledLagrange ξ ω j 1)
  have hsN2 := ((hlf 1 false i).mul_const (mesh.surfElem e 1 false i)).mul_const
    (scaledLagrange ξ ω j (-1))
  exact (((hv1.fun_add (hsP1.fun_add hsN1)).fun_add hv2).fun_add
    (hsP2.fun_add hsN2)).const_mul (-(mesh.jGeo e i j)⁻¹)

private theorem differentiableAt_uncurry_nsTotalR2 {nE N m mGrad : ℕ}
    (liftOp : (GlobalDof nE N mGrad → ℝ) →L[ℝ] ViscousGradField nE N mGrad)
    (wGrad : (Fin m → ℝ) → Fin mGrad → ℝ)
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (Fv : (Fin m → ℝ) → (Fin 2 → Fin mGrad → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ)
    (hwGrad : ∀ e i j, ContDiffAt ℝ 2 wGrad (nodeState w e i j))
    (hF_vol : ∀ e i j, ContDiffAt ℝ 2 F (nodeState w e i j))
    (hF_face : ∀ e dir isPos q, ContDiffAt ℝ 2 F (faceLeftState w e dir isPos q))
    (hFv_vol : ∀ e i j,
      ContDiffAt ℝ 2 (Function.uncurry Fv)
        (nodeState w e i j, volGrad (liftedGrad liftOp wGrad w) e i j))
    (hFv_face : ∀ e dir isPos q,
      ContDiffAt ℝ 2 (Function.uncurry Fv)
        (faceLeftState w e dir isPos q,
          faceLeftGrad (liftedGrad liftOp wGrad w) e dir isPos q)) :
    DifferentiableAt ℝ (Function.uncurry (nsTotalR2 liftOp wGrad mesh F Fv lam)) (w, σ) := by
  let E := GlobalDof nE N m → ℝ
  let proj (d_idx : Fin 2) (c : Fin m) : (Fin 2 → Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin m → ℝ) d_idx)
  have hlift : DifferentiableAt ℝ (liftedGrad liftOp wGrad) w :=
    (hasFDerivAt_liftedGrad liftOp wGrad w fun e i j ↦
      (hwGrad e i j).differentiableAt (by simp)).differentiableAt
  have hliftDeriv :
      DifferentiableAt ℝ (fun p : E × E ↦ liftedGradDeriv liftOp wGrad p.1 p.2) (w, σ) := by
    refine liftOp.differentiableAt.comp (w, σ) (differentiableAt_pi.mpr fun idx ↦ ?_)
    have hD := differentiableAt_fderiv_apply
      (nodeStateCLM idx.1 idx.2.1 idx.2.2.1) (nodeStateCLM idx.1 idx.2.1 idx.2.2.1) w σ
      (hwGrad idx.1 idx.2.1 idx.2.2.1)
      (nodeStateCLM idx.1 idx.2.1 idx.2.2.1).differentiableAt
      (nodeStateCLM idx.1 idx.2.1 idx.2.2.1).differentiableAt
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin mGrad ↦ ℝ)
      idx.2.2.2).differentiableAt.comp (w, σ) hD
  have h1 := differentiableAt_uncurry_dgsemR2 mesh F lam w σ hF_vol hF_face
  have h2 : DifferentiableAt ℝ (fun p : E × E ↦
      nsViscousLinearWCLM mesh Fv p.1 (liftedGrad liftOp wGrad p.1) p.2) (w, σ) := by
    refine (dgsemViscousDivCLM mesh).differentiableAt.comp (w, σ)
      ((differentiableAt_pi.mpr fun idx ↦ ?_).prodMk
        (differentiableAt_pi.mpr fun idx ↦ ?_))
    · have hD := differentiableAt_fderiv_uncurry_left_apply
        (nodeStateCLM idx.1 idx.2.1 idx.2.2.1)
        (fun u ↦ volGrad (liftedGrad liftOp wGrad u) idx.1 idx.2.1 idx.2.2.1)
        (fun p : E × E ↦ nodeState p.2 idx.1 idx.2.1 idx.2.2.1)
        (hFv_vol idx.1 idx.2.1 idx.2.2.1)
        (nodeStateCLM idx.1 idx.2.1 idx.2.2.1).differentiableAt
        ((volGradCLM idx.1 idx.2.1 idx.2.2.1).differentiableAt.comp w hlift)
        ((nodeStateCLM idx.1 idx.2.1 idx.2.2.1).differentiableAt.comp (w, σ) differentiableAt_snd)
      exact (proj idx.2.2.2.1 idx.2.2.2.2).differentiableAt.comp (w, σ) hD
    · have hD := differentiableAt_fderiv_uncurry_left_apply
        (faceLeftStateCLM idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
        (fun u ↦ faceLeftGrad (liftedGrad liftOp wGrad u) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
        (fun p : E × E ↦ faceLeftState p.2 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
        (hFv_face idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
        (faceLeftStateCLM idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1).differentiableAt
        ((faceLeftGradCLM idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1).differentiableAt.comp w hlift)
        ((faceLeftStateCLM idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1).differentiableAt.comp (w, σ)
          differentiableAt_snd)
      exact (proj idx.2.2.2.2.1 idx.2.2.2.2.2).differentiableAt.comp (w, σ) hD
  have h3 : DifferentiableAt ℝ (fun p : E × E ↦
      nsViscousLinearDCLM mesh Fv p.1 (liftedGrad liftOp wGrad p.1)
        (liftedGradDeriv liftOp wGrad p.1 p.2)) (w, σ) := by
    refine (dgsemViscousDivCLM mesh).differentiableAt.comp (w, σ)
      ((differentiableAt_pi.mpr fun idx ↦ ?_).prodMk
        (differentiableAt_pi.mpr fun idx ↦ ?_))
    · have hD := differentiableAt_fderiv_uncurry_right_apply
        (nodeStateCLM idx.1 idx.2.1 idx.2.2.1)
        (fun u ↦ volGrad (liftedGrad liftOp wGrad u) idx.1 idx.2.1 idx.2.2.1)
        (fun p : E × E ↦ volGrad (liftedGradDeriv liftOp wGrad p.1 p.2) idx.1 idx.2.1 idx.2.2.1)
        (hFv_vol idx.1 idx.2.1 idx.2.2.1)
        (nodeStateCLM idx.1 idx.2.1 idx.2.2.1).differentiableAt
        ((volGradCLM idx.1 idx.2.1 idx.2.2.1).differentiableAt.comp w hlift)
        ((volGradCLM idx.1 idx.2.1 idx.2.2.1).differentiableAt.comp (w, σ) hliftDeriv)
      exact (proj idx.2.2.2.1 idx.2.2.2.2).differentiableAt.comp (w, σ) hD
    · have hD := differentiableAt_fderiv_uncurry_right_apply
        (faceLeftStateCLM idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
        (fun u ↦ faceLeftGrad (liftedGrad liftOp wGrad u) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
        (fun p : E × E ↦
          faceLeftGrad (liftedGradDeriv liftOp wGrad p.1 p.2) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
        (hFv_face idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)
        (faceLeftStateCLM idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1).differentiableAt
        ((faceLeftGradCLM idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1).differentiableAt.comp w hlift)
        ((faceLeftGradCLM idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1).differentiableAt.comp (w, σ)
          hliftDeriv)
      exact (proj idx.2.2.2.2.1 idx.2.2.2.2.2).differentiableAt.comp (w, σ) hD
  exact (h1.fun_add h2).fun_add h3

/-- Physical Navier–Stokes instantiation of `hasFDerivAt_nsDgsemR1_w` at any volume- and
face-positive-density state `w`. -/
theorem hasFDerivAt_nsDgsemR1_w_navierStokes {nE N : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N) (γ eps μ pr : ℝ)
    (w : GlobalDof nE N 4 → ℝ) (d : ViscousGradField nE N 3)
    (hρ_vol : ∀ e i j, w (e, i, j, 0) ≠ 0)
    (hρ_face : ∀ e dir isPos q, faceLeftState w e dir isPos q 0 ≠ 0) :
    HasFDerivAt
      (fun w' ↦ nsDgsemR1 mesh (eulerFlux γ eps) (nsViscousFlux2D γ eps μ pr)
        (eulerLam eps) w' d)
      (dgsemLinearizedCLM mesh (fderiv ℝ (eulerFlux γ eps)) (eulerLam eps) w +
        nsViscousLinearWCLM mesh (nsViscousFlux2D γ eps μ pr) w d) w :=
  hasFDerivAt_nsDgsemR1_w mesh (eulerFlux γ eps) (nsViscousFlux2D γ eps μ pr) (eulerLam eps) w d
    (fun e i j ↦ differentiableAt_eulerFlux γ eps (hρ_vol e i j))
    (fun e dir isPos q ↦ differentiableAt_eulerFlux γ eps (hρ_face e dir isPos q))
    (fun e i j ↦ differentiableAt_nsViscousFlux2D_w γ eps μ pr (hρ_vol e i j) (volGrad d e i j))
    (fun e dir isPos q ↦
      differentiableAt_nsViscousFlux2D_w γ eps μ pr (hρ_face e dir isPos q)
        (faceLeftGrad d e dir isPos q))

/-- Physical Navier–Stokes instantiation of `hasFDerivAt_nsTotalR1` with `br2FullLiftingCLM` at
any volume- and face-positive-density state `w`. -/
theorem hasFDerivAt_nsTotalR1_navierStokes {nE N : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N) (γ eps μ pr ηBR2 : ℝ)
    (w : GlobalDof nE N 4 → ℝ)
    (hρ_vol : ∀ e i j, w (e, i, j, 0) ≠ 0)
    (hρ_face : ∀ e dir isPos q, faceLeftState w e dir isPos q 0 ≠ 0) :
    let liftOp := br2FullLiftingCLM (mGrad := 3) mesh ηBR2
    let d := liftedGrad liftOp (nsWGrad γ eps) w
    HasFDerivAt
      (nsTotalR1 liftOp (nsWGrad γ eps) mesh (eulerFlux γ eps)
        (nsViscousFlux2D γ eps μ pr) (eulerLam eps))
      ((dgsemLinearizedCLM mesh (fderiv ℝ (eulerFlux γ eps)) (eulerLam eps) w +
          nsViscousLinearWCLM mesh (nsViscousFlux2D γ eps μ pr) w d) +
        (nsViscousLinearDCLM mesh (nsViscousFlux2D γ eps μ pr) w d).comp
          (liftedGradDerivCLM liftOp (nsWGrad γ eps) w)) w :=
  hasFDerivAt_nsTotalR1 (br2FullLiftingCLM mesh ηBR2) (nsWGrad γ eps) mesh
    (eulerFlux γ eps) (nsViscousFlux2D γ eps μ pr) (eulerLam eps) w
    (fun e i j ↦ differentiableAt_nsWGrad γ eps (hρ_vol e i j))
    (fun e i j ↦ differentiableAt_eulerFlux γ eps (hρ_vol e i j))
    (fun e dir isPos q ↦ differentiableAt_eulerFlux γ eps (hρ_face e dir isPos q))
    (fun e i j ↦ differentiableAt_uncurry_nsViscousFlux2D γ eps μ pr (hρ_vol e i j) _)
    (fun e dir isPos q ↦
      differentiableAt_uncurry_nsViscousFlux2D γ eps μ pr (hρ_face e dir isPos q) _)

/-- **Physical Navier–Stokes instantiation of `applications.tex:108–115`**: the total
`σ`-derivative of `nsTotalR2` equals the total `w`-derivative of `nsTotalR1` for `eulerFlux`,
`nsViscousFlux2D`, `nsWGrad`, `eulerLam`, and `br2FullLiftingCLM mesh ηBR2` at any volume- and
face-positive-density state `w`. -/
theorem fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w_navierStokes {nE N : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N) (γ eps μ pr ηBR2 : ℝ)
    (w σ : GlobalDof nE N 4 → ℝ)
    (hρ_vol : ∀ e i j, w (e, i, j, 0) ≠ 0)
    (hρ_face : ∀ e dir isPos q, faceLeftState w e dir isPos q 0 ≠ 0) :
    let liftOp := br2FullLiftingCLM (mGrad := 3) mesh ηBR2
    fderiv ℝ (fun s ↦ nsTotalR2 liftOp (nsWGrad γ eps) mesh (eulerFlux γ eps)
        (nsViscousFlux2D γ eps μ pr) (eulerLam eps) w s) σ =
      fderiv ℝ (nsTotalR1 liftOp (nsWGrad γ eps) mesh (eulerFlux γ eps)
        (nsViscousFlux2D γ eps μ pr) (eulerLam eps)) w := by
  dsimp only
  rw [(hasFDerivAt_nsTotalR2_sigma (br2FullLiftingCLM mesh ηBR2) (nsWGrad γ eps) mesh
      (eulerFlux γ eps) (nsViscousFlux2D γ eps μ pr) (eulerLam eps) w σ).fderiv,
    (hasFDerivAt_nsTotalR1_navierStokes mesh γ eps μ pr ηBR2 w hρ_vol hρ_face).fderiv]

/-- **Physical Navier–Stokes instantiation of the extended Newton Jacobian
(`applications.tex:108–111`)**: proves `HasFDerivAt` for `extendedResidual` with `nsTotalR1` and
`nsTotalR2` instantiated to `eulerFlux`, `nsViscousFlux2D`, `nsWGrad`, `eulerLam`, and
`br2FullLiftingCLM mesh ηBR2`, assuming only `hρ_vol` and `hρ_face` with zero unproved
differentiability hypotheses. -/
theorem hasFDerivAt_nsExtendedResidual_navierStokes {nE N : ℕ}
    (α₁ α₂ dt : ℝ) (mesh : CurvilinearQuadMesh2D nE N) (γ eps μ pr ηBR2 : ℝ)
    (b w σ : GlobalDof nE N 4 → ℝ)
    (hρ_vol : ∀ e i j, w (e, i, j, 0) ≠ 0)
    (hρ_face : ∀ e dir isPos q, faceLeftState w e dir isPos q 0 ≠ 0) :
    let E := GlobalDof nE N 4 → ℝ
    let liftOp := br2FullLiftingCLM (mGrad := 3) mesh ηBR2
    let d := liftedGrad liftOp (nsWGrad γ eps) w
    let J_tot := (dgsemLinearizedCLM mesh (fderiv ℝ (eulerFlux γ eps)) (eulerLam eps) w +
        nsViscousLinearWCLM mesh (nsViscousFlux2D γ eps μ pr) w d) +
      (nsViscousLinearDCLM mesh (nsViscousFlux2D γ eps μ pr) w d).comp
        (liftedGradDerivCLM liftOp (nsWGrad γ eps) w)
    let H_tot := fderiv ℝ (fun u ↦ nsTotalR2 liftOp (nsWGrad γ eps) mesh (eulerFlux γ eps)
      (nsViscousFlux2D γ eps μ pr) (eulerLam eps) u σ) w
    HasFDerivAt
      (fun x : E × E ↦ extendedResidual α₁ α₂ dt
        (nsTotalR1 liftOp (nsWGrad γ eps) mesh (eulerFlux γ eps)
          (nsViscousFlux2D γ eps μ pr) (eulerLam eps))
        (nsTotalR2 liftOp (nsWGrad γ eps) mesh (eulerFlux γ eps)
          (nsViscousFlux2D γ eps μ pr) (eulerLam eps)) b x.1 x.2)
      ((ContinuousLinearMap.fst ℝ E E - (α₁ * dt) • J_tot.comp (ContinuousLinearMap.fst ℝ E E) +
          (α₂ * dt ^ 2 / 2) • (H_tot.comp (ContinuousLinearMap.fst ℝ E E) +
            J_tot.comp (ContinuousLinearMap.snd ℝ E E))).prod
        (ContinuousLinearMap.snd ℝ E E - J_tot.comp (ContinuousLinearMap.fst ℝ E E)))
      (w, σ) :=
  hasFDerivAt_nsExtendedResidual α₁ α₂ dt (br2FullLiftingCLM mesh ηBR2) (nsWGrad γ eps) mesh
    (eulerFlux γ eps) (nsViscousFlux2D γ eps μ pr) (eulerLam eps) b w σ
    (fun e i j ↦ differentiableAt_nsWGrad γ eps (hρ_vol e i j))
    (fun e i j ↦ differentiableAt_eulerFlux γ eps (hρ_vol e i j))
    (fun e dir isPos q ↦ differentiableAt_eulerFlux γ eps (hρ_face e dir isPos q))
    (fun e i j ↦ differentiableAt_uncurry_nsViscousFlux2D γ eps μ pr (hρ_vol e i j) _)
    (fun e dir isPos q ↦
      differentiableAt_uncurry_nsViscousFlux2D γ eps μ pr (hρ_face e dir isPos q) _)
    (differentiableAt_uncurry_nsTotalR2 (br2FullLiftingCLM mesh ηBR2) (nsWGrad γ eps) mesh
      (eulerFlux γ eps) (nsViscousFlux2D γ eps μ pr) (eulerLam eps) w σ
      (fun e i j ↦ contDiffAt_nsWGrad γ eps (hρ_vol e i j))
      (fun e i j ↦ contDiffAt_eulerFlux γ eps (hρ_vol e i j))
      (fun e dir isPos q ↦ contDiffAt_eulerFlux γ eps (hρ_face e dir isPos q))
      (fun e i j ↦ contDiffAt_uncurry_nsViscousFlux2D γ eps μ pr (hρ_vol e i j) _)
      (fun e dir isPos q ↦
        contDiffAt_uncurry_nsViscousFlux2D γ eps μ pr (hρ_face e dir isPos q) _))

end NavierStokesOperators

end Papers.arxiv_2109_04804
