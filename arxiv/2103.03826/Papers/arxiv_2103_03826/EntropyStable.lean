module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Yan, Sharanjeet Kaur, Jeffery W. Banks,
   Jason E. Hicken, "Entropy-stable discontinuous Galerkin difference methods for hyperbolic
   conservation laws", arXiv:2103.03826 (v1), https://arxiv.org/abs/2103.03826. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2103_03826.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Entropy-Stable DGD Spatial, Temporal, and Linearized Discretizations

Complete proofs of the nonlinear entropy theory, semi-discrete SBP/DGD entropy conservation and
stability, relaxation Runge–Kutta (RRK) midpoint temporal conservation and stability, explicit
forward-Euler coupling, and linearized DGD Jacobian spectral properties for `arXiv:2103.03826v1`:
- Equivalence between Hessian–Jacobian symmetrization and $C^2$ entropy fluxes on open star-convex
  and convex domains, plus continuous 2D chain-rule and integral entropy conservation (§4.1).
- Semi-discrete entropy conservation and stability for diagonal-norm SBP operators (§4.2).
- Kronecker prolongation identities, sequential block flattening, **Theorem 3** (semi-discrete DGD
  entropy stability and conservation), prolongation non-commutativity (Remark 5), and
  conservative-state conversion (Remark 6) (§4.3).
- Implicit-midpoint DGD energy balance, unrelaxed midpoint non-conservation witness, single-step
  and multi-step RRK entropy conservation and stability, and nonlinear Jacobian dependence of the
  forward-Euler DGD residual (Remark 7) (§4.4).
- Positive definiteness and invertibility of $\tilde{\mathsf{M}}$, exact Fréchet linearization of
  DGD operators, generalized eigenvalue equivalence for $\tilde{\mathsf{A}} =
  -\tilde{\mathsf{M}}^{-1} \tilde{\mathsf{J}}$, and nonlinear entropy stability coexisting with
  linear instability at a non-zero baseline state (Remark 10) (§5.5).

## Main declarations

- `Papers.«arxiv-2103.03826».isEntropySymmetrized_of_isEntropyFlux`,
  `exists_contDiffOn_isEntropyFlux_of_isEntropySymmetrized`,
  `exists_isEntropyFlux_of_isEntropySymmetrized`, `entropy_conservation_pointwise_2D`,
  `entropy_conservation_integral_2D`.
- `Papers.«arxiv-2103.03826».IsEntropyConservativeSBP.isEntropyStableSBP`,
  `sysNormMatrix_diagonal_dotProduct`, `sbp_semidiscrete_entropy_conservation`,
  `sbp_semidiscrete_entropy_stability`.
- `Papers.«arxiv-2103.03826».prolongedEntropyNode_eq_sum`, `dgd_semidiscrete_entropy_eq1`,
  `hasDerivAt_dgdGlobalEntropy`, `dgd_semidiscrete_entropy_stable`,
  `dgd_semidiscrete_entropy_conservative`, `exists_prolongation_entropyVar_noncommute`,
  `dgd_semidiscrete_entropy_stable_of_consState`,
  `dgd_semidiscrete_entropy_conservative_of_consState`.
- `Papers.«arxiv-2103.03826».exists_midpoint_entropy_mismatch`, `rrkResidual_zero`,
  `dgdGlobalEntropy_rrkUpdate_sub`, `dgdGlobalEntropy_rrkUpdate_eq_of_isEntropyConservativeSBP`,
  `dgdGlobalEntropy_rrkUpdate_le_of_isEntropyStableSBP`, `dgdGlobalEntropy_rrk_trajectory_le`,
  `dgdGlobalEntropy_rrk_trajectory_eq`, `nodalBlockDiag`, `hasFDerivAt_dgdForwardEulerResidual`,
  `exists_dgdForwardEulerResidual_nonconstant_jacobian`.
- `Papers.«arxiv-2103.03826».posDef_dgdMassJacobian`, `isUnit_dgdMassJacobian`,
  `hasFDerivAt_dgd_spatial_term`, `dgd_linearized_ode_iff`,
  `dgdLinearizedMatrix_mulVec_eq_neg_smul_iff`, `dgdLinearizedMatrix_mulVec_eq_smul_iff`,
  `exists_entropyStable_dgd_linearly_unstable_at_nonzero`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`):
  `\label{sec:entropytheory}`, `\label{eq:cons_law}`, `\label{eq:symmetrize}`,
  `\label{eq:entropy_flux}`, `\label{eq:entropy_cons}`, `\label{def:entropy_dis}`,
  `\label{eq:entropy_cons_dis}`, `\label{eq:entropy_stable_dis}`, `\label{eq:DGD_entstable}`,
  `\label{thm:DGD_entstable}`, `\label{eq:DGD_entstable_eq1}`, `\label{implicit_rrk}`,
  `\label{eq:DGD_midpoint}`, `\label{eq:RRK_update}`, `\label{eq:total_entropy}`,
  `\label{eq:RRK_residual}`, `\label{remark:explicit}`, `template.tex:871-906`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_03826

open MeasureTheory
open scoped Matrix

/-! ### 1. Symmetrizable Conservation Laws and Entropy Fluxes (§4.1, `template.tex:489-520`) -/

private theorem pi_eq_sum_single {s : ℕ} (v : Fin s → ℝ) :
    v = ∑ i : Fin s, v i • Pi.single i (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

private theorem fderiv_scalar_eq_dotProduct {s : ℕ} (g : (Fin s → ℝ) → ℝ) (u v : Fin s → ℝ) :
    fderiv ℝ g u v = scalarGrad g u ⬝ᵥ v := by
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, dotProduct, scalarGrad_apply, mul_comm]

private theorem fderiv_vec_eq_mulVec {s : ℕ} {F : (Fin s → ℝ) → (Fin s → ℝ)} {u : Fin s → ℝ}
    (hF : DifferentiableAt ℝ F u) (v : Fin s → ℝ) :
    fderiv ℝ F u v = vecJacobian F u *ᵥ v := by
  ext i; let pr : (Fin s → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hi : fderiv ℝ (pr ∘ F) u = pr.comp (fderiv ℝ F u) :=
    (pr.hasFDerivAt.comp u hF.hasFDerivAt).fderiv
  have hfn : (fun w ↦ F w i) = pr ∘ F := rfl
  have hrow : ∑ j : Fin s, fderiv ℝ (fun w ↦ F w i) u (Pi.single j 1) * v j =
      fderiv ℝ (fun w ↦ F w i) u v := by
    rw [fderiv_scalar_eq_dotProduct]; simp [dotProduct, scalarGrad_apply]
  rw [Matrix.mulVec, dotProduct]; simp only [vecJacobian_apply]; rw [hrow, hfn, hi]; rfl

private theorem scalarHessian_eq_sndFDeriv {s : ℕ} {g : (Fin s → ℝ) → ℝ} {u : Fin s → ℝ}
    (hg : ContDiffAt ℝ 2 g u) (i j : Fin s) :
    scalarHessian g u i j = fderiv ℝ (fderiv ℝ g) u (Pi.single j 1) (Pi.single i 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) u :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  let ev : ((Fin s → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  have hcomp := ev.hasFDerivAt.comp u hdf.hasFDerivAt
  have hfn : (fun v ↦ scalarGrad g v i) = ev ∘ fderiv ℝ g := by ext v; rw [scalarGrad_apply]; rfl
  rw [scalarHessian_apply, hfn, hcomp.fderiv]; rfl

/-- Symmetry of the Hessian matrix $\nabla^2 \mathcal{S}(u)$ (`template.tex:503`). -/
theorem scalarHessian_transpose {s : ℕ} {S : (Fin s → ℝ) → ℝ} {u : Fin s → ℝ}
    (hS : ContDiffAt ℝ 2 S u) : (scalarHessian S u)ᵀ = scalarHessian S u := by
  ext i j; rw [Matrix.transpose_apply, scalarHessian_eq_sndFDeriv hS, scalarHessian_eq_sndFDeriv hS]
  exact (hS.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private theorem contDiffOn_scalarGrad_coord {s : ℕ} {𝒟 : Set (Fin s → ℝ)} (h𝒟 : IsOpen 𝒟)
    {g : (Fin s → ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g 𝒟) (i : Fin s) :
    ContDiffOn ℝ 1 (fun u ↦ scalarGrad g u i) 𝒟 := by
  have hf := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : ℕ∞)) h𝒟).mp hg).2.2
  let ev : ((Fin s → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  exact (ev.contDiff.comp_contDiffOn hf).congr fun u _ ↦ by simp [ev, scalarGrad_apply]

private theorem contDiffOn_proj_comp {s : ℕ} {𝒟 : Set (Fin s → ℝ)} {n : WithTop ℕ∞}
    {F : (Fin s → ℝ) → (Fin s → ℝ)} (hF : ContDiffOn ℝ n F 𝒟) (k : Fin s) :
    ContDiffOn ℝ n (fun w ↦ F w k) 𝒟 :=
  ((ContinuousLinearMap.proj (R := ℝ) k).contDiff.comp_contDiffOn hF).congr fun _ _ ↦ rfl

private theorem vecJacobian_flux_grad_curl {s : ℕ} {𝒟 : Set (Fin s → ℝ)} (h𝒟 : IsOpen 𝒟)
    {S : (Fin s → ℝ) → ℝ} {F : (Fin s → ℝ) → (Fin s → ℝ)}
    (hS : ContDiffOn ℝ 2 S 𝒟) (hF : ContDiffOn ℝ 2 F 𝒟) {u : Fin s → ℝ} (hu : u ∈ 𝒟)
    (i j : Fin s) :
    vecJacobian (fun v ↦ (vecJacobian F v)ᵀ *ᵥ scalarGrad S v) u i j -
      vecJacobian (fun v ↦ (vecJacobian F v)ᵀ *ᵥ scalarGrad S v) u j i =
        (scalarHessian S u * vecJacobian F u)ᵀ i j -
          (scalarHessian S u * vecJacobian F u) i j := by
  have hnhds : 𝒟 ∈ nhds u := h𝒟.mem_nhds hu
  have hSu : ContDiffAt ℝ 2 S u := hS.contDiffAt hnhds
  have hFu : ∀ k : Fin s, ContDiffAt ℝ 2 (fun w ↦ F w k) u := fun k ↦
    (contDiffOn_proj_comp hF k).contDiffAt hnhds
  have hdiffS : ∀ k : Fin s, DifferentiableAt ℝ (fun v ↦ scalarGrad S v k) u := fun k ↦
    ((contDiffOn_scalarGrad_coord h𝒟 hS k).contDiffAt hnhds).differentiableAt one_ne_zero
  have hdiffF : ∀ k m : Fin s, DifferentiableAt ℝ (fun v ↦ vecJacobian F v k m) u := fun k m ↦ by
    have h1 := ((contDiffOn_scalarGrad_coord h𝒟 (contDiffOn_proj_comp hF k) m).contDiffAt
      hnhds).differentiableAt one_ne_zero
    have heq : (fun v ↦ scalarGrad (fun w ↦ F w k) v m) = fun v ↦ vecJacobian F v k m := by
      ext v; rw [scalarGrad_apply, vecJacobian_apply]
    rwa [heq] at h1
  have hexpand : ∀ a b : Fin s,
      vecJacobian (fun v ↦ (vecJacobian F v)ᵀ *ᵥ scalarGrad S v) u a b =
        ∑ k : Fin s, (scalarHessian (fun w ↦ F w k) u a b * scalarGrad S u k +
          vecJacobian F u k a * scalarHessian S u k b) := fun a b ↦ by
    have hsum := HasFDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin s))) ↦
      (hdiffF k a).hasFDerivAt.mul (hdiffS k).hasFDerivAt
    have hfn : (fun v ↦ ((vecJacobian F v)ᵀ *ᵥ scalarGrad S v) a) =
        ∑ k : Fin s, ((fun v ↦ vecJacobian F v k a) * fun v ↦ scalarGrad S v k) := by
      ext v; simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [vecJacobian_apply, hfn, hsum.fderiv]
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heqF : (fun v ↦ vecJacobian F v k a) = fun v ↦ scalarGrad (fun w ↦ F w k) v a := by
      ext v; rw [vecJacobian_apply, scalarGrad_apply]
    rw [heqF, ← scalarHessian_apply, ← scalarHessian_apply]; ring
  rw [hexpand i j, hexpand j i]
  have hFsym : ∀ k : Fin s,
      scalarHessian (fun w ↦ F w k) u i j = scalarHessian (fun w ↦ F w k) u j i := fun k ↦ by
    simpa only [Matrix.transpose_apply] using
      congr_fun (congr_fun (scalarHessian_transpose (hFu k)) j) i
  have hSsym := scalarHessian_transpose hSu
  have hS1 : ∀ k : Fin s, scalarHessian S u k j = scalarHessian S u j k := fun k ↦ by
    simpa only [Matrix.transpose_apply] using (congr_fun (congr_fun hSsym k) j).symm
  have hS2 : ∀ k : Fin s, scalarHessian S u k i = scalarHessian S u i k := fun k ↦ by
    simpa only [Matrix.transpose_apply] using (congr_fun (congr_fun hSsym k) i).symm
  simp only [Finset.sum_add_distrib, hFsym, Matrix.transpose_apply, Matrix.mul_apply, hS1, hS2]
  have hmul : ∀ a b : Fin s, ∑ x : Fin s, vecJacobian F u x a * scalarHessian S u b x =
      ∑ x : Fin s, scalarHessian S u b x * vecJacobian F u x a := fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hmul i j, hmul j i]; ring

/-- Existence of a $C^2$ entropy flux $\mathcal{G}$ satisfying $\nabla \mathcal{G} = DF^\top
\nabla \mathcal{S}$ implies $(\nabla^2 \mathcal{S})(DF) = [(\nabla^2 \mathcal{S})(DF)]^\top$ on an
open state domain (`\label{eq:symmetrize}`, `\label{eq:entropy_flux}`, `template.tex:498-507`). -/
theorem isEntropySymmetrized_of_isEntropyFlux {s : ℕ} {𝒟 : Set (Fin s → ℝ)} (h𝒟 : IsOpen 𝒟)
    {G S : (Fin s → ℝ) → ℝ} {F : (Fin s → ℝ) → (Fin s → ℝ)}
    (hG : ContDiffOn ℝ 2 G 𝒟) (hS : ContDiffOn ℝ 2 S 𝒟) (hF : ContDiffOn ℝ 2 F 𝒟)
    (hflux : IsEntropyFlux 𝒟 (scalarGrad S) F G) : IsEntropySymmetrized 𝒟 S F := by
  rw [isEntropySymmetrized_iff]; intro u hu
  have hnhds : 𝒟 ∈ nhds u := h𝒟.mem_nhds hu
  have hGsym := scalarHessian_transpose (hG.contDiffAt hnhds)
  ext i j
  have heq : ∀ a b : Fin s, vecJacobian (fun v ↦ (vecJacobian F v)ᵀ *ᵥ scalarGrad S v) u a b =
      scalarHessian G u a b := fun a b ↦ by
    have hev : (fun v ↦ ((vecJacobian F v)ᵀ *ᵥ scalarGrad S v) a) =ᶠ[nhds u]
        fun v ↦ scalarGrad G v a := by
      filter_upwards [hnhds] with v hv
      exact (congr_fun ((isEntropyFlux_iff 𝒟 (scalarGrad S) F G).mp hflux v hv) a).symm
    rw [vecJacobian_apply, scalarHessian_apply, hev.fderiv_eq]
  have hcurl := vecJacobian_flux_grad_curl h𝒟 hS hF hu i j
  rw [heq i j, heq j i] at hcurl
  linarith [show scalarHessian G u i j = scalarHessian G u j i by
    simpa only [Matrix.transpose_apply] using congr_fun (congr_fun hGsym j) i]

/-- **Tadmor symmetrization-to-entropy-flux theorem** (`\label{eq:symmetrize}`,
`\label{eq:entropy_flux}`, `template.tex:498-507`): on an open star-convex domain
$\mathcal{D} \subseteq \mathbb{R}^s$, Hessian–Jacobian symmetry implies the existence of a $C^2$
entropy flux $\mathcal{G}$ satisfying $\nabla \mathcal{G} = DF^\top \nabla \mathcal{S}$. -/
theorem exists_contDiffOn_isEntropyFlux_of_isEntropySymmetrized {s : ℕ} {𝒟 : Set (Fin s → ℝ)}
    {u₀ : Fin s → ℝ} (h𝒟 : IsOpen 𝒟) (hstar : StarConvex ℝ u₀ 𝒟)
    {S : (Fin s → ℝ) → ℝ} {F : (Fin s → ℝ) → (Fin s → ℝ)}
    (hS : ContDiffOn ℝ 2 S 𝒟) (hF : ContDiffOn ℝ 2 F 𝒟) (hsym : IsEntropySymmetrized 𝒟 S F) :
    ∃ G : (Fin s → ℝ) → ℝ, ContDiffOn ℝ 2 G 𝒟 ∧ IsEntropyFlux 𝒟 (scalarGrad S) F G := by
  let α : (Fin s → ℝ) → (Fin s → ℝ) := fun u ↦ (vecJacobian F u)ᵀ *ᵥ scalarGrad S u
  have hα_coord : ∀ i : Fin s, ContDiffOn ℝ 1 (fun u ↦ α u i) 𝒟 := fun i ↦ by
    have hsum : (fun u ↦ α u i) = fun u ↦ ∑ k : Fin s, vecJacobian F u k i * scalarGrad S u k := by
      ext u; simp [α, Matrix.mulVec, dotProduct]
    rw [hsum]
    refine ContDiffOn.sum fun k _ ↦ ContDiffOn.mul ?_ (contDiffOn_scalarGrad_coord h𝒟 hS k)
    exact (contDiffOn_scalarGrad_coord h𝒟 (contDiffOn_proj_comp hF k) i).congr fun u _ ↦ by
      rw [vecJacobian_apply, scalarGrad_apply]
  let Lmap : (Fin s → ℝ) → ((Fin s → ℝ) →L[ℝ] ℝ) :=
    fun u ↦ ∑ i : Fin s, α u i • ContinuousLinearMap.proj (R := ℝ) i
  have hL : ContDiffOn ℝ 1 Lmap 𝒟 :=
    ContDiffOn.sum fun i _ ↦ (hα_coord i).smul contDiffOn_const
  let e1 := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin s → ℝ) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv
  let ω : (Fin s → ℝ) → (Fin s → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun u ↦ e1 (Lmap u)
  have hω : ContDiffOn ℝ (1 : ℕ∞) ω 𝒟 := e1.contDiff.comp_contDiffOn hL
  have hω_eval : ∀ u v : Fin s → ℝ, ω u (fun _ ↦ v) = α u ⬝ᵥ v := fun u v ↦ by
    simp [ω, e1, Lmap, dotProduct, mul_comm]
  have hclosed : ∀ u ∈ 𝒟, extDeriv ω u = 0 := fun u hu ↦ by
    have hω_diff := (hω.contDiffAt (h𝒟.mem_nhds hu)).differentiableAt one_ne_zero
    ext m
    have hm : m = ![m 0, m 1] := by ext idx; fin_cases idx <;> rfl
    rw [hm, TauCeti.extDeriv_apply_pair_eq_sum hω_diff (m 0) (m 1)]
    have hω_single : ∀ i : Fin s, (fun y ↦ ω y fun _ ↦ Pi.single i 1) = fun y ↦ α y i := by
      intro i; ext y; rw [hω_eval]; simp [dotProduct, Pi.single_apply]
    have hlin : ∀ (i : Fin s) (w : Fin s → ℝ),
        fderiv ℝ (fun y ↦ α y i) u w = ∑ j : Fin s, vecJacobian α u i j * w j := fun i w ↦ by
      rw [fderiv_scalar_eq_dotProduct]; simp [dotProduct, scalarGrad_apply, vecJacobian_apply]
    simp only [hω_single, hlin, smul_eq_mul, Finset.mul_sum]
    have hsym_α : ∀ i j : Fin s, vecJacobian α u i j = vecJacobian α u j i := fun i j ↦ by
      have hcurl := vecJacobian_flux_grad_curl h𝒟 hS hF hu i j
      have hmat := (isEntropySymmetrized_iff 𝒟 S F).mp hsym u hu
      linarith [show (scalarHessian S u * vecJacobian F u)ᵀ i j =
        (scalarHessian S u * vecJacobian F u) i j by rw [hmat]]
    have h1 : ∑ i : Fin s, ∑ j : Fin s, m 1 i * (vecJacobian α u i j * m 0 j) =
        ∑ j : Fin s, ∑ i : Fin s, m 1 i * (vecJacobian α u i j * m 0 j) := Finset.sum_comm
    have h2 : ∑ j : Fin s, ∑ i : Fin s, m 1 i * (vecJacobian α u i j * m 0 j) =
        ∑ i : Fin s, ∑ j : Fin s, m 0 i * (vecJacobian α u i j * m 1 j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym_α j i]; ring
    change ∑ i : Fin s, _ = 0
    simp only [Finset.sum_sub_distrib, h1, h2, sub_self]
  obtain ⟨g₀, hg₀_diff, _, hg₀_ext⟩ :=
    hstar.exists_contDiffOn_forall_extDeriv_eq h𝒟 le_rfl hω hclosed
  let evalEmpty : ((Fin s → ℝ) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ (Fin s → ℝ) ℝ ![]
  let G : (Fin s → ℝ) → ℝ := evalEmpty ∘ g₀
  have hG1 : ContDiffOn ℝ (1 : ℕ∞) G 𝒟 := evalEmpty.contDiff.comp_contDiffOn hg₀_diff
  have hG_flux : IsEntropyFlux 𝒟 (scalarGrad S) F G := by
    rw [isEntropyFlux_iff]; intro u hu; ext i
    have hg₀_u := (hg₀_diff.contDiffAt (h𝒟.mem_nhds hu)).differentiableAt one_ne_zero
    have hcomp := evalEmpty.hasFDerivAt.comp u hg₀_u.hasFDerivAt
    have hstep1 : scalarGrad G u i = (fderiv ℝ g₀ u (Pi.single i 1)) ![] := by
      rw [scalarGrad_apply, hcomp.fderiv]; rfl
    have hfin1 : (![Pi.single i (1 : ℝ)] : Fin 1 → Fin s → ℝ) = fun _ ↦ Pi.single i 1 := by
      ext idx; fin_cases idx; rfl
    rw [hstep1, ← TauCeti.extDeriv_apply_fin_one u (Pi.single i 1), hg₀_ext u hu, hfin1, hω_eval]
    simp [α, dotProduct, Pi.single_apply]
  have hG2 : ContDiffOn ℝ 2 G 𝒟 := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen h𝒟]
    refine ⟨hG1.differentiableOn one_ne_zero, by simp, hL.congr fun u hu ↦ ?_⟩
    ext v; rw [fderiv_scalar_eq_dotProduct,
      (isEntropyFlux_iff 𝒟 (scalarGrad S) F G).mp hG_flux u hu]
    simp [Lmap, α, dotProduct, mul_comm]
  exact ⟨G, hG2, hG_flux⟩

/-- Existence of an entropy flux $\mathcal{G}$ satisfying $\nabla \mathcal{G} = DF^\top
\nabla \mathcal{S}$ on an open star-convex state domain (`\label{eq:symmetrize}`,
`\label{eq:entropy_flux}`, `template.tex:503-507`). -/
theorem exists_isEntropyFlux_of_isEntropySymmetrized {s : ℕ} {𝒟 : Set (Fin s → ℝ)}
    {u₀ : Fin s → ℝ} (h𝒟 : IsOpen 𝒟) (hstar : StarConvex ℝ u₀ 𝒟)
    {S : (Fin s → ℝ) → ℝ} {F : (Fin s → ℝ) → (Fin s → ℝ)}
    (hS : ContDiffOn ℝ 2 S 𝒟) (hF : ContDiffOn ℝ 2 F 𝒟) (hsym : IsEntropySymmetrized 𝒟 S F) :
    ∃ G : (Fin s → ℝ) → ℝ, IsEntropyFlux 𝒟 (scalarGrad S) F G :=
  let ⟨G, _, hflux⟩ := exists_contDiffOn_isEntropyFlux_of_isEntropySymmetrized h𝒟 hstar hS hF hsym
  ⟨G, hflux⟩

/-- On any open convex state domain $\mathcal{D} \subseteq \mathbb{R}^s$, Hessian–Jacobian
symmetrization implies the existence of a $C^2$ entropy flux (`\label{eq:entropy_flux}`,
`template.tex:503-507`). -/
theorem Convex.exists_isEntropyFlux_of_isEntropySymmetrized {s : ℕ} {𝒟 : Set (Fin s → ℝ)}
    (h𝒟 : IsOpen 𝒟) (hconv : Convex ℝ 𝒟) {S : (Fin s → ℝ) → ℝ} {F : (Fin s → ℝ) → (Fin s → ℝ)}
    (hS : ContDiffOn ℝ 2 S 𝒟) (hF : ContDiffOn ℝ 2 F 𝒟) (hsym : IsEntropySymmetrized 𝒟 S F) :
    ∃ G : (Fin s → ℝ) → ℝ, ContDiffOn ℝ 2 G 𝒟 ∧ IsEntropyFlux 𝒟 (scalarGrad S) F G := by
  rcases 𝒟.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, contDiffOn_empty, by simp [isEntropyFlux_iff]⟩
  · exact exists_contDiffOn_isEntropyFlux_of_isEntropySymmetrized h𝒟 (hconv.starConvex hu₀)
      hS hF hsym

/-- Pointwise chain-rule entropy balance $\bm{\mathcal{W}}(U)^\top (\partial_t U + \partial_x F_x(U)
+ \partial_y F_y(U)) = \partial_t \mathcal{S}(U) + \partial_x \mathcal{G}_x(U) + \partial_y
\mathcal{G}_y(U)$ (`\label{eq:cons_law}`, `\label{eq:entropy_cons}`, `template.tex:509-514`). -/
theorem entropy_conservation_pointwise_2D {s : ℕ} {𝒟 : Set (Fin s → ℝ)}
    {S Gx Gy : (Fin s → ℝ) → ℝ} {Fx Fy : (Fin s → ℝ) → (Fin s → ℝ)}
    {U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin s → ℝ)} {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hU_mem : U t x ∈ 𝒟) (hS : DifferentiableAt ℝ S (U t x))
    (hFx : DifferentiableAt ℝ Fx (U t x)) (hFy : DifferentiableAt ℝ Fy (U t x))
    (hGx : DifferentiableAt ℝ Gx (U t x)) (hGy : DifferentiableAt ℝ Gy (U t x))
    (hUt : DifferentiableAt ℝ (fun τ ↦ U τ x) t) (hUx : DifferentiableAt ℝ (U t) x)
    (hfluxX : IsEntropyFlux 𝒟 (scalarGrad S) Fx Gx)
    (hfluxY : IsEntropyFlux 𝒟 (scalarGrad S) Fy Gy) :
    scalarGrad S (U t x) ⬝ᵥ (deriv (fun τ ↦ U τ x) t +
        fderiv ℝ (fun y ↦ Fx (U t y)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ Fy (U t y)) x (EuclideanSpace.single 1 1)) =
      deriv (fun τ ↦ S (U τ x)) t +
        fderiv ℝ (fun y ↦ Gx (U t y)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ Gy (U t y)) x (EuclideanSpace.single 1 1) := by
  have ht : scalarGrad S (U t x) ⬝ᵥ deriv (fun τ ↦ U τ x) t = deriv (fun τ ↦ S (U τ x)) t := by
    rw [← fderiv_scalar_eq_dotProduct]
    exact (hS.hasFDerivAt.comp_hasDerivAt t hUt.hasDerivAt).deriv.symm
  have hspat : ∀ (F : (Fin s → ℝ) → (Fin s → ℝ)) (G : (Fin s → ℝ) → ℝ) (μ : Fin 2),
      DifferentiableAt ℝ F (U t x) → DifferentiableAt ℝ G (U t x) →
      IsEntropyFlux 𝒟 (scalarGrad S) F G →
      scalarGrad S (U t x) ⬝ᵥ fderiv ℝ (fun y ↦ F (U t y)) x (EuclideanSpace.single μ 1) =
        fderiv ℝ (fun y ↦ G (U t y)) x (EuclideanSpace.single μ 1) := by
    intro F G μ hFdiff hGdiff hFG
    change scalarGrad S (U t x) ⬝ᵥ fderiv ℝ (F ∘ U t) x (EuclideanSpace.single μ 1) =
      fderiv ℝ (G ∘ U t) x (EuclideanSpace.single μ 1)
    rw [fderiv_comp x hFdiff hUx, fderiv_comp x hGdiff hUx, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, fderiv_vec_eq_mulVec hFdiff, fderiv_scalar_eq_dotProduct,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isEntropyFlux_iff 𝒟 (scalarGrad S) F G).mp hFG (U t x) hU_mem]
  rw [dotProduct_add, dotProduct_add, ht, hspat Fx Gx 0 hFx hGx hfluxX,
    hspat Fy Gy 1 hFy hGy hfluxY]

/-- Domain-integrated continuous 2D entropy conservation $\int_\Omega (\partial_t \mathcal{S} +
\partial_x \mathcal{G}_x + \partial_y \mathcal{G}_y) = 0$ (`\label{eq:cons_law}`,
`\label{eq:entropy_cons}`, `template.tex:509-514`). -/
theorem entropy_conservation_integral_2D {s : ℕ} {𝒟 : Set (Fin s → ℝ)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {S Gx Gy : (Fin s → ℝ) → ℝ} {Fx Fy : (Fin s → ℝ) → (Fin s → ℝ)}
    {U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin s → ℝ)} {t : ℝ}
    (hU_mem : ∀ x ∈ Ω, U t x ∈ 𝒟) (hS : ∀ x ∈ Ω, DifferentiableAt ℝ S (U t x))
    (hFx : ∀ x ∈ Ω, DifferentiableAt ℝ Fx (U t x)) (hFy : ∀ x ∈ Ω, DifferentiableAt ℝ Fy (U t x))
    (hGx : ∀ x ∈ Ω, DifferentiableAt ℝ Gx (U t x)) (hGy : ∀ x ∈ Ω, DifferentiableAt ℝ Gy (U t x))
    (hUt : ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U τ x) t)
    (hUx : ∀ x ∈ Ω, DifferentiableAt ℝ (U t) x)
    (hfluxX : IsEntropyFlux 𝒟 (scalarGrad S) Fx Gx)
    (hfluxY : IsEntropyFlux 𝒟 (scalarGrad S) Fy Gy)
    (hpde : ∀ x ∈ Ω, deriv (fun τ ↦ U τ x) t +
      fderiv ℝ (fun y ↦ Fx (U t y)) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ Fy (U t y)) x (EuclideanSpace.single 1 1) = 0) :
    ∫ x in Ω, (deriv (fun τ ↦ S (U τ x)) t +
      fderiv ℝ (fun y ↦ Gx (U t y)) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ Gy (U t y)) x (EuclideanSpace.single 1 1)) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [← entropy_conservation_pointwise_2D (hU_mem x hx) (hS x hx) (hFx x hx) (hFy x hx)
    (hGx x hx) (hGy x hx) (hUt x hx) (hUx x hx) hfluxX hfluxY, hpde x hx, dotProduct_zero]

/-! ### 2. Entropy-Conservative/Stable SBP Discretizations (§4.2, `template.tex:521-572`) -/

/-- Every entropy-conservative diagonal-norm SBP spatial discretization is entropy-stable
(`\label{def:entropy_dis}`, `template.tex:543-552`). -/
theorem IsEntropyConservativeSBP.isEntropyStableSBP {K s : ℕ} {n_q : Fin K → ℕ}
    {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ} {𝒟 : Set (Fin s → ℝ)}
    {W_ent : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    (h : IsEntropyConservativeSBP w_quad 𝒟 W_ent r) : IsEntropyStableSBP w_quad 𝒟 W_ent r := by
  rw [isEntropyConservativeSBP_iff] at h; rw [isEntropyStableSBP_iff]
  exact ⟨h.1, fun u hu ↦ le_of_eq (h.2 u hu).symm⟩

@[simp, grind =] theorem sysNormMatrix_diagonal_mulVec_apply {n_q s : ℕ} (wq : Fin n_q → ℝ)
    (v : Fin n_q × Fin s → ℝ) (q : Fin n_q) (c : Fin s) :
    (sysNormMatrix s (Matrix.diagonal wq) *ᵥ v) (q, c) = wq q * v (q, c) := by
  simp [Matrix.mulVec, dotProduct, sysNormMatrix_apply, Fintype.sum_prod_type, Matrix.diagonal]

/-- Diagonal-norm Kronecker inner-product decomposition $\bm{w}_k^\top \overline{\mathsf{H}}_k
\bm{v}_k = \sum_{q=1}^{n_q} (\mathsf{H}_k)_{qq} \bm{w}_q^\top \bm{v}_q$ (`template.tex:559-562`). -/
theorem sysNormMatrix_diagonal_dotProduct {n_q s : ℕ} (wq : Fin n_q → ℝ)
    (w v : Fin n_q × Fin s → ℝ) :
    w ⬝ᵥ (sysNormMatrix s (Matrix.diagonal wq) *ᵥ v) =
      ∑ q : Fin n_q, wq q * (nodalSlice w q ⬝ᵥ nodalSlice v q) := by
  simp only [dotProduct, Fintype.sum_prod_type, sysNormMatrix_diagonal_mulVec_apply,
    nodalSlice_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nodal entropy chain rule $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{S}(\bm{u}_q(t)) =
\bm{\mathcal{W}}(\bm{u}_q(t))^\top \frac{\mathrm{d}\bm{u}_q}{\mathrm{d}t}$
(`template.tex:560-563, 623-625`). -/
theorem hasDerivAt_nodal_entropy {m s : ℕ} {S_ent : (Fin s → ℝ) → ℝ}
    {W_ent : (Fin s → ℝ) → (Fin s → ℝ)} {v : ℝ → Fin m × Fin s → ℝ}
    {dv_dt : Fin m × Fin s → ℝ} {t : ℝ} (q : Fin m) (hv : HasDerivAt v dv_dt t)
    (hS : DifferentiableAt ℝ S_ent (nodalSlice (v t) q))
    (hgrad : scalarGrad S_ent (nodalSlice (v t) q) = W_ent (nodalSlice (v t) q)) :
    HasDerivAt (fun τ ↦ S_ent (nodalSlice (v τ) q))
      (W_ent (nodalSlice (v t) q) ⬝ᵥ nodalSlice dv_dt q) t := by
  let sliceCLM : (Fin m × Fin s → ℝ) →L[ℝ] (Fin s → ℝ) :=
    ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.proj (R := ℝ) (q, c)
  have hfn : (fun τ ↦ nodalSlice (v τ) q) = sliceCLM ∘ v := by ext τ c; rw [nodalSlice_apply]; rfl
  have hfn' : nodalSlice dv_dt q = sliceCLM dv_dt := by ext c; rw [nodalSlice_apply]; rfl
  have hslice : HasDerivAt (fun τ ↦ nodalSlice (v τ) q) (nodalSlice dv_dt q) t := by
    rw [hfn, hfn']; exact sliceCLM.hasFDerivAt.comp_hasDerivAt t hv
  have hcomp := hS.hasFDerivAt.comp_hasDerivAt t hslice
  rwa [fderiv_scalar_eq_dotProduct, hgrad] at hcomp

private theorem hasDerivAt_double_sum {K : ℕ} {n_q : Fin K → ℕ}
    {f : ∀ k : Fin K, Fin (n_q k) → ℝ → ℝ} {f' : ∀ k : Fin K, Fin (n_q k) → ℝ} {t : ℝ}
    (hf : ∀ k q, HasDerivAt (f k q) (f' k q) t) :
    HasDerivAt (fun τ ↦ ∑ k : Fin K, ∑ q : Fin (n_q k), f k q τ)
      (∑ k : Fin K, ∑ q : Fin (n_q k), f' k q) t := by
  have hinner : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun τ ↦ ∑ q : Fin (n_q k), f k q τ) (∑ q : Fin (n_q k), f' k q) t := fun k _ ↦ by
    have hfn : (fun τ ↦ ∑ q : Fin (n_q k), f k q τ) = ∑ q : Fin (n_q k), f k q := by
      ext τ; simp [Finset.sum_apply]
    rw [hfn]; exact HasDerivAt.sum fun q _ ↦ hf k q
  have hfn2 : (fun τ ↦ ∑ k : Fin K, ∑ q : Fin (n_q k), f k q τ) =
      ∑ k : Fin K, fun τ ↦ ∑ q : Fin (n_q k), f k q τ := by ext τ; simp [Finset.sum_apply]
  rw [hfn2]; exact HasDerivAt.sum hinner

private theorem sbp_nodal_entropy_sum_eq {K s : ℕ} {n_q : Fin K → ℕ}
    {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ} {W_ent : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {u du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} (hode : ∀ k, du_dt k + r u k = 0) :
    ∑ k : Fin K, ∑ q : Fin (n_q k),
        w_quad k q * (W_ent (nodalSlice (u k) q) ⬝ᵥ nodalSlice (du_dt k) q) =
      -∑ k : Fin K, liftNodeMap W_ent (u k) ⬝ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ r u k) := by
  have h1 : ∀ k : Fin K,
      ∑ q : Fin (n_q k), w_quad k q * (W_ent (nodalSlice (u k) q) ⬝ᵥ nodalSlice (du_dt k) q) =
        liftNodeMap W_ent (u k) ⬝ᵥ (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ du_dt k) := by
    intro k; rw [sysNormMatrix_diagonal_dotProduct]; simp only [nodalSlice_liftNodeMap]
  have h2 : ∀ k : Fin K, du_dt k = -r u k := fun k ↦ eq_neg_of_add_eq_zero_left (hode k)
  simp_rw [h1, h2, Matrix.mulVec_neg, dotProduct_neg, Finset.sum_neg_distrib]

/-- Semi-discrete entropy conservation for an entropy-conservative SBP spatial discretization
(`\label{eq:entropy_cons_dis}`, `template.tex:558-562`). -/
theorem sbp_semidiscrete_entropy_conservation {K s : ℕ} {n_q : Fin K → ℕ}
    {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ} {𝒟 : Set (Fin s → ℝ)}
    {S_ent : (Fin s → ℝ) → ℝ} {W_ent : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {u : ℝ → ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ}
    {du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} {t : ℝ}
    (hsbp : IsEntropyConservativeSBP w_quad 𝒟 W_ent r)
    (hdu : ∀ k, HasDerivAt (fun τ ↦ u τ k) (du_dt k) t) (hode : ∀ k, du_dt k + r (u t) k = 0)
    (hadm : ∀ k q, nodalSlice (u t k) q ∈ 𝒟)
    (hgrad : ∀ k q, DifferentiableAt ℝ S_ent (nodalSlice (u t k) q) ∧
      scalarGrad S_ent (nodalSlice (u t k) q) = W_ent (nodalSlice (u t k) q)) :
    (∀ k q, HasDerivAt (fun τ ↦ S_ent (nodalSlice (u τ k) q))
      (W_ent (nodalSlice (u t k) q) ⬝ᵥ nodalSlice (du_dt k) q) t) ∧
    ∑ k : Fin K, ∑ q : Fin (n_q k),
      w_quad k q * (W_ent (nodalSlice (u t k) q) ⬝ᵥ nodalSlice (du_dt k) q) = 0 ∧
    HasDerivAt (fun τ ↦ ∑ k : Fin K, ∑ q : Fin (n_q k), w_quad k q * S_ent (nodalSlice (u τ k) q))
      0 t := by
  have hnodal := fun k q ↦ hasDerivAt_nodal_entropy q (hdu k) (hgrad k q).1 (hgrad k q).2
  have hsum_eq : ∑ k : Fin K, ∑ q : Fin (n_q k),
      w_quad k q * (W_ent (nodalSlice (u t k) q) ⬝ᵥ nodalSlice (du_dt k) q) = 0 := by
    rw [sbp_nodal_entropy_sum_eq hode, ((isEntropyConservativeSBP_iff w_quad 𝒟 W_ent r).mp hsbp).2
      (u t) hadm, neg_zero]
  refine ⟨hnodal, hsum_eq, ?_⟩; rw [← hsum_eq]
  exact hasDerivAt_double_sum fun k q ↦ (hnodal k q).const_mul (w_quad k q)

/-- Semi-discrete entropy stability for an entropy-stable SBP spatial discretization
(`\label{eq:entropy_stable_dis}`, `template.tex:563-566`). -/
theorem sbp_semidiscrete_entropy_stability {K s : ℕ} {n_q : Fin K → ℕ}
    {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ} {𝒟 : Set (Fin s → ℝ)}
    {S_ent : (Fin s → ℝ) → ℝ} {W_ent : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {u : ℝ → ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ}
    {du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} {t : ℝ}
    (hsbp : IsEntropyStableSBP w_quad 𝒟 W_ent r)
    (hdu : ∀ k, HasDerivAt (fun τ ↦ u τ k) (du_dt k) t) (hode : ∀ k, du_dt k + r (u t) k = 0)
    (hadm : ∀ k q, nodalSlice (u t k) q ∈ 𝒟)
    (hgrad : ∀ k q, DifferentiableAt ℝ S_ent (nodalSlice (u t k) q) ∧
      scalarGrad S_ent (nodalSlice (u t k) q) = W_ent (nodalSlice (u t k) q)) :
    (∀ k q, HasDerivAt (fun τ ↦ S_ent (nodalSlice (u τ k) q))
      (W_ent (nodalSlice (u t k) q) ⬝ᵥ nodalSlice (du_dt k) q) t) ∧
    ∑ k : Fin K, ∑ q : Fin (n_q k),
      w_quad k q * (W_ent (nodalSlice (u t k) q) ⬝ᵥ nodalSlice (du_dt k) q) ≤ 0 ∧
    deriv (fun τ ↦ ∑ k : Fin K, ∑ q : Fin (n_q k), w_quad k q * S_ent (nodalSlice (u τ k) q)) t ≤
      0 := by
  have hnodal := fun k q ↦ hasDerivAt_nodal_entropy q (hdu k) (hgrad k q).1 (hgrad k q).2
  have hsum_le : ∑ k : Fin K, ∑ q : Fin (n_q k),
      w_quad k q * (W_ent (nodalSlice (u t k) q) ⬝ᵥ nodalSlice (du_dt k) q) ≤ 0 := by
    rw [sbp_nodal_entropy_sum_eq hode, neg_nonpos]
    exact ((isEntropyStableSBP_iff w_quad 𝒟 W_ent r).mp hsbp).2 (u t) hadm
  have hglob := hasDerivAt_double_sum fun k q ↦ (hnodal k q).const_mul (w_quad k q)
  exact ⟨hnodal, hsum_le, hglob.deriv.symm ▸ hsum_le⟩

/-! ### 3. Kronecker Prolongation and Theorem 3 (§4.3, `template.tex:573-642`) -/

/-- Contiguous sequential block-index compatibility of `seqFlatten` with `nodalSlice`
(`template.tex:533-535, 578-581`). -/
theorem nodalSlice_eq_seqFlatten_block {m s : ℕ} (v : Fin m × Fin s → ℝ) (q : Fin m) (c : Fin s) :
    (finProdFinEquiv (q, c)).1 = s * q.1 + c.1 ∧
      nodalSlice v q c = seqFlatten v (finProdFinEquiv (q, c)) :=
  ⟨by simp only [finProdFinEquiv_apply_val]; exact Nat.add_comm _ _,
    by rw [nodalSlice_apply, seqFlatten_apply_finProdFinEquiv]⟩

/-- Sequential flattening `seqFlatten` preserves the Euclidean dot product
(`template.tex:533-540, 578-589`). -/
theorem seqFlatten_dotProduct {m s : ℕ} (u v : Fin m × Fin s → ℝ) :
    seqFlatten u ⬝ᵥ seqFlatten v = u ⬝ᵥ v := by
  rw [dotProduct, dotProduct]; refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ ?_
  rw [seqFlatten_def]; rfl

/-- Explicit nodal prolongation expansion $\bm{w}_{k,q}(\tilde{\bm{w}}) = \sum_{\nu=1}^K
(\mathsf{P}_k)_{q\nu} \tilde{\bm{w}}_\nu$ (`template.tex:590-593`). -/
theorem prolongedEntropyNode_eq_sum {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ) (wtilde : Fin K × Fin s → ℝ) (k : Fin K)
    (q : Fin (n_q k)) :
    prolongedEntropyNode P wtilde k q = ∑ ν : Fin K, P k q ν • nodalSlice wtilde ν := by
  rw [prolongedEntropyNode_def, prolongedEntropyVec_def]; ext c
  simp [nodalSlice_apply, Matrix.mulVec, dotProduct, sysProlongation_apply, Fintype.sum_prod_type]

/-- Transpose prolongation pairing identity $\tilde{\bm{w}}^\top \overline{\mathsf{P}}_k^\top
\bm{z} = \bm{w}_k(\tilde{\bm{w}})^\top \bm{z}$ (`template.tex:615-619`). -/
theorem wtilde_dotProduct_sysProlongation_transpose {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ) (wtilde : Fin K × Fin s → ℝ) (k : Fin K)
    (z : Fin (n_q k) × Fin s → ℝ) :
    wtilde ⬝ᵥ ((sysProlongation s (P k))ᵀ *ᵥ z) = prolongedEntropyVec P wtilde k ⬝ᵥ z := by
  rw [prolongedEntropyVec_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Prolonged-entropy representation $R(\tilde{\bm{w}}) = \sum_{k=1}^K \bm{w}_k(\tilde{\bm{w}})^\top
\overline{\mathsf{H}}_k \bm{r}_k(\tilde{\bm{w}})$ (`template.tex:618-620, 673-675`). -/
theorem dgdSpatialEntropyRate_eq_sum {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ) (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (wtilde : Fin K × Fin s → ℝ) :
    dgdSpatialEntropyRate P w_quad U_of_W r wtilde = ∑ k : Fin K, prolongedEntropyVec P wtilde k ⬝ᵥ
      (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ r (prolongedConsVec P U_of_W wtilde) k) := by
  rw [dgdSpatialEntropyRate_def]
  exact Finset.sum_congr rfl fun k _ ↦ wtilde_dotProduct_sysProlongation_transpose P wtilde k _

/-- Pointwise inversion $\bm{\mathcal{W}}(\bm{\mathcal{U}}(\bm{w}_{k,q})) = \bm{w}_{k,q}$ recovers
$\bm{w}_k = \overline{\mathsf{P}}_k \tilde{\bm{w}}$ (`template.tex:595-598, 621-622`). -/
theorem liftNodeMap_prolongedConsVec_eq {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ}
    {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)} {wtilde : Fin K × Fin s → ℝ}
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P wtilde k q)) =
      prolongedEntropyNode P wtilde k q) (k : Fin K) :
    liftNodeMap W_ent (prolongedConsVec P U_of_W wtilde k) = prolongedEntropyVec P wtilde k := by
  ext ⟨q, c⟩; rw [liftNodeMap_apply, nodalSlice_prolongedConsVec, hinv k q,
    prolongedEntropyNode_def, nodalSlice_apply]

/-- Nonnegativity $R(\tilde{\bm{w}}) \ge 0$ of the DGD spatial entropy rate under an
entropy-stable diagonal-norm SBP discretization (`template.tex:621-622, 673-675`). -/
theorem dgdSpatialEntropyRate_nonneg_of_isEntropyStableSBP {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {wtilde : Fin K × Fin s → ℝ} (hsbp : IsEntropyStableSBP w_quad 𝒟 W_ent r)
    (hadm : ∀ k q, U_of_W (prolongedEntropyNode P wtilde k q) ∈ 𝒟)
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P wtilde k q)) =
      prolongedEntropyNode P wtilde k q) :
    0 ≤ dgdSpatialEntropyRate P w_quad U_of_W r wtilde := by
  rw [dgdSpatialEntropyRate_eq_sum]; simp_rw [← liftNodeMap_prolongedConsVec_eq hinv]
  refine ((isEntropyStableSBP_iff w_quad 𝒟 W_ent r).mp hsbp).2
    (prolongedConsVec P U_of_W wtilde) fun k q ↦ ?_
  rw [nodalSlice_prolongedConsVec]; exact hadm k q

/-- Vanishing $R(\tilde{\bm{w}}) = 0$ of the DGD spatial entropy rate under an
entropy-conservative diagonal-norm SBP discretization (`template.tex:627, 673-675`). -/
theorem dgdSpatialEntropyRate_eq_zero_of_isEntropyConservativeSBP {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {wtilde : Fin K × Fin s → ℝ} (hsbp : IsEntropyConservativeSBP w_quad 𝒟 W_ent r)
    (hadm : ∀ k q, U_of_W (prolongedEntropyNode P wtilde k q) ∈ 𝒟)
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P wtilde k q)) =
      prolongedEntropyNode P wtilde k q) :
    dgdSpatialEntropyRate P w_quad U_of_W r wtilde = 0 := by
  rw [dgdSpatialEntropyRate_eq_sum]; simp_rw [← liftNodeMap_prolongedConsVec_eq hinv]
  refine ((isEntropyConservativeSBP_iff w_quad 𝒟 W_ent r).mp hsbp).2
    (prolongedConsVec P U_of_W wtilde) fun k q ↦ ?_
  rw [nodalSlice_prolongedConsVec]; exact hadm k q

/-- Fundamental DGD semi-discrete energy balance $\sum_{k=1}^K \bm{w}_k^\top \overline{\mathsf{H}}_k
\dot{\bm{u}}_k + R(\tilde{\bm{w}}) = 0$ (`\label{eq:DGD_entstable_eq1}`, `template.tex:616-620`). -/
theorem dgd_semidiscrete_entropy_eq1 {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {wtilde : ℝ → Fin K × Fin s → ℝ} {du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} {t : ℝ}
    (hsol : IsDGDSemidiscreteSol P w_quad U_of_W r wtilde du_dt t) :
    ∑ k : Fin K, prolongedEntropyVec P (wtilde t) k ⬝ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ du_dt k) +
      dgdSpatialEntropyRate P w_quad U_of_W r (wtilde t) = 0 := by
  have hres := ((isDGDSemidiscreteSol_iff P w_quad U_of_W r wtilde du_dt t).mp hsol).2
  have hdot : wtilde t ⬝ᵥ dgdSemidiscreteResidual P w_quad U_of_W r (wtilde t) du_dt = 0 := by
    rw [hres, dotProduct_zero]
  rw [dgdSemidiscreteResidual_def, dotProduct_sum] at hdot
  have hsplit : ∀ k : Fin K, wtilde t ⬝ᵥ ((sysProlongation s (P k))ᵀ *ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
          (du_dt k + r (prolongedConsVec P U_of_W (wtilde t)) k))) =
      prolongedEntropyVec P (wtilde t) k ⬝ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ du_dt k) +
        wtilde t ⬝ᵥ ((sysProlongation s (P k))ᵀ *ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
            r (prolongedConsVec P U_of_W (wtilde t)) k)) := fun k ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add,
      wtilde_dotProduct_sysProlongation_transpose]
  simp_rw [hsplit, Finset.sum_add_distrib] at hdot
  rwa [← dgdSpatialEntropyRate_def] at hdot

private theorem dgd_nodal_entropy_sum_eq {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {wtilde : ℝ → Fin K × Fin s → ℝ} {du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} {t : ℝ}
    (hsol : IsDGDSemidiscreteSol P w_quad U_of_W r wtilde du_dt t) :
    ∑ k : Fin K, ∑ q : Fin (n_q k),
        w_quad k q * (prolongedEntropyNode P (wtilde t) k q ⬝ᵥ nodalSlice (du_dt k) q) =
      -dgdSpatialEntropyRate P w_quad U_of_W r (wtilde t) := by
  have h1 : ∀ k : Fin K, ∑ q : Fin (n_q k),
      w_quad k q * (prolongedEntropyNode P (wtilde t) k q ⬝ᵥ nodalSlice (du_dt k) q) =
        prolongedEntropyVec P (wtilde t) k ⬝ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ du_dt k) := fun k ↦ by
    rw [sysNormMatrix_diagonal_dotProduct]; simp only [prolongedEntropyNode_def]
  simp_rw [h1]; exact eq_neg_of_add_eq_zero_left (dgd_semidiscrete_entropy_eq1 hsol)

/-- Nodal and global entropy derivatives $\dot{s}_{k,q} = \bm{w}_{k,q}^\top \dot{\bm{u}}_{k,q}$ and
$\dot{S} = -R(\tilde{\bm{w}})$ (`\label{thm:DGD_entstable}`, `template.tex:606-626`). -/
theorem hasDerivAt_dgdGlobalEntropy {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {S_ent : (Fin s → ℝ) → ℝ} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {wtilde : ℝ → Fin K × Fin s → ℝ} {du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} {t : ℝ}
    (hsol : IsDGDSemidiscreteSol P w_quad U_of_W r wtilde du_dt t)
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q)) =
      prolongedEntropyNode P (wtilde t) k q)
    (hgrad : ∀ k q, DifferentiableAt ℝ S_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q)) ∧
      scalarGrad S_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q)) =
        W_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q))) :
    (∀ k q, HasDerivAt (fun τ ↦ S_ent (U_of_W (prolongedEntropyNode P (wtilde τ) k q)))
      (prolongedEntropyNode P (wtilde t) k q ⬝ᵥ nodalSlice (du_dt k) q) t) ∧
    HasDerivAt (fun τ ↦ dgdGlobalEntropy P w_quad S_ent U_of_W (wtilde τ))
      (-dgdSpatialEntropyRate P w_quad U_of_W r (wtilde t)) t := by
  have hdu := ((isDGDSemidiscreteSol_iff P w_quad U_of_W r wtilde du_dt t).mp hsol).1
  have hnodal : ∀ k q, HasDerivAt
      (fun τ ↦ S_ent (U_of_W (prolongedEntropyNode P (wtilde τ) k q)))
      (prolongedEntropyNode P (wtilde t) k q ⬝ᵥ nodalSlice (du_dt k) q) t := fun k q ↦ by
    have h1 : DifferentiableAt ℝ S_ent (nodalSlice (prolongedConsVec P U_of_W (wtilde t) k) q) := by
      rw [nodalSlice_prolongedConsVec]; exact (hgrad k q).1
    have h2 : scalarGrad S_ent (nodalSlice (prolongedConsVec P U_of_W (wtilde t) k) q) =
        W_ent (nodalSlice (prolongedConsVec P U_of_W (wtilde t) k) q) := by
      rw [nodalSlice_prolongedConsVec]; exact (hgrad k q).2
    have hstep := hasDerivAt_nodal_entropy q (hdu k) h1 h2
    have hfn : (fun τ ↦ S_ent (nodalSlice (prolongedConsVec P U_of_W (wtilde τ) k) q)) =
        fun τ ↦ S_ent (U_of_W (prolongedEntropyNode P (wtilde τ) k q)) := by
      ext τ; rw [nodalSlice_prolongedConsVec]
    rw [hfn, nodalSlice_prolongedConsVec, hinv k q] at hstep; exact hstep
  have hfn_glob : (fun τ ↦ dgdGlobalEntropy P w_quad S_ent U_of_W (wtilde τ)) = fun τ ↦ ∑ k : Fin K,
      ∑ q : Fin (n_q k), w_quad k q * S_ent (U_of_W (prolongedEntropyNode P (wtilde τ) k q)) := by
    ext τ; rw [dgdGlobalEntropy_def]
  refine ⟨hnodal, ?_⟩; rw [hfn_glob, ← dgd_nodal_entropy_sum_eq hsol]
  exact hasDerivAt_double_sum fun k q ↦ (hnodal k q).const_mul (w_quad k q)

/-- **Theorem 3 (Entropy-stable semi-discrete DGD discretization)** (`\label{thm:DGD_entstable}`,
`template.tex:606-628`). -/
theorem dgd_semidiscrete_entropy_stable {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {S_ent : (Fin s → ℝ) → ℝ} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {wtilde : ℝ → Fin K × Fin s → ℝ} {du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} {t : ℝ}
    (hsbp : IsEntropyStableSBP w_quad 𝒟 W_ent r)
    (hsol : IsDGDSemidiscreteSol P w_quad U_of_W r wtilde du_dt t)
    (hadm : ∀ k q, U_of_W (prolongedEntropyNode P (wtilde t) k q) ∈ 𝒟)
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q)) =
      prolongedEntropyNode P (wtilde t) k q)
    (hgrad : ∀ k q, DifferentiableAt ℝ S_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q)) ∧
      scalarGrad S_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q)) =
        W_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q))) :
    (∀ k q, HasDerivAt (fun τ ↦ S_ent (U_of_W (prolongedEntropyNode P (wtilde τ) k q)))
      (prolongedEntropyNode P (wtilde t) k q ⬝ᵥ nodalSlice (du_dt k) q) t) ∧
    ∑ k : Fin K, ∑ q : Fin (n_q k),
      w_quad k q * (prolongedEntropyNode P (wtilde t) k q ⬝ᵥ nodalSlice (du_dt k) q) ≤ 0 ∧
    deriv (fun τ ↦ dgdGlobalEntropy P w_quad S_ent U_of_W (wtilde τ)) t ≤ 0 := by
  obtain ⟨hnodal, hglob⟩ := hasDerivAt_dgdGlobalEntropy hsol hinv hgrad
  have hrate := dgdSpatialEntropyRate_nonneg_of_isEntropyStableSBP hsbp hadm hinv
  exact ⟨hnodal, by rw [dgd_nodal_entropy_sum_eq hsol]; linarith, by rw [hglob.deriv]; linarith⟩

/-- **Theorem 3 (Entropy-conservative semi-discrete DGD discretization)**
(`\label{thm:DGD_entstable}`, `template.tex:606-628`). -/
theorem dgd_semidiscrete_entropy_conservative {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {S_ent : (Fin s → ℝ) → ℝ} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {wtilde : ℝ → Fin K × Fin s → ℝ} {du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} {t : ℝ}
    (hsbp : IsEntropyConservativeSBP w_quad 𝒟 W_ent r)
    (hsol : IsDGDSemidiscreteSol P w_quad U_of_W r wtilde du_dt t)
    (hadm : ∀ k q, U_of_W (prolongedEntropyNode P (wtilde t) k q) ∈ 𝒟)
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q)) =
      prolongedEntropyNode P (wtilde t) k q)
    (hgrad : ∀ k q, DifferentiableAt ℝ S_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q)) ∧
      scalarGrad S_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q)) =
        W_ent (U_of_W (prolongedEntropyNode P (wtilde t) k q))) :
    (∀ k q, HasDerivAt (fun τ ↦ S_ent (U_of_W (prolongedEntropyNode P (wtilde τ) k q)))
      (prolongedEntropyNode P (wtilde t) k q ⬝ᵥ nodalSlice (du_dt k) q) t) ∧
    ∑ k : Fin K, ∑ q : Fin (n_q k),
      w_quad k q * (prolongedEntropyNode P (wtilde t) k q ⬝ᵥ nodalSlice (du_dt k) q) = 0 ∧
    deriv (fun τ ↦ dgdGlobalEntropy P w_quad S_ent U_of_W (wtilde τ)) t = 0 := by
  obtain ⟨hnodal, hglob⟩ := hasDerivAt_dgdGlobalEntropy hsol hinv hgrad
  have hrate := dgdSpatialEntropyRate_eq_zero_of_isEntropyConservativeSBP hsbp hadm hinv
  exact ⟨hnodal, by rw [dgd_nodal_entropy_sum_eq hsol, hrate, neg_zero],
    by rw [hglob.deriv, hrate, neg_zero]⟩

/-- **Remark 5** (`template.tex:630-637`): prolongation does not commute with nonlinear
entropy-variable transformations $\bm{\mathcal{W}} = \nabla \mathcal{S}$. -/
theorem exists_prolongation_entropyVar_noncommute :
    ∃ (S_ent : (Fin 1 → ℝ) → ℝ) (W_ent : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (P : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℝ) (utilde : Fin 2 × Fin 1 → ℝ),
      StrictConvexOn ℝ Set.univ S_ent ∧ (∀ u, scalarGrad S_ent u = W_ent u) ∧
      (∑ ν : Fin 2, P 0 0 ν • W_ent (nodalSlice utilde ν)) ≠
        W_ent (∑ ν : Fin 2, P 0 0 ν • nodalSlice utilde ν) := by
  let S_ent : (Fin 1 → ℝ) → ℝ := fun u ↦ (u 0) ^ 4 / 4
  let W_ent : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ (u 0) ^ 3
  let P : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (2⁻¹ : ℝ)
  let utilde : Fin 2 × Fin 1 → ℝ := fun νc ↦ if νc.1 = 0 then 0 else 2
  refine ⟨S_ent, W_ent, P, utilde, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    have h0 : u 0 ≠ v 0 := fun h0 ↦ huv (by ext i; fin_cases i; exact h0)
    have hdiff_sq : 0 < (u 0 - v 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h0)
    have hpos_q : 0 < a ^ 2 * (2 * (u 0) ^ 2 + (u 0 + v 0) ^ 2) +
        3 * a * b * (u 0 + v 0) ^ 2 + b ^ 2 * (2 * (v 0) ^ 2 + (u 0 + v 0) ^ 2) := by
      rcases eq_or_ne (u 0) 0 with hu0 | hu0
      · have hv0 : v 0 ≠ 0 := by rwa [hu0, ne_comm] at h0
        have hb2 : 0 < b ^ 2 * (2 * (v 0) ^ 2) :=
          mul_pos (sq_pos_of_pos hb) (mul_pos zero_lt_two (sq_pos_of_ne_zero hv0))
        linarith [show 0 ≤ a ^ 2 * (2 * (u 0) ^ 2 + (u 0 + v 0) ^ 2) by positivity,
          show 0 ≤ 3 * a * b * (u 0 + v 0) ^ 2 by positivity,
          show 0 ≤ b ^ 2 * (u 0 + v 0) ^ 2 by positivity]
      · have ha2 : 0 < a ^ 2 * (2 * (u 0) ^ 2) :=
          mul_pos (sq_pos_of_pos ha) (mul_pos zero_lt_two (sq_pos_of_ne_zero hu0))
        linarith [show 0 ≤ a ^ 2 * (u 0 + v 0) ^ 2 by positivity,
          show 0 ≤ 3 * a * b * (u 0 + v 0) ^ 2 by positivity,
          show 0 ≤ b ^ 2 * (2 * (v 0) ^ 2 + (u 0 + v 0) ^ 2) by positivity]
    have hident : a * (u 0) ^ 4 + b * (v 0) ^ 4 - (a * u 0 + b * v 0) ^ 4 =
        a * b * (u 0 - v 0) ^ 2 * (a ^ 2 * (2 * (u 0) ^ 2 + (u 0 + v 0) ^ 2) +
          3 * a * b * (u 0 + v 0) ^ 2 + b ^ 2 * (2 * (v 0) ^ 2 + (u 0 + v 0) ^ 2)) := by
      calc a * (u 0) ^ 4 + b * (v 0) ^ 4 - (a * u 0 + b * v 0) ^ 4
          = (a + b) ^ 3 * (a * (u 0) ^ 4 + b * (v 0) ^ 4) - (a * u 0 + b * v 0) ^ 4 := by
              rw [hab, one_pow, one_mul]
        _ = _ := by ring
    have hp := mul_pos (mul_pos (mul_pos ha hb) hdiff_sq) hpos_q
    simp only [S_ent, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · intro u; ext i; fin_cases i
    let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
    have hfn : S_ent = fun v ↦ (4⁻¹ : ℝ) * (pr0 v) ^ 4 := by
      ext v; simp [S_ent, pr0, div_eq_inv_mul]
    have hderiv : HasFDerivAt S_ent (((u 0) ^ 3) • pr0) u := by
      rw [hfn]; refine (((pr0.hasFDerivAt (x := u)).pow 4).const_mul (4⁻¹ : ℝ)).congr_fderiv ?_
      ext w; simp only [smul_apply, pr0, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
    rw [scalarGrad_apply, hderiv.fderiv]; simp [W_ent, pr0]
  · intro hEq; have h0 := congr_fun hEq 0
    simp [W_ent, P, utilde, nodalSlice_apply, Fin.sum_univ_two] at h0; norm_num at h0

/-- **Remark 6** (`template.tex:639-641`): adopting conservative variables $\tilde{\bm{u}}$ via
$\tilde{\bm{w}} = \bm{\mathcal{W}}(\tilde{\bm{u}})$ preserves **Theorem 3** (stability). -/
theorem dgd_semidiscrete_entropy_stable_of_consState {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {S_ent : (Fin s → ℝ) → ℝ} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {utilde : ℝ → Fin K × Fin s → ℝ} {du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} {t : ℝ}
    (hsbp : IsEntropyStableSBP w_quad 𝒟 W_ent r)
    (hsol : IsDGDSemidiscreteSol P w_quad U_of_W r (fun τ ↦ liftNodeMap W_ent (utilde τ)) du_dt t)
    (hadm : ∀ k q, U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q) ∈ 𝒟)
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q)) =
      prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q)
    (hgrad : ∀ k q, DifferentiableAt ℝ S_ent
        (U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q)) ∧
      scalarGrad S_ent (U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q)) =
        W_ent (U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q))) :
    (∀ k q, prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q =
      ∑ ν : Fin K, P k q ν • W_ent (nodalSlice (utilde t) ν)) ∧
    deriv (fun τ ↦ dgdGlobalEntropy P w_quad S_ent U_of_W (liftNodeMap W_ent (utilde τ))) t ≤
      0 := by
  refine ⟨fun k q ↦ ?_, (dgd_semidiscrete_entropy_stable hsbp hsol hadm hinv hgrad).2.2⟩
  rw [prolongedEntropyNode_eq_sum]; simp only [nodalSlice_liftNodeMap]

/-- **Remark 6** (`template.tex:639-641`): adopting conservative variables $\tilde{\bm{u}}$ via
$\tilde{\bm{w}} = \bm{\mathcal{W}}(\tilde{\bm{u}})$ preserves **Theorem 3** (conservation). -/
theorem dgd_semidiscrete_entropy_conservative_of_consState {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {S_ent : (Fin s → ℝ) → ℝ} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {utilde : ℝ → Fin K × Fin s → ℝ} {du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ} {t : ℝ}
    (hsbp : IsEntropyConservativeSBP w_quad 𝒟 W_ent r)
    (hsol : IsDGDSemidiscreteSol P w_quad U_of_W r (fun τ ↦ liftNodeMap W_ent (utilde τ)) du_dt t)
    (hadm : ∀ k q, U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q) ∈ 𝒟)
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q)) =
      prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q)
    (hgrad : ∀ k q, DifferentiableAt ℝ S_ent
        (U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q)) ∧
      scalarGrad S_ent (U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q)) =
        W_ent (U_of_W (prolongedEntropyNode P (liftNodeMap W_ent (utilde t)) k q))) :
    deriv (fun τ ↦ dgdGlobalEntropy P w_quad S_ent U_of_W (liftNodeMap W_ent (utilde τ))) t = 0 :=
  (dgd_semidiscrete_entropy_conservative hsbp hsol hadm hinv hgrad).2.2

/-! ### 4. Relaxation Runge–Kutta Midpoint Discretization (§4.4, `template.tex:643-689`) -/

/-- Pairing `dgdMidpointResidual` (`\label{eq:DGD_midpoint}`) with $\tilde{\bm{w}}^{n+1/2}$
relates the midpoint jump to $-\Delta t\, R(\tilde{\bm{w}}^{n+1/2})$ (`template.tex:648-662`). -/
theorem dgdMidpointResidual_dotProduct_eq {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {dt : ℝ} {wn wStar : Fin K × Fin s → ℝ}
    (hmid : dgdMidpointResidual P w_quad U_of_W r dt wn wStar = 0) :
    ∑ k : Fin K, midpointState wStar wn ⬝ᵥ ((sysProlongation s (P k))ᵀ *ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
          (prolongedConsVec P U_of_W wStar k - prolongedConsVec P U_of_W wn k))) +
      dt * dgdSpatialEntropyRate P w_quad U_of_W r (midpointState wStar wn) = 0 := by
  have hdot : midpointState wStar wn ⬝ᵥ dgdMidpointResidual P w_quad U_of_W r dt wn wStar = 0 := by
    rw [hmid, dotProduct_zero]
  rw [dgdMidpointResidual_def, dotProduct_sum] at hdot
  have hsplit : ∀ k : Fin K, midpointState wStar wn ⬝ᵥ ((sysProlongation s (P k))ᵀ *ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
          (prolongedConsVec P U_of_W wStar k - prolongedConsVec P U_of_W wn k +
            dt • r (prolongedConsVec P U_of_W (midpointState wStar wn)) k))) =
      midpointState wStar wn ⬝ᵥ ((sysProlongation s (P k))ᵀ *ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
            (prolongedConsVec P U_of_W wStar k - prolongedConsVec P U_of_W wn k))) +
        dt * (midpointState wStar wn ⬝ᵥ ((sysProlongation s (P k))ᵀ *ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
            r (prolongedConsVec P U_of_W (midpointState wStar wn)) k))) := fun k ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum] at hdot
  rwa [← dgdSpatialEntropyRate_def] at hdot

/-- Explicit witness that the unrelaxed implicit-midpoint step ($\tilde{\bm{w}}^{n+1} =
\tilde{\bm{w}}^*$) fails to conserve or dissipate discrete entropy even for an entropy-conservative
SBP spatial operator satisfying `\label{eq:DGD_midpoint}` (`template.tex:657-662`). -/
theorem exists_midpoint_entropy_mismatch :
    ∃ (𝒟 : Set (Fin 1 → ℝ)) (S_ent : (Fin 1 → ℝ) → ℝ) (W_ent U_of_W : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (P : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℝ) (w_quad : ∀ _ : Fin 2, Fin 1 → ℝ)
      (r : (∀ _ : Fin 2, Fin 1 × Fin 1 → ℝ) → (∀ _ : Fin 2, Fin 1 × Fin 1 → ℝ))
      (dt : ℝ) (wn wStar : Fin 2 × Fin 1 → ℝ), 0 < dt ∧
      IsEntropyConservativeSBP w_quad 𝒟 W_ent r ∧
      (∀ u ∈ 𝒟, scalarGrad S_ent u = W_ent u ∧ (scalarHessian S_ent u).PosDef) ∧
      (∀ k q, U_of_W (prolongedEntropyNode P wn k q) ∈ 𝒟 ∧
        U_of_W (prolongedEntropyNode P wStar k q) ∈ 𝒟 ∧
        U_of_W (prolongedEntropyNode P (midpointState wStar wn) k q) ∈ 𝒟 ∧
        W_ent (U_of_W (prolongedEntropyNode P (midpointState wStar wn) k q)) =
          prolongedEntropyNode P (midpointState wStar wn) k q) ∧
      dgdMidpointResidual P w_quad U_of_W r dt wn wStar = 0 ∧
      ∑ k : Fin 2, midpointState wStar wn ⬝ᵥ ((sysProlongation 1 (P k))ᵀ *ᵥ
          (sysNormMatrix 1 (Matrix.diagonal (w_quad k)) *ᵥ
            (prolongedConsVec P U_of_W wStar k - prolongedConsVec P U_of_W wn k))) ≠
        dgdGlobalEntropy P w_quad S_ent U_of_W wStar -
          dgdGlobalEntropy P w_quad S_ent U_of_W wn ∧
      dgdGlobalEntropy P w_quad S_ent U_of_W wn < dgdGlobalEntropy P w_quad S_ent U_of_W wStar := by
  let 𝒟 : Set (Fin 1 → ℝ) := {u | 0 < u 0}; let S_ent : (Fin 1 → ℝ) → ℝ := fun u ↦ (u 0) ^ 3 / 3
  let W_ent : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ (u 0) ^ 2
  let U_of_W : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w _ ↦ Real.sqrt (w 0)
  let P : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℝ :=
    fun k ↦ Matrix.of fun _ ν ↦ if ν = k then 1 else 0
  let w_quad : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ ↦ 1; let dt : ℝ := 2 / 13
  let r : (∀ _ : Fin 2, Fin 1 × Fin 1 → ℝ) → (∀ _ : Fin 2, Fin 1 × Fin 1 → ℝ) :=
    fun u k _ ↦ if k = 0 then W_ent (nodalSlice (u 1) 0) 0 else -W_ent (nodalSlice (u 0) 0) 0
  let wn : Fin 2 × Fin 1 → ℝ := fun kc ↦ if kc.1 = 0 then 25 else 16
  let wStar : Fin 2 × Fin 1 → ℝ := fun kc ↦ if kc.1 = 0 then 1 else 36
  have hP_node : ∀ (v : Fin 2 × Fin 1 → ℝ) (k : Fin 2) (q : Fin 1),
      prolongedEntropyNode P v k q = fun _ ↦ v (k, 0) := fun v k q ↦ by
    rw [Subsingleton.elim q 0, prolongedEntropyNode_eq_sum]; ext i
    rw [Subsingleton.elim i 0]; fin_cases k <;> simp [P, nodalSlice_apply, Fin.sum_univ_two]
  have hmid_val : midpointState wStar wn = fun kc ↦ if kc.1 = 0 then 13 else 26 := by
    ext ⟨k, c⟩; rw [Subsingleton.elim c 0]
    fin_cases k <;> simp [midpointState_def, wn, wStar] <;> norm_num
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt36 : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsbp : IsEntropyConservativeSBP w_quad 𝒟 W_ent r := by
    rw [isEntropyConservativeSBP_iff]; refine ⟨fun _ _ ↦ by norm_num [w_quad], fun u _ ↦ ?_⟩
    simp_rw [sysNormMatrix_diagonal_dotProduct]
    simp [Fin.sum_univ_two, w_quad, dotProduct, r, W_ent]; ring
  have hadm_all : ∀ (k : Fin 2) (q : Fin 1), U_of_W (prolongedEntropyNode P wn k q) ∈ 𝒟 ∧
      U_of_W (prolongedEntropyNode P wStar k q) ∈ 𝒟 ∧
      U_of_W (prolongedEntropyNode P (midpointState wStar wn) k q) ∈ 𝒟 ∧
      W_ent (U_of_W (prolongedEntropyNode P (midpointState wStar wn) k q)) =
        prolongedEntropyNode P (midpointState wStar wn) k q := fun k q ↦ by
    rw [hP_node wn k q, hP_node wStar k q, hP_node (midpointState wStar wn) k q, hmid_val]
    fin_cases k
    · exact ⟨by simp [𝒟, U_of_W, wn, hsqrt25], by simp [𝒟, U_of_W, wStar],
        show 0 < Real.sqrt 13 by positivity, by ext i; simp [W_ent, U_of_W, Real.sq_sqrt]⟩
    · exact ⟨by simp [𝒟, U_of_W, wn, hsqrt16], by simp [𝒟, U_of_W, wStar, hsqrt36],
        show 0 < Real.sqrt 26 by positivity, by ext i; simp [W_ent, U_of_W, Real.sq_sqrt]⟩
  have hmid_res : dgdMidpointResidual P w_quad U_of_W r dt wn wStar = 0 := by
    rw [dgdMidpointResidual_def]
    have hcons_wn : ∀ j : Fin 2, prolongedConsVec P U_of_W wn j =
        fun _ ↦ if j = 0 then 5 else 4 := fun j ↦ by
      ext ⟨q, d⟩; rw [prolongedConsVec_def, liftNodeMap_apply, ← prolongedEntropyNode_def, hP_node]
      fin_cases j <;> simp [U_of_W, wn, hsqrt25, hsqrt16]
    have hcons_ws : ∀ j : Fin 2, prolongedConsVec P U_of_W wStar j =
        fun _ ↦ if j = 0 then 1 else 6 := fun j ↦ by
      ext ⟨q, d⟩; rw [prolongedConsVec_def, liftNodeMap_apply, ← prolongedEntropyNode_def, hP_node]
      fin_cases j <;> simp [U_of_W, wStar, hsqrt36]
    have hr_mid : ∀ j : Fin 2, r (prolongedConsVec P U_of_W (midpointState wStar wn)) j =
        fun _ ↦ if j = 0 then 26 else -13 := fun j ↦ by
      ext ⟨q, d⟩; have h0 := congr_fun (hadm_all 0 0).2.2.2 0
      have h1 := congr_fun (hadm_all 1 0).2.2.2 0; fin_cases j
      · change W_ent (nodalSlice (prolongedConsVec P U_of_W (midpointState wStar wn) 1) 0) 0 = 26
        rw [nodalSlice_prolongedConsVec, h1, hP_node, hmid_val]; simp
      · change -W_ent (nodalSlice (prolongedConsVec P U_of_W (midpointState wStar wn) 0) 0) 0 = -13
        rw [nodalSlice_prolongedConsVec, h0, hP_node, hmid_val]; simp
    ext ⟨k, c⟩; rw [Subsingleton.elim c 0]
    fin_cases k <;> simp [Fin.sum_univ_two, hcons_wn, hcons_ws, hr_mid, Matrix.mulVec, dotProduct,
      P, w_quad, dt, Fintype.sum_prod_type] <;> norm_num
  refine ⟨𝒟, S_ent, W_ent, U_of_W, P, w_quad, r, dt, wn, wStar, by norm_num [dt], hsbp, ?_,
    hadm_all, hmid_res, ?_, ?_⟩
  · intro u hu
    let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
    have hgrad_all : ∀ v : Fin 1 → ℝ, scalarGrad S_ent v = W_ent v := fun v ↦ by
      ext i; fin_cases i
      have hfnS : S_ent = fun y ↦ (3⁻¹ : ℝ) * (pr0 y) ^ 3 := by
        ext y; simp [S_ent, pr0, div_eq_inv_mul]
      have hfd : HasFDerivAt S_ent (((v 0) ^ 2) • pr0) v := by
        rw [hfnS]; refine (((pr0.hasFDerivAt (x := v)).pow 3).const_mul (3⁻¹ : ℝ)).congr_fderiv ?_
        ext y; simp only [smul_apply, pr0, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
      rw [scalarGrad_apply, hfd.fderiv]; simp [W_ent, pr0]
    refine ⟨hgrad_all u, ?_⟩; rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hhess : scalarHessian S_ent u 0 0 = 2 * u 0 := by
      rw [scalarHessian_apply]
      have hfn : (fun v ↦ scalarGrad S_ent v 0) = fun x ↦ (pr0 x) ^ 2 := by
        ext v; rw [hgrad_all v]; rfl
      rw [hfn, ((pr0.hasFDerivAt (x := u)).pow 2).fderiv]; simp [pr0]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hu0 : 0 < u 0 := hu
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, hhess]
    have hpos : 0 < 2 * u 0 * (x 0) ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hx0)
    linarith [show x 0 * (2 * u 0 * x 0) = 2 * u 0 * (x 0) ^ 2 by ring]
  · have hglob_wn : dgdGlobalEntropy P w_quad S_ent U_of_W wn = 63 := by
      rw [dgdGlobalEntropy_def]
      simp [Fin.sum_univ_two, hP_node, w_quad, S_ent, U_of_W, wn, hsqrt25, hsqrt16]; norm_num
    have hglob_ws : dgdGlobalEntropy P w_quad S_ent U_of_W wStar = 217 / 3 := by
      rw [dgdGlobalEntropy_def]
      simp [Fin.sum_univ_two, hP_node, w_quad, S_ent, U_of_W, wStar, hsqrt36]; norm_num
    have hbal := dgdMidpointResidual_dotProduct_eq hmid_res
    rw [dgdSpatialEntropyRate_eq_zero_of_isEntropyConservativeSBP hsbp
      (fun k q ↦ (hadm_all k q).2.2.1) (fun k q ↦ (hadm_all k q).2.2.2), mul_zero, add_zero] at hbal
    rw [hbal, hglob_ws, hglob_wn]; norm_num
  · rw [dgdGlobalEntropy_def, dgdGlobalEntropy_def]
    simp [Fin.sum_univ_two, hP_node, w_quad, S_ent, U_of_W, wn, wStar, hsqrt25, hsqrt16, hsqrt36]
    norm_num

/-- Trivial root $\beta = 0$ of the scalar RRK relaxation equation (`\label{eq:RRK_residual}`,
`template.tex:677-680`). -/
@[simp, grind =] theorem rrkResidual_zero {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ) (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (S_ent : (Fin s → ℝ) → ℝ) (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (dt : ℝ) (wn wStar : Fin K × Fin s → ℝ) :
    rrkResidual P w_quad S_ent U_of_W r dt wn wStar 0 = 0 := by
  rw [rrkResidual_def, rrkUpdate_zero]; ring

/-- Exact single-step RRK total-entropy change $S(\tilde{\bm{w}}^{n+1}_\beta) -
S(\tilde{\bm{w}}^n) = -\beta \Delta t\, R(\tilde{\bm{w}}^{n+1/2})$ (`template.tex:665-680`). -/
theorem dgdGlobalEntropy_rrkUpdate_sub {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {S_ent : (Fin s → ℝ) → ℝ} {U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {dt : ℝ} {wn wStar : Fin K × Fin s → ℝ} {β : ℝ}
    (hrrk : rrkResidual P w_quad S_ent U_of_W r dt wn wStar β = 0) :
    dgdGlobalEntropy P w_quad S_ent U_of_W (rrkUpdate wn wStar β) -
      dgdGlobalEntropy P w_quad S_ent U_of_W wn =
        -β * dt * dgdSpatialEntropyRate P w_quad U_of_W r (midpointState wStar wn) := by
  rw [rrkResidual_def] at hrrk; linarith

/-- Single-step RRK entropy conservation $\Delta S^{n+1} = 0$ (`\label{eq:RRK_update}`,
`\label{eq:RRK_residual}`, `template.tex:665-680, 856-860`). -/
theorem dgdGlobalEntropy_rrkUpdate_eq_of_isEntropyConservativeSBP {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {S_ent : (Fin s → ℝ) → ℝ} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {dt : ℝ} {wn wStar : Fin K × Fin s → ℝ} {β : ℝ}
    (hsbp : IsEntropyConservativeSBP w_quad 𝒟 W_ent r)
    (hadm : ∀ k q, U_of_W (prolongedEntropyNode P (midpointState wStar wn) k q) ∈ 𝒟)
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P (midpointState wStar wn) k q)) =
      prolongedEntropyNode P (midpointState wStar wn) k q)
    (hrrk : rrkResidual P w_quad S_ent U_of_W r dt wn wStar β = 0) :
    dgdGlobalEntropy P w_quad S_ent U_of_W (rrkUpdate wn wStar β) =
      dgdGlobalEntropy P w_quad S_ent U_of_W wn := by
  have hsub := dgdGlobalEntropy_rrkUpdate_sub hrrk
  rw [dgdSpatialEntropyRate_eq_zero_of_isEntropyConservativeSBP hsbp hadm hinv, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Single-step RRK entropy stability $\Delta S^{n+1} \le 0$ (`\label{eq:RRK_update}`,
`\label{eq:RRK_residual}`, `template.tex:665-680, 856-860`). -/
theorem dgdGlobalEntropy_rrkUpdate_le_of_isEntropyStableSBP {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {S_ent : (Fin s → ℝ) → ℝ} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {dt : ℝ} {wn wStar : Fin K × Fin s → ℝ} {β : ℝ} (hsbp : IsEntropyStableSBP w_quad 𝒟 W_ent r)
    (hβ : 0 ≤ β) (hdt : 0 ≤ dt)
    (hadm : ∀ k q, U_of_W (prolongedEntropyNode P (midpointState wStar wn) k q) ∈ 𝒟)
    (hinv : ∀ k q, W_ent (U_of_W (prolongedEntropyNode P (midpointState wStar wn) k q)) =
      prolongedEntropyNode P (midpointState wStar wn) k q)
    (hrrk : rrkResidual P w_quad S_ent U_of_W r dt wn wStar β = 0) :
    dgdGlobalEntropy P w_quad S_ent U_of_W (rrkUpdate wn wStar β) ≤
      dgdGlobalEntropy P w_quad S_ent U_of_W wn := by
  have hsub := dgdGlobalEntropy_rrkUpdate_sub hrrk
  linarith [mul_nonneg (mul_nonneg hβ hdt)
    (dgdSpatialEntropyRate_nonneg_of_isEntropyStableSBP hsbp hadm hinv)]

/-- Multi-step RRK entropy stability $S(\tilde{\bm{w}}^N) \le S(\tilde{\bm{w}}^0)$ across $N$
steps (`\label{implicit_rrk}`, `template.tex:645-680, 856-860`). -/
theorem dgdGlobalEntropy_rrk_trajectory_le {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {S_ent : (Fin s → ℝ) → ℝ} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {wSeq wStarSeq : ℕ → Fin K × Fin s → ℝ} {dtSeq βSeq : ℕ → ℝ}
    (hsbp : IsEntropyStableSBP w_quad 𝒟 W_ent r) (N : ℕ)
    (hstep : ∀ n < N, wSeq (n + 1) = rrkUpdate (wSeq n) (wStarSeq n) (βSeq n))
    (hβ : ∀ n < N, 0 ≤ βSeq n) (hdt : ∀ n < N, 0 ≤ dtSeq n)
    (hadm : ∀ n < N, ∀ k q,
      U_of_W (prolongedEntropyNode P (midpointState (wStarSeq n) (wSeq n)) k q) ∈ 𝒟)
    (hinv : ∀ n < N, ∀ k q,
      W_ent (U_of_W (prolongedEntropyNode P (midpointState (wStarSeq n) (wSeq n)) k q)) =
        prolongedEntropyNode P (midpointState (wStarSeq n) (wSeq n)) k q)
    (hrrk : ∀ n < N,
      rrkResidual P w_quad S_ent U_of_W r (dtSeq n) (wSeq n) (wStarSeq n) (βSeq n) = 0) :
    dgdGlobalEntropy P w_quad S_ent U_of_W (wSeq N) ≤
      dgdGlobalEntropy P w_quad S_ent U_of_W (wSeq 0) := by
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    have hn : n < n + 1 := Nat.lt_succ_self n
    rw [hstep n hn]
    exact (dgdGlobalEntropy_rrkUpdate_le_of_isEntropyStableSBP hsbp (hβ n hn) (hdt n hn)
      (hadm n hn) (hinv n hn) (hrrk n hn)).trans (ih
        (fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm)) (fun m hm ↦ hβ m (Nat.lt_succ_of_lt hm))
        (fun m hm ↦ hdt m (Nat.lt_succ_of_lt hm)) (fun m hm ↦ hadm m (Nat.lt_succ_of_lt hm))
        (fun m hm ↦ hinv m (Nat.lt_succ_of_lt hm)) (fun m hm ↦ hrrk m (Nat.lt_succ_of_lt hm)))

/-- Multi-step RRK entropy conservation $S(\tilde{\bm{w}}^N) = S(\tilde{\bm{w}}^0)$ across $N$
steps (`\label{implicit_rrk}`, `template.tex:645-680, 856-860`). -/
theorem dgdGlobalEntropy_rrk_trajectory_eq {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {𝒟 : Set (Fin s → ℝ)} {S_ent : (Fin s → ℝ) → ℝ} {W_ent U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)}
    {wSeq wStarSeq : ℕ → Fin K × Fin s → ℝ} {dtSeq βSeq : ℕ → ℝ}
    (hsbp : IsEntropyConservativeSBP w_quad 𝒟 W_ent r) (N : ℕ)
    (hstep : ∀ n < N, wSeq (n + 1) = rrkUpdate (wSeq n) (wStarSeq n) (βSeq n))
    (hadm : ∀ n < N, ∀ k q,
      U_of_W (prolongedEntropyNode P (midpointState (wStarSeq n) (wSeq n)) k q) ∈ 𝒟)
    (hinv : ∀ n < N, ∀ k q,
      W_ent (U_of_W (prolongedEntropyNode P (midpointState (wStarSeq n) (wSeq n)) k q)) =
        prolongedEntropyNode P (midpointState (wStarSeq n) (wSeq n)) k q)
    (hrrk : ∀ n < N,
      rrkResidual P w_quad S_ent U_of_W r (dtSeq n) (wSeq n) (wStarSeq n) (βSeq n) = 0) :
    dgdGlobalEntropy P w_quad S_ent U_of_W (wSeq N) =
      dgdGlobalEntropy P w_quad S_ent U_of_W (wSeq 0) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have hn : n < n + 1 := Nat.lt_succ_self n
    rw [hstep n hn, dgdGlobalEntropy_rrkUpdate_eq_of_isEntropyConservativeSBP hsbp
      (hadm n hn) (hinv n hn) (hrrk n hn)]
    exact ih (fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm))
      (fun m hm ↦ hadm m (Nat.lt_succ_of_lt hm)) (fun m hm ↦ hinv m (Nat.lt_succ_of_lt hm))
      (fun m hm ↦ hrrk m (Nat.lt_succ_of_lt hm))

/-- Block-diagonal compound matrix $\mathrm{diag}_{q=1}^m(\mathsf{B}_q)$ on $\mathrm{Fin}\, m \times
\mathrm{Fin}\, s$ (`\label{remark:explicit}`, `template.tex:682-688, 880-885`). -/
def nodalBlockDiag {m s : ℕ} (B : Fin m → Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
  Matrix.of fun qc rd ↦ if qc.1 = rd.1 then B qc.1 qc.2 rd.2 else 0

theorem nodalBlockDiag_def {m s : ℕ} (B : Fin m → Matrix (Fin s) (Fin s) ℝ) :
    nodalBlockDiag B = Matrix.of fun qc rd ↦ if qc.1 = rd.1 then B qc.1 qc.2 rd.2 else 0 := by rfl

@[simp, grind =] theorem nodalBlockDiag_apply {m s : ℕ} (B : Fin m → Matrix (Fin s) (Fin s) ℝ)
    (qc rd : Fin m × Fin s) :
    nodalBlockDiag B qc rd = if qc.1 = rd.1 then B qc.1 qc.2 rd.2 else 0 := by rfl

@[simp, grind =] theorem nodalBlockDiag_mulVec_apply {m s : ℕ}
    (B : Fin m → Matrix (Fin s) (Fin s) ℝ) (v : Fin m × Fin s → ℝ) (q : Fin m) (c : Fin s) :
    (nodalBlockDiag B *ᵥ v) (q, c) = (B q *ᵥ nodalSlice v q) c := by
  simp [Matrix.mulVec, dotProduct, nodalBlockDiag_apply, nodalSlice_apply, Fintype.sum_prod_type]

/-- Exact Fréchet derivative of $\tilde{\bm{w}} \mapsto \bm{u}_k(\tilde{\bm{w}})$ on element $k$
(`\label{remark:explicit}`, `template.tex:682-688, 880-885`). -/
theorem hasFDerivAt_prolongedConsVec {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ) {U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    {w₀ : Fin K × Fin s → ℝ} (k : Fin K)
    (hU : ∀ q : Fin (n_q k), DifferentiableAt ℝ U_of_W (prolongedEntropyNode P w₀ k q)) :
    HasFDerivAt (fun wtilde ↦ prolongedConsVec P U_of_W wtilde k)
      (((nodalBlockDiag fun q ↦ vecJacobian U_of_W (prolongedEntropyNode P w₀ k q)) *
        sysProlongation s (P k)).mulVecLin.toContinuousLinearMap) w₀ := by
  refine hasFDerivAt_pi'' fun ⟨q, c⟩ ↦ ?_
  let pkCLM := (sysProlongation s (P k)).mulVecLin.toContinuousLinearMap
  let nodeCLM : (Fin K × Fin s → ℝ) →L[ℝ] (Fin s → ℝ) :=
    ContinuousLinearMap.pi fun d ↦ (ContinuousLinearMap.proj (R := ℝ) (q, d)).comp pkCLM
  have hnode_eq : ∀ wtilde, nodeCLM wtilde = prolongedEntropyNode P wtilde k q := fun wtilde ↦ by
    ext d; simp [nodeCLM, pkCLM, prolongedEntropyNode_def, prolongedEntropyVec_def]
  let prc : (Fin s → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) c
  have hU0 : HasFDerivAt U_of_W (fderiv ℝ U_of_W (nodeCLM w₀)) (nodeCLM w₀) := by
    rw [hnode_eq w₀]; exact (hU q).hasFDerivAt
  have hcomp := prc.hasFDerivAt.comp w₀ (hU0.comp w₀ nodeCLM.hasFDerivAt)
  have hfn : (fun wtilde ↦ prolongedConsVec P U_of_W wtilde k (q, c)) = prc ∘ U_of_W ∘ nodeCLM := by
    ext wtilde; rw [Function.comp_apply, Function.comp_apply, hnode_eq wtilde, prolongedConsVec_def,
      liftNodeMap_apply, ← prolongedEntropyNode_def]; rfl
  rw [hfn]; refine hcomp.congr_fderiv ?_; ext δw
  simp only [ContinuousLinearMap.comp_apply, prc, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
    nodalBlockDiag_mulVec_apply, hnode_eq w₀]
  have hslice : nodalSlice (sysProlongation s (P k) *ᵥ δw) q = nodeCLM δw := by
    rw [hnode_eq δw, prolongedEntropyNode_def, prolongedEntropyVec_def]
  rw [hslice, ← fderiv_vec_eq_mulVec (hU q)]

/-- **Remark 7** (`\label{remark:explicit}`, `template.tex:682-688`): the Fréchet derivative of
`dgdForwardEulerResidual` at $\tilde{\bm{w}}^*$ equals $\tilde{\mathsf{M}}(\tilde{\bm{w}}^*)$. -/
theorem hasFDerivAt_dgdForwardEulerResidual {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ) (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    {U_of_W : (Fin s → ℝ) → (Fin s → ℝ)}
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (dt : ℝ) (wn wStar : Fin K × Fin s → ℝ)
    (hU : ∀ k q, DifferentiableAt ℝ U_of_W (prolongedEntropyNode P wStar k q)) :
    HasFDerivAt (fun w ↦ dgdForwardEulerResidual P w_quad U_of_W r dt wn w)
      ((dgdMassJacobian P w_quad
        (fun k ↦ nodalBlockDiag fun q ↦ vecJacobian U_of_W (prolongedEntropyNode P wStar k q))
        ).mulVecLin.toContinuousLinearMap) wStar := by
  let J_u := fun k ↦ nodalBlockDiag fun q ↦ vecJacobian U_of_W (prolongedEntropyNode P wStar k q)
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasFDerivAt (fun w ↦ (sysProlongation s (P k))ᵀ *ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
            (prolongedConsVec P U_of_W w k - prolongedConsVec P U_of_W wn k +
              dt • r (prolongedConsVec P U_of_W wn) k)))
        ((((sysProlongation s (P k))ᵀ * sysNormMatrix s (Matrix.diagonal (w_quad k))) *
          (J_u k * sysProlongation s (P k))).mulVecLin.toContinuousLinearMap) wStar := by
    intro k _
    let Tk := (sysProlongation s (P k))ᵀ * sysNormMatrix s (Matrix.diagonal (w_quad k))
    let TkCLM := Tk.mulVecLin.toContinuousLinearMap
    let ck := -prolongedConsVec P U_of_W wn k + dt • r (prolongedConsVec P U_of_W wn) k
    have hcomp := TkCLM.hasFDerivAt.comp wStar
      ((hasFDerivAt_prolongedConsVec P k (hU k)).add_const ck)
    have hfn : (fun w ↦ (sysProlongation s (P k))ᵀ *ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
          (prolongedConsVec P U_of_W w k - prolongedConsVec P U_of_W wn k +
            dt • r (prolongedConsVec P U_of_W wn) k))) =
        TkCLM ∘ fun w ↦ prolongedConsVec P U_of_W w k + ck := by
      ext w qc; simp only [Function.comp_apply, TkCLM, Tk, ck, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, sub_eq_add_neg, add_assoc]
    rw [hfn]; refine hcomp.congr_fderiv ?_; ext δw; simp [TkCLM, Tk, J_u, Matrix.mulVec_mulVec]
  have hs := HasFDerivAt.sum hterm
  have hfn : (fun w ↦ dgdForwardEulerResidual P w_quad U_of_W r dt wn w) =
      ∑ k : Fin K, fun w ↦ (sysProlongation s (P k))ᵀ *ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
          (prolongedConsVec P U_of_W w k - prolongedConsVec P U_of_W wn k +
            dt • r (prolongedConsVec P U_of_W wn) k)) := by
    ext w qc; rw [dgdForwardEulerResidual_def]; simp [Finset.sum_apply]
  rw [hfn]; refine hs.congr_fderiv ?_
  ext δw qc; rw [dgdMassJacobian_def]; simp [J_u, Finset.sum_apply, Matrix.mul_assoc]

/-! ### 5. Linearized DGD Jacobians and Generalized Eigenvalues (§5.5, `template.tex:871-906`) -/

/-- Quadratic-form expansion $\bm{x}^\top \tilde{\mathsf{M}} \bm{y} = \sum_{k,q} (\mathsf{H}_k)_{qq}
\bm{w}_{k,q}(\bm{x})^\top \mathsf{J}_{k,q}\, \bm{w}_{k,q}(\bm{y})$ (`template.tex:880-885`). -/
theorem dgdMassJacobian_dotProduct_mulVec {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ) (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (J_node : ∀ k : Fin K, Fin (n_q k) → Matrix (Fin s) (Fin s) ℝ) (x y : Fin K × Fin s → ℝ) :
    x ⬝ᵥ (dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k)) *ᵥ y) =
      ∑ k : Fin K, ∑ q : Fin (n_q k), w_quad k q *
        (prolongedEntropyNode P x k q ⬝ᵥ (J_node k q *ᵥ prolongedEntropyNode P y k q)) := by
  rw [dgdMassJacobian_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, wtilde_dotProduct_sysProlongation_transpose,
    sysNormMatrix_diagonal_dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hslice : nodalSlice (nodalBlockDiag (J_node k) *ᵥ (sysProlongation s (P k) *ᵥ y)) q =
      J_node k q *ᵥ prolongedEntropyNode P y k q := by
    ext c; rw [nodalSlice_apply, nodalBlockDiag_mulVec_apply, prolongedEntropyNode_def,
      prolongedEntropyVec_def]
  rw [← prolongedEntropyNode_def, hslice]

/-- **Remark 7** (`\label{remark:explicit}`, `template.tex:682-688`): for nonlinear
$\bm{\mathcal{U}}$, the Jacobian of `dgdForwardEulerResidual` depends on $\tilde{\bm{w}}^*$. -/
theorem exists_dgdForwardEulerResidual_nonconstant_jacobian :
    ∃ (P : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ) (w_quad : ∀ _ : Fin 1, Fin 1 → ℝ)
      (U_of_W : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (r : (∀ _ : Fin 1, Fin 1 × Fin 1 → ℝ) → (∀ _ : Fin 1, Fin 1 × Fin 1 → ℝ))
      (dt : ℝ) (wn w₁ w₂ : Fin 1 × Fin 1 → ℝ), ContDiff ℝ ⊤ U_of_W ∧
      fderiv ℝ (fun w ↦ dgdForwardEulerResidual P w_quad U_of_W r dt wn w) w₁ ≠
        fderiv ℝ (fun w ↦ dgdForwardEulerResidual P w_quad U_of_W r dt wn w) w₂ := by
  let P : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let w_quad : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  let U_of_W : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w _ ↦ (pr0 w) ^ 2
  let r : (∀ _ : Fin 1, Fin 1 × Fin 1 → ℝ) → (∀ _ : Fin 1, Fin 1 × Fin 1 → ℝ) := 0
  let wn : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1
  let w₁ : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1
  let w₂ : Fin 1 × Fin 1 → ℝ := fun _ ↦ 2
  have hU_smooth : ContDiff ℝ ⊤ U_of_W := contDiff_pi.mpr fun _ ↦ pr0.contDiff.pow 2
  have hU_diff : ∀ v, DifferentiableAt ℝ U_of_W v := fun _ ↦
    hU_smooth.contDiffAt.differentiableAt (by simp)
  have hjac : ∀ x : Fin 1 → ℝ, vecJacobian U_of_W x 0 0 = 2 * x 0 := fun x ↦ by
    rw [vecJacobian_apply]; change fderiv ℝ (fun v ↦ (pr0 v) ^ 2) x (Pi.single 0 1) = 2 * x 0
    rw [((pr0.hasFDerivAt (x := x)).pow 2).fderiv]; simp [pr0]
  refine ⟨P, w_quad, U_of_W, r, 1, wn, w₁, w₂, hU_smooth, fun hEq ↦ ?_⟩
  have hf1 := (hasFDerivAt_dgdForwardEulerResidual P w_quad r 1 wn w₁ fun _ _ ↦ hU_diff _).fderiv
  have hf2 := (hasFDerivAt_dgdForwardEulerResidual P w_quad r 1 wn w₂ fun _ _ ↦ hU_diff _).fderiv
  let e : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1
  have hval : e ⬝ᵥ fderiv ℝ (fun w ↦ dgdForwardEulerResidual P w_quad U_of_W r 1 wn w) w₁ e =
      e ⬝ᵥ fderiv ℝ (fun w ↦ dgdForwardEulerResidual P w_quad U_of_W r 1 wn w) w₂ e := by rw [hEq]
  rw [hf1, hf2] at hval
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    dgdMassJacobian_dotProduct_mulVec] at hval
  have hnode : ∀ v : Fin 1 × Fin 1 → ℝ, prolongedEntropyNode P v 0 0 = fun _ ↦ v (0, 0) := by
    intro v; rw [prolongedEntropyNode_eq_sum]; ext i; rw [Subsingleton.elim i 0]
    simp [P, nodalSlice_apply]
  simp only [Fin.sum_univ_one, hnode, w_quad, one_mul, dotProduct, Matrix.mulVec, hjac, e, w₁,
    w₂] at hval
  norm_num at hval

/-- Positive definiteness of $\tilde{\mathsf{M}}$ when quadrature weights are positive, nodal state
Jacobians are positive definite, and `stackedProlongationTranspose P` has rank $K$
(`template.tex:419, 880-885`). -/
theorem posDef_dgdMassJacobian {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {J_node : ∀ k : Fin K, Fin (n_q k) → Matrix (Fin s) (Fin s) ℝ}
    (hw : ∀ k q, 0 < w_quad k q) (hJ : ∀ k q, (J_node k q).PosDef)
    (hrank : (stackedProlongationTranspose P).rank = K) :
    (dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k))).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
    have hbij : ∀ a b : Fin K × Fin s,
        dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k)) a b = Pi.single a 1 ⬝ᵥ
          (dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k)) *ᵥ Pi.single b 1) :=
      fun a b ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hbij j i, hbij i j, dgdMassJacobian_dotProduct_mulVec, dgdMassJacobian_dotProduct_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    have hsym : (J_node k q)ᵀ = J_node k q := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (hJ k q).1.eq]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
  · intro x hx; simp only [star_trivial]; rw [dgdMassJacobian_dotProduct_mulVec]
    have hnonneg : ∀ (k : Fin K) (q : Fin (n_q k)), 0 ≤ w_quad k q *
        (prolongedEntropyNode P x k q ⬝ᵥ (J_node k q *ᵥ prolongedEntropyNode P x k q)) := by
      intro k q; by_cases h0 : prolongedEntropyNode P x k q = 0
      · simp [h0]
      · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (hJ k q)).2 h0
        simp only [star_trivial] at hpos; exact mul_nonneg (le_of_lt (hw k q)) (le_of_lt hpos)
    have hex_coord : ∃ ν₀ : Fin K, ∃ c₀ : Fin s, x (ν₀, c₀) ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext fun ⟨ν, c⟩ ↦ hall ν c)
    obtain ⟨ν₀, c₀, hx0⟩ := hex_coord
    let xc : Fin K → ℝ := fun ν ↦ x (ν, c₀)
    have hxc_ne : xc ≠ 0 := fun h0 ↦ hx0 (congr_fun h0 ν₀)
    have hinj : Function.Injective (stackedProlongationTranspose P).vecMul := by
      rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_fin]; exact hrank
    have hvec_ne : xc ᵥ* stackedProlongationTranspose P ≠ 0 := fun h0 ↦
      hxc_ne (hinj (by simpa only [Matrix.zero_vecMul] using h0))
    have hex_kq : ∃ k₀ : Fin K, ∃ q₀ : Fin (n_q k₀),
        (xc ᵥ* stackedProlongationTranspose P) ⟨k₀, q₀⟩ ≠ 0 := by
      by_contra hall; push Not at hall; exact hvec_ne (funext fun ⟨k, q⟩ ↦ hall k q)
    obtain ⟨k₀, q₀, hkq0⟩ := hex_kq
    have hnode_ne : prolongedEntropyNode P x k₀ q₀ ≠ 0 := by
      intro h0; apply hkq0; have hc := congr_fun h0 c₀; rw [prolongedEntropyNode_eq_sum] at hc
      simpa [Matrix.vecMul, dotProduct, xc, nodalSlice_apply, mul_comm] using hc
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (hJ k₀ q₀)).2 hnode_ne
    simp only [star_trivial] at hpos
    exact Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun q _ ↦ hnonneg k q)
      ⟨k₀, Finset.mem_univ k₀, Finset.sum_pos' (fun q _ ↦ hnonneg k₀ q)
        ⟨q₀, Finset.mem_univ q₀, mul_pos (hw k₀ q₀) hpos⟩⟩

/-- Invertibility of the global linearized DGD temporal Jacobian $\tilde{\mathsf{M}}$
(`template.tex:876-885`). -/
theorem isUnit_dgdMassJacobian {K s : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ} {w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {J_node : ∀ k : Fin K, Fin (n_q k) → Matrix (Fin s) (Fin s) ℝ}
    (hw : ∀ k q, 0 < w_quad k q) (hJ : ∀ k q, (J_node k q).PosDef)
    (hrank : (stackedProlongationTranspose P).rank = K) :
    IsUnit (dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k))) :=
  (posDef_dgdMassJacobian hw hJ hrank).isUnit

/-- Exact Fréchet linearization of $\tilde{\bm{w}} \mapsto \sum_{k=1}^K \overline{\mathsf{P}}_k^\top
\bm{g}_k(\overline{\mathsf{P}}_k \tilde{\bm{w}})$ around $\tilde{\bm{w}}_0$, yielding
$\tilde{\mathsf{J}}$ (`template.tex:880-885`). -/
theorem hasFDerivAt_dgd_spatial_term {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    {g : ∀ k : Fin K, (Fin (n_q k) × Fin s → ℝ) → (Fin (n_q k) × Fin s → ℝ)}
    {dr_dw : ∀ k : Fin K, Matrix (Fin (n_q k) × Fin s) (Fin (n_q k) × Fin s) ℝ}
    {w₀ : Fin K × Fin s → ℝ} (hg : ∀ k : Fin K, HasFDerivAt (g k)
      ((dr_dw k).mulVecLin.toContinuousLinearMap) (prolongedEntropyVec P w₀ k)) :
    HasFDerivAt
      (fun wtilde ↦ ∑ k : Fin K, (sysProlongation s (P k))ᵀ *ᵥ g k (prolongedEntropyVec P wtilde k))
      ((dgdSpatialJacobian P dr_dw).mulVecLin.toContinuousLinearMap) w₀ := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasFDerivAt (fun wtilde ↦ (sysProlongation s (P k))ᵀ *ᵥ g k (prolongedEntropyVec P wtilde k))
        (((sysProlongation s (P k))ᵀ * dr_dw k *
          sysProlongation s (P k)).mulVecLin.toContinuousLinearMap) w₀ := by
    intro k _
    let Pk := (sysProlongation s (P k)).mulVecLin.toContinuousLinearMap
    let PkT := (sysProlongation s (P k))ᵀ.mulVecLin.toContinuousLinearMap
    have hpeq : Pk w₀ = prolongedEntropyVec P w₀ k := by rw [prolongedEntropyVec_def]; rfl
    have hgk : HasFDerivAt (g k) ((dr_dw k).mulVecLin.toContinuousLinearMap) (Pk w₀) := by
      rw [hpeq]; exact hg k
    have hcomp := PkT.hasFDerivAt.comp w₀ (hgk.comp w₀ Pk.hasFDerivAt)
    have hfn : (fun wtilde ↦ (sysProlongation s (P k))ᵀ *ᵥ g k (prolongedEntropyVec P wtilde k)) =
        PkT ∘ g k ∘ Pk := by
      ext wtilde qc; simp only [Function.comp_apply, Pk, PkT, prolongedEntropyVec_def,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    rw [hfn]; refine hcomp.congr_fderiv ?_; ext δw qc
    simp only [ContinuousLinearMap.comp_apply, Pk, PkT, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsum := HasFDerivAt.sum hterm
  have hfn : (fun wtilde ↦ ∑ k : Fin K,
      (sysProlongation s (P k))ᵀ *ᵥ g k (prolongedEntropyVec P wtilde k)) = ∑ k : Fin K,
        fun wtilde ↦ (sysProlongation s (P k))ᵀ *ᵥ g k (prolongedEntropyVec P wtilde k) := by
    ext wtilde qc; simp [Finset.sum_apply]
  rw [hfn]; refine hsum.congr_fderiv ?_
  ext δw qc; rw [dgdSpatialJacobian_def]; simp [Finset.sum_apply]

/-- Equivalence between $\tilde{\mathsf{M}} \dot{\tilde{\bm{w}}}' + \tilde{\mathsf{J}}
\tilde{\bm{w}}' = \tilde{\mathsf{M}} \bm{b}$ and $\dot{\tilde{\bm{w}}}' = \tilde{\mathsf{A}}
\tilde{\bm{w}}' + \bm{b}$ (`template.tex:875-885`). -/
theorem dgd_linearized_ode_iff {K s : ℕ}
    {Mtilde Jtilde : Matrix (Fin K × Fin s) (Fin K × Fin s) ℝ} (hM : IsUnit Mtilde)
    (wdot wPerturb b : Fin K × Fin s → ℝ) :
    Mtilde *ᵥ wdot + Jtilde *ᵥ wPerturb = Mtilde *ᵥ b ↔
      wdot = dgdLinearizedMatrix Mtilde Jtilde *ᵥ wPerturb + b := by
  have hdet : IsUnit Mtilde.det := (Matrix.isUnit_iff_isUnit_det Mtilde).mp hM
  rw [dgdLinearizedMatrix_def]; constructor
  · intro h; rw [add_comm] at h
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mtilde hdet, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.neg_mulVec] using
      congr_arg (Mtilde⁻¹ *ᵥ ·) (eq_neg_add_of_add_eq h)
  · rintro rfl
    simp only [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Mtilde hdet, Matrix.one_mul]
    abel

/-- Generalized eigenvalue equivalence (`template.tex:889` footnote 3): when $\tilde{\mathsf{M}}$
is invertible, $\tilde{\mathsf{A}} \bm{v} = (-\lambda) \bm{v} \iff \tilde{\mathsf{J}} \bm{v} =
\lambda \tilde{\mathsf{M}} \bm{v}$. -/
theorem dgdLinearizedMatrix_mulVec_eq_neg_smul_iff {K s : ℕ}
    {Mtilde Jtilde : Matrix (Fin K × Fin s) (Fin K × Fin s) ℝ} (hM : IsUnit Mtilde) (lam : ℝ)
    (v : Fin K × Fin s → ℝ) :
    dgdLinearizedMatrix Mtilde Jtilde *ᵥ v = (-lam) • v ↔ Jtilde *ᵥ v = lam • (Mtilde *ᵥ v) := by
  have hdet : IsUnit Mtilde.det := (Matrix.isUnit_iff_isUnit_det Mtilde).mp hM
  rw [dgdLinearizedMatrix_def, Matrix.neg_mulVec, neg_smul, neg_inj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Mtilde hdet,
      Matrix.one_mul, Matrix.mulVec_smul] using congr_arg (Mtilde *ᵥ ·) h
  · rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul Mtilde hdet, Matrix.one_mulVec]

/-- Eigenvalue form $\tilde{\mathsf{A}} \bm{v} = \mu \bm{v} \iff \tilde{\mathsf{J}} \bm{v} =
(-\mu) \tilde{\mathsf{M}} \bm{v}$ (`template.tex:879, 889` footnote 3). -/
theorem dgdLinearizedMatrix_mulVec_eq_smul_iff {K s : ℕ}
    {Mtilde Jtilde : Matrix (Fin K × Fin s) (Fin K × Fin s) ℝ} (hM : IsUnit Mtilde) (μ : ℝ)
    (v : Fin K × Fin s → ℝ) :
    dgdLinearizedMatrix Mtilde Jtilde *ᵥ v = μ • v ↔ Jtilde *ᵥ v = (-μ) • (Mtilde *ᵥ v) := by
  simpa only [neg_neg] using dgdLinearizedMatrix_mulVec_eq_neg_smul_iff hM (-μ) v

/-- **Remark 10** (`template.tex:904-906`): nonlinear entropy stability ($\bm{w}^\top \bm{R}(\bm{w})
\ge 0$ globally) does not forbid linear instability ($\lambda > 0$ in the spectrum of
$\tilde{\mathsf{A}}$) when linearizing around a non-zero baseline state $\tilde{\bm{w}}_0$. -/
theorem exists_entropyStable_dgd_linearly_unstable_at_nonzero :
    ∃ (P : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ) (w_quad : ∀ _ : Fin 1, Fin 1 → ℝ)
      (R : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (r : (∀ _ : Fin 1, Fin 1 × Fin 2 → ℝ) → (∀ _ : Fin 1, Fin 1 × Fin 2 → ℝ))
      (J_node : ∀ _ : Fin 1, Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (dr_dw : ∀ _ : Fin 1, Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ)
      (w₀ v : Fin 1 × Fin 2 → ℝ) (lam : ℝ),
      ContDiff ℝ ⊤ R ∧ (∀ w : Fin 2 → ℝ, 0 ≤ w ⬝ᵥ R w) ∧ (∀ w : Fin 2 → ℝ, w ≠ 0 → 0 < w ⬝ᵥ R w) ∧
      IsEntropyStableSBP w_quad Set.univ id r ∧
      (dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k))).PosDef ∧
      HasFDerivAt (fun wtilde ↦ ∑ k : Fin 1, (sysProlongation 2 (P k))ᵀ *ᵥ
          (sysNormMatrix 2 (Matrix.diagonal (w_quad k)) *ᵥ r (prolongedConsVec P id wtilde) k))
        ((dgdSpatialJacobian P dr_dw).mulVecLin.toContinuousLinearMap) w₀ ∧
      w₀ ≠ 0 ∧ v ≠ 0 ∧ 0 < lam ∧
      dgdLinearizedMatrix (dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k)))
        (dgdSpatialJacobian P dr_dw) *ᵥ v = lam • v := by
  let P : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let w_quad : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun w i ↦ if i = 0 then pr0 w - 4 * (pr1 w) ^ 2 else pr1 w + 4 * pr0 w * pr1 w
  let r : (∀ _ : Fin 1, Fin 1 × Fin 2 → ℝ) → (∀ _ : Fin 1, Fin 1 × Fin 2 → ℝ) :=
    fun u _ qc ↦ R (nodalSlice (u 0) qc.1) qc.2
  let J_node : ∀ _ : Fin 1, Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let dr_dw : ∀ _ : Fin 1, Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun qc rd ↦ if qc.2 = rd.2 then (if qc.2 = 0 then 1 else -7) else 0
  let w₀ : Fin 1 × Fin 2 → ℝ := fun qc ↦ if qc.2 = 0 then -2 else 0
  let v : Fin 1 × Fin 2 → ℝ := fun qc ↦ if qc.2 = 0 then 0 else 1
  have hR_smooth : ContDiff ℝ ⊤ R := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · simpa [R] using pr0.contDiff.sub (contDiff_const.mul (pr1.contDiff.pow 2))
    · simpa [R] using pr1.contDiff.add ((contDiff_const.mul pr0.contDiff).mul pr1.contDiff)
  have hR_dot : ∀ w : Fin 2 → ℝ, w ⬝ᵥ R w = (w 0) ^ 2 + (w 1) ^ 2 := fun w ↦ by
    simp [dotProduct, Fin.sum_univ_two, R, pr0, pr1]; ring
  have hR_nonneg : ∀ w : Fin 2 → ℝ, 0 ≤ w ⬝ᵥ R w := fun w ↦ by rw [hR_dot w]; positivity
  have hR_pos : ∀ w : Fin 2 → ℝ, w ≠ 0 → 0 < w ⬝ᵥ R w := by
    intro w hw; rw [hR_dot w]; by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := fun hw1 ↦ hw (by ext i; fin_cases i <;> assumption)
      linarith [sq_pos_of_ne_zero hw1, sq_nonneg (w 0)]
    · linarith [sq_pos_of_ne_zero hw0, sq_nonneg (w 1)]
  have hsbp : IsEntropyStableSBP w_quad Set.univ id r := by
    rw [isEntropyStableSBP_iff]; refine ⟨fun _ _ ↦ by norm_num [w_quad], fun u _ ↦ ?_⟩
    simp only [Fin.sum_univ_one, sysNormMatrix_diagonal_dotProduct, w_quad, one_mul,
      nodalSlice_liftNodeMap, id_eq]
    have heq : nodalSlice (r u 0) 0 = R (nodalSlice (u 0) 0) := by ext c; rw [nodalSlice_apply]
    rw [heq]; exact hR_nonneg _
  have hrankP : (stackedProlongationTranspose P).rank = 1 := by
    have hinj : Function.Injective (stackedProlongationTranspose P).vecMul := fun x y hxy ↦ by
      ext i; rw [Subsingleton.elim i 0]
      simpa [Matrix.vecMul, dotProduct, P] using congr_fun hxy ⟨0, 0⟩
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective (B := stackedProlongationTranspose P)
      ).mpr hinj
  have hM_pos : (dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k))).PosDef :=
    posDef_dgdMassJacobian (fun _ _ ↦ by norm_num [w_quad]) (fun _ _ ↦ Matrix.PosDef.one) hrankP
  have hsys1 : sysProlongation 2 (P 0) = 1 := by
    ext ⟨q, c⟩ ⟨ν, d⟩; rw [Subsingleton.elim q 0, Subsingleton.elim ν 0]
    simp [sysProlongation_apply, P, Matrix.one_apply]
  have hnorm1 : sysNormMatrix 2 (Matrix.diagonal (w_quad 0)) = 1 := by
    ext ⟨q, c⟩ ⟨q', d⟩; rw [Subsingleton.elim q 0, Subsingleton.elim q' 0]
    simp [sysNormMatrix_apply, w_quad, Matrix.one_apply]
  have hJsimp : dgdSpatialJacobian P dr_dw = dr_dw 0 := by
    rw [dgdSpatialJacobian_def, Fin.sum_univ_one, hsys1, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one]
  have hlin : HasFDerivAt (fun wtilde ↦ ∑ k : Fin 1, (sysProlongation 2 (P k))ᵀ *ᵥ
        (sysNormMatrix 2 (Matrix.diagonal (w_quad k)) *ᵥ r (prolongedConsVec P id wtilde) k))
      ((dgdSpatialJacobian P dr_dw).mulVecLin.toContinuousLinearMap) w₀ := by
    let p00 : (Fin 1 × Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0, 0)
    let p01 : (Fin 1 × Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0, 1)
    let Fsp : (Fin 1 × Fin 2 → ℝ) → (Fin 1 × Fin 2 → ℝ) := fun wtilde qc ↦
      if qc.2 = 0 then p00 wtilde - 4 * (p01 wtilde) ^ 2
      else p01 wtilde + (4 * p00 wtilde) * p01 wtilde
    have hfn : (fun wtilde ↦ ∑ k : Fin 1, (sysProlongation 2 (P k))ᵀ *ᵥ
        (sysNormMatrix 2 (Matrix.diagonal (w_quad k)) *ᵥ r (prolongedConsVec P id wtilde) k)) =
        Fsp := by
      ext wtilde ⟨q, c⟩; rw [Subsingleton.elim q 0]
      simp [Fsp, hsys1, hnorm1, prolongedConsVec_def, prolongedEntropyVec_def,
        r, R, pr0, pr1, p00, p01, nodalSlice_apply, mul_assoc]
    rw [hfn]; refine hasFDerivAt_pi'' fun ⟨q, c⟩ ↦ ?_; rw [Subsingleton.elim q 0]; fin_cases c
    · refine ((p00.hasFDerivAt (x := w₀)).sub
        (((p01.hasFDerivAt (x := w₀)).pow 2).const_smul (4 : ℝ))).congr_fderiv ?_
      ext y; rw [hJsimp]; simp [p00, p01, w₀, dr_dw, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
    · refine ((p01.hasFDerivAt (x := w₀)).add (((p00.hasFDerivAt (x := w₀)).const_mul 4).mul
        (p01.hasFDerivAt (x := w₀)))).congr_fderiv ?_
      ext y; rw [hJsimp]; simp [p00, p01, w₀, dr_dw, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]; ring
  have hw0_ne : w₀ ≠ 0 := fun h0 ↦ by have h := congr_fun h0 (0, 0); norm_num [w₀] at h
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congr_fun h0 (0, 1); norm_num [v] at h
  have heig : dgdLinearizedMatrix (dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k)))
      (dgdSpatialJacobian P dr_dw) *ᵥ v = (7 : ℝ) • v := by
    rw [dgdLinearizedMatrix_mulVec_eq_smul_iff hM_pos.isUnit]
    have hM1 : dgdMassJacobian P w_quad (fun k ↦ nodalBlockDiag (J_node k)) = 1 := by
      rw [dgdMassJacobian_def, Fin.sum_univ_one, hsys1, hnorm1, Matrix.transpose_one]
      ext ⟨q, c⟩ ⟨q', d⟩; rw [Subsingleton.elim q 0, Subsingleton.elim q' 0]
      simp [nodalBlockDiag_apply, J_node, Matrix.one_apply]
    rw [hM1, hJsimp, Matrix.one_mulVec]; ext ⟨q, c⟩; rw [Subsingleton.elim q 0]
    fin_cases c <;> simp [dr_dw, v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  exact ⟨P, w_quad, R, r, J_node, dr_dw, w₀, v, 7, hR_smooth, hR_nonneg, hR_pos, hsbp, hM_pos,
    hlin, hw0_ne, hv_ne, by norm_num, heig⟩

end Papers.arxiv_2103_03826
