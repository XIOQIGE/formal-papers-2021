module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héléna Schourick, Damien Tromeur-Dervout, and Laurent Chedot, "Aitken-Schwarz heterogeneous
Domain Decomposition for EMT-TS Simulation", arXiv:2102.02507 (v1),
https://arxiv.org/abs/2102.02507. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AitkenSchwarz
public import Papers.arxiv_2102_02507.CircuitDefs
public import Papers.arxiv_2102_02507.Modeling

/-!
# RLC Circuit Homogeneous Schwarz DDM and Spectral Analysis (`arXiv:2102.02507`, Section 3)

Closed-form subdomain and global invertibility, exact overlap-invariant spectral analysis for RAS
and RMS error operators, `I - P` invertibility, and exact one-step Aitken acceleration for the
14-variable linear RLC circuit DAE from Section 3 of Schourick, Tromeur-Dervout, and Chedot
(*Aitken-Schwarz heterogeneous Domain Decomposition for EMT-TS Simulation*, `arXiv:2102.02507v1`).

## Main declarations

- **Subdomain & global invertibility**: `RlcCircuit.isUnit_subdomain1_noOv`,
  `RlcCircuit.isUnit_subdomain2_noOv`, `RlcCircuit.isUnit_subdomain1_ov`,
  `RlcCircuit.isUnit_subdomain2_ov`, `RlcCircuit.isUnit_systemMatrix`.
- **Rank-1 product & exact spectrum of `P_RMS` and `P_RAS`**:
  `RlcCircuit.rmsProduct_noOv_eigenvector`, `RlcCircuit.rmsProduct_ov_eigenvector`,
  `RlcCircuit.rmsProduct_noOv_rank_one`, `RlcCircuit.rmsProduct_ov_rank_one`,
  `RlcCircuit.rmsErrorOp_noOv_eigenvalue`, `RlcCircuit.rmsErrorOp_ov_eigenvalue`,
  `RlcCircuit.rmsErrorOp_noOv_eigenvalue_eq`, `RlcCircuit.rmsErrorOp_ov_eigenvalue_eq`,
  `RlcCircuit.rasErrorOp_noOv_eigenvalue`, `RlcCircuit.rasErrorOp_ov_eigenvalue`,
  `RlcCircuit.rasErrorOp_noOv_eigenvalue_sq_eq`, `RlcCircuit.rasErrorOp_ov_eigenvalue_sq_eq`.
- **Invertibility of `I - P` & exact one-step Aitken acceleration**:
  `RlcCircuit.isUnit_one_sub_rmsErrorOp_noOv`, `RlcCircuit.isUnit_one_sub_rmsErrorOp_ov`,
  `RlcCircuit.isUnit_one_sub_rasErrorOp_noOv`, `RlcCircuit.isUnit_one_sub_rasErrorOp_ov`,
  `RlcCircuit.aitkenAccel_rlc_noOv`, `RlcCircuit.aitkenAccel_rlc_ov`,
  `RlcCircuit.aitkenAccel_rlc_noOv_of_ne_one`, `RlcCircuit.aitkenAccel_rlc_ov_of_ne_one`,
  `RlcCircuit.aitkenAccel_rms_rlc_noOv`, `RlcCircuit.aitkenAccel_rms_rlc_ov`.

## Source correspondence

- `DD26_EMTTS_v1.tex`, Section 3 (``):
  - Equations (lines 728–738, ``):
    `RlcCircuit.aitkenAccel_rlc_noOv`, `RlcCircuit.aitkenAccel_rlc_ov`,
    `RlcCircuit.aitkenAccel_rlc_noOv_of_ne_one`, `RlcCircuit.aitkenAccel_rlc_ov_of_ne_one`,
    `RlcCircuit.aitkenAccel_rms_rlc_noOv`, `RlcCircuit.aitkenAccel_rms_rlc_ov`.
  - Table 1 spectral characterization (lines 739–763, ``):
    `RlcCircuit.rmsProduct_noOv_eigenvector`, `RlcCircuit.rmsProduct_ov_eigenvector`,
    `RlcCircuit.rmsProduct_noOv_rank_one`, `RlcCircuit.rmsProduct_ov_rank_one`,
    `RlcCircuit.rmsErrorOp_noOv_eigenvalue_eq`, `RlcCircuit.rmsErrorOp_ov_eigenvalue_eq`,
    `RlcCircuit.rasErrorOp_noOv_eigenvalue_sq_eq`, `RlcCircuit.rasErrorOp_ov_eigenvalue_sq_eq`.

## Formalization notes

See `Papers/arxiv_2102_02507/README.md` (`## Formalization Notes`) for documented discrepancies in
`arXiv:2102.02507v1` (specifically the `E_i = R_i H R_{i,e}^T` coupling formula and node-1 KCL
`i₇₁ - i₁₂ = 0` used in `Papers.arxiv_2102_02507.CircuitDefs`; verified Table 1 numerical bounds
and counterexamples live in `Papers.arxiv_2102_02507.CircuitTable1`).
-/

@[expose] public section

namespace Papers.arxiv_2102_02507.RlcCircuit

open Matrix

private lemma sum_var_eq {M : Type*} [AddCommMonoid M] (f : Var → M) :
    (∑ c : Var, f c) =
      f .v1 + f .v2 + f .v3 + f .v4 + f .v5 + f .v6 + f .v7 +
      f .i12 + f .i23 + f .i34 + f .i45 + f .i56 + f .i67 + f .i71 := by
  have huniv : (Finset.univ : Finset Var) =
      {.v1, .v2, .v3, .v4, .v5, .v6, .v7, .i12, .i23, .i34, .i45, .i56, .i67, .i71} := by
    decide
  change (∑ c ∈ (Finset.univ : Finset Var), f c) = _
  rw [huniv]
  simp [add_assoc]

private lemma omega1Own_eq :
    omega1Own = ({.v1, .v2, .v3, .v7, .i12, .i23, .i34, .i71} : Finset Var) := rfl

private lemma omega2Own_eq :
    omega2Own = ({.v4, .v5, .v6, .i45, .i56, .i67} : Finset Var) := rfl

private lemma omega1Ov_eq :
    omega1Ov = ({.v1, .v2, .v3, .v7, .i12, .i23, .i34, .i71, .i67} : Finset Var) := by
  decide

private lemma omega2Ov_eq :
    omega2Ov = ({.v4, .v5, .v6, .i45, .i56, .i67, .v3, .i23, .i34} : Finset Var) := by
  decide

private lemma ext1NoOv_eq : ext1NoOv = ({.v6, .i67} : Finset Var) := rfl

private lemma ext2NoOv_eq : ext2NoOv = ({.v3, .i34} : Finset Var) := rfl

private lemma ext1Ov_eq : ext1Ov = ({.v6, .i56} : Finset Var) := rfl

private lemma ext2Ov_eq : ext2Ov = ({.v2, .i12} : Finset Var) := rfl

private lemma mem_omega1Own_iff (k : Var) :
    k ∈ omega1Own ↔
      k = .v1 ∨ k = .v2 ∨ k = .v3 ∨ k = .v7 ∨
      k = .i12 ∨ k = .i23 ∨ k = .i34 ∨ k = .i71 := by
  cases k <;> decide

private lemma mem_omega2Own_iff (k : Var) :
    k ∈ omega2Own ↔
      k = .v4 ∨ k = .v5 ∨ k = .v6 ∨ k = .i45 ∨ k = .i56 ∨ k = .i67 := by
  cases k <;> decide

section ExactSpectralAnalysis

variable {K : Type*} [Field K]

private lemma solveOmega1_eq (p : Params K) (s v6 iExt : K) (v : Var) :
    solveOmega1 p s v6 iExt v =
      match v with
      | .v1 => 0
      | .v7 => v6 + p.L2 * s * iExt
      | .i71 => -(p.C2 * s * (v6 + p.L2 * s * iExt))
      | .i12 => -(p.C2 * s * (v6 + p.L2 * s * iExt))
      | .i23 => -(p.C2 * s * (v6 + p.L2 * s * iExt))
      | .i34 => -(p.C2 * s * (v6 + p.L2 * s * iExt))
      | .v2 => -(p.Zs * (p.C2 * s * (v6 + p.L2 * s * iExt)))
      | .v3 => -((p.Zs + p.L1 * s) * (p.C2 * s * (v6 + p.L2 * s * iExt)))
      | _ => 0 := by
  cases v <;> rfl

private lemma solveOmega2_eq (p : Params K) (s v3 i34 : K) (v : Var) :
    solveOmega2 p s v3 i34 v =
      match v with
      | .i45 => i34
      | .i56 => i34
      | .i67 => i34
      | .v4 => v3 + p.R1 * i34
      | .v5 => v3 + p.R1 * i34 + i34 / (p.C1 * s)
      | .v6 => v3 + (p.R1 + p.R2) * i34 + i34 / (p.C1 * s)
      | _ => 0 := by
  cases v <;> rfl

private lemma rmsEigenvectorOmega2_eq (p : Params K) (s : K) :
    rmsEigenvectorOmega2 p s = solveOmega2 p s (p.Zs + p.L1 * s) 1 := rfl

private lemma isUnit_of_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hinj : ∀ y : ι → K, A *ᵥ y = 0 → y = 0) : IsUnit A := by
  have hlin : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    exact hinj y hy
  have hbij : Function.Bijective A.mulVecLin :=
    ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
  let e : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofBijective A.mulVecLin hbij
  let B : Matrix ι ι K := LinearMap.toMatrix' e.symm.toLinearMap
  refine isUnit_iff_exists_inv.mpr ⟨B, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec, one_mulVec]
  have h1 : B *ᵥ Pi.single j 1 = e.symm (Pi.single j 1) := by
    change Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap) (Pi.single j 1) = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  rw [h1]
  exact e.apply_symm_apply (Pi.single j 1)

/-- Subdomain matrix `A₁` (no overlap) is unconditionally invertible for all parameters and `s`. -/
theorem isUnit_subdomain1_noOv (p : Params K) (s : K) :
    IsUnit (subdomainMatrix (systemMatrix p s) omega1Own) := by
  refine isUnit_of_mulVec_injective _ fun y hy ↦ ?_
  have hrow : ∀ (k : Var) (hk : k ∈ omega1Own),
      (subdomainMatrix (systemMatrix p s) omega1Own *ᵥ y) ⟨k, hk⟩ = 0 := fun k hk ↦
    congrFun hy ⟨k, hk⟩
  have hv1 : y ⟨.v1, by decide⟩ = 0 := by
    have h := hrow .v1 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def] using h
  have hv7 : y ⟨.v7, by decide⟩ = 0 := by
    have h := hrow .v7 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def] using h
  have hi71 : y ⟨.i71, by decide⟩ = 0 := by
    have h := hrow .i71 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv1, hv7] using h
  have hi12 : y ⟨.i12, by decide⟩ = 0 := by
    have h := hrow .i12 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi71] using h
  have hi23 : y ⟨.i23, by decide⟩ = 0 := by
    have h := hrow .i23 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi12] using h
  have hi34 : y ⟨.i34, by decide⟩ = 0 := by
    have h := hrow .i34 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi23] using h
  have hv2 : y ⟨.v2, by decide⟩ = 0 := by
    have h := hrow .v2 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv1, hi12] using h
  have hv3 : y ⟨.v3, by decide⟩ = 0 := by
    have h := hrow .v3 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv2, hi23] using h
  ext ⟨k, hk⟩
  rw [omega1Own_eq] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hv1
  · exact hv2
  · exact hv3
  · exact hv7
  · exact hi12
  · exact hi23
  · exact hi34
  · exact hi71

/-- Subdomain matrix `A₂` (no overlap) is invertible whenever `C₁ ≠ 0` and `s ≠ 0`. -/
theorem isUnit_subdomain2_noOv (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0) :
    IsUnit (subdomainMatrix (systemMatrix p s) omega2Own) := by
  refine isUnit_of_mulVec_injective _ fun y hy ↦ ?_
  have hrow : ∀ (k : Var) (hk : k ∈ omega2Own),
      (subdomainMatrix (systemMatrix p s) omega2Own *ᵥ y) ⟨k, hk⟩ = 0 := fun k hk ↦
    congrFun hy ⟨k, hk⟩
  have hi45 : y ⟨.i45, by decide⟩ = 0 := by
    have h := hrow .i45 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def] using h
  have hi56 : y ⟨.i56, by decide⟩ = 0 := by
    have h := hrow .i56 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi45] using h
  have hi67 : y ⟨.i67, by decide⟩ = 0 := by
    have h := hrow .i67 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi56] using h
  have hv4 : y ⟨.v4, by decide⟩ = 0 := by
    have h := hrow .v4 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def] using h
  have hv5 : y ⟨.v5, by decide⟩ = 0 := by
    have h := hrow .v5 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv4, hi45, hs, hC1] using h
  have hv6 : y ⟨.v6, by decide⟩ = 0 := by
    have h := hrow .v6 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Own] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv5, hi56] using h
  ext ⟨k, hk⟩
  rw [omega2Own_eq] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hv4
  · exact hv5
  · exact hv6
  · exact hi45
  · exact hi56
  · exact hi67

/-- Subdomain matrix `A₁` (overlap 1) is unconditionally invertible for all parameters and `s`. -/
theorem isUnit_subdomain1_ov (p : Params K) (s : K) :
    IsUnit (subdomainMatrix (systemMatrix p s) omega1Ov) := by
  refine isUnit_of_mulVec_injective _ fun y hy ↦ ?_
  have hrow : ∀ (k : Var) (hk : k ∈ omega1Ov),
      (subdomainMatrix (systemMatrix p s) omega1Ov *ᵥ y) ⟨k, hk⟩ = 0 := fun k hk ↦
    congrFun hy ⟨k, hk⟩
  have hi67 : y ⟨.i67, by decide⟩ = 0 := by
    have h := hrow .i67 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def] using h
  have hv1 : y ⟨.v1, by decide⟩ = 0 := by
    have h := hrow .v1 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def] using h
  have hv7 : y ⟨.v7, by decide⟩ = 0 := by
    have h := hrow .v7 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi67] using h
  have hi71 : y ⟨.i71, by decide⟩ = 0 := by
    have h := hrow .i71 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv1, hv7] using h
  have hi12 : y ⟨.i12, by decide⟩ = 0 := by
    have h := hrow .i12 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi71] using h
  have hi23 : y ⟨.i23, by decide⟩ = 0 := by
    have h := hrow .i23 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi12] using h
  have hi34 : y ⟨.i34, by decide⟩ = 0 := by
    have h := hrow .i34 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi23] using h
  have hv2 : y ⟨.v2, by decide⟩ = 0 := by
    have h := hrow .v2 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv1, hi12] using h
  have hv3 : y ⟨.v3, by decide⟩ = 0 := by
    have h := hrow .v3 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega1Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv2, hi23] using h
  ext ⟨k, hk⟩
  rw [omega1Ov_eq] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hv1
  · exact hv2
  · exact hv3
  · exact hv7
  · exact hi12
  · exact hi23
  · exact hi34
  · exact hi71
  · exact hi67

/-- Subdomain matrix `A₂` (overlap 1) is invertible whenever `C₁ ≠ 0` and `s ≠ 0`. -/
theorem isUnit_subdomain2_ov (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0) :
    IsUnit (subdomainMatrix (systemMatrix p s) omega2Ov) := by
  refine isUnit_of_mulVec_injective _ fun y hy ↦ ?_
  have hrow : ∀ (k : Var) (hk : k ∈ omega2Ov),
      (subdomainMatrix (systemMatrix p s) omega2Ov *ᵥ y) ⟨k, hk⟩ = 0 := fun k hk ↦
    congrFun hy ⟨k, hk⟩
  have hi23 : y ⟨.i23, by decide⟩ = 0 := by
    have h := hrow .i23 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def] using h
  have hi34 : y ⟨.i34, by decide⟩ = 0 := by
    have h := hrow .i34 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi23] using h
  have hi45 : y ⟨.i45, by decide⟩ = 0 := by
    have h := hrow .i45 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi34] using h
  have hi56 : y ⟨.i56, by decide⟩ = 0 := by
    have h := hrow .i56 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi45] using h
  have hi67 : y ⟨.i67, by decide⟩ = 0 := by
    have h := hrow .i67 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi56] using h
  have hv3 : y ⟨.v3, by decide⟩ = 0 := by
    have h := hrow .v3 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hi23] using h
  have hv4 : y ⟨.v4, by decide⟩ = 0 := by
    have h := hrow .v4 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv3, hi34] using h
  have hv5 : y ⟨.v5, by decide⟩ = 0 := by
    have h := hrow .v5 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv4, hi45, hs, hC1] using h
  have hv6 : y ⟨.v6, by decide⟩ = 0 := by
    have h := hrow .v6 (by decide)
    rw [mulVec, dotProduct, finset_sum_omega2Ov] at h
    simpa [subdomainMatrix_apply, systemMatrix_apply, massMatrix_def, conductanceMatrix_def,
      hv5, hi56] using h
  ext ⟨k, hk⟩
  rw [omega2Ov_eq] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hv4
  · exact hv5
  · exact hv6
  · exact hi45
  · exact hi56
  · exact hi67
  · exact hv3
  · exact hi23
  · exact hi34

/-- The global 14-variable RLC system matrix `H(s)` is invertible whenever `C₁ ≠ 0`, `s ≠ 0`,
and `rmsEigenvalue p s ≠ 1`. -/
theorem isUnit_systemMatrix (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hne1 : rmsEigenvalue p s ≠ 1) : IsUnit (systemMatrix p s) := by
  have hC1s : p.C1 * s ≠ 0 := mul_ne_zero hC1 hs
  refine isUnit_of_mulVec_injective _ fun y hy ↦ ?_
  have hrow : ∀ r : Var, (systemMatrix p s *ᵥ y) r = 0 := fun r ↦ congrFun hy r
  have hv1 : y .v1 = 0 := by
    have h := hrow .v1
    rw [mulVec, dotProduct, sum_var_eq] at h
    simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def] using h
  have hi71 : y .i71 = -(p.C2 * s * y .v7) := by
    have h := hrow .i71
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : s * -p.C2 * y .v7 + -y .i71 = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hv1] using h
    linear_combination -h'
  have hi12 : y .i12 = y .i71 := by
    have h := hrow .i12
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : -y .i12 + y .i71 = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def] using h
    linear_combination -h'
  have hi23 : y .i23 = y .i71 := by
    have h := hrow .i23
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : y .i71 + -y .i23 = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hi12] using h
    linear_combination -h'
  have hi34 : y .i34 = y .i71 := by
    have h := hrow .i34
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : y .i71 + -y .i34 = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hi23] using h
    linear_combination -h'
  have hi45 : y .i45 = y .i71 := by
    have h := hrow .i45
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : y .i71 + -y .i45 = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hi34] using h
    linear_combination -h'
  have hi56 : y .i56 = y .i71 := by
    have h := hrow .i56
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : y .i71 + -y .i56 = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hi45] using h
    linear_combination -h'
  have hi67 : y .i67 = y .i71 := by
    have h := hrow .i67
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : y .i71 + -y .i67 = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hi56] using h
    linear_combination -h'
  have hv2 : y .v2 = p.Zs * y .i71 := by
    have h := hrow .v2
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : y .v2 + -p.Zs * y .i71 = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hv1, hi12] using h
    linear_combination h'
  have hv3 : y .v3 = (p.Zs + p.L1 * s) * y .i71 := by
    have h := hrow .v3
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : -(p.Zs * y .i71) + y .v3 + -(s * p.L1 * y .i71) = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hv2, hi23] using h
    linear_combination h'
  have hv4 : y .v4 = (p.Zs + p.L1 * s + p.R1) * y .i71 := by
    have h := hrow .v4
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' : -((p.Zs + p.L1 * s) * y .i71) + y .v4 + -(p.R1 * y .i71) = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hv3, hi34] using h
    linear_combination h'
  have hv5 : y .v5 = (p.Zs + p.L1 * s + p.R1 + (p.C1 * s)⁻¹) * y .i71 := by
    have h := hrow .v5
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' :
        -(s * p.C1 * ((p.Zs + p.L1 * s + p.R1) * y .i71)) + s * p.C1 * y .v5 + -y .i71 = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hv4, hi45] using h
    have h5' :
        (p.C1 * s) * (y .v5 - (p.Zs + p.L1 * s + p.R1 + (p.C1 * s)⁻¹) * y .i71) = 0 := by
      field_simp [hC1s]
      linear_combination h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h5').resolve_left hC1s)
  have hv6 : y .v6 = (p.Zs + p.L1 * s + p.R1 + p.R2 + (p.C1 * s)⁻¹) * y .i71 := by
    have h := hrow .v6
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' :
        -((p.Zs + p.L1 * s + p.R1 + s⁻¹ * p.C1⁻¹) * y .i71) + y .v6 + -(p.R2 * y .i71) = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hv5, hi56] using h
    linear_combination h'
  have h7' : (1 - rmsEigenvalue p s) * y .v7 = 0 := by
    have h := hrow .v7
    rw [mulVec, dotProduct, sum_var_eq] at h
    have h' :
        (p.Zs + p.L1 * s + p.R1 + p.R2 + s⁻¹ * p.C1⁻¹) * (p.C2 * s * y .v7) + y .v7 +
          s * p.L2 * (p.C2 * s * y .v7) = 0 := by
      simpa [systemMatrix_apply, massMatrix_def, conductanceMatrix_def, hv6, hi67, hi71] using h
    field_simp [hC1, hs, hC1s] at h'
    rw [rmsEigenvalue_def]
    field_simp [hC1, hs, hC1s]
    linear_combination h'
  have hv7 : y .v7 = 0 := (mul_eq_zero.mp h7').resolve_left (sub_ne_zero.mpr hne1.symm)
  have hi71_zero : y .i71 = 0 := by simp [hi71, hv7]
  ext k
  cases k <;> simp [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hi12, hi23, hi34, hi45, hi56, hi67,
    hi71_zero]

private lemma rasSubdomainOp_apply_of_solve {W O E : Finset Var}
    (H : Matrix Var Var K) (hA : IsUnit (subdomainMatrix H W))
    (x : Var → K) (y : {k // k ∈ W} → K)
    (hAy : subdomainMatrix H W *ᵥ y = -(couplingMatrix H W E *ᵥ (indexRestrict E *ᵥ x))) :
    rasSubdomainOp H W O E *ᵥ x = (pouRestrict W O)ᵀ *ᵥ y := by
  have hdet : IsUnit (subdomainMatrix H W).det := (isUnit_iff_isUnit_det _).mp hA
  have hinv :
      (subdomainMatrix H W)⁻¹ *ᵥ (-(couplingMatrix H W E *ᵥ (indexRestrict E *ᵥ x))) = y := by
    rw [← hAy, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  rw [rasSubdomainOp_def, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_neg, ← mulVec_neg, hinv]

private lemma rasSubdomainOp1_noOv_mulVec (p : Params K) (s : K) (x : Var → K) :
    rasSubdomainOp (systemMatrix p s) omega1Own omega1Own ext1NoOv *ᵥ x =
      solveOmega1 p s (x .v6) (x .i67) := by
  set y : {k // k ∈ omega1Own} → K := fun k ↦ solveOmega1 p s (x .v6) (x .i67) k.1
  have hAy : subdomainMatrix (systemMatrix p s) omega1Own *ᵥ y =
      -(couplingMatrix (systemMatrix p s) omega1Own ext1NoOv *ᵥ (indexRestrict ext1NoOv *ᵥ x)) := by
    ext ⟨k, hk⟩
    rw [Pi.neg_apply, mulVec, dotProduct, finset_sum_omega1Own,
      mulVec, dotProduct, ext1NoOv_eq, finset_sum_pair (by decide)]
    rw [omega1Own_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [y, solveOmega1_eq, subdomainMatrix_apply, couplingMatrix_apply, indexRestrict_mulVec,
        systemMatrix_apply, massMatrix_def, conductanceMatrix_def] <;> ring
  rw [rasSubdomainOp_apply_of_solve _ (isUnit_subdomain1_noOv p s) x y hAy]
  ext k
  rw [pouRestrict_transpose_mulVec omega1Own omega1Own (Finset.Subset.refl _)]
  cases k <;> simp [y, mem_omega1Own_iff, solveOmega1_eq]

private lemma rasSubdomainOp2_noOv_mulVec (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (x : Var → K) :
    rasSubdomainOp (systemMatrix p s) omega2Own omega2Own ext2NoOv *ᵥ x =
      solveOmega2 p s (x .v3) (x .i34) := by
  have hC1s : p.C1 * s ≠ 0 := mul_ne_zero hC1 hs
  set y : {k // k ∈ omega2Own} → K := fun k ↦ solveOmega2 p s (x .v3) (x .i34) k.1
  have hAy : subdomainMatrix (systemMatrix p s) omega2Own *ᵥ y =
      -(couplingMatrix (systemMatrix p s) omega2Own ext2NoOv *ᵥ (indexRestrict ext2NoOv *ᵥ x)) := by
    ext ⟨k, hk⟩
    rw [Pi.neg_apply, mulVec, dotProduct, finset_sum_omega2Own,
      mulVec, dotProduct, ext2NoOv_eq, finset_sum_pair (by decide)]
    rw [omega2Own_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [y, solveOmega2_eq, subdomainMatrix_apply, couplingMatrix_apply, indexRestrict_mulVec,
        systemMatrix_apply, massMatrix_def, conductanceMatrix_def] <;>
      field_simp [hC1, hs, hC1s] <;> ring
  rw [rasSubdomainOp_apply_of_solve _ (isUnit_subdomain2_noOv p s hC1 hs) x y hAy]
  ext k
  rw [pouRestrict_transpose_mulVec omega2Own omega2Own (Finset.Subset.refl _)]
  cases k <;> simp [y, mem_omega2Own_iff, solveOmega2_eq]

private lemma rasSubdomainOp1_ov_mulVec (p : Params K) (s : K) (x : Var → K) :
    rasSubdomainOp (systemMatrix p s) omega1Ov omega1Own ext1Ov *ᵥ x =
      solveOmega1 p s (x .v6) (x .i56) := by
  set y : {k // k ∈ omega1Ov} → K := fun k ↦
    if k.1 = .i67 then x .i56 else solveOmega1 p s (x .v6) (x .i56) k.1
  have hAy : subdomainMatrix (systemMatrix p s) omega1Ov *ᵥ y =
      -(couplingMatrix (systemMatrix p s) omega1Ov ext1Ov *ᵥ (indexRestrict ext1Ov *ᵥ x)) := by
    ext ⟨k, hk⟩
    rw [Pi.neg_apply, mulVec, dotProduct, finset_sum_omega1Ov,
      mulVec, dotProduct, ext1Ov_eq, finset_sum_pair (by decide)]
    rw [omega1Ov_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [y, solveOmega1_eq, subdomainMatrix_apply, couplingMatrix_apply, indexRestrict_mulVec,
        systemMatrix_apply, massMatrix_def, conductanceMatrix_def] <;> ring
  rw [rasSubdomainOp_apply_of_solve _ (isUnit_subdomain1_ov p s) x y hAy]
  ext k
  rw [pouRestrict_transpose_mulVec omega1Ov omega1Own omega1Own_subset_omega1Ov]
  cases k <;> simp [y, mem_omega1Own_iff, solveOmega1_eq]

private lemma rasSubdomainOp2_ov_mulVec (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (x : Var → K) :
    rasSubdomainOp (systemMatrix p s) omega2Ov omega2Own ext2Ov *ᵥ x =
      solveOmega2 p s (x .v2 + p.L1 * s * x .i12) (x .i12) := by
  have hC1s : p.C1 * s ≠ 0 := mul_ne_zero hC1 hs
  set y : {k // k ∈ omega2Ov} → K := fun k ↦
    match k.1 with
    | .i23 => x .i12
    | .i34 => x .i12
    | .v3 => x .v2 + p.L1 * s * x .i12
    | v => solveOmega2 p s (x .v2 + p.L1 * s * x .i12) (x .i12) v
  have hAy : subdomainMatrix (systemMatrix p s) omega2Ov *ᵥ y =
      -(couplingMatrix (systemMatrix p s) omega2Ov ext2Ov *ᵥ (indexRestrict ext2Ov *ᵥ x)) := by
    ext ⟨k, hk⟩
    rw [Pi.neg_apply, mulVec, dotProduct, finset_sum_omega2Ov,
      mulVec, dotProduct, ext2Ov_eq, finset_sum_pair (by decide)]
    rw [omega2Ov_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [y, solveOmega2_eq, subdomainMatrix_apply, couplingMatrix_apply, indexRestrict_mulVec,
        systemMatrix_apply, massMatrix_def, conductanceMatrix_def] <;>
      field_simp [hC1, hs, hC1s] <;> ring
  rw [rasSubdomainOp_apply_of_solve _ (isUnit_subdomain2_ov p s hC1 hs) x y hAy]
  ext k
  rw [pouRestrict_transpose_mulVec omega2Ov omega2Own omega2Own_subset_omega2Ov]
  cases k <;> simp [y, mem_omega2Own_iff, solveOmega2_eq]

/-- Exact eigenvector identity for `P₂ * P₁` (without overlap): the rank-1 operator `P₂ * P₁` maps
`rmsEigenvectorOmega2 p s` to `rmsEigenvalue p s • rmsEigenvectorOmega2 p s`. -/
theorem rmsProduct_noOv_eigenvector (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0) :
    (rasSubdomainOp (systemMatrix p s) omega2Own omega2Own ext2NoOv *
      rasSubdomainOp (systemMatrix p s) omega1Own omega1Own ext1NoOv) *ᵥ
        rmsEigenvectorOmega2 p s =
      rmsEigenvalue p s • rmsEigenvectorOmega2 p s := by
  have hC1s : p.C1 * s ≠ 0 := mul_ne_zero hC1 hs
  rw [← mulVec_mulVec, rasSubdomainOp1_noOv_mulVec, rasSubdomainOp2_noOv_mulVec p s hC1 hs]
  ext k
  cases k <;> simp [rmsEigenvectorOmega2_eq, rmsEigenvalue_def, solveOmega1_eq, solveOmega2_eq] <;>
    field_simp [hC1, hs, hC1s] <;> ring

/-- Exact eigenvector identity for `P₂ * P₁` (with overlap 1): the overlap-1 product `P₂ * P₁` has
the **exact same** nonzero eigenvector `rmsEigenvectorOmega2 p s` and the **exact same** eigenvalue
`rmsEigenvalue p s` as the non-overlapping partition (proving Section 3's observation that
"the overlap does not impact the divergence of the method"). -/
theorem rmsProduct_ov_eigenvector (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0) :
    (rasSubdomainOp (systemMatrix p s) omega2Ov omega2Own ext2Ov *
      rasSubdomainOp (systemMatrix p s) omega1Ov omega1Own ext1Ov) *ᵥ
        rmsEigenvectorOmega2 p s =
      rmsEigenvalue p s • rmsEigenvectorOmega2 p s := by
  have hC1s : p.C1 * s ≠ 0 := mul_ne_zero hC1 hs
  rw [← mulVec_mulVec, rasSubdomainOp1_ov_mulVec, rasSubdomainOp2_ov_mulVec p s hC1 hs]
  ext k
  cases k <;> simp [rmsEigenvectorOmega2_eq, rmsEigenvalue_def, solveOmega1_eq, solveOmega2_eq] <;>
    field_simp [hC1, hs, hC1s] <;> ring

/-- Exact rank-1 action of `P₂ * P₁` (without overlap): every vector `x` is mapped to a scalar
multiple of `rmsEigenvectorOmega2 p s`, so `rmsEigenvalue p s` is the **unique** nonzero eigenvalue
of `P₂ * P₁` (and hence of `P_RMS`). -/
theorem rmsProduct_noOv_rank_one (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (x : Var → K) :
    (rasSubdomainOp (systemMatrix p s) omega2Own omega2Own ext2NoOv *
      rasSubdomainOp (systemMatrix p s) omega1Own omega1Own ext1NoOv) *ᵥ x =
      (-(p.C2 * s * (x .v6 + p.L2 * s * x .i67))) • rmsEigenvectorOmega2 p s := by
  have hC1s : p.C1 * s ≠ 0 := mul_ne_zero hC1 hs
  rw [← mulVec_mulVec, rasSubdomainOp1_noOv_mulVec, rasSubdomainOp2_noOv_mulVec p s hC1 hs]
  ext k
  cases k <;> simp [rmsEigenvectorOmega2_eq, solveOmega1_eq, solveOmega2_eq] <;>
    field_simp [hC1, hs, hC1s] <;> ring

/-- Exact rank-1 action of `P₂ * P₁` (with overlap 1): every vector `x` is mapped to a scalar
multiple of `rmsEigenvectorOmega2 p s`, so `rmsEigenvalue p s` is also the **unique** nonzero
eigenvalue of `P₂ * P₁` (and of `P_RMS`) with overlap 1. -/
theorem rmsProduct_ov_rank_one (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0) (x : Var → K) :
    (rasSubdomainOp (systemMatrix p s) omega2Ov omega2Own ext2Ov *
      rasSubdomainOp (systemMatrix p s) omega1Ov omega1Own ext1Ov) *ᵥ x =
      (-(p.C2 * s * (x .v6 + p.L2 * s * x .i56))) • rmsEigenvectorOmega2 p s := by
  have hC1s : p.C1 * s ≠ 0 := mul_ne_zero hC1 hs
  rw [← mulVec_mulVec, rasSubdomainOp1_ov_mulVec, rasSubdomainOp2_ov_mulVec p s hC1 hs]
  ext k
  cases k <;> simp [rmsEigenvectorOmega2_eq, solveOmega1_eq, solveOmega2_eq] <;>
    field_simp [hC1, hs, hC1s] <;> ring

private lemma eigenvalue_eq_of_rank_one (p : Params K) (s : K)
    (M : Matrix Var Var K) (α mu : K) (hmu : mu ≠ 0) {u : Var → K} (hu : u ≠ 0)
    (hu_eig : M *ᵥ u = mu • u)
    (hrank : M *ᵥ u = α • rmsEigenvectorOmega2 p s)
    (heigvec : M *ᵥ rmsEigenvectorOmega2 p s = rmsEigenvalue p s • rmsEigenvectorOmega2 p s) :
    mu = rmsEigenvalue p s := by
  have hu_smul : mu • u = α • rmsEigenvectorOmega2 p s := hu_eig.symm.trans hrank
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hu_smul
    exact hu ((smul_eq_zero.mp hu_smul).resolve_left hmu)
  have hu_eq : u = (mu⁻¹ * α) • rmsEigenvectorOmega2 p s := by
    rw [← smul_smul, ← hu_smul, smul_smul, inv_mul_cancel₀ hmu, one_smul]
  have happ : M *ᵥ u = rmsEigenvalue p s • u := by
    rw [hu_eq, mulVec_smul, heigvec, smul_comm]
  have hdiff : (mu - rmsEigenvalue p s) • u = 0 := by
    rw [sub_smul, ← hu_eig, ← happ, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hu)

private lemma rmsErrorOp_eigenvalue_eq_of_rank_one (p : Params K) (s : K)
    (W₁ E₁ W₂ E₂ : Finset Var) (hE₁O₁ : Disjoint E₁ omega1Own) (hE₂O₂ : Disjoint E₂ omega2Own)
    (α mu : K) (hmu : mu ≠ 0) {w : Var → K} (hw : w ≠ 0)
    (heig : rmsErrorOp (systemMatrix p s) W₁ omega1Own E₁ W₂ omega2Own E₂ *ᵥ w = mu • w)
    (hrank : (rasSubdomainOp (systemMatrix p s) W₂ omega2Own E₂ *
      rasSubdomainOp (systemMatrix p s) W₁ omega1Own E₁) *ᵥ w = α • rmsEigenvectorOmega2 p s)
    (heigvec : (rasSubdomainOp (systemMatrix p s) W₂ omega2Own E₂ *
      rasSubdomainOp (systemMatrix p s) W₁ omega1Own E₁) *ᵥ rmsEigenvectorOmega2 p s =
      rmsEigenvalue p s • rmsEigenvectorOmega2 p s) :
    mu = rmsEigenvalue p s := by
  set P₁ := rasSubdomainOp (systemMatrix p s) W₁ omega1Own E₁
  set P₂ := rasSubdomainOp (systemMatrix p s) W₂ omega2Own E₂
  have hP1sq : P₁ * P₁ = 0 := rasSubdomainOp_sq_eq_zero (systemMatrix p s) W₁ omega1Own E₁ hE₁O₁
  have hsum : P₁ *ᵥ w + (P₂ * P₁) *ᵥ w = mu • w := by
    rw [← add_mulVec, ← rmsErrorOp_eq_add_mul (systemMatrix p s) W₁ omega1Own E₁ W₂ omega2Own E₂
      hE₂O₂]
    exact heig
  have hα : α ≠ 0 := by
    intro h0
    have hP2P1w : (P₂ * P₁) *ᵥ w = 0 := by rw [hrank, h0, zero_smul]
    have hP1w : P₁ *ᵥ w = mu • w := by simpa [hP2P1w] using hsum
    have h0w : (mu ^ 2) • w = 0 := by
      calc
        (mu ^ 2) • w = mu • (mu • w) := by rw [smul_smul, sq]
        _ = mu • (P₁ *ᵥ w) := by rw [← hP1w]
        _ = P₁ *ᵥ (mu • w) := (mulVec_smul P₁ mu w).symm
        _ = P₁ *ᵥ (P₁ *ᵥ w) := by rw [← hP1w]
        _ = (P₁ * P₁) *ᵥ w := by rw [mulVec_mulVec]
        _ = 0 := by rw [hP1sq, zero_mulVec]
    exact hw ((smul_eq_zero.mp h0w).resolve_left (pow_ne_zero 2 hmu))
  have hprod : (P₂ * P₁) *ᵥ (P₁ *ᵥ w) = 0 := by
    have h0 : P₁ *ᵥ (P₁ *ᵥ w) = 0 := by rw [mulVec_mulVec, hP1sq, zero_mulVec]
    rw [← mulVec_mulVec, h0, mulVec_zero]
  have happ : (P₂ * P₁) *ᵥ (mu • w) = (P₂ * P₁) *ᵥ (P₁ *ᵥ w + (P₂ * P₁) *ᵥ w) := by
    rw [hsum]
  rw [mulVec_smul, hrank, smul_smul, mulVec_add, hprod, zero_add, mulVec_smul, heigvec,
    smul_smul] at happ
  have hdiff : (mu * α - α * rmsEigenvalue p s) • rmsEigenvectorOmega2 p s = 0 := by
    rw [sub_smul, happ, sub_self]
  have hcoeff : mu * α - α * rmsEigenvalue p s = 0 :=
    (smul_eq_zero.mp hdiff).resolve_right (rmsEigenvectorOmega2_ne_zero p s)
  have hmul : mu * α = rmsEigenvalue p s * α := by linear_combination hcoeff
  exact mul_right_cancel₀ hα hmul

/-- Whenever `rmsEigenvalue p s ≠ 0`, `rmsEigenvalue p s` is an eigenvalue of the non-overlapping
RMS error operator `P_RMS`. -/
theorem rmsErrorOp_noOv_eigenvalue (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hmu : rmsEigenvalue p s ≠ 0) :
    ∃ w : Var → K, w ≠ 0 ∧
      rmsErrorOp (systemMatrix p s) omega1Own omega1Own ext1NoOv
        omega2Own omega2Own ext2NoOv *ᵥ w = rmsEigenvalue p s • w :=
  rmsErrorOp_eigenvalue_of_mul (systemMatrix p s)
    omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv
    disjoint_omega1Own_omega2Own disjoint_ext1NoOv_omega1Own disjoint_ext2NoOv_omega2Own
    hmu (rmsEigenvectorOmega2_ne_zero p s) (rmsProduct_noOv_eigenvector p s hC1 hs)

/-- Whenever `rmsEigenvalue p s ≠ 0`, `rmsEigenvalue p s` is an eigenvalue of the overlap-1
RMS error operator `P_RMS`. -/
theorem rmsErrorOp_ov_eigenvalue (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hmu : rmsEigenvalue p s ≠ 0) :
    ∃ w : Var → K, w ≠ 0 ∧
      rmsErrorOp (systemMatrix p s) omega1Ov omega1Own ext1Ov
        omega2Ov omega2Own ext2Ov *ᵥ w = rmsEigenvalue p s • w :=
  rmsErrorOp_eigenvalue_of_mul (systemMatrix p s)
    omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov
    disjoint_omega1Own_omega2Own disjoint_ext1Ov_omega1Own disjoint_ext2Ov_omega2Own
    hmu (rmsEigenvectorOmega2_ne_zero p s) (rmsProduct_ov_eigenvector p s hC1 hs)

/-- Every nonzero eigenvalue `mu` of the non-overlapping RMS error operator `P_RMS` equals
`rmsEigenvalue p s`. -/
theorem rmsErrorOp_noOv_eigenvalue_eq (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    {mu : K} (hmu : mu ≠ 0) {w : Var → K} (hw : w ≠ 0)
    (heig : rmsErrorOp (systemMatrix p s) omega1Own omega1Own ext1NoOv
      omega2Own omega2Own ext2NoOv *ᵥ w = mu • w) :
    mu = rmsEigenvalue p s :=
  rmsErrorOp_eigenvalue_eq_of_rank_one p s omega1Own ext1NoOv omega2Own ext2NoOv
    disjoint_ext1NoOv_omega1Own disjoint_ext2NoOv_omega2Own
    (-(p.C2 * s * (w .v6 + p.L2 * s * w .i67))) mu hmu hw heig
    (rmsProduct_noOv_rank_one p s hC1 hs w) (rmsProduct_noOv_eigenvector p s hC1 hs)

/-- Every nonzero eigenvalue `mu` of the overlap-1 RMS error operator `P_RMS` equals
`rmsEigenvalue p s`. -/
theorem rmsErrorOp_ov_eigenvalue_eq (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    {mu : K} (hmu : mu ≠ 0) {w : Var → K} (hw : w ≠ 0)
    (heig : rmsErrorOp (systemMatrix p s) omega1Ov omega1Own ext1Ov
      omega2Ov omega2Own ext2Ov *ᵥ w = mu • w) :
    mu = rmsEigenvalue p s :=
  rmsErrorOp_eigenvalue_eq_of_rank_one p s omega1Ov ext1Ov omega2Ov ext2Ov
    disjoint_ext1Ov_omega1Own disjoint_ext2Ov_omega2Own
    (-(p.C2 * s * (w .v6 + p.L2 * s * w .i56))) mu hmu hw heig
    (rmsProduct_ov_rank_one p s hC1 hs w) (rmsProduct_ov_eigenvector p s hC1 hs)

/-- Any nonzero square root `lam` of `rmsEigenvalue p s` is an eigenvalue of the non-overlapping
RAS error operator `P_RAS` (giving the `±√(λ_RMS)` pair in Table 1). -/
theorem rasErrorOp_noOv_eigenvalue (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    {lam : K} (hlam : lam ≠ 0) (hsq : lam ^ 2 = rmsEigenvalue p s) :
    ∃ v : Var → K, v ≠ 0 ∧
      rasErrorOp (systemMatrix p s) omega1Own omega1Own ext1NoOv
        omega2Own omega2Own ext2NoOv *ᵥ v = lam • v :=
  rasErrorOp_eigenvalue_of_sq_mul (systemMatrix p s)
    omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv
    disjoint_omega1Own_omega2Own disjoint_ext1NoOv_omega1Own disjoint_ext2NoOv_omega2Own
    hlam (rmsEigenvectorOmega2_ne_zero p s)
    (by rw [hsq]; exact rmsProduct_noOv_eigenvector p s hC1 hs)

/-- Any nonzero square root `lam` of `rmsEigenvalue p s` is an eigenvalue of the overlap-1
RAS error operator `P_RAS`. -/
theorem rasErrorOp_ov_eigenvalue (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    {lam : K} (hlam : lam ≠ 0) (hsq : lam ^ 2 = rmsEigenvalue p s) :
    ∃ v : Var → K, v ≠ 0 ∧
      rasErrorOp (systemMatrix p s) omega1Ov omega1Own ext1Ov
        omega2Ov omega2Own ext2Ov *ᵥ v = lam • v :=
  rasErrorOp_eigenvalue_of_sq_mul (systemMatrix p s)
    omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov
    disjoint_omega1Own_omega2Own disjoint_ext1Ov_omega1Own disjoint_ext2Ov_omega2Own
    hlam (rmsEigenvectorOmega2_ne_zero p s)
    (by rw [hsq]; exact rmsProduct_ov_eigenvector p s hC1 hs)

/-- Every nonzero eigenvalue of the non-overlapping RAS error operator `P_RAS` satisfies
`lam ^ 2 = rmsEigenvalue p s`. -/
theorem rasErrorOp_noOv_eigenvalue_sq_eq (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    {lam : K} (hlam : lam ≠ 0) {v : Var → K} (hv : v ≠ 0)
    (heig : rasErrorOp (systemMatrix p s) omega1Own omega1Own ext1NoOv
      omega2Own omega2Own ext2NoOv *ᵥ v = lam • v) :
    lam ^ 2 = rmsEigenvalue p s := by
  obtain ⟨u, hu, hu_eig, _⟩ := rasErrorOp_eigenvalue_sq_rmsErrorOp (systemMatrix p s)
    omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv
    disjoint_omega1Own_omega2Own union_omega1Own_omega2Own
    disjoint_ext1NoOv_omega1Own disjoint_ext2NoOv_omega2Own hlam hv heig
  exact eigenvalue_eq_of_rank_one p s _
    (-(p.C2 * s * (u .v6 + p.L2 * s * u .i67))) (lam ^ 2) (pow_ne_zero 2 hlam) hu hu_eig
    (rmsProduct_noOv_rank_one p s hC1 hs u) (rmsProduct_noOv_eigenvector p s hC1 hs)

/-- Every nonzero eigenvalue of the overlap-1 RAS error operator `P_RAS` satisfies
`lam ^ 2 = rmsEigenvalue p s`. -/
theorem rasErrorOp_ov_eigenvalue_sq_eq (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    {lam : K} (hlam : lam ≠ 0) {v : Var → K} (hv : v ≠ 0)
    (heig : rasErrorOp (systemMatrix p s) omega1Ov omega1Own ext1Ov
      omega2Ov omega2Own ext2Ov *ᵥ v = lam • v) :
    lam ^ 2 = rmsEigenvalue p s := by
  obtain ⟨u, hu, hu_eig, _⟩ := rasErrorOp_eigenvalue_sq_rmsErrorOp (systemMatrix p s)
    omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov
    disjoint_omega1Own_omega2Own union_omega1Own_omega2Own
    disjoint_ext1Ov_omega1Own disjoint_ext2Ov_omega2Own hlam hv heig
  exact eigenvalue_eq_of_rank_one p s _
    (-(p.C2 * s * (u .v6 + p.L2 * s * u .i56))) (lam ^ 2) (pow_ne_zero 2 hlam) hu hu_eig
    (rmsProduct_ov_rank_one p s hC1 hs u) (rmsProduct_ov_eigenvector p s hC1 hs)

/-- `1 - P_RMS` (without overlap) is invertible whenever `C₁ ≠ 0`, `s ≠ 0`, and
`rmsEigenvalue p s ≠ 1`. -/
theorem isUnit_one_sub_rmsErrorOp_noOv (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hne1 : rmsEigenvalue p s ≠ 1) :
    IsUnit (1 - rmsErrorOp (systemMatrix p s)
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv) := by
  refine isUnit_of_mulVec_injective _ fun w hw ↦ ?_
  by_contra hw0
  have heig : rmsErrorOp (systemMatrix p s)
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv *ᵥ w = (1 : K) • w := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hw
    rw [one_smul]
    exact hw.symm
  exact hne1 (rmsErrorOp_noOv_eigenvalue_eq p s hC1 hs one_ne_zero hw0 heig).symm

/-- `1 - P_RMS` (with overlap 1) is invertible whenever `C₁ ≠ 0`, `s ≠ 0`, and
`rmsEigenvalue p s ≠ 1`. -/
theorem isUnit_one_sub_rmsErrorOp_ov (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hne1 : rmsEigenvalue p s ≠ 1) :
    IsUnit (1 - rmsErrorOp (systemMatrix p s)
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov) := by
  refine isUnit_of_mulVec_injective _ fun w hw ↦ ?_
  by_contra hw0
  have heig : rmsErrorOp (systemMatrix p s)
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov *ᵥ w = (1 : K) • w := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hw
    rw [one_smul]
    exact hw.symm
  exact hne1 (rmsErrorOp_ov_eigenvalue_eq p s hC1 hs one_ne_zero hw0 heig).symm

/-- `1 - P_RAS` (without overlap) is invertible whenever `C₁ ≠ 0`, `s ≠ 0`, and
`rmsEigenvalue p s ≠ 1`. -/
theorem isUnit_one_sub_rasErrorOp_noOv (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hne1 : rmsEigenvalue p s ≠ 1) :
    IsUnit (1 - rasErrorOp (systemMatrix p s)
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv) := by
  refine isUnit_of_mulVec_injective _ fun v hv ↦ ?_
  by_contra hv0
  have heig : rasErrorOp (systemMatrix p s)
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv *ᵥ v = (1 : K) • v := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    rw [one_smul]
    exact hv.symm
  have hsq := rasErrorOp_noOv_eigenvalue_sq_eq p s hC1 hs one_ne_zero hv0 heig
  rw [one_pow] at hsq
  exact hne1 hsq.symm

/-- `1 - P_RAS` (with overlap 1) is invertible whenever `C₁ ≠ 0`, `s ≠ 0`, and
`rmsEigenvalue p s ≠ 1`. -/
theorem isUnit_one_sub_rasErrorOp_ov (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hne1 : rmsEigenvalue p s ≠ 1) :
    IsUnit (1 - rasErrorOp (systemMatrix p s)
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov) := by
  refine isUnit_of_mulVec_injective _ fun v hv ↦ ?_
  by_contra hv0
  have heig : rasErrorOp (systemMatrix p s)
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov *ᵥ v = (1 : K) • v := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    rw [one_smul]
    exact hv.symm
  have hsq := rasErrorOp_ov_eigenvalue_sq_eq p s hC1 hs one_ne_zero hv0 heig
  rw [one_pow] at hsq
  exact hne1 hsq.symm

/-- Exact one-step Aitken acceleration recovers the exact RLC circuit solution `xStar` from any
initial guess `x₀` for the non-overlapping RAS iteration (Eq. `shourick_contrib_EqAitken`). -/
theorem aitkenAccel_rlc_noOv (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (b xStar x₀ : Var → K) (hsol : systemMatrix p s *ᵥ xStar = b)
    (hunit : IsUnit (1 - rasErrorOp (systemMatrix p s)
      omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv)) :
    aitkenAccel
      (rasErrorOp (systemMatrix p s) omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv)
      x₀
      (rasStep (systemMatrix p s) omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv b x₀) =
      xStar := by
  have hfix := rasStep_fixed (systemMatrix p s)
    omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv
    (Finset.Subset.refl _) (Finset.Subset.refl _)
    disjoint_omega1Own_omega2Own union_omega1Own_omega2Own
    disjoint_omega1Own_ext1NoOv disjoint_omega2Own_ext2NoOv
    (ext1NoOv_complete p s) (ext2NoOv_complete p s)
    (isUnit_subdomain1_noOv p s) (isUnit_subdomain2_noOv p s hC1 hs) b xStar hsol
  rw [rasStep_eq_affine] at hfix ⊢
  exact aitkenAccel_eq_fixed _ _ xStar x₀ hfix hunit

/-- Exact one-step Aitken acceleration recovers the exact RLC circuit solution `xStar` from any
initial guess `x₀` for the overlap-1 RAS iteration (Eq. `shourick_contrib_EqAitken`). -/
theorem aitkenAccel_rlc_ov (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (b xStar x₀ : Var → K) (hsol : systemMatrix p s *ᵥ xStar = b)
    (hunit : IsUnit (1 - rasErrorOp (systemMatrix p s)
      omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov)) :
    aitkenAccel
      (rasErrorOp (systemMatrix p s) omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov)
      x₀
      (rasStep (systemMatrix p s) omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov b x₀) =
      xStar := by
  have hfix := rasStep_fixed (systemMatrix p s)
    omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov
    omega1Own_subset_omega1Ov omega2Own_subset_omega2Ov
    disjoint_omega1Own_omega2Own union_omega1Own_omega2Own
    disjoint_omega1Ov_ext1Ov disjoint_omega2Ov_ext2Ov
    (ext1Ov_complete p s) (ext2Ov_complete p s)
    (isUnit_subdomain1_ov p s) (isUnit_subdomain2_ov p s hC1 hs) b xStar hsol
  rw [rasStep_eq_affine] at hfix ⊢
  exact aitkenAccel_eq_fixed _ _ xStar x₀ hfix hunit

/-- Exact one-step Aitken acceleration recovers the exact RLC circuit solution `xStar` from any
initial guess `x₀` for the non-overlapping RAS iteration whenever `C₁ ≠ 0`, `s ≠ 0`, and
`rmsEigenvalue p s ≠ 1`. -/
theorem aitkenAccel_rlc_noOv_of_ne_one (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hne1 : rmsEigenvalue p s ≠ 1) (b xStar x₀ : Var → K) (hsol : systemMatrix p s *ᵥ xStar = b) :
    aitkenAccel
      (rasErrorOp (systemMatrix p s) omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv)
      x₀
      (rasStep (systemMatrix p s) omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv b x₀) =
      xStar :=
  aitkenAccel_rlc_noOv p s hC1 hs b xStar x₀ hsol
    (isUnit_one_sub_rasErrorOp_noOv p s hC1 hs hne1)

/-- Exact one-step Aitken acceleration recovers the exact RLC circuit solution `xStar` from any
initial guess `x₀` for the overlap-1 RAS iteration whenever `C₁ ≠ 0`, `s ≠ 0`, and
`rmsEigenvalue p s ≠ 1`. -/
theorem aitkenAccel_rlc_ov_of_ne_one (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hne1 : rmsEigenvalue p s ≠ 1) (b xStar x₀ : Var → K) (hsol : systemMatrix p s *ᵥ xStar = b) :
    aitkenAccel
      (rasErrorOp (systemMatrix p s) omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov)
      x₀
      (rasStep (systemMatrix p s) omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov b x₀) =
      xStar :=
  aitkenAccel_rlc_ov p s hC1 hs b xStar x₀ hsol
    (isUnit_one_sub_rasErrorOp_ov p s hC1 hs hne1)

/-- Exact one-step Aitken acceleration recovers the exact RLC circuit solution `xStar` from any
initial guess `x₀` for the non-overlapping RMS iteration whenever `C₁ ≠ 0`, `s ≠ 0`, and
`rmsEigenvalue p s ≠ 1`. -/
theorem aitkenAccel_rms_rlc_noOv (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hne1 : rmsEigenvalue p s ≠ 1) (b xStar x₀ : Var → K) (hsol : systemMatrix p s *ᵥ xStar = b) :
    aitkenAccel
      (rmsErrorOp (systemMatrix p s) omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv)
      x₀
      (rmsStep (systemMatrix p s) omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv b x₀) =
      xStar := by
  have hfix := rmsStep_fixed (systemMatrix p s)
    omega1Own omega1Own ext1NoOv omega2Own omega2Own ext2NoOv
    (Finset.Subset.refl _) (Finset.Subset.refl _)
    disjoint_omega1Own_omega2Own union_omega1Own_omega2Own
    disjoint_omega1Own_ext1NoOv disjoint_omega2Own_ext2NoOv
    (ext1NoOv_complete p s) (ext2NoOv_complete p s)
    (isUnit_subdomain1_noOv p s) (isUnit_subdomain2_noOv p s hC1 hs) b xStar hsol
  rw [rmsStep_eq_affine] at hfix ⊢
  exact aitkenAccel_eq_fixed _ _ xStar x₀ hfix (isUnit_one_sub_rmsErrorOp_noOv p s hC1 hs hne1)

/-- Exact one-step Aitken acceleration recovers the exact RLC circuit solution `xStar` from any
initial guess `x₀` for the overlap-1 RMS iteration whenever `C₁ ≠ 0`, `s ≠ 0`, and
`rmsEigenvalue p s ≠ 1`. -/
theorem aitkenAccel_rms_rlc_ov (p : Params K) (s : K) (hC1 : p.C1 ≠ 0) (hs : s ≠ 0)
    (hne1 : rmsEigenvalue p s ≠ 1) (b xStar x₀ : Var → K) (hsol : systemMatrix p s *ᵥ xStar = b) :
    aitkenAccel
      (rmsErrorOp (systemMatrix p s) omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov)
      x₀
      (rmsStep (systemMatrix p s) omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov b x₀) =
      xStar := by
  have hfix := rmsStep_fixed (systemMatrix p s)
    omega1Ov omega1Own ext1Ov omega2Ov omega2Own ext2Ov
    omega1Own_subset_omega1Ov omega2Own_subset_omega2Ov
    disjoint_omega1Own_omega2Own union_omega1Own_omega2Own
    disjoint_omega1Ov_ext1Ov disjoint_omega2Ov_ext2Ov
    (ext1Ov_complete p s) (ext2Ov_complete p s)
    (isUnit_subdomain1_ov p s) (isUnit_subdomain2_ov p s hC1 hs) b xStar hsol
  rw [rmsStep_eq_affine] at hfix ⊢
  exact aitkenAccel_eq_fixed _ _ xStar x₀ hfix (isUnit_one_sub_rmsErrorOp_ov p s hC1 hs hne1)

end ExactSpectralAnalysis

end Papers.arxiv_2102_02507.RlcCircuit
