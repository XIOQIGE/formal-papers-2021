module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Pairwise Isotropic GMRF Model, Pseudo-Likelihood, Entropy, and Metric Tensor Definitions

This module defines the canonical mathematical objects for Alexandre L. M. Levada's
*Geodesic curves in Gaussian random field manifolds* (`arXiv:2111.03905v1`):

1. **Parameter space & neighborhood patch covariance**:
   - Coordinates `θ : Fin 3 → ℝ` representing `θ 0 = μ` (mean), `θ 1 = σ²` (variance), and
     `θ 2 = β` (inverse temperature), together with the standard 3D parameter space
     `EuclideanSpace ℝ (Fin 3)` and open domains `gmrfParamOpen`, `gmrfSchurDomain`.
   - The second-order neighborhood index `Fin 8` (`Δ = 8`) and general finite neighborhood index
     type `η` (`[Fintype η]`), together with a positive-definite `(1 + Δ) × (1 + Δ)` patch
     covariance matrix `Σp : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ` decomposing into central variance
     `Σp (Sum.inl ()) (Sum.inl ())`, cross-covariance vector `ρ : η → ℝ`, and neighbor covariance
     submatrix `Σp⁻ : Matrix η η ℝ` (`patchCenterVar`, `patchCrossCov`, `patchNbrCov`).
2. **Local conditional density, pseudo-likelihood & exponential family**:
   - `gmrfLocalDensity`, `gmrfLogLocalDensity`, `gmrfPseudoLikelihood`, and the curved
     five-parameter exponential-family natural parameters `gmrfNaturalParam` / sufficient
     statistics `gmrfSuffStat` / normalization `gmrfLogPartition`, plus the `β = 0` Gaussian
     reduction (`iidGaussianNaturalParam`, `iidGaussianSuffStat`, `iidGaussianLogPartition`).
3. **Fisher metric tensor & Kronecker tensorial representation**:
   - Entry-sum functionals `vecEntrySum` and `matEntrySum` (`‖·‖₊`), Kronecker product sums
     (`⊗ₖ`), the exact Fisher metric entries `gmrfFisher11`, `gmrfFisher22`, `gmrfFisher23`,
     `gmrfFisher33`, the block-diagonal `3 × 3` symmetric Fisher matrix `gmrfFisherMatrix`, and
     the corresponding differential entropy formula `gmrfEntropy` relative to the Gaussian
     entropy `gaussianEntropy`.
4. **Paper errata statements**:
   - Explicit formulas for the compiled-source discrepancies (`paperPseudoLikelihoodC5`,
     `paperFisher22`) recorded separately so both the true derivations and the errata
     disproofs/repairs remain cleanly separated.

## Main declarations

- `Papers.arxiv_2111_03905.paramMu`, `paramVar`, `paramBeta`, `gmrfParamVec`,
  `gmrfParamOpen`, `gmrfSchurDomain`: parameter accessors and open parameter manifolds.
- `Papers.arxiv_2111_03905.patchCenterVar`, `patchCrossCov`, `patchNbrCov`,
  `patchCovMatrix`, `vecEntrySum`, `matEntrySum`: block covariance decomposition from
  `Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ` and entry sums `‖·‖₊`.
- `Papers.arxiv_2111_03905.gmrfLocalResidual`, `gmrfLocalDensity`,
  `gmrfLogLocalDensity`, `gmrfPseudoLikelihood`: Section 2 local conditional density and
  pseudo-likelihood.
- `Papers.arxiv_2111_03905.gmrfNaturalParam`, `gmrfSuffStat`, `gmrfLogPartition`,
  `iidGaussianNaturalParam`, `iidGaussianSuffStat`, `iidGaussianLogPartition`: Section 2.1
  exponential-family decomposition.
- `Papers.arxiv_2111_03905.gmrfFisher11`, `gmrfFisher22`, `gmrfFisher23`, `gmrfFisher33`,
  `gmrfFisherMatrix`, `gaussianEntropy`, `gmrfEntropy`: Section 3.3–3.5 metric tensor and
  entropy formulas.

## Source correspondence

- Section 2 (`elsarticle-template.tex:93-152`, ``, Fig. `\ref{fig:neigh}`).
- Section 3 (`elsarticle-template.tex:154-406`, ``, ``,
  ``, ``, ``, ``,
  Fig. `\ref{fig:cov_matrix}`).

## Formalization Notes

- Compiled `c₅` in `elsarticle-template.tex:126,132` writes `-β / (2 * σ²)` instead of
  `-β² / (2 * σ²)`; `gmrfNaturalParam` uses the exact `-β² / (2 * σ²)` while
  `paperPseudoLikelihoodC5` records the compiled expression.
- Compiled `g₂₂` in `elsarticle-template.tex:294,381` omits the factor `1 / 4` on the `β⁴`
  term (`+3 * β⁴` instead of `+(3 / 4) * β⁴`); `gmrfFisher22` uses the exact `+(3 / 4) * β⁴`
  while `paperFisher22` records the compiled expression.
-/

public section

open Matrix Real MeasureTheory ProbabilityTheory
open scoped BigOperators Kronecker

namespace Papers.arxiv_2111_03905

/-! ### 1. Parameter coordinates, open domain & patch covariance decomposition -/

section ParametersAndPatch

/-- Mean coordinate `θ 0 = μ` of the GMRF parameter vector `θ : Fin 3 → ℝ`. -/
def paramMu (θ : Fin 3 → ℝ) : ℝ := θ 0

/-- Variance coordinate `θ 1 = σ²` of the GMRF parameter vector `θ : Fin 3 → ℝ`. -/
def paramVar (θ : Fin 3 → ℝ) : ℝ := θ 1

/-- Inverse-temperature coordinate `θ 2 = β` of the GMRF parameter vector `θ : Fin 3 → ℝ`. -/
def paramBeta (θ : Fin 3 → ℝ) : ℝ := θ 2

/-- Definitional unfolding of `paramMu`. -/
lemma paramMu_def : paramMu = fun θ : Fin 3 → ℝ ↦ θ 0 := by rfl

/-- Evaluation of `paramMu`. -/
@[simp, grind =] lemma paramMu_apply (θ : Fin 3 → ℝ) : paramMu θ = θ 0 := by rfl

/-- Definitional unfolding of `paramVar`. -/
lemma paramVar_def : paramVar = fun θ : Fin 3 → ℝ ↦ θ 1 := by rfl

/-- Evaluation of `paramVar`. -/
@[simp, grind =] lemma paramVar_apply (θ : Fin 3 → ℝ) : paramVar θ = θ 1 := by rfl

/-- Definitional unfolding of `paramBeta`. -/
lemma paramBeta_def : paramBeta = fun θ : Fin 3 → ℝ ↦ θ 2 := by rfl

/-- Evaluation of `paramBeta`. -/
@[simp, grind =] lemma paramBeta_apply (θ : Fin 3 → ℝ) : paramBeta θ = θ 2 := by rfl

/-- Pack `(μ, σ², β)` into a coordinate vector `Fin 3 → ℝ`. -/
def gmrfParamVec (μ σ2 β : ℝ) : Fin 3 → ℝ := ![μ, σ2, β]

/-- Definitional unfolding of `gmrfParamVec`. -/
lemma gmrfParamVec_def (μ σ2 β : ℝ) : gmrfParamVec μ σ2 β = ![μ, σ2, β] := by rfl

/-- Coordinate evaluations of `gmrfParamVec`. -/
@[simp, grind =] lemma gmrfParamVec_zero (μ σ2 β : ℝ) : gmrfParamVec μ σ2 β 0 = μ := by rfl
@[simp, grind =] lemma gmrfParamVec_one (μ σ2 β : ℝ) : gmrfParamVec μ σ2 β 1 = σ2 := by rfl
@[simp, grind =] lemma gmrfParamVec_two (μ σ2 β : ℝ) : gmrfParamVec μ σ2 β 2 = β := by rfl

/-- Open parameter domain `{θ : Fin 3 → ℝ | 0 < θ 1 ∧ 1 - θ 2 * Δ ≠ 0}` for neighborhood size
`Δ : ℕ` (canonical second-order lattice uses `Δ = 8`). -/
def gmrfParamOpen (Δ : ℕ) : Set (Fin 3 → ℝ) :=
  {θ : Fin 3 → ℝ | 0 < θ 1 ∧ 1 - θ 2 * (Δ : ℝ) ≠ 0}

/-- Definitional unfolding of `gmrfParamOpen`. -/
lemma gmrfParamOpen_def (Δ : ℕ) :
    gmrfParamOpen Δ = {θ : Fin 3 → ℝ | 0 < θ 1 ∧ 1 - θ 2 * (Δ : ℝ) ≠ 0} := by rfl

/-- Membership characterization for `gmrfParamOpen`. -/
@[simp, grind =] lemma mem_gmrfParamOpen_iff {Δ : ℕ} {θ : Fin 3 → ℝ} :
    θ ∈ gmrfParamOpen Δ ↔ 0 < θ 1 ∧ 1 - θ 2 * (Δ : ℝ) ≠ 0 := by exact Iff.rfl

/-- `gmrfParamOpen Δ` is open in `Fin 3 → ℝ`. -/
lemma isOpen_gmrfParamOpen (Δ : ℕ) : IsOpen (gmrfParamOpen Δ) := by
  rw [gmrfParamOpen_def]
  have h1 : IsOpen {θ : Fin 3 → ℝ | 0 < θ 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h2 : IsOpen {θ : Fin 3 → ℝ | 1 - θ 2 * (Δ : ℝ) ≠ 0} :=
    isOpen_ne.preimage (continuous_const.sub ((continuous_apply 2).mul continuous_const))
  exact h1.inter h2

/-- Canonical open Euclidean domain in `EuclideanSpace ℝ (Fin 3)` where the patch covariance
with fixed `(ρ, sigmaM)` remains positive definite (`ρ ⬝ᵥ (sigmaM⁻¹ *ᵥ ρ) < σ²`) and
`1 - β * Δ ≠ 0`. -/
def gmrfSchurDomain {η : Type*} [Fintype η] [DecidableEq η]
    (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ : EuclideanSpace ℝ (Fin 3) |
    ρ ⬝ᵥ (sigmaM⁻¹ *ᵥ ρ) < θ 1 ∧ 1 - θ 2 * (Fintype.card η : ℝ) ≠ 0}

/-- Definitional unfolding of `gmrfSchurDomain`. -/
lemma gmrfSchurDomain_def {η : Type*} [Fintype η] [DecidableEq η]
    (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    gmrfSchurDomain ρ sigmaM =
      {θ : EuclideanSpace ℝ (Fin 3) |
        ρ ⬝ᵥ (sigmaM⁻¹ *ᵥ ρ) < θ 1 ∧ 1 - θ 2 * (Fintype.card η : ℝ) ≠ 0} := by rfl

/-- Membership characterization for `gmrfSchurDomain`. -/
@[simp, grind =] lemma mem_gmrfSchurDomain_iff {η : Type*} [Fintype η] [DecidableEq η]
    {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} {θ : EuclideanSpace ℝ (Fin 3)} :
    θ ∈ gmrfSchurDomain ρ sigmaM ↔
      ρ ⬝ᵥ (sigmaM⁻¹ *ᵥ ρ) < θ 1 ∧ 1 - θ 2 * (Fintype.card η : ℝ) ≠ 0 := by exact Iff.rfl

/-- `gmrfSchurDomain ρ sigmaM` is open in `EuclideanSpace ℝ (Fin 3)`. -/
lemma isOpen_gmrfSchurDomain {η : Type*} [Fintype η] [DecidableEq η]
    (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) : IsOpen (gmrfSchurDomain ρ sigmaM) := by
  rw [gmrfSchurDomain_def]
  have h1 : Continuous fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ 1 :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
  have h2 : Continuous fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ 2 :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2
  exact (isOpen_lt continuous_const h1).inter
    (isOpen_ne.preimage (continuous_const.sub (h2.mul continuous_const)))

/-- Central marginal variance `σ² = sigmaP (inl (), inl ())` extracted from a patch covariance
matrix `sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ`. -/
def patchCenterVar {η : Type*} (sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ) : ℝ :=
  sigmaP (Sum.inl ()) (Sum.inl ())

/-- Definitional unfolding of `patchCenterVar`. -/
lemma patchCenterVar_def {η : Type*} (sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ) :
    patchCenterVar sigmaP = sigmaP (Sum.inl ()) (Sum.inl ()) := by rfl

/-- Center-to-neighbor covariance vector `ρ : η → ℝ` (`σ_{ij} = sigmaP(i, j)` for `j ∈ η_i`)
extracted from the central row of `sigmaP` excluding the diagonal entry. -/
def patchCrossCov {η : Type*} (sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ) : η → ℝ :=
  fun j ↦ sigmaP (Sum.inl ()) (Sum.inr j)

/-- Definitional unfolding of `patchCrossCov`. -/
lemma patchCrossCov_def {η : Type*} (sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ) :
    patchCrossCov sigmaP = fun j ↦ sigmaP (Sum.inl ()) (Sum.inr j) := by rfl

/-- Pointwise evaluation of `patchCrossCov`. -/
@[simp, grind =] lemma patchCrossCov_apply {η : Type*}
    (sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ) (j : η) :
    patchCrossCov sigmaP j = sigmaP (Sum.inl ()) (Sum.inr j) := by rfl

/-- Neighbor-to-neighbor covariance submatrix `Σₚ⁻ : Matrix η η ℝ` obtained by removing the
central row and central column from `sigmaP`. -/
def patchNbrCov {η : Type*} (sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ) : Matrix η η ℝ :=
  sigmaP.submatrix Sum.inr Sum.inr

/-- Definitional unfolding of `patchNbrCov`. -/
lemma patchNbrCov_def {η : Type*} (sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ) :
    patchNbrCov sigmaP = sigmaP.submatrix Sum.inr Sum.inr := by rfl

/-- Entrywise evaluation of `patchNbrCov`. -/
@[simp, grind =] lemma patchNbrCov_apply {η : Type*}
    (sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ) (j k : η) :
    patchNbrCov sigmaP j k = sigmaP (Sum.inr j) (Sum.inr k) := by rfl

/-- Reconstruct the full `(1 + |η|) × (1 + |η|)` patch covariance matrix `Σ_p` from
central variance `σ²`, center-neighbor covariances `ρ`, and neighbor covariance `sigmaM`. -/
def patchCovMatrix {η : Type*} (σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ :=
  Matrix.fromBlocks (fun _ _ ↦ σ2) (fun _ j ↦ ρ j) (fun j _ ↦ ρ j) sigmaM

/-- Definitional unfolding of `patchCovMatrix`. -/
lemma patchCovMatrix_def {η : Type*} (σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    patchCovMatrix σ2 ρ sigmaM =
      Matrix.fromBlocks (fun _ _ ↦ σ2) (fun _ j ↦ ρ j) (fun j _ ↦ ρ j) sigmaM := by rfl

/-- Entry evaluations of `patchCovMatrix`. -/
@[simp, grind =] lemma patchCovMatrix_inl_inl {η : Type*}
    (σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) (u v : Unit) :
    patchCovMatrix σ2 ρ sigmaM (Sum.inl u) (Sum.inl v) = σ2 := by rfl

@[simp, grind =] lemma patchCovMatrix_inl_inr {η : Type*}
    (σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) (u : Unit) (j : η) :
    patchCovMatrix σ2 ρ sigmaM (Sum.inl u) (Sum.inr j) = ρ j := by rfl

@[simp, grind =] lemma patchCovMatrix_inr_inl {η : Type*}
    (σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) (j : η) (u : Unit) :
    patchCovMatrix σ2 ρ sigmaM (Sum.inr j) (Sum.inl u) = ρ j := by rfl

@[simp, grind =] lemma patchCovMatrix_inr_inr {η : Type*}
    (σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) (j k : η) :
    patchCovMatrix σ2 ρ sigmaM (Sum.inr j) (Sum.inr k) = sigmaM j k := by rfl

/-- Block evaluations of `patchCovMatrix`. -/
@[simp, grind =] lemma patchCenterVar_patchCovMatrix {η : Type*}
    (σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    patchCenterVar (patchCovMatrix σ2 ρ sigmaM) = σ2 := by rfl

@[simp, grind =] lemma patchCrossCov_patchCovMatrix {η : Type*}
    (σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    patchCrossCov (patchCovMatrix σ2 ρ sigmaM) = ρ := by rfl

@[simp, grind =] lemma patchNbrCov_patchCovMatrix {η : Type*}
    (σ2 : ℝ) (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    patchNbrCov (patchCovMatrix σ2 ρ sigmaM) = sigmaM := by rfl

/-- Symmetry of `patchCovMatrix` when `sigmaM` is symmetric. -/
lemma patchCovMatrix_isSymm {η : Type*} {σ2 : ℝ} {ρ : η → ℝ} {sigmaM : Matrix η η ℝ}
    (hs : sigmaM.IsSymm) : (patchCovMatrix σ2 ρ sigmaM).IsSymm := by
  ext i j
  rcases i with u | j₀ <;> rcases j with v | k₀ <;> simp [hs.apply]

/-- Reconstructing a symmetric `Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ` from its central,
cross-covariance, and neighbor blocks recovers the original matrix. -/
lemma patchCovMatrix_reconstruct {η : Type*} {sigmaP : Matrix (Unit ⊕ η) (Unit ⊕ η) ℝ}
    (hs : sigmaP.IsSymm) :
    patchCovMatrix (patchCenterVar sigmaP) (patchCrossCov sigmaP) (patchNbrCov sigmaP) =
      sigmaP := by
  ext i j
  rcases i with ⟨⟩ | j₀ <;> rcases j with ⟨⟩ | k₀
  · simp [patchCenterVar_def]
  · simp [patchCrossCov_def]
  · simp [patchCrossCov_def, ← hs.apply (Sum.inl ()) (Sum.inr j₀)]
  · simp [patchNbrCov_def]

/-- Total entry sum `‖v‖₊ = ∑ j, v j` of a finite vector `v : η → ℝ`. -/
def vecEntrySum {η : Type*} [Fintype η] (v : η → ℝ) : ℝ := ∑ j : η, v j

/-- Definitional unfolding of `vecEntrySum`. -/
lemma vecEntrySum_def {η : Type*} [Fintype η] (v : η → ℝ) :
    vecEntrySum v = ∑ j : η, v j := by rfl

/-- Constant-vector entry sum. -/
lemma vecEntrySum_const {η : Type*} [Fintype η] (c : ℝ) :
    vecEntrySum (fun _ : η ↦ c) = (Fintype.card η : ℝ) * c := by
  simp [vecEntrySum_def]

/-- Total entry sum `‖A‖₊ = ∑ j, ∑ k, A j k` of a finite matrix `A : Matrix ι κ ℝ`. -/
def matEntrySum {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ j : ι, ∑ k : κ, A j k

/-- Definitional unfolding of `matEntrySum`. -/
lemma matEntrySum_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    matEntrySum A = ∑ j : ι, ∑ k : κ, A j k := by rfl

/-- Kronecker-style vector-matrix tensor sum `‖v ⊗ M‖₊` realized via `Matrix.replicateRow`
and `Matrix.kronecker` (`⊗ₖ`). -/
lemma matEntrySum_replicateRow_kronecker {η ι κ : Type*}
    [Fintype η] [Fintype ι] [Fintype κ] (v : η → ℝ) (M : Matrix ι κ ℝ) :
    matEntrySum (Matrix.replicateRow Unit v ⊗ₖ M) = vecEntrySum v * matEntrySum M := by
  simp only [matEntrySum_def, vecEntrySum_def, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.replicateRow_apply, Fintype.sum_unique]
  calc ∑ j : ι, ∑ k : η, ∑ l : κ, v k * M j l
      = ∑ j : ι, ∑ l : κ, ∑ k : η, v k * M j l := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j : ι, ∑ l : κ, (∑ k : η, v k) * M j l := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_mul]
    _ = (∑ k : η, v k) * ∑ j : ι, ∑ l : κ, M j l := by
        simp_rw [← Finset.mul_sum]

/-- Kronecker product of two vectors `(replicateRow Unit u ⊗ₖ replicateRow Unit v)` sums to the
product of their entry sums. -/
lemma matEntrySum_replicateRow_kronecker_replicateRow {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) :
    matEntrySum (Matrix.replicateRow Unit u ⊗ₖ Matrix.replicateRow Unit v) =
      vecEntrySum u * vecEntrySum v := by
  simp only [matEntrySum_def, vecEntrySum_def, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.replicateRow_apply, Fintype.sum_unique]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Kronecker product of two matrices `A ⊗ₖ B` sums to `matEntrySum A * matEntrySum B`. -/
lemma matEntrySum_kronecker {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    (A : Matrix ι₁ κ₁ ℝ) (B : Matrix ι₂ κ₂ ℝ) :
    matEntrySum (A ⊗ₖ B) = matEntrySum A * matEntrySum B := by
  simp only [matEntrySum_def, Fintype.sum_prod_type, Matrix.kronecker_apply]
  calc ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₁ * B i₂ j₂
      = ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, A i₁ j₁ * B i₂ j₂ := by
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    _ = ∑ i₁, ∑ j₁, A i₁ j₁ * ∑ i₂, ∑ j₂, B i₂ j₂ := by
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
        simp_rw [← Finset.mul_sum]
    _ = (∑ i₁, ∑ j₁, A i₁ j₁) * ∑ i₂, ∑ j₂, B i₂ j₂ := by
        simp_rw [← Finset.sum_mul]

end ParametersAndPatch

/-! ### 2. Local conditional density, pseudo-likelihood, and exponential-family forms -/

section LocalDensityAndPseudoLikelihood

/-- Residual `(x_i - μ) - β * ∑ j ∈ η_i, (x_j - μ)` appearing in the local GMRF density. -/
def gmrfLocalResidual {η : Type*} [Fintype η] (μ β : ℝ) (xc : ℝ) (xn : η → ℝ) : ℝ :=
  (xc - μ) - β * ∑ j : η, (xn j - μ)

/-- Definitional unfolding of `gmrfLocalResidual`. -/
lemma gmrfLocalResidual_def {η : Type*} [Fintype η] (μ β : ℝ) (xc : ℝ) (xn : η → ℝ) :
    gmrfLocalResidual μ β xc xn = (xc - μ) - β * ∑ j : η, (xn j - μ) := by rfl

/-- Rewrite the subtype sum in `gmrfLocalResidual` on a finite neighborhood `Finset V`. -/
lemma gmrfLocalResidual_subtype_eq {V : Type*}
    (nbrs : V → Finset V) (μ β : ℝ) (x : V → ℝ) (i : V) :
    gmrfLocalResidual μ β (x i) (fun j : {w // w ∈ nbrs i} ↦ x j.1) =
      (x i - μ) - β * ∑ j ∈ nbrs i, (x j - μ) := by
  rw [gmrfLocalResidual_def]
  congr 2
  exact Finset.sum_coe_sort (nbrs i) (fun j ↦ x j - μ)

/-- Local conditional Gaussian-Markov density:
`p(x_i | η_i, θ) = (1 / √(2 π σ²)) * exp(-((x_i - μ) - β ∑_{j ∈ η_i} (x_j - μ))² / (2 σ²))`. -/
noncomputable def gmrfLocalDensity {η : Type*} [Fintype η]
    (θ : Fin 3 → ℝ) (xc : ℝ) (xn : η → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * θ 1))⁻¹ *
    Real.exp (-(gmrfLocalResidual (θ 0) (θ 2) xc xn) ^ 2 / (2 * θ 1))

/-- Definitional unfolding of `gmrfLocalDensity`. -/
lemma gmrfLocalDensity_def {η : Type*} [Fintype η] (θ : Fin 3 → ℝ) (xc : ℝ) (xn : η → ℝ) :
    gmrfLocalDensity θ xc xn =
      (Real.sqrt (2 * Real.pi * θ 1))⁻¹ *
        Real.exp (-(gmrfLocalResidual (θ 0) (θ 2) xc xn) ^ 2 / (2 * θ 1)) := by rfl

/-- Closed-form log local conditional density `-1/2 * log(2 π σ²) - U² / (2 σ²)`. -/
noncomputable def gmrfLogLocalDensity {η : Type*} [Fintype η]
    (θ : Fin 3 → ℝ) (xc : ℝ) (xn : η → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (2 * Real.pi * θ 1) -
    (gmrfLocalResidual (θ 0) (θ 2) xc xn) ^ 2 / (2 * θ 1)

/-- Definitional unfolding of `gmrfLogLocalDensity`. -/
lemma gmrfLogLocalDensity_def {η : Type*} [Fintype η] (θ : Fin 3 → ℝ) (xc : ℝ) (xn : η → ℝ) :
    gmrfLogLocalDensity θ xc xn =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * θ 1) -
        (gmrfLocalResidual (θ 0) (θ 2) xc xn) ^ 2 / (2 * θ 1) := by rfl

/-- Positivity of `gmrfLocalDensity` for `0 < θ 1`. -/
lemma gmrfLocalDensity_pos {η : Type*} [Fintype η] {θ : Fin 3 → ℝ} (hvar : 0 < θ 1)
    (xc : ℝ) (xn : η → ℝ) : 0 < gmrfLocalDensity θ xc xn := by
  rw [gmrfLocalDensity_def]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * θ 1) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Logarithm of `gmrfLocalDensity` equals `gmrfLogLocalDensity` whenever `0 < θ 1`. -/
theorem log_gmrfLocalDensity {η : Type*} [Fintype η] {θ : Fin 3 → ℝ} (hvar : 0 < θ 1)
    (xc : ℝ) (xn : η → ℝ) :
    Real.log (gmrfLocalDensity θ xc xn) = gmrfLogLocalDensity θ xc xn := by
  rw [gmrfLocalDensity_def, gmrfLogLocalDensity_def]
  have hpi : 0 < 2 * Real.pi * θ 1 := by positivity
  have hsqrt_ne : Real.sqrt (2 * Real.pi * θ 1) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  rw [Real.log_mul (inv_ne_zero hsqrt_ne) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp,
    Real.sqrt_eq_rpow, Real.log_rpow hpi]
  ring

/-- Besag pseudo-likelihood function `F(X | η_i, θ) = ∏ i, p(x_i | η_i, θ)` on a finite
lattice `V` with neighborhood map `nbrs : V → Finset V`. -/
noncomputable def gmrfPseudoLikelihood {V : Type*} [Fintype V]
    (nbrs : V → Finset V) (θ : Fin 3 → ℝ) (x : V → ℝ) : ℝ :=
  ∏ i : V, gmrfLocalDensity θ (x i) (fun j : {w // w ∈ nbrs i} ↦ x j.1)

/-- Definitional unfolding of `gmrfPseudoLikelihood`. -/
lemma gmrfPseudoLikelihood_def {V : Type*} [Fintype V]
    (nbrs : V → Finset V) (θ : Fin 3 → ℝ) (x : V → ℝ) :
    gmrfPseudoLikelihood nbrs θ x =
      ∏ i : V, gmrfLocalDensity θ (x i) (fun j : {w // w ∈ nbrs i} ↦ x j.1) := by rfl

/-- Exact 5-component natural parameter vector `c(θ)` in the curved exponential-family
representation of the pairwise isotropic GMRF pseudo-likelihood (with `c₅ = -β² / (2 σ²)`). -/
noncomputable def gmrfNaturalParam (Δ : ℕ) (θ : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![ (θ 0 / θ 1) * (1 - θ 2 * (Δ : ℝ)),
     -(1 / (2 * θ 1)),
     θ 2 / θ 1,
     -((θ 2 * θ 0 / θ 1) * (1 - θ 2 * (Δ : ℝ))),
     -((θ 2) ^ 2 / (2 * θ 1)) ]

/-- Definitional unfolding of `gmrfNaturalParam`. -/
lemma gmrfNaturalParam_def (Δ : ℕ) (θ : Fin 3 → ℝ) :
    gmrfNaturalParam Δ θ =
      ![ (θ 0 / θ 1) * (1 - θ 2 * (Δ : ℝ)),
         -(1 / (2 * θ 1)),
         θ 2 / θ 1,
         -((θ 2 * θ 0 / θ 1) * (1 - θ 2 * (Δ : ℝ))),
         -((θ 2) ^ 2 / (2 * θ 1)) ] := by rfl

/-- Compiled-source fifth natural parameter `c₅ = -β / (2 σ²)` recorded for the erratum
counterexample (versus the exact `-β² / (2 σ²)`). -/
noncomputable def paperPseudoLikelihoodC5 (θ : Fin 3 → ℝ) : ℝ :=
  -(θ 2 / (2 * θ 1))

/-- Definitional unfolding of `paperPseudoLikelihoodC5`. -/
lemma paperPseudoLikelihoodC5_def (θ : Fin 3 → ℝ) :
    paperPseudoLikelihoodC5 θ = -(θ 2 / (2 * θ 1)) := by rfl

/-- Five-component sufficient statistics vector `T(X)` for a lattice `V` with neighborhoods
`nbrs : V → Finset V`. -/
def gmrfSuffStat {V : Type*} [Fintype V] (nbrs : V → Finset V) (x : V → ℝ) : Fin 5 → ℝ :=
  ![ ∑ i : V, x i,
     ∑ i : V, (x i) ^ 2,
     ∑ i : V, ∑ j ∈ nbrs i, x i * x j,
     ∑ i : V, ∑ j ∈ nbrs i, x j,
     ∑ i : V, ∑ j ∈ nbrs i, ∑ k ∈ nbrs i, x j * x k ]

/-- Definitional unfolding of `gmrfSuffStat`. -/
lemma gmrfSuffStat_def {V : Type*} [Fintype V] (nbrs : V → Finset V) (x : V → ℝ) :
    gmrfSuffStat nbrs x =
      ![ ∑ i : V, x i,
         ∑ i : V, (x i) ^ 2,
         ∑ i : V, ∑ j ∈ nbrs i, x i * x j,
         ∑ i : V, ∑ j ∈ nbrs i, x j,
         ∑ i : V, ∑ j ∈ nbrs i, ∑ k ∈ nbrs i, x j * x k ] := by rfl

/-- Parameter normalization term `d(θ)` in the pseudo-likelihood exponential-family
expansion. -/
noncomputable def gmrfLogPartition (n Δ : ℕ) (θ : Fin 3 → ℝ) : ℝ :=
  -((n : ℝ) / 2) * (Real.log (2 * Real.pi * θ 1) + (θ 0) ^ 2 / θ 1) +
    (θ 2 * (Δ : ℝ) * (θ 0) ^ 2 * (n : ℝ) / θ 1) * (1 - θ 2 * (Δ : ℝ) / 2)

/-- Definitional unfolding of `gmrfLogPartition`. -/
lemma gmrfLogPartition_def (n Δ : ℕ) (θ : Fin 3 → ℝ) :
    gmrfLogPartition n Δ θ =
      -((n : ℝ) / 2) * (Real.log (2 * Real.pi * θ 1) + (θ 0) ^ 2 / θ 1) +
        (θ 2 * (Δ : ℝ) * (θ 0) ^ 2 * (n : ℝ) / θ 1) * (1 - θ 2 * (Δ : ℝ) / 2) := by rfl

/-- Two-component natural parameters `c(θ) = (μ / σ², -1 / (2 σ²))` when `β = 0`. -/
noncomputable def iidGaussianNaturalParam (θ : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![θ 0 / θ 1, -(1 / (2 * θ 1))]

/-- Definitional unfolding of `iidGaussianNaturalParam`. -/
lemma iidGaussianNaturalParam_def (θ : Fin 3 → ℝ) :
    iidGaussianNaturalParam θ = ![θ 0 / θ 1, -(1 / (2 * θ 1))] := by rfl

/-- Two-component sufficient statistics `T(X) = (∑ x_i, ∑ x_i²)` when `β = 0`. -/
def iidGaussianSuffStat {V : Type*} [Fintype V] (x : V → ℝ) : Fin 2 → ℝ :=
  ![∑ i : V, x i, ∑ i : V, (x i) ^ 2]

/-- Definitional unfolding of `iidGaussianSuffStat`. -/
lemma iidGaussianSuffStat_def {V : Type*} [Fintype V] (x : V → ℝ) :
    iidGaussianSuffStat x = ![∑ i : V, x i, ∑ i : V, (x i) ^ 2] := by rfl

/-- Two-parameter Gaussian log-partition term `d(θ)` when `β = 0`. -/
noncomputable def iidGaussianLogPartition (n : ℕ) (θ : Fin 3 → ℝ) : ℝ :=
  -((n : ℝ) / 2) * (Real.log (2 * Real.pi * θ 1) + (θ 0) ^ 2 / θ 1)

/-- Definitional unfolding of `iidGaussianLogPartition`. -/
lemma iidGaussianLogPartition_def (n : ℕ) (θ : Fin 3 → ℝ) :
    iidGaussianLogPartition n θ =
      -((n : ℝ) / 2) * (Real.log (2 * Real.pi * θ 1) + (θ 0) ^ 2 / θ 1) := by rfl

end LocalDensityAndPseudoLikelihood

/-! ### 3. Metric tensor entries, Fisher matrix, and differential entropy -/

section FisherTensorAndEntropy

/-- Exact `(1, 1)` component `g₁₁(θ)` of the GMRF Fisher metric tensor. -/
noncomputable def gmrfFisher11 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  ((1 - θ 2 * (Δ : ℝ)) ^ 2 / θ 1) * (1 - (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) / θ 1)

/-- Definitional unfolding of `gmrfFisher11`. -/
lemma gmrfFisher11_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher11 Δ R₁ R₂ θ =
      ((1 - θ 2 * (Δ : ℝ)) ^ 2 / θ 1) * (1 - (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) / θ 1) := by rfl

/-- Exact `(2, 2)` component `g₂₂(θ)` of the GMRF Fisher metric tensor (with the exact `3/4`
coefficient on `β⁴`). -/
noncomputable def gmrfFisher22 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  1 / (2 * (θ 1) ^ 2) - (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) / (θ 1) ^ 3 +
    (3 * (θ 2) ^ 2 * R₁ ^ 2 - 3 * (θ 2) ^ 3 * R₁ * R₂ + (3 / 4 : ℝ) * (θ 2) ^ 4 * R₂ ^ 2) /
      (θ 1) ^ 4

/-- Definitional unfolding of `gmrfFisher22`. -/
lemma gmrfFisher22_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher22 R₁ R₂ θ =
      1 / (2 * (θ 1) ^ 2) - (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) / (θ 1) ^ 3 +
        (3 * (θ 2) ^ 2 * R₁ ^ 2 - 3 * (θ 2) ^ 3 * R₁ * R₂ + (3 / 4 : ℝ) * (θ 2) ^ 4 * R₂ ^ 2) /
          (θ 1) ^ 4 := by rfl

/-- Compiled-source `(2, 2)` formula recorded for the erratum counterexample, having `+3 * β⁴`
instead of `+(3/4) * β⁴` in the last numerator term. -/
noncomputable def paperFisher22 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  1 / (2 * (θ 1) ^ 2) - (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) / (θ 1) ^ 3 +
    (3 * (θ 2) ^ 2 * R₁ ^ 2 - 3 * (θ 2) ^ 3 * R₁ * R₂ + 3 * (θ 2) ^ 4 * R₂ ^ 2) /
      (θ 1) ^ 4

/-- Definitional unfolding of `paperFisher22`. -/
lemma paperFisher22_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    paperFisher22 R₁ R₂ θ =
      1 / (2 * (θ 1) ^ 2) - (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) / (θ 1) ^ 3 +
        (3 * (θ 2) ^ 2 * R₁ ^ 2 - 3 * (θ 2) ^ 3 * R₁ * R₂ + 3 * (θ 2) ^ 4 * R₂ ^ 2) /
          (θ 1) ^ 4 := by rfl

/-- Exact `(2, 3)` = `(3, 2)` component `g₂₃(θ)` of the GMRF Fisher metric tensor. -/
noncomputable def gmrfFisher23 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  (R₁ - θ 2 * R₂) / (θ 1) ^ 2 -
    (6 * θ 2 * R₁ ^ 2 - 9 * (θ 2) ^ 2 * R₁ * R₂ + 3 * (θ 2) ^ 3 * R₂ ^ 2) /
      (2 * (θ 1) ^ 3)

/-- Definitional unfolding of `gmrfFisher23`. -/
lemma gmrfFisher23_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher23 R₁ R₂ θ =
      (R₁ - θ 2 * R₂) / (θ 1) ^ 2 -
        (6 * θ 2 * R₁ ^ 2 - 9 * (θ 2) ^ 2 * R₁ * R₂ + 3 * (θ 2) ^ 3 * R₂ ^ 2) /
          (2 * (θ 1) ^ 3) := by rfl

/-- Exact `(3, 3)` component `g₃₃(θ)` of the GMRF Fisher metric tensor. -/
noncomputable def gmrfFisher33 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  R₂ / θ 1 +
    (2 * R₁ ^ 2 - 6 * θ 2 * R₁ * R₂ + 3 * (θ 2) ^ 2 * R₂ ^ 2) / (θ 1) ^ 2

/-- Definitional unfolding of `gmrfFisher33`. -/
lemma gmrfFisher33_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisher33 R₁ R₂ θ =
      R₂ / θ 1 +
        (2 * R₁ ^ 2 - 6 * θ 2 * R₁ * R₂ + 3 * (θ 2) ^ 2 * R₂ ^ 2) / (θ 1) ^ 2 := by rfl

/-- Block-diagonal `3 × 3` symmetric Fisher metric matrix `g(θ)` on parameter space `Fin 3`. -/
noncomputable def gmrfFisherMatrix (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => gmrfFisher11 Δ R₁ R₂ θ
    | 1, 1 => gmrfFisher22 R₁ R₂ θ
    | 1, 2 => gmrfFisher23 R₁ R₂ θ
    | 2, 1 => gmrfFisher23 R₁ R₂ θ
    | 2, 2 => gmrfFisher33 R₁ R₂ θ
    | _, _ => 0

/-- Definitional unfolding of `gmrfFisherMatrix`. -/
lemma gmrfFisherMatrix_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => gmrfFisher11 Δ R₁ R₂ θ
      | 1, 1 => gmrfFisher22 R₁ R₂ θ
      | 1, 2 => gmrfFisher23 R₁ R₂ θ
      | 2, 1 => gmrfFisher23 R₁ R₂ θ
      | 2, 2 => gmrfFisher33 R₁ R₂ θ
      | _, _ => 0 := by rfl

/-- Entry evaluations of `gmrfFisherMatrix`. -/
@[simp, grind =] lemma gmrfFisherMatrix_00 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ 0 0 = gmrfFisher11 Δ R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherMatrix_01 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ 0 1 = 0 := by rfl
@[simp, grind =] lemma gmrfFisherMatrix_02 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ 0 2 = 0 := by rfl
@[simp, grind =] lemma gmrfFisherMatrix_10 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ 1 0 = 0 := by rfl
@[simp, grind =] lemma gmrfFisherMatrix_11 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ 1 1 = gmrfFisher22 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherMatrix_12 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ 1 2 = gmrfFisher23 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherMatrix_20 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ 2 0 = 0 := by rfl
@[simp, grind =] lemma gmrfFisherMatrix_21 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ 2 1 = gmrfFisher23 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherMatrix_22 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherMatrix Δ R₁ R₂ θ 2 2 = gmrfFisher33 R₁ R₂ θ := by rfl

/-- Symmetry of `gmrfFisherMatrix`. -/
lemma gmrfFisherMatrix_isSymm (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    (gmrfFisherMatrix Δ R₁ R₂ θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Differential entropy `H_G(θ) = (1/2) log(2 π e σ²)` of a univariate Gaussian with variance
`σ² = θ 1`. -/
noncomputable def gaussianEntropy (σ2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * σ2)

/-- Definitional unfolding of `gaussianEntropy`. -/
lemma gaussianEntropy_def (σ2 : ℝ) :
    gaussianEntropy σ2 = (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * σ2) := by rfl

/-- Local conditional GMRF entropy `H_β(θ) = H_G(θ) - (β ‖ρ‖₊ - (β² / 2) ‖Σ_p⁻‖₊) / σ²`. -/
noncomputable def gmrfEntropy (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  gaussianEntropy (θ 1) - (1 / θ 1) * (θ 2 * R₁ - (θ 2) ^ 2 / 2 * R₂)

/-- Definitional unfolding of `gmrfEntropy`. -/
lemma gmrfEntropy_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfEntropy R₁ R₂ θ =
      gaussianEntropy (θ 1) - (1 / θ 1) * (θ 2 * R₁ - (θ 2) ^ 2 / 2 * R₂) := by rfl

end FisherTensorAndEntropy

end Papers.arxiv_2111_03905
