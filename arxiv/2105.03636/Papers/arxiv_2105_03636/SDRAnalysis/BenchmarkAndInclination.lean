module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03636.BeamformingOptimization
public import Papers.arxiv_2105_03636.FairRiFe
public import Papers.arxiv_2105_03636.GaussianPerturbation
public import Papers.arxiv_2105_03636.SDRAnalysis.GaussianRandomization
public import Papers.arxiv_2105_03636.SDRAnalysis.ObjectiveAndEpigraph
public import Papers.arxiv_2105_03636.SystemModel

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair-RiFe SDR Feasibility, Deterministic UAV Inclination, Victim Distribution, and Benchmark
Consistency

This module formalizes under standard Lean axioms the SDR feasibility and suboptimality of
Fair-RiFe and Fair-agnostic matrices, the spatial correlation matrix under deterministic UAV
inclination $\hat{\boldsymbol{\psi}}$, the bivariate Gaussian victim spatial distribution,
interior-angle non-degenerate counterexamples, RIS-relative spherical-coordinate consistency,
and the unified Table I intended-domain joint satisfiability witness for `arXiv:2105.03636v1`.

## Main declarations

- `Papers.arxiv_2105_03636.isSDRFeasible_fairThetaBar`,
  `Papers.arxiv_2105_03636.isSDRFeasible_fairRiFeMatrix`,
  `Papers.arxiv_2105_03636.isSDRFeasible_fairAgnosticMatrix`,
  `Papers.arxiv_2105_03636.sampledWorstObjSDR_fairRiFeMatrix_le_sSup`: SDR feasibility and
  suboptimality bounds for Fair-RiFe and Fair-agnostic closed-form solutions.
- `Papers.arxiv_2105_03636.tildeAMatrixInclined`,
  `Papers.arxiv_2105_03636.tildeAMatrixInclined_def`,
  `Papers.arxiv_2105_03636.tildeAMatrixInclined_zero`,
  `Papers.arxiv_2105_03636.tildeAMatrixInclined_diag`,
  `Papers.arxiv_2105_03636.isHermitian_tildeAMatrixInclined`,
  `Papers.arxiv_2105_03636.posSemidef_tildeAMatrixInclined`,
  `Papers.arxiv_2105_03636.posSemidef_conj_tildeAMatrixInclined`,
  `Papers.arxiv_2105_03636.isSDRFeasible_fairThetaBar_inclined`: spatial correlation matrix
  under deterministic UAV inclination $\hat{\boldsymbol{\psi}}$, unit diagonal, Hermitian and
  positive semidefinite properties, and Fair-RiFe SDR feasibility under deterministic movement.
- `Papers.arxiv_2105_03636.victimGaussianMeasure`,
  `Papers.arxiv_2105_03636.victimGaussianMeasure_def`,
  `Papers.arxiv_2105_03636.instIsProbabilityMeasureVictimGaussianMeasure`,
  `Papers.arxiv_2105_03636.ae_mem_groundPlane_victimGaussianMeasure`,
  `Papers.arxiv_2105_03636.hasLaw_coord0_victimGaussianMeasure`,
  `Papers.arxiv_2105_03636.hasLaw_coord1_victimGaussianMeasure`,
  `Papers.arxiv_2105_03636.integral_sub_victimGaussianMeasure`,
  `Papers.arxiv_2105_03636.integral_norm_sq_sub_victimGaussianMeasure`: bivariate Gaussian
  victim spatial distribution on the horizontal ground plane, coordinate Gaussian marginals, mean
  at target-area center $\boldsymbol{c}_A$, and second moment $2\sigma_w^2$.
- `Papers.arxiv_2105_03636.exists_coeffBy_ne_coeffByPaper_interior`,
  `Papers.arxiv_2105_03636.exists_tildeAMatrixSmallAngleExact_ne_paperLiteral_interior`:
  non-degenerate physical counterexamples with strictly interior propagation angles
  ($0 < \theta_R < \pi/2$, $-\pi/2 < \theta_T < 0$) and positive variances on all axes.
- `Papers.arxiv_2105_03636.tableOneMRT_eq_mrtPrecoder`,
  `Papers.arxiv_2105_03636.exists_sub_sphericalVec_eq`,
  `Papers.arxiv_2105_03636.tableOneQ_eq_sphericalVec`,
  `Papers.arxiv_2105_03636.tableOneTarget_sub_eq_sphericalVec`,
  `Papers.arxiv_2105_03636.tableOneTargetCenter_ne_sphericalVec`,
  `Papers.arxiv_2105_03636.isSDRFeasible_tableOneFairRiFe`,
  `Papers.arxiv_2105_03636.tableOne_sdr_joint_satisfiability`: RIS-relative spherical
  coordinate consistency, Section III `main.tex:207` discrepancy witness, and unified Table I
  intended-domain joint satisfiability.

## Source correspondence

- Section III (``, `main.tex:207`), Section V (``,
  `main.tex:489–547`), Section VI (``, `main.tex:580–615, 728`), and
  Appendix A.1 (``, `main.tex:1024, 1052–1053`).

## Formalization Notes

- Section III (`main.tex:207`): the RIS-to-target displacement $\boldsymbol{w} - \boldsymbol{q}$
  has spherical parameterization `sphericalVec ‖w - q‖ θT φT` (`exists_sub_sphericalVec_eq`,
  `tableOneTarget_sub_eq_sphericalVec`), whereas `main.tex:207` prints
  $\boldsymbol{w} = \|\boldsymbol{w}\|[\cos\theta_T\cos\phi_T, \cos\theta_T\sin\phi_T,
  \sin\theta_T]^{\mathrm{T}}$ using the BS-centered norm $\|\boldsymbol{w}\|$ in place of
  $\|\boldsymbol{w} - \boldsymbol{q}\|$ (`tableOneTargetCenter_ne_sphericalVec`).
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

/-! ### 1. Fair-RiFe SDR feasibility and suboptimality -/

section FairRiFeSDR

/-- The closed-form distance-weighted matrix `fairThetaBar` is SDR-feasible whenever each
conjugate constituent `(A_tilde i).map star` is PSD and each `A_tilde i` has unit diagonal. -/
theorem isSDRFeasible_fairThetaBar {N Nw : ℕ} (q : EuclideanSpace ℝ (Fin 3))
    (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    {A_tilde : Fin Nw → Matrix (Fin N) (Fin N) ℂ}
    (hPSD : ∀ i : Fin Nw, ((A_tilde i).map star).PosSemidef)
    (hdiag : ∀ (i : Fin Nw) (ℓ : Fin N), A_tilde i ℓ ℓ = 1) :
    IsSDRFeasible (fairThetaBar q wSample A_tilde) :=
  (isSDRFeasible_iff _).mpr
    ⟨posSemidef_fairThetaBar q wSample hPSD, fun ℓ ↦ re_diag_fairThetaBar_le_one q wSample hdiag ℓ⟩

/-- The closed-form Fair-RiFe matrix `fairRiFeMatrix` is always SDR-feasible. -/
theorem isSDRFeasible_fairRiFeMatrix {N Nw : ℕ} (lam θR φR : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (θTSample φTSample : Fin Nw → ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    IsSDRFeasible (fairRiFeMatrix lam θR φR q wSample θTSample φTSample σSq cBar) := by
  rw [fairRiFeMatrix_def]
  exact isSDRFeasible_fairThetaBar q wSample
    (fun i ↦ posSemidef_conj_tildeAMatrix lam θR φR (θTSample i) (φTSample i) σSq cBar)
    (fun i ℓ ↦ tildeAMatrix_diag lam θR φR (θTSample i) (φTSample i) σSq cBar ℓ)

/-- The perturbation-agnostic closed-form matrix `fairAgnosticMatrix` is always SDR-feasible. -/
theorem isSDRFeasible_fairAgnosticMatrix {N Nw : ℕ} (lam θR φR : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (θTSample φTSample : Fin Nw → ℝ) (cBar : Fin N → Fin 2 → ℝ) :
    IsSDRFeasible (fairAgnosticMatrix lam θR φR q wSample θTSample φTSample cBar) := by
  rw [fairAgnosticMatrix_def]
  exact isSDRFeasible_fairRiFeMatrix lam θR φR q wSample θTSample φTSample 0 cBar

/-- Suboptimality bound: the sampled worst-case SDR objective attained by `fairRiFeMatrix` is
upper-bounded by the global SDR optimum. -/
theorem sampledWorstObjSDR_fairRiFeMatrix_le_sSup {N Nw : ℕ} (lam θR φR : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (A_bar : Finset (EuclideanSpace ℝ (Fin 3)))
    (hA : A_bar.Nonempty) (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (θTSample φTSample : Fin Nw → ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (A_tilde : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℂ) :
    sampledWorstObjSDR q A_bar hA A_tilde
        (fairRiFeMatrix lam θR φR q wSample θTSample φTSample σSq cBar) ≤
      sSup (sampledWorstObjSDR q A_bar hA A_tilde '' {ΘBar | IsSDRFeasible ΘBar}) :=
  le_csSup (bddAbove_sampledWorstObjSDR q A_bar hA A_tilde)
    ⟨_, isSDRFeasible_fairRiFeMatrix lam θR φR q wSample θTSample φTSample σSq cBar, rfl⟩

end FairRiFeSDR

/-! ### 2. Deterministic UAV inclination correlation matrix and victim spatial distribution -/

section InclinedCorrelationAndVictimLaw

/-- Spatial correlation matrix $\widetilde{\boldsymbol{A}}_{\mathrm{inclined}}(\boldsymbol{q},
\boldsymbol{w}, \hat{\boldsymbol{\psi}})$ under a deterministic expected UAV inclination
$\hat{\boldsymbol{\psi}} = [\hat{\psi}_x, \hat{\psi}_y, \hat{\psi}_z]^{\mathrm{T}}$ superimposed
with zero-mean Gaussian orientation fluctuations $\boldsymbol{r} \sim \mathcal{N}(\mathbf{0},
\boldsymbol{\Sigma})$ (Section V.A, `main.tex:530–547`). -/
def tildeAMatrixInclined {N : ℕ} (lam θR φR θT φT : ℝ) (ψHat : Fin 3 → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i ℓ ↦
    ∫ r, tildeA lam θR φR θT φT (ψHat + r) cBar i *
      star (tildeA lam θR φR θT φT (ψHat + r) cBar ℓ) ∂(perturbationMeasure σSq)

/-- Unfolding identity for `tildeAMatrixInclined`. -/
theorem tildeAMatrixInclined_def {N : ℕ} (lam θR φR θT φT : ℝ) (ψHat : Fin 3 → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar i ℓ =
      ∫ r, tildeA lam θR φR θT φT (ψHat + r) cBar i *
        star (tildeA lam θR φR θT φT (ψHat + r) cBar ℓ) ∂(perturbationMeasure σSq) := by
  rfl

/-- At zero deterministic inclination $\hat{\boldsymbol{\psi}} = \mathbf{0}$,
`tildeAMatrixInclined` reduces to `tildeAMatrix`. -/
@[simp]
theorem tildeAMatrixInclined_zero {N : ℕ} (lam θR φR θT φT : ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    tildeAMatrixInclined lam θR φR θT φT 0 σSq cBar =
      tildeAMatrix lam θR φR θT φT σSq cBar := by
  ext i ℓ
  simp [tildeAMatrixInclined_def, tildeAMatrix_def]

/-- Every diagonal entry of `tildeAMatrixInclined` equals $1$. -/
@[simp]
theorem tildeAMatrixInclined_diag {N : ℕ} (lam θR φR θT φT : ℝ) (ψHat : Fin 3 → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar i i = 1 := by
  rw [tildeAMatrixInclined_def]
  simp_rw [tildeA_mul_star_self]
  simp

/-- `tildeAMatrixInclined` is Hermitian for every deterministic inclination
$\hat{\boldsymbol{\psi}}$. -/
theorem isHermitian_tildeAMatrixInclined {N : ℕ} (lam θR φR θT φT : ℝ) (ψHat : Fin 3 → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    (tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i ℓ ↦ ?_
  rw [tildeAMatrixInclined_def, tildeAMatrixInclined_def, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [← RCLike.star_def, star_mul', star_star, mul_comm]

private lemma integrable_tildeA_inclined_mul_star {N : ℕ} (lam θR φR θT φT : ℝ)
    (ψHat : Fin 3 → ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    Integrable
      (fun r ↦ tildeA lam θR φR θT φT (ψHat + r) cBar i *
        star (tildeA lam θR φR θT φT (ψHat + r) cBar ℓ))
      (perturbationMeasure σSq) := by
  have hcont : Continuous
      (fun r : Fin 3 → ℝ ↦ tildeA lam θR φR θT φT (ψHat + r) cBar i *
        star (tildeA lam θR φR θT φT (ψHat + r) cBar ℓ)) := by
    have hi : Continuous (fun r : Fin 3 → ℝ ↦ tildeA lam θR φR θT φT (ψHat + r) cBar i) :=
      (continuous_tildeA lam θR φR θT φT cBar i).comp (continuous_const.add continuous_id)
    have hℓ : Continuous (fun r : Fin 3 → ℝ ↦ tildeA lam θR φR θT φT (ψHat + r) cBar ℓ) :=
      (continuous_tildeA lam θR φR θT φT cBar ℓ).comp (continuous_const.add continuous_id)
    exact hi.mul hℓ.star
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [norm_mul, norm_star, norm_tildeA, norm_tildeA, mul_one]

/-- `tildeAMatrixInclined` is positive semidefinite for every deterministic inclination
$\hat{\boldsymbol{\psi}}$. -/
theorem posSemidef_tildeAMatrixInclined {N : ℕ} (lam θR φR θT φT : ℝ) (ψHat : Fin 3 → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    (tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar) fun x ↦ ?_
  have hint_pair : ∀ i ℓ : Fin N,
      Integrable (fun r ↦ star (x i) *
        (tildeA lam θR φR θT φT (ψHat + r) cBar i *
          star (tildeA lam θR φR θT φT (ψHat + r) cBar ℓ)) * x ℓ)
        (perturbationMeasure σSq) := fun i ℓ ↦
    ((integrable_tildeA_inclined_mul_star lam θR φR θT φT ψHat σSq cBar i ℓ).const_mul
      (star (x i))).mul_const (x ℓ)
  have hint_row : ∀ i : Fin N,
      Integrable (fun r ↦ ∑ ℓ : Fin N, star (x i) *
        (tildeA lam θR φR θT φT (ψHat + r) cBar i *
          star (tildeA lam θR φR θT φT (ψHat + r) cBar ℓ)) * x ℓ)
        (perturbationMeasure σSq) := fun i ↦
    integrable_finsetSum _ fun ℓ _ ↦ hint_pair i ℓ
  have hqf :
      star x ⬝ᵥ (tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar *ᵥ x) =
        ((∫ r, ‖∑ i : Fin N, star (x i) * tildeA lam θR φR θT φT (ψHat + r) cBar i‖ ^ 2
          ∂(perturbationMeasure σSq) : ℝ) : ℂ) := by
    calc
      star x ⬝ᵥ (tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar *ᵥ x)
        = ∑ i : Fin N, ∑ ℓ : Fin N,
            star (x i) * tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar i ℓ * x ℓ := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ = ∑ i : Fin N, ∑ ℓ : Fin N,
            ∫ r, star (x i) *
              (tildeA lam θR φR θT φT (ψHat + r) cBar i *
                star (tildeA lam θR φR θT φT (ψHat + r) cBar ℓ)) * x ℓ
              ∂(perturbationMeasure σSq) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [tildeAMatrixInclined_def, ← integral_const_mul, ← integral_mul_const]
      _ = ∫ r, (∑ i : Fin N, ∑ ℓ : Fin N,
            star (x i) *
              (tildeA lam θR φR θT φT (ψHat + r) cBar i *
                star (tildeA lam θR φR θT φT (ψHat + r) cBar ℓ)) * x ℓ)
            ∂(perturbationMeasure σSq) := by
          simp_rw [← integral_finsetSum _ fun ℓ _ ↦ hint_pair _ ℓ]
          rw [← integral_finsetSum _ fun i _ ↦ hint_row i]
      _ = ∫ r, ((‖∑ i : Fin N,
            star (x i) * tildeA lam θR φR θT φT (ψHat + r) cBar i‖ ^ 2 : ℝ) : ℂ)
            ∂(perturbationMeasure σSq) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
          dsimp only
          have hnorm :
              ((‖∑ i : Fin N,
                  star (x i) * tildeA lam θR φR θT φT (ψHat + r) cBar i‖ ^ 2 : ℝ) : ℂ) =
                (∑ i : Fin N, star (x i) * tildeA lam θR φR θT φT (ψHat + r) cBar i) *
                  star (∑ ℓ : Fin N,
                    star (x ℓ) * tildeA lam θR φR θT φT (ψHat + r) cBar ℓ) := by
            rw [Complex.ofReal_pow, RCLike.star_def, ← Complex.mul_conj']
          rw [hnorm, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [star_mul', star_star]
          ring
      _ = ((∫ r, ‖∑ i : Fin N,
            star (x i) * tildeA lam θR φR θT φT (ψHat + r) cBar i‖ ^ 2
            ∂(perturbationMeasure σSq) : ℝ) : ℂ) := integral_ofReal
  rw [hqf, Complex.zero_le_real]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Entrywise conjugate of `tildeAMatrixInclined` is positive semidefinite. -/
theorem posSemidef_conj_tildeAMatrixInclined {N : ℕ} (lam θR φR θT φT : ℝ) (ψHat : Fin 3 → ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) :
    ((tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar).map star).PosSemidef := by
  have hmap :
      (tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar).map star =
        (tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar)ᵀ := by
    ext i ℓ
    simpa [Matrix.transpose_apply] using
      (isHermitian_tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar).apply ℓ i
  rw [hmap]
  exact (posSemidef_tildeAMatrixInclined lam θR φR θT φT ψHat σSq cBar).transpose

/-- Under deterministic UAV inclination $\hat{\boldsymbol{\psi}}$, the closed-form Fair-RiFe
combination `fairThetaBar` evaluated on `tildeAMatrixInclined` remains SDR-feasible without
modification (`main.tex:547`). -/
theorem isSDRFeasible_fairThetaBar_inclined {N Nw : ℕ} (lam θR φR : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (wSample : Fin Nw → EuclideanSpace ℝ (Fin 3))
    (θTSample φTSample : Fin Nw → ℝ) (ψHat : Fin 3 → ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) :
    IsSDRFeasible (fairThetaBar q wSample
      (fun i ↦ tildeAMatrixInclined lam θR φR (θTSample i) (φTSample i) ψHat σSq cBar)) :=
  isSDRFeasible_fairThetaBar q wSample
    (fun i ↦ posSemidef_conj_tildeAMatrixInclined lam θR φR (θTSample i) (φTSample i)
      ψHat σSq cBar)
    (fun i ℓ ↦ tildeAMatrixInclined_diag lam θR φR (θTSample i) (φTSample i) ψHat σSq cBar ℓ)

/-- Symmetric independent bivariate Gaussian spatial distribution
$f_{\boldsymbol{w}}(\boldsymbol{w})$ of target victims on the horizontal ground plane centered at
$\boldsymbol{c}_A$ with coordinate variance $\sigma_w^2$
(Section III & Section VI.B, `main.tex:207, 728`). -/
def victimGaussianMeasure (c : EuclideanSpace ℝ (Fin 3)) (σwSq : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin 3)) :=
  (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 σwSq)).map
    (fun xy : Fin 2 → ℝ ↦ c + WithLp.toLp 2 ![xy 0, xy 1, 0])

/-- Unfolding identity for `victimGaussianMeasure`. -/
theorem victimGaussianMeasure_def (c : EuclideanSpace ℝ (Fin 3)) (σwSq : ℝ≥0) :
    victimGaussianMeasure c σwSq =
      (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 σwSq)).map
        (fun xy : Fin 2 → ℝ ↦ c + WithLp.toLp 2 ![xy 0, xy 1, 0]) := by
  rfl

/-- `victimGaussianMeasure c σwSq` is a probability measure on $\mathbb{R}^3$. -/
instance instIsProbabilityMeasureVictimGaussianMeasure (c : EuclideanSpace ℝ (Fin 3))
    (σwSq : ℝ≥0) : IsProbabilityMeasure (victimGaussianMeasure c σwSq) := by
  rw [victimGaussianMeasure_def, Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Continuous (fun xy : Fin 2 → ℝ ↦
      c + WithLp.toLp 2 ![xy 0, xy 1, 0])).aemeasurable]
  infer_instance

/-- Every victim point drawn from `victimGaussianMeasure c σwSq` lies in the horizontal ground
plane $w_z = c_z$ almost surely. -/
theorem ae_mem_groundPlane_victimGaussianMeasure (c : EuclideanSpace ℝ (Fin 3)) (σwSq : ℝ≥0) :
    ∀ᵐ w ∂(victimGaussianMeasure c σwSq), w 2 = c 2 := by
  rw [victimGaussianMeasure_def, ae_map_iff
    (by fun_prop : Continuous (fun xy : Fin 2 → ℝ ↦
      c + WithLp.toLp 2 ![xy 0, xy 1, 0])).aemeasurable
    (measurableSet_eq_fun (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable
      measurable_const)]
  exact Filter.Eventually.of_forall fun xy ↦ by simp

/-- Marginal law of the $x$-coordinate $w_0$ under `victimGaussianMeasure c σwSq` is
$\mathcal{N}(c_0, \sigma_w^2)$. -/
theorem hasLaw_coord0_victimGaussianMeasure (c : EuclideanSpace ℝ (Fin 3)) (σwSq : ℝ≥0) :
    HasLaw (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) (gaussianReal (c 0) σwSq)
      (victimGaussianMeasure c σwSq) := by
  have hm0 : Measurable (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable
  refine ⟨hm0.aemeasurable, ?_⟩
  rw [victimGaussianMeasure_def, Measure.map_map hm0
    (by fun_prop : Continuous (fun xy : Fin 2 → ℝ ↦
      c + WithLp.toLp 2 ![xy 0, xy 1, 0])).measurable]
  have hcomp :
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) ∘
          (fun xy : Fin 2 → ℝ ↦ c + WithLp.toLp 2 ![xy 0, xy 1, 0]) =
        (fun x : ℝ ↦ x + c 0) ∘ (fun xy : Fin 2 → ℝ ↦ xy 0) := by
    ext xy
    simp [add_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable (fun x : ℝ ↦ x + c 0))
    (measurable_pi_apply 0)]
  have hproj :
      (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 σwSq)).map (fun xy : Fin 2 → ℝ ↦ xy 0) =
        gaussianReal 0 σwSq :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 σwSq) 0).map_eq
  rw [hproj, gaussianReal_map_add_const, zero_add]

/-- Marginal law of the $y$-coordinate $w_1$ under `victimGaussianMeasure c σwSq` is
$\mathcal{N}(c_1, \sigma_w^2)$. -/
theorem hasLaw_coord1_victimGaussianMeasure (c : EuclideanSpace ℝ (Fin 3)) (σwSq : ℝ≥0) :
    HasLaw (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) (gaussianReal (c 1) σwSq)
      (victimGaussianMeasure c σwSq) := by
  have hm1 : Measurable (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).measurable
  refine ⟨hm1.aemeasurable, ?_⟩
  rw [victimGaussianMeasure_def, Measure.map_map hm1
    (by fun_prop : Continuous (fun xy : Fin 2 → ℝ ↦
      c + WithLp.toLp 2 ![xy 0, xy 1, 0])).measurable]
  have hcomp :
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) ∘
          (fun xy : Fin 2 → ℝ ↦ c + WithLp.toLp 2 ![xy 0, xy 1, 0]) =
        (fun x : ℝ ↦ x + c 1) ∘ (fun xy : Fin 2 → ℝ ↦ xy 1) := by
    ext xy
    simp [add_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable (fun x : ℝ ↦ x + c 1))
    (measurable_pi_apply 1)]
  have hproj :
      (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 σwSq)).map (fun xy : Fin 2 → ℝ ↦ xy 1) =
        gaussianReal 0 σwSq :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 σwSq) 1).map_eq
  rw [hproj, gaussianReal_map_add_const, zero_add]

/-- Expected displacement $\mathbb{E}[\boldsymbol{w} - \boldsymbol{c}] = \mathbf{0}$ under
`victimGaussianMeasure c σwSq`. -/
theorem integral_sub_victimGaussianMeasure (c : EuclideanSpace ℝ (Fin 3)) (σwSq : ℝ≥0) :
    ∫ w, (w - c) ∂(victimGaussianMeasure c σwSq) = 0 := by
  rw [victimGaussianMeasure_def, integral_map
    (by fun_prop : Continuous (fun xy : Fin 2 → ℝ ↦
      c + WithLp.toLp 2 ![xy 0, xy 1, 0])).aemeasurable
    (by fun_prop : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w - c)).aestronglyMeasurable]
  have hsub :
      (fun xy : Fin 2 → ℝ ↦ c + WithLp.toLp 2 ![xy 0, xy 1, 0] - c) =
        fun xy : Fin 2 → ℝ ↦
          xy 0 • (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
          xy 1 • (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    ext xy i
    fin_cases i <;> simp
  simp_rw [hsub]
  have hidInt : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 σwSq) :=
    (memLp_id_gaussianReal (μ := 0) (v := σwSq) 1).integrable le_rfl
  have hint0 :
      Integrable (fun xy : Fin 2 → ℝ ↦ xy 0) (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 σwSq) :=
    MeasureTheory.integrable_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 σwSq) hidInt
  have hint1 :
      Integrable (fun xy : Fin 2 → ℝ ↦ xy 1) (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 σwSq) :=
    MeasureTheory.integrable_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 σwSq) hidInt
  rw [integral_add (hint0.smul_const _) (hint1.smul_const _), integral_smul_const,
    integral_smul_const,
    MeasureTheory.integral_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 σwSq)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) (gaussianReal 0 σwSq)),
    MeasureTheory.integral_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 σwSq)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) (gaussianReal 0 σwSq)),
    integral_id_gaussianReal, zero_smul, zero_smul, add_zero]

/-- Expected squared displacement $\mathbb{E}[\|\boldsymbol{w} - \boldsymbol{c}\|^2] = 2\sigma_w^2$
under the symmetric bivariate Gaussian spatial distribution `victimGaussianMeasure c σwSq`. -/
theorem integral_norm_sq_sub_victimGaussianMeasure (c : EuclideanSpace ℝ (Fin 3)) (σwSq : ℝ≥0) :
    ∫ w, ‖w - c‖ ^ 2 ∂(victimGaussianMeasure c σwSq) = 2 * (σwSq : ℝ) := by
  rw [victimGaussianMeasure_def, integral_map
    (by fun_prop : Continuous (fun xy : Fin 2 → ℝ ↦
      c + WithLp.toLp 2 ![xy 0, xy 1, 0])).aemeasurable
    (by fun_prop : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦
      ‖w - c‖ ^ 2)).aestronglyMeasurable]
  have hnorm : ∀ xy : Fin 2 → ℝ,
      ‖(c + WithLp.toLp 2 ![xy 0, xy 1, 0]) - c‖ ^ 2 = xy 0 ^ 2 + xy 1 ^ 2 := fun xy ↦ by
    rw [add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp
  simp_rw [hnorm]
  have hint : ∀ k : Fin 2,
      Integrable (fun xy : Fin 2 → ℝ ↦ xy k ^ 2)
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 σwSq) := fun k ↦
    MeasureTheory.integrable_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 σwSq)
      (by simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_id_gaussianReal (μ := 0) (v := σwSq) 2).integrable_norm_pow (by norm_num))
  have heval : ∀ k : Fin 2,
      ∫ xy : Fin 2 → ℝ, xy k ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 σwSq) =
        (σwSq : ℝ) := fun k ↦ by
    rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 σwSq)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 σwSq))]
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := σwSq)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
    change (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 σwSq) -
      (∫ x : ℝ, x ∂gaussianReal 0 σwSq) ^ 2 = (σwSq : ℝ) at hv
    rw [integral_id_gaussianReal] at hv
    simpa using hv
  rw [integral_add (hint 0) (hint 1), heval 0, heval 1]
  ring

end InclinedCorrelationAndVictimLaw

/-! ### 3. Strictly interior-angle Appendix A.1 counterexamples -/

section InteriorCounterexamples

/-- Strictly interior-angle physical counterexample ($0 < \theta_R < \pi/2$,
$-\pi/2 < \theta_T < 0$, $\lambda > 0$, $x_0 \neq x_1$) showing that the printed Appendix A.1
pitch coefficient `coeffByPaper` (`(2π/λ) η₂ Δx`) differs from `coeffBy` (`(2π/λ) η₃ Δx`). -/
theorem exists_coeffBy_ne_coeffByPaper_interior :
    ∃ (lam θR φR θT φT : ℝ) (cBar : Fin 2 → Fin 2 → ℝ),
      0 < lam ∧ 0 < θR ∧ θR < Real.pi / 2 ∧ -(Real.pi / 2) < θT ∧ θT < 0 ∧
      cBar 0 0 ≠ cBar 1 0 ∧
      coeffBy lam θR θT cBar 0 1 ≠ coeffByPaper lam θR φR θT φT cBar 0 1 := by
  let cBar : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
  refine ⟨2 * Real.pi, Real.pi / 4, 0, -(Real.pi / 4), 0, cBar,
    by positivity, by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by simp [cBar], ?_⟩
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hby : coeffBy (2 * Real.pi) (Real.pi / 4) (-(Real.pi / 4)) cBar 0 1 = -√2 := by
    rw [coeffBy_def, deltaX_def, eta3_def, div_self hpi, Real.sin_neg, Real.sin_pi_div_four]
    simp [cBar]
    ring
  have hbyPaper : coeffByPaper (2 * Real.pi) (Real.pi / 4) 0 (-(Real.pi / 4)) 0 cBar 0 1 = 0 := by
    rw [coeffByPaper_def, deltaX_def]
    simp [eta2_def, Real.sin_zero, cBar]
  rw [hby, hbyPaper]
  exact neg_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'

/-- Strictly interior-angle physical counterexample ($0 < \theta_R < \pi/2$,
$-\pi/2 < \theta_T < 0$, $\lambda > 0$, strictly positive variances on all three axes) showing that
the literal printed Appendix A.1 formula `tildeAMatrixPaperLiteral` differs from
`tildeAMatrixSmallAngleExact`. -/
theorem exists_tildeAMatrixSmallAngleExact_ne_paperLiteral_interior :
    ∃ (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin 2 → Fin 2 → ℝ),
      0 < lam ∧ 0 < θR ∧ θR < Real.pi / 2 ∧ -(Real.pi / 2) < θT ∧ θT < 0 ∧
      (∀ k, 0 < σSq k) ∧
      tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar 0 1 ≠
        tildeAMatrixPaperLiteral lam θR φR θT φT σSq cBar 0 1 := by
  let cBar : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
  refine ⟨2 * Real.pi, Real.pi / 4, Real.pi, -(Real.pi / 4), 0, ![1, 1, 1], cBar,
    by positivity, by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], fun k ↦ by fin_cases k <;> simp, ?_⟩
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have heta1 : eta1 (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 = √2 := by
    rw [eta1_def, Real.cos_neg, Real.cos_pi_div_four, Real.cos_zero, Real.cos_pi]
    ring
  have heta2 : eta2 (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 = 0 := by
    rw [eta2_def, Real.sin_zero, Real.sin_pi]
    ring
  have heta3 : eta3 (Real.pi / 4) (-(Real.pi / 4)) = -√2 := by
    rw [eta3_def, Real.sin_neg, Real.sin_pi_div_four]
    ring
  have hax : coeffAx (2 * Real.pi) (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 cBar 0 1 = 0 := by
    rw [coeffAx_def, deltaY_def]
    simp [cBar]
  have hay : coeffAy (2 * Real.pi) (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 cBar 0 1 = √2 := by
    rw [coeffAy_def, deltaX_def, div_self hpi, heta1]
    simp [cBar]
  have haz : coeffAz (2 * Real.pi) (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 cBar 0 1 = √2 := by
    rw [coeffAz_def, deltaX_def, deltaY_def, div_self hpi, heta1, heta2]
    simp [cBar]
  have hbx : coeffBx (2 * Real.pi) (Real.pi / 4) (-(Real.pi / 4)) cBar 0 1 = 0 := by
    rw [coeffBx_def, deltaY_def]
    simp [cBar]
  have hby : coeffBy (2 * Real.pi) (Real.pi / 4) (-(Real.pi / 4)) cBar 0 1 = -√2 := by
    rw [coeffBy_def, deltaX_def, div_self hpi, heta3]
    simp [cBar]
  have hbyPaper : coeffByPaper (2 * Real.pi) (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 cBar 0 1 =
      0 := by
    rw [coeffByPaper_def, deltaX_def, div_self hpi, heta2]
    simp [cBar]
  have hbz : coeffBz (2 * Real.pi) (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 cBar 0 1 = 0 := by
    rw [coeffBz_def, deltaX_def, deltaY_def, div_self hpi, heta1, heta2]
    simp [cBar]
  have hsq : ∀ w : ℂ, w ≠ 0 → (w ^ (1 / 2 : ℂ))⁻¹ * (w ^ (1 / 2 : ℂ))⁻¹ = w⁻¹ := fun w hw ↦ by
    rw [← mul_inv, ← Complex.cpow_add _ _ hw]; norm_num
  let w1 : ℂ := 1 + Complex.I * (√2 : ℂ)
  let w2 : ℂ := 1 + Complex.I * ((√2 : ℂ) ^ 2)
  have hw1 : w1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [w1] at hre
  have hw2 : w2 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    have h2 : ((√2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    simp [w2, h2] at hre
  intro heq
  rw [tildeAMatrixSmallAngleExact_apply, tildeAMatrixPaperLiteral_apply,
    hax, hay, haz, hbx, hby, hbyPaper, hbz] at heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, NNReal.coe_one,
    gaussianQuadraticFactor_def] at heq
  push_cast at heq
  simp only [mul_zero, add_zero, Complex.one_cpow, inv_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, Complex.exp_zero, mul_one,
    neg_sq] at heq
  change Complex.exp (Complex.I * (√2 : ℂ)) *
      ((w1 ^ (1 / 2 : ℂ))⁻¹ * Complex.exp (-((√2 : ℂ) ^ 2) / (2 * w1))) *
      (w1 ^ (1 / 2 : ℂ))⁻¹ =
    Complex.exp (Complex.I * (√2 : ℂ)) * (w2 ^ (1 / 2 : ℂ))⁻¹ * (w2 ^ (1 / 2 : ℂ))⁻¹ at heq
  rw [mul_assoc (Complex.exp _) ((w1 ^ (1 / 2 : ℂ))⁻¹ * _),
    mul_comm ((w1 ^ (1 / 2 : ℂ))⁻¹) (Complex.exp _), mul_assoc (Complex.exp _),
    hsq w1 hw1, mul_assoc (Complex.exp _), hsq w2 hw2] at heq
  have hcancel := mul_left_cancel₀ (Complex.exp_ne_zero _) heq
  have hnorm := congrArg norm hcancel
  rw [norm_mul, norm_inv, norm_inv] at hnorm
  let u : ℂ := -((√2 : ℂ) ^ 2) / (2 * w1)
  have hu_eq : u = ((-1 / 3 : ℝ) : ℂ) + ((√2 / 3 : ℝ) : ℂ) * Complex.I := by
    have h2 : ((√2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    dsimp [u, w1]
    rw [div_eq_iff (mul_ne_zero two_ne_zero hw1), h2]
    dsimp [w1]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    have h2' : (√2 : ℂ) ^ 2 = (2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [h2']
    ring
  have hu_re : u.re = -1 / 3 := by
    rw [hu_eq]
    simp [Complex.add_re, Complex.mul_re]
  have hexp_lt : Real.exp u.re < 3 / 4 := by
    have h13 : (4 / 3 : ℝ) < Real.exp (1 / 3 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 3 : ℝ) ≠ 0)]
    rw [hu_re, show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.exp_neg]
    exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr h13 |>.trans_eq (by norm_num)
  have hw1_norm : ‖w1‖ = √3 := by
    have hw1_eq : w1 = ((1 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ) * Complex.I := by
      dsimp [w1]; ring
    rw [hw1_eq, Complex.norm_add_mul_I, one_pow, Real.sq_sqrt zero_le_two,
      show (1 : ℝ) + 2 = 3 by norm_num]
  have hw2_norm : ‖w2‖ = √5 := by
    have hw2_eq : w2 = ((1 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I := by
      have h2 : ((√2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
      dsimp [w2]
      rw [h2]
      ring
    rw [hw2_eq, Complex.norm_add_mul_I, show (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 5 by norm_num]
  have hnorm_lhs : ‖Complex.exp u‖ * ‖w1‖⁻¹ = Real.exp u.re / √3 := by
    rw [Complex.norm_exp, hw1_norm, div_eq_mul_inv]
  have hnorm_rhs : ‖w2‖⁻¹ = 1 / √5 := by
    rw [hw2_norm, one_div]
  change ‖Complex.exp u‖ * ‖w1‖⁻¹ = ‖w2‖⁻¹ at hnorm
  rw [hnorm_lhs, hnorm_rhs] at hnorm
  have h3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h5_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hhigh : Real.exp u.re / √3 < (3 / 4 : ℝ) / √3 :=
    div_lt_div_of_pos_right hexp_lt h3_pos
  have hcmp : (3 / 4 : ℝ) / √3 < 1 / √5 := by
    rw [div_lt_div_iff₀ h3_pos h5_pos, one_mul, div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]
    have hsq_lt : (3 : ℝ) * √5 < 4 * √3 := by
      have h1 : (3 : ℝ) * √5 = √(3 ^ 2 * 5) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have h2 : (4 : ℝ) * √3 = √(4 ^ 2 * 3) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      rw [h1, h2]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
  linarith

end InteriorCounterexamples

/-! ### 4. RIS-relative spherical consistency and unified Table I satisfiability -/

section TableOneSDRConsistency

/-- The benchmark precoder `tableOneMRT` coincides with `mrtPrecoder tableOnePower tableOneABS`. -/
theorem tableOneMRT_eq_mrtPrecoder :
    tableOneMRT = mrtPrecoder tableOnePower tableOneABS := by
  ext m
  rw [tableOneMRT_def, mrtPrecoder_apply]

/-- Exact RIS-relative spherical representation: for every UAV-RIS center `q` and ground
point `w`, the relative displacement `w - q` admits elevation `θT ∈ [-π / 2, π / 2]` and azimuth
`φT` such that `w - q = sphericalVec ‖w - q‖ θT φT`. -/
theorem exists_sub_sphericalVec_eq (q w : EuclideanSpace ℝ (Fin 3)) :
    ∃ θT φT : ℝ, θT ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧
      w - q = sphericalVec ‖w - q‖ θT φT :=
  exists_sphericalVec_eq (w - q)

/-- Exact spherical-coordinate reconstruction of `tableOneQ` from `tableOneThetaR` and
`tableOnePhiR`. -/
theorem tableOneQ_eq_sphericalVec :
    tableOneQ = sphericalVec ‖tableOneQ‖ tableOneThetaR tableOnePhiR := by
  rw [tableOneThetaR_def, tableOnePhiR_def]
  exact sphericalVec_arcsin_arg_eq tableOneQ_ne_zero

/-- Exact spherical-coordinate reconstruction of `w - tableOneQ` from `tableOneThetaT w` and
`tableOnePhiT w` for every ground point `w ∈ tableOneTargetArea`. -/
theorem tableOneTarget_sub_eq_sphericalVec {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ tableOneTargetArea) :
    w - tableOneQ = sphericalVec ‖w - tableOneQ‖ (tableOneThetaT w) (tableOnePhiT w) := by
  rw [tableOneThetaT_def, tableOnePhiT_def]
  exact sphericalVec_arcsin_arg_eq (sub_ne_zero.mpr (tableOneQ_ne_of_mem_targetArea hw).symm)

/-- Section III (`main.tex:207`) counterexample: the target-area center `tableOneTargetCenter`
does not equal the origin-centered spherical vector `sphericalVec ‖tableOneTargetCenter‖
(tableOneThetaT tableOneTargetCenter) (tableOnePhiT tableOneTargetCenter)`; rather,
`tableOneTargetCenter - tableOneQ = sphericalVec ‖tableOneTargetCenter - tableOneQ‖ ...`. -/
theorem tableOneTargetCenter_ne_sphericalVec :
    tableOneTargetCenter ≠
      sphericalVec ‖tableOneTargetCenter‖ (tableOneThetaT tableOneTargetCenter)
        (tableOnePhiT tableOneTargetCenter) := by
  intro heq
  have hsub := tableOneTarget_sub_eq_sphericalVec (tableOneWSample_mem_targetArea 0)
  have hsub2 : (tableOneTargetCenter - tableOneQ) 2 =
      ‖tableOneTargetCenter - tableOneQ‖ * Real.sin (tableOneThetaT tableOneTargetCenter) := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hsub
    rw [tableOneWSample_def, Matrix.cons_val_zero, sphericalVec_apply_two] at h2
    exact h2
  have heq2 : tableOneTargetCenter 2 =
      ‖tableOneTargetCenter‖ * Real.sin (tableOneThetaT tableOneTargetCenter) := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    rw [sphericalVec_apply_two] at h2
    exact h2
  have hcross :
      tableOneTargetCenter 2 * ‖tableOneTargetCenter - tableOneQ‖ =
        (tableOneTargetCenter - tableOneQ) 2 * ‖tableOneTargetCenter‖ := by
    calc
      tableOneTargetCenter 2 * ‖tableOneTargetCenter - tableOneQ‖
        = (‖tableOneTargetCenter‖ * Real.sin (tableOneThetaT tableOneTargetCenter)) *
            ‖tableOneTargetCenter - tableOneQ‖ := by rw [heq2]
      _ = (‖tableOneTargetCenter - tableOneQ‖ * Real.sin (tableOneThetaT tableOneTargetCenter)) *
            ‖tableOneTargetCenter‖ := by ring
      _ = (tableOneTargetCenter - tableOneQ) 2 * ‖tableOneTargetCenter‖ := by rw [hsub2]
  have hc2 : tableOneTargetCenter 2 = -10 := by
    rw [tableOneTargetCenter_def, tableOneTargetCenterAbs_def, tableOneBS_def]
    norm_num
  have hq2 : tableOneQ 2 = 40 := by
    rw [tableOneQ_def, tableOneDroneAbs_def, tableOneBS_def, tableOneAltitude_def]
    norm_num
  have hsub_z : (tableOneTargetCenter - tableOneQ) 2 = -50 := by
    change tableOneTargetCenter 2 - tableOneQ 2 = -50
    linarith
  have hnorm_rel : ‖tableOneTargetCenter - tableOneQ‖ = 5 * ‖tableOneTargetCenter‖ := by
    rw [hc2, hsub_z] at hcross
    linarith
  have hnorm_sq_rel :
      ‖tableOneTargetCenter - tableOneQ‖ ^ 2 = 25 * ‖tableOneTargetCenter‖ ^ 2 := by
    rw [hnorm_rel]; ring
  have hnorm_c : ‖tableOneTargetCenter‖ ^ 2 = 3000 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      tableOneTargetCenter_def, tableOneTargetCenterAbs_def, tableOneBS_def]
    norm_num
  have hnorm_sub : ‖tableOneTargetCenter - tableOneQ‖ ^ 2 = 3150 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      tableOneTargetCenter_def, tableOneTargetCenterAbs_def, tableOneQ_def,
      tableOneDroneAbs_def, tableOneBS_def, tableOneAltitude_def]
    norm_num
  linarith

/-- The concrete benchmark Fair-RiFe matrix `tableOneFairRiFe` is SDR-feasible. -/
theorem isSDRFeasible_tableOneFairRiFe : IsSDRFeasible tableOneFairRiFe := by
  rw [tableOneFairRiFe_def]
  exact isSDRFeasible_fairRiFeMatrix _ _ _ _ _ _ _ _ _

/-- Unified non-degenerate intended-domain witness verifying spherical-coordinate consistency,
MRT precoder optimality and feasibility, Fair-RiFe SDR feasibility, nonnegativity and SDR
suboptimality of the sampled worst-case objective, `CFC.sqrt` identification, Gaussian
randomization law transport, and exact expected quadratic objective recovery on
`tableOneFairRiFe`. -/
theorem tableOne_sdr_joint_satisfiability :
    tableOneQ = sphericalVec ‖tableOneQ‖ tableOneThetaR tableOnePhiR ∧
    (∀ w ∈ tableOneTargetArea,
      w - tableOneQ = sphericalVec ‖w - tableOneQ‖ (tableOneThetaT w) (tableOnePhiT w)) ∧
    tableOneMRT = mrtPrecoder tableOnePower tableOneABS ∧
    IsFeasiblePrecoder tableOnePower tableOneMRT ∧
    IsSDRFeasible tableOneFairRiFe ∧
    0 ≤ sampledWorstObjSDR tableOneQ (Finset.univ.image tableOneWSample)
        (Finset.image_nonempty.mpr Finset.univ_nonempty)
        (fun w ↦ tildeAMatrix tableOneLam tableOneThetaR tableOnePhiR
          (tableOneThetaT w) (tableOnePhiT w) tableOneSigmaSq tableOneCBar)
        tableOneFairRiFe ∧
    sampledWorstObjSDR tableOneQ (Finset.univ.image tableOneWSample)
        (Finset.image_nonempty.mpr Finset.univ_nonempty)
        (fun w ↦ tildeAMatrix tableOneLam tableOneThetaR tableOnePhiR
          (tableOneThetaT w) (tableOnePhiT w) tableOneSigmaSq tableOneCBar)
        tableOneFairRiFe ≤
      sSup (sampledWorstObjSDR tableOneQ (Finset.univ.image tableOneWSample)
          (Finset.image_nonempty.mpr Finset.univ_nonempty)
          (fun w ↦ tildeAMatrix tableOneLam tableOneThetaR tableOnePhiR
            (tableOneThetaT w) (tableOnePhiT w) tableOneSigmaSq tableOneCBar) ''
        {ΘBar | IsSDRFeasible ΘBar}) ∧
    posSemidefSqrt ((isSDRFeasible_iff _).mp isSDRFeasible_tableOneFairRiFe).1 =
      CFC.sqrt tableOneFairRiFe ∧
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin tableOneN → ℂ) 1).map
        (fun ξ ↦ CFC.sqrt tableOneFairRiFe *ᵥ ξ) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin tableOneN → ℂ) tableOneFairRiFe ∧
    (∀ w : EuclideanSpace ℝ (Fin 3),
      ∫ ξ, risObjectiveVec tableOneQ w
          (tildeAMatrix tableOneLam tableOneThetaR tableOnePhiR
            (tableOneThetaT w) (tableOnePhiT w) tableOneSigmaSq tableOneCBar)
          (CFC.sqrt tableOneFairRiFe *ᵥ ξ)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin tableOneN → ℂ) 1) =
        risObjectiveMat tableOneQ w
          (tildeAMatrix tableOneLam tableOneThetaR tableOnePhiR
            (tableOneThetaT w) (tableOnePhiT w) tableOneSigmaSq tableOneCBar)
          tableOneFairRiFe) := by
  have hFeasMRT : IsFeasiblePrecoder tableOnePower tableOneMRT := by
    rw [isFeasiblePrecoder_iff, sum_norm_tableOneMRT_sq]
  have hPSD : tableOneFairRiFe.PosSemidef :=
    ((isSDRFeasible_iff _).mp isSDRFeasible_tableOneFairRiFe).1
  refine ⟨tableOneQ_eq_sphericalVec, fun _ hw ↦ tableOneTarget_sub_eq_sphericalVec hw,
    tableOneMRT_eq_mrtPrecoder, hFeasMRT, isSDRFeasible_tableOneFairRiFe, ?_, ?_, ?_, ?_, ?_⟩
  · exact sampledWorstObjSDR_nonneg tableOneQ (Finset.univ.image tableOneWSample)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
      (fun w _ ↦ posSemidef_tildeAMatrix tableOneLam tableOneThetaR tableOnePhiR
        (tableOneThetaT w) (tableOnePhiT w) tableOneSigmaSq tableOneCBar) hPSD
  · rw [tableOneFairRiFe_def]
    exact sampledWorstObjSDR_fairRiFeMatrix_le_sSup tableOneLam tableOneThetaR tableOnePhiR
      tableOneQ (Finset.univ.image tableOneWSample)
      (Finset.image_nonempty.mpr Finset.univ_nonempty) tableOneWSample
      (fun i ↦ tableOneThetaT (tableOneWSample i))
      (fun i ↦ tableOnePhiT (tableOneWSample i)) tableOneSigmaSq tableOneCBar
      (fun w ↦ tildeAMatrix tableOneLam tableOneThetaR tableOnePhiR
        (tableOneThetaT w) (tableOnePhiT w) tableOneSigmaSq tableOneCBar)
  · exact posSemidefSqrt_eq_cfc_sqrt hPSD
  · exact map_cfcSqrt_properComplexGaussianMeasure hPSD
  · exact fun w ↦ integral_risObjectiveVec_gaussianRand_eq_risObjectiveMat tableOneQ w _ hPSD

end TableOneSDRConsistency

end

end Papers.arxiv_2105_03636

end
