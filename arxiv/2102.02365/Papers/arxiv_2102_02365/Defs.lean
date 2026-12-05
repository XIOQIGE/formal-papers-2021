module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kiessling, Emanuel Ström, Raúl
   Tempone, "Wind Field Reconstruction with Adaptive Random Fourier Features", arXiv:2102.02365,
   https://arxiv.org/abs/2102.02365, DOI: https://doi.org/10.1098/rspa.2021.0236. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Basic.Real.Basic

/-!
# Core Definitions for Adaptive Random Fourier Feature Wind Field Reconstruction

This module defines the canonical carriers, quality-of-fit estimators, Fourier feature expansions,
spectral Sobolev and divergence penalties, and regularized empirical loss objectives for horizontal
wind field reconstruction over $\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2102_02365.realToComplexVec`: canonical isometric embedding of
  `EuclideanSpace ℝ (Fin 2)` into `EuclideanSpace ℂ (Fin 2)`.
* `Papers.arxiv_2102_02365.qualityOfFit`, `Papers.arxiv_2102_02365.condQualityOfFit`,
  `Papers.arxiv_2102_02365.crossValEstimate`, `Papers.arxiv_2102_02365.unexplainedVariance`,
  `Papers.arxiv_2102_02365.coeffDetermination`, `Papers.arxiv_2102_02365.qualityDiff`:
  population, conditional, and cross-validation quality-of-fit measures (Monte Carlo sample mean
  and variance reuse `ProbabilityTheory.sampleMean` and `ProbabilityTheory.sampleVariance` in
  `EmpiricalLossSystem.lean`).
* `Papers.arxiv_2102_02365.fourierFeatureEval`,
  `Papers.arxiv_2102_02365.fourierSobolevNormSq`,
  `Papers.arxiv_2102_02365.fourierDivNormSq`,
  `Papers.arxiv_2102_02365.fourierLoss`,
  `Papers.arxiv_2102_02365.empiricalLoss`,
  `Papers.arxiv_2102_02365.IsEmpiricalLossMinimizer`,
  `Papers.arxiv_2102_02365.fourierSquareGrid`:
  Fourier feature expansion, weighted $S(2,2)$ Sobolev penalty, divergence penalty, empirical loss,
  and square frequency lattice.

## Source correspondence

* Section `\label{sec: Problem formulation}`, Subsection `\label{sec: Quality of fit}`
  (`main.tex`, lines 79–110): `qualityOfFit`,
  `condQualityOfFit`, `crossValEstimate`, `unexplainedVariance`, `coeffDetermination`,
  `qualityDiff`.
* Section `\label{sec: Models}`, Subsubsection `\label{sec: Fourier series}`
  (`main.tex`, lines 115–151): `fourierFeatureEval`,
  `fourierSobolevNormSq`, `fourierDivNormSq`, `fourierLoss`, `empiricalLoss`,
  `IsEmpiricalLossMinimizer`, `fourierSquareGrid`.

## Formalization Notes

None in the definitions recorded here (note line 118 indexes $k = 1, \dots, N$ instead of
$k = 1, \dots, K$; formalized with the intended index bound $K$).
-/

public section

namespace Papers.arxiv_2102_02365

open MeasureTheory
open scoped InnerProductSpace BigOperators

section VectorEmbeddings

/-- Canonical embedding of a real 2D velocity vector into `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def realToComplexVec (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ (u i : ℂ))

/-- Definitional unfolding of `realToComplexVec`. -/
lemma realToComplexVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    realToComplexVec u = WithLp.toLp 2 (fun i ↦ (u i : ℂ)) := by rfl

/-- Coordinatewise evaluation of `realToComplexVec`. -/
@[simp, grind =]
lemma realToComplexVec_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    realToComplexVec u i = (u i : ℂ) := by rfl

/-- The embedding `realToComplexVec` vanishes at `0`. -/
@[simp]
lemma realToComplexVec_zero : realToComplexVec 0 = 0 := by
  ext i
  simp

/-- The embedding `realToComplexVec` preserves the squared Euclidean norm. -/
lemma norm_sq_realToComplexVec (u : EuclideanSpace ℝ (Fin 2)) :
    ‖realToComplexVec u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, realToComplexVec_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- The embedding `realToComplexVec` is isometric. -/
@[simp]
lemma norm_realToComplexVec (u : EuclideanSpace ℝ (Fin 2)) :
    ‖realToComplexVec u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_realToComplexVec]

end VectorEmbeddings

section QualityOfFit

variable {T : Type*} [MeasurableSpace T]

/-- Expected squared error quality of fit $\mathcal{Q}(f) =
\int_T \int_\Omega \|f_{\mathcal{D}_t}(x) - u(x, t)\|^2 \rho(dx, dt)$
of a time-indexed family of spatial predictors `fD` against a wind field `u`. -/
noncomputable def qualityOfFit (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 2) × T, ‖fD p.2 p.1 - u p.1 p.2‖ ^ 2 ∂ρ

/-- Definitional unfolding of `qualityOfFit`. -/
lemma qualityOfFit_def (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) :
    qualityOfFit ρ fD u =
      ∫ p : EuclideanSpace ℝ (Fin 2) × T, ‖fD p.2 p.1 - u p.1 p.2‖ ^ 2 ∂ρ := by rfl

/-- `qualityOfFit` is nonnegative. -/
lemma qualityOfFit_nonneg (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ qualityOfFit ρ fD u := by
  rw [qualityOfFit_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Conditional spatial quality of fit $\mathcal{Q}_t(f) =
\int_\Omega \|f_{\mathcal{D}_t}(x) - u_t(x)\|^2 \rho_x(dx)$ at a fixed time. -/
noncomputable def condQualityOfFit (ρx : Measure (EuclideanSpace ℝ (Fin 2)))
    (fDt ut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x, ‖fDt x - ut x‖ ^ 2 ∂ρx

/-- Definitional unfolding of `condQualityOfFit`. -/
lemma condQualityOfFit_def (ρx : Measure (EuclideanSpace ℝ (Fin 2)))
    (fDt ut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    condQualityOfFit ρx fDt ut = ∫ x, ‖fDt x - ut x‖ ^ 2 ∂ρx := by rfl

/-- `condQualityOfFit` is nonnegative. -/
lemma condQualityOfFit_nonneg (ρx : Measure (EuclideanSpace ℝ (Fin 2)))
    (fDt ut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ condQualityOfFit ρx fDt ut := by
  rw [condQualityOfFit_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Spatial $M$-fold cross-validation estimate $\widetilde{\mathcal{Q}}_k(f)$ on $N$ stations
partitioned via `fold : Fin N → Fin M`, where `fFold m` is trained on the complement of fold `m`
(totalized to `0` when `N = 0`). -/
noncomputable def crossValEstimate {N M : ℕ}
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (fold : Fin N → Fin M)
    (fFold : Fin M → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ m : Fin M, ∑ n : Fin N,
    if fold n = m then ‖fFold m (x n) - u n‖ ^ 2 else 0

/-- Definitional unfolding of `crossValEstimate`. -/
lemma crossValEstimate_def {N M : ℕ}
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (fold : Fin N → Fin M)
    (fFold : Fin M → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    crossValEstimate x u fold fFold =
      (N : ℝ)⁻¹ * ∑ m : Fin M, ∑ n : Fin N,
        if fold n = m then ‖fFold m (x n) - u n‖ ^ 2 else 0 := by rfl

/-- Summing over the disjoint folds collapses `crossValEstimate` to the pointwise out-of-fold
average over all `N` stations. -/
theorem crossValEstimate_eq_avg {N M : ℕ}
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (fold : Fin N → Fin M)
    (fFold : Fin M → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    crossValEstimate x u fold fFold =
      (N : ℝ)⁻¹ * ∑ n : Fin N, ‖fFold (fold n) (x n) - u n‖ ^ 2 := by
  rw [crossValEstimate_def, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single (fold n)]
  · simp
  · intro m _ hm
    exact ite_eq_right_iff.mpr fun h' ↦ False.elim (hm h'.symm)
  · intro h
    exact (h (Finset.mem_univ (fold n))).elim

/-- `crossValEstimate` is nonnegative. -/
lemma crossValEstimate_nonneg {N M : ℕ}
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (fold : Fin N → Fin M)
    (fFold : Fin M → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ crossValEstimate x u fold fFold := by
  rw [crossValEstimate_eq_avg]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Fraction of unexplained variance $\mathcal{E}(f) = \mathcal{Q}(f) / \mathcal{Q}(0)$,
normalized by the expected squared wind speed $\mathcal{Q}(0)$. -/
noncomputable def unexplainedVariance (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  qualityOfFit ρ fD u / qualityOfFit ρ (fun _ _ ↦ 0) u

/-- Definitional unfolding of `unexplainedVariance`. -/
lemma unexplainedVariance_def (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) :
    unexplainedVariance ρ fD u =
      qualityOfFit ρ fD u / qualityOfFit ρ (fun _ _ ↦ 0) u := by rfl

/-- Coefficient of determination $\mathcal{R}^2 = 1 - \mathcal{E}(f)$. -/
noncomputable def coeffDetermination (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - unexplainedVariance ρ fD u

/-- Definitional unfolding of `coeffDetermination`. -/
lemma coeffDetermination_def (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) :
    coeffDetermination ρ fD u = 1 - unexplainedVariance ρ fD u := by rfl

/-- Difference in quality of fit $\Delta \mathcal{Q}(f, g) = \mathcal{Q}(f) - \mathcal{Q}(g)$. -/
noncomputable def qualityDiff (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD gD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  qualityOfFit ρ fD u - qualityOfFit ρ gD u

/-- Definitional unfolding of `qualityDiff`. -/
lemma qualityDiff_def (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD gD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) :
    qualityDiff ρ fD gD u = qualityOfFit ρ fD u - qualityOfFit ρ gD u := by rfl

end QualityOfFit

section FourierModels

/-- Fourier feature expansion $\beta(x) = \sum_{k=1}^K \beta_k e^{i \omega_k \cdot x}$ with
frequencies $\omega_k \in \mathbb{R}^2$ and amplitudes $\beta_k \in \mathbb{C}^2$. -/
noncomputable def fourierFeatureEval {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  ∑ k : Fin K, Complex.exp (Complex.I * (⟪ω k, x⟫_ℝ : ℂ)) • β k

/-- Definitional unfolding of `fourierFeatureEval`. -/
lemma fourierFeatureEval_def {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    fourierFeatureEval ω β x =
      ∑ k : Fin K, Complex.exp (Complex.I * (⟪ω k, x⟫_ℝ : ℂ)) • β k := by rfl

/-- Coordinatewise evaluation of `fourierFeatureEval`. -/
@[simp, grind =]
lemma fourierFeatureEval_apply {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fourierFeatureEval ω β x i =
      ∑ k : Fin K, Complex.exp (Complex.I * (⟪ω k, x⟫_ℝ : ℂ)) * β k i := by
  rw [fourierFeatureEval_def]
  simp [Finset.sum_apply, smul_eq_mul]

/-- At zero amplitudes `β = 0`, `fourierFeatureEval` vanishes everywhere. -/
@[simp]
lemma fourierFeatureEval_zero {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    fourierFeatureEval ω 0 x = 0 := by
  ext i
  simp

/-- Weighted second-order Fourier Sobolev squared norm
$\|\beta\|_{S(2,2)}^2 = \sum_{k=1}^K (\gamma^2 \|\omega_k\|^4 + \gamma \|\omega_k\|^2 + 1)
\|\beta_k\|^2$. -/
noncomputable def fourierSobolevNormSq {K : ℕ} (γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ∑ k : Fin K, (γ ^ 2 * ‖ω k‖ ^ 4 + γ * ‖ω k‖ ^ 2 + 1) * ‖β k‖ ^ 2

/-- Definitional unfolding of `fourierSobolevNormSq`. -/
lemma fourierSobolevNormSq_def {K : ℕ} (γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    fourierSobolevNormSq γ ω β =
      ∑ k : Fin K, (γ ^ 2 * ‖ω k‖ ^ 4 + γ * ‖ω k‖ ^ 2 + 1) * ‖β k‖ ^ 2 := by rfl

/-- At zero amplitudes `β = 0`, `fourierSobolevNormSq` vanishes. -/
@[simp]
lemma fourierSobolevNormSq_zero {K : ℕ} (γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) : fourierSobolevNormSq γ ω 0 = 0 := by
  simp [fourierSobolevNormSq_def]

/-- When `0 ≤ γ`, each Sobolev frequency weight `γ^2 ‖ω_k‖^4 + γ ‖ω_k‖^2 + 1` is at least `1`,
and `fourierSobolevNormSq γ ω β` is nonnegative. -/
lemma fourierSobolevNormSq_nonneg {K : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    0 ≤ fourierSobolevNormSq γ ω β := by
  rw [fourierSobolevNormSq_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (sq_nonneg _)

/-- Fourier divergence squared norm
$\|\nabla \cdot \beta\|_{L^2}^2 = \sum_{k=1}^K |\omega_k \cdot \beta_k|^2$. -/
noncomputable def fourierDivNormSq {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ∑ k : Fin K, ‖∑ i : Fin 2, (ω k i : ℂ) * β k i‖ ^ 2

/-- Definitional unfolding of `fourierDivNormSq`. -/
lemma fourierDivNormSq_def {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    fourierDivNormSq ω β =
      ∑ k : Fin K, ‖∑ i : Fin 2, (ω k i : ℂ) * β k i‖ ^ 2 := by rfl

/-- At zero amplitudes `β = 0`, `fourierDivNormSq` vanishes. -/
@[simp]
lemma fourierDivNormSq_zero {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) : fourierDivNormSq ω 0 = 0 := by
  simp [fourierDivNormSq_def]

/-- `fourierDivNormSq` is nonnegative. -/
lemma fourierDivNormSq_nonneg {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    0 ≤ fourierDivNormSq ω β := by
  rw [fourierDivNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pointwise regularized loss
$\ell(\beta(x), u) = \|\beta(x) - u\|^2 + \lambda \|\beta\|_{S(2,2)}^2 +
\eta \|\nabla \cdot \beta\|_{L^2}^2$. -/
noncomputable def fourierLoss {K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2))
    (x u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖fourierFeatureEval ω β x - realToComplexVec u‖ ^ 2 +
    lam * fourierSobolevNormSq γ ω β + eta * fourierDivNormSq ω β

/-- Definitional unfolding of `fourierLoss`. -/
lemma fourierLoss_def {K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2))
    (x u : EuclideanSpace ℝ (Fin 2)) :
    fourierLoss lam eta γ ω β x u =
      ‖fourierFeatureEval ω β x - realToComplexVec u‖ ^ 2 +
        lam * fourierSobolevNormSq γ ω β + eta * fourierDivNormSq ω β := by rfl

/-- Regularized empirical loss on $N$ measurements $(x_n, u_n)$:
$\frac{1}{N} \sum_{n=1}^N \|\beta(x_n) - u_n\|^2 + \lambda \|\beta\|_{S(2,2)}^2 +
\eta \|\nabla \cdot \beta\|_{L^2}^2$ (totalizing the data term to `0` when `N = 0`). -/
noncomputable def empiricalLoss {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, ‖fourierFeatureEval ω β (x n) - realToComplexVec (u n)‖ ^ 2 +
    lam * fourierSobolevNormSq γ ω β + eta * fourierDivNormSq ω β

/-- Definitional unfolding of `empiricalLoss`. -/
lemma empiricalLoss_def {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    empiricalLoss lam eta γ ω x u β =
      (N : ℝ)⁻¹ * ∑ n : Fin N, ‖fourierFeatureEval ω β (x n) - realToComplexVec (u n)‖ ^ 2 +
        lam * fourierSobolevNormSq γ ω β + eta * fourierDivNormSq ω β := by rfl

/-- `empiricalLoss` is nonnegative whenever `0 ≤ lam`, `0 ≤ eta`, and `0 ≤ γ`. -/
lemma empiricalLoss_nonneg {N K : ℕ} {lam eta γ : ℝ}
    (hlam : 0 ≤ lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    0 ≤ empiricalLoss lam eta γ ω x u β := by
  rw [empiricalLoss_def]
  have h1 : 0 ≤ (N : ℝ)⁻¹ * ∑ n : Fin N,
      ‖fourierFeatureEval ω β (x n) - realToComplexVec (u n)‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ lam * fourierSobolevNormSq γ ω β :=
    mul_nonneg hlam (fourierSobolevNormSq_nonneg hγ ω β)
  have h3 : 0 ≤ eta * fourierDivNormSq ω β :=
    mul_nonneg heta (fourierDivNormSq_nonneg ω β)
  linarith

/-- Predicate stating that `β` is a global minimizer of `empiricalLoss lam eta γ ω x u`. -/
def IsEmpiricalLossMinimizer {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ β' : Fin K → EuclideanSpace ℂ (Fin 2),
    empiricalLoss lam eta γ ω x u β ≤ empiricalLoss lam eta γ ω x u β'

/-- Characterization of `IsEmpiricalLossMinimizer`. -/
@[simp, grind =]
lemma isEmpiricalLossMinimizer_iff {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    IsEmpiricalLossMinimizer lam eta γ ω x u β ↔
      ∀ β', empiricalLoss lam eta γ ω x u β ≤ empiricalLoss lam eta γ ω x u β' := Iff.rfl

/-- Centered square frequency lattice
$\{(\pi m / \tau_1, \pi n / \tau_2) : -M \le m \le M, -M \le n \le M\}$
for the deterministic Fourier series model. -/
def fourierSquareGrid (M : ℕ) (τ₁ τ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ω | ∃ m n : ℤ, -(M : ℤ) ≤ m ∧ m ≤ M ∧ -(M : ℤ) ≤ n ∧ n ≤ M ∧
    ω = WithLp.toLp 2 ![Real.pi * (m : ℝ) / τ₁, Real.pi * (n : ℝ) / τ₂]}

/-- Membership characterization for `fourierSquareGrid`. -/
@[simp, grind =]
lemma mem_fourierSquareGrid_iff (M : ℕ) (τ₁ τ₂ : ℝ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    ω ∈ fourierSquareGrid M τ₁ τ₂ ↔
      ∃ m n : ℤ, -(M : ℤ) ≤ m ∧ m ≤ M ∧ -(M : ℤ) ≤ n ∧ n ≤ M ∧
        ω = WithLp.toLp 2 ![Real.pi * (m : ℝ) / τ₁, Real.pi * (n : ℝ) / τ₂] := Iff.rfl

end FourierModels

end Papers.arxiv_2102_02365
