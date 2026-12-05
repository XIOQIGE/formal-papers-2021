module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
public import TauCeti.Probability.Distributions.Gamma.Quantile
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Carriers and Matrix Random Field Definitions

This module establishes the shared mathematical carriers, Voigt elasticity conventions,
matrix norm interfaces, random field predicates, and nonlinear Gamma-Gaussian matrix
transformations for Christian Soize, *Stochastic elliptic operators defined by non-gaussian random
fields with uncertain spectrum* (`arXiv:2106.07706v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.Space3`, `Papers.arxiv_2106_07706.VoigtVec`,
  `Papers.arxiv_2106_07706.SymMatrix6`, `Papers.arxiv_2106_07706.PosDefMatrix6`:
  canonical Euclidean and positive-definite symmetric matrix carriers.
* `Papers.arxiv_2106_07706.frobeniusInner`, `Papers.arxiv_2106_07706.frobeniusNorm`,
  `Papers.arxiv_2106_07706.matrixOpNorm`: Frobenius inner product, Frobenius norm, and
  Euclidean operator norm on real matrices.
* `Papers.arxiv_2106_07706.voigtEquiv`, `Papers.arxiv_2106_07706.voigtPair`,
  `Papers.arxiv_2106_07706.elasticityTensorOfMatrix`,
  `Papers.arxiv_2106_07706.strainVoigtVec`: Voigt indexing between symmetric `3 × 3` pairs
  and `Fin 6`, fourth-order elasticity tensors, and weighted Voigt strain vectors.
* `Papers.arxiv_2106_07706.IsPosDefMatrixRandomField`,
  `Papers.arxiv_2106_07706.upperCholesky`,
  `Papers.arxiv_2106_07706.elasticityFieldMatrix`,
  `Papers.arxiv_2106_07706.gammaTransform`,
  `Papers.arxiv_2106_07706.upperFactorMatrix`,
  `Papers.arxiv_2106_07706.gramMatrixField`,
  `Papers.arxiv_2106_07706.maxEntMatrixMeasure`: Section 2 random field predicates, Cholesky
  normalization, Gamma quantile map, and Maximum-Entropy matrix-valued probability law.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`):
  Notations (lines 282–315), `\label{lemma:2}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes in
downstream proof modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

/-! ### 1. Euclidean, Symmetric-Matrix, and Voigt Elasticity Carriers -/

/-- Three-dimensional physical and spectral Euclidean space `ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Six-dimensional Euclidean Voigt vector space `ℝ⁶`. -/
abbrev VoigtVec : Type := EuclideanSpace ℝ (Fin 6)

/-- Space `𝕄₆ˢ` of real symmetric `6 × 6` matrices. -/
abbrev SymMatrix6 : Type := selfAdjoint.submodule ℝ (Matrix (Fin 6) (Fin 6) ℝ)

/-- Cone `𝕄₆⁺` of real symmetric positive-definite `6 × 6` matrices. -/
abbrev PosDefMatrix6 : Type := TauCeti.PosDefMatrix 6

/-- Frobenius inner product `⟨A, B⟩_F = tr(Aᵀ B)` on `(m × n)` real matrices. -/
def frobeniusInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  (Aᵀ * B).trace

theorem frobeniusInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusInner A B = (Aᵀ * B).trace := by
  unfold frobeniusInner; rfl

@[simp]
theorem frobeniusInner_apply {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusInner A B = ∑ i : m, ∑ j : n, A i j * B i j := by
  simp only [frobeniusInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Frobenius norm `‖A‖_F = √⟨A, A⟩_F` on `(m × n)` real matrices. -/
def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  √(frobeniusInner A A)

theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = √(frobeniusInner A A) := by
  unfold frobeniusNorm; rfl

@[simp]
theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobeniusNorm, Real.sq_sqrt]
  · simp [frobeniusInner_apply, sq]
  · rw [frobeniusInner_apply]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A := by
  unfold frobeniusNorm
  exact Real.sqrt_nonneg _

/-- Euclidean operator norm `‖A‖₂ = sup_{x ≠ 0} ‖A x‖₂ / ‖x‖₂` on real matrices. -/
def matrixOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

theorem matrixOpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    matrixOpNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  unfold matrixOpNorm; rfl

private def voigtToFin (ij : TauCeti.upperTriangle 3) : Fin 6 :=
  match ij with
  | ⟨(⟨0, _⟩, ⟨0, _⟩), _⟩ => ⟨0, by decide⟩
  | ⟨(⟨1, _⟩, ⟨1, _⟩), _⟩ => ⟨1, by decide⟩
  | ⟨(⟨2, _⟩, ⟨2, _⟩), _⟩ => ⟨2, by decide⟩
  | ⟨(⟨1, _⟩, ⟨2, _⟩), _⟩ => ⟨3, by decide⟩
  | ⟨(⟨0, _⟩, ⟨2, _⟩), _⟩ => ⟨4, by decide⟩
  | ⟨(⟨0, _⟩, ⟨1, _⟩), _⟩ => ⟨5, by decide⟩
  | ⟨(⟨1, _⟩, ⟨0, _⟩), h⟩ => absurd h (by simp)
  | ⟨(⟨2, _⟩, ⟨0, _⟩), h⟩ => absurd h (by simp)
  | ⟨(⟨2, _⟩, ⟨1, _⟩), h⟩ => absurd h (by simp)

private def finToVoigt (k : Fin 6) : TauCeti.upperTriangle 3 :=
  match k with
  | ⟨0, _⟩ => ⟨(0, 0), by decide⟩
  | ⟨1, _⟩ => ⟨(1, 1), by decide⟩
  | ⟨2, _⟩ => ⟨(2, 2), by decide⟩
  | ⟨3, _⟩ => ⟨(1, 2), by decide⟩
  | ⟨4, _⟩ => ⟨(0, 2), by decide⟩
  | ⟨5, _⟩ => ⟨(0, 1), by decide⟩

/-- Canonical Voigt bijection between upper-triangular index pairs `{(i, j) | i ≤ j}` in
`Fin 3 × Fin 3` and `Fin 6` (`(1,1)↦1, (2,2)↦2, (3,3)↦3, (2,3)↦4, (1,3)↦5, (1,2)↦6`). -/
def voigtEquiv : TauCeti.upperTriangle 3 ≃ Fin 6 where
  toFun := voigtToFin
  invFun := finToVoigt
  left_inv := by
    rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
    interval_cases i <;> interval_cases j <;> first | rfl | (exfalso; simp at hij)
  right_inv := by
    rintro ⟨k, hk⟩
    interval_cases k <;> rfl

/-- Symmetric Voigt index `voigtPair i j ∈ Fin 6` of an unordered pair `(i, j) ∈ Fin 3 × Fin 3`. -/
def voigtPair (i j : Fin 3) : Fin 6 :=
  voigtEquiv ⟨(min i j, max i j), min_le_max⟩

theorem voigtPair_def (i j : Fin 3) :
    voigtPair i j = voigtEquiv ⟨(min i j, max i j), min_le_max⟩ := by
  unfold voigtPair; rfl

@[simp]
theorem voigtPair_of_le {i j : Fin 3} (hij : i ≤ j) :
    voigtPair i j = voigtEquiv ⟨(i, j), hij⟩ := by
  simp [voigtPair, min_eq_left hij, max_eq_right hij]

theorem voigtPair_comm (i j : Fin 3) : voigtPair i j = voigtPair j i := by
  simp [voigtPair, min_comm, max_comm]

/-- Fourth-order elasticity tensor `ℂ_{ijpq} = [ℂ]_{voigt(i,j), voigt(p,q)}` associated with a
`6 × 6` matrix in Voigt representation. -/
def elasticityTensorOfMatrix (M : Matrix (Fin 6) (Fin 6) ℝ) (i j p q : Fin 3) : ℝ :=
  M (voigtPair i j) (voigtPair p q)

theorem elasticityTensorOfMatrix_def (M : Matrix (Fin 6) (Fin 6) ℝ) (i j p q : Fin 3) :
    elasticityTensorOfMatrix M i j p q = M (voigtPair i j) (voigtPair p q) := by
  unfold elasticityTensorOfMatrix; rfl

@[simp]
theorem elasticityTensorOfMatrix_apply (M : Matrix (Fin 6) (Fin 6) ℝ) (i j p q : Fin 3) :
    elasticityTensorOfMatrix M i j p q = M (voigtPair i j) (voigtPair p q) := by
  unfold elasticityTensorOfMatrix; rfl

theorem elasticityTensorOfMatrix_swap_left (M : Matrix (Fin 6) (Fin 6) ℝ) (i j p q : Fin 3) :
    elasticityTensorOfMatrix M j i p q = elasticityTensorOfMatrix M i j p q := by
  simp [voigtPair_comm j i]

theorem elasticityTensorOfMatrix_swap_right (M : Matrix (Fin 6) (Fin 6) ℝ) (i j p q : Fin 3) :
    elasticityTensorOfMatrix M i j q p = elasticityTensorOfMatrix M i j p q := by
  simp [voigtPair_comm q p]

theorem elasticityTensorOfMatrix_major_symm {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.IsSymm)
    (i j p q : Fin 3) :
    elasticityTensorOfMatrix M p q i j = elasticityTensorOfMatrix M i j p q := by
  simpa [elasticityTensorOfMatrix] using congrFun (congrFun hM (voigtPair i j)) (voigtPair p q)

/-- Engineering Voigt strain vector in `ℝ⁶` associated with a `3 × 3` strain matrix `E`, scaling
off-diagonal entries by `2` so `∑_{i,j,p,q} ℂ_{ijpq} E_{pq} E'_{ij} = ⟨[ℂ] ω(E), ω(E')⟩₂`. -/
def strainVoigtVec (E : Matrix (Fin 3) (Fin 3) ℝ) : VoigtVec :=
  WithLp.toLp 2 fun k : Fin 6 ↦
    let ij := (voigtEquiv.symm k).1
    if ij.1 = ij.2 then E ij.1 ij.2 else 2 * E ij.1 ij.2

theorem strainVoigtVec_def (E : Matrix (Fin 3) (Fin 3) ℝ) :
    strainVoigtVec E = WithLp.toLp 2 fun k : Fin 6 ↦
      let ij := (voigtEquiv.symm k).1
      if ij.1 = ij.2 then E ij.1 ij.2 else 2 * E ij.1 ij.2 := by
  unfold strainVoigtVec; rfl

@[simp]
theorem strainVoigtVec_apply (E : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 6) :
    strainVoigtVec E k =
      if (voigtEquiv.symm k).1.1 = (voigtEquiv.symm k).1.2 then
        E (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2
      else
        2 * E (voigtEquiv.symm k).1.1 (voigtEquiv.symm k).1.2 := by
  unfold strainVoigtVec; rfl

/-! ### 2. Second-Order, Homogeneous, Mean-Square Continuous, and Gaussian Random Fields -/

/-- A real-valued random field indexed by `ℝ³` is of second order if each marginal lies in `L²`. -/
def IsSecondOrderScalarField {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) : Prop :=
  ∀ x : Space3, MemLp (G x) 2 P

@[simp]
theorem isSecondOrderScalarField_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) :
    IsSecondOrderScalarField P G ↔ ∀ x : Space3, MemLp (G x) 2 P := by
  unfold IsSecondOrderScalarField; rfl

/-- Wide-sense homogeneity (second-order stationarity) of a real-valued random field on `ℝ³`:
second-order integrability together with shift-invariant mean and correlation functions. -/
def IsWideSenseHomogeneousScalar {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) : Prop :=
  IsSecondOrderScalarField P G ∧
    (∃ μ₀ : ℝ, ∀ x : Space3, ∫ ω, G x ω ∂P = μ₀) ∧
    ∃ ρ : Space3 → ℝ, ∀ x ζ : Space3, ∫ ω, G (x + ζ) ω * G x ω ∂P = ρ ζ

@[simp]
theorem isWideSenseHomogeneousScalar_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) :
    IsWideSenseHomogeneousScalar P G ↔
      IsSecondOrderScalarField P G ∧
        (∃ μ₀ : ℝ, ∀ x : Space3, ∫ ω, G x ω ∂P = μ₀) ∧
        ∃ ρ : Space3 → ℝ, ∀ x ζ : Space3, ∫ ω, G (x + ζ) ω * G x ω ∂P = ρ ζ := by
  unfold IsWideSenseHomogeneousScalar; rfl

/-- Mean-square continuity of a real-valued random field on `ℝ³`. -/
def IsMeanSquareContinuousScalar {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) : Prop :=
  ∀ x : Space3, Tendsto (fun y : Space3 ↦ ∫ ω, (G y ω - G x ω) ^ 2 ∂P) (𝓝 x) (𝓝 0)

@[simp]
theorem isMeanSquareContinuousScalar_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) :
    IsMeanSquareContinuousScalar P G ↔
      ∀ x : Space3, Tendsto (fun y : Space3 ↦ ∫ ω, (G y ω - G x ω) ^ 2 ∂P) (𝓝 x) (𝓝 0) := by
  unfold IsMeanSquareContinuousScalar; rfl

/-- Normalization `E{G(x)} = 0` and `E{G(x)²} = 1` for all `x ∈ ℝ³`. -/
def IsNormalizedScalarField {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) : Prop :=
  ∀ x : Space3, (∫ ω, G x ω ∂P = 0) ∧ (∫ ω, (G x ω) ^ 2 ∂P = 1)

@[simp]
theorem isNormalizedScalarField_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) :
    IsNormalizedScalarField P G ↔
      ∀ x : Space3, (∫ ω, G x ω ∂P = 0) ∧ (∫ ω, (G x ω) ^ 2 ∂P = 1) := by
  unfold IsNormalizedScalarField; rfl

/-- Jointly Gaussian real-valued random field on `ℝ³`: every finite real linear combination of
field evaluations has a real Gaussian distribution `gaussianReal m v`. -/
def IsGaussianScalarField {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) : Prop :=
  ∀ (k : ℕ) (pts : Fin k → Space3) (c : Fin k → ℝ),
    ∃ (m : ℝ) (v : ℝ≥0),
      HasLaw (fun ω ↦ ∑ r : Fin k, c r * G (pts r) ω) (gaussianReal m v) P

@[simp]
theorem isGaussianScalarField_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) :
    IsGaussianScalarField P G ↔
      ∀ (k : ℕ) (pts : Fin k → Space3) (c : Fin k → ℝ),
        ∃ (m : ℝ) (v : ℝ≥0),
          HasLaw (fun ω ↦ ∑ r : Fin k, c r * G (pts r) ω) (gaussianReal m v) P := by
  unfold IsGaussianScalarField; rfl

/-- Strict stationarity (shift invariance of all finite-dimensional marginal laws) of a real-valued
random field on `ℝ³`. -/
def IsStrictlyHomogeneousScalar {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) : Prop :=
  ∀ (k : ℕ) (pts : Fin k → Space3) (ζ : Space3),
    P.map (fun ω (r : Fin k) ↦ G (pts r + ζ) ω) = P.map (fun ω (r : Fin k) ↦ G (pts r) ω)

@[simp]
theorem isStrictlyHomogeneousScalar_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (G : Space3 → Θ → ℝ) :
    IsStrictlyHomogeneousScalar P G ↔
      ∀ (k : ℕ) (pts : Fin k → Space3) (ζ : Space3),
        P.map (fun ω (r : Fin k) ↦ G (pts r + ζ) ω) =
          P.map (fun ω (r : Fin k) ↦ G (pts r) ω) := by
  unfold IsStrictlyHomogeneousScalar; rfl

/-- Second-order `6 × 6` matrix-valued random field on `ℝ³`. -/
def IsSecondOrderMatrixField {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (C : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ x : Space3, ∀ m n : Fin 6, MemLp (fun ω ↦ C x ω m n) 2 P

@[simp]
theorem isSecondOrderMatrixField_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (C : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ) :
    IsSecondOrderMatrixField P C ↔
      ∀ x : Space3, ∀ m n : Fin 6, MemLp (fun ω ↦ C x ω m n) 2 P := by
  unfold IsSecondOrderMatrixField; rfl

/-- Wide-sense homogeneity of a `6 × 6` matrix-valued random field on `ℝ³`: second-order
integrability together with translation-invariant entrywise mean and second-moment functions. -/
def IsWideSenseHomogeneousMatrix {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (C : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  IsSecondOrderMatrixField P C ∧
    (∃ M₀ : Matrix (Fin 6) (Fin 6) ℝ, ∀ x : Space3, ∀ m n : Fin 6, ∫ ω, C x ω m n ∂P = M₀ m n) ∧
    ∃ R : Space3 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ,
      ∀ x ζ : Space3, ∀ m n p q : Fin 6,
        ∫ ω, C (x + ζ) ω m n * C x ω p q ∂P = R ζ m n p q

@[simp]
theorem isWideSenseHomogeneousMatrix_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (C : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ) :
    IsWideSenseHomogeneousMatrix P C ↔
      IsSecondOrderMatrixField P C ∧
        (∃ M₀ : Matrix (Fin 6) (Fin 6) ℝ,
          ∀ x : Space3, ∀ m n : Fin 6, ∫ ω, C x ω m n ∂P = M₀ m n) ∧
        ∃ R : Space3 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ,
          ∀ x ζ : Space3, ∀ m n p q : Fin 6,
            ∫ ω, C (x + ζ) ω m n * C x ω p q ∂P = R ζ m n p q := by
  unfold IsWideSenseHomogeneousMatrix; rfl

/-- Mean-square continuity of a `6 × 6` matrix-valued random field on `ℝ³` in Frobenius norm. -/
def IsMeanSquareContinuousMatrix {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (C : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ x : Space3, Tendsto (fun y : Space3 ↦ ∫ ω, frobeniusNorm (C y ω - C x ω) ^ 2 ∂P) (𝓝 x) (𝓝 0)

@[simp]
theorem isMeanSquareContinuousMatrix_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (C : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ) :
    IsMeanSquareContinuousMatrix P C ↔
      ∀ x : Space3,
        Tendsto (fun y : Space3 ↦ ∫ ω, frobeniusNorm (C y ω - C x ω) ^ 2 ∂P) (𝓝 x) (𝓝 0) := by
  unfold IsMeanSquareContinuousMatrix; rfl

/-- `𝕄₆⁺`-valued second-order homogeneous mean-square continuous random field with constant mean
matrix `C₀ ∈ 𝕄₆⁺`. -/
def IsPosDefMatrixRandomField {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (C : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ) (C₀ : PosDefMatrix6) : Prop :=
  (∀ x : Space3, ∀ᵐ ω ∂P, (C x ω).PosDef) ∧
    IsWideSenseHomogeneousMatrix P C ∧
    IsMeanSquareContinuousMatrix P C ∧
    ∀ x : Space3, ∀ m n : Fin 6, ∫ ω, C x ω m n ∂P = (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) m n

@[simp]
theorem isPosDefMatrixRandomField_iff {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (C : Space3 → Θ → Matrix (Fin 6) (Fin 6) ℝ) (C₀ : PosDefMatrix6) :
    IsPosDefMatrixRandomField P C C₀ ↔
      (∀ x : Space3, ∀ᵐ ω ∂P, (C x ω).PosDef) ∧
        IsWideSenseHomogeneousMatrix P C ∧
        IsMeanSquareContinuousMatrix P C ∧
        ∀ x : Space3, ∀ m n : Fin 6,
          ∫ ω, C x ω m n ∂P = (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) m n := by
  unfold IsPosDefMatrixRandomField; rfl

/-! ### 3. Cholesky Normalization, Gamma Transform, and Random Matrix Construction -/

/-- Upper-triangular Cholesky factor `[L̲]` of `[C̲] ∈ 𝕄₆⁺` satisfying `[C̲] = [L̲]ᵀ [L̲]`. -/
def upperCholesky (C₀ : PosDefMatrix6) : Matrix (Fin 6) (Fin 6) ℝ :=
  ((TauCeti.cholesky C₀).1)ᵀ

theorem upperCholesky_def (C₀ : PosDefMatrix6) :
    upperCholesky C₀ = ((TauCeti.cholesky C₀).1)ᵀ := by
  unfold upperCholesky; rfl

@[simp]
theorem transpose_upperCholesky_mul_self (C₀ : PosDefMatrix6) :
    (upperCholesky C₀)ᵀ * upperCholesky C₀ = (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  simp [upperCholesky]

/-- Normalized representation `[ℂ(x; S)] = (1 + ε)⁻¹ [L̲]ᵀ (ε [I₆] + [C(x; S)]) [L̲]`. -/
def elasticityFieldMatrix (C₀ : PosDefMatrix6) (ε : ℝ)
    (C : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / (1 + ε)) • ((upperCholesky C₀)ᵀ * (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + C) *
    upperCholesky C₀)

theorem elasticityFieldMatrix_def (C₀ : PosDefMatrix6) (ε : ℝ)
    (C : Matrix (Fin 6) (Fin 6) ℝ) :
    elasticityFieldMatrix C₀ ε C =
      (1 / (1 + ε)) • ((upperCholesky C₀)ᵀ * (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + C) *
        upperCholesky C₀) := by
  unfold elasticityFieldMatrix; rfl

@[simp]
theorem elasticityFieldMatrix_apply (C₀ : PosDefMatrix6) (ε : ℝ)
    (C : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    elasticityFieldMatrix C₀ ε C i j =
      (1 / (1 + ε)) * (((upperCholesky C₀)ᵀ * (ε • (1 : Matrix (Fin 6) (Fin 6) ℝ) + C) *
        upperCholesky C₀) i j) := by
  unfold elasticityFieldMatrix; rfl

/-- Scale parameter `σ_c = δ_c / √7`. -/
def sigmaC (δc : ℝ) : ℝ := δc / √7

theorem sigmaC_def (δc : ℝ) : sigmaC δc = δc / √7 := by
  unfold sigmaC; rfl

@[simp]
theorem sigmaC_apply (δc : ℝ) : sigmaC δc = δc / √7 := by
  unfold sigmaC; rfl

/-- Gamma shape parameter `α_m = 1 / (2 σ_c²) - m / 2` for `0`-indexed `m : Fin 6`. -/
def alphaShape (δc : ℝ) (m : Fin 6) : ℝ :=
  1 / (2 * sigmaC δc ^ 2) - (m.1 : ℝ) / 2

theorem alphaShape_def (δc : ℝ) (m : Fin 6) :
    alphaShape δc m = 1 / (2 * sigmaC δc ^ 2) - (m.1 : ℝ) / 2 := by
  unfold alphaShape; rfl

@[simp]
theorem alphaShape_apply (δc : ℝ) (m : Fin 6) :
    alphaShape δc m = 1 / (2 * sigmaC δc ^ 2) - (m.1 : ℝ) / 2 := by
  unfold alphaShape; rfl

/-- Standard normal cumulative distribution function `F(b) = P(𝒩 ≤ b)`. -/
def stdNormalCdf (b : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) b

theorem stdNormalCdf_def (b : ℝ) : stdNormalCdf b = cdf (gaussianReal 0 1) b := by
  unfold stdNormalCdf; rfl

@[simp]
theorem stdNormalCdf_apply (b : ℝ) : stdNormalCdf b = cdf (gaussianReal 0 1) b := by
  unfold stdNormalCdf; rfl

/-- Regularized lower incomplete Gamma cumulative distribution function `F_α(γ)`. -/
def gammaCdf (α γ : ℝ) : ℝ :=
  TauCeti.regularizedGamma α γ

theorem gammaCdf_def (α γ : ℝ) : gammaCdf α γ = TauCeti.regularizedGamma α γ := by
  unfold gammaCdf; rfl

@[simp]
theorem gammaCdf_apply (α γ : ℝ) : gammaCdf α γ = TauCeti.regularizedGamma α γ := by
  unfold gammaCdf; rfl

/-- Nonlinear transformation `h(b; α) = F_α⁻¹(F(b))` mapping a standard Gaussian variable to a
unit-rate Gamma variable of shape `α`. -/
def gammaTransform (b α : ℝ) : ℝ :=
  TauCeti.inverseRegularizedGamma α (stdNormalCdf b)

theorem gammaTransform_def (b α : ℝ) :
    gammaTransform b α = TauCeti.inverseRegularizedGamma α (stdNormalCdf b) := by
  unfold gammaTransform; rfl

@[simp]
theorem gammaTransform_apply (b α : ℝ) :
    gammaTransform b α = TauCeti.inverseRegularizedGamma α (cdf (gaussianReal 0 1) b) := by
  unfold gammaTransform stdNormalCdf; rfl

/-- Upper-triangular `6 × 6` factor `[L]` built from 21 Gaussian coordinates `g` via
`[L]_{mn} = σ_c G_{mn}` for `m < n` and `[L]_{mm} = σ_c √(2 h(G_{mm}; α_m))`. -/
def upperFactorMatrix (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun m n ↦
    if hmn : m ≤ n then
      if m = n then
        sigmaC δc * √(2 * gammaTransform (g ⟨(m, m), le_rfl⟩) (alphaShape δc m))
      else
        sigmaC δc * g ⟨(m, n), hmn⟩
    else 0

theorem upperFactorMatrix_def (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) :
    upperFactorMatrix δc g = fun m n ↦
      if hmn : m ≤ n then
        if m = n then
          sigmaC δc * √(2 * gammaTransform (g ⟨(m, m), le_rfl⟩) (alphaShape δc m))
        else
          sigmaC δc * g ⟨(m, n), hmn⟩
      else 0 := by
  unfold upperFactorMatrix; rfl

@[simp]
theorem upperFactorMatrix_diag (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) (m : Fin 6) :
    upperFactorMatrix δc g m m =
      sigmaC δc * √(2 * gammaTransform (g ⟨(m, m), le_rfl⟩) (alphaShape δc m)) := by
  simp [upperFactorMatrix]

@[simp]
theorem upperFactorMatrix_of_lt (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) {m n : Fin 6}
    (hmn : m < n) :
    upperFactorMatrix δc g m n = sigmaC δc * g ⟨(m, n), hmn.le⟩ := by
  simp [upperFactorMatrix, hmn.le, hmn.ne]

@[simp]
theorem upperFactorMatrix_of_gt (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) {m n : Fin 6}
    (hnm : n < m) :
    upperFactorMatrix δc g m n = 0 := by
  have hnot : ¬ m ≤ n := not_le.mpr hnm
  simp [upperFactorMatrix, hnot]

/-- Non-Gaussian symmetric matrix `[C] = [L]ᵀ [L]` built from 21 coordinates `g`. -/
def gramMatrixField (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (upperFactorMatrix δc g)ᵀ * upperFactorMatrix δc g

theorem gramMatrixField_def (δc : ℝ) (g : TauCeti.upperTriangle 6 → ℝ) :
    gramMatrixField δc g = (upperFactorMatrix δc g)ᵀ * upperFactorMatrix δc g := by
  unfold gramMatrixField; rfl

/-- Marginal Maximum-Entropy probability measure on `𝕄₆ˢ` of `[C(x; S)]`: the nonsingular
Wishart law of real degree `7 / δ_c²` and scale `(δ_c² / 7) I₆`. -/
def maxEntMatrixMeasure (δc : ℝ) : Measure SymMatrix6 :=
  TauCeti.Probability.nonsingularWishartMeasure (7 / δc ^ 2)
    ((δc ^ 2 / 7) • (1 : Matrix (Fin 6) (Fin 6) ℝ))

theorem maxEntMatrixMeasure_def (δc : ℝ) :
    maxEntMatrixMeasure δc =
      TauCeti.Probability.nonsingularWishartMeasure (7 / δc ^ 2)
        ((δc ^ 2 / 7) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) := by
  unfold maxEntMatrixMeasure; rfl

end Papers.arxiv_2106_07706

end
