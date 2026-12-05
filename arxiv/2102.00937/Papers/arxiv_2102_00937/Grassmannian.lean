module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Felipe Suarez, "Riemannian
   Perspective on Matrix Factorization", arXiv:2102.00937 (v1), https://arxiv.org/abs/2102.00937.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GrassmannMultiplier
public import PaperLib.Geometry.Riemannian.WeightedStiefelExp
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Grassmannian Quotient, Masks, Singular-Value Extrema, and Riemannian Calculus

This module formalizes the notations and Riemannian Grassmannian calculus from Sections 1.2
and 2.1 of Kwangjun Ahn and Felipe Suarez, *Riemannian Perspective on Matrix Factorization*
(`arXiv:2102.00937v1`), under standard Lean axioms.

## Main declarations

- **Observation masks and singular-value extrema (`Section 1.2`)**: `maskMatrix`, `maskedInner`,
  `maskedNorm`, `sigmaMin`, `sigmaMax`, together with linearity, idempotency, Cauchy–Schwarz,
  triangle inequality, Frobenius specializations at `Set.univ`, and guarded singular-value bounds.
- **Stiefel and Grassmannian quotient geometry (`Section 2.1`)**: `StiefelElem`, `GrassmannRel`,
  `grassmannSetoid`, `GrassmannQuot`, `projMat`, `projMat_injective`, `colSubspace`,
  `equivGrassmannian`, `tangentSubspace`, `tangentProj`, `geodesicLift` (built on the genuine
  Stiefel matrix exponential `WeightedStiefel.stiefelExpCurve`), `grassmannGrad`, and
  `grassmannHess`, with ambient $C^1$ Euclidean-projection characterization, second derivative at
  zero, and unconditional right-$\mathrm{O}(r)$ equivariance.

## Source correspondence

- `main.tex`, lines 84–99 (Section 1.2): `maskMatrix`,
  `maskedInner`, `maskedNorm`, `sigmaMin`, `sigmaMax`.
- `main.tex`, lines 107–155 (Section 2.1): `StiefelElem`,
  `GrassmannRel`, `GrassmannQuot`, `projMat`, `equivGrassmannian`, `tangentSubspace`,
  `tangentProj`, `geodesicLift`, `grassmannGrad`, `grassmannHess`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_00937

/-! ### 1. Section 1.2: Observation Masks and Singular Value Extrema -/

section MaskAndSigma

/-- Entrywise observation-mask projection $A_\Omega \in \mathbb{R}^{m \times n}$ setting entries
outside $\Omega \subseteq \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ to zero. -/
noncomputable def maskMatrix {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := by
  classical
  exact Matrix.of fun i j ↦ if (i, j) ∈ Ω then A i j else 0

theorem maskMatrix_def {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    maskMatrix Ω A i j = (by classical exact if (i, j) ∈ Ω then A i j else 0) := rfl

@[simp, grind =]
theorem maskMatrix_apply_of_mem {m n : ℕ} {Ω : Set (Fin m × Fin n)}
    (A : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} {j : Fin n} (h : (i, j) ∈ Ω) :
    maskMatrix Ω A i j = A i j := by
  rw [maskMatrix_def]
  split_ifs
  rfl

@[simp, grind =]
theorem maskMatrix_apply_of_notMem {m n : ℕ} {Ω : Set (Fin m × Fin n)}
    (A : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} {j : Fin n} (h : (i, j) ∉ Ω) :
    maskMatrix Ω A i j = 0 := by
  rw [maskMatrix_def]
  split_ifs
  rfl

@[simp]
theorem maskMatrix_apply {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    maskMatrix Ω A i j = if (i, j) ∈ Ω then A i j else 0 := by
  by_cases h : (i, j) ∈ Ω
  · rw [maskMatrix_apply_of_mem A h, ite_eq_left h]
  · rw [maskMatrix_apply_of_notMem A h, ite_eq_right h]

@[simp, grind =]
theorem maskMatrix_zero {m n : ℕ} (Ω : Set (Fin m × Fin n)) :
    maskMatrix Ω (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  classical ext i j; simp [maskMatrix_apply]

@[simp, grind =]
theorem maskMatrix_add {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskMatrix Ω (A + B) = maskMatrix Ω A + maskMatrix Ω B := by
  ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]

@[simp, grind =]
theorem maskMatrix_neg {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    maskMatrix Ω (-A) = -maskMatrix Ω A := by
  ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]

@[simp, grind =]
theorem maskMatrix_sub {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskMatrix Ω (A - B) = maskMatrix Ω A - maskMatrix Ω B := by
  ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]

@[simp, grind =]
theorem maskMatrix_smul {m n : ℕ} (Ω : Set (Fin m × Fin n)) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    maskMatrix Ω (c • A) = c • maskMatrix Ω A := by
  ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]

@[simp, grind =]
theorem maskMatrix_idem {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    maskMatrix Ω (maskMatrix Ω A) = maskMatrix Ω A := by
  ext i j; by_cases h : (i, j) ∈ Ω <;> simp [h]

@[simp, grind =]
theorem maskMatrix_univ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maskMatrix Set.univ A = A := by ext i j; simp

@[simp, grind =]
theorem maskMatrix_empty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maskMatrix ∅ A = 0 := by ext i j; simp

/-- Masked Frobenius inner product $\langle A, B \rangle_\Omega = \mathrm{Tr}(A_\Omega^\top
B_\Omega)$. -/
noncomputable def maskedInner {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((maskMatrix Ω A)ᵀ * maskMatrix Ω B).trace

theorem maskedInner_def {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Ω A B = ((maskMatrix Ω A)ᵀ * maskMatrix Ω B).trace := rfl

theorem maskedInner_eq_frobenius_inner {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Ω A B = ⟪maskMatrix Ω A, maskMatrix Ω B⟫_ℝ := by
  rw [maskedInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem maskedInner_comm {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Ω A B = maskedInner Ω B A := by
  rw [maskedInner_eq_frobenius_inner, maskedInner_eq_frobenius_inner, real_inner_comm]

@[simp, grind =]
theorem maskedInner_zero_left {m n : ℕ} (Ω : Set (Fin m × Fin n)) (B : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Ω 0 B = 0 := by simp [maskedInner_eq_frobenius_inner]

@[simp, grind =]
theorem maskedInner_zero_right {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Ω A 0 = 0 := by simp [maskedInner_eq_frobenius_inner]

theorem maskedInner_add_left {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A₁ A₂ B : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Ω (A₁ + A₂) B = maskedInner Ω A₁ B + maskedInner Ω A₂ B := by
  simp [maskedInner_eq_frobenius_inner, inner_add_left]

theorem maskedInner_add_right {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A B₁ B₂ : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Ω A (B₁ + B₂) = maskedInner Ω A B₁ + maskedInner Ω A B₂ := by
  simp [maskedInner_eq_frobenius_inner, inner_add_right]

@[simp]
theorem maskedInner_smul_left {m n : ℕ} (Ω : Set (Fin m × Fin n)) (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Ω (c • A) B = c * maskedInner Ω A B := by
  rw [maskedInner_eq_frobenius_inner, maskedInner_eq_frobenius_inner, maskMatrix_smul,
    Matrix.frobenius_inner_smul_left, conj_trivial]

@[simp]
theorem maskedInner_smul_right {m n : ℕ} (Ω : Set (Fin m × Fin n)) (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Ω A (c • B) = c * maskedInner Ω A B := by
  rw [maskedInner_comm, maskedInner_smul_left, maskedInner_comm]

theorem maskedInner_self_nonneg {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ maskedInner Ω A A := by
  rw [maskedInner_eq_frobenius_inner]; exact real_inner_self_nonneg

/-- Masked Frobenius seminorm $\|A\|_\Omega = \sqrt{\langle A, A \rangle_\Omega}$. -/
noncomputable def maskedNorm {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (maskedInner Ω A A)

theorem maskedNorm_def {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    maskedNorm Ω A = Real.sqrt (maskedInner Ω A A) := rfl

theorem maskedNorm_eq_norm_maskMatrix {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : maskedNorm Ω A = ‖maskMatrix Ω A‖ := by
  rw [maskedNorm_def, maskedInner_eq_frobenius_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

@[simp, grind =]
theorem maskedNorm_sq {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    maskedNorm Ω A ^ 2 = maskedInner Ω A A :=
  Real.sq_sqrt (maskedInner_self_nonneg Ω A)

theorem maskedNorm_nonneg {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ maskedNorm Ω A := Real.sqrt_nonneg _

@[simp, grind =]
theorem maskedNorm_zero {m n : ℕ} (Ω : Set (Fin m × Fin n)) :
    maskedNorm Ω (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [maskedNorm_eq_norm_maskMatrix]

@[simp, grind =]
theorem maskedNorm_neg {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    maskedNorm Ω (-A) = maskedNorm Ω A := by simp [maskedNorm_eq_norm_maskMatrix]

theorem maskedNorm_sub_comm {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskedNorm Ω (A - B) = maskedNorm Ω (B - A) := by rw [← maskedNorm_neg, neg_sub]

@[simp]
theorem maskedNorm_smul {m n : ℕ} (Ω : Set (Fin m × Fin n)) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : maskedNorm Ω (c • A) = |c| * maskedNorm Ω A := by
  rw [maskedNorm_eq_norm_maskMatrix, maskMatrix_smul, norm_smul, Real.norm_eq_abs,
    maskedNorm_eq_norm_maskMatrix]

theorem abs_maskedInner_le {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    |maskedInner Ω A B| ≤ maskedNorm Ω A * maskedNorm Ω B := by
  rw [maskedInner_eq_frobenius_inner, maskedNorm_eq_norm_maskMatrix,
    maskedNorm_eq_norm_maskMatrix]
  exact abs_real_inner_le_norm _ _

theorem maskedNorm_add_le {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskedNorm Ω (A + B) ≤ maskedNorm Ω A + maskedNorm Ω B := by
  rw [maskedNorm_eq_norm_maskMatrix, maskMatrix_add, maskedNorm_eq_norm_maskMatrix,
    maskedNorm_eq_norm_maskMatrix]
  exact norm_add_le _ _

@[simp, grind =]
theorem maskedInner_univ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Set.univ A B = ⟪A, B⟫_ℝ := by
  rw [maskedInner_eq_frobenius_inner, maskMatrix_univ, maskMatrix_univ]

theorem maskedInner_univ_eq_trace {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskedInner Set.univ A B = (Aᵀ * B).trace := by
  rw [maskedInner_def, maskMatrix_univ, maskMatrix_univ]

@[simp, grind =]
theorem maskedNorm_univ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maskedNorm Set.univ A = ‖A‖ := by rw [maskedNorm_eq_norm_maskMatrix, maskMatrix_univ]

/-- Smallest entry $\sigma_{\min}$ of a singular-value vector $\sigma : \mathrm{Fin}\,r \to
\mathbb{R}$, guarded by $0 < r$. -/
def sigmaMin {r : ℕ} (σ : Fin r → ℝ) (hr : 0 < r) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ σ

/-- Largest entry $\sigma_{\max}$ of a singular-value vector $\sigma : \mathrm{Fin}\,r \to
\mathbb{R}$, guarded by $0 < r$. -/
def sigmaMax {r : ℕ} (σ : Fin r → ℝ) (hr : 0 < r) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ σ

theorem sigmaMin_def {r : ℕ} (σ : Fin r → ℝ) (hr : 0 < r) :
    sigmaMin σ hr = Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ σ := rfl

theorem sigmaMax_def {r : ℕ} (σ : Fin r → ℝ) (hr : 0 < r) :
    sigmaMax σ hr = Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ σ := rfl

theorem sigmaMin_le {r : ℕ} (σ : Fin r → ℝ) (hr : 0 < r) (k : Fin r) :
    sigmaMin σ hr ≤ σ k := Finset.inf'_le σ (Finset.mem_univ k)

theorem le_sigmaMax {r : ℕ} (σ : Fin r → ℝ) (hr : 0 < r) (k : Fin r) :
    σ k ≤ sigmaMax σ hr := Finset.le_sup' σ (Finset.mem_univ k)

theorem sigmaMin_le_sigmaMax {r : ℕ} (σ : Fin r → ℝ) (hr : 0 < r) :
    sigmaMin σ hr ≤ sigmaMax σ hr :=
  (sigmaMin_le σ hr ⟨0, hr⟩).trans (le_sigmaMax σ hr ⟨0, hr⟩)

theorem sigmaMin_pos {r : ℕ} {σ : Fin r → ℝ} (hr : 0 < r) (hσ : ∀ k, 0 < σ k) :
    0 < sigmaMin σ hr := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hσ k

theorem sigmaMax_pos {r : ℕ} {σ : Fin r → ℝ} (hr : 0 < r) (hσ : ∀ k, 0 < σ k) :
    0 < sigmaMax σ hr := (hσ ⟨0, hr⟩).trans_le (le_sigmaMax σ hr ⟨0, hr⟩)

theorem sigmaMin_eq_sigmaMax_of_subsingleton {r : ℕ} [Subsingleton (Fin r)]
    (σ : Fin r → ℝ) (hr : 0 < r) : sigmaMin σ hr = sigmaMax σ hr := by
  have h1 : sigmaMin σ hr = σ ⟨0, hr⟩ := by
    refine le_antisymm (sigmaMin_le σ hr ⟨0, hr⟩) ?_
    exact Finset.le_inf' _ _ fun k _ ↦ by rw [Subsingleton.elim k ⟨0, hr⟩]
  have h2 : sigmaMax σ hr = σ ⟨0, hr⟩ := by
    refine le_antisymm ?_ (le_sigmaMax σ hr ⟨0, hr⟩)
    exact Finset.sup'_le _ _ fun k _ ↦ by rw [Subsingleton.elim k ⟨0, hr⟩]
  exact h1.trans h2.symm

@[simp]
theorem sigmaMin_eq_sigmaMax_one (σ : Fin 1 → ℝ) :
    sigmaMin σ Nat.one_pos = sigmaMax σ Nat.one_pos :=
  sigmaMin_eq_sigmaMax_of_subsingleton σ Nat.one_pos

end MaskAndSigma

/-! ### 2. Section 2.1: Stiefel Manifold, Grassmannian Quotient, Bridges, and Calculus -/

section StiefelAndGrassmann

/-- An element of the compact Stiefel manifold $\mathrm{St}(m, r) = \{X \in \mathbb{R}^{m \times r}
\mid X^\top X = I_r\}$. -/
def StiefelElem (m r : ℕ) : Type :=
  {X : Matrix (Fin m) (Fin r) ℝ // Xᵀ * X = 1}

instance instCoeOutStiefelElem (m r : ℕ) : CoeOut (StiefelElem m r) (Matrix (Fin m) (Fin r) ℝ) :=
  ⟨Subtype.val⟩

@[ext]
theorem StiefelElem.ext {m r : ℕ} {X Y : StiefelElem m r} (h : X.1 = Y.1) : X = Y :=
  Subtype.ext h

@[simp, grind =]
theorem StiefelElem.transpose_mul_self {m r : ℕ} (X : StiefelElem m r) : X.1ᵀ * X.1 = 1 := X.2

theorem StiefelElem.isOrthonormalCols {m r : ℕ} (X : StiefelElem m r) : X.1.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr X.2

theorem StiefelElem.mem_stiefelMatrixSet {m r : ℕ} (X : StiefelElem m r) :
    X.1 ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) := X.isOrthonormalCols

theorem StiefelElem.isWeightedStiefel_one {m r : ℕ} (X : StiefelElem m r) :
    WeightedStiefel.IsWeightedStiefel (1 : Matrix (Fin m) (Fin m) ℝ) X.1 := by
  rw [WeightedStiefel.isWeightedStiefel_iff, Matrix.mul_one]; exact X.2

@[simp]
theorem StiefelElem.norm_sq {m r : ℕ} (X : StiefelElem m r) : ‖X.1‖ ^ 2 = (r : ℝ) := by
  simpa using Matrix.frobenius_norm_sq_of_mem_unitColNormSet
    (Matrix.stiefelMatrixSet_subset_unitColNormSet (Fin m) (Fin r) X.mem_stiefelMatrixSet)

/-- Right action of an orthogonal matrix $Q \in \mathrm{O}(r)$ on `StiefelElem m r`. -/
def StiefelElem.mulOrthogonal {m r : ℕ} (X : StiefelElem m r)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    StiefelElem m r :=
  ⟨X.1 * Q, by
    have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ
    calc (X.1 * Q)ᵀ * (X.1 * Q) = Qᵀ * (X.1ᵀ * X.1) * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [X.2, Matrix.mul_one, hQtQ]⟩

@[simp, grind =]
theorem StiefelElem.val_mulOrthogonal {m r : ℕ} (X : StiefelElem m r)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    (X.mulOrthogonal hQ).1 = X.1 * Q := rfl

instance instTopologicalSpaceStiefelElem (m r : ℕ) : TopologicalSpace (StiefelElem m r) :=
  instTopologicalSpaceSubtype

instance instCompactSpaceStiefelElem (m r : ℕ) : CompactSpace (StiefelElem m r) := by
  have hset : {X : Matrix (Fin m) (Fin r) ℝ | Xᵀ * X = 1} =
      Matrix.stiefelMatrixSet (Fin m) (Fin r) := by
    ext X; simp [Matrix.isOrthonormalCols_iff]
  change CompactSpace {X : Matrix (Fin m) (Fin r) ℝ | Xᵀ * X = 1}
  rw [hset]
  exact isCompact_iff_compactSpace.mp (Matrix.isCompact_stiefelMatrixSet (Fin m) (Fin r))

theorem nonempty_stiefelElem_iff {m r : ℕ} : Nonempty (StiefelElem m r) ↔ r ≤ m := by
  have h := Matrix.stiefelMatrixSet_nonempty_iff (Fin m) (Fin r)
  simp only [Fintype.card_fin] at h
  refine ⟨fun ⟨X⟩ ↦ h.mp ⟨X.1, X.mem_stiefelMatrixSet⟩, fun hrm ↦ ?_⟩
  obtain ⟨X, hX⟩ := h.mpr hrm
  exact ⟨⟨X, Matrix.isOrthonormalCols_iff.mp hX⟩⟩

theorem StiefelElem.le_dim {m r : ℕ} (X : StiefelElem m r) : r ≤ m :=
  nonempty_stiefelElem_iff.mp ⟨X⟩

/-- Right $\mathrm{O}(r)$-orbit relation on `StiefelElem m r`. -/
def GrassmannRel {m r : ℕ} (X Y : StiefelElem m r) : Prop :=
  ∃ Q : Matrix (Fin r) (Fin r) ℝ, Q ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧ Y.1 = X.1 * Q

theorem grassmannRel_def {m r : ℕ} (X Y : StiefelElem m r) :
    GrassmannRel X Y ↔
      ∃ Q : Matrix (Fin r) (Fin r) ℝ, Q ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧ Y.1 = X.1 * Q :=
  Iff.rfl

theorem grassmannRel_iff_weightedGrassmannRel {m r : ℕ} (X Y : StiefelElem m r) :
    GrassmannRel X Y ↔ WeightedStiefel.WeightedGrassmannRel X.1 Y.1 :=
  (WeightedStiefel.weightedGrassmannRel_iff_mem_orthogonalGroup X.1 Y.1).symm

theorem equivalence_grassmannRel (m r : ℕ) : Equivalence (GrassmannRel (m := m) (r := r)) :=
  ⟨fun X ↦ (grassmannRel_iff_weightedGrassmannRel X X).mpr
      (WeightedStiefel.equivalence_weightedGrassmannRel.refl X.1),
   fun {X Y} h ↦ (grassmannRel_iff_weightedGrassmannRel Y X).mpr
      (WeightedStiefel.equivalence_weightedGrassmannRel.symm
        ((grassmannRel_iff_weightedGrassmannRel X Y).mp h)),
   fun {X Y Z} h₁ h₂ ↦ (grassmannRel_iff_weightedGrassmannRel X Z).mpr
      (WeightedStiefel.equivalence_weightedGrassmannRel.trans
        ((grassmannRel_iff_weightedGrassmannRel X Y).mp h₁)
        ((grassmannRel_iff_weightedGrassmannRel Y Z).mp h₂))⟩

/-- Setoid on `StiefelElem m r` identifying right $\mathrm{O}(r)$-orbits. -/
instance grassmannSetoid (m r : ℕ) : Setoid (StiefelElem m r) where
  r := GrassmannRel
  iseqv := equivalence_grassmannRel m r

@[simp]
theorem grassmannSetoid_rel {m r : ℕ} (X Y : StiefelElem m r) :
    (X ≈ Y) ↔ GrassmannRel X Y := Iff.rfl

/-- The Grassmannian manifold $\mathrm{Gr}(m, r) = \mathrm{St}(m, r) / \mathrm{O}(r)$. -/
def GrassmannQuot (m r : ℕ) : Type :=
  Quotient (grassmannSetoid m r)

instance instTopologicalSpaceGrassmannQuot (m r : ℕ) : TopologicalSpace (GrassmannQuot m r) :=
  instTopologicalSpaceQuotient

instance instCompactSpaceGrassmannQuot (m r : ℕ) : CompactSpace (GrassmannQuot m r) :=
  Quotient.compactSpace

theorem nonempty_grassmannQuot_iff {m r : ℕ} : Nonempty (GrassmannQuot m r) ↔ r ≤ m :=
  ⟨fun ⟨p⟩ ↦ Quotient.inductionOn p StiefelElem.le_dim,
   fun hrm ↦ let ⟨X⟩ := nonempty_stiefelElem_iff.mpr hrm; ⟨⟦X⟧⟩⟩

theorem GrassmannQuot.le_dim {m r : ℕ} (p : GrassmannQuot m r) : r ≤ m :=
  nonempty_grassmannQuot_iff.mp ⟨p⟩

theorem mul_transpose_eq_of_grassmannRel {m r : ℕ} {X Y : StiefelElem m r}
    (h : GrassmannRel X Y) : X.1 * X.1ᵀ = Y.1 * Y.1ᵀ :=
  WeightedStiefel.mul_transpose_eq_of_weightedGrassmannRel
    ((grassmannRel_iff_weightedGrassmannRel X Y).mp h)

/-- Orthogonal projector $P_{[X]} = X X^\top \in \mathbb{R}^{m \times m}$ of a Grassmannian
point. -/
def projMat {m r : ℕ} : GrassmannQuot m r → Matrix (Fin m) (Fin m) ℝ :=
  Quotient.lift (fun X : StiefelElem m r ↦ X.1 * X.1ᵀ)
    (fun _ _ h ↦ mul_transpose_eq_of_grassmannRel h)

@[simp, grind =]
theorem projMat_mk {m r : ℕ} (X : StiefelElem m r) :
    projMat (⟦X⟧ : GrassmannQuot m r) = X.1 * X.1ᵀ := rfl

theorem projMat_isSymm {m r : ℕ} (p : GrassmannQuot m r) : (projMat p).IsSymm :=
  Quotient.inductionOn p fun X ↦ Matrix.isSymm_orthonormalProjMat X.1

@[simp]
theorem projMat_transpose {m r : ℕ} (p : GrassmannQuot m r) : (projMat p)ᵀ = projMat p :=
  projMat_isSymm p

@[simp]
theorem projMat_mul_self {m r : ℕ} (p : GrassmannQuot m r) : projMat p * projMat p = projMat p :=
  Quotient.inductionOn p fun X ↦ Matrix.orthonormalProjMat_mul_self X.mem_stiefelMatrixSet

@[simp]
theorem projMat_trace {m r : ℕ} (p : GrassmannQuot m r) : (projMat p).trace = (r : ℝ) :=
  Quotient.inductionOn p fun X ↦ by
    simpa [Matrix.orthonormalProjMat_def] using
      Matrix.trace_orthonormalProjMat X.mem_stiefelMatrixSet

@[simp]
theorem projMat_rank {m r : ℕ} (p : GrassmannQuot m r) : (projMat p).rank = r :=
  Quotient.inductionOn p fun X ↦ by
    rw [projMat_mk]
    have h1 : (X.1 * X.1ᵀ).rank ≤ r :=
      (Matrix.rank_mul_le_left X.1 X.1ᵀ).trans (by simpa using X.1.rank_le_card_width)
    have h2 : r ≤ (X.1 * X.1ᵀ).rank := by
      have hid : X.1ᵀ * (X.1 * X.1ᵀ) * X.1 = (1 : Matrix (Fin r) (Fin r) ℝ) := by
        calc X.1ᵀ * (X.1 * X.1ᵀ) * X.1 = (X.1ᵀ * X.1) * (X.1ᵀ * X.1) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [X.2, Matrix.mul_one]
      calc r = (1 : Matrix (Fin r) (Fin r) ℝ).rank := by simp
        _ = (X.1ᵀ * (X.1 * X.1ᵀ) * X.1).rank := by rw [hid]
        _ ≤ (X.1ᵀ * (X.1 * X.1ᵀ)).rank := Matrix.rank_mul_le_left _ X.1
        _ ≤ (X.1 * X.1ᵀ).rank := Matrix.rank_mul_le_right X.1ᵀ _
    exact le_antisymm h1 h2

/-- Injectivity of the orthogonal projector embedding `projMat`. -/
theorem projMat_injective {m r : ℕ} : Function.Injective (projMat (m := m) (r := r)) := by
  intro p q hpq
  refine Quotient.inductionOn₂ p q (fun X Y hXY ↦ Quotient.sound ?_) hpq
  obtain ⟨Q, hQ, hYXQ⟩ :=
    (Matrix.orthonormalProjMat_eq_iff_exists_mem_stiefelMatrixSet_mul Y.mem_stiefelMatrixSet).mp hXY
  have hQtQ : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  exact ⟨Q, (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mpr (mul_eq_one_comm.mp hQtQ), hYXQ⟩

@[simp]
theorem projMat_inj {m r : ℕ} {p q : GrassmannQuot m r} : projMat p = projMat q ↔ p = q :=
  projMat_injective.eq_iff

@[fun_prop]
theorem continuous_projMat {m r : ℕ} : Continuous (projMat (m := m) (r := r)) :=
  Continuous.quotient_lift
    (continuous_subtype_val.matrix_mul continuous_subtype_val.matrix_transpose)
    (fun _ _ h ↦ mul_transpose_eq_of_grassmannRel h)

/-- Column space $\mathrm{col}(X) \in \mathrm{Gr}_{\mathbb{R}}(r, \mathbb{R}^m)$ of $X \in
\mathrm{St}(m, r)$. -/
noncomputable def colSubspace {m r : ℕ} (X : StiefelElem m r) :
    Grassmannian ℝ r (EuclideanSpace ℝ (Fin m)) :=
  ⟨LinearMap.range X.1.toEuclideanLin, inferInstance, by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, X.isOrthonormalCols.rank_eq_card,
      Fintype.card_fin]⟩

@[simp, grind =]
theorem colSubspace_submodule {m r : ℕ} (X : StiefelElem m r) :
    (colSubspace X).submodule = LinearMap.range X.1.toEuclideanLin := rfl

lemma colSubspace_eq_of_grassmannRel {m r : ℕ} {X Y : StiefelElem m r}
    (h : GrassmannRel X Y) : colSubspace X = colSubspace Y := by
  rcases h with ⟨Q, hQ, hY⟩
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
  have hX : X.1 = Y.1 * Qᵀ := by rw [hY, Matrix.mul_assoc, hQQt, Matrix.mul_one]
  ext v
  simp only [colSubspace_submodule, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩; refine ⟨Qᵀ.toEuclideanLin u, ?_⟩; ext i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
      congrFun (congrArg (· *ᵥ u.ofLp) hX.symm) i
  · rintro ⟨u, rfl⟩; refine ⟨Q.toEuclideanLin u, ?_⟩; ext i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
      congrFun (congrArg (· *ᵥ u.ofLp) hY.symm) i

/-- Canonical Stiefel representative of an $r$-dimensional subspace
$W \in \mathrm{Gr}_{\mathbb{R}}(r, \mathbb{R}^m)$ formed from its standard orthonormal basis. -/
noncomputable def stiefelOfGrassmannian {m r : ℕ}
    (W : Grassmannian ℝ r (EuclideanSpace ℝ (Fin m))) : StiefelElem m r := by
  let b : OrthonormalBasis (Fin r) ℝ W.submodule :=
    (stdOrthonormalBasis ℝ W.submodule).reindex (finCongr W.finrank_submodule)
  refine ⟨Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin m)).ofLp i, ?_⟩
  ext j k; rw [Matrix.one_apply]
  have hinner : ∑ i : Fin m, (b j : EuclideanSpace ℝ (Fin m)).ofLp i *
      (b k : EuclideanSpace ℝ (Fin m)).ofLp i = ⟪b j, b k⟫_ℝ := by
    rw [Submodule.coe_inner]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal]

lemma colSubspace_stiefelOfGrassmannian {m r : ℕ}
    (W : Grassmannian ℝ r (EuclideanSpace ℝ (Fin m))) :
    colSubspace (stiefelOfGrassmannian W) = W := by
  let b : OrthonormalBasis (Fin r) ℝ W.submodule :=
    (stdOrthonormalBasis ℝ W.submodule).reindex (finCongr W.finrank_submodule)
  let X := stiefelOfGrassmannian W
  have hXcol : ∀ j : Fin r,
      X.1.toEuclideanLin (EuclideanSpace.single j 1) = (b j : EuclideanSpace ℝ (Fin m)) :=
    fun j ↦ by
      ext i
      simp [X, stiefelOfGrassmannian, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  refine Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)
  · rintro _ ⟨u, rfl⟩
    rw [show u = ∑ j : Fin r, u.ofLp j • EuclideanSpace.single j (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Submodule.sum_mem _ fun j _ ↦ by
      rw [map_smul, hXcol j]
      exact Submodule.smul_mem _ _ (b j).2
  · rw [colSubspace_submodule, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
      X.isOrthonormalCols.rank_eq_card, Fintype.card_fin, W.finrank_submodule]

private lemma starProjection_eq_of_submodule_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V : Submodule ℝ E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by subst h; rfl

/-- Canonical bijection $\mathrm{Gr}(m, r) \simeq \mathrm{Gr}_{\mathbb{R}}(r, \mathbb{R}^m)$. -/
noncomputable def equivGrassmannian (m r : ℕ) :
    GrassmannQuot m r ≃ Grassmannian ℝ r (EuclideanSpace ℝ (Fin m)) where
  toFun := Quotient.lift colSubspace fun _ _ h ↦ colSubspace_eq_of_grassmannRel h
  invFun W := ⟦stiefelOfGrassmannian W⟧
  left_inv p := Quotient.inductionOn p fun X ↦ by
    let Y := stiefelOfGrassmannian (colSubspace X)
    have hrange : LinearMap.range Y.1.toEuclideanLin = LinearMap.range X.1.toEuclideanLin :=
      congrArg Grassmannian.submodule (colSubspace_stiefelOfGrassmannian (colSubspace X))
    have hproj_lin : LinearMap.toContinuousLinearMap (Y.1 * Y.1ᵀ).toEuclideanLin =
        LinearMap.toContinuousLinearMap (X.1 * X.1ᵀ).toEuclideanLin := by
      rw [Y.isOrthonormalCols.toEuclideanLin_mul_transpose_eq_starProjection,
        X.isOrthonormalCols.toEuclideanLin_mul_transpose_eq_starProjection]
      exact starProjection_eq_of_submodule_eq hrange
    have hproj : Y.1 * Y.1ᵀ = X.1 * X.1ᵀ := by
      apply Matrix.toEuclideanLin.injective; ext u i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i)
        (ContinuousLinearMap.ext_iff.mp hproj_lin u)
    exact projMat_injective hproj
  right_inv W := colSubspace_stiefelOfGrassmannian W

@[simp, grind =]
theorem equivGrassmannian_mk {m r : ℕ} (X : StiefelElem m r) :
    equivGrassmannian m r ⟦X⟧ = colSubspace X := by
  exact Quotient.lift_mk (s := grassmannSetoid m r) colSubspace
    (fun _ _ h ↦ colSubspace_eq_of_grassmannRel h) X

/-! #### Horizontal Tangent Space, Projection, and Geodesic Lift -/

/-- Horizontal Grassmannian tangent space $T_X \mathrm{Gr}(m, r) = \{\Delta \mid X^\top \Delta =
0\}$. -/
def tangentSubspace {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) :
    Submodule ℝ (Matrix (Fin m) (Fin r) ℝ) where
  carrier := {Δ | Xᵀ * Δ = 0}
  zero_mem' := by simp
  add_mem' {Δ₁ Δ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢; rw [Matrix.mul_add, h₁, h₂, add_zero]
  smul_mem' c {Δ} hΔ := by
    rw [Set.mem_ofPred_eq] at hΔ ⊢; rw [Matrix.mul_smul, hΔ, smul_zero]

@[simp, grind =]
theorem mem_tangentSubspace_iff {m r : ℕ} {X Δ : Matrix (Fin m) (Fin r) ℝ} :
    Δ ∈ tangentSubspace X ↔ Xᵀ * Δ = 0 := Iff.rfl

theorem mem_tangentSubspace_iff_isInWeightedGrassmannTangent {m r : ℕ}
    {X Δ : Matrix (Fin m) (Fin r) ℝ} :
    Δ ∈ tangentSubspace X ↔
      WeightedStiefel.IsInWeightedGrassmannTangent (1 : Matrix (Fin m) (Fin m) ℝ) X Δ := by
  rw [mem_tangentSubspace_iff, WeightedStiefel.isInWeightedGrassmannTangent_iff, Matrix.mul_one]

/-- Orthogonal projection $\Pi_X(D) = (I_m - X X^\top) D$ onto $T_X \mathrm{Gr}(m, r)$. -/
def tangentProj {m r : ℕ} (X D : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  (1 - X * Xᵀ) * D

theorem tangentProj_def {m r : ℕ} (X D : Matrix (Fin m) (Fin r) ℝ) :
    tangentProj X D = (1 - X * Xᵀ) * D := rfl

theorem tangentProj_eq_sub {m r : ℕ} (X D : Matrix (Fin m) (Fin r) ℝ) :
    tangentProj X D = D - X * (Xᵀ * D) := by
  rw [tangentProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

@[simp]
theorem tangentProj_zero {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : tangentProj X 0 = 0 := by
  simp [tangentProj_def]

theorem tangentProj_add {m r : ℕ} (X D₁ D₂ : Matrix (Fin m) (Fin r) ℝ) :
    tangentProj X (D₁ + D₂) = tangentProj X D₁ + tangentProj X D₂ := by
  rw [tangentProj_def, Matrix.mul_add, ← tangentProj_def, ← tangentProj_def]

theorem tangentProj_smul {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) (c : ℝ)
    (D : Matrix (Fin m) (Fin r) ℝ) : tangentProj X (c • D) = c • tangentProj X D := by
  rw [tangentProj_def, Matrix.mul_smul, ← tangentProj_def]

theorem tangentProj_mem_tangentSubspace {m r : ℕ} {X : Matrix (Fin m) (Fin r) ℝ}
    (hX : Xᵀ * X = 1) (D : Matrix (Fin m) (Fin r) ℝ) :
    tangentProj X D ∈ tangentSubspace X := by
  rw [mem_tangentSubspace_iff, tangentProj_eq_sub, Matrix.mul_sub, ← Matrix.mul_assoc, hX,
    Matrix.one_mul, sub_self]

theorem tangentProj_eq_self_of_mem {m r : ℕ} {X Δ : Matrix (Fin m) (Fin r) ℝ}
    (hΔ : Δ ∈ tangentSubspace X) : tangentProj X Δ = Δ := by
  rw [tangentProj_eq_sub, mem_tangentSubspace_iff.mp hΔ, Matrix.mul_zero, sub_zero]

@[simp]
theorem tangentProj_idem {m r : ℕ} {X : Matrix (Fin m) (Fin r) ℝ}
    (hX : Xᵀ * X = 1) (D : Matrix (Fin m) (Fin r) ℝ) :
    tangentProj X (tangentProj X D) = tangentProj X D :=
  tangentProj_eq_self_of_mem (tangentProj_mem_tangentSubspace hX D)

theorem inner_tangentProj_left {m r : ℕ} (X D₁ D₂ : Matrix (Fin m) (Fin r) ℝ) :
    ⟪tangentProj X D₁, D₂⟫_ℝ = ⟪D₁, tangentProj X D₂⟫_ℝ := by
  have h1 : tangentProj X D₁ = WeightedStiefel.weightedGrassmannProj 1 X D₁ := by
    simp [tangentProj_def, WeightedStiefel.weightedGrassmannProj_def]
  have h2 : tangentProj X D₂ = WeightedStiefel.weightedGrassmannProj 1 X D₂ := by
    simp [tangentProj_def, WeightedStiefel.weightedGrassmannProj_def]
  rw [h1, h2, ← WeightedStiefel.weightedFrobInner_one, ← WeightedStiefel.weightedFrobInner_one]
  exact WeightedStiefel.weightedFrobInner_weightedGrassmannProj_left Matrix.isSymm_one X D₁ D₂

theorem tangentProj_mul_orthogonal {m r : ℕ} (X D : Matrix (Fin m) (Fin r) ℝ)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    tangentProj (X * Q) (D * Q) = tangentProj X D * Q := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
  have hproj : (X * Q) * (X * Q)ᵀ = X * Xᵀ := by
    calc (X * Q) * (X * Q)ᵀ = X * (Q * Qᵀ) * Xᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = X * Xᵀ := by rw [hQQt, Matrix.mul_one]
  rw [tangentProj_def, hproj, ← Matrix.mul_assoc, ← tangentProj_def]

/-- Genuine horizontal geodesic lift $\gamma_{X, D}(t) \in \mathrm{St}(m, r)$ starting at $X$ with
horizontal velocity $\Pi_X(D)$, built on `WeightedStiefel.stiefelExpCurve`. -/
noncomputable def geodesicLift {m r : ℕ} (X : StiefelElem m r)
    (D : Matrix (Fin m) (Fin r) ℝ) (t : ℝ) : StiefelElem m r :=
  ⟨WeightedStiefel.stiefelExpCurve 1 X.1 (tangentProj X.1 D) t, by
    have htan : WeightedStiefel.IsInWeightedGrassmannTangent 1 X.1 (tangentProj X.1 D) :=
      mem_tangentSubspace_iff_isInWeightedGrassmannTangent.mp
        (tangentProj_mem_tangentSubspace X.2 D)
    have hst := WeightedStiefel.isWeightedStiefel_stiefelExpCurve Matrix.isSymm_one
      X.isWeightedStiefel_one (htan.isInWeightedStiefelTangent Matrix.isSymm_one) t
    rwa [WeightedStiefel.isWeightedStiefel_iff, Matrix.mul_one] at hst⟩

theorem geodesicLift_val {m r : ℕ} (X : StiefelElem m r)
    (D : Matrix (Fin m) (Fin r) ℝ) (t : ℝ) :
    (geodesicLift X D t).1 = WeightedStiefel.stiefelExpCurve 1 X.1 (tangentProj X.1 D) t := rfl

theorem geodesicLift_val_eq_exp {m r : ℕ} (X : StiefelElem m r)
    (D : Matrix (Fin m) (Fin r) ℝ) (t : ℝ) :
    (geodesicLift X D t).1 =
      Matrix.fromCols X.1 (tangentProj X.1 D) *
        NormedSpace.exp (t • Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ)
          (-((tangentProj X.1 D)ᵀ * tangentProj X.1 D)) 1 0) *
        Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0 := by
  have htan : WeightedStiefel.IsInWeightedGrassmannTangent 1 X.1 (tangentProj X.1 D) :=
    mem_tangentSubspace_iff_isInWeightedGrassmannTangent.mp
      (tangentProj_mem_tangentSubspace X.2 D)
  rw [geodesicLift_val, WeightedStiefel.stiefelExpCurve_of_isInWeightedGrassmannTangent htan]
  simp only [Matrix.mul_one]

@[simp, grind =]
theorem geodesicLift_zero {m r : ℕ} (X : StiefelElem m r) (D : Matrix (Fin m) (Fin r) ℝ) :
    geodesicLift X D 0 = X := by ext; simp [geodesicLift_val]

@[simp]
theorem geodesicLift_zero_dir {m r : ℕ} (X : StiefelElem m r) (t : ℝ) :
    geodesicLift X 0 t = X := by
  ext; simp [geodesicLift_val, WeightedStiefel.stiefelExpCurve_zero_tangent]

theorem hasDerivAt_geodesicLift_zero {m r : ℕ} (X : StiefelElem m r)
    (D : Matrix (Fin m) (Fin r) ℝ) :
    HasDerivAt (fun t ↦ (geodesicLift X D t).1) (tangentProj X.1 D) 0 :=
  WeightedStiefel.hasDerivAt_stiefelExpCurve_zero 1 X.1 (tangentProj X.1 D)

theorem hasDerivAt_geodesicLift_zero_of_mem {m r : ℕ} (X : StiefelElem m r)
    {Δ : Matrix (Fin m) (Fin r) ℝ} (hΔ : Δ ∈ tangentSubspace X.1) :
    HasDerivAt (fun t ↦ (geodesicLift X Δ t).1) Δ 0 := by
  simpa only [tangentProj_eq_self_of_mem hΔ] using hasDerivAt_geodesicLift_zero X Δ

lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {f' : Matrix l m ℝ} {g' : Matrix m n ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  cases nonempty_fintype l; cases nonempty_fintype n
  let B : Matrix l m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
    (mulLinearMap ℝ (l := l) (m := m) (n := n) (A := ℝ)).mkContinuous₂ 1 fun A C ↦ by
      rw [one_mul]; exact Matrix.frobenius_norm_mul A C
  exact (B.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)).congr_deriv (add_comm _ _)

lemma hasDerivAt_matrix_diagonal {n : Type*} [Finite n] [DecidableEq n]
    {f : n → ℝ → ℝ} {f' : n → ℝ} {t : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ Matrix.diagonal fun i ↦ f i s) (Matrix.diagonal f') t := by
  cases nonempty_fintype n
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hf i).smul_const (Matrix.single i i (1 : ℝ))
  have hdiag (g : n → ℝ) : ∑ i : n, g i • Matrix.single i i (1 : ℝ) = Matrix.diagonal g := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_boole, Matrix.single_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hdiag _).symm))
    |>.congr_deriv (hdiag _)

/-- Ambient $m \times m$ skew-symmetric exponential representation of `geodesicLift`:
$\gamma_{X, D}(t) = \exp(t (\Pi_X(D) X^\top - X \Pi_X(D)^\top)) X$. -/
theorem geodesicLift_val_eq_exp_skew_mul {m r : ℕ} (X : StiefelElem m r)
    (D : Matrix (Fin m) (Fin r) ℝ) (t : ℝ) :
    (geodesicLift X D t).1 =
      NormedSpace.exp (t • (tangentProj X.1 D * X.1ᵀ - X.1 * (tangentProj X.1 D)ᵀ)) * X.1 := by
  let Δ := tangentProj X.1 D
  have hXΔ : X.1ᵀ * Δ = 0 := mem_tangentSubspace_iff.mp (tangentProj_mem_tangentSubspace X.2 D)
  have hΔX : Δᵀ * X.1 = 0 := by
    rw [← Matrix.transpose_transpose X.1, ← Matrix.transpose_mul, hXΔ, Matrix.transpose_zero]
  let J : Matrix (Fin m) (Fin r ⊕ Fin r) ℝ := Matrix.fromCols X.1 Δ
  let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 0 (-(Δᵀ * Δ)) 1 0
  let A : Matrix (Fin m) (Fin m) ℝ := Δ * X.1ᵀ - X.1 * Δᵀ
  have hAJ : A * J = J * B := by
    have hAX : A * X.1 = Δ := by
      calc (Δ * X.1ᵀ - X.1 * Δᵀ) * X.1 = Δ * (X.1ᵀ * X.1) - X.1 * (Δᵀ * X.1) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = Δ := by rw [X.2, hΔX, Matrix.mul_one, Matrix.mul_zero, sub_zero]
    have hAΔ : A * Δ = -(X.1 * (Δᵀ * Δ)) := by
      calc (Δ * X.1ᵀ - X.1 * Δᵀ) * Δ = Δ * (X.1ᵀ * Δ) - X.1 * (Δᵀ * Δ) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = -(X.1 * (Δᵀ * Δ)) := by rw [hXΔ, Matrix.mul_zero, zero_sub]
    ext i (j | j)
    · simpa [J, B, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks] using
        congrFun (congrFun hAX i) j
    · simpa [J, B, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_neg] using
        congrFun (congrFun hAΔ i) j
  have hconst : ∀ s : ℝ, HasDerivAt
      (fun u ↦ NormedSpace.exp (u • (-A)) * J * NormedSpace.exp (u • B)) 0 s := fun s ↦ by
    have hE : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
        (NormedSpace.exp (s • (-A)) * (-A)) s :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
    have h1 : HasDerivAt (fun u ↦ NormedSpace.exp (u • (-A)) * J)
        ((NormedSpace.exp (s • (-A)) * (-A)) * J) s := by
      have hmul := hasDerivAt_matrix_mul hE (hasDerivAt_const s J)
      rw [Matrix.mul_zero, add_zero] at hmul
      exact hmul
    refine (hasDerivAt_matrix_mul h1
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s)).congr_deriv ?_
    calc (NormedSpace.exp (s • (-A)) * (-A)) * J * NormedSpace.exp (s • B) +
          (NormedSpace.exp (s • (-A)) * J) * (B * NormedSpace.exp (s • B))
        = -(NormedSpace.exp (s • (-A)) * (A * J) * NormedSpace.exp (s • B)) +
            NormedSpace.exp (s • (-A)) * (J * B) * NormedSpace.exp (s • B) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hAJ, neg_add_cancel]
  have heq0 : NormedSpace.exp (t • (-A)) * J * NormedSpace.exp (t • B) = J := by
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one] using
      is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
        (fun s ↦ (hconst s).deriv) t 0
  have hinter : NormedSpace.exp (t • A) * J = J * NormedSpace.exp (t • B) := by
    have hexp_cancel : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
      rw [smul_neg, ← Matrix.exp_add_of_commute (t • A) (-(t • A)) (Commute.refl _).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]
    calc NormedSpace.exp (t • A) * J
        = NormedSpace.exp (t • A) * (NormedSpace.exp (t • (-A)) * J * NormedSpace.exp (t • B)) := by
          rw [heq0]
      _ = (NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A))) * J * NormedSpace.exp (t • B) := by
          simp only [Matrix.mul_assoc]
      _ = J * NormedSpace.exp (t • B) := by rw [hexp_cancel, Matrix.one_mul]
  have hJR : J * Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0 = X.1 := by
    simp [J, Matrix.fromCols_mul_fromRows]
  rw [geodesicLift_val_eq_exp]
  change J * NormedSpace.exp (t • B) * Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0 =
    NormedSpace.exp (t • A) * X.1
  rw [← hinter, Matrix.mul_assoc, hJR]

/-- Time-rescaling homogeneity $\gamma_{X, t D}(1) = \gamma_{X, D}(t)$ of `geodesicLift`. -/
theorem geodesicLift_smul_one {m r : ℕ} (X : StiefelElem m r)
    (D : Matrix (Fin m) (Fin r) ℝ) (t : ℝ) :
    geodesicLift X (t • D) 1 = geodesicLift X D t := by
  ext
  rw [geodesicLift_val_eq_exp_skew_mul, geodesicLift_val_eq_exp_skew_mul, one_smul,
    tangentProj_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_sub]

/-- First derivative of `geodesicLift X D` at arbitrary time $t \in \mathbb{R}$. -/
theorem hasDerivAt_geodesicLift {m r : ℕ} (X : StiefelElem m r)
    (D : Matrix (Fin m) (Fin r) ℝ) (t : ℝ) :
    let Δ := tangentProj X.1 D
    let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 0 (-(Δᵀ * Δ)) 1 0
    HasDerivAt (fun s ↦ (geodesicLift X D s).1)
      (Matrix.fromCols X.1 Δ * (B * NormedSpace.exp (t • B)) *
        Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0) t := by
  intro Δ B
  have h1 := hasDerivAt_matrix_mul (hasDerivAt_const t (Matrix.fromCols X.1 Δ))
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t)
  have h2 := hasDerivAt_matrix_mul h1
    (hasDerivAt_const t (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0))
  have hfun : (fun s ↦ (geodesicLift X D s).1) =
      fun s ↦ Matrix.fromCols X.1 Δ * NormedSpace.exp (s • B) *
        Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0 := by
    ext s i j; exact congrFun (congrFun (geodesicLift_val_eq_exp X D s) i) j
  rw [hfun]
  rw [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] at h2
  exact h2

/-- Second derivative of `geodesicLift X Δ` at $t = 0$ for $\Delta \in T_X \mathrm{Gr}(m, r)$:
$\left.\frac{d^2}{dt^2}\right|_{t=0} \gamma_{X, \Delta}(t) = - X (\Delta^\top \Delta)$. -/
theorem hasDerivAt_deriv_geodesicLift_zero {m r : ℕ} (X : StiefelElem m r)
    {Δ : Matrix (Fin m) (Fin r) ℝ} (hΔ : Δ ∈ tangentSubspace X.1) :
    HasDerivAt (deriv fun t ↦ (geodesicLift X Δ t).1) (-X.1 * (Δᵀ * Δ)) 0 := by
  have hproj : tangentProj X.1 Δ = Δ := tangentProj_eq_self_of_mem hΔ
  let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 0 (-(Δᵀ * Δ)) 1 0
  have hderiv_eq : (deriv fun s ↦ (geodesicLift X Δ s).1) = fun s ↦
      Matrix.fromCols X.1 Δ * (B * NormedSpace.exp (s • B)) *
        Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0 := by
    ext s i j
    have hd := hasDerivAt_geodesicLift X Δ s
    simp only [hproj] at hd
    exact congrFun (congrFun hd.deriv i) j
  rw [hderiv_eq]
  have hBexp := hasDerivAt_matrix_mul (hasDerivAt_const (0 : ℝ) B)
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B 0)
  have h1 := hasDerivAt_matrix_mul (hasDerivAt_const (0 : ℝ) (Matrix.fromCols X.1 Δ)) hBexp
  have h2 := hasDerivAt_matrix_mul h1
    (hasDerivAt_const (0 : ℝ) (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0))
  refine h2.congr_deriv ?_
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.zero_mul, zero_add,
    Matrix.mul_zero, add_zero]
  have hBB : B * B * Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0 =
      Matrix.fromRows (-(Δᵀ * Δ)) 0 := by
    simp only [B, Matrix.fromBlocks_multiply, Matrix.fromBlocks_mul_fromRows,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  rw [Matrix.mul_assoc (Matrix.fromCols X.1 Δ), hBB, Matrix.fromCols_mul_fromRows,
    Matrix.mul_neg, Matrix.mul_zero, add_zero, Matrix.neg_mul]

/-- Right $\mathrm{O}(r)$-equivariance of `geodesicLift`:
$\gamma_{X Q, D Q}(t) = \gamma_{X, D}(t) Q$ for all $Q \in \mathrm{O}(r)$. -/
theorem geodesicLift_mul_orthogonal {m r : ℕ} (X : StiefelElem m r)
    (D : Matrix (Fin m) (Fin r) ℝ) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (t : ℝ) :
    (geodesicLift (X.mulOrthogonal hQ) (D * Q) t).1 = (geodesicLift X D t).1 * Q := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
  have hΔQ : tangentProj (X.mulOrthogonal hQ).1 (D * Q) = tangentProj X.1 D * Q :=
    tangentProj_mul_orthogonal X.1 D hQ
  have hskew : (tangentProj X.1 D * Q) * (X.1 * Q)ᵀ - (X.1 * Q) * (tangentProj X.1 D * Q)ᵀ =
      tangentProj X.1 D * X.1ᵀ - X.1 * (tangentProj X.1 D)ᵀ := by
    simp only [Matrix.transpose_mul]
    calc tangentProj X.1 D * Q * (Qᵀ * X.1ᵀ) - X.1 * Q * (Qᵀ * (tangentProj X.1 D)ᵀ)
        = tangentProj X.1 D * (Q * Qᵀ) * X.1ᵀ - X.1 * (Q * Qᵀ) * (tangentProj X.1 D)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = tangentProj X.1 D * X.1ᵀ - X.1 * (tangentProj X.1 D)ᵀ := by
          rw [hQQt, Matrix.mul_one, Matrix.mul_one]
  rw [geodesicLift_val_eq_exp_skew_mul, geodesicLift_val_eq_exp_skew_mul]
  change NormedSpace.exp (t • (tangentProj (X.mulOrthogonal hQ).1 (D * Q) *
      (X.mulOrthogonal hQ).1ᵀ - (X.mulOrthogonal hQ).1 *
      (tangentProj (X.mulOrthogonal hQ).1 (D * Q))ᵀ)) * (X.mulOrthogonal hQ).1 =
    NormedSpace.exp (t • (tangentProj X.1 D * X.1ᵀ - X.1 * (tangentProj X.1 D)ᵀ)) * X.1 * Q
  rw [hΔQ, StiefelElem.val_mulOrthogonal, hskew, Matrix.mul_assoc]

@[simp]
theorem mk_geodesicLift_mul_orthogonal {m r : ℕ} (X : StiefelElem m r)
    (D : Matrix (Fin m) (Fin r) ℝ) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (t : ℝ) :
    (⟦geodesicLift (X.mulOrthogonal hQ) (D * Q) t⟧ : GrassmannQuot m r) =
      ⟦geodesicLift X D t⟧ :=
  Quotient.sound <| (equivalence_grassmannRel m r).symm
    ⟨Q, hQ, geodesicLift_mul_orthogonal X D hQ t⟩

/-! #### Riemannian Gradient and Hessian on `GrassmannQuot` -/

/-- Linear isometric equivalence $D \mapsto D Q$ on $\mathbb{R}^{m \times r}$ with respect to the
Frobenius norm for $Q \in \mathrm{O}(r)$. -/
noncomputable def rightMulOrthLIE {m r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ ≃ₗᵢ[ℝ] Matrix (Fin m) (Fin r) ℝ :=
  let _ : InnerProductSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusInnerProductSpace
  { toFun := fun D ↦ D * Q
    invFun := fun D ↦ D * Qᵀ
    map_add' := fun A B ↦ Matrix.add_mul A B Q
    map_smul' := fun c A ↦ Matrix.smul_mul c A Q
    left_inv := fun D ↦ by
      change (D * Q) * Qᵀ = D
      rw [Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ, Matrix.mul_one]
    right_inv := fun D ↦ by
      change (D * Qᵀ) * Q = D
      rw [Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ, Matrix.mul_one]
    norm_map' := fun D ↦ by
      have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
      have horth : Qᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr (by simpa using hQQt)
      simpa using horth.frobenius_norm_mul_transpose_right D }

@[simp]
theorem rightMulOrthLIE_apply {m r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (D : Matrix (Fin m) (Fin r) ℝ) :
    rightMulOrthLIE hQ D = D * Q := rfl

private lemma hasFDerivAt_geodesicLift_one_zero {m r : ℕ} (X : StiefelElem m r) :
    HasFDerivAt (fun D : Matrix (Fin m) (Fin r) ℝ ↦ (geodesicLift X D 1).1)
      ((LinearMap.mk (AddHom.mk (tangentProj X.1) (tangentProj_add X.1))
        (tangentProj_smul X.1)).toContinuousLinearMap) 0 := by
  let skewMap : Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := fun D ↦ tangentProj X.1 D * X.1ᵀ - X.1 * (tangentProj X.1 D)ᵀ
      map_add' := fun D₁ D₂ ↦ by
        simp only [tangentProj_add, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]; abel
      map_smul' := fun c D ↦ by
        simp only [tangentProj_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
          RingHom.id_apply, smul_sub] }
  let S : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    skewMap.toContinuousLinearMap
  let mulXLin := (mulLinearMap ℝ (l := Fin m) (m := Fin m) (n := Fin r) (A := ℝ)).flip X.1
  let mulX : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin r) ℝ :=
    mulXLin.toContinuousLinearMap
  have hexp : HasFDerivAt (fun D ↦ NormedSpace.exp (S D)) S 0 := by
    have h0 : HasFDerivAt NormedSpace.exp (1 : Matrix (Fin m) (Fin m) ℝ →L[ℝ] _) (S 0) := by
      rw [map_zero S]; exact hasFDerivAt_exp_zero
    exact (h0.comp 0 S.hasFDerivAt).congr_fderiv (ContinuousLinearMap.id_comp S)
  have hcomp : HasFDerivAt (fun D ↦ NormedSpace.exp (S D) * X.1) (mulX.comp S) 0 :=
    mulX.hasFDerivAt.comp 0 hexp
  have hf_eq : (fun D ↦ (geodesicLift X D 1).1) = fun D ↦ NormedSpace.exp (S D) * X.1 := by
    ext D i j; rw [geodesicLift_val_eq_exp_skew_mul, one_smul]; rfl
  rw [hf_eq]
  refine hcomp.congr_fderiv ?_
  ext D i j
  have hXD : X.1ᵀ * tangentProj X.1 D = 0 :=
    mem_tangentSubspace_iff.mp (tangentProj_mem_tangentSubspace X.2 D)
  have hDX : (tangentProj X.1 D)ᵀ * X.1 = 0 := by
    calc (tangentProj X.1 D)ᵀ * X.1 = (tangentProj X.1 D)ᵀ * X.1ᵀᵀ := by
          rw [Matrix.transpose_transpose]
      _ = (X.1ᵀ * tangentProj X.1 D)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 0 := by rw [hXD, Matrix.transpose_zero]
  have hval :
      (tangentProj X.1 D * X.1ᵀ - X.1 * (tangentProj X.1 D)ᵀ) * X.1 = tangentProj X.1 D := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, X.2, hDX, Matrix.mul_one,
      Matrix.mul_zero, sub_zero]
  exact congrFun (congrFun hval i) j

/-- Intrinsic Riemannian gradient $\mathrm{grad}\,f(X) \in \mathbb{R}^{m \times r}$ of a function
$f : \mathrm{Gr}(m, r) \to \mathbb{R}$ at a Stiefel representative $X$. -/
noncomputable def grassmannGrad {m r : ℕ} (f : GrassmannQuot m r → ℝ)
    (X : StiefelElem m r) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun D : Matrix (Fin m) (Fin r) ℝ ↦ f ⟦geodesicLift X D 1⟧) 0 (Matrix.single i j 1)

theorem grassmannGrad_apply {m r : ℕ} (f : GrassmannQuot m r → ℝ) (X : StiefelElem m r)
    (i : Fin m) (j : Fin r) :
    grassmannGrad f X i j =
      fderiv ℝ (fun D : Matrix (Fin m) (Fin r) ℝ ↦ f ⟦geodesicLift X D 1⟧) 0
        (Matrix.single i j 1) := rfl

theorem inner_grassmannGrad_eq_fderiv {m r : ℕ} (f : GrassmannQuot m r → ℝ)
    (X : StiefelElem m r) (D : Matrix (Fin m) (Fin r) ℝ) :
    ⟪grassmannGrad f X, D⟫_ℝ =
      fderiv ℝ (fun E : Matrix (Fin m) (Fin r) ℝ ↦ f ⟦geodesicLift X E 1⟧) 0 D := by
  have hD : D = ∑ i : Fin m, ∑ j : Fin r, D i j • Matrix.single i j (1 : ℝ) := by
    simp_rw [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single D
  conv_rhs => rw [hD]
  simp only [map_sum, map_smul, smul_eq_mul, ← grassmannGrad_apply]
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem grassmannGrad_apply_of_differentiableAt {m r : ℕ} {f : GrassmannQuot m r → ℝ}
    {X : StiefelElem m r}
    (hf : DifferentiableAt ℝ (fun E : Matrix (Fin m) (Fin r) ℝ ↦ f ⟦geodesicLift X E 1⟧) 0)
    (i : Fin m) (j : Fin r) :
    grassmannGrad f X i j = deriv (fun t ↦ f ⟦geodesicLift X (Matrix.single i j 1) t⟧) 0 := by
  have h1 : grassmannGrad f X i j = ⟪grassmannGrad f X, Matrix.single i j 1⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
        (fun h ↦ (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp
  have hlin : HasDerivAt (fun t : ℝ ↦ t • Matrix.single i j (1 : ℝ)) (Matrix.single i j 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i j 1) |>.congr_deriv (one_smul _ _)
  have hf0 : HasFDerivAt (fun E : Matrix (Fin m) (Fin r) ℝ ↦ f ⟦geodesicLift X E 1⟧)
      (fderiv ℝ (fun E ↦ f ⟦geodesicLift X E 1⟧) 0) ((0 : ℝ) • Matrix.single i j (1 : ℝ)) := by
    rw [zero_smul]
    exact hf.hasFDerivAt
  have hcomp : HasDerivAt
      ((fun E ↦ f ⟦geodesicLift X E 1⟧) ∘ fun t : ℝ ↦ t • Matrix.single i j (1 : ℝ))
      (fderiv ℝ (fun E ↦ f ⟦geodesicLift X E 1⟧) 0 (Matrix.single i j 1)) 0 :=
    hf0.comp_hasDerivAt 0 hlin
  have hcurve : ((fun E ↦ f ⟦geodesicLift X E 1⟧) ∘ fun t : ℝ ↦ t • Matrix.single i j (1 : ℝ)) =
      fun t : ℝ ↦ f ⟦geodesicLift X (Matrix.single i j 1) t⟧ := by
    ext t; exact congrArg (fun Z ↦ f ⟦Z⟧) (geodesicLift_smul_one X (Matrix.single i j 1) t)
  rw [h1, inner_grassmannGrad_eq_fderiv, ← hcomp.deriv, hcurve]

/-- Ambient $C^1$ characterization of `grassmannGrad` via horizontal projection of the Euclidean
gradient. -/
theorem grassmannGrad_eq_tangentProj_of_hasFDerivAt {m r : ℕ}
    {f : GrassmannQuot m r → ℝ} {F : Matrix (Fin m) (Fin r) ℝ → ℝ}
    {X : StiefelElem m r} {L : Matrix (Fin m) (Fin r) ℝ →L[ℝ] ℝ}
    {G : Matrix (Fin m) (Fin r) ℝ}
    (hrep : ∀ Z : StiefelElem m r, f ⟦Z⟧ = F Z.1)
    (hF : HasFDerivAt F L X.1)
    (hG : ∀ E : Matrix (Fin m) (Fin r) ℝ, ⟪G, E⟫_ℝ = L E) :
    grassmannGrad f X = tangentProj X.1 G ∧
    grassmannGrad f X ∈ tangentSubspace X.1 ∧
    (∀ Δ ∈ tangentSubspace X.1, ⟪grassmannGrad f X, Δ⟫_ℝ = L Δ) ∧
    (∀ Δ ∈ tangentSubspace X.1,
      ⟪grassmannGrad f X, Δ⟫_ℝ = deriv (fun t ↦ f ⟦geodesicLift X Δ t⟧) 0) := by
  let P : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin r) ℝ :=
    (LinearMap.mk (AddHom.mk (tangentProj X.1) (tangentProj_add X.1))
      (tangentProj_smul X.1)).toContinuousLinearMap
  have hpul : HasFDerivAt (fun E : Matrix (Fin m) (Fin r) ℝ ↦ f ⟦geodesicLift X E 1⟧)
      (L.comp P) 0 := by
    have hx0 : (geodesicLift X 0 1).1 = X.1 := by simp
    have hc := (hx0 ▸ hF).comp 0 (hasFDerivAt_geodesicLift_one_zero X)
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun E ↦ hrep _)
  have hgrad : grassmannGrad f X = tangentProj X.1 G := by
    let _ : InnerProductSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusInnerProductSpace
    apply @ext_inner_right ℝ _ _ _ Matrix.frobeniusInnerProductSpace _ _; intro E
    rw [inner_grassmannGrad_eq_fderiv, hpul.fderiv, ContinuousLinearMap.comp_apply,
      inner_tangentProj_left, hG]; rfl
  have hdir : ∀ D : Matrix (Fin m) (Fin r) ℝ,
      HasDerivAt (fun t ↦ f ⟦geodesicLift X D t⟧) (L (tangentProj X.1 D)) 0 := fun D ↦ by
    have hx0 : (geodesicLift X D 0).1 = X.1 := by simp
    exact ((hx0 ▸ hF).comp_hasDerivAt 0 (hasDerivAt_geodesicLift_zero X D)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ hrep _)
  refine ⟨hgrad, hgrad ▸ tangentProj_mem_tangentSubspace X.2 G, ?_, ?_⟩
  · intro Δ hΔ; rw [hgrad, inner_tangentProj_left, tangentProj_eq_self_of_mem hΔ, hG]
  · intro Δ hΔ
    have hd := (hdir Δ).deriv
    rw [tangentProj_eq_self_of_mem hΔ] at hd
    rw [hgrad, inner_tangentProj_left, tangentProj_eq_self_of_mem hΔ, hG, hd]

/-- Unconditional right $\mathrm{O}(r)$-equivariance of `grassmannGrad`:
$\mathrm{grad}\,f(X Q) = \mathrm{grad}\,f(X)\,Q$ for all $Q \in \mathrm{O}(r)$. -/
theorem grassmannGrad_mul_orthogonal {m r : ℕ} (f : GrassmannQuot m r → ℝ)
    (X : StiefelElem m r) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    grassmannGrad f (X.mulOrthogonal hQ) = grassmannGrad f X * Q := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ
  let QT_mem : Qᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mpr (by simpa using hQtQ)
  let L : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin r) ℝ :=
    (rightMulOrthLIE (m := m) QT_mem).toContinuousLinearMap
  let Linv : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin r) ℝ :=
    (rightMulOrthLIE (m := m) hQ).toContinuousLinearMap
  let g : Matrix (Fin m) (Fin r) ℝ → ℝ := fun E ↦ f ⟦geodesicLift X E 1⟧
  let h : Matrix (Fin m) (Fin r) ℝ → ℝ := fun D ↦ f ⟦geodesicLift (X.mulOrthogonal hQ) D 1⟧
  have hfun : h = g ∘ L := by
    ext D
    change f ⟦geodesicLift (X.mulOrthogonal hQ) D 1⟧ = f ⟦geodesicLift X (D * Qᵀ) 1⟧
    have hD : D = (D * Qᵀ) * Q := by rw [Matrix.mul_assoc, hQtQ, Matrix.mul_one]
    conv_lhs => rw [hD]
    exact congrArg f (mk_geodesicLift_mul_orthogonal X (D * Qᵀ) hQ 1)
  have hinv : g = h ∘ Linv := by
    ext E
    change f ⟦geodesicLift X E 1⟧ = f ⟦geodesicLift (X.mulOrthogonal hQ) (E * Q) 1⟧
    exact (congrArg f (mk_geodesicLift_mul_orthogonal X E hQ 1)).symm
  have hfderiv : fderiv ℝ h 0 = (fderiv ℝ g 0).comp L := by
    by_cases hg : DifferentiableAt ℝ g 0
    · have hL0 : L 0 = 0 := map_zero L
      have hg' : HasFDerivAt g (fderiv ℝ g 0) (L 0) := by rw [hL0]; exact hg.hasFDerivAt
      have hc := hg'.comp 0 L.hasFDerivAt
      rw [hfun]
      exact hc.fderiv
    · have hh : ¬ DifferentiableAt ℝ h 0 := by
        intro hh0
        have hLinv0 : Linv 0 = 0 := map_zero Linv
        have hc : DifferentiableAt ℝ (h ∘ Linv) 0 :=
          (hLinv0 ▸ hh0).comp 0 Linv.differentiableAt
        rw [← hinv] at hc
        exact hg hc
      rw [fderiv_zero_of_not_differentiableAt hh, fderiv_zero_of_not_differentiableAt hg,
        ContinuousLinearMap.zero_comp]
  let _ : InnerProductSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusInnerProductSpace
  apply @ext_inner_right ℝ _ _ _ Matrix.frobeniusInnerProductSpace _ _; intro D
  rw [inner_grassmannGrad_eq_fderiv]
  change fderiv ℝ h 0 D = ⟪grassmannGrad f X * Q, D⟫_ℝ
  rw [hfderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ g 0 (D * Qᵀ) = ⟪grassmannGrad f X * Q, D⟫_ℝ
  rw [← inner_grassmannGrad_eq_fderiv]
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Qᵀ, Matrix.mul_assoc]

@[simp]
theorem norm_grassmannGrad_mul_orthogonal {m r : ℕ} (f : GrassmannQuot m r → ℝ)
    (X : StiefelElem m r) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    ‖grassmannGrad f (X.mulOrthogonal hQ)‖ = ‖grassmannGrad f X‖ := by
  rw [grassmannGrad_mul_orthogonal f X hQ, ← rightMulOrthLIE_apply hQ]
  exact (rightMulOrthLIE hQ).norm_map (grassmannGrad f X)

/-- Intrinsic Riemannian Hessian quadratic form $\mathrm{hess}\,f(X)[D, D] =
\left.\frac{d^2}{dt^2}\right|_{t=0} f([\gamma_{X, D}(t)])$ along the horizontal geodesic lift. -/
noncomputable def grassmannHess {m r : ℕ} (f : GrassmannQuot m r → ℝ)
    (X : StiefelElem m r) (D : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  deriv (deriv (fun t ↦ f ⟦geodesicLift X D t⟧)) 0

theorem grassmannHess_def {m r : ℕ} (f : GrassmannQuot m r → ℝ)
    (X : StiefelElem m r) (D : Matrix (Fin m) (Fin r) ℝ) :
    grassmannHess f X D = deriv (deriv (fun t ↦ f ⟦geodesicLift X D t⟧)) 0 := rfl

theorem grassmannHess_mul_orthogonal {m r : ℕ} (f : GrassmannQuot m r → ℝ)
    (X : StiefelElem m r) (D : Matrix (Fin m) (Fin r) ℝ)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    grassmannHess f (X.mulOrthogonal hQ) (D * Q) = grassmannHess f X D := by
  simp only [grassmannHess_def, mk_geodesicLift_mul_orthogonal X D hQ]

end StiefelAndGrassmann

end Papers.arxiv_2102_00937
