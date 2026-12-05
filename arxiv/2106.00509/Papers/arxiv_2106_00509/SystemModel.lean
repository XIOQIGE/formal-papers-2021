module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Sun, Liantao Wu, Zhi Wang, "Towards
   Efficient Compressive Data Collection in the Internet of Things", arXiv:2106.00509 (v1),
   https://arxiv.org/abs/2106.00509. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.LinearAlgebra.Matrix.Orthogonal

/-!
# System Model, Compressive Sensing Recovery, and $\mathbf{\Psi}$-RIP (`arXiv:2106.00509v1`)

Formalization of the compressive IoT data-collection system model, lossy-channel selection matrix,
sparse recovery optimization problems, relative recovery error, and $\mathbf{\Psi}$-Restricted
Isometry Property ($\mathbf{\Psi}$-RIP) equivalence from Peng Sun, Liantao Wu, and Zhi Wang,
*Towards Efficient Compressive Data Collection in the Internet of Things* (`arXiv:2106.00509v1`).

## Main declarations

- Lossy transmission selection matrix: `lossySelectionMatrix`, `lossySelectionMatrix_def`,
  `lossySelectionMatrix_apply`, `lossySelectionMatrix_row_sum`,
  `lossySelectionMatrix_col_sum_le_one`, `lossySelectionMatrix_mulVec`,
  `lossySelectionMatrix_mul_eq_submatrix`, `vecL2NormSq_lossySelectionMatrix_mulVec_le`.
- $4 \times 7$ lossy transmission witness: `exampleSelectionIndex`, `exampleSelectionIndex_def`,
  `exampleSelectionIndex_apply`, `exampleLossySelectionMatrix`,
  `exampleLossySelectionMatrix_def`, `exampleLossySelectionMatrix_apply`,
  `exampleSelectionIndex_injective`, `exampleLossySelectionMatrix_eq`,
  `exampleLossySelectionMatrix_entries`.
- Source coding and lossy channel forward model: `sourceCodedSignal`, `sourceCodedSignal_def`,
  `sourceCodedSignal_apply`, `equivalentProjectionMatrix`, `equivalentProjectionMatrix_def`,
  `equivalentProjectionMatrix_apply`, `equivalentSensingMatrix`, `equivalentSensingMatrix_def`,
  `equivalentSensingMatrix_apply`, `equivalentSensingMatrix_eq_mul`, `receivedMeasurement`,
  `receivedMeasurement_def`, `receivedMeasurement_apply`, `receivedMeasurement_chain`,
  `receivedMeasurement_eq_equivalentSensingMulVec`.
- Sparsity norm, $\ell_0$/$\ell_1$ recovery problems, and relative recovery error: `l0Norm`,
  `l0Norm_def`, `l0Norm_zero`, `isSparseVec_iff_l0Norm_le`, `IsL0MinSolution`,
  `isL0MinSolution_def`, `isL0MinSolution_iff`, `IsL1MinSolution`, `isL1MinSolution_def`,
  `isL1MinSolution_iff`, `relativeRecoveryError`, `relativeRecoveryError_def`,
  `relativeRecoveryError_zero`, `relativeRecoveryError_of_ne_zero`,
  `relativeRecoveryError_nonneg`, `relativeRecoveryError_self`.
- $\mathbf{\Psi}$-RIP and exact recovery bridges: `IsPsiRestrictedIsometry`,
  `isPsiRestrictedIsometry_def`, `isPsiRestrictedIsometry_iff`,
  `isPsiRestrictedIsometry_iff_l0Norm_conjTranspose`, `isPsiRestrictedIsometry_iff_mul`,
  `l0Min_exact_recovery_of_isRestrictedIsometry`, `l1Min_exact_recovery_of_isRestrictedIsometry`,
  `psiRestrictedIsometry_l1Min_exact_recovery`.

## Source correspondence

Corresponds to `globecom21.tex` (`arXiv:2106.00509v1`):
- Section 2 (``):
  - `` (Eq. 1): `sourceCodedSignal`.
  - `` (Eq. 2): `equivalentProjectionMatrix`, `equivalentSensingMatrix`,
    `receivedMeasurement`, `receivedMeasurement_chain`,
    `receivedMeasurement_eq_equivalentSensingMulVec`.
  - `` (Eq. 3): `lossySelectionMatrix` and its row-sum, column-sum, matrix-vector,
    submatrix, and $\ell_2$-contraction theorems.
  - `` (Eq. 4): `exampleSelectionIndex`, `exampleLossySelectionMatrix`,
    `exampleSelectionIndex_injective`, `exampleLossySelectionMatrix_eq`,
    `exampleLossySelectionMatrix_entries`.
  - `` (Eq. 5): `l0Norm`, `IsL0MinSolution`,
    `l0Min_exact_recovery_of_isRestrictedIsometry`.
  - `` (Eq. 6): `IsL1MinSolution`, `l1Min_exact_recovery_of_isRestrictedIsometry`.
  - Signal recovery error (Section 2.2): `relativeRecoveryError`.
- Section 3.2 (``, Eqs. 9–10):
  - `IsPsiRestrictedIsometry`, `isPsiRestrictedIsometry_iff_l0Norm_conjTranspose`,
    `isPsiRestrictedIsometry_iff_mul`, `psiRestrictedIsometry_l1Min_exact_recovery`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_00509

open scoped Matrix
open PaperLib

/-! ### 1. Lossy transmission binary selection matrix -/

section LossySelectionMatrix

/-- Binary lossy-channel selection matrix $\mathbf{\Phi}_r \in \mathbb{R}^{M \times M_s}$
determined by the received sample index map $J : \mathrm{Fin}\,M \to \mathrm{Fin}\,M_s$, with
entry $(i, j)$ equal to $1$ when $j = J(i)$ and $0$ otherwise. -/
def lossySelectionMatrix {M M_s : ℕ} (J : Fin M → Fin M_s) : Matrix (Fin M) (Fin M_s) ℝ :=
  Matrix.of fun i j ↦ if j = J i then (1 : ℝ) else 0

/-- Definitional unfolding of `lossySelectionMatrix`. -/
lemma lossySelectionMatrix_def {M M_s : ℕ} (J : Fin M → Fin M_s) :
    lossySelectionMatrix J = Matrix.of fun i j ↦ if j = J i then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
lemma lossySelectionMatrix_apply {M M_s : ℕ} (J : Fin M → Fin M_s) (i : Fin M) (j : Fin M_s) :
    lossySelectionMatrix J i j = if j = J i then (1 : ℝ) else 0 := by rfl

/-- Every row of `lossySelectionMatrix` contains a single `1` and sums to `1`. -/
theorem lossySelectionMatrix_row_sum {M M_s : ℕ} (J : Fin M → Fin M_s) (i : Fin M) :
    ∑ j : Fin M_s, lossySelectionMatrix J i j = 1 := by
  simp [Finset.sum_ite_eq']

/-- When the index map $J$ is injective, every column of `lossySelectionMatrix` contains at most
one `1` and has sum at most `1`. -/
theorem lossySelectionMatrix_col_sum_le_one {M M_s : ℕ} {J : Fin M → Fin M_s}
    (hJ : Function.Injective J) (j : Fin M_s) :
    ∑ i : Fin M, lossySelectionMatrix J i j ≤ 1 := by
  have hcard : (Finset.univ.filter fun i : Fin M ↦ j = J i).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hJ (ha.symm.trans hb)
  have hsum : ∑ i : Fin M, lossySelectionMatrix J i j =
      ((Finset.univ.filter fun i : Fin M ↦ j = J i).card : ℝ) := by
    simp
  rw [hsum]
  exact_mod_cast hcard

/-- Action of `lossySelectionMatrix J` on a vector selects the entries indexed by $J$. -/
theorem lossySelectionMatrix_mulVec {M M_s : ℕ} (J : Fin M → Fin M_s) (x : Fin M_s → ℝ)
    (i : Fin M) : (lossySelectionMatrix J *ᵥ x) i = x (J i) := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_ite_eq']

/-- Left-multiplication by `lossySelectionMatrix J` extracts the row submatrix indexed by $J$. -/
theorem lossySelectionMatrix_mul_eq_submatrix {M M_s N : ℕ} (J : Fin M → Fin M_s)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) :
    lossySelectionMatrix J * Φ_s = Φ_s.submatrix J id := by
  ext i k
  simp [Matrix.mul_apply, Finset.sum_ite_eq']

/-- For an injective index map $J$, left-multiplication by `lossySelectionMatrix J` does not
increase squared Euclidean norm. -/
theorem vecL2NormSq_lossySelectionMatrix_mulVec_le {M M_s : ℕ} {J : Fin M → Fin M_s}
    (hJ : Function.Injective J) (x : Fin M_s → ℝ) :
    Matrix.vecL2NormSq (lossySelectionMatrix J *ᵥ x) ≤ Matrix.vecL2NormSq x := by
  rw [Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def]
  simp_rw [lossySelectionMatrix_mulVec]
  rw [← Finset.sum_image (f := fun j : Fin M_s ↦ x j ^ 2) hJ.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (x j)

end LossySelectionMatrix

/-! ### 2. $4 \times 7$ lossy transmission example -/

section LossyExample

/-- Zero-indexed reception sequence `![0, 1, 4, 6]` corresponding to receiving samples
$1, 2, 5, 7$ out of $7$ transmitted samples. -/
def exampleSelectionIndex : Fin 4 → Fin 7 := ![0, 1, 4, 6]

/-- Definitional unfolding of `exampleSelectionIndex`. -/
lemma exampleSelectionIndex_def : exampleSelectionIndex = ![0, 1, 4, 6] := by rfl

@[simp, grind =]
lemma exampleSelectionIndex_apply (i : Fin 4) :
    exampleSelectionIndex i = (![0, 1, 4, 6] : Fin 4 → Fin 7) i := by rfl

/-- Explicit $4 \times 7$ binary lossy selection matrix corresponding to receiving $4$ out of
$7$ transmitted samples at zero-based indices $0, 1, 4, 6$. -/
def exampleLossySelectionMatrix : Matrix (Fin 4) (Fin 7) ℝ :=
  lossySelectionMatrix exampleSelectionIndex

/-- Definitional unfolding of `exampleLossySelectionMatrix`. -/
lemma exampleLossySelectionMatrix_def :
    exampleLossySelectionMatrix = lossySelectionMatrix exampleSelectionIndex := by rfl

@[simp, grind =]
lemma exampleLossySelectionMatrix_apply (i : Fin 4) (j : Fin 7) :
    exampleLossySelectionMatrix i j =
      if j = (![0, 1, 4, 6] : Fin 4 → Fin 7) i then (1 : ℝ) else 0 := by
  rw [exampleLossySelectionMatrix_def, lossySelectionMatrix_apply, exampleSelectionIndex_apply]

/-- Injectivity of `exampleSelectionIndex`. -/
theorem exampleSelectionIndex_injective : Function.Injective exampleSelectionIndex := by
  intro i₁ i₂ h
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all

/-- Full entrywise matrix identity for the $4 \times 7$ binary lossy selection matrix. -/
theorem exampleLossySelectionMatrix_eq :
    exampleLossySelectionMatrix = Matrix.of
      ![![(1 : ℝ), 0, 0, 0, 0, 0, 0],
        ![0, 1, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 0, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Verification of the active entries `(0, 0)`, `(1, 1)`, `(2, 4)`, `(3, 6)`, unit row sums,
and bounded column sums of `exampleLossySelectionMatrix`. -/
theorem exampleLossySelectionMatrix_entries :
    exampleLossySelectionMatrix 0 0 = 1 ∧
    exampleLossySelectionMatrix 1 1 = 1 ∧
    exampleLossySelectionMatrix 2 4 = 1 ∧
    exampleLossySelectionMatrix 3 6 = 1 ∧
    (∀ i : Fin 4, ∑ j : Fin 7, exampleLossySelectionMatrix i j = 1) ∧
    (∀ j : Fin 7, ∑ i : Fin 4, exampleLossySelectionMatrix i j ≤ 1) := by
  refine ⟨by simp, by simp, by simp, by simp, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [exampleLossySelectionMatrix_def]
    exact lossySelectionMatrix_row_sum exampleSelectionIndex i
  · rw [exampleLossySelectionMatrix_def]
    exact lossySelectionMatrix_col_sum_le_one exampleSelectionIndex_injective j

end LossyExample

/-! ### 3. Compressive source coding and lossy channel forward model -/

section ForwardModel

/-- Compressive source-coded signal $\mathbf{x}_s = \mathbf{\Phi}_s \mathbf{x}$ generated at
the sensor node prior to transmission. -/
def sourceCodedSignal {M_s N : ℕ} (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (x : Fin N → ℝ) :
    Fin M_s → ℝ :=
  Φ_s *ᵥ x

/-- Definitional unfolding of `sourceCodedSignal`. -/
lemma sourceCodedSignal_def {M_s N : ℕ} (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (x : Fin N → ℝ) :
    sourceCodedSignal Φ_s x = Φ_s *ᵥ x := by rfl

@[simp, grind =]
lemma sourceCodedSignal_apply {M_s N : ℕ} (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (x : Fin N → ℝ)
    (i : Fin M_s) : sourceCodedSignal Φ_s x i = (Φ_s *ᵥ x) i := by rfl

/-- Equivalent projection matrix $\mathbf{\Phi} = \mathbf{\Phi}_r \mathbf{\Phi}_s$ combining
source coding at the sensor node and lossy transmission to the fusion center. -/
def equivalentProjectionMatrix {M M_s N : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  Φ_r * Φ_s

/-- Definitional unfolding of `equivalentProjectionMatrix`. -/
lemma equivalentProjectionMatrix_def {M M_s N : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) :
    equivalentProjectionMatrix Φ_r Φ_s = Φ_r * Φ_s := by rfl

@[simp, grind =]
lemma equivalentProjectionMatrix_apply {M M_s N : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (i : Fin M) (j : Fin N) :
    equivalentProjectionMatrix Φ_r Φ_s i j = (Φ_r * Φ_s) i j := by rfl

/-- Equivalent sensing matrix
$\mathbf{A} = (\mathbf{\Phi}_r \mathbf{\Phi}_s) \mathbf{\Psi}$ mapping transform coefficients
$\mathbf{s}$ to received measurements $\mathbf{y}$. -/
def equivalentSensingMatrix {M M_s N K_dim : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (Ψ : Matrix (Fin N) (Fin K_dim) ℝ) :
    Matrix (Fin M) (Fin K_dim) ℝ :=
  (Φ_r * Φ_s) * Ψ

/-- Definitional unfolding of `equivalentSensingMatrix`. -/
lemma equivalentSensingMatrix_def {M M_s N K_dim : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (Ψ : Matrix (Fin N) (Fin K_dim) ℝ) :
    equivalentSensingMatrix Φ_r Φ_s Ψ = (Φ_r * Φ_s) * Ψ := by rfl

@[simp, grind =]
lemma equivalentSensingMatrix_apply {M M_s N K_dim : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (Ψ : Matrix (Fin N) (Fin K_dim) ℝ)
    (i : Fin M) (k : Fin K_dim) :
    equivalentSensingMatrix Φ_r Φ_s Ψ i k = ((Φ_r * Φ_s) * Ψ) i k := by rfl

/-- Factorization $\mathbf{A} = \mathbf{\Phi} \mathbf{\Psi}$ of `equivalentSensingMatrix` through
`equivalentProjectionMatrix`. -/
theorem equivalentSensingMatrix_eq_mul {M M_s N K_dim : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (Ψ : Matrix (Fin N) (Fin K_dim) ℝ) :
    equivalentSensingMatrix Φ_r Φ_s Ψ = equivalentProjectionMatrix Φ_r Φ_s * Ψ := by rfl

/-- Received measurement vector
$\mathbf{y} = \mathbf{\Phi}_r (\mathbf{\Phi}_s (\mathbf{\Psi} \mathbf{s}))$ observed at the
fusion center after compressive source coding and lossy channel transmission. -/
def receivedMeasurement {M M_s N K_dim : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (Ψ : Matrix (Fin N) (Fin K_dim) ℝ)
    (s : Fin K_dim → ℝ) : Fin M → ℝ :=
  Φ_r *ᵥ (Φ_s *ᵥ (Ψ *ᵥ s))

/-- Definitional unfolding of `receivedMeasurement`. -/
lemma receivedMeasurement_def {M M_s N K_dim : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (Ψ : Matrix (Fin N) (Fin K_dim) ℝ)
    (s : Fin K_dim → ℝ) :
    receivedMeasurement Φ_r Φ_s Ψ s = Φ_r *ᵥ (Φ_s *ᵥ (Ψ *ᵥ s)) := by rfl

@[simp, grind =]
lemma receivedMeasurement_apply {M M_s N K_dim : ℕ} (Φ_r : Matrix (Fin M) (Fin M_s) ℝ)
    (Φ_s : Matrix (Fin M_s) (Fin N) ℝ) (Ψ : Matrix (Fin N) (Fin K_dim) ℝ)
    (s : Fin K_dim → ℝ) (i : Fin M) :
    receivedMeasurement Φ_r Φ_s Ψ s i = (Φ_r *ᵥ (Φ_s *ᵥ (Ψ *ᵥ s))) i := by rfl

/-- Associativity of the forward model: the received measurement vector equals the action of
the equivalent sensing matrix $\mathbf{A} = (\mathbf{\Phi}_r \mathbf{\Phi}_s) \mathbf{\Psi}$
on $\mathbf{s}$. -/
theorem receivedMeasurement_eq_equivalentSensingMulVec {M M_s N K_dim : ℕ}
    (Φ_r : Matrix (Fin M) (Fin M_s) ℝ) (Φ_s : Matrix (Fin M_s) (Fin N) ℝ)
    (Ψ : Matrix (Fin N) (Fin K_dim) ℝ) (s : Fin K_dim → ℝ) :
    receivedMeasurement Φ_r Φ_s Ψ s = ((Φ_r * Φ_s) * Ψ) *ᵥ s := by
  rw [receivedMeasurement_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Complete chain of equalities
$\mathbf{y} = \mathbf{\Phi}_r \mathbf{x}_s = \mathbf{\Phi} \mathbf{x} = \mathbf{A} \mathbf{s}$
for $\mathbf{x} = \mathbf{\Psi} \mathbf{s}$ and $\mathbf{x}_s = \mathbf{\Phi}_s \mathbf{x}$. -/
theorem receivedMeasurement_chain {M M_s N K_dim : ℕ}
    (Φ_r : Matrix (Fin M) (Fin M_s) ℝ) (Φ_s : Matrix (Fin M_s) (Fin N) ℝ)
    (Ψ : Matrix (Fin N) (Fin K_dim) ℝ) (s : Fin K_dim → ℝ) :
    receivedMeasurement Φ_r Φ_s Ψ s = Φ_r *ᵥ sourceCodedSignal Φ_s (Ψ *ᵥ s) ∧
    receivedMeasurement Φ_r Φ_s Ψ s = equivalentProjectionMatrix Φ_r Φ_s *ᵥ (Ψ *ᵥ s) ∧
    receivedMeasurement Φ_r Φ_s Ψ s = equivalentSensingMatrix Φ_r Φ_s Ψ *ᵥ s := by
  refine ⟨by rw [receivedMeasurement_def, sourceCodedSignal_def], ?_, ?_⟩
  · rw [receivedMeasurement_def, equivalentProjectionMatrix_def, Matrix.mulVec_mulVec]
  · rw [equivalentSensingMatrix_def]
    exact receivedMeasurement_eq_equivalentSensingMulVec Φ_r Φ_s Ψ s

end ForwardModel

/-! ### 4. Sparsity norm, $\ell_0$/$\ell_1$ recovery problems, and relative recovery error -/

section RecoveryProblems

/-- The $\ell_0$ pseudo-norm $\|s\|_0$, counting the number of nonzero entries of $s$. -/
noncomputable def l0Norm {n : Type*} [Fintype n] (s : n → ℝ) : ℕ :=
  (Matrix.sparseSupport s).card

/-- Definitional unfolding of `l0Norm`. -/
lemma l0Norm_def {n : Type*} [Fintype n] (s : n → ℝ) :
    l0Norm s = (Matrix.sparseSupport s).card := by rfl

@[simp, grind =]
lemma l0Norm_zero {n : Type*} [Fintype n] : l0Norm (0 : n → ℝ) = 0 := by
  rw [l0Norm_def, Matrix.sparseSupport_zero, Finset.card_empty]

/-- A vector is $K$-sparse if and only if its $\ell_0$ pseudo-norm is at most $K$. -/
theorem isSparseVec_iff_l0Norm_le {n : Type*} [Fintype n] {K : ℕ} {s : n → ℝ} :
    Matrix.IsSparseVec K s ↔ l0Norm s ≤ K := by
  rw [l0Norm_def, Matrix.isSparseVec_iff_card_sparseSupport_le]

/-- Predicate asserting that $\hat{\mathbf{s}}$ solves the $\ell_0$-minimization problem
$\min_{\mathbf{s}} \|\mathbf{s}\|_0$ subject to $\mathbf{A}\mathbf{s} = \mathbf{y}$. -/
def IsL0MinSolution {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ)
    (sHat : Fin N → ℝ) : Prop :=
  A *ᵥ sHat = y ∧ ∀ s : Fin N → ℝ, A *ᵥ s = y → l0Norm sHat ≤ l0Norm s

/-- Definitional unfolding of `IsL0MinSolution`. -/
lemma isL0MinSolution_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ)
    (sHat : Fin N → ℝ) :
    IsL0MinSolution A y sHat =
      (A *ᵥ sHat = y ∧ ∀ s : Fin N → ℝ, A *ᵥ s = y → l0Norm sHat ≤ l0Norm s) := by rfl

@[simp, grind =]
lemma isL0MinSolution_iff {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ} {y : Fin M → ℝ}
    {sHat : Fin N → ℝ} :
    IsL0MinSolution A y sHat ↔
      A *ᵥ sHat = y ∧ ∀ s : Fin N → ℝ, A *ᵥ s = y → l0Norm sHat ≤ l0Norm s := by
  rw [isL0MinSolution_def]

/-- Predicate asserting that $\hat{\mathbf{s}}$ solves the basis pursuit
($\ell_1$-minimization) problem $\min_{\mathbf{s}} \|\mathbf{s}\|_1$ subject to
$\mathbf{A}\mathbf{s} = \mathbf{y}$. -/
def IsL1MinSolution {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ)
    (sHat : Fin N → ℝ) : Prop :=
  A *ᵥ sHat = y ∧
    ∀ s : Fin N → ℝ, A *ᵥ s = y → Matrix.vecL1Norm sHat ≤ Matrix.vecL1Norm s

/-- Definitional unfolding of `IsL1MinSolution`. -/
lemma isL1MinSolution_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ)
    (sHat : Fin N → ℝ) :
    IsL1MinSolution A y sHat =
      (A *ᵥ sHat = y ∧
        ∀ s : Fin N → ℝ, A *ᵥ s = y → Matrix.vecL1Norm sHat ≤ Matrix.vecL1Norm s) := by rfl

@[simp, grind =]
lemma isL1MinSolution_iff {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ} {y : Fin M → ℝ}
    {sHat : Fin N → ℝ} :
    IsL1MinSolution A y sHat ↔
      A *ᵥ sHat = y ∧
        ∀ s : Fin N → ℝ, A *ᵥ s = y → Matrix.vecL1Norm sHat ≤ Matrix.vecL1Norm s := by
  rw [isL1MinSolution_def]

/-- Relative Euclidean signal recovery error
$\|\mathbf{x} - \hat{\mathbf{x}}\|_2 / \|\mathbf{x}\|_2$, defaulting to `0` when
$\|\mathbf{x}\|_2 = 0$. -/
noncomputable def relativeRecoveryError {N : Type*} [Fintype N] (x xHat : N → ℝ) : ℝ :=
  if Matrix.vecL2Norm x = 0 then 0 else Matrix.vecL2Norm (x - xHat) / Matrix.vecL2Norm x

/-- Definitional unfolding of `relativeRecoveryError`. -/
lemma relativeRecoveryError_def {N : Type*} [Fintype N] (x xHat : N → ℝ) :
    relativeRecoveryError x xHat =
      if Matrix.vecL2Norm x = 0 then 0
      else Matrix.vecL2Norm (x - xHat) / Matrix.vecL2Norm x := by rfl

@[simp, grind =]
lemma relativeRecoveryError_zero {N : Type*} [Fintype N] (xHat : N → ℝ) :
    relativeRecoveryError (0 : N → ℝ) xHat = 0 := by
  rw [relativeRecoveryError_def, Matrix.vecL2Norm_zero]
  simp

/-- Relative recovery error for a nonzero reference signal equals
$\|\mathbf{x} - \hat{\mathbf{x}}\|_2 / \|\mathbf{x}\|_2$. -/
lemma relativeRecoveryError_of_ne_zero {N : Type*} [Fintype N] {x : N → ℝ} (hx : x ≠ 0)
    (xHat : N → ℝ) :
    relativeRecoveryError x xHat = Matrix.vecL2Norm (x - xHat) / Matrix.vecL2Norm x := by
  rw [relativeRecoveryError_def, ite_eq_right]
  intro h
  exact absurd (Matrix.vecL2Norm_eq_zero_iff.mp h) hx

/-- Relative recovery error is always nonnegative. -/
lemma relativeRecoveryError_nonneg {N : Type*} [Fintype N] (x xHat : N → ℝ) :
    0 ≤ relativeRecoveryError x xHat := by
  rw [relativeRecoveryError_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Matrix.vecL2Norm_nonneg _) (Matrix.vecL2Norm_nonneg _)

@[simp, grind =]
lemma relativeRecoveryError_self {N : Type*} [Fintype N] (x : N → ℝ) :
    relativeRecoveryError x x = 0 := by
  rw [relativeRecoveryError_def, sub_self, Matrix.vecL2Norm_zero, zero_div, ite_self]

end RecoveryProblems

/-! ### 5. $\mathbf{\Psi}$-RIP and orthogonal transform equivalence -/

section PsiRestrictedIsometry

/-- The $\mathbf{\Psi}$-Restricted Isometry Property ($\mathbf{\Psi}$-RIP) of order $K$ with
constant $\delta \ge 0$: $(1 - \delta)\|\mathbf{x}\|_2^2 \le \|\mathbf{\Phi}\mathbf{x}\|_2^2 \le
(1 + \delta)\|\mathbf{x}\|_2^2$ for every $\mathbf{x}$ whose transform coefficient vector
$\mathbf{\Psi}^\top \mathbf{x}$ is $K$-sparse. -/
def IsPsiRestrictedIsometry {M N : Type*} [Fintype M] [Fintype N]
    (Φ : Matrix M N ℝ) (Ψ : Matrix N N ℝ) (K : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x : N → ℝ, Matrix.IsSparseVec K (Ψᵀ *ᵥ x) →
    (1 - δ) * Matrix.vecL2NormSq x ≤ Matrix.vecL2NormSq (Φ *ᵥ x) ∧
      Matrix.vecL2NormSq (Φ *ᵥ x) ≤ (1 + δ) * Matrix.vecL2NormSq x

/-- Definitional unfolding of `IsPsiRestrictedIsometry`. -/
lemma isPsiRestrictedIsometry_def {M N : Type*} [Fintype M] [Fintype N]
    (Φ : Matrix M N ℝ) (Ψ : Matrix N N ℝ) (K : ℕ) (δ : ℝ) :
    IsPsiRestrictedIsometry Φ Ψ K δ =
      (0 ≤ δ ∧ ∀ x : N → ℝ, Matrix.IsSparseVec K (Ψᵀ *ᵥ x) →
        (1 - δ) * Matrix.vecL2NormSq x ≤ Matrix.vecL2NormSq (Φ *ᵥ x) ∧
          Matrix.vecL2NormSq (Φ *ᵥ x) ≤ (1 + δ) * Matrix.vecL2NormSq x) := by rfl

@[simp, grind =]
lemma isPsiRestrictedIsometry_iff {M N : Type*} [Fintype M] [Fintype N]
    {Φ : Matrix M N ℝ} {Ψ : Matrix N N ℝ} {K : ℕ} {δ : ℝ} :
    IsPsiRestrictedIsometry Φ Ψ K δ ↔
      0 ≤ δ ∧ ∀ x : N → ℝ, Matrix.IsSparseVec K (Ψᵀ *ᵥ x) →
        (1 - δ) * Matrix.vecL2NormSq x ≤ Matrix.vecL2NormSq (Φ *ᵥ x) ∧
          Matrix.vecL2NormSq (Φ *ᵥ x) ≤ (1 + δ) * Matrix.vecL2NormSq x := by
  rw [isPsiRestrictedIsometry_def]

/-- Equivalent formulation of `IsPsiRestrictedIsometry` in terms of the $\ell_0$ pseudo-norm and
conjugate transpose $\|\mathbf{\Psi}^H \mathbf{x}\|_0 \le K$ over $\mathbb{R}$. -/
theorem isPsiRestrictedIsometry_iff_l0Norm_conjTranspose {M N : Type*} [Fintype M] [Fintype N]
    {Φ : Matrix M N ℝ} {Ψ : Matrix N N ℝ} {K : ℕ} {δ : ℝ} :
    IsPsiRestrictedIsometry Φ Ψ K δ ↔
      0 ≤ δ ∧ ∀ x : N → ℝ, l0Norm (Ψᴴ *ᵥ x) ≤ K →
        (1 - δ) * Matrix.vecL2NormSq x ≤ Matrix.vecL2NormSq (Φ *ᵥ x) ∧
          Matrix.vecL2NormSq (Φ *ᵥ x) ≤ (1 + δ) * Matrix.vecL2NormSq x := by
  rw [isPsiRestrictedIsometry_iff]
  simp_rw [Matrix.conjTranspose_eq_transpose_of_trivial, isSparseVec_iff_l0Norm_le]

private lemma vecL2NormSq_mulVec_of_mem_orthogonalGroup {N : ℕ}
    {Ψ : Matrix (Fin N) (Fin N) ℝ} (hΨ : Ψ ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (v : Fin N → ℝ) :
    Matrix.vecL2NormSq (Ψ *ᵥ v) = Matrix.vecL2NormSq v := by
  have hdot : ∀ w : Fin N → ℝ, Matrix.vecL2NormSq w = w ⬝ᵥ w := fun w ↦ by
    rw [Matrix.vecL2NormSq_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq]
  rw [hdot, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hΨ, Matrix.one_mulVec]

/-- For an orthogonal transform matrix $\mathbf{\Psi} \in O(N)$, $\mathbf{\Phi}$ satisfies
$\mathbf{\Psi}$-RIP of order $K$ with parameter $\delta$ if and only if the equivalent sensing
matrix $\mathbf{\Phi}\mathbf{\Psi}$ satisfies standard RIP of order $K$ with parameter $\delta$.
-/
theorem isPsiRestrictedIsometry_iff_mul {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    {Ψ : Matrix (Fin N) (Fin N) ℝ} (hΨ : Ψ ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (K : ℕ) (δ : ℝ) :
    IsPsiRestrictedIsometry Φ Ψ K δ ↔ (Φ * Ψ).IsRestrictedIsometry K δ := by
  have hMulT : Ψ * Ψᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hΨ
  have hTMul : Ψᵀ * Ψ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hΨ
  rw [isPsiRestrictedIsometry_iff, Matrix.isRestrictedIsometry_iff]
  refine ⟨fun ⟨hδ, h⟩ ↦ ⟨hδ, fun v hv ↦ ?_⟩, fun ⟨hδ, h⟩ ↦ ⟨hδ, fun x hx ↦ ?_⟩⟩
  · have hv_sp : Matrix.IsSparseVec K (Ψᵀ *ᵥ (Ψ *ᵥ v)) := by
      rwa [Matrix.mulVec_mulVec, hTMul, Matrix.one_mulVec]
    have hbounds := h (Ψ *ᵥ v) hv_sp
    rwa [vecL2NormSq_mulVec_of_mem_orthogonalGroup hΨ v, Matrix.mulVec_mulVec] at hbounds
  · have hbounds := h (Ψᵀ *ᵥ x) hx
    have hx_eq : Ψ *ᵥ (Ψᵀ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, hMulT, Matrix.one_mulVec]
    have hnorm : Matrix.vecL2NormSq (Ψᵀ *ᵥ x) = Matrix.vecL2NormSq x := by
      calc Matrix.vecL2NormSq (Ψᵀ *ᵥ x)
        _ = Matrix.vecL2NormSq (Ψ *ᵥ (Ψᵀ *ᵥ x)) :=
            (vecL2NormSq_mulVec_of_mem_orthogonalGroup hΨ (Ψᵀ *ᵥ x)).symm
        _ = Matrix.vecL2NormSq x := by rw [hx_eq]
    have hmul : (Φ * Ψ) *ᵥ (Ψᵀ *ᵥ x) = Φ *ᵥ x := by
      rw [← Matrix.mulVec_mulVec, hx_eq]
    rwa [hnorm, hmul] at hbounds

/-- Exact noiseless recovery via $\ell_0$-minimization under RIP of order $2K$ with $\delta < 1$:
any $K$-sparse coefficient vector $\mathbf{s}$ is uniquely recovered from
$\mathbf{y} = \mathbf{A}\mathbf{s}$, and the transformed signal
$\mathbf{x} = \mathbf{\Psi}\mathbf{s}$ has zero relative recovery error. -/
theorem l0Min_exact_recovery_of_isRestrictedIsometry {M N K : ℕ} {δ : ℝ}
    (A : Matrix (Fin M) (Fin N) ℝ) {s sHat : Fin N → ℝ}
    (hA : A.IsRestrictedIsometry (2 * K) δ) (hδ : δ < 1)
    (hs : Matrix.IsSparseVec K s) (hsHat : IsL0MinSolution A (A *ᵥ s) sHat) :
    sHat = s ∧ ∀ Ψ : Matrix (Fin N) (Fin N) ℝ,
      relativeRecoveryError (Ψ *ᵥ s) (Ψ *ᵥ sHat) = 0 := by
  classical
  obtain ⟨hfeas, hmin⟩ := isL0MinSolution_iff.mp hsHat
  have hsHat_sp : Matrix.IsSparseVec K sHat :=
    isSparseVec_iff_l0Norm_le.mpr ((hmin s rfl).trans (isSparseVec_iff_l0Norm_le.mp hs))
  obtain ⟨S₁, hS₁, hs0⟩ := hs
  obtain ⟨S₂, hS₂, hsHat0⟩ := hsHat_sp
  have hdiff_sp : Matrix.IsSparseVec (2 * K) (s - sHat) := by
    refine ⟨S₁ ∪ S₂, (Finset.card_union_le S₁ S₂).trans (by omega), fun j hj ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hj
    simp [hs0 j hj.1, hsHat0 j hj.2]
  have hlow := hA.lower_bound hdiff_sp
  have hmul_zero : A *ᵥ (s - sHat) = 0 := by
    rw [Matrix.mulVec_sub, hfeas, sub_self]
  have h0 : Matrix.vecL2NormSq (0 : Fin M → ℝ) = 0 := by simp [Matrix.vecL2NormSq_def]
  rw [hmul_zero, h0] at hlow
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hnorm_le : Matrix.vecL2NormSq (s - sHat) ≤ 0 := by nlinarith
  have hnorm_eq : Matrix.vecL2NormSq (s - sHat) = 0 :=
    le_antisymm hnorm_le (Matrix.vecL2NormSq_nonneg _)
  have hsEq : sHat = s := (sub_eq_zero.mp (Matrix.vecL2NormSq_eq_zero_iff.mp hnorm_eq)).symm
  refine ⟨hsEq, fun Ψ ↦ ?_⟩
  rw [hsEq, relativeRecoveryError_self]

/-- Exact noiseless recovery via basis pursuit under RIP of order $2K$ with
$\delta < \sqrt{2} - 1$: any $K$-sparse coefficient vector $\mathbf{s}$ is uniquely recovered
from $\mathbf{y} = \mathbf{A}\mathbf{s}$, and the transformed signal
$\mathbf{x} = \mathbf{\Psi}\mathbf{s}$ has zero relative recovery error. -/
theorem l1Min_exact_recovery_of_isRestrictedIsometry {M N K : ℕ} {δ : ℝ}
    (A : Matrix (Fin M) (Fin N) ℝ) {s sHat : Fin N → ℝ}
    (hA : A.IsRestrictedIsometry (2 * K) δ) (hK : 0 < K) (hδ : δ < Real.sqrt 2 - 1)
    (hs : Matrix.IsSparseVec K s) (hsHat : IsL1MinSolution A (A *ᵥ s) sHat) :
    sHat = s ∧ ∀ Ψ : Matrix (Fin N) (Fin N) ℝ,
      relativeRecoveryError (Ψ *ᵥ s) (Ψ *ᵥ sHat) = 0 := by
  obtain ⟨hfeas, hmin⟩ := isL1MinSolution_iff.mp hsHat
  have hz : Matrix.vecL2Norm (A *ᵥ s - A *ᵥ s) ≤ 0 := by
    rw [sub_self, Matrix.vecL2Norm_zero]
  have hzHat : Matrix.vecL2Norm (A *ᵥ s - A *ᵥ sHat) ≤ 0 := by
    rw [hfeas, sub_self, Matrix.vecL2Norm_zero]
  have hl1 : Matrix.vecL1Norm sHat ≤ Matrix.vecL1Norm s := hmin s rfl
  have hcandes := hA.vecL2Norm_sub_le_candes hK hδ hz hzHat hl1
  have hbest_le : Matrix.vecL1Norm (s - Matrix.bestSparseApprox K s) ≤ 0 := by
    calc Matrix.vecL1Norm (s - Matrix.bestSparseApprox K s)
      _ ≤ Matrix.vecL1Norm (s - s) :=
          Matrix.vecL1Norm_sub_bestSparseApprox_le_of_isSparseVec s hs
      _ = 0 := by rw [sub_self, Matrix.vecL1Norm_zero]
  have hbest_eq : Matrix.vecL1Norm (s - Matrix.bestSparseApprox K s) = 0 :=
    le_antisymm hbest_le (Matrix.vecL1Norm_nonneg _)
  rw [hbest_eq, mul_zero, mul_zero, add_zero] at hcandes
  have hnorm_eq : Matrix.vecL2Norm (s - sHat) = 0 :=
    le_antisymm hcandes (Matrix.vecL2Norm_nonneg _)
  have hsEq : sHat = s := (sub_eq_zero.mp (Matrix.vecL2Norm_eq_zero_iff.mp hnorm_eq)).symm
  refine ⟨hsEq, fun Ψ ↦ ?_⟩
  rw [hsEq, relativeRecoveryError_self]

/-- End-to-end exact recovery in the compressive data-collection forward model: when
$\mathbf{\Psi} \in O(N)$ and $\mathbf{\Phi}_r \mathbf{\Phi}_s$ satisfies $\mathbf{\Psi}$-RIP of
order $2K$ with $\delta < \sqrt{2} - 1$ ($0 < K$), any $K$-sparse transform coefficient vector
$\mathbf{s}$ and signal $\mathbf{x} = \mathbf{\Psi}\mathbf{s}$ are uniquely recovered with zero
relative recovery error from
$\mathbf{y} = \mathbf{\Phi}_r(\mathbf{\Phi}_s(\mathbf{\Psi}\mathbf{s}))$ via basis pursuit. -/
theorem psiRestrictedIsometry_l1Min_exact_recovery {M M_s N K : ℕ} {δ : ℝ}
    (Φ_r : Matrix (Fin M) (Fin M_s) ℝ) (Φ_s : Matrix (Fin M_s) (Fin N) ℝ)
    {Ψ : Matrix (Fin N) (Fin N) ℝ} (hΨ : Ψ ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hRIP : IsPsiRestrictedIsometry (Φ_r * Φ_s) Ψ (2 * K) δ)
    (hK : 0 < K) (hδ : δ < Real.sqrt 2 - 1)
    {s sHat : Fin N → ℝ} (hs : Matrix.IsSparseVec K s)
    (hsHat : IsL1MinSolution ((Φ_r * Φ_s) * Ψ) (receivedMeasurement Φ_r Φ_s Ψ s) sHat) :
    sHat = s ∧ relativeRecoveryError (Ψ *ᵥ s) (Ψ *ᵥ sHat) = 0 := by
  have hA : ((Φ_r * Φ_s) * Ψ).IsRestrictedIsometry (2 * K) δ :=
    (isPsiRestrictedIsometry_iff_mul (Φ_r * Φ_s) hΨ (2 * K) δ).mp hRIP
  rw [receivedMeasurement_eq_equivalentSensingMulVec] at hsHat
  obtain ⟨hsEq, herr⟩ := l1Min_exact_recovery_of_isRestrictedIsometry
    ((Φ_r * Φ_s) * Ψ) hA hK hδ hs hsHat
  exact ⟨hsEq, herr Ψ⟩

end PsiRestrictedIsometry

end Papers.arxiv_2106_00509
