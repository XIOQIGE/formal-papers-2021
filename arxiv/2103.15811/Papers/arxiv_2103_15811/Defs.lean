module

/- Source paper attribution (adapted work):
   Adapted from: Khazhgali Kozhasov, "On eigenvalues of symmetric matrices with PSD
   principal submatrices", arXiv:2103.15811 (v1, 2021-03-29), https://arxiv.org/abs/2103.15811.
   Copyright (c) 2021 Khazhgali Kozhasov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: formalized in Lean 4 with additional
   constructive proofs; no endorsement by the original author is implied.
-/

public import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly
public import PaperLib.Optimization.Conic.HyperbolicPolynomial
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Definitions for Locally Positive Semidefinite Matrices and Hyperbolicity Cones

Core definitions and basic API for real symmetric `k`-locally positive semidefinite matrices
`S^{n,k}`, their ordered and permuted eigenvalue sets `λ_≤(S^{n,k})` and `λ(S^{n,k})`, and the
canonical closed hyperbolicity cone `H(e^n_k)` of the `k`-th elementary symmetric polynomial
`MvPolynomial.esymm (Fin n) ℝ k`.

## Main declarations

- `Papers.arxiv_2103_15811.IsLocallyPosSemidef`,
  `Papers.arxiv_2103_15811.locallyPosSemidefSet`: `k`-locally positive semidefinite real
  symmetric matrices.
- `Papers.arxiv_2103_15811.orderedEigenvalues`,
  `Papers.arxiv_2103_15811.orderedEigenvalueSet`,
  `Papers.arxiv_2103_15811.permutedEigenvalueSet`: antitone eigenvalue vectors `λ(X)` and the
  ordered and permuted eigenvalue sets `λ_≤(S^{n,k})` and `λ(S^{n,k})`.
- `Papers.arxiv_2103_15811.esymmHyperbolicityCone`: canonical closed hyperbolicity cone
  `MvPolynomial.hyperbolicityCone (MvPolynomial.esymm (Fin n) ℝ k) (fun _ ↦ 1)`.

## Source correspondence

Corresponds to `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`), Section 1 (lines 38–59)
and Section 2 (line 119).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_15811

open Finset Matrix Polynomial

section LocallyPosSemidef

variable {ι : Type*}

/-- A real square matrix `A` is `k`-locally positive semidefinite if it is symmetric (Hermitian)
and every `k × k` principal submatrix is positive semidefinite. -/
def IsLocallyPosSemidef (k : ℕ) (A : Matrix ι ι ℝ) : Prop :=
  A.IsHermitian ∧
    ∀ S : Finset ι, S.card = k → (A.submatrix (Subtype.val : S → ι) Subtype.val).PosSemidef

/-- Definitional unfolding for `IsLocallyPosSemidef`. -/
theorem isLocallyPosSemidef_def (k : ℕ) (A : Matrix ι ι ℝ) :
    IsLocallyPosSemidef k A ↔
      A.IsHermitian ∧
        ∀ S : Finset ι, S.card = k → (A.submatrix (Subtype.val : S → ι) Subtype.val).PosSemidef :=
  Iff.rfl

/-- Membership characterization for `IsLocallyPosSemidef`. -/
@[simp, grind =]
theorem isLocallyPosSemidef_iff {k : ℕ} {A : Matrix ι ι ℝ} :
    IsLocallyPosSemidef k A ↔
      A.IsHermitian ∧
        ∀ S : Finset ι, S.card = k → (A.submatrix (Subtype.val : S → ι) Subtype.val).PosSemidef :=
  Iff.rfl

/-- A `k`-locally PSD matrix is Hermitian (real symmetric). -/
theorem IsLocallyPosSemidef.isHermitian {k : ℕ} {A : Matrix ι ι ℝ}
    (hA : IsLocallyPosSemidef k A) : A.IsHermitian :=
  hA.1

/-- Every `k × k` principal submatrix of a `k`-locally PSD matrix is positive semidefinite. -/
theorem IsLocallyPosSemidef.submatrix_posSemidef {k : ℕ} {A : Matrix ι ι ℝ}
    (hA : IsLocallyPosSemidef k A) {S : Finset ι} (hS : S.card = k) :
    (A.submatrix (Subtype.val : S → ι) Subtype.val).PosSemidef :=
  hA.2 S hS

/-- Every positive semidefinite matrix is `k`-locally PSD for every `k`. -/
theorem isLocallyPosSemidef_of_posSemidef {k : ℕ} {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : IsLocallyPosSemidef k A :=
  ⟨hA.1, fun _ _ ↦ hA.submatrix _⟩

/-- The zero matrix is `k`-locally PSD. -/
theorem isLocallyPosSemidef_zero (k : ℕ) : IsLocallyPosSemidef k (0 : Matrix ι ι ℝ) :=
  isLocallyPosSemidef_of_posSemidef Matrix.PosSemidef.zero

/-- The sum of two `k`-locally PSD matrices is `k`-locally PSD. -/
theorem IsLocallyPosSemidef.add {k : ℕ} {A B : Matrix ι ι ℝ}
    (hA : IsLocallyPosSemidef k A) (hB : IsLocallyPosSemidef k B) :
    IsLocallyPosSemidef k (A + B) := by
  refine ⟨hA.1.add hB.1, fun S hS ↦ ?_⟩
  rw [Matrix.submatrix_add]
  exact (hA.submatrix_posSemidef hS).add (hB.submatrix_posSemidef hS)

/-- Nonnegative scalar multiples of a `k`-locally PSD matrix are `k`-locally PSD. -/
theorem IsLocallyPosSemidef.smul {k : ℕ} {A : Matrix ι ι ℝ}
    (hA : IsLocallyPosSemidef k A) {c : ℝ} (hc : 0 ≤ c) :
    IsLocallyPosSemidef k (c • A) := by
  refine ⟨IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg hc) hA.1, fun S hS ↦ ?_⟩
  rw [Matrix.submatrix_smul]
  exact (hA.submatrix_posSemidef hS).smul hc

/-- Congruence by a coordinate equivalence preserves `IsLocallyPosSemidef`. -/
theorem IsLocallyPosSemidef.submatrix_equiv {κ : Type*} {k : ℕ} {A : Matrix ι ι ℝ}
    (hA : IsLocallyPosSemidef k A) (e : κ ≃ ι) :
    IsLocallyPosSemidef k (A.submatrix e e) := by
  classical
  refine ⟨hA.1.submatrix e, fun S hS ↦ ?_⟩
  let T : Finset ι := S.image e
  have hT : T.card = k := by
    rw [Finset.card_image_of_injective _ e.injective, hS]
  let f : S → T := fun x ↦ ⟨e x.1, Finset.mem_image_of_mem _ x.2⟩
  have hsub := (hA.submatrix_posSemidef hT).submatrix f
  rwa [Matrix.submatrix_submatrix, show (Subtype.val ∘ f) = (⇑e ∘ Subtype.val) from rfl,
    ← Matrix.submatrix_submatrix] at hsub

/-- The set `S^{n,k}` of `n × n` real symmetric `k`-locally positive semidefinite matrices. -/
def locallyPosSemidefSet (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | IsLocallyPosSemidef k A}

/-- Definitional unfolding for `locallyPosSemidefSet`. -/
theorem locallyPosSemidefSet_def (n k : ℕ) :
    locallyPosSemidefSet n k = {A | IsLocallyPosSemidef k A} := by
  rfl

/-- Membership characterization for `locallyPosSemidefSet`. -/
@[simp, grind =]
theorem mem_locallyPosSemidefSet_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ locallyPosSemidefSet n k ↔ IsLocallyPosSemidef k A := by
  rfl

end LocallyPosSemidef

section EigenvaluesAndHyperbolicity

/-- The nonincreasing vector `λ(X) = (λ_1(X), …, λ_n(X))` of eigenvalues of a real symmetric
`n × n` matrix `A`. -/
def orderedEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    Fin n → ℝ :=
  hA.eigenvalues ∘ Tuple.sortDesc hA.eigenvalues

/-- Definitional unfolding of `orderedEigenvalues`. -/
theorem orderedEigenvalues_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    orderedEigenvalues A hA = hA.eigenvalues ∘ Tuple.sortDesc hA.eigenvalues := by
  rfl

/-- `orderedEigenvalues A hA` is antitone (nonincreasing). -/
theorem orderedEigenvalues_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) : Antitone (orderedEigenvalues A hA) :=
  Tuple.antitone_sortDesc hA.eigenvalues

/-- The characteristic polynomial of `A` factors over `orderedEigenvalues A hA`. -/
theorem orderedEigenvalues_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) :
    A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (orderedEigenvalues A hA i)) := by
  rw [hA.charpoly_eq, orderedEigenvalues_def]
  exact (Fintype.prod_equiv (Tuple.sortDesc hA.eigenvalues) _ _ fun _ ↦ rfl).symm

/-- The set `λ_≤(S^{n,k})` of ordered eigenvalue vectors of `n × n` `k`-locally PSD matrices. -/
def orderedEigenvalueSet (n k : ℕ) : Set (Fin n → ℝ) :=
  {lam | ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsLocallyPosSemidef k A),
    orderedEigenvalues A hA.isHermitian = lam}

/-- Definitional unfolding of `orderedEigenvalueSet`. -/
theorem orderedEigenvalueSet_def (n k : ℕ) :
    orderedEigenvalueSet n k =
      {lam | ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsLocallyPosSemidef k A),
        orderedEigenvalues A hA.isHermitian = lam} := by
  rfl

/-- Membership characterization for `orderedEigenvalueSet`. -/
@[simp, grind =]
theorem mem_orderedEigenvalueSet_iff {n k : ℕ} {lam : Fin n → ℝ} :
    lam ∈ orderedEigenvalueSet n k ↔
      ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsLocallyPosSemidef k A),
        orderedEigenvalues A hA.isHermitian = lam := by
  rfl

/-- The set `λ(S^{n,k})` of permuted eigenvalue vectors of `n × n` `k`-locally PSD matrices. -/
def permutedEigenvalueSet (n k : ℕ) : Set (Fin n → ℝ) :=
  {lam | ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsLocallyPosSemidef k A)
    (σ : Equiv.Perm (Fin n)), orderedEigenvalues A hA.isHermitian ∘ σ = lam}

/-- Definitional unfolding of `permutedEigenvalueSet`. -/
theorem permutedEigenvalueSet_def (n k : ℕ) :
    permutedEigenvalueSet n k =
      {lam | ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsLocallyPosSemidef k A)
        (σ : Equiv.Perm (Fin n)), orderedEigenvalues A hA.isHermitian ∘ σ = lam} := by
  rfl

/-- Membership characterization for `permutedEigenvalueSet`. -/
@[simp, grind =]
theorem mem_permutedEigenvalueSet_iff {n k : ℕ} {lam : Fin n → ℝ} :
    lam ∈ permutedEigenvalueSet n k ↔
      ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsLocallyPosSemidef k A)
        (σ : Equiv.Perm (Fin n)), orderedEigenvalues A hA.isHermitian ∘ σ = lam := by
  rfl

/-- Every ordered eigenvalue vector belongs to `λ(S^{n,k})`. -/
theorem orderedEigenvalueSet_subset_permutedEigenvalueSet (n k : ℕ) :
    orderedEigenvalueSet n k ⊆ permutedEigenvalueSet n k := by
  rintro _ ⟨A, hA, hlam⟩
  exact ⟨A, hA, 1, hlam⟩

/-- `λ(S^{n,k})` is invariant under coordinate permutations. -/
theorem comp_perm_mem_permutedEigenvalueSet_iff {n k : ℕ} {lam : Fin n → ℝ}
    (τ : Equiv.Perm (Fin n)) :
    lam ∘ τ ∈ permutedEigenvalueSet n k ↔ lam ∈ permutedEigenvalueSet n k := by
  have hfwd (σ : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ permutedEigenvalueSet n k) :
      v ∘ σ ∈ permutedEigenvalueSet n k := by
    obtain ⟨A, hA, π, rfl⟩ := hv
    exact ⟨A, hA, π * σ, rfl⟩
  refine ⟨fun h ↦ ?_, hfwd τ⟩
  simpa [Function.comp_assoc] using hfwd τ⁻¹ h

/-- The closed hyperbolicity cone `H(e^n_k)` of the `k`-th elementary symmetric polynomial,
defined directly via the canonical `MvPolynomial.hyperbolicityCone`. -/
abbrev esymmHyperbolicityCone (n k : ℕ) : Set (Fin n → ℝ) :=
  MvPolynomial.hyperbolicityCone (MvPolynomial.esymm (Fin n) ℝ k) (fun _ ↦ 1)

/-- Definitional unfolding of `esymmHyperbolicityCone`. -/
theorem esymmHyperbolicityCone_def (n k : ℕ) :
    esymmHyperbolicityCone n k =
      MvPolynomial.hyperbolicityCone (MvPolynomial.esymm (Fin n) ℝ k) (fun _ ↦ 1) :=
  rfl

end EigenvaluesAndHyperbolicity

end Papers.arxiv_2103_15811

end
