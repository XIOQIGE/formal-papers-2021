module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rodatz, Razin A. Shaikh, Lia Yeh,
   "Conversational Negation using Worldly Context in Compositional Distributional Semantics",
   arXiv:2105.05748 (v1), https://arxiv.org/abs/2105.05748. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Density Matrices, Spectral Projectors, and Compositions for Meaning Update

This module formalizes Sections 2.2–2.3 of Benjamin Rodatz, Razin A. Shaikh, and Lia Yeh,
*Conversational Negation using Worldly Context in Compositional Distributional Semantics*
(`arXiv:2105.05748v1`):

1. **Density matrices and spectral projectors** (Section 2.2–2.3): normalized density matrices
   `IsNormalizedDensity` ($0 \sqsubseteq \rho \sqsubseteq I$, equivalently eigenvalues in $[0, 1]$),
   rank-one orthonormal basis projectors `basisProjector U i` ($|i\rangle\langle i|$), eigenbasis
   projectors `eigenProjector hA i`, distinct-eigenspace spectral projectors
   `eigenspaceProjector B μ`, and their spectral expansions.
2. **Compositions for meaning update** (Section 2.3, Equations (1)–(4)):
   - `spiderIsometry U` ($U_s = \sum_i |i\rangle\langle ii|$), `spiderInBasis U A B`
     ($U_s (A \otimes B) U_s^\dagger$), and `spider A hB` (in $B$'s eigenbasis,
     `\label{eq:spider}`),
   - `fuzzOfProjectors P x A` ($\sum_i x_i P_i A P_i$ for an arbitrary projector decomposition),
     `fuzzInBasis U x A`, `fuzz A hB` (rank-one eigenbasis specialization), and canonical
     basis-independent `fuzzSpectral A hB` (distinct-eigenspace projectors, `\label{eq:fuzz}`),
     together with `exists_fuzzSpectral_ne_spider` showing that `fuzzSpectral` and `spider`
     genuinely differ on degenerate operators,
   - `phaser A B` ($B^{1/2} A B^{1/2}$, `\label{eq:phaser}`),
   - `dg A` (diagonal projection), `diagComp A B` ($\mathrm{dg}(A)\,\mathrm{dg}(B)$,
     `\label{eq:diag}`), and `multComp A B` (Hadamard entrywise product $A \odot B$).

## Main declarations

- `Papers.arxiv_2105_05748.IsNormalizedDensity`, `Papers.arxiv_2105_05748.basisProjector`,
  `Papers.arxiv_2105_05748.eigenProjector`, `Papers.arxiv_2105_05748.eigenspaceProjector`.
- `Papers.arxiv_2105_05748.spiderIsometry`, `Papers.arxiv_2105_05748.spiderInBasis`,
  `Papers.arxiv_2105_05748.spider`.
- `Papers.arxiv_2105_05748.fuzzOfProjectors`, `Papers.arxiv_2105_05748.fuzzInBasis`,
  `Papers.arxiv_2105_05748.fuzz`, `Papers.arxiv_2105_05748.fuzzSpectral`.
- `Papers.arxiv_2105_05748.phaser`, `Papers.arxiv_2105_05748.dg`,
  `Papers.arxiv_2105_05748.diagComp`, `Papers.arxiv_2105_05748.multComp`.

## Source correspondence

- `sections/2-Background.tex`:
  - Section 2.2 (line 26) & Section 2.4 (line 109): `IsNormalizedDensity`,
    `isNormalizedDensity_iff_eigenvalues`.
  - `\label{eq:spider}` (lines 31–42): `spiderIsometry`, `spiderInBasis`, `spider`,
    `spiderInBasis_eq_conj_hadamard`, `spiderInBasis_one_eq_multComp`.
  - `\label{eq:fuzz}` (lines 45–57): `fuzzOfProjectors`, `fuzzInBasis`, `fuzz`, `fuzzSpectral`,
    `fuzzSpectral_eq_fuzz_of_injective`, `exists_fuzzSpectral_ne_spider`.
  - `\label{eq:phaser}` (lines 60–72): `phaser`, `sqrt_eq_sum_eigenProjector`,
    `phaser_eq_conj_diagonal_of_same_basis`.
  - `\label{eq:diag}` (lines 75–89): `dg`, `diagComp`, `multComp`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2105_05748

/-! ### Section 2.2–2.3: Density Matrices and Rank-One / Eigenspace Projectors -/

section NormalizedDensity

variable {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]

/-- A matrix `A` is normalized to maximum eigenvalue at most `1` if `A` is positive semidefinite
and `1 - A` is positive semidefinite ($0 \sqsubseteq A \sqsubseteq I$). -/
def IsNormalizedDensity (A : Matrix n n 𝕜) : Prop :=
  A.PosSemidef ∧ (1 - A).PosSemidef

/-- Definitional expansion of `IsNormalizedDensity`. -/
theorem isNormalizedDensity_def (A : Matrix n n 𝕜) :
    IsNormalizedDensity A ↔ A.PosSemidef ∧ (1 - A).PosSemidef := Iff.rfl

@[grind =]
theorem isNormalizedDensity_iff (A : Matrix n n 𝕜) :
    IsNormalizedDensity A ↔ A.PosSemidef ∧ (1 - A).PosSemidef := Iff.rfl

/-- Characterization of `IsNormalizedDensity` via eigenvalues (Section 2.4, line 109): a Hermitian
matrix `A` satisfies $0 \sqsubseteq A \sqsubseteq I$ if and only if every eigenvalue lies in
$[0, 1]$. -/
theorem isNormalizedDensity_iff_eigenvalues [Fintype n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    IsNormalizedDensity A ↔ ∀ i, 0 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1 := by
  have h1 : (1 - A).PosSemidef ↔ ∀ i, hA.eigenvalues i ≤ 1 := by
    have hsub : 1 - A = 1 - (1 : 𝕜) • A := by simp
    rw [hsub, hA.one_sub_smul_eq_conjStarAlgAut_diagonal 1, Unitary.conjStarAlgAut_apply,
      IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe, posSemidef_diagonal_iff]
    refine forall_congr' fun i ↦ ?_
    rw [one_mul, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg, sub_nonneg]
  rw [isNormalizedDensity_iff, hA.posSemidef_iff_eigenvalues_nonneg, h1, Pi.le_def, forall_and]
  rfl

end NormalizedDensity

section SpectralProjectors

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The rank-one orthogonal projector $|u_i\rangle\langle u_i| = U E_{ii} U^\dagger$ onto the
$i$-th column of a unitary matrix `U : Matrix.unitaryGroup n 𝕜`. -/
def basisProjector (U : Matrix.unitaryGroup n 𝕜) (i : n) : Matrix n n 𝕜 :=
  (U : Matrix n n 𝕜) * Matrix.diagonal (fun j ↦ if j = i then 1 else 0) * (U : Matrix n n 𝕜)ᴴ

/-- Definitional expansion of `basisProjector`. -/
theorem basisProjector_def (U : Matrix.unitaryGroup n 𝕜) (i : n) :
    basisProjector U i =
      (U : Matrix n n 𝕜) *
        Matrix.diagonal (fun j ↦ if j = i then 1 else 0) * (U : Matrix n n 𝕜)ᴴ := rfl

/-- Representation of `basisProjector U i` via `Unitary.conjStarAlgAut`. -/
theorem basisProjector_eq_conjStarAlgAut (U : Matrix.unitaryGroup n 𝕜) (i : n) :
    basisProjector U i =
      Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
        (Matrix.diagonal (fun j ↦ if j = i then 1 else 0)) := rfl

/-- Entrywise formula for `basisProjector U i`: $(P_i)_{a,b} = U_{a,i} \overline{U_{b,i}}$. -/
theorem basisProjector_apply (U : Matrix.unitaryGroup n 𝕜) (i a b : n) :
    basisProjector U i a b =
      (U : Matrix n n 𝕜) a i * star ((U : Matrix n n 𝕜) b i) := by
  rw [basisProjector_def, Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

/-- Each rank-one basis projector `basisProjector U i` is Hermitian. -/
theorem isHermitian_basisProjector (U : Matrix.unitaryGroup n 𝕜) (i : n) :
    (basisProjector U i).IsHermitian := by
  rw [basisProjector_def]
  refine isHermitian_mul_mul_conjTranspose (U : Matrix n n 𝕜) ?_
  rw [isHermitian_diagonal_iff]
  intro j
  by_cases h : j = i <;> simp [h]

@[simp]
theorem conjTranspose_basisProjector (U : Matrix.unitaryGroup n 𝕜) (i : n) :
    (basisProjector U i)ᴴ = basisProjector U i :=
  (isHermitian_basisProjector U i).eq

/-- Each rank-one basis projector `basisProjector U i` is positive semidefinite. -/
theorem posSemidef_basisProjector (U : Matrix.unitaryGroup n 𝕜) (i : n) :
    (basisProjector U i).PosSemidef := by
  rw [basisProjector_def]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ (U : Matrix n n 𝕜)
  rw [posSemidef_diagonal_iff]
  intro j
  by_cases h : j = i <;> simp [h]

/-- Each rank-one basis projector `basisProjector U i` is idempotent ($P_i^2 = P_i$). -/
@[simp]
theorem basisProjector_mul_self (U : Matrix.unitaryGroup n 𝕜) (i : n) :
    basisProjector U i * basisProjector U i = basisProjector U i := by
  rw [basisProjector_eq_conjStarAlgAut, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext j
  by_cases h : j = i <;> simp [h]

/-- Distinct basis projectors in the same orthonormal basis are mutually orthogonal
($P_i P_j = 0$ for $i \ne j$). -/
theorem basisProjector_mul_basisProjector_of_ne (U : Matrix.unitaryGroup n 𝕜) {i j : n}
    (hij : i ≠ j) :
    basisProjector U i * basisProjector U j = 0 := by
  rw [basisProjector_eq_conjStarAlgAut, basisProjector_eq_conjStarAlgAut, ← map_mul,
    diagonal_mul_diagonal]
  have hzero :
      (fun k : n ↦ (if k = i then (1 : 𝕜) else 0) * (if k = j then (1 : 𝕜) else 0)) = 0 := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]
  rw [hzero]
  simp

/-- Product formula for basis projectors: $P_i P_j = \delta_{i,j} P_i$. -/
theorem basisProjector_mul_basisProjector (U : Matrix.unitaryGroup n 𝕜) (i j : n) :
    basisProjector U i * basisProjector U j = if i = j then basisProjector U i else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, basisProjector_mul_basisProjector_of_ne U hij]

/-- Completeness relation for basis projectors: $\sum_i P_i = I$. -/
@[simp]
theorem sum_basisProjector (U : Matrix.unitaryGroup n 𝕜) :
    ∑ i : n, basisProjector U i = 1 := by
  simp_rw [basisProjector_eq_conjStarAlgAut, ← map_sum]
  have hdiag : (∑ i : n, Matrix.diagonal (fun j : n ↦ if j = i then (1 : 𝕜) else 0)) = 1 := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  rw [hdiag, map_one]

/-- Any matrix conjugate by `U` to a diagonal matrix `diagonal d` expands as the linear combination
$\sum_i d_i P_i$. -/
theorem conj_diagonal_eq_sum_basisProjector (U : Matrix.unitaryGroup n 𝕜) (d : n → 𝕜) :
    (U : Matrix n n 𝕜) * Matrix.diagonal d * (U : Matrix n n 𝕜)ᴴ =
      ∑ i : n, d i • basisProjector U i := by
  change Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U (Matrix.diagonal d) = _
  simp_rw [basisProjector_eq_conjStarAlgAut, ← map_smul, ← map_sum]
  congr 1
  ext a b
  rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [diagonal_apply_ne _ hab]

/-- Sandwiching any matrix `A` between `basisProjector U i` on both sides extracts its $(i, i)$
diagonal entry in the basis `U`: $P_i A P_i = (U^\dagger A U)_{i,i} P_i$. -/
theorem basisProjector_mul_mul_basisProjector (U : Matrix.unitaryGroup n 𝕜)
    (A : Matrix n n 𝕜) (i : n) :
    basisProjector U i * A * basisProjector U i =
      (((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)) i i) • basisProjector U i := by
  have hsingle (M : Matrix n n 𝕜) :
      Matrix.diagonal (fun j ↦ if j = i then (1 : 𝕜) else 0) * M *
          Matrix.diagonal (fun j ↦ if j = i then (1 : 𝕜) else 0) =
        M i i • Matrix.diagonal (fun j ↦ if j = i then (1 : 𝕜) else 0) := by
    ext a b
    by_cases hai : a = i <;> by_cases hbi : b = i
    · subst hai; subst hbi; simp
    · subst hai; simp [hbi, diagonal_apply_ne _ (Ne.symm hbi)]
    · subst hbi; simp [hai]
    · simp [hai, hbi, diagonal_apply]
  calc basisProjector U i * A * basisProjector U i
      = (U : Matrix n n 𝕜) *
          (Matrix.diagonal (fun j ↦ if j = i then (1 : 𝕜) else 0) *
            ((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)) *
            Matrix.diagonal (fun j ↦ if j = i then (1 : 𝕜) else 0)) *
          (U : Matrix n n 𝕜)ᴴ := by
        simp only [basisProjector_def, Matrix.mul_assoc]
    _ = (((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)) i i) • basisProjector U i := by
        rw [hsingle, Matrix.mul_smul, Matrix.smul_mul, basisProjector_def]

/-- The $i$-th eigenprojector $|i\rangle\langle i|$ of a Hermitian matrix `A` with respect to
Mathlib's canonical orthonormal eigenbasis `hA.eigenvectorUnitary`. -/
def eigenProjector {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) : Matrix n n 𝕜 :=
  basisProjector hA.eigenvectorUnitary i

/-- Definitional expansion of `eigenProjector`. -/
theorem eigenProjector_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    eigenProjector hA i = basisProjector hA.eigenvectorUnitary i := rfl

/-- Spectral expansion of a Hermitian matrix `A` in terms of its eigenprojectors:
$A = \sum_i \lambda_i P_i$. -/
theorem spectral_sum_eigenProjector {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ∑ i : n, (hA.eigenvalues i : 𝕜) • eigenProjector hA i = A := by
  simp_rw [eigenProjector_def, ← conj_diagonal_eq_sum_basisProjector]
  exact hA.spectral_theorem.symm

/-- Spectral expansion of the functional calculus `cfc f A` of a Hermitian matrix `A`:
$\mathrm{cfc}(f, A) = \sum_i f(\lambda_i) P_i$. -/
theorem cfc_eq_sum_eigenProjector {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = ∑ i : n, (f (hA.eigenvalues i) : 𝕜) • eigenProjector hA i := by
  simp_rw [eigenProjector_def, ← conj_diagonal_eq_sum_basisProjector]
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Canonical basis-independent orthogonal projector $P_\mu = \mathrm{cfc}(1_{\{\mu\}}, B)$ onto
the $\mu$-eigenspace of a Hermitian matrix `B`. -/
def eigenspaceProjector (B : Matrix n n 𝕜) (μ : ℝ) : Matrix n n 𝕜 :=
  cfc (fun t : ℝ ↦ if t = μ then (1 : ℝ) else 0) B

/-- Definitional expansion of `eigenspaceProjector`. -/
theorem eigenspaceProjector_def (B : Matrix n n 𝕜) (μ : ℝ) :
    eigenspaceProjector B μ = cfc (fun t : ℝ ↦ if t = μ then (1 : ℝ) else 0) B := rfl

/-- Every eigenspace projector is Hermitian. -/
theorem isHermitian_eigenspaceProjector (B : Matrix n n 𝕜) (μ : ℝ) :
    (eigenspaceProjector B μ).IsHermitian := by
  rw [eigenspaceProjector_def, isHermitian_iff_isSelfAdjoint]
  exact cfc_predicate _ B

/-- Every eigenspace projector is idempotent ($P_\mu^2 = P_\mu$). -/
@[simp]
theorem eigenspaceProjector_mul_self (B : Matrix n n 𝕜) (μ : ℝ) :
    eigenspaceProjector B μ * eigenspaceProjector B μ = eigenspaceProjector B μ := by
  rw [eigenspaceProjector_def]
  by_cases hB : B.IsHermitian
  · rw [← _root_.cfc_mul _ _ B (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = μ <;> simp [hx]
  · have hSA : ¬IsSelfAdjoint B := by rwa [← isHermitian_iff_isSelfAdjoint]
    simp [cfc_apply_of_not_predicate B hSA]

/-- Eigenspace projectors for distinct eigenvalues are mutually orthogonal. -/
theorem eigenspaceProjector_mul_of_ne (B : Matrix n n 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProjector B μ * eigenspaceProjector B ν = 0 := by
  rw [eigenspaceProjector_def, eigenspaceProjector_def]
  by_cases hB : B.IsHermitian
  · rw [← _root_.cfc_mul _ _ B (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _)]
    have h0 :
        cfc (fun t : ℝ ↦ (if t = μ then (1 : ℝ) else 0) * (if t = ν then 1 else 0)) B =
          cfc (fun _ : ℝ ↦ (0 : ℝ)) B := by
      refine cfc_congr fun x _ ↦ ?_
      by_cases hx : x = μ
      · subst hx; simp [h]
      · simp [hx]
    rw [h0, cfc_const_zero ℝ B]
  · have hSA : ¬IsSelfAdjoint B := by rwa [← isHermitian_iff_isSelfAdjoint]
    simp [cfc_apply_of_not_predicate B hSA]

/-- `eigenspaceProjector B μ` equals the sum of rank-one eigenprojectors with eigenvalue `μ`. -/
theorem eigenspaceProjector_eq_sum_eigenProjector {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (μ : ℝ) :
    eigenspaceProjector B μ =
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ hB.eigenvalues i = μ), eigenProjector hB i := by
  rw [eigenspaceProjector_def, cfc_eq_sum_eigenProjector hB, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : hB.eigenvalues i = μ <;> simp [h]

/-- Action of `B` on its $\mu$-eigenspace projector: $P_\mu B = \mu P_\mu$. -/
theorem eigenspaceProjector_mul_self_eq {B : Matrix n n 𝕜} (hB : B.IsHermitian) (μ : ℝ) :
    eigenspaceProjector B μ * B = (μ : 𝕜) • eigenspaceProjector B μ := by
  rw [eigenspaceProjector_def, hB.cfc_mul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
    ← cfc_smul μ _ B (B.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Action of `B` on its $\mu$-eigenspace projector from the left: $B P_\mu = \mu P_\mu$. -/
theorem self_mul_eigenspaceProjector_eq {B : Matrix n n 𝕜} (hB : B.IsHermitian) (μ : ℝ) :
    B * eigenspaceProjector B μ = (μ : 𝕜) • eigenspaceProjector B μ := by
  rw [eigenspaceProjector_def, hB.mul_cfc, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
    ← cfc_smul μ _ B (B.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Completeness of distinct-eigenspace projectors: $\sum_{\mu \in \mathrm{spec}(B)} P_\mu = I$. -/
theorem sum_eigenspaceProjector_eq_one {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    ∑ μ ∈ Finset.image hB.eigenvalues Finset.univ, eigenspaceProjector B μ = 1 := by
  simp_rw [eigenspaceProjector_eq_sum_eigenProjector hB]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.image hB.eigenvalues Finset.univ)
    (g := hB.eigenvalues) (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  exact sum_basisProjector hB.eigenvectorUnitary

/-- Canonical eigenspace spectral decomposition:
$B = \sum_{\mu \in \mathrm{spec}(B)} \mu P_\mu$. -/
theorem spectral_sum_eigenspaceProjector {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    ∑ μ ∈ Finset.image hB.eigenvalues Finset.univ, (μ : 𝕜) • eigenspaceProjector B μ = B := by
  calc ∑ μ ∈ Finset.image hB.eigenvalues Finset.univ, (μ : 𝕜) • eigenspaceProjector B μ
      = ∑ μ ∈ Finset.image hB.eigenvalues Finset.univ,
          ∑ i ∈ Finset.univ.filter (fun i : n ↦ hB.eigenvalues i = μ),
            (hB.eigenvalues i : 𝕜) • eigenProjector hB i := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [eigenspaceProjector_eq_sum_eigenProjector hB, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i : n, (hB.eigenvalues i : 𝕜) • eigenProjector hB i :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.image hB.eigenvalues Finset.univ)
          (g := hB.eigenvalues) (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
    _ = B := spectral_sum_eigenProjector hB

end SpectralProjectors

/-! ### Section 2.3: Compositions for Meaning Update -/

section MultAndDg

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- The **elementwise (Hadamard) matrix multiplication** composition $\mathrm{mult}(A, B) :=
A \odot B$. -/
def multComp (A B : Matrix n n 𝕜) : Matrix n n 𝕜 := A ⊙ B

/-- Definitional expansion of `multComp`. -/
theorem multComp_def (A B : Matrix n n 𝕜) : multComp A B = A ⊙ B := rfl

@[simp, grind =]
theorem multComp_apply (A B : Matrix n n 𝕜) (i j : n) :
    multComp A B i j = A i j * B i j := rfl

/-- `multComp` ($A \odot B$) preserves positive semidefiniteness. -/
theorem posSemidef_multComp {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (multComp A B).PosSemidef :=
  hA.hadamard hB

variable [DecidableEq n]

/-- The off-diagonal-zeroing operator $\mathrm{dg}(A) := \mathrm{diagonal}(\mathrm{diag}(A))$. -/
def dg (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Matrix.diagonal (Matrix.diag A)

/-- Definitional expansion of `dg`. -/
theorem dg_def (A : Matrix n n 𝕜) : dg A = Matrix.diagonal (Matrix.diag A) := rfl

@[simp, grind =]
theorem dg_apply (A : Matrix n n 𝕜) (i j : n) :
    dg A i j = if i = j then A i i else 0 := by
  simp [dg_def, Matrix.diagonal_apply]

/-- `dg` equals the Hadamard product with the identity matrix: $\mathrm{dg}(A) = 1 \odot A$. -/
theorem dg_eq_one_hadamard (A : Matrix n n 𝕜) : dg A = 1 ⊙ A := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- `dg` preserves positive semidefiniteness. -/
theorem posSemidef_dg {A : Matrix n n 𝕜} (hA : A.PosSemidef) : (dg A).PosSemidef := by
  rw [dg_def, posSemidef_diagonal_iff]
  intro i
  exact hA.diag_nonneg

variable [Fintype n]

/-- The **diagonal composition** $\mathrm{diag}(A, B) := \mathrm{dg}(A) \mathrm{dg}(B)$
(Section 2.3, Equation `\label{eq:diag}`). -/
def diagComp (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  dg A * dg B

/-- Definitional expansion of `diagComp`. -/
theorem diagComp_def (A B : Matrix n n 𝕜) : diagComp A B = dg A * dg B := rfl

/-- `diagComp A B` is the diagonal matrix with entries $A_{i,i} B_{i,i}$. -/
theorem diagComp_eq_diagonal (A B : Matrix n n 𝕜) :
    diagComp A B = Matrix.diagonal (fun i ↦ A i i * B i i) := by
  rw [diagComp_def, dg_def, dg_def, diagonal_mul_diagonal]
  rfl

/-- `diagComp A B` equals $\mathrm{dg}(A \odot B)$. -/
theorem diagComp_eq_dg_multComp (A B : Matrix n n 𝕜) :
    diagComp A B = dg (multComp A B) := by
  rw [diagComp_eq_diagonal, dg_def]
  rfl

/-- `diagComp` preserves positive semidefiniteness. -/
theorem posSemidef_diagComp {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (diagComp A B).PosSemidef := by
  rw [diagComp_eq_diagonal, posSemidef_diagonal_iff]
  intro i
  exact mul_nonneg hA.diag_nonneg hB.diag_nonneg

end MultAndDg

section Compositions

variable {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]

/-- The standard-basis spider partial isometry $U_{s,\mathrm{std}} : (\mathbb{K}^n \otimes
\mathbb{K}^n) \to \mathbb{K}^n$ with entries $(U_{s,\mathrm{std}})_{i,(j,k)} = \delta_{i,j}
\delta_{i,k}$. -/
def stdSpiderIsometry : Matrix n (n × n) 𝕜 :=
  Matrix.of fun i p ↦ if i = p.1 ∧ i = p.2 then 1 else 0

@[simp, grind =]
theorem stdSpiderIsometry_apply (i : n) (p : n × n) :
    stdSpiderIsometry i p = if i = p.1 ∧ i = p.2 then (1 : 𝕜) else 0 := rfl

variable [Fintype n]

/-- Conjugating a Kronecker product $X \otimes_k Y$ by `stdSpiderIsometry` yields the Hadamard
(entrywise) product $X \odot Y$. -/
theorem stdSpiderIsometry_mul_kronecker_mul_conjTranspose (X Y : Matrix n n 𝕜) :
    stdSpiderIsometry * (X ⊗ₖ Y) * stdSpiderIsometryᴴ = X ⊙ Y := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (j, j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (i, i)]
    · simp [stdSpiderIsometry_apply, conjTranspose_apply, kroneckerMap_apply]
    · intro p _ hp
      have h0 : ¬(i = p.1 ∧ i = p.2) := by
        rintro ⟨h1, h2⟩; exact hp (Prod.ext h1.symm h2.symm)
      simp [stdSpiderIsometry_apply, h0]
    · simp
  · intro p _ hp
    have h0 : ¬(j = p.1 ∧ j = p.2) := by
      rintro ⟨h1, h2⟩; exact hp (Prod.ext h1.symm h2.symm)
    simp [conjTranspose_apply, stdSpiderIsometry_apply, h0]
  · simp

/-- The spider partial isometry $U_s = \sum_i |i\rangle\langle ii| :
\mathrm{Matrix}\, n\, (n \times n)\, \mathbb{K}$ associated with an orthonormal basis
`U : Matrix.unitaryGroup n 𝕜`. -/
def spiderIsometry (U : Matrix.unitaryGroup n 𝕜) : Matrix n (n × n) 𝕜 :=
  ∑ i : n, (Matrix.of fun a (p : n × n) ↦
    (U : Matrix n n 𝕜) a i * star ((U : Matrix n n 𝕜) p.1 i) *
      star ((U : Matrix n n 𝕜) p.2 i) : Matrix n (n × n) 𝕜)

/-- Definitional expansion of `spiderIsometry`. -/
theorem spiderIsometry_def (U : Matrix.unitaryGroup n 𝕜) :
    spiderIsometry U =
      ∑ i : n, (Matrix.of fun a (p : n × n) ↦
        (U : Matrix n n 𝕜) a i * star ((U : Matrix n n 𝕜) p.1 i) *
          star ((U : Matrix n n 𝕜) p.2 i) : Matrix n (n × n) 𝕜) := rfl

/-- Factorization of `spiderIsometry U` as $U \cdot U_{s,\mathrm{std}} \cdot (U^\dagger \otimes_k
U^\dagger)$. -/
theorem spiderIsometry_eq_mul_stdSpiderIsometry (U : Matrix.unitaryGroup n 𝕜) :
    spiderIsometry U =
      (U : Matrix n n 𝕜) * stdSpiderIsometry *
        ((U : Matrix n n 𝕜)ᴴ ⊗ₖ (U : Matrix n n 𝕜)ᴴ) := by
  rw [Matrix.mul_assoc]
  ext a ⟨b, c⟩
  rw [spiderIsometry_def, Matrix.sum_apply]
  simp only [Matrix.of_apply, Matrix.mul_apply, stdSpiderIsometry_apply, kroneckerMap_apply,
    conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (i, i)]
  · simp [mul_assoc]
  · intro p _ hp
    have h0 : ¬(i = p.1 ∧ i = p.2) := by
      rintro ⟨h1, h2⟩; exact hp (Prod.ext h1.symm h2.symm)
    simp [h0]
  · simp

/-- At the identity unitary $U = 1$ (the standard basis), `spiderIsometry 1` is
`stdSpiderIsometry`. -/
@[simp]
theorem spiderIsometry_one :
    spiderIsometry (1 : Matrix.unitaryGroup n 𝕜) = stdSpiderIsometry := by
  rw [spiderIsometry_eq_mul_stdSpiderIsometry]
  simp

/-- The **spider composition** $\mathrm{spider}_U(A, B) := U_s (A \otimes B) U_s^\dagger$ with
respect to an explicit orthonormal basis `U : Matrix.unitaryGroup n 𝕜`
(Section 2.3, Equation `\label{eq:spider}`). -/
def spiderInBasis (U : Matrix.unitaryGroup n 𝕜) (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  spiderIsometry U * (A ⊗ₖ B) * (spiderIsometry U)ᴴ

/-- Definitional expansion of `spiderInBasis`. -/
theorem spiderInBasis_def (U : Matrix.unitaryGroup n 𝕜) (A B : Matrix n n 𝕜) :
    spiderInBasis U A B = spiderIsometry U * (A ⊗ₖ B) * (spiderIsometry U)ᴴ := rfl

/-- The **spider composition** $\mathrm{spider}(A, B) := U_s (A \otimes B) U_s^\dagger$ in the
eigenbasis of $B$ (Section 2.3, Equation `\label{eq:spider}`). -/
def spider (A : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.IsHermitian) : Matrix n n 𝕜 :=
  spiderInBasis hB.eigenvectorUnitary A B

/-- Definitional expansion of `spider`. -/
theorem spider_def (A : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    spider A hB = spiderInBasis hB.eigenvectorUnitary A B := rfl

/-- In any orthonormal basis `U`, `spiderInBasis U A B` is the conjugation by `U` of the Hadamard
product $(U^\dagger A U) \odot (U^\dagger B U)$. -/
theorem spiderInBasis_eq_conj_hadamard (U : Matrix.unitaryGroup n 𝕜) (A B : Matrix n n 𝕜) :
    spiderInBasis U A B =
      (U : Matrix n n 𝕜) *
        (((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)) ⊙
          ((U : Matrix n n 𝕜)ᴴ * B * (U : Matrix n n 𝕜))) *
        (U : Matrix n n 𝕜)ᴴ := by
  rw [spiderInBasis_def, spiderIsometry_eq_mul_stdSpiderIsometry,
    ← stdSpiderIsometry_mul_kronecker_mul_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ← conjTranspose_kronecker,
    Matrix.mul_assoc, mul_kronecker_mul]

/-- In the standard basis ($U = 1$), `spiderInBasis 1 A B` reduces to elementwise matrix
multiplication `multComp A B` ($A \odot B$). -/
@[simp]
theorem spiderInBasis_one_eq_multComp (A B : Matrix n n 𝕜) :
    spiderInBasis (1 : Matrix.unitaryGroup n 𝕜) A B = multComp A B := by
  rw [spiderInBasis_eq_conj_hadamard]
  simp [multComp_def]

/-- `spiderInBasis U` is symmetric in its two matrix arguments `A` and `B`:
$\mathrm{spider}_U(A, B) = \mathrm{spider}_U(B, A)$. -/
theorem spiderInBasis_comm (U : Matrix.unitaryGroup n 𝕜) (A B : Matrix n n 𝕜) :
    spiderInBasis U A B = spiderInBasis U B A := by
  rw [spiderInBasis_eq_conj_hadamard, spiderInBasis_eq_conj_hadamard, hadamard_comm]

/-- `spiderInBasis U` preserves positive semidefiniteness. -/
theorem posSemidef_spiderInBasis (U : Matrix.unitaryGroup n 𝕜) {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (spiderInBasis U A B).PosSemidef :=
  (hA.kronecker hB).mul_mul_conjTranspose_same (spiderIsometry U)

/-- `spider` in $B$'s eigenbasis preserves positive semidefiniteness. -/
theorem posSemidef_spider {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (spider A hB.1).PosSemidef :=
  posSemidef_spiderInBasis hB.1.eigenvectorUnitary hA hB

omit [DecidableEq n] in
/-- The **general projector-decomposition fuzz composition**
$\mathrm{fuzz}(A, B) := \sum_i x_i P_i A P_i$ for any projector decomposition $B = \sum_i x_i P_i$
(Section 2.3, Equation `\label{eq:fuzz}`). -/
def fuzzOfProjectors {ι : Type*} [Fintype ι] (P : ι → Matrix n n 𝕜) (x : ι → ℝ)
    (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  ∑ i : ι, (x i : 𝕜) • (P i * A * P i)

omit [DecidableEq n] in
/-- Definitional expansion of `fuzzOfProjectors`. -/
theorem fuzzOfProjectors_def {ι : Type*} [Fintype ι] (P : ι → Matrix n n 𝕜) (x : ι → ℝ)
    (A : Matrix n n 𝕜) :
    fuzzOfProjectors P x A = ∑ i : ι, (x i : 𝕜) • (P i * A * P i) := rfl

omit [DecidableEq n] in
/-- `fuzzOfProjectors` preserves positive semidefiniteness whenever every `P i` is Hermitian,
every weight `x i` is nonnegative, and `A` is positive semidefinite. -/
theorem posSemidef_fuzzOfProjectors {ι : Type*} [Fintype ι] {P : ι → Matrix n n 𝕜}
    (hP : ∀ i, (P i).IsHermitian) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    (fuzzOfProjectors P x A).PosSemidef := by
  rw [fuzzOfProjectors_def]
  refine posSemidef_sum _ fun i _ ↦ ?_
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hterm : (P i * A * P i).PosSemidef := by
    simpa only [(hP i).eq] using hA.conjTranspose_mul_mul_same (P i)
  exact hterm.smul (hx i)

/-- The **rank-one eigenbasis fuzz composition** $\mathrm{fuzz}_{U,x}(A) := \sum_i x_i P_i A P_i$
with respect to an orthonormal basis `U` and real weights `x : n → ℝ`. -/
def fuzzInBasis (U : Matrix.unitaryGroup n 𝕜) (x : n → ℝ) (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  fuzzOfProjectors (basisProjector U) x A

/-- Definitional expansion of `fuzzInBasis`. -/
theorem fuzzInBasis_def (U : Matrix.unitaryGroup n 𝕜) (x : n → ℝ) (A : Matrix n n 𝕜) :
    fuzzInBasis U x A =
      ∑ i : n, (x i : 𝕜) • (basisProjector U i * A * basisProjector U i) := rfl

/-- The **rank-one spectral fuzz composition** $\mathrm{fuzz}(A, B) := \sum_i x_i P_i A P_i$ in
$B$'s chosen orthonormal eigenbasis `hB.eigenvectorUnitary`. -/
def fuzz (A : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.IsHermitian) : Matrix n n 𝕜 :=
  fuzzInBasis hB.eigenvectorUnitary hB.eigenvalues A

/-- Definitional expansion of `fuzz`. -/
theorem fuzz_def (A : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    fuzz A hB = fuzzInBasis hB.eigenvectorUnitary hB.eigenvalues A := rfl

/-- The **canonical basis-independent eigenspace fuzz composition**
$\mathrm{fuzz}_{\mathrm{spec}}(A, B) := \sum_{\mu \in \mathrm{spec}(B)} \mu P_\mu A P_\mu$,
where $P_\mu = \mathrm{eigenspaceProjector}\, B\, \mu$ are the orthogonal projectors onto the
distinct eigenspaces of $B$ (Section 2.3, Equation `\label{eq:fuzz}`). Unlike rank-one `spider`,
`fuzzSpectral` preserves coherences inside degenerate eigenspaces of $B$. -/
def fuzzSpectral (A : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.IsHermitian) : Matrix n n 𝕜 :=
  ∑ μ ∈ Finset.image hB.eigenvalues Finset.univ,
    (μ : 𝕜) • (eigenspaceProjector B μ * A * eigenspaceProjector B μ)

/-- Definitional expansion of `fuzzSpectral`. -/
theorem fuzzSpectral_def (A : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    fuzzSpectral A hB =
      ∑ μ ∈ Finset.image hB.eigenvalues Finset.univ,
        (μ : 𝕜) • (eigenspaceProjector B μ * A * eigenspaceProjector B μ) := rfl

/-- `fuzzSpectral` preserves positive semidefiniteness for positive semidefinite `A` and `B`. -/
theorem posSemidef_fuzzSpectral {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fuzzSpectral A hB.1).PosSemidef := by
  rw [fuzzSpectral_def]
  refine posSemidef_sum _ fun μ hμ ↦ ?_
  rcases Finset.mem_image.mp hμ with ⟨i, _, rfl⟩
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hterm :
      (eigenspaceProjector B (hB.1.eigenvalues i) * A *
        eigenspaceProjector B (hB.1.eigenvalues i)).PosSemidef := by
    simpa only [(isHermitian_eigenspaceProjector B _).eq] using
      hA.conjTranspose_mul_mul_same (eigenspaceProjector B (hB.1.eigenvalues i))
  exact hterm.smul (hB.eigenvalues_nonneg i)

/-- Diagonal form of `fuzzInBasis U x A` in the basis `U`:
$\mathrm{fuzz}_{U,x}(A) = U \mathrm{diag}(i \mapsto x_i (U^\dagger A U)_{i,i}) U^\dagger$. -/
theorem fuzzInBasis_eq_conj_diagonal (U : Matrix.unitaryGroup n 𝕜) (x : n → ℝ)
    (A : Matrix n n 𝕜) :
    fuzzInBasis U x A =
      (U : Matrix n n 𝕜) *
        Matrix.diagonal
          (fun i ↦ (x i : 𝕜) * ((U : Matrix n n 𝕜)ᴴ * A * (U : Matrix n n 𝕜)) i i) *
        (U : Matrix n n 𝕜)ᴴ := by
  rw [fuzzInBasis_def, conj_diagonal_eq_sum_basisProjector]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisProjector_mul_mul_basisProjector, smul_smul]

/-- When $B = U \mathrm{diag}(x) U^\dagger$ is diagonal in the basis `U`, `spiderInBasis U A B`
coincides with the rank-one basis fuzz `fuzzInBasis U x A`. -/
theorem spiderInBasis_eq_fuzzInBasis_of_diag (U : Matrix.unitaryGroup n 𝕜) (x : n → ℝ)
    (A : Matrix n n 𝕜) :
    spiderInBasis U A
        ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ x) * (U : Matrix n n 𝕜)ᴴ) =
      fuzzInBasis U x A := by
  rw [spiderInBasis_eq_conj_hadamard, fuzzInBasis_eq_conj_diagonal]
  have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  have hB :
      (U : Matrix n n 𝕜)ᴴ *
          ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ x) * (U : Matrix n n 𝕜)ᴴ) *
          (U : Matrix n n 𝕜) =
        Matrix.diagonal (RCLike.ofReal ∘ x) := by
    calc (U : Matrix n n 𝕜)ᴴ *
            ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ x) * (U : Matrix n n 𝕜)ᴴ) *
            (U : Matrix n n 𝕜)
        = ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
            Matrix.diagonal (RCLike.ofReal ∘ x) *
            ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ x) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  rw [hB]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [diagonal_apply_ne _ hij]

/-- In $B$'s eigenbasis, `spider A hB` and the rank-one eigenbasis `fuzz A hB` coincide. -/
theorem spider_eq_fuzz (A : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    spider A hB = fuzz A hB := by
  rw [spider_def, fuzz_def, ← spiderInBasis_eq_fuzzInBasis_of_diag]
  congr 1
  exact hB.spectral_theorem

/-- When `B` has simple spectrum (distinct eigenvalues), canonical eigenspace `fuzzSpectral A hB`
coincides with rank-one `fuzz A hB` (and hence with `spider A hB`). -/
theorem fuzzSpectral_eq_fuzz_of_injective (A : Matrix n n 𝕜) {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hinj : Function.Injective hB.eigenvalues) :
    fuzzSpectral A hB = fuzz A hB := by
  rw [fuzzSpectral_def, fuzz_def, fuzzInBasis_def, Finset.sum_image (fun i _ j _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : Finset.univ.filter (fun j : n ↦ hB.eigenvalues j = hB.eigenvalues i) = {i} := by
    ext j; simp [hinj.eq_iff]
  rw [eigenspaceProjector_eq_sum_eigenProjector hB, hfilt, Finset.sum_singleton, eigenProjector_def]

/-- `fuzzSpectral` and `spider` genuinely differ when `B` has a degenerate eigenspace: for
$B = I_2$ and a trace-$1$ normalized density matrix $A$ not diagonal in `isHermitian_one`'s
eigenbasis, $\mathrm{fuzz}_{\mathrm{spec}}(A, I_2) = A \ne \mathrm{spider}(A, I_2)$. -/
theorem exists_fuzzSpectral_ne_spider :
    ∃ (A B : Matrix (Fin 2) (Fin 2) 𝕜) (hB : B.IsHermitian),
      IsNormalizedDensity A ∧ IsNormalizedDensity B ∧ A.trace = 1 ∧
      fuzzSpectral A hB ≠ spider A hB := by
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  have hB : B.IsHermitian := isHermitian_one
  let U := hB.eigenvectorUnitary
  let M : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 / 2 : 𝕜), 1 / 4], ![1 / 4, 1 / 2]]
  let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
    (U : Matrix (Fin 2) (Fin 2) 𝕜) * M * (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ
  have hU₁ : (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * (U : Matrix (Fin 2) (Fin 2) 𝕜) = 1 :=
    Unitary.coe_star_mul_self U
  have hU₂ : (U : Matrix (Fin 2) (Fin 2) 𝕜) * (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  have hM_psd : M.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    · have hval : star x ⬝ᵥ (M *ᵥ x) =
          (1 / 4 : 𝕜) * (star (x 0) * x 0 + star (x 1) * x 1) +
            (1 / 4 : 𝕜) * (star (x 0 + x 1) * (x 0 + x 1)) := by
        simp [M, dotProduct, mulVec, Fin.sum_univ_two, star_add]
        ring
      rw [hval]
      have hnn (z : 𝕜) : (0 : 𝕜) ≤ star z * z := star_mul_self_nonneg z
      have h14 : (0 : 𝕜) ≤ (1 / 4 : 𝕜) := by simp
      exact add_nonneg (mul_nonneg h14 (add_nonneg (hnn (x 0)) (hnn (x 1))))
        (mul_nonneg h14 (hnn (x 0 + x 1)))
  have h1M_psd : (1 - M).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    · have hval : star x ⬝ᵥ ((1 - M) *ᵥ x) =
          (1 / 4 : 𝕜) * (star (x 0) * x 0 + star (x 1) * x 1) +
            (1 / 4 : 𝕜) * (star (x 0 - x 1) * (x 0 - x 1)) := by
        simp [M, dotProduct, mulVec, Fin.sum_univ_two, star_sub]
        ring
      rw [hval]
      have hnn (z : 𝕜) : (0 : 𝕜) ≤ star z * z := star_mul_self_nonneg z
      have h14 : (0 : 𝕜) ≤ (1 / 4 : 𝕜) := by simp
      exact add_nonneg (mul_nonneg h14 (add_nonneg (hnn (x 0)) (hnn (x 1))))
        (mul_nonneg h14 (hnn (x 0 - x 1)))
  have hA_norm : IsNormalizedDensity A := by
    refine ⟨hM_psd.mul_mul_conjTranspose_same _, ?_⟩
    have h1A : 1 - A =
        (U : Matrix (Fin 2) (Fin 2) 𝕜) * (1 - M) * (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU₂]
    rw [h1A]
    exact h1M_psd.mul_mul_conjTranspose_same _
  have hB_norm : IsNormalizedDensity B := by
    refine ⟨PosSemidef.one, ?_⟩
    simpa [B] using (PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) 𝕜).PosSemidef)
  have hAtr : A.trace = 1 := by
    rw [trace_mul_cycle, hU₁, Matrix.one_mul, trace, Fin.sum_univ_two]
    simp [M]
    norm_num
  have hfuzz : fuzzSpectral A hB = A := by
    have heig : ∀ i : Fin 2, hB.eigenvalues i = 1 := fun i ↦ by
      rw [hB.eigenvalues_eq]
      have hnorm : ‖(hB.eigenvectorBasis i : EuclideanSpace 𝕜 (Fin 2))‖ = 1 :=
        hB.eigenvectorBasis.orthonormal.1 i
      have hdot : star (⇑(hB.eigenvectorBasis i)) ⬝ᵥ (⇑(hB.eigenvectorBasis i)) = 1 := by
        have hinner := EuclideanSpace.inner_eq_star_dotProduct
          (hB.eigenvectorBasis i) (hB.eigenvectorBasis i)
        have h1 : @inner 𝕜 _ _ (hB.eigenvectorBasis i) (hB.eigenvectorBasis i) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
        rw [h1, dotProduct_comm] at hinner
        exact hinner.symm
      simp [B, hdot]
    have himg : Finset.image hB.eigenvalues Finset.univ = {1} := by
      ext x; simp [heig, eq_comm]
    have hp1 : eigenspaceProjector B 1 = 1 := by
      have h := sum_eigenspaceProjector_eq_one hB
      rwa [himg, Finset.sum_singleton] at h
    rw [fuzzSpectral_def, himg, Finset.sum_singleton, hp1]
    simp
  have hspider : spider A hB = (1 / 2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [spider_def, spiderInBasis_eq_conj_hadamard]
    have hUAU : (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * A * (U : Matrix (Fin 2) (Fin 2) 𝕜) = M := by
      calc (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ *
              ((U : Matrix (Fin 2) (Fin 2) 𝕜) * M * (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ) *
              (U : Matrix (Fin 2) (Fin 2) 𝕜)
          = ((U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * (U : Matrix (Fin 2) (Fin 2) 𝕜)) * M *
              ((U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * (U : Matrix (Fin 2) (Fin 2) 𝕜)) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [hU₁, Matrix.one_mul, Matrix.mul_one]
    have hUBU : (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * B * (U : Matrix (Fin 2) (Fin 2) 𝕜) = 1 := by
      simp [B, hU₁]
    rw [hUAU, hUBU]
    have hhad :
        M ⊙ (1 : Matrix (Fin 2) (Fin 2) 𝕜) = (1 / 2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    rw [hhad, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    exact congrArg ((1 / 2 : 𝕜) • ·) hU₂
  refine ⟨A, B, hB, hA_norm, hB_norm, hAtr, ?_⟩
  rw [hfuzz, hspider]
  intro heq
  have hM_eq : M = (1 / 2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    calc M = (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * A * (U : Matrix (Fin 2) (Fin 2) 𝕜) := by
            calc M = ((U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * (U : Matrix (Fin 2) (Fin 2) 𝕜)) * M *
                      ((U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * (U : Matrix (Fin 2) (Fin 2) 𝕜)) := by
                      rw [hU₁, Matrix.one_mul, Matrix.mul_one]
              _ = _ := by simp only [A, Matrix.mul_assoc]
      _ = (U : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ * ((1 / 2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) *
            (U : Matrix (Fin 2) (Fin 2) 𝕜) := by rw [heq]
      _ = (1 / 2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU₁]
  have h01 := congrFun (congrFun hM_eq 0) 1
  simp [M] at h01

/-- `fuzzInBasis U x A` preserves positive semidefiniteness whenever $A \ge 0$ and $x_i \ge 0$. -/
theorem posSemidef_fuzzInBasis (U : Matrix.unitaryGroup n 𝕜) {x : n → ℝ}
    (hx : ∀ i, 0 ≤ x i) {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    (fuzzInBasis U x A).PosSemidef :=
  posSemidef_fuzzOfProjectors (isHermitian_basisProjector U) hx hA

/-- `fuzz A hB.1` preserves positive semidefiniteness for positive semidefinite `A` and `B`. -/
theorem posSemidef_fuzz {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fuzz A hB.1).PosSemidef :=
  posSemidef_fuzzInBasis hB.1.eigenvectorUnitary hB.eigenvalues_nonneg hA

/-- Spectral expansion of the positive square root $B^{1/2} = \sum_i \sqrt{\lambda_i} P_i$ for a
positive semidefinite matrix `B`. -/
theorem sqrt_eq_sum_eigenProjector {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    CFC.sqrt B = ∑ i : n, (Real.sqrt (hB.1.eigenvalues i) : 𝕜) • eigenProjector hB.1 i := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ B, cfc_eq_sum_eigenProjector hB.1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.coe_toNNReal _ (hB.eigenvalues_nonneg i)]

end Compositions

section Phaser

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The **phaser composition** (quantum Bayesian update) $\mathrm{phaser}(A, B) :=
B^{1/2} A B^{1/2}$ (Section 2.3, Equation `\label{eq:phaser}`). -/
def phaser (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  CFC.sqrt B * A * CFC.sqrt B

/-- Definitional expansion of `phaser`. -/
theorem phaser_def (A B : Matrix n n 𝕜) :
    phaser A B = CFC.sqrt B * A * CFC.sqrt B := rfl

/-- `phaser` preserves Hermiticity whenever `A` is Hermitian. -/
theorem isHermitian_phaser {A : Matrix n n 𝕜} (hA : A.IsHermitian) (B : Matrix n n 𝕜) :
    (phaser A B).IsHermitian := by
  rw [phaser_def]
  exact isHermitian_sqrt_mul_mul_sqrt B hA

/-- `phaser` preserves positive semidefiniteness whenever `A` is positive semidefinite. -/
theorem posSemidef_phaser {A : Matrix n n 𝕜} (hA : A.PosSemidef) (B : Matrix n n 𝕜) :
    (phaser A B).PosSemidef := by
  rw [phaser_def]
  have hsqrt : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).1.eq
  simpa only [hsqrt] using hA.conjTranspose_mul_mul_same (CFC.sqrt B)

/-- Composing any positive semidefinite matrix `M` with itself via `phaser` yields its matrix
square `M * M`. -/
theorem phaser_self_eq_mul_self {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    phaser M M = M * M := by
  rw [phaser_def]
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  calc CFC.sqrt M * M * CFC.sqrt M
      = CFC.sqrt M * (CFC.sqrt M * CFC.sqrt M) * CFC.sqrt M := by nth_rw 2 [← hsq]
    _ = (CFC.sqrt M * CFC.sqrt M) * (CFC.sqrt M * CFC.sqrt M) := by simp only [Matrix.mul_assoc]
    _ = M * M := by rw [hsq]

/-- Composing any Hermitian matrix `M` with itself via `fuzz` yields its matrix square `M * M`. -/
theorem fuzz_self_eq_mul_self {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    fuzz M hM = M * M := by
  rw [fuzz_def, fuzzInBasis_eq_conj_diagonal]
  set U := hM.eigenvectorUnitary
  have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  have hdiag : (U : Matrix n n 𝕜)ᴴ * M * (U : Matrix n n 𝕜) =
      Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using h
  rw [hdiag]
  have hspec : M = (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
      (U : Matrix n n 𝕜)ᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hM.spectral_theorem
  conv_rhs => rw [hspec]
  calc (U : Matrix n n 𝕜) *
          Matrix.diagonal
            (fun i ↦ (hM.eigenvalues i : 𝕜) *
              (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)) i i) *
          (U : Matrix n n 𝕜)ᴴ
      = (U : Matrix n n 𝕜) *
          (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
            ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
            Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)) *
          (U : Matrix n n 𝕜)ᴴ := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
        simp
    _ = ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
          (U : Matrix n n 𝕜)ᴴ) *
        ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
          (U : Matrix n n 𝕜)ᴴ) := by
        simp only [Matrix.mul_assoc]

/-- Composing any Hermitian matrix `M` with itself via canonical eigenspace `fuzzSpectral` yields
its matrix square `M * M`. -/
theorem fuzzSpectral_self_eq_mul_self {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    fuzzSpectral M hM = M * M := by
  rw [fuzzSpectral_def]
  calc ∑ μ ∈ Finset.image hM.eigenvalues Finset.univ,
          (μ : 𝕜) • (eigenspaceProjector M μ * M * eigenspaceProjector M μ)
      = ∑ μ ∈ Finset.image hM.eigenvalues Finset.univ,
          ((μ : 𝕜) • eigenspaceProjector M μ) * M := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [eigenspaceProjector_mul_self_eq hM μ, Matrix.smul_mul,
          eigenspaceProjector_mul_self, smul_smul, Matrix.smul_mul,
          eigenspaceProjector_mul_self_eq hM μ, smul_smul]
    _ = (∑ μ ∈ Finset.image hM.eigenvalues Finset.univ,
          (μ : 𝕜) • eigenspaceProjector M μ) * M := (Finset.sum_mul _ _ _).symm
    _ = M * M := by rw [spectral_sum_eigenspaceProjector hM]

/-- When $A = U \mathrm{diag}(a) U^\dagger$ and $B = U \mathrm{diag}(b) U^\dagger$ are both
diagonal in the same orthonormal basis `U` with $b_i \ge 0$, `phaser A B` equals
$U \mathrm{diag}(i \mapsto a_i b_i) U^\dagger$. -/
theorem phaser_eq_conj_diagonal_of_same_basis (U : Matrix.unitaryGroup n 𝕜)
    (a b : n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    phaser
        ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ)
        ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ) =
      (U : Matrix n n 𝕜) * Matrix.diagonal (fun i ↦ ((a i * b i : ℝ) : 𝕜)) *
        (U : Matrix n n 𝕜)ᴴ := by
  set B := (U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ b) * (U : Matrix n n 𝕜)ᴴ
  set S := (U : Matrix n n 𝕜) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (b i) : 𝕜)) * (U : Matrix n n 𝕜)ᴴ
  have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  have hB_psd : B.PosSemidef := by
    refine PosSemidef.mul_mul_conjTranspose_same ?_ (U : Matrix n n 𝕜)
    rw [posSemidef_diagonal_iff]
    intro i; exact RCLike.ofReal_nonneg.mpr (hb i)
  have hS_psd : S.PosSemidef := by
    refine PosSemidef.mul_mul_conjTranspose_same ?_ (U : Matrix n n 𝕜)
    rw [posSemidef_diagonal_iff]
    intro i; exact RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg (b i))
  have hS_sq : S * S = B := by
    calc S * S
        = (U : Matrix n n 𝕜) *
            (Matrix.diagonal (fun i ↦ (Real.sqrt (b i) : 𝕜)) *
              ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
              Matrix.diagonal (fun i ↦ (Real.sqrt (b i) : 𝕜))) *
            (U : Matrix n n 𝕜)ᴴ := by
          simp only [S, Matrix.mul_assoc]
      _ = B := by
          rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
          have hdiag_eq :
              (fun i ↦ (Real.sqrt (b i) : 𝕜) * (Real.sqrt (b i) : 𝕜)) = RCLike.ofReal ∘ b := by
            ext i
            simp only [Function.comp_apply, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hb i)]
          rw [hdiag_eq]
  have hsqrt : CFC.sqrt B = S :=
    (CFC.sqrt_eq_iff B S hB_psd.nonneg hS_psd.nonneg).mpr hS_sq
  rw [phaser_def, hsqrt]
  calc S * ((U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ a) * (U : Matrix n n 𝕜)ᴴ) * S
      = (U : Matrix n n 𝕜) *
          (Matrix.diagonal (fun i ↦ (Real.sqrt (b i) : 𝕜)) *
            ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
            Matrix.diagonal (RCLike.ofReal ∘ a) *
            ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (b i) : 𝕜))) *
          (U : Matrix n n 𝕜)ᴴ := by
        simp only [S, Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * Matrix.diagonal (fun i ↦ ((a i * b i : ℝ) : 𝕜)) *
          (U : Matrix n n 𝕜)ᴴ := by
        rw [hU, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]
        have hdiag_eq :
            (fun i ↦ (Real.sqrt (b i) : 𝕜) * (RCLike.ofReal ∘ a) i * (Real.sqrt (b i) : 𝕜)) =
              (fun i ↦ ((a i * b i : ℝ) : 𝕜)) := by
          ext i
          simp only [Function.comp_apply, ← RCLike.ofReal_mul]
          congr 1
          calc Real.sqrt (b i) * a i * Real.sqrt (b i)
              = a i * (Real.sqrt (b i) * Real.sqrt (b i)) := by ring
            _ = a i * b i := by rw [Real.mul_self_sqrt (hb i)]
        rw [hdiag_eq]

end Phaser

end Papers.arxiv_2105_05748
