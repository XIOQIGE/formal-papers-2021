module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Bárány, Jozsef Solymosi, "Smaller
   Gershgorin disks for multiple eigenvalues for complex matrices", arXiv:2109.09000,
   https://arxiv.org/abs/2109.09000. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2109_09000.RowMedian

import Papers.arxiv_2109_09000.NormalMatrices

/-!
# Almost Symmetric Matrices and Asymmetry-Adjusted Gershgorin Disks

This module formalizes Section 6 (`\label{sec:symm}`) of Imre Bárány and József Solymosi, *Smaller
Gershgorin disks for multiple eigenvalues for complex matrices* (`arXiv:2109.09000`,
`Gersh2022Oct.tex`), covering:

1. **Non-orthogonal eigenvector perturbation example**: the `2 × 2` real matrix
   `nearlySymmPerturbExample ε = [[1, ε], [0, 1 + ε]]`, whose distinct eigenvalues `1` and `1 + ε`
   (`ε ≠ 0`) have eigenvectors `![1, 0]` and `![1, 1]` with inner product `1` independent of `ε`.
2. **Row-column asymmetry parameters**: the signed row-column sum asymmetry
   `signedRowColAsymmetry` ($\Delta(A) = \max_i \lvert \sum_j (A_{i,j} - A_{j,i}) \rvert$), its
   vanishing on doubly stochastic matrices, the entrywise $\ell_1$ asymmetry
   `entrywiseRowColAsymmetry` ($\Delta_1(A) = \max_i \sum_j \lvert A_{i,j} - A_{j,i} \rvert$), the
   $\ell_2$ asymmetry `l2RowColAsymmetry`
   ($\Delta_2(A) = \max_i \sqrt{\sum_j (A_{i,j} - A_{j,i})^2}$), symmetry characterizations, and
   sharp comparisons $\Delta(A) \le \Delta_1(A)$, $\Delta_2(A) \le \Delta_1(A)$, and
   $\Delta(A) \le \sqrt{n}\,\Delta_2(A)$.
3. **Biorthogonality of right and left eigenvectors**: orthogonality of eigenvectors of `A` and `Aᵀ`
   associated with distinct eigenvalues, in both algebraic (`v ⬝ᵥ w = 0`) and complex Hermitian
   (`star v ⬝ᵥ w = 0` for `star μ₁ ≠ μ₂`) forms.
4. **Counterexample to the literal $\Delta(A)$ bound**: an explicit `6 × 6` integer-entry matrix
   `almostSymmCounterexample` satisfying every standing assumption of Section 6 ($n = 6 \ge 3$,
   $\Delta(A) = 0$, unique zero-augmented row medians, and distinct eigenvalues `0` and `4`) for
   which no disk $D(A_{i,i}, r_i + \sqrt{6}(\Delta(A) + \lvert 0 - 4 \rvert))$ contains `0` and `4`.
5. **Sharp repaired almost-symmetric Gershgorin theorems**: for any real `n × n` matrix `A` and any
   two distinct complex eigenvalues `μ₁ ≠ μ₂` (including conjugate non-real pairs `μ₂ = star μ₁`),
   both `μ₁` and `μ₂` lie in a common closed disk
   `Metric.closedBall (A i i : ℂ) (r_i + √n * (Δ₂(A) + ‖μ₁ - μ₂‖))` (and hence also with `Δ₁(A)`),
   together with real-eigenvalue specializations and a concrete non-normal `3 × 3` witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09000`:

- **Perturbation example**:
  - `nearlySymmPerturbExample`, `nearlySymmPerturbExample_def`, `nearlySymmPerturbExample_zero`,
    `nearlySymmPerturbExample_mulVec_fst`, `nearlySymmPerturbExample_mulVec_snd`,
    `hasEigenvalue_and_dotProduct_nearlySymmPerturbExample`.
- **Asymmetry parameters**:
  - `signedRowColAsymmetry`, `signedRowColAsymmetry_def`, `signedRowColAsymmetry_nonneg`,
    `abs_sum_sub_le_signedRowColAsymmetry`, `abs_rowSum_sub_colSum_le_signedRowColAsymmetry`,
    `signedRowColAsymmetry_eq_sup'`, `signedRowColAsymmetry_transpose`,
    `signedRowColAsymmetry_eq_zero_iff`, `signedRowColAsymmetry_eq_zero_of_isSymm`,
    `signedRowColAsymmetry_eq_zero_of_doublyStochastic`.
  - `entrywiseRowColAsymmetry`, `entrywiseRowColAsymmetry_def`, `entrywiseRowColAsymmetry_nonneg`,
    `sum_abs_sub_le_entrywiseRowColAsymmetry`, `entrywiseRowColAsymmetry_eq_sup'`,
    `entrywiseRowColAsymmetry_transpose`, `entrywiseRowColAsymmetry_eq_zero_iff`.
  - `l2RowColAsymmetry`, `l2RowColAsymmetry_def`, `l2RowColAsymmetry_nonneg`,
    `sqrt_sum_sq_sub_le_l2RowColAsymmetry`, `l2RowColAsymmetry_eq_sup'`,
    `l2RowColAsymmetry_transpose`, `l2RowColAsymmetry_eq_zero_iff`.
  - `signedRowColAsymmetry_le_entrywiseRowColAsymmetry`,
    `l2RowColAsymmetry_le_entrywiseRowColAsymmetry`,
    `signedRowColAsymmetry_le_sqrt_mul_l2RowColAsymmetry`.
- **Right/left eigenvector biorthogonality**:
  - `dotProduct_eq_zero_of_mulVec_of_transpose_mulVec`,
    `star_dotProduct_eq_zero_of_real_mulVec_of_transpose_mulVec`.
- **Counterexample to the literal $\Delta(A)$ disk bound**:
  - `almostSymmCounterexample`, `almostSymmCounterexample_def`,
    `signedRowColAsymmetry_almostSymmCounterexample`, `rowZeroMedian_almostSymmCounterexample`,
    `reducedGershgorinRadius_almostSymmCounterexample`, `counterexample_thm_symm_signedAsymmetry`.
- **Repaired almost-symmetric disk theorems and witness**:
  - `exists_mem_closedBall_l2RowColAsymmetry`, `exists_mem_closedBall_entrywiseRowColAsymmetry`,
    `exists_mem_closedBall_l2RowColAsymmetry_real`,
    `exists_mem_closedBall_entrywiseRowColAsymmetry_real`.
  - `almostSymmWitnessMatrix`, `almostSymmWitnessMatrix_def`,
    `exists_mem_closedBall_almostSymmWitnessMatrix`.

## Source correspondence

- `Gersh2022Oct.tex` (`arXiv:2109.09000`), Section 6
  (`\label{sec:symm}`):
  - `2 × 2` non-orthogonal perturbation example (lines 358–363): `nearlySymmPerturbExample`,
    `hasEigenvalue_and_dotProduct_nearlySymmPerturbExample`.
  - Signed row-column asymmetry parameter $\Delta(A)$ and doubly stochastic remark (lines 367–370):
    `signedRowColAsymmetry`, `abs_rowSum_sub_colSum_le_signedRowColAsymmetry`,
    `signedRowColAsymmetry_eq_zero_iff`, `signedRowColAsymmetry_eq_zero_of_doublyStochastic`.
  - Orthogonality of eigenvectors of $A$ and $A^T$ for distinct eigenvalues (line 372):
    `dotProduct_eq_zero_of_mulVec_of_transpose_mulVec`,
    `star_dotProduct_eq_zero_of_real_mulVec_of_transpose_mulVec`.
  - Almost-symmetric reduced Gershgorin theorem `\label{th:symm}` (lines 385–430):
    counterexample to the literal $\Delta(A)$ statement in `almostSymmCounterexample` and
    `counterexample_thm_symm_signedAsymmetry`; repaired statements using $\Delta_2(A)$ and
    $\Delta_1(A)$ in `exists_mem_closedBall_l2RowColAsymmetry`,
    `exists_mem_closedBall_entrywiseRowColAsymmetry`,
    `exists_mem_closedBall_l2RowColAsymmetry_real`, and
    `exists_mem_closedBall_entrywiseRowColAsymmetry_real`.

## Formalization Notes

In `Gersh2022Oct.tex` (`arXiv:2109.09000`), lines 385–387 (Theorem 6.1, `\label{th:symm}`) state
the disk radius
$\rho_i = r_i + \sqrt{n}(\Delta(A) + \lvert \lambda - \mu \rvert)$ using the signed row-column sum
difference $\Delta(A) = \max_i \lvert \sum_j (a_{i,j} - a_{j,i}) \rvert$. In the display on lines
424–425, the coordinate bound $\lvert \beta w_j \rvert \le \sqrt{n}$ is factored outside
$\left\lvert \beta \sum_{j=1}^n w_j (a_{j,i} - a_{i,j}) \right\rvert$ without taking absolute
values inside the sum; when $w_j$ varies with $j$, cancellations in $\sum_j (a_{j,i} - a_{i,j})$
need not persist in $\sum_j w_j (a_{j,i} - a_{i,j})$. Moreover, for conjugate non-real eigenvalues
$\mu = \overline{\lambda}$ of a real matrix, algebraic orthogonality $v \cdot w_0 = 0$ does not
bound the Euclidean norm of $\alpha v + \beta w_0$, whereas replacing $w_0$ by $\overline{w_0}$
yields a left eigenvector for $\lambda$ satisfying Hermitian orthogonality
$\overline{v} \cdot \overline{w_0} = 0$. A $6 \times 6$ real matrix with $\Delta(A) = 0$, unique
zero-augmented medians, and eigenvalues $0$ and $4$ violating the literal $\Delta(A)$ bound is
verified in `counterexample_thm_symm_signedAsymmetry`, and the sharp repaired bounds with
$\Delta_2(A)$ and $\Delta_1(A)$ are proved for all distinct complex eigenvalues in
`exists_mem_closedBall_l2RowColAsymmetry` and `exists_mem_closedBall_entrywiseRowColAsymmetry`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2109_09000

open Matrix

/-! ### `2 × 2` Non-Orthogonal Perturbation Example -/

section PerturbExample

/-- The `2 × 2` upper-triangular perturbation `[[1, ε], [0, 1 + ε]]` of the identity matrix, whose
eigenvectors for `ε ≠ 0` have dot product `1` regardless of the magnitude of `ε`. -/
def nearlySymmPerturbExample (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => ε
    | 1, 0 => 0
    | 1, 1 => 1 + ε

/-- Definitional expansion of `nearlySymmPerturbExample`. -/
theorem nearlySymmPerturbExample_def (ε : ℝ) :
    nearlySymmPerturbExample ε = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => ε
      | 1, 0 => 0
      | 1, 1 => 1 + ε := by rfl

/-- At `ε = 0`, `nearlySymmPerturbExample 0` is the `2 × 2` identity matrix. -/
@[simp]
theorem nearlySymmPerturbExample_zero : nearlySymmPerturbExample 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nearlySymmPerturbExample_def]

/-- The vector `![1, 0]` is a right eigenvector of `nearlySymmPerturbExample ε` with eigenvalue `1`.
-/
theorem nearlySymmPerturbExample_mulVec_fst (ε : ℝ) :
    nearlySymmPerturbExample ε *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0] := by
  ext i
  fin_cases i <;> simp [nearlySymmPerturbExample_def, mulVec, dotProduct, Fin.sum_univ_two]

/-- The vector `![1, 1]` is a right eigenvector of `nearlySymmPerturbExample ε` with eigenvalue
`1 + ε`. -/
theorem nearlySymmPerturbExample_mulVec_snd (ε : ℝ) :
    nearlySymmPerturbExample ε *ᵥ ![1, 1] = (1 + ε) • ![1, 1] := by
  ext i
  fin_cases i <;>
    simp [nearlySymmPerturbExample_def, mulVec, dotProduct, Fin.sum_univ_two, add_comm]

/-- For every `ε ≠ 0`, `nearlySymmPerturbExample ε` has distinct eigenvalues `1` and `1 + ε` with
corresponding eigenvectors `![1, 0]` and `![1, 1]` whose dot product equals `1` independent of `ε`.
-/
theorem hasEigenvalue_and_dotProduct_nearlySymmPerturbExample {ε : ℝ} (hε : ε ≠ 0) :
    (1 : ℝ) ≠ 1 + ε ∧
      Module.End.HasEigenvalue (Matrix.toLin' (nearlySymmPerturbExample ε)) 1 ∧
      Module.End.HasEigenvalue (Matrix.toLin' (nearlySymmPerturbExample ε)) (1 + ε) ∧
      nearlySymmPerturbExample ε *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0] ∧
      nearlySymmPerturbExample ε *ᵥ ![1, 1] = (1 + ε) • ![1, 1] ∧
      (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 1] = 1 := by
  have hv₁_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  have hv₂_ne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  refine ⟨fun h ↦ hε (by linarith), ?_, ?_, nearlySymmPerturbExample_mulVec_fst ε,
    nearlySymmPerturbExample_mulVec_snd ε, ?_⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (nearlySymmPerturbExample_mulVec_fst ε), hv₁_ne⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (nearlySymmPerturbExample_mulVec_snd ε), hv₂_ne⟩
  · simp [dotProduct, Fin.sum_univ_two]

end PerturbExample

/-! ### Row-Column Asymmetry Parameters `Δ(A)`, `Δ₁(A)`, and `Δ₂(A)` -/

section AsymmetryParameters

variable {n : ℕ}

private lemma le_sup_toNNReal {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i) (i : Fin n) :
    g i ≤ NNReal.toReal (Finset.univ.sup fun k : Fin n ↦ Real.toNNReal (g k)) := by
  rw [← Real.coe_toNNReal (g i) (hg i)]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun k : Fin n ↦ Real.toNNReal (g k)) (Finset.mem_univ i))

private lemma sup_toNNReal_le {g : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B) (hle : ∀ i, g i ≤ B) :
    NNReal.toReal (Finset.univ.sup fun k : Fin n ↦ Real.toNNReal (g k)) ≤ B := by
  rw [← Real.coe_toNNReal B hB]
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ Real.toNNReal_le_toNNReal (hle i))

private lemma sup_toNNReal_mono {g₁ g₂ : Fin n → ℝ} (hg₂ : ∀ i, 0 ≤ g₂ i)
    (hle : ∀ i, g₁ i ≤ g₂ i) :
    NNReal.toReal (Finset.univ.sup fun k : Fin n ↦ Real.toNNReal (g₁ k)) ≤
      NNReal.toReal (Finset.univ.sup fun k : Fin n ↦ Real.toNNReal (g₂ k)) :=
  sup_toNNReal_le (NNReal.coe_nonneg _) fun i ↦ (hle i).trans (le_sup_toNNReal hg₂ i)

private lemma sup_toNNReal_eq_zero_iff {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i) :
    NNReal.toReal (Finset.univ.sup fun k : Fin n ↦ Real.toNNReal (g k)) = 0 ↔ ∀ i, g i = 0 := by
  refine ⟨fun h i ↦ le_antisymm ((le_sup_toNNReal hg i).trans_eq h) (hg i), fun h ↦ ?_⟩
  exact le_antisymm (sup_toNNReal_le le_rfl fun i ↦ (h i).le) (NNReal.coe_nonneg _)

private lemma sup_toNNReal_eq_sup' [NeZero n] {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i) :
    NNReal.toReal (Finset.univ.sup fun k : Fin n ↦ Real.toNNReal (g k)) =
      Finset.univ.sup' Finset.univ_nonempty g := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ le_sup_toNNReal hg i)
  exact sup_toNNReal_le
    ((hg 0).trans (Finset.le_sup' g (Finset.mem_univ (0 : Fin n))))
    fun i ↦ Finset.le_sup' g (Finset.mem_univ i)

/-- The signed row-column sum asymmetry parameter `Δ(A) = max_i |∑_j (A_{i,j} - A_{j,i})|` of a
real `n × n` matrix `A` (`0` when `n = 0`). -/
noncomputable def signedRowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun i : Fin n ↦ Real.toNNReal |∑ j : Fin n, (A i j - A j i)|)

/-- Definitional expansion of `signedRowColAsymmetry`. -/
theorem signedRowColAsymmetry_def (A : Matrix (Fin n) (Fin n) ℝ) :
    signedRowColAsymmetry A =
      NNReal.toReal
        (Finset.univ.sup fun i : Fin n ↦ Real.toNNReal |∑ j : Fin n, (A i j - A j i)|) := by
  rfl

/-- The signed row-column asymmetry `signedRowColAsymmetry A` is nonnegative. -/
theorem signedRowColAsymmetry_nonneg (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ signedRowColAsymmetry A :=
  NNReal.coe_nonneg _

/-- For every `i : Fin n`, `|∑_j (A_{i,j} - A_{j,i})| ≤ signedRowColAsymmetry A`. -/
theorem abs_sum_sub_le_signedRowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    |∑ j : Fin n, (A i j - A j i)| ≤ signedRowColAsymmetry A := by
  rw [signedRowColAsymmetry_def]
  exact le_sup_toNNReal (g := fun k ↦ |∑ j : Fin n, (A k j - A j k)|) (fun _ ↦ abs_nonneg _) i

/-- For every `i : Fin n`, the absolute difference between the `i`-th row sum and the `i`-th column
sum of `A` is at most `signedRowColAsymmetry A`. -/
theorem abs_rowSum_sub_colSum_le_signedRowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    |(∑ j : Fin n, A i j) - ∑ j : Fin n, A j i| ≤ signedRowColAsymmetry A := by
  rw [← Finset.sum_sub_distrib]
  exact abs_sum_sub_le_signedRowColAsymmetry A i

/-- For positive dimension `n`, `signedRowColAsymmetry A` coincides with `Finset.univ.sup'` of
`i ↦ |∑_j (A_{i,j} - A_{j,i})|`. -/
theorem signedRowColAsymmetry_eq_sup' [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    signedRowColAsymmetry A =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |∑ j : Fin n, (A i j - A j i)| := by
  rw [signedRowColAsymmetry_def]
  exact sup_toNNReal_eq_sup' (g := fun k ↦ |∑ j : Fin n, (A k j - A j k)|) fun _ ↦ abs_nonneg _

/-- Transposing `A` leaves `signedRowColAsymmetry` unchanged. -/
@[simp]
theorem signedRowColAsymmetry_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    signedRowColAsymmetry Aᵀ = signedRowColAsymmetry A := by
  have h : ∀ i : Fin n, |∑ j : Fin n, (Aᵀ i j - Aᵀ j i)| = |∑ j : Fin n, (A i j - A j i)| := by
    intro i
    rw [← abs_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [transpose_apply]; ring
  simp only [signedRowColAsymmetry_def, h]

/-- `signedRowColAsymmetry A = 0` if and only if every row sum of `A` equals its corresponding
column sum. -/
theorem signedRowColAsymmetry_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    signedRowColAsymmetry A = 0 ↔ ∀ i : Fin n, ∑ j : Fin n, A i j = ∑ j : Fin n, A j i := by
  rw [signedRowColAsymmetry_def,
    sup_toNNReal_eq_zero_iff (g := fun k ↦ |∑ j : Fin n, (A k j - A j k)|) (fun _ ↦ abs_nonneg _)]
  refine forall_congr' fun i ↦ ?_
  rw [abs_eq_zero, Finset.sum_sub_distrib, sub_eq_zero]

/-- Every symmetric real matrix has `signedRowColAsymmetry` equal to `0`. -/
theorem signedRowColAsymmetry_eq_zero_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    signedRowColAsymmetry A = 0 := by
  rw [signedRowColAsymmetry_eq_zero_iff]
  intro i
  exact Finset.sum_congr rfl fun j _ ↦ (hA.apply i j).symm

/-- Every matrix whose row sums and column sums all equal `1` (in particular, every doubly
stochastic matrix) has `signedRowColAsymmetry` equal to `0`. -/
theorem signedRowColAsymmetry_eq_zero_of_doublyStochastic {A : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, A i j = 1)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, A i j = 1) :
    signedRowColAsymmetry A = 0 := by
  rw [signedRowColAsymmetry_eq_zero_iff]
  intro i
  rw [hrow i, hcol i]

/-- The entrywise `ℓ₁` row-column asymmetry parameter `Δ₁(A) = max_i ∑_j |A_{i,j} - A_{j,i}|` of a
real `n × n` matrix `A` (`0` when `n = 0`). -/
noncomputable def entrywiseRowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun i : Fin n ↦ Real.toNNReal (∑ j : Fin n, |A i j - A j i|))

/-- Definitional expansion of `entrywiseRowColAsymmetry`. -/
theorem entrywiseRowColAsymmetry_def (A : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseRowColAsymmetry A =
      NNReal.toReal
        (Finset.univ.sup fun i : Fin n ↦ Real.toNNReal (∑ j : Fin n, |A i j - A j i|)) := by
  rfl

/-- The entrywise row-column asymmetry `entrywiseRowColAsymmetry A` is nonnegative. -/
theorem entrywiseRowColAsymmetry_nonneg (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ entrywiseRowColAsymmetry A :=
  NNReal.coe_nonneg _

/-- For every `i : Fin n`, `∑_j |A_{i,j} - A_{j,i}| ≤ entrywiseRowColAsymmetry A`. -/
theorem sum_abs_sub_le_entrywiseRowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (∑ j : Fin n, |A i j - A j i|) ≤ entrywiseRowColAsymmetry A := by
  rw [entrywiseRowColAsymmetry_def]
  exact le_sup_toNNReal (g := fun k ↦ ∑ j : Fin n, |A k j - A j k|)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) i

/-- For positive dimension `n`, `entrywiseRowColAsymmetry A` coincides with `Finset.univ.sup'` of
`i ↦ ∑_j |A_{i,j} - A_{j,i}|`. -/
theorem entrywiseRowColAsymmetry_eq_sup' [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseRowColAsymmetry A =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : Fin n, |A i j - A j i| := by
  rw [entrywiseRowColAsymmetry_def]
  exact sup_toNNReal_eq_sup' (g := fun k ↦ ∑ j : Fin n, |A k j - A j k|)
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Transposing `A` leaves `entrywiseRowColAsymmetry` unchanged. -/
@[simp]
theorem entrywiseRowColAsymmetry_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseRowColAsymmetry Aᵀ = entrywiseRowColAsymmetry A := by
  have h : ∀ i : Fin n, (∑ j : Fin n, |Aᵀ i j - Aᵀ j i|) = ∑ j : Fin n, |A i j - A j i| :=
    fun i ↦ Finset.sum_congr rfl fun j _ ↦ abs_sub_comm (A j i) (A i j)
  simp only [entrywiseRowColAsymmetry_def, h]

/-- `entrywiseRowColAsymmetry A = 0` if and only if `A` is symmetric. -/
theorem entrywiseRowColAsymmetry_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    entrywiseRowColAsymmetry A = 0 ↔ A.IsSymm := by
  rw [entrywiseRowColAsymmetry_def,
    sup_toNNReal_eq_zero_iff (g := fun k ↦ ∑ j : Fin n, |A k j - A j k|)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), IsSymm.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine ⟨fun h j ↦ (sub_eq_zero.mp (abs_eq_zero.mp (h j (Finset.mem_univ j)))).symm,
    fun h j _ ↦ by rw [h j, sub_self, abs_zero]⟩

/-- The `ℓ₂` row-column asymmetry parameter `Δ₂(A) = max_i √(∑_j (A_{i,j} - A_{j,i})²)` of a real
`n × n` matrix `A` (`0` when `n = 0`). -/
noncomputable def l2RowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun i : Fin n ↦
    Real.toNNReal (Real.sqrt (∑ j : Fin n, (A i j - A j i) ^ 2)))

/-- Definitional expansion of `l2RowColAsymmetry`. -/
theorem l2RowColAsymmetry_def (A : Matrix (Fin n) (Fin n) ℝ) :
    l2RowColAsymmetry A =
      NNReal.toReal (Finset.univ.sup fun i : Fin n ↦
        Real.toNNReal (Real.sqrt (∑ j : Fin n, (A i j - A j i) ^ 2))) := by
  rfl

/-- The `ℓ₂` row-column asymmetry `l2RowColAsymmetry A` is nonnegative. -/
theorem l2RowColAsymmetry_nonneg (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ l2RowColAsymmetry A :=
  NNReal.coe_nonneg _

/-- For every `i : Fin n`, `√(∑_j (A_{i,j} - A_{j,i})²) ≤ l2RowColAsymmetry A`. -/
theorem sqrt_sum_sq_sub_le_l2RowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Real.sqrt (∑ j : Fin n, (A i j - A j i) ^ 2) ≤ l2RowColAsymmetry A := by
  rw [l2RowColAsymmetry_def]
  exact le_sup_toNNReal (g := fun k ↦ Real.sqrt (∑ j : Fin n, (A k j - A j k) ^ 2))
    (fun _ ↦ Real.sqrt_nonneg _) i

/-- For positive dimension `n`, `l2RowColAsymmetry A` coincides with `Finset.univ.sup'` of
`i ↦ √(∑_j (A_{i,j} - A_{j,i})²)`. -/
theorem l2RowColAsymmetry_eq_sup' [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    l2RowColAsymmetry A =
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ Real.sqrt (∑ j : Fin n, (A i j - A j i) ^ 2) := by
  rw [l2RowColAsymmetry_def]
  exact sup_toNNReal_eq_sup' (g := fun k ↦ Real.sqrt (∑ j : Fin n, (A k j - A j k) ^ 2))
    fun _ ↦ Real.sqrt_nonneg _

/-- Transposing `A` leaves `l2RowColAsymmetry` unchanged. -/
@[simp]
theorem l2RowColAsymmetry_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    l2RowColAsymmetry Aᵀ = l2RowColAsymmetry A := by
  have h : ∀ i : Fin n,
      (∑ j : Fin n, (Aᵀ i j - Aᵀ j i) ^ 2) = ∑ j : Fin n, (A i j - A j i) ^ 2 :=
    fun i ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [transpose_apply]; ring
  simp only [l2RowColAsymmetry_def, h]

/-- `l2RowColAsymmetry A = 0` if and only if `A` is symmetric. -/
theorem l2RowColAsymmetry_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    l2RowColAsymmetry A = 0 ↔ A.IsSymm := by
  rw [l2RowColAsymmetry_def,
    sup_toNNReal_eq_zero_iff (g := fun k ↦ Real.sqrt (∑ j : Fin n, (A k j - A j k) ^ 2))
      (fun _ ↦ Real.sqrt_nonneg _), IsSymm.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h j ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))).symm,
    fun h j _ ↦ by rw [h j, sub_self]; norm_num⟩

/-- The signed row-column asymmetry `Δ(A)` is bounded above by the entrywise `ℓ₁` asymmetry
`Δ₁(A)`. -/
theorem signedRowColAsymmetry_le_entrywiseRowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ) :
    signedRowColAsymmetry A ≤ entrywiseRowColAsymmetry A := by
  rw [signedRowColAsymmetry_def, entrywiseRowColAsymmetry_def]
  exact sup_toNNReal_mono (g₁ := fun k ↦ |∑ j : Fin n, (A k j - A j k)|)
    (g₂ := fun k ↦ ∑ j : Fin n, |A k j - A j k|)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    fun _ ↦ Finset.abs_sum_le_sum_abs _ _

/-- The `ℓ₂` row-column asymmetry `Δ₂(A)` is bounded above by the entrywise `ℓ₁` asymmetry
`Δ₁(A)`. -/
theorem l2RowColAsymmetry_le_entrywiseRowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ) :
    l2RowColAsymmetry A ≤ entrywiseRowColAsymmetry A := by
  rw [l2RowColAsymmetry_def, entrywiseRowColAsymmetry_def]
  refine sup_toNNReal_mono (g₁ := fun k ↦ Real.sqrt (∑ j : Fin n, (A k j - A j k) ^ 2))
    (g₂ := fun k ↦ ∑ j : Fin n, |A k j - A j k|)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun i ↦ ?_
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, |A i j - A j i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Real.sqrt_le_left hsum_nonneg, sq, Finset.sum_mul]
  calc
    (∑ j : Fin n, (A i j - A j i) ^ 2)
      = ∑ j : Fin n, |A i j - A j i| * |A i j - A j i| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sq, sq_abs]
    _ ≤ ∑ j : Fin n, |A i j - A j i| * (∑ k : Fin n, |A i k - A k i|) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact Finset.single_le_sum (f := fun k : Fin n ↦ |A i k - A k i|)
            (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)

/-- By Cauchy–Schwarz, `Δ(A) ≤ √n · Δ₂(A)` for every real `n × n` matrix `A`. -/
theorem signedRowColAsymmetry_le_sqrt_mul_l2RowColAsymmetry (A : Matrix (Fin n) (Fin n) ℝ) :
    signedRowColAsymmetry A ≤ Real.sqrt n * l2RowColAsymmetry A := by
  rw [signedRowColAsymmetry_def]
  refine sup_toNNReal_le (g := fun k ↦ |∑ j : Fin n, (A k j - A j k)|)
    (mul_nonneg (Real.sqrt_nonneg _) (l2RowColAsymmetry_nonneg A)) fun i ↦ ?_
  calc
    |∑ j : Fin n, (A i j - A j i)|
      ≤ ∑ j : Fin n, (1 : ℝ) * |A i j - A j i| := by
          simpa only [one_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ A i j - A j i) Finset.univ
    _ ≤ Real.sqrt (∑ _j : Fin n, (1 : ℝ) ^ 2) *
          Real.sqrt (∑ j : Fin n, |A i j - A j i| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = Real.sqrt n * Real.sqrt (∑ j : Fin n, (A i j - A j i) ^ 2) := by
          simp [sq_abs]
    _ ≤ Real.sqrt n * l2RowColAsymmetry A :=
          mul_le_mul_of_nonneg_left (sqrt_sum_sq_sub_le_l2RowColAsymmetry A i) (Real.sqrt_nonneg _)

end AsymmetryParameters

/-! ### Biorthogonality of Right and Left Eigenvectors -/

section Biorthogonality

/-- Over any commutative ring without zero divisors, a right eigenvector `v` of `A` for `μ₁` and a
right eigenvector `w` of `Aᵀ` for `μ₂` with `μ₁ ≠ μ₂` satisfy `v ⬝ᵥ w = 0`. -/
theorem dotProduct_eq_zero_of_mulVec_of_transpose_mulVec {ι R : Type*} [Fintype ι]
    [CommRing R] [NoZeroDivisors R] {A : Matrix ι ι R} {v w : ι → R} {μ₁ μ₂ : R}
    (hv : A *ᵥ v = μ₁ • v) (hw : Aᵀ *ᵥ w = μ₂ • w) (hne : μ₁ ≠ μ₂) :
    v ⬝ᵥ w = 0 := by
  have hbilin : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [hv, hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hbilin
  have hsub : (μ₁ - μ₂) * (v ⬝ᵥ w) = 0 := by
    rw [sub_mul, hbilin, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

private lemma map_real_complex_mulVec_star {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (u : ι → ℂ) :
    M.map (algebraMap ℝ ℂ) *ᵥ star u = star (M.map (algebraMap ℝ ℂ) *ᵥ u) := by
  ext i
  simp only [mulVec, dotProduct, Pi.star_apply, map_apply, Complex.coe_algebraMap, star_sum,
    star_mul', Complex.star_def, Complex.conj_ofReal]

/-- For a real square matrix `A`, if `v` is a complex right eigenvector of `A` for `μ₁` and `w` is
a complex right eigenvector of `Aᵀ` for `μ₂` with `star μ₁ ≠ μ₂`, then the Hermitian inner product
`star v ⬝ᵥ w` vanishes. -/
theorem star_dotProduct_eq_zero_of_real_mulVec_of_transpose_mulVec {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {v w : ι → ℂ} {μ₁ μ₂ : ℂ}
    (hv : A.map (algebraMap ℝ ℂ) *ᵥ v = μ₁ • v)
    (hw : Aᵀ.map (algebraMap ℝ ℂ) *ᵥ w = μ₂ • w)
    (hne : star μ₁ ≠ μ₂) :
    star v ⬝ᵥ w = 0 := by
  have hv_star : A.map (algebraMap ℝ ℂ) *ᵥ star v = (star μ₁) • star v := by
    rw [map_real_complex_mulVec_star, hv, star_smul]
  have hw' : (A.map (algebraMap ℝ ℂ))ᵀ *ᵥ w = μ₂ • w := by
    rwa [← transpose_map]
  exact dotProduct_eq_zero_of_mulVec_of_transpose_mulVec hv_star hw' hne

end Biorthogonality

/-! ### `6 × 6` Counterexample to the Literal `Δ(A)` Disk Bound -/

section Counterexample

/-- Explicit `6 × 6` real matrix with integer entries satisfying `Δ(A) = 0`, unique zero-augmented
medians on every row, and distinct eigenvalues `0` and `4`, for which no disk of radius
`r_i + √6 · (Δ(A) + |0 - 4|)` centered at `A_{i,i}` contains `0` or `4`. -/
def almostSymmCounterexample : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.val < 4 then
      if j = i then 160 else if j = 5 then 0 else -40
    else if i = 4 then
      if j = 4 then -36 else if j = 5 then 0 else 9
    else
      if j = 4 then 196 else if j = 5 then 396 else -49

/-- Definitional expansion of `almostSymmCounterexample`. -/
theorem almostSymmCounterexample_def :
    almostSymmCounterexample = Matrix.of fun i j ↦
      if i.val < 4 then
        if j = i then 160 else if j = 5 then 0 else -40
      else if i = 4 then
        if j = 4 then -36 else if j = 5 then 0 else 9
      else
        if j = 4 then 196 else if j = 5 then 396 else -49 := by rfl

/-- Every row sum of `almostSymmCounterexample` equals its corresponding column sum, so
`signedRowColAsymmetry almostSymmCounterexample = 0`. -/
theorem signedRowColAsymmetry_almostSymmCounterexample :
    signedRowColAsymmetry almostSymmCounterexample = 0 := by
  rw [signedRowColAsymmetry_eq_zero_iff]
  intro i
  fin_cases i <;>
    simp [almostSymmCounterexample_def, Fin.sum_univ_six] <;>
    norm_num

private lemma lowerMedian_and_upperMedian_eq_of_four_le_card_eq (x : Fin 6 → ℝ) (c : ℝ)
    (hc : 4 ≤ (Finset.univ.filter fun j : Fin 6 ↦ x j = c).card) :
    lowerMedian (by decide) x = c ∧ upperMedian (by decide) x = c := by
  let b : Fin 6 → ℝ := x ∘ Tuple.sort x
  have hmono : Monotone b := Tuple.monotone_sort x
  let S : Finset (Fin 6) := Finset.univ.filter fun k : Fin 6 ↦ b k = c
  have hcard : S.card = (Finset.univ.filter fun j : Fin 6 ↦ x j = c).card := by
    classical
    simp only [S, Finset.card_filter]
    exact Equiv.sum_comp (Tuple.sort x) fun j ↦ if x j = c then 1 else 0
  have hS : 4 ≤ S.card := hcard ▸ hc
  have hge : c ≤ b 2 := by
    by_contra! hlt
    have hsub : S ⊆ Finset.univ.filter (fun k : Fin 6 ↦ ¬ k ≤ 2) := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      intro hkle
      exact (hlt.trans_le' (hmono hkle)).ne hk
    have hle3 : (Finset.univ.filter (fun k : Fin 6 ↦ ¬ k ≤ 2)).card = 3 := by decide
    have hScard := Finset.card_le_card hsub
    omega
  have hle : b 3 ≤ c := by
    by_contra! hgt
    have hsub : S ⊆ Finset.univ.filter (fun k : Fin 6 ↦ ¬ 3 ≤ k) := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      intro hkge
      exact (hgt.trans_le (hmono hkge)).ne' hk
    have hle3 : (Finset.univ.filter (fun k : Fin 6 ↦ ¬ 3 ≤ k)).card = 3 := by decide
    have hScard := Finset.card_le_card hsub
    omega
  have h23 : b 2 ≤ b 3 := hmono (by decide)
  rw [lowerMedian_def, upperMedian_def, TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  have h2_eq : b 2 = c := by linarith
  have h3_eq : b 3 = c := by linarith
  exact ⟨h2_eq, h3_eq⟩

private lemma mem_filter_zeroAugRow_counterexample (i : Fin 6) (c : ℝ) (j : Fin 6) :
    j ∈ (Finset.univ.filter fun k : Fin 6 ↦ zeroAugRow almostSymmCounterexample i k = c) ↔
      zeroAugRow almostSymmCounterexample i j = c := by
  simp

/-- Every row `i : Fin 6` of `almostSymmCounterexample` has a unique zero-augmented median
(`rowZeroMedian = rowZeroUpperMedian`), equal to `-40` for `i < 4`, `9` for `i = 4`, and `-49` for
`i = 5`. -/
theorem rowZeroMedian_almostSymmCounterexample (i : Fin 6) :
    rowZeroMedian almostSymmCounterexample i =
      rowZeroUpperMedian almostSymmCounterexample i ∧
    rowZeroMedian almostSymmCounterexample i =
      (if i.val < 4 then -40 else if i = 4 then 9 else -49) := by
  let c : ℝ := if i.val < 4 then -40 else if i = 4 then 9 else -49
  suffices h : rowZeroMedian almostSymmCounterexample i = c ∧
      rowZeroUpperMedian almostSymmCounterexample i = c by
    exact ⟨h.1.trans h.2.symm, h.1⟩
  rw [rowZeroMedian_def, rowZeroUpperMedian_def]
  apply lowerMedian_and_upperMedian_eq_of_four_le_card_eq
  have hmem : ∀ (r : Fin 6) (v : ℝ) (S : Finset (Fin 6)),
      (∀ j : Fin 6, zeroAugRow almostSymmCounterexample r j = v ↔ j ∈ S) →
        (Finset.univ.filter fun j : Fin 6 ↦ zeroAugRow almostSymmCounterexample r j = v) = S := by
    intro r v S hiff
    ext j
    rw [mem_filter_zeroAugRow_counterexample, hiff j]
  fin_cases i
  · dsimp [c]
    rw [hmem 0 (-40) {1, 2, 3, 4} (fun j ↦ by fin_cases j <;> simp [almostSymmCounterexample_def])]
    decide
  · dsimp [c]
    rw [hmem 1 (-40) {0, 2, 3, 4} (fun j ↦ by fin_cases j <;> simp [almostSymmCounterexample_def])]
    decide
  · dsimp [c]
    rw [hmem 2 (-40) {0, 1, 3, 4} (fun j ↦ by fin_cases j <;> simp [almostSymmCounterexample_def])]
    decide
  · dsimp [c]
    rw [hmem 3 (-40) {0, 1, 2, 4} (fun j ↦ by fin_cases j <;> simp [almostSymmCounterexample_def])]
    decide
  · dsimp [c]
    rw [hmem 4 9 {0, 1, 2, 3} (fun j ↦ by fin_cases j <;> simp [almostSymmCounterexample_def])]
    decide
  · dsimp [c]
    rw [hmem 5 (-49) {0, 1, 2, 3} (fun j ↦ by
      fin_cases j <;> simp [almostSymmCounterexample_def]; norm_num)]
    decide

/-- Exact reduced Gershgorin radii of `almostSymmCounterexample`: `80` for rows `0, 1, 2, 3`, `18`
for row `4`, and `294` for row `5`. -/
theorem reducedGershgorinRadius_almostSymmCounterexample (i : Fin 6) :
    reducedGershgorinRadius almostSymmCounterexample i =
      if i.val < 4 then 80 else if i = 4 then 18 else 294 := by
  rw [reducedGershgorinRadius_eq_sum_zeroAugRow almostSymmCounterexample i,
    (rowZeroMedian_almostSymmCounterexample i).2]
  fin_cases i <;>
    simp [almostSymmCounterexample_def, Fin.sum_univ_six] <;>
    norm_num

/-- **Counterexample to the literal `Δ(A)` disk bound**: `almostSymmCounterexample` is a `6 × 6`
real matrix with `signedRowColAsymmetry = 0`, unique zero-augmented row medians on every row, and
distinct real (and complex) eigenvalues `0` and `4`, yet no closed disk of radius
`r_i + √6 · (Δ(A) + ‖0 - 4‖)` centered at `A_{i,i}` contains both `0` and `4`. -/
theorem counterexample_thm_symm_signedAsymmetry :
    signedRowColAsymmetry almostSymmCounterexample = 0 ∧
      (∀ i : Fin 6, rowZeroMedian almostSymmCounterexample i =
        rowZeroUpperMedian almostSymmCounterexample i) ∧
      Module.End.HasEigenvalue (Matrix.toLin' almostSymmCounterexample) 0 ∧
      Module.End.HasEigenvalue (Matrix.toLin' almostSymmCounterexample) 4 ∧
      Module.End.HasEigenvalue
        (Matrix.toLin' (almostSymmCounterexample.map (algebraMap ℝ ℂ))) 0 ∧
      Module.End.HasEigenvalue
        (Matrix.toLin' (almostSymmCounterexample.map (algebraMap ℝ ℂ))) 4 ∧
      ¬ ∃ i : Fin 6,
          (0 : ℂ) ∈ Metric.closedBall (almostSymmCounterexample i i : ℂ)
            (reducedGershgorinRadius almostSymmCounterexample i +
              Real.sqrt 6 *
                (signedRowColAsymmetry almostSymmCounterexample + ‖(0 : ℂ) - 4‖)) ∧
          (4 : ℂ) ∈ Metric.closedBall (almostSymmCounterexample i i : ℂ)
            (reducedGershgorinRadius almostSymmCounterexample i +
              Real.sqrt 6 *
                (signedRowColAsymmetry almostSymmCounterexample + ‖(0 : ℂ) - 4‖)) := by
  let v₀ : Fin 6 → ℝ := ![1, 1, 1, 1, 1, 0]
  let v₄ : Fin 6 → ℝ := ![20, 20, 20, 20, 18, 1]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h; have h0 := congr_fun h 0; norm_num [v₀] at h0
  have hv₄_ne : v₄ ≠ 0 := by
    intro h; have h0 := congr_fun h 0; norm_num [v₄] at h0
  have hv₀_mul : almostSymmCounterexample *ᵥ v₀ = (0 : ℝ) • v₀ := by
    ext i
    fin_cases i <;>
      simp [almostSymmCounterexample_def, v₀, mulVec, dotProduct, Fin.sum_univ_six] <;>
      norm_num
  have hv₄_mul : almostSymmCounterexample *ᵥ v₄ = (4 : ℝ) • v₄ := by
    ext i
    fin_cases i <;>
      simp [almostSymmCounterexample_def, v₄, mulVec, dotProduct, Fin.sum_univ_six] <;>
      norm_num
  have heig₀ : Module.End.HasEigenvalue (Matrix.toLin' almostSymmCounterexample) 0 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv₀_mul, hv₀_ne⟩
  have heig₄ : Module.End.HasEigenvalue (Matrix.toLin' almostSymmCounterexample) 4 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv₄_mul, hv₄_ne⟩
  have heig₀_c : Module.End.HasEigenvalue
      (Matrix.toLin' (almostSymmCounterexample.map (algebraMap ℝ ℂ))) 0 := by
    simpa using hasEigenvalue_map_algebraMap_complex_of_real heig₀
  have heig₄_c : Module.End.HasEigenvalue
      (Matrix.toLin' (almostSymmCounterexample.map (algebraMap ℝ ℂ))) 4 := by
    simpa using hasEigenvalue_map_algebraMap_complex_of_real heig₄
  refine ⟨signedRowColAsymmetry_almostSymmCounterexample,
    fun i ↦ (rowZeroMedian_almostSymmCounterexample i).1, heig₀, heig₄, heig₀_c, heig₄_c, ?_⟩
  rintro ⟨i, h0_mem, _⟩
  rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    signedRowColAsymmetry_almostSymmCounterexample, zero_add,
    reducedGershgorinRadius_almostSymmCounterexample i] at h0_mem
  have hnorm4 : ‖(0 : ℂ) - 4‖ = 4 := by norm_num
  have hsqrt6 : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [hnorm4] at h0_mem
  fin_cases i <;>
    simp only [almostSymmCounterexample_def, of_apply, Fin.isValue] at h0_mem <;>
    norm_num at h0_mem <;>
    linarith

end Counterexample

/-! ### Sharp Repaired Almost-Symmetric Gershgorin Theorems -/

section RepairedTheorem

private lemma hasEigenvalue_transpose_of_hasEigenvalue {m : ℕ} {K : Type*} [Field K]
    {B : Matrix (Fin m) (Fin m) K} {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' B) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' Bᵀ) μ := by
  rw [Module.End.hasEigenvalue_iff] at hμ ⊢
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv_mem
  have hmul_zero : (B - μ • 1) *ᵥ v = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hv_mem, sub_self]
  have hdet : (B - μ • 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul_zero⟩
  have hdet_tr : (Bᵀ - μ • 1).det = 0 := by
    have htr : (B - μ • 1)ᵀ = Bᵀ - μ • 1 := by
      rw [transpose_sub, transpose_smul, transpose_one]
    rw [← htr, det_transpose, hdet]
  obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_tr
  have hw_mem : w ∈ Module.End.eigenspace (Matrix.toLin' Bᵀ) μ := by
    rw [Module.End.mem_eigenspace_iff, toLin'_apply]
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hw_zero
    exact hw_zero
  intro hbot
  rw [hbot] at hw_mem
  exact hw_ne hw_mem

private lemma exists_eigenvector_of_hasEigenvalue {m : ℕ} {K : Type*} [Field K]
    {B : Matrix (Fin m) (Fin m) K} {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' B) μ) :
    ∃ v : Fin m → K, v ≠ 0 ∧ B *ᵥ v = μ • v := by
  rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv_mem
  exact ⟨v, hv_ne, hv_mem⟩

private lemma norm_coord_le_sqrt_of_sum_sq_le {n : ℕ} {z : Fin n → ℂ} {B : ℝ}
    (hsq : (∑ j : Fin n, ‖z j‖ ^ 2) ≤ B) (i : Fin n) :
    ‖z i‖ ≤ Real.sqrt B := by
  have hi : ‖z i‖ ^ 2 ≤ B :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)).trans hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hi

private lemma exists_index_norm_sub_le_l2RowColAsymmetry_of_star_dotProduct_eq_zero
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {v w : Fin n → ℂ} {μ₁ ν : ℂ}
    (hv_ne : v ≠ 0) (hw_ne : w ≠ 0)
    (hv : A.map (algebraMap ℝ ℂ) *ᵥ v = μ₁ • v)
    (hw : Aᵀ.map (algebraMap ℝ ℂ) *ᵥ w = ν • w)
    (horth : star v ⬝ᵥ w = 0) :
    ∃ i : Fin n,
      ‖μ₁ - (A i i : ℂ)‖ ≤
        reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - ν‖) ∧
      ‖ν - (A i i : ℂ)‖ ≤
        reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - ν‖) := by
  obtain ⟨α, β, i, hsum, hti, ht_le, hα_sq, hβ_sq⟩ :=
    exists_zero_sum_eq_one_sum_sq_le_of_star_dotProduct_eq_zero hv_ne hw_ne horth
  let t : Fin n → ℂ := fun j ↦ α * v j + β * w j
  let L : ℂ := α * (A.map (algebraMap ℝ ℂ) *ᵥ v) i + β * (Aᵀ.map (algebraMap ℝ ℂ) *ᵥ w) i
  have hL_eig : L = μ₁ * (α * v i) + ν * (β * w i) := by
    simp only [L, hv, hw, Pi.smul_apply, smul_eq_mul]
    ring
  have hL_μ₁ : L = μ₁ + (ν - μ₁) * (β * w i) := by
    calc
      L = μ₁ * (α * v i + β * w i) + (ν - μ₁) * (β * w i) := by rw [hL_eig]; ring
      _ = μ₁ + (ν - μ₁) * (β * w i) := by rw [hti, mul_one]
  have hL_ν : L = ν + (μ₁ - ν) * (α * v i) := by
    calc
      L = ν * (α * v i + β * w i) + (μ₁ - ν) * (α * v i) := by rw [hL_eig]; ring
      _ = ν + (μ₁ - ν) * (α * v i) := by rw [hti, mul_one]
  have hL_expand : L - (A i i : ℂ) =
      (∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j) +
        ∑ j : Fin n, ((A j i - A i j : ℝ) : ℂ) * (β * w j) := by
    have hsum_split : (∑ j : Fin n, (A i j : ℂ) * t j) =
        (A i i : ℂ) + ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (A i j : ℂ) * t j) (Finset.mem_univ i)]
      simp [t, hti]
    have hL_row : L = (∑ j : Fin n, (A i j : ℂ) * t j) +
        ∑ j : Fin n, ((A j i - A i j : ℝ) : ℂ) * (β * w j) := by
      simp only [L, mulVec, dotProduct, map_apply, Complex.coe_algebraMap, transpose_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib, t]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hL_row, hsum_split]
    ring
  have hoff_le : ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j‖ ≤ reducedGershgorinRadius A i :=
    norm_offDiag_dot_le_reducedGershgorinRadius A i hsum ht_le
  have hasym_le : ‖∑ j : Fin n, ((A j i - A i j : ℝ) : ℂ) * (β * w j)‖ ≤
      Real.sqrt n * l2RowColAsymmetry A := by
    calc
      ‖∑ j : Fin n, ((A j i - A i j : ℝ) : ℂ) * (β * w j)‖
        ≤ ∑ j : Fin n, ‖((A j i - A i j : ℝ) : ℂ) * (β * w j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, |A j i - A i j| * ‖β * w j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ j : Fin n, |A j i - A i j| ^ 2) *
            Real.sqrt (∑ j : Fin n, ‖β * w j‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt (∑ j : Fin n, (A i j - A j i) ^ 2) *
            Real.sqrt (∑ j : Fin n, ‖β * w j‖ ^ 2) := by
            congr 2
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sq_abs]
            ring
      _ ≤ l2RowColAsymmetry A * Real.sqrt n :=
            mul_le_mul (sqrt_sum_sq_sub_le_l2RowColAsymmetry A i) (Real.sqrt_le_sqrt hβ_sq)
              (Real.sqrt_nonneg _) (l2RowColAsymmetry_nonneg A)
      _ = Real.sqrt n * l2RowColAsymmetry A := mul_comm _ _
  have hL_norm : ‖L - (A i i : ℂ)‖ ≤
      reducedGershgorinRadius A i + Real.sqrt n * l2RowColAsymmetry A := by
    rw [hL_expand]
    exact (norm_add_le _ _).trans (add_le_add hoff_le hasym_le)
  have hαi_le : ‖α * v i‖ ≤ Real.sqrt n := norm_coord_le_sqrt_of_sum_sq_le hα_sq i
  have hβi_le : ‖β * w i‖ ≤ Real.sqrt n := norm_coord_le_sqrt_of_sum_sq_le hβ_sq i
  refine ⟨i, ?_, ?_⟩
  · have hsplit₁ : μ₁ - (A i i : ℂ) = (L - (A i i : ℂ)) - (ν - μ₁) * (β * w i) := by
      rw [hL_μ₁]; ring
    calc
      ‖μ₁ - (A i i : ℂ)‖
        ≤ ‖L - (A i i : ℂ)‖ + ‖(ν - μ₁) * (β * w i)‖ := by rw [hsplit₁]; exact norm_sub_le _ _
      _ = ‖L - (A i i : ℂ)‖ + ‖μ₁ - ν‖ * ‖β * w i‖ := by rw [norm_mul, norm_sub_rev ν μ₁]
      _ ≤ (reducedGershgorinRadius A i + Real.sqrt n * l2RowColAsymmetry A) +
            ‖μ₁ - ν‖ * Real.sqrt n :=
            add_le_add hL_norm (mul_le_mul_of_nonneg_left hβi_le (norm_nonneg _))
      _ = reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - ν‖) := by ring
  · have hsplit₂ : ν - (A i i : ℂ) = (L - (A i i : ℂ)) - (μ₁ - ν) * (α * v i) := by
      rw [hL_ν]; ring
    calc
      ‖ν - (A i i : ℂ)‖
        ≤ ‖L - (A i i : ℂ)‖ + ‖(μ₁ - ν) * (α * v i)‖ := by rw [hsplit₂]; exact norm_sub_le _ _
      _ = ‖L - (A i i : ℂ)‖ + ‖μ₁ - ν‖ * ‖α * v i‖ := by rw [norm_mul]
      _ ≤ (reducedGershgorinRadius A i + Real.sqrt n * l2RowColAsymmetry A) +
            ‖μ₁ - ν‖ * Real.sqrt n :=
            add_le_add hL_norm (mul_le_mul_of_nonneg_left hαi_le (norm_nonneg _))
      _ = reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - ν‖) := by ring

/-- **Sharp `ℓ₂`-asymmetry reduced Gershgorin theorem**: if `μ₁` and `μ₂` are distinct complex
eigenvalues of a real `n × n` matrix `A`, then there exists an index `i : Fin n` such that both
`μ₁` and `μ₂` belong to the closed disk centered at `A i i` of radius
`reducedGershgorinRadius A i + √n * (l2RowColAsymmetry A + ‖μ₁ - μ₂‖)`. -/
theorem exists_mem_closedBall_l2RowColAsymmetry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂)
    (hμ₁ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ₁)
    (hμ₂ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ₂) :
    ∃ i : Fin n,
      μ₁ ∈ Metric.closedBall (A i i : ℂ)
        (reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - μ₂‖)) ∧
      μ₂ ∈ Metric.closedBall (A i i : ℂ)
        (reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - μ₂‖)) := by
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_of_hasEigenvalue hμ₁
  have hμ₂_tr : Module.End.HasEigenvalue (Matrix.toLin' (Aᵀ.map (algebraMap ℝ ℂ))) μ₂ := by
    rw [transpose_map]
    exact hasEigenvalue_transpose_of_hasEigenvalue hμ₂
  obtain ⟨w₀, hw₀_ne, hw₀_eig⟩ := exists_eigenvector_of_hasEigenvalue hμ₂_tr
  by_cases hconj : μ₂ = star μ₁
  · let w : Fin n → ℂ := star w₀
    have hw_ne : w ≠ 0 := star_ne_zero.mpr hw₀_ne
    have hw_eig : Aᵀ.map (algebraMap ℝ ℂ) *ᵥ w = μ₁ • w := by
      change Aᵀ.map (algebraMap ℝ ℂ) *ᵥ star w₀ = μ₁ • star w₀
      rw [map_real_complex_mulVec_star, hw₀_eig, star_smul, hconj, star_star]
    have hstar_ne : star μ₁ ≠ μ₁ := by
      rw [← hconj]
      exact hne.symm
    have horth : star v ⬝ᵥ w = 0 :=
      star_dotProduct_eq_zero_of_real_mulVec_of_transpose_mulVec hv_eig hw_eig hstar_ne
    obtain ⟨i, hi₁, _⟩ :=
      exists_index_norm_sub_le_l2RowColAsymmetry_of_star_dotProduct_eq_zero
        A hv_ne hw_ne hv_eig hw_eig horth
    rw [sub_self, norm_zero, add_zero] at hi₁
    have hrad_le : reducedGershgorinRadius A i + Real.sqrt n * l2RowColAsymmetry A ≤
        reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - μ₂‖) := by
      have hnonneg : 0 ≤ Real.sqrt n * ‖μ₁ - μ₂‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      linarith
    have hi₁' : ‖μ₁ - (A i i : ℂ)‖ ≤
        reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - μ₂‖) :=
      hi₁.trans hrad_le
    have hi₂' : ‖μ₂ - (A i i : ℂ)‖ ≤
        reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - μ₂‖) := by
      have hnorm_eq : ‖μ₂ - (A i i : ℂ)‖ = ‖μ₁ - (A i i : ℂ)‖ := by
        have hst : μ₂ - (A i i : ℂ) = star (μ₁ - (A i i : ℂ)) := by
          simp [hconj]
        rw [hst, norm_star]
      rwa [hnorm_eq]
    exact ⟨i, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]),
      Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  · have horth : star v ⬝ᵥ w₀ = 0 :=
      star_dotProduct_eq_zero_of_real_mulVec_of_transpose_mulVec hv_eig hw₀_eig (Ne.symm hconj)
    obtain ⟨i, hi₁, hi₂⟩ :=
      exists_index_norm_sub_le_l2RowColAsymmetry_of_star_dotProduct_eq_zero
        A hv_ne hw₀_ne hv_eig hw₀_eig horth
    exact ⟨i, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]),
      Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩

/-- **Repaired entrywise `ℓ₁`-asymmetry reduced Gershgorin theorem**: if `μ₁` and `μ₂` are distinct
complex eigenvalues of a real `n × n` matrix `A`, then there exists an index `i : Fin n` such that
both `μ₁` and `μ₂` belong to the closed disk centered at `A i i` of radius
`reducedGershgorinRadius A i + √n * (entrywiseRowColAsymmetry A + ‖μ₁ - μ₂‖)`. -/
theorem exists_mem_closedBall_entrywiseRowColAsymmetry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂)
    (hμ₁ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ₁)
    (hμ₂ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ₂) :
    ∃ i : Fin n,
      μ₁ ∈ Metric.closedBall (A i i : ℂ)
        (reducedGershgorinRadius A i +
          Real.sqrt n * (entrywiseRowColAsymmetry A + ‖μ₁ - μ₂‖)) ∧
      μ₂ ∈ Metric.closedBall (A i i : ℂ)
        (reducedGershgorinRadius A i +
          Real.sqrt n * (entrywiseRowColAsymmetry A + ‖μ₁ - μ₂‖)) := by
  obtain ⟨i, hi₁, hi₂⟩ := exists_mem_closedBall_l2RowColAsymmetry A hne hμ₁ hμ₂
  have hrad :
      reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - μ₂‖) ≤
        reducedGershgorinRadius A i +
          Real.sqrt n * (entrywiseRowColAsymmetry A + ‖μ₁ - μ₂‖) := by
    have hmul : Real.sqrt n * (l2RowColAsymmetry A + ‖μ₁ - μ₂‖) ≤
        Real.sqrt n * (entrywiseRowColAsymmetry A + ‖μ₁ - μ₂‖) :=
      mul_le_mul_of_nonneg_left
        (by linarith [l2RowColAsymmetry_le_entrywiseRowColAsymmetry A]) (Real.sqrt_nonneg _)
    linarith
  exact ⟨i, Metric.closedBall_subset_closedBall hrad hi₁,
    Metric.closedBall_subset_closedBall hrad hi₂⟩

/-- Real-eigenvalue specialization of `exists_mem_closedBall_l2RowColAsymmetry`: any two distinct
real eigenvalues `μ₁ ≠ μ₂` of a real `n × n` matrix `A` belong to a common closed interval
`Metric.closedBall (A i i) (reducedGershgorinRadius A i + √n * (l2RowColAsymmetry A + |μ₁ - μ₂|))`.
-/
theorem exists_mem_closedBall_l2RowColAsymmetry_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    (hμ₁ : Module.End.HasEigenvalue (Matrix.toLin' A) μ₁)
    (hμ₂ : Module.End.HasEigenvalue (Matrix.toLin' A) μ₂) :
    ∃ i : Fin n,
      μ₁ ∈ Metric.closedBall (A i i)
        (reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + |μ₁ - μ₂|)) ∧
      μ₂ ∈ Metric.closedBall (A i i)
        (reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + |μ₁ - μ₂|)) := by
  have hne_c : (μ₁ : ℂ) ≠ (μ₂ : ℂ) := Complex.ofReal_injective.ne hne
  obtain ⟨i, hi₁, hi₂⟩ := exists_mem_closedBall_l2RowColAsymmetry A hne_c
    (hasEigenvalue_map_algebraMap_complex_of_real hμ₁)
    (hasEigenvalue_map_algebraMap_complex_of_real hμ₂)
  have hnorm_sub : ‖(μ₁ : ℂ) - (μ₂ : ℂ)‖ = |μ₁ - μ₂| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, hnorm_sub] at hi₁ hi₂
  exact ⟨i, Metric.mem_closedBall.mpr (by rwa [Real.dist_eq]),
    Metric.mem_closedBall.mpr (by rwa [Real.dist_eq])⟩

/-- Real-eigenvalue specialization of `exists_mem_closedBall_entrywiseRowColAsymmetry`: any two
distinct real eigenvalues `μ₁ ≠ μ₂` of a real `n × n` matrix `A` belong to a common closed interval
`Metric.closedBall (A i i)
(reducedGershgorinRadius A i + √n * (entrywiseRowColAsymmetry A + |μ₁ - μ₂|))`. -/
theorem exists_mem_closedBall_entrywiseRowColAsymmetry_real {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    (hμ₁ : Module.End.HasEigenvalue (Matrix.toLin' A) μ₁)
    (hμ₂ : Module.End.HasEigenvalue (Matrix.toLin' A) μ₂) :
    ∃ i : Fin n,
      μ₁ ∈ Metric.closedBall (A i i)
        (reducedGershgorinRadius A i +
          Real.sqrt n * (entrywiseRowColAsymmetry A + |μ₁ - μ₂|)) ∧
      μ₂ ∈ Metric.closedBall (A i i)
        (reducedGershgorinRadius A i +
          Real.sqrt n * (entrywiseRowColAsymmetry A + |μ₁ - μ₂|)) := by
  obtain ⟨i, hi₁, hi₂⟩ := exists_mem_closedBall_l2RowColAsymmetry_real A hne hμ₁ hμ₂
  have hrad :
      reducedGershgorinRadius A i + Real.sqrt n * (l2RowColAsymmetry A + |μ₁ - μ₂|) ≤
        reducedGershgorinRadius A i +
          Real.sqrt n * (entrywiseRowColAsymmetry A + |μ₁ - μ₂|) := by
    have hmul : Real.sqrt n * (l2RowColAsymmetry A + |μ₁ - μ₂|) ≤
        Real.sqrt n * (entrywiseRowColAsymmetry A + |μ₁ - μ₂|) :=
      mul_le_mul_of_nonneg_left
        (by linarith [l2RowColAsymmetry_le_entrywiseRowColAsymmetry A]) (Real.sqrt_nonneg _)
    linarith
  exact ⟨i, Metric.closedBall_subset_closedBall hrad hi₁,
    Metric.closedBall_subset_closedBall hrad hi₂⟩

/-! ### Non-Symmetric Non-Normal `3 × 3` Intended-Domain Witness -/

/-- A concrete non-symmetric, non-normal `3 × 3` real matrix `[[10, 1, 0], [0, 11, 0], [0, 0, 30]]`
witnessing joint non-vacuity of the repaired almost-symmetric Gershgorin theorems. -/
def almostSymmWitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 10
    | 0, 1 => 1
    | 1, 1 => 11
    | 2, 2 => 30
    | _, _ => 0

/-- Definitional expansion of `almostSymmWitnessMatrix`. -/
theorem almostSymmWitnessMatrix_def :
    almostSymmWitnessMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 10
      | 0, 1 => 1
      | 1, 1 => 11
      | 2, 2 => 30
      | _, _ => 0 := by rfl

/-- `almostSymmWitnessMatrix` is neither symmetric nor normal (`W * Wᵀ ≠ Wᵀ * W`), has positive
asymmetry `entrywiseRowColAsymmetry = 1`, and has distinct eigenvalues `10` and `11` contained in a
common asymmetry-adjusted reduced Gershgorin disk. -/
theorem exists_mem_closedBall_almostSymmWitnessMatrix :
    ¬ almostSymmWitnessMatrix.IsSymm ∧
      almostSymmWitnessMatrix * almostSymmWitnessMatrixᵀ ≠
        almostSymmWitnessMatrixᵀ * almostSymmWitnessMatrix ∧
      entrywiseRowColAsymmetry almostSymmWitnessMatrix = 1 ∧
      Module.End.HasEigenvalue (Matrix.toLin' almostSymmWitnessMatrix) 10 ∧
      Module.End.HasEigenvalue (Matrix.toLin' almostSymmWitnessMatrix) 11 ∧
      ∃ i : Fin 3,
        (10 : ℝ) ∈ Metric.closedBall (almostSymmWitnessMatrix i i)
          (reducedGershgorinRadius almostSymmWitnessMatrix i +
            Real.sqrt 3 *
              (entrywiseRowColAsymmetry almostSymmWitnessMatrix + |(10 : ℝ) - 11|)) ∧
        (11 : ℝ) ∈ Metric.closedBall (almostSymmWitnessMatrix i i)
          (reducedGershgorinRadius almostSymmWitnessMatrix i +
            Real.sqrt 3 *
              (entrywiseRowColAsymmetry almostSymmWitnessMatrix + |(10 : ℝ) - 11|)) := by
  have hnot_symm : ¬ almostSymmWitnessMatrix.IsSymm := by
    intro h
    have h01 := h.apply 0 1
    norm_num [almostSymmWitnessMatrix_def] at h01
  have hnot_norm : almostSymmWitnessMatrix * almostSymmWitnessMatrixᵀ ≠
      almostSymmWitnessMatrixᵀ * almostSymmWitnessMatrix := by
    intro h
    have h00 := congr_arg (fun M ↦ M 0 0) h
    rw [Matrix.mul_apply, Matrix.mul_apply] at h00
    simp [almostSymmWitnessMatrix_def, Fin.sum_univ_three] at h00
  have hasym : entrywiseRowColAsymmetry almostSymmWitnessMatrix = 1 := by
    refine le_antisymm ?_ ?_
    · rw [entrywiseRowColAsymmetry_def]
      refine sup_toNNReal_le
        (g := fun k : Fin 3 ↦ ∑ j : Fin 3, |almostSymmWitnessMatrix k j -
          almostSymmWitnessMatrix j k|)
        (by norm_num) fun i ↦ ?_
      fin_cases i <;> simp [almostSymmWitnessMatrix_def, Fin.sum_univ_three]
    · have h0 := sum_abs_sub_le_entrywiseRowColAsymmetry almostSymmWitnessMatrix 0
      simpa [almostSymmWitnessMatrix_def, Fin.sum_univ_three] using h0
  have hv₁_ne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have h0 := congr_fun h 0; norm_num at h0
  have hv₂_ne : (![1, 1, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have h0 := congr_fun h 0; norm_num at h0
  have hv₁_mul : almostSymmWitnessMatrix *ᵥ ![1, 0, 0] = (10 : ℝ) • ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [almostSymmWitnessMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hv₂_mul : almostSymmWitnessMatrix *ᵥ ![1, 1, 0] = (11 : ℝ) • ![1, 1, 0] := by
    ext i
    fin_cases i <;>
      simp [almostSymmWitnessMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have heig₁₀ : Module.End.HasEigenvalue (Matrix.toLin' almostSymmWitnessMatrix) 10 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv₁_mul, hv₁_ne⟩
  have heig₁₁ : Module.End.HasEigenvalue (Matrix.toLin' almostSymmWitnessMatrix) 11 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv₂_mul, hv₂_ne⟩
  exact ⟨hnot_symm, hnot_norm, hasym, heig₁₀, heig₁₁,
    exists_mem_closedBall_entrywiseRowColAsymmetry_real almostSymmWitnessMatrix
      (by norm_num) heig₁₀ heig₁₁⟩

end RepairedTheorem

end Papers.arxiv_2109_09000
