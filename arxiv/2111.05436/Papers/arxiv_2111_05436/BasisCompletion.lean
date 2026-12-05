module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luca Notarnicola, Gabor Wiese, "The Hidden Lattice Problem", arXiv:2111.05436 (v1),
https://arxiv.org/abs/2111.05436. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.ZMod.ValMinAbs
public import Papers.arxiv_2111_05436.OrthogonalCompletion

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Systematic Block Bases, Row-Norm Complexity Bounds, Modulus Reduction, and Local `p`-Completion

This module formalizes the practical basis constructions, row-norm complexity bounds,
prime-divisor modulus reduction, and local `p`-completion step from Sections 3.4 and 4.4 of
Notarnicola–Wiese:

* **Systematic block bases `B(M, N)` and `B'(M, N)`**: block index transport
  `Papers.arxiv_2111_05436.blockSplitEquiv`, canonical lifted block matrix
  `Papers.arxiv_2111_05436.canonicalTildeMatrix`, row block matrices
  `Papers.arxiv_2111_05436.orthoBlockMatrix` and
  `Papers.arxiv_2111_05436.congruenceBlockMatrix`, their determinants `N^r` and `N^(m - r)`,
  exact duality `B(M, N) * B'(M, N)ᵀ = N • 1` (`B'(M, N) = N • (B(M, N)ᵀ)⁻¹` over `ℚ` and `ℝ`),
  explicit `ℤ`-bases of `orthoLatticeModN N M` and `congruenceLattice N M`, and exact covolumes
  `|N|^r` and `|N|^(m - r)`.
* **Row-norm bounds and prime-divisor modulus reduction**: Euclidean row-norm bounds
  `max (√(r * N^2 + 1)) |N|` and `max |N| (√((m - r) * N^2 + 1))`, comparison for `m ≤ 2 * r`,
  and modulus reduction along any divisor `p ∣ N` preserving `IsHLPInstance` and relating
  `congruenceLattice` and `orthoLatticeModN`.
* **Local `p`-completion `Λ^{p^∞}` and `𝔽_p`-kernel row replacement**: definition and structural
  properties of `Papers.arxiv_2111_05436.pCompletion`, coincidence with `completion Λ` when
  the completion index divides `p^s`, and single-step basis update preserving rank, completion,
  `p`-completion, shrinking determinant volume and completion index by a factor of `p`, and
  preserving both `congruenceLattice ℓ` and the `ZMod ℓ`-span for every prime `ℓ ≠ p`.

## Main declarations

* `Papers.arxiv_2111_05436.blockSplitEquiv`, `Papers.arxiv_2111_05436.canonicalTildeMatrix`,
  `Papers.arxiv_2111_05436.orthoBlockMatrix`, `Papers.arxiv_2111_05436.congruenceBlockMatrix`,
  `Papers.arxiv_2111_05436.det_orthoBlockMatrix`,
  `Papers.arxiv_2111_05436.det_congruenceBlockMatrix`,
  `Papers.arxiv_2111_05436.orthoBlockMatrix_mul_congruenceBlockMatrix_transpose`,
  `Papers.arxiv_2111_05436.congruenceBlockMatrix_eq_smul_transpose_inv_rat`,
  `Papers.arxiv_2111_05436.orthoBlockBasis`, `Papers.arxiv_2111_05436.congruenceBlockBasis`,
  `Papers.arxiv_2111_05436.covolume_orthoLatticeModN_of_blockInverse`,
  `Papers.arxiv_2111_05436.covolume_congruenceLattice_of_blockInverse`.
* `Papers.arxiv_2111_05436.norm_orthoBlockRow_le`,
  `Papers.arxiv_2111_05436.norm_congruenceBlockRow_le`,
  `Papers.arxiv_2111_05436.sqrt_congruenceRowBound_le_orthoRowBound`,
  `Papers.arxiv_2111_05436.IsHLPInstance.of_dvd`,
  `Papers.arxiv_2111_05436.congruenceLattice_le_of_dvd`,
  `Papers.arxiv_2111_05436.orthoLatticeModN_le_of_dvd`.
* `Papers.arxiv_2111_05436.pCompletion`,
  `Papers.arxiv_2111_05436.pCompletion_eq_completion_of_index_dvd_pow`,
  `Papers.arxiv_2111_05436.kernelStepTuple`, `Papers.arxiv_2111_05436.kernelStepLattice`,
  `Papers.arxiv_2111_05436.linearIndependent_kernelStepTuple`,
  `Papers.arxiv_2111_05436.sublatticeVolume_eq_prime_mul_kernelStepLattice`,
  `Papers.arxiv_2111_05436.card_quotient_completion_eq_prime_mul_kernelStepLattice`,
  `Papers.arxiv_2111_05436.congruenceLattice_kernelStepLattice_of_ne_prime`,
  `Papers.arxiv_2111_05436.modSpan_kernelStepTuple_of_ne_prime`.

## Source correspondence

Source file: `hidden_lattice.tex` (`arXiv:2111.05436v1`):

* Section 3.4, Eq. (5) (lines 1167–1220):
  `Papers.arxiv_2111_05436.orthoBlockMatrix`, `Papers.arxiv_2111_05436.congruenceBlockMatrix`,
  `Papers.arxiv_2111_05436.det_orthoBlockMatrix`,
  `Papers.arxiv_2111_05436.det_congruenceBlockMatrix`,
  `Papers.arxiv_2111_05436.orthoBlockMatrix_mul_congruenceBlockMatrix_transpose`,
  `Papers.arxiv_2111_05436.congruenceBlockMatrix_eq_smul_transpose_inv_rat`,
  `Papers.arxiv_2111_05436.orthoBlockBasis`, `Papers.arxiv_2111_05436.congruenceBlockBasis`.
* Section 3.4 (lines 1295–1338): `Papers.arxiv_2111_05436.pCompletion`,
  `Papers.arxiv_2111_05436.pCompletion_eq_completion_of_index_dvd_pow`,
  `Papers.arxiv_2111_05436.kernelStepTuple`, `Papers.arxiv_2111_05436.kernelStepLattice`,
  `Papers.arxiv_2111_05436.linearIndependent_kernelStepTuple`,
  `Papers.arxiv_2111_05436.sublatticeVolume_eq_prime_mul_kernelStepLattice`,
  `Papers.arxiv_2111_05436.card_quotient_completion_eq_prime_mul_kernelStepLattice`,
  `Papers.arxiv_2111_05436.congruenceLattice_kernelStepLattice_of_ne_prime`,
  `Papers.arxiv_2111_05436.modSpan_kernelStepTuple_of_ne_prime`.
* Sec. 4.4 (lines 2095–2147): `Papers.arxiv_2111_05436.norm_orthoBlockRow_le`,
  `Papers.arxiv_2111_05436.norm_congruenceBlockRow_le`,
  `Papers.arxiv_2111_05436.sqrt_congruenceRowBound_le_orthoRowBound`,
  `Papers.arxiv_2111_05436.IsHLPInstance.of_dvd`,
  `Papers.arxiv_2111_05436.congruenceLattice_le_of_dvd`,
  `Papers.arxiv_2111_05436.orthoLatticeModN_le_of_dvd`.

## Formalization notes

None.
-/

public section

open Finset Function MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2111_05436

/-! ### Systematic block basis matrices `B(M, N)` and `B'(M, N)` -/

/-- Canonical equivalence splitting `Fin m` into the first `m - r` and last `r` coordinates. -/
def blockSplitEquiv {m r : ℕ} (hrm : r ≤ m) : Fin (m - r) ⊕ Fin r ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hrm))

lemma blockSplitEquiv_def {m r : ℕ} (hrm : r ≤ m) :
    blockSplitEquiv hrm = finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hrm)) := by rfl

/-- Embeds a block-indexed integer vector `u : Fin (m - r) ⊕ Fin r → ℤ` into `ℝ^m` along
`blockSplitEquiv hrm`. -/
noncomputable def blockVecToEuclid {m r : ℕ} (hrm : r ≤ m) (u : Fin (m - r) ⊕ Fin r → ℤ) :
    EuclideanSpace ℝ (Fin m) :=
  intToEuclid (u ∘ (blockSplitEquiv hrm).symm)

lemma blockVecToEuclid_def {m r : ℕ} (hrm : r ≤ m) (u : Fin (m - r) ⊕ Fin r → ℤ) :
    blockVecToEuclid hrm u = intToEuclid (u ∘ (blockSplitEquiv hrm).symm) := by rfl

@[simp, grind =]
lemma blockVecToEuclid_apply {m r : ℕ} (hrm : r ≤ m) (u : Fin (m - r) ⊕ Fin r → ℤ) (i : Fin m) :
    blockVecToEuclid hrm u i = (u ((blockSplitEquiv hrm).symm i) : ℝ) := by
  rw [blockVecToEuclid_def, intToEuclid_apply, Function.comp_apply]

lemma blockVecToEuclid_mem_stdEuclideanLattice {m r : ℕ} (hrm : r ≤ m)
    (u : Fin (m - r) ⊕ Fin r → ℤ) :
    blockVecToEuclid hrm u ∈ ZLattice.stdEuclideanLattice m := by
  rw [blockVecToEuclid_def]; exact intToEuclid_mem_stdEuclideanLattice _

lemma inner_blockVecToEuclid {m r : ℕ} (hrm : r ≤ m) (u v : Fin (m - r) ⊕ Fin r → ℤ) :
    ⟪blockVecToEuclid hrm u, blockVecToEuclid hrm v⟫ = ((u ⬝ᵥ v : ℤ) : ℝ) := by
  rw [blockVecToEuclid_def, blockVecToEuclid_def, inner_intToEuclid]
  congr 1; simp only [dotProduct, Function.comp_apply]
  exact Equiv.sum_comp (blockSplitEquiv hrm).symm (fun k ↦ u k * v k)

/-- Row `i` of a generator block matrix `[M₁ | M₂]` embedded in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def blockRowVec {m r : ℕ} (hrm : r ≤ m)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) :
    EuclideanSpace ℝ (Fin m) :=
  blockVecToEuclid hrm (Sum.elim (M₁ i) (M₂ i))

lemma blockRowVec_def {m r : ℕ} (hrm : r ≤ m)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) :
    blockRowVec hrm M₁ M₂ i = blockVecToEuclid hrm (Sum.elim (M₁ i) (M₂ i)) := by rfl

/-- Canonical centered integer lift `Mtilde` of `(-(W * M₁_mod))ᵀ` over `ZMod N.natAbs`, using
`ZMod.valMinAbs` so every entry satisfies `|Mtilde i j| ≤ |N| / 2 ≤ |N|`. -/
def canonicalTildeMatrix {m r : ℕ} (N : ℤ) (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs)) : Matrix (Fin (m - r)) (Fin r) ℤ :=
  ((-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ).map ZMod.valMinAbs

lemma canonicalTildeMatrix_def {m r : ℕ} (N : ℤ) (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs)) :
    canonicalTildeMatrix N M₁ W =
      ((-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ).map ZMod.valMinAbs := by rfl

@[simp, grind =]
lemma canonicalTildeMatrix_apply {m r : ℕ} (N : ℤ) (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs)) (i : Fin (m - r)) (j : Fin r) :
    canonicalTildeMatrix N M₁ W i j =
      ((-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs))) j i).valMinAbs := by
  rw [canonicalTildeMatrix_def]; rfl

lemma canonicalTildeMatrix_map_intCast {m r : ℕ} (N : ℤ) (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs)) :
    (canonicalTildeMatrix N M₁ W).map (Int.cast : ℤ → ZMod N.natAbs) =
      (-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ := by
  ext i j; simp [canonicalTildeMatrix_apply, ZMod.coe_valMinAbs]

lemma abs_canonicalTildeMatrix_le {m r : ℕ} {N : ℤ} (hN : N ≠ 0)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs))
    (i : Fin (m - r)) (j : Fin r) :
    |canonicalTildeMatrix N M₁ W i j| ≤ |N| := by
  have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  rw [canonicalTildeMatrix_apply]
  have hle : ((-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs))) j i).valMinAbs.natAbs ≤ N.natAbs :=
    (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ 2)
  have hcast : (((-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs))) j i).valMinAbs.natAbs : ℤ) ≤
      (N.natAbs : ℤ) := Int.ofNat_le.mpr hle
  rwa [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs] at hcast

/-- Systematic block row basis matrix `B(M, N) = [1_{m-r}, Mtilde; 0, N • 1_r]` for
`M^{⊥_N}`. -/
def orthoBlockMatrix {m r : ℕ} (N : ℤ) (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    Matrix (Fin (m - r) ⊕ Fin r) (Fin (m - r) ⊕ Fin r) ℤ :=
  Matrix.fromBlocks 1 Mtilde 0 (N • 1)

lemma orthoBlockMatrix_def {m r : ℕ} (N : ℤ) (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    orthoBlockMatrix N Mtilde = Matrix.fromBlocks 1 Mtilde 0 (N • 1) := by rfl

/-- Dual block row basis matrix `B'(M, N) = [N • 1_{m-r}, 0; -Mtildeᵀ, 1_r]` for `M_N`. -/
def congruenceBlockMatrix {m r : ℕ} (N : ℤ) (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    Matrix (Fin (m - r) ⊕ Fin r) (Fin (m - r) ⊕ Fin r) ℤ :=
  Matrix.fromBlocks (N • 1) 0 (-Mtildeᵀ) 1

lemma congruenceBlockMatrix_def {m r : ℕ} (N : ℤ) (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    congruenceBlockMatrix N Mtilde = Matrix.fromBlocks (N • 1) 0 (-Mtildeᵀ) 1 := by rfl

/-- Determinant of the orthogonal block matrix: `det B(M, N) = N^r`. -/
@[simp]
theorem det_orthoBlockMatrix {m r : ℕ} (N : ℤ) (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    (orthoBlockMatrix N Mtilde).det = N ^ r := by
  rw [orthoBlockMatrix_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- Determinant of the congruence block matrix: `det B'(M, N) = N^(m - r)`. -/
@[simp]
theorem det_congruenceBlockMatrix {m r : ℕ} (N : ℤ) (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    (congruenceBlockMatrix N Mtilde).det = N ^ (m - r) := by
  rw [congruenceBlockMatrix_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- Exact block duality: `B(M, N) * B'(M, N)ᵀ = N • 1`. -/
theorem orthoBlockMatrix_mul_congruenceBlockMatrix_transpose {m r : ℕ} (N : ℤ)
    (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    orthoBlockMatrix N Mtilde * (congruenceBlockMatrix N Mtilde)ᵀ = N • 1 := by
  rw [orthoBlockMatrix_def, congruenceBlockMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.one_mul, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, add_zero, neg_add_cancel, neg_zero,
    zero_add, Matrix.mul_smul, smul_zero]

/-- Symmetric block duality: `B'(M, N) * B(M, N)ᵀ = N • 1`. -/
theorem congruenceBlockMatrix_mul_orthoBlockMatrix_transpose {m r : ℕ} (N : ℤ)
    (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    congruenceBlockMatrix N Mtilde * (orthoBlockMatrix N Mtilde)ᵀ = N • 1 := by
  have h := congrArg Matrix.transpose
    (orthoBlockMatrix_mul_congruenceBlockMatrix_transpose N Mtilde)
  simpa [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] using h

/-- Transposed block duality: `B(M, N)ᵀ * B'(M, N) = N • 1`. -/
theorem orthoBlockMatrix_transpose_mul_congruenceBlockMatrix {m r : ℕ} (N : ℤ)
    (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    (orthoBlockMatrix N Mtilde)ᵀ * congruenceBlockMatrix N Mtilde = N • 1 := by
  rw [orthoBlockMatrix_def, congruenceBlockMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg,
    add_zero, zero_add, neg_zero, Matrix.smul_mul, Matrix.mul_smul, add_neg_cancel, smul_zero]

private theorem congruenceBlockMatrix_eq_smul_transpose_inv_field {K : Type*} [Field K]
    {m r : ℕ} {N : ℤ} (hNK : (N : K) ≠ 0) (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    (congruenceBlockMatrix N Mtilde).map (Int.cast : ℤ → K) =
      (N : K) • (((orthoBlockMatrix N Mtilde).map (Int.cast : ℤ → K))ᵀ)⁻¹ := by
  set BK := (orthoBlockMatrix N Mtilde).map (Int.cast : ℤ → K)
  set B'K := (congruenceBlockMatrix N Mtilde).map (Int.cast : ℤ → K)
  have hmul : B'K * BKᵀ = (N : K) • (1 : Matrix _ _ K) := by
    have h := congruenceBlockMatrix_mul_orthoBlockMatrix_transpose N Mtilde
    ext i j
    have hij := congrArg (Int.cast : ℤ → K) (congrFun (congrFun h i) j)
    simpa [BK, B'K, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hij
  have hinv : ((N : K)⁻¹ • B'K) * BKᵀ = 1 := by
    rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ hNK, one_smul]
  rw [Matrix.inv_eq_left_inv hinv, smul_smul, mul_inv_cancel₀ hNK, one_smul]

/-- Over `ℚ`, `B'(M, N) = N • ((B(M, N)ᵀ)⁻¹)` for any nonzero `N`. -/
theorem congruenceBlockMatrix_eq_smul_transpose_inv_rat {m r : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    (congruenceBlockMatrix N Mtilde).map (Int.cast : ℤ → ℚ) =
      (N : ℚ) • (((orthoBlockMatrix N Mtilde).map (Int.cast : ℤ → ℚ))ᵀ)⁻¹ :=
  congruenceBlockMatrix_eq_smul_transpose_inv_field (Int.cast_ne_zero.mpr hN) Mtilde

/-- Over `ℝ`, `B'(M, N) = N • ((B(M, N)ᵀ)⁻¹)` for any nonzero `N`. -/
theorem congruenceBlockMatrix_eq_smul_transpose_inv_real {m r : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) :
    (congruenceBlockMatrix N Mtilde).map (Int.cast : ℤ → ℝ) =
      (N : ℝ) • (((orthoBlockMatrix N Mtilde).map (Int.cast : ℤ → ℝ))ᵀ)⁻¹ :=
  congruenceBlockMatrix_eq_smul_transpose_inv_field (Int.cast_ne_zero.mpr hN) Mtilde

/-- Row vector `k` of `orthoBlockMatrix N Mtilde` transported into `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def orthoBlockRow {m r : ℕ} (hrm : r ≤ m) (N : ℤ)
    (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) (k : Fin (m - r) ⊕ Fin r) :
    EuclideanSpace ℝ (Fin m) :=
  blockVecToEuclid hrm (orthoBlockMatrix N Mtilde k)

lemma orthoBlockRow_def {m r : ℕ} (hrm : r ≤ m) (N : ℤ)
    (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) (k : Fin (m - r) ⊕ Fin r) :
    orthoBlockRow hrm N Mtilde k = blockVecToEuclid hrm (orthoBlockMatrix N Mtilde k) := by rfl

/-- Row vector `k` of `congruenceBlockMatrix N Mtilde` transported into `ℝ^m`. -/
noncomputable def congruenceBlockRow {m r : ℕ} (hrm : r ≤ m) (N : ℤ)
    (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) (k : Fin (m - r) ⊕ Fin r) :
    EuclideanSpace ℝ (Fin m) :=
  blockVecToEuclid hrm (congruenceBlockMatrix N Mtilde k)

lemma congruenceBlockRow_def {m r : ℕ} (hrm : r ≤ m) (N : ℤ)
    (Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ) (k : Fin (m - r) ⊕ Fin r) :
    congruenceBlockRow hrm N Mtilde k =
      blockVecToEuclid hrm (congruenceBlockMatrix N Mtilde k) := by rfl

private lemma mem_orthoLatticeModN_iff_blockVecMul {m r : ℕ} (hrm : r ≤ m) {N : ℤ}
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs))
    (hW_left : W * M₂.map (Int.cast : ℤ → ZMod N.natAbs) = 1)
    (hW_right : M₂.map (Int.cast : ℤ → ZMod N.natAbs) * W = 1)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ}
    (hMtilde : Mtilde.map (Int.cast : ℤ → ZMod N.natAbs) =
      (-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ)
    (u : Fin (m - r) ⊕ Fin r → ℤ) :
    blockVecToEuclid hrm u ∈
        orthoLatticeModN N (Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂))) ↔
      ∃ c : Fin (m - r) ⊕ Fin r → ℤ, u = c ᵥ* orthoBlockMatrix N Mtilde := by
  set M := Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂))
  have hM : M ≤ ZLattice.stdEuclideanLattice m :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact blockVecToEuclid_mem_stdEuclideanLattice hrm _)
  rw [mem_orthoLatticeModN_iff_forall_mem hM]
  set M₁' := M₁.map (Int.cast : ℤ → ZMod N.natAbs)
  set M₂' := M₂.map (Int.cast : ℤ → ZMod N.natAbs)
  have hcast_dot (i : Fin r) :
      ((Sum.elim (M₁ i) (M₂ i) ⬝ᵥ u : ℤ) : ZMod N.natAbs) =
        (M₁'.mulVec (fun j ↦ (u (Sum.inl j) : ZMod N.natAbs)) +
          M₂'.mulVec (fun j ↦ (u (Sum.inr j) : ZMod N.natAbs))) i := by
    simp [M₁', M₂', dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  have hmod_iff :
      (∀ w ∈ M, ∃ k : ℤ, ⟪blockVecToEuclid hrm u, w⟫ = ((N * k : ℤ) : ℝ)) ↔
        M₁'.mulVec (fun j ↦ (u (Sum.inl j) : ZMod N.natAbs)) +
          M₂'.mulVec (fun j ↦ (u (Sum.inr j) : ZMod N.natAbs)) = 0 := by
    constructor
    · intro h; ext i
      obtain ⟨k, hk⟩ := h (blockRowVec hrm M₁ M₂ i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [blockRowVec_def, inner_blockVecToEuclid] at hk
      have hdot : u ⬝ᵥ Sum.elim (M₁ i) (M₂ i) = N * k := Int.cast_injective hk
      rw [← hcast_dot i]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mpr
        (by rw [dotProduct_comm, hdot]; exact Int.natAbs_dvd.mpr ⟨k, rfl⟩)
    · intro h w hw
      refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hw
      · rintro _ ⟨i, rfl⟩
        have hi : ((Sum.elim (M₁ i) (M₂ i) ⬝ᵥ u : ℤ) : ZMod N.natAbs) = 0 := by
          rw [hcast_dot i, h]; rfl
        obtain ⟨k, hk⟩ := Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mp hi)
        exact ⟨k, by rw [blockRowVec_def, inner_blockVecToEuclid, dotProduct_comm, hk]⟩
      · rintro x y _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        exact ⟨k₁ + k₂, by rw [inner_add_right, hk₁, hk₂]; push_cast; ring⟩
      · rintro a x _ ⟨k, hk⟩
        refine ⟨a * k, ?_⟩
        rw [← Int.cast_smul_eq_zsmul ℝ a x, real_inner_smul_right, hk]; push_cast; ring
  have hvecMul (c : Fin (m - r) ⊕ Fin r → ℤ) :
      (∀ j : Fin (m - r), (c ᵥ* orthoBlockMatrix N Mtilde) (Sum.inl j) = c (Sum.inl j)) ∧
      (∀ i : Fin r, (c ᵥ* orthoBlockMatrix N Mtilde) (Sum.inr i) =
        ((fun j ↦ c (Sum.inl j)) ᵥ* Mtilde) i + N * c (Sum.inr i)) := by
    refine ⟨fun j ↦ by simp [orthoBlockMatrix_def, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply], fun i ↦ ?_⟩
    simp only [orthoBlockMatrix_def, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hMt_cast (v : Fin (m - r) → ℤ) (i : Fin r) :
      (((v ᵥ* Mtilde) i : ℤ) : ZMod N.natAbs) =
        -((W * M₁').mulVec (fun j ↦ (v j : ZMod N.natAbs)) i) := by
    have h1 : (((v ᵥ* Mtilde) i : ℤ) : ZMod N.natAbs) =
        ((fun j ↦ (v j : ZMod N.natAbs)) ᵥ* Mtilde.map (Int.cast : ℤ → ZMod N.natAbs)) i := by
      simp [Matrix.vecMul, dotProduct]
    rw [h1, hMtilde]
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm, M₁']
  constructor
  · rintro ⟨-, horth⟩
    set u₁ : Fin (m - r) → ℤ := fun j ↦ u (Sum.inl j)
    set u₂ : Fin r → ℤ := fun i ↦ u (Sum.inr i)
    have hW0 : W.mulVec (M₁'.mulVec (fun j ↦ (u₁ j : ZMod N.natAbs)) +
        M₂'.mulVec (fun i ↦ (u₂ i : ZMod N.natAbs))) = 0 := by
      rw [hmod_iff.mp horth, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hW_left,
      Matrix.one_mulVec] at hW0
    have hdiv : ∀ i : Fin r, ∃ l : ℤ, u₂ i - (u₁ ᵥ* Mtilde) i = N * l := fun i ↦ by
      refine Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mp ?_)
      rw [Int.cast_sub, hMt_cast u₁ i, sub_neg_eq_add, add_comm]
      exact congrFun hW0 i
    choose l hl using hdiv
    refine ⟨Sum.elim u₁ l, ?_⟩
    ext (j | i)
    · rw [(hvecMul (Sum.elim u₁ l)).1 j]; rfl
    · rw [(hvecMul (Sum.elim u₁ l)).2 i]; have hli := hl i
      change u₂ i = (u₁ ᵥ* Mtilde) i + N * l i; linarith
  · rintro ⟨c, rfl⟩
    refine ⟨blockVecToEuclid_mem_stdEuclideanLattice hrm _, hmod_iff.mpr ?_⟩
    set c₁ : Fin (m - r) → ℤ := fun j ↦ c (Sum.inl j)
    set c₂ : Fin r → ℤ := fun i ↦ c (Sum.inr i)
    have h1 : (fun j ↦ ((c ᵥ* orthoBlockMatrix N Mtilde) (Sum.inl j) : ZMod N.natAbs)) =
        fun j ↦ (c₁ j : ZMod N.natAbs) := funext fun j ↦ by rw [(hvecMul c).1 j]
    have h2 : (fun i ↦ ((c ᵥ* orthoBlockMatrix N Mtilde) (Sum.inr i) : ZMod N.natAbs)) =
        -((W * M₁').mulVec (fun j ↦ (c₁ j : ZMod N.natAbs))) := by
      ext i; rw [(hvecMul c).2 i]
      have hNc : ((N * c₂ i : ℤ) : ZMod N.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mpr (Int.natAbs_dvd.mpr ⟨c₂ i, rfl⟩)
      rw [Int.cast_add, hMt_cast c₁ i, hNc, add_zero]; rfl
    rw [h1, h2, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hW_right,
      Matrix.one_mul, add_neg_cancel]

private noncomputable def blockBasisOfChar {m r : ℕ} (hrm : r ≤ m)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (A : Matrix (Fin (m - r) ⊕ Fin r) (Fin (m - r) ⊕ Fin r) ℤ) (hdet : A.det ≠ 0)
    (hchar : ∀ u : Fin (m - r) ⊕ Fin r → ℤ,
      blockVecToEuclid hrm u ∈ Λ ↔ ∃ c : Fin (m - r) ⊕ Fin r → ℤ, u = c ᵥ* A) :
    Module.Basis (Fin (m - r) ⊕ Fin r) ℤ Λ := by
  have hmem (k : Fin (m - r) ⊕ Fin r) : blockVecToEuclid hrm (A k) ∈ Λ :=
    (hchar (A k)).mpr ⟨Pi.single k 1, by ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
  have hli : LinearIndependent ℤ
      (fun k : Fin (m - r) ⊕ Fin r ↦ (⟨blockVecToEuclid hrm (A k), hmem k⟩ : Λ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : blockVecToEuclid hrm (c ᵥ* A) = 0 := by
      have hval := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at hval
      rw [← hval]; ext i
      simp [blockVecToEuclid_apply, Matrix.vecMul, dotProduct, Finset.sum_apply]
    have hv0 : c ᵥ* A = 0 := by
      rw [blockVecToEuclid_def, intToEuclid_eq_zero] at hsum
      ext k; simpa using congrFun hsum (blockSplitEquiv hrm k)
    have hv_adj : (c ᵥ* A) ᵥ* A.adjugate = 0 := by rw [hv0, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
      Matrix.vecMul_one] at hv_adj
    intro k
    have hk := congrFun hv_adj k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hk
    exact hk.resolve_left hdet
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range fun k : Fin (m - r) ⊕ Fin r ↦
      (⟨blockVecToEuclid hrm (A k), hmem k⟩ : Λ)) := by
    rintro ⟨v, hv⟩ _
    obtain ⟨zv, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp (hΛ hv)
    set u : Fin (m - r) ⊕ Fin r → ℤ := zv ∘ blockSplitEquiv hrm
    have hu_eq : blockVecToEuclid hrm u = intToEuclid zv := by
      ext i; simp [blockVecToEuclid_apply, u]
    obtain ⟨c, hc⟩ := (hchar u).mp (hu_eq.symm ▸ hv)
    have hcomb : (⟨intToEuclid zv, hv⟩ : Λ) =
        ∑ k : Fin (m - r) ⊕ Fin r, c k • (⟨blockVecToEuclid hrm (A k), hmem k⟩ : Λ) := by
      apply Subtype.ext
      change intToEuclid zv =
        ((∑ k : Fin (m - r) ⊕ Fin r, c k • (⟨blockVecToEuclid hrm (A k), hmem k⟩ : Λ) : Λ) :
          EuclideanSpace ℝ (Fin m))
      rw [← hu_eq, hc]; ext i
      simp [blockVecToEuclid_apply, Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hcomb]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ (c k) (Submodule.subset_span ⟨k, rfl⟩)
  exact Module.Basis.mk hli hspan

/-- The rows of `orthoBlockMatrix N Mtilde` form a `ℤ`-basis of `orthoLatticeModN N M` whenever
`M` is spanned by the rows of `[M₁ | M₂]`, `M₂ mod |N|` has inverse `W`, and `Mtilde` lifts
`(-(W * M₁_mod))ᵀ`. -/
noncomputable def orthoBlockBasis {m r : ℕ} (hrm : r ≤ m) {N : ℤ} (hN : N ≠ 0)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs))
    (hW_left : W * M₂.map (Int.cast : ℤ → ZMod N.natAbs) = 1)
    (hW_right : M₂.map (Int.cast : ℤ → ZMod N.natAbs) * W = 1)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ}
    (hMtilde : Mtilde.map (Int.cast : ℤ → ZMod N.natAbs) =
      (-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ) :
    Module.Basis (Fin (m - r) ⊕ Fin r) ℤ
      (orthoLatticeModN N (Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂)))) :=
  blockBasisOfChar hrm _ (orthoLatticeModN_le_stdEuclideanLattice N _)
    (orthoBlockMatrix N Mtilde) (by rw [det_orthoBlockMatrix]; exact pow_ne_zero r hN)
    (mem_orthoLatticeModN_iff_blockVecMul hrm M₁ M₂ W hW_left hW_right hMtilde)

@[simp, grind =]
lemma orthoBlockBasis_apply {m r : ℕ} (hrm : r ≤ m) {N : ℤ} (hN : N ≠ 0)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs))
    (hW_left : W * M₂.map (Int.cast : ℤ → ZMod N.natAbs) = 1)
    (hW_right : M₂.map (Int.cast : ℤ → ZMod N.natAbs) * W = 1)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ}
    (hMtilde : Mtilde.map (Int.cast : ℤ → ZMod N.natAbs) =
      (-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ)
    (k : Fin (m - r) ⊕ Fin r) :
    ((orthoBlockBasis hrm hN M₁ M₂ W hW_left hW_right hMtilde k :
        orthoLatticeModN N (Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂)))) :
      EuclideanSpace ℝ (Fin m)) = orthoBlockRow hrm N Mtilde k := by
  simp [orthoBlockBasis, blockBasisOfChar, orthoBlockRow_def]

/-- **Exact covolume of `M^{⊥_N}` from the systematic block basis**:
`covolume(M^{⊥_N}) = |N|^r`. -/
theorem covolume_orthoLatticeModN_of_blockInverse {m r : ℕ} (hrm : r ≤ m) {N : ℤ} (hN : N ≠ 0)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs))
    (hW_left : W * M₂.map (Int.cast : ℤ → ZMod N.natAbs) = 1)
    (hW_right : M₂.map (Int.cast : ℤ → ZMod N.natAbs) * W = 1)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ}
    (hMtilde : Mtilde.map (Int.cast : ℤ → ZMod N.natAbs) =
      (-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ) :
    ZLattice.covolume
      (orthoLatticeModN N (Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂)))) volume =
      |(N : ℝ)| ^ r := by
  set M := Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂))
  have := isZLattice_orthoLatticeModN hN M
  let b := orthoBlockBasis hrm hN M₁ M₂ W hW_left hW_right hMtilde
  let BR : Matrix (Fin (m - r) ⊕ Fin r) (Fin (m - r) ⊕ Fin r) ℝ :=
    (orthoBlockMatrix N Mtilde).map (Int.castRingHom ℝ)
  have hgram : Matrix.gram ℝ (fun k ↦ (b k : EuclideanSpace ℝ (Fin m))) = BR * BRᵀ := by
    ext i j
    rw [Matrix.gram_apply, orthoBlockBasis_apply, orthoBlockBasis_apply, orthoBlockRow_def,
      orthoBlockRow_def, inner_blockVecToEuclid]
    simp [BR, Matrix.mul_apply, dotProduct]
  have hsq := ZLattice.covolume_sq_eq_det_gram (orthoLatticeModN N M) b
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, ← sq] at hsq
  have hdetBR : BR.det = (N : ℝ) ^ r := by
    have := (RingHom.map_det (Int.castRingHom ℝ) (orthoBlockMatrix N Mtilde)).symm
    rw [det_orthoBlockMatrix, map_pow] at this; exact this
  rw [hdetBR] at hsq
  have hpow : ((N : ℝ) ^ r) ^ 2 = (|(N : ℝ)| ^ r) ^ 2 := by
    rw [← pow_mul, mul_comm r 2, pow_mul, ← sq_abs (N : ℝ), ← pow_mul, mul_comm 2 r, pow_mul]
  rw [hpow] at hsq
  exact (pow_left_inj₀ (ZLattice.covolume_pos _ volume).le (pow_nonneg (abs_nonneg _) r)
    two_ne_zero).mp hsq

private lemma mem_congruenceLattice_iff_blockVecMul {m r : ℕ} (hrm : r ≤ m) {N : ℤ} (hN : N ≠ 0)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs))
    (hW_left : W * M₂.map (Int.cast : ℤ → ZMod N.natAbs) = 1)
    (hW_right : M₂.map (Int.cast : ℤ → ZMod N.natAbs) * W = 1)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ}
    (hMtilde : Mtilde.map (Int.cast : ℤ → ZMod N.natAbs) =
      (-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ)
    (u : Fin (m - r) ⊕ Fin r → ℤ) :
    blockVecToEuclid hrm u ∈
        congruenceLattice N (Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂))) ↔
      ∃ c : Fin (m - r) ⊕ Fin r → ℤ, u = c ᵥ* congruenceBlockMatrix N Mtilde := by
  set M := Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂))
  have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  rw [congruenceLattice_eq_smul_dual hN M, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy_dual, hy_eq⟩
    have hinner (k : Fin (m - r) ⊕ Fin r) :
        ∃ c : ℤ, u ⬝ᵥ orthoBlockMatrix N Mtilde k = N * c := by
      have hk_mem : orthoBlockRow hrm N Mtilde k ∈ orthoLatticeModN N M := by
        rw [orthoBlockRow_def, mem_orthoLatticeModN_iff_blockVecMul hrm M₁ M₂ W hW_left hW_right
          hMtilde]
        exact ⟨Pi.single k 1, by ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
      obtain ⟨c, hc⟩ := ZLattice.mem_dual.mp hy_dual (orthoBlockRow hrm N Mtilde k) hk_mem
      refine ⟨c, Int.cast_injective (α := ℝ) ?_⟩
      rw [← inner_blockVecToEuclid hrm u (orthoBlockMatrix N Mtilde k), ← orthoBlockRow_def,
        ← hy_eq, real_inner_smul_left, hc]; push_cast; ring
    choose c hc using hinner
    refine ⟨c, ?_⟩
    have hmul : u ᵥ* (orthoBlockMatrix N Mtilde)ᵀ = N • c := by
      ext k; simpa [Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm] using hc k
    have hprod : (u ᵥ* (orthoBlockMatrix N Mtilde)ᵀ) ᵥ* congruenceBlockMatrix N Mtilde =
        (N • c) ᵥ* congruenceBlockMatrix N Mtilde :=
      congrArg (fun v ↦ v ᵥ* congruenceBlockMatrix N Mtilde) hmul
    rw [Matrix.vecMul_vecMul, orthoBlockMatrix_transpose_mul_congruenceBlockMatrix,
      Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.smul_vecMul] at hprod
    ext j
    exact mul_left_cancel₀ hN (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hprod j)
  · rintro ⟨c, rfl⟩
    refine ⟨(N : ℝ)⁻¹ • blockVecToEuclid hrm (c ᵥ* congruenceBlockMatrix N Mtilde), ?_,
      smul_inv_smul₀ hNR _⟩
    rw [ZLattice.mem_dual]
    intro w hw
    obtain ⟨zw, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp
      (orthoLatticeModN_le_stdEuclideanLattice N M hw)
    set v : Fin (m - r) ⊕ Fin r → ℤ := zw ∘ blockSplitEquiv hrm
    have hv_eq : blockVecToEuclid hrm v = intToEuclid zw := by
      ext i; simp [blockVecToEuclid_apply, v]
    obtain ⟨d, hd⟩ := (mem_orthoLatticeModN_iff_blockVecMul hrm M₁ M₂ W hW_left hW_right
      hMtilde v).mp (hv_eq.symm ▸ hw)
    refine ⟨c ⬝ᵥ d, ?_⟩
    rw [← hv_eq, hd, real_inner_smul_left, inner_blockVecToEuclid]
    have hdot : (c ᵥ* congruenceBlockMatrix N Mtilde) ⬝ᵥ (d ᵥ* orthoBlockMatrix N Mtilde) =
        N * (c ⬝ᵥ d) := by
      have hstep : (c ᵥ* congruenceBlockMatrix N Mtilde) ⬝ᵥ (d ᵥ* orthoBlockMatrix N Mtilde) =
          (c ᵥ* congruenceBlockMatrix N Mtilde ᵥ* (orthoBlockMatrix N Mtilde)ᵀ) ⬝ᵥ d := by
        simp only [dotProduct, Matrix.vecMul, Matrix.transpose_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hstep, Matrix.vecMul_vecMul, congruenceBlockMatrix_mul_orthoBlockMatrix_transpose,
        Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
    rw [hdot, Int.cast_mul, inv_mul_cancel_left₀ hNR]

/-- The rows of `congruenceBlockMatrix N Mtilde` form a `ℤ`-basis of `congruenceLattice N M`. -/
noncomputable def congruenceBlockBasis {m r : ℕ} (hrm : r ≤ m) {N : ℤ} (hN : N ≠ 0)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs))
    (hW_left : W * M₂.map (Int.cast : ℤ → ZMod N.natAbs) = 1)
    (hW_right : M₂.map (Int.cast : ℤ → ZMod N.natAbs) * W = 1)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ}
    (hMtilde : Mtilde.map (Int.cast : ℤ → ZMod N.natAbs) =
      (-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ) :
    Module.Basis (Fin (m - r) ⊕ Fin r) ℤ
      (congruenceLattice N (Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂)))) :=
  blockBasisOfChar hrm _ (congruenceLattice_le_stdEuclideanLattice N _)
    (congruenceBlockMatrix N Mtilde) (by rw [det_congruenceBlockMatrix]; exact pow_ne_zero _ hN)
    (mem_congruenceLattice_iff_blockVecMul hrm hN M₁ M₂ W hW_left hW_right hMtilde)

@[simp, grind =]
lemma congruenceBlockBasis_apply {m r : ℕ} (hrm : r ≤ m) {N : ℤ} (hN : N ≠ 0)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs))
    (hW_left : W * M₂.map (Int.cast : ℤ → ZMod N.natAbs) = 1)
    (hW_right : M₂.map (Int.cast : ℤ → ZMod N.natAbs) * W = 1)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ}
    (hMtilde : Mtilde.map (Int.cast : ℤ → ZMod N.natAbs) =
      (-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ)
    (k : Fin (m - r) ⊕ Fin r) :
    ((congruenceBlockBasis hrm hN M₁ M₂ W hW_left hW_right hMtilde k :
        congruenceLattice N (Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂)))) :
      EuclideanSpace ℝ (Fin m)) = congruenceBlockRow hrm N Mtilde k := by
  simp [congruenceBlockBasis, blockBasisOfChar, congruenceBlockRow_def]

/-- **Exact covolume of `M_N` from the dual systematic block basis**:
`covolume(M_N) = |N|^(m - r)`. -/
theorem covolume_congruenceLattice_of_blockInverse {m r : ℕ} (hrm : r ≤ m) {N : ℤ} (hN : N ≠ 0)
    (M₁ : Matrix (Fin r) (Fin (m - r)) ℤ) (M₂ : Matrix (Fin r) (Fin r) ℤ)
    (W : Matrix (Fin r) (Fin r) (ZMod N.natAbs))
    (hW_left : W * M₂.map (Int.cast : ℤ → ZMod N.natAbs) = 1)
    (hW_right : M₂.map (Int.cast : ℤ → ZMod N.natAbs) * W = 1)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ}
    (hMtilde : Mtilde.map (Int.cast : ℤ → ZMod N.natAbs) =
      (-(W * M₁.map (Int.cast : ℤ → ZMod N.natAbs)))ᵀ) :
    ZLattice.covolume
      (congruenceLattice N (Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂)))) volume =
      |(N : ℝ)| ^ (m - r) := by
  set M := Submodule.span ℤ (Set.range (blockRowVec hrm M₁ M₂))
  have hprod := covolume_orthoLatticeModN_mul_congruenceLattice hN M
  rw [covolume_orthoLatticeModN_of_blockInverse hrm hN M₁ M₂ W hW_left hW_right hMtilde] at hprod
  have hpos : (0 : ℝ) < |(N : ℝ)| ^ r := pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hN)) r
  have hpow : |(N : ℝ)| ^ r * |(N : ℝ)| ^ (m - r) = |(N : ℝ)| ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hrm]
  exact mul_left_cancel₀ hpos.ne' (hprod.trans hpow.symm)

/-! ### Row-norm complexity bounds and prime-divisor modulus reduction (Sec. 4.4) -/

private lemma norm_sq_blockVecToEuclid {m r : ℕ} (hrm : r ≤ m) (u : Fin (m - r) ⊕ Fin r → ℤ) :
    ‖blockVecToEuclid hrm u‖ ^ 2 = ∑ k : Fin (m - r) ⊕ Fin r, (u k : ℝ) ^ 2 := by
  rw [blockVecToEuclid_def, norm_sq_intToEuclid]
  exact Equiv.sum_comp (blockSplitEquiv hrm).symm (fun k ↦ (u k : ℝ) ^ 2)

/-- Euclidean row-norm bound for `orthoBlockMatrix N Mtilde` when `|Mtilde i j| ≤ |N|`. -/
theorem norm_orthoBlockRow_le {m r : ℕ} (hrm : r ≤ m) (N : ℤ)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ} (hbound : ∀ i j, |Mtilde i j| ≤ |N|)
    (k : Fin (m - r) ⊕ Fin r) :
    ‖orthoBlockRow hrm N Mtilde k‖ ≤ max (Real.sqrt ((r : ℝ) * (N : ℝ) ^ 2 + 1)) |(N : ℝ)| := by
  rw [orthoBlockRow_def]
  rcases k with i | j
  · refine le_max_of_le_left ?_
    have hsq : ‖blockVecToEuclid hrm (orthoBlockMatrix N Mtilde (Sum.inl i))‖ ^ 2 ≤
        (r : ℝ) * (N : ℝ) ^ 2 + 1 := by
      rw [norm_sq_blockVecToEuclid, Fintype.sum_sum_type]
      have hleft : ∑ j' : Fin (m - r),
          ((orthoBlockMatrix N Mtilde (Sum.inl i) (Sum.inl j') : ℤ) : ℝ) ^ 2 = 1 := by
        simp [orthoBlockMatrix_def, Matrix.one_apply]
      have hright : ∑ j' : Fin r,
          ((orthoBlockMatrix N Mtilde (Sum.inl i) (Sum.inr j') : ℤ) : ℝ) ^ 2 ≤
          (r : ℝ) * (N : ℝ) ^ 2 :=
        (Finset.sum_le_sum fun j' _ ↦ by
          have habs : |(Mtilde i j' : ℝ)| ≤ |(N : ℝ)| := by exact_mod_cast hbound i j'
          simpa [orthoBlockMatrix_def] using sq_le_sq.mpr habs).trans_eq (by simp)
      linarith
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  · refine le_max_of_le_right ?_
    have hsq : ‖blockVecToEuclid hrm (orthoBlockMatrix N Mtilde (Sum.inr j))‖ ^ 2 =
        |(N : ℝ)| ^ 2 := by
      rw [norm_sq_blockVecToEuclid, Fintype.sum_sum_type]
      simp only [orthoBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Int.cast_ite, apply_ite (· ^ 2), Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (abs_nonneg _)]

/-- When `1 ≤ r`, the row-norm bound for `orthoBlockMatrix N Mtilde` simplifies to
`√(r * N^2 + 1)`. -/
theorem norm_orthoBlockRow_le_sqrt {m r : ℕ} (hrm : r ≤ m) (hr : 1 ≤ r) (N : ℤ)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ} (hbound : ∀ i j, |Mtilde i j| ≤ |N|)
    (k : Fin (m - r) ⊕ Fin r) :
    ‖orthoBlockRow hrm N Mtilde k‖ ≤ Real.sqrt ((r : ℝ) * (N : ℝ) ^ 2 + 1) := by
  have hle : |(N : ℝ)| ≤ Real.sqrt ((r : ℝ) * (N : ℝ) ^ 2 + 1) := by
    have hrR : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hsq : |(N : ℝ)| ^ 2 ≤ (r : ℝ) * (N : ℝ) ^ 2 + 1 := by
      rw [sq_abs]; nlinarith [sq_nonneg (N : ℝ)]
    exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  exact (norm_orthoBlockRow_le hrm N hbound k).trans (max_le le_rfl hle)

/-- Euclidean row-norm bound for `congruenceBlockMatrix N Mtilde` when `|Mtilde i j| ≤ |N|`. -/
theorem norm_congruenceBlockRow_le {m r : ℕ} (hrm : r ≤ m) (N : ℤ)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ} (hbound : ∀ i j, |Mtilde i j| ≤ |N|)
    (k : Fin (m - r) ⊕ Fin r) :
    ‖congruenceBlockRow hrm N Mtilde k‖ ≤
      max |(N : ℝ)| (Real.sqrt (((m - r : ℕ) : ℝ) * (N : ℝ) ^ 2 + 1)) := by
  rw [congruenceBlockRow_def]
  rcases k with i | j
  · refine le_max_of_le_left ?_
    have hsq : ‖blockVecToEuclid hrm (congruenceBlockMatrix N Mtilde (Sum.inl i))‖ ^ 2 =
        |(N : ℝ)| ^ 2 := by
      rw [norm_sq_blockVecToEuclid, Fintype.sum_sum_type]
      simp only [congruenceBlockMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, add_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Int.cast_ite, apply_ite (· ^ 2), Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (abs_nonneg _)]
  · refine le_max_of_le_right ?_
    have hsq : ‖blockVecToEuclid hrm (congruenceBlockMatrix N Mtilde (Sum.inr j))‖ ^ 2 ≤
        ((m - r : ℕ) : ℝ) * (N : ℝ) ^ 2 + 1 := by
      rw [norm_sq_blockVecToEuclid, Fintype.sum_sum_type]
      have hleft : ∑ i' : Fin (m - r),
          ((congruenceBlockMatrix N Mtilde (Sum.inr j) (Sum.inl i') : ℤ) : ℝ) ^ 2 ≤
          ((m - r : ℕ) : ℝ) * (N : ℝ) ^ 2 :=
        (Finset.sum_le_sum fun i' _ ↦ by
          have habs : |(Mtilde i' j : ℝ)| ≤ |(N : ℝ)| := by exact_mod_cast hbound i' j
          simpa [congruenceBlockMatrix_def] using sq_le_sq.mpr habs).trans_eq (by simp)
      have hright : ∑ j' : Fin r,
          ((congruenceBlockMatrix N Mtilde (Sum.inr j) (Sum.inr j') : ℤ) : ℝ) ^ 2 = 1 := by
        simp [congruenceBlockMatrix_def, Matrix.one_apply]
      linarith
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- When `r < m`, the row-norm bound for `congruenceBlockMatrix N Mtilde` simplifies to
`√((m - r) * N^2 + 1)`. -/
theorem norm_congruenceBlockRow_le_sqrt {m r : ℕ} (hrm : r < m) (N : ℤ)
    {Mtilde : Matrix (Fin (m - r)) (Fin r) ℤ} (hbound : ∀ i j, |Mtilde i j| ≤ |N|)
    (k : Fin (m - r) ⊕ Fin r) :
    ‖congruenceBlockRow hrm.le N Mtilde k‖ ≤
      Real.sqrt (((m - r : ℕ) : ℝ) * (N : ℝ) ^ 2 + 1) := by
  have hle : |(N : ℝ)| ≤ Real.sqrt (((m - r : ℕ) : ℝ) * (N : ℝ) ^ 2 + 1) := by
    have hmr1 : (1 : ℝ) ≤ ((m - r : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.sub_pos_of_lt hrm)
    have hsq : |(N : ℝ)| ^ 2 ≤ ((m - r : ℕ) : ℝ) * (N : ℝ) ^ 2 + 1 := by
      rw [sq_abs]; nlinarith [sq_nonneg (N : ℝ)]
    exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  exact (norm_congruenceBlockRow_le hrm.le N hbound k).trans (max_le hle le_rfl)

/-- Comparison of the Algorithm II and Algorithm I row-norm bounds when `m ≤ 2 * r`
(`r ≥ m / 2`). -/
theorem sqrt_congruenceRowBound_le_orthoRowBound {m r : ℕ} (hmr : m ≤ 2 * r) (N : ℤ) :
    Real.sqrt (((m - r : ℕ) : ℝ) * (N : ℝ) ^ 2 + 1) ≤
      Real.sqrt ((r : ℝ) * (N : ℝ) ^ 2 + 1) := by
  refine Real.sqrt_le_sqrt ?_
  have hle : ((m - r : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : m - r ≤ r)
  nlinarith [sq_nonneg (N : ℝ)]

/-- **Modulus reduction for HLP instances (Sec. 4.4)**: if `p ∣ N` and
`IsHLPInstance μ r n N L M`, then `IsHLPInstance μ r n p L M`. -/
theorem IsHLPInstance.of_dvd {m r n : ℕ} {μ : ℝ} {p N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hpN : p ∣ N) (hI : IsHLPInstance μ r n N L M) :
    IsHLPInstance μ r n p L M := by
  obtain ⟨hμ, hr, hrn, hnm, hsmall, hrankL, hMZ, hrankM, hsub⟩ := isHLPInstance_iff.mp hI
  exact isHLPInstance_iff.mpr ⟨hμ, hr, hrn, hnm, hsmall, hrankL, hMZ, hrankM, hsub.of_dvd hpN⟩

/-- Divisibility monotonicity of congruence lattices: if `p ∣ N`, then `M_N ≤ M_p`. -/
theorem congruenceLattice_le_of_dvd {m : ℕ} {p N : ℤ} (hpN : p ∣ N)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    congruenceLattice N M ≤ congruenceLattice p M := by
  obtain ⟨q, rfl⟩ := hpN
  intro v hv
  obtain ⟨hvZ, hv_mod⟩ := mem_congruenceLattice_iff.mp hv
  obtain ⟨w, hw, hvw⟩ := memModN_iff.mp hv_mod
  refine mem_congruenceLattice_iff.mpr ⟨hvZ, memModN_iff.mpr ⟨w, hw,
    mem_intCast_smul_stdEuclideanLattice_iff.mpr fun i ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := mem_intCast_smul_stdEuclideanLattice_iff.mp hvw i
  exact ⟨q * k, by rw [hk, mul_assoc]⟩

/-- Divisibility monotonicity of modular orthogonal lattices: if `p ∣ N`, then
`M^{⊥_N} ≤ M^{⊥_p}`. -/
theorem orthoLatticeModN_le_of_dvd {m : ℕ} {p N : ℤ} (hpN : p ∣ N)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    orthoLatticeModN N M ≤ orthoLatticeModN p M := by
  obtain ⟨q, rfl⟩ := hpN
  intro v hv
  obtain ⟨hvZ, horth⟩ := mem_orthoLatticeModN_iff.mp hv
  refine mem_orthoLatticeModN_iff.mpr ⟨hvZ, fun w hw ↦ ?_⟩
  obtain ⟨hwZ, hw_mod⟩ := mem_congruenceLattice_iff.mp hw
  obtain ⟨u, huM, hwu⟩ := memModN_iff.mp hw_mod
  obtain ⟨z, hzZ, hpwz⟩ := (Submodule.mem_smul_pointwise_iff_exists (w - u) (p : ℝ)
    (ZLattice.stdEuclideanLattice m)).mp hwu
  have huZ : u ∈ ZLattice.stdEuclideanLattice m := by
    rw [show u = w - (w - u) by abel]
    exact (ZLattice.stdEuclideanLattice m).sub_mem hwZ
      (intCast_smul_stdEuclideanLattice_le m p hwu)
  obtain ⟨k₁, hk₁⟩ := horth u (mem_congruenceLattice_iff.mpr ⟨huZ, MemModN.of_mem huM⟩)
  obtain ⟨k₂, hk₂⟩ := exists_int_inner_of_mem_stdEuclideanLattice hvZ hzZ
  refine ⟨q * k₁ + k₂, ?_⟩
  rw [show w = u + (p : ℝ) • z by rw [hpwz]; abel, inner_add_right, real_inner_smul_right,
    hk₁, hk₂]
  push_cast; ring

/-- Scaling inclusion between modular orthogonal lattices: for any `p, q : ℤ`,
`q • M^{⊥_p} ≤ M^{⊥_{p * q}}`. -/
theorem smul_orthoLatticeModN_le_of_mul {m : ℕ} (p q : ℤ)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    (q : ℝ) • orthoLatticeModN p M ≤ orthoLatticeModN (p * q) M := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (q : ℝ)
    (orthoLatticeModN p M)).mp hx
  obtain ⟨hvZ, horth⟩ := mem_orthoLatticeModN_iff.mp hv
  refine mem_orthoLatticeModN_iff.mpr ⟨by
    rw [Int.cast_smul_eq_zsmul]; exact (ZLattice.stdEuclideanLattice m).smul_mem q hvZ,
    fun w hw ↦ ?_⟩
  obtain ⟨k, hk⟩ := horth w (congruenceLattice_le_of_dvd ⟨q, rfl⟩ M hw)
  exact ⟨k, by rw [real_inner_smul_left, hk]; push_cast; ring⟩

/-! ### Local `p`-completion `Λ^{p^∞}` and `𝔽_p`-kernel row replacement (Sec. 3.4) -/

/-- The local `p`-completion `Λ^{p^∞} = {v ∈ ℤ^m | ∃ k : ℕ, p^k • v ∈ Λ}`. -/
noncomputable def pCompletion {m : ℕ} (p : ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) where
  carrier := {v | v ∈ ZLattice.stdEuclideanLattice m ∧ ∃ k : ℕ, ((p ^ k : ℕ) : ℤ) • v ∈ Λ}
  zero_mem' := ⟨Submodule.zero_mem _, 0, by simp⟩
  add_mem' := by
    rintro u v ⟨huZ, k₁, hk₁⟩ ⟨hvZ, k₂, hk₂⟩
    refine ⟨Submodule.add_mem _ huZ hvZ, k₁ + k₂, ?_⟩
    have h1 : ((p ^ (k₁ + k₂) : ℕ) : ℤ) • u = ((p ^ k₂ : ℕ) : ℤ) • (((p ^ k₁ : ℕ) : ℤ) • u) := by
      rw [smul_smul, ← Nat.cast_mul, ← pow_add, add_comm]
    have h2 : ((p ^ (k₁ + k₂) : ℕ) : ℤ) • v = ((p ^ k₁ : ℕ) : ℤ) • (((p ^ k₂ : ℕ) : ℤ) • v) := by
      rw [smul_smul, ← Nat.cast_mul, ← pow_add]
    rw [smul_add, h1, h2]
    exact Submodule.add_mem _ (Λ.smul_mem _ hk₁) (Λ.smul_mem _ hk₂)
  smul_mem' := by
    rintro c v ⟨hvZ, k, hk⟩
    exact ⟨Submodule.smul_mem _ c hvZ, k, by rw [smul_comm]; exact Λ.smul_mem c hk⟩

lemma pCompletion_def {m : ℕ} (p : ℕ) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    (pCompletion p Λ : Set (EuclideanSpace ℝ (Fin m))) =
      {v | v ∈ ZLattice.stdEuclideanLattice m ∧ ∃ k : ℕ, ((p ^ k : ℕ) : ℤ) • v ∈ Λ} := by rfl

@[simp, grind =]
lemma mem_pCompletion_iff {m : ℕ} {p : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ pCompletion p Λ ↔
      v ∈ ZLattice.stdEuclideanLattice m ∧ ∃ k : ℕ, ((p ^ k : ℕ) : ℤ) • v ∈ Λ := by
  rw [← SetLike.mem_coe, pCompletion_def]; rfl

lemma pCompletion_le_stdEuclideanLattice {m : ℕ} (p : ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    pCompletion p Λ ≤ ZLattice.stdEuclideanLattice m :=
  fun _ hv ↦ (mem_pCompletion_iff.mp hv).1

lemma le_pCompletion {m : ℕ} (p : ℕ) {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Λ ≤ pCompletion p Λ :=
  fun _ hv ↦ mem_pCompletion_iff.mpr ⟨hΛ hv, 0, by simp [hv]⟩

lemma pCompletion_mono {m : ℕ} (p : ℕ) {Λ₁ Λ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (h : Λ₁ ≤ Λ₂) : pCompletion p Λ₁ ≤ pCompletion p Λ₂ :=
  fun _ hv ↦ let ⟨hvZ, k, hk⟩ := mem_pCompletion_iff.mp hv
    mem_pCompletion_iff.mpr ⟨hvZ, k, h hk⟩

lemma pCompletion_le_completion {m : ℕ} {p : ℕ} (hp : 0 < p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    pCompletion p Λ ≤ completion Λ := fun _ hv ↦
  let ⟨hvZ, k, hk⟩ := mem_pCompletion_iff.mp hv
  (mem_completion_iff_exists_zsmul hΛ).mpr
    ⟨hvZ, ((p ^ k : ℕ) : ℤ), Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne'), hk⟩

@[simp]
lemma pCompletion_idem {m : ℕ} (p : ℕ) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    pCompletion p (pCompletion p Λ) = pCompletion p Λ := by
  refine le_antisymm ?_ (le_pCompletion p (pCompletion_le_stdEuclideanLattice p Λ))
  intro v hv
  obtain ⟨hvZ, k₁, hk₁⟩ := mem_pCompletion_iff.mp hv
  obtain ⟨-, k₂, hk₂⟩ := mem_pCompletion_iff.mp hk₁
  exact mem_pCompletion_iff.mpr ⟨hvZ, k₂ + k₁, by rw [pow_add, Nat.cast_mul, mul_smul]; exact hk₂⟩

/-- For `0 < p` and `Λ ≤ ℤ^m`, `pCompletion p Λ` has the same `ℤ`-rank as `Λ`. -/
@[simp]
theorem finrank_pCompletion {m : ℕ} {p : ℕ} (hp : 0 < p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Module.finrank ℤ (pCompletion p Λ) = Module.finrank ℤ Λ := by
  have := module_finite_of_le_stdEuclideanLattice hΛ
  have := module_finite_of_le_stdEuclideanLattice (pCompletion_le_stdEuclideanLattice p Λ)
  have h1 := Submodule.finrank_mono (le_pCompletion p hΛ)
  have h2 := Submodule.finrank_mono (pCompletion_le_completion hp hΛ)
  rw [finrank_completion hΛ] at h2
  exact le_antisymm h2 h1

/-- If the completion index `(completion Λ : Λ)` divides a power `p^s` (`0 < p`), then the local
`p`-completion coincides with the full completion: `Λ^{p^∞} = \overline{Λ}`. -/
theorem pCompletion_eq_completion_of_index_dvd_pow {m : ℕ} {p s : ℕ} (hp : 0 < p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (hdvd : Nat.card (completion Λ ⧸ Λ.submoduleOf (completion Λ)) ∣ p ^ s) :
    pCompletion p Λ = completion Λ := by
  refine le_antisymm (pCompletion_le_completion hp hΛ) ?_
  intro v hv
  refine mem_pCompletion_iff.mpr ⟨completion_le_stdEuclideanLattice Λ hv, s, ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  set Q := completion Λ ⧸ Λ.submoduleOf (completion Λ)
  let x : Q := Submodule.Quotient.mk ⟨v, hv⟩
  have hx0 : (p ^ s) • x = 0 := by rw [hq, mul_comm, mul_nsmul, card_nsmul_eq_zero']
  have hmem : (p ^ s) • (⟨v, hv⟩ : completion Λ) ∈ Λ.submoduleOf (completion Λ) := by
    rwa [← Submodule.Quotient.mk_eq_zero]
  rw [natCast_zsmul]; exact hmem

/-- Single-step `𝔽_p`-kernel replacement tuple obtained by replacing the `i₀`-th basis vector
of `b` with `x`. -/
noncomputable def kernelStepTuple {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (b : Module.Basis (Fin n) ℤ Λ) (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin m)) :
    Fin n → EuclideanSpace ℝ (Fin m) :=
  Function.update (fun j ↦ (b j : EuclideanSpace ℝ (Fin m))) i₀ x

lemma kernelStepTuple_def {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (b : Module.Basis (Fin n) ℤ Λ) (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin m)) :
    kernelStepTuple b i₀ x = Function.update (fun j ↦ (b j : EuclideanSpace ℝ (Fin m))) i₀ x := by
  rfl

@[simp, grind =]
lemma kernelStepTuple_apply_self {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (b : Module.Basis (Fin n) ℤ Λ) (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin m)) :
    kernelStepTuple b i₀ x i₀ = x := by
  rw [kernelStepTuple_def, Function.update_self]

@[simp, grind =]
lemma kernelStepTuple_apply_of_ne {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (b : Module.Basis (Fin n) ℤ Λ) (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin m))
    {j : Fin n} (hj : j ≠ i₀) :
    kernelStepTuple b i₀ x j = (b j : EuclideanSpace ℝ (Fin m)) := by
  rw [kernelStepTuple_def, Function.update_of_ne hj]

/-- Updated lattice `Λ'` spanned by `kernelStepTuple b i₀ x`. -/
noncomputable def kernelStepLattice {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (b : Module.Basis (Fin n) ℤ Λ) (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin m)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℤ (Set.range (kernelStepTuple b i₀ x))

lemma kernelStepLattice_def {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (b : Module.Basis (Fin n) ℤ Λ) (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin m)) :
    kernelStepLattice b i₀ x = Submodule.span ℤ (Set.range (kernelStepTuple b i₀ x)) := by rfl

private lemma basis_vec_eq_of_kernelStep {m n p : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (b : Module.Basis (Fin n) ℤ Λ)
    {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    (b i₀ : EuclideanSpace ℝ (Fin m)) =
      (p : ℤ) • x - ∑ j ∈ Finset.univ.erase i₀, α j • (b j : EuclideanSpace ℝ (Fin m)) := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦ α j • (b j : EuclideanSpace ℝ (Fin m))) (Finset.mem_univ i₀)
  rw [hα, one_smul] at hsplit; rw [← hx, ← hsplit, add_sub_cancel_right]

/-- The updated tuple `kernelStepTuple b i₀ x` is `ℤ`-linearly independent. -/
theorem linearIndependent_kernelStepTuple {m n p : ℕ} (hp : Nat.Prime p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (b : Module.Basis (Fin n) ℤ Λ)
    {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    LinearIndependent ℤ (kernelStepTuple b i₀ x) := by
  have hli_b : LinearIndependent ℤ (fun j : Fin n ↦ (b j : EuclideanSpace ℝ (Fin m))) :=
    b.linearIndependent.map' Λ.subtype Λ.ker_subtype
  rw [Fintype.linearIndependent_iff] at hli_b ⊢
  intro c hc
  have hpc : ∑ j : Fin n,
      ((if j = i₀ then c i₀ else (p : ℤ) * c j + c i₀ * α j) •
        (b j : EuclideanSpace ℝ (Fin m))) = 0 := by
    have h1 : (p : ℤ) • (∑ j : Fin n, c j • kernelStepTuple b i₀ x j) = 0 := by
      rw [hc, smul_zero]
    rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      kernelStepTuple_apply_self, smul_comm, ← hx, Finset.smul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hα, one_smul] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hsum :
        (∑ j ∈ Finset.univ.erase i₀,
          (if j = i₀ then c i₀ else (p : ℤ) * c j + c i₀ * α j) •
            (b j : EuclideanSpace ℝ (Fin m))) =
        (∑ j ∈ Finset.univ.erase i₀, c i₀ • (α j • (b j : EuclideanSpace ℝ (Fin m)))) +
          ∑ j ∈ Finset.univ.erase i₀, (p : ℤ) • (c j • kernelStepTuple b i₀ x j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, kernelStepTuple_apply_of_ne b i₀ x hne,
        add_smul, mul_smul, mul_smul, add_comm]
    rw [hsum, ← add_assoc]; exact h1
  have hcoeff := hli_b _ hpc
  have hci0 : c i₀ = 0 := by simpa using hcoeff i₀
  intro j
  by_cases hj : j = i₀
  · rwa [hj]
  · have hcj := hcoeff j
    rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, hci0, zero_mul, add_zero, mul_eq_zero] at hcj
    exact hcj.resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

/-- Bundled `ℤ`-basis of `kernelStepLattice b i₀ x`. -/
noncomputable def kernelStepBasis {m n p : ℕ} (hp : Nat.Prime p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (b : Module.Basis (Fin n) ℤ Λ)
    {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    Module.Basis (Fin n) ℤ (kernelStepLattice b i₀ x) :=
  (Module.Basis.span (linearIndependent_kernelStepTuple hp b hα hx)).map
    (LinearEquiv.ofEq _ _ (kernelStepLattice_def b i₀ x).symm)

@[simp, grind =]
lemma kernelStepBasis_apply {m n p : ℕ} (hp : Nat.Prime p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (b : Module.Basis (Fin n) ℤ Λ)
    {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) (j : Fin n) :
    ((kernelStepBasis hp b hα hx j : kernelStepLattice b i₀ x) : EuclideanSpace ℝ (Fin m)) =
      kernelStepTuple b i₀ x j := by
  change ((Module.Basis.span (linearIndependent_kernelStepTuple hp b hα hx) j :
    Submodule.span ℤ (Set.range (kernelStepTuple b i₀ x))) : EuclideanSpace ℝ (Fin m)) = _
  rw [Module.Basis.span_apply]

/-- `Λ` is contained in `kernelStepLattice b i₀ x`. -/
theorem le_kernelStepLattice {m n p : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1)
    {x : EuclideanSpace ℝ (Fin m)}
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    Λ ≤ kernelStepLattice b i₀ x := by
  have hgen (j : Fin n) : (b j : EuclideanSpace ℝ (Fin m)) ∈ kernelStepLattice b i₀ x := by
    rw [kernelStepLattice_def]
    by_cases hj : j = i₀
    · rw [hj, basis_vec_eq_of_kernelStep b hα hx]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ (p : ℤ)
          (Submodule.subset_span ⟨i₀, kernelStepTuple_apply_self b i₀ x⟩))
        (Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ (α k)
          (Submodule.subset_span ⟨k, kernelStepTuple_apply_of_ne b i₀ x
            (Finset.mem_erase.mp hk).1⟩))
    · exact Submodule.subset_span ⟨j, kernelStepTuple_apply_of_ne b i₀ x hj⟩
  intro v hv
  have hrepr := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
  rw [← hrepr]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hgen j)

/-- `kernelStepLattice b i₀ x` is contained in `pCompletion p Λ`. -/
theorem kernelStepLattice_le_pCompletion {m n p : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ}
    {x : EuclideanSpace ℝ (Fin m)} (hxZ : x ∈ ZLattice.stdEuclideanLattice m)
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    kernelStepLattice b i₀ x ≤ pCompletion p Λ := by
  rw [kernelStepLattice_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = i₀
  · subst hj; rw [kernelStepTuple_apply_self]
    refine mem_pCompletion_iff.mpr ⟨hxZ, 1, ?_⟩
    rw [pow_one, ← hx]; exact Submodule.sum_mem _ fun k _ ↦ Λ.smul_mem (α k) (b k).2
  · rw [kernelStepTuple_apply_of_ne b i₀ x hj]; exact le_pCompletion p hΛ (b j).2

/-- The single-step replacement preserves `pCompletion p Λ`. -/
theorem pCompletion_kernelStepLattice {m n p : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1)
    {x : EuclideanSpace ℝ (Fin m)} (hxZ : x ∈ ZLattice.stdEuclideanLattice m)
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    pCompletion p (kernelStepLattice b i₀ x) = pCompletion p Λ :=
  le_antisymm
    ((pCompletion_mono p (kernelStepLattice_le_pCompletion hΛ b hxZ hx)).trans_eq
      (pCompletion_idem p Λ))
    (pCompletion_mono p (le_kernelStepLattice b hα hx))

/-- The single-step replacement preserves `completion Λ`. -/
theorem completion_kernelStepLattice {m n p : ℕ} (hp : Nat.Prime p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1)
    {x : EuclideanSpace ℝ (Fin m)} (hxZ : x ∈ ZLattice.stdEuclideanLattice m)
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    completion (kernelStepLattice b i₀ x) = completion Λ :=
  completion_eq_of_le_completion_of_finrank_eq hΛ
    ((kernelStepLattice_le_pCompletion hΛ b hxZ hx).trans (pCompletion_le_completion hp.pos hΛ))
    (by rw [Module.finrank_eq_card_basis (kernelStepBasis hp b hα hx),
      Module.finrank_eq_card_basis b])

/-- The single-step replacement preserves the `ℚ`-span `span ℚ Λ`. -/
theorem span_rat_kernelStepLattice {m n p : ℕ} (hp : Nat.Prime p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (b : Module.Basis (Fin n) ℤ Λ)
    {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    Submodule.span ℚ (kernelStepLattice b i₀ x : Set (EuclideanSpace ℝ (Fin m))) =
      Submodule.span ℚ (Λ : Set (EuclideanSpace ℝ (Fin m))) := by
  refine le_antisymm ?_ (Submodule.span_mono (le_kernelStepLattice b hα hx))
  rw [Submodule.span_le]
  intro v hv
  have hle : kernelStepLattice b i₀ x ≤
      (Submodule.span ℚ (Λ : Set (EuclideanSpace ℝ (Fin m)))).restrictScalars ℤ := by
    rw [kernelStepLattice_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i₀
    · subst hj; rw [kernelStepTuple_apply_self]
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpx : (p : ℚ) • x ∈ Submodule.span ℚ (Λ : Set (EuclideanSpace ℝ (Fin m))) := by
        rw [show (p : ℚ) • x = ((p : ℤ) • x) by
          rw [← Int.cast_smul_eq_zsmul ℚ (p : ℤ) x, Int.cast_natCast], ← hx]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        rw [← Int.cast_smul_eq_zsmul ℚ (α k)]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (b k).2)
      simpa [inv_smul_smul₀ hpQ] using
        (Submodule.span ℚ (Λ : Set (EuclideanSpace ℝ (Fin m)))).smul_mem (p : ℚ)⁻¹ hpx
    · rw [kernelStepTuple_apply_of_ne b i₀ x hj]; exact Submodule.subset_span (b j).2
  exact hle hv

/-- Exact quotient cardinality `(Λ' : Λ) = p` for the single-step `𝔽_p`-kernel replacement. -/
theorem card_quotient_kernelStepLattice {m n p : ℕ} (hp : Nat.Prime p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (b : Module.Basis (Fin n) ℤ Λ)
    {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    Nat.card (kernelStepLattice b i₀ x ⧸ Λ.submoduleOf (kernelStepLattice b i₀ x)) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let b' := kernelStepBasis hp b hα hx
  let φ : kernelStepLattice b i₀ x →ₗ[ℤ] ZMod p :=
    { toFun := fun v ↦ (b'.repr v i₀ : ZMod p)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (n := p) y
    exact ⟨k • b' i₀, by simp [φ]⟩
  have hker : LinearMap.ker φ = Λ.submoduleOf (kernelStepLattice b i₀ x) := by
    ext v
    rw [LinearMap.mem_ker]
    change (b'.repr v i₀ : ZMod p) = 0 ↔ (v : EuclideanSpace ℝ (Fin m)) ∈ Λ
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hv_sum : (v : EuclideanSpace ℝ (Fin m)) =
        b'.repr v i₀ • x +
          ∑ j ∈ Finset.univ.erase i₀, b'.repr v j • (b j : EuclideanSpace ℝ (Fin m)) := by
      have hrepr := congrArg Subtype.val (b'.sum_repr v)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
      rw [← hrepr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        show (b' i₀ : EuclideanSpace ℝ (Fin m)) = x by simp [b']]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show (b' j : EuclideanSpace ℝ (Fin m)) = (b j : EuclideanSpace ℝ (Fin m)) by
        simp [b', kernelStepTuple_apply_of_ne b i₀ x (Finset.mem_erase.mp hj).1]]
    constructor
    · rintro ⟨q, hq⟩
      rw [hv_sum, hq, mul_comm, mul_smul, ← hx]
      exact Submodule.add_mem _
        (Λ.smul_mem q (Submodule.sum_mem _ fun k _ ↦ Λ.smul_mem (α k) (b k).2))
        (Submodule.sum_mem _ fun j _ ↦ Λ.smul_mem _ (b j).2)
    · intro hvΛ
      have hpx_mem : (b'.repr v i₀) • x ∈ Λ := by
        have htail : ∑ j ∈ Finset.univ.erase i₀, b'.repr v j • (b j : EuclideanSpace ℝ (Fin m)) ∈
            Λ := Submodule.sum_mem _ fun j _ ↦ Λ.smul_mem _ (b j).2
        exact (show (v : EuclideanSpace ℝ (Fin m)) -
          ∑ j ∈ Finset.univ.erase i₀, b'.repr v j • (b j : EuclideanSpace ℝ (Fin m)) =
          b'.repr v i₀ • x by rw [hv_sum]; abel) ▸ Λ.sub_mem hvΛ htail
      let w : Λ := ⟨b'.repr v i₀ • x, hpx_mem⟩
      have hpw : (p : ℤ) • w = b'.repr v i₀ • ∑ j : Fin n, α j • b j := by
        apply Subtype.ext
        simp only [SetLike.val_smul, Submodule.coe_sum, w]
        rw [smul_comm, ← hx]
      have hcoord := congrArg (fun u : Λ ↦ b.repr u i₀) hpw
      have hrhs : b.repr (b'.repr v i₀ • ∑ j : Fin n, α j • b j) i₀ = b'.repr v i₀ := by
        rw [map_smul, map_sum]; simp [Finsupp.single_apply, hα]
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrhs] at hcoord
      exact ⟨b.repr w i₀, hcoord.symm⟩
  have heq : Nat.card (kernelStepLattice b i₀ x ⧸ Λ.submoduleOf (kernelStepLattice b i₀ x)) =
      Nat.card (ZMod p) :=
    Nat.card_congr (((Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℤ _)
      (by simpa using hker.symm)).trans (φ.quotKerEquivOfSurjective hsurj)).toEquiv)
  rw [heq, Nat.card_eq_fintype_card, ZMod.card]

/-- **Exact determinant-volume shrinkage**: `sublatticeVolume Λ = p * sublatticeVolume Λ'`. -/
theorem sublatticeVolume_eq_prime_mul_kernelStepLattice {m n p : ℕ} (hp : Nat.Prime p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1)
    {x : EuclideanSpace ℝ (Fin m)} (hxZ : x ∈ ZLattice.stdEuclideanLattice m)
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    ZLattice.sublatticeCovolume Λ =
      (p : ℝ) * ZLattice.sublatticeCovolume (kernelStepLattice b i₀ x) := by
  have hΛ' : kernelStepLattice b i₀ x ≤ ZLattice.stdEuclideanLattice m :=
    (kernelStepLattice_le_pCompletion hΛ b hxZ hx).trans (pCompletion_le_stdEuclideanLattice p Λ)
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  have := discreteTopology_of_le_stdEuclideanLattice hΛ'
  have hrank : Module.finrank ℤ Λ = Module.finrank ℤ (kernelStepLattice b i₀ x) := by
    rw [Module.finrank_eq_card_basis b,
      Module.finrank_eq_card_basis (kernelStepBasis hp b hα hx)]
  rw [ZLattice.sublatticeCovolume_eq_mul_of_le_same_rank (le_kernelStepLattice b hα hx) hrank,
    card_quotient_kernelStepLattice hp b hα hx]

/-- **Exact completion-index shrinkage**: `(completion Λ : Λ) = p * (completion Λ : Λ')`. -/
theorem card_quotient_completion_eq_prime_mul_kernelStepLattice {m n p : ℕ} (hp : Nat.Prime p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1)
    {x : EuclideanSpace ℝ (Fin m)} (hxZ : x ∈ ZLattice.stdEuclideanLattice m)
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    Nat.card (completion Λ ⧸ Λ.submoduleOf (completion Λ)) =
      p * Nat.card (completion Λ ⧸ (kernelStepLattice b i₀ x).submoduleOf (completion Λ)) := by
  have hΛ' : kernelStepLattice b i₀ x ≤ ZLattice.stdEuclideanLattice m :=
    (kernelStepLattice_le_pCompletion hΛ b hxZ hx).trans (pCompletion_le_stdEuclideanLattice p Λ)
  have hΛ'_comp : kernelStepLattice b i₀ x ≤ completion Λ :=
    (kernelStepLattice_le_pCompletion hΛ b hxZ hx).trans (pCompletion_le_completion hp.pos hΛ)
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  have := discreteTopology_of_le_stdEuclideanLattice hΛ'
  have hrank1 : Module.finrank ℤ Λ = Module.finrank ℤ (completion Λ) :=
    (finrank_completion hΛ).symm
  have hrank2 :
      Module.finrank ℤ (kernelStepLattice b i₀ x) = Module.finrank ℤ (completion Λ) := by
    rw [Module.finrank_eq_card_basis (kernelStepBasis hp b hα hx),
      ← Module.finrank_eq_card_basis b, finrank_completion hΛ]
  have hv_step := sublatticeVolume_eq_prime_mul_kernelStepLattice hp hΛ b hα hxZ hx
  rw [ZLattice.sublatticeCovolume_eq_mul_of_le_same_rank (le_completion hΛ) hrank1,
    ZLattice.sublatticeCovolume_eq_mul_of_le_same_rank hΛ'_comp hrank2, ← mul_assoc] at hv_step
  have hR : (Nat.card (completion Λ ⧸ Λ.submoduleOf (completion Λ)) : ℝ) =
      (p : ℝ) * (Nat.card (completion Λ ⧸ (kernelStepLattice b i₀ x).submoduleOf (completion Λ)) :
        ℝ) := mul_right_cancel₀ (ZLattice.sublatticeCovolume_pos (completion Λ)).ne' hv_step
  exact_mod_cast hR

/-- **Prime-away congruence preservation**: for every prime `ℓ ≠ p`,
`congruenceLattice ℓ Λ' = congruenceLattice ℓ Λ`. -/
theorem congruenceLattice_kernelStepLattice_of_ne_prime {m n p ℓ : ℕ}
    (hp : Nat.Prime p) (hℓ : Nat.Prime ℓ) (hne : ℓ ≠ p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1)
    {x : EuclideanSpace ℝ (Fin m)} (hxZ : x ∈ ZLattice.stdEuclideanLattice m)
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    congruenceLattice (ℓ : ℤ) (kernelStepLattice b i₀ x) = congruenceLattice (ℓ : ℤ) Λ := by
  refine le_antisymm ?_ (congruenceLattice_mono (ℓ : ℤ) (le_kernelStepLattice b hα hx))
  obtain ⟨u, v, huv⟩ := ((Nat.coprime_primes hp hℓ).mpr hne.symm).isCoprime
  have hx_mem : x ∈ congruenceLattice (ℓ : ℤ) Λ := by
    have hpx : (p : ℤ) • x ∈ Λ := by
      rw [← hx]; exact Submodule.sum_mem _ fun k _ ↦ Λ.smul_mem (α k) (b k).2
    refine mem_congruenceLattice_iff.mpr ⟨hxZ, memModN_iff.mpr ⟨u • ((p : ℤ) • x),
      Λ.smul_mem u hpx, ?_⟩⟩
    have hsub : x - u • ((p : ℤ) • x) = ((ℓ : ℤ) : ℝ) • (v • x) := by
      rw [smul_smul, Int.cast_smul_eq_zsmul, smul_smul]
      simpa using (show (1 : ℤ) • x - (u * (p : ℤ)) • x = ((ℓ : ℤ) * v) • x by
        rw [← sub_smul]; congr 1; linarith)
    rw [hsub]
    exact Submodule.smul_mem_pointwise_smul (v • x) ((ℓ : ℤ) : ℝ) (ZLattice.stdEuclideanLattice m)
      ((ZLattice.stdEuclideanLattice m).smul_mem v hxZ)
  have hle : kernelStepLattice b i₀ x ≤ congruenceLattice (ℓ : ℤ) Λ := by
    rw [kernelStepLattice_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i₀
    · subst hj; rwa [kernelStepTuple_apply_self]
    · rw [kernelStepTuple_apply_of_ne b i₀ x hj]; exact le_congruenceLattice (ℓ : ℤ) hΛ (b j).2
  rw [← congruenceLattice_idem (ℓ : ℤ) Λ]
  exact congruenceLattice_mono (ℓ : ℤ) hle

/-- Every vector in `kernelStepTuple b i₀ x` lies in `ZLattice.stdEuclideanLattice m`. -/
lemma kernelStepTuple_mem_stdEuclideanLattice {m n p : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ}
    {x : EuclideanSpace ℝ (Fin m)} (hxZ : x ∈ ZLattice.stdEuclideanLattice m)
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) (j : Fin n) :
    kernelStepTuple b i₀ x j ∈ ZLattice.stdEuclideanLattice m :=
  pCompletion_le_stdEuclideanLattice p Λ
    (kernelStepLattice_le_pCompletion hΛ b hxZ hx
      (by rw [kernelStepLattice_def]; exact Submodule.subset_span ⟨j, rfl⟩))

/-- **Prime-away `ZMod ℓ`-span preservation (Sec. 3.4)**: for every prime `ℓ ≠ p`, the
`ZMod ℓ`-span (and hence `ZMod ℓ`-rank) of the rows of `b'` modulo `ℓ` equals that of `b`. -/
theorem modSpan_kernelStepTuple_of_ne_prime {m n p ℓ : ℕ}
    (hp : Nat.Prime p) (hℓ : Nat.Prime ℓ) (hne : ℓ ≠ p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1)
    {x : EuclideanSpace ℝ (Fin m)} (hxZ : x ∈ ZLattice.stdEuclideanLattice m)
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    Submodule.span (ZMod ℓ)
        (Set.range fun j : Fin n ↦
          piMod ℓ m ⟨kernelStepTuple b i₀ x j,
            kernelStepTuple_mem_stdEuclideanLattice hΛ b hxZ hx j⟩) =
      Submodule.span (ZMod ℓ)
        (Set.range fun j : Fin n ↦ piMod ℓ m ⟨b j, hΛ (b j).2⟩) := by
  obtain ⟨u, v, huv⟩ := ((Nat.coprime_primes hp hℓ).mpr hne.symm).isCoprime
  have hup : (u : ZMod ℓ) * (p : ZMod ℓ) = 1 := by
    have h1 : ((u * (p : ℤ) + v * (ℓ : ℤ) : ℤ) : ZMod ℓ) = 1 := by rw [huv]; simp
    simpa [Int.cast_add, Int.cast_mul] using h1
  have hpx_pi : (p : ZMod ℓ) • piMod ℓ m ⟨x, hxZ⟩ =
      ∑ j : Fin n, (α j : ZMod ℓ) • piMod ℓ m ⟨b j, hΛ (b j).2⟩ := by
    have hEq : (⟨(p : ℤ) • x, (ZLattice.stdEuclideanLattice m).smul_mem (p : ℤ) hxZ⟩ :
        ZLattice.stdEuclideanLattice m) =
        ∑ j : Fin n, α j • (⟨b j, hΛ (b j).2⟩ : ZLattice.stdEuclideanLattice m) := by
      apply Subtype.ext; simpa only [Submodule.coe_sum, SetLike.val_smul] using hx.symm
    have hmap := congrArg (piMod ℓ m) hEq
    have hlhs : piMod ℓ m ⟨(p : ℤ) • x, (ZLattice.stdEuclideanLattice m).smul_mem (p : ℤ) hxZ⟩ =
        (p : ZMod ℓ) • piMod ℓ m ⟨x, hxZ⟩ := by
      change piMod ℓ m ((p : ℤ) • (⟨x, hxZ⟩ : ZLattice.stdEuclideanLattice m)) = _
      rw [map_zsmul]; ext k; simp
    have hrhs : piMod ℓ m (∑ j : Fin n, α j • (⟨b j, hΛ (b j).2⟩ :
        ZLattice.stdEuclideanLattice m)) =
        ∑ j : Fin n, (α j : ZMod ℓ) • piMod ℓ m ⟨b j, hΛ (b j).2⟩ := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_zsmul]; ext k; simp
    rw [← hlhs, ← hrhs, hmap]
  have hpi_self :
      piMod ℓ m ⟨kernelStepTuple b i₀ x i₀,
        kernelStepTuple_mem_stdEuclideanLattice hΛ b hxZ hx i₀⟩ = piMod ℓ m ⟨x, hxZ⟩ :=
    congrArg (piMod ℓ m) (Subtype.ext (kernelStepTuple_apply_self b i₀ x))
  have hpi_ne (j : Fin n) (hj : j ≠ i₀) :
      piMod ℓ m ⟨kernelStepTuple b i₀ x j,
        kernelStepTuple_mem_stdEuclideanLattice hΛ b hxZ hx j⟩ =
      piMod ℓ m ⟨b j, hΛ (b j).2⟩ :=
    congrArg (piMod ℓ m) (Subtype.ext (kernelStepTuple_apply_of_ne b i₀ x hj))
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩; dsimp only
    by_cases hj : j = i₀
    · rw [hj, hpi_self]
      rw [show piMod ℓ m ⟨x, hxZ⟩ =
        (u : ZMod ℓ) • ∑ k : Fin n, (α k : ZMod ℓ) • piMod ℓ m ⟨b k, hΛ (b k).2⟩ by
          rw [← hpx_pi, smul_smul, hup, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    · rw [hpi_ne j hj]; exact Submodule.subset_span ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩; dsimp only
    by_cases hj : j = i₀
    · rw [hj]
      have hbi0 : piMod ℓ m ⟨b i₀, hΛ (b i₀).2⟩ =
          (p : ZMod ℓ) • piMod ℓ m ⟨x, hxZ⟩ -
            ∑ k ∈ Finset.univ.erase i₀, (α k : ZMod ℓ) • piMod ℓ m ⟨b k, hΛ (b k).2⟩ := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun k : Fin n ↦ (α k : ZMod ℓ) • piMod ℓ m ⟨b k, hΛ (b k).2⟩) (Finset.mem_univ i₀)
        rw [hα, Int.cast_one, one_smul] at hsplit; rw [hpx_pi, ← hsplit, add_sub_cancel_right]
      rw [hbi0]
      refine Submodule.sub_mem _
        (Submodule.smul_mem _ (p : ZMod ℓ) (Submodule.subset_span ⟨i₀, hpi_self⟩))
        (Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ (α k : ZMod ℓ)
          (Submodule.subset_span ⟨k, hpi_ne k (Finset.mem_erase.mp hk).1⟩))
    · exact Submodule.subset_span ⟨j, hpi_ne j hj⟩

/-- **Prime-away `ZMod ℓ`-rank preservation (Sec. 3.4)**: for every prime `ℓ ≠ p`, the
`ZMod ℓ`-rank of the span of the rows of `b'` modulo `ℓ` equals that of `b`. -/
theorem finrank_modSpan_kernelStepTuple_of_ne_prime {m n p ℓ : ℕ}
    (hp : Nat.Prime p) (hℓ : Nat.Prime ℓ) (hne : ℓ ≠ p)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {i₀ : Fin n} {α : Fin n → ℤ} (hα : α i₀ = 1)
    {x : EuclideanSpace ℝ (Fin m)} (hxZ : x ∈ ZLattice.stdEuclideanLattice m)
    (hx : ∑ j : Fin n, α j • (b j : EuclideanSpace ℝ (Fin m)) = (p : ℤ) • x) :
    Module.finrank (ZMod ℓ)
        (Submodule.span (ZMod ℓ)
          (Set.range fun j : Fin n ↦
            piMod ℓ m ⟨kernelStepTuple b i₀ x j,
              kernelStepTuple_mem_stdEuclideanLattice hΛ b hxZ hx j⟩)) =
      Module.finrank (ZMod ℓ)
        (Submodule.span (ZMod ℓ)
          (Set.range fun j : Fin n ↦ piMod ℓ m ⟨b j, hΛ (b j).2⟩)) := by
  rw [modSpan_kernelStepTuple_of_ne_prime hp hℓ hne hΛ b hα hxZ hx]

end Papers.arxiv_2111_05436
