module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. Maran, "A note on the article 'On Exploiting Spectral Properties for Solving MDP with Large
State Space'", arXiv:2107.08488 (v1), https://arxiv.org/abs/2107.08488. Original paper copyright
(c) 2021 D. Maran, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import «Papers».arxiv_2107_08488.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed

/-!
# Spectral Radius, Orthogonal Congruence, Schur Stability, and Gelfand's Formula

Formalization of the linear-algebraic and spectral-radius theorems of D. Maran, *"A note on the
article 'On Exploiting Spectral Properties for Solving MDP with Large State Space'"*
(`arXiv:2107.08488v1`), Sections 2 and 3.

## Main declarations

- **Gelfand's formula (Theorem 3.2)**:
  `Papers.arxiv_2107_08488.tendsto_l2OpNorm_pow_one_div`,
  `Papers.arxiv_2107_08488.tendsto_linftyOpNorm_pow_one_div`,
  `Papers.arxiv_2107_08488.gelfand_formula`.
- **Special-case orthogonal congruence and compression bounds (Proposition 2.2 scope)**:
  `Papers.arxiv_2107_08488.perronRoot_orthogonal_equiv_conj`,
  `Papers.arxiv_2107_08488.perronRoot_orthogonalGroup_conj`,
  `Papers.arxiv_2107_08488.perronRoot_compression_le_of_invariant`,
  `Papers.arxiv_2107_08488.perronRoot_compression_eq_of_invariant_dominant`,
  `Papers.arxiv_2107_08488.perronRoot_compression_le_l2OpNorm`,
  `Papers.arxiv_2107_08488.perronRoot_compression_le_of_isSymm`.
- **Schur stability characterization and resolvent series (Proposition 2.3)**:
  `Papers.arxiv_2107_08488.perronRoot_lt_one_iff_isSchurStable`,
  `Papers.arxiv_2107_08488.perronRoot_lt_one_iff_tendsto_pow_zero`,
  `Papers.arxiv_2107_08488.tendsto_sum_pow_of_perronRoot_lt_one` (using
  `Matrix.isUnit_one_sub_of_perronRoot_lt_one` and
  `Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one` from
  `PaperLib.LinearAlgebra.Matrix.Substochastic`).

## Source correspondence

- Section 2, Proposition 2.2 (`main.tex`, lines 143–146): the general rectangular
  statement for `U.IsOrthonormalCols` is false and refuted in `Papers/arxiv_2107_08488/Errata.lean`
  (see also `README.md#formalization-notes`); valid special cases proved here are square
  orthogonal congruence (`Papers.arxiv_2107_08488.perronRoot_orthogonal_equiv_conj`,
  `Papers.arxiv_2107_08488.perronRoot_orthogonalGroup_conj`), invariant-subspace compression
  (`Papers.arxiv_2107_08488.perronRoot_compression_le_of_invariant`,
  `Papers.arxiv_2107_08488.perronRoot_compression_eq_of_invariant_dominant`), and
  Euclidean/symmetric compression (`Papers.arxiv_2107_08488.perronRoot_compression_le_l2OpNorm`,
  `Papers.arxiv_2107_08488.perronRoot_compression_le_of_isSymm`).
- Section 2, Proposition 2.3 (`main.tex`, lines 150–153):
  `Papers.arxiv_2107_08488.perronRoot_lt_one_iff_isSchurStable`,
  `Papers.arxiv_2107_08488.perronRoot_lt_one_iff_tendsto_pow_zero`.
- Section 3, Theorem 3.2 (`main.tex`, lines 200–203):
  `Papers.arxiv_2107_08488.tendsto_l2OpNorm_pow_one_div`,
  `Papers.arxiv_2107_08488.tendsto_linftyOpNorm_pow_one_div`,
  `Papers.arxiv_2107_08488.gelfand_formula`.
-/

public section

open Filter Finset Matrix
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2107_08488

/-! ### 1. Gelfand's Formula for `ℓ²` and `ℓ^∞` Operator Norms (Theorem 3.2) -/

section GelfandFormula

variable {ι : Type*} [Fintype ι]

/-- **Theorem 3.2 (Gelfand's formula, Euclidean `ℓ²` operator norm)**: for any square matrix
`A : Matrix ι ι ℝ`, `Matrix.l2OpNorm (A ^ k) ^ (1 / k)` converges to `Matrix.perronRoot A` as
`k → ∞`. -/
theorem tendsto_l2OpNorm_pow_one_div [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Tendsto (fun k : ℕ ↦ (Matrix.l2OpNorm (A ^ k)) ^ (1 / (k : ℝ))) atTop
      (𝓝 (Matrix.perronRoot A)) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.instL2OpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.instL2OpNormedAlgebra
  let _ : CompleteSpace (Matrix ι ι ℂ) := inferInstance
  have hspec := spectrum.spectralRadius_eq_gelfandRadius (A.map Complex.ofReal)
  have hrad : gelfandRadius (A.map Complex.ofReal) = Matrix.perronRoot A := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  rw [← hrad]
  refine (tendsto_gelfandRadius (A.map Complex.ofReal)).congr fun k ↦ ?_
  rw [one_div, map_ofReal_pow_mat, l2OpNorm_map_ofReal]

/-- **Theorem 3.2 (Gelfand's formula, row-sum `ℓ^∞` operator norm)**: for any square matrix
`A : Matrix ι ι ℝ`, `Matrix.linftyOpNorm (A ^ k) ^ (1 / k)` converges to `Matrix.perronRoot A` as
`k → ∞`. -/
theorem tendsto_linftyOpNorm_pow_one_div [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Tendsto (fun k : ℕ ↦ (Matrix.linftyOpNorm (A ^ k)) ^ (1 / (k : ℝ))) atTop
      (𝓝 (Matrix.perronRoot A)) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius A]
  refine (tendsto_gelfandRadius (A.map Complex.ofReal)).congr fun k ↦ ?_
  rw [one_div, map_ofReal_pow_mat, linftyOpNorm_map_ofReal]

/-- **Theorem 3.2 (Gelfand's formula)**: for any square matrix `A : Matrix ι ι ℝ`,
`lim_{k → ∞} ‖A ^ k‖₂ ^ (1 / k) = Matrix.perronRoot A` and
`lim_{k → ∞} ‖A ^ k‖_∞ ^ (1 / k) = Matrix.perronRoot A`. -/
theorem gelfand_formula [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Tendsto (fun k : ℕ ↦ (Matrix.l2OpNorm (A ^ k)) ^ (1 / (k : ℝ))) atTop
        (𝓝 (Matrix.perronRoot A)) ∧
      Tendsto (fun k : ℕ ↦ (Matrix.linftyOpNorm (A ^ k)) ^ (1 / (k : ℝ))) atTop
        (𝓝 (Matrix.perronRoot A)) :=
  ⟨tendsto_l2OpNorm_pow_one_div A, tendsto_linftyOpNorm_pow_one_div A⟩

end GelfandFormula

/-! ### 2. Special-Case Orthogonal Congruence and Compression Bounds -/

section OrthogonalCongruence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma conj_pow_succ [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (hUUt : U * Uᵀ = 1) (m : ℕ) :
    (Uᵀ * A * U) ^ (m + 1) = Uᵀ * A ^ (m + 1) * U := by
  induction m with
  | zero => simp [pow_one]
  | succ m ih =>
    rw [pow_succ, ih]
    have hassoc :
        (Uᵀ * A ^ (m + 1) * U) * (Uᵀ * A * U) = Uᵀ * A ^ (m + 1) * (U * Uᵀ) * A * U := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hUUt, Matrix.mul_one, Matrix.mul_assoc Uᵀ, ← pow_succ]

/-- **Special case of Proposition 2.2 (square orthogonal equivalence)**: if
`U : Matrix ι κ ℝ` satisfies both `Uᵀ * U = 1` and `U * Uᵀ = 1`, then
`Matrix.perronRoot (Uᵀ * A * U) = Matrix.perronRoot A`. -/
theorem perronRoot_orthogonal_equiv_conj [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) :
    Matrix.perronRoot (Uᵀ * A * U) = Matrix.perronRoot A := by
  have hU : U.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr hUtU
  have hUt : Uᵀ.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr (by simpa using hUUt)
  have hconjA : U * (Uᵀ * A * U) * Uᵀ = A := by
    have hassoc : U * (Uᵀ * A * U) * Uᵀ = (U * Uᵀ) * A * (U * Uᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hUUt, Matrix.one_mul, Matrix.mul_one]
  have hnorm_eq : ∀ k : ℕ, 1 ≤ k →
      Matrix.l2OpNorm ((Uᵀ * A * U) ^ k) = Matrix.l2OpNorm (A ^ k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine le_antisymm ?_ ?_
    · rw [conj_pow_succ A U hUUt m]
      exact isOrthonormalCols_l2OpNorm_conj_le hU (A ^ (m + 1))
    · have hpowA : A ^ (m + 1) = (Uᵀ)ᵀ * (Uᵀ * A * U) ^ (m + 1) * Uᵀ := by
        calc A ^ (m + 1)
            = (U * (Uᵀ * A * U) * Uᵀ) ^ (m + 1) := by rw [hconjA]
          _ = ((Uᵀ)ᵀ * (Uᵀ * A * U) * Uᵀ) ^ (m + 1) := by rw [transpose_transpose]
          _ = (Uᵀ)ᵀ * (Uᵀ * A * U) ^ (m + 1) * Uᵀ :=
              conj_pow_succ (Uᵀ * A * U) Uᵀ (by simpa using hUtU) m
      rw [hpowA]
      exact isOrthonormalCols_l2OpNorm_conj_le hUt ((Uᵀ * A * U) ^ (m + 1))
  have hev :
      (fun k : ℕ ↦ (Matrix.l2OpNorm ((Uᵀ * A * U) ^ k)) ^ (1 / (k : ℝ))) =ᶠ[atTop]
        fun k : ℕ ↦ (Matrix.l2OpNorm (A ^ k)) ^ (1 / (k : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hnorm_eq k hk]
  exact tendsto_nhds_unique (tendsto_l2OpNorm_pow_one_div (Uᵀ * A * U))
    ((tendsto_l2OpNorm_pow_one_div A).congr' hev.symm)

/-- **Special case of Proposition 2.2 (square orthogonal group)**: for any
`A : Matrix ι ι ℝ` and `U ∈ Matrix.orthogonalGroup ι ℝ`,
`Matrix.perronRoot (Uᵀ * A * U) = Matrix.perronRoot A`. -/
theorem perronRoot_orthogonalGroup_conj [DecidableEq ι]
    (A : Matrix ι ι ℝ) {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.orthogonalGroup ι ℝ) :
    Matrix.perronRoot (Uᵀ * A * U) = Matrix.perronRoot A :=
  perronRoot_orthogonal_equiv_conj A U hU.1 hU.2

private lemma map_ofReal_mul_mat {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂]
    (X : Matrix ι₁ ι₂ ℝ) (Y : Matrix ι₂ ι₃ ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

/-- **Invariant-subspace spectral radius bound**: if `U : Matrix ι κ ℝ` has orthonormal columns
and its range is `A`-invariant (`A * U = U * (Uᵀ * A * U)`), then
`Matrix.perronRoot (Uᵀ * A * U) ≤ Matrix.perronRoot A`. -/
theorem perronRoot_compression_le_of_invariant [DecidableEq κ]
    {A : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols)
    (hinv : A * U = U * (Uᵀ * A * U)) :
    Matrix.perronRoot (Uᵀ * A * U) ≤ Matrix.perronRoot A := by
  classical
  by_cases hne : Nonempty κ
  · obtain ⟨μ, w, hw, hBw, hnorm⟩ := exists_eigenvector_norm_eq_perronRoot (Uᵀ * A * U)
    have hmap : A.map Complex.ofReal * U.map Complex.ofReal =
        U.map Complex.ofReal * (Uᵀ * A * U).map Complex.ofReal := by
      rw [← map_ofReal_mul_mat, ← map_ofReal_mul_mat, hinv]
    have hAv : A.map Complex.ofReal *ᵥ (U.map Complex.ofReal *ᵥ w) =
        μ • (U.map Complex.ofReal *ᵥ w) := by
      calc A.map Complex.ofReal *ᵥ (U.map Complex.ofReal *ᵥ w)
          = (A.map Complex.ofReal * U.map Complex.ofReal) *ᵥ w := Matrix.mulVec_mulVec _ _ _
        _ = (U.map Complex.ofReal * (Uᵀ * A * U).map Complex.ofReal) *ᵥ w := by rw [hmap]
        _ = U.map Complex.ofReal *ᵥ ((Uᵀ * A * U).map Complex.ofReal *ᵥ w) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = U.map Complex.ofReal *ᵥ (μ • w) := by rw [hBw]
        _ = μ • (U.map Complex.ofReal *ᵥ w) := Matrix.mulVec_smul _ _ _
    have hUw_ne : U.map Complex.ofReal *ᵥ w ≠ 0 := by
      intro hzero
      apply hw
      exact isOrthonormalCols_map_ofReal_mulVec_injective hU (by simpa using hzero)
    exact hnorm ▸ norm_le_perronRoot_of_mulVec_eq hUw_ne hAv
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    have hzero : Uᵀ * A * U = 0 := Subsingleton.elim _ _
    rw [hzero, perronRoot_zero_mat]
    exact Matrix.perronRoot_nonneg A

/-- **Invariant subspace containing a dominant eigenvector**: if `U : Matrix ι κ ℝ` has
orthonormal columns, `A * U = U * (Uᵀ * A * U)`, and some eigenvector of `A.map Complex.ofReal`
attaining `‖μ‖ = Matrix.perronRoot A` lies in the range of `U.map Complex.ofReal`, then
`Matrix.perronRoot (Uᵀ * A * U) = Matrix.perronRoot A`. -/
theorem perronRoot_compression_eq_of_invariant_dominant [DecidableEq κ]
    {A : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols)
    (hinv : A * U = U * (Uᵀ * A * U))
    (hdom : ∃ (μ : ℂ) (w : κ → ℂ), w ≠ 0 ∧
      A.map Complex.ofReal *ᵥ (U.map Complex.ofReal *ᵥ w) = μ • (U.map Complex.ofReal *ᵥ w) ∧
      ‖μ‖ = Matrix.perronRoot A) :
    Matrix.perronRoot (Uᵀ * A * U) = Matrix.perronRoot A := by
  classical
  refine le_antisymm (perronRoot_compression_le_of_invariant hU hinv) ?_
  obtain ⟨μ, w, hw, hAv, hnorm⟩ := hdom
  have hmap : A.map Complex.ofReal * U.map Complex.ofReal =
      U.map Complex.ofReal * (Uᵀ * A * U).map Complex.ofReal := by
    rw [← map_ofReal_mul_mat, ← map_ofReal_mul_mat, hinv]
  have hUw : U.map Complex.ofReal *ᵥ ((Uᵀ * A * U).map Complex.ofReal *ᵥ w) =
      U.map Complex.ofReal *ᵥ (μ • w) := by
    calc U.map Complex.ofReal *ᵥ ((Uᵀ * A * U).map Complex.ofReal *ᵥ w)
        = (U.map Complex.ofReal * (Uᵀ * A * U).map Complex.ofReal) *ᵥ w :=
          Matrix.mulVec_mulVec _ _ _
      _ = (A.map Complex.ofReal * U.map Complex.ofReal) *ᵥ w := by rw [← hmap]
      _ = A.map Complex.ofReal *ᵥ (U.map Complex.ofReal *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = μ • (U.map Complex.ofReal *ᵥ w) := hAv
      _ = U.map Complex.ofReal *ᵥ (μ • w) := (Matrix.mulVec_smul _ _ _).symm
  have hBw : (Uᵀ * A * U).map Complex.ofReal *ᵥ w = μ • w :=
    isOrthonormalCols_map_ofReal_mulVec_injective hU hUw
  exact hnorm ▸ norm_le_perronRoot_of_mulVec_eq hw hBw

/-- For any square matrix `A : Matrix ι ι ℝ` and any `U : Matrix ι κ ℝ` with orthonormal columns,
`Matrix.perronRoot (Uᵀ * A * U) ≤ Matrix.l2OpNorm A`. -/
theorem perronRoot_compression_le_l2OpNorm [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols) :
    Matrix.perronRoot (Uᵀ * A * U) ≤ Matrix.l2OpNorm A :=
  (perronRoot_le_l2OpNorm (Uᵀ * A * U)).trans (isOrthonormalCols_l2OpNorm_conj_le hU A)

/-- For any symmetric matrix `A : Matrix ι ι ℝ` and any `U : Matrix ι κ ℝ` with orthonormal columns,
`Matrix.perronRoot (Uᵀ * A * U) ≤ Matrix.perronRoot A`. -/
theorem perronRoot_compression_le_of_isSymm [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols) :
    Matrix.perronRoot (Uᵀ * A * U) ≤ Matrix.perronRoot A := by
  classical
  exact (perronRoot_compression_le_l2OpNorm A hU).trans_eq
    (perronRoot_eq_l2OpNorm_of_isSymm hA).symm

end OrthogonalCongruence

/-! ### 3. Schur Stability and Resolvent Convergence (Proposition 2.3) -/

section SchurStability

variable {ι : Type*} [Fintype ι]

/-- **Proposition 2.3 (Quarteroni et al., Theorem 1.5, Schur stability form)**: for any
`A : Matrix ι ι ℝ`, `Matrix.perronRoot A < 1` if and only if `A.IsSchurStable`. -/
theorem perronRoot_lt_one_iff_isSchurStable [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix.perronRoot A < 1 ↔ A.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine ⟨fun h μ hμ ↦ (norm_le_perronRoot_of_mem_spectrum hμ).trans_lt h, fun h ↦ ?_⟩
  by_cases hne : Nonempty ι
  · obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_perronRoot A
    exact hnorm ▸ h μ hμ
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hzero : A = 0 := Subsingleton.elim _ _
    rw [hzero, perronRoot_zero_mat]
    exact zero_lt_one

/-- **Proposition 2.3 (Quarteroni et al., Theorem 1.5, power limit form)**: for any
`A : Matrix ι ι ℝ`, `Matrix.perronRoot A < 1` if and only if
`Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)`. -/
theorem perronRoot_lt_one_iff_tendsto_pow_zero [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix.perronRoot A < 1 ↔ Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) :=
  (perronRoot_lt_one_iff_isSchurStable A).trans Matrix.isSchurStable_iff

/-- When `Matrix.perronRoot A < 1`, the geometric series partial sums
`∑ i ∈ Finset.range k, A ^ i` converge to `(1 - A)⁻¹` as `k → ∞`. -/
theorem tendsto_sum_pow_of_perronRoot_lt_one [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : Matrix.perronRoot A < 1) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, A ^ i) atTop (𝓝 ((1 - A)⁻¹)) :=
  (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hA).tendsto_sum_nat

end SchurStability

end Papers.arxiv_2107_08488
