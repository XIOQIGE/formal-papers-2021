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

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Shifted Gershgorin Disks and Rank Bounds for Complex Matrices

This module formalizes Sections 1 and 2 of Imre Bárány and József Solymosi, *Smaller Gershgorin
disks for multiple eigenvalues for complex matrices* (`arXiv:2109.09000`,
`Gersh2022Oct.tex`), covering classical Gershgorin disks (via
`Matrix.gershgorinRowDisk`), row-shifted Gershgorin disks, strict diagonal dominance rank
consequences, rank lower bounds under row shifts and simultaneous row-and-column shifts, the
contrapositive disk inclusion for eigenvalues of geometric multiplicity at least two, a
counterexample recording the distinction between algebraic and geometric multiplicity on
non-diagonalizable matrices, and an explicit non-vacuity witness with non-real complex entries.

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09000`:

- **Row-shifted Gershgorin disks**:
  - `shiftedOffDiagRowSum`, `shiftedOffDiagRowSum_def`, `shiftedOffDiagRowSum_nonneg`,
    `shiftedOffDiagRowSum_zero`, `shiftedOffDiagRowSum_sub_smul_one`.
  - `shiftedGershgorinDisk`, `shiftedGershgorinDisk_def`, `mem_shiftedGershgorinDisk_iff`,
    `mem_shiftedGershgorinDisk_iff_norm_sub`, `shiftedGershgorinDisk_eq_gershgorinRowDisk_sub`,
    `shiftedGershgorinDisk_zero`.
- **Classical Gershgorin inclusion and strict diagonal dominance**:
  - `mem_iUnion_gershgorinRowDisk_of_hasEigenvalue`,
    `rank_sub_smul_one_eq_card_of_notMem_iUnion_gershgorinRowDisk`,
    `rank_sub_smul_one_eq_of_notMem_iUnion_gershgorinRowDisk`,
    `zero_notMem_iUnion_gershgorinRowDisk_of_isStrictlyRowDiagDominant`,
    `rank_eq_card_of_isStrictlyRowDiagDominant`,
    `rank_eq_of_isStrictlyRowDiagDominant`.
- **Row-shifted and row-and-column-shifted rank bounds**:
  - `card_le_rank_add_one_of_shifted_diag_dom`, `le_rank_add_one_of_shifted_diag_dom`,
    `rank_ge_sub_one_of_shifted_diag_dom`.
  - `card_le_rank_sub_smul_one_add_one_of_shifted_diag_dom`,
    `le_rank_sub_smul_one_add_one_of_shifted_diag_dom`,
    `rank_sub_smul_one_ge_sub_one_of_shifted_diag_dom`,
    `mem_iUnion_shiftedGershgorinDisk_of_two_le_rank_eigenspace`,
    `rank_sub_smul_one_eq_of_shifted_diag_dom_zero`.
  - `card_le_rank_add_two_of_row_col_shifted_diag_dom`,
    `le_rank_add_two_of_row_col_shifted_diag_dom`,
    `rank_ge_sub_two_of_row_col_shifted_diag_dom`.
- **Algebraic-versus-geometric multiplicity counterexample and intended-domain witness**:
  - `algebraicMultiplicityCounterexampleMatrix`, `algebraicMultiplicityCounterexampleMatrix_def`,
    `algebraicMultiplicityCounterexampleShift`, `algebraicMultiplicityCounterexampleShift_def`,
    `exists_rootMultiplicity_ge_two_notMem_iUnion_shiftedGershgorinDisk`.
  - `shiftedGershgorinWitnessMatrix`, `shiftedGershgorinWitnessMatrix_def`,
    `shiftedGershgorinWitnessShift`, `shiftedGershgorinWitnessShift_def`,
    `zero_mem_gershgorinRowDisk_and_two_le_rank_shiftedGershgorinWitness`.

## Source correspondence

- `Gersh2022Oct.tex` (`arXiv:2109.09000`), Section 1:
  - Classical Gershgorin disks and Eq. `\label{eq:gersh}` (lines 140–149):
    `Matrix.gershgorinRowDisk`, `mem_iUnion_gershgorinRowDisk_of_hasEigenvalue`,
    `rank_sub_smul_one_eq_card_of_notMem_iUnion_gershgorinRowDisk`,
    `rank_sub_smul_one_eq_of_notMem_iUnion_gershgorinRowDisk`.
  - Strict diagonal dominance Eq. `\label{eq:gersh0}` (lines 152–157):
    `zero_notMem_iUnion_gershgorinRowDisk_of_isStrictlyRowDiagDominant`,
    `rank_eq_card_of_isStrictlyRowDiagDominant`, `rank_eq_of_isStrictlyRowDiagDominant`.
  - Complex shifted rank bound `\label{th:complex}` and Eq. `\label{eq:rank2}` (lines 179–184):
    `card_le_rank_sub_smul_one_add_one_of_shifted_diag_dom`,
    `le_rank_sub_smul_one_add_one_of_shifted_diag_dom`,
    `rank_sub_smul_one_ge_sub_one_of_shifted_diag_dom`.
  - Shifted Gershgorin disk contrapositive (line 186):
    `shiftedOffDiagRowSum`, `shiftedGershgorinDisk`,
    `mem_iUnion_shiftedGershgorinDisk_of_two_le_rank_eigenspace`.
- `Gersh2022Oct.tex` (`arXiv:2109.09000`), Section 2
  (`\label{sec:complex}`):
  - Zero-shift reduction `\label{rank_bound_1}` and Eq. `\label{eq:rank}` (lines 212–218, 222–224):
    `card_le_rank_add_one_of_shifted_diag_dom`, `le_rank_add_one_of_shifted_diag_dom`,
    `rank_ge_sub_one_of_shifted_diag_dom`.
  - Recovery of classical Gershgorin at `c = 0` (line 226):
    `rank_sub_smul_one_eq_of_shifted_diag_dom_zero`.
  - Simultaneous row-and-column shift remark (lines 229–230):
    `card_le_rank_add_two_of_row_col_shifted_diag_dom`,
    `le_rank_add_two_of_row_col_shifted_diag_dom`,
    `rank_ge_sub_two_of_row_col_shifted_diag_dom`.

## Formalization Notes

In `Gersh2022Oct.tex` (`arXiv:2109.09000`), line 186 remarks after Theorem 1.2
(`\label{th:complex}`) that the
contrapositive shifted-disk inclusion $\lambda \in \bigcup_{i=1}^n D(a_{i,i} - c_i, \rho_i)$ needs
no geometric multiplicity condition. Because $\mathrm{rank}(A - \lambda I) \ge n - 1$ is equivalent
to $\dim_{\mathbb{C}} \ker(A - \lambda I) \le 1$, the contrapositive requires geometric
multiplicity at least two (`mem_iUnion_shiftedGershgorinDisk_of_two_le_rank_eigenspace`); a
non-diagonalizable $3 \times 3$ complex matrix whose zero eigenvalue has algebraic multiplicity two
and geometric multiplicity one while lying outside every shifted disk is verified in
`exists_rootMultiplicity_ge_two_notMem_iUnion_shiftedGershgorinDisk`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2109_09000

open Matrix

/-! ### Row-Shifted Gershgorin Disks -/

section Disks

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup 𝕜]

/-- The `i`-th row-shifted off-diagonal `ℓ₁` radius `∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖`
determined by row shift parameters `c : ι → 𝕜`. -/
noncomputable def shiftedOffDiagRowSum (A : Matrix ι ι 𝕜) (c : ι → 𝕜) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖

/-- Definitional expansion of `shiftedOffDiagRowSum`. -/
theorem shiftedOffDiagRowSum_def (A : Matrix ι ι 𝕜) (c : ι → 𝕜) (i : ι) :
    shiftedOffDiagRowSum A c i = ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ := by rfl

/-- Every shifted off-diagonal row sum is nonnegative. -/
theorem shiftedOffDiagRowSum_nonneg (A : Matrix ι ι 𝕜) (c : ι → 𝕜) (i : ι) :
    0 ≤ shiftedOffDiagRowSum A c i :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- At zero row shift `c = 0`, `shiftedOffDiagRowSum` reduces to `Matrix.offDiagRowSum`. -/
@[simp, grind =] theorem shiftedOffDiagRowSum_zero (A : Matrix ι ι 𝕜) (i : ι) :
    shiftedOffDiagRowSum A 0 i = A.offDiagRowSum i := by
  simp [shiftedOffDiagRowSum_def, offDiagRowSum_def]

/-- The `i`-th row-shifted closed Gershgorin disk of `A` with shift parameters `c : ι → 𝕜`,
centered at `A i i - c i` with radius `shiftedOffDiagRowSum A c i`. -/
noncomputable def shiftedGershgorinDisk (A : Matrix ι ι 𝕜) (c : ι → 𝕜) (i : ι) : Set 𝕜 :=
  Metric.closedBall (A i i - c i) (shiftedOffDiagRowSum A c i)

/-- Definitional expansion of `shiftedGershgorinDisk`. -/
theorem shiftedGershgorinDisk_def (A : Matrix ι ι 𝕜) (c : ι → 𝕜) (i : ι) :
    shiftedGershgorinDisk A c i =
      Metric.closedBall (A i i - c i) (shiftedOffDiagRowSum A c i) := by rfl

/-- Membership in `shiftedGershgorinDisk A c i` in terms of `‖μ - (A i i - c i)‖`. -/
@[simp, grind =] theorem mem_shiftedGershgorinDisk_iff {A : Matrix ι ι 𝕜} {c : ι → 𝕜} {i : ι}
    {μ : 𝕜} :
    μ ∈ shiftedGershgorinDisk A c i ↔ ‖μ - (A i i - c i)‖ ≤ shiftedOffDiagRowSum A c i := by
  rw [shiftedGershgorinDisk_def]
  exact mem_closedBall_iff_norm

/-- Membership in `shiftedGershgorinDisk A c i` in terms of `‖A i i - c i - μ‖`. -/
theorem mem_shiftedGershgorinDisk_iff_norm_sub {A : Matrix ι ι 𝕜} {c : ι → 𝕜} {i : ι} {μ : 𝕜} :
    μ ∈ shiftedGershgorinDisk A c i ↔ ‖A i i - c i - μ‖ ≤ shiftedOffDiagRowSum A c i := by
  rw [mem_shiftedGershgorinDisk_iff, norm_sub_rev]

/-- Over a normed ring, `shiftedGershgorinDisk A c i` coincides with the classical Gershgorin row
disk `(A - Matrix.vecMulVec c 1).gershgorinRowDisk i`. -/
theorem shiftedGershgorinDisk_eq_gershgorinRowDisk_sub {𝕜' : Type*} [NormedRing 𝕜']
    (A : Matrix ι ι 𝕜') (c : ι → 𝕜') (i : ι) :
    shiftedGershgorinDisk A c i = (A - Matrix.vecMulVec c 1).gershgorinRowDisk i := by
  rw [shiftedGershgorinDisk_def, gershgorinRowDisk_eq_closedBall, Matrix.sub_apply, vecMulVec_apply,
    Pi.one_apply, mul_one]
  congr 1
  rw [shiftedOffDiagRowSum_def, offDiagRowSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- At zero row shift `c = 0`, `shiftedGershgorinDisk` reduces to `Matrix.gershgorinRowDisk`. -/
@[simp, grind =] theorem shiftedGershgorinDisk_zero (A : Matrix ι ι 𝕜) (i : ι) :
    shiftedGershgorinDisk A 0 i = A.gershgorinRowDisk i := by
  rw [shiftedGershgorinDisk_def, Pi.zero_apply, sub_zero, shiftedOffDiagRowSum_zero,
    gershgorinRowDisk_eq_closedBall]

end Disks

section ShiftedScalarSub

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedRing 𝕜]

/-- Subtracting a scalar multiple `μ • 1` of the identity matrix leaves every shifted off-diagonal
row sum unchanged. -/
@[simp, grind =] theorem shiftedOffDiagRowSum_sub_smul_one (A : Matrix ι ι 𝕜) (μ : 𝕜) (c : ι → 𝕜)
    (i : ι) :
    shiftedOffDiagRowSum (A - μ • 1) c i = shiftedOffDiagRowSum A c i := by
  rw [shiftedOffDiagRowSum_def, shiftedOffDiagRowSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp [Matrix.one_apply_ne hij]

end ShiftedScalarSub

/-! ### Classical Gershgorin Inclusion and Strict Diagonal Dominance -/

section ClassicalGershgorin

/-- If `A` is strictly row diagonally dominant over a normed additive group, then `0` lies outside
the union of all `Matrix.gershgorinRowDisk`s of `A`. -/
theorem zero_notMem_iUnion_gershgorinRowDisk_of_isStrictlyRowDiagDominant
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsStrictlyRowDiagDominant) :
    (0 : 𝕜) ∉ ⋃ i, A.gershgorinRowDisk i := by
  rw [Set.mem_iUnion, not_exists]
  intro i
  rw [mem_gershgorinRowDisk_iff, zero_sub, norm_neg, not_le]
  exact isStrictlyRowDiagDominant_iff.mp hA i

/-- **Gershgorin's circle theorem (union form)**: every eigenvalue `μ` of `Matrix.toLin' A` over a
normed field belongs to `⋃ i, A.gershgorinRowDisk i`. -/
theorem mem_iUnion_gershgorinRowDisk_of_hasEigenvalue {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [NormedField 𝕜] {A : Matrix ι ι 𝕜} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    μ ∈ ⋃ i, A.gershgorinRowDisk i :=
  Set.mem_iUnion.mpr (Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue hμ)

/-- Every strictly row diagonally dominant square matrix over a normed field has full rank
`Fintype.card ι`. -/
theorem rank_eq_card_of_isStrictlyRowDiagDominant {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [NormedField 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsStrictlyRowDiagDominant) :
    A.rank = Fintype.card ι :=
  Matrix.rank_of_isUnit A hA.isUnit

/-- Every strictly row diagonally dominant `n × n` matrix indexed by `Fin n` over a normed field
has rank `n`. -/
theorem rank_eq_of_isStrictlyRowDiagDominant {n : ℕ} {𝕜 : Type*} [NormedField 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsStrictlyRowDiagDominant) :
    A.rank = n := by
  simpa using rank_eq_card_of_isStrictlyRowDiagDominant hA

/-- If `μ` lies outside the union of all `Matrix.gershgorinRowDisk`s of `A`, then `A - μ • 1` has
full rank `Fintype.card ι`. -/
theorem rank_sub_smul_one_eq_card_of_notMem_iUnion_gershgorinRowDisk
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedField 𝕜]
    {A : Matrix ι ι 𝕜} {μ : 𝕜} (hμ : μ ∉ ⋃ i, A.gershgorinRowDisk i) :
    (A - μ • 1).rank = Fintype.card ι := by
  apply rank_eq_card_of_isStrictlyRowDiagDominant
  rw [isStrictlyRowDiagDominant_iff]
  intro i
  have hi : μ ∉ A.gershgorinRowDisk i := fun h ↦ hμ (Set.mem_iUnion.mpr ⟨i, h⟩)
  rw [mem_gershgorinRowDisk_iff, norm_sub_rev, not_le] at hi
  rw [← shiftedOffDiagRowSum_zero, shiftedOffDiagRowSum_sub_smul_one, shiftedOffDiagRowSum_zero]
  simpa using hi

/-- For any `n × n` complex matrix `A`, if `μ` lies outside `⋃ i, A.gershgorinRowDisk i`, then
`A - μ • 1` has full rank `n`. -/
theorem rank_sub_smul_one_eq_of_notMem_iUnion_gershgorinRowDisk {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (hμ : μ ∉ ⋃ i, A.gershgorinRowDisk i) :
    (A - μ • 1).rank = n := by
  simpa using rank_sub_smul_one_eq_card_of_notMem_iUnion_gershgorinRowDisk hμ

end ClassicalGershgorin

/-! ### Rank Lower Bounds via Row Shifts and Simultaneous Row-Column Shifts -/

section ShiftedRankBounds

private lemma rank_sub_le {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜]
    (A B : Matrix ι ι 𝕜) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  exact (Matrix.rank_add_le A (-B)).trans (by rw [Matrix.rank_neg])

/-- If there exist row shifts `c : ι → 𝕜` making `A` strictly diagonally dominant row-by-row after
subtracting `c i` from row `i`, then `Fintype.card ι ≤ A.rank + 1`. -/
theorem card_le_rank_add_one_of_shifted_diag_dom {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [NormedField 𝕜] (A : Matrix ι ι 𝕜)
    (hc : ∃ c : ι → 𝕜, ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i‖) :
    Fintype.card ι ≤ A.rank + 1 := by
  rcases hc with ⟨c, hc⟩
  let C : Matrix ι ι 𝕜 := Matrix.vecMulVec c 1
  have hD : (A - C).IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro i
    simpa [C, offDiagRowSum_def, vecMulVec_apply] using hc i
  calc
    Fintype.card ι = (A - C).rank := (rank_eq_card_of_isStrictlyRowDiagDominant hD).symm
    _ ≤ A.rank + C.rank := rank_sub_le A C
    _ ≤ A.rank + 1 := Nat.add_le_add_left (Matrix.rank_vecMulVec_le c 1) A.rank

/-- For an `n × n` complex matrix `A`, if there exist row shift parameters `c : Fin n → ℂ` such
that `∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i‖` for every row `i`, then
`n ≤ A.rank + 1`. -/
theorem le_rank_add_one_of_shifted_diag_dom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hc : ∃ c : Fin n → ℂ, ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i‖) :
    n ≤ A.rank + 1 := by
  simpa using card_le_rank_add_one_of_shifted_diag_dom A hc

/-- For an `n × n` complex matrix `A`, if there exist row shift parameters `c : Fin n → ℂ` such
that `∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i‖` for every row `i`, then
`n - 1 ≤ A.rank`. -/
theorem rank_ge_sub_one_of_shifted_diag_dom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hc : ∃ c : Fin n → ℂ, ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i‖) :
    n - 1 ≤ A.rank := by
  have h := le_rank_add_one_of_shifted_diag_dom A hc
  omega

/-- Over any normed field, if there exist row shift parameters `c : ι → 𝕜` such that
`∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i - μ‖` for every row `i`, then
`Fintype.card ι ≤ (A - μ • 1).rank + 1`. -/
theorem card_le_rank_sub_smul_one_add_one_of_shifted_diag_dom
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedField 𝕜]
    (A : Matrix ι ι 𝕜) (μ : 𝕜)
    (hc : ∃ c : ι → 𝕜, ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i - μ‖) :
    Fintype.card ι ≤ (A - μ • 1).rank + 1 := by
  rcases hc with ⟨c, hc⟩
  refine card_le_rank_add_one_of_shifted_diag_dom (A - μ • 1) ⟨c, fun i ↦ ?_⟩
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖(A - μ • 1) i j - c i‖ =
      ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ := by
    rw [← shiftedOffDiagRowSum_def, shiftedOffDiagRowSum_sub_smul_one, shiftedOffDiagRowSum_def]
  rw [hoff]
  simpa [sub_right_comm] using hc i

/-- For an `n × n` complex matrix `A` and scalar `μ : ℂ`, if there exist row shifts
`c : Fin n → ℂ` with `∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i - μ‖` for all `i`,
then `n ≤ (A - μ • 1).rank + 1`. -/
theorem le_rank_sub_smul_one_add_one_of_shifted_diag_dom {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hc : ∃ c : Fin n → ℂ, ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i - μ‖) :
    n ≤ (A - μ • 1).rank + 1 := by
  simpa using card_le_rank_sub_smul_one_add_one_of_shifted_diag_dom A μ hc

/-- For an `n × n` complex matrix `A` and scalar `μ : ℂ`, if there exist row shifts
`c : Fin n → ℂ` with `∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i - μ‖` for all `i`,
then `n - 1 ≤ (A - μ • 1).rank`. -/
theorem rank_sub_smul_one_ge_sub_one_of_shifted_diag_dom {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hc : ∃ c : Fin n → ℂ, ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i - μ‖) :
    n - 1 ≤ (A - μ • 1).rank := by
  have h := le_rank_sub_smul_one_add_one_of_shifted_diag_dom A μ hc
  omega

/-- **Shifted Gershgorin disk theorem for multiple eigenvalues**: if `μ : ℂ` has eigenspace
dimension at least `2` for `Matrix.toLin' A`, then for every choice of row shifts `c : Fin n → ℂ`,
`μ` belongs to `⋃ i, A.shiftedGershgorinDisk c i`. -/
theorem mem_iUnion_shiftedGershgorinDisk_of_two_le_rank_eigenspace {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hmult : (2 : Cardinal) ≤ Module.rank ℂ (Module.End.eigenspace (Matrix.toLin' A) μ))
    (c : Fin n → ℂ) :
    μ ∈ ⋃ i, shiftedGershgorinDisk A c i := by
  by_contra hnot
  have hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i - μ‖ := by
    intro i
    have hi : μ ∉ shiftedGershgorinDisk A c i := fun h ↦ hnot (Set.mem_iUnion.mpr ⟨i, h⟩)
    rwa [mem_shiftedGershgorinDisk_iff_norm_sub, shiftedOffDiagRowSum_def, not_le] at hi
  have hrank_ge : n ≤ (A - μ • 1).rank + 1 :=
    le_rank_sub_smul_one_add_one_of_shifted_diag_dom A μ ⟨c, hdom⟩
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (A - μ • 1)
  have hf_eq : f = Matrix.toLin' A - μ • 1 := by
    rw [show f = Matrix.toLin' (A - μ • 1) from rfl, map_sub, map_smul, Matrix.toLin'_one]
    rfl
  have hker : Module.End.eigenspace (Matrix.toLin' A) μ = LinearMap.ker f := by
    rw [Module.End.eigenspace_def, hf_eq]
  have hrng_rank : ((A - μ • 1).rank : Cardinal) = Module.rank ℂ (LinearMap.range f) := by
    let b := Pi.basisFun ℂ (Fin n)
    rw [(A - μ • 1).rank_eq_finrank_range_toLin b b, Matrix.toLin_eq_toLin',
      Module.finrank_eq_rank]
  have hrn : ((A - μ • 1).rank : Cardinal) +
      Module.rank ℂ (Module.End.eigenspace (Matrix.toLin' A) μ) = (n : Cardinal) := by
    rw [hrng_rank, hker, LinearMap.rank_range_add_rank_ker f, rank_fun', Fintype.card_fin]
  have hle_card : (((A - μ • 1).rank + 2 : ℕ) : Cardinal) ≤ (n : Cardinal) := by
    rw [Nat.cast_add, Nat.cast_ofNat, ← hrn]
    exact add_le_add_right hmult _
  have hle_nat : (A - μ • 1).rank + 2 ≤ n := Nat.cast_le.mp hle_card
  omega

/-- Specializing the shifted diagonal-dominance condition to the zero shift `c = 0` recovers the
full-rank conclusion `(A - μ • 1).rank = n` of Gershgorin's circle theorem. -/
theorem rank_sub_smul_one_eq_of_shifted_diag_dom_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (h0 : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, ‖A i j - (0 : Fin n → ℂ) i‖ <
        ‖A i i - (0 : Fin n → ℂ) i - μ‖) :
    (A - μ • 1).rank = n := by
  apply rank_sub_smul_one_eq_of_notMem_iUnion_gershgorinRowDisk
  rw [Set.mem_iUnion, not_exists]
  intro i
  rw [mem_gershgorinRowDisk_iff, norm_sub_rev, offDiagRowSum_def, not_le]
  simpa using h0 i

/-- Over any normed field, if there exist simultaneous row shifts `c : ι → 𝕜` and column shifts
`e : ι → 𝕜` making `D i j = A i j - c i - e j` strictly row diagonally dominant, then
`Fintype.card ι ≤ A.rank + 2`. -/
theorem card_le_rank_add_two_of_row_col_shifted_diag_dom {ι 𝕜 : Type*} [Fintype ι]
    [DecidableEq ι] [NormedField 𝕜] (A : Matrix ι ι 𝕜)
    (hce : ∃ c e : ι → 𝕜,
      ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i - e j‖ < ‖A i i - c i - e i‖) :
    Fintype.card ι ≤ A.rank + 2 := by
  rcases hce with ⟨c, e, hce⟩
  let C : Matrix ι ι 𝕜 := Matrix.vecMulVec c 1
  let E : Matrix ι ι 𝕜 := Matrix.vecMulVec 1 e
  have hD : (A - C - E).IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro i
    simpa [C, E, offDiagRowSum_def, vecMulVec_apply] using hce i
  have hC : C.rank ≤ 1 := Matrix.rank_vecMulVec_le c 1
  have hE : E.rank ≤ 1 := Matrix.rank_vecMulVec_le 1 e
  calc
    Fintype.card ι = (A - C - E).rank := (rank_eq_card_of_isStrictlyRowDiagDominant hD).symm
    _ ≤ (A - C).rank + E.rank := rank_sub_le (A - C) E
    _ ≤ (A.rank + C.rank) + E.rank := Nat.add_le_add_right (rank_sub_le A C) E.rank
    _ ≤ A.rank + 2 := by omega

/-- For an `n × n` complex matrix `A`, if there exist row shifts `c : Fin n → ℂ` and column shifts
`e : Fin n → ℂ` with `∑ j ∈ Finset.univ.erase i, ‖A i j - c i - e j‖ < ‖A i i - c i - e i‖` for
all `i`, then `n ≤ A.rank + 2`. -/
theorem le_rank_add_two_of_row_col_shifted_diag_dom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hce : ∃ c e : Fin n → ℂ,
      ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i - e j‖ < ‖A i i - c i - e i‖) :
    n ≤ A.rank + 2 := by
  simpa using card_le_rank_add_two_of_row_col_shifted_diag_dom A hce

/-- For an `n × n` complex matrix `A`, if there exist row shifts `c : Fin n → ℂ` and column shifts
`e : Fin n → ℂ` with `∑ j ∈ Finset.univ.erase i, ‖A i j - c i - e j‖ < ‖A i i - c i - e i‖` for
all `i`, then `n - 2 ≤ A.rank`. -/
theorem rank_ge_sub_two_of_row_col_shifted_diag_dom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hce : ∃ c e : Fin n → ℂ,
      ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i - e j‖ < ‖A i i - c i - e i‖) :
    n - 2 ≤ A.rank := by
  have h := le_rank_add_two_of_row_col_shifted_diag_dom A hce
  omega

end ShiftedRankBounds

/-! ### Algebraic vs Geometric Multiplicity Counterexample and Non-Vacuity Witness -/

section Witnesses

/-- Concrete `3 × 3` complex matrix with non-real entry `5 * Complex.I` whose eigenvalue `0` has
algebraic multiplicity `2` (`charpoly = X ^ 2 * (X - C (5 * I))`) and geometric multiplicity `1`. -/
def algebraicMultiplicityCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3
    | 0, 1 => -9
    | 0, 2 => -9
    | 1, 0 => 1
    | 1, 1 => -3
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 5 * Complex.I

/-- Definitional expansion of `algebraicMultiplicityCounterexampleMatrix`. -/
theorem algebraicMultiplicityCounterexampleMatrix_def :
    algebraicMultiplicityCounterexampleMatrix =
      Matrix.of fun (i j : Fin 3) ↦
        match i, j with
        | 0, 0 => (3 : ℂ)
        | 0, 1 => -9
        | 0, 2 => -9
        | 1, 0 => 1
        | 1, 1 => -3
        | 1, 2 => 1
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => 5 * Complex.I := by rfl

/-- Row shift vector `c = (-9, 1, 0)` making every shifted Gershgorin disk of
`algebraicMultiplicityCounterexampleMatrix` have radius `0` and exclude `0`. -/
def algebraicMultiplicityCounterexampleShift : Fin 3 → ℂ
  | 0 => -9
  | 1 => 1
  | 2 => 0

/-- Definitional expansion of `algebraicMultiplicityCounterexampleShift`. -/
theorem algebraicMultiplicityCounterexampleShift_def (i : Fin 3) :
    algebraicMultiplicityCounterexampleShift i =
      match i with
      | 0 => (-9 : ℂ)
      | 1 => 1
      | 2 => 0 := by
  fin_cases i <;> rfl

/-- Eigenvalue `0` of `algebraicMultiplicityCounterexampleMatrix` has algebraic multiplicity at
least `2` in the characteristic polynomial, yet `0` lies outside the union of the shifted
Gershgorin disks for `algebraicMultiplicityCounterexampleShift` (confirming that geometric, rather
than algebraic, multiplicity at least `2` is required for shifted-disk inclusion). -/
theorem exists_rootMultiplicity_ge_two_notMem_iUnion_shiftedGershgorinDisk :
    let A := algebraicMultiplicityCounterexampleMatrix
    let c := algebraicMultiplicityCounterexampleShift
    Module.End.HasEigenvalue (Matrix.toLin' A) 0 ∧
      2 ≤ A.charpoly.rootMultiplicity 0 ∧
      (∀ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ‖A i j - c i‖ < ‖A i i - c i - 0‖) ∧
      (0 : ℂ) ∉ ⋃ i, shiftedGershgorinDisk A c i := by
  dsimp only
  have hdom : ∀ i : Fin 3,
      ∑ j ∈ Finset.univ.erase i,
        ‖algebraicMultiplicityCounterexampleMatrix i j -
          algebraicMultiplicityCounterexampleShift i‖ <
      ‖algebraicMultiplicityCounterexampleMatrix i i -
        algebraicMultiplicityCounterexampleShift i - 0‖ := by
    intro i
    fin_cases i <;>
      norm_num [algebraicMultiplicityCounterexampleMatrix_def,
        algebraicMultiplicityCounterexampleShift_def, Fin.sum_univ_three, norm_mul, Complex.norm_I]
  refine ⟨?_, ?_, hdom, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![3, 1, 0]) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, zero_smul]
      ext i
      fin_cases i <;>
        norm_num [algebraicMultiplicityCounterexampleMatrix_def, Matrix.toLin'_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · intro h
      have h0 : (![3, 1, 0] : Fin 3 → ℂ) 0 = 0 := congr_fun h 0
      norm_num at h0
  · have hcp : algebraicMultiplicityCounterexampleMatrix.charpoly =
        Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (5 * Complex.I)) := by
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp only [Fin.isValue, Matrix.charmatrix_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true,
        Matrix.charmatrix_apply_ne, algebraicMultiplicityCounterexampleMatrix_def, Matrix.of_apply,
        map_neg, map_ofNat, map_one, map_zero, map_mul]
      ring
    rw [hcp]
    have hne : Polynomial.X - Polynomial.C (5 * Complex.I) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero (5 * Complex.I)
    have hpow : (Polynomial.X - Polynomial.C (0 : ℂ)) ^ 2 ∣
        Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (5 * Complex.I)) := by
      simp
    exact (Polynomial.le_rootMultiplicity_iff (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero)
      hne)).mpr hpow
  · rw [Set.mem_iUnion, not_exists]
    intro i
    rw [mem_shiftedGershgorinDisk_iff_norm_sub, shiftedOffDiagRowSum_def, not_le]
    exact hdom i

/-- Explicit `3 × 3` complex matrix with genuinely non-real entries for which `0` lies inside
every classical Gershgorin disk, while a suitable complex row shift excludes `0` and certifies
`2 ≤ rank`. -/
def shiftedGershgorinWitnessMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 4 * Complex.I
    | 0, 1 => -2 * Complex.I
    | 0, 2 => -3 * Complex.I
    | 1, 0 => -3
    | 1, 1 => 4
    | 1, 2 => -2
    | 2, 0 => 3 + 4 * Complex.I
    | 2, 1 => 3 + 4 * Complex.I
    | 2, 2 => -3 - 4 * Complex.I

/-- Definitional expansion of `shiftedGershgorinWitnessMatrix`. -/
theorem shiftedGershgorinWitnessMatrix_def :
    shiftedGershgorinWitnessMatrix =
      Matrix.of fun (i j : Fin 3) ↦
        match i, j with
        | 0, 0 => 4 * Complex.I
        | 0, 1 => -2 * Complex.I
        | 0, 2 => -3 * Complex.I
        | 1, 0 => -3
        | 1, 1 => 4
        | 1, 2 => -2
        | 2, 0 => 3 + 4 * Complex.I
        | 2, 1 => 3 + 4 * Complex.I
        | 2, 2 => -3 - 4 * Complex.I := by rfl

/-- Row shift vector `c = (-2i, -2, 3 + 4i)` accompanying `shiftedGershgorinWitnessMatrix`. -/
def shiftedGershgorinWitnessShift : Fin 3 → ℂ
  | 0 => -2 * Complex.I
  | 1 => -2
  | 2 => 3 + 4 * Complex.I

/-- Definitional expansion of `shiftedGershgorinWitnessShift`. -/
theorem shiftedGershgorinWitnessShift_def (i : Fin 3) :
    shiftedGershgorinWitnessShift i =
      match i with
      | 0 => -2 * Complex.I
      | 1 => -2
      | 2 => 3 + 4 * Complex.I := by
  fin_cases i <;> rfl

/-- Intended-domain non-vacuity check: `shiftedGershgorinWitnessMatrix` has non-real entries,
contains `0` in all three classical Gershgorin disks, satisfies strict shifted row diagonal
dominance for `shiftedGershgorinWitnessShift`, and hence has rank at least `2` by
`rank_ge_sub_one_of_shifted_diag_dom`. -/
theorem zero_mem_gershgorinRowDisk_and_two_le_rank_shiftedGershgorinWitness :
    (shiftedGershgorinWitnessMatrix 2 0).im ≠ 0 ∧
      (∀ i : Fin 3, (0 : ℂ) ∈ shiftedGershgorinWitnessMatrix.gershgorinRowDisk i) ∧
      (∀ i : Fin 3,
        ∑ j ∈ Finset.univ.erase i,
          ‖shiftedGershgorinWitnessMatrix i j - shiftedGershgorinWitnessShift i‖ <
          ‖shiftedGershgorinWitnessMatrix i i - shiftedGershgorinWitnessShift i‖) ∧
      2 ≤ shiftedGershgorinWitnessMatrix.rank := by
  have h34 : ‖(3 : ℂ) + 4 * Complex.I‖ = 5 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((3 : ℂ) + 4 * Complex.I).re = 3 := by norm_num
    have him : ((3 : ℂ) + 4 * Complex.I).im = 4 := by norm_num
    rw [hre, him, show (3 ^ 2 + 4 ^ 2 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h43 : ‖4 * Complex.I + 3‖ = 5 := by rwa [add_comm]
  have h68 : ‖(-3 - 4 * Complex.I) - (3 + 4 * Complex.I)‖ = 10 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((-3 - 4 * Complex.I) - (3 + 4 * Complex.I)).re = -6 := by norm_num
    have him : ((-3 - 4 * Complex.I) - (3 + 4 * Complex.I)).im = -8 := by norm_num
    rw [hre, him, show ((-6) ^ 2 + (-8) ^ 2 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hi0 : ‖-(3 * Complex.I) + 2 * Complex.I‖ = 1 := by
    rw [show -(3 * Complex.I) + 2 * Complex.I = -Complex.I by ring, norm_neg, Complex.norm_I]
  have hi0' : ‖4 * Complex.I + 2 * Complex.I‖ = 6 := by
    rw [show 4 * Complex.I + 2 * Complex.I = 6 * Complex.I by ring, norm_mul, Complex.norm_I]
    norm_num
  have hshift : ∀ i : Fin 3,
      ∑ j ∈ Finset.univ.erase i,
        ‖shiftedGershgorinWitnessMatrix i j - shiftedGershgorinWitnessShift i‖ <
        ‖shiftedGershgorinWitnessMatrix i i - shiftedGershgorinWitnessShift i‖ := by
    intro i
    fin_cases i <;>
      norm_num [shiftedGershgorinWitnessMatrix_def, shiftedGershgorinWitnessShift_def,
        Fin.sum_univ_three, hi0, hi0', h68]
  refine ⟨?_, ?_, hshift, ?_⟩
  · simp [shiftedGershgorinWitnessMatrix_def]
  · intro i
    rw [mem_gershgorinRowDisk_iff, offDiagRowSum_def]
    fin_cases i <;>
      norm_num [shiftedGershgorinWitnessMatrix_def, Fin.sum_univ_three,
        norm_mul, Complex.norm_I, h34, h43]
  · exact rank_ge_sub_one_of_shifted_diag_dom shiftedGershgorinWitnessMatrix
      ⟨shiftedGershgorinWitnessShift, hshift⟩

end Witnesses

end Papers.arxiv_2109_09000
