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
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2109_09000.RowMedian

import Papers.arxiv_2109_09000.ShiftedGershgorin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Reduced Gershgorin Disks and Real-Case Shift Bounds for Multiple Eigenvalues

This module formalizes the real-matrix eigenvalue localization theorems, the all-ones boundary
sharpness calculation, the repaired off-diagonal median shifted-disk corollary, and the
standing-assumption-compliant counterexamples for Sections 1 and 3 of Imre Bárány and József
Solymosi, *Smaller Gershgorin disks for multiple eigenvalues for complex matrices*
(`arXiv:2109.09000`, `Gersh2022Oct.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09000`:

- **Zero-augmented reduced Gershgorin disk bounds**:
  - `le_rank_sub_smul_one_add_one_of_notMem_reducedGershgorinDisk`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_reducedGershgorinDisk`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_reducedGershgorinDisk_real`.
  - `mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace_complex`,
    `mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace`,
    `ofReal_mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace`.
- **All-ones matrix $J_n$ boundary sharpness**:
  - `allOnesMatrix`, `allOnesMatrix_def`, `allOnesMatrix_apply`.
  - `rowZeroMedian_allOnesMatrix`, `reducedGershgorinRadius_allOnesMatrix`,
    `rank_allOnesMatrix`, `rank_eigenspace_zero_allOnesMatrix`,
    `dist_zero_center_eq_reducedGershgorinRadius_allOnesMatrix`.
- **Repaired off-diagonal median shifted-disk bounds**:
  - `le_rank_sub_smul_one_add_one_of_notMem_offDiagShiftedDisk`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_offDiagShiftedDisk`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_offDiagShiftedDisk_real`.
  - `mem_iUnion_offDiagShiftedDisk_of_two_le_rank_eigenspace_complex`,
    `mem_iUnion_offDiagShiftedDisk_of_two_le_rank_eigenspace`.
  - `le_rank_sub_smul_one_add_one_of_notMem_offDiagEndpointDiskInter`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_offDiagEndpointDiskInter`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_offDiagEndpointDiskInter_real`,
    `mem_iUnion_offDiagEndpointDiskInter_of_two_le_rank_eigenspace_complex`,
    `mem_iUnion_offDiagEndpointDiskInter_of_two_le_rank_eigenspace`.
- **Counterexamples for unshifted centers and algebraic multiplicity**:
  - `counterexample_cor_bs_unshifted_center`.
  - `realAlgMultCounterexample`, `realAlgMultCounterexample_def`,
    `counterexample_cor_bs_algebraic_multiplicity`.

## Source correspondence

- `Gersh2022Oct.tex` (`arXiv:2109.09000`), Section 1:
  - Reduced Gershgorin disk inclusion `\label{th:BS}` (lines 166–168):
    `le_rank_sub_smul_one_add_one_of_notMem_reducedGershgorinDisk`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_reducedGershgorinDisk`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_reducedGershgorinDisk_real`,
    `mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace_complex`,
    `mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace`,
    `ofReal_mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace`.
  - All-ones matrix $J_n$ sharpness remark (line 193):
    `allOnesMatrix`, `rowZeroMedian_allOnesMatrix`, `reducedGershgorinRadius_allOnesMatrix`,
    `rank_allOnesMatrix`, `rank_eigenspace_zero_allOnesMatrix`,
    `dist_zero_center_eq_reducedGershgorinRadius_allOnesMatrix`.
  - Off-diagonal median corollary `\label{cor:BS}` and Section 3 (`\label{sec:real}`) synthesis
    (lines 198–202, 239–260):
    `le_rank_sub_smul_one_add_one_of_notMem_offDiagShiftedDisk`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_offDiagShiftedDisk`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_offDiagShiftedDisk_real`,
    `mem_iUnion_offDiagShiftedDisk_of_two_le_rank_eigenspace_complex`,
    `mem_iUnion_offDiagShiftedDisk_of_two_le_rank_eigenspace`,
    `le_rank_sub_smul_one_add_one_of_notMem_offDiagEndpointDiskInter`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_offDiagEndpointDiskInter`,
    `rank_sub_smul_one_ge_sub_one_of_notMem_offDiagEndpointDiskInter_real`,
    `mem_iUnion_offDiagEndpointDiskInter_of_two_le_rank_eigenspace_complex`,
    `mem_iUnion_offDiagEndpointDiskInter_of_two_le_rank_eigenspace`.

## Formalization Notes

In `Gersh2022Oct.tex` (`arXiv:2109.09000`), Corollary 1.3 (`\label{cor:BS}`, lines 198–200) and
the following
sentence (line 202) write the disk centers as $D(a_{i,i}, r_i^*)$ rather than the shifted centers
$D(a_{i,i} - t_i^*, r_i^*)$ given by substituting $c_i = t_i^*$ into `\label{th:complex}`, and
interpret the eigenvalue hypothesis in terms of algebraic rather than geometric multiplicity:
1. For the $4 \times 4$ all-ones matrix $J_4$ (`allOnesMatrix 4`, $n = 4$ even), every row has
   unique off-diagonal median $t_i^* = 1$ and $r_i^* = 0$, so $0 \notin \bigcup_i D(1, 0)$, yet
   $\mathrm{rank}(J_4 - 0 I) = 1 < 3$ and $0$ has both geometric and algebraic multiplicity $3$
   (`counterexample_cor_bs_unshifted_center`).
2. Even with shifted centers $D(a_{i,i} - t_i^*, r_i^*)$, the real $4 \times 4$ matrix
   `realAlgMultCounterexample` has eigenvalue $0$ of algebraic multiplicity $2$ (and geometric
   multiplicity $1$) lying outside both $\bigcup_i D(a_{i,i} - t_i^*, r_i^*)$ and
   $\bigcup_i D(a_{i,i}, r_i^*)$ (`counterexample_cor_bs_algebraic_multiplicity`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2109_09000

open Matrix

/-! ### Real-to-Complex Rank and Eigenspace Transfer Helpers -/

section RealComplexHelpers

private lemma complex_norm_sub_ofReal (a b : ℝ) : ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma map_ofReal_sub_smul_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    (A - μ • 1).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) - (μ : ℂ) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]

private lemma rank_eigenspace_map_ofReal_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Module.rank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) (μ : ℂ)) =
      Module.rank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ) := by
  have hkerℂ : Module.End.eigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) (μ : ℂ) =
      LinearMap.ker (Matrix.toLin' ((A - μ • 1).map (algebraMap ℝ ℂ))) := by
    rw [map_ofReal_sub_smul_one, Module.End.eigenspace_def, map_sub, map_smul, Matrix.toLin'_one]
    rfl
  have hkerℝ : Module.End.eigenspace (Matrix.toLin' A) μ =
      LinearMap.ker (Matrix.toLin' (A - μ • 1)) := by
    rw [Module.End.eigenspace_def, map_sub, map_smul, Matrix.toLin'_one]
    rfl
  let bℂ := Pi.basisFun ℂ (Fin n)
  let bℝ := Pi.basisFun ℝ (Fin n)
  have h1 :=
    LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' ((A - μ • 1).map (algebraMap ℝ ℂ)))
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (A - μ • 1))
  rw [Module.finrank_fintype_fun_eq_card ℂ, Fintype.card_fin] at h1
  rw [Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin] at h2
  have hr1 :
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' ((A - μ • 1).map (algebraMap ℝ ℂ)))) =
        ((A - μ • 1).map (algebraMap ℝ ℂ)).rank := by
    rw [← Matrix.toLin_eq_toLin', ← Matrix.rank_eq_finrank_range_toLin _ bℂ bℂ]
  have hr2 :
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' (A - μ • 1))) = (A - μ • 1).rank := by
    rw [← Matrix.toLin_eq_toLin', ← Matrix.rank_eq_finrank_range_toLin _ bℝ bℝ]
  rw [hr1, Matrix.rank_map] at h1
  rw [hr2] at h2
  have hfin :
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ((A - μ • 1).map (algebraMap ℝ ℂ)))) =
        Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (A - μ • 1))) := by
    omega
  rw [hkerℂ, hkerℝ, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank, hfin]

private lemma not_two_le_rank_eigenspace_of_le_rank_sub_smul_one_add_one {n : ℕ} {𝕜 : Type*}
    [Field 𝕜] {M : Matrix (Fin n) (Fin n) 𝕜} {μ : 𝕜}
    (hrank : n ≤ (M - μ • 1).rank + 1)
    (hmult : (2 : Cardinal) ≤ Module.rank 𝕜 (Module.End.eigenspace (Matrix.toLin' M) μ)) :
    False := by
  let f : Module.End 𝕜 (Fin n → 𝕜) := Matrix.toLin' (M - μ • 1)
  have hf_eq : f = Matrix.toLin' M - μ • 1 := by
    rw [show f = Matrix.toLin' (M - μ • 1) from rfl, map_sub, map_smul, Matrix.toLin'_one]
    rfl
  have hker : Module.End.eigenspace (Matrix.toLin' M) μ = LinearMap.ker f := by
    rw [Module.End.eigenspace_def, hf_eq]
  have hrng_rank : ((M - μ • 1).rank : Cardinal) = Module.rank 𝕜 (LinearMap.range f) := by
    let b := Pi.basisFun 𝕜 (Fin n)
    rw [(M - μ • 1).rank_eq_finrank_range_toLin b b, Matrix.toLin_eq_toLin',
      Module.finrank_eq_rank]
  have hrn : ((M - μ • 1).rank : Cardinal) +
      Module.rank 𝕜 (Module.End.eigenspace (Matrix.toLin' M) μ) = (n : Cardinal) := by
    rw [hrng_rank, hker, LinearMap.rank_range_add_rank_ker f, rank_fun', Fintype.card_fin]
  have hle_card : (((M - μ • 1).rank + 2 : ℕ) : Cardinal) ≤ (n : Cardinal) := by
    rw [Nat.cast_add, Nat.cast_ofNat, ← hrn]
    exact add_le_add_right hmult _
  have hle_nat : (M - μ • 1).rank + 2 ≤ n := Nat.cast_le.mp hle_card
  omega

private lemma ofReal_mem_closedBall_iff (c r x : ℝ) :
    (x : ℂ) ∈ Metric.closedBall (c : ℂ) r ↔ x ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, Real.dist_eq,
    complex_norm_sub_ofReal]

end RealComplexHelpers

/-! ### Reduced Gershgorin Disks for Real Matrices -/

section ReducedGershgorinDisk

variable {n : ℕ}

/-- For any real `n × n` matrix `A` and complex scalar `μ : ℂ`, if `μ` lies outside the union of
the zero-augmented reduced Gershgorin disks `Metric.closedBall (A i i : ℂ)
(reducedGershgorinRadius A i)`, then `n ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank + 1`. -/
theorem le_rank_sub_smul_one_add_one_of_notMem_reducedGershgorinDisk
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ)
    (hμ : μ ∉ ⋃ i : Fin n, Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i)) :
    n ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank + 1 := by
  refine le_rank_sub_smul_one_add_one_of_shifted_diag_dom (A.map (algebraMap ℝ ℂ)) μ
    ⟨fun i ↦ (rowZeroMedian A i : ℂ), fun i ↦ ?_⟩
  have hi : μ ∉ Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i) :=
    fun h ↦ hμ (Set.mem_iUnion.mpr ⟨i, h⟩)
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hi
  have hsum : (∑ j ∈ Finset.univ.erase i,
      ‖(A.map (algebraMap ℝ ℂ)) i j - (rowZeroMedian A i : ℂ)‖) =
      ∑ j ∈ Finset.univ.erase i, |A i j - rowZeroMedian A i| := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using complex_norm_sub_ofReal (A i j) (rowZeroMedian A i)
  have htri : ‖(A i i : ℂ) - μ‖ ≤
      ‖(A i i : ℂ) - (rowZeroMedian A i : ℂ) - μ‖ + |rowZeroMedian A i| := by
    have hsplit : (A i i : ℂ) - μ =
        ((A i i : ℂ) - (rowZeroMedian A i : ℂ) - μ) + (rowZeroMedian A i : ℂ) := by ring
    calc
      ‖(A i i : ℂ) - μ‖
        = ‖((A i i : ℂ) - (rowZeroMedian A i : ℂ) - μ) + (rowZeroMedian A i : ℂ)‖ := by
          rw [hsplit]
      _ ≤ ‖(A i i : ℂ) - (rowZeroMedian A i : ℂ) - μ‖ + ‖(rowZeroMedian A i : ℂ)‖ :=
          norm_add_le _ _
      _ = ‖(A i i : ℂ) - (rowZeroMedian A i : ℂ) - μ‖ + |rowZeroMedian A i| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hsum]
  simp only [Matrix.map_apply, Complex.coe_algebraMap]
  rw [reducedGershgorinRadius_def] at hi
  linarith

/-- For any real `n × n` matrix `A` and complex scalar `μ : ℂ`, if `μ` lies outside
`⋃ i, Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i)`, then
`n - 1 ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank`. -/
theorem rank_sub_smul_one_ge_sub_one_of_notMem_reducedGershgorinDisk
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ)
    (hμ : μ ∉ ⋃ i : Fin n, Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i)) :
    n - 1 ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank := by
  have h := le_rank_sub_smul_one_add_one_of_notMem_reducedGershgorinDisk A μ hμ
  omega

/-- Pure-real rank bound for zero-augmented reduced Gershgorin intervals: if `μ : ℝ` lies outside
`⋃ i, Metric.closedBall (A i i) (reducedGershgorinRadius A i)`, then `n - 1 ≤ (A - μ • 1).rank`. -/
theorem rank_sub_smul_one_ge_sub_one_of_notMem_reducedGershgorinDisk_real
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (hμ : μ ∉ ⋃ i : Fin n, Metric.closedBall (A i i) (reducedGershgorinRadius A i)) :
    n - 1 ≤ (A - μ • 1).rank := by
  have hμℂ : (μ : ℂ) ∉
      ⋃ i : Fin n, Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i) := by
    simpa only [Set.mem_iUnion, ofReal_mem_closedBall_iff] using hμ
  have h := rank_sub_smul_one_ge_sub_one_of_notMem_reducedGershgorinDisk A (μ : ℂ) hμℂ
  rwa [← map_ofReal_sub_smul_one, Matrix.rank_map _ (algebraMap ℝ ℂ)] at h

/-- Complex-eigenvalue form of the zero-augmented reduced Gershgorin disk theorem: for a real
`n × n` matrix `A`, every complex scalar `μ : ℂ` whose eigenspace for `A.map (algebraMap ℝ ℂ)` has
complex dimension at least `2` lies in
`⋃ i, Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i)`. -/
theorem mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace_complex
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ)
    (hmult : (2 : Cardinal) ≤
      Module.rank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ)) :
    μ ∈ ⋃ i : Fin n, Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i) := by
  by_contra hnot
  exact not_two_le_rank_eigenspace_of_le_rank_sub_smul_one_add_one
    (le_rank_sub_smul_one_add_one_of_notMem_reducedGershgorinDisk A μ hnot) hmult

/-- **Reduced Gershgorin disk theorem for multiple real eigenvalues**: if `μ : ℝ` is an eigenvalue
of a real `n × n` matrix `A` with geometric multiplicity at least `2` (`2 ≤ Module.rank ℝ ...`),
then `μ` belongs to `⋃ i, Metric.closedBall (A i i) (reducedGershgorinRadius A i)`. -/
theorem mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (hmult : (2 : Cardinal) ≤ Module.rank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ)) :
    μ ∈ ⋃ i : Fin n, Metric.closedBall (A i i) (reducedGershgorinRadius A i) := by
  have hmultℂ : (2 : Cardinal) ≤
      Module.rank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) (μ : ℂ)) := by
    rwa [rank_eigenspace_map_ofReal_eq]
  have hmem := mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace_complex A (μ : ℂ) hmultℂ
  simpa only [Set.mem_iUnion, ofReal_mem_closedBall_iff] using hmem

/-- Complex-plane disk formulation of `mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace`:
for `A : Matrix (Fin n) (Fin n) ℝ` and `μ : ℝ` with `(2 : Cardinal) ≤ Module.rank ℝ ...`, `(μ : ℂ)`
belongs to `⋃ i, Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i)`. -/
theorem ofReal_mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace
    (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (hmult : (2 : Cardinal) ≤ Module.rank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ)) :
    (μ : ℂ) ∈ ⋃ i : Fin n, Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i) := by
  refine mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace_complex A (μ : ℂ) ?_
  rwa [rank_eigenspace_map_ofReal_eq]

end ReducedGershgorinDisk

/-! ### All-Ones Matrix $J_n$ Boundary Sharpness -/

section AllOnesMatrix

/-- The `n × n` real all-ones matrix $J_n$ whose every entry is `1`. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnesMatrix`. -/
theorem allOnesMatrix_def (n : ℕ) :
    allOnesMatrix n = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

/-- Every entry of `allOnesMatrix n` equals `1`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (n : ℕ) (i j : Fin n) :
    allOnesMatrix n i j = 1 := by rfl

/-- For `3 ≤ n`, the zero-augmented row median `t_i` of every row of `allOnesMatrix n` equals `1`.
-/
theorem rowZeroMedian_allOnesMatrix {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    rowZeroMedian (allOnesMatrix n) i = 1 := by
  let x := zeroAugRow (allOnesMatrix n) i
  have hsum : ∑ j : Fin n, x j = (n : ℝ) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
    have herase : ∑ j ∈ Finset.univ.erase i, x j = (n : ℝ) - 1 := by
      have hcongr : ∑ j ∈ Finset.univ.erase i, x j = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [x, zeroAugRow_of_ne _ (Finset.mem_erase.mp hj).1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
    have hself : x i = 0 := zeroAugRow_self _ i
    rw [hself, zero_add, herase]
  let b := x ∘ Tuple.sort x
  have hb_le : ∀ j : Fin n, b j ≤ 1 := by
    intro j
    dsimp [b, x]
    by_cases h : Tuple.sort x j = i
    · rw [h, zeroAugRow_self]
      norm_num
    · rw [zeroAugRow_of_ne _ h, allOnesMatrix_apply]
  apply le_antisymm
  · rw [rowZeroMedian_def, lowerMedian_def, TauCeti.orderStatistic_def]
    exact hb_le ⟨(n - 1) / 2, by omega⟩
  · by_contra! hlt
    have h0_or_1 : ∀ j : Fin n, x j = 0 ∨ x j = 1 := by
      intro j
      by_cases hj : j = i
      · subst hj; left; exact zeroAugRow_self _ j
      · right; simp [x, zeroAugRow_of_ne _ hj]
    let k₀ : Fin n := ⟨0, by omega⟩
    let k₁ : Fin n := ⟨(n - 1) / 2, by omega⟩
    have hk₀₁ : k₀ ≠ k₁ := by
      intro heq
      have hv := congr_arg Fin.val heq
      dsimp [k₀, k₁] at hv
      omega
    have hb_k₁ : b k₁ = 0 := by
      have hlt' : b k₁ < 1 := by
        rwa [rowZeroMedian_def, lowerMedian_def, TauCeti.orderStatistic_def] at hlt
      rcases h0_or_1 (Tuple.sort x k₁) with h0 | h1
      · exact h0
      · exfalso; dsimp [b] at hlt'; linarith
    have hb_k₀ : b k₀ = 0 := by
      have hle : b k₀ ≤ b k₁ := Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega))
      rw [hb_k₁] at hle
      rcases h0_or_1 (Tuple.sort x k₀) with h0 | h1
      · exact h0
      · exfalso; dsimp [b] at hle; linarith
    have hsum_b : ∑ j : Fin n, b j = ∑ j : Fin n, x j :=
      Equiv.sum_comp (Tuple.sort x) x
    have hpair_sub : ({k₀, k₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsplit := (Finset.sum_sdiff (s₁ := ({k₀, k₁} : Finset (Fin n)))
      (s₂ := Finset.univ) hpair_sub (f := b)).symm
    rw [Finset.sum_pair hk₀₁, hb_k₀, hb_k₁, add_zero, add_zero] at hsplit
    have hsdiff_le : ∑ j ∈ Finset.univ \ {k₀, k₁}, b j ≤
        ∑ _j ∈ Finset.univ \ ({k₀, k₁} : Finset (Fin n)), (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ hb_le j
    have hcard : (Finset.univ \ ({k₀, k₁} : Finset (Fin n))).card = n - 2 := by
      rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_fin, Finset.card_pair hk₀₁]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)] at hsdiff_le
    push_cast at hsdiff_le
    linarith

/-- For `3 ≤ n`, every zero-augmented reduced Gershgorin radius `r_i` of `allOnesMatrix n` equals
`1`. -/
theorem reducedGershgorinRadius_allOnesMatrix {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    reducedGershgorinRadius (allOnesMatrix n) i = 1 := by
  rw [reducedGershgorinRadius_def, rowZeroMedian_allOnesMatrix hn i]
  simp

/-- For `3 ≤ n`, `allOnesMatrix n` has rank `1`. -/
theorem rank_allOnesMatrix {n : ℕ} (hn : 3 ≤ n) :
    (allOnesMatrix n).rank = 1 := by
  have heq : allOnesMatrix n = Matrix.vecMulVec (1 : Fin n → ℝ) (1 : Fin n → ℝ) := by
    ext i j
    simp [vecMulVec_apply]
  apply le_antisymm
  · rw [heq]
    exact Matrix.rank_vecMulVec_le _ _
  · let b := Pi.basisFun ℝ (Fin n)
    rw [(allOnesMatrix n).rank_eq_finrank_range_toLin b b, Matrix.toLin_eq_toLin']
    have hne : LinearMap.range (Matrix.toLin' (allOnesMatrix n)) ≠ ⊥ := by
      intro hbot
      let i₀ : Fin n := ⟨0, by omega⟩
      have hmem : Matrix.toLin' (allOnesMatrix n) (Pi.single i₀ 1) ∈
          LinearMap.range (Matrix.toLin' (allOnesMatrix n)) := ⟨Pi.single i₀ 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hi₀ := congr_fun hmem i₀
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at hi₀
    exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      hne ((Submodule.finrank_eq_zero).mp h0)

/-- For `3 ≤ n`, the zero eigenspace of `allOnesMatrix n` has dimension `((n - 1 : ℕ) : Cardinal)`
over `ℝ`. -/
theorem rank_eigenspace_zero_allOnesMatrix {n : ℕ} (hn : 3 ≤ n) :
    Module.rank ℝ (Module.End.eigenspace (Matrix.toLin' (allOnesMatrix n)) 0) =
      ((n - 1 : ℕ) : Cardinal) := by
  have hker : Module.End.eigenspace (Matrix.toLin' (allOnesMatrix n)) 0 =
      LinearMap.ker (Matrix.toLin' (allOnesMatrix n)) := by
    rw [Module.End.eigenspace_def, zero_smul, sub_zero]
  let b := Pi.basisFun ℝ (Fin n)
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (allOnesMatrix n))
  rw [Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin] at hrn
  have hrng : Module.finrank ℝ (LinearMap.range (Matrix.toLin' (allOnesMatrix n))) = 1 := by
    have h := (allOnesMatrix n).rank_eq_finrank_range_toLin b b
    rw [Matrix.toLin_eq_toLin', rank_allOnesMatrix hn] at h
    exact h.symm
  have hfk : Module.finrank ℝ ↥(LinearMap.ker (Matrix.toLin' (allOnesMatrix n))) = n - 1 := by
    omega
  rw [hker, ← Module.finrank_eq_rank, hfk]

/-- Boundary sharpness on `allOnesMatrix n` (`3 ≤ n`): the distance from the multiple eigenvalue `0`
to every diagonal center `(allOnesMatrix n) i i = 1` equals the reduced radius
`reducedGershgorinRadius (allOnesMatrix n) i = 1`, placing `0` on the boundary of every disk
`D(1, 1)`. -/
theorem dist_zero_center_eq_reducedGershgorinRadius_allOnesMatrix {n : ℕ} (hn : 3 ≤ n)
    (i : Fin n) :
    |(allOnesMatrix n) i i - 0| = reducedGershgorinRadius (allOnesMatrix n) i := by
  rw [reducedGershgorinRadius_allOnesMatrix hn i, allOnesMatrix_apply, sub_zero, abs_one]

end AllOnesMatrix

/-! ### Repaired Off-Diagonal Median Shifted-Disk Corollary -/

section OffDiagShiftedDisk

variable {n : ℕ}

/-- For a real `n × n` matrix `A` (`2 ≤ n`) and complex scalar `μ : ℂ`, if `μ` lies outside the
union of the off-diagonal-median shifted disks
`Metric.closedBall ((A i i - offDiagLowerMedian A hn i : ℝ) : ℂ) (offDiagReducedRadius A hn i)`,
then `n ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank + 1`. -/
theorem le_rank_sub_smul_one_add_one_of_notMem_offDiagShiftedDisk
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (μ : ℂ)
    (hμ : μ ∉ ⋃ i : Fin n,
      Metric.closedBall ((A i i - offDiagLowerMedian A hn i : ℝ) : ℂ)
        (offDiagReducedRadius A hn i)) :
    n ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank + 1 := by
  refine le_rank_sub_smul_one_add_one_of_shifted_diag_dom (A.map (algebraMap ℝ ℂ)) μ
    ⟨fun i ↦ (offDiagLowerMedian A hn i : ℂ), fun i ↦ ?_⟩
  have hi : μ ∉ Metric.closedBall ((A i i - offDiagLowerMedian A hn i : ℝ) : ℂ)
      (offDiagReducedRadius A hn i) :=
    fun h ↦ hμ (Set.mem_iUnion.mpr ⟨i, h⟩)
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hi
  have hsum : (∑ j ∈ Finset.univ.erase i,
      ‖(A.map (algebraMap ℝ ℂ)) i j - (offDiagLowerMedian A hn i : ℂ)‖) =
      offDiagReducedRadius A hn i := by
    rw [offDiagReducedRadius_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using complex_norm_sub_ofReal (A i j) (offDiagLowerMedian A hn i)
  rw [hsum]
  simpa [Matrix.map_apply] using hi

/-- For a real `n × n` matrix `A` (`2 ≤ n`) and complex scalar `μ : ℂ`, if `μ` lies outside
`⋃ i, Metric.closedBall ((A i i - offDiagLowerMedian A hn i : ℝ) : ℂ)
(offDiagReducedRadius A hn i)`, then `n - 1 ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank`. -/
theorem rank_sub_smul_one_ge_sub_one_of_notMem_offDiagShiftedDisk
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (μ : ℂ)
    (hμ : μ ∉ ⋃ i : Fin n,
      Metric.closedBall ((A i i - offDiagLowerMedian A hn i : ℝ) : ℂ)
        (offDiagReducedRadius A hn i)) :
    n - 1 ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank := by
  have h := le_rank_sub_smul_one_add_one_of_notMem_offDiagShiftedDisk A hn μ hμ
  omega

/-- Pure-real rank bound for off-diagonal-median shifted disks: for `A : Matrix (Fin n) (Fin n) ℝ`
(`2 ≤ n`) and `μ : ℝ`, if `μ` lies outside
`⋃ i, Metric.closedBall (A i i - offDiagLowerMedian A hn i) (offDiagReducedRadius A hn i)`, then
`n - 1 ≤ (A - μ • 1).rank`. -/
theorem rank_sub_smul_one_ge_sub_one_of_notMem_offDiagShiftedDisk_real
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (μ : ℝ)
    (hμ : μ ∉ ⋃ i : Fin n,
      Metric.closedBall (A i i - offDiagLowerMedian A hn i) (offDiagReducedRadius A hn i)) :
    n - 1 ≤ (A - μ • 1).rank := by
  have hμℂ : (μ : ℂ) ∉ ⋃ i : Fin n,
      Metric.closedBall ((A i i - offDiagLowerMedian A hn i : ℝ) : ℂ)
        (offDiagReducedRadius A hn i) := by
    simpa only [Set.mem_iUnion, ofReal_mem_closedBall_iff] using hμ
  have h := rank_sub_smul_one_ge_sub_one_of_notMem_offDiagShiftedDisk A hn (μ : ℂ) hμℂ
  rwa [← map_ofReal_sub_smul_one, Matrix.rank_map _ (algebraMap ℝ ℂ)] at h

/-- Complex-eigenvalue contrapositive for off-diagonal-median shifted disks: if `2 ≤ n` and `μ : ℂ`
has geometric multiplicity at least `2` for `A.map (algebraMap ℝ ℂ)`, then `μ` belongs to
`⋃ i, Metric.closedBall ((A i i - offDiagLowerMedian A hn i : ℝ) : ℂ)
(offDiagReducedRadius A hn i)`. -/
theorem mem_iUnion_offDiagShiftedDisk_of_two_le_rank_eigenspace_complex
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (μ : ℂ)
    (hmult : (2 : Cardinal) ≤
      Module.rank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ)) :
    μ ∈ ⋃ i : Fin n,
      Metric.closedBall ((A i i - offDiagLowerMedian A hn i : ℝ) : ℂ)
        (offDiagReducedRadius A hn i) := by
  by_contra hnot
  exact not_two_le_rank_eigenspace_of_le_rank_sub_smul_one_add_one
    (le_rank_sub_smul_one_add_one_of_notMem_offDiagShiftedDisk A hn μ hnot) hmult

/-- Real-eigenvalue contrapositive for off-diagonal-median shifted disks: if `2 ≤ n` and `μ : ℝ`
has geometric multiplicity at least `2` for `Matrix.toLin' A`, then `μ` belongs to
`⋃ i, Metric.closedBall (A i i - offDiagLowerMedian A hn i) (offDiagReducedRadius A hn i)`. -/
theorem mem_iUnion_offDiagShiftedDisk_of_two_le_rank_eigenspace
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (μ : ℝ)
    (hmult : (2 : Cardinal) ≤ Module.rank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ)) :
    μ ∈ ⋃ i : Fin n,
      Metric.closedBall (A i i - offDiagLowerMedian A hn i) (offDiagReducedRadius A hn i) := by
  have hmultℂ : (2 : Cardinal) ≤
      Module.rank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) (μ : ℂ)) := by
    rwa [rank_eigenspace_map_ofReal_eq]
  have hmem :=
    mem_iUnion_offDiagShiftedDisk_of_two_le_rank_eigenspace_complex A hn (μ : ℂ) hmultℂ
  simpa only [Set.mem_iUnion, ofReal_mem_closedBall_iff] using hmem

/-- Sharp odd-dimension rank lower bound via off-diagonal median-interval endpoints: if `3 ≤ n`,
`Odd n`, and `μ : ℂ` lies outside the union of the rowwise intersections
`Metric.closedBall (A i i - t_i^-, r_i^*) ∩ Metric.closedBall (A i i - t_i^+, r_i^*)`, then
`n ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank + 1`. -/
theorem le_rank_sub_smul_one_add_one_of_notMem_offDiagEndpointDiskInter
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 3 ≤ n) (hodd : Odd n) (μ : ℂ)
    (hμ : μ ∉ ⋃ i : Fin n,
      (Metric.closedBall ((A i i - offDiagLowerMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i) ∩
        Metric.closedBall ((A i i - offDiagUpperMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i))) :
    n ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank + 1 := by
  classical
  have hex : ∀ i : Fin n, ∃ c : ℝ,
      ∑ j ∈ Finset.univ.erase i, |A i j - c| < ‖(A i i : ℂ) - c - μ‖ := by
    intro i
    rw [exists_real_shifted_diag_dom_iff_of_odd A hn hodd i μ]
    have hi : μ ∉
        Metric.closedBall ((A i i - offDiagLowerMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i) ∩
        Metric.closedBall ((A i i - offDiagUpperMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i) :=
      fun h ↦ hμ (Set.mem_iUnion.mpr ⟨i, h⟩)
    rw [Set.mem_inter_iff, not_and_or] at hi
    rcases hi with hlow | hupp
    · left
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hlow
      simpa using hlow
    · right
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hupp
      simpa using hupp
  choose c hc using hex
  refine le_rank_sub_smul_one_add_one_of_shifted_diag_dom (A.map (algebraMap ℝ ℂ)) μ
    ⟨fun i ↦ (c i : ℂ), fun i ↦ ?_⟩
  have hsum : (∑ j ∈ Finset.univ.erase i, ‖(A.map (algebraMap ℝ ℂ)) i j - (c i : ℂ)‖) =
      ∑ j ∈ Finset.univ.erase i, |A i j - c i| := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using complex_norm_sub_ofReal (A i j) (c i)
  rw [hsum]
  simpa [Matrix.map_apply] using hc i

/-- Sharp odd-dimension rank bound: if `3 ≤ n`, `Odd n`, and `μ : ℂ` lies outside the union of the
rowwise intersections of the lower and upper off-diagonal median shifted disks, then
`n - 1 ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank`. -/
theorem rank_sub_smul_one_ge_sub_one_of_notMem_offDiagEndpointDiskInter
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 3 ≤ n) (hodd : Odd n) (μ : ℂ)
    (hμ : μ ∉ ⋃ i : Fin n,
      (Metric.closedBall ((A i i - offDiagLowerMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i) ∩
        Metric.closedBall ((A i i - offDiagUpperMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i))) :
    n - 1 ≤ (A.map (algebraMap ℝ ℂ) - μ • 1).rank := by
  have h := le_rank_sub_smul_one_add_one_of_notMem_offDiagEndpointDiskInter A hn hodd μ hμ
  omega

/-- Pure-real odd-dimension rank bound via off-diagonal median-interval endpoints. -/
theorem rank_sub_smul_one_ge_sub_one_of_notMem_offDiagEndpointDiskInter_real
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 3 ≤ n) (hodd : Odd n) (μ : ℝ)
    (hμ : μ ∉ ⋃ i : Fin n,
      (Metric.closedBall (A i i - offDiagLowerMedian A (by omega) i)
          (offDiagReducedRadius A (by omega) i) ∩
        Metric.closedBall (A i i - offDiagUpperMedian A (by omega) i)
          (offDiagReducedRadius A (by omega) i))) :
    n - 1 ≤ (A - μ • 1).rank := by
  have hμℂ : (μ : ℂ) ∉ ⋃ i : Fin n,
      (Metric.closedBall ((A i i - offDiagLowerMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i) ∩
        Metric.closedBall ((A i i - offDiagUpperMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i)) := by
    simpa only [Set.mem_iUnion, Set.mem_inter_iff, ofReal_mem_closedBall_iff] using hμ
  have h :=
    rank_sub_smul_one_ge_sub_one_of_notMem_offDiagEndpointDiskInter A hn hodd (μ : ℂ) hμℂ
  rwa [← map_ofReal_sub_smul_one, Matrix.rank_map _ (algebraMap ℝ ℂ)] at h

/-- Complex-eigenvalue contrapositive for odd dimension `3 ≤ n`: if `μ : ℂ` has geometric
multiplicity at least `2` for `A.map (algebraMap ℝ ℂ)`, then `μ` belongs to both endpoint shifted
disks for some row `i : Fin n`. -/
theorem mem_iUnion_offDiagEndpointDiskInter_of_two_le_rank_eigenspace_complex
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 3 ≤ n) (hodd : Odd n) (μ : ℂ)
    (hmult : (2 : Cardinal) ≤
      Module.rank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ)) :
    μ ∈ ⋃ i : Fin n,
      (Metric.closedBall ((A i i - offDiagLowerMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i) ∩
        Metric.closedBall ((A i i - offDiagUpperMedian A (by omega) i : ℝ) : ℂ)
          (offDiagReducedRadius A (by omega) i)) := by
  by_contra hnot
  exact not_two_le_rank_eigenspace_of_le_rank_sub_smul_one_add_one
    (le_rank_sub_smul_one_add_one_of_notMem_offDiagEndpointDiskInter A hn hodd μ hnot) hmult

/-- Real-eigenvalue contrapositive for odd dimension `3 ≤ n`: if `μ : ℝ` has geometric multiplicity
at least `2` for `Matrix.toLin' A`, then `μ` belongs to both endpoint shifted intervals for some
row `i : Fin n`. -/
theorem mem_iUnion_offDiagEndpointDiskInter_of_two_le_rank_eigenspace
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 3 ≤ n) (hodd : Odd n) (μ : ℝ)
    (hmult : (2 : Cardinal) ≤ Module.rank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ)) :
    μ ∈ ⋃ i : Fin n,
      (Metric.closedBall (A i i - offDiagLowerMedian A (by omega) i)
          (offDiagReducedRadius A (by omega) i) ∩
        Metric.closedBall (A i i - offDiagUpperMedian A (by omega) i)
          (offDiagReducedRadius A (by omega) i)) := by
  have hmultℂ : (2 : Cardinal) ≤
      Module.rank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) (μ : ℂ)) := by
    rwa [rank_eigenspace_map_ofReal_eq]
  have hmem := mem_iUnion_offDiagEndpointDiskInter_of_two_le_rank_eigenspace_complex A hn hodd
    (μ : ℂ) hmultℂ
  simpa only [Set.mem_iUnion, Set.mem_inter_iff, ofReal_mem_closedBall_iff] using hmem

end OffDiagShiftedDisk

/-! ### Counterexamples for Unshifted Centers and Algebraic Multiplicity -/

section Counterexamples

/-- Counterexample on the `4 × 4` real all-ones matrix $J_4$ (`Even 4`, unique off-diagonal row
median `t_i^* = 1` and radius `r_i^* = 0` for every row `i`): the scalar `0` lies outside the
unshifted disks `⋃ i, D(a_{i,i}, r_i^*)`, yet `(J_4 - 0 • 1).rank = 1 < 4 - 1` and `0` has both
geometric multiplicity `3` and characteristic-polynomial root multiplicity at least `3`. -/
theorem counterexample_cor_bs_unshifted_center :
    let A := allOnesMatrix 4
    (∀ i : Fin 4, offDiagLowerMedian A (by decide) i = 1 ∧
      offDiagUpperMedian A (by decide) i = 1 ∧
      offDiagReducedRadius A (by decide) i = 0) ∧
      (0 : ℝ) ∉ ⋃ i : Fin 4,
        Metric.closedBall (A i i) (offDiagReducedRadius A (by decide) i) ∧
      (0 : ℂ) ∉ ⋃ i : Fin 4,
        Metric.closedBall (A i i : ℂ) (offDiagReducedRadius A (by decide) i) ∧
      (A - (0 : ℝ) • 1).rank = 1 ∧
      ¬ 4 - 1 ≤ (A - (0 : ℝ) • 1).rank ∧
      (3 : Cardinal) ≤ Module.rank ℝ (Module.End.eigenspace (Matrix.toLin' A) 0) ∧
      3 ≤ A.charpoly.rootMultiplicity 0 := by
  dsimp only
  have htuple : ∀ i : Fin 4, offDiagTuple (allOnesMatrix 4) i = fun _ ↦ (1 : ℝ) := by
    intro i
    rw [offDiagTuple_def]
    ext k
    exact allOnesMatrix_apply 4 i _
  have hmed_low : ∀ i : Fin 4, offDiagLowerMedian (allOnesMatrix 4) (by decide) i = 1 := by
    intro i
    rw [offDiagLowerMedian_def, htuple i, lowerMedian_const]
  have hmed_upp : ∀ i : Fin 4, offDiagUpperMedian (allOnesMatrix 4) (by decide) i = 1 := by
    intro i
    rw [offDiagUpperMedian_def, htuple i, upperMedian_const]
  have hrad : ∀ i : Fin 4, offDiagReducedRadius (allOnesMatrix 4) (by decide) i = 0 := by
    intro i
    rw [offDiagReducedRadius_def, hmed_low i]
    simp
  have hnotℝ : (0 : ℝ) ∉ ⋃ i : Fin 4,
      Metric.closedBall ((allOnesMatrix 4) i i)
        (offDiagReducedRadius (allOnesMatrix 4) (by decide) i) := by
    rw [Set.mem_iUnion, not_exists]
    intro i
    rw [hrad i, allOnesMatrix_apply, Metric.mem_closedBall, Real.dist_eq]
    norm_num
  have hnotℂ : (0 : ℂ) ∉ ⋃ i : Fin 4,
      Metric.closedBall (((allOnesMatrix 4) i i : ℝ) : ℂ)
        (offDiagReducedRadius (allOnesMatrix 4) (by decide) i) := by
    rw [← Complex.ofReal_zero]
    simpa only [Set.mem_iUnion, ofReal_mem_closedBall_iff] using hnotℝ
  have hrank : (allOnesMatrix 4 - (0 : ℝ) • 1).rank = 1 := by
    rw [zero_smul, sub_zero]
    exact rank_allOnesMatrix (by decide)
  have heig : (3 : Cardinal) ≤
      Module.rank ℝ (Module.End.eigenspace (Matrix.toLin' (allOnesMatrix 4)) 0) := by
    rw [rank_eigenspace_zero_allOnesMatrix (by decide)]
    norm_num
  have hcp : 3 ≤ (allOnesMatrix 4).charpoly.rootMultiplicity 0 := by
    have heq : allOnesMatrix 4 = Matrix.vecMulVec (1 : Fin 4 → ℝ) (1 : Fin 4 → ℝ) := by
      ext i j
      simp [vecMulVec_apply]
    have hpoly : (allOnesMatrix 4).charpoly =
        Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C (4 : ℝ)) := by
      rw [heq, Matrix.charpoly_vecMulVec, Fintype.card_fin]
      have hdot : ((1 : Fin 4 → ℝ) ⬝ᵥ (1 : Fin 4 → ℝ)) = 4 := by
        norm_num [dotProduct, Fin.sum_univ_four]
      rw [hdot, Polynomial.smul_eq_C_mul]
      ring
    rw [hpoly]
    have hne4 : Polynomial.X - Polynomial.C (4 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero 4
    have hpow : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 3 ∣
        Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C (4 : ℝ)) := by
      simp
    exact (Polynomial.le_rootMultiplicity_iff
      (mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero) hne4)).mpr hpow
  refine ⟨fun i ↦ ⟨hmed_low i, hmed_upp i, hrad i⟩, hnotℝ, hnotℂ, hrank, ?_, heig, hcp⟩
  omega

/-- Concrete `4 × 4` real matrix with rows `(4, 2, 2, 2)`, `(-8, -4, -8, -8)`, `(0, 0, 5, 0)`,
`(0, 0, 0, 6)` whose zero eigenvalue has algebraic multiplicity `2` (`charpoly = X^2 (X - 5)
(X - 6)`) and geometric multiplicity `1`. -/
def realAlgMultCounterexample : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 4
    | 0, 1 => 2
    | 0, 2 => 2
    | 0, 3 => 2
    | 1, 0 => -8
    | 1, 1 => -4
    | 1, 2 => -8
    | 1, 3 => -8
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 5
    | 2, 3 => 0
    | 3, 0 => 0
    | 3, 1 => 0
    | 3, 2 => 0
    | 3, 3 => 6

/-- Definitional expansion of `realAlgMultCounterexample`. -/
theorem realAlgMultCounterexample_def :
    realAlgMultCounterexample = Matrix.of fun (i j : Fin 4) ↦
      match i, j with
      | 0, 0 => (4 : ℝ)
      | 0, 1 => 2
      | 0, 2 => 2
      | 0, 3 => 2
      | 1, 0 => -8
      | 1, 1 => -4
      | 1, 2 => -8
      | 1, 3 => -8
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 5
      | 2, 3 => 0
      | 3, 0 => 0
      | 3, 1 => 0
      | 3, 2 => 0
      | 3, 3 => 6 := by rfl

/-- Even with shifted disk centers `a_{i,i} - t_i^*` (and for `n = 4` even, where `t_i^*` is
unique), `0` is an eigenvalue of `realAlgMultCounterexample` of algebraic multiplicity at least `2`
in the characteristic polynomial while lying outside both `⋃ i, D(a_{i,i} - t_i^*, r_i^*)` and
`⋃ i, D(a_{i,i}, r_i^*)`. -/
theorem counterexample_cor_bs_algebraic_multiplicity :
    Module.End.HasEigenvalue (Matrix.toLin' realAlgMultCounterexample) 0 ∧
      2 ≤ realAlgMultCounterexample.charpoly.rootMultiplicity 0 ∧
      (0 : ℝ) ∉ ⋃ i : Fin 4,
        Metric.closedBall
          (realAlgMultCounterexample i i -
            offDiagLowerMedian realAlgMultCounterexample (by decide) i)
          (offDiagReducedRadius realAlgMultCounterexample (by decide) i) ∧
      (0 : ℝ) ∉ ⋃ i : Fin 4,
        Metric.closedBall (realAlgMultCounterexample i i)
          (offDiagReducedRadius realAlgMultCounterexample (by decide) i) := by
  have htuple_const : ∀ (i : Fin 4) (v : ℝ),
      (∀ j : Fin 4, j ≠ i → realAlgMultCounterexample i j = v) →
        offDiagTuple realAlgMultCounterexample i = fun _ ↦ v := by
    intro i v hv
    rw [offDiagTuple_def]
    ext k
    exact hv _ (Finset.mem_erase.mp (((Finset.univ.erase i).orderIsoOfFin (by simp)) k).2).1
  have htuple0 : offDiagTuple realAlgMultCounterexample 0 = fun _ ↦ (2 : ℝ) :=
    htuple_const 0 2 fun j hj ↦ by fin_cases j <;> simp_all [realAlgMultCounterexample_def]
  have htuple1 : offDiagTuple realAlgMultCounterexample 1 = fun _ ↦ (-8 : ℝ) :=
    htuple_const 1 (-8) fun j hj ↦ by fin_cases j <;> simp_all [realAlgMultCounterexample_def]
  have htuple2 : offDiagTuple realAlgMultCounterexample 2 = fun _ ↦ (0 : ℝ) :=
    htuple_const 2 0 fun j hj ↦ by fin_cases j <;> simp_all [realAlgMultCounterexample_def]
  have htuple3 : offDiagTuple realAlgMultCounterexample 3 = fun _ ↦ (0 : ℝ) :=
    htuple_const 3 0 fun j hj ↦ by fin_cases j <;> simp_all [realAlgMultCounterexample_def]
  have hmed0 : offDiagLowerMedian realAlgMultCounterexample (by decide) 0 = 2 := by
    rw [offDiagLowerMedian_def, htuple0, lowerMedian_const]
  have hmed1 : offDiagLowerMedian realAlgMultCounterexample (by decide) 1 = -8 := by
    rw [offDiagLowerMedian_def, htuple1, lowerMedian_const]
  have hmed2 : offDiagLowerMedian realAlgMultCounterexample (by decide) 2 = 0 := by
    rw [offDiagLowerMedian_def, htuple2, lowerMedian_const]
  have hmed3 : offDiagLowerMedian realAlgMultCounterexample (by decide) 3 = 0 := by
    rw [offDiagLowerMedian_def, htuple3, lowerMedian_const]
  have hrad : ∀ i : Fin 4, offDiagReducedRadius realAlgMultCounterexample (by decide) i = 0 := by
    intro i
    rw [offDiagReducedRadius_def,
      ← sum_offDiagTuple realAlgMultCounterexample i
        (fun y ↦ |y - offDiagLowerMedian realAlgMultCounterexample (by decide) i|)]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · simp [htuple0, hmed0]
    · simp [htuple1, hmed1]
    · simp [htuple2, hmed2]
    · simp [htuple3, hmed3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, -2, 0, 0]) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, zero_smul]
      ext i
      fin_cases i <;>
        norm_num [realAlgMultCounterexample_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]
    · intro h
      have h0 : (![1, -2, 0, 0] : Fin 4 → ℝ) 0 = 0 := congr_fun h 0
      norm_num at h0
  · have hcp : realAlgMultCounterexample.charpoly =
        Polynomial.X ^ 2 *
          ((Polynomial.X - Polynomial.C (5 : ℝ)) * (Polynomial.X - Polynomial.C (6 : ℝ))) := by
      let B : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => 4
          | 0, 1 => 2
          | 0, 2 => 2
          | 1, 0 => -8
          | 1, 1 => -4
          | 1, 2 => -8
          | 2, 0 => 0
          | 2, 1 => 0
          | 2, 2 => 5
      have hsa0 : (3 : Fin 4).succAbove 0 = 0 := rfl
      have hsa1 : (3 : Fin 4).succAbove 1 = 1 := rfl
      have hsa2 : (3 : Fin 4).succAbove 2 = 2 := rfl
      have hsub_val : realAlgMultCounterexample.submatrix (3 : Fin 4).succAbove
          (3 : Fin 4).succAbove = B := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [B, realAlgMultCounterexample_def, hsa0, hsa1, hsa2]
      have hsub : realAlgMultCounterexample.charmatrix.submatrix (3 : Fin 4).succAbove
          (3 : Fin 4).succAbove = B.charmatrix := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have heq : realAlgMultCounterexample ((3 : Fin 4).succAbove i)
              ((3 : Fin 4).succAbove i) = B i i := by
            simpa using congr_fun (congr_fun hsub_val i) i
          simp [heq]
        · have hne : (3 : Fin 4).succAbove i ≠ (3 : Fin 4).succAbove j :=
            (Fin.succAbove_right_injective).ne hij
          have heq : realAlgMultCounterexample ((3 : Fin 4).succAbove i)
              ((3 : Fin 4).succAbove j) = B i j := by
            simpa using congr_fun (congr_fun hsub_val i) j
          simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hne, heq]
      have hB : B.charpoly = Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (5 : ℝ)) := by
        rw [Matrix.charpoly, Matrix.det_fin_three]
        simp only [Fin.isValue, Matrix.charmatrix_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true,
          Matrix.charmatrix_apply_ne, B, Matrix.of_apply, map_neg, map_ofNat, map_zero]
        ring
      rw [Matrix.charpoly, Matrix.det_succ_row (i := 3), Fin.sum_univ_four]
      have hc30 : realAlgMultCounterexample.charmatrix 3 0 = 0 := by
        simp [Matrix.charmatrix_apply_ne, realAlgMultCounterexample_def]
      have hc31 : realAlgMultCounterexample.charmatrix 3 1 = 0 := by
        simp [Matrix.charmatrix_apply_ne, realAlgMultCounterexample_def]
      have hc32 : realAlgMultCounterexample.charmatrix 3 2 = 0 := by
        simp [Matrix.charmatrix_apply_ne, realAlgMultCounterexample_def]
      have hc33 : realAlgMultCounterexample.charmatrix 3 3 =
          Polynomial.X - Polynomial.C (6 : ℝ) := by
        simp [Matrix.charmatrix_apply_eq, realAlgMultCounterexample_def]
      have hsign : ((-1 : Polynomial ℝ) ^ ((3 : Fin 4) + (3 : Fin 4) : ℕ)) = 1 := by norm_num
      rw [hc30, hc31, hc32, hc33, hsub, hsign, ← Matrix.charpoly, hB]
      ring
    rw [hcp]
    have hne5 : Polynomial.X - Polynomial.C (5 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero 5
    have hne6 : Polynomial.X - Polynomial.C (6 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero 6
    have hpow : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 ∣
        Polynomial.X ^ 2 *
          ((Polynomial.X - Polynomial.C (5 : ℝ)) * (Polynomial.X - Polynomial.C (6 : ℝ))) := by
      simp
    exact (Polynomial.le_rootMultiplicity_iff
      (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (mul_ne_zero hne5 hne6))).mpr hpow
  · rw [Set.mem_iUnion, not_exists]
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hrad 0, hmed0, Metric.mem_closedBall, Real.dist_eq]
      norm_num [realAlgMultCounterexample_def]
    · rw [hrad 1, hmed1, Metric.mem_closedBall, Real.dist_eq]
      norm_num [realAlgMultCounterexample_def]
    · rw [hrad 2, hmed2, Metric.mem_closedBall, Real.dist_eq]
      norm_num [realAlgMultCounterexample_def]
    · rw [hrad 3, hmed3, Metric.mem_closedBall, Real.dist_eq]
      norm_num [realAlgMultCounterexample_def]
  · rw [Set.mem_iUnion, not_exists]
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;>
      · rw [hrad _, Metric.mem_closedBall, Real.dist_eq]
        norm_num [realAlgMultCounterexample_def]

end Counterexamples

end Papers.arxiv_2109_09000
