module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl,
   "Sign-restricted matrices of 0's, 1's, and −1's", arXiv:2101.04150 (arXiv:2101.04150v1),
   https://arxiv.org/abs/2101.04150, DOI: https://doi.org/10.1016/j.laa.2021.01.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Papers.arxiv_2101_04150.CornerSum

import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Polytopes, Linear Systems, and Subpermutation Decomposition of Sign-Restricted Matrices

Polyhedral geometry and signed subpermutation decompositions for `{-1, 0, 1}`-valued and
sign-restricted matrices (Brualdi and Dahl, 2021, Section 3 Theorem 3.11 and Section 5):

1. **Poincaré directed-difference total unimodularity and line-sum `{-1, 0, 1}` polytopes**:
   total unimodularity of matrices whose rows (or columns) are differences of optional unit vectors,
   and the linear inequality description of the convex hull of `𝒜^±(R, S)` for rectangular `m × n`
   and square `n × n` matrices (`convexHull_signValued_rowSum_colSum_rect`,
   `convexHull_signValued_rowSum_colSum`).
2. **Sign matrix polytope `𝒫_{m,n}`, dimension, and extreme points**:
   the sign matrix polytope `signMatrixPolytope m n`, containment of `0`, all matrix units
   `E_{i,j}`, and the full-dimensional standard simplex, linear independence of matrix units,
   dimension `Module.finrank ℝ (vectorSpan ℝ (signMatrixPolytope m n)) = m * n`, the discrete
   alternating-vector set `𝒳_n` (`alternatingUnitFirstVecs`) and its extreme-point property,
   and extreme-point exactness `Set.extremePoints ℝ (signMatrixPolytope m n) = 𝒮_{m,n}`.
3. **Sum-majorized matrices, ASM specialization, errata disproof, and integral convex hull**:
   `IsSumMajorized`, equivalence with `Matrix.IsAlternatingSign` at `B = J`, disproof of
   the unrestricted real nonnegative `B ≥ 0` claim on `Fin 1`, and the sharp integral theorem
   `convexHull_isSumMajorized_int` via the corner-sum isomorphism and Poincaré total
   unimodularity.
4. **`c`-sign-restricted matrices and the `c`-SRM polytope `𝒫^c_{m,n}`**:
   `IsCSignRestricted`, `cSignMatrixPolytope`, stabilization `𝒫^c_{m,n} = 𝒫_{m,n}`
   for `n ≤ c`, the linear inequality characterization `cSignMatrixPolytope_eq_linear_system`
   and its specialization `signMatrixPolytope_eq_linear_system`, and extreme points of
   `𝒫^c_{m,n}`.
5. **Signed disjoint subpermutation decomposition and intended-domain joint witness**:
   decomposition of every `m × n` sign-restricted matrix as a `±1`-linear combination of pairwise
   entrywise disjoint subpermutation matrices (`exists_disjoint_subpermutation_signed_sum`),
   together with a joint rectangular witness on `exOneA2` at `c = 2, m = 3, n = 4`.

## Main declarations

* Poincaré total unimodularity and `𝒜^±(R, S)` convex hull:
  `isTotallyUnimodular_of_row_option_diff`,
  `isTotallyUnimodular_of_row_zero_or_single_or_pair`,
  `isTotallyUnimodular_of_col_option_diff`,
  `convexHull_signValued_rowSum_colSum_rect`, `convexHull_signValued_rowSum_colSum`.
* Sign matrix polytope, dimension, and extreme points: `signMatrixPolytope`,
  `zero_mem_signMatrixPolytope`, `isSubpermutationMatrix_single_one`,
  `isSignRestricted_single_one`, `single_one_mem_signMatrixPolytope`,
  `convexHull_insert_zero_single_subset_signMatrixPolytope`,
  `matrixStdSimplex_subset_signMatrixPolytope`, `linearIndependent_single_one`,
  `vectorSpan_signMatrixPolytope`, `finrank_vectorSpan_signMatrixPolytope`,
  `IsAlternatingUnitFirstVec`, `isAlternatingUnitFirstVec_iff_prefixSum`,
  `alternatingUnitFirstVecs`, `mem_extremePoints_convexHull_alternatingUnitFirstVecs`,
  `extremePoints_convexHull_alternatingUnitFirstVecs`,
  `extremePoints_signMatrixPolytope`.
* Sum-majorized matrices and repaired polyhedral characterization: `IsSumMajorized`,
  `isSumMajorized_ones_iff_isAlternatingSign`,
  `convexHull_isSumMajorized_half_fin_one_ne`,
  `exists_nonneg_real_convexHull_isSumMajorized_ne`,
  `convexHull_isSumMajorized_int`, `convexHull_isAlternatingSign`.
* `c`-sign-restricted matrices and `c`-SRM polytope: `IsCSignRestricted`,
  `IsCSignRestricted.isSignRestricted`,
  `isCSignRestricted_iff_isSignRestricted_and_rowSum_le`,
  `isCSignRestricted_iff_of_cols_le`, `cSignMatrixPolytope`,
  `cSignMatrixPolytope_eq_signMatrixPolytope_of_cols_le`,
  `cSignMatrixPolytope_eq_linear_system`, `signMatrixPolytope_eq_linear_system`,
  `extremePoints_cSignMatrixPolytope`.
* Signed disjoint subpermutation decomposition and joint witness:
  `exists_disjoint_subpermutation_signed_sum`, `exOneA2_cSignMatrixPolytope_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`):
* Section 3, Theorem 3.11 (``, Eq. ``, lines 576--597):
  `isTotallyUnimodular_of_row_option_diff`, `isTotallyUnimodular_of_col_option_diff`,
  `convexHull_signValued_rowSum_colSum_rect`, `convexHull_signValued_rowSum_colSum`.
* Section 5 (``), lines 1158--1160: `signMatrixPolytope`,
  `zero_mem_signMatrixPolytope`, `single_one_mem_signMatrixPolytope`,
  `convexHull_insert_zero_single_subset_signMatrixPolytope`,
  `matrixStdSimplex_subset_signMatrixPolytope`, `linearIndependent_single_one`,
  `vectorSpan_signMatrixPolytope`, `finrank_vectorSpan_signMatrixPolytope`.
* Section 5, Lemma 5.2 (``, lines 1167--1182) and Theorem 5.1 (``,
  lines 1161--1163 and 1184): `IsAlternatingUnitFirstVec`,
  `isAlternatingUnitFirstVec_iff_prefixSum`, `alternatingUnitFirstVecs`,
  `mem_extremePoints_convexHull_alternatingUnitFirstVecs`,
  `extremePoints_convexHull_alternatingUnitFirstVecs`,
  `extremePoints_signMatrixPolytope`.
* Section 5, Eq. ``, line 1200, and Theorem 5.3 (``,
  lines 1187--1207): `IsSumMajorized`, `isSumMajorized_ones_iff_isAlternatingSign`,
  `convexHull_isSumMajorized_half_fin_one_ne`,
  `exists_nonneg_real_convexHull_isSumMajorized_ne`,
  `convexHull_isSumMajorized_int`, `convexHull_isAlternatingSign`.
* Section 5, Eq. `` and Theorem 5.4 (``, lines
  1209--1272): `IsCSignRestricted`, `IsCSignRestricted.isSignRestricted`,
  `isCSignRestricted_iff_of_cols_le`, `cSignMatrixPolytope`,
  `cSignMatrixPolytope_eq_signMatrixPolytope_of_cols_le`,
  `cSignMatrixPolytope_eq_linear_system`, `signMatrixPolytope_eq_linear_system`,
  `extremePoints_cSignMatrixPolytope`, `exOneA2_cSignMatrixPolytope_witness`.
* Section 5, Theorem 5.5 (``, lines 1290--1306):
  `exists_disjoint_subpermutation_signed_sum`.

## Formalization Notes

* **Line 1159 (`m > 1` side condition on `dim 𝒫_{m,n} = m n`)**: The prose quotes Solhjem and
  Striker as stating `dim 𝒫_{m,n} = m n` for `m > 1`, whereas `O_{m,n} = 0 ∈ 𝒮_{m,n}` and all
  `m n` matrix units `E_{i,j} ∈ 𝒮_{m,n}` hold for every `m, n : ℕ` (including `m = 1` and `m = 0`);
  `finrank_vectorSpan_signMatrixPolytope` proves the exact dimension `m * n` unconditionally
  for all `m, n : ℕ`.
* **Theorem 5.3 (``, lines 1187 and 1203--1207 — missing integrality of `B`)**:
  Line 1187 and Theorem 5.3 assume only that `B = [b_{ij}]` is an `n × n` nonnegative matrix,
  without requiring `B` to have integral entries (unlike the original theorem in Brualdi and Dahl
  2017, where `B` is an integral nonnegative matrix). For non-integral real `B ≥ 0`, equality fails:
  at `n = 1` with `B = [[1/2]]`, `B` is nonnegative and satisfies `IsSumMajorized B B`, whereas no
  `1 × 1` integer matrix `M` can satisfy `M 0 0 = 1/2`, so the LHS convex hull is `∅` while the RHS
  linear system is `{B}` (`convexHull_isSumMajorized_half_fin_one_ne`,
  `exists_nonneg_real_convexHull_isSumMajorized_ne`). Restoring integrality of `B` yields the
  sharp theorem `convexHull_isSumMajorized_int`.
* **Equations ``, ``, and `` (lines
  1209--1266 — rectangular index bounds)**: Line 1209 introduces an `m × n` matrix `A = [a_{ij}]`,
  but the displayed index ranges write `1 ≤ i, j ≤ n` and `s_{in}, s_{nj}` by copy-paste from the
  square system ``. For an `m × n` matrix the row index runs over `1 ≤ i ≤ m`
  (`Fin m`) and the column index over `1 ≤ j ≤ n` (`Fin n`), as formalized in
  `IsCSignRestricted` and `cSignMatrixPolytope_eq_linear_system`.
-/

@[expose] public section

namespace Papers.arxiv_2101_04150

open Finset Matrix

/-! ### 1. Poincaré directed-difference total unimodularity and Theorem 3.11 -/

section PoincareAndLineSumHull

/-- **Poincaré directed-difference total unimodularity criterion.** Any matrix `M : Matrix α β R`
over a commutative ring `R` in which every row is of the form
`j ↦ (if o₁ = some j then 1 else 0) - (if o₂ = some j then 1 else 0)` for some `o₁, o₂ : Option β`
is totally unimodular. -/
theorem isTotallyUnimodular_of_row_option_diff {α β R : Type*} [DecidableEq β] [CommRing R]
    {M : Matrix α β R}
    (hM : ∀ i : α, ∃ o₁ o₂ : Option β, ∀ j : β,
      M i j = (if o₁ = some j then 1 else 0) - (if o₂ = some j then 1 else 0)) :
    M.IsTotallyUnimodular := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _
    exact ⟨1, by rw [submatrix_empty, det_fin_zero, SignType.coe_one]⟩
  | succ k ih =>
    intro f g hf hg
    classical
    let N : Matrix (Fin (k + 1)) (Fin (k + 1)) R := M.submatrix f g
    choose o₁ o₂ ho using fun p : Fin (k + 1) ↦ hM (f p)
    let pb : Option β → Option (Fin (k + 1)) := fun o ↦
      if h : ∃ q : Fin (k + 1), o = some (g q) then some (Classical.choose h) else none
    have hpb (o : Option β) (q : Fin (k + 1)) : (pb o = some q) ↔ (o = some (g q)) := by
      dsimp only [pb]
      split_ifs with h
      · rw [Option.some.injEq]
        exact ⟨fun hq ↦ hq ▸ Classical.choose_spec h,
          fun hq ↦ hg (Option.some.inj ((Classical.choose_spec h).symm.trans hq))⟩
      · exact ⟨by simp, fun hq ↦ False.elim (h ⟨q, hq⟩)⟩
    have hN (p q : Fin (k + 1)) :
        N p q = (if pb (o₁ p) = some q then 1 else 0) -
          (if pb (o₂ p) = some q then 1 else 0) := by
      simpa only [N, submatrix_apply, hpb] using ho p (g q)
    by_cases hex : ∃ (p q₀ : Fin (k + 1)) (s : SignType),
        ∀ q : Fin (k + 1), N p q = if q = q₀ then (s : R) else 0
    · obtain ⟨p, q₀, s, hrow⟩ := hex
      have hexp := det_succ_row N p
      rw [sum_eq_single q₀] at hexp
      · rw [hrow q₀, ite_eq_left rfl] at hexp
        obtain ⟨s_det, hs_det⟩ := ih (f ∘ p.succAbove) (g ∘ q₀.succAbove)
          (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective)
        have hsub_det : (N.submatrix p.succAbove q₀.succAbove).det = (s_det : R) := by
          simpa only [N, submatrix_submatrix] using hs_det.symm
        refine ⟨(-1 : SignType) ^ (p + q₀ : ℕ) * s * s_det, ?_⟩
        rw [show (M.submatrix f g).det = N.det from rfl, hexp, hsub_det]
        simp [SignType.coe_mul]
      · intro q _ hne; rw [hrow q, ite_eq_right hne, mul_zero, zero_mul]
      · simp
    · have hall : ∀ p : Fin (k + 1), ∃ q₁ q₂ : Fin (k + 1),
          pb (o₁ p) = some q₁ ∧ pb (o₂ p) = some q₂ := fun p ↦ by
        rcases h1 : pb (o₁ p) with _ | q₁ <;> rcases h2 : pb (o₂ p) with _ | q₂
        · exact False.elim (hex ⟨p, 0, 0, fun q ↦ by simp [hN p q, h1, h2]⟩)
        · refine False.elim (hex ⟨p, q₂, -1, fun q ↦ ?_⟩)
          rw [hN p q, h1, h2]; rcases eq_or_ne q q₂ with rfl | hq
          · simp
          · simp [hq, Ne.symm hq]
        · refine False.elim (hex ⟨p, q₁, 1, fun q ↦ ?_⟩)
          rw [hN p q, h1, h2]; rcases eq_or_ne q q₁ with rfl | hq
          · simp
          · simp [hq, Ne.symm hq]
        · exact ⟨q₁, q₂, rfl, rfl⟩
      have hmul : N *ᵥ (fun _ : Fin (k + 1) ↦ (1 : R)) = 0 := by
        ext p; obtain ⟨q₁, q₂, h1, h2⟩ := hall p
        simp only [mulVec, dotProduct, mul_one, Pi.zero_apply, hN p, h1, h2, Option.some.injEq,
          sum_sub_distrib]
        simp
      have hadj := congrFun (congrArg N.adjugate.mulVec hmul) 0
      rw [mulVec_zero, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_one] at hadj
      exact ⟨0, by simp [N, hadj]⟩

/-- Explicit three-case form of Poincaré's criterion: if every row of `M` is either identically
zero, has a single nonzero entry in `{1, -1}`, or has `1` and `-1` at two distinct columns and `0`
elsewhere, then `M` is totally unimodular. -/
theorem isTotallyUnimodular_of_row_zero_or_single_or_pair {α β R : Type*} [CommRing R]
    {M : Matrix α β R}
    (hM : ∀ i : α, (∀ j, M i j = 0) ∨
      (∃ j₀, (M i j₀ = 1 ∨ M i j₀ = -1) ∧ ∀ j, j ≠ j₀ → M i j = 0) ∨
      ∃ j₁ j₂, j₁ ≠ j₂ ∧ M i j₁ = 1 ∧ M i j₂ = -1 ∧ ∀ j, j ≠ j₁ → j ≠ j₂ → M i j = 0) :
    M.IsTotallyUnimodular := by
  classical
  refine isTotallyUnimodular_of_row_option_diff fun i ↦ ?_
  rcases hM i with hz | ⟨j₀, hs, h0⟩ | ⟨j₁, j₂, hne, h1, hm1, h0⟩
  · exact ⟨none, none, fun j ↦ by simp [hz j]⟩
  · rcases hs with hj1 | hjm1
    · refine ⟨some j₀, none, fun j ↦ ?_⟩; rcases eq_or_ne j j₀ with rfl | hj
      · simp [hj1]
      · simp [h0 j hj, Ne.symm hj]
    · refine ⟨none, some j₀, fun j ↦ ?_⟩; rcases eq_or_ne j j₀ with rfl | hj
      · simp [hjm1]
      · simp [h0 j hj, Ne.symm hj]
  · refine ⟨some j₁, some j₂, fun j ↦ ?_⟩; rcases eq_or_ne j j₁ with rfl | hj1
    · simp [h1, Ne.symm hne]
    · rcases eq_or_ne j j₂ with rfl | hj2
      · simp [hm1, hne]
      · simp [h0 j hj1 hj2, Ne.symm hj1, Ne.symm hj2]

/-- Transposed Poincaré criterion: any matrix over a commutative ring whose columns are differences
of optional unit vectors (at most one `+1` and at most one `-1` per column) is totally unimodular.
-/
theorem isTotallyUnimodular_of_col_option_diff {α β R : Type*} [DecidableEq α] [CommRing R]
    {M : Matrix α β R}
    (hM : ∀ j : β, ∃ o₁ o₂ : Option α, ∀ i : α,
      M i j = (if o₁ = some i then 1 else 0) - (if o₂ = some i then 1 else 0)) :
    M.IsTotallyUnimodular :=
  (transpose_isTotallyUnimodular_iff M).mp (isTotallyUnimodular_of_row_option_diff hM)

private def matrixEquivPi (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin m × Fin n → R) where
  toFun A p := A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := Matrix.of fun i j ↦ x (i, j)
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_, _⟩ ↦ rfl
private lemma matrixEquivPi_apply {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (p : Fin m × Fin n) :
    matrixEquivPi R m n A p = A p.1 p.2 := rfl
private lemma rowSum_map_intCast {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    (B.map (Int.cast : ℤ → ℝ)).rowSum i = (B.rowSum i : ℝ) := by
  simp only [rowSum_apply, map_apply, Int.cast_sum]
private lemma colSum_map_intCast {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    (B.map (Int.cast : ℤ → ℝ)).colSum j = (B.colSum j : ℝ) := by
  simp only [colSum_apply, map_apply, Int.cast_sum]
private lemma intCast_nonneg_real_iff {z : ℤ} : (0 : ℝ) ≤ (z : ℝ) ↔ 0 ≤ z := by
  exact_mod_cast Iff.rfl
private lemma intCast_le_one_real_iff {z : ℤ} : (z : ℝ) ≤ 1 ↔ z ≤ 1 := by exact_mod_cast Iff.rfl
private lemma intCast_le_natCast_real_iff {z : ℤ} {c : ℕ} : (z : ℝ) ≤ (c : ℝ) ↔ z ≤ (c : ℤ) := by
  exact_mod_cast Iff.rfl

private lemma convexHull_eq_of_integerHull_eq {m n : ℕ}
    (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] (Fin m × Fin n → ℝ))
    (hlat : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      e A ∈ intPoints (Fin m × Fin n) ↔
        ∃ B : Matrix (Fin m) (Fin n) ℤ, A = B.map (Int.cast : ℤ → ℝ))
    {P_mat : Set (Matrix (Fin m) (Fin n) ℝ)} {P_vec : Set (Fin m × Fin n → ℝ)}
    {Pred : Matrix (Fin m) (Fin n) ℤ → Prop}
    (hrel : ∀ A, A ∈ P_mat ↔ e A ∈ P_vec)
    (hint : ∀ B : Matrix (Fin m) (Fin n) ℤ, B.map (Int.cast : ℤ → ℝ) ∈ P_mat ↔ Pred B)
    (hhull : integerHull P_vec = P_vec) :
    convexHull ℝ {A : Matrix (Fin m) (Fin n) ℝ |
      ∃ B : Matrix (Fin m) (Fin n) ℤ, Pred B ∧ A = B.map (Int.cast : ℤ → ℝ)} = P_mat := by
  have himg : e.symm '' P_vec = P_mat := by
    ext A; simp only [Set.mem_image, LinearEquiv.symm_apply_eq, exists_eq_right, hrel]
  have hinter : e.symm '' (P_vec ∩ intPoints (Fin m × Fin n)) =
      {A : Matrix (Fin m) (Fin n) ℝ |
        ∃ B : Matrix (Fin m) (Fin n) ℤ, Pred B ∧ A = B.map (Int.cast : ℤ → ℝ)} := by
    ext A
    simp only [Set.mem_image, Set.mem_inter_iff, LinearEquiv.symm_apply_eq, exists_eq_right,
      ← hrel, hlat, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hP, B, hAB⟩ ↦ ⟨B, (hint B).mp (hAB ▸ hP), hAB⟩,
      fun ⟨B, hB, hAB⟩ ↦ ⟨hAB ▸ (hint B).mpr hB, B, hAB⟩⟩
  have hlin : IsLinearMap ℝ (⇑e.symm) := e.symm.toLinearMap.isLinear
  rw [← himg, ← hhull, integerHull_def, hlin.image_convexHull]
  exact congrArg (convexHull ℝ) hinter.symm

private lemma matrixEquivPi_mem_intPoints_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixEquivPi ℝ m n A ∈ intPoints (Fin m × Fin n) ↔
      ∃ B : Matrix (Fin m) (Fin n) ℤ, A = B.map (Int.cast : ℤ → ℝ) := by
  rw [mem_intPoints_iff]
  refine ⟨fun h ↦ ?_, fun ⟨B, hB⟩ p ↦ ⟨B p.1 p.2, by simp [hB, matrixEquivPi_apply]⟩⟩
  choose z hz using h
  exact ⟨Matrix.of fun i j ↦ z (i, j), Matrix.ext fun i j ↦ (hz (i, j)).symm⟩

private def lineSumSignedMatrix (m n : ℕ) : Matrix (Fin m ⊕ Fin n) (Fin m × Fin n) ℤ :=
  Matrix.of fun k p ↦
    k.elim (fun i ↦ if p.1 = i then 1 else 0) (fun j ↦ -(if p.2 = j then 1 else 0))

private lemma isTotallyUnimodular_lineSumSignedMatrix (m n : ℕ) :
    (lineSumSignedMatrix m n).IsTotallyUnimodular :=
  isTotallyUnimodular_of_col_option_diff fun p ↦
    ⟨some (Sum.inl p.1), some (Sum.inr p.2), fun k ↦ by cases k <;> simp [lineSumSignedMatrix]⟩

private lemma lineSumSignedMatrix_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin m ⊕ Fin n) :
    ((lineSumSignedMatrix m n).map (Int.cast : ℤ → ℝ) *ᵥ matrixEquivPi ℝ m n A) k =
      k.elim A.rowSum (-A.colSum) := by
  cases k with
  | inl i =>
    simp only [mulVec, dotProduct, lineSumSignedMatrix, map_apply, of_apply, Sum.elim_inl,
      matrixEquivPi_apply, Fintype.sum_prod_type, rowSum_apply]
    rw [sum_eq_single i]; · simp
    · intro i' _ hne; simp [hne]
    · simp
  | inr j =>
    simp only [mulVec, dotProduct, lineSumSignedMatrix, map_apply, of_apply, Sum.elim_inr,
      matrixEquivPi_apply, Int.cast_neg, Fintype.sum_prod_type, Pi.neg_apply, colSum_apply]
    rw [sum_comm, sum_eq_single j]; · simp [sum_neg_distrib]
    · intro j' _ hne; simp [hne]
    · simp

/-- Rectangular convex-hull characterization of `𝒜^±(R, S)`: for any `R : Fin m → ℤ` and
`S : Fin n → ℤ`, the convex hull of all `m × n` `{-1, 0, 1}`-matrices with row sums `R` and column
sums `S` equals the set of real `m × n` matrices with row sums `R`, column sums `S`, and entries in
`[-1, 1]`. -/
theorem convexHull_signValued_rowSum_colSum_rect {m n : ℕ} (R : Fin m → ℤ) (S : Fin n → ℤ) :
    convexHull ℝ {A : Matrix (Fin m) (Fin n) ℝ |
      ∃ B : Matrix (Fin m) (Fin n) ℤ,
        (IsSignValued B) ∧ B.rowSum = R ∧ B.colSum = S ∧ A = B.map (Int.cast : ℤ → ℝ)} =
    {A : Matrix (Fin m) (Fin n) ℝ |
      (∀ i, A.rowSum i = (R i : ℝ)) ∧ (∀ j, A.colSum j = (S j : ℝ)) ∧
        ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1} := by
  let M := lineSumSignedMatrix m n
  let b : Fin m ⊕ Fin n → ℤ := Sum.elim R (-S)
  let ℓ : Fin m × Fin n → ℤ := fun _ ↦ -1
  let u : Fin m × Fin n → ℤ := fun _ ↦ 1
  let P_vec : Set (Fin m × Fin n → ℝ) :=
    {x | (fun p ↦ (ℓ p : ℝ)) ≤ x ∧ x ≤ (fun p ↦ (u p : ℝ)) ∧
      (fun k ↦ (b k : ℝ)) ≤ M.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      M.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun k ↦ (b k : ℝ))}
  have hset : {A : Matrix (Fin m) (Fin n) ℝ |
      ∃ B : Matrix (Fin m) (Fin n) ℤ,
        (IsSignValued B) ∧ B.rowSum = R ∧ B.colSum = S ∧ A = B.map (Int.cast : ℤ → ℝ)} =
    {A : Matrix (Fin m) (Fin n) ℝ |
      ∃ B : Matrix (Fin m) (Fin n) ℤ,
        ((IsSignValued B) ∧ B.rowSum = R ∧ B.colSum = S) ∧ A = B.map (Int.cast : ℤ → ℝ)} := by
    ext A; simp [and_assoc]
  rw [hset]
  refine convexHull_eq_of_integerHull_eq (matrixEquivPi ℝ m n) matrixEquivPi_mem_intPoints_iff
    (P_vec := P_vec) (Pred := fun B ↦ (IsSignValued B) ∧ B.rowSum = R ∧ B.colSum = S)
    (fun A ↦ ?_) (fun B ↦ ?_)
    ((isTotallyUnimodular_lineSumSignedMatrix m n).integerHull_box_inter_eq ℓ u b b)
  · simp only [Set.mem_ofPred_eq, P_vec, Pi.le_def, Prod.forall, Sum.forall,
      lineSumSignedMatrix_mulVec, M, b, ℓ, u, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Int.cast_neg, Int.cast_one]
    refine ⟨fun ⟨hr, hc, hbox⟩ ↦ ⟨fun i j ↦ (hbox i j).1, fun i j ↦ (hbox i j).2,
        ⟨fun i ↦ (hr i).ge, fun j ↦ by linarith [hc j]⟩,
        ⟨fun i ↦ (hr i).le, fun j ↦ by linarith [hc j]⟩⟩,
      fun ⟨hlo, hhi, ⟨hr1, hc1⟩, ⟨hr2, hc2⟩⟩ ↦
        ⟨fun i ↦ le_antisymm (hr2 i) (hr1 i),
         fun j ↦ by linarith [hc1 j, hc2 j],
         fun i j ↦ ⟨hlo i j, hhi i j⟩⟩⟩
  · simp only [Set.mem_ofPred_eq, rowSum_map_intCast, colSum_map_intCast, map_apply, Int.cast_inj,
      funext_iff, isSignValued_int_iff_icc]
    exact ⟨fun ⟨hr, hc, hbox⟩ ↦ ⟨fun i j ↦ ⟨by exact_mod_cast (hbox i j).1,
        by exact_mod_cast (hbox i j).2⟩, hr, hc⟩,
      fun ⟨hbox, hr, hc⟩ ↦ ⟨hr, hc, fun i j ↦ ⟨by exact_mod_cast (hbox i j).1,
        by exact_mod_cast (hbox i j).2⟩⟩⟩

/-- Square convex-hull characterization of `𝒜^±(R, S)`: for any `R, S : Fin n → ℤ`, the convex
hull in `Matrix (Fin n) (Fin n) ℝ` of all `n × n` `{-1, 0, 1}`-matrices with row sums `R` and
column sums `S` equals the set of `n × n` real matrices with row sums `R`, column sums `S`, and
entries in `[-1, 1]`. -/
theorem convexHull_signValued_rowSum_colSum {n : ℕ} (R S : Fin n → ℤ) :
    convexHull ℝ {A : Matrix (Fin n) (Fin n) ℝ |
      ∃ B : Matrix (Fin n) (Fin n) ℤ,
        (IsSignValued B) ∧ B.rowSum = R ∧ B.colSum = S ∧ A = B.map (Int.cast : ℤ → ℝ)} =
    {A : Matrix (Fin n) (Fin n) ℝ |
      (∀ i, A.rowSum i = (R i : ℝ)) ∧ (∀ j, A.colSum j = (S j : ℝ)) ∧
        ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1} :=
  convexHull_signValued_rowSum_colSum_rect R S

end PoincareAndLineSumHull

/-! ### 2. Sign matrix polytope, standard simplex, dimension, Lemma 5.2, and Theorem 5.1 -/

section SignMatrixPolytopeAndExtreme

/-- The **sign matrix polytope** `𝒫_{m,n}`, defined as the convex hull in
`Matrix (Fin m) (Fin n) ℝ` of all `m × n` sign-restricted matrices cast to `ℝ`. -/
def signMatrixPolytope (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  convexHull ℝ {A : Matrix (Fin m) (Fin n) ℝ |
    ∃ B : Matrix (Fin m) (Fin n) ℤ, (IsSignRestricted B) ∧ A = B.map (Int.cast : ℤ → ℝ)}

theorem signMatrixPolytope_def (m n : ℕ) : signMatrixPolytope m n =
    convexHull ℝ {A : Matrix (Fin m) (Fin n) ℝ |
      ∃ B : Matrix (Fin m) (Fin n) ℤ, (IsSignRestricted B) ∧ A = B.map (Int.cast : ℤ → ℝ)} := rfl
/-- The sign matrix polytope `𝒫_{m,n}` is convex. -/
theorem convex_signMatrixPolytope (m n : ℕ) : Convex ℝ (signMatrixPolytope m n) :=
  convex_convexHull ℝ _
/-- Every `m × n` sign-restricted matrix cast to `ℝ` belongs to `signMatrixPolytope m n`. -/
theorem IsSignRestricted.mem_signMatrixPolytope {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    (hB : (IsSignRestricted B)) : B.map (Int.cast : ℤ → ℝ) ∈ signMatrixPolytope m n :=
  subset_convexHull ℝ _ ⟨B, hB, rfl⟩
/-- The zero `m × n` real matrix belongs to `signMatrixPolytope m n`. -/
theorem zero_mem_signMatrixPolytope (m n : ℕ) :
    (0 : Matrix (Fin m) (Fin n) ℝ) ∈ signMatrixPolytope m n := by
  have h0 : ((0 : Matrix (Fin m) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) = 0 := by ext; simp
  exact h0 ▸ isSignRestricted_zero.mem_signMatrixPolytope

/-- Every single-entry `{0, 1}` matrix unit `Matrix.single i j 1` is a subpermutation matrix. -/
theorem isSubpermutationMatrix_single_one {α β R : Type*} [DecidableEq α] [DecidableEq β]
    [Zero R] [One R] (i : α) (j : β) : (IsSubpermutationMatrix (Matrix.single i j (1 : R))) := by
  refine isSubpermutationMatrix_iff.mpr ⟨PEquiv.single i j, Matrix.ext fun i' j' ↦ ?_⟩
  rw [PEquiv.toMatrix_apply, Matrix.single_apply]
  rcases eq_or_ne i i' with rfl | hi
  · simp [PEquiv.single_apply]
  · rw [PEquiv.single_apply_of_ne hi]; simp [hi]
/-- Every integer matrix unit `Matrix.single i j 1` is sign-restricted. -/
theorem isSignRestricted_single_one {m n : ℕ} (i : Fin m) (j : Fin n) :
    (IsSignRestricted (Matrix.single i j (1 : ℤ))) :=
  (isSubpermutationMatrix_single_one i j).isSignRestricted
/-- Every real matrix unit `Matrix.single i j 1` belongs to `signMatrixPolytope m n`. -/
theorem single_one_mem_signMatrixPolytope {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix.single i j (1 : ℝ) ∈ signMatrixPolytope m n := by
  have hcast : (Matrix.single i j (1 : ℤ)).map (Int.cast : ℤ → ℝ) = Matrix.single i j (1 : ℝ) := by
    simpa using map_single i j (1 : ℤ) (Int.castAddHom ℝ)
  exact hcast ▸ (isSignRestricted_single_one i j).mem_signMatrixPolytope

/-- The convex hull of `{0} ∪ {E_{i,j} | i, j}` (the full-dimensional standard simplex in
`M_{m,n}`) is contained in `signMatrixPolytope m n`. -/
theorem convexHull_insert_zero_single_subset_signMatrixPolytope (m n : ℕ) :
    convexHull ℝ (insert (0 : Matrix (Fin m) (Fin n) ℝ)
      (Set.range fun p : Fin m × Fin n ↦ Matrix.single p.1 p.2 (1 : ℝ))) ⊆
      signMatrixPolytope m n := by
  refine convexHull_min ?_ (convex_signMatrixPolytope m n)
  rintro A (rfl | ⟨p, rfl⟩)
  · exact zero_mem_signMatrixPolytope m n
  · exact single_one_mem_signMatrixPolytope p.1 p.2

private lemma sum_smul_single_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ p : Fin m × Fin n, A p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ)) = A := by
  ext i j; rw [Matrix.sum_apply, Fintype.sum_prod_type, sum_eq_single i]
  · rw [sum_eq_single j]; · simp
    · intro _ _ hne; rw [Matrix.smul_apply, single_apply_of_col_ne _ _ hne, smul_zero]
    · simp
  · intro _ _ hne; refine sum_eq_zero fun _ _ ↦ ?_
    rw [Matrix.smul_apply, single_apply_of_row_ne hne, smul_zero]
  · simp

/-- Every nonnegative real `m × n` matrix whose entries sum to at most `1` (the full-dimensional
standard simplex `{A ≥ 0 | ∑_{i,j} A_{i,j} ≤ 1}` in `M_{m,n}`) belongs to `signMatrixPolytope m n`.
-/
theorem matrixStdSimplex_subset_signMatrixPolytope (m n : ℕ) :
    {A : Matrix (Fin m) (Fin n) ℝ | (∀ i j, 0 ≤ A i j) ∧ ∑ i, ∑ j, A i j ≤ 1} ⊆
      signMatrixPolytope m n := by
  rintro A ⟨hnn, hsum⟩
  refine convexHull_insert_zero_single_subset_signMatrixPolytope m n ?_
  let s : ℝ := ∑ p : Fin m × Fin n, A p.1 p.2
  have hs : s ≤ 1 := by simpa only [s, Fintype.sum_prod_type] using hsum
  let w : Option (Fin m × Fin n) → ℝ := fun o ↦ o.elim (1 - s) (fun p ↦ A p.1 p.2)
  let z : Option (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ := fun o ↦
    o.elim 0 (fun p ↦ Matrix.single p.1 p.2 1)
  have hw0 : ∀ o ∈ (univ : Finset (Option (Fin m × Fin n))), 0 ≤ w o := by
    rintro (_ | p) _; · exact sub_nonneg.mpr hs
    · exact hnn p.1 p.2
  have hw1 : ∑ o ∈ (univ : Finset (Option (Fin m × Fin n))), w o = 1 := by
    simp [w, s, Fintype.sum_option]
  have hz : ∀ o ∈ (univ : Finset (Option (Fin m × Fin n))), z o ∈
      insert (0 : Matrix (Fin m) (Fin n) ℝ)
        (Set.range fun p : Fin m × Fin n ↦ Matrix.single p.1 p.2 (1 : ℝ)) := by
    rintro (_ | p) _; · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨p, rfl⟩
  have hcm := univ.centerMass_mem_convexHull hw0 (by linarith) hz
  have heq : univ.centerMass w z = A := by
    rw [Finset.centerMass, hw1, inv_one, one_smul, Fintype.sum_option]
    simpa only [z, w, Option.elim_none, Option.elim_some, smul_zero, zero_add] using
      sum_smul_single_eq A
  exact heq ▸ hcm

/-- The `m * n` real matrix units `Matrix.single p.1 p.2 1` (`p : Fin m × Fin n`) are linearly
independent over `ℝ`. -/
theorem linearIndependent_single_one (m n : ℕ) :
    LinearIndependent ℝ (fun p : Fin m × Fin n ↦ Matrix.single p.1 p.2 (1 : ℝ)) := by
  have heq : (fun p : Fin m × Fin n ↦ Matrix.single p.1 p.2 (1 : ℝ)) =
      stdBasis ℝ (Fin m) (Fin n) := by ext; rw [stdBasis_eq_single]
  exact heq ▸ (stdBasis ℝ (Fin m) (Fin n)).linearIndependent

/-- The vector span of `signMatrixPolytope m n` is the entire matrix space
`Matrix (Fin m) (Fin n) ℝ`. -/
theorem vectorSpan_signMatrixPolytope (m n : ℕ) :
    vectorSpan ℝ (signMatrixPolytope m n) = ⊤ := by
  rw [eq_top_iff]; intro A _
  have hunit (p : Fin m × Fin n) :
      Matrix.single p.1 p.2 (1 : ℝ) ∈ vectorSpan ℝ (signMatrixPolytope m n) := by
    simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ
      (single_one_mem_signMatrixPolytope p.1 p.2) (zero_mem_signMatrixPolytope m n)
  rw [← sum_smul_single_eq A]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hunit p)

/-- The dimension (`Module.finrank ℝ ∘ vectorSpan ℝ`) of the sign matrix polytope
`signMatrixPolytope m n` equals `m * n` for all `m, n : ℕ`. -/
theorem finrank_vectorSpan_signMatrixPolytope (m n : ℕ) :
    Module.finrank ℝ (vectorSpan ℝ (signMatrixPolytope m n)) = m * n := by
  rw [vectorSpan_signMatrixPolytope, finrank_top, Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one]

/-- An integer vector `v : Fin n → ℤ` satisfies `IsAlternatingUnitFirstVec v` if it is nonzero,
every nonzero entry is `1` or `-1`, its first nonzero entry is `1`, and consecutive nonzero entries
alternate in sign (`a + b = 0`). -/
def IsAlternatingUnitFirstVec {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∃ hne : nonzeroVecEntries v ≠ [], (∀ x ∈ nonzeroVecEntries v, x = 1 ∨ x = -1) ∧
    (nonzeroVecEntries v).head hne = 1 ∧ (nonzeroVecEntries v).IsChain (fun a b ↦ a + b = 0)
theorem isAlternatingUnitFirstVec_def {n : ℕ} (v : Fin n → ℤ) :
    IsAlternatingUnitFirstVec v ↔ ∃ hne : nonzeroVecEntries v ≠ [],
      (∀ x ∈ nonzeroVecEntries v, x = 1 ∨ x = -1) ∧ (nonzeroVecEntries v).head hne = 1 ∧
      (nonzeroVecEntries v).IsChain (fun a b ↦ a + b = 0) := Iff.rfl
@[simp, grind =] theorem isAlternatingUnitFirstVec_iff {n : ℕ} {v : Fin n → ℤ} :
    IsAlternatingUnitFirstVec v ↔ ∃ hne : nonzeroVecEntries v ≠ [],
      (∀ x ∈ nonzeroVecEntries v, x = 1 ∨ x = -1) ∧ (nonzeroVecEntries v).head hne = 1 ∧
      (nonzeroVecEntries v).IsChain (fun a b ↦ a + b = 0) := Iff.rfl

private lemma list_alternating_prefix_aux (l : List ℤ)
    (hmem : ∀ x ∈ l, x = -1 ∨ x = 0 ∨ x = 1) :
    ((∀ k : ℕ, k ≤ l.length → (l.take k).sum = 0 ∨ (l.take k).sum = 1) ↔
      (∀ x ∈ l.filter (· ≠ 0), x = 1 ∨ x = -1) ∧
      ((l.filter (· ≠ 0)) = [] ∨ (l.filter (· ≠ 0)).head? = some 1) ∧
      (l.filter (· ≠ 0)).IsChain (fun a b ↦ a + b = 0)) ∧
    ((∀ k : ℕ, k ≤ l.length → (l.take k).sum = 0 ∨ (l.take k).sum = -1) ↔
      (∀ x ∈ l.filter (· ≠ 0), x = 1 ∨ x = -1) ∧
      ((l.filter (· ≠ 0)) = [] ∨ (l.filter (· ≠ 0)).head? = some (-1)) ∧
      (l.filter (· ≠ 0)).IsChain (fun a b ↦ a + b = 0)) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ih1, ih2⟩ := ih fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
    have take_forall (P : ℤ → Prop) :
        (∀ k : ℕ, k ≤ (a :: rest).length → P ((a :: rest).take k).sum) ↔
          P 0 ∧ ∀ k : ℕ, k ≤ rest.length → P (a + (rest.take k).sum) :=
      ⟨fun h ↦ ⟨by simpa using h 0 (Nat.zero_le _),
        fun k hk ↦ by simpa [List.take_succ_cons] using h (k + 1) (Nat.succ_le_succ hk)⟩,
       fun ⟨h0, hs⟩ k hk ↦ by
        cases k with
        | zero => simpa using h0
        | succ k => simpa [List.take_succ_cons] using hs k (Nat.le_of_succ_le_succ hk)⟩
    rcases hmem a List.mem_cons_self with rfl | rfl | rfl
    · have hf : ((-1 : ℤ) :: rest).filter (· ≠ 0) = -1 :: rest.filter (· ≠ 0) := rfl
      refine ⟨?_, ?_⟩
      · rw [take_forall (fun s ↦ s = 0 ∨ s = 1), hf]
        refine ⟨fun ⟨_, hs⟩ ↦ ?_, fun ⟨_, hhd, _⟩ ↦ ?_⟩
        · have h0 := hs 0 (Nat.zero_le _); simp at h0
        · simp at hhd
      · rw [take_forall (fun s ↦ s = 0 ∨ s = -1), hf, and_iff_right (Or.inl rfl)]
        have hstep : (∀ k : ℕ, k ≤ rest.length →
            -1 + (rest.take k).sum = 0 ∨ -1 + (rest.take k).sum = -1) ↔
            ∀ k : ℕ, k ≤ rest.length → (rest.take k).sum = 0 ∨ (rest.take k).sum = 1 :=
          forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by omega
        rw [hstep, ih1]
        set fl := rest.filter (· ≠ 0)
        rcases fl with _ | ⟨b, tl⟩
        · simp
        · simp only [List.mem_cons, forall_eq_or_imp, or_true, true_and, List.cons_ne_nil,
            List.head?_cons, Option.some.injEq, false_or, List.isChain_cons_cons]
          exact ⟨fun ⟨hb, hb1, hch⟩ ↦ ⟨hb, by omega, hch⟩,
            fun ⟨hb, h0, hch⟩ ↦ ⟨hb, by omega, hch⟩⟩
    · have hf : ((0 : ℤ) :: rest).filter (· ≠ 0) = rest.filter (· ≠ 0) := rfl
      rw [take_forall (fun s ↦ s = 0 ∨ s = 1), take_forall (fun s ↦ s = 0 ∨ s = -1), hf]
      simp only [zero_add, true_or, true_and]
      exact ⟨ih1, ih2⟩
    · have hf : ((1 : ℤ) :: rest).filter (· ≠ 0) = 1 :: rest.filter (· ≠ 0) := rfl
      refine ⟨?_, ?_⟩
      · rw [take_forall (fun s ↦ s = 0 ∨ s = 1), hf, and_iff_right (Or.inl rfl)]
        have hstep : (∀ k : ℕ, k ≤ rest.length →
            1 + (rest.take k).sum = 0 ∨ 1 + (rest.take k).sum = 1) ↔
            ∀ k : ℕ, k ≤ rest.length → (rest.take k).sum = 0 ∨ (rest.take k).sum = -1 :=
          forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by omega
        rw [hstep, ih2]
        set fl := rest.filter (· ≠ 0)
        rcases fl with _ | ⟨b, tl⟩
        · simp
        · simp only [List.mem_cons, forall_eq_or_imp, true_or, true_and, List.cons_ne_nil,
            List.head?_cons, Option.some.injEq, false_or, List.isChain_cons_cons]
          exact ⟨fun ⟨hb, hbm1, hch⟩ ↦ ⟨hb, by omega, hch⟩,
            fun ⟨hb, h0, hch⟩ ↦ ⟨hb, by omega, hch⟩⟩
      · rw [take_forall (fun s ↦ s = 0 ∨ s = -1), hf]
        refine ⟨fun ⟨_, hs⟩ ↦ ?_, fun ⟨_, hhd, _⟩ ↦ ?_⟩
        · have h0 := hs 0 (Nat.zero_le _); simp at h0
        · simp at hhd

private lemma sum_le_eq_take_ofFn_sum' {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    (∑ k : Fin n with k ≤ i, v k) = ((List.ofFn v).take (i.1 + 1)).sum := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, sum_filter, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [Fin.le_zero_iff, ite_true, Fin.succ_ne_zero, ite_false, sum_const_zero, add_zero,
        Fin.val_zero, zero_add, List.take_succ_cons, List.take_zero, List.sum_singleton]
    · simp only [Fin.zero_le, ite_true, Fin.succ_le_succ_iff, ← sum_filter, Fin.val_succ,
        List.take_succ_cons, List.sum_cons, ih (fun p ↦ v p.succ) i']

/-- Prefix-sum characterization of `IsAlternatingUnitFirstVec`: an integer vector `v : Fin n → ℤ`
belongs to the alternating `1`-first family iff `v ≠ 0` and every prefix sum `∑_{k ≤ i} v k` equals
`0` or `1`. -/
theorem isAlternatingUnitFirstVec_iff_prefixSum {n : ℕ} (v : Fin n → ℤ) :
    IsAlternatingUnitFirstVec v ↔
      v ≠ 0 ∧ ∀ i : Fin n,
        (∑ k : Fin n with k ≤ i, v k) = 0 ∨ (∑ k : Fin n with k ≤ i, v k) = 1 := by
  have hne_iff : nonzeroVecEntries v ≠ [] ↔ v ≠ 0 := by
    rw [ne_eq, ne_eq, not_iff_not, nonzeroVecEntries_def, List.filter_eq_nil_iff, funext_iff]
    simp [List.mem_ofFn]
  have hmem_of_nz : (∀ x ∈ nonzeroVecEntries v, x = 1 ∨ x = -1) →
      ∀ x ∈ List.ofFn v, x = -1 ∨ x = 0 ∨ x = 1 := by
    intro hnz x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    by_cases h0 : v i = 0
    · exact Or.inr (Or.inl h0)
    · have hmem : v i ∈ nonzeroVecEntries v := by
        rw [nonzeroVecEntries_def, List.mem_filter]
        exact ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, decide_eq_true h0⟩
      exact (hnz (v i) hmem).elim (Or.inr ∘ Or.inr) Or.inl
  have hmem_of_pref : (∀ i : Fin n,
        (∑ k : Fin n with k ≤ i, v k) = 0 ∨ (∑ k : Fin n with k ≤ i, v k) = 1) →
      ∀ x ∈ List.ofFn v, x = -1 ∨ x = 0 ∨ x = 1 := by
    intro hpref x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    let A : Matrix (Fin n) (Fin 1) ℤ := Matrix.of fun p _ ↦ v p
    exact isSignValued_iff.mp (isSignValued_of_partialColSum_eq_zero_or_one (A := A)
      fun p _ ↦ hpref p) i 0
  refine ⟨fun ⟨hne, hnz, hhd, hch⟩ ↦ ⟨hne_iff.mp hne, fun i ↦ ?_⟩, fun ⟨hv, hpref⟩ ↦ ?_⟩
  · have hhd? : (nonzeroVecEntries v).head? = some 1 := by
      rw [List.head?_eq_some_head hne, hhd]
    have hl := (list_alternating_prefix_aux (List.ofFn v) (hmem_of_nz hnz)).1.mpr
      ⟨by rwa [← nonzeroVecEntries_def], Or.inr (by rwa [← nonzeroVecEntries_def]),
        by rwa [← nonzeroVecEntries_def]⟩
    simpa only [sum_le_eq_take_ofFn_sum'] using
      hl (i.1 + 1) (by rw [List.length_ofFn]; exact Nat.succ_le_of_lt i.2)
  · have hne : nonzeroVecEntries v ≠ [] := hne_iff.mpr hv
    have htake : ∀ k : ℕ, k ≤ (List.ofFn v).length →
        ((List.ofFn v).take k).sum = 0 ∨ ((List.ofFn v).take k).sum = 1 := by
      intro k hk; rw [List.length_ofFn] at hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hsum := sum_le_eq_take_ofFn_sum' v ⟨k - 1, by omega⟩
        simp only [Nat.sub_add_cancel hkpos] at hsum
        exact hsum ▸ hpref ⟨k - 1, by omega⟩
    obtain ⟨hnz, hhd?, hch⟩ :=
      (list_alternating_prefix_aux (List.ofFn v) (hmem_of_pref hpref)).1.mp htake
    rw [← nonzeroVecEntries_def] at hnz hhd? hch
    have hhd : (nonzeroVecEntries v).head hne = 1 := by
      rcases hhd? with hnil | hs
      · exact absurd hnil hne
      · exact Option.some.inj ((List.head?_eq_some_head hne).symm.trans hs)
    exact ⟨hne, hnz, hhd, hch⟩

/-- The set `𝒳_n` (`alternatingUnitFirstVecs n`) of real casts of nonzero integer vectors of length
`n` whose nonzero entries lie in `{1, -1}`, start with `1`, and alternate in sign. -/
def alternatingUnitFirstVecs (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ v : Fin n → ℤ, IsAlternatingUnitFirstVec v ∧ x = fun i ↦ (v i : ℝ)}
theorem alternatingUnitFirstVecs_def (n : ℕ) : alternatingUnitFirstVecs n =
    {x : Fin n → ℝ | ∃ v : Fin n → ℤ, IsAlternatingUnitFirstVec v ∧ x = fun i ↦ (v i : ℝ)} := rfl
@[simp, grind =] theorem mem_alternatingUnitFirstVecs_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ alternatingUnitFirstVecs n ↔
      ∃ v : Fin n → ℤ, IsAlternatingUnitFirstVec v ∧ x = fun i ↦ (v i : ℝ) := Iff.rfl

private noncomputable def vecPrefixSumLinearEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.ofBijective
    ({ toFun := fun (v : Fin n → ℝ) ↦ Matrix.of fun i (_ : Fin 1) ↦ v i,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 1) ℝ)
    ⟨fun _ _ h ↦ funext fun i ↦ congrFun (congrFun h i) 0,
     fun A ↦ ⟨fun i ↦ A i 0, Matrix.ext fun i j ↦ by rw [Fin.eq_zero j]; rfl⟩⟩).trans
  ((cornerSumLinearEquiv ℝ n 1).trans (LinearEquiv.ofBijective
    ({ toFun := fun (A : Matrix (Fin n) (Fin 1) ℝ) i ↦ A i 0,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin n) (Fin 1) ℝ →ₗ[ℝ] (Fin n → ℝ))
    ⟨fun _ _ h ↦ Matrix.ext fun i j ↦ by rw [Fin.eq_zero j]; exact congrFun h i,
     fun v ↦ ⟨Matrix.of fun i _ ↦ v i, rfl⟩⟩))
private lemma vecPrefixSumLinearEquiv_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    vecPrefixSumLinearEquiv n x i = ∑ k : Fin n with k ≤ i, x k := by
  change (cornerSum (Matrix.of fun k (_ : Fin 1) ↦ x k)) i 0 = ∑ k : Fin n with k ≤ i, x k
  rw [cornerSum_apply]; simp

private lemma extremePoints_convexHull_of_prefixSum_zero_or_one {n : ℕ} {T : Set (Fin n → ℝ)}
    (hT : ∀ x ∈ T, ∀ i : Fin n,
      (∑ k : Fin n with k ≤ i, x k) = 0 ∨ (∑ k : Fin n with k ≤ i, x k) = 1) :
    Set.extremePoints ℝ (convexHull ℝ T) = T := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun x hxT ↦ ?_
  let L := vecPrefixSumLinearEquiv n
  let C : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  have hL_lin : IsLinearMap ℝ (⇑L) := L.toLinearMap.isLinear
  have hsub : L '' convexHull ℝ T ⊆ C := by
    rw [hL_lin.image_convexHull]
    refine convexHull_min ?_ (convex_pi fun _ _ ↦ convex_Icc 0 1)
    rintro _ ⟨y, hy, rfl⟩ i -
    rw [vecPrefixSumLinearEquiv_apply]
    rcases hT y hy i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hLx_extC : L x ∈ Set.extremePoints ℝ C := by
    rw [extremePoints_pi]
    intro i _
    rw [Set.extremePoints_Icc (zero_le_one' ℝ), vecPrefixSumLinearEquiv_apply]
    exact hT x hxT i
  have hLx_img : L x ∈ Set.extremePoints ℝ (L '' convexHull ℝ T) :=
    inter_extremePoints_subset_extremePoints_of_subset hsub
      ⟨⟨x, subset_convexHull ℝ T hxT, rfl⟩, hLx_extC⟩
  rw [← image_extremePoints L] at hLx_img
  rcases hLx_img with ⟨y, hy, hyx⟩
  exact L.injective hyx ▸ hy

/-- The extreme points of `convexHull ℝ (alternatingUnitFirstVecs n)` are precisely
`alternatingUnitFirstVecs n`. -/
theorem extremePoints_convexHull_alternatingUnitFirstVecs (n : ℕ) :
    Set.extremePoints ℝ (convexHull ℝ (alternatingUnitFirstVecs n)) =
      alternatingUnitFirstVecs n := by
  refine extremePoints_convexHull_of_prefixSum_zero_or_one ?_
  rintro x ⟨v, hv, rfl⟩ i
  rw [← Int.cast_sum]
  rcases ((isAlternatingUnitFirstVec_iff_prefixSum v).mp hv).2 i with h0 | h1
  · exact Or.inl (by simp [h0])
  · exact Or.inr (by simp [h1])

/-- Every vector in `alternatingUnitFirstVecs n` is an extreme point of the convex hull of
`alternatingUnitFirstVecs n`. -/
theorem mem_extremePoints_convexHull_alternatingUnitFirstVecs {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ alternatingUnitFirstVecs n) :
    x ∈ Set.extremePoints ℝ (convexHull ℝ (alternatingUnitFirstVecs n)) := by
  rwa [extremePoints_convexHull_alternatingUnitFirstVecs]

/-- The set of extreme points of `signMatrixPolytope m n` (`𝒫_{m,n}`) equals the set `𝒮_{m,n}` of
all `m × n` sign-restricted matrices cast to `ℝ`. -/
theorem extremePoints_signMatrixPolytope (m n : ℕ) :
    Set.extremePoints ℝ (signMatrixPolytope m n) =
      {A : Matrix (Fin m) (Fin n) ℝ |
        ∃ B : Matrix (Fin m) (Fin n) ℤ, (IsSignRestricted B) ∧ A = B.map (Int.cast : ℤ → ℝ)} := by
  let S_set : Set (Matrix (Fin m) (Fin n) ℝ) :=
    {A | ∃ B : Matrix (Fin m) (Fin n) ℤ, (IsSignRestricted B) ∧ A = B.map (Int.cast : ℤ → ℝ)}
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨B, hB, rfl⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨hB.mem_signMatrixPolytope, fun X hX Y hY hseg ↦ Matrix.ext fun i j ↦ ?_⟩
  let colProj : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun M p ↦ M p j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcol_ext : Set.extremePoints ℝ (colProj '' signMatrixPolytope m n) = colProj '' S_set := by
    rw [signMatrixPolytope_def, colProj.image_convexHull]
    refine extremePoints_convexHull_of_prefixSum_zero_or_one ?_
    rintro _ ⟨_, ⟨B', hB', rfl⟩, rfl⟩ p
    change (partialColSum (B'.map (Int.cast : ℤ → ℝ))) p j = 0 ∨
      (partialColSum (B'.map (Int.cast : ℤ → ℝ))) p j = 1
    rw [partialColSum_map_intCast]
    rcases hB'.partialColSum_eq_zero_or_one p j with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])
  have hmem_ext : colProj (B.map (Int.cast : ℤ → ℝ)) ∈
      Set.extremePoints ℝ (colProj '' signMatrixPolytope m n) := by
    rw [hcol_ext]; exact ⟨B.map (Int.cast : ℤ → ℝ), ⟨B, hB, rfl⟩, rfl⟩
  have hseg_img : colProj (B.map (Int.cast : ℤ → ℝ)) ∈ openSegment ℝ (colProj X) (colProj Y) := by
    change colProj.toAffineMap (B.map (Int.cast : ℤ → ℝ)) ∈
      openSegment ℝ (colProj.toAffineMap X) (colProj.toAffineMap Y)
    rw [← image_openSegment]
    exact ⟨B.map (Int.cast : ℤ → ℝ), hseg, rfl⟩
  exact congrFun ((mem_extremePoints_iff_left.mp hmem_ext).2
    (colProj X) ⟨X, hX, rfl⟩ (colProj Y) ⟨Y, hY, rfl⟩ hseg_img) i

end SignMatrixPolytopeAndExtreme

/-! ### 3. Sum-majorized matrices, errata disproof, and repaired Theorem 5.3 -/

section SumMajorized

/-- An `n × n` matrix `A` over a preordered additive commutative monoid is **sum-majorized** by `B`
(`IsSumMajorized B A`) if all partial row sums and partial column sums of `A` lie in `[0, B i j]`
and the full row and column sums of `A` match the last column and last row of `B`. -/
def IsSumMajorized {n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    (B A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j, 0 ≤ (partialRowSum A) i j ∧ (partialRowSum A) i j ≤ B i j) ∧
  (∀ i j, 0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ B i j) ∧
  (∀ i : Fin n, A.rowSum i =
    B i ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) zero_lt_one⟩) ∧
  ∀ j : Fin n, A.colSum j =
    B ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) j.2) zero_lt_one⟩ j
theorem isSumMajorized_def {n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    (B A : Matrix (Fin n) (Fin n) R) : IsSumMajorized B A ↔
      (∀ i j, 0 ≤ (partialRowSum A) i j ∧ (partialRowSum A) i j ≤ B i j) ∧
      (∀ i j, 0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ B i j) ∧
      (∀ i : Fin n, A.rowSum i =
        B i ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) zero_lt_one⟩) ∧
      ∀ j : Fin n, A.colSum j =
        B ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) j.2) zero_lt_one⟩ j := Iff.rfl
@[simp, grind =] theorem isSumMajorized_iff {n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    {B A : Matrix (Fin n) (Fin n) R} : IsSumMajorized B A ↔
      (∀ i j, 0 ≤ (partialRowSum A) i j ∧ (partialRowSum A) i j ≤ B i j) ∧
      (∀ i j, 0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ B i j) ∧
      (∀ i : Fin n, A.rowSum i =
        B i ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) zero_lt_one⟩) ∧
      ∀ j : Fin n, A.colSum j =
        B ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) j.2) zero_lt_one⟩ j := Iff.rfl

/-- An `n × n` integer matrix `A` is sum-majorized by the all-ones matrix `J` if and only if `A` is
an alternating sign matrix. -/
theorem isSumMajorized_ones_iff_isAlternatingSign {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsSumMajorized (Matrix.of fun _ _ ↦ 1) A ↔ A.IsAlternatingSign := by
  rw [isSumMajorized_iff, isAlternatingSign_iff]
  have hrow01 : (∀ i j, 0 ≤ (partialRowSum A) i j ∧ (partialRowSum A) i j ≤ 1) ↔
      ∀ i j, (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨
        (∑ j' : Fin n with j' ≤ j, A i j') = 1 := by
    simp only [← partialRowSum_apply]
    exact ⟨fun h i j ↦ by have := h i j; omega,
      fun h i j ↦ by rcases h i j with h0 | h1 <;> omega⟩
  have hcol01 : (∀ i j, 0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ 1) ↔
      ∀ i j, (∑ i' : Fin n with i' ≤ i, A i' j) = 0 ∨
        (∑ i' : Fin n with i' ≤ i, A i' j) = 1 := by
    simp only [← partialColSum_apply]
    exact ⟨fun h i j ↦ by have := h i j; omega,
      fun h i j ↦ by rcases h i j with h0 | h1 <;> omega⟩
  simp only [of_apply, hrow01, hcol01, rowSum_apply, colSum_apply]
  exact ⟨fun ⟨hrp, hcp, hr, hc⟩ ↦
      ⟨isSignValued_iff.mp (isSignValued_of_partialColSum_eq_zero_or_one (A := A) hcp),
       hrp, hcp, hr, hc⟩,
    fun ⟨_, hrp, hcp, hr, hc⟩ ↦ ⟨hrp, hcp, hr, hc⟩⟩

/-- For the `1 × 1` nonnegative real matrix `B = [[1/2]]`, every entry of `B` is nonnegative, `B`
satisfies `IsSumMajorized B B`, and no integer matrix is sum-majorized by `B`, so the convex hull
of integral matrices sum-majorized by `B` (`∅`) does not equal `{A | IsSumMajorized B A}`
(`{B}`). -/
theorem convexHull_isSumMajorized_half_fin_one_ne :
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
    (∀ i j, 0 ≤ B i j) ∧
      convexHull ℝ {A : Matrix (Fin 1) (Fin 1) ℝ |
        ∃ M : Matrix (Fin 1) (Fin 1) ℤ,
          IsSumMajorized B (M.map (Int.cast : ℤ → ℝ)) ∧ A = M.map (Int.cast : ℤ → ℝ)} = ∅ ∧
      B ∈ {A : Matrix (Fin 1) (Fin 1) ℝ | IsSumMajorized B A} ∧
      convexHull ℝ {A : Matrix (Fin 1) (Fin 1) ℝ |
        ∃ M : Matrix (Fin 1) (Fin 1) ℤ,
          IsSumMajorized B (M.map (Int.cast : ℤ → ℝ)) ∧ A = M.map (Int.cast : ℤ → ℝ)} ≠
        {A : Matrix (Fin 1) (Fin 1) ℝ | IsSumMajorized B A} := by
  intro B
  let S_int : Set (Matrix (Fin 1) (Fin 1) ℝ) := {A | ∃ M : Matrix (Fin 1) (Fin 1) ℤ,
    IsSumMajorized B (M.map (Int.cast : ℤ → ℝ)) ∧ A = M.map (Int.cast : ℤ → ℝ)}
  have hBnn : ∀ i j : Fin 1, 0 ≤ B i j := fun i j ↦ by fin_cases i; fin_cases j; simp [B]
  have hemp : S_int = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨M, hM, _⟩ ↦ by
    have hr := (isSumMajorized_iff.mp hM).2.2.1 0
    rw [rowSum_map_intCast, rowSum_apply, Fin.sum_univ_one] at hr
    have hval : (M 0 0 : ℝ) = 1 / 2 := by simpa [B] using hr
    have h2 : ((2 * M 0 0 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h2' : 2 * M 0 0 = 1 := Int.cast_injective h2
    omega
  have hhull : convexHull ℝ S_int = ∅ := by rw [hemp, convexHull_empty]
  have hBmem : B ∈ {A : Matrix (Fin 1) (Fin 1) ℝ | IsSumMajorized B A} := by
    rw [Set.mem_ofPred_eq, isSumMajorized_iff]
    exact ⟨fun i j ↦ by fin_cases i; fin_cases j; simp [B, partialRowSum_zero],
      fun i j ↦ by fin_cases i; fin_cases j; simp [B, partialColSum_zero],
      fun i ↦ by fin_cases i; simp [B, rowSum_apply],
      fun j ↦ by fin_cases j; simp [B, colSum_apply]⟩
  exact ⟨hBnn, hhull, hBmem, fun heq ↦ Set.notMem_empty B (hhull ▸ heq ▸ hBmem)⟩

/-- Existential counterexample refuting the non-integral real `B ≥ 0` version of sum-majorized
convex-hull exactness on `Fin 1`. -/
theorem exists_nonneg_real_convexHull_isSumMajorized_ne :
    ∃ B : Matrix (Fin 1) (Fin 1) ℝ, (∀ i j, 0 ≤ B i j) ∧
      convexHull ℝ {A : Matrix (Fin 1) (Fin 1) ℝ |
        ∃ M : Matrix (Fin 1) (Fin 1) ℤ,
          IsSumMajorized B (M.map (Int.cast : ℤ → ℝ)) ∧ A = M.map (Int.cast : ℤ → ℝ)} ≠
        {A : Matrix (Fin 1) (Fin 1) ℝ | IsSumMajorized B A} :=
  ⟨Matrix.of ![![(1 / 2 : ℝ)]], convexHull_isSumMajorized_half_fin_one_ne.1,
    convexHull_isSumMajorized_half_fin_one_ne.2.2.2⟩

private def cornerSumPiEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] (Fin m × Fin n → ℝ) :=
  (cornerSumLinearEquiv ℝ m n).trans (matrixEquivPi ℝ m n)
private lemma cornerSumPiEquiv_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m × Fin n) : cornerSumPiEquiv m n A p = (cornerSum A) p.1 p.2 := rfl

private lemma cornerSumPiEquiv_mem_intPoints_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    cornerSumPiEquiv m n A ∈ intPoints (Fin m × Fin n) ↔
      ∃ M : Matrix (Fin m) (Fin n) ℤ, A = M.map (Int.cast : ℤ → ℝ) := by
  change matrixEquivPi ℝ m n (cornerSum A) ∈ intPoints (Fin m × Fin n) ↔ _
  rw [matrixEquivPi_mem_intPoints_iff]
  refine ⟨fun ⟨Z, hZ⟩ ↦ ⟨(cornerSumInv Z), ?_⟩, fun ⟨M, hM⟩ ↦ ⟨(cornerSum M), ?_⟩⟩
  · rw [← cornerSumInv_cornerSum A, hZ, cornerSumInv_map_intCast]
  · rw [hM, cornerSum_map_intCast]

private def gridRowEndpoints {m n : ℕ} (r : (Fin m × Fin n) ⊕ (Fin m × Fin n)) :
    Option (Fin m × Fin n) × Option (Fin m × Fin n) :=
  match r with
  | Sum.inl (i, j) =>
    (some (i, j), if hi : 0 < i.1 then
      some (⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩, j) else none)
  | Sum.inr (i, j) =>
    (some (i, j), if hj : 0 < j.1 then
      some (i, ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩) else none)

private def gridDiffMatrix (m n : ℕ) :
    Matrix ((Fin m × Fin n) ⊕ (Fin m × Fin n)) (Fin m × Fin n) ℤ :=
  Matrix.of fun r p ↦
    (if (gridRowEndpoints r).1 = some p then 1 else 0) -
      (if (gridRowEndpoints r).2 = some p then 1 else 0)

private lemma isTotallyUnimodular_gridDiffMatrix (m n : ℕ) :
    (gridDiffMatrix m n).IsTotallyUnimodular :=
  isTotallyUnimodular_of_row_option_diff fun r ↦
    ⟨(gridRowEndpoints r).1, (gridRowEndpoints r).2, fun _ ↦ rfl⟩

private lemma sum_opt_eq {m n : ℕ} (o : Option (Fin m × Fin n)) (x : Fin m × Fin n → ℝ) :
    (∑ p : Fin m × Fin n, (if o = some p then (1 : ℝ) else 0) * x p) = o.elim 0 x := by
  cases o with
  | none => simp
  | some q =>
    rw [Option.elim_some, sum_eq_single q]; · simp
    · intro p _ hne; simp [Ne.symm hne]
    · simp

private lemma gridDiffMatrix_mulVec_cornerSumPiEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : (Fin m × Fin n) ⊕ (Fin m × Fin n)) :
    ((gridDiffMatrix m n).map (Int.cast : ℤ → ℝ) *ᵥ cornerSumPiEquiv m n A) r =
      match r with
      | Sum.inl (i, j) => (partialRowSum A) i j
      | Sum.inr (i, j) => (partialColSum A) i j := by
  simp only [mulVec, dotProduct, gridDiffMatrix, map_apply, of_apply, Int.cast_sub, sub_mul,
    sum_sub_distrib, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero, sum_opt_eq]
  rcases r with ⟨i, j⟩ | ⟨i, j⟩
  · dsimp only; rw [partialRowSum_eq_cornerSum_sub]
    by_cases hi : 0 < i.1 <;> simp [gridRowEndpoints, hi, cornerSumPiEquiv_apply]
  · dsimp only; rw [partialColSum_eq_cornerSum_sub]
    by_cases hj : 0 < j.1 <;> simp [gridRowEndpoints, hj, cornerSumPiEquiv_apply]

/-- **Repaired integral sum-majorization polytope theorem.** For every `n × n` nonnegative integer
matrix `B` (`∀ i j, 0 ≤ B i j`), the convex hull in `Matrix (Fin n) (Fin n) ℝ` of all `n × n`
integer matrices sum-majorized by `B` equals the set of `n × n` real matrices sum-majorized by
`B.map Int.cast`. -/
theorem convexHull_isSumMajorized_int {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : ∀ i j, 0 ≤ B i j) :
    convexHull ℝ {A : Matrix (Fin n) (Fin n) ℝ |
      ∃ M : Matrix (Fin n) (Fin n) ℤ, IsSumMajorized B M ∧ A = M.map (Int.cast : ℤ → ℝ)} =
    {A : Matrix (Fin n) (Fin n) ℝ | IsSumMajorized (B.map (Int.cast : ℤ → ℝ)) A} := by
  have hB_real (i j : Fin n) : (0 : ℝ) ≤ (B i j : ℝ) := intCast_nonneg_real_iff.mpr (hB i j)
  let ℓ : Fin n × Fin n → ℤ := fun _ ↦ 0
  let u : Fin n × Fin n → ℤ := fun p ↦ ∑ q : Fin n, B q p.2
  let b₁ : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℤ := fun r ↦
    match r with
    | Sum.inl (i, j) => if j.1 = n - 1 then B i j else 0
    | Sum.inr (i, j) => if i.1 = n - 1 then B i j else 0
  let b₂ : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℤ := Sum.elim (fun p ↦ B p.1 p.2) (fun p ↦ B p.1 p.2)
  let P_vec : Set (Fin n × Fin n → ℝ) :=
    {x | (fun p ↦ (ℓ p : ℝ)) ≤ x ∧ x ≤ (fun p ↦ (u p : ℝ)) ∧
      (fun r ↦ (b₁ r : ℝ)) ≤ (gridDiffMatrix n n).map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      (gridDiffMatrix n n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun r ↦ (b₂ r : ℝ))}
  refine convexHull_eq_of_integerHull_eq (cornerSumPiEquiv n n) cornerSumPiEquiv_mem_intPoints_iff
    (P_vec := P_vec) (fun A ↦ ?_) (fun M ↦ ?_)
    ((isTotallyUnimodular_gridDiffMatrix n n).integerHull_box_inter_eq ℓ u b₁ b₂)
  · simp only [Set.mem_ofPred_eq, isSumMajorized_iff, map_apply, P_vec, Pi.le_def, Prod.forall,
      Sum.forall, gridDiffMatrix_mulVec_cornerSumPiEquiv, cornerSumPiEquiv_apply, ℓ, u, b₁, b₂,
      Sum.elim_inl, Sum.elim_inr, Int.cast_zero, Int.cast_sum]
    refine ⟨fun ⟨hrp, hcp, hr, hc⟩ ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_,
        ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩,
        ⟨fun i j ↦ (hrp i j).2, fun i j ↦ (hcp i j).2⟩⟩,
      fun ⟨_, _, ⟨hlo_r, hlo_c⟩, ⟨hhi_r, hhi_c⟩⟩ ↦
        ⟨fun i j ↦ ⟨?_, hhi_r i j⟩, fun i j ↦ ⟨?_, hhi_c i j⟩, fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · rw [cornerSum_eq_sum_partialRowSum]; exact sum_nonneg fun p _ ↦ (hrp p j).1
    · rw [cornerSum_eq_sum_partialRowSum]
      exact (sum_le_sum fun p _ ↦ (hrp p j).2).trans
        (sum_le_univ_sum_of_nonneg fun p ↦ hB_real p j)
    · split_ifs with hj
      · have hj_eq : j = ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) zero_lt_one⟩ :=
          Fin.ext hj
        rw [partialRowSum_eq_rowSum_of_forall_le A i fun q ↦ Fin.le_def.mpr (by omega), hr i, hj_eq]
      · simpa using (hrp i j).1
    · split_ifs with hi
      · have hi_eq : i = ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) j.2) zero_lt_one⟩ :=
          Fin.ext hi
        rw [partialColSum_eq_colSum_of_forall_le A (fun p ↦ Fin.le_def.mpr (by omega)) j,
          hc j, hi_eq]
      · simpa using (hcp i j).1
    · have h := hlo_r i j; split_ifs at h
      · exact le_trans (hB_real i j) h
      · simpa using h
    · have h := hlo_c i j; split_ifs at h
      · exact le_trans (hB_real i j) h
      · simpa using h
    · let jlast : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) zero_lt_one⟩
      have hpr : (partialRowSum A) i jlast = A.rowSum i :=
        partialRowSum_eq_rowSum_of_forall_le A i fun q ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt q.2)
      have h1 := hlo_r i jlast; have h2 := hhi_r i jlast
      simp only [jlast, ↓reduceIte] at h1; rw [hpr] at h1 h2; exact le_antisymm h2 h1
    · let ilast : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) j.2) zero_lt_one⟩
      have hpc : (partialColSum A) ilast j = A.colSum j :=
        partialColSum_eq_colSum_of_forall_le A
          (fun p ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt p.2)) j
      have h1 := hlo_c ilast j; have h2 := hhi_c ilast j
      simp only [ilast, ↓reduceIte] at h1; rw [hpc] at h1 h2; exact le_antisymm h2 h1
  · simp only [Set.mem_ofPred_eq, isSumMajorized_iff, partialRowSum_map_intCast,
      partialColSum_map_intCast, rowSum_map_intCast, colSum_map_intCast, map_apply,
      intCast_nonneg_real_iff, Int.cast_le, Int.cast_inj]

/-- Alternating sign matrix polytope corollary (`B = J`): the convex hull of all `n × n`
alternating sign matrices equals `{A : Matrix (Fin n) (Fin n) ℝ | IsSumMajorized 1 A}`. -/
theorem convexHull_isAlternatingSign (n : ℕ) :
    convexHull ℝ {A : Matrix (Fin n) (Fin n) ℝ |
      ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsAlternatingSign ∧ A = M.map (Int.cast : ℤ → ℝ)} =
    {A : Matrix (Fin n) (Fin n) ℝ | IsSumMajorized (Matrix.of fun _ _ ↦ 1) A} := by
  have hB : ∀ i j : Fin n, 0 ≤ (Matrix.of fun _ _ ↦ (1 : ℤ)) i j := fun _ _ ↦ zero_le_one
  have heq := convexHull_isSumMajorized_int hB
  simp only [isSumMajorized_ones_iff_isAlternatingSign] at heq
  have hmap : (Matrix.of fun (_ : Fin n) (_ : Fin n) ↦ (1 : ℤ)).map (Int.cast : ℤ → ℝ) =
      Matrix.of fun _ _ ↦ 1 := by ext; simp
  rwa [hmap] at heq

end SumMajorized

/-! ### 4. `c`-sign-restricted matrices and Theorem 5.4 (`c`-SRM polytope) -/

section CSignMatrixPolytope

/-- An `m × n` integer matrix `A` is **`c`-sign-restricted** (`IsCSignRestricted c A`) for `c : ℕ`
if every partial row sum is nonnegative, every partial column sum lies in `[0, 1]`, and every full
row sum is at most `c`. -/
def IsCSignRestricted {m n : ℕ} (c : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (∀ i j, 0 ≤ (partialRowSum A) i j) ∧
  (∀ i j, 0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ 1) ∧ ∀ i, A.rowSum i ≤ (c : ℤ)
theorem isCSignRestricted_def {m n : ℕ} (c : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    IsCSignRestricted c A ↔ (∀ i j, 0 ≤ (partialRowSum A) i j) ∧
      (∀ i j, 0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ 1) ∧
      ∀ i, A.rowSum i ≤ (c : ℤ) := Iff.rfl
@[simp, grind =] theorem isCSignRestricted_iff {m n : ℕ} {c : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    IsCSignRestricted c A ↔ (∀ i j, 0 ≤ (partialRowSum A) i j) ∧
      (∀ i j, 0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ 1) ∧
      ∀ i, A.rowSum i ≤ (c : ℤ) := Iff.rfl

/-- Computable decidability of `IsCSignRestricted`. -/
instance instDecidableIsCSignRestricted {m n : ℕ} (c : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsCSignRestricted c A) :=
  have : ∀ i : Fin m, Decidable (∀ j : Fin n, 0 ≤ (partialRowSum A) i j) := fun _ ↦ inferInstance
  have : ∀ i : Fin m, Decidable (∀ j : Fin n,
      0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ 1) := fun _ ↦ inferInstance
  decidable_of_iff _ isCSignRestricted_iff.symm

/-- Every `c`-sign-restricted matrix is sign-restricted. -/
theorem IsCSignRestricted.isSignRestricted {m n : ℕ} {c : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsCSignRestricted c A) : (IsSignRestricted A) :=
  (isSignRestricted_iff_partialSums A).mpr ⟨hA.2.1, hA.1⟩

/-- `A` is `c`-sign-restricted if and only if `A` is sign-restricted and all row sums are `≤ c`. -/
theorem isCSignRestricted_iff_isSignRestricted_and_rowSum_le {m n : ℕ} (c : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    IsCSignRestricted c A ↔ (IsSignRestricted A) ∧ ∀ i, A.rowSum i ≤ (c : ℤ) := by
  rw [isCSignRestricted_iff, isSignRestricted_iff_partialSums]; tauto

/-- When `n ≤ c`, an `m × n` matrix is `c`-sign-restricted if and only if it is sign-restricted. -/
theorem isCSignRestricted_iff_of_cols_le {m n c : ℕ} (hc : n ≤ c)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    IsCSignRestricted c A ↔ (IsSignRestricted A) := by
  rw [isCSignRestricted_iff_isSignRestricted_and_rowSum_le]
  exact ⟨And.left, fun hA ↦ ⟨hA, fun i ↦ le_trans (hA.rowSum_le_cols i) (Nat.cast_le.mpr hc)⟩⟩

/-- The **`c`-SRM polytope** `𝒫^c_{m,n}`, defined as the convex hull in
`Matrix (Fin m) (Fin n) ℝ` of all `m × n` `c`-sign-restricted matrices cast to `ℝ`. -/
def cSignMatrixPolytope (c m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  convexHull ℝ {A : Matrix (Fin m) (Fin n) ℝ |
    ∃ B : Matrix (Fin m) (Fin n) ℤ, IsCSignRestricted c B ∧ A = B.map (Int.cast : ℤ → ℝ)}
theorem cSignMatrixPolytope_def (c m n : ℕ) : cSignMatrixPolytope c m n =
    convexHull ℝ {A : Matrix (Fin m) (Fin n) ℝ |
      ∃ B : Matrix (Fin m) (Fin n) ℤ, IsCSignRestricted c B ∧ A = B.map (Int.cast : ℤ → ℝ)} := rfl
/-- `cSignMatrixPolytope c m n` is convex. -/
theorem convex_cSignMatrixPolytope (c m n : ℕ) : Convex ℝ (cSignMatrixPolytope c m n) :=
  convex_convexHull ℝ _
/-- Every `c`-sign-restricted matrix cast to `ℝ` belongs to `cSignMatrixPolytope c m n`. -/
theorem IsCSignRestricted.mem_cSignMatrixPolytope {m n c : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    (hB : IsCSignRestricted c B) : B.map (Int.cast : ℤ → ℝ) ∈ cSignMatrixPolytope c m n :=
  subset_convexHull ℝ _ ⟨B, hB, rfl⟩
/-- `cSignMatrixPolytope c m n` is always contained in `signMatrixPolytope m n`. -/
theorem cSignMatrixPolytope_subset_signMatrixPolytope (c m n : ℕ) :
    cSignMatrixPolytope c m n ⊆ signMatrixPolytope m n :=
  convexHull_mono fun _ ⟨B, hB, hAB⟩ ↦ ⟨B, hB.isSignRestricted, hAB⟩
/-- When `n ≤ c`, `cSignMatrixPolytope c m n` coincides with `signMatrixPolytope m n`. -/
theorem cSignMatrixPolytope_eq_signMatrixPolytope_of_cols_le {c m n : ℕ} (hc : n ≤ c) :
    cSignMatrixPolytope c m n = signMatrixPolytope m n := by
  simp only [cSignMatrixPolytope_def, signMatrixPolytope_def, isCSignRestricted_iff_of_cols_le hc]

/-- **Linear inequality description of the `c`-SRM polytope `𝒫^c_{m,n}`.** For any `c, m, n : ℕ`,
`cSignMatrixPolytope c m n` equals the set of real `m × n` matrices with nonnegative partial row
sums, partial column sums in `[0, 1]`, and full row sums at most `c`. -/
theorem cSignMatrixPolytope_eq_linear_system (c m n : ℕ) :
    cSignMatrixPolytope c m n =
      {A : Matrix (Fin m) (Fin n) ℝ |
        (∀ i j, 0 ≤ (partialRowSum A) i j) ∧
        (∀ i j, 0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ 1) ∧
        ∀ i, A.rowSum i ≤ (c : ℝ)} := by
  rcases n with _ | n
  · refine Set.Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨B, hB, rfl⟩
        obtain ⟨_, _, hr⟩ := isCSignRestricted_iff.mp hB
        exact ⟨fun _ j ↦ j.elim0, fun _ j ↦ j.elim0,
          fun i ↦ by rw [rowSum_map_intCast]; exact_mod_cast hr i⟩
      · intro A₁ h₁ A₂ _ a b _ _ hab
        have hsub : A₁ = A₂ := Matrix.ext fun _ j ↦ j.elim0
        subst hsub
        have hlin : a • A₁ + b • A₁ = A₁ := by rw [← add_smul, hab, one_smul]
        rwa [hlin]
    · intro A _
      have hA0 : A = (0 : Matrix (Fin m) (Fin 0) ℤ).map (Int.cast : ℤ → ℝ) :=
        Matrix.ext fun _ j ↦ j.elim0
      rw [hA0]
      exact IsCSignRestricted.mem_cSignMatrixPolytope
        ⟨fun _ j ↦ j.elim0, fun _ j ↦ j.elim0, fun i ↦ by simp [rowSum_apply]⟩
  · let N_col : ℤ := (n + 1 : ℤ)
    let ℓ : Fin m × Fin (n + 1) → ℤ := fun _ ↦ 0
    let u : Fin m × Fin (n + 1) → ℤ := fun _ ↦ N_col
    let b₁ : (Fin m × Fin (n + 1)) ⊕ (Fin m × Fin (n + 1)) → ℤ := fun _ ↦ 0
    let b₂ : (Fin m × Fin (n + 1)) ⊕ (Fin m × Fin (n + 1)) → ℤ :=
      Sum.elim (fun p ↦ if p.2 = Fin.last n then (c : ℤ) else N_col) (fun _ ↦ 1)
    let P_vec : Set (Fin m × Fin (n + 1) → ℝ) :=
      {x | (fun p ↦ (ℓ p : ℝ)) ≤ x ∧ x ≤ (fun p ↦ (u p : ℝ)) ∧
        (fun r ↦ (b₁ r : ℝ)) ≤ (gridDiffMatrix m (n + 1)).map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        (gridDiffMatrix m (n + 1)).map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun r ↦ (b₂ r : ℝ))}
    rw [cSignMatrixPolytope_def]
    refine convexHull_eq_of_integerHull_eq (cornerSumPiEquiv m (n + 1))
      cornerSumPiEquiv_mem_intPoints_iff (P_vec := P_vec) (fun A ↦ ?_) (fun B ↦ ?_)
      ((isTotallyUnimodular_gridDiffMatrix m (n + 1)).integerHull_box_inter_eq ℓ u b₁ b₂)
    · simp only [Set.mem_ofPred_eq, P_vec, Pi.le_def, Prod.forall, Sum.forall,
        gridDiffMatrix_mulVec_cornerSumPiEquiv, cornerSumPiEquiv_apply, ℓ, u, b₁, b₂,
        Sum.elim_inl, Sum.elim_inr, Int.cast_zero, Int.cast_one]
      refine ⟨fun ⟨hrp, hcp, hr⟩ ↦ ?_,
        fun ⟨_, _, ⟨hlo_r, hlo_c⟩, ⟨hhi_r, hhi_c⟩⟩ ↦
          ⟨hlo_r, fun i j ↦ ⟨hlo_c i j, hhi_c i j⟩, fun i ↦ ?_⟩⟩
      · have hcs_nn (i : Fin m) (j : Fin (n + 1)) : 0 ≤ (cornerSum A) i j := by
          rw [cornerSum_eq_sum_partialRowSum]; exact sum_nonneg fun p _ ↦ hrp p j
        have hcs_le (i : Fin m) (j : Fin (n + 1)) : (cornerSum A) i j ≤ (N_col : ℝ) := by
          rw [cornerSum_eq_sum_partialColSum]
          calc ∑ q : Fin (n + 1) with q ≤ j, (partialColSum A) i q
              ≤ ∑ _q : Fin (n + 1) with _q ≤ j, (1 : ℝ) := sum_le_sum fun q _ ↦ (hcp i q).2
            _ ≤ ∑ _q : Fin (n + 1), (1 : ℝ) := sum_le_univ_sum_of_nonneg fun _ ↦ zero_le_one
            _ = (N_col : ℝ) := by simp [N_col]
        refine ⟨hcs_nn, hcs_le, ⟨hrp, fun i j ↦ (hcp i j).1⟩, ⟨fun i j ↦ ?_, fun i j ↦ (hcp i j).2⟩⟩
        split_ifs with hj
        · subst hj; simpa only [partialRowSum_last_eq_rowSum, Int.cast_natCast] using hr i
        · rw [partialRowSum_eq_cornerSum_sub]
          have hsub_nn : 0 ≤ (if hi : 0 < i.1 then
              (cornerSum A) ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j else 0) := by
            split_ifs with hi; · exact hcs_nn _ j
            · exact le_rfl
          linarith [hcs_le i j]
      · simpa only [↓reduceIte, partialRowSum_last_eq_rowSum, Int.cast_natCast] using
          hhi_r i (Fin.last n)
    · simp only [Set.mem_ofPred_eq, isCSignRestricted_iff, partialRowSum_map_intCast,
        partialColSum_map_intCast, rowSum_map_intCast, intCast_nonneg_real_iff,
        intCast_le_one_real_iff, intCast_le_natCast_real_iff]

/-- Specialization of `cSignMatrixPolytope_eq_linear_system` at `c = n` (Solhjem–Striker inequality
description): `signMatrixPolytope m n` equals the set of real `m × n` matrices with nonnegative
partial row sums and partial column sums in `[0, 1]`. -/
theorem signMatrixPolytope_eq_linear_system (m n : ℕ) :
    signMatrixPolytope m n =
      {A : Matrix (Fin m) (Fin n) ℝ |
        (∀ i j, 0 ≤ (partialRowSum A) i j) ∧
        ∀ i j, 0 ≤ (partialColSum A) i j ∧ (partialColSum A) i j ≤ 1} := by
  rw [← cSignMatrixPolytope_eq_signMatrixPolytope_of_cols_le (le_rfl : n ≤ n),
    cSignMatrixPolytope_eq_linear_system]
  ext A
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hrp, hcp, _⟩ ↦ ⟨hrp, hcp⟩, fun ⟨hrp, hcp⟩ ↦ ⟨hrp, hcp, fun i ↦ ?_⟩⟩
  have hentry (j : Fin n) : A i j ≤ 1 := by
    rcases m with _ | m
    · exact i.elim0
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simpa only [partialColSum_zero] using (hcp 0 j).2
      · have h1 := (hcp i'.succ j).2; have h0 := (hcp i'.castSucc j).1
        rw [partialColSum_succ] at h1; linarith
  rw [rowSum_apply]
  calc ∑ j : Fin n, A i j ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ ↦ hentry j
    _ = (n : ℝ) := by simp

/-- The extreme points of `cSignMatrixPolytope c m n` (`𝒫^c_{m,n}`) are precisely the real casts of
all `m × n` `c`-sign-restricted matrices (`𝒮^c_{m,n}`). -/
theorem extremePoints_cSignMatrixPolytope (c m n : ℕ) :
    Set.extremePoints ℝ (cSignMatrixPolytope c m n) =
      {A : Matrix (Fin m) (Fin n) ℝ |
        ∃ B : Matrix (Fin m) (Fin n) ℤ, IsCSignRestricted c B ∧ A = B.map (Int.cast : ℤ → ℝ)} := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨B, hB, rfl⟩
  refine inter_extremePoints_subset_extremePoints_of_subset
    (cSignMatrixPolytope_subset_signMatrixPolytope c m n) ⟨hB.mem_cSignMatrixPolytope, ?_⟩
  rw [extremePoints_signMatrixPolytope]
  exact ⟨B, hB.isSignRestricted, rfl⟩

end CSignMatrixPolytope

/-! ### 5. Signed disjoint subpermutation decomposition (Theorem 5.5) and joint witness -/

section SubpermutationDecompositionAndWitness

/-- **Signed disjoint subpermutation decomposition.** Every `m × n` sign-restricted matrix `A`
admits a decomposition `A = ∑ k : Fin N, lam k • P k` into pairwise entrywise disjoint
subpermutation matrices `P k` (`AreDisjointBinary`) with sign coefficients `lam k ∈ {1, -1}`. -/
theorem exists_disjoint_subpermutation_signed_sum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) :
    ∃ (N : ℕ) (P : Fin N → Matrix (Fin m) (Fin n) ℤ) (lam : Fin N → ℤ),
      (∀ k, (IsSubpermutationMatrix (P k))) ∧
      Pairwise (fun k l ↦ AreDisjointBinary (P k) (P l)) ∧
      (∀ k, lam k = 1 ∨ lam k = -1) ∧
      A = ∑ k : Fin N, lam k • P k := by
  let supp : Finset (Fin m × Fin n) := univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0
  let N : ℕ := supp.card
  let e : Fin N ≃ {p : Fin m × Fin n // p ∈ supp} := supp.equivFin.symm
  let P : Fin N → Matrix (Fin m) (Fin n) ℤ := fun k ↦ Matrix.single (e k).1.1 (e k).1.2 1
  let lam : Fin N → ℤ := fun k ↦ A (e k).1.1 (e k).1.2
  refine ⟨N, P, lam, fun k ↦ isSubpermutationMatrix_single_one _ _, ?_, fun k ↦ ?_, ?_⟩
  · have hpeq {r : Fin N} {i : Fin m} {j : Fin n} (hr : P r i j = 1) : (e r).1 = (i, j) := by
      dsimp only [P] at hr; rw [Matrix.single_apply] at hr
      split_ifs at hr with hk; · exact Prod.ext hk.1 hk.2
      · omega
    intro k l hkl; rw [areDisjointBinary_iff]
    rintro i j ⟨hk1, hl1⟩
    exact hkl (e.injective (Subtype.ext ((hpeq hk1).trans (hpeq hl1).symm)))
  · have hne : A (e k).1.1 (e k).1.2 ≠ 0 := (mem_filter.mp (e k).2).2
    rcases hA.entry_mem (e k).1.1 (e k).1.2 with hm1 | h0 | h1
    · exact Or.inr hm1
    · exact absurd h0 hne
    · exact Or.inl h1
  · ext i j; rw [Matrix.sum_apply]; simp only [Matrix.smul_apply, zsmul_eq_mul, P, lam]
    by_cases hij : A i j = 0
    · rw [hij, eq_comm]; refine sum_eq_zero fun k _ ↦ ?_
      have hne : ¬ ((e k).1.1 = i ∧ (e k).1.2 = j) := fun ⟨h1, h2⟩ ↦
        (mem_filter.mp (e k).2).2 (by rw [h1, h2]; exact hij)
      rw [Matrix.single_apply, ite_eq_right hne, mul_zero]
    · let k₀ : Fin N := e.symm ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩⟩
      have hk₀ : (e k₀).1 = (i, j) := congrArg Subtype.val (e.apply_symm_apply _)
      rw [sum_eq_single k₀]
      · simp only [congrArg Prod.fst hk₀, congrArg Prod.snd hk₀,
          single_apply_same, mul_one, Int.cast_id]
      · intro k _ hne
        have hpne : ¬ ((e k).1.1 = i ∧ (e k).1.2 = j) := fun ⟨h1, h2⟩ ↦
          hne (e.injective (Subtype.ext ((Prod.ext h1 h2).trans hk₀.symm)))
        rw [Matrix.single_apply, ite_eq_right hpne, mul_zero]
      · simp

/-- Intended-domain rectangular witness (`m = 3, n = 4, c = 2 < 4`) on `exOneA2` (which contains
`-1` entries): `exOneA2` is `2`-sign-restricted, its real cast is an extreme point of
`cSignMatrixPolytope 2 3 4`, `(1/2) • exOneA2` lies strictly inside
`cSignMatrixPolytope 2 3 4 \ Set.extremePoints ℝ (cSignMatrixPolytope 2 3 4)`, and
`cSignMatrixPolytope 2 3 4` is a proper subset of `signMatrixPolytope 3 4`. -/
theorem exOneA2_cSignMatrixPolytope_witness :
    exOneA2 1 1 = -1 ∧ IsCSignRestricted 2 exOneA2 ∧
      exOneA2.map (Int.cast : ℤ → ℝ) ∈ Set.extremePoints ℝ (cSignMatrixPolytope 2 3 4) ∧
      (1 / 2 : ℝ) • exOneA2.map (Int.cast : ℤ → ℝ) ∈
        cSignMatrixPolytope 2 3 4 \ Set.extremePoints ℝ (cSignMatrixPolytope 2 3 4) ∧
      cSignMatrixPolytope 2 3 4 ≠ signMatrixPolytope 3 4 := by
  obtain ⟨hSRM, hm1, hrow, _⟩ := isSignRestricted_exOneA2
  have hcSRM : IsCSignRestricted 2 exOneA2 :=
    (isCSignRestricted_iff_isSignRestricted_and_rowSum_le 2 exOneA2).mpr
      ⟨hSRM, fun i ↦ by rw [hrow]; fin_cases i <;> decide⟩
  have hext : exOneA2.map (Int.cast : ℤ → ℝ) ∈ Set.extremePoints ℝ (cSignMatrixPolytope 2 3 4) := by
    rw [extremePoints_cSignMatrixPolytope]; exact ⟨exOneA2, hcSRM, rfl⟩
  have h0mem : (0 : Matrix (Fin 3) (Fin 4) ℝ) ∈ cSignMatrixPolytope 2 3 4 := by
    have h0c : IsCSignRestricted 2 (0 : Matrix (Fin 3) (Fin 4) ℤ) :=
      (isCSignRestricted_iff_isSignRestricted_and_rowSum_le 2 0).mpr
        ⟨isSignRestricted_zero, fun _ ↦ by simp [rowSum_apply]⟩
    have h0cast : ((0 : Matrix (Fin 3) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ)) = 0 := by ext; simp
    exact h0cast ▸ h0c.mem_cSignMatrixPolytope
  have hhalf_mem : (1 / 2 : ℝ) • exOneA2.map (Int.cast : ℤ → ℝ) ∈ cSignMatrixPolytope 2 3 4 := by
    simpa using (convex_cSignMatrixPolytope 2 3 4) hcSRM.mem_cSignMatrixPolytope h0mem
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hhalf_not_ext : (1 / 2 : ℝ) • exOneA2.map (Int.cast : ℤ → ℝ) ∉
      Set.extremePoints ℝ (cSignMatrixPolytope 2 3 4) := by
    rw [extremePoints_cSignMatrixPolytope]; rintro ⟨B, _, hB⟩
    have h11 : (1 / 2 : ℝ) * (exOneA2 1 1 : ℝ) = (B 1 1 : ℝ) := congrFun (congrFun hB 1) 1
    rw [hm1] at h11
    have h2' : 2 * B 1 1 = -1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  have hne_poly : cSignMatrixPolytope 2 3 4 ≠ signMatrixPolytope 3 4 := fun heq ↦ by
    have hups_mem : (upsilonMatrix 3 4).map (Int.cast : ℤ → ℝ) ∈ signMatrixPolytope 3 4 :=
      (isSignRestricted_upsilonMatrix 3 4).mem_signMatrixPolytope
    rw [← heq, cSignMatrixPolytope_eq_linear_system] at hups_mem
    have hr0 := hups_mem.2.2 0; rw [rowSum_map_intCast, rowSum_apply] at hr0
    simp only [upsilonMatrix_apply, Fin.val_zero, ↓reduceIte, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hr0
    norm_num at hr0
  exact ⟨hm1, hcSRM, hext, ⟨hhalf_mem, hhalf_not_ext⟩, hne_poly⟩

end SubpermutationDecompositionAndWitness

end Papers.arxiv_2101_04150
