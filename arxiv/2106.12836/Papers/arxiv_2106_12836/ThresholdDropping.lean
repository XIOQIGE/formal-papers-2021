module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjie Lu, "A sparse approximate inverse
   for triangular matrices based on Jacobi iteration", arXiv:2106.12836v2,
   https://arxiv.org/abs/2106.12836. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12836.TriangularJacobi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

/-!
# Threshold-Based Dropping for Sparse Approximate Inverses of Triangular Matrices

Formalization of threshold-based entry dropping (`dropThreshold`) and the `SAIT_Thr(τ, m)`
algorithm (`saitThr`) from Section 3 (Algorithm 2) and Section 4.1 (`lines 680–688`) of
Zhongjie Lu, *A sparse approximate inverse for triangular matrices based on Jacobi iteration*
(`arXiv:2106.12836v2`, updated `2021-11-18`; initial `v1` submitted `2021-06-24`), under standard
Lean axioms.

## Main declarations

* `dropThreshold`, `dropThreshold_def`, `dropThreshold_apply`, `dropThreshold_of_nonpos`,
  `dropThreshold_zero`, `dropThreshold_zero_matrix`, `supportPattern_dropThreshold`,
  `supportPattern_dropThreshold_of_pos`, `supportPattern_dropThreshold_subset`,
  `supportPattern_dropThreshold_mono`, `nnz_dropThreshold_le`, `nnz_dropThreshold_antitone`,
  `dropThreshold_preserves_isUpperTriangular`, `dropThreshold_preserves_isLowerTriangular`,
  `dropThreshold_preserves_isUpperUnitriangular`, `dropThreshold_preserves_isUnitLowerTriangular`.
* `saitThr`, `saitThr_def`, `saitThr_zero`, `saitThr_succ`, `saitThr_isUpperTriangular`,
  `saitThr_isLowerTriangular`, `saitThr_isTriangular`, `saitThr_diag`, `isUnit_saitThr`,
  `rank_saitThr`, `rank_saitThrCore`, `saitThr_diagonal_singular_of_one_lt`,
  `saitThr_singular_of_one_lt`, `saitThr_of_nonpos`, `saitThr_zero_eq_jacobiApproxInv`,
  `saitThr_zero_mulVec_eq_jacobiStep_iterate`, `saitThr_zero_eq_inv`.
* `saitBasicCore_eq_of_card_le_of_entrywise`, `saitThr_eq_of_card_le`,
  `nnz_saitThr_eq_of_card_le`: finite-step stabilization of `saitThr T τ m` for
  `Fintype.card ι ≤ m`.
* `saitThr_entrywise_antitone_of_nonneg`, `nnz_saitThr_antitone_of_nonneg`,
  `saitThr_entrywise_mono_of_nonneg`, `nnz_saitThr_mono_of_nonneg`: entrywise and `nnz`
  monotonicity in `τ` and `m` for real M-type triangular/diagonal-positive matrices.
-/

public section

namespace Papers.arxiv_2106_12836

open Finset Function
open scoped Matrix

/-! ### Threshold-based dropping operator -/

section DropThreshold

variable {ι 𝕜 : Type*} [NormedField 𝕜]

/-- Threshold-based entry dropping operator: preserves entries of `M` with magnitude at least
`τ` (`τ ≤ ‖M i j‖`) and sets all entries with `‖M i j‖ < τ` to `0`. -/
@[expose]
noncomputable def dropThreshold (τ : ℝ) (M : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦ if τ ≤ ‖M i j‖ then M i j else 0

/-- Definitional expansion of `dropThreshold`. -/
theorem dropThreshold_def (τ : ℝ) (M : Matrix ι ι 𝕜) :
    dropThreshold τ M = Matrix.of fun i j ↦ if τ ≤ ‖M i j‖ then M i j else 0 :=
  rfl

/-- Entrywise formula for `dropThreshold`. -/
@[simp, grind =]
theorem dropThreshold_apply (τ : ℝ) (M : Matrix ι ι 𝕜) (i j : ι) :
    dropThreshold τ M i j = if τ ≤ ‖M i j‖ then M i j else 0 :=
  rfl

/-- Any nonpositive threshold `τ ≤ 0` leaves every matrix unchanged under `dropThreshold`. -/
theorem dropThreshold_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (M : Matrix ι ι 𝕜) :
    dropThreshold τ M = M := by
  ext i j
  rw [dropThreshold_apply, ite_eq_left (hτ.trans (norm_nonneg (M i j)))]

/-- Threshold `τ = 0` leaves every matrix unchanged under `dropThreshold`. -/
@[simp, grind =]
theorem dropThreshold_zero (M : Matrix ι ι 𝕜) : dropThreshold 0 M = M :=
  dropThreshold_of_nonpos le_rfl M

/-- Applying `dropThreshold` to the zero matrix yields `0`. -/
@[simp, grind =]
theorem dropThreshold_zero_matrix (τ : ℝ) :
    dropThreshold τ (0 : Matrix ι ι 𝕜) = 0 := by
  ext i j
  simp

/-- Exact support pattern of `dropThreshold τ M`. -/
theorem supportPattern_dropThreshold (τ : ℝ) (M : Matrix ι ι 𝕜) :
    (dropThreshold τ M).supportPattern = {p : ι × ι | τ ≤ ‖M p.1 p.2‖ ∧ M p.1 p.2 ≠ 0} := by
  ext ⟨i, j⟩
  simp only [Matrix.mem_supportPattern_iff, dropThreshold_apply, Set.mem_ofPred_eq]
  split_ifs with h
  · exact ⟨fun hne ↦ ⟨h, hne⟩, fun h' ↦ h'.2⟩
  · exact ⟨fun h0 ↦ (h0 rfl).elim, fun h' ↦ (h h'.1).elim⟩

/-- For strictly positive threshold `0 < τ`, the support pattern of `dropThreshold τ M` is
precisely `{p | τ ≤ ‖M p.1 p.2‖}`. -/
theorem supportPattern_dropThreshold_of_pos {τ : ℝ} (hτ : 0 < τ) (M : Matrix ι ι 𝕜) :
    (dropThreshold τ M).supportPattern = {p : ι × ι | τ ≤ ‖M p.1 p.2‖} := by
  rw [supportPattern_dropThreshold]
  ext ⟨i, j⟩
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro hle
  exact norm_pos_iff.mp (hτ.trans_le hle)

/-- Threshold dropping never enlarges the support pattern of a matrix. -/
theorem supportPattern_dropThreshold_subset (τ : ℝ) (M : Matrix ι ι 𝕜) :
    (dropThreshold τ M).supportPattern ⊆ M.supportPattern := by
  rw [supportPattern_dropThreshold]
  exact fun _ hp ↦ hp.2

/-- Increasing the threshold `τ` monotonically shrinks the support pattern after dropping. -/
theorem supportPattern_dropThreshold_mono {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (M : Matrix ι ι 𝕜) :
    (dropThreshold τ₂ M).supportPattern ⊆ (dropThreshold τ₁ M).supportPattern := by
  rw [supportPattern_dropThreshold, supportPattern_dropThreshold]
  exact fun _ hp ↦ ⟨hτ.trans hp.1, hp.2⟩

/-- Threshold dropping never increases the number of nonzero entries `nnz`. -/
theorem nnz_dropThreshold_le [Finite ι] (τ : ℝ) (M : Matrix ι ι 𝕜) :
    (dropThreshold τ M).nnz ≤ M.nnz :=
  Set.ncard_le_ncard (supportPattern_dropThreshold_subset τ M) (Set.toFinite _)

/-- Increasing the threshold `τ` is antitone in the number of nonzero entries `nnz`. -/
theorem nnz_dropThreshold_antitone [Finite ι] {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (M : Matrix ι ι 𝕜) :
    (dropThreshold τ₂ M).nnz ≤ (dropThreshold τ₁ M).nnz :=
  Set.ncard_le_ncard (supportPattern_dropThreshold_mono hτ M) (Set.toFinite _)

section TriangularPreservation

variable [LT ι]

/-- `dropThreshold τ` preserves upper triangularity for every threshold `τ : ℝ`. -/
theorem dropThreshold_preserves_isUpperTriangular (τ : ℝ) {M : Matrix ι ι 𝕜}
    (hM : M.IsUpperTriangular) :
    (dropThreshold τ M).IsUpperTriangular := fun i j hij ↦ by
  simp [hM hij]

/-- `dropThreshold τ` preserves lower triangularity for every threshold `τ : ℝ`. -/
theorem dropThreshold_preserves_isLowerTriangular (τ : ℝ) {M : Matrix ι ι 𝕜}
    (hM : M.IsLowerTriangular) :
    (dropThreshold τ M).IsLowerTriangular := fun i j hij ↦ by
  simp [hM hij]

/-- For `τ ≤ 1` (in particular `τ < 1`), `dropThreshold τ` preserves upper unitriangularity
since `‖(1 : 𝕜)‖ = 1`. -/
theorem dropThreshold_preserves_isUpperUnitriangular {τ : ℝ} (hτ : τ ≤ 1) {M : Matrix ι ι 𝕜}
    (hM : M.IsUpperUnitriangular) :
    (dropThreshold τ M).IsUpperUnitriangular := by
  refine (Matrix.isUpperUnitriangular_def _).mpr
    ⟨dropThreshold_preserves_isUpperTriangular τ hM.isUpperTriangular, fun i ↦ ?_⟩
  rw [dropThreshold_apply, hM.apply_diag i, norm_one, ite_eq_left hτ]

/-- For `τ ≤ 1` (in particular `τ < 1`), `dropThreshold τ` preserves unit lower triangularity
since `‖(1 : 𝕜)‖ = 1`. -/
theorem dropThreshold_preserves_isUnitLowerTriangular {τ : ℝ} (hτ : τ ≤ 1) {M : Matrix ι ι 𝕜}
    (hM : M.IsUnitLowerTriangular) :
    (dropThreshold τ M).IsUnitLowerTriangular := by
  refine (Matrix.isUnitLowerTriangular_def _).mpr
    ⟨dropThreshold_preserves_isLowerTriangular τ hM.isLowerTriangular, fun i ↦ ?_⟩
  rw [dropThreshold_apply, hM.apply_diag i, norm_one, ite_eq_left hτ]

end TriangularPreservation

end DropThreshold

/-! ### Threshold-based SAIT algorithm (`SAIT_Thr`) -/

section SAITThr

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedField 𝕜]

/-- Output of the threshold-based SAIT algorithm after `m` iterations with dropping threshold
`τ`. -/
@[expose]
noncomputable def saitThr (T : Matrix ι ι 𝕜) (τ : ℝ) (m : ℕ) : Matrix ι ι 𝕜 :=
  saitBasic T (dropThreshold τ) m

/-- Definitional expansion of `saitThr`. -/
theorem saitThr_def (T : Matrix ι ι 𝕜) (τ : ℝ) (m : ℕ) :
    saitThr T τ m = saitBasic T (dropThreshold τ) m :=
  rfl

/-- With zero iterations, `saitThr T τ 0 = T.diagPart⁻¹`. -/
@[simp, grind =]
theorem saitThr_zero (T : Matrix ι ι 𝕜) (τ : ℝ) :
    saitThr T τ 0 = T.diagPart⁻¹ :=
  saitBasic_zero T (dropThreshold τ)

/-- Recurrence relation for `saitThr`. -/
theorem saitThr_succ (T : Matrix ι ι 𝕜) (τ : ℝ) (m : ℕ) :
    saitThr T τ (m + 1) =
      dropThreshold τ (jacobiIterMatrix T * saitBasicCore (jacobiIterMatrix T)
        (dropThreshold τ) m + 1) * T.diagPart⁻¹ :=
  saitBasic_succ T (dropThreshold τ) m

section TriangularTheory

variable [LinearOrder ι]

/-- For `τ < 1`, if `T` is upper triangular with nonzero diagonal, then `saitThr T τ m` is
upper triangular. -/
theorem saitThr_isUpperTriangular {T : Matrix ι ι 𝕜} {τ : ℝ} (hτ : τ < 1)
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    (saitThr T τ m).IsUpperTriangular :=
  saitBasic_isUpperTriangular hT hdiag
    (fun _ hM ↦ dropThreshold_preserves_isUpperUnitriangular hτ.le hM) m

/-- For `τ < 1`, if `T` is lower triangular with nonzero diagonal, then `saitThr T τ m` is
lower triangular. -/
theorem saitThr_isLowerTriangular {T : Matrix ι ι 𝕜} {τ : ℝ} (hτ : τ < 1)
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    (saitThr T τ m).IsLowerTriangular :=
  saitBasic_isLowerTriangular hT hdiag
    (fun _ hM ↦ dropThreshold_preserves_isUnitLowerTriangular hτ.le hM) m

/-- For `τ < 1`, if `T` is triangular with nonzero diagonal, then `saitThr T τ m` is
triangular. -/
theorem saitThr_isTriangular {T : Matrix ι ι 𝕜} {τ : ℝ} (hτ : τ < 1)
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    IsTriangular (saitThr T τ m) :=
  saitBasic_isTriangular hT hdiag
    (fun _ hM ↦ dropThreshold_preserves_isUpperUnitriangular hτ.le hM)
    (fun _ hM ↦ dropThreshold_preserves_isUnitLowerTriangular hτ.le hM) m

/-- For `τ < 1`, if `T` is triangular with nonzero diagonal, then every diagonal entry of
`saitThr T τ m` equals `(T i i)⁻¹`. -/
theorem saitThr_diag {T : Matrix ι ι 𝕜} {τ : ℝ} (hτ : τ < 1)
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) (i : ι) :
    saitThr T τ m i i = (T i i)⁻¹ :=
  saitBasic_diag_of_isTriangular hT hdiag
    (fun _ hM ↦ dropThreshold_preserves_isUpperUnitriangular hτ.le hM)
    (fun _ hM ↦ dropThreshold_preserves_isUnitLowerTriangular hτ.le hM) m i

/-- For `τ < 1`, if `T` is triangular with nonzero diagonal, then `saitThr T τ m` is invertible
(`IsUnit`). -/
theorem isUnit_saitThr {T : Matrix ι ι 𝕜} {τ : ℝ} (hτ : τ < 1)
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    IsUnit (saitThr T τ m) :=
  (Matrix.isUnit_saitBasic_of_isTriangular hT hdiag
    (fun _ hM ↦ dropThreshold_preserves_isUpperUnitriangular hτ.le hM)
    (fun _ hM ↦ dropThreshold_preserves_isUnitLowerTriangular hτ.le hM) m).2

/-- For `τ < 1`, if `T` is triangular with nonzero diagonal, then `saitThr T τ m` has full rank
`Fintype.card ι`. -/
theorem rank_saitThr {T : Matrix ι ι 𝕜} {τ : ℝ} (hτ : τ < 1)
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    (saitThr T τ m).rank = Fintype.card ι :=
  Matrix.rank_of_isUnit _ (isUnit_saitThr hτ hT hdiag m)

/-- For `τ < 1`, if `T` is triangular with nonzero diagonal, then the core iterate
`saitBasicCore (jacobiIterMatrix T) (dropThreshold τ) m` has full rank `Fintype.card ι`. -/
theorem rank_saitThrCore {T : Matrix ι ι 𝕜} {τ : ℝ} (hτ : τ < 1)
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    (saitBasicCore (jacobiIterMatrix T) (dropThreshold τ) m).rank = Fintype.card ι :=
  Matrix.rank_of_isUnit _ (Matrix.isUnit_saitBasic_of_isTriangular hT hdiag
    (fun _ hM ↦ dropThreshold_preserves_isUpperUnitriangular hτ.le hM)
    (fun _ hM ↦ dropThreshold_preserves_isUnitLowerTriangular hτ.le hM) m).1

end TriangularTheory

private lemma jacobiIterMatrix_diagonal {d : ι → 𝕜} (hd : ∀ i : ι, d i ≠ 0) :
    jacobiIterMatrix (Matrix.diagonal d) = 0 := by
  ext i j
  rw [jacobiIterMatrix_apply (fun k ↦ by simpa using hd k)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

omit [Fintype ι] in
private lemma dropThreshold_one_eq_zero {τ : ℝ} (hτ : 1 < τ) :
    dropThreshold τ (1 : Matrix ι ι 𝕜) = 0 := by
  ext i j
  rw [dropThreshold_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, norm_one]
    exact ite_eq_right (not_le_of_gt hτ)
  · simp [hij]

/-- For any diagonal matrix `Matrix.diagonal d` with nonzero diagonal, threshold `1 < τ`,
nonempty index set `1 ≤ Fintype.card ι`, and `1 ≤ m`, `saitThr` collapses to `0` and is
singular. -/
theorem saitThr_diagonal_singular_of_one_lt {τ : ℝ} (hτ : 1 < τ)
    (hcard : 1 ≤ Fintype.card ι) {d : ι → 𝕜} (hd : ∀ i : ι, d i ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    saitThr (Matrix.diagonal d) τ m = 0 ∧ ¬ IsUnit (saitThr (Matrix.diagonal d) τ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hzero : saitThr (Matrix.diagonal d) τ (k + 1) = 0 := by
    rw [saitThr_succ, jacobiIterMatrix_diagonal hd, Matrix.zero_mul, zero_add,
      dropThreshold_one_eq_zero hτ, Matrix.zero_mul]
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (Nat.succ_le_iff.mp hcard)
  exact ⟨hzero, hzero ▸ not_isUnit_zero⟩

/-- Sharpness of `τ < 1`: for any `1 < τ`, nonempty index set `1 ≤ Fintype.card ι`, and
`1 ≤ m`, `saitThr (1 : Matrix ι ι 𝕜) τ m` collapses to `0` and fails to be invertible. -/
theorem saitThr_singular_of_one_lt {τ : ℝ} (hτ : 1 < τ)
    (hcard : 1 ≤ Fintype.card ι) {m : ℕ} (hm : 1 ≤ m) :
    saitThr (1 : Matrix ι ι 𝕜) τ m = 0 ∧ ¬ IsUnit (saitThr (1 : Matrix ι ι 𝕜) τ m) := by
  simpa using saitThr_diagonal_singular_of_one_lt (𝕜 := 𝕜) hτ hcard (d := fun _ : ι ↦ (1 : 𝕜))
    (fun _ ↦ one_ne_zero) hm

/-- When `τ ≤ 0`, `saitThr T τ m` agrees with basic SAIT without dropping (`drop = id`). -/
theorem saitThr_of_nonpos (T : Matrix ι ι 𝕜) {τ : ℝ} (hτ : τ ≤ 0) (m : ℕ) :
    saitThr T τ m = saitBasic T id m := by
  have hdrop : dropThreshold τ = (id : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) :=
    funext (dropThreshold_of_nonpos hτ)
  rw [saitThr_def, hdrop]

/-- At `τ = 0`, `saitThr T 0 m` coincides with the `(m + 1)`-term Jacobi polynomial inverse. -/
theorem saitThr_zero_eq_jacobiApproxInv (T : Matrix ι ι 𝕜) (m : ℕ) :
    saitThr T 0 m = jacobiApproxInv T (m + 1) := by
  rw [saitThr_of_nonpos T le_rfl m, saitBasic_id_eq_jacobiApproxInv]

/-- Applying `saitThr T 0 m` to `b` produces the `(m + 1)`-st Jacobi iterate starting from `0`. -/
theorem saitThr_zero_mulVec_eq_jacobiStep_iterate (T : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    saitThr T 0 m *ᵥ b = (jacobiStep T b)^[m + 1] 0 := by
  rw [saitThr_zero_eq_jacobiApproxInv, jacobiStep_iterate_zero]

/-- For triangular `T` with nonzero diagonal, `saitThr T 0 m` recovers `T⁻¹` once
`Fintype.card ι ≤ m + 1`. -/
theorem saitThr_zero_eq_inv [LinearOrder ι] {T : Matrix ι ι 𝕜}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {m : ℕ}
    (hm : Fintype.card ι ≤ m + 1) :
    saitThr T 0 m = T⁻¹ := by
  rw [saitThr_of_nonpos T le_rfl m, saitBasic_id_eq_inv hT hdiag hm]

end SAITThr

/-! ### Finite-step stabilization of `saitBasicCore` and `saitThr` -/

section Stabilization

private def NoChain {ι α : Type*} (b : ι → α) [LT α] : ℕ → ι → Prop
  | 0, _ => False
  | d + 1, i => ∀ l : ι, b i < b l → NoChain b d l

private lemma exists_chain_of_not_noChain {ι α : Type*} [Preorder α] (b : ι → α) :
    ∀ (d : ℕ) (i : ι), ¬ NoChain b d i →
      ∃ f : Fin (d + 1) → ι, f 0 = i ∧ ∀ u v : Fin (d + 1), u < v → b (f u) < b (f v)
  | 0, i, _ => ⟨fun _ ↦ i, rfl, fun u v huv ↦ by omega⟩
  | d + 1, i, hi => by
    simp only [NoChain, not_forall] at hi
    obtain ⟨l, hil, hl⟩ := hi
    obtain ⟨g, hg0, hg⟩ := exists_chain_of_not_noChain b d l hl
    refine ⟨Fin.cons i g, rfl, fun u v huv ↦ ?_⟩
    induction u using Fin.cases with
    | zero =>
      induction v using Fin.cases with
      | zero => omega
      | succ v' =>
        rcases eq_or_ne v' 0 with rfl | hv'
        · simpa [hg0] using hil
        · exact hil.trans (hg0 ▸ hg 0 v' (Fin.pos_iff_ne_zero.mpr hv'))
    | succ u' =>
      induction v using Fin.cases with
      | zero => exact (Fin.not_lt_zero u'.succ huv).elim
      | succ v' => exact hg u' v' (Fin.succ_lt_succ_iff.mp huv)

private lemma noChain_card {ι α : Type*} [Fintype ι] [Preorder α] (b : ι → α) (i : ι) :
    NoChain b (Fintype.card ι) i := by
  by_contra hi
  obtain ⟨f, -, hf⟩ := exists_chain_of_not_noChain b (Fintype.card ι) i hi
  have hinj : Function.Injective f := fun u v huv ↦ by
    rcases lt_trichotomy u v with h | rfl | h
    · exact absurd (congrArg b huv) (hf u v h).ne
    · rfl
    · exact absurd (congrArg b huv) (hf v u h).ne'
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hcard
  omega

private lemma saitBasicCore_add_eq_of_noChain {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder α] [NonAssocSemiring R] {b : ι → α} {T₀ : Matrix ι ι R}
    (hT₀ : T₀.IsStrictlyBlockTriangular b) {drop : Matrix ι ι R → Matrix ι ι R}
    (hdrop : ∀ A B : Matrix ι ι R, ∀ i j : ι, A i j = B i j → drop A i j = drop B i j)
    (k : ℕ) :
    ∀ (d : ℕ) (i j : ι), NoChain b d i →
      saitBasicCore T₀ drop (k + d) i j = saitBasicCore T₀ drop d i j
  | 0, i, _, hi => hi.elim
  | d + 1, i, j, hi => by
    rw [← add_assoc, saitBasicCore_succ, saitBasicCore_succ]
    refine hdrop _ _ i j ?_
    simp only [Matrix.add_apply, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlt : b i < b l
    · rw [saitBasicCore_add_eq_of_noChain hT₀ hdrop k d l j (hi l hlt)]
    · rw [hT₀ hlt, zero_mul, zero_mul]

private lemma saitBasicCore_eq_of_card_le_of_isStrictlyBlockTriangular {ι α R : Type*}
    [Fintype ι] [DecidableEq ι] [Preorder α] [NonAssocSemiring R] {b : ι → α}
    {T₀ : Matrix ι ι R} (hT₀ : T₀.IsStrictlyBlockTriangular b)
    {drop : Matrix ι ι R → Matrix ι ι R}
    (hdrop : ∀ A B : Matrix ι ι R, ∀ i j : ι, A i j = B i j → drop A i j = drop B i j)
    {m : ℕ} (hm : Fintype.card ι ≤ m) :
    saitBasicCore T₀ drop m = saitBasicCore T₀ drop (Fintype.card ι) := by
  ext i j
  rw [← Nat.sub_add_cancel hm]
  exact saitBasicCore_add_eq_of_noChain hT₀ hdrop (m - Fintype.card ι) (Fintype.card ι) i j
    (noChain_card b i)

/-- If `T₀` is strictly triangular and `drop` acts entrywise, then `saitBasicCore T₀ drop m`
stabilizes after at most `Fintype.card ι` iterations. -/
theorem saitBasicCore_eq_of_card_le_of_entrywise {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder ι] [NonAssocSemiring R] {T₀ : Matrix ι ι R} (hT₀ : IsStrictlyTriangular T₀)
    {drop : Matrix ι ι R → Matrix ι ι R}
    (hdrop : ∀ A B : Matrix ι ι R, ∀ i j : ι, A i j = B i j → drop A i j = drop B i j)
    {m : ℕ} (hm : Fintype.card ι ≤ m) :
    saitBasicCore T₀ drop m = saitBasicCore T₀ drop (Fintype.card ι) := by
  rcases hT₀ with h | h
  · exact saitBasicCore_eq_of_card_le_of_isStrictlyBlockTriangular h hdrop hm
  · exact saitBasicCore_eq_of_card_le_of_isStrictlyBlockTriangular h hdrop hm

/-- For triangular `T` with nonzero diagonal, `saitThr T τ m` stabilizes after at most
`Fintype.card ι` iterations for every threshold `τ : ℝ`. -/
theorem saitThr_eq_of_card_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [NormedField 𝕜] {T : Matrix ι ι 𝕜} (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    (τ : ℝ) {m : ℕ} (hm : Fintype.card ι ≤ m) :
    saitThr T τ m = saitThr T τ (Fintype.card ι) := by
  rw [saitThr_def, saitBasic_def, saitThr_def, saitBasic_def,
    saitBasicCore_eq_of_card_le_of_entrywise (isStrictlyTriangular_jacobiIterMatrix hT hdiag)
      (fun A B i j hij ↦ by simp only [dropThreshold_apply, hij]) hm]

/-- For triangular `T` with nonzero diagonal, `(saitThr T τ m).nnz` stabilizes after at most
`Fintype.card ι` iterations for every threshold `τ : ℝ`. -/
theorem nnz_saitThr_eq_of_card_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [NormedField 𝕜] {T : Matrix ι ι 𝕜} (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    (τ : ℝ) {m : ℕ} (hm : Fintype.card ι ≤ m) :
    (saitThr T τ m).nnz = (saitThr T τ (Fintype.card ι)).nnz :=
  congrArg Matrix.nnz (saitThr_eq_of_card_le hT hdiag τ hm)

end Stabilization

/-! ### M-matrix monotonicity in threshold `τ` and iteration count `m` -/

section Monotonicity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma jacobiIterMatrix_nonneg_of_sign {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0) (i j : ι) :
    0 ≤ jacobiIterMatrix T i j := by
  rw [jacobiIterMatrix_apply (fun k ↦ (hdiag k).ne')]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right hij, neg_mul, neg_mul_eq_mul_neg]
    exact mul_nonneg (inv_nonneg.mpr (hdiag i).le) (neg_nonneg.mpr (hoff i j hij))

private lemma dropThreshold_real_nonneg_and_le {τ₁ τ₂ a b : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hτ : τ₁ ≤ τ₂) (hb : 0 ≤ b) (hba : b ≤ a) :
    0 ≤ (if τ₂ ≤ ‖b‖ then b else 0) ∧
      (if τ₂ ≤ ‖b‖ then b else 0) ≤ (if τ₁ ≤ ‖a‖ then a else 0) := by
  rcases eq_or_lt_of_le hτ₁ with rfl | hτ₁_pos
  · rw [ite_eq_left (norm_nonneg a)]
    split_ifs
    · exact ⟨hb, hba⟩
    · exact ⟨le_rfl, hb.trans hba⟩
  · rw [Real.norm_of_nonneg hb]
    split_ifs with h2 h1
    · exact ⟨hb, hba⟩
    · have ha : 0 ≤ a := ((hτ₁_pos.trans_le (hτ.trans h2)).trans_le hba).le
      rw [Real.norm_of_nonneg ha] at h1
      exact absurd (hτ.trans (h2.trans hba)) h1
    · exact ⟨le_rfl, hb.trans hba⟩
    · exact ⟨le_rfl, le_rfl⟩

private lemma saitBasicCore_dropThreshold_nonneg_and_antitone {T₀ : Matrix ι ι ℝ}
    (hT₀ : ∀ i j : ι, 0 ≤ T₀ i j) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    ∀ (m : ℕ) (i j : ι),
      0 ≤ saitBasicCore T₀ (dropThreshold τ₂) m i j ∧
        saitBasicCore T₀ (dropThreshold τ₂) m i j ≤
          saitBasicCore T₀ (dropThreshold τ₁) m i j
  | 0, i, j => by
    simp only [saitBasicCore_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | m + 1, i, j => by
    rw [saitBasicCore_succ, saitBasicCore_succ,
      dropThreshold_apply, dropThreshold_apply]
    have ih := saitBasicCore_dropThreshold_nonneg_and_antitone hT₀ hτ₁ hτ m
    refine dropThreshold_real_nonneg_and_le hτ₁ hτ ?_ ?_
    · rw [Matrix.add_apply, Matrix.mul_apply]
      refine add_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hT₀ i l) (ih l j).1) ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      exact add_le_add (Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (ih l j).2 (hT₀ i l)) le_rfl

private lemma saitBasicCore_dropThreshold_mono_steps {T₀ : Matrix ι ι ℝ}
    (hT₀ : ∀ i j : ι, 0 ≤ T₀ i j) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    ∀ (m : ℕ) (i j : ι),
      saitBasicCore T₀ (dropThreshold τ) m i j ≤
        saitBasicCore T₀ (dropThreshold τ) (m + 1) i j
  | 0, i, j => by
    rw [saitBasicCore_zero]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, saitBasicCore_succ, saitBasicCore_zero,
        Matrix.mul_one]
      have hge1 : 1 ≤ T₀ i i + 1 := le_add_of_nonneg_left (hT₀ i i)
      rcases eq_or_lt_of_le hτ₀ with rfl | hτ_pos
      · rw [dropThreshold_zero, Matrix.add_apply, Matrix.one_apply_eq]
        exact hge1
      · have hnonneg : 0 ≤ T₀ i i + 1 := (hτ_pos.le.trans hτ₁).trans hge1
        rw [dropThreshold_apply, Matrix.add_apply, Matrix.one_apply_eq,
          Real.norm_of_nonneg hnonneg, ite_eq_left (hτ₁.trans hge1)]
        exact hge1
    · rw [Matrix.one_apply_ne hij]
      exact (saitBasicCore_dropThreshold_nonneg_and_antitone hT₀ hτ₀ le_rfl 1 i j).1
  | m + 1, i, j => by
    rw [saitBasicCore_succ, saitBasicCore_succ (m := m + 1),
      dropThreshold_apply, dropThreshold_apply]
    refine (dropThreshold_real_nonneg_and_le hτ₀ le_rfl ?_ ?_).2
    · rw [Matrix.add_apply, Matrix.mul_apply]
      refine add_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hT₀ i l)
        (saitBasicCore_dropThreshold_nonneg_and_antitone hT₀ hτ₀ le_rfl m l j).1) ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      exact add_le_add (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
        (saitBasicCore_dropThreshold_mono_steps hT₀ hτ₀ hτ₁ m l j) (hT₀ i l)) le_rfl

/-- For a real matrix `T` with positive diagonal and nonpositive off-diagonal entries,
`saitThr T τ m` is entrywise nonnegative and antitone in `τ` for `0 ≤ τ₁ ≤ τ₂`. -/
theorem saitThr_entrywise_antitone_of_nonneg {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (m : ℕ) (i j : ι) :
    0 ≤ saitThr T τ₂ m i j ∧ saitThr T τ₂ m i j ≤ saitThr T τ₁ m i j := by
  have hdiag_ne : ∀ k : ι, T k k ≠ 0 := fun k ↦ (hdiag k).ne'
  have hcore := saitBasicCore_dropThreshold_nonneg_and_antitone
    (jacobiIterMatrix_nonneg_of_sign hdiag hoff) hτ₁ hτ m i j
  have hinv : 0 ≤ (T j j)⁻¹ := inv_nonneg.mpr (hdiag j).le
  rw [saitThr_def, saitBasic_def, saitThr_def, saitBasic_def,
    diagPart_inv_eq_diagonal hdiag_ne, Matrix.mul_diagonal, Matrix.mul_diagonal]
  exact ⟨mul_nonneg hcore.1 hinv, mul_le_mul_of_nonneg_right hcore.2 hinv⟩

/-- For a real matrix `T` with positive diagonal and nonpositive off-diagonal entries,
`(saitThr T τ m).nnz` is antitone in `τ` for `0 ≤ τ₁ ≤ τ₂`. -/
theorem nnz_saitThr_antitone_of_nonneg {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (m : ℕ) :
    (saitThr T τ₂ m).nnz ≤ (saitThr T τ₁ m).nnz := by
  refine Set.ncard_le_ncard (fun ⟨i, j⟩ hij ↦ ?_) (Set.toFinite _)
  obtain ⟨h0, hle⟩ := saitThr_entrywise_antitone_of_nonneg hdiag hoff hτ₁ hτ m i j
  rw [Matrix.mem_supportPattern_iff] at hij ⊢
  exact (lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hij)) hle).ne'

/-- For a real matrix `T` with positive diagonal and nonpositive off-diagonal entries and
`0 ≤ τ ≤ 1`, `saitThr T τ m` is entrywise monotone nondecreasing in `m`. -/
theorem saitThr_entrywise_mono_of_nonneg {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (m : ℕ) (i j : ι) :
    saitThr T τ m i j ≤ saitThr T τ (m + 1) i j := by
  have hdiag_ne : ∀ k : ι, T k k ≠ 0 := fun k ↦ (hdiag k).ne'
  have hcore := saitBasicCore_dropThreshold_mono_steps
    (jacobiIterMatrix_nonneg_of_sign hdiag hoff) hτ₀ hτ₁ m i j
  have hinv : 0 ≤ (T j j)⁻¹ := inv_nonneg.mpr (hdiag j).le
  rw [saitThr_def, saitBasic_def, saitThr_def, saitBasic_def,
    diagPart_inv_eq_diagonal hdiag_ne, Matrix.mul_diagonal, Matrix.mul_diagonal]
  exact mul_le_mul_of_nonneg_right hcore hinv

/-- For a real matrix `T` with positive diagonal and nonpositive off-diagonal entries and
`0 ≤ τ ≤ 1`, `(saitThr T τ m).nnz` is monotone nondecreasing in `m`. -/
theorem nnz_saitThr_mono_of_nonneg {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (m : ℕ) :
    (saitThr T τ m).nnz ≤ (saitThr T τ (m + 1)).nnz := by
  refine Set.ncard_le_ncard (fun ⟨i, j⟩ hij ↦ ?_) (Set.toFinite _)
  have h0 := (saitThr_entrywise_antitone_of_nonneg hdiag hoff hτ₀ le_rfl m i j).1
  have hle := saitThr_entrywise_mono_of_nonneg hdiag hoff hτ₀ hτ₁ m i j
  rw [Matrix.mem_supportPattern_iff] at hij ⊢
  exact (lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hij)) hle).ne'

end Monotonicity

end Papers.arxiv_2106_12836
