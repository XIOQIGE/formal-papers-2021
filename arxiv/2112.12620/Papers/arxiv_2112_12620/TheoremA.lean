module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dion Gijswijt, "Excluding affine
   configurations over a finite field", arXiv:2112.12620, https://arxiv.org/abs/2112.12620, DOI:
   https://doi.org/10.19086/da.91186. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12620.ContractionRank
public import Papers.arxiv_2112_12620.Supersaturation
public import Papers.arxiv_2112_12620.TameMatrices

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive Affine-Rank Forcing and Temperateness of Tame Row-Balanced Systems

This module formalizes Section 5 and Theorem A of Dion Gijswijt, *Excluding affine configurations
over a finite field* (`arXiv:2112.12620`), under standard Lean axioms. It introduces the inductive
affine-rank forcing predicate `ForcesSolutionsOfRank A r`, proves the base case `r = 1` as well as
the direct slice-rank base case `r = 2`, establishes the column-permutation reduction to
block-maximal solutions, proves the inductive step `ForcesSolutionsOfRank A r →
ForcesSolutionsOfRank A (r + 1)` for `m × (2m + 1)` tame row-balanced matrices by combining
subspace-sampling supersaturation with the random polynomial-contraction matrix rank bounds, and
deduces Theorem 5.1, Theorem A (`isTemperate_of_isTame`), and moderateness of tame row-balanced
systems (`IsTame.isModerate`).

## Main declarations

- `Papers.arxiv_2112_12620.ForcesSolutionsOfRank`,
  `Papers.arxiv_2112_12620.forcesSolutionsOfRank_iff_Ioc`,
  `Papers.arxiv_2112_12620.ForcesSolutionsOfRank.mono`: inductive affine-rank forcing predicate
  `P(r)` and exponent normalization to `Set.Ioc (0 : ℝ) 1`.
- `Papers.arxiv_2112_12620.forcesSolutionsOfRank_one`,
  `Papers.arxiv_2112_12620.forcesSolutionsOfRank_two_of_two_mul_add_one_le`: base case `r = 1`
  and direct `r = 2` slice-rank base case.
- `Papers.arxiv_2112_12620.isRowBalanced_submatrix_perm_iff`,
  `Papers.arxiv_2112_12620.isTame_submatrix_perm_iff`,
  `Papers.arxiv_2112_12620.isSolution_submatrix_perm_iff`,
  `Papers.arxiv_2112_12620.exists_perm_card_solutionsRankGeFinset_le_blockMaxRank`:
  column-permutation invariances and pigeonhole reduction to `solutionsBlockMaxRankFinset`.
- `Papers.arxiv_2112_12620.forcesSolutionsOfRank_succ_of_isTame`: inductive step from affine
  rank `r` to affine rank `r + 1` for tame row-balanced `m × (2m + 1)` systems.
- `Papers.arxiv_2112_12620.isTemperate_of_isTame_oddCols`,
  `Papers.arxiv_2112_12620.isTemperate_of_isTame`,
  `Papers.arxiv_2112_12620.IsTame.not_single_sub_single_mem_rowSpace`,
  `Papers.arxiv_2112_12620.IsTame.isModerate`: temperateness for `m × (2m + 1)` and general
  `m × k` tame row-balanced matrices, exclusion of two-variable equalities in `rowSpace A`, and
  moderateness corollary.

## Source correspondence

- Section 5, Inductive hypothesis `P(r)` and base case `r = 1` (lines 915–918):
  `ForcesSolutionsOfRank`, `forcesSolutionsOfRank_one`.
- Section 5, Remark 5.3 (lines 1011–1013): `forcesSolutionsOfRank_two_of_two_mul_add_one_le`.
- Section 5, Disjoint maximal-rank block reduction (lines 926–934):
  `exists_perm_card_solutionsRankGeFinset_le_blockMaxRank`.
- Section 5, Inductive step `P(r) → P(r + 1)` (lines 920–1009):
  `forcesSolutionsOfRank_succ_of_isTame`.
- Section 5, Theorem 5.1 (lines 801–803, 914–1010):
  `isTemperate_of_isTame_oddCols`.
- Section 1, Theorem A (lines 204–206) and Section 5 (line 800):
  `isTemperate_of_isTame`.
- Section 1, Moderateness of tame row-balanced systems (lines 121, 217):
  `IsTame.not_single_sub_single_mem_rowSpace`, `IsTame.isModerate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12620

open Function
open scoped Matrix

/-! ### 1. Affine-Rank Forcing Predicate and Base Cases -/

/-- A matrix `A : Matrix (Fin m) (Fin k) F` over a finite field `F` forces solutions of affine
rank at least `r` if there exist `δ > 0` and `n₀ : ℕ` such that for all `n ≥ n₀`, every subset
`S ⊆ F^n` with `|S| ≥ |F|^{(1 - δ) n}` contains a solution `x` to `A` with
`r ≤ affineRankTuple x`. -/
def ForcesSolutionsOfRank {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (r : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
    (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) ≤ (S.card : ℝ) →
      (solutionsRankGeFinset A S r).Nonempty

/-- Definitional unfolding of `ForcesSolutionsOfRank`. -/
theorem forcesSolutionsOfRank_def {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (r : ℕ) :
    ForcesSolutionsOfRank A r =
      (∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
        (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) ≤ (S.card : ℝ) →
          (solutionsRankGeFinset A S r).Nonempty) := by rfl

/-- Characterization of `ForcesSolutionsOfRank`. -/
@[simp, grind =]
theorem forcesSolutionsOfRank_iff {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {r : ℕ} :
    ForcesSolutionsOfRank A r ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
        (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) ≤ (S.card : ℝ) →
          (solutionsRankGeFinset A S r).Nonempty := by rfl

/-- Equivalence normalizing the exponent parameter `δ` in `ForcesSolutionsOfRank A r` to lie in
`Set.Ioc (0 : ℝ) 1`. -/
theorem forcesSolutionsOfRank_iff_Ioc {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {r : ℕ} :
    ForcesSolutionsOfRank A r ↔
      ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
        (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) ≤ (S.card : ℝ) →
          (solutionsRankGeFinset A S r).Nonempty := by
  constructor
  · rintro ⟨δ₀, hδ₀, n₀, hforce⟩
    let δ : ℝ := min δ₀ 1
    have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    refine ⟨δ, ⟨lt_min hδ₀ zero_lt_one, min_le_right δ₀ 1⟩, n₀, fun n hn S hS ↦ ?_⟩
    have hexp : (1 - δ₀) * (n : ℝ) ≤ (1 - δ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left δ₀ 1) 1) (Nat.cast_nonneg n)
    exact hforce n hn S ((Real.rpow_le_rpow_of_exponent_le hq1 hexp).trans hS)
  · rintro ⟨δ, hδ, n₀, hforce⟩
    exact ⟨δ, hδ.1, n₀, hforce⟩

/-- Monotonicity of `ForcesSolutionsOfRank` with respect to the target affine rank `r`. -/
theorem ForcesSolutionsOfRank.mono {F : Type*} [Field F] [Fintype F] {m k r₁ r₂ : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (h : ForcesSolutionsOfRank A r₂) (hr : r₁ ≤ r₂) :
    ForcesSolutionsOfRank A r₁ := by
  obtain ⟨δ, hδ, n₀, hforce⟩ := h
  refine ⟨δ, hδ, n₀, fun n hn S hS ↦ ?_⟩
  obtain ⟨x, hx⟩ := hforce n hn S hS
  obtain ⟨hxS, hsol, hge⟩ := mem_solutionsRankGeFinset_iff.mp hx
  exact ⟨x, mem_solutionsRankGeFinset_iff.mpr ⟨hxS, hsol, hr.trans hge⟩⟩

/-- Every row-balanced `m × k` matrix with `1 ≤ k` over a finite field forces solutions of affine
rank at least `1` via constant tuples `(v, …, v)` for `v ∈ S`. -/
theorem forcesSolutionsOfRank_one {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    (hk : 1 ≤ k) {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) :
    ForcesSolutionsOfRank A 1 := by
  refine ⟨1, zero_lt_one, 1, fun n _ S hS ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by simpa using hS
  have hpos : 0 < S.card := Nat.one_le_cast.mp h1
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  refine ⟨fun _ ↦ v, mem_solutionsRankGeFinset_iff.mpr ⟨fun _ ↦ hv, isSolution_const hbal v, ?_⟩⟩
  rw [affineRankTuple_const hk v]

/-- Direct `r = 2` base case via slice rank: for any row-balanced `m × k` matrix `A` (`1 ≤ m`) of
rank `m` with `2 * m + 1 ≤ k` over a finite field `F`, `ForcesSolutionsOfRank A 2` holds because
any nontrivial solution has affine rank at least `2`. -/
theorem forcesSolutionsOfRank_two_of_two_mul_add_one_le {F : Type*} [Field F] [Fintype F]
    {m k : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A)
    (hrank : A.rank = m) (hk : 2 * m + 1 ≤ k) :
    ForcesSolutionsOfRank A 2 := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  let B : ℝ := sliceRankBase q ((m : ℝ) / (k : ℝ))
  have hB1 : 1 ≤ B :=
    one_le_sliceRankBase (by omega) (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg k))
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  have hB_lt : B < (q : ℝ) := sliceRankBase_div_lt_of_two_mul_add_one_le hq2 hk
  let c : ℝ := Real.log B / Real.log (q : ℝ)
  have hc_lt1 : c < 1 := (div_lt_one hlogq_pos).mpr (Real.log_lt_log hB_pos hB_lt)
  have hqc : (q : ℝ) ^ c = B := by
    rw [Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlogq_pos.ne', Real.exp_log hB_pos]
  let δ : ℝ := (1 - c) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ, hδ_pos, 1, fun n hn S hS ↦ ?_⟩
  have hnt : HasNontrivialSolutionIn A S := by
    by_contra hno
    have hle := card_le_sliceRankBase_pow_of_not_hasNontrivialSolutionIn hm hbal hrank hno
    have hBn : B ^ n = (q : ℝ) ^ (c * (n : ℝ)) := by
      rw [← hqc, ← Real.rpow_natCast ((q : ℝ) ^ c) n, ← Real.rpow_mul hq_pos.le]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_lt : c * (n : ℝ) < (1 - δ) * (n : ℝ) :=
      mul_lt_mul_of_pos_right (by dsimp [δ]; linarith) hn_pos
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hq1 hexp_lt
    rw [← hBn] at hlt
    linarith
  obtain ⟨x, hxS, hsol, i, j, hij⟩ := hnt
  have hex_ℓ : ∃ ℓ : Fin n, x i ℓ ≠ x j ℓ := by
    by_contra hall
    push Not at hall
    exact hij (funext hall)
  obtain ⟨ℓ, hℓ⟩ := hex_ℓ
  have hpair_rk : (insert (x i) ({x j} : Finset (Fin n → F))).affineRank F = 2 := by
    rw [Finset.affineRank_insert_of_linearMap_ne {x j} (x i) (LinearMap.proj ℓ) hℓ.symm
      (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; rfl) rfl, Finset.affineRank_singleton]
  have hsub : insert (x i) ({x j} : Finset (Fin n → F)) ⊆ Finset.univ.image x := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Finset.mem_image_of_mem x (Finset.mem_univ i)
    · rw [Finset.mem_singleton.mp hv']
      exact Finset.mem_image_of_mem x (Finset.mem_univ j)
  have hrk2 : 2 ≤ affineRankTuple x := by
    rw [affineRankTuple_eq_affineRank_image, ← hpair_rk]
    exact Finset.affineRank_mono hsub
  exact ⟨x, mem_solutionsRankGeFinset_iff.mpr ⟨hxS, hsol, hrk2⟩⟩

/-! ### 2. Column-Permutation Invariances and Reduction to Block-Maximal Solutions -/

/-- Permuting columns of `A` preserves `IsRowBalanced`. -/
theorem isRowBalanced_submatrix_perm_iff {F : Type*} [AddCommMonoid F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (σ : Equiv.Perm (Fin k)) :
    IsRowBalanced (A.submatrix id σ) ↔ IsRowBalanced A := by
  simp only [isRowBalanced_iff, Matrix.submatrix_apply, id_eq]
  exact forall_congr' fun i ↦ by rw [Equiv.sum_comp σ (fun j ↦ A i j)]

private lemma hasUpperRightZeroBlock_submatrix_perm {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (σ : Equiv.Perm (Fin k))
    (h : HasUpperRightZeroBlock (A.submatrix id σ)) :
    HasUpperRightZeroBlock A := by
  obtain ⟨P, τ, m', k', hP, hm'1, hm'm, hk'2m', hk'k, hzero⟩ := h
  refine ⟨P, τ.trans σ, m', k', hP, hm'1, hm'm, hk'2m', hk'k, fun r c hr hc ↦ ?_⟩
  simpa [Matrix.mul_apply, Matrix.submatrix_apply] using hzero r c hr hc

/-- Permuting columns of `A` preserves `IsTame`. -/
theorem isTame_submatrix_perm_iff {F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (σ : Equiv.Perm (Fin k)) :
    IsTame (A.submatrix id σ) ↔ IsTame A := by
  rw [isTame_iff, isTame_iff]
  refine not_congr ⟨hasUpperRightZeroBlock_submatrix_perm σ, fun h ↦ ?_⟩
  have hsub : (A.submatrix id σ).submatrix id σ.symm = A := by
    ext i j
    simp
  exact hasUpperRightZeroBlock_submatrix_perm σ.symm (hsub.symm ▸ h)

/-- Permuting columns of `A` by `σ` corresponds to precomposing solution tuples by `σ`. -/
theorem isSolution_submatrix_perm_iff {F : Type*} [Semiring F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (σ : Equiv.Perm (Fin k)) (x : Fin k → (Fin n → F)) :
    IsSolution (A.submatrix id σ) (x ∘ σ) ↔ IsSolution A x := by
  simp only [isSolution_iff, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact forall_congr' fun i ↦ by rw [Equiv.sum_comp σ (fun j ↦ A i j • x j)]

private lemma affineRankTuple_comp_equiv {F ι₁ ι₂ : Type*} [Field F] [Fintype ι₁] [Fintype ι₂]
    {n : ℕ} (x : ι₂ → (Fin n → F)) (e : ι₁ ≃ ι₂) :
    affineRankTuple (x ∘ e) = affineRankTuple x := by
  classical
  rw [affineRankTuple_eq_affineRank_image, affineRankTuple_eq_affineRank_image]
  congr 1
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

private lemma exists_blockPerm {r t k : ℕ} (hpart : r + r + t = k)
    {I₁ I₂ : Finset (Fin k)} (hdisj : Disjoint I₁ I₂) (hI₁ : I₁.card = r) (hI₂ : I₂.card = r) :
    ∃ (σ : Equiv.Perm (Fin k)) (e₁ : Fin r ≃ ↥I₁) (e₂ : Fin r ≃ ↥I₂),
      (∀ i : Fin r, σ (Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i))) = (e₁ i).1) ∧
      (∀ i : Fin r, σ (Fin.cast hpart (Fin.castAdd t (Fin.natAdd r i))) = (e₂ i).1) := by
  classical
  let I₃ : Finset (Fin k) := Finset.univ \ (I₁ ∪ I₂)
  have hI₃ : I₃.card = t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, hI₁, hI₂]
    omega
  let e₁ : Fin r ≃ ↥I₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI₁])).symm
  let e₂ : Fin r ≃ ↥I₂ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI₂])).symm
  let e₃ : Fin t ≃ ↥I₃ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI₃])).symm
  let f : Fin k → Fin k :=
    joinThree hpart (fun i ↦ (e₁ i).1) (fun i ↦ (e₂ i).1) (fun i ↦ (e₃ i).1)
  have hsurj : Surjective f := by
    intro j
    by_cases hj₁ : j ∈ I₁
    · exact ⟨Fin.cast hpart (Fin.castAdd t (Fin.castAdd r (e₁.symm ⟨j, hj₁⟩))), by simp [f]⟩
    · by_cases hj₂ : j ∈ I₂
      · exact ⟨Fin.cast hpart (Fin.castAdd t (Fin.natAdd r (e₂.symm ⟨j, hj₂⟩))), by simp [f]⟩
      · have hj₃ : j ∈ I₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [hj₁, hj₂]⟩
        exact ⟨Fin.cast hpart (Fin.natAdd (r + r) (e₃.symm ⟨j, hj₃⟩)), by simp [f]⟩
  refine ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj), e₁, e₂,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [f]
  · simp [f]

/-- Pigeonhole column-permutation reduction to `solutionsBlockMaxRankFinset`: if `r ≤ m`,
`r + r + t = 2 * m + 1`, `A : Matrix (Fin m) (Fin (2 * m + 1)) F` is tame and row-balanced, and
every solution to `A` contained in `S` has affine rank at most `r`, then there exists a column
permutation `σ` such that `solutionsBlockMaxRankFinset hpart (A.submatrix id σ) S` captures at
least a `((2m + 1).choose r * (2m + 1 - r).choose r)⁻¹` fraction of `solutionsRankGeFinset A S r`,
while every solution to `A.submatrix id σ` in `S` still has affine rank at most `r`. -/
theorem exists_perm_card_solutionsRankGeFinset_le_blockMaxRank
    {F : Type*} [Field F] {m r t n : ℕ} (hrm : r ≤ m) (hpart : r + r + t = 2 * m + 1)
    {A : Matrix (Fin m) (Fin (2 * m + 1)) F} (htame : IsTame A) (hbal : IsRowBalanced A)
    (S : Finset (Fin n → F))
    (hmax : ∀ x : Fin (2 * m + 1) → (Fin n → F),
      ContainedInTuple S x → IsSolution A x → affineRankTuple x ≤ r) :
    ∃ σ : Equiv.Perm (Fin (2 * m + 1)),
      ((solutionsRankGeFinset A S r).card : ℝ) ≤
        ((Nat.choose (2 * m + 1) r * Nat.choose (2 * m + 1 - r) r : ℕ) : ℝ) *
          ((solutionsBlockMaxRankFinset hpart (A.submatrix id σ) S).card : ℝ) ∧
      ∀ w : Fin (2 * m + 1) → S,
        IsSolution (A.submatrix id σ) (fun j ↦ (w j).1) →
          affineRankTuple (fun j ↦ (w j).1) ≤ r := by
  classical
  let k := 2 * m + 1
  let D : Finset (Σ _ : Finset (Fin k), Finset (Fin k)) :=
    (Finset.powersetCard r (Finset.univ : Finset (Fin k))).sigma
      fun I₁ ↦ Finset.powersetCard r (Finset.univ \ I₁)
  have hD_card : D.card = Nat.choose k r * Nat.choose (k - r) r := by
    rw [Finset.card_sigma]
    have hcongr : ∀ I₁ ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
        (Finset.powersetCard r (Finset.univ \ I₁)).card = Nat.choose (k - r) r := by
      intro I₁ hI₁
      have hcard₁ : I₁.card = r := (Finset.mem_powersetCard.mp hI₁).2
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I₁),
        Finset.card_univ, Fintype.card_fin, hcard₁]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hD_pos : 0 < D.card := by
    rw [hD_card]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  let fiber : (Σ _ : Finset (Fin k), Finset (Fin k)) → Finset (Fin k → (Fin n → F)) :=
    fun p ↦ (solutionsRankGeFinset A S r).filter
      fun x ↦ affineRankRestrict x p.1 = r ∧ affineRankRestrict x p.2 = r
  have hcover : solutionsRankGeFinset A S r ⊆ D.biUnion fiber := by
    intro x hx
    obtain ⟨hxS, hsol, hr_le⟩ := mem_solutionsRankGeFinset_iff.mp hx
    have hx_eq : affineRankTuple x = r := le_antisymm (hmax x hxS hsol) hr_le
    obtain ⟨I₁, I₂, hdisj, hI₁, hI₂, hrk₁, hrk₂⟩ :=
      exists_disjoint_subsets_affineRankRestrict_eq A hbal htame htame.rank_eq hsol hx_eq hrm
    refine Finset.mem_biUnion.mpr ⟨⟨I₁, I₂⟩, ?_, Finset.mem_filter.mpr ⟨hx, hrk₁, hrk₂⟩⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₁⟩, ?_⟩
    refine Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_, hI₂⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_right.mp hdisj hu⟩
  obtain ⟨p₀, hp₀D, hp₀_max⟩ :=
    Finset.exists_max_image D (fun p ↦ (fiber p).card) (Finset.card_pos.mp hD_pos)
  obtain ⟨hp₀_1, hp₀_2⟩ := Finset.mem_sigma.mp hp₀D
  have hI₁_card : p₀.1.card = r := (Finset.mem_powersetCard.mp hp₀_1).2
  obtain ⟨hI₂_sub, hI₂_card⟩ := Finset.mem_powersetCard.mp hp₀_2
  have hdisj₀ : Disjoint p₀.1 p₀.2 :=
    Finset.disjoint_right.mpr fun u hu₂ ↦ (Finset.mem_sdiff.mp (hI₂_sub hu₂)).2
  obtain ⟨σ, e₁, e₂, hσ₁, hσ₂⟩ := exists_blockPerm hpart hdisj₀ hI₁_card hI₂_card
  have htot_le : (solutionsRankGeFinset A S r).card ≤ D.card * (fiber p₀).card := by
    calc (solutionsRankGeFinset A S r).card
        ≤ (D.biUnion fiber).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ D, (fiber p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ D, (fiber p₀).card := Finset.sum_le_sum fun p hp ↦ hp₀_max p hp
      _ = D.card * (fiber p₀).card := by rw [Finset.sum_const, smul_eq_mul]
  let toTuple : (Fin k → S) → (Fin k → (Fin n → F)) := fun w u ↦ (w (σ.symm u)).1
  have hfib_sub : fiber p₀ ⊆
      (solutionsBlockMaxRankFinset hpart (A.submatrix id σ) S).image toTuple := by
    intro x hx
    obtain ⟨hx_sol_rk, hrk₁, hrk₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxS, hsol, hr_le⟩ := mem_solutionsRankGeFinset_iff.mp hx_sol_rk
    have hx_eq : affineRankTuple x = r := le_antisymm (hmax x hxS hsol) hr_le
    let w : Fin k → S := fun j ↦ ⟨x (σ j), hxS (σ j)⟩
    refine Finset.mem_image.mpr ⟨w, mem_solutionsBlockMaxRankFinset_iff.mpr ?_, ?_⟩
    · refine ⟨(isSolution_submatrix_perm_iff A σ x).mpr hsol, ?_, ?_, ?_⟩
      · exact (affineRankTuple_comp_equiv x σ).trans hx_eq
      · have hf₁ : (fun i : Fin r ↦ ((splitThreeEquiv hpart w).1 i).1) =
            (fun u : p₀.1 ↦ x u.1) ∘ e₁ :=
          funext fun i ↦ by simp only [splitThreeEquiv_fst, Function.comp_apply, w, hσ₁ i]
        rw [hf₁, affineRankTuple_comp_equiv, ← affineRankRestrict_def]
        exact hrk₁
      · have hf₂ : (fun i : Fin r ↦ ((splitThreeEquiv hpart w).2.1 i).1) =
            (fun u : p₀.2 ↦ x u.1) ∘ e₂ :=
          funext fun i ↦ by simp only [splitThreeEquiv_snd_fst, Function.comp_apply, w, hσ₂ i]
        rw [hf₂, affineRankTuple_comp_equiv, ← affineRankRestrict_def]
        exact hrk₂
    · ext u
      simp [toTuple, w]
  have hfib_le : (fiber p₀).card ≤
      (solutionsBlockMaxRankFinset hpart (A.submatrix id σ) S).card :=
    (Finset.card_le_card hfib_sub).trans Finset.card_image_le
  have hnat_le : (solutionsRankGeFinset A S r).card ≤
      (Nat.choose k r * Nat.choose (k - r) r) *
        (solutionsBlockMaxRankFinset hpart (A.submatrix id σ) S).card := by
    rw [← hD_card]
    exact htot_le.trans (Nat.mul_le_mul_left D.card hfib_le)
  refine ⟨σ, ?_, fun w hw ↦ ?_⟩
  · exact_mod_cast hnat_le
  · let x : Fin k → (Fin n → F) := fun u ↦ (w (σ.symm u)).1
    have hw_eq : (fun j ↦ (w j).1) = x ∘ σ := by
      ext j
      simp [x]
    have hxS : ContainedInTuple S x := fun u ↦ (w (σ.symm u)).2
    have hsol_x : IsSolution A x :=
      (isSolution_submatrix_perm_iff A σ x).mp (hw_eq ▸ hw)
    rw [hw_eq, affineRankTuple_comp_equiv]
    exact hmax x hxS hsol_x

/-! ### 3. Inductive Step via Supersaturation and Polynomial Contraction -/

private lemma exists_rpow_gt_const {q α K : ℝ} (hq : 1 < q) (hα : 0 < α) (hK : 0 < K) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, K < q ^ (α * (n : ℝ)) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hden : 0 < α * Real.log q := mul_pos hα hlogq
  let N₀ : ℕ := ⌊max 0 (Real.log K / (α * Real.log q))⌋₊ + 1
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_gt : max 0 (Real.log K / (α * Real.log q)) < (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (max 0 (Real.log K / (α * Real.log q)))
    have hn_cast : (⌊max 0 (Real.log K / (α * Real.log q))⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hn
    exact hlt.trans_le hn_cast
  have hdiv_lt : Real.log K / (α * Real.log q) < (n : ℝ) :=
    (le_max_right 0 _).trans_lt hn_gt
  have hlog_lt : Real.log K < Real.log (q ^ (α * (n : ℝ))) := by
    rw [Real.log_rpow hq_pos]
    have hm := (div_lt_iff₀ hden).mp hdiv_lt
    linarith
  exact (Real.log_lt_log_iff hK (Real.rpow_pos_of_pos hq_pos _)).mp hlog_lt

/-- Inductive affine-rank step for `m × (2m + 1)` tame row-balanced systems over a finite field
`F`: if `1 ≤ r`, `r ≤ m`, and `ForcesSolutionsOfRank A r`, then
`ForcesSolutionsOfRank A (r + 1)`. -/
theorem forcesSolutionsOfRank_succ_of_isTame {F : Type*} [Field F] [Fintype F] {m r : ℕ}
    {A : Matrix (Fin m) (Fin (2 * m + 1)) F} (htame : IsTame A) (hbal : IsRowBalanced A)
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (hPr : ForcesSolutionsOfRank A r) :
    ForcesSolutionsOfRank A (r + 1) := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  obtain ⟨δ_r, hδ_r, n_r, hforce_r⟩ := forcesSolutionsOfRank_iff_Ioc.mp hPr
  have hδ_r_pos : 0 < δ_r := hδ_r.1
  obtain ⟨ε₀, ⟨hε₀_pos, hε₀_lt1⟩, hmono_lt⟩ := exists_eps_reducedMonomialCount_lt F m
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hε_lt_ε₀ : ε < ε₀ := half_lt_self hε₀_pos
  have h1_sub_ε : 0 < 1 - ε := by dsimp [ε]; linarith
  have hr_cast : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
  have hden_δ : 0 < (r : ℝ) - 1 + 2 * δ_r := by linarith
  let δ_next : ℝ := min (δ_r / 2) (ε * δ_r / ((r : ℝ) - 1 + 2 * δ_r))
  have hδ_next_pos : 0 < δ_next :=
    lt_min (half_pos hδ_r_pos) (div_pos (mul_pos hε_pos hδ_r_pos) hden_δ)
  have hδ_next_lt : δ_next < δ_r := (min_le_left _ _).trans_lt (half_lt_self hδ_r_pos)
  have hδ_next_Ioo : δ_next ∈ Set.Ioo 0 δ_r := ⟨hδ_next_pos, hδ_next_lt⟩
  have hsup_eps_le : supersatEps r δ_r δ_next ≤ ε := by
    rw [supersatEps_def]
    have hle := min_le_right (δ_r / 2) (ε * δ_r / ((r : ℝ) - 1 + 2 * δ_r))
    calc δ_next * (((r : ℝ) - 1 + 2 * δ_r) / δ_r)
        ≤ (ε * δ_r / ((r : ℝ) - 1 + 2 * δ_r)) * (((r : ℝ) - 1 + 2 * δ_r) / δ_r) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg hden_δ.le hδ_r_pos.le)
      _ = ε := by
          have h1 : δ_r ≠ 0 := hδ_r_pos.ne'
          have h2 : (r : ℝ) - 1 + 2 * δ_r ≠ 0 := hden_δ.ne'
          field_simp [h1, h2]
  let t : ℕ := 2 * m + 1 - 2 * r
  have ht_pos : 1 ≤ t := by omega
  have hpart : r + r + t = 2 * m + 1 := by omega
  let α_q : ℝ := ((q : ℝ) - 1) / ((q : ℝ) * (q : ℝ) ^ (2 * r * (r - 1)) * (q : ℝ) ^ (r * t))
  have hα_q_pos : 0 < α_q := div_pos (by linarith) (by positivity)
  let B_binom : ℝ := ((Nat.choose (2 * m + 1) r * Nat.choose (2 * m + 1 - r) r : ℕ) : ℝ)
  have hB_binom_pos : 0 < B_binom :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  let C_main : ℝ := α_q * (supersatConst q r δ_r / B_binom)
  have hC_main_pos : 0 < C_main :=
    mul_pos hα_q_pos (div_pos (supersatConst_pos hq2 r δ_r) hB_binom_pos)
  have hC4_pos : 0 < C_main / 4 := by positivity
  let K₁ : ℝ := (t : ℝ) * ((r : ℝ) * (q : ℝ) ^ (r - 1 + r * (r - 1) + r * t))
  have hK₁_pos : 0 < K₁ := by
    have ht_cast : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht_pos
    positivity
  obtain ⟨N₁, hN₁⟩ := hmono_lt 1 le_rfl (K₁ / (C_main / 4)) (div_pos hK₁_pos hC4_pos)
  let K₂ : ℝ := 2 * (r : ℝ) * (q : ℝ) ^ (r - 1)
  have hK₂_pos : 0 < K₂ := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_rpow_gt_const hq1 h1_sub_ε (div_pos hK₂_pos hC4_pos)
  obtain ⟨N₃, hN₃⟩ := hmono_lt r hr1 (2 / (C_main / 4)) (div_pos two_pos hC4_pos)
  let N₀ : ℕ := max (max (supersatThreshold n_r δ_r δ_next) N₁) (max N₂ N₃)
  refine ⟨δ_next, hδ_next_pos, N₀, fun n hn S hS ↦ ?_⟩
  have hn_sup : supersatThreshold n_r δ_r δ_next ≤ n :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₃ : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  by_contra hno
  have hmax : ∀ x : Fin (2 * m + 1) → (Fin n → F),
      ContainedInTuple S x → IsSolution A x → affineRankTuple x ≤ r := by
    intro x hxS hsol
    by_contra hgt
    have hr1_le : r + 1 ≤ affineRankTuple x := by omega
    exact hno ⟨x, mem_solutionsRankGeFinset_iff.mpr ⟨hxS, hsol, hr1_le⟩⟩
  let d_n : ℝ := (n : ℝ) * ((q : ℝ) - 1) * ((m : ℝ) / (2 * (m : ℝ) + 1))
  let X : ℝ := (q : ℝ) ^ ((r : ℝ) * (n : ℝ) - ε * (n : ℝ))
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hq_pos _
  have hX_le_sup : X ≤ (q : ℝ) ^ ((r : ℝ) * (n : ℝ) - supersatEps r δ_r δ_next * (n : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hsup_card :=
    card_solutionsRankGeFinset_ge_of_supersat hbal hr1 hδ_r hforce_r hδ_next_Ioo hn_sup hS
  have hT₁_ge : supersatConst q r δ_r * X ≤ ((solutionsRankGeFinset A S r).card : ℝ) :=
    (mul_le_mul_of_nonneg_left hX_le_sup (supersatConst_pos hq2 r δ_r).le).trans hsup_card
  obtain ⟨σ, hσ_card, hσ_max⟩ :=
    exists_perm_card_solutionsRankGeFinset_le_blockMaxRank hrm hpart htame hbal S hmax
  let A' := A.submatrix id σ
  have hT₂_ge : (supersatConst q r δ_r / B_binom) * X ≤
      ((solutionsBlockMaxRankFinset hpart A' S).card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB_binom_pos, mul_comm _ B_binom]
    exact hT₁_ge.trans hσ_card
  have hmain_ge : C_main * X ≤ α_q * ((solutionsBlockMaxRankFinset hpart A' S).card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hT₂_ge hα_q_pos.le
    simpa only [C_main, mul_assoc] using this
  obtain ⟨S', hS', extEquiv, -, hdiff_le, hext_apply⟩ :=
    exists_support_and_factorizedExtension S d_n t
  obtain ⟨h, hrk_ge⟩ := exists_contractedMatrix_solutionsIndicator_rank_ge hr1 hpart A' hS'
    (fun f ↦ (extEquiv f).1) hext_apply hσ_max
  have hrk_le := rank_contractedMatrix_solutionsIndicator_le hpart A' S (extEquiv h)
  have hpow_split : (q : ℝ) ^ ((r - 1) * n) = (q : ℝ) ^ (((r : ℝ) - 1) * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
  have herr₁ : (t : ℝ) * ((S \ S').card : ℝ) *
      ((r : ℝ) * (q : ℝ) ^ (r - 1 + r * (r - 1) + r * t)) * (q : ℝ) ^ ((r - 1) * n) <
      (C_main / 4) * X := by
    have hdiff_real : ((S \ S').card : ℝ) ≤ (reducedMonomialCount q n d_n : ℝ) := by
      exact_mod_cast hdiff_le
    have h1 := hN₁ n hn₁
    simp only [one_mul, Nat.cast_one] at h1
    have h1' : K₁ * (reducedMonomialCount q n d_n : ℝ) <
        (C_main / 4) * (q : ℝ) ^ ((n : ℝ) - ε * (n : ℝ)) := by
      have hexp_le : (q : ℝ) ^ ((n : ℝ) - ε₀ * (n : ℝ)) ≤ (q : ℝ) ^ ((n : ℝ) - ε * (n : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hm := mul_lt_mul_of_pos_left (h1.trans_le hexp_le) hC4_pos
      rwa [← mul_assoc, mul_div_cancel₀ _ hC4_pos.ne'] at hm
    have hmul_pow : ((C_main / 4) * (q : ℝ) ^ ((n : ℝ) - ε * (n : ℝ))) *
        (q : ℝ) ^ ((r - 1) * n) = (C_main / 4) * X := by
      rw [mul_assoc, hpow_split, ← Real.rpow_add hq_pos]
      congr 2
      ring
    calc (t : ℝ) * ((S \ S').card : ℝ) *
          ((r : ℝ) * (q : ℝ) ^ (r - 1 + r * (r - 1) + r * t)) * (q : ℝ) ^ ((r - 1) * n)
        = K₁ * ((S \ S').card : ℝ) * (q : ℝ) ^ ((r - 1) * n) := by dsimp [K₁]; ring
      _ ≤ K₁ * (reducedMonomialCount q n d_n : ℝ) * (q : ℝ) ^ ((r - 1) * n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_real hK₁_pos.le)
            (by positivity)
      _ < ((C_main / 4) * (q : ℝ) ^ ((n : ℝ) - ε * (n : ℝ))) * (q : ℝ) ^ ((r - 1) * n) :=
          mul_lt_mul_of_pos_right h1' (by positivity)
      _ = (C_main / 4) * X := hmul_pow
  have herr₂ : K₂ * (q : ℝ) ^ ((r - 1) * n) < (C_main / 4) * X := by
    have h2 := mul_lt_mul_of_pos_left (hN₂ n hn₂) hC4_pos
    rw [mul_div_cancel₀ _ hC4_pos.ne'] at h2
    have hm := mul_lt_mul_of_pos_right h2 (show (0 : ℝ) < (q : ℝ) ^ ((r - 1) * n) by positivity)
    refine hm.trans_eq ?_
    rw [mul_assoc, hpow_split, ← Real.rpow_add hq_pos]
    congr 2
    ring
  have hup_lt : ((2 * reducedMonomialCount q (r * n) ((r : ℝ) * d_n) : ℕ) : ℝ) <
      (C_main / 4) * X := by
    have h3 := hN₃ n hn₃
    have hexp_le : (q : ℝ) ^ ((r : ℝ) * (n : ℝ) - ε₀ * (n : ℝ)) ≤ X := by
      refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hm := mul_lt_mul_of_pos_left (h3.trans_le hexp_le) hC4_pos
    rw [← mul_assoc, mul_div_cancel₀ _ hC4_pos.ne'] at hm
    push_cast
    exact hm
  have hrk_real_le :
      ((contractedMatrix hpart (solutionsIndicator A' S) (extEquiv h).1).rank : ℝ) ≤
        ((2 * reducedMonomialCount q (r * n) ((r : ℝ) * d_n) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hrk_le
  change α_q * ((solutionsBlockMaxRankFinset hpart A' S).card : ℝ) -
      ((t : ℝ) * ((S \ S').card : ℝ) * ((r : ℝ) * (q : ℝ) ^ (r - 1 + r * (r - 1) + r * t)) +
        K₂) * (q : ℝ) ^ ((r - 1) * n) ≤
      ((contractedMatrix hpart (solutionsIndicator A' S) (extEquiv h).1).rank : ℝ) at hrk_ge
  rw [add_mul] at hrk_ge
  have hCX_pos : 0 < C_main * X := mul_pos hC_main_pos hX_pos
  linarith

/-! ### 4. Odd-Column Case, General Tame Systems, and Moderateness -/

private lemma forcesSolutionsOfRank_all_of_isTame_oddCols {F : Type*} [Field F] [Fintype F]
    {m : ℕ} {A : Matrix (Fin m) (Fin (2 * m + 1)) F} (htame : IsTame A) (hbal : IsRowBalanced A) :
    ∀ j : ℕ, j ≤ m → ForcesSolutionsOfRank A (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact forcesSolutionsOfRank_one (by omega) hbal
  | succ j ih =>
    intro hjm
    exact forcesSolutionsOfRank_succ_of_isTame htame hbal (by omega) hjm (ih (by omega))

/-- Every tame, row-balanced `m × (2m + 1)` matrix over a finite field is temperate. -/
theorem isTemperate_of_isTame_oddCols {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {A : Matrix (Fin m) (Fin (2 * m + 1)) F} (htame : IsTame A) (hbal : IsRowBalanced A) :
    IsTemperate A := by
  obtain ⟨δ, hδ, n₀, hforce⟩ :=
    forcesSolutionsOfRank_all_of_isTame_oddCols htame hbal m le_rfl
  refine ⟨δ, hδ, 1, zero_lt_one, n₀, fun n hn S hno ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  rw [one_mul] at hgt
  obtain ⟨x, hx⟩ := hforce n hn S hgt.le
  obtain ⟨hxS, hsol, hm1_le⟩ := mem_solutionsRankGeFinset_iff.mp hx
  have hrank : A.rank = m := htame.rank_eq
  have hle_sub := affineRankTuple_le_sub_of_isSolution hbal hrank hsol
  have heq_sub : affineRankTuple x = 2 * m + 1 - m := by omega
  have hgen : IsGenericSolution A x :=
    (affineRankTuple_eq_sub_iff_isGenericSolution hbal hrank hsol).mp heq_sub
  exact hno ⟨x, hxS, hgen⟩

/-- Every tame, row-balanced `m × k` matrix over a finite field is temperate. -/
theorem isTemperate_of_isTame {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (htame : IsTame A) (hbal : IsRowBalanced A) :
    IsTemperate A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, 0, fun n _ S hno ↦ False.elim (hno ?_)⟩
      refine ⟨Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, ?_⟩
      ext μ
      have hμ : μ = 0 := funext fun j ↦ j.elim0
      rw [hμ]
      exact ⟨fun _ ↦ (rowSpace A).zero_mem, fun _ ↦ (annBal Fin.elim0).zero_mem⟩
    · have hk1 : 2 * 0 + 1 ≤ k := hk
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · exact isTemperate_of_isTame_oddCols htame hbal
      · obtain ⟨m', _, hk_le, A', htame', hbal', _, _, hgen⟩ :=
          exists_tame_extension_oddCols htame hbal hlt
        exact isTemperate_of_tame_extension hgen (isTemperate_of_isTame_oddCols htame' hbal')
  · have h2m1 : 2 * m + 1 ≤ k := (htame.rank_eq_and_two_mul_add_one_le hm).2
    rcases eq_or_lt_of_le h2m1 with rfl | hlt
    · exact isTemperate_of_isTame_oddCols htame hbal
    · obtain ⟨m', _, hk_le, A', htame', hbal', _, _, hgen⟩ :=
        exists_tame_extension_oddCols htame hbal hlt
      exact isTemperate_of_tame_extension hgen (isTemperate_of_isTame_oddCols htame' hbal')

/-- A tame matrix over a field never implies a two-variable equality `x j₁ - x j₂ = 0` for
distinct column indices `j₁ ≠ j₂`. -/
theorem IsTame.not_single_sub_single_mem_rowSpace {F : Type*} [Field F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (htame : IsTame A) (j₁ j₂ : Fin k) (hne : j₁ ≠ j₂) :
    Pi.single j₁ (1 : F) - Pi.single j₂ 1 ∉ rowSpace A := by
  classical
  intro hmem
  obtain ⟨c, hc⟩ := mem_rowSpace_iff_exists_vecMul.mp hmem
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hj₁ := congr_fun hc j₁
    simp [hc0, Matrix.vecMul, dotProduct, hne] at hj₁
  let U : Finset (Fin k) := Finset.univ \ {j₁, j₂}
  have hU_ne : U ≠ Finset.univ := fun heq ↦ by
    have : j₁ ∈ U := heq ▸ Finset.mem_univ j₁
    simp [U] at this
  have hk2 : 2 ≤ k := by
    have hcard := Finset.card_le_univ ({j₁, j₂} : Finset (Fin k))
    simpa [Finset.card_pair hne] using hcard
  have hU_card : U.card = k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne]
  let B : Matrix (Fin m) U F := A.submatrix id ((↑) : U → Fin k)
  have hc_ker : c ∈ LinearMap.ker (Bᵀ).mulVecLin := by
    rw [LinearMap.mem_ker]
    ext u
    have hu_mem := Finset.mem_sdiff.mp u.2
    have hu_ne : u.1 ≠ j₁ ∧ u.1 ≠ j₂ := by simpa using hu_mem.2
    have hcu := congr_fun hc u.1
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hu_ne.1, Pi.single_eq_of_ne hu_ne.2,
      sub_zero] at hcu
    simpa [B, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      mul_comm] using hcu
  have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker (Bᵀ).mulVecLin) := by
    have hle : Submodule.span F {c} ≤ LinearMap.ker (Bᵀ).mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc_ker)
    simpa [finrank_span_singleton hc_ne] using Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (Bᵀ).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrng : Module.finrank F (LinearMap.range (Bᵀ).mulVecLin) = colRank A U := by
    change (Bᵀ).rank = colRank A U
    rw [Matrix.rank_transpose, colRank_eq_submatrix_rank]
  rw [hrng] at hrn
  have hcol_bound := (isTame_iff_colRank_bound htame.rank_eq).mp htame U hU_ne
  omega

/-- Every tame, row-balanced matrix over a finite field is moderate. -/
theorem IsTame.isModerate {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (htame : IsTame A) (hbal : IsRowBalanced A) :
    IsModerate A :=
  (isTemperate_of_isTame htame hbal).isModerate htame.not_single_sub_single_mem_rowSpace

end Papers.arxiv_2112_12620
