module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Le, Alexei Novikov, "Thresholding
   Greedy Pursuit for Sparse Recovery Problems", arXiv:2103.11893 (v1),
   https://arxiv.org/abs/2103.11893. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Thresholding Greedy Pursuit (TGP) Algorithm and Orthogonal Projections

This module formalizes the basic definitions, orthogonal projection identities, mutual coherence,
and iterative Thresholding Greedy Pursuit (TGP) algorithm from Sections 1.2–1.3 of Hai Le and
Alexei Novikov, "Thresholding Greedy Pursuit for Sparse Recovery Problems" (`arXiv:2103.11893v1`).

## Main Definitions and Results

* `Papers.arxiv_2103_11893.col` and `HasUnitColumns`: column vectors of a complex measurement
  matrix `A : Matrix (Fin N) (Fin K) ℂ` in `EuclideanSpace ℂ (Fin N)` and column normalization.
* `Papers.arxiv_2103_11893.support` and `submatrix`: index support of a signal `x : Fin K → ℂ`
  in the sparse recovery model `A *ᵥ x + e = b` and column restriction `A_S`.
* `Papers.arxiv_2103_11893.colSpan`, `orthCompProj`, and `submatrixProj`: column span `S_A(S)`,
  orthogonal complement projection `I - P_S`, and the pseudoinverse formula
  `A_S (A_Sᴴ A_S)⁻¹ A_Sᴴ`, with `toEuclideanCLM_submatrixProj_eq_starProjection` proving equality
  with `(colSpan A S).starProjection` when `A_Sᴴ A_S` is invertible.
* `Papers.arxiv_2103_11893.mutualCoherence`: mutual coherence `\mu = max_{i ≠ j} |⟪a_i, a_j⟫|`.
* `Papers.arxiv_2103_11893.tgpProxy`, `tgpThreshold`, `tgpSupp`, `tgpStep`, `tgpIter`,
  `tgpOutput`, and `tgpRecoveredSignal`: the TGP iteration and recovered signal (Section 1.3),
  together with monotonicity (`tgpIter_fst_mono`), new-support disjointness
  (`disjoint_tgpIter_fst_newSupp`), finite termination in at most `K` steps
  (`tgpIter_eq_of_ge_card`), and least-squares projection
  (`toLp_mulVec_tgpRecoveredSignal_eq_starProjection`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_11893

open scoped InnerProductSpace NNReal Matrix

noncomputable section

/-! ### Columns, Normalization, Support, and Submatrices -/

/-- The `i`-th column of a complex `N × K` matrix `A`, viewed in `EuclideanSpace ℂ (Fin N)`. -/
@[expose] def col {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (i : Fin K) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun r ↦ A r i

theorem col_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (i : Fin K) :
    col A i = WithLp.toLp 2 fun r ↦ A r i :=
  rfl

@[simp]
theorem col_apply {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (i : Fin K) (r : Fin N) :
    col A i r = A r i :=
  rfl

/-- Every column of `A` has unit `ℓ₂`-norm. -/
@[expose] def HasUnitColumns {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) : Prop :=
  ∀ i : Fin K, ‖col A i‖ = 1

theorem hasUnitColumns_iff {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) :
    HasUnitColumns A ↔ ∀ i : Fin K, ‖col A i‖ = 1 :=
  Iff.rfl

/-- The support `supp(x) = {i | x i ≠ 0}` of a signal vector `x : Fin K → ℂ`. -/
@[expose] def support {K : ℕ} (x : Fin K → ℂ) : Finset (Fin K) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

theorem support_def {K : ℕ} (x : Fin K → ℂ) :
    support x = Finset.univ.filter fun i ↦ x i ≠ 0 :=
  rfl

@[simp]
theorem mem_support_iff {K : ℕ} (x : Fin K → ℂ) (i : Fin K) :
    i ∈ support x ↔ x i ≠ 0 := by
  simp [support]

@[simp]
theorem support_zero {K : ℕ} :
    support (0 : Fin K → ℂ) = ∅ := by
  ext i
  simp

/-- The column submatrix `A_S` formed by restricting `A` to columns indexed by `S`. -/
@[expose] def submatrix {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    Matrix (Fin N) S ℂ :=
  fun r j ↦ A r j.1

theorem submatrix_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    submatrix A S = fun r j ↦ A r j.1 :=
  rfl

@[simp]
theorem submatrix_apply {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K))
    (r : Fin N) (j : S) :
    submatrix A S r j = A r j.1 :=
  rfl

/-! ### Column Span and Orthogonal Projections -/

/-- The complex linear subspace spanned by the columns of `A` indexed by `S`. -/
@[expose] def colSpan {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  Submodule.span ℂ ((fun i ↦ col A i) '' (S : Set (Fin K)))

theorem colSpan_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    colSpan A S = Submodule.span ℂ ((fun i ↦ col A i) '' (S : Set (Fin K))) :=
  rfl

theorem col_mem_colSpan {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) {S : Finset (Fin K)}
    {i : Fin K} (hi : i ∈ S) :
    col A i ∈ colSpan A S :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem colSpan_mono {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) {S T : Finset (Fin K)}
    (hST : S ⊆ T) :
    colSpan A S ≤ colSpan A T :=
  Submodule.span_mono (Set.image_mono hST)

@[simp]
theorem colSpan_empty {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) :
    colSpan A ∅ = ⊥ := by
  simp [colSpan]

/-- Orthogonal projection onto the orthogonal complement `(colSpan A S)ᗮ`. -/
@[expose] def orthCompProj {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ContinuousLinearMap.id ℂ _ - (colSpan A S).starProjection

theorem orthCompProj_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    orthCompProj A S = ContinuousLinearMap.id ℂ _ - (colSpan A S).starProjection :=
  rfl

theorem orthCompProj_apply {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K))
    (v : EuclideanSpace ℂ (Fin N)) :
    orthCompProj A S v = v - (colSpan A S).starProjection v :=
  rfl

theorem orthCompProj_eq_orthogonal_starProjection {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (S : Finset (Fin K)) :
    orthCompProj A S = (colSpan A S)ᗮ.starProjection :=
  ((colSpan A S).starProjection_orthogonal).symm

theorem orthCompProj_mem_orthogonal {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (S : Finset (Fin K)) (v : EuclideanSpace ℂ (Fin N)) :
    orthCompProj A S v ∈ (colSpan A S)ᗮ := by
  rw [orthCompProj_eq_orthogonal_starProjection]
  exact Submodule.starProjection_apply_mem _ v

theorem inner_col_orthCompProj_eq_zero {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    {S : Finset (Fin K)} {i : Fin K} (hi : i ∈ S) (v : EuclideanSpace ℂ (Fin N)) :
    ⟪col A i, orthCompProj A S v⟫_ℂ = 0 := by
  have hmem := orthCompProj_mem_orthogonal A S v
  rw [Submodule.mem_orthogonal] at hmem
  exact hmem (col A i) (col_mem_colSpan A hi)

/-- The matrix formula `A_S (A_Sᴴ A_S)⁻¹ A_Sᴴ` for the orthogonal projection onto `colSpan A S`. -/
@[expose] def submatrixProj {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    Matrix (Fin N) (Fin N) ℂ :=
  submatrix A S * ((submatrix A S)ᴴ * submatrix A S)⁻¹ * (submatrix A S)ᴴ

theorem submatrixProj_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    submatrixProj A S =
      submatrix A S * ((submatrix A S)ᴴ * submatrix A S)⁻¹ * (submatrix A S)ᴴ :=
  rfl

private theorem toLp_submatrix_mulVec_eq_sum {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (S : Finset (Fin K)) (c : S → ℂ) :
    WithLp.toLp 2 (submatrix A S *ᵥ c) = ∑ j : S, c j • col A j.1 := by
  ext r
  simp [Matrix.mulVec, dotProduct, mul_comm]

private theorem mem_colSpan_iff_exists_submatrix_mulVec {N K : ℕ}
    (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) (v : EuclideanSpace ℂ (Fin N)) :
    v ∈ colSpan A S ↔ ∃ c : S → ℂ, WithLp.toLp 2 (submatrix A S *ᵥ c) = v := by
  have himg : ((fun i ↦ col A i) '' (S : Set (Fin K))) = Set.range (fun j : S ↦ col A j.1) := by
    ext x
    simp
  rw [colSpan, himg, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, toLp_submatrix_mulVec_eq_sum A S c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (toLp_submatrix_mulVec_eq_sum A S c).symm⟩

private theorem conjTranspose_submatrix_mulVec_eq_zero_of_mem_orthogonal {N K : ℕ}
    (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) {w : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ (colSpan A S)ᗮ) :
    (submatrix A S)ᴴ *ᵥ w.ofLp = 0 := by
  ext j
  rw [Submodule.mem_orthogonal] at hw
  have hj := hw (col A j.1) (col_mem_colSpan A j.2)
  simpa [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm] using hj

/-- When the Gram matrix `A_Sᴴ A_S` is invertible, `A_S (A_Sᴴ A_S)⁻¹ A_Sᴴ` induces the orthogonal
projection onto `colSpan A S`. -/
theorem toEuclideanCLM_submatrixProj_eq_starProjection {N K : ℕ}
    (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K))
    (hGram : IsUnit ((submatrix A S)ᴴ * submatrix A S)) :
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (submatrixProj A S) =
      (colSpan A S).starProjection := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  set P := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (submatrixProj A S)
  set u := (colSpan A S).starProjection v
  set w := (colSpan A S)ᗮ.starProjection v
  have hv : u + w = v :=
    Submodule.starProjection_add_starProjection_orthogonal (K := colSpan A S) v
  have hu : u ∈ colSpan A S := Submodule.starProjection_apply_mem (colSpan A S) v
  have hw : w ∈ (colSpan A S)ᗮ := Submodule.starProjection_apply_mem (colSpan A S)ᗮ v
  obtain ⟨c, hc⟩ := (mem_colSpan_iff_exists_submatrix_mulVec A S u).mp hu
  have hPu : P u = u := by
    rw [← hc]
    simp only [P, Matrix.toEuclideanCLM_toLp]
    congr 1
    simp only [submatrixProj, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hGram), Matrix.mul_one]
  have hPw : P w = 0 := by
    have hw_lp : WithLp.toLp 2 w.ofLp = w := WithLp.toLp_ofLp (p := 2) w
    rw [← hw_lp]
    simp only [P, Matrix.toEuclideanCLM_toLp]
    have hzero : submatrixProj A S *ᵥ w.ofLp = 0 := by
      rw [submatrixProj, ← Matrix.mulVec_mulVec,
        conjTranspose_submatrix_mulVec_eq_zero_of_mem_orthogonal A S hw, Matrix.mulVec_zero]
    rw [hzero]
    rfl
  calc
    P v = P (u + w) := by rw [hv]
    _ = P u + P w := map_add P u w
    _ = u := by rw [hPu, hPw, add_zero]

/-! ### Mutual Coherence -/

/-- Mutual coherence `\mu(A) = max_{i ≠ j} |⟪a_i, a_j⟫|`. -/
@[expose] def mutualCoherence {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) : ℝ :=
  (Finset.univ.sup fun p : Fin K × Fin K ↦
    if p.1 ≠ p.2 then ‖⟪col A p.1, col A p.2⟫_ℂ‖₊ else 0 : ℝ≥0)

theorem mutualCoherence_nonneg {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) :
    0 ≤ mutualCoherence A :=
  NNReal.coe_nonneg _

theorem norm_inner_col_le_mutualCoherence {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    {i j : Fin K} (hij : i ≠ j) :
    ‖⟪col A i, col A j⟫_ℂ‖ ≤ mutualCoherence A := by
  have hle : ‖⟪col A i, col A j⟫_ℂ‖₊ ≤
      Finset.univ.sup fun p : Fin K × Fin K ↦
        if p.1 ≠ p.2 then ‖⟪col A p.1, col A p.2⟫_ℂ‖₊ else 0 := by
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin K × Fin K)) := Finset.mem_univ _
    simpa [hij] using Finset.le_sup (f := fun p : Fin K × Fin K ↦
      if p.1 ≠ p.2 then ‖⟪col A p.1, col A p.2⟫_ℂ‖₊ else 0) hmem
  exact NNReal.coe_le_coe.mpr hle

/-! ### Thresholding Greedy Pursuit (TGP) Algorithm -/

/-- The proxy signal `|A^* b| / ‖b‖₂` at residual `b`. -/
@[expose] def tgpProxy {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) : Fin K → ℝ :=
  fun i ↦ ‖⟪col A i, b⟫_ℂ‖ / ‖b‖

theorem tgpProxy_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (b : EuclideanSpace ℂ (Fin N)) :
    tgpProxy A b = fun i ↦ ‖⟪col A i, b⟫_ℂ‖ / ‖b‖ :=
  rfl

@[simp]
theorem tgpProxy_apply {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (i : Fin K) :
    tgpProxy A b i = ‖⟪col A i, b⟫_ℂ‖ / ‖b‖ :=
  rfl

@[simp]
theorem tgpProxy_zero {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) :
    tgpProxy A 0 = 0 := by
  ext i
  simp

/-- Entrywise soft thresholding `max(v_i - τ, 0)` of a nonnegative proxy vector `v`. -/
@[expose] def tgpThreshold {K : ℕ} (τ : ℝ) (v : Fin K → ℝ) : Fin K → ℝ :=
  fun i ↦ max (v i - τ) 0

theorem tgpThreshold_def {K : ℕ} (τ : ℝ) (v : Fin K → ℝ) :
    tgpThreshold τ v = fun i ↦ max (v i - τ) 0 :=
  rfl

@[simp]
theorem tgpThreshold_apply {K : ℕ} (τ : ℝ) (v : Fin K → ℝ) (i : Fin K) :
    tgpThreshold τ v i = max (v i - τ) 0 :=
  rfl

/-- Newly selected support `{i | max(v_i - τ, 0) ≠ 0}` after thresholding. -/
@[expose] def tgpSupp {K : ℕ} (τ : ℝ) (v : Fin K → ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun i ↦ tgpThreshold τ v i ≠ 0

theorem tgpSupp_def {K : ℕ} (τ : ℝ) (v : Fin K → ℝ) :
    tgpSupp τ v = Finset.univ.filter fun i ↦ tgpThreshold τ v i ≠ 0 :=
  rfl

@[simp]
theorem mem_tgpSupp_iff {K : ℕ} (τ : ℝ) (v : Fin K → ℝ) (i : Fin K) :
    i ∈ tgpSupp τ v ↔ τ < v i := by
  simp [tgpSupp]

/-- One iteration of the Thresholding Greedy Pursuit (TGP) loop (Section 1.3). -/
@[expose] def tgpStep {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (τ : ℝ)
    (state : Finset (Fin K) × EuclideanSpace ℂ (Fin N)) :
    Finset (Fin K) × EuclideanSpace ℂ (Fin N) :=
  let newSupp := tgpSupp τ (tgpProxy A state.2)
  if newSupp = ∅ ∨ state.2 = 0 then state
  else
    let nextSupp := state.1 ∪ newSupp
    (nextSupp, orthCompProj A nextSupp b)

/-- The `n`-th TGP state `(Ω^n, b^n)` starting from `(∅, b)`. -/
@[expose] def tgpIter {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (τ : ℝ) :
    ℕ → Finset (Fin K) × EuclideanSpace ℂ (Fin N)
  | 0 => (∅, b)
  | n + 1 => tgpStep A b τ (tgpIter A b τ n)

/-- The estimated support `Ω` output by TGP after at most `K` iterations. -/
@[expose] def tgpOutput {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (τ : ℝ) :
    Finset (Fin K) :=
  (tgpIter A b τ K).1

theorem tgpIter_zero {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (b : EuclideanSpace ℂ (Fin N))
    (τ : ℝ) :
    tgpIter A b τ 0 = (∅, b) :=
  rfl

theorem tgpIter_succ {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (b : EuclideanSpace ℂ (Fin N))
    (τ : ℝ) (n : ℕ) :
    tgpIter A b τ (n + 1) = tgpStep A b τ (tgpIter A b τ n) :=
  rfl

theorem tgpOutput_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (b : EuclideanSpace ℂ (Fin N))
    (τ : ℝ) :
    tgpOutput A b τ = (tgpIter A b τ K).1 :=
  rfl

theorem tgpIter_snd_eq_orthCompProj {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (τ : ℝ) (n : ℕ) :
    (tgpIter A b τ n).2 = orthCompProj A (tgpIter A b τ n).1 b := by
  induction n with
  | zero =>
    simp [tgpIter, orthCompProj]
  | succ n ih =>
    simp only [tgpIter_succ, tgpStep]
    split_ifs with hstop
    · exact ih
    · rfl

theorem tgpIter_snd_mem_orthogonal {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (τ : ℝ) (n : ℕ) :
    (tgpIter A b τ n).2 ∈ (colSpan A (tgpIter A b τ n).1)ᗮ := by
  rw [tgpIter_snd_eq_orthCompProj]
  exact orthCompProj_mem_orthogonal A _ b

theorem tgpIter_fst_subset_tgpIter_fst_succ {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (τ : ℝ) (n : ℕ) :
    (tgpIter A b τ n).1 ⊆ (tgpIter A b τ (n + 1)).1 := by
  simp only [tgpIter_succ, tgpStep]
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.subset_union_left

theorem tgpIter_fst_mono {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (τ : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (tgpIter A b τ m).1 ⊆ (tgpIter A b τ n).1 := by
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (tgpIter_fst_subset_tgpIter_fst_succ A b τ _)

theorem disjoint_tgpIter_fst_newSupp {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    Disjoint (tgpIter A b τ n).1 (tgpSupp τ (tgpProxy A (tgpIter A b τ n).2)) := by
  rw [Finset.disjoint_left]
  intro i hi hnew
  rw [mem_tgpSupp_iff, tgpProxy_apply] at hnew
  have horth := tgpIter_snd_mem_orthogonal A b τ n
  rw [Submodule.mem_orthogonal] at horth
  have hzero : ⟪col A i, (tgpIter A b τ n).2⟫_ℂ = 0 :=
    horth (col A i) (col_mem_colSpan A hi)
  simp [hzero] at hnew
  linarith

theorem tgpIter_fixed_of_fst_eq_succ {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) {τ : ℝ} (hτ : 0 < τ) {n : ℕ}
    (heq : (tgpIter A b τ (n + 1)).1 = (tgpIter A b τ n).1) :
    ∀ m ≥ n, tgpIter A b τ m = tgpIter A b τ n := by
  have hstep : tgpIter A b τ (n + 1) = tgpIter A b τ n := by
    simp only [tgpIter_succ, tgpStep] at heq ⊢
    split_ifs at heq with hstop
    · simp [hstop]
    · exfalso
      have hsub : tgpSupp τ (tgpProxy A (tgpIter A b τ n).2) ⊆ (tgpIter A b τ n).1 :=
        Finset.union_eq_left.mp heq
      have hdisj := disjoint_tgpIter_fst_newSupp A b hτ n
      have hemp : tgpSupp τ (tgpProxy A (tgpIter A b τ n).2) = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸
          (Finset.inter_eq_right.mpr hsub).symm
      exact hstop (Or.inl hemp)
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, tgpIter_succ, ih (Nat.le_add_right n d), ← tgpIter_succ, hstep]

theorem tgpIter_eq_of_ge_card {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : K ≤ n) :
    tgpIter A b τ n = tgpIter A b τ K := by
  have hex : ∃ m ≤ K, (tgpIter A b τ (m + 1)).1 = (tgpIter A b τ m).1 := by
    by_contra hno
    push Not at hno
    have hcard : ∀ m ≤ K + 1, m ≤ (tgpIter A b τ m).1.card := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hmK : m ≤ K := Nat.le_of_succ_le_succ hm
        have hlt : (tgpIter A b τ m).1 ⊂ (tgpIter A b τ (m + 1)).1 :=
          lt_of_le_of_ne (tgpIter_fst_subset_tgpIter_fst_succ A b τ m) (Ne.symm (hno m hmK))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_succ_of_le hmK))
          (Finset.card_lt_card hlt))
    have hK1 : K + 1 ≤ (tgpIter A b τ (K + 1)).1.card := hcard (K + 1) le_rfl
    have hle : (tgpIter A b τ (K + 1)).1.card ≤ K := by
      simpa using Finset.card_le_univ (tgpIter A b τ (K + 1)).1
    omega
  obtain ⟨m, hmK, heq⟩ := hex
  rw [tgpIter_fixed_of_fst_eq_succ A b hτ heq n (hmK.trans hn),
    tgpIter_fixed_of_fst_eq_succ A b hτ heq K hmK]

theorem tgpIter_fst_subset_tgpOutput {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    (tgpIter A b τ n).1 ⊆ tgpOutput A b τ := by
  by_cases hn : K ≤ n
  · rw [tgpOutput_def, tgpIter_eq_of_ge_card A b hτ hn]
  · exact tgpIter_fst_mono A b τ (Nat.le_of_not_ge hn)

/-- The recovered signal `A_Ω† b = (A_Ωᴴ A_Ω)⁻¹ A_Ωᴴ b` supported on `Ω`. -/
@[expose] def tgpRecoveredSignal {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (Ω : Finset (Fin K)) : Fin K → ℂ :=
  fun i ↦
    if hi : i ∈ Ω then
      (((submatrix A Ω)ᴴ * submatrix A Ω)⁻¹ *ᵥ ((submatrix A Ω)ᴴ *ᵥ b.ofLp)) ⟨i, hi⟩
    else 0

theorem tgpRecoveredSignal_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (Ω : Finset (Fin K)) :
    tgpRecoveredSignal A b Ω = fun i ↦
      if hi : i ∈ Ω then
        (((submatrix A Ω)ᴴ * submatrix A Ω)⁻¹ *ᵥ ((submatrix A Ω)ᴴ *ᵥ b.ofLp)) ⟨i, hi⟩
      else 0 :=
  rfl

@[simp]
theorem tgpRecoveredSignal_apply {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (b : EuclideanSpace ℂ (Fin N)) (Ω : Finset (Fin K)) (i : Fin K) :
    tgpRecoveredSignal A b Ω i =
      if hi : i ∈ Ω then
        (((submatrix A Ω)ᴴ * submatrix A Ω)⁻¹ *ᵥ ((submatrix A Ω)ᴴ *ᵥ b.ofLp)) ⟨i, hi⟩
      else 0 :=
  rfl

/-- Applying `A` to `tgpRecoveredSignal A b Ω` yields the orthogonal projection of `b` onto
`colSpan A Ω` whenever the Gram matrix `A_Ωᴴ A_Ω` is invertible. -/
theorem toLp_mulVec_tgpRecoveredSignal_eq_starProjection {N K : ℕ}
    (A : Matrix (Fin N) (Fin K) ℂ) (b : EuclideanSpace ℂ (Fin N)) (Ω : Finset (Fin K))
    (hGram : IsUnit ((submatrix A Ω)ᴴ * submatrix A Ω)) :
    WithLp.toLp 2 (A *ᵥ tgpRecoveredSignal A b Ω) = (colSpan A Ω).starProjection b := by
  have hvec : A *ᵥ tgpRecoveredSignal A b Ω = submatrixProj A Ω *ᵥ b.ofLp := by
    rw [submatrixProj_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    ext r
    simp only [Matrix.mulVec, dotProduct, submatrix_apply, Finset.univ_eq_attach]
    rw [← Finset.sum_subset (Finset.subset_univ Ω) fun i _ hi ↦ by simp [hi],
      ← Finset.sum_attach Ω fun i ↦ A r i * tgpRecoveredSignal A b Ω i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [tgpRecoveredSignal_apply, Matrix.mulVec, dotProduct]
    split_ifs with h
    · rfl
    · exact absurd j.2 h
  rw [hvec, ← toEuclideanCLM_submatrixProj_eq_starProjection A Ω hGram]
  have hb : WithLp.toLp 2 b.ofLp = b := WithLp.toLp_ofLp (p := 2) b
  conv_rhs => rw [← hb]
  exact (Matrix.toEuclideanCLM_toLp (submatrixProj A Ω) b.ofLp).symm

end

end Papers.arxiv_2103_11893
