module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.MatrixModels

/-!
# Sparse Block Adjacency and Laplacian Matrix Models for `arXiv:2103.03204v1`

This module develops the sparse block adjacency and Laplacian matrix models, block difference and
unit vectors, and isotropic block covariance identities for `arXiv:2103.03204v1`.

## Main declarations

* `Papers.«arxiv-2103.03204».UpperPair`, `Papers.«arxiv-2103.03204».blockAdjacencyMatrix`,
  `Papers.«arxiv-2103.03204».blockLaplacianMatrix`,
  `Papers.«arxiv-2103.03204».blockDiffVec`, `Papers.«arxiv-2103.03204».blockUnitVec`,
  `Papers.«arxiv-2103.03204».blockDiffCov`, `Papers.«arxiv-2103.03204».blockCrossCov`,
  `Papers.«arxiv-2103.03204».blockDiffCovAvg`, `Papers.«arxiv-2103.03204».blockDiffCovRem`,
  `Papers.«arxiv-2103.03204».blockCrossCovAbsAvg`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `\eqref{AL}`, `\eqref{B}`, `\eqref{LY}`, `\eqref{QXY}`, `\eqref{ort}`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_03204

open Matrix Real Set
open scoped BigOperators Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

/-! ### 4. Sparse block adjacency and Laplacian matrices, vectors, and isotropic covariances -/

section SparseBlockModels

/-- Strictly upper-triangular index pairs `(k, ℓ) ∈ Fin R × Fin R` with `k < ℓ`. -/
abbrev UpperPair (R : ℕ) : Type := {p : Fin R × Fin R // p.1 < p.2}

private lemma two_mul_sum_upperPair {R : ℕ} (f : Fin R → Fin R → ℝ)
    (hsymm : ∀ k ℓ, f k ℓ = f ℓ k) (hdiag : ∀ k, f k k = 0) :
    2 * ∑ p : UpperPair R, f p.1.1 p.1.2 = ∑ k : Fin R, ∑ ℓ : Fin R, f k ℓ := by
  let U : Finset (Fin R × Fin R) := Finset.univ.filter fun q ↦ q.1 < q.2
  let L : Finset (Fin R × Fin R) := Finset.univ.filter fun q ↦ q.2 < q.1
  let D : Finset (Fin R × Fin R) := Finset.univ.filter fun q ↦ q.1 = q.2
  have hU : (∑ p : UpperPair R, f p.1.1 p.1.2) = ∑ q ∈ U, f q.1 q.2 := by
    rw [Finset.sum_subtype (p := fun q : Fin R × Fin R ↦ q.1 < q.2) U (fun _ ↦ by simp [U])]
  have hUL : (∑ q ∈ U, f q.1 q.2) = ∑ q ∈ L, f q.1 q.2 :=
    Finset.sum_bij (fun q _ ↦ (q.2, q.1)) (fun q hq ↦ by simpa [U, L] using hq)
      (fun q₁ _ q₂ _ h ↦ by cases q₁; cases q₂; cases h; rfl)
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [U, L] using hq, by simp⟩)
      (fun q _ ↦ hsymm q.1 q.2)
  have hD : ∑ q ∈ D, f q.1 q.2 = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2, hdiag]
  have hdisjUL : Disjoint U L := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂
  have hdisjUD : Disjoint (U ∪ L) D := Finset.disjoint_left.mpr fun q hq hqD ↦ by
    have heq := (Finset.mem_filter.mp hqD).2
    rcases Finset.mem_union.mp hq with h₁ | h₂
    · exact (ne_of_lt (Finset.mem_filter.mp h₁).2) heq
    · exact (ne_of_gt (Finset.mem_filter.mp h₂).2) heq
  have hunion : (U ∪ L) ∪ D = Finset.univ := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      U, L, D]
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hprod : (∑ k : Fin R, ∑ ℓ : Fin R, f k ℓ) = ∑ q : Fin R × Fin R, f q.1 q.2 :=
    (Fintype.sum_prod_type (f := fun q : Fin R × Fin R ↦ f q.1 q.2)).symm
  rw [hprod, ← hunion, Finset.sum_union hdisjUD, Finset.sum_union hdisjUL, hD, add_zero, hU,
    ← hUL, two_mul]

private lemma two_mul_card_upperPair (R : ℕ) :
    2 * Fintype.card (UpperPair R) = R * (R - 1) := by
  have h := two_mul_sum_upperPair (R := R) (fun k ℓ ↦ if k = ℓ then (0 : ℝ) else 1)
    (fun k ℓ ↦ by by_cases hk : k = ℓ <;> simp [hk, eq_comm]) (fun _ ↦ by simp)
  have hlhs : (∑ p : UpperPair R, if p.1.1 = p.1.2 then (0 : ℝ) else 1) =
      Fintype.card (UpperPair R) := by
    have h1 : ∀ p : UpperPair R, (if p.1.1 = p.1.2 then (0 : ℝ) else 1) = 1 :=
      fun p ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (ne_of_lt p.2)
    simp [h1]
  have hrhs : (∑ k : Fin R, ∑ ℓ : Fin R, if k = ℓ then (0 : ℝ) else 1) = (R * (R - 1) : ℕ) := by
    cases R with
    | zero => simp
    | succ r =>
      have hrow (k : Fin (r + 1)) : (∑ ℓ : Fin (r + 1), if k = ℓ then (0 : ℝ) else 1) = r := by
        have h2 : (∑ _ℓ : Fin (r + 1), (1 : ℝ)) =
            (∑ ℓ : Fin (r + 1), if k = ℓ then (1 : ℝ) else 0) +
              ∑ ℓ : Fin (r + 1), if k = ℓ then (0 : ℝ) else 1 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by by_cases hk : k = ℓ <;> simp [hk]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Finset.sum_ite_eq, ↓reduceIte, Finset.mem_univ] at h2
        push_cast at h2; linarith
      simp [hrow]
  rw [hlhs, hrhs] at h; exact_mod_cast h

@[simp, grind =]
theorem card_upperPair (R : ℕ) : Fintype.card (UpperPair R) = R * (R - 1) / 2 := by
  have h := two_mul_card_upperPair R; omega

private def blockPairMatrix {R D : ℕ} (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ)
    (k ℓ : Fin R) : Matrix (Fin D) (Fin D) ℝ :=
  if h : k < ℓ then ξ ⟨(k, ℓ), h⟩ • vecMulVec (v ⟨(k, ℓ), h⟩) (v ⟨(k, ℓ), h⟩)
  else if h' : ℓ < k then ξ ⟨(ℓ, k), h'⟩ • vecMulVec (v ⟨(ℓ, k), h'⟩) (v ⟨(ℓ, k), h'⟩)
  else 0

private lemma blockPairMatrix_self {R D : ℕ} (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ)
    (k : Fin R) : blockPairMatrix ξ v k k = 0 := by simp [blockPairMatrix]

private lemma blockPairMatrix_comm {R D : ℕ} (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ)
    (k ℓ : Fin R) : blockPairMatrix ξ v k ℓ = blockPairMatrix ξ v ℓ k := by
  rcases lt_trichotomy k ℓ with h | rfl | h
  · simp [blockPairMatrix, h, lt_asymm h]
  · rfl
  · simp [blockPairMatrix, h, lt_asymm h]

private lemma blockPairMatrix_upperPair {R D : ℕ} (ξ : UpperPair R → ℝ)
    (v : UpperPair R → Fin D → ℝ) (p : UpperPair R) (α β : Fin D) :
    blockPairMatrix ξ v p.1.1 p.1.2 α β = ξ p * (v p α * v p β) := by
  have hp : (⟨(p.1.1, p.1.2), p.2⟩ : UpperPair R) = p := Subtype.ext (Prod.ext rfl rfl)
  rw [blockPairMatrix, dite_eq_left p.2, hp]; simp [vecMulVec_apply]

/-- Sparse `RD × RD` block adjacency matrix `𝒜_{rd} = ((1 - δ_{kℓ}) B_{kℓ})_{k,ℓ}`. -/
def blockAdjacencyMatrix {R D : ℕ} (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) :
    Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ :=
  Matrix.of fun q₁ q₂ ↦
    if h : q₁.1 < q₂.1 then
      ξ ⟨(q₁.1, q₂.1), h⟩ * (v ⟨(q₁.1, q₂.1), h⟩ q₁.2 * v ⟨(q₁.1, q₂.1), h⟩ q₂.2)
    else if h' : q₂.1 < q₁.1 then
      ξ ⟨(q₂.1, q₁.1), h'⟩ * (v ⟨(q₂.1, q₁.1), h'⟩ q₁.2 * v ⟨(q₂.1, q₁.1), h'⟩ q₂.2)
    else 0

theorem blockAdjacencyMatrix_def {R D : ℕ} (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) :
    blockAdjacencyMatrix ξ v =
      Matrix.of fun q₁ q₂ ↦
        if h : q₁.1 < q₂.1 then
          ξ ⟨(q₁.1, q₂.1), h⟩ * (v ⟨(q₁.1, q₂.1), h⟩ q₁.2 * v ⟨(q₁.1, q₂.1), h⟩ q₂.2)
        else if h' : q₂.1 < q₁.1 then
          ξ ⟨(q₂.1, q₁.1), h'⟩ * (v ⟨(q₂.1, q₁.1), h'⟩ q₁.2 * v ⟨(q₂.1, q₁.1), h'⟩ q₂.2)
        else 0 := by rfl

@[simp, grind =]
theorem blockAdjacencyMatrix_apply {R D : ℕ} (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ)
    (q₁ q₂ : Fin R × Fin D) :
    blockAdjacencyMatrix ξ v q₁ q₂ =
      if h : q₁.1 < q₂.1 then
        ξ ⟨(q₁.1, q₂.1), h⟩ * (v ⟨(q₁.1, q₂.1), h⟩ q₁.2 * v ⟨(q₁.1, q₂.1), h⟩ q₂.2)
      else if h' : q₂.1 < q₁.1 then
        ξ ⟨(q₂.1, q₁.1), h'⟩ * (v ⟨(q₂.1, q₁.1), h'⟩ q₁.2 * v ⟨(q₂.1, q₁.1), h'⟩ q₂.2)
      else 0 := by rfl

private lemma blockAdjacencyMatrix_eq_pair {R D : ℕ} (ξ : UpperPair R → ℝ)
    (v : UpperPair R → Fin D → ℝ) (q₁ q₂ : Fin R × Fin D) :
    blockAdjacencyMatrix ξ v q₁ q₂ = blockPairMatrix ξ v q₁.1 q₂.1 q₁.2 q₂.2 := by
  rw [blockAdjacencyMatrix_apply, blockPairMatrix]; split_ifs <;> simp [vecMulVec_apply]

/-- Sparse `RD × RD` block Laplacian matrix `ℒ_{rd} = (δ_{kℓ} ∑_{j ≠ k} B_{jℓ})_{k,ℓ} - 𝒜_{rd}`. -/
def blockLaplacianMatrix {R D : ℕ} (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) :
    Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ :=
  Matrix.of fun q₁ q₂ ↦
    (if q₁.1 = q₂.1 then
      ∑ j ∈ Finset.univ.erase q₁.1, blockAdjacencyMatrix ξ v (j, q₁.2) (q₂.1, q₂.2)
    else 0) - blockAdjacencyMatrix ξ v q₁ q₂

theorem blockLaplacianMatrix_def {R D : ℕ} (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) :
    blockLaplacianMatrix ξ v =
      Matrix.of fun q₁ q₂ ↦
        (if q₁.1 = q₂.1 then
          ∑ j ∈ Finset.univ.erase q₁.1, blockAdjacencyMatrix ξ v (j, q₁.2) (q₂.1, q₂.2)
        else 0) - blockAdjacencyMatrix ξ v q₁ q₂ := by rfl

@[simp, grind =]
theorem blockLaplacianMatrix_apply {R D : ℕ} (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ)
    (q₁ q₂ : Fin R × Fin D) :
    blockLaplacianMatrix ξ v q₁ q₂ =
      (if q₁.1 = q₂.1 then
        ∑ j ∈ Finset.univ.erase q₁.1, blockAdjacencyMatrix ξ v (j, q₁.2) (q₂.1, q₂.2)
      else 0) - blockAdjacencyMatrix ξ v q₁ q₂ := by rfl

/-- Sparse block difference vector `Y^{kℓ} = ((δ_{jk} - δ_{jℓ}) u)_{j=1}^R`. -/
def blockDiffVec {R D : ℕ} (k ℓ : Fin R) (u : Fin D → ℝ) : Fin R × Fin D → ℝ :=
  fun q ↦ ((if q.1 = k then (1 : ℝ) else 0) - (if q.1 = ℓ then 1 else 0)) * u q.2

theorem blockDiffVec_def {R D : ℕ} (k ℓ : Fin R) (u : Fin D → ℝ) :
    blockDiffVec k ℓ u =
      fun q ↦ ((if q.1 = k then (1 : ℝ) else 0) - (if q.1 = ℓ then 1 else 0)) * u q.2 := by rfl

@[simp, grind =]
theorem blockDiffVec_apply {R D : ℕ} (k ℓ : Fin R) (u : Fin D → ℝ) (q : Fin R × Fin D) :
    blockDiffVec k ℓ u q =
      ((if q.1 = k then (1 : ℝ) else 0) - (if q.1 = ℓ then 1 else 0)) * u q.2 := by rfl

/-- Sparse single-block vector `X^{kℓ} = (δ_{jk} u)_{j=1}^R` supported on block `k`. -/
def blockUnitVec {R D : ℕ} (k : Fin R) (u : Fin D → ℝ) : Fin R × Fin D → ℝ :=
  fun q ↦ (if q.1 = k then (1 : ℝ) else 0) * u q.2

theorem blockUnitVec_def {R D : ℕ} (k : Fin R) (u : Fin D → ℝ) :
    blockUnitVec k u = fun q ↦ (if q.1 = k then (1 : ℝ) else 0) * u q.2 := by rfl

@[simp, grind =]
theorem blockUnitVec_apply {R D : ℕ} (k : Fin R) (u : Fin D → ℝ) (q : Fin R × Fin D) :
    blockUnitVec k u q = (if q.1 = k then (1 : ℝ) else 0) * u q.2 := by rfl

@[simp, grind =]
theorem norm_toLp_blockUnitVec {R D : ℕ} (k : Fin R) (u : Fin D → ℝ) :
    ‖WithLp.toLp 2 (blockUnitVec k u)‖ = ‖WithLp.toLp 2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_two_sq, norm_toLp_two_sq, Fintype.sum_prod_type]
  have hrow (i : Fin R) :
      ∑ α : Fin D, blockUnitVec k u (i, α) ^ 2 = if i = k then ∑ α : Fin D, u α ^ 2 else 0 := by
    by_cases hik : i = k <;> simp [hik]
  simp_rw [hrow]; simp

/-- For `k ≠ ℓ`, `‖blockDiffVec k ℓ u‖₂² = 2 * ‖u‖₂²`. -/
theorem norm_toLp_blockDiffVec_sq {R D : ℕ} {k ℓ : Fin R} (hkℓ : k ≠ ℓ) (u : Fin D → ℝ) :
    ‖WithLp.toLp 2 (blockDiffVec k ℓ u)‖ ^ 2 = 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [norm_toLp_two_sq, norm_toLp_two_sq, Fintype.sum_prod_type]
  have hrow (i : Fin R) :
      ∑ α : Fin D, blockDiffVec k ℓ u (i, α) ^ 2 =
        (if i = k then 1 else 0) * (∑ α : Fin D, u α ^ 2) +
          (if i = ℓ then 1 else 0) * (∑ α : Fin D, u α ^ 2) := by
    by_cases hik : i = k
    · subst hik; simp [hkℓ]
    · by_cases hiℓ : i = ℓ
      · subst hiℓ; simp [hik]
      · simp [hik, hiℓ]
  simp_rw [hrow, Finset.sum_add_distrib]; simp [two_mul]

/-- Exact representation of `blockAdjacencyMatrix` as a `symmetricRankTwoSum` over `UpperPair R`. -/
theorem blockAdjacencyMatrix_eq_symmetricRankTwoSum {R D : ℕ}
    (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) :
    blockAdjacencyMatrix ξ v =
      symmetricRankTwoSum ξ
        (fun p ↦ blockUnitVec p.1.1 (v p)) (fun p ↦ blockUnitVec p.1.2 (v p)) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [blockAdjacencyMatrix_eq_pair, symmetricRankTwoSum_apply]
  let f : Fin R → Fin R → ℝ := fun k ℓ ↦
    ((if i = ℓ then (1 : ℝ) else 0) * (if j = k then 1 else 0) +
      (if i = k then 1 else 0) * (if j = ℓ then 1 else 0)) * blockPairMatrix ξ v k ℓ α β
  have hterm (p : UpperPair R) :
      ξ p * (blockUnitVec p.1.2 (v p) (i, α) * blockUnitVec p.1.1 (v p) (j, β) +
        blockUnitVec p.1.1 (v p) (i, α) * blockUnitVec p.1.2 (v p) (j, β)) = f p.1.1 p.1.2 := by
    simp only [blockUnitVec_apply, f, blockPairMatrix_upperPair]; ring
  simp_rw [hterm]
  have h2 := two_mul_sum_upperPair f
    (fun k ℓ ↦ by dsimp only [f]; rw [blockPairMatrix_comm ξ v k ℓ]; ring)
    (fun k ↦ by simp [f, blockPairMatrix_self])
  have hdbl : ∑ k : Fin R, ∑ ℓ : Fin R, f k ℓ = 2 * blockPairMatrix ξ v i j α β := by
    simp only [f, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin R, ∑ ℓ : Fin R,
        (if i = ℓ then (1 : ℝ) else 0) * (if j = k then 1 else 0) *
          blockPairMatrix ξ v k ℓ α β) = blockPairMatrix ξ v j i α β := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro ℓ _ hℓ; simp [Ne.symm hℓ]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hk; exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2' : (∑ k : Fin R, ∑ ℓ : Fin R,
        (if i = k then (1 : ℝ) else 0) * (if j = ℓ then 1 else 0) *
          blockPairMatrix ξ v k ℓ α β) = blockPairMatrix ξ v i j α β := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro ℓ _ hℓ; simp [Ne.symm hℓ]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk; exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2', blockPairMatrix_comm ξ v j i, two_mul]
  linarith

/-- Exact representation of `blockLaplacianMatrix` as a `weightedRankOneSum` over `UpperPair R`. -/
theorem blockLaplacianMatrix_eq_weightedRankOneSum {R D : ℕ}
    (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) :
    blockLaplacianMatrix ξ v =
      weightedRankOneSum ξ (fun p ↦ blockDiffVec p.1.1 p.1.2 (v p)) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [blockLaplacianMatrix_apply, weightedRankOneSum_apply]
  simp_rw [blockAdjacencyMatrix_eq_pair]
  let f : Fin R → Fin R → ℝ := fun k ℓ ↦
    ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) *
      ((if j = k then (1 : ℝ) else 0) - (if j = ℓ then 1 else 0)) *
      blockPairMatrix ξ v k ℓ α β
  have hterm (p : UpperPair R) :
      ξ p * (blockDiffVec p.1.1 p.1.2 (v p) (i, α) * blockDiffVec p.1.1 p.1.2 (v p) (j, β)) =
        f p.1.1 p.1.2 := by
    simp only [blockDiffVec_apply, f, blockPairMatrix_upperPair]; ring
  simp_rw [hterm]
  have h2 := two_mul_sum_upperPair f
    (fun k ℓ ↦ by dsimp only [f]; rw [blockPairMatrix_comm ξ v k ℓ]; ring)
    (fun k ↦ by simp [f, blockPairMatrix_self])
  have herase (m : Fin R) :
      ∑ x ∈ Finset.univ.erase m, blockPairMatrix ξ v x m α β =
        ∑ x : Fin R, blockPairMatrix ξ v x m α β := by
    have h := Finset.add_sum_erase Finset.univ (fun x ↦ blockPairMatrix ξ v x m α β)
      (Finset.mem_univ m)
    rw [blockPairMatrix_self, Matrix.zero_apply, zero_add] at h
    exact h
  have hdbl : ∑ k : Fin R, ∑ ℓ : Fin R, f k ℓ =
      2 * ((if i = j then ∑ x ∈ Finset.univ.erase i, blockPairMatrix ξ v x j α β else 0) -
        blockPairMatrix ξ v i j α β) := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, herase, blockPairMatrix_self, Matrix.zero_apply, sub_zero]
      have hrow (k : Fin R) :
          ∑ ℓ : Fin R, f k ℓ =
            (if i = k then ∑ ℓ : Fin R, blockPairMatrix ξ v i ℓ α β else 0) +
              (if i = k then 0 else blockPairMatrix ξ v k i α β) := by
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte, add_zero, f]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          by_cases hiℓ : i = ℓ
          · subst hiℓ; simp [blockPairMatrix_self]
          · simp [hiℓ]
        · simp only [hik, ↓reduceIte, zero_add, f]
          rw [Finset.sum_eq_single i]
          · simp
          · intro ℓ _ hℓ; simp [Ne.symm hℓ]
          · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hrow, Finset.sum_add_distrib]
      have hs1 : (∑ k : Fin R, if i = k then ∑ ℓ : Fin R, blockPairMatrix ξ v i ℓ α β else 0) =
          ∑ x : Fin R, blockPairMatrix ξ v x i α β := by
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [blockPairMatrix_comm]
      have hs2 : (∑ k : Fin R, if i = k then 0 else blockPairMatrix ξ v k i α β) =
          ∑ x : Fin R, blockPairMatrix ξ v x i α β :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hik : i = k
          · subst hik; simp [blockPairMatrix_self]
          · simp [hik]
      rw [hs1, hs2, two_mul]
    · simp only [hij, ↓reduceIte, zero_sub]
      have hji : j ≠ i := Ne.symm hij
      have hrow (k : Fin R) :
          ∑ ℓ : Fin R, f k ℓ =
            (if i = k then -blockPairMatrix ξ v i j α β else 0) +
              (if j = k then -blockPairMatrix ξ v j i α β else 0) := by
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceIte, hji, add_zero, f]
          rw [Finset.sum_eq_single j]
          · simp [hij]
          · intro ℓ _ hℓ; simp [Ne.symm hℓ]
          · intro h; exact absurd (Finset.mem_univ j) h
        · by_cases hjk : j = k
          · subst hjk; simp only [hik, ↓reduceIte, zero_add, f]
            rw [Finset.sum_eq_single i]
            · simp [hji]
            · intro ℓ _ hℓ; simp [Ne.symm hℓ]
            · intro h; exact absurd (Finset.mem_univ i) h
          · simp only [hik, hjk, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
            dsimp only [f]
            by_cases hiℓ : i = ℓ
            · subst hiℓ; simp [hik, hjk, hji]
            · by_cases hjℓ : j = ℓ
              · subst hjℓ; simp [hik, hjk, hij]
              · simp [hik, hiℓ, hjk, hjℓ]
      simp_rw [hrow, Finset.sum_add_distrib]
      simp [blockPairMatrix_comm ξ v j i, two_mul]
  linarith

/-- `blockAdjacencyMatrix ξ v` is Hermitian (symmetric). -/
theorem isHermitian_blockAdjacencyMatrix {R D : ℕ}
    (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) :
    (blockAdjacencyMatrix ξ v).IsHermitian :=
  blockAdjacencyMatrix_eq_symmetricRankTwoSum ξ v ▸ isHermitian_symmetricRankTwoSum _ _ _

/-- `blockLaplacianMatrix ξ v` is Hermitian (symmetric). -/
theorem isHermitian_blockLaplacianMatrix {R D : ℕ}
    (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) :
    (blockLaplacianMatrix ξ v).IsHermitian :=
  blockLaplacianMatrix_eq_weightedRankOneSum ξ v ▸ isHermitian_weightedRankOneSum _ _

/-- Symmetric edge weight on `Fin R` induced by `ξ : UpperPair R → ℝ` with zero diagonal. -/
def symmEdgeWeight {R : ℕ} (ξ : UpperPair R → ℝ) (k ℓ : Fin R) : ℝ :=
  if h : k < ℓ then ξ ⟨(k, ℓ), h⟩ else if h' : ℓ < k then ξ ⟨(ℓ, k), h'⟩ else 0

theorem symmEdgeWeight_def {R : ℕ} (ξ : UpperPair R → ℝ) (k ℓ : Fin R) :
    symmEdgeWeight ξ k ℓ =
      if h : k < ℓ then ξ ⟨(k, ℓ), h⟩ else if h' : ℓ < k then ξ ⟨(ℓ, k), h'⟩ else 0 := by rfl

/-- For `D = 1` and `(v p 0)² = 1`, `blockAdjacencyMatrix ξ v` reduces to `symmEdgeWeight ξ`. -/
theorem blockAdjacencyMatrix_fin_one_apply {R : ℕ} (ξ : UpperPair R → ℝ)
    (v : UpperPair R → Fin 1 → ℝ) (hv : ∀ p, v p 0 ^ 2 = 1) (k ℓ : Fin R) :
    blockAdjacencyMatrix ξ v (k, 0) (ℓ, 0) = symmEdgeWeight ξ k ℓ := by
  rw [blockAdjacencyMatrix_apply, symmEdgeWeight_def]
  split_ifs with h₁ h₂
  · simp [← sq, hv ⟨(k, ℓ), h₁⟩]
  · simp [← sq, hv ⟨(ℓ, k), h₂⟩]
  · rfl

/-- For `D = 1` and `(v p 0)² = 1`, `blockLaplacianMatrix ξ v` reduces to the weighted graph
Laplacian on `Fin R`. -/
theorem blockLaplacianMatrix_fin_one_apply {R : ℕ} (ξ : UpperPair R → ℝ)
    (v : UpperPair R → Fin 1 → ℝ) (hv : ∀ p, v p 0 ^ 2 = 1) (k ℓ : Fin R) :
    blockLaplacianMatrix ξ v (k, 0) (ℓ, 0) =
      (if k = ℓ then ∑ j ∈ Finset.univ.erase k, symmEdgeWeight ξ j ℓ else 0) -
        symmEdgeWeight ξ k ℓ := by
  rw [blockLaplacianMatrix_apply, blockAdjacencyMatrix_fin_one_apply ξ v hv k ℓ]
  congr 1
  by_cases hkℓ : k = ℓ
  · subst hkℓ; simp only [↓reduceIte]
    exact Finset.sum_congr rfl fun j _ ↦ blockAdjacencyMatrix_fin_one_apply ξ v hv j k
  · simp [hkℓ]

/-- Deterministic isotropic block cross-covariance matrix
`Q^{pq} = D⁻¹ (δ_{ip} δ_{jq} I_D)_{i,j}`. -/
def blockCrossCov {R : ℕ} (D : ℕ) (p q : Fin R) : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ :=
  Matrix.of fun q₁ q₂ ↦
    (D : ℝ)⁻¹ * ((if q₁.1 = p then (1 : ℝ) else 0) * (if q₂.1 = q then 1 else 0) *
      (if q₁.2 = q₂.2 then 1 else 0))

theorem blockCrossCov_def {R : ℕ} (D : ℕ) (p q : Fin R) :
    blockCrossCov D p q =
      Matrix.of fun q₁ q₂ ↦
        (D : ℝ)⁻¹ * ((if q₁.1 = p then (1 : ℝ) else 0) * (if q₂.1 = q then 1 else 0) *
          (if q₁.2 = q₂.2 then 1 else 0)) := by rfl

@[simp, grind =]
theorem blockCrossCov_apply {R : ℕ} (D : ℕ) (p q : Fin R) (q₁ q₂ : Fin R × Fin D) :
    blockCrossCov D p q q₁ q₂ =
      (D : ℝ)⁻¹ * ((if q₁.1 = p then (1 : ℝ) else 0) * (if q₂.1 = q then 1 else 0) *
        (if q₁.2 = q₂.2 then 1 else 0)) := by rfl

@[simp, grind =]
theorem transpose_blockCrossCov {R : ℕ} (D : ℕ) (p q : Fin R) :
    (blockCrossCov D p q)ᵀ = blockCrossCov D q p := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [transpose_apply, blockCrossCov_apply]
  congr 1
  by_cases hαβ : α = β
  · subst hαβ; by_cases hij : i = q <;> by_cases hjp : j = p <;> simp [hij, hjp]
  · simp [hαβ, Ne.symm hαβ]

/-- Diagonal block covariance `blockCrossCov D k k` is Hermitian (symmetric). -/
theorem isHermitian_blockCrossCov_self {R : ℕ} (D : ℕ) (k : Fin R) :
    (blockCrossCov D k k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (transpose_blockCrossCov D k k)

private lemma dotProduct_blockCrossCov_mulVec {R D : ℕ} (p q : Fin R) (X Y : Fin R × Fin D → ℝ) :
    X ⬝ᵥ (blockCrossCov D p q *ᵥ Y) = (D : ℝ)⁻¹ * ∑ γ : Fin D, X (p, γ) * Y (q, γ) := by
  have hmul (i : Fin R) (γ : Fin D) :
      (blockCrossCov D p q *ᵥ Y) (i, γ) = if i = p then (D : ℝ)⁻¹ * Y (q, γ) else 0 := by
    by_cases hip : i = p
    · subst hip; simp only [↓reduceIte, mulVec, dotProduct, Fintype.sum_prod_type,
        blockCrossCov_apply, one_mul]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single γ]
        · simp
        · intro β _ hβ; simp [Ne.symm hβ]
        · intro h; exact absurd (Finset.mem_univ γ) h
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ q) h
    · simp [mulVec, dotProduct, hip]
  simp only [dotProduct, Fintype.sum_prod_type]; simp_rw [hmul]
  rw [Finset.sum_eq_single p]
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- For `D ≠ 0`, `trace (blockCrossCov D k k) = 1`. -/
theorem trace_blockCrossCov_self {R D : ℕ} (k : Fin R) (hD : D ≠ 0) :
    (blockCrossCov D k k).trace = 1 := by
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  rw [trace, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [hDR]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Partition-of-unity trace identity `∑ k, tr(blockCrossCov D k k * K) = D⁻¹ * tr K`. -/
theorem sum_trace_blockCrossCov_self_mul {R D : ℕ}
    (K : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ) :
    ∑ k : Fin R, (blockCrossCov D k k * K).trace = (D : ℝ)⁻¹ * K.trace := by
  have htr (k : Fin R) :
      (blockCrossCov D k k * K).trace = (D : ℝ)⁻¹ * ∑ α : Fin D, K (k, α) (k, α) := by
    rw [trace, Fintype.sum_prod_type, Finset.sum_eq_single k]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockCrossCov_apply,
        ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβ; simp [Ne.symm hβ]
        · intro h; exact absurd (Finset.mem_univ α) h
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro i _ hi; exact Finset.sum_eq_zero fun α _ ↦ by simp [Matrix.mul_apply, hi]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp_rw [htr, ← Finset.mul_sum]; rw [trace, Fintype.sum_prod_type]; rfl

/-- Averaged entrywise absolute cross-covariance matrix
`Q̃^{xy}_{q₁,q₂} = R⁻² ∑_{k,ℓ} |Q^{kℓ}_{q₁,q₂}|`. -/
def blockCrossCovAbsAvg (R D : ℕ) : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ :=
  Matrix.of fun q₁ q₂ ↦ ((R : ℝ) ^ 2)⁻¹ * ∑ k : Fin R, ∑ ℓ : Fin R, |blockCrossCov D k ℓ q₁ q₂|

theorem blockCrossCovAbsAvg_def (R D : ℕ) :
    blockCrossCovAbsAvg R D =
      Matrix.of fun q₁ q₂ ↦
        ((R : ℝ) ^ 2)⁻¹ * ∑ k : Fin R, ∑ ℓ : Fin R, |blockCrossCov D k ℓ q₁ q₂| := by rfl

@[simp, grind =]
theorem blockCrossCovAbsAvg_apply {R D : ℕ} (q₁ q₂ : Fin R × Fin D) :
    blockCrossCovAbsAvg R D q₁ q₂ =
      if q₁.2 = q₂.2 then ((D : ℝ) * (R : ℝ) ^ 2)⁻¹ else 0 := by
  rcases q₁ with ⟨i, γ⟩; rcases q₂ with ⟨j, β⟩
  rw [blockCrossCovAbsAvg_def, of_apply]
  by_cases hγβ : γ = β
  · subst hγβ; simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · have hnn : 0 ≤ (D : ℝ)⁻¹ := by positivity
        simp [abs_of_nonneg hnn, mul_comm]
      · intro ℓ _ hℓ; simp [Ne.symm hℓ]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro k _ hk; exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  · simp [hγβ]

/-- Squared Frobenius norm of `blockCrossCovAbsAvg R D` equals `1 / (R² * D)` for `1 ≤ R`,
`1 ≤ D`. -/
theorem frobeniusNorm_blockCrossCovAbsAvg_sq {R D : ℕ} (hR : 1 ≤ R) (hD : 1 ≤ D) :
    (blockCrossCovAbsAvg R D).matrixFrobNorm ^ 2 = 1 / ((R : ℝ) ^ 2 * (D : ℝ)) := by
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hR)
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hD)
  rw [Matrix.matrixFrobNorm_sq_real, Fintype.sum_prod_type]
  have hinner (i : Fin R) (γ : Fin D) :
      ∑ q₂ : Fin R × Fin D, blockCrossCovAbsAvg R D (i, γ) q₂ ^ 2 =
        (R : ℝ) * (((D : ℝ) * (R : ℝ) ^ 2)⁻¹) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrow (j : Fin R) :
        ∑ β : Fin D, blockCrossCovAbsAvg R D (i, γ) (j, β) ^ 2 =
          (((D : ℝ) * (R : ℝ) ^ 2)⁻¹) ^ 2 := by
      rw [Finset.sum_eq_single γ]
      · simp
      · intro β _ hβ; simp [Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ γ) h
    simp_rw [hrow]; simp
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hR_pos.ne', hD_pos.ne']

/-- Block orthogonality
`blockCrossCov D k k * blockCrossCov D p ℓ = D⁻¹ δ_{kp} blockCrossCov D k ℓ`. -/
theorem blockCrossCov_self_mul {R D : ℕ} (k p ℓ : Fin R) :
    blockCrossCov D k k * blockCrossCov D p ℓ =
      if k = p then (D : ℝ)⁻¹ • blockCrossCov D k ℓ else 0 := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockCrossCov_apply]
  have hrow (m : Fin R) :
      ∑ γ : Fin D,
          (D : ℝ)⁻¹ * ((if i = k then (1 : ℝ) else 0) * (if m = k then 1 else 0) *
            (if α = γ then 1 else 0)) *
          ((D : ℝ)⁻¹ * ((if m = p then 1 else 0) * (if j = ℓ then 1 else 0) *
            (if γ = β then 1 else 0))) =
        if m = k ∧ m = p ∧ i = k ∧ j = ℓ ∧ α = β then ((D : ℝ)⁻¹) ^ 2 else 0 := by
    rw [Finset.sum_eq_single α]
    · by_cases hmk : m = k <;> by_cases hmp : m = p <;> by_cases hik : i = k <;>
        by_cases hjℓ : j = ℓ <;> by_cases hαβ : α = β <;> simp [hmk, hmp, hik, hjℓ, hαβ, sq]
    · intro γ _ hγ; simp [Ne.symm hγ]
    · intro h; exact absurd (Finset.mem_univ α) h
  simp_rw [hrow]
  rw [Finset.sum_eq_single k]
  · by_cases hkp : k = p
    · subst hkp; by_cases hik : i = k <;> by_cases hjℓ : j = ℓ <;> by_cases hαβ : α = β <;>
        simp [hik, hjℓ, hαβ, sq]
    · simp [hkp]
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Block action `blockCrossCov D k k *ᵥ blockUnitVec p u = D⁻¹ δ_{kp} blockUnitVec k u`. -/
theorem blockCrossCov_self_mulVec_blockUnitVec {R D : ℕ} (k p : Fin R) (u : Fin D → ℝ) :
    blockCrossCov D k k *ᵥ blockUnitVec p u =
      if k = p then (D : ℝ)⁻¹ • blockUnitVec k u else 0 := by
  ext ⟨i, α⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockCrossCov_apply, blockUnitVec_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single α]
    · by_cases hkp : k = p
      · subst hkp; by_cases hik : i = k <;> simp [hik]
      · simp [hkp]
    · intro β _ hβ; simp [Ne.symm hβ]
    · intro h; exact absurd (Finset.mem_univ α) h
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Euclidean operator norm bound `‖blockCrossCov D p q‖ ≤ D⁻¹`. -/
theorem l2_opNorm_blockCrossCov_le {R : ℕ} (D : ℕ) (p q : Fin R) :
    ‖blockCrossCov D p q‖ ≤ (D : ℝ)⁻¹ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq : ‖WithLp.toLp 2 (blockCrossCov D p q *ᵥ x.ofLp)‖ ^ 2 ≤ ((D : ℝ)⁻¹ * ‖x‖) ^ 2 := by
    rw [norm_toLp_two_sq, Fintype.sum_prod_type]
    have hrow (i : Fin R) :
        ∑ α : Fin D, (blockCrossCov D p q *ᵥ x.ofLp) (i, α) ^ 2 =
          if i = p then ((D : ℝ)⁻¹) ^ 2 * ∑ α : Fin D, x.ofLp (q, α) ^ 2 else 0 := by
      by_cases hip : i = p
      · subst hip; simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hval : (blockCrossCov D i q *ᵥ x.ofLp) (i, α) = (D : ℝ)⁻¹ * x.ofLp (q, α) := by
          simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockCrossCov_apply, ↓reduceIte,
            one_mul]
          rw [Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single α]
            · simp
            · intro β _ hβ; simp [Ne.symm hβ]
            · intro h; exact absurd (Finset.mem_univ α) h
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ q) h
        rw [hval, mul_pow]
      · simp only [hip, ↓reduceIte]
        exact Finset.sum_eq_zero fun α _ ↦ by simp [mulVec, dotProduct, hip]
    simp_rw [hrow]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_pow]
    have hblock : ∑ α : Fin D, x.ofLp (q, α) ^ 2 ≤ ‖x‖ ^ 2 := by
      have hx_eq : ‖x‖ ^ 2 = ∑ j : Fin R, ∑ α : Fin D, x.ofLp (j, α) ^ 2 := by
        rw [← WithLp.toLp_ofLp 2 x, norm_toLp_two_sq, Fintype.sum_prod_type]
      rw [hx_eq]
      exact Finset.single_le_sum (f := fun j : Fin R ↦ ∑ α : Fin D, x.ofLp (j, α) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
    exact mul_le_mul_of_nonneg_left hblock (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Deterministic isotropic block covariance matrix `Q^{kℓ}` of `blockDiffVec k ℓ v^{kℓ}` when
`E[v^{kℓ} (v^{kℓ})ᵀ] = D⁻¹ I_D`. -/
def blockDiffCov {R : ℕ} (D : ℕ) (k ℓ : Fin R) : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ :=
  Matrix.of fun q₁ q₂ ↦
    (D : ℝ)⁻¹ * (((if q₁.1 = k then (1 : ℝ) else 0) - (if q₁.1 = ℓ then 1 else 0)) *
      ((if q₂.1 = k then (1 : ℝ) else 0) - (if q₂.1 = ℓ then 1 else 0)) *
      (if q₁.2 = q₂.2 then 1 else 0))

theorem blockDiffCov_def {R : ℕ} (D : ℕ) (k ℓ : Fin R) :
    blockDiffCov D k ℓ =
      Matrix.of fun q₁ q₂ ↦
        (D : ℝ)⁻¹ * (((if q₁.1 = k then (1 : ℝ) else 0) - (if q₁.1 = ℓ then 1 else 0)) *
          ((if q₂.1 = k then (1 : ℝ) else 0) - (if q₂.1 = ℓ then 1 else 0)) *
          (if q₁.2 = q₂.2 then 1 else 0)) := by rfl

@[simp, grind =]
theorem blockDiffCov_apply {R : ℕ} (D : ℕ) (k ℓ : Fin R) (q₁ q₂ : Fin R × Fin D) :
    blockDiffCov D k ℓ q₁ q₂ =
      (D : ℝ)⁻¹ * (((if q₁.1 = k then (1 : ℝ) else 0) - (if q₁.1 = ℓ then 1 else 0)) *
        ((if q₂.1 = k then (1 : ℝ) else 0) - (if q₂.1 = ℓ then 1 else 0)) *
        (if q₁.2 = q₂.2 then 1 else 0)) := by rfl

private lemma blockDiffCov_eq_blockCrossCov {R : ℕ} (D : ℕ) (k ℓ : Fin R) :
    blockDiffCov D k ℓ =
      blockCrossCov D k k + blockCrossCov D ℓ ℓ - blockCrossCov D k ℓ - blockCrossCov D ℓ k := by
  ext q₁ q₂; simp only [blockDiffCov_apply, Matrix.sub_apply, Matrix.add_apply,
    blockCrossCov_apply]; ring

/-- `blockDiffCov D k ℓ` is Hermitian (symmetric). -/
theorem isHermitian_blockDiffCov {R : ℕ} (D : ℕ) (k ℓ : Fin R) :
    (blockDiffCov D k ℓ).IsHermitian := by
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [blockDiffCov_eq_blockCrossCov]
  simp only [conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.add_apply]
  have h1 : blockCrossCov D k k (j, β) (i, α) = blockCrossCov D k k (i, α) (j, β) := by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (transpose_blockCrossCov D k k) (i, α)) (j, β)
  have h2 : blockCrossCov D ℓ ℓ (j, β) (i, α) = blockCrossCov D ℓ ℓ (i, α) (j, β) := by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (transpose_blockCrossCov D ℓ ℓ) (i, α)) (j, β)
  have h3 : blockCrossCov D k ℓ (j, β) (i, α) = blockCrossCov D ℓ k (i, α) (j, β) := by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (transpose_blockCrossCov D k ℓ) (i, α)) (j, β)
  have h4 : blockCrossCov D ℓ k (j, β) (i, α) = blockCrossCov D k ℓ (i, α) (j, β) := by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (transpose_blockCrossCov D ℓ k) (i, α)) (j, β)
  rw [h1, h2, h3, h4]; ring

/-- Bilinear form identity `(X, Q^{kℓ} Y) = D⁻¹ ∑ γ, (X_{kγ} - X_{ℓγ}) (Y_{kγ} - Y_{ℓγ})`. -/
theorem dotProduct_blockDiffCov_mulVec {R D : ℕ} (k ℓ : Fin R) (X Y : Fin R × Fin D → ℝ) :
    X ⬝ᵥ (blockDiffCov D k ℓ *ᵥ Y) =
      (D : ℝ)⁻¹ * ∑ γ : Fin D, (X (k, γ) - X (ℓ, γ)) * (Y (k, γ) - Y (ℓ, γ)) := by
  rw [blockDiffCov_eq_blockCrossCov, sub_mulVec, sub_mulVec, add_mulVec, dotProduct_sub,
    dotProduct_sub, dotProduct_add, dotProduct_blockCrossCov_mulVec,
    dotProduct_blockCrossCov_mulVec, dotProduct_blockCrossCov_mulVec,
    dotProduct_blockCrossCov_mulVec]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For `k ≠ ℓ` and `D ≠ 0`, `trace (blockDiffCov D k ℓ) = 2`. -/
theorem trace_blockDiffCov {R D : ℕ} {k ℓ : Fin R} (hkℓ : k ≠ ℓ) (hD : D ≠ 0) :
    (blockDiffCov D k ℓ).trace = 2 := by
  have hoff (p q : Fin R) (hpq : p ≠ q) : (blockCrossCov D p q).trace = 0 :=
    Finset.sum_eq_zero fun ⟨i, α⟩ _ ↦ by
      by_cases hip : i = p
      · subst hip; simp [diag_apply, hpq]
      · simp [diag_apply, hip]
  rw [blockDiffCov_eq_blockCrossCov, trace_sub, trace_sub, trace_add,
    trace_blockCrossCov_self k hD, trace_blockCrossCov_self ℓ hD,
    hoff k ℓ hkℓ, hoff ℓ k hkℓ.symm]
  norm_num

/-- Average of `blockDiffCov D p.1.1 p.1.2` over all `p : UpperPair R`. -/
def blockDiffCovAvg (R D : ℕ) : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ :=
  (Fintype.card (UpperPair R) : ℝ)⁻¹ • ∑ p : UpperPair R, blockDiffCov D p.1.1 p.1.2

theorem blockDiffCovAvg_def (R D : ℕ) :
    blockDiffCovAvg R D =
      (Fintype.card (UpperPair R) : ℝ)⁻¹ • ∑ p : UpperPair R, blockDiffCov D p.1.1 p.1.2 := by rfl

/-- Off-diagonal remainder `B_{rd} = -(2 / (R (R - 1) D)) ((1 - δ_{ij}) I_D)_{i,j}` in the average
covariance decomposition of `blockDiffCovAvg R D`. -/
def blockDiffCovRem (R D : ℕ) : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ :=
  Matrix.of fun q₁ q₂ ↦
    if q₁.1 ≠ q₂.1 ∧ q₁.2 = q₂.2 then -2 / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ)) else 0

theorem blockDiffCovRem_def (R D : ℕ) :
    blockDiffCovRem R D =
      Matrix.of fun q₁ q₂ ↦
        if q₁.1 ≠ q₂.1 ∧ q₁.2 = q₂.2 then -2 / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ)) else 0 := by
  rfl

/-- Exact average covariance decomposition
`blockDiffCovAvg R D = (2 / (R * D)) • 1 + blockDiffCovRem R D` for `2 ≤ R` and `1 ≤ D`. -/
theorem blockDiffCovAvg_eq {R D : ℕ} (hR : 2 ≤ R) (hD : 1 ≤ D) :
    blockDiffCovAvg R D = (2 / ((R : ℝ) * (D : ℝ))) • 1 + blockDiffCovRem R D := by
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hR)
  have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hD)
  have hcard : (Fintype.card (UpperPair R) : ℝ) = (R : ℝ) * ((R : ℝ) - 1) / 2 := by
    have h2 := congrArg (Nat.cast (R := ℝ)) (two_mul_card_upperPair R)
    have hsub : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
    push_cast at h2; rw [hsub] at h2; linarith
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [blockDiffCovAvg_def, Matrix.smul_apply, Matrix.sum_apply, hcard, Matrix.add_apply,
    Matrix.smul_apply, blockDiffCovRem_def, of_apply, smul_eq_mul, smul_eq_mul]
  have hdbl := two_mul_sum_upperPair (fun k ℓ : Fin R ↦ blockDiffCov D k ℓ (i, α) (j, β))
    (fun k ℓ ↦ by simp only [blockDiffCov_apply]; ring) (fun k ↦ by simp)
  have hsum : (∑ k : Fin R, ∑ ℓ : Fin R, blockDiffCov D k ℓ (i, α) (j, β)) =
      (D : ℝ)⁻¹ * (if α = β then 1 else 0) * (2 * ((R : ℝ) * (if i = j then 1 else 0) - 1)) := by
    have hdiag_sum :
        (∑ k : Fin R, (if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
          if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hoff_sum (a b : Fin R) :
        (∑ k : Fin R, ∑ ℓ : Fin R, (if a = k then (1 : ℝ) else 0) * (if b = ℓ then 1 else 0)) =
          1 := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro ℓ _ hℓ; simp [Ne.symm hℓ]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hexp (k ℓ : Fin R) :
        blockDiffCov D k ℓ (i, α) (j, β) =
          (D : ℝ)⁻¹ * (if α = β then 1 else 0) *
            ((if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0) +
              (if i = ℓ then 1 else 0) * (if j = ℓ then 1 else 0) -
              (if i = k then 1 else 0) * (if j = ℓ then 1 else 0) -
              (if i = ℓ then 1 else 0) * (if j = k then 1 else 0)) := by
      rw [blockDiffCov_apply]; ring
    simp_rw [hexp, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin R, ∑ ℓ : Fin R,
        (if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
        (R : ℝ) * (if i = j then 1 else 0) := by
      have hinner (k : Fin R) : (∑ _ℓ : Fin R,
          (if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
          (R : ℝ) * ((if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum, hdiag_sum]
    have h2' : (∑ k : Fin R, ∑ ℓ : Fin R,
        (if i = ℓ then (1 : ℝ) else 0) * (if j = ℓ then 1 else 0)) =
        (R : ℝ) * (if i = j then 1 else 0) := by
      rw [Finset.sum_comm]
      have hinner (ℓ : Fin R) : (∑ _k : Fin R,
          (if i = ℓ then (1 : ℝ) else 0) * (if j = ℓ then 1 else 0)) =
          (R : ℝ) * ((if i = ℓ then (1 : ℝ) else 0) * (if j = ℓ then 1 else 0)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum, hdiag_sum]
    have h3 : ∑ k : Fin R, ∑ ℓ : Fin R,
        (if i = k then (1 : ℝ) else 0) * (if j = ℓ then 1 else 0) = 1 := hoff_sum i j
    have h4 : ∑ k : Fin R, ∑ ℓ : Fin R,
        (if i = ℓ then (1 : ℝ) else 0) * (if j = k then 1 else 0) = 1 := by
      rw [Finset.sum_comm]
      have hcomm : (∑ ℓ : Fin R, ∑ k : Fin R,
          (if i = ℓ then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
          ∑ k : Fin R, ∑ ℓ : Fin R,
            (if i = k then (1 : ℝ) else 0) * (if j = ℓ then 1 else 0) := rfl
      rw [hcomm]; exact hoff_sum i j
    rw [h1, h2', h3, h4]; ring
  have hval : (∑ p : UpperPair R, blockDiffCov D p.1.1 p.1.2 (i, α) (j, β)) =
      (D : ℝ)⁻¹ * (if α = β then 1 else 0) * ((R : ℝ) * (if i = j then 1 else 0) - 1) := by
    linarith
  rw [hval, Matrix.one_apply]
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero, mul_one]
      field_simp [hR_pos.ne', hR1_pos.ne', hD_pos.ne']
    · have hp_ne : (i, α) ≠ (j, α) := fun h ↦ hij (Prod.ext_iff.mp h).1
      simp only [↓reduceIte, hij, hp_ne, ne_eq, not_false_eq_true, and_self, mul_zero, zero_add]
      field_simp [hR_pos.ne', hR1_pos.ne', hD_pos.ne']; ring
  · have hp_ne : (i, α) ≠ (j, β) := fun h ↦ hαβ (Prod.ext_iff.mp h).2
    simp [hαβ, hp_ne]

/-- Squared Frobenius norm of `blockDiffCovRem R D` equals `4 / (R * (R - 1) * D)` for `2 ≤ R` and
`1 ≤ D`. -/
theorem frobeniusNorm_blockDiffCovRem_sq {R D : ℕ} (hR : 2 ≤ R) (hD : 1 ≤ D) :
    (blockDiffCovRem R D).matrixFrobNorm ^ 2 = 4 / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ)) := by
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hR)
  have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hD)
  set c := -2 / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ))
  rw [Matrix.matrixFrobNorm_sq_real, Fintype.sum_prod_type]
  have hinner (i : Fin R) (α : Fin D) :
      ∑ q₂ : Fin R × Fin D, blockDiffCovRem R D (i, α) q₂ ^ 2 = ((R : ℝ) - 1) * c ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrow (j : Fin R) :
        ∑ β : Fin D, blockDiffCovRem R D (i, α) (j, β) ^ 2 =
          if i ≠ j then c ^ 2 else 0 := by
      rw [Finset.sum_eq_single α]
      · by_cases hij : i = j <;> simp [blockDiffCovRem_def, hij, c]
      · intro β _ hβ; simp [blockDiffCovRem_def, Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ α) h
    simp_rw [hrow]
    have heq : (Finset.univ.filter fun j : Fin R ↦ i ≠ j) = Finset.univ.erase i := by
      ext j; simp [eq_comm]
    rw [← Finset.sum_filter, heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ R),
      Nat.cast_one]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [c]; field_simp [hR_pos.ne', hR1_pos.ne', hD_pos.ne']; ring

end SparseBlockModels

end Papers.arxiv_2103_03204
