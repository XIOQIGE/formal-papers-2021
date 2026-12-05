module

/- Source paper attribution (adapted work):
Authors: Santanu Mandal and Ranjit Mehatari
Title: "On the Seidel spectrum of threshold graphs"
Source: arXiv:2101.03364 (v1), https://arxiv.org/abs/2101.03364
Copyright (c) 2021 Santanu Mandal and Ranjit Mehatari (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors is implied. -/

public import Papers.arxiv_2101_03364.QuotientSpectrum

/-!
# Orthogonal Eigenbases and Multiplicity of `±1` for Threshold Graphs

Explicit orthogonal eigenbases for `-1` and `+1`, exact multiplicity formulas on
`creationThresholdGraph (blockBinaryString s t)`, and verification of the `01100111` example from
Section 3.2 of Santanu Mandal and Ranjit Mehatari, *On the Seidel spectrum of threshold graphs*
(`arXiv:2101.03364v1`).

## Main declarations

1. **Block orthogonal vectors**:
   - `Papers.arxiv_2101_03364.seidelBlockOrthVec`,
     `Papers.arxiv_2101_03364.seidelBlockOrthVec_def`,
     `Papers.arxiv_2101_03364.seidelBlockOrthVec_apply`,
     `Papers.arxiv_2101_03364.seidelBlockOrthVec_ne_zero`,
     `Papers.arxiv_2101_03364.sum_seidelBlockOrthVec`,
     `Papers.arxiv_2101_03364.dotProduct_seidelBlockOrthVec_eq_zero`.
2. **Orthogonal `-1`- and `+1`-eigenbases and exact multiplicities**:
   - `Papers.arxiv_2101_03364.seidelNegOneEigvec`,
     `Papers.arxiv_2101_03364.seidelNegOneEigvec_def`,
     `Papers.arxiv_2101_03364.seidelNegOneEigvec_apply_blockSigmaEquiv`,
     `Papers.arxiv_2101_03364.seidelNegOneEigvec_ne_zero`,
     `Papers.arxiv_2101_03364.seidelMatrix_mulVec_seidelNegOneEigvec`,
     `Papers.arxiv_2101_03364.dotProduct_seidelNegOneEigvec_eq_zero`,
     `Papers.arxiv_2101_03364.dotProduct_seidelLiftMatrix_seidelNegOneEigvec`,
     `Papers.arxiv_2101_03364.linearIndependent_seidelNegOneEigvec`.
   - `Papers.arxiv_2101_03364.seidelPosOneEigvec`,
     `Papers.arxiv_2101_03364.seidelPosOneEigvec_def`,
     `Papers.arxiv_2101_03364.seidelPosOneEigvec_apply_blockSigmaEquiv`,
     `Papers.arxiv_2101_03364.seidelPosOneEigvec_ne_zero`,
     `Papers.arxiv_2101_03364.seidelMatrix_mulVec_seidelPosOneEigvec`,
     `Papers.arxiv_2101_03364.dotProduct_seidelPosOneEigvec_eq_zero`,
     `Papers.arxiv_2101_03364.dotProduct_seidelLiftMatrix_seidelPosOneEigvec`,
     `Papers.arxiv_2101_03364.linearIndependent_seidelPosOneEigvec`.
   - `Papers.arxiv_2101_03364.theorem_3_5_neg_one_multiplicity`,
     `Papers.arxiv_2101_03364.theorem_3_6_pos_one_multiplicity`.
3. **Concrete Section 3.2 example**:
   - `Papers.arxiv_2101_03364.example_3_2_multiplicities_and_eigenvectors`.

## Source correspondence

From `Seidel_Threshold_21_01_09_RM.tex`, Section 3.2:
- Lines 518–534: `seidelBlockOrthVec`, `seidelNegOneEigvec`, `seidelPosOneEigvec`.
- Lines 537–552 (``): `theorem_3_5_neg_one_multiplicity`.
- Lines 555–570 (``): `theorem_3_6_pos_one_multiplicity`.
- Lines 574–593: `example_3_2_multiplicities_and_eigenvectors`.

## Formalization notes

- Theorems in Section 3.2 use the positive block-run representation
  `0^{s_1} 1^{t_1} ... 0^{s_k} 1^{t_k}` with `1 ≤ k`, `1 ≤ s i`, and `1 ≤ t i`.
- A routine typographical slip inside the source proof of Theorem 3.5 (`1 ≤ j < m` on line 545)
  does not affect the theorem statement.
-/

public section

namespace Papers.arxiv_2101_03364

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Orthogonal Eigenbases and Multiplicity of `±1` -/

section OrthogonalEigenbasesAndMultiplicities

/-- The orthogonal block vector `X_j^n : Fin n → ℝ` (0-indexed `j` with `j + 1 < n`), equal to
`1` on coordinates `< j + 1`, `-(j + 1)` on coordinate `j + 1`, and `0` above `j + 1`. -/
def seidelBlockOrthVec (n j : ℕ) : Fin n → ℝ :=
  fun a ↦ if a.1 < j + 1 then 1 else if a.1 = j + 1 then -((j + 1 : ℕ) : ℝ) else 0

/-- Definitional unfolding of `Papers.arxiv_2101_03364.seidelBlockOrthVec`. -/
theorem seidelBlockOrthVec_def (n j : ℕ) :
    seidelBlockOrthVec n j =
      fun a ↦ if a.1 < j + 1 then 1 else if a.1 = j + 1 then -((j + 1 : ℕ) : ℝ) else 0 := by
  delta seidelBlockOrthVec; rfl

/-- Entrywise formula for `Papers.arxiv_2101_03364.seidelBlockOrthVec`. -/
@[simp, grind =]
theorem seidelBlockOrthVec_apply (n j : ℕ) (a : Fin n) :
    seidelBlockOrthVec n j a =
      if a.1 < j + 1 then 1 else if a.1 = j + 1 then -((j + 1 : ℕ) : ℝ) else 0 := by
  rw [seidelBlockOrthVec_def]

/-- When `j + 1 < n`, `seidelBlockOrthVec n j` is nonzero. -/
theorem seidelBlockOrthVec_ne_zero {n j : ℕ} (hj : j + 1 < n) :
    seidelBlockOrthVec n j ≠ 0 := by
  refine Function.ne_iff.mpr ⟨⟨0, by omega⟩, ?_⟩; simp

/-- When `j + 1 < n`, the entries of `seidelBlockOrthVec n j` sum to `0`. -/
theorem sum_seidelBlockOrthVec {n j : ℕ} (hj : j + 1 < n) :
    ∑ a : Fin n, seidelBlockOrthVec n j a = 0 := by
  let p : Fin n := ⟨j + 1, hj⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hrest :
      ∑ a ∈ Finset.univ.erase p, seidelBlockOrthVec n j a =
        ∑ a ∈ Finset.univ.erase p, (if a.1 < j + 1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun a ha ↦ by
      have hne : a.1 ≠ j + 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp ha).1
      rw [seidelBlockOrthVec_apply]
      by_cases h1 : a.1 < j + 1
      · simp [h1]
      · simp [h1, hne]
  have hadd :
      ∑ a ∈ Finset.univ.erase p, (if a.1 < j + 1 then (1 : ℝ) else 0) =
        ∑ a : Fin n, (if a.1 < j + 1 then (1 : ℝ) else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]; simp [p]
  let e : {a : Fin n // a ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < j + 1} ≃ Fin (j + 1) :=
    { toFun := fun a ↦ ⟨a.1.1, (Finset.mem_filter.mp a.2).2⟩
      invFun := fun b ↦ ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter fun a : Fin n ↦ a.1 < j + 1).card = j + 1 := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  rw [show seidelBlockOrthVec n j p = -((j + 1 : ℕ) : ℝ) by simp [seidelBlockOrthVec_apply, p],
    hrest, hadd, Finset.sum_boole, hcard]; ring

private lemma dotProduct_seidelBlockOrthVec_lt {n j₁ j₂ : ℕ} (hj₁ : j₁ + 1 < n)
    (hlt : j₁ < j₂) :
    dotProduct (seidelBlockOrthVec n j₁) (seidelBlockOrthVec n j₂) = 0 := by
  have hterm : ∀ a : Fin n,
      seidelBlockOrthVec n j₁ a * seidelBlockOrthVec n j₂ a = seidelBlockOrthVec n j₁ a := by
    intro a; rw [seidelBlockOrthVec_apply, seidelBlockOrthVec_apply]
    split_ifs <;> first | omega | ring
  simp_rw [dotProduct, hterm]; exact sum_seidelBlockOrthVec hj₁

/-- For distinct indices `j₁ ≠ j₂` with `j₁ + 1 < n` and `j₂ + 1 < n`,
`seidelBlockOrthVec n j₁` and `seidelBlockOrthVec n j₂` are orthogonal. -/
theorem dotProduct_seidelBlockOrthVec_eq_zero {n j₁ j₂ : ℕ} (hj₁ : j₁ + 1 < n)
    (hj₂ : j₂ + 1 < n) (hne : j₁ ≠ j₂) :
    dotProduct (seidelBlockOrthVec n j₁) (seidelBlockOrthVec n j₂) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact dotProduct_seidelBlockOrthVec_lt hj₁ hlt
  · rw [dotProduct_comm]; exact dotProduct_seidelBlockOrthVec_lt hj₂ hgt

private lemma dotProduct_blockSigmaEquiv_eq {k : ℕ} (s t : Fin k → ℕ)
    (f g : Fin (blockBinaryString s t).length → ℝ) :
    dotProduct f g =
      ∑ m : Fin (2 * k), ∑ a : Fin (blockPartSize s t m),
        f (blockSigmaEquiv s t ⟨m, a⟩) * g (blockSigmaEquiv s t ⟨m, a⟩) := by
  rw [dotProduct, ← (blockSigmaEquiv s t).sum_comp, Fintype.sum_sigma]

private lemma seidelMatrix_mulVec_of_blockZeroSum {k : ℕ} {s t : Fin k → ℕ}
    {y : Fin (blockBinaryString s t).length → ℝ} {lam : ℝ}
    (hzero : (y ∘ blockSigmaEquiv s t) ∈ Matrix.blockZeroSumSubspace (blockPartSize s t))
    (heig : ∀ (m : Fin (2 * k)) (a : Fin (blockPartSize s t m)),
      (-(if Even m.1 then (1 : ℝ) else -1)) * y (blockSigmaEquiv s t ⟨m, a⟩) =
        lam * y (blockSigmaEquiv s t ⟨m, a⟩)) :
    (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ *ᵥ y = lam • y := by
  let w : (Σ m : Fin (2 * k), Fin (blockPartSize s t m)) → ℝ := y ∘ blockSigmaEquiv s t
  ext v; obtain ⟨u, rfl⟩ := (blockSigmaEquiv s t).surjective v
  rw [Matrix.mulVec, dotProduct, ← (blockSigmaEquiv s t).sum_comp]
  have hre :
      ∑ u' : Σ m : Fin (2 * k), Fin (blockPartSize s t m),
          (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ
              (blockSigmaEquiv s t u) (blockSigmaEquiv s t u') *
            y (blockSigmaEquiv s t u') =
        (blockSeidelMatrix s t *ᵥ w) u := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    have hmat := congrFun (congrFun
      (seidelMatrix_creationThresholdGraph_blockBinaryString_reindex s t) u) u'
    rw [← hmat, Matrix.submatrix_apply]; rfl
  have hblk : (blockSeidelMatrix s t *ᵥ w) u =
      (0 - if Even u.1.1 then (1 : ℝ) else -1) * w u := by
    rw [blockSeidelMatrix_def,
      Matrix.shiftedBlockEquitableMatrix_eq_diagonal_add_blockEquitableMatrix,
      Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
      Matrix.mulVec_blockEquitableMatrix_of_mem_blockZeroSumSubspace _ _ _ hzero u.1 u.2]
    ring
  rw [hre, hblk, zero_sub]
  simpa [w, Pi.smul_apply, smul_eq_mul] using heig u.1 u.2

private lemma dotProduct_seidelLiftMatrix_eq_zero_of_blockZeroSum {k : ℕ} {s t : Fin k → ℕ}
    (X : Fin (2 * k) → ℝ) {y : Fin (blockBinaryString s t).length → ℝ}
    (hzero : (y ∘ blockSigmaEquiv s t) ∈ Matrix.blockZeroSumSubspace (blockPartSize s t)) :
    dotProduct (seidelLiftMatrix s t *ᵥ X) y = 0 := by
  rw [dotProduct_blockSigmaEquiv_eq]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hsum :
      ∑ a : Fin (blockPartSize s t m),
          (seidelLiftMatrix s t *ᵥ X) (blockSigmaEquiv s t ⟨m, a⟩) *
            y (blockSigmaEquiv s t ⟨m, a⟩) =
        X m * ∑ a : Fin (blockPartSize s t m), y (blockSigmaEquiv s t ⟨m, a⟩) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [seidelLiftMatrix_mulVec_blockSigmaEquiv]
  have hm : ∑ a : Fin (blockPartSize s t m), y (blockSigmaEquiv s t ⟨m, a⟩) = 0 := hzero m
  rw [hsum, hm, mul_zero]

private lemma linearIndependent_of_pairwise_dotProduct_eq_zero {α ι : Type*} [Fintype ι]
    {v : α → ι → ℝ} (hne : ∀ a, v a ≠ 0) (horth : ∀ a b, a ≠ b → dotProduct (v a) (v b) = 0) :
    LinearIndependent ℝ v := by
  rw [linearIndependent_iff']
  intro s c hsum a ha
  have hdot := congrArg (fun u ↦ dotProduct u (v a)) hsum
  rw [zero_dotProduct, sum_dotProduct, Finset.sum_eq_single a] at hdot
  · simp only [smul_dotProduct, smul_eq_mul] at hdot
    have hpos : 0 < dotProduct (v a) (v a) := by
      rw [dotProduct]; obtain ⟨i, hi⟩ := Function.ne_iff.mp (hne a)
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v a j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    exact (mul_eq_zero.mp hdot).resolve_right hpos.ne'
  · intro b _ hba; simp only [smul_dotProduct, smul_eq_mul, horth b a hba, mul_zero]
  · intro hmem; exact absurd ha hmem

private lemma blockOrth_ne_zero {k : ℕ} {s t : Fin k → ℕ}
    (y : Fin (blockBinaryString s t).length → ℝ) (m₀ : Fin (2 * k)) {j : ℕ}
    (hj : j + 1 < blockPartSize s t m₀)
    (hy : ∀ u, y (blockSigmaEquiv s t u) =
      if u.1 = m₀ then seidelBlockOrthVec (blockPartSize s t u.1) j u.2 else 0) :
    y ≠ 0 := by
  refine Function.ne_iff.mpr ⟨blockSigmaEquiv s t ⟨m₀, ⟨0, by omega⟩⟩, ?_⟩
  rw [hy]; simp [seidelBlockOrthVec_apply]

private lemma blockOrth_mem_blockZeroSum {k : ℕ} {s t : Fin k → ℕ}
    (y : Fin (blockBinaryString s t).length → ℝ) (m₀ : Fin (2 * k)) {j : ℕ}
    (hj : j + 1 < blockPartSize s t m₀)
    (hy : ∀ u, y (blockSigmaEquiv s t u) =
      if u.1 = m₀ then seidelBlockOrthVec (blockPartSize s t u.1) j u.2 else 0) :
    (y ∘ blockSigmaEquiv s t) ∈ Matrix.blockZeroSumSubspace (blockPartSize s t) := by
  rw [Matrix.mem_blockZeroSumSubspace_iff]; intro m
  by_cases hm : m = m₀
  · subst hm; simp only [Function.comp_apply, hy, ↓reduceIte]; exact sum_seidelBlockOrthVec hj
  · simp [Function.comp_apply, hy, hm]

private lemma blockOrth_dotProduct_eq_zero {k : ℕ} {s t : Fin k → ℕ}
    (y₁ y₂ : Fin (blockBinaryString s t).length → ℝ) (m₁ m₂ : Fin (2 * k)) {j₁ j₂ : ℕ}
    (hj₁ : j₁ + 1 < blockPartSize s t m₁) (hj₂ : j₂ + 1 < blockPartSize s t m₂)
    (hy₁ : ∀ u, y₁ (blockSigmaEquiv s t u) =
      if u.1 = m₁ then seidelBlockOrthVec (blockPartSize s t u.1) j₁ u.2 else 0)
    (hy₂ : ∀ u, y₂ (blockSigmaEquiv s t u) =
      if u.1 = m₂ then seidelBlockOrthVec (blockPartSize s t u.1) j₂ u.2 else 0)
    (hne : m₁ ≠ m₂ ∨ j₁ ≠ j₂) :
    dotProduct y₁ y₂ = 0 := by
  rw [dotProduct_blockSigmaEquiv_eq]
  by_cases hm : m₁ = m₂
  · subst hm
    rw [Finset.sum_eq_single m₁]
    · simp only [hy₁, hy₂, ↓reduceIte]
      exact dotProduct_seidelBlockOrthVec_eq_zero hj₁ hj₂ (hne.resolve_left (fun h ↦ h rfl))
    · intro m _ hne_m; simp [hy₁, hne_m]
    · intro hmem; exact absurd (Finset.mem_univ m₁) hmem
  · refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hm₁ : m = m₁
    · subst hm₁; simp [hy₁, hy₂, hm]
    · simp [hy₁, hm₁]

private lemma blockOrth_linearIndependent {k : ℕ} {s t : Fin k → ℕ} {b : Fin k → ℕ}
    (hb : ∀ i, 1 ≤ b i) (m : Fin k → Fin (2 * k))
    (hm_inj : ∀ i₁ i₂, m i₁ = m i₂ → i₁ = i₂) (hm_sz : ∀ i, blockPartSize s t (m i) = b i)
    (v : (i : Fin k) → ℕ → Fin (blockBinaryString s t).length → ℝ)
    (hv : ∀ i j u, v i j (blockSigmaEquiv s t u) =
      if u.1 = m i then seidelBlockOrthVec (blockPartSize s t u.1) j u.2 else 0) :
    LinearIndependent ℝ (fun p : Σ i : Fin k, Fin (b i - 1) ↦ v p.1 p.2.1) := by
  refine linearIndependent_of_pairwise_dotProduct_eq_zero
    (fun p ↦ blockOrth_ne_zero _ (m p.1) (by rw [hm_sz]; have := p.2.isLt; have := hb p.1; omega)
      (hv p.1 p.2.1))
    fun p₁ p₂ hp ↦ blockOrth_dotProduct_eq_zero _ _ (m p₁.1) (m p₂.1)
      (by rw [hm_sz]; have := p₁.2.isLt; have := hb p₁.1; omega)
      (by rw [hm_sz]; have := p₂.2.isLt; have := hb p₂.1; omega) (hv _ _) (hv _ _) ?_
  by_cases hi : p₁.1 = p₂.1
  · right; intro hj; apply hp
    rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
    dsimp at hi hj; subst hi; congr 1; exact Fin.ext hj
  · exact .inl fun h ↦ hi (hm_inj _ _ h)

/-- The orthogonal `-1`-eigenvector `Y_{s_i}(j)` supported in the `s_i` (`false`) block at index
`i : Fin k` (using 0-indexed `j` with `j + 1 < s i`). -/
def seidelNegOneEigvec {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) (j : ℕ) :
    Fin (blockBinaryString s t).length → ℝ := fun v ↦
  let u := (blockSigmaEquiv s t).symm v
  if u.1 = ⟨2 * i.1, by have := i.isLt; omega⟩ then
    seidelBlockOrthVec (blockPartSize s t u.1) j u.2 else 0

/-- Definitional unfolding of `Papers.arxiv_2101_03364.seidelNegOneEigvec`. -/
theorem seidelNegOneEigvec_def {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) (j : ℕ) :
    seidelNegOneEigvec s t i j = fun v ↦
      let u := (blockSigmaEquiv s t).symm v
      if u.1 = ⟨2 * i.1, by have := i.isLt; omega⟩ then
        seidelBlockOrthVec (blockPartSize s t u.1) j u.2 else 0 := by
  delta seidelNegOneEigvec; rfl

/-- Evaluation of `Papers.arxiv_2101_03364.seidelNegOneEigvec` at `blockSigmaEquiv s t u`. -/
@[simp, grind =]
theorem seidelNegOneEigvec_apply_blockSigmaEquiv {k : ℕ} (s t : Fin k → ℕ) (i : Fin k)
    (j : ℕ) (u : Σ m : Fin (2 * k), Fin (blockPartSize s t m)) :
    seidelNegOneEigvec s t i j (blockSigmaEquiv s t u) =
      if u.1 = ⟨2 * i.1, by have := i.isLt; omega⟩ then
        seidelBlockOrthVec (blockPartSize s t u.1) j u.2 else 0 := by
  rw [seidelNegOneEigvec_def]; dsimp only; rw [Equiv.symm_apply_apply]

/-- When `j + 1 < s i`, `seidelNegOneEigvec s t i j` is nonzero. -/
theorem seidelNegOneEigvec_ne_zero {k : ℕ} {s t : Fin k → ℕ} {i : Fin k} {j : ℕ}
    (hj : j + 1 < s i) :
    seidelNegOneEigvec s t i j ≠ 0 :=
  blockOrth_ne_zero _ ⟨2 * i.1, by have := i.isLt; omega⟩
    (by rw [blockPartSize_two_mul]; exact hj) (seidelNegOneEigvec_apply_blockSigmaEquiv s t i j)

/-- When `j + 1 < s i`, `seidelNegOneEigvec s t i j` is a `-1`-eigenvector of
`(creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ`. -/
theorem seidelMatrix_mulVec_seidelNegOneEigvec {k : ℕ} {s t : Fin k → ℕ} {i : Fin k}
    {j : ℕ} (hj : j + 1 < s i) :
    (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ *ᵥ
        seidelNegOneEigvec s t i j =
      (-1 : ℝ) • seidelNegOneEigvec s t i j := by
  refine seidelMatrix_mulVec_of_blockZeroSum
    (blockOrth_mem_blockZeroSum _ ⟨2 * i.1, by have := i.isLt; omega⟩
      (by rw [blockPartSize_two_mul]; exact hj) (seidelNegOneEigvec_apply_blockSigmaEquiv s t i j))
    fun m a ↦ ?_
  by_cases hm : m = ⟨2 * i.1, by have := i.isLt; omega⟩
  · subst hm
    have hev : Even (⟨2 * i.1, by have := i.isLt; omega⟩ : Fin (2 * k)).1 := ⟨i.1, by ring⟩
    simp [hev]
  · simp [hm]

/-- Distinct vectors `seidelNegOneEigvec s t i₁ j₁` and `seidelNegOneEigvec s t i₂ j₂`
(`j₁ + 1 < s i₁`, `j₂ + 1 < s i₂`, and `i₁ ≠ i₂ ∨ j₁ ≠ j₂`) are orthogonal. -/
theorem dotProduct_seidelNegOneEigvec_eq_zero {k : ℕ} {s t : Fin k → ℕ}
    {i₁ i₂ : Fin k} {j₁ j₂ : ℕ} (hj₁ : j₁ + 1 < s i₁) (hj₂ : j₂ + 1 < s i₂)
    (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    dotProduct (seidelNegOneEigvec s t i₁ j₁) (seidelNegOneEigvec s t i₂ j₂) = 0 :=
  blockOrth_dotProduct_eq_zero _ _ ⟨2 * i₁.1, by have := i₁.isLt; omega⟩
    ⟨2 * i₂.1, by have := i₂.isLt; omega⟩ (by rw [blockPartSize_two_mul]; exact hj₁)
    (by rw [blockPartSize_two_mul]; exact hj₂) (seidelNegOneEigvec_apply_blockSigmaEquiv s t i₁ j₁)
    (seidelNegOneEigvec_apply_blockSigmaEquiv s t i₂ j₂) (hne.elim
      (fun hi ↦ .inl fun h ↦ hi (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)))
      .inr)

/-- Every `seidelNegOneEigvec s t i j` (`j + 1 < s i`) is orthogonal to every lifted quotient
vector `seidelLiftMatrix s t *ᵥ X`. -/
theorem dotProduct_seidelLiftMatrix_seidelNegOneEigvec {k : ℕ} (s t : Fin k → ℕ)
    (X : Fin (2 * k) → ℝ) {i : Fin k} {j : ℕ} (hj : j + 1 < s i) :
    dotProduct (seidelLiftMatrix s t *ᵥ X) (seidelNegOneEigvec s t i j) = 0 :=
  dotProduct_seidelLiftMatrix_eq_zero_of_blockZeroSum X
    (blockOrth_mem_blockZeroSum _ ⟨2 * i.1, by have := i.isLt; omega⟩
      (by rw [blockPartSize_two_mul]; exact hj) (seidelNegOneEigvec_apply_blockSigmaEquiv s t i j))

/-- The family of vectors `seidelNegOneEigvec s t p.1 p.2.1` indexed by
`p : Σ i : Fin k, Fin (s i - 1)` is linearly independent. -/
theorem linearIndependent_seidelNegOneEigvec {k : ℕ} (s t : Fin k → ℕ)
    (hs : ∀ i, 1 ≤ s i) :
    LinearIndependent ℝ
      (fun p : Σ i : Fin k, Fin (s i - 1) ↦ seidelNegOneEigvec s t p.1 p.2.1) :=
  blockOrth_linearIndependent hs (fun i ↦ ⟨2 * i.1, by have := i.isLt; omega⟩)
    (fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (blockPartSize_two_mul s t) (seidelNegOneEigvec s t)
    (seidelNegOneEigvec_apply_blockSigmaEquiv s t)

/-- The orthogonal `+1`-eigenvector `Z_{t_i}(j)` supported in the `t_i` (`true`) block at index
`i : Fin k` (using 0-indexed `j` with `j + 1 < t i`). -/
def seidelPosOneEigvec {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) (j : ℕ) :
    Fin (blockBinaryString s t).length → ℝ := fun v ↦
  let u := (blockSigmaEquiv s t).symm v
  if u.1 = ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ then
    seidelBlockOrthVec (blockPartSize s t u.1) j u.2 else 0

/-- Definitional unfolding of `Papers.arxiv_2101_03364.seidelPosOneEigvec`. -/
theorem seidelPosOneEigvec_def {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) (j : ℕ) :
    seidelPosOneEigvec s t i j = fun v ↦
      let u := (blockSigmaEquiv s t).symm v
      if u.1 = ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ then
        seidelBlockOrthVec (blockPartSize s t u.1) j u.2 else 0 := by
  delta seidelPosOneEigvec; rfl

/-- Evaluation of `Papers.arxiv_2101_03364.seidelPosOneEigvec` at `blockSigmaEquiv s t u`. -/
@[simp, grind =]
theorem seidelPosOneEigvec_apply_blockSigmaEquiv {k : ℕ} (s t : Fin k → ℕ) (i : Fin k)
    (j : ℕ) (u : Σ m : Fin (2 * k), Fin (blockPartSize s t m)) :
    seidelPosOneEigvec s t i j (blockSigmaEquiv s t u) =
      if u.1 = ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ then
        seidelBlockOrthVec (blockPartSize s t u.1) j u.2 else 0 := by
  rw [seidelPosOneEigvec_def]; dsimp only; rw [Equiv.symm_apply_apply]

/-- When `j + 1 < t i`, `seidelPosOneEigvec s t i j` is nonzero. -/
theorem seidelPosOneEigvec_ne_zero {k : ℕ} {s t : Fin k → ℕ} {i : Fin k} {j : ℕ}
    (hj : j + 1 < t i) :
    seidelPosOneEigvec s t i j ≠ 0 :=
  blockOrth_ne_zero _ ⟨2 * i.1 + 1, by have := i.isLt; omega⟩
    (by rw [blockPartSize_two_mul_add_one]; exact hj)
    (seidelPosOneEigvec_apply_blockSigmaEquiv s t i j)

/-- When `j + 1 < t i`, `seidelPosOneEigvec s t i j` is a `1`-eigenvector of
`(creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ`. -/
theorem seidelMatrix_mulVec_seidelPosOneEigvec {k : ℕ} {s t : Fin k → ℕ} {i : Fin k}
    {j : ℕ} (hj : j + 1 < t i) :
    (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ *ᵥ
        seidelPosOneEigvec s t i j =
      (1 : ℝ) • seidelPosOneEigvec s t i j := by
  refine seidelMatrix_mulVec_of_blockZeroSum
    (blockOrth_mem_blockZeroSum _ ⟨2 * i.1 + 1, by have := i.isLt; omega⟩
      (by rw [blockPartSize_two_mul_add_one]; exact hj)
      (seidelPosOneEigvec_apply_blockSigmaEquiv s t i j))
    fun m a ↦ ?_
  by_cases hm : m = ⟨2 * i.1 + 1, by have := i.isLt; omega⟩
  · subst hm; simp [Nat.not_even_two_mul_add_one i.1]
  · simp [hm]

/-- Distinct vectors `seidelPosOneEigvec s t i₁ j₁` and `seidelPosOneEigvec s t i₂ j₂`
(`j₁ + 1 < t i₁`, `j₂ + 1 < t i₂`, and `i₁ ≠ i₂ ∨ j₁ ≠ j₂`) are orthogonal. -/
theorem dotProduct_seidelPosOneEigvec_eq_zero {k : ℕ} {s t : Fin k → ℕ}
    {i₁ i₂ : Fin k} {j₁ j₂ : ℕ} (hj₁ : j₁ + 1 < t i₁) (hj₂ : j₂ + 1 < t i₂)
    (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    dotProduct (seidelPosOneEigvec s t i₁ j₁) (seidelPosOneEigvec s t i₂ j₂) = 0 :=
  blockOrth_dotProduct_eq_zero _ _ ⟨2 * i₁.1 + 1, by have := i₁.isLt; omega⟩
    ⟨2 * i₂.1 + 1, by have := i₂.isLt; omega⟩ (by rw [blockPartSize_two_mul_add_one]; exact hj₁)
    (by rw [blockPartSize_two_mul_add_one]; exact hj₂)
    (seidelPosOneEigvec_apply_blockSigmaEquiv s t i₁ j₁)
    (seidelPosOneEigvec_apply_blockSigmaEquiv s t i₂ j₂) (hne.elim
      (fun hi ↦ .inl fun h ↦ hi (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)))
      .inr)

/-- Every `seidelPosOneEigvec s t i j` (`j + 1 < t i`) is orthogonal to every lifted quotient
vector `seidelLiftMatrix s t *ᵥ X`. -/
theorem dotProduct_seidelLiftMatrix_seidelPosOneEigvec {k : ℕ} (s t : Fin k → ℕ)
    (X : Fin (2 * k) → ℝ) {i : Fin k} {j : ℕ} (hj : j + 1 < t i) :
    dotProduct (seidelLiftMatrix s t *ᵥ X) (seidelPosOneEigvec s t i j) = 0 :=
  dotProduct_seidelLiftMatrix_eq_zero_of_blockZeroSum X
    (blockOrth_mem_blockZeroSum _ ⟨2 * i.1 + 1, by have := i.isLt; omega⟩
      (by rw [blockPartSize_two_mul_add_one]; exact hj)
      (seidelPosOneEigvec_apply_blockSigmaEquiv s t i j))

/-- The family of vectors `seidelPosOneEigvec s t p.1 p.2.1` indexed by
`p : Σ i : Fin k, Fin (t i - 1)` is linearly independent. -/
theorem linearIndependent_seidelPosOneEigvec {k : ℕ} (s t : Fin k → ℕ)
    (ht : ∀ i, 1 ≤ t i) :
    LinearIndependent ℝ
      (fun p : Σ i : Fin k, Fin (t i - 1) ↦ seidelPosOneEigvec s t p.1 p.2.1) :=
  blockOrth_linearIndependent ht (fun i ↦ ⟨2 * i.1 + 1, by have := i.isLt; omega⟩)
    (fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (blockPartSize_two_mul_add_one s t) (seidelPosOneEigvec s t)
    (seidelPosOneEigvec_apply_blockSigmaEquiv s t)

/-- **Multiplicity of `-1` in the Seidel spectrum**: for `1 ≤ k`, `∀ i, 1 ≤ s i`, and
`∀ i, 1 ≤ t i`, the multiplicity of `-1` as an eigenvalue of
`(creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ` equals `(∑ i, s i) - k` if
`1 < t ⟨k - 1, _⟩`, and `(∑ i, s i) - k + 1` if `t ⟨k - 1, _⟩ = 1`. -/
theorem theorem_3_5_neg_one_multiplicity {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    seidelEigenvalueMultiplicity (creationThresholdGraph (blockBinaryString s t)) (-1) =
      if 1 < t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ then (∑ i : Fin k, s i) - k
      else (∑ i : Fin k, s i) - k + 1 := by
  rw [seidelEigenvalueMultiplicity_def, seidelSpectrumMultiset_blockBinaryString hs ht]
  have hc1 : (Multiset.replicate ((∑ i : Fin k, s i) - k) (-1 : ℝ)).count (-1) =
      (∑ i : Fin k, s i) - k := by simp
  have hc2 : (Multiset.replicate ((∑ i : Fin k, t i) - k) (1 : ℝ)).count (-1) = 0 := by
    rw [Multiset.count_replicate]; norm_num
  rw [Multiset.count_add, Multiset.count_add, hc1, hc2, add_zero]
  split_ifs with htk
  · rw [seidelQuotientMatrix_count_roots_neg_one_of_one_lt_last hk hs ht htk, zero_add]
  · have htk1 : t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 1 :=
      le_antisymm (not_lt.mp htk) (ht ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
    rw [seidelQuotientMatrix_neg_one_simple_of_last_eq_one hk hs ht htk1, add_comm]

/-- **Multiplicity of `+1` in the Seidel spectrum**: for `1 ≤ k`, `∀ i, 1 ≤ s i`, and
`∀ i, 1 ≤ t i`, the multiplicity of `1` as an eigenvalue of
`(creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ` equals `(∑ i, t i) - k` if
`1 < s ⟨0, hk⟩`, and `(∑ i, t i) - k + 1` if `s ⟨0, hk⟩ = 1`. -/
theorem theorem_3_6_pos_one_multiplicity {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    seidelEigenvalueMultiplicity (creationThresholdGraph (blockBinaryString s t)) 1 =
      if 1 < s ⟨0, hk⟩ then (∑ i : Fin k, t i) - k
      else (∑ i : Fin k, t i) - k + 1 := by
  rw [seidelEigenvalueMultiplicity_def, seidelSpectrumMultiset_blockBinaryString hs ht]
  have hc1 : (Multiset.replicate ((∑ i : Fin k, s i) - k) (-1 : ℝ)).count 1 = 0 := by
    rw [Multiset.count_replicate]; norm_num
  have hc2 : (Multiset.replicate ((∑ i : Fin k, t i) - k) (1 : ℝ)).count 1 =
      (∑ i : Fin k, t i) - k := by simp
  rw [Multiset.count_add, Multiset.count_add, hc1, hc2, add_zero]
  split_ifs with hs0
  · rw [seidelQuotientMatrix_count_roots_pos_one_of_one_lt_head hk hs ht hs0, zero_add]
  · have hs01 : s ⟨0, hk⟩ = 1 := le_antisymm (not_lt.mp hs0) (hs ⟨0, hk⟩)
    rw [seidelQuotientMatrix_pos_one_simple_of_head_eq_one hk hs ht hs01, add_comm]

end OrthogonalEigenbasesAndMultiplicities

/-! ### 2. Concrete Section 3.2 Example (`b = 01100111`) -/

section ConcreteExample

private lemma list_ofFn_01100111_eq
    (f : Fin (blockBinaryString ![1, 2] ![2, 3]).length → ℝ) (g : Fin 4 → ℕ → ℝ)
    (hf : ∀ (m : Fin 4) (a : Fin (blockPartSize ![1, 2] ![2, 3] m)),
      f (blockSigmaEquiv ![1, 2] ![2, 3] ⟨m, a⟩) = g m a.1) :
    List.ofFn f = [g 0 0, g 1 0, g 1 1, g 2 0, g 2 1, g 3 0, g 3 1, g 3 2] := by
  let s : Fin 2 → ℕ := ![1, 2]; let t : Fin 2 → ℕ := ![2, 3]
  let u : Fin 8 → Σ m : Fin 4, Fin (blockPartSize s t m) :=
    ![⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩,
      ⟨2, ⟨1, by decide⟩⟩, ⟨3, ⟨0, by decide⟩⟩, ⟨3, ⟨1, by decide⟩⟩, ⟨3, ⟨2, by decide⟩⟩]
  have hlt : ∀ j : Fin 7, (blockSigmaEquiv s t (u j.castSucc)).1 <
      (blockSigmaEquiv s t (u j.succ)).1 := fun j ↦ by
    change blockSigmaEquiv s t (u j.castSucc) < blockSigmaEquiv s t (u j.succ)
    rw [blockSigmaEquiv_lt_iff]; fin_cases j <;> decide
  have hlen : (blockBinaryString s t).length = 8 := by decide
  have hlo : ∀ m : ℕ, (hm : m < 8) → m ≤ (blockSigmaEquiv s t (u ⟨m, hm⟩)).1 := by
    intro m; induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm; have hlt_m := hlt ⟨m, by omega⟩; have hm_le := ih (by omega)
      change (blockSigmaEquiv s t (u ⟨m, by omega⟩)).1 <
        (blockSigmaEquiv s t (u ⟨m + 1, hm⟩)).1 at hlt_m; omega
  have hhi : ∀ d : ℕ, (hd : d < 8) →
      (blockSigmaEquiv s t (u ⟨7 - d, by omega⟩)).1 ≤ 7 - d := by
    intro d; induction d with
    | zero =>
      intro _
      have h7 : (blockSigmaEquiv s t (u 7)).1 < 8 :=
        Nat.lt_of_lt_of_eq (blockSigmaEquiv s t (u 7)).isLt hlen
      have hu7 : (⟨7 - 0, by omega⟩ : Fin 8) = 7 := rfl
      rw [hu7]; omega
    | succ d ih =>
      intro hd; have hlt_d := hlt ⟨7 - (d + 1), by omega⟩; have hd_le := ih (by omega)
      have heq0 : (⟨7 - (d + 1), by omega⟩ : Fin 7).castSucc = ⟨7 - (d + 1), by omega⟩ := rfl
      have heq1 : (⟨7 - (d + 1), by omega⟩ : Fin 7).succ = ⟨7 - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq0, heq1] at hlt_d; omega
  have hval : ∀ j : Fin 8, (blockSigmaEquiv s t (u j)).1 = j.1 := fun j ↦ by
    have h1 := hlo j.1 j.isLt; have h2 := hhi (7 - j.1) (by omega)
    rw [(Fin.ext rfl : (⟨j.1, j.isLt⟩ : Fin 8) = j)] at h1
    rw [(Fin.ext (by dsimp; omega) : (⟨7 - (7 - j.1), by omega⟩ : Fin 8) = j)] at h2; omega
  apply List.ext_getElem (by simp)
  intro idx hi1 hi2; rw [List.getElem_ofFn]; have hidx : idx < 8 := by simpa using hi2
  rw [(Fin.ext (hval ⟨idx, hidx⟩).symm :
      (⟨idx, hi1⟩ : Fin (blockBinaryString s t).length) = blockSigmaEquiv s t (u ⟨idx, hidx⟩)),
    hf (u ⟨idx, hidx⟩).1 (u ⟨idx, hidx⟩).2]
  rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
      idx = 5 ∨ idx = 6 ∨ idx = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Concrete verification of the multiplicities `n_{-1} = 1`, `n_{+1} = 4` and the five explicit
eigenvectors for the threshold graph with creation sequence `01100111` (`s = ![1, 2]`,
`t = ![2, 3]`). -/
theorem example_3_2_multiplicities_and_eigenvectors :
    let s : Fin 2 → ℕ := ![1, 2]
    let t : Fin 2 → ℕ := ![2, 3]
    let b := blockBinaryString s t
    let G := creationThresholdGraph b
    let S := G.seidelMatrix ℝ
    let Q := seidelQuotientMatrix s t
    let P := seidelLiftMatrix s t
    let xQ : Fin (2 * 2) → ℝ := ![2, -1, 0, 0]
    let y₁₀ := seidelNegOneEigvec s t 1 0
    let z₀₀ := seidelPosOneEigvec s t 0 0
    let z₁₀ := seidelPosOneEigvec s t 1 0
    let z₁₁ := seidelPosOneEigvec s t 1 1
    b = [false, true, true, false, false, true, true, true] ∧
      seidelEigenvalueMultiplicity G (-1) = 1 ∧ seidelEigenvalueMultiplicity G 1 = 4 ∧
      (S *ᵥ y₁₀ = (-1 : ℝ) • y₁₀ ∧ y₁₀ ≠ 0 ∧
        List.ofFn y₁₀ = [0, 0, 0, 1, -1, 0, 0, 0]) ∧
      (S *ᵥ z₀₀ = (1 : ℝ) • z₀₀ ∧ z₀₀ ≠ 0 ∧
        List.ofFn z₀₀ = [0, 1, -1, 0, 0, 0, 0, 0]) ∧
      (S *ᵥ z₁₀ = (1 : ℝ) • z₁₀ ∧ z₁₀ ≠ 0 ∧
        List.ofFn z₁₀ = [0, 0, 0, 0, 0, 1, -1, 0]) ∧
      (S *ᵥ z₁₁ = (1 : ℝ) • z₁₁ ∧ z₁₁ ≠ 0 ∧
        List.ofFn z₁₁ = [0, 0, 0, 0, 0, 1, 1, -2]) ∧
      (Q *ᵥ xQ = (1 : ℝ) • xQ ∧ S *ᵥ (P *ᵥ xQ) = (1 : ℝ) • (P *ᵥ xQ) ∧ P *ᵥ xQ ≠ 0 ∧
        List.ofFn (P *ᵥ xQ) = [2, -1, -1, 0, 0, 0, 0, 0]) := by
  intro s t b G S Q P xQ y₁₀ z₀₀ z₁₀ z₁₁
  have hs : ∀ i : Fin 2, 1 ≤ s i := fun i ↦ by fin_cases i <;> decide
  have ht : ∀ i : Fin 2, 1 ≤ t i := fun i ↦ by fin_cases i <;> decide
  have hxQ_eq : xQ = seidelQuotientPosOneEigvec (by omega : 1 ≤ 2) t := by
    ext m; fin_cases m <;> simp [xQ, t]
  have hQxQ : Q *ᵥ xQ = (1 : ℝ) • xQ :=
    hxQ_eq ▸ seidelQuotientMatrix_mulVec_posOneEigvec (by omega : 1 ≤ 2) hs ht (by decide)
  have hlift := seidelQuotientMatrix_eigenvector_lifts hs ht hQxQ
    (hxQ_eq ▸ seidelQuotientPosOneEigvec_ne_zero (by omega : 1 ≤ 2) t)
  have hpos_list : ∀ (i : Fin 2) (j : ℕ) (m₀ : Fin 4) (hm₀ : m₀ = ⟨2 * i.1 + 1, by omega⟩)
      (L : List ℝ),
      (let g : Fin 4 → ℕ → ℝ := fun m a ↦
        if m = m₀ then
          if a < j + 1 then 1 else if a = j + 1 then -((j + 1 : ℕ) : ℝ) else 0
        else 0
      [g 0 0, g 1 0, g 1 1, g 2 0, g 2 1, g 3 0, g 3 1, g 3 2] = L) →
      List.ofFn (seidelPosOneEigvec s t i j) = L := fun i j m₀ hm₀ L hL ↦ by
    subst hm₀
    refine (list_ofFn_01100111_eq (seidelPosOneEigvec s t i j)
      (fun m a ↦ if m = ⟨2 * i.1 + 1, by omega⟩ then
        if a < j + 1 then 1 else if a = j + 1 then -((j + 1 : ℕ) : ℝ) else 0 else 0)
      fun m a ↦ ?_).trans hL
    rw [seidelPosOneEigvec_apply_blockSigmaEquiv, seidelBlockOrthVec_apply]
  have hy_list : List.ofFn y₁₀ = [0, 0, 0, 1, -1, 0, 0, 0] := by
    refine (list_ofFn_01100111_eq y₁₀
      (fun m a ↦ if m = 2 then if a < 1 then 1 else if a = 1 then -1 else 0 else 0)
      fun m a ↦ ?_).trans (by norm_num)
    dsimp only [y₁₀]; rw [seidelNegOneEigvec_apply_blockSigmaEquiv, seidelBlockOrthVec_apply]
    norm_num
  refine ⟨by decide, (theorem_3_5_neg_one_multiplicity (by omega : 1 ≤ 2) hs ht).trans (by decide),
    (theorem_3_6_pos_one_multiplicity (by omega : 1 ≤ 2) hs ht).trans (by decide),
    ⟨seidelMatrix_mulVec_seidelNegOneEigvec (by decide), seidelNegOneEigvec_ne_zero (by decide),
      hy_list⟩,
    ⟨seidelMatrix_mulVec_seidelPosOneEigvec (by decide), seidelPosOneEigvec_ne_zero (by decide),
      hpos_list 0 0 1 rfl _ (by norm_num)⟩,
    ⟨seidelMatrix_mulVec_seidelPosOneEigvec (by decide), seidelPosOneEigvec_ne_zero (by decide),
      hpos_list 1 0 3 rfl _ (by norm_num)⟩,
    ⟨seidelMatrix_mulVec_seidelPosOneEigvec (by decide), seidelPosOneEigvec_ne_zero (by decide),
      hpos_list 1 1 3 rfl _ (by norm_num)⟩,
    ⟨hQxQ, hlift.2, hlift.1,
      (list_ofFn_01100111_eq (P *ᵥ xQ) (fun m _ ↦ xQ m) fun m a ↦
        seidelLiftMatrix_mulVec_blockSigmaEquiv s t xQ ⟨m, a⟩).trans (by norm_num [xQ])⟩⟩

end ConcreteExample

end Papers.arxiv_2101_03364
