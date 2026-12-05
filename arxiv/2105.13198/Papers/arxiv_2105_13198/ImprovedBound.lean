module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljubisa Stankovic, "On the Sparsity Bound
   for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem",
   arXiv:2105.13198 (v1), https://arxiv.org/abs/2105.13198. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13198.UniquenessAndGershgorin

/-!
# Improved Gershgorin Sparsity Bound and Bound Comparisons

Formalization of the first half of Section 6 (*Improved Bound*, Eqs. `\eqref{CohmiBBB}`–
`\eqref{Un3}`) of Stankovic (2021), *On the Sparsity Bound for the Existence of a Unique Solution
in Compressive Sensing by the Gershgorin Theorem* (`arXiv:2105.13198v1`):

1. **Top-`p` coherence average properties**: nonnegativity, boundedness by `colCoherence` and `1`,
   row-wise top-`p` domination
   (`sum_take_sortedRowOffDiagCoherence_le_mul_rowTopAvgCoherence`), and subset-sum domination via
   `rowTopAvgCoherence` (`\beta_{\mathbf{A}}(p)`).
2. **Improved Gershgorin uniqueness criterion**: strict row diagonal dominance and invertibility
   of submatrix Gramians `(submatrixCols A S)ᴴ * submatrixCols A S` for `S.card ≤ 2 * K` under
   `((2 * K - 1 : ℕ) : ℝ) * rowTopAvgCoherence A (2 * K - 1) < 1` (Eqs. `\eqref{CohmiBBB}`–
   `\eqref{CohmiBSS}`), uniqueness of `K`-sparse solutions
   (`eq_of_isSparse_of_improved_coherence_lt_one`), and the implicit fractional bound
   `K < (1 + 1 / \beta_{\mathbf{A}}(2K - 1)) / 2` (Eq. `\eqref{Un2}`).
3. **Comparison of sparsity bounds**: `\gamma_{\mathbf{A}}(p) ≤ \beta_{\mathbf{A}}(p)`,
   `\beta_{\mathbf{A}}(p) ≤ \alpha_{\mathbf{A}}(p) ≤ \mu`, and the resulting fractional hierarchy
   `\eqref{Un1}` ≤ `\eqref{Un3}` ≤ `\eqref{Un2}` (`Coherence_gersh_T.tex`, lines 230–236).

## Main declarations

- `rowTopAvgCoherence_nonneg`, `sum_take_sortedRowOffDiagCoherence_le_mul_rowTopAvgCoherence`,
  `sum_erase_normPairCoherence_le_mul_rowTopAvgCoherence`.
- `isStrictlyRowDiagDominant_submatrixCols_gram_of_mem_sum_lt_one`,
  `isUnit_submatrixCols_gram_of_mem_sum_lt_one`,
  `isStrictlyRowDiagDominant_submatrixCols_gram_of_improved_coherence_lt_one`,
  `isUnit_submatrixCols_gram_of_improved_coherence_lt_one`,
  `eq_of_isSparse_of_improved_coherence_lt_one`, `improved_coherence_lt_one_iff`,
  `eq_of_isSparse_of_lt_improved_bound`, `existsUnique_isSparse_of_lt_improved_bound`,
  `two_mul_lt_spark_of_improved_coherence_lt_one`.
- `rowTopAvgCoherence_le_colCoherence`, `rowTopAvgCoherence_le_globalTopAvgCoherence`,
  `globalTopAvgCoherence_le_colCoherence`, `secondRowTopAvgCoherence_le_rowTopAvgCoherence`,
  `classical_bound_le_global_bound`, `global_bound_le_improved_bound`, `sparsity_bound_hierarchy`,
  `eq_of_isSparse_of_lt_classical_bound_via_improved`.

## Source correspondence

- `Coherence_gersh_T.tex` (`arXiv:2105.13198v1`), Section 6
  (`Improved Bound`, lines 212–236), Eqs. `\eqref{CohmiBBB}`–`\eqref{Un3}`.

## Formalization Notes

None in Section 6. All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_13198

open scoped InnerProductSpace Matrix

/-! ### Section 1: Properties of `\beta_{\mathbf{A}}(p)`, `\alpha_{\mathbf{A}}(p)`, and
`\gamma_{\mathbf{A}}(p)` -/

section CoherenceAverageProperties

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma sum_take_le_mul_of_forall_le {C : ℝ} (hC : 0 ≤ C) :
    ∀ (l : List ℝ), (∀ x ∈ l, x ≤ C) → ∀ p : ℕ, (l.take p).sum ≤ (p : ℝ) * C
  | [], _, p => by
    simp only [List.take_nil, List.sum_nil]
    positivity
  | x :: xs, hx, p => by
    cases p with
    | zero => simp
    | succ q =>
      simp only [List.take_succ_cons, List.sum_cons, Nat.cast_succ]
      have hxC : x ≤ C := hx x (by simp)
      have hxs : (xs.take q).sum ≤ (q : ℝ) * C :=
        sum_take_le_mul_of_forall_le hC xs (fun y hy ↦ hx y (List.mem_cons_of_mem x hy)) q
      linarith

private lemma sortedRowOffDiagCoherence_le_colCoherence [DecidableEq n] (A : Matrix m n 𝕜)
    (i : n) : ∀ x ∈ sortedRowOffDiagCoherence A i, x ≤ colCoherence A := by
  intro x hx
  have hmem : x ∈ (sortedRowOffDiagCoherence A i : Multiset ℝ) := hx
  rw [sortedRowOffDiagCoherence_perm, Multiset.mem_map] at hmem
  obtain ⟨j, hj, rfl⟩ := hmem
  exact normPairCoherence_le_colCoherence A (Finset.mem_erase.mp hj).1.symm

private lemma sortedGlobalOffDiagCoherence_le_colCoherence (A : Matrix m n 𝕜) :
    ∀ x ∈ sortedGlobalOffDiagCoherence A, x ≤ colCoherence A := by
  intro x hx
  have hmem : x ∈ (sortedGlobalOffDiagCoherence A : Multiset ℝ) := hx
  rw [sortedGlobalOffDiagCoherence_perm, Multiset.mem_map] at hmem
  obtain ⟨q, hq, rfl⟩ := hmem
  exact normPairCoherence_le_colCoherence A (Finset.mem_offDiag.mp hq).2.2

private lemma rowTopAvgCoherence_set_le_colCoherence [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    ∀ c ∈ insert (0 : ℝ) {c : ℝ | ∃ i : n,
      c = ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ)}, c ≤ colCoherence A := by
  rintro c (rfl | ⟨i, rfl⟩)
  · exact colCoherence_nonneg A
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [colCoherence_nonneg A]
    · have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      rw [div_le_iff₀ hpR, mul_comm]
      exact sum_take_le_mul_of_forall_le (colCoherence_nonneg A) _
        (sortedRowOffDiagCoherence_le_colCoherence A i) p

private lemma bddAbove_rowTopAvgCoherence_set [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    BddAbove (insert (0 : ℝ) {c : ℝ | ∃ i : n,
      c = ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ)}) :=
  ⟨colCoherence A, rowTopAvgCoherence_set_le_colCoherence A p⟩

/-- The row-wise top-`p` off-diagonal coherence average `\beta_{\mathbf{A}}(p)` is nonnegative. -/
theorem rowTopAvgCoherence_nonneg [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    0 ≤ rowTopAvgCoherence A p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [rowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ (hp.ne' h).elim]
    exact le_csSup (bddAbove_rowTopAvgCoherence_set A p) (Set.mem_insert 0 _)

/-- The row-wise top-`p` off-diagonal coherence average is bounded above by `colCoherence A`. -/
theorem rowTopAvgCoherence_le_colCoherence [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    rowTopAvgCoherence A p ≤ colCoherence A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [colCoherence_nonneg A]
  · rw [rowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ (hp.ne' h).elim]
    exact csSup_le (Set.insert_nonempty 0 _) (rowTopAvgCoherence_set_le_colCoherence A p)

/-- The row-wise top-`p` off-diagonal coherence average is at most `1`. -/
theorem rowTopAvgCoherence_le_one [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    rowTopAvgCoherence A p ≤ 1 :=
  (rowTopAvgCoherence_le_colCoherence A p).trans (colCoherence_le_one A)

/-- For every row `i : n` and `p : ℕ`, the sum of the `p` largest off-diagonal normalized
inner-product magnitudes in row `i` is bounded by `p * rowTopAvgCoherence A p`. -/
theorem sum_take_sortedRowOffDiagCoherence_le_mul_rowTopAvgCoherence [DecidableEq n]
    (A : Matrix m n 𝕜) (i : n) (p : ℕ) :
    ((sortedRowOffDiagCoherence A i).take p).sum ≤ (p : ℝ) * rowTopAvgCoherence A p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    rw [mul_comm, ← div_le_iff₀ hpR, rowTopAvgCoherence_def,
      ite_eq_right_iff.mpr fun h ↦ (hp.ne' h).elim]
    exact le_csSup (bddAbove_rowTopAvgCoherence_set A p) (Set.mem_insert_of_mem 0 ⟨i, rfl⟩)

/-- Subset-sum domination via `\beta_{\mathbf{A}}(p)`: for any `S : Finset n` with
`S.card ≤ p + 1` and `i ∈ S`, the off-diagonal coherence sum across `S.erase i` is bounded by
`p * rowTopAvgCoherence A p`. -/
theorem sum_erase_normPairCoherence_le_mul_rowTopAvgCoherence [DecidableEq n] (A : Matrix m n 𝕜)
    {S : Finset n} {i : n} {p : ℕ} (hi : i ∈ S) (hS : S.card ≤ p + 1) :
    ∑ j ∈ S.erase i, normPairCoherence A i j ≤ (p : ℝ) * rowTopAvgCoherence A p := by
  have hsub : S.erase i ⊆ Finset.univ.erase i :=
    Finset.erase_subset_erase i (Finset.subset_univ S)
  have hcard : (S.erase i).card ≤ p := by
    have hcard_erase := Finset.card_erase_of_mem hi
    omega
  exact (sum_le_sum_take_sortedRowOffDiagCoherence A i hsub hcard).trans
    (sum_take_sortedRowOffDiagCoherence_le_mul_rowTopAvgCoherence A i p)

/-- The global top-`p` off-diagonal coherence average `\alpha_{\mathbf{A}}(p)` is nonnegative. -/
theorem globalTopAvgCoherence_nonneg (A : Matrix m n 𝕜) (p : ℕ) :
    0 ≤ globalTopAvgCoherence A p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [globalTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ (hp.ne' h).elim]
    refine div_nonneg (List.sum_nonneg fun x hx ↦ ?_) (Nat.cast_nonneg p)
    exact sortedGlobalOffDiagCoherence_nonneg A x (List.mem_of_mem_take hx)

/-- The global top-`p` off-diagonal coherence average is bounded above by `colCoherence A`. -/
theorem globalTopAvgCoherence_le_colCoherence (A : Matrix m n 𝕜) (p : ℕ) :
    globalTopAvgCoherence A p ≤ colCoherence A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [colCoherence_nonneg A]
  · have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    rw [globalTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ (hp.ne' h).elim,
      div_le_iff₀ hpR, mul_comm]
    exact sum_take_le_mul_of_forall_le (colCoherence_nonneg A) _
      (sortedGlobalOffDiagCoherence_le_colCoherence A) p

/-- The global top-`p` off-diagonal coherence average is at most `1`. -/
theorem globalTopAvgCoherence_le_one (A : Matrix m n 𝕜) (p : ℕ) :
    globalTopAvgCoherence A p ≤ 1 :=
  (globalTopAvgCoherence_le_colCoherence A p).trans (colCoherence_le_one A)

private lemma secondRowTopAvgCoherence_set_le_rowTopAvgCoherence [DecidableEq n]
    (A : Matrix m n 𝕜) (p : ℕ) :
    ∀ c ∈ insert (0 : ℝ) {c : ℝ | ∃ i₁ i₂ : n, i₁ ≠ i₂ ∧
      c = min (((sortedRowOffDiagCoherence A i₁).take p).sum / (p : ℝ))
              (((sortedRowOffDiagCoherence A i₂).take p).sum / (p : ℝ))},
      c ≤ rowTopAvgCoherence A p := by
  rintro c (rfl | ⟨i₁, i₂, -, rfl⟩)
  · exact rowTopAvgCoherence_nonneg A p
  · refine (min_le_left _ _).trans ?_
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      rw [div_le_iff₀ hpR, mul_comm]
      exact sum_take_sortedRowOffDiagCoherence_le_mul_rowTopAvgCoherence A i₁ p

/-- Boundedness above of the defining set of `secondRowTopAvgCoherence A p`. -/
theorem bddAbove_secondRowTopAvgCoherence_set [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    BddAbove (insert (0 : ℝ) {c : ℝ | ∃ i₁ i₂ : n, i₁ ≠ i₂ ∧
      c = min (((sortedRowOffDiagCoherence A i₁).take p).sum / (p : ℝ))
              (((sortedRowOffDiagCoherence A i₂).take p).sum / (p : ℝ))}) :=
  ⟨rowTopAvgCoherence A p, secondRowTopAvgCoherence_set_le_rowTopAvgCoherence A p⟩

/-- The second-row top-`p` off-diagonal coherence average `\gamma_{\mathbf{A}}(p)` is
nonnegative. -/
theorem secondRowTopAvgCoherence_nonneg [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    0 ≤ secondRowTopAvgCoherence A p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [secondRowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ (hp.ne' h).elim]
    exact le_csSup (bddAbove_secondRowTopAvgCoherence_set A p) (Set.mem_insert 0 _)

/-- The second-row top-`p` off-diagonal coherence average is bounded above by
`rowTopAvgCoherence A p`. -/
theorem secondRowTopAvgCoherence_le_rowTopAvgCoherence [DecidableEq n] (A : Matrix m n 𝕜)
    (p : ℕ) : secondRowTopAvgCoherence A p ≤ rowTopAvgCoherence A p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [secondRowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ (hp.ne' h).elim]
    exact csSup_le (Set.insert_nonempty 0 _)
      (secondRowTopAvgCoherence_set_le_rowTopAvgCoherence A p)

/-- The second-row top-`p` off-diagonal coherence average is bounded above by `colCoherence A`. -/
theorem secondRowTopAvgCoherence_le_colCoherence [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    secondRowTopAvgCoherence A p ≤ colCoherence A :=
  (secondRowTopAvgCoherence_le_rowTopAvgCoherence A p).trans
    (rowTopAvgCoherence_le_colCoherence A p)

end CoherenceAverageProperties

/-! ### Section 2: Improved Gershgorin sparsity bound (Eqs. `\eqref{CohmiBBB}`–`\eqref{Un2}`) -/

section ImprovedGershgorinBound

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]

private lemma offDiagRowSum_submatrixCols_gram [DecidableEq n] {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) (S : Finset n) (i : S) :
    ((submatrixCols A S)ᴴ * submatrixCols A S).offDiagRowSum i =
      ∑ j ∈ S.erase i.1, normPairCoherence A i.1 j := by
  rw [Matrix.offDiagRowSum_def]
  have hnorm (j : S) :
      ‖((submatrixCols A S)ᴴ * submatrixCols A S) i j‖ = normPairCoherence A i.1 j.1 := by
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, frameCol_submatrixCols,
      frameCol_submatrixCols, ← normPairCoherence_eq_norm_inner_of_isEnergyNormalized hA]
  simp_rw [hnorm]
  refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro j hj
    exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hj).1, j.2⟩
  · intro j₁ _ j₂ _ h
    exact Subtype.ext h
  · intro k hk
    obtain ⟨hne, hkS⟩ := Finset.mem_erase.mp hk
    refine ⟨⟨k, hkS⟩, Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h),
      Finset.mem_univ _⟩, rfl⟩

/-- Subset-sum Gershgorin condition (Eq. `\eqref{CohmiBBB}`): if every row `i ∈ S` of the
normalized submatrix Gramian has off-diagonal coherence sum `< 1`, then
`(submatrixCols A S)ᴴ * submatrixCols A S` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_submatrixCols_gram_of_mem_sum_lt_one [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {S : Finset n}
    (hsum : ∀ i ∈ S, ∑ j ∈ S.erase i, normPairCoherence A i j < 1) :
    ((submatrixCols A S)ᴴ * submatrixCols A S).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  rw [offDiagRowSum_submatrixCols_gram hA S i,
    conjTranspose_mul_self_diag_of_isEnergyNormalized (isEnergyNormalized_submatrixCols hA S) i,
    norm_one]
  exact hsum i.1 i.2

/-- Invertibility of the submatrix Gramian under the subset-sum Gershgorin condition
(Eq. `\eqref{CohmiBBB}`). -/
theorem isUnit_submatrixCols_gram_of_mem_sum_lt_one [DecidableEq n] {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) {S : Finset n}
    (hsum : ∀ i ∈ S, ∑ j ∈ S.erase i, normPairCoherence A i j < 1) :
    IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S) :=
  (isStrictlyRowDiagDominant_submatrixCols_gram_of_mem_sum_lt_one hA hsum).isUnit

omit [RCLike 𝕜] [Fintype m] in
private lemma natCast_two_mul_sub_one {K : ℕ} (hK : 1 ≤ K) :
    ((2 * K - 1 : ℕ) : ℝ) = 2 * (K : ℝ) - 1 := by
  have hle : 1 ≤ 2 * K := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

section WithFintype

variable [Fintype n]

/-- Strict row diagonal dominance of `(submatrixCols A S)ᴴ * submatrixCols A S` for every
`S` with `S.card ≤ 2 * K` under the improved coherence condition (Eqs. `\eqref{CohmiBS}`–
`\eqref{CohmiBSS}`). -/
theorem isStrictlyRowDiagDominant_submatrixCols_gram_of_improved_coherence_lt_one [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {K : ℕ} (hK : 1 ≤ K)
    (hcoh : ((2 * K - 1 : ℕ) : ℝ) * rowTopAvgCoherence A (2 * K - 1) < 1)
    {S : Finset n} (hS : S.card ≤ 2 * K) :
    ((submatrixCols A S)ᴴ * submatrixCols A S).IsStrictlyRowDiagDominant := by
  refine isStrictlyRowDiagDominant_submatrixCols_gram_of_mem_sum_lt_one hA fun i hi ↦ ?_
  have hS' : S.card ≤ (2 * K - 1) + 1 := by omega
  exact (sum_erase_normPairCoherence_le_mul_rowTopAvgCoherence A hi hS').trans_lt hcoh

/-- Invertibility of `(submatrixCols A S)ᴴ * submatrixCols A S` for every `S` with
`S.card ≤ 2 * K` under `((2 * K - 1 : ℕ) : ℝ) * rowTopAvgCoherence A (2 * K - 1) < 1`
(Eqs. `\eqref{CohmiBBB}`–`\eqref{CohmiBSS}`). -/
theorem isUnit_submatrixCols_gram_of_improved_coherence_lt_one [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {K : ℕ} (hK : 1 ≤ K)
    (hcoh : ((2 * K - 1 : ℕ) : ℝ) * rowTopAvgCoherence A (2 * K - 1) < 1)
    {S : Finset n} (hS : S.card ≤ 2 * K) :
    IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S) :=
  (isStrictlyRowDiagDominant_submatrixCols_gram_of_improved_coherence_lt_one
    hA hK hcoh hS).isUnit

/-- Real-cast version of strict row diagonal dominance for
`(submatrixCols A S)ᴴ * submatrixCols A S` under
`(2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1`. -/
theorem isStrictlyRowDiagDominant_submatrixCols_gram_of_improved_coherence_lt_one'
    [DecidableEq n] {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {K : ℕ} (hK : 1 ≤ K)
    (hcoh : (2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1)
    {S : Finset n} (hS : S.card ≤ 2 * K) :
    ((submatrixCols A S)ᴴ * submatrixCols A S).IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_submatrixCols_gram_of_improved_coherence_lt_one hA hK
    (by rwa [natCast_two_mul_sub_one hK]) hS

/-- Real-cast version of submatrix Gramian invertibility under
`(2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1`. -/
theorem isUnit_submatrixCols_gram_of_improved_coherence_lt_one' [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {K : ℕ} (hK : 1 ≤ K)
    (hcoh : (2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1)
    {S : Finset n} (hS : S.card ≤ 2 * K) :
    IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S) :=
  (isStrictlyRowDiagDominant_submatrixCols_gram_of_improved_coherence_lt_one'
    hA hK hcoh hS).isUnit

/-- Spark lower bound `(2 * K : ℕ∞) < A.spark` under the improved coherence condition
`(2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1`. -/
theorem two_mul_lt_spark_of_improved_coherence_lt_one [DecidableEq n] {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) {K : ℕ} (hK : 1 ≤ K)
    (hcoh : (2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1) :
    (2 * K : ℕ∞) < A.spark :=
  (two_mul_lt_spark_iff_forall_submatrixCols_gram_isUnit A K).mpr
    fun _ hS ↦ isUnit_submatrixCols_gram_of_improved_coherence_lt_one' hA hK hcoh hS

/-- **Main improved Gershgorin uniqueness theorem** (Eq. `\eqref{CohmiBSS}`): if `A` is
energy-normalized, `1 ≤ K`, and `(2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1`, then
any two `K`-sparse signals producing the same measurements `A.mulVec x₁ = A.mulVec x₂` are
equal. -/
theorem eq_of_isSparse_of_improved_coherence_lt_one [DecidableEq n] {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) {K : ℕ} (hK : 1 ≤ K)
    (hcoh : (2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1)
    {x₁ x₂ : n → 𝕜} (hx₁ : IsSparse x₁ K) (hx₂ : IsSparse x₂ K)
    (hAx : A.mulVec x₁ = A.mulVec x₂) : x₁ = x₂ :=
  eq_of_isSparse_of_forall_submatrixCols_gram_isUnit
    (fun _ hS ↦ isUnit_submatrixCols_gram_of_improved_coherence_lt_one' hA hK hcoh hS)
    hx₁ hx₂ hAx

/-- Equivalence between the implicit fractional bound
`K < (1 + 1 / \beta_{\mathbf{A}}(2K - 1)) / 2` (Eq. `\eqref{Un2}`) and
`(2 * K - 1) * \beta_{\mathbf{A}}(2K - 1) < 1` when `0 < \beta_{\mathbf{A}}(2K - 1)`. -/
theorem improved_coherence_lt_one_iff [DecidableEq n] (A : Matrix m n 𝕜) (K : ℕ)
    (hβ : 0 < rowTopAvgCoherence A (2 * K - 1)) :
    (K : ℝ) < (1 + 1 / rowTopAvgCoherence A (2 * K - 1)) / 2 ↔
      (2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (K : ℝ) 2,
    ← sub_lt_iff_lt_add', lt_div_iff₀ hβ]

private lemma one_le_of_rowTopAvgCoherence_pos [DecidableEq n] {A : Matrix m n 𝕜} {K : ℕ}
    (hβ : 0 < rowTopAvgCoherence A (2 * K - 1)) : 1 ≤ K := by
  by_contra hK
  have hK0 : K = 0 := by omega
  subst hK0
  simp at hβ

/-- Uniqueness of `K`-sparse signals under the implicit fractional improved bound
`K < (1 + 1 / \beta_{\mathbf{A}}(2K - 1)) / 2` (Eq. `\eqref{Un2}`). -/
theorem eq_of_isSparse_of_lt_improved_bound [DecidableEq n] {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) {K : ℕ} (hβ : 0 < rowTopAvgCoherence A (2 * K - 1))
    (hK : (K : ℝ) < (1 + 1 / rowTopAvgCoherence A (2 * K - 1)) / 2)
    {x₁ x₂ : n → 𝕜} (hx₁ : IsSparse x₁ K) (hx₂ : IsSparse x₂ K)
    (hAx : A.mulVec x₁ = A.mulVec x₂) : x₁ = x₂ :=
  eq_of_isSparse_of_improved_coherence_lt_one hA (one_le_of_rowTopAvgCoherence_pos hβ)
    ((improved_coherence_lt_one_iff A K hβ).mp hK) hx₁ hx₂ hAx

/-- Existence and uniqueness of a `K`-sparse solution to `A.mulVec x = y` under Eq. `\eqref{Un2}`
whenever at least one `K`-sparse solution exists. -/
theorem existsUnique_isSparse_of_lt_improved_bound [DecidableEq n] {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) {K : ℕ} (hβ : 0 < rowTopAvgCoherence A (2 * K - 1))
    (hK : (K : ℝ) < (1 + 1 / rowTopAvgCoherence A (2 * K - 1)) / 2)
    {y : m → 𝕜} (hex : ∃ x₀ : n → 𝕜, IsSparse x₀ K ∧ A.mulVec x₀ = y) :
    ∃! x : n → 𝕜, IsSparse x K ∧ A.mulVec x = y := by
  obtain ⟨x₀, hx₀, hy⟩ := hex
  refine ⟨x₀, ⟨hx₀, hy⟩, fun x ⟨hx, hAx⟩ ↦ ?_⟩
  exact eq_of_isSparse_of_lt_improved_bound hA hβ hK hx hx₀ (hAx.trans hy.symm)

/-- Existence and uniqueness of a `K`-sparse solution to `A.mulVec x = y` under
`(2 * K - 1) * \beta_{\mathbf{A}}(2K - 1) < 1` (covering `\beta_{\mathbf{A}}(2K - 1) = 0`). -/
theorem existsUnique_isSparse_of_improved_coherence_lt_one [DecidableEq n] {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) {K : ℕ} (hK : 1 ≤ K)
    (hcoh : (2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1)
    {y : m → 𝕜} (hex : ∃ x₀ : n → 𝕜, IsSparse x₀ K ∧ A.mulVec x₀ = y) :
    ∃! x : n → 𝕜, IsSparse x K ∧ A.mulVec x = y := by
  obtain ⟨x₀, hx₀, hy⟩ := hex
  refine ⟨x₀, ⟨hx₀, hy⟩, fun x ⟨hx, hAx⟩ ↦ ?_⟩
  exact eq_of_isSparse_of_improved_coherence_lt_one hA hK hcoh hx hx₀ (hAx.trans hy.symm)

end WithFintype

end ImprovedGershgorinBound

/-! ### Section 3: Bound comparisons (Section 6, Eqs. `\eqref{Un3}`–`\eqref{Un4}`) -/

section BoundComparisons

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma sortedRowOffDiagCoherence_le_sortedGlobalOffDiagCoherence [DecidableEq n]
    (A : Matrix m n 𝕜) (i : n) :
    (sortedRowOffDiagCoherence A i : Multiset ℝ) ≤
      (sortedGlobalOffDiagCoherence A : Multiset ℝ) := by
  rw [sortedRowOffDiagCoherence_perm, sortedGlobalOffDiagCoherence_perm]
  let f : n ↪ n × n := ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have heq : (Finset.univ.erase i).val.map (fun j ↦ normPairCoherence A i j) =
      ((Finset.univ.erase i).map f).val.map (fun q : n × n ↦ normPairCoherence A q.1 q.2) := by
    rw [Finset.map_val, Multiset.map_map]
    rfl
  have hsub : (Finset.univ.erase i).map f ⊆ Finset.univ.offDiag := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    exact Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ i, Finset.mem_univ j, (Finset.mem_erase.mp hj).1.symm⟩
  rw [heq]
  exact Multiset.map_le_map (Finset.val_le_iff.mpr hsub)

/-- For every `p : ℕ`, the row-wise top-`p` coherence average `\beta_{\mathbf{A}}(p)` is
bounded above by the global top-`p` coherence average `\alpha_{\mathbf{A}}(p)`. -/
theorem rowTopAvgCoherence_le_globalTopAvgCoherence [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ) :
    rowTopAvgCoherence A p ≤ globalTopAvgCoherence A p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [rowTopAvgCoherence_def, globalTopAvgCoherence_def,
      ite_eq_right_iff.mpr fun h ↦ (hp.ne' h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hp.ne' h).elim]
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro c (rfl | ⟨i, rfl⟩)
    · simpa [globalTopAvgCoherence_def, hp.ne'] using globalTopAvgCoherence_nonneg A p
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
      let M : Multiset ℝ := ((sortedRowOffDiagCoherence A i).take p : Multiset ℝ)
      have hM1 : M ≤ (sortedRowOffDiagCoherence A i : Multiset ℝ) :=
        Multiset.coe_le.mpr ⟨_, List.Perm.refl _, List.take_sublist p _⟩
      have hM : M ≤ (sortedGlobalOffDiagCoherence A : Multiset ℝ) :=
        hM1.trans (sortedRowOffDiagCoherence_le_sortedGlobalOffDiagCoherence A i)
      have hcard : Multiset.card M ≤ p := by
        simp [M]
      simpa [M] using multiset_sum_le_take_sum_of_le (sortedGlobalOffDiagCoherence_pairwise A)
        (sortedGlobalOffDiagCoherence_nonneg A) hM hcard

/-- Positivity of `rowTopAvgCoherence A p` implies positivity of `globalTopAvgCoherence A p`. -/
theorem globalTopAvgCoherence_pos_of_rowTopAvgCoherence_pos [DecidableEq n] {A : Matrix m n 𝕜}
    {p : ℕ} (hβ : 0 < rowTopAvgCoherence A p) : 0 < globalTopAvgCoherence A p :=
  hβ.trans_le (rowTopAvgCoherence_le_globalTopAvgCoherence A p)

/-- Positivity of `globalTopAvgCoherence A p` implies positivity of `colCoherence A`. -/
theorem colCoherence_pos_of_globalTopAvgCoherence_pos {A : Matrix m n 𝕜} {p : ℕ}
    (hα : 0 < globalTopAvgCoherence A p) : 0 < colCoherence A :=
  hα.trans_le (globalTopAvgCoherence_le_colCoherence A p)

/-- Positivity of `rowTopAvgCoherence A p` implies positivity of `colCoherence A`. -/
theorem colCoherence_pos_of_rowTopAvgCoherence_pos [DecidableEq n] {A : Matrix m n 𝕜} {p : ℕ}
    (hβ : 0 < rowTopAvgCoherence A p) : 0 < colCoherence A :=
  colCoherence_pos_of_globalTopAvgCoherence_pos
    (globalTopAvgCoherence_pos_of_rowTopAvgCoherence_pos hβ)

/-- Comparison between the classical coherence sparsity bound `(1 + 1 / \mu) / 2` and the
global top-`p` average sparsity bound `(1 + 1 / \alpha_{\mathbf{A}}(p)) / 2`. -/
theorem classical_bound_le_global_bound (A : Matrix m n 𝕜) (p : ℕ)
    (hα : 0 < globalTopAvgCoherence A p) :
    (1 + 1 / colCoherence A) / 2 ≤ (1 + 1 / globalTopAvgCoherence A p) / 2 := by
  gcongr
  exact globalTopAvgCoherence_le_colCoherence A p

/-- Comparison between the global top-`p` average sparsity bound and the improved row-wise
bound (Eq. `\eqref{Un3}`). -/
theorem global_bound_le_improved_bound [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ)
    (hβ : 0 < rowTopAvgCoherence A p) :
    (1 + 1 / globalTopAvgCoherence A p) / 2 ≤ (1 + 1 / rowTopAvgCoherence A p) / 2 := by
  gcongr
  exact rowTopAvgCoherence_le_globalTopAvgCoherence A p

/-- Direct comparison between the classical coherence bound and the improved row-wise bound
(Section 6, line 231). -/
theorem classical_bound_le_improved_bound [DecidableEq n] (A : Matrix m n 𝕜) (p : ℕ)
    (hβ : 0 < rowTopAvgCoherence A p) :
    (1 + 1 / colCoherence A) / 2 ≤ (1 + 1 / rowTopAvgCoherence A p) / 2 :=
  (classical_bound_le_global_bound A p
    (globalTopAvgCoherence_pos_of_rowTopAvgCoherence_pos hβ)).trans
    (global_bound_le_improved_bound A p hβ)

/-- Complete Section 6 sparsity bound hierarchy at `p = 2 * K - 1`
(Eqs. `\eqref{Un1}`, `\eqref{Un3}`, and `\eqref{Un2}`). -/
theorem sparsity_bound_hierarchy [DecidableEq n] (A : Matrix m n 𝕜) (K : ℕ)
    (hβ : 0 < rowTopAvgCoherence A (2 * K - 1)) :
    0 < globalTopAvgCoherence A (2 * K - 1) ∧
      0 < colCoherence A ∧
      (1 + 1 / colCoherence A) / 2 ≤ (1 + 1 / globalTopAvgCoherence A (2 * K - 1)) / 2 ∧
      (1 + 1 / globalTopAvgCoherence A (2 * K - 1)) / 2 ≤
        (1 + 1 / rowTopAvgCoherence A (2 * K - 1)) / 2 :=
  ⟨globalTopAvgCoherence_pos_of_rowTopAvgCoherence_pos hβ,
   colCoherence_pos_of_rowTopAvgCoherence_pos hβ,
   classical_bound_le_global_bound A (2 * K - 1)
     (globalTopAvgCoherence_pos_of_rowTopAvgCoherence_pos hβ),
   global_bound_le_improved_bound A (2 * K - 1) hβ⟩

/-- Any `K ≥ 1` satisfying the classical coherence sparsity bound `(1 + 1 / \mu) / 2` also
guarantees uniqueness of `K`-sparse solutions via the improved row-wise bound. -/
theorem eq_of_isSparse_of_lt_classical_bound_via_improved {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) {K : ℕ} (hK : 1 ≤ K) (hμ : 0 < colCoherence A)
    (hbound : (K : ℝ) < (1 + 1 / colCoherence A) / 2)
    {x₁ x₂ : n → 𝕜} (hx₁ : IsSparse x₁ K) (hx₂ : IsSparse x₂ K)
    (hAx : A.mulVec x₁ = A.mulVec x₂) : x₁ = x₂ := by
  classical
  have hmul_μ : (2 * (K : ℝ) - 1) * colCoherence A < 1 := by
    rwa [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (K : ℝ) 2,
      ← sub_lt_iff_lt_add', lt_div_iff₀ hμ] at hbound
  have h2K_nonneg : 0 ≤ 2 * (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
    linarith
  have hmul_β : (2 * (K : ℝ) - 1) * rowTopAvgCoherence A (2 * K - 1) < 1 :=
    (mul_le_mul_of_nonneg_left (rowTopAvgCoherence_le_colCoherence A (2 * K - 1))
      h2K_nonneg).trans_lt hmul_μ
  exact eq_of_isSparse_of_improved_coherence_lt_one hA hK hmul_β hx₁ hx₂ hAx

end BoundComparisons

end Papers.arxiv_2105_13198
