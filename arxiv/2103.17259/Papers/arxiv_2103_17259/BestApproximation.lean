module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Chen Ling, Jinejie Liu, Chen
   Ouyang, "An Orthogonal Equivalence Theorem for Third Order Tensors", arXiv:2103.17259,
   https://arxiv.org/abs/2103.17259. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17259.Examples
public import Papers.arxiv_2103_17259.SingularValues

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Best T-Rank One Approximation and T-Rank Non-Subadditivity

Formalization of the max-entry forms of Propositions 3.4 and 3.5 (Section 3), the counterexample
to the `max` proof step in Proposition 4.4 (Section 4), Section 5 ("The Best T-Rank One
Approximation to a Third Order Tensor"), Section 6 item 2 (non-subadditivity of T-rank), and a
joint non-degenerate `3 × 3 × 3` witness from `main.tex`
(`arXiv:2103.17259`), under standard Lean axioms.

## Main declarations

1. **Inverse-DFT identity, strict inequality remark, and Proposition 4.4 proof-step witness**:
   `apply_eq_inv_dftSlice_re`, `kilmerMartinMap_zero_zero_zero_lt_sup_slice`,
   `kilmerMartinMap_zero_zero_zero_lt_sup_slice_of_exists`, `largestSingularValue_lt_sup_slice`,
   `exists_largestSingularValue_lt_sup_dftSlice`, and
   `exists_sum_largestSingularValue_lt_sup_dftSlice_add`.
2. **Maximum-entry singular value bounds**: `max_abs_apply_le_largestSingularValue`,
   `largestSingularValue_eq_and_max_abs_apply_le`,
   `max_abs_apply_le_largestSingularValue_of_isFDiagonal`, and
   `max_abs_apply_le_largestSingularValue_of_isOrthogonallyEquivalent_fDiagonal`.
3. **Best T-rank one approximation**: `frobNormSq_sub_le_of_tRank_le_one`,
   `best_tRank_one_approx_error_sq`, `frobNorm_sub_truncTSVD_one_le`, `best_tRank_one_approx`, and
   `best_tRank_one_approx_of_tRank_eq_one`.
4. **Non-subadditivity of T-rank and non-degenerate witness**: `tRank_exampleB`, `tRank_exampleC`,
   `tRank_exampleD`, `tRank_exampleE`, `tRank_exampleTensor333`, `tRank_not_subadditive`,
   `exists_tRank_not_subadditive_four`, and `intended_domain_nonvacuous_witness`.

## Source correspondence

- `main.tex`:
  - Section 3, lines 304–315 (``, ``):
    `max_abs_apply_le_largestSingularValue_of_isOrthogonallyEquivalent_fDiagonal` and
    `max_abs_apply_le_largestSingularValue_of_isFDiagonal`.
  - Section 4, lines 357–396 (``): `exists_largestSingularValue_lt_sup_dftSlice` and
    `exists_sum_largestSingularValue_lt_sup_dftSlice_add` refute the `max` step in the compiled
    proof of Proposition 4.4 while `largestSingularValue_add_le` holds unconditionally.
  - Section 5, lines 419–486:
    - Lines 424–432 (``, ``): `apply_eq_inv_dftSlice_re` (real counterpart
      of `ofReal_apply_eq_inv_dftSlice`), `kilmerMartinMap_zero_zero_zero`, and
      `largestSingularValue_eq_avg_singularValues`.
    - Lines 433–435 (strict inequality remark): `kilmerMartinMap_zero_zero_zero_lt_sup_slice`,
      `kilmerMartinMap_zero_zero_zero_lt_sup_slice_of_exists`, `largestSingularValue_lt_sup_slice`.
    - Lines 437–461 (``): `max_abs_apply_le_largestSingularValue` and
      `largestSingularValue_eq_and_max_abs_apply_le`.
    - Lines 466–486 (``): `frobNormSq_sub_le_of_tRank_le_one`,
      `best_tRank_one_approx_error_sq`, `frobNorm_sub_truncTSVD_one_le`, `best_tRank_one_approx`,
      and `best_tRank_one_approx_of_tRank_eq_one`.
  - Section 6, item 2, lines 522–524: `tRank_exampleB`, `tRank_exampleC`, `tRank_exampleD`,
    `tRank_exampleE`, `tRank_exampleTensor333`, `tRank_not_subadditive`, and
    `exists_tRank_not_subadditive_four`.

## Formalization Notes

- `main.tex`, Section 4, Proposition 4.4 (``, lines
  357–396): the compiled proof deduces `\sigma_1(\mathcal{A}) \le \sigma_1(\mathcal{A}') +
  \sigma_1(\mathcal{A}'')` from `\max_i \sigma_1(\Delta^{(i)}) \le \max_i \sigma_1(\Delta'^{(i)})
  + \max_i \sigma_1(\Delta''^{(i)})`, implicitly equating `\sigma_1` with the maximum slice largest
  singular value rather than the average `(1/p) \sum_{l} \sigma_1(\Delta^{(l)})`. The witness
  `exists_largestSingularValue_lt_sup_dftSlice` exhibits a `1 × 1 × 2` tensor with
  `\sigma_1(\mathcal{A}) = 2 < 3 = \max_l \sigma_1(\Delta^{(l)})`, and
  `exists_sum_largestSingularValue_lt_sup_dftSlice_add` exhibits `1 × 1 × 2` tensors satisfying
  `\sigma_1(\mathcal{A}') + \sigma_1(\mathcal{A}'') < \max_l \sigma_1(\Delta(\mathcal{A}' +
  \mathcal{A}'')^{(l)})`. The subadditivity theorem `largestSingularValue_add_le` itself holds
  unconditionally via the `(1/p) \sum_l` average.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2103_17259

/-! ### 1. Inverse-DFT Identity, Strict Inequality Remark, and Slice-Max Counterexample -/

section StrictInequalityAndSliceMax

/-- Real entry recovery formula expressing an entry of `A` as the inverse DFT average of its DFT
slice entries. -/
theorem apply_eq_inv_dftSlice_re {m n p : ℕ} (A : Tensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    A i j k =
      (1 / (p : ℝ)) *
        ∑ l : Fin p, ((star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) * dftSlice A l i j).re := by
  have h := congrArg Complex.re (ofReal_apply_eq_inv_dftSlice A i j k)
  rw [Complex.ofReal_re, show (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum] at h
  exact h

/-- If the largest singular values of the DFT slices of `A` are not all equal, then
`kilmerMartinMap A 0 0 0` is strictly smaller than their maximum. -/
theorem kilmerMartinMap_zero_zero_zero_lt_sup_slice {m n p : ℕ}
    [NeZero m] [NeZero n] [NeZero p] (A : Tensor3 m n p)
    (hlt : Finset.univ.inf' Finset.univ_nonempty
      (fun l : Fin p ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0) <
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin p ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0)) :
    kilmerMartinMap A 0 0 0 <
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin p ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0) := by
  let f : Fin p → ℝ := fun l ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  have hsum : ∑ l : Fin p, f l < ∑ _ : Fin p, M := by
    refine Finset.sum_lt_sum (fun l _ ↦ Finset.le_sup' f (Finset.mem_univ l))
      ⟨l₀, Finset.mem_univ l₀, ?_⟩
    exact hl₀.symm ▸ hlt
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  rw [kilmerMartinMap_zero_zero_zero]
  calc
    (1 / (p : ℝ)) * ∑ l : Fin p, f l < (1 / (p : ℝ)) * ((p : ℝ) * M) :=
      mul_lt_mul_of_pos_left hsum (by positivity)
    _ = M := by field_simp [hp.ne']

/-- Existential form of the strict inequality remark: if two DFT slices have distinct largest
singular values, then `kilmerMartinMap A 0 0 0` is strictly less than the slicewise maximum. -/
theorem kilmerMartinMap_zero_zero_zero_lt_sup_slice_of_exists {m n p : ℕ}
    [NeZero m] [NeZero n] [NeZero p] (A : Tensor3 m n p)
    (hl : ∃ l₁ l₂ : Fin p,
      (Matrix.toEuclideanLin (dftSlice A l₁)).singularValues 0 <
        (Matrix.toEuclideanLin (dftSlice A l₂)).singularValues 0) :
    kilmerMartinMap A 0 0 0 <
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin p ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0) := by
  obtain ⟨l₁, l₂, h12⟩ := hl
  let f : Fin p → ℝ := fun l ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0
  refine kilmerMartinMap_zero_zero_zero_lt_sup_slice A ?_
  exact lt_of_le_of_lt (Finset.inf'_le f (Finset.mem_univ l₁))
    (lt_of_lt_of_le h12 (Finset.le_sup' f (Finset.mem_univ l₂)))

/-- If the largest singular values of the DFT slices of `A` are not all equal, then
`largestSingularValue A` is strictly smaller than their maximum. -/
theorem largestSingularValue_lt_sup_slice {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (A : Tensor3 m n p)
    (hlt : Finset.univ.inf' Finset.univ_nonempty
      (fun l : Fin p ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0) <
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin p ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0)) :
    largestSingularValue A <
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin p ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0) := by
  rw [largestSingularValue_eq_kilmerMartinMap_zero_zero_zero]
  exact kilmerMartinMap_zero_zero_zero_lt_sup_slice A hlt

private lemma dftOmega_two_eq : dftOmega 2 = -1 := by
  rw [dftOmega_def,
    show (-2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = -(Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private lemma singularValues_finOne_zero_of_eq (c : ℝ) (M : Matrix (Fin 1) (Fin 1) ℂ)
    (hM : M 0 0 = (c : ℂ)) :
    (Matrix.toEuclideanLin M).singularValues 0 = |c| := by
  have hdiag : M = Matrix.diagonal (fun _ ↦ (c : ℂ)) := by
    ext i j; fin_cases i; fin_cases j; simp [hM]
  rw [hdiag, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hanti : Antitone fun _ : Fin 1 ↦ ‖(c : ℂ)‖ := fun _ _ _ ↦ le_rfl
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    (Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 1) ℂ)
      (fun _ ↦ (c : ℂ)) (Equiv.refl _) hanti 0)

private lemma singularValues_finOne_finTwo_eval (a b : ℝ) :
    let A : Tensor3 1 1 2 := fun _ _ k ↦ if k = 0 then a else b
    (Matrix.toEuclideanLin (dftSlice A 0)).singularValues 0 = |a + b| ∧
      (Matrix.toEuclideanLin (dftSlice A 1)).singularValues 0 = |a - b| ∧
      largestSingularValue A = (1 / 2 : ℝ) * (|a + b| + |a - b|) := by
  intro A
  have h0 : dftSlice A 0 0 0 = ((a + b : ℝ) : ℂ) := by
    rw [dftSlice_apply, Fin.sum_univ_two]
    simp [A]
  have h1 : dftSlice A 1 0 0 = ((a - b : ℝ) : ℂ) := by
    rw [dftSlice_apply, Fin.sum_univ_two]
    simp [A, dftOmega_two_eq, sub_eq_add_neg]
  have hs0 := singularValues_finOne_zero_of_eq (a + b) (dftSlice A 0) h0
  have hs1 := singularValues_finOne_zero_of_eq (a - b) (dftSlice A 1) h1
  refine ⟨hs0, hs1, ?_⟩
  rw [largestSingularValue_eq_avg_singularValues, Fin.sum_univ_two, hs0, hs1]
  norm_num

private lemma sup'_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty f fun l _ ↦ ?_) ?_
  · fin_cases l
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

/-- Explicit `1 × 1 × 2` tensor (`A 0 0 0 = 1`, `A 0 0 1 = 2`) with slice largest singular values
`3` and `1` and `largestSingularValue A = 2 < 3`, witnessing that the tensor largest singular
value can be strictly less than the maximum over DFT slices. -/
theorem exists_largestSingularValue_lt_sup_dftSlice_explicit :
    ∃ A : Tensor3 1 1 2,
      A 0 0 0 = 1 ∧ A 0 0 1 = 2 ∧
        (Matrix.toEuclideanLin (dftSlice A 0)).singularValues 0 = 3 ∧
        (Matrix.toEuclideanLin (dftSlice A 1)).singularValues 0 = 1 ∧
        largestSingularValue A = 2 ∧
        Finset.univ.sup' Finset.univ_nonempty
          (fun l : Fin 2 ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0) = 3 ∧
        largestSingularValue A <
          Finset.univ.sup' Finset.univ_nonempty
            (fun l : Fin 2 ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0) := by
  let A : Tensor3 1 1 2 := fun _ _ k ↦ if k = 0 then 1 else 2
  obtain ⟨hs0, hs1, hsig⟩ := singularValues_finOne_finTwo_eval 1 2
  have hs0' : (Matrix.toEuclideanLin (dftSlice A 0)).singularValues 0 = 3 := by
    rw [hs0]; norm_num
  have hs1' : (Matrix.toEuclideanLin (dftSlice A 1)).singularValues 0 = 1 := by
    rw [hs1]; norm_num
  have hsig' : largestSingularValue A = 2 := by
    rw [hsig]; norm_num
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin 2 ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0) = 3 := by
    rw [sup'_fin2, hs0', hs1']
    norm_num
  refine ⟨A, rfl, rfl, hs0', hs1', hsig', hsup, ?_⟩
  rw [hsig', hsup]
  norm_num

/-- There exists a `1 × 1 × 2` tensor whose largest singular value is strictly smaller than the
maximum of the largest singular values of its DFT slices. -/
theorem exists_largestSingularValue_lt_sup_dftSlice :
    ∃ A : Tensor3 1 1 2,
      largestSingularValue A <
        Finset.univ.sup' Finset.univ_nonempty
          (fun l : Fin 2 ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0) :=
  let ⟨A, _, _, _, _, _, _, hlt⟩ := exists_largestSingularValue_lt_sup_dftSlice_explicit
  ⟨A, hlt⟩

/-- Witness showing that for `A' + A''` in shape `1 × 1 × 2`, `largestSingularValue A' +
largestSingularValue A''` can be strictly smaller than the maximum slice largest singular value of
`A' + A''`, so subadditivity of slice maxima does not directly yield subadditivity of
`largestSingularValue` without averaging. -/
theorem exists_sum_largestSingularValue_lt_sup_dftSlice_add :
    ∃ A' A'' : Tensor3 1 1 2,
      A' ≠ 0 ∧ A'' ≠ 0 ∧
        largestSingularValue A' + largestSingularValue A'' <
          Finset.univ.sup' Finset.univ_nonempty
            (fun l : Fin 2 ↦ (Matrix.toEuclideanLin (dftSlice (A' + A'') l)).singularValues 0) := by
  let A' : Tensor3 1 1 2 := fun _ _ k ↦ if k = 0 then 1 else 2
  let A'' : Tensor3 1 1 2 := fun _ _ k ↦ if k = 0 then 1 else 0
  have hsum_eq : A' + A'' = fun _ _ k ↦ if k = 0 then 2 else 2 := by
    ext i j k; fin_cases k <;> simp [A', A'']; norm_num
  obtain ⟨_, _, hsig'⟩ := singularValues_finOne_finTwo_eval 1 2
  obtain ⟨_, _, hsig''⟩ := singularValues_finOne_finTwo_eval 1 0
  obtain ⟨hs0, hs1, _⟩ := singularValues_finOne_finTwo_eval 2 2
  have hsig1 : largestSingularValue A' = 2 := by rw [hsig']; norm_num
  have hsig2 : largestSingularValue A'' = 1 := by rw [hsig'']; norm_num
  have hs0' : (Matrix.toEuclideanLin (dftSlice (A' + A'') 0)).singularValues 0 = 4 := by
    rw [hsum_eq, hs0]; norm_num
  have hs1' : (Matrix.toEuclideanLin (dftSlice (A' + A'') 1)).singularValues 0 = 0 := by
    rw [hsum_eq, hs1]; norm_num
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin 2 ↦ (Matrix.toEuclideanLin (dftSlice (A' + A'') l)).singularValues 0) = 4 := by
    rw [sup'_fin2, hs0', hs1']
    norm_num
  refine ⟨A', A'', fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have h0 := congrFun (congrFun (congrFun h 0) 0) 0
    simp [A'] at h0
  · have h0 := congrFun (congrFun (congrFun h 0) 0) 0
    simp [A''] at h0
  · rw [hsig1, hsig2, hsup]
    norm_num

end StrictInequalityAndSliceMax

/-! ### 2. Maximum-Entry Singular Value Bounds -/

section MaxEntryBounds

/-- The maximum absolute entry of a nonempty third-order tensor is bounded above by its largest
singular value. -/
theorem max_abs_apply_le_largestSingularValue {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (A : Tensor3 m n p) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin m × Fin n × Fin p ↦ |A x.1 x.2.1 x.2.2|) ≤ largestSingularValue A :=
  Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦
    abs_apply_le_largestSingularValue A x.1 x.2.1 x.2.2

/-- The largest singular value of a nonempty third-order tensor equals the `(0, 0, 0)` entry of its
Kilmer–Martin image and bounds the maximum absolute value of all entries from above. -/
theorem largestSingularValue_eq_and_max_abs_apply_le {m n p : ℕ}
    [NeZero m] [NeZero n] [NeZero p] (A : Tensor3 m n p) :
    largestSingularValue A = kilmerMartinMap A 0 0 0 ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : Fin m × Fin n × Fin p ↦ |A x.1 x.2.1 x.2.2|) ≤ largestSingularValue A :=
  ⟨largestSingularValue_eq_kilmerMartinMap_zero_zero_zero A,
    max_abs_apply_le_largestSingularValue A⟩

/-- Maximum-entry bound by the largest singular value for f-diagonal tensors. -/
theorem max_abs_apply_le_largestSingularValue_of_isFDiagonal {m n p : ℕ}
    [NeZero m] [NeZero n] [NeZero p] {A : Tensor3 m n p} (hA : IsFDiagonal A) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin m × Fin n × Fin p ↦ |A x.1 x.2.1 x.2.2|) ≤ largestSingularValue A :=
  Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦
    abs_apply_le_largestSingularValue_of_isFDiagonal hA x.1 x.2.1 x.2.2

/-- Maximum-entry bound for an f-diagonal tensor orthogonally equivalent to `A`. -/
theorem max_abs_apply_le_largestSingularValue_of_isOrthogonallyEquivalent_fDiagonal
    {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p] {A B : Tensor3 m n p}
    (hAB : IsOrthogonallyEquivalent A B) (hB : IsFDiagonal B) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin m × Fin n × Fin p ↦ |B x.1 x.2.1 x.2.2|) ≤ largestSingularValue A :=
  Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦
    abs_apply_le_largestSingularValue_of_isOrthogonallyEquivalent_fDiagonal hAB hB x.1 x.2.1 x.2.2

end MaxEntryBounds

/-! ### 3. Best T-Rank One Approximation -/

section BestTRankOneApproximation

private lemma frobNormSq_eq_sum_prod {m n p : ℕ} (T : Tensor3 m n p) :
    frobNormSq T = ∑ x : Fin m × Fin n × Fin p, (T x.1 x.2.1 x.2.2) ^ 2 := by
  rw [frobNormSq_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Lower bound on the squared Frobenius approximation error `frobNormSq (A - B)` for any tensor
`B` with T-rank at most `1`. -/
theorem frobNormSq_sub_le_of_tRank_le_one {m n p : ℕ} (A : Tensor3 m n p) {B : Tensor3 m n p}
    (hB : tRank B ≤ 1) :
    frobNormSq A - largestSingularValue A ^ 2 ≤ frobNormSq (A - B) := by
  let Y : Tensor3 m m p := kilmerMartinU B
  let Z : Tensor3 n n p := kilmerMartinV B
  let D : Tensor3 m n p := kilmerMartinMap B
  have hY : IsOrthogonalTensor Y := isOrthogonalTensor_kilmerMartinU B
  have hZ : IsOrthogonalTensor Z := isOrthogonalTensor_kilmerMartinV B
  have hB_tsvd : B = tProd (tProd Y D) (tensorTranspose Z) := eq_kilmerMartin_tsvd B
  let A' : Tensor3 m n p := tProd (tProd (tensorTranspose Y) A) Z
  have hA_eq : A = tProd (tProd Y A') (tensorTranspose Z) := by
    calc
      A = tProd (tProd (idTensor m p) A) (idTensor n p) := by simp
      _ = tProd (tProd (tProd Y (tensorTranspose Y)) A) (tProd Z (tensorTranspose Z)) := by
        rw [hY.1, hZ.1]
      _ = tProd (tProd Y A') (tensorTranspose Z) := by simp only [A', tProd_assoc]
  have hAB_sub : A - B = tProd (tProd Y (A' - D)) (tensorTranspose Z) := by
    rw [hA_eq, hB_tsvd, ← tProd_sub_left, ← tProd_sub_right]
  have hnorm_sub : frobNormSq (A - B) = frobNormSq (A' - D) := by
    rw [hAB_sub, frobNormSq_tProd_orthogonal_both hY hZ.tensorTranspose]
  have hequiv : IsOrthogonallyEquivalent A A' := ⟨Y, Z, hY, hZ, hA_eq⟩
  have hnorm_A : frobNormSq A = frobNormSq A' := by
    rw [hA_eq, frobNormSq_tProd_orthogonal_both hY hZ.tensorTranspose]
  have hsv_A : largestSingularValue A = largestSingularValue A' :=
    largestSingularValue_eq_of_isOrthogonallyEquivalent hequiv
  rw [hnorm_sub, hnorm_A, hsv_A]
  have hD_card :
      (Finset.univ.filter fun ijk : Fin m × Fin n × Fin p ↦
        D ijk.1 ijk.2.1 ijk.2.2 ≠ 0).card ≤ 1 := by
    simpa [D, tRank_eq_card_kilmerMartinMap_ne_zero B] using hB
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hD_card with h0 | h1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hD0 : D = 0 := by
      ext i j k
      by_contra hne
      exact h0 (Finset.mem_univ (i, j, k)) hne
    rw [hD0, sub_zero]
    exact sub_le_self _ (sq_nonneg _)
  · obtain ⟨⟨i₀, j₀, k₀⟩, hS_eq⟩ := Finset.card_eq_one.mp h1
    have hDother : ∀ x : Fin m × Fin n × Fin p, x ≠ (i₀, j₀, k₀) → D x.1 x.2.1 x.2.2 = 0 := by
      intro x hx
      by_contra hne
      have hx_mem :
          x ∈ Finset.univ.filter fun ijk : Fin m × Fin n × Fin p ↦
            D ijk.1 ijk.2.1 ijk.2.2 ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
      rw [hS_eq, Finset.mem_singleton] at hx_mem
      exact hx hx_mem
    have hsum_diff :
        frobNormSq (A' - D) =
          frobNormSq A' - (A' i₀ j₀ k₀) ^ 2 + (A' i₀ j₀ k₀ - D i₀ j₀ k₀) ^ 2 := by
      rw [frobNormSq_eq_sum_prod, frobNormSq_eq_sum_prod,
        ← Finset.add_sum_erase Finset.univ
          (fun x : Fin m × Fin n × Fin p ↦ ((A' - D) x.1 x.2.1 x.2.2) ^ 2)
          (Finset.mem_univ (i₀, j₀, k₀)),
        ← Finset.add_sum_erase Finset.univ
          (fun x : Fin m × Fin n × Fin p ↦ (A' x.1 x.2.1 x.2.2) ^ 2)
          (Finset.mem_univ (i₀, j₀, k₀))]
      have hrest :
          ∑ x ∈ Finset.univ.erase (i₀, j₀, k₀), ((A' - D) x.1 x.2.1 x.2.2) ^ 2 =
            ∑ x ∈ Finset.univ.erase (i₀, j₀, k₀), (A' x.1 x.2.1 x.2.2) ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [Pi.sub_apply, hDother x (Finset.mem_erase.mp hx).1]
      rw [hrest]
      simp only [Pi.sub_apply]
      ring
    have hsq_le : (A' i₀ j₀ k₀) ^ 2 ≤ largestSingularValue A' ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_largestSingularValue A' i₀ j₀ k₀) 2
    have hsq_nonneg : 0 ≤ (A' i₀ j₀ k₀ - D i₀ j₀ k₀) ^ 2 := sq_nonneg _
    linarith

/-- Squared Frobenius approximation error identities for the rank-one truncated T-SVD
`truncTSVD A 1`. -/
theorem best_tRank_one_approx_error_sq {m n p : ℕ} (A : Tensor3 m n p) :
    frobNormSq (A - truncTSVD A 1) =
        (∑ r : Fin (p * min m n), if 1 ≤ (r : ℕ) then singularValues A r ^ 2 else 0) ∧
      frobNormSq (A - truncTSVD A 1) = frobNormSq A - largestSingularValue A ^ 2 :=
  ⟨frobNormSq_sub_truncTSVD A 1, frobNormSq_sub_truncTSVD_one A⟩

/-- Optimality of `truncTSVD A 1` among all tensors `B` with `tRank B ≤ 1` in Frobenius norm. -/
theorem frobNorm_sub_truncTSVD_one_le {m n p : ℕ} (A : Tensor3 m n p) {B : Tensor3 m n p}
    (hB : tRank B ≤ 1) :
    frobNorm (A - truncTSVD A 1) ≤ frobNorm (A - B) := by
  rw [frobNorm_def, frobNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSq_sub_truncTSVD_one A]
  exact frobNormSq_sub_le_of_tRank_le_one A hB

/-- Best T-rank one approximation theorem: `truncTSVD A 1` has T-rank at most `1` (equal to `1`
when `A ≠ 0`) and minimizes `frobNorm (A - B)` over all tensors `B` with `tRank B ≤ 1`. -/
theorem best_tRank_one_approx {m n p : ℕ} (A : Tensor3 m n p) :
    tRank (truncTSVD A 1) ≤ 1 ∧
      (A ≠ 0 → tRank (truncTSVD A 1) = 1) ∧
      ∀ B : Tensor3 m n p, tRank B ≤ 1 → frobNorm (A - truncTSVD A 1) ≤ frobNorm (A - B) :=
  ⟨tRank_truncTSVD_one_le A, tRank_truncTSVD_one_eq_one,
    fun _ hB ↦ frobNorm_sub_truncTSVD_one_le A hB⟩

/-- Best T-rank one approximation restricted to competitors `B` of exact T-rank `1`. -/
theorem best_tRank_one_approx_of_tRank_eq_one {m n p : ℕ} (A : Tensor3 m n p) :
    ∀ B : Tensor3 m n p, tRank B = 1 → frobNorm (A - truncTSVD A 1) ≤ frobNorm (A - B) :=
  fun _ hB ↦ frobNorm_sub_truncTSVD_one_le A hB.le

end BestTRankOneApproximation

/-! ### 4. T-Rank Non-Subadditivity and Non-Degenerate Intended-Domain Witness -/

section NonSubadditivityAndWitness

/-- The single-nonzero summand `exampleB` has T-rank `1`. -/
theorem tRank_exampleB : tRank exampleB = 1 :=
  tRank_eq_one_of_single_nonzero 1 1 0 (by rw [exampleB_apply_self]; norm_num)
    fun _ _ _ h ↦ exampleB_apply_ne h

/-- The single-nonzero summand `exampleC` has T-rank `1`. -/
theorem tRank_exampleC : tRank exampleC = 1 :=
  tRank_eq_one_of_single_nonzero 0 0 1 (by rw [exampleC_apply_self]; norm_num)
    fun _ _ _ h ↦ exampleC_apply_ne h

/-- The single-nonzero summand `exampleD` has T-rank `1`. -/
theorem tRank_exampleD : tRank exampleD = 1 :=
  tRank_eq_one_of_single_nonzero 2 2 1 (by rw [exampleD_apply_self]; norm_num)
    fun _ _ _ h ↦ exampleD_apply_ne h

/-- The single-nonzero summand `exampleE` has T-rank `1`. -/
theorem tRank_exampleE : tRank exampleE = 1 :=
  tRank_eq_one_of_single_nonzero 2 2 2 (by rw [exampleE_apply_self]; norm_num)
    fun _ _ _ h ↦ exampleE_apply_ne h

/-- The `3 × 3 × 3` tensor `exampleTensor333` has T-rank `5`. -/
theorem tRank_exampleTensor333 : tRank exampleTensor333 = 5 := by
  rw [tRank_eq_card_kilmerMartinMap_ne_zero]
  have hfilter :
      (Finset.univ.filter fun ijk : Fin 3 × Fin 3 × Fin 3 ↦
        kilmerMartinMap exampleTensor333 ijk.1 ijk.2.1 ijk.2.2 ≠ 0) =
        {(0, 0, 0), (1, 1, 0), (2, 2, 0), (0, 0, 1), (0, 0, 2)} := by
    ext ⟨i, j, k⟩
    rw [Finset.mem_filter, kilmerMartinMap_exampleTensor333_apply]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hfilter]
  decide

/-- T-rank is not subadditive: the four rank-one summands `exampleB`, `exampleC`, `exampleD`, and
`exampleE` have T-ranks summing to `4 < 5 = tRank exampleTensor333`. -/
theorem tRank_not_subadditive :
    tRank exampleB + tRank exampleC + tRank exampleD + tRank exampleE < tRank exampleTensor333 := by
  rw [tRank_exampleB, tRank_exampleC, tRank_exampleD, tRank_exampleE, tRank_exampleTensor333]
  decide

/-- Existential witness of T-rank non-subadditivity on four `3 × 3 × 3` rank-one tensors whose sum
has T-rank `5`. -/
theorem exists_tRank_not_subadditive_four :
    ∃ B C D E : Tensor3 3 3 3,
      tRank B = 1 ∧ tRank C = 1 ∧ tRank D = 1 ∧ tRank E = 1 ∧
        tRank (B + C + D + E) = 5 ∧
        tRank B + tRank C + tRank D + tRank E < tRank (B + C + D + E) :=
  ⟨exampleB, exampleC, exampleD, exampleE, tRank_exampleB, tRank_exampleC, tRank_exampleD,
    tRank_exampleE, by rw [← exampleTensor333_eq_sum, tRank_exampleTensor333],
    by rw [← exampleTensor333_eq_sum]; exact tRank_not_subadditive⟩

/-- Joint intended-domain non-vacuity witness on the `3 × 3 × 3` f-diagonal tensor
`exampleTensor333`, verifying all main structural invariants, entrywise bounds, and rank-one
best-approximation properties simultaneously. -/
theorem intended_domain_nonvacuous_witness :
    exampleTensor333 ≠ 0 ∧
      IsFDiagonal exampleTensor333 ∧
      IsOrthogonalTensor (kilmerMartinU exampleTensor333) ∧
      IsOrthogonalTensor (kilmerMartinV exampleTensor333) ∧
      exampleTensor333 =
        tProd (tProd (kilmerMartinU exampleTensor333) (kilmerMartinMap exampleTensor333))
          (tensorTranspose (kilmerMartinV exampleTensor333)) ∧
      tubalRank exampleTensor333 = 3 ∧
      tRank exampleTensor333 = 5 ∧
      largestSingularValue exampleTensor333 = 12 ∧
      (∀ i j k : Fin 3, |exampleTensor333 i j k| ≤ largestSingularValue exampleTensor333) ∧
      tRank (truncTSVD exampleTensor333 1) = 1 ∧
      frobNorm (exampleTensor333 - truncTSVD exampleTensor333 1) ≤
        frobNorm (exampleTensor333 - exampleD) ∧
      frobNorm (exampleTensor333 - truncTSVD exampleTensor333 1) <
        frobNorm exampleTensor333 := by
  have h12 : largestSingularValue exampleTensor333 = 12 := by
    rw [largestSingularValue_eq_kilmerMartinMap_zero_zero_zero,
      kilmerMartinMap_exampleTensor333_diag_00]
  have hlt_sq :
      frobNormSq (exampleTensor333 - truncTSVD exampleTensor333 1) <
        frobNormSq exampleTensor333 := by
    rw [frobNormSq_sub_truncTSVD_one, h12]
    norm_num
  have hlt :
      frobNorm (exampleTensor333 - truncTSVD exampleTensor333 1) <
        frobNorm exampleTensor333 := by
    rw [frobNorm_def, frobNorm_def]
    exact Real.sqrt_lt_sqrt (frobNormSq_nonneg _) hlt_sq
  exact ⟨exampleTensor333_ne_zero, isFDiagonal_exampleTensor333,
    isOrthogonalTensor_kilmerMartinU exampleTensor333,
    isOrthogonalTensor_kilmerMartinV exampleTensor333,
    eq_kilmerMartin_tsvd exampleTensor333,
    tubalRank_exampleTensor333, tRank_exampleTensor333, h12,
    fun i j k ↦ abs_apply_le_largestSingularValue exampleTensor333 i j k,
    tRank_truncTSVD_one_eq_one exampleTensor333_ne_zero,
    frobNorm_sub_truncTSVD_one_le exampleTensor333 tRank_exampleD.le, hlt⟩

end NonSubadditivityAndWitness

end Papers.arxiv_2103_17259
