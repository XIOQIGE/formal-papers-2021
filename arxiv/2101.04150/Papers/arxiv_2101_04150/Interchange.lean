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

public import PaperLib.Combinatorics.GaleRyser.Interchange
public import Papers.arxiv_2101_04150.Defs

import PaperLib.Combinatorics.GaleRyser.BoundedRealization

/-!
# Interchanges in Sign-Restricted and `(0, ±1)`-Matrices

Elementary `2 × 2` interchange connectivity for sign-restricted matrices (`IsSignRestricted`)
and general `(0, ±1)`-matrices (`IsSignValued`) with prescribed row and column sum vectors
(Brualdi and Dahl, 2021, Section 3, excluding the convex-hull theorem in `Polytope.lean`).

Adding or subtracting `E = ![![1, -1], ![-1, 1]]` (`interchangeMatrix2x2`) in a `2 × 2`
submatrix preserves all line sums. Every SRM reduces via SRM interchanges to a `{0, 1}`-valued SRM,
connecting any two SRMs with equal line sums. Shifting `(0, ±1)`-matrices by the all-ones matrix `J`
(`allOnesIntMatrix`) gives `signMatrixEquivZeroOneTwo` onto `{0, 1, 2}`-matrices,
transferring the Brualdi--Ryser nonemptiness criterion and Anstee's interchange theorem. Finally, we
formalize `IsZeroBlockLineSumParam`, establish formal counterexamples to both the reverse
direction of Theorem 3.9 (`3 × 3`) and Example 3.10 (`6 × 8`), prove the unconditional forward
direction of Theorem 3.9, and prove the sharp repaired three-way characterization of
`𝒜^±(R, S) = 𝒜(R, S)`.

## Main declarations

* SRM interchanges & connectivity: `interchangeMatrix2x2`, `IsSRMInterchangeStep`,
  `isSRMInterchangeStep_iff_lt`, `exists_isSRMInterchangeStep_negOneCount_lt`,
  `reflTransGen_isSRMInterchangeStep_to_nonneg`,
  `exists_srm_interchange_seq_to_nonneg`, `reflTransGen_isSRMInterchangeStep_of_sums`,
  `exists_srm_interchange_seq`, `reflTransGen_isSRMInterchangeStep_staircaseSRM`,
  `exOneStep1`, `exOneA3_srm_interchange_reduction`.
* Shift bijection & `(0, ±1)`-interchanges: `allOnesIntMatrix`,
  `signMatrixEquivZeroOneTwo`, `exists_zero_one_two_rowSum_colSum_iff`,
  `exists_isSignValued_rowSum_colSum_iff_of_ge_neg`,
  `exists_isSignValued_rowSum_colSum_iff`, `exThreeFiveMatrix`,
  `exThreeFive_isSignValued_and_not_exists_isZeroOneValued`,
  `reflTransGen_isBoxInterchangeStep_zero_two`, `exists_zero_one_two_interchange_seq`,
  `exists_isSignValued_interchange_seq`,
  `exists_submatrix_sum_le_one_of_isZeroOneValued_interchange_neg_one`,
  `exThreeSevenSubmatrixWitness`, `exists_isSignValued_interchange_seq_to_permMatrix`,
  `exThreeEightM0`, `exThreeEightM4`, `exThreeEightSeq`,
  `exThreeEight_interchange_chain`.
* Equality `𝒜(R, S) = 𝒜^±(R, S)`, errata disproofs, and sharp characterization:
  `IsZeroBlockLineSumParam`, `errata_disproof_thm39_reverse_3x3`,
  `not_forall_signValued_eq_zeroOneValued_of_isZeroBlockLineSumParam`,
  `exThreeTenMatrix`, `exThreeTenCounterexample`, `errata_disproof_ex310_6x8`,
  `exists_isZeroBlockLineSumParam_of_signValued_iff_zeroOneValued`,
  `signValued_rowSum_colSum_iff_zeroOneValued_iff_lineSum_ge`,
  `exists_zero_or_isZeroBlockLineSumParam_iff_lineSum_ge`,
  `signValued_rowSum_colSum_iff_zeroOneValued_iff_isZeroBlockLineSumParam`,
  `tfae_signValued_eq_zeroOneValued`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`), Section 3
(``,
lines 332--575):
* Eq. ``, Theorem 3.1 (``), Example 3.2 (``), and
  line 391: `interchangeMatrix2x2`, `IsSRMInterchangeStep`,
  `exists_srm_interchange_seq_to_nonneg`, `exists_srm_interchange_seq`,
  `reflTransGen_isSRMInterchangeStep_staircaseSRM`,
  `exOneA3_srm_interchange_reduction`.
* Lemma 3.3 (``), Corollary 3.4, Example 3.5, Lemma 3.6 (``),
  Corollary 3.7 (``), and Example 3.8: `signMatrixEquivZeroOneTwo`,
  `exists_zero_one_two_rowSum_colSum_iff`,
  `exists_isSignValued_rowSum_colSum_iff_of_ge_neg`,
  `exists_isSignValued_rowSum_colSum_iff`,
  `exThreeFive_isSignValued_and_not_exists_isZeroOneValued`,
  `exists_zero_one_two_interchange_seq`, `exists_isSignValued_interchange_seq`,
  `exThreeEight_interchange_chain`.
* Theorem 3.9 (``) and Example 3.10: `IsZeroBlockLineSumParam`,
  `errata_disproof_thm39_reverse_3x3`, `errata_disproof_ex310_6x8`,
  `exists_isZeroBlockLineSumParam_of_signValued_iff_zeroOneValued`,
  `signValued_rowSum_colSum_iff_zeroOneValued_iff_isZeroBlockLineSumParam`,
  `tfae_signValued_eq_zeroOneValued`.

## Formalization Notes

* **Prose shift-vector typo (line 398)**: Line 398 writes $R' = R + e_{(m)}$ and $S' = S + e_{(n)}$
  for the line sums of $A + J$, whereas adding $J$ gives $R' = R + n e_{(m)}$ and
  $S' = S + m e_{(n)}$ (as used in Corollary 3.4 at line 413); formalized in
  `signMatrixEquivZeroOneTwo`.
* **Minor display typo in Example 3.5 (line 431)**: At $k = 1$ with $m = n = 2$ and $R = (2, 0)$,
  line 431 displays $\min\{2, 4\} + \min\{2, 3\} - 1 \cdot 2 = 2$ instead of
  $\min\{4, 2\} + \min\{2, 2\} - 1 \cdot 2 = 2$; verified in
  `exThreeFive_isSignValued_and_not_exists_isZeroOneValued`.
* **Statement discrepancy in Theorem 3.9 (``, reverse direction, lines
  523--549) and Example 3.10 (lines 552--570)**: When $k \ge 1$ and $l \ge 1$, a `{0, 1}`-preserving
  Ryser interchange within $\mathcal{A}(R, S)$ moves a zero into the intersection of a multi-zero
  row and a multi-zero column, after which a second interchange creates a $-1$ in
  $\mathcal{A}^{\pm}(R, S)$. Disproved on $3 \times 3$ at $R = S = (2, 2, 1)$
  (`errata_disproof_thm39_reverse_3x3`,
  `not_forall_signValued_eq_zeroOneValued_of_isZeroBlockLineSumParam`) and on Example 3.10
  (`errata_disproof_ex310_6x8`). The forward direction holds unconditionally
  (`exists_isZeroBlockLineSumParam_of_signValued_iff_zeroOneValued`), and the sharp condition
  adds $k = 0 \lor l = 0$, equivalently $(\forall i,\, r_i \ge n - 1) \lor
  (\forall j,\, s_j \ge m - 1)$ (`tfae_signValued_eq_zeroOneValued`).
-/

@[expose] public section

namespace Papers.arxiv_2101_04150

open Finset Relation Matrix

/-! ### 1. Elementary `2 × 2` interchange matrix and SRM interchange steps -/

section SRMInterchangeStep

/-- The elementary `2 × 2` interchange matrix `E = ![![1, -1], ![-1, 1]]` over `ℤ`. -/
def interchangeMatrix2x2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![-1, 1]]
theorem interchangeMatrix2x2_def : interchangeMatrix2x2 = Matrix.of ![![1, -1], ![-1, 1]] := rfl
@[simp, grind =] theorem interchangeMatrix2x2_apply (i j : Fin 2) :
    interchangeMatrix2x2 i j = ![![(1 : ℤ), -1], ![-1, 1]] i j := rfl

/-- `interchangeMatrix2x2` agrees with `interchangeDelta 0 1 0 1` on `Fin 2 × Fin 2`. -/
theorem interchangeMatrix2x2_eq_interchangeDelta :
    interchangeMatrix2x2 = interchangeDelta 0 1 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Restricting `interchangeDelta i₁ i₂ j₁ j₂` to `(i₁, i₂)` and `(j₁, j₂)` for `i₁ ≠ i₂` and
`j₁ ≠ j₂` recovers `interchangeMatrix2x2`. -/
theorem submatrix_interchangeDelta_eq_interchangeMatrix2x2 {α β : Type*}
    [DecidableEq α] [DecidableEq β] {i₁ i₂ : α} {j₁ j₂ : β} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    (interchangeDelta i₁ i₂ j₁ j₂).submatrix ![i₁, i₂] ![j₁, j₂] = interchangeMatrix2x2 := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [hi, hi.symm, hj, hj.symm]
/-- Every row sum of `interchangeMatrix2x2` vanishes. -/
@[simp, grind =] theorem rowSum_interchangeMatrix2x2 : interchangeMatrix2x2.rowSum = 0 := by
  rw [interchangeMatrix2x2_eq_interchangeDelta, rowSum_interchangeDelta]
/-- Every column sum of `interchangeMatrix2x2` vanishes. -/
@[simp, grind =] theorem colSum_interchangeMatrix2x2 : interchangeMatrix2x2.colSum = 0 := by
  rw [interchangeMatrix2x2_eq_interchangeDelta, colSum_interchangeDelta]

/-- Two `m × n` integer matrices `A` and `B` differ by an **SRM interchange step** if both are
sign-restricted and `B` is obtained from `A` by an elementary `2 × 2` interchange. -/
def IsSRMInterchangeStep {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (IsSignRestricted A) ∧ (IsSignRestricted B) ∧ IsInterchangeStep A B
theorem isSRMInterchangeStep_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    IsSRMInterchangeStep A B ↔
      (IsSignRestricted A) ∧ (IsSignRestricted B) ∧ IsInterchangeStep A B := Iff.rfl
@[simp, grind =] theorem isSRMInterchangeStep_iff {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} :
    IsSRMInterchangeStep A B ↔
      (IsSignRestricted A) ∧ (IsSignRestricted B) ∧ IsInterchangeStep A B := Iff.rfl

namespace IsSRMInterchangeStep
variable {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
theorem isSignRestricted_left (h : IsSRMInterchangeStep A B) : (IsSignRestricted A) := h.1
theorem isSignRestricted_right (h : IsSRMInterchangeStep A B) : (IsSignRestricted B) := h.2.1
theorem isInterchangeStep (h : IsSRMInterchangeStep A B) : IsInterchangeStep A B := h.2.2
/-- `IsSRMInterchangeStep` is symmetric. -/
theorem symm (h : IsSRMInterchangeStep A B) : IsSRMInterchangeStep B A := ⟨h.2.1, h.1, h.2.2.symm⟩
/-- An SRM interchange step always produces a distinct matrix. -/
theorem ne (h : IsSRMInterchangeStep A B) : A ≠ B := h.2.2.ne
/-- Every SRM interchange step preserves the row-sum vector. -/
theorem rowSum_eq (h : IsSRMInterchangeStep A B) : A.rowSum = B.rowSum := h.2.2.rowSum_eq
/-- Every SRM interchange step preserves the column-sum vector. -/
theorem colSum_eq (h : IsSRMInterchangeStep A B) : A.colSum = B.colSum := h.2.2.colSum_eq
end IsSRMInterchangeStep

/-- Symmetry equivalence for `IsSRMInterchangeStep`. -/
theorem isSRMInterchangeStep_comm {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} :
    IsSRMInterchangeStep A B ↔ IsSRMInterchangeStep B A := ⟨.symm, .symm⟩
/-- Ordered-index characterization of `IsSRMInterchangeStep` via `i₁ < i₂` and `j₁ < j₂`. -/
theorem isSRMInterchangeStep_iff_lt {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} :
    IsSRMInterchangeStep A B ↔ (IsSignRestricted A) ∧ (IsSignRestricted B) ∧
      ∃ i₁ i₂ : Fin m, ∃ j₁ j₂ : Fin n, i₁ < i₂ ∧ j₁ < j₂ ∧
        (B = A + interchangeDelta i₁ i₂ j₁ j₂ ∨ B = A - interchangeDelta i₁ i₂ j₁ j₂) := by
  rw [isSRMInterchangeStep_def, isInterchangeStep_iff_lt]
/-- Any finite chain of SRM interchange steps preserves all row sums. -/
theorem rowSum_eq_of_reflTransGen_isSRMInterchangeStep {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℤ} (h : ReflTransGen IsSRMInterchangeStep A B) :
    A.rowSum = B.rowSum := by
  induction h with | refl => rfl | tail _ hstep ih => exact ih.trans hstep.rowSum_eq
/-- Any finite chain of SRM interchange steps preserves all column sums. -/
theorem colSum_eq_of_reflTransGen_isSRMInterchangeStep {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℤ} (h : ReflTransGen IsSRMInterchangeStep A B) :
    A.colSum = B.colSum := by
  induction h with | refl => rfl | tail _ hstep ih => exact ih.trans hstep.colSum_eq
/-- Reversing a finite chain of SRM interchange steps gives a valid chain in the opposite
direction. -/
theorem reflTransGen_isSRMInterchangeStep_symm {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℤ} (h : ReflTransGen IsSRMInterchangeStep A B) :
    ReflTransGen IsSRMInterchangeStep B A := by
  induction h with | refl => exact .refl | tail _ hstep ih => exact .head hstep.symm ih

end SRMInterchangeStep

private lemma delta_cases {α β : Type*} [DecidableEq α] [DecidableEq β] {i₁ i₂ : α} {j₁ j₂ : β}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) (p : α) (q : β) :
    (i₁ = p ∧ j₁ = q ∧ interchangeDelta i₁ i₂ j₁ j₂ p q = 1) ∨
    (i₁ = p ∧ j₂ = q ∧ interchangeDelta i₁ i₂ j₁ j₂ p q = -1) ∨
    (i₂ = p ∧ j₁ = q ∧ interchangeDelta i₁ i₂ j₁ j₂ p q = -1) ∨
    (i₂ = p ∧ j₂ = q ∧ interchangeDelta i₁ i₂ j₁ j₂ p q = 1) ∨
    (¬ (p = i₂ ∧ q = j₂) ∧ interchangeDelta i₁ i₂ j₁ j₂ p q = 0) := by
  by_cases hp1 : i₁ = p
  · subst hp1
    by_cases hq1 : j₁ = q
    · subst hq1; exact .inl ⟨rfl, rfl, interchangeDelta_apply_fst_fst hi hj⟩
    · by_cases hq2 : j₂ = q
      · subst hq2; exact .inr (.inl ⟨rfl, rfl, interchangeDelta_apply_fst_snd hi hj⟩)
      · exact .inr (.inr (.inr (.inr ⟨fun h ↦ hi h.1,
          interchangeDelta_apply_of_ne_cols _ _ _ (Ne.symm hq1) (Ne.symm hq2)⟩)))
  · by_cases hp2 : i₂ = p
    · subst hp2
      by_cases hq1 : j₁ = q
      · subst hq1; exact .inr (.inr (.inl ⟨rfl, rfl, interchangeDelta_apply_snd_fst hi hj⟩))
      · by_cases hq2 : j₂ = q
        · subst hq2
          exact .inr (.inr (.inr (.inl ⟨rfl, rfl, interchangeDelta_apply_snd_snd hi hj⟩)))
        · exact .inr (.inr (.inr (.inr ⟨fun h ↦ hq2 h.2.symm,
            interchangeDelta_apply_of_ne_cols _ _ _ (Ne.symm hq1) (Ne.symm hq2)⟩)))
    · exact .inr (.inr (.inr (.inr ⟨fun h ↦ hp2 h.1.symm,
        interchangeDelta_apply_of_ne_rows _ _ _ (Ne.symm hp1) (Ne.symm hp2)⟩)))

/-! ### 2. Connectivity of sign-restricted matrices under interchanges -/

section SRMConnectivity

/-- A matrix is a nonnegative (`{0, 1}`-valued) sign-restricted matrix if and only if it is
sign-restricted and contains zero entries equal to `-1`. -/
theorem isNonnegSignRestricted_iff_isSignRestricted_and_negOneCount_eq_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} :
    (IsNonnegSignRestricted A) ↔ (IsSignRestricted A) ∧ (negOneCount A) = 0 := by
  rw [isNonnegSignRestricted_def, negOneCount_def, card_eq_zero, filter_eq_empty_iff]
  refine and_congr_right fun hA ↦ ⟨fun h01 p _ hm1 ↦ ?_, fun hno ↦ isZeroOneValued_iff.mpr ?_⟩
  · rcases isZeroOneValued_iff.mp h01 p.1 p.2 with h0 | h1 <;> omega
  · intro i j
    rcases hA.entry_mem i j with hm1 | h0 | h1
    · exact absurd hm1 (hno (mem_univ (i, j)))
    · exact Or.inl h0
    · exact Or.inr h1

private lemma partialColSum_eq_sum_lt_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) : (partialColSum A) i j = (∑ p : Fin m with p < i, A p j) + A i j := by
  have hset : univ.filter (fun p : Fin m ↦ p ≤ i) =
      insert i (univ.filter (fun p : Fin m ↦ p < i)) := by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.lt_def,
      Fin.ext_iff]; omega
  rw [partialColSum_apply, hset, sum_insert (by simp), add_comm]
private lemma partialRowSum_eq_sum_lt_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) : (partialRowSum A) i j = (∑ q : Fin n with q < j, A i q) + A i j :=
  partialColSum_eq_sum_lt_add Aᵀ j i
private lemma partialColSum_interchangeDelta {m n : ℕ} (k i : Fin m) (l j : Fin n)
    (r : Fin m) (q : Fin n) :
    (partialColSum (interchangeDelta k i l j)) r q =
      ((if k ≤ r then (1 : ℤ) else 0) - (if i ≤ r then (1 : ℤ) else 0)) *
        ((if q = l then (1 : ℤ) else 0) - (if q = j then (1 : ℤ) else 0)) := by
  rw [partialColSum_apply]; simp only [interchangeDelta_apply, ← sum_mul]
  congr 1; rw [sum_sub_distrib]; simp
private lemma partialRowSum_interchangeDelta {m n : ℕ} (k i : Fin m) (l j : Fin n)
    (p : Fin m) (r : Fin n) :
    (partialRowSum (interchangeDelta k i l j)) p r =
      ((if p = k then (1 : ℤ) else 0) - (if p = i then (1 : ℤ) else 0)) *
        ((if l ≤ r then (1 : ℤ) else 0) - (if j ≤ r then (1 : ℤ) else 0)) := by
  have h := partialColSum_interchangeDelta l j k i r p
  rwa [← interchangeDelta_transpose, partialColSum_transpose, mul_comm] at h

private lemma isSignRestricted_add_topLeft_delta {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {k i : Fin m} {l j : Fin n} (hA : (IsSignRestricted A)) (hki : k < i) (hlj : l < j)
    (hkj1 : A k j = 1) (hil1 : A i l = 1)
    (hcol_l : ∀ p < i, A p l = 0) (hcol_j : ∀ p < i, p ≠ k → A p j = 0)
    (hrow_i : ∀ q < j, 0 ≤ A i q) : (IsSignRestricted (A + interchangeDelta k i l j)) := by
  rw [isSignRestricted_iff_partialSums]
  refine ⟨fun r q ↦ ?_, fun p r ↦ ?_⟩
  · rw [partialColSum_add, partialColSum_interchangeDelta]
    have h0 := hA.partialColSum_nonneg r q; have h1 := hA.partialColSum_le_one r q
    by_cases hkr : k ≤ r ∧ ¬ i ≤ r
    · obtain ⟨hk_le, hi_nle⟩ := hkr; have hr_lt : r < i := lt_of_not_ge hi_nle
      by_cases hql : q = l
      · have hpc0 : (partialColSum A) r q = 0 := by
          rw [hql, partialColSum_apply]
          exact sum_eq_zero fun p hp ↦ hcol_l p (lt_of_le_of_lt (mem_filter.mp hp).2 hr_lt)
        rw [hpc0, hql]; simp only [hk_le, hi_nle, hlj.ne, ↓reduceIte]; omega
      · by_cases hqj : q = j
        · have hpc1 : (partialColSum A) r q = 1 := by
            rw [hqj, partialColSum_apply, sum_eq_single k]
            · exact hkj1
            · exact fun p hp hpne ↦ hcol_j p (lt_of_le_of_lt (mem_filter.mp hp).2 hr_lt) hpne
            · exact fun hk ↦ absurd (mem_filter.mpr ⟨mem_univ k, hk_le⟩) hk
          rw [hpc1, hqj]; simp only [hk_le, hi_nle, hlj.ne', ↓reduceIte]; omega
        · simp only [hql, hqj, ↓reduceIte]; omega
    · have hzero : ((if k ≤ r then (1 : ℤ) else 0) - (if i ≤ r then 1 else 0)) = 0 := by
        by_cases hk : k ≤ r <;> by_cases hi : i ≤ r <;>
          [simp [hk, hi]; exact absurd ⟨hk, hi⟩ hkr;
           exact absurd (le_trans hki.le hi) hk; simp [hk, hi]]
      rw [hzero, zero_mul, add_zero]; exact ⟨h0, h1⟩
  · rw [partialRowSum_add, partialRowSum_interchangeDelta]
    have hp0 := hA.partialRowSum_nonneg p r
    by_cases hlr : l ≤ r ∧ ¬ j ≤ r
    · obtain ⟨hl_le, hj_nle⟩ := hlr; have hr_lt : r < j := lt_of_not_ge hj_nle
      by_cases hpk : p = k
      · rw [hpk] at hp0 ⊢; simp only [hl_le, hj_nle, hki.ne, ↓reduceIte]; omega
      · by_cases hpi : p = i
        · have hpr1 : 1 ≤ (partialRowSum A) p r := by
            rw [hpi, partialRowSum_apply, ← hil1]
            exact single_le_sum (fun q hq ↦ hrow_i q (lt_of_le_of_lt (mem_filter.mp hq).2 hr_lt))
              (mem_filter.mpr ⟨mem_univ l, hl_le⟩)
          rw [hpi] at hpr1 ⊢; simp only [hl_le, hj_nle, hki.ne', ↓reduceIte]; omega
        · simp only [hpk, hpi, ↓reduceIte]; omega
    · have hzero : ((if l ≤ r then (1 : ℤ) else 0) - (if j ≤ r then 1 else 0)) = 0 := by
        by_cases hl : l ≤ r <;> by_cases hj : j ≤ r <;>
          [simp [hl, hj]; exact absurd ⟨hl, hj⟩ hlr;
           exact absurd (le_trans hlj.le hj) hl; simp [hl, hj]]
      rw [hzero, mul_zero, add_zero]; exact hp0

/-- **Top-left `(-1)` elimination step**: every sign-restricted matrix `A` with `0 < A.negOneCount`
admits an SRM interchange `A → A + interchangeDelta k i l j` (`k < i`, `l < j`) decreasing
`negOneCount` by `1`. -/
theorem exists_isSRMInterchangeStep_negOneCount_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (hpos : 0 < (negOneCount A)) :
    ∃ (k i : Fin m) (l j : Fin n), k < i ∧ l < j ∧
      IsSRMInterchangeStep A (A + interchangeDelta k i l j) ∧
        (negOneCount (A + interchangeDelta k i l j)) + 1 = (negOneCount A) := by
  let F := univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = -1
  obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ := exists_min_image F
    (fun p : Fin m × Fin n ↦ p.1.1 + p.2.1) (card_pos.mp (by rwa [← negOneCount_def]))
  have hij_eq : A i j = -1 := (mem_filter.mp hij_mem).2
  have htl_01 : ∀ (p : Fin m) (q : Fin n), p.1 + q.1 < i.1 + j.1 → A p q = 0 ∨ A p q = 1 := by
    intro p q hlt
    rcases hA.entry_mem p q with hm1 | h0 | h1
    · exact absurd (hij_min (p, q) (mem_filter.mpr ⟨mem_univ _, hm1⟩)) (not_le_of_gt hlt)
    · exact Or.inl h0
    · exact Or.inr h1
  have hcol_j_ge : 1 ≤ ∑ p : Fin m with p < i, A p j := by
    have hpc := hA.partialColSum_nonneg i j; rw [partialColSum_eq_sum_lt_add, hij_eq] at hpc; omega
  have hi_pos : 0 < i.1 := by
    by_contra! hi0
    have hemp : univ.filter (fun p : Fin m ↦ p < i) = ∅ := by
      ext p; simp [Fin.lt_def, Nat.eq_zero_of_le_zero hi0]
    rw [hemp, sum_empty] at hcol_j_ge; omega
  let iprev : Fin m := ⟨i.1 - 1, lt_trans (Nat.sub_lt hi_pos zero_lt_one) i.2⟩
  have hcol_j_le : (∑ p : Fin m with p < i, A p j) ≤ 1 := by
    have hfilt : univ.filter (fun p : Fin m ↦ p < i) = univ.filter (· ≤ iprev) := by
      ext p; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, iprev]; omega
    rw [hfilt, ← partialColSum_apply]; exact hA.partialColSum_le_one iprev j
  have hex_k : ∃ k : Fin m, k < i ∧ A k j = 1 := by
    by_contra! hall
    have hz : (∑ p : Fin m with p < i, A p j) = 0 := sum_eq_zero fun p hp ↦
      (htl_01 p j (by have := (mem_filter.mp hp).2; omega)).resolve_right
        (hall p (mem_filter.mp hp).2)
    omega
  obtain ⟨k, hki, hkj1⟩ := hex_k
  have hcol_j_other : ∀ p < i, p ≠ k → A p j = 0 := by
    intro p hpi hpne; by_contra hp0
    have hp1 : A p j = 1 := (htl_01 p j (by omega)).resolve_left hp0
    have h2 : (2 : ℤ) ≤ ∑ r : Fin m with r < i, A r j :=
      calc (2 : ℤ) = ∑ r ∈ ({p, k} : Finset (Fin m)), A r j := by
            rw [sum_pair hpne, hp1, hkj1]; norm_num
        _ ≤ ∑ r : Fin m with r < i, A r j := sum_le_sum_of_subset_of_nonneg
            (fun r hr ↦ by
              simp only [mem_insert, mem_singleton] at hr
              simp only [mem_filter, mem_univ, true_and]; rcases hr with rfl | rfl <;> assumption)
            (fun r hr _ ↦ by
              rcases htl_01 r j (by have := (mem_filter.mp hr).2; omega) with h | h <;> omega)
    omega
  have hrow_i_ge : 1 ≤ ∑ q : Fin n with q < j, A i q := by
    have hpr := hA.partialRowSum_nonneg i j; rw [partialRowSum_eq_sum_lt_add, hij_eq] at hpr; omega
  have hex_l : ∃ l : Fin n, l < j ∧ A i l = 1 := by
    by_contra! hall
    have hz : (∑ q : Fin n with q < j, A i q) = 0 := sum_eq_zero fun q hq ↦
      (htl_01 i q (by have := (mem_filter.mp hq).2; omega)).resolve_right
        (hall q (mem_filter.mp hq).2)
    omega
  obtain ⟨l, hlj, hil1⟩ := hex_l
  have hcol_l_zero : ∀ p < i, A p l = 0 := by
    have hpc := hA.partialColSum_le_one i l; rw [partialColSum_eq_sum_lt_add, hil1] at hpc
    have hnn : ∀ p ∈ univ.filter (fun p : Fin m ↦ p < i), 0 ≤ A p l := fun p hp ↦ by
      rcases htl_01 p l (by have := (mem_filter.mp hp).2; omega) with h | h <;> omega
    have hsum0 : (∑ p : Fin m with p < i, A p l) = 0 := le_antisymm (by omega) (sum_nonneg hnn)
    exact fun p hpi ↦ (sum_eq_zero_iff_of_nonneg hnn).mp hsum0 p (mem_filter.mpr ⟨mem_univ p, hpi⟩)
  have hkl0 : A k l = 0 := hcol_l_zero k hki
  let A' := A + interchangeDelta k i l j
  have hA'_srm : (IsSignRestricted A') := isSignRestricted_add_topLeft_delta hA hki hlj hkj1 hil1
    hcol_l_zero hcol_j_other (fun q hqj ↦ by rcases htl_01 i q (by omega) with h | h <;> omega)
  have hstep : IsSRMInterchangeStep A A' := ⟨hA, hA'_srm, k, i, l, j, hki.ne, hlj.ne, rfl⟩
  have hnotMem : (i, j) ∉ univ.filter (fun p : Fin m × Fin n ↦ A' p.1 p.2 = -1) := by
    rw [mem_filter]; rintro ⟨-, h⟩
    have h' : A i j + interchangeDelta k i l j i j = -1 := h
    rw [interchangeDelta_apply_snd_snd hki.ne hlj.ne, hij_eq] at h'; omega
  have hfilt_eq : univ.filter (fun p : Fin m × Fin n ↦ A p.1 p.2 = -1) =
      insert (i, j) (univ.filter (fun p : Fin m × Fin n ↦ A' p.1 p.2 = -1)) := by
    ext ⟨p, q⟩; simp only [mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq]
    change A p q = -1 ↔ (p = i ∧ q = j) ∨ A p q + interchangeDelta k i l j p q = -1
    rcases delta_cases hki.ne hlj.ne p q with
      ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨hne, hd⟩
    · rw [hd, hkl0]; simp [hki.ne]
    · rw [hd, hkj1]; simp [hki.ne]
    · rw [hd, hil1]; simp [hlj.ne]
    · rw [hd, hij_eq]; simp
    · rw [hd, add_zero]; simp [hne]
  refine ⟨k, i, l, j, hki, hlj, hstep, ?_⟩
  rw [negOneCount_def A, negOneCount_def A', hfilt_eq, card_insert_of_notMem hnotMem]

/-- **SRM reduction to `{0, 1}`-SRMs (reflexive-transitive closure form)**: every sign-restricted
matrix `A` reduces via SRM interchange steps to a `{0, 1}`-valued SRM with the same line sums. -/
theorem reflTransGen_isSRMInterchangeStep_to_nonneg {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : (IsSignRestricted A)) :
    ∃ B : Matrix (Fin m) (Fin n) ℤ, (IsNonnegSignRestricted B) ∧ B.rowSum = A.rowSum ∧
      B.colSum = A.colSum ∧ ReflTransGen IsSRMInterchangeStep A B := by
  suffices h : ∀ (c : ℕ) (M : Matrix (Fin m) (Fin n) ℤ), negOneCount M = c → IsSignRestricted M →
      ∃ B : Matrix (Fin m) (Fin n) ℤ, (IsNonnegSignRestricted B) ∧ B.rowSum = M.rowSum ∧
        B.colSum = M.colSum ∧ ReflTransGen IsSRMInterchangeStep M B from h (negOneCount A) A rfl hA
  intro c; induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro M hc hM
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · exact ⟨M, isNonnegSignRestricted_iff_isSignRestricted_and_negOneCount_eq_zero.mpr ⟨hM, hc⟩,
        rfl, rfl, .refl⟩
    · obtain ⟨k, i, l, j, -, -, hstep, hdec⟩ :=
        exists_isSRMInterchangeStep_negOneCount_lt hM (hc ▸ hpos)
      set M' := M + interchangeDelta k i l j
      obtain ⟨B, hB, hrB, hcB, hchain⟩ := ih (negOneCount M') (by omega) M' rfl hstep.2.1
      exact ⟨B, hB, hrB.trans hstep.rowSum_eq.symm, hcB.trans hstep.colSum_eq.symm,
        .head hstep hchain⟩

private lemma exists_srm_seq_of_reflTransGen {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (hchain : ReflTransGen IsSRMInterchangeStep A B) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin m) (Fin n) ℤ),
      seq 0 = A ∧ seq (Fin.last k) = B ∧ (∀ t, (IsSignRestricted (seq t))) ∧
        ∀ t : Fin k, IsInterchangeStep (seq t.castSucc) (seq t.succ) := by
  induction hchain with
  | refl => exact ⟨0, fun _ ↦ A, rfl, rfl, fun _ ↦ hA, fun t ↦ Fin.elim0 t⟩
  | @tail B' C _ hstep ih =>
    obtain ⟨k, seq, h0, hlast, hsrm, hst⟩ := ih
    refine ⟨k + 1, Fin.snoc seq C, by simp [h0], by simp, ?_, ?_⟩
    · exact Fin.lastCases (by rw [Fin.snoc_last]; exact hstep.isSignRestricted_right)
        (fun s ↦ by rw [Fin.snoc_castSucc]; exact hsrm s)
    · exact Fin.lastCases
        (by rw [Fin.snoc_castSucc, hlast, Fin.succ_last, Fin.snoc_last]; exact hstep.2.2)
        (fun s ↦ by rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hst s)

/-- **SRM reduction to `{0, 1}`-SRMs (explicit sequence form)**: every sign-restricted matrix `A`
admits a finite sequence of SRMs from `A` to a `{0, 1}`-valued SRM connected by interchanges. -/
theorem exists_srm_interchange_seq_to_nonneg {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : (IsSignRestricted A)) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin m) (Fin n) ℤ),
      seq 0 = A ∧ (IsNonnegSignRestricted (seq (Fin.last k))) ∧ (∀ t, (IsSignRestricted (seq t))) ∧
        ∀ t : Fin k, IsInterchangeStep (seq t.castSucc) (seq t.succ) := by
  obtain ⟨B, hB, -, -, hchain⟩ := reflTransGen_isSRMInterchangeStep_to_nonneg hA
  obtain ⟨k, seq, h0, hlast, hsrm, hst⟩ := exists_srm_seq_of_reflTransGen hA hchain
  exact ⟨k, seq, h0, hlast.symm ▸ hB, hsrm, hst⟩

private lemma reflTransGen_isSRMInterchangeStep_of_nonneg {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℤ} (hA : (IsNonnegSignRestricted A))
    (hB : (IsNonnegSignRestricted B)) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum) :
    ReflTransGen IsSRMInterchangeStep A B := by
  obtain ⟨k, M, hM0, hMk, hM01, hMstep⟩ :=
    exists_interchange_seq_of_isZeroOneValued hA.isZeroOneValued hB.isZeroOneValued hR hS
  have hcol_eq : ∀ t : Fin (k + 1), (M t).colSum = A.colSum := fun t ↦ by
    induction t using Fin.induction with
    | zero => rw [hM0]
    | succ s ih => exact (hMstep s).colSum_eq.symm.trans ih
  have hMsrm : ∀ t : Fin (k + 1), (IsSignRestricted (M t)) := fun t ↦
    (isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one.mpr
      ⟨hM01 t, fun j ↦ by rw [hcol_eq t]; exact hA.isSignRestricted.colSum_le_one j⟩).1
  suffices h : ∀ t : Fin (k + 1), ReflTransGen IsSRMInterchangeStep A (M t) by
    simpa [hMk] using h (Fin.last k)
  intro t; induction t using Fin.induction with
  | zero => rw [hM0]
  | succ s ih => exact ih.tail ⟨hMsrm s.castSucc, hMsrm s.succ, hMstep s⟩

/-- **SRM Interchange Connectivity (reflexive-transitive closure form)**: any two `m × n`
sign-restricted matrices with equal row and column sums are connected by SRM interchanges. -/
theorem reflTransGen_isSRMInterchangeStep_of_sums {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (hB : (IsSignRestricted B))
    (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum) :
    ReflTransGen IsSRMInterchangeStep A B := by
  obtain ⟨A', hA', hrA', hcA', hchainA⟩ := reflTransGen_isSRMInterchangeStep_to_nonneg hA
  obtain ⟨B', hB', hrB', hcB', hchainB⟩ := reflTransGen_isSRMInterchangeStep_to_nonneg hB
  have hmid := reflTransGen_isSRMInterchangeStep_of_nonneg hA' hB'
    (hrA'.trans (hR.trans hrB'.symm)) (hcA'.trans (hS.trans hcB'.symm))
  exact (hchainA.trans hmid).trans (reflTransGen_isSRMInterchangeStep_symm hchainB)

/-- **SRM Interchange Connectivity (explicit sequence form)**: any two `m × n` sign-restricted
matrices with equal row and column sums are connected by a finite sequence of SRM interchanges. -/
theorem exists_srm_interchange_seq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (hB : (IsSignRestricted B))
    (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin m) (Fin n) ℤ),
      seq 0 = A ∧ seq (Fin.last k) = B ∧ (∀ t, (IsSignRestricted (seq t))) ∧
        ∀ t : Fin k, IsInterchangeStep (seq t.castSucc) (seq t.succ) :=
  exists_srm_seq_of_reflTransGen hA (reflTransGen_isSRMInterchangeStep_of_sums hA hB hR hS)

/-- Every sign-restricted matrix `A` is connected via SRM interchanges to
`staircaseSRM A.rowSum A.colSum`. -/
theorem reflTransGen_isSRMInterchangeStep_staircaseSRM {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : (IsSignRestricted A)) :
    ReflTransGen IsSRMInterchangeStep A (staircaseSRM A.rowSum A.colSum) := by
  have hR := hA.rowSum_nonneg; have hS := hA.colSum_eq_zero_or_one
  have hRS := sum_rowSum_eq_sum_colSum A
  exact reflTransGen_isSRMInterchangeStep_of_sums hA
    (isNonnegSignRestricted_staircaseSRM hR hS hRS).isSignRestricted
    (rowSum_staircaseSRM hR hS hRS).symm (colSum_staircaseSRM hR hS hRS).symm

/-- Intermediary `4 × 3` SRM `((1, 0, 1), (0, 0, 0), (0, 1, -1), (0, 0, 1))` after one step from
`exOneA3`. -/
def exOneStep1 : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of ![![1, 0, 1], ![0, 0, 0], ![0, 1, -1], ![0, 0, 1]]

/-- Explicit two-step SRM interchange reduction of `exOneA3` to
`staircaseSRM ![2, 0, 0, 1] ![1, 1, 1]`. -/
theorem exOneA3_srm_interchange_reduction :
    exOneStep1 = exOneA3 + interchangeDelta 0 1 0 1 ∧
      staircaseSRM ![2, 0, 0, 1] ![1, 1, 1] =
        Matrix.of ![![1, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1]] ∧
      staircaseSRM ![2, 0, 0, 1] ![1, 1, 1] = exOneStep1 + interchangeDelta 0 2 1 2 ∧
      IsSRMInterchangeStep exOneA3 exOneStep1 ∧
      IsSRMInterchangeStep exOneStep1 (staircaseSRM ![2, 0, 0, 1] ![1, 1, 1]) := by
  let M₂ : Matrix (Fin 4) (Fin 3) ℤ := Matrix.of ![![1, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  have h1 : exOneStep1 = exOneA3 + interchangeDelta 0 1 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : staircaseSRM ![2, 0, 0, 1] ![1, 1, 1] = M₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h3' : M₂ = exOneStep1 + interchangeDelta 0 2 1 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨h1, h2, h2.trans h3', ⟨isSignRestricted_exOneA3.1, by decide, 0, 1, 0, 1,
    by decide, by decide, h1⟩, ?_⟩
  rw [h2]; exact ⟨by decide, by decide, 0, 2, 1, 2, by decide, by decide, h3'⟩

end SRMConnectivity

/-! ### 3. Shift bijection, existence criteria, and general `(0, ±1)`-interchanges -/

section SignValuedInterchange

/-- The `m × n` all-ones integer matrix `J`. -/
def allOnesIntMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun _ _ ↦ 1
theorem allOnesIntMatrix_def (m n : ℕ) : allOnesIntMatrix m n = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =] theorem allOnesIntMatrix_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    allOnesIntMatrix m n i j = 1 := rfl
/-- Every row sum of `allOnesIntMatrix m n` equals `n`. -/
@[simp, grind =] theorem rowSum_allOnesIntMatrix (m n : ℕ) :
    (allOnesIntMatrix m n).rowSum = fun _ ↦ (n : ℤ) := by ext i; simp [rowSum_apply]
/-- Every column sum of `allOnesIntMatrix m n` equals `m`. -/
@[simp, grind =] theorem colSum_allOnesIntMatrix (m n : ℕ) :
    (allOnesIntMatrix m n).colSum = fun _ ↦ (m : ℤ) := by ext j; simp [colSum_apply]

/-- `A` is `{-1, 0, 1}`-valued iff every entry of `A + allOnesIntMatrix m n` lies in `[0, 2]`. -/
theorem isSignValued_iff_icc_add_allOnesIntMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsSignValued A) ↔
      ∀ i j, 0 ≤ (A + allOnesIntMatrix m n) i j ∧ (A + allOnesIntMatrix m n) i j ≤ 2 := by
  rw [isSignValued_int_iff_icc]
  exact forall₂_congr fun i j ↦ by simp only [Matrix.add_apply, allOnesIntMatrix_apply]; omega
/-- Shifting two matrices by the same constant matrix preserves `Matrix.IsInterchangeStep`. -/
theorem isInterchangeStep_add_right_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A B C : Matrix α β ℤ) : IsInterchangeStep (A + C) (B + C) ↔ IsInterchangeStep A B := by
  simp only [isInterchangeStep_iff]
  refine exists₄_congr fun i₁ i₂ j₁ j₂ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ext fun i j ↦ by
        have hij := ext_iff.mpr h i j; simp only [Matrix.add_apply] at hij ⊢; omega,
      fun h ↦ by subst h; ext i j; simp only [Matrix.add_apply]; ring⟩

/-- Canonical shift bijection `A ↦ A + J` between `m × n` `(0, ±1)`-matrices with line sums
`(R, S)` and `{0, 1, 2}`-matrices with line sums `(i ↦ R i + n, j ↦ S j + m)`. -/
def signMatrixEquivZeroOneTwo {m n : ℕ} (R : Fin m → ℤ) (S : Fin n → ℤ) :
    {A : Matrix (Fin m) (Fin n) ℤ // (IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S} ≃
      {B : Matrix (Fin m) (Fin n) ℤ // (∀ i j, 0 ≤ B i j ∧ B i j ≤ 2) ∧
        B.rowSum = (fun i ↦ R i + n) ∧ B.colSum = (fun j ↦ S j + m)} where
  toFun A := ⟨A.1 + allOnesIntMatrix m n, (isSignValued_iff_icc_add_allOnesIntMatrix A.1).mp A.2.1,
    by ext i; simp [A.2.2.1], by ext j; simp [A.2.2.2]⟩
  invFun B := ⟨B.1 - allOnesIntMatrix m n,
    (isSignValued_iff_icc_add_allOnesIntMatrix (B.1 - allOnesIntMatrix m n)).mpr
      (by simpa [sub_add_cancel] using B.2.1),
    by ext i; have hi := congr_fun B.2.2.1 i; rw [rowSum_apply] at hi ⊢; simp only
        [Matrix.sub_apply, allOnesIntMatrix_apply, sum_sub_distrib, sum_const, card_fin,
        nsmul_eq_mul, mul_one]; omega,
    by ext j; have hj := congr_fun B.2.2.2 j; rw [colSum_apply] at hj ⊢; simp only
        [Matrix.sub_apply, allOnesIntMatrix_apply, sum_sub_distrib, sum_const, card_fin,
        nsmul_eq_mul, mul_one]; omega⟩
  left_inv A := Subtype.ext (add_sub_cancel_right A.1 _)
  right_inv B := Subtype.ext (sub_add_cancel B.1 _)
@[simp, grind =] theorem signMatrixEquivZeroOneTwo_apply_coe {m n : ℕ} (R : Fin m → ℤ)
    (S : Fin n → ℤ)
    (A : {A : Matrix (Fin m) (Fin n) ℤ // (IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S}) :
    (signMatrixEquivZeroOneTwo R S A).1 = A.1 + allOnesIntMatrix m n := rfl
@[simp, grind =] theorem signMatrixEquivZeroOneTwo_symm_apply_coe {m n : ℕ} (R : Fin m → ℤ)
    (S : Fin n → ℤ)
    (B : {B : Matrix (Fin m) (Fin n) ℤ // (∀ i j, 0 ≤ B i j ∧ B i j ≤ 2) ∧
      B.rowSum = (fun i ↦ R i + n) ∧ B.colSum = (fun j ↦ S j + m)}) :
    ((signMatrixEquivZeroOneTwo R S).symm B).1 = B.1 - allOnesIntMatrix m n := rfl

/-- **Nonemptiness criterion for `{0, 1, 2}`-matrices (`𝒜^{0,1,2}(R, S) ≠ ∅`)** for nonnegative
line sums `R, S` with equal total sums and `S` antitone. -/
theorem exists_zero_one_two_rowSum_colSum_iff {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, 0 ≤ S j) (hRS : ∑ i, R i = ∑ j, S j) (hAnt : Antitone S) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ,
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 2) ∧ A.rowSum = R ∧ A.colSum = S) ↔
      ∀ k : Fin n,
        (∑ j : Fin n with j ≤ k, S j) ≤ ∑ i : Fin m, min (R i) (2 * ((k.1 : ℤ) + 1)) := by
  simpa [hRS, Nat.cast_add, Nat.cast_one] using
    exists_int_icc_zero_rowSum_colSum_iff_of_antitone 2 hR hS hAnt
private lemma card_filter_fin_le_eq {n : ℕ} (k : Fin n) :
    (univ.filter fun j : Fin n ↦ j ≤ k).card = k.1 + 1 := by
  have hbij : (univ.filter fun j : Fin n ↦ j ≤ k) = univ.map (Fin.castLEEmb k.2) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply, Fin.le_def]
    exact ⟨fun hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, rfl⟩,
      fun ⟨l, hl⟩ ↦ hl ▸ Nat.le_of_lt_succ l.2⟩
  rw [hbij, card_map, card_fin]
/-- **Generalized nonemptiness criterion for `(0, ±1)`-matrices (`𝒜^±(R, S) ≠ ∅`)** under
`-n ≤ R i`, `-m ≤ S j`, `∑ R = ∑ S`, and `Antitone S`. -/
theorem exists_isSignValued_rowSum_colSum_iff_of_ge_neg {m n : ℕ}
    {R : Fin m → ℤ} {S : Fin n → ℤ} (hR : ∀ i, -(n : ℤ) ≤ R i) (hS : ∀ j, -(m : ℤ) ≤ S j)
    (hRS : ∑ i, R i = ∑ j, S j) (hAnt : Antitone S) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ, (IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S) ↔
      ∀ k : Fin n, (∑ j : Fin n with j ≤ k, S j) ≤
        (∑ i : Fin m, min (R i + n) (2 * ((k.1 : ℤ) + 1))) - ((k.1 : ℤ) + 1) * m := by
  have hequiv : (∃ A : Matrix (Fin m) (Fin n) ℤ, (IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S) ↔
      ∃ B : Matrix (Fin m) (Fin n) ℤ, (∀ i j, 0 ≤ B i j ∧ B i j ≤ 2) ∧
        B.rowSum = (fun i ↦ R i + n) ∧ B.colSum = (fun j ↦ S j + m) :=
    ⟨fun ⟨A, h⟩ ↦ ⟨(signMatrixEquivZeroOneTwo R S ⟨A, h⟩).1,
        (signMatrixEquivZeroOneTwo R S ⟨A, h⟩).2⟩,
      fun ⟨B, h⟩ ↦ ⟨((signMatrixEquivZeroOneTwo R S).symm ⟨B, h⟩).1,
        ((signMatrixEquivZeroOneTwo R S).symm ⟨B, h⟩).2⟩⟩
  have hR' : ∀ i, 0 ≤ R i + (n : ℤ) := fun i ↦ by have := hR i; omega
  have hS' : ∀ j, 0 ≤ S j + (m : ℤ) := fun j ↦ by have := hS j; omega
  have hRS' : (∑ i : Fin m, (R i + (n : ℤ))) = ∑ j : Fin n, (S j + (m : ℤ)) := by
    simp only [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, hRS]; ring
  have hAnt' : Antitone (fun j : Fin n ↦ S j + (m : ℤ)) := fun j₁ j₂ hle ↦ by
    dsimp only; have := hAnt hle; omega
  rw [hequiv, exists_zero_one_two_rowSum_colSum_iff hR' hS' hRS' hAnt']
  refine forall_congr' fun k ↦ ?_
  rw [sum_add_distrib, sum_const, card_filter_fin_le_eq k, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, le_sub_iff_add_le]
/-- **Nonemptiness criterion for `(0, ±1)`-matrices** for nonnegative `R, S` with `∑ R = ∑ S` and
`Antitone S`. -/
theorem exists_isSignValued_rowSum_colSum_iff {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, 0 ≤ S j) (hRS : ∑ i, R i = ∑ j, S j) (hAnt : Antitone S) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ, (IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S) ↔
      ∀ k : Fin n, (∑ j : Fin n with j ≤ k, S j) ≤
        (∑ i : Fin m, min (R i + n) (2 * ((k.1 : ℤ) + 1))) - ((k.1 : ℤ) + 1) * m :=
  exists_isSignValued_rowSum_colSum_iff_of_ge_neg
    (fun i ↦ by have := hR i; omega) (fun j ↦ by have := hS j; omega) hRS hAnt
/-- Concrete `2 × 2` `(0, ±1)`-matrix `![![1, 1], ![1, -1]]` realizing `R = S = ![2, 0]`. -/
def exThreeFiveMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![1, -1]]
/-- For `m = n = 2` and `R = S = ![2, 0]`, `exThreeFiveMatrix ∈ 𝒜^±(R, S)` while `𝒜(R, S) = ∅`. -/
theorem exThreeFive_isSignValued_and_not_exists_isZeroOneValued :
    (IsSignValued exThreeFiveMatrix) ∧
      exThreeFiveMatrix.rowSum = ![2, 0] ∧ exThreeFiveMatrix.colSum = ![2, 0] ∧
      (∀ k : Fin 2,
        (∑ j : Fin 2 with j ≤ k, (![2, 0] : Fin 2 → ℤ) j) ≤
          (∑ i : Fin 2, min ((![2, 0] : Fin 2 → ℤ) i + 2) (2 * ((k.1 : ℤ) + 1))) -
            ((k.1 : ℤ) + 1) * 2) ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
        A.IsZeroOneValued ∧ A.rowSum = ![2, 0] ∧ A.colSum = ![2, 0] := by
  refine ⟨by decide, by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide,
    fun k ↦ by fin_cases k <;> decide, ?_⟩
  rintro ⟨A, hA01, hrA, hcA⟩
  have hr0 : A 0 0 + A 0 1 = 2 := by
    have := congr_fun hrA 0; rw [rowSum_apply, Fin.sum_univ_two] at this; exact this
  have hr1 : A 1 0 + A 1 1 = 0 := by
    have := congr_fun hrA 1; rw [rowSum_apply, Fin.sum_univ_two] at this; exact this
  have hc0 : A 0 0 + A 1 0 = 2 := by
    have := congr_fun hcA 0; rw [colSum_apply, Fin.sum_univ_two] at this; exact this
  have h := (isZeroOneValued_int_iff_icc A).mp hA01
  have := h 0 0; have := h 0 1; have := h 1 0; have := h 1 1; omega

/-- **Anstee's `{0, 1, 2}`-Interchange Lemma (reflexive-transitive closure form)**. -/
theorem reflTransGen_isBoxInterchangeStep_zero_two {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 2) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 2)
    (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum) :
    ReflTransGen (IsBoxInterchangeStep 0 2) A B :=
  reflTransGen_isBoxInterchangeStep hA hB hR hS
/-- **Anstee's `{0, 1, 2}`-Interchange Lemma (explicit sequence form)**: any two
`{0, 1, 2}`-matrices with equal line sums are connected by `{0, 1, 2}`-preserving interchanges. -/
theorem exists_zero_one_two_interchange_seq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 2) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 2)
    (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin m) (Fin n) ℤ),
      seq 0 = A ∧ seq (Fin.last k) = B ∧
        (∀ t, (∀ i j, 0 ≤ seq t i j ∧ seq t i j ≤ 2) ∧
          (seq t).rowSum = A.rowSum ∧ (seq t).colSum = A.colSum) ∧
        ∀ t : Fin k, IsInterchangeStep (seq t.castSucc) (seq t.succ) := by
  obtain ⟨k, seq, h0, hlast, hbox, hst⟩ := exists_interchange_seq_of_nonneg_le (p := 2) hA hB hR hS
  have hsums : ∀ t : Fin (k + 1),
      (seq t).rowSum = A.rowSum ∧ (seq t).colSum = A.colSum := fun t ↦ by
    induction t using Fin.induction with
    | zero => rw [h0]; exact ⟨rfl, rfl⟩
    | succ s ih => exact ⟨(hst s).rowSum_eq.symm.trans ih.1, (hst s).colSum_eq.symm.trans ih.2⟩
  exact ⟨k, seq, h0, hlast, fun t ↦ ⟨hbox t, (hsums t).1, (hsums t).2⟩, hst⟩
/-- **`(0, ±1)`-Interchange Connectivity (`𝒜^±(R, S)`)**: any two `(0, ±1)`-matrices with equal row
and column sums are connected by a sequence of `(0, ±1)`-matrices via `2 × 2` interchanges. -/
theorem exists_isSignValued_interchange_seq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignValued A)) (hB : (IsSignValued B))
    (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin m) (Fin n) ℤ),
      seq 0 = A ∧ seq (Fin.last k) = B ∧
        (∀ t, (IsSignValued (seq t)) ∧ (seq t).rowSum = A.rowSum ∧ (seq t).colSum = A.colSum) ∧
        ∀ t : Fin k, IsInterchangeStep (seq t.castSucc) (seq t.succ) := by
  obtain ⟨k, M, hM0, hMk, hMprop, hMstep⟩ := exists_zero_one_two_interchange_seq
    ((isSignValued_iff_icc_add_allOnesIntMatrix A).mp hA)
    ((isSignValued_iff_icc_add_allOnesIntMatrix B).mp hB) (by simp [hR]) (by simp [hS])
  let seq : Fin (k + 1) → Matrix (Fin m) (Fin n) ℤ := fun t ↦ M t - allOnesIntMatrix m n
  have hseq_add : ∀ t, seq t + allOnesIntMatrix m n = M t := fun t ↦ sub_add_cancel _ _
  refine ⟨k, seq, by simp [seq, hM0], by simp [seq, hMk], fun t ↦ ⟨?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · exact (isSignValued_iff_icc_add_allOnesIntMatrix (seq t)).mpr
      (by rw [hseq_add t]; exact (hMprop t).1)
  · ext i; have hi := congr_fun (hMprop t).2.1 i
    rw [← hseq_add t, rowSum_add] at hi; simp only [rowSum_add, Pi.add_apply] at hi; omega
  · ext j; have hj := congr_fun (hMprop t).2.2 j
    rw [← hseq_add t, colSum_add] at hj; simp only [colSum_add, Pi.add_apply] at hj; omega
  · rw [← isInterchangeStep_add_right_iff _ _ (allOnesIntMatrix m n), hseq_add, hseq_add]
    exact hMstep t

/-- If a single interchange from a `{0, 1}`-matrix `A` yields a `(0, ±1)`-matrix `B` with a `-1`,
then `A` contains a `2 × 2` submatrix summing to at most `1`. -/
theorem exists_submatrix_sum_le_one_of_isZeroOneValued_interchange_neg_one {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℤ} (hA : A.IsZeroOneValued) (hB : (IsSignValued B))
    (hstep : IsInterchangeStep A B) (hneg : ∃ p q, B p q = -1) :
    ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      A i₁ j₁ + A i₁ j₂ + A i₂ j₁ + A i₂ j₂ ≤ 1 := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩ := hstep
  obtain ⟨p, q, hpq⟩ := hneg
  have h01 := (isZeroOneValued_int_iff_icc A).mp hA
  have hB_icc := (isSignValued_int_iff_icc _).mp hB
  have h11 := (hB_icc i₁ j₁).2; have h22 := (hB_icc i₂ j₂).2
  rw [Matrix.add_apply, interchangeDelta_apply_fst_fst hi hj] at h11
  rw [Matrix.add_apply, interchangeDelta_apply_snd_snd hi hj] at h22
  have hA11 : A i₁ j₁ = 0 := by have := (h01 i₁ j₁).1; omega
  have hA22 : A i₂ j₂ = 0 := by have := (h01 i₂ j₂).1; omega
  have hpq01 := h01 p q; have h12 := h01 i₁ j₂; have h21 := h01 i₂ j₁
  refine ⟨i₁, i₂, j₁, j₂, hi, hj, ?_⟩
  rcases delta_cases hi hj p q with
    ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨-, hd⟩ <;>
    (rw [Matrix.add_apply, hd] at hpq; omega)

/-- Concrete `3 × 3` witness creating a `-1` from a `2 × 2` submatrix with a single `1`. -/
theorem exThreeSevenSubmatrixWitness :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
    let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 1, -1], ![0, 0, 1], ![1, 0, 1]]
    A.IsZeroOneValued ∧ (IsSignValued B) ∧ B = A + interchangeDelta 0 1 1 2 ∧
      IsInterchangeStep A B ∧ B 0 2 = -1 := by
  have hBA : (Matrix.of ![![1, 1, -1], ![0, 0, 1], ![1, 0, 1]] : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]] + interchangeDelta 0 1 1 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact ⟨by decide, by decide, hBA, ⟨0, 1, 1, 2, by decide, by decide, hBA⟩, rfl⟩

/-- Every `n × n` `(0, ±1)`-matrix with unit row and column sums can be transformed into any `n × n`
permutation matrix `P` by `(0, ±1)`-interchanges. -/
theorem exists_isSignValued_interchange_seq_to_permMatrix {n : ℕ}
    {A P : Matrix (Fin n) (Fin n) ℤ} (hA : (IsSignValued A))
    (hrow : ∀ i, A.rowSum i = 1) (hcol : ∀ j, A.colSum j = 1) (hP : P.IsPermutationMatrix) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin n) (Fin n) ℤ),
      seq 0 = A ∧ seq (Fin.last k) = P ∧
        (∀ t, (IsSignValued (seq t)) ∧ (∀ i, (seq t).rowSum i = 1) ∧ ∀ j, (seq t).colSum j = 1) ∧
        ∀ t : Fin k, IsInterchangeStep (seq t.castSucc) (seq t.succ) := by
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
  have hP_row : A.rowSum = (σ.permMatrix ℤ).rowSum := by
    ext i; rw [hrow i, rowSum_apply, sum_eq_single (σ i) (fun _ _ h ↦ by simp [h.symm]) (by simp)]
    simp
  have hP_col : A.colSum = (σ.permMatrix ℤ).colSum := by
    ext j; rw [hcol j, colSum_apply, sum_eq_single (σ.symm j)
      (fun i _ h ↦ by simp [show σ i ≠ j from fun h' ↦ h (σ.symm_apply_eq.mpr h'.symm).symm])
      (by simp)]
    simp
  obtain ⟨k, seq, h0, hlast, hprop, hst⟩ := exists_isSignValued_interchange_seq hA
    (isSignValued_of_isZeroOneValued (isZeroOneValued_permMatrix σ)) hP_row hP_col
  exact ⟨k, seq, h0, hlast,
    fun t ↦ ⟨(hprop t).1, fun i ↦ by rw [(hprop t).2.1, hrow i],
      fun j ↦ by rw [(hprop t).2.2, hcol j]⟩, hst⟩

/-- Initial `5 × 5` `(0, ±1)`-matrix with unit row and column sums. -/
def exThreeEightM0 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![![1, 0, -1, 1, 0], ![-1, 1, 1, 0, 0], ![-1, 1, 1, -1, 1],
    ![1, 0, -1, 1, 0], ![1, -1, 1, 0, 0]]
/-- Terminal `5 × 5` permutation matrix reached at the end of the four-step reduction. -/
def exThreeEightM4 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1], ![0, 0, 1, 0, 0]]
/-- Explicit five-matrix `(0, ±1)`-interchange trajectory from `exThreeEightM0` to
`exThreeEightM4`. -/
def exThreeEightSeq : Fin 5 → Matrix (Fin 5) (Fin 5) ℤ :=
  ![exThreeEightM0,
    Matrix.of ![![1, 0, 0, 0, 0], ![-1, 1, 0, 1, 0], ![-1, 1, 1, -1, 1],
      ![1, 0, -1, 1, 0], ![1, -1, 1, 0, 0]],
    Matrix.of ![![1, 0, 0, 0, 0], ![-1, 1, 0, 1, 0], ![-1, 1, 1, 0, 0],
      ![1, 0, -1, 0, 1], ![1, -1, 1, 0, 0]],
    Matrix.of ![![1, 0, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1], ![1, -1, 1, 0, 0]],
    exThreeEightM4]

/-- Verification of the explicit four-step `5 × 5` `(0, ±1)`-interchange reduction from
`exThreeEightM0` to the permutation matrix `exThreeEightM4`. -/
theorem exThreeEight_interchange_chain :
    exThreeEightSeq 0 = exThreeEightM0 ∧ exThreeEightSeq 4 = exThreeEightM4 ∧
    (∀ t : Fin 5, (IsSignValued (exThreeEightSeq t)) ∧
      (∀ i, (exThreeEightSeq t).rowSum i = 1) ∧ ∀ j, (exThreeEightSeq t).colSum j = 1) ∧
    (∀ s : Fin 4, IsInterchangeStep (exThreeEightSeq s.castSucc) (exThreeEightSeq s.succ)) ∧
    exThreeEightM0 0 2 = -1 ∧ exThreeEightM4.IsPermutationMatrix := by
  let σ : Equiv.Perm (Fin 5) :=
    { toFun := ![0, 3, 1, 4, 2], invFun := ![0, 2, 4, 1, 3],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨rfl, rfl, fun t ↦ ?_, fun s ↦ ?_, rfl, (isPermutationMatrix_def exThreeEightM4).mpr
    ⟨σ, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩⟩
  · fin_cases t <;>
      exact ⟨by decide, fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide⟩
  · fin_cases s
    · exact ⟨0, 1, 2, 3, by decide, by decide, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
    · exact ⟨2, 3, 3, 4, by decide, by decide, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
    · exact ⟨2, 3, 0, 2, by decide, by decide, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
    · exact ⟨1, 4, 0, 1, by decide, by decide, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩

end SignValuedInterchange

/-! ### 4. Equality of `(0, 1)` and `(0, ±1)` realization classes: errata and repair -/

section EqualARS

/-- The zero-block line-sum parameterization of `R : Fin m → ℤ` and `S : Fin n → ℤ` with block
counts `(k, l)`. -/
def IsZeroBlockLineSumParam {m n : ℕ} (R : Fin m → ℤ) (S : Fin n → ℤ) (k l : ℕ) : Prop :=
  ∃ (m₁ m₂ m₃ n₁ n₂ n₃ : ℕ) (pRow : Fin k → ℕ) (pCol : Fin l → ℕ),
    (∀ a, 2 ≤ pRow a) ∧ (∀ b, 2 ≤ pCol b) ∧ m = m₁ + m₂ + m₃ ∧ n = n₁ + n₂ + n₃ ∧
    k + (∑ b, pCol b) = m₃ ∧ l + (∑ a, pRow a) = n₃ ∧
    (List.ofFn R : Multiset ℤ) = Multiset.replicate m₁ (n : ℤ) +
      Multiset.replicate (m₂ + m₃ - k) ((n : ℤ) - 1) +
      (List.ofFn (fun a ↦ (n : ℤ) - (pRow a : ℤ)) : Multiset ℤ) ∧
    (List.ofFn S : Multiset ℤ) = Multiset.replicate n₁ (m : ℤ) +
      Multiset.replicate (n₂ + n₃ - l) ((m : ℤ) - 1) +
      (List.ofFn (fun b ↦ (m : ℤ) - (pCol b : ℤ)) : Multiset ℤ)
theorem isZeroBlockLineSumParam_def {m n : ℕ} (R : Fin m → ℤ) (S : Fin n → ℤ) (k l : ℕ) :
    IsZeroBlockLineSumParam R S k l ↔
      ∃ (m₁ m₂ m₃ n₁ n₂ n₃ : ℕ) (pRow : Fin k → ℕ) (pCol : Fin l → ℕ),
        (∀ a, 2 ≤ pRow a) ∧ (∀ b, 2 ≤ pCol b) ∧ m = m₁ + m₂ + m₃ ∧ n = n₁ + n₂ + n₃ ∧
        k + (∑ b, pCol b) = m₃ ∧ l + (∑ a, pRow a) = n₃ ∧
        (List.ofFn R : Multiset ℤ) = Multiset.replicate m₁ (n : ℤ) +
          Multiset.replicate (m₂ + m₃ - k) ((n : ℤ) - 1) +
          (List.ofFn (fun a ↦ (n : ℤ) - (pRow a : ℤ)) : Multiset ℤ) ∧
        (List.ofFn S : Multiset ℤ) = Multiset.replicate n₁ (m : ℤ) +
          Multiset.replicate (n₂ + n₃ - l) ((m : ℤ) - 1) +
          (List.ofFn (fun b ↦ (m : ℤ) - (pCol b : ℤ)) : Multiset ℤ) := Iff.rfl
@[simp, grind =] theorem isZeroBlockLineSumParam_iff {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    {k l : ℕ} : IsZeroBlockLineSumParam R S k l ↔
      ∃ (m₁ m₂ m₃ n₁ n₂ n₃ : ℕ) (pRow : Fin k → ℕ) (pCol : Fin l → ℕ),
        (∀ a, 2 ≤ pRow a) ∧ (∀ b, 2 ≤ pCol b) ∧ m = m₁ + m₂ + m₃ ∧ n = n₁ + n₂ + n₃ ∧
        k + (∑ b, pCol b) = m₃ ∧ l + (∑ a, pRow a) = n₃ ∧
        (List.ofFn R : Multiset ℤ) = Multiset.replicate m₁ (n : ℤ) +
          Multiset.replicate (m₂ + m₃ - k) ((n : ℤ) - 1) +
          (List.ofFn (fun a ↦ (n : ℤ) - (pRow a : ℤ)) : Multiset ℤ) ∧
        (List.ofFn S : Multiset ℤ) = Multiset.replicate n₁ (m : ℤ) +
          Multiset.replicate (n₂ + n₃ - l) ((m : ℤ) - 1) +
          (List.ofFn (fun b ↦ (m : ℤ) - (pCol b : ℤ)) : Multiset ℤ) := Iff.rfl

/-- Row-column transposition symmetry of `IsZeroBlockLineSumParam`. -/
theorem IsZeroBlockLineSumParam.symm {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ} {k l : ℕ}
    (h : IsZeroBlockLineSumParam R S k l) : IsZeroBlockLineSumParam S R l k := by
  rcases h with ⟨m₁, m₂, m₃, n₁, n₂, n₃, pRow, pCol, hpR, hpC, hm, hn, hm₃, hn₃, hMR, hMS⟩
  exact ⟨n₁, n₂, n₃, m₁, m₂, m₃, pCol, pRow, hpC, hpR, hn, hm, hn₃, hm₃, hMS, hMR⟩

/-- Equivalence of `IsZeroBlockLineSumParam R S k l` under swapping `(R, k)` and `(S, l)`. -/
theorem isZeroBlockLineSumParam_comm {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ} {k l : ℕ} :
    IsZeroBlockLineSumParam R S k l ↔ IsZeroBlockLineSumParam S R l k := ⟨.symm, .symm⟩
/-- `{0, 1}`-matrix `![![1, 1, 0], ![1, 1, 0], ![0, 0, 1]]` realizing `R = S = ![2, 2, 1]`. -/
def errataThreeNineZeroOne3x3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 1, 0], ![1, 1, 0], ![0, 0, 1]]
/-- `(0, ±1)`-matrix `![![1, 0, 1], ![0, 1, 1], ![1, 1, -1]]` realizing `R = S = ![2, 2, 1]`. -/
def errataThreeNineSign3x3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 0, 1], ![0, 1, 1], ![1, 1, -1]]
/-- On `3 × 3`, `R = S = ![2, 2, 1]` admits the `{0, 1}`-realization `errataThreeNineZeroOne3x3`
and satisfies `IsZeroBlockLineSumParam R S 1 1`, yet `errataThreeNineSign3x3` realizes `(R, S)` in
`{-1, 0, 1}` with entry `-1` at `(2, 2)`. -/
theorem errata_disproof_thm39_reverse_3x3 :
    let R : Fin 3 → ℤ := ![2, 2, 1]
    let S : Fin 3 → ℤ := ![2, 2, 1]
    (errataThreeNineZeroOne3x3.IsZeroOneValued ∧
      errataThreeNineZeroOne3x3.rowSum = R ∧ errataThreeNineZeroOne3x3.colSum = S) ∧
    IsZeroBlockLineSumParam R S 1 1 ∧ (IsSignValued errataThreeNineSign3x3) ∧
    errataThreeNineSign3x3.rowSum = R ∧ errataThreeNineSign3x3.colSum = S ∧
    errataThreeNineSign3x3 2 2 = -1 ∧ ¬ errataThreeNineSign3x3.IsZeroOneValued := by
  refine ⟨⟨by decide, by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩, ?_,
    by decide, by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide, rfl, by decide⟩
  exact ⟨0, 0, 3, 0, 0, 3, ![2], ![2], fun a ↦ by fin_cases a; decide,
    fun b ↦ by fin_cases b; decide, rfl, rfl, by decide, by decide, rfl, rfl⟩
/-- Nonemptiness of `𝒜(R, S)` together with `∃ k l, IsZeroBlockLineSumParam R S k l` does not
imply `𝒜^±(R, S) = 𝒜(R, S)` when both `k` and `l` are positive. -/
theorem not_forall_signValued_eq_zeroOneValued_of_isZeroBlockLineSumParam :
    ¬ ∀ (m n : ℕ) (R : Fin m → ℤ) (S : Fin n → ℤ),
      (∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) →
      (∃ k l, IsZeroBlockLineSumParam R S k l) →
      ∀ B : Matrix (Fin m) (Fin n) ℤ,
        ((IsSignValued B) ∧ B.rowSum = R ∧ B.colSum = S) ↔
          (B.IsZeroOneValued ∧ B.rowSum = R ∧ B.colSum = S) := by
  intro hall
  obtain ⟨hA, hparam, hBsv, hBr, hBc, -, hnot01⟩ := errata_disproof_thm39_reverse_3x3
  exact hnot01 ((hall 3 3 ![2, 2, 1] ![2, 2, 1] ⟨errataThreeNineZeroOne3x3, hA⟩
    ⟨1, 1, hparam⟩ errataThreeNineSign3x3).mp ⟨hBsv, hBr, hBc⟩).1
/-- The `6 × 8` `{0, 1}`-matrix with row sums `![8, 7, 7, 5, 7, 7]` and column sums
`![6, 6, 5, 5, 5, 5, 5, 4]`. -/
def exThreeTenMatrix : Matrix (Fin 6) (Fin 8) ℤ :=
  Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 0, 1, 1, 1, 1, 1],
    ![1, 1, 1, 0, 1, 1, 1, 1], ![1, 1, 1, 1, 0, 0, 0, 1],
    ![1, 1, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1, 0]]
/-- Concrete `6 × 8` `(0, ±1)`-matrix with row sums `![8, 7, 7, 5, 7, 7]`, column sums
`![6, 6, 5, 5, 5, 5, 5, 4]`, and entry `-1` at `(3, 7)`. -/
def exThreeTenCounterexample : Matrix (Fin 6) (Fin 8) ℤ :=
  Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 0, 1, 1, 1, 1, 1],
    ![1, 1, 1, 0, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 0, -1],
    ![1, 1, 1, 1, 0, 1, 1, 1], ![1, 1, 1, 1, 1, 0, 1, 1]]
/-- On `6 × 8` with `R = ![8, 7, 7, 5, 7, 7]` and `S = ![6, 6, 5, 5, 5, 5, 5, 4]`,
`exThreeTenMatrix` realizes `(R, S)` in `{0, 1}` and `IsZeroBlockLineSumParam R S 1 1` holds, yet
`exThreeTenCounterexample` realizes `(R, S)` in `{-1, 0, 1}` with entry `-1` at `(3, 7)`. -/
theorem errata_disproof_ex310_6x8 :
    let R : Fin 6 → ℤ := ![8, 7, 7, 5, 7, 7]
    let S : Fin 8 → ℤ := ![6, 6, 5, 5, 5, 5, 5, 4]
    (exThreeTenMatrix.IsZeroOneValued ∧
      exThreeTenMatrix.rowSum = R ∧ exThreeTenMatrix.colSum = S) ∧
    IsZeroBlockLineSumParam R S 1 1 ∧ (IsSignValued exThreeTenCounterexample) ∧
    exThreeTenCounterexample.rowSum = R ∧ exThreeTenCounterexample.colSum = S ∧
    exThreeTenCounterexample 3 7 = -1 ∧ ¬ exThreeTenCounterexample.IsZeroOneValued := by
  have hnot01 : ¬ exThreeTenCounterexample.IsZeroOneValued := fun h ↦ by
    have h37 := isZeroOneValued_iff.mp h 3 7
    change (-1 : ℤ) = 0 ∨ (-1 : ℤ) = 1 at h37; omega
  have hMR : (List.ofFn (![8, 7, 7, 5, 7, 7] : Fin 6 → ℤ) : Multiset ℤ) =
      Multiset.replicate 1 8 + Multiset.replicate (2 + 3 - 1) (8 - 1) +
        (List.ofFn (fun a : Fin 1 ↦ 8 - (![3] a : ℤ)) : Multiset ℤ) := by
    change (([8, 7, 7, 5, 7, 7] : List ℤ) : Multiset ℤ) =
      (([8, 7, 7, 7, 7, 5] : List ℤ) : Multiset ℤ)
    exact Multiset.coe_eq_coe.mpr (List.Perm.cons (8 : ℤ) (List.Perm.cons (7 : ℤ)
      (List.Perm.cons (7 : ℤ) ((List.Perm.swap (7 : ℤ) (5 : ℤ) [(7 : ℤ)]).trans
        (List.Perm.cons (7 : ℤ) (List.Perm.swap (7 : ℤ) (5 : ℤ) []))))))
  refine ⟨⟨isZeroOneValued_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩,
    ⟨1, 2, 3, 2, 2, 4, ![3], ![2], fun a ↦ by fin_cases a; decide,
      fun b ↦ by fin_cases b; decide, rfl, rfl, by decide, by decide, hMR, rfl⟩,
    isSignValued_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide, rfl, hnot01⟩
private lemma isZeroOneValued_of_isSignValued_of_rowSum_ge {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : (IsSignValued A))
    (hrow : ∀ i : Fin m, (n : ℤ) - 1 ≤ A.rowSum i) : A.IsZeroOneValued := by
  refine isZeroOneValued_iff.mpr fun i₀ j₀ ↦ ?_
  rcases hA i₀ j₀ with hm1 | h0 | h1
  · exfalso; have hi := hrow i₀
    rw [rowSum_apply, ← add_sum_erase univ (fun j ↦ A i₀ j) (mem_univ j₀), hm1] at hi
    have hrest : ∑ j ∈ univ.erase j₀, A i₀ j ≤ ((univ.erase j₀).card : ℤ) :=
      calc ∑ j ∈ univ.erase j₀, A i₀ j ≤ ∑ _j ∈ univ.erase j₀, (1 : ℤ) :=
            sum_le_sum fun j _ ↦ ((isSignValued_int_iff_icc A).mp hA i₀ j).2
        _ = ((univ.erase j₀).card : ℤ) := by simp
    rw [card_erase_of_mem (mem_univ j₀), card_fin, Nat.cast_sub j₀.pos, Nat.cast_one] at hrest
    omega
  · exact Or.inl h0
  · exact Or.inr h1
/-- Unconditional sufficiency of the line-sum lower bound for `𝒜^±(R, S) = 𝒜(R, S)`. -/
theorem signValued_iff_zeroOneValued_of_lineSum_ge {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hge : (∀ i : Fin m, (n : ℤ) - 1 ≤ R i) ∨ ∀ j : Fin n, (m : ℤ) - 1 ≤ S j)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    ((IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S) ↔
      (A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) := by
  refine ⟨fun ⟨hA, hR, hS⟩ ↦ ⟨?_, hR, hS⟩,
    fun ⟨hA, hR, hS⟩ ↦ ⟨isSignValued_of_isZeroOneValued hA, hR, hS⟩⟩
  rcases hge with hrow | hcol
  · exact isZeroOneValued_of_isSignValued_of_rowSum_ge hA (hR.symm ▸ hrow)
  · have hAT := isZeroOneValued_of_isSignValued_of_rowSum_ge hA.transpose
      (by simpa [rowSum_transpose, hS] using hcol)
    exact isZeroOneValued_iff.mpr fun i j ↦ isZeroOneValued_iff.mp hAT j i
/-- `IsZeroBlockLineSumParam R S k l` with `k = 0 ∨ l = 0` implies the line-sum lower bound. -/
theorem lineSum_ge_of_zero_or_isZeroBlockLineSumParam {m n : ℕ}
    {R : Fin m → ℤ} {S : Fin n → ℤ} {k l : ℕ}
    (hkl : k = 0 ∨ l = 0) (hparam : IsZeroBlockLineSumParam R S k l) :
    (∀ i : Fin m, (n : ℤ) - 1 ≤ R i) ∨ ∀ j : Fin n, (m : ℤ) - 1 ≤ S j := by
  rcases hparam with ⟨m₁, m₂, m₃, n₁, n₂, n₃, pRow, pCol, -, -, -, -, -, -, hMR, hMS⟩
  rcases hkl with rfl | rfl
  · refine Or.inl fun i ↦ ?_
    have hmem : R i ∈ (List.ofFn R : Multiset ℤ) :=
      Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [hMR] at hmem
    simp only [List.ofFn_zero, Multiset.coe_nil, add_zero, Multiset.mem_add,
      Multiset.mem_replicate] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · refine Or.inr fun j ↦ ?_
    have hmem : S j ∈ (List.ofFn S : Multiset ℤ) :=
      Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [hMS] at hmem
    simp only [List.ofFn_zero, Multiset.coe_nil, add_zero, Multiset.mem_add,
      Multiset.mem_replicate] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private lemma exists_two_zeros_of_sum_le_sub_two {N : ℕ} {v : Fin N → ℤ}
    (hv : ∀ x, v x = 0 ∨ v x = 1) (hsum : ∑ x, v x ≤ (N : ℤ) - 2) :
    ∃ x₁ x₂ : Fin N, x₁ ≠ x₂ ∧ v x₁ = 0 ∧ v x₂ = 0 := by
  have hpt : ∀ x : Fin N, v x = 1 - if v x = 0 then (1 : ℤ) else 0 := fun x ↦ by
    rcases hv x with h | h <;> simp [h]
  have h1 : ∑ x : Fin N, v x = (N : ℤ) - ((univ.filter fun x : Fin N ↦ v x = 0).card : ℤ) := by
    rw [sum_congr rfl fun x _ ↦ hpt x, sum_sub_distrib]; simp
  obtain ⟨x₁, x₂, hx₁, hx₂, hne⟩ :=
    one_lt_card_iff.mp (show 1 < (univ.filter fun x : Fin N ↦ v x = 0).card by omega)
  exact ⟨x₁, x₂, hne, (mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2⟩

private lemma icc_add_interchangeDelta {m n : ℕ} {ℓ u : ℤ} {A : Matrix (Fin m) (Fin n) ℤ}
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (hA : ∀ i j, ℓ ≤ A i j ∧ A i j ≤ u)
    (h11 : A i₁ j₁ < u) (h12 : ℓ < A i₁ j₂) (h21 : ℓ < A i₂ j₁) (h22 : A i₂ j₂ < u) :
    ∀ i j, ℓ ≤ (A + interchangeDelta i₁ i₂ j₁ j₂) i j ∧
      (A + interchangeDelta i₁ i₂ j₁ j₂) i j ≤ u := fun p q ↦ by
  have hpq := hA p q; have := hA i₁ j₁; have := hA i₁ j₂; have := hA i₂ j₁; have := hA i₂ j₂
  rcases delta_cases hi hj p q with
    ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨-, hd⟩ <;>
    (rw [Matrix.add_apply, hd]; omega)

private lemma exists_signValued_neg_one_of_corner_zeros {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.IsZeroOneValued)
    {i₀ i' : Fin m} {j₀ j' : Fin n} (hi : i' ≠ i₀) (hj : j₀ ≠ j')
    (h00 : A i₀ j₀ = 0) (h01 : A i₀ j' = 0) (h10 : A i' j₀ = 0) :
    let B := A + interchangeDelta i' i₀ j₀ j'
    (IsSignValued B) ∧ B.rowSum = A.rowSum ∧ B.colSum = A.colSum ∧ ¬ B.IsZeroOneValued := by
  intro B
  have hstep : IsInterchangeStep A B := ⟨i', i₀, j₀, j', hi, hj, rfl⟩
  have h01_icc := (isZeroOneValued_int_iff_icc A).mp hA
  have hB_sv : (IsSignValued B) := (isSignValued_int_iff_icc B).mpr
    (icc_add_interchangeDelta hi hj
      (fun i j ↦ ⟨by have := (h01_icc i j).1; omega, (h01_icc i j).2⟩)
      (by omega) (by have := (h01_icc i' j').1; omega) (by omega) (by omega))
  have hnot01 : ¬ B.IsZeroOneValued := fun hB01 ↦ by
    have hmem := isZeroOneValued_iff.mp hB01 i₀ j₀
    rw [show B i₀ j₀ = A i₀ j₀ + interchangeDelta i' i₀ j₀ j' i₀ j₀ from rfl,
      interchangeDelta_apply_snd_fst hi hj, h00] at hmem; omega
  exact ⟨hB_sv, hstep.rowSum_eq.symm, hstep.colSum_eq.symm, hnot01⟩

/-- If `𝒜(R, S) ≠ ∅` and `𝒜^±(R, S) = 𝒜(R, S)`, then `(∀ i, n - 1 ≤ R i) ∨ (∀ j, m - 1 ≤ S j)`. -/
theorem lineSum_ge_of_signValued_iff_zeroOneValued {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hARS : ∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S)
    (heq : ∀ B : Matrix (Fin m) (Fin n) ℤ,
      ((IsSignValued B) ∧ B.rowSum = R ∧ B.colSum = S) ↔
        (B.IsZeroOneValued ∧ B.rowSum = R ∧ B.colSum = S)) :
    (∀ i : Fin m, (n : ℤ) - 1 ≤ R i) ∨ ∀ j : Fin n, (m : ℤ) - 1 ≤ S j := by
  by_contra! hnot
  obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hnot
  obtain ⟨A, hA01, rfl, rfl⟩ := hARS
  have hA_ent := isZeroOneValued_iff.mp hA01
  obtain ⟨j₁, j₂, hj₁₂, hij₁, hij₂⟩ :=
    exists_two_zeros_of_sum_le_sub_two (fun j ↦ hA_ent i₀ j) (by rw [← rowSum_apply]; omega)
  obtain ⟨i₁, i₂, hi₁₂, hi₁j, hi₂j⟩ :=
    exists_two_zeros_of_sum_le_sub_two (fun i ↦ hA_ent i j₀) (by rw [← colSum_apply]; omega)
  rcases hA_ent i₀ j₀ with h00 | h11
  · obtain ⟨j', hj'ne, hj'0⟩ : ∃ j', j₀ ≠ j' ∧ A i₀ j' = 0 :=
      if h : j₀ = j₁ then ⟨j₂, h ▸ hj₁₂, hij₂⟩ else ⟨j₁, h, hij₁⟩
    obtain ⟨i', hi'ne, hi'0⟩ : ∃ i', i' ≠ i₀ ∧ A i' j₀ = 0 :=
      if h : i₁ = i₀ then ⟨i₂, h ▸ hi₁₂.symm, hi₂j⟩ else ⟨i₁, h, hi₁j⟩
    obtain ⟨hB_sv, hBr, hBc, hBnot⟩ :=
      exists_signValued_neg_one_of_corner_zeros hA01 hi'ne hj'ne h00 hj'0 hi'0
    exact hBnot ((heq _).mp ⟨hB_sv, hBr, hBc⟩).1
  · have hj₁_ne : j₁ ≠ j₀ := fun h ↦ by rw [h, h11] at hij₁; exact one_ne_zero hij₁
    have hj₂_ne : j₀ ≠ j₂ := fun h ↦ by rw [← h, h11] at hij₂; exact one_ne_zero hij₂
    have hi₁_ne : i₀ ≠ i₁ := fun h ↦ by rw [← h, h11] at hi₁j; exact one_ne_zero hi₁j
    have hi₂_ne : i₂ ≠ i₀ := fun h ↦ by rw [h, h11] at hi₂j; exact one_ne_zero hi₂j
    rcases hA_ent i₁ j₁ with h11_zero | h11_one
    · obtain ⟨hB_sv, hBr, hBc, hBnot⟩ :=
        exists_signValued_neg_one_of_corner_zeros hA01 hi₁_ne hj₁_ne h11_zero hi₁j hij₁
      exact hBnot ((heq _).mp ⟨hB_sv, hBr, hBc⟩).1
    · let A' := A + interchangeDelta i₀ i₁ j₁ j₀
      have hstep' : IsInterchangeStep A A' := ⟨i₀, i₁, j₁, j₀, hi₁_ne, hj₁_ne, rfl⟩
      have hA'_01 : A'.IsZeroOneValued := (isZeroOneValued_int_iff_icc A').mpr
        (icc_add_interchangeDelta hi₁_ne hj₁_ne ((isZeroOneValued_int_iff_icc A).mp hA01)
          (by omega) (by omega) (by omega) (by omega))
      have hA'_00 : A' i₀ j₀ = 0 := by
        change A i₀ j₀ + interchangeDelta i₀ i₁ j₁ j₀ i₀ j₀ = 0
        rw [interchangeDelta_apply_fst_snd hi₁_ne hj₁_ne, h11]; ring
      have hA'_02 : A' i₀ j₂ = 0 := by
        change A i₀ j₂ + interchangeDelta i₀ i₁ j₁ j₀ i₀ j₂ = 0
        rw [interchangeDelta_apply_of_ne_cols _ _ _ hj₁₂.symm hj₂_ne.symm, hij₂]; ring
      have hA'_20 : A' i₂ j₀ = 0 := by
        change A i₂ j₀ + interchangeDelta i₀ i₁ j₁ j₀ i₂ j₀ = 0
        rw [interchangeDelta_apply_of_ne_rows _ _ _ hi₂_ne hi₁₂.symm, hi₂j]; ring
      obtain ⟨hB_sv, hBr, hBc, hBnot⟩ :=
        exists_signValued_neg_one_of_corner_zeros hA'_01 hi₂_ne hj₂_ne hA'_00 hA'_02 hA'_20
      exact hBnot ((heq _).mp ⟨hB_sv, hBr.trans hstep'.rowSum_eq.symm,
        hBc.trans hstep'.colSum_eq.symm⟩).1

private lemma count_coe_ofFn_eq_card_filter {N : ℕ} {α : Type*} [DecidableEq α] (f : Fin N → α)
    (x : α) : (List.ofFn f : Multiset α).count x = (univ.filter fun i : Fin N ↦ f i = x).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, Multiset.count_cons, ih (fun i ↦ f i.succ)]
    simp only [card_filter, Fin.sum_univ_succ]
    by_cases h0 : f 0 = x
    · simp [h0, add_comm]
    · simp [h0, Ne.symm h0, add_comm]

private lemma exists_isZeroBlockLineSumParam_zero_of_rowSum_ge {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.IsZeroOneValued)
    (hrow : ∀ i : Fin m, (n : ℤ) - 1 ≤ A.rowSum i) :
    ∃ l, IsZeroBlockLineSumParam A.rowSum A.colSum 0 l := by
  have h01 := isZeroOneValued_iff.mp hA
  have hpt : ∀ i j, A i j = 1 - if A i j = 0 then (1 : ℤ) else 0 := fun i j ↦ by
    rcases h01 i j with h | h <;> simp [h]
  let zRow : Fin m → ℕ := fun i ↦ (univ.filter fun j : Fin n ↦ A i j = 0).card
  let zCol : Fin n → ℕ := fun j ↦ (univ.filter fun i : Fin m ↦ A i j = 0).card
  have hrow_eq : ∀ i, A.rowSum i = (n : ℤ) - (zRow i : ℤ) := fun i ↦ by
    rw [rowSum_apply, sum_congr rfl fun j _ ↦ hpt i j, sum_sub_distrib]; simp [zRow]
  have hcol_eq : ∀ j, A.colSum j = (m : ℤ) - (zCol j : ℤ) := fun j ↦ by
    rw [colSum_apply, sum_congr rfl fun i _ ↦ hpt i j, sum_sub_distrib]; simp [zCol]
  have hzRow_le : ∀ i, zRow i = 0 ∨ zRow i = 1 := fun i ↦ by
    have hi := hrow i; rw [hrow_eq i] at hi; omega
  let R₀ := univ.filter fun i : Fin m ↦ zRow i = 0
  let R₁ := univ.filter fun i : Fin m ↦ zRow i = 1
  let C₀ := univ.filter fun j : Fin n ↦ zCol j = 0
  let C₁ := univ.filter fun j : Fin n ↦ zCol j = 1
  let C₂ := univ.filter fun j : Fin n ↦ 2 ≤ zCol j
  let e : Fin C₂.card ≃ C₂ := C₂.equivFin.symm
  let pCol : Fin C₂.card → ℕ := fun b ↦ zCol (e b).1
  have hpCol : ∀ b : Fin C₂.card, 2 ≤ pCol b := fun b ↦ (mem_filter.mp (e b).2).2
  have htot_eq : ∑ i : Fin m, zRow i = ∑ j : Fin n, zCol j := by
    simp only [zRow, zCol, card_filter]; exact sum_comm
  have hsum_rows : ∑ i : Fin m, zRow i = R₁.card := by
    have hptR : ∀ i, zRow i = if zRow i = 1 then 1 else 0 := fun i ↦ by
      rcases hzRow_le i with h | h <;> simp [h]
    rw [sum_congr rfl fun i _ ↦ hptR i, ← card_filter]
  have hdisj01 : Disjoint C₀ C₁ := by rw [disjoint_filter]; intro _ _ h0 h1; omega
  have hC₂_compl : C₂ = (C₀ ∪ C₁)ᶜ := by
    ext j; simp only [C₀, C₁, C₂, mem_compl, mem_union, mem_filter, mem_univ, true_and]; omega
  have hn_eq : n = C₀.card + C₁.card + C₂.card := by
    have hc := card_add_card_compl (C₀ ∪ C₁)
    rw [card_union_of_disjoint hdisj01, ← hC₂_compl, Fintype.card_fin] at hc; exact hc.symm
  have hsum_cols : ∑ j : Fin n, zCol j = C₁.card + ∑ b : Fin C₂.card, pCol b := by
    rw [← sum_add_sum_compl (C₀ ∪ C₁) zCol, sum_union hdisj01, ← hC₂_compl]
    have hs0 : ∑ j ∈ C₀, zCol j = 0 := sum_eq_zero fun j hj ↦ (mem_filter.mp hj).2
    have hs1 : ∑ j ∈ C₁, zCol j = C₁.card := by
      calc ∑ j ∈ C₁, zCol j = ∑ _j ∈ C₁, 1 := sum_congr rfl fun j hj ↦ (mem_filter.mp hj).2
        _ = C₁.card := by simp
    rw [hs0, hs1, zero_add, ← sum_coe_sort C₂, ← Equiv.sum_comp e (fun x : C₂ ↦ zCol x.1)]
  have hR₁_compl : R₁ = R₀ᶜ := by
    ext i; simp only [R₀, R₁, mem_compl, mem_filter, mem_univ, true_and]
    rcases hzRow_le i with h | h <;> omega
  have hm_card : m = R₀.card + R₁.card := by
    have hr := card_add_card_compl R₀; rw [← hR₁_compl, Fintype.card_fin] at hr; exact hr.symm
  have hR₁_eq : R₁.card = C₁.card + ∑ b : Fin C₂.card, pCol b :=
    hsum_rows.symm.trans (htot_eq.trans hsum_cols)
  refine ⟨C₂.card, R₀.card, C₁.card, ∑ b, pCol b, C₀.card, C₁.card, C₂.card, Fin.elim0, pCol,
    fun a ↦ a.elim0, hpCol, by omega, hn_eq, by omega, by simp, ?_, ?_⟩
  · ext x
    rw [count_coe_ofFn_eq_card_filter, List.ofFn_zero, Multiset.coe_nil, add_zero, Nat.sub_zero,
      ← hR₁_eq, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hxn : (n : ℤ) = x
    · subst hxn; have hne1 : (n : ℤ) - 1 ≠ (n : ℤ) := by omega
      simp only [↓reduceIte, hne1, add_zero]
      congr 1; ext i; simp only [R₀, mem_filter, mem_univ, true_and, hrow_eq i]; omega
    · by_cases hxn1 : (n : ℤ) - 1 = x
      · subst hxn1; simp only [hxn, ↓reduceIte, zero_add]
        congr 1; ext i; simp only [R₁, mem_filter, mem_univ, true_and, hrow_eq i]; omega
      · simp only [hxn, hxn1, ↓reduceIte, add_zero, card_eq_zero, filter_eq_empty_iff]
        intro i _; rcases hzRow_le i with h | h <;> (rw [hrow_eq i]; omega)
  · ext x
    rw [count_coe_ofFn_eq_card_filter, Nat.add_sub_cancel, Multiset.count_add, Multiset.count_add,
      Multiset.count_replicate, Multiset.count_replicate, count_coe_ofFn_eq_card_filter]
    by_cases hxm : (m : ℤ) = x
    · subst hxm; have hne1 : (m : ℤ) - 1 ≠ (m : ℤ) := by omega
      have h2 : (univ.filter fun b : Fin C₂.card ↦ (m : ℤ) - (pCol b : ℤ) = (m : ℤ)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro b _; have := hpCol b; omega
      simp only [↓reduceIte, hne1, h2, add_zero]
      congr 1; ext j; simp only [C₀, mem_filter, mem_univ, true_and, hcol_eq j]; omega
    · by_cases hxm1 : (m : ℤ) - 1 = x
      · subst hxm1
        have h2 :
            (univ.filter fun b : Fin C₂.card ↦ (m : ℤ) - (pCol b : ℤ) = (m : ℤ) - 1).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro b _; have := hpCol b; omega
        simp only [hxm, ↓reduceIte, h2, zero_add, add_zero]
        congr 1; ext j; simp only [C₁, mem_filter, mem_univ, true_and, hcol_eq j]; omega
      · simp only [hxm, hxm1, ↓reduceIte, zero_add]
        have hfiltC₂ : (univ.filter fun j : Fin n ↦ A.colSum j = x) =
            C₂.filter (fun j : Fin n ↦ A.colSum j = x) := by
          ext j; simp only [C₂, mem_filter, mem_univ, true_and, hcol_eq j]
          exact ⟨fun hx ↦ ⟨by omega, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
        rw [hfiltC₂]
        refine Finset.card_bij (fun (j : Fin n) hj ↦ e.symm ⟨j, (mem_filter.mp hj).1⟩)
          (fun j hj ↦ ?_) (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.symm.injective heq))
          (fun b hb ↦ ⟨(e b).1, mem_filter.mpr ⟨(e b).2, ?_⟩, by simp⟩)
        · simp only [mem_filter, mem_univ, true_and, pCol, Equiv.apply_symm_apply]
          have hx := (mem_filter.mp hj).2; rwa [hcol_eq j] at hx
        · rw [hcol_eq (e b).1]; exact (mem_filter.mp hb).2

/-- When `𝒜(R, S) ≠ ∅`, `(∀ i, n - 1 ≤ R i) ∨ (∀ j, m - 1 ≤ S j)` implies
`∃ k l, (k = 0 ∨ l = 0) ∧ IsZeroBlockLineSumParam R S k l`. -/
theorem exists_zero_or_isZeroBlockLineSumParam_of_lineSum_ge {m n : ℕ}
    {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hARS : ∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S)
    (hge : (∀ i : Fin m, (n : ℤ) - 1 ≤ R i) ∨ ∀ j : Fin n, (m : ℤ) - 1 ≤ S j) :
    ∃ k l, (k = 0 ∨ l = 0) ∧ IsZeroBlockLineSumParam R S k l := by
  obtain ⟨A, hA, rfl, rfl⟩ := hARS
  rcases hge with hrow | hcol
  · obtain ⟨l, hl⟩ := exists_isZeroBlockLineSumParam_zero_of_rowSum_ge hA hrow
    exact ⟨0, l, Or.inl rfl, hl⟩
  · have hAT : Aᵀ.IsZeroOneValued := isZeroOneValued_iff.mpr fun j i ↦
      isZeroOneValued_iff.mp hA i j
    obtain ⟨k, hk⟩ := exists_isZeroBlockLineSumParam_zero_of_rowSum_ge hAT
      (by simpa [rowSum_transpose] using hcol)
    rw [rowSum_transpose, colSum_transpose] at hk
    exact ⟨k, 0, Or.inr rfl, hk.symm⟩

/-- **Unconditional forward direction of `𝒜(R, S) = 𝒜^±(R, S)`**: if `𝒜(R, S) ≠ ∅` and
`𝒜^±(R, S) = 𝒜(R, S)`, then `∃ k l, IsZeroBlockLineSumParam R S k l`. -/
theorem exists_isZeroBlockLineSumParam_of_signValued_iff_zeroOneValued {m n : ℕ}
    {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hARS : ∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S)
    (heq : ∀ A : Matrix (Fin m) (Fin n) ℤ,
      ((IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S) ↔
        (A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S)) :
    ∃ k l, IsZeroBlockLineSumParam R S k l := by
  obtain ⟨k, l, -, hparam⟩ := exists_zero_or_isZeroBlockLineSumParam_of_lineSum_ge hARS
    (lineSum_ge_of_signValued_iff_zeroOneValued hARS heq)
  exact ⟨k, l, hparam⟩
/-- **Sharp line-sum characterization of `𝒜^±(R, S) = 𝒜(R, S)`** when `𝒜(R, S) ≠ ∅`. -/
theorem signValued_rowSum_colSum_iff_zeroOneValued_iff_lineSum_ge {m n : ℕ}
    {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hARS : ∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) :
    (∀ A : Matrix (Fin m) (Fin n) ℤ,
      ((IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S) ↔
        (A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S)) ↔
      ((∀ i : Fin m, (n : ℤ) - 1 ≤ R i) ∨ ∀ j : Fin n, (m : ℤ) - 1 ≤ S j) :=
  ⟨lineSum_ge_of_signValued_iff_zeroOneValued hARS,
    fun hge A ↦ signValued_iff_zeroOneValued_of_lineSum_ge hge A⟩
/-- When `𝒜(R, S) ≠ ∅`, `∃ k l, (k = 0 ∨ l = 0) ∧ IsZeroBlockLineSumParam R S k l` is equivalent to
`(∀ i, n - 1 ≤ R i) ∨ (∀ j, m - 1 ≤ S j)`. -/
theorem exists_zero_or_isZeroBlockLineSumParam_iff_lineSum_ge {m n : ℕ}
    {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hARS : ∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) :
    (∃ k l, (k = 0 ∨ l = 0) ∧ IsZeroBlockLineSumParam R S k l) ↔
      ((∀ i : Fin m, (n : ℤ) - 1 ≤ R i) ∨ ∀ j : Fin n, (m : ℤ) - 1 ≤ S j) :=
  ⟨fun ⟨_, _, hkl, hp⟩ ↦ lineSum_ge_of_zero_or_isZeroBlockLineSumParam hkl hp,
    exists_zero_or_isZeroBlockLineSumParam_of_lineSum_ge hARS⟩
/-- **Sharp repaired zero-block characterization of `𝒜^±(R, S) = 𝒜(R, S)`** when `𝒜(R, S) ≠ ∅`. -/
theorem signValued_rowSum_colSum_iff_zeroOneValued_iff_isZeroBlockLineSumParam {m n : ℕ}
    {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hARS : ∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) :
    (∀ A : Matrix (Fin m) (Fin n) ℤ,
      ((IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S) ↔
        (A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S)) ↔
      ∃ k l, (k = 0 ∨ l = 0) ∧ IsZeroBlockLineSumParam R S k l :=
  (signValued_rowSum_colSum_iff_zeroOneValued_iff_lineSum_ge hARS).trans
    (exists_zero_or_isZeroBlockLineSumParam_iff_lineSum_ge hARS).symm
/-- **Three-way equivalence for `𝒜^±(R, S) = 𝒜(R, S)`** when `𝒜(R, S) ≠ ∅`. -/
theorem tfae_signValued_eq_zeroOneValued {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hARS : ∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) :
    List.TFAE [
      ∀ A : Matrix (Fin m) (Fin n) ℤ,
        ((IsSignValued A) ∧ A.rowSum = R ∧ A.colSum = S) ↔
          (A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S),
      ∃ k l, (k = 0 ∨ l = 0) ∧ IsZeroBlockLineSumParam R S k l,
      (∀ i : Fin m, (n : ℤ) - 1 ≤ R i) ∨ ∀ j : Fin n, (m : ℤ) - 1 ≤ S j] := by
  refine List.tfae_of_forall
    (b := (∀ i : Fin m, (n : ℤ) - 1 ≤ R i) ∨ ∀ j : Fin n, (m : ℤ) - 1 ≤ S j) fun p hp ↦ ?_
  rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact signValued_rowSum_colSum_iff_zeroOneValued_iff_lineSum_ge hARS
  · exact exists_zero_or_isZeroBlockLineSumParam_iff_lineSum_ge hARS
  · exact Iff.rfl

end EqualARS

end Papers.arxiv_2101_04150
