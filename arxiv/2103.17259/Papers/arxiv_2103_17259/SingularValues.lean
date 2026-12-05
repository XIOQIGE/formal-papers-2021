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

public import Papers.arxiv_2103_17259.KilmerMartin
public import Mathlib.Data.Fin.Tuple.Sort

import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Tensor Singular Values, T-Rank, and Truncated T-SVD

Formalization of Section 3 (Propositions 3.4 and 3.5) and Section 4 ("Singular Values and T-Rank")
of `main.tex` (`arXiv:2103.17259`), under standard Lean axioms.

## Main declarations

1. **Tensor singular values**: `singularValuePerm`, `singularValues`, nonnegativity, antitone
   ordering, vanishing on zero, range characterization, orthogonal-equivalence invariance, and
   the Parseval identity `sum_sq_singularValues_eq_frobNormSq`.
2. **Largest singular value**: `largestSingularValue`, identification with the `(0, 0, 0)` entry of
   `kilmerMartinMap` and the average of the largest slice singular values, zero characterization,
   and orthogonal-equivalence invariance.
3. **T-rank**: `tRank`, bounds comparing `tRank` with `tubalRank`, characterization via nonzero
   diagonal entries of `kilmerMartinMap`, and orthogonal-equivalence invariance (Corollary 4.2).
4. **Truncated T-SVD**: `kilmerMartinMapTrunc` and `truncTSVD`, Frobenius approximation error
   identities, and T-rank-one truncation bounds.
5. **Single-nonzero tensors, subadditivity, and entrywise bounds**: `kilmerMartinMap` and `tRank`
   for single-nonzero tensors (Proposition 4.3), negative diagonal entry witness for
   `kilmerMartinMap`, subadditivity of `largestSingularValue` (Proposition 4.4), and entrywise
   bounds by `largestSingularValue` (Propositions 3.4 and 3.5).

## Source correspondence

- `main.tex`:
  - Section 3, lines 302–315 (``, ``):
    `abs_apply_le_largestSingularValue_of_isOrthogonallyEquivalent_fDiagonal` and
    `abs_apply_le_largestSingularValue_of_isFDiagonal` (derived via the general entrywise bound
    `abs_apply_le_largestSingularValue`).
  - Section 4, lines 319–396:
    - Lines 321–324 (``): `singularValuePerm`, `singularValues`,
      `largestSingularValue`, `tRank`, `kilmerMartinMapTrunc`, `truncTSVD`.
    - Lines 326–330 (Corollary 4.2): `tRank_eq_of_isOrthogonallyEquivalent`,
      `tRank_and_singularValue_set_eq_of_isOrthogonallyEquivalent`.
    - Lines 332–334 (Zhang–Aeron negative diagonal entry remark):
      `exists_diagEntry_kilmerMartinMap_neg`.
    - Lines 336–353 (``): `kilmerMartinMap_of_single_nonzero`,
      `tRank_eq_one_of_single_nonzero`.
    - Lines 357–396 (``): `largestSingularValue_add_le`.

## Formalization Notes

- `main.tex`, Proposition 4.4 (``, lines 357–396): the
  compiled proof writes `\max` of the slice largest singular values in place of their average
  `(1/p) ∑_l`, whereas `\sigma_1(\mathcal{A}) = (1/p) ∑_l \sigma_1(\Delta^{(l)})`. The
  inequality
  `\sigma_1(\mathcal{A}' + \mathcal{A}'') \le \sigma_1(\mathcal{A}') + \sigma_1(\mathcal{A}'')`
  itself holds unconditionally by averaging the slicewise inequalities.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2103_17259

/-! ### 1. Tensor Singular Values and Largest Singular Value -/

section SingularValues

private noncomputable def diagAbsVec {m n p : ℕ} (A : Tensor3 m n p) :
    Fin (p * min m n) → ℝ :=
  fun r ↦
    |diagEntry (kilmerMartinMap A) (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1|

/-- Stable descending sorting permutation of the absolute diagonal entries of
`kilmerMartinMap A`. -/
noncomputable def singularValuePerm {m n p : ℕ} (A : Tensor3 m n p) :
    Equiv.Perm (Fin (p * min m n)) :=
  Tuple.sortDesc fun r ↦
    |diagEntry (kilmerMartinMap A) (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1|

theorem singularValuePerm_def {m n p : ℕ} (A : Tensor3 m n p) :
    singularValuePerm A =
      Tuple.sortDesc fun r ↦
        |diagEntry (kilmerMartinMap A) (finProdFinEquiv.symm r).2
          (finProdFinEquiv.symm r).1| := rfl

/-- Tensor singular values of `A : Tensor3 m n p`, ordered in nonincreasing order as the
absolute values of the diagonal entries of `kilmerMartinMap A`. -/
noncomputable def singularValues {m n p : ℕ} (A : Tensor3 m n p) :
    Fin (p * min m n) → ℝ :=
  fun r ↦
    |diagEntry (kilmerMartinMap A) (finProdFinEquiv.symm (singularValuePerm A r)).2
      (finProdFinEquiv.symm (singularValuePerm A r)).1|

theorem singularValues_def {m n p : ℕ} (A : Tensor3 m n p) :
    singularValues A = fun r ↦
      |diagEntry (kilmerMartinMap A) (finProdFinEquiv.symm (singularValuePerm A r)).2
        (finProdFinEquiv.symm (singularValuePerm A r)).1| := rfl

theorem singularValues_apply {m n p : ℕ} (A : Tensor3 m n p) (r : Fin (p * min m n)) :
    singularValues A r =
      |diagEntry (kilmerMartinMap A) (finProdFinEquiv.symm (singularValuePerm A r)).2
        (finProdFinEquiv.symm (singularValuePerm A r)).1| := rfl

theorem singularValues_nonneg {m n p : ℕ} (A : Tensor3 m n p) (r : Fin (p * min m n)) :
    0 ≤ singularValues A r :=
  abs_nonneg _

theorem antitone_singularValues {m n p : ℕ} (A : Tensor3 m n p) :
    Antitone (singularValues A) := by
  change Antitone (diagAbsVec A ∘ singularValuePerm A)
  exact Tuple.antitone_sortDesc (diagAbsVec A)

@[simp]
theorem singularValues_zero (m n p : ℕ) : singularValues (0 : Tensor3 m n p) = 0 := by
  ext r
  simp [singularValues_apply, kilmerMartinMap_zero, diagEntry_apply]

theorem range_singularValues_eq_range_abs_diagEntry {m n p : ℕ} (A : Tensor3 m n p) :
    Set.range (singularValues A) =
      Set.range (fun ik : Fin (min m n) × Fin p ↦ |diagEntry (kilmerMartinMap A) ik.1 ik.2|) := by
  have hcomp : singularValues A =
      (fun ik : Fin (min m n) × Fin p ↦ |diagEntry (kilmerMartinMap A) ik.1 ik.2|) ∘
        (Prod.swap ∘ finProdFinEquiv.symm ∘ singularValuePerm A) := rfl
  rw [hcomp]
  exact ((Equiv.prodComm (Fin p) (Fin (min m n))).surjective.comp
    (finProdFinEquiv.symm.surjective.comp (singularValuePerm A).surjective)).range_comp _

theorem singularValues_eq_of_isOrthogonallyEquivalent {m n p : ℕ} {A B : Tensor3 m n p}
    (h : IsOrthogonallyEquivalent A B) : singularValues A = singularValues B := by
  have hS := kilmerMartinMap_eq_of_isOrthogonallyEquivalent h
  have hperm : singularValuePerm A = singularValuePerm B := by
    simp only [singularValuePerm, hS]
  ext r
  simp only [singularValues_apply, hS, hperm]

/-- Parseval identity for tensor singular values: the sum of squares of `singularValues A` equals
`frobNormSq A`. -/
theorem sum_sq_singularValues_eq_frobNormSq {m n p : ℕ} (A : Tensor3 m n p) :
    (∑ r : Fin (p * min m n), singularValues A r ^ 2) = frobNormSq A := by
  calc
    (∑ r : Fin (p * min m n), singularValues A r ^ 2) =
        ∑ r : Fin (p * min m n), diagAbsVec A (singularValuePerm A r) ^ 2 := rfl
    _ = ∑ r : Fin (p * min m n), diagAbsVec A r ^ 2 :=
      Fintype.sum_equiv (singularValuePerm A) _ _ (fun _ ↦ rfl)
    _ = ∑ ki : Fin p × Fin (min m n), |diagEntry (kilmerMartinMap A) ki.2 ki.1| ^ 2 :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ ↦ rfl)
    _ = ∑ i : Fin (min m n), ∑ k : Fin p, (diagEntry (kilmerMartinMap A) i k) ^ 2 := by
      simp_rw [sq_abs, Fintype.sum_prod_type]
      exact Finset.sum_comm
    _ = frobNormSq (kilmerMartinMap A) :=
      (isFDiagonal_kilmerMartinMap A).frobNormSq_eq_sum_diagEntry.symm
    _ = frobNormSq A := frobNormSq_kilmerMartinMap A

/-- The largest tensor singular value of `A : Tensor3 m n p`, returning `0` on empty shapes. -/
noncomputable def largestSingularValue {m n p : ℕ} (A : Tensor3 m n p) : ℝ :=
  if h : 0 < p * min m n then singularValues A ⟨0, h⟩ else 0

theorem largestSingularValue_def {m n p : ℕ} (A : Tensor3 m n p) :
    largestSingularValue A =
      if h : 0 < p * min m n then singularValues A ⟨0, h⟩ else 0 := rfl

theorem largestSingularValue_nonneg {m n p : ℕ} (A : Tensor3 m n p) :
    0 ≤ largestSingularValue A := by
  rw [largestSingularValue_def]
  split_ifs
  · exact singularValues_nonneg A _
  · exact le_rfl

private lemma finProdFinEquiv_symm_zero {p q : ℕ} [NeZero p] [NeZero q] :
    finProdFinEquiv.symm (0 : Fin (p * q)) = (0, 0) := by
  apply finProdFinEquiv.symm_apply_eq.mpr
  ext
  simp [finProdFinEquiv]

/-- On nonempty tensor shapes, the stable descending sort keeps the `(0, 0)` diagonal entry at
rank `0`. -/
theorem singularValuePerm_zero {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (A : Tensor3 m n p) :
    singularValuePerm A ⟨0, mul_pos (NeZero.pos p) (lt_min (NeZero.pos m) (NeZero.pos n))⟩ =
      ⟨0, mul_pos (NeZero.pos p) (lt_min (NeZero.pos m) (NeZero.pos n))⟩ := by
  have : NeZero (min m n) := ⟨Nat.ne_of_gt (lt_min (NeZero.pos m) (NeZero.pos n))⟩
  have : NeZero (p * min m n) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne (min m n))⟩
  change singularValuePerm A 0 = 0
  have h0_eq : diagAbsVec A 0 = kilmerMartinMap A 0 0 0 := by
    simp only [diagAbsVec, finProdFinEquiv_symm_zero, diagEntry_apply]
    change |kilmerMartinMap A 0 0 0| = kilmerMartinMap A 0 0 0
    exact abs_of_nonneg (kilmerMartinMap_zero_zero_zero_nonneg A)
  have hle : ∀ r : Fin (p * min m n), diagAbsVec A r ≤ diagAbsVec A 0 := by
    intro r
    rw [h0_eq, diagAbsVec, diagEntry_apply]
    exact abs_kilmerMartinMap_le_zero_zero_zero A _ _ _
  have hv_le : diagAbsVec A (singularValuePerm A 0) ≤ diagAbsVec A 0 :=
    hle (singularValuePerm A 0)
  have hv_ge : diagAbsVec A 0 ≤ diagAbsVec A (singularValuePerm A 0) := by
    have hperm : singularValuePerm A = Tuple.sortDesc (diagAbsVec A) := singularValuePerm_def A
    have hanti := Tuple.antitone_sortDesc (diagAbsVec A)
      (Fin.zero_le ((Tuple.sortDesc (diagAbsVec A)).symm 0))
    change diagAbsVec A ((Tuple.sortDesc (diagAbsVec A)) ((Tuple.sortDesc (diagAbsVec A)).symm 0)) ≤
      diagAbsVec A ((Tuple.sortDesc (diagAbsVec A)) 0) at hanti
    rw [Equiv.apply_symm_apply] at hanti
    rwa [← hperm] at hanti
  have heq : diagAbsVec A (singularValuePerm A 0) = diagAbsVec A 0 := le_antisymm hv_le hv_ge
  have hinv_le : (singularValuePerm A)⁻¹ (singularValuePerm A 0) ≤ (singularValuePerm A)⁻¹ 0 := by
    change (singularValuePerm A).symm (singularValuePerm A 0) ≤ _
    rw [(singularValuePerm A).symm_apply_apply]
    exact Fin.zero_le _
  have hstab := (Tuple.isStable_iff_imp (diagAbsVec A) (singularValuePerm A)).mp
    (Tuple.isStable_sortDesc (diagAbsVec A)) heq hinv_le
  exact le_antisymm hstab (Fin.zero_le _)

theorem largestSingularValue_eq_singularValues_zero {m n p : ℕ}
    [NeZero m] [NeZero n] [NeZero p] (A : Tensor3 m n p) :
    largestSingularValue A =
      singularValues A ⟨0, mul_pos (NeZero.pos p) (lt_min (NeZero.pos m) (NeZero.pos n))⟩ := by
  have hpos : 0 < p * min m n := mul_pos (NeZero.pos p) (lt_min (NeZero.pos m) (NeZero.pos n))
  rw [largestSingularValue_def, dite_eq_left hpos]

theorem largestSingularValue_eq_kilmerMartinMap_zero_zero_zero {m n p : ℕ}
    [NeZero m] [NeZero n] [NeZero p] (A : Tensor3 m n p) :
    largestSingularValue A = kilmerMartinMap A 0 0 0 := by
  have : NeZero (min m n) := ⟨Nat.ne_of_gt (lt_min (NeZero.pos m) (NeZero.pos n))⟩
  have : NeZero (p * min m n) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne (min m n))⟩
  rw [largestSingularValue_eq_singularValues_zero, singularValues_apply, singularValuePerm_zero,
    show (⟨0, mul_pos (NeZero.pos p) (lt_min (NeZero.pos m) (NeZero.pos n))⟩ :
      Fin (p * min m n)) = 0 from rfl,
    finProdFinEquiv_symm_zero, diagEntry_apply]
  change |kilmerMartinMap A 0 0 0| = kilmerMartinMap A 0 0 0
  exact abs_of_nonneg (kilmerMartinMap_zero_zero_zero_nonneg A)

/-- The largest tensor singular value of `A` equals the arithmetic average of the largest
singular values of its DFT slices. -/
theorem largestSingularValue_eq_avg_singularValues {m n p : ℕ}
    [NeZero m] [NeZero n] [NeZero p] (A : Tensor3 m n p) :
    largestSingularValue A =
      (1 / (p : ℝ)) * ∑ l : Fin p, (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0 := by
  rw [largestSingularValue_eq_kilmerMartinMap_zero_zero_zero, kilmerMartinMap_zero_zero_zero]

@[simp]
theorem largestSingularValue_zero (m n p : ℕ) :
    largestSingularValue (0 : Tensor3 m n p) = 0 := by
  rw [largestSingularValue_def]
  split_ifs
  · simp [singularValues_zero]
  · rfl

private lemma tensor3_eq_zero_of_mul_min_eq_zero {m n p : ℕ}
    (h : p * min m n = 0) (A : Tensor3 m n p) : A = 0 := by
  rcases Nat.mul_eq_zero.mp h with rfl | hmin
  · ext i j k; exact k.elim0
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · ext i; exact i.elim0
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · ext i j; exact j.elim0
      · exact absurd hmin (Nat.ne_of_gt (lt_min hm hn))

@[simp]
theorem largestSingularValue_eq_zero_iff {m n p : ℕ} {A : Tensor3 m n p} :
    largestSingularValue A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ largestSingularValue_zero m n p⟩
  rcases Nat.eq_zero_or_pos (p * min m n) with h0 | hpos
  · exact tensor3_eq_zero_of_mul_min_eq_zero h0 A
  · rw [largestSingularValue_def, dite_eq_left hpos] at h
    have hall : ∀ r : Fin (p * min m n), singularValues A r = 0 := fun r ↦ by
      have hle : singularValues A r ≤ singularValues A ⟨0, hpos⟩ :=
        antitone_singularValues A (Nat.zero_le r)
      exact le_antisymm (h ▸ hle) (singularValues_nonneg A r)
    have hsq : frobNormSq A = 0 := by
      rw [← sum_sq_singularValues_eq_frobNormSq A]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [hall r]
    exact frobNormSq_eq_zero_iff.mp hsq

theorem largestSingularValue_eq_of_isOrthogonallyEquivalent {m n p : ℕ} {A B : Tensor3 m n p}
    (h : IsOrthogonallyEquivalent A B) :
    largestSingularValue A = largestSingularValue B := by
  simp only [largestSingularValue_def, singularValues_eq_of_isOrthogonallyEquivalent h]

end SingularValues

/-! ### 2. T-Rank and Orthogonal Invariance -/

section TRank

/-- The T-rank of `A : Tensor3 m n p`, defined as the number of nonzero singular values of `A`. -/
noncomputable def tRank {m n p : ℕ} (A : Tensor3 m n p) : ℕ :=
  (Finset.univ.filter fun r : Fin (p * min m n) ↦ singularValues A r ≠ 0).card

theorem tRank_def {m n p : ℕ} (A : Tensor3 m n p) :
    tRank A = (Finset.univ.filter fun r : Fin (p * min m n) ↦ singularValues A r ≠ 0).card := rfl

theorem tRank_le {m n p : ℕ} (A : Tensor3 m n p) : tRank A ≤ p * min m n :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)

@[simp]
theorem tRank_zero (m n p : ℕ) : tRank (0 : Tensor3 m n p) = 0 := by
  simp [tRank_def, singularValues_zero]

@[simp]
theorem tRank_eq_zero_iff {m n p : ℕ} {A : Tensor3 m n p} : tRank A = 0 ↔ A = 0 := by
  rw [tRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, ne_eq, not_not, true_implies]
  constructor
  · intro h
    rw [← frobNormSq_eq_zero_iff, ← sum_sq_singularValues_eq_frobNormSq A]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [h (x := r)]
  · rintro rfl r
    simp [singularValues_zero]

theorem tRank_eq_card_diagEntry_ne_zero {m n p : ℕ} (A : Tensor3 m n p) :
    tRank A =
      (Finset.univ.filter fun ik : Fin (min m n) × Fin p ↦
        diagEntry (kilmerMartinMap A) ik.1 ik.2 ≠ 0).card := by
  rw [tRank_def]
  refine Finset.card_bij
    (fun r _ ↦ ((finProdFinEquiv.symm (singularValuePerm A r)).2,
      (finProdFinEquiv.symm (singularValuePerm A r)).1))
    (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ ?_) (fun ⟨i, k⟩ hik ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hr ⊢
    simpa [singularValues_apply] using hr
  · have hswap : finProdFinEquiv.symm (singularValuePerm A r₁) =
        finProdFinEquiv.symm (singularValuePerm A r₂) := by
      ext <;> simp_all
    exact (singularValuePerm A).injective (finProdFinEquiv.symm.injective hswap)
  · refine ⟨(singularValuePerm A).symm (finProdFinEquiv (k, i)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hik ⊢
      simpa [singularValues_apply, abs_ne_zero] using hik
    · simp

theorem tRank_eq_card_kilmerMartinMap_ne_zero {m n p : ℕ} (A : Tensor3 m n p) :
    tRank A =
      (Finset.univ.filter fun ijk : Fin m × Fin n × Fin p ↦
        kilmerMartinMap A ijk.1 ijk.2.1 ijk.2.2 ≠ 0).card := by
  rw [tRank_eq_card_diagEntry_ne_zero]
  refine Finset.card_bij
    (fun ik _ ↦ (Fin.castLE (min_le_left m n) ik.1, Fin.castLE (min_le_right m n) ik.1, ik.2))
    (fun ⟨i, k⟩ hik ↦ ?_) (fun ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h ↦ ?_) (fun ⟨i, j, k⟩ hijk ↦ ?_)
  · rw [Finset.mem_filter] at hik ⊢
    exact ⟨Finset.mem_univ _, by simpa [diagEntry_apply] using hik.2⟩
  · simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2.2)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hijk
    have hij : (i : ℕ) = (j : ℕ) := by
      by_contra hne
      exact hijk (isFDiagonal_kilmerMartinMap A i j k hne)
    refine ⟨(⟨i, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩, k), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [diagEntry_apply]
      convert hijk using 2
      · exact Fin.ext rfl
      · exact Fin.ext hij
    · ext <;> simp [hij]

@[simp]
theorem tRank_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p) :
    tRank (kilmerMartinMap A) = tRank A := by
  rw [tRank_def, tRank_def,
    singularValues_eq_of_isOrthogonallyEquivalent (isOrthogonallyEquivalent_kilmerMartinMap A).symm]

theorem tubalRank_le_tRank {m n p : ℕ} (A : Tensor3 m n p) : tubalRank A ≤ tRank A := by
  rw [← card_tSingularValue_ne_zero_eq_tubalRank, tRank_eq_card_diagEntry_ne_zero]
  set F := Finset.univ.filter fun ik : Fin (min m n) × Fin p ↦
    diagEntry (kilmerMartinMap A) ik.1 ik.2 ≠ 0
  have hsub :
      Finset.univ.filter (fun i : Fin (min m n) ↦ tSingularValue A i ≠ 0) ⊆ F.image Prod.fst := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi
    have hsum : ∑ k : Fin p, (diagEntry (kilmerMartinMap A) i k) ^ 2 ≠ 0 := by
      rw [← sq_tSingularValue]
      exact pow_ne_zero 2 hi
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact Finset.mem_image.mpr ⟨(i, k), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h0' ↦ hk (by dsimp at h0'; rw [diagEntry_apply] at hk ⊢; simp [h0'])⟩,
      rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem tRank_le_mul_tubalRank {m n p : ℕ} (A : Tensor3 m n p) :
    tRank A ≤ p * tubalRank A := by
  rw [tRank_eq_card_diagEntry_ne_zero, ← card_tSingularValue_ne_zero_eq_tubalRank]
  set F := Finset.univ.filter fun ik : Fin (min m n) × Fin p ↦
    diagEntry (kilmerMartinMap A) ik.1 ik.2 ≠ 0
  set T := Finset.univ.filter fun i : Fin (min m n) ↦ tSingularValue A i ≠ 0
  have hsub : F ⊆ T ×ˢ (Finset.univ : Finset (Fin p)) := by
    rintro ⟨i, k⟩ hik
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hik
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_⟩,
      Finset.mem_univ _⟩
    have hsum0 : ∑ q : Fin p, (diagEntry (kilmerMartinMap A) i q) ^ 2 = 0 := by
      rw [← sq_tSingularValue, h0, zero_pow two_ne_zero]
    have hk0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ sq_nonneg _)).mp hsum0 k (Finset.mem_univ k))
    exact hik hk0
  calc
    F.card ≤ (T ×ˢ (Finset.univ : Finset (Fin p))).card := Finset.card_le_card hsub
    _ = T.card * p := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = p * T.card := Nat.mul_comm _ _

/-- Orthogonally equivalent tensors have the same T-rank. -/
theorem tRank_eq_of_isOrthogonallyEquivalent {m n p : ℕ} {A B : Tensor3 m n p}
    (h : IsOrthogonallyEquivalent A B) : tRank A = tRank B := by
  simp only [tRank_def, singularValues_eq_of_isOrthogonallyEquivalent h]

/-- Orthogonally equivalent tensors have the same T-rank and singular value set. -/
theorem tRank_and_singularValue_set_eq_of_isOrthogonallyEquivalent {m n p : ℕ}
    {A B : Tensor3 m n p} (h : IsOrthogonallyEquivalent A B) :
    tRank A = tRank B ∧ Set.range (singularValues A) = Set.range (singularValues B) :=
  ⟨tRank_eq_of_isOrthogonallyEquivalent h, by rw [singularValues_eq_of_isOrthogonallyEquivalent h]⟩

end TRank

/-! ### 3. Truncated Kilmer–Martin Mapping and Truncated T-SVD -/

section TruncatedTSVD

/-- Truncated f-diagonal tensor `S_s` retaining the top `s` singular-value entries of
`kilmerMartinMap A` (in the order of `singularValuePerm A`) and zeroing all others. -/
noncomputable def kilmerMartinMapTrunc {m n p : ℕ} (A : Tensor3 m n p) (s : ℕ) :
    Tensor3 m n p :=
  fun i j k ↦
    if h : (i : ℕ) = (j : ℕ) then
      let idx : Fin (min m n) := ⟨i, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩
      if ((singularValuePerm A).symm (finProdFinEquiv (k, idx)) : ℕ) < s then
        kilmerMartinMap A i j k
      else 0
    else 0

theorem kilmerMartinMapTrunc_def {m n p : ℕ} (A : Tensor3 m n p) (s : ℕ) :
    kilmerMartinMapTrunc A s = fun (i : Fin m) (j : Fin n) (k : Fin p) ↦
      if h : (i : ℕ) = (j : ℕ) then
        let idx : Fin (min m n) := ⟨i, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩
        if ((singularValuePerm A).symm (finProdFinEquiv (k, idx)) : ℕ) < s then
          kilmerMartinMap A i j k
        else 0
      else 0 := rfl

theorem diagEntry_kilmerMartinMapTrunc {m n p : ℕ} (A : Tensor3 m n p) (s : ℕ)
    (i : Fin (min m n)) (k : Fin p) :
    diagEntry (kilmerMartinMapTrunc A s) i k =
      if ((singularValuePerm A).symm (finProdFinEquiv (k, i)) : ℕ) < s then
        diagEntry (kilmerMartinMap A) i k
      else 0 := by
  rw [diagEntry_apply, kilmerMartinMapTrunc_def]
  dsimp only
  have hij : ((Fin.castLE (min_le_left m n) i : Fin m) : ℕ) =
      (Fin.castLE (min_le_right m n) i : Fin n) := by simp
  rw [dite_eq_left hij]
  rfl

theorem isFDiagonal_kilmerMartinMapTrunc {m n p : ℕ} (A : Tensor3 m n p) (s : ℕ) :
    IsFDiagonal (kilmerMartinMapTrunc A s) := by
  intro i j k hij
  rw [kilmerMartinMapTrunc_def]
  exact dite_eq_right hij

@[simp]
theorem kilmerMartinMapTrunc_zero {m n p : ℕ} (A : Tensor3 m n p) :
    kilmerMartinMapTrunc A 0 = 0 := by
  ext i j k
  rw [kilmerMartinMapTrunc_def]
  dsimp only
  split_ifs with h hlt
  · exact absurd hlt (Nat.not_lt_zero _)
  · rfl
  · rfl

@[simp]
theorem kilmerMartinMapTrunc_zero_left (m n p s : ℕ) :
    kilmerMartinMapTrunc (0 : Tensor3 m n p) s = 0 := by
  ext i j k
  rw [kilmerMartinMapTrunc_def]
  dsimp only
  split_ifs <;> simp [kilmerMartinMap_zero]

theorem kilmerMartinMapTrunc_of_le {m n p : ℕ} (A : Tensor3 m n p) {s : ℕ}
    (hs : p * min m n ≤ s) :
    kilmerMartinMapTrunc A s = kilmerMartinMap A := by
  ext i j k
  rw [kilmerMartinMapTrunc_def]
  dsimp only
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [dite_eq_left hij]
    let idx : Fin (min m n) := ⟨i, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩
    have hlt : ((singularValuePerm A).symm (finProdFinEquiv (k, idx)) : ℕ) < s :=
      lt_of_lt_of_le ((singularValuePerm A).symm (finProdFinEquiv (k, idx))).isLt hs
    exact ite_eq_left hlt
  · rw [dite_eq_right hij]
    exact (isFDiagonal_kilmerMartinMap A i j k hij).symm

theorem kilmerMartinMapTrunc_one_apply {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (A : Tensor3 m n p) (i : Fin m) (j : Fin n) (k : Fin p) :
    kilmerMartinMapTrunc A 1 i j k =
      if i = 0 ∧ j = 0 ∧ k = 0 then largestSingularValue A else 0 := by
  have : NeZero (min m n) := ⟨Nat.ne_of_gt (lt_min (NeZero.pos m) (NeZero.pos n))⟩
  have : NeZero (p * min m n) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne (min m n))⟩
  rw [kilmerMartinMapTrunc_def]
  dsimp only
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [dite_eq_left hij]
    let idx : Fin (min m n) := ⟨i, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩
    have hlt_iff : ((singularValuePerm A).symm (finProdFinEquiv (k, idx)) : ℕ) < 1 ↔
        i = 0 ∧ j = 0 ∧ k = 0 := by
      have h0perm := singularValuePerm_zero A
      change singularValuePerm A 0 = 0 at h0perm
      rw [Nat.lt_one_iff, ← Fin.val_zero (n := p * min m n), ← Fin.ext_iff,
        (singularValuePerm A).symm_apply_eq, h0perm, ← finProdFinEquiv.eq_symm_apply,
        finProdFinEquiv_symm_zero, eq_comm, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff,
        Fin.val_zero, Fin.val_zero]
      simp only [idx]
      constructor
      · rintro ⟨hk, hi⟩
        exact ⟨Fin.ext hi.symm, Fin.ext (hij.symm.trans hi.symm), Fin.ext hk.symm⟩
      · rintro ⟨hi0, -, hk0⟩
        exact ⟨(congrArg Fin.val hk0).symm, (congrArg Fin.val hi0).symm⟩
    by_cases hzero : i = 0 ∧ j = 0 ∧ k = 0
    · rw [ite_eq_left (hlt_iff.mpr hzero), ite_eq_left hzero]
      rcases hzero with ⟨rfl, rfl, rfl⟩
      exact (largestSingularValue_eq_kilmerMartinMap_zero_zero_zero A).symm
    · rw [ite_eq_right (mt hlt_iff.mp hzero), ite_eq_right hzero]
  · rw [dite_eq_right hij]
    have hne : ¬ (i = 0 ∧ j = 0 ∧ k = 0) := by
      rintro ⟨rfl, rfl, _⟩; exact hij rfl
    rw [ite_eq_right hne]

theorem frobNormSq_kilmerMartinMap_sub_kilmerMartinMapTrunc {m n p : ℕ} (A : Tensor3 m n p)
    (s : ℕ) :
    frobNormSq (kilmerMartinMap A - kilmerMartinMapTrunc A s) =
      ∑ r : Fin (p * min m n), if s ≤ (r : ℕ) then singularValues A r ^ 2 else 0 := by
  have hdiag : IsFDiagonal (kilmerMartinMap A - kilmerMartinMapTrunc A s) :=
    (isFDiagonal_kilmerMartinMap A).sub (isFDiagonal_kilmerMartinMapTrunc A s)
  rw [hdiag.frobNormSq_eq_sum_diagEntry, Finset.sum_comm]
  rw [(Fintype.sum_prod_type (fun ki : Fin p × Fin (min m n) ↦
    (diagEntry (kilmerMartinMap A - kilmerMartinMapTrunc A s) ki.2 ki.1) ^ 2)).symm]
  refine Fintype.sum_equiv (finProdFinEquiv.trans (singularValuePerm A).symm) _ _ fun ⟨k, i⟩ ↦ ?_
  simp only [Equiv.trans_apply, diagEntry_apply, Pi.sub_apply]
  have htr := diagEntry_kilmerMartinMapTrunc A s i k
  rw [diagEntry_apply] at htr
  rw [htr]
  simp only [singularValues_apply, Equiv.apply_symm_apply, finProdFinEquiv.symm_apply_apply]
  split_ifs with hlt hle
  · omega
  · simp [diagEntry_apply]
  · simp [diagEntry_apply]
  · omega

theorem frobNormSq_kilmerMartinMap_sub_kilmerMartinMapTrunc_one {m n p : ℕ} (A : Tensor3 m n p) :
    frobNormSq (kilmerMartinMap A - kilmerMartinMapTrunc A 1) =
      frobNormSq A - largestSingularValue A ^ 2 := by
  rw [frobNormSq_kilmerMartinMap_sub_kilmerMartinMapTrunc]
  rcases Nat.eq_zero_or_pos (p * min m n) with h0 | hpos
  · have hA0 := tensor3_eq_zero_of_mul_min_eq_zero h0 A
    subst hA0
    have : IsEmpty (Fin (p * min m n)) := by rw [h0]; exact Fin.isEmpty
    simp [Finset.univ_eq_empty]
  · have hsplit :
        (∑ r : Fin (p * min m n), singularValues A r ^ 2) =
          singularValues A ⟨0, hpos⟩ ^ 2 +
            ∑ r : Fin (p * min m n), if 1 ≤ (r : ℕ) then singularValues A r ^ 2 else 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun r : Fin (p * min m n) ↦ singularValues A r ^ 2)
        (Finset.mem_univ ⟨0, hpos⟩)]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext r
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
        ne_eq, Nat.one_le_iff_ne_zero]
      exact ⟨fun hne h0' ↦ hne (Fin.ext h0'), fun hne hmk ↦ hne (congrArg Fin.val hmk)⟩
    rw [sum_sq_singularValues_eq_frobNormSq A, largestSingularValue_def, dite_eq_left hpos] at *
    linarith

/-- Truncated T-SVD `A_s = U * S_s * Vᵀ` of `A : Tensor3 m n p`. -/
noncomputable def truncTSVD {m n p : ℕ} (A : Tensor3 m n p) (s : ℕ) : Tensor3 m n p :=
  tProd (tProd (kilmerMartinU A) (kilmerMartinMapTrunc A s)) (tensorTranspose (kilmerMartinV A))

theorem truncTSVD_def {m n p : ℕ} (A : Tensor3 m n p) (s : ℕ) :
    truncTSVD A s =
      tProd (tProd (kilmerMartinU A) (kilmerMartinMapTrunc A s))
        (tensorTranspose (kilmerMartinV A)) := rfl

@[simp]
theorem truncTSVD_zero {m n p : ℕ} (A : Tensor3 m n p) : truncTSVD A 0 = 0 := by
  rw [truncTSVD_def, kilmerMartinMapTrunc_zero, tProd_zero_right, tProd_zero_left]

@[simp]
theorem truncTSVD_zero_left (m n p s : ℕ) : truncTSVD (0 : Tensor3 m n p) s = 0 := by
  rw [truncTSVD_def, kilmerMartinMapTrunc_zero_left, tProd_zero_right, tProd_zero_left]

theorem truncTSVD_of_le {m n p : ℕ} (A : Tensor3 m n p) {s : ℕ} (hs : p * min m n ≤ s) :
    truncTSVD A s = A := by
  rw [truncTSVD_def, kilmerMartinMapTrunc_of_le A hs, ← eq_kilmerMartin_tsvd]

private lemma sub_truncTSVD_eq_tProd {m n p : ℕ} (A : Tensor3 m n p) (s : ℕ) :
    A - truncTSVD A s =
      tProd (tProd (kilmerMartinU A) (kilmerMartinMap A - kilmerMartinMapTrunc A s))
        (tensorTranspose (kilmerMartinV A)) := by
  conv_lhs => arg 1; rw [eq_kilmerMartin_tsvd A]
  rw [truncTSVD_def, ← tProd_sub_left, ← tProd_sub_right]

theorem frobNormSq_sub_truncTSVD {m n p : ℕ} (A : Tensor3 m n p) (s : ℕ) :
    frobNormSq (A - truncTSVD A s) =
      ∑ r : Fin (p * min m n), if s ≤ (r : ℕ) then singularValues A r ^ 2 else 0 := by
  rw [sub_truncTSVD_eq_tProd,
    frobNormSq_tProd_orthogonal_both (isOrthogonalTensor_kilmerMartinU A)
      (isOrthogonalTensor_kilmerMartinV A).tensorTranspose]
  exact frobNormSq_kilmerMartinMap_sub_kilmerMartinMapTrunc A s

theorem frobNormSq_sub_truncTSVD_one {m n p : ℕ} (A : Tensor3 m n p) :
    frobNormSq (A - truncTSVD A 1) = frobNormSq A - largestSingularValue A ^ 2 := by
  rw [sub_truncTSVD_eq_tProd,
    frobNormSq_tProd_orthogonal_both (isOrthogonalTensor_kilmerMartinU A)
      (isOrthogonalTensor_kilmerMartinV A).tensorTranspose]
  exact frobNormSq_kilmerMartinMap_sub_kilmerMartinMapTrunc_one A

end TruncatedTSVD

/-! ### 4. Negative Diagonal Entry Witness for the Kilmer–Martin Mapping -/

section NegativeDiagonalWitness

private lemma singularValues_finOne_zero (c : ℝ) (M : Matrix (Fin 1) (Fin 1) ℂ)
    (hM : M 0 0 = (c : ℂ)) :
    (Matrix.toEuclideanLin M).singularValues 0 = |c| := by
  have : NeZero (min 1 1) := ⟨by decide⟩
  let u0 : ℂ := if 0 ≤ c then 1 else -1
  let U : Matrix.unitaryGroup (Fin 1) ℂ :=
    ⟨Matrix.diagonal (fun _ ↦ u0), by
      rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
      intro _; dsimp [u0]; split_ifs <;> simp [Unitary.mem_iff]⟩
  let V : Matrix.unitaryGroup (Fin 1) ℂ := 1
  let σ : Fin (min 1 1) → ℝ := fun _ ↦ |c|
  have hSVD : Matrix.IsUnitaryFullSVD M U σ V := by
    refine (Matrix.isUnitaryFullSVD_def M U σ V).mpr ⟨fun _ ↦ abs_nonneg c, fun _ _ _ ↦ le_rfl, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    change M 0 0 = ((U : Matrix (Fin 1) (Fin 1) ℂ) *
      Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) * (V : Matrix (Fin 1) (Fin 1) ℂ)ᴴ) 0 0
    rw [hM, Matrix.mul_apply, Fin.sum_univ_one]
    have hV1 : (V : Matrix (Fin 1) (Fin 1) ℂ)ᴴ 0 0 = 1 := by simp [V]
    have hUR : ((U : Matrix (Fin 1) (Fin 1) ℂ) *
        Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))) 0 0 = u0 * ((|c| : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      simp [U, σ]
    rw [hUR, hV1, mul_one]
    dsimp [u0]
    split_ifs with hc
    · rw [abs_of_nonneg hc, one_mul]
    · rw [abs_of_neg (not_le.mp hc), Complex.ofReal_neg]; ring
  exact (Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD ⟨0, by decide⟩).symm

/-- Explicit `1 × 1 × 2` tensor whose Kilmer–Martin image has a strictly negative diagonal entry
`-1` at `(0, 0, 1)`. -/
theorem exists_diagEntry_kilmerMartinMap_neg :
    ∃ A : Tensor3 1 1 2, diagEntry (kilmerMartinMap A) ⟨0, by decide⟩ 1 < 0 := by
  let A : Tensor3 1 1 2 := fun _ _ k ↦ if k = 0 then 1 else -3
  refine ⟨A, ?_⟩
  have hω : dftOmega 2 = -1 := by
    rw [dftOmega_def,
      show (-2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = -(Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have h0 : dftSlice A 0 0 0 = ((-2 : ℝ) : ℂ) := by
    rw [dftSlice_apply, Fin.sum_univ_two]
    simp [A]
    norm_num
  have h1 : dftSlice A 1 0 0 = ((4 : ℝ) : ℂ) := by
    rw [dftSlice_apply, Fin.sum_univ_two]
    simp [A, hω]
    norm_num
  have hs0 : (Matrix.toEuclideanLin (dftSlice A 0)).singularValues 0 = 2 := by
    simpa [abs_neg] using singularValues_finOne_zero (-2) (dftSlice A 0) h0
  have hs1 : (Matrix.toEuclideanLin (dftSlice A 1)).singularValues 0 = 4 := by
    simpa using singularValues_finOne_zero 4 (dftSlice A 1) h1
  rw [diagEntry_kilmerMartinMap, Fin.sum_univ_two]
  simp only [Fin.val_one, Fin.val_zero, mul_zero, pow_zero, Complex.one_re, mul_one, pow_one,
    hω, star_neg, star_one, Complex.neg_re, Complex.one_re]
  rw [hs0, hs1]
  norm_num

end NegativeDiagonalWitness

/-! ### 5. Single-Nonzero Tensors and Rank-One Truncation -/

section SingleNonzero

private lemma singularValues_dftSlice_of_single_nonzero {m n p : ℕ} {A : Tensor3 m n p}
    (i₀ : Fin m) (j₀ : Fin n) (k₀ : Fin p)
    (hother : ∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → A i j k = 0)
    (l : Fin p) (r : Fin (min m n)) :
    (Matrix.toEuclideanLin (dftSlice A l)).singularValues r =
      if (r : ℕ) = 0 then |A i₀ j₀ k₀| else 0 := by
  have : NeZero m := ⟨i₀.pos.ne'⟩
  have : NeZero n := ⟨j₀.pos.ne'⟩
  have : NeZero p := ⟨k₀.pos.ne'⟩
  have : NeZero (min m n) := ⟨Nat.ne_of_gt (lt_min (NeZero.pos m) (NeZero.pos n))⟩
  have hω_unit : dftOmega p ∈ unitary ℂ := by
    rw [Unitary.mem_iff, RCLike.star_def, RCLike.conj_mul, mul_comm, RCLike.conj_mul,
      norm_dftOmega p]
    simp
  have hslice_entry (i : Fin m) (j : Fin n) :
      dftSlice A l i j =
        if i = i₀ ∧ j = j₀ then dftOmega p ^ ((l : ℕ) * (k₀ : ℕ)) * (A i₀ j₀ k₀ : ℂ) else 0 := by
    rw [dftSlice_apply, Finset.sum_eq_single k₀]
    · split_ifs with hij
      · rw [hij.1, hij.2]
      · have hne : (i, j, k₀) ≠ (i₀, j₀, k₀) :=
          fun h ↦ hij ⟨congrArg Prod.fst h, congrArg (fun x ↦ x.2.1) h⟩
        simp [hother i j k₀ hne]
    · intro q _ hq
      have hne : (i, j, q) ≠ (i₀, j₀, k₀) := fun h ↦ hq (congrArg (fun x ↦ x.2.2) h)
      simp [hother i j q hne]
    · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
  let sgn : ℂ := if 0 ≤ A i₀ j₀ k₀ then 1 else -1
  let z : ℂ := dftOmega p ^ ((l : ℕ) * (k₀ : ℕ)) * sgn
  have hz_unit : z ∈ unitary ℂ := by
    refine Submonoid.mul_mem _ (Submonoid.pow_mem _ hω_unit _) ?_
    dsimp [sgn]; split_ifs <;> simp [Unitary.mem_iff]
  have hz_mul :
      z * ((|A i₀ j₀ k₀| : ℝ) : ℂ) =
        dftOmega p ^ ((l : ℕ) * (k₀ : ℕ)) * (A i₀ j₀ k₀ : ℂ) := by
    dsimp [z, sgn]
    split_ifs with ha
    · rw [abs_of_nonneg ha, mul_one]
    · rw [abs_of_neg (not_le.mp ha), Complex.ofReal_neg]; ring
  let P : Matrix (Fin m) (Fin m) ℂ := (Equiv.swap (0 : Fin m) i₀).permMatrix ℂ
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (Function.update (1 : Fin m → ℂ) 0 z)
  let Q : Matrix (Fin n) (Fin n) ℂ := (Equiv.swap (0 : Fin n) j₀).permMatrix ℂ
  have hP : P ∈ Matrix.unitaryGroup (Fin m) ℂ := Matrix.permMatrix_mem_unitary _
  have hD : D ∈ Matrix.unitaryGroup (Fin m) ℂ :=
    Matrix.diagonal_update_one_mem_unitary_iff.mpr hz_unit
  have hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ := Matrix.permMatrix_mem_unitary _
  let U : Matrix.unitaryGroup (Fin m) ℂ := ⟨P * D, Submonoid.mul_mem _ hP hD⟩
  let V : Matrix.unitaryGroup (Fin n) ℂ := ⟨Q, hQ⟩
  let σ : Fin (min m n) → ℝ := fun t ↦ if t = 0 then |A i₀ j₀ k₀| else 0
  have hSVD : Matrix.IsUnitaryFullSVD (dftSlice A l) U σ V := by
    refine (Matrix.isUnitaryFullSVD_def _ U σ V).mpr ⟨fun t ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · dsimp [σ]; split_ifs <;> positivity
    · dsimp [σ]; by_cases hb : b = 0
      · subst hb
        have ha0 : a = 0 := Fin.ext (Nat.le_zero.mp (Fin.le_def.mp hab))
        rw [ha0]
      · rw [ite_eq_right hb]; split_ifs <;> positivity
    · ext i j
      rw [hslice_entry]
      have hDR (a : Fin m) (b : Fin n) :
          (D * Matrix.rectDiagMatrix (fun t ↦ (σ t : ℂ))) a b =
            if a = 0 ∧ b = 0 then
              dftOmega p ^ ((l : ℕ) * (k₀ : ℕ)) * (A i₀ j₀ k₀ : ℂ) else 0 := by
        rw [Matrix.diagonal_mul, Matrix.rectDiagMatrix_apply]
        by_cases hab : (a : ℕ) = (b : ℕ)
        · rw [dite_eq_left hab]
          by_cases ha0 : a = 0
          · subst ha0
            have hb0 : b = 0 := Fin.ext hab.symm
            subst hb0
            have hidx0 : (⟨(0 : ℕ), Nat.lt_min.2 ⟨Fin.pos (0 : Fin m),
                Fin.pos (0 : Fin n)⟩⟩ : Fin (min m n)) = 0 := rfl
            simp only [σ, Function.update_self, Fin.val_zero, hidx0, ↓reduceIte]
            exact hz_mul
          · have ht0 :
                (⟨(a : ℕ), Nat.lt_min.2 ⟨a.2, hab ▸ b.2⟩⟩ : Fin (min m n)) ≠ 0 :=
              fun ht ↦ ha0 (Fin.ext (by simpa using congrArg Fin.val ht))
            simp [σ, ht0, ha0]
        · rw [dite_eq_right hab, mul_zero]
          have hne : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; exact hab rfl
          rw [ite_eq_right hne]
      change (if i = i₀ ∧ j = j₀ then
            dftOmega p ^ ((l : ℕ) * (k₀ : ℕ)) * (A i₀ j₀ k₀ : ℂ) else 0) =
          ((P * D) * Matrix.rectDiagMatrix (fun t ↦ (σ t : ℂ)) * Qᴴ) i j
      rw [Matrix.mul_assoc P D, Matrix.mul_apply]
      have hPDR (b : Fin n) :
          (P * (D * Matrix.rectDiagMatrix (fun t ↦ (σ t : ℂ)))) i b =
            P i 0 * (if b = 0 then
              dftOmega p ^ ((l : ℕ) * (k₀ : ℕ)) * (A i₀ j₀ k₀ : ℂ) else 0) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · rw [hDR]; simp
        · intro a _ ha; rw [hDR]; simp [ha]
        · intro ha; exact absurd (Finset.mem_univ 0) ha
      simp_rw [hPDR]
      rw [Finset.sum_eq_single 0]
      · have hPi : P i 0 = if i = i₀ then 1 else 0 := by
          have hsw : Equiv.swap (0 : Fin m) i₀ i = 0 ↔ i = i₀ := by
            conv_lhs => rhs; rw [← Equiv.swap_apply_right (0 : Fin m) i₀]
            exact (Equiv.swap (0 : Fin m) i₀).injective.eq_iff
          simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hsw]
        have hQj : Qᴴ 0 j = if j = j₀ then 1 else 0 := by
          have hsw : Equiv.swap (0 : Fin n) j₀ j = 0 ↔ j = j₀ := by
            conv_lhs => rhs; rw [← Equiv.swap_apply_right (0 : Fin n) j₀]
            exact (Equiv.swap (0 : Fin n) j₀).injective.eq_iff
          simp [Q, Matrix.conjTranspose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hsw]
        rw [hPi, hQj]
        by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj]
      · intro b _ hb; simp [hb]
      · intro hb; exact absurd (Finset.mem_univ 0) hb
  exact (Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD r).symm.trans (by
    simp only [σ, Fin.ext_iff, Fin.val_zero])

/-- Closed form for `kilmerMartinMap A` when `A` has at most one nonzero entry at `(i₀, j₀, k₀)`. -/
theorem kilmerMartinMap_of_single_nonzero {m n p : ℕ} {A : Tensor3 m n p}
    (i₀ : Fin m) (j₀ : Fin n) (k₀ : Fin p)
    (hother : ∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → A i j k = 0) :
    kilmerMartinMap A = fun (i : Fin m) (j : Fin n) (k : Fin p) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 ∧ (k : ℕ) = 0 then |A i₀ j₀ k₀| else 0 := by
  have : NeZero m := ⟨i₀.pos.ne'⟩
  have : NeZero n := ⟨j₀.pos.ne'⟩
  have : NeZero p := ⟨k₀.pos.ne'⟩
  have : NeZero (min m n) := ⟨Nat.ne_of_gt (lt_min (NeZero.pos m) (NeZero.pos n))⟩
  have hslice_sv := singularValues_dftSlice_of_single_nonzero i₀ j₀ k₀ hother
  ext i j k
  by_cases hij : (i : ℕ) = (j : ℕ)
  · let r : Fin (min m n) := ⟨i, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩
    have hdiag : kilmerMartinMap A i j k = diagEntry (kilmerMartinMap A) r k := by
      rw [diagEntry_apply, show Fin.castLE (min_le_left m n) r = i from Fin.ext rfl,
        show Fin.castLE (min_le_right m n) r = j from Fin.ext hij]
    rw [hdiag]
    apply Complex.ofReal_injective
    rw [ofReal_diagEntry_kilmerMartinMap]
    simp only [svdDiagSlice_apply, Fin.val_castLE, ↓reduceIte]
    by_cases hr0 : r = 0
    · have hi0 : (i : ℕ) = 0 := congrArg Fin.val hr0
      have hj0 : (j : ℕ) = 0 := hij.symm.trans hi0
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      have hterm : (∑ l : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) *
          ((Matrix.toEuclideanLin (dftSlice A l)).singularValues (0 : ℕ) : ℂ)) =
          (∑ l : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ))) *
            ((|A i₀ j₀ k₀| : ℝ) : ℂ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl0 :
            (Matrix.toEuclideanLin (dftSlice A l)).singularValues (0 : ℕ) = |A i₀ j₀ k₀| := by
          simpa using hslice_sv l 0
        rw [hl0]
      rw [hr0]
      change (1 / (p : ℂ)) * (∑ l : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) *
          ((Matrix.toEuclideanLin (dftSlice A l)).singularValues (0 : ℕ) : ℂ)) = _
      rw [hterm, sum_star_dftOmega_pow k, hi0, hj0]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Fin.val_zero, ↓reduceIte, and_self]
        field_simp [hpC]
      · have hkval : (k : ℕ) ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        simp [hkval]
    · have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      have hr_val0 : (r : ℕ) ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      have hsum0 : (∑ l : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) *
          ((Matrix.toEuclideanLin (dftSlice A l)).singularValues (r : ℕ) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hsv : (Matrix.toEuclideanLin (dftSlice A l)).singularValues r = 0 := by
          rw [hslice_sv l r, ite_eq_right hr_val0]
        change (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) *
          ((Matrix.toEuclideanLin (dftSlice A l)).singularValues r : ℂ) = 0
        rw [hsv, Complex.ofReal_zero, mul_zero]
      rw [hsum0, mul_zero]
      simp [hi0]
  · rw [isFDiagonal_kilmerMartinMap A i j k hij]
    have hne : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0 ∧ (k : ℕ) = 0) := by
      rintro ⟨hi, hj, _⟩; exact hij (hi.trans hj.symm)
    rw [ite_eq_right hne]

/-- Every third-order tensor with exactly one nonzero entry has T-rank `1`. -/
theorem tRank_eq_one_of_single_nonzero {m n p : ℕ} {A : Tensor3 m n p}
    (i₀ : Fin m) (j₀ : Fin n) (k₀ : Fin p)
    (hne : A i₀ j₀ k₀ ≠ 0)
    (hother : ∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → A i j k = 0) :
    tRank A = 1 := by
  have : NeZero m := ⟨i₀.pos.ne'⟩
  have : NeZero n := ⟨j₀.pos.ne'⟩
  have : NeZero p := ⟨k₀.pos.ne'⟩
  rw [tRank_eq_card_kilmerMartinMap_ne_zero]
  have hS := kilmerMartinMap_of_single_nonzero i₀ j₀ k₀ hother
  have hfilter :
      (Finset.univ.filter fun ijk : Fin m × Fin n × Fin p ↦
        kilmerMartinMap A ijk.1 ijk.2.1 ijk.2.2 ≠ 0) = {(0, 0, 0)} := by
    ext ⟨i, j, k⟩
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_singleton,
      Prod.mk.injEq]
    by_cases h : (i : ℕ) = 0 ∧ (j : ℕ) = 0 ∧ (k : ℕ) = 0
    · rw [ite_eq_left h]
      rcases h with ⟨hi, hj, hk⟩
      simp only [abs_ne_zero.mpr hne, not_false_eq_true, true_iff]
      exact ⟨Fin.ext hi, Fin.ext hj, Fin.ext hk⟩
    · rw [ite_eq_right h]
      simp only [not_true_eq_false, false_iff, not_and]
      rintro rfl rfl rfl
      exact h ⟨rfl, rfl, rfl⟩
  rw [hfilter, Finset.card_singleton]

/-- The rank-one truncated T-SVD `truncTSVD A 1` of any nonzero tensor `A` has T-rank `1`. -/
theorem tRank_truncTSVD_one_eq_one {m n p : ℕ} {A : Tensor3 m n p} (hA : A ≠ 0) :
    tRank (truncTSVD A 1) = 1 := by
  have hm : 0 < m := by
    by_contra hm0
    exact hA (by ext i; exact (Nat.eq_zero_of_not_pos hm0 ▸ i).elim0)
  have hn : 0 < n := by
    by_contra hn0
    exact hA (by ext i j; exact (Nat.eq_zero_of_not_pos hn0 ▸ j).elim0)
  have hp : 0 < p := by
    by_contra hp0
    exact hA (by ext i j k; exact (Nat.eq_zero_of_not_pos hp0 ▸ k).elim0)
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  have hequiv : IsOrthogonallyEquivalent (truncTSVD A 1) (kilmerMartinMapTrunc A 1) :=
    ⟨kilmerMartinU A, kilmerMartinV A, isOrthogonalTensor_kilmerMartinU A,
      isOrthogonalTensor_kilmerMartinV A, truncTSVD_def A 1⟩
  rw [tRank_eq_of_isOrthogonallyEquivalent hequiv]
  refine tRank_eq_one_of_single_nonzero 0 0 0 ?_ fun i j k hne ↦ ?_
  · rw [kilmerMartinMapTrunc_one_apply]
    simpa [largestSingularValue_eq_zero_iff] using hA
  · rw [kilmerMartinMapTrunc_one_apply]
    have hne' : ¬ (i = 0 ∧ j = 0 ∧ k = 0) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    rw [ite_eq_right hne']

/-- The rank-one truncated T-SVD `truncTSVD A 1` of any tensor `A` has T-rank at most `1`. -/
theorem tRank_truncTSVD_one_le {m n p : ℕ} (A : Tensor3 m n p) :
    tRank (truncTSVD A 1) ≤ 1 := by
  by_cases hA : A = 0
  · subst hA
    rw [truncTSVD_zero_left, tRank_zero]
    exact Nat.zero_le 1
  · exact (tRank_truncTSVD_one_eq_one hA).le

end SingleNonzero

/-! ### 6. Subadditivity of `largestSingularValue` and Entrywise Bounds -/

section SubadditivityAndBounds

/-- Subadditivity of the largest singular value for third-order tensors. -/
theorem largestSingularValue_add_le {m n p : ℕ} (A' A'' : Tensor3 m n p) :
    largestSingularValue (A' + A'') ≤ largestSingularValue A' + largestSingularValue A'' := by
  rcases Nat.eq_zero_or_pos (p * min m n) with h0 | hpos
  · have h1 := tensor3_eq_zero_of_mul_min_eq_zero h0 A'
    have h2 := tensor3_eq_zero_of_mul_min_eq_zero h0 A''
    subst h1 h2
    simp
  · have hm : 0 < m := lt_of_lt_of_le (Nat.pos_of_mul_pos_left hpos) (min_le_left m n)
    have hn : 0 < n := lt_of_lt_of_le (Nat.pos_of_mul_pos_left hpos) (min_le_right m n)
    have hp : 0 < p := Nat.pos_of_mul_pos_right hpos
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero n := ⟨hn.ne'⟩
    have : NeZero p := ⟨hp.ne'⟩
    rw [largestSingularValue_eq_avg_singularValues, largestSingularValue_eq_avg_singularValues,
      largestSingularValue_eq_avg_singularValues, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
    rw [dftSlice_add]
    exact singularValues_zero_matrix_add_le (dftSlice A' l) (dftSlice A'' l)

/-- The absolute value of every entry of a third-order tensor is bounded above by its largest
singular value. -/
theorem abs_apply_le_largestSingularValue {m n p : ℕ} (A : Tensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    |A i j k| ≤ largestSingularValue A := by
  have : NeZero m := ⟨i.pos.ne'⟩
  have : NeZero n := ⟨j.pos.ne'⟩
  have : NeZero p := ⟨k.pos.ne'⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_apply_eq_inv_dftSlice, norm_mul,
    show ‖(1 / (p : ℂ))‖ = 1 / (p : ℝ) by simp, largestSingularValue_eq_avg_singularValues]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    (by positivity)
  rw [norm_mul, norm_pow, norm_star, norm_dftOmega p, one_pow, one_mul]
  exact norm_matrix_apply_le_singularValues_zero (dftSlice A l) i j

/-- Entrywise bound by the largest singular value for f-diagonal tensors. -/
theorem abs_apply_le_largestSingularValue_of_isFDiagonal {m n p : ℕ} {A : Tensor3 m n p}
    (hA : IsFDiagonal A) (i : Fin m) (j : Fin n) (k : Fin p) :
    |A i j k| ≤ largestSingularValue A := by
  by_cases hij : (i : ℕ) = (j : ℕ)
  · exact abs_apply_le_largestSingularValue A i j k
  · rw [hA.apply k hij, abs_zero]
    exact largestSingularValue_nonneg A

/-- Entrywise bound for an f-diagonal tensor orthogonally equivalent to `A`. -/
theorem abs_apply_le_largestSingularValue_of_isOrthogonallyEquivalent_fDiagonal
    {m n p : ℕ} {A B : Tensor3 m n p}
    (hAB : IsOrthogonallyEquivalent A B) (hB : IsFDiagonal B)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    |B i j k| ≤ largestSingularValue A := by
  rw [largestSingularValue_eq_of_isOrthogonallyEquivalent hAB]
  exact abs_apply_le_largestSingularValue_of_isFDiagonal hB i j k

end SubadditivityAndBounds

end Papers.arxiv_2103_17259
