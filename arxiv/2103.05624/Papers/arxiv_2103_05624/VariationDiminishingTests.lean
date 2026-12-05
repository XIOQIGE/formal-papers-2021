module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, "Characterizing
   total positivity: single vector tests via Linear Complementarity, sign non-reversal, and
   variation diminution", arXiv:2103.05624, https://arxiv.org/abs/2103.05624 (published in
   Bull. London Math. Soc., 2022, DOI: https://doi.org/10.1112/blms.12601). Original paper
   copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SignRegularity.SignVariations
public import PaperLib.Analysis.TotalPositivity.OrderVariationDiminishing
public import Papers.arxiv_2103_05624.SignNonReversalTests

/-!
# Single-Vector Variation-Diminishing Tests for Total Positivity and Total Nonnegativity

Formalization of Section 4 (``) of Choudhury, "Characterizing total positivity:
single vector tests via Linear Complementarity, sign non-reversal, and variation diminution"
(`arXiv:2103.05624`), proved under standard Lean axioms.

## Main declarations

* Strict variation-diminishing guard equivalence for `n ≤ m`, `1 ≤ m`:
  `Papers.arxiv_2103_05624.hasStrictVariationDiminishingAt_iff_of_le`.
* Single-vector variation-diminishing characterizations of total positivity:
  `Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_vd_of_isWeakAltSign`,
  `Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_variationDiminishing`,
  `Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_variationDiminishing_col`.
* Single-vector variation-diminishing characterizations of total nonnegativity:
  `Papers.arxiv_2103_05624.isTotallyNonnegRect_tfae_singleVector_variationDiminishing`,
  `Papers.arxiv_2103_05624.isTotallyNonnegRect_tfae_singleVector_variationDiminishing_altVec`.
* Concrete witnesses:
  `Papers.arxiv_2103_05624.exists_isTotallyPositive_singleVector_vd_finTwo`,
  `Papers.arxiv_2103_05624.exists_isTotallyNonnegRect_not_isTotallyPositive_vd_finThree`,
  `Papers.arxiv_2103_05624.exists_isTotallyPositive_mulVec_zero_vd_finOneTwo`.

## Source correspondence

* Definition 4.1 (`S^-`, `S^+`) -> proved in `PaperLib.Analysis.SignRegularity.SignVariations`
  (`Matrix.weakSignChanges`, `Matrix.strongSignChanges`).
* Theorem 4.2 (``) -> `(1) ↔ (2)` in
  `Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_variationDiminishing` (citing
  `Matrix.isTotallyPositive_iff_variationDiminishing` in
  `PaperLib.Analysis.TotalPositivity.OrderVariationDiminishing`).
* Theorem 4.3 (``) -> `(1) ↔ (2)` in
  `Papers.arxiv_2103_05624.isTotallyNonnegRect_tfae_singleVector_variationDiminishing` (citing
  `Matrix.isTotallyNonnegRect_iff_variationDiminishing` in
  `PaperLib.Analysis.TotalPositivity.OrderVariationDiminishing`).
* Eq. `` -> `Papers.arxiv_2103_05624.snrTestVec`.
* Theorem D (``) ->
  `Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_variationDiminishing`, with
  `Papers.arxiv_2103_05624.hasStrictVariationDiminishingAt_iff_of_le` verifying that omitting
  `A_r x^{A_r} ≠ 0` in `(3)` is automatic for square `r × r` submatrices (`r ≥ 1`).
* Remark 4.4 (`` applied to ``) ->
  `Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_vd_of_isWeakAltSign`,
  `Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_variationDiminishing_col`.
* Theorem 4.5 (``, eq. ``) ->
  `Papers.arxiv_2103_05624.isTotallyNonnegRect_tfae_singleVector_variationDiminishing`,
  `Papers.arxiv_2103_05624.isTotallyNonnegRect_tfae_singleVector_variationDiminishing_altVec`.

## Formalization Notes

None. Every statement in Section 4 holds literally as stated: in Theorem D(3), omitting
`A_r x^{A_r} ≠ 0` from the equality clause is valid because every contiguous submatrix `A_r`
is `r × r` with `r ≥ 1`, so `S^+(0) = r > r - 1 ≥ S^-(x^{A_r})` forces `A_r x^{A_r} ≠ 0`
automatically (`Papers.arxiv_2103_05624.hasStrictVariationDiminishingAt_iff_of_le`). In
contrast, `Ax ≠ 0` is necessary in Theorem D(2) when `m < n`
(`Papers.arxiv_2103_05624.exists_isTotallyPositive_mulVec_zero_vd_finOneTwo`).
-/

@[expose] public section

namespace Papers.arxiv_2103_05624

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Nonvanishing guard for `n ≤ m` and adjugate sign helpers -/

section Helpers

/-- For any real `m × n` matrix `B` with `1 ≤ m` and `n ≤ m`, the inequality
`strongSignChanges (B *ᵥ x) ≤ weakSignChanges x` already implies `B *ᵥ x ≠ 0`, so omitting
`B *ᵥ x ≠ 0` from the equality clause is equivalent to `B.HasStrictVariationDiminishingAt x`. -/
theorem hasStrictVariationDiminishingAt_iff_of_le {m n : ℕ} (hm : 1 ≤ m) (hnm : n ≤ m)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    B.HasStrictVariationDiminishingAt x ↔
      strongSignChanges (B *ᵥ x) ≤ weakSignChanges x ∧
        (strongSignChanges (B *ᵥ x) = weakSignChanges x →
          firstStrongSign (B *ᵥ x) = firstNonzeroSign x ∧
            lastStrongSign (B *ᵥ x) = lastNonzeroSign x) := by
  rw [hasStrictVariationDiminishingAt_def]
  refine ⟨fun h ↦ ⟨h.1, fun heq ↦ h.2 heq fun h0 ↦ ?_⟩, fun h ↦ ⟨h.1, fun heq _ ↦ h.2 heq⟩⟩
  have hle := h.1; have hsub := weakSignChanges_le_sub_one x
  rw [h0, strongSignChanges_zero] at hle; omega

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma contiguous_strictMono_fin {m r i₀ : ℕ} (hi : i₀ + r ≤ m) :
    StrictMono (fun a : Fin r ↦ (⟨i₀ + a.1, by omega⟩ : Fin m)) :=
  fun _ _ hab ↦ by change i₀ + _ < i₀ + _; omega

private lemma adjugate_mulVec_pos_of_isWeakAltSign_nonneg {s : ℕ}
    {B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hB : B.IsTotallyPositiveOfOrder s)
    {β : Fin (s + 1) → ℝ} (hβ0 : β ≠ 0) (hβ : ∀ j, 0 ≤ (-1 : ℝ) ^ j.1 * β j)
    (i : Fin (s + 1)) :
    0 < (-1 : ℝ) ^ i.1 * (B.adjugate *ᵥ β) i := by
  have hsum : (-1 : ℝ) ^ i.1 * (B.adjugate *ᵥ β) i =
      ∑ j : Fin (s + 1), (B.submatrix j.succAbove i.succAbove).det * ((-1 : ℝ) ^ j.1 * β j) := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjugate_fin_succ_eq_det_submatrix, pow_add,
      show (-1 : ℝ) ^ i.1 * ((-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ i.1 *
          (B.submatrix j.succAbove i.succAbove).det * β j) =
        ((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ i.1) *
          ((B.submatrix j.succAbove i.succAbove).det * ((-1 : ℝ) ^ j.1 * β j)) by ring,
      neg_one_pow_mul_self, one_mul]
  rw [hsum]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hβ0
  have hj₀_pos : 0 < (-1 : ℝ) ^ j₀.1 * β j₀ :=
    lt_of_le_of_ne (hβ j₀) (Ne.symm (mul_ne_zero (pow_ne_zero _ (by norm_num)) hj₀))
  exact lt_of_lt_of_le
    (mul_pos (hB le_rfl (Fin.strictMono_succAbove j₀) (Fin.strictMono_succAbove i)) hj₀_pos) <|
    Finset.single_le_sum
      (f := fun j : Fin (s + 1) ↦
        (B.submatrix j.succAbove i.succAbove).det * ((-1 : ℝ) ^ j.1 * β j))
      (fun j _ ↦ mul_nonneg
        (hB le_rfl (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove i)).le (hβ j))
      (Finset.mem_univ j₀)

private lemma det_pos_of_strictVD_adjugate_isWeakAltSign_nonneg {s : ℕ}
    {B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hB : B.IsTotallyPositiveOfOrder s)
    {β : Fin (s + 1) → ℝ} (hβ0 : β ≠ 0) (hβ : ∀ j, 0 ≤ (-1 : ℝ) ^ j.1 * β j)
    (hVD : B.HasStrictVariationDiminishingAt (B.adjugate *ᵥ β)) : 0 < B.det := by
  let v : Fin (s + 1) → ℝ := B.adjugate *ᵥ β
  have hv_pos : ∀ i, 0 < (-1 : ℝ) ^ i.1 * v i :=
    adjugate_mulVec_pos_of_isWeakAltSign_nonneg hB hβ0 hβ
  have hv_alt : IsAlternatingVec v := (isAlternatingVec_iff v).mpr ⟨
    fun i h0 ↦ by have hp := hv_pos i; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp,
    fun a b hab ↦ by
      have hmul := mul_pos (hv_pos a) (hv_pos b)
      have hpow : (-1 : ℝ) ^ a.1 * (-1 : ℝ) ^ b.1 = -1 := by
        rw [← hab, pow_add, pow_one, ← mul_assoc, neg_one_pow_mul_self, one_mul]
      rw [show ((-1 : ℝ) ^ a.1 * v a) * ((-1 : ℝ) ^ b.1 * v b) =
          ((-1 : ℝ) ^ a.1 * (-1 : ℝ) ^ b.1) * (v a * v b) by ring, hpow, neg_one_mul] at hmul
      linarith⟩
  have hv_sc : weakSignChanges v = s := by
    simpa using weakSignChanges_eq_sub_one_of_isAlternatingVec hv_alt
  have hv0_pos : 0 < v 0 := by simpa using hv_pos 0
  have hv_first : firstNonzeroSign v = 1 :=
    (firstNonzeroSign_eq_sign_zero_of_ne_zero (Nat.succ_pos s) hv0_pos.ne').trans
      (sign_pos hv0_pos)
  have hBv : B *ᵥ v = B.det • β := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  rw [hasStrictVariationDiminishingAt_iff] at hVD
  have hdet_ne : B.det ≠ 0 := fun h0 ↦ by
    have hle := hVD.1; rw [hBv, h0, zero_smul, strongSignChanges_zero, hv_sc] at hle; omega
  have hβ_max : strongSignChanges β = s := le_antisymm
    (by simpa using strongSignChanges_le_sub_one_of_ne_zero hβ0)
    ((le_strongSignChanges_iff_exists_strictMono hβ0 s).mpr
      ⟨id, 1, strictMono_id, fun t ↦ by simpa using hβ t⟩)
  have hBv_max : strongSignChanges (B *ᵥ v) = s := by
    rw [hBv, strongSignChanges_smul_of_ne_zero hdet_ne, hβ_max]
  have hβ_first : firstStrongSign β = 1 := by
    have hsg := sign_eq_firstStrongSign_of_strongSignChanges_eq hβ0 hβ_max strictMono_id
      (θ := 1) (fun t ↦ by simpa using hβ t)
    simpa using hsg.symm
  have hfirst : firstStrongSign (B *ᵥ v) = firstNonzeroSign v :=
    (hVD.2 (hBv_max.trans hv_sc.symm) (by rw [hBv]; exact smul_ne_zero hdet_ne hβ0)).1
  rw [hBv, firstStrongSign_smul, hβ_first, mul_one, hv_first] at hfirst
  exact sign_eq_one_iff.mp hfirst

private lemma det_pos_of_strictVD_adjugate_isWeakAltSign {s : ℕ}
    {B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hB : B.IsTotallyPositiveOfOrder s)
    {β : Fin (s + 1) → ℝ} (hβ : IsWeakAltSign β)
    (hVD : B.HasStrictVariationDiminishingAt (B.adjugate *ᵥ β)) : 0 < B.det := by
  obtain ⟨hβ0, hpos | hneg⟩ := (isWeakAltSign_iff).mp hβ
  · exact det_pos_of_strictVD_adjugate_isWeakAltSign_nonneg hB hβ0 hpos hVD
  · exact det_pos_of_strictVD_adjugate_isWeakAltSign_nonneg hB (neg_ne_zero.mpr hβ0)
      (fun j ↦ by simpa [mul_neg] using hneg j)
      (by rwa [mulVec_neg, hasStrictVariationDiminishingAt_neg_iff])

end Helpers

/-! ### 2. Single-vector strict variation-diminishing tests for total positivity -/

section TotalPositivityTests

/-- **Generalized single-vector strict variation-diminishing characterization of total positivity**:
for any family of weakly alternating-sign vectors `α r` (`1 ≤ r ≤ min m n`), a real `m × n`
matrix `A` is totally positive if and only if it satisfies strict variation diminution at every
nonzero vector, if and only if every contiguous `r × r` submatrix `A_r` (`1 ≤ r ≤ min m n`)
satisfies strict variation diminution (without an extra `A_r *ᵥ x ≠ 0` guard) at the single vector
`A_r.adjugate *ᵥ α r`. -/
theorem isTotallyPositive_tfae_singleVector_vd_of_isWeakAltSign {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (α : ∀ r, Fin r → ℝ)
    (hα : ∀ r, 1 ≤ r → r ≤ min m n → IsWeakAltSign (α r)) :
    List.TFAE
      [ A.IsTotallyPositive,
        ∀ x : Fin n → ℝ, x ≠ 0 → A.HasStrictVariationDiminishingAt x,
        ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ min m n → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
          let B := A.contiguousSubmatrix r hi hj
          let v := B.adjugate *ᵥ α r
          strongSignChanges (B *ᵥ v) ≤ weakSignChanges v ∧
            (strongSignChanges (B *ᵥ v) = weakSignChanges v →
              firstStrongSign (B *ᵥ v) = firstNonzeroSign v ∧
                lastStrongSign (B *ᵥ v) = lastNonzeroSign v) ] := by
  tfae_have 1 ↔ 2 := isTotallyPositive_iff_variationDiminishing A
  tfae_have 2 → 3 := fun h2 r hr1 hrmn i₀ j₀ hi hj ↦ by
    have hA : A.IsTotallyPositive := (isTotallyPositive_iff_variationDiminishing A).mpr h2
    let rows : Fin r → Fin m := fun a ↦ ⟨i₀ + a.1, by omega⟩
    let cols : Fin r → Fin n := fun b ↦ ⟨j₀ + b.1, by omega⟩
    have hrows := contiguous_strictMono_fin hi; have hcols := contiguous_strictMono_fin hj
    let B : Matrix (Fin r) (Fin r) ℝ := A.contiguousSubmatrix r hi hj
    have hB_eq : B = A.submatrix rows cols := contiguousSubmatrix_def A r hi hj
    have hB_det : 0 < B.det := by rw [hB_eq]; exact hA hrows hcols
    let v : Fin r → ℝ := B.adjugate *ᵥ α r
    have hBv_ne : B *ᵥ v ≠ 0 := by
      rw [show B *ᵥ v = B.det • α r by
        dsimp only [v]; rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]]
      exact smul_ne_zero hB_det.ne' ((isWeakAltSign_iff).mp (hα r hr1 hrmn)).1
    have hv_ne : v ≠ 0 := fun h0 ↦ hBv_ne (by simp [h0])
    have hext_ne : extendZero cols v ≠ 0 :=
      (extendZero_eq_zero_iff hcols.injective v).not.mpr hv_ne
    exact (hasStrictVariationDiminishingAt_iff_of_le hr1 le_rfl B v).mp <| by
      rw [hB_eq]; exact (h2 (extendZero cols v) hext_ne).submatrix hrows hcols
  tfae_have 3 → 1 := fun h3 ↦ by
    rw [isTotallyPositive_iff_ofOrder A le_rfl,
      isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
    have hrec : ∀ t : ℕ, t ≤ min m n → A.HasPosContiguousMinorsOfOrder t := fun t ↦ by
      induction t with
      | zero =>
        intro _ j hj _ _ _ _; have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; simp [det_isEmpty]
      | succ s ih =>
        intro hsk j hjs i₀ j₀ hi hj
        rcases lt_or_eq_of_le hjs with hlt | rfl
        · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hi hj
        · have hTPs : A.IsTotallyPositiveOfOrder s :=
            (isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder s A).mpr
              (ih (Nat.le_of_succ_le hsk))
          let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := A.contiguousSubmatrix (s + 1) hi hj
          have hB_TPs : B.IsTotallyPositiveOfOrder s := by
            dsimp only [B]; rw [contiguousSubmatrix_def]
            exact hTPs.submatrix (contiguous_strictMono_fin hi) (contiguous_strictMono_fin hj)
          exact det_pos_of_strictVD_adjugate_isWeakAltSign hB_TPs (hα (s + 1) (Nat.succ_pos s) hsk)
            ((hasStrictVariationDiminishingAt_iff_of_le (Nat.succ_pos s) le_rfl B _).mpr
              (h3 (Nat.succ_pos s) hsk hi hj))
    exact hrec (min m n) le_rfl
  tfae_finish

/-- **Single-vector strict variation-diminishing characterization of total positivity**: a real
`m × n` matrix `A` is totally positive if and only if it satisfies strict variation diminution at
every nonzero vector, if and only if every contiguous `r × r` submatrix `A_r` (`1 ≤ r ≤ min m n`)
satisfies the strict variation-diminishing inequality and end-sign agreement (without an extra
`A_r *ᵥ snrTestVec A_r ≠ 0` guard) at the single vector `snrTestVec A_r`. -/
theorem isTotallyPositive_tfae_singleVector_variationDiminishing {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    List.TFAE
      [ A.IsTotallyPositive,
        ∀ x : Fin n → ℝ, x ≠ 0 → A.HasStrictVariationDiminishingAt x,
        ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ min m n → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
          let B := A.contiguousSubmatrix r hi hj
          let x := snrTestVec B
          strongSignChanges (B *ᵥ x) ≤ weakSignChanges x ∧
            (strongSignChanges (B *ᵥ x) = weakSignChanges x →
              firstStrongSign (B *ᵥ x) = firstNonzeroSign x ∧
                lastStrongSign (B *ᵥ x) = lastNonzeroSign x) ] := by
  let α : ∀ r, Fin r → ℝ
    | 0 => Fin.elim0
    | _ + 1 => Pi.single 0 1
  have hα : ∀ r, 1 ≤ r → r ≤ min m n → IsWeakAltSign (α r) := fun r hr1 _ ↦ by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact isWeakAltSign_single (0 : Fin (s + 1))
  have htfae := isTotallyPositive_tfae_singleVector_vd_of_isWeakAltSign A α hα
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 1 ↔ 3 := (htfae.out 1 3).trans <|
    ⟨fun h r hr1 hrmn _ _ hi hj ↦ by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        simpa only [α, ← snrTestVec_def] using h hr1 hrmn hi hj,
      fun h r hr1 hrmn _ _ hi hj ↦ by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        simpa only [α, ← snrTestVec_def] using h hr1 hrmn hi hj⟩
  tfae_finish

/-- **Adjugate-column specialization of the single-vector strict variation-diminishing test**: for
any choice of column indices `j r : Fin r` (`1 ≤ r ≤ min m n`), a real `m × n` matrix `A` is
totally positive if and only if it satisfies strict variation diminution at every nonzero vector,
if and only if every contiguous `r × r` submatrix `A_r` (`1 ≤ r ≤ min m n`) satisfies strict
variation diminution (without an extra `A_r *ᵥ x ≠ 0` guard) at the `(j r)`-th column
`A_r.adjugate *ᵥ Pi.single (j r) 1` of its adjugate. -/
theorem isTotallyPositive_tfae_singleVector_variationDiminishing_col {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : ∀ r, 1 ≤ r → r ≤ min m n → Fin r) :
    List.TFAE
      [ A.IsTotallyPositive,
        ∀ x : Fin n → ℝ, x ≠ 0 → A.HasStrictVariationDiminishingAt x,
        ∀ ⦃r : ℕ⦄ (hr1 : 1 ≤ r) (hrmn : r ≤ min m n)
          ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
          let B := A.contiguousSubmatrix r hi hj
          let v := B.adjugate *ᵥ Pi.single (j r hr1 hrmn) 1
          strongSignChanges (B *ᵥ v) ≤ weakSignChanges v ∧
            (strongSignChanges (B *ᵥ v) = weakSignChanges v →
              firstStrongSign (B *ᵥ v) = firstNonzeroSign v ∧
                lastStrongSign (B *ᵥ v) = lastNonzeroSign v) ] := by
  classical
  let α : ∀ r, Fin r → ℝ := fun r ↦
    if h : 1 ≤ r ∧ r ≤ min m n then Pi.single (j r h.1 h.2) 1 else 0
  have hα : ∀ r, 1 ≤ r → r ≤ min m n → IsWeakAltSign (α r) := fun r hr1 hrmn ↦ by
    dsimp only [α]; rw [dite_eq_left ⟨hr1, hrmn⟩]; exact isWeakAltSign_single (j r hr1 hrmn)
  have htfae := isTotallyPositive_tfae_singleVector_vd_of_isWeakAltSign A α hα
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 1 ↔ 3 := (htfae.out 1 3).trans <| by
    refine ⟨fun h r hr1 hrmn i₀ j₀ hi hj ↦ ?_, fun h r hr1 hrmn i₀ j₀ hi hj ↦ ?_⟩
    · have h' := h hr1 hrmn hi hj
      dsimp only [α] at h'; rwa [dite_eq_left ⟨hr1, hrmn⟩] at h'
    · dsimp only [α]; rw [dite_eq_left ⟨hr1, hrmn⟩]; exact h hr1 hrmn hi hj
  tfae_finish

end TotalPositivityTests

/-! ### 3. Single-vector weak variation-diminishing tests for total nonnegativity -/

section TotalNonnegTests

private lemma alternating_sign_decomp {s : ℕ} {α : Fin (s + 1) → ℝ} (hα : IsAlternatingVec α) :
    ∀ j : Fin (s + 1), α j = (-1 : ℝ) ^ j.1 * (SignType.sign (α 0) : ℝ) * |α j| := by
  rw [isAlternatingVec_iff] at hα
  have hind : ∀ (m : ℕ) (hm : m < s + 1),
      α ⟨m, hm⟩ = (-1 : ℝ) ^ m * (SignType.sign (α 0) : ℝ) * |α ⟨m, hm⟩| := fun m ↦ by
    induction m with
    | zero =>
      intro _; change α 0 = (-1 : ℝ) ^ 0 * (SignType.sign (α 0) : ℝ) * |α 0|
      rcases lt_or_gt_of_ne (hα.1 0) with h | h
      · rw [pow_zero, one_mul, sign_neg h, SignType.coe_neg_one, abs_of_neg h]; ring
      · rw [pow_zero, one_mul, sign_pos h, SignType.coe_one, abs_of_pos h]; ring
    | succ m ih =>
      intro hm; have ih' := ih (by omega)
      have hneg_prod := hα.2 ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
      have hne_m : 0 < |α ⟨m, by omega⟩| := abs_pos.mpr (hα.1 ⟨m, by omega⟩)
      have hpow_or : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
        rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
        · left; rw [ht, ← two_mul, pow_mul, neg_one_sq, one_pow]
        · right; rw [ht, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
      have hs_or : (SignType.sign (α 0) : ℝ) = 1 ∨ (SignType.sign (α 0) : ℝ) = -1 := by
        rcases lt_or_gt_of_ne (hα.1 0) with h | h
        · right; rw [sign_neg h, SignType.coe_neg_one]
        · left; rw [sign_pos h, SignType.coe_one]
      rcases hpow_or with hp | hp <;> rcases hs_or with hs | hs
      · have : 0 < α ⟨m, by omega⟩ := by rw [ih', hp, hs]; linarith
        rw [pow_succ, hp, hs, abs_of_neg (by nlinarith : α ⟨m + 1, hm⟩ < 0)]; ring
      · have : α ⟨m, by omega⟩ < 0 := by rw [ih', hp, hs]; linarith
        rw [pow_succ, hp, hs, abs_of_pos (by nlinarith : 0 < α ⟨m + 1, hm⟩)]; ring
      · have : α ⟨m, by omega⟩ < 0 := by rw [ih', hp, hs]; linarith
        rw [pow_succ, hp, hs, abs_of_pos (by nlinarith : 0 < α ⟨m + 1, hm⟩)]; ring
      · have : 0 < α ⟨m, by omega⟩ := by rw [ih', hp, hs]; linarith
        rw [pow_succ, hp, hs, abs_of_neg (by nlinarith : α ⟨m + 1, hm⟩ < 0)]; ring
  intro j; exact hind j.1 j.2

private lemma det_nonneg_of_weakVD_adjugate_altSignOrthant {s : ℕ}
    {B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hB : B.IsTotallyNonnegOfOrder s)
    {α : Fin (s + 1) → ℝ} (hα : α ∈ altSignOrthant (s + 1))
    (hVD : B.HasWeakVariationDiminishingAt (B.adjugate *ᵥ α)) : 0 ≤ B.det := by
  have hα_pair := (mem_altSignOrthant_iff).mp hα
  have hα_alt : IsAlternatingVec α := (isAlternatingVec_iff _).mpr hα_pair
  by_contra hneg; push Not at hneg
  let η : SignType := SignType.sign (α 0)
  have hη_ne : η ≠ 0 := sign_ne_zero.mpr (hα_pair.1 0)
  have hη_coe_sq : (η : ℝ) * (η : ℝ) = 1 := by
    cases hη : η with
    | zero => exact absurd hη hη_ne
    | pos => simp
    | neg => simp
  let S (i : Fin (s + 1)) : ℝ :=
    ∑ j : Fin (s + 1), |α j| * (B.submatrix j.succAbove i.succAbove).det
  have hnn (i j : Fin (s + 1)) : 0 ≤ |α j| * (B.submatrix j.succAbove i.succAbove).det :=
    mul_nonneg (abs_nonneg _)
      (hB le_rfl (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove i))
  have hS_pos (i : Fin (s + 1)) : 0 < S i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hnn i j) fun hS0 ↦ by
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn i j).mp hS0.symm
      have hrow0 (j : Fin (s + 1)) : B.adjugate i j = 0 := by
        rw [adjugate_fin_succ_eq_det_submatrix, (mul_eq_zero.mp (hall0 j
          (Finset.mem_univ j))).resolve_left (abs_ne_zero.mpr (hα_pair.1 j)), mul_zero]
      rw [← show (B.adjugate * B) i i = B.det by
        rw [adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one],
        Matrix.mul_apply] at hneg
      exact hneg.ne (Finset.sum_eq_zero fun j _ ↦ by rw [hrow0 j, zero_mul])
  let z : Fin (s + 1) → ℝ := B.adjugate *ᵥ α
  have hz_eq : z = fun i ↦ (-1 : ℝ) ^ i.1 * (η : ℝ) * S i := by
    ext i; simp only [z, mulVec, dotProduct, S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [adjugate_fin_succ_eq_det_submatrix, alternating_sign_decomp hα_alt j,
      add_comm j.1 i.1, pow_add]
    rw [show (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ j.1 * (B.submatrix j.succAbove i.succAbove).det *
        ((-1 : ℝ) ^ j.1 * (η : ℝ) * |α j|) = ((-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ j.1) *
        ((-1 : ℝ) ^ i.1 * (η : ℝ) * (|α j| * (B.submatrix j.succAbove i.succAbove).det)) by ring,
      neg_one_pow_mul_self, one_mul]
  have hz_nz : ∀ i : Fin (s + 1), z i ≠ 0 := fun i ↦ by
    rw [hz_eq]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_)
      (hS_pos i).ne'
    cases hη : η with
    | zero => exact absurd hη hη_ne
    | pos => simp
    | neg => simp
  have hz_alt : IsAlternatingVec z := (isAlternatingVec_iff z).mpr ⟨hz_nz, fun a b hab ↦ by
    rw [hz_eq, show ((-1 : ℝ) ^ a.1 * (η : ℝ) * S a) * ((-1 : ℝ) ^ b.1 * (η : ℝ) * S b) =
        ((-1 : ℝ) ^ a.1 * (-1 : ℝ) ^ b.1) * ((η : ℝ) * (η : ℝ)) * (S a * S b) by ring,
      show (-1 : ℝ) ^ a.1 * (-1 : ℝ) ^ b.1 = -1 by
        rw [← hab, pow_add, pow_one, ← mul_assoc, neg_one_pow_mul_self, one_mul],
      hη_coe_sq, mul_one, neg_one_mul]
    exact neg_lt_zero.mpr (mul_pos (hS_pos a) (hS_pos b))⟩
  have hBz : B *ᵥ z = B.det • α := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  rw [hasWeakVariationDiminishingAt_iff] at hVD
  have hfirst : firstNonzeroSign (B *ᵥ z) = firstNonzeroSign z := (hVD.2 (by
      rw [hBz, weakSignChanges_smul_of_ne_zero hneg.ne,
        weakSignChanges_eq_sub_one_of_isAlternatingVec hα_alt,
        weakSignChanges_eq_sub_one_of_isAlternatingVec hz_alt])
    fun h0 ↦ by have := congrFun h0 0; rw [hBz] at this
                exact mul_ne_zero hneg.ne (hα_pair.1 0) (by simpa using this)).1
  rw [hBz, firstNonzeroSign_smul, sign_neg hneg,
    firstNonzeroSign_eq_sign_zero_of_ne_zero (Nat.succ_pos s) (hα_pair.1 0),
    firstNonzeroSign_eq_sign_zero_of_ne_zero (Nat.succ_pos s) (hz_nz 0), hz_eq] at hfirst
  simp only [pow_zero, one_mul, neg_one_mul] at hfirst
  have hz0_sign : SignType.sign ((η : ℝ) * S ⟨0, Nat.succ_pos s⟩) = η := by
    cases hη : η with
    | zero => exact absurd hη hη_ne
    | neg =>
      have hcoe : (SignType.neg : ℝ) = -1 := rfl
      rw [hcoe, neg_one_mul, sign_neg (neg_lt_zero.mpr (hS_pos ⟨0, Nat.succ_pos s⟩))]; rfl
    | pos =>
      have hcoe : (SignType.pos : ℝ) = 1 := rfl
      rw [hcoe, one_mul, sign_pos (hS_pos ⟨0, Nat.succ_pos s⟩)]; rfl
  rw [hz0_sign] at hfirst
  exact hη_ne (SignType.neg_eq_self_iff.mp hfirst)

/-- **Single-vector weak variation-diminishing characterization of total nonnegativity**: for any
fixed family `α r ∈ altSignOrthant r` (`1 ≤ r ≤ min m n`), a real `m × n` matrix `A` is totally
nonnegative if and only if it satisfies weak variation diminution at every vector `x : Fin n → ℝ`,
if and only if every `r × r` submatrix `A_r` (`1 ≤ r ≤ min m n`) satisfies weak variation
diminution at the single vector `A_r.adjugate *ᵥ α r`. -/
theorem isTotallyNonnegRect_tfae_singleVector_variationDiminishing {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (α : ∀ r, Fin r → ℝ)
    (hα : ∀ r, 1 ≤ r → r ≤ min m n → α r ∈ altSignOrthant r) :
    List.TFAE
      [ A.IsTotallyNonnegRect,
        ∀ x : Fin n → ℝ, A.HasWeakVariationDiminishingAt x,
        ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ min m n → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
          StrictMono rows → StrictMono cols →
            (A.submatrix rows cols).HasWeakVariationDiminishingAt
              ((A.submatrix rows cols).adjugate *ᵥ α r) ] := by
  tfae_have 1 ↔ 2 := isTotallyNonnegRect_iff_variationDiminishing A
  tfae_have 2 → 3 := fun h2 _ _ _ _ _ hrows hcols ↦ (h2 _).submatrix hrows hcols
  tfae_have 3 → 1 := fun h3 ↦ by
    rw [isTotallyNonnegRect_iff_ofOrder A le_rfl]
    have hrec : ∀ t : ℕ, t ≤ min m n → A.IsTotallyNonnegOfOrder t := fun t ↦ by
      induction t with
      | zero =>
        intro _ j hj _ _ _ _; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0; simp [det_isEmpty]
      | succ s ih =>
        intro hsk j hjs rows cols hrows hcols
        rcases lt_or_eq_of_le hjs with hlt | rfl
        · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hrows hcols
        · have hB_t := (ih (Nat.le_of_succ_le hsk)).submatrix hrows hcols
          exact det_nonneg_of_weakVD_adjugate_altSignOrthant hB_t
            (hα (s + 1) (Nat.succ_pos s) hsk) (h3 (Nat.succ_pos s) hsk hrows hcols)
    exact hrec (min m n) le_rfl
  tfae_finish

/-- **Canonical `altVec` specialization of the single-vector weak variation-diminishing test**: a
real `m × n` matrix `A` is totally nonnegative if and only if it satisfies weak variation
diminution at every vector, if and only if every `r × r` submatrix `A_r` (`1 ≤ r ≤ min m n`)
satisfies weak variation diminution at `A_r.adjugate *ᵥ altVec r`. -/
theorem isTotallyNonnegRect_tfae_singleVector_variationDiminishing_altVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    List.TFAE
      [ A.IsTotallyNonnegRect,
        ∀ x : Fin n → ℝ, A.HasWeakVariationDiminishingAt x,
        ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ min m n → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
          StrictMono rows → StrictMono cols →
            (A.submatrix rows cols).HasWeakVariationDiminishingAt
              ((A.submatrix rows cols).adjugate *ᵥ altVec r) ] :=
  isTotallyNonnegRect_tfae_singleVector_variationDiminishing A
    (fun r ↦ (altVec r : Fin r → ℝ)) fun r _ _ ↦
    (mem_altSignOrthant_iff).mpr ((isAlternatingVec_iff _).mp (isAlternatingVec_altVec r))

end TotalNonnegTests

/-! ### 4. Concrete `Fin 2`, `Fin 3`, and `Fin 1 × Fin 2` witnesses -/

section Witnesses

private lemma strictMono_fin_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) : f = id := by
  have hle : ∀ d : ℕ, ∀ i : Fin k, k - 1 - i.1 = d → (f i).1 ≤ i.1 := fun d ↦ by
    induction d with
    | zero => intro i _; exact Nat.le_of_lt_succ (by have := (f i).2; omega)
    | succ d ih =>
      intro i hd
      have h1 : (f i).1 < (f ⟨i.1 + 1, by omega⟩).1 := hf (Nat.lt_succ_self _)
      have h2 := ih ⟨i.1 + 1, by omega⟩ (by dsimp; omega); dsimp at h2; omega
  have hge : ∀ m : ℕ, ∀ i : Fin k, i.1 = m → i.1 ≤ (f i).1 := fun m ↦ by
    induction m with
    | zero => intro i hi; rw [hi]; exact Nat.zero_le _
    | succ m ih =>
      intro i hi
      have h1 : (f ⟨m, by omega⟩).1 < (f i).1 :=
        hf (show (⟨m, by omega⟩ : Fin k) < i by change m < i.1; omega)
      have h2 := ih ⟨m, by omega⟩ rfl; dsimp at h2; omega
  exact funext fun i ↦ Fin.ext (le_antisymm (hle _ i rfl) (hge _ i rfl))

/-- Concrete `Fin 2` witness for the single-vector strict variation-diminishing characterization of
total positivity: the symmetric matrix with rows `(2, 1)` and `(1, 2)` is totally positive and
satisfies both full strict variation diminution and the contiguous single-vector test at
`snrTestVec`. -/
theorem exists_isTotallyPositive_singleVector_vd_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsTotallyPositive ∧
        (∀ x : Fin 2 → ℝ, x ≠ 0 → A.HasStrictVariationDiminishingAt x) ∧
        ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ 2 → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ 2) (hj : j₀ + r ≤ 2),
          let B := A.contiguousSubmatrix r hi hj
          let x := snrTestVec B
          strongSignChanges (B *ᵥ x) ≤ weakSignChanges x ∧
            (strongSignChanges (B *ᵥ x) = weakSignChanges x →
              firstStrongSign (B *ᵥ x) = firstNonzeroSign x ∧
                lastStrongSign (B *ᵥ x) = lastNonzeroSign x) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hTP : A.IsTotallyPositive := by
    rw [isTotallyPositive_iff_hasPosContiguousMinors]; intro k i₀ j₀ hi hj
    have hk : k ≤ 2 := by omega
    interval_cases k
    · simp [contiguousSubmatrix_def, det_isEmpty]
    · rw [contiguousSubmatrix_def, det_fin_one]
      have ⟨_, _⟩ : i₀ < 2 ∧ j₀ < 2 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
    · rw [contiguousSubmatrix_def, det_fin_two]
      obtain ⟨rfl, rfl⟩ : i₀ = 0 ∧ j₀ = 0 := by omega
      norm_num [A]
  have htfae := isTotallyPositive_tfae_singleVector_variationDiminishing A
  refine ⟨A, hTP, (htfae.out 1 2).mp hTP, ?_⟩
  nth_rw 1 [← min_self (2 : ℕ)]; exact (htfae.out 1 3).mp hTP

/-- Concrete `Fin 3` separating witness between total nonnegativity and total positivity: the
matrix with rows `(3, 2, 1)`, `(2, 2, 2)`, `(1, 2, 3)` is totally nonnegative with determinant `0`,
so every `r × r` submatrix (`1 ≤ r ≤ 3`) satisfies weak variation diminution at
`adj(A_r) *ᵥ altVec r`, while `A` is not totally positive and explicitly violates the
single-vector strict variation-diminishing inequality at `snrTestVec A` (`3 > 2`). -/
theorem exists_isTotallyNonnegRect_not_isTotallyPositive_vd_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsTotallyNonnegRect ∧ ¬ A.IsTotallyPositive ∧
        (∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ 3 → ∀ ⦃rows cols : Fin r → Fin 3⦄,
          StrictMono rows → StrictMono cols →
            (A.submatrix rows cols).HasWeakVariationDiminishingAt
              ((A.submatrix rows cols).adjugate *ᵥ altVec r)) ∧
        weakSignChanges (snrTestVec A) < strongSignChanges (A *ᵥ snrTestVec A) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1
    | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 2
    | 2, 0 => 1 | 2, 1 => 2 | _, _ => 3
  have hdet : A.det = 0 := by rw [det_fin_three]; norm_num [A]
  have hTP2 : A.IsTotallyPositiveOfOrder 2 := by
    rw [isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]; intro k hk i₀ j₀ hi hj
    interval_cases k
    · simp [contiguousSubmatrix_def, det_isEmpty]
    · rw [contiguousSubmatrix_def, det_fin_one]
      have ⟨_, _⟩ : i₀ < 3 ∧ j₀ < 3 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
    · rw [contiguousSubmatrix_def, det_fin_two]
      have ⟨_, _⟩ : i₀ < 2 ∧ j₀ < 2 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
  have hTN : A.IsTotallyNonnegRect := by
    rw [isTotallyNonnegRect_iff_ofOrder A le_rfl]; intro k hk rows cols hrows hcols
    have hk3 : k ≤ 3 := by simpa using hk
    rcases lt_or_eq_of_le hk3 with hlt | rfl
    · exact (hTP2 (by omega : k ≤ 2) hrows hcols).le
    · rw [strictMono_fin_eq_id hrows, strictMono_fin_eq_id hcols, submatrix_id_id, hdet]
  have hnotTP : ¬ A.IsTotallyPositive := fun h ↦ by linarith [h.det_pos]
  have hAz : A *ᵥ snrTestVec A = 0 := by
    rw [snrTestVec_def, mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]
  have hlt : weakSignChanges (snrTestVec A) < strongSignChanges (A *ᵥ snrTestVec A) := by
    rw [hAz, strongSignChanges_zero]; have hle := weakSignChanges_le_sub_one (snrTestVec A); omega
  have htfae := isTotallyNonnegRect_tfae_singleVector_variationDiminishing_altVec A
  refine ⟨A, hTN, hnotTP, ?_, hlt⟩
  nth_rw 1 [← min_self (3 : ℕ)]; exact (htfae.out 1 3).mp hTN

/-- Concrete `Fin 1 × Fin 2` witness showing that the `A *ᵥ x ≠ 0` guard in the equality clause of
full rectangular strict variation diminution is genuinely necessary when `m < n`: the `1 × 2`
all-ones matrix is totally positive and maps `x = ![1, -1] ≠ 0` to `0`, achieving
`strongSignChanges (A *ᵥ x) = 1 = weakSignChanges x` while `firstStrongSign (A *ᵥ x) = 0 ≠ 1 =
firstNonzeroSign x`. -/
theorem exists_isTotallyPositive_mulVec_zero_vd_finOneTwo :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      A.IsTotallyPositive ∧ x ≠ 0 ∧ A *ᵥ x = 0 ∧
        strongSignChanges (A *ᵥ x) = weakSignChanges x ∧
        firstStrongSign (A *ᵥ x) ≠ firstNonzeroSign x := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let x : Fin 2 → ℝ := ![1, -1]
  have hTP : A.IsTotallyPositive := by
    rw [isTotallyPositive_iff_hasPosContiguousMinors]; intro k i₀ j₀ hi hj
    have hk : k ≤ 1 := by omega
    interval_cases k
    · simp [contiguousSubmatrix_def, det_isEmpty]
    · rw [contiguousSubmatrix_def, det_fin_one]; norm_num [A]
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [x] at this
  have hAx : A *ᵥ x = 0 := by
    ext i; fin_cases i; norm_num [A, x, mulVec, dotProduct, Fin.sum_univ_two]
  have hx_sc : weakSignChanges x = 1 := by
    simpa using weakSignChanges_eq_sub_one_of_isAlternatingVec <| (isAlternatingVec_iff x).mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [x],
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij; norm_num [x]⟩
  have hx_first : firstNonzeroSign x = 1 :=
    (firstNonzeroSign_eq_sign_zero_of_ne_zero (by decide) (by norm_num [x])).trans
      (sign_pos (by norm_num [x]))
  exact ⟨A, x, hTP, hx_ne, hAx, by rw [hAx, strongSignChanges_zero, hx_sc],
    by rw [hAx, firstStrongSign_zero, hx_first]; decide⟩

end Witnesses

end Papers.arxiv_2103_05624
