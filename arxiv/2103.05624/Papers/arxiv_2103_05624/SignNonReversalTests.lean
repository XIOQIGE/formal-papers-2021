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

public import PaperLib.Analysis.TotalPositivity.SignNonReversal
public import PaperLib.Analysis.TotalPositivity.OrderVariationDiminishing

/-!
# Single-Vector Sign Non-Reversal Tests for Total Positivity and Total Nonnegativity

Formalization of Section 3 (``) of Choudhury, "Characterizing total positivity:
single vector tests via Linear Complementarity, sign non-reversal, and variation diminution"
(`arXiv:2103.05624`), proved under standard Lean axioms.

## Main declarations

* Test vectors and weak alternating-sign predicate: `Papers.arxiv_2103_05624.snrTestVec`
  (`_def`, `_apply`), `Papers.arxiv_2103_05624.ckkTestVec` (`_def`, `_apply`),
  `Papers.arxiv_2103_05624.IsWeakAltSign` (`_def`, `_iff`,
  `Papers.arxiv_2103_05624.isWeakAltSign_single`).
* Single-vector CKK criterion for `TP_k`:
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_ckk_singleVector`.
* Single-vector sign non-reversal criterion for `TP_k` (Theorem C) and literal-bound erratum:
  `Papers.arxiv_2103_05624.tp_snr_literal_counterexample`,
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr`.
* Generalized weak alternating-sign and column test vectors for `TP_k`:
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr_of_isWeakAltSign`,
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr_col`.
* Single-vector non-strict sign non-reversal criteria for `TN_k`:
  `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_iff_singleVector_snr_of_altSignOrthant`,
  `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_iff_singleVector_snr_detPow`.

## Source correspondence

* Eq. `` -> `Papers.arxiv_2103_05624.ckkTestVec`
* Eq. `` -> `Papers.arxiv_2103_05624.snrTestVec`
* Theorem 3.1 (``) ->
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_ckk_singleVector`
* Theorem C (``) ->
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr`
  (repaired `r ≤ k` bound) and `Papers.arxiv_2103_05624.tp_snr_literal_counterexample`
  (literal `r ≤ n` typo)
* Remark 3.2 (``) -> `Papers.arxiv_2103_05624.IsWeakAltSign`,
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr_of_isWeakAltSign`,
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr_col`
* Remark 3.3 ->
  `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_iff_singleVector_snr_of_altSignOrthant`,
  `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_iff_singleVector_snr_detPow`

## Formalization Notes

* In `TP_R1.tex` (Section 3, ``), statement (2) of Theorem C writes `r ∈ [n]`
  instead of `r ∈ [k]`, although the hypotheses are `m, n ≥ k ≥ 1`, statement (1) is `TP_k`,
  and the proof explicitly inducts over `2 ≤ r ≤ k`. For `m = n = 3` and `k = 2`, the `TP_2`
  matrix `A` with rows `(3, 2, 1)`, `(2, 2, 2)`, `(1, 2, 3)` has `det A = 0` and nonzero
  `snrTestVec A = (2, -4, 2)` in `ker A`, refuting the literal `r ≤ n` condition
  (`Papers.arxiv_2103_05624.tp_snr_literal_counterexample`). The sharp repaired equivalence with
  `r ≤ k` is `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr`.
* The bounds `1 ≤ k`, `k ≤ m`, and `k ≤ n` from Section 3 are omitted in the Lean statements below,
  since the quantifiers over `1 ≤ r ≤ k` and `r × r` submatrices are vacuous for `k = 0` and
  `r > min m n`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05624

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Test vectors and weak alternating-sign predicate -/

section TestVecDefs

/-- First column of the adjugate matrix `A.adjugate *ᵥ Pi.single 0 1` on `Fin (s + 1)`, and the
empty vector on `Fin 0`, matching `(A^{11}_r, -A^{12}_r, ..., (-1)^{r-1} A^{1r}_r)^T`. -/
def snrTestVec {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Fin r → ℝ :=
  match r, A with
  | 0, _ => Fin.elim0
  | _ + 1, A => A.adjugate *ᵥ Pi.single 0 1

theorem snrTestVec_def {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) :
    snrTestVec A = A.adjugate *ᵥ Pi.single 0 1 := rfl

@[simp, grind =]
theorem snrTestVec_apply {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (j : Fin (s + 1)) :
    snrTestVec A j =
      (-1 : ℝ) ^ j.1 * (A.submatrix (0 : Fin (s + 1)).succAbove j.succAbove).det := by
  simp [snrTestVec, mulVec_single, adjugate_fin_succ_eq_det_submatrix]

/-- The Choudhury–Kannan–Khare single test vector `(det A) • (A.adjugate *ᵥ altVec r)` for a
square real matrix `A : Matrix (Fin r) (Fin r) ℝ`. -/
def ckkTestVec {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Fin r → ℝ :=
  A.det • (A.adjugate *ᵥ altVec r)

theorem ckkTestVec_def {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    ckkTestVec A = A.det • (A.adjugate *ᵥ altVec r) := rfl

@[simp, grind =]
theorem ckkTestVec_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    ckkTestVec A i = A.det * (A.adjugate *ᵥ altVec r) i := rfl

/-- A nonzero vector `α : Fin r → ℝ` has **weakly alternating sign** if the sign-flipped
coordinates `(-1) ^ i * α i` are either all nonnegative or all nonpositive. -/
def IsWeakAltSign {r : ℕ} (α : Fin r → ℝ) : Prop :=
  α ≠ 0 ∧ ((∀ i, 0 ≤ (-1 : ℝ) ^ i.1 * α i) ∨ (∀ i, (-1 : ℝ) ^ i.1 * α i ≤ 0))

theorem isWeakAltSign_def {r : ℕ} (α : Fin r → ℝ) :
    IsWeakAltSign α ↔
      α ≠ 0 ∧ ((∀ i, 0 ≤ (-1 : ℝ) ^ i.1 * α i) ∨ (∀ i, (-1 : ℝ) ^ i.1 * α i ≤ 0)) := Iff.rfl

@[simp, grind =]
theorem isWeakAltSign_iff {r : ℕ} {α : Fin r → ℝ} :
    IsWeakAltSign α ↔
      α ≠ 0 ∧ ((∀ i, 0 ≤ (-1 : ℝ) ^ i.1 * α i) ∨ (∀ i, (-1 : ℝ) ^ i.1 * α i ≤ 0)) := Iff.rfl

/-- Every standard basis vector `Pi.single j 1` in `Fin r → ℝ` has weakly alternating sign. -/
theorem isWeakAltSign_single {r : ℕ} (j : Fin r) : IsWeakAltSign (Pi.single j (1 : ℝ)) := by
  refine ⟨fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h0 j), ?_⟩
  rcases Nat.even_or_odd j.1 with ⟨t, ht⟩ | ⟨t, ht⟩
  · left; intro i; by_cases hij : i = j
    · subst hij; rw [Pi.single_eq_same, mul_one, ht, ← two_mul, pow_mul, neg_one_sq, one_pow]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne hij, mul_zero]
  · right; intro i; by_cases hij : i = j
    · subst hij; rw [Pi.single_eq_same, mul_one, ht, pow_add, pow_one, pow_mul, neg_one_sq,
        one_pow, one_mul]; norm_num
    · rw [Pi.single_eq_of_ne hij, mul_zero]

end TestVecDefs

/-! ### 2. Shared adjugate sign-structure helpers -/

section Helpers

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_add_eq (a b : ℕ) :
    (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := pow_add (-1) a b

private lemma adjugate_mulVec_apply_eq {s : ℕ} (B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (α : Fin (s + 1) → ℝ) (i : Fin (s + 1)) :
    (B.adjugate *ᵥ α) i =
      (-1 : ℝ) ^ i.1 *
        ∑ j : Fin (s + 1), (B.submatrix j.succAbove i.succAbove).det * ((-1 : ℝ) ^ j.1 * α j) := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjugate_fin_succ_eq_det_submatrix, neg_one_pow_add_eq]; ring

private lemma altSignOrthant_same_sign {r : ℕ} {α : Fin r → ℝ} (hα : α ∈ altSignOrthant r) :
    (∀ i, 0 < (-1 : ℝ) ^ i.1 * α i) ∨ (∀ i, (-1 : ℝ) ^ i.1 * α i < 0) := by
  cases r with
  | zero => exact Or.inl fun i ↦ Fin.elim0 i
  | succ s =>
    have hstep : ∀ n : ℕ, (hn : n < s + 1) → 0 < ((-1 : ℝ) ^ n * α ⟨n, hn⟩) * α 0 := by
      intro n; induction n with
      | zero => intro _; simp only [pow_zero, one_mul]; exact mul_self_pos.mpr (hα.1 0)
      | succ k ih =>
        intro hk
        have hk' : k < s + 1 := Nat.lt_of_succ_lt hk
        have hprod : (((-1 : ℝ) ^ (k + 1) * α ⟨k + 1, hk⟩) * α 0) * (α ⟨k, hk'⟩ * α ⟨k, hk'⟩) =
            (((-1 : ℝ) ^ k * α ⟨k, hk'⟩) * α 0) * (-(α ⟨k, hk'⟩ * α ⟨k + 1, hk⟩)) := by
          rw [pow_succ]; ring
        have hpos_rhs := mul_pos (ih hk') (neg_pos.mpr (hα.2 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl))
        rw [← hprod] at hpos_rhs
        exact pos_of_mul_pos_left hpos_rhs (mul_self_nonneg _)
    rcases lt_or_gt_of_ne (hα.1 0) with h0 | h0
    · right; intro i; exact neg_of_mul_pos_left (hstep i.1 i.2) h0.le
    · left; intro i; exact pos_of_mul_pos_left (hstep i.1 i.2) h0.le

private lemma mul_adjugate_mulVec_factor {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (β : Fin r → ℝ)
    (i : Fin r) :
    (B.adjugate *ᵥ β) i * (B *ᵥ (B.adjugate *ᵥ β)) i =
      (((-1 : ℝ) ^ i.1 * (B.adjugate *ᵥ β) i) * ((-1 : ℝ) ^ i.1 * β i)) * B.det := by
  have hBz : (B *ᵥ (B.adjugate *ᵥ β)) i = B.det * β i := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hBz]
  calc (B.adjugate *ᵥ β) i * (B.det * β i)
      = 1 * ((B.adjugate *ᵥ β) i * β i * B.det) := by ring
    _ = ((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ i.1) * ((B.adjugate *ᵥ β) i * β i * B.det) := by
          rw [neg_one_pow_mul_self]
    _ = (((-1 : ℝ) ^ i.1 * (B.adjugate *ᵥ β) i) * ((-1 : ℝ) ^ i.1 * β i)) * B.det := by ring

private lemma adjugate_mulVec_pos_of_isWeakAltSign_nonneg {s : ℕ}
    {B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hB : B.IsTotallyPositiveOfOrder s)
    {α : Fin (s + 1) → ℝ} (hα0 : α ≠ 0) (hα : ∀ j, 0 ≤ (-1 : ℝ) ^ j.1 * α j)
    (i : Fin (s + 1)) :
    0 < (-1 : ℝ) ^ i.1 * (B.adjugate *ᵥ α) i := by
  rw [adjugate_mulVec_apply_eq, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (s + 1), α j₀ ≠ 0 := Function.ne_iff.mp hα0
  have hj₀_pos : 0 < (-1 : ℝ) ^ j₀.1 * α j₀ :=
    lt_of_le_of_ne (hα j₀) (Ne.symm (mul_ne_zero (pow_ne_zero _ (by norm_num)) hj₀))
  have hterm_pos :
      0 < (B.submatrix j₀.succAbove i.succAbove).det * ((-1 : ℝ) ^ j₀.1 * α j₀) :=
    mul_pos (hB le_rfl (Fin.strictMono_succAbove j₀) (Fin.strictMono_succAbove i)) hj₀_pos
  exact lt_of_lt_of_le hterm_pos <| Finset.single_le_sum
    (f := fun j : Fin (s + 1) ↦
      (B.submatrix j.succAbove i.succAbove).det * ((-1 : ℝ) ^ j.1 * α j))
    (fun j _ ↦ mul_nonneg
      (hB le_rfl (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove i)).le (hα j))
    (Finset.mem_univ j₀)

private lemma det_pos_of_snr_adjugate_weakAltSign {s : ℕ}
    {B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hB : B.IsTotallyPositiveOfOrder s)
    {α : Fin (s + 1) → ℝ} (hα : IsWeakAltSign α)
    (hsnr : B.HasSignNonReversalOn {B.adjugate *ᵥ α}) : 0 < B.det := by
  have hcase : ∀ β : Fin (s + 1) → ℝ, β ≠ 0 → (∀ j, 0 ≤ (-1 : ℝ) ^ j.1 * β j) →
      B.HasSignNonReversalOn {B.adjugate *ᵥ β} → 0 < B.det := by
    intro β hβ0 hβ hsnrβ
    have hpos : ∀ i, 0 < (-1 : ℝ) ^ i.1 * (B.adjugate *ᵥ β) i :=
      adjugate_mulVec_pos_of_isWeakAltSign_nonneg hB hβ0 hβ
    have hz0 : B.adjugate *ᵥ β ≠ 0 := fun h0 ↦ by
      have hp := hpos 0; rw [h0, Pi.zero_apply, mul_zero] at hp; exact lt_irrefl 0 hp
    obtain ⟨i, hi⟩ := hsnrβ (B.adjugate *ᵥ β) rfl hz0
    rw [mul_adjugate_mulVec_factor] at hi
    exact pos_of_mul_pos_right hi (mul_nonneg (hpos i).le (hβ i))
  rcases hα.2 with hpos | hneg
  · exact hcase α hα.1 hpos hsnr
  · refine hcase (-α) (neg_ne_zero.mpr hα.1) (fun j ↦ by simpa [mul_neg] using hneg j) ?_
    intro x hx hx0
    rcases Set.mem_singleton_iff.mp hx with rfl
    have hneg_eq : B.adjugate *ᵥ (-α) = -(B.adjugate *ᵥ α) := mulVec_neg _ _
    obtain ⟨i, hi⟩ := hsnr (B.adjugate *ᵥ α) rfl (fun h0 ↦ hx0 (by rw [hneg_eq, h0, neg_zero]))
    exact ⟨i, by simpa [hneg_eq, mulVec_neg] using hi⟩

private lemma contiguousSubmatrix_strictMono_row {m r i₀ : ℕ} (hi : i₀ + r ≤ m) :
    StrictMono (fun a : Fin r ↦ (⟨i₀ + a.1, by omega⟩ : Fin m)) :=
  fun _ _ hab ↦ by change i₀ + _ < i₀ + _; omega

private lemma isTotallyPositiveOfOrder_induction {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hstep : ∀ ⦃s : ℕ⦄, s + 1 ≤ k → A.IsTotallyPositiveOfOrder s →
      ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + (s + 1) ≤ m) (hj : j₀ + (s + 1) ≤ n),
        0 < (A.contiguousSubmatrix (s + 1) hi hj).det) :
    A.IsTotallyPositiveOfOrder k := by
  rw [isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
  have hrec : ∀ t : ℕ, t ≤ k → A.HasPosContiguousMinorsOfOrder t := by
    intro t; induction t with
    | zero =>
      intro _ j hj _ _ _ _; have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; simp [det_isEmpty]
    | succ s ih =>
      intro hsk j hjs i₀ j₀ hi hj
      rcases lt_or_eq_of_le hjs with hlt | rfl
      · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hi hj
      · exact hstep hsk ((isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder s A).mpr
          (ih (Nat.le_of_succ_le hsk))) hi hj
  exact hrec k le_rfl

private lemma adjugate_row_sum_pos_of_det_neg {s : ℕ}
    {B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ} (hB : B.IsTotallyNonnegOfOrder s)
    (hdet : B.det < 0) {c : Fin (s + 1) → ℝ} (hc : ∀ j, 0 < c j) (i : Fin (s + 1)) :
    0 < ∑ j : Fin (s + 1), (B.submatrix j.succAbove i.succAbove).det * c j := by
  have hnn : ∀ j : Fin (s + 1), 0 ≤ (B.submatrix j.succAbove i.succAbove).det * c j := fun j ↦
    mul_nonneg (hB le_rfl (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove i)) (hc j).le
  refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hnn j) fun h0 ↦ ?_
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp h0.symm
  have hrow0 : ∀ j : Fin (s + 1), B.adjugate i j = 0 := fun j ↦ by
    have hminor : (B.submatrix j.succAbove i.succAbove).det = 0 :=
      (mul_eq_zero.mp (hall0 j (Finset.mem_univ j))).resolve_right (hc j).ne'
    rw [adjugate_fin_succ_eq_det_submatrix, hminor, mul_zero]
  have hdiag : (B.adjugate * B) i i = B.det := by
    rw [adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [← hdiag, Matrix.mul_apply] at hdet
  exact hdet.ne (Finset.sum_eq_zero fun j _ ↦ by rw [hrow0 j, zero_mul])

private lemma contiguous_hasSignNonReversalOn {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyPositiveOfOrder k) {r i₀ j₀ : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n) (S : Set (Fin r → ℝ)) :
    (A.contiguousSubmatrix r hi hj).HasSignNonReversalOn S := by
  have h2 : ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
      StrictMono rows → StrictMono cols → (A.submatrix rows cols).HasSignNonReversalOn Set.univ :=
    ((isTotallyPositiveOfOrder_tfae_signNonReversal k A).out 1 2).mp hA
  rw [contiguousSubmatrix_def]
  exact (h2 hr1 hrk (contiguousSubmatrix_strictMono_row hi)
    (contiguousSubmatrix_strictMono_row hj)).mono (Set.subset_univ _)

end Helpers

/-! ### 3. Single-vector CKK criterion for `TP_k` -/

section CkkSingleVector

/-- **Single-vector CKK characterization of `TP_k`**: a real `m × n` matrix `A` is totally
positive of order `k` if and only if for every `1 ≤ r ≤ k` and every contiguous `r × r` submatrix
`A_r`, (i) `A_r *ᵥ x ≠ 0` for all `x ∈ altSignOrthant r`, and (ii) `A_r` has non-strict sign
non-reversal at the single vector `ckkTestVec A_r`. -/
theorem isTotallyPositiveOfOrder_iff_ckk_singleVector {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyPositiveOfOrder k ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        (∀ x ∈ altSignOrthant r, (A.contiguousSubmatrix r hi hj) *ᵥ x ≠ 0) ∧
          (A.contiguousSubmatrix r hi hj).HasNonStrictSignNonReversalOn
            {ckkTestVec (A.contiguousSubmatrix r hi hj)} := by
  constructor
  · intro hA r hr1 hrk i₀ j₀ hi hj
    have hsnr_alt := contiguous_hasSignNonReversalOn hA hr1 hrk hi hj (altSignOrthant r)
    have hsnr_single := contiguous_hasSignNonReversalOn hA hr1 hrk hi hj
      {ckkTestVec (A.contiguousSubmatrix r hi hj)}
    refine ⟨fun x hx h0 ↦ ?_, hsnr_single.hasNonStrictSignNonReversalOn⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    obtain ⟨i, hi_pos⟩ := hsnr_alt x hx (mem_altSignOrthant_ne_zero hx)
    rw [h0, Pi.zero_apply, mul_zero] at hi_pos
    exact lt_irrefl 0 hi_pos
  · intro h
    refine isTotallyPositiveOfOrder_induction fun s hsk hTPs i₀ j₀ hi hj ↦ ?_
    let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := A.contiguousSubmatrix (s + 1) hi hj
    have hB_TPs : B.IsTotallyPositiveOfOrder s := by
      dsimp only [B]; rw [contiguousSubmatrix_def]
      exact hTPs.submatrix (contiguousSubmatrix_strictMono_row hi)
        (contiguousSubmatrix_strictMono_row hj)
    have hpair := h (Nat.succ_pos s) hsk hi hj
    have hdet_ne : B.det ≠ 0 := fun hdet0 ↦ by
      have hz_mem : B.adjugate *ᵥ Pi.single 0 1 ∈ altSignOrthant (s + 1) :=
        adjugate_col_zero_mem_altSignOrthant (Nat.succ_pos s) (fun r c hr hc ↦ hB_TPs le_rfl hr hc)
      apply hpair.1 (B.adjugate *ᵥ Pi.single 0 1) hz_mem
      rw [mulVec_mulVec, mul_adjugate, hdet0, zero_smul, zero_mulVec]
    by_contra hle; push Not at hle
    have hdet_neg : B.det < 0 := lt_of_le_of_ne hle hdet_ne
    have hS_pos : ∀ i : Fin (s + 1), 0 < (-1 : ℝ) ^ i.1 * (B.adjugate *ᵥ altVec (s + 1)) i :=
      fun i ↦ adjugate_mulVec_pos_of_isWeakAltSign_nonneg hB_TPs
        (fun h0 ↦ pow_ne_zero 0 (by norm_num : (-1 : ℝ) ≠ 0) (congrFun h0 0))
        (fun j ↦ by simp only [altVec_apply, neg_one_pow_mul_self]; exact zero_le_one) i
    have hz_ne : ckkTestVec B ≠ 0 := fun h0 ↦ by
      have hp := hS_pos 0; rw [Fin.val_zero, pow_zero, one_mul] at hp
      exact (mul_ne_zero hdet_ne hp.ne') (by simpa [ckkTestVec_apply] using congrFun h0 0)
    obtain ⟨i, _, hi_nn⟩ := hpair.2 (ckkTestVec B) rfl hz_ne
    have hBckk : (B *ᵥ ckkTestVec B) i = B.det ^ 2 * (-1 : ℝ) ^ i.1 := by
      rw [ckkTestVec_def, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        Pi.smul_apply, Pi.smul_apply, altVec_apply, smul_eq_mul, smul_eq_mul]; ring
    rw [hBckk, ckkTestVec_apply] at hi_nn
    have hrew : B.det * (B.adjugate *ᵥ altVec (s + 1)) i * (B.det ^ 2 * (-1 : ℝ) ^ i.1) =
        B.det * (B.det ^ 2 * ((-1 : ℝ) ^ i.1 * (B.adjugate *ᵥ altVec (s + 1)) i)) := by ring
    rw [hrew] at hi_nn
    exact not_lt_of_ge hi_nn
      (mul_neg_of_neg_of_pos hdet_neg (mul_pos (sq_pos_of_ne_zero hdet_ne) (hS_pos i)))

end CkkSingleVector

/-! ### 4. Single-vector sign non-reversal for `TP_k` and literal-bound counterexample -/

section TotallyPositiveSnr

/-- **Generalized single-vector sign non-reversal characterization of `TP_k`**: for any family of
weakly alternating-sign vectors `α r` (`1 ≤ r ≤ k`), a real `m × n` matrix `A` is totally positive
of order `k` if and only if every contiguous `r × r` submatrix `A_r` (`1 ≤ r ≤ k`) has strict sign
non-reversal at the single vector `A_r.adjugate *ᵥ α r`. -/
theorem isTotallyPositiveOfOrder_iff_singleVector_snr_of_isWeakAltSign {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (α : ∀ r, Fin r → ℝ) (hα : ∀ r, 1 ≤ r → r ≤ k → IsWeakAltSign (α r)) :
    A.IsTotallyPositiveOfOrder k ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        (A.contiguousSubmatrix r hi hj).HasSignNonReversalOn
          {(A.contiguousSubmatrix r hi hj).adjugate *ᵥ α r} := by
  constructor
  · intro hA r hr1 hrk i₀ j₀ hi hj
    exact contiguous_hasSignNonReversalOn hA hr1 hrk hi hj _
  · intro h
    refine isTotallyPositiveOfOrder_induction fun s hsk hTPs i₀ j₀ hi hj ↦ ?_
    let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := A.contiguousSubmatrix (s + 1) hi hj
    have hB_TPs : B.IsTotallyPositiveOfOrder s := by
      dsimp only [B]; rw [contiguousSubmatrix_def]
      exact hTPs.submatrix (contiguousSubmatrix_strictMono_row hi)
        (contiguousSubmatrix_strictMono_row hj)
    exact det_pos_of_snr_adjugate_weakAltSign hB_TPs
      (hα (s + 1) (Nat.succ_pos s) hsk) (h (Nat.succ_pos s) hsk hi hj)

/-- **Single-vector sign non-reversal characterization of `TP_k`**: a real `m × n` matrix `A` is
totally positive of order `k` if and only if for every `1 ≤ r ≤ k` and every contiguous `r × r`
submatrix `A_r`, `A_r` has strict sign non-reversal at the single vector `snrTestVec A_r`. -/
theorem isTotallyPositiveOfOrder_iff_singleVector_snr {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyPositiveOfOrder k ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        (A.contiguousSubmatrix r hi hj).HasSignNonReversalOn
          {snrTestVec (A.contiguousSubmatrix r hi hj)} := by
  let α : ∀ r, Fin r → ℝ := fun r ↦
    match r with
    | 0 => Fin.elim0
    | _ + 1 => Pi.single 0 1
  have hα : ∀ r, 1 ≤ r → r ≤ k → IsWeakAltSign (α r) := fun r hr1 _ ↦ by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact isWeakAltSign_single (0 : Fin (s + 1))
  rw [isTotallyPositiveOfOrder_iff_singleVector_snr_of_isWeakAltSign k A α hα]
  refine ⟨fun h r hr1 hrk i₀ j₀ hi hj ↦ ?_, fun h r hr1 hrk i₀ j₀ hi hj ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact h hr1 hrk hi hj
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact h hr1 hrk hi hj

/-- **Adjugate-column single-vector sign non-reversal characterization of `TP_k`**: for any choice
of column index `j r : Fin r` for each `1 ≤ r ≤ k`, a real `m × n` matrix `A` is totally positive
of order `k` if and only if every contiguous `r × r` submatrix `A_r` (`1 ≤ r ≤ k`) has strict sign
non-reversal at the `(j r)`-th column `A_r.adjugate *ᵥ Pi.single (j r) 1` of its adjugate. -/
theorem isTotallyPositiveOfOrder_iff_singleVector_snr_col {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (j : ∀ r, 1 ≤ r → r ≤ k → Fin r) :
    A.IsTotallyPositiveOfOrder k ↔
      ∀ ⦃r : ℕ⦄ (hr1 : 1 ≤ r) (hrk : r ≤ k) ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        (A.contiguousSubmatrix r hi hj).HasSignNonReversalOn
          {(A.contiguousSubmatrix r hi hj).adjugate *ᵥ Pi.single (j r hr1 hrk) 1} := by
  classical
  let α : ∀ r, Fin r → ℝ := fun r ↦
    if h : 1 ≤ r ∧ r ≤ k then Pi.single (j r h.1 h.2) 1 else 0
  have hα : ∀ r, 1 ≤ r → r ≤ k → IsWeakAltSign (α r) := fun r hr1 hrk ↦ by
    dsimp only [α]; rw [dite_eq_left ⟨hr1, hrk⟩]; exact isWeakAltSign_single (j r hr1 hrk)
  rw [isTotallyPositiveOfOrder_iff_singleVector_snr_of_isWeakAltSign k A α hα]
  refine ⟨fun h r hr1 hrk i₀ j₀ hi hj ↦ ?_, fun h r hr1 hrk i₀ j₀ hi hj ↦ ?_⟩
  · have h' := h hr1 hrk hi hj
    dsimp only [α] at h'; rwa [dite_eq_left ⟨hr1, hrk⟩] at h'
  · dsimp only [α]; rw [dite_eq_left ⟨hr1, hrk⟩]; exact h hr1 hrk hi hj

/-- **Counterexample to extending the single-vector sign non-reversal bound from `r ≤ k` to
`r ≤ n`**: with `m = 3`, `n = 3`, and `k = 2`, the real `3 × 3` matrix with rows `(3, 2, 1)`,
`(2, 2, 2)`, `(1, 2, 3)` is `TP_2` while `det A = 0` and `snrTestVec A = (2, -4, 2) ≠ 0` satisfies
`A *ᵥ snrTestVec A = 0`, refuting strict sign non-reversal at `r = 3`. -/
theorem tp_snr_literal_counterexample :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsTotallyPositiveOfOrder 2 ∧
        ¬ (∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ 3 → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ 3) (hj : j₀ + r ≤ 3),
          (A.contiguousSubmatrix r hi hj).HasSignNonReversalOn
            {snrTestVec (A.contiguousSubmatrix r hi hj)}) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1
    | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 2
    | 2, 0 => 1 | 2, 1 => 2 | _, _ => 3
  have hdet : A.det = 0 := by rw [det_fin_three]; norm_num [A]
  have hTP2 : A.IsTotallyPositiveOfOrder 2 := by
    rw [isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
    intro k hk i₀ j₀ hi hj
    interval_cases k
    · simp [contiguousSubmatrix_def, det_isEmpty]
    · rw [contiguousSubmatrix_def, det_fin_one]
      have : i₀ < 3 := by omega
      have : j₀ < 3 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
    · rw [contiguousSubmatrix_def, det_fin_two]
      have : i₀ < 2 := by omega
      have : j₀ < 2 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
  refine ⟨A, hTP2, fun h ↦ ?_⟩
  have h3 := h (r := 3) (by omega) le_rfl (i₀ := 0) (j₀ := 0) le_rfl le_rfl
  have hsub : A.contiguousSubmatrix 3 (i₀ := 0) (j₀ := 0) le_rfl le_rfl = A := by
    ext i j; simp [contiguousSubmatrix_apply]
  rw [hsub] at h3
  have hz0 : snrTestVec A 0 = 2 := by
    rw [snrTestVec_apply, det_fin_two]; norm_num [A]
  have hzne : snrTestVec A ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; rw [hz0, Pi.zero_apply] at this; norm_num at this
  obtain ⟨i, hi⟩ := h3 (snrTestVec A) rfl hzne
  have hAz : A *ᵥ snrTestVec A = 0 := by
    rw [snrTestVec_def, mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]
  rw [hAz, Pi.zero_apply, mul_zero] at hi
  exact lt_irrefl 0 hi

end TotallyPositiveSnr

/-! ### 5. Single-vector non-strict sign non-reversal for `TN_k` -/

section TotallyNonnegSnr

/-- **Single-vector non-strict sign non-reversal characterization of `TN_k` (arbitrary
alternating-orthant vector)**: for any family `α r ∈ altSignOrthant r` (`1 ≤ r ≤ k`), a real
`m × n` matrix `A` is totally nonnegative of order `k` if and only if every `r × r` submatrix `A_r`
(`1 ≤ r ≤ k`) has non-strict sign non-reversal at the single vector `A_r.adjugate *ᵥ α r`. -/
theorem isTotallyNonnegOfOrder_iff_singleVector_snr_of_altSignOrthant {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (α : ∀ r, Fin r → ℝ) (hα : ∀ r, 1 ≤ r → r ≤ k → α r ∈ altSignOrthant r) :
    A.IsTotallyNonnegOfOrder k ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
        StrictMono rows → StrictMono cols →
          (A.submatrix rows cols).HasNonStrictSignNonReversalOn
            {(A.submatrix rows cols).adjugate *ᵥ α r} := by
  constructor
  · intro hA r hr1 hrk rows cols hrows hcols
    have h2 : ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
        StrictMono rows → StrictMono cols →
          (A.submatrix rows cols).HasNonStrictSignNonReversalOn Set.univ :=
      ((isTotallyNonnegOfOrder_tfae_nonStrictSignNonReversal k A).out 1 2).mp hA
    exact (h2 hr1 hrk hrows hcols).mono (Set.subset_univ _)
  · intro h
    have hrec : ∀ t : ℕ, t ≤ k → A.IsTotallyNonnegOfOrder t := by
      intro t; induction t with
      | zero =>
        intro _ j hj _ _ _ _
        have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; simp [det_isEmpty]
      | succ s ih =>
        intro hsk j hjs rows cols hrows hcols
        rcases lt_or_eq_of_le hjs with hlt | rfl
        · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hrows hcols
        · let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := A.submatrix rows cols
          have hB_t : B.IsTotallyNonnegOfOrder s :=
            (ih (Nat.le_of_succ_le hsk)).submatrix hrows hcols
          by_contra hneg; push Not at hneg
          have hcase : ∀ β : Fin (s + 1) → ℝ, (∀ u, 0 < (-1 : ℝ) ^ u.1 * β u) →
              B.HasNonStrictSignNonReversalOn {B.adjugate *ᵥ β} → False := fun β hβ hsnrβ ↦ by
            have hS : ∀ i : Fin (s + 1), 0 < (-1 : ℝ) ^ i.1 * (B.adjugate *ᵥ β) i := fun i ↦ by
              rw [adjugate_mulVec_apply_eq, ← mul_assoc, neg_one_pow_mul_self, one_mul]
              exact adjugate_row_sum_pos_of_det_neg hB_t hneg hβ i
            have hz0 : B.adjugate *ᵥ β ≠ 0 := fun h0 ↦ by
              have hp := hS 0; rw [h0, Pi.zero_apply, mul_zero] at hp; exact lt_irrefl 0 hp
            obtain ⟨i, _, hi_nn⟩ := hsnrβ (B.adjugate *ᵥ β) rfl hz0
            rw [mul_adjugate_mulVec_factor] at hi_nn
            exact not_lt_of_ge hi_nn (mul_neg_of_pos_of_neg (mul_pos (hS i) (hβ i)) hneg)
          rcases altSignOrthant_same_sign (hα (s + 1) (Nat.succ_pos s) hsk) with hpos | hnegα
          · exact hcase (α (s + 1)) hpos (h (Nat.succ_pos s) hsk hrows hcols)
          · refine hcase (-(α (s + 1))) (fun u ↦ by simpa [mul_neg] using hnegα u) ?_
            intro x hx hx0
            rcases Set.mem_singleton_iff.mp hx with rfl
            have hneg_eq : B.adjugate *ᵥ (-(α (s + 1))) = -(B.adjugate *ᵥ α (s + 1)) :=
              mulVec_neg _ _
            obtain ⟨i, hi_ne, hi_nn⟩ := h (Nat.succ_pos s) hsk hrows hcols
              (B.adjugate *ᵥ α (s + 1)) rfl (fun h0 ↦ hx0 (by rw [hneg_eq, h0, neg_zero]))
            exact ⟨i, by simpa [hneg_eq] using hi_ne, by simpa [hneg_eq, mulVec_neg] using hi_nn⟩
    exact hrec k le_rfl

/-- **Single-vector non-strict sign non-reversal characterization of `TN_k` (arbitrary nonnegative
integer power of `det`)**: for any `p : ℕ`, a real `m × n` matrix `A` is totally nonnegative of
order `k` if and only if every `r × r` submatrix `A_r` (`1 ≤ r ≤ k`) has non-strict sign
non-reversal at the single vector `(det A_r) ^ p • (A_r.adjugate *ᵥ altVec r)`. -/
theorem isTotallyNonnegOfOrder_iff_singleVector_snr_detPow {m n : ℕ} (k p : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyNonnegOfOrder k ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
        StrictMono rows → StrictMono cols →
          (A.submatrix rows cols).HasNonStrictSignNonReversalOn
            {(A.submatrix rows cols).det ^ p •
              ((A.submatrix rows cols).adjugate *ᵥ altVec r)} := by
  have halt : ∀ r, 1 ≤ r → r ≤ k → (altVec r : Fin r → ℝ) ∈ altSignOrthant r := fun r _ _ ↦ by
    rw [mem_altSignOrthant_iff]; exact (isAlternatingVec_iff _).mp (isAlternatingVec_altVec r)
  rw [isTotallyNonnegOfOrder_iff_singleVector_snr_of_altSignOrthant k A
      (fun r ↦ (altVec r : Fin r → ℝ)) halt]
  constructor
  · intro h r hr1 hrk rows cols hrows hcols
    have hA := (isTotallyNonnegOfOrder_iff_singleVector_snr_of_altSignOrthant
      k A (fun r ↦ (altVec r : Fin r → ℝ)) halt).mpr h
    have h2 : ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
        StrictMono rows → StrictMono cols →
          (A.submatrix rows cols).HasNonStrictSignNonReversalOn Set.univ :=
      ((isTotallyNonnegOfOrder_tfae_nonStrictSignNonReversal k A).out 1 2).mp hA
    exact (h2 hr1 hrk hrows hcols).mono (Set.subset_univ _)
  · intro h r hr1 hrk rows cols hrows hcols x hx hx0
    rcases Set.mem_singleton_iff.mp hx with rfl
    let B : Matrix (Fin r) (Fin r) ℝ := A.submatrix rows cols
    by_cases hdet : B.det = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
      refine ⟨i, hi, ?_⟩
      have hBz : B *ᵥ (B.adjugate *ᵥ altVec r) = 0 := by
        rw [mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]
      rw [hBz, Pi.zero_apply, mul_zero]
    · have hpow_ne : B.det ^ p ≠ 0 := pow_ne_zero p hdet
      have hsmul_ne : B.det ^ p • (B.adjugate *ᵥ altVec r) ≠ 0 := fun h0 ↦ hx0 <| by
        ext i; exact (mul_eq_zero.mp (congrFun h0 i)).resolve_left hpow_ne
      obtain ⟨i, hi_ne, hi_nn⟩ := h hr1 hrk hrows hcols
        (B.det ^ p • (B.adjugate *ᵥ altVec r)) rfl hsmul_ne
      have hxi : (B.adjugate *ᵥ altVec r) i ≠ 0 := fun h0 ↦ hi_ne <| by
        change B.det ^ p * (B.adjugate *ᵥ altVec r) i = 0; rw [h0, mul_zero]
      refine ⟨i, hxi, ?_⟩
      have hmul : (B.det ^ p • (B.adjugate *ᵥ altVec r)) i *
          (B *ᵥ (B.det ^ p • (B.adjugate *ᵥ altVec r))) i =
          (B.det ^ p) ^ 2 * ((B.adjugate *ᵥ altVec r) i * (B *ᵥ (B.adjugate *ᵥ altVec r)) i) := by
        rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      rw [hmul] at hi_nn
      exact nonneg_of_mul_nonneg_right hi_nn (sq_pos_of_ne_zero hpow_ne)

end TotallyNonnegSnr

end Papers.arxiv_2103_05624
