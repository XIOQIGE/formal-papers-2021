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

public import Papers.arxiv_2101_04150.Defs

/-!
# Maximum Nonzeros in Sign-Restricted Matrices

Exact maximum nonzero counts $\zeta_{m,n}$ for $m \times n$ sign-restricted matrices, unified
extremal constructors, errata disproofs and sharp domain repair for the rectangular ceiling formula,
and the unconditional diagonal specialization (Brualdi and Dahl, 2021, `arXiv:2101.04150v1`,
Section 2).

## Main declarations

* Maximum nonzeros $\zeta_{m,n}$ and extremal constructor: `maxSRMNonzeros`,
  `IsSignRestricted.nonzeroCount_le_maxSRMNonzeros`,
  `exists_isSignRestricted_nonzeroCount_eq_maxSRMNonzeros`, `extremalNonzeroSRM`,
  `isSignRestricted_extremalNonzeroSRM`, `nonzeroCount_extremalNonzeroSRM`,
  `nonzeroCount_extremalNonzeroSRM_eq_maxSRMNonzeros`, `maxSRMNonzeros_eq`.
* Rectangular ceiling formula, errata disproofs, and diagonal formula: `exMax68`,
  `exMax911`, `extremalNonzeroSRM_six_eight`, `maxSRMNonzeros_six_eight`,
  `extremalNonzeroSRM_nine_eleven`, `maxSRMNonzeros_nine_eleven`,
  `paperMaxNonzerosFormula`, `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one_two`,
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one`,
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_five_one`,
  `paperMaxNonzerosFormula_six_one`,
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_six_one`,
  `maxSRMNonzeros_eq_paperMaxNonzerosFormula`, `four_mul_maxSRMNonzeros_diag_eq`,
  `maxSRMNonzeros_diag_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`), Section 2
(``):
* Lines 182--209 and ``: `maxSRMNonzeros`, `extremalNonzeroSRM`,
  `isSignRestricted_extremalNonzeroSRM`, `exMax68`, `exMax911`,
  `extremalNonzeroSRM_six_eight`, `maxSRMNonzeros_six_eight`,
  `extremalNonzeroSRM_nine_eleven`, `maxSRMNonzeros_nine_eleven`.
* ``, ``, and `` (lines 214--249):
  `maxSRMNonzeros_eq`, `paperMaxNonzerosFormula`,
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one_two`,
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one`,
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_five_one`,
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_six_one`,
  `maxSRMNonzeros_eq_paperMaxNonzerosFormula`, `maxSRMNonzeros_diag_eq`.

## Formalization Notes

* In ``, Equation (``) omits the ramp-up regime
  $n < \lfloor m / 2 \rfloor$ and $m = 1$: (1) at $m = 1, n \ge 2$ it gives
  $n - \lceil (n - 1) / 2 \rceil < n = \zeta_{1,n}$
  (`not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one`,
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one_two`); (2) at odd $m \ge 5, 1 \le n <
  \lfloor m / 2 \rfloor$ it undercounts (`0 ≠ 1` at `(5, 1)`;
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_five_one`); (3) at even $m \ge 6, 1 \le n
  \le m / 2 - 2$ it can be negative (`-2 ≠ 1` at `(6, 1)`; `paperMaxNonzerosFormula_six_one`,
  `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_six_one`); (4) it holds for $m \ge 2, n \ge
  \lfloor m / 2 \rfloor$ (`maxSRMNonzeros_eq_paperMaxNonzerosFormula`), while
  `maxSRMNonzeros_eq` holds for all $m \ge 1$ and Equation (``) holds for all
  $n \ge 1$ (`maxSRMNonzeros_diag_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2101_04150

open Finset Matrix

/-! ### 1. Maximum nonzero count $\zeta_{m,n}$ and $s\mathrm{Sup}$ safeguards -/

section MaxNonzerosDef

/-- Maximum number $\zeta_{m,n}$ of nonzero entries over all $m \times n$ sign-restricted
matrices. -/
noncomputable def maxSRMNonzeros (m n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℤ, (IsSignRestricted A) ∧ (nonzeroCount A) = k}
theorem maxSRMNonzeros_def (m n : ℕ) : maxSRMNonzeros m n =
    sSup {k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℤ, IsSignRestricted A ∧ nonzeroCount A = k} := rfl

private lemma nonzeroCount_le_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (nonzeroCount A) ≤ m * n := by
  rw [nonzeroCount_def]; exact (card_filter_le (univ : Finset (Fin m × Fin n)) _).trans (by simp)

/-- The set of nonzero counts of $m \times n$ sign-restricted matrices is nonempty (`0` matrix). -/
theorem nonempty_setOf_isSignRestricted_nonzeroCount (m n : ℕ) :
    {k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℤ, IsSignRestricted A ∧ nonzeroCount A = k}.Nonempty :=
  ⟨0, 0, isSignRestricted_zero, by simp [nonzeroCount_def]⟩

/-- The set of nonzero counts of $m \times n$ sign-restricted matrices is bounded above by `m * n`.
-/
theorem bddAbove_setOf_isSignRestricted_nonzeroCount (m n : ℕ) :
    BddAbove {k : ℕ | ∃ A : Matrix (Fin m) (Fin n) ℤ, IsSignRestricted A ∧ nonzeroCount A = k} :=
  ⟨m * n, by rintro _ ⟨A, _, rfl⟩; exact nonzeroCount_le_mul A⟩

/-- Every $m \times n$ sign-restricted matrix has at most `maxSRMNonzeros m n` nonzero entries. -/
theorem IsSignRestricted.nonzeroCount_le_maxSRMNonzeros {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) : (nonzeroCount A) ≤ maxSRMNonzeros m n :=
  le_csSup (bddAbove_setOf_isSignRestricted_nonzeroCount m n) ⟨A, hA, rfl⟩

/-- Some $m \times n$ sign-restricted matrix attains `maxSRMNonzeros m n` nonzero entries. -/
theorem exists_isSignRestricted_nonzeroCount_eq_maxSRMNonzeros (m n : ℕ) :
    ∃ A : Matrix (Fin m) (Fin n) ℤ, (IsSignRestricted A) ∧ (nonzeroCount A) = maxSRMNonzeros m n :=
  Nat.sSup_mem (nonempty_setOf_isSignRestricted_nonzeroCount m n)
    (bddAbove_setOf_isSignRestricted_nonzeroCount m n)

@[simp, grind =] theorem maxSRMNonzeros_zero_left (n : ℕ) : maxSRMNonzeros 0 n = 0 := by
  obtain ⟨A, _, hA⟩ := exists_isSignRestricted_nonzeroCount_eq_maxSRMNonzeros 0 n
  have := nonzeroCount_le_mul A; omega
@[simp, grind =] theorem maxSRMNonzeros_zero_right (m : ℕ) : maxSRMNonzeros m 0 = 0 := by
  obtain ⟨A, _, hA⟩ := exists_isSignRestricted_nonzeroCount_eq_maxSRMNonzeros m 0
  have := nonzeroCount_le_mul A; omega

end MaxNonzerosDef

/-! ### 2. Unified extremal sign-restricted matrix constructor -/

section ExtremalConstructor

/-- Unified $m \times n$ sign-restricted matrix attaining $\zeta_{m,n}$ nonzeros: `upsilonMatrix`
for $m \le 1$, and for $m \ge 2$ ($k = \lfloor m / 2 \rfloor$) filling column $j < k$ on rows
$[k - j, k + j]$ and alternating columns $[0, m - 1]$ and $[1, m - 1]$ for $j \ge k$. -/
def extremalNonzeroSRM (m n : ℕ) : Matrix (Fin m) (Fin n) ℤ :=
  if m ≤ 1 then upsilonMatrix m n else
    let k := m / 2
    let top : Fin n → ℕ := fun j ↦
      if j.1 < k then k - j.1 else if (j.1 - k) % 2 = 0 then 0 else 1
    let bot : Fin n → ℕ := fun j ↦ if j.1 < k then k + j.1 else m - 1
    Matrix.of fun i j ↦
      if i.1 < top j ∨ bot j < i.1 then 0 else if (i.1 - top j) % 2 = 0 then 1 else -1

theorem extremalNonzeroSRM_def (m n : ℕ) : extremalNonzeroSRM m n =
    if m ≤ 1 then upsilonMatrix m n else
      let k := m / 2
      let top : Fin n → ℕ := fun j ↦
        if j.1 < k then k - j.1 else if (j.1 - k) % 2 = 0 then 0 else 1
      let bot : Fin n → ℕ := fun j ↦ if j.1 < k then k + j.1 else m - 1
      Matrix.of fun i j ↦
        if i.1 < top j ∨ bot j < i.1 then 0 else if (i.1 - top j) % 2 = 0 then 1 else -1 := rfl
theorem extremalNonzeroSRM_of_le_one {m n : ℕ} (hm : m ≤ 1) :
    extremalNonzeroSRM m n = upsilonMatrix m n := by simp [extremalNonzeroSRM_def, hm]
theorem extremalNonzeroSRM_apply_of_two_le {m n : ℕ} (hm : 2 ≤ m) (i : Fin m) (j : Fin n) :
    extremalNonzeroSRM m n i j =
      let k := m / 2
      let top := if j.1 < k then k - j.1 else if (j.1 - k) % 2 = 0 then 0 else 1
      let bot := if j.1 < k then k + j.1 else m - 1
      if i.1 < top ∨ bot < i.1 then 0 else if (i.1 - top) % 2 = 0 then 1 else -1 := by
  simp only [extremalNonzeroSRM_def, show ¬ m ≤ 1 by omega, ↓reduceIte]; rfl

private lemma filter_le_zero_mk {L : ℕ} (h0 : 0 < L) :
    univ.filter (fun p : Fin L ↦ p ≤ ⟨0, h0⟩) = {⟨0, h0⟩} := by
  ext p; simp [Fin.le_def, Fin.ext_iff]
private lemma sum_le_succ_mk {L : ℕ} (f : Fin L → ℤ) {s : ℕ} (hs1 : s + 1 < L) :
    (∑ p : Fin L with p ≤ ⟨s + 1, hs1⟩, f p) =
      (∑ p : Fin L with p ≤ ⟨s, Nat.lt_of_succ_lt hs1⟩, f p) + f ⟨s + 1, hs1⟩ := by
  have hset : univ.filter (fun p : Fin L ↦ p ≤ ⟨s + 1, hs1⟩) =
      insert ⟨s + 1, hs1⟩ (univ.filter (fun p : Fin L ↦ p ≤ ⟨s, Nat.lt_of_succ_lt hs1⟩)) := by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]; omega
  rw [hset, sum_insert (by simp [Fin.le_def]), add_comm]
private lemma sum_le_alternating_interval {L : ℕ} (a b : ℕ) (hab : a ≤ b) (r : Fin L) :
    (∑ p : Fin L with p ≤ r,
      if p.1 < a ∨ b < p.1 then (0 : ℤ) else if (p.1 - a) % 2 = 0 then 1 else -1) =
    if r.1 < a then 0 else if (min r.1 b - a) % 2 = 0 then 1 else 0 := by
  obtain ⟨rv, hrv⟩ := r; induction rv with
  | zero => rw [filter_le_zero_mk hrv, sum_singleton]; simp only []; split_ifs <;> omega
  | succ _ ih =>
    rw [sum_le_succ_mk _ hrv, ih (Nat.lt_of_succ_lt hrv)]; simp only []; split_ifs <;> omega
private lemma extremalNonzeroSRM_row_eq_of_pos {m n : ℕ} (hm : 2 ≤ m) {i : Fin m} (hi : 1 ≤ i.1)
    (q : Fin n) : extremalNonzeroSRM m n i q =
      let k := m / 2; let d := if i.1 ≤ k then k - i.1 else i.1 - k
      if q.1 < d then 0 else if (q.1 - d) % 2 = 0 then 1 else -1 := by
  rw [extremalNonzeroSRM_apply_of_two_le hm]
  have := i.2; dsimp only; split_ifs <;> first | rfl | omega

/-- `extremalNonzeroSRM m n` is sign-restricted for all dimensions `m` and `n`. -/
theorem isSignRestricted_extremalNonzeroSRM (m n : ℕ) :
    (IsSignRestricted (extremalNonzeroSRM m n)) := by
  by_cases hm : m ≤ 1
  · rw [extremalNonzeroSRM_of_le_one hm]; exact isSignRestricted_upsilonMatrix m n
  · have hm2 : 2 ≤ m := by omega
    rw [isSignRestricted_iff_partialSums]; refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [partialColSum_apply]; let k := m / 2
      let top := if j.1 < k then k - j.1 else if (j.1 - k) % 2 = 0 then 0 else 1
      let bot := if j.1 < k then k + j.1 else m - 1
      have htb : top ≤ bot := by dsimp only [top, bot, k]; split_ifs <;> omega
      rw [sum_congr rfl fun p _ ↦ extremalNonzeroSRM_apply_of_two_le hm2 p j,
        sum_le_alternating_interval top bot htb i]
      split_ifs <;> omega
    · rw [partialRowSum_apply]; rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · refine sum_nonneg fun q _ ↦ ?_
        rw [extremalNonzeroSRM_apply_of_two_le hm2]; dsimp only; rw [hi0]; split_ifs <;> omega
      · let k := m / 2; let d := if i.1 ≤ k then k - i.1 else i.1 - k
        by_cases hdn : d ≤ n - 1
        · rw [sum_congr rfl (g := fun q : Fin n ↦
              if q.1 < d ∨ n - 1 < q.1 then (0 : ℤ) else if (q.1 - d) % 2 = 0 then 1 else -1)
            fun q _ ↦ by
              rw [extremalNonzeroSRM_row_eq_of_pos hm2 hipos q]
              simp [d, k, show ¬ n - 1 < q.1 by have := q.2; omega],
            sum_le_alternating_interval d (n - 1) hdn j]
          split_ifs <;> omega
        · refine sum_nonneg fun q _ ↦ ?_
          rw [extremalNonzeroSRM_row_eq_of_pos hm2 hipos q]
          simp [d, k, show q.1 < d by have := q.2; omega]

private lemma card_filter_icc_fin {m : ℕ} (a b : ℕ) (hbm : b < m) :
    (univ.filter fun i : Fin m ↦ ¬ (i.1 < a ∨ b < i.1)).card = b + 1 - a := by
  rw [← Nat.card_Icc a b]; refine card_bij (fun (i : Fin m) _ ↦ i.1)
    (fun i hi ↦ by simp only [mem_filter, mem_univ, true_and] at hi; rw [mem_Icc]; omega)
    (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦ ?_
  rw [mem_Icc] at hx
  exact ⟨⟨x, by omega⟩, by simp only [mem_filter, mem_univ, true_and]; omega, rfl⟩
private lemma sum_fin_odd (r : ℕ) : ∑ j : Fin r, (2 * j.1 + 1) = r ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring
private lemma sum_range_odd (r : ℕ) : ∑ j ∈ range r, (2 * j + 1) = r ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ 2 * j + 1) r]; exact sum_fin_odd r
private lemma sum_range_alt_cols {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (∑ s ∈ range r, if s % 2 = 0 then m else m - 1) = r * m - r / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    have hrm : r / 2 ≤ r * m := le_trans (Nat.div_le_self r 2) (Nat.le_mul_of_pos_right r hm)
    by_cases hr : r % 2 = 0
    · simp only [hr, ↓reduceIte, show (r + 1) / 2 = r / 2 by omega, Nat.succ_mul]; omega
    · simp only [hr, ↓reduceIte, show (r + 1) / 2 = r / 2 + 1 by omega, Nat.succ_mul]; omega
private lemma nonzeroCount_eq_sum_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (nonzeroCount A) = ∑ j : Fin n, (univ.filter fun i : Fin m ↦ A i j ≠ 0).card := by
  rw [nonzeroCount_def, show (univ : Finset (Fin m × Fin n)) = univ ×ˢ univ by ext; simp,
    card_eq_sum_ones, sum_filter, sum_product_right]
  exact sum_congr rfl fun j _ ↦ by rw [← sum_filter, card_eq_sum_ones]

/-- Exact nonzero count of `extremalNonzeroSRM m n` for `0 < m` and all `n : ℕ`. -/
theorem nonzeroCount_extremalNonzeroSRM {m n : ℕ} (hm : 0 < m) :
    (nonzeroCount (extremalNonzeroSRM m n)) =
      if m = 1 then n
      else if n ≤ m / 2 then n ^ 2
      else (m / 2) ^ 2 + (n - m / 2) * m - (n - m / 2) / 2 := by
  by_cases hm1 : m = 1
  · subst hm1; simp only [↓reduceIte, extremalNonzeroSRM_of_le_one le_rfl]
    have h1 := oneCount_sub_negOneCount_upsilonMatrix (m := 1) (n := n) zero_lt_one
    rw [(isSignRestricted_upsilonMatrix 1 n).isSignValued.nonzeroCount_eq_oneCount_add_negOneCount,
      h1.1, h1.2.1, add_zero]
  · have hm2 : 2 ≤ m := by omega
    simp only [hm1, ↓reduceIte, nonzeroCount_eq_sum_col]; set k := m / 2
    have hcol : ∀ j : Fin n,
        (univ.filter fun i : Fin m ↦ extremalNonzeroSRM m n i j ≠ 0).card =
          if j.1 < k then 2 * j.1 + 1 else if (j.1 - k) % 2 = 0 then m else m - 1 := fun j ↦ by
      let top := if j.1 < k then k - j.1 else if (j.1 - k) % 2 = 0 then 0 else 1
      let bot := if j.1 < k then k + j.1 else m - 1
      have hbm : bot < m := by dsimp only [bot]; split_ifs <;> omega
      have hfilt : (univ.filter fun i : Fin m ↦ extremalNonzeroSRM m n i j ≠ 0) =
          univ.filter fun i : Fin m ↦ ¬ (i.1 < top ∨ bot < i.1) := by
        ext i; simp only [mem_filter, mem_univ, true_and, extremalNonzeroSRM_apply_of_two_le hm2]
        change (if i.1 < top ∨ bot < i.1 then (0 : ℤ)
          else if (i.1 - top) % 2 = 0 then 1 else -1) ≠ 0 ↔ ¬ (i.1 < top ∨ bot < i.1)
        by_cases htb' : i.1 < top ∨ bot < i.1
        · simp [htb']
        · simp only [htb', ↓reduceIte, not_false_eq_true, iff_true]; split_ifs <;> decide
      rw [hfilt, card_filter_icc_fin top bot hbm]; dsimp only [top, bot]; split_ifs <;> omega
    simp_rw [hcol]
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ if j < k then 2 * j + 1 else if (j - k) % 2 = 0 then m else m - 1) n]
    by_cases hnk : n ≤ k
    · simp only [hnk, ↓reduceIte]
      rw [sum_congr rfl (g := fun j ↦ 2 * j + 1)
        fun j hj ↦ by simp [lt_of_lt_of_le (mem_range.mp hj) hnk], sum_range_odd]
    · simp only [hnk, ↓reduceIte]
      conv_lhs => rw [show n = k + (n - k) by omega, sum_range_add]
      have hleft : (∑ j ∈ range k,
            if j < k then 2 * j + 1 else if (j - k) % 2 = 0 then m else m - 1) = k ^ 2 := by
        rw [sum_congr rfl (g := fun j ↦ 2 * j + 1) fun j hj ↦ by simp [mem_range.mp hj],
          sum_range_odd]
      have hright : (∑ s ∈ range (n - k),
            if k + s < k then 2 * (k + s) + 1 else if (k + s - k) % 2 = 0 then m else m - 1) =
          (n - k) * m - (n - k) / 2 := by
        rw [sum_congr rfl (g := fun s ↦ if s % 2 = 0 then m else m - 1) fun s _ ↦ by
            simp [show ¬ k + s < k by omega, show k + s - k = s by omega],
          sum_range_alt_cols (by omega)]
      have hsub : (n - k) / 2 ≤ (n - k) * m :=
        le_trans (Nat.div_le_self _ 2) (Nat.le_mul_of_pos_right _ (by omega))
      rw [hleft, hright]; omega

end ExtremalConstructor

/-! ### 3. Clean 5-step upper bound, exact formula, and concrete benchmark examples -/

section UpperBoundAndExactFormula

private lemma card_filter_le_fin {n : ℕ} (j : Fin n) :
    (univ.filter fun q : Fin n ↦ q ≤ j).card = j.1 + 1 := by
  refine (card_bij (fun (q : Fin n) _ ↦ q.1)
    (fun q hq ↦ by
      simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hq; rw [mem_range]; omega)
    (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦ ?_).trans (card_range _)
  rw [mem_range] at hx
  exact ⟨⟨x, by omega⟩, by simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega, rfl⟩
private lemma sum_partialRowSum_le_of_isSignRestricted {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (j : Fin n) :
    ∑ i : Fin m, (partialRowSum A) i j ≤ j.1 + 1 := by
  simp_rw [partialRowSum_apply]; rw [sum_comm (f := fun i q ↦ A i q)]
  calc ∑ q : Fin n with q ≤ j, ∑ i : Fin m, A i q
      ≤ ∑ _q : Fin n with _q ≤ j, (1 : ℤ) := sum_le_sum fun q _ ↦ hA.colSum_le_one q
    _ = ((univ.filter fun q : Fin n ↦ q ≤ j).card : ℤ) := by simp
    _ = j.1 + 1 := by rw [card_filter_le_fin]; push_cast; rfl
private lemma col_nonzero_le_two_mul_add_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (j : Fin n) :
    (univ.filter fun i : Fin m ↦ A i j ≠ 0).card ≤ 2 * j.1 + 1 := by
  set P := univ.filter fun i : Fin m ↦ A i j = 1
  set N := univ.filter fun i : Fin m ↦ A i j = -1
  have hdisj : Disjoint P N := by rw [disjoint_filter]; intro _ _ h1 h2; omega
  have hunion : (univ.filter fun i : Fin m ↦ A i j ≠ 0) = P ∪ N := by
    ext i; rcases hA.entry_mem i j with h | h | h <;> simp [P, N, h]
  have hcol : A.colSum j = (P.card : ℤ) - (N.card : ℤ) := by
    have hpt : ∀ i : Fin m, A i j =
        (if A i j = 1 then (1 : ℤ) else 0) - (if A i j = -1 then (1 : ℤ) else 0) :=
      fun i ↦ by rcases hA.entry_mem i j with h | h | h <;> simp [h]
    rw [colSum_apply, sum_congr rfl fun i _ ↦ hpt i, sum_sub_distrib]; simp [P, N]
  have hPN : P.card ≤ N.card + 1 := by have := hA.colSum_le_one j; omega
  have hN_le : N.card ≤ j.1 := by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.2
      have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      have hemp : N = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        simp only [N, mem_filter, mem_univ, true_and, hj_eq] at hi
        rcases hA.apply_first_col_eq_zero_or_one hn i with h | h <;> omega
      simp [hemp]
    · let j' : Fin n := ⟨j.1 - 1, lt_trans (Nat.sub_lt hjpos zero_lt_one) j.2⟩
      have hj_eq : j = ⟨j'.1 + 1, by dsimp only [j']; omega⟩ := Fin.ext (by dsimp only [j']; omega)
      have hge1 : ∀ i ∈ N, (1 : ℤ) ≤ (partialRowSum A) i j' := fun i hi ↦ by
        have hstep : (partialRowSum A) i j = (partialRowSum A) i j' + A i j := by
          conv_lhs => rw [hj_eq, partialRowSum_apply, sum_le_succ_mk (fun q ↦ A i q)]
          rw [← hj_eq]; rfl
        have := (mem_filter.mp hi).2; have := hA.partialRowSum_nonneg i j; omega
      have hsum : (N.card : ℤ) ≤ j.1 :=
        (by simp : (N.card : ℤ) = ∑ _i ∈ N, (1 : ℤ)).trans_le <| (sum_le_sum hge1).trans <|
          (sum_le_univ_sum_of_nonneg fun i ↦ hA.partialRowSum_nonneg i j').trans <|
            (sum_partialRowSum_le_of_isSignRestricted hA j').trans_eq (by simp [j']; omega)
      omega
  rw [hunion, card_union_of_disjoint hdisj]; omega
private lemma entry_of_full_nonzero_col {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) {j : Fin n} (hfull : ∀ i : Fin m, A i j ≠ 0) (i : Fin m) :
    A i j = (if i.1 % 2 = 0 then 1 else -1) ∧
      (partialColSum A) i j = if i.1 % 2 = 0 then 1 else 0 := by
  obtain ⟨iv, hiv⟩ := i; induction iv with
  | zero =>
    have hpcs : (partialColSum A) ⟨0, hiv⟩ j = A ⟨0, hiv⟩ j := by
      rw [partialColSum_apply, filter_le_zero_mk hiv, sum_singleton]
    have h01 := hA.partialColSum_eq_zero_or_one ⟨0, hiv⟩ j
    have hnz := hfull ⟨0, hiv⟩; simp only [Nat.zero_mod, ↓reduceIte]; omega
  | succ s ih =>
    obtain ⟨_, hpcs_s⟩ := ih (Nat.lt_of_succ_lt hiv)
    have hstep : (partialColSum A) ⟨s + 1, hiv⟩ j =
        (partialColSum A) ⟨s, Nat.lt_of_succ_lt hiv⟩ j + A ⟨s + 1, hiv⟩ j := by
      rw [partialColSum_apply, sum_le_succ_mk _ hiv]; rfl
    have hent := hA.entry_mem ⟨s + 1, hiv⟩ j; have hnz := hfull ⟨s + 1, hiv⟩
    have h01 := hA.partialColSum_eq_zero_or_one ⟨s + 1, hiv⟩ j
    by_cases hpar : s % 2 = 0 <;> simp only [hpar, ↓reduceIte] at hpcs_s
    · simp only [show (s + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      rcases hent with h | h | h <;> rcases h01 with hc | hc <;> omega
    · simp only [show (s + 1) % 2 = 0 by omega, ↓reduceIte]
      rcases hent with h | h | h <;> rcases h01 with hc | hc <;> omega
private lemma card_odd_rows {m : ℕ} :
    (univ.filter fun i : Fin m ↦ i.1 % 2 = 1 ∧ i.1 < 2 * (m / 2)).card = m / 2 := by
  refine (card_bij (fun (i : Fin m) _ ↦ i.1 / 2)
    (fun i hi ↦ by simp only [mem_filter, mem_univ, true_and] at hi; rw [mem_range]; omega)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂; exact Fin.ext (by omega))
    fun t ht ↦ ?_).trans (card_range _)
  rw [mem_range] at ht
  exact ⟨⟨2 * t + 1, by omega⟩,
    by simp only [mem_filter, mem_univ, true_and]; omega, by simp only []; omega⟩
private lemma nonzeroCount_le_of_isSignRestricted_two_le {m n : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : (IsSignRestricted A)) :
    (nonzeroCount A) ≤
      if n ≤ m / 2 then n ^ 2 else (m / 2) ^ 2 + (n - m / 2) * m - (n - m / 2) / 2 := by
  set k := m / 2; have hk_pos : 1 ≤ k := by omega
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceIte, nonzeroCount_eq_sum_col]
    exact (sum_le_sum fun j _ ↦ col_nonzero_le_two_mul_add_one hA j).trans_eq (sum_fin_odd n)
  · simp only [hnk, ↓reduceIte]
    let j₀ : Fin n := ⟨k - 1, by omega⟩
    let L := univ.filter fun j : Fin n ↦ j ≤ j₀
    let R := univ.filter fun j : Fin n ↦ k ≤ j.1
    have hLR_disj : Disjoint L R := by
      rw [disjoint_filter]; intro j _ hj1 hj2; simp only [Fin.le_def, j₀] at hj1; omega
    have hLR_univ : L ∪ R = univ := by
      ext j; simp only [L, R, mem_union, mem_filter, mem_univ, true_and, iff_true, Fin.le_def, j₀]
      omega
    have hR_card : R.card = n - k := by
      have h1 := card_union_of_disjoint hLR_disj
      rw [hLR_univ, card_univ, Fintype.card_fin] at h1
      have hc : L.card = j₀.1 + 1 := card_filter_le_fin j₀; simp only [j₀] at hc; omega
    let nz : Fin n → ℕ := fun j ↦ (univ.filter fun i : Fin m ↦ A i j ≠ 0).card
    let T := R.filter fun j ↦ nz j = m; let T' := R.filter fun j ↦ nz j ≠ m
    have hTT'_disj : Disjoint T T' := by rw [disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have hTT'_union : T ∪ T' = R := by ext j; simp only [T, T', mem_union, mem_filter]; tauto
    set r := n - k; set t := T.card
    have ht_le_r : t ≤ r := by have : T.card ≤ R.card := card_filter_le R _; omega
    have hT'_card : T'.card = r - t := by
      have h1 := card_union_of_disjoint hTT'_disj; rw [hTT'_union, hR_card] at h1; omega
    let O := univ.filter fun i : Fin m ↦ i.1 % 2 = 1 ∧ i.1 < 2 * k
    have hO_card : O.card = k := card_odd_rows
    have hO_pref : ∑ i ∈ O, (partialRowSum A) i j₀ ≤ k :=
      (sum_le_univ_sum_of_nonneg fun i ↦ hA.partialRowSum_nonneg i j₀).trans
        ((sum_partialRowSum_le_of_isSignRestricted hA j₀).trans_eq (by simp only [j₀]; omega))
    have hT_col : ∀ j ∈ T, ∑ i ∈ O, A i j = -(k : ℤ) := fun j hj ↦ by
      have hfull_set : (univ.filter fun i : Fin m ↦ A i j ≠ 0) = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by simp [nz, (mem_filter.mp hj).2])
      have hfull : ∀ i : Fin m, A i j ≠ 0 := fun i ↦ by
        have hi : i ∈ univ.filter fun i : Fin m ↦ A i j ≠ 0 := hfull_set.symm ▸ mem_univ i
        exact (mem_filter.mp hi).2
      rw [sum_congr rfl (g := fun _ ↦ (-1 : ℤ)) fun i hi ↦ by
        rw [(entry_of_full_nonzero_col hA hfull i).1]
        simp [show i.1 % 2 ≠ 0 by have := (mem_filter.mp hi).2.1; omega]]
      simp [hO_card]
    have hT'_col : ∀ j ∈ T', ∑ i ∈ O, A i j ≤ k := fun j _ ↦
      (sum_le_sum fun i _ ↦ hA.entry_le_one i j).trans_eq (by simp [hO_card])
    have ht_bound : 2 * t ≤ r + 1 := by
      have h0 : (0 : ℤ) ≤ ∑ i ∈ O, A.rowSum i := sum_nonneg fun i _ ↦ hA.rowSum_nonneg i
      have hrow_split : ∀ i : Fin m,
          A.rowSum i = (partialRowSum A) i j₀ + (∑ j ∈ T, A i j) + ∑ j ∈ T', A i j := fun i ↦ by
        rw [rowSum_apply, ← hLR_univ, sum_union hLR_disj, ← hTT'_union, sum_union hTT'_disj,
          partialRowSum_apply, add_assoc]
      simp_rw [hrow_split, sum_add_distrib] at h0
      rw [sum_comm (s := O) (t := T) (f := fun i j ↦ A i j),
        sum_comm (s := O) (t := T') (f := fun i j ↦ A i j)] at h0
      have hsumT : ∑ j ∈ T, ∑ i ∈ O, A i j = -(t : ℤ) * (k : ℤ) := by
        rw [sum_congr rfl hT_col]; simp [t]
      have hsumT' : ∑ j ∈ T', ∑ i ∈ O, A i j ≤ ((r - t : ℕ) : ℤ) * (k : ℤ) :=
        (sum_le_sum hT'_col).trans_eq (by simp [hT'_card])
      have hcomb : (0 : ℤ) ≤ (1 + ((r - t : ℕ) : ℤ) - (t : ℤ)) * (k : ℤ) := by
        have hring : (k : ℤ) + -(t : ℤ) * (k : ℤ) + ((r - t : ℕ) : ℤ) * (k : ℤ) =
            (1 + ((r - t : ℕ) : ℤ) - (t : ℤ)) * (k : ℤ) := by ring
        linarith [h0, hO_pref, hsumT, hsumT', hring]
      have hlin := nonneg_of_mul_nonneg_left hcomb (by omega : (0 : ℤ) < (k : ℤ)); omega
    have hL_sum : ∑ j ∈ L, nz j ≤ k ^ 2 := by
      refine (sum_le_sum fun j _ ↦ col_nonzero_le_two_mul_add_one hA j).trans_eq ?_
      refine (sum_bij (fun (j : Fin n) _ ↦ j.1)
        (fun j hj ↦ by
          simp only [L, mem_filter, mem_univ, true_and, Fin.le_def, j₀] at hj
          rw [mem_range]; omega)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ?_) fun _ _ ↦ rfl).trans (sum_range_odd k)
      rw [mem_range] at hx
      exact ⟨⟨x, by omega⟩,
        by simp only [L, mem_filter, mem_univ, true_and, Fin.le_def, j₀]; omega, rfl⟩
    have hT_sum : ∑ j ∈ T, nz j = t * m := by
      rw [sum_congr rfl fun j hj ↦ (mem_filter.mp hj).2, sum_const, smul_eq_mul]
    have hT'_sum : ∑ j ∈ T', nz j ≤ (r - t) * (m - 1) := by
      refine (sum_le_sum (g := fun _ ↦ m - 1) fun j hj ↦ ?_).trans_eq
        (by rw [sum_const, smul_eq_mul, hT'_card])
      have hne : nz j ≠ m := (mem_filter.mp hj).2
      have hle_m : nz j ≤ m :=
        (card_filter_le (univ : Finset (Fin m)) _).trans_eq (by rw [card_univ, Fintype.card_fin])
      omega
    rw [nonzeroCount_eq_sum_col]; change ∑ j : Fin n, nz j ≤ k ^ 2 + r * m - r / 2
    rw [← hLR_univ, sum_union hLR_disj, ← hTT'_union, sum_union hTT'_disj]
    have hm1 : 1 ≤ m := by omega
    have h1 : t * m + (r - t) * (m - 1) = r * (m - 1) + t := by zify [ht_le_r, hm1]; ring
    have h2 : r * (m - 1) + r = r * m := by zify [hm1]; ring
    have hr_sub : r / 2 ≤ r * m := le_trans (Nat.div_le_self r 2) (Nat.le_mul_of_pos_right r hm1)
    omega

/-- `extremalNonzeroSRM m n` achieves `maxSRMNonzeros m n` for all dimensions `m, n : ℕ`. -/
theorem nonzeroCount_extremalNonzeroSRM_eq_maxSRMNonzeros (m n : ℕ) :
    (nonzeroCount (extremalNonzeroSRM m n)) = maxSRMNonzeros m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [maxSRMNonzeros_zero_left]; have := nonzeroCount_le_mul (extremalNonzeroSRM 0 n); omega
  refine le_antisymm (isSignRestricted_extremalNonzeroSRM m n).nonzeroCount_le_maxSRMNonzeros ?_
  obtain ⟨A, hA, hAnz⟩ := exists_isSignRestricted_nonzeroCount_eq_maxSRMNonzeros m n
  rw [← hAnz, nonzeroCount_extremalNonzeroSRM hm]
  by_cases hm1 : m = 1
  · subst hm1; simpa using nonzeroCount_le_mul A
  · simp only [hm1, ↓reduceIte]; exact nonzeroCount_le_of_isSignRestricted_two_le (by omega) hA

/-- Exact unconditional formula for $\zeta_{m,n}$ for all $0 < m$ and all $n : ℕ$. -/
theorem maxSRMNonzeros_eq {m n : ℕ} (hm : 0 < m) :
    maxSRMNonzeros m n =
      if m = 1 then n
      else if n ≤ m / 2 then n ^ 2
      else (m / 2) ^ 2 + (n - m / 2) * m - (n - m / 2) / 2 := by
  rw [← nonzeroCount_extremalNonzeroSRM_eq_maxSRMNonzeros, nonzeroCount_extremalNonzeroSRM hm]

@[simp, grind =] theorem maxSRMNonzeros_one_left (n : ℕ) : maxSRMNonzeros 1 n = n := by
  simp [maxSRMNonzeros_eq zero_lt_one]

/-- Explicit $6 \times 8$ extremal sign-restricted matrix with $37$ nonzero entries. -/
def exMax68 : Matrix (Fin 6) (Fin 8) ℤ :=
  Matrix.of ![![0, 0, 0, 1, 0, 1, 0, 1], ![0, 0, 1, -1, 1, -1, 1, -1],
    ![0, 1, -1, 1, -1, 1, -1, 1], ![1, -1, 1, -1, 1, -1, 1, -1],
    ![0, 1, -1, 1, -1, 1, -1, 1], ![0, 0, 1, -1, 1, -1, 1, -1]]

/-- Explicit $9 \times 11$ extremal sign-restricted matrix with $76$ nonzero entries. -/
def exMax911 : Matrix (Fin 9) (Fin 11) ℤ :=
  Matrix.of ![![0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1], ![0, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1],
    ![0, 0, 1, -1, 1, -1, 1, -1, 1, -1, 1], ![0, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1],
    ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1], ![0, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1],
    ![0, 0, 1, -1, 1, -1, 1, -1, 1, -1, 1], ![0, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1],
    ![0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 1]]

/-- `extremalNonzeroSRM 6 8` coincides with `exMax68` and has column sums `(1,1,1,0,1,0,1,0)`. -/
theorem extremalNonzeroSRM_six_eight :
    extremalNonzeroSRM 6 8 = exMax68 ∧
      (extremalNonzeroSRM 6 8).colSum = ![1, 1, 1, 0, 1, 0, 1, 0] := ⟨by decide, by decide⟩

/-- The maximum number of nonzero entries in a $6 \times 8$ sign-restricted matrix is $37$. -/
theorem maxSRMNonzeros_six_eight : maxSRMNonzeros 6 8 = 37 := by
  rw [maxSRMNonzeros_eq (by decide)]; decide

/-- `extremalNonzeroSRM 9 11` coincides with `exMax911`. -/
theorem extremalNonzeroSRM_nine_eleven : extremalNonzeroSRM 9 11 = exMax911 := by decide

/-- The maximum number of nonzero entries in a $9 \times 11$ sign-restricted matrix is $76$. -/
theorem maxSRMNonzeros_nine_eleven : maxSRMNonzeros 9 11 = 76 := by
  rw [maxSRMNonzeros_eq (by decide)]; decide

end UpperBoundAndExactFormula

/-! ### 4. Rectangular ceiling formula, 4-point errata disproofs, and diagonal specialization -/

section PaperFormulaAndErrata

/-- Literal right-hand side of the steady-state ceiling expression for $\zeta_{m,n}$ over `ℤ`. -/
def paperMaxNonzerosFormula (m n : ℕ) : ℤ :=
  if Even m then
    (m * n : ℤ) - ((m ^ 2 / 4 : ℕ) : ℤ) - ⌈((n : ℚ) - (m : ℚ) / 2 - 1) / 2⌉
  else
    (m * n : ℤ) - (((m ^ 2 - 1) / 4 : ℕ) : ℤ) - ⌈((n : ℚ) - ((m : ℚ) + 1) / 2) / 2⌉

theorem paperMaxNonzerosFormula_def (m n : ℕ) : paperMaxNonzerosFormula m n =
    if Even m then (m * n : ℤ) - ((m ^ 2 / 4 : ℕ) : ℤ) - ⌈((n : ℚ) - (m : ℚ) / 2 - 1) / 2⌉
    else (m * n : ℤ) - (((m ^ 2 - 1) / 4 : ℕ) : ℤ) -
      ⌈((n : ℚ) - ((m : ℚ) + 1) / 2) / 2⌉ := rfl

/-- Counterexample at $(m, n) = (1, 2)$: $\zeta_{1,2} = 2$, whereas `paperMaxNonzerosFormula 1 2`
evaluates to $1$. -/
theorem not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one_two :
    (maxSRMNonzeros 1 2 : ℤ) ≠ paperMaxNonzerosFormula 1 2 := by
  have h1 : ¬ Even 1 := by decide
  simp only [maxSRMNonzeros_one_left, paperMaxNonzerosFormula_def, h1, ↓reduceIte]; norm_num

/-- For every $n \ge 2$, $\zeta_{1,n} = n$ differs from `paperMaxNonzerosFormula 1 n`. -/
theorem not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one {n : ℕ} (hn : 2 ≤ n) :
    (maxSRMNonzeros 1 n : ℤ) ≠ paperMaxNonzerosFormula 1 n := by
  have h1 : ¬ Even 1 := by decide
  simp only [maxSRMNonzeros_one_left, paperMaxNonzerosFormula_def, h1, ↓reduceIte]
  have hpos : (0 : ℚ) < ((n : ℚ) - ((1 : ℚ) + 1) / 2) / 2 := by
    have hn' : (2 : ℚ) ≤ (n : ℚ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hceil : (1 : ℤ) ≤ ⌈((n : ℚ) - ((1 : ℚ) + 1) / 2) / 2⌉ := Int.one_le_ceil_iff.mpr hpos
  rw [(rfl : ((1 ^ 2 - 1) / 4 : ℕ) = 0)]; push_cast; omega

/-- Odd ramp-up counterexample at $(m, n) = (5, 1)$: $\zeta_{5,1} = 1$, whereas
`paperMaxNonzerosFormula 5 1 = 0`. -/
theorem not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_five_one :
    (maxSRMNonzeros 5 1 : ℤ) ≠ paperMaxNonzerosFormula 5 1 := by
  have h5 : ¬ Even 5 := by decide
  rw [maxSRMNonzeros_eq (by decide), paperMaxNonzerosFormula_def]
  simp only [h5, ↓reduceIte]; norm_num

/-- At $(m, n) = (6, 1)$, `paperMaxNonzerosFormula 6 1` evaluates to $-2 < 0$. -/
theorem paperMaxNonzerosFormula_six_one : paperMaxNonzerosFormula 6 1 = -2 := by
  have h6 : Even 6 := by decide
  simp only [paperMaxNonzerosFormula_def, h6, ↓reduceIte]; norm_num

/-- Even ramp-up counterexample at $(m, n) = (6, 1)$: $\zeta_{6,1} = 1 \ne -2$. -/
theorem not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_six_one :
    (maxSRMNonzeros 6 1 : ℤ) ≠ paperMaxNonzerosFormula 6 1 := by
  rw [maxSRMNonzeros_eq (by decide), paperMaxNonzerosFormula_six_one]; norm_num

private lemma ceil_sub_one_div_two (r : ℕ) : ⌈((r : ℚ) - 1) / 2⌉ = ((r / 2 : ℕ) : ℤ) := by
  apply Int.ceil_eq_iff.mpr; set q : ℕ := r / 2
  by_cases hr : r % 2 = 0
  · rw [show (r : ℚ) = 2 * (q : ℚ) by rw [show r = 2 * q by omega]; push_cast; ring]
    push_cast; constructor <;> linarith
  · rw [show (r : ℚ) = 2 * (q : ℚ) + 1 by rw [show r = 2 * q + 1 by omega]; push_cast; ring]
    push_cast; constructor <;> linarith

/-- **Repaired rectangular maximum-nonzeros formula**: for all $m \ge 2$ and $n \ge \lfloor m / 2
\rfloor$, $\zeta_{m,n}$ agrees with `paperMaxNonzerosFormula m n`. -/
theorem maxSRMNonzeros_eq_paperMaxNonzerosFormula {m n : ℕ} (hm : 2 ≤ m) (hn : m / 2 ≤ n) :
    (maxSRMNonzeros m n : ℤ) = paperMaxNonzerosFormula m n := by
  have hm_pos : 0 < m := by omega
  simp only [maxSRMNonzeros_eq hm_pos, show m ≠ 1 by omega, ↓reduceIte, paperMaxNonzerosFormula_def]
  set k := m / 2; set r := n - k
  have hn_eq : n = k + r := by omega
  have hr_sub : r / 2 ≤ r * m :=
    le_trans (Nat.div_le_self r 2) (Nat.le_mul_of_pos_right r hm_pos)
  have hlhs : ((if n ≤ k then n ^ 2 else k ^ 2 + r * m - r / 2 : ℕ) : ℤ) =
      (k : ℤ) ^ 2 + (r : ℤ) * (m : ℤ) - ((r / 2 : ℕ) : ℤ) := by
    by_cases hnk : n ≤ k
    · simp [show n = k by omega, show r = 0 by omega]
    · simp only [hnk, ↓reduceIte, Nat.cast_sub (le_trans hr_sub (Nat.le_add_left _ _))]
      push_cast; rfl
  rw [hlhs]
  by_cases heven : Even m
  · simp only [heven, ↓reduceIte]; obtain ⟨k', hk'⟩ := heven
    have hm_eq : m = 2 * k := by omega
    rw [show m ^ 2 / 4 = k ^ 2 by rw [hm_eq]; ring_nf; omega,
      show ((n : ℚ) - (m : ℚ) / 2 - 1) / 2 = ((r : ℚ) - 1) / 2 by
        rw [hn_eq, hm_eq]; push_cast; ring,
      ceil_sub_one_div_two, hn_eq, hm_eq]
    push_cast; ring
  · simp only [heven, ↓reduceIte]
    have hm_eq : m = 2 * k + 1 := by by_contra hne; exact heven ⟨m / 2, by omega⟩
    rw [show (m ^ 2 - 1) / 4 = k ^ 2 + k by
        rw [show m ^ 2 - 1 = 4 * (k ^ 2 + k) by
          rw [hm_eq]; have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
          omega]; omega,
      show ((n : ℚ) - ((m : ℚ) + 1) / 2) / 2 = ((r : ℚ) - 1) / 2 by
        rw [hn_eq, hm_eq]; push_cast; ring,
      ceil_sub_one_div_two, hn_eq, hm_eq]
    push_cast; ring

/-- Exact divisibility form of the diagonal maximum-nonzeros formula ($m = n$): for every positive
integer $n$, $4 \zeta_{n,n}$ equals $3 n^2 - n$ when $n \equiv 0, 3 \pmod 4$ and $3 n^2 - n + 2$
when $n \equiv 1, 2 \pmod 4$. -/
theorem four_mul_maxSRMNonzeros_diag_eq {n : ℕ} (hn : 0 < n) :
    4 * maxSRMNonzeros n n =
      if n % 4 = 0 ∨ n % 4 = 3 then 3 * n ^ 2 - n else 3 * n ^ 2 - n + 2 := by
  by_cases hn1 : n = 1
  · subst hn1; rw [maxSRMNonzeros_one_left]; decide
  · simp only [maxSRMNonzeros_eq hn, hn1, show ¬ n ≤ n / 2 by omega, ↓reduceIte]
    set q := n / 4; set k := n / 2; set s := (n - k) / 2
    have hnn : n ≤ n * n := Nat.le_mul_self n
    have hkn : k ≤ n := Nat.div_le_self n 2
    have hsub_lhs : s ≤ k ^ 2 + (n - k) * n :=
      (Nat.div_le_self _ 2).trans ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_add_left _ _))
    have hsub_rhs : n ≤ 3 * n ^ 2 := by rw [sq]; omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3 <;>
      [simp only [h0, true_or, ↓reduceIte];
       simp only [show ¬ (n % 4 = 0 ∨ n % 4 = 3) by omega, ↓reduceIte];
       simp only [show ¬ (n % 4 = 0 ∨ n % 4 = 3) by omega, ↓reduceIte];
       simp only [h3, or_true, ↓reduceIte]] <;> zify [hsub_lhs, hkn, hsub_rhs]
    · rw [show k = 2 * q by omega, show s = q by omega, show n = 4 * q by omega]; push_cast; ring
    · rw [show k = 2 * q by omega, show s = q by omega, show n = 4 * q + 1 by omega]
      push_cast; ring
    · rw [show k = 2 * q + 1 by omega, show s = q by omega, show n = 4 * q + 2 by omega]
      push_cast; ring
    · rw [show k = 2 * q + 1 by omega, show s = q + 1 by omega, show n = 4 * q + 3 by omega]
      push_cast; ring

/-- **Diagonal maximum-nonzeros formula**: for every positive integer $n$, $\zeta_{n,n} =
(3 n^2 - n) / 4$ if $n \equiv 0$ or $3 \pmod 4$, and $\zeta_{n,n} = (3 n^2 - n + 2) / 4$ if
$n \equiv 1$ or $2 \pmod 4$. -/
theorem maxSRMNonzeros_diag_eq {n : ℕ} (hn : 0 < n) :
    maxSRMNonzeros n n =
      if n % 4 = 0 ∨ n % 4 = 3 then (3 * n ^ 2 - n) / 4 else (3 * n ^ 2 - n + 2) / 4 := by
  have h4 := four_mul_maxSRMNonzeros_diag_eq hn; split_ifs at h4 ⊢ <;> omega

end PaperFormulaAndErrata

end Papers.arxiv_2101_04150
