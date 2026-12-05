module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Mohsin Ahmed, "Namaste Franklin, from
   the magic squares of Narayana Pandita", arXiv:2108.08915 (v1),
   https://arxiv.org/abs/2108.08915. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08915.FranklinProperties

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verification of Franklin Square Defining Properties (Proposition 2.1)

This module proves Proposition 2.1 of Maya Mohsin Ahmed, *Namaste Franklin, from the magic
squares of Narayana Pandita*, `arXiv:2108.08915v1`, showing that `franklinSquare (2 ^ r)` and
`franklinSquareAlgo1 (2 ^ r)` (`r ≥ 3`) satisfy all defining conditions of `IsFranklinSquare`.

## Main declarations

- `Papers.arxiv_2108_08915.franklinSquare_subSquare2x2Sum`: all continuous (toroidal)
  `2 × 2` sub-squares sum to `2 * magicPairSum (2 ^ r)`.
- `Papers.arxiv_2108_08915.franklinSquare_quarterColSum_q1`,
  `Papers.arxiv_2108_08915.franklinSquare_quarterColSum_q2`,
  `Papers.arxiv_2108_08915.franklinSquare_quarterColSum_q3`,
  `Papers.arxiv_2108_08915.franklinSquare_quarterColSum_q4`: the four quarter-column sums.
- `Papers.arxiv_2108_08915.franklinSquare_topHalfColSum`,
  `Papers.arxiv_2108_08915.franklinSquare_bottomHalfColSum`,
  `Papers.arxiv_2108_08915.franklinSquare_leftHalfRowSum`,
  `Papers.arxiv_2108_08915.franklinSquare_rightHalfRowSum`,
  `Papers.arxiv_2108_08915.franklinSquare_rowSum`,
  `Papers.arxiv_2108_08915.franklinSquare_colSum`: half-line and full-line sums.
- `Papers.arxiv_2108_08915.franklinSquare_leftBendDiagSum`,
  `Papers.arxiv_2108_08915.franklinSquare_rightBendDiagSum`,
  `Papers.arxiv_2108_08915.franklinSquare_topBendDiagSum`,
  `Papers.arxiv_2108_08915.franklinSquare_bottomBendDiagSum`: all four families of continuous
  bend diagonal sums equal `magicSum (2 ^ r)`.
- `Papers.arxiv_2108_08915.franklinSquare_isFranklinSquare`,
  `Papers.arxiv_2108_08915.franklinSquareAlgo1_isFranklinSquare`: complete verification of
  `IsFranklinSquare`.

## Source correspondence

- `franklinconstruct.tex` (`arXiv:2108.08915v1`), Section 2
  (``), Proposition 2.1 (Algorithm 2.1 produces a Franklin square).

## Formalization Notes

None for the statements proved here; the quarter-column sums in Step 2 of Proposition 2.1 use the
repaired interior row bands of Lemma 2.1 (`n / 4 < I < 3 * n / 4` vs `n / 4 < I ≤ n / 2`) and the
repaired `n / 4`-periodic `m'_i` offsets of Lemma 2.1(2).
-/

public section

namespace Papers.arxiv_2108_08915

/-! ### Private Arithmetic and Summation Helpers -/

section Helpers

private lemma two_pow_eq_eight_mul {r : ℕ} (hr : 3 ≤ r) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 ^ r = 8 * m := by
  rcases eight_dvd_two_pow hr with ⟨m, hm⟩
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  exact ⟨m, by omega, hm⟩

private lemma two_pow_sq_div_two {r m : ℕ} (hnm : 2 ^ r = 8 * m) :
    (2 ^ r) ^ 2 / 2 = 32 * m ^ 2 := by
  have : (2 ^ r) ^ 2 = 2 * (32 * m ^ 2) := by rw [hnm]; ring
  rw [this, Nat.mul_div_right _ (by decide)]

private lemma int_two_pow_eq {r m : ℕ} (hnm : 2 ^ r = 8 * m) :
    (2 : ℤ) ^ r = 8 * (m : ℤ) := by
  have h : (2 : ℤ) ^ r = ((2 ^ r : ℕ) : ℤ) := by norm_cast
  rw [h, hnm]; push_cast; ring

private lemma mod_of_ge_lt_two_mul {a M : ℕ} (h1 : M ≤ a) (h2 : a < 2 * M) :
    a % M = a - M := by
  have h : a = (a - M) + 1 * M := by omega
  conv_lhs => rw [h]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_lt_two_mul_ite {a M : ℕ} (h : a < 2 * M) :
    a % M = if a < M then a else a - M := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · exact mod_of_ge_lt_two_mul (by omega) h

private lemma fin_add_val_eq {n : ℕ} (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  rw [Fin.val_add]; exact mod_lt_two_mul_ite (by have := a.isLt; have := b.isLt; omega)

private lemma fin_sub_val_eq {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + n - b.val := by
  rw [Fin.sub_def]; dsimp only
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · have h1 : n - b.val + a.val = (a.val - b.val) + 1 * n := by omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show n - b.val + a.val = a.val + n - b.val by omega, Nat.mod_eq_of_lt (by omega)]

private lemma even_fin_add_iff {n : ℕ} (hn : 2 ∣ n) (a b : Fin n) :
    Even (a + b).val ↔ (Even a.val ↔ Even b.val) := by
  rcases hn with ⟨k, rfl⟩
  rw [fin_add_val_eq]
  have ha := a.isLt; have hb := b.isLt
  simp only [Nat.even_iff]
  split_ifs <;> omega

private lemma even_fin_sub_iff {n : ℕ} (hn : 2 ∣ n) (a b : Fin n) :
    Even (a - b).val ↔ (Even a.val ↔ Even b.val) := by
  rcases hn with ⟨k, rfl⟩
  rw [fin_sub_val_eq]
  have ha := a.isLt; have hb := b.isLt
  simp only [Nat.even_iff]
  split_ifs <;> omega

private lemma even_fin_add_one_iff {r : ℕ} (hr : 3 ≤ r) (j : Fin (2 ^ r)) :
    Even (j + 1).val ↔ ¬ Even j.val := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hE := even_fin_add_iff (two_dvd_two_pow hr) j 1
  have h1 : (1 : Fin (2 ^ r)).val = 1 := by
    simp [Nat.mod_eq_of_lt (show 1 < 2 ^ r by rw [hnm]; omega)]
  have hOdd1 : ¬ Even (1 : Fin (2 ^ r)).val := by rw [h1, Nat.even_iff]; omega
  tauto

private lemma fin_succ_eq_mk {n : ℕ} [NeZero n] (i : Fin n) (hi : i.val + 1 < n) :
    i + 1 = ⟨i.val + 1, hi⟩ := by
  ext; rw [Fin.val_add_one_of_lt' hi]

private lemma sum_fin_pair {m : ℕ} (f : Fin (2 * m) → ℕ) :
    (∑ i : Fin (2 * m), f i) =
      ∑ p : Fin m, (f ⟨2 * p.val, by omega⟩ + f ⟨2 * p.val + 1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin (2 * (m + 1)), f i) =
        ∑ i : Fin (2 * m + 1 + 1), f ⟨i.val, by omega⟩ :=
      Finset.sum_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin (2 * m + 1 + 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
    congr 1; exact ih (fun i ↦ f ⟨i.val, by omega⟩)

private lemma sum_fin_split {m : ℕ} (f : Fin (2 * m) → ℕ) :
    (∑ i : Fin (2 * m), f i) =
      ∑ p : Fin m, (f ⟨p.val, by omega⟩ + f ⟨m + p.val, by omega⟩) := by
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) ↦ i.val < m) f]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun p _ ↦ ⟨⟨p.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.isLt⟩,
        Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  · refine Finset.sum_bij
      (fun i hi ↦ (⟨i.val - m, by
        have := i.isLt; have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        have := Fin.mk.inj hab; exact Fin.ext (by omega))
      (fun p _ ↦ ⟨⟨m + p.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; congr 1; ext; dsimp; omega)

private lemma sum_fin_cast {a b : ℕ} (h : a = b) (f : Fin a → ℕ) (g : Fin b → ℕ)
    (hfg : ∀ i : Fin a, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    (∑ i : Fin a, f i) = ∑ j : Fin b, g j := by
  subst h; exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma sum_filter_Ico_fin {n a k : ℕ} (hak : a + k ≤ n) (f : Fin n → ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + k), f i) =
      ∑ p : Fin k, f ⟨a + p.val, by omega⟩ := by
  refine Finset.sum_bij
    (fun i hi ↦ (⟨i.val - a, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x hx y hy hxy ↦ by
      have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2
      have := Fin.mk.inj hxy; exact Fin.ext (by omega))
    (fun p _ ↦ ⟨⟨a + p.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; congr 1; ext; dsimp; omega)

private lemma sum_fin_fold {m : ℕ} (f : Fin (2 * m) → ℕ) :
    (∑ j : Fin (2 * m), f j) =
      ∑ p : Fin m, (f ⟨p.val, by omega⟩ + f ⟨2 * m - 1 - p.val, by omega⟩) := by
  rw [sum_fin_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ (⟨m - 1 - p.val, by have := p.isLt; omega⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ by
      have := a.isLt; have := b.isLt; have := Fin.mk.inj hab; exact Fin.ext (by omega))
    (fun q _ ↦ ⟨⟨m - 1 - q.val, by have := q.isLt; omega⟩, Finset.mem_univ _,
      Fin.ext (by have := q.isLt; dsimp; omega)⟩)
    (fun p _ ↦ by congr 1; ext; have := p.isLt; dsimp; omega)

private lemma sum_fin_quarter_split {r m : ℕ} (hnm : 2 ^ r = 8 * m)
    (f : Fin (2 ^ r / 2) → ℕ) :
    (∑ k : Fin (2 ^ r / 2), f k) =
      ∑ p : Fin (2 * m),
        (f ⟨p.val, by rw [hnm]; omega⟩ + f ⟨2 * m + p.val, by rw [hnm]; omega⟩) := by
  have hdiv : 2 ^ r / 2 = 2 * (2 * m) := by rw [hnm]; omega
  exact (sum_fin_cast hdiv f (fun k ↦ f ⟨k.val, by omega⟩) (fun _ ↦ rfl)).trans
    (sum_fin_split _)

private lemma blockIdx_val_eq {n : ℕ} (hn : 4 ∣ n) {j : ℕ} (hj : j < n) :
    franklinBlockIdx n j = if j < n / 4 then j + 3 * (n / 4) else j - n / 4 := by
  rcases hn with ⟨k, rfl⟩
  rw [franklinBlockIdx_def, show 4 * k / 4 = k by omega]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have heq : j + 3 * k = (j - k) + 1 * (4 * k) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

end Helpers

/-! ### Toroidal `2 × 2` Sub-Squares and Half-Line / Full-Line Sums -/

section SubSquaresAndLines

/-- Every toroidal `2 × 2` sub-square of `franklinSquare (2 ^ r)` (`r ≥ 3`) sums to
`2 * magicPairSum (2 ^ r)`. -/
theorem franklinSquare_subSquare2x2Sum {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r)) :
    subSquare2x2Sum (franklinSquare (2 ^ r)) i j = 2 * magicPairSum (2 ^ r) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hEJ := even_fin_add_one_iff hr j
  have hInt :
      ((franklinSquare (2 ^ r) i j : ℤ) + franklinSquare (2 ^ r) (i + 1) j) +
        ((franklinSquare (2 ^ r) i (j + 1) : ℤ) + franklinSquare (2 ^ r) (i + 1) (j + 1)) =
        2 * (magicPairSum (2 ^ r) : ℤ) := by
    by_cases hOut : i.val + 1 < 2 ^ r / 4 ∨ (3 * 2 ^ r / 4 ≤ i.val ∧ i.val + 1 < 2 ^ r)
    · have h1 := franklinSquare_adjRow_outer hr i j hOut
      have h2 := franklinSquare_adjRow_outer hr i (j + 1) hOut
      rw [h1, h2]
      by_cases hEi : Even i.val <;> by_cases hEj : Even j.val <;>
        simp [hEJ, hEi, hEj] <;> omega
    · by_cases hF : i.val + 1 = 2 ^ r / 4
      · have h1 := franklinSquare_adjRow_firstSeam hr i j hF
        have h2 := franklinSquare_adjRow_firstSeam hr i (j + 1) hF
        rw [h1, h2]; simp only [hEJ]; split_ifs <;> omega
      · by_cases hS : i.val + 1 = 3 * 2 ^ r / 4
        · have h1 := franklinSquare_adjRow_secondSeam hr i j hS
          have h2 := franklinSquare_adjRow_secondSeam hr i (j + 1) hS
          rw [h1, h2]; simp only [hEJ]; split_ifs <;> omega
        · by_cases hW : i.val = 2 ^ r - 1
          · have h1 := franklinSquare_adjRow_wrap hr i j hW
            have h2 := franklinSquare_adjRow_wrap hr i (j + 1) hW
            rw [h1, h2]; simp only [hEJ]; split_ifs <;> omega
          · have hMid1 : 2 ^ r / 4 ≤ i.val := by omega
            have hMid2 : i.val + 1 < 3 * 2 ^ r / 4 := by have := i.isLt; omega
            have h1 := franklinSquare_adjRow_middle hr i j hMid1 hMid2
            have h2 := franklinSquare_adjRow_middle hr i (j + 1) hMid1 hMid2
            rw [h1, h2]
            by_cases hEi : Even i.val <;> by_cases hEj : Even j.val <;>
              simp [hEJ, hEi, hEj] <;> omega
  rw [subSquare2x2Sum_def]; omega

private lemma quarterColSum_outer_aux {r m : ℕ} (hr : 3 ≤ r) (hnm : 2 ^ r = 8 * m)
    (j : Fin (2 ^ r)) (a : ℕ) (haEven : Even a) (haLe : a + 2 * m ≤ 2 ^ r)
    (haOut : ∀ p : Fin m,
      a + 2 * p.val + 1 < 2 ^ r / 4 ∨
        (3 * 2 ^ r / 4 ≤ a + 2 * p.val ∧ a + 2 * p.val + 1 < 2 ^ r)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ r) ↦ a ≤ i.val ∧ i.val < a + 2 * m),
        franklinSquare (2 ^ r) i j) =
      if Even j.val then (2 ^ r / 8) * (magicPairSum (2 ^ r) + 1)
      else (2 ^ r / 8) * (magicPairSum (2 ^ r) - 1) := by
  rw [sum_filter_Ico_fin haLe, sum_fin_pair]
  have hTerm : ∀ p : Fin m,
      franklinSquare (2 ^ r) ⟨a + 2 * p.val, by omega⟩ j +
        franklinSquare (2 ^ r) ⟨a + (2 * p.val + 1), by omega⟩ j =
      if Even j.val then magicPairSum (2 ^ r) + 1 else magicPairSum (2 ^ r) - 1 := by
    intro p
    let i0 : Fin (2 ^ r) := ⟨a + 2 * p.val, by omega⟩
    have hAdj := franklinSquare_adjRow_outer hr i0 j (haOut p)
    have hSucc : i0 + 1 = ⟨a + (2 * p.val + 1), by omega⟩ := by
      rw [fin_succ_eq_mk i0 (by dsimp only [i0]; omega)]; ext; dsimp [i0]; omega
    rw [hSucc] at hAdj
    have hEv : Even i0.val := by
      dsimp only [i0]; rw [Nat.even_iff] at haEven ⊢; omega
    have hN1 : 1 ≤ magicPairSum (2 ^ r) := by rw [magicPairSum_def]; omega
    by_cases hEj : Even j.val
    · have hCond : (Even i0.val ↔ Even j.val) := iff_of_true hEv hEj
      rw [ite_eq_left hCond] at hAdj; dsimp only [i0] at hAdj; rw [ite_eq_left hEj]; omega
    · have hCond : ¬ (Even i0.val ↔ Even j.val) := fun h ↦ hEj (h.mp hEv)
      rw [ite_eq_right hCond] at hAdj; dsimp only [i0] at hAdj; rw [ite_eq_right hEj]; omega
  simp_rw [hTerm, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [show 2 ^ r / 8 = m by rw [hnm]; omega]
  split_ifs <;> rfl

private lemma quarterColSum_middle_aux {r m : ℕ} (hr : 3 ≤ r) (hnm : 2 ^ r = 8 * m)
    (j : Fin (2 ^ r)) (a : ℕ) (haEven : Even a) (haLe : a + 2 * m ≤ 2 ^ r)
    (haMid : ∀ p : Fin m, 2 ^ r / 4 ≤ a + 2 * p.val ∧ a + 2 * p.val + 1 < 3 * 2 ^ r / 4) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ r) ↦ a ≤ i.val ∧ i.val < a + 2 * m),
        franklinSquare (2 ^ r) i j) =
      if Even j.val then (2 ^ r / 8) * (magicPairSum (2 ^ r) - 1)
      else (2 ^ r / 8) * (magicPairSum (2 ^ r) + 1) := by
  rw [sum_filter_Ico_fin haLe, sum_fin_pair]
  have hTerm : ∀ p : Fin m,
      franklinSquare (2 ^ r) ⟨a + 2 * p.val, by omega⟩ j +
        franklinSquare (2 ^ r) ⟨a + (2 * p.val + 1), by omega⟩ j =
      if Even j.val then magicPairSum (2 ^ r) - 1 else magicPairSum (2 ^ r) + 1 := by
    intro p
    let i0 : Fin (2 ^ r) := ⟨a + 2 * p.val, by omega⟩
    have hAdj := franklinSquare_adjRow_middle hr i0 j (haMid p).1 (haMid p).2
    have hSucc : i0 + 1 = ⟨a + (2 * p.val + 1), by omega⟩ := by
      rw [fin_succ_eq_mk i0 (by dsimp only [i0]; omega)]; ext; dsimp [i0]; omega
    rw [hSucc] at hAdj
    have hEv : Even i0.val := by
      dsimp only [i0]; rw [Nat.even_iff] at haEven ⊢; omega
    have hN1 : 1 ≤ magicPairSum (2 ^ r) := by rw [magicPairSum_def]; omega
    by_cases hEj : Even j.val
    · have hCond : (Even i0.val ↔ Even j.val) := iff_of_true hEv hEj
      rw [ite_eq_left hCond] at hAdj; dsimp only [i0] at hAdj; rw [ite_eq_left hEj]; omega
    · have hCond : ¬ (Even i0.val ↔ Even j.val) := fun h ↦ hEj (h.mp hEv)
      rw [ite_eq_right hCond] at hAdj; dsimp only [i0] at hAdj; rw [ite_eq_right hEj]; omega
  simp_rw [hTerm, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [show 2 ^ r / 8 = m by rw [hnm]; omega]
  split_ifs <;> rfl

/-- First quarter-column sum (`0 ≤ i.val < 2 ^ r / 4`) of `franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_quarterColSum_q1 {r : ℕ} (hr : 3 ≤ r) (j : Fin (2 ^ r)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ r) ↦ i.val < 2 ^ r / 4),
        franklinSquare (2 ^ r) i j) =
      if Even j.val then (2 ^ r / 8) * (magicPairSum (2 ^ r) + 1)
      else (2 ^ r / 8) * (magicPairSum (2 ^ r) - 1) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hDiv4 : 2 ^ r / 4 = 2 * m := by rw [hnm]; omega
  have hFilt :
      Finset.univ.filter (fun i : Fin (2 ^ r) ↦ i.val < 2 ^ r / 4) =
        Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 0 ≤ i.val ∧ i.val < 0 + 2 * m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_le, zero_add]
    rw [hDiv4]
  rw [hFilt]
  exact quarterColSum_outer_aux hr hnm j 0 Even.zero (by rw [hnm]; omega)
    (fun p ↦ Or.inl (by rw [hnm]; omega))

/-- Second quarter-column sum (`2 ^ r / 4 ≤ i.val < 2 ^ r / 2`) of `franklinSquare (2 ^ r)`
(`r ≥ 3`). -/
theorem franklinSquare_quarterColSum_q2 {r : ℕ} (hr : 3 ≤ r) (j : Fin (2 ^ r)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 2 ^ r / 4 ≤ i.val ∧ i.val < 2 ^ r / 2),
        franklinSquare (2 ^ r) i j) =
      if Even j.val then (2 ^ r / 8) * (magicPairSum (2 ^ r) - 1)
      else (2 ^ r / 8) * (magicPairSum (2 ^ r) + 1) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hDiv2 : 2 ^ r / 2 = 4 * m := by rw [hnm]; omega
  have hDiv4 : 2 ^ r / 4 = 2 * m := by rw [hnm]; omega
  have hFilt :
      Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 2 ^ r / 4 ≤ i.val ∧ i.val < 2 ^ r / 2) =
        Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 2 * m ≤ i.val ∧ i.val < 2 * m + 2 * m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hDiv4, hDiv2]; omega
  rw [hFilt]
  exact quarterColSum_middle_aux hr hnm j (2 * m) ⟨m, by omega⟩ (by rw [hnm]; omega)
    (fun p ↦ ⟨by rw [hnm]; omega, by rw [hnm]; omega⟩)

/-- Third quarter-column sum (`2 ^ r / 2 ≤ i.val < 3 * 2 ^ r / 4`) of `franklinSquare (2 ^ r)`
(`r ≥ 3`). -/
theorem franklinSquare_quarterColSum_q3 {r : ℕ} (hr : 3 ≤ r) (j : Fin (2 ^ r)) :
    (∑ i ∈ Finset.univ.filter
        (fun i : Fin (2 ^ r) ↦ 2 ^ r / 2 ≤ i.val ∧ i.val < 3 * 2 ^ r / 4),
        franklinSquare (2 ^ r) i j) =
      if Even j.val then (2 ^ r / 8) * (magicPairSum (2 ^ r) - 1)
      else (2 ^ r / 8) * (magicPairSum (2 ^ r) + 1) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hDiv2 : 2 ^ r / 2 = 4 * m := by rw [hnm]; omega
  have hDiv34 : 3 * 2 ^ r / 4 = 6 * m := by rw [hnm]; omega
  have hFilt :
      Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 2 ^ r / 2 ≤ i.val ∧ i.val < 3 * 2 ^ r / 4) =
        Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 4 * m ≤ i.val ∧ i.val < 4 * m + 2 * m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hDiv2, hDiv34]; omega
  rw [hFilt]
  exact quarterColSum_middle_aux hr hnm j (4 * m) ⟨2 * m, by omega⟩ (by rw [hnm]; omega)
    (fun p ↦ ⟨by rw [hnm]; omega, by rw [hnm]; omega⟩)

/-- Fourth quarter-column sum (`3 * 2 ^ r / 4 ≤ i.val`) of `franklinSquare (2 ^ r)` (`r ≥ 3`). -/
theorem franklinSquare_quarterColSum_q4 {r : ℕ} (hr : 3 ≤ r) (j : Fin (2 ^ r)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 3 * 2 ^ r / 4 ≤ i.val),
        franklinSquare (2 ^ r) i j) =
      if Even j.val then (2 ^ r / 8) * (magicPairSum (2 ^ r) + 1)
      else (2 ^ r / 8) * (magicPairSum (2 ^ r) - 1) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hDiv34 : 3 * 2 ^ r / 4 = 6 * m := by rw [hnm]; omega
  have hFilt :
      Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 3 * 2 ^ r / 4 ≤ i.val) =
        Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 6 * m ≤ i.val ∧ i.val < 6 * m + 2 * m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : i.val < 8 * m := by rw [← hnm]; exact i.isLt
    rw [hDiv34]; omega
  rw [hFilt]
  exact quarterColSum_outer_aux hr hnm j (6 * m) ⟨3 * m, by omega⟩ (by rw [hnm]; omega)
    (fun p ↦ Or.inr ⟨by rw [hnm]; omega, by rw [hnm]; omega⟩)

/-- Every top half-column sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r) / 2`. -/
theorem franklinSquare_topHalfColSum {r : ℕ} (hr : 3 ≤ r) (j : Fin (2 ^ r)) :
    topHalfColSum (franklinSquare (2 ^ r)) j = magicSum (2 ^ r) / 2 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hDiv2 : 2 ^ r / 2 = 4 * m := by rw [hnm]; omega
  have hDiv4 : 2 ^ r / 4 = 2 * m := by rw [hnm]; omega
  have hDiv8 : 2 ^ r / 8 = m := by rw [hnm]; omega
  rw [topHalfColSum_def]
  have hSplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun i : Fin (2 ^ r) ↦ i.val < 2 ^ r / 2))
    (fun i : Fin (2 ^ r) ↦ i.val < 2 ^ r / 4) (fun i ↦ franklinSquare (2 ^ r) i j)
  have hF1 :
      (Finset.univ.filter (fun i : Fin (2 ^ r) ↦ i.val < 2 ^ r / 2)).filter
        (fun i : Fin (2 ^ r) ↦ i.val < 2 ^ r / 4) =
      Finset.univ.filter (fun i : Fin (2 ^ r) ↦ i.val < 2 ^ r / 4) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hDiv2, hDiv4]; omega
  have hF2 :
      (Finset.univ.filter (fun i : Fin (2 ^ r) ↦ i.val < 2 ^ r / 2)).filter
        (fun i : Fin (2 ^ r) ↦ ¬ i.val < 2 ^ r / 4) =
      Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 2 ^ r / 4 ≤ i.val ∧ i.val < 2 ^ r / 2) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← hSplit, hF1, hF2, franklinSquare_quarterColSum_q1 hr j,
    franklinSquare_quarterColSum_q2 hr j, (magicSum_div_two_of_four_dvd (four_dvd_two_pow hr)).2,
    hDiv8, hDiv4]
  have hN1 : 1 ≤ magicPairSum (2 ^ r) := by rw [magicPairSum_def]; omega
  split_ifs <;> (zify [hN1]; ring)

/-- Every bottom half-column sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r) / 2`. -/
theorem franklinSquare_bottomHalfColSum {r : ℕ} (hr : 3 ≤ r) (j : Fin (2 ^ r)) :
    bottomHalfColSum (franklinSquare (2 ^ r)) j = magicSum (2 ^ r) / 2 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hDiv2 : 2 ^ r / 2 = 4 * m := by rw [hnm]; omega
  have hDiv4 : 2 ^ r / 4 = 2 * m := by rw [hnm]; omega
  have hDiv8 : 2 ^ r / 8 = m := by rw [hnm]; omega
  have hDiv34 : 3 * 2 ^ r / 4 = 6 * m := by rw [hnm]; omega
  rw [bottomHalfColSum_def]
  have hSplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 2 ^ r / 2 ≤ i.val))
    (fun i : Fin (2 ^ r) ↦ i.val < 3 * 2 ^ r / 4) (fun i ↦ franklinSquare (2 ^ r) i j)
  have hF1 :
      (Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 2 ^ r / 2 ≤ i.val)).filter
        (fun i : Fin (2 ^ r) ↦ i.val < 3 * 2 ^ r / 4) =
      Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 2 ^ r / 2 ≤ i.val ∧ i.val < 3 * 2 ^ r / 4) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hF2 :
      (Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 2 ^ r / 2 ≤ i.val)).filter
        (fun i : Fin (2 ^ r) ↦ ¬ i.val < 3 * 2 ^ r / 4) =
      Finset.univ.filter (fun i : Fin (2 ^ r) ↦ 3 * 2 ^ r / 4 ≤ i.val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hDiv2, hDiv34]; omega
  rw [← hSplit, hF1, hF2, franklinSquare_quarterColSum_q3 hr j,
    franklinSquare_quarterColSum_q4 hr j, (magicSum_div_two_of_four_dvd (four_dvd_two_pow hr)).2,
    hDiv8, hDiv4]
  have hN1 : 1 ≤ magicPairSum (2 ^ r) := by rw [magicPairSum_def]; omega
  split_ifs <;> (zify [hN1]; ring)

private lemma franklinSquare_col_pair_complement {r : ℕ} (hr : 3 ≤ r) (i j1 j2 : Fin (2 ^ r))
    (hPar : j1.val % 2 ≠ j2.val % 2)
    (hBlk : franklinBlockIdx (2 ^ r) j1.val + franklinBlockIdx (2 ^ r) j2.val = 2 ^ r - 1) :
    franklinSquare (2 ^ r) i j1 + franklinSquare (2 ^ r) i j2 = magicPairSum (2 ^ r) := by
  have hn0 : 0 < 2 ^ r := pow_pos (by decide) r
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  have hs := franklinSeedCol_bounds hn4 hn0 i
  have hb1 := franklinBlockIdx_lt hn0 j1.val
  have hb2 := franklinBlockIdx_lt hn0 j2.val
  rw [franklinSquare_apply, franklinSquare_apply, franklinChadya_apply, franklinChadya_apply,
    franklinFlippedChadaka_apply, franklinFlippedChadaka_apply, magicPairSum_def]
  have hb1' : franklinBlockIdx (2 ^ r) j1.val ≤ 2 ^ r - 1 := by omega
  have hb2' : franklinBlockIdx (2 ^ r) j2.val ≤ 2 ^ r - 1 := by omega
  have hBlkSub : (2 ^ r - 1 - franklinBlockIdx (2 ^ r) j1.val) +
      (2 ^ r - 1 - franklinBlockIdx (2 ^ r) j2.val) = 2 ^ r - 1 := by omega
  have hSeedPair : franklinSeedCol (2 ^ r) i + (2 ^ r + 1 - franklinSeedCol (2 ^ r) i) =
      2 ^ r + 1 := by omega
  have hTot : (2 ^ r + 1) + (2 ^ r - 1) * 2 ^ r = (2 ^ r) ^ 2 + 1 := by
    zify [show 1 ≤ 2 ^ r by omega]; ring
  by_cases h1 : i.val % 2 = j1.val % 2
  · have h2 : ¬ i.val % 2 = j2.val % 2 := by omega
    rw [ite_eq_left h1, ite_eq_right h2]
    by_cases hEv : Even i.val <;> simp only [hEv, ↓reduceIte]
    · calc (franklinSeedCol (2 ^ r) i + franklinBlockIdx (2 ^ r) j1.val * 2 ^ r) +
          ((2 ^ r + 1 - franklinSeedCol (2 ^ r) i) +
            franklinBlockIdx (2 ^ r) j2.val * 2 ^ r)
          = (franklinSeedCol (2 ^ r) i + (2 ^ r + 1 - franklinSeedCol (2 ^ r) i)) +
              (franklinBlockIdx (2 ^ r) j1.val + franklinBlockIdx (2 ^ r) j2.val) * 2 ^ r := by
            ring
        _ = (2 ^ r) ^ 2 + 1 := by rw [hSeedPair, hBlk, hTot]
    · calc (franklinSeedCol (2 ^ r) i +
            (2 ^ r - 1 - franklinBlockIdx (2 ^ r) j1.val) * 2 ^ r) +
          ((2 ^ r + 1 - franklinSeedCol (2 ^ r) i) +
            (2 ^ r - 1 - franklinBlockIdx (2 ^ r) j2.val) * 2 ^ r)
          = (franklinSeedCol (2 ^ r) i + (2 ^ r + 1 - franklinSeedCol (2 ^ r) i)) +
              ((2 ^ r - 1 - franklinBlockIdx (2 ^ r) j1.val) +
                (2 ^ r - 1 - franklinBlockIdx (2 ^ r) j2.val)) * 2 ^ r := by ring
        _ = (2 ^ r) ^ 2 + 1 := by rw [hSeedPair, hBlkSub, hTot]
  · have h2 : i.val % 2 = j2.val % 2 := by omega
    rw [ite_eq_right h1, ite_eq_left h2]
    by_cases hEv : Even i.val <;> simp only [hEv, ↓reduceIte]
    · calc ((2 ^ r + 1 - franklinSeedCol (2 ^ r) i) +
            franklinBlockIdx (2 ^ r) j1.val * 2 ^ r) +
          (franklinSeedCol (2 ^ r) i + franklinBlockIdx (2 ^ r) j2.val * 2 ^ r)
          = (franklinSeedCol (2 ^ r) i + (2 ^ r + 1 - franklinSeedCol (2 ^ r) i)) +
              (franklinBlockIdx (2 ^ r) j1.val + franklinBlockIdx (2 ^ r) j2.val) * 2 ^ r := by
            ring
        _ = (2 ^ r) ^ 2 + 1 := by rw [hSeedPair, hBlk, hTot]
    · calc ((2 ^ r + 1 - franklinSeedCol (2 ^ r) i) +
            (2 ^ r - 1 - franklinBlockIdx (2 ^ r) j1.val) * 2 ^ r) +
          (franklinSeedCol (2 ^ r) i +
            (2 ^ r - 1 - franklinBlockIdx (2 ^ r) j2.val) * 2 ^ r)
          = (franklinSeedCol (2 ^ r) i + (2 ^ r + 1 - franklinSeedCol (2 ^ r) i)) +
              ((2 ^ r - 1 - franklinBlockIdx (2 ^ r) j1.val) +
                (2 ^ r - 1 - franklinBlockIdx (2 ^ r) j2.val)) * 2 ^ r := by ring
        _ = (2 ^ r) ^ 2 + 1 := by rw [hSeedPair, hBlkSub, hTot]

/-- Every left half-row sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r) / 2`. -/
theorem franklinSquare_leftHalfRowSum {r : ℕ} (hr : 3 ≤ r) (i : Fin (2 ^ r)) :
    leftHalfRowSum (franklinSquare (2 ^ r)) i = magicSum (2 ^ r) / 2 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  have hDiv4 : 2 ^ r / 4 = 2 * m := by rw [hnm]; omega
  rw [leftHalfRowSum_eq_sum_fin,
    sum_fin_cast (show 2 ^ r / 2 = 2 * (2 * m) by rw [hnm]; omega) _
      (fun k : Fin (2 * (2 * m)) ↦ franklinSquare (2 ^ r) i ⟨k.val, by rw [hnm]; omega⟩)
      (fun _ ↦ rfl),
    sum_fin_fold]
  have hPair : ∀ p : Fin (2 * m),
      franklinSquare (2 ^ r) i ⟨p.val, by rw [hnm]; omega⟩ +
        franklinSquare (2 ^ r) i ⟨2 * (2 * m) - 1 - p.val, by rw [hnm]; omega⟩ =
      magicPairSum (2 ^ r) := by
    intro p
    refine franklinSquare_col_pair_complement hr i _ _ (by dsimp; omega) ?_
    have hb1 := blockIdx_val_eq hn4 (show p.val < 2 ^ r by rw [hnm]; omega)
    have hb2 := blockIdx_val_eq hn4 (show 2 * (2 * m) - 1 - p.val < 2 ^ r by rw [hnm]; omega)
    dsimp only; rw [hb1, hb2, hDiv4]
    split_ifs <;> rw [hnm] <;> omega
  simp_rw [hPair, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    (magicSum_div_two_of_four_dvd hn4).2, hDiv4]

/-- Every right half-row sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r) / 2`. -/
theorem franklinSquare_rightHalfRowSum {r : ℕ} (hr : 3 ≤ r) (i : Fin (2 ^ r)) :
    rightHalfRowSum (franklinSquare (2 ^ r)) i = magicSum (2 ^ r) / 2 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  have hDiv2 : 2 ^ r / 2 = 4 * m := by rw [hnm]; omega
  have hDiv4 : 2 ^ r / 4 = 2 * m := by rw [hnm]; omega
  rw [rightHalfRowSum_eq_sum_fin hn2,
    sum_fin_cast (show 2 ^ r / 2 = 2 * (2 * m) by rw [hnm]; omega) _
      (fun k : Fin (2 * (2 * m)) ↦
        franklinSquare (2 ^ r) i ⟨2 ^ r / 2 + k.val, by rw [hnm]; omega⟩)
      (fun _ ↦ rfl),
    sum_fin_fold]
  have hPair : ∀ p : Fin (2 * m),
      franklinSquare (2 ^ r) i ⟨2 ^ r / 2 + p.val, by rw [hnm]; omega⟩ +
        franklinSquare (2 ^ r) i ⟨2 ^ r / 2 + (2 * (2 * m) - 1 - p.val), by rw [hnm]; omega⟩ =
      magicPairSum (2 ^ r) := by
    intro p
    refine franklinSquare_col_pair_complement hr i _ _ (by dsimp; rw [hDiv2]; omega) ?_
    have hb1 := blockIdx_val_eq hn4 (show 2 ^ r / 2 + p.val < 2 ^ r by rw [hnm]; omega)
    have hb2 := blockIdx_val_eq hn4
      (show 2 ^ r / 2 + (2 * (2 * m) - 1 - p.val) < 2 ^ r by rw [hnm]; omega)
    dsimp only; rw [hb1, hb2, hDiv2, hDiv4]
    split_ifs <;> rw [hnm] <;> omega
  simp_rw [hPair, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    (magicSum_div_two_of_four_dvd hn4).2, hDiv4]

/-- Every row sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals `magicSum (2 ^ r)`. -/
theorem franklinSquare_rowSum {r : ℕ} (hr : 3 ≤ r) (i : Fin (2 ^ r)) :
    rowSum (franklinSquare (2 ^ r)) i = magicSum (2 ^ r) := by
  rw [← leftHalfRowSum_add_rightHalfRowSum, franklinSquare_leftHalfRowSum hr i,
    franklinSquare_rightHalfRowSum hr i]
  rcases (magicSum_div_two_of_four_dvd (four_dvd_two_pow hr)).1 with ⟨k, hk⟩; omega

/-- Every column sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals `magicSum (2 ^ r)`. -/
theorem franklinSquare_colSum {r : ℕ} (hr : 3 ≤ r) (j : Fin (2 ^ r)) :
    colSum (franklinSquare (2 ^ r)) j = magicSum (2 ^ r) := by
  rw [← topHalfColSum_add_bottomHalfColSum, franklinSquare_topHalfColSum hr j,
    franklinSquare_bottomHalfColSum hr j]
  rcases (magicSum_div_two_of_four_dvd (four_dvd_two_pow hr)).1 with ⟨k, hk⟩; omega

end SubSquaresAndLines

/-! ### Continuous Bend Diagonals and `IsFranklinSquare` Proof -/

section BendDiagonals

private lemma bendDiag_horiz_cancel {r m : ℕ} (hr : 3 ≤ r) (hnm : 2 ^ r = 8 * m)
    (p : Fin (2 * m)) (j1 j2 : Fin (2 ^ r)) (hjPar : Even j1.val ↔ Even j2.val) :
    (franklinSquare (2 ^ r) ⟨p.val, by rw [hnm]; omega⟩ j1 +
      franklinSquare (2 ^ r) ⟨2 ^ r - 1 - p.val, by rw [hnm]; omega⟩ j1) +
    (franklinSquare (2 ^ r) ⟨2 * m + p.val, by rw [hnm]; omega⟩ j2 +
      franklinSquare (2 ^ r) ⟨2 ^ r - 1 - (2 * m + p.val), by rw [hnm]; omega⟩ j2) =
    2 * magicPairSum (2 ^ r) := by
  let i1 : Fin (2 ^ r) := ⟨p.val, by rw [hnm]; omega⟩
  let i2 : Fin (2 ^ r) := ⟨2 * m + p.val, by rw [hnm]; omega⟩
  have hE1 := franklinSquare_equidist_horizontal_top hr i1 j1 (by dsimp [i1]; rw [hnm]; omega)
  have hE2 := franklinSquare_equidist_horizontal_middle hr i2 j2
    (by dsimp [i2]; rw [hnm]; omega) (by dsimp [i2]; rw [hnm]; omega)
  dsimp only at hE1 hE2
  have hRev1 : Fin.rev i1 = ⟨2 ^ r - 1 - p.val, by rw [hnm]; omega⟩ := by
    ext; simp [i1]; omega
  have hRev2 : Fin.rev i2 = ⟨2 ^ r - 1 - (2 * m + p.val), by rw [hnm]; omega⟩ := by
    ext; simp [i2]; omega
  have hiPar : Even i1.val ↔ Even i2.val := by
    dsimp only [i1, i2]; rw [Nat.even_iff, Nat.even_iff]; omega
  have hDiv2 : (2 : ℤ) ^ r / 2 = 4 * m := by rw [int_two_pow_eq hnm]; omega
  have hDiv4 : (2 : ℤ) ^ r / 4 = 2 * m := by rw [int_two_pow_eq hnm]; omega
  have hI1 : (i1.val : ℤ) = (p.val : ℤ) := rfl
  have hI2 : (i2.val : ℤ) = 2 * (m : ℤ) + (p.val : ℤ) := by
    change ((2 * m + p.val : ℕ) : ℤ) = 2 * (m : ℤ) + (p.val : ℤ)
    rw [Nat.cast_add, Nat.cast_mul]; rfl
  rw [hDiv2, hI1] at hE1
  rw [hDiv2, hDiv4, hI2] at hE2
  have hEq : (Even i1.val ↔ Even j1.val) ↔ (Even i2.val ↔ Even j2.val) := by
    rw [hiPar, hjPar]
  have hSum :
      (franklinSquare (2 ^ r) i1 j1 : ℤ) + franklinSquare (2 ^ r) (Fin.rev i1) j1 +
      ((franklinSquare (2 ^ r) i2 j2 : ℤ) + franklinSquare (2 ^ r) (Fin.rev i2) j2) =
      2 * (magicPairSum (2 ^ r) : ℤ) := by
    by_cases h1 : (Even i1.val ↔ Even j1.val)
    · have h2 := hEq.mp h1
      simp only [h1, h2, ↓reduceIte] at hE1 hE2
      omega
    · have h2 : ¬ (Even i2.val ↔ Even j2.val) := fun h ↦ h1 (hEq.mpr h)
      simp only [h1, h2, ↓reduceIte] at hE1 hE2
      omega
  rw [hRev1, hRev2] at hSum
  exact Int.ofNat.inj hSum

private lemma bendDiag_vert_cancel {r m : ℕ} (hr : 3 ≤ r) (hnm : 2 ^ r = 8 * m)
    (p : Fin (2 * m)) (r1 r2 : Fin (2 ^ r)) (hrPar : Even r1.val ↔ Even r2.val) :
    (franklinSquare (2 ^ r) r1 ⟨p.val, by rw [hnm]; omega⟩ +
      franklinSquare (2 ^ r) r1 ⟨2 ^ r - 1 - p.val, by rw [hnm]; omega⟩) +
    (franklinSquare (2 ^ r) r2 ⟨2 * m + p.val, by rw [hnm]; omega⟩ +
      franklinSquare (2 ^ r) r2 ⟨2 ^ r - 1 - (2 * m + p.val), by rw [hnm]; omega⟩) =
    2 * magicPairSum (2 ^ r) := by
  let j1 : Fin (2 ^ r) := ⟨p.val, by rw [hnm]; omega⟩
  let j2 : Fin (2 ^ r) := ⟨2 * m + p.val, by rw [hnm]; omega⟩
  have hV1 := franklinSquare_equidist_vertical_left hr r1 j1 (by dsimp [j1]; rw [hnm]; omega)
  have hV2 := franklinSquare_equidist_vertical_mid hr r2 j2
    (by dsimp [j2]; rw [hnm]; omega) (by dsimp [j2]; rw [hnm]; omega)
  have hRev1 : Fin.rev j1 = ⟨2 ^ r - 1 - p.val, by rw [hnm]; omega⟩ := by
    ext; simp [j1]; omega
  have hRev2 : Fin.rev j2 = ⟨2 ^ r - 1 - (2 * m + p.val), by rw [hnm]; omega⟩ := by
    ext; simp [j2]; omega
  rw [hRev1] at hV1; rw [hRev2] at hV2
  have hmLe : halfSquarePlusOne (2 ^ r) ≤ 2 * magicPairSum (2 ^ r) := by
    rw [halfSquarePlusOne_def, magicPairSum_def, two_pow_sq_div_two hnm, hnm]; nlinarith
  rw [hV1, hV2]
  by_cases hE : Even r1.val
  · have hE2 := hrPar.mp hE; simp only [hE, hE2, ↓reduceIte]; omega
  · have hE2 : ¬ Even r2.val := fun h ↦ hE (hrPar.mpr h)
    simp only [hE, hE2, ↓reduceIte]; omega

/-- Every left bend diagonal sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r)`. -/
theorem franklinSquare_leftBendDiagSum {r : ℕ} (hr : 3 ≤ r) (c : Fin (2 ^ r)) :
    leftBendDiagSum (franklinSquare (2 ^ r)) c = magicSum (2 ^ r) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  rw [leftBendDiagSum_def, sum_fin_quarter_split hnm]
  have hPair : ∀ p : Fin (2 * m), _ = 2 * magicPairSum (2 ^ r) := fun p ↦
    bendDiag_horiz_cancel hr hnm p (c + ⟨p.val, by rw [hnm]; omega⟩)
      (c + ⟨2 * m + p.val, by rw [hnm]; omega⟩) (by
        rw [even_fin_add_iff hn2, even_fin_add_iff hn2]
        dsimp; simp only [Nat.even_iff]; omega)
  simp_rw [hPair, Finset.sum_const, Finset.card_fin, smul_eq_mul, magicSum_eq]
  rw [show 2 ^ r / 2 = 4 * m by rw [hnm]; omega]; ring

/-- Every right bend diagonal sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r)`. -/
theorem franklinSquare_rightBendDiagSum {r : ℕ} (hr : 3 ≤ r) (c : Fin (2 ^ r)) :
    rightBendDiagSum (franklinSquare (2 ^ r)) c = magicSum (2 ^ r) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  rw [rightBendDiagSum_def, sum_fin_quarter_split hnm]
  have hPair : ∀ p : Fin (2 * m), _ = 2 * magicPairSum (2 ^ r) := fun p ↦
    bendDiag_horiz_cancel hr hnm p (c - ⟨p.val, by rw [hnm]; omega⟩)
      (c - ⟨2 * m + p.val, by rw [hnm]; omega⟩) (by
        rw [even_fin_sub_iff hn2, even_fin_sub_iff hn2]
        dsimp; simp only [Nat.even_iff]; omega)
  simp_rw [hPair, Finset.sum_const, Finset.card_fin, smul_eq_mul, magicSum_eq]
  rw [show 2 ^ r / 2 = 4 * m by rw [hnm]; omega]; ring

/-- Every top bend diagonal sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r)`. -/
theorem franklinSquare_topBendDiagSum {r : ℕ} (hr : 3 ≤ r) (r0 : Fin (2 ^ r)) :
    topBendDiagSum (franklinSquare (2 ^ r)) r0 = magicSum (2 ^ r) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  rw [topBendDiagSum_def, sum_fin_quarter_split hnm]
  have hPair : ∀ p : Fin (2 * m), _ = 2 * magicPairSum (2 ^ r) := fun p ↦
    bendDiag_vert_cancel hr hnm p (r0 + ⟨p.val, by rw [hnm]; omega⟩)
      (r0 + ⟨2 * m + p.val, by rw [hnm]; omega⟩) (by
        rw [even_fin_add_iff hn2, even_fin_add_iff hn2]
        dsimp; simp only [Nat.even_iff]; omega)
  simp_rw [hPair, Finset.sum_const, Finset.card_fin, smul_eq_mul, magicSum_eq]
  rw [show 2 ^ r / 2 = 4 * m by rw [hnm]; omega]; ring

/-- Every bottom bend diagonal sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r)`. -/
theorem franklinSquare_bottomBendDiagSum {r : ℕ} (hr : 3 ≤ r) (r0 : Fin (2 ^ r)) :
    bottomBendDiagSum (franklinSquare (2 ^ r)) r0 = magicSum (2 ^ r) := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  rw [bottomBendDiagSum_def, sum_fin_quarter_split hnm]
  have hPair : ∀ p : Fin (2 * m), _ = 2 * magicPairSum (2 ^ r) := fun p ↦
    bendDiag_vert_cancel hr hnm p (r0 - ⟨p.val, by rw [hnm]; omega⟩)
      (r0 - ⟨2 * m + p.val, by rw [hnm]; omega⟩) (by
        rw [even_fin_sub_iff hn2, even_fin_sub_iff hn2]
        dsimp; simp only [Nat.even_iff]; omega)
  simp_rw [hPair, Finset.sum_const, Finset.card_fin, smul_eq_mul, magicSum_eq]
  rw [show 2 ^ r / 2 = 4 * m by rw [hnm]; omega]; ring

/-- For every `r ≥ 3`, `franklinSquare (2 ^ r)` is a Franklin square. -/
theorem franklinSquare_isFranklinSquare {r : ℕ} (hr : 3 ≤ r) :
    IsFranklinSquare (franklinSquare (2 ^ r)) := by
  refine ⟨⟨r, hr, rfl⟩, franklinSquare_isEntryBijection hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨franklinSquare_leftHalfRowSum hr i, franklinSquare_rightHalfRowSum hr i⟩
  · intro j; exact ⟨franklinSquare_topHalfColSum hr j, franklinSquare_bottomHalfColSum hr j⟩
  · intro c; exact ⟨franklinSquare_leftBendDiagSum hr c, franklinSquare_rightBendDiagSum hr c⟩
  · intro r0; exact ⟨franklinSquare_topBendDiagSum hr r0, franklinSquare_bottomBendDiagSum hr r0⟩
  · intro i j; exact franklinSquare_subSquare2x2Sum hr i j

/-- For every `r ≥ 3`, the square constructed by `franklinSquareAlgo1 (2 ^ r)` is a Franklin
square. -/
theorem franklinSquareAlgo1_isFranklinSquare {r : ℕ} (hr : 3 ≤ r) :
    IsFranklinSquare (franklinSquareAlgo1 (2 ^ r)) := by
  rw [franklinSquareAlgo1_eq_franklinSquare hr]
  exact franklinSquare_isFranklinSquare hr

end BendDiagonals

end Papers.arxiv_2108_08915
