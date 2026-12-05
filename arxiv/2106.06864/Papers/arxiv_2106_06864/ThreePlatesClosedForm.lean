module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Papers.arxiv_2106_06864.ThreePlatesDiagonals
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-!
# Closed Form of Path Multiplicities Within Three Glass Plates

This module formalizes Section 4 of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun,
and Yuan-Ting Huang, *"On the Refinement of Certain Statistics on Alternating Words"*
(`arXiv:2106.06864v1`), under standard Lean axioms.

Building on the matrix entries `m^n_{i,j} = N(n, i, j)` and the `2n + 3` nonzero diagonal
sequences `S^n_1, ..., S^n_{2n+3}` in `Papers.arxiv_2106_06864.ThreePlatesDiagonals`, this
module analyzes higher-order forward difference sequences `d(S, j)`, arithmetic orders, and
anti-diagonal binomial leading terms to establish the product-of-two-binomials closed form for
`N(n, i, j)` over all nonnegative integer triples `(n, i, j)`.

## Main declarations

* `Papers.arxiv_2106_06864.diffSeq`, `Papers.arxiv_2106_06864.IsArithSeqOfOrder`,
  `Papers.arxiv_2106_06864.leadingTerm`: iterated forward difference sequences `d(S, i)`,
  higher-order arithmetic sequences, and leading terms `LT(S)`.
* `Papers.arxiv_2106_06864.diagSeq_one_zero`,
  `Papers.arxiv_2106_06864.isArithSeqOfOrder_diagSeq_even`,
  `Papers.arxiv_2106_06864.isArithSeqOfOrder_diagSeq_odd`: leading term of `S^n_1` and
  arithmetic orders of `S^n_{2k+2}` and `S^n_{2k+3}`.
* `Papers.arxiv_2106_06864.leadingTerm_diagSeq`,
  `Papers.arxiv_2106_06864.leadingTerm_diffSeq_diagSeq_recursion`,
  `Papers.arxiv_2106_06864.leadingTerm_diffSeq_diagSeq_binomial_ratio`: binomial leading terms
  of `S^n_i`, recursion for `LT(d(S^n_i, j))`, and binomial ratios of difference leading terms.
* `Papers.arxiv_2106_06864.paperChoose`,
  `Papers.arxiv_2106_06864.pathCount_three_closed_form`,
  `Papers.arxiv_2106_06864.mEntry_closed_form`,
  `Papers.arxiv_2106_06864.example_4_10_pathCount_757`: extended binomial coefficient convention
  `C(-1, -1) = 1`, general closed form for `N(n, i, j)`, and evaluation `N(7, 5, 7) = 840`.

## Source correspondence

* Section 4, Definition 4.4: `diffSeq`, `IsArithSeqOfOrder`, `leadingTerm`.
* Section 4, Theorem 4.6 (leading term and arithmetic orders): `diagSeq_one_zero`,
  `isArithSeqOfOrder_diagSeq_even`, `isArithSeqOfOrder_diagSeq_odd`.
* Section 4, Theorem 4.7: `leadingTerm_diagSeq`.
* Section 4, Lemma 4.8: `leadingTerm_diffSeq_diagSeq_recursion`.
* Section 4, Theorem 4.9: `leadingTerm_diffSeq_diagSeq_eq`,
  `leadingTerm_diffSeq_diagSeq_binomial_ratio`.
* Section 4, Example 4.10: `example_4_10_pathCount_757`.
* Section 4, Theorem 4.11: `paperChoose`, `pathCount_three_closed_form`, `mEntry_closed_form`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Difference Sequences `d(S, i)`, Arithmetic Order, and Leading Terms -/

/-- The difference sequence `d(S, i)` of order `i` of a sequence `S : ℕ → ℤ`, defined as the
`i`-fold forward difference `(fwdDiff 1)^[i] S`. -/
def diffSeq (S : ℕ → ℤ) (i : ℕ) : ℕ → ℤ :=
  (fwdDiff (1 : ℕ))^[i] S

lemma diffSeq_def (S : ℕ → ℤ) (i : ℕ) : diffSeq S i = (fwdDiff (1 : ℕ))^[i] S := by rfl

@[simp, grind =]
lemma diffSeq_zero (S : ℕ → ℤ) : diffSeq S 0 = S := by rfl

lemma diffSeq_succ (S : ℕ → ℤ) (i m : ℕ) :
    diffSeq S (i + 1) m = diffSeq S i (m + 1) - diffSeq S i m := by
  rw [diffSeq, Function.iterate_succ_apply']
  rfl

private lemma diffSeq_zero_seq (i : ℕ) : diffSeq 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext m
    simp [diffSeq_succ, ih]

/-- A sequence `S : ℕ → ℤ` is an arithmetic sequence of order `0` if it is constant, and an
arithmetic sequence of order `k + 1` if `m ↦ S (m + 1) - S m` is an arithmetic sequence of
order `k`. -/
def IsArithSeqOfOrder : ℕ → (ℕ → ℤ) → Prop
  | 0, S => ∀ a b : ℕ, S a = S b
  | k + 1, S => IsArithSeqOfOrder k (fun m ↦ S (m + 1) - S m)

@[simp, grind =]
lemma isArithSeqOfOrder_zero_iff (S : ℕ → ℤ) :
    IsArithSeqOfOrder 0 S ↔ ∀ a b : ℕ, S a = S b := by rfl

@[simp, grind =]
lemma isArithSeqOfOrder_succ_iff (k : ℕ) (S : ℕ → ℤ) :
    IsArithSeqOfOrder (k + 1) S ↔ IsArithSeqOfOrder k (fun m ↦ S (m + 1) - S m) := by rfl

/-- A sequence `S` is an arithmetic sequence of order `k` if and only if its `k`-th forward
difference sequence `diffSeq S k` is constant. -/
theorem isArithSeqOfOrder_iff_diffSeq_const (k : ℕ) (S : ℕ → ℤ) :
    IsArithSeqOfOrder k S ↔ ∀ a b : ℕ, diffSeq S k a = diffSeq S k b := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [isArithSeqOfOrder_succ_iff, ih]
    rfl

private lemma isArithSeqOfOrder_iff_diffSeq_succ_eq_zero (k : ℕ) (S : ℕ → ℤ) :
    IsArithSeqOfOrder k S ↔ diffSeq S (k + 1) = 0 := by
  rw [isArithSeqOfOrder_iff_diffSeq_const]
  constructor
  · intro h
    ext m
    rw [diffSeq_succ, Pi.zero_apply, sub_eq_zero]
    exact h (m + 1) m
  · intro h a b
    have h0 : ∀ m, diffSeq S k m = diffSeq S k 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hm := congr_fun h m
        rw [diffSeq_succ, Pi.zero_apply, sub_eq_zero] at hm
        rw [hm, ihm]
    rw [h0 a, h0 b]

/-- Every difference sequence of order `j > k` of an arithmetic sequence of order `k` vanishes. -/
theorem diffSeq_eq_zero_of_gt {k j : ℕ} {S : ℕ → ℤ}
    (hS : IsArithSeqOfOrder k S) (hkj : k < j) : diffSeq S j = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hkj
  have hk0 := (isArithSeqOfOrder_iff_diffSeq_succ_eq_zero k S).mp hS
  rw [show k + r + 1 = r + (k + 1) by omega, diffSeq, Function.iterate_add_apply]
  change diffSeq (diffSeq S (k + 1)) r = 0
  rw [hk0, diffSeq_zero_seq]

/-- The leading term `LT(S) = S(0)` of a sequence `S : ℕ → ℤ`. -/
def leadingTerm (S : ℕ → ℤ) : ℤ := S 0

lemma leadingTerm_def (S : ℕ → ℤ) : leadingTerm S = S 0 := by rfl

@[simp, grind =]
lemma leadingTerm_zero : leadingTerm 0 = 0 := by rfl

/-! ### Arithmetic Orders of Diagonal Sequences `S^n_i` -/

/-- The leading term of the bottom-most nonzero diagonal sequence `S^n_1` of `M_n` equals `1`. -/
theorem diagSeq_one_zero (n : ℕ) : leadingTerm (diagSeq n 1) = 1 := by
  rw [leadingTerm_def, diagSeq_one_apply]
  have hv := mEntry_antidiag_odd n 0
  simpa using hv

private lemma fwdDiff_diagSeq_succ (m : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * (m + 1) + 3) :
    fwdDiff (1 : ℕ) (diagSeq (m + 1) i) =
      fwdDiff (1 : ℕ) (diagSeq m i) + fun t ↦ diagSeq m (i - 2) (t + 1) := by
  ext t
  simp only [fwdDiff, Pi.add_apply]
  by_cases h1 : i = 1
  · subst h1
    simp only [diagSeq_one_apply, Nat.reduceSubDiff, diagSeq_zero, Pi.zero_apply, add_zero]
    let R : ℤ := (m : ℤ) + 2 + t
    have hd := mEntry_diag_diff (n := (m : ℤ) + 1) (by omega) R t
    simp only [add_sub_cancel_right] at hd
    have hzero : mEntry m (R + 1) t = 0 := mEntry_eq_zero_of_diag_out m (by omega)
    rw [hzero, Nat.cast_zero, add_zero] at hd
    have e1 : (↑(m + 1) : ℤ) + 1 + ↑(t + 1) = R + 1 := by push_cast; omega
    have e2 : (↑(m + 1) : ℤ) + 1 + (t : ℤ) = R := by push_cast; omega
    have e3 : (m : ℤ) + 1 + ↑(t + 1) = R := by push_cast; omega
    have e4 : (m : ℤ) + 1 + (t : ℤ) = R - 1 := by omega
    have ec : (↑(t + 1) : ℤ) = (t : ℤ) + 1 := by push_cast; rfl
    have em : (↑(m + 1) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
    rw [e1, e2, e3, e4, ec, em]
    exact hd
  · rcases Nat.even_or_odd (i - 2) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hi_eq : i = 2 * r + 2 := by omega
      subst hi_eq
      have hsub : 2 * r + 2 - 2 = 2 * r := by omega
      rw [hsub]
      have hrm1 : r ≤ m + 1 := by omega
      rw [diagSeq_even_apply hrm1, diagSeq_even_apply hrm1]
      have hdiag_m :
          ∀ u : ℕ, diagSeq m (2 * r + 2) u = (mEntry m ((m : ℤ) - r + u) (r + u) : ℤ) :=
        fun u ↦ by
          by_cases hrm : r ≤ m
          · exact diagSeq_even_apply hrm u
          · rw [diagSeq_eq_zero_of_gt (by rw [length_sortedDiags]; omega), Pi.zero_apply]
            symm
            rw [Nat.cast_eq_zero]
            exact mEntry_eq_zero_of_diag_out m (by omega)
      rw [hdiag_m (t + 1), hdiag_m t]
      let R : ℤ := (m : ℤ) + 1 - r + t
      let C : ℤ := (r : ℤ) + t
      have hd := mEntry_diag_diff (n := (m : ℤ) + 1) (by omega) R C
      simp only [add_sub_cancel_right] at hd
      have e1 : (↑(m + 1) : ℤ) - r + ↑(t + 1) = R + 1 := by push_cast; omega
      have e2 : (r : ℤ) + ↑(t + 1) = C + 1 := by push_cast; omega
      have e3 : (↑(m + 1) : ℤ) - r + (t : ℤ) = R := by push_cast; omega
      have e4 : (m : ℤ) - r + ↑(t + 1) = R := by push_cast; omega
      have e5 : (m : ℤ) - r + (t : ℤ) = R - 1 := by omega
      have em : (↑(m + 1) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
      have hlast : diagSeq m (2 * r) (t + 1) = (mEntry m (R + 1) C : ℤ) := by
        cases r with
        | zero =>
          rw [Nat.mul_zero, diagSeq_zero, Pi.zero_apply]
          symm
          rw [Nat.cast_eq_zero]
          exact mEntry_eq_zero_of_diag_out m (by omega)
        | succ r' =>
          have hidx : 2 * (r' + 1) = 2 * r' + 2 := by ring
          rw [hidx, diagSeq_even_apply (by omega)]
          have hr' : (m : ℤ) - r' + ↑(t + 1) = R + 1 := by dsimp [R]; ring
          have hc' : (r' : ℤ) + ↑(t + 1) = C := by dsimp [C]; ring
          rw [hr', hc']
      rw [e1, e2, e3, e4, e5, em, hlast]
      exact hd
    · have hi_eq : i = 2 * r + 3 := by omega
      subst hi_eq
      have hsub : 2 * r + 3 - 2 = 2 * r + 1 := by omega
      rw [hsub]
      have hrm1 : r ≤ m + 1 := by omega
      rw [diagSeq_odd_apply hrm1, diagSeq_odd_apply hrm1]
      have hdiag_m :
          ∀ u : ℕ, diagSeq m (2 * r + 3) u = (mEntry m ((m : ℤ) - r + u) (r + 1 + u) : ℤ) :=
        fun u ↦ by
          by_cases hrm : r ≤ m
          · exact diagSeq_odd_apply hrm u
          · rw [diagSeq_eq_zero_of_gt (by rw [length_sortedDiags]; omega), Pi.zero_apply]
            symm
            rw [Nat.cast_eq_zero]
            exact mEntry_eq_zero_of_diag_out m (by omega)
      rw [hdiag_m (t + 1), hdiag_m t]
      let R : ℤ := (m : ℤ) + 1 - r + t
      let C : ℤ := (r : ℤ) + 1 + t
      have hd := mEntry_diag_diff (n := (m : ℤ) + 1) (by omega) R C
      simp only [add_sub_cancel_right] at hd
      have e1 : (↑(m + 1) : ℤ) - r + ↑(t + 1) = R + 1 := by push_cast; omega
      have e2 : (r : ℤ) + 1 + ↑(t + 1) = C + 1 := by push_cast; omega
      have e3 : (↑(m + 1) : ℤ) - r + (t : ℤ) = R := by push_cast; omega
      have e4 : (m : ℤ) - r + ↑(t + 1) = R := by push_cast; omega
      have e5 : (m : ℤ) - r + (t : ℤ) = R - 1 := by omega
      have em : (↑(m + 1) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
      have hlast : diagSeq m (2 * r + 1) (t + 1) = (mEntry m (R + 1) C : ℤ) := by
        cases r with
        | zero =>
          simp only [Nat.mul_zero, zero_add, diagSeq_one_apply]
          have hr' : (m : ℤ) + 1 + ↑(t + 1) = R + 1 := by dsimp [R]; ring
          have hc' : (↑(t + 1) : ℤ) = C := by dsimp [C]; ring
          rw [hr', hc']
        | succ r' =>
          have hidx : 2 * (r' + 1) + 1 = 2 * r' + 3 := by ring
          rw [hidx, diagSeq_odd_apply (by omega)]
          have hr' : (m : ℤ) - r' + ↑(t + 1) = R + 1 := by dsimp [R]; ring
          have hc' : (r' : ℤ) + 1 + ↑(t + 1) = C := by dsimp [C]; ring
          rw [hr', hc']
      rw [e1, e2, e3, e4, e5, em, hlast]
      exact hd

private lemma diffSeq_diagSeq_recursion {n i j : ℕ} (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * n + 3) (hj : 1 ≤ j) :
    diffSeq (diagSeq n i) j =
      diffSeq (diagSeq (n - 1) i) j +
      diffSeq (diagSeq (n - 1) (i - 2)) j +
      diffSeq (diagSeq (n - 1) (i - 2)) (j - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hshift : (fun t ↦ diagSeq m (i - 2) (t + 1)) =
      fwdDiff (1 : ℕ) (diagSeq m (i - 2)) + diagSeq m (i - 2) := by
    ext t; simp [fwdDiff]
  calc
    diffSeq (diagSeq (m + 1) i) (q + 1)
      = (fwdDiff (1 : ℕ))^[q] (fwdDiff (1 : ℕ) (diagSeq (m + 1) i)) :=
        Function.iterate_succ_apply _ q _
    _ = (fwdDiff (1 : ℕ))^[q]
          (fwdDiff (1 : ℕ) (diagSeq m i) +
            (fwdDiff (1 : ℕ) (diagSeq m (i - 2)) + diagSeq m (i - 2))) := by
        rw [fwdDiff_diagSeq_succ m hi1 hi2, hshift]
    _ = diffSeq (diagSeq m i) (q + 1) +
          diffSeq (diagSeq m (i - 2)) (q + 1) +
          diffSeq (diagSeq m (i - 2)) q := by
        rw [fwdDiff_iter_add, fwdDiff_iter_add, ← add_assoc]
        rfl

private lemma isArithSeqOfOrder_diagSeq_pair :
    ∀ (n k : ℕ), k ≤ n →
      IsArithSeqOfOrder k (diagSeq n (2 * k + 2)) ∧
      IsArithSeqOfOrder k (diagSeq n (2 * k + 3)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp only [isArithSeqOfOrder_iff_diffSeq_succ_eq_zero]
    constructor
    · ext t
      rw [diffSeq_succ, diffSeq_zero, diagSeq_even_apply le_rfl, diagSeq_even_apply le_rfl,
        Pi.zero_apply]
      simp only [Nat.cast_zero, sub_zero, zero_add]
      rw [mEntry_zero, mEntry_zero]
      split_ifs <;> omega
    · ext t
      rw [diffSeq_succ, diffSeq_zero, diagSeq_odd_apply le_rfl, diagSeq_odd_apply le_rfl,
        Pi.zero_apply]
      simp only [Nat.cast_zero, sub_zero, zero_add]
      rw [mEntry_zero, mEntry_zero]
      split_ifs <;> omega
  | succ n ih =>
    intro k hk
    simp only [isArithSeqOfOrder_iff_diffSeq_succ_eq_zero]
    cases k with
    | zero =>
      have ih0 := ih 0 (Nat.zero_le n)
      constructor
      · rw [diffSeq_diagSeq_recursion (by omega) (by omega) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel, Nat.sub_self, diagSeq_zero, diffSeq_zero_seq,
          (isArithSeqOfOrder_iff_diffSeq_succ_eq_zero 0 _).mp ih0.1, add_zero]
      · rw [diffSeq_diagSeq_recursion (by omega) (by omega) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel, Nat.reduceSubDiff,
          (isArithSeqOfOrder_iff_diffSeq_succ_eq_zero 0 _).mp ih0.2, zero_add]
        ext t
        rw [Pi.add_apply, diffSeq_succ, diffSeq_zero, sub_add_cancel, Pi.zero_apply]
        exact diagSeq_one_pos n (by omega)
    | succ k =>
      have hk0 := ih k (by omega)
      have hgt_even : diffSeq (diagSeq n (2 * k + 2)) (k + 2) = 0 :=
        diffSeq_eq_zero_of_gt hk0.1 (by omega)
      have hgt_odd : diffSeq (diagSeq n (2 * k + 3)) (k + 2) = 0 :=
        diffSeq_eq_zero_of_gt hk0.2 (by omega)
      rw [isArithSeqOfOrder_iff_diffSeq_succ_eq_zero,
        isArithSeqOfOrder_iff_diffSeq_succ_eq_zero] at hk0
      have hfirst_even : diffSeq (diagSeq n (2 * (k + 1) + 2)) (k + 2) = 0 := by
        by_cases hkn : k + 1 ≤ n
        · exact (isArithSeqOfOrder_iff_diffSeq_succ_eq_zero (k + 1) _).mp (ih (k + 1) hkn).1
        · rw [diagSeq_eq_zero_of_gt (by rw [length_sortedDiags]; omega), diffSeq_zero_seq]
      have hfirst_odd : diffSeq (diagSeq n (2 * (k + 1) + 3)) (k + 2) = 0 := by
        by_cases hkn : k + 1 ≤ n
        · exact (isArithSeqOfOrder_iff_diffSeq_succ_eq_zero (k + 1) _).mp (ih (k + 1) hkn).2
        · rw [diagSeq_eq_zero_of_gt (by rw [length_sortedDiags]; omega), diffSeq_zero_seq]
      constructor
      · rw [diffSeq_diagSeq_recursion (by omega) (by omega) (by omega) (by omega)]
        have hidx : 2 * (k + 1) + 2 - 2 = 2 * k + 2 := by omega
        simp only [Nat.add_sub_cancel, hidx, hfirst_even, hgt_even, hk0.1, add_zero]
      · rw [diffSeq_diagSeq_recursion (by omega) (by omega) (by omega) (by omega)]
        have hidx : 2 * (k + 1) + 3 - 2 = 2 * k + 3 := by omega
        simp only [Nat.add_sub_cancel, hidx, hfirst_odd, hgt_odd, hk0.2, add_zero]

/-- For `0 ≤ k ≤ n`, the even-indexed diagonal sequence `S^n_{2k+2}` is an arithmetic sequence
of order `k`. -/
theorem isArithSeqOfOrder_diagSeq_even {n k : ℕ} (hkn : k ≤ n) :
    IsArithSeqOfOrder k (diagSeq n (2 * k + 2)) :=
  (isArithSeqOfOrder_diagSeq_pair n k hkn).1

/-- For `0 ≤ k ≤ n`, the odd-indexed diagonal sequence `S^n_{2k+3}` is an arithmetic sequence
of order `k`. -/
theorem isArithSeqOfOrder_diagSeq_odd {n k : ℕ} (hkn : k ≤ n) :
    IsArithSeqOfOrder k (diagSeq n (2 * k + 3)) :=
  (isArithSeqOfOrder_diagSeq_pair n k hkn).2

/-! ### Anti-Diagonal Leading Terms and Difference-Sequence Ratios -/

/-- Binomial formula for the leading terms `LT(S^n_i)` of the `2n + 3` nonzero diagonal sequences
of `M_n` (`1 ≤ i ≤ 2n + 3`). -/
theorem leadingTerm_diagSeq (n : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * n + 3) :
    leadingTerm (diagSeq n i) =
      if Odd i then (Nat.choose (n + 1) ((i - 1) / 2) : ℤ)
      else (Nat.choose n (i / 2 - 1) : ℤ) := by
  by_cases h1 : i = 1
  · subst h1
    simp [diagSeq_one_zero]
  · rcases Nat.even_or_odd (i - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hi_eq : i = 2 * k + 2 := by omega
      subst hi_eq
      have hnot_odd : ¬ Odd (2 * k + 2) := by rintro ⟨r, hr⟩; omega
      have hdiv : (2 * k + 2) / 2 - 1 = k := by omega
      simp only [hnot_odd, ↓reduceIte, hdiv]
      rw [leadingTerm_def, diagSeq_even_apply (by omega)]
      simp [mEntry_antidiag_even]
    · have hi_eq : i = 2 * k + 3 := by omega
      subst hi_eq
      have hodd : Odd (2 * k + 3) := ⟨k + 1, by omega⟩
      have hdiv : (2 * k + 3 - 1) / 2 = k + 1 := by omega
      simp only [hodd, ↓reduceIte, hdiv]
      rw [leadingTerm_def, diagSeq_odd_apply (by omega)]
      have heq : (n : ℤ) - k + (0 : ℕ) = (n : ℤ) + 1 - ↑(k + 1) := by push_cast; ring
      have hc : (k : ℤ) + 1 + (0 : ℕ) = ↑(k + 1) := by push_cast; ring
      rw [heq, hc]
      exact_mod_cast mEntry_antidiag_odd n (k + 1)

private lemma leadingTerm_diagSeq_all (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    leadingTerm (diagSeq n i) =
      if Odd i then (Nat.choose (n + 1) ((i - 1) / 2) : ℤ)
      else (Nat.choose n (i / 2 - 1) : ℤ) := by
  by_cases hi2 : i ≤ 2 * n + 3
  · exact leadingTerm_diagSeq n hi hi2
  · rw [diagSeq_eq_zero_of_gt (by rw [length_sortedDiags]; omega), leadingTerm_zero]
    split_ifs with ho
    · rcases ho with ⟨r, rfl⟩
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · have he : Even i := Nat.not_odd_iff_even.mp ho
      rcases he with ⟨r, rfl⟩
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Three-term recursion for the leading term `LT(d(S^n_i, j))` of the `j`-th forward difference
of the `i`-th diagonal sequence of `M_n`. -/
theorem leadingTerm_diffSeq_diagSeq_recursion {n i j : ℕ} (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * n + 3) (hj : 1 ≤ j) :
    leadingTerm (diffSeq (diagSeq n i) j) =
      leadingTerm (diffSeq (diagSeq (n - 1) i) j) +
      leadingTerm (diffSeq (diagSeq (n - 1) (i - 2)) j) +
      leadingTerm (diffSeq (diagSeq (n - 1) (i - 2)) (j - 1)) := by
  simp only [leadingTerm_def, diffSeq_diagSeq_recursion hn hi1 hi2 hj, Pi.add_apply]

private lemma leadingTerm_diagSeq_succ_eq_add (n : ℕ) {i : ℕ} (hi : 4 ≤ i) :
    leadingTerm (diagSeq (n + 1) i) =
      leadingTerm (diagSeq n i) + leadingTerm (diagSeq n (i - 2)) := by
  rw [leadingTerm_diagSeq_all (n + 1) (by omega), leadingTerm_diagSeq_all n (by omega),
    leadingTerm_diagSeq_all n (by omega)]
  rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hnot1 : ¬ Odd i := by rintro ⟨s, hs⟩; omega
    have hnot2 : ¬ Odd (i - 2) := by rintro ⟨s, hs⟩; omega
    simp only [hnot1, hnot2, ↓reduceIte]
    have hd1 : i / 2 - 1 = (r - 2) + 1 := by omega
    have hd2 : (i - 2) / 2 - 1 = r - 2 := by omega
    rw [hd1, hd2, Nat.choose_succ_succ', Nat.cast_add, add_comm]
  · have hodd1 : Odd i := ⟨r, hr⟩
    have hodd2 : Odd (i - 2) := ⟨r - 1, by omega⟩
    simp only [hodd1, hodd2, ↓reduceIte]
    have hd1 : (i - 1) / 2 = (r - 1) + 1 := by omega
    have hd2 : (i - 2 - 1) / 2 = r - 1 := by omega
    rw [hd1, hd2, Nat.choose_succ_succ' (n + 1) (r - 1), Nat.cast_add, add_comm]

private lemma leadingTerm_diffSeq_diagSeq_choose (n : ℕ) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    leadingTerm (diffSeq (diagSeq n i) j) =
      leadingTerm (diagSeq n i) * (Nat.choose ((i - 2) / 2) j : ℤ) := by
  induction n generalizing i j with
  | zero =>
    cases j with
    | zero => simp [leadingTerm_def]
    | succ j =>
      by_cases hi3 : i ≤ 3
      · have hdiv : (i - 2) / 2 = 0 := by omega
        have hord : IsArithSeqOfOrder 0 (diagSeq 0 i) := by
          rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
          · exact isArithSeqOfOrder_diagSeq_even (Nat.zero_le 0)
          · exact isArithSeqOfOrder_diagSeq_odd (Nat.zero_le 0)
        rw [hdiv, Nat.choose_zero_succ, Nat.cast_zero, mul_zero,
          diffSeq_eq_zero_of_gt hord (by omega), leadingTerm_zero]
      · rw [diagSeq_eq_zero_of_gt (by rw [length_sortedDiags]; omega),
          diffSeq_zero_seq, leadingTerm_zero, zero_mul]
  | succ n ih =>
    cases j with
    | zero => simp [leadingTerm_def]
    | succ j =>
      by_cases hi_gt : 2 * (n + 1) + 3 < i
      · rw [diagSeq_eq_zero_of_gt (by rw [length_sortedDiags]; exact hi_gt),
          diffSeq_zero_seq, leadingTerm_zero, zero_mul]
      · by_cases hi3 : i ≤ 3
        · have hdiv : (i - 2) / 2 = 0 := by omega
          have hord : IsArithSeqOfOrder 0 (diagSeq (n + 1) i) := by
            rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
            · exact isArithSeqOfOrder_diagSeq_even (Nat.zero_le _)
            · exact isArithSeqOfOrder_diagSeq_odd (Nat.zero_le _)
          rw [hdiv, Nat.choose_zero_succ, Nat.cast_zero, mul_zero,
            diffSeq_eq_zero_of_gt hord (by omega), leadingTerm_zero]
        · have hi4 : 4 ≤ i := by omega
          have hrec := leadingTerm_diffSeq_diagSeq_recursion
            (n := n + 1) (i := i) (j := j + 1) (by omega) (by omega) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hrec
          rw [hrec, ih hi (j + 1), ih (by omega) (j + 1), ih (by omega) j,
            leadingTerm_diagSeq_succ_eq_add n hi4]
          have hd : (i - 2) / 2 = ((i - 2 - 2) / 2) + 1 := by omega
          rw [hd, Nat.choose_succ_succ', Nat.cast_add]
          ring

/-- Explicit formula for the leading terms `LT(d(S^n_i, j))` of all forward difference sequences
of `S^n_i` (`i ≥ 2`) in terms of `LT(S^n_i)`. -/
theorem leadingTerm_diffSeq_diagSeq_eq (n : ℕ) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    leadingTerm (diffSeq (diagSeq n i) j) =
      if Even i then leadingTerm (diagSeq n i) * (Nat.choose (i / 2 - 1) j : ℤ)
      else leadingTerm (diagSeq n i) * (Nat.choose ((i - 1) / 2 - 1) j : ℤ) := by
  rw [leadingTerm_diffSeq_diagSeq_choose n hi j]
  split_ifs with he
  · rcases he with ⟨r, rfl⟩
    have hd : (r + r - 2) / 2 = (r + r) / 2 - 1 := by omega
    rw [hd]
  · have ho : Odd i := Nat.not_even_iff_odd.mp he
    rcases ho with ⟨r, rfl⟩
    have hd : (2 * r + 1 - 2) / 2 = (2 * r + 1 - 1) / 2 - 1 := by omega
    rw [hd]

/-- For every `n ≥ 0` and `i ≥ 2`, the leading terms `LT(d(S^n_i, j))` (`0 ≤ j ≤ ⌊i / 2⌋ - 1`)
are proportional to the binomial row `C(⌊i / 2⌋ - 1, j)` (even `i`) or `C((i - 1)/2 - 1, j)`
(odd `i`). -/
theorem leadingTerm_diffSeq_diagSeq_binomial_ratio (n : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    ∃ k_ni : ℤ, ∀ j ≤ i / 2 - 1,
      leadingTerm (diffSeq (diagSeq n i) j) =
        if Even i then k_ni * (Nat.choose (i / 2 - 1) j : ℤ)
        else k_ni * (Nat.choose ((i - 1) / 2 - 1) j : ℤ) :=
  ⟨leadingTerm (diagSeq n i), fun j _ ↦ leadingTerm_diffSeq_diagSeq_eq n hi j⟩

/-! ### Closed Form for `N(n, i, j)` and Concrete Evaluation at `(7, 5, 7)` -/

private lemma vandermonde_sum_choose (r t : ℕ) :
    ∑ p ∈ Finset.range (t + 1), t.choose p * r.choose p = (r + t).choose r := by
  rw [Nat.choose_symm_add, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hp), mul_comm]

private lemma diagSeq_eq_leadingTerm_mul_choose (n : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (t : ℕ) :
    diagSeq n ℓ t =
      leadingTerm (diagSeq n ℓ) * (Nat.choose ((ℓ - 2) / 2 + t) ((ℓ - 2) / 2) : ℤ) := by
  have hgn := shift_eq_sum_fwdDiff_iter (h := (1 : ℕ)) (diagSeq n ℓ) t 0
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one, zero_add] at hgn
  rw [hgn]
  have hterm : ∀ p ∈ Finset.range (t + 1),
      (t.choose p : ℤ) * ((fwdDiff (1 : ℕ))^[p] (diagSeq n ℓ) 0) =
        leadingTerm (diagSeq n ℓ) * ((t.choose p * ((ℓ - 2) / 2).choose p : ℕ) : ℤ) := by
    intro p _
    change (t.choose p : ℤ) * leadingTerm (diffSeq (diagSeq n ℓ) p) = _
    rw [leadingTerm_diffSeq_diagSeq_choose n hℓ p]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, vandermonde_sum_choose]

/-- Extended integer binomial coefficient `C(α, β)` with the boundary convention `C(-1, -1) = 1`
and `0` elsewhere outside `α, β ≥ 0`. -/
def paperChoose (α β : ℤ) : ℕ :=
  if 0 ≤ α ∧ 0 ≤ β then α.toNat.choose β.toNat
  else if α = -1 ∧ β = -1 then 1
  else 0

lemma paperChoose_def (α β : ℤ) :
    paperChoose α β =
      if 0 ≤ α ∧ 0 ≤ β then α.toNat.choose β.toNat
      else if α = -1 ∧ β = -1 then 1
      else 0 := by rfl

@[simp, grind =]
lemma paperChoose_neg_one_right (α : ℤ) :
    paperChoose α (-1) = if α = -1 then 1 else 0 := by
  rw [paperChoose_def]
  split_ifs <;> omega

@[simp, grind =]
lemma paperChoose_natCast (a b : ℕ) :
    paperChoose a b = a.choose b := by
  simp [paperChoose_def]

private lemma paperChoose_eq_zero_of_neg_right {a b : ℤ} (ha : 0 ≤ a) (hb : b < 0) :
    paperChoose a b = 0 := by
  rw [paperChoose_def]
  split_ifs <;> omega

private lemma paperChoose_eq_zero_of_lt {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    paperChoose a b = 0 := by
  rw [paperChoose_def]
  split_ifs with h1
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · omega
  · rfl

private lemma paperChoose_neg_one_left_of_nonneg {b : ℤ} (hb : 0 ≤ b) :
    paperChoose (-1) b = 0 := by
  rw [paperChoose_def]
  split_ifs <;> omega

private lemma int_gcd_two_of_even {x : ℤ} (hx : Even x) : (Int.gcd 2 x : ℤ) = 2 := by
  rcases hx with ⟨r, rfl⟩
  have h : r + r = 2 * r := (two_mul r).symm
  rw [h, Int.gcd, Int.natAbs_mul]
  change (Nat.gcd (2 * 1) (2 * r.natAbs) : ℤ) = 2
  rw [Nat.gcd_mul_left, Nat.gcd_one_left]
  norm_num

private lemma int_gcd_two_of_odd {x : ℤ} (hx : Odd x) : (Int.gcd 2 x : ℤ) = 1 := by
  rcases hx with ⟨r, rfl⟩
  have hcop : IsCoprime (2 : ℤ) (2 * r + 1) := ⟨-r, 1, by ring⟩
  exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp hcop

private theorem pathCount_three_closed_form_aux {n i j : ℤ} (hn : 0 ≤ n) (hj : 0 ≤ j) :
    let k : ℤ := n - 1 + (Int.gcd 2 (i + j + n + 1) : ℤ)
    let ℓ : ℤ := k + j - i + (Int.gcd 2 (i + j + n) : ℤ)
    pathCount (![n, i, j] : Fin 3 → ℤ) =
      paperChoose k ((k + j - i) / 2) *
        paperChoose ((ℓ - 2) / 2 + (i + j - k) / 2) ((ℓ - 2) / 2) := by
  dsimp only
  rw [← mEntry_def]
  let m := n.toNat
  have hm : (m : ℤ) = n := Int.toNat_of_nonneg hn
  rw [← hm]
  rcases Int.even_or_odd (i + j + m) with hev | hodd
  · have hodd1 : Odd (i + j + (m : ℤ) + 1) := by
      rcases hev with ⟨r, hr⟩; exact ⟨r, by omega⟩
    rw [int_gcd_two_of_odd hodd1, int_gcd_two_of_even hev]
    have hk_eq : (m : ℤ) - 1 + 1 = (m : ℤ) := by ring
    rw [hk_eq]
    rcases hev with ⟨u, hu⟩
    let s : ℤ := u - i
    let t : ℤ := u - m
    have hs_def : s = u - i := rfl
    have ht_def : t = u - m := rfl
    have hdiv1 : ((m : ℤ) + j - i) / 2 = s := by omega
    have hdiv2 : ((m : ℤ) + j - i + 2 - 2) / 2 = s := by omega
    have hdiv3 : (i + j - (m : ℤ)) / 2 = t := by omega
    rw [hdiv1, hdiv2, hdiv3]
    by_cases hs0 : s < 0
    · rw [mEntry_eq_zero_of_diag_out m (by omega),
        paperChoose_eq_zero_of_neg_right (Int.natCast_nonneg m) hs0, zero_mul]
    · by_cases hsm : (m : ℤ) < s
      · rw [mEntry_eq_zero_of_diag_out m (by omega),
          paperChoose_eq_zero_of_lt (Int.natCast_nonneg m) hsm, zero_mul]
      · by_cases ht0 : t < 0
        · rw [mEntry_eq_zero_of_sum_lt m (by omega)]
          have hst : s + t = j := by omega
          rw [hst, paperChoose_eq_zero_of_lt (a := j) (b := s) hj (by omega), mul_zero]
        · let κ := s.toNat
          let τ := t.toNat
          have hκ : (κ : ℤ) = s := Int.toNat_of_nonneg (by omega)
          have hτ : (τ : ℤ) = t := Int.toNat_of_nonneg (by omega)
          have hi_eq : i = (m : ℤ) - κ + τ := by omega
          have hj_eq : j = (κ : ℤ) + τ := by omega
          rw [hi_eq, hj_eq, ← hκ, ← hτ]
          have hdiag := diagSeq_even_apply (n := m) (k := κ) (by omega) τ
          have hval := diagSeq_eq_leadingTerm_mul_choose m (ℓ := 2 * κ + 2) (by omega) τ
          have hlt := leadingTerm_diagSeq_all m (i := 2 * κ + 2) (by omega)
          have hnot_odd : ¬ Odd (2 * κ + 2) := by rintro ⟨q, hq⟩; omega
          have hd1 : (2 * κ + 2) / 2 - 1 = κ := by omega
          have hd2 : (2 * κ + 2 - 2) / 2 = κ := by omega
          simp only [hnot_odd, ↓reduceIte, hd1] at hlt
          rw [hdiag, hlt, hd2] at hval
          have hp1 : paperChoose (m : ℤ) (κ : ℤ) = m.choose κ := paperChoose_natCast m κ
          have hp2 : paperChoose ((κ : ℤ) + τ) (κ : ℤ) = (κ + τ).choose κ := by
            exact_mod_cast paperChoose_natCast (κ + τ) κ
          rw [hp1, hp2]
          exact_mod_cast hval
  · have hev1 : Even (i + j + (m : ℤ) + 1) := by
      rcases hodd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
    rw [int_gcd_two_of_even hev1, int_gcd_two_of_odd hodd]
    have hk_eq : (m : ℤ) - 1 + 2 = (m : ℤ) + 1 := by ring
    rw [hk_eq]
    rcases hodd with ⟨u, hu⟩
    let s : ℤ := u + 1 - i
    let t : ℤ := u - m
    have hs_def : s = u + 1 - i := rfl
    have ht_def : t = u - m := rfl
    have hdiv1 : ((m : ℤ) + 1 + j - i) / 2 = s := by omega
    have hdiv2 : ((m : ℤ) + 1 + j - i + 1 - 2) / 2 = s - 1 := by omega
    have hdiv3 : (i + j - ((m : ℤ) + 1)) / 2 = t := by omega
    rw [hdiv1, hdiv2, hdiv3]
    by_cases hs0 : s < 0
    · rw [mEntry_eq_zero_of_diag_out m (by omega),
        paperChoose_eq_zero_of_neg_right (by omega) hs0, zero_mul]
    · by_cases hsm : (m : ℤ) + 1 < s
      · rw [mEntry_eq_zero_of_diag_out m (by omega),
          paperChoose_eq_zero_of_lt (by omega) hsm, zero_mul]
      · by_cases hs_zero : s = 0
        · have hj_eq : t = j := by omega
          have hi_eq : i = (m : ℤ) + 1 + j := by omega
          rw [hs_zero, hj_eq, hi_eq]
          have hp1 : paperChoose ((m : ℤ) + 1) 0 = 1 := by
            have h1 := paperChoose_natCast (m + 1) 0
            simpa using h1
          have hsub : (0 : ℤ) - 1 = -1 := by norm_num
          rw [hp1, one_mul, hsub, paperChoose_neg_one_right]
          by_cases hj0 : j = 0
          · rw [hj0]
            have hv := mEntry_antidiag_odd m 0
            simpa using hv
          · have hj_pos : 1 ≤ j.toNat := by omega
            have hj_nat : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
            rw [← hj_nat, mEntry_bottom_diag_pos m hj_pos]
            split_ifs <;> omega
        · have hs1 : 1 ≤ s := by omega
          by_cases ht0 : t < 0
          · rw [mEntry_eq_zero_of_sum_lt m (by omega)]
            have hst : s - 1 + t = j - 1 := by omega
            rw [hst]
            by_cases hj0 : j = 0
            · rw [hj0, show (0 : ℤ) - 1 = -1 by norm_num,
                paperChoose_neg_one_left_of_nonneg (by omega), mul_zero]
            · rw [paperChoose_eq_zero_of_lt (a := j - 1) (b := s - 1) (by omega) (by omega),
                mul_zero]
          · let κ := (s - 1).toNat
            let τ := t.toNat
            have hκ : (κ : ℤ) = s - 1 := Int.toNat_of_nonneg (by omega)
            have hs_eq : s = (κ : ℤ) + 1 := by omega
            have hτ : (τ : ℤ) = t := Int.toNat_of_nonneg (by omega)
            have hi_eq : i = (m : ℤ) - κ + τ := by omega
            have hj_eq : j = (κ : ℤ) + 1 + τ := by omega
            rw [hi_eq, hj_eq, ← hκ, hs_eq, ← hτ]
            have hdiag := diagSeq_odd_apply (n := m) (k := κ) (by omega) τ
            have hval := diagSeq_eq_leadingTerm_mul_choose m (ℓ := 2 * κ + 3) (by omega) τ
            have hlt := leadingTerm_diagSeq_all m (i := 2 * κ + 3) (by omega)
            have hodd_idx : Odd (2 * κ + 3) := ⟨κ + 1, by omega⟩
            have hd1 : (2 * κ + 3 - 1) / 2 = κ + 1 := by omega
            have hd2 : (2 * κ + 3 - 2) / 2 = κ := by omega
            simp only [hodd_idx, ↓reduceIte, hd1] at hlt
            rw [hdiag, hlt, hd2] at hval
            have hp1 : paperChoose ((m : ℤ) + 1) ((κ : ℤ) + 1) = (m + 1).choose (κ + 1) := by
              exact_mod_cast paperChoose_natCast (m + 1) (κ + 1)
            have hp2 : paperChoose ((κ : ℤ) + τ) (κ : ℤ) = (κ + τ).choose κ := by
              exact_mod_cast paperChoose_natCast (κ + τ) κ
            rw [hp1, hp2]
            exact_mod_cast hval

/-- Closed-form formula for the number `N(n, i, j)` of glass-plate reflection paths within `3`
plates starting at the first plate with reflection multiplicities `(n, i, j)` (`n, i, j ≥ 0`). -/
theorem pathCount_three_closed_form {n i j : ℤ} (hn : 0 ≤ n) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    let k : ℤ := n - 1 + (Int.gcd 2 (i + j + n + 1) : ℤ)
    let ℓ : ℤ := k + j - i + (Int.gcd 2 (i + j + n) : ℤ)
    pathCount (![n, i, j] : Fin 3 → ℤ) =
      paperChoose k ((k + j - i) / 2) *
        paperChoose ((ℓ - 2) / 2 + (i + j - k) / 2) ((ℓ - 2) / 2) := by
  by_cases hi0 : i < 0
  · omega
  · exact pathCount_three_closed_form_aux hn hj

/-- Closed-form formula stated directly for `mEntry n i j` (`n, i, j ≥ 0`). -/
theorem mEntry_closed_form {n i j : ℤ} (hn : 0 ≤ n) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    let k : ℤ := n - 1 + (Int.gcd 2 (i + j + n + 1) : ℤ)
    let ℓ : ℤ := k + j - i + (Int.gcd 2 (i + j + n) : ℤ)
    mEntry n i j =
      paperChoose k ((k + j - i) / 2) *
        paperChoose ((ℓ - 2) / 2 + (i + j - k) / 2) ((ℓ - 2) / 2) := by
  rw [mEntry_def]
  exact pathCount_three_closed_form hn hi hj

/-- Within `3` glass plates, there are `840` paths starting at the first plate with reflection
multiplicity vector `(7, 5, 7)`. -/
theorem example_4_10_pathCount_757 : pathCount (![7, 5, 7] : Fin 3 → ℤ) = 840 := by
  rw [pathCount_three_closed_form (by omega) (by omega) (by omega)]
  decide

end Papers.arxiv_2106_06864
