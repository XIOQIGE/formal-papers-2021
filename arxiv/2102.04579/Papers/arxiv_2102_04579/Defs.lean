module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Chabaud, Damian Markham, Adel Sohbi,
   "Quantum machine learning with adaptive linear optics", arXiv:2102.04579,
   https://arxiv.org/abs/2102.04579, DOI: https://doi.org/10.22331/q-2021-07-05-496. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.Data.Matrix.Permanent.Split
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Index Fock Notation and Permanent Identities

This module defines the combinatorial foundations for the formalization of
*Quantum machine learning with adaptive linear optics* (`arXiv:2102.04579`):
multi-index photon-occupation spaces `Φ_{m, n}` (`modeSpace`), multi-index factorials and
powers, binary selection vectors, repeated-row/column submatrices `M_{s, t}`, and the
combinatorial permanent identities used throughout Section 3, Section 4, Appendix B, and
Appendix C.

## Main definitions

- `modeSpace`: the finite set `Φ_{m, n}` of `m`-tuples of natural numbers summing to `n`.
- `FockIndex`: subtype of `modeSpace m n` indexing the `n`-photon `m`-mode Fock basis.
- `multiFact`, `multiPow`: multi-index factorial `s! = ∏ s_i!` and power `∏ s_i^{s_i}`.
- `binaryVec`, `compBinary`: binary vectors in `{0, 1}^n` of weight `r` and complements `1^n - i`.
- `repeatIdx`, `repeatSubmatrix`, `repeatSquare`: canonical repetition maps and submatrices
  `M_{s, t}` formed by repeating row `i` `s_i` times and column `j` `t_j` times.

## Main results

- `card_modeSpace`: `|Φ_{m, n}| = (m + n - 1).choose n` (`main.tex:299`).
- `sum_card_modeSpace`: `∑_{r=0}^n |Φ_{k, r}| = (n + k).choose n` (`main.tex:417-418`).
- `card_modeSpace_eq_div_factorial`, `card_modeSpace_le_two_pow` (`main.tex:1074-1085`).
- `permanent_repeatSquare_mul`: Percus permanent composition formula (`main.tex:1143`).
- `permanent_laplace_cols`, `permanent_laplace_rows`: generalized Laplace column and row
  expansions for the permanent (`main.tex:1151`), derived from `CslibFrontier`'s
  `Matrix.permOn_split`.
-/

public section

namespace Papers.arxiv_2102_04579

open scoped BigOperators Matrix

/-! ### Multi-index occupation spaces `Φ_{m, n}` -/

/-- The finite set `Φ_{m, n}` of `m`-mode occupation tuples `s : Fin m → ℕ` with `∑ i, s i = n`
(`main.tex:296`). -/
def modeSpace (m n : ℕ) : Finset (Fin m → ℕ) :=
  Finset.piAntidiag Finset.univ n

/-- Membership characterization for `modeSpace m n`. -/
@[simp]
theorem mem_modeSpace {m n : ℕ} {s : Fin m → ℕ} :
    s ∈ modeSpace m n ↔ ∑ i, s i = n := by
  simp [modeSpace, Finset.mem_piAntidiag]

/-- The subtype of `m`-mode occupation tuples with total photon number `n`. -/
abbrev FockIndex (m n : ℕ) : Type :=
  { s : Fin m → ℕ // s ∈ modeSpace m n }

/-- Total photon count of a `FockIndex m n`. -/
@[simp]
theorem FockIndex.sum_eq {m n : ℕ} (s : FockIndex m n) :
    ∑ i, s.1 i = n :=
  mem_modeSpace.mp s.2

/-- Cardinality of `Φ_{m, n}`: `|Φ_{m, n}| = (m + n - 1).choose n` (`main.tex:299`). -/
theorem card_modeSpace (m n : ℕ) :
    (modeSpace m n).card = (m + n - 1).choose n := by
  have hmap := Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin m)) n
  rw [modeSpace, ← hmap, Finset.card_map]
  have hsym : (Finset.univ : Finset (Fin m)).sym n = (Finset.univ : Finset (Sym (Fin m) n)) := by
    ext x
    simp
  rw [hsym, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Cardinality of `FockIndex m n`. -/
theorem card_fockIndex (m n : ℕ) :
    Fintype.card (FockIndex m n) = (m + n - 1).choose n := by
  rw [Fintype.card_coe, card_modeSpace]

/-- Total number of adaptive measurement outcomes across `0 ≤ r ≤ n` photons in `k` modes:
`∑_{r=0}^n |Φ_{k, r}| = (n + k).choose n` (`main.tex:417-418`). -/
theorem sum_card_modeSpace (k n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (modeSpace k r).card = (n + k).choose n := by
  calc
    ∑ r ∈ Finset.range (n + 1), (modeSpace k r).card
        = ∑ r ∈ Finset.range (n + 1), k.multichoose r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [card_modeSpace, Nat.multichoose_eq]
    _ = (n + k).choose k := Nat.sum_range_multichoose n k
    _ = (n + k).choose n := by rw [Nat.choose_symm_add]

/-- Factorial ratio form of `|Φ_{k, r}|` (`main.tex:1074-1075`):
`|Φ_{k, r}| = (k / (k + r)) * ((k + r)! / (k! * r!))` whenever `0 < k + r`. -/
theorem card_modeSpace_eq_div_factorial {k r : ℕ} (hkr : 0 < k + r) :
    ((modeSpace k r).card : ℝ) =
      (k : ℝ) / (k + r : ℝ) *
        (((k + r).factorial : ℝ) / ((k.factorial : ℝ) * (r.factorial : ℝ))) := by
  rw [card_modeSpace]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hr : 0 < r := by omega
    have hch : (r - 1).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hch]
  · have hmul : (k + r) * (k + r - 1).choose r = k * (k + r).choose r := by
      have hsub : k + r - 1 - r = k - 1 := by omega
      have hfac1 : (k + r - 1).choose r * r.factorial * (k - 1).factorial =
          (k + r - 1).factorial := by
        simpa [hsub] using
          Nat.choose_mul_factorial_mul_factorial (n := k + r - 1) (k := r) (by omega)
      have hfac2 : (k + r).choose r * r.factorial * k.factorial = (k + r).factorial := by
        simpa [Nat.add_sub_cancel] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r k)
      have hkfac : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred hk.ne'
      have hkrfac : (k + r) * (k + r - 1).factorial = (k + r).factorial :=
        Nat.mul_factorial_pred hkr.ne'
      have hpos : 0 < r.factorial * (k - 1).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have heq : (k + r) * (k + r - 1).choose r * (r.factorial * (k - 1).factorial) =
          k * (k + r).choose r * (r.factorial * (k - 1).factorial) := by
        calc
          (k + r) * (k + r - 1).choose r * (r.factorial * (k - 1).factorial)
              = (k + r) * ((k + r - 1).choose r * r.factorial * (k - 1).factorial) := by ring
          _ = (k + r) * (k + r - 1).factorial := by rw [hfac1]
          _ = (k + r).factorial := hkrfac
          _ = (k + r).choose r * r.factorial * k.factorial := hfac2.symm
          _ = (k + r).choose r * r.factorial * (k * (k - 1).factorial) := by rw [hkfac]
          _ = k * (k + r).choose r * (r.factorial * (k - 1).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    have hch_real : ((k + r).choose r : ℝ) =
        ((k + r).factorial : ℝ) / ((k.factorial : ℝ) * (r.factorial : ℝ)) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r k)
      have hsub : k + r - r = k := Nat.add_sub_cancel k r
      rw [hsub] at hfac
      have hne : (k.factorial : ℝ) * (r.factorial : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hne]
      exact_mod_cast (by linarith : (k + r).choose r * (k.factorial * r.factorial) =
        (k + r).factorial)
    have hkr_ne : (k : ℝ) + (r : ℝ) ≠ 0 := by positivity
    rw [← hch_real]
    have hmul_real : ((k : ℝ) + (r : ℝ)) * (((k + r - 1).choose r : ℕ) : ℝ) =
        (k : ℝ) * (((k + r).choose r : ℕ) : ℝ) := by
      exact_mod_cast hmul
    field_simp [hkr_ne]
    linarith

/-- Upper bound `|Φ_{k, r}| ≤ 2^{k + r - 1}` (`main.tex:1083-1084`). -/
theorem card_modeSpace_le_two_pow (k r : ℕ) :
    (modeSpace k r).card ≤ 2 ^ (k + r - 1) := by
  rw [card_modeSpace]
  by_cases hr : r ≤ k + r - 1
  · calc
      (k + r - 1).choose r ≤ ∑ j ∈ Finset.range (k + r - 1 + 1), (k + r - 1).choose j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
      _ = 2 ^ (k + r - 1) := Nat.sum_range_choose (k + r - 1)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)]
    exact Nat.zero_le _

/-! ### Multi-index factorials, powers, and tuple operations -/

/-- Multi-index factorial `s! = ∏ i, (s i)!` (`main.tex`, Table 1). -/
def multiFact {m : ℕ} (s : Fin m → ℕ) : ℕ :=
  ∏ i, (s i).factorial

/-- Multi-index self-power `s^s = ∏ i, (s i)^(s i)` (`main.tex:1038`). -/
def multiPow {m : ℕ} (s : Fin m → ℕ) : ℕ :=
  ∏ i, (s i) ^ (s i)

/-- Product expansion of `multiFact`. -/
theorem multiFact_eq {m : ℕ} (s : Fin m → ℕ) : multiFact s = ∏ i, (s i).factorial := by rfl

/-- Product expansion of `multiPow`. -/
theorem multiPow_eq {m : ℕ} (s : Fin m → ℕ) : multiPow s = ∏ i, (s i) ^ (s i) := by rfl

/-- Every multi-index factorial is strictly positive. -/
theorem multiFact_pos {m : ℕ} (s : Fin m → ℕ) : 0 < multiFact s := by
  rw [Nat.pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Nat.factorial_pos (s i)).ne'

/-- Every multi-index self-power is strictly positive (with `0^0 = 1`). -/
theorem multiPow_pos {m : ℕ} (s : Fin m → ℕ) : 0 < multiPow s := by
  rw [Nat.pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos (s i) with h | h
  · simp [h]
  · exact (Nat.pow_pos h).ne'

/-- Elementary factorial bound `n! ≤ n^n` for all `n : ℕ` (`main.tex:1067`). -/
theorem factorial_le_self_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.factorial_le_pow n

/-- Multi-index factorial bound `s! ≤ ∏ i, (s i)^(s i)` (`main.tex:1063, 1067`). -/
theorem multiFact_le_multiPow {m : ℕ} (s : Fin m → ℕ) : multiFact s ≤ multiPow s :=
  Finset.prod_le_prod fun i _ ↦ factorial_le_self_pow (s i)

/-- The multi-index factorial of the zero tuple is `1`. -/
@[simp]
theorem multiFact_zero (m : ℕ) : multiFact (0 : Fin m → ℕ) = 1 := by
  simp [multiFact]

/-- The multi-index self-power of the zero tuple is `1`. -/
@[simp]
theorem multiPow_zero (m : ℕ) : multiPow (0 : Fin m → ℕ) = 1 := by
  simp [multiPow]

/-- The multi-index factorial of the all-ones tuple `1^m` is `1`. -/
@[simp]
theorem multiFact_one (m : ℕ) : multiFact (fun _ : Fin m ↦ 1) = 1 := by
  simp [multiFact]

/-- The standard `n`-photon input state `t = (1^n, 0^{m-n})` in `m` modes (`main.tex:373`). -/
def standardInput (m n : ℕ) : Fin m → ℕ :=
  fun i ↦ if i.1 < n then 1 else 0

/-- Entrywise formula for `standardInput m n`. -/
@[simp]
theorem standardInput_apply (m n : ℕ) (i : Fin m) :
    standardInput m n i = if i.1 < n then 1 else 0 := by
  simp [standardInput]

/-- Sum of entries of `standardInput m n` equals `n` when `n ≤ m`. -/
theorem sum_standardInput {m n : ℕ} (hn : n ≤ m) :
    ∑ i, standardInput m n i = n := by
  unfold standardInput
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  trans (Finset.range n).card
  · refine Finset.card_bij (fun (i : Fin m) _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hkn hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkn⟩, rfl⟩
  · exact Finset.card_range n

/-- `standardInput m n` belongs to `modeSpace m n` whenever `n ≤ m`. -/
theorem standardInput_mem_modeSpace {m n : ℕ} (hn : n ≤ m) :
    standardInput m n ∈ modeSpace m n :=
  mem_modeSpace.mpr (sum_standardInput hn)

/-- The `FockIndex` corresponding to the standard single-photon input `(1^n, 0^{m-n})`. -/
def standardInputIndex {m n : ℕ} (hn : n ≤ m) : FockIndex m n :=
  ⟨standardInput m n, standardInput_mem_modeSpace hn⟩

/-- Underlying occupation tuple of `standardInputIndex hn`. -/
@[simp]
theorem standardInputIndex_val {m n : ℕ} (hn : n ≤ m) :
    (standardInputIndex hn).1 = standardInput m n := by
  simp [standardInputIndex]

/-- The factorial of the standard input `(1^n, 0^{m-n})` is `1`. -/
@[simp]
theorem multiFact_standardInput (m n : ℕ) : multiFact (standardInput m n) = 1 := by
  unfold multiFact standardInput
  exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> simp

/-- Concatenation `(p, s) : Fin m → ℕ` of `p : Fin k → ℕ` and `s : Fin (m - k) → ℕ` for `k ≤ m`. -/
def concatIndex {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) (s : Fin (m - k) → ℕ) : Fin m → ℕ :=
  fun i ↦ Fin.append p s (Fin.cast (Nat.add_sub_of_le hk).symm i)

/-- Value of `concatIndex` on the first `k` coordinates. -/
@[simp]
theorem concatIndex_castLE {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) (s : Fin (m - k) → ℕ)
    (i : Fin k) :
    concatIndex hk p s (Fin.castLE hk i) = p i := by
  unfold concatIndex
  have h : Fin.cast (Nat.add_sub_of_le hk).symm (Fin.castLE hk i) = Fin.castAdd (m - k) i := by
    ext; rfl
  rw [h, Fin.append_left]

/-- Value of `concatIndex` on the last `m - k` coordinates. -/
@[simp]
theorem concatIndex_natAdd {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) (s : Fin (m - k) → ℕ)
    (j : Fin (m - k)) :
    concatIndex hk p s (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k j)) = s j := by
  unfold concatIndex
  have h : Fin.cast (Nat.add_sub_of_le hk).symm
      (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k j)) = Fin.natAdd k j := by
    ext; rfl
  rw [h, Fin.append_right]

/-- Sum of entries of `concatIndex hk p s`. -/
theorem sum_concatIndex {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) (s : Fin (m - k) → ℕ) :
    ∑ i, concatIndex hk p s i = (∑ i, p i) + ∑ j, s j := by
  unfold concatIndex
  have hcast : ∑ i : Fin m, Fin.append p s (Fin.cast (Nat.add_sub_of_le hk).symm i) =
      ∑ i : Fin m, Fin.append p s (finCongr (Nat.add_sub_of_le hk).symm i) := rfl
  rw [hcast, Equiv.sum_comp (finCongr (Nat.add_sub_of_le hk).symm) (Fin.append p s),
    Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Multi-index factorial of `concatIndex hk p s`. -/
theorem multiFact_concatIndex {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) (s : Fin (m - k) → ℕ) :
    multiFact (concatIndex hk p s) = multiFact p * multiFact s := by
  unfold multiFact concatIndex
  have hcast : ∏ i : Fin m, (Fin.append p s (Fin.cast (Nat.add_sub_of_le hk).symm i)).factorial =
      ∏ i : Fin m, (Fin.append p s (finCongr (Nat.add_sub_of_le hk).symm i)).factorial := rfl
  rw [hcast, Equiv.prod_comp (finCongr (Nat.add_sub_of_le hk).symm)
      (fun x ↦ (Fin.append p s x).factorial), Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Multi-index self-power of `concatIndex hk p s`. -/
theorem multiPow_concatIndex {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) (s : Fin (m - k) → ℕ) :
    multiPow (concatIndex hk p s) = multiPow p * multiPow s := by
  unfold multiPow concatIndex
  have hcast :
      ∏ i : Fin m, (Fin.append p s (Fin.cast (Nat.add_sub_of_le hk).symm i)) ^
        (Fin.append p s (Fin.cast (Nat.add_sub_of_le hk).symm i)) =
      ∏ i : Fin m, (Fin.append p s (finCongr (Nat.add_sub_of_le hk).symm i)) ^
        (Fin.append p s (finCongr (Nat.add_sub_of_le hk).symm i)) := rfl
  rw [hcast, Equiv.prod_comp (finCongr (Nat.add_sub_of_le hk).symm)
      (fun x ↦ (Fin.append p s x) ^ (Fin.append p s x)), Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Reconstructing any tuple `u : Fin m → ℕ` from its first `k` and last `m - k` entries. -/
theorem concatIndex_split {k m : ℕ} (hk : k ≤ m) (u : Fin m → ℕ) :
    concatIndex hk (fun i : Fin k ↦ u (Fin.castLE hk i))
      (fun j : Fin (m - k) ↦ u (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k j))) = u := by
  ext i
  by_cases hi : i.1 < k
  · have h : i = Fin.castLE hk ⟨i.1, hi⟩ := by ext; rfl
    rw [h, concatIndex_castLE]
  · have h : i = Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k ⟨i.1 - k, by omega⟩) := by
      ext; simp; omega
    rw [h, concatIndex_natAdd]

/-- Concatenating `p ∈ Φ_{k, r}` and `s ∈ Φ_{m-k, n-r}` lies in `Φ_{m, n}` when `r ≤ n`. -/
theorem concatIndex_mem_modeSpace {k m n r : ℕ} (hk : k ≤ m) (hr : r ≤ n)
    {p : Fin k → ℕ} {s : Fin (m - k) → ℕ}
    (hp : p ∈ modeSpace k r) (hs : s ∈ modeSpace (m - k) (n - r)) :
    concatIndex hk p s ∈ modeSpace m n := by
  rw [mem_modeSpace, sum_concatIndex, mem_modeSpace.mp hp, mem_modeSpace.mp hs,
    Nat.add_sub_of_le hr]

/-- Pad a tuple `p : Fin k → ℕ` on the right with `m - k` zeros: `(p, 0^{m-k})`. -/
def padRight {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) : Fin m → ℕ :=
  concatIndex hk p 0

/-- Pad a tuple `s : Fin (m - k) → ℕ` on the left with `k` zeros: `(0^k, s)`. -/
def padLeft {k m : ℕ} (hk : k ≤ m) (s : Fin (m - k) → ℕ) : Fin m → ℕ :=
  concatIndex hk 0 s

/-- Value of `padRight` on the first `k` coordinates. -/
@[simp]
theorem padRight_castLE {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) (i : Fin k) :
    padRight hk p (Fin.castLE hk i) = p i := by
  exact concatIndex_castLE hk p 0 i

/-- Value of `padRight` on the last `m - k` coordinates. -/
@[simp]
theorem padRight_natAdd {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) (j : Fin (m - k)) :
    padRight hk p (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k j)) = 0 := by
  exact concatIndex_natAdd hk p 0 j

/-- Value of `padLeft` on the first `k` coordinates. -/
@[simp]
theorem padLeft_castLE {k m : ℕ} (hk : k ≤ m) (s : Fin (m - k) → ℕ) (i : Fin k) :
    padLeft hk s (Fin.castLE hk i) = 0 := by
  exact concatIndex_castLE hk 0 s i

/-- Value of `padLeft` on the last `m - k` coordinates. -/
@[simp]
theorem padLeft_natAdd {k m : ℕ} (hk : k ≤ m) (s : Fin (m - k) → ℕ) (j : Fin (m - k)) :
    padLeft hk s (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k j)) = s j := by
  exact concatIndex_natAdd hk 0 s j

/-- Sum of `padRight hk p` equals `∑ i, p i`. -/
@[simp]
theorem sum_padRight {k m : ℕ} (hk : k ≤ m) (p : Fin k → ℕ) :
    ∑ i, padRight hk p i = ∑ i, p i := by
  simp [padRight, sum_concatIndex]

/-- Sum of `padLeft hk s` equals `∑ j, s j`. -/
@[simp]
theorem sum_padLeft {k m : ℕ} (hk : k ≤ m) (s : Fin (m - k) → ℕ) :
    ∑ i, padLeft hk s i = ∑ j, s j := by
  simp [padLeft, sum_concatIndex]

/-- `standardInput m n` equals `padRight hn (fun _ ↦ 1)`. -/
theorem standardInput_eq_padRight {m n : ℕ} (hn : n ≤ m) :
    standardInput m n = padRight hn (fun _ ↦ 1) := by
  ext i
  unfold standardInput padRight concatIndex
  by_cases hi : i.1 < n
  · have hcast : Fin.cast (Nat.add_sub_of_le hn).symm i = Fin.castAdd (m - n) ⟨i.1, hi⟩ := by
      ext; rfl
    rw [hcast, Fin.append_left]
    simp [hi]
  · have hge : n ≤ i.1 := Nat.le_of_not_lt hi
    have hlt : i.1 - n < m - n := by omega
    have hcast : Fin.cast (Nat.add_sub_of_le hn).symm i = Fin.natAdd n ⟨i.1 - n, hlt⟩ := by
      ext; dsimp; omega
    rw [hcast, Fin.append_right]
    simp [hi]

/-! ### Binary vectors `{0, 1}^n` of fixed Hamming weight -/

/-- The finite set of binary vectors `v ∈ {0, 1}^n` with Hamming weight `∑ i, v i = r`
(`main.tex:865, 1151`). -/
def binaryVec (n r : ℕ) : Finset (Fin n → ℕ) :=
  (modeSpace n r).filter fun v ↦ ∀ x, v x ≤ 1

/-- Membership in `binaryVec n r`. -/
theorem mem_binaryVec {n r : ℕ} {v : Fin n → ℕ} :
    v ∈ binaryVec n r ↔ ∑ x, v x = r ∧ ∀ x, v x ≤ 1 := by
  simp [binaryVec, mem_modeSpace]

/-- Sum of entries of a vector in `binaryVec n r`. -/
theorem sum_of_mem_binaryVec {n r : ℕ} {v : Fin n → ℕ} (hv : v ∈ binaryVec n r) :
    ∑ x, v x = r :=
  (mem_binaryVec.mp hv).1

/-- Complement `1^n - v` of a binary vector `v : Fin n → ℕ`. -/
def compBinary {n : ℕ} (v : Fin n → ℕ) : Fin n → ℕ :=
  fun x ↦ 1 - v x

/-- Entrywise formula for `compBinary`. -/
theorem compBinary_apply {n : ℕ} (v : Fin n → ℕ) (x : Fin n) :
    compBinary v x = 1 - v x := by
  rfl

/-- Sum of entries of `compBinary v` equals `n - r` for `v ∈ binaryVec n r`. -/
theorem sum_compBinary_of_mem {n r : ℕ} {v : Fin n → ℕ} (hv : v ∈ binaryVec n r) :
    ∑ x, compBinary v x = n - r := by
  have hsum : ∑ x, v x = r := (mem_binaryVec.mp hv).1
  have hle : ∀ x, v x ≤ 1 := (mem_binaryVec.mp hv).2
  have hadd : (∑ x, compBinary v x) + ∑ x, v x = n := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ x : Fin n, (compBinary v x + v x) = ∑ _x : Fin n, 1 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact Nat.sub_add_cancel (hle x)
      _ = n := by simp
  omega

/-- Complement of a vector in `binaryVec n r` lies in `binaryVec n (n - r)`. -/
theorem compBinary_mem_binaryVec {n r : ℕ} {v : Fin n → ℕ} (hv : v ∈ binaryVec n r) :
    compBinary v ∈ binaryVec n (n - r) :=
  mem_binaryVec.mpr ⟨sum_compBinary_of_mem hv, fun x ↦ Nat.sub_le 1 (v x)⟩

/-- Support subset of a binary vector. -/
def binarySupport {n : ℕ} (v : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ v x = 1

/-- Indicator vector of a subset `I ⊆ Fin n`. -/
def indicatorVec {n : ℕ} (I : Finset (Fin n)) : Fin n → ℕ :=
  fun x ↦ if x ∈ I then 1 else 0

/-- `indicatorVec I` belongs to `binaryVec n r` iff `I.card = r`. -/
theorem indicatorVec_mem_binaryVec {n r : ℕ} {I : Finset (Fin n)} :
    indicatorVec I ∈ binaryVec n r ↔ I.card = r := by
  rw [mem_binaryVec]
  have hsum : ∑ x, indicatorVec I x = I.card := by
    simp [indicatorVec]
  have hle : ∀ x, indicatorVec I x ≤ 1 := fun x ↦ by
    unfold indicatorVec; split_ifs <;> omega
  simp [hsum, hle]

/-- Cardinality of `binaryVec n r` is `n.choose r` (`main.tex:890`). -/
theorem card_binaryVec (n r : ℕ) :
    (binaryVec n r).card = n.choose r := by
  have hbij : (binaryVec n r).card =
      (Finset.powersetCard r (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun v _ ↦ binarySupport v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have h1 : ∀ x, v x = if x ∈ binarySupport v then 1 else 0 := fun x ↦ by
        have hle := (mem_binaryVec.mp hv).2 x
        simp only [binarySupport, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h <;> omega
      have hsum : ∑ x, v x = (binarySupport v).card := by
        calc
          ∑ x, v x = ∑ x, (if x ∈ binarySupport v then 1 else 0) :=
            Finset.sum_congr rfl fun x _ ↦ h1 x
          _ = (binarySupport v).card := by simp
      rw [← hsum, (mem_binaryVec.mp hv).1]
    · intro v₁ hv₁ v₂ hv₂ heq
      ext x
      have hx : x ∈ binarySupport v₁ ↔ x ∈ binarySupport v₂ := by rw [heq]
      simp only [binarySupport, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have h1 := (mem_binaryVec.mp hv₁).2 x
      have h2 := (mem_binaryVec.mp hv₂).2 x
      omega
    · intro I hI
      rw [Finset.mem_powersetCard] at hI
      refine ⟨indicatorVec I, indicatorVec_mem_binaryVec.mpr hI.2, ?_⟩
      ext x
      simp [binarySupport, indicatorVec]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Canonical repeated-row / repeated-column submatrices `M_{s, t}` -/

/-- Canonical monotone index-repetition map `Fin (∑ i, s i) → Fin m` hitting each `i : Fin m`
exactly `s i` times. -/
def repeatIdx {m : ℕ} (s : Fin m → ℕ) : Fin (∑ i, s i) → Fin m :=
  fun x ↦ (finSigmaFinEquiv.symm x).1

/-- `repeatIdx v` is injective whenever every multiplicity satisfies `v a ≤ 1`. -/
theorem repeatIdx_injective_of_le_one {m : ℕ} {v : Fin m → ℕ} (hv : ∀ a, v a ≤ 1) :
    Function.Injective (repeatIdx v) := by
  intro x₁ x₂ h
  have heq : (finSigmaFinEquiv.symm x₁).1 = (finSigmaFinEquiv.symm x₂).1 := h
  apply finSigmaFinEquiv.symm.injective
  apply Sigma.ext heq
  have h1 : ((finSigmaFinEquiv.symm x₁).2 : ℕ) = 0 := by
    have := (finSigmaFinEquiv.symm x₁).2.2
    have := hv (finSigmaFinEquiv.symm x₁).1
    omega
  have h2 : ((finSigmaFinEquiv.symm x₂).2 : ℕ) = 0 := by
    have := (finSigmaFinEquiv.symm x₂).2.2
    have := hv (finSigmaFinEquiv.symm x₂).1
    omega
  exact (Fin.heq_ext_iff (congrArg v heq)).mpr (h1.trans h2.symm)

/-- Each mode `i : Fin m` has fiber of cardinality `s i` under `repeatIdx s`. -/
theorem card_filter_repeatIdx_eq {m : ℕ} (s : Fin m → ℕ) (i : Fin m) :
    (Finset.univ.filter fun x ↦ repeatIdx s x = i).card = s i := by
  trans (Finset.univ : Finset (Fin (s i))).card
  · refine Finset.card_bij
      (fun x hx ↦
        Fin.cast (congrArg s (Finset.mem_filter.mp hx).2) (finSigmaFinEquiv.symm x).2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : (finSigmaFinEquiv.symm x₁).1 = i := (Finset.mem_filter.mp hx₁).2
      have h2 : (finSigmaFinEquiv.symm x₂).1 = i := (Finset.mem_filter.mp hx₂).2
      apply finSigmaFinEquiv.symm.injective
      apply Sigma.ext (h1.trans h2.symm)
      have hv : ((finSigmaFinEquiv.symm x₁).2 : ℕ) = ((finSigmaFinEquiv.symm x₂).2 : ℕ) :=
        congrArg Fin.val heq
      exact (Fin.heq_ext_iff (congrArg s (h1.trans h2.symm))).mpr hv
    · intro y _
      refine ⟨finSigmaFinEquiv ⟨i, y⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [repeatIdx]⟩
      · apply Fin.ext
        change ((finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, y⟩)).2 : ℕ) = y.1
        rw [finSigmaFinEquiv.symm_apply_apply]
  · simp

/-- Fiber cardinality of `repeatIdx s ∘ Fin.cast hs.symm`. -/
theorem card_filter_repeatIdx_cast_eq {m n : ℕ} (s : Fin m → ℕ) (hs : ∑ i, s i = n) (i : Fin m) :
    (Finset.univ.filter fun x : Fin n ↦ repeatIdx s (Fin.cast hs.symm x) = i).card = s i := by
  rw [← card_filter_repeatIdx_eq s i]
  refine Finset.card_bij (fun x _ ↦ Fin.cast hs.symm x) ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro _ _ _ _ h; exact Fin.cast_injective hs.symm h
  · intro y hy; exact ⟨Fin.cast hs y, by simpa using hy, by simp⟩

/-- Rectangular submatrix `M_{s, t}` obtained by repeating row `i` `s i` times and column `j`
`t j` times (`main.tex:344`). -/
def repeatSubmatrix {m l : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin l) R)
    (s : Fin m → ℕ) (t : Fin l → ℕ) :
    Matrix (Fin (∑ i, s i)) (Fin (∑ j, t j)) R :=
  M.submatrix (repeatIdx s) (repeatIdx t)

/-- Square `n × n` submatrix `M_{s, t}` when `∑ i, s i = n` and `∑ j, t j = n`
(`main.tex:344`). -/
def repeatSquare {m l n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin l) R)
    (s : Fin m → ℕ) (t : Fin l → ℕ) (hs : ∑ i, s i = n) (ht : ∑ j, t j = n) :
    Matrix (Fin n) (Fin n) R :=
  (repeatSubmatrix M s t).submatrix (Fin.cast hs.symm) (Fin.cast ht.symm)

/-- Entrywise formula for `repeatSquare`. -/
theorem repeatSquare_apply {m l n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin l) R)
    (s : Fin m → ℕ) (t : Fin l → ℕ) (hs : ∑ i, s i = n) (ht : ∑ j, t j = n)
    (x y : Fin n) :
    repeatSquare M s t hs ht x y = M (repeatIdx s (Fin.cast hs.symm x))
      (repeatIdx t (Fin.cast ht.symm y)) := by
  simp [repeatSquare, repeatSubmatrix]

/-- Two maps `f₁, f₂ : α → β` with matching fiber cardinalities differ by an equivalence
`e : α ≃ α`. -/
private lemma exists_equiv_comp_eq_of_fiber_card {α β : Type*} [Fintype α] [DecidableEq β]
    (f₁ f₂ : α → β)
    (hcard : ∀ b : β, (Finset.univ.filter fun x ↦ f₁ x = b).card =
      (Finset.univ.filter fun x ↦ f₂ x = b).card) :
    ∃ e : α ≃ α, ∀ x, f₂ (e x) = f₁ x := by
  classical
  have hfib : ∀ b : β, { x : α // f₁ x = b } ≃ { x : α // f₂ x = b } := fun b ↦ by
    apply Fintype.equivOfCardEq
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hcard b
  let e₁ : α ≃ (b : β) × { x : α // f₁ x = b } := (Equiv.sigmaFiberEquiv f₁).symm
  let e₂ : (b : β) × { x : α // f₂ x = b } ≃ α := Equiv.sigmaFiberEquiv f₂
  let eMid : (b : β) × { x : α // f₁ x = b } ≃ (b : β) × { x : α // f₂ x = b } :=
    Equiv.sigmaCongrRight hfib
  refine ⟨(e₁.trans eMid).trans e₂, fun x ↦ ?_⟩
  change f₂ ((hfib (f₁ x)) ⟨x, rfl⟩).1 = f₁ x
  exact ((hfib (f₁ x)) ⟨x, rfl⟩).2

/-- The permanent of `M.submatrix f g` depends only on the fiber cardinalities of `f` and `g`. -/
theorem permanent_submatrix_eq_of_fiber_card {α β γ : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {R : Type*} [CommSemiring R]
    (M : Matrix β γ R) (f₁ f₂ : α → β) (g₁ g₂ : α → γ)
    (hf : ∀ b, (Finset.univ.filter fun x ↦ f₁ x = b).card =
      (Finset.univ.filter fun x ↦ f₂ x = b).card)
    (hg : ∀ c, (Finset.univ.filter fun y ↦ g₁ y = c).card =
      (Finset.univ.filter fun y ↦ g₂ y = c).card) :
    (M.submatrix f₁ g₁).permanent = (M.submatrix f₂ g₂).permanent := by
  obtain ⟨e₁, he₁⟩ := exists_equiv_comp_eq_of_fiber_card f₁ f₂ hf
  obtain ⟨e₂, he₂⟩ := exists_equiv_comp_eq_of_fiber_card g₁ g₂ hg
  have hsub : M.submatrix f₁ g₁ = (M.submatrix f₂ g₂).submatrix e₁ e₂ := by
    ext x y
    simp [Matrix.submatrix_apply, he₁, he₂]
  rw [hsub, Matrix.permanent_submatrix_equiv_equiv]

/-- Any square submatrix `M.submatrix f g` whose row/column index counts equal `s` and `t` has the
same permanent as `repeatSquare M s t hs ht`. -/
theorem permanent_submatrix_eq_permanent_repeatSquare {m l n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin m) (Fin l) R) (f : Fin n → Fin m) (g : Fin n → Fin l)
    (s : Fin m → ℕ) (t : Fin l → ℕ) (hs : ∑ i, s i = n) (ht : ∑ j, t j = n)
    (hf : ∀ i, (Finset.univ.filter fun x ↦ f x = i).card = s i)
    (hg : ∀ j, (Finset.univ.filter fun y ↦ g y = j).card = t j) :
    (M.submatrix f g).permanent = (repeatSquare M s t hs ht).permanent := by
  have hsub : repeatSquare M s t hs ht =
      M.submatrix (fun x ↦ repeatIdx s (Fin.cast hs.symm x))
        (fun y ↦ repeatIdx t (Fin.cast ht.symm y)) := by
    ext x y; exact repeatSquare_apply M s t hs ht x y
  rw [hsub]
  apply permanent_submatrix_eq_of_fiber_card
  · intro i; rw [hf i, card_filter_repeatIdx_cast_eq s hs i]
  · intro j; rw [hg j, card_filter_repeatIdx_cast_eq t ht j]

/-- Transpose of `repeatSquare` swaps the row and column multiplicity vectors. -/
theorem permanent_repeatSquare_transpose {m l n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin m) (Fin l) R) (s : Fin m → ℕ) (t : Fin l → ℕ)
    (hs : ∑ i, s i = n) (ht : ∑ j, t j = n) :
    (repeatSquare Mᵀ t s ht hs).permanent = (repeatSquare M s t hs ht).permanent := by
  have h : repeatSquare Mᵀ t s ht hs = (repeatSquare M s t hs ht)ᵀ := by
    ext x y; simp [repeatSquare_apply]
  rw [h, Matrix.permanent_transpose]

/-- Complex conjugation / adjoint identity for the permanent of `repeatSquare`:
`star (Per(M_{s, t})) = Per((Mᴴ)_{t, s})`. -/
theorem star_permanent_repeatSquare {m l n : ℕ} (M : Matrix (Fin m) (Fin l) ℂ)
    (s : Fin m → ℕ) (t : Fin l → ℕ) (hs : ∑ i, s i = n) (ht : ∑ j, t j = n) :
    star (repeatSquare M s t hs ht).permanent = (repeatSquare Mᴴ t s ht hs).permanent := by
  have h1 : star (repeatSquare M s t hs ht).permanent =
      ((repeatSquare M s t hs ht).map (starRingEnd ℂ)).permanent :=
    RingHom.map_permanent (starRingEnd ℂ) (repeatSquare M s t hs ht)
  rw [h1, ← Matrix.permanent_transpose]
  congr 1

/-- Number of permutations `σ ∈ S_n` preserving a function `f : Fin n → Fin c` equals `∏ i, (s i)!`
where `s i = #{x | f x = i}`. -/
private lemma card_perm_comp_eq {c n : ℕ} (f : Fin n → Fin c) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ f ∘ σ = f).card =
      multiFact (fun i ↦ (Finset.univ.filter fun x ↦ f x = i).card) := by
  classical
  have h1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ f ∘ σ = f).card =
      Fintype.card { σ : Equiv.Perm (Fin n) // ∀ x, f (σ x) = f x } := by
    rw [Fintype.card_subtype]
    congr 1
    ext σ
    simp [funext_iff]
  rw [h1]
  let φ : (i : Fin c) × { x : Fin n // f x = i } ≃ Fin n := Equiv.sigmaFiberEquiv f
  let e : { σ : Equiv.Perm (Fin n) // ∀ x, f (σ x) = f x } ≃
      (∀ i : Fin c, Equiv.Perm { x : Fin n // f x = i }) :=
    { toFun := fun ⟨σ, hσ⟩ i ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, (hσ x).trans hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨σ.symm x, by rw [← hσ (σ.symm x), σ.apply_symm_apply, hx]⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x)
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.apply_symm_apply x) }
      invFun := fun g ↦
        ⟨(φ.symm.trans (Equiv.sigmaCongrRight g)).trans φ, fun x ↦ by
          change f (g (f x) ⟨x, rfl⟩).1 = f x
          exact (g (f x) ⟨x, rfl⟩).2⟩
      left_inv := fun ⟨σ, _⟩ ↦ by
        ext x
        rfl
      right_inv := fun g ↦ by
        funext i
        ext ⟨x, hx⟩
        subst hx
        rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  unfold multiFact
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_perm, Fintype.card_subtype]

/-- Permanent of `repeatSquare 1 s t`: equals `s!` if `s = t` and `0` otherwise. -/
theorem permanent_repeatSquare_one {m n : ℕ} {R : Type*} [CommSemiring R]
    (s t : Fin m → ℕ) (hs : ∑ i, s i = n) (ht : ∑ j, t j = n) :
    (repeatSquare (1 : Matrix (Fin m) (Fin m) R) s t hs ht).permanent =
      if s = t then (multiFact s : R) else 0 := by
  classical
  have hcast : ∀ f : Fin n → Fin m, ∀ g : Fin n → Fin m,
      (∀ i, (Finset.univ.filter fun x ↦ f x = i).card = s i) →
      (∀ j, (Finset.univ.filter fun y ↦ g y = j).card = t j) →
      (Matrix.submatrix (1 : Matrix (Fin m) (Fin m) R) f g).permanent =
        if s = t then (multiFact s : R) else 0 := by
    intro f g hf hg
    rw [Matrix.permanent]
    have hprod : ∀ σ : Equiv.Perm (Fin n),
        (∏ x : Fin n, Matrix.submatrix (1 : Matrix (Fin m) (Fin m) R) f g (σ x) x) =
          if ∀ x, f (σ x) = g x then 1 else 0 := by
      intro σ
      split_ifs with h
      · exact Finset.prod_eq_one fun x _ ↦ by
          simp [Matrix.submatrix_apply, Matrix.one_apply, h x]
      · push Not at h
        obtain ⟨x, hx⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ x)
          (by simp [Matrix.submatrix_apply, hx])
    simp_rw [hprod, Finset.sum_boole]
    split_ifs with hst
    · subst hst
      obtain ⟨e, he⟩ := exists_equiv_comp_eq_of_fiber_card g f (fun i ↦ by rw [hg i, hf i])
      have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ x, f (σ x) = g x).card =
          multiFact s := by
        have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ x, f (σ x) = g x).card =
            (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ f ∘ τ = f).card := by
          refine Finset.card_bij (fun σ _ ↦ e.symm.trans σ) ?_ ?_ ?_
          · intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
            funext x
            change f (σ (e.symm x)) = f x
            rw [hσ (e.symm x), ← he (e.symm x), Equiv.apply_symm_apply]
          · intro σ₁ _ σ₂ _ h
            apply Equiv.ext
            intro x
            have := Equiv.congr_fun h (e x)
            simpa using this
          · intro τ hτ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            refine ⟨e.trans τ, fun x ↦ ?_, by apply Equiv.ext; intro x; simp⟩
            change f (τ (e x)) = g x
            have h1 : f (τ (e x)) = f (e x) := congrFun hτ (e x)
            rw [h1, he x]
        rw [hbij, card_perm_comp_eq f]
        congr 1
        funext i
        exact hf i
      exact congrArg Nat.cast hcard
    · have hempty :
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ x, f (σ x) = g x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ hσ
        apply hst
        ext i
        rw [← hf i, ← hg i]
        refine Finset.card_bij (fun x _ ↦ σ.symm x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [← hσ (σ.symm x), σ.apply_symm_apply, hx]
        · intro x₁ _ x₂ _ h
          exact σ.symm.injective h
        · intro y hy
          refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [hσ y, hy]
      simp [hempty]
  have hsub : repeatSquare (1 : Matrix (Fin m) (Fin m) R) s t hs ht =
      (1 : Matrix (Fin m) (Fin m) R).submatrix (fun x ↦ repeatIdx s (Fin.cast hs.symm x))
        (fun y ↦ repeatIdx t (Fin.cast ht.symm y)) := by
    ext x y; exact repeatSquare_apply _ s t hs ht x y
  rw [hsub]
  exact hcast _ _ (card_filter_repeatIdx_cast_eq s hs) (card_filter_repeatIdx_cast_eq t ht)

/-! ### Permanent composition formula (Percus) and generalized Laplace expansion -/

/-- Fiber-counting identity: summing `∏ x, M (r x) (f x)` over all `f : Fin d → Fin c` with
multiplicity profile `s` and multiplying by `s!` equals `Per(M_{u, s})`. -/
theorem multiFact_mul_sum_fiber_eq_permanent {a c d : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin a) (Fin c) R) (r : Fin d → Fin a)
    (u : Fin a → ℕ) (hu : ∑ i, u i = d)
    (hr : ∀ i, (Finset.univ.filter fun x ↦ r x = i).card = u i)
    (s : Fin c → ℕ) (hs : ∑ j, s j = d) :
    (multiFact s : R) *
      ∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin c ↦
        ∀ j, (Finset.univ.filter fun x ↦ f x = j).card = s j),
        ∏ x : Fin d, M (r x) (f x) =
      (repeatSquare M u s hu hs).permanent := by
  classical
  let g : Fin d → Fin c := fun x ↦ repeatIdx s (Fin.cast hs.symm x)
  have hg : ∀ j, (Finset.univ.filter fun x ↦ g x = j).card = s j :=
    card_filter_repeatIdx_cast_eq s hs
  have hper : (repeatSquare M u s hu hs).permanent = (M.submatrix r g)ᵀ.permanent := by
    rw [Matrix.permanent_transpose]
    exact (permanent_submatrix_eq_permanent_repeatSquare M r g u s hu hs hr hg).symm
  rw [hper, Matrix.permanent]
  let S : Finset (Fin d → Fin c) := Finset.univ.filter fun f : Fin d → Fin c ↦
    ∀ j, (Finset.univ.filter fun x ↦ f x = j).card = s j
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))), g ∘ σ ∈ S := by
    intro σ _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    rw [← hg j]
    refine Finset.card_bij (fun x _ ↦ σ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx ⊢
      exact hx
    · intro _ _ _ _ h; exact σ.injective h
    · intro y hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hy ⊢
      simpa using hy
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hf_cnt : ∀ j, (Finset.univ.filter fun x ↦ f x = j).card = s j :=
    (Finset.mem_filter.mp hf).2
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ g ∘ σ = f),
      ∏ x : Fin d, (M.submatrix r g)ᵀ (σ x) x =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ g ∘ σ = f).card : R) *
        ∏ x : Fin d, M (r x) (f x) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hcomp : g ∘ σ = f := (Finset.mem_filter.mp hσ).2
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hx : g (σ x) = f x := congrFun hcomp x
    simp [Matrix.transpose_apply, Matrix.submatrix_apply, hx]
  rw [hconst]
  congr 1
  obtain ⟨e, he⟩ := exists_equiv_comp_eq_of_fiber_card f g (fun j ↦ by rw [hf_cnt j, hg j])
  have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ g ∘ σ = f).card = multiFact s := by
    have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ g ∘ σ = f).card =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin d) ↦ g ∘ τ = g).card := by
      refine Finset.card_bij (fun σ _ ↦ e.symm.trans σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext x
        have hx : g (σ (e.symm x)) = f (e.symm x) := congrFun hσ (e.symm x)
        have hgx : g x = f (e.symm x) := by simpa using (he (e.symm x))
        exact hx.trans hgx.symm
      · intro σ₁ _ σ₂ _ h
        apply Equiv.ext
        intro x
        have := Equiv.congr_fun h (e x)
        simpa using this
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨e.trans τ, ?_, by apply Equiv.ext; intro x; simp⟩
        funext x
        have hx : g (τ (e x)) = g (e x) := congrFun hτ (e x)
        exact hx.trans (he x)
    rw [hbij, card_perm_comp_eq g]
    congr 1
    funext j
    exact hg j
  exact congrArg Nat.cast hcard.symm

/-- Permanent composition formula (Percus, `main.tex:1143`, Eq. `percomp2`):
for an `a × c` matrix `M`, a `c × b` matrix `N`, and `u ∈ Φ_{a, d}`, `v ∈ Φ_{b, d}`,
`Per((M * N)_{u, v}) = ∑_{s ∈ Φ_{c, d}} (s!)⁻¹ * Per(M_{u, s}) * Per(N_{s, v})`. -/
theorem permanent_repeatSquare_mul {a b c d : ℕ} {R : Type*} [Field R] [CharZero R]
    (M : Matrix (Fin a) (Fin c) R) (N : Matrix (Fin c) (Fin b) R)
    (u : Fin a → ℕ) (v : Fin b → ℕ) (hu : ∑ i, u i = d) (hv : ∑ j, v j = d) :
    (repeatSquare (M * N) u v hu hv).permanent =
      ∑ s : FockIndex c d,
        ((multiFact s.1 : R)⁻¹) *
          (repeatSquare M u s.1 hu s.sum_eq).permanent *
          (repeatSquare N s.1 v s.sum_eq hv).permanent := by
  classical
  let r : Fin d → Fin a := fun x ↦ repeatIdx u (Fin.cast hu.symm x)
  let w : Fin d → Fin b := fun y ↦ repeatIdx v (Fin.cast hv.symm y)
  have hr : ∀ i, (Finset.univ.filter fun x ↦ r x = i).card = u i :=
    card_filter_repeatIdx_cast_eq u hu
  have hw : ∀ j, (Finset.univ.filter fun y ↦ w y = j).card = v j :=
    card_filter_repeatIdx_cast_eq v hv
  have hlhs : (repeatSquare (M * N) u v hu hv).permanent =
      ∑ f : Fin d → Fin c,
        (∏ x : Fin d, M (r x) (f x)) * (N.submatrix f w).permanent := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    have hstep :
        ∑ σ : Equiv.Perm (Fin d), ∏ x : Fin d, (repeatSquare (M * N) u v hu hv)ᵀ (σ x) x =
        ∑ σ : Equiv.Perm (Fin d), ∏ x : Fin d, ∑ y : Fin c, M (r x) y * N y (w (σ x)) := by
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
      simp [Matrix.transpose_apply, repeatSquare_apply, Matrix.mul_apply, r, w]
    rw [hstep]
    simp_rw [Fintype.prod_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    rfl
  rw [hlhs]
  let prof : (Fin d → Fin c) → FockIndex c d := fun f ↦
    ⟨fun j ↦ (Finset.univ.filter fun x ↦ f x = j).card, by
      rw [mem_modeSpace]
      have hpart := Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin d)))
        (t := (Finset.univ : Finset (Fin c))) (g := f)
      simpa using hpart⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := prof) (t := (Finset.univ : Finset (FockIndex c d)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfiber : Finset.univ.filter (fun f : Fin d → Fin c ↦ prof f = s) =
      Finset.univ.filter (fun f : Fin d → Fin c ↦
        ∀ j, (Finset.univ.filter fun x ↦ f x = j).card = s.1 j) := by
    ext f
    simp [prof, Subtype.ext_iff, funext_iff]
  rw [hfiber]
  have hN : ∀ f ∈ Finset.univ.filter (fun f : Fin d → Fin c ↦
      ∀ j, (Finset.univ.filter fun x ↦ f x = j).card = s.1 j),
      (N.submatrix f w).permanent = (repeatSquare N s.1 v s.sum_eq hv).permanent := by
    intro f hf
    exact permanent_submatrix_eq_permanent_repeatSquare N f w s.1 v s.sum_eq hv
      (Finset.mem_filter.mp hf).2 hw
  have hsum : ∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin c ↦
        ∀ j, (Finset.univ.filter fun x ↦ f x = j).card = s.1 j),
      (∏ x : Fin d, M (r x) (f x)) * (N.submatrix f w).permanent =
      (∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin c ↦
        ∀ j, (Finset.univ.filter fun x ↦ f x = j).card = s.1 j),
        ∏ x : Fin d, M (r x) (f x)) * (repeatSquare N s.1 v s.sum_eq hv).permanent := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [hN f hf]
  rw [hsum]
  have hM := multiFact_mul_sum_fiber_eq_permanent M r u hu hr s.1 s.sum_eq
  have hne : (multiFact s.1 : R) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos s.1).ne'
  have hdiv : ∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin c ↦
        ∀ j, (Finset.univ.filter fun x ↦ f x = j).card = s.1 j),
        ∏ x : Fin d, M (r x) (f x) =
      (multiFact s.1 : R)⁻¹ * (repeatSquare M u s.1 hu s.sum_eq).permanent := by
    rw [← hM, inv_mul_cancel_left₀ hne]
  rw [hdiv]

/-- Bridge between `Matrix.permOn` (from `CslibFrontier`) on subsets `I, J ⊆ Fin n` of equal
cardinality `r` and `repeatSquare W (indicatorVec I) (indicatorVec J)`. -/
private lemma permOn_eq_permanent_repeatSquare {n r : ℕ} {R : Type*} [CommSemiring R]
    (W : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n)) (hI : I.card = r) (hJ : J.card = r) :
    Matrix.permOn W I J =
      (repeatSquare W (indicatorVec I) (indicatorVec J)
        (sum_of_mem_binaryVec (indicatorVec_mem_binaryVec.mpr hI))
        (sum_of_mem_binaryVec (indicatorVec_mem_binaryVec.mpr hJ))).permanent := by
  classical
  let eI : Fin r ≃ I := (I.orderIsoOfFin hI).toEquiv
  let eJ : Fin r ≃ J := (J.orderIsoOfFin hJ).toEquiv
  have hsub : (W.submatrix (fun x : Fin r ↦ (eI x).1) (fun y : Fin r ↦ (eJ y).1)).permanent =
      (repeatSquare W (indicatorVec I) (indicatorVec J)
        (sum_of_mem_binaryVec (indicatorVec_mem_binaryVec.mpr hI))
        (sum_of_mem_binaryVec (indicatorVec_mem_binaryVec.mpr hJ))).permanent := by
    apply permanent_submatrix_eq_permanent_repeatSquare
    · intro i
      by_cases hi : i ∈ I
      · have h1 : (Finset.univ.filter fun x : Fin r ↦ (eI x).1 = i) = {eI.symm ⟨i, hi⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            apply eI.injective
            simpa [Subtype.ext_iff] using h
          · intro h
            subst h
            simp
        rw [h1, Finset.card_singleton]
        simp [indicatorVec, hi]
      · have h0 : (Finset.univ.filter fun x : Fin r ↦ (eI x).1 = i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ h
          exact hi (h ▸ (eI x).2)
        rw [h0, Finset.card_empty]
        simp [indicatorVec, hi]
    · intro j
      by_cases hj : j ∈ J
      · have h1 : (Finset.univ.filter fun y : Fin r ↦ (eJ y).1 = j) = {eJ.symm ⟨j, hj⟩} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            apply eJ.injective
            simpa [Subtype.ext_iff] using h
          · intro h
            subst h
            simp
        rw [h1, Finset.card_singleton]
        simp [indicatorVec, hj]
      · have h0 : (Finset.univ.filter fun y : Fin r ↦ (eJ y).1 = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y _ h
          exact hj (h ▸ (eJ y).2)
        rw [h0, Finset.card_empty]
        simp [indicatorVec, hj]
  rw [← hsub, ← Matrix.permanent_transpose, Matrix.permOn, Matrix.permanent]
  refine Finset.sum_bij
    (fun (f : Fin n → Fin n) (hf : f ∈ Matrix.bijOn I J) ↦
      Equiv.ofBijective
        (fun x : Fin r ↦ eJ.symm ⟨f (eI x).1, (Matrix.mem_bijOn.mp hf).1 _ (eI x).2⟩)
        (by
          have hmem := Matrix.mem_bijOn.mp hf
          refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
          · have h' := eJ.symm.injective h
            have hf' : f (eI x₁).1 = f (eI x₂).1 := congrArg Subtype.val h'
            exact eI.injective (Subtype.ext (hmem.2.1 _ (eI x₁).2 _ (eI x₂).2 hf'))
          · obtain ⟨a, haI, hfa⟩ := hmem.2.2.1 (eJ y).1 (eJ y).2
            refine ⟨eI.symm ⟨a, haI⟩, ?_⟩
            apply eJ.injective
            apply Subtype.ext
            simpa using hfa))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hm1 := Matrix.mem_bijOn.mp hf₁
    have hm2 := Matrix.mem_bijOn.mp hf₂
    funext a
    by_cases ha : a ∈ I
    · have hval := Equiv.congr_fun hEq (eI.symm ⟨a, ha⟩)
      change eJ.symm ⟨f₁ (eI (eI.symm ⟨a, ha⟩)).1, _⟩ =
        eJ.symm ⟨f₂ (eI (eI.symm ⟨a, ha⟩)).1, _⟩ at hval
      have hval' := congrArg Subtype.val (eJ.symm.injective hval)
      simpa using hval'
    · rw [hm1.2.2.2 a ha, hm2.2.2.2 a ha]
  · intro σ _
    let f : Fin n → Fin n := fun a ↦
      if ha : a ∈ I then (eJ (σ (eI.symm ⟨a, ha⟩))).1 else a
    have hf : f ∈ Matrix.bijOn I J := by
      rw [Matrix.mem_bijOn]
      refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ h ↦ ?_, fun b hb ↦ ?_, fun a ha ↦ ?_⟩
      · simp only [f, ha, ↓reduceDIte]; exact (eJ _).2
      · simp only [f, ha₁, ha₂, ↓reduceDIte] at h
        have h1 : σ (eI.symm ⟨a₁, ha₁⟩) = σ (eI.symm ⟨a₂, ha₂⟩) := eJ.injective (Subtype.ext h)
        have h2 := eI.symm.injective (σ.injective h1)
        exact congrArg Subtype.val h2
      · refine ⟨(eI (σ.symm (eJ.symm ⟨b, hb⟩))).1, (eI _).2, ?_⟩
        simp only [f, (eI _).2, ↓reduceDIte]
        have h1 : eI.symm ⟨(eI (σ.symm (eJ.symm ⟨b, hb⟩))).1, (eI _).2⟩ =
            σ.symm (eJ.symm ⟨b, hb⟩) := by
          apply eI.injective; apply Subtype.ext; simp
        rw [h1, σ.apply_symm_apply, eJ.apply_symm_apply]
      · simp [f, ha]
    refine ⟨f, hf, ?_⟩
    apply Equiv.ext
    intro x
    apply eJ.injective
    apply Subtype.ext
    change (eJ (eJ.symm ⟨f (eI x).1, (Matrix.mem_bijOn.mp hf).1 _ (eI x).2⟩)).1 = (eJ (σ x)).1
    simp [f]
  · intro f hf
    have hbij : ∏ i ∈ I, W i (f i) = ∏ x : Fin r, W (eI x).1 (f (eI x).1) := by
      rw [← Finset.prod_coe_sort I (fun a ↦ W a (f a))]
      exact (Equiv.prod_comp eI (fun a : I ↦ W a.1 (f a.1))).symm
    rw [hbij]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    change W (eI x).1 (f (eI x).1) = W (eI x).1 (eJ (eJ.symm ⟨f (eI x).1, _⟩)).1
    simp

/-- `Matrix.permOn W I J = 0` whenever `I.card ≠ J.card`. -/
private lemma permOn_eq_zero_of_card_ne {n : ℕ} {R : Type*} [CommSemiring R]
    (W : Matrix (Fin n) (Fin n) R) {I J : Finset (Fin n)} (hcard : I.card ≠ J.card) :
    Matrix.permOn W I J = 0 := by
  classical
  rw [Matrix.permOn]
  have hempty : Matrix.bijOn I J = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have hm := Matrix.mem_bijOn.mp hf
    apply hcard
    exact Finset.card_bij (fun a _ ↦ f a) hm.1 hm.2.1
      (fun b hb ↦ by obtain ⟨a, ha, hfa⟩ := hm.2.2.1 b hb; exact ⟨a, ha, hfa⟩)
  simp [hempty]

/-- Generalized Laplace row expansion for the permanent (`main.tex:1151`):
expanding along the rows indexed by a binary vector `i ∈ {0, 1}^n` of weight `r`. -/
theorem permanent_laplace_rows {n r : ℕ} {R : Type*} [CommSemiring R]
    (W : Matrix (Fin n) (Fin n) R) (i : Fin n → ℕ) (hi : i ∈ binaryVec n r) :
    W.permanent =
      ∑ j ∈ (binaryVec n r).attach,
        (repeatSquare W i j.1 (sum_of_mem_binaryVec hi) (sum_of_mem_binaryVec j.2)).permanent *
        (repeatSquare W (compBinary i) (compBinary j.1)
          (sum_compBinary_of_mem hi) (sum_compBinary_of_mem j.2)).permanent := by
  classical
  let I : Finset (Fin n) := binarySupport i
  have hi_eq : i = indicatorVec I := by
    ext x
    have hle := (mem_binaryVec.mp hi).2 x
    simp only [indicatorVec, I, binarySupport, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> omega
  have hIcard : I.card = r := indicatorVec_mem_binaryVec.mp (hi_eq ▸ hi)
  have hIc_eq : compBinary i = indicatorVec (Finset.univ \ I) := by
    ext x
    rw [hi_eq]
    simp only [compBinary, indicatorVec, Finset.mem_sdiff, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hIccard : (Finset.univ \ I).card = n - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIcard]
  rw [Matrix.permanent_eq_permOn, Matrix.permOn_split W (Finset.subset_univ I) Finset.univ]
  have hsub_pow : Finset.powersetCard r (Finset.univ : Finset (Fin n)) ⊆
      (Finset.univ : Finset (Fin n)).powerset :=
    fun J hJ ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hJ).1
  have hfilt : ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
      Matrix.permOn W I J * Matrix.permOn W (Finset.univ \ I) (Finset.univ \ J) =
      ∑ J ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
      Matrix.permOn W I J * Matrix.permOn W (Finset.univ \ I) (Finset.univ \ J) := by
    rw [← Finset.sum_subset hsub_pow]
    intro J hJ hnot
    have hne : I.card ≠ J.card := by
      rw [hIcard]
      intro heq
      exact hnot (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hJ, heq.symm⟩)
    rw [permOn_eq_zero_of_card_ne W hne, zero_mul]
  rw [hfilt]
  refine Finset.sum_bij
    (fun J hJ ↦ ⟨indicatorVec J, indicatorVec_mem_binaryVec.mpr (Finset.mem_powersetCard.mp hJ).2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro J₁ _ J₂ _ h
    have hv : indicatorVec J₁ = indicatorVec J₂ := congrArg Subtype.val h
    ext x
    have hx := congrFun hv x
    simp only [indicatorVec] at hx
    split_ifs at hx with h1 h2 <;> simp_all
  · intro ⟨j, hj⟩ _
    let J := binarySupport j
    have hj_eq : j = indicatorVec J := by
      ext x
      have hle := (mem_binaryVec.mp hj).2 x
      simp only [indicatorVec, J, binarySupport, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> omega
    have hJcard : J.card = r := indicatorVec_mem_binaryVec.mp (hj_eq ▸ hj)
    refine ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩, ?_⟩
    exact Subtype.ext hj_eq.symm
  · intro J hJ
    have hJcard : J.card = r := (Finset.mem_powersetCard.mp hJ).2
    have hJccard : (Finset.univ \ J).card = n - r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hJcard]
    have hJc_eq : compBinary (indicatorVec J) = indicatorVec (Finset.univ \ J) := by
      ext x
      simp only [compBinary, indicatorVec, Finset.mem_sdiff, Finset.mem_univ, true_and]
      split_ifs <;> omega
    rw [permOn_eq_permanent_repeatSquare W I J hIcard hJcard,
      permOn_eq_permanent_repeatSquare W (Finset.univ \ I) (Finset.univ \ J) hIccard hJccard]
    have hcongr : ∀ {d : ℕ} {s₁ s₂ t₁ t₂ : Fin n → ℕ} (hs : s₁ = s₂) (ht : t₁ = t₂)
        (h1 : ∑ x, s₁ x = d) (h2 : ∑ x, s₂ x = d) (k1 : ∑ x, t₁ x = d) (k2 : ∑ x, t₂ x = d),
        repeatSquare W s₁ t₁ h1 k1 = repeatSquare W s₂ t₂ h2 k2 := by
      rintro d s₁ _ t₁ _ rfl rfl _ _ _ _; rfl
    rw [hcongr hi_eq.symm rfl, hcongr hIc_eq.symm hJc_eq.symm]

/-- Generalized Laplace column expansion for the permanent (`main.tex:1151`, Eq. `Laplacegen`):
expanding along the columns indexed by a binary vector `j ∈ {0, 1}^n` of weight `r`. -/
theorem permanent_laplace_cols {n r : ℕ} {R : Type*} [CommSemiring R]
    (W : Matrix (Fin n) (Fin n) R) (j : Fin n → ℕ) (hj : j ∈ binaryVec n r) :
    W.permanent =
      ∑ i ∈ (binaryVec n r).attach,
        (repeatSquare W i.1 j (sum_of_mem_binaryVec i.2) (sum_of_mem_binaryVec hj)).permanent *
        (repeatSquare W (compBinary i.1) (compBinary j)
          (sum_compBinary_of_mem i.2) (sum_compBinary_of_mem hj)).permanent := by
  rw [← Matrix.permanent_transpose, permanent_laplace_rows Wᵀ j hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [permanent_repeatSquare_transpose W i.1 j,
    permanent_repeatSquare_transpose W (compBinary i.1) (compBinary j)]

end Papers.arxiv_2102_04579

end
