module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Diab, "Development of sieve of
   Eratosthenes and sieve of Sundaram's proof", arXiv:2102.06653,
   https://arxiv.org/abs/2102.06653. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06653.IndexMaps

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wheel-6 Sieve Formulas: Limits, First Multiples, Step Differences, and Cutoffs

This module formalizes the index-arithmetic formulas underlying the second development of the
Sieve of Eratosthenes (`D2SOE`), which eliminates multiples of `2` and `3` in advance via the
wheel-6 parameterization `d2Val n = 2 * ((3 * n + 1) / 2) + 1` and its inverse `d2IdxNat p = p / 3`.

## Main declarations

- `d2LimitPaper`, `d2LimitPaper_eq_d2Idx`, `d2LimitPaper_eq_nat_div`:
  the paper's ceiling index bound `⌈(N - 2) / 3⌉ = ⌊N / 3⌋`.
- `d2MaxIdx`, `d2Val_le_iff_le_d2MaxIdx`, `d2Val_d2MaxIdx_le`, `lt_d2Val_succ_d2MaxIdx`:
  the exact maximum wheel-6 index `(2 * ((N - 1) / 2)) / 3` satisfying `d2Val n ≤ N` for `1 ≤ N`.
- `d2StartReal`, `d2Start`, `d2Start_eq_d2StartReal`, `d2Val_d2Start`, `d2Start_even`,
  `d2Start_odd`: the wheel-6 index of the square `(d2Val b) ^ 2` where elimination starts.
- `d2Step₁`, `d2Step₂`, `d2Step₃`, `d2Step₁_eq_two_mul`, `d2Step₂_add_d2Step₃`:
  the integer step differences `f₁`, `f₂`, `f₃`, proving `f₁ = 2 * p` unconditionally for all
  `p : ℤ`.
- `d2Step₁Nat`, `d2Step₂Nat`, `d2Step₃Nat`, `d2Step₂Nat_mod_one`, `d2Step₃Nat_mod_one`,
  `d2Step₂Nat_mod_five`, `d2Step₃Nat_mod_five`: natural-number step differences and their closed
  forms in the residue classes `6 * k + 1` and `6 * k + 5`.
- `d2Seq1`, `d2Seq2`, `d2Val_d2Seq1`, `d2Val_d2Seq2`, `d2Seq1_add`, `d2Seq2_add`,
  `d2Seq2_eq_d2Seq1_add_d2Step₂`, `d2Seq1_succ_eq_d2Seq2_add_d2Step₃`, `dvd_succ_d2Val_iff_odd`:
  index sequences for `(6 * k + 1) * p` and `(6 * k + 5) * p` (whose additive shift laws hold
  for all `p : ℕ`, while `d2Val` inversion requires `p.Coprime 6`) and starting-sequence links
  for `p = d2Val b`.
- `d2CutoffReal`, `d2Cutoff`, `d2CutoffPaper`, `d2CutoffReal_eq_nat_div`,
  `d2CutoffPaper_eq_d2CutoffReal`, `le_d2Cutoff_of_sq_le`, `le_d2CutoffPaper_of_sq_le`,
  `le_d2Cutoff_d2MaxIdx_of_sq_le`, `le_d2CutoffPaper_d2MaxIdx_of_sq_le`,
  `d2Cutoff_le_self`, `d2CutoffPaper_le_self`, `d2Val_d2Cutoff_le_sqrt_add_two`:
  the outer-loop prime-index cutoffs `⌊√(d2Val e) / 3⌋` and Eq. (4.9)'s ceiling formula
  `(Nat.sqrt (d2Val e - 1) + 1) / 3`.

## Source correspondence

- Section 4 (`Second development of SOE algorithm (D2SOE)`):
  - Eq. (4.2) (`n_{1m} = \lceil (N - 2)/3 \rceil`): `d2LimitPaper`, `d2LimitPaper_eq_d2Idx`,
    `d2LimitPaper_eq_nat_div`, repaired by `d2MaxIdx` and `d2Val_le_iff_le_d2MaxIdx`.
  - Eq. (4.3) (`g = \lceil (4 z^2 + 4 z - 1)/3 \rceil` with `z = \lfloor (3b+1)/2 \rfloor`):
    `d2StartReal`, `d2Start`, `d2Start_eq_d2StartReal`, `d2Val_d2Start`, `d2Start_even`,
    `d2Start_odd`.
  - Eqs. (4.4)–(4.5) (`f_1 = \lceil (7p-2)/3 \rceil - \lceil (p-2)/3 \rceil = 2p`):
    `d2Step₁`, `d2Step₁_eq_two_mul`, `d2Step₁Nat`, `d2Step₁Nat_eq_two_mul`.
  - Eqs. (4.6)–(4.7) (`f_2`, `f_3`): `d2Step₂`, `d2Step₃`, `d2Step₂_add_d2Step₃`,
    `d2Step₂Nat`, `d2Step₃Nat`, `d2Step₂Nat_mod_one`, `d2Step₃Nat_mod_one`,
    `d2Step₂Nat_mod_five`, `d2Step₃Nat_mod_five`.
  - Multiple sequences `(6k+1)p` and `(6k+5)p` and residue-class transitions:
    `d2Seq1`, `d2Seq2`, `d2Val_d2Seq1`, `d2Val_d2Seq2`, `d2Seq1_add`, `d2Seq2_add`,
    `d2Seq2_eq_d2Seq1_add_d2Step₂`, `d2Seq1_succ_eq_d2Seq2_add_d2Step₃`,
    `d2Start_odd_eq_d2Seq2`, `d2Start_odd_add_d2Step₃`, `d2Start_even_eq_d2Seq1`,
    `d2Start_even_add_d2Step₂`, `d2Start_even_sub_d2Step₃`, `dvd_succ_d2Val_iff_odd`.
  - Eqs. (4.8)–(4.9) (`h = \lceil (\sqrt{2\lfloor (3e+1)/2 \rfloor + 1} - 2)/3 \rceil`):
    `d2CutoffReal`, `d2Cutoff`, `d2CutoffPaper`, `d2CutoffReal_eq_nat_div`,
    `d2CutoffPaper_eq_d2CutoffReal`, `d2Cutoff_le_d2CutoffReal`,
    `d2CutoffReal_le_d2Cutoff_add_one`, `le_d2Cutoff_of_sq_le`,
    `le_d2CutoffPaper_of_sq_le`, `le_d2Cutoff_d2MaxIdx_of_sq_le`,
    `le_d2CutoffPaper_d2MaxIdx_of_sq_le`.

## Formalization Notes

- **Erratum 2** (Section 4, Eq. (4.2) and `D2SOE` C++ listing): `d2LimitPaper N = ⌈(N - 2)/3⌉`
  equals `⌊N / 3⌋` rather than the largest wheel-6 index with `d2Val n ≤ N`. Using `n₁ ≤ n_{1m}`
  inclusively at `N = 6` visits `n₁ = 2`, yielding `d2Val 2 = 7 > 6`
  (`erratum_d2LimitPaper_inclusive_six`), whereas using `n₁ < n_{1m}` strictly at `N = 11`
  stops at `n₁ = 2` and omits the prime `11 = d2Val 3`
  (`erratum_d2LimitPaper_strict_misses_eleven`). Replacing `d2LimitPaper N` with
  `d2MaxIdx N = (2 * ((N - 1) / 2)) / 3` and an inclusive bound `n₁ ≤ d2MaxIdx N` resolves
  both cases (`d2Val_le_iff_le_d2MaxIdx`).
- **Erratum 3** (Section 4, Item 4 and sequence-switching prose): Item 4 claims that adding `1`
  to the multiple index `g` and testing divisibility by `3` determines whether `g` belongs to
  the `(6k+5)p` sequence (`3x - 1`) or the `(6k+1)p` sequence (`3x + 1`). In fact,
  `3 ∣ d2Val b + 1 ↔ Odd b` (`dvd_succ_d2Val_iff_odd`) is a divisibility test on `p = d2Val b`
  (as implemented in the C++ listing via `(p + 1) % 3 == 0`), not on `g`. For `p = 5, k = 1`,
  `d2Seq2 5 1 = 18` indexes `55` yet `¬ 3 ∣ 19` (`erratum_item4_mod3_counterexample_55`); for
  `b = 3` (`p = 11`), `g = d2Start 3 = 40` indexes `121` in the second sequence yet `¬ 3 ∣ 41`
  (`erratum_item4_mod3_counterexample_121`), so Item 4's rule adds `f₂` instead of `f₃` and
  marks `40 + 15 = 55`, whose value `d2Val 55 = 167` is prime
  (`erratum_item4_misclassified_eleven`); symmetrically, for `b = 4` (`p = 13`), `g = 56`
  indexes `169` in the first sequence yet `3 ∣ 57`
  (`erratum_item4_mod3_counterexample_169`), so adding `f₃` marks `56 + 9 = 65`, whose value
  `d2Val 65 = 197` is prime (`erratum_item4_misclassified_thirteen`).
-/

public section

namespace Papers.arxiv_2102_06653

/-! ### Wheel-6 Limit and Repaired Maximum Index -/

/-- Ceiling wheel-6 index bound `⌈(N - 2) / 3⌉` for upper bound `N`. -/
@[expose]
noncomputable def d2LimitPaper (N : ℕ) : ℤ := Int.ceil (((N : ℝ) - 2) / 3)

lemma d2LimitPaper_def (N : ℕ) : d2LimitPaper N = Int.ceil (((N : ℝ) - 2) / 3) := rfl

/-- `d2LimitPaper N` agrees with the integer wheel-6 index `d2Idx (N : ℤ)`. -/
theorem d2LimitPaper_eq_d2Idx (N : ℕ) : d2LimitPaper N = d2Idx (N : ℤ) := by
  rw [d2LimitPaper_def, d2Idx_def, Int.cast_natCast]

/-- `d2LimitPaper N` equals the natural-number quotient `N / 3` cast to `ℤ`. -/
theorem d2LimitPaper_eq_nat_div (N : ℕ) : d2LimitPaper N = ((N / 3 : ℕ) : ℤ) := by
  rw [d2LimitPaper_eq_d2Idx, ← d2IdxNat_eq_d2Idx, d2IdxNat_def]

@[simp]
theorem d2LimitPaper_zero : d2LimitPaper 0 = 0 := by
  rw [d2LimitPaper_eq_nat_div]
  rfl

@[simp]
theorem d2LimitPaper_one : d2LimitPaper 1 = 0 := by
  rw [d2LimitPaper_eq_nat_div]
  rfl

/-- `d2LimitPaper N` is nonnegative for every `N : ℕ`. -/
theorem d2LimitPaper_nonneg (N : ℕ) : 0 ≤ d2LimitPaper N := by
  rw [d2LimitPaper_eq_nat_div]
  exact Nat.cast_nonneg _

/-- `d2LimitPaper` is monotone. -/
theorem d2LimitPaper_mono : Monotone d2LimitPaper := by
  intro a b hab
  rw [d2LimitPaper_eq_nat_div, d2LimitPaper_eq_nat_div]
  exact Nat.cast_le.mpr (Nat.div_le_div_right hab)

/-- The exact maximum wheel-6 index `(2 * ((N - 1) / 2)) / 3` whose value `d2Val n` is at most
`N` (for `1 ≤ N`). -/
@[expose]
def d2MaxIdx (N : ℕ) : ℕ := (2 * ((N - 1) / 2)) / 3

lemma d2MaxIdx_def (N : ℕ) : d2MaxIdx N = (2 * ((N - 1) / 2)) / 3 := rfl

@[simp]
theorem d2MaxIdx_zero : d2MaxIdx 0 = 0 := rfl

@[simp]
theorem d2MaxIdx_one : d2MaxIdx 1 = 0 := rfl

/-- `d2MaxIdx` is monotone. -/
theorem d2MaxIdx_mono : Monotone d2MaxIdx := by
  intro a b hab
  simp only [d2MaxIdx_def]
  omega

/-- `d2MaxIdx N` never exceeds `d2IdxNat N = N / 3`. -/
theorem d2MaxIdx_le_d2IdxNat (N : ℕ) : d2MaxIdx N ≤ d2IdxNat N := by
  simp only [d2MaxIdx_def, d2IdxNat_def]
  omega

/-- `(d2MaxIdx N : ℤ)` never exceeds `d2LimitPaper N`. -/
theorem d2MaxIdx_le_d2LimitPaper (N : ℕ) : (d2MaxIdx N : ℤ) ≤ d2LimitPaper N := by
  rw [d2LimitPaper_eq_nat_div]
  exact Nat.cast_le.mpr (by simpa only [d2IdxNat_def] using d2MaxIdx_le_d2IdxNat N)

/-- For every `1 ≤ N`, `d2Val n ≤ N` holds if and only if `n ≤ d2MaxIdx N`. -/
theorem d2Val_le_iff_le_d2MaxIdx {n N : ℕ} (hN : 1 ≤ N) : d2Val n ≤ N ↔ n ≤ d2MaxIdx N := by
  simp only [d2Val_def, d2MaxIdx_def]
  omega

/-- For every `1 ≤ N`, `d2Val (d2MaxIdx N)` is at most `N`. -/
theorem d2Val_d2MaxIdx_le {N : ℕ} (hN : 1 ≤ N) : d2Val (d2MaxIdx N) ≤ N :=
  (d2Val_le_iff_le_d2MaxIdx hN).mpr (le_refl _)

/-- For every `N : ℕ`, `N` is strictly less than `d2Val (d2MaxIdx N + 1)`. -/
theorem lt_d2Val_succ_d2MaxIdx (N : ℕ) : N < d2Val (d2MaxIdx N + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [d2Val_def]
  · by_contra hle
    push Not at hle
    have := (d2Val_le_iff_le_d2MaxIdx hN).mp hle
    omega

/-- `d2MaxIdx` is a left inverse to `d2Val`. -/
theorem d2MaxIdx_d2Val (n : ℕ) : d2MaxIdx (d2Val n) = n := by
  simp only [d2MaxIdx_def, d2Val_def]
  omega

/-- At `N = 6`, `d2LimitPaper 6 = 2` overshoots `d2MaxIdx 6 = 1`: an inclusive loop `n₁ ≤ 2`
evaluates `d2Val 2 = 7 > 6`. -/
theorem erratum_d2LimitPaper_inclusive_six : d2Val (Int.toNat (d2LimitPaper 6)) = 7 ∧ 7 > 6 := by
  have hlim : d2LimitPaper 6 = 2 := by
    rw [d2LimitPaper_eq_nat_div]
    norm_num
  rw [hlim]
  decide

/-- At `N = 11`, `d2LimitPaper 11 = 3` equals `d2IdxNat 11 = 3` (`d2Val 3 = 11`): a strict loop
`n₁ < 3` skips `n₁ = 3` and omits the prime `11 ∈ Nat.primesLE 11`. -/
theorem erratum_d2LimitPaper_strict_misses_eleven :
    11 ∈ Nat.primesLE 11 ∧ d2Val 3 = 11 ∧ d2IdxNat 11 = 3 ∧ d2LimitPaper 11 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mem_primesLE]
    refine ⟨le_refl 11, Nat.prime_def_lt'.mpr ⟨by decide, fun m hm1 hm2 ↦ ?_⟩⟩
    interval_cases m <;> decide
  · decide
  · decide
  · rw [d2LimitPaper_eq_nat_div]
    norm_num

/-! ### First Multiple Order -/

/-- Real ceiling formula for the wheel-6 index of the first multiple `(d2Val b) ^ 2`. -/
@[expose]
noncomputable def d2StartReal (b : ℕ) : ℤ :=
  Int.ceil ((4 * ((Int.floor (((3 : ℝ) * b + 1) / 2) : ℝ) ^ 2 +
    (Int.floor (((3 : ℝ) * b + 1) / 2) : ℝ)) - 1) / 3)

lemma d2StartReal_def (b : ℕ) :
    d2StartReal b =
      Int.ceil ((4 * ((Int.floor (((3 : ℝ) * b + 1) / 2) : ℝ) ^ 2 +
        (Int.floor (((3 : ℝ) * b + 1) / 2) : ℝ)) - 1) / 3) := rfl

/-- The natural-number wheel-6 index `(4 * (z ^ 2 + z) + 1) / 3` (where `z = (3 * b + 1) / 2`)
of the first multiple `(d2Val b) ^ 2`. -/
@[expose]
def d2Start (b : ℕ) : ℕ := (4 * (((3 * b + 1) / 2) ^ 2 + (3 * b + 1) / 2) + 1) / 3

lemma d2Start_def (b : ℕ) :
    d2Start b = (4 * (((3 * b + 1) / 2) ^ 2 + (3 * b + 1) / 2) + 1) / 3 := rfl

@[simp]
theorem d2Start_zero : d2Start 0 = 0 := rfl

/-- `d2Start b` agrees with the real ceiling expression `d2StartReal b` for all `b : ℕ`. -/
theorem d2Start_eq_d2StartReal (b : ℕ) : (d2Start b : ℤ) = d2StartReal b := by
  have hfloor : Int.floor (((3 : ℝ) * b + 1) / 2) = (((3 * b + 1) / 2 : ℕ) : ℤ) := by
    have hreal : ((3 : ℝ) * b + 1) / 2 = ((3 * b + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hreal, Int.floor_div_natCast, Int.floor_natCast]
    norm_cast
  rw [d2StartReal_def, hfloor, d2Start_def, eq_comm]
  rw [Int.ceil_eq_iff]
  set z : ℕ := (3 * b + 1) / 2
  set m : ℕ := 4 * (z ^ 2 + z)
  have hlo_nat : 3 * ((m + 1) / 3) ≤ m + 1 := Nat.mul_div_le (m + 1) 3
  have hhi_nat : m + 1 ≤ 3 * ((m + 1) / 3) + 2 := by omega
  have hlo_cast : 3 * (((m + 1) / 3 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    have h : ((3 * ((m + 1) / 3) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hlo_nat
    push_cast at h
    exact h
  have hhi_cast : (m : ℝ) + 1 ≤ 3 * (((m + 1) / 3 : ℕ) : ℝ) + 2 := by
    have h : ((m + 1 : ℕ) : ℝ) ≤ ((3 * ((m + 1) / 3) + 2 : ℕ) : ℝ) := by exact_mod_cast hhi_nat
    push_cast at h
    exact h
  have hm : (m : ℝ) = 4 * (((z : ℤ) : ℝ) ^ 2 + ((z : ℤ) : ℝ)) := by
    dsimp only [m]
    push_cast
    ring
  rw [← hm]
  simp only [Int.cast_natCast]
  constructor <;> linarith

/-- `d2Start b` equals the wheel-6 index `d2IdxNat ((d2Val b) ^ 2)`. -/
theorem d2Start_eq_d2IdxNat_sq (b : ℕ) : d2Start b = d2IdxNat ((d2Val b) ^ 2) := by
  rw [d2Start_def, d2IdxNat_def, d2Val_def]
  have hsq :
      (2 * ((3 * b + 1) / 2) + 1) ^ 2 =
        4 * (((3 * b + 1) / 2) ^ 2 + (3 * b + 1) / 2) + 1 := by
    ring
  rw [hsq]

/-- Evaluating `d2Val` at `d2Start b` recovers `(d2Val b) ^ 2`. -/
theorem d2Val_d2Start (b : ℕ) : d2Val (d2Start b) = (d2Val b) ^ 2 := by
  rw [d2Start_eq_d2IdxNat_sq]
  exact d2Val_d2IdxNat_of_coprime_six ((d2Val_coprime_six b).pow_left 2)

/-- Closed-form polynomial expression for `d2Start` at even indices `2 * k`. -/
theorem d2Start_even (k : ℕ) : d2Start (2 * k) = 12 * k ^ 2 + 4 * k := by
  rw [d2Start_eq_d2IdxNat_sq, d2Val_even, d2IdxNat_def]
  have hsq : (6 * k + 1) ^ 2 = 1 + 3 * (12 * k ^ 2 + 4 * k) := by ring
  rw [hsq, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  simp

/-- Closed-form polynomial expression for `d2Start` at odd indices `2 * k + 1`. -/
theorem d2Start_odd (k : ℕ) : d2Start (2 * k + 1) = 12 * k ^ 2 + 20 * k + 8 := by
  rw [d2Start_eq_d2IdxNat_sq, d2Val_odd, d2IdxNat_def]
  have hsq : (6 * k + 5) ^ 2 = 1 + 3 * (12 * k ^ 2 + 20 * k + 8) := by ring
  rw [hsq, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  simp

/-- `d2Start` is strictly monotone. -/
theorem d2Start_strictMono : StrictMono d2Start := by
  intro a b hab
  apply d2Val_strictMono.lt_iff_lt.mp
  rw [d2Val_d2Start, d2Val_d2Start]
  exact Nat.pow_lt_pow_left (d2Val_strictMono hab) (by decide)

/-- Every index `b` satisfies `b ≤ d2Start b`. -/
theorem self_le_d2Start (b : ℕ) : b ≤ d2Start b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hlt : d2Val b < d2Val (d2Start b) := by
      rw [d2Val_d2Start, sq]
      exact Nat.lt_mul_self_iff.mpr (by have := d2Val_ge_five_of_pos hb; omega)
    exact (d2Val_strictMono.lt_iff_lt.mp hlt).le

/-- Every positive index `b` satisfies `b < d2Start b`. -/
theorem self_lt_d2Start_of_pos {b : ℕ} (hb : 0 < b) : b < d2Start b := by
  have hlt : d2Val b < d2Val (d2Start b) := by
    rw [d2Val_d2Start, sq]
    exact Nat.lt_mul_self_iff.mpr (by have := d2Val_ge_five_of_pos hb; omega)
  exact d2Val_strictMono.lt_iff_lt.mp hlt

/-! ### Step Differences Between Successive Wheel-6 Multiples -/

/-- The primary integer step difference `f₁(p) = d2Idx (7 * p) - d2Idx p` within each residue
sequence. -/
@[expose]
noncomputable def d2Step₁ (p : ℤ) : ℤ := d2Idx (7 * p) - d2Idx p

lemma d2Step₁_def (p : ℤ) : d2Step₁ p = d2Idx (7 * p) - d2Idx p := rfl

@[simp]
theorem d2Step₁_zero : d2Step₁ 0 = 0 := by
  simp [d2Step₁_def]

/-- The first cross-sequence integer step difference `f₂(p) = d2Idx (5 * p) - d2Idx p`. -/
@[expose]
noncomputable def d2Step₂ (p : ℤ) : ℤ := d2Idx (5 * p) - d2Idx p

lemma d2Step₂_def (p : ℤ) : d2Step₂ p = d2Idx (5 * p) - d2Idx p := rfl

@[simp]
theorem d2Step₂_zero : d2Step₂ 0 = 0 := by
  simp [d2Step₂_def]

/-- The second cross-sequence integer step difference `f₃(p) = d2Idx (7 * p) - d2Idx (5 * p)`. -/
@[expose]
noncomputable def d2Step₃ (p : ℤ) : ℤ := d2Idx (7 * p) - d2Idx (5 * p)

lemma d2Step₃_def (p : ℤ) : d2Step₃ p = d2Idx (7 * p) - d2Idx (5 * p) := rfl

@[simp]
theorem d2Step₃_zero : d2Step₃ 0 = 0 := by
  simp [d2Step₃_def]

/-- The primary step difference `d2Step₁ p` equals `2 * p` unconditionally for all `p : ℤ`. -/
theorem d2Step₁_eq_two_mul (p : ℤ) : d2Step₁ p = 2 * p := by
  rw [d2Step₁_def, d2Idx_eq_ediv, d2Idx_eq_ediv]
  omega

/-- The cross-sequence steps `d2Step₂ p` and `d2Step₃ p` sum to `2 * p` for all `p : ℤ`. -/
theorem d2Step₂_add_d2Step₃ (p : ℤ) : d2Step₂ p + d2Step₃ p = 2 * p := by
  calc
    d2Step₂ p + d2Step₃ p = (d2Idx (5 * p) - d2Idx p) + (d2Idx (7 * p) - d2Idx (5 * p)) := rfl
    _ = d2Step₁ p := by rw [d2Step₁_def]; ring
    _ = 2 * p := d2Step₁_eq_two_mul p

/-- Natural-number primary step difference `d2IdxNat (7 * p) - d2IdxNat p`. -/
@[expose]
def d2Step₁Nat (p : ℕ) : ℕ := d2IdxNat (7 * p) - d2IdxNat p

lemma d2Step₁Nat_def (p : ℕ) : d2Step₁Nat p = d2IdxNat (7 * p) - d2IdxNat p := rfl

@[simp]
theorem d2Step₁Nat_zero : d2Step₁Nat 0 = 0 := rfl

/-- Natural-number cross-sequence step difference `d2IdxNat (5 * p) - d2IdxNat p`. -/
@[expose]
def d2Step₂Nat (p : ℕ) : ℕ := d2IdxNat (5 * p) - d2IdxNat p

lemma d2Step₂Nat_def (p : ℕ) : d2Step₂Nat p = d2IdxNat (5 * p) - d2IdxNat p := rfl

@[simp]
theorem d2Step₂Nat_zero : d2Step₂Nat 0 = 0 := rfl

/-- Natural-number cross-sequence step difference `d2IdxNat (7 * p) - d2IdxNat (5 * p)`. -/
@[expose]
def d2Step₃Nat (p : ℕ) : ℕ := d2IdxNat (7 * p) - d2IdxNat (5 * p)

lemma d2Step₃Nat_def (p : ℕ) : d2Step₃Nat p = d2IdxNat (7 * p) - d2IdxNat (5 * p) := rfl

@[simp]
theorem d2Step₃Nat_zero : d2Step₃Nat 0 = 0 := rfl

/-- `d2Step₁Nat p` agrees with `d2Step₁ (p : ℤ)` for all `p : ℕ`. -/
theorem d2Step₁Nat_eq_d2Step₁ (p : ℕ) : (d2Step₁Nat p : ℤ) = d2Step₁ (p : ℤ) := by
  have hle : d2IdxNat p ≤ d2IdxNat (7 * p) := by
    simp only [d2IdxNat_def]
    exact Nat.div_le_div_right (by omega)
  rw [d2Step₁Nat_def, d2Step₁_def, Nat.cast_sub hle, d2IdxNat_eq_d2Idx, d2IdxNat_eq_d2Idx]
  push_cast
  rfl

/-- `d2Step₂Nat p` agrees with `d2Step₂ (p : ℤ)` for all `p : ℕ`. -/
theorem d2Step₂Nat_eq_d2Step₂ (p : ℕ) : (d2Step₂Nat p : ℤ) = d2Step₂ (p : ℤ) := by
  have hle : d2IdxNat p ≤ d2IdxNat (5 * p) := by
    simp only [d2IdxNat_def]
    exact Nat.div_le_div_right (by omega)
  rw [d2Step₂Nat_def, d2Step₂_def, Nat.cast_sub hle, d2IdxNat_eq_d2Idx, d2IdxNat_eq_d2Idx]
  push_cast
  rfl

/-- `d2Step₃Nat p` agrees with `d2Step₃ (p : ℤ)` for all `p : ℕ`. -/
theorem d2Step₃Nat_eq_d2Step₃ (p : ℕ) : (d2Step₃Nat p : ℤ) = d2Step₃ (p : ℤ) := by
  have hle : d2IdxNat (5 * p) ≤ d2IdxNat (7 * p) := by
    simp only [d2IdxNat_def]
    exact Nat.div_le_div_right (by omega)
  rw [d2Step₃Nat_def, d2Step₃_def, Nat.cast_sub hle, d2IdxNat_eq_d2Idx, d2IdxNat_eq_d2Idx]
  push_cast
  rfl

/-- `d2Step₁Nat p` equals `2 * p` for every `p : ℕ`. -/
theorem d2Step₁Nat_eq_two_mul (p : ℕ) : d2Step₁Nat p = 2 * p := by
  rw [d2Step₁Nat_def, d2IdxNat_def, d2IdxNat_def]
  omega

/-- `d2Step₂Nat p + d2Step₃Nat p` equals `2 * p` for every `p : ℕ`. -/
theorem d2Step₂Nat_add_d2Step₃Nat (p : ℕ) : d2Step₂Nat p + d2Step₃Nat p = 2 * p := by
  rw [d2Step₂Nat_def, d2Step₃Nat_def, d2IdxNat_def, d2IdxNat_def, d2IdxNat_def]
  omega

/-- Closed-form value of `d2Step₂Nat` on the residue class `6 * k + 1`. -/
theorem d2Step₂Nat_mod_one (k : ℕ) : d2Step₂Nat (6 * k + 1) = 8 * k + 1 := by
  rw [d2Step₂Nat_def, d2IdxNat_def, d2IdxNat_def]
  omega

/-- Closed-form value of `d2Step₃Nat` on the residue class `6 * k + 1`. -/
theorem d2Step₃Nat_mod_one (k : ℕ) : d2Step₃Nat (6 * k + 1) = 4 * k + 1 := by
  rw [d2Step₃Nat_def, d2IdxNat_def, d2IdxNat_def]
  omega

/-- Closed-form value of `d2Step₂Nat` on the residue class `6 * k + 5`. -/
theorem d2Step₂Nat_mod_five (k : ℕ) : d2Step₂Nat (6 * k + 5) = 8 * k + 7 := by
  rw [d2Step₂Nat_def, d2IdxNat_def, d2IdxNat_def]
  omega

/-- Closed-form value of `d2Step₃Nat` on the residue class `6 * k + 5`. -/
theorem d2Step₃Nat_mod_five (k : ℕ) : d2Step₃Nat (6 * k + 5) = 4 * k + 3 := by
  rw [d2Step₃Nat_def, d2IdxNat_def, d2IdxNat_def]
  omega

/-! ### Multiple Sequences, Residue-Class Transitions, and Item-4 Counterexamples -/

/-- The wheel-6 index sequence `k ↦ d2IdxNat ((6 * k + 1) * p)` for multiples congruent to `p`
modulo `6 * p`. -/
@[expose]
def d2Seq1 (p k : ℕ) : ℕ := d2IdxNat ((6 * k + 1) * p)

lemma d2Seq1_def (p k : ℕ) : d2Seq1 p k = d2IdxNat ((6 * k + 1) * p) := rfl

@[simp]
theorem d2Seq1_zero_right (p : ℕ) : d2Seq1 p 0 = d2IdxNat p := by
  simp [d2Seq1_def]

@[simp]
theorem d2Seq1_zero_left (k : ℕ) : d2Seq1 0 k = 0 := by
  simp [d2Seq1_def]

/-- The wheel-6 index sequence `k ↦ d2IdxNat ((6 * k + 5) * p)` for multiples congruent to
`5 * p` modulo `6 * p`. -/
@[expose]
def d2Seq2 (p k : ℕ) : ℕ := d2IdxNat ((6 * k + 5) * p)

lemma d2Seq2_def (p k : ℕ) : d2Seq2 p k = d2IdxNat ((6 * k + 5) * p) := rfl

@[simp]
theorem d2Seq2_zero_right (p : ℕ) : d2Seq2 p 0 = d2IdxNat (5 * p) := by
  simp [d2Seq2_def]

@[simp]
theorem d2Seq2_zero_left (k : ℕ) : d2Seq2 0 k = 0 := by
  simp [d2Seq2_def]

private lemma six_mul_add_one_coprime_six (k : ℕ) : (6 * k + 1).Coprime 6 :=
  coprime_six_iff_not_dvd.mpr ⟨by omega, by omega⟩

private lemma six_mul_add_five_coprime_six (k : ℕ) : (6 * k + 5).Coprime 6 :=
  coprime_six_iff_not_dvd.mpr ⟨by omega, by omega⟩

/-- When `p` is coprime to `6`, `d2Val (d2Seq1 p k)` recovers `(6 * k + 1) * p`. -/
theorem d2Val_d2Seq1 {p : ℕ} (hp : p.Coprime 6) (k : ℕ) :
    d2Val (d2Seq1 p k) = (6 * k + 1) * p := by
  rw [d2Seq1_def]
  exact d2Val_d2IdxNat_of_coprime_six ((six_mul_add_one_coprime_six k).mul_left hp)

/-- When `p` is coprime to `6`, `d2Val (d2Seq2 p k)` recovers `(6 * k + 5) * p`. -/
theorem d2Val_d2Seq2 {p : ℕ} (hp : p.Coprime 6) (k : ℕ) :
    d2Val (d2Seq2 p k) = (6 * k + 5) * p := by
  rw [d2Seq2_def]
  exact d2Val_d2IdxNat_of_coprime_six ((six_mul_add_five_coprime_six k).mul_left hp)

/-- Advancing `k` by `t` in `d2Seq1 p` adds `t * d2Step₁Nat p` for any `p : ℕ`. -/
theorem d2Seq1_add (p k t : ℕ) : d2Seq1 p (k + t) = d2Seq1 p k + t * d2Step₁Nat p := by
  rw [d2Seq1_def, d2Seq1_def, d2IdxNat_def, d2IdxNat_def, d2Step₁Nat_eq_two_mul]
  have heq : (6 * (k + t) + 1) * p = (6 * k + 1) * p + 3 * (t * (2 * p)) := by ring
  rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]

/-- One-step recurrence for `d2Seq1 p`. -/
theorem d2Seq1_succ (p k : ℕ) : d2Seq1 p (k + 1) = d2Seq1 p k + d2Step₁Nat p := by
  simpa using d2Seq1_add p k 1

/-- Advancing `k` by `t` in `d2Seq2 p` adds `t * d2Step₁Nat p` for any `p : ℕ`. -/
theorem d2Seq2_add (p k t : ℕ) : d2Seq2 p (k + t) = d2Seq2 p k + t * d2Step₁Nat p := by
  rw [d2Seq2_def, d2Seq2_def, d2IdxNat_def, d2IdxNat_def, d2Step₁Nat_eq_two_mul]
  have heq : (6 * (k + t) + 5) * p = (6 * k + 5) * p + 3 * (t * (2 * p)) := by ring
  rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]

/-- One-step recurrence for `d2Seq2 p`. -/
theorem d2Seq2_succ (p k : ℕ) : d2Seq2 p (k + 1) = d2Seq2 p k + d2Step₁Nat p := by
  simpa using d2Seq2_add p k 1

/-- For every `p, k : ℕ`, `d2Seq2 p k` equals `d2Seq1 p k + d2Step₂Nat p`. -/
theorem d2Seq2_eq_d2Seq1_add_d2Step₂ (p k : ℕ) :
    d2Seq2 p k = d2Seq1 p k + d2Step₂Nat p := by
  rw [d2Seq2_def, d2Seq1_def, d2Step₂Nat_def, d2IdxNat_def, d2IdxNat_def,
    d2IdxNat_def, d2IdxNat_def]
  have h1 : (6 * k + 5) * p = 5 * p + 3 * (2 * k * p) := by ring
  have h2 : (6 * k + 1) * p = p + 3 * (2 * k * p) := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
    Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  omega

/-- For every `p, k : ℕ`, `d2Seq1 p (k + 1)` equals `d2Seq2 p k + d2Step₃Nat p`. -/
theorem d2Seq1_succ_eq_d2Seq2_add_d2Step₃ (p k : ℕ) :
    d2Seq1 p (k + 1) = d2Seq2 p k + d2Step₃Nat p := by
  rw [d2Seq1_def, d2Seq2_def, d2Step₃Nat_def, d2IdxNat_def, d2IdxNat_def,
    d2IdxNat_def, d2IdxNat_def]
  have h1 : (6 * (k + 1) + 1) * p = 7 * p + 3 * (2 * k * p) := by ring
  have h2 : (6 * k + 5) * p = 5 * p + 3 * (2 * k * p) := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
    Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  omega

/-- For odd `b = 2 * k + 1`, the first multiple `d2Start (2 * k + 1)` lies in the second
sequence `d2Seq2 (d2Val (2 * k + 1)) k`. -/
theorem d2Start_odd_eq_d2Seq2 (k : ℕ) :
    d2Start (2 * k + 1) = d2Seq2 (d2Val (2 * k + 1)) k := by
  rw [d2Start_eq_d2IdxNat_sq, d2Seq2_def, sq]
  nth_rw 1 [d2Val_odd k]

/-- For odd `b = 2 * k + 1`, adding `d2Step₃Nat (d2Val (2 * k + 1))` to `d2Start (2 * k + 1)`
lands at `d2Seq1 (d2Val (2 * k + 1)) (k + 1)`. -/
theorem d2Start_odd_add_d2Step₃ (k : ℕ) :
    d2Start (2 * k + 1) + d2Step₃Nat (d2Val (2 * k + 1)) =
      d2Seq1 (d2Val (2 * k + 1)) (k + 1) := by
  rw [d2Start_odd_eq_d2Seq2, d2Seq1_succ_eq_d2Seq2_add_d2Step₃]

/-- For even `b = 2 * k`, the first multiple `d2Start (2 * k)` lies in the first sequence
`d2Seq1 (d2Val (2 * k)) k`. -/
theorem d2Start_even_eq_d2Seq1 (k : ℕ) :
    d2Start (2 * k) = d2Seq1 (d2Val (2 * k)) k := by
  rw [d2Start_eq_d2IdxNat_sq, d2Seq1_def, sq]
  nth_rw 1 [d2Val_even k]

/-- For even `b = 2 * k`, adding `d2Step₂Nat (d2Val (2 * k))` to `d2Start (2 * k)` lands at
`d2Seq2 (d2Val (2 * k)) k`. -/
theorem d2Start_even_add_d2Step₂ (k : ℕ) :
    d2Start (2 * k) + d2Step₂Nat (d2Val (2 * k)) =
      d2Seq2 (d2Val (2 * k)) k := by
  rw [d2Start_even_eq_d2Seq1, d2Seq2_eq_d2Seq1_add_d2Step₂]

/-- For even `b = 2 * k` with `1 ≤ k`, subtracting `d2Step₃Nat (d2Val (2 * k))` from
`d2Start (2 * k)` lands at `d2Seq2 (d2Val (2 * k)) (k - 1)`. -/
theorem d2Start_even_sub_d2Step₃ {k : ℕ} (hk : 1 ≤ k) :
    d2Start (2 * k) - d2Step₃Nat (d2Val (2 * k)) =
      d2Seq2 (d2Val (2 * k)) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Nat.add_sub_cancel, d2Start_even_eq_d2Seq1, d2Seq1_succ_eq_d2Seq2_add_d2Step₃,
    Nat.add_sub_cancel]

/-- Divisibility of `d2Val b + 1` by `3` characterizes odd `b` (i.e., `d2Val b ≡ 5 (mod 6)`). -/
theorem dvd_succ_d2Val_iff_odd (b : ℕ) : 3 ∣ d2Val b + 1 ↔ Odd b := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, d2Val_even]
    constructor
    · intro h
      omega
    · rintro ⟨m, hm⟩
      omega
  · rw [d2Val_odd]
    exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ ⟨2 * k + 2, by ring⟩⟩

/-- For `p = 5` and `k = 1`, `d2Seq2 5 1 = 18` indexes the second-sequence multiple `55`, yet
`18 + 1 = 19` is not divisible by `3`. -/
theorem erratum_item4_mod3_counterexample_55 :
    d2Seq2 5 1 = 18 ∧ d2Val 18 = 55 ∧ ¬ 3 ∣ (d2Seq2 5 1 + 1) := by
  decide

/-- For `b = 3` (`p = 11`), `d2Start 3 = 40` indexes `121 = 11 ^ 2` in the second sequence, yet
`40 + 1 = 41` is not divisible by `3`. -/
theorem erratum_item4_mod3_counterexample_121 :
    d2Start 3 = 40 ∧ d2Val 40 = 121 ∧ ¬ 3 ∣ (d2Start 3 + 1) := by
  decide

/-- At `b = 3` (`p = 11`, `g = 40`), taking `g + f₂ = 55` yields `d2Val 55 = 167`, which is prime
and not divisible by `11`. -/
theorem erratum_item4_misclassified_eleven :
    d2Val (d2Start 3 + d2Step₂Nat (d2Val 3)) = 167 ∧ (167 : ℕ).Prime ∧ ¬ 11 ∣ 167 := by
  refine ⟨by decide, Nat.prime_def_le_sqrt.mpr ⟨by decide, fun m hm1 hm2 ↦ ?_⟩, by decide⟩
  have hm_le : m ≤ 12 := by
    have hsq : m ^ 2 ≤ 167 := Nat.le_sqrt'.mp hm2
    nlinarith
  interval_cases m <;> decide

/-- Symmetrically, for `b = 4` (`p = 13`), `d2Start 4 = 56` indexes `169 = 13 ^ 2` in the first
sequence, yet `56 + 1 = 57` is divisible by `3`. -/
theorem erratum_item4_mod3_counterexample_169 :
    d2Start 4 = 56 ∧ d2Val 56 = 169 ∧ 3 ∣ (d2Start 4 + 1) := by
  decide

/-- At `b = 4` (`p = 13`, `g = 56`), taking `g + f₃ = 65` yields `d2Val 65 = 197`, which is prime
and not divisible by `13`. -/
theorem erratum_item4_misclassified_thirteen :
    d2Val (d2Start 4 + d2Step₃Nat (d2Val 4)) = 197 ∧ (197 : ℕ).Prime ∧ ¬ 13 ∣ 197 := by
  refine ⟨by decide, Nat.prime_def_le_sqrt.mpr ⟨by decide, fun m hm1 hm2 ↦ ?_⟩, by decide⟩
  have hm_le : m ≤ 14 := by
    have hsq : m ^ 2 ≤ 197 := Nat.le_sqrt'.mp hm2
    nlinarith
  interval_cases m <;> decide

/-! ### Wheel-6 Outer-Loop Cutoff -/

/-- Real ceiling cutoff `⌈(√(2 * ⌊(3 * e + 1) / 2⌋ + 1) - 2) / 3⌉` for the outer sieve loop up
to wheel-6 index `e`. -/
@[expose]
noncomputable def d2CutoffReal (e : ℕ) : ℤ :=
  Int.ceil ((Real.sqrt (2 * (Int.floor (((3 : ℝ) * e + 1) / 2) : ℝ) + 1) - 2) / 3)

lemma d2CutoffReal_def (e : ℕ) :
    d2CutoffReal e =
      Int.ceil ((Real.sqrt (2 * (Int.floor (((3 : ℝ) * e + 1) / 2) : ℝ) + 1) - 2) / 3) := rfl

/-- The natural-number wheel-6 outer-loop cutoff `Nat.sqrt (d2Val e) / 3`. -/
@[expose]
def d2Cutoff (e : ℕ) : ℕ := Nat.sqrt (d2Val e) / 3

lemma d2Cutoff_def (e : ℕ) : d2Cutoff e = Nat.sqrt (d2Val e) / 3 := rfl

@[simp]
theorem d2Cutoff_zero : d2Cutoff 0 = 0 := rfl

/-- Exact natural-number quotient formula for `d2CutoffReal e` for all `e : ℕ`. -/
theorem d2CutoffReal_eq_nat_div (e : ℕ) :
    d2CutoffReal e = (((Nat.sqrt (d2Val e - 1) + 1) / 3 : ℕ) : ℤ) := by
  have hfloor : 2 * (Int.floor (((3 : ℝ) * e + 1) / 2) : ℝ) + 1 = (d2Val e : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) (d2Val_eq_intFloor e)
    push_cast at h
    linarith
  rw [d2CutoffReal_def, hfloor, Int.ceil_eq_iff]
  set q : ℕ := (Nat.sqrt (d2Val e - 1) + 1) / 3
  have hd_pos : 1 ≤ d2Val e := by
    simp only [d2Val_def]
    omega
  constructor
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · rw [hq]
      have hnonneg : 0 ≤ Real.sqrt (d2Val e : ℝ) := Real.sqrt_nonneg _
      push_cast
      linarith
    · have hq_le : 3 * q - 1 ≤ Nat.sqrt (d2Val e - 1) := by omega
      have hsq_le : (3 * q - 1) ^ 2 ≤ d2Val e - 1 :=
        (Nat.pow_le_pow_left hq_le 2).trans (Nat.sqrt_le' (d2Val e - 1))
      have hlt_nat : (3 * q - 1) ^ 2 < d2Val e := by omega
      have hlt_real : (((3 * q - 1 : ℕ) : ℝ)) ^ 2 < (d2Val e : ℝ) := by
        exact_mod_cast hlt_nat
      have hsub_cast : ((3 * q - 1 : ℕ) : ℝ) = 3 * (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hsub_cast] at hlt_real
      have hsqrt_lt : 3 * (q : ℝ) - 1 < Real.sqrt (d2Val e : ℝ) := by
        calc
          3 * (q : ℝ) - 1 = Real.sqrt ((3 * (q : ℝ) - 1) ^ 2) :=
            (Real.sqrt_sq (by have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq; linarith)).symm
          _ < Real.sqrt (d2Val e : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_real
      simp only [Int.cast_natCast]
      linarith
  · have hsqrt_le : Nat.sqrt (d2Val e - 1) + 1 ≤ 3 * q + 2 := by omega
    have hlt_succ : d2Val e - 1 < (Nat.sqrt (d2Val e - 1) + 1) ^ 2 :=
      Nat.lt_succ_sqrt' (d2Val e - 1)
    have hle_sq_nat : d2Val e ≤ (3 * q + 2) ^ 2 := by
      have hpow : (Nat.sqrt (d2Val e - 1) + 1) ^ 2 ≤ (3 * q + 2) ^ 2 :=
        Nat.pow_le_pow_left hsqrt_le 2
      omega
    have hle_sq_real : (d2Val e : ℝ) ≤ (3 * (q : ℝ) + 2) ^ 2 := by
      exact_mod_cast hle_sq_nat
    have hsqrt_le_real : Real.sqrt (d2Val e : ℝ) ≤ 3 * (q : ℝ) + 2 := by
      calc
        Real.sqrt (d2Val e : ℝ) ≤ Real.sqrt ((3 * (q : ℝ) + 2) ^ 2) :=
          Real.sqrt_le_sqrt hle_sq_real
        _ = 3 * (q : ℝ) + 2 := Real.sqrt_sq (by positivity)
    simp only [Int.cast_natCast]
    linarith

private lemma sqrt_le_sqrt_pred_add_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.sqrt m ≤ Nat.sqrt (m - 1) + 1 := by
  have hlt : m - 1 < (Nat.sqrt (m - 1) + 1) ^ 2 := Nat.lt_succ_sqrt' (m - 1)
  have hle : m ≤ (Nat.sqrt (m - 1) + 1) ^ 2 := by omega
  calc
    Nat.sqrt m ≤ Nat.sqrt ((Nat.sqrt (m - 1) + 1) ^ 2) := Nat.sqrt_le_sqrt hle
    _ = Nat.sqrt (m - 1) + 1 := by rw [sq, Nat.sqrt_eq]

/-- `(d2Cutoff e : ℤ)` never exceeds `d2CutoffReal e`. -/
theorem d2Cutoff_le_d2CutoffReal (e : ℕ) : (d2Cutoff e : ℤ) ≤ d2CutoffReal e := by
  rw [d2Cutoff_def, d2CutoffReal_eq_nat_div]
  have hd_pos : 1 ≤ d2Val e := by
    simp only [d2Val_def]
    omega
  exact Nat.cast_le.mpr (Nat.div_le_div_right (sqrt_le_sqrt_pred_add_one hd_pos))

/-- `d2CutoffReal e` exceeds `(d2Cutoff e : ℤ)` by at most `1`. -/
theorem d2CutoffReal_le_d2Cutoff_add_one (e : ℕ) : d2CutoffReal e ≤ (d2Cutoff e : ℤ) + 1 := by
  rw [d2Cutoff_def, d2CutoffReal_eq_nat_div]
  have hle : Nat.sqrt (d2Val e - 1) ≤ Nat.sqrt (d2Val e) := Nat.sqrt_le_sqrt (Nat.sub_le _ 1)
  exact_mod_cast (by omega : (Nat.sqrt (d2Val e - 1) + 1) / 3 ≤ Nat.sqrt (d2Val e) / 3 + 1)

/-- When `Nat.sqrt (d2Val e) % 3 ≠ 2`, `(d2Cutoff e : ℤ)` equals `d2CutoffReal e`. -/
theorem d2Cutoff_eq_d2CutoffReal_of_mod_three_ne_two {e : ℕ}
    (h : Nat.sqrt (d2Val e) % 3 ≠ 2) : (d2Cutoff e : ℤ) = d2CutoffReal e := by
  rw [d2Cutoff_def, d2CutoffReal_eq_nat_div]
  have hd_pos : 1 ≤ d2Val e := by
    simp only [d2Val_def]
    omega
  have h1 : Nat.sqrt (d2Val e) ≤ Nat.sqrt (d2Val e - 1) + 1 := sqrt_le_sqrt_pred_add_one hd_pos
  have h2 : Nat.sqrt (d2Val e - 1) ≤ Nat.sqrt (d2Val e) := Nat.sqrt_le_sqrt (Nat.sub_le _ 1)
  exact_mod_cast (by omega : Nat.sqrt (d2Val e) / 3 = (Nat.sqrt (d2Val e - 1) + 1) / 3)

@[simp]
theorem d2Cutoff_d2Start (k : ℕ) : d2Cutoff (d2Start k) = k := by
  rw [d2Cutoff_def, d2Val_d2Start, sq, Nat.sqrt_eq, ← d2IdxNat_def, d2IdxNat_d2Val]

@[simp]
theorem d2CutoffReal_d2Start (k : ℕ) : d2CutoffReal (d2Start k) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [d2Start_zero, d2CutoffReal_eq_nat_div]
  · rw [d2CutoffReal_eq_nat_div, d2Val_d2Start]
    have hp5 : 5 ≤ d2Val k := d2Val_ge_five_of_pos hk
    have hpos_sq : 1 ≤ (d2Val k) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hsqrt : Nat.sqrt ((d2Val k) ^ 2 - 1) = d2Val k - 1 := by
      refine le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr ?_)) (Nat.le_sqrt'.mpr ?_)
      · rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      · have hsq : (d2Val k - 1) ^ 2 + 2 * d2Val k = (d2Val k) ^ 2 + 1 := by
          zify [show 1 ≤ d2Val k by omega]
          ring
        omega
    rw [hsqrt, Nat.sub_add_cancel (by omega), ← d2IdxNat_def, d2IdxNat_d2Val]

/-- Natural-number evaluation `(Nat.sqrt (d2Val e - 1) + 1) / 3` of Eq. (4.9)'s ceiling cutoff
`d2CutoffReal e`. -/
@[expose]
def d2CutoffPaper (e : ℕ) : ℕ := (Nat.sqrt (d2Val e - 1) + 1) / 3

lemma d2CutoffPaper_def (e : ℕ) : d2CutoffPaper e = (Nat.sqrt (d2Val e - 1) + 1) / 3 := rfl

@[simp]
theorem d2CutoffPaper_zero : d2CutoffPaper 0 = 0 := rfl

/-- `d2CutoffPaper e` agrees with Eq. (4.9)'s real ceiling cutoff `d2CutoffReal e` for all
`e : ℕ`. -/
theorem d2CutoffPaper_eq_d2CutoffReal (e : ℕ) : (d2CutoffPaper e : ℤ) = d2CutoffReal e :=
  (d2CutoffReal_eq_nat_div e).symm

/-- `d2Cutoff e` never exceeds `d2CutoffPaper e`. -/
theorem d2Cutoff_le_d2CutoffPaper (e : ℕ) : d2Cutoff e ≤ d2CutoffPaper e := by
  have h := d2Cutoff_le_d2CutoffReal e
  rw [← d2CutoffPaper_eq_d2CutoffReal] at h
  exact_mod_cast h

/-- `d2CutoffPaper e` exceeds `d2Cutoff e` by at most `1`. -/
theorem d2CutoffPaper_le_d2Cutoff_add_one (e : ℕ) : d2CutoffPaper e ≤ d2Cutoff e + 1 := by
  have h := d2CutoffReal_le_d2Cutoff_add_one e
  rw [← d2CutoffPaper_eq_d2CutoffReal] at h
  exact_mod_cast h

@[simp]
theorem d2CutoffPaper_d2Start (k : ℕ) : d2CutoffPaper (d2Start k) = k := by
  have h := d2CutoffReal_d2Start k
  rw [← d2CutoffPaper_eq_d2CutoffReal] at h
  exact_mod_cast h

/-- `d2CutoffPaper` is monotone. -/
theorem d2CutoffPaper_mono : Monotone d2CutoffPaper := by
  intro a b hab
  simp only [d2CutoffPaper_def]
  exact Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.sqrt_le_sqrt (Nat.sub_le_sub_right (d2Val_strictMono.monotone hab) 1)) 1)

/-- At `e = 1` (`d2Val 1 = 5`), `d2Cutoff 1 = 0` while `d2CutoffReal 1 = 1` because `√5 > 2`. -/
theorem d2Cutoff_one_ne_d2CutoffReal_one : d2Cutoff 1 = 0 ∧ d2CutoffReal 1 = 1 := by
  have hd1 : d2Val 1 = 5 := rfl
  have hsqrt5 : Nat.sqrt 5 = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt'.mpr (by decide))
  have hsqrt4 : Nat.sqrt 4 = 2 := by
    change Nat.sqrt (2 * 2) = 2
    exact Nat.sqrt_eq 2
  refine ⟨?_, ?_⟩
  · rw [d2Cutoff_def, hd1, hsqrt5]
  · rw [d2CutoffReal_eq_nat_div, hd1]
    simp [hsqrt4]

/-- `d2Cutoff` is monotone. -/
theorem d2Cutoff_mono : Monotone d2Cutoff := by
  intro a b hab
  simp only [d2Cutoff_def]
  exact Nat.div_le_div_right (Nat.sqrt_le_sqrt (d2Val_strictMono.monotone hab))

private lemma three_mul_lt_d2Val (n : ℕ) : 3 * n < d2Val n := by
  simp only [d2Val_def]
  omega

private lemma d2Val_le_three_mul_add_two (n : ℕ) : d2Val n ≤ 3 * n + 2 := by
  simp only [d2Val_def]
  omega

/-- If `(d2Val n₁) ^ 2 ≤ d2Val e`, then `n₁ ≤ d2Cutoff e`. -/
theorem le_d2Cutoff_of_sq_le {n₁ e : ℕ} (h : (d2Val n₁) ^ 2 ≤ d2Val e) : n₁ ≤ d2Cutoff e := by
  have hsqrt : d2Val n₁ ≤ Nat.sqrt (d2Val e) := Nat.le_sqrt'.mpr h
  have hlt : 3 * n₁ < d2Val n₁ := three_mul_lt_d2Val n₁
  rw [d2Cutoff_def]
  omega

/-- If `(d2Val n₁) ^ 2 ≤ d2Val e`, then `n₁ ≤ d2CutoffPaper e`. -/
theorem le_d2CutoffPaper_of_sq_le {n₁ e : ℕ} (h : (d2Val n₁) ^ 2 ≤ d2Val e) :
    n₁ ≤ d2CutoffPaper e :=
  (le_d2Cutoff_of_sq_le h).trans (d2Cutoff_le_d2CutoffPaper e)

/-- If `(d2Val n₁) ^ 2 ≤ d2Val e`, then `(n₁ : ℤ) ≤ d2CutoffReal e`. -/
theorem le_d2CutoffReal_of_sq_le {n₁ e : ℕ} (h : (d2Val n₁) ^ 2 ≤ d2Val e) :
    (n₁ : ℤ) ≤ d2CutoffReal e :=
  (Nat.cast_le.mpr (le_d2Cutoff_of_sq_le h)).trans (d2Cutoff_le_d2CutoffReal e)

/-- If `(d2Val n₁) ^ 2 ≤ N` with `1 ≤ N`, then `n₁ ≤ d2Cutoff (d2MaxIdx N)`. -/
theorem le_d2Cutoff_d2MaxIdx_of_sq_le {n₁ N : ℕ} (hN : 1 ≤ N) (h : (d2Val n₁) ^ 2 ≤ N) :
    n₁ ≤ d2Cutoff (d2MaxIdx N) := by
  have hstart : d2Start n₁ ≤ d2MaxIdx N := by
    apply (d2Val_le_iff_le_d2MaxIdx hN).mp
    rwa [d2Val_d2Start]
  have hval : (d2Val n₁) ^ 2 ≤ d2Val (d2MaxIdx N) := by
    rw [← d2Val_d2Start n₁]
    exact d2Val_strictMono.monotone hstart
  exact le_d2Cutoff_of_sq_le hval

/-- If `(d2Val n₁) ^ 2 ≤ N` with `1 ≤ N`, then `n₁ ≤ d2CutoffPaper (d2MaxIdx N)`. -/
theorem le_d2CutoffPaper_d2MaxIdx_of_sq_le {n₁ N : ℕ} (hN : 1 ≤ N) (h : (d2Val n₁) ^ 2 ≤ N) :
    n₁ ≤ d2CutoffPaper (d2MaxIdx N) :=
  (le_d2Cutoff_d2MaxIdx_of_sq_le hN h).trans (d2Cutoff_le_d2CutoffPaper (d2MaxIdx N))

/-- `d2Cutoff e` never exceeds `e`. -/
theorem d2Cutoff_le_self (e : ℕ) : d2Cutoff e ≤ e := by
  rw [d2Cutoff_def]
  have hsq : (3 * e + 3) ^ 2 = 9 * e ^ 2 + 18 * e + 9 := by ring
  have hlt : d2Val e < (3 * e + 3) ^ 2 := by
    have hle : d2Val e ≤ 3 * e + 2 := d2Val_le_three_mul_add_two e
    omega
  have hsqrt : Nat.sqrt (d2Val e) < 3 * e + 3 := Nat.sqrt_lt'.mpr hlt
  omega

/-- `d2CutoffPaper e` never exceeds `e`. -/
theorem d2CutoffPaper_le_self (e : ℕ) : d2CutoffPaper e ≤ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · rw [d2CutoffPaper_def]
    have hle : d2Val e ≤ 3 * e + 2 := d2Val_le_three_mul_add_two e
    have hlt : d2Val e - 1 < (3 * e) ^ 2 := by
      have h9 : 3 * e + 1 < 9 * e ^ 2 := by nlinarith
      have hsq : (3 * e) ^ 2 = 9 * e ^ 2 := by ring
      omega
    have hsqrt : Nat.sqrt (d2Val e - 1) < 3 * e := Nat.sqrt_lt'.mpr hlt
    omega

/-- `d2Val (d2Cutoff e)` is bounded above by `Nat.sqrt (d2Val e) + 2`. -/
theorem d2Val_d2Cutoff_le_sqrt_add_two (e : ℕ) :
    d2Val (d2Cutoff e) ≤ Nat.sqrt (d2Val e) + 2 := by
  rw [d2Cutoff_def]
  exact (d2Val_le_three_mul_add_two (Nat.sqrt (d2Val e) / 3)).trans (by omega)

/-- Any index `n₁ > d2Cutoff e` has `d2Start n₁ > e`, so its multiples lie strictly above `e`. -/
theorem lt_d2Start_of_d2Cutoff_lt {n₁ e : ℕ} (h : d2Cutoff e < n₁) : e < d2Start n₁ := by
  rw [d2Cutoff_def] at h
  have hlt1 : Nat.sqrt (d2Val e) < 3 * n₁ := by omega
  have hlt2 : Nat.sqrt (d2Val e) < d2Val n₁ := hlt1.trans (three_mul_lt_d2Val n₁)
  have hsq : d2Val e < (d2Val n₁) ^ 2 := by
    by_contra hle
    push Not at hle
    exact (Nat.le_sqrt'.mpr hle).not_gt hlt2
  rw [← d2Val_d2Start n₁] at hsq
  exact d2Val_strictMono.lt_iff_lt.mp hsq

end Papers.arxiv_2102_06653

end
