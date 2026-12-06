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

public import Papers.arxiv_2102_06653.FirstSieve

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Proof and Development of the Sieve of Sundaram (DSOS)

This module formalizes Section 3 of the paper: the algebraic equivalence between the Sieve of
Sundaram and the first development of the Sieve of Eratosthenes (`D1SOE`), the resulting proof
that the Sieve of Sundaram generates `Nat.primesLE N`, the improved prime-only / square-root
bounded Sieve of Sundaram (`DSOS`), and the counterexamples at `N = 9` and `N = 25` for the
misstated `- 1` constant in Eq. (3.6).

## Main declarations

- `sundaramIdx`, `sundaramIdx_eq_add_mul`, `sundaramIdx_diag`, `sundaramIdx_add`,
  `oddVal_sundaramIdx`: the Sieve of Sundaram index expression `i + j + 2 * i * j` and its exact
  identification with `d1Start i + (j - i) * oddVal i`.
- `sosEliminated`, `sosEliminated_iff_d1EliminatedAll`, `sosEliminated_iff_d1Eliminated`,
  `sosSetPrimes`, `sosSetPrimes_eq_d1SetPrimes`, `sosSetPrimes_eq_primesLE`:
  proof of the classical Sieve of Sundaram via exact correspondence with `D1SOE`.
- `dsosCutoffPaperReal`, `erratum_dsosCutoffPaper_nine`,
  `erratum_dsosCutoffPaper_twenty_five`:
  evaluation of the paper's Eq. (3.6) cutoff `⌊√(2q' + 1) / 2 - 1⌋` at `N = 9` and `N = 25`,
  showing that `9` and `25` escape elimination unless `- 1` is corrected to `- 1 / 2` as in
  Eq. (2.5) and the C++ implementation.
- `dsosEliminated`, `dsosEliminated_iff_d1Eliminated`, `dsosSetPrimes`,
  `dsosSetPrimes_eq_primesLE`, `dsosArray`, `dsosArray_eq_d1soeArray`,
  `getElem_dsosArray_eq_false_iff`, `dsosPrimes`, `dsosPrimes_eq_primesLE`:
  set-theoretic and executable array-based `DSOS` algorithm with the repaired cutoff `d1Cutoff`.

## Source correspondence

- Section 3 (`Proof and development of sieve of Sundaram (DSOS)`):
  - Eqs. (3.1)–(3.3) (`i + j + 2ij = y`, `i + (2i + 1)j = y`, `u = 2i + 1`):
    `sundaramIdx`, `sundaramIdx_eq_add_mul`, `sundaramIdx_eq_add_oddVal_mul`,
    `oddVal_sundaramIdx`.
  - Eq. (3.4) (`2(i^2 + i) = y` at `i = j`): `sundaramIdx_diag`, `sundaramIdx_add`.
  - Eq. (3.5) (`l = \lfloor (N - 1)/2 \rfloor`) and proof of Sieve of Sundaram:
    `sosEliminated`, `sosEliminated_iff_d1Eliminated`, `sosSetPrimes`,
    `sosSetPrimes_eq_d1SetPrimes`, `sosSetPrimes_eq_primesLE`.
  - Eq. (3.6) (`k' = \lfloor \sqrt{2q' + 1}/2 - 1 \rfloor`):
    `dsosCutoffPaperReal`, `erratum_dsosCutoffPaper_nine`,
    `erratum_dsosCutoffPaper_twenty_five`.
  - C++ `DSOS` algorithm (lines 267–287): `dsosEliminated`, `dsosSetPrimes`, `dsosArray`,
    `dsosArray_eq_d1soeArray`, `dsosPrimes`, `dsosPrimes_eq_primesLE`.

## Formalization Notes

- **Erratum 1** (Section 3, Eq. (3.6)): Eq. (3.6) writes
  `k' = ⌊√(2q' + 1) / 2 - 1⌋` instead of Eq. (2.5)'s `⌊√(2q + 1) / 2 - 1 / 2⌋` (whereas the
  author's own C++ code in `DSOS` uses `- 0.5`). Whenever `N = p ^ 2` is the square of an odd
  prime `p = 2r + 1`, `q' = d1Limit N = d1Start r` gives
  `⌊√(2q' + 1) / 2 - 1⌋ = r - 1 < r`, stopping one step too early and leaving `p ^ 2`
  uneliminated. In particular, at `N = 9` (`q' = 4`) the cutoff is `0` and `9` is output as prime
  (`erratum_dsosCutoffPaper_nine`), and at `N = 25` (`q' = 12`) the cutoff is `1` and `25` is
  output as prime (`erratum_dsosCutoffPaper_twenty_five`). Using `d1Cutoff` (`- 1 / 2`)
  recovers `Nat.primesLE N` (`dsosPrimes_eq_primesLE`).
-/

public section

namespace Papers.arxiv_2102_06653

/-! ### Sundaram Index Formula and Correspondence with D1SOE -/

/-- The Sieve of Sundaram index formula `i + j + 2 * i * j`. -/
@[expose]
def sundaramIdx (i j : ℕ) : ℕ := i + j + 2 * i * j

lemma sundaramIdx_def (i j : ℕ) : sundaramIdx i j = i + j + 2 * i * j := rfl

@[simp]
theorem sundaramIdx_zero_left (j : ℕ) : sundaramIdx 0 j = j := by
  simp [sundaramIdx_def]

@[simp]
theorem sundaramIdx_zero_right (i : ℕ) : sundaramIdx i 0 = i := by
  simp [sundaramIdx_def]

/-- Symmetry `sundaramIdx i j = sundaramIdx j i`. -/
theorem sundaramIdx_comm (i j : ℕ) : sundaramIdx i j = sundaramIdx j i := by
  simp only [sundaramIdx_def]
  ring

/-- Factorization `i + j + 2 * i * j = i + (2 * i + 1) * j`. -/
theorem sundaramIdx_eq_add_mul (i j : ℕ) : sundaramIdx i j = i + (2 * i + 1) * j := by
  simp only [sundaramIdx_def]
  ring

/-- Rewriting `sundaramIdx` via `oddVal i = 2 * i + 1`. -/
theorem sundaramIdx_eq_add_oddVal_mul (i j : ℕ) : sundaramIdx i j = i + oddVal i * j := by
  rw [sundaramIdx_eq_add_mul, oddVal_def]

/-- Diagonal evaluation `sundaramIdx i i = d1Start i`. -/
theorem sundaramIdx_diag (i : ℕ) : sundaramIdx i i = d1Start i := by
  simp only [sundaramIdx_def, d1Start_def]
  ring

/-- Exact step correspondence `sundaramIdx i (i + t) = d1Start i + t * oddVal i`. -/
theorem sundaramIdx_add (i t : ℕ) : sundaramIdx i (i + t) = d1Start i + t * oddVal i := by
  simp only [sundaramIdx_def, d1Start_def, oddVal_def]
  ring

/-- `oddVal (sundaramIdx i j)` equals `oddVal i * oddVal j`. -/
theorem oddVal_sundaramIdx (i j : ℕ) : oddVal (sundaramIdx i j) = oddVal i * oddVal j := by
  rw [sundaramIdx_def, oddVal_mul_oddVal]

/-- For `1 ≤ i` and `1 ≤ j`, `oddVal (sundaramIdx i j)` is composite. -/
theorem not_prime_oddVal_sundaramIdx {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ¬ (oddVal (sundaramIdx i j)).Prime := by
  rw [oddVal_sundaramIdx]
  have hi3 : 3 ≤ oddVal i := oddVal_ge_three_of_pos hi
  have hj3 : 3 ≤ oddVal j := oddVal_ge_three_of_pos hj
  exact Nat.not_prime_mul (by omega) (by omega)

/-! ### Classical Sieve of Sundaram and Proof via D1SOE -/

/-- Index `y` is eliminated in the classical Sieve of Sundaram if `y = i + j + 2 * i * j` for
some integers `1 ≤ i ≤ j`. -/
@[expose]
def sosEliminated (y : ℕ) : Prop :=
  ∃ i j, 1 ≤ i ∧ i ≤ j ∧ sundaramIdx i j = y

lemma sosEliminated_def (y : ℕ) :
    sosEliminated y ↔ ∃ i j, 1 ≤ i ∧ i ≤ j ∧ sundaramIdx i j = y := Iff.rfl

/-- Bounded decidable characterization of `sosEliminated y`. -/
theorem sosEliminated_iff_bounded (y : ℕ) :
    sosEliminated y ↔
      ∃ i < y + 1, 1 ≤ i ∧ d1Start i ≤ y ∧ (y - d1Start i) % oddVal i = 0 := by
  rw [sosEliminated_def]
  constructor
  · rintro ⟨i, j, hi1, hij, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, (Nat.add_sub_cancel' hij).symm⟩
    rw [sundaramIdx_add]
    have hle : d1Start i ≤ d1Start i + t * oddVal i := Nat.le_add_right _ _
    have hilt : i < d1Start i + t * oddVal i + 1 := by
      rw [d1Start_def]
      nlinarith
    refine ⟨i, hilt, hi1, hle, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_mod_left t (oddVal i)
  · rintro ⟨i, _, hi1, hle, hmod⟩
    let t := (y - d1Start i) / oddVal i
    refine ⟨i, i + t, hi1, Nat.le_add_right i t, ?_⟩
    rw [sundaramIdx_add]
    have hdiv : oddVal i ∣ y - d1Start i := Nat.dvd_of_mod_eq_zero hmod
    rw [Nat.div_mul_cancel hdiv, Nat.add_sub_of_le hle]

instance (y : ℕ) : Decidable (sosEliminated y) :=
  decidable_of_iff _ (sosEliminated_iff_bounded y).symm

/-- On indices `y ≤ l`, classical Sundaram elimination `sosEliminated y` is equivalent to
all-odd D1SOE elimination `d1EliminatedAll l y`. -/
theorem sosEliminated_iff_d1EliminatedAll {l y : ℕ} (hy : y ≤ l) :
    sosEliminated y ↔ d1EliminatedAll l y := by
  rw [sosEliminated_def, d1EliminatedAll_def]
  constructor
  · rintro ⟨i, j, hi1, hij, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, (Nat.add_sub_cancel' hij).symm⟩
    rw [sundaramIdx_add] at hy ⊢
    have hstart : d1Start i ≤ l := le_trans (Nat.le_add_right _ _) hy
    exact ⟨i, hi1, d1Start_le_iff_le_d1Cutoff.mp hstart, t, rfl⟩
  · rintro ⟨i, hi1, _, t, rfl⟩
    exact ⟨i, i + t, hi1, Nat.le_add_right i t, sundaramIdx_add i t⟩

/-- Exact match between the classical Sieve of Sundaram and prime-only `D1SOE` on `y ≤ l`. -/
theorem sosEliminated_iff_d1Eliminated {l y : ℕ} (hy : y ≤ l) :
    sosEliminated y ↔ d1Eliminated l y :=
  (sosEliminated_iff_d1EliminatedAll hy).trans (d1EliminatedAll_iff_d1Eliminated l y)

/-- The classical Sieve of Sundaram prime finset up to `N`. -/
@[expose]
def sosSetPrimes (N : ℕ) : Finset ℕ :=
  (if 2 ≤ N then {2} else ∅) ∪
    ((Finset.Icc 1 (d1Limit N)).filter fun y ↦ ¬ sosEliminated y).image oddVal

lemma sosSetPrimes_def (N : ℕ) :
    sosSetPrimes N =
      (if 2 ≤ N then {2} else ∅) ∪
        ((Finset.Icc 1 (d1Limit N)).filter fun y ↦ ¬ sosEliminated y).image oddVal := rfl

@[simp]
theorem mem_sosSetPrimes {N p : ℕ} :
    p ∈ sosSetPrimes N ↔
      (2 ≤ N ∧ p = 2) ∨
        ∃ y, 1 ≤ y ∧ y ≤ d1Limit N ∧ ¬ sosEliminated y ∧ oddVal y = p := by
  rw [sosSetPrimes_def, Finset.mem_union]
  apply or_congr
  · split_ifs with h <;> simp [h]
  · simp [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The classical Sieve of Sundaram produces the exact same finset as `D1SOE`. -/
theorem sosSetPrimes_eq_d1SetPrimes (N : ℕ) : sosSetPrimes N = d1SetPrimes N := by
  ext p
  rw [mem_sosSetPrimes, mem_d1SetPrimes]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨y, hy1, hy, hnot, rfl⟩
    exact ⟨y, hy1, hy, mt (sosEliminated_iff_d1Eliminated hy).mpr hnot, rfl⟩
  · rintro ⟨y, hy1, hy, hnot, rfl⟩
    exact ⟨y, hy1, hy, mt (sosEliminated_iff_d1Eliminated hy).mp hnot, rfl⟩

/-- Proof of the classical Sieve of Sundaram: `sosSetPrimes N = Nat.primesLE N`. -/
theorem sosSetPrimes_eq_primesLE (N : ℕ) : sosSetPrimes N = Nat.primesLE N := by
  rw [sosSetPrimes_eq_d1SetPrimes, d1SetPrimes_eq_primesLE]

/-! ### Erratum 1: Outer-Loop Cutoff in Eq. (3.6) -/

/-- Real floor cutoff `⌊√(2q' + 1) / 2 - 1⌋` with the `- 1` constant offset. -/
@[expose]
noncomputable def dsosCutoffPaperReal (q : ℕ) : ℤ :=
  Int.floor (Real.sqrt (2 * (q : ℝ) + 1) / 2 - 1)

lemma dsosCutoffPaperReal_def (q : ℕ) :
    dsosCutoffPaperReal q = Int.floor (Real.sqrt (2 * (q : ℝ) + 1) / 2 - 1) := rfl

/-- At the square index `q = d1Start r` (`r ≥ 1`), `dsosCutoffPaperReal q` evaluates to
`r - 1`, stopping one index short of `r`. -/
theorem dsosCutoffPaperReal_d1Start {r : ℕ} (hr : 1 ≤ r) :
    dsosCutoffPaperReal (d1Start r) = (r : ℤ) - 1 := by
  rw [dsosCutoffPaperReal_def, Int.floor_eq_iff]
  have hsq : 2 * ((d1Start r : ℕ) : ℝ) + 1 = (2 * (r : ℝ) + 1) ^ 2 := by
    simp only [d1Start_def]
    push_cast
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  have hr_cast : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  push_cast
  constructor <;> linarith

/-- At `N = 9` (`q' = d1Limit 9 = 4`), `dsosCutoffPaperReal 4 = 0`, so no index `i ≥ 1` lies in
`1 ≤ i ≤ 0` and `y = 4` (`oddVal 4 = 9`) escapes elimination. -/
theorem erratum_dsosCutoffPaper_nine :
    dsosCutoffPaperReal (d1Limit 9) = 0 ∧ oddVal 4 = 9 ∧ ¬ (9 : ℕ).Prime ∧
      ¬ ∃ i : ℕ, 1 ≤ i ∧ (i : ℤ) ≤ dsosCutoffPaperReal (d1Limit 9) ∧
        ∃ j, i ≤ j ∧ sundaramIdx i j = 4 := by
  have hlim : d1Limit 9 = d1Start 1 := rfl
  rw [hlim, dsosCutoffPaperReal_d1Start (le_refl 1)]
  refine ⟨by norm_num, rfl, by norm_num, ?_⟩
  rintro ⟨i, hi1, hi0, _⟩
  omega

/-- At `N = 25` (`q' = d1Limit 25 = 12`), `dsosCutoffPaperReal 12 = 1`, so only `i = 1`
(`oddVal 1 = 3`) is sieved and `y = 12` (`oddVal 12 = 25`) escapes elimination. -/
theorem erratum_dsosCutoffPaper_twenty_five :
    dsosCutoffPaperReal (d1Limit 25) = 1 ∧
      oddVal 12 = 25 ∧ ¬ (25 : ℕ).Prime ∧ ¬ 3 ∣ 25 ∧
      ¬ ∃ i : ℕ, 1 ≤ i ∧ (i : ℤ) ≤ dsosCutoffPaperReal (d1Limit 25) ∧
        ∃ j, i ≤ j ∧ sundaramIdx i j = 12 := by
  have hlim : d1Limit 25 = d1Start 2 := rfl
  rw [hlim, dsosCutoffPaperReal_d1Start (by decide)]
  refine ⟨by norm_num, rfl, by norm_num, by decide, ?_⟩
  rintro ⟨i, hi1, hi1', j, _, hij⟩
  have hi_eq : i = 1 := by omega
  subst hi_eq
  rw [sundaramIdx_def] at hij
  omega

/-! ### Developed Sieve of Sundaram (DSOS) -/

/-- Index `y` is eliminated in the developed Sieve of Sundaram (`DSOS`) if `y = sundaramIdx i j`
for some prime index `1 ≤ i ≤ d1Cutoff q` and `j ≥ i`. -/
@[expose]
def dsosEliminated (q y : ℕ) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ d1Cutoff q ∧ (oddVal i).Prime ∧ ∃ j, i ≤ j ∧ sundaramIdx i j = y

lemma dsosEliminated_def (q y : ℕ) :
    dsosEliminated q y ↔
      ∃ i, 1 ≤ i ∧ i ≤ d1Cutoff q ∧ (oddVal i).Prime ∧ ∃ j, i ≤ j ∧ sundaramIdx i j = y :=
  Iff.rfl

/-- `dsosEliminated q y` is equivalent to `d1Eliminated q y`. -/
theorem dsosEliminated_iff_d1Eliminated (q y : ℕ) :
    dsosEliminated q y ↔ d1Eliminated q y := by
  rw [dsosEliminated_def, d1Eliminated_def]
  constructor
  · rintro ⟨i, hi1, hiq, hip, j, hij, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, (Nat.add_sub_cancel' hij).symm⟩
    exact ⟨i, hi1, hiq, hip, t, sundaramIdx_add i t⟩
  · rintro ⟨i, hi1, hiq, hip, t, rfl⟩
    exact ⟨i, hi1, hiq, hip, i + t, Nat.le_add_right i t, sundaramIdx_add i t⟩

instance (q y : ℕ) : Decidable (dsosEliminated q y) :=
  decidable_of_iff _ (dsosEliminated_iff_d1Eliminated q y).symm

/-- The set-theoretic `DSOS` prime finset up to `N`. -/
@[expose]
def dsosSetPrimes (N : ℕ) : Finset ℕ :=
  (if 2 ≤ N then {2} else ∅) ∪
    ((Finset.Icc 1 (d1Limit N)).filter fun y ↦ ¬ dsosEliminated (d1Limit N) y).image oddVal

lemma dsosSetPrimes_def (N : ℕ) :
    dsosSetPrimes N =
      (if 2 ≤ N then {2} else ∅) ∪
        ((Finset.Icc 1 (d1Limit N)).filter fun y ↦ ¬ dsosEliminated (d1Limit N) y).image oddVal :=
  rfl

@[simp]
theorem mem_dsosSetPrimes {N p : ℕ} :
    p ∈ dsosSetPrimes N ↔
      (2 ≤ N ∧ p = 2) ∨
        ∃ y, 1 ≤ y ∧ y ≤ d1Limit N ∧ ¬ dsosEliminated (d1Limit N) y ∧ oddVal y = p := by
  rw [dsosSetPrimes_def, Finset.mem_union]
  apply or_congr
  · split_ifs with h <;> simp [h]
  · simp [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The set-theoretic `DSOS` sieve equals `Nat.primesLE N`. -/
theorem dsosSetPrimes_eq_primesLE (N : ℕ) : dsosSetPrimes N = Nat.primesLE N := by
  have heq : dsosSetPrimes N = d1SetPrimes N := by
    ext p
    rw [mem_dsosSetPrimes, mem_d1SetPrimes]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨y, hy1, hy, hnot, rfl⟩
      exact ⟨y, hy1, hy, mt (dsosEliminated_iff_d1Eliminated (d1Limit N) y).mpr hnot, rfl⟩
    · rintro ⟨y, hy1, hy, hnot, rfl⟩
      exact ⟨y, hy1, hy, mt (dsosEliminated_iff_d1Eliminated (d1Limit N) y).mp hnot, rfl⟩
  rw [heq, d1SetPrimes_eq_primesLE]

/-- Executable boolean array for `DSOS` on `{0, ..., n_m}` using the repaired cutoff `d1Cutoff n_m`,
marking `sundaramIdx i (i + t)` for `1 ≤ i ≤ d1Cutoff n_m` when `array[i] = false`. -/
@[expose]
def dsosArray (n_m : ℕ) : Array Bool :=
  let init := Array.replicate (n_m + 1) false
  (List.range (d1Cutoff n_m + 1)).foldl
    (fun a i ↦
      if 1 ≤ i ∧ !a.getD i true then
        (List.range ((n_m - d1Start i) / oddVal i + 1)).foldl
          (fun b t ↦ b.setIfInBounds (sundaramIdx i (i + t)) true) a
      else a)
    init

lemma dsosArray_def (n_m : ℕ) :
    dsosArray n_m =
      let init := Array.replicate (n_m + 1) false
      (List.range (d1Cutoff n_m + 1)).foldl
        (fun a i ↦
          if 1 ≤ i ∧ !a.getD i true then
            (List.range ((n_m - d1Start i) / oddVal i + 1)).foldl
              (fun b t ↦ b.setIfInBounds (sundaramIdx i (i + t)) true) a
          else a)
        init := rfl

/-- `dsosArray n_m` coincides identically with `d1soeArray n_m`. -/
theorem dsosArray_eq_d1soeArray (n_m : ℕ) : dsosArray n_m = d1soeArray n_m := by
  simp only [dsosArray_def, d1soeArray_def, sundaramIdx_add]

@[simp]
theorem dsosArray_size (n_m : ℕ) : (dsosArray n_m).size = n_m + 1 := by
  rw [dsosArray_eq_d1soeArray, d1soeArray_size]

/-- For every `1 ≤ i ≤ n_m`, entry `i` of `dsosArray n_m` is `false` if and only if `oddVal i`
is prime. -/
theorem getElem_dsosArray_eq_false_iff {n_m i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ n_m) :
    (dsosArray n_m)[i]'(by rw [dsosArray_size]; omega) = false ↔ (oddVal i).Prime := by
  simp only [dsosArray_eq_d1soeArray]
  exact getElem_d1soeArray_eq_false_iff hi1 hi

/-- The finset of primes up to `N` extracted from `dsosArray (d1Limit N)`. -/
@[expose]
def dsosPrimes (N : ℕ) : Finset ℕ :=
  (if 2 ≤ N then {2} else ∅) ∪
    ((Finset.Icc 1 (d1Limit N)).filter fun i ↦ !(dsosArray (d1Limit N)).getD i true).image oddVal

lemma dsosPrimes_def (N : ℕ) :
    dsosPrimes N =
      (if 2 ≤ N then {2} else ∅) ∪
        ((Finset.Icc 1 (d1Limit N)).filter fun i ↦
          !(dsosArray (d1Limit N)).getD i true).image oddVal := rfl

/-- `dsosPrimes N` coincides identically with `d1soePrimes N`. -/
theorem dsosPrimes_eq_d1soePrimes (N : ℕ) : dsosPrimes N = d1soePrimes N := by
  simp only [dsosPrimes_def, d1soePrimes_def, dsosArray_eq_d1soeArray]

/-- The executable array-based `DSOS` sieve equals `Nat.primesLE N`. -/
theorem dsosPrimes_eq_primesLE (N : ℕ) : dsosPrimes N = Nat.primesLE N := by
  rw [dsosPrimes_eq_d1soePrimes, d1soePrimes_eq_primesLE]

end Papers.arxiv_2102_06653

end
