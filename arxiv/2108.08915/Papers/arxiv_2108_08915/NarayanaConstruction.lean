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

public import Papers.arxiv_2108_08915.Defs

import Mathlib.Tactic.Ring

/-!
# Narayana Square Constructions (Chadya–Chadaka and Algorithm 3.1)

This module formalizes both constructions of `n × n` Narayana magic squares from Sections 1
and 3 of Maya Mohsin Ahmed, *Namaste Franklin, from the magic squares of Narayana Pandita*,
`arXiv:2108.08915v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_08915.mulapanktiArray`, `Papers.arxiv_2108_08915.ganapanktiArray`:
  the two-row `2 × (n / 2)` Mulapankti and Ganapankti arrays from Section 1.
- `Papers.arxiv_2108_08915.narayanaChadya`, `Papers.arxiv_2108_08915.narayanaChadaka`,
  `Papers.arxiv_2108_08915.narayanaFlippedChadaka`, `Papers.arxiv_2108_08915.narayanaSquare`:
  Narayana Pandita's original Chadya, Chadaka, vertically flipped Chadaka, and their entrywise
  sum (`narayanaSquare n = narayanaChadya n + narayanaFlippedChadaka n`).
- `Papers.arxiv_2108_08915.narayanaHalfEntry`, `Papers.arxiv_2108_08915.narayanaPartial`,
  `Papers.arxiv_2108_08915.narayanaSquareAlgo1`: the two-step `N - i` construction of
  Algorithm 3.1 (``).
- `Papers.arxiv_2108_08915.narayanaSquareAlgo1_eq_narayanaSquare`: proof that Algorithm 3.1
  constructs the exact same matrix as the Chadya–Chadaka method for `n = 2 ^ r` (`3 ≤ r`).
- `Papers.arxiv_2108_08915.narayanaSquare_entry_bounds`,
  `Papers.arxiv_2108_08915.narayanaSquare_isEntryBijection`: entry range `{1, ..., n ^ 2}` and
  entry bijectivity (`IsEntryBijection`) of `narayanaSquare n`.

## Source correspondence

- `franklinconstruct.tex` (`arXiv:2108.08915v1`), Section 1
  (``): Mulapankti and Ganapankti sequences and arrays, Chadya, Chadaka,
  Flipped Chadaka, and Examples 1.1–1.2 (``,
  ``).
- `franklinconstruct.tex` (`arXiv:2108.08915v1`), Section 3
  (``): Algorithm 3.1 (``), Step 2
  (``), and the equivalence between the `N - i` and Chadya–Chadaka
  constructions.
-/

public section

namespace Papers.arxiv_2108_08915

/-! ### Mulapankti and Ganapankti Arrays and Chadya–Chadaka Construction -/

section ChadyaChadaka

/-- The two-row `2 × (n / 2)` Mulapankti array formed by folding `1, ..., n` in half:
row `0` is `1, 2, ..., n / 2` and row `1` is `n, n - 1, ..., n / 2 + 1`. -/
def mulapanktiArray (n : ℕ) (row : Fin 2) (k : ℕ) : ℕ :=
  if row = 0 then k + 1 else n - k

/-- Definitional expansion of `mulapanktiArray`. -/
lemma mulapanktiArray_def (n : ℕ) (row : Fin 2) (k : ℕ) :
    mulapanktiArray n row k = if row = 0 then k + 1 else n - k := by unfold mulapanktiArray; rfl

@[simp] lemma mulapanktiArray_zero (n k : ℕ) : mulapanktiArray n 0 k = k + 1 := by
  unfold mulapanktiArray; rfl

@[simp] lemma mulapanktiArray_one (n k : ℕ) : mulapanktiArray n 1 k = n - k := by
  unfold mulapanktiArray; rfl

/-- The two-row `2 × (n / 2)` Ganapankti array formed by folding `0, n, ..., (n - 1) * n` in half:
row `0` is `0, n, ..., (n / 2 - 1) * n` and row `1` is `(n - 1) * n, ..., (n / 2) * n`. -/
def ganapanktiArray (n : ℕ) (row : Fin 2) (k : ℕ) : ℕ :=
  if row = 0 then k * n else (n - 1 - k) * n

/-- Definitional expansion of `ganapanktiArray`. -/
lemma ganapanktiArray_def (n : ℕ) (row : Fin 2) (k : ℕ) :
    ganapanktiArray n row k = if row = 0 then k * n else (n - 1 - k) * n := by
  unfold ganapanktiArray; rfl

@[simp] lemma ganapanktiArray_zero (n k : ℕ) : ganapanktiArray n 0 k = k * n := by
  unfold ganapanktiArray; rfl

@[simp] lemma ganapanktiArray_one (n k : ℕ) : ganapanktiArray n 1 k = (n - 1 - k) * n := by
  unfold ganapanktiArray; rfl

/-- The `n × n` Chadya matrix constructed by repeating the columns of `mulapanktiArray n`
horizontally from last to first in the top `n / 2` rows, and inverting each column in the
bottom `n / 2` rows. -/
def narayanaChadya (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := fun i j ↦
  if i.val < n / 2 then (if Even j.val then n / 2 - i.val else n / 2 + 1 + i.val)
  else (if Even j.val then i.val + 1 else n - i.val)

/-- Definitional expansion of `narayanaChadya`. -/
lemma narayanaChadya_def (n : ℕ) : narayanaChadya n = fun i j ↦
    if i.val < n / 2 then (if Even j.val then n / 2 - i.val else n / 2 + 1 + i.val)
    else (if Even j.val then i.val + 1 else n - i.val) := by unfold narayanaChadya; rfl

@[simp] lemma narayanaChadya_apply (n : ℕ) (i j : Fin n) : narayanaChadya n i j =
    if i.val < n / 2 then (if Even j.val then n / 2 - i.val else n / 2 + 1 + i.val)
    else (if Even j.val then i.val + 1 else n - i.val) :=
  congrFun (congrFun (narayanaChadya_def n) i) j

/-- Expressing `narayanaChadya` directly in terms of `mulapanktiArray` when `2 ∣ n`. -/
lemma narayanaChadya_eq_mulapanktiArray {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) :
    narayanaChadya n i j =
      if i.val < n / 2 then mulapanktiArray n (if Even j.val then 0 else 1) (n / 2 - 1 - i.val)
      else mulapanktiArray n (if Even j.val then 1 else 0) (n - 1 - i.val) := by
  rcases hn with ⟨m, rfl⟩
  have hhalf : 2 * m / 2 = m := by omega
  have hi := i.isLt
  rw [narayanaChadya_apply]
  split_ifs with h1 h2 h3 <;> simp only [mulapanktiArray_zero, mulapanktiArray_one] <;> omega

/-- The `n × n` Chadaka matrix constructed by repeating the columns of `ganapanktiArray n`
vertically from last to first in the left `n / 2` columns, and reversing each column in the
right `n / 2` columns. -/
def narayanaChadaka (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := fun i j ↦
  if j.val < n / 2 then (if Even i.val then (n / 2 - 1 - j.val) * n else (n / 2 + j.val) * n)
  else (if Even i.val then j.val * n else (n - 1 - j.val) * n)

/-- Definitional expansion of `narayanaChadaka`. -/
lemma narayanaChadaka_def (n : ℕ) : narayanaChadaka n = fun i j ↦
    if j.val < n / 2 then (if Even i.val then (n / 2 - 1 - j.val) * n else (n / 2 + j.val) * n)
    else (if Even i.val then j.val * n else (n - 1 - j.val) * n) := by unfold narayanaChadaka; rfl

@[simp] lemma narayanaChadaka_apply (n : ℕ) (i j : Fin n) : narayanaChadaka n i j =
    if j.val < n / 2 then (if Even i.val then (n / 2 - 1 - j.val) * n else (n / 2 + j.val) * n)
    else (if Even i.val then j.val * n else (n - 1 - j.val) * n) :=
  congrFun (congrFun (narayanaChadaka_def n) i) j

/-- Expressing `narayanaChadaka` directly in terms of `ganapanktiArray` when `2 ∣ n`. -/
lemma narayanaChadaka_eq_ganapanktiArray {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) :
    narayanaChadaka n i j =
      if j.val < n / 2 then ganapanktiArray n (if Even i.val then 0 else 1) (n / 2 - 1 - j.val)
      else ganapanktiArray n (if Even i.val then 1 else 0) (n - 1 - j.val) := by
  rcases hn with ⟨m, rfl⟩
  have hhalf : 2 * m / 2 = m := by omega
  have hj := j.isLt
  rw [narayanaChadaka_apply]
  split_ifs with h1 h2 h3 <;> simp only [ganapanktiArray_zero, ganapanktiArray_one] <;>
    congr 1 <;> omega

/-- The flipped Chadaka obtained by reflecting `narayanaChadaka n` across a vertical edge. -/
def narayanaFlippedChadaka (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j ↦ narayanaChadaka n i (Fin.rev j)

/-- Definitional expansion of `narayanaFlippedChadaka`. -/
lemma narayanaFlippedChadaka_def (n : ℕ) :
    narayanaFlippedChadaka n = fun i j ↦ narayanaChadaka n i (Fin.rev j) := by
  unfold narayanaFlippedChadaka; rfl

@[simp] lemma narayanaFlippedChadaka_apply (n : ℕ) (i j : Fin n) :
    narayanaFlippedChadaka n i j = narayanaChadaka n i (Fin.rev j) :=
  congrFun (congrFun (narayanaFlippedChadaka_def n) i) j

/-- Explicit piecewise formula for `narayanaFlippedChadaka` when `2 ∣ n`. -/
lemma narayanaFlippedChadaka_eq_of_even {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) :
    narayanaFlippedChadaka n i j =
      if j.val < n / 2 then (if Even i.val then (n - 1 - j.val) * n else j.val * n)
      else (if Even i.val then (j.val - n / 2) * n else (n - 1 - (j.val - n / 2)) * n) := by
  rcases hn with ⟨m, rfl⟩
  have hj := j.isLt
  rw [narayanaFlippedChadaka_apply, narayanaChadaka_apply]
  simp only [Fin.val_rev]
  split_ifs with h1 h2 h3 h4 <;> congr 1 <;> omega

/-- Narayana Pandita's `n × n` square formed by superimposing `narayanaChadya n` and
`narayanaFlippedChadaka n`. -/
def narayanaSquare (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  narayanaChadya n + narayanaFlippedChadaka n

/-- Definitional expansion of `narayanaSquare`. -/
lemma narayanaSquare_def (n : ℕ) :
    narayanaSquare n = narayanaChadya n + narayanaFlippedChadaka n := by
  unfold narayanaSquare; rfl

@[simp] lemma narayanaSquare_apply (n : ℕ) (i j : Fin n) :
    narayanaSquare n i j = narayanaChadya n i j + narayanaFlippedChadaka n i j :=
  congrFun (congrFun (narayanaSquare_def n) i) j

end ChadyaChadaka

/-! ### Algorithm 3.1 (`N - i` Construction) and Equivalence -/

section Algorithm31

/-- Step 1 entry placed in row `i` at column distance `d < n / 2` in Algorithm 3.1:
for even `d`, fills Top Up from `n * d + 1` and Bottom Down from `n * d + 1 + n / 2`;
for odd `d`, fills Bottom Up from `n * d + 1` and Top Down from `n * d + 1 + n / 2`. -/
def narayanaHalfEntry (n d : ℕ) (i : Fin n) : ℕ :=
  if Even d then
    if i.val < n / 2 then (n * d + 1) + (n / 2 - 1 - i.val)
    else (n * d + 1 + n / 2) + (i.val - n / 2)
  else
    if n / 2 ≤ i.val then (n * d + 1) + (n - 1 - i.val) else (n * d + 1 + n / 2) + i.val

/-- Definitional expansion of `narayanaHalfEntry`. -/
lemma narayanaHalfEntry_def (n d : ℕ) (i : Fin n) : narayanaHalfEntry n d i =
    if Even d then
      if i.val < n / 2 then (n * d + 1) + (n / 2 - 1 - i.val)
      else (n * d + 1 + n / 2) + (i.val - n / 2)
    else
      if n / 2 ≤ i.val then (n * d + 1) + (n - 1 - i.val) else (n * d + 1 + n / 2) + i.val := by
  unfold narayanaHalfEntry; rfl

@[simp] lemma narayanaHalfEntry_apply (n d : ℕ) (i : Fin n) : narayanaHalfEntry n d i =
    if Even d then
      if i.val < n / 2 then (n * d + 1) + (n / 2 - 1 - i.val)
      else (n * d + 1 + n / 2) + (i.val - n / 2)
    else
      if n / 2 ≤ i.val then (n * d + 1) + (n - 1 - i.val) else (n * d + 1 + n / 2) + i.val :=
  narayanaHalfEntry_def n d i

/-- Step 1 partial `n × n` grid of Algorithm 3.1, placing `1, ..., n ^ 2 / 2` in cells where
`j.val < n / 2 ↔ Odd i.val` (zero-indexed). -/
def narayanaPartial (n : ℕ) : Matrix (Fin n) (Fin n) (Option ℕ) := fun i j ↦
  if (j.val < n / 2 ↔ Odd i.val) then some (narayanaHalfEntry n (j.val % (n / 2)) i) else none

/-- Definitional expansion of `narayanaPartial`. -/
lemma narayanaPartial_def (n : ℕ) : narayanaPartial n = fun i j ↦
    if (j.val < n / 2 ↔ Odd i.val) then some (narayanaHalfEntry n (j.val % (n / 2)) i)
    else none := by unfold narayanaPartial; rfl

@[simp] lemma narayanaPartial_apply (n : ℕ) (i j : Fin n) : narayanaPartial n i j =
    if (j.val < n / 2 ↔ Odd i.val) then some (narayanaHalfEntry n (j.val % (n / 2)) i)
    else none := congrFun (congrFun (narayanaPartial_def n) i) j

/-- Full `n × n` square constructed by Algorithm 3.1: Step 1 entries are retained, and each
empty cell `(i, j)` is filled with `magicPairSum n - a_{i + n / 2, j + n / 2}`. -/
def narayanaSquareAlgo1 (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := fun i j ↦
  match narayanaPartial n i j with
  | some v => v
  | none => magicPairSum n -
      (narayanaPartial n
        ⟨(i.val + n / 2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        ⟨(j.val + n / 2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩).getD 0

/-- Definitional expansion of `narayanaSquareAlgo1`. -/
lemma narayanaSquareAlgo1_def (n : ℕ) : narayanaSquareAlgo1 n = fun i j ↦
    match narayanaPartial n i j with
    | some v => v
    | none => magicPairSum n -
        (narayanaPartial n
          ⟨(i.val + n / 2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          ⟨(j.val + n / 2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩).getD 0 := by
  unfold narayanaSquareAlgo1; rfl

@[simp] lemma narayanaSquareAlgo1_apply (n : ℕ) (i j : Fin n) : narayanaSquareAlgo1 n i j =
    match narayanaPartial n i j with
    | some v => v
    | none => magicPairSum n -
        (narayanaPartial n
          ⟨(i.val + n / 2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          ⟨(j.val + n / 2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩).getD 0 :=
  congrFun (congrFun (narayanaSquareAlgo1_def n) i) j

private lemma even_two_mul_add (k m : ℕ) : Even (2 * k + m) ↔ Even m := by
  rw [Nat.even_add]
  have hk : Even (2 * k) := even_two_mul k
  exact ⟨fun h ↦ h.mp hk, fun h ↦ ⟨fun _ ↦ h, fun _ ↦ hk⟩⟩

private lemma odd_two_mul_add (k m : ℕ) : Odd (2 * k + m) ↔ Odd m := by
  rw [Nat.odd_add, ← Nat.not_odd_iff_even]
  have hk : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul k)
  exact ⟨fun h ↦ by_contra fun hno ↦ hk (h.mpr hno),
    fun hm ↦ ⟨fun ho ↦ absurd ho hk, fun hno ↦ absurd hm hno⟩⟩

private lemma halfEntry_case1 {k d x : ℕ} (hx : x < 2 * k) :
    4 * k * d + 1 + (2 * k - 1 - x) = 2 * k - x + d * (4 * k) := by
  calc 4 * k * d + 1 + (2 * k - 1 - x) = (1 + (2 * k - 1 - x)) + d * (4 * k) := by ring
    _ = 2 * k - x + d * (4 * k) := by congr 1; omega

private lemma halfEntry_case2 {k d x : ℕ} (hx : 2 * k ≤ x) :
    4 * k * d + 1 + 2 * k + (x - 2 * k) = x + 1 + d * (4 * k) := by
  calc 4 * k * d + 1 + 2 * k + (x - 2 * k)
      = (1 + 2 * k + (x - 2 * k)) + d * (4 * k) := by ring
    _ = x + 1 + d * (4 * k) := by congr 1; omega

private lemma halfEntry_case3 {k d x : ℕ} (hx : x < 4 * k) :
    4 * k * d + 1 + (4 * k - 1 - x) = 4 * k - x + d * (4 * k) := by
  calc 4 * k * d + 1 + (4 * k - 1 - x) = (1 + (4 * k - 1 - x)) + d * (4 * k) := by ring
    _ = 4 * k - x + d * (4 * k) := by congr 1; omega

private lemma narayanaHalfEntry_eq_narayanaSquare {n : ℕ} (hn : 4 ∣ n) (i j : Fin n)
    (hij : j.val < n / 2 ↔ Odd i.val) :
    narayanaHalfEntry n (j.val % (n / 2)) i = narayanaSquare n i j := by
  rcases hn with ⟨k, rfl⟩
  have hn2 : 2 ∣ 4 * k := ⟨2 * k, by ring⟩
  have hhalf : 4 * k / 2 = 2 * k := by omega
  have hj := j.isLt
  have hi := i.isLt
  rw [hhalf] at hij
  rw [narayanaSquare_apply, narayanaChadya_apply, narayanaFlippedChadaka_eq_of_even hn2,
    narayanaHalfEntry_apply, hhalf]
  by_cases hjlt : j.val < 2 * k
  · have hodd : Odd i.val := hij.mp hjlt
    have hnotEven : ¬ Even i.val := Nat.not_even_iff_odd.mpr hodd
    rw [Nat.mod_eq_of_lt hjlt]
    by_cases hilt : i.val < 2 * k <;> by_cases hjeven : Even j.val
    · simp only [hjlt, hilt, hjeven, hnotEven, ↓reduceIte]; exact halfEntry_case1 hilt
    · simp only [hjlt, hilt, hjeven, hnotEven, not_le.mpr hilt, ↓reduceIte]; ring
    · simp only [hjlt, hilt, hjeven, hnotEven, ↓reduceIte]
      exact halfEntry_case2 (Nat.not_lt.mp hilt)
    · simp only [hjlt, hilt, hjeven, hnotEven, Nat.not_lt.mp hilt, ↓reduceIte]
      exact halfEntry_case3 hi
  · have heven : Even i.val := Nat.not_odd_iff_even.mp (fun h ↦ hjlt (hij.mpr h))
    have hmod : j.val % (2 * k) = j.val - 2 * k := by
      have hsub : j.val = (j.val - 2 * k) + 1 * (2 * k) := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hpar : Even (j.val - 2 * k) ↔ Even j.val := by
      obtain ⟨m, hm⟩ : ∃ m, j.val = 2 * k + m := ⟨j.val - 2 * k, by omega⟩
      rw [hm, Nat.add_sub_cancel_left]
      exact (even_two_mul_add k m).symm
    rw [hmod]
    by_cases hilt : i.val < 2 * k <;> by_cases hjeven : Even j.val
    · have hdeven : Even (j.val - 2 * k) := hpar.mpr hjeven
      simp only [hjlt, hilt, hjeven, hdeven, heven, ↓reduceIte]; exact halfEntry_case1 hilt
    · have hdodd : ¬ Even (j.val - 2 * k) := fun h ↦ hjeven (hpar.mp h)
      simp only [hjlt, hilt, hjeven, hdodd, heven, not_le.mpr hilt, ↓reduceIte]; ring
    · have hdeven : Even (j.val - 2 * k) := hpar.mpr hjeven
      simp only [hjlt, hilt, hjeven, hdeven, heven, ↓reduceIte]
      exact halfEntry_case2 (Nat.not_lt.mp hilt)
    · have hdodd : ¬ Even (j.val - 2 * k) := fun h ↦ hjeven (hpar.mp h)
      simp only [hjlt, hilt, hjeven, hdodd, heven, Nat.not_lt.mp hilt, ↓reduceIte]
      exact halfEntry_case3 hi

private lemma shift_half_mod_eq {n x : ℕ} (hn : 4 ∣ n) (hx : x < n) :
    (x + n / 2) % n = if x < n / 2 then x + n / 2 else x - n / 2 := by
  rcases hn with ⟨k, rfl⟩
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have hsub : x + 4 * k / 2 = (x - 4 * k / 2) + 1 * (4 * k) := by omega
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma shift_half_odd_iff {n x : ℕ} (hn : 4 ∣ n) (hx : x < n) :
    Odd ((x + n / 2) % n) ↔ Odd x := by
  rw [shift_half_mod_eq hn hx]
  rcases hn with ⟨k, rfl⟩
  have hhalf : 4 * k / 2 = 2 * k := by omega
  rw [hhalf]
  split_ifs with h
  · rw [Nat.add_comm x (2 * k)]
    exact odd_two_mul_add k x
  · obtain ⟨m, hm⟩ : ∃ m, x = 2 * k + m := ⟨x - 2 * k, by omega⟩
    rw [hm, Nat.add_sub_cancel_left]
    exact (odd_two_mul_add k m).symm

private lemma complement_from_pair_sum {k A B C D : ℕ} (hk : 1 ≤ 4 * k)
    (hAC : A + C = 4 * k + 1) (hBD : B + D = 4 * k - 1) :
    (4 * k) ^ 2 + 1 - (A + B * (4 * k)) = C + D * (4 * k) := by
  apply Nat.sub_eq_of_eq_add
  calc (4 * k) ^ 2 + 1
      = (1 + (4 * k - 1)) * (4 * k) + 1 := by
        have h1 : 1 + (4 * k - 1) = 4 * k := by omega
        rw [h1, sq]
    _ = (4 * k + 1) + (4 * k - 1) * (4 * k) := by
        rw [Nat.add_mul, one_mul]; ring
    _ = (A + C) + (B + D) * (4 * k) := by rw [hAC, hBD]
    _ = (C + D * (4 * k)) + (A + B * (4 * k)) := by ring

/-- For every order `n` divisible by `4`, Algorithm 3.1 produces the exact same matrix as
Narayana's Chadya–Chadaka construction. -/
theorem narayanaSquareAlgo1_eq_narayanaSquare_of_four_dvd {n : ℕ} (hn : 4 ∣ n) :
    narayanaSquareAlgo1 n = narayanaSquare n := by
  ext i j
  rw [narayanaSquareAlgo1_apply, narayanaPartial_apply]
  split_ifs with hij
  · exact narayanaHalfEntry_eq_narayanaSquare hn i j hij
  · dsimp only
    let i' : Fin n := ⟨(i.val + n / 2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let j' : Fin n := ⟨(j.val + n / 2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    have hi'val : i'.val = if i.val < n / 2 then i.val + n / 2 else i.val - n / 2 :=
      shift_half_mod_eq hn i.isLt
    have hj'val : j'.val = if j.val < n / 2 then j.val + n / 2 else j.val - n / 2 :=
      shift_half_mod_eq hn j.isLt
    have hij' : j'.val < n / 2 ↔ Odd i'.val := by
      have h1 : j'.val < n / 2 ↔ ¬ j.val < n / 2 := by
        rcases hn with ⟨k, rfl⟩; have := j.isLt; split_ifs at hj'val <;> omega
      have h2 : Odd i'.val ↔ Odd i.val := shift_half_odd_iff hn i.isLt
      tauto
    have hpart : narayanaPartial n i' j' = some (narayanaSquare n i' j') := by
      rw [narayanaPartial_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij' h),
        narayanaHalfEntry_eq_narayanaSquare hn i' j' hij']
    rw [hpart, Option.getD_some, magicPairSum_def, narayanaSquare_apply, narayanaSquare_apply]
    rcases hn with ⟨k, rfl⟩
    have hn2 : 2 ∣ 4 * k := ⟨2 * k, by ring⟩
    have hi := i.isLt
    have hj := j.isLt
    have hhalf : 4 * k / 2 = 2 * k := by omega
    have hjpar : Even j'.val ↔ Even j.val := by
      rw [hj'val, hhalf]
      split_ifs with h
      · rw [Nat.add_comm j.val (2 * k)]
        exact even_two_mul_add k j.val
      · obtain ⟨m, hm⟩ : ∃ m, j.val = 2 * k + m := ⟨j.val - 2 * k, by omega⟩
        rw [hm, Nat.add_sub_cancel_left]
        exact (even_two_mul_add k m).symm
    have hipar : Even i'.val ↔ Even i.val := by
      rw [hi'val, hhalf]
      split_ifs with h
      · rw [Nat.add_comm i.val (2 * k)]
        exact even_two_mul_add k i.val
      · obtain ⟨m, hm⟩ : ∃ m, i.val = 2 * k + m := ⟨i.val - 2 * k, by omega⟩
        rw [hm, Nat.add_sub_cancel_left]
        exact (even_two_mul_add k m).symm
    rw [narayanaChadya_apply, narayanaChadya_apply,
      narayanaFlippedChadaka_eq_of_even hn2, narayanaFlippedChadaka_eq_of_even hn2, hhalf]
    rw [hhalf] at hi'val hj'val
    by_cases hilt : i.val < 2 * k <;> by_cases hjlt : j.val < 2 * k <;>
      by_cases hieven : Even i.val <;> by_cases hjeven : Even j.val
    all_goals
      simp only [hilt, hjlt, ↓reduceIte] at hi'val hj'val
      simp only [hilt, hjlt, hieven, hjeven, hipar, hjpar, ↓reduceIte]
      rw [hi'val, hj'val]
      split_ifs <;> exact complement_from_pair_sum (by omega) (by omega) (by omega)

/-- Section 3 equivalence theorem: for `n = 2 ^ r` with `3 ≤ r`, Algorithm 3.1 produces the
exact same matrix as Narayana's Chadya–Chadaka construction. -/
theorem narayanaSquareAlgo1_eq_narayanaSquare {r n : ℕ} (hr : 3 ≤ r) (hn : n = 2 ^ r) :
    narayanaSquareAlgo1 n = narayanaSquare n := by
  subst hn
  exact narayanaSquareAlgo1_eq_narayanaSquare_of_four_dvd (four_dvd_two_pow hr)

end Algorithm31

/-! ### Entry Bounds, Bijectivity, and Axis-Symmetry Lemmas -/

section BoundsAndSymmetries

private def narayanaFlippedChadakaQuot (n : ℕ) (i j : Fin n) : ℕ :=
  if j.val < n / 2 then
    if Even i.val then n - 1 - j.val else j.val
  else
    if Even i.val then j.val - n / 2 else n - 1 - (j.val - n / 2)

private lemma narayanaFlippedChadaka_eq_quot_mul {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) :
    narayanaFlippedChadaka n i j = narayanaFlippedChadakaQuot n i j * n := by
  rw [narayanaFlippedChadaka_eq_of_even hn, narayanaFlippedChadakaQuot]
  split_ifs <;> rfl

private lemma narayanaChadya_bounds {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) :
    1 ≤ narayanaChadya n i j ∧ narayanaChadya n i j ≤ n := by
  rcases hn with ⟨m, rfl⟩
  have hi := i.isLt
  rw [narayanaChadya_apply]
  split_ifs <;> omega

private lemma narayanaFlippedChadakaQuot_lt {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) :
    narayanaFlippedChadakaQuot n i j < n := by
  rcases hn with ⟨m, rfl⟩
  have hj := j.isLt
  rw [narayanaFlippedChadakaQuot]
  split_ifs <;> omega

/-- Every entry of `narayanaSquare n` lies in `{1, ..., n ^ 2}` when `2 ∣ n`. -/
lemma narayanaSquare_entry_bounds_of_two_dvd {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) :
    1 ≤ narayanaSquare n i j ∧ narayanaSquare n i j ≤ n ^ 2 := by
  have hc := narayanaChadya_bounds hn i j
  have hq := narayanaFlippedChadakaQuot_lt hn i j
  have hnPos : 1 ≤ n := by have := i.isLt; omega
  rw [narayanaSquare_apply, narayanaFlippedChadaka_eq_quot_mul hn]
  refine ⟨by omega, ?_⟩
  have hmul : narayanaFlippedChadakaQuot n i j * n ≤ (n - 1) * n :=
    Nat.mul_le_mul_right n (by omega)
  have hsq : n + (n - 1) * n = n ^ 2 := by
    calc n + (n - 1) * n = (1 + (n - 1)) * n := by rw [Nat.add_mul, one_mul]
      _ = n * n := by congr 1; omega
      _ = n ^ 2 := (sq n).symm
  omega

/-- Every entry of `narayanaSquare n` lies in `{1, ..., n ^ 2}` for `n = 2 ^ r` (`3 ≤ r`). -/
theorem narayanaSquare_entry_bounds {r n : ℕ} (hr : 3 ≤ r) (hn : n = 2 ^ r) (i j : Fin n) :
    1 ≤ narayanaSquare n i j ∧ narayanaSquare n i j ≤ n ^ 2 := by
  subst hn
  exact narayanaSquare_entry_bounds_of_two_dvd (two_dvd_two_pow hr) i j

private lemma narayanaChadya_inj_row {n : ℕ} (hn : 2 ∣ n) {i₁ i₂ j₁ j₂ : Fin n}
    (hj : Even j₁.val ↔ Even j₂.val)
    (heq : narayanaChadya n i₁ j₁ = narayanaChadya n i₂ j₂) : i₁ = i₂ := by
  rcases hn with ⟨m, rfl⟩
  have hi₁ := i₁.isLt
  have hi₂ := i₂.isLt
  rw [narayanaChadya_apply, narayanaChadya_apply] at heq
  apply Fin.ext
  by_cases h1 : i₁.val < 2 * m / 2 <;> by_cases h2 : i₂.val < 2 * m / 2 <;>
    by_cases hj1 : Even j₁.val
  all_goals
    have hj2 : Even j₂.val ↔ Even j₁.val := hj.symm
    simp only [h1, h2, hj1, hj2, ↓reduceIte] at heq
    omega

private lemma narayanaFlippedChadakaQuot_inj_col {n : ℕ} (hn : 2 ∣ n) {i₁ i₂ j₁ j₂ : Fin n}
    (hi : Even i₁.val ↔ Even i₂.val)
    (heq : narayanaFlippedChadakaQuot n i₁ j₁ = narayanaFlippedChadakaQuot n i₂ j₂) : j₁ = j₂ := by
  rcases hn with ⟨m, rfl⟩
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  rw [narayanaFlippedChadakaQuot, narayanaFlippedChadakaQuot] at heq
  apply Fin.ext
  by_cases h1 : j₁.val < 2 * m / 2 <;> by_cases h2 : j₂.val < 2 * m / 2 <;>
    by_cases hi1 : Even i₁.val
  all_goals
    have hi2 : Even i₂.val ↔ Even i₁.val := hi.symm
    simp only [h1, h2, hi1, hi2, ↓reduceIte] at heq
    omega

private lemma narayanaFlippedChadakaQuot_same_row_parity {n : ℕ} (hn : 4 ∣ n)
    {i₁ i₂ j₁ j₂ : Fin n}
    (hchadya : narayanaChadya n i₁ j₁ = narayanaChadya n i₂ j₂)
    (hquot : narayanaFlippedChadakaQuot n i₁ j₁ = narayanaFlippedChadakaQuot n i₂ j₂) :
    Even i₁.val ↔ Even i₂.val := by
  have hn2 : 2 ∣ n := dvd_trans ⟨2, rfl⟩ hn
  suffices h : ∀ a₁ a₂ b₁ b₂ : Fin n,
      narayanaChadya n a₁ b₁ = narayanaChadya n a₂ b₂ →
      narayanaFlippedChadakaQuot n a₁ b₁ = narayanaFlippedChadakaQuot n a₂ b₂ →
      Even a₁.val → Even a₂.val by
    exact ⟨h i₁ i₂ j₁ j₂ hchadya hquot, h i₂ i₁ j₂ j₁ hchadya.symm hquot.symm⟩
  intro a₁ a₂ b₁ b₂ hc hq ha1
  by_contra ha2
  rcases hn with ⟨k, rfl⟩
  have hb₁ := b₁.isLt
  have hb₂ := b₂.isLt
  rw [narayanaFlippedChadakaQuot, narayanaFlippedChadakaQuot] at hq
  simp only [ha1, ha2, ↓reduceIte] at hq
  have hbpar : Even b₁.val ↔ Even b₂.val := by
    by_cases h1 : b₁.val < 4 * k / 2 <;> by_cases h2 : b₂.val < 4 * k / 2
    · simp only [h1, h2, ↓reduceIte] at hq; omega
    · simp only [h1, h2, ↓reduceIte] at hq
      obtain ⟨m, hm⟩ : ∃ m, b₂.val = 2 * k + m := ⟨b₂.val - 2 * k, by omega⟩
      have hmb : b₁.val = m := by omega
      rw [hm, hmb]
      exact (even_two_mul_add k m).symm
    · simp only [h1, h2, ↓reduceIte] at hq
      obtain ⟨m, hm⟩ : ∃ m, b₁.val = 2 * k + m := ⟨b₁.val - 2 * k, by omega⟩
      have hmb : b₂.val = m := by omega
      rw [hm, hmb]
      exact even_two_mul_add k m
    · simp only [h1, h2, ↓reduceIte] at hq; omega
  have haeq : a₁ = a₂ := narayanaChadya_inj_row hn2 hbpar hc
  rw [haeq] at ha1
  exact ha2 ha1

private lemma eq_of_add_mul_eq {n c₁ c₂ q₁ q₂ : ℕ} (hc₁ : 1 ≤ c₁ ∧ c₁ ≤ n) (hc₂ : 1 ≤ c₂ ∧ c₂ ≤ n)
    (heq : c₁ + q₁ * n = c₂ + q₂ * n) : c₁ = c₂ ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (q₁ + 1) * n ≤ q₂ * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at h1
      omega
    · have h1 : (q₂ + 1) * n ≤ q₁ * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at h1
      omega
  subst hq
  exact ⟨by omega, rfl⟩

/-- Entry bijectivity of `narayanaSquare n` for any `n` divisible by `4`. -/
lemma narayanaSquare_isEntryBijection_of_four_dvd {n : ℕ} (hn : 4 ∣ n) :
    IsEntryBijection (narayanaSquare n) := by
  have hn2 : 2 ∣ n := dvd_trans ⟨2, rfl⟩ hn
  rw [isEntryBijection_iff_bounds_injective]
  refine ⟨narayanaSquare_entry_bounds_of_two_dvd hn2, ?_⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq
  dsimp only at hpq
  rw [narayanaSquare_apply, narayanaSquare_apply,
    narayanaFlippedChadaka_eq_quot_mul hn2, narayanaFlippedChadaka_eq_quot_mul hn2] at hpq
  obtain ⟨hc, hq⟩ := eq_of_add_mul_eq (narayanaChadya_bounds hn2 i₁ j₁)
    (narayanaChadya_bounds hn2 i₂ j₂) hpq
  have hipar : Even i₁.val ↔ Even i₂.val :=
    narayanaFlippedChadakaQuot_same_row_parity hn hc hq
  have hjeq : j₁ = j₂ := narayanaFlippedChadakaQuot_inj_col hn2 hipar hq
  subst hjeq
  have hieq : i₁ = i₂ := narayanaChadya_inj_row hn2 Iff.rfl hc
  subst hieq
  rfl

/-- `narayanaSquare n` is an entry bijection onto `{1, ..., n ^ 2}` for `n = 2 ^ r` (`3 ≤ r`). -/
theorem narayanaSquare_isEntryBijection {r n : ℕ} (hr : 3 ≤ r) (hn : n = 2 ^ r) :
    IsEntryBijection (narayanaSquare n) := by
  subst hn
  exact narayanaSquare_isEntryBijection_of_four_dvd (four_dvd_two_pow hr)

private lemma even_fin_add_one_iff {n : ℕ} [NeZero n] (hn : 2 ∣ n) (i : Fin n) :
    Even (i + 1).val ↔ ¬ Even i.val := by
  rcases hn with ⟨m, rfl⟩
  have hi := i.isLt
  have hsucc : (i + 1).val = (i.val + 1) % (2 * m) := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [hsucc]
  by_cases hlast : i.val + 1 = 2 * m
  · rw [hlast, Nat.mod_self]
    have hodd : ¬ Even i.val := by rintro ⟨r, hr⟩; omega
    simp [hodd]
  · rw [Nat.mod_eq_of_lt (by omega), Nat.even_add_one]

private lemma even_fin_rev_iff {n : ℕ} (hn : 2 ∣ n) (i : Fin n) :
    Even (Fin.rev i).val ↔ ¬ Even i.val := by
  rcases hn with ⟨m, rfl⟩
  have hi := i.isLt
  simp only [Fin.val_rev]
  constructor
  · rintro ⟨r, hr⟩ ⟨s, hs⟩; omega
  · intro hne
    rcases Nat.even_or_odd i.val with he | ⟨r, hr⟩
    · exact absurd he hne
    · exact ⟨m - 1 - r, by omega⟩

/-- Vertically adjacent entries of `narayanaFlippedChadaka n` always sum to `(n - 1) * n`
when `2 ∣ n`. -/
lemma narayanaFlippedChadaka_add_succ_row {n : ℕ} [NeZero n] (hn : 2 ∣ n) (i j : Fin n) :
    narayanaFlippedChadaka n i j + narayanaFlippedChadaka n (i + 1) j = (n - 1) * n := by
  have hpar := even_fin_add_one_iff hn i
  rw [narayanaFlippedChadaka_eq_of_even hn, narayanaFlippedChadaka_eq_of_even hn]
  by_cases hjlt : j.val < n / 2 <;> by_cases hieven : Even i.val
  all_goals
    simp only [hjlt, hieven, hpar, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    rw [← Nat.add_mul]
    congr 1
    rcases hn with ⟨m, rfl⟩; have := j.isLt; omega

/-- Horizontally adjacent entries of `narayanaChadya n` always sum to `n + 1` when `2 ∣ n`. -/
lemma narayanaChadya_add_succ_col {n : ℕ} [NeZero n] (hn : 2 ∣ n) (i j : Fin n) :
    narayanaChadya n i j + narayanaChadya n i (j + 1) = n + 1 := by
  have hpar := even_fin_add_one_iff hn j
  rw [narayanaChadya_apply, narayanaChadya_apply]
  by_cases hilt : i.val < n / 2 <;> by_cases hjeven : Even j.val
  all_goals
    simp only [hilt, hjeven, hpar, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    rcases hn with ⟨m, rfl⟩; have := i.isLt; omega

/-- Reflection across the horizontal axis pairs opposite-parity rows in `narayanaFlippedChadaka`. -/
lemma narayanaFlippedChadaka_add_rev_row {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) :
    narayanaFlippedChadaka n i j + narayanaFlippedChadaka n (Fin.rev i) j = (n - 1) * n := by
  have hpar := even_fin_rev_iff hn i
  rw [narayanaFlippedChadaka_eq_of_even hn, narayanaFlippedChadaka_eq_of_even hn]
  by_cases hjlt : j.val < n / 2 <;> by_cases hieven : Even i.val
  all_goals
    simp only [hjlt, hieven, hpar, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    rw [← Nat.add_mul]
    congr 1
    rcases hn with ⟨m, rfl⟩; have := j.isLt; omega

/-- Reflection across the vertical axis pairs opposite-parity columns in `narayanaChadya`. -/
lemma narayanaChadya_add_rev_col {n : ℕ} (hn : 2 ∣ n) (i j : Fin n) :
    narayanaChadya n i j + narayanaChadya n i (Fin.rev j) = n + 1 := by
  have hpar := even_fin_rev_iff hn j
  rw [narayanaChadya_apply, narayanaChadya_apply]
  by_cases hilt : i.val < n / 2 <;> by_cases hjeven : Even j.val
  all_goals
    simp only [hilt, hjeven, hpar, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    rcases hn with ⟨m, rfl⟩; have := i.isLt; omega

end BoundsAndSymmetries

end Papers.arxiv_2108_08915
