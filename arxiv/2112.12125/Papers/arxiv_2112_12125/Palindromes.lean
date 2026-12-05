module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriele Fici and Jeffrey Shallit,
"Properties of a Class of Toeplitz Words", arXiv:2112.12125 (v1),
https://arxiv.org/abs/2112.12125.
Original paper copyright (c) 2021 Gabriele Fici and Jeffrey Shallit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Period
public import PaperLib.Computability.AutomaticSequence.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2112_12125.SquaresAndSync

import Mathlib.Order.Interval.Finset.Nat

/-!
# Palindromic Factors of the Stewart Words (Section 6)

This module formalizes Section 6 (*Palindromic factors of the Stewart words*, Figure 3
`toeppal.pdf`, Theorem 5) of Gabriele Fici and Jeffrey Shallit, *Properties of a Class of
Toeplitz Words* (`arXiv:2112.12125v1`, `fici-arxiv.tex`,
lines 453–487) under standard Lean axioms:

1. **The `Walnut` palindrome-length DFA (`toeppal.pdf`, `palLengthDFA`)**:
   the $5$-state least-significant-digit-first base-$3$ DFA `palLengthDFA` with accepting states
   `{0, 1, 2, 3}` and dead state `4`, together with the characterizations
   `mem_accepts_palLengthDFA_iff` and `mem_accepts_palLengthDFA_paddedDigitsWord` (via
   `TauCeti.paddedDigitsWord 3 e n`) showing acceptance iff the base-$3$ value is at most $7$.
2. **The $15$ boolean palindromes and $16$ symbol palindromes**:
   `stewartBooleanPalindromes` and `stewartPalindromes`, with cardinality, palindrome, length,
   and embedding lemmas.
3. **Finite palindrome classification (Theorem 5)**:
   every palindromic factor of any finite Toeplitz word `stewartWord t` lies in
   `stewartPalindromes` (`mem_stewartPalindromes_of_palindrome_of_infix_stewartWord`), every
   palindrome in `stewartPalindromes` occurs in `stewartWord t` for every `t` of length $4$
   (`infix_stewartWord_of_mem_stewartPalindromes_of_length_eq_four`), and the realizable
   palindrome lengths are precisely `{n : ℕ | n ≤ 7}`
   (`exists_palindromic_factor_stewartWord_iff_le_seven`,
   `mem_accepts_palLengthDFA_iff_exists_palindromic_factor`).
4. **Infinite palindrome classification**:
   palindromic factors of `infiniteStewartWord fill t` are precisely `stewartBooleanPalindromes`
   (`palindrome_factor_infiniteStewartWord_iff`), while palindromic factors of
   `infiniteToeplitzLimit t` are `v.map StewartSymbol.ofBool` for `v ∈ stewartBooleanPalindromes`
   together with `[.hole]` precisely when `t` has a suffix in `{e, f}^ω`
   (`palindrome_factor_infiniteToeplitzLimit_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

private theorem nat_lt_three_pow_succ (n : ℕ) : n < 3 ^ (n + 1) := by
  induction n with | zero => decide | succ _ ih => rw [pow_succ']; omega

/-! ### 1. The Walnut Palindrome-Length Automaton (`toeppal.pdf`, `palLengthDFA`) -/

/-- The base-$3$ least-significant-digit-first `Walnut` automaton `pal` (`toeppal.pdf`)
recognizing the base-$3$ expansions of the lengths of palindromic factors of the Stewart words,
with accepting states `{0, 1, 2, 3}` and dead state `4`. -/
def palLengthDFA : DFA (Fin 3) (Fin 5) where
  start := 0
  accept := {0, 1, 2, 3}
  step q d :=
    match q, d with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨0, _⟩, ⟨2, _⟩ => 2
    | ⟨1, _⟩, _ => 3
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => 3
    | ⟨2, _⟩, ⟨2, _⟩ => 4
    | ⟨3, _⟩, ⟨0, _⟩ => 3
    | ⟨3, _⟩, _ => 4
    | ⟨4, _⟩, _ => 4

/-- Definitional unfolding of `palLengthDFA`. -/
theorem palLengthDFA_def :
    palLengthDFA =
      { start := 0
        accept := {0, 1, 2, 3}
        step := fun q d ↦
          match q, d with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ => 1
          | ⟨0, _⟩, ⟨2, _⟩ => 2
          | ⟨1, _⟩, _ => 3
          | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => 3
          | ⟨2, _⟩, ⟨2, _⟩ => 4
          | ⟨3, _⟩, ⟨0, _⟩ => 3
          | ⟨3, _⟩, _ => 4
          | ⟨4, _⟩, _ => 4 } := rfl

/-- The start state of `palLengthDFA` is `0`. -/
@[simp, grind =] theorem palLengthDFA_start : palLengthDFA.start = 0 := rfl

private theorem mem_accept_palLengthDFA_iff (q : Fin 5) :
    q ∈ palLengthDFA.accept ↔ q ≠ 4 := by
  change q ∈ ({0, 1, 2, 3} : Set (Fin 5)) ↔ q ≠ 4; revert q; decide

private theorem evalFrom_four_palLengthDFA (w : List (Fin 3)) :
    palLengthDFA.evalFrom 4 w = 4 := by
  induction w with | nil => rfl | cons _ _ ih => exact ih

private theorem evalFrom_three_mem_accept_palLengthDFA_iff (w : List (Fin 3)) :
    palLengthDFA.evalFrom 3 w ∈ palLengthDFA.accept ↔ Nat.ofDigits 3 (w.map Fin.val) = 0 := by
  induction w with
  | nil => simp [mem_accept_palLengthDFA_iff]
  | cons d w ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, DFA.evalFrom_cons]
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by revert d; decide) with rfl | rfl | rfl
    · change palLengthDFA.evalFrom 3 w ∈ palLengthDFA.accept ↔
        0 + 3 * Nat.ofDigits 3 (List.map Fin.val w) = 0
      rw [ih]; omega
    · rw [show palLengthDFA.step 3 1 = 4 from rfl, evalFrom_four_palLengthDFA,
        mem_accept_palLengthDFA_iff]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ by simp at h⟩
    · rw [show palLengthDFA.step 3 2 = 4 from rfl, evalFrom_four_palLengthDFA,
        mem_accept_palLengthDFA_iff]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ by simp at h⟩

private theorem evalFrom_two_mem_accept_palLengthDFA_iff (w : List (Fin 3)) :
    palLengthDFA.evalFrom 2 w ∈ palLengthDFA.accept ↔ Nat.ofDigits 3 (w.map Fin.val) ≤ 1 := by
  cases w with
  | nil => simp [mem_accept_palLengthDFA_iff]
  | cons d w =>
    simp only [List.map_cons, Nat.ofDigits_cons, DFA.evalFrom_cons]
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by revert d; decide) with rfl | rfl | rfl
    · change palLengthDFA.evalFrom 3 w ∈ palLengthDFA.accept ↔
        0 + 3 * Nat.ofDigits 3 (List.map Fin.val w) ≤ 1
      rw [evalFrom_three_mem_accept_palLengthDFA_iff]; omega
    · change palLengthDFA.evalFrom 3 w ∈ palLengthDFA.accept ↔
        1 + 3 * Nat.ofDigits 3 (List.map Fin.val w) ≤ 1
      rw [evalFrom_three_mem_accept_palLengthDFA_iff]; omega
    · rw [show palLengthDFA.step 2 2 = 4 from rfl, evalFrom_four_palLengthDFA,
        mem_accept_palLengthDFA_iff]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ by change 2 + 3 * _ ≤ 1 at h; omega⟩

private theorem evalFrom_one_mem_accept_palLengthDFA_iff (w : List (Fin 3)) :
    palLengthDFA.evalFrom 1 w ∈ palLengthDFA.accept ↔ Nat.ofDigits 3 (w.map Fin.val) ≤ 2 := by
  cases w with
  | nil => simp [mem_accept_palLengthDFA_iff]
  | cons d w =>
    simp only [List.map_cons, Nat.ofDigits_cons, DFA.evalFrom_cons]
    have hstep : palLengthDFA.step 1 d = 3 := by revert d; decide
    rw [hstep, evalFrom_three_mem_accept_palLengthDFA_iff]; omega

/-- The `Walnut` automaton `palLengthDFA` accepts a least-significant-digit-first base-$3$ word
`w : List (Fin 3)` if and only if its base-$3$ value `Nat.ofDigits 3 (w.map Fin.val)` lies in
`{0, 1, 2, 3, 4, 5, 6, 7}`. -/
theorem mem_accepts_palLengthDFA_iff (w : List (Fin 3)) :
    w ∈ palLengthDFA.accepts ↔ Nat.ofDigits 3 (w.map Fin.val) ≤ 7 := by
  rw [DFA.mem_accepts, DFA.eval, palLengthDFA_start]
  cases w with
  | nil => simp [mem_accept_palLengthDFA_iff]
  | cons d w =>
    simp only [List.map_cons, Nat.ofDigits_cons, DFA.evalFrom_cons]
    fin_cases d
    · change palLengthDFA.evalFrom 1 w ∈ palLengthDFA.accept ↔
        0 + 3 * Nat.ofDigits 3 (List.map Fin.val w) ≤ 7
      rw [evalFrom_one_mem_accept_palLengthDFA_iff]; omega
    · change palLengthDFA.evalFrom 1 w ∈ palLengthDFA.accept ↔
        1 + 3 * Nat.ofDigits 3 (List.map Fin.val w) ≤ 7
      rw [evalFrom_one_mem_accept_palLengthDFA_iff]; omega
    · change palLengthDFA.evalFrom 2 w ∈ palLengthDFA.accept ↔
        2 + 3 * Nat.ofDigits 3 (List.map Fin.val w) ≤ 7
      rw [evalFrom_two_mem_accept_palLengthDFA_iff]; omega

/-- The zero-padded base-$3$ digit word `TauCeti.paddedDigitsWord 3 e n` is accepted by
`palLengthDFA` if and only if `n ≤ 7`. -/
theorem mem_accepts_palLengthDFA_paddedDigitsWord (e n : ℕ) :
    TauCeti.paddedDigitsWord 3 e n ∈ palLengthDFA.accepts ↔ n ≤ 7 := by
  rw [mem_accepts_palLengthDFA_iff, TauCeti.ofDigits_map_val_paddedDigitsWord (by decide)]

/-! ### 2. The 16 Palindromic Factors of the Stewart Words (`stewartPalindromes`) -/

/-- The $15$ boolean palindromes occurring as factors of the Stewart words:
$\{\varepsilon, \texttt{0}, \texttt{1}, \texttt{00}, \texttt{11}, \texttt{010}, \texttt{101},
\texttt{0110}, \texttt{1001}, \texttt{00100}, \texttt{11011}, \texttt{010010}, \texttt{101101},
\texttt{0110110}, \texttt{1001001}\}$. -/
def stewartBooleanPalindromes : Finset (List Bool) :=
  {[], [false], [true], [false, false], [true, true], [false, true, false], [true, false, true],
   [false, true, true, false], [true, false, false, true],
   [false, false, true, false, false], [true, true, false, true, true],
   [false, true, false, false, true, false], [true, false, true, true, false, true],
   [false, true, true, false, true, true, false],
   [true, false, false, true, false, false, true]}

/-- Definitional unfolding of `stewartBooleanPalindromes`. -/
theorem stewartBooleanPalindromes_def :
    stewartBooleanPalindromes =
      {[], [false], [true], [false, false], [true, true], [false, true, false],
       [true, false, true], [false, true, true, false], [true, false, false, true],
       [false, false, true, false, false], [true, true, false, true, true],
       [false, true, false, false, true, false], [true, false, true, true, false, true],
       [false, true, true, false, true, true, false],
       [true, false, false, true, false, false, true]} := rfl

/-- The $16$ palindromic words over `StewartSymbol` occurring as factors of the finite Toeplitz
words $T(t)$, consisting of `[.hole]` together with the image of `stewartBooleanPalindromes` under
`List.map StewartSymbol.ofBool`. -/
def stewartPalindromes : Finset (List StewartSymbol) :=
  insert [.hole] (stewartBooleanPalindromes.image (List.map StewartSymbol.ofBool))

/-- Definitional unfolding of `stewartPalindromes`. -/
theorem stewartPalindromes_def :
    stewartPalindromes =
      insert [.hole] (stewartBooleanPalindromes.image (List.map StewartSymbol.ofBool)) := rfl

/-- There are exactly $15$ boolean palindromes in `stewartBooleanPalindromes`. -/
@[simp, grind =] theorem card_stewartBooleanPalindromes :
    stewartBooleanPalindromes.card = 15 := by decide

/-- There are exactly $16$ palindromes in `stewartPalindromes`. -/
@[simp, grind =] theorem card_stewartPalindromes :
    stewartPalindromes.card = 16 := by decide

/-- Every word in `stewartBooleanPalindromes` is a palindrome. -/
theorem palindrome_of_mem_stewartBooleanPalindromes {w : List Bool}
    (hw : w ∈ stewartBooleanPalindromes) : w.Palindrome := by
  revert w; decide

/-- Every word in `stewartPalindromes` is a palindrome. -/
theorem palindrome_of_mem_stewartPalindromes {w : List StewartSymbol}
    (hw : w ∈ stewartPalindromes) : w.Palindrome := by
  revert w; decide

/-- Every word in `stewartBooleanPalindromes` has length at most $7$. -/
theorem length_le_seven_of_mem_stewartBooleanPalindromes {w : List Bool}
    (hw : w ∈ stewartBooleanPalindromes) : w.length ≤ 7 := by
  revert w; decide

/-- Every word in `stewartPalindromes` has length at most $7$. -/
theorem length_le_seven_of_mem_stewartPalindromes {w : List StewartSymbol}
    (hw : w ∈ stewartPalindromes) : w.length ≤ 7 := by
  revert w; decide

/-- For any boolean word `w : List Bool`, `w.map StewartSymbol.ofBool ∈ stewartPalindromes` if and
only if `w ∈ stewartBooleanPalindromes`. -/
@[simp, grind =] theorem map_ofBool_mem_stewartPalindromes_iff (w : List Bool) :
    w.map StewartSymbol.ofBool ∈ stewartPalindromes ↔ w ∈ stewartBooleanPalindromes := by
  rw [stewartPalindromes, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (hEq | ⟨v, hv, hmap⟩)
    · cases w with
      | nil => cases hEq
      | cons b w' =>
        simp only [List.map_cons, List.cons.injEq] at hEq
        exact absurd hEq.1 (StewartSymbol.ofBool_ne_hole b)
    · exact (List.map_injective_iff.mpr StewartSymbol.ofBool_injective hmap) ▸ hv
  · intro hw
    exact Or.inr ⟨w, hw, rfl⟩

/-! ### 3. Classification of All Palindromic Factors of `stewartWord t` -/

private theorem mem_stewartPalindromes_of_length_le_one {w : List StewartSymbol}
    (hw : w.length ≤ 1) : w ∈ stewartPalindromes := by
  cases w with
  | nil => decide
  | cons s w' => cases List.eq_nil_of_length_eq_zero (by simpa using hw); cases s <;> decide

private theorem fin_ofNat_three_add (n d : ℕ) :
    Fin.ofNat 3 (n + d) = Fin.ofNat 3 n + Fin.ofNat 3 d := Fin.ext (Nat.add_mod n d 3)

private def reflectedResidue (g : StewartPattern) (i0 : Fin 3) (n : ℕ) : Fin 3 :=
  Fin.ofNat 3 (2 * (i0 : ℕ) + n + 2 + (3 - (g.holePos : ℕ)))

private def candidatePalWord (g : StewartPattern) (i0 rRef : Fin 3) (n : ℕ) :
    List StewartSymbol :=
  (List.range n).map fun j ↦
    let r : Fin 3 := i0 + Fin.ofNat 3 j
    if r = g.holePos then g.patternGet rRef else g.patternGet r

private theorem candidatePalWord_mem_stewartPalindromes :
    ∀ (g : StewartPattern) (i0 : Fin 3) (n : Fin 8),
      (candidatePalWord g i0 (reflectedResidue g i0 n.val) n.val).Palindrome →
        candidatePalWord g i0 (reflectedResidue g i0 n.val) n.val ∈ stewartPalindromes := by
  decide

private theorem stewartGet_sym_of_palindrome_of_getElem_eq
    {t : List StewartPattern} {w : List StewartSymbol} {i : ℕ} (hpal : w.Palindrome)
    (hget : ∀ k (hk : k < w.length), stewartGet t (i + k) = w[k])
    {j : ℕ} (hj : j < w.length) :
    stewartGet t (i + j) = stewartGet t (i + (w.length - 1 - j)) := by
  have hj' : w.length - 1 - j < w.length := by omega
  rw [hget j hj, hget (w.length - 1 - j) hj']; exact hpal.getElem_eq_sub hj

private theorem not_two_le_length_of_reflection_mod_eq
    {g : StewartPattern} {t : List StewartPattern} {w : List StewartSymbol} {i : ℕ}
    (hpal : w.Palindrome) (hget : ∀ k (hk : k < w.length), stewartGet (g :: t) (i + k) = w[k])
    (hmod : (2 * i + w.length - 1) % 3 = (2 * (g.holePos : ℕ)) % 3)
    (hn2 : 2 ≤ w.length) : False := by
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  have hex : ∃ j < w.length, (i + j) % 3 ≠ (g.holePos : ℕ) := by
    by_cases h0 : (i + 0) % 3 ≠ (g.holePos : ℕ)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, by omega⟩
  rcases hex with ⟨j, hj, hj_ne⟩
  have hj'_ne : (i + (w.length - 1 - j)) % 3 ≠ (g.holePos : ℕ) := by omega
  have hjj'_ne : (i + j) % 3 ≠ (i + (w.length - 1 - j)) % 3 := by omega
  have hsym := stewartGet_sym_of_palindrome_of_getElem_eq hpal hget hj
  simp only [stewartGet_cons, hj_ne, hj'_ne, ↓reduceIte] at hsym
  exact hjj'_ne (congrArg Fin.val (g.patternGet_injective hsym))

private theorem hole_eval_eq_reflectedResidue_of_reflection_mod_ne
    {g : StewartPattern} {t : List StewartPattern} {w : List StewartSymbol} {i : ℕ}
    (hpal : w.Palindrome) (hget : ∀ k (hk : k < w.length), stewartGet (g :: t) (i + k) = w[k])
    (hmod : (2 * i + w.length - 1) % 3 ≠ (2 * (g.holePos : ℕ)) % 3)
    {j : ℕ} (hj : j < w.length) (hj_hole : (i + j) % 3 = (g.holePos : ℕ)) :
    stewartGet t ((i + j) / 3) =
      g.patternGet (reflectedResidue g (Fin.ofNat 3 i) w.length) := by
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  have hj'_ne : (i + (w.length - 1 - j)) % 3 ≠ (g.holePos : ℕ) := by omega
  have hfin_eq :
      Fin.ofNat 3 (i + (w.length - 1 - j)) = reflectedResidue g (Fin.ofNat 3 i) w.length := by
    apply Fin.ext
    change (i + (w.length - 1 - j)) % 3 =
      (2 * (i % 3) + w.length + 2 + (3 - (g.holePos : ℕ))) % 3
    omega
  have hsym := stewartGet_sym_of_palindrome_of_getElem_eq hpal hget hj
  rw [stewartGet_cons, stewartGet_cons, hfin_eq] at hsym
  simp only [hj_hole, hj'_ne, ↓reduceIte] at hsym; exact hsym

/-- **Every palindromic factor of a finite Stewart word belongs to `stewartPalindromes`**:
if `w` is a palindrome and `w <:+: stewartWord t`, then `w ∈ stewartPalindromes`. -/
theorem mem_stewartPalindromes_of_palindrome_of_infix_stewartWord
    {t : List StewartPattern} {w : List StewartSymbol}
    (hpal : w.Palindrome) (hinf : w <:+: stewartWord t) :
    w ∈ stewartPalindromes := by
  by_cases hle1 : w.length ≤ 1
  · exact mem_stewartPalindromes_of_length_le_one hle1
  have hn2 : 2 ≤ w.length := by omega
  rw [infix_stewartWord_iff] at hinf
  rcases hinf with ⟨i, hi, hget⟩
  cases t with
  | nil => simp only [List.length_nil, pow_zero] at hi; omega
  | cons g t' =>
    by_cases hmod : (2 * i + w.length - 1) % 3 = (2 * (g.holePos : ℕ)) % 3
    · exact False.elim (not_two_le_length_of_reflection_mod_eq hpal hget hmod hn2)
    have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
    have hn_le7 : w.length ≤ 7 := by
      by_contra hgt7
      have hn8 : 8 ≤ w.length := by omega
      let j₀ := (3 + (g.holePos : ℕ) - i % 3) % 3
      have hj₀_mod : (i + j₀) % 3 = (g.holePos : ℕ) := by omega
      let k := (i + j₀) / 3
      have hev0 := hole_eval_eq_reflectedResidue_of_reflection_mod_ne hpal hget hmod
        (j := j₀) (by omega) hj₀_mod
      have hev1 := hole_eval_eq_reflectedResidue_of_reflection_mod_ne hpal hget hmod
        (j := j₀ + 3) (by omega) (by omega)
      have hev2 := hole_eval_eq_reflectedResidue_of_reflection_mod_ne hpal hget hmod
        (j := j₀ + 6) (by omega) (by omega)
      rw [show (i + (j₀ + 3)) / 3 = k + 1 by omega] at hev1
      rw [show (i + (j₀ + 6)) / 3 = k + 2 by omega] at hev2
      cases t' with
      | nil => simp only [List.length_singleton, pow_one] at hi; omega
      | cons g' t'' =>
        exact not_stewartGet_cons_eq_three_adj (hev0.trans hev1.symm) (hev1.trans hev2.symm)
    have hw_eq :
        w = candidatePalWord g (Fin.ofNat 3 i)
          (reflectedResidue g (Fin.ofNat 3 i) w.length) w.length := by
      apply List.ext_getElem (by simp [candidatePalWord])
      intro j hj1 hj2
      rw [← hget j hj1, stewartGet_cons]
      simp only [candidatePalWord, List.getElem_map, List.getElem_range]
      rw [(fin_ofNat_three_add i j).symm]
      have hiff : (i + j) % 3 = (g.holePos : ℕ) ↔ Fin.ofNat 3 (i + j) = g.holePos := by
        rw [Fin.ext_iff]; rfl
      by_cases hhole : (i + j) % 3 = (g.holePos : ℕ)
      · simp only [hhole, hiff.mp hhole, ↓reduceIte]
        exact hole_eval_eq_reflectedResidue_of_reflection_mod_ne hpal hget hmod hj1 hhole
      · simp only [hhole, mt hiff.mpr hhole, ↓reduceIte]
    rw [hw_eq]
    exact candidatePalWord_mem_stewartPalindromes g (Fin.ofNat 3 i) ⟨w.length, by omega⟩
      (hw_eq ▸ hpal)

private def maxPal6Zero : List StewartSymbol := [.zero, .one, .zero, .zero, .one, .zero]
private def maxPal6One : List StewartSymbol := [.one, .zero, .one, .one, .zero, .one]
private def maxPal7Zero : List StewartSymbol := [.zero, .one, .one, .zero, .one, .one, .zero]
private def maxPal7One : List StewartSymbol := [.one, .zero, .zero, .one, .zero, .zero, .one]

private theorem infix_maxPal_of_mem_stewartBooleanPalindromes :
    ∀ w ∈ stewartBooleanPalindromes,
      let ws := w.map StewartSymbol.ofBool
      ws <:+: maxPal6Zero ∨ ws <:+: maxPal6One ∨ ws <:+: maxPal7Zero ∨ ws <:+: maxPal7One := by
  decide

private theorem exists_two_zeros_stewartGet_triple (g₁ g₂ g₃ : StewartPattern) :
    ∃ k ∈ Finset.Icc (1 : ℕ) 24,
      stewartGet [g₁, g₂, g₃] k = .zero ∧ stewartGet [g₁, g₂, g₃] (k + 1) = .zero := by
  simp only [stewartGet_cons, stewartGet_nil]; revert g₁ g₂ g₃; decide

private theorem exists_two_ones_stewartGet_triple (g₁ g₂ g₃ : StewartPattern) :
    ∃ k ∈ Finset.Icc (1 : ℕ) 24,
      stewartGet [g₁, g₂, g₃] k = .one ∧ stewartGet [g₁, g₂, g₃] (k + 1) = .one := by
  simp only [stewartGet_cons, stewartGet_nil]; revert g₁ g₂ g₃; decide

private def expandedWindow8 (g₀ : StewartPattern) (s : StewartSymbol) : List StewartSymbol :=
  (List.range 8).map fun d ↦
    if d = 2 ∨ d = 5 then s else g₀.patternGet (Fin.ofNat 3 ((g₀.holePos : ℕ) + 1 + d))

private theorem expandedWindow8_eq_stewartGet_slice (g₀ : StewartPattern)
    (u : List StewartPattern) {k : ℕ} (hk : 1 ≤ k) {s : StewartSymbol}
    (hs0 : stewartGet u k = s) (hs1 : stewartGet u (k + 1) = s) (d : ℕ) (hd : d < 8) :
    stewartGet (g₀ :: u) (3 * k + (g₀.holePos : ℕ) - 2 + d) =
      (expandedWindow8 g₀ s)[d]'(by simp [expandedWindow8, hd]) := by
  have hg₀ : (g₀.holePos : ℕ) < 3 := g₀.holePos.isLt
  simp only [expandedWindow8, List.getElem_map, List.getElem_range]
  rw [stewartGet_cons]
  by_cases hd25 : d = 2 ∨ d = 5
  · rcases hd25 with rfl | rfl
    · have hmod : (3 * k + (g₀.holePos : ℕ) - 2 + 2) % 3 = (g₀.holePos : ℕ) := by omega
      have hdiv : (3 * k + (g₀.holePos : ℕ) - 2 + 2) / 3 = k := by omega
      simp [hmod, hdiv, hs0]
    · have hmod : (3 * k + (g₀.holePos : ℕ) - 2 + 5) % 3 = (g₀.holePos : ℕ) := by omega
      have hdiv : (3 * k + (g₀.holePos : ℕ) - 2 + 5) / 3 = k + 1 := by omega
      simp [hmod, hdiv, hs1]
  · have hmod : (3 * k + (g₀.holePos : ℕ) - 2 + d) % 3 ≠ (g₀.holePos : ℕ) := by omega
    have hfin : Fin.ofNat 3 (3 * k + (g₀.holePos : ℕ) - 2 + d) =
        Fin.ofNat 3 ((g₀.holePos : ℕ) + 1 + d) := by
      apply Fin.ext
      change (3 * k + (g₀.holePos : ℕ) - 2 + d) % 3 = ((g₀.holePos : ℕ) + 1 + d) % 3; omega
    rw [hfin]; simp only [hmod, hd25, ↓reduceIte]

private theorem expandedWindow8_infix_stewartWord (g₀ : StewartPattern)
    (u : List StewartPattern) (hu : u.length = 3) {k : ℕ} (hk : k ∈ Finset.Icc (1 : ℕ) 24)
    {s : StewartSymbol} (hs0 : stewartGet u k = s) (hs1 : stewartGet u (k + 1) = s) :
    expandedWindow8 g₀ s <:+: stewartWord (g₀ :: u) := by
  rw [Finset.mem_Icc] at hk
  have hg₀ : (g₀.holePos : ℕ) < 3 := g₀.holePos.isLt
  rw [infix_stewartWord_iff]
  refine ⟨3 * k + (g₀.holePos : ℕ) - 2, ?_, fun d hd ↦ ?_⟩
  · simp only [expandedWindow8, List.length_map, List.length_range, List.length_cons, hu]; omega
  · simp only [expandedWindow8, List.length_map, List.length_range] at hd
    exact expandedWindow8_eq_stewartGet_slice g₀ u hk.1 hs0 hs1 d hd

private theorem maxPal_zero_infix_expandedWindow8 :
    ∀ g₀ : StewartPattern,
      maxPal6Zero <:+: expandedWindow8 g₀ .zero ∧ maxPal7One <:+: expandedWindow8 g₀ .zero := by
  decide

private theorem maxPal_one_infix_expandedWindow8 :
    ∀ g₀ : StewartPattern,
      maxPal6One <:+: expandedWindow8 g₀ .one ∧ maxPal7Zero <:+: expandedWindow8 g₀ .one := by
  decide

private theorem eq_quad_of_length_eq_four {α : Type*} {t : List α} (ht : t.length = 4) :
    ∃ g₀ g₁ g₂ g₃ : α, t = [g₀, g₁, g₂, g₃] := by
  rcases t with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | _⟩⟩⟩⟩ <;> simp_all

/-- **Every palindrome in `stewartPalindromes` occurs in `stewartWord t` for every pattern
sequence `t` of length $4$** (`Theorem 5`, second part). -/
theorem infix_stewartWord_of_mem_stewartPalindromes_of_length_eq_four
    {t : List StewartPattern} (ht : t.length = 4)
    {w : List StewartSymbol} (hw : w ∈ stewartPalindromes) :
    w <:+: stewartWord t := by
  rw [stewartPalindromes, Finset.mem_insert, Finset.mem_image] at hw
  rcases hw with rfl | ⟨v, hv, rfl⟩
  · rw [infix_stewartWord_iff]
    refine ⟨holeIndex t, by simpa using holeIndex_lt t, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  · rcases eq_quad_of_length_eq_four ht with ⟨g₀, g₁, g₂, g₃, rfl⟩
    rcases exists_two_zeros_stewartGet_triple g₁ g₂ g₃ with ⟨k₀, hk₀, hz0, hz1⟩
    rcases exists_two_ones_stewartGet_triple g₁ g₂ g₃ with ⟨k₁, hk₁, ho0, ho1⟩
    have hwin0 : expandedWindow8 g₀ .zero <:+: stewartWord [g₀, g₁, g₂, g₃] :=
      expandedWindow8_infix_stewartWord g₀ [g₁, g₂, g₃] rfl hk₀ hz0 hz1
    have hwin1 : expandedWindow8 g₀ .one <:+: stewartWord [g₀, g₁, g₂, g₃] :=
      expandedWindow8_infix_stewartWord g₀ [g₁, g₂, g₃] rfl hk₁ ho0 ho1
    rcases infix_maxPal_of_mem_stewartBooleanPalindromes v hv with h | h | h | h
    · exact h.trans ((maxPal_zero_infix_expandedWindow8 g₀).1.trans hwin0)
    · exact h.trans ((maxPal_one_infix_expandedWindow8 g₀).1.trans hwin1)
    · exact h.trans ((maxPal_one_infix_expandedWindow8 g₀).2.trans hwin1)
    · exact h.trans ((maxPal_zero_infix_expandedWindow8 g₀).2.trans hwin0)

private theorem exists_mem_stewartPalindromes_length_eq :
    ∀ n : Fin 8, ∃ w ∈ stewartPalindromes, w.length = n.val := by decide

/-- A natural number `n` is the length of a palindromic factor of `stewartWord t` for some
finite pattern sequence `t : List StewartPattern` if and only if `n ≤ 7`. -/
theorem exists_palindromic_factor_stewartWord_iff_le_seven (n : ℕ) :
    (∃ (t : List StewartPattern) (w : List StewartSymbol),
      w.length = n ∧ w.Palindrome ∧ w <:+: stewartWord t) ↔ n ≤ 7 := by
  constructor
  · rintro ⟨t, w, rfl, hpal, hinf⟩
    exact length_le_seven_of_mem_stewartPalindromes
      (mem_stewartPalindromes_of_palindrome_of_infix_stewartWord hpal hinf)
  · intro hn
    rcases exists_mem_stewartPalindromes_length_eq ⟨n, by omega⟩ with ⟨w, hw, hlen⟩
    exact ⟨[.a, .a, .a, .a], w, hlen, palindrome_of_mem_stewartPalindromes hw,
      infix_stewartWord_of_mem_stewartPalindromes_of_length_eq_four rfl hw⟩

/-- The `Walnut` automaton `palLengthDFA` accepts a base-$3$ digit word `d : List (Fin 3)` if and
only if `Nat.ofDigits 3 (d.map Fin.val)` is the length of a palindromic factor of `stewartWord t`
for some finite Stewart pattern sequence `t`. -/
theorem mem_accepts_palLengthDFA_iff_exists_palindromic_factor (d : List (Fin 3)) :
    d ∈ palLengthDFA.accepts ↔
      ∃ (t : List StewartPattern) (w : List StewartSymbol),
        w.length = Nat.ofDigits 3 (d.map Fin.val) ∧ w.Palindrome ∧ w <:+: stewartWord t := by
  rw [mem_accepts_palLengthDFA_iff, exists_palindromic_factor_stewartWord_iff_le_seven]

/-! ### 4. Classification of Palindromic Factors of Infinite Stewart Words -/

/-- **Characterization of palindromic factors of infinite Stewart words**: for every hole fill
`fill : Bool`, infinite pattern sequence `t : ℕ → StewartPattern`, and boolean word `w : List Bool`,
`w` is a palindromic factor of `infiniteStewartWord fill t` if and only if
`w ∈ stewartBooleanPalindromes`. -/
theorem palindrome_factor_infiniteStewartWord_iff
    (fill : Bool) (t : ℕ → StewartPattern) (w : List Bool) :
    (w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t) ∧ w.Palindrome) ↔
      w ∈ stewartBooleanPalindromes := by
  constructor
  · rintro ⟨hmem, hpal⟩
    let ℓ := w.length + 3
    have hℓ : 2 ≤ ℓ := by omega
    have hpow : w.length ≤ 3 ^ (ℓ - 2) := by
      rw [show ℓ - 2 = w.length + 1 by omega]
      exact le_of_lt (nat_lt_three_pow_succ w.length)
    have hinf : w.map StewartSymbol.ofBool <:+: stewartWord (prefixPatterns t ℓ) :=
      (mem_oneSidedWordFactors_infiniteStewartWord_iff fill t hℓ w hpow).mp hmem
    have hmem_pal := mem_stewartPalindromes_of_palindrome_of_infix_stewartWord (hpal.map _) hinf
    exact (map_ofBool_mem_stewartPalindromes_iff w).mp hmem_pal
  · intro hw
    have hw7 : w.length ≤ 3 ^ (4 - 2) :=
      le_trans (length_le_seven_of_mem_stewartBooleanPalindromes hw) (by decide)
    have hinf : w.map StewartSymbol.ofBool <:+: stewartWord (prefixPatterns t 4) :=
      infix_stewartWord_of_mem_stewartPalindromes_of_length_eq_four
        (length_prefixPatterns t 4) ((map_ofBool_mem_stewartPalindromes_iff w).mpr hw)
    exact ⟨(mem_oneSidedWordFactors_infiniteStewartWord_iff fill t (by decide) w hw7).mpr hinf,
      palindrome_of_mem_stewartBooleanPalindromes hw⟩

/-- **Characterization of palindromic factors of the infinite Toeplitz limit**: for every
`t : ℕ → StewartPattern` and `w : List StewartSymbol`, `w` is a palindromic factor of
`infiniteToeplitzLimit t` if and only if either `w` is the `StewartSymbol.ofBool` image of some
word in `stewartBooleanPalindromes`, or `w = [.hole]` and `t` has a suffix in `{e, f}^ω`. -/
theorem palindrome_factor_infiniteToeplitzLimit_iff
    (t : ℕ → StewartPattern) (w : List StewartSymbol) :
    (w ∈ InfiniteWord.oneSidedWordFactors (infiniteToeplitzLimit t) ∧ w.Palindrome) ↔
      (∃ v ∈ stewartBooleanPalindromes, w = v.map StewartSymbol.ofBool) ∨
        (w = [.hole] ∧ ∃ K : ℕ, ∀ k ≥ K, t k = .e ∨ t k = .f) := by
  constructor
  · rintro ⟨hmem, hpal⟩
    rw [InfiniteWord.mem_oneSidedWordFactors_iff] at hmem
    simp only [infSlice_eq_map_range] at hmem
    rcases hmem with ⟨i, hi⟩
    let r := max 4 (i + w.length + 1)
    have hi_lt : i + w.length < 3 ^ r :=
      lt_of_lt_of_le (nat_lt_three_pow_succ (i + w.length))
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    rcases exists_pattern_prefix_stewartWord_eq_infiniteToeplitzLimit t r with ⟨h, hpre⟩
    have hinf : w <:+: stewartWord (prefixPatterns t r ++ [h]) := by
      rw [infix_stewartWord_iff]
      refine ⟨i, ?_, fun k hk ↦ ?_⟩
      · simp only [List.length_append, length_prefixPatterns, List.length_singleton]
        exact le_trans (le_of_lt hi_lt) (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
      · have hik : i + k < 3 ^ r := lt_of_lt_of_le (Nat.add_lt_add_left hk i) (le_of_lt hi_lt)
        rw [hpre (i + k) hik]
        have hget := congrArg (fun l : List StewartSymbol ↦ l[k]?) hi
        simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some,
          List.getElem?_eq_getElem hk, Option.some.injEq] at hget
        exact hget
    have hmem_pal := mem_stewartPalindromes_of_palindrome_of_infix_stewartWord hpal hinf
    rw [stewartPalindromes, Finset.mem_insert, Finset.mem_image] at hmem_pal
    rcases hmem_pal with rfl | ⟨v, hv, rfl⟩
    · refine Or.inr ⟨rfl, (exists_infiniteToeplitzLimit_eq_hole_iff t).mp ⟨i, ?_⟩⟩
      simpa using hi
    · exact Or.inl ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨rfl, hK⟩)
    · refine ⟨?_, (palindrome_of_mem_stewartBooleanPalindromes hv).map _⟩
      have hinf : v.map StewartSymbol.ofBool <:+: stewartWord (prefixPatterns t 4) :=
        infix_stewartWord_of_mem_stewartPalindromes_of_length_eq_four
          (length_prefixPatterns t 4) ((map_ofBool_mem_stewartPalindromes_iff v).mpr hv)
      rw [infix_stewartWord_iff] at hinf
      rcases hinf with ⟨i, hi, hget⟩
      simp only [List.length_map, length_prefixPatterns] at hi hget
      rw [InfiniteWord.mem_oneSidedWordFactors_iff]
      simp only [infSlice_eq_map_range]
      refine ⟨i, List.ext_getElem (by simp) fun k _ hk2 ↦ ?_⟩
      simp only [List.length_map] at hk2
      simp only [List.getElem_map, List.getElem_range]
      have hik_lt : i + k < 3 ^ 4 := by omega
      have hik_ne : i + k ≠ holeIndex (prefixPatterns t 4) := by
        intro hEq
        have hhole : stewartGet (prefixPatterns t 4) (i + k) = .hole :=
          hEq ▸ stewartGet_holeIndex (prefixPatterns t 4)
        have hsym := hget k hk2
        rw [List.getElem_map] at hsym
        rw [hsym] at hhole
        exact StewartSymbol.ofBool_ne_hole v[k] hhole
      rw [infiniteToeplitzLimit_eq_stewartGet_of_ne_holeIndex t hik_lt hik_ne]
      simpa only [List.getElem_map] using hget k hk2
    · refine ⟨?_, List.Palindrome.singleton _⟩
      rcases (exists_infiniteToeplitzLimit_eq_hole_iff t).mpr hK with ⟨n, hn⟩
      rw [InfiniteWord.mem_oneSidedWordFactors_iff]
      exact ⟨n, by simp [InfiniteWord.infSlice_one, hn]⟩

end Papers.arxiv_2112_12125
