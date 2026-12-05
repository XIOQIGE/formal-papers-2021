module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Dal Lago, Reinhard Kahle, and Isabel
   Oitavem, "A Recursion-Theoretic Characterization of the Probabilistic Class PP",
   lipics-mfcs-2021-35, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.35. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring

/-!
# Word Algebra, Step Function `⊞`, and Sorted Function Algebras `ST_P`, `ST_FPSPACE`, `ST_PP`

This module defines the binary word algebra `Word`, the basic operations `ε`, `S₀`, `S₁`, `P`, `C`,
binary arithmetic and the fixed tree-recursion step function `⊞` (`boxplus`), the closure operators
`SC`, `SR`, `STR`, and `TR[⊞]`, and the sorted function algebras `STP`, `STFPSPACE`, and `STPP`
from Dal Lago, Kahle, and Oitavem (LIPIcs MFCS 2021, 35, Sections 2–3).

## Main definitions

* `Word`, `eps`, `s0`, `s1`, `predW`, `condW`, `lastBit`: binary word algebra `𝕎 = {0, 1}*`.
* `wordToNat`, `natToWord`, `readW`, `addW`, `xorPlusW`, `twoPowW`, `shortlexGt`, `threshW`,
  `boxplus`: binary word arithmetic and the `⊞` step function (Section 3.1).
* `SortedFun`, `sortedComp`, `sortedRec`, `sortedTreeRec`, `treeRecBoxplus`: closure operators
  (Definitions 1 and 5).
* `MemSTP`, `STP`, `MemSTFPSPACE`, `STFPSPACE`, `MemSTPP`, `STPP`: the sorted function algebras
  (Definitions 2 and 5).
* `IsBooleanValued`, `booleanPart`, `booleanPartNormal`, `booleanPartUnary`: boolean parts of
  sorted function algebras (Section 4).

## Main results

* `treeRecBoxplus_eq_natToWord_of_ne_nil`: exact evaluation of `TR[⊞]` when `p ≠ ε` and `z ≠ ε`.
* `treeRecBoxplus_nil_eq`: exact threshold evaluation of `TR[⊞]` at `p = ε`, `z ≠ ε`.
* `STP_subset_STFPSPACE`: Proposition 3(2) (`ST_P ⊆ ST_FPSPACE`).
* `STP_subset_STPP`: first inclusion of Remark 6 (`ST_P ⊆ ST_PP`).
-/

public section

namespace Papers.lipics_mfcs_2021_35

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 2.1: The Word Algebra `𝕎` -/

/-- Binary words `{0, 1}*` represented in MSB-first order (`false` = `0`, `true` = `1`). -/
abbrev Word := List Bool

/-- The empty word `ε`. -/
@[expose] def eps : Word := []

/-- Right-append constructor `S₀(x) = x 0`. -/
@[expose] def s0 (w : Word) : Word := w ++ [false]

/-- Right-append constructor `S₁(x) = x 1`. -/
@[expose] def s1 (w : Word) : Word := w ++ [true]

/-- Predecessor `P`: drops the rightmost bit (`P(ε) = ε`, `P(x i) = x`). -/
@[expose] def predW (w : Word) : Word := w.dropLast

/-- Rightmost bit of a word, defaulting to `false` on `ε`. -/
@[expose] def lastBit (w : Word) : Bool := w.getLast?.getD false

/-- Conditional `C(z, x, y₀, y₁)`: returns `x` if `z = ε`, `y₀` if `z = w 0`, `y₁` if `z = w 1`. -/
@[expose] def condW (z x y0 y1 : Word) : Word :=
  match z.getLast? with
  | none => x
  | some false => y0
  | some true => y1

@[simp] theorem length_eps : eps.length = 0 := rfl

theorem eps_eq_nil : eps = [] := rfl

theorem s0_eq_append (w : Word) : s0 w = w ++ [false] := rfl

theorem s1_eq_append (w : Word) : s1 w = w ++ [true] := rfl

theorem predW_eq_dropLast (w : Word) : predW w = w.dropLast := rfl

@[simp] theorem predW_nil : predW [] = [] := rfl

@[simp] theorem predW_append_singleton (w : Word) (b : Bool) : predW (w ++ [b]) = w :=
  List.dropLast_concat

@[simp] theorem predW_eps : predW eps = eps := rfl

@[simp] theorem predW_s0 (w : Word) : predW (s0 w) = w := by
  simp [predW, s0]

@[simp] theorem predW_s1 (w : Word) : predW (s1 w) = w := by
  simp [predW, s1]

@[simp] theorem lastBit_nil : lastBit [] = false := rfl

@[simp] theorem lastBit_singleton (b : Bool) : lastBit [b] = b := rfl

theorem lastBit_eq_reverse_headD (w : Word) : lastBit w = w.reverse.headD false := by
  simp only [lastBit, ← List.head?_reverse]
  cases w.reverse <;> rfl

theorem lastBit_eq_getLastD (w : Word) : lastBit w = w.getLast?.getD false := rfl

@[simp] theorem lastBit_eps : lastBit eps = false := rfl

@[simp] theorem lastBit_append_singleton (w : Word) (b : Bool) :
    lastBit (w ++ [b]) = b := by
  simp [lastBit]

@[simp] theorem lastBit_s0 (w : Word) : lastBit (s0 w) = false :=
  lastBit_append_singleton w false

@[simp] theorem lastBit_s1 (w : Word) : lastBit (s1 w) = true :=
  lastBit_append_singleton w true

@[simp] theorem condW_nil (x y0 y1 : Word) : condW [] x y0 y1 = x := rfl

@[simp] theorem condW_singleton (b : Bool) (x y0 y1 : Word) :
    condW [b] x y0 y1 = if b then y1 else y0 := by
  cases b <;> rfl

theorem condW_eq_ite (z x y0 y1 : Word) :
    condW z x y0 y1 = if z.isEmpty then x else if lastBit z then y1 else y0 := by
  cases h : z.getLast? with
  | none =>
    have hz : z = [] := List.getLast?_eq_none_iff.mp h
    subst hz; rfl
  | some b =>
    have hne : z.isEmpty = false := by
      cases z with
      | nil => simp at h
      | cons _ _ => rfl
    cases b <;> simp [condW, lastBit, h, hne]

theorem condW_eq_getLast? (z x y0 y1 : Word) :
    condW z x y0 y1 =
      match z.getLast? with | none => x | some false => y0 | some true => y1 := rfl

@[simp] theorem condW_eps (x y0 y1 : Word) : condW eps x y0 y1 = x := rfl

@[simp] theorem condW_s0 (z x y0 y1 : Word) : condW (s0 z) x y0 y1 = y0 := by
  simp [condW, s0]

@[simp] theorem condW_s1 (z x y0 y1 : Word) : condW (s1 z) x y0 y1 = y1 := by
  simp [condW, s1]

theorem condW_append_singleton (z x y0 y1 : Word) (b : Bool) :
    condW (z ++ [b]) x y0 y1 = if b then y1 else y0 := by
  cases b <;> simp [condW]

@[simp] theorem length_s0 (w : Word) : (s0 w).length = w.length + 1 := by
  simp [s0]

@[simp] theorem length_s1 (w : Word) : (s1 w).length = w.length + 1 := by
  simp [s1]

@[simp] theorem length_predW (w : Word) : (predW w).length = w.length - 1 := by
  simp [predW]

theorem length_condW_le (z x y0 y1 : Word) :
    (condW z x y0 y1).length ≤ max x.length (max y0.length y1.length) := by
  unfold condW
  cases z.getLast? with
  | none => exact le_max_left _ _
  | some b =>
    cases b
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/-! ### Section 3.1: Binary Arithmetic and the `⊞` Step Function -/

/-- Interpret a binary word as a natural number in MSB-first binary notation, mapping `ε` and
words starting with `0` (`false`) to `0`. -/
@[expose] def wordToNat : Word → ℕ
  | true :: rest => rest.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1
  | _ => 0

/-- Canonical MSB-first binary representation of a natural number (`0 ↦ "0"`, `n > 0 ↦` shortest
binary word starting with `1`). -/
@[expose] def natToWord : ℕ → Word
  | 0 => [false]
  | n + 1 => (Nat.bits (n + 1)).reverse

/-- The unary function `read`: returns `"10"` if the last bit of `w` is `1`, and `"0"` otherwise. -/
@[expose] def readW (w : Word) : Word :=
  if lastBit w then [true, false] else [false]

/-- Binary word addition `+` induced by natural number addition via `wordToNat` and `natToWord`. -/
@[expose] def addW (w v : Word) : Word :=
  natToWord (wordToNat w + wordToNat v)

/-- The binary function `⊕`: `w ⊕ v = read(w) + read(v)`. -/
@[expose] def xorPlusW (w v : Word) : Word :=
  addW (readW w) (readW v)

/-- The binary word representing `2 ^ |z|`: `2 ^ |ε| = "1"` and `2 ^ |z i| = S₀(2 ^ |z|)`. -/
@[expose] def twoPowW (z : Word) : Word :=
  true :: List.replicate z.length false

/-- Lexicographic strict comparison on binary words of equal length (MSB-first, `false < true`). -/
@[expose] def lexGt : Word → Word → Bool
  | [], [] => false
  | b :: bs, c :: cs => if b == c then lexGt bs cs else b && !c
  | _, _ => false

/-- The shortlex strict greater-than order `>` on binary words: first by length, then
lexicographically (`false < true`). -/
@[expose] def shortlexGt (w v : Word) : Bool :=
  decide (v.length < w.length) || (decide (w.length = v.length) && lexGt w v)

/-- The threshold test `#(z, w)`: returns `"1"` if `w > 2 ^ |z|` in shortlex order, else `"0"`. -/
@[expose] def threshW (z w : Word) : Word :=
  if shortlexGt w (twoPowW z) then [true] else [false]

/-- The fixed tree-recursion step function `⊞` (Section 3.1). -/
@[expose] def boxplus (p z w0 w1 : Word) : Word :=
  match z.length with
  | 0 => [false]
  | 1 => if p.isEmpty then threshW z (xorPlusW w0 w1) else xorPlusW w0 w1
  | _ + 2 => if p.isEmpty then threshW z (addW w0 w1) else addW w0 w1

@[simp] theorem wordToNat_nil : wordToNat [] = 0 := rfl

@[simp] theorem wordToNat_cons_false (w : Word) : wordToNat (false :: w) = 0 := rfl

theorem wordToNat_cons_true (w : Word) :
    wordToNat (true :: w) = w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 := rfl

@[simp] theorem natToWord_zero : natToWord 0 = [false] := rfl

theorem natToWord_succ (n : ℕ) : natToWord (n + 1) = (Nat.bits (n + 1)).reverse := rfl

@[simp] theorem lexGt_nil_left (v : Word) : lexGt [] v = false := by
  cases v <;> rfl

@[simp] theorem lexGt_nil_right (w : Word) : lexGt w [] = false := by
  cases w <;> rfl

theorem lexGt_cons_cons (b c : Bool) (bs cs : Word) :
    lexGt (b :: bs) (c :: cs) = if b == c then lexGt bs cs else b && !c := rfl

theorem shortlexGt_eq_or (w v : Word) :
    shortlexGt w v =
      (decide (v.length < w.length) || (decide (w.length = v.length) && lexGt w v)) :=
  rfl

theorem boxplus_length_zero (p w0 w1 : Word) : boxplus p [] w0 w1 = [false] := rfl

theorem boxplus_length_one (p : Word) (b : Bool) (w0 w1 : Word) :
    boxplus p [b] w0 w1 = if p.isEmpty then threshW [b] (xorPlusW w0 w1) else xorPlusW w0 w1 :=
  rfl

theorem boxplus_length_ge_two (p : Word) (a b : Bool) (zs w0 w1 : Word) :
    boxplus p (a :: b :: zs) w0 w1 =
      if p.isEmpty then threshW (a :: b :: zs) (addW w0 w1) else addW w0 w1 := rfl

/-! #### Basic Arithmetic Properties of `wordToNat`, `natToWord`, `shortlexGt`, and `boxplus` -/

private theorem foldl_bin_init (l : List Bool) (init : ℕ) :
    l.foldl (fun acc b => 2 * acc + if b then 1 else 0) init =
      init * 2 ^ l.length + l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [ih (2 * init + if b then 1 else 0), ih (if b then 1 else 0)]
    ring

private theorem bits_reverse_head_true {n : ℕ} (hn : n ≠ 0) :
    ∃ rest : List Bool, (Nat.bits n).reverse = true :: rest := by
  induction n using Nat.binaryRec with
  | zero => exact absurd rfl hn
  | bit b k ih =>
    by_cases hk : k = 0
    · subst hk
      cases b
      · exact absurd rfl hn
      · exact ⟨[], by simp⟩
    · rw [Nat.bits_append_bit k b (fun h => absurd h hk), List.reverse_cons]
      obtain ⟨rest, hrest⟩ := ih hk
      exact ⟨rest ++ [b], by simp [hrest]⟩

private theorem wordToNat_bits_reverse (n : ℕ) (hn : n ≠ 0) :
    wordToNat (Nat.bits n).reverse = n := by
  induction n using Nat.binaryRec with
  | zero => exact absurd rfl hn
  | bit b k ih =>
    by_cases hk : k = 0
    · subst hk
      cases b
      · exact absurd rfl hn
      · rfl
    · rw [Nat.bits_append_bit k b (fun h => absurd h hk), List.reverse_cons]
      obtain ⟨rest, hrest⟩ := bits_reverse_head_true hk
      have ihk := ih hk
      rw [hrest] at ihk ⊢
      simp only [List.cons_append, wordToNat, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [wordToNat] at ihk
      rw [ihk]
      cases b <;> simp [Nat.bit]

/-- `wordToNat` is a left inverse to `natToWord` on all natural numbers. -/
@[simp] theorem wordToNat_natToWord (n : ℕ) : wordToNat (natToWord n) = n := by
  cases n with
  | zero => rfl
  | succ k => exact wordToNat_bits_reverse (k + 1) (Nat.succ_ne_zero k)

/-- `readW` evaluates to `natToWord 2` when the last bit is `1` and `natToWord 0` otherwise. -/
theorem readW_eq_natToWord (w : Word) :
    readW w = natToWord (if lastBit w then 2 else 0) := by
  unfold readW
  cases lastBit w <;> rfl

/-- `wordToNat (readW w)` is `2` if `lastBit w` is `true`, and `0` otherwise. -/
theorem wordToNat_readW (w : Word) :
    wordToNat (readW w) = if lastBit w then 2 else 0 := by
  rw [readW_eq_natToWord, wordToNat_natToWord]

/-- `addW` on canonical binary words corresponds to natural number addition. -/
@[simp] theorem addW_natToWord (a b : ℕ) :
    addW (natToWord a) (natToWord b) = natToWord (a + b) := by
  simp [addW]

/-- `xorPlusW` returns the canonical binary word for `2 * (lastBit w₀ + lastBit w₁)`. -/
theorem xorPlusW_eq_natToWord (w0 w1 : Word) :
    xorPlusW w0 w1 =
      natToWord ((if lastBit w0 then 2 else 0) + (if lastBit w1 then 2 else 0)) := by
  simp [xorPlusW, addW, wordToNat_readW]

/-- The binary word of any even natural number ends in `0` (`false`). -/
theorem lastBit_natToWord_two_mul (k : ℕ) : lastBit (natToWord (2 * k)) = false := by
  cases k with
  | zero => rfl
  | succ m =>
    have hpos : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hpos, natToWord]
    have hbits : Nat.bits ((2 * m + 1) + 1) = false :: Nat.bits (m + 1) := by
      have heq : (2 * m + 1) + 1 = Nat.bit false (m + 1) := by
        simp [Nat.bit]; omega
      rw [heq, Nat.bits_append_bit (m + 1) false (by omega)]
    rw [hbits, List.reverse_cons]
    exact lastBit_append_singleton _ false

private theorem bits_length_bounds {n : ℕ} (hn : n ≠ 0) :
    2 ^ ((Nat.bits n).length - 1) ≤ n ∧ n < 2 ^ (Nat.bits n).length := by
  induction n using Nat.binaryRec with
  | zero => exact absurd rfl hn
  | bit b k ih =>
    by_cases hk : k = 0
    · subst hk
      cases b
      · exact absurd rfl hn
      · decide
    · rw [Nat.bits_append_bit k b (fun h => absurd h hk), List.length_cons]
      obtain ⟨hlo, hhi⟩ := ih hk
      have hpos : 1 ≤ (Nat.bits k).length := by
        obtain ⟨rest, hrest⟩ := bits_reverse_head_true hk
        have := congrArg List.length hrest
        simp only [List.length_reverse, List.length_cons] at this
        omega
      have hsub : (Nat.bits k).length + 1 - 1 = (Nat.bits k).length - 1 + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.pow_succ]
      cases b <;> simp [Nat.bit] <;> omega

/-- Length of `natToWord n` when `n < 2 ^ k` and `1 ≤ k`: at most `k`. -/
theorem length_natToWord_of_lt_two_pow {n k : ℕ} (hk : 1 ≤ k) (hn : n < 2 ^ k) :
    (natToWord n).length ≤ k := by
  cases n with
  | zero => simpa [natToWord] using hk
  | succ m =>
    simp only [natToWord, List.length_reverse]
    obtain ⟨hlo, _⟩ := bits_length_bounds (n := m + 1) (Nat.succ_ne_zero m)
    by_contra hgt
    push Not at hgt
    have hpow : 2 ^ k ≤ 2 ^ ((Nat.bits (m + 1)).length - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- `natToWord n` has length at most `n + 1`. -/
theorem length_natToWord_le (n : ℕ) : (natToWord n).length ≤ n + 1 :=
  length_natToWord_of_lt_two_pow (by omega) (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)))

private theorem lexGt_replicate_false (rest : List Bool) :
    lexGt (true :: rest) (true :: List.replicate rest.length false) = rest.any id := by
  simp only [lexGt, beq_self_eq_true, ↓reduceIte]
  induction rest with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simpa [lexGt, List.replicate_succ] using ih
    · simp [lexGt, List.replicate_succ]

private theorem foldl_bin_pos_iff (l : List Bool) :
    0 < l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 ↔ l.any id = true := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, Nat.mul_zero, Nat.zero_add, foldl_bin_init]
    simp only [List.any_cons, id_eq, Bool.or_eq_true]
    cases b
    · simpa using ih
    · have hpow : 0 < 2 ^ bs.length := Nat.two_pow_pos _
      simp only [↓reduceIte, one_mul, true_or, iff_true]
      omega

private theorem any_id_iff_of_bits_reverse {n : ℕ} {rest : List Bool}
    (h : (Nat.bits n).reverse = true :: rest) :
    rest.any id = true ↔ 2 ^ rest.length < n := by
  have hne : n ≠ 0 := by
    intro h0; subst h0; simp at h
  have hwn : wordToNat (true :: rest) = n := by
    rw [← h]
    exact wordToNat_bits_reverse n hne
  rw [wordToNat, foldl_bin_init, one_mul] at hwn
  rw [← foldl_bin_pos_iff]
  omega

/-- For any `m : ℕ` and any `z : Word`, `shortlexGt (natToWord m) (twoPowW z)` holds if and only
if `2 ^ z.length < m`. -/
theorem shortlexGt_natToWord_twoPowW (m : ℕ) (z : Word) :
    shortlexGt (natToWord m) (twoPowW z) = decide (2 ^ z.length < m) := by
  cases m with
  | zero =>
    unfold shortlexGt natToWord twoPowW
    cases z.length with
    | zero => decide
    | succ k =>
      have h1 : ¬ (k + 1 + 1 < 1) := by omega
      simp [h1]
  | succ n =>
    obtain ⟨rest, hrest⟩ := bits_reverse_head_true (Nat.succ_ne_zero n)
    have hlen : (Nat.bits (n + 1)).length = rest.length + 1 := by
      have := congrArg List.length hrest
      simpa using this
    obtain ⟨hlo, hhi⟩ := bits_length_bounds (n := n + 1) (Nat.succ_ne_zero n)
    rw [hlen] at hlo hhi
    simp only [Nat.add_sub_cancel] at hlo
    have hnat : natToWord (n + 1) = true :: rest := by
      simpa [natToWord] using hrest
    rw [hnat]
    unfold shortlexGt twoPowW
    simp only [List.length_cons, List.length_replicate]
    rcases lt_trichotomy z.length rest.length with hlt | heq | hgt
    · have hpow : 2 ^ z.length < n + 1 := by
        have h1 : 2 ^ (z.length + 1) ≤ 2 ^ rest.length :=
          Nat.pow_le_pow_right (by omega) hlt
        have h2 : 2 ^ z.length < 2 ^ (z.length + 1) :=
          Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
        omega
      simp [hlt, hpow]
    · rw [heq, lexGt_replicate_false]
      simp only [lt_self_iff_false, decide_false, Bool.false_or, decide_true, Bool.true_and]
      exact Bool.eq_iff_iff.mpr
        ((any_id_iff_of_bits_reverse hrest).trans decide_eq_true_iff.symm)
    · have hpow : ¬ (2 ^ z.length < n + 1) := by
        have h1 : 2 ^ (rest.length + 1) ≤ 2 ^ z.length :=
          Nat.pow_le_pow_right (by omega) hgt
        omega
      have hnotlt : ¬ (z.length + 1 < rest.length + 1) := by omega
      have hne : rest.length ≠ z.length := by omega
      simp [hpow, hnotlt, hne]

/-- `threshW z (natToWord m)` returns `[true]` iff `2 ^ z.length < m`, else `[false]`. -/
theorem threshW_natToWord (z : Word) (m : ℕ) :
    threshW z (natToWord m) = if 2 ^ z.length < m then [true] else [false] := by
  simp [threshW, shortlexGt_natToWord_twoPowW]

/-- `boxplus` equation 1 (Section 3.1): `p = ε` and `|z| = 1`. -/
theorem boxplus_eps_singleton (b : Bool) (w0 w1 : Word) :
    boxplus [] [b] w0 w1 = threshW [b] (xorPlusW w0 w1) := rfl

/-- `boxplus` equation 2 (Section 3.1): `p ≠ ε` and `|z| = 1`. -/
theorem boxplus_ne_eps_singleton {p : Word} (hp : p ≠ []) (b : Bool) (w0 w1 : Word) :
    boxplus p [b] w0 w1 = xorPlusW w0 w1 := by
  cases p with
  | nil => exact absurd rfl hp
  | cons _ _ => rfl

/-- `boxplus` equation 3 (Section 3.1): `p = ε` and `z ≠ ε`. -/
theorem boxplus_eps_append {z : Word} (hz : z ≠ []) (b : Bool) (w0 w1 : Word) :
    boxplus [] (z ++ [b]) w0 w1 = threshW (z ++ [b]) (addW w0 w1) := by
  cases z with
  | nil => exact absurd rfl hz
  | cons _ _ => simp [boxplus]

/-- `boxplus` equation 4 (Section 3.1): `p ≠ ε` and `z ≠ ε`. -/
theorem boxplus_ne_eps_append {p z : Word} (hp : p ≠ []) (hz : z ≠ []) (b : Bool)
    (w0 w1 : Word) :
    boxplus p (z ++ [b]) w0 w1 = addW w0 w1 := by
  cases p with
  | nil => exact absurd rfl hp
  | cons _ _ =>
    cases z with
    | nil => exact absurd rfl hz
    | cons _ _ => simp [boxplus]

/-! ### Section 2.2 & Section 3.2: Sorted Functions, Closure Operators, and Algebras -/

/-- A sorted function of arity `(m; n)` taking `m` normal words and `n` safe words. -/
abbrev SortedFun (m n : ℕ) := (Fin m → Word) → (Fin n → Word) → Word

/-- Recursion on notation on the algebra `𝕎`. -/
@[expose] def recNotation {m n : ℕ}
    (g : Word → (Fin m → Word) → (Fin n → Word) → Word)
    (h : Word → (Fin m → Word) → (Fin n → Word) → Word → Word)
    (z : Word) (x : Fin m → Word) (y : Fin n → Word) : Word :=
  z.reverseRecOn (g [] x y) (fun z' b acc => h (z' ++ [b]) x y acc)

@[simp] theorem recNotation_nil {m n : ℕ}
    (g : Word → (Fin m → Word) → (Fin n → Word) → Word)
    (h : Word → (Fin m → Word) → (Fin n → Word) → Word → Word)
    (x : Fin m → Word) (y : Fin n → Word) :
    recNotation g h [] x y = g [] x y := by
  simp [recNotation]

@[simp] theorem recNotation_append_singleton {m n : ℕ}
    (g : Word → (Fin m → Word) → (Fin n → Word) → Word)
    (h : Word → (Fin m → Word) → (Fin n → Word) → Word → Word)
    (z : Word) (b : Bool) (x : Fin m → Word) (y : Fin n → Word) :
    recNotation g h (z ++ [b]) x y = h (z ++ [b]) x y (recNotation g h z x y) := by
  simp [recNotation]

/-- Recursion on notation expressed as a `List.foldl` tracking prefixes of `z`. -/
theorem recNotation_eq_foldl {m n : ℕ}
    (g : Word → (Fin m → Word) → (Fin n → Word) → Word)
    (h : Word → (Fin m → Word) → (Fin n → Word) → Word → Word)
    (z : Word) (x : Fin m → Word) (y : Fin n → Word) :
    recNotation g h z x y =
      (z.foldl (fun st b => (st.1 ++ [b], h (st.1 ++ [b]) x y st.2)) ([], g [] x y)).2 := by
  suffices ∀ w : Word,
      w.foldl (fun st b => (st.1 ++ [b], h (st.1 ++ [b]) x y st.2)) ([], g [] x y) =
        (w, recNotation g h w x y) by
    rw [this z]
  intro w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w' b ih =>
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, recNotation_append_singleton]

/-- Tree-recursion with pointers on the algebra `𝕎`. -/
@[expose] def treeRec {m n : ℕ}
    (g : Word → Word → (Fin m → Word) → (Fin n → Word) → Word)
    (h : Word → Word → (Fin m → Word) → (Fin n → Word) → Word → Word → Word)
    (p z : Word) (x : Fin m → Word) (y : Fin n → Word) : Word :=
  z.reverseRecOn (fun p => g p [] x y)
    (fun z' b ih p => h p (z' ++ [b]) x y (ih (p ++ [false])) (ih (p ++ [true]))) p

@[simp] theorem treeRec_nil {m n : ℕ}
    (g : Word → Word → (Fin m → Word) → (Fin n → Word) → Word)
    (h : Word → Word → (Fin m → Word) → (Fin n → Word) → Word → Word → Word)
    (p : Word) (x : Fin m → Word) (y : Fin n → Word) :
    treeRec g h p [] x y = g p [] x y := by
  simp [treeRec]

@[simp] theorem treeRec_append_singleton {m n : ℕ}
    (g : Word → Word → (Fin m → Word) → (Fin n → Word) → Word)
    (h : Word → Word → (Fin m → Word) → (Fin n → Word) → Word → Word → Word)
    (p z : Word) (b : Bool) (x : Fin m → Word) (y : Fin n → Word) :
    treeRec g h p (z ++ [b]) x y =
      h p (z ++ [b]) x y (treeRec g h (p ++ [false]) z x y)
        (treeRec g h (p ++ [true]) z x y) := by
  simp [treeRec]

/-- Sorted Composition `SC` (Definition 1): `f(x̄; ȳ) = h(r̄(x̄; ); s̄(x̄; ȳ))`. -/
@[expose] def sortedComp {m n k l : ℕ}
    (h : SortedFun k l) (r : Fin k → SortedFun m 0) (s : Fin l → SortedFun m n) :
    SortedFun m n :=
  fun x y => h (fun i => r i x ![]) (fun j => s j x y)

theorem sortedComp_eval {m n k l : ℕ}
    (h : SortedFun k l) (r : Fin k → SortedFun m 0) (s : Fin l → SortedFun m n)
    (x : Fin m → Word) (y : Fin n → Word) :
    sortedComp h r s x y = h (fun i => r i x ![]) (fun j => s j x y) := rfl

/-- Sorted Recursion on Notation `SR` (Definition 1). -/
@[expose] def sortedRec {m n : ℕ}
    (g : SortedFun (m + 1) n) (h : SortedFun (m + 1) (n + 1)) :
    SortedFun (m + 1) n :=
  fun x y =>
    recNotation
      (fun z xs ys => g (Fin.cons z xs) ys)
      (fun z xs ys acc => h (Fin.cons z xs) (Fin.snoc ys acc))
      (x 0) (fun i => x i.succ) y

theorem sortedRec_eval {m n : ℕ}
    (g : SortedFun (m + 1) n) (h : SortedFun (m + 1) (n + 1))
    (x : Fin (m + 1) → Word) (y : Fin n → Word) :
    sortedRec g h x y =
      recNotation
        (fun z xs ys => g (Fin.cons z xs) ys)
        (fun z xs ys acc => h (Fin.cons z xs) (Fin.snoc ys acc))
        (x 0) (fun i => x i.succ) y := rfl

/-- Sorted Tree-Recursion `STR` (Definition 1). -/
@[expose] def sortedTreeRec {m n : ℕ}
    (g : SortedFun (m + 2) n) (h : SortedFun (m + 2) (n + 2)) :
    SortedFun (m + 2) n :=
  fun x y =>
    treeRec
      (fun p z xs ys => g (Fin.cons p (Fin.cons z xs)) ys)
      (fun p z xs ys l r => h (Fin.cons p (Fin.cons z xs)) (Fin.snoc (Fin.snoc ys l) r))
      (x 0) (x 1) (fun i => x i.succ.succ) y

/-- Tree-recursion with fixed step function `⊞`, `TR[⊞]` (Definition 5). -/
@[expose] def treeRecBoxplus {m : ℕ} (g : SortedFun (m + 2) 0) : SortedFun (m + 2) 0 :=
  fun x _ =>
    treeRec
      (fun p z xs _ => g (Fin.cons p (Fin.cons z xs)) ![])
      (fun p z _ _ l r => boxplus p z l r)
      (x 0) (x 1) (fun i => x i.succ.succ) ![]

@[simp] theorem sortedRec_nil {m n : ℕ}
    (g : SortedFun (m + 1) n) (h : SortedFun (m + 1) (n + 1))
    (xs : Fin m → Word) (ys : Fin n → Word) :
    sortedRec g h (Fin.cons [] xs) ys = g (Fin.cons [] xs) ys := by
  simp [sortedRec]

@[simp] theorem sortedRec_append_singleton {m n : ℕ}
    (g : SortedFun (m + 1) n) (h : SortedFun (m + 1) (n + 1))
    (z : Word) (b : Bool) (xs : Fin m → Word) (ys : Fin n → Word) :
    sortedRec g h (Fin.cons (z ++ [b]) xs) ys =
      h (Fin.cons (z ++ [b]) xs) (Fin.snoc ys (sortedRec g h (Fin.cons z xs) ys)) := by
  simp [sortedRec]

@[simp] theorem sortedTreeRec_nil {m n : ℕ}
    (g : SortedFun (m + 2) n) (h : SortedFun (m + 2) (n + 2))
    (p : Word) (xs : Fin m → Word) (ys : Fin n → Word) :
    sortedTreeRec g h (Fin.cons p (Fin.cons [] xs)) ys =
      g (Fin.cons p (Fin.cons [] xs)) ys := by
  simp [sortedTreeRec]

@[simp] theorem sortedTreeRec_append_singleton {m n : ℕ}
    (g : SortedFun (m + 2) n) (h : SortedFun (m + 2) (n + 2))
    (p z : Word) (b : Bool) (xs : Fin m → Word) (ys : Fin n → Word) :
    sortedTreeRec g h (Fin.cons p (Fin.cons (z ++ [b]) xs)) ys =
      h (Fin.cons p (Fin.cons (z ++ [b]) xs))
        (Fin.snoc (Fin.snoc ys (sortedTreeRec g h (Fin.cons (p ++ [false]) (Fin.cons z xs)) ys))
          (sortedTreeRec g h (Fin.cons (p ++ [true]) (Fin.cons z xs)) ys)) := by
  simp [sortedTreeRec]

@[simp] theorem treeRecBoxplus_nil {m : ℕ} (g : SortedFun (m + 2) 0)
    (p : Word) (xs : Fin m → Word) :
    treeRecBoxplus g (Fin.cons p (Fin.cons [] xs)) ![] =
      g (Fin.cons p (Fin.cons [] xs)) ![] := by
  simp [treeRecBoxplus]

@[simp] theorem treeRecBoxplus_append_singleton {m : ℕ} (g : SortedFun (m + 2) 0)
    (p z : Word) (b : Bool) (xs : Fin m → Word) :
    treeRecBoxplus g (Fin.cons p (Fin.cons (z ++ [b]) xs)) ![] =
      boxplus p (z ++ [b])
        (treeRecBoxplus g (Fin.cons (p ++ [false]) (Fin.cons z xs)) ![])
        (treeRecBoxplus g (Fin.cons (p ++ [true]) (Fin.cons z xs)) ![]) := by
  simp [treeRecBoxplus]

/-! #### Exact Evaluation of `TR[⊞]` (Section 3.2, Figures 1–2) -/

private theorem acceptCount_succ_left {α : Type} (V : α × List Bool → Bool) (a : α) (n : ℕ) :
    acceptCount V a (n + 1) =
      acceptCount (fun x => V (x.1, false :: x.2)) a n +
        acceptCount (fun x => V (x.1, true :: x.2)) a n := by
  rw [Nat.add_comm, acceptCount_add]
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by fin_cases i; rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, List.ofFn_succ, List.ofFn_zero,
    List.cons_append, List.nil_append]
  exact Nat.add_comm _ _

private theorem acceptCount_one {α : Type} (V : α × List Bool → Bool) (a : α) :
    acceptCount V a 1 =
      (if V (a, [false]) = true then 1 else 0) + (if V (a, [true]) = true then 1 else 0) := by
  rw [acceptCount_succ_left V a 0, acceptCount_zero, acceptCount_zero]

/-- When `p ≠ ε` and `z ≠ ε`, `TR[⊞](g)(p, z, x̄; )` evaluates to the canonical binary word of
`2 * acceptCount`, counting all length-`|z|` extensions `q` of `p` where `g(p ++ q, ε, x̄; )`
ends in `1` (Figure 2(b)). -/
theorem treeRecBoxplus_eq_natToWord_of_ne_nil {m : ℕ} (g : SortedFun (m + 2) 0)
    (xs : Fin m → Word) {p z : Word} (hp : p ≠ []) (hz : z ≠ []) :
    treeRecBoxplus g (Fin.cons p (Fin.cons z xs)) ![] =
      natToWord (2 * acceptCount
        (fun x : (Word × (Fin m → Word)) × Word =>
          lastBit (g (Fin.cons (x.1.1 ++ x.2) (Fin.cons [] x.1.2)) ![]))
        (p, xs) z.length) := by
  induction z using List.reverseRecOn generalizing p with
  | nil => exact absurd rfl hz
  | append_singleton z' b ih =>
    rw [treeRecBoxplus_append_singleton]
    cases hz' : z' with
    | nil =>
      simp only [List.nil_append, List.length_singleton]
      rw [boxplus_ne_eps_singleton hp, treeRecBoxplus_nil, treeRecBoxplus_nil,
        xorPlusW_eq_natToWord, acceptCount_one]
      congr 1
      split_ifs <;> omega
    | cons _ _ =>
      have hz'ne : z' ≠ [] := by simp [hz']
      rw [← hz']
      rw [boxplus_ne_eps_append hp hz'ne b]
      rw [ih (by simp) hz'ne, ih (by simp) hz'ne, addW_natToWord]
      simp only [List.length_append, List.length_singleton]
      rw [acceptCount_succ_left]
      congr 1
      have hl :
          acceptCount
            (fun x : (Word × (Fin m → Word)) × Word =>
              lastBit (g (Fin.cons (x.1.1 ++ false :: x.2) (Fin.cons [] x.1.2)) ![]))
            (p, xs) z'.length =
          acceptCount
            (fun x : (Word × (Fin m → Word)) × Word =>
              lastBit (g (Fin.cons (x.1.1 ++ x.2) (Fin.cons [] x.1.2)) ![]))
            (p ++ [false], xs) z'.length := by
        unfold acceptCount
        congr 1
        ext w
        simp [List.append_assoc]
      have hr :
          acceptCount
            (fun x : (Word × (Fin m → Word)) × Word =>
              lastBit (g (Fin.cons (x.1.1 ++ true :: x.2) (Fin.cons [] x.1.2)) ![]))
            (p, xs) z'.length =
          acceptCount
            (fun x : (Word × (Fin m → Word)) × Word =>
              lastBit (g (Fin.cons (x.1.1 ++ x.2) (Fin.cons [] x.1.2)) ![]))
            (p ++ [true], xs) z'.length := by
        unfold acceptCount
        congr 1
        ext w
        simp [List.append_assoc]
      rw [hl, hr]
      omega

/-- When `p ≠ ε` and `z ≠ ε`, the last bit of `TR[⊞](g)(p, z, x̄; )` is always `0` (`false`). -/
theorem lastBit_treeRecBoxplus_of_ne_nil {m : ℕ} (g : SortedFun (m + 2) 0)
    (xs : Fin m → Word) {p z : Word} (hp : p ≠ []) (hz : z ≠ []) :
    lastBit (treeRecBoxplus g (Fin.cons p (Fin.cons z xs)) ![]) = false := by
  rw [treeRecBoxplus_eq_natToWord_of_ne_nil g xs hp hz]
  exact lastBit_natToWord_two_mul _

/-- At the root `p = ε` with `z ≠ ε`, `TR[⊞](g)(ε, z, x̄; )` returns `[true]` if strictly more
than half of the `2 ^ |z|` leaves `g(q, ε, x̄; )` (`|q| = |z|`) end in `1`, and `[false]`
otherwise (Figure 2(a)). -/
theorem treeRecBoxplus_nil_eq {m : ℕ} (g : SortedFun (m + 2) 0)
    (xs : Fin m → Word) {z : Word} (hz : z ≠ []) :
    treeRecBoxplus g (Fin.cons [] (Fin.cons z xs)) ![] =
      if 2 ^ z.length < 2 * acceptCount
          (fun x : (Fin m → Word) × Word =>
            lastBit (g (Fin.cons x.2 (Fin.cons [] x.1)) ![]))
          xs z.length
      then [true] else [false] := by
  induction z using List.reverseRecOn with
  | nil => exact absurd rfl hz
  | append_singleton z' b _ =>
    rw [treeRecBoxplus_append_singleton]
    cases hz' : z' with
    | nil =>
      simp only [List.nil_append, List.length_singleton]
      rw [boxplus_eps_singleton, treeRecBoxplus_nil, treeRecBoxplus_nil,
        xorPlusW_eq_natToWord, threshW_natToWord]
      simp only [List.length_singleton, acceptCount_one]
      have heq :
          (if lastBit (g (Fin.cons [false] (Fin.cons [] xs)) ![]) = true then 2 else 0) +
          (if lastBit (g (Fin.cons [true] (Fin.cons [] xs)) ![]) = true then 2 else 0) =
          2 * ((if lastBit (g (Fin.cons [false] (Fin.cons [] xs)) ![]) = true then 1 else 0) +
               (if lastBit (g (Fin.cons [true] (Fin.cons [] xs)) ![]) = true then 1 else 0)) := by
        split_ifs <;> omega
      rw [heq]
    | cons _ _ =>
      have hz'ne : z' ≠ [] := by simp [hz']
      rw [← hz']
      rw [boxplus_eps_append hz'ne b]
      rw [treeRecBoxplus_eq_natToWord_of_ne_nil g xs (by simp) hz'ne,
        treeRecBoxplus_eq_natToWord_of_ne_nil g xs (by simp) hz'ne,
        addW_natToWord, threshW_natToWord]
      simp only [List.length_append, List.length_singleton]
      have hl :
          acceptCount
            (fun x : (Word × (Fin m → Word)) × Word =>
              lastBit (g (Fin.cons (x.1.1 ++ x.2) (Fin.cons [] x.1.2)) ![]))
            ([] ++ [false], xs) z'.length =
          acceptCount
            (fun x : (Fin m → Word) × Word =>
              lastBit (g (Fin.cons (false :: x.2) (Fin.cons [] x.1)) ![]))
            xs z'.length := by
        unfold acceptCount
        congr 1
      have hr :
          acceptCount
            (fun x : (Word × (Fin m → Word)) × Word =>
              lastBit (g (Fin.cons (x.1.1 ++ x.2) (Fin.cons [] x.1.2)) ![]))
            ([] ++ [true], xs) z'.length =
          acceptCount
            (fun x : (Fin m → Word) × Word =>
              lastBit (g (Fin.cons (true :: x.2) (Fin.cons [] x.1)) ![]))
            xs z'.length := by
        unfold acceptCount
        congr 1
      simp only [acceptCount_succ_left, hl, hr, Nat.mul_add]

/-- When `g` is boolean-valued (`[false]` or `[true]`), `treeRecBoxplus_nil_eq` holds even at
`z = []` (`ε`). -/
theorem treeRecBoxplus_nil_eq_of_boolean {m : ℕ} {g : SortedFun (m + 2) 0}
    (hg : ∀ x, g x ![] = [false] ∨ g x ![] = [true]) (xs : Fin m → Word) (z : Word) :
    treeRecBoxplus g (Fin.cons [] (Fin.cons z xs)) ![] =
      if 2 ^ z.length < 2 * acceptCount
          (fun x : (Fin m → Word) × Word =>
            lastBit (g (Fin.cons x.2 (Fin.cons [] x.1)) ![]))
          xs z.length
      then [true] else [false] := by
  by_cases hz : z = []
  · subst hz
    rw [treeRecBoxplus_nil, List.length_nil, acceptCount_zero]
    rcases hg (Fin.cons [] (Fin.cons [] xs)) with h | h <;> simp [h, lastBit]
  · exact treeRecBoxplus_nil_eq g xs hz

/-- At `p = ε`, `z ≠ ε`, `TR[⊞](g)` depends only on `lastBit` of `g`. -/
theorem treeRecBoxplus_nil_eq_of_lastBit_eq {m : ℕ} {g₁ g₂ : SortedFun (m + 2) 0}
    (hlast : ∀ p xs,
      lastBit (g₁ (Fin.cons p (Fin.cons [] xs)) ![]) =
        lastBit (g₂ (Fin.cons p (Fin.cons [] xs)) ![]))
    (xs : Fin m → Word) {z : Word} (hz : z ≠ []) :
    treeRecBoxplus g₁ (Fin.cons [] (Fin.cons z xs)) ![] =
      treeRecBoxplus g₂ (Fin.cons [] (Fin.cons z xs)) ![] := by
  rw [treeRecBoxplus_nil_eq g₁ xs hz, treeRecBoxplus_nil_eq g₂ xs hz]
  have hcnt :
      acceptCount (fun x : (Fin m → Word) × Word =>
        lastBit (g₁ (Fin.cons x.2 (Fin.cons [] x.1)) ![])) xs z.length =
      acceptCount (fun x : (Fin m → Word) × Word =>
        lastBit (g₂ (Fin.cons x.2 (Fin.cons [] x.1)) ![])) xs z.length :=
    acceptCount_congr (fun w => hlast w xs) _
  rw [hcnt]

/-! ### Definitions 2 & 5: Initial Functions and Algebras `ST_P`, `ST_FPSPACE`, `ST_PP` -/

/-- The initial sorted functions `ℐ` (Definition 2): `ε`, `S₀`, `S₁`, `P`, `C`, and projections
over both input sorts. -/
inductive IsInitial : ∀ {m n : ℕ}, SortedFun m n → Prop
  | eps : IsInitial (m := 0) (n := 0) (fun _ _ => eps)
  | s0 : IsInitial (m := 0) (n := 1) (fun _ y => s0 (y 0))
  | s1 : IsInitial (m := 0) (n := 1) (fun _ y => s1 (y 0))
  | pred : IsInitial (m := 0) (n := 1) (fun _ y => predW (y 0))
  | cond : IsInitial (m := 0) (n := 4) (fun _ y => condW (y 0) (y 1) (y 2) (y 3))
  | projNormal {m n : ℕ} (i : Fin m) : IsInitial (m := m) (n := n) (fun x _ => x i)
  | projSafe {m n : ℕ} (j : Fin n) : IsInitial (m := m) (n := n) (fun _ y => y j)

/-- Membership in `ST_P`: closure of `ℐ` under `SC` and `SR` (Definition 2(1)). -/
inductive MemSTP : ∀ {m n : ℕ}, SortedFun m n → Prop
  | of_initial {m n : ℕ} {f : SortedFun m n} (h : IsInitial f) : MemSTP f
  | comp {m n k l : ℕ} {h : SortedFun k l} {r : Fin k → SortedFun m 0}
      {s : Fin l → SortedFun m n} (hh : MemSTP h) (hr : ∀ i, MemSTP (r i))
      (hs : ∀ j, MemSTP (s j)) : MemSTP (sortedComp h r s)
  | srec {m n : ℕ} {g : SortedFun (m + 1) n} {h : SortedFun (m + 1) (n + 1)}
      (hg : MemSTP g) (hh : MemSTP h) : MemSTP (sortedRec g h)

/-- Membership in `ST_FPSPACE`: closure of `ℐ` under `SC` and `STR` (Definition 2(2)). -/
inductive MemSTFPSPACE : ∀ {m n : ℕ}, SortedFun m n → Prop
  | of_initial {m n : ℕ} {f : SortedFun m n} (h : IsInitial f) : MemSTFPSPACE f
  | comp {m n k l : ℕ} {h : SortedFun k l} {r : Fin k → SortedFun m 0}
      {s : Fin l → SortedFun m n} (hh : MemSTFPSPACE h) (hr : ∀ i, MemSTFPSPACE (r i))
      (hs : ∀ j, MemSTFPSPACE (s j)) : MemSTFPSPACE (sortedComp h r s)
  | treeRec {m n : ℕ} {g : SortedFun (m + 2) n} {h : SortedFun (m + 2) (n + 2)}
      (hg : MemSTFPSPACE g) (hh : MemSTFPSPACE h) : MemSTFPSPACE (sortedTreeRec g h)

/-- Membership in `ST_PP`: closure of `ST_P` under `SC_P` and `TR[⊞]` (Definition 5). -/
inductive MemSTPP : ∀ {m n : ℕ}, SortedFun m n → Prop
  | of_stp {m n : ℕ} {f : SortedFun m n} (h : MemSTP f) : MemSTPP f
  | compP {m n k l : ℕ} {h : SortedFun k l} {r : Fin k → SortedFun m 0}
      {s : Fin l → SortedFun m n} (hh : MemSTPP h) (hr : ∀ i, MemSTP (r i))
      (hs : ∀ j, MemSTP (s j)) : MemSTPP (sortedComp h r s)
  | trBoxplus {m : ℕ} {g : SortedFun (m + 2) 0} (hg : MemSTP g) :
      MemSTPP (treeRecBoxplus g)

/-- The class `ST_P` at arity `(m; n)`. -/
@[expose] def STP (m n : ℕ) : Set (SortedFun m n) := {f | MemSTP f}

/-- The class `ST_FPSPACE` at arity `(m; n)`. -/
@[expose] def STFPSPACE (m n : ℕ) : Set (SortedFun m n) := {f | MemSTFPSPACE f}

/-- The class `ST_PP` at arity `(m; n)`. -/
@[expose] def STPP (m n : ℕ) : Set (SortedFun m n) := {f | MemSTPP f}

/-- A sorted function is boolean-valued if every output is `"0"` (`[false]`) or `"1"` (`[true]`). -/
@[expose] def IsBooleanValued {m n : ℕ} (f : SortedFun m n) : Prop :=
  ∀ x y, f x y = [false] ∨ f x y = [true]

/-- The boolean part `ℬ(C)` of a class of sorted functions of arity `(m; n)`. -/
@[expose] def booleanPart {m n : ℕ} (C : Set (SortedFun m n)) :
    Set (Set ((Fin m → Word) × (Fin n → Word))) :=
  {A | ∃ f ∈ C, IsBooleanValued f ∧ ∀ p, p ∈ A ↔ f p.1 p.2 = [true]}

/-- The normal-input boolean part `ℬ(C)` of a class of sorted functions of arity `(m; 0)`. -/
@[expose] def booleanPartNormal {m : ℕ} (C : Set (SortedFun m 0)) :
    Set (Set (Fin m → Word)) :=
  {A | ∃ f ∈ C, IsBooleanValued f ∧ ∀ x, x ∈ A ↔ f x ![] = [true]}

/-- The unary boolean part `ℬ(ST_PP)` as a set of languages over binary words `Word`. -/
@[expose] def booleanPartUnary : Set (Set Word) :=
  {A | ∃ f ∈ STPP 1 0, IsBooleanValued f ∧ ∀ w, w ∈ A ↔ f (fun _ => w) ![] = [true]}

/-! ### Proposition 3(2) & Remark 6 (first inclusion): `ST_P ⊆ ST_FPSPACE` and `ST_P ⊆ ST_PP` -/

/-- **Proposition 3(2)**: `ST_P ⊆ ST_FPSPACE` as classes of input-sorted functions. -/
theorem STP_subset_STFPSPACE (m n : ℕ) : STP m n ⊆ STFPSPACE m n := by
  intro f hf
  induction hf with
  | of_initial h => exact .of_initial h
  | comp _ _ _ ihh ihr ihs => exact .comp ihh ihr ihs
  | @srec m n g h _ _ ihg ihh =>
    -- Embed `SR g h` into `STR g' h'` ignoring pointer `p` and right recursive call `r`.
    let g' : SortedFun (m + 2) n :=
      sortedComp g (fun i => fun x _ => x i.succ) (fun j => fun _ y => y j)
    let h' : SortedFun (m + 2) (n + 2) :=
      sortedComp h (fun i => fun x _ => x i.succ)
        (Fin.snoc (fun j : Fin n => fun _ (y : Fin (n + 2) → Word) => y j.castSucc.castSucc)
          (fun _ (y : Fin (n + 2) → Word) => y (Fin.castSucc (Fin.last n))))
    have hg' : MemSTFPSPACE g' :=
      .comp ihg (fun i => .of_initial (.projNormal i.succ))
        (fun j => .of_initial (.projSafe j))
    have hh' : MemSTFPSPACE h' := by
      refine .comp ihh (fun i => .of_initial (.projNormal i.succ)) (fun j => ?_)
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · simpa only [Fin.snoc_last] using
          MemSTFPSPACE.of_initial (.projSafe (Fin.castSucc (Fin.last n)))
      · simpa only [Fin.snoc_castSucc] using
          MemSTFPSPACE.of_initial (.projSafe j₀.castSucc.castSucc)
    have htr : MemSTFPSPACE (sortedTreeRec g' h') := .treeRec hg' hh'
    let epsM : SortedFun (m + 1) 0 :=
      sortedComp (fun _ _ => eps) Fin.elim0 Fin.elim0
    have hepsM : MemSTFPSPACE epsM :=
      .comp (.of_initial .eps) (fun i => i.elim0) (fun j => j.elim0)
    have hcomp : MemSTFPSPACE (sortedComp (sortedTreeRec g' h')
        (Fin.cons epsM (fun i => fun x _ => x i)) (fun j => fun _ y => y j)) :=
      .comp htr
        (fun i => Fin.cases hepsM (fun j => .of_initial (.projNormal j)) i)
        (fun j => .of_initial (.projSafe j))
    have heq :
        sortedComp (sortedTreeRec g' h')
          (Fin.cons epsM (fun i => fun x _ => x i)) (fun j => fun _ y => y j) =
        sortedRec g h := by
      funext x y
      have hmain : ∀ (z p : Word) (xs : Fin m → Word),
          sortedTreeRec g' h' (Fin.cons p (Fin.cons z xs)) y =
            sortedRec g h (Fin.cons z xs) y := by
        intro z
        induction z using List.reverseRecOn with
        | nil =>
          intro p xs
          simp only [sortedTreeRec_nil, sortedRec_nil, g', sortedComp]
          rfl
        | append_singleton z' b ih =>
          intro p xs
          rw [sortedTreeRec_append_singleton, sortedRec_append_singleton]
          dsimp only [h', sortedComp]
          congr 1
          funext j
          refine Fin.lastCases ?_ (fun j₀ => ?_) j
          · simp only [Fin.snoc_last]
            simpa only [Fin.snoc_castSucc, Fin.snoc_last] using ih (p ++ [false]) xs
          · simp only [Fin.snoc_castSucc]
      have hx : (Fin.cons (epsM x ![]) (fun i => x i) : Fin (m + 2) → Word) =
          Fin.cons ([] : Word) (Fin.cons (x 0) (fun i : Fin m => x i.succ)) := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        refine Fin.cases rfl (fun _ => rfl) j
      have hx2 : x = Fin.cons (x 0) (fun i : Fin m => x i.succ) := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      change sortedTreeRec g' h' (Fin.cons (epsM x ![]) (fun i => x i)) y = sortedRec g h x y
      rw [hx, hmain (x 0) [] (fun i : Fin m => x i.succ), ← hx2]
    exact heq ▸ hcomp

/-- First inclusion of **Remark 6**: `ST_P ⊆ ST_PP`. -/
theorem STP_subset_STPP (m n : ℕ) : STP m n ⊆ STPP m n :=
  fun _ hf => MemSTPP.of_stp hf

end Papers.lipics_mfcs_2021_35
