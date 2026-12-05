module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parviz Gharehbagheri, Sayeed Hamid Haji
   Sayeed Javadi, Parvaneh Asghari, Naser Gharehbagheri, "Binary code optimization",
   arXiv:2110.00917v1, https://arxiv.org/abs/2110.00917v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.InformationTheory.Coding.PrefixFree

import Mathlib.Data.List.Basic

/-!
# Binary Code Optimization: Definitions and Codeword Decomposition (Lemma 1)

This module formalizes Section 2–3 definitions and Lemma 1 (`لم 1`) of Gharehbagheri,
Haji Sayeed Javadi, Asghari, and Gharehbagheri, *"Binary code optimization"* (`arXiv:2110.00917`,
`paper.md:111-115`).

## Main definitions

* `appendBit`, `appendOne` (`تعریف 1`, Definition 1), `appendZero` (`تعریف 2`, Definition 2):
  appending a delimiter bit (`1` or `0`) to binary data `d : List Bool`.
* `IsOneAppended`, `IsZeroAppended`: predicates characterizing 1-appended and 0-appended binary
  strings.
* `shannonWord`, `zeroStarOneWord`, `oneStarZeroWord`: the Shannon-like codewords `0^k 1` (Case 1,
  `حالت اول`) and `1^k 0` (Case 2, `حالت دوم`).
* `shannonLang`, `zeroStarOneLang`, `oneStarZeroLang`: the languages `0* 1` and `1* 0` as
  `Language Bool`.
* `parseShannon`, `parseZeroStarOne`, `parseOneStarZero`: the left-to-right greedy parser from the
  proof of Lemma 1.

## Main results

* `isPrefixFree_shannonLang`, `isUniquelyDecodable_shannonLang` (and specializations for
  `zeroStarOneLang` and `oneStarZeroLang`): both codeword sets are prefix-free and uniquely
  decodable.
* `lemma1_oneAppended_mem_plus`, `lemma1_oneAppended_unique`, `lemma1_oneAppended_iff`:
  every 1-appended binary string admits a unique nonempty decomposition in `{0* 1}+`.
* `lemma1_zeroAppended_mem_plus`, `lemma1_zeroAppended_unique`, `lemma1_zeroAppended_iff`:
  every 0-appended binary string admits a unique nonempty decomposition in `{1* 0}+`.
-/

public section

namespace Papers.arxiv_2110_00917

open InformationTheory
open scoped Computability

/-! ### Bit-appending definitions (Definitions 1 and 2) -/

/-- Append a single delimiter bit `b` to the end of binary data `d`. -/
@[expose] def appendBit (b : Bool) (d : List Bool) : List Bool :=
  d ++ [b]

/-- **Definition 1** (`تعریف 1`, `paper.md:115`): 1-appended binary data (`داده دودویی الحاقی 1`),
obtained by appending bit `1` (`true`) to the end of `d`. -/
@[expose] def appendOne (d : List Bool) : List Bool :=
  appendBit true d

/-- **Definition 2** (`تعریف 2`, `paper.md:115`): 0-appended binary data (`داده دودویی الحاقی 0`),
obtained by appending bit `0` (`false`) to the end of `d`. -/
@[expose] def appendZero (d : List Bool) : List Bool :=
  appendBit false d

/-- A binary string `s` is `b`-appended if it ends with bit `b`. -/
def IsBitAppended (b : Bool) (s : List Bool) : Prop :=
  ∃ d : List Bool, s = appendBit b d

/-- Predicate characterizing 1-appended binary data (**Definition 1**, `paper.md:115`). -/
def IsOneAppended (s : List Bool) : Prop :=
  IsBitAppended true s

/-- Predicate characterizing 0-appended binary data (**Definition 2**, `paper.md:115`). -/
def IsZeroAppended (s : List Bool) : Prop :=
  IsBitAppended false s

@[simp]
theorem length_appendBit (b : Bool) (d : List Bool) : (appendBit b d).length = d.length + 1 := by
  simp [appendBit]

@[simp]
theorem length_appendOne (d : List Bool) : (appendOne d).length = d.length + 1 :=
  length_appendBit true d

@[simp]
theorem length_appendZero (d : List Bool) : (appendZero d).length = d.length + 1 :=
  length_appendBit false d

@[simp]
theorem dropLast_appendBit (b : Bool) (d : List Bool) : (appendBit b d).dropLast = d := by
  simp [appendBit]

@[simp]
theorem dropLast_appendOne (d : List Bool) : (appendOne d).dropLast = d :=
  dropLast_appendBit true d

@[simp]
theorem dropLast_appendZero (d : List Bool) : (appendZero d).dropLast = d :=
  dropLast_appendBit false d

/-- Every `appendBit b d` satisfies `IsBitAppended b`. -/
theorem isBitAppended_appendBit (b : Bool) (d : List Bool) : IsBitAppended b (appendBit b d) :=
  ⟨d, rfl⟩

/-- Every `appendOne d` satisfies `IsOneAppended`. -/
theorem isOneAppended_appendOne (d : List Bool) : IsOneAppended (appendOne d) :=
  ⟨d, rfl⟩

/-- Every `appendZero d` satisfies `IsZeroAppended`. -/
theorem isZeroAppended_appendZero (d : List Bool) : IsZeroAppended (appendZero d) :=
  ⟨d, rfl⟩

/-- Characterization of `IsBitAppended`: a binary string is `b`-appended iff it is nonempty and
its last bit is `b`. -/
theorem isBitAppended_iff (b : Bool) (s : List Bool) :
    IsBitAppended b s ↔ ∃ h : s ≠ [], s.getLast h = b := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨by simp [appendBit], ?_⟩
    simp [appendBit]
  · rintro ⟨hne, hlast⟩
    refine ⟨s.dropLast, ?_⟩
    rw [appendBit, ← hlast, List.dropLast_append_getLast hne]

/-- Characterization of 1-appended binary strings. -/
theorem isOneAppended_iff (s : List Bool) :
    IsOneAppended s ↔ ∃ h : s ≠ [], s.getLast h = true :=
  isBitAppended_iff true s

/-- Characterization of 0-appended binary strings. -/
theorem isZeroAppended_iff (s : List Bool) :
    IsZeroAppended s ↔ ∃ h : s ≠ [], s.getLast h = false :=
  isBitAppended_iff false s

/-! ### Shannon-like codeword families `0* 1` and `1* 0` -/

/-- The `k`-th Shannon-like codeword with delimiter bit `b`: `(!b)^k b`.
For `b = true` this is `0^k 1` (Case 1); for `b = false` this is `1^k 0` (Case 2). -/
@[expose] def shannonWord (b : Bool) (k : ℕ) : List Bool :=
  List.replicate k (!b) ++ [b]

/-- Case 1 Shannon-like codeword `0^k 1` (`1, 01, 001, ...`, `paper.md:111`). -/
@[expose] def zeroStarOneWord (k : ℕ) : List Bool :=
  shannonWord true k

/-- Case 2 Shannon-like codeword `1^k 0` (`0, 10, 110, ...`, `paper.md:111`). -/
@[expose] def oneStarZeroWord (k : ℕ) : List Bool :=
  shannonWord false k

@[simp]
theorem length_shannonWord (b : Bool) (k : ℕ) : (shannonWord b k).length = k + 1 := by
  simp [shannonWord]

@[simp]
theorem length_zeroStarOneWord (k : ℕ) : (zeroStarOneWord k).length = k + 1 :=
  length_shannonWord true k

@[simp]
theorem length_oneStarZeroWord (k : ℕ) : (oneStarZeroWord k).length = k + 1 :=
  length_shannonWord false k

@[simp]
theorem shannonWord_ne_nil (b : Bool) (k : ℕ) : shannonWord b k ≠ [] := by
  simp [shannonWord]

@[simp]
theorem dropLast_shannonWord (b : Bool) (k : ℕ) :
    (shannonWord b k).dropLast = List.replicate k (!b) := by
  simp [shannonWord]

@[simp]
theorem getLast_shannonWord (b : Bool) (k : ℕ) :
    (shannonWord b k).getLast (shannonWord_ne_nil b k) = b := by
  simp [shannonWord]

/-- Bit lookup inside `shannonWord b k`: positions `< k` hold `!b`, and position `k` holds `b`. -/
theorem getElem_shannonWord_lt (b : Bool) (k i : ℕ) (hi : i < k) :
    (shannonWord b k)[i]'(by simp [shannonWord]; omega) = !b := by
  simp [shannonWord, List.getElem_append_left, hi]

/-- The final bit of `shannonWord b k` at index `k` is `b`. -/
theorem getElem_shannonWord_self (b : Bool) (k : ℕ) :
    (shannonWord b k)[k]'(by simp [shannonWord]) = b := by
  simp [shannonWord]

/-- The delimiter bit `b` always belongs to `shannonWord b k`. -/
theorem delim_mem_shannonWord (b : Bool) (k : ℕ) : b ∈ shannonWord b k := by
  simp [shannonWord]

/-- `shannonWord b` is injective in the run length `k`. -/
theorem shannonWord_injective (b : Bool) : Function.Injective (shannonWord b) := by
  intro k₁ k₂ h
  have hlen := congrArg List.length h
  simp only [length_shannonWord] at hlen
  omega

/-- The formal language of Shannon-like codewords with delimiter `b`: `{(!b)^k b | k ∈ ℕ}`. -/
def shannonLang (b : Bool) : Language Bool :=
  Set.range (shannonWord b)

/-- Case 1 Shannon-like codeword language `0* 1` (`paper.md:111,115`). -/
def zeroStarOneLang : Language Bool :=
  shannonLang true

/-- Case 2 Shannon-like codeword language `1* 0` (`paper.md:111,115`). -/
def oneStarZeroLang : Language Bool :=
  shannonLang false

/-- Membership characterization for `shannonLang b`. -/
theorem mem_shannonLang_iff (b : Bool) (w : List Bool) :
    w ∈ shannonLang b ↔ ∃ k : ℕ, w = shannonWord b k := by
  change w ∈ Set.range (shannonWord b) ↔ _
  simp only [Set.mem_range, eq_comm]

/-- Membership characterization for `zeroStarOneLang`. -/
theorem mem_zeroStarOneLang_iff (w : List Bool) :
    w ∈ zeroStarOneLang ↔ ∃ k : ℕ, w = zeroStarOneWord k :=
  mem_shannonLang_iff true w

/-- Membership characterization for `oneStarZeroLang`. -/
theorem mem_oneStarZeroLang_iff (w : List Bool) :
    w ∈ oneStarZeroLang ↔ ∃ k : ℕ, w = oneStarZeroWord k :=
  mem_shannonLang_iff false w

/-- Every `shannonWord b k` belongs to `shannonLang b`. -/
theorem shannonWord_mem_shannonLang (b : Bool) (k : ℕ) :
    shannonWord b k ∈ shannonLang b :=
  ⟨k, rfl⟩

/-- The empty word is not a Shannon-like codeword. -/
theorem nil_notMem_shannonLang (b : Bool) : [] ∉ shannonLang b := by
  rintro ⟨k, hk⟩
  exact shannonWord_ne_nil b k hk

/-- `shannonLang b` coincides with the Kleene-star regular language `{[!b]}* * {[b]}`. -/
theorem shannonLang_eq_kstar_mul (b : Bool) :
    shannonLang b = ({[!b]} : Language Bool)∗ * {[b]} := by
  ext w
  constructor
  · rintro ⟨k, rfl⟩
    refine Language.mem_mul.mpr ⟨List.replicate k (!b), ?_, [b], rfl, rfl⟩
    refine Language.mem_kstar.mpr ⟨List.replicate k [!b], ?_, ?_⟩
    · induction k with
      | zero => rfl
      | succ k ih =>
        simp only [List.replicate_succ, List.flatten_cons, ih, List.singleton_append]
    · intro y hy
      exact List.eq_of_mem_replicate hy
  · intro hw
    rcases Language.mem_mul.mp hw with ⟨u, hu, v, hv, rfl⟩
    rcases Language.mem_kstar.mp hu with ⟨L, rfl, hL⟩
    have hv' : v = [b] := hv
    subst hv'
    refine ⟨L.length, ?_⟩
    have hflat : ∀ M : List (List Bool), (∀ y ∈ M, y = [!b]) →
        M.flatten = List.replicate M.length (!b) := by
      intro M hM
      induction M with
      | nil => rfl
      | cons y ys ih =>
        have hy : y = [!b] := hM y List.mem_cons_self
        have hys : ∀ z ∈ ys, z = [!b] := fun z hz => hM z (List.mem_cons_of_mem y hz)
        simp only [List.flatten_cons, hy, ih hys, List.length_cons, List.replicate_succ,
          List.singleton_append]
    simp [shannonWord, hflat L (fun y hy => hL y hy)]

/-- Case 1 language `zeroStarOneLang` equals `{[false]}* * {[true]}` (`0* 1`). -/
theorem zeroStarOneLang_eq :
    zeroStarOneLang = ({[false]} : Language Bool)∗ * {[true]} :=
  shannonLang_eq_kstar_mul true

/-- Case 2 language `oneStarZeroLang` equals `{[true]}* * {[false]}` (`1* 0`). -/
theorem oneStarZeroLang_eq :
    oneStarZeroLang = ({[true]} : Language Bool)∗ * {[false]} :=
  shannonLang_eq_kstar_mul false

/-- `shannonLang b` is a prefix-free binary code (`InformationTheory.IsPrefixFree`). -/
theorem isPrefixFree_shannonLang (b : Bool) :
    IsPrefixFree (shannonLang b : Set (List Bool)) := by
  rintro x ⟨k₁, rfl⟩ y ⟨k₂, rfl⟩ hpref
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hget := List.IsPrefix.getElem hpref (i := k₁) (by simp)
    rw [getElem_shannonWord_self, getElem_shannonWord_lt b k₂ k₁ hlt] at hget
    cases b <;> cases hget
  · rfl
  · have hlen := hpref.length_le
    simp only [length_shannonWord] at hlen
    omega

/-- `shannonLang b` is uniquely decodable (`InformationTheory.IsUniquelyDecodable`). -/
theorem isUniquelyDecodable_shannonLang (b : Bool) :
    IsUniquelyDecodable (shannonLang b : Set (List Bool)) :=
  (isPrefixFree_shannonLang b).isUniquelyDecodable (nil_notMem_shannonLang b)

/-- Case 1 codewords `0* 1` form a prefix-free code. -/
theorem isPrefixFree_zeroStarOneLang :
    IsPrefixFree (zeroStarOneLang : Set (List Bool)) :=
  isPrefixFree_shannonLang true

/-- Case 1 codewords `0* 1` form a uniquely decodable code. -/
theorem isUniquelyDecodable_zeroStarOneLang :
    IsUniquelyDecodable (zeroStarOneLang : Set (List Bool)) :=
  isUniquelyDecodable_shannonLang true

/-- Case 2 codewords `1* 0` form a prefix-free code. -/
theorem isPrefixFree_oneStarZeroLang :
    IsPrefixFree (oneStarZeroLang : Set (List Bool)) :=
  isPrefixFree_shannonLang false

/-- Case 2 codewords `1* 0` form a uniquely decodable code. -/
theorem isUniquelyDecodable_oneStarZeroLang :
    IsUniquelyDecodable (oneStarZeroLang : Set (List Bool)) :=
  isUniquelyDecodable_shannonLang false

/-! ### Left-to-right greedy parser and Lemma 1 -/

/-- Auxiliary left-to-right scanner with accumulated non-delimiter run length `run`. -/
@[expose] def parseShannonAux (b : Bool) (run : ℕ) : List Bool → List (List Bool)
  | [] => []
  | c :: rest =>
    if c == b then
      shannonWord b run :: parseShannonAux b 0 rest
    else
      parseShannonAux b (run + 1) rest

/-- Left-to-right greedy codeword extractor from the proof of Lemma 1 (`paper.md:115`). -/
@[expose] def parseShannon (b : Bool) (s : List Bool) : List (List Bool) :=
  parseShannonAux b 0 s

/-- Case 1 left-to-right `0* 1` parser (`paper.md:115`). -/
@[expose] def parseZeroStarOne (s : List Bool) : List (List Bool) :=
  parseShannon true s

/-- Case 2 left-to-right `1* 0` parser (`paper.md:115`). -/
@[expose] def parseOneStarZero (s : List Bool) : List (List Bool) :=
  parseShannon false s

private theorem parseShannonAux_mem (b : Bool) (run : ℕ) (s : List Bool) :
    ∀ w ∈ parseShannonAux b run s, w ∈ shannonLang b := by
  induction s generalizing run with
  | nil => intro w hw; cases hw
  | cons c rest ih =>
    intro w hw
    simp only [parseShannonAux] at hw
    split at hw
    · rcases List.mem_cons.mp hw with rfl | hrest
      · exact shannonWord_mem_shannonLang b run
      · exact ih 0 w hrest
    · exact ih (run + 1) w hw

private theorem parseShannonAux_append_delim_ne_nil (b : Bool) (run : ℕ) (d : List Bool) :
    parseShannonAux b run (d ++ [b]) ≠ [] := by
  induction d generalizing run with
  | nil => simp [parseShannonAux]
  | cons c rest ih =>
    simp only [List.cons_append, parseShannonAux]
    split
    · simp
    · exact ih (run + 1)

private theorem flatten_parseShannonAux_append_delim (b : Bool) (run : ℕ) (d : List Bool) :
    (parseShannonAux b run (d ++ [b])).flatten = List.replicate run (!b) ++ (d ++ [b]) := by
  induction d generalizing run with
  | nil =>
    simp [parseShannonAux, shannonWord]
  | cons c rest ih =>
    simp only [List.cons_append, parseShannonAux]
    by_cases hcb : c == b
    · have hc : c = b := beq_iff_eq.mp hcb
      subst hc
      simp only [beq_self_eq_true, ↓reduceIte, List.flatten_cons, ih 0, List.replicate_zero,
        List.nil_append, shannonWord, List.append_assoc, List.singleton_append]
    · have hc : c = !b := by
        cases b <;> cases c <;> simp_all
      subst hc
      have hne : ((!b) == b) = false := by cases b <;> rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, ih (run + 1), List.replicate_succ',
        List.append_assoc, List.singleton_append]

/-- Every codeword extracted by `parseShannon b s` lies in `shannonLang b`. -/
theorem mem_shannonLang_of_mem_parseShannon (b : Bool) (s : List Bool) {w : List Bool}
    (hw : w ∈ parseShannon b s) : w ∈ shannonLang b :=
  parseShannonAux_mem b 0 s w hw

/-- On any `b`-appended string `appendBit b d`, `parseShannon b` produces a nonempty list of
codewords. -/
theorem parseShannon_appendBit_ne_nil (b : Bool) (d : List Bool) :
    parseShannon b (appendBit b d) ≠ [] :=
  parseShannonAux_append_delim_ne_nil b 0 d

/-- On any `b`-appended string `appendBit b d`, flattening `parseShannon b (appendBit b d)`
reconstructs `appendBit b d` verbatim. -/
theorem flatten_parseShannon_appendBit (b : Bool) (d : List Bool) :
    (parseShannon b (appendBit b d)).flatten = appendBit b d := by
  simpa [parseShannon, appendBit] using flatten_parseShannonAux_append_delim b 0 d

/-- The sum of bit-lengths of the parsed codewords of `appendBit b d` equals `d.length + 1`. -/
theorem sum_length_parseShannon_appendBit (b : Bool) (d : List Bool) :
    ((parseShannon b (appendBit b d)).map List.length).sum = d.length + 1 := by
  rw [← List.length_flatten, flatten_parseShannon_appendBit, length_appendBit]

/-- Parsing `appendBit b (List.replicate m b)` produces `m + 1` copies of the 1-bit codeword
`[b]`. -/
theorem parseShannon_appendBit_replicate (b : Bool) (m : ℕ) :
    parseShannon b (appendBit b (List.replicate m b)) = List.replicate (m + 1) [b] := by
  have haux : ∀ k : ℕ, parseShannonAux b 0 (List.replicate k b) = List.replicate k [b] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, parseShannonAux, beq_self_eq_true, ↓reduceIte, ih,
        shannonWord, List.replicate_zero, List.nil_append]
  have hcat : appendBit b (List.replicate m b) = List.replicate (m + 1) b := by
    simp [appendBit, List.replicate_succ']
  rw [parseShannon, hcat, haux]

/-- Parsing `appendBit b (List.replicate m (!b))` produces the single codeword
`shannonWord b m` of length `m + 1`. -/
theorem parseShannon_appendBit_replicate_not (b : Bool) (m : ℕ) :
    parseShannon b (appendBit b (List.replicate m (!b))) = [shannonWord b m] := by
  have haux : ∀ (r k : ℕ),
      parseShannonAux b r (List.replicate k (!b) ++ [b]) = [shannonWord b (r + k)] := by
    intro r k
    induction k generalizing r with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, parseShannonAux, beq_self_eq_true,
        ↓reduceIte, Nat.add_zero]
    | succ k ih =>
      have hne : ((!b) == b) = false := by cases b <;> rfl
      simp only [List.replicate_succ, List.cons_append, parseShannonAux, hne,
        Bool.false_eq_true, ↓reduceIte, ih (r + 1)]
      congr 2
      omega
  simpa only [parseShannon, appendBit, Nat.zero_add] using haux 0 m

/-- If a binary string begins with `!b`, then `parseShannon b (appendBit b ((!b) :: xs))`
contains a codeword of length at least `2`. -/
theorem exists_two_le_length_parseShannon_cons_not (b : Bool) (xs : List Bool) :
    ∃ w ∈ parseShannon b (appendBit b ((!b) :: xs)), 2 ≤ w.length := by
  have hne : ((!b) == b) = false := by cases b <;> rfl
  have hstep : parseShannon b (appendBit b ((!b) :: xs)) = parseShannonAux b 1 (xs ++ [b]) := by
    simp only [parseShannon, appendBit, List.cons_append, parseShannonAux, hne,
      Bool.false_eq_true, ↓reduceIte]
  rw [hstep]
  have haux : ∀ (r : ℕ) (t : List Bool), 1 ≤ r →
      ∃ w ∈ parseShannonAux b r (t ++ [b]), 2 ≤ w.length := by
    intro r t hr
    induction t generalizing r with
    | nil =>
      refine ⟨shannonWord b r, ?_, ?_⟩
      · simp [parseShannonAux]
      · simp [length_shannonWord]; omega
    | cons c cs ih =>
      simp only [List.cons_append, parseShannonAux]
      by_cases hcb : c == b
      · simp only [hcb, ↓reduceIte]
        exact ⟨shannonWord b r, List.mem_cons_self, by simp; omega⟩
      · have hfalse : (c == b) = false := by cases h : (c == b) <;> simp_all
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact ih (r + 1) (by omega)
  exact haux 1 xs le_rfl

/-- **Unified Lemma 1 (language membership)**: every `b`-appended binary string belongs to the
Kleene-plus language `(shannonLang b)+ = shannonLang b * (shannonLang b)*`. -/
theorem lemma1_bitAppended_mem_plus (b : Bool) (d : List Bool) :
    appendBit b d ∈ shannonLang b * (shannonLang b)∗ := by
  have hne := parseShannon_appendBit_ne_nil b d
  cases hL : parseShannon b (appendBit b d) with
  | nil => exact absurd hL hne
  | cons w rest =>
    refine Language.mem_mul.mpr ⟨w, ?_, rest.flatten, ?_, ?_⟩
    · exact mem_shannonLang_of_mem_parseShannon b _ (hL ▸ List.mem_cons_self)
    · exact Language.mem_kstar.mpr ⟨rest, rfl, fun y hy =>
        mem_shannonLang_of_mem_parseShannon b _ (hL ▸ List.mem_cons_of_mem w hy)⟩
    · rw [← List.flatten_cons, ← hL, flatten_parseShannon_appendBit]

/-- **Unified Lemma 1 (unique decomposition)**: every `b`-appended binary string has a unique
nonempty decomposition into independent (uniquely decodable) codewords from `shannonLang b`. -/
theorem lemma1_bitAppended_unique (b : Bool) (d : List Bool) :
    ∃! L : List (List Bool),
      L ≠ [] ∧ (∀ w ∈ L, w ∈ shannonLang b) ∧ L.flatten = appendBit b d := by
  refine ⟨parseShannon b (appendBit b d),
    ⟨parseShannon_appendBit_ne_nil b d,
     fun w hw => mem_shannonLang_of_mem_parseShannon b _ hw,
     flatten_parseShannon_appendBit b d⟩, ?_⟩
  rintro L ⟨_, hmem, hflat⟩
  exact isUniquelyDecodable_shannonLang b L (parseShannon b (appendBit b d)) hmem
    (fun w hw => mem_shannonLang_of_mem_parseShannon b _ hw)
    (hflat.trans (flatten_parseShannon_appendBit b d).symm)

/-- **Unified Lemma 1 (exact characterization)**: a binary string `s` is `b`-appended if and only if
it lies in `{(!b)* b}+`. -/
theorem lemma1_bitAppended_iff (b : Bool) (s : List Bool) :
    IsBitAppended b s ↔ s ∈ shannonLang b * (shannonLang b)∗ := by
  constructor
  · rintro ⟨d, rfl⟩
    exact lemma1_bitAppended_mem_plus b d
  · intro hs
    rcases Language.mem_mul.mp hs with ⟨w, hw, t, ht, rfl⟩
    rcases Language.mem_kstar.mp ht with ⟨L, rfl, hL⟩
    have hflat_ne : (w :: L).flatten ≠ [] := by
      rw [List.flatten_cons]
      intro hnil
      exact nil_notMem_shannonLang b ((List.append_eq_nil_iff.mp hnil).1 ▸ hw)
    have hlast : ((w :: L).flatten).getLast hflat_ne = b := by
      have haux : ∀ (M : List (List Bool)) (hM : M ≠ []),
          (∀ u ∈ M, u ∈ shannonLang b) →
          ∃ hne : M.flatten ≠ [], M.flatten.getLast hne = b := by
        intro M
        induction M with
        | nil => intro h; exact absurd rfl h
        | cons u us ih =>
          intro _ hu
          cases us with
          | nil =>
            rcases hu u List.mem_cons_self with ⟨k, rfl⟩
            exact ⟨by simp, by simp [shannonWord]⟩
          | cons u' us' =>
            obtain ⟨hne', hlast'⟩ := ih (by simp) (fun z hz => hu z (List.mem_cons_of_mem u hz))
            have hne_app : u ++ (u' :: us').flatten ≠ [] :=
              List.append_ne_nil_of_right_ne_nil u hne'
            refine ⟨by rw [List.flatten_cons]; exact hne_app, ?_⟩
            simpa only [List.flatten_cons] using
              (List.getLast_append_of_ne_nil hne_app hne').trans hlast'
      obtain ⟨hne, hl⟩ := haux (w :: L) (by simp) fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hw
        · exact hL u hu'
      exact hl
    exact (isBitAppended_iff b _).mpr ⟨by simpa using hflat_ne, by simpa using hlast⟩

/-- **Lemma 1, Case 1** (`لم 1`, `paper.md:115`): every 1-appended binary string belongs to
`{0* 1}+`. -/
theorem lemma1_oneAppended_mem_plus (d : List Bool) :
    appendOne d ∈ zeroStarOneLang * zeroStarOneLang∗ :=
  lemma1_bitAppended_mem_plus true d

/-- **Lemma 1, Case 1 (uniqueness)** (`لم 1`, `paper.md:115`): every 1-appended binary string is
uniquely representable as a nonempty sequence of independent `0* 1` codewords. -/
theorem lemma1_oneAppended_unique (d : List Bool) :
    ∃! L : List (List Bool),
      L ≠ [] ∧ (∀ w ∈ L, w ∈ zeroStarOneLang) ∧ L.flatten = appendOne d :=
  lemma1_bitAppended_unique true d

/-- **Lemma 1, Case 1 (characterization)**: a binary string is 1-appended iff it belongs to
`{0* 1}+`. -/
theorem lemma1_oneAppended_iff (s : List Bool) :
    IsOneAppended s ↔ s ∈ zeroStarOneLang * zeroStarOneLang∗ :=
  lemma1_bitAppended_iff true s

/-- **Lemma 1, Case 2** (`لم 1`, `paper.md:115`): every 0-appended binary string belongs to
`{1* 0}+`. -/
theorem lemma1_zeroAppended_mem_plus (d : List Bool) :
    appendZero d ∈ oneStarZeroLang * oneStarZeroLang∗ :=
  lemma1_bitAppended_mem_plus false d

/-- **Lemma 1, Case 2 (uniqueness)** (`لم 1`, `paper.md:115`): every 0-appended binary string is
uniquely representable as a nonempty sequence of independent `1* 0` codewords. -/
theorem lemma1_zeroAppended_unique (d : List Bool) :
    ∃! L : List (List Bool),
      L ≠ [] ∧ (∀ w ∈ L, w ∈ oneStarZeroLang) ∧ L.flatten = appendZero d :=
  lemma1_bitAppended_unique false d

/-- **Lemma 1, Case 2 (characterization)**: a binary string is 0-appended iff it belongs to
`{1* 0}+`. -/
theorem lemma1_zeroAppended_iff (s : List Bool) :
    IsZeroAppended s ↔ s ∈ oneStarZeroLang * oneStarZeroLang∗ :=
  lemma1_bitAppended_iff false s

end Papers.arxiv_2110_00917
