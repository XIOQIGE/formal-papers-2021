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

public import Mathlib.Data.List.Palindrome
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2110_00917.Defs

import Mathlib.Data.List.Count
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort

/-!
# Binary Code Optimization: Symmetric Codewords and Bidirectional Decoding (§6)

This module formalizes the symmetrization construction from Section 6 of Gharehbagheri,
Haji Sayeed Javadi, Asghari, and Gharehbagheri, *"Binary code optimization"* (`arXiv:2110.00917`,
`paper.md:188-211`, Table 6).

## Main definitions

* `symmetricWord`, `symmetricLang`: the symmetric (palindromic) binary codeword family
  `{0, 11, 101, 1001, 10001, ...}` (`paper.md:189`).
* `decodeSymmetric`: constructive prefix-free decoder that decodes both forward streams and
  reversed streams.
* `shannonToSymmetricEquiv`: explicit length-preserving bijection between `shannonLang b` and
  `symmetricLang` (`paper.md:208-209`).
* `symmetrizeDirect`, `symmetrizeByFreq`: direct length-preserving and frequency-ordered
  (Table 6) symmetrization transforms.

## Main results

* `palindrome_symmetricWord`, `reverse_symmetricLang`: every codeword in `symmetricLang` is a
  palindrome (`List.Palindrome`), so `symmetricLang.reverse = symmetricLang`.
* `isPrefixFree_symmetricLang`, `isUniquelyDecodable_symmetricLang`,
  `isPrefixFree_reverse_symmetricLang`, `isUniquelyDecodable_reverse_symmetricLang`:
  `symmetricLang` is fix-free (both prefix-free and suffix-free), hence uniquely decodable in
  both directions.
* `decodeSymmetric_flatten`, `decodeSymmetric_reverse_flatten`: constructive forward and
  backward decoding round-trip proofs.
* `length_symmetrizeDirect`, `symmetrizeByFreq_length_le_appended`: symmetrization preserves
  (resp. does not exceed) the length of the appended bit stream `appendBit b d`.
* `symmetrization_exceeds_unappended_length`: witness showing that relative to the unappended
  length `d.length`, every injective symmetric replacement increases length by `1` on
  `d = [false, true]` (`"01"`).
-/

public section

namespace Papers.arxiv_2110_00917

open InformationTheory

/-! ### Symmetric (palindromic) codeword family `{0, 11, 101, 1001, ...}` -/

/-- The `k`-th symmetric codeword from Section 6 (`paper.md:189`):
`symmetricWord 0 = [false]` (`"0"`), and
`symmetricWord (k + 1) = [true] ++ List.replicate k false ++ [true]` (`"11"`, `"101"`, ...). -/
@[expose] def symmetricWord : ℕ → List Bool
  | 0 => [false]
  | k + 1 => true :: List.replicate k false ++ [true]

/-- The formal language of symmetric codewords `{0, 11, 101, 1001, ...}` (`paper.md:189`). -/
def symmetricLang : Language Bool :=
  Set.range symmetricWord

@[simp]
theorem length_symmetricWord (k : ℕ) : (symmetricWord k).length = k + 1 := by
  cases k with
  | zero => rfl
  | succ k => simp [symmetricWord]

@[simp]
theorem symmetricWord_ne_nil (k : ℕ) : symmetricWord k ≠ [] := by
  cases k <;> simp [symmetricWord]

/-- `symmetricWord` is injective in the index `k`. -/
theorem symmetricWord_injective : Function.Injective symmetricWord := by
  intro k₁ k₂ h
  have hlen := congrArg List.length h
  simp only [length_symmetricWord] at hlen
  omega

/-- Membership characterization for `symmetricLang`. -/
theorem mem_symmetricLang_iff (w : List Bool) :
    w ∈ symmetricLang ↔ ∃ k : ℕ, w = symmetricWord k := by
  change w ∈ Set.range symmetricWord ↔ _
  simp only [Set.mem_range, eq_comm]

/-- Every `symmetricWord k` belongs to `symmetricLang`. -/
theorem symmetricWord_mem_symmetricLang (k : ℕ) : symmetricWord k ∈ symmetricLang :=
  ⟨k, rfl⟩

/-- The empty word is not a symmetric codeword. -/
theorem nil_notMem_symmetricLang : [] ∉ symmetricLang := by
  rintro ⟨k, hk⟩
  exact symmetricWord_ne_nil k hk

/-- Every `symmetricWord k` equals its own reversal. -/
@[simp]
theorem reverse_symmetricWord (k : ℕ) : (symmetricWord k).reverse = symmetricWord k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp [symmetricWord, List.reverse_append, List.reverse_replicate]

/-- Every `symmetricWord k` is a palindrome (`List.Palindrome`). -/
theorem palindrome_symmetricWord (k : ℕ) : (symmetricWord k).Palindrome :=
  List.Palindrome.of_reverse_eq (reverse_symmetricWord k)

/-- Every codeword in `symmetricLang` is a palindrome. -/
theorem palindrome_of_mem_symmetricLang {w : List Bool} (hw : w ∈ symmetricLang) :
    w.Palindrome := by
  obtain ⟨k, rfl⟩ := (mem_symmetricLang_iff w).mp hw
  exact palindrome_symmetricWord k

/-- Reversing `symmetricLang` leaves it invariant. -/
theorem reverse_symmetricLang : symmetricLang.reverse = symmetricLang := by
  ext w
  rw [Language.mem_reverse]
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := (mem_symmetricLang_iff w.reverse).mp hw
    have hEq : w = symmetricWord k := by
      calc w = w.reverse.reverse := (List.reverse_reverse w).symm
        _ = (symmetricWord k).reverse := by rw [hk]
        _ = symmetricWord k := reverse_symmetricWord k
    exact hEq ▸ symmetricWord_mem_symmetricLang k
  · intro hw
    obtain ⟨k, rfl⟩ := (mem_symmetricLang_iff w).mp hw
    rw [reverse_symmetricWord]
    exact symmetricWord_mem_symmetricLang k

/-! ### Prefix-free, suffix-free, and bidirectional unique decodability -/

private theorem getElem_symmetricWord_succ_last (k : ℕ) :
    (symmetricWord (k + 1))[k + 1]'(by simp) = true := by
  simp [symmetricWord]

private theorem getElem_symmetricWord_succ_mid (k i : ℕ) (hi : i < k) :
    (symmetricWord (k + 1))[i + 1]'(by simp; omega) = false := by
  simp only [symmetricWord, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp; omega)]
  simp

/-- `symmetricLang` is a prefix-free binary code. -/
theorem isPrefixFree_symmetricLang : IsPrefixFree (symmetricLang : Set (List Bool)) := by
  rintro x ⟨k₁, rfl⟩ y ⟨k₂, rfl⟩ hpref
  rcases k₁ with _ | k₁ <;> rcases k₂ with _ | k₂
  · rfl
  · have h0 := List.IsPrefix.getElem hpref (i := 0) (by simp)
    simp [symmetricWord] at h0
  · have h0 := List.IsPrefix.getElem hpref (i := 0) (by simp)
    simp [symmetricWord] at h0
  · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hget := List.IsPrefix.getElem hpref (i := k₁ + 1) (by simp)
      rw [getElem_symmetricWord_succ_last, getElem_symmetricWord_succ_mid k₂ k₁ hlt] at hget
      cases hget
    · rfl
    · have hlen := hpref.length_le
      simp only [length_symmetricWord] at hlen
      omega

/-- `symmetricLang` is forward uniquely decodable. -/
theorem isUniquelyDecodable_symmetricLang :
    IsUniquelyDecodable (symmetricLang : Set (List Bool)) :=
  isPrefixFree_symmetricLang.isUniquelyDecodable nil_notMem_symmetricLang

/-- `symmetricLang` is suffix-free (`symmetricLang.reverse` is prefix-free). -/
theorem isPrefixFree_reverse_symmetricLang :
    IsPrefixFree (symmetricLang.reverse : Set (List Bool)) := by
  rw [reverse_symmetricLang]
  exact isPrefixFree_symmetricLang

/-- `symmetricLang` is backward uniquely decodable (`symmetricLang.reverse` is uniquely
decodable). -/
theorem isUniquelyDecodable_reverse_symmetricLang :
    IsUniquelyDecodable (symmetricLang.reverse : Set (List Bool)) := by
  rw [reverse_symmetricLang]
  exact isUniquelyDecodable_symmetricLang

/-! ### Constructive forward and backward decoder -/

/-- Auxiliary scanner reading `0`s after an opening `1` until the closing `1`. -/
@[expose] def decodeSymmetricScan (zeros : ℕ) : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => decodeSymmetricScan (zeros + 1) rest
  | true :: rest => some (symmetricWord (zeros + 1), rest)

/-- Decode a single codeword from the front of a bit stream in `symmetricLang`. -/
@[expose] def decodeSymmetricOne : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some (symmetricWord 0, rest)
  | true :: rest => decodeSymmetricScan 0 rest

private theorem decodeSymmetricScan_length_lt {zeros : ℕ} {bs rem w : List Bool}
    (h : decodeSymmetricScan zeros bs = some (w, rem)) : rem.length < bs.length := by
  induction bs generalizing zeros with
  | nil => cases h
  | cons c rest ih =>
    cases c with
    | false =>
      simp only [decodeSymmetricScan] at h
      exact Nat.lt_trans (ih h) (Nat.lt_succ_self _)
    | true =>
      simp only [decodeSymmetricScan, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact Nat.lt_succ_self _

/-- Consuming one symmetric codeword strictly decreases the remaining bit stream length. -/
theorem decodeSymmetricOne_length_lt {bs rem w : List Bool}
    (h : decodeSymmetricOne bs = some (w, rem)) : rem.length < bs.length := by
  cases bs with
  | nil => cases h
  | cons c rest =>
    cases c with
    | false =>
      simp only [decodeSymmetricOne, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact Nat.lt_succ_self _
    | true =>
      simp only [decodeSymmetricOne] at h
      exact Nat.lt_trans (decodeSymmetricScan_length_lt h) (Nat.lt_succ_self _)

/-- Constructive stream decoder for `symmetricLang`: works identically on forward bit streams and
on reversed bit streams because every codeword is a palindrome. -/
@[expose] def decodeSymmetric : List Bool → Option (List (List Bool))
  | [] => some []
  | b :: bs =>
    match h : decodeSymmetricOne (b :: bs) with
    | none => none
    | some (w, rem) =>
      have : rem.length < (b :: bs).length := decodeSymmetricOne_length_lt h
      (decodeSymmetric rem).map (w :: ·)
termination_by bs => bs.length

private theorem decodeSymmetricScan_replicate_false (zeros k : ℕ) (rest : List Bool) :
    decodeSymmetricScan zeros (List.replicate k false ++ true :: rest) =
      some (symmetricWord (zeros + k + 1), rest) := by
  induction k generalizing zeros with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, decodeSymmetricScan, Nat.add_zero]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, decodeSymmetricScan, ih (zeros + 1)]
    congr 3
    omega

private theorem decodeSymmetricOne_append (k : ℕ) (rest : List Bool) :
    decodeSymmetricOne (symmetricWord k ++ rest) = some (symmetricWord k, rest) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [symmetricWord, List.cons_append, List.append_assoc, List.nil_append,
      decodeSymmetricOne, decodeSymmetricScan_replicate_false, Nat.zero_add]

/-- **Forward decoding round-trip**: `decodeSymmetric` recovers any list of codewords from
`symmetricLang` from their concatenation. -/
theorem decodeSymmetric_flatten {L : List (List Bool)}
    (hL : ∀ w ∈ L, w ∈ symmetricLang) :
    decodeSymmetric L.flatten = some L := by
  induction L with
  | nil => simp [decodeSymmetric]
  | cons w ws ih =>
    obtain ⟨k, rfl⟩ := (mem_symmetricLang_iff w).mp (hL w List.mem_cons_self)
    have hws : ∀ u ∈ ws, u ∈ symmetricLang := fun u hu => hL u (List.mem_cons_of_mem _ hu)
    have hne : symmetricWord k ++ ws.flatten ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (symmetricWord_ne_nil k) _
    cases hflat : symmetricWord k ++ ws.flatten with
    | nil => exact absurd hflat hne
    | cons b bs =>
      have hd1 : decodeSymmetricOne (b :: bs) = some (symmetricWord k, ws.flatten) := by
        rw [← hflat]
        exact decodeSymmetricOne_append k ws.flatten
      rw [List.flatten_cons, hflat, decodeSymmetric]
      split <;> simp_all

private theorem reverse_flatten_palindromes {L : List (List Bool)}
    (hpal : ∀ w ∈ L, w.reverse = w) :
    L.flatten.reverse = L.reverse.flatten := by
  induction L with
  | nil => rfl
  | cons w ws ih =>
    have hw : w.reverse = w := hpal w List.mem_cons_self
    have hws : ∀ u ∈ ws, u.reverse = u := fun u hu => hpal u (List.mem_cons_of_mem w hu)
    simp only [List.flatten_cons, List.reverse_append, List.reverse_cons, List.flatten_append,
      List.flatten_nil, List.append_nil, hw, ih hws]

/-- **Backward decoding round-trip**: running `decodeSymmetric` on the reversed bit stream
`L.flatten.reverse` recovers the reversed codeword list `L.reverse`. -/
theorem decodeSymmetric_reverse_flatten {L : List (List Bool)}
    (hL : ∀ w ∈ L, w ∈ symmetricLang) :
    decodeSymmetric L.flatten.reverse = some L.reverse := by
  have hrev : L.flatten.reverse = L.reverse.flatten :=
    reverse_flatten_palindromes fun w hw => (palindrome_of_mem_symmetricLang (hL w hw)).reverse_eq
  rw [hrev]
  exact decodeSymmetric_flatten fun w hw => hL w (List.mem_reverse.mp hw)

/-! ### Length-preserving bijection and direct symmetrization -/

/-- Map a Shannon-like codeword `w` of length `k + 1` to the equal-length symmetric codeword
`symmetricWord k` (`paper.md:208-209`). -/
@[expose] def shannonToSymmetricWord (w : List Bool) : List Bool :=
  symmetricWord (w.length - 1)

/-- Map a symmetric codeword `w` of length `k + 1` back to the equal-length Shannon-like codeword
`shannonWord b k`. -/
@[expose] def symmetricToShannonWord (b : Bool) (w : List Bool) : List Bool :=
  shannonWord b (w.length - 1)

@[simp]
theorem shannonToSymmetricWord_shannonWord (b : Bool) (k : ℕ) :
    shannonToSymmetricWord (shannonWord b k) = symmetricWord k := by
  simp [shannonToSymmetricWord]

@[simp]
theorem symmetricToShannonWord_symmetricWord (b : Bool) (k : ℕ) :
    symmetricToShannonWord b (symmetricWord k) = shannonWord b k := by
  simp [symmetricToShannonWord]

/-- Length preservation of `shannonToSymmetricWord` on `shannonLang b`. -/
theorem length_shannonToSymmetricWord {b : Bool} {w : List Bool} (hw : w ∈ shannonLang b) :
    (shannonToSymmetricWord w).length = w.length := by
  obtain ⟨k, rfl⟩ := (mem_shannonLang_iff b w).mp hw
  simp

/-- **Bijection between Shannon-like and symmetric codewords** (`paper.md:208-209`). -/
def shannonToSymmetricEquiv (b : Bool) :
    {w // w ∈ shannonLang b} ≃ {w // w ∈ symmetricLang} where
  toFun w := ⟨shannonToSymmetricWord w.1, by
    obtain ⟨k, hk⟩ := (mem_shannonLang_iff b w.1).mp w.2
    rw [hk, shannonToSymmetricWord_shannonWord]
    exact symmetricWord_mem_symmetricLang k⟩
  invFun w := ⟨symmetricToShannonWord b w.1, by
    obtain ⟨k, hk⟩ := (mem_symmetricLang_iff w.1).mp w.2
    rw [hk, symmetricToShannonWord_symmetricWord]
    exact shannonWord_mem_shannonLang b k⟩
  left_inv w := by
    apply Subtype.ext
    obtain ⟨k, hk⟩ := (mem_shannonLang_iff b w.1).mp w.2
    simp [hk]
  right_inv w := by
    apply Subtype.ext
    obtain ⟨k, hk⟩ := (mem_symmetricLang_iff w.1).mp w.2
    simp [hk]

/-- `shannonToSymmetricEquiv` preserves codeword length (`paper.md:209`). -/
theorem length_shannonToSymmetricEquiv (b : Bool) (w : {w // w ∈ shannonLang b}) :
    (shannonToSymmetricEquiv b w).1.length = w.1.length :=
  length_shannonToSymmetricWord w.2

/-- Direct symmetrization transform: append bit `b`, parse into `shannonLang b`, and replace each
codeword by its equal-length symmetric counterpart. -/
@[expose] def symmetrizeDirect (b : Bool) (d : List Bool) : List Bool :=
  ((parseShannon b (appendBit b d)).map shannonToSymmetricWord).flatten

/-- Direct symmetrization preserves the exact bit length of the appended string `appendBit b d`
(`= d.length + 1`, `paper.md:208-211`). -/
theorem length_symmetrizeDirect (b : Bool) (d : List Bool) :
    (symmetrizeDirect b d).length = (appendBit b d).length := by
  rw [symmetrizeDirect, List.length_flatten, List.map_map]
  have hcongr : (parseShannon b (appendBit b d)).map (List.length ∘ shannonToSymmetricWord) =
      (parseShannon b (appendBit b d)).map List.length :=
    List.map_congr_left fun w hw =>
      length_shannonToSymmetricWord (mem_shannonLang_of_mem_parseShannon b _ hw)
  rw [hcongr, sum_length_parseShannon_appendBit, length_appendBit]

/-- **Forward decoding of direct symmetrization**: `decodeSymmetric` recovers `d` exactly from
`symmetrizeDirect b d`. -/
theorem decode_symmetrizeDirect_forward (b : Bool) (d : List Bool) :
    (decodeSymmetric (symmetrizeDirect b d)).map
      (fun L => (L.map (symmetricToShannonWord b)).flatten.dropLast) = some d := by
  have hmem : ∀ w ∈ (parseShannon b (appendBit b d)).map shannonToSymmetricWord,
      w ∈ symmetricLang := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_shannonLang_iff b u).mp (mem_shannonLang_of_mem_parseShannon b _ hu)
    rw [shannonToSymmetricWord_shannonWord]
    exact symmetricWord_mem_symmetricLang k
  rw [symmetrizeDirect, decodeSymmetric_flatten hmem, Option.map_some, List.map_map]
  have hid : (parseShannon b (appendBit b d)).map
      (symmetricToShannonWord b ∘ shannonToSymmetricWord) =
      parseShannon b (appendBit b d) := by
    conv_rhs => rw [← List.map_id (parseShannon b (appendBit b d))]
    refine List.map_congr_left fun u hu => ?_
    obtain ⟨k, rfl⟩ := (mem_shannonLang_iff b u).mp (mem_shannonLang_of_mem_parseShannon b _ hu)
    simp
  rw [hid, flatten_parseShannon_appendBit, dropLast_appendBit]

/-- **Backward decoding of direct symmetrization**: reversing `symmetrizeDirect b d` and running
the same decoder `decodeSymmetric` also recovers `d` exactly. -/
theorem decode_symmetrizeDirect_backward (b : Bool) (d : List Bool) :
    (decodeSymmetric (symmetrizeDirect b d).reverse).map
      (fun L => (L.reverse.map (symmetricToShannonWord b)).flatten.dropLast) = some d := by
  have hmem : ∀ w ∈ (parseShannon b (appendBit b d)).map shannonToSymmetricWord,
      w ∈ symmetricLang := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_shannonLang_iff b u).mp (mem_shannonLang_of_mem_parseShannon b _ hu)
    rw [shannonToSymmetricWord_shannonWord]
    exact symmetricWord_mem_symmetricLang k
  rw [symmetrizeDirect, decodeSymmetric_reverse_flatten hmem, Option.map_some, List.reverse_reverse,
    List.map_map]
  have hid : (parseShannon b (appendBit b d)).map
      (symmetricToShannonWord b ∘ shannonToSymmetricWord) =
      parseShannon b (appendBit b d) := by
    conv_rhs => rw [← List.map_id (parseShannon b (appendBit b d))]
    refine List.map_congr_left fun u hu => ?_
    obtain ⟨k, rfl⟩ := (mem_shannonLang_iff b u).mp (mem_shannonLang_of_mem_parseShannon b _ hu)
    simp
  rw [hid, flatten_parseShannon_appendBit, dropLast_appendBit]

/-! ### Frequency-ordered symmetrization (Table 6) and volume bound -/

private theorem sum_map_mul_count_cons' {α : Type*} [BEq α] [LawfulBEq α] (f : α → ℕ)
    {syms : List α} (hnodup : syms.Nodup) {a : α} (ha : a ∈ syms) (ms : List α) :
    (syms.map fun w => f w * (a :: ms).count w).sum =
      f a + (syms.map fun w => f w * ms.count w).sum := by
  induction syms with
  | nil => cases ha
  | cons s ss ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp ha with rfl | hss
    · simp only [List.map_cons, List.sum_cons, List.count_cons_self]
      have htail : (ss.map fun w => f w * (a :: ms).count w) =
          ss.map fun w => f w * ms.count w :=
        List.map_congr_left fun w hw => by
          have hne : (a == w) = false := beq_false_of_ne fun h => hnodup.1 (h ▸ hw)
          simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [htail, Nat.mul_succ]
      omega
    · have hne : (a == s) = false := beq_false_of_ne fun h => hnodup.1 (h ▸ hss)
      simp only [List.map_cons, List.sum_cons]
      rw [ih hnodup.2 hss]
      simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

private theorem sum_map_mul_count_eq' {α : Type*} [BEq α] [LawfulBEq α] (f : α → ℕ)
    {syms M : List α} (hnodup : syms.Nodup) (hsub : ∀ x ∈ M, x ∈ syms) :
    (syms.map fun w => f w * M.count w).sum = (M.map f).sum := by
  induction M with
  | nil =>
    simp only [List.count_nil, List.map_nil, List.sum_nil]
    induction syms with
    | nil => rfl
    | cons _ _ _ => simp
  | cons a ms ih =>
    rw [sum_map_mul_count_cons' f hnodup (hsub a List.mem_cons_self) ms,
      ih (fun x hx => hsub x (List.mem_cons_of_mem a hx)), List.map_cons, List.sum_cons]

private theorem exists_min_fst_replace {ps : List (ℕ × ℕ)} (hne : ps ≠ []) :
    ∃ (m : ℕ) (f : ℕ) (replace : ℕ → List (ℕ × ℕ)),
      (∀ p ∈ ps, m ≤ p.1) ∧
      m ∈ ps.map Prod.fst ∧
      (∀ x, (replace x).map Prod.snd = ps.map Prod.snd) ∧
      (∀ x, (replace x).length = ps.length) ∧
      (∀ x, ((replace x).map Prod.fst).Perm (x :: (ps.map Prod.fst).erase m)) ∧
      (∀ x, ((replace x).map fun p => p.1 * p.2).sum + m * f =
        (ps.map fun p => p.1 * p.2).sum + x * f) ∧
      (f ∈ ps.map Prod.snd) := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    cases tl with
    | nil =>
      refine ⟨hd.1, hd.2, fun x => [(x, hd.2)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; simp only [List.mem_singleton] at hp; rw [hp]
      · simp
      · intro x; simp
      · intro x; simp
      · intro x; simp
      · intro x; simp; omega
      · simp
    | cons q qs =>
      obtain ⟨m, f, rep, hmin, hmem, hsnd, hlen, hperm, hsum, hfmem⟩ := ih (by simp)
      by_cases hle : hd.1 ≤ m
      · refine ⟨hd.1, hd.2, fun x => (x, hd.2) :: q :: qs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact le_rfl
          · exact le_trans hle (hmin p hrest)
        · simp
        · intro x; simp
        · intro x; simp
        · intro x; simp
        · intro x; simp only [List.map_cons, List.sum_cons]; omega
        · simp
      · refine ⟨m, f, fun x => hd :: rep x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hrest
          · omega
          · exact hmin p hrest
        · exact List.mem_cons_of_mem hd.1 hmem
        · intro x; simp [hsnd x]
        · intro x; simp [hlen x]
        · intro x
          have hne_hd : (hd.1 == m) = false := beq_false_of_ne (by omega)
          rw [List.map_cons, List.map_cons, List.erase_cons_tail (by rw [hne_hd]; decide)]
          exact ((hperm x).cons hd.1).trans (List.Perm.swap x hd.1 _)
        · intro x
          have h := hsum x
          simp only [List.map_cons, List.sum_cons] at h ⊢
          omega
        · exact List.mem_cons_of_mem hd.2 hfmem

private theorem mapIdx_shift_sum (hd : ℕ × ℕ) (tl : List (ℕ × ℕ)) (c : ℕ) :
    ((hd :: tl).mapIdx fun i p => (c + i) * p.2).sum =
      c * hd.2 + (tl.mapIdx fun i p => (c + 1 + i) * p.2).sum := by
  simp only [List.mapIdx_cons, Nat.add_zero, List.sum_cons]
  congr 1
  refine congrArg List.sum (List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_)
  simp only [List.getElem_mapIdx]
  congr 1
  omega

private theorem nat_rearrange_swap {a b u v : ℕ} (hab : a ≤ b) (huv : u ≤ v) :
    a * v + b * u ≤ b * v + a * u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le huv
  have h1 : a * (u + e) + (a + d) * u = 2 * (a * u) + a * e + d * u := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have h2 : (a + d) * (u + e) + a * u = 2 * (a * u) + a * e + d * u + d * e := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  omega

private theorem sum_mapIdx_le_of_antitone_distinct (n : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (c : ℕ),
      ps.length = n →
      ps.Pairwise (fun p q => q.2 ≤ p.2) →
      (ps.map Prod.fst).Nodup →
      (∀ p ∈ ps, c ≤ p.1) →
      (ps.mapIdx fun i p => (c + i) * p.2).sum ≤ (ps.map fun p => p.1 * p.2).sum := by
  induction n with
  | zero =>
    intro ps c hlen _ _ _
    cases ps with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ps c hlen hpw hnodup hge
    cases ps with
    | nil => simp at hlen
    | cons hd tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hpw
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hhd_ge : c ≤ hd.1 := hge hd List.mem_cons_self
      cases tl with
      | nil =>
        simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.add_zero, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil]
        exact Nat.mul_le_mul_right hd.2 hhd_ge
      | cons q qs =>
        obtain ⟨m, f, rep, hmin, hmem, hsnd, hlen_rep, hperm, hsum, hfmem⟩ :=
          exists_min_fst_replace (ps := q :: qs) (by simp)
        by_cases hle : hd.1 ≤ m
        · have htl_ge : ∀ p ∈ q :: qs, c + 1 ≤ p.1 := by
            intro p hp
            have hne : p.1 ≠ hd.1 := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
            have hp_ge : hd.1 ≤ p.1 := le_trans hle (hmin p hp)
            omega
          have hrec := ih (q :: qs) (c + 1) hlen hpw.2 hnodup.2 htl_ge
          rw [mapIdx_shift_sum, List.map_cons, List.sum_cons]
          have hmul : c * hd.2 ≤ hd.1 * hd.2 := Nat.mul_le_mul_right hd.2 hhd_ge
          omega
        · have hm_lt : m < hd.1 := by omega
          have hm_ge : c ≤ m := by
            rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
            exact hge p (List.mem_cons_of_mem hd hp)
          have hf_le : f ≤ hd.2 := by
            rcases List.mem_map.mp hfmem with ⟨p, hp, rfl⟩
            exact hpw.1 p hp
          have hrep_perm : ((rep hd.1).map Prod.fst).Perm
              (hd.1 :: ((q :: qs).map Prod.fst).erase m) := hperm hd.1
          have hrep_nodup : ((rep hd.1).map Prod.fst).Nodup := by
            rw [hrep_perm.nodup_iff, List.nodup_cons]
            refine ⟨fun hmem_er => hnodup.1 (List.mem_of_mem_erase hmem_er), hnodup.2.erase m⟩
          have hrep_ge : ∀ p ∈ rep hd.1, c + 1 ≤ p.1 := by
            intro p hp
            have hpm : p.1 ∈ hd.1 :: ((q :: qs).map Prod.fst).erase m :=
              hrep_perm.mem_iff.mp (List.mem_map.mpr ⟨p, hp, rfl⟩)
            rcases List.mem_cons.mp hpm with heq | hmem_er
            · omega
            · obtain ⟨hne_m, hmem_orig⟩ := (List.Nodup.mem_erase_iff hnodup.2).mp hmem_er
              rcases List.mem_map.mp hmem_orig with ⟨p', hp', hp'eq⟩
              have hle_m : m ≤ p.1 := hp'eq ▸ hmin p' hp'
              omega
          have hrep_pw : (rep hd.1).Pairwise (fun p q => q.2 ≤ p.2) := by
            have hmap_pw : ((q :: qs).map Prod.snd).Pairwise (fun a b => b ≤ a) :=
              List.pairwise_map.mpr hpw.2
            rw [← hsnd hd.1] at hmap_pw
            exact List.pairwise_map.mp hmap_pw
          have hrec := ih (rep hd.1) (c + 1) (by rw [hlen_rep, hlen]) hrep_pw hrep_nodup hrep_ge
          have hidx_eq : ((rep hd.1).mapIdx fun i p => (c + 1 + i) * p.2) =
              ((q :: qs).mapIdx fun i p => (c + 1 + i) * p.2) := by
            apply List.ext_getElem
            · simp [hlen_rep]
            · intro i hi₁ hi₂
              simp only [List.getElem_mapIdx]
              have hsnd_i :
                  ((rep hd.1).map Prod.snd)[i]'(by
                    simpa only [List.length_map, List.length_mapIdx] using hi₁) =
                  ((q :: qs).map Prod.snd)[i]'(by
                    simpa only [List.length_map, List.length_mapIdx] using hi₂) := by
                simp only [hsnd hd.1]
              simp only [List.getElem_map] at hsnd_i
              rw [hsnd_i]
          have hswap : m * hd.2 + hd.1 * f ≤ hd.1 * hd.2 + m * f :=
            nat_rearrange_swap (Nat.le_of_lt hm_lt) hf_le
          have hmul : c * hd.2 ≤ m * hd.2 := Nat.mul_le_mul_right hd.2 hm_ge
          have hsum_rep := hsum hd.1
          rw [mapIdx_shift_sum, ← hidx_eq, List.map_cons, List.sum_cons]
          omega

/-- Distinct parsed Shannon-like codewords of `appendBit b d` sorted in non-increasing order of
empirical frequency (Table 6, `paper.md:193-202`). -/
def sortedByFreq (b : Bool) (d : List Bool) : List (List Bool) :=
  let L := parseShannon b (appendBit b d)
  L.dedup.mergeSort fun u v => decide (L.count v ≤ L.count u)

/-- Codeword assignment for frequency-ordered symmetrization (Table 6): the `i`-th most frequent
Shannon-like codeword is mapped to `symmetricWord i`. -/
def symmetrizeByFreqCode (b : Bool) (d : List Bool) (w : List Bool) : List Bool :=
  symmetricWord ((sortedByFreq b d).idxOf w)

/-- Frequency-ordered symmetrization transform (`paper.md:193-202, 208-211`). -/
def symmetrizeByFreq (b : Bool) (d : List Bool) : List Bool :=
  ((parseShannon b (appendBit b d)).map (symmetrizeByFreqCode b d)).flatten

/-- `symmetrizeByFreqCode b d` is injective on the distinct parsed codewords of `appendBit b d`. -/
theorem symmetrizeByFreqCode_injOn (b : Bool) (d : List Bool) :
    Set.InjOn (symmetrizeByFreqCode b d)
      {w | w ∈ (parseShannon b (appendBit b d)).dedup} := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hperm : (sortedByFreq b d).Perm (parseShannon b (appendBit b d)).dedup :=
    List.mergeSort_perm _ _
  have hm₁ : w₁ ∈ sortedByFreq b d := hperm.mem_iff.mpr hw₁
  have hm₂ : w₂ ∈ sortedByFreq b d := hperm.mem_iff.mpr hw₂
  have hidx : (sortedByFreq b d).idxOf w₁ = (sortedByFreq b d).idxOf w₂ :=
    symmetricWord_injective heq
  have hlt₁ : (sortedByFreq b d).idxOf w₁ < (sortedByFreq b d).length :=
    List.idxOf_lt_length_of_mem hm₁
  have hlt₂ : (sortedByFreq b d).idxOf w₂ < (sortedByFreq b d).length :=
    List.idxOf_lt_length_of_mem hm₂
  calc w₁ = (sortedByFreq b d)[(sortedByFreq b d).idxOf w₁]'hlt₁ := (List.getElem_idxOf hlt₁).symm
    _ = (sortedByFreq b d)[(sortedByFreq b d).idxOf w₂]'hlt₂ := by simp [hidx]
    _ = w₂ := List.getElem_idxOf hlt₂

/-- Every codeword produced by `symmetrizeByFreqCode` lies in `symmetricLang`. -/
theorem symmetrizeByFreqCode_mem (b : Bool) (d w : List Bool) :
    symmetrizeByFreqCode b d w ∈ symmetricLang :=
  symmetricWord_mem_symmetricLang _

/-- **Frequency-ordered symmetrization volume bound** (`paper.md:208-211`, Table 6):
assigning symmetric codewords `{0, 11, 101, 1001, ...}` in order of decreasing frequency never
exceeds the bit length of the appended data `appendBit b d` (`= d.length + 1`). -/
theorem symmetrizeByFreq_length_le_appended (b : Bool) (d : List Bool) :
    (symmetrizeByFreq b d).length ≤ (appendBit b d).length := by
  set L := parseShannon b (appendBit b d) with hL_def
  set S := sortedByFreq b d with hS_def
  have hperm : S.Perm L.dedup := List.mergeSort_perm _ _
  have hnodup : S.Nodup := hperm.nodup_iff.mpr (List.nodup_dedup L)
  have hsub : ∀ w ∈ L, w ∈ S := fun w hw => hperm.mem_iff.mpr (List.mem_dedup.mpr hw)
  have hpw_S : S.Pairwise (fun u v => L.count v ≤ L.count u) := by
    have hms := List.pairwise_mergeSort (l := L.dedup)
      (le := fun u v => decide (L.count v ≤ L.count u))
      (by intro x y z h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (by intro x y; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    exact hms.imp fun h => of_decide_eq_true h
  have hlen_sym : (symmetrizeByFreq b d).length =
      (S.map fun w => (S.idxOf w + 1) * L.count w).sum := by
    rw [symmetrizeByFreq, List.length_flatten, List.map_map]
    simp only [Function.comp_def]
    have h1 := sum_map_mul_count_eq' (fun w => (symmetrizeByFreqCode b d w).length) hnodup hsub
    rw [← h1]
    congr 1
    refine List.map_congr_left fun w _ => ?_
    simp only [symmetrizeByFreqCode, length_symmetricWord, hS_def]
  have hlen_orig : (appendBit b d).length = (S.map fun w => w.length * L.count w).sum := by
    rw [length_appendBit, ← sum_length_parseShannon_appendBit b d,
      ← sum_map_mul_count_eq' List.length hnodup hsub]
  -- Pair each symbol `w ∈ S` with `(w.length, L.count w)`.
  let ps : List (ℕ × ℕ) := S.map fun w => (w.length, L.count w)
  have hps_pw : ps.Pairwise (fun p q => q.2 ≤ p.2) :=
    List.pairwise_map.mpr hpw_S
  have hps_nodup : (ps.map Prod.fst).Nodup := by
    have hmap : ps.map Prod.fst = S.map List.length := by
      simp [ps, List.map_map, Function.comp_def]
    rw [hmap]
    refine List.Nodup.map_on (fun w₁ hw₁ w₂ hw₂ hlen_eq => ?_) hnodup
    obtain ⟨k₁, rfl⟩ := (mem_shannonLang_iff b w₁).mp
      (mem_shannonLang_of_mem_parseShannon b _ (List.mem_dedup.mp (hperm.mem_iff.mp hw₁)))
    obtain ⟨k₂, rfl⟩ := (mem_shannonLang_iff b w₂).mp
      (mem_shannonLang_of_mem_parseShannon b _ (List.mem_dedup.mp (hperm.mem_iff.mp hw₂)))
    simp only [length_shannonWord] at hlen_eq
    have : k₁ = k₂ := by omega
    rw [this]
  have hps_ge : ∀ p ∈ ps, 1 ≤ p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_shannonLang_iff b w).mp
      (mem_shannonLang_of_mem_parseShannon b _ (List.mem_dedup.mp (hperm.mem_iff.mp hw)))
    simp
  have hidx_eq : (S.map fun w => (S.idxOf w + 1) * L.count w) =
      ps.mapIdx fun i p => (1 + i) * p.2 := by
    apply List.ext_getElem
    · simp [ps]
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_mapIdx, ps]
      have hiS : i < S.length := by simpa using hi₁
      rw [List.Nodup.idxOf_getElem hnodup i hiS]
      congr 1; omega
  have hps_sum : (ps.map fun p => p.1 * p.2).sum = (S.map fun w => w.length * L.count w).sum := by
    simp [ps, List.map_map, Function.comp_def]
  rw [hlen_sym, hlen_orig, hidx_eq, ← hps_sum]
  exact sum_mapIdx_le_of_antitone_distinct ps.length ps 1 rfl hps_pw hps_nodup hps_ge

/-- **Unappended-length boundary counterexample for symmetrization** (`paper.md:208-211`):
on the 2-bit input `d = [false, true]` (`"01"`), appending `0` yields two distinct Case 2
codewords `[false]` and `[true, false]` (total length `3`). Consequently, for *every* injective
replacement `g` mapping those two codewords into `symmetricLang`, the symmetrized bit length is
at least `3 > d.length = 2`. -/
theorem symmetrization_exceeds_unappended_length
    {g : List Bool → List Bool}
    (hinj : Set.InjOn g {[false], [true, false]})
    (hmem : ∀ w ∈ ({[false], [true, false]} : Set (List Bool)), g w ∈ symmetricLang) :
    ([false, true] : List Bool).length <
      (((parseOneStarZero (appendZero [false, true])).map g).flatten).length := by
  have hparse : parseOneStarZero (appendZero [false, true]) = [[false], [true, false]] := by
    decide
  rw [hparse]
  obtain ⟨k₁, hk₁⟩ := (mem_symmetricLang_iff (g [false])).mp (hmem [false] (by simp))
  obtain ⟨k₂, hk₂⟩ := (mem_symmetricLang_iff (g [true, false])).mp (hmem [true, false] (by simp))
  have hne : k₁ ≠ k₂ := by
    intro hEq
    have hgeq : g [false] = g [true, false] := by rw [hk₁, hk₂, hEq]
    have hcontra := hinj (by simp) (by simp) hgeq
    cases hcontra
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, List.length_cons, List.length_nil, hk₁, hk₂, length_symmetricWord]
  omega

end Papers.arxiv_2110_00917
