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

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import Mathlib.Data.List.Dedup
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2110_00917.Defs

import Mathlib.Data.List.Count

/-!
# Binary Code Optimization: Proposed Huffman Algorithm, Theorems 1 and 2

This module formalizes Section 3–4 of Gharehbagheri, Haji Sayeed Javadi, Asghari, and
Gharehbagheri, *"Binary code optimization"* (`arXiv:2110.00917`,
`paper.md:115-120, 158-161`).

## Main definitions

* `proposedTree`, `proposedTreeOne`, `proposedTreeZero`: Huffman code tree constructed on the
  distinct Shannon-like codewords parsed from `appendBit b d`, weighted by empirical frequency,
  via `Cslib.Algorithms.Lean.Huffman.huffman`.
* `proposedEncode`, `proposedEncodeOne`, `proposedEncodeZero`: the proposed encoding map `f`
  replacing parsed codewords by their Huffman codewords (Case 1 and Case 2).
* `proposedDecode`: lossless decoder recovering `d` from a non-leaf `CodeTree` and encoded bit
  stream.

## Main results

* `theorem1_of_isHuffmanBuild`: for *any* valid Huffman tree (`IsHuffmanBuild`) on the parsed
  codewords of `appendBit b d`, the encoded bit length is at most `d.length`.
* `theorem1_positive_compression`, `theorem1_positive_compression_int` (**Theorem 1**, `قضیه 1`,
  `paper.md:160-161`): `∀ d ∈ {0, 1}*, n(f(d)) ≤ n(d)` (and `0 ≤ (n(d) : ℤ) - n(f(d))`).
* `theorem2_iterated_compression`, `theorem2_iterated_antitone` (**Theorem 2**, `قضیه 2`,
  `paper.md:120`): `∀ d ∈ {0, 1}*, ∀ n, n(f^[n](d)) ≤ n(f^[n - 1](d))`.
* `proposedEncode_reversible`: whenever `appendBit b d` yields at least two distinct codewords,
  the Huffman code is prefix-free, uniquely decodable, and losslessly decodes back to `d` while
  still satisfying `(proposedEncode b d).length ≤ d.length`.
* `one_symbol_all_delim_uniquely_decodable_length_gt` and
  `exists_mode_uniquely_decodable_compression_of_ne_nil`: exact characterization of the 1-symbol
  uniquely-decodable boundary.
-/

public section

namespace Papers.arxiv_2110_00917

open Cslib.Algorithms.Lean.Huffman
open InformationTheory

/-! ### Frequency-weighted sum and Kraft-slack shortening helpers -/

private theorem count_eq_dec_count {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (L : List α) :
    (fun a : α => L.count a) = (fun a : α => @List.count α instBEqOfDecidableEq a L) := by
  funext a
  induction L with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.count_cons, ih]
    congr 1
    by_cases h : y = a <;> simp [h]

private theorem sum_map_mul_count_cons {α : Type*} [BEq α] [LawfulBEq α] (f : α → ℕ)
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

private theorem sum_map_mul_count_eq {α : Type*} [BEq α] [LawfulBEq α] (f : α → ℕ)
    {syms M : List α} (hnodup : syms.Nodup) (hsub : ∀ x ∈ M, x ∈ syms) :
    (syms.map fun w => f w * M.count w).sum = (M.map f).sum := by
  induction M with
  | nil =>
    simp only [List.count_nil, mul_zero, List.map_nil, List.sum_nil]
    induction syms with
    | nil => rfl
    | cons _ _ _ => simp
  | cons a ms ih =>
    rw [sum_map_mul_count_cons f hnodup (hsub a List.mem_cons_self) ms,
      ih (fun x hx => hsub x (List.mem_cons_of_mem a hx)), List.map_cons, List.sum_cons]

private theorem exists_max_length {α : Type*} {L : List (List α)} (hne : L ≠ []) :
    ∃ wmax ∈ L, ∀ w ∈ L, w.length ≤ wmax.length := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self, fun w hw => by simp_all⟩
    | cons y ys =>
      obtain ⟨m, hm_mem, hm_max⟩ := ih (by simp)
      by_cases h : m.length ≤ x.length
      · refine ⟨x, List.mem_cons_self, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hrest
        · exact le_rfl
        · exact le_trans (hm_max w hrest) h
      · refine ⟨m, List.mem_cons_of_mem x hm_mem, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hrest
        · omega
        · exact hm_max w hrest

/-- Shorten the longest Shannon-like codeword `wmax = (!b)^k b` by dropping its final delimiter
bit `b` (yielding `(!b)^k`), while leaving all other codewords unchanged. -/
private def shortenLongest (wmax w : List Bool) : List Bool :=
  if w = wmax then w.dropLast else w

private theorem delim_notMem_replicate_not (b : Bool) (k : ℕ) : b ∉ List.replicate k (!b) := by
  intro h
  have hEq : b = !b := List.eq_of_mem_replicate h
  cases b <;> cases hEq

private theorem shortenLongest_injOn (b : Bool) {syms : List (List Bool)}
    (hlang : ∀ w ∈ syms, w ∈ shannonLang b) {wmax : List Bool} (hwmax : wmax ∈ syms) :
    Set.InjOn (shortenLongest wmax) {w | w ∈ syms} := by
  obtain ⟨kmax, hkmax⟩ := (mem_shannonLang_iff b wmax).mp (hlang wmax hwmax)
  intro w₁ hw₁ w₂ hw₂ heq
  simp only [shortenLongest] at heq
  by_cases h₁ : w₁ = wmax <;> by_cases h₂ : w₂ = wmax
  · exact h₁.trans h₂.symm
  · simp only [h₁, h₂, ↓reduceIte] at heq
    rw [hkmax, dropLast_shannonWord] at heq
    obtain ⟨k₂, rfl⟩ := (mem_shannonLang_iff b w₂).mp (hlang w₂ hw₂)
    exact absurd (heq ▸ delim_mem_shannonWord b k₂) (delim_notMem_replicate_not b kmax)
  · simp only [h₁, h₂, ↓reduceIte] at heq
    rw [hkmax, dropLast_shannonWord] at heq
    obtain ⟨k₁, rfl⟩ := (mem_shannonLang_iff b w₁).mp (hlang w₁ hw₁)
    exact absurd (heq.symm ▸ delim_mem_shannonWord b k₁) (delim_notMem_replicate_not b kmax)
  · simp only [h₁, h₂, ↓reduceIte] at heq
    exact heq

private theorem shortenLongest_isPrefixFree (b : Bool) {syms : List (List Bool)}
    (hlang : ∀ w ∈ syms, w ∈ shannonLang b)
    {wmax : List Bool} (hwmax : wmax ∈ syms) (hmax : ∀ w ∈ syms, w.length ≤ wmax.length) :
    IsPrefixFree (shortenLongest wmax '' {w | w ∈ syms}) := by
  obtain ⟨kmax, hkmax⟩ := (mem_shannonLang_iff b wmax).mp (hlang wmax hwmax)
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hpref
  simp only [shortenLongest] at hpref ⊢
  by_cases h₁ : w₁ = wmax <;> by_cases h₂ : w₂ = wmax
  · simp only [h₁, h₂, ↓reduceIte]
  · simp only [h₁, h₂, ↓reduceIte] at hpref
    rw [hkmax, dropLast_shannonWord] at hpref
    obtain ⟨k₂, hk₂⟩ := (mem_shannonLang_iff b w₂).mp (hlang w₂ hw₂)
    have hle : w₂.length ≤ wmax.length := hmax w₂ hw₂
    rw [hk₂, hkmax, length_shannonWord, length_shannonWord] at hle
    have hne : k₂ ≠ kmax := fun h => h₂ (by rw [hk₂, hkmax, h])
    have hlt : k₂ < kmax := by omega
    have hplen := hpref.length_le
    rw [hk₂, List.length_replicate, length_shannonWord] at hplen
    have hEqLen : (List.replicate kmax (!b)).length = (shannonWord b k₂).length := by
      rw [List.length_replicate, length_shannonWord]; omega
    have hEq : List.replicate kmax (!b) = shannonWord b k₂ :=
      (hk₂ ▸ hpref).eq_of_length hEqLen
    exact absurd (hEq ▸ delim_mem_shannonWord b k₂) (delim_notMem_replicate_not b kmax)
  · simp only [h₁, h₂, ↓reduceIte] at hpref
    rw [hkmax, dropLast_shannonWord] at hpref
    obtain ⟨k₁, hk₁⟩ := (mem_shannonLang_iff b w₁).mp (hlang w₁ hw₁)
    have hle : w₁.length ≤ wmax.length := hmax w₁ hw₁
    rw [hk₁, hkmax, length_shannonWord, length_shannonWord] at hle
    have hne : k₁ ≠ kmax := fun h => h₁ (by rw [hk₁, hkmax, h])
    have hlt : k₁ < kmax := by omega
    have hget := List.IsPrefix.getElem (hk₁ ▸ hpref) (i := k₁) (by simp)
    rw [getElem_shannonWord_self, List.getElem_replicate] at hget
    cases b <;> cases hget
  · simp only [h₁, h₂, ↓reduceIte] at hpref ⊢
    exact isPrefixFree_shannonLang b w₁ (hlang w₁ hw₁) w₂ (hlang w₂ hw₂) hpref

private theorem sum_shortenLongest_add_freq (freq : List Bool → ℕ)
    {syms : List (List Bool)} (hnodup : syms.Nodup)
    {wmax : List Bool} (hwmax : wmax ∈ syms) (hwmax_ne : wmax ≠ []) :
    (syms.map fun w => (shortenLongest wmax w).length * freq w).sum + freq wmax =
      (syms.map fun w => w.length * freq w).sum := by
  induction syms with
  | nil => cases hwmax
  | cons s ss ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hwmax with rfl | hss
    · simp only [List.map_cons, List.sum_cons, shortenLongest, ↓reduceIte]
      have htail : (ss.map fun w => (if w = wmax then w.dropLast else w).length * freq w) =
          ss.map fun w => w.length * freq w :=
        List.map_congr_left fun w hw => by
          have hne : w ≠ wmax := fun h => hnodup.1 (h ▸ hw)
          simp [hne]
      rw [htail, List.length_dropLast]
      have hpos : 1 ≤ wmax.length := List.length_pos_of_ne_nil hwmax_ne
      have hmul : (wmax.length - 1) * freq wmax + freq wmax = wmax.length * freq wmax := by
        calc (wmax.length - 1) * freq wmax + freq wmax
            = (wmax.length - 1 + 1) * freq wmax := by rw [Nat.add_mul, Nat.one_mul]
          _ = wmax.length * freq wmax := by rw [Nat.sub_add_cancel hpos]
      omega
    · have hne : s ≠ wmax := fun h => hnodup.1 (h ▸ hss)
      simp only [List.map_cons, List.sum_cons, shortenLongest, hne, ↓reduceIte]
      have hrec := ih hnodup.2 hss
      simp only [shortenLongest] at hrec
      omega

/-! ### Proposed Huffman encoder and decoder (§3–§4) -/

private theorem parseShannon_dedup_ne_nil (b : Bool) (d : List Bool) :
    (parseShannon b (appendBit b d)).dedup ≠ [] := by
  intro hnil
  have hne := parseShannon_appendBit_ne_nil b d
  cases hL : parseShannon b (appendBit b d) with
  | nil => exact hne hL
  | cons w ws =>
    have hmem : w ∈ (parseShannon b (appendBit b d)).dedup :=
      List.mem_dedup.mpr (hL ▸ List.mem_cons_self)
    rw [hnil] at hmem
    cases hmem

private theorem huffman_parseShannon_isSome (b : Bool) (d : List Bool) :
    (huffman (fun w => (parseShannon b (appendBit b d)).count w)
      (parseShannon b (appendBit b d)).dedup).isSome := by
  obtain ⟨T, hT, -, -⟩ := huffman_spec (parseShannon_dedup_ne_nil b d) (fun _ _ => Nat.zero_le _)
  rw [hT]
  rfl

/-- The Huffman code tree built by Step 4 of the proposed algorithm (`paper.md:115`) for delimiter
bit `b` (`true` for Case 1 / `0* 1`, `false` for Case 2 / `1* 0`), using
`Cslib.Algorithms.Lean.Huffman.huffman`. -/
def proposedTree (b : Bool) (d : List Bool) : CodeTree (List Bool) :=
  (huffman (fun w => (parseShannon b (appendBit b d)).count w)
    (parseShannon b (appendBit b d)).dedup).get (huffman_parseShannon_isSome b d)

/-- Case 1 Huffman code tree for `0* 1` codewords of `appendOne d` (`paper.md:115`). -/
@[expose] def proposedTreeOne (d : List Bool) : CodeTree (List Bool) :=
  proposedTree true d

/-- Case 2 Huffman code tree for `1* 0` codewords of `appendZero d` (`paper.md:115`). -/
@[expose] def proposedTreeZero (d : List Bool) : CodeTree (List Bool) :=
  proposedTree false d

/-- Specification linking `proposedTree b d` to `Cslib.Algorithms.Lean.Huffman.huffman`. -/
theorem huffman_proposedTree (b : Bool) (d : List Bool) :
    huffman (fun w => (parseShannon b (appendBit b d)).count w)
      (parseShannon b (appendBit b d)).dedup = some (proposedTree b d) :=
  (Option.some_get (huffman_parseShannon_isSome b d)).symm

/-- `proposedTree b d` is a valid Huffman build tree (`IsHuffmanBuild`). -/
theorem proposedTree_isHuffmanBuild (b : Bool) (d : List Bool) :
    IsHuffmanBuild (fun w => (parseShannon b (appendBit b d)).count w)
      ((parseShannon b (appendBit b d)).dedup.map .leaf) (proposedTree b d) := by
  obtain ⟨T, hT, hbuild, -⟩ :=
    huffman_spec (parseShannon_dedup_ne_nil b d) (fun _ _ => Nat.zero_le _)
  have hEq : T = proposedTree b d := Option.some.inj (hT.symm.trans (huffman_proposedTree b d))
  exact hEq ▸ hbuild

/-- The leaves of `proposedTree b d` are a permutation of the distinct parsed codewords. -/
theorem proposedTree_leaves_perm (b : Bool) (d : List Bool) :
    (proposedTree b d).leaves.Perm (parseShannon b (appendBit b d)).dedup :=
  (proposedTree_isHuffmanBuild b d).leaves_perm

/-- The leaves of `proposedTree b d` are duplicate-free. -/
theorem proposedTree_leaves_nodup (b : Bool) (d : List Bool) :
    (proposedTree b d).leaves.Nodup :=
  (proposedTree_leaves_perm b d).nodup_iff.mpr (List.nodup_dedup _)

private theorem proposedTree_encode_isSome (b : Bool) (d : List Bool) :
    ((proposedTree b d).encode (parseShannon b (appendBit b d))).isSome := by
  obtain ⟨bits, hbits⟩ := CodeTree.exists_encode_of_subset_leaves
    (T := proposedTree b d) (msg := parseShannon b (appendBit b d))
    (fun w hw => (proposedTree_leaves_perm b d).mem_iff.mpr (List.mem_dedup.mpr hw))
  simp [hbits]

/-- The proposed encoding function `f` (`paper.md:115, 160`): append bit `b`, extract Shannon-like
codewords, build their Huffman tree, and replace each codeword by its Huffman codeword. -/
def proposedEncode (b : Bool) (d : List Bool) : List Bool :=
  ((proposedTree b d).encode (parseShannon b (appendBit b d))).get (proposedTree_encode_isSome b d)

/-- Case 1 proposed encoding function `f : {0, 1}* → {0, 1}*` (`paper.md:115, 160-161`). -/
@[expose] def proposedEncodeOne (d : List Bool) : List Bool :=
  proposedEncode true d

/-- Case 2 proposed encoding function (`paper.md:115, 128-156`). -/
@[expose] def proposedEncodeZero (d : List Bool) : List Bool :=
  proposedEncode false d

/-- Encoding the parsed codewords with `proposedTree b d` yields `some (proposedEncode b d)`. -/
theorem encode_proposedTree (b : Bool) (d : List Bool) :
    (proposedTree b d).encode (parseShannon b (appendBit b d)) = some (proposedEncode b d) :=
  (Option.some_get (proposedTree_encode_isSome b d)).symm

/-- The bit length of `proposedEncode b d` equals the weighted external path length of
`proposedTree b d` under empirical codeword frequencies. -/
theorem length_proposedEncode_eq_weightedPathLength (b : Bool) (d : List Bool) :
    (proposedEncode b d).length =
      (proposedTree b d).weightedPathLength
        (fun w => (parseShannon b (appendBit b d)).count w) := by
  rw [count_eq_dec_count (parseShannon b (appendBit b d))]
  exact CodeTree.length_encode_eq_weightedPathLength_count
    (proposedTree_leaves_nodup b d) (encode_proposedTree b d)

/-- Lossless decoder paired with a non-leaf code tree `T`: decode the bit stream to Shannon-like
codewords, flatten, and remove the appended delimiter bit. -/
def proposedDecode (T : CodeTree (List Bool)) (bits : List Bool) : Option (List Bool) :=
  (T.decode bits).map fun L => L.flatten.dropLast

/-! ### Theorem 1: Positive compression (`قضیه 1`) -/

/-- **Sharp compression inequality for any valid Huffman build**: for any `b : Bool`, any binary
string `d`, any valid Huffman tree `T` on the distinct parsed codewords of `appendBit b d`, and
any encoded bit stream `bits`, there is a longest parsed codeword `wmax` such that
`bits.length + count(wmax) ≤ d.length + 1`. -/
theorem theorem1_of_isHuffmanBuild_sharp (b : Bool) (d : List Bool)
    {T : CodeTree (List Bool)}
    (hbuild : IsHuffmanBuild (fun w => (parseShannon b (appendBit b d)).count w)
      ((parseShannon b (appendBit b d)).dedup.map .leaf) T)
    {bits : List Bool}
    (henc : T.encode (parseShannon b (appendBit b d)) = some bits) :
    ∃ wmax ∈ parseShannon b (appendBit b d),
      (∀ w ∈ parseShannon b (appendBit b d), w.length ≤ wmax.length) ∧
      bits.length + (parseShannon b (appendBit b d)).count wmax ≤ d.length + 1 := by
  set L := parseShannon b (appendBit b d) with hL_def
  set syms := L.dedup with hsyms_def
  let freq : List Bool → ℕ := fun w => L.count w
  have hne : syms ≠ [] := parseShannon_dedup_ne_nil b d
  have hnodup : syms.Nodup := List.nodup_dedup L
  have hlang : ∀ w ∈ syms, w ∈ shannonLang b := fun w hw =>
    mem_shannonLang_of_mem_parseShannon b _ (List.mem_dedup.mp hw)
  obtain ⟨wmax, hwmax_syms, hwmax_max⟩ := exists_max_length hne
  have hwmax_L : wmax ∈ L := List.mem_dedup.mp hwmax_syms
  have hwmax_ne : wmax ≠ [] := by
    intro hnil
    exact nil_notMem_shannonLang b (hnil ▸ hlang wmax hwmax_syms)
  have hT_nodup : T.leaves.Nodup := hbuild.leaves_perm.nodup_iff.mpr hnodup
  have hlen_bits : bits.length = T.weightedPathLength freq := by
    change bits.length = T.weightedPathLength (fun w => L.count w)
    rw [count_eq_dec_count L]
    exact CodeTree.length_encode_eq_weightedPathLength_count hT_nodup henc
  have hopt : T.weightedPathLength freq ≤
      (syms.map fun w => (shortenLongest wmax w).length • freq w).sum :=
    hbuild.weightedPathLength_le_of_isPrefixFree hne hnodup (fun _ _ => Nat.zero_le _)
      (shortenLongest_injOn b hlang hwmax_syms)
      (shortenLongest_isPrefixFree b hlang hwmax_syms hwmax_max)
  have hshorten :
      (syms.map fun w => (shortenLongest wmax w).length * freq w).sum + freq wmax =
        (syms.map fun w => w.length * freq w).sum :=
    sum_shortenLongest_add_freq freq hnodup hwmax_syms hwmax_ne
  have hsum : (syms.map fun w => w.length * freq w).sum = (L.map List.length).sum :=
    sum_map_mul_count_eq List.length hnodup (fun w hw => List.mem_dedup.mpr hw)
  have htotal : (L.map List.length).sum = d.length + 1 :=
    sum_length_parseShannon_appendBit b d
  refine ⟨wmax, hwmax_L, fun w hw => hwmax_max w (List.mem_dedup.mpr hw), ?_⟩
  simp only [Nat.nsmul_eq_mul] at hopt
  change bits.length + freq wmax ≤ d.length + 1
  omega

/-- **Generalized Theorem 1 for any valid Huffman tree**: regardless of Huffman tie-breaking,
replacing the parsed codewords of `appendBit b d` with Huffman codewords yields bit length at most
`d.length`. -/
theorem theorem1_of_isHuffmanBuild (b : Bool) (d : List Bool)
    {T : CodeTree (List Bool)}
    (hbuild : IsHuffmanBuild (fun w => (parseShannon b (appendBit b d)).count w)
      ((parseShannon b (appendBit b d)).dedup.map .leaf) T)
    {bits : List Bool}
    (henc : T.encode (parseShannon b (appendBit b d)) = some bits) :
    bits.length ≤ d.length := by
  obtain ⟨wmax, hwmax_mem, -, hbound⟩ := theorem1_of_isHuffmanBuild_sharp b d hbuild henc
  have hpos : 1 ≤ (parseShannon b (appendBit b d)).count wmax :=
    List.count_pos_iff.mpr hwmax_mem
  omega

/-- **Unified Theorem 1 (both Case 1 and Case 2)**: `(proposedEncode b d).length ≤ d.length`. -/
theorem theorem1_positive_compression_general (b : Bool) (d : List Bool) :
    (proposedEncode b d).length ≤ d.length :=
  theorem1_of_isHuffmanBuild b d (proposedTree_isHuffmanBuild b d) (encode_proposedTree b d)

/-- **Theorem 1** (`قضیه 1`, `paper.md:160-161`): for every binary string `d ∈ {0, 1}*`,
the output length `n(f(d))` is at most the input length `n(d)`. -/
theorem theorem1_positive_compression (d : List Bool) :
    (proposedEncodeOne d).length ≤ d.length :=
  theorem1_positive_compression_general true d

/-- **Theorem 1 (signed integer difference form)** (`قضیه 1`, `paper.md:160-161`):
`∀ d ∈ {0, 1}*, n(d) - n(f(d)) ≥ 0` stated in `ℤ` to avoid natural-number truncation. -/
theorem theorem1_positive_compression_int (d : List Bool) :
    0 ≤ (d.length : ℤ) - ((proposedEncodeOne d).length : ℤ) := by
  have h := theorem1_positive_compression d
  omega

/-- **Theorem 1, Case 2** (`حالت دوم`, `paper.md:156`): positive compression also holds under
0-appending and `1* 0` codewords. -/
theorem theorem1_positive_compression_case2 (d : List Bool) :
    (proposedEncodeZero d).length ≤ d.length :=
  theorem1_positive_compression_general false d

/-- **Strict compression criterion**: if a longest parsed codeword of `appendBit b d` occurs at
least twice, then `proposedEncode b d` is strictly shorter than `d`. -/
theorem proposedEncode_length_lt_of_two_le_max_count (b : Bool) (d : List Bool)
    (hfreq : ∀ wmax ∈ parseShannon b (appendBit b d),
      (∀ w ∈ parseShannon b (appendBit b d), w.length ≤ wmax.length) →
      2 ≤ (parseShannon b (appendBit b d)).count wmax) :
    (proposedEncode b d).length < d.length := by
  obtain ⟨wmax, hwmax, hmax, hbound⟩ := theorem1_of_isHuffmanBuild_sharp b d
    (proposedTree_isHuffmanBuild b d) (encode_proposedTree b d)
  have h2 := hfreq wmax hwmax hmax
  omega

/-! ### Theorem 2: Iterated compression monotonicity (`قضیه 2`) -/

/-- **Unified Theorem 2 (succ form)**: every iteration of `proposedEncode b` is non-increasing
in bit length. -/
theorem theorem2_iterated_compression_general_succ (b : Bool) (d : List Bool) (k : ℕ) :
    ((proposedEncode b)^[k + 1] d).length ≤ ((proposedEncode b)^[k] d).length := by
  rw [Function.iterate_succ_apply']
  exact theorem1_positive_compression_general b ((proposedEncode b)^[k] d)

/-- **Unified Theorem 2**: `∀ d ∈ {0, 1}*, ∀ n, n(f^[n](d)) ≤ n(f^[n - 1](d))`. -/
theorem theorem2_iterated_compression_general (b : Bool) (d : List Bool) (n : ℕ) :
    ((proposedEncode b)^[n] d).length ≤ ((proposedEncode b)^[n - 1] d).length := by
  cases n with
  | zero => exact le_rfl
  | succ k =>
    simpa only [Nat.add_sub_cancel] using theorem2_iterated_compression_general_succ b d k

/-- **Theorem 2** (`قضیه 2`, `paper.md:120`): if `d` is encoded `n` times by `f`, then
`n(f^n(d)) ≤ n(f^{n-1}(d))`. -/
theorem theorem2_iterated_compression (d : List Bool) (n : ℕ) :
    (proposedEncodeOne^[n] d).length ≤ (proposedEncodeOne^[n - 1] d).length :=
  theorem2_iterated_compression_general true d n

/-- **Theorem 2 (successor index form)** (`قضیه 2`, `paper.md:120`):
`n(f^{k+1}(d)) ≤ n(f^k(d))` for all `k : ℕ`. -/
theorem theorem2_iterated_compression_succ (d : List Bool) (k : ℕ) :
    (proposedEncodeOne^[k + 1] d).length ≤ (proposedEncodeOne^[k] d).length :=
  theorem2_iterated_compression_general_succ true d k

/-- **Theorem 2 (antitonicity)**: the sequence `n ↦ (proposedEncodeOne^[n] d).length` is
antitone (`Antitone`). -/
theorem theorem2_iterated_antitone (d : List Bool) :
    Antitone fun n : ℕ => (proposedEncodeOne^[n] d).length :=
  antitone_nat_of_succ_le (theorem2_iterated_compression_succ d)

/-- **Theorem 2 (overall bound)**: after any `n` iterations, `(f^n(d)).length ≤ d.length`. -/
theorem theorem2_iterated_le_initial (d : List Bool) (n : ℕ) :
    (proposedEncodeOne^[n] d).length ≤ d.length :=
  theorem2_iterated_antitone d (Nat.zero_le n)

/-- **Theorem 2, Case 2**: iterated monotonicity under 0-appending and `1* 0` codewords. -/
theorem theorem2_iterated_compression_case2 (d : List Bool) (n : ℕ) :
    (proposedEncodeZero^[n] d).length ≤ (proposedEncodeZero^[n - 1] d).length :=
  theorem2_iterated_compression_general false d n

/-- **Generalized Theorem 2 for arbitrary Huffman tie-breaking**: any sequence of encodings
`seq : ℕ → List Bool` where each step `seq (k + 1)` is produced by some valid Huffman tree on
`parseShannon b (appendBit b (seq k))` has antitone bit lengths. -/
theorem theorem2_of_isHuffmanBuild_chain (b : Bool) (seq : ℕ → List Bool)
    (hstep : ∀ k, ∃ T : CodeTree (List Bool),
      IsHuffmanBuild (fun w => (parseShannon b (appendBit b (seq k))).count w)
        ((parseShannon b (appendBit b (seq k))).dedup.map .leaf) T ∧
      T.encode (parseShannon b (appendBit b (seq k))) = some (seq (k + 1))) :
    Antitone fun k => (seq k).length :=
  antitone_nat_of_succ_le fun k => by
    obtain ⟨T, hbuild, henc⟩ := hstep k
    exact theorem1_of_isHuffmanBuild b (seq k) hbuild henc

/-! ### Lossless reversibility and the 1-symbol uniquely-decodable boundary -/

/-- Whenever `appendBit b d` contains at least two distinct Shannon-like codewords, `proposedTree`
is a non-leaf branch `CodeTree.branch l r`. -/
theorem proposedTree_isBranch_of_two_le_dedup (b : Bool) (d : List Bool)
    (h2 : 2 ≤ (parseShannon b (appendBit b d)).dedup.length) :
    ∃ l r : CodeTree (List Bool), proposedTree b d = .branch l r := by
  cases hT : proposedTree b d with
  | leaf a =>
    have hlen : (proposedTree b d).leaves.length = (parseShannon b (appendBit b d)).dedup.length :=
      (proposedTree_leaves_perm b d).length_eq
    rw [hT, CodeTree.leaves_leaf] at hlen
    simp only [List.length_singleton] at hlen
    omega
  | branch l r => exact ⟨l, r, rfl⟩

/-- **Lossless reversibility with positive compression**: whenever `appendBit b d` produces at
least two distinct Shannon-like codewords, `proposedTree b d` yields a prefix-free, uniquely
decodable codebook (`[] ∉ codewordSet`), `proposedDecode` recovers `d` exactly from
`proposedEncode b d`, and `(proposedEncode b d).length ≤ d.length`. -/
theorem proposedEncode_reversible (b : Bool) (d : List Bool)
    (h2 : 2 ≤ (parseShannon b (appendBit b d)).dedup.length) :
    IsPrefixFree (proposedTree b d).codewordSet ∧
      IsUniquelyDecodable (proposedTree b d).codewordSet ∧
      proposedDecode (proposedTree b d) (proposedEncode b d) = some d ∧
      (proposedEncode b d).length ≤ d.length := by
  obtain ⟨l, r, hT⟩ := proposedTree_isBranch_of_two_le_dedup b d h2
  refine ⟨(proposedTree b d).isPrefixFree_codewordSet, ?_, ?_,
    theorem1_positive_compression_general b d⟩
  · rw [hT]
    exact CodeTree.isUniquelyDecodable_codewordSet l r
  · have henc : (CodeTree.branch l r).encode (parseShannon b (appendBit b d)) =
        some (proposedEncode b d) := hT ▸ encode_proposedTree b d
    have hdec := CodeTree.decode_encode l r henc
    simp only [proposedDecode, hT, hdec, Option.map_some, flatten_parseShannon_appendBit,
      dropLast_appendBit]

/-- **1-symbol uniquely-decodable boundary**: on `d = b^m` (`List.replicate m b`), `appendBit b d`
decomposes into `m + 1` copies of the single codeword `[b]`. Under standard `CodeTree` Huffman,
the 1-leaf tree assigns the empty codeword `[]` (length `0 ≤ m`); however, if one requires a
uniquely decodable (hence nonempty) binary codeword `c [b]`, the encoded bit length is at least
`m + 1 > d.length`. -/
theorem one_symbol_all_delim_uniquely_decodable_length_gt (b : Bool) (m : ℕ)
    {c : List Bool → List Bool} (hud : IsUniquelyDecodable (c '' {[b]})) :
    (List.replicate m b).length <
      (((parseShannon b (appendBit b (List.replicate m b))).map c).flatten).length := by
  have hne : c [b] ≠ [] := fun hnil =>
    hud.epsilon_notMem ⟨[b], Set.mem_singleton _, hnil⟩
  have hpos : 1 ≤ (c [b]).length := List.length_pos_of_ne_nil hne
  rw [parseShannon_appendBit_replicate, List.map_replicate, List.length_flatten,
    List.map_replicate, List.sum_replicate, smul_eq_mul, List.length_replicate]
  calc m < m + 1 := Nat.lt_succ_self m
    _ = (m + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (m + 1) * (c [b]).length := Nat.mul_le_mul_left (m + 1) hpos

/-- **Two-mode uniquely-decodable compression**: for every nonempty binary string `d ≠ []`,
choosing the complementary delimiter `b = !(d.head hne)` guarantees an injective, prefix-free,
uniquely decodable binary code (every codeword nonempty) on the distinct parsed codewords whose
total encoded length is at most `d.length`. -/
theorem exists_mode_uniquely_decodable_compression_of_ne_nil {d : List Bool} (hne : d ≠ []) :
    ∃ (b : Bool) (c : List Bool → List Bool),
      let L := parseShannon b (appendBit b d)
      Set.InjOn c {w | w ∈ L.dedup} ∧
      IsPrefixFree (c '' {w | w ∈ L.dedup}) ∧
      IsUniquelyDecodable (c '' {w | w ∈ L.dedup}) ∧
      ((L.map c).flatten).length ≤ d.length := by
  cases d with
  | nil => exact absurd rfl hne
  | cons x xs =>
    let b : Bool := !x
    refine ⟨b, ?_⟩
    set L := parseShannon b (appendBit b (x :: xs)) with hL_def
    by_cases h2 : 2 ≤ L.dedup.length
    · obtain ⟨l, r, hT⟩ := proposedTree_isBranch_of_two_le_dedup b (x :: xs) h2
      let c : List Bool → List Bool := fun w => ((CodeTree.branch l r).encodeSym w).getD []
      have hc_eq : ∀ w ∈ L.dedup, (CodeTree.branch l r).encodeSym w = some (c w) := by
        intro w hw
        have hmem : w ∈ (CodeTree.branch l r).leaves :=
          hT ▸ (proposedTree_leaves_perm b (x :: xs)).mem_iff.mpr hw
        obtain ⟨cw, hcw⟩ := CodeTree.exists_encodeSym_of_mem_leaves hmem
        simp only [c, hcw, Option.getD_some]
      have hcw_mem : ∀ w ∈ L.dedup, (w, c w) ∈ (CodeTree.branch l r).codewords := fun w hw =>
        CodeTree.mem_codewords_of_encodeSym (hc_eq w hw)
      have hinj : Set.InjOn c {w | w ∈ L.dedup} := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hidx : ∀ {M : List (List Bool × List Bool)},
            (M.map Prod.snd).Nodup → ∀ q₁ ∈ M, ∀ q₂ ∈ M, q₁.2 = q₂.2 → q₁ = q₂ := by
          intro M hnd
          induction M with
          | nil => intro _ h; cases h
          | cons q qs ih =>
            simp only [List.map_cons, List.nodup_cons] at hnd
            intro q₁ hq₁ q₂ hq₂ hqeq
            rcases List.mem_cons.mp hq₁ with rfl | hq₁' <;>
              rcases List.mem_cons.mp hq₂ with rfl | hq₂'
            · rfl
            · exact absurd (hqeq ▸ List.mem_map.mpr ⟨q₂, hq₂', rfl⟩) hnd.1
            · exact absurd (hqeq.symm ▸ List.mem_map.mpr ⟨q₁, hq₁', rfl⟩) hnd.1
            · exact ih hnd.2 q₁ hq₁' q₂ hq₂' hqeq
        exact congrArg Prod.fst
          (hidx (CodeTree.branch l r).nodup_map_snd_codewords
            _ (hcw_mem w₁ hw₁) _ (hcw_mem w₂ hw₂) heq)
      have hpf : IsPrefixFree (c '' {w | w ∈ L.dedup}) := by
        rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hpref
        by_contra hne_c
        exact (CodeTree.pairwise_rel_of_ne (fun h => ⟨h.2, h.1⟩)
          (CodeTree.branch l r).pairwise_incomparable_codewords
          (List.mem_map.mpr ⟨_, hcw_mem w₁ hw₁, rfl⟩)
          (List.mem_map.mpr ⟨_, hcw_mem w₂ hw₂, rfl⟩) hne_c).1 hpref
      have hud : IsUniquelyDecodable (c '' {w | w ∈ L.dedup}) :=
        hpf.isUniquelyDecodable fun hnil => by
          rcases hnil with ⟨w, hw, hcw_nil⟩
          have hm := hcw_mem w hw
          rw [hcw_nil, CodeTree.codewords] at hm
          simp at hm
      have henc_eq : (CodeTree.branch l r).encode L = some (L.map c).flatten := by
        have haux : ∀ M : List (List Bool), (∀ w ∈ M, w ∈ L.dedup) →
            (CodeTree.branch l r).encode M = some (M.map c).flatten := by
          intro M hM
          induction M with
          | nil => rfl
          | cons a as ih =>
            simp only [CodeTree.encode, hc_eq a (hM a List.mem_cons_self),
              ih (fun y hy => hM y (List.mem_cons_of_mem a hy)), List.map_cons,
              List.flatten_cons, bind, pure, Option.bind_some]
        exact haux L (fun w hw => List.mem_dedup.mpr hw)
      have hlen : ((L.map c).flatten).length ≤ (x :: xs).length := by
        have hcomp := theorem1_positive_compression_general b (x :: xs)
        have hEq : (L.map c).flatten = proposedEncode b (x :: xs) :=
          Option.some.inj (henc_eq.symm.trans (hT ▸ encode_proposedTree b (x :: xs)))
        rwa [hEq]
      exact ⟨c, hinj, hpf, hud, hlen⟩
    · refine ⟨fun _ => [false], ?_, ?_, ?_, ?_⟩
      · intro w₁ hw₁ w₂ hw₂ _
        cases hded : L.dedup with
        | nil => exact absurd hded (parseShannon_dedup_ne_nil b (x :: xs))
        | cons u us =>
          cases us with
          | nil =>
            rw [hded] at hw₁ hw₂
            have h1 : w₁ = u := List.mem_singleton.mp hw₁
            have h2 : w₂ = u := List.mem_singleton.mp hw₂
            exact h1.trans h2.symm
          | cons v vs =>
            rw [hded] at h2
            simp only [List.length_cons] at h2
            omega
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ _
        rfl
      · refine (show IsPrefixFree ((fun _ : List Bool => [false]) '' {w | w ∈ L.dedup}) by
          rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ _; rfl).isUniquelyDecodable ?_
        rintro ⟨_, _, hnil⟩
        cases hnil
      · cases hded : L.dedup with
        | nil => exact absurd hded (parseShannon_dedup_ne_nil b (x :: xs))
        | cons u us =>
          cases us with
          | cons v vs =>
            rw [hded] at h2
            simp only [List.length_cons] at h2
            omega
          | nil =>
            have hall_u : ∀ w ∈ L, w = u := fun w hw => by
              have hm : w ∈ L.dedup := List.mem_dedup.mpr hw
              rw [hded] at hm
              exact List.mem_singleton.mp hm
            have hx_eq : x = !b := by simp [b]
            have hfirst_ge2 : ∃ w₀ ∈ L, 2 ≤ w₀.length := by
              rw [hL_def, hx_eq]
              exact exists_two_le_length_parseShannon_cons_not b xs
            obtain ⟨w₀, hw₀_mem, hw₀_len⟩ := hfirst_ge2
            have hu_len : 2 ≤ u.length := hall_u w₀ hw₀_mem ▸ hw₀_len
            have hsum_L : (L.map List.length).sum = L.length * u.length := by
              have hmap : L.map List.length = List.replicate L.length u.length := by
                apply List.eq_replicate_iff.mpr
                refine ⟨List.length_map _, ?_⟩
                intro y hy
                rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
                rw [hall_u w hw]
              rw [hmap, List.sum_replicate, smul_eq_mul]
            have htot : (L.map List.length).sum = (x :: xs).length + 1 :=
              sum_length_parseShannon_appendBit b (x :: xs)
            have hL_pos : 1 ≤ L.length :=
              List.length_pos_of_ne_nil (parseShannon_appendBit_ne_nil b (x :: xs))
            have hflat_len : ((L.map fun _ => [false]).flatten).length = L.length := by
              rw [List.length_flatten, List.map_map]
              have h1 : (L.map (List.length ∘ fun _ : List Bool => [false])) =
                  List.replicate L.length 1 := by
                apply List.eq_replicate_iff.mpr
                exact ⟨List.length_map _, fun y hy => by
                  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl⟩
              rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
            rw [hflat_len]
            have hmul : L.length * 2 ≤ L.length * u.length := Nat.mul_le_mul_left L.length hu_len
            omega

end Papers.arxiv_2110_00917
