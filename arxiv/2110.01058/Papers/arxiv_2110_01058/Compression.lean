module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad M. Nagm, Khaled Y. Youssef, Mohammad
   I. Youssef, "Architecture of Network Camera Photo Authentication Scheme using Steganography
   Approach", arXiv:2110.01058, https://arxiv.org/abs/2110.01058. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.Basic
public import CslibFrontier.Algorithms.Lean.Huffman.Optimality
public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Lossless Huffman Compression Stage (Sections 2.4, 2.6, 3)

This module formalizes the Huffman coding stage of `arXiv:2110.01058` (Sections 2.4, 2.6 step 4,
and 3.A--3.B) directly on top of the verified two-queue Huffman tree construction and bit-stream
codec in `CslibFrontier.Algorithms.Lean.Huffman`.

## Main definitions

* `Papers.arxiv_2110_01058.empiricalWeight`: empirical frequency weight counting occurrences of
  each symbol in a message (`paper.md` Section 2.6 step 4).
* `Papers.arxiv_2110_01058.huffmanTreeFor`: two-queue Huffman code tree built from empirical
  symbol frequencies.

## Main results

* `huffman_isBranch_of_two_le`: any Huffman tree built over at least two symbols is a non-leaf
  `CodeTree.branch`, enabling total prefix-free decoding.
* `huffman_lossless_roundtrip`, `huffman_decode_encode_of_two_le`: exact lossless compression and
  decompression round-trip for every message over a multi-symbol alphabet.
* `huffman_compressed_length_eq_weightedPathLength`: compressed bit-stream length equals the
  weighted external path length under empirical symbol counts.
* `huffman_compressed_length_optimal_isPrefixFree`,
  `huffman_compressed_length_optimal_isUniquelyDecodable`: empirical Huffman compression minimizes
  encoded bit length among all prefix-free and uniquely decodable binary codes on the alphabet.
-/

public section

namespace Papers.arxiv_2110_01058

open Cslib.Algorithms.Lean.Huffman

universe u

section HuffmanStage

/-- Empirical frequency weight assigning to each symbol `a` the number of times it occurs in `msg`
(`paper.md` Section 2.6 step 4, line 77). -/
@[expose] def empiricalWeight {α : Type} [DecidableEq α] (msg : List α) (a : α) : ℕ :=
  msg.count a

/-- Build a Huffman `CodeTree` for alphabet `syms` weighted by empirical symbol counts in `msg`. -/
def huffmanTreeFor {α : Type} [DecidableEq α] (syms msg : List α) : Option (CodeTree α) :=
  huffman (empiricalWeight msg) syms

/-- Any nonempty alphabet `syms` yields a Huffman tree via `huffmanTreeFor` whose leaves permute
`syms`. -/
theorem huffmanTreeFor_spec {α : Type} [DecidableEq α] {syms msg : List α} (hne : syms ≠ []) :
    ∃ T, huffmanTreeFor syms msg = some T ∧
      IsHuffmanBuild (empiricalWeight msg) (syms.map .leaf) T ∧
      T.leaves.Perm syms :=
  huffman_spec (w := empiricalWeight msg) hne (fun _ _ ↦ Nat.zero_le _)

/-- Any Huffman tree returned by `huffmanTreeFor` on an alphabet of at least two symbols encodes
and losslessly decodes every message over `syms`. -/
theorem huffmanTreeFor_lossless_roundtrip {α : Type} [DecidableEq α] {syms msg : List α}
    {T : CodeTree α} (h2 : 2 ≤ syms.length) (hT : huffmanTreeFor syms msg = some T)
    (hmsg : ∀ a ∈ msg, a ∈ syms) :
    ∃ bits, T.encode msg = some bits ∧ T.decode bits = some msg := by
  have hne : syms ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨T₀, hT₀, _, hperm⟩ := huffmanTreeFor_spec (msg := msg) hne
  have hEq : T = T₀ := Option.some.inj (hT.symm.trans hT₀)
  subst hEq
  have hsub : ∀ a ∈ msg, a ∈ T.leaves := fun a ha ↦ hperm.symm.subset (hmsg a ha)
  obtain ⟨bits, henc⟩ := CodeTree.exists_encode_of_subset_leaves hsub
  cases T with
  | leaf a =>
    have hlen : 1 = syms.length := by simpa using hperm.length_eq
    omega
  | branch l r => exact ⟨bits, henc, CodeTree.decode_encode l r henc⟩

/-- Any Huffman code tree built from at least two symbols is an internal `CodeTree.branch`. -/
theorem huffman_isBranch_of_two_le {α β : Type u} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {w : α → β} {syms : List α} {T : CodeTree α}
    (h2 : 2 ≤ syms.length) (hw : ∀ a ∈ syms, 0 ≤ w a) (hT : huffman w syms = some T) :
    ∃ l r, T = .branch l r := by
  have hne : syms ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨T₀, hT₀, _, hperm⟩ := huffman_spec hne hw
  have hEq : T = T₀ := Option.some.inj (hT.symm.trans hT₀)
  subst hEq
  cases T with
  | leaf a =>
    have hlen : 1 = syms.length := by simpa using hperm.length_eq
    omega
  | branch l r => exact ⟨l, r, rfl⟩

/-- **Lossless Huffman Decoding**: for any Huffman tree constructed over at least two symbols with
nonnegative weights, `CodeTree.decode` exactly inverts `CodeTree.encode`. -/
theorem huffman_decode_encode_of_two_le {α β : Type u} [DecidableEq α] [AddCommMonoid β]
    [LinearOrder β] [IsOrderedAddMonoid β] {w : α → β} {syms : List α} {T : CodeTree α}
    (h2 : 2 ≤ syms.length) (hw : ∀ a ∈ syms, 0 ≤ w a) (hT : huffman w syms = some T)
    {msg : List α} {bits : List Bool} (henc : T.encode msg = some bits) :
    T.decode bits = some msg := by
  obtain ⟨l, r, rfl⟩ := huffman_isBranch_of_two_le h2 hw hT
  exact CodeTree.decode_encode l r henc

/-- **Existence and Lossless Round-Trip of Huffman Compression**: for any alphabet `syms` of at
least two symbols and any message `msg` whose symbols lie in `syms`, Huffman encoding succeeds and
decoding recovers `msg` identically. -/
theorem huffman_lossless_roundtrip {α β : Type u} [DecidableEq α] [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {w : α → β} {syms : List α} {T : CodeTree α}
    (h2 : 2 ≤ syms.length) (hw : ∀ a ∈ syms, 0 ≤ w a) (hT : huffman w syms = some T)
    {msg : List α} (hmsg : ∀ a ∈ msg, a ∈ syms) :
    ∃ bits, T.encode msg = some bits ∧ T.decode bits = some msg := by
  have hne : syms ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨T₀, hT₀, _, hperm⟩ := huffman_spec hne hw
  have hEq : T = T₀ := Option.some.inj (hT.symm.trans hT₀)
  subst hEq
  have hsub : ∀ a ∈ msg, a ∈ T.leaves := fun a ha ↦ hperm.symm.subset (hmsg a ha)
  obtain ⟨bits, henc⟩ := CodeTree.exists_encode_of_subset_leaves hsub
  exact ⟨bits, henc, huffman_decode_encode_of_two_le h2 hw hT henc⟩

/-- **Empirical Bit-Length Identity**: when `syms` has no duplicate symbols, the compressed bit
length of `msg` under its empirical Huffman tree equals the tree's weighted external path length. -/
theorem huffman_compressed_length_eq_weightedPathLength {α : Type} [DecidableEq α]
    {syms msg : List α} {T : CodeTree α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    (hT : huffmanTreeFor syms msg = some T) {bits : List Bool}
    (henc : T.encode msg = some bits) :
    bits.length = T.weightedPathLength (empiricalWeight msg) := by
  obtain ⟨T₀, hT₀, _, hperm⟩ :=
    huffman_spec (w := empiricalWeight msg) hne (fun _ _ ↦ Nat.zero_le _)
  have hEq : T = T₀ := Option.some.inj (hT.symm.trans hT₀)
  subst hEq
  exact CodeTree.length_encode_eq_weightedPathLength_count (hperm.nodup_iff.mpr hnodup) henc

/-- **Prefix-Free Codebook Property**: every Huffman tree produced by `huffmanTreeFor` over at least
two symbols induces a uniquely decodable, prefix-free binary codebook. -/
theorem huffman_codebook_prefixFree_and_uniquelyDecodable {α : Type} [DecidableEq α]
    {syms msg : List α} {T : CodeTree α} (h2 : 2 ≤ syms.length)
    (hT : huffmanTreeFor syms msg = some T) :
    InformationTheory.IsPrefixFree T.codewordSet ∧
      InformationTheory.IsUniquelyDecodable T.codewordSet := by
  obtain ⟨l, r, rfl⟩ := huffman_isBranch_of_two_le h2 (fun _ _ ↦ Nat.zero_le _) hT
  exact ⟨(CodeTree.branch l r).isPrefixFree_codewordSet,
    CodeTree.isUniquelyDecodable_codewordSet l r⟩

/-- **Optimality of Empirical Huffman Bit Length over Prefix-Free Codes**: on a duplicate-free
alphabet `syms`, the encoded bit length of `msg` under `huffmanTreeFor syms msg` is at most the
encoded bit length under any injective prefix-free binary code on `syms`. -/
theorem huffman_compressed_length_optimal_isPrefixFree {α : Type} [DecidableEq α]
    {syms msg : List α} {T : CodeTree α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    (hT : huffmanTreeFor syms msg = some T) {bits : List Bool}
    (henc : T.encode msg = some bits) {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hpf : InformationTheory.IsPrefixFree (code '' {a | a ∈ syms})) :
    bits.length ≤ (syms.map fun a ↦ (code a).length * msg.count a).sum := by
  rw [huffman_compressed_length_eq_weightedPathLength hne hnodup hT henc]
  simpa [empiricalWeight, Nat.nsmul_eq_mul] using
    huffman_optimal_isPrefixFree (w := empiricalWeight msg) hne hnodup (fun _ _ ↦ Nat.zero_le _)
      hT hinj hpf

/-- **Optimality of Empirical Huffman Bit Length over Uniquely Decodable Codes**: on a
duplicate-free alphabet `syms`, the encoded bit length of `msg` under `huffmanTreeFor syms msg` is
at most that of any injective uniquely decodable binary code on `syms`. -/
theorem huffman_compressed_length_optimal_isUniquelyDecodable {α : Type} [DecidableEq α]
    {syms msg : List α} {T : CodeTree α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    (hT : huffmanTreeFor syms msg = some T) {bits : List Bool}
    (henc : T.encode msg = some bits) {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms})) :
    bits.length ≤ (syms.map fun a ↦ (code a).length * msg.count a).sum := by
  rw [huffman_compressed_length_eq_weightedPathLength hne hnodup hT henc]
  simpa [empiricalWeight, Nat.nsmul_eq_mul] using
    huffman_optimal_isUniquelyDecodable (w := empiricalWeight msg) hne hnodup
      (fun _ _ ↦ Nat.zero_le _) hT hinj hud

private theorem sum_count_eq_length {α : Type*} [DecidableEq α] {syms msg : List α}
    (hnodup : syms.Nodup) (hmsg : ∀ a ∈ msg, a ∈ syms) :
    (syms.map fun a ↦ msg.count a).sum = msg.length := by
  induction msg with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ syms := hmsg x List.mem_cons_self
    have hxs : ∀ a ∈ xs, a ∈ syms := fun a ha ↦ hmsg a (List.mem_cons_of_mem x ha)
    have hstep : ∀ L : List α, L.Nodup → x ∈ L →
        (L.map fun a ↦ (x :: xs).count a).sum = (L.map fun a ↦ xs.count a).sum + 1 := by
      intro L hnd hmem
      induction L with
      | nil => cases hmem
      | cons y ys ihy =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | hys
        · have hrest : (ys.map fun a ↦ (x :: xs).count a) = ys.map fun a ↦ xs.count a :=
            List.map_congr_left fun a ha ↦
              List.count_cons_of_ne (fun h : x = a ↦ hnd.1 (h ▸ ha))
          rw [hrest, List.count_cons_self]
          omega
        · have hne : y ≠ x := fun h ↦ hnd.1 (h ▸ hys)
          rw [List.count_cons_of_ne (Ne.symm hne), ihy hnd.2 hys]
          omega
    rw [hstep syms hnodup hx, ih hxs, List.length_cons]

/-- **Variable-Length Huffman vs. Fixed-Length `k`-Bit Coding Bound (Section 2.6 step 4)**:
for any duplicate-free alphabet `syms` of size at most `2 ^ k` covering all symbols of `msg`,
empirical Huffman encoding produces a bitstream of length at most `k * msg.length`. -/
theorem huffman_compressed_length_le_fixedLength {α : Type} [DecidableEq α]
    {syms msg : List α} {T : CodeTree α} {k : ℕ} {bits : List Bool}
    (hne : syms ≠ []) (hnodup : syms.Nodup) (hk : syms.length ≤ 2 ^ k)
    (hmsg : ∀ a ∈ msg, a ∈ syms) (hT : huffmanTreeFor syms msg = some T)
    (henc : T.encode msg = some bits) :
    bits.length ≤ k * msg.length := by
  let code : α → List Bool := fun a ↦ List.ofFn fun j : Fin k ↦ (syms.idxOf a).testBit j.val
  have hlen_code : ∀ a, (code a).length = k := fun a ↦ by simp [code]
  have hinj : Set.InjOn code {a | a ∈ syms} := by
    intro a ha b hb hEq
    have hidx : syms.idxOf a = syms.idxOf b := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < k
      · have hget := congrArg (fun l : List Bool ↦ l[j]?) hEq
        simpa [code, hj] using hget
      · have ha_lt : syms.idxOf a < 2 ^ k := lt_of_lt_of_le (List.idxOf_lt_length_of_mem ha) hk
        have hb_lt : syms.idxOf b < 2 ^ k := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hb) hk
        have hlt_a : syms.idxOf a < 2 ^ j :=
          lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) (by omega))
        have hlt_b : syms.idxOf b < 2 ^ j :=
          lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt_a, Nat.testBit_lt_two_pow hlt_b]
    have ha_lt : syms.idxOf a < syms.length := List.idxOf_lt_length_of_mem ha
    have hb_lt : syms.idxOf b < syms.length := List.idxOf_lt_length_of_mem hb
    calc
      a = syms[syms.idxOf a]'ha_lt := (List.getElem_idxOf ha_lt).symm
      _ = syms[syms.idxOf b]'hb_lt := by simp [hidx]
      _ = b := List.getElem_idxOf hb_lt
  have hpf : InformationTheory.IsPrefixFree (code '' {a | a ∈ syms}) := by
    rintro c₁ ⟨a, _, rfl⟩ c₂ ⟨b, _, rfl⟩ hpref
    exact hpref.eq_of_length (by rw [hlen_code, hlen_code])
  have hopt := huffman_compressed_length_optimal_isPrefixFree hne hnodup hT henc hinj hpf
  have hsum : (syms.map fun a ↦ (code a).length * msg.count a).sum = k * msg.length := by
    simp_rw [hlen_code]
    have hmul : ∀ L : List α, (L.map fun a ↦ k * msg.count a).sum =
        k * (L.map fun a ↦ msg.count a).sum := by
      intro L
      induction L with
      | nil => simp
      | cons y ys ihL => simp [ihL, Nat.mul_add]
    rw [hmul syms, sum_count_eq_length hnodup hmsg]
  omega

end HuffmanStage

end Papers.arxiv_2110_01058
