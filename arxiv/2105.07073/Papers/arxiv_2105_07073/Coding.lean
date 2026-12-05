module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis S. Xezonakis, Svoronos Leivadaros,
   "N-ary Huffman Encoding Using High-Degree Trees -- A Performance Comparison",
   arXiv:2105.07073, https://arxiv.org/abs/2105.07073. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.Kraft
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Papers.arxiv_2105_07073.NaryTree

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edge Bit-Width, Fixed-Width Binary Encoding, Byte Packing, and Decoding

This module formalizes Section 2.1 (Equation (3), fixed-width binary edge labels, Huffman table
extraction, 8-bit byte packing with zero-bit padding, and the transmitted file layout of Fig. 1)
and Section 2.2 (decoding tree reconstruction without placeholder nodes, `b`-bit chunk traversal,
and padding removal) of `arXiv:2105.07073`, together with the decoding transition count identity
from Section 1.

## Main definitions

* `edgeBitWidth`: Equation (3) bit width `b = Nat.clog 2 n = ⌈log₂ n⌉` per `n`-ary tree edge.
* `edgeBits`, `bitsToPath`, `parseCodeword`: fixed-width `b`-bit binary encoding and parsing of
  `Fin n` child indices via `Cslib.Algorithms.Lean.Huffman.bitsOfNat` and `natOfBits`.
* `NaryTree.pathCodes`, `NaryTree.symbolPathCodes`, `NaryTree.symbolBinaryCodewords`: `n`-ary
  and binary Huffman codebooks (omitting placeholder leaves).
* `NaryTree.encodeSym`, `NaryTree.encodeBits`: symbol and message bit-stream encoders.
* `extraPaddingBits`, `compressedPayloadBytes`, `packBitsToBytes`, `unpackBytesToBits`: 8-bit byte
  packing and zero-bit tail padding.
* `EncodedFile`, `encodeFile`: transmitted file layout of Fig. 1.
* `DecodeTree`, `DecodeTree.ofHuffmanTable`, `DecodeTree.decodeWithSteps`, `decodeFileWithSteps`,
  `decodeFile`: placeholder-free `n`-ary decoding tree and step-counting decoder.

## Main results

* `edgeBitWidth_eq_natCeil_logb`: `edgeBitWidth n = ⌈Real.logb 2 n⌉₊` (Equation (3)).
* `NaryTree.isPrefixFree_symbolPathCodeSet`, `NaryTree.isPrefixFree_symbolBinaryCodewordSet`,
  `NaryTree.isUniquelyDecodable_symbolBinaryCodewordSet`: prefix-freeness and unique decodability
  under Mathlib's `InformationTheory.IsPrefixFree` and `InformationTheory.IsUniquelyDecodable`.
* `NaryTree.length_encodeBits_eq_edgeBitWidth_mul_wpl`: encoded bit length equals `b * WPL(T)`.
* `unpackBytesToBits_packBitsToBytes`: lossless byte-packing round-trip.
* `decodeFileWithSteps_encodeFile`, `decodeFile_encodeFile`: lossless end-to-end encode/decode
  round-trip from the reconstructed placeholder-free Huffman tree, proving simultaneously that
  total decoder tree transitions equal `WPL(T)` (Section 1, Equation (1)).
-/

public section

namespace Papers.arxiv_2105_07073

open Cslib.Algorithms.Lean.Huffman

/-! ## Edge bit-width (Section 2.1, Equation (3)) and fixed-width binary edge labels -/

/-- **Section 2.1, Equation (3)**: number of bits `b = ⌈log₂ n⌉` needed to encode the `n` child
edge indices `0, ..., n - 1` of an internal node in binary. -/
@[expose] def edgeBitWidth (n : ℕ) : ℕ :=
  Nat.clog 2 n

/-- Equation (3) expressed via `Real.logb 2`: `edgeBitWidth n = ⌈log₂ n⌉₊`. -/
theorem edgeBitWidth_eq_natCeil_logb (n : ℕ) :
    edgeBitWidth n = ⌈Real.logb 2 (n : ℝ)⌉₊ := by
  simpa [edgeBitWidth] using (Real.natCeil_logb_natCast 2 n).symm

/-- `n ≤ 2 ^ edgeBitWidth n` for every `n`. -/
theorem le_two_pow_edgeBitWidth (n : ℕ) : n ≤ 2 ^ edgeBitWidth n :=
  Nat.le_pow_clog (by decide) n

/-- For `2 ≤ n`, at least `1` bit per edge is required. -/
theorem one_le_edgeBitWidth {n : ℕ} (hn : 2 ≤ n) : 1 ≤ edgeBitWidth n := by
  by_contra h0
  have hzero : edgeBitWidth n = 0 := by omega
  have hle := le_two_pow_edgeBitWidth n
  rw [hzero, Nat.pow_zero] at hle
  omega

/-- For exact powers of two `n = 2 ^ b`, `edgeBitWidth (2 ^ b) = b`. -/
@[simp] theorem edgeBitWidth_pow_two (b : ℕ) : edgeBitWidth (2 ^ b) = b :=
  Nat.clog_pow 2 b (by decide)

/-- Concrete values of Equation (3) for the degrees benchmarked in `arXiv:2105.07073`. -/
theorem edgeBitWidth_paper_degrees :
    edgeBitWidth 2 = 1 ∧ edgeBitWidth 3 = 2 ∧ edgeBitWidth 4 = 2 ∧ edgeBitWidth 5 = 3 ∧
      edgeBitWidth 6 = 3 ∧ edgeBitWidth 7 = 3 ∧ edgeBitWidth 8 = 3 ∧ edgeBitWidth 16 = 4 := by
  decide

/-- Fixed-width MSB-first binary encoding of child edge index `i : Fin n` using `edgeBitWidth n`
bits (Section 2.1 of `arXiv:2105.07073`). -/
@[expose] def edgeBits (n : ℕ) (i : Fin n) : List Bool :=
  bitsOfNat (edgeBitWidth n) i.val

/-- Every encoded edge label has exact length `edgeBitWidth n`. -/
@[simp] theorem length_edgeBits (n : ℕ) (i : Fin n) :
    (edgeBits n i).length = edgeBitWidth n :=
  length_bitsOfNat _ _

/-- `natOfBits` recovers the child index `i.val` from `edgeBits n i`. -/
@[simp] theorem natOfBits_edgeBits (n : ℕ) (i : Fin n) :
    natOfBits (edgeBits n i) = i.val :=
  natOfBits_bitsOfNat (i.isLt.trans_le (le_two_pow_edgeBitWidth n))

/-- Binary edge encoding is injective on `Fin n`. -/
theorem edgeBits_injective (n : ℕ) : Function.Injective (edgeBits n) := by
  intro i j hij
  apply Fin.ext
  have := congrArg natOfBits hij
  simpa only [natOfBits_edgeBits] using this

/-- Convert an `n`-ary root-to-leaf edge path into its concatenated fixed-width binary codeword. -/
@[expose] def bitsToPath (n : ℕ) (path : List (Fin n)) : List Bool :=
  path.flatMap (edgeBits n)

@[simp] theorem bitsToPath_nil (n : ℕ) : bitsToPath n [] = [] := rfl

@[simp] theorem bitsToPath_cons (n : ℕ) (i : Fin n) (rest : List (Fin n)) :
    bitsToPath n (i :: rest) = edgeBits n i ++ bitsToPath n rest := rfl

/-- Fixed-width binary encoding of a length-1 path `[i]` equals `edgeBits n i`. -/
theorem bitsToPath_singleton (n : ℕ) (i : Fin n) :
    bitsToPath n [i] = edgeBits n i := by
  simp [bitsToPath]

/-- The bit length of `bitsToPath n path` is `edgeBitWidth n * path.length`. -/
@[simp] theorem length_bitsToPath (n : ℕ) (path : List (Fin n)) :
    (bitsToPath n path).length = edgeBitWidth n * path.length := by
  induction path with
  | nil => simp
  | cons i rest ih =>
    rw [bitsToPath_cons, List.length_append, length_edgeBits, ih, List.length_cons]
    ring

/-- Fixed-width binary encoding preserves and reflects list prefixes whenever `2 ≤ n`. -/
theorem bitsToPath_prefix_iff {n : ℕ} (hn : 2 ≤ n) {p₁ p₂ : List (Fin n)} :
    bitsToPath n p₁ <+: bitsToPath n p₂ ↔ p₁ <+: p₂ := by
  constructor
  · induction p₁ generalizing p₂ with
    | nil => intro _; exact List.nil_prefix
    | cons i rest₁ ih =>
      intro hpref
      cases p₂ with
      | nil =>
        have hle := hpref.length_le
        simp only [length_bitsToPath, List.length_cons, List.length_nil, mul_zero] at hle
        have hb := one_le_edgeBitWidth hn
        have : 1 ≤ edgeBitWidth n * (rest₁.length + 1) := by
          exact Nat.mul_pos hb (Nat.succ_pos _)
        omega
      | cons j rest₂ =>
        simp only [bitsToPath_cons] at hpref
        rcases hpref with ⟨t, ht⟩
        rw [List.append_assoc] at ht
        have hlen_eq : (edgeBits n i).length = (edgeBits n j).length := by simp
        have hsplit := List.append_inj ht hlen_eq
        have hij : i = j := edgeBits_injective n hsplit.1
        subst hij
        exact List.cons_prefix_cons.mpr ⟨rfl, ih ⟨t, hsplit.2⟩⟩
  · rintro ⟨t, rfl⟩
    exact ⟨bitsToPath n t, by simp [bitsToPath, List.flatMap_append]⟩

private theorem natOfBits_singleton_ne : natOfBits [false] ≠ natOfBits [true] := by
  have h0 : natOfBits (bitsOfNat 1 0) = 0 := natOfBits_bitsOfNat (by decide)
  have h1 : natOfBits (bitsOfNat 1 1) = 1 := natOfBits_bitsOfNat (by decide)
  have hl0 : (bitsOfNat 1 0).length = 1 := length_bitsOfNat 1 0
  have hl1 : (bitsOfNat 1 1).length = 1 := length_bitsOfNat 1 1
  rcases List.length_eq_one_iff.mp hl0 with ⟨b0, hb0⟩
  rcases List.length_eq_one_iff.mp hl1 with ⟨b1, hb1⟩
  rw [hb0] at h0
  rw [hb1] at h1
  cases b0 <;> cases b1 <;> omega

/-- `natOfBits` is injective on bit lists of equal length. -/
theorem natOfBits_inj_of_length_eq {u v : List Bool} (hlen : u.length = v.length)
    (heq : natOfBits u = natOfBits v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hu : natOfBits (a :: u) = natOfBits [a] * 2 ^ u.length + natOfBits u :=
        natOfBits_append [a] u
      have hv : natOfBits (b :: v) = natOfBits [b] * 2 ^ v.length + natOfBits v :=
        natOfBits_append [b] v
      rw [hu, hv, hlen] at heq
      have hlu := natOfBits_lt_two_pow u
      have hlv := natOfBits_lt_two_pow v
      rw [hlen] at hlu
      have hpow : 0 < 2 ^ v.length := Nat.two_pow_pos _
      have hbit : natOfBits [a] = natOfBits [b] := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (natOfBits [a] + 1) * 2 ^ v.length ≤ natOfBits [b] * 2 ^ v.length :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this
          omega
        · have : (natOfBits [b] + 1) * 2 ^ v.length ≤ natOfBits [a] * 2 ^ v.length :=
            Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this
          omega
      have hab : a = b := by
        cases a <;> cases b
        · rfl
        · exact absurd hbit natOfBits_singleton_ne
        · exact absurd hbit.symm natOfBits_singleton_ne
        · rfl
      have huv : natOfBits u = natOfBits v := by
        rw [hbit] at heq
        omega
      exact congrArg₂ List.cons hab (ih hlen huv)

/-- `bitsOfNat` is a left inverse to `natOfBits` on bit lists of matching length. -/
theorem bitsOfNat_natOfBits (bs : List Bool) : bitsOfNat bs.length (natOfBits bs) = bs :=
  natOfBits_inj_of_length_eq (length_bitsOfNat _ _) (natOfBits_bitsOfNat (natOfBits_lt_two_pow bs))

private def parseCodewordAux (n : ℕ) (hb : 0 < edgeBitWidth n) :
    List Bool → Option (List (Fin n))
  | [] => some []
  | b0 :: bs0 =>
    let bs := b0 :: bs0
    let b := edgeBitWidth n
    if hlen : b ≤ bs.length then
      let idx := natOfBits (bs.take b)
      if hlt : idx < n then
        have : (bs.drop b).length < bs.length := by
          rw [List.length_drop]
          omega
        (parseCodewordAux n hb (bs.drop b)).map (⟨idx, hlt⟩ :: ·)
      else
        none
    else
      none
termination_by bs => bs.length

/-- Parse a fixed-width binary codeword back into a path of `Fin n` child indices, reading
`edgeBitWidth n` bits at a time. -/
def parseCodeword (n : ℕ) (bits : List Bool) : Option (List (Fin n)) :=
  if hb : 0 < edgeBitWidth n then
    parseCodewordAux n hb bits
  else
    if bits.isEmpty then some [] else none

/-- `parseCodeword` is a left inverse to `bitsToPath` for every `2 ≤ n`. -/
theorem parseCodeword_bitsToPath {n : ℕ} (hn : 2 ≤ n) (path : List (Fin n)) :
    parseCodeword n (bitsToPath n path) = some path := by
  have hb_pos : 0 < edgeBitWidth n := one_le_edgeBitWidth hn
  unfold parseCodeword
  rw [dite_eq_left hb_pos]
  induction path with
  | nil =>
    rw [bitsToPath_nil]
    simp [parseCodewordAux]
  | cons i rest ih =>
    rw [bitsToPath_cons]
    have hcons_ne : edgeBits n i ++ bitsToPath n rest ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_append, length_edgeBits, List.length_nil] at hlen
      omega
    cases hlist : edgeBits n i ++ bitsToPath n rest with
    | nil => exact absurd hlist hcons_ne
    | cons hd tl =>
      rw [parseCodewordAux]
      have hlen : edgeBitWidth n ≤ (hd :: tl).length := by
        rw [← hlist, List.length_append, length_edgeBits]
        omega
      have htake : (hd :: tl).take (edgeBitWidth n) = edgeBits n i := by
        rw [← hlist]
        exact List.take_left' (length_edgeBits n i)
      have hdrop : (hd :: tl).drop (edgeBitWidth n) = bitsToPath n rest := by
        rw [← hlist]
        exact List.drop_left' (length_edgeBits n i)
      simp only [hlen, ↓reduceDIte, htake, natOfBits_edgeBits, i.isLt, hdrop, ih, Option.map_some,
        Fin.eta]

/-! ## Codebooks and message bit-stream encoding on `NaryTree` -/

namespace NaryTree

section Codebook

variable {n : ℕ} {α β : Type*}

/-- Root-to-leaf `Fin n` path codebook of `T`. -/
@[expose] def pathCodes : NaryTree n α → List (α × List (Fin n))
  | .leaf a => [(a, [])]
  | .node ch =>
    (List.finRange n).flatMap fun i ↦ (ch i).pathCodes.map fun p ↦ (p.1, i :: p.2)

/-- Non-placeholder `n`-ary path codebook of `T : NaryTree n (Option α)`. -/
@[expose] def symbolPathCodes (T : NaryTree n (Option α)) : List (α × List (Fin n)) :=
  T.pathCodes.filterMap fun p ↦ p.1.map fun a ↦ (a, p.2)

/-- Non-placeholder binary Huffman table extracted from `T : NaryTree n (Option α)` (Section 2.1
of `arXiv:2105.07073`: placeholders are ignored and edges are encoded in `edgeBitWidth n` bits). -/
@[expose] def symbolBinaryCodewords (T : NaryTree n (Option α)) : List (α × List Bool) :=
  T.symbolPathCodes.map fun p ↦ (p.1, bitsToPath n p.2)

/-- Set of `n`-ary symbol codewords in `T`. -/
def symbolPathCodeSet (T : NaryTree n (Option α)) : Set (List (Fin n)) :=
  {c | ∃ a, (a, c) ∈ T.symbolPathCodes}

/-- Set of binary symbol codewords in `T`. -/
def symbolBinaryCodewordSet (T : NaryTree n (Option α)) : Set (List Bool) :=
  {c | ∃ a, (a, c) ∈ T.symbolBinaryCodewords}

/-- Characterization of `symbolBinaryCodewords` as mapping `bitsToPath n` over
`symbolPathCodes`. -/
theorem symbolBinaryCodewords_eq_map (T : NaryTree n (Option α)) :
    T.symbolBinaryCodewords = T.symbolPathCodes.map fun p ↦ (p.1, bitsToPath n p.2) := rfl

@[simp] theorem length_symbolBinaryCodewords (T : NaryTree n (Option α)) :
    T.symbolBinaryCodewords.length = T.symbolPathCodes.length :=
  List.length_map _

@[simp] theorem pathCodes_leaf (a : α) : (leaf (n := n) a).pathCodes = [(a, [])] := rfl

@[simp] theorem map_fst_pathCodes (T : NaryTree n α) :
    T.pathCodes.map Prod.fst = T.leaves := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [pathCodes, leaves_node, List.map_flatMap]
    refine List.flatMap_congr fun i _ ↦ ?_
    simpa [List.map_map, Function.comp_def] using ih i

@[simp] theorem map_length_pathCodes (T : NaryTree n α) :
    (T.pathCodes.map fun p ↦ (p.1, p.2.length)) = T.leafDepths := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [pathCodes, leafDepths_node, List.map_flatMap]
    refine List.flatMap_congr fun i _ ↦ ?_
    rw [← ih i]
    simp [List.map_map, Function.comp_def]

@[simp] theorem map_fst_symbolPathCodes (T : NaryTree n (Option α)) :
    T.symbolPathCodes.map Prod.fst = T.symbolLeaves := by
  unfold symbolPathCodes
  rw [symbolLeaves_eq_filterMap, ← map_fst_pathCodes T]
  induction T.pathCodes with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x, c⟩
    cases x <;> simp [ih]

@[simp] theorem map_fst_symbolBinaryCodewords (T : NaryTree n (Option α)) :
    T.symbolBinaryCodewords.map Prod.fst = T.symbolLeaves := by
  unfold symbolBinaryCodewords
  rw [List.map_map]
  exact map_fst_symbolPathCodes T

@[simp] theorem map_length_symbolPathCodes (T : NaryTree n (Option α)) :
    (T.symbolPathCodes.map fun p ↦ (p.1, p.2.length)) = T.symbolDepths := by
  unfold symbolPathCodes
  rw [symbolDepths_eq_filterMap, ← map_length_pathCodes T]
  induction T.pathCodes with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x, c⟩
    cases x <;> simp [ih]

private theorem pairwise_flatMap {γ δ : Type*} {R : δ → δ → Prop} {l : List γ}
    {f : γ → List δ} (hinner : ∀ x ∈ l, (f x).Pairwise R)
    (hcross : l.Pairwise fun x y ↦ ∀ u ∈ f x, ∀ v ∈ f y, R u v) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.pairwise_cons] at hcross
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hinner x List.mem_cons_self,
      ih (fun y hy ↦ hinner y (List.mem_cons_of_mem x hy)) hcross.2, ?_⟩
    intro u hu v hv
    rcases List.mem_flatMap.mp hv with ⟨y, hy, hvy⟩
    exact hcross.1 y hy u hu v hvy

/-- Distinct leaf entries in `T.pathCodes` have prefix-incomparable `Fin n` paths. -/
theorem pairwise_incomparable_pathCodes (T : NaryTree n α) :
    (T.pathCodes.map Prod.snd).Pairwise (fun c₁ c₂ ↦ ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
  induction T with
  | leaf _ => simp
  | node ch ih =>
    rw [pathCodes, List.map_flatMap]
    refine pairwise_flatMap ?_ ?_
    · intro i _
      have hmap : (((ch i).pathCodes.map fun p ↦ (p.1, i :: p.2)).map Prod.snd) =
          ((ch i).pathCodes.map Prod.snd).map (i :: ·) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact List.pairwise_map.mpr <| (ih i).imp fun h ↦
        ⟨fun hp ↦ h.1 (List.cons_prefix_cons.mp hp).2,
         fun hp ↦ h.2 (List.cons_prefix_cons.mp hp).2⟩
    · refine (List.nodup_finRange n).imp fun {i j} hij ↦ ?_
      intro u hu v hv
      rcases List.mem_map.mp hu with ⟨_, hpu, rfl⟩
      rcases List.mem_map.mp hpu with ⟨p, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨_, hpv, rfl⟩
      rcases List.mem_map.mp hpv with ⟨q, _, rfl⟩
      exact ⟨fun hp ↦ hij (List.cons_prefix_cons.mp hp).1,
        fun hp ↦ hij (List.cons_prefix_cons.mp hp).1.symm⟩

/-- Distinct symbol entries in `T.symbolPathCodes` have prefix-incomparable `Fin n` paths. -/
theorem pairwise_incomparable_symbolPathCodes (T : NaryTree n (Option α)) :
    (T.symbolPathCodes.map Prod.snd).Pairwise (fun c₁ c₂ ↦ ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
  have hsub : (T.symbolPathCodes.map Prod.snd).Sublist (T.pathCodes.map Prod.snd) := by
    unfold symbolPathCodes
    induction T.pathCodes with
    | nil => exact List.Sublist.slnil
    | cons p ps ih =>
      rcases p with ⟨x, c⟩
      cases x with
      | none => exact List.Sublist.cons c ih
      | some a => exact List.Sublist.cons_cons c ih
  exact T.pairwise_incomparable_pathCodes.sublist hsub

/-- Distinct symbol entries in `T.symbolBinaryCodewords` have prefix-incomparable bitstrings
whenever `2 ≤ n`. -/
theorem pairwise_incomparable_symbolBinaryCodewords (hn : 2 ≤ n) (T : NaryTree n (Option α)) :
    (T.symbolBinaryCodewords.map Prod.snd).Pairwise
      (fun c₁ c₂ ↦ ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
  have hmap : T.symbolBinaryCodewords.map Prod.snd =
      (T.symbolPathCodes.map Prod.snd).map (bitsToPath n) := by
    simp [symbolBinaryCodewords, List.map_map, Function.comp_def]
  rw [hmap]
  exact List.pairwise_map.mpr <| T.pairwise_incomparable_symbolPathCodes.imp fun h ↦
    ⟨fun hp ↦ h.1 ((bitsToPath_prefix_iff hn).mp hp),
     fun hp ↦ h.2 ((bitsToPath_prefix_iff hn).mp hp)⟩

/-- Every `NaryTree` symbol codebook over `Fin n` satisfies Mathlib's
`InformationTheory.IsPrefixFree`. -/
theorem isPrefixFree_symbolPathCodeSet (T : NaryTree n (Option α)) :
    InformationTheory.IsPrefixFree T.symbolPathCodeSet := by
  rintro x ⟨a, ha⟩ y ⟨b, hb⟩ hpref
  by_contra hne
  exact (CodeTree.pairwise_rel_of_ne (fun h ↦ ⟨h.2, h.1⟩) T.pairwise_incomparable_symbolPathCodes
    (List.mem_map.mpr ⟨_, ha, rfl⟩) (List.mem_map.mpr ⟨_, hb, rfl⟩) hne).1 hpref

/-- Every `NaryTree` fixed-width binary codebook (`2 ≤ n`) satisfies Mathlib's
`InformationTheory.IsPrefixFree`. -/
theorem isPrefixFree_symbolBinaryCodewordSet (hn : 2 ≤ n) (T : NaryTree n (Option α)) :
    InformationTheory.IsPrefixFree T.symbolBinaryCodewordSet := by
  rintro x ⟨a, ha⟩ y ⟨b, hb⟩ hpref
  by_contra hne
  exact (CodeTree.pairwise_rel_of_ne (fun h ↦ ⟨h.2, h.1⟩)
    (T.pairwise_incomparable_symbolBinaryCodewords hn)
    (List.mem_map.mpr ⟨_, ha, rfl⟩) (List.mem_map.mpr ⟨_, hb, rfl⟩) hne).1 hpref

/-- For a non-leaf tree `node ch`, no path codeword is empty. -/
theorem nil_notMem_symbolPathCodeSet_node (ch : Fin n → NaryTree n (Option α)) :
    [] ∉ (node ch).symbolPathCodeSet := by
  rintro ⟨a, ha⟩
  simp only [symbolPathCodes, pathCodes, List.mem_filterMap, List.mem_flatMap, List.mem_map,
    Option.map_eq_some_iff] at ha
  rcases ha with ⟨⟨_, _⟩, ⟨i, _, ⟨_, _⟩, _, hmk⟩, _, _, hpair⟩
  injection hmk with _ hnil
  injection hpair with _ hnil'
  rw [← hnil] at hnil'
  cases hnil'

/-- For a non-leaf tree `node ch` (`2 ≤ n`), no binary codeword is empty. -/
theorem nil_notMem_symbolBinaryCodewordSet_node (hn : 2 ≤ n)
    (ch : Fin n → NaryTree n (Option α)) :
    [] ∉ (node ch).symbolBinaryCodewordSet := by
  rintro ⟨a, ha⟩
  simp only [symbolBinaryCodewords, List.mem_map, Prod.mk.injEq] at ha
  rcases ha with ⟨⟨a', p⟩, hp, rfl, hnil⟩
  have hlen := congrArg List.length hnil
  rw [length_bitsToPath, List.length_nil] at hlen
  have hb := one_le_edgeBitWidth hn
  have hp_zero : p.length = 0 := by nlinarith
  have hp_nil : p = [] := List.eq_nil_of_length_eq_zero hp_zero
  exact nil_notMem_symbolPathCodeSet_node ch ⟨a', hp_nil ▸ hp⟩

/-- Every non-leaf `NaryTree` fixed-width binary codebook (`2 ≤ n`) satisfies Mathlib's
`InformationTheory.IsUniquelyDecodable`. -/
theorem isUniquelyDecodable_symbolBinaryCodewordSet (hn : 2 ≤ n)
    (ch : Fin n → NaryTree n (Option α)) :
    InformationTheory.IsUniquelyDecodable (node ch).symbolBinaryCodewordSet :=
  ((node ch).isPrefixFree_symbolBinaryCodewordSet hn).isUniquelyDecodable
    (nil_notMem_symbolBinaryCodewordSet_node hn ch)

/-- Weighted sum of binary codeword lengths equals `edgeBitWidth n • WPL(T)`. -/
theorem sum_binaryCodewords_eq_edgeBitWidth_mul_wpl [AddCommMonoid β] (w : α → β)
    (T : NaryTree n (Option α)) :
    (T.symbolBinaryCodewords.map fun p ↦ p.2.length • w p.1).sum =
      edgeBitWidth n • T.weightedPathLength (optWeight w) := by
  rw [weightedPathLength_optWeight_eq_sum_symbolDepths, ← map_length_symbolPathCodes]
  unfold symbolBinaryCodewords
  rw [List.map_map, List.map_map]
  have hstep : ∀ L : List (α × List (Fin n)),
      (L.map fun p ↦ (bitsToPath n p.2).length • w p.1).sum =
        edgeBitWidth n • (L.map fun p ↦ p.2.length • w p.1).sum := by
    intro L
    induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, nsmul_add]
      rw [ih, length_bitsToPath, mul_comm, mul_nsmul]
  exact hstep T.symbolPathCodes

/-- Look up the fixed-width binary codeword for symbol `a` in `T`. -/
@[expose] def encodeSym [DecidableEq α] (T : NaryTree n (Option α)) (a : α) :
    Option (List Bool) :=
  (T.symbolBinaryCodewords.find? fun p ↦ p.1 == a).map Prod.snd

/-- Encode a message `msg : List α` into a raw bit stream by concatenating symbol codewords
(Section 2.1 of `arXiv:2105.07073`). -/
@[expose] def encodeBits [DecidableEq α] (T : NaryTree n (Option α)) :
    List α → Option (List Bool)
  | [] => some []
  | a :: msg => do
    let c ← T.encodeSym a
    let rest ← T.encodeBits msg
    pure (c ++ rest)

theorem mem_symbolBinaryCodewords_of_encodeSym [DecidableEq α] {T : NaryTree n (Option α)}
    {a : α} {c : List Bool} (h : T.encodeSym a = some c) :
    (a, c) ∈ T.symbolBinaryCodewords := by
  unfold encodeSym at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨a', c'⟩, hfind, rfl⟩
  have heq : a' = a := by simpa using List.find?_some hfind
  subst heq
  exact List.mem_of_find?_eq_some hfind

theorem exists_encodeSym_of_mem_symbolLeaves [DecidableEq α] {T : NaryTree n (Option α)} {a : α}
    (ha : a ∈ T.symbolLeaves) : ∃ c, T.encodeSym a = some c := by
  rw [← map_fst_symbolBinaryCodewords] at ha
  rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
  cases hfind : T.symbolBinaryCodewords.find? (fun q ↦ q.1 == p.1) with
  | none => exact absurd (List.find?_eq_none.mp hfind p hp) (by simp)
  | some q => exact ⟨q.2, by simp [encodeSym, hfind]⟩

theorem exists_encodeBits_of_subset_symbolLeaves [DecidableEq α] {T : NaryTree n (Option α)}
    {msg : List α} (hmsg : ∀ a ∈ msg, a ∈ T.symbolLeaves) :
    ∃ bits, T.encodeBits msg = some bits := by
  induction msg with
  | nil => exact ⟨[], rfl⟩
  | cons a msg ih =>
    rcases exists_encodeSym_of_mem_symbolLeaves (hmsg a List.mem_cons_self) with ⟨c, hc⟩
    rcases ih (fun b hb ↦ hmsg b (List.mem_cons_of_mem a hb)) with ⟨rest, hrest⟩
    exact ⟨c ++ rest, by simp [encodeBits, hc, hrest]⟩

private theorem sum_codewords_count_cons [DecidableEq α] {L : List (α × List Bool)}
    (hnodup : (L.map Prod.fst).Nodup) {a : α} {c : List Bool} (hmem : (a, c) ∈ L)
    (msg : List α) :
    (L.map fun p ↦ p.2.length * (a :: msg).count p.1).sum =
      c.length + (L.map fun p ↦ p.2.length * msg.count p.1).sum := by
  induction L with
  | nil => cases hmem
  | cons p ps ih =>
    rcases List.mem_cons.mp hmem with rfl | hps <;>
      simp only [List.map_cons, List.sum_cons, List.nodup_cons] at hnodup ⊢
    · have htail : (ps.map fun q ↦ q.2.length * (a :: msg).count q.1) =
          ps.map fun q ↦ q.2.length * msg.count q.1 :=
        List.map_congr_left fun q hq ↦ by
          rw [List.count_cons_of_ne fun (h : a = q.1) ↦
            hnodup.1 (h ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)]
      rw [htail, List.count_cons_self]
      ring
    · rw [List.count_cons_of_ne fun (h : a = p.1) ↦
          hnodup.1 (h.symm ▸ List.mem_map.mpr ⟨_, hps, rfl⟩), ih hnodup.2 hps]
      omega

/-- **Encoded Bit-Length Identity**: when `T.symbolLeaves.Nodup`, the bit length of
`T.encodeBits msg` equals `edgeBitWidth n * WPL(T)` under the empirical symbol frequencies of
`msg`. -/
theorem length_encodeBits_eq_edgeBitWidth_mul_wpl [DecidableEq α] {T : NaryTree n (Option α)}
    (hnodup : T.symbolLeaves.Nodup) {msg : List α} {bits : List Bool}
    (henc : T.encodeBits msg = some bits) :
    bits.length = edgeBitWidth n * T.weightedPathLength (optWeight fun a ↦ msg.count a) := by
  have hwpl (m : List α) :
      edgeBitWidth n * T.weightedPathLength (optWeight fun a ↦ m.count a) =
        (T.symbolBinaryCodewords.map fun p ↦ p.2.length * m.count p.1).sum := by
    simpa [nsmul_eq_mul] using
      (T.sum_binaryCodewords_eq_edgeBitWidth_mul_wpl (fun a ↦ m.count a)).symm
  rw [hwpl]
  induction msg generalizing bits with
  | nil =>
    simp only [encodeBits, Option.some.injEq] at henc
    subst henc
    simp
  | cons a msg ih =>
    simp only [encodeBits, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at henc
    rcases henc with ⟨c, hc, rest, hrest, rfl⟩
    rw [List.length_append, ih hrest,
      sum_codewords_count_cons (by rwa [map_fst_symbolBinaryCodewords])
        (mem_symbolBinaryCodewords_of_encodeSym hc) msg]

end Codebook

end NaryTree

/-! ## Byte packing, zero-bit tail padding, and Fig. 1 file layout -/

/-- Number of extra zero-fill padding bits added to complete the final 8-bit byte
(Section 2.1 of `arXiv:2105.07073`). -/
@[expose] def extraPaddingBits (numBits : ℕ) : ℕ :=
  (8 - numBits % 8) % 8

/-- Compressed payload size in 8-bit bytes after zero-bit padding. -/
@[expose] def compressedPayloadBytes (numBits : ℕ) : ℕ :=
  (numBits + extraPaddingBits numBits) / 8

/-- `extraPaddingBits` is strictly less than `8`. -/
theorem extraPaddingBits_lt_eight (m : ℕ) : extraPaddingBits m < 8 :=
  Nat.mod_lt _ (by decide)

/-- Padding with `extraPaddingBits m` bits yields a multiple of `8`. -/
theorem eight_dvd_add_extraPaddingBits (m : ℕ) : 8 ∣ m + extraPaddingBits m := by
  unfold extraPaddingBits
  omega

/-- Compressed payload size in bytes equals `⌈numBits / 8⌉ = (numBits + 7) / 8`. -/
theorem compressedPayloadBytes_eq_ceil_div (m : ℕ) :
    compressedPayloadBytes m = (m + 7) / 8 := by
  unfold compressedPayloadBytes extraPaddingBits
  omega

/-- Compressed payload size in bytes is monotone in the encoded bit length. -/
@[gcongr] theorem compressedPayloadBytes_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    compressedPayloadBytes m₁ ≤ compressedPayloadBytes m₂ := by
  rw [compressedPayloadBytes_eq_ceil_div, compressedPayloadBytes_eq_ceil_div]
  exact Nat.div_le_div_right (by omega)

/-- Pack an 8-bit chunk (MSB-first) into a `UInt8`. -/
@[expose] def packEightBits (bs : List Bool) : UInt8 :=
  UInt8.ofNat (natOfBits bs)

/-- Unpack a `UInt8` into its 8-bit MSB-first representation. -/
@[expose] def unpackByte (b : UInt8) : List Bool :=
  bitsOfNat 8 b.toNat

/-- Unpacking a packed 8-bit chunk recovers the exact 8 bits. -/
theorem unpackByte_packEightBits {bs : List Bool} (hlen : bs.length = 8) :
    unpackByte (packEightBits bs) = bs := by
  unfold unpackByte packEightBits
  have hlt : natOfBits bs < 256 := by
    simpa [hlen] using natOfBits_lt_two_pow bs
  have htoNat : (UInt8.ofNat (natOfBits bs)).toNat = natOfBits bs := by
    simp [Nat.mod_eq_of_lt hlt]
  rw [htoNat, ← hlen]
  exact bitsOfNat_natOfBits bs

/-- Pack a bit stream whose length is a multiple of `8` into a list of `UInt8` bytes. -/
@[expose] def packBitsChunked : List Bool → List UInt8
  | [] => []
  | b :: bs =>
    let chunk := (b :: bs).take 8
    let rest := (b :: bs).drop 8
    have : rest.length < (b :: bs).length := by
      simp only [rest, List.length_drop, List.length_cons]
      omega
    packEightBits chunk :: packBitsChunked rest
termination_by bs => bs.length

/-- Pack an arbitrary bit stream into 8-bit bytes with zero-bit padding at the end, returning
`(bytes, extraBits)` (Section 2.1 of `arXiv:2105.07073`). -/
@[expose] def packBitsToBytes (bits : List Bool) : List UInt8 × ℕ :=
  let extra := extraPaddingBits bits.length
  (packBitsChunked (bits ++ List.replicate extra false), extra)

/-- Unpack a byte list into bits and omit the final `extraBits` padding bits
(Section 2.2 of `arXiv:2105.07073`). -/
@[expose] def unpackBytesToBits (bytes : List UInt8) (extraBits : ℕ) : List Bool :=
  let allBits := bytes.flatMap unpackByte
  allBits.take (allBits.length - extraBits)

private theorem flatMap_unpackByte_packBitsChunked (bs : List Bool) (hdvd : 8 ∣ bs.length) :
    (packBitsChunked bs).flatMap unpackByte = bs := by
  suffices h : ∀ k (l : List Bool), l.length ≤ k → 8 ∣ l.length →
      (packBitsChunked l).flatMap unpackByte = l from h bs.length bs le_rfl hdvd
  intro k
  induction k with
  | zero =>
    intro l hl _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    subst hnil
    simp [packBitsChunked]
  | succ k ih =>
    intro l hl hdvd
    cases l with
    | nil => simp [packBitsChunked]
    | cons b bs =>
      have hge : 8 ≤ (b :: bs).length := by
        rcases hdvd with ⟨q, hq⟩
        have hpos : 1 ≤ (b :: bs).length := by simp
        have hq_pos : 1 ≤ q := by omega
        omega
      have hchunk_len : ((b :: bs).take 8).length = 8 := by
        rw [List.length_take]
        omega
      have hdrop_len : ((b :: bs).drop 8).length ≤ k := by
        rw [List.length_drop]
        omega
      have hdrop_dvd : 8 ∣ ((b :: bs).drop 8).length := by
        rw [List.length_drop]
        rcases hdvd with ⟨q, hq⟩
        exact ⟨q - 1, by omega⟩
      rw [packBitsChunked, List.flatMap_cons, unpackByte_packEightBits hchunk_len,
        ih _ hdrop_len hdrop_dvd, List.take_append_drop]

private theorem length_packBitsChunked (bs : List Bool) (hdvd : 8 ∣ bs.length) :
    (packBitsChunked bs).length = bs.length / 8 := by
  have hbits := congrArg List.length (flatMap_unpackByte_packBitsChunked bs hdvd)
  have hflat : ((packBitsChunked bs).flatMap unpackByte).length =
      8 * (packBitsChunked bs).length := by
    rw [List.length_flatMap]
    have hconst : (packBitsChunked bs).map (fun x ↦ (unpackByte x).length) =
        List.replicate (packBitsChunked bs).length 8 := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp [unpackByte]
    rw [hconst, List.sum_replicate]
    simp [mul_comm]
  rw [hflat] at hbits
  omega

/-- **Lossless Byte-Packing Round-Trip**: packing a bit stream into 8-bit bytes with zero-bit
padding and then unpacking while removing `extraBits` recovers the exact original bit stream. -/
theorem unpackBytesToBits_packBitsToBytes (bits : List Bool) :
    unpackBytesToBits (packBitsToBytes bits).1 (packBitsToBytes bits).2 = bits := by
  unfold unpackBytesToBits packBitsToBytes
  dsimp only
  set padded := bits ++ List.replicate (extraPaddingBits bits.length) false
  have hlen : padded.length = bits.length + extraPaddingBits bits.length := by
    simp [padded]
  have hdvd : 8 ∣ padded.length := hlen ▸ eight_dvd_add_extraPaddingBits bits.length
  rw [flatMap_unpackByte_packBitsChunked padded hdvd, hlen, Nat.add_sub_cancel]
  exact List.take_left' rfl

/-- The number of bytes produced by `packBitsToBytes bits` equals `compressedPayloadBytes`. -/
theorem length_packBitsToBytes (bits : List Bool) :
    (packBitsToBytes bits).1.length = compressedPayloadBytes bits.length := by
  unfold packBitsToBytes compressedPayloadBytes
  dsimp only
  set padded := bits ++ List.replicate (extraPaddingBits bits.length) false
  have hlen : padded.length = bits.length + extraPaddingBits bits.length := by
    simp [padded]
  rw [length_packBitsChunked padded (hlen ▸ eight_dvd_add_extraPaddingBits bits.length), hlen]

/-- The second component of `packBitsToBytes bits` equals `extraPaddingBits bits.length`. -/
@[simp] theorem snd_packBitsToBytes (bits : List Bool) :
    (packBitsToBytes bits).2 = extraPaddingBits bits.length := rfl

/-- Transmitted file structure of an `n`-ary Huffman encoded message (Section 2.1, Fig. 1 of
`arXiv:2105.07073`). -/
@[ext] structure EncodedFile (α : Type*) where
  /-- Degree `n` of the Huffman tree (Fig. 1 field i). -/
  degree : ℕ
  /-- Number of zero-fill extra bits appended to complete the final byte (Fig. 1 field ii). -/
  extraBits : ℕ
  /-- Number of symbols/bytes in the original message (Fig. 1 field iii). -/
  initialSize : ℕ
  /-- Number of bytes in the compressed payload (Fig. 1 field iv). -/
  compressedSize : ℕ
  /-- Number of entries in the Huffman table (Fig. 1 field v). -/
  numTableEntries : ℕ
  /-- Byte-packed encoded symbol payload (Fig. 1 field vi). -/
  payload : List UInt8
  /-- Huffman table mapping each distinct symbol to its binary codeword (Fig. 1 field vii). -/
  huffmanTable : List (α × List Bool)

/-- Encode a message `msg : List α` using `T : NaryTree n (Option α)` into the transmitted
`EncodedFile α` structure (Section 2.1 and Fig. 1 of `arXiv:2105.07073`). -/
@[expose] def encodeFile {α : Type*} [DecidableEq α] {n : ℕ} (T : NaryTree n (Option α))
    (msg : List α) : Option (EncodedFile α) :=
  (T.encodeBits msg).map fun bits ↦
    let packed := packBitsToBytes bits
    let table := T.symbolBinaryCodewords
    { degree := n
      extraBits := packed.2
      initialSize := msg.length
      compressedSize := packed.1.length
      numTableEntries := table.length
      payload := packed.1
      huffmanTable := table }

/-- Explicit header-field characterization of `encodeFile T msg` when `T.encodeBits msg = some
bits`. -/
theorem encodeFile_of_encodeBits {α : Type*} [DecidableEq α] {n : ℕ}
    {T : NaryTree n (Option α)} {msg : List α} {bits : List Bool}
    (h : T.encodeBits msg = some bits) :
    encodeFile T msg = some
      { degree := n
        extraBits := extraPaddingBits bits.length
        initialSize := msg.length
        compressedSize := compressedPayloadBytes bits.length
        numTableEntries := T.symbolPathCodes.length
        payload := (packBitsToBytes bits).1
        huffmanTable := T.symbolBinaryCodewords } := by
  simp [encodeFile, h, length_packBitsToBytes, snd_packBitsToBytes]

/-! ## Section 2.2: Placeholder-free decoding tree and lossless round-trip -/

/-- A possibly non-full `n`-ary decoding tree reconstructed from a Huffman table (Section 2.2 of
`arXiv:2105.07073`: placeholder leaves are omitted, so unused child slots hold `empty`). -/
inductive DecodeTree (n : ℕ) (α : Type*) : Type _
  | empty : DecodeTree n α
  | leaf (sym : α) : DecodeTree n α
  | node (children : Fin n → DecodeTree n α) : DecodeTree n α

namespace DecodeTree

section BuildAndDecode

variable {n : ℕ} {α : Type*}

/-- Relational characterization: decoding tree `T` contains leaf `a` along path `p`. -/
inductive HasLeafAt : DecodeTree n α → List (Fin n) → α → Prop
  | leaf (a : α) : HasLeafAt (.leaf a) [] a
  | step {ch : Fin n → DecodeTree n α} {i : Fin n} {p : List (Fin n)} {a : α} :
      HasLeafAt (ch i) p a → HasLeafAt (.node ch) (i :: p) a

/-- Every non-empty subtree contains at least one symbol leaf (no dead empty internal nodes). -/
inductive NonemptySubtrees : DecodeTree n α → Prop
  | empty : NonemptySubtrees .empty
  | leaf (a : α) : NonemptySubtrees (.leaf a)
  | node {ch : Fin n → DecodeTree n α}
      (hch : ∀ i, NonemptySubtrees (ch i))
      (hex : ∃ i p a, HasLeafAt (ch i) p a) :
      NonemptySubtrees (.node ch)

private theorem NonemptySubtrees.exists_hasLeafAt {T : DecodeTree n α} (hne : T ≠ .empty)
    (h : NonemptySubtrees T) : ∃ p a, HasLeafAt T p a := by
  cases h with
  | empty => exact absurd rfl hne
  | leaf a => exact ⟨[], a, .leaf a⟩
  | node _ hex =>
    rcases hex with ⟨i, p, a, ha⟩
    exact ⟨i :: p, a, .step ha⟩

/-- Insert `(path, a)` into a `DecodeTree n α`, returning `none` on prefix collision. -/
@[expose] def insertPath : List (Fin n) → α → DecodeTree n α → Option (DecodeTree n α)
  | [], a, .empty => some (.leaf a)
  | [], _, .leaf _ => none
  | [], _, .node _ => none
  | i :: rest, a, .empty =>
    (insertPath rest a .empty).map fun child ↦
      .node fun j ↦ if j = i then child else .empty
  | _ :: _, _, .leaf _ => none
  | i :: rest, a, .node ch =>
    (insertPath rest a (ch i)).map fun child ↦
      .node fun j ↦ if j = i then child else ch j

private theorem insertPath_spec (p : List (Fin n)) (a : α) (t : DecodeTree n α)
    (hne : NonemptySubtrees t)
    (hdisj : ∀ q b, HasLeafAt t q b → ¬ p <+: q ∧ ¬ q <+: p) :
    ∃ T, insertPath p a t = some T ∧
      NonemptySubtrees T ∧
      T ≠ .empty ∧
      ∀ q b, HasLeafAt T q b ↔ (q = p ∧ b = a) ∨ HasLeafAt t q b := by
  induction p generalizing t with
  | nil =>
    cases t with
    | empty =>
      refine ⟨.leaf a, rfl, .leaf a, by simp, fun q b ↦ ?_⟩
      constructor
      · intro h; cases h; exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | h)
        · exact .leaf b
        · cases h
    | leaf b =>
      exact absurd List.nil_prefix (hdisj [] b (.leaf b)).1
    | node ch =>
      rcases hne.exists_hasLeafAt (by simp) with ⟨q, b, hq⟩
      exact absurd List.nil_prefix (hdisj q b hq).1
  | cons i rest ih =>
    cases t with
    | empty =>
      have hdisj_empty : ∀ q b, HasLeafAt (DecodeTree.empty : DecodeTree n α) q b →
          ¬ rest <+: q ∧ ¬ q <+: rest := fun _ _ h ↦ nomatch h
      rcases ih .empty .empty hdisj_empty with ⟨child, hins, hchild_ne, _, hchild_iff⟩
      let ch : Fin n → DecodeTree n α := fun j ↦ if j = i then child else .empty
      refine ⟨.node ch, by simp [insertPath, hins, ch], ?_, by simp, ?_⟩
      · refine .node (fun j ↦ ?_) ?_
        · by_cases hj : j = i
          · subst hj; simpa [ch] using hchild_ne
          · simpa [ch, hj] using NonemptySubtrees.empty
        · exact ⟨i, rest, a, by simpa [ch] using (hchild_iff rest a).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · intro q b
        constructor
        · intro h
          cases h with
          | @step _ j q' _ hq' =>
            by_cases hj : j = i
            · subst hj
              simp only [ch, ↓reduceIte] at hq'
              rcases (hchild_iff q' b).mp hq' with ⟨rfl, rfl⟩ | hemp
              · exact Or.inl ⟨rfl, rfl⟩
              · cases hemp
            · simp only [ch, hj, ↓reduceIte] at hq'
              cases hq'
        · rintro (⟨rfl, rfl⟩ | hemp)
          · exact .step (by simpa [ch] using (hchild_iff rest b).mpr (Or.inl ⟨rfl, rfl⟩))
          · cases hemp
    | leaf b =>
      exact absurd List.nil_prefix (hdisj [] b (.leaf b)).2
    | node ch =>
      cases hne with
      | node hch_ne _ =>
        have hdisj_i : ∀ q b, HasLeafAt (ch i) q b → ¬ rest <+: q ∧ ¬ q <+: rest := by
          intro q b hq
          have h := hdisj (i :: q) b (.step hq)
          exact ⟨fun hp ↦ h.1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩),
            fun hp ↦ h.2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)⟩
        rcases ih (ch i) (hch_ne i) hdisj_i with ⟨child, hins, hchild_ne, _, hchild_iff⟩
        let ch' : Fin n → DecodeTree n α := fun j ↦ if j = i then child else ch j
        refine ⟨.node ch', by simp [insertPath, hins, ch'], ?_, by simp, ?_⟩
        · refine .node (fun j ↦ ?_) ?_
          · by_cases hj : j = i
            · subst hj; simpa [ch'] using hchild_ne
            · simpa [ch', hj] using hch_ne j
          · exact ⟨i, rest, a, by simpa [ch'] using (hchild_iff rest a).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · intro q b
          constructor
          · intro h
            cases h with
            | @step _ j q' _ hq' =>
              by_cases hj : j = i
              · subst hj
                simp only [ch', ↓reduceIte] at hq'
                rcases (hchild_iff q' b).mp hq' with ⟨rfl, rfl⟩ | hold
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr (.step hold)
              · simp only [ch', hj, ↓reduceIte] at hq'
                exact Or.inr (.step hq')
          · rintro (⟨rfl, rfl⟩ | hold)
            · exact .step (by simpa [ch'] using (hchild_iff rest b).mpr (Or.inl ⟨rfl, rfl⟩))
            · cases hold with
              | @step _ j q' _ hq' =>
                by_cases hj : j = i
                · subst hj
                  exact .step (by simpa [ch'] using (hchild_iff q' b).mpr (Or.inr hq'))
                · exact .step (by simpa [ch', hj] using hq')

/-- Build a placeholder-free `DecodeTree n α` from a table of `(symbol, path)` pairs. -/
@[expose] def ofPathTable (n : ℕ) (table : List (α × List (Fin n))) : Option (DecodeTree n α) :=
  table.foldlM (fun acc entry ↦ insertPath entry.2 entry.1 acc) .empty

/-- Reconstruct a placeholder-free `DecodeTree n α` from a binary Huffman table
(Section 2.2 of `arXiv:2105.07073`). -/
def ofHuffmanTable (n : ℕ) (table : List (α × List Bool)) : Option (DecodeTree n α) := do
  let pathTable ← table.mapM fun entry ↦
    (parseCodeword n entry.2).map fun p ↦ (entry.1, p)
  ofPathTable n pathTable

private theorem foldlM_insertPath_spec (table : List (α × List (Fin n)))
    (acc : DecodeTree n α) (hne : NonemptySubtrees acc)
    (hpw : (table.map Prod.snd).Pairwise fun p₁ p₂ ↦ ¬ p₁ <+: p₂ ∧ ¬ p₂ <+: p₁)
    (hacc : ∀ entry ∈ table, ∀ q b, HasLeafAt acc q b → ¬ entry.2 <+: q ∧ ¬ q <+: entry.2) :
    ∃ res : DecodeTree n α,
      table.foldlM (fun t entry ↦ insertPath entry.2 entry.1 t) acc = some res ∧
      NonemptySubtrees res ∧
      (∀ q b, HasLeafAt res q b ↔ (b, q) ∈ table ∨ HasLeafAt acc q b) := by
  induction table generalizing acc with
  | nil =>
    exact ⟨acc, rfl, hne, fun q b ↦ by simp⟩
  | cons entry rest ih =>
    simp only [List.map_cons, List.pairwise_cons, List.forall_mem_map] at hpw
    rcases insertPath_spec entry.2 entry.1 acc hne (hacc entry List.mem_cons_self) with
      ⟨T₁, hins, hne₁, _, hiff₁⟩
    have hacc₁ : ∀ e ∈ rest, ∀ q b, HasLeafAt T₁ q b → ¬ e.2 <+: q ∧ ¬ q <+: e.2 := by
      intro e he q b hq
      rcases (hiff₁ q b).mp hq with ⟨rfl, rfl⟩ | hold
      · exact ⟨(hpw.1 e he).2, (hpw.1 e he).1⟩
      · exact hacc e (List.mem_cons_of_mem entry he) q b hold
    rcases ih T₁ hne₁ hpw.2 hacc₁ with ⟨res, hfold, hne_res, hiff_res⟩
    refine ⟨res, by simp [List.foldlM_cons, hins, hfold], hne_res, ?_⟩
    intro q b
    rw [hiff_res, hiff₁]
    constructor
    · rintro (hr | ⟨rfl, rfl⟩ | ha)
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · exact Or.inl List.mem_cons_self
      · exact Or.inr ha
    · rintro (hmem | ha)
      · rcases List.mem_cons.mp hmem with hhead | htail
        · exact Or.inr (Or.inl ⟨(Prod.mk.inj hhead).2, (Prod.mk.inj hhead).1⟩)
        · exact Or.inl htail
      · exact Or.inr (Or.inr ha)

/-- Reconstructing a `DecodeTree` from any nonempty prefix-free path table succeeds and places
every `(a, p)` entry at exact path `p` (with zero placeholder nodes). -/
theorem ofPathTable_spec {table : List (α × List (Fin n))} (hne : table ≠ [])
    (hpw : (table.map Prod.snd).Pairwise fun p₁ p₂ ↦ ¬ p₁ <+: p₂ ∧ ¬ p₂ <+: p₁) :
    ∃ T : DecodeTree n α,
      ofPathTable n table = some T ∧
      T ≠ .empty ∧
      ∀ q b, HasLeafAt T q b ↔ (b, q) ∈ table := by
  have hacc : ∀ entry ∈ table, ∀ q b, HasLeafAt (DecodeTree.empty : DecodeTree n α) q b →
      ¬ entry.2 <+: q ∧ ¬ q <+: entry.2 := fun _ _ _ _ h ↦ nomatch h
  rcases foldlM_insertPath_spec table .empty .empty hpw hacc with ⟨T, hfold, _, hiff⟩
  refine ⟨T, hfold, ?_, fun q b ↦ ?_⟩
  · intro hemp
    subst hemp
    rcases List.exists_mem_of_ne_nil table hne with ⟨⟨b, q⟩, hmem⟩
    have hhas : HasLeafAt (DecodeTree.empty : DecodeTree n α) q b := (hiff q b).mpr (Or.inl hmem)
    cases hhas
  · rw [hiff]
    exact ⟨fun h ↦ h.elim id (fun hn ↦ nomatch hn), Or.inl⟩

/-- Decode one symbol from `bits`, reading `edgeBitWidth n` bits per internal node and returning
`(symbol, remainingBits, transitions)`. -/
@[expose] def decodeOneWithSteps : DecodeTree n α → List Bool → Option (α × List Bool × ℕ)
  | .empty, _ => none
  | .leaf a, bits => some (a, bits, 0)
  | .node ch, bits =>
    let b := edgeBitWidth n
    if b ≤ bits.length then
      let idx := natOfBits (bits.take b)
      if hlt : idx < n then
        (decodeOneWithSteps (ch ⟨idx, hlt⟩) (bits.drop b)).map fun (a, rem, steps) ↦
          (a, rem, steps + 1)
      else
        none
    else
      none

private theorem decodeOneWithSteps_length_le {T : DecodeTree n α} {bits rem : List Bool}
    {a : α} {steps : ℕ} (h : T.decodeOneWithSteps bits = some (a, rem, steps)) :
    rem.length + edgeBitWidth n * steps = bits.length := by
  induction T generalizing bits steps with
  | empty => cases h
  | leaf x =>
    simp only [decodeOneWithSteps, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    simp
  | node ch ih =>
    simp only [decodeOneWithSteps] at h
    by_cases hlen : edgeBitWidth n ≤ bits.length
    · simp only [hlen, ↓reduceIte] at h
      by_cases hlt : natOfBits (bits.take (edgeBitWidth n)) < n
      · simp only [hlt, ↓reduceDIte, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨a', rem', s'⟩, hrec, hprod⟩
        dsimp only at hprod
        rcases Prod.mk.inj hprod with ⟨rfl, hprod2⟩
        rcases Prod.mk.inj hprod2 with ⟨rfl, rfl⟩
        have hih := ih _ hrec
        rw [List.length_drop] at hih
        rw [Nat.mul_add, mul_one]
        omega
      · simp only [hlt, ↓reduceDIte] at h
        cases h
    · simp only [hlen, ↓reduceIte] at h
      cases h

private theorem decodeOneWithSteps_node_length_lt (hn : 2 ≤ n)
    {ch : Fin n → DecodeTree n α} {bits rem : List Bool} {a : α} {steps : ℕ}
    (h : (DecodeTree.node ch).decodeOneWithSteps bits = some (a, rem, steps)) :
    rem.length < bits.length := by
  have heq := decodeOneWithSteps_length_le h
  have hb := one_le_edgeBitWidth hn
  simp only [decodeOneWithSteps] at h
  by_cases hlen : edgeBitWidth n ≤ bits.length
  · simp only [hlen, ↓reduceIte] at h
    by_cases hlt : natOfBits (bits.take (edgeBitWidth n)) < n
    · simp only [hlt, ↓reduceDIte, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨a', rem', s'⟩, _, hprod⟩
      dsimp only at hprod
      rcases Prod.mk.inj hprod with ⟨rfl, hprod2⟩
      rcases Prod.mk.inj hprod2 with ⟨rfl, rfl⟩
      have hpos : 1 ≤ edgeBitWidth n * (s' + 1) := Nat.mul_pos hb (Nat.succ_pos _)
      omega
    · simp only [hlt, ↓reduceDIte] at h
      cases h
  · simp only [hlen, ↓reduceIte] at h
    cases h

/-- Navigating a `DecodeTree` along `bitsToPath n p ++ rest` reaches leaf `a` in exactly `p.length`
node transitions whenever `HasLeafAt T p a`. -/
theorem decodeOneWithSteps_append_of_hasLeafAt {T : DecodeTree n α} {p : List (Fin n)} {a : α}
    (hleaf : HasLeafAt T p a) (rest : List Bool) :
    T.decodeOneWithSteps (bitsToPath n p ++ rest) = some (a, rest, p.length) := by
  induction p generalizing T with
  | nil =>
    cases hleaf
    rfl
  | cons i p ih =>
    cases hleaf with
    | @step ch _ _ _ hchild =>
      rw [bitsToPath_cons, List.append_assoc, decodeOneWithSteps]
      have hlen : edgeBitWidth n ≤ (edgeBits n i ++ (bitsToPath n p ++ rest)).length := by
        rw [List.length_append, length_edgeBits]
        omega
      have htake : (edgeBits n i ++ (bitsToPath n p ++ rest)).take (edgeBitWidth n) =
          edgeBits n i := List.take_left' (length_edgeBits n i)
      have hdrop : (edgeBits n i ++ (bitsToPath n p ++ rest)).drop (edgeBitWidth n) =
          bitsToPath n p ++ rest := List.drop_left' (length_edgeBits n i)
      simp only [hlen, ↓reduceIte, ↓reduceDIte, htake, natOfBits_edgeBits, i.isLt, Fin.eta, hdrop,
        ih hchild, Option.map_some, List.length_cons]

private def decodeWithStepsAux (hn : 2 ≤ n) (ch : Fin n → DecodeTree n α) :
    List Bool → Option (List α × ℕ)
  | [] => some ([], 0)
  | b :: bs =>
    match h : (DecodeTree.node ch).decodeOneWithSteps (b :: bs) with
    | none => none
    | some (a, rem, steps) =>
      have : rem.length ≤ bs.length := by
        have hlt := decodeOneWithSteps_node_length_lt hn h
        simp only [List.length_cons] at hlt
        omega
      (decodeWithStepsAux hn ch rem).map fun (rest, totalSteps) ↦ (a :: rest, steps + totalSteps)
termination_by bs => bs.length

/-- Decode a complete bit stream using a non-leaf `DecodeTree n α`, returning `(decodedSymbols,
totalNodeTransitions)` (Sections 1 and 2.2 of `arXiv:2105.07073`). -/
def decodeWithSteps (T : DecodeTree n α) (bits : List Bool) : Option (List α × ℕ) :=
  if hn : 2 ≤ n then
    match T with
    | .empty => none
    | .leaf _ => none
    | .node ch => decodeWithStepsAux hn ch bits
  else
    none

end BuildAndDecode

end DecodeTree

/-- Decode a transmitted `EncodedFile α` by reconstructing the placeholder-free `DecodeTree` from
`ef.huffmanTable`, unpacking `ef.payload` while omitting `ef.extraBits` padding bits, and walking
the tree, returning `(decodedMessage, totalNodeTransitions)` (Sections 1 and 2.2 of
`arXiv:2105.07073`). -/
def decodeFileWithSteps {α : Type*} (ef : EncodedFile α) : Option (List α × ℕ) := do
  let tree ← DecodeTree.ofHuffmanTable ef.degree ef.huffmanTable
  let bits := unpackBytesToBits ef.payload ef.extraBits
  tree.decodeWithSteps bits

/-- Decode a transmitted `EncodedFile α` into its recovered symbol sequence. -/
def decodeFile {α : Type*} (ef : EncodedFile α) : Option (List α) :=
  (decodeFileWithSteps ef).map Prod.fst

private theorem mapM_parseCodeword_symbolBinaryCodewords {n : ℕ} {α : Type*} (hn : 2 ≤ n)
    (T : NaryTree n (Option α)) :
    (T.symbolBinaryCodewords.mapM fun entry ↦
      (parseCodeword n entry.2).map fun p ↦ (entry.1, p)) = some T.symbolPathCodes := by
  unfold NaryTree.symbolBinaryCodewords
  induction T.symbolPathCodes with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, List.mapM_cons, parseCodeword_bitsToPath hn entry.2,
      Option.map_some, ih, bind, Option.bind_some, pure]

private theorem sum_pathCodes_count_cons {n : ℕ} {α : Type*} [DecidableEq α]
    {L : List (α × List (Fin n))} (hnodup : (L.map Prod.fst).Nodup)
    {a : α} {p : List (Fin n)} (hmem : (a, p) ∈ L) (msg : List α) :
    (L.map fun q ↦ q.2.length * (a :: msg).count q.1).sum =
      p.length + (L.map fun q ↦ q.2.length * msg.count q.1).sum := by
  induction L with
  | nil => cases hmem
  | cons q qs ih =>
    rcases List.mem_cons.mp hmem with rfl | hqs <;>
      simp only [List.map_cons, List.sum_cons, List.nodup_cons] at hnodup ⊢
    · have htail : (qs.map fun r ↦ r.2.length * (a :: msg).count r.1) =
          qs.map fun r ↦ r.2.length * msg.count r.1 :=
        List.map_congr_left fun r hr ↦ by
          rw [List.count_cons_of_ne fun (h : a = r.1) ↦
            hnodup.1 (h ▸ List.mem_map.mpr ⟨r, hr, rfl⟩)]
      rw [htail, List.count_cons_self]
      ring
    · rw [List.count_cons_of_ne fun (h : a = q.1) ↦
          hnodup.1 (h.symm ▸ List.mem_map.mpr ⟨_, hqs, rfl⟩), ih hnodup.2 hqs]
      omega

/-- **End-to-End Lossless Round-Trip and WPL Transition-Count Theorem** (Section 1 Equation (1),
Section 2.1, and Section 2.2 of `arXiv:2105.07073`): for any `2 ≤ n`, any non-leaf `n`-ary code
tree `T = .node ch` with distinct symbol leaves and at least one symbol, and any encoded file
`encodeFile T msg = some ef`, reconstructing the placeholder-free decoding tree from
`ef.huffmanTable`, removing `ef.extraBits` padding bits, and decoding recovers `msg` exactly while
performing exactly `WPL(T)` tree node transitions. -/
theorem decodeFileWithSteps_encodeFile {n : ℕ} {α : Type*} [DecidableEq α] (hn : 2 ≤ n)
    {ch : Fin n → NaryTree n (Option α)}
    (hnodup : (NaryTree.node ch).symbolLeaves.Nodup)
    (hne : (NaryTree.node ch).symbolLeaves ≠ [])
    {msg : List α} {ef : EncodedFile α}
    (henc : encodeFile (NaryTree.node ch) msg = some ef) :
    decodeFileWithSteps ef =
      some (msg,
        (NaryTree.node ch).weightedPathLength (NaryTree.optWeight fun a ↦ msg.count a)) := by
  set T : NaryTree n (Option α) := .node ch
  unfold encodeFile at henc
  rcases Option.map_eq_some_iff.mp henc with ⟨bits, hbits, rfl⟩
  have htable_ne : T.symbolPathCodes ≠ [] := by
    intro hnil
    apply hne
    rw [← T.map_fst_symbolPathCodes, hnil]
    rfl
  rcases DecodeTree.ofPathTable_spec htable_ne T.pairwise_incomparable_symbolPathCodes with
    ⟨D, hD_eq, hD_ne, hD_iff⟩
  have hD_huff : DecodeTree.ofHuffmanTable n T.symbolBinaryCodewords = some D := by
    unfold DecodeTree.ofHuffmanTable
    have hmap := mapM_parseCodeword_symbolBinaryCodewords hn T
    simp only [bind, Option.bind_eq_some_iff]
    exact ⟨T.symbolPathCodes, hmap, hD_eq⟩
  cases hD_case : D with
  | empty => exact absurd hD_case hD_ne
  | leaf b =>
    exfalso
    have hmem : (b, []) ∈ T.symbolPathCodes := (hD_iff [] b).mp (hD_case ▸ .leaf b)
    exact NaryTree.nil_notMem_symbolPathCodeSet_node ch ⟨b, hmem⟩
  | node dch =>
    subst hD_case
    have hdecode_go : ∀ m bs, T.encodeBits m = some bs →
        DecodeTree.decodeWithStepsAux hn dch bs =
          some (m, T.weightedPathLength (NaryTree.optWeight fun a ↦ m.count a)) := by
      intro m
      induction m with
      | nil =>
        intro bs hbs
        simp only [NaryTree.encodeBits, Option.some.injEq] at hbs
        subst hbs
        have hw0 : T.weightedPathLength (NaryTree.optWeight fun a ↦ ([] : List α).count a) = 0 := by
          simp [NaryTree.weightedPathLength_optWeight_eq_sum_symbolDepths]
        rw [hw0, DecodeTree.decodeWithStepsAux]
      | cons a m ih =>
        intro bs hbs
        simp only [NaryTree.encodeBits, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at hbs
        rcases hbs with ⟨c, hc, rest, hrest, rfl⟩
        have hmem_bin := NaryTree.mem_symbolBinaryCodewords_of_encodeSym hc
        simp only [NaryTree.symbolBinaryCodewords, List.mem_map, Prod.mk.injEq] at hmem_bin
        rcases hmem_bin with ⟨⟨a', p⟩, hp, rfl, rfl⟩
        have hp_ne : bitsToPath n p ≠ [] := fun hnil ↦
          NaryTree.nil_notMem_symbolBinaryCodewordSet_node hn ch
            ⟨a', List.mem_map.mpr ⟨(a', p), hp, Prod.ext rfl hnil⟩⟩
        have hhas : DecodeTree.HasLeafAt (.node dch) p a' := (hD_iff p a').mpr hp
        have hd1 : (DecodeTree.node dch).decodeOneWithSteps (bitsToPath n p ++ rest) =
            some (a', rest, p.length) :=
          DecodeTree.decodeOneWithSteps_append_of_hasLeafAt hhas rest
        cases hcons : bitsToPath n p ++ rest with
        | nil =>
          exfalso
          exact hp_ne (List.append_eq_nil_iff.mp hcons).1
        | cons b0 bs0 =>
          rw [DecodeTree.decodeWithStepsAux]
          have hd1' : (DecodeTree.node dch).decodeOneWithSteps (b0 :: bs0) =
              some (a', rest, p.length) := hcons ▸ hd1
          split
          · rename_i hnone
            rw [hd1'] at hnone
            cases hnone
          · rename_i a'' rem'' steps'' hsome
            rw [hd1'] at hsome
            injection hsome with hprod
            rcases Prod.mk.inj hprod with ⟨rfl, hprod2⟩
            rcases Prod.mk.inj hprod2 with ⟨rfl, rfl⟩
            simp only [ih rest hrest, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
            have hwpl (l : List α) :
                T.weightedPathLength (NaryTree.optWeight fun x ↦ l.count x) =
                  (T.symbolPathCodes.map fun q ↦ q.2.length * l.count q.1).sum := by
              rw [NaryTree.weightedPathLength_optWeight_eq_sum_symbolDepths,
                ← NaryTree.map_length_symbolPathCodes, List.map_map]
              simp [Function.comp_def]
            rw [hwpl (a' :: m), hwpl m]
            exact (sum_pathCodes_count_cons (by rwa [NaryTree.map_fst_symbolPathCodes]) hp m).symm
    unfold decodeFileWithSteps
    simp only [bind, Option.bind_eq_some_iff]
    refine ⟨.node dch, hD_huff, ?_⟩
    rw [unpackBytesToBits_packBitsToBytes bits, DecodeTree.decodeWithSteps, dite_eq_left hn]
    exact hdecode_go msg bits hbits

/-- **Lossless File Encoding/Decoding Round-Trip** (Sections 2.1–2.2 of `arXiv:2105.07073`):
decoding an encoded file recovers the exact original message `msg`. -/
theorem decodeFile_encodeFile {n : ℕ} {α : Type*} [DecidableEq α] (hn : 2 ≤ n)
    {ch : Fin n → NaryTree n (Option α)}
    (hnodup : (NaryTree.node ch).symbolLeaves.Nodup)
    (hne : (NaryTree.node ch).symbolLeaves ≠ [])
    {msg : List α} {ef : EncodedFile α}
    (henc : encodeFile (NaryTree.node ch) msg = some ef) :
    decodeFile ef = some msg := by
  unfold decodeFile
  rw [decodeFileWithSteps_encodeFile hn hnodup hne henc]
  rfl

end Papers.arxiv_2105_07073

