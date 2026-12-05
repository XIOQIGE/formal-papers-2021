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

public import Papers.arxiv_2105_07073.Comparison

import Mathlib.Tactic.NormNum

/-!
# Worked Example: 16-mal Huffman Encoding and Decoding of `"Mississippi River"`

Formalizes the complete worked example of Section 2.3 (Sections 2.3.1–2.3.2, Tables 1–2,
Figs. 2–5) of `arXiv:2105.07073` and uses it as a concrete non-degenerate joint-hypothesis witness
for the headline encoding, decoding, optimality, and degree-comparison theorems.

## Main definitions

* `mississippiMessage`: `"Mississippi River".toList` (17 characters).
* `mississippiSymbols`: the 9 distinct symbols of Table 1 (`i, s, p, R, M, r, e, v, ' '`).
* `mississippiFreq`: empirical symbol frequencies matching Table 1.
* `mississippiTree16`: the 16-mal Huffman tree of Figs. 2–3 and Table 2 (9 symbol leaves + 7
  placeholder leaves, depth 1).
* `mississippiTree2`: an explicit optimal binary (`2`-ary) code tree for `"Mississippi River"`
  achieving WPL `48` (6 payload bytes), illustrating the strict WPL-vs-compression-ratio tradeoff
  against `16`-mal coding (WPL `17`, 9 payload bytes).

## Main results

* `mississippi_table1_frequencies`: verifies Table 1 counts and total length `17`.
* `mississippi_placeholder_and_bitwidth`: verifies `N_pl = 7` (Equation (2)) and `b = 4`
  (Equation (3)).
* `mississippi_tree16_spec`: verifies `IsNaryHuffmanBuild`, WPL `= 17`, Table 2 child indices
  `0..8`, 4-bit codeword lengths, encoded bit length `68`, `4` zero-fill padding bits, `9`
  compressed payload bytes, payload compression ratio `17 / 9 ∈ (1.88, 1.89)`, and exact lossless
  decoding round-trip back to `"Mississippi River"` in `17` tree node transitions.
* `mississippi_multidegree_tradeoff_witness`: concrete non-degenerate joint witness showing
  strictly fewer transitions (`17 < 48`) for `16`-mal coding alongside strictly fewer payload bytes
  (`6 < 9`) and higher compression ratio (`17 / 6 > 17 / 9`) for `2`-ary Huffman coding.
-/

public section

namespace Papers.arxiv_2105_07073

open Cslib.Algorithms.Lean.Huffman

/-- Section 2.3 sample message `"Mississippi River"` as a list of `Char` (17 characters). -/
@[expose] def mississippiMessage : List Char :=
  "Mississippi River".toList

/-- The 9 distinct symbols appearing in `"Mississippi River"` in Table 1 order. -/
@[expose] def mississippiSymbols : List Char :=
  ['i', 's', 'p', 'R', 'M', 'r', 'e', 'v', ' ']

/-- Empirical symbol frequency in `"Mississippi River"`. -/
@[expose] def mississippiFreq (c : Char) : ℕ :=
  mississippiMessage.count c

/-- Verifies Section 2.3.1 Table 1 symbol frequencies, distinct count `9`, and total `17`. -/
theorem mississippi_table1_frequencies :
    mississippiMessage.length = 17 ∧
    mississippiSymbols.length = 9 ∧
    mississippiSymbols.Nodup ∧
    mississippiFreq 'i' = 5 ∧
    mississippiFreq 's' = 4 ∧
    mississippiFreq 'p' = 2 ∧
    mississippiFreq 'R' = 1 ∧
    mississippiFreq 'M' = 1 ∧
    mississippiFreq 'r' = 1 ∧
    mississippiFreq 'e' = 1 ∧
    mississippiFreq 'v' = 1 ∧
    mississippiFreq ' ' = 1 ∧
    (mississippiSymbols.map mississippiFreq).sum = 17 ∧
    ∀ c ∈ mississippiMessage, c ∈ mississippiSymbols := by
  have hall : mississippiMessage.all (fun c ↦ decide (c ∈ mississippiSymbols)) = true := by
    decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, fun c hc ↦ ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

/-- Verifies Section 2.3.1 Equations (2) and (3): `N_pl = 7` placeholders (`16` total leaves) and
`b = 4` bits per edge. -/
theorem mississippi_placeholder_and_bitwidth :
    NaryTree.placeholderCount 16 mississippiSymbols.length = 7 ∧
    mississippiSymbols.length + NaryTree.placeholderCount 16 mississippiSymbols.length = 16 ∧
    edgeBitWidth 16 = 4 := by
  decide

/-- The 16 children of the root in Fig. 2–3 and Table 2: the 9 symbols at indices `0..8` followed
by `7` zero-weight placeholder leaves (`none`) at indices `9..15`. -/
@[expose] def mississippiChildren16 : Fin 16 → NaryTree 16 (Option Char) := fun i ↦
  match i.val with
  | 0 => .leaf (some 'i')
  | 1 => .leaf (some 's')
  | 2 => .leaf (some 'p')
  | 3 => .leaf (some 'R')
  | 4 => .leaf (some 'M')
  | 5 => .leaf (some 'r')
  | 6 => .leaf (some 'e')
  | 7 => .leaf (some 'v')
  | 8 => .leaf (some ' ')
  | _ => .leaf none

/-- The fully linked 16-mal Huffman tree of Section 2.3.1 (Figs. 2–3). -/
@[expose] def mississippiTree16 : NaryTree 16 (Option Char) :=
  .node mississippiChildren16

/-- Structural verification of `mississippiTree16`: symbol leaves, 7 placeholders, 1 internal
node, exact Table 2 path indices `0..8`, and `WPL = 17`. -/
theorem mississippi_tree16_structure :
    mississippiTree16.symbolLeaves = mississippiSymbols ∧
    mississippiTree16.placeholderLeafCount = 7 ∧
    mississippiTree16.internalNodeCount = 1 ∧
    mississippiTree16.symbolPathCodes =
      [('i', [0]), ('s', [1]), ('p', [2]), ('R', [3]), ('M', [4]),
        ('r', [5]), ('e', [6]), ('v', [7]), (' ', [8])] ∧
    mississippiTree16.weightedPathLength (NaryTree.optWeight mississippiFreq) = 17 := by
  decide

/-- `mississippiTree16` is a valid 16-ary Huffman merge tree (`IsNaryHuffmanBuild`) and attains
the exact minimum 16-ary weighted path length `17`. -/
theorem mississippi_tree16_isHuffmanBuild :
    IsNaryHuffmanBuild (NaryTree.optWeight mississippiFreq)
      ((mississippiSymbols.map some ++ List.replicate 7 none).map .leaf)
      mississippiTree16 := by
  have hlist :
      ((mississippiSymbols.map some ++ List.replicate 7 none).map (NaryTree.leaf (n := 16))) =
        List.ofFn mississippiChildren16 := rfl
  refine IsNaryHuffmanBuild.step ?_ (IsNaryHuffmanBuild.single mississippiTree16)
  refine ⟨?_, fun _ _ h ↦ nomatch h⟩
  rw [List.append_nil, hlist]

/-- Every entry `(sym, code)` in `mississippiTree16`'s Table 2 binary codebook has length `4` and
binary value matching Table 2 (`i ↦ 0, s ↦ 1, p ↦ 2, R ↦ 3, M ↦ 4, r ↦ 5, e ↦ 6, v ↦ 7, ' ' ↦ 8`).
-/
theorem mississippi_table2_codewords :
    (mississippiTree16.symbolBinaryCodewords.map fun p ↦ (p.1, p.2.length, natOfBits p.2)) =
      [('i', 4, 0), ('s', 4, 1), ('p', 4, 2), ('R', 4, 3), ('M', 4, 4),
        ('r', 4, 5), ('e', 4, 6), ('v', 4, 7), (' ', 4, 8)] := by
  have hpc := mississippi_tree16_structure.2.2.2.1
  have hb : edgeBitWidth 16 = 4 := by decide
  rw [NaryTree.symbolBinaryCodewords_eq_map, hpc]
  simp [hb]

/-- **Complete Section 2.3 Verification (`"Mississippi River"`, 16-mal Huffman)**: verifies
encoding into `68` bits, `4` extra zero-fill padding bits, `9` compressed payload bytes (Fig. 4),
payload compression ratio `17 / 9 ∈ (1.88, 1.89)`, exact Fig. 1 file header fields, and Section
2.3.2 lossless decoding round-trip back to `"Mississippi River"` in `17` tree node transitions
(Fig. 5). -/
theorem mississippi_tree16_encode_decode_spec :
    ∃ (bits : List Bool) (ef : EncodedFile Char),
      mississippiTree16.encodeBits mississippiMessage = some bits ∧
      encodeFile mississippiTree16 mississippiMessage = some ef ∧
      bits.length = 68 ∧
      ef.degree = 16 ∧
      ef.extraBits = 4 ∧
      ef.initialSize = 17 ∧
      ef.compressedSize = 9 ∧
      ef.numTableEntries = 9 ∧
      payloadCompressionRatio ef.initialSize ef.compressedSize = (17 : ℝ) / 9 ∧
      (1.88 : ℝ) < payloadCompressionRatio ef.initialSize ef.compressedSize ∧
      payloadCompressionRatio ef.initialSize ef.compressedSize < (1.89 : ℝ) ∧
      decodeFileWithSteps ef = some (mississippiMessage, 17) := by
  have hsub : ∀ c ∈ mississippiMessage, c ∈ mississippiTree16.symbolLeaves := by
    rw [mississippi_tree16_structure.1]
    exact mississippi_table1_frequencies.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases NaryTree.exists_encodeBits_of_subset_symbolLeaves hsub with ⟨bits, hbits⟩
  have hnodup : mississippiTree16.symbolLeaves.Nodup := by
    rw [mississippi_tree16_structure.1]
    exact mississippi_table1_frequencies.2.2.1
  have hne : mississippiTree16.symbolLeaves ≠ [] := by
    rw [mississippi_tree16_structure.1]
    decide
  have hbits_len : bits.length = 68 := by
    have hl := NaryTree.length_encodeBits_eq_edgeBitWidth_mul_wpl hnodup hbits
    have hwpl := mississippi_tree16_structure.2.2.2.2
    have hb : edgeBitWidth 16 = 4 := by decide
    change bits.length = edgeBitWidth 16 *
      mississippiTree16.weightedPathLength (NaryTree.optWeight mississippiFreq) at hl
    rw [hl, hb, hwpl]
  let ef : EncodedFile Char :=
    { degree := 16
      extraBits := extraPaddingBits bits.length
      initialSize := mississippiMessage.length
      compressedSize := compressedPayloadBytes bits.length
      numTableEntries := mississippiTree16.symbolPathCodes.length
      payload := (packBitsToBytes bits).1
      huffmanTable := mississippiTree16.symbolBinaryCodewords }
  have hef : encodeFile mississippiTree16 mississippiMessage = some ef :=
    encodeFile_of_encodeBits hbits
  have hextra : ef.extraBits = 4 := by
    change extraPaddingBits bits.length = 4
    rw [hbits_len]
    decide
  have hcomp : ef.compressedSize = 9 := by
    change compressedPayloadBytes bits.length = 9
    rw [hbits_len]
    decide
  have hinit : ef.initialSize = 17 := mississippi_table1_frequencies.1
  have htab : ef.numTableEntries = 9 := by
    change mississippiTree16.symbolPathCodes.length = 9
    rw [mississippi_tree16_structure.2.2.2.1]
    rfl
  have hratio : payloadCompressionRatio ef.initialSize ef.compressedSize = (17 : ℝ) / 9 := by
    rw [hinit, hcomp, payloadCompressionRatio_eq_div]
    norm_num
  have hdec : decodeFileWithSteps ef = some (mississippiMessage, 17) := by
    have hrt := decodeFileWithSteps_encodeFile (by decide : 2 ≤ 16) hnodup hne hef
    change decodeFileWithSteps ef = some (mississippiMessage,
      mississippiTree16.weightedPathLength (NaryTree.optWeight mississippiFreq)) at hrt
    rwa [mississippi_tree16_structure.2.2.2.2] at hrt
  refine ⟨bits, ef, hbits, hef, hbits_len, rfl, hextra, hinit, hcomp, htab, hratio, ?_, ?_, hdec⟩
  · rw [hratio]; norm_num
  · rw [hratio]; norm_num

/-- Explicit full binary code tree for `"Mississippi River"` with depths `2` for `'i', 's'`, `3`
for `'p'`, and `4` for `'R', 'M', 'r', 'e', 'v', ' '`, achieving WPL `48` (`6` payload bytes). -/
@[expose] def mississippiTree2 : CodeTree Char :=
  .branch
    (.branch (.leaf 'i') (.leaf 's'))
    (.branch
      (.branch (.leaf 'p') (.branch (.leaf 'R') (.leaf 'M')))
      (.branch (.branch (.leaf 'r') (.leaf 'e')) (.branch (.leaf 'v') (.leaf ' '))))

/-- **Concrete Non-Degenerate Multi-Degree Comparison Witness**: on `"Mississippi River"` (`17`
bytes, `9` distinct symbols), simultaneously witnesses optimal Huffman trees for degrees
`2, 4, 8, 16`, showing that `16`-mal encoding strictly reduces decoding transitions
(`WPL₁₆ = 17 < 48 = WPL₂`) while `2`-ary Huffman coding strictly reduces encoded bit length
(`≤ 48 < 68`), strictly reduces compressed payload bytes (`≤ 6 < 9`), and achieves a strictly
higher payload compression ratio (`17 / 9 < 17 / 6 ≤ ratio₂`). -/
theorem mississippi_multidegree_tradeoff_witness :
    ∃ (T₂ : CodeTree Char) (T₄ : NaryTree 4 (Option Char))
      (T₈ : NaryTree 8 (Option Char)) (T₁₆ : NaryTree 16 (Option Char))
      (bits₂ bits₁₆ : List Bool),
      huffman mississippiFreq mississippiSymbols = some T₂ ∧
      naryHuffman 4 mississippiFreq mississippiSymbols = some T₄ ∧
      naryHuffman 8 mississippiFreq mississippiSymbols = some T₈ ∧
      naryHuffman 16 mississippiFreq mississippiSymbols = some T₁₆ ∧
      T₂.encode mississippiMessage = some bits₂ ∧
      T₁₆.encodeBits mississippiMessage = some bits₁₆ ∧
      T₁₆.weightedPathLength (NaryTree.optWeight mississippiFreq) = 17 ∧
      T₁₆.weightedPathLength (NaryTree.optWeight mississippiFreq) ≤
        T₈.weightedPathLength (NaryTree.optWeight mississippiFreq) ∧
      T₈.weightedPathLength (NaryTree.optWeight mississippiFreq) ≤
        T₄.weightedPathLength (NaryTree.optWeight mississippiFreq) ∧
      T₄.weightedPathLength (NaryTree.optWeight mississippiFreq) ≤
        T₂.weightedPathLength mississippiFreq ∧
      T₂.weightedPathLength mississippiFreq ≤ 48 ∧
      bits₂.length ≤ 48 ∧
      bits₁₆.length = 68 ∧
      compressedPayloadBytes bits₂.length ≤ 6 ∧
      compressedPayloadBytes bits₁₆.length = 9 ∧
      payloadCompressionRatio mississippiMessage.length
          (compressedPayloadBytes bits₁₆.length) <
        payloadCompressionRatio mississippiMessage.length
          (compressedPayloadBytes bits₂.length) := by
  have hne : mississippiSymbols ≠ [] := by decide
  have hnodup : mississippiSymbols.Nodup := mississippi_table1_frequencies.2.2.1
  have hw : ∀ a ∈ mississippiSymbols, 0 ≤ mississippiFreq a := fun _ _ ↦ Nat.zero_le _
  rcases huffman_spec hne hw with ⟨T₂, h₂, _, hperm₂⟩
  rcases naryHuffman_spec (by decide : 2 ≤ 4) mississippiFreq hne with ⟨T₄, h₄, _, _, _, _⟩
  rcases naryHuffman_spec (by decide : 2 ≤ 8) mississippiFreq hne with ⟨T₈, h₈, _, _, _, _⟩
  rcases naryHuffman_spec (by decide : 2 ≤ 16) mississippiFreq hne with ⟨T₁₆, h₁₆, _, _, hperm₁₆, _⟩
  rcases naryHuffman_spec (by decide : 2 ≤ 2) mississippiFreq hne with ⟨T₂', h₂', _, _, _, _⟩
  have hsub : ∀ c ∈ mississippiMessage, c ∈ mississippiSymbols :=
    mississippi_table1_frequencies.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases CodeTree.exists_encode_of_subset_leaves
      (fun c hc ↦ hperm₂.symm.subset (hsub c hc)) with ⟨bits₂, hbits₂⟩
  rcases NaryTree.exists_encodeBits_of_subset_symbolLeaves
      (fun c hc ↦ hperm₁₆.symm.subset (hsub c hc)) with ⟨bits₁₆, hbits₁₆⟩
  have hwpl16 : T₁₆.weightedPathLength (NaryTree.optWeight mississippiFreq) = 17 := by
    have hle : T₁₆.weightedPathLength (NaryTree.optWeight mississippiFreq) ≤ 17 := by
      have hopt := naryHuffman_optimal_full (by decide : 2 ≤ 16) hne hw h₁₆ mississippiTree16
        (by rw [mississippi_tree16_structure.1])
      simpa [mississippi_tree16_structure.2.2.2.2] using hopt
    have hge : 17 ≤ T₁₆.weightedPathLength (NaryTree.optWeight mississippiFreq) := by
      rcases naryHuffman_isNode_of_two_le (by decide : 2 ≤ 16) (by decide) h₁₆ with ⟨ch, rfl⟩
      rw [NaryTree.weightedPathLength_node]
      have hwt : ∑ i : Fin 16, (ch i).weight (NaryTree.optWeight mississippiFreq) = 17 := by
        have h1 : (NaryTree.node ch).weight (NaryTree.optWeight mississippiFreq) =
            (mississippiSymbols.map mississippiFreq).sum := by
          rw [NaryTree.weight_eq_sum_leaves]
          have hopt : ∀ l : List (Option Char),
              (l.map (NaryTree.optWeight mississippiFreq)).sum =
                ((l.filterMap id).map mississippiFreq).sum := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ih => cases x <;> simp [ih]
          rw [hopt]
          exact (hperm₁₆.map mississippiFreq).sum_eq
        rw [NaryTree.weight_node] at h1
        exact h1.trans mississippi_table1_frequencies.2.2.2.2.2.2.2.2.2.2.2.2.1
      omega
    omega
  have h16_le_8 := naryHuffman_wpl_antitone_degree (by decide : 2 ≤ 8) (by decide : 8 ≤ 16)
    hne hnodup hw h₈ h₁₆
  have h8_le_4 := naryHuffman_wpl_antitone_degree (by decide : 2 ≤ 4) (by decide : 4 ≤ 8)
    hne hnodup hw h₄ h₈
  have h4_le_2' := naryHuffman_wpl_antitone_degree (by decide : 2 ≤ 2) (by decide : 2 ≤ 4)
    hne hnodup hw h₂' h₄
  have h2'_eq := naryHuffman_two_wpl_eq_cslib hne hw h₂ h₂'
  have h4_le_2 : T₄.weightedPathLength (NaryTree.optWeight mississippiFreq) ≤
      T₂.weightedPathLength mississippiFreq := h2'_eq ▸ h4_le_2'
  have hwpl2_le_48 : T₂.weightedPathLength mississippiFreq ≤ 48 := by
    have htree2_perm : mississippiTree2.leaves.Perm mississippiSymbols := by
      have : mississippiTree2.leaves = mississippiSymbols := by decide
      rw [this]
    have htree2_wpl : mississippiTree2.weightedPathLength mississippiFreq = 48 := by decide
    exact htree2_wpl ▸ huffman_optimal hw h₂ mississippiTree2 htree2_perm
  have hbits2_len : bits₂.length ≤ 48 := by
    have hnodup₂ : T₂.leaves.Nodup := hperm₂.nodup_iff.mpr hnodup
    have hl := T₂.length_encode_eq_weightedPathLength_count hnodup₂ hbits₂
    exact hl ▸ hwpl2_le_48
  have hbits16_len : bits₁₆.length = 68 := by
    have hnodup₁₆ : T₁₆.symbolLeaves.Nodup := hperm₁₆.nodup_iff.mpr hnodup
    have hl := NaryTree.length_encodeBits_eq_edgeBitWidth_mul_wpl hnodup₁₆ hbits₁₆
    have hb : edgeBitWidth 16 = 4 := by decide
    change bits₁₆.length = edgeBitWidth 16 *
      T₁₆.weightedPathLength (NaryTree.optWeight mississippiFreq) at hl
    rw [hl, hb, hwpl16]
  have hbytes2_le_6 : compressedPayloadBytes bits₂.length ≤ 6 := by
    have := compressedPayloadBytes_mono hbits2_len
    have h48 : compressedPayloadBytes 48 = 6 := by decide
    omega
  have hbytes16_eq_9 : compressedPayloadBytes bits₁₆.length = 9 := by
    rw [hbits16_len]
    decide
  have hbytes2_pos : 1 ≤ compressedPayloadBytes bits₂.length := by
    have hbits2_pos : 1 ≤ bits₂.length := by
      cases hT₂c : T₂ with
      | leaf a =>
        have hlen := hperm₂.length_eq
        rw [hT₂c, CodeTree.leaves_leaf, List.length_singleton] at hlen
        have : mississippiSymbols.length = 9 := by decide
        omega
      | branch l r =>
        rw [hT₂c] at hbits₂
        change (CodeTree.branch l r).encode ('M' :: "ississippi River".toList) = some bits₂
          at hbits₂
        simp only [CodeTree.encode, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at hbits₂
        rcases hbits₂ with ⟨c, hc, _, _, rfl⟩
        have hc_ne : c ≠ [] := by
          intro hnil
          have hmem := CodeTree.mem_codewords_of_encodeSym hc
          rw [hnil, CodeTree.codewords] at hmem
          simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> cases h2
        have := List.length_pos_of_ne_nil hc_ne
        rw [List.length_append]
        omega
    rw [compressedPayloadBytes_eq_ceil_div]
    omega
  have hratio_lt :
      payloadCompressionRatio mississippiMessage.length
          (compressedPayloadBytes bits₁₆.length) <
        payloadCompressionRatio mississippiMessage.length
          (compressedPayloadBytes bits₂.length) := by
    rw [hbytes16_eq_9, mississippi_table1_frequencies.1]
    exact payloadCompressionRatio_lt_of_lt (by decide) hbytes2_pos (by omega)
  exact ⟨T₂, T₄, T₈, T₁₆, bits₂, bits₁₆, h₂, h₄, h₈, h₁₆, hbits₂, hbits₁₆,
    hwpl16, h16_le_8, h8_le_4, h4_le_2, hwpl2_le_48, hbits2_len, hbits16_len,
    hbytes2_le_6, hbytes16_eq_9, hratio_lt⟩

end Papers.arxiv_2105_07073
