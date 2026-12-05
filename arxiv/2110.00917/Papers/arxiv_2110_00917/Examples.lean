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

public import Papers.arxiv_2110_00917.Compression
public import Papers.arxiv_2110_00917.Symmetrization

/-!
# Binary Code Optimization: Worked Examples, Non-Vacuity Witnesses, and Complexity Note

This module verifies concrete non-degenerate intended-domain witnesses for the main results of
`arXiv:2110.00917`, checks the optimal Huffman weighted path lengths of the worked tables in
Sections 2–3 (`paper.md:25-38, 77-107, 143-154`), and formalizes the combinatorial observation
for Equation (1) (`paper.md:53-58`).

## Main results

* `witness_strict_compression_and_reversibility`: concrete 10-bit input yielding 3 distinct `0* 1`
  codewords, strictly compressed to exactly 8 bits with full prefix-free/uniquely-decodable
  reversibility.
* `witness_bidirectional_symmetrization`: concrete 5-bit input verifying palindromic codewords,
  length conservation on appended data, and both forward and backward decoding.
* `huffman_section2_example_wpl`, `table2_huffman_wpl`, `table3_huffman_wpl`,
  `table5_huffman_wpl`: exact optimal Huffman weighted path lengths (`22`, `66`, `62`, `84`) for
  the worked tables of Sections 2–3.
* `equation1_single_codeword_unbounded_length`: on `0^m`, `parseZeroStarOne (appendOne (0^m))`
  has codeword count `n = 1` and maximum codeword length `h = m + 1`.
-/

public section

namespace Papers.arxiv_2110_00917

open Cslib.Algorithms.Lean.Huffman
open InformationTheory

/-! ### Helper for exact Huffman weighted path length from an explicit `IsHuffmanBuild` -/

private theorem huffman_wpl_eq_of_isHuffmanBuild {α : Type}
    {w : α → ℕ} {syms : List α} {T H : CodeTree α}
    (hbuild : IsHuffmanBuild w (syms.map .leaf) T)
    (hH : huffman w syms = some H) :
    H.weightedPathLength w = T.weightedPathLength w := by
  have hle₁ : H.weightedPathLength w ≤ T.weightedPathLength w :=
    huffman_optimal (fun _ _ => Nat.zero_le _) hH T hbuild.leaves_perm
  have hne : syms ≠ [] := fun hnil => T.leaves_ne_nil (List.Perm.eq_nil (hnil ▸ hbuild.leaves_perm))
  obtain ⟨H', hH', -, hperm'⟩ := huffman_spec hne (fun _ _ => Nat.zero_le _)
  have hEq : H' = H := Option.some.inj (hH'.symm.trans hH)
  have hle₂ : T.weightedPathLength w ≤ H.weightedPathLength w :=
    hbuild.weightedPathLength_le H (hEq ▸ hperm')
  omega

/-! ### Concrete non-degenerate intended-domain witnesses -/

/-- Concrete 10-bit witness `d = 0101001001` whose 1-appended parse has 3 distinct codewords
(`01` ×2, `001` ×2, `1` ×1). -/
@[expose] def sampleBinaryData : List Bool :=
  [false, true, false, true, false, false, true, false, false, true]

/-- **Non-degenerate witness for Theorem 1, Theorem 2, and lossless reversibility**:
`sampleBinaryData` (length 10) parses into 3 distinct `0* 1` codewords, strictly compresses to
exactly 8 bits under `proposedEncodeOne`, yields a prefix-free and uniquely decodable Huffman
codebook, decodes back to `some sampleBinaryData`, and satisfies iterated monotonicity. -/
theorem witness_strict_compression_and_reversibility :
    2 ≤ (parseZeroStarOne (appendOne sampleBinaryData)).dedup.length ∧
    IsPrefixFree (proposedTreeOne sampleBinaryData).codewordSet ∧
    IsUniquelyDecodable (proposedTreeOne sampleBinaryData).codewordSet ∧
    proposedDecode (proposedTreeOne sampleBinaryData) (proposedEncodeOne sampleBinaryData) =
      some sampleBinaryData ∧
    (proposedEncodeOne sampleBinaryData).length = 8 ∧
    (proposedEncodeOne sampleBinaryData).length < sampleBinaryData.length ∧
    (proposedEncodeOne^[2] sampleBinaryData).length ≤
      (proposedEncodeOne sampleBinaryData).length := by
  have hparse : parseZeroStarOne (appendOne sampleBinaryData) =
      [[false, true], [false, true], [false, false, true], [false, false, true], [true]] := by
    decide
  have hdedup : (parseZeroStarOne (appendOne sampleBinaryData)).dedup =
      [[false, true], [false, false, true], [true]] := by
    decide
  have h2 : 2 ≤ (parseZeroStarOne (appendOne sampleBinaryData)).dedup.length := by
    rw [hdedup]; decide
  obtain ⟨hpf, hud, hdec, _⟩ := proposedEncode_reversible true sampleBinaryData h2
  -- Verify exact optimal weighted path length `8` via an explicit `IsHuffmanBuild` tree.
  let w : List Bool → ℕ := fun u => (parseZeroStarOne (appendOne sampleBinaryData)).count u
  let t01 : CodeTree (List Bool) := .leaf [false, true]
  let t001 : CodeTree (List Bool) := .leaf [false, false, true]
  let t1 : CodeTree (List Bool) := .leaf [true]
  let T : CodeTree (List Bool) := .branch t01 (.branch t1 t001)
  have hstep1 : IsMinPair w [t01, t001, t1] t1 t001 [t01] := by
    refine ⟨?_, ?_⟩
    · have hp : [t01, t001, t1].Perm [t01, t1, t001] :=
        List.Perm.cons t01 (List.Perm.swap t1 t001 [])
      exact hp.trans ((List.Perm.swap t1 t01 [t001]).trans
        (List.Perm.cons t1 (List.Perm.swap t001 t01 [])))
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      constructor <;> decide
  have hstep2 : IsMinPair w [.branch t1 t001, t01] t01 (.branch t1 t001) [] := by
    refine ⟨List.Perm.swap _ _ [], fun t ht => by cases ht⟩
  have hbuild : IsHuffmanBuild w
      ((parseZeroStarOne (appendOne sampleBinaryData)).dedup.map .leaf) T := by
    rw [hdedup]
    exact IsHuffmanBuild.step hstep1 (IsHuffmanBuild.step hstep2 (IsHuffmanBuild.single T))
  have hlen8 : (proposedEncodeOne sampleBinaryData).length = 8 := by
    have heq1 := length_proposedEncode_eq_weightedPathLength true sampleBinaryData
    have heq2 := huffman_wpl_eq_of_isHuffmanBuild hbuild
      (huffman_proposedTree true sampleBinaryData)
    have heq3 : T.weightedPathLength w = 8 := by decide
    exact heq1.trans (heq2.trans heq3)
  refine ⟨h2, hpf, hud, hdec, hlen8, ?_, ?_⟩
  · rw [hlen8]; decide
  · simpa only [Function.iterate_one] using theorem2_iterated_compression_succ sampleBinaryData 1

/-- **Non-degenerate witness for Section 6 symmetrization**: on `d = [false, true, true, false,
false]` (length 5), Case 2 direct symmetrization produces a 6-bit palindromic stream whose
codewords are palindromes and which decodes back to `some d` both forward and backward. -/
theorem witness_bidirectional_symmetrization :
    let d : List Bool := [false, true, true, false, false]
    (symmetrizeDirect false d).length = 6 ∧
    (decodeSymmetric (symmetrizeDirect false d)).map
      (fun L => (L.map (symmetricToShannonWord false)).flatten.dropLast) = some d ∧
    (decodeSymmetric (symmetrizeDirect false d).reverse).map
      (fun L => (L.reverse.map (symmetricToShannonWord false)).flatten.dropLast) = some d ∧
    (∀ w ∈ (parseOneStarZero (appendZero d)).map shannonToSymmetricWord, w.Palindrome) := by
  dsimp only
  refine ⟨by rw [length_symmetrizeDirect]; decide,
    decode_symmetrizeDirect_forward false _,
    decode_symmetrizeDirect_backward false _, ?_⟩
  intro w hw
  rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
  obtain ⟨k, rfl⟩ := (mem_shannonLang_iff false u).mp
    (mem_shannonLang_of_mem_parseShannon false _ hu)
  rw [shannonToSymmetricWord_shannonWord]
  exact palindrome_symmetricWord k

/-! ### Verification of worked Huffman tables from Sections 2 and 3 -/

/-- **Section 2 Huffman example** (`paper.md:25-38`, Figure 1): for 5 symbols with weights
`[4, 2, 2, 1, 1]` (representing `0.4, 0.2, 0.2, 0.1, 0.1`), every Huffman tree returned by
`Cslib.Algorithms.Lean.Huffman.huffman` has exact weighted path length `22` (average `2.2` bits),
matching the tree with codewords `"0", "10", "110", "1110", "1111"`. -/
theorem huffman_section2_example_wpl :
    let w : Fin 5 → ℕ := ![4, 2, 2, 1, 1]
    let syms : List (Fin 5) := [0, 1, 2, 3, 4]
    ∀ T : CodeTree (Fin 5), huffman w syms = some T → T.weightedPathLength w = 22 := by
  intro w syms T hT
  let l0 : CodeTree (Fin 5) := .leaf 0
  let l1 : CodeTree (Fin 5) := .leaf 1
  let l2 : CodeTree (Fin 5) := .leaf 2
  let l3 : CodeTree (Fin 5) := .leaf 3
  let l4 : CodeTree (Fin 5) := .leaf 4
  let b34 : CodeTree (Fin 5) := .branch l3 l4
  let b234 : CodeTree (Fin 5) := .branch l2 b34
  let b1234 : CodeTree (Fin 5) := .branch l1 b234
  let T₀ : CodeTree (Fin 5) := .branch l0 b1234
  have hs1 : IsMinPair w [l0, l1, l2, l3, l4] l3 l4 [l0, l1, l2] := by
    refine ⟨?_, fun t ht => by rcases List.mem_cons.mp ht with rfl | ht <;>
      [exact ⟨by decide, by decide⟩;
       (rcases List.mem_cons.mp ht with rfl | ht <;>
        [exact ⟨by decide, by decide⟩;
         (simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩)])]⟩
    have h1 : [l0, l1, l2, l3, l4].Perm ([l3, l4] ++ [l0, l1, l2]) :=
      List.perm_append_comm (l₁ := [l0, l1, l2]) (l₂ := [l3, l4])
    exact h1
  have hs2 : IsMinPair w [b34, l0, l1, l2] l2 b34 [l0, l1] := by
    refine ⟨?_, fun t ht => by rcases List.mem_cons.mp ht with rfl | ht <;>
      [exact ⟨by decide, by decide⟩;
       (simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩)]⟩
    exact List.perm_append_singleton l2 [b34, l0, l1]
  have hs3 : IsMinPair w [b234, l0, l1] l1 b234 [l0] := by
    refine ⟨List.perm_append_singleton l1 [b234, l0], fun t ht => ?_⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs4 : IsMinPair w [b1234, l0] l0 b1234 [] :=
    ⟨List.Perm.swap _ _ [], fun _ h => by cases h⟩
  have hbuild : IsHuffmanBuild w (syms.map .leaf) T₀ :=
    IsHuffmanBuild.step hs1 (IsHuffmanBuild.step hs2
      (IsHuffmanBuild.step hs3 (IsHuffmanBuild.step hs4 (IsHuffmanBuild.single T₀))))
  rw [huffman_wpl_eq_of_isHuffmanBuild hbuild hT]
  decide

/-- **Section 3 Example 1, Table 2** (`paper.md:77-92`): for the 6 Case 1 codeword frequencies
`[21, 5, 3, 3, 2, 1]`, the optimal Huffman weighted path length is exactly `66` bits. -/
theorem table2_huffman_wpl :
    let w : Fin 6 → ℕ := ![21, 5, 3, 3, 2, 1]
    let syms : List (Fin 6) := [0, 1, 2, 3, 4, 5]
    ∀ T : CodeTree (Fin 6), huffman w syms = some T → T.weightedPathLength w = 66 := by
  intro w syms T hT
  let l0 : CodeTree (Fin 6) := .leaf 0
  let l1 : CodeTree (Fin 6) := .leaf 1
  let l2 : CodeTree (Fin 6) := .leaf 2
  let l3 : CodeTree (Fin 6) := .leaf 3
  let l4 : CodeTree (Fin 6) := .leaf 4
  let l5 : CodeTree (Fin 6) := .leaf 5
  let b45 : CodeTree (Fin 6) := .branch l4 l5
  let b23 : CodeTree (Fin 6) := .branch l2 l3
  let b145 : CodeTree (Fin 6) := .branch l1 b45
  let b12345 : CodeTree (Fin 6) := .branch b23 b145
  let T₀ : CodeTree (Fin 6) := .branch l0 b12345
  have hs1 : IsMinPair w [l0, l1, l2, l3, l4, l5] l4 l5 [l0, l1, l2, l3] := by
    refine ⟨List.perm_append_comm (l₁ := [l0, l1, l2, l3]) (l₂ := [l4, l5]), fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs2 : IsMinPair w [b45, l0, l1, l2, l3] l2 l3 [b45, l0, l1] := by
    refine ⟨List.perm_append_comm (l₁ := [b45, l0, l1]) (l₂ := [l2, l3]), fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs3 : IsMinPair w [b23, b45, l0, l1] l1 b45 [b23, l0] := by
    refine ⟨?_, fun t ht => ?_⟩
    · have h1 : [b23, b45, l0, l1].Perm (l1 :: [b23, b45, l0]) :=
        List.perm_append_singleton l1 [b23, b45, l0]
      exact h1.trans (List.Perm.cons l1 (List.Perm.swap b45 b23 [l0]))
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨by decide, by decide⟩
      simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs4 : IsMinPair w [b145, b23, l0] b23 b145 [l0] := by
    refine ⟨List.Perm.swap _ _ _, fun t ht => ?_⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs5 : IsMinPair w [b12345, l0] l0 b12345 [] :=
    ⟨List.Perm.swap _ _ [], fun _ h => by cases h⟩
  have hbuild : IsHuffmanBuild w (syms.map .leaf) T₀ :=
    IsHuffmanBuild.step hs1 (IsHuffmanBuild.step hs2 (IsHuffmanBuild.step hs3
      (IsHuffmanBuild.step hs4 (IsHuffmanBuild.step hs5 (IsHuffmanBuild.single T₀)))))
  rw [huffman_wpl_eq_of_isHuffmanBuild hbuild hT]
  decide

/-- **Section 3 Example 1, Table 3** (`paper.md:94-107`): for the second-round frequencies
`[12, 7, 3, 2, 2, 2]`, the optimal Huffman weighted path length is exactly `62` bits. -/
theorem table3_huffman_wpl :
    let w : Fin 6 → ℕ := ![12, 7, 3, 2, 2, 2]
    let syms : List (Fin 6) := [0, 1, 2, 3, 4, 5]
    ∀ T : CodeTree (Fin 6), huffman w syms = some T → T.weightedPathLength w = 62 := by
  intro w syms T hT
  let l0 : CodeTree (Fin 6) := .leaf 0
  let l1 : CodeTree (Fin 6) := .leaf 1
  let l2 : CodeTree (Fin 6) := .leaf 2
  let l3 : CodeTree (Fin 6) := .leaf 3
  let l4 : CodeTree (Fin 6) := .leaf 4
  let l5 : CodeTree (Fin 6) := .leaf 5
  let b45 : CodeTree (Fin 6) := .branch l4 l5
  let b23 : CodeTree (Fin 6) := .branch l2 l3
  let b2345 : CodeTree (Fin 6) := .branch b45 b23
  let b12345 : CodeTree (Fin 6) := .branch l1 b2345
  let T₀ : CodeTree (Fin 6) := .branch l0 b12345
  have hs1 : IsMinPair w [l0, l1, l2, l3, l4, l5] l4 l5 [l0, l1, l2, l3] := by
    refine ⟨List.perm_append_comm (l₁ := [l0, l1, l2, l3]) (l₂ := [l4, l5]), fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs2 : IsMinPair w [b45, l0, l1, l2, l3] l2 l3 [b45, l0, l1] := by
    refine ⟨List.perm_append_comm (l₁ := [b45, l0, l1]) (l₂ := [l2, l3]), fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs3 : IsMinPair w [b23, b45, l0, l1] b45 b23 [l0, l1] := by
    refine ⟨List.Perm.swap _ _ _, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs4 : IsMinPair w [b2345, l0, l1] l1 b2345 [l0] := by
    refine ⟨List.perm_append_singleton l1 [b2345, l0], fun t ht => ?_⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs5 : IsMinPair w [b12345, l0] l0 b12345 [] :=
    ⟨List.Perm.swap _ _ [], fun _ h => by cases h⟩
  have hbuild : IsHuffmanBuild w (syms.map .leaf) T₀ :=
    IsHuffmanBuild.step hs1 (IsHuffmanBuild.step hs2 (IsHuffmanBuild.step hs3
      (IsHuffmanBuild.step hs4 (IsHuffmanBuild.step hs5 (IsHuffmanBuild.single T₀)))))
  rw [huffman_wpl_eq_of_isHuffmanBuild hbuild hT]
  decide

/-- **Section 3 Example 1, Table 5** (`paper.md:143-154`): for the Case 2 frequencies
`[26, 23, 3, 1]`, the optimal Huffman weighted path length is exactly `84` bits. -/
theorem table5_huffman_wpl :
    let w : Fin 4 → ℕ := ![26, 23, 3, 1]
    let syms : List (Fin 4) := [0, 1, 2, 3]
    ∀ T : CodeTree (Fin 4), huffman w syms = some T → T.weightedPathLength w = 84 := by
  intro w syms T hT
  let l0 : CodeTree (Fin 4) := .leaf 0
  let l1 : CodeTree (Fin 4) := .leaf 1
  let l2 : CodeTree (Fin 4) := .leaf 2
  let l3 : CodeTree (Fin 4) := .leaf 3
  let b23 : CodeTree (Fin 4) := .branch l2 l3
  let b123 : CodeTree (Fin 4) := .branch l1 b23
  let T₀ : CodeTree (Fin 4) := .branch l0 b123
  have hs1 : IsMinPair w [l0, l1, l2, l3] l2 l3 [l0, l1] := by
    refine ⟨List.perm_append_comm (l₁ := [l0, l1]) (l₂ := [l2, l3]), fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by decide, by decide⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs2 : IsMinPair w [b23, l0, l1] l1 b23 [l0] := by
    refine ⟨List.perm_append_singleton l1 [b23, l0], fun t ht => ?_⟩
    simp only [List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide⟩
  have hs3 : IsMinPair w [b123, l0] l0 b123 [] :=
    ⟨List.Perm.swap _ _ [], fun _ h => by cases h⟩
  have hbuild : IsHuffmanBuild w (syms.map .leaf) T₀ :=
    IsHuffmanBuild.step hs1 (IsHuffmanBuild.step hs2
      (IsHuffmanBuild.step hs3 (IsHuffmanBuild.single T₀)))
  rw [huffman_wpl_eq_of_isHuffmanBuild hbuild hT]
  decide

/-! ### Combinatorial observation on Equation (1) (`paper.md:53-58`) -/

/-- **Equation (1) remark witness** (`paper.md:53-58`): on the all-zero input `0^m` of length `m`,
1-appending and parsing yields a single codeword (`n = 1`) whose length is `h = m + 1`. Thus the
product `n * h = m + 1` grows arbitrarily large while `n = 1`, showing that Equation (1)'s
asymptotic simplification `O(nh) + O(n log n) = O(n log n)` requires an implicit bound on `h`
relative to `log n` (whereas parsing is linear `O(N)` in total input bit length `N = d.length + 1`,
since `∑ |w_i| = d.length + 1`). -/
theorem equation1_single_codeword_unbounded_length (m : ℕ) :
    let L := parseZeroStarOne (appendOne (List.replicate m false))
    L.length = 1 ∧ (∀ w ∈ L, w.length = m + 1) ∧ (L.map List.length).sum = m + 1 := by
  have hparse : parseZeroStarOne (appendOne (List.replicate m false)) = [zeroStarOneWord m] :=
    parseShannon_appendBit_replicate_not true m
  simp only [hparse, List.length_singleton, List.mem_singleton, forall_eq, length_zeroStarOneWord,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, and_self]

end Papers.arxiv_2110_00917
