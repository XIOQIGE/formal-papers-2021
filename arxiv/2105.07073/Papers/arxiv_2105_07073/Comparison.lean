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

public import CslibFrontier.Probability.Entropy
public import Papers.arxiv_2105_07073.NaryHuffman

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theoretical Performance Comparison Across Huffman Tree Degrees

Formalizes the mathematical performance comparisons across tree degrees `n` discussed in
Sections 3.3.3, 4, and 5 of `arXiv:2105.07073`:

1. **Monotonicity of optimal WPL in tree degree (`naryHuffman_wpl_antitone_degree`)**:
   increasing the tree degree `n₁ ≤ n₂` never increases the optimal weighted path length
   (number of decoding node transitions).
2. **2-ary optimality of encoded bit length and payload compression ratio
   (`binary_huffman_wpl_le_edgeBitWidth_mul_nary`, `binary_huffman_encodedBits_le`,
   `binary_huffman_payloadBytes_le`, `payloadCompressionRatio_le_binary`)**: binary Huffman
   encoding always achieves the shortest encoded bit stream and highest payload compression ratio
   compared to any `n`-ary Huffman tree (`n ≥ 2`, Section 4).
3. **Power-of-2 degree near-optimality (`pow_two_huffman_wpl_bounds`,
   `quaternary_huffman_wpl_bounds`, `octernary_huffman_wpl_bounds`,
   `hexadecimal_huffman_wpl_bounds`)**: for `n = 2 ^ b` (`4`-ary, `8`-ary, `16`-mal), optimal
   WPL drops by a factor of `b` while total encoded bit length exceeds binary Huffman by at most
   `(b - 1)` bits per symbol (Sections 4 and 5).
4. **Shannon lower bound and bit-packing overhead factor (`bitPackingOverhead`,
   `bitPackingOverhead_eq_one_iff`, `bitPackingOverhead_paper_degrees_max_five`,
   `shannon_lower_bound_nary_binaryBits`)**: every uniquely decodable `n`-ary code encoded with
   `b = ⌈log₂ n⌉` bits per edge incurs average bit length at least `(b / log₂ n) * H₂(p)`, with
   overhead factor `1` iff `n` is a power of `2` and strictly maximized at `n = 5` among the
   paper's benchmarked degrees `{2, 3, 4, 5, 6, 7, 8, 16}`.

## Main definitions

* `payloadCompressionRatio`: ratio of original size to compressed payload size (Section 3.3.3).
* `bitPackingOverhead`: fixed-width edge-encoding inefficiency factor `⌈log₂ n⌉ / log₂ n`.

## Main results

* `naryHuffman_wpl_antitone_degree`: optimal WPL is antitone in `n ≥ 2`.
* `binary_huffman_wpl_le_edgeBitWidth_mul_nary`, `payloadCompressionRatio_le_binary`: 2-ary
  Huffman minimizes encoded bits and maximizes payload compression ratio over all `n ≥ 2`.
* `pow_two_huffman_wpl_bounds`: two-sided WPL and bit-length comparison for `n = 2 ^ b`.
* `bitPackingOverhead_eq_one_iff`, `bitPackingOverhead_paper_degrees_max_five`,
  `shannon_lower_bound_nary_binaryBits`: entropy-based explanation of power-of-2 superiority and
  5-ary worst-case compression overhead.
-/

public section

namespace Papers.arxiv_2105_07073

open Cslib.Algorithms.Lean.Huffman
open Cslib.Probability.PMF

/-! ## Helpers: extracting injective prefix-free functions from codebooks -/

private theorem exists_pathCode_fn_of_naryTree {n : ℕ} {α β : Type*} [AddCommMonoid β]
    {syms : List α} (hnodup : syms.Nodup) (w : α → β)
    (T : NaryTree n (Option α)) (hperm : T.symbolLeaves.Perm syms) :
    ∃ code : α → List (Fin n),
      Set.InjOn code {a | a ∈ syms} ∧
      InformationTheory.IsPrefixFree (code '' {a | a ∈ syms}) ∧
      (syms.map fun a ↦ (code a).length • w a).sum =
        T.weightedPathLength (NaryTree.optWeight w) := by
  classical
  let pairs := T.symbolPathCodes
  have hfst : pairs.map Prod.fst = T.symbolLeaves := T.map_fst_symbolPathCodes
  have hnodup_fst : (pairs.map Prod.fst).Nodup := hfst ▸ hperm.nodup_iff.mpr hnodup
  let code : α → List (Fin n) := fun a ↦
    match pairs.find? fun p ↦ p.1 == a with
    | some p => p.2
    | none => []
  have hmem : ∀ a ∈ syms, (a, code a) ∈ pairs := by
    intro a ha
    have ha' : a ∈ pairs.map Prod.fst := hfst ▸ hperm.symm.subset ha
    rcases List.mem_map.mp ha' with ⟨p, hp, rfl⟩
    cases hfind : pairs.find? fun q ↦ q.1 == p.1 with
    | none => exact absurd (List.find?_eq_none.mp hfind p hp) (by simp)
    | some q =>
      rcases q with ⟨q1, q2⟩
      have hq1 : q1 = p.1 := by simpa using List.find?_some hfind
      subst hq1
      simpa only [code, hfind] using List.mem_of_find?_eq_some hfind
  have hmem_uniq : ∀ p ∈ pairs, p = (p.1, code p.1) := by
    intro p hp
    have hp_syms : p.1 ∈ syms := hperm.subset (hfst ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hmem_c := hmem p.1 hp_syms
    by_contra hne
    exact CodeTree.pairwise_rel_of_ne (R := fun x y : α × List (Fin n) ↦ x.1 ≠ y.1)
      (fun h ↦ h.symm) (List.pairwise_map.mp hnodup_fst) hp hmem_c hne rfl
  have hnc : ∀ {a b : α}, a ∈ syms → b ∈ syms → code a <+: code b → a = b := by
    intro a b ha hb hpref
    by_contra hne
    exact (CodeTree.pairwise_rel_of_ne (fun h ↦ ⟨h.2, h.1⟩)
      (List.pairwise_map.mp T.pairwise_incomparable_symbolPathCodes)
      (hmem a ha) (hmem b hb) (fun h ↦ hne (Prod.mk.inj h).1)).1 hpref
  refine ⟨code, fun _ ha _ hb hEq ↦ hnc ha hb (hEq ▸ List.prefix_refl _), ?_, ?_⟩
  · rintro _ ⟨_, ha, rfl⟩ _ ⟨_, hb, rfl⟩ hpref
    exact congrArg code (hnc ha hb hpref)
  · rw [NaryTree.weightedPathLength_optWeight_eq_sum_symbolDepths,
      ← NaryTree.map_length_symbolPathCodes, List.map_map]
    have hp_eq : pairs.map (fun p ↦ p.2.length • w p.1) =
        (pairs.map Prod.fst).map fun a ↦ (code a).length • w a := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp ↦ ?_
      have hpeq := hmem_uniq p hp
      dsimp only [Function.comp_apply]
      conv_lhs => rw [hpeq]
    rw [show (List.map ((fun p ↦ p.2 • w p.1) ∘ fun p ↦ (p.1, p.2.length)) pairs).sum =
        (pairs.map fun p ↦ p.2.length • w p.1).sum by rfl, hp_eq, hfst]
    exact (hperm.symm.map fun a ↦ (code a).length • w a).sum_eq

private theorem exists_binaryCode_fn_of_naryTree {n : ℕ} {α β : Type*} [AddCommMonoid β]
    (hn : 2 ≤ n) {syms : List α} (hnodup : syms.Nodup) (w : α → β)
    (T : NaryTree n (Option α)) (hperm : T.symbolLeaves.Perm syms) :
    ∃ code : α → List Bool,
      Set.InjOn code {a | a ∈ syms} ∧
      InformationTheory.IsPrefixFree (code '' {a | a ∈ syms}) ∧
      (syms.map fun a ↦ (code a).length • w a).sum =
        edgeBitWidth n • T.weightedPathLength (NaryTree.optWeight w) := by
  rcases exists_pathCode_fn_of_naryTree hnodup w T hperm with ⟨pcode, hinj, hpf, hsum⟩
  let bcode : α → List Bool := fun a ↦ bitsToPath n (pcode a)
  refine ⟨bcode, ?_, ?_, ?_⟩
  · intro a ha b hb hEq
    have hpref : pcode a <+: pcode b := (bitsToPath_prefix_iff hn).mp <|
      show bitsToPath n (pcode a) <+: bitsToPath n (pcode b) by
        change bcode a <+: bcode b
        rw [hEq]
    exact hinj ha hb (hpf (pcode a) ⟨a, ha, rfl⟩ (pcode b) ⟨b, hb, rfl⟩ hpref)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hpref
    have hpp : pcode a <+: pcode b := (bitsToPath_prefix_iff hn).mp hpref
    exact congrArg (bitsToPath n) (hpf (pcode a) ⟨a, ha, rfl⟩ (pcode b) ⟨b, hb, rfl⟩ hpp)
  · rw [← hsum]
    have hmul_sum : ∀ L : List α,
        (L.map fun a ↦ (bcode a).length • w a).sum =
          edgeBitWidth n • (L.map fun a ↦ (pcode a).length • w a).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, nsmul_add]
        rw [ih]
        simp only [bcode, length_bitsToPath, mul_comm, mul_nsmul]
    exact hmul_sum syms

/-! ## 1. Monotonicity of optimal WPL in tree degree `n` -/

/-- **Monotonicity of Optimal WPL in Tree Degree `n`** (Sections 3.3.2, 3.3.4, and 4 of
`arXiv:2105.07073`): for `2 ≤ n₁ ≤ n₂`, the optimal `n₂`-ary Huffman tree has weighted path length
at most that of the optimal `n₁`-ary Huffman tree. -/
theorem naryHuffman_wpl_antitone_degree {α β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (h₁₂ : n₁ ≤ n₂)
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T₁ : NaryTree n₁ (Option α)} (h₁ : naryHuffman n₁ w syms = some T₁)
    {T₂ : NaryTree n₂ (Option α)} (h₂ : naryHuffman n₂ w syms = some T₂) :
    T₂.weightedPathLength (NaryTree.optWeight w) ≤
      T₁.weightedPathLength (NaryTree.optWeight w) := by
  have hperm₁ : T₁.symbolLeaves.Perm syms := by
    rcases naryHuffman_spec hn₁ w hne with ⟨T₁', h₁', _, _, hp, _⟩
    rw [h₁] at h₁'
    injection h₁' with hEq
    exact hEq ▸ hp
  rcases exists_pathCode_fn_of_naryTree hnodup w T₁ hperm₁ with ⟨code₁, hinj₁, hpf₁, hsum₁⟩
  let embed : Fin n₁ → Fin n₂ := Fin.castLE h₁₂
  have hembed_inj : Function.Injective embed := Fin.castLE_injective h₁₂
  let code₂ : α → List (Fin n₂) := fun a ↦ (code₁ a).map embed
  have hpref_map : ∀ {u v : List (Fin n₁)}, u.map embed <+: v.map embed → u <+: v := by
    intro u
    induction u with
    | nil => intro _ _; exact List.nil_prefix
    | cons x xs ih =>
      intro v hp
      cases v with
      | nil => simp at hp
      | cons y ys =>
        simp only [List.map_cons, List.cons_prefix_cons] at hp
        exact List.cons_prefix_cons.mpr ⟨hembed_inj hp.1, ih hp.2⟩
  have hinj₂ : Set.InjOn code₂ {a | a ∈ syms} := fun a ha b hb hEq ↦
    hinj₁ ha hb (List.map_injective_iff.mpr hembed_inj hEq)
  have hpf₂ : InformationTheory.IsPrefixFree (code₂ '' {a | a ∈ syms}) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hpref
    exact congrArg (List.map embed)
      (hpf₁ (code₁ a) ⟨a, ha, rfl⟩ (code₁ b) ⟨b, hb, rfl⟩ (hpref_map hpref))
  have hopt := naryHuffman_optimal_isPrefixFree (by omega : 2 ≤ n₂) hne hnodup hw h₂ hinj₂ hpf₂
  have hlen : (syms.map fun a ↦ (code₂ a).length • w a).sum =
      (syms.map fun a ↦ (code₁ a).length • w a).sum := by
    simp [code₂]
  exact hopt.trans_eq (hlen.trans hsum₁)

/-! ## 2. 2-ary Huffman optimality of encoded bit length and payload compression ratio -/

/-- **2-ary Optimality of Encoded Bit Length** (Section 4 of `arXiv:2105.07073`): for any tree
degree `n ≥ 2`, the weighted path length of an optimal 2-ary Huffman tree is at most
`edgeBitWidth n • WPL(Tₙ)` for any `n`-ary code tree `Tₙ` covering `syms`. -/
theorem binary_huffman_wpl_le_edgeBitWidth_mul_nary.{u} {α β : Type u} [AddCommMonoid β]
    [LinearOrder β] [IsOrderedAddMonoid β] {n : ℕ} (hn : 2 ≤ n)
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T₂ : CodeTree α} (h₂ : huffman w syms = some T₂)
    (Tₙ : NaryTree n (Option α)) (hpermₙ : Tₙ.symbolLeaves.Perm syms) :
    T₂.weightedPathLength w ≤
      edgeBitWidth n • Tₙ.weightedPathLength (NaryTree.optWeight w) := by
  rcases exists_binaryCode_fn_of_naryTree hn hnodup w Tₙ hpermₙ with ⟨code, hinj, hpf, hsum⟩
  exact hsum ▸ huffman_optimal_isPrefixFree hne hnodup hw h₂ hinj hpf

/-- **Message-Level 2-ary Bit-Length Optimality**: on any message `msg` whose distinct symbols
are `syms`, the binary Huffman encoding produces at most as many encoded bits as any `n`-ary
Huffman encoding (`n ≥ 2`). -/
theorem binary_huffman_encodedBits_le {α : Type} [DecidableEq α] {n : ℕ} (hn : 2 ≤ n)
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {msg : List α}
    {T₂ : CodeTree α} (h₂ : huffman (fun a ↦ msg.count a) syms = some T₂)
    {Tₙ : NaryTree n (Option α)} (hpermₙ : Tₙ.symbolLeaves.Perm syms)
    {bits₂ bitsₙ : List Bool}
    (henc₂ : T₂.encode msg = some bits₂) (hencₙ : Tₙ.encodeBits msg = some bitsₙ) :
    bits₂.length ≤ bitsₙ.length := by
  have hT₂_perm : T₂.leaves.Perm syms := by
    rcases huffman_spec hne (fun _ _ ↦ Nat.zero_le _) with ⟨T₂', h₂', _, hp⟩
    rw [h₂] at h₂'
    injection h₂' with hEq
    exact hEq ▸ hp
  have hT₂_nodup : T₂.leaves.Nodup := hT₂_perm.nodup_iff.mpr hnodup
  have hTₙ_nodup : Tₙ.symbolLeaves.Nodup := hpermₙ.nodup_iff.mpr hnodup
  rw [T₂.length_encode_eq_weightedPathLength_count hT₂_nodup henc₂,
    Tₙ.length_encodeBits_eq_edgeBitWidth_mul_wpl hTₙ_nodup hencₙ]
  simpa [nsmul_eq_mul] using
    binary_huffman_wpl_le_edgeBitWidth_mul_nary hn hne hnodup
      (fun _ _ ↦ Nat.zero_le _) h₂ Tₙ hpermₙ

/-- **Message-Level 2-ary Compressed Payload Byte Optimality**: binary Huffman encoding always
produces a compressed payload of at most as many 8-bit bytes as any `n`-ary Huffman encoding
(`n ≥ 2`). -/
theorem binary_huffman_payloadBytes_le {α : Type} [DecidableEq α] {n : ℕ} (hn : 2 ≤ n)
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {msg : List α}
    {T₂ : CodeTree α} (h₂ : huffman (fun a ↦ msg.count a) syms = some T₂)
    {Tₙ : NaryTree n (Option α)} (hpermₙ : Tₙ.symbolLeaves.Perm syms)
    {bits₂ bitsₙ : List Bool}
    (henc₂ : T₂.encode msg = some bits₂) (hencₙ : Tₙ.encodeBits msg = some bitsₙ) :
    compressedPayloadBytes bits₂.length ≤ compressedPayloadBytes bitsₙ.length :=
  compressedPayloadBytes_mono (binary_huffman_encodedBits_le hn hne hnodup h₂ hpermₙ henc₂ hencₙ)

/-- **Section 3.3.3 Compression Ratio**: ratio of original size to compressed size. -/
@[expose] noncomputable def payloadCompressionRatio (initialBytes compressedBytes : ℕ) : ℝ :=
  (initialBytes : ℝ) / (compressedBytes : ℝ)

/-- Real division formula for `payloadCompressionRatio`. -/
theorem payloadCompressionRatio_eq_div (initialBytes compressedBytes : ℕ) :
    payloadCompressionRatio initialBytes compressedBytes =
      (initialBytes : ℝ) / (compressedBytes : ℝ) := rfl

/-- Strictly smaller positive compressed payload yields strictly larger compression ratio for
nonempty messages. -/
theorem payloadCompressionRatio_lt_of_lt {init c₁ c₂ : ℕ} (hinit : 0 < init) (hc₁ : 0 < c₁)
    (hlt : c₁ < c₂) :
    payloadCompressionRatio init c₂ < payloadCompressionRatio init c₁ :=
  div_lt_div_of_pos_left (Nat.cast_pos.mpr hinit) (Nat.cast_pos.mpr hc₁) (Nat.cast_lt.mpr hlt)

/-- Section 3.3.3 worked illustration: compressing 100 bytes to 40 bytes gives ratio `2.50`. -/
theorem payloadCompressionRatio_example_100_40 : payloadCompressionRatio 100 40 = 2.5 := by
  unfold payloadCompressionRatio
  norm_num

/-- **Section 4 Payload Compression Ratio Optimality of 2-ary Huffman**: for every message `msg`
with at least `2` distinct symbols (so `bits₂` is nonempty and compressed payload size is positive),
the payload compression ratio of 2-ary Huffman encoding is at least that of any `n`-ary Huffman
encoding (`n ≥ 2`). -/
theorem payloadCompressionRatio_le_binary {α : Type} [DecidableEq α] {n : ℕ} (hn : 2 ≤ n)
    {syms : List α} (h2 : 2 ≤ syms.length) (hnodup : syms.Nodup)
    {msg : List α} (hmsg_ne : msg ≠ [])
    {T₂ : CodeTree α} (h₂ : huffman (fun a ↦ msg.count a) syms = some T₂)
    {Tₙ : NaryTree n (Option α)} (hpermₙ : Tₙ.symbolLeaves.Perm syms)
    {bits₂ bitsₙ : List Bool}
    (henc₂ : T₂.encode msg = some bits₂) (hencₙ : Tₙ.encodeBits msg = some bitsₙ) :
    payloadCompressionRatio msg.length (compressedPayloadBytes bitsₙ.length) ≤
      payloadCompressionRatio msg.length (compressedPayloadBytes bits₂.length) := by
  have hne : syms ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hbits_le := binary_huffman_encodedBits_le hn hne hnodup h₂ hpermₙ henc₂ hencₙ
  have hT₂_perm : T₂.leaves.Perm syms := by
    rcases huffman_spec hne (fun _ _ ↦ Nat.zero_le _) with ⟨T₂', h₂', _, hp⟩
    rw [h₂] at h₂'
    injection h₂' with hEq
    exact hEq ▸ hp
  have hbits₂_pos : 1 ≤ bits₂.length := by
    cases hT₂ : T₂ with
    | leaf a =>
      have hlen := hT₂_perm.length_eq
      rw [hT₂, CodeTree.leaves_leaf, List.length_singleton] at hlen
      omega
    | branch l r =>
      cases hmsg : msg with
      | nil => exact absurd hmsg hmsg_ne
      | cons a rest =>
        rw [hT₂, hmsg] at henc₂
        simp only [CodeTree.encode, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at henc₂
        rcases henc₂ with ⟨c, hc, tailBits, _, rfl⟩
        have hc_ne : c ≠ [] := by
          intro hnil
          have hmem := CodeTree.mem_codewords_of_encodeSym hc
          rw [hnil, CodeTree.codewords] at hmem
          simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> cases h2
        have hc_pos : 1 ≤ c.length := List.length_pos_of_ne_nil hc_ne
        rw [List.length_append]
        omega
  have hbytes₂_pos : (0 : ℝ) < (compressedPayloadBytes bits₂.length : ℝ) := by
    have : 1 ≤ compressedPayloadBytes bits₂.length := by
      rw [compressedPayloadBytes_eq_ceil_div]
      omega
    exact_mod_cast this
  have hbytes_le : (compressedPayloadBytes bits₂.length : ℝ) ≤
      (compressedPayloadBytes bitsₙ.length : ℝ) := by
    exact_mod_cast compressedPayloadBytes_mono hbits_le
  unfold payloadCompressionRatio
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbytes₂_pos hbytes_le

/-! ## 3. Power-of-2 degree (`n = 2 ^ b`) WPL reduction and bounded bit overhead -/

/-- **Power-of-2 Degree Comparison Theorem** (Sections 4 and 5 of `arXiv:2105.07073`): for any
power-of-2 degree `n = 2 ^ b` (`1 ≤ b`, covering `4`-ary, `8`-ary, and `16`-mal trees), the
optimal `2 ^ b`-ary Huffman tree `Tₙ` satisfies the two-sided bound
`WPL₂(T₂) ≤ b • WPLₙ(Tₙ) ≤ WPL₂(T₂) + (b - 1) • W`, where `W = ∑ w_i`. Thus WPL drops by
roughly a factor of `b` while total encoded bit length exceeds optimal 2-ary coding by at most
`b - 1` bits per symbol. -/
theorem pow_two_huffman_wpl_bounds.{u} {α β : Type u} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {b : ℕ} (hb : 1 ≤ b)
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T₂ : CodeTree α} (h₂ : huffman w syms = some T₂)
    {Tₙ : NaryTree (2 ^ b) (Option α)} (hₙ : naryHuffman (2 ^ b) w syms = some Tₙ) :
    T₂.weightedPathLength w ≤ b • Tₙ.weightedPathLength (NaryTree.optWeight w) ∧
      b • Tₙ.weightedPathLength (NaryTree.optWeight w) ≤
        T₂.weightedPathLength w + (b - 1) • (syms.map w).sum := by
  classical
  have h2b : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
  have hpermₙ : Tₙ.symbolLeaves.Perm syms := by
    rcases naryHuffman_spec h2b w hne with ⟨Tₙ', hₙ', _, _, hp, _⟩
    rw [hₙ] at hₙ'
    injection hₙ' with hEq
    exact hEq ▸ hp
  constructor
  · simpa [edgeBitWidth_pow_two] using
      binary_huffman_wpl_le_edgeBitWidth_mul_nary h2b hne hnodup hw h₂ Tₙ hpermₙ
  · have hT₂_perm : T₂.leaves.Perm syms := by
      rcases huffman_spec hne hw with ⟨T₂', h₂', _, hp⟩
      rw [h₂] at h₂'
      injection h₂' with hEq
      exact hEq ▸ hp
    have hT₂_nodup : T₂.leaves.Nodup := hT₂_perm.nodup_iff.mpr hnodup
    let code₂ : α → List Bool := fun a ↦ (T₂.encodeSym a).getD []
    have hcode₂_eq : ∀ a ∈ syms, T₂.encodeSym a = some (code₂ a) := by
      intro a ha
      rcases T₂.exists_encodeSym_of_mem_leaves (hT₂_perm.symm.subset ha) with ⟨c, hc⟩
      simp [code₂, hc]
    have hmem₂ : ∀ a ∈ syms, (a, code₂ a) ∈ T₂.codewords := fun a ha ↦
      T₂.mem_codewords_of_encodeSym (hcode₂_eq a ha)
    have hnc₂ : ∀ {x y : α}, x ∈ syms → y ∈ syms → code₂ x <+: code₂ y → x = y := by
      intro x y hx hy hpref
      by_contra hne_xy
      exact (CodeTree.pairwise_rel_of_ne (fun h ↦ ⟨h.2, h.1⟩)
        (List.pairwise_map.mp T₂.pairwise_incomparable_codewords)
        (hmem₂ x hx) (hmem₂ y hy) (fun h ↦ hne_xy (Prod.mk.inj h).1)).1 hpref
    let s : Finset α := syms.toFinset
    have hs_coe : (s : Set α) = {a | a ∈ syms} := by ext a; simp [s]
    have hinj₂ : Set.InjOn code₂ (s : Set α) := fun x hx y hy hEq ↦
      hnc₂ (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) (hEq ▸ List.prefix_refl _)
    have hpf₂ : InformationTheory.IsPrefixFree
        ((s.image code₂ : Finset (List Bool)) : Set (List Bool)) := by
      rw [Finset.coe_image]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hpref
      exact congrArg code₂ (hnc₂ (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hpref)
    have hkraft₂ : (∑ a ∈ s, (1 / 2 : ℝ) ^ (code₂ a).length) ≤ 1 := by
      have hk := hpf₂.finsetSum_one_div_card_pow_length_le_one
      rw [Fintype.card_bool, Nat.cast_ofNat, Finset.sum_image hinj₂] at hk
      exact hk
    let ℓₙ : α → ℕ := fun a ↦ ((code₂ a).length + b - 1) / b
    have hlen_ge : ∀ a, (code₂ a).length ≤ b * ℓₙ a := by
      intro a
      dsimp only [ℓₙ]
      have hdm := Nat.div_add_mod ((code₂ a).length + b - 1) b
      have hmod : ((code₂ a).length + b - 1) % b < b := Nat.mod_lt _ (by omega)
      omega
    have hlen_le : ∀ a, b * ℓₙ a ≤ (code₂ a).length + (b - 1) := by
      intro a
      dsimp only [ℓₙ]
      have hdm := Nat.div_add_mod ((code₂ a).length + b - 1) b
      omega
    have hkraftₙ : (∑ a ∈ s, (1 / ((2 ^ b : ℕ) : ℝ)) ^ ℓₙ a) ≤ 1 := by
      refine (Finset.sum_le_sum fun a _ ↦ ?_).trans hkraft₂
      have hpow_eq : (1 / ((2 ^ b : ℕ) : ℝ)) ^ ℓₙ a = (1 / 2 : ℝ) ^ (b * ℓₙ a) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← pow_mul, one_div, inv_pow]
      rw [hpow_eq]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (hlen_ge a)
    rcases (exists_isPrefixFree_nary_iff_kraft_le_one h2b s ℓₙ).mpr hkraftₙ with
      ⟨codeₙ, hinjₙ, hpfₙ, hlenₙ⟩
    have hopt := naryHuffman_optimal_isPrefixFree h2b hne hnodup hw hₙ
      (hs_coe ▸ hinjₙ) (hs_coe ▸ hpfₙ)
    have hWPL₂ : T₂.weightedPathLength w = (syms.map fun a ↦ (code₂ a).length • w a).sum := by
      rw [CodeTree.weightedPathLength_eq_sum_codewords]
      have hfst₂ : T₂.codewords.map Prod.fst = T₂.leaves := T₂.map_fst_codewords
      have huniq₂ : ∀ p ∈ T₂.codewords, p = (p.1, code₂ p.1) := by
        intro p hp
        have hp_s : p.1 ∈ syms := hT₂_perm.subset (hfst₂ ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        by_contra hne_p
        exact CodeTree.pairwise_rel_of_ne Ne.symm (List.pairwise_map.mp (hfst₂ ▸ hT₂_nodup))
          hp (hmem₂ p.1 hp_s) hne_p rfl
      have hmap₂ : T₂.codewords.map (fun p ↦ p.2.length • w p.1) =
          (T₂.codewords.map Prod.fst).map fun a ↦ (code₂ a).length • w a := by
        rw [List.map_map]
        refine List.map_congr_left fun p hp ↦ ?_
        dsimp only [Function.comp_apply]
        conv_lhs => rw [huniq₂ p hp]
      rw [hmap₂, hfst₂]
      exact (hT₂_perm.map fun a ↦ (code₂ a).length • w a).sum_eq
    have hsum_le : ∀ L : List α, (∀ a ∈ L, a ∈ syms) →
        b • (L.map fun a ↦ (codeₙ a).length • w a).sum ≤
          (L.map fun a ↦ (code₂ a).length • w a).sum + (b - 1) • (L.map w).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        have ha : a ∈ syms := hL a List.mem_cons_self
        have hwa : 0 ≤ w a := hw a ha
        have hca : (codeₙ a).length = ℓₙ a := hlenₙ a (List.mem_toFinset.mpr ha)
        simp only [List.map_cons, List.sum_cons, nsmul_add, hca]
        have hstep : b • ℓₙ a • w a ≤ (code₂ a).length • w a + (b - 1) • w a := by
          rw [← mul_nsmul', ← add_nsmul]
          exact nsmul_le_nsmul_left hwa (hlen_le a)
        have htail := ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
        calc b • ℓₙ a • w a + b • (as.map fun x ↦ (codeₙ x).length • w x).sum
            ≤ ((code₂ a).length • w a + (b - 1) • w a) +
                ((as.map fun x ↦ (code₂ x).length • w x).sum + (b - 1) • (as.map w).sum) :=
              add_le_add hstep htail
          _ = ((code₂ a).length • w a + (as.map fun x ↦ (code₂ x).length • w x).sum) +
                ((b - 1) • w a + (b - 1) • (as.map w).sum) := by ac_rfl
    calc b • Tₙ.weightedPathLength (NaryTree.optWeight w)
        ≤ b • (syms.map fun a ↦ (codeₙ a).length • w a).sum := nsmul_le_nsmul_right hopt b
      _ ≤ (syms.map fun a ↦ (code₂ a).length • w a).sum + (b - 1) • (syms.map w).sum :=
          hsum_le syms fun _ h ↦ h
      _ = T₂.weightedPathLength w + (b - 1) • (syms.map w).sum := by rw [hWPL₂]

/-- Quaternary (`4`-ary, `b = 2`) specialization of `pow_two_huffman_wpl_bounds`: WPL is roughly
halved (`WPL₂ ≤ 2 • WPL₄ ≤ WPL₂ + W`, matching Section 4's observation of ~49% WPL reduction). -/
theorem quaternary_huffman_wpl_bounds.{u} {α β : Type u} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T₂ : CodeTree α} (h₂ : huffman w syms = some T₂)
    {T₄ : NaryTree 4 (Option α)} (h₄ : naryHuffman 4 w syms = some T₄) :
    T₂.weightedPathLength w ≤ 2 • T₄.weightedPathLength (NaryTree.optWeight w) ∧
      2 • T₄.weightedPathLength (NaryTree.optWeight w) ≤
        T₂.weightedPathLength w + (syms.map w).sum := by
  simpa using pow_two_huffman_wpl_bounds (b := 2) (by decide) hne hnodup hw h₂ h₄

/-- Octernary (`8`-ary, `b = 3`) specialization of `pow_two_huffman_wpl_bounds`. -/
theorem octernary_huffman_wpl_bounds.{u} {α β : Type u} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T₂ : CodeTree α} (h₂ : huffman w syms = some T₂)
    {T₈ : NaryTree 8 (Option α)} (h₈ : naryHuffman 8 w syms = some T₈) :
    T₂.weightedPathLength w ≤ 3 • T₈.weightedPathLength (NaryTree.optWeight w) ∧
      3 • T₈.weightedPathLength (NaryTree.optWeight w) ≤
        T₂.weightedPathLength w + 2 • (syms.map w).sum := by
  simpa using pow_two_huffman_wpl_bounds (b := 3) (by decide) hne hnodup hw h₂ h₈

/-- Hexadecimal (`16`-mal, `b = 4`) specialization of `pow_two_huffman_wpl_bounds`. -/
theorem hexadecimal_huffman_wpl_bounds.{u} {α β : Type u} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T₂ : CodeTree α} (h₂ : huffman w syms = some T₂)
    {T₁₆ : NaryTree 16 (Option α)} (h₁₆ : naryHuffman 16 w syms = some T₁₆) :
    T₂.weightedPathLength w ≤ 4 • T₁₆.weightedPathLength (NaryTree.optWeight w) ∧
      4 • T₁₆.weightedPathLength (NaryTree.optWeight w) ≤
        T₂.weightedPathLength w + 3 • (syms.map w).sum := by
  simpa using pow_two_huffman_wpl_bounds (b := 4) (by decide) hne hnodup hw h₂ h₁₆

/-! ## 4. Bit-packing overhead factor and Shannon entropy lower bound -/

/-- Fixed-width binary edge-encoding overhead factor `η(n) = ⌈log₂ n⌉ / log₂ n` for an `n`-ary
Huffman tree (Sections 4 and 5 of `arXiv:2105.07073`). -/
@[expose] noncomputable def bitPackingOverhead (n : ℕ) : ℝ :=
  (edgeBitWidth n : ℝ) / Real.logb 2 (n : ℝ)

private theorem logb_two_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.logb 2 (n : ℝ) := by
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact Real.logb_pos (by norm_num) h1

/-- For every `n ≥ 2`, `bitPackingOverhead n ≥ 1`. -/
theorem one_le_bitPackingOverhead {n : ℕ} (hn : 2 ≤ n) : 1 ≤ bitPackingOverhead n := by
  unfold bitPackingOverhead
  rw [one_le_div (logb_two_pos hn)]
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ (edgeBitWidth n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast le_two_pow_edgeBitWidth n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc Real.logb 2 (n : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ (edgeBitWidth n : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) hn_pos hle
    _ = (edgeBitWidth n : ℝ) := Real.logb_rpow (by norm_num) (by norm_num)

/-- **Power-of-2 Characterization of Zero Bit-Packing Overhead**: for `n ≥ 2`,
`bitPackingOverhead n = 1` if and only if `n` is an exact power of `2`. -/
theorem bitPackingOverhead_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    bitPackingOverhead n = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  unfold bitPackingOverhead
  rw [div_eq_one_iff_eq (ne_of_gt (logb_two_pos hn))]
  constructor
  · intro h
    have hrpow : (2 : ℝ) ^ (edgeBitWidth n : ℝ) = (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      exact (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hn_pos).mp h.symm
    rw [Real.rpow_natCast] at hrpow
    exact ⟨edgeBitWidth n, by exact_mod_cast hrpow.symm⟩
  · rintro ⟨k, rfl⟩
    rw [edgeBitWidth_pow_two, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]

/-- Among the eight tree degrees `{2, 3, 4, 5, 6, 7, 8, 16}` compared in `arXiv:2105.07073`,
powers of `2` (`2, 4, 8, 16`) achieve the minimum overhead factor `1`, while `5`-ary encoding
strictly maximizes the bit-packing overhead factor (consistent with Table 6). -/
theorem bitPackingOverhead_paper_degrees_max_five :
    (bitPackingOverhead 2 = 1 ∧ bitPackingOverhead 4 = 1 ∧
      bitPackingOverhead 8 = 1 ∧ bitPackingOverhead 16 = 1) ∧
    bitPackingOverhead 3 < bitPackingOverhead 5 ∧
    ∀ n ∈ ({2, 3, 4, 5, 6, 7, 8, 16} : Finset ℕ),
      bitPackingOverhead n ≤ bitPackingOverhead 5 := by
  have h2 : bitPackingOverhead 2 = 1 :=
    (bitPackingOverhead_eq_one_iff (by decide)).mpr ⟨1, rfl⟩
  have h4 : bitPackingOverhead 4 = 1 :=
    (bitPackingOverhead_eq_one_iff (by decide)).mpr ⟨2, rfl⟩
  have h8 : bitPackingOverhead 8 = 1 :=
    (bitPackingOverhead_eq_one_iff (by decide)).mpr ⟨3, rfl⟩
  have h16 : bitPackingOverhead 16 = 1 :=
    (bitPackingOverhead_eq_one_iff (by decide)).mpr ⟨4, rfl⟩
  have h3_lt_5 : bitPackingOverhead 3 < bitPackingOverhead 5 := by
    unfold bitPackingOverhead
    have he3 : edgeBitWidth 3 = 2 := by decide
    have he5 : edgeBitWidth 5 = 3 := by decide
    rw [he3, he5]
    rw [div_lt_div_iff₀ (logb_two_pos (by decide)) (logb_two_pos (by decide))]
    have h25_lt_27 : ((5 : ℝ) ^ (2 : ℕ)) < ((3 : ℝ) ^ (3 : ℕ)) := by norm_num
    have hlog : Real.logb 2 ((5 : ℝ) ^ (2 : ℕ)) < Real.logb 2 ((3 : ℝ) ^ (3 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) h25_lt_27
    rw [Real.logb_pow, Real.logb_pow] at hlog
    simpa [Nat.cast_ofNat] using hlog
  have h6_le_5 : bitPackingOverhead 6 ≤ bitPackingOverhead 5 := by
    unfold bitPackingOverhead
    have he5 : edgeBitWidth 5 = 3 := by decide
    have he6 : edgeBitWidth 6 = 3 := by decide
    rw [he5, he6]
    exact div_le_div_of_nonneg_left (by positivity) (logb_two_pos (by decide))
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num))
  have h7_le_5 : bitPackingOverhead 7 ≤ bitPackingOverhead 5 := by
    unfold bitPackingOverhead
    have he5 : edgeBitWidth 5 = 3 := by decide
    have he7 : edgeBitWidth 7 = 3 := by decide
    rw [he5, he7]
    exact div_le_div_of_nonneg_left (by positivity) (logb_two_pos (by decide))
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num))
  have h1_le_5 : 1 ≤ bitPackingOverhead 5 := one_le_bitPackingOverhead (by decide)
  refine ⟨⟨h2, h4, h8, h16⟩, h3_lt_5, fun n hn ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2.le.trans h1_le_5
  · exact h3_lt_5.le
  · exact h4.le.trans h1_le_5
  · exact le_rfl
  · exact h6_le_5
  · exact h7_le_5
  · exact h8.le.trans h1_le_5
  · exact h16.le.trans h1_le_5

/-- **Shannon Source Coding Lower Bound for `n`-ary Uniquely Decodable Codes**: for any finite
distribution `p : PMF α`, degree `2 ≤ n`, and injective uniquely decodable `n`-ary code
`code : α → List (Fin n)`, the expected `n`-ary codeword length is at least
`entropy p / log₂ n` (using `Cslib.Probability.PMF.entropy`). -/
theorem shannon_lower_bound_nary {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    (p : PMF α) {code : α → List (Fin n)} (hinj : Function.Injective code)
    (hud : InformationTheory.IsUniquelyDecodable (Set.range code)) :
    entropy p / Real.logb 2 (n : ℝ) ≤ ∑ a : α, (p a).toReal * ((code a).length : ℝ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : InformationTheory.IsUniquelyDecodable
      ((Finset.univ.image code : Finset (List (Fin n))) : Set (List (Fin n))) := by
    simpa [Finset.coe_image, Finset.coe_univ] using hud
  have hkraft : (∑ a : α, (1 / (n : ℝ)) ^ (code a).length) ≤ 1 := by
    have hk := hS.finsetSum_one_div_card_pow_length_le_one
    rw [Fintype.card_fin, Finset.sum_image (fun x _ y _ h ↦ hinj h)] at hk
    exact hk
  have hsum_p : (∑ a : α, (p a).toReal) = 1 := by
    have htsum : ∑' a : α, p a = 1 := p.tsum_coe
    have hfin : ∑ a : α, p a = 1 := by simpa [tsum_fintype] using htsum
    have hne_top : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
    rw [← ENNReal.toReal_sum hne_top, hfin, ENNReal.toReal_one]
  have hterm : ∀ a : α,
      Real.negMulLog (p a).toReal - (p a).toReal * ((code a).length : ℝ) * Real.log (n : ℝ) ≤
        (1 / (n : ℝ)) ^ (code a).length - (p a).toReal := by
    intro a
    by_cases hpa : (p a).toReal = 0
    · rw [hpa, Real.negMulLog_zero]
      have hq_nonneg : 0 ≤ (1 / (n : ℝ)) ^ (code a).length := by positivity
      linarith
    · have hpa_pos : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpa)
      set q : ℝ := (1 / (n : ℝ)) ^ (code a).length
      have hq_pos : 0 < q := by positivity
      have hlogq : Real.log q = -((code a).length : ℝ) * Real.log (n : ℝ) := by
        simp [q, Real.log_pow, Real.log_inv]
      have hgibbs : Real.log (q / (p a).toReal) ≤ q / (p a).toReal - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq_pos hpa_pos)
      have hmul := mul_le_mul_of_nonneg_left hgibbs hpa_pos.le
      rw [Real.log_div hq_pos.ne' hpa_pos.ne', hlogq, mul_sub, mul_sub,
        mul_div_cancel₀ _ hpa_pos.ne', mul_one] at hmul
      unfold Real.negMulLog
      linarith
  have hsum_ineq :
      (∑ a : α, Real.negMulLog (p a).toReal) -
        (∑ a : α, (p a).toReal * ((code a).length : ℝ)) * Real.log (n : ℝ) ≤ 0 := by
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p] at h1
    linarith
  have hent_div : entropy p / Real.logb 2 (n : ℝ) =
      (∑ a : α, Real.negMulLog (p a).toReal) / Real.log (n : ℝ) := by
    rw [entropy_eq_sum, Real.logb]
    field_simp [hlog2_pos.ne', hlogn_pos.ne']
  rw [hent_div, div_le_iff₀ hlogn_pos]
  linarith

/-- **Shannon Lower Bound with Fixed-Width Edge Bit-Packing Overhead**: encoding a uniquely
decodable `n`-ary code with `edgeBitWidth n = ⌈log₂ n⌉` bits per edge yields expected binary bit
length at least `bitPackingOverhead n * entropy p`. -/
theorem shannon_lower_bound_nary_binaryBits {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    (p : PMF α) {code : α → List (Fin n)} (hinj : Function.Injective code)
    (hud : InformationTheory.IsUniquelyDecodable (Set.range code)) :
    bitPackingOverhead n * entropy p ≤
      ∑ a : α, (p a).toReal * ((edgeBitWidth n * (code a).length : ℕ) : ℝ) := by
  have hlb := shannon_lower_bound_nary hn p hinj hud
  have hmul := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (edgeBitWidth n))
  have hlhs : bitPackingOverhead n * entropy p =
      (edgeBitWidth n : ℝ) * (entropy p / Real.logb 2 (n : ℝ)) := by
    unfold bitPackingOverhead
    ring
  have hrhs : (edgeBitWidth n : ℝ) * ∑ a : α, (p a).toReal * ((code a).length : ℝ) =
      ∑ a : α, (p a).toReal * ((edgeBitWidth n * (code a).length : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Nat.cast_mul]
    ring
  rw [hlhs, ← hrhs]
  exact hmul

end Papers.arxiv_2105_07073
