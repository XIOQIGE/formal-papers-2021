module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blelloch, Magdalen Dobson, "The
   Geometry of Tree-Based Sorting", arXiv:2110.11836, https://arxiv.org/abs/2110.11836. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11836.LogInterleave

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Reversal Separation Between `IB` and `LIB`

This module formalizes Lemma `lem: regandlib` (`main.tex:542-552`) of Blelloch and Dobson,
*The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`), constructing the bit-reversal
and block bit-reversal permutations on `n = 2^k` keys (`k ≥ 4`) and proving the tight
`Θ(lg lg n)` separation between `lib(π)` and `ib(π)`.

## Main definitions

* `bitRev`, `bitRevPerm`: `k`-bit reversal on `Fin (2 ^ k)`.
* `blockBitRevFun`, `blockBitReversalPerm`: block bit-reversal permutation on
  `Fin (2 ^ (L + r))` permuting `2 ^ L` sorted blocks of size `2 ^ r`.

## Main results

* `lem_regandlib` (`lem: regandlib`): for every `k ≥ 4`, there exists a permutation `π` of
  `2 ^ k` keys with `(1 / 12) * log₂(log₂ n) * ib(π) ≤ lib(π) ≤ 12 * log₂(log₂ n) * ib(π)`.
-/

public section

namespace Papers.arxiv_2110_11836

/-- Reverse the bottom `k` bits of a natural number `x`. -/
def bitRevAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, x, acc => bitRevAux k (x / 2) (2 * acc + x % 2)

/-- `k`-bit reversal function on `{0, ..., 2^k - 1}` (`main.tex:547`). -/
def bitRev (k x : ℕ) : ℕ :=
  bitRevAux k x 0

private theorem bitRevAux_lt {m : ℕ} (k x acc : ℕ) (hacc : acc < 2 ^ m) :
    bitRevAux k x acc < 2 ^ (m + k) := by
  induction k generalizing x acc m with
  | zero => simpa [bitRevAux] using hacc
  | succ k ih =>
    simp only [bitRevAux]
    have h1 : 2 * acc + x % 2 < 2 ^ (m + 1) := by
      have : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
      rw [pow_succ]
      omega
    have := ih (x / 2) (2 * acc + x % 2) (m := m + 1) h1
    rwa [show m + 1 + k = m + (k + 1) by omega] at this

theorem bitRev_lt (k x : ℕ) : bitRev k x < 2 ^ k := by
  have := bitRevAux_lt (m := 0) k x 0 (by norm_num)
  simpa [bitRev] using this

private theorem bitRevAux_testBit (k x acc j : ℕ) :
    (bitRevAux k x acc).testBit j =
      if j < k then x.testBit (k - 1 - j) else acc.testBit (j - k) := by
  induction k generalizing x acc j with
  | zero => simp [bitRevAux]
  | succ k ih =>
    simp only [bitRevAux]
    rw [ih]
    by_cases hjk : j < k
    · have hjk1 : j < k + 1 := by omega
      simp only [hjk, hjk1, ↓reduceIte]
      rw [Nat.testBit_div_two]
      congr 1; omega
    · by_cases hjeq : j = k
      · rw [hjeq]
        simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Nat.sub_self,
          show k + 1 - 1 - k = 0 by omega]
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.mul_add_mod, Nat.mod_mod]
      · have hjnot : ¬ j < k + 1 := by omega
        simp only [hjk, hjnot, ↓reduceIte]
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        rw [hsub]
        have h2 : (2 * acc + x % 2) / 2 = acc := by
          have : x % 2 < 2 := Nat.mod_lt _ (by norm_num); omega
        rw [← Nat.testBit_div_two, h2]

/-- Bit `j` of `bitRev k x` is bit `k - 1 - j` of `x` for `j < k`, and `false` for `j ≥ k`. -/
theorem bitRev_testBit (k x j : ℕ) :
    (bitRev k x).testBit j = if j < k then x.testBit (k - 1 - j) else false := by
  simp [bitRev, bitRevAux_testBit]

/-- `bitRev k` is an involution on `{0, ..., 2^k - 1}`. -/
theorem bitRev_involutive {k x : ℕ} (hx : x < 2 ^ k) : bitRev k (bitRev k x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bitRev_testBit]
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]
    rw [bitRev_testBit]
    have hlt : k - 1 - j < k := by omega
    simp only [hlt, ↓reduceIte]
    congr 1; omega
  · simp only [hjk, ↓reduceIte]
    symm
    exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- The bit-reversal permutation on `Fin (2 ^ k)` (`main.tex:547`). -/
def bitRevPerm (k : ℕ) : Equiv.Perm (Fin (2 ^ k)) where
  toFun i := ⟨bitRev k i.val, bitRev_lt k i.val⟩
  invFun i := ⟨bitRev k i.val, bitRev_lt k i.val⟩
  left_inv i := Fin.ext (bitRev_involutive i.isLt)
  right_inv i := Fin.ext (bitRev_involutive i.isLt)

/-- The block bit-reversal function on `2 ^ (L + r)` keys: `2 ^ L` blocks of size `2 ^ r`,
with blocks permuted by `bitRev L` (`main.tex:549`). -/
def blockBitRevFun (L r x : ℕ) : ℕ :=
  bitRev L (x / 2 ^ r) * 2 ^ r + x % 2 ^ r

private theorem div_mul_add_right {a b m : ℕ} (hm : 0 < m) (hb : b < m) :
    (a * m + b) / m = a := by
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, add_zero]

private theorem mod_mul_add_right {a b m : ℕ} (hb : b < m) :
    (a * m + b) % m = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem list_eq_of_perm_of_pairwise_le {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) (h1 : l₁.Pairwise (· ≤ ·)) (h2 : l₂.Pairwise (· ≤ ·)) :
    l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h12 h21 => le_antisymm h12 h21) h1 h2

theorem blockBitRevFun_lt {L r x : ℕ} (_hx : x < 2 ^ (L + r)) :
    blockBitRevFun L r x < 2 ^ (L + r) := by
  unfold blockBitRevFun
  have h1 : bitRev L (x / 2 ^ r) < 2 ^ L := bitRev_lt L _
  have h2 : x % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
  rw [pow_add]
  have : (bitRev L (x / 2 ^ r) + 1) * 2 ^ r ≤ 2 ^ L * 2 ^ r := Nat.mul_le_mul_right _ h1
  linarith

theorem blockBitRevFun_involutive {L r x : ℕ} (hx : x < 2 ^ (L + r)) :
    blockBitRevFun L r (blockBitRevFun L r x) = x := by
  have hpow : 0 < 2 ^ r := by positivity
  have hq : x / 2 ^ r < 2 ^ L := by
    rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact hx
  have hrem : x % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpow
  have hdiv : blockBitRevFun L r x / 2 ^ r = bitRev L (x / 2 ^ r) :=
    div_mul_add_right hpow hrem
  have hmod : blockBitRevFun L r x % 2 ^ r = x % 2 ^ r :=
    mod_mul_add_right hrem
  rw [show blockBitRevFun L r (blockBitRevFun L r x) =
      bitRev L (blockBitRevFun L r x / 2 ^ r) * 2 ^ r + blockBitRevFun L r x % 2 ^ r from rfl,
    hdiv, hmod, bitRev_involutive hq, Nat.mul_comm, Nat.div_add_mod]

/-- The block bit-reversal permutation on `Fin (2 ^ (L + r))`. -/
def blockBitReversalPerm (L r : ℕ) : Equiv.Perm (Fin (2 ^ (L + r))) where
  toFun i := ⟨blockBitRevFun L r i.val, blockBitRevFun_lt i.isLt⟩
  invFun i := ⟨blockBitRevFun L r i.val, blockBitRevFun_lt i.isLt⟩
  left_inv i := Fin.ext (blockBitRevFun_involutive i.isLt)
  right_inv i := Fin.ext (blockBitRevFun_involutive i.isLt)

private def completeTree {α : Type*} : (d : ℕ) → (Fin (2 ^ d) → α) → StaticTree α
  | 0, f => .leaf (f ⟨0, by norm_num⟩)
  | d + 1, f =>
      .node
        (completeTree d fun i => f ⟨i.val, by rw [pow_succ]; omega⟩)
        (completeTree d fun i => f ⟨i.val + 2 ^ d, by rw [pow_succ]; omega⟩)

private theorem balancedStaticTreeAux_ofFn_pow {α : Type*} (d : ℕ) (f : Fin (2 ^ d) → α)
    (h : List.ofFn f ≠ []) :
    balancedStaticTreeAux (List.ofFn f) h = completeTree d f := by
  induction d with
  | zero =>
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, balancedStaticTreeAux_singleton,
      completeTree]
    rfl
  | succ d ih =>
    have hlen : (List.ofFn f).length = 2 ^ (d + 1) := List.length_ofFn
    have h2 : 2 ≤ (List.ofFn f).length := by
      rw [hlen, pow_succ]; have := Nat.one_le_two_pow (n := d); omega
    obtain ⟨h1, h2', hnode⟩ := balancedStaticTreeAux_eq_node h h2
    rw [hnode, completeTree]
    have hm : (List.ofFn f).length / 2 = 2 ^ d := by rw [hlen, pow_succ]; omega
    have htake : (List.ofFn f).take ((List.ofFn f).length / 2) =
        List.ofFn (fun i : Fin (2 ^ d) => f ⟨i.val, by rw [pow_succ]; omega⟩) := by
      rw [hm]
      refine List.ext_getElem (by
        simp only [List.length_take, List.length_ofFn, inf_eq_left]; rw [pow_succ]; omega) ?_
      intro i hi1 hi2
      simp [List.getElem_take, List.getElem_ofFn]
    have hdrop : (List.ofFn f).drop ((List.ofFn f).length / 2) =
        List.ofFn (fun i : Fin (2 ^ d) => f ⟨i.val + 2 ^ d, by rw [pow_succ]; omega⟩) := by
      rw [hm]
      refine List.ext_getElem (by
        simp only [List.length_drop, List.length_ofFn]; rw [pow_succ]; omega) ?_
      intro i hi1 hi2
      simp [List.getElem_drop, List.getElem_ofFn, Nat.add_comm]
    have hne_l :
        List.ofFn (fun i : Fin (2 ^ d) => f ⟨i.val, by rw [pow_succ]; omega⟩) ≠ [] := by
      intro he; have := congrArg List.length he; simp at this
    have hne_r : List.ofFn
        (fun i : Fin (2 ^ d) => f ⟨i.val + 2 ^ d, by rw [pow_succ]; omega⟩) ≠ [] := by
      intro he; have := congrArg List.length he; simp at this
    have hcongr_aux : ∀ (l₁ l₂ : List α) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []), l₁ = l₂ →
        balancedStaticTreeAux l₁ hl₁ = balancedStaticTreeAux l₂ hl₂ := by
      rintro l₁ _ hl₁ hl₂ rfl; rfl
    rw [hcongr_aux _ _ _ hne_l htake, hcongr_aux _ _ _ hne_r hdrop, ih, ih]

private def altBlocks : ℕ → ℕ → Bool → List Bool
  | 0, _, _ => []
  | m + 1, b, c => List.replicate b c ++ altBlocks m b (!c)

private theorem switches_replicate_append (b : ℕ) (hb : 1 ≤ b) (c : Bool) (rest : List Bool) :
    switches (List.replicate b c ++ rest) =
      match rest with
      | [] => 0
      | d :: _ => (if c ≠ d then 1 else 0) + switches rest := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => cases rest <;> simp
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, switches_cons_cons, ne_eq,
        not_true_eq_false, ↓reduceIte, zero_add]
      exact ih (by omega)

private theorem switches_altBlocks (m b : ℕ) (hb : 1 ≤ b) (c : Bool) :
    switches (altBlocks (m + 1) b c) = m := by
  induction m generalizing c with
  | zero =>
    rw [altBlocks, altBlocks, switches_replicate_append b hb]
  | succ m ih =>
    cases b with
    | zero => omega
    | succ b' =>
      have hne_c : c ≠ !c := by cases c <;> decide
      have heq : altBlocks (m + 1) (b' + 1) (!c) =
          (!c) :: (List.replicate b' (!c) ++ altBlocks m (b' + 1) (!(!c))) := by
        simp [altBlocks, List.replicate_succ]
      rw [altBlocks, switches_replicate_append (b' + 1) (by omega)]
      conv_lhs => rw [heq]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h => (h hne_c).elim, ← heq, ih (!c)]
      omega

private theorem runLengthsAux_replicate_append (b : ℕ) (c : Bool) (cnt : ℕ) (rest : List Bool) :
    runLengthsAux c cnt (List.replicate b c ++ rest) = runLengthsAux c (cnt + b) rest := by
  induction b generalizing cnt with
  | zero => simp
  | succ b ih =>
    simp only [List.replicate_succ, List.cons_append, runLengthsAux_cons, ↓reduceIte]
    rw [ih]; congr 1; omega

private theorem runLengths_altBlocks (m b : ℕ) (hb : 1 ≤ b) (c : Bool) :
    runLengths (altBlocks (m + 1) b c) = List.replicate (m + 1) b := by
  have haux : ∀ m c, runLengthsAux c 1 (List.replicate (b - 1) c ++ altBlocks m b (!c)) =
      List.replicate (m + 1) b := by
    intro m
    induction m with
    | zero =>
      intro c
      rw [altBlocks, runLengthsAux_replicate_append, runLengthsAux_nil]
      simp; omega
    | succ m ih =>
      intro c
      rw [runLengthsAux_replicate_append]
      simp only [altBlocks]
      cases b with
      | zero => omega
      | succ b' =>
        simp only [Nat.add_sub_cancel, List.replicate_succ, List.cons_append, runLengthsAux_cons]
        have hne : (!c) ≠ c := by cases c <;> decide
        simp only [hne, ↓reduceIte]
        rw [show 1 + b' = b' + 1 by omega]
        congr 1
        simpa [List.replicate_succ] using ih (!c)
  cases b with
  | zero => omega
  | succ b' =>
    simpa [altBlocks, runLengths_cons, List.replicate_succ, Nat.add_sub_cancel] using haux m c

private theorem libCost_altBlocks (m b : ℕ) (hb : 1 ≤ b) (c : Bool) :
    libCost (altBlocks (m + 1) b c) = ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((b : ℝ) + 1) := by
  rw [libCost_of_runLengths (runLengths_altBlocks m b hb c)]
  simp

private theorem leaves_completeTree {α : Type*} (d : ℕ) (g : Fin (2 ^ d) → α) :
    (completeTree d g).leaves = List.ofFn g := by
  rw [← balancedStaticTreeAux_ofFn_pow d g (by
    intro h; have := congrArg List.length h; simp at this)]
  exact leaves_balancedStaticTreeAux _ _

private theorem ibTree_completeTree_strictMono {N : ℕ} (d : ℕ) (f : Fin (2 ^ d) → Fin N)
    (hf : StrictMono f) :
    ibTree (completeTree d f) = 2 ^ d - 1 := by
  induction d with
  | zero => simp [completeTree]
  | succ d ih =>
    simp only [completeTree, ibTree_node]
    set fl : Fin (2 ^ d) → Fin N := fun i => f ⟨i.val, by rw [pow_succ]; omega⟩
    set fr : Fin (2 ^ d) → Fin N := fun i => f ⟨i.val + 2 ^ d, by rw [pow_succ]; omega⟩
    have hfl : StrictMono fl := fun i j hij => hf hij
    have hfr : StrictMono fr := fun i j hij => hf (by change i.val + 2 ^ d < j.val + 2 ^ d; omega)
    have hsort : ((completeTree d fl).leafSet ∪ (completeTree d fr).leafSet).sort (· ≤ ·) =
        List.ofFn f := by
      have hset : (completeTree d fl).leafSet ∪ (completeTree d fr).leafSet =
          (List.ofFn f).toFinset := by
        ext x
        simp only [Finset.mem_union, StaticTree.mem_leafSet, leaves_completeTree, List.mem_toFinset,
          List.mem_ofFn]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · exact ⟨⟨i.val, by rw [pow_succ]; omega⟩, rfl⟩
          · exact ⟨⟨i.val + 2 ^ d, by rw [pow_succ]; omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          by_cases hi : i.val < 2 ^ d
          · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
          · exact Or.inr ⟨⟨i.val - 2 ^ d, by rw [pow_succ] at i; omega⟩,
              congrArg f (Fin.ext (by dsimp; omega))⟩
      rw [hset]
      refine list_eq_of_perm_of_pairwise_le ?_ (Finset.pairwise_sort _ _)
        (List.pairwise_ofFn.mpr fun i j hij => (hf hij).le)
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (List.nodup_ofFn.mpr hf.injective)).mpr ?_
      intro x; simp
    have hlabels : vertexLabels (completeTree d fl) (completeTree d fr) =
        altBlocks 2 (2 ^ d) true := by
      rw [vertexLabels_eq_map_of_sort hsort]
      have hmem_l : ∀ i : Fin (2 ^ (d + 1)),
          decide (f i ∈ (completeTree d fl).leafSet) = decide (i.val < 2 ^ d) := by
        intro i
        simp only [StaticTree.mem_leafSet, leaves_completeTree, List.mem_ofFn]
        by_cases hi : i.val < 2 ^ d
        · simp only [hi, decide_true]; exact decide_eq_true ⟨⟨i.val, hi⟩, rfl⟩
        · simp only [hi, decide_false]
          refine decide_eq_false ?_
          rintro ⟨j, hj⟩
          have : j.val = i.val := congrArg Fin.val (hf.injective hj)
          omega
      rw [List.map_ofFn]
      have hfun : (fun k => decide (k ∈ (completeTree d fl).leafSet)) ∘ f =
          fun i : Fin (2 ^ (d + 1)) => decide (i.val < 2 ^ d) := funext hmem_l
      rw [hfun]
      refine List.ext_getElem (by simp [altBlocks, pow_succ]; omega) ?_
      intro i h1 h2
      simp only [List.getElem_ofFn, altBlocks, List.append_nil, Bool.not_true]
      by_cases hi : i < 2 ^ d
      · rw [List.getElem_append_left (by simp; omega)]; simp [hi]
      · rw [List.getElem_append_right (by simp; omega)]; simp [hi]
    have hv : ibVertex (completeTree d fl) (completeTree d fr) = 1 := by
      rw [ibVertex_eq_of_labels hlabels]
      exact switches_altBlocks 1 (2 ^ d) Nat.one_le_two_pow true
    rw [hv, ih fl hfl, ih fr hfr, pow_succ]
    have := Nat.one_le_two_pow (n := d)
    omega

private theorem length_altBlocks (m b : ℕ) (c : Bool) : (altBlocks m b c).length = m * b := by
  induction m generalizing c with
  | zero => simp [altBlocks]
  | succ m ihm => simp [altBlocks, ihm]; ring

private theorem getElem_altBlocks (m b : ℕ) (hb : 0 < b) (c : Bool) (i : ℕ)
    (hi : i < (altBlocks m b c).length) :
    (altBlocks m b c)[i]'hi = if (i / b) % 2 = 0 then c else !c := by
  induction m generalizing c i with
  | zero => simp [altBlocks] at hi
  | succ m ihm =>
    simp only [altBlocks]
    by_cases hib : i < b
    · rw [List.getElem_append_left (by simp; omega)]
      simp [Nat.div_eq_of_lt hib]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      rw [ihm (!c) (i - b) (by
        rw [length_altBlocks]; rw [length_altBlocks] at hi; simp [Nat.succ_mul] at hi; omega)]
      have hdiv : i / b = (i - b) / b + 1 := by
        have h1 : i = (i - b) + b := by omega
        conv_lhs => rw [h1]
        exact Nat.add_div_right _ hb
      rw [hdiv]
      by_cases hmod : ((i - b) / b) % 2 = 0
      · have : ((i - b) / b + 1) % 2 = 1 := by omega
        simp [hmod, this]
      · have : ((i - b) / b + 1) % 2 = 0 := by omega
        simp [hmod, this]

private theorem blockBitRev_bit_equiv {L s prefixVal : ℕ} (hsL : s + 1 ≤ L)
    (hpre : prefixVal < 2 ^ (L - (s + 1))) {b : ℕ} (hb : b < 2 ^ L) :
    b / 2 ^ (s + 1) = prefixVal ↔
      bitRev L b % 2 ^ (L - (s + 1)) = bitRev (L - (s + 1)) prefixVal := by
  set d := L - (s + 1)
  set c := bitRev d prefixVal
  have hc_lt : c < 2 ^ d := bitRev_lt d prefixVal
  constructor
  · intro hdiv
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hjd : j < d
    · simp only [hjd, decide_true, Bool.true_and]
      rw [bitRev_testBit, bitRev_testBit]
      have hjL : j < L := by omega
      simp only [hjL, hjd, ↓reduceIte]
      rw [← hdiv, Nat.testBit_div_two_pow]
      congr 1; omega
    · simp only [hjd, decide_false, Bool.false_and]; symm
      exact Nat.testBit_lt_two_pow
        (hc_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · intro hmod
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_div_two_pow]
    by_cases hjd : j < d
    · have hj1 : d - 1 - j < d := by omega
      have htb := congrArg (fun n => n.testBit (d - 1 - j)) hmod
      rw [Nat.testBit_mod_two_pow] at htb
      simp only [hj1, decide_true, Bool.true_and] at htb
      rw [bitRev_testBit, bitRev_testBit] at htb
      have hjL : d - 1 - j < L := by omega
      simp only [hjL, hj1, ↓reduceIte] at htb
      rwa [show L - 1 - (d - 1 - j) = j + (s + 1) by omega,
        show d - 1 - (d - 1 - j) = j by omega] at htb
    · have hb_hi : b.testBit (j + (s + 1)) = false :=
        Nat.testBit_lt_two_pow
          (hb.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hp_hi : prefixVal.testBit j = false :=
        Nat.testBit_lt_two_pow
          (hpre.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hb_hi, hp_hi]

private theorem blockBitRev_bit_parity {L s : ℕ} (hsL : s + 1 ≤ L) {b : ℕ} :
    (b / 2 ^ s) % 2 = ((bitRev L b) / 2 ^ (L - (s + 1))) % 2 := by
  set d := L - (s + 1)
  have htb : decide ((b / 2 ^ s) % 2 = 1) = decide (((bitRev L b) / 2 ^ d) % 2 = 1) := by
    have h1 : (b / 2 ^ s).testBit 0 = decide ((b / 2 ^ s) % 2 = 1) := by
      simp [Nat.testBit_zero]
    have h2 : (bitRev L b / 2 ^ d).testBit 0 = decide ((bitRev L b / 2 ^ d) % 2 = 1) := by
      simp [Nat.testBit_zero]
    rw [← h1, ← h2, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, zero_add, zero_add,
      bitRev_testBit]
    have hdL : d < L := by omega
    simp only [hdL, ↓reduceIte]
    congr 1; omega
  have hlt1 : (b / 2 ^ s) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hlt2 : (bitRev L b / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h1 : (b / 2 ^ s) % 2 = 1 <;> by_cases h2 : (bitRev L b / 2 ^ d) % 2 = 1 <;>
    simp_all

private theorem blockBitRev_vertex_labels (L r s prefixVal : ℕ) (hsL : s + 1 ≤ L)
    (hpre : prefixVal < 2 ^ (L - (s + 1)))
    (fl : Fin (2 ^ (s + r)) → Fin (2 ^ (L + r)))
    (fr : Fin (2 ^ (s + r)) → Fin (2 ^ (L + r)))
    (hfl_val : ∀ i, (fl i).val = blockBitRevFun L r (2 * prefixVal * 2 ^ (s + r) + i.val))
    (hfr_val : ∀ i, (fr i).val = blockBitRevFun L r ((2 * prefixVal + 1) * 2 ^ (s + r) + i.val)) :
    vertexLabels (completeTree (s + r) fl) (completeTree (s + r) fr) =
      altBlocks (2 ^ (s + 1)) (2 ^ r) true := by
  set d := L - (s + 1)
  have hpreL : 2 * prefixVal < 2 ^ (L - s) := by
    rw [show L - s = d + 1 by omega, pow_succ]; omega
  have hpreR : 2 * prefixVal + 1 < 2 ^ (L - s) := by
    rw [show L - s = d + 1 by omega, pow_succ]; omega
  set c := bitRev d prefixVal
  have hc_lt : c < 2 ^ d := bitRev_lt d prefixVal
  let sortedKeys : List (Fin (2 ^ (L + r))) :=
    List.ofFn fun idx : Fin (2 ^ (s + 1 + r)) =>
      ⟨(c + (idx.val / 2 ^ r) * 2 ^ d) * 2 ^ r + idx.val % 2 ^ r, by
        have hpow : 0 < 2 ^ r := by positivity
        have hq : idx.val / 2 ^ r < 2 ^ (s + 1) := by
          rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact idx.isLt
        have hrem : idx.val % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpow
        have h1 : c + (idx.val / 2 ^ r) * 2 ^ d < 2 ^ L := by
          have h2 : (idx.val / 2 ^ r + 1) * 2 ^ d ≤ 2 ^ (s + 1) * 2 ^ d :=
            Nat.mul_le_mul_right _ hq
          have h3 : 2 ^ (s + 1) * 2 ^ d = 2 ^ L := by rw [← pow_add]; congr 1; omega
          linarith
        have h4 : (c + (idx.val / 2 ^ r) * 2 ^ d + 1) * 2 ^ r ≤ 2 ^ L * 2 ^ r :=
          Nat.mul_le_mul_right _ h1
        have hpow_eq : 2 ^ (L + r) = 2 ^ L * 2 ^ r := pow_add 2 L r
        linarith⟩
  have hsorted_len : sortedKeys.length = 2 ^ (s + 1 + r) := List.length_ofFn
  have hsorted_strict : sortedKeys.Pairwise (· < ·) := by
    refine List.pairwise_ofFn.mpr fun i j hij => ?_
    change (c + (i.val / 2 ^ r) * 2 ^ d) * 2 ^ r + i.val % 2 ^ r <
      (c + (j.val / 2 ^ r) * 2 ^ d) * 2 ^ r + j.val % 2 ^ r
    have hpow : 0 < 2 ^ r := by positivity
    by_cases hq : i.val / 2 ^ r = j.val / 2 ^ r
    · rw [hq]
      have hi := Nat.div_add_mod i.val (2 ^ r)
      have hj := Nat.div_add_mod j.val (2 ^ r)
      have : i.val < j.val := hij
      rw [hq] at hi
      exact Nat.add_lt_add_left (by omega) _
    · have hqlt : i.val / 2 ^ r < j.val / 2 ^ r :=
        lt_of_le_of_ne (Nat.div_le_div_right (le_of_lt hij)) hq
      have hrem : i.val % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpow
      have hmul : (c + i.val / 2 ^ r * 2 ^ d + 1) * 2 ^ r ≤
          (c + j.val / 2 ^ r * 2 ^ d) * 2 ^ r := by
        refine Nat.mul_le_mul_right _ ?_
        have : (i.val / 2 ^ r + 1) * 2 ^ d ≤ j.val / 2 ^ r * 2 ^ d :=
          Nat.mul_le_mul_right _ hqlt
        have hd_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        linarith
      have hmul' : (c + i.val / 2 ^ r * 2 ^ d) * 2 ^ r + 2 ^ r ≤
          (c + j.val / 2 ^ r * 2 ^ d) * 2 ^ r := by
        have hexp : (c + i.val / 2 ^ r * 2 ^ d + 1) * 2 ^ r =
            (c + i.val / 2 ^ r * 2 ^ d) * 2 ^ r + 2 ^ r := by ring
        linarith
      omega
  have hmem_union : ∀ x : Fin (2 ^ (L + r)),
      x ∈ (completeTree (s + r) fl).leafSet ∪ (completeTree (s + r) fr).leafSet ↔
        x ∈ sortedKeys := by
    intro x
    have hpow : 0 < 2 ^ r := by positivity
    have hx_blk : x.val / 2 ^ r < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact x.isLt
    set y := bitRev L (x.val / 2 ^ r)
    have hy_lt : y < 2 ^ L := bitRev_lt L _
    have hy_rev : bitRev L y = x.val / 2 ^ r := bitRev_involutive hx_blk
    simp only [Finset.mem_union, StaticTree.mem_leafSet, leaves_completeTree,
      List.mem_ofFn, sortedKeys]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · have hxval : x.val = blockBitRevFun L r (2 * prefixVal * 2 ^ (s + r) + i.val) := by
          rw [← hi]; exact hfl_val i
        have hblk_eq : (2 * prefixVal * 2 ^ (s + r) + i.val) / 2 ^ r =
            2 * prefixVal * 2 ^ s + i.val / 2 ^ r := by
          rw [show 2 * prefixVal * 2 ^ (s + r) = 2 ^ r * (2 * prefixVal * 2 ^ s) by
            rw [pow_add]; ring, Nat.mul_add_div hpow]
        have hxdiv : x.val / 2 ^ r = bitRev L (2 * prefixVal * 2 ^ s + i.val / 2 ^ r) := by
          rw [hxval]; unfold blockBitRevFun
          rw [hblk_eq, div_mul_add_right hpow (Nat.mod_lt _ hpow)]
        set b := 2 * prefixVal * 2 ^ s + i.val / 2 ^ r
        have hb_lt : b < 2 ^ L := by
          have hiq : i.val / 2 ^ r < 2 ^ s := by
            rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact i.isLt
          have : (2 * prefixVal + 1) * 2 ^ s ≤ 2 ^ (L - s) * 2 ^ s :=
            Nat.mul_le_mul_right _ hpreL
          rw [← pow_add, show L - s + s = L by omega] at this
          have hexp : (2 * prefixVal + 1) * 2 ^ s = 2 * prefixVal * 2 ^ s + 2 ^ s := by ring
          omega
        have hb_div : b / 2 ^ (s + 1) = prefixVal := by
          have hiq : i.val / 2 ^ r < 2 ^ s := by
            rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact i.isLt
          have h1 : b = prefixVal * 2 ^ (s + 1) + i.val / 2 ^ r := by
            simp only [b, pow_succ]; ring
          rw [h1, div_mul_add_right (by positivity) (by rw [pow_succ]; omega)]
        have hmod_c : (x.val / 2 ^ r) % 2 ^ d = c := by
          rw [hxdiv]; exact (blockBitRev_bit_equiv hsL hpre hb_lt).mp hb_div
        set q := (x.val / 2 ^ r) / 2 ^ d
        have hq_lt : q < 2 ^ (s + 1) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show s + 1 + d = L by omega]
          exact hx_blk
        refine ⟨⟨q * 2 ^ r + x.val % 2 ^ r, ?_⟩, Fin.ext ?_⟩
        · have : (q + 1) * 2 ^ r ≤ 2 ^ (s + 1) * 2 ^ r := Nat.mul_le_mul_right _ hq_lt
          rw [← pow_add] at this; linarith [Nat.mod_lt x.val hpow]
        · dsimp only
          rw [div_mul_add_right hpow (Nat.mod_lt _ hpow),
            mod_mul_add_right (Nat.mod_lt _ hpow)]
          have h1 : c + q * 2 ^ d = x.val / 2 ^ r := by
            rw [← hmod_c]; simp only [q]; rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
          rw [h1, Nat.mul_comm, Nat.div_add_mod]
      · have hxval : x.val = blockBitRevFun L r ((2 * prefixVal + 1) * 2 ^ (s + r) + i.val) := by
          rw [← hi]; exact hfr_val i
        have hblk_eq : ((2 * prefixVal + 1) * 2 ^ (s + r) + i.val) / 2 ^ r =
            (2 * prefixVal + 1) * 2 ^ s + i.val / 2 ^ r := by
          rw [show (2 * prefixVal + 1) * 2 ^ (s + r) =
            2 ^ r * ((2 * prefixVal + 1) * 2 ^ s) by rw [pow_add]; ring, Nat.mul_add_div hpow]
        have hxdiv : x.val / 2 ^ r =
            bitRev L ((2 * prefixVal + 1) * 2 ^ s + i.val / 2 ^ r) := by
          rw [hxval]; unfold blockBitRevFun
          rw [hblk_eq, div_mul_add_right hpow (Nat.mod_lt _ hpow)]
        set b := (2 * prefixVal + 1) * 2 ^ s + i.val / 2 ^ r
        have hb_lt : b < 2 ^ L := by
          have hiq : i.val / 2 ^ r < 2 ^ s := by
            rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact i.isLt
          have : (2 * prefixVal + 1 + 1) * 2 ^ s ≤ 2 ^ (L - s) * 2 ^ s :=
            Nat.mul_le_mul_right _ hpreR
          rw [← pow_add, show L - s + s = L by omega] at this
          have hexp : (2 * prefixVal + 1 + 1) * 2 ^ s =
              (2 * prefixVal + 1) * 2 ^ s + 2 ^ s := by ring
          omega
        have hb_div : b / 2 ^ (s + 1) = prefixVal := by
          have hiq : i.val / 2 ^ r < 2 ^ s := by
            rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact i.isLt
          have h1 : b = prefixVal * 2 ^ (s + 1) + (2 ^ s + i.val / 2 ^ r) := by
            simp only [b, pow_succ]; ring
          rw [h1, div_mul_add_right (by positivity) (by rw [pow_succ]; omega)]
        have hmod_c : (x.val / 2 ^ r) % 2 ^ d = c := by
          rw [hxdiv]; exact (blockBitRev_bit_equiv hsL hpre hb_lt).mp hb_div
        set q := (x.val / 2 ^ r) / 2 ^ d
        have hq_lt : q < 2 ^ (s + 1) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show s + 1 + d = L by omega]
          exact hx_blk
        refine ⟨⟨q * 2 ^ r + x.val % 2 ^ r, ?_⟩, Fin.ext ?_⟩
        · have : (q + 1) * 2 ^ r ≤ 2 ^ (s + 1) * 2 ^ r := Nat.mul_le_mul_right _ hq_lt
          rw [← pow_add] at this; linarith [Nat.mod_lt x.val hpow]
        · dsimp only
          rw [div_mul_add_right hpow (Nat.mod_lt _ hpow),
            mod_mul_add_right (Nat.mod_lt _ hpow)]
          have h1 : c + q * 2 ^ d = x.val / 2 ^ r := by
            rw [← hmod_c]; simp only [q]; rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
          rw [h1, Nat.mul_comm, Nat.div_add_mod]
    · rintro ⟨idx, hidx⟩
      have hxval : x.val = (c + idx.val / 2 ^ r * 2 ^ d) * 2 ^ r + idx.val % 2 ^ r :=
        (congrArg Fin.val hidx).symm
      have hxdiv : x.val / 2 ^ r = c + idx.val / 2 ^ r * 2 ^ d := by
        rw [hxval, div_mul_add_right hpow (Nat.mod_lt _ hpow)]
      have hmod_c : bitRev L y % 2 ^ d = c := by
        rw [hy_rev, hxdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_lt]
      have hy_div : y / 2 ^ (s + 1) = prefixVal := (blockBitRev_bit_equiv hsL hpre hy_lt).mpr hmod_c
      have hrem_y : y % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
      have hi_lt : y % 2 ^ s * 2 ^ r + x.val % 2 ^ r < 2 ^ (s + r) := by
        have : (y % 2 ^ s + 1) * 2 ^ r ≤ 2 ^ s * 2 ^ r := Nat.mul_le_mul_right _ hrem_y
        rw [← pow_add] at this; linarith [Nat.mod_lt x.val hpow]
      have hy_split : y / 2 ^ s = 2 * prefixVal + (y / 2 ^ s) % 2 := by
        have h1 : (y / 2 ^ s) / 2 = prefixVal := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hy_div
        have h2 := Nat.div_add_mod (y / 2 ^ s) 2
        rw [h1] at h2; linarith
      by_cases heven : (y / 2 ^ s) % 2 = 0
      · refine Or.inl ⟨⟨y % 2 ^ s * 2 ^ r + x.val % 2 ^ r, hi_lt⟩, Fin.ext ?_⟩
        rw [hfl_val]; unfold blockBitRevFun
        have hrew : 2 * prefixVal * 2 ^ (s + r) + (y % 2 ^ s * 2 ^ r + x.val % 2 ^ r) =
            (2 * prefixVal * 2 ^ s + y % 2 ^ s) * 2 ^ r + x.val % 2 ^ r := by
          rw [pow_add]; ring
        have hy_eq : 2 * prefixVal * 2 ^ s + y % 2 ^ s = y := by
          have h3 := Nat.div_add_mod y (2 ^ s)
          rw [Nat.mul_comm, hy_split, heven, add_zero] at h3; exact h3
        rw [hrew, hy_eq, div_mul_add_right hpow (Nat.mod_lt _ hpow),
          mod_mul_add_right (Nat.mod_lt _ hpow), hy_rev, Nat.mul_comm, Nat.div_add_mod]
      · have hodd : (y / 2 ^ s) % 2 = 1 := by
          have := Nat.mod_lt (y / 2 ^ s) (by norm_num : 0 < 2); omega
        refine Or.inr ⟨⟨y % 2 ^ s * 2 ^ r + x.val % 2 ^ r, hi_lt⟩, Fin.ext ?_⟩
        rw [hfr_val]; unfold blockBitRevFun
        have hrew : (2 * prefixVal + 1) * 2 ^ (s + r) + (y % 2 ^ s * 2 ^ r + x.val % 2 ^ r) =
            ((2 * prefixVal + 1) * 2 ^ s + y % 2 ^ s) * 2 ^ r + x.val % 2 ^ r := by
          rw [pow_add]; ring
        have hy_eq : (2 * prefixVal + 1) * 2 ^ s + y % 2 ^ s = y := by
          have h3 := Nat.div_add_mod y (2 ^ s)
          rw [Nat.mul_comm, hy_split, hodd] at h3; exact h3
        rw [hrew, hy_eq, div_mul_add_right hpow (Nat.mod_lt _ hpow),
          mod_mul_add_right (Nat.mod_lt _ hpow), hy_rev, Nat.mul_comm, Nat.div_add_mod]
  have hsort : ((completeTree (s + r) fl).leafSet ∪ (completeTree (s + r) fr).leafSet).sort
      (· ≤ ·) = sortedKeys := by
    refine list_eq_of_perm_of_pairwise_le ?_ (Finset.pairwise_sort _ _)
      (hsorted_strict.imp le_of_lt)
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (hsorted_strict.imp ne_of_lt)).mpr ?_
    intro x; rw [Finset.mem_sort, hmem_union]
  have hmem_fl : ∀ idx : Fin (2 ^ (s + 1 + r)),
      decide (sortedKeys[idx.val]'(idx.isLt.trans_eq hsorted_len.symm) ∈
          (completeTree (s + r) fl).leafSet) =
        decide ((idx.val / 2 ^ r) % 2 = 0) := by
    intro idx
    have hpow : 0 < 2 ^ r := by positivity
    set x : Fin (2 ^ (L + r)) := sortedKeys[idx.val]'(idx.isLt.trans_eq hsorted_len.symm)
    have hxdiv : x.val / 2 ^ r = c + idx.val / 2 ^ r * 2 ^ d := by
      simp only [x, sortedKeys, List.getElem_ofFn]
      exact div_mul_add_right hpow (Nat.mod_lt _ hpow)
    have hx_blk : x.val / 2 ^ r < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact x.isLt
    set y := bitRev L (x.val / 2 ^ r)
    have hy_lt : y < 2 ^ L := bitRev_lt L _
    have hy_rev : bitRev L y = x.val / 2 ^ r := bitRev_involutive hx_blk
    have hpar : (y / 2 ^ s) % 2 = (idx.val / 2 ^ r) % 2 := by
      have := blockBitRev_bit_parity hsL (b := y)
      rw [hy_rev, hxdiv, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hc_lt, zero_add] at this
      exact this
    have hmod_c : bitRev L y % 2 ^ d = c := by
      rw [hy_rev, hxdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_lt]
    have hy_div : y / 2 ^ (s + 1) = prefixVal := (blockBitRev_bit_equiv hsL hpre hy_lt).mpr hmod_c
    have hy_split : y / 2 ^ s = 2 * prefixVal + (y / 2 ^ s) % 2 := by
      have h1 : (y / 2 ^ s) / 2 = prefixVal := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hy_div
      have h2 := Nat.div_add_mod (y / 2 ^ s) 2
      rw [h1] at h2; linarith
    simp only [StaticTree.mem_leafSet, leaves_completeTree, List.mem_ofFn]
    by_cases heven : (idx.val / 2 ^ r) % 2 = 0
    · simp only [heven, decide_true]
      refine decide_eq_true ?_
      have hrem_y : y % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
      have hi_lt : y % 2 ^ s * 2 ^ r + x.val % 2 ^ r < 2 ^ (s + r) := by
        have : (y % 2 ^ s + 1) * 2 ^ r ≤ 2 ^ s * 2 ^ r := Nat.mul_le_mul_right _ hrem_y
        rw [← pow_add] at this; linarith [Nat.mod_lt x.val hpow]
      refine ⟨⟨y % 2 ^ s * 2 ^ r + x.val % 2 ^ r, hi_lt⟩, Fin.ext ?_⟩
      rw [hfl_val]; unfold blockBitRevFun
      have hrew : 2 * prefixVal * 2 ^ (s + r) + (y % 2 ^ s * 2 ^ r + x.val % 2 ^ r) =
          (2 * prefixVal * 2 ^ s + y % 2 ^ s) * 2 ^ r + x.val % 2 ^ r := by
        rw [pow_add]; ring
      have hy_eq : 2 * prefixVal * 2 ^ s + y % 2 ^ s = y := by
        have h3 := Nat.div_add_mod y (2 ^ s)
        rw [Nat.mul_comm, hy_split, hpar, heven, add_zero] at h3; exact h3
      rw [hrew, hy_eq, div_mul_add_right hpow (Nat.mod_lt _ hpow),
        mod_mul_add_right (Nat.mod_lt _ hpow), hy_rev, Nat.mul_comm, Nat.div_add_mod]
    · simp only [heven, decide_false]
      refine decide_eq_false ?_
      rintro ⟨i, hi⟩
      have hxval' : x.val = blockBitRevFun L r (2 * prefixVal * 2 ^ (s + r) + i.val) := by
        rw [← hi]; exact hfl_val i
      have hblk_eq : (2 * prefixVal * 2 ^ (s + r) + i.val) / 2 ^ r =
          2 * prefixVal * 2 ^ s + i.val / 2 ^ r := by
        rw [show 2 * prefixVal * 2 ^ (s + r) = 2 ^ r * (2 * prefixVal * 2 ^ s) by
          rw [pow_add]; ring, Nat.mul_add_div hpow]
      have hxdiv' : x.val / 2 ^ r = bitRev L (2 * prefixVal * 2 ^ s + i.val / 2 ^ r) := by
        rw [hxval']; unfold blockBitRevFun
        rw [hblk_eq, div_mul_add_right hpow (Nat.mod_lt _ hpow)]
      have hb_lt : 2 * prefixVal * 2 ^ s + i.val / 2 ^ r < 2 ^ L := by
        have hiq : i.val / 2 ^ r < 2 ^ s := by
          rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact i.isLt
        have : (2 * prefixVal + 1) * 2 ^ s ≤ 2 ^ (L - s) * 2 ^ s :=
          Nat.mul_le_mul_right _ hpreL
        rw [← pow_add, show L - s + s = L by omega] at this
        have hexp : (2 * prefixVal + 1) * 2 ^ s = 2 * prefixVal * 2 ^ s + 2 ^ s := by ring
        omega
      have hy_eq : y = 2 * prefixVal * 2 ^ s + i.val / 2 ^ r := by
        simp only [y, hxdiv']; exact bitRev_involutive hb_lt
      have hdiv_s : y / 2 ^ s = 2 * prefixVal := by
        have hiq : i.val / 2 ^ r < 2 ^ s := by
          rw [Nat.div_lt_iff_lt_mul hpow, ← pow_add]; exact i.isLt
        rw [hy_eq, div_mul_add_right (by positivity) hiq]
      rw [hdiv_s] at hpar
      simp at hpar
      exact heven hpar.symm
  rw [vertexLabels_eq_map_of_sort hsort]
  refine List.ext_getElem (by rw [List.length_map, hsorted_len, length_altBlocks, pow_add]) ?_
  intro i h1 h2
  simp only [List.getElem_map]
  rw [getElem_altBlocks (2 ^ (s + 1)) (2 ^ r) (by positivity) true i h2]
  have h1' : i < 2 ^ (s + 1 + r) := by rw [List.length_map, hsorted_len] at h1; exact h1
  have := hmem_fl ⟨i, h1'⟩
  rw [this]
  by_cases hm : (i / 2 ^ r) % 2 = 0 <;> simp [hm]

private theorem blockBitRev_subtree_bounds (L r : ℕ) :
    ∀ (s prefixVal : ℕ) (hsL : s ≤ L) (hpre : prefixVal < 2 ^ (L - s)),
      let f : Fin (2 ^ (s + r)) → Fin (2 ^ (L + r)) := fun i =>
        ⟨blockBitRevFun L r (prefixVal * 2 ^ (s + r) + i.val),
          blockBitRevFun_lt (by
            have h1 : (prefixVal + 1) * 2 ^ (s + r) ≤ 2 ^ (L - s) * 2 ^ (s + r) :=
              Nat.mul_le_mul_right _ hpre
            have h2 : 2 ^ (L - s) * 2 ^ (s + r) = 2 ^ (L + r) := by
              rw [← pow_add]; congr 1; omega
            linarith [i.isLt])⟩
      ibTree (completeTree (s + r) f) =
        s * 2 ^ s - (2 ^ s - 1) + 2 ^ s * (2 ^ r - 1) ∧
      ((s * 2 ^ s : ℕ) : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1) ≤
        libTree (completeTree (s + r) f) := by
  intro s
  induction s with
  | zero =>
    intro prefixVal _ hpre
    dsimp only
    set f : Fin (2 ^ (0 + r)) → Fin (2 ^ (L + r)) := fun i =>
      ⟨blockBitRevFun L r (prefixVal * 2 ^ (0 + r) + i.val),
        blockBitRevFun_lt (by
          have h1 : (prefixVal + 1) * 2 ^ (0 + r) ≤ 2 ^ (L - 0) * 2 ^ (0 + r) :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : 2 ^ (L - 0) * 2 ^ (0 + r) = 2 ^ (L + r) := by
            rw [← pow_add]; congr 1; omega
          linarith [i.isLt])⟩
    have hf : StrictMono f := by
      intro i j hij
      change blockBitRevFun L r (prefixVal * 2 ^ (0 + r) + i.val) <
        blockBitRevFun L r (prefixVal * 2 ^ (0 + r) + j.val)
      have hpow : 0 < 2 ^ r := by positivity
      have hi : i.val < 2 ^ r := by simpa using i.isLt
      have hj : j.val < 2 ^ r := by simpa using j.isLt
      unfold blockBitRevFun
      simp only [zero_add]
      rw [div_mul_add_right hpow hi, div_mul_add_right hpow hj,
        mod_mul_add_right hi, mod_mul_add_right hj]
      exact Nat.add_lt_add_left hij _
    have hib := ibTree_completeTree_strictMono (0 + r) f hf
    refine ⟨by simpa using hib, ?_⟩
    simp only [zero_mul, Nat.cast_zero, zero_mul]
    exact (Nat.cast_nonneg _).trans (ibTree_le_libTree _)
  | succ s ih =>
    intro prefixVal hsL hpre
    dsimp only
    set d := L - (s + 1)
    set f : Fin (2 ^ (s + 1 + r)) → Fin (2 ^ (L + r)) := fun i =>
      ⟨blockBitRevFun L r (prefixVal * 2 ^ (s + 1 + r) + i.val),
        blockBitRevFun_lt (by
          have h1 : (prefixVal + 1) * 2 ^ (s + 1 + r) ≤ 2 ^ d * 2 ^ (s + 1 + r) :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : 2 ^ d * 2 ^ (s + 1 + r) = 2 ^ (L + r) := by
            rw [← pow_add]; congr 1; omega
          linarith [i.isLt])⟩
    have hpreL : 2 * prefixVal < 2 ^ (L - s) := by
      rw [show L - s = d + 1 by omega, pow_succ, Nat.mul_comm]; omega
    have hpreR : 2 * prefixVal + 1 < 2 ^ (L - s) := by
      rw [show L - s = d + 1 by omega, pow_succ, Nat.mul_comm]; omega
    set fl : Fin (2 ^ (s + r)) → Fin (2 ^ (L + r)) := fun i =>
      ⟨blockBitRevFun L r (2 * prefixVal * 2 ^ (s + r) + i.val),
        blockBitRevFun_lt (by
          have h1 : (2 * prefixVal + 1) * 2 ^ (s + r) ≤ 2 ^ (L - s) * 2 ^ (s + r) :=
            Nat.mul_le_mul_right _ hpreL
          have h2 : 2 ^ (L - s) * 2 ^ (s + r) = 2 ^ (L + r) := by
            rw [← pow_add]; congr 1; omega
          linarith [i.isLt])⟩
    set fr : Fin (2 ^ (s + r)) → Fin (2 ^ (L + r)) := fun i =>
      ⟨blockBitRevFun L r ((2 * prefixVal + 1) * 2 ^ (s + r) + i.val),
        blockBitRevFun_lt (by
          have h1 : (2 * prefixVal + 1 + 1) * 2 ^ (s + r) ≤ 2 ^ (L - s) * 2 ^ (s + r) :=
            Nat.mul_le_mul_right _ hpreR
          have h2 : 2 ^ (L - s) * 2 ^ (s + r) = 2 ^ (L + r) := by
            rw [← pow_add]; congr 1; omega
          linarith [i.isLt])⟩
    have htree_eq : completeTree (s + 1 + r) f =
        .node (completeTree (s + r) fl) (completeTree (s + r) fr) := by
      have hne_f : List.ofFn f ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      have hne_l : List.ofFn fl ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      have hne_r : List.ofFn fr ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      rw [← balancedStaticTreeAux_ofFn_pow (s + 1 + r) f hne_f,
          ← balancedStaticTreeAux_ofFn_pow (s + r) fl hne_l,
          ← balancedStaticTreeAux_ofFn_pow (s + r) fr hne_r]
      have h2 : 2 ≤ (List.ofFn f).length := by
        rw [List.length_ofFn, show s + 1 + r = (s + r) + 1 by omega, pow_succ]
        have := Nat.one_le_two_pow (n := s + r); omega
      obtain ⟨hl1, hr1, hnode⟩ := balancedStaticTreeAux_eq_node hne_f h2
      rw [hnode]
      have hm : (List.ofFn f).length / 2 = 2 ^ (s + r) := by
        rw [List.length_ofFn, show s + 1 + r = (s + r) + 1 by omega, pow_succ]; omega
      have htake : (List.ofFn f).take ((List.ofFn f).length / 2) = List.ofFn fl := by
        rw [hm]
        refine List.ext_getElem (by
          simp [show s + 1 + r = (s + r) + 1 by omega, pow_succ]) ?_
        intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_ofFn, f, fl, Fin.mk.injEq]
        congr 1
        have : 2 ^ (s + 1 + r) = 2 * 2 ^ (s + r) := by
          rw [show s + 1 + r = (s + r) + 1 by omega, pow_succ, Nat.mul_comm]
        rw [this]; ring
      have hdrop : (List.ofFn f).drop ((List.ofFn f).length / 2) = List.ofFn fr := by
        rw [hm]
        refine List.ext_getElem (by
          simp [show s + 1 + r = (s + r) + 1 by omega, pow_succ]; omega) ?_
        intro i hi1 hi2
        simp only [List.getElem_drop, List.getElem_ofFn, f, fr, Fin.mk.injEq]
        congr 1
        have : 2 ^ (s + 1 + r) = 2 * 2 ^ (s + r) := by
          rw [show s + 1 + r = (s + r) + 1 by omega, pow_succ, Nat.mul_comm]
        rw [this]; ring
      have hcongr_aux : ∀ (l₁ l₂ : List (Fin (2 ^ (L + r)))) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
          l₁ = l₂ → balancedStaticTreeAux l₁ h₁ = balancedStaticTreeAux l₂ h₂ := by
        rintro l₁ _ h₁ h₂ rfl; rfl
      rw [hcongr_aux _ _ hl1 hne_l htake, hcongr_aux _ _ hr1 hne_r hdrop]
    rw [htree_eq]
    obtain ⟨hibL, hlibL⟩ := ih (2 * prefixVal) (by omega) hpreL
    obtain ⟨hibR, hlibR⟩ := ih (2 * prefixVal + 1) (by omega) hpreR
    have hlabels : vertexLabels (completeTree (s + r) fl) (completeTree (s + r) fr) =
        altBlocks (2 ^ (s + 1)) (2 ^ r) true :=
      blockBitRev_vertex_labels L r s prefixVal hsL hpre fl fr (fun _ => rfl) (fun _ => rfl)
    have hv_ib : ibVertex (completeTree (s + r) fl) (completeTree (s + r) fr) =
        2 ^ (s + 1) - 1 := by
      rw [ibVertex_eq_of_labels hlabels]
      have hpos : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      rw [show 2 ^ (s + 1) = (2 ^ (s + 1) - 1) + 1 by omega]
      exact switches_altBlocks (2 ^ (s + 1) - 1) (2 ^ r) Nat.one_le_two_pow true
    have hv_lib : libVertex (completeTree (s + r) fl) (completeTree (s + r) fr) =
        ((2 ^ (s + 1) : ℕ) : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1) := by
      rw [libVertex_eq_of_labels hlabels]
      have hpos : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      have h1 := libCost_altBlocks (2 ^ (s + 1) - 1) (2 ^ r) Nat.one_le_two_pow true
      rw [show 2 ^ (s + 1) - 1 + 1 = 2 ^ (s + 1) by omega] at h1
      simpa [Nat.cast_pow, Nat.cast_ofNat] using h1
    simp only [ibTree_node, libTree_node]
    refine ⟨?_, ?_⟩
    · rw [hv_ib, hibL, hibR]
      have hpow_s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hpow_r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, Nat.mul_comm]
      have hmul_s : (s + 1) * 2 ^ (s + 1) = 2 * (s * 2 ^ s) + 2 * 2 ^ s := by rw [pow_succ]; ring
      have hmul_r : 2 ^ (s + 1) * (2 ^ r - 1) = 2 * (2 ^ s * (2 ^ r - 1)) := by rw [pow_succ]; ring
      have hge1 : 2 ^ s - 1 ≤ s * 2 ^ s := by
        cases s with
        | zero => simp
        | succ s' =>
          have : 1 * 2 ^ (s' + 1) ≤ (s' + 1) * 2 ^ (s' + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
      omega
    · rw [hv_lib]
      have hmul : (((s + 1) * 2 ^ (s + 1) : ℕ) : ℝ) =
          ((2 ^ (s + 1) : ℕ) : ℝ) + ((s * 2 ^ s : ℕ) : ℝ) + ((s * 2 ^ s : ℕ) : ℝ) := by
        have : (s + 1) * 2 ^ (s + 1) = 2 ^ (s + 1) + s * 2 ^ s + s * 2 ^ s := by
          rw [pow_succ]; ring
        exact_mod_cast this
      rw [hmul, add_mul, add_mul]
      linarith

/-- Lemma `lem: regandlib` (`main.tex:542-552`): for every `k ≥ 4` (giving `n = 2 ^ k ≥ 16`),
there exists a permutation `π` of `Fin (2 ^ k)` (the block bit-reversal permutation) such that
`(1 / 12) * log₂(log₂ n) * ib(π) ≤ lib(π) ≤ 12 * log₂(log₂ n) * ib(π)`. -/
theorem lem_regandlib {k : ℕ} (hk : 4 ≤ k) :
    ∃ π : Equiv.Perm (Fin (2 ^ k)),
      (1 / 12 : ℝ) * Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) * (ib π : ℝ) ≤ lib π ∧
      lib π ≤ 12 * Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) * (ib π : ℝ) := by
  set r := Nat.log 2 k
  have hr_ge : 2 ≤ r := by
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 2 ^ 2 ≤ k)
  have hr_le_k : 2 ^ r ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hk_lt_2r : k < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hr_le_half : 2 * r ≤ k := by
    have hpow : ∀ m : ℕ, 2 ≤ m → 2 * m ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero => norm_num
          | succ m'' =>
            have h1 := ih (by omega)
            have h2 : 2 ^ (m'' + 1 + 1) = 2 * 2 ^ (m'' + 1) := by rw [pow_succ, Nat.mul_comm]
            omega
    exact (hpow r hr_ge).trans hr_le_k
  set L := k - r
  have hLr : L + r = k := by omega
  have hL_ge : k ≤ 2 * L := by omega
  have hk_le_4 : 4 ≤ L + r := by omega
  have hmain : ∀ m, m = L + r → ∃ π : Equiv.Perm (Fin (2 ^ m)),
      (1 / 12 : ℝ) * Real.logb 2 (Real.logb 2 ((2 ^ m : ℕ) : ℝ)) * (ib π : ℝ) ≤ lib π ∧
      lib π ≤ 12 * Real.logb 2 (Real.logb 2 ((2 ^ m : ℕ) : ℝ)) * (ib π : ℝ) := by
    rintro _ rfl
    refine ⟨blockBitReversalPerm L r, ?_, (thm_lib (by
      have : 2 ^ 4 ≤ 2 ^ (L + r) := Nat.pow_le_pow_right (by norm_num) hk_le_4
      omega) (blockBitReversalPerm L r)).2⟩
    have hbounds := blockBitRev_subtree_bounds L r L 0 le_rfl (by simp)
    dsimp only at hbounds
    have hn0 : 0 < 2 ^ (L + r) := by positivity
    have htree : staticTreeOfPerm hn0 (blockBitReversalPerm L r) =
        completeTree (L + r) (fun i => ⟨blockBitRevFun L r (0 * 2 ^ (L + r) + i.val),
          blockBitRevFun_lt (by simp [i.isLt])⟩) := by
      have hne : List.ofFn (blockBitReversalPerm L r) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      refine staticTreeOfPerm_eq_of_balanced hn0 (blockBitReversalPerm L r) hne ?_
      rw [balancedStaticTreeAux_ofFn_pow]
      congr 1; funext i; simp [blockBitReversalPerm]
    have hib_eq : ib (blockBitReversalPerm L r) =
        L * 2 ^ L - (2 ^ L - 1) + 2 ^ L * (2 ^ r - 1) := by
      rw [ib_eq_ibTree hn0, htree]
      exact hbounds.1
    have hlib_ge : ((L * 2 ^ L : ℕ) : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1) ≤
        lib (blockBitReversalPerm L r) := by
      rw [lib_eq_libTree hn0, htree]
      exact hbounds.2
    have hib_le_3n : ib (blockBitReversalPerm L r) ≤ 3 * 2 ^ (L + r) := by
      rw [hib_eq, pow_add]
      have hL_le : L ≤ 2 * 2 ^ r := by rw [pow_succ] at hk_lt_2r; omega
      have h1 : L * 2 ^ L ≤ (2 * 2 ^ r) * 2 ^ L := Nat.mul_le_mul_right _ hL_le
      have h2 : 2 ^ L * (2 ^ r - 1) ≤ 2 ^ L * 2 ^ r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : 2 ^ L * 2 ^ r = 2 ^ r * 2 ^ L := Nat.mul_comm _ _
      have h4 : (2 * 2 ^ r) * 2 ^ L = 2 * (2 ^ r * 2 ^ L) := by ring
      omega
    have hL2L_ge : 2 ^ (L + r) ≤ 2 * (L * 2 ^ L) := by
      rw [pow_add]
      have : 2 ^ r ≤ 2 * L := by omega
      calc 2 ^ L * 2 ^ r ≤ 2 ^ L * (2 * L) := Nat.mul_le_mul_left _ this
        _ = 2 * (L * 2 ^ L) := by ring
    have hlog2n : Real.logb 2 ((2 ^ (L + r) : ℕ) : ℝ) = ((L + r : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one]
    have hloglog_le : Real.logb 2 (Real.logb 2 ((2 ^ (L + r) : ℕ) : ℝ)) ≤ (r : ℝ) + 1 := by
      rw [hlog2n, hLr]
      have hk_r : (k : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast hk_lt_2r.le
      calc Real.logb 2 (k : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (r + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < k)) hk_r
        _ = ((r + 1 : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ = (r : ℝ) + 1 := by push_cast; ring
    have hlog_block : (r : ℝ) ≤ Real.logb 2 ((2 ^ r : ℝ) + 1) := by
      calc (r : ℝ) = Real.logb 2 ((2 : ℝ) ^ r) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 ((2 ^ r : ℝ) + 1) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hloglog_le_frac : Real.logb 2 (Real.logb 2 ((2 ^ (L + r) : ℕ) : ℝ)) ≤
        (3 / 2 : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1) := by
      have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
      linarith
    have hib_r : (ib (blockBitReversalPerm L r) : ℝ) ≤ 3 * ((2 ^ (L + r) : ℕ) : ℝ) := by
      exact_mod_cast hib_le_3n
    have hL2L_r : ((2 ^ (L + r) : ℕ) : ℝ) ≤ 2 * ((L * 2 ^ L : ℕ) : ℝ) := by
      exact_mod_cast hL2L_ge
    have hlog_block_nonneg : 0 ≤ Real.logb 2 ((2 ^ r : ℝ) + 1) := by
      have hr_real : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
      linarith
    have hloglog_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 ((2 ^ (L + r) : ℕ) : ℝ)) := by
      rw [hlog2n, hLr]
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ k))
    calc (1 / 12 : ℝ) * Real.logb 2 (Real.logb 2 ((2 ^ (L + r) : ℕ) : ℝ)) *
          (ib (blockBitReversalPerm L r) : ℝ)
        ≤ (1 / 12 : ℝ) * ((3 / 2 : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1)) *
            (3 * ((2 ^ (L + r) : ℕ) : ℝ)) := by
          have h1 : (1 / 12 : ℝ) * Real.logb 2 (Real.logb 2 ((2 ^ (L + r) : ℕ) : ℝ)) ≤
              (1 / 12 : ℝ) * ((3 / 2 : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hloglog_le_frac (by norm_num)
          exact mul_le_mul h1 hib_r (Nat.cast_nonneg _) (by positivity)
      _ ≤ (1 / 12 : ℝ) * ((3 / 2 : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1)) *
            (3 * (2 * ((L * 2 ^ L : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (3 / 4 : ℝ) * (((L * 2 ^ L : ℕ) : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1)) := by ring
      _ ≤ ((L * 2 ^ L : ℕ) : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1) := by
          have : 0 ≤ ((L * 2 ^ L : ℕ) : ℝ) * Real.logb 2 ((2 ^ r : ℝ) + 1) := by positivity
          linarith
      _ ≤ lib (blockBitReversalPerm L r) := hlib_ge
  exact hmain k hLr.symm

end Papers.arxiv_2110_11836
