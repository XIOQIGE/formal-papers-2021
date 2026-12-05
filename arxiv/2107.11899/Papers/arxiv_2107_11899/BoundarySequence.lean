module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron M. Adin, Yuval Roichman, "On characters
   of wreath products", arXiv:2107.11899, https://arxiv.org/abs/2107.11899, DOI:
   https://doi.org/10.5070/c62257894. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CorePartition
public import TauCeti.Combinatorics.Young.RimHook

import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Boundary Sequences, Anchors, and Rim-Hook Peelings

This module formalizes the $0/1$ boundary-sequence encoding of Young diagrams, anchor positions,
and rim-hook peelings via boundary swaps from Section 2.2 of Adin and Roichman, *On characters of
wreath products*.

## Main declarations

- `Papers.arxiv_2107_11899.paddedBoundarySeq`, `Papers.arxiv_2107_11899.boundarySeq`,
  `Papers.arxiv_2107_11899.ofBoundarySeq`, `Papers.arxiv_2107_11899.stripBoundarySeq`:
  canonical $0/1$ boundary words (`true` = east, `false` = north), $k$-padded boundary sequences,
  diagram reconstruction, and leading/trailing normalization.
- `Papers.arxiv_2107_11899.getElem_paddedBoundarySeq_betaNumber`,
  `Papers.arxiv_2107_11899.count_true_take_betaNumber`,
  `Papers.arxiv_2107_11899.count_false_take_betaNumber`:
  row-to-zero correspondence identifying row $i$ with `false` at position $\beta_i(\lambda, k)$.
- `Papers.arxiv_2107_11899.boundaryBalance`, `Papers.arxiv_2107_11899.anchorIndex`,
  `Papers.arxiv_2107_11899.existsUnique_boundaryBalance_eq_zero`,
  `Papers.arxiv_2107_11899.anchorIndex_replicate_append_replicate`:
  prefix-`true` minus suffix-`false` balance $m_i$ and unique anchor position.
- `Papers.arxiv_2107_11899.IsBoundaryPeelingStep`,
  `Papers.arxiv_2107_11899.IsPaddedBoundaryPeelingStep`,
  `Papers.arxiv_2107_11899.isBoundaryPeelingStep_iff_isRimHook`,
  `Papers.arxiv_2107_11899.rimHookHeight_eq_count_false_between`,
  `Papers.arxiv_2107_11899.rowLen_peeling_eq`:
  equivalence between boundary swaps and rim-hook removals, intermediate-zero height formula,
  and cyclic shift of $\beta$-numbers and row lengths.

## Source correspondence

- `main.tex` (Section 2.2 `\label{sec:peelings}` and Section 3
  `\label{obs:a}`):
  - `\label{obs:peeling}` & `\label{ex:peeling}`: `IsBoundaryPeelingStep`,
    `IsPaddedBoundaryPeelingStep`, `isBoundaryPeelingStep_iff_isRimHook`,
    `rimHookHeight_eq_count_false_between`, `example_peeling_steps`.
  - Definition 2.4, Observation 2.5, Example 2.6: `boundaryBalance`, `anchorIndex`,
    `existsUnique_boundaryBalance_eq_zero`, `anchorIndex_replicate_append_replicate`,
    `example_anchor_short`, `example_anchor_padded`.
  - `\label{obs:a}`: `getElem_paddedBoundarySeq_betaNumber`, `count_true_take_betaNumber`,
    `count_false_take_betaNumber`, `rowLen_peeling_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_11899

private theorem length_eq_count_true_add_count_false (s : List Bool) :
    s.length = s.count true + s.count false := by
  induction s with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [ih] <;> omega

/-! ### Section 1: Boundary Sequences, Padded Boundary Sequences, and Row Positions -/

/-- Recursive prefix constructing the boundary path of the bottom `m` rows (rows `k - m` through
`k - 1`) inside a bounding strip of `k` rows. Each horizontal step is `true` and each vertical
step is `false`. -/
def boundaryPrefix (lam : YoungDiagram) (k : ℕ) : ℕ → List Bool
  | 0 => []
  | m + 1 =>
    boundaryPrefix lam k m ++
      List.replicate (lam.rowLen (k - 1 - m) - lam.rowLen (k - m)) true ++ [false]

/-- Definitional equation for `boundaryPrefix` at `0`. -/
@[simp, grind =]
theorem boundaryPrefix_zero (lam : YoungDiagram) (k : ℕ) :
    boundaryPrefix lam k 0 = [] := rfl

/-- Definitional equation for `boundaryPrefix` at `m + 1`. -/
@[simp, grind =]
theorem boundaryPrefix_succ (lam : YoungDiagram) (k m : ℕ) :
    boundaryPrefix lam k (m + 1) =
      boundaryPrefix lam k m ++
        List.replicate (lam.rowLen (k - 1 - m) - lam.rowLen (k - m)) true ++ [false] := rfl

/-- The `$k$-padded boundary sequence` of a Young diagram `lam` (intended for `lam.colLen 0 ≤ k`):
the SW-to-NE boundary path with `true` for east steps and `false` for north steps, padded with
leading `false`s so that it contains exactly `k` occurrences of `false`. -/
def paddedBoundarySeq (lam : YoungDiagram) (k : ℕ) : List Bool :=
  boundaryPrefix lam k k

/-- Definitional equation for `paddedBoundarySeq`. -/
theorem paddedBoundarySeq_def (lam : YoungDiagram) (k : ℕ) :
    paddedBoundarySeq lam k = boundaryPrefix lam k k := rfl

/-- The canonical boundary sequence $\partial(\lambda)$ of a Young diagram `lam`, obtained by
padding to the exact row count `lam.colLen 0`. -/
def boundarySeq (lam : YoungDiagram) : List Bool :=
  paddedBoundarySeq lam (lam.colLen 0)

/-- Definitional equation for `boundarySeq`. -/
theorem boundarySeq_def (lam : YoungDiagram) :
    boundarySeq lam = paddedBoundarySeq lam (lam.colLen 0) := rfl

/-- The $0$-padded boundary sequence is empty. -/
@[simp, grind =]
theorem paddedBoundarySeq_zero (lam : YoungDiagram) :
    paddedBoundarySeq lam 0 = [] := rfl

/-- The boundary sequence of the empty diagram `⊥` is empty. -/
@[simp, grind =]
theorem boundarySeq_bot : boundarySeq ⊥ = [] := by
  rw [boundarySeq_def, YoungDiagram.colLen_bot, paddedBoundarySeq_zero]

private theorem count_false_boundaryPrefix (lam : YoungDiagram) (k m : ℕ) :
    (boundaryPrefix lam k m).count false = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [boundaryPrefix_succ, List.count_append, List.count_replicate, ih]

private theorem count_true_boundaryPrefix (lam : YoungDiagram) (k : ℕ) {m : ℕ} (hm : m ≤ k) :
    (boundaryPrefix lam k m).count true = lam.rowLen (k - m) - lam.rowLen k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hsub : k - (m + 1) = k - 1 - m := by omega
    have hanti1 : lam.rowLen k ≤ lam.rowLen (k - m) := lam.rowLen_anti _ _ (by omega)
    have hanti2 : lam.rowLen (k - m) ≤ lam.rowLen (k - 1 - m) := lam.rowLen_anti _ _ (by omega)
    rw [boundaryPrefix_succ, List.count_append, List.count_append, ih hm', List.count_replicate,
      hsub]
    simp only [beq_self_eq_true, ↓reduceIte, List.count_singleton]
    have hfalse : (if (false == true) = true then 1 else 0) = 0 := rfl
    rw [hfalse]
    omega

private theorem length_boundaryPrefix (lam : YoungDiagram) (k : ℕ) {m : ℕ} (hm : m ≤ k) :
    (boundaryPrefix lam k m).length = (lam.rowLen (k - m) - lam.rowLen k) + m := by
  rw [length_eq_count_true_add_count_false, count_true_boundaryPrefix lam k hm,
    count_false_boundaryPrefix]

/-- Number of `false` entries in `paddedBoundarySeq lam k` equals `k`. -/
@[simp, grind =]
theorem count_false_paddedBoundarySeq (lam : YoungDiagram) (k : ℕ) :
    (paddedBoundarySeq lam k).count false = k :=
  count_false_boundaryPrefix lam k k

/-- Number of `true` entries in `paddedBoundarySeq lam k` equals `lam.rowLen 0` when
`lam.colLen 0 ≤ k`. -/
@[simp, grind =]
theorem count_true_paddedBoundarySeq {lam : YoungDiagram} {k : ℕ} (hk : lam.colLen 0 ≤ k) :
    (paddedBoundarySeq lam k).count true = lam.rowLen 0 := by
  rw [paddedBoundarySeq_def, count_true_boundaryPrefix lam k le_rfl, Nat.sub_self,
    YoungDiagram.rowLen_eq_zero_of_colLen_le hk, Nat.sub_zero]

/-- Length of `paddedBoundarySeq lam k` equals `lam.rowLen 0 + k` when `lam.colLen 0 ≤ k`. -/
@[simp, grind =]
theorem length_paddedBoundarySeq {lam : YoungDiagram} {k : ℕ} (hk : lam.colLen 0 ≤ k) :
    (paddedBoundarySeq lam k).length = lam.rowLen 0 + k := by
  rw [paddedBoundarySeq_def, length_boundaryPrefix lam k le_rfl, Nat.sub_self,
    YoungDiagram.rowLen_eq_zero_of_colLen_le hk, Nat.sub_zero]

/-- Number of `false` entries in `boundarySeq lam` equals `lam.colLen 0`. -/
@[simp, grind =]
theorem count_false_boundarySeq (lam : YoungDiagram) :
    (boundarySeq lam).count false = lam.colLen 0 :=
  count_false_paddedBoundarySeq lam (lam.colLen 0)

/-- Number of `true` entries in `boundarySeq lam` equals `lam.rowLen 0`. -/
@[simp, grind =]
theorem count_true_boundarySeq (lam : YoungDiagram) :
    (boundarySeq lam).count true = lam.rowLen 0 :=
  count_true_paddedBoundarySeq le_rfl

/-- Length of `boundarySeq lam` equals `lam.rowLen 0 + lam.colLen 0`. -/
@[simp, grind =]
theorem length_boundarySeq (lam : YoungDiagram) :
    (boundarySeq lam).length = lam.rowLen 0 + lam.colLen 0 :=
  length_paddedBoundarySeq le_rfl

/-- Strictly increasing list of `0`-indexed positions of `false` entries in `s`. -/
def falseIndices : List Bool → List ℕ
  | [] => []
  | false :: xs => 0 :: (falseIndices xs).map (· + 1)
  | true :: xs => (falseIndices xs).map (· + 1)

/-- Definitional equations for `falseIndices`. -/
@[simp, grind =]
theorem falseIndices_nil : falseIndices [] = [] := rfl

@[simp, grind =]
theorem falseIndices_cons_false (xs : List Bool) :
    falseIndices (false :: xs) = 0 :: (falseIndices xs).map (· + 1) := rfl

@[simp, grind =]
theorem falseIndices_cons_true (xs : List Bool) :
    falseIndices (true :: xs) = (falseIndices xs).map (· + 1) := rfl

@[simp, grind =]
theorem length_falseIndices (s : List Bool) :
    (falseIndices s).length = s.count false := by
  induction s with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [ih]

theorem pairwise_lt_falseIndices (s : List Bool) :
    (falseIndices s).Pairwise (· < ·) := by
  induction s with
  | nil => simp
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [falseIndices_cons_false, List.pairwise_cons, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨fun _ _ ↦ Nat.succ_pos _, ih.map (· + 1) fun _ _ h ↦ Nat.succ_lt_succ h⟩
    | true =>
      simpa only [falseIndices_cons_true] using ih.map (· + 1) fun _ _ h ↦ Nat.succ_lt_succ h

theorem mem_falseIndices_iff {s : List Bool} {p : ℕ} :
    p ∈ falseIndices s ↔ ∃ (hp : p < s.length), s[p] = false := by
  induction s generalizing p with
  | nil => simp
  | cons b xs ih =>
    cases b <;> cases p <;>
      simp [falseIndices_cons_false, falseIndices_cons_true, ih, Nat.add_right_cancel_iff]

/-- Index positions of `false` in an appended list. -/
theorem falseIndices_append (s₁ s₂ : List Bool) :
    falseIndices (s₁ ++ s₂) = falseIndices s₁ ++ (falseIndices s₂).map (· + s₁.length) := by
  induction s₁ with
  | nil => simp
  | cons b xs ih => cases b <;> simp [ih, List.map_map, Function.comp_def, Nat.add_assoc]

/-- A constant `true` list has no `false` indices. -/
theorem falseIndices_replicate_true (n : ℕ) :
    falseIndices (List.replicate n true) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem falseIndices_boundaryPrefix (lam : YoungDiagram) (k : ℕ) {m : ℕ} (hm : m ≤ k) :
    falseIndices (boundaryPrefix lam k m) =
      (List.range m).map fun j ↦ (lam.rowLen (k - 1 - j) - lam.rowLen k) + j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hanti1 : lam.rowLen k ≤ lam.rowLen (k - m) := lam.rowLen_anti _ _ (by omega)
    have hanti2 : lam.rowLen (k - m) ≤ lam.rowLen (k - 1 - m) := lam.rowLen_anti _ _ (by omega)
    rw [boundaryPrefix_succ, falseIndices_append, falseIndices_append, ih hm',
      falseIndices_replicate_true, List.map_nil, List.append_nil, falseIndices_cons_false,
      falseIndices_nil, List.map_nil, List.map_singleton, Nat.zero_add, List.length_append,
      length_boundaryPrefix lam k hm', List.length_replicate, List.range_succ, List.map_append,
      List.map_singleton]
    congr 2; omega

/-- The `false`-indices of `paddedBoundarySeq lam k` are the $\beta$-numbers
`lam.betaNumber k (k - 1 - j)` for `j ∈ List.range k`. -/
theorem falseIndices_paddedBoundarySeq {lam : YoungDiagram} {k : ℕ} (hk : lam.colLen 0 ≤ k) :
    falseIndices (paddedBoundarySeq lam k) =
      (List.range k).map fun j ↦ lam.betaNumber k (k - 1 - j) := by
  rw [paddedBoundarySeq_def, falseIndices_boundaryPrefix lam k le_rfl]
  refine List.map_congr_left fun j hj ↦ ?_
  rw [List.mem_range] at hj
  rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_eq_zero_of_colLen_le hk]; omega

/-- **Row-to-zero position formula**: in `paddedBoundarySeq lam k` (`lam.colLen 0 ≤ k`), for every
row `i < k`, the entry at $0$-indexed position `lam.betaNumber k i = lam.rowLen i + (k - 1 - i)` is
`false` (the `i`-th row from the top corresponds to the `(k - 1 - i)`-th `false` from the left). -/
theorem getElem_paddedBoundarySeq_betaNumber {lam : YoungDiagram} {k i : ℕ} (hk : lam.colLen 0 ≤ k)
    (hi : i < k) :
    have hlt : lam.betaNumber k i < (paddedBoundarySeq lam k).length := by
      have := lam.rowLen_anti 0 i (Nat.zero_le i)
      rw [length_paddedBoundarySeq hk, YoungDiagram.betaNumber_def]; omega
    (paddedBoundarySeq lam k)[lam.betaNumber k i] = false := by
  have hmem : lam.betaNumber k i ∈ falseIndices (paddedBoundarySeq lam k) := by
    rw [falseIndices_paddedBoundarySeq hk, List.mem_map]
    exact ⟨k - 1 - i, List.mem_range.mpr (by omega), by congr 1; omega⟩
  exact (mem_falseIndices_iff.mp hmem).2

/-- In `paddedBoundarySeq lam k` (`lam.colLen 0 ≤ k`), an index
`p < (paddedBoundarySeq lam k).length` holds `false` if and only if `p = lam.betaNumber k i`
for some `i < k`. -/
theorem getElem_paddedBoundarySeq_eq_false_iff {lam : YoungDiagram} {k : ℕ} (hk : lam.colLen 0 ≤ k)
    {p : ℕ} (hp : p < (paddedBoundarySeq lam k).length) :
    (paddedBoundarySeq lam k)[p] = false ↔ ∃ i < k, p = lam.betaNumber k i := by
  have hiff : p ∈ falseIndices (paddedBoundarySeq lam k) ↔ (paddedBoundarySeq lam k)[p] = false :=
    ⟨fun h ↦ (mem_falseIndices_iff.mp h).2, fun h ↦ mem_falseIndices_iff.mpr ⟨hp, h⟩⟩
  rw [← hiff, falseIndices_paddedBoundarySeq hk, List.mem_map]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨k - 1 - j, by rw [List.mem_range] at hj; omega, h.symm⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨k - 1 - i, List.mem_range.mpr (by omega), by rw [h]; congr 1; omega⟩⟩

/-- In `paddedBoundarySeq lam k` (`lam.colLen 0 ≤ k`), an index
`p < (paddedBoundarySeq lam k).length` holds `true` if and only if `p ≠ lam.betaNumber k i`
for all `i < k`. -/
theorem getElem_paddedBoundarySeq_eq_true_iff {lam : YoungDiagram} {k : ℕ} (hk : lam.colLen 0 ≤ k)
    {p : ℕ} (hp : p < (paddedBoundarySeq lam k).length) :
    (paddedBoundarySeq lam k)[p] = true ↔ ∀ i < k, p ≠ lam.betaNumber k i := by
  have hne : (paddedBoundarySeq lam k)[p] = true ↔ ¬ (paddedBoundarySeq lam k)[p] = false := by
    cases (paddedBoundarySeq lam k)[p] <;> simp
  rw [hne, getElem_paddedBoundarySeq_eq_false_iff hk hp]; push Not; rfl

private theorem count_false_take_eq_length_filter (s : List Bool) (p : ℕ) :
    (s.take p).count false = ((falseIndices s).filter (· < p)).length := by
  induction s generalizing p with
  | nil => simp
  | cons b xs ih =>
    cases p with
    | zero => simp
    | succ p =>
      have hmap : ((falseIndices xs).map (· + 1)).filter (· < p + 1) =
          ((falseIndices xs).filter (· < p)).map (· + 1) := by
        rw [List.filter_map]; congr 1
      cases b with
      | false =>
        simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ↓reduceIte,
          falseIndices_cons_false, List.filter_cons, Nat.zero_lt_succ, decide_true,
          List.length_cons, hmap, List.length_map, ih p]
      | true =>
        simp only [List.take_succ_cons, List.count_cons, beq_iff_eq, Bool.true_eq_false, ↓reduceIte,
          Nat.add_zero, falseIndices_cons_true, hmap, List.length_map, ih p]

private theorem filter_range_eq_range {k m : ℕ} (hm : m ≤ k) (p : ℕ → Bool)
    (hp : ∀ j < k, p j = true ↔ j < m) :
    (List.range k).filter p = List.range m := by
  induction k generalizing m with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hm; rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append]
    rcases lt_or_eq_of_le hm with hlt | rfl
    · have hpk : p k = false := Bool.eq_false_iff.mpr fun h ↦ by
        have := (hp k (Nat.lt_succ_self k)).mp h; omega
      have hsing : [k].filter p = [] := by simp [hpk]
      rw [hsing, List.append_nil]
      exact ih (Nat.le_of_lt_succ hlt) fun j hj ↦ hp j (hj.trans (Nat.lt_succ_self k))
    · have hpk : p k = true := (hp k (Nat.lt_succ_self k)).mpr (Nat.lt_succ_self k)
      have hsing : [k].filter p = [k] := by simp [hpk]
      rw [hsing, ih le_rfl fun j hj ↦ by
        have := hp j (hj.trans (Nat.lt_succ_self k))
        exact ⟨fun _ ↦ hj, fun _ ↦ this.mpr (hj.trans (Nat.lt_succ_self k))⟩, List.range_succ]

/-- Number of `false` entries strictly preceding `lam.betaNumber k i` in `paddedBoundarySeq lam k`
equals `k - 1 - i`. -/
theorem count_false_take_betaNumber {lam : YoungDiagram} {k i : ℕ} (hk : lam.colLen 0 ≤ k)
    (hi : i < k) :
    ((paddedBoundarySeq lam k).take (lam.betaNumber k i)).count false = k - 1 - i := by
  rw [count_false_take_eq_length_filter, falseIndices_paddedBoundarySeq hk, List.filter_map,
    List.length_map, filter_range_eq_range (by omega : k - 1 - i ≤ k)]
  · exact List.length_range
  · intro j hj
    simp only [Function.comp_def, decide_eq_true_eq]
    constructor
    · intro hlt; by_contra hge
      rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with heq | hlt'
      · have hj_eq : k - 1 - j = i := by omega
        have heq_b : lam.betaNumber k (k - 1 - j) = lam.betaNumber k i :=
          congrArg (lam.betaNumber k) hj_eq
        rw [heq_b] at hlt; omega
      · have := lam.betaNumber_lt_betaNumber (by omega : k - 1 - j < i) hi; omega
    · intro hjlt
      exact lam.betaNumber_lt_betaNumber (by omega : i < k - 1 - j) (by omega : k - 1 - j < k)

/-- Number of `true` entries strictly preceding `lam.betaNumber k i` in `paddedBoundarySeq lam k`
equals the row length `lam.rowLen i`. -/
theorem count_true_take_betaNumber {lam : YoungDiagram} {k i : ℕ} (hk : lam.colLen 0 ≤ k)
    (hi : i < k) :
    ((paddedBoundarySeq lam k).take (lam.betaNumber k i)).count true = lam.rowLen i := by
  have hle : lam.betaNumber k i ≤ (paddedBoundarySeq lam k).length := by
    have := lam.rowLen_anti 0 i (Nat.zero_le i)
    rw [length_paddedBoundarySeq hk, YoungDiagram.betaNumber_def]; omega
  have hsum := length_eq_count_true_add_count_false
    ((paddedBoundarySeq lam k).take (lam.betaNumber k i))
  rw [List.length_take_of_le hle, count_false_take_betaNumber hk hi] at hsum
  have hb := lam.betaNumber_def k i
  omega

/-- Boolean lists of equal length with identical `false` positions are equal. -/
theorem eq_of_falseIndices_eq_of_length_eq {s₁ s₂ : List Bool}
    (hlen : s₁.length = s₂.length) (hfi : falseIndices s₁ = falseIndices s₂) : s₁ = s₂ := by
  refine List.ext_getElem hlen fun p hp₁ hp₂ ↦ ?_
  have hfalse : s₁[p] = false ↔ s₂[p] = false := by
    have h1 := mem_falseIndices_iff (s := s₁) (p := p)
    have h2 := mem_falseIndices_iff (s := s₂) (p := p)
    rw [hfi] at h1
    exact ⟨fun h ↦ (h2.mp (h1.mpr ⟨hp₁, h⟩)).2, fun h ↦ (h1.mp (h2.mpr ⟨hp₂, h⟩)).2⟩
  cases hb₁ : s₁[p] <;> cases hb₂ : s₂[p] <;> simp_all

/-- Prepending one unit of vertical padding prepends `false` to `paddedBoundarySeq`. -/
theorem paddedBoundarySeq_succ {lam : YoungDiagram} {k : ℕ} (hk : lam.colLen 0 ≤ k) :
    paddedBoundarySeq lam (k + 1) = false :: paddedBoundarySeq lam k := by
  refine eq_of_falseIndices_eq_of_length_eq ?_ ?_
  · rw [length_paddedBoundarySeq (Nat.le_succ_of_le hk), List.length_cons,
      length_paddedBoundarySeq hk]; omega
  · rw [falseIndices_paddedBoundarySeq (Nat.le_succ_of_le hk), falseIndices_cons_false,
      falseIndices_paddedBoundarySeq hk, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.map_map]
    have h0 : lam.betaNumber (k + 1) (k + 1 - 1 - 0) = 0 := by
      rw [YoungDiagram.betaNumber_def,
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hk.trans (by omega))]; omega
    rw [h0]; congr 1
    refine List.map_congr_left fun j hj ↦ ?_
    rw [List.mem_range] at hj
    have hsub : (k + 1) - 1 - (j + 1) = k - 1 - j := by omega
    simp only [Function.comp_def, YoungDiagram.betaNumber_def, hsub]; omega

/-- Prepending `d` units of vertical padding prepends `List.replicate d false`. -/
theorem paddedBoundarySeq_add {lam : YoungDiagram} {k : ℕ} (hk : lam.colLen 0 ≤ k) (d : ℕ) :
    paddedBoundarySeq lam (k + d) = List.replicate d false ++ paddedBoundarySeq lam k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, paddedBoundarySeq_succ (hk.trans (Nat.le_add_right k d)), ih,
      List.replicate_succ, List.cons_append]

/-- Any `k`-padded boundary sequence (`lam.colLen 0 ≤ k`) decomposes as leading `false` padding
followed by `boundarySeq lam`. -/
theorem paddedBoundarySeq_eq_replicate_append_boundarySeq {lam : YoungDiagram} {k : ℕ}
    (hk : lam.colLen 0 ≤ k) :
    paddedBoundarySeq lam k = List.replicate (k - lam.colLen 0) false ++ boundarySeq lam := by
  have h := paddedBoundarySeq_add (le_rfl : lam.colLen 0 ≤ lam.colLen 0) (k - lam.colLen 0)
  rwa [Nat.add_sub_of_le hk, ← boundarySeq_def] at h

/-- When `lam ≠ ⊥`, its canonical boundary sequence starts with `true`. -/
theorem getElem_zero_boundarySeq_of_ne_bot {lam : YoungDiagram} (hne : lam ≠ ⊥) :
    have hpos : 0 < (boundarySeq lam).length := by
      have hcol : 0 < lam.colLen 0 :=
        Nat.pos_of_ne_zero (mt YoungDiagram.colLen_zero_eq_zero_iff.mp hne)
      rw [length_boundarySeq]; omega
    (boundarySeq lam)[0] = true := by
  have hcol : 0 < lam.colLen 0 :=
    Nat.pos_of_ne_zero (mt YoungDiagram.colLen_zero_eq_zero_iff.mp hne)
  simp only [boundarySeq_def]
  rw [getElem_paddedBoundarySeq_eq_true_iff le_rfl]
  intro i hi
  have hrow : 0 < lam.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : i < lam.colLen 0))
  rw [YoungDiagram.betaNumber_def]; omega

/-- When `lam ≠ ⊥`, its canonical boundary sequence ends with `false`. -/
theorem getElem_last_boundarySeq_of_ne_bot {lam : YoungDiagram} (hne : lam ≠ ⊥) :
    have hpos : 0 < (boundarySeq lam).length := by
      have hcol : 0 < lam.colLen 0 :=
        Nat.pos_of_ne_zero (mt YoungDiagram.colLen_zero_eq_zero_iff.mp hne)
      rw [length_boundarySeq]; omega
    (boundarySeq lam)[(boundarySeq lam).length - 1] = false := by
  have hcol : 0 < lam.colLen 0 :=
    Nat.pos_of_ne_zero (mt YoungDiagram.colLen_zero_eq_zero_iff.mp hne)
  have hidx : lam.betaNumber (lam.colLen 0) 0 = (boundarySeq lam).length - 1 := by
    rw [length_boundarySeq, YoungDiagram.betaNumber_def]; omega
  simp only [boundarySeq_def] at hidx ⊢
  have h := getElem_paddedBoundarySeq_betaNumber (lam := lam) le_rfl hcol
  simpa only [hidx] using h

private theorem getElem_falseIndices_lt_of_lt {s : List Bool} {a b : ℕ} (hab : a < b)
    (hb : b < (falseIndices s).length) :
    (falseIndices s)[a] < (falseIndices s)[b] :=
  (List.pairwise_iff_getElem.mp (pairwise_lt_falseIndices s)) a b (hab.trans hb) hb hab

private theorem le_getElem_falseIndices (s : List Bool) (j : ℕ)
    (hj : j < (falseIndices s).length) :
    j ≤ (falseIndices s)[j] := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hlt := getElem_falseIndices_lt_of_lt (Nat.lt_succ_self j) hj
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hj)) hlt)

theorem rowOfSeq_anti (s : List Bool) :
    Antitone fun i : Fin (s.count false) ↦
      (falseIndices s)[s.count false - 1 - i.1]'(by rw [length_falseIndices]; omega) -
        (s.count false - 1 - i.1) := by
  have hmono : ∀ {a b : ℕ} (ha : a < (falseIndices s).length) (hb : b < (falseIndices s).length),
      a ≤ b → (falseIndices s)[a] - a ≤ (falseIndices s)[b] - b := by
    intro a b ha hb hab
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih =>
      have hlt := getElem_falseIndices_lt_of_lt (Nat.lt_succ_self m) hb
      have := ih (Nat.lt_of_succ_lt hb)
      omega
  intro i₁ i₂ hij
  exact hmono (by rw [length_falseIndices]; omega) (by rw [length_falseIndices]; omega)
    (by have : i₁.1 ≤ i₂.1 := hij; omega)

/-- Reconstruct the unique Young diagram whose padded boundary sequence with `s.count false`
zeros has `false` entries at the exact positions of `false` in `s`. -/
def ofBoundarySeq (s : List Bool) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (s.count false) ↦
      (falseIndices s)[s.count false - 1 - i.1]'(by rw [length_falseIndices]; omega) -
        (s.count false - 1 - i.1))
    (rowOfSeq_anti s)

/-- Definitional equation for `ofBoundarySeq`. -/
theorem ofBoundarySeq_def (s : List Bool) :
    ofBoundarySeq s =
      YoungDiagram.ofRowLensFin
        (fun i : Fin (s.count false) ↦
          (falseIndices s)[s.count false - 1 - i.1]'(by rw [length_falseIndices]; omega) -
            (s.count false - 1 - i.1))
        (rowOfSeq_anti s) := rfl

/-- The reconstructed diagram `ofBoundarySeq s` has at most `s.count false` rows. -/
theorem colLen_zero_ofBoundarySeq_le (s : List Bool) :
    (ofBoundarySeq s).colLen 0 ≤ s.count false :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- For `i < s.count false`, the `i`-th $\beta$-number of `ofBoundarySeq s` relative to
`s.count false` is the `(s.count false - 1 - i)`-th `false`-index of `s`. -/
theorem betaNumber_ofBoundarySeq {s : List Bool} {i : ℕ} (hi : i < s.count false) :
    (ofBoundarySeq s).betaNumber (s.count false) i =
      (falseIndices s)[s.count false - 1 - i]'(by rw [length_falseIndices]; omega) := by
  rw [YoungDiagram.betaNumber_def, ofBoundarySeq_def,
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
  dsimp only
  have hle := le_getElem_falseIndices s (s.count false - 1 - i) (by rw [length_falseIndices]; omega)
  omega

/-- `paddedBoundarySeq (ofBoundarySeq s) (s.count false)` has the exact same `false`-indices as
`s`. -/
theorem falseIndices_paddedBoundarySeq_ofBoundarySeq (s : List Bool) :
    falseIndices (paddedBoundarySeq (ofBoundarySeq s) (s.count false)) = falseIndices s := by
  refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
  · rw [length_falseIndices, count_false_paddedBoundarySeq, length_falseIndices]
  · rw [length_falseIndices] at hj₂
    have hb := betaNumber_ofBoundarySeq (s := s) (i := s.count false - 1 - j) (by omega)
    have hsub : s.count false - 1 - (s.count false - 1 - j) = j := by omega
    simp only [falseIndices_paddedBoundarySeq (colLen_zero_ofBoundarySeq_le s),
      List.getElem_map, List.getElem_range, hb, hsub]

/-- Every $0/1$ sequence `s` decomposes as `paddedBoundarySeq (ofBoundarySeq s) (s.count false)`
followed by trailing `true`s. -/
theorem eq_paddedBoundarySeq_append_replicate_true (s : List Bool) :
    s = paddedBoundarySeq (ofBoundarySeq s) (s.count false) ++
      List.replicate (s.length - (paddedBoundarySeq (ofBoundarySeq s) (s.count false)).length)
        true := by
  have hlen_le : (paddedBoundarySeq (ofBoundarySeq s) (s.count false)).length ≤ s.length := by
    rcases Nat.eq_zero_or_pos (s.count false) with h0 | hpos
    · rw [h0, paddedBoundarySeq_zero]; exact Nat.zero_le _
    · rw [length_paddedBoundarySeq (colLen_zero_ofBoundarySeq_le s)]
      have hb0 : (ofBoundarySeq s).betaNumber (s.count false) 0 =
          (falseIndices s)[s.count false - 1]'(by rw [length_falseIndices]; omega) :=
        betaNumber_ofBoundarySeq hpos
      rw [YoungDiagram.betaNumber_def] at hb0
      have hmem : (falseIndices s)[s.count false - 1]'(by rw [length_falseIndices]; omega) ∈
          falseIndices s := List.getElem_mem _
      obtain ⟨hlt, _⟩ := mem_falseIndices_iff.mp hmem
      omega
  refine eq_of_falseIndices_eq_of_length_eq ?_ ?_
  · rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hlen_le]
  · rw [falseIndices_append, falseIndices_replicate_true, List.map_nil, List.append_nil,
      falseIndices_paddedBoundarySeq_ofBoundarySeq]

/-- Two $0/1$ sequences with the same `falseIndices` reconstruct the same Young diagram. -/
theorem ofBoundarySeq_eq_of_falseIndices_eq {s₁ s₂ : List Bool}
    (hfi : falseIndices s₁ = falseIndices s₂) :
    ofBoundarySeq s₁ = ofBoundarySeq s₂ := by
  have hcnt : s₁.count false = s₂.count false := by
    rw [← length_falseIndices, hfi, length_falseIndices]
  refine YoungDiagram.eq_of_betaNumber_eq (colLen_zero_ofBoundarySeq_le s₁)
    (hcnt ▸ colLen_zero_ofBoundarySeq_le s₂) fun i hi ↦ ?_
  have hb2 := betaNumber_ofBoundarySeq (s := s₂) (i := i) (hcnt ▸ hi)
  simp only [← hcnt] at hb2
  rw [betaNumber_ofBoundarySeq hi, hb2]
  have hget := congrArg (fun l : List ℕ ↦ l.getD (s₁.count false - 1 - i) 0) hfi
  have h1 : s₁.count false - 1 - i < (falseIndices s₁).length := by
    rw [length_falseIndices]; omega
  have h2 : s₁.count false - 1 - i < (falseIndices s₂).length := by
    rw [length_falseIndices, ← hcnt]; omega
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hget

/-- Reconstructing from `paddedBoundarySeq lam k` (`lam.colLen 0 ≤ k`) recovers `lam`. -/
@[simp, grind =]
theorem ofBoundarySeq_paddedBoundarySeq {lam : YoungDiagram} {k : ℕ} (hk : lam.colLen 0 ≤ k) :
    ofBoundarySeq (paddedBoundarySeq lam k) = lam := by
  refine YoungDiagram.eq_of_betaNumber_eq ?_ hk fun i hi ↦ ?_
  · have h := colLen_zero_ofBoundarySeq_le (paddedBoundarySeq lam k)
    rwa [count_false_paddedBoundarySeq] at h
  · have hk' : (paddedBoundarySeq lam k).count false = k := count_false_paddedBoundarySeq lam k
    have hb := betaNumber_ofBoundarySeq (s := paddedBoundarySeq lam k) (i := i) (hk'.symm ▸ hi)
    simp only [hk'] at hb
    have hlist := congrArg (fun l : List ℕ ↦ l.getD (k - 1 - i) 0)
      (falseIndices_paddedBoundarySeq hk)
    have hidx : k - 1 - i < (falseIndices (paddedBoundarySeq lam k)).length := by
      rw [length_falseIndices, hk']; omega
    rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_range] at hlist
    have hsub : k - 1 - (k - 1 - i) = i := by omega
    rw [hsub] at hlist; exact hb.trans hlist

/-- Reconstructing from `boundarySeq lam` recovers `lam`. -/
@[simp, grind =]
theorem ofBoundarySeq_boundarySeq (lam : YoungDiagram) :
    ofBoundarySeq (boundarySeq lam) = lam :=
  ofBoundarySeq_paddedBoundarySeq le_rfl

/-- Appending `true`s leaves `ofBoundarySeq` unchanged. -/
@[simp, grind =]
theorem ofBoundarySeq_append_replicate_true (s : List Bool) (d : ℕ) :
    ofBoundarySeq (s ++ List.replicate d true) = ofBoundarySeq s :=
  ofBoundarySeq_eq_of_falseIndices_eq (by
    simp [falseIndices_append, falseIndices_replicate_true])

/-- Prepending `false`s leaves `ofBoundarySeq` unchanged. -/
@[simp, grind =]
theorem ofBoundarySeq_replicate_false_append (d : ℕ) (s : List Bool) :
    ofBoundarySeq (List.replicate d false ++ s) = ofBoundarySeq s := by
  have hs := eq_paddedBoundarySeq_append_replicate_true s
  have h1 : List.replicate d false ++ s =
      paddedBoundarySeq (ofBoundarySeq s) (s.count false + d) ++
        List.replicate (s.length - (paddedBoundarySeq (ofBoundarySeq s) (s.count false)).length)
          true := by
    rw [paddedBoundarySeq_add (colLen_zero_ofBoundarySeq_le s) d, List.append_assoc]
    nth_rw 1 [hs]
  rw [h1, ofBoundarySeq_append_replicate_true,
    ofBoundarySeq_paddedBoundarySeq ((colLen_zero_ofBoundarySeq_le s).trans (Nat.le_add_right _ _))]

/-- Strip leading `false`s and trailing `true`s from a $0/1$ sequence. -/
def stripBoundarySeq (s : List Bool) : List Bool :=
  ((s.dropWhile (· == false)).reverse.dropWhile (· == true)).reverse

/-- Definitional equation for `stripBoundarySeq`. -/
theorem stripBoundarySeq_def (s : List Bool) :
    stripBoundarySeq s = ((s.dropWhile (· == false)).reverse.dropWhile (· == true)).reverse := rfl

private theorem dropWhile_replicate_append (b : Bool) (d : ℕ) (xs : List Bool)
    (hhead : ∀ (h : 0 < xs.length), xs[0] ≠ b) :
    (List.replicate d b ++ xs).dropWhile (· == b) = xs := by
  induction d with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs' => have hne : x ≠ b := hhead (by simp); simp [hne]
  | succ d ih => simp [List.replicate_succ, ih]

/-- `boundarySeq (ofBoundarySeq s)` equals `s` after stripping leading `false`s and trailing
`true`s. -/
@[simp, grind =]
theorem boundarySeq_ofBoundarySeq (s : List Bool) :
    boundarySeq (ofBoundarySeq s) = stripBoundarySeq s := by
  have hs := eq_paddedBoundarySeq_append_replicate_true s
  rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (colLen_zero_ofBoundarySeq_le s)] at hs
  set lam := ofBoundarySeq s
  set a := s.count false - lam.colLen 0
  set w := s.length - (List.replicate a false ++ boundarySeq lam).length
  by_cases hbot : lam = ⊥
  · have hbot' : boundarySeq lam = [] := by rw [hbot, boundarySeq_bot]
    have hs' : s = List.replicate a false ++ List.replicate w true := by
      rw [hbot', List.append_nil] at hs; exact hs
    rw [hbot', hs', stripBoundarySeq_def,
      dropWhile_replicate_append false a (List.replicate w true) (fun h ↦ by simp)]
    have hrev : (List.replicate w true).reverse = List.replicate w true := List.reverse_replicate
    rw [hrev, ← List.append_nil (List.replicate w true),
      dropWhile_replicate_append true w [] (fun h ↦ by simp at h), List.reverse_nil]
  · have hs' : s = List.replicate a false ++ (boundarySeq lam ++ List.replicate w true) := by
      simpa only [List.append_assoc] using hs
    rw [hs', stripBoundarySeq_def,
      dropWhile_replicate_append false a (boundarySeq lam ++ List.replicate w true) (fun h ↦ by
        rw [List.getElem_append_left (by
          have hcol : 0 < lam.colLen 0 :=
            Nat.pos_of_ne_zero (mt YoungDiagram.colLen_zero_eq_zero_iff.mp hbot)
          rw [length_boundarySeq]; omega)]
        simpa using getElem_zero_boundarySeq_of_ne_bot hbot)]
    have hrev : (boundarySeq lam ++ List.replicate w true).reverse =
        List.replicate w true ++ (boundarySeq lam).reverse := by
      rw [List.reverse_append, List.reverse_replicate]
    rw [hrev, dropWhile_replicate_append true w (boundarySeq lam).reverse (fun h ↦ by
      rw [List.getElem_reverse]
      simpa using getElem_last_boundarySeq_of_ne_bot hbot), List.reverse_reverse]

/-! ### Section 2: Anchor Position (Definition 2.4, Observation 2.5, Example 2.6) -/

/-- Prefix-`true` minus suffix-`false` balance $m_i$ of a $0/1$ sequence `s` at $0$-indexed
position `i` ($1$-indexed `i + 1`). -/
def boundaryBalance (s : List Bool) (i : ℕ) : ℤ :=
  ((s.take (i + 1)).count true : ℤ) - ((s.drop (i + 1)).count false : ℤ)

/-- Definitional equation for `boundaryBalance`. -/
theorem boundaryBalance_def (s : List Bool) (i : ℕ) :
    boundaryBalance s i =
      ((s.take (i + 1)).count true : ℤ) - ((s.drop (i + 1)).count false : ℤ) := rfl

/-- The anchor position of a $0/1$ sequence `s` (number of entries before the anchor separator,
equal to `s.count false`). -/
def anchorIndex (s : List Bool) : ℕ :=
  s.count false

/-- Definitional equation for `anchorIndex`. -/
theorem anchorIndex_def (s : List Bool) :
    anchorIndex s = s.count false := rfl

/-- Closed-form identity `boundaryBalance s i = (i + 1 : ℤ) - (s.count false : ℤ)` for
`i < s.length`. -/
theorem boundaryBalance_eq_sub {s : List Bool} {i : ℕ} (hi : i < s.length) :
    boundaryBalance s i = (i + 1 : ℤ) - (s.count false : ℤ) := by
  have htake_len : (s.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have htake_sum := length_eq_count_true_add_count_false (s.take (i + 1))
  have hcount_split : s.count false =
      (s.take (i + 1)).count false + (s.drop (i + 1)).count false := by
    conv_lhs => rw [← List.take_append_drop (i + 1) s]
    exact List.count_append
  rw [boundaryBalance_def]; omega

/-- Consecutive values of `boundaryBalance` increase by `1`. -/
theorem boundaryBalance_succ_sub {s : List Bool} {i : ℕ} (hi : i + 1 < s.length) :
    boundaryBalance s (i + 1) - boundaryBalance s i = 1 := by
  rw [boundaryBalance_eq_sub hi, boundaryBalance_eq_sub (Nat.lt_of_succ_lt hi)]; omega

/-- When `s` contains `false`, `boundaryBalance s 0 ≤ 0`. -/
theorem boundaryBalance_zero_le_zero {s : List Bool} (hf : false ∈ s) :
    boundaryBalance s 0 ≤ 0 := by
  have := List.length_pos_of_mem hf; have := List.count_pos_iff.mpr hf
  rw [boundaryBalance_eq_sub ‹_›]; omega

/-- When `s` contains `true`, `0 < boundaryBalance s (s.length - 1)`. -/
theorem boundaryBalance_last_pos {s : List Bool} (ht : true ∈ s) :
    0 < boundaryBalance s (s.length - 1) := by
  have := List.length_pos_of_mem ht; have := List.count_pos_iff.mpr ht
  have := length_eq_count_true_add_count_false s
  rw [boundaryBalance_eq_sub (by omega)]; omega

/-- For `i < s.length`, `boundaryBalance s i = 0` if and only if `i + 1 = s.count false`. -/
theorem boundaryBalance_eq_zero_iff {s : List Bool} {i : ℕ} (hi : i < s.length) :
    boundaryBalance s i = 0 ↔ i + 1 = s.count false := by
  rw [boundaryBalance_eq_sub hi]; omega

/-- Existence and uniqueness of the index `i < s.length` with `boundaryBalance s i = 0` whenever
`s` contains both `false` and `true`. -/
theorem existsUnique_boundaryBalance_eq_zero {s : List Bool} (hf : false ∈ s) (ht : true ∈ s) :
    ∃! i : ℕ, i < s.length ∧ boundaryBalance s i = 0 := by
  have := List.count_pos_iff.mpr hf; have := List.count_pos_iff.mpr ht
  have := length_eq_count_true_add_count_false s
  refine ⟨s.count false - 1, ⟨by omega, ?_⟩, fun i ⟨hi, h0⟩ ↦ ?_⟩
  · rw [boundaryBalance_eq_zero_iff (by omega)]; omega
  · rw [boundaryBalance_eq_zero_iff hi] at h0; omega

/-- Prepending `a` leading `false`s shifts the anchor index by `a`, while appending `b` trailing
`true`s leaves it unchanged. -/
@[simp, grind =]
theorem anchorIndex_replicate_append_replicate (a b : ℕ) (s : List Bool) :
    anchorIndex (List.replicate a false ++ (s ++ List.replicate b true)) = a + anchorIndex s := by
  simp [anchorIndex_def, List.count_append, List.count_replicate]

/-- The anchor index of `paddedBoundarySeq lam k` equals `k`. -/
@[simp, grind =]
theorem anchorIndex_paddedBoundarySeq (lam : YoungDiagram) (k : ℕ) :
    anchorIndex (paddedBoundarySeq lam k) = k :=
  count_false_paddedBoundarySeq lam k

/-- Concrete verification of the anchor benchmark on `[true, false, true, true, false]` (`10|110`):
balances `m_1..m_5 = [-1, 0, 1, 2, 3]` and anchor after `2` entries. -/
theorem example_anchor_short :
    let s := [true, false, true, true, false]
    (List.range 5).map (boundaryBalance s) = [-1, 0, 1, 2, 3] ∧ anchorIndex s = 2 := by
  decide

/-- Concrete verification of the anchor benchmark on
`[false, false, true, false, true, true, false, true]`
(`0010|1101`): balances `m_1..m_8 = [-3, -2, -1, 0, 1, 2, 3, 4]` and anchor after `4` entries. -/
theorem example_anchor_padded :
    let s := [false, false, true, false, true, true, false, true]
    (List.range 8).map (boundaryBalance s) = [-3, -2, -1, 0, 1, 2, 3, 4] ∧ anchorIndex s = 4 := by
  decide

/-! ### Section 3: Ribbon Peelings on Boundary Sequences -/

/-- `IsPaddedBoundaryPeelingStep lam mu k m q` holds when `lam.colLen 0 ≤ k`, `0 < m`,
`q + m < (paddedBoundarySeq lam k).length`, `(paddedBoundarySeq lam k)[q] = true`,
`(paddedBoundarySeq lam k)[q + m] = false`, and `mu` is obtained by swapping these two entries
and reconstructing via `ofBoundarySeq`. -/
def IsPaddedBoundaryPeelingStep (lam mu : YoungDiagram) (k m q : ℕ) : Prop :=
  lam.colLen 0 ≤ k ∧ 0 < m ∧
    ∃ (hq : q < (paddedBoundarySeq lam k).length)
      (hqm : q + m < (paddedBoundarySeq lam k).length),
      (paddedBoundarySeq lam k)[q] = true ∧
      (paddedBoundarySeq lam k)[q + m] = false ∧
      mu = ofBoundarySeq (((paddedBoundarySeq lam k).set q false).set (q + m) true)

/-- Definitional equation for `IsPaddedBoundaryPeelingStep`. -/
theorem isPaddedBoundaryPeelingStep_def (lam mu : YoungDiagram) (k m q : ℕ) :
    IsPaddedBoundaryPeelingStep lam mu k m q ↔
      lam.colLen 0 ≤ k ∧ 0 < m ∧
        ∃ (hq : q < (paddedBoundarySeq lam k).length)
          (hqm : q + m < (paddedBoundarySeq lam k).length),
          (paddedBoundarySeq lam k)[q] = true ∧
          (paddedBoundarySeq lam k)[q + m] = false ∧
          mu = ofBoundarySeq (((paddedBoundarySeq lam k).set q false).set (q + m) true) :=
  Iff.rfl

/-- Canonical boundary peeling step `IsBoundaryPeelingStep lam mu m q`, swapping entries at
`0`-indexed positions `q` and `q + m` in `boundarySeq lam`. -/
def IsBoundaryPeelingStep (lam mu : YoungDiagram) (m q : ℕ) : Prop :=
  IsPaddedBoundaryPeelingStep lam mu (lam.colLen 0) m q

/-- Definitional equation for `IsBoundaryPeelingStep`. -/
theorem isBoundaryPeelingStep_def (lam mu : YoungDiagram) (m q : ℕ) :
    IsBoundaryPeelingStep lam mu m q ↔ IsPaddedBoundaryPeelingStep lam mu (lam.colLen 0) m q :=
  Iff.rfl

theorem count_false_swap {s : List Bool} {q p : ℕ} (hqp : q ≠ p)
    (hq : q < s.length) (hp : p < s.length) (hsq : s[q] = true) (hsp : s[p] = false) :
    ((s.set q false).set p true).count false = s.count false := by
  have h1 : (s.set q false).count false = s.count false + 1 := by
    conv_rhs => rw [← List.take_append_drop q s]
    have hdrop : s.drop q = true :: s.drop (q + 1) := by rw [List.drop_eq_getElem_cons hq, hsq]
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hq, hdrop, List.count_append,
      List.count_append]
    simp; omega
  have hp' : p < (s.set q false).length := by simp [hp]
  have hsp' : (s.set q false)[p] = false := by rw [List.getElem_set_ne hqp]; exact hsp
  have h2 : ((s.set q false).set p true).count false + 1 = (s.set q false).count false := by
    conv_rhs => rw [← List.take_append_drop p (s.set q false)]
    have hdrop : (s.set q false).drop p = false :: (s.set q false).drop (p + 1) := by
      rw [List.drop_eq_getElem_cons hp', hsp']
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hp', hdrop,
      List.count_append, List.count_append]
    simp; omega
  omega

/-- Membership characterization for `falseIndices` after swapping `true` at `q` with `false` at
`p`. -/
theorem mem_falseIndices_swap_iff {s : List Bool} {q p y : ℕ} (hqp : q ≠ p)
    (hq : q < s.length) (hp : p < s.length) (hsq : s[q] = true) :
    y ∈ falseIndices ((s.set q false).set p true) ↔
      y = q ∨ (y ∈ falseIndices s ∧ y ≠ p) := by
  rw [mem_falseIndices_iff, mem_falseIndices_iff]
  simp only [List.length_set]
  constructor
  · rintro ⟨hy, hval⟩
    by_cases hyp : y = p
    · subst hyp; rw [List.getElem_set_self] at hval; cases hval
    · rw [List.getElem_set_ne (Ne.symm hyp)] at hval
      by_cases hyq : y = q
      · exact Or.inl hyq
      · rw [List.getElem_set_ne (Ne.symm hyq)] at hval
        exact Or.inr ⟨⟨hy, hval⟩, hyp⟩
  · rintro (rfl | ⟨⟨hy, hval⟩, hyp⟩)
    · exact ⟨hq, by rw [List.getElem_set_ne (Ne.symm hqp), List.getElem_set_self]⟩
    · have hyq : y ≠ q := by rintro rfl; cases hsq.symm.trans hval
      refine ⟨hy, ?_⟩
      rw [List.getElem_set_ne (Ne.symm hyp), List.getElem_set_ne (Ne.symm hyq)]
      exact hval

private theorem mem_falseIndices_paddedBoundarySeq_iff {lam : YoungDiagram} {k x : ℕ}
    (hk : lam.colLen 0 ≤ k) :
    x ∈ falseIndices (paddedBoundarySeq lam k) ↔ ∃ i < k, lam.betaNumber k i = x := by
  rw [falseIndices_paddedBoundarySeq hk, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨k - 1 - j, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨k - 1 - i, List.mem_range.mpr (by omega), ?_⟩
    congr 1; omega

/-- Padding invariance of boundary peeling steps: `IsPaddedBoundaryPeelingStep lam mu k m q` holds
if and only if `k - lam.colLen 0 ≤ q` and
`IsBoundaryPeelingStep lam mu m (q - (k - lam.colLen 0))`. -/
theorem isPaddedBoundaryPeelingStep_iff {lam mu : YoungDiagram} {k m q : ℕ}
    (hk : lam.colLen 0 ≤ k) :
    IsPaddedBoundaryPeelingStep lam mu k m q ↔
      k - lam.colLen 0 ≤ q ∧ IsBoundaryPeelingStep lam mu m (q - (k - lam.colLen 0)) := by
  set d := k - lam.colLen 0
  have hpad : paddedBoundarySeq lam k = List.replicate d false ++ boundarySeq lam :=
    paddedBoundarySeq_eq_replicate_append_boundarySeq hk
  have hlen_p : d + (boundarySeq lam).length = (paddedBoundarySeq lam k).length := by
    rw [hpad, List.length_append, List.length_replicate]
  constructor
  · rintro ⟨_, hm, hq, hqm, hsq, hsqm, rfl⟩
    have hdq : d ≤ q := by
      by_contra hlt
      have h := hsq
      simp only [hpad,
        List.getElem_append_left (by simp; omega : q < (List.replicate d false).length),
        List.getElem_replicate] at h
      cases h
    set q₀ := q - d
    have hq_eq : q = d + q₀ := by omega
    have hqm_eq : q + m = d + (q₀ + m) := by omega
    have hq₀ : q₀ < (boundarySeq lam).length := by omega
    have hqm₀ : q₀ + m < (boundarySeq lam).length := by omega
    have hsq₀ : (boundarySeq lam)[q₀] = true := by
      have h := hsq
      simp only [hpad, hq_eq, List.getElem_append, List.length_replicate,
        Nat.not_lt_of_ge (Nat.le_add_right d q₀), ↓reduceDIte, Nat.add_sub_cancel_left] at h
      exact h
    have hsqm₀ : (boundarySeq lam)[q₀ + m] = false := by
      have h := hsqm
      simp only [hpad, hqm_eq, List.getElem_append, List.length_replicate,
        Nat.not_lt_of_ge (Nat.le_add_right d (q₀ + m)), ↓reduceDIte, Nat.add_sub_cancel_left] at h
      exact h
    have hswap : ((paddedBoundarySeq lam k).set q false).set (q + m) true =
        List.replicate d false ++ (((boundarySeq lam).set q₀ false).set (q₀ + m) true) := by
      have h1 := List.set_append_right (s := List.replicate d false) (t := boundarySeq lam)
        (d + q₀) false (by simp)
      have h2 := List.set_append_right (s := List.replicate d false)
        (t := (boundarySeq lam).set q₀ false) (d + (q₀ + m)) true (by simp)
      rw [List.length_replicate, Nat.add_sub_cancel_left] at h1 h2
      rw [hpad, hq_eq, h1, Nat.add_assoc, h2]
    refine ⟨hdq, le_rfl, hm, hq₀, hqm₀, hsq₀, hsqm₀, ?_⟩
    rw [hswap, ofBoundarySeq_replicate_false_append, boundarySeq_def]
  · rintro ⟨hdq, _, hm, hq₀, hqm₀, hsq₀, hsqm₀, rfl⟩
    set q₀ := q - d
    have hq_eq : q = d + q₀ := by omega
    have hqm_eq : q + m = d + (q₀ + m) := by omega
    have hq : q < (paddedBoundarySeq lam k).length := by
      rw [hpad, List.length_append, List.length_replicate, boundarySeq_def]; omega
    have hqm : q + m < (paddedBoundarySeq lam k).length := by
      rw [hpad, List.length_append, List.length_replicate, boundarySeq_def]; omega
    have hsq : (paddedBoundarySeq lam k)[q] = true := by
      simp only [hpad, hq_eq, List.getElem_append, List.length_replicate,
        Nat.not_lt_of_ge (Nat.le_add_right d q₀), ↓reduceDIte, Nat.add_sub_cancel_left]
      exact hsq₀
    have hsqm : (paddedBoundarySeq lam k)[q + m] = false := by
      simp only [hpad, hqm_eq, List.getElem_append, List.length_replicate,
        Nat.not_lt_of_ge (Nat.le_add_right d (q₀ + m)), ↓reduceDIte, Nat.add_sub_cancel_left]
      exact hsqm₀
    have hswap : ((paddedBoundarySeq lam k).set q false).set (q + m) true =
        List.replicate d false ++ (((boundarySeq lam).set q₀ false).set (q₀ + m) true) := by
      have h1 := List.set_append_right (s := List.replicate d false) (t := boundarySeq lam)
        (d + q₀) false (by simp)
      have h2 := List.set_append_right (s := List.replicate d false)
        (t := (boundarySeq lam).set q₀ false) (d + (q₀ + m)) true (by simp)
      rw [List.length_replicate, Nat.add_sub_cancel_left] at h1 h2
      rw [hpad, hq_eq, h1, Nat.add_assoc, h2]
    refine ⟨hk, hm, hq, hqm, hsq, hsqm, ?_⟩
    rw [hswap, ofBoundarySeq_replicate_false_append, boundarySeq_def]

/-- Structural characterization of a padded boundary peeling step: `mu` has at most `k` rows,
`lam.IsRimHook mu` with `lam.card - mu.card = m`, and there exist top and bottom rows `a ≤ b < k`
with `lam.rimHookRows mu = Finset.Icc a b`, `lam.betaNumber k a = q + m`, `mu.betaNumber k b = q`,
and the explicit cyclic shift on $\beta$-numbers. -/
theorem exists_rows_of_isPaddedBoundaryPeelingStep {lam mu : YoungDiagram} {k m q : ℕ}
    (hstep : IsPaddedBoundaryPeelingStep lam mu k m q) :
    mu.colLen 0 ≤ k ∧ lam.IsRimHook mu ∧ lam.card - mu.card = m ∧
      ∃ a b : ℕ, a ≤ b ∧ b < k ∧ lam.rimHookRows mu = Finset.Icc a b ∧
        lam.betaNumber k a = q + m ∧ mu.betaNumber k b = q ∧ q < lam.betaNumber k b ∧
        (∀ i < a, mu.betaNumber k i = lam.betaNumber k i) ∧
        (∀ i, a ≤ i → i < b → mu.betaNumber k i = lam.betaNumber k (i + 1)) ∧
        (∀ i, b < i → i < k → mu.betaNumber k i = lam.betaNumber k i) := by
  rcases hstep with ⟨hk, hm, hq, hqm, hsq, hsqm, rfl⟩
  set s := paddedBoundarySeq lam k
  set s' := (s.set q false).set (q + m) true
  have hs'_cnt : s'.count false = k := by
    rw [count_false_swap (by omega) hq hqm hsq hsqm, count_false_paddedBoundarySeq]
  have hmu_col : (ofBoundarySeq s').colLen 0 ≤ k := by
    have := colLen_zero_ofBoundarySeq_le s'; rwa [hs'_cnt] at this
  have hmem_iff : ∀ x, x ∈ falseIndices s' ↔ x = q ∨ (x ∈ falseIndices s ∧ x ≠ q + m) :=
    fun x ↦ mem_falseIndices_swap_iff (by omega) hq hqm hsq
  have hqm_mem : q + m ∈ falseIndices s := mem_falseIndices_iff.mpr ⟨hqm, hsqm⟩
  obtain ⟨a, ha, ha_beta⟩ := (mem_falseIndices_paddedBoundarySeq_iff hk).mp hqm_mem
  have hq_notMem : q ∉ falseIndices s := fun h ↦ by
    obtain ⟨_, hq_f⟩ := mem_falseIndices_iff.mp h
    cases hsq.symm.trans hq_f
  let S : Finset ℕ := (Finset.range k).filter fun i ↦ q < lam.betaNumber k i
  have ha_mem_S : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, by omega⟩
  have hS_ne : S.Nonempty := ⟨a, ha_mem_S⟩
  set b := S.max' hS_ne
  have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
  have hb : b < k := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
  have hqb : q < lam.betaNumber k b := (Finset.mem_filter.mp hb_mem).2
  have hab : a ≤ b := Finset.le_max' S a ha_mem_S
  have hgt_b : ∀ i, b < i → i < k → lam.betaNumber k i < q := by
    intro i hbi hik
    have hnot_S : i ∉ S := fun h ↦ Nat.not_lt.mpr (Finset.le_max' S i h) hbi
    have hle : lam.betaNumber k i ≤ q := by
      by_contra hlt
      exact hnot_S (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, by omega⟩)
    have hne : lam.betaNumber k i ≠ q := fun heq ↦
      hq_notMem ((mem_falseIndices_paddedBoundarySeq_iff hk).mpr ⟨i, hik, heq⟩)
    omega
  let η : Fin k → ℕ := fun i ↦
    if i.1 < a then lam.betaNumber k i.1
    else if i.1 < b then lam.betaNumber k (i.1 + 1)
    else if i.1 = b then q
    else lam.betaNumber k i.1
  have hη_spec : ∀ i : Fin k,
      (i.1 < a → η i = lam.betaNumber k i.1) ∧
      (a ≤ i.1 → i.1 < b → η i = lam.betaNumber k (i.1 + 1)) ∧
      (i.1 = b → η i = q) ∧
      (b < i.1 → η i = lam.betaNumber k i.1) := by
    intro i; dsimp only [η]
    refine ⟨fun h ↦ ite_eq_left h, fun h1 h2 ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [ite_eq_right (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hη_anti : StrictAnti η := by
    intro i₁ i₂ hij
    have hlt12 : i₁.1 < i₂.1 := hij
    rcases lt_or_ge i₁.1 a with h1a | h1a
    · rw [(hη_spec i₁).1 h1a]
      rcases lt_or_ge i₂.1 a with h2a | h2a
      · rw [(hη_spec i₂).1 h2a]; exact lam.betaNumber_lt_betaNumber hlt12 i₂.2
      · rcases lt_trichotomy i₂.1 b with h2b | heq2 | h2b
        · rw [(hη_spec i₂).2.1 h2a h2b]
          exact lam.betaNumber_lt_betaNumber (by omega) (by omega)
        · rw [(hη_spec i₂).2.2.1 heq2]
          exact lt_trans hqb (lam.betaNumber_lt_betaNumber (by omega) hb)
        · rw [(hη_spec i₂).2.2.2 h2b]; exact lam.betaNumber_lt_betaNumber hlt12 i₂.2
    · rcases lt_trichotomy i₁.1 b with h1b | heq1 | h1b
      · rw [(hη_spec i₁).2.1 h1a h1b]
        rcases lt_trichotomy i₂.1 b with h2b | heq2 | h2b
        · rw [(hη_spec i₂).2.1 (by omega) h2b]
          exact lam.betaNumber_lt_betaNumber (by omega) (by omega)
        · rw [(hη_spec i₂).2.2.1 heq2]
          rcases eq_or_lt_of_le (by omega : i₁.1 + 1 ≤ b) with heq | hlt'
          · exact heq ▸ hqb
          · exact lt_trans hqb (lam.betaNumber_lt_betaNumber hlt' hb)
        · rw [(hη_spec i₂).2.2.2 h2b]
          exact lam.betaNumber_lt_betaNumber (by omega) i₂.2
      · rw [(hη_spec i₁).2.2.1 heq1, (hη_spec i₂).2.2.2 (by omega)]
        exact hgt_b i₂.1 (by omega) i₂.2
      · rw [(hη_spec i₁).2.2.2 h1b, (hη_spec i₂).2.2.2 (by omega)]
        exact lam.betaNumber_lt_betaNumber hlt12 i₂.2
  have hmu_anti : StrictAnti fun i : Fin k ↦ (ofBoundarySeq s').betaNumber k i.1 :=
    fun _ _ hij ↦ (ofBoundarySeq s').betaNumber_lt_betaNumber (Fin.mk_lt_mk.mp hij) (Fin.is_lt _)
  have hrange : Set.range (fun i : Fin k ↦ (ofBoundarySeq s').betaNumber k i.1) = Set.range η := by
    ext x
    simp only [Set.mem_range]
    have h1 : (∃ i : Fin k, (ofBoundarySeq s').betaNumber k i.1 = x) ↔ x ∈ falseIndices s' := by
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        have hb' := betaNumber_ofBoundarySeq (s := s') (i := i) (hs'_cnt.symm ▸ hi)
        simp only [hs'_cnt] at hb'; rw [hb']; exact List.getElem_mem _
      · intro hx
        have hx' : x ∈ falseIndices (paddedBoundarySeq (ofBoundarySeq s') (s'.count false)) := by
          rwa [falseIndices_paddedBoundarySeq_ofBoundarySeq]
        simp only [hs'_cnt] at hx'
        obtain ⟨i, hi, rfl⟩ := (mem_falseIndices_paddedBoundarySeq_iff hmu_col).mp hx'
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [h1, hmem_iff, mem_falseIndices_paddedBoundarySeq_iff hk]
    constructor
    · rintro (rfl | ⟨⟨i, hi, rfl⟩, hne⟩)
      · exact ⟨⟨b, hb⟩, (hη_spec ⟨b, hb⟩).2.2.1 rfl⟩
      · rcases lt_trichotomy i a with hia | rfl | hai
        · exact ⟨⟨i, hi⟩, (hη_spec ⟨i, hi⟩).1 hia⟩
        · exact False.elim (hne ha_beta)
        · rcases le_or_gt i b with hib | hbi
          · have hi1 : i - 1 < k := by omega
            refine ⟨⟨i - 1, hi1⟩, ?_⟩
            have h := (hη_spec ⟨i - 1, hi1⟩).2.1 (by dsimp; omega) (by dsimp; omega)
            have hsub : i - 1 + 1 = i := by omega
            rwa [hsub] at h
          · exact ⟨⟨i, hi⟩, (hη_spec ⟨i, hi⟩).2.2.2 hbi⟩
    · rintro ⟨i, rfl⟩
      rcases lt_or_ge i.1 a with hia | hai
      · rw [(hη_spec i).1 hia]
        right; refine ⟨⟨i.1, i.2, rfl⟩, ?_⟩
        have := lam.betaNumber_lt_betaNumber hia ha; omega
      · rcases lt_trichotomy i.1 b with hib | heq | hbi
        · rw [(hη_spec i).2.1 hai hib]
          have hi1 : i.1 + 1 < k := by omega
          right; refine ⟨⟨i.1 + 1, hi1, rfl⟩, ?_⟩
          have := lam.betaNumber_lt_betaNumber (by omega : a < i.1 + 1) hi1; omega
        · rw [(hη_spec i).2.2.1 heq]; exact Or.inl rfl
        · rw [(hη_spec i).2.2.2 hbi]
          right; refine ⟨⟨i.1, i.2, rfl⟩, ?_⟩
          have := lam.betaNumber_lt_betaNumber (by omega : a < i.1) i.2; omega
  have hbeta_eq : ∀ i : Fin k, (ofBoundarySeq s').betaNumber k i.1 = η i :=
    fun i ↦ congrFun ((hmu_anti.range_inj_of_wellFoundedGT hη_anti).mp hrange) i
  have hrow_eq : ∀ i : ℕ,
      (ofBoundarySeq s').rowLen i =
        if i < a then lam.rowLen i
        else if i < b then lam.rowLen (i + 1) - 1
        else if i = b then q - (k - 1 - b)
        else lam.rowLen i := by
    intro i
    by_cases hik : i < k
    · have hbi := hbeta_eq ⟨i, hik⟩
      dsimp only [η] at hbi
      rw [YoungDiagram.betaNumber_def] at hbi
      split_ifs at hbi ⊢ <;> (try rw [YoungDiagram.betaNumber_def] at hbi) <;> omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hmu_col.trans (by omega)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hk.trans (by omega))]
      split_ifs <;> omega
  have hqb_row : k - 1 - b ≤ q := by
    rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr hb) with hb1 | hb1
    · have := hgt_b (b + 1) (Nat.lt_succ_self b) hb1
      rw [YoungDiagram.betaNumber_def] at this; omega
    · omega
  have hq_lt_rowb : q - (k - 1 - b) < lam.rowLen b := by
    rw [YoungDiagram.betaNumber_def] at hqb; omega
  have hrim : lam.IsRimHook (ofBoundarySeq s') :=
    { le := YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
        rw [hrow_eq i]; have := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
        split_ifs <;> (try have := lam.rowLen_anti i b (by omega)) <;> omega
      ne := fun h ↦ by
        have h0 := congrArg (fun d ↦ d.rowLen b) h; rw [hrow_eq b] at h0; split_ifs at h0 <;> omega
      ordConnected := by
        have hset : {i | (ofBoundarySeq s').rowLen i < lam.rowLen i} = Set.Icc a b := by
          ext i; simp only [Set.mem_ofPred_eq, hrow_eq i, Set.mem_Icc]
          have := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
          split_ifs <;> (try have := lam.rowLen_anti i b (by omega)) <;> omega
        rw [hset]; exact Set.ordConnected_Icc
      rowLen_succ := fun i hi hi' ↦ by
        rw [hrow_eq i] at hi ⊢; rw [hrow_eq (i + 1)] at hi'
        have := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
        have := lam.rowLen_anti (i + 1) (i + 1 + 1) (Nat.le_succ (i + 1))
        split_ifs at hi hi' ⊢ <;>
          (have := lam.rowLen_anti i b (by omega)
           have := lam.rowLen_anti (i + 1) b (by omega); omega) }
  have hrows : lam.rimHookRows (ofBoundarySeq s') = Finset.Icc a b := by
    ext i; rw [YoungDiagram.mem_rimHookRows, hrow_eq i, Finset.mem_Icc]
    have := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
    split_ifs <;> (try have := lam.rowLen_anti i b (by omega)) <;> omega
  have hcard_eq := hrim.card_add_betaNumber hrows hb
  have hb_b : (ofBoundarySeq s').betaNumber k b = q :=
    (hbeta_eq ⟨b, hb⟩).trans ((hη_spec ⟨b, hb⟩).2.2.1 rfl)
  rw [hb_b] at hcard_eq
  have hlt_card := hrim.card_lt
  refine ⟨hmu_col, hrim, by omega, a, b, hab, hb, hrows, ha_beta, hb_b, hqb,
    fun i hia ↦ (hbeta_eq ⟨i, by omega⟩).trans ((hη_spec ⟨i, by omega⟩).1 hia),
    fun i hai hib ↦ (hbeta_eq ⟨i, by omega⟩).trans ((hη_spec ⟨i, by omega⟩).2.1 hai hib),
    fun i hbi hik ↦ (hbeta_eq ⟨i, hik⟩).trans ((hη_spec ⟨i, hik⟩).2.2.2 hbi)⟩

/-- Row-length cyclic-shift formula for a padded boundary peeling step. -/
theorem rowLen_peeling_eq {lam mu : YoungDiagram} {k m q : ℕ}
    (hstep : IsPaddedBoundaryPeelingStep lam mu k m q) :
    ∃ a b : ℕ, a ≤ b ∧ b < k ∧ lam.rimHookRows mu = Finset.Icc a b ∧
      k - 1 - b ≤ q ∧
      (∀ i < a, mu.rowLen i = lam.rowLen i) ∧
      (∀ i, a ≤ i → i < b → mu.rowLen i = lam.rowLen (i + 1) - 1) ∧
      mu.rowLen b = q - (k - 1 - b) ∧
      (∀ i, b < i → mu.rowLen i = lam.rowLen i) := by
  obtain ⟨hmu_col, _, _, a, b, hab, hb, hrows, _, hbb, _, hlt, hmid, hgt⟩ :=
    exists_rows_of_isPaddedBoundaryPeelingStep hstep
  have hqb : k - 1 - b ≤ q := by rw [YoungDiagram.betaNumber_def] at hbb; omega
  refine ⟨a, b, hab, hb, hrows, hqb, fun i hia ↦ ?_, fun i hai hib ↦ ?_, ?_, fun i hbi ↦ ?_⟩
  · have h := hlt i hia; rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def] at h; omega
  · have h := hmid i hai hib
    rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def] at h; omega
  · rw [YoungDiagram.betaNumber_def] at hbb; omega
  · by_cases hik : i < k
    · have h := hgt i hbi hik
      rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def] at h; omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hmu_col.trans (by omega)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hstep.1.trans (by omega))]

/-- The height `lam.rimHookHeight mu` of a peeled rim hook equals the number of `false` entries
strictly between `q` and `q + m` in `paddedBoundarySeq lam k`. -/
theorem rimHookHeight_eq_count_false_between {lam mu : YoungDiagram} {k m q : ℕ}
    (hstep : IsPaddedBoundaryPeelingStep lam mu k m q) :
    lam.rimHookHeight mu =
      (((paddedBoundarySeq lam k).drop (q + 1)).take (m - 1)).count false := by
  obtain ⟨_, hrim, _, a, b, hab, hb, hrows, ha_beta, hbb, hqb, _, _, hgt⟩ :=
    exists_rows_of_isPaddedBoundaryPeelingStep hstep
  rcases hstep with ⟨hk, hm, hq, hqm, hsq, _, _⟩
  have htake : (paddedBoundarySeq lam k).take (q + m) =
      (paddedBoundarySeq lam k).take (q + 1) ++
        ((paddedBoundarySeq lam k).drop (q + 1)).take (m - 1) := by
    have : q + m = (q + 1) + (m - 1) := by omega
    rw [this, List.take_add]
  have hcnt_qm : ((paddedBoundarySeq lam k).take (q + m)).count false = k - 1 - a := by
    rw [← ha_beta, count_false_take_betaNumber hk (by omega)]
  have hcnt_q1 : ((paddedBoundarySeq lam k).take (q + 1)).count false = k - 1 - b := by
    rw [List.take_add_one, List.getElem?_eq_getElem hq, hsq]
    simp only [Option.toList_some, List.count_append, List.count_singleton, beq_iff_eq,
      Bool.true_eq_false, ↓reduceIte, Nat.add_zero]
    rw [count_false_take_eq_length_filter, falseIndices_paddedBoundarySeq hk, List.filter_map,
      List.length_map, filter_range_eq_range (by omega : k - 1 - b ≤ k)]
    · exact List.length_range
    · intro j hj
      simp only [Function.comp_def, decide_eq_true_eq]
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with heq | hlt'
        · have hj_eq : k - 1 - j = b := by omega
          have heq_b : lam.betaNumber k (k - 1 - j) = lam.betaNumber k b :=
            congrArg (lam.betaNumber k) hj_eq
          rw [heq_b] at hlt; omega
        · have := lam.betaNumber_lt_betaNumber (by omega : k - 1 - j < b) hb; omega
      · intro hjlt
        have h1 := hgt (k - 1 - j) (by omega) (by omega)
        have h2 := mu.betaNumber_lt_betaNumber (by omega : b < k - 1 - j) (by omega : k - 1 - j < k)
        rw [hbb] at h2; omega
  have hcnt_split := congrArg (List.count false) htake
  rw [List.count_append, hcnt_qm, hcnt_q1] at hcnt_split
  rw [YoungDiagram.rimHookHeight_eq_sub hrows]
  omega

/-- Converse of `exists_rows_of_isPaddedBoundaryPeelingStep`: every rim hook `lam.IsRimHook mu` of
size `m` arises from a unique boundary swap `q` in `paddedBoundarySeq lam k` (`lam.colLen 0 ≤ k`),
namely `q = mu.betaNumber k ((lam.rimHookRows mu).max' hrim.rimHookRows_nonempty)`. -/
theorem existsUnique_isPaddedBoundaryPeelingStep_of_isRimHook {lam mu : YoungDiagram} {k m : ℕ}
    (hk : lam.colLen 0 ≤ k) (hrim : lam.IsRimHook mu) (hcard : lam.card - mu.card = m) :
    ∃! q : ℕ, IsPaddedBoundaryPeelingStep lam mu k m q := by
  obtain ⟨a, b, hab, hrows⟩ := hrim.exists_rimHookRows_eq_Icc
  have hb_col : b < lam.colLen 0 := hrim.lt_colLen_of_rimHookRows_eq_Icc hrows
  have hb : b < k := hb_col.trans_le hk
  have hm : 0 < m := by have := hrim.card_lt; omega
  set q := mu.betaNumber k b
  have hcard_beta := hrim.card_add_betaNumber hrows hb
  have hqm_eq : q + m = lam.betaNumber k a := by omega
  have hqm_lt : q + m < (paddedBoundarySeq lam k).length := by
    rw [hqm_eq, length_paddedBoundarySeq hk, YoungDiagram.betaNumber_def]
    have := lam.rowLen_anti 0 a (Nat.zero_le a); omega
  have hq_lt : q < (paddedBoundarySeq lam k).length := by omega
  have hsq : (paddedBoundarySeq lam k)[q] = true := by
    rw [getElem_paddedBoundarySeq_eq_true_iff hk hq_lt]
    intro i hi
    rcases lt_or_ge i a with hia | hai
    · have := YoungDiagram.betaNumber_eq_of_notMem_rimHookRows (r := k) (i := i) hrim.le
        (by rw [hrows, Finset.mem_Icc]; omega)
      have := mu.betaNumber_lt_betaNumber (by omega : i < b) hb; omega
    · rcases eq_or_lt_of_le hai with rfl | hai'
      · omega
      · rcases le_or_gt i b with hib | hbi
        · have hshift := hrim.betaNumber_eq_betaNumber_succ hrows (by omega : a ≤ i - 1)
            (by omega : i - 1 < b) hb
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub] at hshift
          have := mu.betaNumber_lt_betaNumber (by omega : i - 1 < b) hb; omega
        · have := YoungDiagram.betaNumber_eq_of_notMem_rimHookRows (r := k) (i := i) hrim.le
            (by rw [hrows, Finset.mem_Icc]; omega)
          have := mu.betaNumber_lt_betaNumber hbi hi; omega
  have hsqm : (paddedBoundarySeq lam k)[q + m] = false := by
    have h := getElem_paddedBoundarySeq_betaNumber hk (by omega : a < k)
    simpa only [hqm_eq] using h
  set s' := ((paddedBoundarySeq lam k).set q false).set (q + m) true
  have hstep' : IsPaddedBoundaryPeelingStep lam (ofBoundarySeq s') k m q :=
    ⟨hk, hm, hq_lt, hqm_lt, hsq, hsqm, rfl⟩
  obtain ⟨hcol', hrim', _, a', b', hab', hb', hrows', ha'_beta, hb'_beta, _, hlt', hmid', hgt'⟩ :=
    exists_rows_of_isPaddedBoundaryPeelingStep hstep'
  obtain rfl : a = a' :=
    (lam.injOn_betaNumber k (hab'.trans_lt hb') (hab.trans_lt hb) (ha'_beta.trans hqm_eq)).symm
  obtain rfl : b = b' := by
    rcases lt_trichotomy b' b with hlt_b | rfl | hgt_b
    · have hnot : b ∉ lam.rimHookRows (ofBoundarySeq s') := by rw [hrows', Finset.mem_Icc]; omega
      have hrow_b : (ofBoundarySeq s').rowLen b = lam.rowLen b :=
        YoungDiagram.rowLen_eq_of_notMem_rimHookRows hrim'.le hnot
      have hbeta_b : (ofBoundarySeq s').betaNumber k b = lam.betaNumber k b := by
        simp [YoungDiagram.betaNumber_def, hrow_b]
      have hanti := (ofBoundarySeq s').betaNumber_lt_betaNumber hlt_b hb
      have hqb_mu : q < lam.betaNumber k b := by
        have hb_mem : b ∈ lam.rimHookRows mu := by rw [hrows]; exact Finset.right_mem_Icc.mpr hab
        have hlt_row := YoungDiagram.mem_rimHookRows.mp hb_mem
        dsimp only [q]
        rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def]; omega
      omega
    · rfl
    · have hnot : b' ∉ lam.rimHookRows mu := by rw [hrows, Finset.mem_Icc]; omega
      have hrow_b' : mu.rowLen b' = lam.rowLen b' :=
        YoungDiagram.rowLen_eq_of_notMem_rimHookRows hrim.le hnot
      have hbeta_b' : mu.betaNumber k b' = lam.betaNumber k b' := by
        simp [YoungDiagram.betaNumber_def, hrow_b']
      have hanti := mu.betaNumber_lt_betaNumber hgt_b hb'
      omega
  have hmu_col : mu.colLen 0 ≤ k := by
    by_contra hgt
    have hmem : (k, 0) ∈ mu := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.not_le.mp hgt)
    have := YoungDiagram.mem_iff_lt_colLen.mp (hrim.le hmem)
    omega
  have hb_eq_all : ∀ i < k, (ofBoundarySeq s').betaNumber k i = mu.betaNumber k i := by
    intro i hik
    rcases lt_or_ge i a with hia | hai
    · exact (hlt' i hia).trans (YoungDiagram.betaNumber_eq_of_notMem_rimHookRows (r := k)
        (i := i) hrim.le (by rw [hrows, Finset.mem_Icc]; omega)).symm
    · rcases lt_trichotomy i b with hib | rfl | hbi
      · have hshift := hrim.betaNumber_eq_betaNumber_succ hrows hai hib hb
        exact (hmid' i hai hib).trans hshift.symm
      · exact hb'_beta
      · exact (hgt' i hbi hik).trans (YoungDiagram.betaNumber_eq_of_notMem_rimHookRows (r := k)
          (i := i) hrim.le (by rw [hrows, Finset.mem_Icc]; omega)).symm
  have hmu_eq : ofBoundarySeq s' = mu := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    by_cases hik : i < k
    · have h := hb_eq_all i hik
      rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def] at h
      omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol'.trans (by omega)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hmu_col.trans (by omega))]
  refine ⟨q, hmu_eq ▸ hstep', fun q' hstepq' ↦ ?_⟩
  obtain ⟨_, _, _, a'', b'', hab'', _, hrows'', _, hb''_beta, _, _, _, _⟩ :=
    exists_rows_of_isPaddedBoundaryPeelingStep hstepq'
  obtain rfl : b'' = b := by
    have hmem1 : b'' ∈ lam.rimHookRows mu := by rw [hrows'']; exact Finset.right_mem_Icc.mpr hab''
    have hmem2 : b ∈ lam.rimHookRows mu := by rw [hrows]; exact Finset.right_mem_Icc.mpr hab
    rw [hrows, Finset.mem_Icc] at hmem1
    rw [hrows'', Finset.mem_Icc] at hmem2
    omega
  exact hb''_beta.symm

/-- Equivalence between padded boundary peeling steps and rim-hook removals of size `m`. -/
theorem isPaddedBoundaryPeelingStep_iff_isRimHook {lam mu : YoungDiagram} {k m : ℕ}
    (hk : lam.colLen 0 ≤ k) :
    (∃ q : ℕ, IsPaddedBoundaryPeelingStep lam mu k m q) ↔
      lam.IsRimHook mu ∧ lam.card - mu.card = m :=
  ⟨fun ⟨_, h⟩ ↦ ⟨(exists_rows_of_isPaddedBoundaryPeelingStep h).2.1,
      (exists_rows_of_isPaddedBoundaryPeelingStep h).2.2.1⟩,
    fun ⟨hrim, hcard⟩ ↦
      (existsUnique_isPaddedBoundaryPeelingStep_of_isRimHook hk hrim hcard).exists⟩

/-- Equivalence between canonical boundary-sequence swaps and rim-hook removals of size `m`. -/
theorem isBoundaryPeelingStep_iff_isRimHook (lam mu : YoungDiagram) (m : ℕ) :
    (∃ q : ℕ, IsBoundaryPeelingStep lam mu m q) ↔
      lam.IsRimHook mu ∧ lam.card - mu.card = m :=
  isPaddedBoundaryPeelingStep_iff_isRimHook le_rfl

/-- Row length of `ofBoundarySeq s` expressed via `falseIndices s`. -/
theorem rowLen_ofBoundarySeq_eq {s : List Bool} {i : ℕ} (hi : i < s.count false) :
    (ofBoundarySeq s).rowLen i =
      (falseIndices s)[s.count false - 1 - i]'(by rw [length_falseIndices]; omega) -
        (s.count false - 1 - i) := by
  have hb := betaNumber_ofBoundarySeq hi
  rw [YoungDiagram.betaNumber_def] at hb; omega

/-- Concrete verification of the four boundary-sequence peeling steps reducing
`((4, 3), (2), (1, 1))` through `((4, 3), ⊥, (1, 1))`, `((2, 1), ⊥, (1, 1))`,
`((2, 1), ⊥, ⊥)` to `(⊥, ⊥, ⊥)`. -/
theorem example_peeling_steps :
    let d43 := ofBoundarySeq [true, true, true, false, true, false]
    let d21 := ofBoundarySeq [true, false, true, false]
    let d20 := ofBoundarySeq [true, true, false]
    let d11 := ofBoundarySeq [true, false, false]
    d43.rowLen 0 = 4 ∧ d43.rowLen 1 = 3 ∧ d20.rowLen 0 = 2 ∧
    d11.rowLen 0 = 1 ∧ d11.rowLen 1 = 1 ∧ d21.rowLen 0 = 2 ∧ d21.rowLen 1 = 1 ∧
    boundarySeq d43 = [true, true, true, false, true, false] ∧
    boundarySeq d20 = [true, true, false] ∧
    boundarySeq d11 = [true, false, false] ∧
    boundarySeq d21 = [true, false, true, false] ∧
    IsBoundaryPeelingStep d20 ⊥ 2 0 ∧
    IsBoundaryPeelingStep d43 d21 4 1 ∧
    IsBoundaryPeelingStep d11 ⊥ 2 0 ∧
    IsBoundaryPeelingStep d21 ⊥ 3 0 := by
  intro d43 d21 d20 d11
  have hb43 : boundarySeq d43 = [true, true, true, false, true, false] := by
    rw [boundarySeq_ofBoundarySeq]; decide
  have hb20 : boundarySeq d20 = [true, true, false] := by
    rw [boundarySeq_ofBoundarySeq]; decide
  have hb11 : boundarySeq d11 = [true, false, false] := by
    rw [boundarySeq_ofBoundarySeq]; decide
  have hb21 : boundarySeq d21 = [true, false, true, false] := by
    rw [boundarySeq_ofBoundarySeq]; decide
  refine ⟨by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide,
    by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide,
    by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide,
    by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide,
    by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide,
    by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide,
    by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide,
    hb43, hb20, hb11, hb21, ?_, ?_, ?_, ?_⟩
  · rw [isBoundaryPeelingStep_def, isPaddedBoundaryPeelingStep_def, ← boundarySeq_def, hb20]
    refine ⟨le_rfl, by omega, by simp, by simp, rfl, rfl, ?_⟩
    rw [← ofBoundarySeq_boundarySeq (ofBoundarySeq _), boundarySeq_ofBoundarySeq,
      ← ofBoundarySeq_boundarySeq ⊥, boundarySeq_bot]
    congr 1
  · rw [isBoundaryPeelingStep_def, isPaddedBoundaryPeelingStep_def, ← boundarySeq_def, hb43]
    refine ⟨le_rfl, by omega, by simp, by simp, rfl, rfl, ?_⟩
    rw [← ofBoundarySeq_boundarySeq (ofBoundarySeq _), boundarySeq_ofBoundarySeq,
      ← ofBoundarySeq_boundarySeq d21, hb21]
    congr 1
  · rw [isBoundaryPeelingStep_def, isPaddedBoundaryPeelingStep_def, ← boundarySeq_def, hb11]
    refine ⟨le_rfl, by omega, by simp, by simp, rfl, rfl, ?_⟩
    rw [← ofBoundarySeq_boundarySeq (ofBoundarySeq _), boundarySeq_ofBoundarySeq,
      ← ofBoundarySeq_boundarySeq ⊥, boundarySeq_bot]
    congr 1
  · rw [isBoundaryPeelingStep_def, isPaddedBoundaryPeelingStep_def, ← boundarySeq_def, hb21]
    refine ⟨le_rfl, by omega, by simp, by simp, rfl, rfl, ?_⟩
    rw [← ofBoundarySeq_boundarySeq (ofBoundarySeq _), boundarySeq_ofBoundarySeq,
      ← ofBoundarySeq_boundarySeq ⊥, boundarySeq_bot]
    congr 1

end Papers.arxiv_2107_11899
