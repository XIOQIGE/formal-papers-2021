module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Zawiślak, "The Lehmer factorial norm
   on $S_{n}$", arXiv:2111.03951, https://arxiv.org/abs/2111.03951. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paweł Zawiślak, "The Lehmer factorial norm on
$S_{n}$", arXiv:2111.03951 (v1), https://arxiv.org/abs/2111.03951. Original paper copyright (c)
2021 Paweł Zawiślak, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03951.DirectLimitNorm
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Decomposition Numbers and Distribution of $\mathcal{LF}_2$ on $S_\infty$ (`arXiv:2111.03951`)

This module formalizes Definition `\ref{def:DecompositionNumbers}`, Lemma
`\ref{lem:DecompositionNumbers}`, and Theorem `\ref{thm:Distribution}` from Section 4 of Paweł
Zawiślak, *The Lehmer factorial norm on $S_n$*
(`arXiv:2111.03951v1`):

1. **Decomposition sets and numbers**:
   `blockVal` ($\sum_{p=0}^{l} 2^{m - p}$), `IsValidDecomp`, `validDecompLists`, `decompSet`
   ($S_k(m)$), `decompCount` ($s_k(m) = |S_k(m)|$), `totalDecompCount` ($s(m)$),
   `cumulDecompCount` ($d(m) = \sum_{l=1}^m s(l)$), and the master cons-decomposition recurrence
   `decompCount_rec`.
2. **Support localization**:
   `decompCount_eq_zero_of_gt_log`, `decompCount_eq_zero_of_lt_log_sub_one`,
   `decompCount_eq_zero_of_sum_two_pow`, and `totalDecompCount_eq_tsum`.
3. **Distribution theorem on $S_\infty$**:
   `finite_setOf_lehmerFactorialNormInf_eq` and `ncard_setOf_lehmerFactorialNormInf_eq` proving
   $|\{w \in S_\infty : \mathcal{LF}_2(w) = m\}| = s(m)$ for all $m \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2111_03951.blockVal`, `Papers.arxiv_2111_03951.IsValidDecomp`,
  `Papers.arxiv_2111_03951.validDecompLists`, `Papers.arxiv_2111_03951.decompSet`,
  `Papers.arxiv_2111_03951.decompCount`, `Papers.arxiv_2111_03951.decompCount_rec`,
  `Papers.arxiv_2111_03951.totalDecompCount`, `Papers.arxiv_2111_03951.cumulDecompCount`:
  decomposition sets $S_k(m)$ and decomposition counts $s_k(m), s(m), d(m)$.
- `Papers.arxiv_2111_03951.decompCount_eq_zero_of_sum_two_pow`,
  `Papers.arxiv_2111_03951.totalDecompCount_eq_tsum`: localization of non-zero $s_k(m)$ to
  $k \in \{m_1, m_1 - 1\}$.
- `Papers.arxiv_2111_03951.finite_setOf_lehmerFactorialNormInf_eq`,
  `Papers.arxiv_2111_03951.ncard_setOf_lehmerFactorialNormInf_eq`: fiber finiteness and
  cardinality $|\{w \in S_\infty : \mathcal{LF}_2(w) = m\}| = s(m)$.

## Source correspondence

`arXiv:2111.03951v1`:

- `\label{def:DecompositionNumbers}`: `Papers.arxiv_2111_03951.decompSet`,
  `Papers.arxiv_2111_03951.decompCount`, `Papers.arxiv_2111_03951.totalDecompCount`.
- `\label{lem:DecompositionNumbers}`:
  `Papers.arxiv_2111_03951.decompCount_eq_zero_of_sum_two_pow`,
  `Papers.arxiv_2111_03951.totalDecompCount_eq_tsum`.
- `\label{thm:Distribution}`:
  `Papers.arxiv_2111_03951.finite_setOf_lehmerFactorialNormInf_eq`,
  `Papers.arxiv_2111_03951.ncard_setOf_lehmerFactorialNormInf_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03951

open Equiv Combinatorics.DoubleSchubert

section DecompositionNumbers

/-- The contiguous power-of-two block sum $\sum_{p=0}^{l} 2^{m - p}$ associated with a pair
$(m, l) \in \mathbb{N}^2$. -/
def blockVal (p : ℕ × ℕ) : ℕ :=
  ∑ i ∈ Finset.range (p.2 + 1), 2 ^ (p.1 - i)

@[simp]
theorem blockVal_zero (m : ℕ) : blockVal (m, 0) = 2 ^ m := by
  simp [blockVal]

/-- Closed form $\sum_{p=0}^{l} 2^{m - p} = 2^{m + 1} - 2^{m - l}$ for $l \le m$. -/
theorem blockVal_eq_two_pow_sub {m l : ℕ} (hl : l ≤ m) :
    blockVal (m, l) = 2 ^ (m + 1) - 2 ^ (m - l) := by
  induction l with
  | zero =>
    simp only [blockVal_zero, Nat.sub_zero, pow_succ, Nat.mul_two]
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  | succ l ih =>
    have hl' : l ≤ m := Nat.le_of_succ_le hl
    have hstep : blockVal (m, l + 1) = blockVal (m, l) + 2 ^ (m - (l + 1)) :=
      Finset.sum_range_succ (fun i ↦ 2 ^ (m - i)) (l + 1)
    rw [hstep, ih hl']
    have hsplit : 2 ^ (m - l) = 2 ^ (m - (l + 1)) + 2 ^ (m - (l + 1)) := by
      calc 2 ^ (m - l) = 2 ^ ((m - (l + 1)) + 1) := by congr 1; omega
        _ = 2 ^ (m - (l + 1)) + 2 ^ (m - (l + 1)) := by rw [pow_succ, Nat.mul_two]
    have hle : 2 ^ (m - l) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem blockVal_pos (p : ℕ × ℕ) : 0 < blockVal p := by
  rw [blockVal, Finset.sum_range_succ']
  exact Nat.add_pos_right _ (Nat.two_pow_pos _)

theorem blockVal_le_two_pow_succ_sub_one {m l : ℕ} (hl : l ≤ m) :
    blockVal (m, l) ≤ 2 ^ (m + 1) - 1 := by
  rw [blockVal_eq_two_pow_sub hl]
  have hpos : 1 ≤ 2 ^ (m - l) := Nat.one_le_two_pow
  omega

theorem two_pow_le_blockVal {m l : ℕ} (hl : l ≤ m) :
    2 ^ m ≤ blockVal (m, l) := by
  rw [blockVal_eq_two_pow_sub hl, pow_succ, Nat.mul_two]
  have hle : 2 ^ (m - l) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m l)
  omega

theorem blockVal_strictMono {m l₁ l₂ : ℕ} (hl₁ : l₁ < l₂) (hl₂ : l₂ ≤ m) :
    blockVal (m, l₁) < blockVal (m, l₂) := by
  rw [blockVal_eq_two_pow_sub (le_trans (le_of_lt hl₁) hl₂), blockVal_eq_two_pow_sub hl₂]
  have hlt : 2 ^ (m - l₂) < 2 ^ (m - l₁) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hle : 2 ^ (m - l₁) ≤ 2 ^ (m + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem blockVal_sub_blockVal {m l j : ℕ} (hl : l ≤ j) (hj : j < m) :
    blockVal (m, m - l) - blockVal (m, m - 1 - j) = blockVal (j, j - l) := by
  rw [blockVal_eq_two_pow_sub (Nat.sub_le m l),
    blockVal_eq_two_pow_sub (by omega),
    blockVal_eq_two_pow_sub (Nat.sub_le j l)]
  have heq1 : m - (m - l) = l := by omega
  have heq2 : m - (m - 1 - j) = j + 1 := by omega
  have heq3 : j - (j - l) = l := by omega
  rw [heq1, heq2, heq3]
  have h1 : 2 ^ l ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (j + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Predicate characterizing tuples $((m_1, l_1), \dots, (m_t, l_t)) \in S_k(m)$ from Definition
`\ref{def:DecompositionNumbers}`: $t \ge 1$, $k = m_1 > m_2 > \dots > m_t \ge 0$,
$0 \le l_j \le m_j$, and $\sum_{j=1}^t \sum_{p=0}^{l_j} 2^{m_j - p} = m$. -/
def IsValidDecomp (k m : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  ∃ (l₁ : ℕ) (L' : List (ℕ × ℕ)),
    L = (k, l₁) :: L' ∧
    l₁ ≤ k ∧
    (∀ p ∈ L', p.1 < k ∧ p.2 ≤ p.1) ∧
    (L'.map Prod.fst).Pairwise (· > ·) ∧
    blockVal (k, l₁) + (L'.map blockVal).sum = m

/-- Definition `\ref{def:DecompositionNumbers}`: the set $S_k(m)$ of block decompositions of $m$
with leading exponent $k$. -/
def decompSet (k m : ℕ) : Set (List (ℕ × ℕ)) :=
  {L : List (ℕ × ℕ) | IsValidDecomp k m L}

theorem IsValidDecomp.pos_sum {k m : ℕ} {L : List (ℕ × ℕ)} (h : IsValidDecomp k m L) : 0 < m := by
  rcases h with ⟨l₁, L', -, -, -, -, hsum⟩
  have hpos : 0 < blockVal (k, l₁) := blockVal_pos _
  omega

theorem isValidDecomp_zero_iff (k : ℕ) (L : List (ℕ × ℕ)) : ¬ IsValidDecomp k 0 L :=
  fun h ↦ Nat.ne_of_gt h.pos_sum rfl

/-- Head-tail characterization of `IsValidDecomp k m L`. -/
theorem isValidDecomp_iff_head_tail (k m : ℕ) (L : List (ℕ × ℕ)) :
    IsValidDecomp k m L ↔
      (∃ l₁ ≤ k, blockVal (k, l₁) = m ∧ L = [(k, l₁)]) ∨
      (∃ l₁ ≤ k, blockVal (k, l₁) < m ∧
        ∃ k' < k, ∃ L', IsValidDecomp k' (m - blockVal (k, l₁)) L' ∧ L = (k, l₁) :: L') := by
  constructor
  · rintro ⟨l₁, L', rfl, hl₁, hmem, hpair, hsum⟩
    cases L' with
    | nil =>
      left
      simp only [List.map_nil, List.sum_nil, add_zero] at hsum
      exact ⟨l₁, hl₁, hsum, rfl⟩
    | cons p L'' =>
      right
      rcases p with ⟨k', l₂⟩
      simp only [List.map_cons, List.sum_cons, List.pairwise_cons, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hpair hsum
      have hk' : k' < k := (hmem (k', l₂) List.mem_cons_self).1
      have hl₂ : l₂ ≤ k' := (hmem (k', l₂) List.mem_cons_self).2
      have hpos : 0 < blockVal (k', l₂) + (L''.map blockVal).sum :=
        Nat.add_pos_left (blockVal_pos _) _
      refine ⟨l₁, hl₁, by omega, k', hk', (k', l₂) :: L'', ?_, rfl⟩
      refine ⟨l₂, L'', rfl, hl₂, ?_, hpair.2, by omega⟩
      intro q hq
      exact ⟨hpair.1 q hq, (hmem q (List.mem_cons_of_mem _ hq)).2⟩
  · rintro (⟨l₁, hl₁, hsum, rfl⟩ | ⟨l₁, hl₁, hlt, k', hk', L', htail, rfl⟩)
    · exact ⟨l₁, [], rfl, hl₁, by simp, List.Pairwise.nil, by simp [hsum]⟩
    · rcases htail with ⟨l₂, L'', rfl, hl₂, hmem, hpair, hsum⟩
      refine ⟨l₁, (k', l₂) :: L'', rfl, hl₁, ?_, ?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨hk', hl₂⟩
        · exact ⟨lt_trans (hmem q hq).1 hk', (hmem q hq).2⟩
      · simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂] at hpair ⊢
        exact ⟨fun q hq ↦ (hmem q hq).1, hpair⟩
      · simp only [List.map_cons, List.sum_cons]
        omega

/-- Structurally recursive auxiliary enumerator of block decompositions in $S_k(m)$ of depth at
most $d$. -/
def validDecompListsAux : ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _, _ => []
  | d + 1, k, m =>
    (List.range (k + 1)).flatMap fun l₁ ↦
      if blockVal (k, l₁) = m then
        [[(k, l₁)]]
      else if blockVal (k, l₁) < m then
        (List.range k).flatMap fun k' ↦
          (validDecompListsAux d k' (m - blockVal (k, l₁))).map (fun L' ↦ (k, l₁) :: L')
      else
        []

/-- Computable list of all valid block decompositions in $S_k(m)$. -/
def validDecompLists (k m : ℕ) : List (List (ℕ × ℕ)) :=
  validDecompListsAux (k + 1) k m

theorem validDecompListsAux_eq_of_lt :
    ∀ (d₁ d₂ k m : ℕ), k < d₁ → k < d₂ →
      validDecompListsAux d₁ k m = validDecompListsAux d₂ k m
  | 0, _, _, _, hk₁, _ => absurd hk₁ (Nat.not_lt_zero _)
  | _, 0, _, _, _, hk₂ => absurd hk₂ (Nat.not_lt_zero _)
  | d₁ + 1, d₂ + 1, k, m, hk₁, hk₂ => by
    simp only [validDecompListsAux]
    refine List.flatMap_congr fun l₁ _ ↦ ?_
    split_ifs
    · rfl
    · refine List.flatMap_congr fun k' hk' ↦ ?_
      have hk'_lt : k' < k := List.mem_range.mp hk'
      rw [validDecompListsAux_eq_of_lt d₁ d₂ k' _ (by omega) (by omega)]
    · rfl

theorem validDecompLists_eq_unfold (k m : ℕ) :
    validDecompLists k m =
      (List.range (k + 1)).flatMap fun l₁ ↦
        if blockVal (k, l₁) = m then
          [[(k, l₁)]]
        else if blockVal (k, l₁) < m then
          (List.range k).flatMap fun k' ↦
            (validDecompLists k' (m - blockVal (k, l₁))).map (fun L' ↦ (k, l₁) :: L')
        else
          [] := by
  rw [validDecompLists, validDecompListsAux]
  refine List.flatMap_congr fun l₁ _ ↦ ?_
  split_ifs
  · rfl
  · refine List.flatMap_congr fun k' hk' ↦ ?_
    have hk'_lt : k' < k := List.mem_range.mp hk'
    rw [validDecompLists, validDecompListsAux_eq_of_lt k (k' + 1) k' _ hk'_lt (Nat.lt_succ_self k')]
  · rfl

theorem mem_validDecompListsAux_iff :
    ∀ (d k m : ℕ), k < d → ∀ (L : List (ℕ × ℕ)),
      L ∈ validDecompListsAux d k m ↔ IsValidDecomp k m L
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | d + 1, k, m, hk, L => by
    rw [validDecompListsAux, List.mem_flatMap, isValidDecomp_iff_head_tail]
    constructor
    · rintro ⟨l₁, hl₁_mem, hL⟩
      have hl₁ : l₁ ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hl₁_mem)
      split_ifs at hL with heq hlt
      · left
        simp only [List.mem_singleton] at hL
        exact ⟨l₁, hl₁, heq, hL⟩
      · right
        rw [List.mem_flatMap] at hL
        rcases hL with ⟨k', hk'_mem, hL'⟩
        have hk' : k' < k := List.mem_range.mp hk'_mem
        rw [List.mem_map] at hL'
        rcases hL' with ⟨L', hL'_in, rfl⟩
        exact ⟨l₁, hl₁, hlt, k', hk', L',
          (mem_validDecompListsAux_iff d k' _ (by omega) _).mp hL'_in, rfl⟩
      · simp at hL
    · rintro (⟨l₁, hl₁, heq, rfl⟩ | ⟨l₁, hl₁, hlt, k', hk', L', htail, rfl⟩)
      · refine ⟨l₁, List.mem_range.mpr (Nat.lt_succ_of_le hl₁), ?_⟩
        rw [ite_eq_left heq]
        simp
      · refine ⟨l₁, List.mem_range.mpr (Nat.lt_succ_of_le hl₁), ?_⟩
        rw [ite_eq_right (Nat.ne_of_lt hlt), ite_eq_left hlt, List.mem_flatMap]
        refine ⟨k', List.mem_range.mpr hk', List.mem_map.mpr ?_⟩
        exact ⟨L', (mem_validDecompListsAux_iff d k' _ (by omega) _).mpr htail, rfl⟩

theorem mem_validDecompLists_iff (k m : ℕ) (L : List (ℕ × ℕ)) :
    L ∈ validDecompLists k m ↔ IsValidDecomp k m L :=
  mem_validDecompListsAux_iff (k + 1) k m (Nat.lt_succ_self k) L

theorem validDecompLists_nodup (k m : ℕ) : (validDecompLists k m).Nodup := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    rw [validDecompLists_eq_unfold, List.nodup_flatMap]
    refine ⟨fun l₁ _ ↦ ?_, ?_⟩
    · split_ifs with heq hlt
      · exact List.nodup_singleton _
      · rw [List.nodup_flatMap]
        refine ⟨fun k' hk' ↦ (ih k' (List.mem_range.mp hk') _).map List.cons_injective, ?_⟩
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        change List.Disjoint _ _
        rw [List.disjoint_left]
        intro L hL₁ hL₂
        rw [List.mem_map] at hL₁ hL₂
        rcases hL₁ with ⟨L₁, hL₁_in, rfl⟩
        rcases hL₂ with ⟨L₂, hL₂_in, hcons⟩
        injection hcons with _ htail
        rw [← htail] at hL₁_in
        have hv₁ := (mem_validDecompLists_iff _ _ L₂).mp hL₁_in
        have hv₂ := (mem_validDecompLists_iff _ _ L₂).mp hL₂_in
        rcases hv₁ with ⟨l₂, L'', rfl, -, -, -, -⟩
        rcases hv₂ with ⟨l₂', L''', hL''', -, -, -, -⟩
        injection hL''' with hp
        have heq_idx : (List.range k)[i] = (List.range k)[j] := congrArg Prod.fst hp
        simp only [List.getElem_range] at heq_idx
        omega
      · exact List.nodup_nil
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro L hL₁ hL₂
      have hhead : ∀ (l₁ : ℕ) (L₀ : List (ℕ × ℕ)),
          L₀ ∈ (if blockVal (k, l₁) = m then [[(k, l₁)]]
            else if blockVal (k, l₁) < m then
              (List.range k).flatMap fun k' ↦
                (validDecompLists k' (m - blockVal (k, l₁))).map (fun L' ↦ (k, l₁) :: L')
            else []) →
          ∃ L', L₀ = (k, l₁) :: L' := by
        intro l₁ L₀ hL₀
        split_ifs at hL₀
        · simp only [List.mem_singleton] at hL₀
          exact ⟨[], hL₀⟩
        · rw [List.mem_flatMap] at hL₀
          rcases hL₀ with ⟨_, _, hL₀'⟩
          rw [List.mem_map] at hL₀'
          rcases hL₀' with ⟨L', _, rfl⟩
          exact ⟨L', rfl⟩
        · simp at hL₀
      rcases hhead _ L hL₁ with ⟨L', hL₁_eq⟩
      rcases hhead _ L hL₂ with ⟨L'', hL₂_eq⟩
      rw [hL₁_eq] at hL₂_eq
      injection hL₂_eq with hp
      have heq_idx : (List.range (k + 1))[i] = (List.range (k + 1))[j] := congrArg Prod.snd hp
      simp only [List.getElem_range] at heq_idx
      omega

theorem decompSet_eq_toFinset (k m : ℕ) :
    decompSet k m = (validDecompLists k m).toFinset := by
  ext L
  simp [decompSet, mem_validDecompLists_iff]

theorem decompSet_finite (k m : ℕ) : (decompSet k m).Finite := by
  rw [decompSet_eq_toFinset]
  exact Finset.finite_toSet _

/-- Definition `\ref{def:DecompositionNumbers}`: the decomposition number $s_k(m) = |S_k(m)|$. -/
noncomputable def decompCount (k m : ℕ) : ℕ :=
  (decompSet k m).ncard

theorem decompCount_eq_length (k m : ℕ) :
    decompCount k m = (validDecompLists k m).length := by
  rw [decompCount, decompSet_eq_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (validDecompLists_nodup k m)]

@[simp]
theorem decompCount_zero (k : ℕ) : decompCount k 0 = 0 := by
  rw [decompCount, decompSet]
  have hemp : {L : List (ℕ × ℕ) | IsValidDecomp k 0 L} = ∅ := by
    ext L
    simp [isValidDecomp_zero_iff]
  rw [hemp, Set.ncard_empty]

theorem list_range_map_sum_eq (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]

/-- Master cons-decomposition recurrence for `decompCount k m`. -/
theorem decompCount_rec (k m : ℕ) :
    decompCount k m =
      (∑ l₁ ∈ Finset.range (k + 1), if blockVal (k, l₁) = m then 1 else 0) +
      ∑ l₁ ∈ Finset.range (k + 1),
        if blockVal (k, l₁) < m then
          ∑ k' ∈ Finset.range k, decompCount k' (m - blockVal (k, l₁))
        else 0 := by
  rw [decompCount_eq_length, validDecompLists_eq_unfold, List.length_flatMap,
    list_range_map_sum_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  by_cases heq : blockVal (k, l₁) = m
  · rw [ite_eq_left heq, ite_eq_left heq, ite_eq_right (by omega : ¬ blockVal (k, l₁) < m)]
    simp
  · by_cases hlt : blockVal (k, l₁) < m
    · rw [ite_eq_right heq, ite_eq_left hlt, ite_eq_right heq, ite_eq_left hlt, zero_add,
        List.length_flatMap, ← list_range_map_sum_eq]
      congr 1
      refine List.map_congr_left fun k' _ ↦ ?_
      rw [List.length_map, decompCount_eq_length]
    · rw [ite_eq_right heq, ite_eq_right hlt, ite_eq_right heq, ite_eq_right hlt]
      simp

/-- The total decomposition count $s(m)$ from Section 4: $s(0) = 1$ and
$s(m) = \sum_{k=0}^{\lfloor \log_2 m \rfloor} s_k(m)$ for $m > 0$. -/
noncomputable def totalDecompCount (m : ℕ) : ℕ :=
  if m = 0 then 1 else ∑ k ∈ Finset.range (Nat.log 2 m + 1), decompCount k m

theorem totalDecompCount_def (m : ℕ) :
    totalDecompCount m =
      if m = 0 then 1 else ∑ k ∈ Finset.range (Nat.log 2 m + 1), decompCount k m := rfl

/-- The cumulative decomposition count $d(m) = \sum_{l=1}^{m} s(l)$ from Figure
`\ref{fig:graphs}`. -/
noncomputable def cumulDecompCount (m : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 m, totalDecompCount l

theorem cumulDecompCount_def (m : ℕ) :
    cumulDecompCount m = ∑ l ∈ Finset.Icc 1 m, totalDecompCount l := rfl

end DecompositionNumbers

section DecompositionLemma

/-- Upper support bound in Lemma `\ref{lem:DecompositionNumbers}`: if $m > 0$ and
$k > \lfloor \log_2 m \rfloor$, then $s_k(m) = 0$. -/
theorem decompCount_eq_zero_of_gt_log {m k : ℕ} (_hm : 0 < m) (hk : Nat.log 2 m < k) :
    decompCount k m = 0 := by
  rw [decompCount, decompSet]
  have hemp : {L : List (ℕ × ℕ) | IsValidDecomp k m L} = ∅ := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨l₁, L', -, hl₁, -, -, hsum⟩
    have h1 : 2 ^ k ≤ blockVal (k, l₁) := two_pow_le_blockVal hl₁
    have h2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    have h3 : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  rw [hemp, Set.ncard_empty]

/-- Auxiliary upper bound $\sum_{i=0}^{k} (2^{i+1} - 1) = 2^{k+2} - (k + 2) < 2^{k+2}$ used in
Lemma `\ref{lem:DecompositionNumbers}`. -/
theorem sum_two_pow_succ_sub_one_lt (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (2 ^ (i + 1) - 1)) < 2 ^ (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ (2 : ℕ) (k + 2), Nat.mul_two]
    have hle : 2 ^ (k + 1 + 1) - 1 ≤ 2 ^ (k + 2) := Nat.sub_le _ _
    omega

/-- Lower support bound in Lemma `\ref{lem:DecompositionNumbers}`: if $m > 0$ and
$k < \lfloor \log_2 m \rfloor - 1$, then $s_k(m) = 0$. -/
theorem decompCount_eq_zero_of_lt_log_sub_one {m k : ℕ} (hm : 0 < m) (hk : k + 1 < Nat.log 2 m) :
    decompCount k m = 0 := by
  rw [decompCount, decompSet]
  have hemp : {L : List (ℕ × ℕ) | IsValidDecomp k m L} = ∅ := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨l₁, L', -, hl₁, hmem, hpair, hsum⟩
    have hall : ∀ p ∈ (k, l₁) :: L', p.1 ≤ k ∧ p.2 ≤ p.1 := by
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨le_rfl, hl₁⟩
      · exact ⟨le_of_lt (hmem p hp).1, (hmem p hp).2⟩
    have hnodup : (((k, l₁) :: L').map Prod.fst).Nodup := by
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      exact ⟨fun p hp hpk ↦ Nat.ne_of_lt (hmem p hp).1 hpk, hpair.nodup⟩
    have hbound : (((k, l₁) :: L').map blockVal).sum ≤
        ∑ i ∈ Finset.range (k + 1), (2 ^ (i + 1) - 1) := by
      have hle_sum : (((k, l₁) :: L').map blockVal).sum ≤
          (((k, l₁) :: L').map (fun p ↦ 2 ^ (p.1 + 1) - 1)).sum :=
        List.sum_le_sum fun p hp ↦ blockVal_le_two_pow_succ_sub_one (hall p hp).2
      have hsub : (((k, l₁) :: L').map Prod.fst).toFinset ⊆ Finset.range (k + 1) := by
        intro i hi
        rw [List.mem_toFinset, List.mem_map] at hi
        rcases hi with ⟨p, hp, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hall p hp).1)
      have hmap1 : (((k, l₁) :: L').map (fun p ↦ 2 ^ (p.1 + 1) - 1)).sum =
          ((((k, l₁) :: L').map Prod.fst).map (fun i ↦ 2 ^ (i + 1) - 1)).sum := by
        rw [List.map_map]
        rfl
      rw [hmap1, ← List.sum_toFinset (fun i ↦ 2 ^ (i + 1) - 1) hnodup] at hle_sum
      exact le_trans hle_sum (Finset.sum_le_sum_of_subset hsub)
    have hlt1 : (((k, l₁) :: L').map blockVal).sum < 2 ^ (k + 2) :=
      lt_of_le_of_lt hbound (sum_two_pow_succ_sub_one_lt k)
    have hle2 : 2 ^ (k + 2) ≤ 2 ^ (Nat.log 2 m) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hle3 : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (Nat.ne_of_gt hm)
    simp only [List.map_cons, List.sum_cons] at hlt1
    omega
  rw [hemp, Set.ncard_empty]

/-- Binary-expansion characterization of $\lfloor \log_2 m \rfloor$: if
$m = \sum_{j=1}^s 2^{m_j}$ with $m_1 > m_2 > \dots > m_s \ge 0$, then
$\lfloor \log_2 m \rfloor = m_1$. -/
theorem nat_log_two_eq_head_of_strictMono_two_pow {m₁ : ℕ} {ms : List ℕ}
    (hchain : (m₁ :: ms).Pairwise (· > ·)) :
    Nat.log 2 (((m₁ :: ms).map (fun e ↦ 2 ^ e)).sum) = m₁ := by
  have hge : 2 ^ m₁ ≤ ((m₁ :: ms).map (fun e ↦ 2 ^ e)).sum := by
    simp
  have hlt : ((m₁ :: ms).map (fun e ↦ 2 ^ e)).sum < 2 ^ (m₁ + 1) := by
    simp only [List.pairwise_cons] at hchain
    have hsub : ms.toFinset ⊆ Finset.range m₁ := by
      intro i hi
      exact Finset.mem_range.mpr (hchain.1 i (List.mem_toFinset.mp hi))
    have hsum : (ms.map (fun e ↦ 2 ^ e)).sum = ∑ i ∈ ms.toFinset, 2 ^ i := by
      rw [← List.sum_toFinset (fun e ↦ 2 ^ e) hchain.2.nodup]
    have hgeo : ∀ d : ℕ, ∑ i ∈ Finset.range d, 2 ^ i < 2 ^ d := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, pow_succ, Nat.mul_two]
        omega
    have hgeo_m₁ := hgeo m₁
    simp only [List.map_cons, List.sum_cons, hsum, pow_succ, Nat.mul_two]
    have hle_fin := Finset.sum_le_sum_of_subset (f := fun i ↦ 2 ^ i) hsub
    omega
  have hpos : ((m₁ :: ms).map (fun e ↦ 2 ^ e)).sum ≠ 0 := by
    have : 0 < 2 ^ m₁ := Nat.two_pow_pos m₁
    omega
  exact le_antisymm
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpos hlt))
    (Nat.le_log_of_pow_le (by omega) hge)

/-- Lemma `\ref{lem:DecompositionNumbers}`: if $m = \sum_{j=1}^s 2^{m_j}$ for natural numbers
$m_1 > m_2 > \dots > m_s \ge 0$, then $s_k(m) = 0$ for all $k \ne m_1, m_1 - 1$. -/
theorem decompCount_eq_zero_of_sum_two_pow {m₁ : ℕ} {ms : List ℕ}
    (hchain : (m₁ :: ms).Pairwise (· > ·)) {k : ℕ} (hk1 : k ≠ m₁) (hk2 : k ≠ m₁ - 1) :
    decompCount k (((m₁ :: ms).map (fun e ↦ 2 ^ e)).sum) = 0 := by
  set m := ((m₁ :: ms).map (fun e ↦ 2 ^ e)).sum
  have hm : 0 < m := by
    have : 0 < 2 ^ m₁ := Nat.two_pow_pos m₁
    simp only [m, List.map_cons, List.sum_cons]
    omega
  have hlog : Nat.log 2 m = m₁ := nat_log_two_eq_head_of_strictMono_two_pow hchain
  rcases lt_trichotomy k m₁ with hlt | rfl | hgt
  · apply decompCount_eq_zero_of_lt_log_sub_one hm
    rw [hlog]
    omega
  · exact absurd rfl hk1
  · apply decompCount_eq_zero_of_gt_log hm
    rw [hlog]
    exact hgt

/-- Infinite-series equivalence $s(m) = \sum_{k=0}^\infty s_k(m)$ for $m > 0$ following Lemma
`\ref{lem:DecompositionNumbers}`. -/
theorem totalDecompCount_eq_tsum {m : ℕ} (hm : 0 < m) :
    totalDecompCount m = ∑' k : ℕ, decompCount k m := by
  rw [totalDecompCount, ite_eq_right (Nat.ne_of_gt hm)]
  symm
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact decompCount_eq_zero_of_gt_log hm (Nat.lt_of_succ_le hk)

end DecompositionLemma

section DistributionTheorem

/-- Block decomposition extracted from the non-zero reversed Lehmer code entries of $w \in S_\infty$
below bound $B$. -/
noncomputable def permToDecomp (B : ℕ) (w : SymmInf) : List (ℕ × ℕ) :=
  ((List.range B).reverse.filter (fun i ↦ 1 ≤ i ∧ 0 < infRevCode w i)).map
    (fun i ↦ (i - 1, infRevCode w i - 1))

/-- Reversed Lehmer code sequence constructed from a block decomposition $L$. -/
def decompToCode (L : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  match L.find? (fun p ↦ p.1 + 1 = i) with
  | some p => p.2 + 1
  | none => 0

theorem infRevCode_eq_zero_of_lehmerFactorialNormInf_eq {w : SymmInf} {m i : ℕ}
    (hw : lehmerFactorialNormInf w = m) (hi : Nat.log 2 m + 2 ≤ i) :
    infRevCode w i = 0 := by
  by_contra hne
  have hpos : 1 ≤ infRevCode w i := Nat.pos_of_ne_zero hne
  obtain ⟨N₀, hN₀⟩ := infRevCode_eventually_zero w
  let N := max N₀ (i + 1)
  have hN : ∀ j ≥ N, infRevCode w j = 0 := fun j hj ↦ hN₀ j (le_trans (le_max_left _ _) hj)
  have hsum := lehmerFactorialNormInf_eq_sum_range hN
  have himem : i ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))
  have hterm_le : 2 ^ i - 2 ^ (i - infRevCode w i) ≤ lehmerFactorialNormInf w := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun j ↦ 2 ^ j - 2 ^ (j - infRevCode w j))
      (fun _ _ ↦ Nat.zero_le _) himem
  have hsub_le : 2 ^ (i - infRevCode w i) ≤ 2 ^ (i - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_i : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
    calc 2 ^ i = 2 ^ ((i - 1) + 1) := by congr 1; omega
      _ = 2 ^ (i - 1) + 2 ^ (i - 1) := by rw [pow_succ, Nat.mul_two]
  have hdiff : 2 ^ (i - 1) ≤ 2 ^ i - 2 ^ (i - infRevCode w i) := by omega
  have hlog : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hpow_ge : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ (i - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hchain : 2 ^ (Nat.log 2 m + 1) ≤ lehmerFactorialNormInf w :=
    le_trans hpow_ge (le_trans hdiff hterm_le)
  omega

theorem permToDecomp_mem_decompSet {m : ℕ} (hm : 0 < m) {w : SymmInf}
    (hw : lehmerFactorialNormInf w = m) :
    ∃ k < Nat.log 2 m + 1, permToDecomp (Nat.log 2 m + 2) w ∈ decompSet k m := by
  set B := Nat.log 2 m + 2
  have hB : ∀ i ≥ B, infRevCode w i = 0 := fun i hi ↦
    infRevCode_eq_zero_of_lehmerFactorialNormInf_eq hw hi
  set filt := (List.range B).reverse.filter (fun i ↦ 1 ≤ i ∧ 0 < infRevCode w i)
  have hfilt_ne : filt ≠ [] := by
    intro hemp
    have hw1 : w = 1 := by
      rw [← lehmerFactorialNormInf_eq_zero_iff, lehmerFactorialNormInf_eq_sum_range hB]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases eq_or_ne i 0 with rfl | hi0
      · have h0 : infRevCode w 0 = 0 := Nat.eq_zero_of_le_zero (infRevCode_le w 0)
        simp [h0]
      · have hnot : i ∉ filt := by simp [hemp]
        simp only [filt, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq,
          not_and, not_lt] at hnot
        have hzero : infRevCode w i = 0 :=
          Nat.eq_zero_of_le_zero (hnot (Finset.mem_range.mp hi) (Nat.pos_of_ne_zero hi0))
        simp [hzero]
    rw [hw1, lehmerFactorialNormInf_one] at hw
    omega
  have hfilt_pair : filt.Pairwise (· > ·) :=
    (List.pairwise_reverse.mpr List.pairwise_lt_range).filter _
  have hfilt_mem : ∀ i ∈ filt, i < B ∧ 1 ≤ i ∧ 0 < infRevCode w i := by
    intro i hi
    simp only [filt, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at hi
    exact ⟨hi.1, hi.2.1, hi.2.2⟩
  have hsum_eq : (filt.map (fun i ↦ blockVal (i - 1, infRevCode w i - 1))).sum = m := by
    have hmap : filt.map (fun i ↦ blockVal (i - 1, infRevCode w i - 1)) =
        filt.map (fun i ↦ 2 ^ i - 2 ^ (i - infRevCode w i)) := by
      refine List.map_congr_left fun i hi ↦ ?_
      rcases hfilt_mem i hi with ⟨_, hi1, hcode⟩
      have hle : infRevCode w i - 1 ≤ i - 1 := by
        have := infRevCode_le w i
        omega
      rw [blockVal_eq_two_pow_sub hle]
      have e1 : i - 1 + 1 = i := by omega
      have e2 : i - 1 - (infRevCode w i - 1) = i - infRevCode w i := by omega
      rw [e1, e2]
    rw [hmap]
    have hnodup : filt.Nodup := hfilt_pair.nodup
    rw [← List.sum_toFinset (fun i ↦ 2 ^ i - 2 ^ (i - infRevCode w i)) hnodup, ← hw,
      lehmerFactorialNormInf_eq_sum_range hB]
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
    · rw [List.mem_toFinset] at hi
      exact Finset.mem_range.mpr (hfilt_mem i hi).1
    · rw [List.mem_toFinset] at hnot
      rcases eq_or_ne i 0 with rfl | hi0
      · have h0 : infRevCode w 0 = 0 := Nat.eq_zero_of_le_zero (infRevCode_le w 0)
        simp [h0]
      · simp only [filt, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq,
          not_and, not_lt] at hnot
        have hzero : infRevCode w i = 0 :=
          Nat.eq_zero_of_le_zero (hnot (Finset.mem_range.mp hi) (Nat.pos_of_ne_zero hi0))
        simp [hzero]
  cases hfilt : filt with
  | nil => exact absurd hfilt hfilt_ne
  | cons i₁ filt' =>
    have hi₁ : i₁ ∈ filt := by rw [hfilt]; exact List.mem_cons_self
    rcases hfilt_mem i₁ hi₁ with ⟨hi₁_B, hi₁_1, hi₁_pos⟩
    have hi₁_le : infRevCode w i₁ ≤ i₁ := infRevCode_le w i₁
    refine ⟨i₁ - 1, by omega, ?_⟩
    rw [decompSet, Set.mem_ofPred_eq]
    refine ⟨infRevCode w i₁ - 1,
      filt'.map (fun i ↦ (i - 1, infRevCode w i - 1)),
      ?_, by omega, ?_, ?_, ?_⟩
    · rw [permToDecomp]
      change (filt.map (fun i ↦ (i - 1, infRevCode w i - 1))) = _
      rw [hfilt, List.map_cons]
    · intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨i, hi, rfl⟩
      have hi_in : i ∈ filt := by rw [hfilt]; exact List.mem_cons_of_mem _ hi
      rcases hfilt_mem i hi_in with ⟨_, hi_1, _⟩
      have hi_lt : i < i₁ := by
        rw [hfilt, List.pairwise_cons] at hfilt_pair
        exact hfilt_pair.1 i hi
      have hcode_le : infRevCode w i ≤ i := infRevCode_le w i
      exact ⟨by omega, by omega⟩
    · rw [hfilt, List.pairwise_cons] at hfilt_pair
      rw [List.map_map]
      refine List.Pairwise.map (fun i ↦ i - 1) (fun {a b} h ↦ h)
        (hfilt_pair.2.imp_of_mem fun {a b} _ hb (hab : a > b) ↦ ?_)
      have hb_in : b ∈ filt := by rw [hfilt]; exact List.mem_cons_of_mem _ hb
      have hb1 : 1 ≤ b := (hfilt_mem b hb_in).2.1
      omega
    · have hsum' : ((i₁ :: filt').map (fun i ↦ blockVal (i - 1, infRevCode w i - 1))).sum = m := by
        rw [← hfilt]
        exact hsum_eq
      simp only [List.map_cons, List.sum_cons, List.map_map] at hsum' ⊢
      exact hsum'

theorem eq_of_mem_of_nodup_map_fst :
    ∀ {L : List (ℕ × ℕ)}, (L.map Prod.fst).Nodup →
      ∀ {p q : ℕ × ℕ}, p ∈ L → q ∈ L → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => absurd hp List.not_mem_nil
  | r :: rs, hnodup, p, q, hp, hq, hfst => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnodup
    simp only [List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exact absurd hfst.symm (hnodup.1 q hq)
    · exact absurd hfst (hnodup.1 p hp)
    · exact eq_of_mem_of_nodup_map_fst hnodup.2 hp hq hfst

theorem decompToCode_spec {B k m : ℕ} (hk : k + 1 < B) {L : List (ℕ × ℕ)}
    (hL : IsValidDecomp k m L) :
    (∀ i : ℕ, decompToCode L i ≤ i) ∧
    (∀ i ≥ B, decompToCode L i = 0) ∧
    (∀ p ∈ L, decompToCode L (p.1 + 1) = p.2 + 1) ∧
    (∀ i : ℕ, (∀ p ∈ L, p.1 + 1 ≠ i) → decompToCode L i = 0) := by
  rcases hL with ⟨l₁, L', rfl, hl₁, hmem, hpair, -⟩
  have hall : ∀ p ∈ (k, l₁) :: L', p.1 ≤ k ∧ p.2 ≤ p.1 := by
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨le_rfl, hl₁⟩
    · exact ⟨le_of_lt (hmem p hp).1, (hmem p hp).2⟩
  have hnodup : (((k, l₁) :: L').map Prod.fst).Nodup := by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun p hp hpk ↦ Nat.ne_of_lt (hmem p hp).1 hpk, hpair.nodup⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [decompToCode]
    cases hfind : ((k, l₁) :: L').find? (fun (p : ℕ × ℕ) ↦ decide (p.1 + 1 = i)) with
    | none => exact Nat.zero_le i
    | some p =>
      dsimp only
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 + 1 = i :=
        of_decide_eq_true (List.find?_some (p := fun (p : ℕ × ℕ) ↦ decide (p.1 + 1 = i)) hfind)
      have hp_le := (hall p hp_mem).2
      omega
  · intro i hi
    rw [decompToCode]
    cases hfind : ((k, l₁) :: L').find? (fun (p : ℕ × ℕ) ↦ decide (p.1 + 1 = i)) with
    | none => rfl
    | some p =>
      dsimp only
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 + 1 = i :=
        of_decide_eq_true (List.find?_some (p := fun (p : ℕ × ℕ) ↦ decide (p.1 + 1 = i)) hfind)
      have hp_k := (hall p hp_mem).1
      omega
  · intro p hp
    rw [decompToCode]
    cases hfind : ((k, l₁) :: L').find? (fun (q : ℕ × ℕ) ↦ decide (q.1 + 1 = p.1 + 1)) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind p hp
      simp at hnone
    | some q =>
      dsimp only
      have hq_mem := List.mem_of_find?_eq_some hfind
      have hq_eq : q.1 + 1 = p.1 + 1 :=
        of_decide_eq_true
          (List.find?_some (p := fun (q : ℕ × ℕ) ↦ decide (q.1 + 1 = p.1 + 1)) hfind)
      have hfst : q.1 = p.1 := by omega
      have hqp : q = p := eq_of_mem_of_nodup_map_fst hnodup hq_mem hp hfst
      rw [hqp]
  · intro i hi
    rw [decompToCode]
    cases hfind : ((k, l₁) :: L').find? (fun (p : ℕ × ℕ) ↦ decide (p.1 + 1 = i)) with
    | none => rfl
    | some p =>
      exfalso
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 + 1 = i :=
        of_decide_eq_true (List.find?_some (p := fun (p : ℕ × ℕ) ↦ decide (p.1 + 1 = i)) hfind)
      exact hi p hp_mem hp_eq

/-- Inverse map sending a valid decomposition list `L` to a permutation in `SymmInf` whose
infinite reversed Lehmer code encodes `L` (and `1` outside valid decompositions). -/
noncomputable def decompToPerm (L : List (ℕ × ℕ)) : SymmInf := by
  classical
  exact if h : ∃ (k m : ℕ), IsValidDecomp k m L then
    let k := Classical.choose h
    let m := Classical.choose (Classical.choose_spec h)
    have hL : IsValidDecomp k m L := Classical.choose_spec (Classical.choose_spec h)
    have hspec := decompToCode_spec (Nat.lt_succ_self (k + 1)) hL
    Classical.choose (exists_infRevCode_eq hspec.1 hspec.2.1)
  else
    1

theorem infRevCode_decompToPerm {k m : ℕ} {L : List (ℕ × ℕ)} (hL : IsValidDecomp k m L) :
    infRevCode (decompToPerm L) = decompToCode L := by
  classical
  have hex : ∃ (k' m' : ℕ), IsValidDecomp k' m' L := ⟨k, m, hL⟩
  rw [decompToPerm, dite_eq_left hex]
  have hspec := decompToCode_spec (Nat.lt_succ_self (Classical.choose hex + 1))
    (Classical.choose_spec (Classical.choose_spec hex))
  exact Classical.choose_spec (exists_infRevCode_eq hspec.1 hspec.2.1)

theorem lehmerFactorialNormInf_decompToPerm {k m : ℕ} {L : List (ℕ × ℕ)}
    (hL : IsValidDecomp k m L) :
    lehmerFactorialNormInf (decompToPerm L) = m := by
  let B := k + 2
  have hspec := decompToCode_spec (Nat.lt_succ_self (k + 1)) hL
  have hB : ∀ i ≥ B, infRevCode (decompToPerm L) i = 0 := fun i hi ↦ by
    rw [infRevCode_decompToPerm hL]
    exact hspec.2.1 i hi
  rw [lehmerFactorialNormInf_eq_sum_range hB]
  rcases hL with ⟨l₁, L', rfl, hl₁, hmem, hpair, hsum⟩
  have hL' : IsValidDecomp k m ((k, l₁) :: L') := ⟨l₁, L', rfl, hl₁, hmem, hpair, hsum⟩
  let M := (k, l₁) :: L'
  have hnodup : (M.map Prod.fst).Nodup := by
    simp only [M, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun p hp hpk ↦ Nat.ne_of_lt (hmem p hp).1 hpk, hpair.nodup⟩
  have hsupp : ∑ i ∈ Finset.range B, (2 ^ i - 2 ^ (i - infRevCode (decompToPerm M) i)) =
      ∑ p ∈ M.toFinset, (2 ^ (p.1 + 1) - 2 ^ (p.1 + 1 - (p.2 + 1))) := by
    refine Finset.sum_bij_ne_zero
      (fun i _ _ ↦ (i - 1, infRevCode (decompToPerm M) i - 1)) ?_ ?_ ?_ ?_
    · intro i _ hne
      rw [infRevCode_decompToPerm hL'] at hne ⊢
      by_cases hex : ∃ p ∈ M, p.1 + 1 = i
      · rcases hex with ⟨p, hp, rfl⟩
        rw [hspec.2.2.1 p hp, Nat.add_sub_cancel, Nat.add_sub_cancel]
        exact List.mem_toFinset.mpr hp
      · push Not at hex
        rw [hspec.2.2.2 i hex, Nat.sub_zero, Nat.sub_self] at hne
        exact absurd rfl hne
    · intro i₁ _ hne₁ i₂ _ hne₂ heq
      have hi_eq : i₁ - 1 = i₂ - 1 := congrArg Prod.fst heq
      rw [infRevCode_decompToPerm hL'] at hne₁ hne₂
      rcases eq_or_ne i₁ 0 with rfl | hi₁0
      · rw [Nat.eq_zero_of_le_zero (hspec.1 0)] at hne₁
        simp at hne₁
      · rcases eq_or_ne i₂ 0 with rfl | hi₂0
        · rw [Nat.eq_zero_of_le_zero (hspec.1 0)] at hne₂
          simp at hne₂
        · omega
    · intro p hp _
      have hpM : p ∈ M := List.mem_toFinset.mp hp
      have hp_k : p.1 ≤ k := by
        simp only [M, List.mem_cons] at hpM
        rcases hpM with rfl | hpM
        · exact le_rfl
        · exact le_of_lt (hmem p hpM).1
      have hp_le : p.2 ≤ p.1 := by
        simp only [M, List.mem_cons] at hpM
        rcases hpM with rfl | hpM
        · exact hl₁
        · exact (hmem p hpM).2
      have hne_val : 2 ^ (p.1 + 1) - 2 ^ (p.1 + 1 - (p.2 + 1)) ≠ 0 := by
        have hlt : 2 ^ (p.1 + 1 - (p.2 + 1)) < 2 ^ (p.1 + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      refine ⟨p.1 + 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · rw [infRevCode_decompToPerm hL', hspec.2.2.1 p hpM]
        exact hne_val
      · rw [infRevCode_decompToPerm hL', hspec.2.2.1 p hpM,
          Nat.add_sub_cancel, Nat.add_sub_cancel]
    · intro i _ hne
      rw [infRevCode_decompToPerm hL'] at hne ⊢
      by_cases hex : ∃ p ∈ M, p.1 + 1 = i
      · rcases hex with ⟨p, hp, rfl⟩
        rw [hspec.2.2.1 p hp]
        rfl
      · push Not at hex
        rw [hspec.2.2.2 i hex, Nat.sub_zero, Nat.sub_self] at hne
        exact absurd rfl hne
  rw [hsupp]
  have hnodupM : M.Nodup := hnodup.of_map Prod.fst
  rw [List.sum_toFinset (fun p ↦ 2 ^ (p.1 + 1) - 2 ^ (p.1 + 1 - (p.2 + 1))) hnodupM]
  have hmap_eq : M.map blockVal = M.map (fun p ↦ 2 ^ (p.1 + 1) - 2 ^ (p.1 + 1 - (p.2 + 1))) := by
    refine List.map_congr_left fun p hp ↦ ?_
    have hp_le : p.2 ≤ p.1 := by
      simp only [M, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hl₁
      · exact (hmem p hp).2
    rw [blockVal_eq_two_pow_sub hp_le]
    have e1 : p.1 + 1 - (p.2 + 1) = p.1 - p.2 := by omega
    rw [e1]
  rw [← hmap_eq]
  simpa [M] using hsum

theorem permToDecomp_decompToPerm {m k : ℕ} (hk : k < Nat.log 2 m + 1) {L : List (ℕ × ℕ)}
    (hL : IsValidDecomp k m L) :
    permToDecomp (Nat.log 2 m + 2) (decompToPerm L) = L := by
  set B := Nat.log 2 m + 2
  have hspec := decompToCode_spec (by omega : k + 1 < B) hL
  rcases hL with ⟨l₁, L', rfl, hl₁, hmem, hpair, hsum⟩
  have hL' : IsValidDecomp k m ((k, l₁) :: L') := ⟨l₁, L', rfl, hl₁, hmem, hpair, hsum⟩
  have hchainM : (((k, l₁) :: L').map Prod.fst).Pairwise (· > ·) := by
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun p hp ↦ (hmem p hp).1, hpair⟩
  have hle_kM : ∀ p ∈ (k, l₁) :: L', p.1 ≤ k := by
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact le_rfl
    · exact le_of_lt (hmem p hp).1
  generalize (k, l₁) :: L' = M at hL' hspec hchainM hle_kM ⊢
  have hnodup_map : (M.map (fun p ↦ p.1 + 1)).Nodup := by
    have hmap : M.map (fun p ↦ p.1 + 1) = (M.map Prod.fst).map (fun x ↦ x + 1) := by
      rw [List.map_map]
      rfl
    rw [hmap]
    exact (hchainM.nodup).map (fun a b hab ↦ by omega)
  have hfilt_eq :
      (List.range B).reverse.filter (fun i ↦ 1 ≤ i ∧ 0 < infRevCode (decompToPerm M) i) =
      M.map (fun p ↦ p.1 + 1) := by
    refine List.Perm.eq_of_pairwise
      (fun {a b} _ _ (hab : a > b) (hba : b > a) ↦ absurd hab (Nat.lt_asymm hba)) ?_ ?_ ?_
    · exact (List.pairwise_reverse.mpr List.pairwise_lt_range).filter _
    · have hmap : M.map (fun p ↦ p.1 + 1) = (M.map Prod.fst).map (fun x ↦ x + 1) := by
        rw [List.map_map]
        rfl
      rw [hmap]
      exact hchainM.map (fun x ↦ x + 1) (fun {a b} (hab : a > b) ↦ by omega)
    · refine (List.perm_ext_iff_of_nodup ?_ hnodup_map).mpr fun i ↦ ?_
      · exact (List.nodup_reverse.mpr List.nodup_range).filter _
      · simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq,
          List.mem_map]
        rw [infRevCode_decompToPerm hL']
        constructor
        · rintro ⟨_, hi1, hpos⟩
          by_cases hex : ∃ p ∈ M, p.1 + 1 = i
          · rcases hex with ⟨p, hp, rfl⟩
            exact ⟨p, hp, rfl⟩
          · push Not at hex
            rw [hspec.2.2.2 i hex] at hpos
            omega
        · rintro ⟨p, hp, rfl⟩
          have hp_k : p.1 ≤ k := hle_kM p hp
          rw [hspec.2.2.1 p hp]
          exact ⟨by omega, by omega, Nat.succ_pos _⟩
  rw [permToDecomp, hfilt_eq, List.map_map]
  conv_rhs => rw [← List.map_id M]
  refine List.map_congr_left fun p hp ↦ ?_
  simp only [Function.comp_apply, infRevCode_decompToPerm hL', hspec.2.2.1 p hp,
    Nat.add_sub_cancel, id_eq]

theorem decompToPerm_permToDecomp {m : ℕ} (hm : 0 < m) {w : SymmInf}
    (hw : lehmerFactorialNormInf w = m) :
    decompToPerm (permToDecomp (Nat.log 2 m + 2) w) = w := by
  obtain ⟨k, hk, hmem⟩ := permToDecomp_mem_decompSet hm hw
  set B := Nat.log 2 m + 2
  have hB : ∀ i ≥ B, infRevCode w i = 0 := fun i hi ↦
    infRevCode_eq_zero_of_lehmerFactorialNormInf_eq hw hi
  apply infRevCode_injective
  ext i
  rw [infRevCode_decompToPerm hmem]
  by_cases hiB : i < B
  · by_cases hpos : 1 ≤ i ∧ 0 < infRevCode w i
    · have hp_mem : (i - 1, infRevCode w i - 1) ∈ permToDecomp B w := by
        rw [permToDecomp, List.mem_map]
        refine ⟨i, List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr hiB),
          decide_eq_true hpos⟩, rfl⟩
      have hspec := decompToCode_spec (by omega : k + 1 < B) hmem
      have heq := hspec.2.2.1 _ hp_mem
      have e1 : i - 1 + 1 = i := by omega
      have e2 : infRevCode w i - 1 + 1 = infRevCode w i := by omega
      rw [e1, e2] at heq
      exact heq
    · have hzero : infRevCode w i = 0 := by
        rcases eq_or_ne i 0 with rfl | hi0
        · exact Nat.eq_zero_of_le_zero (infRevCode_le w 0)
        · omega
      have hspec := decompToCode_spec (by omega : k + 1 < B) hmem
      rw [hzero, hspec.2.2.2 i]
      intro p hp
      rw [permToDecomp, List.mem_map] at hp
      rcases hp with ⟨j, hj, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hj
      intro heq
      have hji : j = i := by omega
      subst hji
      omega
  · rw [hB i (Nat.not_lt.mp hiB)]
    have hspec := decompToCode_spec (by omega : k + 1 < B) hmem
    exact hspec.2.1 i (Nat.not_lt.mp hiB)

/-- Theorem `\ref{thm:Distribution}` (finiteness): for every $m \in \mathbb{N}$, the fiber
$\{w \in S_\infty : \mathcal{LF}_2(w) = m\}$ is finite. -/
theorem finite_setOf_lehmerFactorialNormInf_eq (m : ℕ) :
    {w : SymmInf | lehmerFactorialNormInf w = m}.Finite := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have heq : {w : SymmInf | lehmerFactorialNormInf w = 0} = {1} := by
      ext w
      simp
    rw [heq]
    exact Set.finite_singleton 1
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let U : Set (List (ℕ × ℕ)) :=
      ⋃ k ∈ Finset.range (Nat.log 2 m + 1), decompSet k m
    have hU : U.Finite :=
      (Finset.finite_toSet _).biUnion fun k _ ↦ decompSet_finite k m
    refine (hU.image decompToPerm).subset fun w hw ↦ ?_
    obtain ⟨k, hk, hmem⟩ := permToDecomp_mem_decompSet hm (Set.mem_ofPred_eq.mp hw)
    exact ⟨permToDecomp (Nat.log 2 m + 2) w,
      Set.mem_biUnion (Finset.mem_range.mpr hk) hmem,
      decompToPerm_permToDecomp hm (Set.mem_ofPred_eq.mp hw)⟩

theorem ncard_biUnion_decompSet (m : ℕ) :
    ∀ s : Finset ℕ,
      (⋃ k ∈ s, decompSet k m).ncard = ∑ k ∈ s, decompCount k m := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hunion : (⋃ k ∈ insert a s, decompSet k m) =
        decompSet a m ∪ ⋃ k ∈ s, decompSet k m := by
      ext L
      simp
    have hdisj : Disjoint (decompSet a m) (⋃ k ∈ s, decompSet k m) := by
      rw [Set.disjoint_left]
      intro L hL1 hL2
      simp only [Set.mem_iUnion, exists_prop] at hL2
      rcases hL2 with ⟨k, hk, hLk⟩
      rcases hL1 with ⟨l₁, L₁, rfl, -, -, -, -⟩
      rcases hLk with ⟨l₂, L₂, hL₂, -, -, -, -⟩
      injection hL₂ with hp
      have hka : a = k := congrArg Prod.fst hp
      subst hka
      exact ha hk
    have hfin : (⋃ k ∈ s, decompSet k m).Finite :=
      (Finset.finite_toSet s).biUnion fun k _ ↦ decompSet_finite k m
    rw [hunion, Set.ncard_union_eq hdisj (decompSet_finite a m) hfin, ih,
      Finset.sum_insert ha, decompCount]

/-- Theorem `\ref{thm:Distribution}`: for every $m \in \mathbb{N}$,
$|\{w \in S_\infty : \mathcal{LF}_2(w) = m\}| = s(m)$. -/
theorem ncard_setOf_lehmerFactorialNormInf_eq (m : ℕ) :
    Set.ncard {w : SymmInf | lehmerFactorialNormInf w = m} = totalDecompCount m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have heq : {w : SymmInf | lehmerFactorialNormInf w = 0} = {1} := by
      ext w
      simp
    rw [heq, Set.ncard_singleton, totalDecompCount, ite_eq_left rfl]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    rw [totalDecompCount, ite_eq_right hm0]
    let D : Set (List (ℕ × ℕ)) :=
      ⋃ k ∈ Finset.range (Nat.log 2 m + 1), decompSet k m
    have hbij : Set.ncard {w : SymmInf | lehmerFactorialNormInf w = m} = Set.ncard D := by
      refine Set.ncard_congr (fun w _ ↦ permToDecomp (Nat.log 2 m + 2) w)
        (fun w hw ↦ ?_)
        (fun w₁ w₂ hw₁ hw₂ h ↦ ?_)
        (fun L hL ↦ ?_)
      · obtain ⟨k, hk, hmem⟩ := permToDecomp_mem_decompSet hm (Set.mem_ofPred_eq.mp hw)
        exact Set.mem_biUnion (Finset.mem_range.mpr hk) hmem
      · rw [← decompToPerm_permToDecomp hm (Set.mem_ofPred_eq.mp hw₁),
          ← decompToPerm_permToDecomp hm (Set.mem_ofPred_eq.mp hw₂), h]
      · simp only [D, Set.mem_iUnion, exists_prop, Finset.mem_range] at hL
        rcases hL with ⟨k, hk, hmem⟩
        exact ⟨decompToPerm L,
          Set.mem_ofPred_eq.mpr (lehmerFactorialNormInf_decompToPerm hmem),
          permToDecomp_decompToPerm hk hmem⟩
    rw [hbij, ncard_biUnion_decompSet]

end DistributionTheorem

end Papers.arxiv_2111_03951
