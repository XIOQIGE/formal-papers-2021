module

/- Source paper attribution (adapted work):
   Adapted from: Prabh Simrat Kaur, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji,
   "Minimal excludant over partitions into distinct parts", arXiv:2105.13875,
   https://arxiv.org/abs/2105.13875. Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Excludant Statistics on Integer Partitions into Distinct Parts

This module uses the canonical minimal excludant `Nat.Partition.mex` and defines the minimal odd
excludant `Papers.arxiv_2105_13875.moex` and maximal excludant `Papers.arxiv_2105_13875.maex`
directly on Mathlib's canonical integer partition carrier `Nat.Partition n`, together with the four
arithmetic functions studied for distinct-part partitions `Nat.Partition.distincts n` in
Kaur--Bhoria--Eyyunni--Maji:
- $\sigma_d\mathrm{mex}(n)$ (`Papers.arxiv_2105_13875.sigmaDMex`),
- $a_d(n)$ (`Papers.arxiv_2105_13875.oddMexDistinctCount`),
- $\sigma_d\mathrm{moex}(n)$ (`Papers.arxiv_2105_13875.sigmaDMoex`),
- $\sigma_d\mathrm{maex}(n)$ (`Papers.arxiv_2105_13875.sigmaDMaex`).

It establishes the exact combinatorial decompositions and bijections underlying the generating
functions, positivity, and asymptotic analysis:
- the bijection $\mathcal{D}_i(n) = p_d(n - \binom{i+1}{2}, i)$,
- the tail-sum identity $\sigma_d\mathrm{mex}(n) = \sum_{i \ge 0} \mathcal{D}_i(n)$,
- the exact recurrence, monotonicity, halving inequality
  $2 \mathcal{D}_i(n) \le \mathcal{D}_{i-1}(n)$ for $n > \binom{i+1}{2}$, and geometric tail bound
  for $\mathcal{D}_i(n)$,
- the odd-minimal-excludant strict positivity $a_d(n) > 0$ for all $n \ne 1$.

## Main declarations

- `Nat.Partition.mex`, `Papers.arxiv_2105_13875.moex`, `Papers.arxiv_2105_13875.maex` and their
  characterization APIs.
- `Papers.arxiv_2105_13875.sigmaDMex`, `Papers.arxiv_2105_13875.oddMexDistinctCount`,
  `Papers.arxiv_2105_13875.sigmaDMoex`, `Papers.arxiv_2105_13875.sigmaDMaex`.
- `Papers.arxiv_2105_13875.distinctCountMinPartGt`,
  `Papers.arxiv_2105_13875.distinctCountMexGt`,
  `Papers.arxiv_2105_13875.distinctCountMexEq`,
  `Papers.arxiv_2105_13875.distinctCountMoexEq`,
  `Papers.arxiv_2105_13875.distinctCountMaexEq`,
  `Papers.arxiv_2105_13875.distinctCountPartLt`,
  `Papers.arxiv_2105_13875.oddDistinctCountMinPartGt`.
- `Papers.arxiv_2105_13875.distinctCountMexGt_eq`,
  `Papers.arxiv_2105_13875.sigmaDMex_eq_sum_distinctCountMexGt`,
  `Papers.arxiv_2105_13875.distinctCountMexEq_eq_of_pos`,
  `Papers.arxiv_2105_13875.two_mul_distinctCountMexGt_le`,
  `Papers.arxiv_2105_13875.sum_tail_distinctCountMexGt_mul_pow_le`,
  `Papers.arxiv_2105_13875.oddMexDistinctCount_pos_of_ne_one`.

## Source correspondence

Corresponds to Sections 1, 2, and 4 of `main.tex`
(`arXiv:2105.13875`):
- `\eqref{sigma_d defn}`: `Papers.arxiv_2105_13875.sigmaDMex`.
- Section 1 ($a_d(n)$): `Papers.arxiv_2105_13875.oddMexDistinctCount`.
- Section 2 ($\sigma_d\mathrm{moex}(n)$, $\sigma_d\mathrm{maex}(n)$):
  `Papers.arxiv_2105_13875.sigmaDMoex`, `Papers.arxiv_2105_13875.sigmaDMaex`.
- `\eqref{claim}`, `\eqref{sigma_d_D_i}`: `Papers.arxiv_2105_13875.distinctCountMexGt_eq`,
  `Papers.arxiv_2105_13875.sigmaDMex_eq_sum_distinctCountMexGt`.
- Corollary `\ref{gen_uncu}` (combinatorial core):
  `Papers.arxiv_2105_13875.oddMexDistinctCount_pos_of_ne_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13875

open Nat Nat.Partition
open scoped Finset Papers.arxiv_2105_13875

/-! ### Helper Arithmetic on Triangular Numbers and Multisets -/

private lemma tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h1 : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
  have h2 : 2 ∣ (k + 1) * (k + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1))
  have h3 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

private lemma sum_Icc_one (i : ℕ) : (Finset.Icc 1 i).val.sum = i * (i + 1) / 2 := by
  have h : (Finset.Icc 1 i).val.sum = ∑ x ∈ Finset.Icc 1 i, x := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  rw [h]
  clear h
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, tri_succ]

private lemma multiset_sum_le_of_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.sum_add]
  exact Nat.le_add_right _ _

/-- Membership characterization for `Nat.Partition.distincts`. -/
@[scoped simp, scoped grind =]
theorem mem_distincts_iff {n : ℕ} {p : n.Partition} :
    p ∈ distincts n ↔ p.parts.Nodup := by
  simp [distincts]

/-- Every integer partition `p` omits at least one positive integer. -/
theorem exists_notMem_pos {n : ℕ} (p : n.Partition) :
    ∃ m : ℕ, 1 ≤ m ∧ m ∉ p.parts :=
  ⟨n + 1, Nat.succ_pos n, fun h ↦ by have := p.le_of_mem_parts h; omega⟩

/-- Every integer partition `p` omits at least one odd positive integer. -/
theorem exists_notMem_odd {n : ℕ} (p : n.Partition) :
    ∃ m : ℕ, Odd m ∧ m ∉ p.parts :=
  ⟨2 * n + 1, ⟨n, rfl⟩, fun h ↦ by have := p.le_of_mem_parts h; omega⟩

/-! ### Minimal Excludant (`mex`), Minimal Odd Excludant (`moex`), Maximal Excludant (`maex`) -/

/-- The minimal excludant of any integer partition is strictly positive. -/
theorem mex_pos {n : ℕ} (p : n.Partition) : 0 < p.mex :=
  (Nat.Partition.mex_eq_iff.mp rfl).1

/-- The minimal excludant of `p` does not appear as a part of `p`. -/
theorem mex_notMem_parts {n : ℕ} (p : n.Partition) : p.mex ∉ p.parts :=
  Multiset.count_eq_zero.mp (Nat.Partition.mex_eq_iff.mp rfl).2.1

/-- Every positive integer strictly smaller than `p.mex` appears as a part of `p`. -/
theorem mem_parts_of_pos_lt_mex {n j : ℕ} {p : n.Partition} (hj1 : 1 ≤ j) (hjm : j < p.mex) :
    j ∈ p.parts :=
  Multiset.count_pos.mp ((Nat.Partition.mex_eq_iff.mp rfl).2.2 j hj1 hjm)

/-- Characterization of `p.mex = m`: `m ≥ 1`, `m ∉ p.parts`, and every positive integer `< m`
occurs in `p.parts`. -/
theorem mex_eq_iff {n m : ℕ} {p : n.Partition} :
    p.mex = m ↔ 1 ≤ m ∧ m ∉ p.parts ∧ ∀ j, 1 ≤ j → j < m → j ∈ p.parts := by
  rw [Nat.Partition.mex_eq_iff]
  simp only [Multiset.count_eq_zero, Multiset.count_pos]
  rfl

/-- Characterization of `i < p.mex`: every integer in `{1, …, i}` occurs as a part of `p`. -/
theorem lt_mex_iff {n i : ℕ} {p : n.Partition} :
    i < p.mex ↔ ∀ j, 1 ≤ j → j ≤ i → j ∈ p.parts := by
  constructor
  · intro hi j hj1 hji
    exact mem_parts_of_pos_lt_mex hj1 (lt_of_le_of_lt hji hi)
  · intro hall
    by_contra h
    push Not at h
    exact mex_notMem_parts p (hall p.mex (mex_pos p) h)

/-- For any partition `p` of `n`, `p.mex ≤ n + 1`. -/
theorem mex_le_succ {n : ℕ} (p : n.Partition) : p.mex ≤ n + 1 := by
  by_contra h
  push Not at h
  have hmem := mem_parts_of_pos_lt_mex (Nat.succ_pos n) h
  have := p.le_of_mem_parts hmem
  omega

/-- The empty partition of `0` has minimal excludant `1`. -/
@[scoped simp]
theorem mex_zero (p : Partition 0) : p.mex = 1 := by
  rw [mex_eq_iff]
  refine ⟨le_rfl, by simp, fun j hj1 hj2 ↦ by omega⟩

/-- The indiscrete (single-part) partition of `n` has minimal excludant `2` if `n = 1` and `1`
otherwise. -/
theorem mex_indiscrete (n : ℕ) : (indiscrete n).mex = if n = 1 then 2 else 1 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1
      rw [ite_eq_left rfl, mex_eq_iff]
      refine ⟨by omega, by simp, fun j hj1 hj2 ↦ ?_⟩
      obtain rfl : j = 1 := by omega
      simp
    · rw [ite_eq_right hn1, mex_eq_iff]
      refine ⟨le_rfl, ?_, fun j hj1 hj2 ↦ by omega⟩
      simp [indiscrete_parts hn0, Ne.symm hn1]

/-- The **minimal odd excludant** $\mathrm{moex}(\pi)$ of an integer partition `p`: the least odd
positive integer missing from `p.parts`. -/
@[expose] def moex {n : ℕ} (p : n.Partition) : ℕ :=
  Nat.find (exists_notMem_odd p)

/-- Definitional unfolding of `Papers.arxiv_2105_13875.moex`. -/
theorem moex_def {n : ℕ} (p : n.Partition) :
    moex p = Nat.find (exists_notMem_odd p) := rfl

/-- The minimal odd excludant of any partition is odd. -/
theorem odd_moex {n : ℕ} (p : n.Partition) : Odd (moex p) :=
  (Nat.find_spec (exists_notMem_odd p)).1

/-- The minimal odd excludant of any partition is strictly positive. -/
theorem moex_pos {n : ℕ} (p : n.Partition) : 0 < moex p := by
  obtain ⟨k, hk⟩ := odd_moex p; omega

/-- The minimal odd excludant of `p` does not appear as a part of `p`. -/
theorem moex_notMem_parts {n : ℕ} (p : n.Partition) : moex p ∉ p.parts :=
  (Nat.find_spec (exists_notMem_odd p)).2

/-- Every odd positive integer strictly smaller than `moex p` appears as a part of `p`. -/
theorem mem_parts_of_odd_lt_moex {n j : ℕ} {p : n.Partition} (hj : Odd j) (hjm : j < moex p) :
    j ∈ p.parts := by
  by_contra hnot
  exact Nat.find_min (exists_notMem_odd p) hjm ⟨hj, hnot⟩

/-- Characterization of `moex p = m`: `m` is odd, `m ∉ p.parts`, and every odd integer `< m`
occurs in `p.parts`. -/
theorem moex_eq_iff {n m : ℕ} {p : n.Partition} :
    moex p = m ↔ Odd m ∧ m ∉ p.parts ∧ ∀ j, Odd j → j < m → j ∈ p.parts := by
  constructor
  · rintro rfl
    exact ⟨odd_moex p, moex_notMem_parts p, fun _ hj hjm ↦ mem_parts_of_odd_lt_moex hj hjm⟩
  · rintro ⟨hm_odd, hm_not, hlt⟩
    apply le_antisymm
    · exact Nat.find_min' (exists_notMem_odd p) ⟨hm_odd, hm_not⟩
    · by_contra h
      push Not at h
      exact moex_notMem_parts p (hlt (moex p) (odd_moex p) h)

/-- For any partition `p` of `n`, `moex p ≤ 2 * n + 1`. -/
theorem moex_le {n : ℕ} (p : n.Partition) : moex p ≤ 2 * n + 1 :=
  Nat.find_min' (exists_notMem_odd p) ⟨⟨n, rfl⟩, fun h ↦ by have := p.le_of_mem_parts h; omega⟩

/-- The empty partition of `0` has minimal odd excludant `1`. -/
@[simp]
theorem moex_zero (p : Partition 0) : moex p = 1 := by
  rw [moex_eq_iff]
  refine ⟨⟨0, rfl⟩, by simp, fun j ⟨k, hk⟩ hlt ↦ by omega⟩

/-- The **maximal excludant** $\mathrm{maex}(\pi)$ of an integer partition `p`: the largest
non-negative integer strictly smaller than `p.largestPart` that is not a part of `p` (and `0` for
the empty partition of `0`). -/
@[expose] def maex {n : ℕ} (p : n.Partition) : ℕ :=
  ((Finset.range p.largestPart).filter (fun m ↦ m ∉ p.parts)).max.getD 0

/-- Definitional unfolding of `Papers.arxiv_2105_13875.maex`. -/
theorem maex_def {n : ℕ} (p : n.Partition) :
    maex p = ((Finset.range p.largestPart).filter (fun m ↦ m ∉ p.parts)).max.getD 0 := rfl

private lemma maex_filter_nonempty {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    ((Finset.range p.largestPart).filter (fun m ↦ m ∉ p.parts)).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (largestPart_pos hn p),
    fun h ↦ (p.parts_pos h).ne' rfl⟩⟩

private lemma maex_eq_max' {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    maex p = ((Finset.range p.largestPart).filter (fun m ↦ m ∉ p.parts)).max'
      (maex_filter_nonempty hn p) := by
  rw [maex_def, ← Finset.coe_max' (maex_filter_nonempty hn p)]
  rfl

/-- The empty partition of `0` has maximal excludant `0`. -/
@[simp]
theorem maex_zero (p : Partition 0) : maex p = 0 := by
  simp only [maex_def, largestPart_zero, Finset.range_zero, Finset.filter_empty, Finset.max_empty]
  rfl

/-- For `0 < n`, `maex p < p.largestPart`. -/
theorem maex_lt_largestPart {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    maex p < p.largestPart := by
  rw [maex_eq_max' hn]
  exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

/-- The maximal excludant `maex p` never occurs as a part of `p`. -/
theorem maex_notMem_parts {n : ℕ} (p : n.Partition) : maex p ∉ p.parts := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [maex_eq_max' hn]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ (maex_filter_nonempty hn p))).2

/-- Every integer strictly between `maex p` and `p.largestPart` occurs as a part of `p`. -/
theorem mem_parts_of_maex_lt_lt_largestPart {n j : ℕ} {p : n.Partition}
    (h1 : maex p < j) (h2 : j < p.largestPart) : j ∈ p.parts := by
  have hn : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'
    simp at h2
  by_contra hnot
  have hle : j ≤ maex p := by
    rw [maex_eq_max' hn]
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hnot⟩)
  omega

/-- For any partition `p` of `n`, `maex p ≤ n`. -/
theorem maex_le {n : ℕ} (p : n.Partition) : maex p ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (maex_lt_largestPart hn p).le.trans (largestPart_le p)

/-- Characterization of `maex p = k` for a partition `p` of `n > 0`. -/
theorem maex_eq_iff {n k : ℕ} (hn : 0 < n) {p : n.Partition} :
    maex p = k ↔ k < p.largestPart ∧ k ∉ p.parts ∧
      ∀ j, k < j → j < p.largestPart → j ∈ p.parts := by
  constructor
  · rintro rfl
    exact ⟨maex_lt_largestPart hn p, maex_notMem_parts p,
      fun _ h1 h2 ↦ mem_parts_of_maex_lt_lt_largestPart h1 h2⟩
  · rintro ⟨hk_lt, hk_not, hmem⟩
    apply le_antisymm
    · by_contra h
      push Not at h
      exact maex_notMem_parts p (hmem (maex p) h (maex_lt_largestPart hn p))
    · rw [maex_eq_max' hn]
      exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk_not⟩)

/-- For `n ≥ 1`, the indiscrete partition of `n` has maximal excludant `n - 1`. -/
theorem maex_indiscrete {n : ℕ} (hn : 0 < n) : maex (indiscrete n) = n - 1 := by
  rw [maex_eq_iff hn, largestPart_indiscrete]
  refine ⟨by omega, ?_, fun j h1 h2 ↦ by omega⟩
  rw [indiscrete_parts hn.ne', Multiset.mem_singleton]
  omega

/-! ### Distinct-Part Partition Excludant Sums and Refined Counts -/

/-- The sum $\sigma_d\mathrm{mex}(n) := \sum_{\pi \in \mathcal{D}(n)} \mathrm{mex}(\pi)$ of minimal
excludants over all partitions of `n` into distinct parts. -/
@[expose] noncomputable def sigmaDMex (n : ℕ) : ℕ :=
  ∑ p ∈ distincts n, p.mex

/-- Definitional unfolding of `Papers.arxiv_2105_13875.sigmaDMex`. -/
theorem sigmaDMex_def (n : ℕ) : sigmaDMex n = ∑ p ∈ distincts n, p.mex := rfl

/-- The number $a_d(n)$ of partitions of `n` into distinct parts whose minimal excludant is odd. -/
@[expose] noncomputable def oddMexDistinctCount (n : ℕ) : ℕ :=
  #{p ∈ distincts n | Odd p.mex}

/-- Definitional unfolding of `Papers.arxiv_2105_13875.oddMexDistinctCount`. -/
theorem oddMexDistinctCount_def (n : ℕ) :
    oddMexDistinctCount n = #{p ∈ distincts n | Odd p.mex} := rfl

/-- The sum $\sigma_d\mathrm{moex}(n) := \sum_{\pi \in \mathcal{D}(n)} \mathrm{moex}(\pi)$ of
minimal odd excludants over all partitions of `n` into distinct parts. -/
@[expose] def sigmaDMoex (n : ℕ) : ℕ :=
  ∑ p ∈ distincts n, moex p

/-- Definitional unfolding of `Papers.arxiv_2105_13875.sigmaDMoex`. -/
theorem sigmaDMoex_def (n : ℕ) : sigmaDMoex n = ∑ p ∈ distincts n, moex p := rfl

/-- The sum $\sigma_d\mathrm{maex}(n) := \sum_{\pi \in \mathcal{D}(n)} \mathrm{maex}(\pi)$ of
maximal excludants over all partitions of `n` into distinct parts. -/
@[expose] def sigmaDMaex (n : ℕ) : ℕ :=
  ∑ p ∈ distincts n, maex p

/-- Definitional unfolding of `Papers.arxiv_2105_13875.sigmaDMaex`. -/
theorem sigmaDMaex_def (n : ℕ) : sigmaDMaex n = ∑ p ∈ distincts n, maex p := rfl

/-- Distinct-part partitions of `m` with every part strictly greater than `i`. -/
@[expose] def distinctsMinPartGt (m i : ℕ) : Finset m.Partition :=
  (distincts m).filter (fun p ↦ ∀ a ∈ p.parts, i < a)

/-- Membership criterion for `Papers.arxiv_2105_13875.distinctsMinPartGt`. -/
@[simp]
theorem mem_distinctsMinPartGt_iff {m i : ℕ} {p : m.Partition} :
    p ∈ distinctsMinPartGt m i ↔ p ∈ distincts m ∧ ∀ a ∈ p.parts, i < a := by
  rw [distinctsMinPartGt, Finset.mem_filter]

/-- The count $p_d(m, i)$ of partitions of `m` into distinct parts with smallest part $> i$. -/
@[expose] def distinctCountMinPartGt (m i : ℕ) : ℕ :=
  #(distinctsMinPartGt m i)

/-- Definitional unfolding of `Papers.arxiv_2105_13875.distinctCountMinPartGt`. -/
theorem distinctCountMinPartGt_def (m i : ℕ) :
    distinctCountMinPartGt m i = #(distinctsMinPartGt m i) := rfl

/-- Distinct-part partitions of `n` with minimal excludant strictly greater than `i`. -/
@[expose] noncomputable def distinctsMexGt (n i : ℕ) : Finset n.Partition :=
  (distincts n).filter (fun p ↦ i < p.mex)

/-- Membership criterion for `Papers.arxiv_2105_13875.distinctsMexGt`. -/
@[simp]
theorem mem_distinctsMexGt_iff {n i : ℕ} {p : n.Partition} :
    p ∈ distinctsMexGt n i ↔ p ∈ distincts n ∧ i < p.mex := by
  rw [distinctsMexGt, Finset.mem_filter]

/-- The count $\mathcal{D}_i(n)$ of distinct-part partitions of `n` with $\mathrm{mex}(\pi) > i$. -/
@[expose] noncomputable def distinctCountMexGt (n i : ℕ) : ℕ :=
  #(distinctsMexGt n i)

/-- Definitional unfolding of `Papers.arxiv_2105_13875.distinctCountMexGt`. -/
theorem distinctCountMexGt_def (n i : ℕ) :
    distinctCountMexGt n i = #(distinctsMexGt n i) := rfl

/-- The count $p_d^{\mathrm{mex}}(m, n)$ of distinct-part partitions of `n` with
$\mathrm{mex}(\pi) = m$. -/
@[expose] noncomputable def distinctCountMexEq (m n : ℕ) : ℕ :=
  #{p ∈ distincts n | p.mex = m}

/-- Definitional unfolding of `Papers.arxiv_2105_13875.distinctCountMexEq`. -/
theorem distinctCountMexEq_def (m n : ℕ) :
    distinctCountMexEq m n = #{p ∈ distincts n | p.mex = m} := rfl

/-- Splitting $\mathcal{D}_i(n)$ at $\mathrm{mex}(\pi) = i + 1$:
$\mathcal{D}_i(n) = p_d^{\mathrm{mex}}(i + 1, n) + \mathcal{D}_{i + 1}(n)$. -/
theorem distinctCountMexGt_eq_add_succ (n i : ℕ) :
    distinctCountMexGt n i = distinctCountMexEq (i + 1) n + distinctCountMexGt n (i + 1) := by
  rw [distinctCountMexGt_def, distinctCountMexEq_def, distinctCountMexGt_def]
  have hunion : distinctsMexGt n i =
      (distincts n).filter (fun p ↦ p.mex = i + 1) ∪ distinctsMexGt n (i + 1) := by
    ext p
    simp only [Finset.mem_union, mem_distinctsMexGt_iff, Finset.mem_filter]
    constructor
    · intro ⟨hd, hgt⟩
      rcases Nat.eq_or_lt_of_le hgt with heq | hlt
      · exact Or.inl ⟨hd, heq.symm⟩
      · exact Or.inr ⟨hd, hlt⟩
    · rintro (⟨hd, heq⟩ | ⟨hd, hlt⟩)
      · exact ⟨hd, by omega⟩
      · exact ⟨hd, by omega⟩
  have hdisj : Disjoint ((distincts n).filter (fun p ↦ p.mex = i + 1))
      (distinctsMexGt n (i + 1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, mem_distinctsMexGt_iff] at hp1 hp2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- The count $p_d^{\mathrm{moex}}(m, n)$ of distinct-part partitions of `n` with
$\mathrm{moex}(\pi) = m$. -/
@[expose] def distinctCountMoexEq (m n : ℕ) : ℕ :=
  #{p ∈ distincts n | moex p = m}

/-- Definitional unfolding of `Papers.arxiv_2105_13875.distinctCountMoexEq`. -/
theorem distinctCountMoexEq_def (m n : ℕ) :
    distinctCountMoexEq m n = #{p ∈ distincts n | moex p = m} := rfl

/-- The count $p_{d, k}(n)$ of distinct-part partitions of `n` with $\mathrm{maex}(\pi) = k$. -/
@[expose] def distinctCountMaexEq (k n : ℕ) : ℕ :=
  #{p ∈ distincts n | maex p = k}

/-- Definitional unfolding of `Papers.arxiv_2105_13875.distinctCountMaexEq`. -/
theorem distinctCountMaexEq_def (k n : ℕ) :
    distinctCountMaexEq k n = #{p ∈ distincts n | maex p = k} := rfl

/-- Distinct-part partitions of `m` with all parts strictly less than `k`. -/
@[expose] def distinctsPartLt (m k : ℕ) : Finset m.Partition :=
  (distincts m).filter (fun p ↦ ∀ a ∈ p.parts, a < k)

/-- Membership criterion for `Papers.arxiv_2105_13875.distinctsPartLt`. -/
@[simp]
theorem mem_distinctsPartLt_iff {m k : ℕ} {p : m.Partition} :
    p ∈ distinctsPartLt m k ↔ p ∈ distincts m ∧ ∀ a ∈ p.parts, a < k := by
  rw [distinctsPartLt, Finset.mem_filter]

/-- The count of distinct-part partitions of `m` with all parts strictly less than `k`. -/
@[expose] def distinctCountPartLt (m k : ℕ) : ℕ :=
  #(distinctsPartLt m k)

/-- Definitional unfolding of `Papers.arxiv_2105_13875.distinctCountPartLt`. -/
theorem distinctCountPartLt_def (m k : ℕ) :
    distinctCountPartLt m k = #(distinctsPartLt m k) := rfl

/-- Distinct-part partitions of `m` with all parts odd and strictly greater than `2 * k + 1`. -/
@[expose] def oddDistinctsMinPartGt (m k : ℕ) : Finset m.Partition :=
  (distincts m).filter (fun p ↦ ∀ a ∈ p.parts, Odd a ∧ 2 * k + 1 < a)

/-- Membership criterion for `Papers.arxiv_2105_13875.oddDistinctsMinPartGt`. -/
@[simp]
theorem mem_oddDistinctsMinPartGt_iff {m k : ℕ} {p : m.Partition} :
    p ∈ oddDistinctsMinPartGt m k ↔ p ∈ distincts m ∧ ∀ a ∈ p.parts, Odd a ∧ 2 * k + 1 < a := by
  rw [oddDistinctsMinPartGt, Finset.mem_filter]

/-- Count of distinct-part partitions of `m` into odd parts strictly greater than `2 * k + 1`. -/
@[expose] def oddDistinctCountMinPartGt (m k : ℕ) : ℕ :=
  #(oddDistinctsMinPartGt m k)

/-- Definitional unfolding of `Papers.arxiv_2105_13875.oddDistinctCountMinPartGt`. -/
theorem oddDistinctCountMinPartGt_def (m k : ℕ) :
    oddDistinctCountMinPartGt m k = #(oddDistinctsMinPartGt m k) := rfl

@[simp]
theorem distinctCountMinPartGt_zero_right (m : ℕ) :
    distinctCountMinPartGt m 0 = #(distincts m) := by
  rw [distinctCountMinPartGt_def]
  congr 1; ext p
  simp only [mem_distinctsMinPartGt_iff, and_iff_left_iff_imp]
  exact fun _ a ha ↦ p.parts_pos ha

@[simp]
theorem distinctCountMinPartGt_zero_left (i : ℕ) : distinctCountMinPartGt 0 i = 1 := by
  rw [distinctCountMinPartGt_def]
  have h : distinctsMinPartGt 0 i = {indiscrete 0} := by
    ext p; simp [Subsingleton.elim p (indiscrete 0)]
  rw [h, Finset.card_singleton]

@[simp]
theorem distinctCountMexGt_zero_right (n : ℕ) :
    distinctCountMexGt n 0 = #(distincts n) := by
  rw [distinctCountMexGt_def]
  congr 1; ext p
  simp only [mem_distinctsMexGt_iff, and_iff_left_iff_imp]
  exact fun _ ↦ mex_pos p

/-! ### Bijection $\mathcal{D}_i(n) = p_d(n - \binom{i+1}{2}, i)$ and Tail-Sum Identity -/

/-- Removing `{1, …, i}` from a distinct-part partition of `n` with `mex > i` yields a bijection
onto distinct-part partitions of `n - i(i+1)/2` with all parts `> i`. -/
theorem distinctCountMexGt_eq_of_le {n i : ℕ} (h : i * (i + 1) / 2 ≤ n) :
    distinctCountMexGt n i = distinctCountMinPartGt (n - i * (i + 1) / 2) i := by
  rw [distinctCountMexGt_def, distinctCountMinPartGt_def]
  refine Finset.card_bij (fun p hp ↦
    ⟨p.parts.filter (i < ·),
      fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha),
      by
        have hmem := Finset.mem_filter.mp hp
        have hnd : p.parts.Nodup := mem_distincts_iff.mp hmem.1
        have hle_sum : (p.parts.filter (fun a ↦ ¬ (i < a))).sum = i * (i + 1) / 2 := by
          have hsub : p.parts.filter (fun a ↦ ¬ (i < a)) = (Finset.Icc 1 i).val := by
            refine (Multiset.Nodup.ext (hnd.filter _) (Finset.Icc 1 i).nodup).mpr fun a ↦ ?_
            simp only [Multiset.mem_filter, Finset.mem_val, Finset.mem_Icc, not_lt]
            exact ⟨fun ⟨ha, hai⟩ ↦ ⟨p.parts_pos ha, hai⟩,
              fun ⟨ha1, hai⟩ ↦ ⟨(lt_mex_iff.mp hmem.2) a ha1 hai, hai⟩⟩
          rw [hsub, sum_Icc_one]
        have hsplit := congrArg Multiset.sum (Multiset.filter_add_not (i < ·) p.parts)
        rw [Multiset.sum_add, p.parts_sum, hle_sum] at hsplit
        omega⟩) ?_ ?_ ?_
  · intro p hp
    have hmem := Finset.mem_filter.mp hp
    rw [distinctsMinPartGt, Finset.mem_filter, mem_distincts_iff]
    exact ⟨(mem_distincts_iff.mp hmem.1).filter _, fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_filter.mp hp₁
    have h2 := Finset.mem_filter.mp hp₂
    have hparts : p₁.parts.filter (i < ·) = p₂.parts.filter (i < ·) := congrArg Partition.parts heq
    ext1
    refine (Multiset.Nodup.ext (mem_distincts_iff.mp h1.1) (mem_distincts_iff.mp h2.1)).mpr
      fun a ↦ ?_
    by_cases ha : i < a
    · simpa [Multiset.mem_filter, ha] using congrArg (a ∈ ·) hparts
    · by_cases ha0 : a = 0
      · subst ha0
        exact ⟨fun h0 ↦ absurd (p₁.parts_pos h0) (by omega),
          fun h0 ↦ absurd (p₂.parts_pos h0) (by omega)⟩
      · exact ⟨fun _ ↦ (lt_mex_iff.mp h2.2) a (by omega) (by omega),
          fun _ ↦ (lt_mex_iff.mp h1.2) a (by omega) (by omega)⟩
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hq_gt : ∀ a ∈ q.parts, i < a := hq'.2
    have hdisj : Disjoint (Finset.Icc 1 i).val q.parts := by
      rw [Multiset.disjoint_left]
      intro a ha1 ha2
      have := (Finset.mem_Icc.mp (Finset.mem_val.mp ha1)).2
      have := hq_gt a ha2
      omega
    let p : n.Partition :=
      ⟨(Finset.Icc 1 i).val + q.parts,
        fun ha ↦ (Multiset.mem_add.mp ha).elim
          (fun ha1 ↦ (Finset.mem_Icc.mp (Finset.mem_val.mp ha1)).1)
          (fun ha2 ↦ q.parts_pos ha2),
        by rw [Multiset.sum_add, sum_Icc_one, q.parts_sum]; omega⟩
    refine ⟨p, ?_, ?_⟩
    · rw [distinctsMexGt, Finset.mem_filter, mem_distincts_iff, lt_mex_iff]
      refine ⟨Multiset.nodup_add.mpr
          ⟨(Finset.Icc 1 i).nodup, mem_distincts_iff.mp hq'.1, hdisj⟩, fun j hj1 hji ↦
        Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨hj1, hji⟩)))⟩
    · ext1
      change ((Finset.Icc 1 i).val + q.parts).filter (i < ·) = q.parts
      rw [Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun a ha ↦ by
          have := (Finset.mem_Icc.mp (Finset.mem_val.mp ha)).2; omega),
        Multiset.filter_eq_self.mpr hq_gt, zero_add]

/-- When `n < i * (i + 1) / 2`, no distinct-part partition of `n` has `mex > i`. -/
theorem distinctCountMexGt_eq_zero_of_lt {n i : ℕ} (h : n < i * (i + 1) / 2) :
    distinctCountMexGt n i = 0 := by
  rw [distinctCountMexGt_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hmem := Finset.mem_filter.mp hp
  have hsub : (Finset.Icc 1 i).val ≤ p.parts := by
    rw [Multiset.le_iff_subset (Finset.Icc 1 i).nodup]
    intro a ha
    have ha' := Finset.mem_Icc.mp (Finset.mem_val.mp ha)
    exact (lt_mex_iff.mp hmem.2) a ha'.1 ha'.2
  have hsum := multiset_sum_le_of_le hsub
  rw [sum_Icc_one, p.parts_sum] at hsum
  omega

/-- Combined formula `\eqref{claim}`:
$\mathcal{D}_i(n) = p_d(n - i(i+1)/2, i)$ if $i(i+1)/2 \le n$, and $0$ otherwise. -/
theorem distinctCountMexGt_eq (n i : ℕ) :
    distinctCountMexGt n i =
      if i * (i + 1) / 2 ≤ n then distinctCountMinPartGt (n - i * (i + 1) / 2) i else 0 := by
  split_ifs with h
  · exact distinctCountMexGt_eq_of_le h
  · exact distinctCountMexGt_eq_zero_of_lt (Nat.lt_of_not_ge h)

/-- Tail-sum identity `\eqref{sigma_d_D_i}`:
$\sigma_d\mathrm{mex}(n) = \sum_{i = 0}^{n} \mathcal{D}_i(n)$. -/
theorem sigmaDMex_eq_sum_distinctCountMexGt (n : ℕ) :
    sigmaDMex n = ∑ i ∈ Finset.range (n + 1), distinctCountMexGt n i := by
  rw [sigmaDMex_def]
  have h1 : ∀ p ∈ distincts n,
      p.mex = ∑ i ∈ Finset.range (n + 1), if i < p.mex then 1 else 0 := fun p _ ↦ by
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.range (n + 1)).filter (· < p.mex) = Finset.range p.mex := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      have := mex_le_succ p; omega
    rw [hfilt, Finset.card_range]
  calc ∑ p ∈ distincts n, p.mex
      = ∑ p ∈ distincts n, ∑ i ∈ Finset.range (n + 1), if i < p.mex then 1 else 0 :=
          Finset.sum_congr rfl h1
    _ = ∑ i ∈ Finset.range (n + 1), ∑ p ∈ distincts n, if i < p.mex then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ i ∈ Finset.range (n + 1), distinctCountMexGt n i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [distinctCountMexGt_def, distinctsMexGt, Finset.card_filter]

/-! ### Recurrence, Monotonicity, Halving Inequality, and Tail Bound for $\mathcal{D}_i(n)$ -/

/-- Recurrence for $p_d(m, i)$ obtained by splitting on whether `i + 1` occurs as a part. -/
theorem distinctCountMinPartGt_eq_add (m i : ℕ) :
    distinctCountMinPartGt m i =
      distinctCountMinPartGt m (i + 1) +
        if i + 1 ≤ m then distinctCountMinPartGt (m - (i + 1)) (i + 1) else 0 := by
  rw [distinctCountMinPartGt_def, distinctCountMinPartGt_def]
  have hpart : distinctsMinPartGt m i =
      distinctsMinPartGt m (i + 1) ∪
        (distinctsMinPartGt m i).filter (fun p ↦ i + 1 ∈ p.parts) := by
    ext p; simp only [distinctsMinPartGt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hd, hgt⟩
      by_cases hmem : i + 1 ∈ p.parts
      · exact Or.inr ⟨⟨hd, hgt⟩, hmem⟩
      · exact Or.inl ⟨hd, fun a ha ↦ by
          have := hgt a ha; have hne : a ≠ i + 1 := fun h ↦ hmem (h ▸ ha); omega⟩
    · rintro (⟨hd, hgt⟩ | ⟨⟨hd, hgt⟩, _⟩)
      · exact ⟨hd, fun a ha ↦ by have := hgt a ha; omega⟩
      · exact ⟨hd, hgt⟩
  have hdisj : Disjoint (distinctsMinPartGt m (i + 1))
      ((distinctsMinPartGt m i).filter (fun p ↦ i + 1 ∈ p.parts)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have := (Finset.mem_filter.mp hp1).2 (i + 1) (Finset.mem_filter.mp hp2).2
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with hle
  · rw [distinctCountMinPartGt_def]
    refine Finset.card_bij (fun p hp ↦
      ⟨p.parts.erase (i + 1),
        fun ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha),
        by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Finset.mem_filter.mp hp).2)
          rw [Multiset.sum_cons, p.parts_sum] at hs; omega⟩) ?_ ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hnd : p.parts.Nodup := mem_distincts_iff.mp hp1.1
      rw [distinctsMinPartGt, Finset.mem_filter, mem_distincts_iff]
      refine ⟨hnd.erase _, fun a ha ↦ ?_⟩
      have hgt := hp1.2 a (Multiset.mem_of_mem_erase ha)
      have hne : a ≠ i + 1 := fun heq ↦ by
        subst heq
        have hcnt := Multiset.nodup_iff_count_le_one.mp hnd (i + 1)
        have hpos : 0 < (p.parts.erase (i + 1)).count (i + 1) := Multiset.count_pos.mpr ha
        rw [Multiset.count_erase_self] at hpos; omega
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have hparts : p₁.parts.erase (i + 1) = p₂.parts.erase (i + 1) := congrArg Partition.parts heq
      ext1
      rw [← Multiset.cons_erase (Finset.mem_filter.mp hp₁).2,
        ← Multiset.cons_erase (Finset.mem_filter.mp hp₂).2, hparts]
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hnot : i + 1 ∉ q.parts := fun hmem ↦ by have := hq'.2 (i + 1) hmem; omega
      let p : m.Partition :=
        ⟨(i + 1) ::ₘ q.parts,
          fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ Nat.succ_pos i) q.parts_pos,
          by rw [Multiset.sum_cons, q.parts_sum]; omega⟩
      refine ⟨p, ?_, Partition.ext (Multiset.erase_cons_head (i + 1) q.parts)⟩
      rw [Finset.mem_filter, distinctsMinPartGt, Finset.mem_filter, mem_distincts_iff]
      refine ⟨⟨Multiset.nodup_cons.mpr ⟨hnot, mem_distincts_iff.mp hq'.1⟩, fun a ha ↦ ?_⟩,
        Multiset.mem_cons_self (i + 1) q.parts⟩
      rcases Multiset.mem_cons.mp ha with rfl | ha'
      · exact Nat.lt_succ_self i
      · exact Nat.lt_trans (Nat.lt_succ_self i) (hq'.2 a ha')
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have := p.le_of_mem_parts (Finset.mem_filter.mp hp).2
    omega

/-- Increasing the largest part by `1` embeds `distinctsMinPartGt m i` into
`distinctsMinPartGt (m + 1) i` for every `m ≥ 1`. -/
theorem distinctCountMinPartGt_le_succ {m i : ℕ} (hm : 1 ≤ m) :
    distinctCountMinPartGt m i ≤ distinctCountMinPartGt (m + 1) i := by
  rw [distinctCountMinPartGt_def, distinctCountMinPartGt_def]
  have hm0 : 0 < m := hm
  let bump : m.Partition → (m + 1).Partition := fun p ↦
    ⟨(p.largestPart + 1) ::ₘ p.parts.erase p.largestPart,
      fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ Nat.succ_pos _)
        (fun ha' ↦ p.parts_pos (Multiset.mem_of_mem_erase ha')),
      by
        have hs := congrArg Multiset.sum (Multiset.cons_erase (largestPart_mem_parts hm0 p))
        rw [Multiset.sum_cons, p.parts_sum] at hs
        rw [Multiset.sum_cons]; omega⟩
  refine Finset.card_le_card_of_injOn bump ?_ ?_
  · intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    rw [Finset.mem_coe, distinctsMinPartGt, Finset.mem_filter, mem_distincts_iff]
    refine ⟨Multiset.nodup_cons.mpr ⟨fun hmem ↦ ?_, (mem_distincts_iff.mp hp'.1).erase _⟩,
      fun a ha ↦ ?_⟩
    · have := le_largestPart_of_mem (Multiset.mem_of_mem_erase hmem); omega
    · rcases Multiset.mem_cons.mp ha with rfl | ha'
      · exact Nat.lt_trans (hp'.2 _ (largestPart_mem_parts hm0 p)) (Nat.lt_succ_self _)
      · exact hp'.2 a (Multiset.mem_of_mem_erase ha')
  · intro p₁ _ p₂ _ heq
    have hparts : (p₁.largestPart + 1) ::ₘ p₁.parts.erase p₁.largestPart =
        (p₂.largestPart + 1) ::ₘ p₂.parts.erase p₂.largestPart := congrArg Partition.parts heq
    have hmax : p₁.largestPart = p₂.largestPart := by
      have h1 : p₁.largestPart + 1 ≤ p₂.largestPart + 1 := by
        have hmem : p₁.largestPart + 1 ∈
            (p₂.largestPart + 1) ::ₘ p₂.parts.erase p₂.largestPart :=
          hparts ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hmem with h | h
        · omega
        · have := le_largestPart_of_mem (Multiset.mem_of_mem_erase h); omega
      have h2 : p₂.largestPart + 1 ≤ p₁.largestPart + 1 := by
        have hmem : p₂.largestPart + 1 ∈
            (p₁.largestPart + 1) ::ₘ p₁.parts.erase p₁.largestPart :=
          hparts.symm ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hmem with h | h
        · omega
        · have := le_largestPart_of_mem (Multiset.mem_of_mem_erase h); omega
      omega
    have herase : p₁.parts.erase p₂.largestPart = p₂.parts.erase p₂.largestPart := by
      rw [hmax] at hparts
      exact (Multiset.cons_inj_right _).mp hparts
    ext1
    rw [← Multiset.cons_erase (largestPart_mem_parts hm0 p₁),
      ← Multiset.cons_erase (largestPart_mem_parts hm0 p₂), hmax, herase]

/-- Monotonicity of $m \mapsto p_d(m, i)$ on $m \ge 1$. -/
theorem distinctCountMinPartGt_le_of_le {m₁ m₂ i : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    distinctCountMinPartGt m₁ i ≤ distinctCountMinPartGt m₂ i := by
  induction hle with
  | refl => exact le_rfl
  | @step k hk ih => exact ih.trans (distinctCountMinPartGt_le_succ (hm₁.trans hk))

/-- Monotonicity of the distinct-part partition function $n \mapsto |\mathcal{D}(n)|$ for all
`n : ℕ`. -/
theorem monotone_card_distincts : Monotone (fun n : ℕ ↦ #(distincts n)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · simpa only [distinctCountMinPartGt_zero_right] using
      distinctCountMinPartGt_le_succ (m := n) (i := 0) hn

/-- **Halving inequality for $\mathcal{D}_i(n)$**: for every $i \ge 1$ and $n > i(i+1)/2$,
$2\,\mathcal{D}_i(n) \le \mathcal{D}_{i - 1}(n)$. -/
theorem two_mul_distinctCountMexGt_le {n i : ℕ} (hi : 1 ≤ i) (hn : i * (i + 1) / 2 < n) :
    2 * distinctCountMexGt n i ≤ distinctCountMexGt n (i - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hj_tri : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := tri_succ j
  rw [Nat.add_sub_cancel, distinctCountMexGt_eq_of_le hn.le,
    distinctCountMexGt_eq_of_le (by omega : j * (j + 1) / 2 ≤ n),
    distinctCountMinPartGt_eq_add (n - j * (j + 1) / 2) j,
    ite_eq_left (by omega : j + 1 ≤ n - j * (j + 1) / 2)]
  have hsub : n - j * (j + 1) / 2 - (j + 1) = n - (j + 1) * (j + 1 + 1) / 2 := by omega
  rw [hsub]
  have hmono := distinctCountMinPartGt_le_of_le (m₂ := n - j * (j + 1) / 2) (i := j + 1)
    (by omega : 1 ≤ n - (j + 1) * (j + 1 + 1) / 2) (by omega)
  omega

/-- At a triangular number $n = i(i+1)/2$, $\mathcal{D}_i(n) = 1$. -/
theorem distinctCountMexGt_tri (i : ℕ) : distinctCountMexGt (i * (i + 1) / 2) i = 1 := by
  rw [distinctCountMexGt_eq_of_le le_rfl, Nat.sub_self, distinctCountMinPartGt_zero_left]

private lemma distinctCountMexGt_mul_pow_le {n i : ℕ} (hn : i * (i + 1) / 2 < n) :
    distinctCountMexGt n i * 2 ^ i ≤ #(distincts n) := by
  induction i with
  | zero => simp
  | succ k ih =>
    have htri : k * (k + 1) / 2 < (k + 1) * (k + 1 + 1) / 2 := by rw [tri_succ]; omega
    have hstep := two_mul_distinctCountMexGt_le (Nat.succ_pos k) hn
    rw [show k + 1 - 1 = k by omega] at hstep
    calc distinctCountMexGt n (k + 1) * 2 ^ (k + 1)
        = (2 * distinctCountMexGt n (k + 1)) * 2 ^ k := by ring
      _ ≤ distinctCountMexGt n k * 2 ^ k := Nat.mul_le_mul_right _ hstep
      _ ≤ #(distincts n) := ih (htri.trans hn)

/-- **Geometric tail bound** for $\sum_{i \ge K} \mathcal{D}_i(n)$:
for all `K n : ℕ`,
`2^K * ∑_{i=K}^{n} D_i(n) ≤ 2 * |D(n)| + 2^K`. -/
theorem sum_tail_distinctCountMexGt_mul_pow_le (K n : ℕ) :
    (∑ i ∈ Finset.Ico K (n + 1), distinctCountMexGt n i) * 2 ^ K ≤
      2 * #(distincts n) + 2 ^ K := by
  have htri_strict : StrictMono (fun i : ℕ ↦ i * (i + 1) / 2) :=
    strictMono_nat_of_lt_succ fun k ↦ by rw [tri_succ]; omega
  have hterm : ∀ i ∈ Finset.Ico K (n + 1),
      distinctCountMexGt n i =
        (if i * (i + 1) / 2 < n then distinctCountMexGt n i else 0) +
        (if i * (i + 1) / 2 = n then 1 else 0) := fun i _ ↦ by
    rcases lt_trichotomy (i * (i + 1) / 2) n with hlt | heq | hgt
    · simp [hlt, hlt.ne]
    · simp only [heq, lt_self_iff_false, ite_false, ite_true, zero_add]
      rw [← heq, distinctCountMexGt_tri]
    · simp [not_lt_of_gt hgt, hgt.ne', distinctCountMexGt_eq_zero_of_lt hgt]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_mul]
  have h_eq_le : (∑ i ∈ Finset.Ico K (n + 1), if i * (i + 1) / 2 = n then 1 else 0) ≤ 1 := by
    rw [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_le_one.mpr fun a ha b hb ↦
      htri_strict.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have h_lt_le : ∀ M : ℕ,
      (∑ i ∈ Finset.Ico K (K + M),
        if i * (i + 1) / 2 < n then distinctCountMexGt n i else 0) * 2 ^ (K + M) ≤
      #(distincts n) * (2 * (2 ^ M - 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [show K + (m + 1) = (K + m) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : K ≤ K + m), add_mul]
      have h1 : (∑ i ∈ Finset.Ico K (K + m),
            if i * (i + 1) / 2 < n then distinctCountMexGt n i else 0) * 2 ^ (K + m + 1) =
          2 * ((∑ i ∈ Finset.Ico K (K + m),
            if i * (i + 1) / 2 < n then distinctCountMexGt n i else 0) * 2 ^ (K + m)) := by
        ring
      have h2 : (if (K + m) * (K + m + 1) / 2 < n then distinctCountMexGt n (K + m) else 0) *
          2 ^ (K + m + 1) ≤ 2 * #(distincts n) := by
        split_ifs with hlt
        · have hle := distinctCountMexGt_mul_pow_le hlt
          calc distinctCountMexGt n (K + m) * 2 ^ (K + m + 1)
              = 2 * (distinctCountMexGt n (K + m) * 2 ^ (K + m)) := by ring
            _ ≤ 2 * #(distincts n) := Nat.mul_le_mul_left 2 hle
        · simp
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow' : 2 * (2 ^ (m + 1) - 1) = 2 * (2 * (2 ^ m - 1)) + 2 := by
        have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      rw [h1, hpow']
      calc 2 * ((∑ i ∈ Finset.Ico K (K + m),
              if i * (i + 1) / 2 < n then distinctCountMexGt n i else 0) * 2 ^ (K + m)) +
            (if (K + m) * (K + m + 1) / 2 < n then distinctCountMexGt n (K + m) else 0) *
              2 ^ (K + m + 1)
          ≤ 2 * (#(distincts n) * (2 * (2 ^ m - 1))) + 2 * #(distincts n) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 ih) h2
        _ = #(distincts n) * (2 * (2 * (2 ^ m - 1)) + 2) := by ring
  have h1_final : (∑ i ∈ Finset.Ico K (n + 1),
      if i * (i + 1) / 2 < n then distinctCountMexGt n i else 0) * 2 ^ K ≤
      2 * #(distincts n) := by
    by_cases hKn : K ≤ n + 1
    · set M := n + 1 - K
      have hKM : K + M = n + 1 := by omega
      have hbd := h_lt_le M
      rw [pow_add, ← mul_assoc, hKM] at hbd
      have hsub : 2 * (2 ^ M - 1) ≤ 2 * 2 ^ M := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
      have hbd2 : (∑ i ∈ Finset.Ico K (n + 1),
            if i * (i + 1) / 2 < n then distinctCountMexGt n i else 0) * 2 ^ K * 2 ^ M ≤
          (2 * #(distincts n)) * 2 ^ M :=
        hbd.trans ((Nat.mul_le_mul_left _ hsub).trans_eq (by ring))
      exact Nat.le_of_mul_le_mul_right hbd2 (Nat.two_pow_pos M)
    · simp [Finset.Ico_eq_empty (by omega : ¬ K < n + 1)]
  have h2_final : (∑ i ∈ Finset.Ico K (n + 1), if i * (i + 1) / 2 = n then 1 else 0) * 2 ^ K ≤
      2 ^ K := by
    simpa using Nat.mul_le_mul_right (2 ^ K) h_eq_le
  exact Nat.add_le_add h1_final h2_final

/-! ### Exact Fiber Counting for `mex = m` and `oddMex` -/

/-- Exact formula for $p_d^{\mathrm{mex}}(m, n)$: for $m \ge 1$,
$p_d^{\mathrm{mex}}(m, n) = p_d(n - m(m-1)/2, m)$ if $m(m-1)/2 \le n$, and $0$ otherwise. -/
theorem distinctCountMexEq_eq_of_pos {m n : ℕ} (hm : 1 ≤ m) :
    distinctCountMexEq m n =
      if m * (m - 1) / 2 ≤ n then distinctCountMinPartGt (n - m * (m - 1) / 2) m else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have htri : (k + 1) * (k + 1 - 1) / 2 = k * (k + 1) / 2 := by
    rw [Nat.add_sub_cancel, mul_comm]
  rw [htri]
  have hsplit := distinctCountMexGt_eq_add_succ n k
  rw [distinctCountMexGt_eq, distinctCountMexGt_eq] at hsplit
  have hk_tri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := tri_succ k
  split_ifs with hle
  · rw [ite_eq_left hle,
      distinctCountMinPartGt_eq_add (n - k * (k + 1) / 2) k] at hsplit
    by_cases hle2 : (k + 1) * (k + 1 + 1) / 2 ≤ n
    · rw [ite_eq_left hle2,
        ite_eq_left (by omega : k + 1 ≤ n - k * (k + 1) / 2)] at hsplit
      have hsub : n - k * (k + 1) / 2 - (k + 1) = n - (k + 1) * (k + 1 + 1) / 2 := by omega
      rw [hsub] at hsplit; omega
    · rw [ite_eq_right hle2,
        ite_eq_right (by omega : ¬ k + 1 ≤ n - k * (k + 1) / 2)] at hsplit
      omega
  · rw [ite_eq_right hle,
      ite_eq_right (by omega : ¬ (k + 1) * (k + 1 + 1) / 2 ≤ n)] at hsplit
    omega

@[simp]
theorem distinctCountMexEq_zero_left (n : ℕ) : distinctCountMexEq 0 n = 0 := by
  rw [distinctCountMexEq_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have := mex_pos p
  have := (Finset.mem_filter.mp hp).2
  omega

/-- Expressing $\sigma_d\mathrm{mex}(n)$ as the weighted sum
$\sum_{m=1}^{n+1} m\,p_d^{\mathrm{mex}}(m, n)$. -/
theorem sigmaDMex_eq_sum_distinctCountMexEq (n : ℕ) :
    sigmaDMex n = ∑ m ∈ Finset.Icc 1 (n + 1), m * distinctCountMexEq m n := by
  rw [sigmaDMex_def]
  have hfiber : ∑ p ∈ distincts n, p.mex =
      ∑ m ∈ Finset.Icc 1 (n + 1), ∑ p ∈ (distincts n).filter (fun p ↦ p.mex = m), p.mex := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := mex) (t := Finset.Icc 1 (n + 1))]
    intro p _
    exact Finset.mem_Icc.mpr ⟨mex_pos p, mex_le_succ p⟩
  rw [hfiber]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl (fun p hp ↦ (Finset.mem_filter.mp hp).2), Finset.sum_const, smul_eq_mul,
    mul_comm, distinctCountMexEq_def]

/-- Expressing $a_d(n)$ as $\sum_{k=0}^{n} p_d^{\mathrm{mex}}(2k + 1, n)$. -/
theorem oddMexDistinctCount_eq_sum (n : ℕ) :
    oddMexDistinctCount n = ∑ k ∈ Finset.range (n + 1), distinctCountMexEq (2 * k + 1) n := by
  rw [oddMexDistinctCount_def]
  have hfiber : #{p ∈ distincts n | Odd p.mex} =
      ∑ k ∈ Finset.range (n + 1), #{p ∈ distincts n | p.mex = 2 * k + 1} := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := fun p : n.Partition ↦ (p.mex - 1) / 2)
      (s := (distincts n).filter (fun p ↦ Odd p.mex)) (t := Finset.range (n + 1)) (by
        intro p _
        have hle := mex_le_succ p
        simp only [Finset.mem_coe, Finset.mem_range]; omega)
    rw [hcard]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ext p
    simp only [Finset.mem_filter, and_assoc]
    exact ⟨fun ⟨hd, ⟨r, hr⟩, hdiv⟩ ↦ ⟨hd, by omega⟩, fun ⟨hd, hmex⟩ ↦ ⟨hd, ⟨k, hmex⟩, by omega⟩⟩
  simpa only [distinctCountMexEq_def] using hfiber

@[simp]
theorem oddMexDistinctCount_zero : oddMexDistinctCount 0 = 1 := by
  rw [oddMexDistinctCount_def]
  have h : (distincts 0).filter (fun p : Partition 0 ↦ Odd p.mex) = {indiscrete 0} := by
    ext p; simp [Subsingleton.elim p (indiscrete 0)]
  rw [h, Finset.card_singleton]

@[simp]
theorem oddMexDistinctCount_one : oddMexDistinctCount 1 = 0 := by
  rw [oddMexDistinctCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hmem := Finset.mem_filter.mp hp
  have hp1 : p = indiscrete 1 := Subsingleton.elim p (indiscrete 1)
  rw [hp1, mex_indiscrete, ite_eq_left rfl] at hmem
  exact (by decide : ¬ Odd 2) hmem.2

/-- **Combinatorial core of Corollary `\ref{gen_uncu}`**: $a_d(n) > 0$ for every $n \ne 1$. -/
theorem oddMexDistinctCount_pos_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    0 < oddMexDistinctCount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [oddMexDistinctCount_def, Finset.card_pos]
    refine ⟨indiscrete n, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [mem_distincts_iff, indiscrete_parts hpos.ne']
      exact Multiset.nodup_singleton n
    · rw [mex_indiscrete, ite_eq_right hn]
      exact ⟨0, rfl⟩

/-! ### Concrete Small-Value Witnesses -/

/-- Concrete evaluation witnesses on small integers `n = 0, 1`. -/
theorem excludant_zero_one_witnesses :
    sigmaDMex 0 = 1 ∧ sigmaDMex 1 = 2 ∧
    oddMexDistinctCount 0 = 1 ∧ oddMexDistinctCount 1 = 0 ∧
    sigmaDMoex 0 = 1 ∧ sigmaDMaex 0 = 0 ∧ sigmaDMaex 1 = 0 := by
  have hd0 : distincts 0 = {indiscrete 0} := by
    ext p; simp [Subsingleton.elim p (indiscrete 0)]
  have hd1 : distincts 1 = {indiscrete 1} := by
    ext p
    have hp1 : p = indiscrete 1 := Subsingleton.elim p (indiscrete 1)
    simp [hp1]
  refine ⟨?_, ?_, oddMexDistinctCount_zero, oddMexDistinctCount_one, ?_, ?_, ?_⟩
  · simp [sigmaDMex_def, hd0]
  · simp [sigmaDMex_def, hd1, mex_indiscrete]
  · simp [sigmaDMoex_def, hd0]
  · simp [sigmaDMaex_def, hd0]
  · simp [sigmaDMaex_def, hd1, maex_indiscrete]

end Papers.arxiv_2105_13875
