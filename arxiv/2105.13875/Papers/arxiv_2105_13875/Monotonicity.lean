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

public import Papers.arxiv_2105_13875.Excludants

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict Monotonicity of $\sigma_d\mathrm{mex}(n)$ for $n \ge 7$

This module formalizes Proposition 3.1 (``) of
Kaur--Bhoria--Eyyunni--Maji (`arXiv:2105.13875`):
$$\sigma_d\mathrm{mex}(n + 1) > \sigma_d\mathrm{mex}(n) \qquad \text{for all } n \ge 7.$$

Following the paper's combinatorial proof directly:
- The map $f : \mathcal{D}(n) \to \mathcal{D}(n + 1)$ incrementing the largest part by $1$ is
  injective, and its image consists of partitions whose largest part exceeds every other part by
  at least $2$.
- For every partition $\pi \in \mathcal{D}(n)$ other than the staircase partition
  $(k, k - 1, \dots, 1)$ (which exists only when $n = k(k+1)/2$ is triangular), $f$ preserves
  the minimal excludant: $\mathrm{mex}(f(\pi)) = \mathrm{mex}(\pi)$.
- For the staircase partition $\mu = (k, \dots, 1)$ of a triangular number $n = k(k+1)/2$,
  $\mathrm{mex}(\mu) = k + 1$ while $\mathrm{mex}(f(\mu)) = k$, decreasing the minimal excludant
  by $1$.
- Outside $f(\mathcal{D}(n))$, explicit witness partitions with consecutive largest parts
  contribute at least $2$: $\nu_1 = ((n+1)/2, (n-1)/2, 1)$ for odd $n \ge 7$, and
  $\nu_2 = (n/2 + 1, n/2)$ together with $\nu_3 = (n/2, n/2 - 1, 2)$ for even $n \ge 8$.

## Main declarations

- `Papers.arxiv_2105_13875.sigmaDMex_lt_succ`: Proposition `\ref{monotonic sigma d}`:
  `∀ {n : ℕ}, 7 ≤ n → sigmaDMex n < sigmaDMex (n + 1)`.
- `Papers.arxiv_2105_13875.strictMonoOn_sigmaDMex`: `StrictMonoOn sigmaDMex (Set.Ici 7)`.
- `Papers.arxiv_2105_13875.sigmaDMex_six_eq_seven`:
  `sigmaDMex 6 = 8 ∧ sigmaDMex 7 = 8`, witnessing sharpness of the threshold `7 ≤ n`
  (with minimal excludant `Nat.Partition.mex`).

## Source correspondence

Corresponds to Section 3 (``) of
`main.tex` (`arXiv:2105.13875`):
- Proposition `\ref{monotonic sigma d}`: `Papers.arxiv_2105_13875.sigmaDMex_lt_succ`,
  `Papers.arxiv_2105_13875.strictMonoOn_sigmaDMex`,
  `Papers.arxiv_2105_13875.sigmaDMex_six_eq_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13875

open Nat.Partition
open scoped Finset

/-! ### The Bump Map $f : \mathcal{D}(n) \to \mathcal{D}(n + 1)$ -/

private lemma tri_succ_mono (r : ℕ) :
    (r + 1) * (r + 2) / 2 = r * (r + 1) / 2 + (r + 1) := by
  have h1 : 2 ∣ r * (r + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
  have h2 : 2 ∣ (r + 1) * (r + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1))
  have h3 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
  omega

private def bumpLargest {n : ℕ} (hn : 0 < n) (p : n.Partition) : (n + 1).Partition where
  parts := (p.largestPart + 1) ::ₘ p.parts.erase p.largestPart
  parts_pos ha := by
    rcases Multiset.mem_cons.mp ha with rfl | ha'
    · exact Nat.succ_pos _
    · exact p.parts_pos (Multiset.mem_of_mem_erase ha')
  parts_sum := by
    have hs := congrArg Multiset.sum (Multiset.cons_erase (largestPart_mem_parts hn p))
    rw [Multiset.sum_cons, p.parts_sum] at hs
    rw [Multiset.sum_cons]
    omega

private lemma bumpLargest_mem_distincts {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hp : p ∈ distincts n) : bumpLargest hn p ∈ distincts (n + 1) := by
  rw [mem_distincts_iff] at hp ⊢
  refine Multiset.nodup_cons.mpr ⟨fun hmem ↦ ?_, hp.erase _⟩
  have := le_largestPart_of_mem (Multiset.mem_of_mem_erase hmem)
  omega

private lemma bumpLargest_largestPart {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (bumpLargest hn p).largestPart = p.largestPart + 1 := by
  rw [largestPart_eq_iff (Nat.succ_pos _)]
  refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · exact le_rfl
  · exact (le_largestPart_of_mem (Multiset.mem_of_mem_erase ha')).trans (Nat.le_succ _)

private lemma bumpLargest_largestPart_sub_one_notMem {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hp : p ∈ distincts n) :
    p.largestPart ∉ (bumpLargest hn p).parts := by
  have hnd : p.parts.Nodup := mem_distincts_iff.mp hp
  intro hmem
  rcases Multiset.mem_cons.mp hmem with h1 | h2
  · omega
  · have hcnt := Multiset.nodup_iff_count_le_one.mp hnd p.largestPart
    have hpos : 0 < (p.parts.erase p.largestPart).count p.largestPart := Multiset.count_pos.mpr h2
    rw [Multiset.count_erase_self] at hpos
    omega

private lemma bumpLargest_inj {n : ℕ} (hn : 0 < n) :
    Function.Injective (bumpLargest hn) := by
  intro p₁ p₂ heq
  have hmax : p₁.largestPart = p₂.largestPart := by
    have := congrArg largestPart heq
    rw [bumpLargest_largestPart, bumpLargest_largestPart] at this
    omega
  have hparts : (p₂.largestPart + 1) ::ₘ p₁.parts.erase p₂.largestPart =
      (p₂.largestPart + 1) ::ₘ p₂.parts.erase p₂.largestPart := by
    have := congrArg Nat.Partition.parts heq
    simpa only [bumpLargest, hmax] using this
  have herase := (Multiset.cons_inj_right _).mp hparts
  ext1
  rw [← Multiset.cons_erase (largestPart_mem_parts hn p₁),
    ← Multiset.cons_erase (largestPart_mem_parts hn p₂), hmax, herase]

/-! ### Action of `bumpLargest` on `mex` -/

private lemma mex_bumpLargest_of_ne {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hne : p.mex ≠ p.largestPart + 1) :
    (bumpLargest hn p).mex = p.mex := by
  have hlt : p.mex < p.largestPart := by
    have hle : p.mex ≤ p.largestPart + 1 := by
      by_contra h
      push Not at h
      have hmem : p.largestPart + 1 ∈ p.parts := mem_parts_of_pos_lt_mex (Nat.succ_pos _) h
      have := le_largestPart_of_mem hmem
      omega
    have hne' : p.mex ≠ p.largestPart := fun h ↦
      mex_notMem_parts p (h ▸ largestPart_mem_parts hn p)
    omega
  rw [mex_eq_iff]
  refine ⟨mex_pos p, ?_, fun j hj1 hjm ↦ ?_⟩
  · intro hmem
    rcases Multiset.mem_cons.mp hmem with h1 | h2
    · omega
    · exact mex_notMem_parts p (Multiset.mem_of_mem_erase h2)
  · have hj_mem : j ∈ p.parts := mem_parts_of_pos_lt_mex hj1 hjm
    have hj_ne : j ≠ p.largestPart := by omega
    exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hj_ne).mpr hj_mem)

private lemma mex_bumpLargest_of_eq {n : ℕ} (hn : 0 < n) {p : n.Partition} (hp : p ∈ distincts n)
    (heq : p.mex = p.largestPart + 1) :
    (bumpLargest hn p).mex = p.largestPart := by
  rw [mex_eq_iff]
  refine ⟨largestPart_pos hn p, bumpLargest_largestPart_sub_one_notMem hn hp, fun j hj1 hjl ↦ ?_⟩
  have hj_mem : j ∈ p.parts := mem_parts_of_pos_lt_mex hj1 (by omega)
  exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hjl.ne).mpr hj_mem)

private lemma card_staircase_le_one (n : ℕ) :
    #{p ∈ distincts n | p.mex = p.largestPart + 1} ≤ 1 := by
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  have h1 := Finset.mem_filter.mp hp₁
  have h2 := Finset.mem_filter.mp hp₂
  have hparts_eq : ∀ {p : n.Partition}, p ∈ distincts n → p.mex = p.largestPart + 1 →
      p.parts = (Finset.Icc 1 p.largestPart).val := fun {p} hd heq ↦ by
    refine (Multiset.Nodup.ext (mem_distincts_iff.mp hd) (Finset.Icc 1 p.largestPart).nodup).mpr
      fun a ↦ ?_
    simp only [Finset.mem_val, Finset.mem_Icc]
    exact ⟨fun ha ↦ ⟨p.parts_pos ha, le_largestPart_of_mem ha⟩,
      fun ⟨ha1, hal⟩ ↦ mem_parts_of_pos_lt_mex ha1 (by omega)⟩
  have hp1 := hparts_eq h1.1 h1.2
  have hp2 := hparts_eq h2.1 h2.2
  have hsum_Icc : ∀ k : ℕ, (Finset.Icc 1 k).val.sum = k * (k + 1) / 2 := fun k ↦ by
    have h : (Finset.Icc 1 k).val.sum = ∑ x ∈ Finset.Icc 1 k, x := by
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
    rw [h]; clear h
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos r), ih, tri_succ_mono]
  have hl1 : p₁.largestPart * (p₁.largestPart + 1) / 2 = n := by
    rw [← hsum_Icc, ← hp1, p₁.parts_sum]
  have hl2 : p₂.largestPart * (p₂.largestPart + 1) / 2 = n := by
    rw [← hsum_Icc, ← hp2, p₂.parts_sum]
  have htri_strict : StrictMono (fun k : ℕ ↦ k * (k + 1) / 2) :=
    strictMono_nat_of_lt_succ fun r ↦ by
      have h := tri_succ_mono r
      have heq : (r + 1) * (r + 1 + 1) / 2 = (r + 1) * (r + 2) / 2 := rfl
      omega
  have hl_eq : p₁.largestPart = p₂.largestPart := htri_strict.injective (hl1.trans hl2.symm)
  ext1
  rw [hp1, hp2, hl_eq]

private lemma sigmaDMex_le_sum_image_add_one {n : ℕ} (hn : 0 < n) :
    sigmaDMex n ≤ (∑ q ∈ (distincts n).image (bumpLargest hn), q.mex) + 1 := by
  rw [Finset.sum_image (fun _ _ _ _ h ↦ bumpLargest_inj hn h), sigmaDMex_def]
  have hle_sum : ∑ p ∈ distincts n, p.mex ≤
      ∑ p ∈ distincts n, ((bumpLargest hn p).mex + if p.mex = p.largestPart + 1 then 1 else 0) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    by_cases hst : p.mex = p.largestPart + 1
    · rw [ite_eq_left hst, mex_bumpLargest_of_eq hn hp hst, hst]
    · rw [ite_eq_right hst, mex_bumpLargest_of_ne hn hst, add_zero]
  refine hle_sum.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  exact Nat.add_le_add_left (card_staircase_le_one n) _

private lemma notMem_image_bumpLargest {n : ℕ} (hn : 0 < n) {q : (n + 1).Partition}
    (h1 : q.largestPart - 1 ∈ q.parts) :
    q ∉ (distincts n).image (bumpLargest hn) := by
  intro hmem
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
  rw [bumpLargest_largestPart] at h1
  exact bumpLargest_largestPart_sub_one_notMem hn hp (by simpa using h1)

/-! ### Explicit Witness Partitions Outside $f(\mathcal{D}(n))$ -/

/-- Witness partition $\nu_1 = ((n + 1)/2, (n - 1)/2, 1) \in \mathcal{D}(n + 1)$ for odd
$n \ge 7$, written with explicit `::ₘ` constructors. -/
private def witnessOdd {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) : (n + 1).Partition where
  parts := ((n + 1) / 2) ::ₘ ((n - 1) / 2) ::ₘ {1}
  parts_pos ha := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  parts_sum := by
    obtain ⟨k, rfl⟩ := hodd
    simp only [Multiset.sum_cons, Multiset.sum_singleton]
    omega

private lemma witnessOdd_mem_sdiff {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    witnessOdd hn hodd ∈ distincts (n + 1) \ (distincts n).image (bumpLargest (by omega)) := by
  obtain ⟨k, rfl⟩ := hodd
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1 - 1) / 2 = k := by omega
  have hparts : (witnessOdd hn ⟨k, rfl⟩).parts = (k + 1) ::ₘ k ::ₘ {1} := by
    simp only [witnessOdd, h1, h2]
  rw [Finset.mem_sdiff, mem_distincts_iff]
  refine ⟨?_, ?_⟩
  · rw [hparts]
    simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Multiset.nodup_singleton, and_true, not_or]
    omega
  · have hl : (witnessOdd hn ⟨k, rfl⟩).largestPart = k + 1 := by
      rw [largestPart_eq_iff (by omega), hparts]
      refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    refine notMem_image_bumpLargest (by omega) ?_
    rw [hl, hparts, show k + 1 - 1 = k by omega]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)

private lemma witnessOdd_mex {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    (witnessOdd hn hodd).mex = 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1 - 1) / 2 = k := by omega
  have hparts : (witnessOdd hn ⟨k, rfl⟩).parts = (k + 1) ::ₘ k ::ₘ {1} := by
    simp only [witnessOdd, h1, h2]
  rw [mex_eq_iff, hparts]
  refine ⟨by omega, ?_, fun j hj1 hj2 ↦ ?_⟩
  · simp only [Multiset.mem_cons, Multiset.mem_singleton, not_or]
    omega
  · obtain rfl : j = 1 := by omega
    simp

/-- First even witness $\nu_2 = (n/2 + 1, n/2) \in \mathcal{D}(n + 1)$ for even $n \ge 8$. -/
private def witnessEven1 {n : ℕ} (hn : 8 ≤ n) (heven : Even n) : (n + 1).Partition where
  parts := (n / 2 + 1) ::ₘ {n / 2}
  parts_pos ha := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  parts_sum := by
    obtain ⟨k, rfl⟩ := heven
    simp only [Multiset.sum_cons, Multiset.sum_singleton]
    omega

/-- Second even witness $\nu_3 = (n/2, n/2 - 1, 2) \in \mathcal{D}(n + 1)$ for even $n \ge 8$. -/
private def witnessEven2 {n : ℕ} (hn : 8 ≤ n) (heven : Even n) : (n + 1).Partition where
  parts := (n / 2) ::ₘ (n / 2 - 1) ::ₘ {2}
  parts_pos ha := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  parts_sum := by
    obtain ⟨k, rfl⟩ := heven
    simp only [Multiset.sum_cons, Multiset.sum_singleton]
    omega

private lemma witnessEven1_mem_sdiff {n : ℕ} (hn : 8 ≤ n) (heven : Even n) :
    witnessEven1 hn heven ∈ distincts (n + 1) \ (distincts n).image (bumpLargest (by omega)) := by
  obtain ⟨k, rfl⟩ := heven
  have h1 : (k + k) / 2 = k := by omega
  have hparts : (witnessEven1 hn ⟨k, rfl⟩).parts = (k + 1) ::ₘ {k} := by
    simp only [witnessEven1, h1]
  rw [Finset.mem_sdiff, mem_distincts_iff]
  refine ⟨?_, ?_⟩
  · rw [hparts]
    simp only [Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
    omega
  · have hl : (witnessEven1 hn ⟨k, rfl⟩).largestPart = k + 1 := by
      rw [largestPart_eq_iff (by omega), hparts]
      refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> omega
    refine notMem_image_bumpLargest (by omega) ?_
    rw [hl, hparts, show k + 1 - 1 = k by omega]
    exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)

private lemma witnessEven2_mem_sdiff {n : ℕ} (hn : 8 ≤ n) (heven : Even n) :
    witnessEven2 hn heven ∈ distincts (n + 1) \ (distincts n).image (bumpLargest (by omega)) := by
  obtain ⟨k, rfl⟩ := heven
  have h1 : (k + k) / 2 = k := by omega
  have hparts : (witnessEven2 hn ⟨k, rfl⟩).parts = k ::ₘ (k - 1) ::ₘ {2} := by
    simp only [witnessEven2, h1]
  rw [Finset.mem_sdiff, mem_distincts_iff]
  refine ⟨?_, ?_⟩
  · rw [hparts]
    simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Multiset.nodup_singleton, and_true, not_or]
    omega
  · have hl : (witnessEven2 hn ⟨k, rfl⟩).largestPart = k := by
      rw [largestPart_eq_iff (by omega), hparts]
      refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    refine notMem_image_bumpLargest (by omega) ?_
    rw [hl, hparts]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)

private lemma witnessEven1_ne_witnessEven2 {n : ℕ} (hn : 8 ≤ n) (heven : Even n) :
    witnessEven1 hn heven ≠ witnessEven2 hn heven := by
  intro h
  have hc := congrArg (fun p : (n + 1).Partition ↦ Multiset.card p.parts) h
  simp [witnessEven1, witnessEven2] at hc

/-! ### Main Theorem: Proposition `\ref{monotonic sigma d}` -/

/-- **Proposition `\ref{monotonic sigma d}`**: for every $n \ge 7$,
$\sigma_d\mathrm{mex}(n + 1) > \sigma_d\mathrm{mex}(n)$. -/
theorem sigmaDMex_lt_succ {n : ℕ} (hn : 7 ≤ n) :
    sigmaDMex n < sigmaDMex (n + 1) := by
  have hn0 : 0 < n := by omega
  have hsub : (distincts n).image (bumpLargest hn0) ⊆ distincts (n + 1) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact bumpLargest_mem_distincts hn0 hp
  have hsplit : sigmaDMex (n + 1) =
      (∑ q ∈ (distincts n).image (bumpLargest hn0), q.mex) +
      (∑ q ∈ distincts (n + 1) \ (distincts n).image (bumpLargest hn0), q.mex) := by
    rw [sigmaDMex_def, ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hsub]
  have hbase := sigmaDMex_le_sum_image_add_one hn0
  have hcomp : 2 ≤ ∑ q ∈ distincts (n + 1) \ (distincts n).image (bumpLargest hn0), q.mex := by
    rcases Nat.even_or_odd n with hev | hodd
    · have hn8 : 8 ≤ n := by
        obtain ⟨k, rfl⟩ := hev; omega
      have hmem1 := witnessEven1_mem_sdiff hn8 hev
      have hmem2 := witnessEven2_mem_sdiff hn8 hev
      have hne := witnessEven1_ne_witnessEven2 hn8 hev
      have hpair : ({witnessEven1 hn8 hev, witnessEven2 hn8 hev} : Finset (n + 1).Partition) ⊆
          distincts (n + 1) \ (distincts n).image (bumpLargest hn0) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have hsum_pair :
          ∑ q ∈ ({witnessEven1 hn8 hev, witnessEven2 hn8 hev} : Finset (n + 1).Partition), q.mex ≤
          ∑ q ∈ distincts (n + 1) \ (distincts n).image (bumpLargest hn0), q.mex :=
        Finset.sum_le_sum_of_subset hpair
      rw [Finset.sum_pair hne] at hsum_pair
      have h1 := mex_pos (witnessEven1 hn8 hev)
      have h2 := mex_pos (witnessEven2 hn8 hev)
      omega
    · have hmem := witnessOdd_mem_sdiff hn hodd
      have hsingle : (witnessOdd hn hodd).mex ≤
          ∑ q ∈ distincts (n + 1) \ (distincts n).image (bumpLargest hn0), q.mex :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      rw [witnessOdd_mex hn hodd] at hsingle
      exact hsingle
  omega

/-- Strict monotonicity of $\sigma_d\mathrm{mex}$ on $[7, \infty)$ (`Set.Ici 7`). -/
theorem strictMonoOn_sigmaDMex : StrictMonoOn sigmaDMex (Set.Ici 7) := by
  intro a ha b hb hab
  have ha7 : 7 ≤ a := ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact sigmaDMex_lt_succ ha7
  | succ k ih =>
    have hlt := ih (by simp; omega) (by omega)
    exact hlt.trans (sigmaDMex_lt_succ (by omega))

private lemma distinctCountMinPartGt_eq_zero_of_pos_of_le {m i : ℕ} (hm : 0 < m) (hmi : m ≤ i) :
    distinctCountMinPartGt m i = 0 := by
  rw [distinctCountMinPartGt_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hgt := (mem_distinctsMinPartGt_iff.mp hp).2
  have hne : p.parts ≠ 0 := fun h0 ↦ by
    have := p.parts_sum
    simp [h0] at this
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have := hgt a ha
  have := p.le_of_mem_parts ha
  omega

/-- Concrete sharpness witness showing that `7 ≤ n` in `sigmaDMex_lt_succ` cannot be weakened to
`6 ≤ n`: $\sigma_d\mathrm{mex}(6) = 8 = \sigma_d\mathrm{mex}(7)$ (using `Nat.Partition.mex`). -/
theorem sigmaDMex_six_eq_seven : sigmaDMex 6 = 8 ∧ sigmaDMex 7 = 8 := by
  have h0 : ∀ i, distinctCountMinPartGt 0 i = 1 := distinctCountMinPartGt_zero_left
  have hle : ∀ m i, 0 < m → m ≤ i → distinctCountMinPartGt m i = 0 :=
    fun _ _ hm hmi ↦ distinctCountMinPartGt_eq_zero_of_pos_of_le hm hmi
  have h32 : distinctCountMinPartGt 3 2 = 1 := by
    rw [distinctCountMinPartGt_eq_add, hle 3 3 (by omega) le_rfl, h0]; decide
  have h43 : distinctCountMinPartGt 4 3 = 1 := by
    rw [distinctCountMinPartGt_eq_add, hle 4 4 (by omega) le_rfl, h0]; decide
  have h42 : distinctCountMinPartGt 4 2 = 1 := by
    rw [distinctCountMinPartGt_eq_add, h43, hle 1 3 (by omega) (by omega)]; decide
  have h54 : distinctCountMinPartGt 5 4 = 1 := by
    rw [distinctCountMinPartGt_eq_add, hle 5 5 (by omega) le_rfl, h0]; decide
  have h53 : distinctCountMinPartGt 5 3 = 1 := by
    rw [distinctCountMinPartGt_eq_add, h54, hle 1 4 (by omega) (by omega)]; decide
  have h52 : distinctCountMinPartGt 5 2 = 1 := by
    rw [distinctCountMinPartGt_eq_add, h53, hle 2 3 (by omega) (by omega)]; decide
  have h51 : distinctCountMinPartGt 5 1 = 2 := by
    rw [distinctCountMinPartGt_eq_add, h52, h32]; decide
  have h65 : distinctCountMinPartGt 6 5 = 1 := by
    rw [distinctCountMinPartGt_eq_add, hle 6 6 (by omega) le_rfl, h0]; decide
  have h64 : distinctCountMinPartGt 6 4 = 1 := by
    rw [distinctCountMinPartGt_eq_add, h65, hle 1 5 (by omega) (by omega)]; decide
  have h63 : distinctCountMinPartGt 6 3 = 1 := by
    rw [distinctCountMinPartGt_eq_add, h64, hle 2 4 (by omega) (by omega)]; decide
  have h62 : distinctCountMinPartGt 6 2 = 1 := by
    rw [distinctCountMinPartGt_eq_add, h63, hle 3 3 (by omega) le_rfl]; decide
  have h61 : distinctCountMinPartGt 6 1 = 2 := by
    rw [distinctCountMinPartGt_eq_add, h62, h42]; decide
  have h60 : distinctCountMinPartGt 6 0 = 4 := by
    rw [distinctCountMinPartGt_eq_add, h61, h51]; decide
  have h76 : distinctCountMinPartGt 7 6 = 1 := by
    rw [distinctCountMinPartGt_eq_add, hle 7 7 (by omega) le_rfl, h0]; decide
  have h75 : distinctCountMinPartGt 7 5 = 1 := by
    rw [distinctCountMinPartGt_eq_add, h76, hle 1 6 (by omega) (by omega)]; decide
  have h74 : distinctCountMinPartGt 7 4 = 1 := by
    rw [distinctCountMinPartGt_eq_add, h75, hle 2 5 (by omega) (by omega)]; decide
  have h73 : distinctCountMinPartGt 7 3 = 1 := by
    rw [distinctCountMinPartGt_eq_add, h74, hle 3 4 (by omega) (by omega)]; decide
  have h72 : distinctCountMinPartGt 7 2 = 2 := by
    rw [distinctCountMinPartGt_eq_add, h73, h43]; decide
  have h71 : distinctCountMinPartGt 7 1 = 3 := by
    rw [distinctCountMinPartGt_eq_add, h72, h52]; decide
  have h70 : distinctCountMinPartGt 7 0 = 5 := by
    rw [distinctCountMinPartGt_eq_add, h71, h61]; decide
  refine ⟨?_, ?_⟩
  · rw [sigmaDMex_eq_sum_distinctCountMexGt]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      distinctCountMexGt_eq, h0, h32, h51, h60]
    decide
  · rw [sigmaDMex_eq_sum_distinctCountMexGt]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      distinctCountMexGt_eq, h42, h61, h70, hle 1 3 (by omega) (by omega)]
    decide

end Papers.arxiv_2105_13875
