module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import Papers.arxiv_2102_08476.Sketches
public import CslibFrontier.Computability.Streaming.Basic

import Papers.arxiv_2102_08476.TopKKernels
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Õ(k²)`-Space `O(log min(k, r))`-Approximation for `Max Unique Coverage` (Section 4.3)

This module formalizes Section 4.3 (`thm:alg4`, `main.tex:473-475`) of McGregor, Tench, and Vu
(arXiv:2102.08476):

* `sieveStreaming_approx`: deterministic one-pass Sieve-Streaming (`BadanidiyuruMKK14`/`MV18`)
  achieving a `2 * (1 + γ)`-approximation (`2.01` for `γ = 1 / 200`) to `Max Coverage`.
* `demaine_uc_of_mc`: probabilistic extraction (`DemaineFHS08`) finding a subcollection `Q ⊆ C`
  with unique coverage at least `#(indexedCovered S C) / (8 * (Nat.log 2 (min #C r) + 1))`.
* `theorem_alg4_uc` (`thm:alg4`, `main.tex:473-475`): randomized one-pass `Õ(k²)`-space algorithm
  (space independent of `r`) achieving an `O(log min(k, r))`-approximation to
  `Max Unique Coverage`.
-/

namespace Papers.arxiv_2102_08476

open Finset
open Cslib.Streaming
open Cslib.Probability

public section

section Alg4UC

/-- State of one threshold bucket in Sieve-Streaming: `(count_seen, kept_pairs)` where each pair
stores `(stream_idx, set)` and at most `k` pairs are stored. -/
abbrev SieveBucketState (n : ℕ) : Type :=
  ℕ × Finset (ℕ × Finset (Fin n))

/-- One-step Sieve-Streaming update at threshold `τ`: add `(cnt, S)` if fewer than `k` sets are
stored and the marginal coverage gain `#(S \ covered)` is at least `τ / (2 * k)`. -/
noncomputable def sieveStep {n : ℕ} (k : ℕ) (τ : ℝ) (st : SieveBucketState n)
    (S : Finset (Fin n)) : SieveBucketState n :=
  if st.2.card < k ∧ τ / (2 * (k : ℝ)) ≤ ((S \ st.2.biUnion Prod.snd).card : ℝ) then
    (st.1 + 1, insert (st.1, S) st.2)
  else
    (st.1 + 1, st.2)

/-- Run one Sieve-Streaming threshold over a stream of sets. -/
noncomputable def sieveMaintain {n : ℕ} (k : ℕ) (τ : ℝ) (s : List (Finset (Fin n))) :
    SieveBucketState n :=
  s.foldl (sieveStep k τ) (0, ∅)

private theorem sieveMaintain_spec {n : ℕ} (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (s : List (Finset (Fin n))) :
    let st := sieveMaintain k τ s
    st.1 = s.length ∧
    (∀ p ∈ st.2, ∃ h : p.1 < s.length, p.2 = s[p.1]'h) ∧
    (st.2.image Prod.fst).card = st.2.card ∧
    st.2.card ≤ k ∧
    (st.2.card : ℝ) * (τ / (2 * (k : ℝ))) ≤ ((st.2.biUnion Prod.snd).card : ℝ) ∧
    (st.2.card < k → ∀ (i : ℕ) (hi : i < s.length),
      ((s[i]'hi \ st.2.biUnion Prod.snd).card : ℝ) < τ / (2 * (k : ℝ))) := by
  induction s using List.reverseRecOn with
  | nil => simp [sieveMaintain]
  | append_singleton xs S ih =>
    rcases ih with ⟨hlen, hmem, hinj, hcard, hgain, hrej⟩
    have hstep : sieveMaintain k τ (xs ++ [S]) = sieveStep k τ (sieveMaintain k τ xs) S := by
      simp [sieveMaintain, List.foldl_append]
    set st := sieveMaintain k τ xs
    have hnotmem : (st.1, S) ∉ st.2 := fun h => by
      obtain ⟨hlt, _⟩ := hmem _ h; omega
    have hnotfst : st.1 ∉ st.2.image Prod.fst := fun h => by
      obtain ⟨p, hp, hp1⟩ := mem_image.mp h
      obtain ⟨hlt, _⟩ := hmem p hp; omega
    rw [hstep, sieveStep]
    dsimp only
    split_ifs with hcond
    · rcases hcond with ⟨hlt_k, hmg⟩
      have hbi_eq : (insert (st.1, S) st.2).biUnion Prod.snd =
          (st.2.biUnion Prod.snd) ∪ (S \ st.2.biUnion Prod.snd) := by
        ext x; simp only [biUnion_insert, mem_union, mem_sdiff]; tauto
      have hdisj : Disjoint (st.2.biUnion Prod.snd) (S \ st.2.biUnion Prod.snd) :=
        disjoint_sdiff
      have hbi_card : ((insert (st.1, S) st.2).biUnion Prod.snd).card =
          (st.2.biUnion Prod.snd).card + (S \ st.2.biUnion Prod.snd).card := by
        rw [hbi_eq, card_union_of_disjoint hdisj]
      refine ⟨by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl | hpst
        · exact ⟨by simp [hlen], by simp [hlen]⟩
        · obtain ⟨hlt, heq⟩ := hmem p hpst
          exact ⟨by simp; omega, by rw [List.getElem_append_left hlt]; exact heq⟩
      · rw [image_insert, card_insert_of_notMem hnotfst, card_insert_of_notMem hnotmem, hinj]
      · rw [card_insert_of_notMem hnotmem]; omega
      · rw [card_insert_of_notMem hnotmem, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          hbi_card, Nat.cast_add]
        linarith
      · intro hlt_k' i hi
        have hlt_k'' : st.2.card < k := by rw [card_insert_of_notMem hnotmem] at hlt_k'; omega
        have hbi_sub : st.2.biUnion Prod.snd ⊆ (insert (st.1, S) st.2).biUnion Prod.snd :=
          biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _)
        by_cases hix : i < xs.length
        · rw [List.getElem_append_left hix]
          have hsub : xs[i]'hix \ (insert (st.1, S) st.2).biUnion Prod.snd ⊆
              xs[i]'hix \ st.2.biUnion Prod.snd := sdiff_subset_sdiff Subset.rfl hbi_sub
          exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hsub)) (hrej hlt_k'' i hix)
        · have hieq : i = xs.length := by simp at hi; omega
          have hget : (xs ++ [S])[i]'hi = S := by subst hieq; simp
          rw [hget]
          have hSsub : S ⊆ (insert (st.1, S) st.2).biUnion Prod.snd :=
            subset_biUnion_of_mem Prod.snd (mem_insert_self (st.1, S) st.2)
          rw [sdiff_eq_empty_iff_subset.mpr hSsub, card_empty, Nat.cast_zero]
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
          positivity
    · refine ⟨by simp [hlen], ?_, hinj, hcard, hgain, ?_⟩
      · intro p hp
        obtain ⟨hlt, heq⟩ := hmem p hp
        exact ⟨by simp; omega, by rw [List.getElem_append_left hlt]; exact heq⟩
      · intro hlt_k i hi
        by_cases hix : i < xs.length
        · rw [List.getElem_append_left hix]; exact hrej hlt_k i hix
        · have hieq : i = xs.length := by simp at hi; omega
          have hget : (xs ++ [S])[i]'hi = S := by subst hieq; simp
          rw [hget]
          push Not at hcond
          exact hcond hlt_k

/-- **Sieve-Streaming Approximation (`BadanidiyuruMKK14`/`MV18`, `main.tex:477`)**: for any `γ > 0`
and `A` with `n ≤ (1 + γ)^A`, running `sieveMaintain` across the `A + 1` geometric thresholds
`(1 + γ)^a` finds a threshold `a` whose stored `≤ k` sets cover at least `opt / (2 * (1 + γ))`
elements (setting `γ = 1 / 200` gives a `2.01`-approximation). -/
theorem sieveStreaming_approx {n : ℕ} (k A : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hA : (n : ℝ) ≤ (1 + γ) ^ A) (s : List (Finset (Fin n))) :
    ∃ a : Fin (A + 1),
      let kept := (sieveMaintain k ((1 + γ) ^ a.val) s).2
      (maxCoverage k s.toFinset : ℝ) ≤
        2 * (1 + γ) * ((indexedCovered (fun i => s.getD i ∅) (kept.image Prod.fst)).card : ℝ) := by
  classical
  set S : ℕ → Finset (Fin n) := fun i => s.getD i ∅
  set opt := maxCoverage k s.toFinset with hopt_def
  have hopt_eq : opt = indexedMaxCoverage k S (range s.length) := by
    rw [hopt_def, ← image_range_getD_eq_toFinset s, indexedMaxCoverage_eq_maxCoverage_image]
  by_cases hopt0 : opt = 0
  · refine ⟨⟨0, Nat.succ_pos A⟩, ?_⟩
    dsimp only
    rw [hopt0, Nat.cast_zero]
    positivity
  · have hopt_pos : 1 ≤ opt := Nat.pos_of_ne_zero hopt0
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      have : opt = 0 := by
        rw [hopt_eq, indexedMaxCoverage_eq_sup]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun I hI => ?_)
        have hIe : I = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk' ▸ (mem_filter.mp hI).2))
        simp [hIe, indexedCovered_empty]
      omega
    have hopt_le_n : opt ≤ n := by
      obtain ⟨C, _, _, hCeq⟩ := exists_opt_maxCoverage k s.toFinset
      rw [hopt_def, ← hCeq]; exact (card_le_univ _).trans (by simp)
    have h1g : 1 < 1 + γ := by linarith
    let goodA : Finset (Fin (A + 1)) :=
      Finset.univ.filter fun a => (1 + γ) ^ a.val ≤ (opt : ℝ)
    have hgoodA_ne : goodA.Nonempty :=
      ⟨⟨0, Nat.succ_pos A⟩, mem_filter.mpr ⟨mem_univ _, by
        simpa using (Nat.one_le_cast (α := ℝ).mpr hopt_pos)⟩⟩
    let astar : Fin (A + 1) := Finset.max' goodA hgoodA_ne
    have hastar_le : (1 + γ) ^ astar.val ≤ (opt : ℝ) :=
      (mem_filter.mp (Finset.max'_mem goodA hgoodA_ne)).2
    have hopt_lt : (opt : ℝ) ≤ (1 + γ) * (1 + γ) ^ astar.val := by
      by_cases htop : astar.val = A
      · calc (opt : ℝ) ≤ n := by exact_mod_cast hopt_le_n
          _ ≤ (1 + γ) ^ A := hA
          _ = 1 * (1 + γ) ^ astar.val := by rw [htop, one_mul]
          _ ≤ (1 + γ) * (1 + γ) ^ astar.val :=
              mul_le_mul_of_nonneg_right h1g.le (by positivity)
      · have hltA : astar.val + 1 < A + 1 := by omega
        let anext : Fin (A + 1) := ⟨astar.val + 1, hltA⟩
        have hnot : anext ∉ goodA := fun hmem => by
          have hle := Finset.le_max' goodA anext hmem
          change astar.val + 1 ≤ astar.val at hle; omega
        rw [mem_filter] at hnot
        push Not at hnot
        have hgt := hnot (mem_univ anext)
        simpa only [anext, pow_succ'] using hgt.le
    set τ : ℝ := (1 + γ) ^ astar.val
    have hτ_pos : 0 < τ := by positivity
    have hspec := sieveMaintain_spec k hτ_pos s
    set kept := (sieveMaintain k τ s).2
    have hbi_eq : indexedCovered S (kept.image Prod.fst) = kept.biUnion Prod.snd := by
      ext x
      simp only [mem_indexedCovered, mem_image, mem_biUnion]
      constructor
      · rintro ⟨i, ⟨p, hp, rfl⟩, hx⟩
        obtain ⟨hlt, heq⟩ := hspec.2.1 p hp
        refine ⟨p, hp, ?_⟩
        rw [heq, ← getD_eq_getElem_of_lt s ∅ hlt]; exact hx
      · rintro ⟨p, hp, hx⟩
        obtain ⟨hlt, heq⟩ := hspec.2.1 p hp
        refine ⟨p.1, ⟨p, hp, rfl⟩, ?_⟩
        simp only [S]
        rw [getD_eq_getElem_of_lt s ∅ hlt, ← heq]; exact hx
    refine ⟨astar, ?_⟩
    change (opt : ℝ) ≤ 2 * (1 + γ) * ((indexedCovered S (kept.image Prod.fst)).card : ℝ)
    rw [hbi_eq]
    have hkR_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    by_cases hfull : kept.card = k
    · have hg := hspec.2.2.2.2.1
      rw [hfull] at hg
      have hdiv : (k : ℝ) * (τ / (2 * (k : ℝ))) = τ / 2 := by field_simp
      rw [hdiv] at hg
      nlinarith
    · have hlt_k : kept.card < k := lt_of_le_of_ne hspec.2.2.2.1 hfull
      have hneF : ((range s.length).powerset.filter fun J => J.card ≤ k).Nonempty :=
        ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
      obtain ⟨O, hOF, hOeq⟩ := exists_mem_eq_sup _ hneF (fun I => (indexedCovered S I).card)
      have hOΩ : O ⊆ range s.length := mem_powerset.mp (mem_filter.mp hOF).1
      have hOk : O.card ≤ k := (mem_filter.mp hOF).2
      have hcov_O : (indexedCovered S O).card ≤
          (kept.biUnion Prod.snd).card + ∑ i ∈ O, (S i \ kept.biUnion Prod.snd).card := by
        have hsub : indexedCovered S O ⊆
            (kept.biUnion Prod.snd) ∪ O.biUnion (fun i => S i \ kept.biUnion Prod.snd) := by
          intro x hx
          by_cases hxk : x ∈ kept.biUnion Prod.snd
          · exact mem_union_left _ hxk
          · obtain ⟨i, hiO, hxi⟩ := mem_indexedCovered.mp hx
            exact mem_union_right _ (mem_biUnion.mpr ⟨i, hiO, mem_sdiff.mpr ⟨hxi, hxk⟩⟩)
        exact (card_le_card hsub).trans
          ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      have hsum_O : (∑ i ∈ O, ((S i \ kept.biUnion Prod.snd).card : ℝ)) ≤
          (O.card : ℝ) * (τ / (2 * (k : ℝ))) := by
        calc ∑ i ∈ O, ((S i \ kept.biUnion Prod.snd).card : ℝ)
            ≤ ∑ _i ∈ O, (τ / (2 * (k : ℝ))) := by
              refine sum_le_sum fun i hi => ?_
              have hlt := mem_range.mp (hOΩ hi)
              have hSi : S i = s[i]'hlt := getD_eq_getElem_of_lt s ∅ hlt
              rw [hSi]
              exact (hspec.2.2.2.2.2 hlt_k i hlt).le
          _ = (O.card : ℝ) * (τ / (2 * (k : ℝ))) := by simp
      have hO_le_k : (O.card : ℝ) * (τ / (2 * (k : ℝ))) ≤ τ / 2 := by
        calc (O.card : ℝ) * (τ / (2 * (k : ℝ)))
            ≤ (k : ℝ) * (τ / (2 * (k : ℝ))) := by
              have : (O.card : ℝ) ≤ k := by exact_mod_cast hOk
              exact mul_le_mul_of_nonneg_right this (by positivity)
          _ = τ / 2 := by field_simp
      have hoptR : (opt : ℝ) ≤ ((kept.biUnion Prod.snd).card : ℝ) + τ / 2 := by
        have h1 : (opt : ℝ) = ((indexedCovered S O).card : ℝ) := by
          rw [hopt_eq, indexedMaxCoverage_eq_sup, hOeq]
        have h2 : ((indexedCovered S O).card : ℝ) ≤
            ((kept.biUnion Prod.snd).card : ℝ) +
              ∑ i ∈ O, ((S i \ kept.biUnion Prod.snd).card : ℝ) := by exact_mod_cast hcov_O
        linarith
      nlinarith

/-- Elementary inequality `(1 - 1 / M) ^ (c - 1) ≥ 1 / 8` for `M ≥ 2` and `c ≤ 2 * M - 1`,
used in the probabilistic analysis of Demaine et al. (`DemaineFHS08`). -/
private theorem one_sub_inv_pow_ge_inv_eight {M c : ℕ} (hM : 2 ≤ M) (hc : c ≤ 2 * M - 1) :
    (1 : ℝ) / 8 ≤ (1 - (1 : ℝ) / M) ^ (c - 1) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM1_eq : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hbase_pos : 0 < 1 - (1 : ℝ) / M := by
    rw [sub_pos, div_lt_one hMpos]; exact_mod_cast (by omega : 1 < M)
  have hinv : (1 - (1 : ℝ) / M)⁻¹ = 1 + 1 / ((M - 1 : ℕ) : ℝ) := by
    have hM1ne : (M : ℝ) - 1 ≠ 0 := by linarith
    rw [hM1_eq]; field_simp; ring
  have h1le : (1 : ℝ) ≤ (1 - (1 : ℝ) / M)⁻¹ := by
    rw [hinv]; linarith [div_pos zero_lt_one hM1pos]
  have hexp1 : (1 - (1 : ℝ) / M)⁻¹ ≤ Real.exp (1 / ((M - 1 : ℕ) : ℝ)) := by
    rw [hinv, add_comm]; exact Real.add_one_le_exp _
  have hpow_le : ((1 - (1 : ℝ) / M)⁻¹) ^ (c - 1) ≤ Real.exp 2 := by
    calc ((1 - (1 : ℝ) / M)⁻¹) ^ (c - 1)
        ≤ ((1 - (1 : ℝ) / M)⁻¹) ^ (2 * (M - 1)) := pow_le_pow_right₀ h1le (by omega)
      _ ≤ (Real.exp (1 / ((M - 1 : ℕ) : ℝ))) ^ (2 * (M - 1)) :=
          pow_le_pow_left₀ (by linarith) hexp1 _
      _ = Real.exp ((2 * (M - 1) : ℕ) * (1 / ((M - 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp 2 := by
          congr 1
          rw [Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hM1pos.ne']
  have hexp2_lt : Real.exp 2 < 8 := by
    have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hpow_lt : ((1 - (1 : ℝ) / M)⁻¹) ^ (c - 1) < 8 := lt_of_le_of_lt hpow_le hexp2_lt
  rw [inv_pow] at hpow_lt
  have hpos_pow : 0 < (1 - (1 : ℝ) / M) ^ (c - 1) := pow_pos hbase_pos _
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  have hmul := mul_lt_mul_of_pos_right hpow_lt hpos_pow
  rw [inv_mul_cancel₀ hpos_pow.ne'] at hmul
  linarith

private theorem exists_mem_ge_of_sum_ge_local {γ : Type*} {s : Finset γ} (hs : s.Nonempty)
    (f : γ → ℝ) {c : ℝ} (hsum : (s.card : ℝ) * c ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, c ≤ f x := by
  by_contra h
  push Not at h
  have hlt : ∑ x ∈ s, f x < ∑ _x ∈ s, c := sum_lt_sum_of_nonempty hs h
  rw [sum_const, nsmul_eq_mul] at hlt
  linarith

/-- **Demaine et al. (`DemaineFHS08`, `main.tex:477-480`)**: given any finite collection `C` of sets
with element multiplicities bounded by `r`, there exists a subcollection `Q ⊆ C` whose unique
coverage is at least `#(indexedCovered S C) / (8 * (Nat.log 2 (min #C r) + 1))`. -/
theorem demaine_uc_of_mc {β α : Type*} [DecidableEq α]
    (S : β → Finset α) (C : Finset β) {r : ℕ} (hmult : ∀ x, indexedMultiplicity S C x ≤ r) :
    ∃ Q ⊆ C,
      ((indexedCovered S C).card : ℝ) ≤
        8 * ((Nat.log 2 (min C.card r) : ℝ) + 1) * ((indexedUniquelyCovered S Q).card : ℝ) := by
  classical
  by_cases hcov0 : (indexedCovered S C).card = 0
  · refine ⟨∅, empty_subset C, ?_⟩
    rw [hcov0, Nat.cast_zero]; positivity
  · set B : ℕ := Nat.log 2 (min C.card r) + 1
    have hB_pos : 1 ≤ B := Nat.succ_pos _
    let bucket (j : Fin B) : Finset α :=
      (indexedCovered S C).filter fun x =>
        2 ^ j.val ≤ indexedMultiplicity S C x ∧ indexedMultiplicity S C x < 2 ^ (j.val + 1)
    have hcover_union : indexedCovered S C ⊆ (Finset.univ : Finset (Fin B)).biUnion bucket := by
      intro x hx
      have hm1 : 1 ≤ indexedMultiplicity S C x := by
        obtain ⟨i, hiC, hxi⟩ := mem_indexedCovered.mp hx
        rw [indexedMultiplicity_eq_card_filter]
        exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hiC, hxi⟩⟩
      have hm_le_C : indexedMultiplicity S C x ≤ C.card := by
        rw [indexedMultiplicity_eq_card_filter]; exact card_filter_le _ _
      have hm_le_min : indexedMultiplicity S C x ≤ min C.card r := le_min hm_le_C (hmult x)
      have hjlt : Nat.log 2 (indexedMultiplicity S C x) < B :=
        Nat.lt_succ_of_le (Nat.log_mono_right hm_le_min)
      refine mem_biUnion.mpr ⟨⟨Nat.log 2 (indexedMultiplicity S C x), hjlt⟩, mem_univ _,
        mem_filter.mpr ⟨hx, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩⟩
    have hsum_buckets : (indexedCovered S C).card ≤ ∑ j : Fin B, (bucket j).card :=
      (card_le_card hcover_union).trans card_biUnion_le
    have hneB : (Finset.univ : Finset (Fin B)).Nonempty := ⟨⟨0, hB_pos⟩, mem_univ _⟩
    obtain ⟨jstar, _, hjstar_max⟩ := exists_max_image (Finset.univ : Finset (Fin B))
      (fun j => (bucket j).card) hneB
    have hE_ge : (indexedCovered S C).card ≤ B * (bucket jstar).card := by
      calc (indexedCovered S C).card ≤ ∑ j : Fin B, (bucket j).card := hsum_buckets
        _ ≤ ∑ _j : Fin B, (bucket jstar).card := sum_le_sum fun j hj => hjstar_max j hj
        _ = B * (bucket jstar).card := by simp [Fintype.card_fin]
    by_cases hj0 : jstar.val = 0
    · refine ⟨C, Subset.rfl, ?_⟩
      have hsub : bucket jstar ⊆ indexedUniquelyCovered S C := by
        intro x hx
        obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hx
        rw [hj0] at hlo hhi
        exact mem_indexedUniquelyCovered.mpr (by omega)
      have h1 : (indexedCovered S C).card ≤ B * (indexedUniquelyCovered S C).card :=
        hE_ge.trans (Nat.mul_le_mul_left B (card_le_card hsub))
      have h1R : ((indexedCovered S C).card : ℝ) ≤
          ((Nat.log 2 (min C.card r) : ℝ) + 1) * ((indexedUniquelyCovered S C).card : ℝ) := by
        have hBR : (B : ℝ) = (Nat.log 2 (min C.card r) : ℝ) + 1 := by simp [B]
        rw [← hBR]; exact_mod_cast h1
      have hnn : 0 ≤ ((Nat.log 2 (min C.card r) : ℝ) + 1) *
          ((indexedUniquelyCovered S C).card : ℝ) := by positivity
      linarith
    · set M : ℕ := 2 ^ jstar.val
      have hM2 : 2 ≤ M := by
        have : 1 ≤ jstar.val := Nat.pos_of_ne_zero hj0
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ jstar.val := Nat.pow_le_pow_right (by decide : 0 < 2) this
      have : NeZero M := ⟨by omega⟩
      let Qof (ω : C → Fin M) : Finset β :=
        (Finset.univ.filter fun i : C => ω i = 0).map (Function.Embedding.subtype _)
      have hQsub (ω : C → Fin M) : Qof ω ⊆ C := fun i hi => by
        obtain ⟨⟨j, hjC⟩, _, rfl⟩ := mem_map.mp hi; exact hjC
      have hper_x : ∀ x ∈ bucket jstar,
          ((Fintype.card (C → Fin M) : ℝ) / 8) ≤
            ((Finset.univ.filter fun ω : C → Fin M => x ∈ indexedUniquelyCovered S (Qof ω)).card
              : ℝ) := by
        intro x hx
        obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hx
        let Ax : Finset C := Finset.univ.filter fun i : C => x ∈ S i.1
        have hAx_card : Ax.card = indexedMultiplicity S C x := by
          rw [indexedMultiplicity_eq_card_filter]
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; exact mem_filter.mpr ⟨i.2, (mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ hEq; exact Subtype.ext hEq
          · intro i hi
            obtain ⟨hiC, hxi⟩ := mem_filter.mp hi
            exact ⟨⟨i, hiC⟩, mem_filter.mpr ⟨mem_univ _, hxi⟩, rfl⟩
        set c := Ax.card
        have hc_lo : M ≤ c := hAx_card ▸ hlo
        have hc_hi : c ≤ 2 * M - 1 := by
          have : c < 2 * M := by rw [hAx_card]; simpa only [pow_succ', M] using hhi
          omega
        let slice (i₀ : C) : Finset (C → Fin M) :=
          Fintype.piFinset fun i : C =>
            if i = i₀ then ({0} : Finset (Fin M))
            else if i ∈ Ax then Finset.univ.erase 0
            else Finset.univ
        have hslice_card (i₀ : C) (hi₀ : i₀ ∈ Ax) :
            (slice i₀).card = (M - 1) ^ (c - 1) * M ^ (C.card - c) := by
          rw [Fintype.card_piFinset]
          have hsplit : (Finset.univ : Finset C) =
              insert i₀ ((Ax.erase i₀) ∪ (Finset.univ \ Ax)) := by
            ext i; simp only [mem_univ, mem_insert, mem_union, mem_erase, mem_sdiff, true_and,
              true_iff]
            by_cases h1 : i = i₀
            · exact Or.inl h1
            · by_cases h2 : i ∈ Ax
              · exact Or.inr (Or.inl ⟨h1, h2⟩)
              · exact Or.inr (Or.inr h2)
          have hdisj1 : Disjoint (Ax.erase i₀) (Finset.univ \ Ax) := by
            rw [disjoint_left]; intro i hi1 hi2
            exact (mem_sdiff.mp hi2).2 (mem_of_mem_erase hi1)
          have hnot : i₀ ∉ (Ax.erase i₀) ∪ (Finset.univ \ Ax) := by simp [hi₀]
          rw [hsplit, prod_insert hnot, prod_union hdisj1]
          have hterm1 : (if i₀ = i₀ then ({0} : Finset (Fin M)) else if i₀ ∈ Ax then
              Finset.univ.erase 0 else Finset.univ).card = 1 := by simp
          have hterm2 : ∏ i ∈ Ax.erase i₀, (if i = i₀ then ({0} : Finset (Fin M)) else
              if i ∈ Ax then Finset.univ.erase 0 else Finset.univ).card =
              (M - 1) ^ (c - 1) := by
            have hcongr : ∀ i ∈ Ax.erase i₀, (if i = i₀ then ({0} : Finset (Fin M)) else
                if i ∈ Ax then Finset.univ.erase 0 else Finset.univ).card = M - 1 := by
              intro i hi
              obtain ⟨hne, hiAx⟩ := mem_erase.mp hi
              rw [ite_eq_right hne, ite_eq_left hiAx, card_erase_of_mem (mem_univ _), card_univ,
                Fintype.card_fin]
            rw [prod_congr rfl hcongr, prod_const, card_erase_of_mem hi₀]
          have hterm3 : ∏ i ∈ Finset.univ \ Ax, (if i = i₀ then ({0} : Finset (Fin M)) else
              if i ∈ Ax then Finset.univ.erase 0 else Finset.univ).card =
              M ^ (C.card - c) := by
            have hcongr : ∀ i ∈ Finset.univ \ Ax, (if i = i₀ then ({0} : Finset (Fin M)) else
                if i ∈ Ax then Finset.univ.erase 0 else Finset.univ).card = M := by
              intro i hi
              have hnotAx : i ∉ Ax := (mem_sdiff.mp hi).2
              have hne : i ≠ i₀ := fun h => hnotAx (h ▸ hi₀)
              rw [ite_eq_right hne, ite_eq_right hnotAx, card_univ, Fintype.card_fin]
            rw [prod_congr rfl hcongr, prod_const, card_sdiff_of_subset (subset_univ Ax), card_univ,
              Fintype.card_coe]
          rw [hterm1, hterm2, hterm3, one_mul]
        have hdisj_sl : Set.PairwiseDisjoint (Ax : Set C) slice := by
          intro i₁ hi₁ i₂ _ hne
          rw [Function.onFun, disjoint_left]
          intro ω hω₁ hω₂
          have h1 := Fintype.mem_piFinset.mp hω₁ i₁
          have h2 := Fintype.mem_piFinset.mp hω₂ i₁
          rw [ite_eq_left rfl, mem_singleton] at h1
          rw [ite_eq_right hne, ite_eq_left (Finset.mem_coe.mp hi₁)] at h2
          exact (notMem_erase 0 Finset.univ) (h1 ▸ h2)
        have hsub_uc : Ax.biUnion slice ⊆
            Finset.univ.filter fun ω : C → Fin M => x ∈ indexedUniquelyCovered S (Qof ω) := by
          intro ω hω
          obtain ⟨i₀, hi₀Ax, hωsl⟩ := mem_biUnion.mp hω
          refine mem_filter.mpr ⟨mem_univ _, mem_indexedUniquelyCovered.mpr ?_⟩
          rw [indexedMultiplicity_eq_card_filter]
          have hfil_eq : ((Qof ω).filter fun b => x ∈ S b) = {i₀.1} := by
            ext b
            simp only [mem_filter, mem_singleton, Qof, mem_map, Function.Embedding.subtype_apply]
            constructor
            · rintro ⟨⟨⟨j, hjC⟩, hj0, rfl⟩, hxj⟩
              have hjAx : (⟨j, hjC⟩ : C) ∈ Ax := mem_filter.mpr ⟨mem_univ _, hxj⟩
              by_contra hne
              have hne' : (⟨j, hjC⟩ : C) ≠ i₀ := fun h => hne (congrArg Subtype.val h)
              have hmem := Fintype.mem_piFinset.mp hωsl ⟨j, hjC⟩
              rw [ite_eq_right hne', ite_eq_left hjAx] at hmem
              exact (notMem_erase 0 Finset.univ) (hj0.2 ▸ hmem)
            · rintro rfl
              have h0 := Fintype.mem_piFinset.mp hωsl i₀
              rw [ite_eq_left rfl, mem_singleton] at h0
              exact ⟨⟨i₀, ⟨mem_univ _, h0⟩, rfl⟩, (mem_filter.mp hi₀Ax).2⟩
          rw [hfil_eq, card_singleton]
        have hcard_ge : c * (M - 1) ^ (c - 1) * M ^ (C.card - c) ≤
            (Finset.univ.filter fun ω : C → Fin M =>
              x ∈ indexedUniquelyCovered S (Qof ω)).card := by
          calc c * (M - 1) ^ (c - 1) * M ^ (C.card - c)
              = ∑ _i₀ ∈ Ax, ((M - 1) ^ (c - 1) * M ^ (C.card - c)) := by
                rw [sum_const, smul_eq_mul, mul_assoc]
            _ = ∑ i₀ ∈ Ax, (slice i₀).card :=
                sum_congr rfl fun i₀ hi₀ => (hslice_card i₀ hi₀).symm
            _ = (Ax.biUnion slice).card := (card_biUnion hdisj_sl).symm
            _ ≤ _ := card_le_card hsub_uc
        have hcard_tot : Fintype.card (C → Fin M) = M ^ C.card := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        have hc_le_C : c ≤ C.card := by
          have : Ax.card ≤ (Finset.univ : Finset C).card := card_le_univ Ax
          simpa [Fintype.card_coe] using this
        have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
        have hsplit_pow : (M : ℝ) ^ C.card =
            (M : ℝ) * (M : ℝ) ^ (c - 1) * (M : ℝ) ^ (C.card - c) := by
          rw [← pow_succ', ← pow_add]
          congr 1; omega
        have hratio_ge : (1 : ℝ) / 8 ≤
            ((c : ℝ) * (((M - 1 : ℕ) : ℝ) ^ (c - 1)) * (M : ℝ) ^ (C.card - c)) /
              (M : ℝ) ^ C.card := by
          rw [hsplit_pow]
          have hsub_eq : (((M - 1 : ℕ) : ℝ) / (M : ℝ)) = 1 - (1 : ℝ) / M := by
            rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; field_simp
          have hrew : ((c : ℝ) * (((M - 1 : ℕ) : ℝ) ^ (c - 1)) * (M : ℝ) ^ (C.card - c)) /
              ((M : ℝ) * (M : ℝ) ^ (c - 1) * (M : ℝ) ^ (C.card - c)) =
              ((c : ℝ) / M) * (1 - (1 : ℝ) / M) ^ (c - 1) := by
            rw [← hsub_eq, div_pow]
            field_simp [hMpos.ne']
          rw [hrew]
          have hcM : (1 : ℝ) ≤ (c : ℝ) / M := by
            rw [one_le_div hMpos]; exact_mod_cast hc_lo
          have h8 := one_sub_inv_pow_ge_inv_eight hM2 hc_hi
          calc (1 : ℝ) / 8 = 1 * (1 / 8) := by ring
            _ ≤ ((c : ℝ) / M) * (1 - (1 : ℝ) / M) ^ (c - 1) :=
                mul_le_mul hcM h8 (by norm_num) (by positivity)
        have hcard_geR : ((c : ℝ) * (((M - 1 : ℕ) : ℝ) ^ (c - 1)) * (M : ℝ) ^ (C.card - c)) ≤
            ((Finset.univ.filter fun ω : C → Fin M => x ∈ indexedUniquelyCovered S (Qof ω)).card
              : ℝ) := by exact_mod_cast hcard_ge
        rw [hcard_tot, Nat.cast_pow]
        have hMp : (0 : ℝ) < (M : ℝ) ^ C.card := by positivity
        have h1 := (le_div_iff₀ hMp).mp hratio_ge
        linarith
      have hsum_swap :
          ((Finset.univ : Finset (C → Fin M)).card : ℝ) * (((bucket jstar).card : ℝ) / 8) ≤
            ∑ ω : C → Fin M, ((indexedUniquelyCovered S (Qof ω)).card : ℝ) := by
        have hswap : ∑ x ∈ bucket jstar,
            ((Finset.univ.filter fun ω : C → Fin M => x ∈ indexedUniquelyCovered S (Qof ω)).card
              : ℝ) ≤
            ∑ ω : C → Fin M, ((indexedUniquelyCovered S (Qof ω)).card : ℝ) := by
          have hnat : ∑ x ∈ bucket jstar,
              (Finset.univ.filter fun ω : C → Fin M => x ∈ indexedUniquelyCovered S (Qof ω)).card ≤
              ∑ ω : C → Fin M, (indexedUniquelyCovered S (Qof ω)).card := by
            calc ∑ x ∈ bucket jstar,
                  (Finset.univ.filter fun ω : C → Fin M =>
                    x ∈ indexedUniquelyCovered S (Qof ω)).card
                = ∑ x ∈ bucket jstar, ∑ ω : C → Fin M,
                    if x ∈ indexedUniquelyCovered S (Qof ω) then 1 else 0 := by
                  simp_rw [card_filter]
              _ = ∑ ω : C → Fin M, ∑ x ∈ bucket jstar,
                    if x ∈ indexedUniquelyCovered S (Qof ω) then 1 else 0 := sum_comm
              _ = ∑ ω : C → Fin M,
                    ((bucket jstar).filter fun x => x ∈ indexedUniquelyCovered S (Qof ω)).card := by
                  simp_rw [card_filter]
              _ ≤ ∑ ω : C → Fin M, (indexedUniquelyCovered S (Qof ω)).card :=
                  sum_le_sum fun ω _ => card_le_card fun x hx => (mem_filter.mp hx).2
          exact_mod_cast hnat
        calc ((Finset.univ : Finset (C → Fin M)).card : ℝ) * (((bucket jstar).card : ℝ) / 8)
            = ∑ _x ∈ bucket jstar, ((Fintype.card (C → Fin M) : ℝ) / 8) := by
              rw [sum_const, nsmul_eq_mul, card_univ]; ring
          _ ≤ ∑ x ∈ bucket jstar,
              ((Finset.univ.filter fun ω : C → Fin M => x ∈ indexedUniquelyCovered S (Qof ω)).card
                : ℝ) := sum_le_sum hper_x
          _ ≤ _ := hswap
      have hneΩ : (Finset.univ : Finset (C → Fin M)).Nonempty := ⟨fun _ => 0, mem_univ _⟩
      obtain ⟨ωstar, _, hωge⟩ := exists_mem_ge_of_sum_ge_local hneΩ
        (fun ω => ((indexedUniquelyCovered S (Qof ω)).card : ℝ)) hsum_swap
      refine ⟨Qof ωstar, hQsub ωstar, ?_⟩
      have hE_geR : ((indexedCovered S C).card : ℝ) ≤
          ((Nat.log 2 (min C.card r) : ℝ) + 1) * ((bucket jstar).card : ℝ) := by
        have hBR : (B : ℝ) = (Nat.log 2 (min C.card r) : ℝ) + 1 := by simp [B]
        rw [← hBR]; exact_mod_cast hE_ge
      have hBnn : 0 ≤ (Nat.log 2 (min C.card r) : ℝ) + 1 := by positivity
      nlinarith

/-- Single-guess state for Section 4.3 (`thm:alg4`): either `none` (aborted because a subsampled
set exceeded `cap`) or `some` holding `A + 1` parallel Sieve-Streaming threshold buckets. -/
abbrev SieveGuessState (n A : ℕ) : Type :=
  Option (Fin (A + 1) → SieveBucketState n)

/-- Update one guess level of the Section 4.3 algorithm with subsampled set `S'`. -/
noncomputable def sieveGuessUpdate {n A : ℕ} (k cap : ℕ) (γ : ℝ)
    (st : SieveGuessState n A) (S' : Finset (Fin n)) : SieveGuessState n A :=
  match st with
  | none => none
  | some f =>
      if S'.card ≤ cap then some (fun a => sieveStep k ((1 + γ) ^ a.val) (f a) S') else none

/-- Lookup a set by stream index inside a Sieve-Streaming bucket `kept`. -/
noncomputable def lookupSieveSet {n : ℕ} (kept : Finset (ℕ × Finset (Fin n))) (i : ℕ) :
    Finset (Fin n) :=
  if h : ∃ p ∈ kept, p.1 = i then (Classical.choose h).2 else ∅

/-- Given `A + 1` Sieve-Streaming buckets, pick the best `≤ k`-index subset for `Max Unique
Coverage` across all buckets. -/
noncomputable def bestSieveUCIdx {n A : ℕ} (k : ℕ) (f : Fin (A + 1) → SieveBucketState n) :
    Finset ℕ :=
  let cand (a : Fin (A + 1)) : Finset ℕ :=
    let F := ((f a).2.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k
    have hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
    Classical.choose
      (exists_mem_eq_sup F hne fun I => (indexedUniquelyCovered (lookupSieveSet (f a).2) I).card)
  let astar : Fin (A + 1) :=
    Classical.choose (exists_max_image (Finset.univ : Finset (Fin (A + 1)))
      (fun a => (indexedUniquelyCovered (lookupSieveSet (f a).2) (cand a)).card)
      ⟨⟨0, Nat.succ_pos A⟩, mem_univ _⟩)
  cand astar

/-- Deterministic one-pass algorithm for Section 4.3 (`thm:alg4`) at hash seed `θ`. -/
noncomputable def sieveSubsamplingDet {n : ℕ} (P : MultiGuessParams n) (k A : ℕ) (γ : ℝ)
    (θ : Fin (2 * P.ell) → ZMod P.q) :
    Algorithm (Fin (P.levels + 1) → SieveGuessState n A) (Finset (Fin n)) (Finset ℕ) where
  init := fun _ => some (fun _ => (0, ∅))
  update st S := fun j =>
    have : NeZero P.q := ⟨P.hq_prime.ne_zero⟩
    sieveGuessUpdate k P.cap γ (st j) (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ)
  output st :=
    if h : ∃ j : Fin (P.levels + 1), (st j).isSome then
      let jmin := Finset.min' (Finset.univ.filter fun j => (st j).isSome)
        (let ⟨j, hj⟩ := h; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
      match st jmin with
      | some f => bestSieveUCIdx k f
      | none => ∅
    else ∅

private theorem state_sieveSubsamplingDet {n : ℕ} (P : MultiGuessParams n)
    (k A : ℕ) (γ : ℝ) (θ : Fin (2 * P.ell) → ZMod P.q) (s : List (Finset (Fin n)))
    (j : Fin (P.levels + 1)) :
    (sieveSubsamplingDet P k A γ θ).state s j =
      if ∀ S ∈ s, (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap then
        some (fun a => sieveMaintain k ((1 + γ) ^ a.val)
          (s.map fun S => S ∩ subsampledUniverse P.hash (P.acceptSet j) θ))
      else none := by
  induction s using List.reverseRecOn with
  | nil => simp [Algorithm.state, Algorithm.stateFrom, sieveSubsamplingDet, sieveMaintain]
  | append_singleton xs S ih =>
    rw [Algorithm.state_append]
    simp only [Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
    change sieveGuessUpdate k P.cap γ ((sieveSubsamplingDet P k A γ θ).state xs j)
      (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ) = _
    rw [ih]
    by_cases hall : ∀ T ∈ xs, (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap
    · rw [ite_eq_left hall]
      simp only [sieveGuessUpdate]
      by_cases hS : (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap
      · have hall' : ∀ T ∈ xs ++ [S],
            (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap := by
          intro T hT
          rcases List.mem_append.mp hT with h1 | h2
          · exact hall T h1
          · rw [List.mem_singleton.mp h2]; exact hS
        rw [ite_eq_left hS, ite_eq_left hall']
        congr 1; funext a
        simp [sieveMaintain, List.map_append, List.foldl_append]
      · have hall' : ¬∀ T ∈ xs ++ [S],
            (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap :=
          fun h => hS (h S (List.mem_append_right xs (List.mem_singleton_self S)))
        rw [ite_eq_right hS, ite_eq_right hall']
    · have hall' : ¬∀ T ∈ xs ++ [S],
          (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap :=
        fun h => hall fun T hT => h T (List.mem_append_left [S] hT)
      rw [ite_eq_right hall, ite_eq_right hall', sieveGuessUpdate]

private theorem spaceLE_sieveSubsamplingDet {n : ℕ} (P : MultiGuessParams n)
    (k A : ℕ) (γ : ℝ) (hγ : 0 < γ) (θ : Fin (2 * P.ell) → ZMod P.q) {m b : ℕ}
    (hb : (1 + ((m + 1) * (m * (n + 1) ^ P.cap + 1) ^ k) ^ (A + 1)) ^ (P.levels + 1) ≤ 2 ^ b) :
    (sieveSubsamplingDet P k A γ θ).SpaceLE m b := by
  classical
  let small : Finset (Finset (Fin n)) := Finset.univ.filter fun E => E.card ≤ P.cap
  have hsmall : small.card ≤ (n + 1) ^ P.cap := by
    rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin]
    exact Cslib.sum_range_choose_le_add_one_pow n P.cap
  let pairPool : Finset (ℕ × Finset (Fin n)) := range m ×ˢ small
  have hpool : pairPool.card ≤ m * (n + 1) ^ P.cap := by
    rw [card_product, card_range]; exact Nat.mul_le_mul_left m hsmall
  let validKept : Finset (Finset (ℕ × Finset (Fin n))) :=
    pairPool.powerset.filter fun K => K.card ≤ k
  have hkept : validKept.card ≤ (m * (n + 1) ^ P.cap + 1) ^ k := by
    calc validKept.card = ∑ j ∈ range (k + 1), pairPool.card.choose j :=
          card_filter_powerset_card_le_eq_sum_choose pairPool k
      _ ≤ (pairPool.card + 1) ^ k := Cslib.sum_range_choose_le_add_one_pow pairPool.card k
      _ ≤ (m * (n + 1) ^ P.cap + 1) ^ k := Nat.pow_le_pow_left (Nat.add_le_add_right hpool 1) k
  let oneBucket : Finset (SieveBucketState n) := range (m + 1) ×ˢ validKept
  let allBuckets : Finset (Fin (A + 1) → SieveBucketState n) :=
    Fintype.piFinset fun _ : Fin (A + 1) => oneBucket
  let oneGuess : Finset (SieveGuessState n A) := insert none (allBuckets.image some)
  let T : Finset (Fin (P.levels + 1) → SieveGuessState n A) :=
    Fintype.piFinset fun _ : Fin (P.levels + 1) => oneGuess
  refine Algorithm.spaceLE_of_subset_finset (T := T) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine Fintype.mem_piFinset.mpr fun j => ?_
    rw [state_sieveSubsamplingDet]
    split_ifs with hall
    · refine mem_insert_of_mem (mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr fun a => ?_, rfl⟩)
      set s' := s.map fun S => S ∩ subsampledUniverse P.hash (P.acceptSet j) θ
      have hτ : 0 < (1 + γ) ^ a.val := by positivity
      have hspec := sieveMaintain_spec k hτ s'
      refine mem_product.mpr ⟨mem_range.mpr (by rw [hspec.1]; simp [s']; omega), ?_⟩
      refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_, hspec.2.2.2.1⟩
      obtain ⟨hlt, heq⟩ := hspec.2.1 p hp
      have hlt_s : p.1 < s.length := by simpa [s'] using hlt
      simp only [s', List.getElem_map] at heq
      refine mem_product.mpr ⟨mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [heq]; exact hall _ (List.getElem_mem hlt_s)
    · exact mem_insert_self _ _
  · have honeB : oneBucket.card ≤ (m + 1) * (m * (n + 1) ^ P.cap + 1) ^ k := by
      rw [card_product, card_range]; exact Nat.mul_le_mul_left _ hkept
    have hallB : allBuckets.card ≤ ((m + 1) * (m * (n + 1) ^ P.cap + 1) ^ k) ^ (A + 1) := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left honeB _
    have honeG : oneGuess.card ≤ 1 + ((m + 1) * (m * (n + 1) ^ P.cap + 1) ^ k) ^ (A + 1) := by
      calc oneGuess.card ≤ (allBuckets.image some).card + 1 := card_insert_le _ _
        _ ≤ allBuckets.card + 1 := Nat.add_le_add_right card_image_le 1
        _ ≤ 1 + ((m + 1) * (m * (n + 1) ^ P.cap + 1) ^ k) ^ (A + 1) := by omega
    calc T.card = oneGuess.card ^ (P.levels + 1) := by
          rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      _ ≤ (1 + ((m + 1) * (m * (n + 1) ^ P.cap + 1) ^ k) ^ (A + 1)) ^ (P.levels + 1) :=
          Nat.pow_le_pow_left honeG _
      _ ≤ 2 ^ b := hb

private theorem indexedMultiplicity_mono_sub {β α : Type*} [DecidableEq α] {S : β → Finset α}
    {K Ω : Finset β} (hsub : K ⊆ Ω) (x : α) :
    indexedMultiplicity S K x ≤ indexedMultiplicity S Ω x := by
  rw [indexedMultiplicity_eq_card_filter, indexedMultiplicity_eq_card_filter]
  exact card_le_card (filter_subset_filter _ hsub)

/-- **Theorem (`thm:alg4`, `main.tex:473-475`)**: One-pass randomized `Õ(k²)`-space algorithm
achieving an `O(log min(k, r))` (explicitly `34 * (Nat.log 2 (min k r) + 1)`) approximation to
`Max Unique Coverage` on `StreamMultLE r` streams, with space independent of `r`. -/
theorem theorem_alg4_uc (n m k r : ℕ) {δ : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hδ : ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) ≤ δ)
    {b : ℕ}
    (hb :
      let B : ℕ := Nat.log 2 (min k r) + 1
      let ε' : ℝ := 1 / (68 * (B : ℝ))
      let A : ℕ := 200 * Nat.clog 2 n
      (1 + ((m + 1) * (m * (n + 1) ^ ⌈8 * (6 * (ℓ : ℝ) / ε' ^ 2)⌉₊ + 1) ^ k) ^ (A + 1)) ^
        (Nat.clog 2 n + 1) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (Finset (Fin n)) (Finset ℕ)),
      μ.SpaceLE m b ∧
      μ.Solves δ
        (MaxUniqueCoverageIdxApproxRel k (34 * ((Nat.log 2 (min k r) : ℝ) + 1))
          (StreamMultLE r)) m := by
  classical
  set B : ℕ := Nat.log 2 (min k r) + 1
  have hB1 : 1 ≤ B := Nat.succ_pos _
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
  set ε' : ℝ := 1 / (68 * (B : ℝ))
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le1 : ε' ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.one_le_cast (α := ℝ).mpr hB1]
  set γ : ℝ := 1 / 200
  have hγ : 0 < γ := by norm_num
  set A : ℕ := 200 * Nat.clog 2 n
  have hA : (n : ℝ) ≤ (1 + γ) ^ A := by
    have hbern : (2 : ℝ) ≤ (1 + γ) ^ 200 := by
      have h := one_add_mul_le_pow (by norm_num [γ] : (-2 : ℝ) ≤ γ) 200
      norm_num [γ] at h ⊢
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide) n
    calc (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := hn2
      _ ≤ ((1 + γ) ^ 200) ^ Nat.clog 2 n := pow_le_pow_left₀ (by norm_num) hbern _
      _ = (1 + γ) ^ A := by rw [← pow_mul]
  obtain ⟨q, hq_prime, hq_gt, _⟩ := exists_prime_gt_max n (2 ^ Nat.clog 2 n)
  let P : MultiGuessParams n :=
    { ell := ℓ, hell := hℓ, eps := ε', heps := hε'_pos, heps1 := hε'_le1,
      q := q, hq_prime := hq_prime, hq_gt := hq_gt }
  have : NeZero P.q := ⟨hq_prime.ne_zero⟩
  let μ : Randomized (Fin (P.levels + 1) → SieveGuessState n A) (Finset (Fin n)) (Finset ℕ) :=
    (PMF.uniformOfFintype (Fin (2 * P.ell) → ZMod P.q)).map (sieveSubsamplingDet P k A γ)
  refine ⟨_, μ, ?_, ?_⟩
  · intro Alg hAlg
    rw [PMF.support_map] at hAlg
    obtain ⟨θ, -, rfl⟩ := hAlg
    refine spaceLE_sieveSubsamplingDet P k A γ hγ θ ?_
    rw [P.cap_eq]
    exact hb
  · intro s hs
    rw [Randomized.errorProb_map_uniformOfFintype]
    have hmono : ((P.levels : ℝ) + 1) * ((s.length + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ P.ell)) ≤
        δ := by
      have hsl : (s.length + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hs 1
      have hlev : P.levels = Nat.clog 2 n := rfl
      rw [hlev]
      calc ((Nat.clog 2 n : ℝ) + 1) * ((s.length + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ))
          ≤ ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) := by gcongr
        _ ≤ δ := hδ
    refine (NNRat.cast_le.mpr (dens_le_dens ?_)).trans
      ((P.multiGuess_uniform_score indexedUniquelyCovered indexedUniquelyCovered_inter s k).trans
        hmono)
    intro θ hθ
    simp only [mem_filter, mem_univ, true_and] at hθ ⊢
    by_contra hgood
    push Not at hgood
    apply hθ
    intro hmult_s
    set S : ℕ → Finset (Fin n) := fun i => s.getD i ∅
    set Ω : Finset ℕ := range s.length
    let F : Finset (Finset ℕ) := Ω.powerset.filter fun J => J.card ≤ k
    set opt := F.sup fun I => (indexedUniquelyCovered S I).card
    have hopt_eq : maxUniqueCoverage k s.toFinset = opt := by
      rw [← image_range_getD_eq_toFinset s, ← indexedMaxUniqueCoverage_eq_maxUniqueCoverage_image,
        indexedMaxUniqueCoverage_eq_sup]
    have hvalid_out : ∀ st_f : Fin (A + 1) → SieveBucketState n,
        (∀ a : Fin (A + 1), ∀ p ∈ (st_f a).2, p.1 < s.length) →
        (∀ i ∈ bestSieveUCIdx k st_f, i < s.length) ∧ (bestSieveUCIdx k st_f).card ≤ k := by
      intro st_f hlt_f
      unfold bestSieveUCIdx
      dsimp only
      let cand (a : Fin (A + 1)) : Finset ℕ :=
        let Fa := ((st_f a).2.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k
        have hne : Fa.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
        Classical.choose (exists_mem_eq_sup Fa hne fun I =>
          (indexedUniquelyCovered (lookupSieveSet (st_f a).2) I).card)
      set astar := Classical.choose (exists_max_image (Finset.univ : Finset (Fin (A + 1)))
        (fun a => (indexedUniquelyCovered (lookupSieveSet (st_f a).2) (cand a)).card)
        ⟨⟨0, Nat.succ_pos A⟩, mem_univ _⟩)
      have hch := Classical.choose_spec (exists_mem_eq_sup
        (((st_f astar).2.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k)
        ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
        fun I => (indexedUniquelyCovered (lookupSieveSet (st_f astar).2) I).card)
      refine ⟨fun i hi => ?_, (mem_filter.mp hch.1).2⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_powerset.mp (mem_filter.mp hch.1).1 hi)
      exact hlt_f astar p hp
    by_cases hopt0 : opt = 0
    · set st := (sieveSubsamplingDet P k A γ θ).state s with hst_def
      have hrun_valid : (∀ i ∈ (sieveSubsamplingDet P k A γ θ).run s, i < s.length) ∧
          ((sieveSubsamplingDet P k A γ θ).run s).card ≤ k := by
        change (∀ i ∈ (sieveSubsamplingDet P k A γ θ).output st, i < s.length) ∧
          ((sieveSubsamplingDet P k A γ θ).output st).card ≤ k
        unfold sieveSubsamplingDet; dsimp only
        split_ifs with hex
        · set jmin := Finset.min' (Finset.univ.filter fun j => (st j).isSome) _
          cases hstj : st jmin with
          | none => simp
          | some f =>
            refine hvalid_out f fun a p hp => ?_
            rw [hst_def, state_sieveSubsamplingDet] at hstj
            split_ifs at hstj with hall
            · injection hstj with hf
              have hspec := sieveMaintain_spec k (by positivity : 0 < (1 + γ) ^ a.val)
                (s.map fun T => T ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ)
              have hp' : p ∈ (sieveMaintain k ((1 + γ) ^ a.val)
                  (s.map fun T => T ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ)).2 := by
                have hfa := congrFun hf a
                rw [hfa]; exact hp
              obtain ⟨hlt, _⟩ := hspec.2.1 p hp'
              simpa using hlt
        · simp
      refine ⟨hrun_valid.1, hrun_valid.2, ?_⟩
      rw [hopt_eq, hopt0, Nat.cast_zero]; positivity
    · have hopt_pos : 0 < opt := Nat.pos_of_ne_zero hopt0
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        have hzero : opt = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun I hI => by
          have hIe : I = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk' ▸ (mem_filter.mp hI).2))
          simp [hIe, indexedUniquelyCovered_empty])
        exact hopt0 hzero
      have hopt_le_n : opt ≤ n := Finset.sup_le fun I _ => (card_le_univ _).trans (by simp)
      obtain ⟨jstar, hjstar_le, _, hjstar_rate⟩ := P.exists_good_guess hopt_pos hopt_le_n
      have hcons_jstar := subsampling_consequences_of_uniform
        (fun I => (indexedUniquelyCovered S I).card)
        (fun I => (indexedUniquelyCovered
          (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) I).card)
        Ω k (P.rate_pos jstar) P.heps.le
        (fun I hI => (hgood jstar hjstar_le I (mem_filter.mp hI)).le)
      have hopt'_cap :
          (F.sup fun I => (indexedUniquelyCovered
            (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) I).card) ≤ P.cap :=
        P.opt'_le_cap_of_good_guess hjstar_rate hcons_jstar.2.1
      have hjstar_ok : ∀ T ∈ s,
          (T ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ).card ≤ P.cap := by
        intro T hTs
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hTs
        have hTi : S i = s[i] := getD_eq_getElem_of_lt _ _ hi
        have h1 : (s[i] ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ).card =
            (indexedUniquelyCovered
              (fun l => S l ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) {i}).card := by
          rw [indexedUniquelyCovered_singleton, hTi]
        rw [h1]
        have hsingF : ({i} : Finset ℕ) ∈ F :=
          mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_range.mpr hi)),
            by simpa using Nat.succ_le_of_lt hk_pos⟩
        exact (le_sup (f := fun J => (indexedUniquelyCovered
          (fun l => S l ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) J).card)
          hsingF).trans hopt'_cap
      have hjstar_some : ((sieveSubsamplingDet P k A γ θ).state s jstar).isSome = true := by
        rw [state_sieveSubsamplingDet, ite_eq_left hjstar_ok]; rfl
      have hex : ∃ j : Fin (P.levels + 1),
          ((sieveSubsamplingDet P k A γ θ).state s j).isSome = true := ⟨jstar, hjstar_some⟩
      let Sgood : Finset (Fin (P.levels + 1)) :=
        Finset.univ.filter fun j => ((sieveSubsamplingDet P k A γ θ).state s j).isSome = true
      have hSgood_ne : Sgood.Nonempty := ⟨jstar, mem_filter.mpr ⟨mem_univ jstar, hjstar_some⟩⟩
      let jmin : Fin (P.levels + 1) := Finset.min' Sgood hSgood_ne
      have hjmin_le_jstar : jmin ≤ jstar :=
        Finset.min'_le Sgood jstar (mem_filter.mpr ⟨mem_univ jstar, hjstar_some⟩)
      have hjmin_some : ((sieveSubsamplingDet P k A γ θ).state s jmin).isSome = true :=
        (mem_filter.mp (Finset.min'_mem Sgood hSgood_ne)).2
      have hjmin_ok : ∀ T ∈ s,
          (T ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ).card ≤ P.cap := by
        rw [state_sieveSubsamplingDet] at hjmin_some
        by_contra hnot; simp [hnot] at hjmin_some
      have hjmin_le_opt : 2 ^ jmin.val ≤ opt :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hjmin_le_jstar).trans hjstar_le
      set U' := subsampledUniverse P.hash (P.acceptSet jmin) θ
      set s' := s.map fun T => T ∩ U'
      set S' : ℕ → Finset (Fin n) := fun i => S i ∩ U'
      have hs'_getD (i : ℕ) : s'.getD i ∅ = S' i := by
        by_cases hi : i < s.length
        · have hi' : i < s'.length := by simpa [s'] using hi
          simp only [S', S]
          rw [getD_eq_getElem_of_lt _ _ hi', getD_eq_getElem_of_lt _ _ hi]
          simp [s']
        · have hi' : s'.length ≤ i := by simp [s']; omega
          simp only [S', S]
          rw [getD_eq_default_of_le _ _ hi', getD_eq_default_of_le _ _ (not_lt.mp hi)]
          simp
      let fmin : Fin (A + 1) → SieveBucketState n :=
        fun a => sieveMaintain k ((1 + γ) ^ a.val) s'
      have hrun : (sieveSubsamplingDet P k A γ θ).run s = bestSieveUCIdx k fmin := by
        set st := (sieveSubsamplingDet P k A γ θ).state s with hst_def
        change (sieveSubsamplingDet P k A γ θ).output st = _
        unfold sieveSubsamplingDet; dsimp only
        rw [dite_eq_left hex]
        have hst : st jmin = some fmin := by
          rw [hst_def, state_sieveSubsamplingDet, ite_eq_left hjmin_ok]
        change (match st jmin with | some f => bestSieveUCIdx k f | none => ∅) = _
        rw [hst]
      have hlookup_f (a : Fin (A + 1)) (i : ℕ) (hi : i ∈ (fmin a).2.image Prod.fst) :
          lookupSieveSet (fmin a).2 i = S' i := by
        have hspec := sieveMaintain_spec k (by positivity : 0 < (1 + γ) ^ a.val) s'
        obtain ⟨p₀, hp₀, hp₀1⟩ := mem_image.mp hi
        have hexp : ∃ p ∈ (fmin a).2, p.1 = i := ⟨p₀, hp₀, hp₀1⟩
        unfold lookupSieveSet
        rw [dite_eq_left hexp]
        have hch := Classical.choose_spec hexp
        obtain ⟨hlt, heq⟩ := hspec.2.1 (Classical.choose hexp) hch.1
        rw [heq, ← getD_eq_getElem_of_lt s' ∅ hlt, hs'_getD, hch.2]
      have hcongr_uc : ∀ {T₁ T₂ : ℕ → Finset (Fin n)} {I : Finset ℕ},
          (∀ i ∈ I, T₁ i = T₂ i) → indexedUniquelyCovered T₁ I = indexedUniquelyCovered T₂ I := by
        intro T₁ T₂ I hEq
        ext x
        simp only [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter]
        have hfil : (I.filter fun i => x ∈ T₁ i) = I.filter fun i => x ∈ T₂ i :=
          filter_congr fun i hi => by rw [hEq i hi]
        rw [hfil]
      obtain ⟨a0, ha0⟩ := sieveStreaming_approx k A hγ hA s'
      set C0 : Finset ℕ := (fmin a0).2.image Prod.fst
      have hspec0 := sieveMaintain_spec k (by positivity : 0 < (1 + γ) ^ a0.val) s'
      have hC0_sub : C0 ⊆ Ω := fun i hi => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        obtain ⟨hlt, _⟩ := hspec0.2.1 p hp
        exact mem_range.mpr (by simpa [s'] using hlt)
      have hC0_card : C0.card ≤ k := by rw [hspec0.2.2.1]; exact hspec0.2.2.2.1
      have hmult_C0 : ∀ x, indexedMultiplicity S' C0 x ≤ r := fun x =>
        (indexedMultiplicity_mono_sub hC0_sub x).trans
          ((indexedMultiplicity_inter_le S Ω U' x).trans (indexedMultiplicity_stream_le hmult_s x))
      obtain ⟨Q0, hQ0_sub, hQ0_ge⟩ := demaine_uc_of_mc S' C0 hmult_C0
      have hQ0_card : Q0.card ≤ k := (card_le_card hQ0_sub).trans hC0_card
      have hlog_le : Nat.log 2 (min C0.card r) ≤ Nat.log 2 (min k r) :=
        Nat.log_mono_right (min_le_min_right r hC0_card)
      have hopt'_uc_le_mc :
          (F.sup fun I => (indexedUniquelyCovered S' I).card) ≤ maxCoverage k s'.toFinset := by
        rw [← image_range_getD_eq_toFinset s', ← indexedMaxCoverage_eq_maxCoverage_image,
          indexedMaxCoverage_eq_sup]
        have hs'len : s'.length = s.length := List.length_map _
        rw [hs'len]
        refine Finset.sup_le fun I hI => ?_
        have h1 : (indexedUniquelyCovered S' I).card ≤ (indexedCovered S' I).card :=
          card_le_card (indexedUniquelyCovered_subset_indexedCovered S' I)
        have h2 : indexedCovered S' I = indexedCovered (fun i => s'.getD i ∅) I := by
          ext x; simp only [mem_indexedCovered]
          exact exists_congr fun i => and_congr_right fun _ => by rw [hs'_getD]
        rw [h2] at h1
        exact h1.trans (le_sup (f := fun J => (indexedCovered (fun i => s'.getD i ∅) J).card) hI)
      have hcov_C0_eq : indexedCovered (fun i => s'.getD i ∅) C0 = indexedCovered S' C0 := by
        ext x; simp only [mem_indexedCovered]
        exact exists_congr fun i => and_congr_right fun _ => by rw [hs'_getD]
      dsimp only at ha0
      rw [show (sieveMaintain k ((1 + γ) ^ a0.val) s').2.image Prod.fst = C0 from rfl,
        hcov_C0_eq] at ha0
      set Iout := bestSieveUCIdx k fmin
      have hIout_valid : (∀ i ∈ Iout, i < s.length) ∧ Iout.card ≤ k :=
        hvalid_out fmin fun a p hp => by
          have hspec := sieveMaintain_spec k (by positivity : 0 < (1 + γ) ^ a.val) s'
          obtain ⟨hlt, _⟩ := hspec.2.1 p hp
          simpa [s'] using hlt
      have hIout_ge_Q0 : (indexedUniquelyCovered S' Q0).card ≤
          (indexedUniquelyCovered S' Iout).card := by
        unfold Iout bestSieveUCIdx; dsimp only
        let cand (a : Fin (A + 1)) : Finset ℕ :=
          let Fa := ((fmin a).2.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k
          have hne : Fa.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
          Classical.choose (exists_mem_eq_sup Fa hne fun I =>
            (indexedUniquelyCovered (lookupSieveSet (fmin a).2) I).card)
        set astar := Classical.choose (exists_max_image (Finset.univ : Finset (Fin (A + 1)))
          (fun a => (indexedUniquelyCovered (lookupSieveSet (fmin a).2) (cand a)).card)
          ⟨⟨0, Nat.succ_pos A⟩, mem_univ _⟩)
        have hastar_spec := Classical.choose_spec
          (exists_max_image (Finset.univ : Finset (Fin (A + 1)))
            (fun a => (indexedUniquelyCovered (lookupSieveSet (fmin a).2) (cand a)).card)
            ⟨⟨0, Nat.succ_pos A⟩, mem_univ _⟩)
        have hcand_spec (a : Fin (A + 1)) := Classical.choose_spec (exists_mem_eq_sup
          (((fmin a).2.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k)
          ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
          fun I => (indexedUniquelyCovered (lookupSieveSet (fmin a).2) I).card)
        have hQ0_in : Q0 ∈ ((fmin a0).2.image Prod.fst).powerset.filter
            fun (J : Finset ℕ) => J.card ≤ k :=
          mem_filter.mpr ⟨mem_powerset.mpr hQ0_sub, hQ0_card⟩
        have h1 : (indexedUniquelyCovered S' Q0).card =
            (indexedUniquelyCovered (lookupSieveSet (fmin a0).2) Q0).card := by
          congr 1; exact hcongr_uc fun i hi => (hlookup_f a0 i (hQ0_sub hi)).symm
        have h2 : (indexedUniquelyCovered (lookupSieveSet (fmin a0).2) Q0).card ≤
            (indexedUniquelyCovered (lookupSieveSet (fmin a0).2) (cand a0)).card := by
          rw [← (hcand_spec a0).2]
          exact le_sup (f := fun I => (indexedUniquelyCovered (lookupSieveSet (fmin a0).2) I).card)
            hQ0_in
        have h3 := hastar_spec.2 a0 (mem_univ a0)
        have h4 : (indexedUniquelyCovered (lookupSieveSet (fmin astar).2) (cand astar)).card =
            (indexedUniquelyCovered S' (cand astar)).card := by
          congr 1
          exact hcongr_uc fun i hi =>
            hlookup_f astar i (mem_powerset.mp (mem_filter.mp (hcand_spec astar).1).1 hi)
        exact (h1.trans_le (h2.trans h3)).trans_eq h4
      have hcons_jmin := subsampling_consequences_of_uniform
        (fun I => (indexedUniquelyCovered S I).card)
        (fun I => (indexedUniquelyCovered S' I).card)
        Ω k (P.rate_pos jmin) P.heps.le
        (fun I hI => (hgood jmin hjmin_le_opt I (mem_filter.mp hI)).le)
      have ht_ge1 : (1 : ℝ) ≤ 17 * (B : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hB1]
      have hIout_val : P.rate jmin * opt * (1 - P.eps) / (17 * (B : ℝ)) ≤
          ((indexedUniquelyCovered S' Iout).card : ℝ) := by
        have hB_eq : (B : ℝ) = (Nat.log 2 (min k r) : ℝ) + 1 := by simp [B]
        have hlogR : (Nat.log 2 (min C0.card r) : ℝ) + 1 ≤ (B : ℝ) := by
          rw [hB_eq]; linarith [Nat.cast_le (α := ℝ).mpr hlog_le]
        have hchain : ((F.sup fun I => (indexedUniquelyCovered S' I).card : ℕ) : ℝ) ≤
            17 * (B : ℝ) * ((indexedUniquelyCovered S' Iout).card : ℝ) := by
          have h1 : ((F.sup fun I => (indexedUniquelyCovered S' I).card : ℕ) : ℝ) ≤
              (maxCoverage k s'.toFinset : ℝ) := by exact_mod_cast hopt'_uc_le_mc
          have h2 : ((indexedUniquelyCovered S' Q0).card : ℝ) ≤
              ((indexedUniquelyCovered S' Iout).card : ℝ) := by exact_mod_cast hIout_ge_Q0
          have h3 : 2 * (1 + γ) * (8 * ((Nat.log 2 (min C0.card r) : ℝ) + 1)) ≤ 17 * (B : ℝ) := by
            norm_num [γ]; linarith
          have h4 : (maxCoverage k s'.toFinset : ℝ) ≤
              2 * (1 + γ) * (8 * ((Nat.log 2 (min C0.card r) : ℝ) + 1) *
                ((indexedUniquelyCovered S' Q0).card : ℝ)) :=
            ha0.trans (mul_le_mul_of_nonneg_left hQ0_ge (by positivity))
          have hQ0nn : 0 ≤ ((indexedUniquelyCovered S' Q0).card : ℝ) := Nat.cast_nonneg _
          have hIout_nn : 0 ≤ ((indexedUniquelyCovered S' Iout).card : ℝ) := Nat.cast_nonneg _
          nlinarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 17 * (B : ℝ))]
        linarith [hcons_jmin.1]
      have hIout_inF : Iout ∈ F :=
        mem_filter.mpr ⟨mem_powerset.mpr fun i hi => mem_range.mpr (hIout_valid.1 i hi),
          hIout_valid.2⟩
      have horig := hcons_jmin.2.2 ht_ge1 Iout hIout_inF hIout_val
      have hfactor : 1 / (34 * (B : ℝ)) ≤ 1 / (17 * (B : ℝ)) - 2 * P.eps := by
        change 1 / (34 * (B : ℝ)) ≤ 1 / (17 * (B : ℝ)) - 2 * (1 / (68 * (B : ℝ)))
        field_simp [hB_pos.ne']; linarith
      have hdedup : ((indexedUniquelyCovered S Iout).card : ℝ) ≤
          ((uniquelyCovered (streamSubcollection s Iout)).card : ℝ) := by
        exact_mod_cast
          card_le_card (indexedUniquelyCovered_subset_uniquelyCovered_streamSubcollection s Iout)
      rw [hrun]
      refine ⟨hIout_valid.1, hIout_valid.2, ?_⟩
      rw [hopt_eq]
      have hB_eq : (B : ℝ) = (Nat.log 2 (min k r) : ℝ) + 1 := by simp [B]
      rw [← hB_eq]
      have hstep : (opt : ℝ) * (1 / (34 * (B : ℝ))) ≤ ((indexedUniquelyCovered S Iout).card : ℝ) :=
        (mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)).trans horig
      have hmul := mul_le_mul_of_nonneg_left (hstep.trans hdedup)
        (by positivity : 0 ≤ 34 * (B : ℝ))
      have hcancel : 34 * (B : ℝ) * ((opt : ℝ) * (1 / (34 * (B : ℝ)))) = (opt : ℝ) := by
        field_simp [hB_pos.ne']
      linarith

end Alg4UC

end

end Papers.arxiv_2102_08476
