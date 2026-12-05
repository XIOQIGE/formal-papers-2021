module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, Greg Markowsky, "Binary
   sequences with a Ces\`aro limit", arXiv:2107.01020, https://arxiv.org/abs/2107.01020.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01020.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Null Modification, Chain Continuity, and Countable Order-Dense Subsets

This module formalizes the null-modification construction, chain continuity criteria, and
countable order-approximation lemmas from `arXiv:2107.01020`:

- Inductive construction `nullModPrefix`, modified set `nullMod`, and removed set
  `nullModRemoved` (`algo:nullmod`), together with Lemma `nullmodification` and the odd-integer
  example.
- Lemma `sup_and_inf` (`sup_and_inf_one`, `sup_and_inf_two`, `sup_and_inf_one_iff`,
  `sup_and_inf_two_iff`) for nonempty chains, plus `sup_and_inf_empty_counterexample` documenting
  the empty-chain failure mode.
- Lemma `countable_subset` (`countable_subset_real`, `countable_subset_linearOrder`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_01020

open Filter Set
open scoped Topology symmDiff

/-! ### Null modification algorithm and `nullmodification` -/

/-- Recursive prefix construction for the null modification algorithm: at step `N + 1`, include
`N + 1` whenever `N + 1 ∈ A` and adding it keeps the partial average at `N + 1` at most
`upperCesaro A`. -/
@[expose] noncomputable def nullModPrefix (A : Set ℕ) : ℕ → Set ℕ
  | 0 => ∅
  | N + 1 => by
      classical
      exact if N + 1 ∈ A ∧
          partialAvg (insert (N + 1) (nullModPrefix A N)) (N + 1) ≤ upperCesaro A
        then insert (N + 1) (nullModPrefix A N)
        else nullModPrefix A N

/-- Value of `nullModPrefix A` at `0`. -/
@[simp] lemma nullModPrefix_zero (A : Set ℕ) : nullModPrefix A 0 = ∅ := rfl

/-- Recursive unfolding step for `nullModPrefix A (N + 1)`. -/
lemma nullModPrefix_succ (A : Set ℕ) (N : ℕ) :
    nullModPrefix A (N + 1) = by
      classical
      exact if N + 1 ∈ A ∧
          partialAvg (insert (N + 1) (nullModPrefix A N)) (N + 1) ≤ upperCesaro A
        then insert (N + 1) (nullModPrefix A N)
        else nullModPrefix A N := rfl

/-- Null-modified subset constructed from `A` by retaining those positive integers `n` accepted
at step `n` of `nullModPrefix`. -/
@[expose] noncomputable def nullMod (A : Set ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ∈ nullModPrefix A n}

/-- Elements of `A` removed by the null-modification construction. -/
@[expose] noncomputable def nullModRemoved (A : Set ℕ) : Set ℕ :=
  A \ nullMod A

/-- Unfolding formula for `nullMod`. -/
lemma nullMod_def (A : Set ℕ) :
    nullMod A = {n : ℕ | 1 ≤ n ∧ n ∈ nullModPrefix A n} := rfl

/-- Unfolding formula for `nullModRemoved`. -/
lemma nullModRemoved_def (A : Set ℕ) : nullModRemoved A = A \ nullMod A := rfl

/-- Membership characterization for `nullMod A`. -/
@[simp] lemma mem_nullMod_iff {A : Set ℕ} {n : ℕ} :
    n ∈ nullMod A ↔ 1 ≤ n ∧ n ∈ nullModPrefix A n := Iff.rfl

/-- Membership characterization for `nullModRemoved A`. -/
@[simp] lemma mem_nullModRemoved_iff {A : Set ℕ} {n : ℕ} :
    n ∈ nullModRemoved A ↔ n ∈ A ∧ n ∉ nullMod A := Iff.rfl

/-- Every prefix `nullModPrefix A N` is contained in `A ∩ Set.Icc 1 N`. -/
lemma nullModPrefix_subset (A : Set ℕ) (N : ℕ) :
    nullModPrefix A N ⊆ A ∩ Set.Icc 1 N := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
    rw [nullModPrefix_succ]
    split_ifs with h
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxN
      · exact ⟨h.1, Nat.succ_pos N, le_rfl⟩
      · obtain ⟨hxA, h1, hxle⟩ := ih hxN
        exact ⟨hxA, h1, hxle.trans (Nat.le_succ N)⟩
    · intro x hx
      obtain ⟨hxA, h1, hxle⟩ := ih hx
      exact ⟨hxA, h1, hxle.trans (Nat.le_succ N)⟩

/-- Membership of `n ≤ N` in `nullModPrefix A N` stabilizes from step `n` onward. -/
lemma mem_nullModPrefix_iff_le {A : Set ℕ} {n N : ℕ} (hnN : n ≤ N) :
    n ∈ nullModPrefix A N ↔ n ∈ nullModPrefix A n := by
  classical
  induction N with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp hnN
    rfl
  | succ N ih =>
    rcases eq_or_lt_of_le hnN with rfl | hlt
    · rfl
    · have hle : n ≤ N := Nat.lt_succ_iff.mp hlt
      have hne : n ≠ N + 1 := Nat.ne_of_lt hlt
      rw [nullModPrefix_succ]
      split_ifs
      · simp only [Set.mem_insert_iff, hne, false_or]
        exact ih hle
      · exact ih hle

/-- The intersection of `nullMod A` with `{1, ..., N}` equals `nullModPrefix A N`. -/
lemma nullMod_inter_Icc (A : Set ℕ) (N : ℕ) :
    nullMod A ∩ Set.Icc 1 N = nullModPrefix A N := by
  ext x
  simp only [Set.mem_inter_iff, mem_nullMod_iff, Set.mem_Icc]
  constructor
  · rintro ⟨⟨_, hx⟩, _, hxN⟩
    exact (mem_nullModPrefix_iff_le hxN).mpr hx
  · intro hx
    obtain ⟨_, hx1, hxN⟩ := nullModPrefix_subset A N hx
    exact ⟨⟨hx1, (mem_nullModPrefix_iff_le hxN).mp hx⟩, hx1, hxN⟩

/-- `nullMod A` is a subset of `A`. -/
lemma nullMod_subset (A : Set ℕ) : nullMod A ⊆ A := fun n hn ↦ by
  rw [mem_nullMod_iff] at hn
  exact (nullModPrefix_subset A n hn.2).1

/-- `nullModRemoved A` is a subset of `A`. -/
lemma nullModRemoved_subset (A : Set ℕ) : nullModRemoved A ⊆ A := by
  rw [nullModRemoved_def]
  exact Set.sdiff_subset

/-- `nullMod A` and `nullModRemoved A` are disjoint. -/
lemma disjoint_nullMod_nullModRemoved (A : Set ℕ) :
    Disjoint (nullMod A) (nullModRemoved A) := by
  rw [nullModRemoved_def]
  exact disjoint_sdiff_self_right

/-- `A` decomposes as `nullMod A ∪ nullModRemoved A`. -/
lemma nullMod_union_nullModRemoved (A : Set ℕ) :
    A = nullMod A ∪ nullModRemoved A := by
  rw [nullModRemoved_def]
  exact (Set.union_sdiff_cancel (nullMod_subset A)).symm

/-- Partial averages of `nullMod A` at `N` equal those of the `N`-th prefix `nullModPrefix A N`. -/
lemma partialAvg_nullMod_eq_prefix (A : Set ℕ) (N : ℕ) :
    partialAvg (nullMod A) N = partialAvg (nullModPrefix A N) N := by
  refine partialAvg_eq_of_inter_Icc_eq ?_
  rw [nullMod_inter_Icc, Set.inter_eq_left.mpr]
  exact (nullModPrefix_subset A N).trans Set.inter_subset_right

private lemma partialAvg_nullModPrefix_le (A : Set ℕ) (N : ℕ) :
    partialAvg (nullModPrefix A N) N ≤ upperCesaro A := by
  classical
  induction N with
  | zero =>
    rw [nullModPrefix_zero, partialAvg_empty]
    exact upperCesaro_nonneg A
  | succ N ih =>
    rw [nullModPrefix_succ]
    split_ifs with h
    · exact h.2
    · rcases eq_or_ne N 0 with rfl | hN
      · rw [nullModPrefix_zero, partialAvg_empty]
        exact upperCesaro_nonneg A
      · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hsub : nullModPrefix A N ⊆ Set.Icc 1 N :=
          (nullModPrefix_subset A N).trans Set.inter_subset_right
        have hcard : Dynamics.prefixCardIcc (nullModPrefix A N) (N + 1) =
            Dynamics.prefixCardIcc (nullModPrefix A N) N := by
          rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
          rw [Set.inter_eq_left.mpr (hsub.trans (Set.Icc_subset_Icc_right (Nat.le_succ N))),
            Set.inter_eq_left.mpr hsub]
        have hle : partialAvg (nullModPrefix A N) (N + 1) ≤
            partialAvg (nullModPrefix A N) N := by
          rw [partialAvg_def, partialAvg_def, hcard]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos
            (by exact_mod_cast Nat.le_succ N)
        exact hle.trans ih

/-- Every partial average of `nullMod A` is bounded above by `upperCesaro A`. -/
lemma partialAvg_nullMod_le_upperCesaro (A : Set ℕ) (N : ℕ) :
    partialAvg (nullMod A) N ≤ upperCesaro A := by
  rw [partialAvg_nullMod_eq_prefix]
  exact partialAvg_nullModPrefix_le A N

/-- Whenever a positive integer `N` is rejected from `A` into `nullModRemoved A`, the partial
average of `nullMod A` at `N` exceeds `upperCesaro A - 1 / N`. -/
lemma upperCesaro_sub_inv_lt_partialAvg_nullMod {A : Set ℕ} {N : ℕ} (hN : 1 ≤ N)
    (hmem : N ∈ nullModRemoved A) :
    upperCesaro A - 1 / (N : ℝ) < partialAvg (nullMod A) N := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  rw [mem_nullModRemoved_iff, mem_nullMod_iff] at hmem
  have hmA : m + 1 ∈ A := hmem.1
  have hmnot : m + 1 ∉ nullModPrefix A (m + 1) := fun h ↦ hmem.2 ⟨Nat.succ_pos m, h⟩
  have hlt : upperCesaro A < partialAvg (insert (m + 1) (nullModPrefix A m)) (m + 1) := by
    by_contra hle
    push Not at hle
    have hmem_succ : m + 1 ∈ nullModPrefix A (m + 1) := by
      rw [nullModPrefix_succ]
      split_ifs with h
      · exact Set.mem_insert _ _
      · exact (h ⟨hmA, hle⟩).elim
    exact hmnot hmem_succ
  have hpref : nullModPrefix A (m + 1) = nullModPrefix A m := by
    rw [nullModPrefix_succ]
    split_ifs with h
    · exact (hlt.not_ge h.2).elim
    · rfl
  have hsub : nullModPrefix A m ⊆ Set.Icc 1 m :=
    (nullModPrefix_subset A m).trans Set.inter_subset_right
  have hm_not_pref : m + 1 ∉ nullModPrefix A m := fun h ↦
    Nat.not_succ_le_self m (hsub h).2
  have hfin : (nullModPrefix A m).Finite := (Set.finite_Icc 1 m).subset hsub
  have hinter1 : insert (m + 1) (nullModPrefix A m) ∩ Set.Icc 1 (m + 1) =
      insert (m + 1) (nullModPrefix A m) := by
    refine Set.inter_eq_left.mpr (Set.insert_subset ⟨Nat.succ_pos m, le_rfl⟩ ?_)
    exact hsub.trans (Set.Icc_subset_Icc_right (Nat.le_succ m))
  have hinter2 : nullModPrefix A m ∩ Set.Icc 1 (m + 1) = nullModPrefix A m :=
    Set.inter_eq_left.mpr (hsub.trans (Set.Icc_subset_Icc_right (Nat.le_succ m)))
  have hcard : Dynamics.prefixCardIcc (insert (m + 1) (nullModPrefix A m)) (m + 1) =
      Dynamics.prefixCardIcc (nullModPrefix A (m + 1)) (m + 1) + 1 := by
    rw [hpref, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, hinter1, hinter2,
      Set.ncard_insert_of_notMem hm_not_pref hfin]
  have havg : partialAvg (insert (m + 1) (nullModPrefix A m)) (m + 1) =
      partialAvg (nullMod A) (m + 1) + 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [partialAvg_nullMod_eq_prefix, partialAvg_def, partialAvg_def, hcard, Nat.cast_add,
      Nat.cast_one, add_div]
  linarith

/-- The set `nullModRemoved A` of removed elements is a null set in `nullSets`. -/
lemma nullModRemoved_mem_nullSets (A : Set ℕ) : nullModRemoved A ∈ nullSets := by
  classical
  by_cases hfin : (nullModRemoved A).Finite
  · exact finite_mem_nullSets hfin
  · have hinf : (nullModRemoved A).Infinite := hfin
    have htend : Tendsto (partialAvg (nullModRemoved A)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlt_lim : Filter.limsup (partialAvg A) atTop < upperCesaro A + ε / 2 := by
        rw [← upperCesaro_eq_limsup_partialAvg]
        linarith
      have hev : ∀ᶠ N in atTop, partialAvg A N < upperCesaro A + ε / 2 :=
        eventually_lt_of_limsup_lt hlt_lim (isBoundedUnder_le_partialAvg A)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
      obtain ⟨Nε, hNε_mem, hNε_gt⟩ := hinf.exists_gt (max 1 (max N₁ N₂))
      have hNε_one : 1 ≤ Nε := le_of_lt ((le_max_left 1 _).trans_lt hNε_gt)
      have hNε_pos : (0 : ℝ) < Nε := Nat.cast_pos.mpr (by omega)
      have hNε_N₁ : N₁ ≤ Nε :=
        le_of_lt (((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans_lt hNε_gt)
      have hNε_N₂ : (2 / ε) < (Nε : ℝ) := by
        have hlt : N₂ < Nε := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans_lt hNε_gt
        exact hN₂.trans (Nat.cast_lt.mpr hlt)
      have hinv_Nε : 1 / (Nε : ℝ) < ε / 2 := by
        rw [div_lt_div_iff₀ hNε_pos zero_lt_two, one_mul]
        have h2 : 2 < (Nε : ℝ) * ε := (div_lt_iff₀ hε).mp hNε_N₂
        linarith
      have hdiff_avg : ∀ N : ℕ,
          partialAvg (nullModRemoved A) N = partialAvg A N - partialAvg (nullMod A) N := by
        intro N
        have hsum := partialAvg_union_disjoint (disjoint_nullMod_nullModRemoved A) N
        rw [← nullMod_union_nullModRemoved A] at hsum
        linarith
      have hmem_bound : ∀ {N : ℕ}, Nε ≤ N → N ∈ nullModRemoved A →
          partialAvg (nullModRemoved A) N < ε := by
        intro N hN hNF
        have hA_lt : partialAvg A N < upperCesaro A + ε / 2 := hN₁ N (hNε_N₁.trans hN)
        have hmod_gt := upperCesaro_sub_inv_lt_partialAvg_nullMod (hNε_one.trans hN) hNF
        have hinv_le : 1 / (N : ℝ) ≤ 1 / (Nε : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hNε_pos (Nat.cast_le.mpr hN)
        rw [hdiff_avg N]
        linarith
      refine ⟨Nε, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (partialAvg_nonneg _ N)]
      by_cases hNF : N ∈ nullModRemoved A
      · exact hmem_bound hN hNF
      · let S : Finset ℕ := (Finset.Iic N).filter (· ∈ nullModRemoved A)
        have hSne : S.Nonempty := ⟨Nε, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hN, hNε_mem⟩⟩
        let N' : ℕ := S.max' hSne
        have hN'_memS : N' ∈ S := Finset.max'_mem S hSne
        have hN'_le : N' ≤ N := Finset.mem_Iic.mp (Finset.mem_filter.mp hN'_memS).1
        have hN'_F : N' ∈ nullModRemoved A := (Finset.mem_filter.mp hN'_memS).2
        have hNε_le_N' : Nε ≤ N' :=
          Finset.le_max' S Nε (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hN, hNε_mem⟩)
        have hcard : Dynamics.prefixCardIcc (nullModRemoved A) N =
            Dynamics.prefixCardIcc (nullModRemoved A) N' := by
          rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
          congr 1
          ext k
          simp only [Set.mem_inter_iff, Set.mem_Icc]
          refine ⟨fun ⟨hkF, hk1, hkN⟩ ↦ ⟨hkF, hk1, ?_⟩,
            fun ⟨hkF, hk1, hkN'⟩ ↦ ⟨hkF, hk1, hkN'.trans hN'_le⟩⟩
          exact Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hkN, hkF⟩)
        have hle_avg : partialAvg (nullModRemoved A) N ≤ partialAvg (nullModRemoved A) N' := by
          rw [partialAvg_def, partialAvg_def, hcard]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hN'_le)
        exact hle_avg.trans_lt (hmem_bound hNε_le_N' hN'_F)
    rw [mem_nullSets_iff_upperCesaro_eq_zero, upperCesaro_eq_limsup_partialAvg]
    exact htend.limsup_eq

/-- Null modification preserves `upperCesaro`. -/
lemma upperCesaro_nullMod (A : Set ℕ) : upperCesaro (nullMod A) = upperCesaro A := by
  have heq : A = nullModRemoved A ∪ nullMod A := by
    rw [Set.union_comm, ← nullMod_union_nullModRemoved A]
  conv_rhs => rw [heq]
  exact (upperCesaro_union_null (nullModRemoved_mem_nullSets A) (nullMod A)).symm

/-- Every partial average of `nullMod A` is bounded above by `upperCesaro (nullMod A)`. -/
lemma partialAvg_nullMod_le (A : Set ℕ) (N : ℕ) :
    partialAvg (nullMod A) N ≤ upperCesaro (nullMod A) := by
  rw [upperCesaro_nullMod]
  exact partialAvg_nullMod_le_upperCesaro A N

/-- If `A ∈ cesaroFamily`, then `nullMod A ∈ cesaroFamily` with the same Cesàro limit. -/
lemma nullMod_mem_cesaroFamily_and_limit {A : Set ℕ} (hA : A ∈ cesaroFamily) :
    nullMod A ∈ cesaroFamily ∧ cesaroLimit (nullMod A) = cesaroLimit A := by
  have hsymm : A ∆ nullMod A = nullModRemoved A := by
    rw [nullModRemoved_def]
    ext x
    simp only [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun hx ↦ hx.elim id (fun h ↦ (h.2 (nullMod_subset A h.1)).elim), Or.inl⟩
  have hnull : A ∆ nullMod A ∈ nullSets := by
    rw [hsymm]
    exact nullModRemoved_mem_nullSets A
  exact mem_cesaroFamily_of_symmDiff_null hnull hA

/-- **Null modification theorem**: for any `A : Set ℕ`, `nullMod A` and `nullModRemoved A`
partition `A`, `nullModRemoved A ∈ nullSets`, `upperCesaro (nullMod A) = upperCesaro A`, all
partial averages of `nullMod A` are at most `upperCesaro (nullMod A)`, and membership in
`cesaroFamily` together with `cesaroLimit` is preserved. -/
theorem nullmodification (A : Set ℕ) :
    Disjoint (nullMod A) (nullModRemoved A) ∧
      A = nullMod A ∪ nullModRemoved A ∧
      nullModRemoved A ∈ nullSets ∧
      upperCesaro (nullMod A) = upperCesaro A ∧
      (∀ N : ℕ, partialAvg (nullMod A) N ≤ upperCesaro (nullMod A)) ∧
      (A ∈ cesaroFamily →
        nullMod A ∈ cesaroFamily ∧ cesaroLimit (nullMod A) = cesaroLimit A) :=
  ⟨disjoint_nullMod_nullModRemoved A,
    nullMod_union_nullModRemoved A,
    nullModRemoved_mem_nullSets A,
    upperCesaro_nullMod A,
    partialAvg_nullMod_le A,
    nullMod_mem_cesaroFamily_and_limit⟩

private lemma prefixCardIcc_oddSet (N : ℕ) :
    Dynamics.prefixCardIcc {n : ℕ | Odd n} N = (N + 1) / 2 := by
  induction N with
  | zero => simp [Dynamics.prefixCardIcc_def]
  | succ N ih =>
    rw [Dynamics.prefixCardIcc_def] at ih ⊢
    by_cases hodd : Odd (N + 1)
    · have hinter : {n : ℕ | Odd n} ∩ Set.Icc 1 (N + 1) =
          insert (N + 1) ({n : ℕ | Odd n} ∩ Set.Icc 1 N) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨hxodd, hx1, hxN1⟩
          rcases eq_or_lt_of_le hxN1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hxodd, hx1, Nat.lt_succ_iff.mp hlt⟩
        · rintro (rfl | ⟨hxodd, hx1, hxN⟩)
          · exact ⟨hodd, Nat.succ_pos N, le_rfl⟩
          · exact ⟨hxodd, hx1, hxN.trans (Nat.le_succ N)⟩
      have hfin : ({n : ℕ | Odd n} ∩ Set.Icc 1 N).Finite :=
        (Set.finite_Icc 1 N).subset Set.inter_subset_right
      have hnot : N + 1 ∉ {n : ℕ | Odd n} ∩ Set.Icc 1 N := fun h ↦
        Nat.not_succ_le_self N h.2.2
      rw [hinter, Set.ncard_insert_of_notMem hnot hfin, ih]
      rcases hodd with ⟨k, hk⟩
      omega
    · have hinter : {n : ℕ | Odd n} ∩ Set.Icc 1 (N + 1) =
          {n : ℕ | Odd n} ∩ Set.Icc 1 N := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
        refine ⟨fun ⟨hxodd, hx1, hxN1⟩ ↦ ⟨hxodd, hx1, ?_⟩,
          fun ⟨hxodd, hx1, hxN⟩ ↦ ⟨hxodd, hx1, hxN.trans (Nat.le_succ N)⟩⟩
        rcases eq_or_lt_of_le hxN1 with rfl | hlt
        · exact (hodd hxodd).elim
        · exact Nat.lt_succ_iff.mp hlt
      rw [hinter, ih]
      rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩
      omega

private lemma upperCesaro_oddSet : upperCesaro {n : ℕ | Odd n} = 1 / 2 := by
  have htend : Tendsto (partialAvg {n : ℕ | Odd n}) atTop (𝓝 (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
    have h1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hNgt : (1 / ε) < (N : ℝ) :=
      hN₀.trans_le (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN))
    have hinv : 1 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hpos]
      have h2 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hNgt
      linarith
    have hcard_nat : N ≤ 2 * ((N + 1) / 2) ∧ 2 * ((N + 1) / 2) ≤ N + 1 := by omega
    have hcard_real : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) ∧
        2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast hcard_nat
    have havg_eq : partialAvg {n : ℕ | Odd n} N = (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) := by
      rw [partialAvg_def, prefixCardIcc_oddSet]
    · have hle : (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 + 1 / (2 * (N : ℝ)) := by
        rw [div_le_iff₀ hpos]
        field_simp
        linarith
      rw [Real.dist_eq, havg_eq, abs_lt]
      have hlo : 1 / 2 - ε < (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) := by
        have hhalf : (1 / 2 : ℝ) * (N : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) := by linarith
        have : (1 / 2 : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) := (le_div_iff₀ hpos).mpr hhalf
        linarith
      have hhalf_inv : 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hpos (by linarith)
      constructor <;> linarith
  have hmem := mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto htend
  rw [← cesaroLimit_eq_upperCesaro hmem.1, hmem.2]

private lemma nullModPrefix_oddSet (N : ℕ) :
    nullModPrefix {n : ℕ | Odd n} N = {n : ℕ | Odd n ∧ 3 ≤ n ∧ n ≤ N} := by
  classical
  induction N with
  | zero =>
    ext x
    simp only [nullModPrefix_zero, Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff,
      not_and]
    intro _ _
    omega
  | succ N ih =>
    rw [nullModPrefix_succ, ih, upperCesaro_oddSet]
    rcases eq_or_ne N 0 with rfl | hN
    · have hnot : ¬ partialAvg (insert 1 {n : ℕ | Odd n ∧ 3 ≤ n ∧ n ≤ 0}) 1 ≤ (1 / 2 : ℝ) := by
        have hinter : insert 1 {n : ℕ | Odd n ∧ 3 ≤ n ∧ n ≤ 0} ∩ Set.Icc 1 1 = {1} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_Icc,
            Set.mem_singleton_iff]
          omega
        rw [partialAvg_def, Dynamics.prefixCardIcc_def, hinter, Set.ncard_singleton]
        norm_num
      split_ifs with h
      · exact (hnot h.2).elim
      · ext x; simp only [Set.mem_ofPred_eq]; omega
    · by_cases hodd : Odd (N + 1)
      · have hge3 : 3 ≤ N + 1 := by rcases hodd with ⟨k, hk⟩; omega
        have heq_set : insert (N + 1) {n : ℕ | Odd n ∧ 3 ≤ n ∧ n ≤ N} =
            {n : ℕ | Odd n ∧ 3 ≤ n ∧ n ≤ N + 1} := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
          refine ⟨?_, ?_⟩
          · rintro (rfl | ⟨hxodd, hx3, hxN⟩)
            · exact ⟨hodd, hge3, le_rfl⟩
            · exact ⟨hxodd, hx3, hxN.trans (Nat.le_succ N)⟩
          · rintro ⟨hxodd, hx3, hxN1⟩
            rcases eq_or_lt_of_le hxN1 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hxodd, hx3, Nat.lt_succ_iff.mp hlt⟩
        have havg_le : partialAvg (insert (N + 1) {n : ℕ | Odd n ∧ 3 ≤ n ∧ n ≤ N}) (N + 1) ≤
            (1 / 2 : ℝ) := by
          rw [heq_set, partialAvg_def, Dynamics.prefixCardIcc_def]
          have hinter : {n : ℕ | Odd n ∧ 3 ≤ n ∧ n ≤ N + 1} ∩ Set.Icc 1 (N + 1) =
              ({n : ℕ | Odd n} ∩ Set.Icc 1 (N + 1)) \ {1} := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_sdiff,
              Set.mem_singleton_iff]
            refine ⟨fun ⟨⟨hxodd, hx3, hxN1⟩, hx1, _⟩ ↦ ⟨⟨hxodd, hx1, hxN1⟩, by omega⟩,
              fun ⟨⟨hxodd, hx1, hxN1⟩, hxne1⟩ ↦ ?_⟩
            have hx3 : 3 ≤ x := by rcases hxodd with ⟨m, hm⟩; omega
            exact ⟨⟨hxodd, hx3, hxN1⟩, hx1, hxN1⟩
          have hcard1 : ({1} : Set ℕ) ⊆ {n : ℕ | Odd n} ∩ Set.Icc 1 (N + 1) :=
            Set.singleton_subset_iff.mpr ⟨⟨0, by ring⟩, le_rfl, Nat.succ_pos N⟩
          rw [hinter, Set.ncard_sdiff hcard1 (Set.finite_singleton 1), Set.ncard_singleton,
            ← Dynamics.prefixCardIcc_def, prefixCardIcc_oddSet]
          rcases hodd with ⟨k, hk⟩
          have hdiv : (N + 1 + 1) / 2 - 1 = k := by omega
          have hk_real : 2 * (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * k ≤ N + 1)
          rw [hdiv, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N)) zero_lt_two]
          linarith
        split_ifs with h
        · exact heq_set
        · exact (h ⟨hodd, havg_le⟩).elim
      · split_ifs with h
        · exact (hodd h.1).elim
        · ext x
          simp only [Set.mem_ofPred_eq]
          refine ⟨fun ⟨hxodd, hx3, hxN⟩ ↦ ⟨hxodd, hx3, hxN.trans (Nat.le_succ N)⟩,
            fun ⟨hxodd, hx3, hxN1⟩ ↦ ⟨hxodd, hx3, ?_⟩⟩
          rcases eq_or_lt_of_le hxN1 with rfl | hlt
          · exact (hodd hxodd).elim
          · exact Nat.lt_succ_iff.mp hlt

/-- Null modification of the odd natural numbers produces `{n | Odd n ∧ 3 ≤ n}` and removes
only `{1}`. -/
theorem nullMod_oddSet :
    nullMod {n : ℕ | Odd n} = {n : ℕ | Odd n ∧ 3 ≤ n} ∧
      nullModRemoved {n : ℕ | Odd n} = {1} := by
  have hmod : nullMod {n : ℕ | Odd n} = {n : ℕ | Odd n ∧ 3 ≤ n} := by
    ext n
    simp only [mem_nullMod_iff, nullModPrefix_oddSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hodd, h3, _⟩ ↦ ⟨hodd, h3⟩, fun ⟨hodd, h3⟩ ↦ ⟨by omega, hodd, h3, le_rfl⟩⟩
  refine ⟨hmod, ?_⟩
  ext n
  rw [mem_nullModRemoved_iff, hmod]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, not_and]
  refine ⟨fun ⟨⟨k, hk⟩, hnot⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have : ¬ 3 ≤ n := fun h ↦ hnot ⟨k, hk⟩ h
    omega
  · subst h1
    exact ⟨⟨0, by ring⟩, fun _ h ↦ by omega⟩

/-! ### Chain continuity via $d_\nu$ (`sup_and_inf`) -/

private lemma sUnion_compl_eq_compl_sInter (S : Set (Set ℕ)) :
    ⋃₀ (compl '' S) = (⋂₀ S)ᶜ := by
  ext x
  simp

private lemma isChain_compl_image {S : Set (Set ℕ)} (hS : IsChain (· ⊆ ·) S) :
    IsChain (· ⊆ ·) (compl '' S) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
  rcases hS hA hB (fun h ↦ hne (congrArg compl h)) with hAB | hBA
  · exact Or.inr (Set.compl_subset_compl.mpr hAB)
  · exact Or.inl (Set.compl_subset_compl.mpr hBA)

private lemma cesaroDist_compl_image (S : Set (Set ℕ)) :
    cesaroDist (⋃₀ (compl '' S)) '' (compl '' S) = (fun A ↦ cesaroDist A (⋂₀ S)) '' S := by
  rw [sUnion_compl_eq_compl_sInter]
  ext x
  simp only [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, by rw [cesaroDist_compl, cesaroDist_comm]⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨Aᶜ, ⟨A, hA, rfl⟩, by rw [cesaroDist_compl, cesaroDist_comm]⟩

/-- Upper-continuity criterion on chains: if a nonempty chain `S` has zero `cesaroDist`-infimum to
`⋃₀ S`, then `upperCesaro (⋃₀ S) = unitSup (upperCesaro '' S)`. -/
theorem sup_and_inf_one {S : Set (Set ℕ)} (_hS : IsChain (· ⊆ ·) S) (hSne : S.Nonempty)
    (hinf : sInf (cesaroDist (⋃₀ S) '' S) = 0) :
    upperCesaro (⋃₀ S) = unitSup (upperCesaro '' S) := by
  have hle_sup : unitSup (upperCesaro '' S) ≤ upperCesaro (⋃₀ S) := by
    refine unitSup_le (upperCesaro_nonneg _) ?_
    rintro _ ⟨A, hAS, rfl⟩
    exact upperCesaro_mono (Set.subset_sUnion_of_mem hAS)
  have hba : BddAbove (upperCesaro '' S) :=
    ⟨1, by rintro _ ⟨A, _, rfl⟩; exact upperCesaro_le_one A⟩
  have hsup_le : upperCesaro (⋃₀ S) ≤ unitSup (upperCesaro '' S) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlt : sInf (cesaroDist (⋃₀ S) '' S) < ε := by simpa [hinf] using hε
    obtain ⟨_, ⟨A, hAS, rfl⟩, hdist⟩ := exists_lt_of_csInf_lt (hSne.image _) hlt
    have hsub : A ⊆ ⋃₀ S := Set.subset_sUnion_of_mem hAS
    have hsdiff : upperCesaro (⋃₀ S) - upperCesaro A ≤ cesaroDist (⋃₀ S) A := by
      rw [cesaroDist_eq_of_subset hsub]
      exact upperCesaro_sdiff_ge hsub
    have hA_le : upperCesaro A ≤ unitSup (upperCesaro '' S) :=
      le_unitSup hba (Set.mem_image_of_mem _ hAS)
    linarith
  exact le_antisymm hsup_le hle_sup

/-- Lower-continuity criterion on chains: if a nonempty chain `S` has zero `cesaroDist`-infimum to
`⋂₀ S`, then `lowerCesaro (⋂₀ S) = unitInf (lowerCesaro '' S)`. -/
theorem sup_and_inf_two {S : Set (Set ℕ)} (hS : IsChain (· ⊆ ·) S) (hSne : S.Nonempty)
    (hinf : sInf ((fun A ↦ cesaroDist A (⋂₀ S)) '' S) = 0) :
    lowerCesaro (⋂₀ S) = unitInf (lowerCesaro '' S) := by
  have hsup := sup_and_inf_one (isChain_compl_image hS) (hSne.image compl)
    (by rw [cesaroDist_compl_image]; exact hinf)
  have himg : upperCesaro '' (compl '' S) = (fun x ↦ 1 - x) '' (lowerCesaro '' S) := by
    ext x
    simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨lowerCesaro A, ⟨A, hA, rfl⟩, (upperCesaro_compl A).symm⟩
    · rintro ⟨y, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨Aᶜ, ⟨A, hA, rfl⟩, upperCesaro_compl A⟩
  have hbound : ∀ x ∈ lowerCesaro '' S, 0 ≤ x ∧ x ≤ 1 := by
    rintro _ ⟨A, _, rfl⟩
    exact ⟨lowerCesaro_nonneg A, lowerCesaro_le_one A⟩
  rw [sUnion_compl_eq_compl_sInter, upperCesaro_compl, himg, unitSup_image_one_sub hbound] at hsup
  linarith

/-- Equivalence form of the upper-continuity criterion on chains when `S ⊆ cesaroFamily` and
`⋃₀ S ∈ cesaroFamily`. -/
theorem sup_and_inf_one_iff {S : Set (Set ℕ)} (hS : IsChain (· ⊆ ·) S) (hSne : S.Nonempty)
    (hSF : S ⊆ cesaroFamily) (hUF : ⋃₀ S ∈ cesaroFamily) :
    sInf (cesaroDist (⋃₀ S) '' S) = 0 ↔
      cesaroLimit (⋃₀ S) = unitSup (cesaroLimit '' S) := by
  have himg : upperCesaro '' S = cesaroLimit '' S := by
    ext x
    simp only [Set.mem_image]
    refine ⟨fun ⟨A, hAS, h⟩ ↦ ⟨A, hAS, (cesaroLimit_eq_upperCesaro (hSF hAS)).trans h⟩,
      fun ⟨A, hAS, h⟩ ↦ ⟨A, hAS, (cesaroLimit_eq_upperCesaro (hSF hAS)).symm.trans h⟩⟩
  constructor
  · intro hinf
    rw [cesaroLimit_eq_upperCesaro hUF, ← himg]
    exact sup_and_inf_one hS hSne hinf
  · intro hlim
    have hbb : BddBelow (cesaroDist (⋃₀ S) '' S) :=
      ⟨0, by rintro _ ⟨A, _, rfl⟩; exact cesaroDist_nonneg _ _⟩
    have hnonneg : 0 ≤ sInf (cesaroDist (⋃₀ S) '' S) :=
      le_csInf (hSne.image _) (by rintro _ ⟨A, _, rfl⟩; exact cesaroDist_nonneg _ _)
    have hle_zero : sInf (cesaroDist (⋃₀ S) '' S) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hSne_lim : (cesaroLimit '' S).Nonempty := hSne.image _
      have hlt_sup : cesaroLimit (⋃₀ S) - ε < sSup (cesaroLimit '' S) := by
        rw [← unitSup_of_nonempty hSne_lim, ← hlim]
        linarith
      obtain ⟨_, ⟨A, hAS, rfl⟩, hAlt⟩ := exists_lt_of_lt_csSup hSne_lim hlt_sup
      have hdist : cesaroDist (⋃₀ S) A = cesaroLimit (⋃₀ S) - cesaroLimit A :=
        cesaroDist_eq_sub_of_mem_cesaroFamily (Set.subset_sUnion_of_mem hAS) (hSF hAS) hUF
      have hinf_le : sInf (cesaroDist (⋃₀ S) '' S) ≤ cesaroDist (⋃₀ S) A :=
        csInf_le hbb (Set.mem_image_of_mem _ hAS)
      linarith
    exact le_antisymm hle_zero hnonneg

/-- Equivalence form of the lower-continuity criterion on chains when `S ⊆ cesaroFamily` and
`⋂₀ S ∈ cesaroFamily`. -/
theorem sup_and_inf_two_iff {S : Set (Set ℕ)} (hS : IsChain (· ⊆ ·) S) (hSne : S.Nonempty)
    (hSF : S ⊆ cesaroFamily) (hIF : ⋂₀ S ∈ cesaroFamily) :
    sInf ((fun A ↦ cesaroDist A (⋂₀ S)) '' S) = 0 ↔
      cesaroLimit (⋂₀ S) = unitInf (cesaroLimit '' S) := by
  have hS'F : compl '' S ⊆ cesaroFamily := by
    rintro _ ⟨A, hA, rfl⟩
    exact compl_mem_cesaroFamily (hSF hA)
  have hUF' : ⋃₀ (compl '' S) ∈ cesaroFamily := by
    rw [sUnion_compl_eq_compl_sInter]
    exact compl_mem_cesaroFamily hIF
  have himg : cesaroLimit '' (compl '' S) = (fun x ↦ 1 - x) '' (cesaroLimit '' S) := by
    ext x
    simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨cesaroLimit A, ⟨A, hA, rfl⟩, (cesaroLimit_compl (hSF hA)).symm⟩
    · rintro ⟨y, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨Aᶜ, ⟨A, hA, rfl⟩, cesaroLimit_compl (hSF hA)⟩
  have hbound : ∀ x ∈ cesaroLimit '' S, 0 ≤ x ∧ x ≤ 1 := by
    rintro _ ⟨A, _, rfl⟩
    exact ⟨cesaroLimit_nonneg A, cesaroLimit_le_one A⟩
  have hiff := sup_and_inf_one_iff (isChain_compl_image hS) (hSne.image compl) hS'F hUF'
  rw [cesaroDist_compl_image, sUnion_compl_eq_compl_sInter, cesaroLimit_compl hIF, himg,
    unitSup_image_one_sub hbound] at hiff
  exact hiff.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Empty-chain counterexample illustrating why `S.Nonempty` is required in `sup_and_inf`:
at `S = ∅`, all chain and `cesaroFamily` assumptions hold and `cesaroLimit` matches `unitSup` /
`unitInf` on `⋃₀ ∅ = ∅` and `⋂₀ ∅ = Set.univ`, yet `sInf` on `ℝ` evaluates to `0 ≠ 1` while the
`[0, 1]` infimum `unitInf` evaluates to `1 ≠ 0` on the empty image. -/
theorem sup_and_inf_empty_counterexample :
    IsChain (· ⊆ ·) (∅ : Set (Set ℕ)) ∧
      (∅ : Set (Set ℕ)) ⊆ cesaroFamily ∧
      ⋃₀ (∅ : Set (Set ℕ)) ∈ cesaroFamily ∧
      ⋂₀ (∅ : Set (Set ℕ)) ∈ cesaroFamily ∧
      cesaroLimit (⋃₀ (∅ : Set (Set ℕ))) = unitSup (cesaroLimit '' ∅) ∧
      cesaroLimit (⋂₀ (∅ : Set (Set ℕ))) = unitInf (cesaroLimit '' ∅) ∧
      sInf ((fun A ↦ cesaroDist A (⋂₀ (∅ : Set (Set ℕ)))) '' ∅) ≠ 1 ∧
      sInf ((fun A ↦ cesaroDist A (⋂₀ (∅ : Set (Set ℕ)))) '' ∅) = 0 ∧
      unitInf (cesaroDist (⋃₀ (∅ : Set (Set ℕ))) '' ∅) = 1 ∧
      unitInf ((fun A ↦ cesaroDist A (⋂₀ (∅ : Set (Set ℕ)))) '' ∅) = 1 ∧
      unitInf (∅ : Set ℝ) ≠ 0 := by
  refine ⟨Set.pairwise_empty _, Set.empty_subset _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using empty_mem_cesaroFamily
  · simpa using univ_mem_cesaroFamily
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp

/-! ### Countable order-dense approximating subsets (`countable_subset`) -/

/-- Every `T : Set ℝ` contains a countable subset `C` sandwiching every element of `T` within
arbitrarily small gaps. -/
theorem countable_subset_real (T : Set ℝ) :
    ∃ C ⊆ T, C.Countable ∧
      ∀ a ∈ T, ∀ ε > 0, ∃ b ∈ C, ∃ c ∈ C, b ≤ a ∧ a ≤ c ∧ c - b < ε := by
  classical
  let C0 : Set ℝ :=
    ⋃ (q₁ : ℚ) (q₂ : ℚ),
      if h : (T ∩ Set.Ioo (q₁ : ℝ) (q₂ : ℝ)).Nonempty then {h.some} else ∅
  let C1 : Set ℝ := {c ∈ T | ∃ δ > 0, Set.Ioo (c - δ) c ∩ T = ∅}
  let C2 : Set ℝ := {c ∈ T | ∃ δ > 0, Set.Ioo c (c + δ) ∩ T = ∅}
  have hC0_sub : C0 ⊆ T := by
    rintro x hx
    simp only [C0, Set.mem_iUnion] at hx
    obtain ⟨q₁, q₂, hx⟩ := hx
    split_ifs at hx with h
    · rw [Set.mem_singleton_iff.mp hx]; exact h.some_mem.1
    · exact hx.elim
  have hC0_cnt : C0.Countable := by
    refine Set.countable_iUnion fun q₁ ↦ Set.countable_iUnion fun q₂ ↦ ?_
    split_ifs
    · exact Set.countable_singleton _
    · exact Set.countable_empty
  have hC0_dense : ∀ {u v : ℝ}, (T ∩ Set.Ioo u v).Nonempty → ∃ y ∈ C0, u < y ∧ y < v := by
    rintro u v ⟨t, htT, hut, htv⟩
    obtain ⟨q₁, huq₁, hq₁t⟩ := exists_rat_btwn hut
    obtain ⟨q₂, htq₂, hq₂v⟩ := exists_rat_btwn htv
    have hne : (T ∩ Set.Ioo (q₁ : ℝ) (q₂ : ℝ)).Nonempty := ⟨t, htT, hq₁t, htq₂⟩
    refine ⟨hne.some, ?_, huq₁.trans hne.some_mem.2.1, hne.some_mem.2.2.trans hq₂v⟩
    simp only [C0, Set.mem_iUnion]
    exact ⟨q₁, q₂, by split_ifs; rfl⟩
  have hC1_cnt : C1.Countable := by
    let f : C1 → ℚ := fun c ↦
      (exists_rat_btwn (sub_lt_self (c : ℝ) c.2.2.choose_spec.1)).choose
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ heq
      have hc₁ := (exists_rat_btwn (sub_lt_self (c₁ : ℝ) c₁.2.2.choose_spec.1)).choose_spec
      have hc₂ := (exists_rat_btwn (sub_lt_self (c₂ : ℝ) c₂.2.2.choose_spec.1)).choose_spec
      have heqR : ((f c₁ : ℚ) : ℝ) = ((f c₂ : ℚ) : ℝ) := congrArg Rat.cast heq
      rcases lt_trichotomy (c₁ : ℝ) c₂ with h12 | h12 | h21
      · have hmem : (c₁ : ℝ) ∈ Set.Ioo ((c₂ : ℝ) - c₂.2.2.choose) c₂ ∩ T :=
          ⟨⟨by linarith [hc₁.2, hc₂.1], h12⟩, c₁.2.1⟩
        rw [c₂.2.2.choose_spec.2] at hmem; exact hmem.elim
      · exact Subtype.ext h12
      · have hmem : (c₂ : ℝ) ∈ Set.Ioo ((c₁ : ℝ) - c₁.2.2.choose) c₁ ∩ T :=
          ⟨⟨by linarith [hc₁.1, hc₂.2], h21⟩, c₂.2.1⟩
        rw [c₁.2.2.choose_spec.2] at hmem; exact hmem.elim
    exact Set.countable_coe_iff.mp hf_inj.countable
  have hC2_cnt : C2.Countable := by
    let f : C2 → ℚ := fun c ↦
      (exists_rat_btwn (lt_add_of_pos_right (c : ℝ) c.2.2.choose_spec.1)).choose
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ heq
      have hc₁ :=
        (exists_rat_btwn (lt_add_of_pos_right (c₁ : ℝ) c₁.2.2.choose_spec.1)).choose_spec
      have hc₂ :=
        (exists_rat_btwn (lt_add_of_pos_right (c₂ : ℝ) c₂.2.2.choose_spec.1)).choose_spec
      have heqR : ((f c₁ : ℚ) : ℝ) = ((f c₂ : ℚ) : ℝ) := congrArg Rat.cast heq
      rcases lt_trichotomy (c₁ : ℝ) c₂ with h12 | h12 | h21
      · have hmem : (c₂ : ℝ) ∈ Set.Ioo (c₁ : ℝ) (c₁ + c₁.2.2.choose) ∩ T :=
          ⟨⟨h12, by linarith [hc₁.2, hc₂.1]⟩, c₂.2.1⟩
        rw [c₁.2.2.choose_spec.2] at hmem; exact hmem.elim
      · exact Subtype.ext h12
      · have hmem : (c₁ : ℝ) ∈ Set.Ioo (c₂ : ℝ) (c₂ + c₂.2.2.choose) ∩ T :=
          ⟨⟨h21, by linarith [hc₁.1, hc₂.2]⟩, c₁.2.1⟩
        rw [c₂.2.2.choose_spec.2] at hmem; exact hmem.elim
    exact Set.countable_coe_iff.mp hf_inj.countable
  let C : Set ℝ := C0 ∪ C1 ∪ C2
  have hC_sub : C ⊆ T :=
    Set.union_subset (Set.union_subset hC0_sub fun _ h ↦ h.1) fun _ h ↦ h.1
  refine ⟨C, hC_sub, (hC0_cnt.union hC1_cnt).union hC2_cnt, fun a haT ε hε ↦ ?_⟩
  have hlower : ∃ b ∈ C, a - ε / 2 < b ∧ b ≤ a := by
    by_cases hne : (T ∩ Set.Ioo (a - ε / 2) a).Nonempty
    · obtain ⟨b, hb0, hbt⟩ := hC0_dense hne
      exact ⟨b, Set.mem_union_left C2 (Set.mem_union_left C1 hb0), hbt.1, hbt.2.le⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.inter_comm] at hne
      exact ⟨a, Set.mem_union_left C2 (Set.mem_union_right C0 ⟨haT, ε / 2, half_pos hε, hne⟩),
        by linarith, le_rfl⟩
  have hupper : ∃ c ∈ C, a ≤ c ∧ c < a + ε / 2 := by
    by_cases hne : (T ∩ Set.Ioo a (a + ε / 2)).Nonempty
    · obtain ⟨c, hc0, hct⟩ := hC0_dense hne
      exact ⟨c, Set.mem_union_left C2 (Set.mem_union_left C1 hc0), hct.1.le, hct.2⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.inter_comm] at hne
      exact ⟨a, Set.mem_union_right _ ⟨haT, ε / 2, half_pos hε, hne⟩, le_rfl, by linarith⟩
  obtain ⟨b, hbC, hba_lt, hba_le⟩ := hlower
  obtain ⟨c, hcC, hac_le, hca_lt⟩ := hupper
  exact ⟨b, hbC, c, hcC, hba_le, hac_le, by linarith⟩

/-- Every subset `T` of a linear order `α` equipped with a strictly increasing function
`μ : α → ℝ` on `T` contains a countable subset `C` sandwiching every element of `T` within
arbitrarily small `μ`-gaps. -/
theorem countable_subset_linearOrder {α : Type*} [LinearOrder α] (T : Set α) (μ : α → ℝ)
    (hμ : StrictMonoOn μ T) :
    ∃ C ⊆ T, C.Countable ∧
      ∀ a ∈ T, ∀ ε > 0, ∃ b ∈ C, ∃ c ∈ C, b ≤ a ∧ a ≤ c ∧ μ c - μ b < ε := by
  obtain ⟨Cℝ, hCℝ_sub, hCℝ_cnt, hCℝ_approx⟩ := countable_subset_real (μ '' T)
  let C : Set α := T ∩ μ ⁻¹' Cℝ
  have hC_cnt : C.Countable := by
    have : Countable Cℝ := hCℝ_cnt.to_subtype
    let g : C → Cℝ := fun x ↦ ⟨μ x, x.2.2⟩
    have hg_inj : Function.Injective g := fun x y hxy ↦
      Subtype.ext (hμ.injOn x.2.1 y.2.1 (congrArg Subtype.val hxy))
    exact Set.countable_coe_iff.mp hg_inj.countable
  refine ⟨C, Set.inter_subset_left, hC_cnt, fun a haT ε hε ↦ ?_⟩
  obtain ⟨y, hyC, z, hzC, hya, haz, hzy⟩ := hCℝ_approx (μ a) ⟨a, haT, rfl⟩ ε hε
  obtain ⟨b, hbT, rfl⟩ := hCℝ_sub hyC
  obtain ⟨c, hcT, rfl⟩ := hCℝ_sub hzC
  have hba : b ≤ a := by
    by_contra hlt
    exact (hμ haT hbT (not_le.mp hlt)).not_ge hya
  have hac : a ≤ c := by
    by_contra hlt
    exact (hμ hcT haT (not_le.mp hlt)).not_ge haz
  exact ⟨b, ⟨hbT, hyC⟩, c, ⟨hcT, hzC⟩, hba, hac, hzy⟩

end Papers.arxiv_2107_01020
