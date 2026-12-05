module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05041.ExponentialRaceMerge

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Compound Poisson Superposition and Exponential Claim Rescaling

Formalizes the pathwise additivity and finite-set compound Poisson superposition used in Section 2
(`model_setting.tex`, lines 82–96) of Rukuang Huang, *A Phase Transition Phenomenon for Ruin
Probabilities in a Network of Agents and Objects* (`arXiv:2104.05041`):

1. **Pathwise compound-sum additivity (`seqCompoundSum_mergeSeq`, `ae_validPair_stepMeasure`)**:
   Almost surely under `(stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)`, inter-arrival
   times are strictly positive, arrival epochs diverge, and jump times of the two streams are
   disjoint (`ValidPair`), so the compound jump sum of `mergeSeq (z₁, z₂)` equals the sum of the
   two individual compound jump sums at every time `t : ℝ`.
2. **Finite-set superposition (`exists_finset_merge`)**:
   For any nonempty finite set `S : Finset (Fin params.d)` of active objects and `r^Q > 0`, the
   sum of rescaled compound claim processes `∑ j ∈ S, seqCompoundSum (scaledObjectSeq ... j) t`
   has the exact law of a single compound Poisson process of rate `|S| * λ` and jump size
   `expMeasure (r^Q)⁻¹`.

## Main declarations

* `Papers.arxiv_2104_05041.seqEpoch`, `Papers.arxiv_2104_05041.seqCount`,
  `Papers.arxiv_2104_05041.seqCompoundSum`: arrival epochs, counting process, and compound jump
  sum of a jump-claim sequence.
* `Papers.arxiv_2104_05041.ValidPair`, `Papers.arxiv_2104_05041.seqCompoundSum_mergeSeq`,
  `Papers.arxiv_2104_05041.ae_validPair_stepMeasure`: pathwise additivity of compound sums
  under `mergeSeq`.
* `Papers.arxiv_2104_05041.scaledObjectSeq`, `Papers.arxiv_2104_05041.exists_finset_merge`:
  exponential claim rescaling and finite-set compound Poisson superposition.

## Source correspondence

* `model_setting.tex`: compound Poisson superposition and
  exponential claim scaling in the proof of Theorem 2.1 (lines 82–96).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

section PathwiseSuperposition

/-- Arrival epoch `∑_{k < n} ΔT_k` of a step sequence `z : ℕ → ℝ × ℝ`. -/
def seqEpoch (z : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (z k).1

theorem seqEpoch_def (z : ℕ → ℝ × ℝ) (n : ℕ) :
    seqEpoch z n = ∑ k ∈ Finset.range n, (z k).1 := rfl

/-- Counting process `sSup {n : ℕ | seqEpoch z n ≤ t}` of a step sequence `z`. -/
def seqCount (z : ℕ → ℝ × ℝ) (t : ℝ) : ℕ :=
  sSup {n : ℕ | seqEpoch z n ≤ t}

theorem seqCount_def (z : ℕ → ℝ × ℝ) (t : ℝ) :
    seqCount z t = sSup {n : ℕ | seqEpoch z n ≤ t} := rfl

/-- Compound jump sum `∑_{k < seqCount z t} U_k` of a step sequence `z`. -/
def seqCompoundSum (z : ℕ → ℝ × ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (seqCount z t), (z k).2

theorem seqCompoundSum_def (z : ℕ → ℝ × ℝ) (t : ℝ) :
    seqCompoundSum z t = ∑ k ∈ Finset.range (seqCount z t), (z k).2 := rfl

private lemma seqEpoch_strictMono {z : ℕ → ℝ × ℝ} (hz : ∀ k, 0 < (z k).1) :
    StrictMono (seqEpoch z) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simp only [seqEpoch, Finset.sum_range_succ, lt_add_iff_pos_right]
    exact hz n

lemma bddAbove_seqEpoch_le {z : ℕ → ℝ × ℝ}
    (htop : Tendsto (seqEpoch z) atTop atTop) (t : ℝ) :
    BddAbove {n : ℕ | seqEpoch z n ≤ t} := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htop (t + 1)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra! hgt
  have := hN n hgt.le
  linarith [show seqEpoch z n ≤ t from hn]

private lemma seqCount_eq_zero_of_lt {z : ℕ → ℝ × ℝ} (hz : ∀ k, 0 < (z k).1)
    {t : ℝ} (ht : t < (z 0).1) : seqCount z t = 0 := by
  unfold seqCount
  by_cases hne : {n : ℕ | seqEpoch z n ≤ t}.Nonempty
  · refine le_antisymm (csSup_le hne fun n hn ↦ ?_) (Nat.zero_le _)
    by_contra! hn_pos
    have h1 : seqEpoch z 1 ≤ seqEpoch z n := (seqEpoch_strictMono hz).monotone hn_pos
    have he1 : seqEpoch z 1 = (z 0).1 := by simp [seqEpoch]
    linarith [show seqEpoch z n ≤ t from hn]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    rfl

private lemma seqCount_shift {z : ℕ → ℝ × ℝ} (_hz : ∀ k, 0 < (z k).1)
    (htop : Tendsto (seqEpoch z) atTop atTop) {t : ℝ} (ht : (z 0).1 ≤ t) :
    seqCount z t = seqCount (fun k ↦ z (k + 1)) (t - (z 0).1) + 1 := by
  let z' : ℕ → ℝ × ℝ := fun k ↦ z (k + 1)
  have hepoch' : ∀ m : ℕ, seqEpoch (fun k ↦ z (k + 1)) m = seqEpoch z (m + 1) - (z 0).1 :=
    fun m ↦ by simp [seqEpoch, Finset.sum_range_succ']
  have htop' : Tendsto (seqEpoch z') atTop atTop := by
    change Tendsto (fun m ↦ seqEpoch (fun k ↦ z (k + 1)) m) atTop atTop
    simp_rw [hepoch']
    exact (tendsto_atTop_add_const_right atTop (-(z 0).1)
      (htop.comp (tendsto_add_atTop_nat 1))).congr fun m ↦ by
        dsimp; ring
  have ht'_nonneg : 0 ≤ t - (z 0).1 := sub_nonneg.mpr ht
  have hne' : {m : ℕ | seqEpoch z' m ≤ t - (z 0).1}.Nonempty :=
    ⟨0, by simp [seqEpoch, ht'_nonneg]⟩
  have hbdd' : BddAbove {m : ℕ | seqEpoch z' m ≤ t - (z 0).1} :=
    bddAbove_seqEpoch_le htop' (t - (z 0).1)
  have hne : {n : ℕ | seqEpoch z n ≤ t}.Nonempty :=
    ⟨1, by simpa [seqEpoch] using ht⟩
  have hbdd : BddAbove {n : ℕ | seqEpoch z n ≤ t} := bddAbove_seqEpoch_le htop t
  apply le_antisymm
  · refine csSup_le hne fun n hn ↦ ?_
    cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
        have hm_mem : m ∈ {m : ℕ | seqEpoch z' m ≤ t - (z 0).1} := by
          change seqEpoch (fun k ↦ z (k + 1)) m ≤ t - (z 0).1
          rw [hepoch']
          linarith [show seqEpoch z (m + 1) ≤ t from hn]
        exact Nat.succ_le_succ (le_csSup hbdd' hm_mem)
  · have hm_mem : seqEpoch z (seqCount z' (t - (z 0).1) + 1) - (z 0).1 ≤ t - (z 0).1 := by
      have hm0 := Nat.sSup_mem hne' hbdd'
      change seqEpoch (fun k ↦ z (k + 1)) (seqCount z' (t - (z 0).1)) ≤ t - (z 0).1 at hm0
      rwa [hepoch'] at hm0
    have hsucc_mem : seqCount z' (t - (z 0).1) + 1 ∈ {n : ℕ | seqEpoch z n ≤ t} := by
      change seqEpoch z (seqCount z' (t - (z 0).1) + 1) ≤ t
      linarith
    exact le_csSup hbdd hsucc_mem

private lemma seqCount_head_sub {z : ℕ → ℝ × ℝ} (hz : ∀ k, 0 < (z k).1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδlt : δ < (z 0).1) (t : ℝ) :
    seqCount z t = seqCount (fun k ↦ if k = 0 then ((z 0).1 - δ, (z 0).2) else z k) (t - δ) := by
  let z' : ℕ → ℝ × ℝ := fun k ↦ if k = 0 then ((z 0).1 - δ, (z 0).2) else z k
  have hz' : ∀ k, 0 < (z' k).1 := fun k ↦ by
    cases k with
    | zero => dsimp only [z']; simp; linarith
    | succ m =>
        simp only [z', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact hz (m + 1)
  have hepoch' : ∀ m : ℕ, 1 ≤ m → seqEpoch z' m = seqEpoch z m - δ := fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [seqEpoch, Finset.sum_range_succ', z', ↓reduceIte, Nat.add_eq_zero_iff,
      one_ne_zero, and_false]
    ring
  by_cases htδ : t < δ
  · have h1 : seqCount z t = 0 := seqCount_eq_zero_of_lt hz (htδ.trans hδlt)
    have h2 : seqCount z' (t - δ) = 0 := by
      refine seqCount_eq_zero_of_lt hz' ?_
      dsimp only [z']; simp; linarith
    rw [h1, h2]
  · push Not at htδ
    have hset : {n : ℕ | seqEpoch z n ≤ t} = {n : ℕ | seqEpoch z' n ≤ t - δ} := by
      ext n
      cases n with
      | zero =>
          simp only [Set.mem_ofPred_eq, seqEpoch, Finset.range_zero, Finset.sum_empty]
          constructor <;> intro _ <;> linarith
      | succ m =>
          simp only [Set.mem_ofPred_eq, hepoch' (m + 1) (by omega)]
          constructor <;> intro h <;> linarith
    unfold seqCount
    rw [hset]

/-- Regularity invariant for pathwise merge of two step sequences: strictly positive
inter-arrival times, unbounded arrival epochs, and no simultaneous jumps. -/
def ValidPair (st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) : Prop :=
  (∀ k, 0 < (st.1 k).1) ∧
  (∀ k, 0 < (st.2 k).1) ∧
  Tendsto (seqEpoch st.1) atTop atTop ∧
  Tendsto (seqEpoch st.2) atTop atTop ∧
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → seqEpoch st.1 n ≠ seqEpoch st.2 m

private lemma validPair_mergeStep {st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)} (hv : ValidPair st) :
    ValidPair (mergeStep st).2 := by
  rcases hv with ⟨h1, h2, htop1, htop2, hdisj⟩
  have hne0 : (st.1 0).1 ≠ (st.2 0).1 := by
    have h := hdisj 1 1 le_rfl le_rfl
    simpa [seqEpoch] using h
  rw [mergeStep_def]
  split_ifs with h12
  · have hlt12 : (st.1 0).1 < (st.2 0).1 := lt_of_le_of_ne h12 hne0
    refine ⟨fun k ↦ h1 (k + 1), fun k ↦ ?_, ?_, ?_, fun n m hn hm ↦ ?_⟩
    · cases k with
      | zero => simp; linarith
      | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          exact h2 (m + 1)
    · have he1 : ∀ n : ℕ,
          seqEpoch (fun k ↦ st.1 (k + 1)) n = seqEpoch st.1 (n + 1) - (st.1 0).1 :=
        fun n ↦ by simp [seqEpoch, Finset.sum_range_succ']
      exact ((tendsto_atTop_add_const_right atTop (-(st.1 0).1)
        (htop1.comp (tendsto_add_atTop_nat 1))).congr fun n ↦ by
          dsimp; rw [he1]; ring)
    · have he2 : ∀ m : ℕ,
          seqEpoch (fun k ↦ if k = 0 then ((st.2 0).1 - (st.1 0).1, (st.2 0).2) else st.2 k) m =
            if m = 0 then 0 else seqEpoch st.2 m - (st.1 0).1 := by
        intro m
        cases m with
        | zero => simp [seqEpoch]
        | succ k =>
            simp only [seqEpoch, Finset.sum_range_succ', ↓reduceIte, Nat.add_eq_zero_iff,
              one_ne_zero, and_false]
            ring
      exact ((tendsto_atTop_add_const_right atTop (-(st.1 0).1) htop2).congr'
        (by filter_upwards [eventually_ne_atTop 0] with m hm
            rw [he2 m, ite_eq_right hm, sub_eq_add_neg]))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have he1 : seqEpoch (fun i ↦ st.1 (i + 1)) (k + 1) =
          seqEpoch st.1 (k + 2) - (st.1 0).1 := by
        simp [seqEpoch, Finset.sum_range_succ']
      have he2 : seqEpoch
          (fun i ↦ if i = 0 then ((st.2 0).1 - (st.1 0).1, (st.2 0).2) else st.2 i)
          m = seqEpoch st.2 m - (st.1 0).1 := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp only [seqEpoch, Finset.sum_range_succ', ↓reduceIte, Nat.add_eq_zero_iff,
          one_ne_zero, and_false]
        ring
      rw [he1, he2]
      intro heq
      exact hdisj (k + 2) m (by omega) hm (by linarith)
  · have hlt21 : (st.2 0).1 < (st.1 0).1 := lt_of_not_ge h12
    refine ⟨fun k ↦ ?_, fun k ↦ h2 (k + 1), ?_, ?_, fun n m hn hm ↦ ?_⟩
    · cases k with
      | zero => simp; linarith
      | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          exact h1 (m + 1)
    · have he1 : ∀ n : ℕ,
          seqEpoch (fun k ↦ if k = 0 then ((st.1 0).1 - (st.2 0).1, (st.1 0).2) else st.1 k) n =
            if n = 0 then 0 else seqEpoch st.1 n - (st.2 0).1 := by
        intro n
        cases n with
        | zero => simp [seqEpoch]
        | succ k =>
            simp only [seqEpoch, Finset.sum_range_succ', ↓reduceIte, Nat.add_eq_zero_iff,
              one_ne_zero, and_false]
            ring
      exact ((tendsto_atTop_add_const_right atTop (-(st.2 0).1) htop1).congr'
        (by filter_upwards [eventually_ne_atTop 0] with n hn
            rw [he1 n, ite_eq_right hn, sub_eq_add_neg]))
    · have he2 : ∀ m : ℕ,
          seqEpoch (fun k ↦ st.2 (k + 1)) m = seqEpoch st.2 (m + 1) - (st.2 0).1 :=
        fun m ↦ by simp [seqEpoch, Finset.sum_range_succ']
      exact ((tendsto_atTop_add_const_right atTop (-(st.2 0).1)
        (htop2.comp (tendsto_add_atTop_nat 1))).congr fun m ↦ by
          dsimp; rw [he2]; ring)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have he1 : seqEpoch
          (fun i ↦ if i = 0 then ((st.1 0).1 - (st.2 0).1, (st.1 0).2) else st.1 i)
          (k + 1) = seqEpoch st.1 (k + 1) - (st.2 0).1 := by
        simp only [seqEpoch, Finset.sum_range_succ', ↓reduceIte, Nat.add_eq_zero_iff,
          one_ne_zero, and_false]
        ring
      have he2 : seqEpoch (fun i ↦ st.2 (i + 1)) m = seqEpoch st.2 (m + 1) - (st.2 0).1 := by
        simp [seqEpoch, Finset.sum_range_succ']
      rw [he1, he2]
      intro heq
      exact hdisj (k + 1) (m + 1) (by omega) (by omega) (by linarith)

private lemma validPair_mergeSeq_pos {st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)} (hv : ValidPair st)
    (k : ℕ) : 0 < (mergeSeq st k).1 := by
  induction k generalizing st with
  | zero =>
      simp only [mergeSeq_def, mergeIter_zero, mergeStep_def]
      split_ifs
      · exact hv.1 0
      · exact hv.2.1 0
  | succ k ih =>
      simp only [mergeSeq_def, mergeIter_succ]
      exact ih (validPair_mergeStep hv)

private lemma validPair_mergeSeq_tendsto {st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)} (hv : ValidPair st) :
    Tendsto (seqEpoch (mergeSeq st)) atTop atTop := by
  have hbound : ∀ (M : ℕ) (st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) (t : ℝ) (N₁ N₂ : ℕ),
      ValidPair st → N₁ + N₂ = M → t < seqEpoch st.1 N₁ → t < seqEpoch st.2 N₂ →
      t < seqEpoch (mergeSeq st) M := by
    intro M
    induction M with
    | zero =>
        intro st t N₁ N₂ _ hsum ht1 _
        have hN1 : N₁ = 0 := by omega
        subst hN1
        simp only [seqEpoch, Finset.range_zero, Finset.sum_empty] at ht1 ⊢
        exact ht1
    | succ M ih =>
        intro st t N₁ N₂ hv' hsum ht1 ht2
        have hpos0 : 0 < (mergeSeq st 0).1 := validPair_mergeSeq_pos hv' 0
        have hepoch_succ : seqEpoch (mergeSeq st) (M + 1) =
            (mergeSeq st 0).1 + seqEpoch (mergeSeq (mergeStep st).2) M := by
          simp only [seqEpoch, Finset.sum_range_succ', mergeSeq_def, mergeIter_zero,
            mergeIter_succ]
          ring
        rw [hepoch_succ]
        by_cases ht_le : t < (mergeSeq st 0).1
        · have hnonneg : 0 ≤ seqEpoch (mergeSeq (mergeStep st).2) M :=
            Finset.sum_nonneg fun k _ ↦ (validPair_mergeSeq_pos (validPair_mergeStep hv') k).le
          linarith
        · push Not at ht_le
          have hne0 : (st.1 0).1 ≠ (st.2 0).1 := by
            have h := hv'.2.2.2.2 1 1 le_rfl le_rfl
            simpa [seqEpoch] using h
          by_cases h12 : (st.1 0).1 ≤ (st.2 0).1
          · have hlt12 : (st.1 0).1 < (st.2 0).1 := lt_of_le_of_ne h12 hne0
            have h0_eq : (mergeSeq st 0).1 = (st.1 0).1 := by
              simp [mergeSeq_def, mergeIter_zero, mergeStep_def, h12]
            rw [h0_eq] at ht_le ⊢
            have hN1_ne : N₁ ≠ 0 := by
              intro h0; subst h0; simp [seqEpoch] at ht1; linarith [hv'.1 0]
            have hN2_ne : N₂ ≠ 0 := by
              intro h0; subst h0; simp [seqEpoch] at ht2; linarith [hv'.1 0]
            obtain ⟨N₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN1_ne
            let st' := (mergeStep st).2
            have hst' : st' = (fun k ↦ st.1 (k + 1),
                fun k ↦ if k = 0 then ((st.2 0).1 - (st.1 0).1, (st.2 0).2) else st.2 k) := by
              simp [st', mergeStep_def, h12]
            have ht1' : t - (st.1 0).1 < seqEpoch st'.1 N₁' := by
              rw [hst']
              have he1 : seqEpoch (fun k ↦ st.1 (k + 1)) N₁' =
                  seqEpoch st.1 (N₁' + 1) - (st.1 0).1 := by
                simp [seqEpoch, Finset.sum_range_succ']
              linarith
            have ht2' : t - (st.1 0).1 < seqEpoch st'.2 N₂ := by
              rw [hst']
              obtain ⟨N₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN2_ne
              have he2 : seqEpoch
                  (fun k ↦ if k = 0 then ((st.2 0).1 - (st.1 0).1, (st.2 0).2) else st.2 k)
                  (N₂' + 1) = seqEpoch st.2 (N₂' + 1) - (st.1 0).1 := by
                simp only [seqEpoch, Finset.sum_range_succ', ↓reduceIte, Nat.add_eq_zero_iff,
                  one_ne_zero, and_false]
                ring
              linarith
            have hrec := ih st' (t - (st.1 0).1) N₁' N₂ (validPair_mergeStep hv')
              (by omega) ht1' ht2'
            linarith
          · have hlt21 : (st.2 0).1 < (st.1 0).1 := lt_of_not_ge h12
            have h0_eq : (mergeSeq st 0).1 = (st.2 0).1 := by
              simp [mergeSeq_def, mergeIter_zero, mergeStep_def, h12]
            rw [h0_eq] at ht_le ⊢
            have hN1_ne : N₁ ≠ 0 := by
              intro h0; subst h0; simp [seqEpoch] at ht1; linarith [hv'.2.1 0]
            have hN2_ne : N₂ ≠ 0 := by
              intro h0; subst h0; simp [seqEpoch] at ht2; linarith [hv'.2.1 0]
            obtain ⟨N₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN2_ne
            let st' := (mergeStep st).2
            have hst' : st' =
                (fun k ↦ if k = 0 then ((st.1 0).1 - (st.2 0).1, (st.1 0).2) else st.1 k,
                 fun k ↦ st.2 (k + 1)) := by
              simp [st', mergeStep_def, h12]
            have ht1' : t - (st.2 0).1 < seqEpoch st'.1 N₁ := by
              rw [hst']
              obtain ⟨N₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN1_ne
              have he1 : seqEpoch
                  (fun k ↦ if k = 0 then ((st.1 0).1 - (st.2 0).1, (st.1 0).2) else st.1 k)
                  (N₁' + 1) = seqEpoch st.1 (N₁' + 1) - (st.2 0).1 := by
                simp only [seqEpoch, Finset.sum_range_succ', ↓reduceIte, Nat.add_eq_zero_iff,
                  one_ne_zero, and_false]
                ring
              linarith
            have ht2' : t - (st.2 0).1 < seqEpoch st'.2 N₂' := by
              rw [hst']
              have he2 : seqEpoch (fun k ↦ st.2 (k + 1)) N₂' =
                  seqEpoch st.2 (N₂' + 1) - (st.2 0).1 := by
                simp [seqEpoch, Finset.sum_range_succ']
              linarith
            have hrec := ih st' (t - (st.2 0).1) N₁ N₂' (validPair_mergeStep hv')
              (by omega) ht1' ht2'
            linarith
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop.mp hv.2.2.1 (b + 1)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (Filter.tendsto_atTop.mp hv.2.2.2.1 (b + 1)).exists_forall_of_atTop
  rw [Filter.eventually_atTop]
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  have hlt := hbound (N₁ + N₂) st b N₁ N₂ hv rfl
    (by linarith [hN₁ N₁ le_rfl]) (by linarith [hN₂ N₂ le_rfl])
  exact hlt.le.trans ((seqEpoch_strictMono (validPair_mergeSeq_pos hv)).monotone hn)

/-- Pathwise additivity of compound Poisson jump sums under `mergeSeq` for valid pairs. -/
lemma seqCompoundSum_mergeSeq {st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)} (hv : ValidPair st)
    (t : ℝ) :
    seqCompoundSum (mergeSeq st) t = seqCompoundSum st.1 t + seqCompoundSum st.2 t := by
  suffices h : ∀ (N : ℕ) (st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) (t : ℝ),
      ValidPair st → seqCount (mergeSeq st) t = N →
      seqCompoundSum (mergeSeq st) t = seqCompoundSum st.1 t + seqCompoundSum st.2 t from
    h (seqCount (mergeSeq st) t) st t hv rfl
  intro N
  induction N with
  | zero =>
      intro st t hv' hN0
      have ht_lt : t < (mergeSeq st 0).1 := by
        by_contra! hle
        have hmem : 1 ∈ {n : ℕ | seqEpoch (mergeSeq st) n ≤ t} := by
          simpa [seqEpoch] using hle
        have hle1 : 1 ≤ seqCount (mergeSeq st) t :=
          le_csSup (bddAbove_seqEpoch_le (validPair_mergeSeq_tendsto hv') t) hmem
        omega
      have h0_min : (mergeSeq st 0).1 = min (st.1 0).1 (st.2 0).1 := by
        simp only [mergeSeq_def, mergeIter_zero, mergeStep_def]
        split_ifs with h12
        · exact (min_eq_left h12).symm
        · exact (min_eq_right (le_of_not_ge h12)).symm
      rw [h0_min, lt_min_iff] at ht_lt
      have hc1 : seqCount st.1 t = 0 := seqCount_eq_zero_of_lt hv'.1 ht_lt.1
      have hc2 : seqCount st.2 t = 0 := seqCount_eq_zero_of_lt hv'.2.1 ht_lt.2
      simp [seqCompoundSum, hN0, hc1, hc2]
  | succ N ih =>
      intro st t hv' hNsucc
      have ht_ge : (mergeSeq st 0).1 ≤ t := by
        by_contra! hlt
        have := seqCount_eq_zero_of_lt (validPair_mergeSeq_pos hv') hlt
        omega
      have hshift_m : seqCount (mergeSeq st) t =
          seqCount (mergeSeq (mergeStep st).2) (t - (mergeSeq st 0).1) + 1 :=
        seqCount_shift (validPair_mergeSeq_pos hv') (validPair_mergeSeq_tendsto hv') ht_ge
      have hN' : seqCount (mergeSeq (mergeStep st).2) (t - (mergeSeq st 0).1) = N := by omega
      have hne0 : (st.1 0).1 ≠ (st.2 0).1 := by
        have h := hv'.2.2.2.2 1 1 le_rfl le_rfl
        simpa [seqEpoch] using h
      by_cases h12 : (st.1 0).1 ≤ (st.2 0).1
      · have hlt12 : (st.1 0).1 < (st.2 0).1 := lt_of_le_of_ne h12 hne0
        have h0_eq : mergeSeq st 0 = st.1 0 := by
          simp [mergeSeq_def, mergeIter_zero, mergeStep_def, h12]
        rw [h0_eq] at ht_ge hN'
        let st' := (mergeStep st).2
        have hst' : st' = (fun k ↦ st.1 (k + 1),
            fun k ↦ if k = 0 then ((st.2 0).1 - (st.1 0).1, (st.2 0).2) else st.2 k) := by
          simp [st', mergeStep_def, h12]
        have hrec := ih st' (t - (st.1 0).1) (validPair_mergeStep hv') hN'
        have hc1_shift : seqCount st.1 t = seqCount st'.1 (t - (st.1 0).1) + 1 := by
          rw [hst']; exact seqCount_shift hv'.1 hv'.2.2.1 ht_ge
        have hc2_shift : seqCount st.2 t = seqCount st'.2 (t - (st.1 0).1) := by
          rw [hst']; exact seqCount_head_sub hv'.2.1 (hv'.1 0) hlt12 t
        have hsum_m : seqCompoundSum (mergeSeq st) t =
            (st.1 0).2 + seqCompoundSum (mergeSeq st') (t - (st.1 0).1) := by
          rw [seqCompoundSum, seqCompoundSum, hNsucc, ← hN', Finset.sum_range_succ']
          simp only [mergeSeq_def, mergeIter_zero, mergeIter_succ, st', add_comm]
          exact congrArg
            (· + ∑ k ∈ Finset.range (seqCount (mergeSeq (mergeStep st).2) (t - (st.1 0).1)),
              (mergeIter k (mergeStep st).2).1.2)
            (congrArg Prod.snd h0_eq)
        have hsum_1 : seqCompoundSum st.1 t =
            (st.1 0).2 + seqCompoundSum st'.1 (t - (st.1 0).1) := by
          rw [seqCompoundSum, seqCompoundSum, hc1_shift, Finset.sum_range_succ']
          simp only [hst', add_comm]
        have hsum_2 : seqCompoundSum st.2 t = seqCompoundSum st'.2 (t - (st.1 0).1) := by
          simp only [seqCompoundSum, hc2_shift]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          cases k <;> simp [hst']
        linarith
      · have hlt21 : (st.2 0).1 < (st.1 0).1 := lt_of_not_ge h12
        have h0_eq : mergeSeq st 0 = st.2 0 := by
          simp [mergeSeq_def, mergeIter_zero, mergeStep_def, h12]
        rw [h0_eq] at ht_ge hN'
        let st' := (mergeStep st).2
        have hst' : st' = (fun k ↦ if k = 0 then ((st.1 0).1 - (st.2 0).1, (st.1 0).2) else st.1 k,
            fun k ↦ st.2 (k + 1)) := by
          simp [st', mergeStep_def, h12]
        have hrec := ih st' (t - (st.2 0).1) (validPair_mergeStep hv') hN'
        have hc1_shift : seqCount st.1 t = seqCount st'.1 (t - (st.2 0).1) := by
          rw [hst']; exact seqCount_head_sub hv'.1 (hv'.2.1 0) hlt21 t
        have hc2_shift : seqCount st.2 t = seqCount st'.2 (t - (st.2 0).1) + 1 := by
          rw [hst']; exact seqCount_shift hv'.2.1 hv'.2.2.2.1 ht_ge
        have hsum_m : seqCompoundSum (mergeSeq st) t =
            (st.2 0).2 + seqCompoundSum (mergeSeq st') (t - (st.2 0).1) := by
          rw [seqCompoundSum, seqCompoundSum, hNsucc, ← hN', Finset.sum_range_succ']
          simp only [mergeSeq_def, mergeIter_zero, mergeIter_succ, st', add_comm]
          exact congrArg
            (· + ∑ k ∈ Finset.range (seqCount (mergeSeq (mergeStep st).2) (t - (st.2 0).1)),
              (mergeIter k (mergeStep st).2).1.2)
            (congrArg Prod.snd h0_eq)
        have hsum_1 : seqCompoundSum st.1 t = seqCompoundSum st'.1 (t - (st.2 0).1) := by
          simp only [seqCompoundSum, hc1_shift]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          cases k <;> simp [hst']
        have hsum_2 : seqCompoundSum st.2 t =
            (st.2 0).2 + seqCompoundSum st'.2 (t - (st.2 0).1) := by
          rw [seqCompoundSum, seqCompoundSum, hc2_shift, Finset.sum_range_succ']
          simp only [hst', add_comm]
        linarith

/-- Almost-sure regularity of a pair of independent exponential-arrival renewal sequences. -/
lemma ae_validPair_stepMeasure {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (μU : Measure ℝ) [IsProbabilityMeasure μU] :
    ∀ᵐ st ∂((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)), ValidPair st := by
  let _ : IsProbabilityMeasure (expMeasure lam₁) := isProbabilityMeasure_expMeasure hlam₁
  let _ : IsProbabilityMeasure (expMeasure lam₂) := isProbabilityMeasure_expMeasure hlam₂
  let _ := isProbabilityMeasure_stepMeasure hlam₁ μU
  let _ := isProbabilityMeasure_stepMeasure hlam₂ μU
  have hae_pos_single : ∀ {lam : ℝ}, 0 < lam →
      ∀ᵐ z ∂stepMeasure lam μU, ∀ k : ℕ, 0 < (z k).1 := by
    intro lam hlam
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    rw [stepMeasure_def, ae_all_iff]
    intro k
    have hmp := measurePreserving_fst.comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (expMeasure lam).prod μU) k)
    exact hmp.hasLaw.ae_iff measurableSet_Ioi.mem |>.mpr (TauCeti.Probability.ae_pos_expMeasure lam)
  have hae_top_single : ∀ {lam : ℝ}, 0 < lam →
      ∀ᵐ z ∂stepMeasure lam μU, Tendsto (seqEpoch z) atTop atTop := by
    intro lam hlam
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    let μStep := Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod μU
    let Y : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k z ↦ (z k).1
    have hint_exp : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hlam 1
    have hY0_int : Integrable (Y 0) μStep := by
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (expMeasure lam).prod μU) 0
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦ p.1) ((expMeasure lam).prod μU) :=
        hint_exp.comp_fst (ν := μU)
      exact (hmp.integrable_comp hprod_int.aestronglyMeasurable).mpr hprod_int
    have hY_indep : ∀ i j, i ≠ j → IndepFun (Y i) (Y j) μStep := fun i j hij ↦
      (iIndepFun_infinitePi (fun _ ↦ measurable_fst)).indepFun hij
    have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) μStep μStep := fun k ↦
      (measurePreserving_fst.comp
        (measurePreserving_eval_infinitePi
          (fun _ : ℕ ↦ (expMeasure lam).prod μU) k)).hasLaw.identDistrib
      (measurePreserving_fst.comp
        (measurePreserving_eval_infinitePi
          (fun _ : ℕ ↦ (expMeasure lam).prod μU) 0)).hasLaw
    have hmean : ∫ z, Y 0 z ∂μStep = lam⁻¹ := by
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (expMeasure lam).prod μU) 0
      have hprod_meas :
          AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1) (μStep.map (Function.eval 0)) := by
        rw [hmp.map_eq]; exact measurable_fst.aestronglyMeasurable
      calc ∫ z, Y 0 z ∂μStep
          = ∫ y, y.1 ∂(μStep.map (Function.eval 0)) :=
              (integral_map hmp.measurable.aemeasurable hprod_meas).symm
        _ = ∫ y, y.1 ∂((expMeasure lam).prod μU) := by rw [hmp.map_eq]
        _ = ∫ x, x ∂expMeasure lam := by
              rw [integral_prod _ (hint_exp.comp_fst (ν := μU))]; simp
        _ = lam⁻¹ := TauCeti.Probability.integral_id_expMeasure hlam
    have hsl := strong_law_ae_real Y hY0_int hY_indep hY_ident
    rw [stepMeasure_def]
    filter_upwards [hsl] with z hlim
    have hsum_eq : ∀ n : ℕ, ∑ i ∈ Finset.range n, Y i z = seqEpoch z n := fun _ ↦ rfl
    simp_rw [hsum_eq, hmean] at hlim
    exact (hlim.pos_mul_atTop (inv_pos.mpr hlam) tendsto_natCast_atTop_atTop).congr'
      (by filter_upwards [eventually_ne_atTop 0] with n hn
          exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn))
  have hae_disj : ∀ᵐ st ∂((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)),
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → seqEpoch st.1 n ≠ seqEpoch st.2 m := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro m
    rw [ae_iff]
    by_cases hnm : 1 ≤ n ∧ 1 ≤ m
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hset_eq : {st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) |
          ¬(1 ≤ n' + 1 → 1 ≤ m → seqEpoch st.1 (n' + 1) ≠ seqEpoch st.2 m)} =
          {st | seqEpoch st.1 (n' + 1) = seqEpoch st.2 m} := by
        ext st; simp [hnm.2]
      rw [hset_eq]
      have hm_set : MeasurableSet {st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) |
          seqEpoch st.1 (n' + 1) = seqEpoch st.2 m} :=
        measurableSet_eq_fun
          ((Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).fst).comp measurable_fst)
          ((Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).fst).comp measurable_snd)
      rw [Measure.prod_apply_symm hm_set]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hm_set) |>.mpr ?_
      refine ae_of_all _ fun z₂ ↦ ?_
      have hpre_z₂ : (fun z₁ ↦ (z₁, z₂)) ⁻¹' {st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) |
          seqEpoch st.1 (n' + 1) = seqEpoch st.2 m} =
          {z₁ : ℕ → ℝ × ℝ | seqEpoch z₁ (n' + 1) = seqEpoch z₂ m} := by
        ext z₁
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      simp_rw [hpre_z₂]
      let I : Finset ℕ := Finset.range (n' + 1)
      let π₁ : Measure (I → ℝ × ℝ) := Measure.pi fun _ : I ↦ (expMeasure lam₁).prod μU
      have hres_map : (stepMeasure lam₁ μU).map I.restrict = π₁ := by
        rw [stepMeasure_def]
        exact Measure.infinitePi_map_restrict (fun _ : ℕ ↦ (expMeasure lam₁).prod μU)
      have hbase : iIndepFun (fun i (g : I → ℝ × ℝ) ↦ g i) π₁ :=
        iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      let i₀ : I := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n')⟩
      have hdisj : Disjoint ({i₀} : Finset I) (Finset.univ.erase i₀) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ Finset.univ)
      have hind_set :=
        hbase.indepFun_finset ({i₀}) (Finset.univ.erase i₀) hdisj (fun i ↦ measurable_pi_apply i)
      let f₀ : (I → ℝ × ℝ) → ℝ := fun g ↦ (g i₀).1
      let f_tail : (I → ℝ × ℝ) → ℝ := fun g ↦ ∑ i ∈ Finset.univ.erase i₀, (g i).1
      have hf₀ : Measurable f₀ := (measurable_pi_apply i₀).fst
      have hf_tail : Measurable f_tail :=
        Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).fst
      let J_tail : Finset I := Finset.univ.erase i₀
      have hftail_eq : f_tail =
          (fun g : J_tail → ℝ × ℝ ↦ ∑ x : J_tail, (g x).1) ∘
            (fun g (x : J_tail) ↦ g x.1) := by
        ext g
        dsimp only [Function.comp_apply, f_tail, J_tail]
        exact (Finset.sum_attach (Finset.univ.erase i₀) (fun i ↦ (g i).1)).symm
      have hind_pair : IndepFun f₀ f_tail π₁ := by
        rw [hftail_eq]
        exact hind_set.comp ((measurable_pi_apply ⟨i₀, Finset.mem_singleton_self i₀⟩).fst)
          (Finset.measurable_sum _ fun x _ ↦ (measurable_pi_apply x).fst)
      have hmap_f₀ : π₁.map f₀ = expMeasure lam₁ := by
        have hcomp0 : f₀ = Prod.fst ∘ (fun g : I → ℝ × ℝ ↦ g i₀) := rfl
        rw [hcomp0, ← Measure.map_map measurable_fst (measurable_pi_apply i₀),
          (measurePreserving_eval _ i₀).map_eq, Measure.map_fst_prod, measure_univ, one_smul]
      let addSet : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 = seqEpoch z₂ m}
      have hm_add : MeasurableSet addSet :=
        measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
      have hsum_I : ∀ g : I → ℝ × ℝ, ∑ i : I, (g i).1 = f₀ g + f_tail g := fun g ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun i : I ↦ (g i).1) (Finset.mem_univ i₀)]
      have hset_pre : {z₁ : ℕ → ℝ × ℝ | seqEpoch z₁ (n' + 1) = seqEpoch z₂ m} =
          I.restrict ⁻¹' ((fun g : I → ℝ × ℝ ↦ (f₀ g, f_tail g)) ⁻¹' addSet) := by
        ext z₁
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, addSet, seqEpoch, I,
          ← Finset.sum_attach (Finset.range (n' + 1)) (fun k ↦ (z₁ k).1)]
        change ∑ i : I, (I.restrict z₁ i).1 = seqEpoch z₂ m ↔
          f₀ (I.restrict z₁) + f_tail (I.restrict z₁) = seqEpoch z₂ m
        rw [hsum_I]
      rw [hset_pre, ← Measure.map_apply I.measurable_restrict ((hf₀.prodMk hf_tail) hm_add),
        hres_map, ← Measure.map_apply (hf₀.prodMk hf_tail) hm_add,
        (indepFun_iff_map_prod_eq_prod_map_map hf₀.aemeasurable hf_tail.aemeasurable).mp hind_pair,
        hmap_f₀, Measure.prod_apply_symm hm_add]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hm_add) |>.mpr ?_
      refine ae_of_all _ fun y ↦ ?_
      have hfib : (fun x : ℝ ↦ (x, y)) ⁻¹' addSet = {seqEpoch z₂ m - y} := by
        ext x
        simp only [Set.mem_preimage, addSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor <;> intro h <;> linarith
      simp only [hfib, measure_singleton, Pi.zero_apply]
    · have hemp : {st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) |
          ¬(1 ≤ n → 1 ≤ m → seqEpoch st.1 n ≠ seqEpoch st.2 m)} = ∅ := by
        ext st
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
        rintro ⟨hn1, hm1, _⟩
        exact hnm ⟨hn1, hm1⟩
      rw [hemp, measure_empty]
  have hae_pos₁ : ∀ᵐ st ∂((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)),
      ∀ k : ℕ, 0 < (st.1 k).1 := by
    refine ae_of_ae_map (p := fun z : ℕ → ℝ × ℝ ↦ ∀ k : ℕ, 0 < (z k).1)
      measurable_fst.aemeasurable ?_
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact hae_pos_single hlam₁
  have hae_pos₂ : ∀ᵐ st ∂((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)),
      ∀ k : ℕ, 0 < (st.2 k).1 := by
    refine ae_of_ae_map (p := fun z : ℕ → ℝ × ℝ ↦ ∀ k : ℕ, 0 < (z k).1)
      measurable_snd.aemeasurable ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact hae_pos_single hlam₂
  have hae_top₁ : ∀ᵐ st ∂((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)),
      Tendsto (seqEpoch st.1) atTop atTop := by
    refine ae_of_ae_map (p := fun z : ℕ → ℝ × ℝ ↦ Tendsto (seqEpoch z) atTop atTop)
      measurable_fst.aemeasurable ?_
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact hae_top_single hlam₁
  have hae_top₂ : ∀ᵐ st ∂((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)),
      Tendsto (seqEpoch st.2) atTop atTop := by
    refine ae_of_ae_map (p := fun z : ℕ → ℝ × ℝ ↦ Tendsto (seqEpoch z) atTop atTop)
      measurable_snd.aemeasurable ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact hae_top_single hlam₂
  filter_upwards [hae_pos₁, hae_pos₂, hae_top₁, hae_top₂, hae_disj] with st h1 h2 ht1 ht2 hd
  exact ⟨h1, h2, ht1, ht2, hd⟩

/-- Rescaled jump-claim sequence `(ΔT_{j,k}, (r^Q / μ_j) X_{j,k})_{k ∈ ℕ}` for object `j`. -/
def scaledObjectSeq (params : RiskParams) (rQ : ℝ) (ω : RiskOmega params.d)
    (j : Fin params.d) (k : ℕ) : ℝ × ℝ :=
  ((ω j k).1, (rQ / params.mu j) * (ω j k).2)

theorem scaledObjectSeq_def (params : RiskParams) (rQ : ℝ) (ω : RiskOmega params.d)
    (j : Fin params.d) (k : ℕ) :
    scaledObjectSeq params rQ ω j k = ((ω j k).1, (rQ / params.mu j) * (ω j k).2) := rfl

@[fun_prop]
lemma measurable_scaledObjectSeq (params : RiskParams) (rQ : ℝ) (j : Fin params.d) :
    Measurable fun ω : RiskOmega params.d ↦ scaledObjectSeq params rQ ω j :=
  measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_apply k).comp (measurable_pi_apply j)).fst.prodMk
      (((measurable_pi_apply k).comp (measurable_pi_apply j)).snd.const_mul _)

lemma map_scaledObjectSeq_eq (params : RiskParams) {rQ : ℝ} (hrQ : 0 < rQ)
    (j : Fin params.d) :
    (riskProcessMeasure params).map (fun ω ↦ scaledObjectSeq params rQ ω j) =
      stepMeasure params.lam (expMeasure rQ⁻¹) := by
  let _ : ∀ i : Fin params.d, IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦
        (expMeasure params.lam).prod (expMeasure (params.mu i)⁻¹)) := fun i ↦ by
    let _ := isProbabilityMeasure_expMeasure params.hlam
    let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr (params.hmu i))
    infer_instance
  let _ : IsProbabilityMeasure (expMeasure params.lam) :=
    isProbabilityMeasure_expMeasure params.hlam
  let _ : IsProbabilityMeasure (expMeasure (params.mu j)⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr (params.hmu j))
  let _ : IsProbabilityMeasure (expMeasure rQ⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hrQ)
  let scale : ℝ × ℝ → ℝ × ℝ := Prod.map id (fun x ↦ (rQ / params.mu j) * x)
  have hscale_meas : Measurable scale := measurable_id.prodMap (measurable_const_mul _)
  have hcomp : (fun ω : RiskOmega params.d ↦ scaledObjectSeq params rQ ω j) =
      (fun z : ℕ → ℝ × ℝ ↦ fun k ↦ scale (z k)) ∘ (fun ω ↦ ω j) := rfl
  have hmap_comp :
      (riskProcessMeasure params).map
        ((fun z : ℕ → ℝ × ℝ ↦ fun k ↦ scale (z k)) ∘ (fun ω : RiskOmega params.d ↦ ω j)) =
      ((riskProcessMeasure params).map (fun ω : RiskOmega params.d ↦ ω j)).map
        (fun z : ℕ → ℝ × ℝ ↦ fun k ↦ scale (z k)) :=
    (Measure.map_map (measurable_pi_iff.mpr fun k ↦ hscale_meas.comp (measurable_pi_apply k))
      (measurable_pi_apply j)).symm
  rw [stepMeasure_def, hcomp, hmap_comp, riskProcessMeasure_def,
    (measurePreserving_eval _ j).map_eq,
    Measure.infinitePi_map_pi _ (f := fun _ ↦ scale) (fun _ ↦ hscale_meas)]
  congr 1
  funext _
  have hsc : 0 < rQ / params.mu j := div_pos hrQ (params.hmu j)
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_mul _), Measure.map_id,
    TauCeti.Probability.expMeasure_map_const_mul hsc,
    div_div_eq_mul_div, inv_mul_cancel₀ (params.hmu j).ne', one_div]

/-- Finite-set compound Poisson superposition: for any nonempty `S : Finset (Fin params.d)` and
`0 < rQ`, the sum of rescaled compound jump processes
`∑ j ∈ S, seqCompoundSum (scaledObjectSeq params rQ ω j)` has the exact law of a single compound
Poisson jump process of rate `|S| * λ` and exponential jump size `expMeasure rQ⁻¹`. -/
lemma exists_finset_merge (params : RiskParams) {rQ : ℝ} (hrQ : 0 < rQ)
    (S : Finset (Fin params.d)) (hS : S.Nonempty) :
    ∃ (mergeS : (Fin params.d → ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ)),
      Measurable mergeS ∧
      (∀ z₁ z₂ : Fin params.d → ℕ → ℝ × ℝ, (∀ j ∈ S, z₁ j = z₂ j) → mergeS z₁ = mergeS z₂) ∧
      (riskProcessMeasure params).map (fun ω ↦ mergeS (scaledObjectSeq params rQ ω)) =
        stepMeasure ((S.card : ℝ) * params.lam) (expMeasure rQ⁻¹) ∧
      ∀ᵐ ω ∂riskProcessMeasure params, ∀ t : ℝ,
        ∑ j ∈ S, seqCompoundSum (scaledObjectSeq params rQ ω j) t =
          seqCompoundSum (mergeS (scaledObjectSeq params rQ ω)) t := by
  let _ : IsProbabilityMeasure (expMeasure rQ⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hrQ)
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
      refine ⟨fun z ↦ z a, measurable_pi_apply a, fun z₁ z₂ h ↦ h a (Finset.mem_singleton_self a),
        ?_, ae_of_all _ fun _ _ ↦ by simp⟩
      simpa using map_scaledObjectSeq_eq params hrQ a
  | cons a S' ha hS' ih =>
      obtain ⟨merge', hmerge'_meas, hmerge'_dep, hmerge'_law, hmerge'_ae⟩ := ih
      let mergeS : (Fin params.d → ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ) :=
        fun z ↦ mergeSeq (z a, merge' z)
      have hmergeS_meas : Measurable mergeS :=
        measurable_mergeSeq.comp ((measurable_pi_apply a).prodMk hmerge'_meas)
      have hmergeS_dep : ∀ z₁ z₂ : Fin params.d → ℕ → ℝ × ℝ,
          (∀ j ∈ Finset.cons a S' ha, z₁ j = z₂ j) → mergeS z₁ = mergeS z₂ := by
        intro z₁ z₂ h
        dsimp only [mergeS]
        rw [h a (Finset.mem_cons_self a S'),
          hmerge'_dep z₁ z₂ fun j hj ↦ h j (Finset.mem_cons_of_mem hj)]
      have hindep_coord : iIndepFun (fun j (ω : RiskOmega params.d) ↦ scaledObjectSeq params rQ ω j)
          (riskProcessMeasure params) := by
        let _ : ∀ i : Fin params.d, IsProbabilityMeasure
            (Measure.infinitePi fun _ : ℕ ↦
              (expMeasure params.lam).prod (expMeasure (params.mu i)⁻¹)) := fun i ↦ by
          let _ := isProbabilityMeasure_expMeasure params.hlam
          let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr (params.hmu i))
          infer_instance
        have hbase : iIndepFun (fun (j : Fin params.d) (ω : RiskOmega params.d) ↦ ω j)
            (riskProcessMeasure params) := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
        exact hbase.comp
          (fun j (z : ℕ → ℝ × ℝ) k ↦ ((z k).1, (rQ / params.mu j) * (z k).2))
          (fun j ↦ measurable_pi_iff.mpr fun k ↦
            (measurable_pi_apply k).fst.prodMk ((measurable_pi_apply k).snd.const_mul _))
      have ha_not_mem : a ∉ S' := ha
      let resS' : (Fin params.d → ℕ → ℝ × ℝ) → (S' → ℕ → ℝ × ℝ) := fun z j ↦ z j.1
      have hfactor : ∀ z : Fin params.d → ℕ → ℝ × ℝ,
          merge' z = merge' (fun j : Fin params.d ↦
            if hj : j ∈ S' then resS' z ⟨j, hj⟩ else fun _ ↦ (0, 0)) := by
        intro z
        exact hmerge'_dep z _ fun j hj ↦ by simp [resS', hj]
      have hindep_pair : IndepFun (fun ω ↦ scaledObjectSeq params rQ ω a)
          (fun ω ↦ merge' (scaledObjectSeq params rQ ω)) (riskProcessMeasure params) := by
        have hdisj : Disjoint ({a} : Finset (Fin params.d)) S' :=
          Finset.disjoint_singleton_left.mpr ha_not_mem
        have hsub := hindep_coord.indepFun_finset ({a}) S' hdisj
          (fun j ↦ measurable_scaledObjectSeq params rQ j)
        have hphi1 : Measurable (fun f : ({a} : Finset (Fin params.d)) → ℕ → ℝ × ℝ ↦
            f ⟨a, Finset.mem_singleton_self a⟩) := measurable_pi_apply _
        have hphi2 : Measurable (fun y : S' → ℕ → ℝ × ℝ ↦
            merge' (fun j : Fin params.d ↦ if hj : j ∈ S' then y ⟨j, hj⟩ else fun _ ↦ (0, 0))) := by
          refine hmerge'_meas.comp (measurable_pi_iff.mpr fun j ↦ ?_)
          by_cases hj : j ∈ S'
          · simp only [hj, ↓reduceDIte]; exact measurable_pi_apply _
          · simp only [hj, ↓reduceDIte]; exact measurable_const
        have hcomp_eq : (fun ω : RiskOmega params.d ↦ merge' (scaledObjectSeq params rQ ω)) =
            (fun y : S' → ℕ → ℝ × ℝ ↦
              merge' (fun j : Fin params.d ↦ if hj : j ∈ S' then y ⟨j, hj⟩ else fun _ ↦ (0, 0))) ∘
              (fun ω (j : S') ↦ scaledObjectSeq params rQ ω j.1) := by
          funext ω
          exact hfactor (scaledObjectSeq params rQ ω)
        rw [hcomp_eq]
        exact hsub.comp hphi1 hphi2
      let g : RiskOmega params.d → ℕ → ℝ × ℝ := fun ω ↦ merge' (scaledObjectSeq params rQ ω)
      have hg_meas : Measurable g :=
        hmerge'_meas.comp (measurable_pi_iff.mpr (measurable_scaledObjectSeq params rQ))
      have hjoint_law :
          (riskProcessMeasure params).map (fun ω ↦ (scaledObjectSeq params rQ ω a, g ω)) =
          (stepMeasure params.lam (expMeasure rQ⁻¹)).prod
            (stepMeasure ((S'.card : ℝ) * params.lam) (expMeasure rQ⁻¹)) := by
        rw [indepFun_iff_map_prod_eq_prod_map_map
          (measurable_scaledObjectSeq params rQ a).aemeasurable hg_meas.aemeasurable |>.mp
          hindep_pair,
          map_scaledObjectSeq_eq params hrQ a, hmerge'_law]
      have hlam_S' : 0 < (S'.card : ℝ) * params.lam :=
        mul_pos (Nat.cast_pos.mpr hS'.card_pos) params.hlam
      refine ⟨mergeS, hmergeS_meas, hmergeS_dep, ?_, ?_⟩
      · have hcomp_m : (fun ω ↦ mergeS (scaledObjectSeq params rQ ω)) =
            mergeSeq ∘ (fun ω ↦ (scaledObjectSeq params rQ ω a, g ω)) := rfl
        rw [hcomp_m, ← Measure.map_map measurable_mergeSeq
              ((measurable_scaledObjectSeq params rQ a).prodMk hg_meas),
            hjoint_law, map_mergeSeq_eq params.hlam hlam_S' (expMeasure rQ⁻¹)]
        congr 1
        simp only [Finset.card_cons, Nat.cast_add, Nat.cast_one]
        ring
      · have hae_vp := ae_of_ae_map
          ((measurable_scaledObjectSeq params rQ a).prodMk hg_meas).aemeasurable
          (hjoint_law.symm ▸ ae_validPair_stepMeasure params.hlam hlam_S' (expMeasure rQ⁻¹))
        filter_upwards [hmerge'_ae, hae_vp] with ω hsum' hvp t
        rw [Finset.sum_cons, hsum' t]
        exact (seqCompoundSum_mergeSeq hvp t).symm

end PathwiseSuperposition

end Papers.arxiv_2104_05041
