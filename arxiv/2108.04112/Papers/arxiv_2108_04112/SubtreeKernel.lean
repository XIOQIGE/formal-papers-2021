module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.BFSTraceLaw

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Greedy One-Step Subtree Kernel and Conditional Coupling Outcomes

This module develops backward BFS reachability probabilities `bfsReachProb` on `BFSSeqState d` and
constructs the deterministic greedy descending-peel step policy `greedyProbeChoice` coupling the
configuration-model stub queue to the critical-thinned lazy branching walk from `BFSTraceLaw`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_04112.bfsReachProb`: backward BFS reach probability on `BFSSeqState d`.
- `Papers.arxiv_2108_04112.greedyProbeChoice`: greedy descending-peel step policy depending only
  on the probe state and `σ h'`.
- `Papers.arxiv_2108_04112.greedyProbeChoice_le`,
  `Papers.arxiv_2108_04112.greedyProbeChoice_congr`,
  `Papers.arxiv_2108_04112.greedyProbeChoice_hcoup`: unconditional deterministic safety and
  coupling invariants for `runSubtreeProbe_spec`.
- `Papers.arxiv_2108_04112.measureReal_greedy_outcomes`: one-step conditional fiber coupling lower
  bounds for all positive `(k_val, δ)` outcomes and the `(0, 0)` termination outcome.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Backward BFS Reach Probability and Non-Root Invariance -/

section BFSReachProb

/-- Predicate asserting that all words currently queued in `bfs` are non-empty. -/
def bfsNonRoot {d : ℕ} (bfs : BFSSeqState d) : Prop :=
  (∀ p ∈ bfs.q_cur, p.1 ≠ []) ∧ (∀ p ∈ bfs.q_next, p.1 ≠ [])

theorem bfsNonRoot_def {d : ℕ} (bfs : BFSSeqState d) :
    bfsNonRoot bfs = ((∀ p ∈ bfs.q_cur, p.1 ≠ []) ∧ (∀ p ∈ bfs.q_next, p.1 ≠ [])) := by rfl

theorem bfsNonRoot_rolloverGen {d : ℕ} {bfs : BFSSeqState d} (h : bfsNonRoot bfs) :
    bfsNonRoot bfs.rolloverGen := by
  rw [BFSSeqState.rolloverGen_def]
  split_ifs
  · exact ⟨h.2, fun _ hm ↦ by simp at hm⟩
  · exact h

theorem bfsNonRoot_bfsStep {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ))
    {bfs : BFSSeqState d} (h : bfsNonRoot bfs) :
    bfsNonRoot (bfsStep T_2 v kδ bfs) := by
  rw [bfsStep_def]
  split_ifs
  · exact h
  · have hr := bfsNonRoot_rolloverGen h
    rw [bfsPopStep_def]
    cases hq : bfs.rolloverGen.q_cur with
    | nil => exact hr
    | cons p rest =>
      refine ⟨fun q hq' ↦ hr.1 q (hq ▸ List.mem_cons_of_mem _ hq'), fun q hq' ↦ ?_⟩
      rcases List.mem_append.mp hq' with h_old | h_new
      · exact hr.2 q h_old
      · simp only [List.mem_map] at h_new
        rcases h_new with ⟨j, _, rfl⟩
        simp

private lemma bfsStep_init_eq {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ)) :
    bfsStep T_2 v kδ (BFSSeqState.init d) =
      ⟨[], (List.range kδ.1).map fun j ↦ ([j], 0), 0, false⟩ := by
  have hnot : (BFSSeqState.init d).done T_2 = false := by
    simp [BFSSeqState.done_def, BFSSeqState.init_def]
  have hroll : (BFSSeqState.init d).rolloverGen = BFSSeqState.init d := by
    rw [BFSSeqState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ by
      have h1 := h.1; simp [BFSSeqState.init_def] at h1]
  rw [bfsStep_def, ite_eq_right_iff.mpr (by simp [hnot]), hroll, bfsPopStep_def,
    BFSSeqState.init_def]
  simp

theorem bfsNonRoot_step_init {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ)) :
    bfsNonRoot (bfsStep T_2 v kδ (BFSSeqState.init d)) := by
  rw [bfsStep_init_eq]
  refine ⟨fun _ hm ↦ by simp at hm, fun q hm ↦ ?_⟩
  simp only [List.mem_map] at hm
  rcases hm with ⟨j, _, rfl⟩
  simp

theorem bfsStep_init_eq_of_ge_one {d : ℕ} {T_2 : ℕ} (_hT2 : 1 ≤ T_2)
    (v₁ v₂ : Fin d → ℤ) (k₀ : ℕ) (δ₁ δ₂ : Fin d → ℤ) :
    bfsStep T_2 v₁ (k₀, δ₁) (BFSSeqState.init d) =
      bfsStep T_2 v₂ (k₀, δ₂) (BFSSeqState.init d) := by
  rw [bfsStep_init_eq, bfsStep_init_eq]

theorem bfsStep_zero_eq_of_bfsNonRoot {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    {bfs : BFSSeqState d} (hnon : bfsNonRoot bfs) (δ : Fin d → ℤ) :
    bfsStep T_2 v (0, δ) bfs = bfsStep T_2 v (0, 0) bfs := by
  rw [bfsStep_def, bfsStep_def]
  split_ifs with hd
  · rfl
  · have hr := bfsNonRoot_rolloverGen hnon
    rw [bfsPopStep_def, bfsPopStep_def]
    cases hq : bfs.rolloverGen.q_cur with
    | nil => rfl
    | cons p rest => simp

/-- Exact remaining reachability probability from `bfs : BFSSeqState d` in `rem` steps under
offspring law `ν` truncated to `B_max`. -/
noncomputable def bfsReachProb (d B_max : ℕ) (ν : Measure ℕ) (T_2 : ℕ) (v : Fin d → ℤ) :
    ℕ → BFSSeqState d → ℝ
  | 0, bfs => if bfs.reached then 1 else 0
  | rem + 1, bfs =>
    if bfs.done T_2 then (if bfs.reached then 1 else 0)
    else ∑ kδ ∈ stepAlphabet d B_max,
      stepOutcomeProb d ν kδ * bfsReachProb d B_max ν T_2 v rem (bfsStep T_2 v kδ bfs)

theorem bfsReachProb_zero {d B_max : ℕ} (ν : Measure ℕ) (T_2 : ℕ) (v : Fin d → ℤ)
    (bfs : BFSSeqState d) :
    bfsReachProb d B_max ν T_2 v 0 bfs = if bfs.reached then 1 else 0 := by rfl

theorem bfsReachProb_succ {d B_max : ℕ} (ν : Measure ℕ) (T_2 : ℕ) (v : Fin d → ℤ)
    (rem : ℕ) (bfs : BFSSeqState d) :
    bfsReachProb d B_max ν T_2 v (rem + 1) bfs =
      if bfs.done T_2 then (if bfs.reached then 1 else 0)
      else ∑ kδ ∈ stepAlphabet d B_max,
        stepOutcomeProb d ν kδ * bfsReachProb d B_max ν T_2 v rem (bfsStep T_2 v kδ bfs) := by rfl

theorem bfsReachProb_nonneg {d B_max : ℕ} (ν : Measure ℕ) (T_2 : ℕ) (v : Fin d → ℤ)
    (rem : ℕ) (bfs : BFSSeqState d) : 0 ≤ bfsReachProb d B_max ν T_2 v rem bfs := by
  induction rem generalizing bfs with
  | zero => rw [bfsReachProb_zero]; split_ifs <;> norm_num
  | succ rem ih =>
    rw [bfsReachProb_succ]
    by_cases hd : bfs.done T_2 = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]
      split_ifs <;> norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
      exact Finset.sum_nonneg fun kδ _ ↦ by
        rw [stepOutcomeProb_def]
        exact mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (ih _)

theorem bfsReachProb_le_one {d B_max : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hB : ν (Set.Ioi B_max) = 0) (T_2 : ℕ) (v : Fin d → ℤ)
    (rem : ℕ) (bfs : BFSSeqState d) : bfsReachProb d B_max ν T_2 v rem bfs ≤ 1 := by
  induction rem generalizing bfs with
  | zero => rw [bfsReachProb_zero]; split_ifs <;> norm_num
  | succ rem ih =>
    rw [bfsReachProb_succ]
    by_cases hd : bfs.done T_2 = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]
      split_ifs <;> norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
      calc ∑ kδ ∈ stepAlphabet d B_max,
            stepOutcomeProb d ν kδ * bfsReachProb d B_max ν T_2 v rem (bfsStep T_2 v kδ bfs)
          ≤ ∑ kδ ∈ stepAlphabet d B_max, stepOutcomeProb d ν kδ * 1 :=
            Finset.sum_le_sum fun kδ _ ↦
              mul_le_mul_of_nonneg_left (ih _) (by
                rw [stepOutcomeProb_def]
                exact mul_nonneg measureReal_nonneg measureReal_nonneg)
        _ = 1 := by
            simp_rw [mul_one]
            exact sum_stepAlphabet_stepOutcomeProb d B_max ν hB

theorem bfsReachProb_of_done {d B_max : ℕ} (ν : Measure ℕ) (T_2 : ℕ) (v : Fin d → ℤ)
    (rem : ℕ) {bfs : BFSSeqState d} (hd : bfs.done T_2 = true) :
    bfsReachProb d B_max ν T_2 v rem bfs = if bfs.reached then 1 else 0 := by
  cases rem with
  | zero => rfl
  | succ rem => rw [bfsReachProb_succ, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

theorem bfsReachProb_step_init_zero {d B_max : ℕ} (ν : Measure ℕ) {T_2 : ℕ}
    (v : Fin d → ℤ) (rem : ℕ) (δ : Fin d → ℤ) :
    bfsReachProb d B_max ν T_2 v rem (bfsStep T_2 v (0, δ) (BFSSeqState.init d)) = 0 := by
  rw [bfsStep_init_eq]
  simp only [List.range_zero, List.map_nil]
  rw [bfsReachProb_of_done _ _ _ _ (by simp [BFSSeqState.done_def])]
  simp

private lemma bfsHist_succ_pairwiseDisjoint {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (B_max t : ℕ) :
    (↑(bfsHist T_2 v B_max t) : Set (List (ℕ × (Fin d → ℤ)))).PairwiseDisjoint fun h ↦
      if (bfsAccRun T_2 v h).1.done T_2 then {h ++ [(0, 0)]}
      else (stepAlphabet d B_max).image fun kδ ↦ h ++ [kδ] := by
  intro h₁ hh₁ h₂ hh₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]; intro h h1 h2
  dsimp only at h1 h2
  split_ifs at h1 h2
  · rw [Finset.mem_singleton] at h1 h2
    have heq := List.append_inj (h1.symm.trans h2)
      (by simp [length_of_mem_bfsHist hh₁, length_of_mem_bfsHist hh₂])
    exact hne heq.1
  · rw [Finset.mem_singleton] at h1; rw [Finset.mem_image] at h2
    rcases h2 with ⟨kδ, _, hk2⟩
    have heq := List.append_inj (h1.symm.trans hk2.symm)
      (by simp [length_of_mem_bfsHist hh₁, length_of_mem_bfsHist hh₂])
    exact hne heq.1
  · rw [Finset.mem_image] at h1; rw [Finset.mem_singleton] at h2
    rcases h1 with ⟨kδ, _, hk1⟩
    have heq := List.append_inj (hk1.trans h2)
      (by simp [length_of_mem_bfsHist hh₁, length_of_mem_bfsHist hh₂])
    exact hne heq.1
  · rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨k₁, _, hk1⟩; rcases h2 with ⟨k₂, _, hk2⟩
    have heq := List.append_inj (hk1.trans hk2.symm)
      (by simp [length_of_mem_bfsHist hh₁, length_of_mem_bfsHist hh₂])
    exact hne heq.1

theorem bfsReachProb_init_eq_sum_bfsHistWeight {d B_max : ℕ} (ν : Measure ℕ)
    (T_2 : ℕ) (v : Fin d → ℤ) (L_cap : ℕ) :
    bfsReachProb d B_max ν T_2 v L_cap (BFSSeqState.init d) =
      ∑ h ∈ (bfsHist T_2 v B_max L_cap).filter (fun h ↦ (bfsAccRun T_2 v h).1.reached = true),
        bfsHistWeight d ν T_2 v h := by
  have hgen : ∀ (rem t : ℕ),
      ∑ h ∈ (bfsHist T_2 v B_max (t + rem)).filter
          (fun h ↦ (bfsAccRun T_2 v h).1.reached = true), bfsHistWeight d ν T_2 v h =
        ∑ h ∈ bfsHist T_2 v B_max t,
          bfsHistWeight d ν T_2 v h * bfsReachProb d B_max ν T_2 v rem (bfsAccRun T_2 v h).1 := by
    intro rem
    induction rem with
    | zero =>
      intro t
      rw [Nat.add_zero, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [bfsReachProb_zero]
      split_ifs <;> simp
    | succ rem ih =>
      intro t
      rw [show t + (rem + 1) = (t + 1) + rem by omega, ih (t + 1), bfsHist_succ,
        Finset.sum_biUnion (bfsHist_succ_pairwiseDisjoint T_2 v B_max t)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      split_ifs with hdone
      · rw [Finset.sum_singleton, bfsHistWeight_snoc,
          ite_eq_left_iff.mpr fun hc ↦ absurd hdone hc, bfsAccRun_snoc]
        rcases hacc : bfsAccRun T_2 v h with ⟨bfs, log⟩
        rw [hacc] at hdone
        dsimp only at hdone
        rw [bfsAcc_def, ite_eq_left_iff.mpr fun hc ↦ absurd hdone hc]
        dsimp only
        rw [bfsReachProb_of_done _ _ _ rem hdone, bfsReachProb_of_done _ _ _ (rem + 1) hdone]
      · rw [Finset.sum_image (fun _ _ _ _ heq ↦ (List.cons.inj (List.append_cancel_left heq)).1),
          bfsReachProb_succ, ite_eq_right_iff.mpr fun hc ↦ absurd hc hdone, Finset.mul_sum]
        refine Finset.sum_congr rfl fun kδ _ ↦ ?_
        rw [bfsHistWeight_snoc, ite_eq_right_iff.mpr fun hc ↦ absurd hc hdone, bfsAccRun_snoc]
        rcases hacc : bfsAccRun T_2 v h with ⟨bfs, log⟩
        rw [hacc] at hdone
        dsimp only at hdone
        rw [bfsAcc_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hdone]
        dsimp only
        ring
  have h0 := hgen L_cap 0
  rw [zero_add, bfsHist_zero, Finset.sum_singleton, bfsHistWeight_nil, one_mul,
    bfsAccRun_nil] at h0
  exact h0.symm

theorem bfsReachProb_init_eq_sum {d B_max : ℕ} (ν : Measure ℕ) {T_2 L_cap : ℕ}
    (hT2 : 1 ≤ T_2) (hL : 1 ≤ L_cap) (v : Fin d → ℤ) :
    bfsReachProb d B_max ν T_2 v L_cap (BFSSeqState.init d) =
      ∑ k₀ ∈ Finset.Icc 1 B_max, ν.real {k₀} *
        bfsReachProb d B_max ν T_2 v (L_cap - 1)
          (bfsStep T_2 0 (k₀, 0) (BFSSeqState.init d)) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L_cap ≠ 0)
  rw [Nat.succ_sub_one, bfsReachProb_succ]
  have hnot : (BFSSeqState.init d).done T_2 = false := by
    simp [BFSSeqState.done_def, BFSSeqState.init_def]
  rw [ite_eq_right_iff.mpr (by simp [hnot]), stepAlphabet_def, Finset.sum_product]
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.zero_lt_succ B_max),
    Finset.sum_insert (by simp), zero_add, show B_max.succ = Order.succ B_max from rfl,
    Finset.Ico_succ_right_eq_Icc]
  have hzero : ∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
      stepOutcomeProb d ν (0, y) *
        bfsReachProb d B_max ν T_2 v L' (bfsStep T_2 v (0, y) (BFSSeqState.init d)) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by rw [bfsReachProb_step_init_zero, mul_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  have h2 : ∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
      (ProbabilityTheory.lazyLatticeStepMeasure d).real {y} = 1 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ ProbabilityTheory.lazyLatticeStep_injective d h)]
    simp only [ProbabilityTheory.lazyLatticeStepMeasure_real_step, Finset.sum_const,
      Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast; have hpos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
  calc ∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
          stepOutcomeProb d ν (k₀, y) *
            bfsReachProb d B_max ν T_2 v L' (bfsStep T_2 v (k₀, y) (BFSSeqState.init d))
      = ∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
          (ν.real {k₀} * (ProbabilityTheory.lazyLatticeStepMeasure d).real {y}) *
            bfsReachProb d B_max ν T_2 v L' (bfsStep T_2 0 (k₀, 0) (BFSSeqState.init d)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [stepOutcomeProb_def, bfsStep_init_eq_of_ge_one hT2 v 0 k₀ y 0]
    _ = ν.real {k₀} * (∑ y ∈ Finset.univ.image (ProbabilityTheory.lazyLatticeStep d),
          (ProbabilityTheory.lazyLatticeStepMeasure d).real {y}) *
          bfsReachProb d B_max ν T_2 v L' (bfsStep T_2 0 (k₀, 0) (BFSSeqState.init d)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ν.real {k₀} *
          bfsReachProb d B_max ν T_2 v L' (bfsStep T_2 0 (k₀, 0) (BFSSeqState.init d)) := by
          rw [h2, mul_one]

end BFSReachProb

/-! ### 2. Greedy Descending-Peel Policy and Conditional Coupling -/

section GreedyPeel

/-- Peel an index `idx` across descending degree blocks with block sizes `c k`. -/
def peelIdx (c : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | idx, k :: ks => if idx < c k then k else peelIdx c (idx - c k) ks

theorem peelIdx_le_bound (c : ℕ → ℕ) (B : ℕ) (idx : ℕ) :
    ∀ ks : List ℕ, (∀ x ∈ ks, x ≤ B) → peelIdx c idx ks ≤ B := by
  intro ks hks
  induction ks generalizing idx with
  | nil => simp [peelIdx]
  | cons k ks ih =>
    dsimp only [peelIdx]
    split_ifs
    · exact hks k List.mem_cons_self
    · exact ih _ fun x hx ↦ hks x (List.mem_cons_of_mem _ hx)

theorem peelIdx_desc_iff (c : ℕ → ℕ) (B_max : ℕ) (idx : ℕ) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 B_max) :
    peelIdx c idx (((List.range B_max).map (· + 1)).reverse) = k ↔
      ∑ l ∈ Finset.Icc (k + 1) B_max, c l ≤ idx ∧
        idx < ∑ l ∈ Finset.Icc k B_max, c l := by
  induction B_max generalizing idx with
  | zero => simp at hk
  | succ B ih =>
    have hlist : ((List.range (B + 1)).map (· + 1)).reverse =
        (B + 1) :: ((List.range B).map (· + 1)).reverse := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append]; rfl
    rw [hlist]
    have hmem : ∀ x ∈ ((List.range B).map (· + 1)).reverse, x ≤ B := fun x hx ↦ by
      rw [List.mem_reverse, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [List.mem_range] at hy; omega
    rw [Finset.mem_Icc] at hk
    rcases eq_or_lt_of_le hk.2 with rfl | hk_lt
    · simp only [peelIdx]
      have hne_top : peelIdx c (idx - c (B + 1)) (((List.range B).map (· + 1)).reverse) ≠ B + 1 :=
        Nat.ne_of_lt (Nat.lt_succ_of_le (peelIdx_le_bound c B _ _ hmem))
      rw [show Finset.Icc (B + 1 + 1) (B + 1) = ∅ by ext x; simp, Finset.sum_empty,
        Finset.Icc_self, Finset.sum_singleton]
      split_ifs with hlt
      · simp [hlt]
      · simp [hne_top, hlt]
    · have hkB : k ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hk.1, by omega⟩
      have hBne : B + 1 ≠ k := by omega
      have ih' := ih (idx - c (B + 1)) hkB
      have hsplit (m : ℕ) (hm1 : m ≤ B + 1) :
          ∑ l ∈ Finset.Icc m (B + 1), c l = c (B + 1) + ∑ l ∈ Finset.Icc m B, c l := by
        rw [← Finset.Ico_succ_right_eq_Icc m (B + 1),
          show Order.succ (B + 1) = (B + 1) + 1 from rfl,
          Finset.sum_Ico_succ_top hm1, show B + 1 = Order.succ B from rfl,
          Finset.Ico_succ_right_eq_Icc m B, add_comm]
      rw [hsplit (k + 1) (by omega), hsplit k (by omega)]
      dsimp only [peelIdx]
      split_ifs with hlt
      · simp only [hBne, false_iff, not_and, not_lt]
        intro h1; omega
      · rw [ih']; omega

/-- Descending list of fresh half-edges in `S0` grouped by truncated branching degree
`min (deg u.1 - 1) B_max ∈ {B_max, ..., 1}`. -/
noncomputable def greedyDescList {d k m : ℕ} (B_max : ℕ) (deg : CompartmentVertex d k m → ℕ)
    (S0 : Finset (SimpleGraph.HalfEdge deg)) : List (SimpleGraph.HalfEdge deg) :=
  ((List.range B_max).reverse).flatMap fun r ↦
    (S0.filter fun u ↦ min (deg u.1 - 1) B_max = r + 1).toList

theorem mem_greedyDescList {d k m : ℕ} {B_max : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {S0 : Finset (SimpleGraph.HalfEdge deg)}
    (hS0 : ∀ u ∈ S0, 0 < min (deg u.1 - 1) B_max) (u : SimpleGraph.HalfEdge deg) :
    u ∈ greedyDescList B_max deg S0 ↔ u ∈ S0 := by
  simp only [greedyDescList, List.mem_flatMap, List.mem_reverse, List.mem_range,
    Finset.mem_toList, Finset.mem_filter]
  constructor
  · rintro ⟨r, _, hu, _⟩; exact hu
  · intro hu
    have hpos := hS0 u hu
    have hle : min (deg u.1 - 1) B_max ≤ B_max := min_le_right _ _
    exact ⟨min (deg u.1 - 1) B_max - 1, by omega, hu, by omega⟩

theorem nodup_greedyDescList {d k m : ℕ} (B_max : ℕ) (deg : CompartmentVertex d k m → ℕ)
    (S0 : Finset (SimpleGraph.HalfEdge deg)) :
    (greedyDescList B_max deg S0).Nodup := by
  rw [greedyDescList, List.nodup_flatMap]
  refine ⟨fun r _ ↦ Finset.nodup_toList _, ?_⟩
  refine (List.nodup_iff_pairwise_ne.mp (List.nodup_reverse.mpr List.nodup_range)).imp ?_
  intro r₁ r₂ hne u h1 h2
  rw [Finset.mem_toList, Finset.mem_filter] at h1 h2
  omega

theorem length_greedyDescList {d k m : ℕ} {B_max : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {S0 : Finset (SimpleGraph.HalfEdge deg)}
    (hS0 : ∀ u ∈ S0, 0 < min (deg u.1 - 1) B_max) :
    (greedyDescList B_max deg S0).length = #S0 := by
  rw [← List.toFinset_card_of_nodup (nodup_greedyDescList B_max deg S0)]
  congr 1; ext u; rw [List.mem_toFinset, mem_greedyDescList hS0]

theorem greedyDescList_getElem_gt_of_lt_card {d k m : ℕ} {B_max : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {S0 : Finset (SimpleGraph.HalfEdge deg)}
    {r : ℕ} (hr : r < B_max) {idx : ℕ}
    (_hidx_len : idx < (greedyDescList B_max deg S0).length)
    (hidx_lt : idx < #(S0.filter fun u ↦ r < min (deg u.1 - 1) B_max)) :
    r < min (deg ((greedyDescList B_max deg S0)[idx]).1 - 1) B_max := by
  let f : ℕ → List (SimpleGraph.HalfEdge deg) := fun t ↦
    (S0.filter fun u ↦ min (deg u.1 - 1) B_max = t + 1).toList
  have hr_eq : (List.range B_max).reverse =
      ((List.range (B_max - r)).map (r + ·)).reverse ++ (List.range r).reverse := by
    have ha : List.range B_max = List.range r ++ (List.range (B_max - r)).map (r + ·) := by
      have h1 := @List.range_add r (B_max - r)
      rwa [Nat.add_sub_cancel' hr.le] at h1
    rw [ha, List.reverse_append]
  let L_hi := (((List.range (B_max - r)).map (r + ·)).reverse).flatMap f
  let L_lo := ((List.range r).reverse).flatMap f
  have hsplit : greedyDescList B_max deg S0 = L_hi ++ L_lo := by
    dsimp only [greedyDescList, L_hi, L_lo, f]
    rw [hr_eq, List.flatMap_append]
  have hnd_hi : L_hi.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun _ _ ↦ Finset.nodup_toList _, ?_⟩
    have hnd_m : ((List.range (B_max - r)).map (r + ·)).Nodup :=
      List.nodup_range.map fun a b h ↦ Nat.add_left_cancel h
    refine (List.nodup_iff_pairwise_ne.mp (List.nodup_reverse.mpr hnd_m)).imp ?_
    intro t₁ t₂ hne u h1 h2
    simp only [f, Finset.mem_toList, Finset.mem_filter] at h1 h2
    omega
  have htofin : L_hi.toFinset = S0.filter fun u ↦ r < min (deg u.1 - 1) B_max := by
    ext u
    simp only [L_hi, f, List.mem_toFinset, List.mem_flatMap, List.mem_reverse, List.mem_map,
      List.mem_range, Finset.mem_toList, Finset.mem_filter]
    constructor
    · rintro ⟨t, ⟨s, hs, rfl⟩, hu, hdeg⟩
      exact ⟨hu, by omega⟩
    · rintro ⟨hu, hdeg⟩
      have hle : min (deg u.1 - 1) B_max ≤ B_max := min_le_right _ _
      exact ⟨min (deg u.1 - 1) B_max - 1, ⟨min (deg u.1 - 1) B_max - 1 - r, by omega, by omega⟩,
        hu, by omega⟩
  have hlen_hi : L_hi.length = #(S0.filter fun u ↦ r < min (deg u.1 - 1) B_max) := by
    rw [← List.toFinset_card_of_nodup hnd_hi, htofin]
  have hmem_hi : (greedyDescList B_max deg S0)[idx] ∈ L_hi := by
    have h1 : idx < L_hi.length := hlen_hi ▸ hidx_lt
    have h2 : (greedyDescList B_max deg S0)[idx] = L_hi[idx] := by
      simp only [hsplit]; exact List.getElem_append_left h1
    rw [h2]; exact List.getElem_mem h1
  have hmem' : (greedyDescList B_max deg S0)[idx] ∈ L_hi.toFinset := List.mem_toFinset.mpr hmem_hi
  rw [htofin, Finset.mem_filter] at hmem'
  exact hmem'.2

private noncomputable def greedyStepChoice {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (ps : SubtreeProbeState deg) (h' : SimpleGraph.HalfEdge deg)
    (j : CompartmentIdx d k) (u : SimpleGraph.HalfEdge deg) : ℕ × (Fin d → ℤ) :=
  let i := h'.1.1
  if _ : j ∈ ProbabilityTheory.torusBall i 1 then
    let S0 := (unexposedDest ps.st.A h' j).filter
      fun w ↦ w.1 ∉ ps.st.V_seen ∧ 0 < min (deg w.1 - 1) B_max
    let L := greedyDescList B_max deg S0
    if _ : u ∈ L then
      let E : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
        {τ | IsMacroBalancedMatching deg θ τ ∧ AgreesOn ps.st.A ps.st.f τ}
      let μ := compartmentModelMeasure deg
      let p_atom : ℝ := if hne : S0.Nonempty then μ.real (E ∩ {τ | τ h' = hne.choose}) else 0
      let δ := torusStepToLattice hk3 i j
      let c := fun k_val : ℕ ↦
        if p_atom ≤ 0 then 0
        else Nat.ceil (stepOutcomeProb d ν_crit (k_val, δ) * μ.real E / p_atom)
      if _ : ∀ r < B_max, ∑ l ∈ Finset.Icc (r + 1) B_max, c l ≤
          #(S0.filter fun w ↦ r < min (deg w.1 - 1) B_max) then
        let k_val := peelIdx c (L.idxOf u) (((List.range B_max).map (· + 1)).reverse)
        if k_val = 0 then (0, 0) else (k_val, δ)
      else (0, 0)
    else (0, 0)
  else (0, 0)

private lemma greedyStepChoice_spec {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (ps : SubtreeProbeState deg) (h' : SimpleGraph.HalfEdge deg)
    (j : CompartmentIdx d k) (u : SimpleGraph.HalfEdge deg) :
    let res := greedyStepChoice hk3 θ B_max ν_crit ps h' j u
    res.1 ≤ B_max ∧
    (res ≠ (0, 0) →
      j ∈ ProbabilityTheory.torusBall h'.1.1 1 ∧
      1 ≤ res.1 ∧
      res.2 = torusStepToLattice hk3 h'.1.1 j ∧
      u ≠ h' ∧ u.1 ∉ ps.st.V_seen ∧
      res.1 ≤ min (deg u.1 - 1) B_max) := by
  dsimp only [greedyStepChoice]
  set i := h'.1.1
  by_cases hj : j ∈ ProbabilityTheory.torusBall i 1
  · rw [dite_eq_left hj]
    set S0 := (unexposedDest ps.st.A h' j).filter
      fun w ↦ w.1 ∉ ps.st.V_seen ∧ 0 < min (deg w.1 - 1) B_max
    set L := greedyDescList B_max deg S0
    by_cases hmem : u ∈ L
    · rw [dite_eq_left hmem]
      set E : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
        {τ | IsMacroBalancedMatching deg θ τ ∧ AgreesOn ps.st.A ps.st.f τ}
      set μ := compartmentModelMeasure deg
      set p_atom : ℝ := if hne : S0.Nonempty then μ.real (E ∩ {τ | τ h' = hne.choose}) else 0
      set δ := torusStepToLattice hk3 i j
      set c := fun k_val : ℕ ↦
        if p_atom ≤ 0 then 0
        else Nat.ceil (stepOutcomeProb d ν_crit (k_val, δ) * μ.real E / p_atom)
      by_cases hcap : ∀ r < B_max, ∑ l ∈ Finset.Icc (r + 1) B_max, c l ≤
          #(S0.filter fun w ↦ r < min (deg w.1 - 1) B_max)
      · rw [dite_eq_left hcap]
        set k_val := peelIdx c (L.idxOf u) (((List.range B_max).map (· + 1)).reverse)
        by_cases hkz : k_val = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkz h]
          exact ⟨Nat.zero_le _, fun h ↦ absurd rfl h⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkz]
          have hk_ge1 : 1 ≤ k_val := Nat.pos_of_ne_zero hkz
          have hk_leB : k_val ≤ B_max := peelIdx_le_bound _ B_max _ _ fun x hx ↦ by
            rw [List.mem_reverse, List.mem_map] at hx
            rcases hx with ⟨y, hy, rfl⟩
            rw [List.mem_range] at hy; omega
          refine ⟨hk_leB, fun _ ↦ ?_⟩
          have hS0_pos : ∀ w ∈ S0, 0 < min (deg w.1 - 1) B_max := fun w hw ↦
            (Finset.mem_filter.mp hw).2.2
          have hu_mem : u ∈ S0 := (mem_greedyDescList hS0_pos u).mp hmem
          have hdest := mem_unexposedDest.mp (Finset.mem_filter.mp hu_mem).1
          have hnotV : u.1 ∉ ps.st.V_seen := (Finset.mem_filter.mp hu_mem).2.1
          have hidx_len : L.idxOf u < L.length := List.idxOf_lt_length_of_mem hmem
          have hk_desc := (peelIdx_desc_iff _ B_max (L.idxOf u)
            (Finset.mem_Icc.mpr ⟨hk_ge1, hk_leB⟩)).mp rfl
          have hidx_lt : L.idxOf u <
              #(S0.filter fun w ↦ (k_val - 1) < min (deg w.1 - 1) B_max) :=
            lt_of_lt_of_le (by simpa [show k_val - 1 + 1 = k_val by omega] using hk_desc.2)
              (hcap (k_val - 1) (by omega))
          have hget := greedyDescList_getElem_gt_of_lt_card (by omega : k_val - 1 < B_max)
            hidx_len hidx_lt
          rw [List.getElem_idxOf hidx_len] at hget
          exact ⟨hj, hk_ge1, rfl, hdest.2.2, hnotV, by omega⟩
      · rw [dite_eq_right hcap]; exact ⟨Nat.zero_le _, fun h ↦ absurd rfl h⟩
    · rw [dite_eq_right hmem]; exact ⟨Nat.zero_le _, fun h ↦ absurd rfl h⟩
  · rw [dite_eq_right hj]; exact ⟨Nat.zero_le _, fun h ↦ absurd rfl h⟩

/-- Deterministic greedy descending-peel step policy depending only on `ps` and `σ h'`, where
`h'` is the head of `ps.st.rolloverGen.Q_cur`. -/
noncomputable def greedyProbeChoice {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (ps : SubtreeProbeState deg) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    ℕ × (Fin d → ℤ) :=
  match ps.st.rolloverGen.Q_cur with
  | [] => (0, 0)
  | h' :: _ => greedyStepChoice hk3 θ B_max ν_crit ps h' (σ h').1.1 (σ h')

theorem greedyProbeChoice_le {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (ps : SubtreeProbeState deg) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    (greedyProbeChoice hk3 θ B_max ν_crit ps σ).1 ≤ B_max := by
  dsimp only [greedyProbeChoice]
  cases ps.st.rolloverGen.Q_cur with
  | nil => simp
  | cons h' _ => exact (greedyStepChoice_spec hk3 θ B_max ν_crit ps h' (σ h').1.1 (σ h')).1

theorem greedyProbeChoice_congr {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (ps : SubtreeProbeState deg) (σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    match ps.st.rolloverGen.Q_cur with
    | [] => greedyProbeChoice hk3 θ B_max ν_crit ps σ' =
        greedyProbeChoice hk3 θ B_max ν_crit ps σ
    | h' :: _ => σ' h' = σ h' →
        greedyProbeChoice hk3 θ B_max ν_crit ps σ' =
          greedyProbeChoice hk3 θ B_max ν_crit ps σ := by
  cases hq : ps.st.rolloverGen.Q_cur with
  | nil => simp [greedyProbeChoice, hq]
  | cons h' rest =>
    intro heq
    simp only [greedyProbeChoice, hq, heq]

theorem greedyProbeChoice_hcoup {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (ps : SubtreeProbeState deg) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
    match ps.st.rolloverGen.Q_cur with
    | [] => True
    | h' :: _ => 1 ≤ (greedyProbeChoice hk3 θ B_max ν_crit ps σ).1 →
      σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.rolloverGen.V_seen ∧
      (greedyProbeChoice hk3 θ B_max ν_crit ps σ).1 ≤
        stepOffspring deg σ ps.st.rolloverGen.A ps.st.rolloverGen.V_seen B_max h' ∧
      (σ h').1.1 = h'.1.1 +
        ProbabilityTheory.intToTorus (L := k) (greedyProbeChoice hk3 θ B_max ν_crit ps σ).2 := by
  cases hq : ps.st.rolloverGen.Q_cur with
  | nil => trivial
  | cons h' _ =>
    intro hk1
    have hVeq : ps.st.rolloverGen.V_seen = ps.st.V_seen := by
      rw [StubState.rolloverGen_def]; split_ifs <;> rfl
    dsimp only [greedyProbeChoice] at hk1 ⊢
    rw [hq] at hk1 ⊢
    dsimp only at hk1 ⊢
    have hne : greedyStepChoice hk3 θ B_max ν_crit ps h' (σ h').1.1 (σ h') ≠ (0, 0) :=
      fun heq ↦ by rw [heq] at hk1; simp at hk1
    obtain ⟨hj, _, hsnd, hne_u, hnotV, hmin⟩ :=
      (greedyStepChoice_spec hk3 θ B_max ν_crit ps h' (σ h').1.1 (σ h')).2 hne
    have hfresh : σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.rolloverGen.V_seen := ⟨hne_u, hVeq ▸ hnotV⟩
    have hstep : (greedyStepChoice hk3 θ B_max ν_crit ps h' (σ h').1.1 (σ h')).1 ≤
        stepOffspring deg σ ps.st.rolloverGen.A ps.st.rolloverGen.V_seen B_max h' := by
      rw [stepOffspring_def, ite_eq_left_iff.mpr fun h ↦ absurd hfresh h]
      exact hmin
    have hcomp : (σ h').1.1 = h'.1.1 + ProbabilityTheory.intToTorus (L := k)
        (greedyStepChoice hk3 θ B_max ν_crit ps h' (σ h').1.1 (σ h')).2 := by
      rw [hsnd]
      exact (add_intToTorus_torusStepToLattice hk3 hj).symm
    exact ⟨hfresh.1, hfresh.2, hstep, hcomp⟩

private lemma hitStep_eq_false_of_notMem_V_seen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {st : StubState deg} (hinv : StubInv st)
    {h' : SimpleGraph.HalfEdge deg} {rest : List (SimpleGraph.HalfEdge deg)}
    (hQ : st.rolloverGen.Q_cur = h' :: rest) (hnotV : (σ h').1 ∉ st.V_seen) :
    hitStep σ st = false := by
  have hinv_r := hinv.rolloverGen
  have hV_eq : st.rolloverGen.V_seen = st.V_seen := by
    rw [StubState.rolloverGen_def]; split_ifs <;> rfl
  rw [hitStep_def, hQ, decide_eq_false_iff_not]
  intro hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact hnotV (hV_eq ▸ hinv_r.V_cur_sub
      (hinv_r.Q_cur_in_V_cur (σ h') (hQ ▸ List.mem_cons_of_mem _ h1)))
  · exact hnotV (hV_eq ▸ hinv_r.V_cur_sub (hinv_r.Q_next_in_V_cur (σ h') h2))

private lemma greedyProbeChoice_ne_zero {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (ps : SubtreeProbeState deg) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    {h' : SimpleGraph.HalfEdge deg} {rest : List (SimpleGraph.HalfEdge deg)}
    (hQ : ps.st.rolloverGen.Q_cur = h' :: rest)
    (hne : greedyProbeChoice hk3 θ B_max ν_crit ps σ ≠ (0, 0)) :
    (σ h').1.1 ∈ ProbabilityTheory.torusBall h'.1.1 1 ∧
      (greedyProbeChoice hk3 θ B_max ν_crit ps σ).1 ∈ Finset.Icc 1 B_max ∧
      (greedyProbeChoice hk3 θ B_max ν_crit ps σ).2 =
        torusStepToLattice hk3 h'.1.1 (σ h').1.1 ∧
      (σ h').1 ∉ ps.st.V_seen := by
  dsimp only [greedyProbeChoice] at hne ⊢
  rw [hQ] at hne ⊢
  dsimp only at hne ⊢
  have hspec := greedyStepChoice_spec hk3 θ B_max ν_crit ps h' (σ h').1.1 (σ h')
  obtain ⟨hj, hge1, hsnd, _, hnotV, _⟩ := hspec.2 hne
  exact ⟨hj, Finset.mem_Icc.mpr ⟨hge1, hspec.1⟩, hsnd, hnotV⟩

theorem measureReal_greedy_outcomes {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} {θ μ_D : ℝ} (hμD : 0 < μ_D)
    {B_max : ℕ} (_hB2 : 2 ≤ B_max) {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hνB : ν_sub (Set.Ioi B_max) = 0) (hsup : 1 < offspringMean ν_sub)
    (hm_pos : (0 : ℝ) < (m : ℝ))
    (hm_peel : ∀ r < B_max, 0 < ν_sub.real (Set.Ioi r) →
      16 * (B_max : ℝ) / (μ_D * (m : ℝ)) ≤
        (1 - 1 / offspringMean ν_sub) * (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)))
    (ps : SubtreeProbeState deg) (hinv : StubInv ps.st)
    (_hhit : ps.hit = false) {h' : SimpleGraph.HalfEdge deg}
    {rest : List (SimpleGraph.HalfEdge deg)} (hQ : ps.st.rolloverGen.Q_cur = h' :: rest)
    (htail : ∀ (r : ℕ) (j : CompartmentIdx d k), j ∈ ProbabilityTheory.torusBall h'.1.1 1 →
      (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ} ≤
        (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ} ∩
            {σ | σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.V_seen ∧ (σ h').1.1 = j ∧
              r < stepOffspring deg σ ps.st.A ps.st.V_seen B_max h'}))
    (hsub_bd : ∀ S : Finset (SimpleGraph.HalfEdge deg),
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ} ∩
            {σ | σ h' ∈ S}) ≤
        (8 * ((#S : ℝ) + 1) / (μ_D * (m : ℝ))) * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ})
    (L_cap : ℕ) (hq_bd : ps.st.Q_cur.length + ps.st.Q_next.length ≤ 1 + L_cap * B_max) :
    let μ := compartmentModelMeasure deg
    let ν_crit := criticalThinnedLaw ν_sub
    let E : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
      {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ}
    let choice := greedyProbeChoice hk3 θ B_max ν_crit ps
    let err_step : ℝ :=
      (16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) + 8 * ((L_cap * B_max + 2 : ℕ) : ℝ)) /
        (μ_D * (m : ℝ))
    (∀ j ∈ ProbabilityTheory.torusBall h'.1.1 1, ∀ k_val ∈ Finset.Icc 1 B_max,
      stepOutcomeProb d ν_crit (k_val, torusStepToLattice hk3 h'.1.1 j) * μ.real E ≤
        μ.real (E ∩ {σ | choice σ = (k_val, torusStepToLattice hk3 h'.1.1 j) ∧
          hitStep σ ps.st = false})) ∧
    max 0 (ν_crit.real {0} - err_step) * μ.real E ≤
      μ.real (E ∩ {σ | choice σ = (0, 0) ∧ hitStep σ ps.st = false}) := by
  intro μ ν_crit E choice err_step
  have hinv_r : StubInv ps.st.rolloverGen := hinv.rolloverGen
  have hh'_mem_r : h' ∈ ps.st.rolloverGen.Q_cur := hQ ▸ List.mem_cons_self
  have hh'_not_A : h' ∉ ps.st.A := by
    simpa [StubState.rolloverGen_A] using hinv_r.A_disj_Q_cur h' hh'_mem_r
  have hfA : ∀ h ∈ ps.st.A, ps.st.f h ∈ ps.st.A := hinv.f_closed
  have hbal_inv : ∀ σ ∈ E, Function.Involutive σ := fun σ hσ ↦
    (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
      (isMacroBalancedMatching_iff.mp hσ.1).1).1).1
  have hν_crit_prob : IsProbabilityMeasure ν_crit :=
    isProbabilityMeasure_criticalThinnedLaw ν_sub hsup.le
  have hν_crit_B : ν_crit (Set.Ioi B_max) = 0 := criticalThinnedLaw_Ioi_eq_zero ν_sub hνB
  have hν_crit_single {l : ℕ} (hl : 1 ≤ l) :
      ν_crit.real {l} = (1 / offspringMean ν_sub) * ν_sub.real {l} := by
    rw [Measure.real, criticalThinnedLaw_apply,
      Set.indicator_of_notMem (by simp only [Set.mem_singleton_iff]; omega : (0 : ℕ) ∉ {l}),
      mul_zero, add_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith))]
    rfl
  have hν_crit_Ioi (r : ℕ) :
      ν_crit.real (Set.Ioi r) = (1 / offspringMean ν_sub) * ν_sub.real (Set.Ioi r) := by
    rw [Measure.real, criticalThinnedLaw_apply,
      Set.indicator_of_notMem (by simp : (0 : ℕ) ∉ Set.Ioi r), mul_zero, add_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith))]
    rfl
  have hν_tail0_pos : 0 < ν_sub.real (Set.Ioi 0) := by
    have hmean_le : offspringMean ν_sub ≤ (B_max : ℝ) * ν_sub.real (Set.Ioi 0) := by
      have hm_eq : offspringMean ν_sub =
          ∑ k ∈ Finset.range (B_max + 1), ν_sub.real {k} * (k : ℝ) := by
        rw [offspringMean_def, integral_countable (integrable_natCast_of_Ioi_eq_zero hνB _)]
        simp_rw [smul_eq_mul]
        exact tsum_eq_sum fun k hk ↦ by
          simp [Measure.real, measure_mono_null (Set.singleton_subset_iff.mpr
            (Nat.not_lt.mp (Finset.mem_range.not.mp hk))) hνB]
      rw [hm_eq, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hsub_0 : ∑ k ∈ Finset.range B_max, ν_sub.real {k + 1} * ((k + 1 : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.range B_max, ν_sub.real {k + 1} * (B_max : ℝ) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) measureReal_nonneg
      refine hsub_0.trans ?_
      rw [← Finset.sum_mul, mul_comm _ (B_max : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← measureReal_biUnion_finset (fun a _ b _ h ↦ Set.disjoint_singleton.mpr (by omega))
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)]
      exact measureReal_mono (fun x hx ↦ by
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff, exists_prop] at hx
        rcases hx with ⟨k, _, rfl⟩; simp) (measure_ne_top _ _)
    have hB_pos : (0 : ℝ) < (B_max : ℝ) := by positivity
    nlinarith
  have hS_meas_eq (j : CompartmentIdx d k) (r : ℕ) :
      E ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.V_seen ∧ (σ h').1.1 = j ∧
        r < stepOffspring deg σ ps.st.A ps.st.V_seen B_max h'} =
      E ∩ {σ | σ h' ∈ (unexposedDest ps.st.A h' j).filter
        fun u ↦ u.1 ∉ ps.st.V_seen ∧ r < min (deg u.1 - 1) B_max} := by
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_filter, mem_unexposedDest]
    refine and_congr_right fun hσE ↦ ?_
    constructor
    · rintro ⟨hne, hnotV, hj, hstep⟩
      have hnotA : σ h' ∉ ps.st.A := fun hm ↦
        hh'_not_A (((agreesOn_iff.mp hσE.2 (σ h') hm).symm.trans (hbal_inv σ hσE h')) ▸
          hfA (σ h') hm)
      rw [stepOffspring_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne, hnotV⟩ h] at hstep
      exact ⟨⟨hj, hnotA, hne⟩, hnotV, hstep⟩
    · rintro ⟨⟨hj, _, hne⟩, hnotV, hmin⟩
      refine ⟨hne, hnotV, hj, ?_⟩
      rw [stepOffspring_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne, hnotV⟩ h]
      exact hmin
  have hT_meas_eq (j : CompartmentIdx d k) (T : Finset (SimpleGraph.HalfEdge deg))
      (hT : T ⊆ unexposedDest ps.st.A h' j) (u₀ : SimpleGraph.HalfEdge deg)
      (hu₀ : u₀ ∈ unexposedDest ps.st.A h' j) :
      μ.real (E ∩ {σ | σ h' ∈ T}) =
        (#T : ℝ) * μ.real (E ∩ {σ | σ h' = u₀}) := by
    have hdisj : (↑T : Set (SimpleGraph.HalfEdge deg)).PairwiseDisjoint
        (fun u ↦ E ∩ {σ | σ h' = u}) := fun _ _ _ _ huv ↦
      Set.disjoint_left.mpr fun σ ⟨_, h1⟩ ⟨_, h2⟩ ↦ huv (h1.symm.trans h2)
    have heq_set (x : SimpleGraph.HalfEdge deg) :
        E ∩ {σ | σ h' = x} =
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ ∧ σ h' = x} := by
      ext σ; simp [E, and_assoc]
    rw [show E ∩ {σ | σ h' ∈ T} = ⋃ u ∈ T, (E ∩ {σ | σ h' = u}) from by ext σ; simp,
      measureReal_biUnion_finset hdisj (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)]
    calc ∑ u ∈ T, μ.real (E ∩ {σ | σ h' = u})
        = ∑ _u ∈ T, μ.real (E ∩ {σ | σ h' = u₀}) :=
          Finset.sum_congr rfl fun u hu ↦ by
            rw [heq_set u, heq_set u₀]
            exact compartmentModelMeasure_real_agreesOn_bal_apply_eq hh'_not_A hfA (hT hu) hu₀
      _ = (#T : ℝ) * μ.real (E ∩ {σ | σ h' = u₀}) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpeel_main : 0 < μ.real E → ∀ j ∈ ProbabilityTheory.torusBall h'.1.1 1,
      let S0 := (unexposedDest ps.st.A h' j).filter
        fun u ↦ u.1 ∉ ps.st.V_seen ∧ 0 < min (deg u.1 - 1) B_max
      let p_atom : ℝ := if hne : S0.Nonempty then μ.real (E ∩ {σ | σ h' = hne.choose}) else 0
      let δ := torusStepToLattice hk3 h'.1.1 j
      let c := fun k_val : ℕ ↦
        if p_atom ≤ 0 then 0
        else Nat.ceil (stepOutcomeProb d ν_crit (k_val, δ) * μ.real E / p_atom)
      S0.Nonempty ∧ 0 < p_atom ∧ p_atom ≤ (16 / (μ_D * (m : ℝ))) * μ.real E ∧
      (∀ r < B_max, ∑ l ∈ Finset.Icc (r + 1) B_max, c l ≤
        #(S0.filter fun u ↦ r < min (deg u.1 - 1) B_max)) ∧
      (∀ k_val ∈ Finset.Icc 1 B_max,
        μ.real (E ∩ {σ | choice σ = (k_val, δ) ∧ hitStep σ ps.st = false}) =
          (c k_val : ℝ) * p_atom ∧
        stepOutcomeProb d ν_crit (k_val, δ) * μ.real E ≤
          μ.real (E ∩ {σ | choice σ = (k_val, δ) ∧ hitStep σ ps.st = false}) ∧
        μ.real (E ∩ {σ | choice σ = (k_val, δ) ∧ hitStep σ ps.st = false}) ≤
          stepOutcomeProb d ν_crit (k_val, δ) * μ.real E + (16 / (μ_D * (m : ℝ))) * μ.real E) := by
    intro hE_pos j hj S0 p_atom δ c
    have hS0_pos_meas : 0 < μ.real (E ∩ {σ | σ h' ∈ S0}) := by
      rw [← hS_meas_eq j 0]
      exact lt_of_lt_of_le (mul_pos (div_pos hν_tail0_pos (by positivity)) hE_pos) (htail 0 j hj)
    have hS0_ne : S0.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hS0_pos_meas
      simp at hS0_pos_meas
    let u₀ := hS0_ne.choose
    have hu₀ : u₀ ∈ unexposedDest ps.st.A h' j := (Finset.mem_filter.mp hS0_ne.choose_spec).1
    have hp_atom_eq : p_atom = μ.real (E ∩ {σ | σ h' = u₀}) := by
      dsimp only [p_atom]; rw [dite_eq_left hS0_ne]
    have hS0_eq_mul : μ.real (E ∩ {σ | σ h' ∈ S0}) = (#S0 : ℝ) * p_atom := by
      rw [hp_atom_eq]
      exact hT_meas_eq j S0 (Finset.filter_subset _ _) u₀ hu₀
    have hp_pos : 0 < p_atom := by
      rw [hS0_eq_mul] at hS0_pos_meas
      exact pos_of_mul_pos_right hS0_pos_meas (Nat.cast_nonneg _)
    have hp_le : p_atom ≤ (16 / (μ_D * (m : ℝ))) * μ.real E := by
      rw [hp_atom_eq,
        show {σ : Equiv.Perm (SimpleGraph.HalfEdge deg) | σ h' = u₀} =
          {σ | σ h' ∈ ({u₀} : Finset _)} by ext σ; simp]
      refine (hsub_bd {u₀}).trans_eq ?_
      rw [Finset.card_singleton, Nat.cast_one]
      dsimp only [E, μ]; ring
    have hcap : ∀ r < B_max, ∑ l ∈ Finset.Icc (r + 1) B_max, c l ≤
        #(S0.filter fun u ↦ r < min (deg u.1 - 1) B_max) := by
      intro r hr
      let Sr := S0.filter fun u ↦ r < min (deg u.1 - 1) B_max
      have hSr_eq : Sr = (unexposedDest ps.st.A h' j).filter
          fun u ↦ u.1 ∉ ps.st.V_seen ∧ r < min (deg u.1 - 1) B_max := by
        ext u; simp only [Sr, S0, Finset.mem_filter]; constructor
        · rintro ⟨⟨ha, hb, _⟩, hc⟩; exact ⟨ha, hb, hc⟩
        · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, hb, by omega⟩, hc⟩
      by_cases htail_r : ν_sub.real (Set.Ioi r) = 0
      · have hc0 : ∀ l ∈ Finset.Icc (r + 1) B_max, c l = 0 := fun l hl ↦ by
          rw [Finset.mem_Icc] at hl
          have hsub_l : ({l} : Set ℕ) ⊆ Set.Ioi r :=
            Set.singleton_subset_iff.mpr (Set.mem_Ioi.mpr (by omega))
          have hν_l0 : ν_sub.real {l} = 0 :=
            le_antisymm ((measureReal_mono hsub_l (measure_ne_top _ _)).trans_eq htail_r)
              measureReal_nonneg
          have hstep0 : stepOutcomeProb d ν_crit (l, δ) = 0 := by
            rw [stepOutcomeProb_def, hν_crit_single (by omega), hν_l0, mul_zero, zero_mul]
          dsimp only [c]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)), hstep0, zero_mul, zero_div,
            Nat.ceil_zero]
        rw [Finset.sum_eq_zero hc0]; exact Nat.zero_le _
      · have htail_r_pos : 0 < ν_sub.real (Set.Ioi r) :=
          measureReal_nonneg.lt_of_ne' htail_r
        have hpeel_r := hm_peel r hr htail_r_pos
        have hsum_c : (∑ l ∈ Finset.Icc (r + 1) B_max, (c l : ℝ)) * p_atom ≤
            (1 / offspringMean ν_sub) * (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * μ.real E +
              (B_max : ℝ) * p_atom := by
          have hc_le (l : ℕ) (_hl : l ∈ Finset.Icc (r + 1) B_max) :
              (c l : ℝ) * p_atom ≤ stepOutcomeProb d ν_crit (l, δ) * μ.real E + p_atom := by
            dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
            have hstep_nonneg : 0 ≤ stepOutcomeProb d ν_crit (l, δ) := by
              rw [stepOutcomeProb_def]
              exact mul_nonneg measureReal_nonneg measureReal_nonneg
            have hceil := Nat.ceil_lt_add_one
              (div_nonneg (mul_nonneg hstep_nonneg (measureReal_nonneg (μ := μ) (s := E)))
                hp_pos.le)
            calc (Nat.ceil (stepOutcomeProb d ν_crit (l, δ) * μ.real E / p_atom) : ℝ) * p_atom
                ≤ (stepOutcomeProb d ν_crit (l, δ) * μ.real E / p_atom + 1) * p_atom :=
                  mul_le_mul_of_nonneg_right hceil.le hp_pos.le
              _ = stepOutcomeProb d ν_crit (l, δ) * μ.real E + p_atom := by
                  field_simp [hp_pos.ne']
          calc (∑ l ∈ Finset.Icc (r + 1) B_max, (c l : ℝ)) * p_atom
              = ∑ l ∈ Finset.Icc (r + 1) B_max, (c l : ℝ) * p_atom := by
                rw [Finset.sum_mul]
            _ ≤ ∑ l ∈ Finset.Icc (r + 1) B_max,
                  (stepOutcomeProb d ν_crit (l, δ) * μ.real E + p_atom) := Finset.sum_le_sum hc_le
            _ = (∑ l ∈ Finset.Icc (r + 1) B_max, stepOutcomeProb d ν_crit (l, δ)) * μ.real E +
                  ((Finset.Icc (r + 1) B_max).card : ℝ) * p_atom := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (1 / offspringMean ν_sub) * (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) *
                  μ.real E + (B_max : ℝ) * p_atom := by
                refine add_le_add (mul_le_mul_of_nonneg_right (le_of_eq ?_) measureReal_nonneg)
                  (mul_le_mul_of_nonneg_right (by
                    have hc_le_B : (Finset.Icc (r + 1) B_max).card ≤ B_max := by
                      rw [Nat.card_Icc]; omega
                    exact_mod_cast hc_le_B) hp_pos.le)
                have hstep_d : (ProbabilityTheory.lazyLatticeStepMeasure d).real {δ} =
                    1 / (2 * (d : ℝ) + 1) :=
                  lazyLatticeStepMeasure_real_torusStepToLattice hk3 hj
                simp_rw [stepOutcomeProb_def, hstep_d, ← Finset.sum_mul]
                have hsum_ν : ∑ l ∈ Finset.Icc (r + 1) B_max, ν_crit.real {l} =
                    ν_crit.real (Set.Ioi r) := by
                  rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
                    (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)]
                  have hset_eq : Set.Ioi r =
                      (⋃ l ∈ Finset.Icc (r + 1) B_max, ({l} : Set ℕ)) ∪
                        (Set.Ioi r ∩ Set.Ioi B_max) := by
                    ext l; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_iUnion,
                      Finset.mem_Icc, Set.mem_singleton_iff, exists_prop, exists_eq_right',
                      Set.mem_inter_iff]; omega
                  rw [hset_eq, measureReal_union (Set.disjoint_left.mpr fun l h1 h2 ↦ by
                      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_singleton_iff,
                        exists_prop, exists_eq_right', Set.mem_inter_iff, Set.mem_Ioi] at h1 h2
                      omega) .of_discrete (measure_ne_top _ _) (measure_ne_top _ _),
                    show ν_crit.real (Set.Ioi r ∩ Set.Ioi B_max) = 0 by
                      rw [Measure.real, measure_mono_null Set.inter_subset_right hν_crit_B,
                        ENNReal.toReal_zero], add_zero]
                rw [hsum_ν, hν_crit_Ioi r]
                ring
        have hSr_mul : (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * μ.real E ≤
            (#Sr : ℝ) * p_atom := by
          have h1 : (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * μ.real E ≤
              μ.real (E ∩ {σ | σ h' ∈ Sr}) := by
            have ht := htail r j hj
            rw [hS_meas_eq j r, ← hSr_eq] at ht
            exact ht
          rw [hT_meas_eq j Sr ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            u₀ hu₀, ← hp_atom_eq] at h1
          exact h1
        have hBp_le : (B_max : ℝ) * p_atom ≤ (1 - 1 / offspringMean ν_sub) *
            (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * μ.real E := by
          calc (B_max : ℝ) * p_atom
              ≤ (B_max : ℝ) * ((16 / (μ_D * (m : ℝ))) * μ.real E) :=
                mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg _)
            _ = (16 * (B_max : ℝ) / (μ_D * (m : ℝ))) * μ.real E := by ring
            _ ≤ ((1 - 1 / offspringMean ν_sub) * (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1))) *
                  μ.real E := mul_le_mul_of_nonneg_right hpeel_r measureReal_nonneg
        have hmul_le : ((∑ l ∈ Finset.Icc (r + 1) B_max, c l : ℕ) : ℝ) * p_atom ≤
            (#Sr : ℝ) * p_atom := by
          push_cast; linarith
        exact Nat.cast_le.mp (le_of_mul_le_mul_right hmul_le hp_pos)
    refine ⟨hS0_ne, hp_pos, hp_le, hcap, fun k_val hk_val ↦ ?_⟩
    let L := greedyDescList B_max deg S0
    have hS0_pos : ∀ u ∈ S0, 0 < min (deg u.1 - 1) B_max := fun u hu ↦
      (Finset.mem_filter.mp hu).2.2
    have hL_len : L.length = #S0 := length_greedyDescList hS0_pos
    have hL_nd : L.Nodup := nodup_greedyDescList B_max deg S0
    let k_list := ((List.range B_max).map (· + 1)).reverse
    let C_k := S0.filter fun u ↦ peelIdx c (L.idxOf u) k_list = k_val
    have hk1_pos : 1 ≤ k_val := (Finset.mem_Icc.mp hk_val).1
    have hkB_le : k_val ≤ B_max := (Finset.mem_Icc.mp hk_val).2
    have hk_ne0 : k_val ≠ 0 := by omega
    have hCk_card : #C_k = c k_val := by
      let lo := ∑ l ∈ Finset.Icc (k_val + 1) B_max, c l
      let hi := ∑ l ∈ Finset.Icc k_val B_max, c l
      have hhi_le : hi ≤ L.length := by
        rw [hL_len]
        have hc0 := hcap 0 (by omega)
        have hS0_f : S0.filter (fun u ↦ 0 < min (deg u.1 - 1) B_max) = S0 := by
          ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hS0_pos u
        rw [hS0_f] at hc0
        refine le_trans ?_ hc0
        exact Finset.sum_le_sum_of_subset fun l hl ↦ by
          rw [Finset.mem_Icc] at hl ⊢; exact ⟨by omega, hl.2⟩
      have hlo_add : hi = lo + c k_val := by
        dsimp only [hi, lo]
        rw [← Finset.Ico_succ_right_eq_Icc k_val B_max,
          show Order.succ B_max = B_max + 1 from rfl,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : k_val < B_max + 1),
          show B_max + 1 = Order.succ B_max from rfl,
          Finset.Ico_succ_right_eq_Icc (k_val + 1) B_max, add_comm]
      have hbij : #C_k = #(Finset.Ico lo hi) := by
        refine Finset.card_bij (fun u _ ↦ L.idxOf u) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter] at hu
          exact Finset.mem_Ico.mpr ((peelIdx_desc_iff c B_max (L.idxOf u) hk_val).mp hu.2)
        · intro u₁ hu₁ u₂ hu₂ heq
          have hm₁ : u₁ ∈ L := (mem_greedyDescList hS0_pos u₁).mpr (Finset.mem_filter.mp hu₁).1
          have hm₂ : u₂ ∈ L := (mem_greedyDescList hS0_pos u₂).mpr (Finset.mem_filter.mp hu₂).1
          have hi₁ := List.idxOf_lt_length_of_mem hm₁
          have hi₂ := List.idxOf_lt_length_of_mem hm₂
          calc u₁ = L[L.idxOf u₁] := (List.getElem_idxOf hi₁).symm
            _ = L[L.idxOf u₂] := by simp_rw [heq]
            _ = u₂ := List.getElem_idxOf hi₂
        · intro idx hidx
          have hidx_len : idx < L.length := lt_of_lt_of_le (Finset.mem_Ico.mp hidx).2 hhi_le
          refine ⟨L[idx], Finset.mem_filter.mpr ⟨(mem_greedyDescList hS0_pos _).mp
            (List.getElem_mem hidx_len), ?_⟩, hL_nd.idxOf_getElem idx hidx_len⟩
          rw [hL_nd.idxOf_getElem idx hidx_len]
          exact (peelIdx_desc_iff c B_max idx hk_val).mpr (Finset.mem_Ico.mp hidx)
      rw [hbij, Nat.card_Ico, hlo_add, Nat.add_sub_cancel_left]
    have hset_ck : E ∩ {σ | choice σ = (k_val, δ) ∧ hitStep σ ps.st = false} =
        E ∩ {σ | σ h' ∈ C_k} := by
      ext σ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ ⟨fun ⟨hch, _⟩ ↦ ?_, fun hmem_ck ↦ ?_⟩
      · have hk1 : 1 ≤ (choice σ).1 := by rw [hch]; exact hk1_pos
        have hcoup := greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps σ
        rw [hQ] at hcoup
        have hj_eq : (σ h').1.1 = j := by
          have h1 := (hcoup hk1).2.2.2
          change (σ h').1.1 = h'.1.1 + ProbabilityTheory.intToTorus (L := k) (choice σ).2 at h1
          rw [hch] at h1
          exact h1.trans (add_intToTorus_torusStepToLattice hk3 hj)
        have hch' := hch
        dsimp only [choice, greedyProbeChoice] at hch'
        rw [hQ] at hch'
        dsimp only at hch'
        rw [hj_eq] at hch'
        dsimp only [greedyStepChoice] at hch'
        rw [dite_eq_left hj] at hch'
        by_cases hmem : σ h' ∈ L
        · rw [dite_eq_left hmem, dite_eq_left hcap] at hch'
          by_cases hkz : peelIdx c (L.idxOf (σ h')) k_list = 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkz h] at hch'
            exact absurd (congrArg Prod.fst hch') hk_ne0.symm
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkz] at hch'
            exact Finset.mem_filter.mpr ⟨(mem_greedyDescList hS0_pos _).mp hmem,
              (Prod.ext_iff.mp hch').1⟩
        · rw [dite_eq_right hmem] at hch'
          exact absurd (congrArg Prod.fst hch') hk_ne0.symm
      · obtain ⟨hS0_m, hpeel⟩ := Finset.mem_filter.mp hmem_ck
        have hdest := mem_unexposedDest.mp (Finset.mem_filter.mp hS0_m).1
        have hnotV : (σ h').1 ∉ ps.st.V_seen := (Finset.mem_filter.mp hS0_m).2.1
        have hj_eq : (σ h').1.1 = j := hdest.1
        have hmem_L : σ h' ∈ L := (mem_greedyDescList hS0_pos _).mpr hS0_m
        refine ⟨?_, hitStep_eq_false_of_notMem_V_seen hinv hQ hnotV⟩
        dsimp only [choice, greedyProbeChoice]
        rw [hQ]; dsimp only
        rw [hj_eq]
        dsimp only [greedyStepChoice]
        rw [dite_eq_left hj, dite_eq_left hmem_L, dite_eq_left hcap]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.symm.trans hpeel).symm hk_ne0, hpeel]
    have hmeas_ck : μ.real (E ∩ {σ | choice σ = (k_val, δ) ∧ hitStep σ ps.st = false}) =
        (c k_val : ℝ) * p_atom := by
      rw [hset_ck, hT_meas_eq j C_k ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        u₀ hu₀, hp_atom_eq, hCk_card]
    refine ⟨hmeas_ck, ?_, ?_⟩
    · rw [hmeas_ck]
      dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith [hp_pos]))]
      rw [← div_le_iff₀ hp_pos]
      exact Nat.le_ceil _
    · rw [hmeas_ck]
      dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith [hp_pos]))]
      have hstep_nonneg : 0 ≤ stepOutcomeProb d ν_crit (k_val, δ) := by
        rw [stepOutcomeProb_def]
        exact mul_nonneg measureReal_nonneg measureReal_nonneg
      have hceil := Nat.ceil_lt_add_one
        (div_nonneg (mul_nonneg hstep_nonneg (measureReal_nonneg (μ := μ) (s := E))) hp_pos.le)
      calc (Nat.ceil (stepOutcomeProb d ν_crit (k_val, δ) * μ.real E / p_atom) : ℝ) * p_atom
          ≤ (stepOutcomeProb d ν_crit (k_val, δ) * μ.real E / p_atom + 1) * p_atom :=
            mul_le_mul_of_nonneg_right hceil.le hp_pos.le
        _ = stepOutcomeProb d ν_crit (k_val, δ) * μ.real E + p_atom := by
            field_simp [hp_pos.ne']
        _ ≤ stepOutcomeProb d ν_crit (k_val, δ) * μ.real E + (16 / (μ_D * (m : ℝ))) * μ.real E :=
            add_le_add le_rfl hp_le
  by_cases hE0 : μ.real E = 0
  · refine ⟨fun j _ k_val _ ↦ ?_, ?_⟩
    · rw [hE0, mul_zero]; exact measureReal_nonneg
    · rw [hE0, mul_zero]; exact measureReal_nonneg
  have hE_pos : 0 < μ.real E := measureReal_nonneg.lt_of_ne' hE0
  have hm := hpeel_main hE_pos
  refine ⟨fun j hj k_val hk_val ↦ ((hm j hj).2.2.2.2 k_val hk_val).2.1, ?_⟩
  let E_good0 : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    E ∩ {σ | choice σ = (0, 0) ∧ hitStep σ ps.st = false}
  let E_hit : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    E ∩ {σ | hitStep σ ps.st = true}
  let P_jk := ProbabilityTheory.torusBall h'.1.1 1 ×ˢ Finset.Icc 1 B_max
  let E_pos (p : CompartmentIdx d k × ℕ) : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    E ∩ {σ | choice σ = (p.2, torusStepToLattice hk3 h'.1.1 p.1) ∧ hitStep σ ps.st = false}
  have hcov : E ⊆ E_good0 ∪ E_hit ∪ ⋃ p ∈ P_jk, E_pos p := by
    intro σ hσ
    by_cases hh : hitStep σ ps.st = true
    · exact .inl (.inr ⟨hσ, hh⟩)
    · have hhf : hitStep σ ps.st = false := Bool.eq_false_iff.mpr hh
      by_cases hc0 : choice σ = (0, 0)
      · exact .inl (.inl ⟨hσ, hc0, hhf⟩)
      · obtain ⟨hj, hk_mem, hsnd, _⟩ := greedyProbeChoice_ne_zero hk3 θ B_max ν_crit ps σ hQ hc0
        refine .inr (Set.mem_iUnion₂.mpr ⟨((σ h').1.1, (choice σ).1),
          Finset.mem_product.mpr ⟨hj, hk_mem⟩, hσ, Prod.ext rfl hsnd, hhf⟩)
  have hdisj : (↑P_jk : Set (CompartmentIdx d k × ℕ)).PairwiseDisjoint E_pos := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    refine Set.disjoint_left.mpr fun σ ⟨_, h1, _⟩ ⟨_, h2, _⟩ ↦ hne ?_
    have heq := h1.symm.trans h2
    have hk_eq : p₁.2 = p₂.2 := (Prod.ext_iff.mp heq).1
    have hj_eq : p₁.1 = p₂.1 :=
      injOn_torusStepToLattice hk3 h'.1.1 hp₁.1 hp₂.1 (Prod.ext_iff.mp heq).2
    exact Prod.ext hj_eq hk_eq
  have hhit_bd : μ.real E_hit ≤
      (8 * ((L_cap * B_max + 2 : ℕ) : ℝ) / (μ_D * (m : ℝ))) * μ.real E := by
    let S_hit := (rest ++ ps.st.rolloverGen.Q_next).toFinset
    have hsub_hit : E_hit ⊆ E ∩ {σ | σ h' ∈ S_hit} := by
      intro σ ⟨hσ, hh⟩
      change hitStep σ ps.st = true at hh
      rw [hitStep_def, hQ, decide_eq_true_eq] at hh
      exact ⟨hσ, List.mem_toFinset.mpr hh⟩
    have hlen_hit : #S_hit ≤ L_cap * B_max := by
      have h1 := List.toFinset_card_le (rest ++ ps.st.rolloverGen.Q_next)
      dsimp only [S_hit] at h1 ⊢
      have h2 : ps.st.rolloverGen.Q_cur.length + ps.st.rolloverGen.Q_next.length =
          ps.st.Q_cur.length + ps.st.Q_next.length := by
        simpa [StubState.totalQueue_def] using ps.st.rolloverGen_totalQueue
      rw [hQ, List.length_cons] at h2
      rw [List.length_append] at h1
      omega
    have hbd_hit := hsub_bd S_hit
    refine (measureReal_mono hsub_hit (measure_ne_top _ _)).trans (hbd_hit.trans ?_)
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      measureReal_nonneg
    have hnat : #S_hit + 1 ≤ L_cap * B_max + 2 := by omega
    have hreal : (#S_hit : ℝ) + 1 ≤ ((L_cap * B_max + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpos_bd : μ.real (⋃ p ∈ P_jk, E_pos p) ≤
      (1 - ν_crit.real {0} + 16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) / (μ_D * (m : ℝ))) *
        μ.real E := by
    rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _),
      Finset.sum_product]
    calc ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1, ∑ k_val ∈ Finset.Icc 1 B_max,
          μ.real (E_pos (j, k_val))
        ≤ ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1, ∑ k_val ∈ Finset.Icc 1 B_max,
            (stepOutcomeProb d ν_crit (k_val, torusStepToLattice hk3 h'.1.1 j) * μ.real E +
              (16 / (μ_D * (m : ℝ))) * μ.real E) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k_val hk_val ↦
            ((hm j hj).2.2.2.2 k_val hk_val).2.2
      _ = (∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1, ∑ k_val ∈ Finset.Icc 1 B_max,
            stepOutcomeProb d ν_crit (k_val, torusStepToLattice hk3 h'.1.1 j)) * μ.real E +
            ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1, ∑ k_val ∈ Finset.Icc 1 B_max,
              (16 / (μ_D * (m : ℝ))) * μ.real E := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = (1 - ν_crit.real {0} +
            16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) / (μ_D * (m : ℝ))) * μ.real E := by
          have hsum_k : ∑ k_val ∈ Finset.Icc 1 B_max, ν_crit.real {k_val} =
              1 - ν_crit.real {0} := by
            have h1 : ν_crit.real {0} + ∑ k_val ∈ Finset.Icc 1 B_max, ν_crit.real {k_val} = 1 := by
              rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
                (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _),
                ← measureReal_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
                  simp only [Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_Icc] at hx1 hx2
                  rcases hx2 with ⟨l, hl, rfl⟩; omega) .of_discrete (measure_ne_top _ _)
                  (measure_ne_top _ _)]
              have hset_eq : ({0} : Set ℕ) ∪ (⋃ k_val ∈ Finset.Icc 1 B_max, ({k_val} : Set ℕ)) =
                  (Set.Ioi B_max)ᶜ := by
                ext l; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
                  Finset.mem_Icc, exists_prop, exists_eq_right', Set.mem_compl_iff, Set.mem_Ioi]
                omega
              rw [hset_eq, probReal_compl_eq_one_sub .of_discrete, Measure.real, hν_crit_B,
                ENNReal.toReal_zero, sub_zero]
            linarith
          have hprob_sum : ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1,
              ∑ k_val ∈ Finset.Icc 1 B_max,
                stepOutcomeProb d ν_crit (k_val, torusStepToLattice hk3 h'.1.1 j) =
              1 - ν_crit.real {0} := by
            calc ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1, ∑ k_val ∈ Finset.Icc 1 B_max,
                  stepOutcomeProb d ν_crit (k_val, torusStepToLattice hk3 h'.1.1 j)
                = ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1, ∑ k_val ∈ Finset.Icc 1 B_max,
                    ν_crit.real {k_val} * (ProbabilityTheory.lazyLatticeStepMeasure d).real
                      {torusStepToLattice hk3 h'.1.1 j} :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                    stepOutcomeProb_def _ _ _
              _ = ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1, ∑ k_val ∈ Finset.Icc 1 B_max,
                    ν_crit.real {k_val} * (1 / (2 * (d : ℝ) + 1)) :=
                  Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k_val _ ↦ by
                    rw [lazyLatticeStepMeasure_real_torusStepToLattice hk3 hj]
              _ = ∑ j ∈ ProbabilityTheory.torusBall h'.1.1 1,
                    (1 - ν_crit.real {0}) * (1 / (2 * (d : ℝ) + 1)) :=
                  Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, hsum_k]
              _ = 1 - ν_crit.real {0} := by
                  rw [Finset.sum_const, torusBall_one_card_eq hk3 h'.1.1, nsmul_eq_mul]
                  push_cast
                  have hpos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
                  field_simp [hpos.ne']
          have herr_sum : ∑ _j ∈ ProbabilityTheory.torusBall h'.1.1 1,
              ∑ _k_val ∈ Finset.Icc 1 B_max, (16 / (μ_D * (m : ℝ))) * μ.real E =
              (16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) / (μ_D * (m : ℝ))) * μ.real E := by
            simp only [Finset.sum_const, Nat.card_Icc, torusBall_one_card_eq hk3 h'.1.1,
              nsmul_eq_mul]
            rw [show B_max + 1 - 1 = B_max by omega]
            push_cast; ring
          rw [hprob_sum, herr_sum]; ring
  have htot : μ.real E ≤ μ.real E_good0 + μ.real E_hit + μ.real (⋃ p ∈ P_jk, E_pos p) :=
    (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl))
  have herr_eq : err_step =
      (16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) / (μ_D * (m : ℝ))) +
        (8 * ((L_cap * B_max + 2 : ℕ) : ℝ) / (μ_D * (m : ℝ))) := by
    dsimp only [err_step]; ring
  have hlow : (ν_crit.real {0} - err_step) * μ.real E ≤ μ.real E_good0 := by
    rw [herr_eq]
    linarith [htot, hhit_bd, hpos_bd]
  by_cases h0 : ν_crit.real {0} - err_step ≤ 0
  · rw [max_eq_left h0, zero_mul]; exact measureReal_nonneg
  · rw [max_eq_right (le_of_not_ge h0)]; exact hlow

end GreedyPeel

end Papers.arxiv_2108_04112
