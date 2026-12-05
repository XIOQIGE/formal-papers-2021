module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Badin de Montjoye, "A Recursive
   Algorithm for Solving Simple Stochastic Games", arXiv:2110.01030,
   https://arxiv.org/abs/2110.01030. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01030.DecreasingFixedSet
public import Papers.arxiv_2110_01030.LinearProgram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

Concrete finite Simple Stochastic Games witnessing joint non-vacuity of the definitions and main
theorems of `Papers.arxiv_2110_01030`:

1. `mixedBinarySSG` (`Fin 7`): a binary SSG containing MAX, MIN, random (probabilities `1/2, 1/2`),
   and sink (`0, 1, 3/4`) vertices, together with a concrete `loopIters = 1`
   `DecreasingFixedSetTrace` witnessing `prop:u_not_empty`, `prop:t_decreasing`, `prop:switch`,
   repaired `thm:tripathi_super_switch`, `prop:local_optimality`, and exact values for Algorithms
   1 and 2.
2. `nonStoppingSSG` (`Fin 4`): a binary non-stopping SSG containing a `0`-value cycle between two
   MAX vertices, witnessing that the formalization requires no stopping hypothesis.
3. `degreeThreeSSG` (`Fin 4`): a genuine non-binary degree-`3` SSG (`HasDegreeLe 3 ∧ ¬ IsBinary`)
   witnessing Algorithm 1 on higher-degree games.
-/

public section

namespace Papers.arxiv_2110_01030

/-! ### 1. Binary SSG with MAX, MIN, random, and sink vertices (`Fin 7`) -/

/-- A 7-vertex binary SSG with:
* MAX vertices `0` (`outNbrs = {1, 3}`) and `1` (`outNbrs = {2, 4}`),
* MIN vertex `2` (`outNbrs = {5, 6}`),
* random vertex `3` (`outNbrs = {4, 5}`, transition probabilities `1/2, 1/2`),
* sink vertices `4` (`0`), `5` (`1`), and `6` (`3/4`). -/
def mixedBinarySSG : SSG (Fin 7) where
  kind
    | 0 | 1 => .max
    | 2 => .min
    | 3 => .random
    | 4 | 5 | 6 => .sink
  outNbrs
    | 0 => {1, 3}
    | 1 => {2, 4}
    | 2 => {5, 6}
    | 3 => {4, 5}
    | 4 | 5 | 6 => ∅
  two_le_card_max x hx := by fin_cases x <;> simp at hx ⊢
  two_le_card_min x hx := by fin_cases x <;> simp at hx ⊢
  prob x y :=
    if x = 3 then
      if y = 4 ∨ y = 5 then (1 / 2 : ℚ) else 0
    else 0
  prob_nonneg x y := by
    split_ifs <;> norm_num
  prob_eq_zero_of_not_mem x hx y hy := by
    fin_cases x <;> simp at hx
    fin_cases y <;> simp at hy ⊢
  sum_prob_random x hx := by
    fin_cases x <;> simp at hx
    norm_num
  sinkVal
    | 4 => 0
    | 5 => 1
    | 6 => 3 / 4
    | _ => 0
  sinkVal_nonneg x hx := by fin_cases x <;> simp at hx <;> norm_num
  sinkVal_le_one x hx := by fin_cases x <;> simp at hx <;> norm_num

theorem mixedBinarySSG_isBinary : mixedBinarySSG.IsBinary := by
  intro x hx
  fin_cases x <;> simp [mixedBinarySSG] at hx ⊢

theorem mixedBinarySSG_numMaxVertices : mixedBinarySSG.numMaxVertices = 2 := by
  rw [SSG.numMaxVertices_eq_card]
  have h : mixedBinarySSG.maxVertices = {0, 1} := by
    ext x
    fin_cases x <;> simp [SSG.mem_maxVertices, mixedBinarySSG]
  rw [h]
  decide

/-- Initial MAX strategy `σ₀ = (1, 4)` on `mixedBinarySSG` (value `0` at `0, 1`). -/
def mixedSigma0 : MaxStrategy mixedBinarySSG where
  choose x hx := if x = 0 then 1 else 4
  mem_outNbrs x hx := by fin_cases x <;> simp [mixedBinarySSG] at hx ⊢

/-- Intermediate MAX strategy `σ₁ = (3, 2)` on `mixedBinarySSG` (`v(0) = 1/2`, `v(1) = 3/4`). -/
def mixedSigma1 : MaxStrategy mixedBinarySSG where
  choose x hx := if x = 0 then 3 else 2
  mem_outNbrs x hx := by fin_cases x <;> simp [mixedBinarySSG] at hx ⊢

/-- Optimal MAX strategy `σ₂ = (1, 2)` on `mixedBinarySSG` (`v(0) = v(1) = 3/4`). -/
def mixedSigma2 : MaxStrategy mixedBinarySSG where
  choose x hx := if x = 0 then 1 else 2
  mem_outNbrs x hx := by fin_cases x <;> simp [mixedBinarySSG] at hx ⊢

private theorem mixed_maxValue_sinks_rand_min (σ : MaxStrategy mixedBinarySSG) :
    mixedBinarySSG.maxValue σ 4 = 0 ∧
    mixedBinarySSG.maxValue σ 5 = 1 ∧
    mixedBinarySSG.maxValue σ 6 = 3 / 4 ∧
    mixedBinarySSG.maxValue σ 3 = 1 / 2 ∧
    mixedBinarySSG.maxValue σ 2 = 3 / 4 := by
  have h4 : mixedBinarySSG.maxValue σ 4 = 0 := by
    rw [mixedBinarySSG.maxValue_sink σ (show mixedBinarySSG.kind 4 = .sink from rfl)]
    norm_num [mixedBinarySSG]
  have h5 : mixedBinarySSG.maxValue σ 5 = 1 := by
    rw [mixedBinarySSG.maxValue_sink σ (show mixedBinarySSG.kind 5 = .sink from rfl)]
    norm_num [mixedBinarySSG]
  have h6 : mixedBinarySSG.maxValue σ 6 = 3 / 4 := by
    rw [mixedBinarySSG.maxValue_sink σ (show mixedBinarySSG.kind 6 = .sink from rfl)]
    norm_num [mixedBinarySSG]
  have h3 : mixedBinarySSG.maxValue σ 3 = 1 / 2 := by
    rw [mixedBinarySSG.maxValue_random σ (show mixedBinarySSG.kind 3 = .random from rfl),
      Fin.sum_univ_seven, h4, h5]
    have hp0 : mixedBinarySSG.prob 3 0 = 0 := by decide
    have hp1 : mixedBinarySSG.prob 3 1 = 0 := by decide
    have hp2 : mixedBinarySSG.prob 3 2 = 0 := by decide
    have hp3 : mixedBinarySSG.prob 3 3 = 0 := by decide
    have hp4 : mixedBinarySSG.prob 3 4 = 1 / 2 := by norm_num [mixedBinarySSG]
    have hp5 : mixedBinarySSG.prob 3 5 = 1 / 2 := by norm_num [mixedBinarySSG]
    have hp6 : mixedBinarySSG.prob 3 6 = 0 := by decide
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6]
    norm_num
  have h2 : mixedBinarySSG.maxValue σ 2 = 3 / 4 := by
    rw [mixedBinarySSG.maxValue_min σ (show mixedBinarySSG.kind 2 = .min from rfl)]
    change min (mixedBinarySSG.maxValue σ 5) (mixedBinarySSG.maxValue σ 6) = 3 / 4
    rw [h5, h6]
    norm_num
  exact ⟨h4, h5, h6, h3, h2⟩

theorem mixedSigma0_maxValue :
    mixedBinarySSG.maxValue mixedSigma0 0 = 0 ∧
    mixedBinarySSG.maxValue mixedSigma0 1 = 0 := by
  obtain ⟨h4, _, _, _, _⟩ := mixed_maxValue_sinks_rand_min mixedSigma0
  have h1 : mixedBinarySSG.maxValue mixedSigma0 1 = 0 := by
    rw [mixedBinarySSG.maxValue_max mixedSigma0 (show mixedBinarySSG.kind 1 = .max from rfl)]
    simpa [mixedSigma0] using h4
  have h0 : mixedBinarySSG.maxValue mixedSigma0 0 = 0 := by
    rw [mixedBinarySSG.maxValue_max mixedSigma0 (show mixedBinarySSG.kind 0 = .max from rfl)]
    simpa [mixedSigma0] using h1
  exact ⟨h0, h1⟩

theorem mixedSigma1_maxValue :
    mixedBinarySSG.maxValue mixedSigma1 0 = 1 / 2 ∧
    mixedBinarySSG.maxValue mixedSigma1 1 = 3 / 4 := by
  obtain ⟨_, _, _, h3, h2⟩ := mixed_maxValue_sinks_rand_min mixedSigma1
  have h1 : mixedBinarySSG.maxValue mixedSigma1 1 = 3 / 4 := by
    rw [mixedBinarySSG.maxValue_max mixedSigma1 (show mixedBinarySSG.kind 1 = .max from rfl)]
    simpa [mixedSigma1] using h2
  have h0 : mixedBinarySSG.maxValue mixedSigma1 0 = 1 / 2 := by
    rw [mixedBinarySSG.maxValue_max mixedSigma1 (show mixedBinarySSG.kind 0 = .max from rfl)]
    simpa [mixedSigma1] using h3
  exact ⟨h0, h1⟩

theorem mixedSigma2_maxValue :
    mixedBinarySSG.maxValue mixedSigma2 0 = 3 / 4 ∧
    mixedBinarySSG.maxValue mixedSigma2 1 = 3 / 4 := by
  obtain ⟨_, _, _, _, h2⟩ := mixed_maxValue_sinks_rand_min mixedSigma2
  have h1 : mixedBinarySSG.maxValue mixedSigma2 1 = 3 / 4 := by
    rw [mixedBinarySSG.maxValue_max mixedSigma2 (show mixedBinarySSG.kind 1 = .max from rfl)]
    simpa [mixedSigma2] using h2
  have h0 : mixedBinarySSG.maxValue mixedSigma2 0 = 3 / 4 := by
    rw [mixedBinarySSG.maxValue_max mixedSigma2 (show mixedBinarySSG.kind 0 = .max from rfl)]
    simpa [mixedSigma2] using h1
  exact ⟨h0, h1⟩

theorem mixedSigma0_switchSet : mixedBinarySSG.switchSet mixedSigma0 = {0, 1} := by
  obtain ⟨h4, h5, h6, h3, h2⟩ := mixed_maxValue_sinks_rand_min mixedSigma0
  obtain ⟨h0, h1⟩ := mixedSigma0_maxValue
  ext x
  rw [mixedBinarySSG.mem_switchSet]
  match x with
  | 0 =>
    refine ⟨fun _ => by decide, fun _ => ⟨rfl, 3, by simp [mixedBinarySSG], by linarith⟩⟩
  | 1 =>
    refine ⟨fun _ => by decide, fun _ => ⟨rfl, 2, by simp [mixedBinarySSG], by linarith⟩⟩
  | 2 | 3 | 4 | 5 | 6 =>
    refine ⟨fun h => by simp [mixedBinarySSG] at h, fun h => by simp at h⟩

theorem mixedSigma1_switchSet : mixedBinarySSG.switchSet mixedSigma1 = {0} := by
  obtain ⟨h4, h5, h6, h3, h2⟩ := mixed_maxValue_sinks_rand_min mixedSigma1
  obtain ⟨h0, h1⟩ := mixedSigma1_maxValue
  ext x
  rw [mixedBinarySSG.mem_switchSet]
  match x with
  | 0 =>
    refine ⟨fun _ => by decide, fun _ => ⟨rfl, 1, by simp [mixedBinarySSG], by linarith⟩⟩
  | 1 =>
    refine ⟨fun ⟨_, y, hy, hlt⟩ => ?_, fun h => by simp at h⟩
    have hy' : y = 2 ∨ y = 4 := by simpa [mixedBinarySSG] using hy
    rcases hy' with rfl | rfl <;> linarith
  | 2 | 3 | 4 | 5 | 6 =>
    refine ⟨fun h => by simp [mixedBinarySSG] at h, fun h => by simp at h⟩

theorem mixedSigma2_switchSet : mixedBinarySSG.switchSet mixedSigma2 = ∅ := by
  obtain ⟨h4, h5, h6, h3, h2⟩ := mixed_maxValue_sinks_rand_min mixedSigma2
  obtain ⟨h0, h1⟩ := mixedSigma2_maxValue
  ext x
  rw [mixedBinarySSG.mem_switchSet]
  simp only [Finset.notMem_empty, iff_false]
  match x with
  | 0 =>
    rintro ⟨_, y, hy, hlt⟩
    have hy' : y = 1 ∨ y = 3 := by simpa [mixedBinarySSG] using hy
    rcases hy' with rfl | rfl <;> linarith
  | 1 =>
    rintro ⟨_, y, hy, hlt⟩
    have hy' : y = 2 ∨ y = 4 := by simpa [mixedBinarySSG] using hy
    rcases hy' with rfl | rfl <;> linarith
  | 2 | 3 | 4 | 5 | 6 =>
    rintro ⟨h, -⟩; simp [mixedBinarySSG] at h

theorem mixedSigma0_totalSwitch :
    mixedBinarySSG.totalSwitch mixedSigma0 = mixedSigma1 := by
  refine MaxStrategy.ext (funext fun x => funext fun hx => ?_)
  match x with
  | 0 =>
    have hmem : (0 : Fin 7) ∈ mixedBinarySSG.switchSet mixedSigma0 := by
      rw [mixedSigma0_switchSet]; decide
    have hne := mixedBinarySSG.totalSwitch_choose_ne_of_mem hx hmem
    have hout := (mixedBinarySSG.totalSwitch mixedSigma0).mem_outNbrs 0 hx
    have hout' : (mixedBinarySSG.totalSwitch mixedSigma0).choose 0 hx = 1 ∨
        (mixedBinarySSG.totalSwitch mixedSigma0).choose 0 hx = 3 := by
      simpa [mixedBinarySSG] using hout
    rcases hout' with h | h
    · exact absurd h hne
    · exact h
  | 1 =>
    have hmem : (1 : Fin 7) ∈ mixedBinarySSG.switchSet mixedSigma0 := by
      rw [mixedSigma0_switchSet]; decide
    have hne := mixedBinarySSG.totalSwitch_choose_ne_of_mem hx hmem
    have hout := (mixedBinarySSG.totalSwitch mixedSigma0).mem_outNbrs 1 hx
    have hout' : (mixedBinarySSG.totalSwitch mixedSigma0).choose 1 hx = 2 ∨
        (mixedBinarySSG.totalSwitch mixedSigma0).choose 1 hx = 4 := by
      simpa [mixedBinarySSG] using hout
    rcases hout' with h | h
    · exact h
    · exact absurd h hne
  | 2 | 3 | 4 | 5 | 6 =>
    simp [mixedBinarySSG] at hx

theorem mixedSigma1_totalSwitch :
    mixedBinarySSG.totalSwitch mixedSigma1 = mixedSigma2 := by
  refine MaxStrategy.ext (funext fun x => funext fun hx => ?_)
  match x with
  | 0 =>
    have hmem : (0 : Fin 7) ∈ mixedBinarySSG.switchSet mixedSigma1 := by
      rw [mixedSigma1_switchSet]; decide
    have hne := mixedBinarySSG.totalSwitch_choose_ne_of_mem hx hmem
    have hout := (mixedBinarySSG.totalSwitch mixedSigma1).mem_outNbrs 0 hx
    have hout' : (mixedBinarySSG.totalSwitch mixedSigma1).choose 0 hx = 1 ∨
        (mixedBinarySSG.totalSwitch mixedSigma1).choose 0 hx = 3 := by
      simpa [mixedBinarySSG] using hout
    rcases hout' with h | h
    · exact h
    · exact absurd h hne
  | 1 =>
    have hnot : (1 : Fin 7) ∉ mixedBinarySSG.switchSet mixedSigma1 := by
      rw [mixedSigma1_switchSet]; decide
    rw [mixedBinarySSG.totalSwitch_choose_of_not_mem hx hnot]
    rfl
  | 2 | 3 | 4 | 5 | 6 =>
    simp [mixedBinarySSG] at hx

/-- Concrete `loopIters = 1` execution trace of Algorithm 2 on `mixedBinarySSG`, non-vacuously
witnessing Proposition `prop:u_not_empty` (`S₀ \ S₁ = {1}`) and Proposition `prop:t_decreasing`
(`T₂ = {0} ⊂ {0, 1} = T₁`). -/
def mixedDFSTrace : mixedBinarySSG.DecreasingFixedSetTrace where
  loopIters := 1
  strategy
    | ⟨0, _⟩ => mixedSigma0
    | ⟨1, _⟩ => mixedSigma1
    | ⟨2, _⟩ => mixedSigma2
  step_zero := mixedSigma0_totalSwitch.symm
  switchSet_ne_empty i := by
    fin_cases i
    simp [mixedSigma1_switchSet]
  switchSet_last := mixedSigma2_switchSet
  step_agrees i := by
    fin_cases i
    intro x _ hx
    rw [mixedSigma1_totalSwitch]
  step_switchSet_subset i := by
    fin_cases i
    simp [mixedSigma2_switchSet]

theorem mixedDFSTrace_loopIters : mixedDFSTrace.loopIters = 1 := by
  rfl

/-- Joint non-vacuity witness on `mixedBinarySSG` exercising optimality, switch-set
characterization, LP feasibility, `prop:u_not_empty`, `prop:t_decreasing`, and both algorithms. -/
theorem mixedBinarySSG_joint_witness :
    mixedBinarySSG.IsBinary ∧
    mixedBinarySSG.IsOptimalMax mixedSigma2 ∧
    mixedBinarySSG.IsLPFeasibleForMax mixedSigma2 (mixedBinarySSG.maxValue mixedSigma2) ∧
    (mixedBinarySSG.switchSet mixedSigma0 \ mixedBinarySSG.switchSet mixedSigma1).Nonempty ∧
    mixedDFSTrace.fixedSet 2 ⊂ mixedDFSTrace.fixedSet 1 ∧
    (mixedBinarySSG.recursivePair).value 0 = 3 / 4 ∧
    (mixedBinarySSG.decreasingFixedSet mixedBinarySSG_isBinary).value 0 = 3 / 4 := by
  have hopt2 : mixedBinarySSG.IsOptimalMax mixedSigma2 :=
    (mixedBinarySSG.isOptimalMax_iff_switchSet_eq_empty mixedSigma2).mpr mixedSigma2_switchSet
  have hvalRP : (mixedBinarySSG.recursivePair).value = mixedBinarySSG.maxValue mixedSigma2 := by
    rw [mixedBinarySSG.recursivePair_value_eq]
    exact mixedBinarySSG.maxValue_eq_of_isOptimalMax mixedBinarySSG.recursivePair_isOptimalMax hopt2
  have hvalDFS : (mixedBinarySSG.decreasingFixedSet mixedBinarySSG_isBinary).value =
      mixedBinarySSG.maxValue mixedSigma2 := by
    rw [mixedBinarySSG.decreasingFixedSet_value_eq]
    exact mixedBinarySSG.maxValue_eq_of_isOptimalMax
      (mixedBinarySSG.decreasingFixedSet_isOptimalMax mixedBinarySSG_isBinary) hopt2
  let i0 : Fin mixedDFSTrace.loopIters := ⟨0, by rw [mixedDFSTrace_loopIters]; decide⟩
  have hu : (mixedBinarySSG.switchSet mixedSigma0 \
      mixedBinarySSG.switchSet mixedSigma1).Nonempty :=
    mixedDFSTrace.sdiff_switchSet_nonempty mixedBinarySSG_isBinary i0
  have ht : mixedDFSTrace.fixedSet 2 ⊂ mixedDFSTrace.fixedSet 1 := by
    have hsub := mixedDFSTrace.fixedSet_ssubset mixedBinarySSG_isBinary i0
    have h2 : (⟨i0.1 + 2, by omega⟩ : Fin (mixedDFSTrace.loopIters + 2)) = 2 := by
      apply Fin.ext
      change 2 = 2 % (mixedDFSTrace.loopIters + 2)
      rw [mixedDFSTrace_loopIters]
    have h1 : (⟨i0.1 + 1, by omega⟩ : Fin (mixedDFSTrace.loopIters + 2)) = 1 := by
      apply Fin.ext
      change 1 = 1 % (mixedDFSTrace.loopIters + 2)
      rw [mixedDFSTrace_loopIters]
    rwa [h2, h1] at hsub
  refine ⟨mixedBinarySSG_isBinary, hopt2, mixedBinarySSG.maxValue_isLPFeasibleForMax mixedSigma2,
    hu, ht, ?_, ?_⟩
  · rw [hvalRP]; exact mixedSigma2_maxValue.1
  · rw [hvalDFS]; exact mixedSigma2_maxValue.1

/-! ### 2. Non-stopping binary SSG with a `0`-value cycle (`Fin 4`) -/

/-- A 4-vertex binary **non-stopping** SSG: MAX vertices `0` (`{1, 2}`) and `1` (`{0, 3}`) can
form a sink-free `2`-cycle `0 ↔ 1`, while sinks `2` and `3` have payoffs `0` and `1`. -/
def nonStoppingSSG : SSG (Fin 4) where
  kind
    | 0 | 1 => .max
    | 2 | 3 => .sink
  outNbrs
    | 0 => {1, 2}
    | 1 => {0, 3}
    | 2 | 3 => ∅
  two_le_card_max x hx := by fin_cases x <;> simp at hx ⊢
  two_le_card_min x hx := by fin_cases x <;> simp at hx ⊢
  prob _ _ := 0
  prob_nonneg _ _ := le_refl 0
  prob_eq_zero_of_not_mem _ _ _ _ := rfl
  sum_prob_random x hx := by fin_cases x <;> simp at hx
  sinkVal
    | 2 => 0
    | 3 => 1
    | _ => 0
  sinkVal_nonneg x hx := by fin_cases x <;> simp at hx <;> norm_num
  sinkVal_le_one x hx := by fin_cases x <;> simp at hx <;> norm_num

/-- Non-stopping cyclic MAX strategy `0 → 1 → 0` on `nonStoppingSSG`. -/
def cycleSigma : MaxStrategy nonStoppingSSG where
  choose x hx := if x = 0 then 1 else 0
  mem_outNbrs x hx := by fin_cases x <;> simp [nonStoppingSSG] at hx ⊢

/-- Optimal MAX strategy `0 → 1 → 3` on `nonStoppingSSG`. -/
def exitSigma : MaxStrategy nonStoppingSSG where
  choose x hx := if x = 0 then 1 else 3
  mem_outNbrs x hx := by fin_cases x <;> simp [nonStoppingSSG] at hx ⊢

theorem nonStoppingSSG_isBinary : nonStoppingSSG.IsBinary := by
  intro x hx
  fin_cases x <;> simp [nonStoppingSSG] at hx ⊢

/-- On the non-stopping cycle `cycleSigma`, the value is `0` at both MAX vertices, while the
optimal value (computed by `decreasingFixedSet`) is `1`. -/
theorem nonStoppingSSG_witness :
    nonStoppingSSG.maxValue cycleSigma 0 = 0 ∧
    nonStoppingSSG.maxValue cycleSigma 1 = 0 ∧
    (nonStoppingSSG.decreasingFixedSet nonStoppingSSG_isBinary).value 0 = 1 := by
  have hcyc : ∀ x ∈ ({0, 1} : Finset (Fin 4)), nonStoppingSSG.maxValue cycleSigma x = 0 := by
    obtain ⟨τ, hτ⟩ := nonStoppingSSG.exists_bestResponseMin cycleSigma
    have hv := nonStoppingSSG.isBestResponseMin_iff_eq_maxValue.mp hτ
    intro x hx
    rw [← hv]
    refine nonStoppingSSG.strategyValue_eq_zero_of_closed_no_sink cycleSigma τ
      (A := ({0, 1} : Finset (Fin 4))) ?_ ?_ x hx
    · intro y hy
      fin_cases y <;> simp [nonStoppingSSG] at hy ⊢
    · intro y hy z hz
      have hkind : nonStoppingSSG.kind y = .max := by
        fin_cases y <;> simp [nonStoppingSSG] at hy ⊢
      rw [nonStoppingSSG.inducedChain_max cycleSigma τ hkind, PMF.pure_apply] at hz
      have hzeq : z = cycleSigma.choose y hkind := by
        by_contra hne
        exact hz (by simp [hne])
      subst hzeq
      fin_cases y <;> simp [cycleSigma] at hy ⊢
  have hexit : nonStoppingSSG.maxValue exitSigma 0 = 1 ∧
      nonStoppingSSG.maxValue exitSigma 1 = 1 := by
    have h3 : nonStoppingSSG.maxValue exitSigma 3 = 1 := by
      rw [nonStoppingSSG.maxValue_sink exitSigma (show nonStoppingSSG.kind 3 = .sink from rfl)]
      norm_num [nonStoppingSSG]
    have h1 : nonStoppingSSG.maxValue exitSigma 1 = 1 := by
      rw [nonStoppingSSG.maxValue_max exitSigma (show nonStoppingSSG.kind 1 = .max from rfl)]
      simpa [exitSigma] using h3
    have h0 : nonStoppingSSG.maxValue exitSigma 0 = 1 := by
      rw [nonStoppingSSG.maxValue_max exitSigma (show nonStoppingSSG.kind 0 = .max from rfl)]
      simpa [exitSigma] using h1
    exact ⟨h0, h1⟩
  have hoptExit : nonStoppingSSG.IsOptimalMax exitSigma := by
    rw [nonStoppingSSG.isOptimalMax_iff_switchSet_eq_empty]
    ext x
    rw [nonStoppingSSG.mem_switchSet]
    simp only [Finset.notMem_empty, iff_false]
    have h2 : nonStoppingSSG.maxValue exitSigma 2 = 0 := by
      rw [nonStoppingSSG.maxValue_sink exitSigma (show nonStoppingSSG.kind 2 = .sink from rfl)]
      norm_num [nonStoppingSSG]
    have h3 : nonStoppingSSG.maxValue exitSigma 3 = 1 := by
      rw [nonStoppingSSG.maxValue_sink exitSigma (show nonStoppingSSG.kind 3 = .sink from rfl)]
      norm_num [nonStoppingSSG]
    match x with
    | 0 =>
      rintro ⟨_, y, hy, hlt⟩
      have hy' : y = 1 ∨ y = 2 := by simpa [nonStoppingSSG] using hy
      rcases hy' with rfl | rfl <;> linarith [hexit.1, hexit.2]
    | 1 =>
      rintro ⟨_, y, hy, hlt⟩
      have hy' : y = 0 ∨ y = 3 := by simpa [nonStoppingSSG] using hy
      rcases hy' with rfl | rfl <;> linarith [hexit.1, hexit.2]
    | 2 | 3 =>
      rintro ⟨h, -⟩; simp [nonStoppingSSG] at h
  have hvalDFS : (nonStoppingSSG.decreasingFixedSet nonStoppingSSG_isBinary).value =
      nonStoppingSSG.maxValue exitSigma := by
    rw [nonStoppingSSG.decreasingFixedSet_value_eq]
    exact nonStoppingSSG.maxValue_eq_of_isOptimalMax
      (nonStoppingSSG.decreasingFixedSet_isOptimalMax nonStoppingSSG_isBinary) hoptExit
  refine ⟨hcyc 0 (by simp), hcyc 1 (by simp), ?_⟩
  rw [hvalDFS]
  exact hexit.1

/-! ### 3. Non-binary degree-`3` SSG (`Fin 4`) -/

/-- A 4-vertex non-binary degree-`3` SSG with MAX vertex `0` choosing among sinks `1` (`0`),
`2` (`1/2`), and `3` (`1`). -/
def degreeThreeSSG : SSG (Fin 4) where
  kind
    | 0 => .max
    | 1 | 2 | 3 => .sink
  outNbrs
    | 0 => {1, 2, 3}
    | 1 | 2 | 3 => ∅
  two_le_card_max x hx := by fin_cases x <;> simp at hx ⊢
  two_le_card_min x hx := by fin_cases x <;> simp at hx ⊢
  prob _ _ := 0
  prob_nonneg _ _ := le_refl 0
  prob_eq_zero_of_not_mem _ _ _ _ := rfl
  sum_prob_random x hx := by fin_cases x <;> simp at hx
  sinkVal
    | 1 => 0
    | 2 => 1 / 2
    | 3 => 1
    | _ => 0
  sinkVal_nonneg x hx := by fin_cases x <;> simp at hx <;> norm_num
  sinkVal_le_one x hx := by fin_cases x <;> simp at hx <;> norm_num

/-- Non-vacuity witness for Algorithm 1 on a genuine non-binary degree-`3` SSG. -/
theorem degreeThreeSSG_witness :
    degreeThreeSSG.HasDegreeLe 3 ∧
    ¬ degreeThreeSSG.IsBinary ∧
    (degreeThreeSSG.recursivePair).value 0 = 1 := by
  have hd3 : degreeThreeSSG.HasDegreeLe 3 := by
    intro x hx
    fin_cases x <;> simp [degreeThreeSSG] at hx ⊢
  have hnotbin : ¬ degreeThreeSSG.IsBinary := by
    intro hbin
    have h := hbin 0 rfl
    simp [degreeThreeSSG] at h
  let σOpt : MaxStrategy degreeThreeSSG :=
    ⟨fun _ _ => 3, fun x hx => by fin_cases x <;> simp [degreeThreeSSG] at hx ⊢⟩
  have h1 : degreeThreeSSG.maxValue σOpt 1 = 0 := by
    rw [degreeThreeSSG.maxValue_sink σOpt (show degreeThreeSSG.kind 1 = .sink from rfl)]
    norm_num [degreeThreeSSG]
  have h2 : degreeThreeSSG.maxValue σOpt 2 = 1 / 2 := by
    rw [degreeThreeSSG.maxValue_sink σOpt (show degreeThreeSSG.kind 2 = .sink from rfl)]
    norm_num [degreeThreeSSG]
  have h3 : degreeThreeSSG.maxValue σOpt 3 = 1 := by
    rw [degreeThreeSSG.maxValue_sink σOpt (show degreeThreeSSG.kind 3 = .sink from rfl)]
    norm_num [degreeThreeSSG]
  have h0 : degreeThreeSSG.maxValue σOpt 0 = 1 := by
    rw [degreeThreeSSG.maxValue_max σOpt (show degreeThreeSSG.kind 0 = .max from rfl)]
    simpa [σOpt] using h3
  have hopt : degreeThreeSSG.IsOptimalMax σOpt := by
    rw [degreeThreeSSG.isOptimalMax_iff_switchSet_eq_empty]
    ext x
    rw [degreeThreeSSG.mem_switchSet]
    simp only [Finset.notMem_empty, iff_false]
    match x with
    | 0 =>
      rintro ⟨_, y, hy, hlt⟩
      have hy' : y = 1 ∨ y = 2 ∨ y = 3 := by simpa [degreeThreeSSG] using hy
      rcases hy' with rfl | rfl | rfl <;> linarith
    | 1 | 2 | 3 =>
      rintro ⟨h, -⟩; simp [degreeThreeSSG] at h
  have hvalRP : (degreeThreeSSG.recursivePair).value = degreeThreeSSG.maxValue σOpt := by
    rw [degreeThreeSSG.recursivePair_value_eq]
    exact degreeThreeSSG.maxValue_eq_of_isOptimalMax degreeThreeSSG.recursivePair_isOptimalMax hopt
  refine ⟨hd3, hnotbin, ?_⟩
  rw [hvalRP]
  exact h0

end Papers.arxiv_2110_01030
