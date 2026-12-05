module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.Defs

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Markov Chain Recurrent Set, Unique Indexing, and Transience (Lemma 8)

Formalization of Section V (`\label{prop:transient}`, Lemma 8) of
`AgeVSenergy.tex` (`arXiv:2108.06007v1`): the recurrent state set
`\tilde{\mathcal{A}}`, canonical `j`-indexing `recurrentStateAt`, one-step and multi-step closure
of `\tilde{\mathcal{A}}`, transience of all states in `\mathcal{A} \setminus \tilde{\mathcal{A}}`,
and basic `AoIState` summability/Fubini utilities used in stationary-distribution and taboo
potential analysis, under standard Lean axioms.

## Main declarations

- **Recurrent set and unique indexing**: `recurrentStates`, `recurrentStates_def`,
  `mem_recurrentStates_iff`, `recurrentStateAt`, `recurrentStateAt_def`, `recurrentStateAt_aoiR`,
  `recurrentStateAt_aoiT_of_le`, `recurrentStateAt_aoiT_of_gt`, `recurrentStateAt_mem`,
  `eq_recurrentStateAt_of_mem`, `recurrentStateAt_aoiT_eq_iff`.
- **Closure and transience (`\label{prop:transient}`, Lemma 8)**: `stepProb`, `stepProb_def`,
  `stepProb_apply`, `stepProb_zero`, `recurrentStates_closed`, `stateDistAt_mem_recurrentStates`,
  `stepProb_transient_eq_zero`, `tsum_stepProb_transient_eq_one`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section V
`\label{sec:solve}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Recurrent State Set and Unique `j`-Indexing -/

/-- Recurrent state set `\tilde{\mathcal{A}}` induced by thresholds `(θ_t, θ_r)`. -/
def recurrentStates (θT θR : ℕ) : Set AoIState :=
  {x : AoIState | (x.aoiR ≤ θR ∧ x.aoiT = x.aoiR) ∨
    (θR < x.aoiR ∧ x.aoiT ≤ θT ∧ ∃ k : ℕ, x.aoiR = θR + k * θT + x.aoiT)}

theorem recurrentStates_def (θT θR : ℕ) :
    recurrentStates θT θR =
      {x : AoIState | (x.aoiR ≤ θR ∧ x.aoiT = x.aoiR) ∨
        (θR < x.aoiR ∧ x.aoiT ≤ θT ∧ ∃ k : ℕ, x.aoiR = θR + k * θT + x.aoiT)} := by
  unfold recurrentStates; rfl

@[simp]
theorem mem_recurrentStates_iff (θT θR : ℕ) (x : AoIState) :
    x ∈ recurrentStates θT θR ↔
      (x.aoiR ≤ θR ∧ x.aoiT = x.aoiR) ∨
        (θR < x.aoiR ∧ x.aoiT ≤ θT ∧ ∃ k : ℕ, x.aoiR = θR + k * θT + x.aoiT) := by
  rw [recurrentStates_def]; rfl

/-- Canonical state in `\tilde{\mathcal{A}}` uniquely indexed by receiver AoI `j ≥ 1`. -/
def recurrentStateAt (θT θR : ℕ) (hT : 1 ≤ θT) (_hTR : θT ≤ θR) (j : ℕ) (hj : 1 ≤ j) :
    AoIState :=
  if h : j ≤ θR then ⟨j, j, hj, le_rfl⟩
  else ⟨(j - θR - 1) % θT + 1, j, Nat.succ_pos _, by
    have := Nat.mod_le (j - θR - 1) θT; omega⟩

theorem recurrentStateAt_def (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR) (j : ℕ) (hj : 1 ≤ j) :
    recurrentStateAt θT θR hT hTR j hj =
      if h : j ≤ θR then ⟨j, j, hj, le_rfl⟩
      else ⟨(j - θR - 1) % θT + 1, j, Nat.succ_pos _, by
        have := Nat.mod_le (j - θR - 1) θT; omega⟩ := by
  unfold recurrentStateAt; rfl

@[simp, grind =]
theorem recurrentStateAt_aoiR (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR) (j : ℕ) (hj : 1 ≤ j) :
    (recurrentStateAt θT θR hT hTR j hj).aoiR = j := by
  rw [recurrentStateAt_def]; split_ifs <;> rfl

@[simp, grind =]
theorem recurrentStateAt_aoiT_of_le (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR)
    {j : ℕ} (hj : 1 ≤ j) (h : j ≤ θR) :
    (recurrentStateAt θT θR hT hTR j hj).aoiT = j := by
  simp [recurrentStateAt_def, h]

@[simp, grind =]
theorem recurrentStateAt_aoiT_of_gt (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR)
    {j : ℕ} (hj : 1 ≤ j) (h : θR < j) :
    (recurrentStateAt θT θR hT hTR j hj).aoiT = (j - θR - 1) % θT + 1 := by
  simp [recurrentStateAt_def, not_le.mpr h]

/-- Every indexed state `recurrentStateAt θT θR hT hTR j hj` belongs to `\tilde{\mathcal{A}}`. -/
theorem recurrentStateAt_mem (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR) (j : ℕ) (hj : 1 ≤ j) :
    recurrentStateAt θT θR hT hTR j hj ∈ recurrentStates θT θR := by
  rw [mem_recurrentStates_iff]; by_cases h : j ≤ θR
  · exact Or.inl ⟨by simp [h], by simp [h]⟩
  · have hgt : θR < j := not_le.mp h
    refine Or.inr ⟨by simp [hgt], ?_, (j - θR - 1) / θT, ?_⟩
    · rw [recurrentStateAt_aoiT_of_gt θT θR hT hTR hj hgt]; exact Nat.mod_lt _ hT
    · rw [recurrentStateAt_aoiR, recurrentStateAt_aoiT_of_gt θT θR hT hTR hj hgt]
      have := Nat.div_add_mod (j - θR - 1) θT; rw [mul_comm] at this; omega

/-- Every state in `\tilde{\mathcal{A}}` equals `recurrentStateAt` at its `aoiR` coordinate. -/
theorem eq_recurrentStateAt_of_mem (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR)
    {x : AoIState} (hx : x ∈ recurrentStates θT θR) :
    x = recurrentStateAt θT θR hT hTR x.aoiR x.one_le_aoiR := by
  rw [mem_recurrentStates_iff] at hx; have hx1 := x.one_le_aoiT; ext
  · rcases hx with ⟨hR, hT_eq⟩ | ⟨hR, hT_le, k, hk⟩
    · rw [recurrentStateAt_aoiT_of_le θT θR hT hTR x.one_le_aoiR hR, hT_eq]
    · rw [recurrentStateAt_aoiT_of_gt θT θR hT hTR x.one_le_aoiR hR,
        show x.aoiR - θR - 1 = (x.aoiT - 1) + k * θT by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [recurrentStateAt_aoiR]

/-- Characterization of the `aoiT` coordinate of `recurrentStateAt` above `θR`. -/
theorem recurrentStateAt_aoiT_eq_iff {θT θR j r : ℕ} (hT : 1 ≤ θT) (hTR : θT ≤ θR)
    (hgt : θR < j) (hr1 : 1 ≤ r) (hrT : r ≤ θT) :
    (recurrentStateAt θT θR hT hTR j (by omega)).aoiT = r ↔
      ∃ m : ℕ, j = θR + m * θT + r := by
  rw [recurrentStateAt_aoiT_of_gt θT θR hT hTR (by omega) hgt]; constructor
  · intro h; refine ⟨(j - θR - 1) / θT, ?_⟩
    have := Nat.div_add_mod (j - θR - 1) θT; rw [mul_comm] at this; omega
  · rintro ⟨m, hm⟩; rw [show j - θR - 1 = (r - 1) + m * θT by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega

/-! ### Transience of `\mathcal{A} \setminus \tilde{\mathcal{A}}` (Lemma 8, `prop:transient`) -/

/-- `n`-step transition probability `P^n(x, y)` under deterministic stationary policy `μ`. -/
noncomputable def stepProb (params : StatusUpdateParams) (μ : DeterministicPolicy)
    (x y : AoIState) (n : ℕ) : ℝ :=
  (stateDistAt params.p params.hp0.le params.hp1.le μ.toMarkov x n y).toReal

theorem stepProb_def (params : StatusUpdateParams) (μ : DeterministicPolicy)
    (x y : AoIState) (n : ℕ) :
    stepProb params μ x y n =
      (stateDistAt params.p params.hp0.le params.hp1.le μ.toMarkov x n y).toReal := by
  unfold stepProb; rfl

@[simp]
theorem stepProb_apply (params : StatusUpdateParams) (μ : DeterministicPolicy)
    (x y : AoIState) (n : ℕ) :
    stepProb params μ x y n =
      (stateDistAt params.p params.hp0.le params.hp1.le μ.toMarkov x n y).toReal := by
  rw [stepProb_def]

/-- Zero-step transition probability is the Kronecker delta `if y = x then 1 else 0`. -/
theorem stepProb_zero (params : StatusUpdateParams) (μ : DeterministicPolicy) (x y : AoIState) :
    stepProb params μ x y 0 = if y = x then 1 else 0 := by
  classical
  rw [stepProb_apply, stateDistAt_zero, PMF.pure_apply]; split_ifs <;> simp

private lemma exists_prev_of_stateDistAt_succ_ne_zero {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {μ : DeterministicPolicy} {x y : AoIState} {n : ℕ}
    (hy : stateDistAt p hp0 hp1 μ.toMarkov x (n + 1) y ≠ 0) :
    ∃ z : AoIState, stateDistAt p hp0 hp1 μ.toMarkov x n z ≠ 0 ∧
      transitionPMF p hp0 hp1 z (μ z) y ≠ 0 := by
  rw [stateDistAt_succ, PMF.bind_apply] at hy; by_contra h; push Not at h; apply hy
  rw [tsum_eq_zero_iff]; intro z; by_cases hz : stateDistAt p hp0 hp1 μ.toMarkov x n z = 0 <;>
    simp [hz, h z]

private lemma toPolicy_ne_senseOnly (tp : ThresholdPolicy) (z : AoIState) :
    tp.toPolicy z ≠ .senseOnly := by
  by_cases hR : z.aoiR < tp.θR
  · by_cases hT : z.aoiT < tp.θSub z.aoiR
    · rw [tp.toPolicy_retransmit_of_lt hR hT]; decide
    · rw [tp.toPolicy_sleep_of_lt hR (not_lt.mp hT)]; decide
  · by_cases hT : z.aoiT < tp.θT
    · rw [tp.toPolicy_retransmit_of_ge (not_lt.mp hR) hT]; decide
    · rw [tp.toPolicy_senseTransmit_of_ge (not_lt.mp hR) (not_lt.mp hT)]; decide

private lemma aoiT_lt_θT_of_toPolicy_retransmit {tp : ThresholdPolicy} {x : AoIState}
    (h : tp.toPolicy x = .retransmit) : x.aoiT < tp.θT := by
  by_cases hR : x.aoiR < tp.θR
  · by_cases hTs : x.aoiT < tp.θSub x.aoiR
    · exact lt_of_lt_of_le hTs (tp.θSub_le_θT x.aoiR x.one_le_aoiR hR)
    · rw [tp.toPolicy_sleep_of_lt hR (not_lt.mp hTs)] at h; cases h
  · by_cases hTl : x.aoiT < tp.θT
    · exact hTl
    · rw [tp.toPolicy_senseTransmit_of_ge (not_lt.mp hR) (not_lt.mp hTl)] at h; cases h

private lemma transition_to_recurrent_or_succ_aoiR (params : StatusUpdateParams)
    (tp : ThresholdPolicy) {z y : AoIState}
    (hzy : transitionPMF params.p params.hp0.le params.hp1.le z (tp.toPolicy z) y ≠ 0) :
    y ∈ recurrentStates tp.θT tp.θR ∨
      (y.aoiR = z.aoiR + 1 ∧
        ((y = z.stepSleep ∧ (z.aoiR < tp.θR ∨ z.aoiT < tp.θT)) ∨
         (y = z.stepSenseOnly ∧ tp.θR ≤ z.aoiR ∧ tp.θT ≤ z.aoiT))) := by
  have hT1 := tp.one_le_θT; have hTR := tp.θT_le_θR
  have hout : y = z.ofNextSlotAges (tp.toPolicy z).sense (tp.toPolicy z).transmit true ∨
      y = z.ofNextSlotAges (tp.toPolicy z).sense (tp.toPolicy z).transmit false := by
    rw [transitionPMF_def, twoPointPMF_apply] at hzy
    by_cases h1 : y = z.ofNextSlotAges (tp.toPolicy z).sense (tp.toPolicy z).transmit true
    · exact Or.inl h1
    · by_cases h2 : y = z.ofNextSlotAges (tp.toPolicy z).sense (tp.toPolicy z).transmit false
      · exact Or.inr h2
      · simp [h1, h2] at hzy
  have hltR : tp.toPolicy z = .sleep → z.aoiR < tp.θR := fun hpol ↦ by
    by_contra hge; by_cases hT : z.aoiT < tp.θT
    · rw [tp.toPolicy_retransmit_of_ge (not_lt.mp hge) hT] at hpol; cases hpol
    · rw [tp.toPolicy_senseTransmit_of_ge (not_lt.mp hge) (not_lt.mp hT)] at hpol; cases hpol
  rcases hout with rfl | rfl <;> cases hpol : tp.toPolicy z
  · exact Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl (hltR hpol)⟩⟩
  · have := aoiT_lt_θT_of_toPolicy_retransmit hpol; exact Or.inl (Or.inl ⟨by simp; omega, rfl⟩)
  · exact absurd hpol (toPolicy_ne_senseOnly tp z)
  · exact Or.inl (Or.inl ⟨by simp; omega, rfl⟩)
  · exact Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl (hltR hpol)⟩⟩
  · exact Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inr (aoiT_lt_θT_of_toPolicy_retransmit hpol)⟩⟩
  · exact absurd hpol (toPolicy_ne_senseOnly tp z)
  · have hgeR : tp.θR ≤ z.aoiR := by
      by_contra hR; by_cases hT : z.aoiT < tp.θSub z.aoiR
      · rw [tp.toPolicy_retransmit_of_lt (not_le.mp hR) hT] at hpol; cases hpol
      · rw [tp.toPolicy_sleep_of_lt (not_le.mp hR) (not_lt.mp hT)] at hpol; cases hpol
    have hgeT : tp.θT ≤ z.aoiT := by
      by_contra hT; rw [tp.toPolicy_retransmit_of_ge hgeR (not_le.mp hT)] at hpol; cases hpol
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, hgeR, hgeT⟩⟩

/-- Under any `ThresholdPolicy`, `\tilde{\mathcal{A}}` is closed under one-step transitions. -/
theorem recurrentStates_closed (params : StatusUpdateParams) (tp : ThresholdPolicy)
    {x y : AoIState} (hx : x ∈ recurrentStates tp.θT tp.θR)
    (hy : transitionPMF params.p params.hp0.le params.hp1.le x (tp.toPolicy x) y ≠ 0) :
    y ∈ recurrentStates tp.θT tp.θR := by
  rcases transition_to_recurrent_or_succ_aoiR params tp hy with hmem | ⟨_, hcase⟩
  · exact hmem
  · have hT1 := tp.one_le_θT; have hTR := tp.θT_le_θR; rw [mem_recurrentStates_iff] at hx ⊢
    rcases hcase with ⟨rfl, hR | hT⟩ | ⟨rfl, hge, hT⟩
    · rcases hx with ⟨_, hEq⟩ | ⟨_, _⟩
      · exact Or.inl ⟨by simp; omega, by simp [hEq]⟩
      · omega
    · rcases hx with ⟨hR_le, hEq⟩ | ⟨hgt, _, k, hk⟩
      · by_cases hR : x.aoiR + 1 ≤ tp.θR
        · exact Or.inl ⟨by simp [hR], by simp [hEq]⟩
        · exact Or.inr ⟨by simp; omega, by simp [hEq]; omega, 0, by simp [hEq]; omega⟩
      · exact Or.inr ⟨by simp; omega, by simp; omega, k, by simp [hk]; omega⟩
    · rcases hx with ⟨hR_le, _⟩ | ⟨_, hT_le, k, hk⟩
      · exact Or.inr ⟨by simp; omega, hT1, 0, by simp; omega⟩
      · have hTeq := le_antisymm hT_le hT
        exact Or.inr ⟨by simp; omega, hT1, k + 1, by simp [hk, hTeq, add_mul]; omega⟩

/-- Under any `ThresholdPolicy`, `\tilde{\mathcal{A}}` is closed under `n`-step transitions. -/
theorem stateDistAt_mem_recurrentStates (params : StatusUpdateParams) (tp : ThresholdPolicy)
    {x y : AoIState} {n : ℕ} (hx : x ∈ recurrentStates tp.θT tp.θR)
    (hy : stateDistAt params.p params.hp0.le params.hp1.le tp.toPolicy.toMarkov x n y ≠ 0) :
    y ∈ recurrentStates tp.θT tp.θR := by
  induction n generalizing y with
  | zero =>
    rw [stateDistAt_zero] at hy; by_cases hyx : y = x
    · exact hyx ▸ hx
    · exact False.elim (hy (by simp [PMF.pure_apply, hyx]))
  | succ m ih =>
    obtain ⟨z, hz, hzy⟩ := exists_prev_of_stateDistAt_succ_ne_zero hy
    exact recurrentStates_closed params tp (ih hz) hzy

private lemma stateDistAt_not_mem_recurrentStates (params : StatusUpdateParams)
    (tp : ThresholdPolicy) {x y : AoIState} {n : ℕ}
    (hy : stateDistAt params.p params.hp0.le params.hp1.le tp.toPolicy.toMarkov x n y ≠ 0)
    (hynot : y ∉ recurrentStates tp.θT tp.θR) :
    x ∉ recurrentStates tp.θT tp.θR ∧ y.aoiR = x.aoiR + n := by
  induction n generalizing y with
  | zero =>
    rw [stateDistAt_zero] at hy; by_cases hyx : y = x
    · subst hyx; exact ⟨hynot, rfl⟩
    · exact False.elim (hy (by simp [PMF.pure_apply, hyx]))
  | succ m ih =>
    obtain ⟨z, hz, hzy⟩ := exists_prev_of_stateDistAt_succ_ne_zero hy
    have hznot : z ∉ recurrentStates tp.θT tp.θR :=
      fun hmem ↦ hynot (recurrentStates_closed params tp hmem hzy)
    rcases transition_to_recurrent_or_succ_aoiR params tp hzy with hmem | ⟨hyz, _⟩
    · exact False.elim (hynot hmem)
    · obtain ⟨hxnot, hzx⟩ := ih hz hznot; exact ⟨hxnot, by omega⟩

/-- Lemma 8, return-probability vanishing: for any transient state
`x ∉ \tilde{\mathcal{A}}` and any `n ≥ 1`, the `n`-step return probability to `x` is `0`. -/
theorem stepProb_transient_eq_zero (params : StatusUpdateParams) (tp : ThresholdPolicy)
    {x : AoIState} (hx : x ∉ recurrentStates tp.θT tp.θR) {n : ℕ} (hn : 1 ≤ n) :
    stepProb params tp.toPolicy x x n = 0 := by
  rw [stepProb_apply]
  have hne : stateDistAt params.p params.hp0.le params.hp1.le tp.toPolicy.toMarkov x n x = 0 := by
    by_contra h; obtain ⟨_, heq⟩ := stateDistAt_not_mem_recurrentStates params tp h hx; omega
  simp [hne]

/-- Lemma 8, finite expected visit count: for any transient state
`x ∉ \tilde{\mathcal{A}}`, the expected number of visits `∑' n, P^n(x, x)` equals `1`. -/
theorem tsum_stepProb_transient_eq_one (params : StatusUpdateParams) (tp : ThresholdPolicy)
    {x : AoIState} (hx : x ∉ recurrentStates tp.θT tp.θR) :
    ∑' n : ℕ, stepProb params tp.toPolicy x x n = 1 := by
  rw [show (fun n : ℕ ↦ stepProb params tp.toPolicy x x n) =
      fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 from funext fun n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      rw [ite_eq_right_iff.mpr (by omega)]
      exact stepProb_transient_eq_zero params tp hx (Nat.succ_pos m), tsum_ite_eq]

/-! ### Shared `AoIState` Fubini and Summability Helpers -/

theorem finite_aoiState_aoiR_le (N : ℕ) : Set.Finite {x : AoIState | x.aoiR ≤ N} := by
  let emb : {x : AoIState | x.aoiR ≤ N} → Fin (N + 1) × Fin (N + 1) := fun x ↦
    (⟨x.1.aoiT, by have := x.1.aoiT_le_aoiR; have h2 : x.1.aoiR ≤ N := x.2; omega⟩,
     ⟨x.1.aoiR, by have h2 : x.1.aoiR ≤ N := x.2; omega⟩)
  exact @Set.toFinite _ _ (Finite.of_injective emb fun a b h ↦ Subtype.ext (AoIState.ext
    (congrArg (Fin.val ∘ Prod.fst) h) (congrArg (Fin.val ∘ Prod.snd) h)))

theorem summable_of_aoiR_gt_eq_zero {f : AoIState → ℝ} {N : ℕ}
    (hf : ∀ x, N < x.aoiR → f x = 0) : Summable f :=
  summable_of_hasFiniteSupport ((finite_aoiState_aoiR_le N).subset fun x hx ↦
    not_lt.mp fun hlt ↦ hx (hf x hlt))

theorem tsum_comm_of_aoiR_le {F : AoIState → AoIState → ℝ} {N₁ N₂ : ℕ}
    (hF : ∀ x y, F x y ≠ 0 → x.aoiR ≤ N₁ ∧ y.aoiR ≤ N₂) :
    (∑' x : AoIState, ∑' y : AoIState, F x y) = ∑' y : AoIState, ∑' x : AoIState, F x y :=
  Summable.tsum_comm <| summable_of_hasFiniteSupport <|
    ((finite_aoiState_aoiR_le N₂).prod (finite_aoiState_aoiR_le N₁)).subset fun q hq ↦ by
      have h := hF q.2 q.1 hq; exact ⟨h.2, h.1⟩

end Papers.arxiv_2108_06007
