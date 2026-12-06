module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav M. Pawar, Amir Leshem, "Distributed
   Deep Reinforcement Learning for Collaborative Spectrum Sharing", arXiv:2104.02059 (v1),
   https://arxiv.org/abs/2104.02059. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Deterministic Distributed Deep Reinforcement Learning (D3RL)

This module formalizes the Deterministic Distributed Deep Reinforcement Learning (D3RL)
architecture, selection and training algorithms, ALOHA load estimation, computational complexity,
and top-$M$ equalized-utility congestion equilibrium theory from Section I, Section IV, and
Section V of Pranav M. Pawar and Amir Leshem, *"Distributed Deep Reinforcement Learning for
Collaborative Spectrum Sharing"* (`arXiv:2104.02059v1`).

## Main declarations

- **Dueling value and advantage architecture (Section IV-A & Figure 1)**: `duelingQValue`,
  `centeredDuelingQValue`, `duelingQValue_sub_duelingQValue`, `duelingQValue_le_duelingQValue_iff`,
  `centeredDuelingQValue_sub_centeredDuelingQValue`, `sum_centeredDuelingQValue_eq`.
- **Top-$M$ channel selection and least-loaded ALOHA strategy (Section IV-B, Algorithm 1, Figure 2,
  & Equation 7)**: `IsTopMChannelSet`, `exists_isTopMChannelSet`, `topMChannelFinset`,
  `IsLeastLoadedIn`, `exists_isLeastLoadedIn`, `selectLeastLoadedChannel`, `d3rlStrategy`,
  `d3rlStrategy_weights_zero`, `d3rlStrategy_weights_succ_self`,
  `d3rlStrategy_weights_succ_of_ne`.
- **ALOHA outcome probabilities (Section IV-B, Equations 8–10)**: `alohaProbNT`, `alohaProbSucc`,
  `alohaProbColl`, `alohaOutcomeSimplex`, `alohaProbNT_add_alohaProbSucc_add_alohaProbColl`,
  `alohaProbSucc_div_eq`, `alohaProbSucc_strictAntiOn`, `alohaProbColl_strictMonoOn`,
  `isLeastLoadedIn_iff_max_alohaProbSucc`.
- **Distributed Double Q-learning target update (Section IV-B & IV-D, Algorithm 2)**:
  `IsGreedyAction`, `doubleQTarget`, `doubleQTarget_sync_eq_max`, `doubleQ_eval_le_max`,
  `doubleQ_eval_lt_max_of_not_isGreedyAction`, `doubleQTarget_le_singleQTarget`.
- **ALOHA load estimation (Section IV-C, Equations 11–12)**: `alohaSuccessRatio`, `estimatedLoad`,
  `estimatedLoad_eq_of_ratio_eq`, `estimatedLoad_eq_of_ratio_mem_Ico`, `estimatedLoad_self`,
  `estimatedLoad_anti_of_le`, `one_le_estimatedLoad`.
- **Computational complexity and simulation regimes (Section IV-E & Section V, Equation 13 &
  Tables I–II)**: `topMSelectionComplexity`, `dqnStepComplexity`, `d3rlStepComplexity`,
  `d3rlTrainingComplexity`, `topMSelectionComplexity_tableI_50`,
  `topMSelectionComplexity_tableI_25`, `d3rlStepComplexity_eight_eq_two_add`,
  `d3rlStepComplexity_tableI_50_diff`, `d3rlStepComplexity_tableII_50` (asymptotic `IsBigO` /
  `IsTheta` bounds are in `Papers/arxiv_2104_02059/Complexity.lean`).
- **Top-$M$ equalized-utility game and congestion equilibrium (Section I & Section IV)**:
  `pureChannelLoad`, `otherChannelLoad`, `topMEqualizedUtility`,
  `isBestResponseOn_topMEqualizedUtility_iff_isLeastLoadedIn`, `quadraticLoadSum`,
  `congestionPotential`, `quadraticLoadSum_update_sub`, `congestionPotential_update_sub`,
  `isNashEquilibriumOn_topMEqualizedUtility_iff_quadraticLoadSum_le`,
  `exists_isNashEquilibriumOn_topMEqualizedUtility`, `sum_pureChannelLoad`,
  `sq_numUsers_le_mul_quadraticLoadSum`, `isNashEquilibriumOn_of_balanced_load`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.02059v1`):

- Section I (`main.tex:76–83, 162–165, 358`): top-$M$ strategy restriction, equalized
  best-$M$ channel utility intuition, least-loaded channel selection, and balanced-load equilibrium.
- Section IV-A & Figure 1 (`main.tex:169–185`): dueling value and
  advantage decomposition (`duelingQValue`, `centeredDuelingQValue`).
- Section IV-B, Algorithm 1, Figure 2, & Equation (7) (`main.tex:186–218`):
  top-$M$ selection and least-loaded mixed strategy (`IsTopMChannelSet`,
  `topMChannelFinset`, `IsLeastLoadedIn`, `selectLeastLoadedChannel`, `d3rlStrategy`).
- Section IV-B, Equations (8)–(10) (`main.tex:220–229`): ALOHA outcome probabilities
  (`alohaProbNT`, `alohaProbSucc`, `alohaProbColl`, `alohaOutcomeSimplex`).
- Section IV-B & IV-D, Algorithm 2 (`main.tex:230–264, 283–285`): Double Q-learning target update
  (`IsGreedyAction`, `doubleQTarget`, `doubleQTarget_sync_eq_max`, `doubleQ_eval_le_max`).
- Section IV-C, Equations (11)–(12) (`main.tex:265–282`):
  ALOHA load estimation (`alohaSuccessRatio`, `estimatedLoad`, `estimatedLoad_eq_of_ratio_eq`,
  `estimatedLoad_eq_of_ratio_mem_Ico`).
- Section IV-E & Section V, Equation (13) & Tables I–II (`main.tex:286–340`):
  computational complexity and simulation parameter regimes (`topMSelectionComplexity`,
  `dqnStepComplexity`, `d3rlStepComplexity`, `d3rlTrainingComplexity`).
-/

public section

namespace Papers.arxiv_2104_02059

/-! ### Section IV-A & Figure 1: Dueling DQN Value and Advantage Layer -/

section DuelingArchitecture

/-- Dueling DQN action-value decomposition $Q(s, a) = V(s) + \mathrm{Adv}(s, a)$, combining the
scalar state value $V$ with the action advantage $\mathrm{Adv}(a)$. -/
def duelingQValue {α : Type*} (V : ℝ) (Adv : α → ℝ) (a : α) : ℝ :=
  V + Adv a

/-- Definitional equation for `duelingQValue`. -/
theorem duelingQValue_def {α : Type*} (V : ℝ) (Adv : α → ℝ) (a : α) :
    duelingQValue V Adv a = V + Adv a := by
  rfl

/-- Pointwise evaluation of `duelingQValue`. -/
@[grind =]
theorem duelingQValue_apply {α : Type*} (V : ℝ) (Adv : α → ℝ) (a : α) :
    duelingQValue V Adv a = V + Adv a := by
  rfl

/-- The scalar state value $V$ cancels identically in pairwise action-value differences
$Q(s, a) - Q(s, b) = \mathrm{Adv}(s, a) - \mathrm{Adv}(s, b)$. -/
@[simp]
theorem duelingQValue_sub_duelingQValue {α : Type*} (V : ℝ) (Adv : α → ℝ) (a b : α) :
    duelingQValue V Adv a - duelingQValue V Adv b = Adv a - Adv b := by
  simp [duelingQValue_apply]

/-- Action ordering under `duelingQValue` coincides with ordering by the advantage function
`Adv`. -/
@[simp]
theorem duelingQValue_le_duelingQValue_iff {α : Type*} (V : ℝ) (Adv : α → ℝ) (a b : α) :
    duelingQValue V Adv a ≤ duelingQValue V Adv b ↔ Adv a ≤ Adv b :=
  add_le_add_iff_left V

/-- Strict action ordering under `duelingQValue` coincides with strict ordering by `Adv`. -/
@[simp]
theorem duelingQValue_lt_duelingQValue_iff {α : Type*} (V : ℝ) (Adv : α → ℝ) (a b : α) :
    duelingQValue V Adv a < duelingQValue V Adv b ↔ Adv a < Adv b :=
  add_lt_add_iff_left V

/-- Action equality under `duelingQValue` coincides with equality of advantages. -/
@[simp]
theorem duelingQValue_eq_duelingQValue_iff {α : Type*} (V : ℝ) (Adv : α → ℝ) (a b : α) :
    duelingQValue V Adv a = duelingQValue V Adv b ↔ Adv a = Adv b :=
  add_left_cancel_iff

/-- Mean-centered dueling action-value parameterization
$Q(s, a) = V(s) + \bigl(\mathrm{Adv}(s, a) - \frac{1}{|\alpha|} \sum_{b} \mathrm{Adv}(s, b)\bigr)$,
which fixes identifiability of $V(s)$ as the mean action value across all actions $a \in \alpha$. -/
noncomputable def centeredDuelingQValue {α : Type*} [Fintype α] (V : ℝ) (Adv : α → ℝ) (a : α) : ℝ :=
  V + (Adv a - (∑ b : α, Adv b) / (Fintype.card α : ℝ))

/-- Definitional equation for `centeredDuelingQValue`. -/
theorem centeredDuelingQValue_def {α : Type*} [Fintype α] (V : ℝ) (Adv : α → ℝ) (a : α) :
    centeredDuelingQValue V Adv a = V + (Adv a - (∑ b : α, Adv b) / (Fintype.card α : ℝ)) := by
  rfl

/-- Pointwise evaluation of `centeredDuelingQValue`. -/
@[grind =]
theorem centeredDuelingQValue_apply {α : Type*} [Fintype α] (V : ℝ) (Adv : α → ℝ) (a : α) :
    centeredDuelingQValue V Adv a = V + (Adv a - (∑ b : α, Adv b) / (Fintype.card α : ℝ)) := by
  rfl

/-- Representation of `centeredDuelingQValue` as a `duelingQValue` with shifted state baseline. -/
theorem centeredDuelingQValue_eq_duelingQValue {α : Type*} [Fintype α] (V : ℝ) (Adv : α → ℝ)
    (a : α) :
    centeredDuelingQValue V Adv a =
      duelingQValue (V - (∑ b : α, Adv b) / (Fintype.card α : ℝ)) Adv a := by
  simp only [centeredDuelingQValue, duelingQValue]
  ring

/-- Pairwise differences of `centeredDuelingQValue` depend only on the relative advantage
$\mathrm{Adv}(a) - \mathrm{Adv}(b)$. -/
@[simp]
theorem centeredDuelingQValue_sub_centeredDuelingQValue {α : Type*} [Fintype α] (V : ℝ)
    (Adv : α → ℝ) (a b : α) :
    centeredDuelingQValue V Adv a - centeredDuelingQValue V Adv b = Adv a - Adv b := by
  simp only [centeredDuelingQValue]
  ring

/-- Action ordering under `centeredDuelingQValue` coincides with ordering by `Adv`. -/
@[simp]
theorem centeredDuelingQValue_le_centeredDuelingQValue_iff {α : Type*} [Fintype α] (V : ℝ)
    (Adv : α → ℝ) (a b : α) :
    centeredDuelingQValue V Adv a ≤ centeredDuelingQValue V Adv b ↔ Adv a ≤ Adv b := by
  rw [centeredDuelingQValue_eq_duelingQValue, centeredDuelingQValue_eq_duelingQValue,
    duelingQValue_le_duelingQValue_iff]

/-- Sum of `centeredDuelingQValue` over a nonempty finite action type equals $|\alpha| \cdot V$. -/
theorem sum_centeredDuelingQValue {α : Type*} [Fintype α] [Nonempty α] (V : ℝ) (Adv : α → ℝ) :
    ∑ a : α, centeredDuelingQValue V Adv a = (Fintype.card α : ℝ) * V := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centeredDuelingQValue, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hcard, sub_self, add_zero]

/-- Averaging `centeredDuelingQValue` across all available actions in a nonempty finite action space
recovers the state value $V$. -/
@[simp]
theorem sum_centeredDuelingQValue_eq {α : Type*} [Fintype α] [Nonempty α] (V : ℝ) (Adv : α → ℝ) :
    (∑ a : α, centeredDuelingQValue V Adv a) / (Fintype.card α : ℝ) = V := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_centeredDuelingQValue, mul_div_cancel_left₀ V hcard]

end DuelingArchitecture

/-! ### Section IV-B, Algorithm 1, Figure 2, & Eq. (7): Top-$M$ Selection & Least-Loaded Strategy -/

section TopMSelectionAndStrategy

/-- A channel subset $S \subseteq \mathrm{Fin}\, K$ is a top-$M$ channel set with respect to
action values $Q : \mathrm{Fin}\, K \to \mathbb{R}$ if $|S| = M$ and every selected channel
$a \in S$ has $Q$-value at least as large as every unselected channel $b \notin S$.
Here $\mathrm{Fin}\, K$ indexes the $K$ active transmission channels $\{1, \dots, K\}$
(`a.succ : Fin (K + 1)`), excluding the silent action $0$ in `main.tex:202`, matching
Equation (7) (`main.tex:211–217`) and Section III (`main.tex:137`). -/
def IsTopMChannelSet {K : ℕ} (Q : Fin K → ℝ) (M : ℕ) (S : Finset (Fin K)) : Prop :=
  S.card = M ∧ ∀ a ∈ S, ∀ b ∉ S, Q b ≤ Q a

/-- Definitional equation for `IsTopMChannelSet`. -/
theorem isTopMChannelSet_def {K : ℕ} (Q : Fin K → ℝ) (M : ℕ) (S : Finset (Fin K)) :
    IsTopMChannelSet Q M S = (S.card = M ∧ ∀ a ∈ S, ∀ b ∉ S, Q b ≤ Q a) := by
  rfl

/-- Logical characterization of `IsTopMChannelSet`. -/
@[grind =]
theorem isTopMChannelSet_iff {K : ℕ} {Q : Fin K → ℝ} {M : ℕ} {S : Finset (Fin K)} :
    IsTopMChannelSet Q M S ↔ S.card = M ∧ ∀ a ∈ S, ∀ b ∉ S, Q b ≤ Q a :=
  Iff.rfl

/-- A top-$M$ channel set has cardinality $M$. -/
theorem IsTopMChannelSet.card_eq {K : ℕ} {Q : Fin K → ℝ} {M : ℕ} {S : Finset (Fin K)}
    (hS : IsTopMChannelSet Q M S) : S.card = M :=
  hS.1

/-- Dominance of selected channels over unselected channels in a top-$M$ channel set. -/
theorem IsTopMChannelSet.le_of_mem_of_notMem {K : ℕ} {Q : Fin K → ℝ} {M : ℕ} {S : Finset (Fin K)}
    (hS : IsTopMChannelSet Q M S) {a b : Fin K} (ha : a ∈ S) (hb : b ∉ S) :
    Q b ≤ Q a :=
  hS.2 a ha b hb

/-- Any top-$M$ channel subset of $\mathrm{Fin}\, K$ satisfies $M \le K$. -/
theorem IsTopMChannelSet.le_numChannels {K : ℕ} {Q : Fin K → ℝ} {M : ℕ} {S : Finset (Fin K)}
    (hS : IsTopMChannelSet Q M S) : M ≤ K := by
  rw [← hS.card_eq]
  simpa using S.card_le_univ

/-- A top-$M$ channel set is nonempty whenever $1 \le M$. -/
theorem IsTopMChannelSet.nonempty {K : ℕ} {Q : Fin K → ℝ} {M : ℕ} {S : Finset (Fin K)}
    (hS : IsTopMChannelSet Q M S) (hM : 1 ≤ M) : S.Nonempty := by
  rw [← Finset.card_pos, hS.card_eq]
  exact hM

/-- The unique top-$0$ channel set is the empty set. -/
@[simp]
theorem isTopMChannelSet_zero_iff {K : ℕ} (Q : Fin K → ℝ) (S : Finset (Fin K)) :
    IsTopMChannelSet Q 0 S ↔ S = ∅ := by
  simp only [IsTopMChannelSet, Finset.card_eq_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- The unique top-$K$ channel set in $\mathrm{Fin}\, K$ is `Finset.univ`. -/
@[simp]
theorem isTopMChannelSet_self_iff {K : ℕ} (Q : Fin K → ℝ) (S : Finset (Fin K)) :
    IsTopMChannelSet Q K S ↔ S = Finset.univ := by
  simp only [IsTopMChannelSet]
  refine ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h.1), fun h ↦ ?_⟩
  subst h
  simp

/-- Top-$M$ channel sets are invariant under adding a state-value baseline $V$ in a dueling
architecture. -/
@[simp]
theorem isTopMChannelSet_duelingQValue_iff {K : ℕ} (V : ℝ) (Adv : Fin K → ℝ) (M : ℕ)
    (S : Finset (Fin K)) :
    IsTopMChannelSet (duelingQValue V Adv) M S ↔ IsTopMChannelSet Adv M S := by
  simp [IsTopMChannelSet]

/-- Top-$M$ channel sets are invariant under mean-centered dueling parameterization. -/
@[simp]
theorem isTopMChannelSet_centeredDuelingQValue_iff {K : ℕ} (V : ℝ) (Adv : Fin K → ℝ) (M : ℕ)
    (S : Finset (Fin K)) :
    IsTopMChannelSet (centeredDuelingQValue V Adv) M S ↔ IsTopMChannelSet Adv M S := by
  simp [IsTopMChannelSet]

/-- **Existence of top-$M$ channel sets**: for every action-value vector $Q : \mathrm{Fin}\, K \to
\mathbb{R}$ and every $M \le K$, there exists a subset $S \subseteq \mathrm{Fin}\, K$ of cardinality
$M$ whose members dominate all channels outside $S$. -/
theorem exists_isTopMChannelSet {K : ℕ} (Q : Fin K → ℝ) {M : ℕ} (hM : M ≤ K) :
    ∃ S : Finset (Fin K), IsTopMChannelSet Q M S := by
  induction M with
  | zero => exact ⟨∅, by simp⟩
  | succ M ih =>
    obtain ⟨S, hScard, hSdom⟩ := ih (Nat.le_of_succ_le hM)
    have hcompl_ne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hScard]
      omega
    obtain ⟨a_star, ha_star_mem, ha_star_max⟩ :=
      Finset.exists_max_image (Finset.univ \ S) Q hcompl_ne
    have ha_star_notMem : a_star ∉ S := (Finset.mem_sdiff.mp ha_star_mem).2
    refine ⟨insert a_star S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha_star_notMem, hScard]
    · intro a ha b hb
      have hb_not_S : b ∉ S := fun hbS ↦ hb (Finset.mem_insert_of_mem hbS)
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact ha_star_max b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_not_S⟩)
      · exact hSdom a haS b hb_not_S

/-- Canonical top-$M$ channel subset of $\mathrm{Fin}\, K$ selected from $Q : \mathrm{Fin}\, K \to
\mathbb{R}$ for $M \le K$. -/
noncomputable def topMChannelFinset {K : ℕ} (Q : Fin K → ℝ) (M : ℕ) (hM : M ≤ K) :
    Finset (Fin K) :=
  (exists_isTopMChannelSet Q hM).choose

/-- `topMChannelFinset Q M hM` satisfies `IsTopMChannelSet Q M`. -/
theorem isTopMChannelSet_topMChannelFinset {K : ℕ} (Q : Fin K → ℝ) (M : ℕ) (hM : M ≤ K) :
    IsTopMChannelSet Q M (topMChannelFinset Q M hM) :=
  (exists_isTopMChannelSet Q hM).choose_spec

/-- The cardinality of `topMChannelFinset Q M hM` is $M$. -/
@[simp]
theorem card_topMChannelFinset {K : ℕ} (Q : Fin K → ℝ) (M : ℕ) (hM : M ≤ K) :
    (topMChannelFinset Q M hM).card = M :=
  (isTopMChannelSet_topMChannelFinset Q M hM).1

/-- Every channel inside `topMChannelFinset Q M hM` has $Q$-value at least that of every channel
outside it. -/
theorem le_of_mem_topMChannelFinset {K : ℕ} {Q : Fin K → ℝ} {M : ℕ} {hM : M ≤ K} {a b : Fin K}
    (ha : a ∈ topMChannelFinset Q M hM) (hb : b ∉ topMChannelFinset Q M hM) :
    Q b ≤ Q a :=
  (isTopMChannelSet_topMChannelFinset Q M hM).2 a ha b hb

/-- `topMChannelFinset Q M hM` is nonempty whenever $1 \le M$. -/
theorem nonempty_topMChannelFinset {K : ℕ} (Q : Fin K → ℝ) {M : ℕ} (hM : M ≤ K) (hM1 : 1 ≤ M) :
    (topMChannelFinset Q M hM).Nonempty :=
  (isTopMChannelSet_topMChannelFinset Q M hM).nonempty hM1

/-- A channel $a^* \in S$ is least-loaded in candidate set $S \subseteq \mathrm{Fin}\, K$ under load
vector $L : \mathrm{Fin}\, K \to \mathbb{R}$ if $a^* \in S$ and $L(a^*) \le L(a)$ for all
$a \in S$ ($a^* \in \arg\min_{a \in S} L_a$, Algorithm 1). -/
def IsLeastLoadedIn {K : ℕ} (L : Fin K → ℝ) (S : Finset (Fin K)) (a_star : Fin K) : Prop :=
  a_star ∈ S ∧ ∀ a ∈ S, L a_star ≤ L a

/-- Definitional equation for `IsLeastLoadedIn`. -/
theorem isLeastLoadedIn_def {K : ℕ} (L : Fin K → ℝ) (S : Finset (Fin K)) (a_star : Fin K) :
    IsLeastLoadedIn L S a_star = (a_star ∈ S ∧ ∀ a ∈ S, L a_star ≤ L a) := by
  rfl

/-- Logical characterization of `IsLeastLoadedIn`. -/
@[grind =]
theorem isLeastLoadedIn_iff {K : ℕ} {L : Fin K → ℝ} {S : Finset (Fin K)} {a_star : Fin K} :
    IsLeastLoadedIn L S a_star ↔ a_star ∈ S ∧ ∀ a ∈ S, L a_star ≤ L a :=
  Iff.rfl

/-- A least-loaded channel in $S$ belongs to $S$. -/
theorem IsLeastLoadedIn.mem {K : ℕ} {L : Fin K → ℝ} {S : Finset (Fin K)} {a_star : Fin K}
    (h : IsLeastLoadedIn L S a_star) : a_star ∈ S :=
  h.1

/-- Load minimality of a least-loaded channel against any candidate $a \in S$. -/
theorem IsLeastLoadedIn.le {K : ℕ} {L : Fin K → ℝ} {S : Finset (Fin K)} {a_star a : Fin K}
    (h : IsLeastLoadedIn L S a_star) (ha : a ∈ S) : L a_star ≤ L a :=
  h.2 a ha

/-- Any two least-loaded channels in the same candidate set $S$ have equal load. -/
theorem IsLeastLoadedIn.load_eq {K : ℕ} {L : Fin K → ℝ} {S : Finset (Fin K)} {a₁ a₂ : Fin K}
    (h₁ : IsLeastLoadedIn L S a₁) (h₂ : IsLeastLoadedIn L S a₂) :
    L a₁ = L a₂ :=
  le_antisymm (h₁.le h₂.mem) (h₂.le h₁.mem)

/-- Every nonempty candidate channel set $S \subseteq \mathrm{Fin}\, K$ contains at least one
least-loaded channel. -/
theorem exists_isLeastLoadedIn {K : ℕ} (L : Fin K → ℝ) {S : Finset (Fin K)} (hS : S.Nonempty) :
    ∃ a_star : Fin K, IsLeastLoadedIn L S a_star :=
  Finset.exists_min_image S L hS

/-- Any top-$M$ channel set with $1 \le M$ admits a least-loaded channel. -/
theorem exists_isLeastLoadedIn_of_isTopMChannelSet {K : ℕ} {Q : Fin K → ℝ} (L : Fin K → ℝ)
    {M : ℕ} {S : Finset (Fin K)} (hS : IsTopMChannelSet Q M S) (hM : 1 ≤ M) :
    ∃ a_star : Fin K, IsLeastLoadedIn L S a_star :=
  exists_isLeastLoadedIn L (hS.nonempty hM)

/-- Algorithm 1 selection operator returning a least-loaded channel $a^* \in \arg\min_{a \in S} L_a$
from a nonempty candidate channel set $S \subseteq \mathrm{Fin}\, K$. -/
noncomputable def selectLeastLoadedChannel {K : ℕ} (L : Fin K → ℝ) (S : Finset (Fin K))
    (hS : S.Nonempty) : Fin K :=
  (exists_isLeastLoadedIn L hS).choose

/-- `selectLeastLoadedChannel L S hS` satisfies `IsLeastLoadedIn L S`. -/
theorem isLeastLoadedIn_selectLeastLoadedChannel {K : ℕ} (L : Fin K → ℝ) (S : Finset (Fin K))
    (hS : S.Nonempty) :
    IsLeastLoadedIn L S (selectLeastLoadedChannel L S hS) :=
  (exists_isLeastLoadedIn L hS).choose_spec

/-- The channel selected by `selectLeastLoadedChannel` belongs to $S$. -/
@[simp]
theorem selectLeastLoadedChannel_mem {K : ℕ} (L : Fin K → ℝ) (S : Finset (Fin K))
    (hS : S.Nonempty) :
    selectLeastLoadedChannel L S hS ∈ S :=
  (isLeastLoadedIn_selectLeastLoadedChannel L S hS).1

/-- The channel selected by `selectLeastLoadedChannel` minimizes $L$ over $S$. -/
theorem selectLeastLoadedChannel_le {K : ℕ} (L : Fin K → ℝ) (S : Finset (Fin K))
    (hS : S.Nonempty) {a : Fin K} (ha : a ∈ S) :
    L (selectLeastLoadedChannel L S hS) ≤ L a :=
  (isLeastLoadedIn_selectLeastLoadedChannel L S hS).2 a ha

/-- **D3RL mixed strategy (Equation 7)**: given the selected least-loaded top-$M$ channel
$a^* \in \mathrm{Fin}\, K$ and transmission probability $p \in [0, 1]$, user $n$ transmits on
channel $a^* + 1 \in \mathrm{Fin}(K + 1)$ with probability $p$, selects no-transmission action
$0 \in \mathrm{Fin}(K + 1)$ with probability $1 - p$, and assigns probability $0$ to all other
channels. -/
noncomputable def d3rlStrategy {K : ℕ} (a_star : Fin K) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Convexity.StdSimplex ℝ (Fin (K + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦
    if a = 0 then 1 - p else if a = a_star.succ then p else 0
  nonneg a := by
    change 0 ≤ if a = 0 then 1 - p else if a = a_star.succ then p else 0
    split_ifs
    · linarith
    · exact hp0
    · exact le_rfl
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]

/-- Pointwise weight formula for `d3rlStrategy`. -/
theorem d3rlStrategy_weights_apply {K : ℕ} (a_star : Fin K) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a : Fin (K + 1)) :
    (d3rlStrategy a_star p hp0 hp1).weights a =
      if a = 0 then 1 - p else if a = a_star.succ then p else 0 := by
  rfl

/-- Under `d3rlStrategy`, the no-transmission action $0 \in \mathrm{Fin}(K + 1)$ has probability
$1 - p$. -/
@[simp, grind =]
theorem d3rlStrategy_weights_zero {K : ℕ} (a_star : Fin K) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (d3rlStrategy a_star p hp0 hp1).weights 0 = 1 - p := by
  simp [d3rlStrategy_weights_apply]

/-- Under `d3rlStrategy`, the selected channel $a^* + 1 \in \mathrm{Fin}(K + 1)$ has transmission
probability $p$. -/
@[simp, grind =]
theorem d3rlStrategy_weights_succ_self {K : ℕ} (a_star : Fin K) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (d3rlStrategy a_star p hp0 hp1).weights a_star.succ = p := by
  simp [d3rlStrategy_weights_apply, Fin.succ_ne_zero]

/-- Under `d3rlStrategy`, every non-selected channel $k + 1 \ne a^* + 1$ has probability $0$. -/
@[simp, grind =]
theorem d3rlStrategy_weights_succ_of_ne {K : ℕ} (a_star : Fin K) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {k : Fin K} (hk : k ≠ a_star) :
    (d3rlStrategy a_star p hp0 hp1).weights k.succ = 0 := by
  simp [d3rlStrategy_weights_apply, Fin.succ_ne_zero, hk]

/-- Evaluation of `d3rlStrategy` on any positive channel index $k + 1 \in \mathrm{Fin}(K + 1)$. -/
theorem d3rlStrategy_weights_succ {K : ℕ} (a_star : Fin K) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k : Fin K) :
    (d3rlStrategy a_star p hp0 hp1).weights k.succ = if k = a_star then p else 0 := by
  simp [d3rlStrategy_weights_apply, Fin.succ_ne_zero]

/-- The total transmission probability across all $K$ channels under `d3rlStrategy` equals $p$. -/
@[simp]
theorem sum_succ_d3rlStrategy_weights {K : ℕ} (a_star : Fin K) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∑ k : Fin K, (d3rlStrategy a_star p hp0 hp1).weights k.succ = p := by
  simp [d3rlStrategy_weights_succ]

end TopMSelectionAndStrategy

/-! ### Section IV-B, Equations (8)–(10): ALOHA Transmission, Success & Collision Probabilities -/

section AlohaProbabilities

/-- Probability of no transmission $P_{NT} = 1 - p_T$ in slotted ALOHA (Equation 8). -/
def alohaProbNT (p_T : ℝ) : ℝ :=
  1 - p_T

/-- Definitional equation for `alohaProbNT`. -/
theorem alohaProbNT_def (p_T : ℝ) : alohaProbNT p_T = 1 - p_T := by
  rfl

/-- Pointwise unfolding of `alohaProbNT`. -/
@[grind =]
theorem alohaProbNT_apply (p_T : ℝ) : alohaProbNT p_T = 1 - p_T := by
  rfl

/-- Probability of successful transmission $P_{\mathrm{succ}} = p_T (1 - p_T)^{L - 1}$ on a channel
with load $L$ in slotted ALOHA (Equation 9). -/
def alohaProbSucc (p_T : ℝ) (L : ℕ) : ℝ :=
  p_T * (1 - p_T) ^ (L - 1)

/-- Definitional equation for `alohaProbSucc`. -/
theorem alohaProbSucc_def (p_T : ℝ) (L : ℕ) :
    alohaProbSucc p_T L = p_T * (1 - p_T) ^ (L - 1) := by
  rfl

/-- Pointwise unfolding of `alohaProbSucc`. -/
@[grind =]
theorem alohaProbSucc_apply (p_T : ℝ) (L : ℕ) :
    alohaProbSucc p_T L = p_T * (1 - p_T) ^ (L - 1) := by
  rfl

/-- Probability of collision $P_{\mathrm{coll}} = p_T (1 - (1 - p_T)^{L - 1})$ on a channel with
load $L$ in slotted ALOHA (Equation 10). -/
def alohaProbColl (p_T : ℝ) (L : ℕ) : ℝ :=
  p_T * (1 - (1 - p_T) ^ (L - 1))

/-- Definitional equation for `alohaProbColl`. -/
theorem alohaProbColl_def (p_T : ℝ) (L : ℕ) :
    alohaProbColl p_T L = p_T * (1 - (1 - p_T) ^ (L - 1)) := by
  rfl

/-- Pointwise unfolding of `alohaProbColl`. -/
@[grind =]
theorem alohaProbColl_apply (p_T : ℝ) (L : ℕ) :
    alohaProbColl p_T L = p_T * (1 - (1 - p_T) ^ (L - 1)) := by
  rfl

/-- The success and collision probabilities partition the total transmission probability $p_T$:
$P_{\mathrm{succ}} + P_{\mathrm{coll}} = p_T$. -/
@[simp]
theorem alohaProbSucc_add_alohaProbColl (p_T : ℝ) (L : ℕ) :
    alohaProbSucc p_T L + alohaProbColl p_T L = p_T := by
  simp only [alohaProbSucc, alohaProbColl]
  ring

/-- **Exhaustive ALOHA event partition**: the no-transmission, success, and collision probabilities
sum identically to $1$ ($P_{NT} + P_{\mathrm{succ}} + P_{\mathrm{coll}} = 1$). -/
@[simp]
theorem alohaProbNT_add_alohaProbSucc_add_alohaProbColl (p_T : ℝ) (L : ℕ) :
    alohaProbNT p_T + alohaProbSucc p_T L + alohaProbColl p_T L = 1 := by
  simp only [alohaProbNT, alohaProbSucc, alohaProbColl]
  ring

/-- **Conditional success probability given transmission**: for $p_T \ne 0$, the ratio of the
unconditional success probability $P_{\mathrm{succ}}$ to the transmission probability $p_T$ equals
$(1 - p_T)^{L - 1}$ (justifying Equation 11). -/
theorem alohaProbSucc_div_eq {p_T : ℝ} (hp : p_T ≠ 0) (L : ℕ) :
    alohaProbSucc p_T L / p_T = (1 - p_T) ^ (L - 1) := by
  rw [alohaProbSucc, mul_div_cancel_left₀ _ hp]

/-- Conditional success ratio expressed as $P_{\mathrm{succ}} / (P_{\mathrm{succ}} +
P_{\mathrm{coll}}) = (1 - p_T)^{L - 1}$ for $p_T \ne 0$. -/
theorem alohaProbSucc_div_add_eq {p_T : ℝ} (hp : p_T ≠ 0) (L : ℕ) :
    alohaProbSucc p_T L / (alohaProbSucc p_T L + alohaProbColl p_T L) = (1 - p_T) ^ (L - 1) := by
  rw [alohaProbSucc_add_alohaProbColl, alohaProbSucc_div_eq hp]

/-- On a single-user channel ($L = 1$), every transmission succeeds ($P_{\mathrm{succ}} = p_T$). -/
@[simp]
theorem alohaProbSucc_one (p_T : ℝ) : alohaProbSucc p_T 1 = p_T := by
  simp [alohaProbSucc]

/-- On a single-user channel ($L = 1$), the collision probability vanishes ($P_{\mathrm{coll}} =
0$). -/
@[simp]
theorem alohaProbColl_one (p_T : ℝ) : alohaProbColl p_T 1 = 0 := by
  simp [alohaProbColl]

/-- At zero transmission probability ($p_T = 0$), the success probability is $0$. -/
@[simp]
theorem alohaProbSucc_zero_left (L : ℕ) : alohaProbSucc 0 L = 0 := by
  simp [alohaProbSucc]

/-- At zero transmission probability ($p_T = 0$), the collision probability is $0$. -/
@[simp]
theorem alohaProbColl_zero_left (L : ℕ) : alohaProbColl 0 L = 0 := by
  simp [alohaProbColl]

/-- Nonnegativity of `alohaProbNT` for $p_T \le 1$. -/
theorem alohaProbNT_nonneg {p_T : ℝ} (hp1 : p_T ≤ 1) : 0 ≤ alohaProbNT p_T :=
  sub_nonneg.mpr hp1

/-- Nonnegativity of `alohaProbSucc` for $p_T \in [0, 1]$. -/
theorem alohaProbSucc_nonneg {p_T : ℝ} (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1) (L : ℕ) :
    0 ≤ alohaProbSucc p_T L :=
  mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- Strict positivity of `alohaProbSucc` for $p_T \in (0, 1)$. -/
theorem alohaProbSucc_pos {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1) (L : ℕ) :
    0 < alohaProbSucc p_T L :=
  mul_pos hp0 (pow_pos (sub_pos.mpr hp1) _)

/-- Nonnegativity of `alohaProbColl` for $p_T \in [0, 1]$ and channel load $L \ge 1$. -/
theorem alohaProbColl_nonneg {p_T : ℝ} (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1) {L : ℕ} (hL : 1 ≤ L) :
    0 ≤ alohaProbColl p_T L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  simpa [alohaProbColl] using
    mul_nonneg hp0 (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)))

/-- Upper bound $P_{\mathrm{succ}} \le p_T$ for $p_T \in [0, 1]$ and channel load $L \ge 1$. -/
theorem alohaProbSucc_le_self {p_T : ℝ} (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1) {L : ℕ} (hL : 1 ≤ L) :
    alohaProbSucc p_T L ≤ p_T := by
  linarith [alohaProbSucc_add_alohaProbColl p_T L, alohaProbColl_nonneg hp0 hp1 hL]

/-- Upper bound $P_{\mathrm{coll}} \le p_T$ for $p_T \in [0, 1]$. -/
theorem alohaProbColl_le_self {p_T : ℝ} (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1) (L : ℕ) :
    alohaProbColl p_T L ≤ p_T := by
  linarith [alohaProbSucc_add_alohaProbColl p_T L, alohaProbSucc_nonneg hp0 hp1 L]

/-- The three ALOHA slot outcomes $(P_{NT}, P_{\mathrm{succ}}, P_{\mathrm{coll}})$ form a point of
the standard probability simplex $\Delta(\mathrm{Fin}\, 3)$ for every $p_T \in [0, 1]$ and load
$L \ge 1$. -/
noncomputable def alohaOutcomeSimplex (p_T : ℝ) (L : ℕ) (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1)
    (hL : 1 ≤ L) :
    Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![alohaProbNT p_T, alohaProbSucc p_T L,
    alohaProbColl p_T L]
  nonneg i := by
    fin_cases i
    · exact alohaProbNT_nonneg hp1
    · exact alohaProbSucc_nonneg hp0 hp1 L
    · exact alohaProbColl_nonneg hp0 hp1 hL
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    exact alohaProbNT_add_alohaProbSucc_add_alohaProbColl p_T L

/-- Coordinate $0$ of `alohaOutcomeSimplex` is `alohaProbNT p_T`. -/
@[simp, grind =]
theorem alohaOutcomeSimplex_weights_zero (p_T : ℝ) (L : ℕ) (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1)
    (hL : 1 ≤ L) :
    (alohaOutcomeSimplex p_T L hp0 hp1 hL).weights 0 = alohaProbNT p_T := by
  rfl

/-- Coordinate $1$ of `alohaOutcomeSimplex` is `alohaProbSucc p_T L`. -/
@[simp, grind =]
theorem alohaOutcomeSimplex_weights_one (p_T : ℝ) (L : ℕ) (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1)
    (hL : 1 ≤ L) :
    (alohaOutcomeSimplex p_T L hp0 hp1 hL).weights 1 = alohaProbSucc p_T L := by
  rfl

/-- Coordinate $2$ of `alohaOutcomeSimplex` is `alohaProbColl p_T L`. -/
@[simp, grind =]
theorem alohaOutcomeSimplex_weights_two (p_T : ℝ) (L : ℕ) (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1)
    (hL : 1 ≤ L) :
    (alohaOutcomeSimplex p_T L hp0 hp1 hL).weights 2 = alohaProbColl p_T L := by
  rfl

/-- **Strict antitonicity of ALOHA success probability in channel load**: for $p_T \in (0, 1)$ and
$1 \le L_1 < L_2$, $P_{\mathrm{succ}}(p_T, L_2) < P_{\mathrm{succ}}(p_T, L_1)$. -/
theorem alohaProbSucc_strictAntiOn {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1) {L₁ L₂ : ℕ}
    (hL₁ : 1 ≤ L₁) (hL : L₁ < L₂) :
    alohaProbSucc p_T L₂ < alohaProbSucc p_T L₁ := by
  unfold alohaProbSucc
  refine mul_lt_mul_of_pos_left ?_ hp0
  exact pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr hp1) (sub_lt_self 1 hp0) (by omega)

/-- Antitonicity of ALOHA success probability in channel load $L_1 \le L_2$ for $p_T \in [0, 1]$. -/
theorem alohaProbSucc_antitoneOn {p_T : ℝ} (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1) {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) :
    alohaProbSucc p_T L₂ ≤ alohaProbSucc p_T L₁ := by
  unfold alohaProbSucc
  refine mul_le_mul_of_nonneg_left ?_ hp0
  exact pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) (Nat.sub_le_sub_right hL 1)

/-- **Strict monotonicity of ALOHA collision probability in channel load**: for $p_T \in (0, 1)$ and
$1 \le L_1 < L_2$, $P_{\mathrm{coll}}(p_T, L_1) < P_{\mathrm{coll}}(p_T, L_2)$. -/
theorem alohaProbColl_strictMonoOn {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1) {L₁ L₂ : ℕ}
    (hL₁ : 1 ≤ L₁) (hL : L₁ < L₂) :
    alohaProbColl p_T L₁ < alohaProbColl p_T L₂ := by
  linarith [alohaProbSucc_strictAntiOn hp0 hp1 hL₁ hL,
    alohaProbSucc_add_alohaProbColl p_T L₁, alohaProbSucc_add_alohaProbColl p_T L₂]

/-- Monotonicity of ALOHA collision probability in channel load $L_1 \le L_2$ for
$p_T \in [0, 1]$. -/
theorem alohaProbColl_monotoneOn {p_T : ℝ} (hp0 : 0 ≤ p_T) (hp1 : p_T ≤ 1) {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) :
    alohaProbColl p_T L₁ ≤ alohaProbColl p_T L₂ := by
  linarith [alohaProbSucc_antitoneOn hp0 hp1 hL,
    alohaProbSucc_add_alohaProbColl p_T L₁, alohaProbSucc_add_alohaProbColl p_T L₂]

/-- For $p_T \in (0, 1)$ and $1 \le L_2$, the success probability satisfies
$P_{\mathrm{succ}}(p_T, L_2) \le P_{\mathrm{succ}}(p_T, L_1)$ if and only if $L_1 \le L_2$. -/
theorem alohaProbSucc_le_alohaProbSucc_iff {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1) {L₁ L₂ : ℕ}
    (hL₂ : 1 ≤ L₂) :
    alohaProbSucc p_T L₂ ≤ alohaProbSucc p_T L₁ ↔ L₁ ≤ L₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ alohaProbSucc_antitoneOn hp0.le hp1.le h⟩
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge h (alohaProbSucc_strictAntiOn hp0 hp1 hL₂ hlt)

/-- For $p_T \in (0, 1)$ and $1 \le L_2$, the collision probability satisfies
$P_{\mathrm{coll}}(p_T, L_1) \le P_{\mathrm{coll}}(p_T, L_2)$ if and only if $L_1 \le L_2$. -/
theorem alohaProbColl_le_alohaProbColl_iff {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1) {L₁ L₂ : ℕ}
    (hL₂ : 1 ≤ L₂) :
    alohaProbColl p_T L₁ ≤ alohaProbColl p_T L₂ ↔ L₁ ≤ L₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ alohaProbColl_monotoneOn hp0.le hp1.le h⟩
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge h (alohaProbColl_strictMonoOn hp0 hp1 hL₂ hlt)

/-- **Equivalence between load minimization and ALOHA success maximization**: for $p_T \in (0, 1)$
and integer channel loads $L : \mathrm{Fin}\, K \to \mathbb{N}$ with $L_a \ge 1$ on $S$, selecting a
least-loaded channel $a^* \in \arg\min_{a \in S} L_a$ is equivalent to maximizing the ALOHA success
probability $P_{\mathrm{succ}}(p_T, L_a)$ over $S$. -/
theorem isLeastLoadedIn_iff_max_alohaProbSucc {K : ℕ} {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1)
    {L : Fin K → ℕ} {S : Finset (Fin K)} (hL : ∀ a ∈ S, 1 ≤ L a) (a_star : Fin K) :
    IsLeastLoadedIn (fun a ↦ (L a : ℝ)) S a_star ↔
      (a_star ∈ S ∧ ∀ a ∈ S, alohaProbSucc p_T (L a) ≤ alohaProbSucc p_T (L a_star)) := by
  simp only [IsLeastLoadedIn, Nat.cast_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun a ha ↦ ?_
  exact (alohaProbSucc_le_alohaProbSucc_iff hp0 hp1 (hL a ha)).symm

/-- **Equivalence between load minimization and ALOHA collision minimization**: for $p_T \in (0, 1)$
and integer channel loads $L : \mathrm{Fin}\, K \to \mathbb{N}$ with $L_a \ge 1$ on $S$, selecting a
least-loaded channel $a^* \in S$ is equivalent to minimizing the ALOHA collision probability
$P_{\mathrm{coll}}(p_T, L_a)$ over $S$. -/
theorem isLeastLoadedIn_iff_min_alohaProbColl {K : ℕ} {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1)
    {L : Fin K → ℕ} {S : Finset (Fin K)} (hL : ∀ a ∈ S, 1 ≤ L a) (a_star : Fin K) :
    IsLeastLoadedIn (fun a ↦ (L a : ℝ)) S a_star ↔
      IsLeastLoadedIn (fun a ↦ alohaProbColl p_T (L a)) S a_star := by
  simp only [IsLeastLoadedIn, Nat.cast_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun a ha ↦ ?_
  exact (alohaProbColl_le_alohaProbColl_iff hp0 hp1 (hL a ha)).symm

end AlohaProbabilities

/-! ### Section IV-B & IV-D, Algorithm 2: Double Q-Learning Target Update -/

section DoubleQLearning

/-- An action $a_{\max} \in \alpha$ is a greedy action maximizing action-value function
$Q_1 : \alpha \to \mathbb{R}$ ($a_{\max} \in \arg\max_a Q_1(a)$) if $Q_1(a) \le Q_1(a_{\max})$ for
all $a \in \alpha$. -/
def IsGreedyAction {α : Type*} (Q1 : α → ℝ) (a_max : α) : Prop :=
  ∀ a : α, Q1 a ≤ Q1 a_max

/-- Definitional equation for `IsGreedyAction`. -/
theorem isGreedyAction_def {α : Type*} (Q1 : α → ℝ) (a_max : α) :
    IsGreedyAction Q1 a_max = (∀ a : α, Q1 a ≤ Q1 a_max) := by
  rfl

/-- Logical characterization of `IsGreedyAction`. -/
@[grind =]
theorem isGreedyAction_iff {α : Type*} {Q1 : α → ℝ} {a_max : α} :
    IsGreedyAction Q1 a_max ↔ ∀ a : α, Q1 a ≤ Q1 a_max :=
  Iff.rfl

/-- Greedy actions under `duelingQValue V Adv` coincide with greedy actions of `Adv`. -/
@[simp]
theorem isGreedyAction_duelingQValue_iff {α : Type*} (V : ℝ) (Adv : α → ℝ) (a_max : α) :
    IsGreedyAction (duelingQValue V Adv) a_max ↔ IsGreedyAction Adv a_max := by
  simp [IsGreedyAction]

/-- Greedy actions under `centeredDuelingQValue V Adv` coincide with greedy actions of `Adv`. -/
@[simp]
theorem isGreedyAction_centeredDuelingQValue_iff {α : Type*} [Fintype α] (V : ℝ) (Adv : α → ℝ)
    (a_max : α) :
    IsGreedyAction (centeredDuelingQValue V Adv) a_max ↔ IsGreedyAction Adv a_max := by
  simp [IsGreedyAction]

/-- Every action-value function on a nonempty finite action type admits a greedy action. -/
theorem exists_isGreedyAction {α : Type*} [Finite α] [Nonempty α] (Q1 : α → ℝ) :
    ∃ a_max : α, IsGreedyAction Q1 a_max := by
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨a_max, -, hmax⟩ := Finset.exists_max_image Finset.univ Q1 Finset.univ_nonempty
  exact ⟨a_max, fun a ↦ hmax a (Finset.mem_univ a)⟩

/-- **Distributed Double Q-learning target vector (Algorithm 2, line 255)**: given current
estimated action-value vector $Q : \alpha \to \mathbb{R}$, evaluation network output
$\tilde{Q}_2 : \alpha \to \mathbb{R}$, executed action $a_t \in \alpha$, next-step greedy action
$a_{\max} \in \arg\max_a \tilde{Q}_1(a)$ selected by $\mathrm{DQN}_1$, and observed reward
$r_{n}(t+1) \in \mathbb{R}$, the training target replaces coordinate $a_t$ of $Q$ by
$r + \tilde{Q}_2(a_{\max})$. -/
def doubleQTarget {α : Type*} [DecidableEq α] (Q Q2_tilde : α → ℝ) (a_t a_max : α) (r : ℝ) :
    α → ℝ :=
  Function.update Q a_t (r + Q2_tilde a_max)

/-- Definitional equation for `doubleQTarget`. -/
theorem doubleQTarget_def {α : Type*} [DecidableEq α] (Q Q2_tilde : α → ℝ) (a_t a_max : α)
    (r : ℝ) :
    doubleQTarget Q Q2_tilde a_t a_max r = Function.update Q a_t (r + Q2_tilde a_max) := by
  rfl

/-- At the executed action $a_t$, `doubleQTarget` evaluates to $r + \tilde{Q}_2(a_{\max})$. -/
@[simp, grind =]
theorem doubleQTarget_self {α : Type*} [DecidableEq α] (Q Q2_tilde : α → ℝ) (a_t a_max : α)
    (r : ℝ) :
    doubleQTarget Q Q2_tilde a_t a_max r a_t = r + Q2_tilde a_max := by
  simp [doubleQTarget]

/-- At any action $a \ne a_t$ not taken at step $t$, `doubleQTarget` preserves the prior estimate
$Q(a)$. -/
@[simp, grind =]
theorem doubleQTarget_of_ne {α : Type*} [DecidableEq α] (Q Q2_tilde : α → ℝ) (a_t a_max : α)
    (r : ℝ) {a : α} (ha : a ≠ a_t) :
    doubleQTarget Q Q2_tilde a_t a_max r a = Q a := by
  simp [doubleQTarget, ha]

/-- **Synchronization identity (Algorithm 2, line 261 "$Q_2 \gets Q_1$")**: when the evaluation
network is synchronized with the selection network ($\tilde{Q}_2 = \tilde{Q}_1$) and $a_{\max}$ is
greedy for $\tilde{Q}_1$, the updated target at $a_t$ dominates $r + \tilde{Q}_1(a)$ for every
action $a \in \alpha$. -/
theorem doubleQTarget_sync_eq_max {α : Type*} [DecidableEq α] (Q Q1_tilde : α → ℝ) (a_t : α)
    {a_max : α} (hmax : IsGreedyAction Q1_tilde a_max) (r : ℝ) (a : α) :
    r + Q1_tilde a ≤ doubleQTarget Q Q1_tilde a_t a_max r a_t := by
  rw [doubleQTarget_self]
  linarith [hmax a]

/-- **Deterministic pointwise dominance for Double Q-learning evaluation**: evaluating the
$\tilde{Q}_1$-selected action $a_{\max}$ under the fixed second network $\tilde{Q}_2$ never
exceeds $\tilde{Q}_2$'s own maximum value $\tilde{Q}_2(a_{2,\max})$. Note that `main.tex` cites
Hasselt et al. without stating or proving a stochastic expectation theorem over estimation noise. -/
theorem doubleQ_eval_le_max {α : Type*} {Q2_tilde : α → ℝ} (a_max : α) {a2_max : α}
    (h2 : IsGreedyAction Q2_tilde a2_max) :
    Q2_tilde a_max ≤ Q2_tilde a2_max :=
  h2 a_max

/-- Strict pointwise dominance: whenever the $\tilde{Q}_1$-greedy action $a_{\max}$ is not
simultaneously greedy for the fixed second network $\tilde{Q}_2$, the Double Q-learning evaluation
$\tilde{Q}_2(a_{\max})$ is strictly smaller than $\tilde{Q}_2(a_{2,\max})$. -/
theorem doubleQ_eval_lt_max_of_not_isGreedyAction {α : Type*} {Q2_tilde : α → ℝ} {a_max a2_max : α}
    (h2 : IsGreedyAction Q2_tilde a2_max) (hnot : ¬ IsGreedyAction Q2_tilde a_max) :
    Q2_tilde a_max < Q2_tilde a2_max := by
  refine lt_of_le_of_ne (h2 a_max) fun heq ↦ hnot fun a ↦ ?_
  rw [heq]
  exact h2 a

/-- At the updated action $a_t$, the Double Q-learning target is bounded above by the single-network
Q-learning target evaluated at $\tilde{Q}_2$'s greedy action $a_{2,\max}$. -/
theorem doubleQTarget_le_singleQTarget {α : Type*} [DecidableEq α] (Q Q2_tilde : α → ℝ)
    (a_t a_max : α) {a2_max : α} (h2 : IsGreedyAction Q2_tilde a2_max) (r : ℝ) :
    doubleQTarget Q Q2_tilde a_t a_max r a_t ≤ doubleQTarget Q Q2_tilde a_t a2_max r a_t := by
  simp only [doubleQTarget_self]
  linarith [h2 a_max]

end DoubleQLearning

/-! ### Section IV-C, Equations (11)–(12): ALOHA Load Estimation -/

section LoadEstimation

/-- Theoretical ratio of successful transmissions to total transmissions $(1 - p_T)^{L - 1}$ on a
channel with load $L$ in slotted ALOHA (Equation 11). -/
def alohaSuccessRatio (p_T : ℝ) (L : ℕ) : ℝ :=
  (1 - p_T) ^ (L - 1)

/-- Definitional equation for `alohaSuccessRatio`. -/
theorem alohaSuccessRatio_def (p_T : ℝ) (L : ℕ) :
    alohaSuccessRatio p_T L = (1 - p_T) ^ (L - 1) := by
  rfl

/-- Pointwise unfolding of `alohaSuccessRatio`. -/
@[grind =]
theorem alohaSuccessRatio_apply (p_T : ℝ) (L : ℕ) :
    alohaSuccessRatio p_T L = (1 - p_T) ^ (L - 1) := by
  rfl

/-- On a single-user channel ($L = 1$), the theoretical ALOHA success ratio is $1$. -/
@[simp]
theorem alohaSuccessRatio_one (p_T : ℝ) : alohaSuccessRatio p_T 1 = 1 := by
  simp [alohaSuccessRatio]

/-- Decomposition of the unconditional success probability as $P_{\mathrm{succ}} = p_T \cdot
\mathrm{alohaSuccessRatio}(p_T, L)$. -/
theorem alohaProbSucc_eq_mul_alohaSuccessRatio (p_T : ℝ) (L : ℕ) :
    alohaProbSucc p_T L = p_T * alohaSuccessRatio p_T L := by
  rfl

/-- **ALOHA channel load estimator (Equation 12)**:
$\hat{L} = 1 + \left\lceil \frac{\log(N_{st} / N_T)}{\log(1 - p_T)} \right\rceil$,
where $N_{st}$ is the number of successful transmissions, $N_T$ is the total number of
transmissions, and $p_T$ is the ALOHA transmission probability. -/
noncomputable def estimatedLoad (p_T N_st N_T : ℝ) : ℤ :=
  1 + ⌈Real.log (N_st / N_T) / Real.log (1 - p_T)⌉

/-- Definitional equation for `estimatedLoad`. -/
theorem estimatedLoad_def (p_T N_st N_T : ℝ) :
    estimatedLoad p_T N_st N_T = 1 + ⌈Real.log (N_st / N_T) / Real.log (1 - p_T)⌉ := by
  rfl

/-- Pointwise evaluation of `estimatedLoad`. -/
@[grind =]
theorem estimatedLoad_apply (p_T N_st N_T : ℝ) :
    estimatedLoad p_T N_st N_T = 1 + ⌈Real.log (N_st / N_T) / Real.log (1 - p_T)⌉ := by
  rfl

/-- **Exact Load Recovery Theorem (Equations 11–12)**: for $p_T \in (0, 1)$ and any positive
integer channel load $L \ge 1$, if the empirical success ratio matches the theoretical ALOHA success
ratio $N_{st} / N_T = (1 - p_T)^{L - 1}$, then the load estimator recovers $\hat{L} = L$
identically. -/
theorem estimatedLoad_eq_of_ratio_eq {p_T N_st N_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1) {L : ℕ}
    (hL : 1 ≤ L) (hratio : N_st / N_T = (1 - p_T) ^ (L - 1)) :
    estimatedLoad p_T N_st N_T = (L : ℤ) := by
  have hlog_neg : Real.log (1 - p_T) < 0 :=
    Real.log_neg (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
  rw [estimatedLoad, hratio, Real.log_pow, mul_div_cancel_right₀ _ hlog_neg.ne]
  have hcast : ((L - 1 : ℕ) : ℝ) = (((L - 1 : ℕ) : ℤ) : ℝ) := by norm_cast
  rw [hcast, Int.ceil_intCast]
  omega

/-- Exact load recovery when $N_{st} = N_T (1 - p_T)^{L - 1}$ with $N_T > 0$ and $L \ge 1$. -/
theorem estimatedLoad_eq_of_mul_eq {p_T N_st N_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1)
    (hNT : 0 < N_T) {L : ℕ} (hL : 1 ≤ L) (hmul : N_st = N_T * (1 - p_T) ^ (L - 1)) :
    estimatedLoad p_T N_st N_T = (L : ℤ) := by
  refine estimatedLoad_eq_of_ratio_eq hp0 hp1 hL ?_
  rw [hmul, mul_div_cancel_left₀ _ hNT.ne']

/-- **Interval Robustness Theorem for ALOHA Load Estimation**: for $p_T \in (0, 1)$ and any integer
load $L \ge 2$, whenever the empirical success rate $N_{st} / N_T$ lies in the half-open interval
$[(1 - p_T)^{L - 1}, (1 - p_T)^{L - 2})$, the ceiling estimator quantizes to $\hat{L} = L$. -/
theorem estimatedLoad_eq_of_ratio_mem_Ico {p_T N_st N_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1)
    {L : ℕ} (hL : 2 ≤ L) (hlo : (1 - p_T) ^ (L - 1) ≤ N_st / N_T)
    (hhi : N_st / N_T < (1 - p_T) ^ (L - 2)) :
    estimatedLoad p_T N_st N_T = (L : ℤ) := by
  have h1p_pos : 0 < 1 - p_T := sub_pos.mpr hp1
  have hpow_pos : 0 < (1 - p_T) ^ (L - 1) := pow_pos h1p_pos (L - 1)
  have hratio_pos : 0 < N_st / N_T := lt_of_lt_of_le hpow_pos hlo
  have hlog_neg : Real.log (1 - p_T) < 0 := Real.log_neg h1p_pos (sub_lt_self 1 hp0)
  have hlog_lo : Real.log ((1 - p_T) ^ (L - 1)) ≤ Real.log (N_st / N_T) :=
    Real.log_le_log hpow_pos hlo
  have hlog_hi : Real.log (N_st / N_T) < Real.log ((1 - p_T) ^ (L - 2)) :=
    Real.log_lt_log hratio_pos hhi
  rw [Real.log_pow] at hlog_lo hlog_hi
  have hdiv_le : Real.log (N_st / N_T) / Real.log (1 - p_T) ≤ ((L - 1 : ℕ) : ℝ) :=
    (div_le_iff_of_neg hlog_neg).mpr hlog_lo
  have hdiv_gt : ((L - 2 : ℕ) : ℝ) < Real.log (N_st / N_T) / Real.log (1 - p_T) :=
    (lt_div_iff_of_neg hlog_neg).mpr hlog_hi
  have hceil : ⌈Real.log (N_st / N_T) / Real.log (1 - p_T)⌉ = ((L - 1 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, by exact_mod_cast hdiv_le⟩
    have hsub : (((L - 1 : ℕ) : ℤ) : ℝ) - 1 = ((L - 2 : ℕ) : ℝ) := by
      push_cast
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
    linarith
  rw [estimatedLoad, hceil]
  omega

/-- **Collision-free boundary**: for $p_T \in (0, 1)$, when all $N_T \ne 0$ transmissions succeed
($N_{st} = N_T$), the load estimator returns $\hat{L} = 1$. -/
@[simp]
theorem estimatedLoad_self {p_T N_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1) (hNT : N_T ≠ 0) :
    estimatedLoad p_T N_T N_T = 1 := by
  simpa using estimatedLoad_eq_of_ratio_eq hp0 hp1 (L := 1) le_rfl (by simp [hNT])

/-- **Antitonicity of estimated load in empirical success count**: for $p_T \in (0, 1)$, $N_T > 0$,
and $0 < N_{st, 1} \le N_{st, 2}$, a higher number of successful transmissions produces a lower or
equal estimated channel load. -/
theorem estimatedLoad_anti_of_le {p_T N_st₁ N_st₂ N_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1)
    (hNT : 0 < N_T) (h1 : 0 < N_st₁) (hle : N_st₁ ≤ N_st₂) :
    estimatedLoad p_T N_st₂ N_T ≤ estimatedLoad p_T N_st₁ N_T := by
  have hlog_neg : Real.log (1 - p_T) < 0 :=
    Real.log_neg (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
  have hlog_le : Real.log (N_st₁ / N_T) ≤ Real.log (N_st₂ / N_T) :=
    Real.log_le_log (div_pos h1 hNT) (div_le_div_of_nonneg_right hle hNT.le)
  have hceil := Int.ceil_le_ceil (div_le_div_of_nonpos_of_le hlog_neg.le hlog_le)
  unfold estimatedLoad
  omega

/-- **Unit lower bound on estimated load**: whenever $p_T \in (0, 1)$ and $0 < N_{st} \le N_T$, the
estimated channel load satisfies $1 \le \hat{L}$. -/
theorem one_le_estimatedLoad {p_T N_st N_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1)
    (hNst : 0 < N_st) (hle : N_st ≤ N_T) :
    1 ≤ estimatedLoad p_T N_st N_T := by
  have hNT : 0 < N_T := lt_of_lt_of_le hNst hle
  calc
    1 = estimatedLoad p_T N_T N_T := (estimatedLoad_self hp0 hp1 hNT.ne').symm
    _ ≤ estimatedLoad p_T N_st N_T := estimatedLoad_anti_of_le hp0 hp1 hNT hNst hle

end LoadEstimation

/-! ### Section IV-E & Section V: Complexity Analysis & Simulation Regimes -/

section ComplexityAndSimulation

/-- Leading-order per-step operation count $K \lfloor \log_2 M \rfloor$ modeling the $O(K \log M)$
top-$M$ channel selection complexity in `main.tex:287`. -/
def topMSelectionComplexity (K M : ℕ) : ℕ :=
  K * Nat.log2 M

/-- Definitional equation for `topMSelectionComplexity`. -/
theorem topMSelectionComplexity_def (K M : ℕ) :
    topMSelectionComplexity K M = K * Nat.log2 M := by
  rfl

/-- Leading-order per-step DQN multiplication count $K n + (N_L - 1) n^2$ for an $N_L$-layer
network ($N_L \ge 1$) with input size $K$ and hidden layer width $n$, modeling the
$O(K n + (N_L - 1) n^2)$ forward/backward cost in Equation (13) (`main.tex:289–293`). -/
def dqnStepComplexity (K N_L n : ℕ) : ℕ :=
  K * n + (N_L - 1) * n ^ 2

/-- Definitional equation for `dqnStepComplexity`. -/
theorem dqnStepComplexity_def (K N_L n : ℕ) :
    dqnStepComplexity K N_L n = K * n + (N_L - 1) * n ^ 2 := by
  rfl

/-- Combined leading-order per-step operation count
$K n + (N_L - 1) n^2 + K \lfloor \log_2 M \rfloor$ of one D3RL forward/backward and top-$M$
selection step. -/
def d3rlStepComplexity (K M N_L n : ℕ) : ℕ :=
  dqnStepComplexity K N_L n + topMSelectionComplexity K M

/-- Definitional equation for `d3rlStepComplexity`. -/
theorem d3rlStepComplexity_def (K M N_L n : ℕ) :
    d3rlStepComplexity K M N_L n = dqnStepComplexity K N_L n + topMSelectionComplexity K M := by
  rfl

/-- Leading-order total training phase operation count per user over $R$ iterations, $E$
episodes, and $T$ time steps:
$R E T (K n + (N_L - 1) n^2 + K \lfloor \log_2 M \rfloor)$, modeling
$O(R E T (K n + (N_L - 1) n^2 + K \log M))$ in `main.tex:294–297`. -/
def d3rlTrainingComplexity (R E T K M N_L n : ℕ) : ℕ :=
  R * E * T * (K * n + (N_L - 1) * n ^ 2 + K * Nat.log2 M)

/-- Definitional equation for `d3rlTrainingComplexity`. -/
theorem d3rlTrainingComplexity_def (R E T K M N_L n : ℕ) :
    d3rlTrainingComplexity R E T K M N_L n =
      R * E * T * (K * n + (N_L - 1) * n ^ 2 + K * Nat.log2 M) := by
  rfl

/-- Factorization of `d3rlTrainingComplexity` as $(R \cdot E \cdot T) \cdot
\mathrm{d3rlStepComplexity}(K, M, N_L, n)$. -/
theorem d3rlTrainingComplexity_eq_mul_d3rlStepComplexity (R E T K M N_L n : ℕ) :
    d3rlTrainingComplexity R E T K M N_L n = R * E * T * d3rlStepComplexity K M N_L n := by
  rfl

/-- Strict positivity of `topMSelectionComplexity` when $K \ge 1$ and $M \ge 2$. -/
theorem topMSelectionComplexity_pos {K M : ℕ} (hK : 0 < K) (hM : 2 ≤ M) :
    0 < topMSelectionComplexity K M := by
  unfold topMSelectionComplexity
  have hlog : 1 ≤ Nat.log2 M := (Nat.le_log2 (by omega)).mpr hM
  exact Nat.mul_pos hK (by omega)

/-- Strict positivity of `dqnStepComplexity` when $K \ge 1$ and $n \ge 1$. -/
theorem dqnStepComplexity_pos {K N_L n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    0 < dqnStepComplexity K N_L n :=
  Nat.add_pos_left (Nat.mul_pos hK hn) _

/-- Strict positivity of `d3rlTrainingComplexity` under positive training and network parameters. -/
theorem d3rlTrainingComplexity_pos {R E T K M N_L n : ℕ} (hR : 0 < R) (hE : 0 < E) (hT : 0 < T)
    (hK : 0 < K) (hn : 0 < n) :
    0 < d3rlTrainingComplexity R E T K M N_L n := by
  rw [d3rlTrainingComplexity_eq_mul_d3rlStepComplexity]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hR hE) hT)
    (Nat.add_pos_left (dqnStepComplexity_pos hK hn) _)

/-- Monotonicity of `Nat.log2`. -/
private lemma nat_log2_mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) : Nat.log2 M₁ ≤ Nat.log2 M₂ := by
  rcases Nat.eq_zero_or_pos M₁ with rfl | hM₁
  · simp
  · rcases Nat.eq_zero_or_pos (Nat.log2 M₁) with h0 | hlog
    · omega
    · exact (Nat.le_log2 (by omega)).mpr (((Nat.le_log2 (by omega)).mp le_rfl).trans hM)

/-- Monotonicity of `topMSelectionComplexity` in $K$ and $M$. -/
theorem topMSelectionComplexity_mono {K₁ K₂ M₁ M₂ : ℕ} (hK : K₁ ≤ K₂) (hM : M₁ ≤ M₂) :
    topMSelectionComplexity K₁ M₁ ≤ topMSelectionComplexity K₂ M₂ :=
  Nat.mul_le_mul hK (nat_log2_mono hM)

/-- Monotonicity of `dqnStepComplexity` in $(K, N_L, n)$. -/
theorem dqnStepComplexity_mono {K₁ K₂ N_L₁ N_L₂ n₁ n₂ : ℕ} (hK : K₁ ≤ K₂) (hN : N_L₁ ≤ N_L₂)
    (hn : n₁ ≤ n₂) :
    dqnStepComplexity K₁ N_L₁ n₁ ≤ dqnStepComplexity K₂ N_L₂ n₂ :=
  Nat.add_le_add (Nat.mul_le_mul hK hn)
    (Nat.mul_le_mul (Nat.sub_le_sub_right hN 1) (Nat.pow_le_pow_left hn 2))

/-- Monotonicity of `d3rlTrainingComplexity` across all seven parameters $(R, E, T, K, M, N_L,
n)$. -/
theorem d3rlTrainingComplexity_mono {R₁ R₂ E₁ E₂ T₁ T₂ K₁ K₂ M₁ M₂ N_L₁ N_L₂ n₁ n₂ : ℕ}
    (hR : R₁ ≤ R₂) (hE : E₁ ≤ E₂) (hT : T₁ ≤ T₂) (hK : K₁ ≤ K₂) (hM : M₁ ≤ M₂)
    (hN : N_L₁ ≤ N_L₂) (hn : n₁ ≤ n₂) :
    d3rlTrainingComplexity R₁ E₁ T₁ K₁ M₁ N_L₁ n₁ ≤
      d3rlTrainingComplexity R₂ E₂ T₂ K₂ M₂ N_L₂ n₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hR hE) hT)
    (Nat.add_le_add (dqnStepComplexity_mono hK hN hn) (topMSelectionComplexity_mono hK hM))

/-- In the Table I simulation regime ($N = 100$ users, $K = 50$ channels, Figure 3), the top-$M$
selection overhead for $M \in \{2, 3, 4, 8\}$ evaluates to $(50, 50, 100, 150)$. -/
@[simp]
theorem topMSelectionComplexity_tableI_50 :
    (topMSelectionComplexity 50 2, topMSelectionComplexity 50 3,
      topMSelectionComplexity 50 4, topMSelectionComplexity 50 8) = (50, 50, 100, 150) := by
  decide

/-- In the Table I high-load simulation regime ($N = 100$ users, $K = 25$ channels, Figure 4), the
top-$M$ selection overhead for $M \in \{2, 3, 4, 8\}$ evaluates to $(25, 25, 50, 75)$. -/
@[simp]
theorem topMSelectionComplexity_tableI_25 :
    (topMSelectionComplexity 25 2, topMSelectionComplexity 25 3,
      topMSelectionComplexity 25 4, topMSelectionComplexity 25 8) = (25, 25, 50, 75) := by
  decide

/-- Parametric overhead increment between $M = 2$ and $M = 8$ for arbitrary $(K, N_L, n)$:
increasing $M = 2$ to $M = 8$ adds exactly $2 K$ selection operations (`main.tex:358`). -/
theorem d3rlStepComplexity_eight_eq_two_add (K N_L n : ℕ) :
    d3rlStepComplexity K 8 N_L n = d3rlStepComplexity K 2 N_L n + 2 * K := by
  simp only [d3rlStepComplexity, topMSelectionComplexity,
    show Nat.log2 8 = 3 by decide, show Nat.log2 2 = 1 by decide]
  ring

/-- In the Table I regime $K = 50$ (`main.tex:311`), increasing $M = 2$ to $M = 8$ adds exactly
$100$ selection operations to the per-step cost for any $(N_L, n)$ (`main.tex:358`). -/
theorem d3rlStepComplexity_tableI_50_diff (N_L n : ℕ) :
    d3rlStepComplexity 50 8 N_L n = d3rlStepComplexity 50 2 N_L n + 100 := by
  simpa using d3rlStepComplexity_eight_eq_two_add 50 N_L n

/-- Illustrative numerical evaluation of per-step complexity at $K = 50$ (Table I, `main.tex:311`)
with assumed $N_L = 100$ and $n = 100$ (note that Table II, `main.tex:330–332`, lists $100$ LSTM,
$10$ advantage, and $10$ value layers without specifying a uniform layer width $n$). -/
@[simp]
theorem d3rlStepComplexity_tableII_50 :
    (dqnStepComplexity 50 100 100, d3rlStepComplexity 50 2 100 100,
      d3rlStepComplexity 50 8 100 100) = (995000, 995050, 995150) := by
  decide

end ComplexityAndSimulation

/-! ### Section I & IV: Top-$M$ Equalized-Utility Game & Congestion Potential Equilibrium -/

section TopMCongestionGame

/-- Pure channel load $L_c(k) = |\{n \in \mathrm{Fin}\, N \mid k_n = c\}|$ on channel
$c \in \mathrm{Fin}\, K$ under a pure channel assignment $k : \mathrm{Fin}\, N \to
\mathrm{Fin}\, K$. -/
def pureChannelLoad {N K : ℕ} (k : Fin N → Fin K) (c : Fin K) : ℕ :=
  (Finset.univ.filter fun n ↦ k n = c).card

/-- Definitional equation for `pureChannelLoad`. -/
theorem pureChannelLoad_def {N K : ℕ} (k : Fin N → Fin K) (c : Fin K) :
    pureChannelLoad k c = (Finset.univ.filter fun n ↦ k n = c).card := by
  rfl

/-- Opponent channel load $L_{c,-n}(k) = |\{m \in \mathrm{Fin}\, N \setminus \{n\} \mid k_m = c\}|$
on channel $c \in \mathrm{Fin}\, K$ excluding user $n$. -/
def otherChannelLoad {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) (c : Fin K) : ℕ :=
  ((Finset.univ.erase n).filter fun m ↦ k m = c).card

/-- Definitional equation for `otherChannelLoad`. -/
theorem otherChannelLoad_def {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) (c : Fin K) :
    otherChannelLoad k n c = ((Finset.univ.erase n).filter fun m ↦ k m = c).card := by
  rfl

/-- Unilateral updates by player $n$ do not alter the opponent load $L_{c,-n}$. -/
@[simp]
theorem otherChannelLoad_update {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) (c' c : Fin K) :
    otherChannelLoad (Function.update k n c') n c = otherChannelLoad k n c := by
  unfold otherChannelLoad
  congr 1
  refine Finset.filter_congr fun m hm ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

/-- Decomposition of total channel load $L_c(k)$ into opponent load $L_{c,-n}(k)$ plus the
indicator of whether player $n$ chooses channel $c$. -/
theorem pureChannelLoad_eq_otherChannelLoad_add_ite {N K : ℕ} (k : Fin N → Fin K) (n : Fin N)
    (c : Fin K) :
    pureChannelLoad k c = otherChannelLoad k n c + if k n = c then 1 else 0 := by
  unfold pureChannelLoad otherChannelLoad
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ n)]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · omega

/-- The load on player $n$'s currently selected channel $k_n$ equals $L_{k_n,-n}(k) + 1$. -/
theorem pureChannelLoad_self_eq_otherChannelLoad_add_one {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) :
    pureChannelLoad k (k n) = otherChannelLoad k n (k n) + 1 := by
  simpa using pureChannelLoad_eq_otherChannelLoad_add_ite k n (k n)

/-- On any channel $c \ne k_n$ not chosen by player $n$, the total load equals the opponent load
$L_{c,-n}(k)$. -/
theorem pureChannelLoad_of_ne_eq_otherChannelLoad {N K : ℕ} (k : Fin N → Fin K) (n : Fin N)
    {c : Fin K} (hc : k n ≠ c) :
    pureChannelLoad k c = otherChannelLoad k n c := by
  simpa [hc] using pureChannelLoad_eq_otherChannelLoad_add_ite k n c

/-- When player $n$ switches to channel $c$, the resulting load on channel $c$ is
$L_{c,-n}(k) + 1$. -/
@[simp]
theorem pureChannelLoad_update_self {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) (c : Fin K) :
    pureChannelLoad (Function.update k n c) c = otherChannelLoad k n c + 1 := by
  simpa using pureChannelLoad_self_eq_otherChannelLoad_add_one (Function.update k n c) n

/-- When player $n$ switches to channel $c' \ne c$, the load on channel $c$ equals
$L_{c,-n}(k)$. -/
theorem pureChannelLoad_update_of_ne {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) {c' c : Fin K}
    (hc : c' ≠ c) :
    pureChannelLoad (Function.update k n c') c = otherChannelLoad k n c := by
  rw [pureChannelLoad_of_ne_eq_otherChannelLoad (Function.update k n c') n (by simpa using hc),
    otherChannelLoad_update]

/-- The load on player $n$'s selected channel $k_n$ is always at least $1$. -/
theorem one_le_pureChannelLoad_self {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) :
    1 ≤ pureChannelLoad k (k n) := by
  rw [pureChannelLoad_self_eq_otherChannelLoad_add_one]
  omega

/-- **Top-$M$ equalized-channel utility (`main.tex:76–83, 162–165`)**: each player $n$ treats all
channels in its top-$M$ candidate set $S_n \subseteq \mathrm{Fin}\, K$ as having equal base value
$v_n > 0$ (and $0$ outside $S_n$), yielding expected ALOHA throughput
$v_n \cdot P_{\mathrm{succ}}(p_T, L_{k_n}(k)) = v_n p_T (1 - p_T)^{L_{k_n}(k) - 1}$ when
$k_n \in S_n$. -/
def topMEqualizedUtility {N K : ℕ} (S : Fin N → Finset (Fin K)) (v : Fin N → ℝ) (p_T : ℝ)
    (n : Fin N) (k : Fin N → Fin K) : ℝ :=
  if k n ∈ S n then v n * alohaProbSucc p_T (pureChannelLoad k (k n)) else 0

/-- Definitional equation for `topMEqualizedUtility`. -/
theorem topMEqualizedUtility_def {N K : ℕ} (S : Fin N → Finset (Fin K)) (v : Fin N → ℝ) (p_T : ℝ)
    (n : Fin N) (k : Fin N → Fin K) :
    topMEqualizedUtility S v p_T n k =
      if k n ∈ S n then v n * alohaProbSucc p_T (pureChannelLoad k (k n)) else 0 := by
  rfl

/-- Evaluation of `topMEqualizedUtility` when player $n$ unilaterally selects a candidate channel
$c \in S_n$. -/
@[simp]
theorem topMEqualizedUtility_update_of_mem {N K : ℕ} (S : Fin N → Finset (Fin K)) (v : Fin N → ℝ)
    (p_T : ℝ) (n : Fin N) (k : Fin N → Fin K) {c : Fin K} (hc : c ∈ S n) :
    topMEqualizedUtility S v p_T n (Function.update k n c) =
      v n * alohaProbSucc p_T (otherChannelLoad k n c + 1) := by
  simp [topMEqualizedUtility, hc]

/-- **Least-Loaded Best-Response Theorem (`main.tex:76–83`, Algorithm 1)**: for $p_T \in (0, 1)$ and
$v_n > 0$, a channel $c^* \in \mathrm{Fin}\, K$ is a constrained best response for user $n$ in the
top-$M$ equalized-utility game on $S_n$ if and only if $c^*$ minimizes the opponent channel load
$L_{c,-n}(k)$ over $S_n$. -/
theorem isBestResponseOn_topMEqualizedUtility_iff_isLeastLoadedIn {N K : ℕ}
    (S : Fin N → Finset (Fin K)) {v : Fin N → ℝ} {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1)
    {n : Fin N} (hvn : 0 < v n) (k : Fin N → Fin K) (c_star : Fin K) :
    GameTheory.IsBestResponseOn (fun m ↦ (S m : Set (Fin K))) (topMEqualizedUtility S v p_T)
      n k c_star ↔
      IsLeastLoadedIn (fun c ↦ (otherChannelLoad k n c : ℝ)) (S n) c_star := by
  simp only [GameTheory.isBestResponseOn_iff, Finset.mem_coe, IsLeastLoadedIn, Nat.cast_le]
  refine and_congr_right fun hc_star ↦ ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · have hineq := h c hc
    rw [topMEqualizedUtility_update_of_mem S v p_T n k hc,
      topMEqualizedUtility_update_of_mem S v p_T n k hc_star,
      mul_le_mul_iff_right₀ hvn,
      alohaProbSucc_le_alohaProbSucc_iff hp0 hp1 (by omega)] at hineq
    omega
  · rw [topMEqualizedUtility_update_of_mem S v p_T n k hc,
      topMEqualizedUtility_update_of_mem S v p_T n k hc_star,
      mul_le_mul_iff_right₀ hvn,
      alohaProbSucc_le_alohaProbSucc_iff hp0 hp1 (by omega)]
    exact Nat.add_le_add_right (h c hc) 1

/-- Sum of squared channel loads $\Phi_2(k) = \sum_{c \in \mathrm{Fin}\, K} L_c(k)^2$ for a pure
channel allocation $k : \mathrm{Fin}\, N \to \mathrm{Fin}\, K$. -/
def quadraticLoadSum {N K : ℕ} (k : Fin N → Fin K) : ℕ :=
  ∑ c : Fin K, (pureChannelLoad k c) ^ 2

/-- Definitional equation for `quadraticLoadSum`. -/
theorem quadraticLoadSum_def {N K : ℕ} (k : Fin N → Fin K) :
    quadraticLoadSum k = ∑ c : Fin K, (pureChannelLoad k c) ^ 2 := by
  rfl

/-- Rosenthal congestion potential $\Phi(k) = \sum_{c \in \mathrm{Fin}\, K} \frac{L_c(k)(L_c(k) -
1)}{2}$ counting the number of colliding user pairs across all $K$ channels. -/
def congestionPotential {N K : ℕ} (k : Fin N → Fin K) : ℤ :=
  ∑ c : Fin K, (pureChannelLoad k c : ℤ) * ((pureChannelLoad k c : ℤ) - 1) / 2

/-- Definitional equation for `congestionPotential`. -/
theorem congestionPotential_def {N K : ℕ} (k : Fin N → Fin K) :
    congestionPotential k =
      ∑ c : Fin K, (pureChannelLoad k c : ℤ) * ((pureChannelLoad k c : ℤ) - 1) / 2 := by
  rfl

/-- Decomposition of `quadraticLoadSum k` isolating player $n$'s contribution:
$\sum_c L_c(k)^2 = \sum_c L_{c,-n}(k)^2 + 2 L_{k_n,-n}(k) + 1$. -/
theorem quadraticLoadSum_eq_sum_otherChannelLoad_sq_add {N K : ℕ} (k : Fin N → Fin K)
    (n : Fin N) :
    quadraticLoadSum k =
      (∑ c : Fin K, (otherChannelLoad k n c) ^ 2) + (2 * otherChannelLoad k n (k n) + 1) := by
  unfold quadraticLoadSum
  have hterm (c : Fin K) :
      (pureChannelLoad k c) ^ 2 =
        (otherChannelLoad k n c) ^ 2 +
          if k n = c then 2 * otherChannelLoad k n c + 1 else 0 := by
    rw [pureChannelLoad_eq_otherChannelLoad_add_ite k n c]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

/-- **Unilateral potential difference identity for `quadraticLoadSum`**: when player $n$ switches
from $k_n$ to $c'$, the change in the sum of squared channel loads is exactly
$2 (L_{c',-n}(k) - L_{k_n,-n}(k))$. -/
theorem quadraticLoadSum_update_sub {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) (c' : Fin K) :
    (quadraticLoadSum (Function.update k n c') : ℤ) - (quadraticLoadSum k : ℤ) =
      2 * ((otherChannelLoad k n c' : ℤ) - (otherChannelLoad k n (k n) : ℤ)) := by
  have h1 := quadraticLoadSum_eq_sum_otherChannelLoad_sq_add k n
  have h2 := quadraticLoadSum_eq_sum_otherChannelLoad_sq_add (Function.update k n c') n
  simp only [otherChannelLoad_update, Function.update_self] at h2
  omega

/-- A unilateral switch by player $n$ to channel $c'$ weakly increases `quadraticLoadSum` if and
only if $L_{k_n,-n}(k) \le L_{c',-n}(k)$. -/
theorem quadraticLoadSum_le_update_iff {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) (c' : Fin K) :
    quadraticLoadSum k ≤ quadraticLoadSum (Function.update k n c') ↔
      otherChannelLoad k n (k n) ≤ otherChannelLoad k n c' := by
  have h1 := quadraticLoadSum_eq_sum_otherChannelLoad_sq_add k n
  have h2 := quadraticLoadSum_eq_sum_otherChannelLoad_sq_add (Function.update k n c') n
  simp only [otherChannelLoad_update, Function.update_self] at h2
  omega

/-- Decomposition of `congestionPotential k` isolating player $n$'s contribution. -/
theorem congestionPotential_eq_sum_otherChannelLoad_add {N K : ℕ} (k : Fin N → Fin K)
    (n : Fin N) :
    congestionPotential k =
      (∑ c : Fin K, (otherChannelLoad k n c : ℤ) * ((otherChannelLoad k n c : ℤ) - 1) / 2) +
        (otherChannelLoad k n (k n) : ℤ) := by
  unfold congestionPotential
  have hterm (c : Fin K) :
      (pureChannelLoad k c : ℤ) * ((pureChannelLoad k c : ℤ) - 1) / 2 =
        (otherChannelLoad k n c : ℤ) * ((otherChannelLoad k n c : ℤ) - 1) / 2 +
          if k n = c then (otherChannelLoad k n c : ℤ) else 0 := by
    rw [pureChannelLoad_eq_otherChannelLoad_add_ite k n c]
    split_ifs with h
    · push_cast
      have hmul : ((otherChannelLoad k n c : ℤ) + 1) * ((otherChannelLoad k n c : ℤ) + 1 - 1) =
          (otherChannelLoad k n c : ℤ) * ((otherChannelLoad k n c : ℤ) - 1) +
            2 * (otherChannelLoad k n c : ℤ) := by ring
      rw [hmul, Int.add_mul_ediv_left _ _ (by norm_num)]
    · simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

/-- **Exact Rosenthal potential game identity for `congestionPotential`**: when player $n$ switches
from $k_n$ to $c'$, the change in the congestion potential equals the change in opponent channel
load $L_{c',-n}(k) - L_{k_n,-n}(k)$. -/
theorem congestionPotential_update_sub {N K : ℕ} (k : Fin N → Fin K) (n : Fin N) (c' : Fin K) :
    congestionPotential (Function.update k n c') - congestionPotential k =
      (otherChannelLoad k n c' : ℤ) - (otherChannelLoad k n (k n) : ℤ) := by
  have h1 := congestionPotential_eq_sum_otherChannelLoad_add k n
  have h2 := congestionPotential_eq_sum_otherChannelLoad_add (Function.update k n c') n
  simp only [otherChannelLoad_update, Function.update_self] at h2
  linarith

/-- **Characterization of constrained pure Nash equilibria via least-loaded selection**: for
$p_T \in (0, 1)$ and positive valuations $v_n > 0$, a pure channel profile $k$ is a constrained pure
Nash equilibrium of `topMEqualizedUtility` on $S$ if and only if every user $n$ selects a channel
$k_n \in S_n$ minimizing opponent load $L_{c,-n}(k)$ over $S_n$. -/
theorem isNashEquilibriumOn_topMEqualizedUtility_iff_forall_isLeastLoadedIn {N K : ℕ}
    (S : Fin N → Finset (Fin K)) {v : Fin N → ℝ} {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1)
    (hv : ∀ n, 0 < v n) (k : Fin N → Fin K) :
    GameTheory.IsNashEquilibriumOn (fun n ↦ (S n : Set (Fin K))) (topMEqualizedUtility S v p_T) k ↔
      ∀ n, IsLeastLoadedIn (fun c ↦ (otherChannelLoad k n c : ℝ)) (S n) (k n) := by
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  exact forall_congr' fun n ↦
    isBestResponseOn_topMEqualizedUtility_iff_isLeastLoadedIn S hp0 hp1 (hv n) k (k n)

/-- **Characterization of constrained pure Nash equilibria via `quadraticLoadSum`**: for
$p_T \in (0, 1)$ and $v_n > 0$, a profile $k$ is a constrained pure Nash equilibrium of
`topMEqualizedUtility` on $S$ if and only if $k_n \in S_n$ for all $n$ and no unilateral deviation
to $c' \in S_n$ strictly decreases `quadraticLoadSum`. -/
theorem isNashEquilibriumOn_topMEqualizedUtility_iff_quadraticLoadSum_le {N K : ℕ}
    (S : Fin N → Finset (Fin K)) {v : Fin N → ℝ} {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1)
    (hv : ∀ n, 0 < v n) (k : Fin N → Fin K) :
    GameTheory.IsNashEquilibriumOn (fun n ↦ (S n : Set (Fin K))) (topMEqualizedUtility S v p_T) k ↔
      (∀ n, k n ∈ S n) ∧
        ∀ n, ∀ c' ∈ S n, quadraticLoadSum k ≤ quadraticLoadSum (Function.update k n c') := by
  rw [isNashEquilibriumOn_topMEqualizedUtility_iff_forall_isLeastLoadedIn S hp0 hp1 hv]
  simp only [IsLeastLoadedIn, Nat.cast_le, ← quadraticLoadSum_le_update_iff, forall_and]

/-- **Existence of constrained pure Nash equilibria in the top-$M$ equalized-utility game**: for any
nonempty top-$M$ candidate channel sets $S_n \subseteq \mathrm{Fin}\, K$, transmission probability
$p_T \in (0, 1)$, and positive channel valuations $v_n > 0$, there exists a pure channel allocation
$k : \mathrm{Fin}\, N \to \mathrm{Fin}\, K$ that is a constrained pure Nash equilibrium of
`topMEqualizedUtility S v p_T` on $S$ (in which every user transmits on one of its $M$ best channels
and chooses a least-loaded channel in $S_n$). -/
theorem exists_isNashEquilibriumOn_topMEqualizedUtility {N K : ℕ}
    (S : Fin N → Finset (Fin K)) (hS : ∀ n, (S n).Nonempty) {v : Fin N → ℝ} {p_T : ℝ}
    (hp0 : 0 < p_T) (hp1 : p_T < 1) (hv : ∀ n, 0 < v n) :
    ∃ k : Fin N → Fin K,
      GameTheory.IsNashEquilibriumOn (fun n ↦ (S n : Set (Fin K)))
        (topMEqualizedUtility S v p_T) k := by
  let F : Finset (Fin N → Fin K) := Finset.univ.filter fun k ↦ ∀ n, k n ∈ S n
  have hF_ne : F.Nonempty :=
    ⟨fun n ↦ (hS n).choose,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun n ↦ (hS n).choose_spec⟩⟩
  obtain ⟨k_star, hk_star_mem, hk_star_min⟩ := Finset.exists_min_image F quadraticLoadSum hF_ne
  have hk_star_S : ∀ n, k_star n ∈ S n := (Finset.mem_filter.mp hk_star_mem).2
  refine ⟨k_star,
    (isNashEquilibriumOn_topMEqualizedUtility_iff_quadraticLoadSum_le S hp0 hp1 hv k_star).mpr
      ⟨hk_star_S, fun n c' hc' ↦ hk_star_min (Function.update k_star n c') ?_⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ ?_⟩
  by_cases hmn : m = n
  · subst hmn
    simpa using hc'
  · simpa [hmn] using hk_star_S m

/-- Conservation of users across channels: the sum of `pureChannelLoad k c` over all channels
$c \in \mathrm{Fin}\, K$ equals the total number of users $N$. -/
@[simp]
theorem sum_pureChannelLoad {N K : ℕ} (k : Fin N → Fin K) :
    ∑ c : Fin K, pureChannelLoad k c = N := by
  unfold pureChannelLoad
  simpa using (Finset.card_eq_sum_card_fiberwise
    (f := k) (s := Finset.univ) (t := Finset.univ) (fun n _ ↦ Finset.mem_univ (k n))).symm

/-- **Lagrange pairwise load-variance identity**:
$\sum_{c_1, c_2 \in \mathrm{Fin}\, K} (L_{c_1}(k) - L_{c_2}(k))^2 =
2 (K \sum_{c} L_c(k)^2 - N^2)$. -/
theorem sum_sq_sub_pureChannelLoad {N K : ℕ} (k : Fin N → Fin K) :
    (∑ c₁ : Fin K, ∑ c₂ : Fin K, ((pureChannelLoad k c₁ : ℤ) - (pureChannelLoad k c₂ : ℤ)) ^ 2) =
      2 * ((K : ℤ) * (quadraticLoadSum k : ℤ) - (N : ℤ) ^ 2) := by
  have hsum : (∑ c : Fin K, (pureChannelLoad k c : ℤ)) = (N : ℤ) := by
    exact_mod_cast sum_pureChannelLoad k
  have hsq : (∑ c : Fin K, (pureChannelLoad k c : ℤ) ^ 2) = (quadraticLoadSum k : ℤ) := by
    unfold quadraticLoadSum
    push_cast
    rfl
  have hexpand (c₁ c₂ : Fin K) :
      ((pureChannelLoad k c₁ : ℤ) - (pureChannelLoad k c₂ : ℤ)) ^ 2 =
        (pureChannelLoad k c₁ : ℤ) ^ 2 + (pureChannelLoad k c₂ : ℤ) ^ 2 -
          2 * ((pureChannelLoad k c₁ : ℤ) * (pureChannelLoad k c₂ : ℤ)) := by
    ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsq, hsum,
    ← Finset.sum_mul, hsum]
  ring

/-- **Cauchy–Schwarz lower bound on quadratic channel load**: for every pure channel allocation
$k : \mathrm{Fin}\, N \to \mathrm{Fin}\, K$, $N^2 \le K \cdot \mathrm{quadraticLoadSum}(k)$. -/
theorem sq_numUsers_le_mul_quadraticLoadSum {N K : ℕ} (k : Fin N → Fin K) :
    N ^ 2 ≤ K * quadraticLoadSum k := by
  have hnonneg :
      0 ≤ ∑ c₁ : Fin K, ∑ c₂ : Fin K,
        ((pureChannelLoad k c₁ : ℤ) - (pureChannelLoad k c₂ : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦ sq_nonneg _
  rw [sum_sq_sub_pureChannelLoad] at hnonneg
  have hle : (N : ℤ) ^ 2 ≤ (K : ℤ) * (quadraticLoadSum k : ℤ) := by linarith
  exact_mod_cast hle

/-- A balanced channel allocation (`∀ c₁ c₂, pureChannelLoad k c₁ = pureChannelLoad k c₂`, i.e.,
load $N / K$ on every channel) achieves the Cauchy–Schwarz lower bound
$K \cdot \mathrm{quadraticLoadSum}(k) = N^2$ with equality. -/
theorem mul_quadraticLoadSum_eq_sq_of_balanced_load {N K : ℕ} {k : Fin N → Fin K}
    (hbal : ∀ c₁ c₂ : Fin K, pureChannelLoad k c₁ = pureChannelLoad k c₂) :
    K * quadraticLoadSum k = N ^ 2 := by
  have hzero :
      (∑ c₁ : Fin K, ∑ c₂ : Fin K,
        ((pureChannelLoad k c₁ : ℤ) - (pureChannelLoad k c₂ : ℤ)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun c₁ _ ↦ Finset.sum_eq_zero fun c₂ _ ↦ ?_
    rw [hbal c₁ c₂, sub_self, sq, mul_zero]
  rw [sum_sq_sub_pureChannelLoad] at hzero
  have heq : (K : ℤ) * (quadraticLoadSum k : ℤ) = (N : ℤ) ^ 2 := by linarith
  exact_mod_cast heq

/-- Every balanced channel allocation globally minimizes `quadraticLoadSum` across all channel
assignments $k' : \mathrm{Fin}\, N \to \mathrm{Fin}\, K$. -/
theorem quadraticLoadSum_le_of_balanced_load {N K : ℕ} {k : Fin N → Fin K}
    (hbal : ∀ c₁ c₂ : Fin K, pureChannelLoad k c₁ = pureChannelLoad k c₂)
    (k' : Fin N → Fin K) :
    quadraticLoadSum k ≤ quadraticLoadSum k' := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [quadraticLoadSum]
  · have hle : K * quadraticLoadSum k ≤ K * quadraticLoadSum k' := by
      rw [mul_quadraticLoadSum_eq_sq_of_balanced_load hbal]
      exact sq_numUsers_le_mul_quadraticLoadSum k'
    exact Nat.le_of_mul_le_mul_left hle hK

/-- **Optimality and Nash equilibrium stability of balanced top-$M$ allocations (`main.tex:76–83,
358`)**: any feasible top-$M$ profile $k$ ($\forall n,\, k_n \in S_n$) with balanced channel loads
($\forall c_1, c_2,\, L_{c_1}(k) = L_{c_2}(k)$) globally minimizes `quadraticLoadSum` and is
therefore unconditionally a constrained pure Nash equilibrium of `topMEqualizedUtility`. -/
theorem isNashEquilibriumOn_of_balanced_load {N K : ℕ} (S : Fin N → Finset (Fin K))
    {v : Fin N → ℝ} {p_T : ℝ} (hp0 : 0 < p_T) (hp1 : p_T < 1) (hv : ∀ n, 0 < v n)
    {k : Fin N → Fin K} (hfeas : ∀ n, k n ∈ S n)
    (hbal : ∀ c₁ c₂ : Fin K, pureChannelLoad k c₁ = pureChannelLoad k c₂) :
    GameTheory.IsNashEquilibriumOn (fun n ↦ (S n : Set (Fin K))) (topMEqualizedUtility S v p_T) k :=
  (isNashEquilibriumOn_topMEqualizedUtility_iff_quadraticLoadSum_le S hp0 hp1 hv k).mpr
    ⟨hfeas, fun n c' _ ↦ quadraticLoadSum_le_of_balanced_load hbal (Function.update k n c')⟩

end TopMCongestionGame

end Papers.arxiv_2104_02059
