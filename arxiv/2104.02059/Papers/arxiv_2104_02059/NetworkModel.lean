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
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Slotted Multi-Channel ALOHA Network Model and Random Access Game

This module formalizes the slotted multi-channel ALOHA wireless network model, user history
trajectories, Shannon channel throughput, collision-free instantaneous utilities, mixed-strategy
expected utilities, accumulated discounted rewards, and Nash equilibria from Section III of
Pranav M. Pawar and Amir Leshem, *"Distributed Deep Reinforcement Learning for Collaborative
Spectrum Sharing"* (`arXiv:2104.02059v1`).

## Main declarations

- `Papers.arxiv_2104_02059.alohaTransProb`: slotted multi-channel ALOHA transmission probability
  $p_T = K / N$, with positivity and unit-interval bounds (`alohaTransProb_pos`,
  `alohaTransProb_lt_one`, `one_sub_alohaTransProb_pos`, `alohaTransProb_mem_Ioo`).
- `Papers.arxiv_2104_02059.actionLoad`, `Papers.arxiv_2104_02059.channelLoad`: number of users
  selecting action $c \in \{0, \dots, K\}$ or channel $k \in \{1, \dots, K\}$, satisfying exact
  conservation $\sum_{c=0}^K L_c = N$ (`sum_actionLoad_eq`,
  `actionLoad_zero_add_sum_channelLoad`).
- `Papers.arxiv_2104_02059.IsCollisionFree`, `Papers.arxiv_2104_02059.ackObs`: collision-free
  channel access predicate ($a_n = k$ and $a_m \neq k$ for all $m \neq n$), unit channel-load
  characterization (`isCollisionFree_iff_channelLoad_eq_one`), binary ACK indicator $o_n(t) \in
  \{0, 1\}$, and the global capacity bound $\sum_{n=1}^N o_n(t) \le K$
  (`sum_ackObs_le_card_channels`).
- `Papers.arxiv_2104_02059.UserHistory`, `Papers.arxiv_2104_02059.userHistoryAt`,
  `Papers.arxiv_2104_02059.UserHistory.take`: user history $H_n(t) = (\{a_n(i)\}_{i=1}^t,
  \{o_n(i)\}_{i=1}^t, \{L_i\}_{i=1}^t)$ and prefix restriction compatibility.
- `Papers.arxiv_2104_02059.channelSINR`, `Papers.arxiv_2104_02059.channelThroughput`,
  `Papers.arxiv_2104_02059.instUtility`: signal-to-noise ratio
  $P_n |h_n(k)|^2 / \sigma_n^2$, Shannon capacity $B \log_2(1 + P_n |h_n(k)|^2 / \sigma_n^2)$,
  and collision-free instantaneous utility $u_n(\underline{a})$.
- `Papers.arxiv_2104_02059.expectedUtility`,
  `Papers.arxiv_2104_02059.expectedUtility_eq_sum_channel_prod`,
  `Papers.arxiv_2104_02059.expectedUtility_of_assigned_channel_aloha`: mixed-strategy expected
  utility $\bar{u}_n(\underline{\sigma})$, its exact closed-form factorization
  $\sum_{k=1}^K \sigma_{n,k} (\prod_{m \neq n} (1 - \sigma_{m,k})) B \log_2(1 +
  \mathrm{SINR}_{n,k})$, and the $L$-user ALOHA channel-sharing formula
  $p_T (1 - p_T)^{L-1} B \log_2(1 + \mathrm{SINR}_{n,k})$.
- `Papers.arxiv_2104_02059.accDiscountedReward`,
  `Papers.arxiv_2104_02059.stationaryAccReward`,
  `Papers.arxiv_2104_02059.IsRandomAccessNE`,
  `Papers.arxiv_2104_02059.isRandomAccessNE_iff_isMixedNashEquilibrium`,
  `Papers.arxiv_2104_02059.exists_isRandomAccessNE`: discounted accumulated reward
  $R_n = \sum_{t=1}^T \gamma^{t-1} \bar{u}_n(\underline{\sigma})$, equivalence of random access
  Nash equilibrium with mixed-strategy Nash equilibrium of the stage game, and general existence
  under standard Lean axioms.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.02059v1`), Section III
(``, lines 96–165):

- Slotted multi-channel ALOHA transmission probability $p_T = K / N$ (`main.tex:98–100`):
  `alohaTransProb`, `alohaTransProb_pos`, `alohaTransProb_lt_one`, `one_sub_alohaTransProb_pos`,
  `alohaTransProb_mem_Ioo`.
- Action space $\{0, \dots, K\}$, binary ACK observations $o_n(t)$, and channel loads $L_k$
  (`main.tex:108–112, 179`): `actionLoad`, `channelLoad`, `sum_actionLoad_eq`,
  `actionLoad_zero_add_sum_channelLoad`, `IsCollisionFree`,
  `isCollisionFree_iff_channelLoad_eq_one`, `ackObs`, `sum_ackObs_le_card_channels`.
- Definition 1 (``, eq. (1), `main.tex:114–119`): `UserHistory`,
  `userHistoryAt`, `UserHistory.take`, `userHistoryAt_take`.
- Definition 2 (``, eq. (2), `main.tex:121–130`): `channelSINR`,
  `channelThroughput`, `instUtility`, `instUtility_eq_of_isCollisionFree`,
  `instUtility_eq_zero_of_action_zero`, `instUtility_eq_zero_of_collision`,
  `instUtility_eq_ackObs_mul`, `instUtility_nonneg`, `instUtility_pos_of_isCollisionFree`.
- Definitions 3 & 4 (``, eq. (3), `main.tex:132–138`; ``, eq. (4),
  `main.tex:139–145`): `expectedUtility`, `expectedUtility_def`, `expectedUtility_single`,
  `expectedUtility_update_eq_sum`, `expectedUtility_nonneg`,
  `expectedUtility_eq_sum_channel_prod`, `expectedUtility_of_assigned_channel_aloha`.
- Definitions 5 & 6 (``, eq. (5), `main.tex:146–151`; ``, eq. (6),
  `main.tex:153–160`): `accDiscountedReward`, `stationaryAccReward`,
  `stationaryAccReward_eq_geom_sum_mul`, `IsRandomAccessNE`,
  `isRandomAccessNE_iff_isMixedNashEquilibrium`, `exists_isRandomAccessNE`.
-/

public section

namespace Papers.arxiv_2104_02059

/-! ### 1. Slotted Multi-Channel ALOHA Parameters, Loads, and ACK Observations -/

/-- Slotted multi-channel ALOHA per-slot transmission probability $p_T = K / N$ for a network with
$K$ channels and $N$ users. -/
noncomputable def alohaTransProb (K N : ℕ) : ℝ :=
  (K : ℝ) / (N : ℝ)

/-- Definitional expansion of `alohaTransProb`. -/
theorem alohaTransProb_def (K N : ℕ) :
    alohaTransProb K N = (K : ℝ) / (N : ℝ) := by
  rfl

/-- Pointwise evaluation formula for `alohaTransProb`. -/
@[simp, grind =]
theorem alohaTransProb_apply (K N : ℕ) :
    alohaTransProb K N = (K : ℝ) / (N : ℝ) := by
  rfl

/-- `alohaTransProb K N` is always nonnegative. -/
theorem alohaTransProb_nonneg (K N : ℕ) :
    0 ≤ alohaTransProb K N :=
  div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg N)

/-- For $0 < K < N$, the ALOHA transmission probability $p_T = K / N$ is strictly positive. -/
theorem alohaTransProb_pos {K N : ℕ} (hK : 0 < K) (hKN : K < N) :
    0 < alohaTransProb K N :=
  div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr (lt_trans hK hKN))

/-- In the overloaded regime $K < N$, the ALOHA transmission probability satisfies $p_T < 1$. -/
theorem alohaTransProb_lt_one {K N : ℕ} (hKN : K < N) :
    alohaTransProb K N < 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le K) hKN)
  rw [alohaTransProb_apply, div_lt_one hN]
  exact Nat.cast_lt.mpr hKN

/-- In the overloaded regime $K < N$, the non-transmission probability $1 - p_T$ is strictly
positive. -/
theorem one_sub_alohaTransProb_pos {K N : ℕ} (hKN : K < N) :
    0 < 1 - alohaTransProb K N :=
  sub_pos.mpr (alohaTransProb_lt_one hKN)

/-- Under the standing assumption $0 < K < N$, $p_T = K / N \in (0, 1)$. -/
theorem alohaTransProb_mem_Ioo {K N : ℕ} (hK : 0 < K) (hKN : K < N) :
    alohaTransProb K N ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨alohaTransProb_pos hK hKN, alohaTransProb_lt_one hKN⟩

/-- Number of users choosing pure action $c \in \{0, \dots, K\}$ under action profile
$a : \mathrm{Fin}\, N \to \mathrm{Fin}\, (K + 1)$. -/
def actionLoad {N K : ℕ} (a : Fin N → Fin (K + 1)) (c : Fin (K + 1)) : ℕ :=
  (Finset.univ.filter fun n : Fin N ↦ a n = c).card

/-- Definitional expansion of `actionLoad`. -/
theorem actionLoad_def {N K : ℕ} (a : Fin N → Fin (K + 1)) (c : Fin (K + 1)) :
    actionLoad a c = (Finset.univ.filter fun n : Fin N ↦ a n = c).card := by
  rfl

/-- Pointwise evaluation formula for `actionLoad`. -/
@[grind =]
theorem actionLoad_apply {N K : ℕ} (a : Fin N → Fin (K + 1)) (c : Fin (K + 1)) :
    actionLoad a c = (Finset.univ.filter fun n : Fin N ↦ a n = c).card := by
  rfl

/-- Load $L_k$ on channel $k \in \{1, \dots, K\}$ (represented by `k.succ : Fin (K + 1)`), equal to
the number of users transmitting on channel $k$. -/
def channelLoad {N K : ℕ} (a : Fin N → Fin (K + 1)) (k : Fin K) : ℕ :=
  actionLoad a k.succ

/-- Definitional expansion of `channelLoad`. -/
theorem channelLoad_def {N K : ℕ} (a : Fin N → Fin (K + 1)) (k : Fin K) :
    channelLoad a k = actionLoad a k.succ := by
  rfl

/-- Pointwise evaluation formula for `channelLoad`. -/
@[simp, grind =]
theorem channelLoad_apply {N K : ℕ} (a : Fin N → Fin (K + 1)) (k : Fin K) :
    channelLoad a k = actionLoad a k.succ := by
  rfl

/-- The load on any action $c \in \{0, \dots, K\}$ is bounded above by the total number of users
$N$. -/
theorem actionLoad_le {N K : ℕ} (a : Fin N → Fin (K + 1)) (c : Fin (K + 1)) :
    actionLoad a c ≤ N := by
  simpa only [actionLoad, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun n ↦ a n = c)

/-- The load on any channel $k \in \{1, \dots, K\}$ is bounded above by $N$. -/
theorem channelLoad_le {N K : ℕ} (a : Fin N → Fin (K + 1)) (k : Fin K) :
    channelLoad a k ≤ N :=
  actionLoad_le a k.succ

/-- An action $c$ has zero load if and only if no user selects $c$. -/
theorem actionLoad_eq_zero_iff {N K : ℕ} {a : Fin N → Fin (K + 1)} {c : Fin (K + 1)} :
    actionLoad a c = 0 ↔ ∀ n : Fin N, a n ≠ c := by
  simp [actionLoad, Finset.filter_eq_empty_iff]

/-- A channel $k$ has zero load if and only if no user transmits on $k$. -/
theorem channelLoad_eq_zero_iff {N K : ℕ} {a : Fin N → Fin (K + 1)} {k : Fin K} :
    channelLoad a k = 0 ↔ ∀ n : Fin N, a n ≠ k.succ :=
  actionLoad_eq_zero_iff

/-- Exact load conservation across all $K + 1$ actions: $\sum_{c=0}^K L_c = N$. -/
@[simp]
theorem sum_actionLoad_eq {N K : ℕ} (a : Fin N → Fin (K + 1)) :
    ∑ c : Fin (K + 1), actionLoad a c = N := by
  simp only [actionLoad]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := a) (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin (K + 1))))
    (fun n _ ↦ Finset.mem_univ (a n))
  simpa only [Finset.card_univ, Fintype.card_fin] using hfib.symm

/-- Decomposition of total user count $N$ into silent users (`actionLoad a 0`) and active channel
loads (`∑ k : Fin K, channelLoad a k`). -/
theorem actionLoad_zero_add_sum_channelLoad {N K : ℕ} (a : Fin N → Fin (K + 1)) :
    actionLoad a 0 + ∑ k : Fin K, channelLoad a k = N := by
  calc
    actionLoad a 0 + ∑ k : Fin K, channelLoad a k
      = ∑ c : Fin (K + 1), actionLoad a c := (Fin.sum_univ_succ (actionLoad a)).symm
    _ = N := sum_actionLoad_eq a

/-- Collision-free transmission predicate: user $n$ transmits on channel $k$ (`a n = k.succ`) and
no other user $m \neq n$ transmits on channel $k$ (`a m ≠ k.succ`). -/
def IsCollisionFree {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N) (k : Fin K) : Prop :=
  a n = k.succ ∧ ∀ m : Fin N, m ≠ n → a m ≠ k.succ

/-- Definitional expansion of `IsCollisionFree`. -/
theorem isCollisionFree_def {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N) (k : Fin K) :
    IsCollisionFree a n k = (a n = k.succ ∧ ∀ m : Fin N, m ≠ n → a m ≠ k.succ) := by
  rfl

/-- Logical equivalence unfolding `IsCollisionFree`. -/
@[grind =]
theorem isCollisionFree_iff {N K : ℕ} {a : Fin N → Fin (K + 1)} {n : Fin N} {k : Fin K} :
    IsCollisionFree a n k ↔ a n = k.succ ∧ ∀ m : Fin N, m ≠ n → a m ≠ k.succ :=
  Iff.rfl

/-- Decidability of `IsCollisionFree a n k`. -/
scoped instance instDecidableIsCollisionFree {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N)
    (k : Fin K) : Decidable (IsCollisionFree a n k) :=
  inferInstanceAs (Decidable (a n = k.succ ∧ ∀ m : Fin N, m ≠ n → a m ≠ k.succ))

/-- A non-transmitting user (`a n = 0`) cannot have a collision-free transmission on any channel
$k$. -/
theorem not_isCollisionFree_of_a_eq_zero {N K : ℕ} {a : Fin N → Fin (K + 1)} {n : Fin N}
    (h0 : a n = 0) (k : Fin K) :
    ¬ IsCollisionFree a n k := by
  rintro ⟨han, -⟩
  exact Fin.succ_ne_zero k (han.symm.trans h0)

/-- A user can have a collision-free transmission on at most one channel $k$. -/
theorem IsCollisionFree.channel_unique {N K : ℕ} {a : Fin N → Fin (K + 1)} {n : Fin N}
    {k₁ k₂ : Fin K} (h₁ : IsCollisionFree a n k₁) (h₂ : IsCollisionFree a n k₂) :
    k₁ = k₂ :=
  Fin.succ_injective K (h₁.1.symm.trans h₂.1)

/-- If user $n$ transmits collision-free on channel $k$ and user $m$ also selects channel $k$, then
$m = n$. -/
theorem IsCollisionFree.eq_of_action_eq {N K : ℕ} {a : Fin N → Fin (K + 1)} {n m : Fin N}
    {k : Fin K} (h : IsCollisionFree a n k) (hm : a m = k.succ) :
    m = n := by
  by_contra hmn
  exact h.2 m hmn hm

/-- At most one user can transmit collision-free on a given channel $k$ in a single slot. -/
theorem IsCollisionFree.eq_of_isCollisionFree {N K : ℕ} {a : Fin N → Fin (K + 1)} {n m : Fin N}
    {k : Fin K} (hn : IsCollisionFree a n k) (hm : IsCollisionFree a m k) :
    n = m :=
  (hn.eq_of_action_eq hm.1).symm

/-- If user $n$ transmits collision-free on channel $k$, the set of users on channel $k$ is the
singleton `{n}`. -/
theorem IsCollisionFree.filter_eq_singleton {N K : ℕ} {a : Fin N → Fin (K + 1)} {n : Fin N}
    {k : Fin K} (h : IsCollisionFree a n k) :
    (Finset.univ.filter fun m : Fin N ↦ a m = k.succ) = {n} := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hm ↦ h.eq_of_action_eq hm, fun hmn ↦ hmn ▸ h.1⟩

/-- If user $n$ transmits collision-free on channel $k$, the load on channel $k$ is $1$. -/
theorem IsCollisionFree.channelLoad_eq_one {N K : ℕ} {a : Fin N → Fin (K + 1)} {n : Fin N}
    {k : Fin K} (h : IsCollisionFree a n k) :
    channelLoad a k = 1 := by
  rw [channelLoad_apply, actionLoad_apply, h.filter_eq_singleton, Finset.card_singleton]

/-- Given that user $n$ transmits on channel $k$ (`a n = k.succ`), the transmission is
collision-free if and only if the channel load `channelLoad a k` equals $1$. -/
theorem isCollisionFree_iff_channelLoad_eq_one {N K : ℕ} {a : Fin N → Fin (K + 1)} {n : Fin N}
    {k : Fin K} (han : a n = k.succ) :
    IsCollisionFree a n k ↔ channelLoad a k = 1 := by
  refine ⟨IsCollisionFree.channelLoad_eq_one, fun hload ↦ ⟨han, fun m hmn ham ↦ ?_⟩⟩
  rw [channelLoad_apply, actionLoad_apply, Finset.card_eq_one] at hload
  obtain ⟨x, hx⟩ := hload
  have hn : n ∈ {x} := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ n, han⟩
  have hm : m ∈ {x} := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, ham⟩
  rw [Finset.mem_singleton] at hn hm
  exact hmn (hm.trans hn.symm)

/-- Joint characterization of collision-free transmission in terms of user action and unit channel
load. -/
theorem isCollisionFree_iff_eq_and_channelLoad_eq_one {N K : ℕ} {a : Fin N → Fin (K + 1)}
    {n : Fin N} {k : Fin K} :
    IsCollisionFree a n k ↔ a n = k.succ ∧ channelLoad a k = 1 :=
  ⟨fun h ↦ ⟨h.1, h.channelLoad_eq_one⟩,
    fun ⟨han, hload⟩ ↦ (isCollisionFree_iff_channelLoad_eq_one han).mpr hload⟩

/-- Binary acknowledgment observation $o_n(t) \in \{0, 1\}$ for user $n$ under action profile $a$:
$1$ if user $n$'s packet is delivered without collision on some channel $k \in \{1, \dots, K\}$,
and $0$ otherwise. -/
def ackObs {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N) : ℝ :=
  if ∃ k : Fin K, IsCollisionFree a n k then 1 else 0

/-- Definitional expansion of `ackObs`. -/
theorem ackObs_def {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N) :
    ackObs a n = if ∃ k : Fin K, IsCollisionFree a n k then 1 else 0 := by
  rfl

/-- Pointwise evaluation formula for `ackObs`. -/
@[grind =]
theorem ackObs_apply {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N) :
    ackObs a n = if ∃ k : Fin K, IsCollisionFree a n k then 1 else 0 := by
  rfl

/-- User $n$ receives an ACK ($o_n = 1$) if and only if user $n$ transmits collision-free on some
channel $k$. -/
theorem ackObs_eq_one_iff {N K : ℕ} {a : Fin N → Fin (K + 1)} {n : Fin N} :
    ackObs a n = 1 ↔ ∃ k : Fin K, IsCollisionFree a n k := by
  rw [ackObs_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ (zero_ne_one h01).elim, fun h' ↦ (h h').elim⟩

/-- User $n$ receives no ACK ($o_n = 0$) if and only if user $n$ does not transmit collision-free
on any channel $k$. -/
theorem ackObs_eq_zero_iff {N K : ℕ} {a : Fin N → Fin (K + 1)} {n : Fin N} :
    ackObs a n = 0 ↔ ∀ k : Fin K, ¬ IsCollisionFree a n k := by
  rw [ackObs_apply, ← not_exists]
  split_ifs with h
  · exact ⟨fun h10 ↦ (one_ne_zero h10).elim, fun h' ↦ (h' h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- If user $n$ transmits on channel $k$ (`a n = k.succ`), then $o_n = 1$ if and only if
`IsCollisionFree a n k`. -/
theorem ackObs_eq_one_iff_of_action_eq_succ {N K : ℕ} {a : Fin N → Fin (K + 1)} {n : Fin N}
    {k : Fin K} (han : a n = k.succ) :
    ackObs a n = 1 ↔ IsCollisionFree a n k := by
  rw [ackObs_eq_one_iff]
  refine ⟨fun ⟨k', hk'⟩ ↦ ?_, fun h ↦ ⟨k, h⟩⟩
  have hkk' : k = k' := Fin.succ_injective K (han.symm.trans hk'.1)
  exact hkk' ▸ hk'

/-- Every ACK observation takes value $0$ or $1$. -/
theorem ackObs_eq_zero_or_one {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N) :
    ackObs a n = 0 ∨ ackObs a n = 1 := by
  rw [ackObs_apply]
  split_ifs <;> simp

/-- Binary ACK observations are nonnegative ($0 \le o_n$). -/
theorem ackObs_nonneg {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N) :
    0 ≤ ackObs a n := by
  rw [ackObs_apply]
  split_ifs <;> norm_num

/-- Binary ACK observations are bounded above by $1$ ($o_n \le 1$). -/
theorem ackObs_le_one {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N) :
    ackObs a n ≤ 1 := by
  rw [ackObs_apply]
  split_ifs <;> norm_num

/-- Decomposition of user $n$'s ACK indicator across the $K$ channels. -/
theorem ackObs_eq_sum_channels {N K : ℕ} (a : Fin N → Fin (K + 1)) (n : Fin N) :
    ackObs a n = ∑ k : Fin K, if IsCollisionFree a n k then (1 : ℝ) else 0 := by
  rw [ackObs_apply]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro k' _ hk'
      split_ifs with h'
      · exact (hk' (h'.channel_unique hk)).elim
      · rfl
    · intro hk_mem
      exact (hk_mem (Finset.mem_univ k)).elim
  · push Not at h
    simp [h]

/-- At most $K$ users can receive an ACK in any single time slot:
$\sum_{n=1}^N o_n(t) \le K$. -/
theorem sum_ackObs_le_card_channels {N K : ℕ} (a : Fin N → Fin (K + 1)) :
    ∑ n : Fin N, ackObs a n ≤ (K : ℝ) := by
  simp_rw [ackObs_eq_sum_channels]
  rw [Finset.sum_comm]
  have hchannel : ∀ k : Fin K,
      (∑ n : Fin N, if IsCollisionFree a n k then (1 : ℝ) else 0) ≤ 1 := by
    intro k
    by_cases h : ∃ n : Fin N, IsCollisionFree a n k
    · obtain ⟨n, hn⟩ := h
      rw [Finset.sum_eq_single n]
      · simp [hn]
      · intro m _ hmn
        split_ifs with hm
        · exact (hmn (hm.eq_of_isCollisionFree hn)).elim
        · rfl
      · intro hn_mem
        exact (hn_mem (Finset.mem_univ n)).elim
    · push Not at h
      simp [h]
  calc
    (∑ k : Fin K, ∑ n : Fin N, if IsCollisionFree a n k then (1 : ℝ) else 0)
      ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hchannel k
    _ = (K : ℝ) := by simp

/-! ### 2. Definition 1: User History (``, eq. (1)) -/

@[expose] section

/-- History $H_n(t) = (\{a_n(i)\}_{i=1}^t, \{o_n(i)\}_{i=1}^t, \{L_i\}_{i=1}^t)$ of user $n$ over
$t$ slots in a network with $K$ channels, recording the user's actions, ACK observations, and the
$(K + 1)$-dimensional action-load vector at each time step. -/
@[ext]
structure UserHistory (K t : ℕ) where
  /-- Sequence of actions $\{a_n(i)\}_{i=1}^t$ taken by user $n$. -/
  actions : Fin t → Fin (K + 1)
  /-- Sequence of binary ACK observations $\{o_n(i)\}_{i=1}^t$ received by user $n$. -/
  observations : Fin t → ℝ
  /-- Sequence of action-load profiles $\{L_i\}_{i=1}^t$ across $\{0, \dots, K\}$. -/
  loads : Fin t → Fin (K + 1) → ℕ

end

/-- Construct the history $H_n(t)$ of user $n$ up to slot $t$ from a joint action trajectory
`traj : ℕ → Fin N → Fin (K + 1)`. -/
def userHistoryAt {N K : ℕ} (traj : ℕ → Fin N → Fin (K + 1)) (n : Fin N) (t : ℕ) :
    UserHistory K t where
  actions i := traj i n
  observations i := ackObs (traj i) n
  loads i := actionLoad (traj i)

/-- Action component of `userHistoryAt`. -/
@[simp, grind =]
theorem userHistoryAt_actions {N K : ℕ} (traj : ℕ → Fin N → Fin (K + 1)) (n : Fin N) (t : ℕ)
    (i : Fin t) :
    (userHistoryAt traj n t).actions i = traj i n := by
  rfl

/-- Observation component of `userHistoryAt`. -/
@[simp, grind =]
theorem userHistoryAt_observations {N K : ℕ} (traj : ℕ → Fin N → Fin (K + 1)) (n : Fin N) (t : ℕ)
    (i : Fin t) :
    (userHistoryAt traj n t).observations i = ackObs (traj i) n := by
  rfl

/-- Load component of `userHistoryAt`. -/
@[simp, grind =]
theorem userHistoryAt_loads {N K : ℕ} (traj : ℕ → Fin N → Fin (K + 1)) (n : Fin N) (t : ℕ)
    (i : Fin t) (c : Fin (K + 1)) :
    (userHistoryAt traj n t).loads i c = actionLoad (traj i) c := by
  rfl

/-- At every recorded slot $i < t$ in `userHistoryAt`, the load vector sums to the total user
population $N$. -/
theorem sum_userHistoryAt_loads {N K : ℕ} (traj : ℕ → Fin N → Fin (K + 1)) (n : Fin N) (t : ℕ)
    (i : Fin t) :
    ∑ c : Fin (K + 1), (userHistoryAt traj n t).loads i c = N :=
  sum_actionLoad_eq (traj i)

/-- Prefix restriction of a user history $H_n(t)$ to an earlier horizon $s \le t$. -/
def UserHistory.take {K t : ℕ} (H : UserHistory K t) (s : ℕ) (hs : s ≤ t) :
    UserHistory K s where
  actions i := H.actions (Fin.castLE hs i)
  observations i := H.observations (Fin.castLE hs i)
  loads i := H.loads (Fin.castLE hs i)

/-- Prefix restriction of `userHistoryAt traj n t` to $s \le t$ agrees definitionally with
`userHistoryAt traj n s`. -/
@[simp]
theorem userHistoryAt_take {N K : ℕ} (traj : ℕ → Fin N → Fin (K + 1)) (n : Fin N)
    (t s : ℕ) (hs : s ≤ t) :
    (userHistoryAt traj n t).take s hs = userHistoryAt traj n s := by
  rfl

/-! ### 3. Definition 2: Instantaneous Utility Function (``, eq. (2)) -/

/-- Signal-to-noise ratio $\mathrm{SINR}_{n,k} = \frac{P_n |h_n(k)|^2}{\sigma_n^2}$ of user $n$ on
channel $k$, where $P_n$ is transmission power, $h_n(k) \in \mathbb{C}$ is complex channel gain,
and $\sigma_n^2$ is receiver noise variance. -/
noncomputable def channelSINR {N K : ℕ} (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  P n * ‖h n k‖ ^ 2 / (σ_noise n) ^ 2

/-- Definitional expansion of `channelSINR`. -/
theorem channelSINR_def {N K : ℕ} (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    channelSINR P h σ_noise n k = P n * ‖h n k‖ ^ 2 / (σ_noise n) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `channelSINR`. -/
@[grind =]
theorem channelSINR_apply {N K : ℕ} (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    channelSINR P h σ_noise n k = P n * ‖h n k‖ ^ 2 / (σ_noise n) ^ 2 := by
  rfl

/-- `channelSINR` is nonnegative whenever user $n$'s transmission power $P_n$ is nonnegative. -/
theorem channelSINR_nonneg {N K : ℕ} {P : Fin N → ℝ} (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) {n : Fin N} (k : Fin K) (hP : 0 ≤ P n) :
    0 ≤ channelSINR P h σ_noise n k :=
  div_nonneg (mul_nonneg hP (sq_nonneg ‖h n k‖)) (sq_nonneg (σ_noise n))

/-- `channelSINR` is strictly positive when transmission power $P_n > 0$, channel gain
$h_n(k) \neq 0$, and noise standard deviation $\sigma_n \neq 0$. -/
theorem channelSINR_pos {N K : ℕ} {P : Fin N → ℝ} {h : Fin N → Fin K → ℂ}
    {σ_noise : Fin N → ℝ} {n : Fin N} {k : Fin K}
    (hP : 0 < P n) (hh : h n k ≠ 0) (hσ : σ_noise n ≠ 0) :
    0 < channelSINR P h σ_noise n k :=
  div_pos (mul_pos hP (sq_pos_of_pos (norm_pos_iff.mpr hh))) (sq_pos_of_ne_zero hσ)

/-- Collision-free Shannon channel throughput
$B \log_2\left(1 + \frac{P_n |h_n(k)|^2}{\sigma_n^2}\right)$ of user $n$ on channel $k$. -/
noncomputable def channelThroughput {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  B * Real.logb 2 (1 + channelSINR P h σ_noise n k)

/-- Definitional expansion of `channelThroughput`. -/
theorem channelThroughput_def {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    channelThroughput B P h σ_noise n k =
      B * Real.logb 2 (1 + P n * ‖h n k‖ ^ 2 / (σ_noise n) ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `channelThroughput`. -/
@[grind =]
theorem channelThroughput_apply {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    channelThroughput B P h σ_noise n k =
      B * Real.logb 2 (1 + channelSINR P h σ_noise n k) := by
  rfl

/-- `channelThroughput` is nonnegative for $B \ge 0$ and $P_n \ge 0$. -/
theorem channelThroughput_nonneg {N K : ℕ} {B : ℝ} {P : Fin N → ℝ} (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) {n : Fin N} (k : Fin K) (hB : 0 ≤ B) (hP : 0 ≤ P n) :
    0 ≤ channelThroughput B P h σ_noise n k := by
  refine mul_nonneg hB (Real.logb_nonneg (by norm_num) ?_)
  linarith [channelSINR_nonneg h σ_noise k hP]

/-- `channelThroughput` is strictly positive for $B > 0$, $P_n > 0$, $h_n(k) \neq 0$, and
$\sigma_n \neq 0$. -/
theorem channelThroughput_pos {N K : ℕ} {B : ℝ} {P : Fin N → ℝ} {h : Fin N → Fin K → ℂ}
    {σ_noise : Fin N → ℝ} {n : Fin N} {k : Fin K}
    (hB : 0 < B) (hP : 0 < P n) (hh : h n k ≠ 0) (hσ : σ_noise n ≠ 0) :
    0 < channelThroughput B P h σ_noise n k := by
  refine mul_pos hB (Real.logb_pos (by norm_num) ?_)
  linarith [channelSINR_pos hP hh hσ]

/-- Instantaneous utility $u_n(\underline{a})$ of user $n$ under pure action profile
$a : \mathrm{Fin}\, N \to \mathrm{Fin}\, (K + 1)$: equal to
$B \log_2\left(1 + \frac{P_n |h_n(k)|^2}{\sigma_n^2}\right)$ if user $n$ transmits collision-free
on channel $k$, and $0$ otherwise. -/
noncomputable def instUtility {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (a : Fin N → Fin (K + 1)) : ℝ :=
  ∑ k : Fin K, if IsCollisionFree a n k then channelThroughput B P h σ_noise n k else 0

/-- Definitional expansion of `instUtility`. -/
theorem instUtility_def {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (a : Fin N → Fin (K + 1)) :
    instUtility B P h σ_noise n a =
      ∑ k : Fin K, if IsCollisionFree a n k then channelThroughput B P h σ_noise n k else 0 := by
  rfl

/-- Pointwise evaluation formula for `instUtility`. -/
@[grind =]
theorem instUtility_apply {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (a : Fin N → Fin (K + 1)) :
    instUtility B P h σ_noise n a =
      ∑ k : Fin K, if IsCollisionFree a n k then channelThroughput B P h σ_noise n k else 0 := by
  rfl

/-- When user $n$ transmits collision-free on channel $k$, `instUtility` equals
`channelThroughput B P h σ_noise n k`. -/
theorem instUtility_eq_channelThroughput_of_isCollisionFree {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {n : Fin N} {a : Fin N → Fin (K + 1)}
    {k : Fin K} (hcf : IsCollisionFree a n k) :
    instUtility B P h σ_noise n a = channelThroughput B P h σ_noise n k := by
  rw [instUtility_apply, Finset.sum_eq_single k]
  · simp [hcf]
  · intro k' _ hk'
    split_ifs with h'
    · exact (hk' (h'.channel_unique hcf)).elim
    · rfl
  · intro hk_mem
    exact (hk_mem (Finset.mem_univ k)).elim

/-- Explicit Shannon formula for `instUtility` when user $n$ transmits collision-free on channel
$k$: $u_n(\underline{a}) = B \log_2\left(1 + \frac{P_n |h_n(k)|^2}{\sigma_n^2}\right)$. -/
theorem instUtility_eq_of_isCollisionFree {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {n : Fin N} {a : Fin N → Fin (K + 1)}
    {k : Fin K} (hcf : IsCollisionFree a n k) :
    instUtility B P h σ_noise n a =
      B * Real.logb 2 (1 + P n * ‖h n k‖ ^ 2 / (σ_noise n) ^ 2) :=
  instUtility_eq_channelThroughput_of_isCollisionFree B P h σ_noise hcf

/-- When user $n$ does not experience collision-free transmission on any channel, `instUtility` is
$0$. -/
theorem instUtility_eq_zero_of_not_isCollisionFree {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {n : Fin N} {a : Fin N → Fin (K + 1)}
    (hnot : ∀ k : Fin K, ¬ IsCollisionFree a n k) :
    instUtility B P h σ_noise n a = 0 := by
  simp [instUtility_apply, hnot]

/-- When user $n$ chooses action $0$ (no transmission), `instUtility` is $0$. -/
theorem instUtility_eq_zero_of_action_zero {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {n : Fin N} {a : Fin N → Fin (K + 1)}
    (h0 : a n = 0) :
    instUtility B P h σ_noise n a = 0 :=
  instUtility_eq_zero_of_not_isCollisionFree B P h σ_noise
    (not_isCollisionFree_of_a_eq_zero h0)

/-- When another user $m \neq n$ chooses the same action as user $n$ (`a m = a n`), a collision
occurs (or both are silent) and `instUtility` is $0$. -/
theorem instUtility_eq_zero_of_collision {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {n m : Fin N} {a : Fin N → Fin (K + 1)}
    (hmn : m ≠ n) (ham : a m = a n) :
    instUtility B P h σ_noise n a = 0 :=
  instUtility_eq_zero_of_not_isCollisionFree B P h σ_noise fun _ ⟨han, hother⟩ ↦
    hother m hmn (ham.trans han)

/-- When user $n$ transmits on channel $k$ (`a n = k.succ`), the instantaneous utility factors into
the binary ACK indicator `ackObs a n` times `channelThroughput B P h σ_noise n k`. -/
theorem instUtility_eq_ackObs_mul {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {n : Fin N} {a : Fin N → Fin (K + 1)}
    {k : Fin K} (han : a n = k.succ) :
    instUtility B P h σ_noise n a = ackObs a n * channelThroughput B P h σ_noise n k := by
  by_cases hcf : IsCollisionFree a n k
  · have hack : ackObs a n = 1 := (ackObs_eq_one_iff_of_action_eq_succ han).mpr hcf
    rw [instUtility_eq_channelThroughput_of_isCollisionFree B P h σ_noise hcf, hack, one_mul]
  · have hnot : ∀ k' : Fin K, ¬ IsCollisionFree a n k' := by
      intro k' hk'
      have hkk' : k = k' := Fin.succ_injective K (han.symm.trans hk'.1)
      exact hcf (hkk' ▸ hk')
    rw [instUtility_eq_zero_of_not_isCollisionFree B P h σ_noise hnot,
      ackObs_eq_zero_iff.mpr hnot, zero_mul]

/-- `instUtility` is nonnegative whenever $B \ge 0$ and $P_n \ge 0$. -/
theorem instUtility_nonneg {N K : ℕ} {B : ℝ} {P : Fin N → ℝ} (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) {n : Fin N} (a : Fin N → Fin (K + 1)) (hB : 0 ≤ B) (hP : 0 ≤ P n) :
    0 ≤ instUtility B P h σ_noise n a := by
  rw [instUtility_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact channelThroughput_nonneg h σ_noise k hB hP
  · exact le_rfl

/-- `instUtility` is strictly positive on a collision-free transmission when $B > 0$, $P_n > 0$,
$h_n(k) \neq 0$, and $\sigma_n \neq 0$. -/
theorem instUtility_pos_of_isCollisionFree {N K : ℕ} {B : ℝ} {P : Fin N → ℝ}
    {h : Fin N → Fin K → ℂ} {σ_noise : Fin N → ℝ} {n : Fin N} {a : Fin N → Fin (K + 1)}
    {k : Fin K} (hB : 0 < B) (hP : 0 < P n) (hh : h n k ≠ 0) (hσ : σ_noise n ≠ 0)
    (hcf : IsCollisionFree a n k) :
    0 < instUtility B P h σ_noise n a := by
  rw [instUtility_eq_channelThroughput_of_isCollisionFree B P h σ_noise hcf]
  exact channelThroughput_pos hB hP hh hσ

/-! ### 4. Definitions 3 & 4: Multi-Channel Random Access Game and Mixed Expected Utility -/

/-- Mixed-strategy expected utility
$\bar{u}_n(\underline{\sigma}) = \mathbb{E}_{\underline{\sigma}}[u_n(\underline{a})] =
\sum_{\underline{a} \in \{0, \dots, K\}^N} \left(\prod_{m=1}^N \sigma_m(a_m)\right)
u_n(\underline{a})$ of user $n$ in the multi-channel random access game
$G = \langle N, \{0, \dots, K\}^N, (u_n)_{n=1}^N \rangle$. -/
noncomputable def expectedUtility {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) : ℝ :=
  GameTheory.mixedPayoff (instUtility B P h σ_noise) n σ

/-- Explicit multilinear summation expansion of `expectedUtility` matching equation (4). -/
theorem expectedUtility_def {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    expectedUtility B P h σ_noise n σ =
      ∑ a : Fin N → Fin (K + 1),
        (∏ m : Fin N, (σ m).weights (a m)) * instUtility B P h σ_noise n a :=
  GameTheory.mixedPayoff_def (instUtility B P h σ_noise) n σ

/-- Pointwise evaluation formula for `expectedUtility`. -/
@[grind =]
theorem expectedUtility_apply {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    expectedUtility B P h σ_noise n σ =
      ∑ a : Fin N → Fin (K + 1),
        (∏ m : Fin N, (σ m).weights (a m)) * instUtility B P h σ_noise n a :=
  expectedUtility_def B P h σ_noise n σ

/-- Evaluating `expectedUtility` on pure point-mass strategies `Convexity.StdSimplex.single (a m)`
recovers the pure-profile instantaneous utility `instUtility B P h σ_noise n a`. -/
@[simp]
theorem expectedUtility_single {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N) (a : Fin N → Fin (K + 1)) :
    expectedUtility B P h σ_noise n (fun m ↦ Convexity.StdSimplex.single (a m)) =
      instUtility B P h σ_noise n a :=
  GameTheory.mixedPayoff_single (instUtility B P h σ_noise) n a

/-- Unilateral linearity of `expectedUtility` in user $n$'s own mixed strategy
$\tau \in \Delta(\{0, \dots, K\})$. -/
theorem expectedUtility_update_eq_sum {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1)))
    (τ : Convexity.StdSimplex ℝ (Fin (K + 1))) :
    expectedUtility B P h σ_noise n (Function.update σ n τ) =
      ∑ c : Fin (K + 1),
        τ.weights c * expectedUtility B P h σ_noise n (Function.update σ n (.single c)) :=
  GameTheory.mixedPayoff_update_eq_sum (instUtility B P h σ_noise) n σ τ

/-- `expectedUtility` is nonnegative whenever $B \ge 0$ and $P_n \ge 0$. -/
theorem expectedUtility_nonneg {N K : ℕ} {B : ℝ} {P : Fin N → ℝ} (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) {n : Fin N}
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) (hB : 0 ≤ B) (hP : 0 ≤ P n) :
    0 ≤ expectedUtility B P h σ_noise n σ := by
  rw [expectedUtility_def]
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ (instUtility_nonneg h σ_noise a hB hP)
  exact Finset.prod_nonneg fun m _ ↦ (σ m).weights_nonneg (a m)

/-- Probability that user $n$ transmits collision-free on channel $k$ under independent mixed
strategies $\sigma$:
$\sum_{a : \mathrm{IsCollisionFree}\, a\, n\, k} \prod_{m=1}^N \sigma_m(a_m) =
\sigma_{n,k} \prod_{m \neq n} (1 - \sigma_{m,k})$. -/
theorem sum_prod_weights_of_isCollisionFree {N K : ℕ} (n : Fin N) (k : Fin K)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    (∑ a : Fin N → Fin (K + 1),
      if IsCollisionFree a n k then ∏ m : Fin N, (σ m).weights (a m) else 0) =
      (σ n).weights k.succ * ∏ m ∈ Finset.univ.erase n, (1 - (σ m).weights k.succ) := by
  let g (m : Fin N) (c : Fin (K + 1)) : ℝ :=
    if m = n then (if c = k.succ then (σ n).weights c else 0)
    else (if c = k.succ then 0 else (σ m).weights c)
  have hterm : ∀ a : Fin N → Fin (K + 1),
      (if IsCollisionFree a n k then ∏ m : Fin N, (σ m).weights (a m) else 0) =
        ∏ m : Fin N, g m (a m) := by
    intro a
    split_ifs with hcf
    · refine Finset.prod_congr rfl fun m _ ↦ ?_
      by_cases hmn : m = n
      · subst hmn
        simp [g, hcf.1]
      · simp [g, hmn, hcf.2 m hmn]
    · rw [isCollisionFree_iff, not_and_or] at hcf
      rcases hcf with han | hother
      · symm
        refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
        simp [g, han]
      · push Not at hother
        obtain ⟨m, hmn, ham⟩ := hother
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
        simp [g, hmn, ham]
  simp_rw [hterm]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
  congr 1
  · simp [g]
  · refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hmn : m ≠ n := Finset.ne_of_mem_erase hm
    simp only [g, hmn, ↓reduceIte]
    have htot : (σ m).weights k.succ +
        (∑ c : Fin (K + 1), if c = k.succ then 0 else (σ m).weights c) = 1 := by
      rw [← (σ m).total_of_fintype,
        ← Finset.add_sum_erase Finset.univ (fun c ↦ (σ m).weights c) (Finset.mem_univ k.succ)]
      congr 1
      rw [← Finset.sum_erase_add Finset.univ
        (fun c : Fin (K + 1) ↦ if c = k.succ then 0 else (σ m).weights c)
        (Finset.mem_univ k.succ)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hck : c ≠ k.succ := Finset.ne_of_mem_erase hc
      simp [hck]
    linarith

/-- **Closed-Form Product Factorization of Mixed Expected Utility**: under independent mixed
strategies $\sigma = (\sigma_1, \dots, \sigma_N)$, user $n$'s expected utility factors across the
$K$ channels as
$$\bar{u}_n(\underline{\sigma}) = \sum_{k=1}^K \sigma_{n,k}
  \left(\prod_{m \neq n} (1 - \sigma_{m,k})\right)
  B \log_2\left(1 + \frac{P_n |h_n(k)|^2}{\sigma_n^2}\right).$$ -/
theorem expectedUtility_eq_sum_channel_prod {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    expectedUtility B P h σ_noise n σ =
      ∑ k : Fin K, (σ n).weights k.succ *
        (∏ m ∈ Finset.univ.erase n, (1 - (σ m).weights k.succ)) *
        channelThroughput B P h σ_noise n k := by
  rw [expectedUtility_def]
  simp_rw [instUtility_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpull :
      (∑ a : Fin N → Fin (K + 1),
        (∏ m : Fin N, (σ m).weights (a m)) *
          (if IsCollisionFree a n k then channelThroughput B P h σ_noise n k else 0)) =
        (∑ a : Fin N → Fin (K + 1),
          if IsCollisionFree a n k then ∏ m : Fin N, (σ m).weights (a m) else 0) *
          channelThroughput B P h σ_noise n k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  rw [hpull, sum_prod_weights_of_isCollisionFree]

/-- **Slotted ALOHA Shared-Channel Expected Throughput Formula**: if a subset $S \subseteq
\{1, \dots, N\}$ of users containing user $n$ share channel $k$ using slotted ALOHA with
transmission probability $p_T$ (while users $m \notin S$ assign probability $0$ to channel $k$ and
user $n$ assigns probability $0$ to all other channels $k' \neq k$), then user $n$'s expected
utility is
$$\bar{u}_n(\underline{\sigma}) = p_T (1 - p_T)^{|S| - 1}
  B \log_2\left(1 + \frac{P_n |h_n(k)|^2}{\sigma_n^2}\right).$$ -/
theorem expectedUtility_of_assigned_channel_aloha {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {n : Fin N} {k : Fin K}
    {S : Finset (Fin N)} {p_T : ℝ}
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1)))
    (hn : n ∈ S)
    (hS : ∀ m ∈ S, (σ m).weights k.succ = p_T)
    (hnotS : ∀ m ∉ S, (σ m).weights k.succ = 0)
    (hother : ∀ k' : Fin K, k' ≠ k → (σ n).weights k'.succ = 0) :
    expectedUtility B P h σ_noise n σ =
      p_T * (1 - p_T) ^ (S.card - 1) * channelThroughput B P h σ_noise n k := by
  rw [expectedUtility_eq_sum_channel_prod, Finset.sum_eq_single k]
  · rw [hS n hn]
    congr 2
    have hsub : S.erase n ⊆ Finset.univ.erase n :=
      Finset.erase_subset_erase n (Finset.subset_univ S)
    have hprod_red :
        (∏ m ∈ Finset.univ.erase n, (1 - (σ m).weights k.succ)) =
          ∏ m ∈ S.erase n, (1 - (σ m).weights k.succ) := by
      refine (Finset.prod_subset hsub fun m hm hmnot ↦ ?_).symm
      have hmn : m ≠ n := Finset.ne_of_mem_erase hm
      have hmS : m ∉ S := fun hmem ↦ hmnot (Finset.mem_erase.mpr ⟨hmn, hmem⟩)
      rw [hnotS m hmS, sub_zero]
    rw [hprod_red]
    have hconst :
        (∏ m ∈ S.erase n, (1 - (σ m).weights k.succ)) = ∏ _m ∈ S.erase n, (1 - p_T) :=
      Finset.prod_congr rfl fun m hm ↦ by rw [hS m (Finset.mem_of_mem_erase hm)]
    rw [hconst, Finset.prod_const, Finset.card_erase_of_mem hn]
  · intro k' _ hk'
    rw [hother k' hk', zero_mul, zero_mul]
  · intro hk_mem
    exact (hk_mem (Finset.mem_univ k)).elim

/-! ### 5. Definitions 5 & 6: Accumulated Discounted Reward and Nash Equilibrium -/

/-- Time-varying accumulated discounted reward
$R_n(\{\underline{\sigma}(t)\}_{t=1}^T) = \sum_{t=1}^T \gamma^{t-1}
\bar{u}_n(\underline{\sigma}(t))$ of player $n$ over horizon $T$ with discount factor $\gamma$. -/
noncomputable def accDiscountedReward {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ) (n : Fin N)
    (σ_seq : Fin T → Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) : ℝ :=
  ∑ t : Fin T, γ ^ (t : ℕ) * expectedUtility B P h σ_noise n (σ_seq t)

/-- Definitional expansion of `accDiscountedReward`. -/
theorem accDiscountedReward_def {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ) (n : Fin N)
    (σ_seq : Fin T → Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    accDiscountedReward B P h σ_noise γ T n σ_seq =
      ∑ t : Fin T, γ ^ (t : ℕ) * expectedUtility B P h σ_noise n (σ_seq t) := by
  rfl

/-- Pointwise evaluation formula for `accDiscountedReward`. -/
@[grind =]
theorem accDiscountedReward_apply {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ) (n : Fin N)
    (σ_seq : Fin T → Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    accDiscountedReward B P h σ_noise γ T n σ_seq =
      ∑ t : Fin T, γ ^ (t : ℕ) * expectedUtility B P h σ_noise n (σ_seq t) := by
  rfl

/-- Stationary accumulated discounted reward $R_n(\underline{\sigma}) = \sum_{t=1}^T \gamma^{t-1}
\bar{u}_n(\underline{\sigma})$ for a stationary strategy profile $\underline{\sigma}$ over time
horizon $T$ with discount factor $\gamma$ (Definition 5, eq. (5)). -/
noncomputable def stationaryAccReward {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) : ℝ :=
  ∑ t ∈ Finset.range T, γ ^ t * expectedUtility B P h σ_noise n σ

/-- Definitional expansion of `stationaryAccReward`. -/
theorem stationaryAccReward_def {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    stationaryAccReward B P h σ_noise γ T n σ =
      ∑ t ∈ Finset.range T, γ ^ t * expectedUtility B P h σ_noise n σ := by
  rfl

/-- Pointwise evaluation formula for `stationaryAccReward`. -/
@[grind =]
theorem stationaryAccReward_apply {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    stationaryAccReward B P h σ_noise γ T n σ =
      ∑ t ∈ Finset.range T, γ ^ t * expectedUtility B P h σ_noise n σ := by
  rfl

/-- Evaluating `accDiscountedReward` on a constant strategy sequence `fun _ ↦ σ` recovers
`stationaryAccReward`. -/
@[simp]
theorem accDiscountedReward_const {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    accDiscountedReward B P h σ_noise γ T n (fun _ ↦ σ) =
      stationaryAccReward B P h σ_noise γ T n σ :=
  Fin.sum_univ_eq_sum_range (fun t ↦ γ ^ t * expectedUtility B P h σ_noise n σ) T

/-- Factorization of `stationaryAccReward` into the finite geometric series
$\sum_{t=0}^{T-1} \gamma^t$ times the stage expected utility $\bar{u}_n(\underline{\sigma})$. -/
theorem stationaryAccReward_eq_geom_sum_mul {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    stationaryAccReward B P h σ_noise γ T n σ =
      (∑ t ∈ Finset.range T, γ ^ t) * expectedUtility B P h σ_noise n σ := by
  rw [stationaryAccReward_apply, ← Finset.sum_mul]

/-- Closed-form geometric series formula for `stationaryAccReward` when $\gamma \neq 1$:
$R_n(\underline{\sigma}) = \frac{\gamma^T - 1}{\gamma - 1} \bar{u}_n(\underline{\sigma})$. -/
theorem stationaryAccReward_eq_of_ne_one {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {γ : ℝ} (hγ : γ ≠ 1) (T : ℕ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    stationaryAccReward B P h σ_noise γ T n σ =
      ((γ ^ T - 1) / (γ - 1)) * expectedUtility B P h σ_noise n σ := by
  rw [stationaryAccReward_eq_geom_sum_mul, geom_sum_eq hγ]

/-- Undiscounted ($\gamma = 1$) accumulated reward formula:
$R_n(\underline{\sigma}) = T \cdot \bar{u}_n(\underline{\sigma})$. -/
@[simp]
theorem stationaryAccReward_one {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) (T : ℕ) (n : Fin N)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    stationaryAccReward B P h σ_noise 1 T n σ =
      (T : ℝ) * expectedUtility B P h σ_noise n σ := by
  simp [stationaryAccReward_eq_geom_sum_mul]

/-- For any positive horizon $T > 0$ and nonnegative discount factor $\gamma \ge 0$, the geometric
discount multiplier $\sum_{t=0}^{T-1} \gamma^t$ is strictly positive. -/
theorem geom_sum_pos_of_nonneg {γ : ℝ} {T : ℕ} (hT : 0 < T) (hγ : 0 ≤ γ) :
    0 < ∑ t ∈ Finset.range T, γ ^ t := by
  have h0 : 0 ∈ Finset.range T := Finset.mem_range.mpr hT
  rw [← Finset.add_sum_erase (Finset.range T) (fun t ↦ γ ^ t) h0, pow_zero]
  have hrest : 0 ≤ ∑ t ∈ (Finset.range T).erase 0, γ ^ t :=
    Finset.sum_nonneg fun t _ ↦ pow_nonneg hγ t
  linarith

/-- Nash Equilibrium (NE) in the multi-channel random access game (Definition 6, eq. (6)):
a strategy profile $\underline{\sigma}^*$ is a Nash equilibrium if
$R_n(\sigma_n^*, \sigma_{-n}^*) \ge R_n(\sigma_n, \sigma_{-n}^*)$ for every user $n$ and every
unilateral deviation $\sigma_n \in \Delta(\{0, \dots, K\})$. -/
def IsRandomAccessNE {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) : Prop :=
  ∀ (n : Fin N) (τ : Convexity.StdSimplex ℝ (Fin (K + 1))),
    stationaryAccReward B P h σ_noise γ T n (Function.update σ n τ) ≤
      stationaryAccReward B P h σ_noise γ T n σ

/-- Definitional expansion of `IsRandomAccessNE`. -/
theorem isRandomAccessNE_def {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (γ : ℝ) (T : ℕ)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    IsRandomAccessNE B P h σ_noise γ T σ =
      ∀ (n : Fin N) (τ : Convexity.StdSimplex ℝ (Fin (K + 1))),
        stationaryAccReward B P h σ_noise γ T n (Function.update σ n τ) ≤
          stationaryAccReward B P h σ_noise γ T n σ := by
  rfl

/-- Logical equivalence unfolding `IsRandomAccessNE`. -/
@[grind =]
theorem isRandomAccessNE_iff {N K : ℕ} {B : ℝ} {P : Fin N → ℝ} {h : Fin N → Fin K → ℂ}
    {σ_noise : Fin N → ℝ} {γ : ℝ} {T : ℕ}
    {σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))} :
    IsRandomAccessNE B P h σ_noise γ T σ ↔
      ∀ (n : Fin N) (τ : Convexity.StdSimplex ℝ (Fin (K + 1))),
        stationaryAccReward B P h σ_noise γ T n (Function.update σ n τ) ≤
          stationaryAccReward B P h σ_noise γ T n σ :=
  Iff.rfl

/-- For any positive time horizon $T > 0$ and nonnegative discount factor $\gamma \ge 0$, a
strategy profile $\underline{\sigma}$ is a Nash equilibrium of the discounted accumulated reward
game (`IsRandomAccessNE`) if and only if it is a mixed-strategy Nash equilibrium
(`GameTheory.IsMixedNashEquilibrium`) of the instantaneous stage utility `instUtility`. -/
theorem isRandomAccessNE_iff_isMixedNashEquilibrium {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {γ : ℝ} {T : ℕ}
    (hT : 0 < T) (hγ : 0 ≤ γ)
    (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) :
    IsRandomAccessNE B P h σ_noise γ T σ ↔
      GameTheory.IsMixedNashEquilibrium (instUtility B P h σ_noise) σ := by
  rw [isRandomAccessNE_iff, GameTheory.isMixedNashEquilibrium_iff]
  have hgeom : 0 < ∑ t ∈ Finset.range T, γ ^ t := geom_sum_pos_of_nonneg hT hγ
  refine forall_congr' fun n ↦ forall_congr' fun τ ↦ ?_
  rw [stationaryAccReward_eq_geom_sum_mul, stationaryAccReward_eq_geom_sum_mul,
    mul_le_mul_iff_right₀ hgeom]
  rfl

/-- **Existence of Nash Equilibrium in the Multi-Channel Random Access Game**: for any network
parameters $(N, K, B, P, h, \sigma_{\mathrm{noise}})$, positive horizon $T > 0$, and nonnegative
discount factor $\gamma \ge 0$, there exists at least one mixed-strategy profile
$\underline{\sigma}^* \in \prod_{n=1}^N \Delta(\{0, \dots, K\})$ satisfying Definition 6
(`IsRandomAccessNE`). -/
theorem exists_isRandomAccessNE {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {γ : ℝ} {T : ℕ}
    (hT : 0 < T) (hγ : 0 ≤ γ) :
    ∃ σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1)),
      IsRandomAccessNE B P h σ_noise γ T σ := by
  obtain ⟨σ, hσ⟩ := GameTheory.exists_isMixedNashEquilibrium (instUtility B P h σ_noise)
  exact ⟨σ, (isRandomAccessNE_iff_isMixedNashEquilibrium B P h σ_noise hT hγ σ).mpr hσ⟩

/-! ### 6. System Sum-Rate and Concrete Multi-Channel Network Benchmarks -/

/-- Total system instantaneous throughput (sum-rate) $\sum_{n=1}^N u_n(\underline{a})$ across all
$N$ users. -/
noncomputable def sumInstUtility {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (a : Fin N → Fin (K + 1)) : ℝ :=
  ∑ n : Fin N, instUtility B P h σ_noise n a

/-- Total system expected throughput (expected sum-rate)
$\sum_{n=1}^N \bar{u}_n(\underline{\sigma})$ across all $N$ users. -/
noncomputable def sumExpectedUtility {N K : ℕ} (B : ℝ) (P : Fin N → ℝ) (h : Fin N → Fin K → ℂ)
    (σ_noise : Fin N → ℝ) (σ : Fin N → Convexity.StdSimplex ℝ (Fin (K + 1))) : ℝ :=
  ∑ n : Fin N, expectedUtility B P h σ_noise n σ

/-- In a 3-user, 2-channel network ($N = 3 > K = 2 > 0$), the slotted ALOHA transmission
probability is $p_T = 2 / 3 \in (0, 1)$. -/
theorem alohaTransProb_two_three :
    alohaTransProb 2 3 = 2 / 3 ∧ alohaTransProb 2 3 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by norm_num [alohaTransProb], alohaTransProb_mem_Ioo (by decide) (by decide)⟩

/-- Unit channel throughput on any channel with unit bandwidth $B = 1$, unit transmit power
$P_n = 1$, unit channel gain $h_n(k) = 1$, and unit noise standard deviation $\sigma_n = 1$:
$B \log_2(1 + 1^2 / 1^2) = 1$. -/
theorem channelThroughput_unit {N K : ℕ} (n : Fin N) (k : Fin K) :
    channelThroughput 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) n k = 1 := by
  simp [channelThroughput, channelSINR, show (1 : ℝ) + 1 = 2 by norm_num]

/-- Orthogonal channel allocation in a 3-user, 2-channel network ($N = 3 > K = 2$): user $0$
transmits on channel $1$, user $1$ transmits on channel $2$, and user $2$ remains silent. -/
def orthogonalProfile3x2 : Fin 3 → Fin 3 :=
  ![1, 2, 0]

/-- All-on-channel-1 collision profile in a 3-user, 2-channel network ($N = 3 > K = 2$): all three
users transmit simultaneously on channel $1$. -/
def collisionProfile3x2 : Fin 3 → Fin 3 :=
  fun _ ↦ 1

/-- Under `orthogonalProfile3x2`, user $0$ transmits collision-free on channel $0$ (`1 : Fin 3`)
and user $1$ transmits collision-free on channel $1$ (`2 : Fin 3`). -/
theorem isCollisionFree_orthogonalProfile3x2 :
    IsCollisionFree orthogonalProfile3x2 0 0 ∧ IsCollisionFree orthogonalProfile3x2 1 1 := by
  decide

/-- Under `orthogonalProfile3x2`, the total system sum-rate with unit parameters is $2$, whereas
under the all-on-one-channel profile `collisionProfile3x2` every user experiences a collision and
the total system sum-rate is $0$. -/
theorem sumInstUtility_collision_lt_orthogonal_3x2 :
    sumInstUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) collisionProfile3x2 = 0 ∧
      sumInstUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) orthogonalProfile3x2 = 2 ∧
      sumInstUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) collisionProfile3x2 <
        sumInstUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) orthogonalProfile3x2 := by
  have hcoll : ∀ n : Fin 3,
      instUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) n collisionProfile3x2 = 0 := by
    intro n
    fin_cases n
    · exact instUtility_eq_zero_of_collision 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1)
        (m := 1) (by decide) rfl
    · exact instUtility_eq_zero_of_collision 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1)
        (m := 0) (by decide) rfl
    · exact instUtility_eq_zero_of_collision 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1)
        (m := 0) (by decide) rfl
  have hsum_coll :
      sumInstUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) collisionProfile3x2 = 0 := by
    simp [sumInstUtility, hcoll]
  have hu0 :
      instUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) 0 orthogonalProfile3x2 = 1 := by
    rw [instUtility_eq_channelThroughput_of_isCollisionFree _ _ _ _
      isCollisionFree_orthogonalProfile3x2.1, channelThroughput_unit]
  have hu1 :
      instUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) 1 orthogonalProfile3x2 = 1 := by
    rw [instUtility_eq_channelThroughput_of_isCollisionFree _ _ _ _
      isCollisionFree_orthogonalProfile3x2.2, channelThroughput_unit]
  have hu2 :
      instUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) 2 orthogonalProfile3x2 = 0 :=
    instUtility_eq_zero_of_action_zero 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) rfl
  have hsum_orth :
      sumInstUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) orthogonalProfile3x2 = 2 := by
    rw [sumInstUtility, Fin.sum_univ_three, hu0, hu1, hu2]
    norm_num
  exact ⟨hsum_coll, hsum_orth, by linarith⟩

/-- **Suboptimality of Jammed Pure Nash Equilibria**: if under pure action profile $a$ every
channel $k \in \{1, \dots, K\}$ is occupied by at least one user $m \neq n$ for every player $n$
(which holds whenever every channel has load $L_k \ge 2$), then no unilateral deviation by any
single user can avoid a collision; consequently, the pure profile
`fun n ↦ Convexity.StdSimplex.single (a n)` is a Random Access Nash Equilibrium
(`IsRandomAccessNE`) with zero utility for every user and zero total system sum-rate. -/
theorem isRandomAccessNE_single_of_forall_channel_occupied {N K : ℕ} (B : ℝ) (P : Fin N → ℝ)
    (h : Fin N → Fin K → ℂ) (σ_noise : Fin N → ℝ) {γ : ℝ} {T : ℕ}
    (hT : 0 < T) (hγ : 0 ≤ γ) {a : Fin N → Fin (K + 1)}
    (hbusy : ∀ (n : Fin N) (k : Fin K), ∃ m : Fin N, m ≠ n ∧ a m = k.succ) :
    IsRandomAccessNE B P h σ_noise γ T (fun n ↦ Convexity.StdSimplex.single (a n)) ∧
      (∀ n : Fin N, instUtility B P h σ_noise n a = 0) ∧
      sumInstUtility B P h σ_noise a = 0 := by
  have hzero_of_busy : ∀ (n : Fin N) (a' : Fin N → Fin (K + 1)),
      (∀ k : Fin K, ∃ m : Fin N, m ≠ n ∧ a' m = k.succ) →
        instUtility B P h σ_noise n a' = 0 := by
    intro n a' ha'
    refine instUtility_eq_zero_of_not_isCollisionFree B P h σ_noise fun k ⟨_, hother⟩ ↦ ?_
    obtain ⟨m, hmn, ham⟩ := ha' k
    exact hother m hmn ham
  have hzero : ∀ n : Fin N, instUtility B P h σ_noise n a = 0 :=
    fun n ↦ hzero_of_busy n a (hbusy n)
  have hsum : sumInstUtility B P h σ_noise a = 0 := by
    simp [sumInstUtility, hzero]
  have hpureNE : GameTheory.IsNashEquilibrium (instUtility B P h σ_noise) a := by
    rw [GameTheory.isNashEquilibrium_iff]
    intro n c
    have hupd_zero : instUtility B P h σ_noise n (Function.update a n c) = 0 := by
      refine hzero_of_busy n (Function.update a n c) fun k ↦ ?_
      obtain ⟨m, hmn, ham⟩ := hbusy n k
      exact ⟨m, hmn, by simp [Function.update_of_ne hmn, ham]⟩
    rw [hupd_zero, hzero n]
  have hmixedNE : GameTheory.IsMixedNashEquilibrium (instUtility B P h σ_noise)
      (fun n ↦ Convexity.StdSimplex.single (a n)) :=
    GameTheory.isMixedNashEquilibrium_single_iff.mpr hpureNE
  exact ⟨(isRandomAccessNE_iff_isMixedNashEquilibrium B P h σ_noise hT hγ _).mpr hmixedNE,
    hzero, hsum⟩

/-- Jammed pure action profile in a 4-user, 2-channel network ($N = 4 > K = 2$): users $0, 1$
transmit on channel $1$ and users $2, 3$ transmit on channel $2$ ($L_1 = L_2 = 2$). -/
def jammedNEProfile4x2 : Fin 4 → Fin 3 :=
  ![1, 1, 2, 2]

/-- In `jammedNEProfile4x2`, every user faces at least one other user on every channel, so
`fun n ↦ Convexity.StdSimplex.single (jammedNEProfile4x2 n)` is a Random Access Nash Equilibrium
with zero total system throughput ($0 < 2$). -/
theorem isRandomAccessNE_jammedNEProfile4x2 (B : ℝ) (P : Fin 4 → ℝ) (h : Fin 4 → Fin 2 → ℂ)
    (σ_noise : Fin 4 → ℝ) {γ : ℝ} {T : ℕ} (hT : 0 < T) (hγ : 0 ≤ γ) :
    IsRandomAccessNE B P h σ_noise γ T
      (fun n ↦ Convexity.StdSimplex.single (jammedNEProfile4x2 n)) ∧
      sumInstUtility B P h σ_noise jammedNEProfile4x2 = 0 := by
  have hbusy : ∀ (n : Fin 4) (k : Fin 2), ∃ m : Fin 4, m ≠ n ∧ jammedNEProfile4x2 m = k.succ := by
    decide
  obtain ⟨hNE, -, hsum⟩ :=
    isRandomAccessNE_single_of_forall_channel_occupied B P h σ_noise hT hγ hbusy
  exact ⟨hNE, hsum⟩

end Papers.arxiv_2104_02059
