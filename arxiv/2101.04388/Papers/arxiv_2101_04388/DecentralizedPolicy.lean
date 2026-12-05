module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bande, Akshayaa Magesh, Venugopal
   V. Veeravalli, "Dynamic Spectrum Access using Stochastic Multi-User Bandits",
   arXiv:2101.04388 (v1), https://arxiv.org/abs/2101.04388. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Policy for Decentralized Multi-User Multi-Armed Bandits

This module formalizes Section III (Algorithms 1–3, group-based reward estimation, lexicographic
optimal configuration selection, perturbation recovery, and round-robin allocation) of Meghana
Bande, Akshayaa Magesh, and Venugopal V. Veeravalli, *Dynamic Spectrum Access using Stochastic
Multi-User Bandits* (`arXiv:2101.04388v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».estimationGroupCount`,
  `Papers.«arxiv-2101.04388».estimationEpochDuration`,
  `Papers.«arxiv-2101.04388».estimationEpochSlots`,
  `Papers.«arxiv-2101.04388».estimationGroupUser`, and
  `Papers.«arxiv-2101.04388».estimationGroupActionProfile`: group count $\lceil K / n \rceil$,
  epoch duration bound $\frac{K M N}{2\Delta^2}$, integer slot count, and explicit group schedule
  with intra-group injectivity, user coverage, and exact occupancy $n$ on each tested channel.
  Note that when $K < N$, no action profile can place $n > K$ users on a channel; active
  exploration in `EpochSchedule.activeEstBlocks` ranges over $1 \le n \le \min(N, K)$ while
  `estimationGroupUser` executes incomplete-final-group wraparound with group-$1$ users across all
  $1 \le n \le K$.
* `Papers.«arxiv-2101.04388».chooseOptimalConfig`,
  `Papers.«arxiv-2101.04388».isOptimalConfig_chooseOptimalConfig`, and
  `Papers.«arxiv-2101.04388».nullMeasurableSet_chooseOptimalConfig_eq`: constructive lexicographic
  optimal configuration selector over `enumFeasibleConfigs` and null-measurability of its fibers.
* `Papers.«arxiv-2101.04388».abs_systemReward_sub_le`,
  `Papers.«arxiv-2101.04388».isOptimalConfig_of_est_le_delta`, and
  `Papers.«arxiv-2101.04388».eq_kStar_of_unique_optimal_le_delta`: perturbation bounds and
  optimal-configuration recovery for all $K \le M N$.

## Source correspondence

* Section III (`ref.tex`, `\label{sec:alg}`, lines 106–138, Algorithms 1–2 `\label{sto:main}`,
  `\label{estimate}`, including the incomplete-final-group remark on line 135) and Section IV
  line 176.

## Formalization notes

* When $K < N$, at most $K$ users can simultaneously occupy any channel
  (`channelOccupancy a m ≤ K`), so Algorithm 2's active exploration covers $1 \le n \le \min(N, K)$
  (`EpochSchedule.activeEstBlocks`, `StaticRegret.eq_kStar_of_unique_optimal_le_delta_min`).
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory

/-! ### Group-Based Estimation Phase Schedule and Duration -/

/-- Number of user groups $\lceil K / n \rceil = (K + n - 1) / n$ of size $n$ covering $K$ users. -/
def estimationGroupCount (K n : ℕ) : ℕ := (K + n - 1) / n

lemma estimationGroupCount_def (K n : ℕ) : estimationGroupCount K n = (K + n - 1) / n := by rfl

@[simp]
lemma estimationGroupCount_one_right (K : ℕ) : estimationGroupCount K 1 = K := by
  simp [estimationGroupCount_def]

/-- For $n \ge 1$, $g < \lceil K / n \rceil$ holds if and only if $g n < K$. -/
lemma lt_estimationGroupCount_iff {K n g : ℕ} (hn : 1 ≤ n) :
    g < estimationGroupCount K n ↔ g * n < K := by
  rw [estimationGroupCount_def]
  have hn0 : 0 < n := by omega
  have hexp : (g + 1) * n = g * n + n := Nat.succ_mul g n
  constructor
  · intro hg
    have hle : (g + 1) * n ≤ K + n - 1 := (Nat.le_div_iff_mul_le hn0).mp (g.succ_le_of_lt hg)
    omega
  · intro hlt
    exact (Nat.le_div_iff_mul_le hn0).mpr (show (g + 1) * n ≤ K + n - 1 by omega)

/-- For every group size $n \ge 1$, the number of groups $\lceil K / n \rceil$ is at most $K$. -/
lemma estimationGroupCount_le_users (K : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    estimationGroupCount K n ≤ K := by
  rw [estimationGroupCount_def]
  have h1 : K + n ≤ K * n + n := Nat.add_le_add_right (Nat.le_mul_of_pos_right K hn) n
  have h2 : K * n + n = (K + 1) * n := (Nat.succ_mul K n).symm
  have hdiv : (K + n - 1) / n < K + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-- Exact single-epoch estimation duration $M T_0 \sum_{n=1}^N \lceil K / n \rceil$. -/
def estimationEpochDuration (K M N : ℕ) (T0 : ℝ) : ℝ :=
  (M : ℝ) * T0 * ∑ n ∈ Finset.Icc 1 N, (estimationGroupCount K n : ℝ)

lemma estimationEpochDuration_def (K M N : ℕ) (T0 : ℝ) :
    estimationEpochDuration K M N T0 =
      (M : ℝ) * T0 * ∑ n ∈ Finset.Icc 1 N, (estimationGroupCount K n : ℝ) := by rfl

/-- Discrete single-epoch estimation slot count $M S_0 \sum_{n=1}^N \lceil K / n \rceil$ when each
group-channel pair is sampled for $S_0 \in \mathbb{N}$ slots. -/
def estimationEpochSlots (K M N S0 : ℕ) : ℕ :=
  M * S0 * ∑ n ∈ Finset.Icc 1 N, estimationGroupCount K n

lemma estimationEpochSlots_def (K M N S0 : ℕ) :
    estimationEpochSlots K M N S0 =
      M * S0 * ∑ n ∈ Finset.Icc 1 N, estimationGroupCount K n := by rfl

@[simp]
lemma cast_estimationEpochSlots (K M N S0 : ℕ) :
    (estimationEpochSlots K M N S0 : ℝ) = estimationEpochDuration K M N (S0 : ℝ) := by
  simp [estimationEpochSlots_def, estimationEpochDuration_def]

/-- Discrete estimation slot count per epoch is at most $K M N S_0$. -/
theorem estimationEpochSlots_le (K M N S0 : ℕ) :
    estimationEpochSlots K M N S0 ≤ K * M * N * S0 := by
  rw [estimationEpochSlots_def]
  have hsum : ∑ n ∈ Finset.Icc 1 N, estimationGroupCount K n ≤ N * K := by
    calc
      ∑ n ∈ Finset.Icc 1 N, estimationGroupCount K n
          ≤ ∑ _n ∈ Finset.Icc 1 N, K :=
            Finset.sum_le_sum (fun n hn ↦ estimationGroupCount_le_users K (Finset.mem_Icc.mp hn).1)
      _ = N * K := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  calc
    M * S0 * ∑ n ∈ Finset.Icc 1 N, estimationGroupCount K n
        ≤ M * S0 * (N * K) := Nat.mul_le_mul_left _ hsum
    _ = K * M * N * S0 := by ring

/-- When $K, M, N \ge 1$, the discrete single-epoch estimation slot count is at least $S_0$. -/
lemma le_estimationEpochSlots_of_pos {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (S0 : ℕ) :
    S0 ≤ estimationEpochSlots K M N S0 := by
  rw [estimationEpochSlots_def]
  have h1 : K ≤ ∑ n ∈ Finset.Icc 1 N, estimationGroupCount K n := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    simpa using Finset.single_le_sum (f := estimationGroupCount K) (fun _ _ ↦ Nat.zero_le _) hmem
  have hMS : S0 ≤ M * S0 := Nat.le_mul_of_pos_left S0 hM
  exact hMS.trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le hK h1))

/-- The estimation phase duration in each epoch is at most $K M N T_0$ time units. -/
theorem estimationEpochDuration_le {K M N : ℕ} {T0 : ℝ} (hT0 : 0 ≤ T0) :
    estimationEpochDuration K M N T0 ≤ (K : ℝ) * (M : ℝ) * (N : ℝ) * T0 := by
  rw [estimationEpochDuration_def]
  have hsum : ∑ n ∈ Finset.Icc 1 N, (estimationGroupCount K n : ℝ) ≤ (N : ℝ) * (K : ℝ) := by
    calc
      ∑ n ∈ Finset.Icc 1 N, (estimationGroupCount K n : ℝ)
          ≤ ∑ _n ∈ Finset.Icc 1 N, (K : ℝ) := Finset.sum_le_sum (fun n hn ↦ by
            exact_mod_cast estimationGroupCount_le_users K (Finset.mem_Icc.mp hn).1)
      _ = (N : ℝ) * (K : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
  calc
    (M : ℝ) * T0 * ∑ n ∈ Finset.Icc 1 N, (estimationGroupCount K n : ℝ)
        ≤ (M : ℝ) * T0 * ((N : ℝ) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (Nat.cast_nonneg M) hT0)
    _ = (K : ℝ) * (M : ℝ) * (N : ℝ) * T0 := by ring

/-- With $T_0 = \frac{1}{2\Delta^2}$, the estimation phase in each epoch proceeds for at most
$\frac{K M N}{2\Delta^2}$ time units. -/
theorem estimationEpochDuration_sampleSize_le {K M N : ℕ} (Δ : ℝ) :
    estimationEpochDuration K M N (estimationSampleSize Δ) ≤
      (K : ℝ) * (M : ℝ) * (N : ℝ) / (2 * Δ ^ 2) := by
  have h := estimationEpochDuration_le (K := K) (M := M) (N := N) (estimationSampleSize_nonneg Δ)
  simpa [estimationSampleSize_def, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

/-- Explicit user assignment for slot `idx : Fin n` of group `g : Fin (estimationGroupCount K n)`
in step $n$ ($1 \le n \le \min(N, K)$) of the estimation phase (`ref.tex`, line 135): complete
groups $(g + 1)n \le K$ consist of consecutive user IDs $g n + \mathrm{idx}$, while an incomplete
final group places the remaining $r = K - g n$ users in slots $\mathrm{idx} < r$ and completes slots
$\mathrm{idx} \ge r$ with users $\mathrm{idx} - r$ from the first group $\{0, \dots, n - 1\}$.
(Only $n \le K$ is physically realizable; `n ≤ min N K` in `EpochSchedule.activeEstBlocks` avoids
empty $n > K$ levels when $K < N$.) -/
def estimationGroupUser (K n : ℕ) (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (g : Fin (estimationGroupCount K n)) (idx : Fin n) : Fin K :=
  if hg : (g.1 + 1) * n ≤ K then
    ⟨g.1 * n + idx.1,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left idx.2 (g.1 * n)) (Nat.add_one_mul g.1 n ▸ hg)⟩
  else if hidx : idx.1 < K - g.1 * n then
    ⟨g.1 * n + idx.1, by have := (lt_estimationGroupCount_iff hn1).mp g.2; omega⟩
  else
    ⟨idx.1 - (K - g.1 * n), Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le idx.2 hnK)⟩

lemma estimationGroupUser_def (K n : ℕ) (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (g : Fin (estimationGroupCount K n)) (idx : Fin n) :
    estimationGroupUser K n hn1 hnK g idx =
      if hg : (g.1 + 1) * n ≤ K then
        ⟨g.1 * n + idx.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left idx.2 (g.1 * n)) (Nat.add_one_mul g.1 n ▸ hg)⟩
      else if hidx : idx.1 < K - g.1 * n then
        ⟨g.1 * n + idx.1, by have := (lt_estimationGroupCount_iff hn1).mp g.2; omega⟩
      else
        ⟨idx.1 - (K - g.1 * n),
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le idx.2 hnK)⟩ := by rfl

/-- Characterization of the user ID selected by `estimationGroupUser` via $g n + \mathrm{idx} <
K$. -/
lemma estimationGroupUser_val (K n : ℕ) (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (g : Fin (estimationGroupCount K n)) (idx : Fin n) :
    (estimationGroupUser K n hn1 hnK g idx).1 =
      if g.1 * n + idx.1 < K then g.1 * n + idx.1 else idx.1 - (K - g.1 * n) := by
  rw [estimationGroupUser_def]
  have hgK : g.1 * n < K := (lt_estimationGroupCount_iff hn1).mp g.2
  have hexp : (g.1 + 1) * n = g.1 * n + n := Nat.succ_mul g.1 n
  have := idx.2
  split_ifs <;> simp only <;> omega

/-- Within every group $g$, all $n$ assigned user IDs are pairwise distinct. -/
theorem estimationGroupUser_injective (K n : ℕ) (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (g : Fin (estimationGroupCount K n)) :
    Function.Injective (estimationGroupUser K n hn1 hnK g) := by
  intro i₁ i₂ hEq
  have hVal : (estimationGroupUser K n hn1 hnK g i₁).1 =
      (estimationGroupUser K n hn1 hnK g i₂).1 := congrArg Fin.val hEq
  rw [estimationGroupUser_val, estimationGroupUser_val] at hVal
  have hgK := (lt_estimationGroupCount_iff hn1).mp g.2
  have := i₁.2; have := i₂.2
  split_ifs at hVal with h₁ h₂ h₂
  · exact Fin.ext (by omega)
  · rcases eq_or_ne g.1 0 with hg0 | hgpos
    · exact False.elim (h₂ (by omega))
    · have := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hgpos); omega
  · rcases eq_or_ne g.1 0 with hg0 | hgpos
    · exact False.elim (h₁ (by omega))
    · have := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hgpos); omega
  · exact Fin.ext (by omega)

/-- Every user $j \in \mathrm{Fin}\,K$ belongs to at least one group (quotient group $j / n$, slot
$j \bmod n$) in step $n$ of the estimation phase. -/
theorem estimationGroupUser_covers (K n : ℕ) (hn1 : 1 ≤ n) (hnK : n ≤ K) (j : Fin K) :
    ∃ (g : Fin (estimationGroupCount K n)) (idx : Fin n),
      estimationGroupUser K n hn1 hnK g idx = j := by
  have hdiv : (j.1 / n) * n + j.1 % n = j.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod j.1 n
  refine ⟨⟨j.1 / n, (lt_estimationGroupCount_iff hn1).mpr (by have := j.2; omega)⟩,
    ⟨j.1 % n, Nat.mod_lt j.1 (by omega)⟩, ?_⟩
  ext; rw [estimationGroupUser_val]
  exact (ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (hdiv.symm ▸ j.2)))).trans hdiv

/-- Action profile during step $(n, g, m)$ of the estimation phase ($M \ge 2$): all $n$ users in
group $g$ play channel $m$ and all remaining users play $(m + 1) \bmod M$. -/
def estimationGroupActionProfile {K M n : ℕ} (hM : 2 ≤ M) (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (g : Fin (estimationGroupCount K n)) (m : Fin M) (j : Fin K) : Fin M :=
  if j ∈ Finset.univ.image (estimationGroupUser K n hn1 hnK g) then m
  else ⟨(m.1 + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt hM)⟩

lemma estimationGroupActionProfile_def {K M n : ℕ} (hM : 2 ≤ M) (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (g : Fin (estimationGroupCount K n)) (m : Fin M) (j : Fin K) :
    estimationGroupActionProfile hM hn1 hnK g m j =
      if j ∈ Finset.univ.image (estimationGroupUser K n hn1 hnK g) then m
      else ⟨(m.1 + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt hM)⟩ := by rfl

/-- Every user belonging to group $g$ plays channel $m$ under `estimationGroupActionProfile`. -/
@[simp]
lemma estimationGroupActionProfile_estimationGroupUser {K M n : ℕ}
    (hM : 2 ≤ M) (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (g : Fin (estimationGroupCount K n)) (m : Fin M) (idx : Fin n) :
    estimationGroupActionProfile hM hn1 hnK g m (estimationGroupUser K n hn1 hnK g idx) = m := by
  rw [estimationGroupActionProfile_def]
  exact ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Finset.mem_image_of_mem _ (by simp))))

/-- Under `estimationGroupActionProfile`, the tested channel $m$ has exact occupancy $n$. -/
@[simp]
theorem channelOccupancy_estimationGroupActionProfile {K M n : ℕ}
    (hM : 2 ≤ M) (hn1 : 1 ≤ n) (hnK : n ≤ K)
    (g : Fin (estimationGroupCount K n)) (m : Fin M) :
    channelOccupancy (estimationGroupActionProfile hM hn1 hnK g m) m = n := by
  have hne : (⟨(m.1 + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt hM)⟩ : Fin M) ≠ m := by
    intro hEq
    have hVal : (m.1 + 1) % M = m.1 := congrArg Fin.val hEq
    have hm : m.1 < M := m.2
    rcases lt_or_eq_of_le (show m.1 + 1 ≤ M by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hVal; omega
    · rw [heq, Nat.mod_self] at hVal; omega
  have hfilter :
      Finset.univ.filter (fun j : Fin K ↦ estimationGroupActionProfile hM hn1 hnK g m j = m) =
        Finset.univ.image (estimationGroupUser K n hn1 hnK g) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, estimationGroupActionProfile_def]
    split_ifs with hj
    · exact iff_of_true rfl hj
    · exact iff_of_false hne hj
  rw [channelOccupancy_def, hfilter,
    Finset.card_image_of_injective _ (estimationGroupUser_injective K n hn1 hnK g),
    Finset.card_univ, Fintype.card_fin]

/-! ### Constructive Lexicographic Optimal Configuration Selector -/

private noncomputable def selectBestConfig {M : ℕ} (μ : Fin M → ℕ → ℝ) :
    List (Fin M → ℕ) → (Fin M → ℕ) → (Fin M → ℕ)
  | [], best => best
  | k :: tl, best =>
    selectBestConfig μ tl (if systemReward μ best < systemReward μ k then k else best)

private lemma selectBestConfig_spec {M : ℕ} (μ : Fin M → ℕ → ℝ) :
    ∀ (l : List (Fin M → ℕ)) (best : Fin M → ℕ),
      (selectBestConfig μ l best = best ∨ selectBestConfig μ l best ∈ l) ∧
        systemReward μ best ≤ systemReward μ (selectBestConfig μ l best) ∧
        ∀ k ∈ l, systemReward μ k ≤ systemReward μ (selectBestConfig μ l best)
  | [], best => ⟨Or.inl rfl, le_rfl, fun _ hk ↦ False.elim (List.not_mem_nil hk)⟩
  | k :: tl, best => by
    let next := if systemReward μ best < systemReward μ k then k else best
    rcases selectBestConfig_spec μ tl next with ⟨hmem, hle_next, hall_tl⟩
    have hbest_next : systemReward μ best ≤ systemReward μ next := by
      dsimp [next]; split_ifs with h <;> linarith
    have hk_next : systemReward μ k ≤ systemReward μ next := by
      dsimp [next]; split_ifs with h <;> linarith
    refine ⟨?_, hbest_next.trans hle_next, ?_⟩
    · rcases hmem with hEq | hInTl
      · dsimp [selectBestConfig]
        rw [hEq]
        dsimp [next]
        split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem k hInTl)
    · intro k' hk'
      rcases List.mem_cons.mp hk' with rfl | hInTl
      · exact hk_next.trans hle_next
      · exact hall_tl k' hInTl

/-- Deterministic lexicographic selector returning the first configuration in
`enumFeasibleConfigs M K` maximizing `systemReward μ` whenever $K \le M N$. -/
noncomputable def chooseOptimalConfig {M N K : ℕ} (μ : Fin M → ℕ → ℝ)
    (hK : K ≤ M * N) : Fin M → ℕ :=
  selectBestConfig μ (enumFeasibleConfigs M K).tail
    ((enumFeasibleConfigs M K).head (enumFeasibleConfigs_ne_nil hK))

/-- The configuration returned by `chooseOptimalConfig μ hK` is optimal for `μ`. -/
theorem isOptimalConfig_chooseOptimalConfig {M N K : ℕ} (μ : Fin M → ℕ → ℝ) (hK : K ≤ M * N) :
    IsOptimalConfig K μ (chooseOptimalConfig (N := N) μ hK) := by
  have hne := enumFeasibleConfigs_ne_nil hK
  let hd := (enumFeasibleConfigs M K).head hne
  let tl := (enumFeasibleConfigs M K).tail
  have hcons : hd :: tl = enumFeasibleConfigs M K := List.cons_head_tail hne
  rcases selectBestConfig_spec μ tl hd with ⟨hmem, hhd, htl⟩
  rw [chooseOptimalConfig, isOptimalConfig_iff]
  constructor
  · apply mem_enumFeasibleConfigs_iff.mp
    change selectBestConfig μ tl hd ∈ enumFeasibleConfigs M K
    rw [← hcons]
    rcases hmem with hEq | hIn
    · rw [hEq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem hd hIn
  · intro k hk
    have hkMem : k ∈ hd :: tl := by rw [hcons]; exact mem_enumFeasibleConfigs_iff.mpr hk
    rcases List.mem_cons.mp hkMem with rfl | hIn
    · exact hhd
    · exact htl k hIn

private lemma aemeasurable_systemReward_of_isFeasibleConfig
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ} (μHat : Ω → Fin M → ℕ → ℝ)
    (hMeas : ∀ (m : Fin M) (n : ℕ), 1 ≤ n → n ≤ K → AEMeasurable (fun ω ↦ μHat ω m n) P)
    {k : Fin M → ℕ} (hk : IsFeasibleConfig K k) :
    AEMeasurable (fun ω ↦ systemReward (μHat ω) k) P := by
  rw [show (fun ω ↦ systemReward (μHat ω) k) = fun ω ↦ ∑ m : Fin M, (k m : ℝ) * μHat ω m (k m) by
    ext ω; rw [systemReward_def]]
  refine Finset.aemeasurable_fun_sum Finset.univ (fun m _ ↦ ?_)
  rcases Nat.eq_zero_or_pos (k m) with h0 | hpos
  · rw [show (fun ω ↦ (k m : ℝ) * μHat ω m (k m)) = fun _ ↦ (0 : ℝ) by ext ω; simp [h0]]
    exact aemeasurable_const
  · exact (hMeas m (k m) hpos (hk.le_users m)).const_mul (k m : ℝ)

private lemma nullMeasurableSet_selectBestConfig_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ} (μHat : Ω → Fin M → ℕ → ℝ)
    (hMeas : ∀ (m : Fin M) (n : ℕ), 1 ≤ n → n ≤ K → AEMeasurable (fun ω ↦ μHat ω m n) P) :
    ∀ (l : List (Fin M → ℕ)), (∀ k ∈ l, IsFeasibleConfig K k) →
      ∀ (best : Ω → Fin M → ℕ) (F : Finset (Fin M → ℕ)),
        (∀ k ∈ F, IsFeasibleConfig K k) → (∀ ω, best ω ∈ F) →
        (∀ k₁, NullMeasurableSet {ω | best ω = k₁} P) →
        ∀ k₀, NullMeasurableSet {ω | selectBestConfig (μHat ω) l (best ω) = k₀} P
  | [], _, best, _, _, _, hBest, k₀ => hBest k₀
  | k :: tl, hl, best, F, hF_feas, hF_mem, hBest, k₀ => by
    classical
    have hk_feas : IsFeasibleConfig K k := hl k List.mem_cons_self
    have htl_feas : ∀ k' ∈ tl, IsFeasibleConfig K k' :=
      fun k' hk' ↦ hl k' (List.mem_cons_of_mem k hk')
    let best' : Ω → Fin M → ℕ := fun ω ↦
      if systemReward (μHat ω) (best ω) < systemReward (μHat ω) k then k else best ω
    let ltSet : Set Ω := {ω | systemReward (μHat ω) (best ω) < systemReward (μHat ω) k}
    have hLt_eq : ltSet = ⋃ k₁ ∈ F,
        ({ω | best ω = k₁} ∩ {ω | systemReward (μHat ω) k₁ < systemReward (μHat ω) k}) := by
      ext ω; simp only [ltSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨best ω, hF_mem ω, rfl, h⟩, by rintro ⟨k₁, _, rfl, h⟩; exact h⟩
    have hLt_meas : NullMeasurableSet ltSet P := by
      rw [hLt_eq]
      refine NullMeasurableSet.biUnion F.countable_toSet (fun k₁ hk₁ ↦ (hBest k₁).inter ?_)
      have hm₁ := aemeasurable_systemReward_of_isFeasibleConfig μHat hMeas (hF_feas k₁ hk₁)
      have hmk := aemeasurable_systemReward_of_isFeasibleConfig μHat hMeas hk_feas
      rw [show {ω | systemReward (μHat ω) k₁ < systemReward (μHat ω) k} =
          (fun ω ↦ systemReward (μHat ω) k - systemReward (μHat ω) k₁) ⁻¹' Set.Ioi 0 by
        ext ω; simp [sub_pos]]
      exact (hmk.sub hm₁).nullMeasurable measurableSet_Ioi
    refine nullMeasurableSet_selectBestConfig_eq μHat hMeas tl htl_feas best' (insert k F)
      (fun k' hk' ↦ (Finset.mem_insert.mp hk').elim (· ▸ hk_feas) (hF_feas k'))
      (fun ω ↦ by dsimp [best']; split_ifs; exacts [Finset.mem_insert_self k F,
        Finset.mem_insert_of_mem (hF_mem ω)]) (fun k₁ ↦ ?_) k₀
    by_cases hk₁ : k₁ = k
    · subst hk₁
      rw [show {ω | best' ω = k₁} = ltSet ∪ {ω | best ω = k₁} by
        ext ω; simp only [best', ltSet, Set.mem_ofPred_eq, Set.mem_union]
        split_ifs with h
        · exact iff_of_true rfl (Or.inl h)
        · exact ⟨Or.inr, fun hOr ↦ hOr.elim (fun h' ↦ False.elim (h h')) id⟩]
      exact hLt_meas.union (hBest k₁)
    · rw [show {ω | best' ω = k₁} = {ω | best ω = k₁} \ ltSet by
        ext ω; simp only [best', ltSet, Set.mem_ofPred_eq, Set.mem_sdiff]
        split_ifs with h
        · exact ⟨fun hEq ↦ False.elim (hk₁ hEq.symm), fun ⟨_, hnot⟩ ↦ False.elim (hnot h)⟩
        · exact ⟨fun hEq ↦ ⟨hEq, h⟩, And.left⟩]
      exact (hBest k₁).diff hLt_meas

/-- Whenever $\omega \mapsto \hat{\mu}(\omega)(m, n)$ is almost everywhere measurable for all
$m \in \mathrm{Fin}\,M$ and $1 \le n \le K$, every fiber
$\{\omega \mid \mathrm{chooseOptimalConfig}\,(\hat{\mu}\,\omega)\,hK = k_0\}$ is null-measurable. -/
theorem nullMeasurableSet_chooseOptimalConfig_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M N K : ℕ}
    (hK : K ≤ M * N) (μHat : Ω → Fin M → ℕ → ℝ)
    (hMeas : ∀ (m : Fin M) (n : ℕ), 1 ≤ n → n ≤ K → AEMeasurable (fun ω ↦ μHat ω m n) P)
    (k₀ : Fin M → ℕ) :
    NullMeasurableSet {ω | chooseOptimalConfig (N := N) (μHat ω) hK = k₀} P := by
  classical
  have hne := enumFeasibleConfigs_ne_nil hK
  let hd := (enumFeasibleConfigs M K).head hne
  let tl := (enumFeasibleConfigs M K).tail
  have hcons : hd :: tl = enumFeasibleConfigs M K := List.cons_head_tail hne
  exact nullMeasurableSet_selectBestConfig_eq μHat hMeas tl
    (fun k hk ↦ mem_enumFeasibleConfigs_iff.mp (hcons ▸ List.mem_cons_of_mem hd hk))
    (fun _ ↦ hd) {hd}
    (fun k hk ↦ (Finset.mem_singleton.mp hk) ▸
      mem_enumFeasibleConfigs_iff.mp (hcons ▸ List.mem_cons_self))
    (fun _ ↦ Finset.mem_singleton_self hd)
    (fun k₁ ↦ by by_cases h : hd = k₁ <;> simp [h]) k₀

/-! ### Perturbation Bounds and Optimal Configuration Recovery -/

/-- Total user count occupying channels at or below the capacity threshold $N$. -/
def activeOccupancySum {M : ℕ} (N : ℕ) (k : Fin M → ℕ) : ℕ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ k m ≤ N), k m

lemma activeOccupancySum_def {M : ℕ} (N : ℕ) (k : Fin M → ℕ) :
    activeOccupancySum N k = ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ k m ≤ N), k m := by rfl

lemma activeOccupancySum_le_sum {M : ℕ} (N : ℕ) (k : Fin M → ℕ) :
    activeOccupancySum N k ≤ ∑ m : Fin M, k m :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma activeOccupancySum_le_users {M N K : ℕ} {k : Fin M → ℕ} (hk : IsFeasibleConfig K k) :
    activeOccupancySum N k ≤ K := (activeOccupancySum_le_sum N k).trans hk.sum_eq.le

private lemma eq_const_of_activeOccupancySum_eq_mul {M N K : ℕ} {k : Fin M → ℕ}
    (hK : K ≤ M * N) (hk : IsFeasibleConfig K k) (hAct : activeOccupancySum N k = M * N) :
    k = fun _ ↦ N := by
  have hle := activeOccupancySum_le_sum N k
  have hsum_eq : activeOccupancySum N k = ∑ m : Fin M, k m := by have := hk.sum_eq; omega
  have hK_eq : K = M * N := by have := hk.sum_eq; omega
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin M ↦ k m ≤ N) k
  rw [← activeOccupancySum_def, hsum_eq] at hsplit
  have hOverZero : ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ ¬k m ≤ N), k m = 0 := by omega
  have hAllLe : ∀ m : Fin M, k m ≤ N := fun m ↦ by
    by_contra hnot
    have hm_mem : m ∈ Finset.univ.filter (fun i : Fin M ↦ ¬k i ≤ N) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hnot⟩
    have hle0 := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) hm_mem
    omega
  subst hK_eq
  exact isCapBoundedConfig_eq_const_of_users_eq_mul
    ((isCapBoundedConfig_iff _ _ _).mpr ⟨hAllLe, hk.sum_eq⟩)

/-- Refined perturbation bound: when both $\mu$ and $\hat{\mu}$ vanish for $n \ge N + 1$ and
$|\hat{\mu}(m, n) - \mu(m, n)| \le \delta$ for $1 \le n \le N$, the system reward discrepancy is at
most `activeOccupancySum N k * δ`. -/
theorem abs_systemReward_sub_le_activeOccupancySum {M N : ℕ} {μ μHat : Fin M → ℕ → ℝ}
    (k : Fin M → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hμ_cap : ∀ m n, N + 1 ≤ n → μ m n = 0) (hμHat_cap : ∀ m n, N + 1 ≤ n → μHat m n = 0)
    (hEst : ∀ m : Fin M, ∀ n : ℕ, 1 ≤ n → n ≤ N → |μHat m n - μ m n| ≤ δ) :
    |systemReward μHat k - systemReward μ k| ≤ (activeOccupancySum N k : ℝ) * δ := by
  rw [show systemReward μHat k - systemReward μ k =
      ∑ m : Fin M, (k m : ℝ) * (μHat m (k m) - μ m (k m)) by
    simp only [systemReward_def, ← Finset.sum_sub_distrib, mul_sub]]
  have hSplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin M ↦ k m ≤ N)
    (fun m ↦ (k m : ℝ) * (μHat m (k m) - μ m (k m)))).symm
  have hOver : ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ ¬k m ≤ N),
      (k m : ℝ) * (μHat m (k m) - μ m (k m)) = 0 := Finset.sum_eq_zero (fun m hm ↦ by
    have hgt : N + 1 ≤ k m := by have := (Finset.mem_filter.mp hm).2; omega
    rw [hμHat_cap m (k m) hgt, hμ_cap m (k m) hgt, sub_self, mul_zero])
  rw [hSplit, hOver, add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun m hm ↦ ?_)).trans_eq
    (by rw [← Finset.sum_mul, activeOccupancySum_def, Nat.cast_sum]))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (k m))]
  rcases Nat.eq_zero_or_pos (k m) with hzero | hpos
  · rw [hzero, Nat.cast_zero, zero_mul]; exact mul_nonneg le_rfl hδ
  · exact mul_le_mul_of_nonneg_left
      (hEst m (k m) hpos (Finset.mem_filter.mp hm).2) (Nat.cast_nonneg (k m))

/-- If both $\mu$ and $\hat{\mu}$ vanish for $n \ge N + 1$ and
$|\hat{\mu}(m, n) - \mu(m, n)| \le \delta$ for $1 \le n \le N$, then for every feasible occupancy
configuration $k$ of $K$ users the estimated system reward differs from the true system reward by
at most $K \delta$. -/
theorem abs_systemReward_sub_le {M N K : ℕ} {μ μHat : Fin M → ℕ → ℝ} {k : Fin M → ℕ}
    (hk : IsFeasibleConfig K k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hμ_cap : ∀ m n, N + 1 ≤ n → μ m n = 0) (hμHat_cap : ∀ m n, N + 1 ≤ n → μHat m n = 0)
    (hEst : ∀ m : Fin M, ∀ n : ℕ, 1 ≤ n → n ≤ N → |μHat m n - μ m n| ≤ δ) :
    |systemReward μHat k - systemReward μ k| ≤ (K : ℝ) * δ :=
  (abs_systemReward_sub_le_activeOccupancySum k hδ hμ_cap hμHat_cap hEst).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast activeOccupancySum_le_users hk) hδ)

/-- Perturbation recovery theorem: if every non-optimal feasible configuration has true system
reward at most $J_2$ and $K \delta < (J_1 - J_2) / 2$ with $J_1 = \mathrm{systemReward}\,\mu\,k^*$,
then any configuration $\hat{k}$ optimal for $\hat{\mu}$ is optimal for $\mu$ and achieves true
system reward $J_1$. -/
theorem isOptimalConfig_of_est_bound {M N K : ℕ} {μ μHat : Fin M → ℕ → ℝ}
    {kStar kHat : Fin M → ℕ} {J2 δ : ℝ}
    (hkStar : IsOptimalConfig K μ kStar) (hkHat : IsOptimalConfig K μHat kHat)
    (hμ_cap : ∀ m n, N + 1 ≤ n → μ m n = 0) (hμHat_cap : ∀ m n, N + 1 ≤ n → μHat m n = 0)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (hδ : 0 ≤ δ) (hStrict : (K : ℝ) * δ < (systemReward μ kStar - J2) / 2)
    (hEst : ∀ m : Fin M, ∀ n : ℕ, 1 ≤ n → n ≤ N → |μHat m n - μ m n| ≤ δ) :
    IsOptimalConfig K μ kHat ∧ systemReward μ kHat = systemReward μ kStar := by
  have hOpt : IsOptimalConfig K μ kHat := by
    by_contra hNotOpt
    have hleJ2 := hGap kHat hkHat.isFeasibleConfig hNotOpt
    have h1 := (abs_le.mp
      (abs_systemReward_sub_le hkHat.isFeasibleConfig hδ hμ_cap hμHat_cap hEst)).2
    have h2 := (abs_le.mp
      (abs_systemReward_sub_le hkStar.isFeasibleConfig hδ hμ_cap hμHat_cap hEst)).1
    have hHatOpt := hkHat.systemReward_le hkStar.isFeasibleConfig
    linarith
  exact ⟨hOpt, hOpt.systemReward_eq hkStar⟩

private lemma two_mul_rewardGapDelta_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (J1 J2 : ℝ) :
    (2 * (M : ℝ) * (N : ℝ)) * rewardGapDelta M N J1 J2 = J1 - J2 := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [rewardGapDelta_def]; field_simp [hM', hN']

/-- Full optimal-configuration recovery theorem: for any $K \le M N$, whenever $J_2 < J_1$, both
$\mu$ and $\hat{\mu}$ vanish for $n \ge N + 1$, and $|\hat{\mu}(m, n) - \mu(m, n)| \le \Delta =
\frac{J_1 - J_2}{2 M N}$ for all $m \in \mathrm{Fin}\,M$ and $1 \le n \le N$, any configuration
$\hat{k}$ optimal for $\hat{\mu}$ is optimal for $\mu$ and achieves true system reward $J_1$. -/
theorem isOptimalConfig_of_est_le_delta {M N K : ℕ} {μ μHat : Fin M → ℕ → ℝ}
    {kStar kHat : Fin M → ℕ} {J2 δ : ℝ} (hK : K ≤ M * N)
    (hkStar : IsOptimalConfig K μ kStar) (hkHat : IsOptimalConfig K μHat kHat)
    (hμ_cap : ∀ m n, N + 1 ≤ n → μ m n = 0) (hμHat_cap : ∀ m n, N + 1 ≤ n → μHat m n = 0)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (hJ : J2 < systemReward μ kStar) (hδ : 0 ≤ δ)
    (hδ_le : δ ≤ rewardGapDelta M N (systemReward μ kStar) J2)
    (hEst : ∀ m : Fin M, ∀ n : ℕ, 1 ≤ n → n ≤ N → |μHat m n - μ m n| ≤ δ) :
    IsOptimalConfig K μ kHat ∧ systemReward μ kHat = systemReward μ kStar := by
  have hOpt : IsOptimalConfig K μ kHat := by
    by_contra hNotOpt
    have hk_ne : kHat ≠ kStar := fun hEq ↦ hNotOpt (hEq ▸ hkStar)
    have hle1 : activeOccupancySum N kStar ≤ M * N :=
      (activeOccupancySum_le_users hkStar.isFeasibleConfig).trans hK
    have hle2 : activeOccupancySum N kHat ≤ M * N :=
      (activeOccupancySum_le_users hkHat.isFeasibleConfig).trans hK
    have hSumLt : activeOccupancySum N kStar + activeOccupancySum N kHat < 2 * (M * N) := by
      by_contra hge
      have hc1 := eq_const_of_activeOccupancySum_eq_mul hK hkHat.isFeasibleConfig (by omega)
      have hc2 := eq_const_of_activeOccupancySum_eq_mul hK hkStar.isFeasibleConfig (by omega)
      exact hk_ne (hc1.trans hc2.symm)
    have hMN_pos : 0 < M * N := by omega
    have hM := Nat.pos_of_mul_pos_right hMN_pos
    have hN := Nat.pos_of_mul_pos_left hMN_pos
    have hSumCast : (activeOccupancySum N kStar : ℝ) + (activeOccupancySum N kHat : ℝ) <
        2 * (M : ℝ) * (N : ℝ) := by
      have : ((activeOccupancySum N kStar + activeOccupancySum N kHat : ℕ) : ℝ) <
          ((2 * (M * N) : ℕ) : ℝ) := Nat.cast_lt.mpr hSumLt
      push_cast at this; linarith
    have hErrLt : ((activeOccupancySum N kStar : ℝ) + (activeOccupancySum N kHat : ℝ)) * δ <
        systemReward μ kStar - J2 :=
      ((mul_le_mul_of_nonneg_left hδ_le (by positivity)).trans_lt
        (mul_lt_mul_of_pos_right hSumCast (rewardGapDelta_pos hM hN hJ))).trans_eq
        (two_mul_rewardGapDelta_eq hM hN _ _)
    have hleJ2 := hGap kHat hkHat.isFeasibleConfig hNotOpt
    have hb1 := (abs_le.mp
      (abs_systemReward_sub_le_activeOccupancySum kHat hδ hμ_cap hμHat_cap hEst)).2
    have hb2 := (abs_le.mp
      (abs_systemReward_sub_le_activeOccupancySum kStar hδ hμ_cap hμHat_cap hEst)).1
    have hHatOpt := hkHat.systemReward_le hkStar.isFeasibleConfig
    linarith
  exact ⟨hOpt, hOpt.systemReward_eq hkStar⟩

/-- When $k^*$ is the unique optimal configuration for $\mu$ and $K \le M N$, $\Delta$-accurate
reward estimation recovers $\hat{k} = k^*$ exactly. -/
theorem eq_kStar_of_unique_optimal_le_delta {M N K : ℕ} {μ μHat : Fin M → ℕ → ℝ}
    {kStar kHat : Fin M → ℕ} {J2 δ : ℝ} (hK : K ≤ M * N)
    (hkStar : IsOptimalConfig K μ kStar)
    (hUnique : ∀ k : Fin M → ℕ, IsOptimalConfig K μ k → k = kStar)
    (hkHat : IsOptimalConfig K μHat kHat)
    (hμ_cap : ∀ m n, N + 1 ≤ n → μ m n = 0)
    (hμHat_cap : ∀ m n, N + 1 ≤ n → μHat m n = 0)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (hJ : J2 < systemReward μ kStar) (hδ : 0 ≤ δ)
    (hδ_le : δ ≤ rewardGapDelta M N (systemReward μ kStar) J2)
    (hEst : ∀ m : Fin M, ∀ n : ℕ, 1 ≤ n → n ≤ N → |μHat m n - μ m n| ≤ δ) :
    kHat = kStar :=
  hUnique kHat
    (isOptimalConfig_of_est_le_delta hK hkStar hkHat hμ_cap hμHat_cap hGap hJ hδ hδ_le hEst).1

end Papers.arxiv_2101_04388
