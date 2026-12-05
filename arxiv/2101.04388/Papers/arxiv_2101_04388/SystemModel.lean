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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Dynamic Spectrum Access System Model

This module formalizes the stochastic multi-user multi-armed bandit (MAB) system model, channel
occupancy configurations, round-robin fairness shifts, mean reward assumptions, optimal allocations,
normalized optimality gap $\Delta$, and expected regret functionals from Section II of Meghana
Bande, Akshayaa Magesh, and Venugopal V. Veeravalli, *Dynamic Spectrum Access using Stochastic
Multi-User Bandits* (`arXiv:2101.04388v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».channelOccupancy` and
  `Papers.«arxiv-2101.04388».sum_channelOccupancy_eq`: occupancy count $k_t(m)$ under an action
  profile $a : \mathrm{Fin}\,K \to \mathrm{Fin}\,M$ and partition identity $\sum_{m=1}^M k(m) = K$.
* `Papers.«arxiv-2101.04388».IsFeasibleConfig`, `Papers.«arxiv-2101.04388».IsCapBoundedConfig`,
  `Papers.«arxiv-2101.04388».exists_isCapBoundedConfig`,
  `Papers.«arxiv-2101.04388».exists_gt_cap_of_mul_lt`, and
  `Papers.«arxiv-2101.04388».enumFeasibleConfigs`: feasible occupancy configurations
  ($\sum_{m=1}^M k(m) = K$), per-channel capacity threshold $k(m) \le N$ when $K \le M N$,
  pigeonhole overload when $K > M N$, and constructive lexicographic enumeration.
* `Papers.«arxiv-2101.04388».IsChannelMeanReward`, `Papers.«arxiv-2101.04388».systemReward`, and
  `Papers.«arxiv-2101.04388».sum_user_mean_reward_eq_systemReward`: channel mean reward assumptions
  and fiberwise double-counting identity.
* `Papers.«arxiv-2101.04388».IsOptimalConfig`, `Papers.«arxiv-2101.04388».exists_isOptimalConfig`,
  and `Papers.«arxiv-2101.04388».rewardGapDelta`: optimal configurations $\mathbf{k}^*$,
  finite-domain existence, and normalized optimality gap $\Delta = \frac{J_1 - J_2}{2 M N}$.
* `Papers.«arxiv-2101.04388».expectedSystemRegret`,
  `Papers.«arxiv-2101.04388».stochasticIntervalRegret`,
  `Papers.«arxiv-2101.04388».stochasticExpectedRegret`, and
  `Papers.«arxiv-2101.04388».estimationSampleSize`: deterministic and measure-theoretic expected
  system regret functionals and per-arm exploration sample budget $T_0 = \frac{1}{2\Delta^2}$.

## Source correspondence

* Section II (`ref.tex`, `\label{sec:sysmod}`, lines 76–105): `channelOccupancy`,
  `sum_channelOccupancy_eq`, `IsFeasibleConfig`, `IsCapBoundedConfig`, `exists_gt_cap_of_mul_lt`,
  `IsChannelMeanReward`, `systemReward`, `sum_user_mean_reward_eq_systemReward`, `IsOptimalConfig`,
  `rewardGapDelta`, `expectedSystemRegret`, `stochasticExpectedRegret`.
* Section III (`ref.tex`, `\label{sec:alg}`, lines 110–112): `estimationSampleSize`,
  `enumFeasibleConfigs`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory

/-! ### Channel Allocations and Occupancy Vectors -/

/-- The number of users $k(m)$ choosing channel $m \in \mathrm{Fin}\,M$ under a user action profile
$a : \mathrm{Fin}\,K \to \mathrm{Fin}\,M$. -/
def channelOccupancy {K M : ℕ} (a : Fin K → Fin M) (m : Fin M) : ℕ :=
  (Finset.univ.filter (fun j : Fin K ↦ a j = m)).card

lemma channelOccupancy_def {K M : ℕ} (a : Fin K → Fin M) (m : Fin M) :
    channelOccupancy a m = (Finset.univ.filter (fun j : Fin K ↦ a j = m)).card := by
  rfl

/-- The sum of channel occupancies across all $M$ channels equals the total number of users $K$. -/
theorem sum_channelOccupancy_eq {K M : ℕ} (a : Fin K → Fin M) :
    ∑ m : Fin M, channelOccupancy a m = K := by
  have h :=
    Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin K)))
      (t := (Finset.univ : Finset (Fin M))) (g := a) (f := fun _ : Fin K ↦ (1 : ℕ))
      (fun _ _ ↦ Finset.mem_univ _)
  simpa [channelOccupancy_def] using h

/-- The occupancy of any single channel is at most the total number of users $K$. -/
lemma channelOccupancy_le {K M : ℕ} (a : Fin K → Fin M) (m : Fin M) :
    channelOccupancy a m ≤ K := by
  simpa [channelOccupancy_def] using
    Finset.card_le_univ (Finset.univ.filter (fun j : Fin K ↦ a j = m))

/-- A channel occupancy configuration $k : \mathrm{Fin}\,M \to \mathbb{N}$ is feasible for $K$
active users if the total occupancy across all $M$ channels is $\sum_{m=1}^M k(m) = K$. -/
def IsFeasibleConfig {M : ℕ} (K : ℕ) (k : Fin M → ℕ) : Prop :=
  ∑ m : Fin M, k m = K

lemma isFeasibleConfig_def {M : ℕ} (K : ℕ) (k : Fin M → ℕ) :
    IsFeasibleConfig K k = (∑ m : Fin M, k m = K) := by
  rfl

@[simp]
lemma isFeasibleConfig_iff {M : ℕ} (K : ℕ) (k : Fin M → ℕ) :
    IsFeasibleConfig K k ↔ ∑ m : Fin M, k m = K := by
  rfl

lemma IsFeasibleConfig.sum_eq {M K : ℕ} {k : Fin M → ℕ}
    (hk : IsFeasibleConfig K k) : ∑ m : Fin M, k m = K :=
  hk

lemma IsFeasibleConfig.cast_sum_eq {M K : ℕ} {k : Fin M → ℕ}
    (hk : IsFeasibleConfig K k) : ∑ m : Fin M, (k m : ℝ) = (K : ℝ) := by
  exact_mod_cast hk

lemma IsFeasibleConfig.le_users {M K : ℕ} {k : Fin M → ℕ}
    (hk : IsFeasibleConfig K k) (m : Fin M) : k m ≤ K := by
  rw [← hk.sum_eq]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)

/-- Every user action profile $a : \mathrm{Fin}\,K \to \mathrm{Fin}\,M$ induces a feasible channel
occupancy configuration. -/
lemma isFeasibleConfig_channelOccupancy {K M : ℕ} (a : Fin K → Fin M) :
    IsFeasibleConfig K (channelOccupancy a) :=
  sum_channelOccupancy_eq a

/-- A channel occupancy configuration $k : \mathrm{Fin}\,M \to \mathbb{N}$ is capacity-bounded for
threshold $N$ and $K$ active users if $k(m) \le N$ for every channel $m$ and $\sum_{m=1}^M k(m) =
K$. -/
def IsCapBoundedConfig {M : ℕ} (N K : ℕ) (k : Fin M → ℕ) : Prop :=
  (∀ m : Fin M, k m ≤ N) ∧ ∑ m : Fin M, k m = K

lemma isCapBoundedConfig_def {M : ℕ} (N K : ℕ) (k : Fin M → ℕ) :
    IsCapBoundedConfig N K k = ((∀ m : Fin M, k m ≤ N) ∧ ∑ m : Fin M, k m = K) := by
  rfl

@[simp]
lemma isCapBoundedConfig_iff {M : ℕ} (N K : ℕ) (k : Fin M → ℕ) :
    IsCapBoundedConfig N K k ↔ (∀ m : Fin M, k m ≤ N) ∧ ∑ m : Fin M, k m = K := by
  rfl

lemma IsCapBoundedConfig.le_cap {M N K : ℕ} {k : Fin M → ℕ}
    (hk : IsCapBoundedConfig N K k) (m : Fin M) : k m ≤ N :=
  hk.1 m

lemma IsCapBoundedConfig.isFeasibleConfig {M N K : ℕ} {k : Fin M → ℕ}
    (hk : IsCapBoundedConfig N K k) : IsFeasibleConfig K k :=
  hk.2

/-- Any capacity-bounded configuration of $K$ users across $M$ channels with per-channel cap $N$
satisfies $K \le M N$. -/
lemma IsCapBoundedConfig.users_le_mul {M N K : ℕ} {k : Fin M → ℕ}
    (hk : IsCapBoundedConfig N K k) : K ≤ M * N := by
  calc
    K = ∑ m : Fin M, k m := hk.2.symm
    _ ≤ ∑ _m : Fin M, N := Finset.sum_le_sum (fun m _ ↦ hk.1 m)
    _ = M * N := by simp

/-- Pigeonhole principle for the user-count restriction $K \le M N$: whenever $K > M N$, every
feasible configuration $k$ of $K$ users across $M$ channels places at least $N + 1$ users (hence
zero mean reward) on some channel $m$. -/
theorem exists_gt_cap_of_mul_lt {M N K : ℕ} (hK : M * N < K) {k : Fin M → ℕ}
    (hk : IsFeasibleConfig K k) :
    ∃ m : Fin M, N + 1 ≤ k m := by
  by_contra hAll
  push Not at hAll
  have hle : IsCapBoundedConfig N K k := ⟨fun m ↦ Nat.lt_succ_iff.mp (hAll m), hk⟩
  exact Nat.not_lt_of_ge hle.users_le_mul hK

/-- At the full-capacity boundary $K = M N$, the only capacity-bounded occupancy configuration is
the constant vector $k(m) = N$ for all $m \in \mathrm{Fin}\,M$. -/
theorem isCapBoundedConfig_eq_const_of_users_eq_mul {M N : ℕ} {k : Fin M → ℕ}
    (hk : IsCapBoundedConfig N (M * N) k) :
    k = fun _ ↦ N := by
  ext m
  have hsum : ∑ i : Fin M, k i = ∑ _i : Fin M, N := by
    rw [hk.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hk.1 i)).mp hsum m (Finset.mem_univ m)

/-- Whenever $K \le M N$, there exists at least one capacity-bounded feasible occupancy
configuration $k : \mathrm{Fin}\,M \to \mathbb{N}$ with $k(m) \le N$ and $\sum_{m=1}^M k(m) = K$. -/
theorem exists_isCapBoundedConfig {M N K : ℕ} (hK : K ≤ M * N) :
    ∃ k : Fin M → ℕ, IsCapBoundedConfig N K k := by
  induction M generalizing K with
  | zero =>
    have hK0 : K = 0 := by omega
    subst hK0
    exact ⟨Fin.elim0, by simp⟩
  | succ M ih =>
    have hK' : K - min N K ≤ M * N := by
      have hmul : (M + 1) * N = M * N + N := Nat.succ_mul M N
      omega
    rcases ih hK' with ⟨k', hk'⟩
    refine ⟨Fin.cons (min N K) k', ?_⟩
    constructor
    · intro m
      refine Fin.cases (Nat.min_le_left N K) hk'.1 m
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hk'.2]
      omega

/-- Whenever $K \le M N$, there exists at least one feasible channel occupancy configuration
$k : \mathrm{Fin}\,M \to \mathbb{N}$ with $\sum_{m=1}^M k(m) = K$. -/
theorem exists_isFeasibleConfig {M N K : ℕ} (hK : K ≤ M * N) :
    ∃ k : Fin M → ℕ, IsFeasibleConfig K k := by
  rcases exists_isCapBoundedConfig hK with ⟨k, hk⟩
  exact ⟨k, hk.isFeasibleConfig⟩

/-- Constructive lexicographic enumeration of all feasible occupancy configurations
$k : \mathrm{Fin}\,M \to \mathbb{N}$ satisfying $\sum_{m=1}^M k(m) = K$, ordered by increasing
occupancy on channel $0$, then channel $1$, and so forth. -/
def enumFeasibleConfigs : (M K : ℕ) → List (Fin M → ℕ)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | M + 1, K =>
    (List.range (K + 1)).flatMap fun c ↦
      (enumFeasibleConfigs M (K - c)).map fun k' ↦ Fin.cons c k'

/-- Membership in `enumFeasibleConfigs M K` is equivalent to `IsFeasibleConfig K k`. -/
@[simp]
theorem mem_enumFeasibleConfigs_iff :
    ∀ {M K : ℕ} {k : Fin M → ℕ}, k ∈ enumFeasibleConfigs M K ↔ IsFeasibleConfig K k
  | 0, 0, k => by
    simp [enumFeasibleConfigs, Subsingleton.elim k Fin.elim0]
  | 0, K + 1, k => by
    simp [enumFeasibleConfigs]
  | M + 1, K, k => by
    simp only [enumFeasibleConfigs, List.mem_flatMap, List.mem_range, List.mem_map,
      isFeasibleConfig_iff]
    constructor
    · rintro ⟨c, hc, k', hk', rfl⟩
      have hkSum : ∑ i : Fin M, k' i = K - c := mem_enumFeasibleConfigs_iff.mp hk'
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro hk
      rw [Fin.sum_univ_succ] at hk
      refine ⟨k 0, by omega, Fin.tail k, ?_, Fin.cons_self_tail k⟩
      rw [mem_enumFeasibleConfigs_iff, isFeasibleConfig_iff]
      simpa [Fin.tail] using (show ∑ i : Fin M, k i.succ = K - k 0 by omega)

/-- Whenever $K \le M N$, `enumFeasibleConfigs M K` is non-empty. -/
theorem enumFeasibleConfigs_ne_nil {M N K : ℕ} (hK : K ≤ M * N) :
    enumFeasibleConfigs M K ≠ [] := by
  rcases exists_isFeasibleConfig hK with ⟨k, hk⟩
  exact List.ne_nil_of_mem (mem_enumFeasibleConfigs_iff.mpr hk)

/-! ### Mean Reward Table, Standing Assumptions, and System Reward -/

/-- Standing channel mean reward properties for $\mu : \mathrm{Fin}\,M \to \mathbb{N} \to
\mathbb{R}$ with capacity threshold $N$:
1. Mean rewards are normalized to $[0, 1]$ for all channels and user counts.
2. On every channel $m$, the mean reward $\mu(m, n)$ is non-increasing in the number of colliding
   users $n \ge 1$.
3. On every channel $m$, the mean reward vanishes whenever $n \ge N + 1$. -/
def IsChannelMeanReward {M : ℕ} (N : ℕ) (μ : Fin M → ℕ → ℝ) : Prop :=
  (∀ m n, 0 ≤ μ m n ∧ μ m n ≤ 1) ∧
    (∀ m ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → n₁ ≤ n₂ → μ m n₂ ≤ μ m n₁) ∧
    (∀ m n, N + 1 ≤ n → μ m n = 0)

lemma isChannelMeanReward_def {M : ℕ} (N : ℕ) (μ : Fin M → ℕ → ℝ) :
    IsChannelMeanReward N μ =
      ((∀ m n, 0 ≤ μ m n ∧ μ m n ≤ 1) ∧
        (∀ m ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → n₁ ≤ n₂ → μ m n₂ ≤ μ m n₁) ∧
        (∀ m n, N + 1 ≤ n → μ m n = 0)) := by
  rfl

@[simp]
lemma isChannelMeanReward_iff {M : ℕ} (N : ℕ) (μ : Fin M → ℕ → ℝ) :
    IsChannelMeanReward N μ ↔
      (∀ m n, 0 ≤ μ m n ∧ μ m n ≤ 1) ∧
        (∀ m ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → n₁ ≤ n₂ → μ m n₂ ≤ μ m n₁) ∧
        (∀ m n, N + 1 ≤ n → μ m n = 0) := by
  rfl

lemma IsChannelMeanReward.nonneg {M N : ℕ} {μ : Fin M → ℕ → ℝ}
    (hμ : IsChannelMeanReward N μ) (m : Fin M) (n : ℕ) : 0 ≤ μ m n :=
  (hμ.1 m n).1

lemma IsChannelMeanReward.le_one {M N : ℕ} {μ : Fin M → ℕ → ℝ}
    (hμ : IsChannelMeanReward N μ) (m : Fin M) (n : ℕ) : μ m n ≤ 1 :=
  (hμ.1 m n).2

lemma IsChannelMeanReward.antitone_on_Ici {M N : ℕ} {μ : Fin M → ℕ → ℝ}
    (hμ : IsChannelMeanReward N μ) (m : Fin M) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    μ m n₂ ≤ μ m n₁ :=
  hμ.2.1 m hn₁ hle

lemma IsChannelMeanReward.eq_zero_of_ge {M N : ℕ} {μ : Fin M → ℕ → ℝ}
    (hμ : IsChannelMeanReward N μ) (m : Fin M) {n : ℕ} (hn : N + 1 ≤ n) :
    μ m n = 0 :=
  hμ.2.2 m n hn

/-- The total expected system reward $\sum_{m=1}^M k(m)\mu(m, k(m))$ associated with an occupancy
vector $k : \mathrm{Fin}\,M \to \mathbb{N}$. -/
def systemReward {M : ℕ} (μ : Fin M → ℕ → ℝ) (k : Fin M → ℕ) : ℝ :=
  ∑ m : Fin M, (k m : ℝ) * μ m (k m)

lemma systemReward_def {M : ℕ} (μ : Fin M → ℕ → ℝ) (k : Fin M → ℕ) :
    systemReward μ k = ∑ m : Fin M, (k m : ℝ) * μ m (k m) := by
  rfl

/-- Double-counting identity between user-indexed and channel-indexed expected rewards: the sum of
individual user mean rewards $\sum_{j=1}^K \mu(a_j, k(a_j))$ equals the channel-level system reward
$\sum_{m=1}^M k(m)\mu(m, k(m))$ of the induced occupancy vector
$k = \mathrm{channelOccupancy}\,a$. -/
theorem sum_user_mean_reward_eq_systemReward {K M : ℕ} (μ : Fin M → ℕ → ℝ)
    (a : Fin K → Fin M) :
    ∑ j : Fin K, μ (a j) (channelOccupancy a (a j)) =
      systemReward μ (channelOccupancy a) := by
  have h :=
    (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin K)))
      (t := (Finset.univ : Finset (Fin M))) (g := a)
      (f := fun j : Fin K ↦ μ (a j) (channelOccupancy a (a j)))
      (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [h, systemReward_def]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  have hfiber :
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ a j = m),
          μ (a j) (channelOccupancy a (a j)) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin K ↦ a j = m),
          μ m (channelOccupancy a m) := by
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    rw [Finset.mem_filter] at hj
    rw [hj.2]
  rw [hfiber, Finset.sum_const, nsmul_eq_mul, channelOccupancy_def]

/-- Under channel mean reward bounds, the system reward of any configuration is non-negative. -/
theorem systemReward_nonneg {M N : ℕ} {μ : Fin M → ℕ → ℝ}
    (hμ : IsChannelMeanReward N μ) (k : Fin M → ℕ) :
    0 ≤ systemReward μ k := by
  rw [systemReward_def]
  exact Finset.sum_nonneg (fun m _ ↦ mul_nonneg (Nat.cast_nonneg (k m)) (hμ.nonneg m (k m)))

/-- Under channel mean reward bounds, any feasible configuration of $K$ users achieves system
reward at most $K$. -/
theorem systemReward_le_users {M N K : ℕ} {μ : Fin M → ℕ → ℝ}
    (hμ : IsChannelMeanReward N μ) {k : Fin M → ℕ} (hk : IsFeasibleConfig K k) :
    systemReward μ k ≤ (K : ℝ) := by
  rw [systemReward_def, ← hk.cast_sum_eq]
  refine Finset.sum_le_sum (fun m _ ↦ ?_)
  calc
    (k m : ℝ) * μ m (k m) ≤ (k m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (hμ.le_one m (k m)) (Nat.cast_nonneg (k m))
    _ = (k m : ℝ) := mul_one _

/-- Under channel mean reward bounds with $K \le M N$, any feasible configuration of $K$ users
achieves system reward at most $M N$. -/
theorem systemReward_le_mul_cap {M N K : ℕ} {μ : Fin M → ℕ → ℝ}
    (hμ : IsChannelMeanReward N μ) (hK : K ≤ M * N)
    {k : Fin M → ℕ} (hk : IsFeasibleConfig K k) :
    systemReward μ k ≤ (M : ℝ) * (N : ℝ) := by
  have hK' : (K : ℝ) ≤ (M : ℝ) * (N : ℝ) := by exact_mod_cast hK
  exact (systemReward_le_users hμ hk).trans hK'

/-! ### Optimal Configurations and Reward Gap $\Delta$ -/

/-- A channel occupancy configuration $k^*$ is optimal for user count $K$ and mean reward table
$\mu$ if $\sum_{m=1}^M k^*(m) = K$ and $k^*$ maximizes `systemReward μ` over all feasible
configurations $\sum_{m=1}^M k(m) = K$. -/
def IsOptimalConfig {M : ℕ} (K : ℕ) (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) : Prop :=
  IsFeasibleConfig K kStar ∧
    ∀ k : Fin M → ℕ, IsFeasibleConfig K k → systemReward μ k ≤ systemReward μ kStar

lemma isOptimalConfig_def {M : ℕ} (K : ℕ) (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) :
    IsOptimalConfig K μ kStar =
      (IsFeasibleConfig K kStar ∧
        ∀ k : Fin M → ℕ, IsFeasibleConfig K k → systemReward μ k ≤ systemReward μ kStar) := by
  rfl

@[simp]
lemma isOptimalConfig_iff {M : ℕ} (K : ℕ) (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) :
    IsOptimalConfig K μ kStar ↔
      IsFeasibleConfig K kStar ∧
        ∀ k : Fin M → ℕ, IsFeasibleConfig K k → systemReward μ k ≤ systemReward μ kStar := by
  rfl

lemma IsOptimalConfig.isFeasibleConfig {M K : ℕ} {μ : Fin M → ℕ → ℝ} {kStar : Fin M → ℕ}
    (hkStar : IsOptimalConfig K μ kStar) : IsFeasibleConfig K kStar :=
  hkStar.1

lemma IsOptimalConfig.systemReward_le {M K : ℕ} {μ : Fin M → ℕ → ℝ} {kStar k : Fin M → ℕ}
    (hkStar : IsOptimalConfig K μ kStar) (hk : IsFeasibleConfig K k) :
    systemReward μ k ≤ systemReward μ kStar :=
  hkStar.2 k hk

lemma IsOptimalConfig.systemReward_eq {M K : ℕ} {μ : Fin M → ℕ → ℝ}
    {kStar₁ kStar₂ : Fin M → ℕ}
    (h₁ : IsOptimalConfig K μ kStar₁) (h₂ : IsOptimalConfig K μ kStar₂) :
    systemReward μ kStar₁ = systemReward μ kStar₂ :=
  le_antisymm (h₂.2 kStar₁ h₁.1) (h₁.2 kStar₂ h₂.1)

/-- The finite set of all feasible occupancy configurations for $M$ channels and $K$ active
users. -/
def feasibleConfigFinset (M K : ℕ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset (fun _ : Fin M ↦ Finset.range (K + 1))).filter
    (fun k : Fin M → ℕ ↦ ∑ m : Fin M, k m = K)

lemma feasibleConfigFinset_def (M K : ℕ) :
    feasibleConfigFinset M K =
      (Fintype.piFinset (fun _ : Fin M ↦ Finset.range (K + 1))).filter
        (fun k : Fin M → ℕ ↦ ∑ m : Fin M, k m = K) := by
  rfl

@[simp]
lemma mem_feasibleConfigFinset_iff {M K : ℕ} {k : Fin M → ℕ} :
    k ∈ feasibleConfigFinset M K ↔ IsFeasibleConfig K k := by
  simp only [feasibleConfigFinset_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, isFeasibleConfig_iff]
  exact ⟨fun h ↦ h.2, fun hk ↦ ⟨fun m ↦ IsFeasibleConfig.le_users hk m, hk⟩⟩

/-- Whenever $K \le M N$, an optimal channel occupancy configuration $k^*$ exists. -/
theorem exists_isOptimalConfig {M N K : ℕ} (μ : Fin M → ℕ → ℝ) (hK : K ≤ M * N) :
    ∃ kStar : Fin M → ℕ, IsOptimalConfig K μ kStar := by
  rcases exists_isFeasibleConfig hK with ⟨k₀, hk₀⟩
  have hne : (feasibleConfigFinset M K).Nonempty :=
    ⟨k₀, mem_feasibleConfigFinset_iff.mpr hk₀⟩
  rcases Finset.exists_max_image (feasibleConfigFinset M K) (systemReward μ) hne with
    ⟨kStar, hkStarMem, hkStarMax⟩
  refine ⟨kStar, mem_feasibleConfigFinset_iff.mp hkStarMem, ?_⟩
  intro k hk
  exact hkStarMax k (mem_feasibleConfigFinset_iff.mpr hk)

/-- The normalized system reward gap $\Delta = \frac{J_1 - J_2}{2 M N}$ between the optimal system
reward $J_1$ and the second-highest system reward $J_2$. -/
noncomputable def rewardGapDelta (M N : ℕ) (J1 J2 : ℝ) : ℝ :=
  (J1 - J2) / (2 * (M : ℝ) * (N : ℝ))

lemma rewardGapDelta_def (M N : ℕ) (J1 J2 : ℝ) :
    rewardGapDelta M N J1 J2 = (J1 - J2) / (2 * (M : ℝ) * (N : ℝ)) := by
  rfl

/-- Whenever $M > 0$, $N > 0$, and $J_2 < J_1$, the normalized reward gap $\Delta$ is strictly
positive. -/
lemma rewardGapDelta_pos {M N : ℕ} {J1 J2 : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hJ : J2 < J1) :
    0 < rewardGapDelta M N J1 J2 := by
  rw [rewardGapDelta_def]
  have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact div_pos (sub_pos.mpr hJ) (by positivity)

/-- Under channel mean reward bounds with $0 \le J_2$ and $J_1 \le K \le M N$, the normalized
reward gap satisfies $\Delta \le 1 / 2$. -/
lemma rewardGapDelta_le_half {M N K : ℕ} {J1 J2 : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hK : K ≤ M * N)
    (hJ1 : J1 ≤ (K : ℝ)) (hJ2 : 0 ≤ J2) :
    rewardGapDelta M N J1 J2 ≤ 1 / 2 := by
  rw [rewardGapDelta_def]
  have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hK' : (K : ℝ) ≤ (M : ℝ) * (N : ℝ) := by exact_mod_cast hK
  have hnum : J1 - J2 ≤ (M : ℝ) * (N : ℝ) := by linarith
  have hden : (0 : ℝ) < 2 * (M : ℝ) * (N : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  linarith

/-! ### Expected System Regret and Stochastic Regret -/

/-- Expected system regret over horizon $T$ for an action profile sequence
$a : \mathbb{N} \to \mathrm{Fin}\,K \to \mathrm{Fin}\,M$ relative to a reference optimal
configuration $k^*$. -/
def expectedSystemRegret {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ)
    (T : ℕ) (a : ℕ → Fin K → Fin M) : ℝ :=
  (T : ℝ) * systemReward μ kStar -
    ∑ t ∈ Finset.range T, ∑ j : Fin K, μ (a t j) (channelOccupancy (a t) (a t j))

lemma expectedSystemRegret_def {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ)
    (T : ℕ) (a : ℕ → Fin K → Fin M) :
    expectedSystemRegret μ kStar T a =
      (T : ℝ) * systemReward μ kStar -
        ∑ t ∈ Finset.range T, ∑ j : Fin K, μ (a t j) (channelOccupancy (a t) (a t j)) := by
  rfl

@[simp]
lemma expectedSystemRegret_zero {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ)
    (a : ℕ → Fin K → Fin M) :
    expectedSystemRegret μ kStar 0 a = 0 := by
  simp [expectedSystemRegret_def]

/-- Decomposition of expected system regret as the sum over slots $t < T$ of the per-slot system
reward gap. -/
theorem expectedSystemRegret_eq_sum_sub {K M : ℕ} (μ : Fin M → ℕ → ℝ)
    (kStar : Fin M → ℕ) (T : ℕ) (a : ℕ → Fin K → Fin M) :
    expectedSystemRegret μ kStar T a =
      ∑ t ∈ Finset.range T,
        (systemReward μ kStar - systemReward μ (channelOccupancy (a t))) := by
  rw [expectedSystemRegret_def, Finset.sum_sub_distrib]
  congr 1
  · simp [nsmul_eq_mul]
  · exact Finset.sum_congr rfl (fun t _ ↦ sum_user_mean_reward_eq_systemReward μ (a t))

/-- Relative to an optimal configuration $k^*$, expected system regret is non-negative for every
action profile sequence $a$. -/
theorem expectedSystemRegret_nonneg {K M : ℕ} {μ : Fin M → ℕ → ℝ}
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (T : ℕ) (a : ℕ → Fin K → Fin M) :
    0 ≤ expectedSystemRegret μ kStar T a := by
  rw [expectedSystemRegret_eq_sum_sub]
  exact Finset.sum_nonneg (fun t _ ↦
    sub_nonneg.mpr (hkStar.systemReward_le (isFeasibleConfig_channelOccupancy (a t))))

/-- Under channel mean reward bounds and an optimal configuration $k^*$, expected system regret over
any $T$ slots is at most $T K$. -/
theorem expectedSystemRegret_le_mul_users {K M N : ℕ} {μ : Fin M → ℕ → ℝ}
    (hμ : IsChannelMeanReward N μ) {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (T : ℕ) (a : ℕ → Fin K → Fin M) :
    expectedSystemRegret μ kStar T a ≤ (T : ℝ) * (K : ℝ) := by
  rw [expectedSystemRegret_def]
  have hsum_nonneg :
      0 ≤ ∑ t ∈ Finset.range T, ∑ j : Fin K, μ (a t j) (channelOccupancy (a t) (a t j)) :=
    Finset.sum_nonneg (fun t _ ↦ Finset.sum_nonneg (fun j _ ↦
      hμ.nonneg (a t j) (channelOccupancy (a t) (a t j))))
  have hkStar_le : systemReward μ kStar ≤ (K : ℝ) := systemReward_le_users hμ hkStar.1
  have hT_mul : (T : ℝ) * systemReward μ kStar ≤ (T : ℝ) * (K : ℝ) :=
    mul_le_mul_of_nonneg_left hkStar_le (Nat.cast_nonneg T)
  linarith

/-- Measure-theoretic expected system regret on a probability/measure space $(\Omega, P)$ over an
arbitrary finite set of time slots $S \subset \mathbb{N}$:
$$|S| \sum_{m=1}^M k^*(m)\mu(m, k^*(m)) -
  \sum_{t \in S} \sum_{j=1}^K \int_\Omega r_{t,j}(\omega)\,dP(\omega).$$ -/
noncomputable def stochasticIntervalRegret {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) (S : Finset ℕ)
    (r : ℕ → Fin K → Ω → ℝ) : ℝ :=
  (S.card : ℝ) * systemReward μ kStar -
    ∑ t ∈ S, ∑ j : Fin K, ∫ ω, r t j ω ∂P

lemma stochasticIntervalRegret_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) (S : Finset ℕ)
    (r : ℕ → Fin K → Ω → ℝ) :
    stochasticIntervalRegret P μ kStar S r =
      (S.card : ℝ) * systemReward μ kStar -
        ∑ t ∈ S, ∑ j : Fin K, ∫ ω, r t j ω ∂P := by
  rfl

@[simp]
lemma stochasticIntervalRegret_empty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ)
    (r : ℕ → Fin K → Ω → ℝ) :
    stochasticIntervalRegret P μ kStar ∅ r = 0 := by
  simp [stochasticIntervalRegret_def]

lemma stochasticIntervalRegret_eq_sum_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) (S : Finset ℕ)
    (r : ℕ → Fin K → Ω → ℝ) :
    stochasticIntervalRegret P μ kStar S r =
      ∑ t ∈ S, (systemReward μ kStar - ∑ j : Fin K, ∫ ω, r t j ω ∂P) := by
  rw [stochasticIntervalRegret_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

lemma stochasticIntervalRegret_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) {S₁ S₂ : Finset ℕ}
    (hDisj : Disjoint S₁ S₂) (r : ℕ → Fin K → Ω → ℝ) :
    stochasticIntervalRegret P μ kStar (S₁ ∪ S₂) r =
      stochasticIntervalRegret P μ kStar S₁ r + stochasticIntervalRegret P μ kStar S₂ r := by
  simp only [stochasticIntervalRegret_def, Finset.card_union_of_disjoint hDisj,
    Nat.cast_add, Finset.sum_union hDisj]
  ring

lemma stochasticIntervalRegret_biUnion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) {ι : Type*}
    (I : Finset ι) (S : ι → Finset ℕ)
    (hDisj : (I : Set ι).PairwiseDisjoint S) (r : ℕ → Fin K → Ω → ℝ) :
    stochasticIntervalRegret P μ kStar (I.biUnion S) r =
      ∑ i ∈ I, stochasticIntervalRegret P μ kStar (S i) r := by
  simp only [stochasticIntervalRegret_def, Finset.card_biUnion hDisj, Nat.cast_sum,
    Finset.sum_biUnion hDisj, Finset.sum_mul, Finset.sum_sub_distrib]

/-- Under channel mean reward bounds and non-negative expected rewards, the stochastic expected
regret on any slot set $S$ is at most $|S| \cdot K$. -/
theorem stochasticIntervalRegret_le_card_mul_users {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {K M N : ℕ} {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar) (S : Finset ℕ)
    (r : ℕ → Fin K → Ω → ℝ)
    (hr_nonneg : ∀ t ∈ S, ∀ j : Fin K, 0 ≤ ∫ ω, r t j ω ∂P) :
    stochasticIntervalRegret P μ kStar S r ≤ (S.card : ℝ) * (K : ℝ) := by
  rw [stochasticIntervalRegret_def]
  have hsum_nonneg : 0 ≤ ∑ t ∈ S, ∑ j : Fin K, ∫ ω, r t j ω ∂P :=
    Finset.sum_nonneg (fun t ht ↦ Finset.sum_nonneg (fun j _ ↦ hr_nonneg t ht j))
  have hkStar_le : systemReward μ kStar ≤ (K : ℝ) := systemReward_le_users hμ hkStar.1
  have hmul : (S.card : ℝ) * systemReward μ kStar ≤ (S.card : ℝ) * (K : ℝ) :=
    mul_le_mul_of_nonneg_left hkStar_le (Nat.cast_nonneg _)
  linarith

/-- Measure-theoretic expected system regret on $(\Omega, P)$ over horizon $T$:
$$T \sum_{m=1}^M k^*(m)\mu(m, k^*(m)) -
  \sum_{t=0}^{T-1} \sum_{j=1}^K \int_\Omega r_{t,j}(\omega)\,dP(\omega).$$ -/
noncomputable def stochasticExpectedRegret {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) (T : ℕ)
    (r : ℕ → Fin K → Ω → ℝ) : ℝ :=
  stochasticIntervalRegret P μ kStar (Finset.range T) r

lemma stochasticExpectedRegret_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) (T : ℕ)
    (r : ℕ → Fin K → Ω → ℝ) :
    stochasticExpectedRegret P μ kStar T r =
      (T : ℝ) * systemReward μ kStar -
        ∑ t ∈ Finset.range T, ∑ j : Fin K, ∫ ω, r t j ω ∂P := by
  simp [stochasticExpectedRegret, stochasticIntervalRegret_def]

@[simp]
lemma stochasticExpectedRegret_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ)
    (r : ℕ → Fin K → Ω → ℝ) :
    stochasticExpectedRegret P μ kStar 0 r = 0 := by
  simp [stochasticExpectedRegret]

/-- When the expected instantaneous reward of each user $j$ at slot $t < T$ equals the mean reward
$\mu(a_{t,j}, k_t(a_{t,j}))$, `stochasticExpectedRegret` coincides with `expectedSystemRegret`. -/
theorem stochasticExpectedRegret_eq_expectedSystemRegret_of_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K M : ℕ} (μ : Fin M → ℕ → ℝ) (kStar : Fin M → ℕ) (T : ℕ)
    (a : ℕ → Fin K → Fin M) (r : ℕ → Fin K → Ω → ℝ)
    (hMean : ∀ t ∈ Finset.range T, ∀ j : Fin K,
      (∫ ω, r t j ω ∂P) = μ (a t j) (channelOccupancy (a t) (a t j))) :
    stochasticExpectedRegret P μ kStar T r = expectedSystemRegret μ kStar T a := by
  rw [stochasticExpectedRegret_def, expectedSystemRegret_def]
  congr 1
  exact Finset.sum_congr rfl (fun t ht ↦ Finset.sum_congr rfl (fun j _ ↦ hMean t ht j))

/-- Number of samples $T_0 = \frac{1}{2\Delta^2}$ collected per group, channel, and occupancy level
during the estimation phase. -/
noncomputable def estimationSampleSize (Δ : ℝ) : ℝ :=
  1 / (2 * Δ ^ 2)

lemma estimationSampleSize_def (Δ : ℝ) :
    estimationSampleSize Δ = 1 / (2 * Δ ^ 2) := by
  rfl

lemma estimationSampleSize_nonneg (Δ : ℝ) :
    0 ≤ estimationSampleSize Δ := by
  rw [estimationSampleSize_def]
  positivity

lemma estimationSampleSize_pos {Δ : ℝ} (hΔ : Δ ≠ 0) :
    0 < estimationSampleSize Δ := by
  rw [estimationSampleSize_def]
  have hsq : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  positivity

end Papers.arxiv_2101_04388
