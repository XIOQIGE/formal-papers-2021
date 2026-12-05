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

public import Papers.arxiv_2101_04388.DecentralizedPolicy
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Round-Robin Channel Allocation and Tie-Breaking Analysis

This module formalizes user-ID-ordered channel action profiles, cyclic round-robin fairness shifts
every $T_x$ time slots, occupancy invariance, zero allocation-phase expected regret under agreed
optimal configurations, and a non-unique optimal configuration collision witness for Sections II
and III of Meghana Bande, Akshayaa Magesh, and Venugopal V. Veeravalli, *Dynamic Spectrum Access
using Stochastic Multi-User Bandits* (`arXiv:2101.04388v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».orderedActionProfile`,
  `Papers.«arxiv-2101.04388».channelOccupancy_orderedActionProfile`, and
  `Papers.«arxiv-2101.04388».exists_actionProfile_channelOccupancy_eq`: canonical user-ID-ordered
  action profile realizing any occupancy vector $k : \mathrm{Fin}\,M \to \mathbb{N}$ with
  $\sum_{m=1}^M k(m) = K$.
* `Papers.«arxiv-2101.04388».roundRobinShift`,
  `Papers.«arxiv-2101.04388».roundRobinShift_bijective`,
  `Papers.«arxiv-2101.04388».roundRobinProfile`,
  `Papers.«arxiv-2101.04388».roundRobinProfileStride`,
  `Papers.«arxiv-2101.04388».channelOccupancy_roundRobinProfile`,
  `Papers.«arxiv-2101.04388».channelOccupancy_roundRobinProfileStride`, and
  `Papers.«arxiv-2101.04388».roundRobinShift_disjoint_initialBlock`: cyclic user-ID shift every
  $T_x$ slots, general stride round-robin schedule, occupancy invariance, and block separation.
* `Papers.«arxiv-2101.04388».HasBoundedChannelRun`,
  `Papers.«arxiv-2101.04388».HasChannelReleaseGap`,
  `Papers.«arxiv-2101.04388».hasBoundedChannelRun_roundRobinProfileStride_half`,
  `Papers.«arxiv-2101.04388».hasChannelReleaseGap_roundRobinProfileStride_half`,
  `Papers.«arxiv-2101.04388».roundRobinProfile_unitShift_not_hasBoundedChannelRun`, and
  `Papers.«arxiv-2101.04388».mul_two_le_of_fair_schedule`: formal Section II round-robin fairness
  conditions ($\le T_x$ consecutive slots and $\ge T_x$ release gap), necessity and sufficiency of
  $2 k(m) \le K$ via stride $s = \lfloor K / 2 \rfloor$, and failure of naive $+1$ unit shift when
  some channel has occupancy $k(m) \ge 2$.
* `Papers.«arxiv-2101.04388».expectedSystemRegret_roundRobinProfile_eq_zero` and
  `Papers.«arxiv-2101.04388».expectedSystemRegret_roundRobinProfileStride_eq_zero`: zero expected
  system regret during round-robin allocation on any optimal configuration.
* `Papers.«arxiv-2101.04388».nonunique_optimal_collision_example`: concrete $2$-user, $4$-channel,
  capacity-$2$ system where $\Delta$-accurate user estimates have distinct strict maximizers that
  collide under user-ID ordering when $\mu$ admits multiple optimal configurations.

## Source correspondence

* Section II (`ref.tex`, `\label{sec:sysmod}`, lines 100–101) and Section III (`ref.tex`,
  `\label{sec:alg}`, lines 112–115 and Algorithm 3 `\label{sto:alloc}`, `\label{alg:permute}`,
  lines 140–150).

## Formalization notes

* In Section II (`ref.tex`, line 100) and Algorithm 3 (`ref.tex`, lines 114 and 146), round-robin
  switching every $T_x$ slots ensures no user remains on a channel for more than $T_x$ consecutive
  slots under $2 k(m) \le K$ when shifting by stride $s = \lfloor K / 2 \rfloor$ (more generally,
  any $s$ with $k(m) \le s \le K - k(m)$), whereas a naive $+1$ cyclic shift fails the $\le T_x$
  consecutive-slot condition whenever some channel has occupancy $k(m) \ge 2$
  (`roundRobinProfile_unitShift_not_hasBoundedChannelRun`). Conversely, any occupancy-preserving
  schedule satisfying both bounded consecutive runs ($\le T_x$) and release separation ($\ge T_x$)
  necessarily satisfies $2 k(m) \le K$ (`mul_two_le_of_fair_schedule`).
* In Section III (`ref.tex`, lines 112–114), when $\mu$ admits multiple optimal configurations,
  independent $\Delta$-accurate user estimates $\hat{\mu}_0, \hat{\mu}_1$ can have distinct strict
  maximizers that collide under user-ID ordering (`nonunique_optimal_collision_example`), whereas
  uniqueness of $\mathbf{k}^*$ (`eq_kStar_of_unique_optimal_le_delta`) or a shared optimal
  configuration (`expectedSystemRegret_roundRobinProfile_eq_zero`) ensures zero allocation regret.
-/

public section

namespace Papers.arxiv_2101_04388

/-! ### User-ID-Ordered Channel Action Profiles -/

/-- Canonical user-ID-ordered action profile assigning the first $k(0)$ users to channel $0$, the
next $k(1)$ users to channel $1$, and so forth, for any occupancy vector $k : \mathrm{Fin}\,M \to
\mathbb{N}$ with $\sum_{m=1}^M k(m) = K$. -/
def orderedActionProfile :
    ∀ {M K : ℕ} (k : Fin M → ℕ), ∑ m : Fin M, k m = K → Fin K → Fin M
  | 0, _, _, hk, j => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hk
    exact Fin.elim0 (hk ▸ j)
  | M + 1, K, k, hk, j =>
    if hj : j.1 < k 0 then 0
    else
      have hsum : ∑ i : Fin M, k i.succ = K - k 0 := by
        rw [Fin.sum_univ_succ] at hk
        omega
      (orderedActionProfile (fun i : Fin M ↦ k i.succ) hsum
        ⟨j.1 - k 0, by omega⟩).succ

/-- The canonical ordered action profile `orderedActionProfile k hk` has channel occupancy vector
equal to `k`. -/
@[simp]
theorem channelOccupancy_orderedActionProfile :
    ∀ {M K : ℕ} (k : Fin M → ℕ) (hk : ∑ m : Fin M, k m = K),
      channelOccupancy (orderedActionProfile k hk) = k
  | 0, _, _, _ => by
    ext m
    exact Fin.elim0 m
  | M + 1, K, k, hk => by
    have hk' : k 0 + ∑ i : Fin M, k i.succ = K := by rwa [← Fin.sum_univ_succ]
    have hsum : ∑ i : Fin M, k i.succ = K - k 0 := by omega
    have ih := channelOccupancy_orderedActionProfile (fun i : Fin M ↦ k i.succ) hsum
    ext m
    refine Fin.cases ?_ ?_ m
    · rw [channelOccupancy_def]
      have hfilter :
          Finset.univ.filter (fun j : Fin K ↦ orderedActionProfile k hk j = 0) =
            Finset.univ.filter (fun j : Fin K ↦ j.1 < k 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, orderedActionProfile]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false (Fin.succ_ne_zero _) h
      rw [hfilter]
      have hbij :
          (Finset.univ.filter (fun j : Fin K ↦ j.1 < k 0)).card = (Finset.range (k 0)).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ hval
          exact Fin.ext hval
        · intro n hn
          rw [Finset.mem_range] at hn
          exact ⟨⟨n, by omega⟩, by simp [hn], rfl⟩
      rw [hbij, Finset.card_range]
    · intro i
      have hi : channelOccupancy (orderedActionProfile (fun j : Fin M ↦ k j.succ) hsum) i =
          k i.succ := congr_fun ih i
      rw [← hi, channelOccupancy_def, channelOccupancy_def]
      refine Finset.card_bij
        (fun j hj ↦ ⟨j.1 - k 0, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, orderedActionProfile] at hj
          split_ifs at hj with h
          · exact False.elim (Fin.succ_ne_zero i hj.symm)
          · omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, orderedActionProfile] at hj ⊢
        split_ifs at hj with h
        · exact False.elim (Fin.succ_ne_zero i hj.symm)
        · exact Fin.succ_injective _ hj
      · intro j₁ hj₁ j₂ hj₂ hEq
        simp only [Fin.mk.injEq] at hEq
        have h1 : ¬j₁.1 < k 0 := by
          intro h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, orderedActionProfile] at hj₁
          split_ifs at hj₁
          · exact Fin.succ_ne_zero i hj₁.symm
          · contradiction
        have h2 : ¬j₂.1 < k 0 := by
          intro h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, orderedActionProfile] at hj₂
          split_ifs at hj₂
          · exact Fin.succ_ne_zero i hj₂.symm
          · contradiction
        ext; omega
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        refine ⟨⟨k 0 + j'.1, by omega⟩, ?_, ?_⟩
        · have hnot : ¬(k 0 + j'.1 < k 0) := by omega
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, orderedActionProfile]
          split_ifs
          · contradiction
          · rw [← hj']; congr 2; ext; simp
        · ext; simp

/-- Every channel occupancy vector $k : \mathrm{Fin}\,M \to \mathbb{N}$ satisfying
$\sum_{m=1}^M k(m) = K$ is realized as the channel occupancy vector of an explicit user action
profile $a : \mathrm{Fin}\,K \to \mathrm{Fin}\,M$. -/
theorem exists_actionProfile_channelOccupancy_eq {K M : ℕ} (k : Fin M → ℕ)
    (hk : ∑ m : Fin M, k m = K) :
    ∃ a : Fin K → Fin M, channelOccupancy a = k :=
  ⟨orderedActionProfile k hk, channelOccupancy_orderedActionProfile k hk⟩

/-! ### Round-Robin Channel Switching and Fairness -/

/-- Cyclic shift of user IDs $j \in \mathrm{Fin}\,K$ by $s$ steps modulo $K$, used to rotate user
channel assignments in round-robin fashion. -/
def roundRobinShift {K : ℕ} (s : ℕ) (j : Fin K) : Fin K :=
  ⟨(j.1 + s) % K, Nat.mod_lt _ j.pos⟩

lemma roundRobinShift_def {K : ℕ} (s : ℕ) (j : Fin K) :
    roundRobinShift s j = ⟨(j.1 + s) % K, Nat.mod_lt _ j.pos⟩ := by rfl

@[simp]
lemma roundRobinShift_val {K : ℕ} (s : ℕ) (j : Fin K) :
    (roundRobinShift s j).1 = (j.1 + s) % K := by rfl

@[simp]
lemma roundRobinShift_zero {K : ℕ} (j : Fin K) :
    roundRobinShift 0 j = j := by
  ext; simp [Nat.mod_eq_of_lt j.isLt]

lemma roundRobinShift_add {K : ℕ} (s₁ s₂ : ℕ) (j : Fin K) :
    roundRobinShift s₂ (roundRobinShift s₁ j) = roundRobinShift (s₁ + s₂) j := by
  ext; simp [Nat.add_assoc]

/-- The cyclic round-robin shift by $s$ positions is a bijection on $\mathrm{Fin}\,K$. -/
theorem roundRobinShift_bijective {K : ℕ} (s : ℕ) :
    Function.Bijective (roundRobinShift (K := K) s) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨roundRobinShift (K - s % K), ?_, ?_⟩
  · intro j
    have hs : s % K < K := Nat.mod_lt s j.pos
    ext; simp only [roundRobinShift_val, Nat.mod_add_mod]
    have hmod : (j.1 + s + (K - s % K)) % K = (j.1 + (s % K + (K - s % K))) % K := by
      calc
        (j.1 + s + (K - s % K)) % K
            = ((j.1 + s) % K + (K - s % K) % K) % K := by rw [← Nat.add_mod]
        _ = ((j.1 % K + s % K) % K + (K - s % K) % K) % K := by rw [← Nat.add_mod j.1 s]
        _ = (j.1 + s % K + (K - s % K)) % K := by
            rw [Nat.add_mod (j.1 + s % K) (K - s % K), Nat.add_mod j.1 (s % K),
              Nat.mod_mod_of_dvd _ (dvd_refl K)]
        _ = (j.1 + (s % K + (K - s % K))) % K := by rw [Nat.add_assoc]
    rw [hmod, Nat.add_sub_of_le (Nat.le_of_lt hs), Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  · intro j
    have hs : s % K < K := Nat.mod_lt s j.pos
    ext; simp only [roundRobinShift_val, Nat.mod_add_mod]
    have hmod : (j.1 + (K - s % K) + s) % K = (j.1 + ((K - s % K) + s % K)) % K := by
      calc
        (j.1 + (K - s % K) + s) % K
            = ((j.1 + (K - s % K)) % K + s % K) % K := by rw [← Nat.add_mod]
        _ = (j.1 + (K - s % K) + s % K) % K := by
            rw [Nat.add_mod (j.1 + (K - s % K)) (s % K), Nat.mod_mod_of_dvd _ (dvd_refl K)]
        _ = (j.1 + ((K - s % K) + s % K)) % K := by rw [Nat.add_assoc]
    rw [hmod, Nat.sub_add_cancel (Nat.le_of_lt hs), Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Round-robin action profile at time slot $t$ with switching period $T_x$, formed by shifting the
base allocation profile $a : \mathrm{Fin}\,K \to \mathrm{Fin}\,M$ by $t / T_x$ steps. -/
def roundRobinProfile {K M : ℕ} (a : Fin K → Fin M) (Tx t : ℕ) (j : Fin K) : Fin M :=
  a (roundRobinShift (t / Tx) j)

lemma roundRobinProfile_def {K M : ℕ} (a : Fin K → Fin M) (Tx t : ℕ) (j : Fin K) :
    roundRobinProfile a Tx t j = a (roundRobinShift (t / Tx) j) := by rfl

/-- Round-robin channel switching preserves the channel occupancy vector at every time slot $t$. -/
@[simp]
theorem channelOccupancy_roundRobinProfile {K M : ℕ} (a : Fin K → Fin M) (Tx t : ℕ) :
    channelOccupancy (roundRobinProfile a Tx t) = channelOccupancy a := by
  ext m
  rw [channelOccupancy_def, channelOccupancy_def]
  have hbij := roundRobinShift_bijective (K := K) (t / Tx)
  refine Finset.card_bij (fun j _ ↦ roundRobinShift (t / Tx) j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, by simpa [roundRobinProfile_def] using hj.2⟩
  · intro j₁ _ j₂ _ hEq; exact hbij.injective hEq
  · intro j' hj'
    rcases hbij.surjective j' with ⟨j, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [Finset.mem_filter] at hj' ⊢
    exact ⟨Finset.mem_univ _, by simpa [roundRobinProfile_def] using hj'.2⟩

/-- Fairness block-separation property: if a channel is occupied by a block of $k$ consecutive user
IDs $\{0, \dots, k - 1\}$ with $2 k \le K$, then shifting user IDs by $k$ moves every user in that
block outside $\{0, \dots, k - 1\}$. -/
theorem roundRobinShift_disjoint_initialBlock {K k : ℕ} (h2k : 2 * k ≤ K)
    (j : Fin K) (hj : j.1 < k) :
    ¬(roundRobinShift k j).1 < k := by
  simp only [roundRobinShift_val]
  rw [Nat.mod_eq_of_lt (show j.1 + k < K by omega)]
  omega

/-- When all users share a common estimated optimal configuration $\hat{k}$ that is optimal for
$\mu$ and follow the round-robin allocation profile induced by an action profile $a_0$ with
$\mathrm{channelOccupancy}\,a_0 = \hat{k}$, the system incurs zero expected regret throughout the
allocation phase. -/
theorem expectedSystemRegret_roundRobinProfile_eq_zero {K M : ℕ}
    {μ : Fin M → ℕ → ℝ} {kStar kHat : Fin M → ℕ}
    (hkStar : IsOptimalConfig K μ kStar) (hkHat : IsOptimalConfig K μ kHat)
    (a0 : Fin K → Fin M) (ha0 : channelOccupancy a0 = kHat) (Tx T : ℕ) :
    expectedSystemRegret μ kStar T (fun t ↦ roundRobinProfile a0 Tx t) = 0 := by
  rw [expectedSystemRegret_eq_sum_sub]
  refine Finset.sum_eq_zero (fun t _ ↦ ?_)
  rw [channelOccupancy_roundRobinProfile, ha0, hkHat.systemReward_eq hkStar, sub_self]

/-- General block-stride round-robin action profile at time slot $t$ with switching period $T_x$
and cyclic shift stride $s$, formed by shifting the base allocation profile
$a : \mathrm{Fin}\,K \to \mathrm{Fin}\,M$ by $(t / T_x) \cdot s$ positions modulo $K$. Taking
$s = \lfloor K / 2 \rfloor$ guarantees channel release separation whenever $2 k(m) \le K$ for all
channels $m$. -/
def roundRobinProfileStride {K M : ℕ} (a : Fin K → Fin M) (s Tx t : ℕ) (j : Fin K) : Fin M :=
  a (roundRobinShift ((t / Tx) * s) j)

lemma roundRobinProfileStride_def {K M : ℕ} (a : Fin K → Fin M) (s Tx t : ℕ) (j : Fin K) :
    roundRobinProfileStride a s Tx t j = a (roundRobinShift ((t / Tx) * s) j) := by rfl

lemma roundRobinProfile_eq_stride_one {K M : ℕ} (a : Fin K → Fin M) (Tx t : ℕ) :
    roundRobinProfile a Tx t = roundRobinProfileStride a 1 Tx t := by
  ext j; simp [roundRobinProfile_def, roundRobinProfileStride_def]

/-- Stride round-robin channel switching preserves the channel occupancy vector at every time
slot $t$. -/
@[simp]
theorem channelOccupancy_roundRobinProfileStride {K M : ℕ} (a : Fin K → Fin M) (s Tx t : ℕ) :
    channelOccupancy (roundRobinProfileStride a s Tx t) = channelOccupancy a := by
  ext m
  rw [channelOccupancy_def, channelOccupancy_def]
  have hbij := roundRobinShift_bijective (K := K) ((t / Tx) * s)
  refine Finset.card_bij (fun j _ ↦ roundRobinShift ((t / Tx) * s) j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, by simpa [roundRobinProfileStride_def] using hj.2⟩
  · intro j₁ _ j₂ _ hEq; exact hbij.injective hEq
  · intro j' hj'
    rcases hbij.surjective j' with ⟨j, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [Finset.mem_filter] at hj' ⊢
    exact ⟨Finset.mem_univ _, by simpa [roundRobinProfileStride_def] using hj'.2⟩

/-- When all users share a common optimal configuration $\hat{k}$ and follow the stride round-robin
allocation profile induced by an action profile $a_0$ with
$\mathrm{channelOccupancy}\,a_0 = \hat{k}$, the system incurs zero expected regret throughout the
allocation phase. -/
theorem expectedSystemRegret_roundRobinProfileStride_eq_zero {K M : ℕ}
    {μ : Fin M → ℕ → ℝ} {kStar kHat : Fin M → ℕ}
    (hkStar : IsOptimalConfig K μ kStar) (hkHat : IsOptimalConfig K μ kHat)
    (a0 : Fin K → Fin M) (ha0 : channelOccupancy a0 = kHat) (s Tx T : ℕ) :
    expectedSystemRegret μ kStar T (fun t ↦ roundRobinProfileStride a0 s Tx t) = 0 := by
  rw [expectedSystemRegret_eq_sum_sub]
  refine Finset.sum_eq_zero (fun t _ ↦ ?_)
  rw [channelOccupancy_roundRobinProfileStride, ha0, hkHat.systemReward_eq hkStar, sub_self]

/-- Section II bounded-run fairness predicate (`ref.tex`, line 100): no user occupies any single
channel for more than $T_x$ consecutive time slots (equivalently, every window of $T_x + 1$
consecutive slots contains at least one slot off channel $m$). -/
def HasBoundedChannelRun {K M : ℕ} (a : ℕ → Fin K → Fin M) (Tx : ℕ) : Prop :=
  ∀ (t₀ : ℕ) (j : Fin K) (m : Fin M), ∃ d < Tx + 1, a (t₀ + d) j ≠ m

lemma hasBoundedChannelRun_def {K M : ℕ} (a : ℕ → Fin K → Fin M) (Tx : ℕ) :
    HasBoundedChannelRun a Tx =
      (∀ (t₀ : ℕ) (j : Fin K) (m : Fin M), ∃ d < Tx + 1, a (t₀ + d) j ≠ m) := by rfl

@[simp]
lemma hasBoundedChannelRun_iff {K M : ℕ} (a : ℕ → Fin K → Fin M) (Tx : ℕ) :
    HasBoundedChannelRun a Tx ↔
      ∀ (t₀ : ℕ) (j : Fin K) (m : Fin M), ∃ d < Tx + 1, a (t₀ + d) j ≠ m := by rfl

/-- Section II release-separation fairness predicate: whenever user $j$ leaves channel $m$ at slot
$t$ (`a t j = m` and `a (t + 1) j ≠ m`), it stays off channel $m$ for at least $T_x$ consecutive
slots (`t + 1, ..., t + T_x`). -/
def HasChannelReleaseGap {K M : ℕ} (a : ℕ → Fin K → Fin M) (Tx : ℕ) : Prop :=
  ∀ (t : ℕ) (j : Fin K) (m : Fin M), a t j = m → a (t + 1) j ≠ m →
    ∀ d < Tx, a (t + 1 + d) j ≠ m

lemma hasChannelReleaseGap_def {K M : ℕ} (a : ℕ → Fin K → Fin M) (Tx : ℕ) :
    HasChannelReleaseGap a Tx =
      (∀ (t : ℕ) (j : Fin K) (m : Fin M), a t j = m → a (t + 1) j ≠ m →
        ∀ d < Tx, a (t + 1 + d) j ≠ m) := by rfl

@[simp]
lemma hasChannelReleaseGap_iff {K M : ℕ} (a : ℕ → Fin K → Fin M) (Tx : ℕ) :
    HasChannelReleaseGap a Tx ↔
      ∀ (t : ℕ) (j : Fin K) (m : Fin M), a t j = m → a (t + 1) j ≠ m →
        ∀ d < Tx, a (t + 1 + d) j ≠ m := by rfl

private def orderedPrefixSum : ∀ {M : ℕ}, (Fin M → ℕ) → Fin M → ℕ
  | 0, _, m => Fin.elim0 m
  | M + 1, k, m =>
    Fin.cases 0 (fun i ↦ k 0 + orderedPrefixSum (fun r : Fin M ↦ k r.succ) i) m

private lemma orderedActionProfile_eq_iff :
    ∀ {M K : ℕ} (k : Fin M → ℕ) (hk : ∑ m : Fin M, k m = K) (m : Fin M),
      orderedPrefixSum k m + k m ≤ K ∧
        ∀ j : Fin K, orderedActionProfile k hk j = m ↔
          orderedPrefixSum k m ≤ j.1 ∧ j.1 < orderedPrefixSum k m + k m
  | 0, _, _, _, m => Fin.elim0 m
  | M + 1, K, k, hk, m => by
    have hk' : k 0 + ∑ i : Fin M, k i.succ = K := by rwa [← Fin.sum_univ_succ]
    have hsum : ∑ i : Fin M, k i.succ = K - k 0 := by omega
    refine Fin.cases ?_ ?_ m
    · refine ⟨by simp [orderedPrefixSum]; omega, fun j ↦ ?_⟩
      simp only [orderedPrefixSum, Fin.cases_zero, zero_add, Nat.zero_le, true_and,
        orderedActionProfile]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (Fin.succ_ne_zero _) h
    · intro i
      rcases orderedActionProfile_eq_iff (fun r : Fin M ↦ k r.succ) hsum i with ⟨hhi, hiff⟩
      refine ⟨by simp only [orderedPrefixSum, Fin.cases_succ]; omega, fun j ↦ ?_⟩
      simp only [orderedPrefixSum, Fin.cases_succ, orderedActionProfile]
      split_ifs with hlt
      · constructor
        · intro hEq; exact False.elim (Fin.succ_ne_zero i hEq.symm)
        · intro hB; omega
      · have hsucc := hiff ⟨j.1 - k 0, by omega⟩
        dsimp only at hsucc
        constructor
        · intro hEq
          have hSub := hsucc.mp (Fin.succ_injective _ hEq)
          omega
        · intro hB
          exact congrArg Fin.succ (hsucc.mpr ⟨by omega, by omega⟩)

private lemma shift_not_mem_Ico {K lo k s : ℕ} (hks : k ≤ s)
    (hsk : s + k ≤ K) (j : Fin K) (hlo : lo ≤ j.1) (hj : j.1 < lo + k) :
    ¬(lo ≤ (roundRobinShift s j).1 ∧ (roundRobinShift s j).1 < lo + k) := by
  rw [roundRobinShift_val]
  by_cases hlt : j.1 + s < K
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hK_sub : (j.1 + s) % K = j.1 + s - K := by
      have h2K : j.1 + s < K + K := by have := j.2; omega
      have hsub : j.1 + s - K < K := by omega
      calc (j.1 + s) % K = (j.1 + s - K + K) % K := by congr 1; omega
        _ = (j.1 + s - K) % K := Nat.add_mod_right _ K
        _ = j.1 + s - K := Nat.mod_eq_of_lt hsub
    rw [hK_sub]
    omega

private lemma roundRobinProfileStride_succ_block_ne {K M : ℕ} {k : Fin M → ℕ}
    (hk : ∑ m : Fin M, k m = K) {s q : ℕ} {j : Fin K} {m : Fin M}
    (hks : k m ≤ s) (hsk : s + k m ≤ K)
    (hq : orderedActionProfile k hk (roundRobinShift (q * s) j) = m) :
    orderedActionProfile k hk (roundRobinShift ((q + 1) * s) j) ≠ m := by
  rcases orderedActionProfile_eq_iff k hk m with ⟨_, hiff⟩
  have hB := (hiff _).mp hq
  have hNot := shift_not_mem_Ico hks hsk (roundRobinShift (q * s) j) hB.1 hB.2
  rw [roundRobinShift_add, show q * s + s = (q + 1) * s by ring] at hNot
  exact fun hEq ↦ hNot ((hiff _).mp hEq)

/-- Block-stride round-robin scheduling on `orderedActionProfile k hk` satisfies the Section II
bounded-run fairness condition ($\le T_x$ consecutive slots on any channel) whenever $T_x > 0$
and $k(m) \le s \le K - k(m)$ for every channel $m$. -/
theorem hasBoundedChannelRun_roundRobinProfileStride {K M : ℕ} {k : Fin M → ℕ}
    (hk : ∑ m : Fin M, k m = K) {s Tx : ℕ} (hTx : 0 < Tx)
    (hs : ∀ m : Fin M, k m ≤ s ∧ s + k m ≤ K) :
    HasBoundedChannelRun (roundRobinProfileStride (orderedActionProfile k hk) s Tx) Tx := by
  intro t₀ j m
  by_cases hcur : roundRobinProfileStride (orderedActionProfile k hk) s Tx t₀ j = m
  · let d : ℕ := Tx - t₀ % Tx
    have hmod : t₀ % Tx < Tx := Nat.mod_lt t₀ hTx
    have hd_lt : d < Tx + 1 := by dsimp [d]; omega
    have hdiv_add : t₀ + d = (t₀ / Tx + 1) * Tx := by
      have hdiv := Nat.div_add_mod t₀ Tx
      dsimp [d]
      rw [Nat.add_one_mul, Nat.mul_comm (t₀ / Tx) Tx]
      omega
    refine ⟨d, hd_lt, ?_⟩
    rw [roundRobinProfileStride_def, hdiv_add, Nat.mul_div_cancel _ hTx]
    exact roundRobinProfileStride_succ_block_ne hk (hs m).1 (hs m).2
      (by simpa [roundRobinProfileStride_def] using hcur)
  · exact ⟨0, Nat.succ_pos Tx, by simpa using hcur⟩

/-- Block-stride round-robin scheduling satisfies the Section II release-separation fairness
condition ($\ge T_x$ slots off any channel upon leaving) for any base profile `a0` whenever
$T_x > 0$, since channel assignments only change at multiples of $T_x$. -/
theorem hasChannelReleaseGap_roundRobinProfileStride {K M : ℕ} (a0 : Fin K → Fin M)
    {s Tx : ℕ} (hTx : 0 < Tx) :
    HasChannelReleaseGap (roundRobinProfileStride a0 s Tx) Tx := by
  intro t j m ht ht1 d hd
  have hdiv_ne : t / Tx ≠ (t + 1) / Tx := by
    intro hEq
    apply ht1
    simpa [roundRobinProfileStride_def, hEq] using ht
  have hmod : (t + 1) % Tx = 0 := by
    have hdiv1 := Nat.div_add_mod t Tx
    have hdiv2 := Nat.div_add_mod (t + 1) Tx
    have hm1 := Nat.mod_lt t hTx
    have hm2 := Nat.mod_lt (t + 1) hTx
    have hle : t / Tx ≤ (t + 1) / Tx := Nat.div_le_div_right (Nat.le_succ t)
    have hq : t / Tx + 1 ≤ (t + 1) / Tx := lt_of_le_of_ne hle hdiv_ne
    have hmul : Tx * (t / Tx) + Tx ≤ Tx * ((t + 1) / Tx) := by
      rw [← Nat.mul_add_one]
      exact Nat.mul_le_mul_left Tx hq
    omega
  have hdiv_d : (t + 1 + d) / Tx = (t + 1) / Tx := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [hq, show Tx * q + d = d + Tx * q by ring,
      Nat.add_mul_div_left _ _ hTx, Nat.div_eq_of_lt hd, zero_add,
      Nat.mul_div_right _ hTx]
  simpa [roundRobinProfileStride_def, hdiv_d] using ht1

/-- With half-population stride $s = \lfloor K / 2 \rfloor$, `roundRobinProfileStride` guarantees
$\le T_x$ consecutive slots per channel whenever $T_x > 0$ and $2 k(m) \le K$ (`ref.tex`, line
100). -/
theorem hasBoundedChannelRun_roundRobinProfileStride_half {K M : ℕ} {k : Fin M → ℕ}
    (hk : ∑ m : Fin M, k m = K) {Tx : ℕ} (hTx : 0 < Tx) (hHalf : ∀ m : Fin M, 2 * k m ≤ K) :
    HasBoundedChannelRun (roundRobinProfileStride (orderedActionProfile k hk) (K / 2) Tx) Tx :=
  hasBoundedChannelRun_roundRobinProfileStride hk hTx (fun m ↦ by
    have := hHalf m
    exact ⟨by omega, by omega⟩)

/-- With half-population stride $s = \lfloor K / 2 \rfloor$, `roundRobinProfileStride` guarantees
$\ge T_x$ release separation whenever $T_x > 0$ (`ref.tex`, line 100). -/
theorem hasChannelReleaseGap_roundRobinProfileStride_half {K M : ℕ} {k : Fin M → ℕ}
    (hk : ∑ m : Fin M, k m = K) {Tx : ℕ} (hTx : 0 < Tx) :
    HasChannelReleaseGap (roundRobinProfileStride (orderedActionProfile k hk) (K / 2) Tx) Tx :=
  hasChannelReleaseGap_roundRobinProfileStride (orderedActionProfile k hk) hTx

/-- Unit-shift round-robin scheduling (`roundRobinProfile`, stride $s = 1$) satisfies
`HasBoundedChannelRun` whenever $T_x > 0$, $2 \le K$, and every channel has occupancy
$k(m) \le 1$. -/
theorem hasBoundedChannelRun_roundRobinProfile {K M : ℕ} {k : Fin M → ℕ}
    (hk : ∑ m : Fin M, k m = K) {Tx : ℕ} (hTx : 0 < Tx) (hK : 2 ≤ K)
    (hk1 : ∀ m : Fin M, k m ≤ 1) :
    HasBoundedChannelRun (roundRobinProfile (orderedActionProfile k hk) Tx) Tx := by
  have h := hasBoundedChannelRun_roundRobinProfileStride hk hTx (s := 1) (fun m ↦ by
    have := hk1 m; exact ⟨this, by omega⟩)
  intro t₀ j m
  rcases h t₀ j m with ⟨d, hd, hne⟩
  exact ⟨d, hd, by simpa [roundRobinProfile_eq_stride_one] using hne⟩

/-- Unit-shift round-robin scheduling (`roundRobinProfile`, stride $s = 1$) satisfies
`HasChannelReleaseGap` whenever $T_x > 0$ for any base profile `a0`. -/
theorem hasChannelReleaseGap_roundRobinProfile {K M : ℕ} (a0 : Fin K → Fin M)
    {Tx : ℕ} (hTx : 0 < Tx) :
    HasChannelReleaseGap (roundRobinProfile a0 Tx) Tx := by
  have h := hasChannelReleaseGap_roundRobinProfileStride a0 hTx (s := 1)
  intro t j m ht ht1 d hd
  simpa [roundRobinProfile_eq_stride_one] using h t j m (by
    simpa [roundRobinProfile_eq_stride_one] using ht) (by
    simpa [roundRobinProfile_eq_stride_one] using ht1) d hd

/-- **Failure of naive $+1$ unit shift when $k(m) \ge 2$**: even when $2 k(m) \le K$ holds ($K = 4$,
$M = 2$, $k = ![2, 2]$, $T_x = 1$), shifting by $+1$ per $T_x$ slots violates
`HasBoundedChannelRun`, whereas shifting by stride $s = \lfloor K / 2 \rfloor = 2$ satisfies both
`HasBoundedChannelRun` and `HasChannelReleaseGap`. -/
theorem roundRobinProfile_unitShift_not_hasBoundedChannelRun :
    ∃ (k : Fin 2 → ℕ) (hk : ∑ m : Fin 2, k m = 4),
      (∀ m : Fin 2, 2 * k m ≤ 4) ∧
        ¬HasBoundedChannelRun (roundRobinProfile (orderedActionProfile k hk) 1) 1 ∧
        HasBoundedChannelRun
          (roundRobinProfileStride (orderedActionProfile k hk) (4 / 2) 1) 1 ∧
        HasChannelReleaseGap
          (roundRobinProfileStride (orderedActionProfile k hk) (4 / 2) 1) 1 := by
  let k : Fin 2 → ℕ := ![2, 2]
  have hk : ∑ m : Fin 2, k m = 4 := by decide
  have hHalf : ∀ m : Fin 2, 2 * k m ≤ 4 := by intro m; fin_cases m <;> decide
  refine ⟨k, hk, hHalf, ?_,
    hasBoundedChannelRun_roundRobinProfileStride_half hk Nat.one_pos hHalf,
    hasChannelReleaseGap_roundRobinProfileStride_half hk Nat.one_pos⟩
  intro hBound
  rcases hBound 0 0 0 with ⟨d, hd, hne⟩
  interval_cases d
  · apply hne; rfl
  · apply hne; rfl

/-- **Necessity of $2 k(m) \le K$ (`ref.tex`, line 100)**: if any occupancy-preserving schedule
$a : \mathbb{N} \to \mathrm{Fin}\,K \to \mathrm{Fin}\,M$ satisfies both bounded consecutive
runs ($\le T_x$) and release separation ($\ge T_x$) with $T_x > 0$, then double-counting over any
window of $2 T_x$ slots forces $2 k(m) \le K$ for every channel $m$. -/
theorem mul_two_le_of_fair_schedule {K M Tx : ℕ} (hTx : 0 < Tx)
    {k : Fin M → ℕ} (a : ℕ → Fin K → Fin M)
    (hOcc : ∀ t, channelOccupancy (a t) = k)
    (hRun : HasBoundedChannelRun a Tx) (hGap : HasChannelReleaseGap a Tx) :
    ∀ m : Fin M, 2 * k m ≤ K := by
  intro m
  have hUserLe : ∀ j : Fin K,
      ((Finset.range (2 * Tx)).filter (fun t ↦ a t j = m)).card ≤ Tx := by
    intro j
    set S := (Finset.range (2 * Tx)).filter (fun t ↦ a t j = m)
    by_cases hSE : S = ∅
    · rw [hSE, Finset.card_empty]; exact Nat.zero_le Tx
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSE
      set t₁ := S.min' hS_ne
      have ht₁_mem : t₁ ∈ S := Finset.min'_mem S hS_ne
      have ht₁_lt : t₁ < 2 * Tx := Finset.mem_range.mp (Finset.mem_filter.mp ht₁_mem).1
      have ht₁_eq : a t₁ j = m := (Finset.mem_filter.mp ht₁_mem).2
      have ht₁_min : ∀ s ∈ S, t₁ ≤ s := fun s hs ↦ Finset.min'_le S s hs
      rcases hRun t₁ j m with ⟨d₀, hd₀, hd₀_ne⟩
      set D := (Finset.range (Tx + 1)).filter (fun d ↦ a (t₁ + d) j ≠ m)
      have hD_ne : D.Nonempty := ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd₀, hd₀_ne⟩⟩
      set d₁ := D.min' hD_ne
      have hd₁_mem : d₁ ∈ D := Finset.min'_mem D hD_ne
      have hd₁_le : d₁ ≤ Tx :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd₁_mem).1)
      have hd₁_ne : a (t₁ + d₁) j ≠ m := (Finset.mem_filter.mp hd₁_mem).2
      have hd₁_pos : 1 ≤ d₁ := by
        by_contra h0
        have hd0 : d₁ = 0 := by omega
        apply hd₁_ne
        simpa [hd0] using ht₁_eq
      have hPrev : a (t₁ + (d₁ - 1)) j = m := by
        by_contra hnot
        have hMem : d₁ - 1 ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hnot⟩
        have hLe := Finset.min'_le D (d₁ - 1) hMem
        omega
      have hGap_t₁ : ∀ e < Tx, a (t₁ + d₁ + e) j ≠ m := by
        intro e he
        have hEq1 : t₁ + (d₁ - 1) + 1 = t₁ + d₁ := by omega
        have hEq2 : t₁ + (d₁ - 1) + 1 + e = t₁ + d₁ + e := by omega
        rw [← hEq2]
        exact hGap (t₁ + (d₁ - 1)) j m hPrev (by simpa [hEq1] using hd₁_ne) e he
      by_cases hWin : t₁ + d₁ + Tx ≤ 2 * Tx
      · let G := Finset.Ico (t₁ + d₁) (t₁ + d₁ + Tx)
        have hG_sub : G ⊆ Finset.range (2 * Tx) := by
          intro x hx; rw [Finset.mem_Ico] at hx; exact Finset.mem_range.mpr (by omega)
        have hS_sub : S ⊆ Finset.range (2 * Tx) := Finset.filter_subset _ _
        have hDisj : Disjoint S G := by
          rw [Finset.disjoint_left]
          intro x hxS hxG
          rw [Finset.mem_Ico] at hxG
          have hx_eq : a x j = m := (Finset.mem_filter.mp hxS).2
          have hx_ne : a x j ≠ m := by
            have hEq : x = t₁ + d₁ + (x - (t₁ + d₁)) := by omega
            rw [hEq]
            exact hGap_t₁ (x - (t₁ + d₁)) (by omega)
          exact hx_ne hx_eq
        have hUnion := Finset.card_le_card (Finset.union_subset hS_sub hG_sub)
        rw [Finset.card_union_of_disjoint hDisj, Finset.card_range, Nat.card_Ico,
          Nat.add_sub_cancel_left] at hUnion
        omega
      · have hS_sub : S ⊆ Finset.Ico t₁ (t₁ + d₁) := by
          intro s hs
          rw [Finset.mem_Ico]
          have hs1 : t₁ ≤ s := ht₁_min s hs
          have hs_lt : s < 2 * Tx := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
          have hs_eq : a s j = m := (Finset.mem_filter.mp hs).2
          refine ⟨hs1, ?_⟩
          by_contra hge
          have hEq : s = t₁ + d₁ + (s - (t₁ + d₁)) := by omega
          have he : s - (t₁ + d₁) < Tx := by omega
          exact hGap_t₁ (s - (t₁ + d₁)) he (hEq ▸ hs_eq)
        have hCard := Finset.card_le_card hS_sub
        rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hCard
        exact hCard.trans hd₁_le
  have hCount : 2 * Tx * k m ≤ K * Tx := by
    have hLhs : ∑ t ∈ Finset.range (2 * Tx), ∑ j : Fin K, (if a t j = m then 1 else 0) =
        2 * Tx * k m := by
      calc ∑ t ∈ Finset.range (2 * Tx), ∑ j : Fin K, (if a t j = m then 1 else 0)
          = ∑ t ∈ Finset.range (2 * Tx), channelOccupancy (a t) m := by
              refine Finset.sum_congr rfl (fun t _ ↦ ?_)
              rw [channelOccupancy_def, Finset.card_filter]
        _ = ∑ _t ∈ Finset.range (2 * Tx), k m :=
              Finset.sum_congr rfl (fun t _ ↦ congr_fun (hOcc t) m)
        _ = 2 * Tx * k m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hRhs : ∑ j : Fin K, ∑ t ∈ Finset.range (2 * Tx), (if a t j = m then 1 else 0) ≤
        K * Tx := by
      calc ∑ j : Fin K, ∑ t ∈ Finset.range (2 * Tx), (if a t j = m then 1 else 0)
          = ∑ j : Fin K, ((Finset.range (2 * Tx)).filter (fun t ↦ a t j = m)).card := by
              refine Finset.sum_congr rfl (fun j _ ↦ ?_)
              rw [Finset.card_filter]
        _ ≤ ∑ _j : Fin K, Tx := Finset.sum_le_sum (fun j _ ↦ hUserLe j)
        _ = K * Tx := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_comm] at hLhs
    omega
  exact Nat.le_of_mul_le_mul_right (by nlinarith) hTx

/-! ### Non-Unique Optimal Configuration Collision Witness -/

private noncomputable def collisionMeanReward (_m : Fin 4) : ℕ → ℝ
  | 0 => 0 | 1 => 4 / 5 | 2 => 1 / 10 | _ + 3 => 0

private noncomputable def collisionEst (m₁ m₂ m : Fin 4) : ℕ → ℝ
  | 0 => 0 | 1 => if m = m₁ ∨ m = m₂ then 17 / 20 else 4 / 5 | 2 => 1 / 10 | _ + 3 => 0

private def pairConfig (m₁ m₂ m : Fin 4) : ℕ := if m = m₁ ∨ m = m₂ then 1 else 0

private lemma isChannelMeanReward_collisionMeanReward :
    IsChannelMeanReward 2 collisionMeanReward := by
  rw [isChannelMeanReward_iff]
  refine ⟨fun _ n ↦ ?_, fun _ n₁ n₂ hn₁ hle ↦ ?_, fun _ n hn ↦ ?_⟩
  · rcases n with _ | _ | _ | n <;> norm_num [collisionMeanReward]
  · rcases n₁ with _ | _ | _ | _ <;> rcases n₂ with _ | _ | _ | _ <;>
      first | omega | norm_num [collisionMeanReward]
  · rcases n with _ | _ | _ | n <;> first | omega | rfl

private lemma isFeasibleConfig_pairConfig {m₁ m₂ : Fin 4} (hm : m₁ ≠ m₂) :
    IsFeasibleConfig 2 (pairConfig m₁ m₂) := by
  rw [isFeasibleConfig_iff]; revert m₁ m₂ hm; decide

private lemma systemReward_collisionMeanReward_pairConfig {m₁ m₂ : Fin 4} (hm : m₁ ≠ m₂) :
    systemReward collisionMeanReward (pairConfig m₁ m₂) = 8 / 5 := by
  have hterm (m : Fin 4) :
      (pairConfig m₁ m₂ m : ℝ) * collisionMeanReward m (pairConfig m₁ m₂ m) =
        (4 / 5) * (pairConfig m₁ m₂ m : ℝ) := by
    by_cases h : m = m₁ ∨ m = m₂ <;> simp [pairConfig, collisionMeanReward, h]
  rw [systemReward_def, Finset.sum_congr rfl (fun m _ ↦ hterm m), ← Finset.mul_sum,
    (isFeasibleConfig_pairConfig hm).cast_sum_eq]
  norm_num

private lemma isOptimalConfig_collisionMeanReward_pairConfig {m₁ m₂ : Fin 4} (hm : m₁ ≠ m₂) :
    IsOptimalConfig 2 collisionMeanReward (pairConfig m₁ m₂) := by
  rw [isOptimalConfig_iff]
  refine ⟨isFeasibleConfig_pairConfig hm, fun k hk ↦ ?_⟩
  rw [systemReward_collisionMeanReward_pairConfig hm, systemReward_def]
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun m : Fin 4 ↦ (4 / 5) * (k m : ℝ))
    (fun m _ ↦ ?_)).trans_eq (by rw [← Finset.mul_sum, hk.cast_sum_eq]; norm_num)
  have := hk.le_users m; interval_cases k m <;> norm_num [collisionMeanReward]

private lemma systemReward_collisionMeanReward_le_fifth {k : Fin 4 → ℕ}
    (hk : IsFeasibleConfig 2 k) (hnot : ¬IsOptimalConfig 2 collisionMeanReward k) :
    systemReward collisionMeanReward k ≤ 1 / 5 := by
  have hex : ∃ m₀ : Fin 4, k m₀ = 2 := by
    by_contra hno; push Not at hno; apply hnot
    have hk_eq : systemReward collisionMeanReward k = 8 / 5 := by
      rw [systemReward_def, Finset.sum_congr rfl (g := fun m : Fin 4 ↦ (4 / 5) * (k m : ℝ))
        (fun m _ ↦ by
          have : k m ≤ 1 := by have := hk.le_users m; have := hno m; omega
          interval_cases k m <;> norm_num [collisionMeanReward]),
        ← Finset.mul_sum, hk.cast_sum_eq]
      norm_num
    rw [isOptimalConfig_iff]
    refine ⟨hk, fun k' hk' ↦ ?_⟩
    rw [hk_eq, ← systemReward_collisionMeanReward_pairConfig (by decide : (0 : Fin 4) ≠ 1)]
    exact (isOptimalConfig_collisionMeanReward_pairConfig (by decide)).systemReward_le hk'
  rcases hex with ⟨m₀, hm₀⟩
  rw [systemReward_def, Finset.sum_eq_single m₀]
  · rw [hm₀]; norm_num [collisionMeanReward]
  · intro m _ hm
    have hle := Finset.add_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ m₀) (Finset.mem_univ m) hm.symm
    have h0 : k m = 0 := by have := hk.sum_eq; omega
    simp [h0]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ m₀))

private lemma abs_collisionEst_sub_le (m₁ m₂ m : Fin 4) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    |collisionEst m₁ m₂ m n - collisionMeanReward m n| ≤
      rewardGapDelta 4 2 (systemReward collisionMeanReward (pairConfig 0 1)) (1 / 5) := by
  rw [systemReward_collisionMeanReward_pairConfig (by decide), rewardGapDelta_def]
  interval_cases n
  · simp only [collisionEst, collisionMeanReward]; split_ifs <;> norm_num
  · norm_num [collisionEst, collisionMeanReward]

private lemma isOptimalConfig_collisionEst_iff {m₁ m₂ : Fin 4} (hm : m₁ ≠ m₂) (k : Fin 4 → ℕ) :
    IsOptimalConfig 2 (collisionEst m₁ m₂) k ↔ k = pairConfig m₁ m₂ := by
  have hp_feas := isFeasibleConfig_pairConfig hm
  have hp_rew : systemReward (collisionEst m₁ m₂) (pairConfig m₁ m₂) = 17 / 10 := by
    rw [systemReward_def, Finset.sum_congr rfl
      (g := fun m : Fin 4 ↦ (17 / 20) * (pairConfig m₁ m₂ m : ℝ))
      (fun m _ ↦ by by_cases h : m = m₁ ∨ m = m₂ <;> simp [pairConfig, collisionEst, h]),
      ← Finset.mul_sum, hp_feas.cast_sum_eq]
    norm_num
  have hub_le {k' : Fin 4 → ℕ} (hk' : IsFeasibleConfig 2 k') (m : Fin 4) :
      (k' m : ℝ) * collisionEst m₁ m₂ m (k' m) ≤
        (4 / 5) * (k' m : ℝ) + (1 / 20) * (pairConfig m₁ m₂ m : ℝ) := by
    have := hk'.le_users m
    interval_cases k' m <;> simp only [collisionEst, pairConfig] <;> split_ifs <;> norm_num
  have hub_sum {k' : Fin 4 → ℕ} (hk' : IsFeasibleConfig 2 k') :
      ∑ m : Fin 4, ((4 / 5) * (k' m : ℝ) + (1 / 20) * (pairConfig m₁ m₂ m : ℝ)) = 17 / 10 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hk'.cast_sum_eq,
      hp_feas.cast_sum_eq]
    norm_num
  have hp_opt : IsOptimalConfig 2 (collisionEst m₁ m₂) (pairConfig m₁ m₂) := by
    rw [isOptimalConfig_iff]
    exact ⟨hp_feas, fun k' hk' ↦ by
      rw [hp_rew, ← hub_sum hk', systemReward_def]
      exact Finset.sum_le_sum (fun m _ ↦ hub_le hk' m)⟩
  refine ⟨fun hk_opt ↦ ?_, fun hEq ↦ hEq ▸ hp_opt⟩
  have hEqTerm := (Finset.sum_eq_sum_iff_of_le (fun m _ ↦ hub_le hk_opt.isFeasibleConfig m)).mp
    (by rw [← systemReward_def, hk_opt.systemReward_eq hp_opt, hp_rew,
      hub_sum hk_opt.isFeasibleConfig])
  have hle_pair (m : Fin 4) : pairConfig m₁ m₂ m ≤ k m := by
    simp only [pairConfig]; split_ifs with h
    · have hm_eq := hEqTerm m (Finset.mem_univ m)
      have := hk_opt.isFeasibleConfig.le_users m
      interval_cases k m <;> first | exact le_rfl |
        (simp only [collisionEst, pairConfig, h, ↓reduceIte] at hm_eq; norm_num at hm_eq)
    · exact Nat.zero_le _
  have hsum_nat : ∑ m : Fin 4, pairConfig m₁ m₂ m = ∑ m : Fin 4, k m := by
    rw [hp_feas.sum_eq, hk_opt.isFeasibleConfig.sum_eq]
  ext m
  exact ((Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle_pair i)).mp hsum_nat m
    (Finset.mem_univ m)).symm

private lemma pair_orderedActionProfile_cases {m₁ m₂ : Fin 4} (hm : m₁ ≠ m₂) :
    let a := orderedActionProfile (pairConfig m₁ m₂) (isFeasibleConfig_pairConfig hm).sum_eq
    (a 0 = m₁ ∧ a 1 = m₂) ∨ (a 0 = m₂ ∧ a 1 = m₁) := by
  intro a
  have hex (m : Fin 4) (hm1 : pairConfig m₁ m₂ m = 1) : a 0 = m ∨ a 1 = m := by
    have hcard : 0 < (Finset.univ.filter (fun j : Fin 2 ↦ a j = m)).card := by
      rw [← channelOccupancy_def, channelOccupancy_orderedActionProfile, hm1]; exact Nat.zero_lt_one
    rcases Finset.card_pos.mp hcard with ⟨j, hj⟩
    exact (Fin.exists_fin_two (p := fun j ↦ a j = m)).mp ⟨j, (Finset.mem_filter.mp hj).2⟩
  rcases hex m₁ (by simp [pairConfig]) with h10 | h11 <;>
    rcases hex m₂ (by simp [pairConfig]) with h20 | h21
  · exact False.elim (hm (h10.symm.trans h20))
  · exact Or.inl ⟨h10, h21⟩
  · exact Or.inr ⟨h20, h11⟩
  · exact False.elim (hm (h11.symm.trans h21))

/-- Concrete $2$-user, $4$-channel, capacity-$2$ channel mean reward instance ($\mu(m, 1) = 4/5$,
$\mu(m, 2) = 1/10$, $J_1 = 8/5$, $J_2 = 1/5$, $\Delta = 7/80$) admitting multiple optimal
configurations, together with two $\Delta$-accurate user estimates $\hat{\mu}_0, \hat{\mu}_1$ whose
strictly unique optimal configurations (selected by `chooseOptimalConfig`) assign both user $0$ and
user $1$ to the same channel under `orderedActionProfile`, causing a collision with suboptimal
system reward $1/5 < 8/5$ and positive expected system regret. -/
theorem nonunique_optimal_collision_example :
    ∃ (μ μHat0 μHat1 : Fin 4 → ℕ → ℝ) (kOpt kHat0 kHat1 : Fin 4 → ℕ),
      IsChannelMeanReward 2 μ ∧ (∀ m : Fin 4, μ m 1 = 4 / 5 ∧ μ m 2 = 1 / 10) ∧
      IsOptimalConfig 2 μ kOpt ∧
      (∀ k : Fin 4 → ℕ, IsFeasibleConfig 2 k → ¬IsOptimalConfig 2 μ k →
        systemReward μ k ≤ 1 / 5) ∧
      (∀ m : Fin 4, ∀ n : ℕ, 1 ≤ n → n ≤ 2 →
        |μHat0 m n - μ m n| ≤ rewardGapDelta 4 2 (systemReward μ kOpt) (1 / 5) ∧
        |μHat1 m n - μ m n| ≤ rewardGapDelta 4 2 (systemReward μ kOpt) (1 / 5)) ∧
      (∀ k : Fin 4 → ℕ, IsOptimalConfig 2 μHat0 k ↔ k = kHat0) ∧
      (∀ k : Fin 4 → ℕ, IsOptimalConfig 2 μHat1 k ↔ k = kHat1) ∧
      chooseOptimalConfig (N := 2) μHat0 (Nat.le_add_right 2 6) = kHat0 ∧
      chooseOptimalConfig (N := 2) μHat1 (Nat.le_add_right 2 6) = kHat1 ∧
      ∃ (hk0 : ∑ m : Fin 4, kHat0 m = 2) (hk1 : ∑ m : Fin 4, kHat1 m = 2) (a : Fin 2 → Fin 4),
        a 0 = orderedActionProfile kHat0 hk0 0 ∧ a 1 = orderedActionProfile kHat1 hk1 1 ∧
        a 0 = a 1 ∧ systemReward μ (channelOccupancy a) < systemReward μ kOpt ∧
        0 < expectedSystemRegret μ kOpt 1 (fun _ ↦ a) := by
  have hm01 : (0 : Fin 4) ≠ 1 := by decide
  have hm12 : (1 : Fin 4) ≠ 2 := by decide
  have hm02 : (0 : Fin 4) ≠ 2 := by decide
  have hcoll : ∃ (p q : Fin 4 × Fin 4) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2),
      orderedActionProfile (pairConfig p.1 p.2) (isFeasibleConfig_pairConfig hp).sum_eq 0 =
        orderedActionProfile (pairConfig q.1 q.2) (isFeasibleConfig_pairConfig hq).sum_eq 1 := by
    rcases pair_orderedActionProfile_cases hm01 with ⟨h01_0, h01_1⟩ | ⟨h01_0, h01_1⟩
    · rcases pair_orderedActionProfile_cases hm12 with ⟨h12_0, _⟩ | ⟨h12_0, _⟩
      · exact ⟨(1, 2), (0, 1), hm12, hm01, h12_0.trans h01_1.symm⟩
      · rcases pair_orderedActionProfile_cases hm02 with ⟨_, h02_1⟩ | ⟨_, h02_1⟩
        · exact ⟨(1, 2), (0, 2), hm12, hm02, h12_0.trans h02_1.symm⟩
        · exact ⟨(0, 1), (0, 2), hm01, hm02, h01_0.trans h02_1.symm⟩
    · rcases pair_orderedActionProfile_cases hm12 with ⟨_, h12_1⟩ | ⟨_, h12_1⟩
      · rcases pair_orderedActionProfile_cases hm02 with ⟨h02_0, _⟩ | ⟨h02_0, _⟩
        · exact ⟨(0, 2), (0, 1), hm02, hm01, h02_0.trans h01_1.symm⟩
        · exact ⟨(0, 2), (1, 2), hm02, hm12, h02_0.trans h12_1.symm⟩
      · exact ⟨(0, 1), (1, 2), hm01, hm12, h01_0.trans h12_1.symm⟩
  rcases hcoll with ⟨p, q, hp, hq, heq_ch⟩
  have hK : 2 ≤ 4 * 2 := Nat.le_add_right 2 6
  set c := orderedActionProfile (pairConfig p.1 p.2) (isFeasibleConfig_pairConfig hp).sum_eq 0
  set a : Fin 2 → Fin 4 :=
    ![c, orderedActionProfile (pairConfig q.1 q.2) (isFeasibleConfig_pairConfig hq).sum_eq 1]
  have ha (j : Fin 2) : a j = c := by fin_cases j <;> simp [a, heq_ch]
  have hocc_c : channelOccupancy a c = 2 := by
    rw [channelOccupancy_def, Finset.filter_true_of_mem (fun j _ ↦ ha j), Finset.card_univ,
      Fintype.card_fin]
  have hrew_a : systemReward collisionMeanReward (channelOccupancy a) = 1 / 5 := by
    rw [← sum_user_mean_reward_eq_systemReward, Fin.sum_univ_two, ha 0, ha 1, hocc_c]
    norm_num [collisionMeanReward]
  have hrew_opt := systemReward_collisionMeanReward_pairConfig hm01
  refine ⟨collisionMeanReward, collisionEst p.1 p.2, collisionEst q.1 q.2,
    pairConfig 0 1, pairConfig p.1 p.2, pairConfig q.1 q.2,
    isChannelMeanReward_collisionMeanReward, fun _ ↦ ⟨rfl, rfl⟩,
    isOptimalConfig_collisionMeanReward_pairConfig hm01,
    fun _ hk hnot ↦ systemReward_collisionMeanReward_le_fifth hk hnot,
    fun m n hn1 hn2 ↦ ⟨abs_collisionEst_sub_le p.1 p.2 m hn1 hn2,
      abs_collisionEst_sub_le q.1 q.2 m hn1 hn2⟩,
    isOptimalConfig_collisionEst_iff hp, isOptimalConfig_collisionEst_iff hq,
    (isOptimalConfig_collisionEst_iff hp _).mp (isOptimalConfig_chooseOptimalConfig _ hK),
    (isOptimalConfig_collisionEst_iff hq _).mp (isOptimalConfig_chooseOptimalConfig _ hK),
    (isFeasibleConfig_pairConfig hp).sum_eq, (isFeasibleConfig_pairConfig hq).sum_eq,
    a, rfl, rfl, (ha 0).trans (ha 1).symm, by linarith, ?_⟩
  rw [expectedSystemRegret_eq_sum_sub, Finset.sum_range_one, hrew_opt, hrew_a]; norm_num

end Papers.arxiv_2101_04388
