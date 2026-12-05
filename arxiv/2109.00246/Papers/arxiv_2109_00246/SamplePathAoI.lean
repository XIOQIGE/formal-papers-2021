module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Zhang, Yinfei Xu, "On Age of
   Information for Discrete Time Status Updating System With Ber/G/1/1 Queues", arXiv:2109.00246
   (v1), https://arxiv.org/abs/2109.00246. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Discrete-Time Age of Information Sample Paths and Time-Average Bridge

This module formalizes Section II (Definition 1, Equation (1), level-set visit counting, empirical
frequencies, and the time-average to stationary expectation bridge) from Jixiang Zhang and
Yinfei Xu, *On Age of Information for Discrete Time Status Updating System With Ber/G/1/1 Queues*
(`arXiv:2109.00246v1`).

## Main declarations

- `finiteHorizonAverageAoI`, `HasLimitingTimeAverageAoI`, `limitingTimeAverageAoI`: discrete-time
  finite-horizon and limiting time-average Age of Information (Definition 1, Equation (1)).
- `aoiVisitCount`, `empiricalAoIFreq`, `maxAoIOnHorizon`, `HasAsymptoticAoIDistribution`,
  `stationaryMeanAoI`: level-set visit counts, empirical frequencies, finite-horizon maximum AoI,
  asymptotic AoI distribution, and stationary mean AoI $\sum_{n = 1}^{\infty} n \cdot \pi_n$.
- `sum_aoi_eq_sum_aoiVisitCount`, `finiteHorizonAverageAoI_eq_sum_empiricalAoIFreq`,
  `finiteHorizonAverageAoI_eq_sum_maxAoIOnHorizon`, `finiteHorizonAverageAoI_eq_tsum`:
  finite-horizon level-set identities.
- `hasLimitingTimeAverageAoI_stationaryMeanAoI`: ergodic time-average bridge for bounded AoI sample
  paths.
- `hasLimitingTimeAverageAoI_stationaryMeanAoI_of_dominated`: general ergodic time-average bridge
  for possibly unbounded discrete-time AoI sample paths via dominated convergence.

## Source correspondence

- Section II, Definition 1, Equation (1), and lines 518–527 of `ITW2021_Zhang.tex`.
-/

public section

namespace Papers.arxiv_2109_00246

open Filter Topology BigOperators

/-! ## Section II: Discrete-Time AoI Sample Paths and Limiting Time Average -/

/-- The finite-horizon time-average Age of Information over slots $1, \dots, T$:
$\frac{1}{T} \sum_{k=1}^{T} a(k)$. -/
noncomputable def finiteHorizonAverageAoI (a : ℕ → ℕ) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T, (a k : ℝ)

theorem finiteHorizonAverageAoI_def (a : ℕ → ℕ) (T : ℕ) :
    finiteHorizonAverageAoI a T = (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T, (a k : ℝ) := by rfl

@[simp, grind =]
theorem finiteHorizonAverageAoI_zero (a : ℕ → ℕ) : finiteHorizonAverageAoI a 0 = 0 := by
  simp [finiteHorizonAverageAoI]

@[simp, grind =]
theorem finiteHorizonAverageAoI_one (a : ℕ → ℕ) : finiteHorizonAverageAoI a 1 = (a 1 : ℝ) := by
  simp [finiteHorizonAverageAoI]

theorem finiteHorizonAverageAoI_nonneg (a : ℕ → ℕ) (T : ℕ) : 0 ≤ finiteHorizonAverageAoI a T :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _))

/-- Predicate asserting that a discrete-time AoI sample path $a : \mathbb{N} \to \mathbb{N}$ has
limiting time-average AoI equal to $\overline{\Delta}$ as $T \to \infty$. -/
def HasLimitingTimeAverageAoI (a : ℕ → ℕ) (Δbar : ℝ) : Prop :=
  Tendsto (finiteHorizonAverageAoI a) atTop (nhds Δbar)

theorem HasLimitingTimeAverageAoI_def (a : ℕ → ℕ) (Δbar : ℝ) :
    HasLimitingTimeAverageAoI a Δbar =
      Tendsto (finiteHorizonAverageAoI a) atTop (nhds Δbar) := by rfl

@[simp, grind =]
theorem hasLimitingTimeAverageAoI_iff (a : ℕ → ℕ) (Δbar : ℝ) :
    HasLimitingTimeAverageAoI a Δbar ↔
      Tendsto (finiteHorizonAverageAoI a) atTop (nhds Δbar) := Iff.rfl

/-- The limiting time-average Age of Information $\overline{\Delta} = \lim_{T \to \infty}
\frac{1}{T} \sum_{k=1}^{T} a(k)$ along a discrete-time sample path. -/
noncomputable def limitingTimeAverageAoI (a : ℕ → ℕ) : ℝ :=
  limUnder atTop (finiteHorizonAverageAoI a)

theorem limitingTimeAverageAoI_def (a : ℕ → ℕ) :
    limitingTimeAverageAoI a = limUnder atTop (finiteHorizonAverageAoI a) := by rfl

theorem HasLimitingTimeAverageAoI.unique {a : ℕ → ℕ} {Δ₁ Δ₂ : ℝ}
    (h₁ : HasLimitingTimeAverageAoI a Δ₁) (h₂ : HasLimitingTimeAverageAoI a Δ₂) : Δ₁ = Δ₂ :=
  tendsto_nhds_unique h₁ h₂

theorem HasLimitingTimeAverageAoI.limitingTimeAverageAoI_eq {a : ℕ → ℕ} {Δbar : ℝ}
    (h : HasLimitingTimeAverageAoI a Δbar) : limitingTimeAverageAoI a = Δbar := h.limUnder_eq

/-- Number of time slots $k \in \{1, \dots, T\}$ in which the AoI sample path takes value $n$:
$|\{k \in \{1, \dots, T\} : a(k) = n\}|$. -/
def aoiVisitCount (a : ℕ → ℕ) (T n : ℕ) : ℕ := ((Finset.Icc 1 T).filter (fun k ↦ a k = n)).card

theorem aoiVisitCount_def (a : ℕ → ℕ) (T n : ℕ) :
    aoiVisitCount a T n = ((Finset.Icc 1 T).filter (fun k ↦ a k = n)).card := by rfl

@[simp, grind =]
theorem aoiVisitCount_zero (a : ℕ → ℕ) (n : ℕ) : aoiVisitCount a 0 n = 0 := by
  simp [aoiVisitCount]

/-- Empirical relative frequency of AoI value $n$ over horizon $T$:
$\frac{|\{k \in \{1, \dots, T\} : a(k) = n\}|}{T}$. -/
noncomputable def empiricalAoIFreq (a : ℕ → ℕ) (T n : ℕ) : ℝ :=
  (aoiVisitCount a T n : ℝ) / (T : ℝ)

theorem empiricalAoIFreq_def (a : ℕ → ℕ) (T n : ℕ) :
    empiricalAoIFreq a T n = (aoiVisitCount a T n : ℝ) / (T : ℝ) := by rfl

@[simp, grind =]
theorem empiricalAoIFreq_zero (a : ℕ → ℕ) (n : ℕ) : empiricalAoIFreq a 0 n = 0 := by
  simp [empiricalAoIFreq]

theorem empiricalAoIFreq_nonneg (a : ℕ → ℕ) (T n : ℕ) : 0 ≤ empiricalAoIFreq a T n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Maximum AoI value observed over the finite horizon $\{1, \dots, T\}$:
$M = \max_{1 \le k \le T} a(k)$. -/
def maxAoIOnHorizon (a : ℕ → ℕ) (T : ℕ) : ℕ := (Finset.Icc 1 T).sup a

theorem maxAoIOnHorizon_def (a : ℕ → ℕ) (T : ℕ) :
    maxAoIOnHorizon a T = (Finset.Icc 1 T).sup a := by rfl

@[simp, grind =]
theorem maxAoIOnHorizon_zero (a : ℕ → ℕ) : maxAoIOnHorizon a 0 = 0 := by simp [maxAoIOnHorizon]

theorem le_maxAoIOnHorizon (a : ℕ → ℕ) {T k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    a k ≤ maxAoIOnHorizon a T := Finset.le_sup hk

theorem aoiVisitCount_eq_zero_of_maxAoIOnHorizon_lt (a : ℕ → ℕ) {T n : ℕ}
    (hn : maxAoIOnHorizon a T < n) : aoiVisitCount a T n = 0 := by
  rw [aoiVisitCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk hEq
  have hle : a k ≤ maxAoIOnHorizon a T := le_maxAoIOnHorizon a hk
  omega

theorem empiricalAoIFreq_eq_zero_of_maxAoIOnHorizon_lt (a : ℕ → ℕ) {T n : ℕ}
    (hn : maxAoIOnHorizon a T < n) : empiricalAoIFreq a T n = 0 := by
  rw [empiricalAoIFreq_def, aoiVisitCount_eq_zero_of_maxAoIOnHorizon_lt a hn, Nat.cast_zero,
    zero_div]

/-- Predicate asserting that the empirical AoI frequencies along sample path $a$ converge to the
asymptotic AoI distribution $\pi_n$ for every $n \ge 1$. -/
def HasAsymptoticAoIDistribution (a : ℕ → ℕ) (π : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → Tendsto (fun T ↦ empiricalAoIFreq a T n) atTop (nhds (π n))

theorem HasAsymptoticAoIDistribution_def (a : ℕ → ℕ) (π : ℕ → ℝ) :
    HasAsymptoticAoIDistribution a π =
      (∀ n : ℕ, 1 ≤ n → Tendsto (fun T ↦ empiricalAoIFreq a T n) atTop (nhds (π n))) := by rfl

@[simp, grind =]
theorem hasAsymptoticAoIDistribution_iff (a : ℕ → ℕ) (π : ℕ → ℝ) :
    HasAsymptoticAoIDistribution a π ↔
      ∀ n : ℕ, 1 ≤ n → Tendsto (fun T ↦ empiricalAoIFreq a T n) atTop (nhds (π n)) := Iff.rfl

/-- Stationary mean Age of Information $\sum_{n=1}^{\infty} n \cdot \pi_n$ associated with an
asymptotic AoI distribution $\pi : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def stationaryMeanAoI (π : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * π (n + 1)

theorem stationaryMeanAoI_def (π : ℕ → ℝ) :
    stationaryMeanAoI π = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * π (n + 1) := by rfl

theorem stationaryMeanAoI_eq_tsum (π : ℕ → ℝ) :
    stationaryMeanAoI π = ∑' n : ℕ, (n : ℝ) * π n := by
  unfold stationaryMeanAoI
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) * π n
  change (∑' n : ℕ, f (n + 1)) = ∑' n : ℕ, f n
  by_cases hf : Summable f
  · rw [hf.tsum_eq_zero_add]; simp [f]
  · have hf1 : ¬Summable (fun n ↦ f (n + 1)) := by rwa [summable_nat_add_iff 1]
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hf1]

/-- Grouping the finite-horizon AoI sum by level sets yields
$\sum_{k=1}^{T} a(k) = \sum_{n=1}^{M} n \cdot |\{k \in \{1, \dots, T\} : a(k) = n\}|$. -/
theorem sum_aoi_eq_sum_aoiVisitCount {a : ℕ → ℕ} {T M : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 T, 1 ≤ a k ∧ a k ≤ M) :
    (∑ k ∈ Finset.Icc 1 T, (a k : ℝ)) =
      ∑ n ∈ Finset.Icc 1 M, (n : ℝ) * (aoiVisitCount a T n : ℝ) := by
  have hmaps : ∀ k ∈ Finset.Icc 1 T, a k ∈ Finset.Icc 1 M := fun k hk ↦ Finset.mem_Icc.mpr (h k hk)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun k ↦ (a k : ℝ))]
  refine Finset.sum_congr rfl (fun n _hn ↦ ?_)
  calc
    (∑ k ∈ (Finset.Icc 1 T).filter (fun x ↦ a x = n), (a k : ℝ)) =
        ∑ _k ∈ (Finset.Icc 1 T).filter (fun x ↦ a x = n), (n : ℝ) :=
      Finset.sum_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2])
    _ = (n : ℝ) * (aoiVisitCount a T n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, aoiVisitCount]

/-- Finite-horizon time-average AoI decomposed by empirical level-set frequencies up to an upper
bound $M$:
$\frac{1}{T} \sum_{k=1}^{T} a(k) = \sum_{n=1}^{M} n \cdot \frac{|\{k : a(k) = n\}|}{T}$. -/
theorem finiteHorizonAverageAoI_eq_sum_empiricalAoIFreq {a : ℕ → ℕ} {T M : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 T, 1 ≤ a k ∧ a k ≤ M) :
    finiteHorizonAverageAoI a T =
      ∑ n ∈ Finset.Icc 1 M, (n : ℝ) * empiricalAoIFreq a T n := by
  rw [finiteHorizonAverageAoI, sum_aoi_eq_sum_aoiVisitCount h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _hn ↦ ?_)
  unfold empiricalAoIFreq; ring

/-- Finite-horizon time-average AoI decomposed up to $M = \max_{1 \le k \le T} a(k)$. -/
theorem finiteHorizonAverageAoI_eq_sum_maxAoIOnHorizon {a : ℕ → ℕ} {T : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 T, 1 ≤ a k) :
    finiteHorizonAverageAoI a T =
      ∑ n ∈ Finset.Icc 1 (maxAoIOnHorizon a T), (n : ℝ) * empiricalAoIFreq a T n :=
  finiteHorizonAverageAoI_eq_sum_empiricalAoIFreq (fun k hk ↦ ⟨h k hk, le_maxAoIOnHorizon a hk⟩)

/-- Infinite-sum representation of the finite-horizon time-average AoI:
$\frac{1}{T} \sum_{k=1}^{T} a(k) = \sum_{n=0}^{\infty} n \cdot \hat\pi_T(n)$. -/
theorem finiteHorizonAverageAoI_eq_tsum {a : ℕ → ℕ} {T : ℕ} (h : ∀ k ∈ Finset.Icc 1 T, 1 ≤ a k) :
    finiteHorizonAverageAoI a T = ∑' n : ℕ, (n : ℝ) * empiricalAoIFreq a T n := by
  rw [finiteHorizonAverageAoI_eq_sum_maxAoIOnHorizon h]
  refine (tsum_eq_sum (fun n hn ↦ ?_)).symm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with hn0 | hnM
  · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0; simp
  · rw [empiricalAoIFreq_eq_zero_of_maxAoIOnHorizon_lt a hnM, mul_zero]

/-- Ergodic time-average to stationary expectation bridge for bounded AoI sample paths: if a sample
path taking values in $\{1, \dots, M\}$ admits an asymptotic AoI distribution $\pi$, then its
limiting time-average AoI equals $\sum_{n=1}^{\infty} n \cdot \pi_n$. -/
theorem hasLimitingTimeAverageAoI_stationaryMeanAoI {a : ℕ → ℕ} {π : ℕ → ℝ} {M : ℕ}
    (ha : ∀ k : ℕ, 1 ≤ k → 1 ≤ a k ∧ a k ≤ M)
    (hπ : HasAsymptoticAoIDistribution a π) :
    HasLimitingTimeAverageAoI a (stationaryMeanAoI π) := by
  have hsupp : ∀ n : ℕ, M < n → π n = 0 := by
    intro n hn
    have hzero : ∀ T : ℕ, empiricalAoIFreq a T n = 0 := fun T ↦ by
      have hmax : maxAoIOnHorizon a T ≤ M := by
        rw [maxAoIOnHorizon_def]
        exact Finset.sup_le (fun k hk ↦ (ha k (Finset.mem_Icc.mp hk).1).2)
      exact empiricalAoIFreq_eq_zero_of_maxAoIOnHorizon_lt a (lt_of_le_of_lt hmax hn)
    have hlim0 : Tendsto (fun T ↦ empiricalAoIFreq a T n) atTop (nhds 0) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hπ n (by omega)) hlim0
  rw [hasLimitingTimeAverageAoI_iff]
  have h_eq : finiteHorizonAverageAoI a =
      fun T ↦ ∑ n ∈ Finset.Icc 1 M, (n : ℝ) * empiricalAoIFreq a T n :=
    funext (fun _ ↦ finiteHorizonAverageAoI_eq_sum_empiricalAoIFreq
      (fun k hk ↦ ha k (Finset.mem_Icc.mp hk).1))
  rw [h_eq]
  have h_sum_eq : stationaryMeanAoI π = ∑ n ∈ Finset.Icc 1 M, (n : ℝ) * π n := by
    rw [stationaryMeanAoI_eq_tsum]
    refine tsum_eq_sum (fun n hn ↦ ?_)
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn0 | hnM
    · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0; simp
    · rw [hsupp n hnM, mul_zero]
  rw [h_sum_eq]
  have h_tendsto :
      ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
        Tendsto (fun T ↦ ∑ n ∈ s, (n : ℝ) * empiricalAoIFreq a T n) atTop
          (nhds (∑ n ∈ s, (n : ℝ) * π n)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons n s hns ih =>
      intro hs; simp only [Finset.sum_cons]
      exact ((hπ n (hs n (Finset.mem_cons_self n s))).const_mul (n : ℝ)).add
        (ih (fun m hm ↦ hs m (Finset.mem_cons_of_mem hm)))
  exact h_tendsto (Finset.Icc 1 M) (fun _ hn ↦ (Finset.mem_Icc.mp hn).1)

/-- General ergodic time-average to stationary expectation bridge for possibly unbounded AoI sample
paths: if $a(k) \ge 1$ for all $k \ge 1$, the empirical frequencies converge pointwise to $\pi_n$,
and the weighted empirical terms $n \cdot \hat\pi_T(n)$ are uniformly dominated by a summable
majorant $g : \mathbb{N} \to \mathbb{R}$, then
$\lim_{T \to \infty} \frac{1}{T} \sum_{k = 1}^{T} a(k) = \sum_{n = 1}^{\infty} n \cdot \pi_n$. -/
theorem hasLimitingTimeAverageAoI_stationaryMeanAoI_of_dominated {a : ℕ → ℕ} {π g : ℕ → ℝ}
    (ha : ∀ k : ℕ, 1 ≤ k → 1 ≤ a k) (hπ : HasAsymptoticAoIDistribution a π)
    (hg_sum : Summable g)
    (hdom : ∀ T n : ℕ, 1 ≤ n → (n : ℝ) * empiricalAoIFreq a T n ≤ g n) :
    HasLimitingTimeAverageAoI a (stationaryMeanAoI π) := by
  rw [hasLimitingTimeAverageAoI_iff, stationaryMeanAoI_eq_tsum]
  have h_eq : finiteHorizonAverageAoI a =
      fun T ↦ ∑' n : ℕ, (n : ℝ) * empiricalAoIFreq a T n :=
    funext (fun _ ↦ finiteHorizonAverageAoI_eq_tsum (fun k hk ↦ ha k (Finset.mem_Icc.mp hk).1))
  rw [h_eq]
  let bound : ℕ → ℝ := fun n ↦ if n = 0 then 0 else g n
  have hbound_sum : Summable bound := by
    have hdiff : ∀ n : ℕ, n ∉ ({0} : Finset ℕ) → bound n = g n := by
      intro n hn
      have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
      simp [bound, hn0]
    exact (summable_congr_cofinite (Filter.eventually_cofinite.mpr
      ((Finset.finite_toSet {0}).subset (fun n hn ↦ by
        by_contra hmem; exact hn (hdiff n hmem))))).mpr hg_sum
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (hπ n hn).const_mul (n : ℝ)
  · refine Filter.Eventually.of_forall (fun T n ↦ ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bound]
    · have hnonneg : 0 ≤ (n : ℝ) * empiricalAoIFreq a T n :=
        mul_nonneg (Nat.cast_nonneg n) (empiricalAoIFreq_nonneg a T n)
      rw [Real.norm_of_nonneg hnonneg]
      simpa [bound, Nat.ne_of_gt hn] using hdom T n hn

end Papers.arxiv_2109_00246
