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

public import Papers.arxiv_2109_00246.BalanceEquations

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# General Stationary Distribution and Marginal AoI Law for Ber/G/1/1 Queues

This module formalizes the closed-form solution of the paper's literal stationary balance equations
(Equations (5)–(9) and Appendix A) and the resulting marginal and cumulative Age of Information
(AoI) distributions from Jixiang Zhang and Yinfei Xu, *On Age of Information for Discrete Time
Status Updating System With Ber/G/1/1 Queues* (`arXiv:2109.00246v1`). As shown in `TrueBerG11.lean`
and `README.md` (`## Formalization Notes`), the literal busy-state transitions in Equations
(2)–(3) carry an off-by-one index shift (corresponding to the shifted service law $\tilde{q}$) and
require $q_1 > 0$; see `TrueBerG11.lean` and `TrueBerG11Process.lean` for the physical
$\mathrm{Ber/G/1/1}$ repair.

## Main declarations

- `serviceTail_antitone`, `serviceTail_le_one`, `tsum_serviceTail_eq_mean`: monotonicity,
  total-mass bounds, zero-propagation, and equivalence between $\sum_{m = 1}^{\infty} \Pr\{B >
  m - 1\}$ and the mean service time $\sum_{k = 1}^{\infty} k q_k$.
- `berG11AuxF_succ`, `berG11AuxF_nonneg`, `hasSum_berG11AuxF`: one-step recurrence,
  nonnegativity, and generating-sum identity $\sum_{n = 1}^{\infty} F(p, n) = 1 / (p q_1)$.
- `berG11NormDenom_ge_one`, `berG11NormDenom_pos`, `berG11NormDenom_eq_mean`: positivity of the
  normalization denominator and expression in terms of the mean service time.
- `berG11Stationary_isStationaryDistribution`, `berG11Stationary_hasSum_one`,
  `berG11StationaryPMF`, `berG11StationaryPMF_bind_berG11PMF`,
  `berG11Kernel_comp_stationaryPMF`, `berG11ProcessLaw_map_eval_stationary`: verification that
  `berG11Stationary p q` solves the stationary balance equations, sums to $1$, forms a stationary
  probability mass function for `berG11PMF` and `berG11Kernel`, and yields stationary marginals
  for `berG11ProcessLaw`.
- `isStationaryDistribution_rel_idle`, `isStationaryDistribution_idle_recurrence`,
  `isStationaryDistribution_idle_eq_mul_auxF`, `eq_berG11Stationary_of_isStationaryDistribution`,
  `existsUnique_isStationaryDistribution`: algebraic derivation and uniqueness of the stationary
  distribution.
- `berG11AoIPMF_eq`, `hasSum_berG11AoIPMF`, `berG11AoIDist`, `berG11StationaryPMF_map_aoi`,
  `berG11ProcessLaw_map_aoi_stationary`, `berG11AoICDF_eq_sum`, `tendsto_berG11AoICDF`:
  closed-form marginal AoI probability mass function, normalization to $1$, pushforward law from
  the stationary age-state process, cumulative distribution function formulas, monotonicity, and
  convergence to $1$.

## Source correspondence

- Section III-A, Theorem 2 and Equations (7)–(9): `berG11AuxF_succ`, `berG11AuxF_nonneg`,
  `hasSum_berG11AuxF`, `berG11NormDenom_pos`, `berG11Stationary_nonneg`,
  `berG11Stationary_isStationaryDistribution`, `berG11Stationary_hasSum_one`,
  `existsUnique_isStationaryDistribution`, `berG11Kernel_comp_stationaryPMF`,
  `berG11ProcessLaw_map_eval_stationary`.
- Section III-A, Corollary 1: `berG11AoIPMF_eq_stationary_sum`, `berG11AoIPMF_eq`,
  `berG11AoIPMF_eq_range`, `hasSum_berG11AoIPMF`, `berG11StationaryPMF_map_aoi`,
  `berG11ProcessLaw_map_aoi_stationary`, `berG11AoICDF_eq_sum`, `berG11AoICDF_succ`,
  `tendsto_berG11AoICDF`.
- Appendix A (proof of Theorem 2): `isStationaryDistribution_rel_idle`,
  `isStationaryDistribution_tsum_idle_eq`, `isStationaryDistribution_idle_recurrence`,
  `isStationaryDistribution_idle_eq_mul_auxF`, `isStationaryDistribution_one_zero_eq`,
  `eq_berG11Stationary_of_isStationaryDistribution`.
-/

public section

namespace Papers.arxiv_2109_00246

open Filter Topology BigOperators
open scoped ProbabilityTheory

/-! ## Service-Time Tail Bounds, Zero-Propagation, and Mean Identity -/

private theorem summable_succ_of_tsum_eq_one {q : ℕ → ℝ} (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    Summable (fun k : ℕ ↦ q (k + 1)) := by
  by_contra hnot
  have hzero : (∑' k : ℕ, q (k + 1)) = 0 := tsum_eq_zero_of_not_summable hnot
  linarith

private theorem summable_of_tsum_succ_eq_one {q : ℕ → ℝ} (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    Summable q :=
  (summable_nat_add_iff 1).mp (summable_succ_of_tsum_eq_one hq1)

/-- For a nonnegative summable service distribution, each tail probability
$\Pr\{B > m\}$ is bounded above by $\Pr\{B > m - 1\}$. -/
theorem serviceTail_succ_le {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (m : ℕ) : serviceTail q (m + 1) ≤ serviceTail q m := by
  rw [serviceTail_eq_add hq_sum m]
  linarith [hq_nonneg (m + 1) (Nat.le_add_left 1 m)]

/-- The service-time survival function $m \mapsto \Pr\{B > m\}$ is antitone for nonnegative
summable distributions. -/
theorem serviceTail_antitone {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) : Antitone (serviceTail q) :=
  antitone_nat_of_succ_le (serviceTail_succ_le hq_nonneg hq_sum)

/-- Every service-time tail probability satisfies $\Pr\{B > m\} \le 1$. -/
theorem serviceTail_le_one {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (m : ℕ) : serviceTail q m ≤ 1 := by
  calc
    serviceTail q m ≤ serviceTail q 0 :=
      serviceTail_antitone hq_nonneg (summable_of_tsum_succ_eq_one hq1) (Nat.zero_le m)
    _ = 1 := serviceTail_zero hq1

/-- Every individual service probability $q_k$ ($k \ge 1$) satisfies $q_k \le 1$. -/
theorem q_le_one {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {k : ℕ} (hk : 1 ≤ k) : q k ≤ 1 := by
  have hsucc : Summable (fun j : ℕ ↦ q (j + 1)) := summable_succ_of_tsum_eq_one hq1
  have hle := hsucc.le_tsum (k - 1) (fun j _ ↦ hq_nonneg (j + 1) (Nat.le_add_left 1 j))
  rwa [Nat.sub_add_cancel hk, hq1] at hle

/-- In particular, $q_1 \le 1$. -/
theorem q_one_le_one {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) : q 1 ≤ 1 :=
  q_le_one hq_nonneg hq1 le_rfl

/-- If $\Pr\{B > m\} = 0$ for a nonnegative summable distribution, then $q_{m + 1} = 0$. -/
theorem q_add_one_eq_zero_of_serviceTail_eq_zero {q : ℕ → ℝ}
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q) {m : ℕ}
    (h : serviceTail q m = 0) : q (m + 1) = 0 := by
  have hadd := serviceTail_eq_add hq_sum m
  have hq0 : 0 ≤ q (m + 1) := hq_nonneg (m + 1) (Nat.le_add_left 1 m)
  have ht0 : 0 ≤ serviceTail q (m + 1) := serviceTail_nonneg hq_nonneg (m + 1)
  linarith

/-- If $\Pr\{B > m\} = 0$ for a nonnegative summable distribution, then $\Pr\{B > m + 1\} = 0$. -/
theorem serviceTail_succ_eq_zero {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) {m : ℕ} (h : serviceTail q m = 0) : serviceTail q (m + 1) = 0 := by
  have hadd := serviceTail_eq_add hq_sum m
  have hq0 : 0 ≤ q (m + 1) := hq_nonneg (m + 1) (Nat.le_add_left 1 m)
  have ht0 : 0 ≤ serviceTail q (m + 1) := serviceTail_nonneg hq_nonneg (m + 1)
  linarith

/-- If $\Pr\{B > m\} = 0$ and $m \le n$, then $\Pr\{B > n\} = 0$. -/
theorem serviceTail_eq_zero_of_le {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) {m n : ℕ} (h : serviceTail q m = 0) (hmn : m ≤ n) :
    serviceTail q n = 0 := by
  have hle := serviceTail_antitone hq_nonneg hq_sum hmn
  have hge := serviceTail_nonneg hq_nonneg n
  linarith

/-- Unconditional continuation identity: for any $m \ge 1$ under a nonnegative summable service
distribution, $\Pr\{B > m \mid B > m - 1\} \Pr\{B > m - 1\} = \Pr\{B > m\}$, even when
$\Pr\{B > m - 1\} = 0$. -/
theorem condServiceContProb_mul_serviceTail_eq {q : ℕ → ℝ}
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q) {m : ℕ} (hm : 1 ≤ m) :
    condServiceContProb q m * serviceTail q (m - 1) = serviceTail q m := by
  by_cases htail : serviceTail q (m - 1) = 0
  · have hsucc := serviceTail_succ_eq_zero hq_nonneg hq_sum htail
    rw [Nat.sub_add_cancel hm] at hsucc
    rw [htail, hsucc, mul_zero]
  · exact condServiceContProb_mul_serviceTail htail

/-- Unconditional completion identity: for any $m \ge 1$ under a nonnegative summable service
distribution, $\Pr\{B = m \mid B > m - 1\} \Pr\{B > m - 1\} = q_m$, even when
$\Pr\{B > m - 1\} = 0$. -/
theorem condServiceCompProb_mul_serviceTail_eq {q : ℕ → ℝ}
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q) {m : ℕ} (hm : 1 ≤ m) :
    condServiceCompProb q m * serviceTail q (m - 1) = q m := by
  by_cases htail : serviceTail q (m - 1) = 0
  · have hq0 := q_add_one_eq_zero_of_serviceTail_eq_zero hq_nonneg hq_sum htail
    rw [Nat.sub_add_cancel hm] at hq0
    rw [htail, hq0, mul_zero]
  · exact condServiceCompProb_mul_serviceTail htail

/-- Fubini-Tonelli tail-sum identity for the mean service time: when the tail series
$\sum_{m = 0}^{\infty} \Pr\{B > m\}$ is summable, the mean service time series
$\sum_{n = 0}^{\infty} (n + 1) q_{n + 1}$ converges to the same value. -/
theorem hasSum_mean_of_summable_serviceTail {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q (n + 1)) (∑' m : ℕ, serviceTail q m) := by
  let f : ℕ × ℕ → ℝ := fun mk ↦ q (mk.1 + 1 + mk.2)
  have hf_nonneg : ∀ mk : ℕ × ℕ, 0 ≤ f mk := fun mk ↦ hq_nonneg _ (by omega)
  have hrow_sum : ∀ m : ℕ, Summable (fun k : ℕ ↦ f (m, k)) := fun m ↦ by
    have hshift : (fun k : ℕ ↦ f (m, k)) = fun k : ℕ ↦ q (k + (m + 1)) :=
      funext (fun _ ↦ by dsimp [f]; ring_nf)
    rw [hshift]; exact (summable_nat_add_iff (m + 1)).mpr hq_sum
  have hrow_tsum : ∀ m : ℕ, (∑' k : ℕ, f (m, k)) = serviceTail q m :=
    fun m ↦ by rw [serviceTail_def]
  have hf_prod : Summable f := by
    refine (summable_prod_of_nonneg hf_nonneg).2 ⟨hrow_sum, ?_⟩
    simpa only [hrow_tsum] using htail_sum
  have hf_has : HasSum f (∑' m : ℕ, serviceTail q m) := by
    have h1 := hf_prod.hasSum
    have h2 : HasSum (fun m : ℕ ↦ serviceTail q m) (∑' mk : ℕ × ℕ, f mk) := by
      simpa only [hrow_tsum] using HasSum.prod_fiberwise h1 (fun m ↦ (hrow_sum m).hasSum)
    rwa [h2.unique htail_sum.hasSum] at h1
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hsigma := e.hasSum_iff.mpr hf_has
  refine HasSum.sigma hsigma (fun n ↦ ?_)
  have hsum_eq : (∑ y : Finset.antidiagonal n, f (e ⟨n, y⟩)) =
      ((n + 1 : ℕ) : ℝ) * q (n + 1) := by
    have hy : ∀ y : Finset.antidiagonal n, f (e ⟨n, y⟩) = q (n + 1) := by
      intro ⟨⟨m, k⟩, hmem⟩
      have hmk : m + k = n := Finset.mem_antidiagonal.mp hmem
      change q (m + 1 + k) = q (n + 1)
      congr 1; omega
    simp_rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  rw [← hsum_eq]; exact hasSum_fintype _

/-- Equivalence between the summed survival tail and the mean service time:
$\sum_{m = 0}^{\infty} \Pr\{B > m\} = \sum_{n = 0}^{\infty} (n + 1) q_{n + 1}$. -/
theorem tsum_serviceTail_eq_mean {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    (∑' m : ℕ, serviceTail q m) = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * q (n + 1) :=
  (hasSum_mean_of_summable_serviceTail hq_nonneg hq_sum htail_sum).tsum_eq.symm

/-- Converse Fubini-Tonelli summability for the service-time survival tail: when the mean
service time $\sum_{n = 0}^{\infty} (n + 1) q_{n + 1}$ is finite, the survival tail series
$\sum_{m = 0}^{\infty} \Pr\{B > m\}$ is summable. -/
theorem summable_serviceTail_of_summable_mean {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hmean : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q (n + 1))) :
    Summable (fun m : ℕ ↦ serviceTail q m) := by
  let f : ℕ × ℕ → ℝ := fun mk ↦ q (mk.1 + 1 + mk.2)
  have hf_nonneg : ∀ mk : ℕ × ℕ, 0 ≤ f mk := fun mk ↦ hq_nonneg _ (by omega)
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hsigma : Summable (fun p : (n : ℕ) × Finset.antidiagonal n ↦ f (e p)) := by
    refine (summable_sigma_of_nonneg (fun p ↦ hf_nonneg (e p))).2
      ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    have htsum_eq : (fun n : ℕ ↦ ∑' y : Finset.antidiagonal n, f (e ⟨n, y⟩)) =
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q (n + 1) := by
      ext n
      rw [tsum_fintype]
      have hy : ∀ y : Finset.antidiagonal n, f (e ⟨n, y⟩) = q (n + 1) := by
        intro ⟨⟨m, k⟩, hmem⟩
        have hmk : m + k = n := Finset.mem_antidiagonal.mp hmem
        change q (m + 1 + k) = q (n + 1)
        congr 1; omega
      simp_rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    rwa [htsum_eq]
  have hf_prod : Summable f := e.summable_iff.mp hsigma
  have hrow_sum : ∀ m : ℕ, Summable (fun k : ℕ ↦ f (m, k)) := fun m ↦ by
    have hshift : (fun k : ℕ ↦ f (m, k)) = fun k : ℕ ↦ q (k + (m + 1)) :=
      funext (fun _ ↦ by dsimp [f]; ring_nf)
    rw [hshift]; exact (summable_nat_add_iff (m + 1)).mpr hq_sum
  have hcol_has : HasSum (fun m : ℕ ↦ ∑' k : ℕ, f (m, k)) (∑' mk : ℕ × ℕ, f mk) :=
    HasSum.prod_fiberwise hf_prod.hasSum (fun m ↦ (hrow_sum m).hasSum)
  have hrow_tsum : (fun m : ℕ ↦ ∑' k : ℕ, f (m, k)) = fun m : ℕ ↦ serviceTail q m := by
    ext m; rw [serviceTail_def]
  rw [hrow_tsum] at hcol_has
  exact hcol_has.summable

/-- Equivalence between summability of the service-time survival tail
$\sum_{m = 0}^{\infty} \Pr\{B > m\}$ and finite mean service time
$\sum_{n = 0}^{\infty} (n + 1) q_{n + 1}$. -/
theorem summable_serviceTail_iff_summable_mean {q : ℕ → ℝ}
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q) :
    Summable (fun m : ℕ ↦ serviceTail q m) ↔
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q (n + 1)) :=
  ⟨fun htail ↦ (hasSum_mean_of_summable_serviceTail hq_nonneg hq_sum htail).summable,
    fun hmean ↦ summable_serviceTail_of_summable_mean hq_nonneg hq_sum hmean⟩

/-! ## Auxiliary Sequence `F(p, n)` and Normalization Denominator -/

/-- One-step recurrence for the auxiliary sequence $F(p, n)$: for all $n \ge 1$,
$F(p, n + 1) = (1 - p) F(p, n) + \frac{1 - q_1}{q_1} q_n$. -/
theorem berG11AuxF_succ (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berG11AuxF p q (n + 1) = (1 - p) * berG11AuxF p q n + ((1 - q 1) / q 1) * q n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [berG11AuxF_add_two p q 0, berG11AuxF_one]
    simp only [Nat.zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.sub_zero, one_mul, mul_one]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt
    rw [show k + 2 + 1 = (k + 1) + 2 by ring, berG11AuxF_add_two p q (k + 1),
      berG11AuxF_add_two p q k]
    have hsplit : (∑ j ∈ Finset.range (k + 2), (1 - p) ^ j * q (k + 2 - j)) =
        (1 - p) * (∑ j ∈ Finset.range (k + 1), (1 - p) ^ j * q (k + 1 - j)) + q (k + 2) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      rw [show k + 2 - (j + 1) = k + 1 - j by omega, pow_succ']
      ring
    rw [hsplit]; ring

/-- Closed form for $F(p, 2)$ when $q_1 \ne 0$: $F(p, 2) = (1 - p) + (1 - q_1)$. -/
theorem berG11AuxF_two (p : ℝ) {q : ℕ → ℝ} (hq1 : q 1 ≠ 0) :
    berG11AuxF p q 2 = 1 - p + (1 - q 1) := by
  rw [berG11AuxF_succ p q le_rfl, berG11AuxF_one, mul_one, div_mul_cancel₀ _ hq1]

/-- Nonnegativity of $F(p, n)$ for $p \le 1$, $0 < q_1 \le 1$, and $q_k \ge 0$ ($k \ge 1$). -/
theorem berG11AuxF_nonneg {p : ℝ} {q : ℕ → ℝ} (hp1 : p ≤ 1) (hq1_pos : 0 < q 1)
    (hq1_le : q 1 ≤ 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (n : ℕ) :
    0 ≤ berG11AuxF p q n := by
  rcases n with _ | _ | k
  · rw [berG11AuxF_zero]
  · rw [berG11AuxF_one]; exact zero_le_one
  · rw [berG11AuxF_add_two]
    refine add_nonneg (pow_nonneg (sub_nonneg.mpr hp1) _)
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hq1_le) (le_of_lt hq1_pos))
        (Finset.sum_nonneg (fun j hj ↦ ?_)))
    have hjk : j < k + 1 := Finset.mem_range.mp hj
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) _) (hq_nonneg _ (by omega))

/-- Strict positivity of $F(p, n)$ for $n \ge 1$ when $p < 1$, $0 < q_1 \le 1$, and
$q_k \ge 0$ ($k \ge 1$). -/
theorem berG11AuxF_pos_of_lt_one {p : ℝ} {q : ℕ → ℝ} (hp1 : p < 1) (hq1_pos : 0 < q 1)
    (hq1_le : q 1 ≤ 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) {n : ℕ} (hn : 1 ≤ n) :
    0 < berG11AuxF p q n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [berG11AuxF_one]; exact zero_lt_one
  · rw [berG11AuxF_of_two_le p q hgt]
    have hpow : 0 < (1 - p) ^ (n - 1) := pow_pos (sub_pos.mpr hp1) _
    have hrem : 0 ≤ ((1 - q 1) / q 1) *
        ∑ j ∈ Finset.range (n - 1), (1 - p) ^ j * q (n - 1 - j) := by
      refine mul_nonneg (div_nonneg (sub_nonneg.mpr hq1_le) (le_of_lt hq1_pos))
        (Finset.sum_nonneg (fun j hj ↦ ?_))
      have hjn : j < n - 1 := Finset.mem_range.mp hj
      exact mul_nonneg (pow_nonneg (le_of_lt (sub_pos.mpr hp1)) _) (hq_nonneg _ (by omega))
    linarith

/-- Generating-sum identity for the auxiliary sequence: for $p \in (0, 1]$, $q_1 \ne 0$, and
$\sum_{k = 1}^{\infty} q_k = 1$,
$\sum_{n = 1}^{\infty} F(p, n) = \frac{1}{p q_1}$. -/
theorem hasSum_berG11AuxF {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq1_ne : q 1 ≠ 0)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    HasSum (fun k : ℕ ↦ berG11AuxF p q (k + 1)) (1 / (p * q 1)) := by
  let a : ℕ → ℝ := fun j ↦ (1 - p) ^ j
  let b : ℕ → ℝ := fun r ↦ q (r + 1)
  have ha : HasSum a p⁻¹ := by
    have hgeom := hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)
    rwa [sub_sub_cancel] at hgeom
  have ha_norm : Summable (fun j : ℕ ↦ ‖a j‖) := by
    have hnorm : (fun j : ℕ ↦ ‖a j‖) = a :=
      funext (fun j ↦ Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hp1) j))
    rw [hnorm]; exact ha.summable
  have hb_sum : Summable b := (summable_nat_add_iff 1).mpr hq_sum
  have hb : HasSum b 1 := hq1 ▸ hb_sum.hasSum
  have hb_norm : Summable (fun r : ℕ ↦ ‖b r‖) := by
    simpa only [Real.norm_eq_abs] using hb_sum.abs
  have hcauchy : HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), a j * b (m - j)) p⁻¹ := by
    have hprod := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
    rw [ha.tsum_eq, hb.tsum_eq, mul_one] at hprod; exact hprod
  let c : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, (1 - p) ^ j * q (k - j)
  have hc_succ : (fun m : ℕ ↦ c (m + 1)) =
      fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), a j * b (m - j) := by
    ext m
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hjm : j < m + 1 := Finset.mem_range.mp hj
    dsimp [a, b]; rw [show m + 1 - j = m - j + 1 by omega]
  have hc : HasSum c p⁻¹ := by
    rw [← hasSum_nat_add_iff' 1]
    have hc0 : ∑ i ∈ Finset.range 1, c i = 0 := by simp [c]
    rw [hc0, sub_zero, hc_succ]; exact hcauchy
  have hsum_comb := ha.add (hc.mul_left ((1 - q 1) / q 1))
  have hfun : (fun k : ℕ ↦ berG11AuxF p q (k + 1)) =
      fun k : ℕ ↦ a k + ((1 - q 1) / q 1) * c k := by
    ext k; rw [berG11AuxF_of_one_le p q (Nat.le_add_left 1 k)]; simp [a, c]
  have hval : p⁻¹ + ((1 - q 1) / q 1) * p⁻¹ = 1 / (p * q 1) := by
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    field_simp; ring
  rw [hfun, ← hval]; exact hsum_comb

/-- Summability of $k \mapsto F(p, k + 1)$. -/
theorem berG11AuxF_summable {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_ne : q 1 ≠ 0) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    Summable (fun k : ℕ ↦ berG11AuxF p q (k + 1)) :=
  (hasSum_berG11AuxF hp0 hp1 hq1_ne hq_sum hq1).summable

/-- Closed-form sum $\sum_{k = 0}^{\infty} F(p, k + 1) = \frac{1}{p q_1}$. -/
theorem tsum_berG11AuxF {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_ne : q 1 ≠ 0) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    (∑' k : ℕ, berG11AuxF p q (k + 1)) = 1 / (p * q 1) :=
  (hasSum_berG11AuxF hp0 hp1 hq1_ne hq_sum hq1).tsum_eq

/-- Lower bound $1 \le D$ for the stationary normalization denominator. -/
theorem berG11NormDenom_ge_one {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    1 ≤ berG11NormDenom p q := by
  rw [berG11NormDenom_def]
  have hq1_le : 0 ≤ 1 - q 1 := sub_nonneg.mpr (q_one_le_one hq_nonneg hq1)
  have htail : 0 ≤ ∑' m : ℕ, serviceTail q m := tsum_nonneg (serviceTail_nonneg hq_nonneg)
  linarith [mul_nonneg (mul_nonneg hp0 hq1_le) htail]

/-- Strict positivity $0 < D$ of the stationary normalization denominator. -/
theorem berG11NormDenom_pos {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    0 < berG11NormDenom p q :=
  lt_of_lt_of_le zero_lt_one (berG11NormDenom_ge_one hp0 hq_nonneg hq1)

theorem berG11NormDenom_ne_zero {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    berG11NormDenom p q ≠ 0 :=
  ne_of_gt (berG11NormDenom_pos hp0 hq_nonneg hq1)

/-- Expression of the normalization denominator in terms of the mean service time:
$D = 1 + p (1 - q_1) \sum_{n = 0}^{\infty} (n + 1) q_{n + 1}$. -/
theorem berG11NormDenom_eq_mean (p : ℝ) {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    berG11NormDenom p q = 1 + p * (1 - q 1) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * q (n + 1) := by
  rw [berG11NormDenom_def, tsum_serviceTail_eq_mean hq_nonneg hq_sum htail_sum]

/-! ## Closed-Form Stationary Distribution: Balance Verification and Normalization -/

/-- Nonnegativity of `berG11Stationary p q n m` under standing queue assumptions. -/
theorem berG11Stationary_nonneg {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (n m : ℕ) :
    0 ≤ berG11Stationary p q n m := by
  have hD : 0 < berG11NormDenom p q := berG11NormDenom_pos hp0 hq_nonneg hq1
  have hq1_le : q 1 ≤ 1 := q_one_le_one hq_nonneg hq1
  rw [berG11Stationary_def]
  split_ifs with hmn hm0
  · exact div_nonneg (mul_nonneg (mul_nonneg hp0 (le_of_lt hq1_pos))
      (berG11AuxF_nonneg hp1 hq1_pos hq1_le hq_nonneg n)) (le_of_lt hD)
  · refine div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (serviceTail_nonneg hq_nonneg (m - 1)))
      (le_of_lt hD)
    · exact mul_nonneg (mul_nonneg (sq_nonneg p) (le_of_lt hq1_pos)) (sub_nonneg.mpr hq1_le)
    · exact berG11AuxF_nonneg hp1 hq1_pos hq1_le hq_nonneg (n - m)
  · exact le_rfl

/-- Reduction of busy-state stationary probabilities to idle-state probabilities:
for $n > m \ge 1$, $\pi_{(n, m)} = \pi_{(n - m, 0)} p (1 - q_1) \Pr\{B > m - 1\}$. -/
theorem berG11Stationary_rel_idle (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    berG11Stationary p q n m =
      berG11Stationary p q (n - m) 0 * (p * (1 - q 1) * serviceTail q (m - 1)) := by
  have hm_pos : 0 < m := hm
  have hnm : 1 ≤ n - m := by omega
  rw [berG11Stationary_of_pos_of_lt p q hm_pos hmn, berG11Stationary_zero_of_one_le p q hnm]
  ring

/-- Idle-column sum for `berG11Stationary`:
$\sum_{k = 1}^{\infty} \pi_{(k, 0)} = 1 / D$. -/
theorem hasSum_berG11Stationary_idle {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    HasSum (fun k : ℕ ↦ berG11Stationary p q (k + 1) 0) (1 / berG11NormDenom p q) := by
  have hfun : (fun k : ℕ ↦ berG11Stationary p q (k + 1) 0) =
      fun k : ℕ ↦ ((p * q 1) / berG11NormDenom p q) * berG11AuxF p q (k + 1) := by
    ext k; rw [berG11Stationary_zero_of_one_le p q (Nat.le_add_left 1 k)]; ring
  have hmul := (hasSum_berG11AuxF hp0 hp1 (ne_of_gt hq1_pos) hq_sum hq1).mul_left
    ((p * q 1) / berG11NormDenom p q)
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hq1_ne : q 1 ≠ 0 := ne_of_gt hq1_pos
  have hval : ((p * q 1) / berG11NormDenom p q) * (1 / (p * q 1)) = 1 / berG11NormDenom p q := by
    field_simp
  rwa [← hfun, hval] at hmul

theorem berG11Stationary_summable_idle {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    Summable (fun k : ℕ ↦ berG11Stationary p q (k + 1) 0) :=
  (hasSum_berG11Stationary_idle hp0 hp1 hq1_pos hq_sum hq1).summable

theorem tsum_berG11Stationary_idle {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    (∑' k : ℕ, berG11Stationary p q (k + 1) 0) = 1 / berG11NormDenom p q :=
  (hasSum_berG11Stationary_idle hp0 hp1 hq1_pos hq_sum hq1).tsum_eq

/-- Completion-column sum for `berG11Stationary`: for $n \ge 2$,
$\sum_{k = n}^{\infty} \pi_{(k, n - 1)} = \frac{p (1 - q_1) \Pr\{B > n - 2\}}{D}$. -/
theorem hasSum_berG11Stationary_comp {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k : ℕ ↦ berG11Stationary p q (n + k) (n - 1))
      ((p * (1 - q 1) * serviceTail q (n - 2)) / berG11NormDenom p q) := by
  have hfun : (fun k : ℕ ↦ berG11Stationary p q (n + k) (n - 1)) =
      fun k : ℕ ↦ berG11Stationary p q (k + 1) 0 *
        (p * (1 - q 1) * serviceTail q (n - 2)) := by
    ext k
    rw [berG11Stationary_rel_idle p q (by omega) (by omega),
      show n + k - (n - 1) = k + 1 by omega, show n - 1 - 1 = n - 2 by omega]
  have hmul := (hasSum_berG11Stationary_idle hp0 hp1 hq1_pos hq_sum hq1).mul_right
    (p * (1 - q 1) * serviceTail q (n - 2))
  have hval : (1 / berG11NormDenom p q) * (p * (1 - q 1) * serviceTail q (n - 2)) =
      (p * (1 - q 1) * serviceTail q (n - 2)) / berG11NormDenom p q := by ring
  rwa [← hfun, hval] at hmul

theorem berG11Stationary_summable_comp {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ ↦ berG11Stationary p q (n + k) (n - 1)) :=
  (hasSum_berG11Stationary_comp hp0 hp1 hq1_pos hq_sum hq1 hn).summable

theorem tsum_berG11Stationary_comp {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    {n : ℕ} (hn : 2 ≤ n) :
    (∑' k : ℕ, berG11Stationary p q (n + k) (n - 1)) =
      (p * (1 - q 1) * serviceTail q (n - 2)) / berG11NormDenom p q :=
  (hasSum_berG11Stationary_comp hp0 hp1 hq1_pos hq_sum hq1 hn).tsum_eq

private theorem berG11Stationary_balance_succ_succ (p : ℝ) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    berG11Stationary p q n m =
      berG11Stationary p q (n - 1) (m - 1) * condServiceContProb q (m - 1) := by
  rw [berG11Stationary_of_pos_of_lt p q (by omega) hmn,
    berG11Stationary_of_pos_of_lt p q (by omega) (by omega),
    show n - 1 - (m - 1) = n - m by omega, show m - 1 - 1 = m - 2 by omega]
  have hcont := condServiceContProb_mul_serviceTail_eq hq_nonneg hq_sum (by omega : 1 ≤ m - 1)
  rw [show m - 1 - 1 = m - 2 by omega] at hcont
  calc
    (p ^ 2 * q 1 * (1 - q 1) * berG11AuxF p q (n - m) * serviceTail q (m - 1)) /
        berG11NormDenom p q
      = (p ^ 2 * q 1 * (1 - q 1) * berG11AuxF p q (n - m) *
          (condServiceContProb q (m - 1) * serviceTail q (m - 2))) / berG11NormDenom p q := by
        rw [hcont]
    _ = ((p ^ 2 * q 1 * (1 - q 1) * berG11AuxF p q (n - m) * serviceTail q (m - 2)) /
          berG11NormDenom p q) * condServiceContProb q (m - 1) := by ring

private theorem berG11Stationary_balance_one (p : ℝ) {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {n : ℕ} (hn : 2 ≤ n) :
    berG11Stationary p q n 1 = berG11Stationary p q (n - 1) 0 * (p * serviceTail q 1) := by
  rw [berG11Stationary_of_pos_of_lt p q Nat.zero_lt_one hn,
    berG11Stationary_zero_of_one_le p q (by omega), Nat.sub_self, serviceTail_zero hq1,
    serviceTail_one hq_sum hq1]
  ring

private theorem berG11Stationary_balance_zero {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {n : ℕ} (hn : 2 ≤ n) :
    berG11Stationary p q n 0 =
      berG11Stationary p q (n - 1) 0 * (1 - p) +
        (∑' k : ℕ, berG11Stationary p q (n + k) (n - 1)) * condServiceCompProb q (n - 1) := by
  have hn1 : 1 ≤ n - 1 := by omega
  have h1n : 1 ≤ n := by omega
  rw [berG11Stationary_zero_of_one_le p q h1n, berG11Stationary_zero_of_one_le p q hn1,
    tsum_berG11Stationary_comp hp0 hp1 hq1_pos hq_sum hq1 hn]
  have hsucc := berG11AuxF_succ p q hn1
  rw [Nat.sub_add_cancel h1n] at hsucc
  rw [hsucc]
  have hcomp := condServiceCompProb_mul_serviceTail_eq hq_nonneg hq_sum hn1
  rw [show n - 1 - 1 = n - 2 by omega] at hcomp
  have hterm : ((p * (1 - q 1) * serviceTail q (n - 2)) / berG11NormDenom p q) *
      condServiceCompProb q (n - 1) =
      (p * (1 - q 1) * q (n - 1)) / berG11NormDenom p q := by
    calc
      ((p * (1 - q 1) * serviceTail q (n - 2)) / berG11NormDenom p q) *
          condServiceCompProb q (n - 1)
        = (p * (1 - q 1) * (condServiceCompProb q (n - 1) * serviceTail q (n - 2))) /
            berG11NormDenom p q := by ring
      _ = (p * (1 - q 1) * q (n - 1)) / berG11NormDenom p q := by rw [hcomp]
  rw [hterm]
  have hq1_ne : q 1 ≠ 0 := ne_of_gt hq1_pos
  field_simp

private theorem berG11Stationary_balance_one_zero {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    berG11Stationary p q 1 0 = (∑' k : ℕ, berG11Stationary p q (k + 1) 0) * (p * q 1) := by
  rw [berG11Stationary_zero_of_one_le p q le_rfl, berG11AuxF_one,
    tsum_berG11Stationary_idle hp0 hp1 hq1_pos hq_sum hq1]
  ring

/-- Existence part of the general stationary distribution theorem: the closed-form distribution
`berG11Stationary p q` satisfies `IsStationaryDistribution p q`. -/
theorem berG11Stationary_isStationaryDistribution {p : ℝ} {q : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    IsStationaryDistribution p q (berG11Stationary p q) := by
  rw [isStationaryDistribution_iff_balance_equations p q (berG11Stationary p q)
    (berG11Stationary_summable_idle hp0 hp1 hq1_pos hq_sum hq1)
    (fun _ hn ↦ berG11Stationary_summable_comp hp0 hp1 hq1_pos hq_sum hq1 hn)]
  refine ⟨fun _ _ hnm ↦ berG11Stationary_eq_zero_of_le p q hnm, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ hm hmn ↦ berG11Stationary_balance_succ_succ p hq_nonneg hq_sum hm hmn
  · exact fun _ hn ↦ berG11Stationary_balance_one p hq_sum hq1 hn
  · exact fun _ hn ↦ berG11Stationary_balance_zero hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 hn
  · exact berG11Stationary_balance_one_zero hp0 hp1 hq1_pos hq_sum hq1

/-- Total probability normalization for `berG11Stationary`: the closed-form stationary weights
sum to $1$ over $\mathbb{N} \times \mathbb{N}$ whenever the mean service time is finite. -/
theorem berG11Stationary_hasSum_one {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (fun s : ℕ × ℕ ↦ berG11Stationary p q s.1 s.2) 1 := by
  let ψ : ℕ × ℕ → ℕ × ℕ := fun mk ↦ (mk.1 + 1 + mk.2, mk.1)
  have hψ_inj : Function.Injective ψ := fun ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h ↦ by
    have hm : m₁ = m₂ := congrArg Prod.snd h
    have hk : m₁ + 1 + k₁ = m₂ + 1 + k₂ := congrArg Prod.fst h
    exact Prod.ext hm (by omega)
  rw [← hψ_inj.hasSum_iff]
  · let u : ℕ → ℝ := fun k ↦ berG11Stationary p q (k + 1) 0
    let v : ℕ → ℝ := fun m ↦ if m = 0 then 1 else p * (1 - q 1) * serviceTail q (m - 1)
    have hu : HasSum u (1 / berG11NormDenom p q) :=
      hasSum_berG11Stationary_idle hp0 hp1 hq1_pos hq_sum hq1
    have hv_succ : HasSum (fun r : ℕ ↦ v (r + 1)) (berG11NormDenom p q - 1) := by
      have hv_eq : (fun r : ℕ ↦ v (r + 1)) =
          fun r : ℕ ↦ (p * (1 - q 1)) * serviceTail q r := by ext r; simp [v]
      have hsub : berG11NormDenom p q - 1 = (p * (1 - q 1)) * ∑' r : ℕ, serviceTail q r := by
        rw [berG11NormDenom_def]; ring
      rw [hv_eq, hsub]
      exact htail_sum.hasSum.mul_left (p * (1 - q 1))
    have hv : HasSum v (berG11NormDenom p q) := by
      rw [← hasSum_nat_add_iff' 1]
      have hv0 : ∑ i ∈ Finset.range 1, v i = 1 := by simp [v]
      rwa [hv0]
    have hu_nonneg : 0 ≤ u := fun k ↦
      berG11Stationary_nonneg (le_of_lt hp0) hp1 hq1_pos hq_nonneg hq1 (k + 1) 0
    have hv_nonneg : 0 ≤ v := fun m ↦ by
      dsimp [v]; split_ifs
      · exact zero_le_one
      · exact mul_nonneg (mul_nonneg (le_of_lt hp0)
          (sub_nonneg.mpr (q_one_le_one hq_nonneg hq1))) (serviceTail_nonneg hq_nonneg (m - 1))
    have hprod := hv.mul hu (hv.summable.mul_of_nonneg hu.summable hv_nonneg hu_nonneg)
    have hD_ne : berG11NormDenom p q ≠ 0 :=
      berG11NormDenom_ne_zero (le_of_lt hp0) hq_nonneg hq1
    have hmul_one : berG11NormDenom p q * (1 / berG11NormDenom p q) = 1 := by field_simp
    have hfun : ((fun s : ℕ × ℕ ↦ berG11Stationary p q s.1 s.2) ∘ ψ) =
        fun mk : ℕ × ℕ ↦ v mk.1 * u mk.2 := by
      ext ⟨m, k⟩
      by_cases hm0 : m = 0
      · subst hm0; simp [ψ, u, v, Nat.add_comm]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        dsimp [ψ, u, v]
        split_ifs
        rw [berG11Stationary_rel_idle p q hm1 (by omega), show m + 1 + k - m = k + 1 by omega]
        ring
    rw [hmul_one] at hprod; rwa [hfun]
  · intro ⟨n, m⟩ hmem
    have hnm : n ≤ m := by
      by_contra hlt
      exact hmem ⟨(m, n - m - 1), Prod.ext (by dsimp [ψ]; omega) rfl⟩
    exact berG11Stationary_eq_zero_of_le p q hnm

theorem tsum_berG11Stationary_eq_one {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    (∑' s : ℕ × ℕ, berG11Stationary p q s.1 s.2) = 1 :=
  (berG11Stationary_hasSum_one hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).tsum_eq

/-- Restriction of `berG11Stationary` to the valid `AgeState` space sums to $1$. -/
theorem hasSum_berG11Stationary_ageState {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (fun s : AgeState ↦ berG11Stationary p q s.aoi s.packetAge) 1 := by
  have hcomp : (fun s : AgeState ↦ berG11Stationary p q s.aoi s.packetAge) =
      (fun x : ℕ × ℕ ↦ berG11Stationary p q x.1 x.2) ∘ AgeState.toProd := by
    ext s; simp only [Function.comp_apply, AgeState.toProd_def]
  rw [hcomp, AgeState.toProd_injective.hasSum_iff]
  · exact berG11Stationary_hasSum_one hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum
  · intro ⟨n, m⟩ hmem
    have hnm : n ≤ m := by
      by_contra hlt; exact hmem ⟨⟨n, m, Nat.lt_of_not_le hlt⟩, AgeState.toProd_def _⟩
    exact berG11Stationary_eq_zero_of_le p q hnm

/-- Stationary probability mass function on `AgeState` for the $\mathrm{Ber/G/1/1}$ queue. -/
noncomputable def berG11StationaryPMF (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) : PMF AgeState :=
  pmfOfReal (fun s : AgeState ↦ berG11Stationary p q s.aoi s.packetAge)
    (fun s ↦ berG11Stationary_nonneg (le_of_lt hp0) hp1 hq1_pos hq_nonneg hq1 s.aoi s.packetAge)
    (hasSum_berG11Stationary_ageState hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum)

@[simp, grind =]
theorem berG11StationaryPMF_apply (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) (s : AgeState) :
    berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum s =
      ENNReal.ofReal (berG11Stationary p q s.aoi s.packetAge) :=
  pmfOfReal_apply _ _ _ s

private theorem summable_berG11Stationary_mul_transition {p : ℝ} {q : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (t : AgeState) :
    Summable (fun s : ℕ × ℕ ↦
      berG11Stationary p q s.1 s.2 * berG11Transition p q s.1 s.2 t.aoi t.packetAge) := by
  have hstat := berG11Stationary_isStationaryDistribution hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
  rw [isStationaryDistribution_iff] at hstat
  have hzero := hstat.1
  have hpa : t.packetAge = 0 ∨ t.packetAge = 1 ∨ 2 ≤ t.packetAge := by omega
  rcases hpa with hm0 | hm1 | hm2
  · have h_aoi : 1 ≤ t.aoi := t.one_le_aoi
    rcases eq_or_lt_of_le h_aoi with hn1 | hn2
    · have h_has := hasSum_mul_berG11Transition_one_zero p q (berG11Stationary p q)
        hzero (berG11Stationary_summable_idle hp0 hp1 hq1_pos hq_sum hq1)
      simpa only [← hn1, hm0] using h_has.summable
    · have h_has := hasSum_mul_berG11Transition_zero p q (berG11Stationary p q) hzero
        hn2 (berG11Stationary_summable_comp hp0 hp1 hq1_pos hq_sum hq1 hn2)
      simpa only [hm0] using h_has.summable
  · refine summable_of_ne_finset_zero (s := {(t.aoi - 1, 0)}) (fun ⟨a, b⟩ hs ↦ ?_)
    have hne : (a, b) ≠ (t.aoi - 1, 0) := Finset.notMem_singleton.mp hs
    have htr : berG11Transition p q a b t.aoi t.packetAge = 0 := by
      by_cases hba : b < a
      · by_cases hb0 : b = 0
        · subst hb0
          have ha_ne : a ≠ t.aoi - 1 := fun h ↦ hne (Prod.ext h rfl)
          have h_aoi : 1 ≤ t.aoi := t.one_le_aoi
          have ha1 : t.aoi ≠ a + 1 := by omega
          rw [hm1, berG11Transition_def]
          simp [hba, ha1]
        · rw [hm1, berG11Transition_def]
          simp [hba, hb0]
      · exact berG11Transition_eq_zero_of_le p q (Nat.not_lt.mp hba) t.aoi t.packetAge
    dsimp; rw [htr, mul_zero]
  · refine summable_of_ne_finset_zero (s := {(t.aoi - 1, t.packetAge - 1)}) (fun ⟨a, b⟩ hs ↦ ?_)
    have hne : (a, b) ≠ (t.aoi - 1, t.packetAge - 1) := Finset.notMem_singleton.mp hs
    have htr : berG11Transition p q a b t.aoi t.packetAge = 0 := by
      rw [berG11Transition_def]
      split_ifs <;> first | rfl | omega | (exfalso; apply hne; ext <;> omega)
    dsimp; rw [htr, mul_zero]

/-- Invariance of `berG11StationaryPMF` under one Markov transition step `berG11PMF`. -/
theorem berG11StationaryPMF_bind_berG11PMF (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0) :
    (berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).bind
        (berG11PMF p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1 htail) =
      berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum := by
  ext t
  rw [PMF.bind_apply, berG11StationaryPMF_apply]
  let g : ℕ × ℕ → ℝ := fun s ↦
    berG11Stationary p q s.1 s.2 * berG11Transition p q s.1 s.2 t.aoi t.packetAge
  have hg_nonneg : ∀ s : ℕ × ℕ, 0 ≤ g s := fun s ↦
    mul_nonneg (berG11Stationary_nonneg (le_of_lt hp0) hp1 hq1_pos hq_nonneg hq1 s.1 s.2)
      (berG11Transition_nonneg (le_of_lt hp0) hp1 hq_nonneg s.1 s.2 t.aoi t.packetAge)
  have hstat := berG11Stationary_isStationaryDistribution hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
  rw [isStationaryDistribution_iff] at hstat
  have ⟨hstat_zero, hstat_bal⟩ := hstat
  have hg_sum : Summable g :=
    summable_berG11Stationary_mul_transition hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 t
  have hg_age_sum : Summable (fun s : AgeState ↦ g s.toProd) :=
    hg_sum.comp_injective AgeState.toProd_injective
  have htsum_eq : (∑' s : AgeState, g s.toProd) = berG11Stationary p q t.aoi t.packetAge := by
    have h1 : (∑' s : AgeState, g s.toProd) = ∑' s : ℕ × ℕ, g s := by
      refine AgeState.toProd_injective.tsum_eq (fun ⟨a, b⟩ hne ↦ ?_)
      have hab : b < a := by
        by_contra hle; exact hne (mul_eq_zero_of_left (hstat_zero a b (Nat.not_lt.mp hle)) _)
      exact ⟨⟨a, b, hab⟩, AgeState.toProd_def _⟩
    rw [h1]; exact (hstat_bal t.aoi t.packetAge t.packetAge_lt_aoi).symm
  have hterm : (fun s : AgeState ↦
      berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum s *
        berG11PMF p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1 htail s t) =
      fun s : AgeState ↦ ENNReal.ofReal (g s.toProd) := by
    ext s
    rw [berG11StationaryPMF_apply, berG11PMF_apply, ← ENNReal.ofReal_mul
      (berG11Stationary_nonneg (le_of_lt hp0) hp1 hq1_pos hq_nonneg hq1 s.aoi s.packetAge)]
    simp only [g, AgeState.toProd_def]
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (f := fun s : AgeState ↦ g s.toProd)
    (fun s ↦ hg_nonneg s.toProd) hg_age_sum, htsum_eq]

/-- Invariance of the stationary probability measure `(berG11StationaryPMF ...).toMeasure` under
composition with the Markov transition kernel `berG11Kernel`. -/
theorem berG11Kernel_comp_stationaryPMF (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0) :
    berG11Kernel p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1 htail ∘ₘ
        (berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).toMeasure =
      (berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
  rw [berG11Kernel_def, ← PMF.toMeasure_bind,
    berG11StationaryPMF_bind_berG11PMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum htail]

/-- Stationarity of the discrete-time age-state Markov process: starting from the stationary
distribution `(berG11StationaryPMF ...).toMeasure`, the time-$k$ marginal law of
`berG11ProcessLaw` equals `(berG11StationaryPMF ...).toMeasure` for every $k \in \mathbb{N}$. -/
theorem berG11ProcessLaw_map_eval_stationary (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0) (k : ℕ) :
    (berG11ProcessLaw p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1 htail
        (berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).toMeasure).map
        (fun ω : ℕ → AgeState ↦ ω k) =
      (berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
  rw [berG11ProcessLaw_def]
  induction k with
  | zero => exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
  | succ k ih =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ, ih]
    exact berG11Kernel_comp_stationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum htail

/-! ## Appendix A: Algebraic Derivation and Uniqueness of the Stationary Distribution -/

/-- For any stationary distribution $\pi$ of the $\mathrm{Ber/G/1/1}$ queue, busy-state
probabilities reduce to idle-state probabilities via
$\pi_{(n, m)} = \pi_{(n - m, 0)} p (1 - q_1) \Pr\{B > m - 1\}$ for all $n > m \ge 1$. -/
theorem isStationaryDistribution_rel_idle {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    ∀ m n : ℕ, 1 ≤ m → m < n →
      π n m = π (n - m) 0 * (p * (1 - q 1) * serviceTail q (m - 1)) := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m ih =>
    intro n hm hmn
    rcases eq_or_lt_of_le hm with hm1 | hgt
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [stationary_eq_one hπ (by omega), serviceTail_one hq_sum hq1, serviceTail_zero hq1]
      ring
    · have hm_ge : 1 ≤ m := by omega
      rw [stationary_eq_succ_succ hπ (by omega) hmn, Nat.add_sub_cancel,
        ih (n - 1) hm_ge (by omega), show n - 1 - m = n - (m + 1) by omega]
      have hcont := condServiceContProb_mul_serviceTail_eq hq_nonneg hq_sum hm_ge
      calc
        π (n - (m + 1)) 0 * (p * (1 - q 1) * serviceTail q (m - 1)) * condServiceContProb q m
          = π (n - (m + 1)) 0 * (p * (1 - q 1) *
              (condServiceContProb q m * serviceTail q (m - 1))) := by ring
        _ = π (n - (m + 1)) 0 * (p * (1 - q 1) * serviceTail q m) := by rw [hcont]

/-- Total idle probability from the fourth stationary balance equation:
$\sum_{k = 1}^{\infty} \pi_{(k, 0)} = \frac{\pi_{(1, 0)}}{p q_1}$. -/
theorem isStationaryDistribution_tsum_idle_eq {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) (hp0 : 0 < p) (hq1_pos : 0 < q 1)
    (hsum : Summable (fun k : ℕ ↦ π (k + 1) 0)) :
    (∑' k : ℕ, π (k + 1) 0) = π 1 0 / (p * q 1) := by
  have h10 := stationary_eq_one_zero hπ hsum
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hq1_ne : q 1 ≠ 0 := ne_of_gt hq1_pos
  field_simp; linarith

/-- Recursive formula for idle-state stationary probabilities: for $n \ge 2$,
$\pi_{(n, 0)} = \pi_{(n - 1, 0)} (1 - p) + \frac{1 - q_1}{q_1} \pi_{(1, 0)} q_{n - 1}$. -/
theorem isStationaryDistribution_idle_recurrence {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) (hp0 : 0 < p) (hq1_pos : 0 < q 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (hsum_idle : Summable (fun k : ℕ ↦ π (k + 1) 0))
    (hsum_comp : ∀ n : ℕ, 2 ≤ n → Summable (fun k : ℕ ↦ π (n + k) (n - 1)))
    {n : ℕ} (hn : 2 ≤ n) :
    π n 0 = π (n - 1) 0 * (1 - p) + ((1 - q 1) * π 1 0 / q 1) * q (n - 1) := by
  rw [stationary_eq_zero hπ hn (hsum_comp n hn)]
  have hcol : (fun k : ℕ ↦ π (n + k) (n - 1)) =
      fun k : ℕ ↦ π (k + 1) 0 * (p * (1 - q 1) * serviceTail q (n - 2)) := by
    ext k
    rw [isStationaryDistribution_rel_idle hπ hq_nonneg hq_sum hq1 (n - 1) (n + k)
      (by omega) (by omega), show n + k - (n - 1) = k + 1 by omega,
      show n - 1 - 1 = n - 2 by omega]
  rw [hcol, hsum_idle.tsum_mul_right,
    isStationaryDistribution_tsum_idle_eq hπ hp0 hq1_pos hsum_idle]
  have hcomp := condServiceCompProb_mul_serviceTail_eq hq_nonneg hq_sum (by omega : 1 ≤ n - 1)
  rw [show n - 1 - 1 = n - 2 by omega] at hcomp
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hq1_ne : q 1 ≠ 0 := ne_of_gt hq1_pos
  calc
    π (n - 1) 0 * (1 - p) +
        (π 1 0 / (p * q 1)) * (p * (1 - q 1) * serviceTail q (n - 2)) *
          condServiceCompProb q (n - 1)
      = π (n - 1) 0 * (1 - p) +
          ((1 - q 1) * π 1 0 / q 1) *
            (condServiceCompProb q (n - 1) * serviceTail q (n - 2)) := by field_simp
    _ = π (n - 1) 0 * (1 - p) + ((1 - q 1) * π 1 0 / q 1) * q (n - 1) := by rw [hcomp]

/-- Closed-form expression for idle-state probabilities in terms of $\pi_{(1, 0)}$ and $F(p, n)$:
for all $n \ge 1$, $\pi_{(n, 0)} = \pi_{(1, 0)} F(p, n)$. -/
theorem isStationaryDistribution_idle_eq_mul_auxF {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) (hp0 : 0 < p) (hq1_pos : 0 < q 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (hsum_idle : Summable (fun k : ℕ ↦ π (k + 1) 0))
    (hsum_comp : ∀ n : ℕ, 2 ≤ n → Summable (fun k : ℕ ↦ π (n + k) (n - 1))) :
    ∀ n : ℕ, 1 ≤ n → π n 0 = π 1 0 * berG11AuxF p q n := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with hn1 | hgt
    · have hn0 : n = 0 := by omega
      subst hn0; rw [berG11AuxF_one, mul_one]
    · have hn_ge : 1 ≤ n := by omega
      rw [isStationaryDistribution_idle_recurrence hπ hp0 hq1_pos hq_nonneg hq_sum hq1
        hsum_idle hsum_comp (by omega), Nat.add_sub_cancel, ih hn_ge, berG11AuxF_succ p q hn_ge]
      ring

/-- Determination of $\pi_{(1, 0)}$ from total probability normalization:
$\pi_{(1, 0)} = \frac{p q_1}{D}$. -/
theorem isStationaryDistribution_one_zero_eq {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) (hπ_sum : HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2) 1)
    (hp0 : 0 < p) (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    π 1 0 = (p * q 1) / berG11NormDenom p q := by
  have hπ_zero := ((isStationaryDistribution_iff p q π).mp hπ).1
  let ψ : ℕ × ℕ → ℕ × ℕ := fun mk ↦ (mk.1 + 1 + mk.2, mk.1)
  have hψ_inj : Function.Injective ψ := fun ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h ↦ by
    have hm : m₁ = m₂ := congrArg Prod.snd h
    have hk : m₁ + 1 + k₁ = m₂ + 1 + k₂ := congrArg Prod.fst h
    exact Prod.ext hm (by omega)
  have hψ_has : HasSum (fun mk : ℕ × ℕ ↦ π (mk.1 + 1 + mk.2) mk.1) 1 := by
    change HasSum ((fun s : ℕ × ℕ ↦ π s.1 s.2) ∘ ψ) 1
    rw [hψ_inj.hasSum_iff]
    · exact hπ_sum
    · intro ⟨n, m⟩ hmem
      have hnm : n ≤ m := by
        by_contra hlt; exact hmem ⟨(m, n - m - 1), Prod.ext (by dsimp [ψ]; omega) rfl⟩
      exact hπ_zero n m hnm
  have hrow_sum : ∀ m : ℕ, Summable (fun k : ℕ ↦ π (m + 1 + k) m) :=
    fun m ↦ hψ_has.summable.prod_factor m
  have hcol_has : HasSum (fun m : ℕ ↦ ∑' k : ℕ, π (m + 1 + k) m) 1 :=
    HasSum.prod_fiberwise hψ_has (fun m ↦ (hrow_sum m).hasSum)
  have hsum_idle : Summable (fun k : ℕ ↦ π (k + 1) 0) := by
    simpa only [Nat.zero_add, add_comm] using hrow_sum 0
  have hidle_eq : (∑' k : ℕ, π (0 + 1 + k) 0) = π 1 0 / (p * q 1) := by
    have hshift : (fun k : ℕ ↦ π (0 + 1 + k) 0) = fun k : ℕ ↦ π (k + 1) 0 := by
      ext k; simp [Nat.add_comm]
    rw [hshift]; exact isStationaryDistribution_tsum_idle_eq hπ hp0 hq1_pos hsum_idle
  have hshift_has : HasSum (fun r : ℕ ↦ ∑' k : ℕ, π ((r + 1) + 1 + k) (r + 1))
      (1 - π 1 0 / (p * q 1)) := by
    rw [← hasSum_nat_add_iff' 1] at hcol_has
    simpa only [Finset.sum_range_one, hidle_eq] using hcol_has
  have htail_coef :
      (fun r : ℕ ↦ ∑' k : ℕ, π ((r + 1) + 1 + k) (r + 1)) =
        fun r : ℕ ↦ (π 1 0 / (p * q 1)) * (p * (1 - q 1)) * serviceTail q r := by
    ext r
    have hinner : (fun k : ℕ ↦ π ((r + 1) + 1 + k) (r + 1)) =
        fun k : ℕ ↦ π (k + 1) 0 * (p * (1 - q 1) * serviceTail q r) := by
      ext k
      rw [isStationaryDistribution_rel_idle hπ hq_nonneg hq_sum hq1 (r + 1) ((r + 1) + 1 + k)
        (Nat.le_add_left 1 r) (by omega),
        show r + 1 + 1 + k - (r + 1) = k + 1 by omega, Nat.add_sub_cancel]
    rw [hinner, hsum_idle.tsum_mul_right,
      isStationaryDistribution_tsum_idle_eq hπ hp0 hq1_pos hsum_idle]
    ring
  have htail_has : HasSum (fun r : ℕ ↦ ∑' k : ℕ, π ((r + 1) + 1 + k) (r + 1))
      ((π 1 0 / (p * q 1)) * (p * (1 - q 1)) * ∑' r : ℕ, serviceTail q r) := by
    rw [htail_coef]; exact htail_sum.hasSum.mul_left _
  have heq := hshift_has.unique htail_has
  have hD_eq : (π 1 0 / (p * q 1)) * berG11NormDenom p q = 1 := by
    rw [berG11NormDenom_def]; linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hq1_ne : q 1 ≠ 0 := ne_of_gt hq1_pos
  have hD_ne : berG11NormDenom p q ≠ 0 :=
    berG11NormDenom_ne_zero (le_of_lt hp0) hq_nonneg hq1
  field_simp at hD_eq ⊢; linarith

/-- Uniqueness of the stationary distribution: any summable normalized stationary distribution
$\pi$ satisfying `IsStationaryDistribution p q π` coincides everywhere with `berG11Stationary p q`.
-/
theorem eq_berG11Stationary_of_isStationaryDistribution {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) (hπ_sum : HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2) 1)
    (hp0 : 0 < p) (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    ∀ n m : ℕ, π n m = berG11Stationary p q n m := by
  have hπ_zero := ((isStationaryDistribution_iff p q π).mp hπ).1
  have hsum_idle : Summable (fun k : ℕ ↦ π (k + 1) 0) := by
    let f₁ : ℕ → ℕ × ℕ := fun k ↦ (k + 1, 0)
    have hf₁ : Function.Injective f₁ := fun k₁ k₂ h ↦ by
      have hk : k₁ + 1 = k₂ + 1 := congrArg Prod.fst h; omega
    exact hπ_sum.summable.comp_injective hf₁
  have hsum_comp : ∀ n : ℕ, 2 ≤ n → Summable (fun k : ℕ ↦ π (n + k) (n - 1)) := fun n _ ↦ by
    let f₂ : ℕ → ℕ × ℕ := fun k ↦ (n + k, n - 1)
    have hf₂ : Function.Injective f₂ := fun k₁ k₂ h ↦ by
      have hk : n + k₁ = n + k₂ := congrArg Prod.fst h; omega
    exact hπ_sum.summable.comp_injective hf₂
  have h10 :=
    isStationaryDistribution_one_zero_eq hπ hπ_sum hp0 hq1_pos hq_nonneg hq_sum hq1 htail_sum
  have hidle : ∀ n : ℕ, 1 ≤ n → π n 0 = berG11Stationary p q n 0 := fun n hn ↦ by
    rw [isStationaryDistribution_idle_eq_mul_auxF hπ hp0 hq1_pos hq_nonneg hq_sum hq1
      hsum_idle hsum_comp n hn, h10, berG11Stationary_zero_of_one_le p q hn]
    ring
  intro n m
  by_cases hmn : m < n
  · rcases m with _ | m'
    · exact hidle n hmn
    · have hm1 : 1 ≤ m' + 1 := Nat.le_add_left 1 m'
      rw [isStationaryDistribution_rel_idle hπ hq_nonneg hq_sum hq1 (m' + 1) n hm1 hmn,
        hidle (n - (m' + 1)) (by omega), berG11Stationary_rel_idle p q hm1 hmn]
  · have hnm : n ≤ m := Nat.not_lt.mp hmn
    rw [hπ_zero n m hnm, berG11Stationary_eq_zero_of_le p q hnm]

/-- Existence and uniqueness of the stationary probability distribution for the general
$\mathrm{Ber/G/1/1}$ queue: there exists a unique normalized stationary distribution on
$\mathbb{N} \times \mathbb{N}$, namely `berG11Stationary p q`. -/
theorem existsUnique_isStationaryDistribution {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    ∃! π : ℕ → ℕ → ℝ,
      IsStationaryDistribution p q π ∧ HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2) 1 := by
  refine ⟨berG11Stationary p q,
    ⟨berG11Stationary_isStationaryDistribution hp0 hp1 hq1_pos hq_nonneg hq_sum hq1,
      berG11Stationary_hasSum_one hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum⟩, ?_⟩
  intro π ⟨hπ, hπ_sum⟩
  ext n m
  exact eq_berG11Stationary_of_isStationaryDistribution hπ hπ_sum hp0 hq1_pos hq_nonneg
    hq_sum hq1 htail_sum n m

/-- Total probability normalization for `berG11Stationary` under finite mean service time: the
closed-form stationary weights sum to $1$ over $\mathbb{N} \times \mathbb{N}$ whenever
$\sum_{n = 0}^{\infty} (n + 1) q_{n + 1}$ is summable. -/
theorem berG11Stationary_hasSum_one_of_summable_mean {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (hmean_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q (n + 1))) :
    HasSum (fun s : ℕ × ℕ ↦ berG11Stationary p q s.1 s.2) 1 :=
  berG11Stationary_hasSum_one hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
    (summable_serviceTail_of_summable_mean hq_nonneg hq_sum hmean_sum)

/-- Existence and uniqueness of the stationary probability distribution for the general
$\mathrm{Ber/G/1/1}$ queue under finite mean service time: there exists a unique normalized
stationary distribution on $\mathbb{N} \times \mathbb{N}$, namely `berG11Stationary p q`. -/
theorem existsUnique_isStationaryDistribution_of_summable_mean {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (hmean_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q (n + 1))) :
    ∃! π : ℕ → ℕ → ℝ,
      IsStationaryDistribution p q π ∧ HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2) 1 :=
  existsUnique_isStationaryDistribution hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
    (summable_serviceTail_of_summable_mean hq_nonneg hq_sum hmean_sum)

/-! ## Marginal Stationary AoI Distribution and CDF (Corollary 1) -/

/-- Decomposition of the marginal stationary AoI probability at $n$ into the idle component and
busy-state sum: $\Pr\{\Delta = n\} = \pi_{(n, 0)} + \sum_{m = 1}^{n - 1} \pi_{(n, m)}$. -/
theorem berG11AoIPMF_eq_stationary_sum (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    berG11AoIPMF p q n =
      berG11Stationary p q n 0 + ∑ m ∈ Finset.Ico 1 n, berG11Stationary p q n m := by
  rcases n with _ | k
  · simp [berG11AoIPMF_zero]
  · rw [berG11AoIPMF_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k)]

/-- Explicit closed-form formula for the stationary marginal AoI distribution:
$\Pr\{\Delta = n\} = \frac{p q_1 F(p, n) + p^2 q_1 (1 - q_1) \sum_{m = 1}^{n - 1}
F(p, n - m) \Pr\{B > m - 1\}}{D}$. -/
theorem berG11AoIPMF_eq (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    berG11AoIPMF p q n =
      (p * q 1 * berG11AuxF p q n +
        p ^ 2 * q 1 * (1 - q 1) *
          ∑ m ∈ Finset.Ico 1 n, berG11AuxF p q (n - m) * serviceTail q (m - 1)) /
        berG11NormDenom p q := by
  rcases n with _ | k
  · simp [berG11AoIPMF_zero, berG11AuxF_zero]
  · rw [berG11AoIPMF_eq_stationary_sum,
      berG11Stationary_zero_of_one_le p q (Nat.le_add_left 1 k)]
    have hterm : (∑ m ∈ Finset.Ico 1 (k + 1), berG11Stationary p q (k + 1) m) =
        (p ^ 2 * q 1 * (1 - q 1) *
          ∑ m ∈ Finset.Ico 1 (k + 1), berG11AuxF p q (k + 1 - m) * serviceTail q (m - 1)) /
          berG11NormDenom p q := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun m hm ↦ ?_)
      have hm_mem := Finset.mem_Ico.mp hm
      rw [berG11Stationary_of_pos_of_lt p q hm_mem.1 hm_mem.2]
      ring
    rw [hterm, ← add_div]

/-- Shifted range form of the stationary marginal AoI probability:
$\Pr\{\Delta = n\} = \frac{p q_1 F(p, n) + p^2 q_1 (1 - q_1) \sum_{m = 0}^{n - 2}
F(p, n - (m + 1)) \Pr\{B > m\}}{D}$. -/
theorem berG11AoIPMF_eq_range (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    berG11AoIPMF p q n =
      (p * q 1 * berG11AuxF p q n +
        p ^ 2 * q 1 * (1 - q 1) *
          ∑ m ∈ Finset.range (n - 1), berG11AuxF p q (n - (m + 1)) * serviceTail q m) /
        berG11NormDenom p q := by
  rw [berG11AoIPMF_eq]
  rcases n with _ | k
  · simp
  · rw [Nat.add_sub_cancel, ← Nat.zero_add 1, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm]

/-- Stationary marginal probability that the AoI equals $1$: $\Pr\{\Delta = 1\} = p q_1 / D$. -/
theorem berG11AoIPMF_one (p : ℝ) (q : ℕ → ℝ) :
    berG11AoIPMF p q 1 = (p * q 1) / berG11NormDenom p q := by
  rw [berG11AoIPMF_eq, berG11AuxF_one]; simp

/-- Nonnegativity of the stationary marginal AoI distribution `berG11AoIPMF p q n`. -/
theorem berG11AoIPMF_nonneg {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (n : ℕ) :
    0 ≤ berG11AoIPMF p q n := by
  rw [berG11AoIPMF_def]
  exact Finset.sum_nonneg (fun m _ ↦ berG11Stationary_nonneg hp0 hp1 hq1_pos hq_nonneg hq1 n m)

/-- Column-sum representation of `berG11AoIPMF p q n` over all $m \in \mathbb{N}$. -/
theorem tsum_berG11Stationary_row (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    (∑' m : ℕ, berG11Stationary p q n m) = berG11AoIPMF p q n := by
  rw [berG11AoIPMF_def]
  exact tsum_eq_sum (fun m hm ↦
    berG11Stationary_eq_zero_of_le p q (Nat.not_lt.mp (Finset.mem_range.not.mp hm)))

/-- Total probability of the stationary marginal AoI distribution equals $1$:
$\sum_{n = 0}^{\infty} \Pr\{\Delta = n\} = 1$. -/
theorem hasSum_berG11AoIPMF {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (berG11AoIPMF p q) 1 := by
  have hprod := berG11Stationary_hasSum_one hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum
  refine HasSum.prod_fiberwise hprod (fun n ↦ ?_)
  rw [← tsum_berG11Stationary_row]
  exact (hprod.summable.prod_factor n).hasSum

theorem berG11AoIPMF_summable {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    Summable (berG11AoIPMF p q) :=
  (hasSum_berG11AoIPMF hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).summable

theorem tsum_berG11AoIPMF {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    (∑' n : ℕ, berG11AoIPMF p q n) = 1 :=
  (hasSum_berG11AoIPMF hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).tsum_eq

/-- Positive-support normalization $\sum_{n = 1}^{\infty} \Pr\{\Delta = n\} = 1$. -/
theorem hasSum_berG11AoIPMF_succ {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (fun k : ℕ ↦ berG11AoIPMF p q (k + 1)) 1 := by
  have h := hasSum_berG11AoIPMF hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum
  rw [← hasSum_nat_add_iff' 1] at h
  simpa only [Finset.sum_range_one, berG11AoIPMF_zero, sub_zero] using h

/-- Stationary marginal AoI distribution packaged as a `PMF ℕ`. -/
noncomputable def berG11AoIDist (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) : PMF ℕ :=
  pmfOfReal (berG11AoIPMF p q)
    (berG11AoIPMF_nonneg (le_of_lt hp0) hp1 hq1_pos hq_nonneg hq1)
    (hasSum_berG11AoIPMF hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum)

@[simp, grind =]
theorem berG11AoIDist_apply (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) (n : ℕ) :
    berG11AoIDist p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum n =
      ENNReal.ofReal (berG11AoIPMF p q n) :=
  pmfOfReal_apply _ _ _ n

/-- Pushforward of the stationary joint age-state PMF along the AoI projection `AgeState.aoi`
equals the marginal stationary AoI distribution `berG11AoIDist`. -/
theorem berG11StationaryPMF_map_aoi (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    (berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).map AgeState.aoi =
      berG11AoIDist p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum := by
  ext n
  rw [PMF.map_apply, berG11AoIDist_apply, berG11AoIPMF_def]
  let ι : Fin n → AgeState := fun m ↦ ⟨n, m.1, m.2⟩
  have hι_inj : Function.Injective ι := fun m₁ m₂ h ↦ Fin.ext (congrArg AgeState.packetAge h)
  rw [← hι_inj.tsum_eq (fun s hs ↦ by
      have hne : n = s.aoi := by
        by_contra h
        simp [h] at hs
      exact ⟨⟨s.packetAge, hne ▸ s.packetAge_lt_aoi⟩, AgeState.ext hne rfl⟩),
    tsum_fintype]
  trans ∑ m : Fin n, ENNReal.ofReal (berG11Stationary p q n m.1)
  · refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    simp [ι]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦
        berG11Stationary_nonneg (le_of_lt hp0) hp1 hq1_pos hq_nonneg hq1 n m.1),
      Fin.sum_univ_eq_sum_range]

/-- Stationary marginal AoI law along the discrete-time Markov process: starting from
`(berG11StationaryPMF ...).toMeasure`, the distribution of `(ω k).aoi` at every time slot
$k \in \mathbb{N}$ equals `(berG11AoIDist ...).toMeasure`. -/
theorem berG11ProcessLaw_map_aoi_stationary (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0) (k : ℕ) :
    (berG11ProcessLaw p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1 htail
        (berG11StationaryPMF p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).toMeasure).map
        (fun ω : ℕ → AgeState ↦ (ω k).aoi) =
      (berG11AoIDist p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
  have hcomp : (fun ω : ℕ → AgeState ↦ (ω k).aoi) =
      AgeState.aoi ∘ (fun ω : ℕ → AgeState ↦ ω k) := rfl
  rw [hcomp, ← MeasureTheory.Measure.map_map (measurable_of_countable AgeState.aoi)
      (measurable_pi_apply k),
    berG11ProcessLaw_map_eval_stationary p q hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum
      htail k,
    PMF.toMeasure_map AgeState.aoi _ (measurable_of_countable AgeState.aoi),
    berG11StationaryPMF_map_aoi]

/-- Cumulative AoI distribution function $\Pr\{\Delta \le k\} = \sum_{n = 1}^{k} \Pr\{\Delta = n\}$.
-/
theorem berG11AoICDF_eq_sum (p : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    berG11AoICDF p q k = ∑ n ∈ Finset.Icc 1 k, berG11AoIPMF p q n :=
  berG11AoICDF_def p q k

/-- Range-sum representation $\Pr\{\Delta \le k\} = \sum_{n = 0}^{k} \Pr\{\Delta = n\}$. -/
theorem berG11AoICDF_eq_sum_range (p : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    berG11AoICDF p q k = ∑ n ∈ Finset.range (k + 1), berG11AoIPMF p q n := by
  have hico : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  rw [berG11AoICDF_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k),
    berG11AoIPMF_zero, zero_add, hico]

/-- One-step recurrence for the cumulative AoI distribution:
$\Pr\{\Delta \le k + 1\} = \Pr\{\Delta \le k\} + \Pr\{\Delta = k + 1\}$. -/
theorem berG11AoICDF_succ (p : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    berG11AoICDF p q (k + 1) = berG11AoICDF p q k + berG11AoIPMF p q (k + 1) := by
  rw [berG11AoICDF_eq_sum_range, berG11AoICDF_eq_sum_range, Finset.sum_range_succ]

@[simp, grind =]
theorem berG11AoICDF_one (p : ℝ) (q : ℕ → ℝ) :
    berG11AoICDF p q 1 = (p * q 1) / berG11NormDenom p q := by
  rw [berG11AoICDF_succ, berG11AoICDF_zero, zero_add, berG11AoIPMF_one]

/-- Nonnegativity of the cumulative AoI distribution `berG11AoICDF p q k`. -/
theorem berG11AoICDF_nonneg {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (k : ℕ) :
    0 ≤ berG11AoICDF p q k := by
  rw [berG11AoICDF_def]
  exact Finset.sum_nonneg (fun n _ ↦ berG11AoIPMF_nonneg hp0 hp1 hq1_pos hq_nonneg hq1 n)

/-- Monotonicity of the cumulative AoI distribution $k \mapsto \Pr\{\Delta \le k\}$. -/
theorem berG11AoICDF_mono {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    Monotone (berG11AoICDF p q) := by
  refine monotone_nat_of_le_succ (fun k ↦ ?_)
  rw [berG11AoICDF_succ]
  exact le_add_of_nonneg_right (berG11AoIPMF_nonneg hp0 hp1 hq1_pos hq_nonneg hq1 (k + 1))

/-- Upper bound $\Pr\{\Delta \le k\} \le 1$ for the cumulative AoI distribution. -/
theorem berG11AoICDF_le_one {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) (k : ℕ) :
    berG11AoICDF p q k ≤ 1 := by
  rw [berG11AoICDF_eq_sum_range, ← tsum_berG11AoIPMF hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum]
  exact (berG11AoIPMF_summable hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum).sum_le_tsum
    (Finset.range (k + 1))
    (fun n _ ↦ berG11AoIPMF_nonneg (le_of_lt hp0) hp1 hq1_pos hq_nonneg hq1 n)

/-- Convergence of the cumulative AoI distribution to $1$ as the threshold $k \to \infty$:
$\lim_{k \to \infty} \Pr\{\Delta \le k\} = 1$. -/
theorem tendsto_berG11AoICDF {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    Tendsto (berG11AoICDF p q) atTop (nhds 1) := by
  have hsum := hasSum_berG11AoIPMF hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum
  have hten := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, ← berG11AoICDF_eq_sum_range] using hten

/-! ## Non-Degenerate Two-Point Service Benchmark Witness -/

/-- Two-point discrete service distribution taking values $1$ and $2$ with equal probability
$1 / 2$. -/
noncomputable def twoPointServiceProb (k : ℕ) : ℝ :=
  if k = 1 ∨ k = 2 then (1 : ℝ) / 2 else 0

theorem twoPointServiceProb_def (k : ℕ) :
    twoPointServiceProb k = if k = 1 ∨ k = 2 then (1 : ℝ) / 2 else 0 := by rfl

private theorem twoPointServiceProb_nonneg (k : ℕ) : 0 ≤ twoPointServiceProb k := by
  rw [twoPointServiceProb_def]; split_ifs <;> norm_num

private theorem twoPointServiceProb_summable : Summable twoPointServiceProb := by
  refine summable_of_ne_finset_zero (s := {1, 2}) (fun k hk ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [twoPointServiceProb_def]; split_ifs <;> first | rfl | omega

private theorem twoPointServiceProb_tsum_succ :
    (∑' k : ℕ, twoPointServiceProb (k + 1)) = 1 := by
  have hsum : (∑' k : ℕ, twoPointServiceProb (k + 1)) =
      ∑ k ∈ ({0, 1} : Finset ℕ), twoPointServiceProb (k + 1) := by
    refine tsum_eq_sum (fun k hk ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [twoPointServiceProb_def]; split_ifs <;> first | rfl | omega
  rw [hsum]; norm_num [twoPointServiceProb_def]

private theorem twoPointServiceProb_tail_summable :
    Summable (fun m : ℕ ↦ serviceTail twoPointServiceProb m) := by
  refine summable_of_ne_finset_zero (s := {0, 1}) (fun m hm ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  rw [serviceTail_def]
  have hzero : ∀ k : ℕ, twoPointServiceProb (m + 1 + k) = 0 := fun k ↦ by
    rw [twoPointServiceProb_def]; split_ifs <;> first | rfl | omega
  simp [hzero]

/-- Explicit benchmark verification of the paper's literal Equations (5)–(9) stationary equations at
arrival probability $p = 1/2$ and two-point service time $B \in \{1, 2\}$ ($q_1 = q_2 = 1/2$):
confirming joint satisfiability of the literal balance-equation hypotheses and evaluating the
literal denominator $D = 11/8$ and marginal AoI values $\Pr\{\Delta = 1\} = 2/11$ and
$\Pr\{\Delta = 2\} = 5/22$ (for the physical $\mathrm{Ber/G/1/1}$ queue, see
`counterexample_halfHalf_paper_vs_true` in `TrueBerG11Process.lean`, where $D^{\mathrm{phys}} =
5/4$ and $\Pr\{\Delta^{\mathrm{phys}} = 1\} = 1/5$). -/
theorem berG11_twoPoint_benchmark :
    (∃! π : ℕ → ℕ → ℝ,
        IsStationaryDistribution ((1 : ℝ) / 2) twoPointServiceProb π ∧
          HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2) 1) ∧
      berG11NormDenom ((1 : ℝ) / 2) twoPointServiceProb = 11 / 8 ∧
      berG11AoIPMF ((1 : ℝ) / 2) twoPointServiceProb 1 = 2 / 11 ∧
      berG11AoIPMF ((1 : ℝ) / 2) twoPointServiceProb 2 = 5 / 22 := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hq1_pos : 0 < twoPointServiceProb 1 := by norm_num [twoPointServiceProb_def]
  have hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ twoPointServiceProb k :=
    fun k _ ↦ twoPointServiceProb_nonneg k
  have hD : berG11NormDenom ((1 : ℝ) / 2) twoPointServiceProb = 11 / 8 := by
    rw [berG11NormDenom_eq_mean ((1 : ℝ) / 2) hq_nonneg twoPointServiceProb_summable
      twoPointServiceProb_tail_summable]
    have hmean : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * twoPointServiceProb (n + 1)) =
        ∑ n ∈ ({0, 1} : Finset ℕ), ((n + 1 : ℕ) : ℝ) * twoPointServiceProb (n + 1) := by
      refine tsum_eq_sum (fun n hn ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hzero : twoPointServiceProb (n + 1) = 0 := by
        rw [twoPointServiceProb_def]; split_ifs <;> first | rfl | omega
      rw [hzero, mul_zero]
    rw [hmean]; norm_num [twoPointServiceProb_def]
  have h1 : berG11AoIPMF ((1 : ℝ) / 2) twoPointServiceProb 1 = 2 / 11 := by
    rw [berG11AoIPMF_one, hD]; norm_num [twoPointServiceProb_def]
  have h2 : berG11AoIPMF ((1 : ℝ) / 2) twoPointServiceProb 2 = 5 / 22 := by
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [berG11AoIPMF_eq, berG11AuxF_two _ (ne_of_gt hq1_pos), hico,
      Finset.sum_singleton, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
      serviceTail_zero twoPointServiceProb_tsum_succ, berG11AuxF_one, hD]
    norm_num [twoPointServiceProb_def]
  exact ⟨existsUnique_isStationaryDistribution hp0 hp1 hq1_pos hq_nonneg
    twoPointServiceProb_summable twoPointServiceProb_tsum_succ
    twoPointServiceProb_tail_summable, hD, h1, h2⟩

end Papers.arxiv_2109_00246
