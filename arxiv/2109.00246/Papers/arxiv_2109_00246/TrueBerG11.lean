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
# Physical `Ber/G/1/1` Repair, Shifted-Service Bridge, and Stationary Distribution

This module formalizes the physical $\mathrm{Ber/G/1/1}$ age-state Markov chain correcting the
off-by-one busy-state indexing in Equations (2)–(3) of Jixiang Zhang and Yinfei Xu, *On Age of
Information for Discrete Time Status Updating System With Ber/G/1/1 Queues* (`arXiv:2109.00246v1`),
establishes the exact shifted-service bridge between the literal paper kernel and the physical
kernel, proves the repaired stationary balance equations, and proves existence and uniqueness of the
closed-form stationary distribution (valid for every finite-mean service law without requiring
$q_1 > 0$). Repaired Corollary 1, canonical Markov processes (including on the reachable state space
with zero tail-positivity assumptions), the physical $\mathrm{Ber/Geo/1/1}$ coincidence bridge, and
concrete counterexamples live in `TrueBerG11Process.lean`.

## Main declarations

- `trueBerG11Transition`, `shiftedServiceProb`, `berG11Transition_eq_trueBerG11Transition_shifted`:
  physical $\mathrm{Ber/G/1/1}$ transitions and exact equality with the literal kernel on the
  shifted service law.
- `truePacketServiceLaw`, `paperPacketServiceLaw`, `truePacketServiceLaw_eq`,
  `paperPacketServiceLaw_eq`: single-packet completion-time laws.
- `IsTrueStationaryDistribution`, `isTrueStationaryDistribution_iff_balance_equations`: repaired
  Theorem 1 (physical balance equations).
- `trueBerG11Conv`, `trueBerG11NormDenom`, `trueBerG11Stationary`,
  `trueBerG11Stationary_isTrueStationaryDistribution`, `trueBerG11Stationary_hasSum_one`,
  `eq_trueBerG11Stationary_of_isTrueStationaryDistribution`,
  `existsUnique_isTrueStationaryDistribution`: repaired Theorem 2 without $q_1 > 0$.

## Source correspondence

- Section III-A, Equations (2)–(5), Theorem 1, and Theorem 2 of `arXiv:2109.00246v1`: physical
  repair (see `TrueBerG11Process.lean` and `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2109_00246

open Filter Topology BigOperators

/-! ## Private Service-Tail Utilities -/

private theorem condCont_mul_tail_eq {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) {m : ℕ} (hm : 1 ≤ m) :
    condServiceContProb q m * serviceTail q (m - 1) = serviceTail q m := by
  by_cases h : serviceTail q (m - 1) = 0
  · have hadd := serviceTail_eq_add hq_sum (m - 1)
    rw [Nat.sub_add_cancel hm] at hadd
    have hq0 := hq_nonneg m hm; have ht0 := serviceTail_nonneg hq_nonneg m
    have hsm : serviceTail q m = 0 := by linarith
    rw [h, hsm, mul_zero]
  · exact condServiceContProb_mul_serviceTail h

private theorem condComp_mul_tail_eq {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) {m : ℕ} (hm : 1 ≤ m) :
    condServiceCompProb q m * serviceTail q (m - 1) = q m := by
  by_cases h : serviceTail q (m - 1) = 0
  · have hadd := serviceTail_eq_add hq_sum (m - 1)
    rw [Nat.sub_add_cancel hm] at hadd
    have hq0 := hq_nonneg m hm; have ht0 := serviceTail_nonneg hq_nonneg m
    have hqm : q m = 0 := by linarith
    rw [h, hqm, mul_zero]
  · exact condServiceCompProb_mul_serviceTail h

private theorem tsum_tail_eq_mean_aux {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    (∑' m : ℕ, serviceTail q m) = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * q (n + 1) := by
  let f : ℕ × ℕ → ℝ := fun mk ↦ q (mk.1 + 1 + mk.2)
  have hf_nonneg : ∀ mk : ℕ × ℕ, 0 ≤ f mk := fun mk ↦ hq_nonneg _ (by omega)
  have hrow_sum : ∀ m : ℕ, Summable (fun k : ℕ ↦ f (m, k)) := fun m ↦ by
    have hsh : (fun k : ℕ ↦ f (m, k)) = fun k : ℕ ↦ q (k + (m + 1)) :=
      funext (fun _ ↦ by dsimp [f]; ring_nf)
    rw [hsh]; exact (summable_nat_add_iff (m + 1)).mpr hq_sum
  have hrow_tsum : ∀ m : ℕ, (∑' k : ℕ, f (m, k)) = serviceTail q m :=
    fun m ↦ by rw [serviceTail_def]
  have hf_prod : Summable f :=
    (summable_prod_of_nonneg hf_nonneg).2 ⟨hrow_sum, by simpa only [hrow_tsum] using htail_sum⟩
  have hf_has : HasSum f (∑' m : ℕ, serviceTail q m) := by
    have h1 := hf_prod.hasSum
    have h2 : HasSum (fun m : ℕ ↦ serviceTail q m) (∑' mk : ℕ × ℕ, f mk) := by
      simpa only [hrow_tsum] using HasSum.prod_fiberwise h1 (fun m ↦ (hrow_sum m).hasSum)
    rwa [h2.unique htail_sum.hasSum] at h1
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hmean : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q (n + 1)) (∑' m : ℕ, serviceTail q m) := by
    refine HasSum.sigma (e.hasSum_iff.mpr hf_has) (fun n ↦ ?_)
    have hsum_eq : (∑ y : Finset.antidiagonal n, f (e ⟨n, y⟩)) = ((n + 1 : ℕ) : ℝ) * q (n + 1) := by
      have hy : ∀ y : Finset.antidiagonal n, f (e ⟨n, y⟩) = q (n + 1) := by
        intro ⟨⟨m, k⟩, hmem⟩
        have hmk : m + k = n := Finset.mem_antidiagonal.mp hmem
        change q (m + 1 + k) = q (n + 1); congr 1; omega
      simp_rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    rw [← hsum_eq]; exact hasSum_fintype _
  exact hmean.tsum_eq.symm

/-! ## Physical `Ber/G/1/1` Transitions and Shifted-Service Bridge -/

/-- One-step state transition probability $P^{\mathrm{phys}}_{(n, m), (i, j)}$ for the physical
$\mathrm{Ber/G/1/1}$ queue: at busy state $(n, m)$ ($n > m \ge 1$) the packet has already survived
$m$ slots, so continuation occurs with probability $\Pr\{B > m + 1 \mid B > m\}$ and completion
occurs with probability $\Pr\{B = m + 1 \mid B > m\}$. -/
noncomputable def trueBerG11Transition (p : ℝ) (q : ℕ → ℝ) (n m i j : ℕ) : ℝ :=
  if m < n then
    if m = 0 then
      if i = n + 1 ∧ j = 0 then 1 - p
      else if i = n + 1 ∧ j = 1 then p * serviceTail q 1
      else if i = 1 ∧ j = 0 then p * q 1 else 0
    else
      if i = n + 1 ∧ j = m + 1 then condServiceContProb q (m + 1)
      else if i = m + 1 ∧ j = 0 then condServiceCompProb q (m + 1) else 0
  else 0

theorem trueBerG11Transition_def (p : ℝ) (q : ℕ → ℝ) (n m i j : ℕ) :
    trueBerG11Transition p q n m i j =
      if m < n then
        if m = 0 then
          if i = n + 1 ∧ j = 0 then 1 - p
          else if i = n + 1 ∧ j = 1 then p * serviceTail q 1
          else if i = 1 ∧ j = 0 then p * q 1 else 0
        else
          if i = n + 1 ∧ j = m + 1 then condServiceContProb q (m + 1)
          else if i = m + 1 ∧ j = 0 then condServiceCompProb q (m + 1) else 0
      else 0 := by rfl

/-- Physical busy-server continuation: $P^{\mathrm{phys}}_{(n, m), (n + 1, m + 1)} =
\Pr\{B > m + 1 \mid B > m\}$ for $n > m > 0$. -/
@[simp, grind =]
theorem trueBerG11Transition_succ_succ (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    trueBerG11Transition p q n m (n + 1) (m + 1) = condServiceContProb q (m + 1) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm; simp [trueBerG11Transition, hmn, hm0]

/-- Physical busy-server completion: $P^{\mathrm{phys}}_{(n, m), (m + 1, 0)} =
\Pr\{B = m + 1 \mid B > m\}$ for $n > m > 0$. -/
@[simp, grind =]
theorem trueBerG11Transition_comp_zero (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    trueBerG11Transition p q n m (m + 1) 0 = condServiceCompProb q (m + 1) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm; simp [trueBerG11Transition, hmn, hm0]

/-- Physical idle-server no-arrival transition: $P^{\mathrm{phys}}_{(n, 0), (n + 1, 0)} = 1 - p$. -/
@[simp, grind =]
theorem trueBerG11Transition_idle_idle (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    trueBerG11Transition p q n 0 (n + 1) 0 = 1 - p := by
  have hn0 : 0 < n := hn; simp [trueBerG11Transition, hn0]

/-- Physical idle-server arrival with multi-slot service:
$P^{\mathrm{phys}}_{(n, 0), (n + 1, 1)} = p \Pr\{B > 1\}$. -/
@[simp, grind =]
theorem trueBerG11Transition_idle_busy (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    trueBerG11Transition p q n 0 (n + 1) 1 = p * serviceTail q 1 := by
  have hn0 : 0 < n := hn; simp [trueBerG11Transition, hn0]

/-- Physical idle-server arrival with single-slot service:
$P^{\mathrm{phys}}_{(n, 0), (1, 0)} = p q_1$. -/
@[simp, grind =]
theorem trueBerG11Transition_idle_one_zero (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    trueBerG11Transition p q n 0 1 0 = p * q 1 := by
  have hn0 : 0 < n := hn; have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [trueBerG11Transition, hn0, hne]

@[simp, grind =]
theorem trueBerG11Transition_eq_zero_of_le (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m)
    (i j : ℕ) : trueBerG11Transition p q n m i j = 0 := by
  have hnot : ¬m < n := Nat.not_lt.mpr hnm; simp [trueBerG11Transition, hnot]

/-- Any target state $(i, j)$ with nonzero physical transition weight satisfies $j < i$. -/
theorem trueBerG11Transition_target_lt {p : ℝ} {q : ℕ → ℝ} {n m i j : ℕ}
    (h : trueBerG11Transition p q n m i j ≠ 0) : j < i := by
  rw [trueBerG11Transition_def] at h; split_ifs at h <;> first | contradiction | omega

theorem trueBerG11Transition_eq_zero_of_target_le (p : ℝ) (q : ℕ → ℝ) (n m : ℕ) {i j : ℕ}
    (hij : i ≤ j) : trueBerG11Transition p q n m i j = 0 := by
  by_contra hne; exact Nat.not_lt.mpr hij (trueBerG11Transition_target_lt hne)

theorem trueBerG11Transition_nonneg {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (n m i j : ℕ) : 0 ≤ trueBerG11Transition p q n m i j := by
  rw [trueBerG11Transition_def]
  split_ifs
  · linarith
  · exact mul_nonneg hp0 (serviceTail_nonneg hq 1)
  · exact mul_nonneg hp0 (hq 1 le_rfl)
  · exact le_rfl
  · rw [condServiceContProb_def, Nat.add_sub_cancel]
    exact div_nonneg (serviceTail_nonneg hq (m + 1)) (serviceTail_nonneg hq m)
  · rw [condServiceCompProb_def, Nat.add_sub_cancel]
    exact div_nonneg (hq (m + 1) (Nat.le_add_left 1 m)) (serviceTail_nonneg hq m)
  · exact le_rfl
  · exact le_rfl

/-- Outgoing physical transition probabilities from an idle state $(n, 0)$ ($n \ge 1$) sum to $1$.
-/
theorem hasSum_trueBerG11Transition_idle {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun s : ℕ × ℕ ↦ trueBerG11Transition p q n 0 s.1 s.2) 1 := by
  let S : Finset (ℕ × ℕ) := {(n + 1, 0), (n + 1, 1), (1, 0)}
  have h_out : ∀ s ∉ S, trueBerG11Transition p q n 0 s.1 s.2 = 0 := by
    intro ⟨i, j⟩ hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hs
    rcases hs with ⟨h1, h2, h3⟩; have hn0 : 0 < n := hn
    simp [trueBerG11Transition, hn0, h1, h2, h3]
  have h12 : (n + 1, 0) ≠ (n + 1, 1) := by simp
  have h13 : (n + 1, 0) ≠ (1, 0) := fun h ↦ by have : n + 1 = 1 := congrArg Prod.fst h; omega
  have h23 : (n + 1, 1) ≠ (1, 0) := by simp
  have hsum_S : (∑ s ∈ S, trueBerG11Transition p q n 0 s.1 s.2) = 1 := by
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
      or_self, not_false_eq_true, Finset.sum_singleton]
    rw [trueBerG11Transition_idle_idle p q hn, trueBerG11Transition_idle_busy p q hn,
      trueBerG11Transition_idle_one_zero p q hn, serviceTail_one hq_sum hq1]; ring
  rw [← hsum_S]; exact hasSum_sum_of_ne_finset_zero h_out

/-- Outgoing physical transition probabilities from a busy state $(n, m)$ ($0 < m < n$) with
$\Pr\{B > m\} \ne 0$ sum to $1$. -/
theorem hasSum_trueBerG11Transition_busy {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) (htail : serviceTail q m ≠ 0) :
    HasSum (fun s : ℕ × ℕ ↦ trueBerG11Transition p q n m s.1 s.2) 1 := by
  let S : Finset (ℕ × ℕ) := {(n + 1, m + 1), (m + 1, 0)}
  have h_out : ∀ s ∉ S, trueBerG11Transition p q n m s.1 s.2 = 0 := by
    intro ⟨i, j⟩ hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hs
    rcases hs with ⟨h1, h2⟩; have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    simp [trueBerG11Transition, hmn, hm0, h1, h2]
  have h12 : (n + 1, m + 1) ≠ (m + 1, 0) := fun h ↦ by
    have : m + 1 = 0 := congrArg Prod.snd h; omega
  have hsum_S : (∑ s ∈ S, trueBerG11Transition p q n m s.1 s.2) = 1 := by
    simp only [S, Finset.sum_insert, Finset.mem_singleton, h12, not_false_eq_true,
      Finset.sum_singleton, trueBerG11Transition_succ_succ p q hm hmn,
      trueBerG11Transition_comp_zero p q hm hmn]
    exact condServiceContProb_add_condServiceCompProb hq_sum (Nat.le_add_left 1 m)
      (by simpa only [Nat.add_sub_cancel] using htail)
  rw [← hsum_S]; exact hasSum_sum_of_ne_finset_zero h_out

/-- Outgoing physical transition probabilities from $(n, m)$ ($m < n$) sum to $1$ whenever
$m \ne 0 \implies \Pr\{B > m\} \ne 0$. -/
theorem hasSum_trueBerG11Transition {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {n m : ℕ} (hmn : m < n)
    (htail : m ≠ 0 → serviceTail q m ≠ 0) :
    HasSum (fun s : ℕ × ℕ ↦ trueBerG11Transition p q n m s.1 s.2) 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · exact hasSum_trueBerG11Transition_idle hq_sum hq1 hmn
  · exact hasSum_trueBerG11Transition_busy hq_sum hm hmn (htail (Nat.ne_of_gt hm))

/-- Shifted service-time PMF $\tilde{q}$: $\tilde{q}_0 = 0$, $\tilde{q}_1 = q_1$, and
$\tilde{q}_k = (1 - q_1) q_{k - 1}$ for $k \ge 2$. -/
def shiftedServiceProb (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then q 1 else (1 - q 1) * q (k - 1)

theorem shiftedServiceProb_def (q : ℕ → ℝ) (k : ℕ) :
    shiftedServiceProb q k =
      if k = 0 then 0 else if k = 1 then q 1 else (1 - q 1) * q (k - 1) := by rfl

@[simp, grind =]
theorem shiftedServiceProb_zero (q : ℕ → ℝ) : shiftedServiceProb q 0 = 0 := by
  simp [shiftedServiceProb]

@[simp, grind =]
theorem shiftedServiceProb_one (q : ℕ → ℝ) : shiftedServiceProb q 1 = q 1 := by
  simp [shiftedServiceProb]

@[simp, grind =]
theorem shiftedServiceProb_add_two (q : ℕ → ℝ) (k : ℕ) :
    shiftedServiceProb q (k + 2) = (1 - q 1) * q (k + 1) := by simp [shiftedServiceProb]

/-- Survival tail of the shifted service law: for $m \ge 1$,
$\Pr\{\tilde{B} > m\} = (1 - q_1) \Pr\{B > m - 1\}$. -/
theorem serviceTail_shiftedServiceProb (q : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    serviceTail (shiftedServiceProb q) m = (1 - q 1) * serviceTail q (m - 1) := by
  rw [serviceTail_def, serviceTail_def]
  have hterm : (fun k : ℕ ↦ shiftedServiceProb q (m + 1 + k)) =
      fun k : ℕ ↦ (1 - q 1) * q (m - 1 + 1 + k) := by
    ext k; rw [show m + 1 + k = (m - 1 + k) + 2 by omega, shiftedServiceProb_add_two]
    congr 2; omega
  rw [hterm, tsum_mul_left]

/-- The shifted service-time PMF sums to $1$ over positive integers whenever $q$ does. -/
theorem hasSum_shiftedServiceProb_succ {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    HasSum (fun k : ℕ ↦ shiftedServiceProb q (k + 1)) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.zero_add, shiftedServiceProb_one]
  have hsh : (fun k : ℕ ↦ shiftedServiceProb q (k + 1 + 1)) =
      fun k : ℕ ↦ (1 - q 1) * q (k + 1) := funext (shiftedServiceProb_add_two q)
  rw [hsh]
  have hq_succ : HasSum (fun k : ℕ ↦ q (k + 1)) 1 :=
    hq1 ▸ ((summable_nat_add_iff 1).mpr hq_sum).hasSum
  simpa only [mul_one] using hq_succ.mul_left (1 - q 1)

/-- Shifted-service bridge: whenever $q_1 < 1$, `berG11Transition p q` equals
`trueBerG11Transition p (shiftedServiceProb q)` identically. -/
theorem berG11Transition_eq_trueBerG11Transition_shifted (p : ℝ) {q : ℕ → ℝ}
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (hq1_lt : q 1 < 1) (n m i j : ℕ) :
    berG11Transition p q n m i j = trueBerG11Transition p (shiftedServiceProb q) n m i j := by
  rw [berG11Transition_def, trueBerG11Transition_def]
  have h1q : 1 - q 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq1_lt)
  by_cases hmn : m < n
  · simp only [hmn, ↓reduceIte]
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte, shiftedServiceProb_one]
      have ht1 : serviceTail (shiftedServiceProb q) 1 = serviceTail q 1 := by
        rw [serviceTail_shiftedServiceProb q le_rfl, Nat.sub_self, serviceTail_zero hq1,
          serviceTail_one hq_sum hq1, mul_one]
      rw [ht1]
    · simp only [hm0, ↓reduceIte]; have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hcont : condServiceContProb q m =
          condServiceContProb (shiftedServiceProb q) (m + 1) := by
        rw [condServiceContProb_def, condServiceContProb_def, Nat.add_sub_cancel,
          serviceTail_shiftedServiceProb q (Nat.le_add_left 1 m),
          serviceTail_shiftedServiceProb q hm1, Nat.add_sub_cancel, mul_div_mul_left _ _ h1q]
      have hcomp : condServiceCompProb q m =
          condServiceCompProb (shiftedServiceProb q) (m + 1) := by
        rw [condServiceCompProb_def, condServiceCompProb_def, Nat.add_sub_cancel,
          serviceTail_shiftedServiceProb q hm1]
        have hsh : shiftedServiceProb q (m + 1) = (1 - q 1) * q m := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1; exact shiftedServiceProb_add_two q r
        rw [hsh, mul_div_mul_left _ _ h1q]
      rw [hcont, hcomp]
  · simp only [hmn, ↓reduceIte]

/-- Single-packet completion-time probability induced by `trueBerG11Transition` at duration $r$. -/
noncomputable def truePacketServiceLaw (q : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 0 else if r = 1 then q 1
  else serviceTail q 1 * (∏ m ∈ Finset.Ico 1 (r - 1), condServiceContProb q (m + 1)) *
    condServiceCompProb q r

theorem truePacketServiceLaw_def (q : ℕ → ℝ) (r : ℕ) :
    truePacketServiceLaw q r = if r = 0 then 0 else if r = 1 then q 1
      else serviceTail q 1 * (∏ m ∈ Finset.Ico 1 (r - 1), condServiceContProb q (m + 1)) *
        condServiceCompProb q r := by rfl

/-- Single-packet completion-time probability induced by `berG11Transition` at duration $r$. -/
noncomputable def paperPacketServiceLaw (q : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 0 else if r = 1 then q 1
  else serviceTail q 1 * (∏ m ∈ Finset.Ico 1 (r - 1), condServiceContProb q m) *
    condServiceCompProb q (r - 1)

theorem paperPacketServiceLaw_def (q : ℕ → ℝ) (r : ℕ) :
    paperPacketServiceLaw q r = if r = 0 then 0 else if r = 1 then q 1
      else serviceTail q 1 * (∏ m ∈ Finset.Ico 1 (r - 1), condServiceContProb q m) *
        condServiceCompProb q (r - 1) := by rfl

/-- The physical transition kernel reproduces the intended service-time law $q_r$ for all
$r \ge 1$. -/
theorem truePacketServiceLaw_eq {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) {r : ℕ} (hr : 1 ≤ r) :
    truePacketServiceLaw q r = q r := by
  have htel : ∀ k : ℕ, 1 ≤ k →
      serviceTail q 1 * (∏ m ∈ Finset.Ico 1 k, condServiceContProb q (m + 1)) =
        serviceTail q k := by
    intro k; induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk; rcases eq_or_lt_of_le hk with hk1 | hgt
      · have hk0 : k = 0 := by omega
        subst hk0; simp
      · have hk_ge : 1 ≤ k := by omega
        rw [Finset.prod_Ico_succ_top hk_ge, ← mul_assoc, ih hk_ge, mul_comm]
        simpa only [Nat.add_sub_cancel] using
          condCont_mul_tail_eq hq_nonneg hq_sum (Nat.le_add_left 1 k)
  rcases eq_or_lt_of_le hr with rfl | hgt
  · simp [truePacketServiceLaw]
  · rw [truePacketServiceLaw_def]
    simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, ↓reduceIte,
      htel (r - 1) (by omega), mul_comm]
    exact condComp_mul_tail_eq hq_nonneg hq_sum hr

/-- The literal paper transition kernel induces $(1 - q_1) q_{r - 1}$ for all $r \ge 2$. -/
theorem paperPacketServiceLaw_eq {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {r : ℕ} (hr : 2 ≤ r) :
    paperPacketServiceLaw q r = (1 - q 1) * q (r - 1) := by
  have htel : ∀ k : ℕ, 1 ≤ k →
      serviceTail q 1 * (∏ m ∈ Finset.Ico 1 k, condServiceContProb q m) =
        (1 - q 1) * serviceTail q (k - 1) := by
    intro k; induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk; rcases eq_or_lt_of_le hk with hk1 | hgt
      · have hk0 : k = 0 := by omega
        subst hk0; simp [serviceTail_one hq_sum hq1, serviceTail_zero hq1]
      · have hk_ge : 1 ≤ k := by omega
        rw [Finset.prod_Ico_succ_top hk_ge, ← mul_assoc, ih hk_ge, Nat.add_sub_cancel]
        have hc := condCont_mul_tail_eq hq_nonneg hq_sum hk_ge
        calc (1 - q 1) * serviceTail q (k - 1) * condServiceContProb q k
            = (1 - q 1) * (condServiceContProb q k * serviceTail q (k - 1)) := by ring
          _ = (1 - q 1) * serviceTail q k := by rw [hc]
  rw [paperPacketServiceLaw_def]
  simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, ↓reduceIte, htel (r - 1) (by omega)]
  have hc := condComp_mul_tail_eq hq_nonneg hq_sum (by omega : 1 ≤ r - 1)
  calc (1 - q 1) * serviceTail q (r - 1 - 1) * condServiceCompProb q (r - 1)
      = (1 - q 1) * (condServiceCompProb q (r - 1) * serviceTail q (r - 1 - 1)) := by ring
    _ = (1 - q 1) * q (r - 1) := by rw [hc]

/-! ## Repaired Theorem 1: Physical Stationary Balance Equations -/

theorem tsum_mul_true_succ_succ (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∑' s : ℕ × ℕ, π s.1 s.2 * trueBerG11Transition p q s.1 s.2 n m) =
      π (n - 1) (m - 1) * condServiceContProb q m := by
  rw [tsum_eq_single (n - 1, m - 1)]
  · have htr := trueBerG11Transition_succ_succ p q (by omega : 0 < m - 1) (by omega : m - 1 < n - 1)
    rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega] at htr; rw [htr]
  · intro ⟨a, b⟩ hne
    have hne' : ¬(n = a + 1 ∧ m = b + 1) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    have h0 : trueBerG11Transition p q a b n m = 0 := by
      rw [trueBerG11Transition_def]; split_ifs <;> (try rfl) <;> omega
    rw [h0, mul_zero]

private theorem tsum_mul_true_one (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑' s : ℕ × ℕ, π s.1 s.2 * trueBerG11Transition p q s.1 s.2 n 1) =
      π (n - 1) 0 * (p * serviceTail q 1) := by
  rw [tsum_eq_single (n - 1, 0)]
  · have htr := trueBerG11Transition_idle_busy p q (by omega : 1 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at htr; rw [htr]
  · intro ⟨a, b⟩ hne
    have h0 : trueBerG11Transition p q a b n 1 = 0 := by
      by_cases hb0 : b = 0
      · subst hb0; have ha : a ≠ n - 1 := fun h ↦ hne (Prod.ext h rfl)
        simp [trueBerG11Transition, show n ≠ a + 1 by omega]
      · simp [trueBerG11Transition, hb0]
    rw [h0, mul_zero]

theorem hasSum_mul_true_zero (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    (hπ0 : ∀ a b : ℕ, a ≤ b → π a b = 0) {n : ℕ} (hn : 2 ≤ n)
    (hsum : Summable (fun k : ℕ ↦ π (n + k) (n - 1))) :
    HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2 * trueBerG11Transition p q s.1 s.2 n 0)
      (π (n - 1) 0 * (1 - p) + (∑' k : ℕ, π (n + k) (n - 1)) * condServiceCompProb q n) := by
  let f₁ : ℕ × ℕ → ℝ := fun s ↦ if s = (n - 1, 0) then π (n - 1) 0 * (1 - p) else 0
  let g : ℕ → ℕ × ℕ := fun k ↦ (n + k, n - 1)
  let f₂ : ℕ × ℕ → ℝ := fun s ↦
    if n ≤ s.1 ∧ s.2 = n - 1 then π s.1 (n - 1) * condServiceCompProb q n else 0
  have hf_eq : (fun s : ℕ × ℕ ↦ π s.1 s.2 * trueBerG11Transition p q s.1 s.2 n 0) =
      fun s ↦ f₁ s + f₂ s := by
    ext ⟨a, b⟩; dsimp [f₁, f₂]
    by_cases hab : b < a
    · by_cases hb0 : b = 0
      · subst hb0
        simp only [show ¬(n ≤ a ∧ (0 : ℕ) = n - 1) by omega, ↓reduceIte, add_zero]
        by_cases ha : a = n - 1
        · subst ha; simp only [↓reduceIte]
          have htr := trueBerG11Transition_idle_idle p q (by omega : 1 ≤ n - 1)
          rw [show n - 1 + 1 = n by omega] at htr; rw [htr]
        · have hne : (a, (0 : ℕ)) ≠ (n - 1, 0) := fun h ↦ ha (congrArg Prod.fst h)
          simp [hne, trueBerG11Transition, hab, show n ≠ a + 1 by omega, show n ≠ 1 by omega]
      · have hne1 : (a, b) ≠ (n - 1, 0) := fun h ↦ hb0 (congrArg Prod.snd h)
        simp only [hne1, ↓reduceIte, zero_add]
        by_cases hb : b = n - 1
        · subst hb; simp only [show n ≤ a by omega, and_self, ↓reduceIte]
          have htr := trueBerG11Transition_comp_zero p q (by omega : 0 < n - 1) hab
          rw [show n - 1 + 1 = n by omega] at htr; rw [htr]
        · simp [show ¬(n ≤ a ∧ b = n - 1) from fun h ↦ hb h.2, trueBerG11Transition, hab, hb0,
            show n ≠ b + 1 from fun h ↦ hb (by omega)]
    · rw [hπ0 a b (Nat.not_lt.mp hab), zero_mul]
      have hne1 : (a, b) ≠ (n - 1, 0) := fun h ↦ by
        have := congrArg Prod.fst h; have := congrArg Prod.snd h; omega
      simp [hne1, show ¬(n ≤ a ∧ b = n - 1) by omega]
  rw [hf_eq]
  have hginj : Function.Injective g := fun k₁ k₂ hk ↦ by
    have : n + k₁ = n + k₂ := congrArg Prod.fst hk; omega
  have hf₂ : HasSum f₂ ((∑' k : ℕ, π (n + k) (n - 1)) * condServiceCompProb q n) := by
    rw [← hginj.hasSum_iff]
    · have hfg : (f₂ ∘ g) = fun k ↦ π (n + k) (n - 1) * condServiceCompProb q n := by
        ext k; dsimp [f₂, g]; simp [Nat.le_add_right n k]
      rw [hfg]; exact hsum.hasSum.mul_right (condServiceCompProb q n)
    · intro ⟨a, b⟩ hmem; dsimp [f₂]
      have hnot : ¬(n ≤ a ∧ b = n - 1) := by
        rintro ⟨hna, rfl⟩; exact hmem ⟨a - n, Prod.ext (Nat.add_sub_of_le hna) rfl⟩
      simp [hnot]
  exact (hasSum_ite_eq (n - 1, 0) _).add hf₂

theorem hasSum_mul_true_one_zero (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    (hπ0 : ∀ a b : ℕ, a ≤ b → π a b = 0) (hsum : Summable (fun k : ℕ ↦ π (k + 1) 0)) :
    HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2 * trueBerG11Transition p q s.1 s.2 1 0)
      ((∑' k : ℕ, π (k + 1) 0) * (p * q 1)) := by
  let g : ℕ → ℕ × ℕ := fun k ↦ (k + 1, 0)
  have hginj : Function.Injective g := fun k₁ k₂ hk ↦ by
    have : k₁ + 1 = k₂ + 1 := congrArg Prod.fst hk; omega
  rw [← hginj.hasSum_iff]
  · have hfg : ((fun s : ℕ × ℕ ↦ π s.1 s.2 * trueBerG11Transition p q s.1 s.2 1 0) ∘ g) =
        fun k : ℕ ↦ π (k + 1) 0 * (p * q 1) := by
      ext k; dsimp [g]; rw [trueBerG11Transition_idle_one_zero p q (Nat.le_add_left 1 k)]
    rw [hfg]; exact hsum.hasSum.mul_right (p * q 1)
  · intro ⟨a, b⟩ hmem
    by_cases hab : b < a
    · by_cases hb0 : b = 0
      · subst hb0; exact False.elim (hmem ⟨a - 1, Prod.ext (Nat.sub_add_cancel hab) rfl⟩)
      · have h0 : trueBerG11Transition p q a b 1 0 = 0 := by
          rw [trueBerG11Transition_def]; split_ifs <;> (try rfl) <;> omega
        rw [h0, mul_zero]
    · rw [hπ0 a b (Nat.not_lt.mp hab), zero_mul]

/-- Predicate asserting that $\pi : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ vanishes outside
$\{(n, m) : n > m \ge 0\}$ and satisfies global stationarity under `trueBerG11Transition`. -/
def IsTrueStationaryDistribution (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ) : Prop :=
  (∀ n m : ℕ, n ≤ m → π n m = 0) ∧
    ∀ i j : ℕ, j < i → π i j = ∑' s : ℕ × ℕ, π s.1 s.2 * trueBerG11Transition p q s.1 s.2 i j

theorem IsTrueStationaryDistribution_def (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ) :
    IsTrueStationaryDistribution p q π =
      ((∀ n m : ℕ, n ≤ m → π n m = 0) ∧
        ∀ i j : ℕ, j < i →
          π i j = ∑' s : ℕ × ℕ, π s.1 s.2 * trueBerG11Transition p q s.1 s.2 i j) := by rfl

@[simp, grind =]
theorem isTrueStationaryDistribution_iff (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ) :
    IsTrueStationaryDistribution p q π ↔
      (∀ n m : ℕ, n ≤ m → π n m = 0) ∧
        ∀ i j : ℕ, j < i →
          π i j = ∑' s : ℕ × ℕ, π s.1 s.2 * trueBerG11Transition p q s.1 s.2 i j := Iff.rfl

/-- Repaired Theorem 1: complete characterization of `IsTrueStationaryDistribution p q π` by the
physical $\mathrm{Ber/G/1/1}$ balance equations. -/
theorem isTrueStationaryDistribution_iff_balance_equations (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    (hsum_idle : Summable (fun k : ℕ ↦ π (k + 1) 0))
    (hsum_comp : ∀ n : ℕ, 2 ≤ n → Summable (fun k : ℕ ↦ π (n + k) (n - 1))) :
    IsTrueStationaryDistribution p q π ↔
      (∀ n m : ℕ, n ≤ m → π n m = 0) ∧
      (∀ n m : ℕ, 2 ≤ m → m < n →
        π n m = π (n - 1) (m - 1) * condServiceContProb q m) ∧
      (∀ n : ℕ, 2 ≤ n → π n 1 = π (n - 1) 0 * (p * serviceTail q 1)) ∧
      (∀ n : ℕ, 2 ≤ n → π n 0 = π (n - 1) 0 * (1 - p) +
        (∑' k : ℕ, π (n + k) (n - 1)) * condServiceCompProb q n) ∧
      (π 1 0 = (∑' k : ℕ, π (k + 1) 0) * (p * q 1)) := by
  constructor
  · intro hπ
    refine ⟨hπ.1, fun n m hm hmn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
    · rw [hπ.2 n m hmn, tsum_mul_true_succ_succ p q π hm hmn]
    · rw [hπ.2 n 1 hn, tsum_mul_true_one p q π hn]
    · rw [hπ.2 n 0 (by omega), (hasSum_mul_true_zero p q π hπ.1 hn (hsum_comp n hn)).tsum_eq]
    · rw [hπ.2 1 0 Nat.zero_lt_one, (hasSum_mul_true_one_zero p q π hπ.1 hsum_idle).tsum_eq]
  · rintro ⟨hπ0, h1, h2, h3, h4⟩
    refine ⟨hπ0, fun n m hmn ↦ ?_⟩
    rcases m with _ | _ | m'
    · rcases n with _ | _ | n'
      · omega
      · rw [h4, (hasSum_mul_true_one_zero p q π hπ0 hsum_idle).tsum_eq]
      · have hn2 : 2 ≤ n' + 2 := by omega
        rw [h3 (n' + 2) hn2,
          (hasSum_mul_true_zero p q π hπ0 hn2 (hsum_comp (n' + 2) hn2)).tsum_eq]
    · have hn2 : 2 ≤ n := by omega
      rw [h2 n hn2, tsum_mul_true_one p q π hn2]
    · have hm2 : 2 ≤ m' + 2 := by omega
      rw [h1 n (m' + 2) hm2 hmn, tsum_mul_true_succ_succ p q π hm2 hmn]

/-! ## Repaired Theorem 2: Closed-Form Stationary Distribution Without `q 1 > 0` -/

/-- Geometric-service convolution $C(p, q, n) = \sum_{j = 0}^{n - 1} (1 - p)^j q_{n - j}$
governing the physical idle-state probabilities for every finite-mean service law $q$. -/
def trueBerG11Conv (p : ℝ) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 - p) ^ j * q (n - j)

theorem trueBerG11Conv_def (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    trueBerG11Conv p q n = ∑ j ∈ Finset.range n, (1 - p) ^ j * q (n - j) := by rfl

@[simp, grind =]
theorem trueBerG11Conv_zero (p : ℝ) (q : ℕ → ℝ) : trueBerG11Conv p q 0 = 0 := by
  simp [trueBerG11Conv]

@[simp, grind =]
theorem trueBerG11Conv_one (p : ℝ) (q : ℕ → ℝ) : trueBerG11Conv p q 1 = q 1 := by
  simp [trueBerG11Conv]

/-- One-step recurrence $C(p, q, n + 1) = (1 - p) C(p, q, n) + q_{n + 1}$. -/
theorem trueBerG11Conv_succ (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    trueBerG11Conv p q (n + 1) = (1 - p) * trueBerG11Conv p q n + q (n + 1) := by
  rw [trueBerG11Conv_def, trueBerG11Conv_def, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, one_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have hjn : j < n := Finset.mem_range.mp hj
  rw [show n + 1 - (j + 1) = n - j by omega, pow_succ']; ring

theorem trueBerG11Conv_nonneg {p : ℝ} {q : ℕ → ℝ} (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (n : ℕ) : 0 ≤ trueBerG11Conv p q n := by
  rw [trueBerG11Conv_def]
  refine Finset.sum_nonneg (fun j hj ↦ ?_)
  have hjn : j < n := Finset.mem_range.mp hj
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) j) (hq_nonneg _ (by omega))

/-- Cauchy-product identity $\sum_{k = 0}^{\infty} C(p, q, k + 1) = 1 / p$. -/
theorem hasSum_trueBerG11Conv {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    HasSum (fun k : ℕ ↦ trueBerG11Conv p q (k + 1)) (1 / p) := by
  let a : ℕ → ℝ := fun j ↦ (1 - p) ^ j
  let b : ℕ → ℝ := fun r ↦ q (r + 1)
  have ha : HasSum a p⁻¹ := by
    have hgeom := hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)
    rwa [sub_sub_cancel] at hgeom
  have ha_norm : Summable (fun j : ℕ ↦ ‖a j‖) := by
    have hn : (fun j : ℕ ↦ ‖a j‖) = a :=
      funext (fun j ↦ Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hp1) j))
    rw [hn]; exact ha.summable
  have hb_sum : Summable b := (summable_nat_add_iff 1).mpr hq_sum
  have hb : HasSum b 1 := hq1 ▸ hb_sum.hasSum
  have hb_norm : Summable (fun r : ℕ ↦ ‖b r‖) := by
    simpa only [Real.norm_eq_abs] using hb_sum.abs
  have hcauchy : HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), a j * b (m - j)) (1 / p) := by
    have hprod := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
    rw [ha.tsum_eq, hb.tsum_eq, mul_one, ← one_div] at hprod; exact hprod
  have hfun : (fun k : ℕ ↦ trueBerG11Conv p q (k + 1)) =
      fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), a j * b (m - j) := by
    ext m; rw [trueBerG11Conv_def]; refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hjm : j < m + 1 := Finset.mem_range.mp hj
    dsimp [a, b]; rw [show m + 1 - j = m - j + 1 by omega]
  rwa [hfun]

/-- Normalization denominator $D^{\mathrm{phys}} = 1 + p \sum_{m = 1}^{\infty} \Pr\{B > m\}$
for the physical $\mathrm{Ber/G/1/1}$ queue. -/
noncomputable def trueBerG11NormDenom (p : ℝ) (q : ℕ → ℝ) : ℝ :=
  1 + p * ∑' m : ℕ, serviceTail q (m + 1)

theorem trueBerG11NormDenom_def (p : ℝ) (q : ℕ → ℝ) :
    trueBerG11NormDenom p q = 1 + p * ∑' m : ℕ, serviceTail q (m + 1) := by rfl

theorem trueBerG11NormDenom_ge_one {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) : 1 ≤ trueBerG11NormDenom p q := by
  rw [trueBerG11NormDenom_def]
  have htail : 0 ≤ ∑' m : ℕ, serviceTail q (m + 1) :=
    tsum_nonneg (fun m ↦ serviceTail_nonneg hq_nonneg (m + 1))
  linarith [mul_nonneg hp0 htail]

theorem trueBerG11NormDenom_pos {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) : 0 < trueBerG11NormDenom p q :=
  lt_of_lt_of_le zero_lt_one (trueBerG11NormDenom_ge_one hp0 hq_nonneg)

theorem trueBerG11NormDenom_ne_zero {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) : trueBerG11NormDenom p q ≠ 0 :=
  ne_of_gt (trueBerG11NormDenom_pos hp0 hq_nonneg)

/-- Mean-service-time identity $D^{\mathrm{phys}} = 1 + p (\mathbb{E}[B] - 1)$. -/
theorem trueBerG11NormDenom_eq_mean (p : ℝ) {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    trueBerG11NormDenom p q = 1 + p * ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * q (n + 1)) - 1) := by
  rw [trueBerG11NormDenom_def]
  have hsplit := htail_sum.tsum_eq_zero_add
  rw [serviceTail_zero hq1, tsum_tail_eq_mean_aux hq_nonneg hq_sum htail_sum] at hsplit
  have hsub : (∑' m : ℕ, serviceTail q (m + 1)) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * q (n + 1)) - 1 := by linarith
  rw [hsub]

/-- Closed-form stationary age-state distribution $\pi^{\mathrm{phys}}_{(n, m)}$ for the physical
$\mathrm{Ber/G/1/1}$ queue, valid for every finite-mean service law without requiring $q_1 > 0$. -/
noncomputable def trueBerG11Stationary (p : ℝ) (q : ℕ → ℝ) (n m : ℕ) : ℝ :=
  if m < n then
    if m = 0 then (p * trueBerG11Conv p q n) / trueBerG11NormDenom p q
    else (p ^ 2 * trueBerG11Conv p q (n - m) * serviceTail q m) / trueBerG11NormDenom p q
  else 0

theorem trueBerG11Stationary_def (p : ℝ) (q : ℕ → ℝ) (n m : ℕ) :
    trueBerG11Stationary p q n m =
      if m < n then
        if m = 0 then (p * trueBerG11Conv p q n) / trueBerG11NormDenom p q
        else (p ^ 2 * trueBerG11Conv p q (n - m) * serviceTail q m) / trueBerG11NormDenom p q
      else 0 := by rfl

@[simp, grind =]
theorem trueBerG11Stationary_zero_of_one_le (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    trueBerG11Stationary p q n 0 = (p * trueBerG11Conv p q n) / trueBerG11NormDenom p q := by
  have hn0 : 0 < n := hn; simp [trueBerG11Stationary, hn0]

@[simp, grind =]
theorem trueBerG11Stationary_of_pos_of_lt (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hm : 0 < m)
    (hmn : m < n) :
    trueBerG11Stationary p q n m =
      (p ^ 2 * trueBerG11Conv p q (n - m) * serviceTail q m) / trueBerG11NormDenom p q := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm; simp [trueBerG11Stationary, hmn, hm0]

@[simp, grind =]
theorem trueBerG11Stationary_eq_zero_of_le (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    trueBerG11Stationary p q n m = 0 := by
  have hnot : ¬m < n := Nat.not_lt.mpr hnm; simp [trueBerG11Stationary, hnot]

theorem trueBerG11Stationary_nonneg {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (n m : ℕ) : 0 ≤ trueBerG11Stationary p q n m := by
  have hD : 0 < trueBerG11NormDenom p q := trueBerG11NormDenom_pos hp0 hq_nonneg
  rw [trueBerG11Stationary_def]
  split_ifs
  · exact div_nonneg (mul_nonneg hp0 (trueBerG11Conv_nonneg hp1 hq_nonneg n)) (le_of_lt hD)
  · exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg p)
      (trueBerG11Conv_nonneg hp1 hq_nonneg (n - m))) (serviceTail_nonneg hq_nonneg m))
      (le_of_lt hD)
  · exact le_rfl

theorem hasSum_trueBerG11Stationary_idle {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    HasSum (fun k : ℕ ↦ trueBerG11Stationary p q (k + 1) 0) (1 / trueBerG11NormDenom p q) := by
  have hmul := (hasSum_trueBerG11Conv hp0 hp1 hq_sum hq1).mul_left (p / trueBerG11NormDenom p q)
  have hfun : (fun k : ℕ ↦ trueBerG11Stationary p q (k + 1) 0) =
      fun k : ℕ ↦ (p / trueBerG11NormDenom p q) * trueBerG11Conv p q (k + 1) := by
    ext k; rw [trueBerG11Stationary_zero_of_one_le p q (Nat.le_add_left 1 k)]; ring
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hval : (p / trueBerG11NormDenom p q) * (1 / p) = 1 / trueBerG11NormDenom p q := by field_simp
  rw [hval] at hmul; rwa [hfun]

theorem hasSum_trueBerG11Stationary_comp {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k : ℕ ↦ trueBerG11Stationary p q (n + k) (n - 1))
      ((p * serviceTail q (n - 1)) / trueBerG11NormDenom p q) := by
  have hmul := (hasSum_trueBerG11Conv hp0 hp1 hq_sum hq1).mul_left
    ((p ^ 2 * serviceTail q (n - 1)) / trueBerG11NormDenom p q)
  have hfun : (fun k : ℕ ↦ trueBerG11Stationary p q (n + k) (n - 1)) =
      fun k : ℕ ↦ ((p ^ 2 * serviceTail q (n - 1)) / trueBerG11NormDenom p q) *
        trueBerG11Conv p q (k + 1) := by
    ext k; rw [trueBerG11Stationary_of_pos_of_lt p q (by omega) (by omega),
      show n + k - (n - 1) = k + 1 by omega]; ring
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hval : ((p ^ 2 * serviceTail q (n - 1)) / trueBerG11NormDenom p q) * (1 / p) =
      (p * serviceTail q (n - 1)) / trueBerG11NormDenom p q := by field_simp
  rw [hval] at hmul; rwa [hfun]

/-- `trueBerG11Stationary p q` satisfies all physical stationary balance equations without
requiring $q_1 > 0$. -/
theorem trueBerG11Stationary_isTrueStationaryDistribution {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    IsTrueStationaryDistribution p q (trueBerG11Stationary p q) := by
  have hsum_idle := (hasSum_trueBerG11Stationary_idle hp0 hp1 hq_sum hq1).summable
  have hsum_comp : ∀ n : ℕ, 2 ≤ n →
      Summable (fun k : ℕ ↦ trueBerG11Stationary p q (n + k) (n - 1)) :=
    fun n hn ↦ (hasSum_trueBerG11Stationary_comp hp0 hp1 hq_sum hq1 hn).summable
  rw [isTrueStationaryDistribution_iff_balance_equations p q _ hsum_idle hsum_comp]
  refine ⟨fun _ _ hnm ↦ trueBerG11Stationary_eq_zero_of_le p q hnm, ?_, ?_, ?_, ?_⟩
  · intro n m hm hmn
    rw [trueBerG11Stationary_of_pos_of_lt p q (by omega) hmn,
      trueBerG11Stationary_of_pos_of_lt p q (by omega) (by omega),
      show n - 1 - (m - 1) = n - m by omega]
    have hc := condCont_mul_tail_eq hq_nonneg hq_sum (by omega : 1 ≤ m)
    calc (p ^ 2 * trueBerG11Conv p q (n - m) * serviceTail q m) / trueBerG11NormDenom p q
        = (p ^ 2 * trueBerG11Conv p q (n - m) *
            (condServiceContProb q m * serviceTail q (m - 1))) / trueBerG11NormDenom p q := by
          rw [hc]
      _ = (p ^ 2 * trueBerG11Conv p q (n - m) * serviceTail q (m - 1)) /
            trueBerG11NormDenom p q * condServiceContProb q m := by ring
  · intro n hn
    rw [trueBerG11Stationary_of_pos_of_lt p q Nat.zero_lt_one (by omega),
      trueBerG11Stationary_zero_of_one_le p q (by omega)]; ring
  · intro n hn
    rw [trueBerG11Stationary_zero_of_one_le p q (by omega),
      trueBerG11Stationary_zero_of_one_le p q (by omega),
      (hasSum_trueBerG11Stationary_comp hp0 hp1 hq_sum hq1 hn).tsum_eq]
    have hc := condComp_mul_tail_eq hq_nonneg hq_sum (by omega : 1 ≤ n)
    have hrec : trueBerG11Conv p q n = (1 - p) * trueBerG11Conv p q (n - 1) + q n := by
      have h := trueBerG11Conv_succ p q (n - 1); rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    calc (p * trueBerG11Conv p q n) / trueBerG11NormDenom p q
        = (p * ((1 - p) * trueBerG11Conv p q (n - 1) +
            condServiceCompProb q n * serviceTail q (n - 1))) / trueBerG11NormDenom p q := by
          rw [hrec, hc]
      _ = (p * trueBerG11Conv p q (n - 1)) / trueBerG11NormDenom p q * (1 - p) +
            (p * serviceTail q (n - 1)) / trueBerG11NormDenom p q *
              condServiceCompProb q n := by ring
  · rw [trueBerG11Stationary_zero_of_one_le p q le_rfl, trueBerG11Conv_one,
      (hasSum_trueBerG11Stationary_idle hp0 hp1 hq_sum hq1).tsum_eq]; ring

/-- Total probability normalization for `trueBerG11Stationary` over $\mathbb{N} \times \mathbb{N}$.
-/
theorem trueBerG11Stationary_hasSum_one {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (fun s : ℕ × ℕ ↦ trueBerG11Stationary p q s.1 s.2) 1 := by
  let ψ : ℕ × ℕ → ℕ × ℕ := fun mk ↦ (mk.1 + 1 + mk.2, mk.1)
  have hψ_inj : Function.Injective ψ := fun ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h ↦ by
    have hm : m₁ = m₂ := congrArg Prod.snd h; have hk : m₁ + 1 + k₁ = m₂ + 1 + k₂ :=
      congrArg Prod.fst h; exact Prod.ext hm (by omega)
  rw [← hψ_inj.hasSum_iff]
  · let u : ℕ → ℝ := fun k ↦ trueBerG11Stationary p q (k + 1) 0
    let v : ℕ → ℝ := fun m ↦ if m = 0 then 1 else p * serviceTail q m
    have hu : HasSum u (1 / trueBerG11NormDenom p q) :=
      hasSum_trueBerG11Stationary_idle hp0 hp1 hq_sum hq1
    have hv_succ : HasSum (fun r : ℕ ↦ v (r + 1)) (trueBerG11NormDenom p q - 1) := by
      have hv_eq : (fun r : ℕ ↦ v (r + 1)) = fun r : ℕ ↦ p * serviceTail q (r + 1) := by
        ext r; simp [v]
      have hsub : trueBerG11NormDenom p q - 1 = p * ∑' r : ℕ, serviceTail q (r + 1) := by
        rw [trueBerG11NormDenom_def]; ring
      rw [hv_eq, hsub]; exact ((summable_nat_add_iff 1).mpr htail_sum).hasSum.mul_left p
    have hv : HasSum v (trueBerG11NormDenom p q) := by
      rw [← hasSum_nat_add_iff' 1]
      have hv0 : ∑ i ∈ Finset.range 1, v i = 1 := by simp [v]
      rwa [hv0]
    have hu_nn : 0 ≤ u := fun k ↦ trueBerG11Stationary_nonneg (le_of_lt hp0) hp1 hq_nonneg (k + 1) 0
    have hv_nn : 0 ≤ v := fun m ↦ by
      dsimp [v]; split_ifs
      · exact zero_le_one
      · exact mul_nonneg (le_of_lt hp0) (serviceTail_nonneg hq_nonneg m)
    have hprod := hv.mul hu (hv.summable.mul_of_nonneg hu.summable hv_nn hu_nn)
    have hD_ne : trueBerG11NormDenom p q ≠ 0 := trueBerG11NormDenom_ne_zero (le_of_lt hp0) hq_nonneg
    have hmul_one : trueBerG11NormDenom p q * (1 / trueBerG11NormDenom p q) = 1 := by field_simp
    have hfun : ((fun s : ℕ × ℕ ↦ trueBerG11Stationary p q s.1 s.2) ∘ ψ) =
        fun mk : ℕ × ℕ ↦ v mk.1 * u mk.2 := by
      ext ⟨m, k⟩; by_cases hm0 : m = 0
      · subst hm0; simp [ψ, u, v, Nat.add_comm]
      · dsimp [ψ, u, v]; simp only [hm0, ↓reduceIte]
        rw [trueBerG11Stationary_of_pos_of_lt p q (Nat.pos_of_ne_zero hm0) (by omega),
          trueBerG11Stationary_zero_of_one_le p q (Nat.le_add_left 1 k),
          show m + 1 + k - m = k + 1 by omega]; ring
    rw [hmul_one] at hprod; rwa [hfun]
  · intro ⟨n, m⟩ hmem
    have hnm : n ≤ m := by
      by_contra hlt; exact hmem ⟨(m, n - m - 1), Prod.ext (by dsimp [ψ]; omega) rfl⟩
    exact trueBerG11Stationary_eq_zero_of_le p q hnm

/-- Uniqueness of the physical stationary distribution without assuming $q_1 > 0$. -/
theorem eq_trueBerG11Stationary_of_isTrueStationaryDistribution {p : ℝ} {q : ℕ → ℝ}
    {π : ℕ → ℕ → ℝ} (hπ : IsTrueStationaryDistribution p q π)
    (hπ_sum : HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2) 1) (hp0 : 0 < p)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    ∀ n m : ℕ, π n m = trueBerG11Stationary p q n m := by
  have hπ_zero := hπ.1
  let ψ : ℕ × ℕ → ℕ × ℕ := fun mk ↦ (mk.1 + 1 + mk.2, mk.1)
  have hψ_inj : Function.Injective ψ := fun ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h ↦ by
    have hm : m₁ = m₂ := congrArg Prod.snd h; have hk : m₁ + 1 + k₁ = m₂ + 1 + k₂ :=
      congrArg Prod.fst h; exact Prod.ext hm (by omega)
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
  have hsum_comp : ∀ n : ℕ, 2 ≤ n → Summable (fun k : ℕ ↦ π (n + k) (n - 1)) := fun n _ ↦ by
    let f₂ : ℕ → ℕ × ℕ := fun k ↦ (n + k, n - 1)
    have hf₂ : Function.Injective f₂ := fun k₁ k₂ h ↦ by
      have : n + k₁ = n + k₂ := congrArg Prod.fst h; omega
    exact hπ_sum.summable.comp_injective hf₂
  have hbal := (isTrueStationaryDistribution_iff_balance_equations p q π hsum_idle hsum_comp).mp hπ
  rcases hbal with ⟨_, h_succ, h_one, h_zero, h_10⟩
  have hrel : ∀ m n : ℕ, 1 ≤ m → m < n → π n m = π (n - m) 0 * (p * serviceTail q m) := by
    intro m; induction m with
    | zero => intro _ hm; omega
    | succ m ih =>
      intro n hm hmn; rcases eq_or_lt_of_le hm with hm1 | hgt
      · have hm0 : m = 0 := by omega
        subst hm0; exact h_one n (by omega)
      · have hm_ge : 1 ≤ m := by omega
        rw [h_succ n (m + 1) (by omega) hmn, Nat.add_sub_cancel, ih (n - 1) hm_ge (by omega),
          show n - 1 - m = n - (m + 1) by omega]
        have hc := condCont_mul_tail_eq hq_nonneg hq_sum (Nat.le_add_left 1 m)
        rw [Nat.add_sub_cancel] at hc
        calc π (n - (m + 1)) 0 * (p * serviceTail q m) * condServiceContProb q (m + 1)
            = π (n - (m + 1)) 0 * (p * (condServiceContProb q (m + 1) * serviceTail q m)) := by ring
          _ = π (n - (m + 1)) 0 * (p * serviceTail q (m + 1)) := by rw [hc]
  let S0 : ℝ := ∑' k : ℕ, π (k + 1) 0
  have hconv_id : ∀ n : ℕ, 1 ≤ n → π n 0 = S0 * p * trueBerG11Conv p q n := by
    intro n; induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro hn; rcases eq_or_lt_of_le hn with hn1 | hgt
      · have hn0 : n = 0 := by omega
        subst hn0; rw [h_10, trueBerG11Conv_one]; ring
      · have hn_ge : 1 ≤ n := by omega
        rw [h_zero (n + 1) (by omega), Nat.add_sub_cancel]
        have hcol : (fun k : ℕ ↦ π (n + 1 + k) n) =
            fun k : ℕ ↦ π (k + 1) 0 * (p * serviceTail q n) := by
          ext k; rw [hrel n (n + 1 + k) hn_ge (by omega), show n + 1 + k - n = k + 1 by omega]
        rw [hcol, hsum_idle.tsum_mul_right, ih hn_ge, trueBerG11Conv_succ]
        have hc := condComp_mul_tail_eq hq_nonneg hq_sum (Nat.le_add_left 1 n)
        rw [Nat.add_sub_cancel] at hc
        calc S0 * p * trueBerG11Conv p q n * (1 - p) +
              S0 * (p * serviceTail q n) * condServiceCompProb q (n + 1)
            = S0 * p * ((1 - p) * trueBerG11Conv p q n +
                condServiceCompProb q (n + 1) * serviceTail q n) := by ring
          _ = S0 * p * ((1 - p) * trueBerG11Conv p q n + q (n + 1)) := by rw [hc]
  have h0_eq : (∑' k : ℕ, π (0 + 1 + k) 0) = S0 := by
    have hsh : (fun k : ℕ ↦ π (0 + 1 + k) 0) = fun k : ℕ ↦ π (k + 1) 0 := by
      ext k; simp [Nat.add_comm]
    rw [hsh]
  have hshift_has : HasSum (fun r : ℕ ↦ ∑' k : ℕ, π ((r + 1) + 1 + k) (r + 1)) (1 - S0) := by
    rw [← hasSum_nat_add_iff' 1] at hcol_has
    simpa only [Finset.sum_range_one, h0_eq] using hcol_has
  have htail_coef : (fun r : ℕ ↦ ∑' k : ℕ, π ((r + 1) + 1 + k) (r + 1)) =
      fun r : ℕ ↦ (S0 * p) * serviceTail q (r + 1) := by
    ext r
    have hin : (fun k : ℕ ↦ π ((r + 1) + 1 + k) (r + 1)) =
        fun k : ℕ ↦ π (k + 1) 0 * (p * serviceTail q (r + 1)) := by
      ext k; rw [hrel (r + 1) ((r + 1) + 1 + k) (Nat.le_add_left 1 r) (by omega),
        show r + 1 + 1 + k - (r + 1) = k + 1 by omega]
    rw [hin, hsum_idle.tsum_mul_right]; ring
  have htail_has : HasSum (fun r : ℕ ↦ ∑' k : ℕ, π ((r + 1) + 1 + k) (r + 1))
      ((S0 * p) * ∑' r : ℕ, serviceTail q (r + 1)) := by
    rw [htail_coef]; exact ((summable_nat_add_iff 1).mpr htail_sum).hasSum.mul_left _
  have heq := hshift_has.unique htail_has
  have hD_eq : S0 * trueBerG11NormDenom p q = 1 := by rw [trueBerG11NormDenom_def]; linarith
  have hD_ne : trueBerG11NormDenom p q ≠ 0 := trueBerG11NormDenom_ne_zero (le_of_lt hp0) hq_nonneg
  have hS0 : S0 = 1 / trueBerG11NormDenom p q := by field_simp at hD_eq ⊢; linarith
  have hidle : ∀ n : ℕ, 1 ≤ n → π n 0 = trueBerG11Stationary p q n 0 := fun n hn ↦ by
    rw [hconv_id n hn, hS0, trueBerG11Stationary_zero_of_one_le p q hn]; ring
  intro n m; by_cases hmn : m < n
  · rcases m with _ | m'
    · exact hidle n hmn
    · rw [hrel (m' + 1) n (Nat.le_add_left 1 m') hmn, hidle (n - (m' + 1)) (by omega),
        trueBerG11Stationary_zero_of_one_le p q (by omega),
        trueBerG11Stationary_of_pos_of_lt p q (Nat.succ_pos m') hmn]; ring
  · rw [hπ_zero n m (Nat.not_lt.mp hmn), trueBerG11Stationary_eq_zero_of_le p q (Nat.not_lt.mp hmn)]

/-- Repaired Theorem 2: existence and uniqueness of the normalized stationary distribution for the
physical $\mathrm{Ber/G/1/1}$ queue, valid for every finite-mean service law without $q_1 > 0$. -/
theorem existsUnique_isTrueStationaryDistribution {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    ∃! π : ℕ → ℕ → ℝ,
      IsTrueStationaryDistribution p q π ∧ HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2) 1 := by
  refine ⟨trueBerG11Stationary p q,
    ⟨trueBerG11Stationary_isTrueStationaryDistribution hp0 hp1 hq_nonneg hq_sum hq1,
      trueBerG11Stationary_hasSum_one hp0 hp1 hq_nonneg hq_sum hq1 htail_sum⟩, ?_⟩
  intro π ⟨hπ, hπ_sum⟩; ext n m
  exact eq_trueBerG11Stationary_of_isTrueStationaryDistribution hπ hπ_sum hp0 hq_nonneg
    hq_sum htail_sum n m

end Papers.arxiv_2109_00246
