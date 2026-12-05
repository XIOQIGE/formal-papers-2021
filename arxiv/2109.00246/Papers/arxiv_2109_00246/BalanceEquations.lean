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
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
public import Papers.arxiv_2109_00246.SamplePathAoI

/-!
# Two-Dimensional Age-State Process, Transition Kernel, and Stationary Balance Equations

This module formalizes Section III-A (Part 1) of Jixiang Zhang and Yinfei Xu, *On Age of
Information for Discrete Time Status Updating System With Ber/G/1/1 Queues* (`arXiv:2109.00246v1`):
the geometric interarrival law, general discrete service time tail and conditional transition
probabilities, the two-dimensional age-state space `AgeState`, the transition kernel and
discrete-time Markov process law corresponding to the paper's literal Equations (2)–(4), Theorem 1
(stationary balance equations, Equation (5)), and the closed-form stationary definitions (Equations
(6)–(9)). See `TrueBerG11.lean` and `README.md` (`## Formalization Notes`) for the physical
`Ber/G/1/1` off-by-one repair.

## Main declarations

- `interarrivalProb`, `interarrivalPMF`: geometric packet interarrival law of the Bernoulli
  arrival stream.
- `serviceTail`, `condServiceContProb`, `condServiceCompProb`: general discrete service time tail
  and conditional one-step service continuation and completion probabilities.
- `AgeState`, `berG11Transition`, `berG11PMF`, `berG11Kernel`, `berG11ProcessLaw`: nominal
  two-dimensional age-state space $\{(n, m) \in \mathbb{N}^2 : n > m \ge 0\}$, transition kernel
  via `ProbabilityTheory.Kernel.ofPMF`, and Markov chain path law via
  `TauCeti.Probability.markovChainLaw`.
- `IsStationaryDistribution`, `isStationaryDistribution_iff_balance_equations`: stationary balance
  equations (Theorem 1, Equation (5)) and their equivalence to stationarity under the transition
  kernel.
- `berG11AuxF`, `berG11NormDenom`, `berG11Stationary`, `berG11AoIPMF`, `berG11AoICDF`: closed-form
  auxiliary sequence $F(p, n)$, normalization denominator, stationary age-state distribution
  $\pi_{(n, m)}$, marginal AoI distribution, and cumulative AoI distribution (Equations (6)–(9)).

## Source correspondence

- Section III-A, lines 537–554, Equations (2)–(4), and line 605: `interarrivalProb`,
  `hasSum_interarrivalProb`, `interarrivalPMF`, `serviceTail`, `condServiceContProb`,
  `condServiceCompProb`, `AgeState`, `berG11Transition`, `berG11PMF`, `berG11Kernel`,
  `berG11ProcessLaw`.
- Section III-A, Theorem 1 and Equations (5)–(9): `tsum_mul_berG11Transition_succ_succ`,
  `tsum_mul_berG11Transition_one`, `tsum_mul_berG11Transition_zero`,
  `tsum_mul_berG11Transition_one_zero`, `stationary_eq_succ_succ`, `stationary_eq_one`,
  `stationary_eq_zero`, `stationary_eq_one_zero`, `isStationaryDistribution_iff_balance_equations`,
  `berG11AuxF`, `berG11NormDenom`, `berG11Stationary`, `berG11AoIPMF`, `berG11AoICDF`.
-/

public section

namespace Papers.arxiv_2109_00246

open Filter Topology BigOperators

/-! ## Section III-A: Interarrival Distribution and General Service Time Law -/

/-- Helper packaging a nonnegative real-valued probability weight summing to $1$ as a `PMF`. -/
noncomputable def pmfOfReal {α : Type*} (f : α → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_sum : HasSum f 1) : PMF α :=
  ⟨fun x ↦ ENNReal.ofReal (f x), by
    have h_nnreal : HasSum (fun x ↦ Real.toNNReal (f x)) 1 := by
      rw [← NNReal.hasSum_coe, NNReal.coe_one]
      have h_eq : (fun x ↦ (Real.toNNReal (f x) : ℝ)) = f :=
        funext (fun x ↦ Real.coe_toNNReal (f x) (hf_nonneg x))
      rwa [h_eq]
    exact ENNReal.hasSum_coe.mpr h_nnreal⟩

@[simp, grind =]
theorem pmfOfReal_apply {α : Type*} (f : α → ℝ) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_sum : HasSum f 1) (x : α) :
    pmfOfReal f hf_nonneg hf_sum x = ENNReal.ofReal (f x) := by rfl

/-- Geometric interarrival probability $\Pr\{A = j\} = (1 - p)^{j - 1} p$ for $j \ge 1$ and $0$ for
$j = 0$, describing independent Bernoulli slot arrivals with probability $p$. -/
def interarrivalProb (p : ℝ) (j : ℕ) : ℝ := if 1 ≤ j then (1 - p) ^ (j - 1) * p else 0

theorem interarrivalProb_def (p : ℝ) (j : ℕ) :
    interarrivalProb p j = if 1 ≤ j then (1 - p) ^ (j - 1) * p else 0 := by rfl

@[simp, grind =]
theorem interarrivalProb_zero (p : ℝ) : interarrivalProb p 0 = 0 := by simp [interarrivalProb]

theorem interarrivalProb_of_one_le (p : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    interarrivalProb p j = (1 - p) ^ (j - 1) * p := by simp [interarrivalProb, hj]

@[simp, grind =]
theorem interarrivalProb_succ (p : ℝ) (k : ℕ) :
    interarrivalProb p (k + 1) = (1 - p) ^ k * p := by simp [interarrivalProb]

theorem interarrivalProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ interarrivalProb p j := by
  unfold interarrivalProb; split_ifs
  · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) _) hp0
  · exact le_rfl

/-- The geometric interarrival distribution sums to $1$ for any $p \in (0, 1]$. -/
theorem hasSum_interarrivalProb {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (interarrivalProb p) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, interarrivalProb_zero, sub_zero, interarrivalProb_succ]
  have hgeom : HasSum (fun k : ℕ ↦ (1 - p) ^ k) (1 - (1 - p))⁻¹ :=
    hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)
  have hmul := hgeom.mul_right p
  have hp_eq : (1 - (1 - p))⁻¹ * p = 1 := by
    rw [sub_sub_cancel, inv_mul_cancel₀ (ne_of_gt hp0)]
  rwa [hp_eq] at hmul

theorem tsum_interarrivalProb {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' j : ℕ, interarrivalProb p j) = 1 := (hasSum_interarrivalProb hp0 hp1).tsum_eq

/-- The interarrival time probability mass function on $\mathbb{N}$ for $0 < p \le 1$. -/
noncomputable def interarrivalPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : PMF ℕ :=
  pmfOfReal (interarrivalProb p) (interarrivalProb_nonneg (le_of_lt hp0) hp1)
    (hasSum_interarrivalProb hp0 hp1)

@[simp, grind =]
theorem interarrivalPMF_apply (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (j : ℕ) :
    interarrivalPMF p hp0 hp1 j = ENNReal.ofReal (interarrivalProb p j) := by rfl

/-- Service time survival probability (tail sum) $\Pr\{B > m\} = \sum_{l = m + 1}^{\infty} q_l$. -/
noncomputable def serviceTail (q : ℕ → ℝ) (m : ℕ) : ℝ := ∑' k : ℕ, q (m + 1 + k)

theorem serviceTail_def (q : ℕ → ℝ) (m : ℕ) :
    serviceTail q m = ∑' k : ℕ, q (m + 1 + k) := by rfl

theorem serviceTail_nonneg {q : ℕ → ℝ} (hq : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (m : ℕ) :
    0 ≤ serviceTail q m := tsum_nonneg (fun k ↦ hq (m + 1 + k) (by omega))

theorem serviceTail_sub_one_eq_tsum (q : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    serviceTail q (m - 1) = ∑' l : ℕ, q (m + l) := by
  unfold serviceTail; congr 1; ext l; rw [Nat.sub_add_cancel hm]

theorem serviceTail_eq_add {q : ℕ → ℝ} (hq : Summable q) (m : ℕ) :
    serviceTail q m = q (m + 1) + serviceTail q (m + 1) := by
  unfold serviceTail
  have hsum : Summable (fun k : ℕ ↦ q (m + 1 + k)) := by
    have hshift : (fun k : ℕ ↦ q (m + 1 + k)) = (fun k : ℕ ↦ q (k + (m + 1))) :=
      funext (fun _ ↦ by rw [Nat.add_comm])
    rw [hshift]; exact (summable_nat_add_iff (m + 1)).mpr hq
  rw [hsum.tsum_eq_zero_add]; simp only [Nat.add_zero]; congr 2; ext k; ring_nf

theorem serviceTail_zero {q : ℕ → ℝ} (hq : (∑' k : ℕ, q (k + 1)) = 1) :
    serviceTail q 0 = 1 := by
  unfold serviceTail
  have hshift : (fun k : ℕ ↦ q (0 + 1 + k)) = (fun k : ℕ ↦ q (k + 1)) :=
    funext (fun _ ↦ by ring_nf)
  rw [hshift, hq]

theorem serviceTail_one {q : ℕ → ℝ} (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    serviceTail q 1 = 1 - q 1 := by
  have h0 := serviceTail_zero hq1; rw [serviceTail_eq_add hq_sum 0] at h0; linarith

/-- Conditional one-step service continuation probability
$\Pr\{B > m \mid B > m - 1\} = \frac{\sum_{l = m + 1}^{\infty} q_l}{\sum_{l = m}^{\infty} q_l}$. -/
noncomputable def condServiceContProb (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  serviceTail q m / serviceTail q (m - 1)

theorem condServiceContProb_def (q : ℕ → ℝ) (m : ℕ) :
    condServiceContProb q m = serviceTail q m / serviceTail q (m - 1) := by rfl

/-- Conditional one-step service completion probability
$\Pr\{B = m \mid B > m - 1\} = \frac{q_m}{\sum_{l = m}^{\infty} q_l}$. -/
noncomputable def condServiceCompProb (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  q m / serviceTail q (m - 1)

theorem condServiceCompProb_def (q : ℕ → ℝ) (m : ℕ) :
    condServiceCompProb q m = q m / serviceTail q (m - 1) := by rfl

theorem condServiceContProb_mul_serviceTail {q : ℕ → ℝ} {m : ℕ} (h : serviceTail q (m - 1) ≠ 0) :
    condServiceContProb q m * serviceTail q (m - 1) = serviceTail q m :=
  div_mul_cancel₀ (serviceTail q m) h

theorem condServiceCompProb_mul_serviceTail {q : ℕ → ℝ} {m : ℕ} (h : serviceTail q (m - 1) ≠ 0) :
    condServiceCompProb q m * serviceTail q (m - 1) = q m :=
  div_mul_cancel₀ (q m) h

theorem condServiceContProb_add_condServiceCompProb {q : ℕ → ℝ} (hq : Summable q) {m : ℕ}
    (hm : 1 ≤ m) (h : serviceTail q (m - 1) ≠ 0) :
    condServiceContProb q m + condServiceCompProb q m = 1 := by
  unfold condServiceContProb condServiceCompProb; rw [← add_div]
  have htail : serviceTail q (m - 1) = q m + serviceTail q m := by
    have h1 := serviceTail_eq_add hq (m - 1); rwa [Nat.sub_add_cancel hm] at h1
  rw [add_comm, ← htail, div_self h]

/-! ## Section III-A: Two-Dimensional Age-State Space and Transition Kernel -/

/-- The valid two-dimensional age-state space
$\mathrm{AoI}_{\mathrm{Ber/G/1/1}} = \{(n, m) \in \mathbb{N}^2 : n > m \ge 0\}$, where `aoi` is
the destination AoI $n$ and `packetAge` is the age $m$ of the packet currently in service ($m = 0$
when idle). -/
@[ext]
structure AgeState where
  /-- Destination Age of Information $n \ge 1$. -/
  aoi : ℕ
  /-- Age $m$ of the packet currently in service ($m = 0$ when the server is idle). -/
  packetAge : ℕ
  /-- Invariant $m < n$. -/
  packetAge_lt_aoi : packetAge < aoi
  deriving DecidableEq

/-- Coordinate embedding of `AgeState` into $\mathbb{N} \times \mathbb{N}$. -/
def AgeState.toProd (s : AgeState) : ℕ × ℕ := (s.aoi, s.packetAge)

theorem AgeState.toProd_def (s : AgeState) : s.toProd = (s.aoi, s.packetAge) := by rfl

theorem AgeState.toProd_injective : Function.Injective AgeState.toProd := by
  intro s₁ s₂ h
  exact AgeState.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem AgeState.one_le_aoi (s : AgeState) : 1 ≤ s.aoi := by
  have h := s.packetAge_lt_aoi; omega

instance instCountableAgeState : Countable AgeState :=
  AgeState.toProd_injective.countable

/-- Discrete measurable space structure on `AgeState`. -/
instance instMeasurableSpaceAgeState : MeasurableSpace AgeState := ⊤

instance instDiscreteMeasurableSpaceAgeState : DiscreteMeasurableSpace AgeState :=
  ⟨fun _ ↦ trivial⟩

/-- One-step state transition probability $P_{(n, m), (i, j)}$ corresponding literally to Equations
(2)–(4) and line 605 of `arXiv:2109.00246v1` with Bernoulli arrival parameter $p$ and service time
distribution $q$. See `trueBerG11Transition` in `TrueBerG11.lean` for the physical
$\mathrm{Ber/G/1/1}$ transition probabilities (which agree identically with `berG11Transition` for
geometric service). -/
noncomputable def berG11Transition (p : ℝ) (q : ℕ → ℝ) (n m i j : ℕ) : ℝ :=
  if m < n then
    if m = 0 then
      if i = n + 1 ∧ j = 0 then 1 - p
      else if i = n + 1 ∧ j = 1 then p * serviceTail q 1
      else if i = 1 ∧ j = 0 then p * q 1
      else 0
    else
      if i = n + 1 ∧ j = m + 1 then condServiceContProb q m
      else if i = m + 1 ∧ j = 0 then condServiceCompProb q m
      else 0
  else 0

theorem berG11Transition_def (p : ℝ) (q : ℕ → ℝ) (n m i j : ℕ) :
    berG11Transition p q n m i j =
      if m < n then
        if m = 0 then
          if i = n + 1 ∧ j = 0 then 1 - p
          else if i = n + 1 ∧ j = 1 then p * serviceTail q 1
          else if i = 1 ∧ j = 0 then p * q 1 else 0
        else
          if i = n + 1 ∧ j = m + 1 then condServiceContProb q m
          else if i = m + 1 ∧ j = 0 then condServiceCompProb q m else 0
      else 0 := by rfl

/-- Busy-server service continuation transition (Equation (2)): for $n > m > 0$,
$P_{(n, m), (n + 1, m + 1)} = \Pr\{B > m \mid B > m - 1\}$. -/
@[simp, grind =]
theorem berG11Transition_succ_succ (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    berG11Transition p q n m (n + 1) (m + 1) = condServiceContProb q m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm; simp [berG11Transition, hmn, hm0]

/-- Busy-server service completion transition (Equation (3)): for $n > m > 0$,
$P_{(n, m), (m + 1, 0)} = \Pr\{B = m \mid B > m - 1\}$. -/
@[simp, grind =]
theorem berG11Transition_comp_zero (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    berG11Transition p q n m (m + 1) 0 = condServiceCompProb q m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm; simp [berG11Transition, hmn, hm0]

/-- Idle-server no-arrival transition (Equation (4)): for $n \ge 1$,
$P_{(n, 0), (n + 1, 0)} = 1 - p$. -/
@[simp, grind =]
theorem berG11Transition_idle_idle (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berG11Transition p q n 0 (n + 1) 0 = 1 - p := by
  have hn0 : 0 < n := hn; simp [berG11Transition, hn0]

/-- Idle-server arrival with multi-slot service transition: for $n \ge 1$,
$P_{(n, 0), (n + 1, 1)} = p \Pr\{B > 1\}$. -/
@[simp, grind =]
theorem berG11Transition_idle_busy (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berG11Transition p q n 0 (n + 1) 1 = p * serviceTail q 1 := by
  have hn0 : 0 < n := hn; simp [berG11Transition, hn0]

/-- Idle-server arrival with single-slot service completion transition: for $n \ge 1$,
$P_{(n, 0), (1, 0)} = p \Pr\{B = 1\}$. -/
@[simp, grind =]
theorem berG11Transition_idle_one_zero (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berG11Transition p q n 0 1 0 = p * q 1 := by
  have hn0 : 0 < n := hn; have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [berG11Transition, hn0, hne]

@[simp, grind =]
theorem berG11Transition_eq_zero_of_le (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m) (i j : ℕ) :
    berG11Transition p q n m i j = 0 := by
  have hnot : ¬m < n := Nat.not_lt.mpr hnm; simp [berG11Transition, hnot]

/-- Any target state $(i, j)$ with nonzero transition weight from $(n, m)$ satisfies $j < i$. -/
theorem berG11Transition_target_lt {p : ℝ} {q : ℕ → ℝ} {n m i j : ℕ}
    (h : berG11Transition p q n m i j ≠ 0) : j < i := by
  unfold berG11Transition at h; split_ifs at h <;> first | contradiction | omega

theorem berG11Transition_eq_zero_of_target_le (p : ℝ) (q : ℕ → ℝ) (n m : ℕ) {i j : ℕ}
    (hij : i ≤ j) : berG11Transition p q n m i j = 0 := by
  by_contra hne; exact Nat.not_lt.mpr hij (berG11Transition_target_lt hne)

theorem berG11Transition_nonneg {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (n m i j : ℕ) :
    0 ≤ berG11Transition p q n m i j := by
  unfold berG11Transition
  split_ifs with hmn hm0 h1 h2 h3 h4 h5
  · linarith
  · exact mul_nonneg hp0 (serviceTail_nonneg hq 1)
  · exact mul_nonneg hp0 (hq 1 le_rfl)
  · exact le_rfl
  · exact div_nonneg (serviceTail_nonneg hq m) (serviceTail_nonneg hq (m - 1))
  · exact div_nonneg (hq m (Nat.one_le_iff_ne_zero.mpr hm0)) (serviceTail_nonneg hq (m - 1))
  · exact le_rfl
  · exact le_rfl

/-- Outgoing transition probabilities from an idle age-state $(n, 0)$ ($n \ge 1$) sum to $1$. -/
theorem hasSum_berG11Transition_idle {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun s : ℕ × ℕ ↦ berG11Transition p q n 0 s.1 s.2) 1 := by
  let S : Finset (ℕ × ℕ) := {(n + 1, 0), (n + 1, 1), (1, 0)}
  have h_out : ∀ s ∉ S, berG11Transition p q n 0 s.1 s.2 = 0 := by
    intro ⟨i, j⟩ hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hs
    rcases hs with ⟨h1, h2, h3⟩; have hn0 : 0 < n := hn
    simp [berG11Transition, hn0, h1, h2, h3]
  have h12 : (n + 1, 0) ≠ (n + 1, 1) := by simp
  have h13 : (n + 1, 0) ≠ (1, 0) := fun h ↦ by have : n + 1 = 1 := congrArg Prod.fst h; omega
  have h23 : (n + 1, 1) ≠ (1, 0) := by simp
  have hsum_S : (∑ s ∈ S, berG11Transition p q n 0 s.1 s.2) = 1 := by
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
      or_self, not_false_eq_true, Finset.sum_singleton]
    rw [berG11Transition_idle_idle p q hn, berG11Transition_idle_busy p q hn,
      berG11Transition_idle_one_zero p q hn, serviceTail_one hq_sum hq1]
    ring
  rw [← hsum_S]
  exact hasSum_sum_of_ne_finset_zero h_out

/-- Outgoing transition probabilities from a busy age-state $(n, m)$ ($0 < m < n$) sum to $1$. -/
theorem hasSum_berG11Transition_busy {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) (htail : serviceTail q (m - 1) ≠ 0) :
    HasSum (fun s : ℕ × ℕ ↦ berG11Transition p q n m s.1 s.2) 1 := by
  let S : Finset (ℕ × ℕ) := {(n + 1, m + 1), (m + 1, 0)}
  have h_out : ∀ s ∉ S, berG11Transition p q n m s.1 s.2 = 0 := by
    intro ⟨i, j⟩ hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hs
    rcases hs with ⟨h1, h2⟩; have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    simp [berG11Transition, hmn, hm0, h1, h2]
  have h12 : (n + 1, m + 1) ≠ (m + 1, 0) := fun h ↦ by
    have : m + 1 = 0 := congrArg Prod.snd h; omega
  have hsum_S : (∑ s ∈ S, berG11Transition p q n m s.1 s.2) = 1 := by
    simp only [S, Finset.sum_insert, Finset.mem_singleton, h12, not_false_eq_true,
      Finset.sum_singleton]
    rw [berG11Transition_succ_succ p q hm hmn, berG11Transition_comp_zero p q hm hmn]
    exact condServiceContProb_add_condServiceCompProb hq_sum hm htail
  rw [← hsum_S]
  exact hasSum_sum_of_ne_finset_zero h_out

/-- Outgoing transition probabilities from any valid age-state $(n, m)$ ($m < n$) sum to $1$. -/
theorem hasSum_berG11Transition {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {n m : ℕ} (hmn : m < n)
    (htail : m ≠ 0 → serviceTail q (m - 1) ≠ 0) :
    HasSum (fun s : ℕ × ℕ ↦ berG11Transition p q n m s.1 s.2) 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · exact hasSum_berG11Transition_idle hq_sum hq1 hmn
  · exact hasSum_berG11Transition_busy hq_sum hm hmn (htail (Nat.ne_of_gt hm))

theorem tsum_berG11Transition {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {n m : ℕ} (hmn : m < n)
    (htail : m ≠ 0 → serviceTail q (m - 1) ≠ 0) :
    (∑' s : ℕ × ℕ, berG11Transition p q n m s.1 s.2) = 1 :=
  (hasSum_berG11Transition hq_sum hq1 hmn htail).tsum_eq

/-- Outgoing transition probabilities restricted to `AgeState` sum to $1$. -/
theorem hasSum_berG11Transition_ageState {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (s : AgeState)
    (htail : s.packetAge ≠ 0 → serviceTail q (s.packetAge - 1) ≠ 0) :
    HasSum (fun t : AgeState ↦ berG11Transition p q s.aoi s.packetAge t.aoi t.packetAge) 1 := by
  change HasSum
    ((fun x : ℕ × ℕ ↦ berG11Transition p q s.aoi s.packetAge x.1 x.2) ∘ AgeState.toProd) 1
  rw [AgeState.toProd_injective.hasSum_iff]
  · exact hasSum_berG11Transition hq_sum hq1 s.packetAge_lt_aoi htail
  · intro ⟨i, j⟩ hmem
    have hij : i ≤ j := by
      by_contra hlt; exact hmem ⟨⟨i, j, Nat.lt_of_not_le hlt⟩, rfl⟩
    exact berG11Transition_eq_zero_of_target_le p q s.aoi s.packetAge hij

/-- The one-step transition probability mass function on `AgeState` for the literal
Equations (2)–(4) age-state Markov chain. -/
noncomputable def berG11PMF (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0) (s : AgeState) : PMF AgeState :=
  pmfOfReal (fun t : AgeState ↦ berG11Transition p q s.aoi s.packetAge t.aoi t.packetAge)
    (fun t ↦ berG11Transition_nonneg hp0 hp1 hq_nonneg s.aoi s.packetAge t.aoi t.packetAge)
    (hasSum_berG11Transition_ageState hq_sum hq1 s
      (fun hm ↦ htail s.packetAge (Nat.one_le_iff_ne_zero.mpr hm)))

@[simp, grind =]
theorem berG11PMF_apply (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0) (s t : AgeState) :
    berG11PMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail s t =
      ENNReal.ofReal (berG11Transition p q s.aoi s.packetAge t.aoi t.packetAge) := by rfl

/-- The Markov transition kernel on `AgeState` constructed via `ProbabilityTheory.Kernel.ofPMF`. -/
noncomputable def berG11Kernel (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0) :
    ProbabilityTheory.Kernel AgeState AgeState :=
  ProbabilityTheory.Kernel.ofPMF (berG11PMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail)

theorem berG11Kernel_def (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0) :
    berG11Kernel p q hp0 hp1 hq_nonneg hq_sum hq1 htail =
      ProbabilityTheory.Kernel.ofPMF
        (berG11PMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail) := by rfl

instance instIsMarkovKernelBerG11Kernel (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0) :
    ProbabilityTheory.IsMarkovKernel (berG11Kernel p q hp0 hp1 hq_nonneg hq_sum hq1 htail) := by
  rw [berG11Kernel_def]; infer_instance

/-- Path law of the discrete-time two-dimensional age-state Markov process on `ℕ → AgeState` with
initial distribution `ν` and transition kernel `berG11Kernel`. -/
noncomputable def berG11ProcessLaw (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0)
    (ν : MeasureTheory.Measure AgeState) : MeasureTheory.Measure (ℕ → AgeState) :=
  TauCeti.Probability.markovChainLaw ν (berG11Kernel p q hp0 hp1 hq_nonneg hq_sum hq1 htail)

theorem berG11ProcessLaw_def (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (htail : ∀ m : ℕ, 1 ≤ m → serviceTail q (m - 1) ≠ 0)
    (ν : MeasureTheory.Measure AgeState) :
    berG11ProcessLaw p q hp0 hp1 hq_nonneg hq_sum hq1 htail ν =
      TauCeti.Probability.markovChainLaw ν
        (berG11Kernel p q hp0 hp1 hq_nonneg hq_sum hq1 htail) := by rfl

/-! ## Section III-A: Stationary Balance Equations (Theorem 1) -/

/-- Incoming transition sum at state $(n, m)$ for $n > m \ge 2$: the unique predecessor is
$(n - 1, m - 1)$ via service continuation. -/
theorem tsum_mul_berG11Transition_succ_succ (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∑' s : ℕ × ℕ, π s.1 s.2 * berG11Transition p q s.1 s.2 n m) =
      π (n - 1) (m - 1) * condServiceContProb q (m - 1) := by
  rw [tsum_eq_single (n - 1, m - 1)]
  · have hm1 : 0 < m - 1 := by omega
    have hmn1 : m - 1 < n - 1 := by omega
    have h_eq : berG11Transition p q (n - 1) (m - 1) n m = condServiceContProb q (m - 1) := by
      have hn : n - 1 + 1 = n := by omega
      have hm' : m - 1 + 1 = m := by omega
      nth_rw 2 [← hn]; nth_rw 2 [← hm']; exact berG11Transition_succ_succ p q hm1 hmn1
    rw [h_eq]
  · intro ⟨a, b⟩ hne
    have hne' : ¬(n = a + 1 ∧ m = b + 1) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    have hzero : berG11Transition p q a b n m = 0 := by
      unfold berG11Transition; split_ifs <;> (try rfl) <;> omega
    rw [hzero, mul_zero]

/-- Incoming transition sum at state $(n, 1)$ for $n \ge 2$: the unique predecessor is
$(n - 1, 0)$ via an arrival with service time $B > 1$. -/
theorem tsum_mul_berG11Transition_one (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑' s : ℕ × ℕ, π s.1 s.2 * berG11Transition p q s.1 s.2 n 1) =
      π (n - 1) 0 * (p * serviceTail q 1) := by
  rw [tsum_eq_single (n - 1, 0)]
  · have hn1 : 1 ≤ n - 1 := by omega
    have h_eq : berG11Transition p q (n - 1) 0 n 1 = p * serviceTail q 1 := by
      have hn' : n - 1 + 1 = n := by omega
      nth_rw 2 [← hn']; exact berG11Transition_idle_busy p q hn1
    rw [h_eq]
  · intro ⟨a, b⟩ hne
    have hzero : berG11Transition p q a b n 1 = 0 := by
      by_cases hb0 : b = 0
      · subst hb0; have ha : a ≠ n - 1 := fun h ↦ hne (Prod.ext h rfl)
        have ha' : n ≠ a + 1 := by omega
        simp [berG11Transition, ha']
      · simp [berG11Transition, hb0]
    rw [hzero, mul_zero]

/-- Incoming transition sum at state $(n, 0)$ for $n \ge 2$: predecessors are $(n - 1, 0)$ via no
arrival and $(k, n - 1)$ for all $k \ge n$ via service completion. -/
theorem hasSum_mul_berG11Transition_zero (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    (hπ0 : ∀ a b : ℕ, a ≤ b → π a b = 0)
    {n : ℕ} (hn : 2 ≤ n) (hsum : Summable (fun k : ℕ ↦ π (n + k) (n - 1))) :
    HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2 * berG11Transition p q s.1 s.2 n 0)
      (π (n - 1) 0 * (1 - p) +
        (∑' k : ℕ, π (n + k) (n - 1)) * condServiceCompProb q (n - 1)) := by
  let f₁ : ℕ × ℕ → ℝ := fun s ↦ if s = (n - 1, 0) then π (n - 1) 0 * (1 - p) else 0
  let g : ℕ → ℕ × ℕ := fun k ↦ (n + k, n - 1)
  let f₂ : ℕ × ℕ → ℝ := fun s ↦
    if n ≤ s.1 ∧ s.2 = n - 1 then π s.1 (n - 1) * condServiceCompProb q (n - 1) else 0
  have hf_eq : (fun s : ℕ × ℕ ↦ π s.1 s.2 * berG11Transition p q s.1 s.2 n 0) =
      fun s ↦ f₁ s + f₂ s := by
    ext ⟨a, b⟩; dsimp [f₁, f₂]
    by_cases hab : b < a
    · by_cases hb0 : b = 0
      · subst hb0
        have hnot2 : ¬(n ≤ a ∧ (0 : ℕ) = n - 1) := by omega
        simp only [hnot2, ↓reduceIte, add_zero]
        by_cases ha : a = n - 1
        · subst ha; simp only [↓reduceIte]; have hn1 : 1 ≤ n - 1 := by omega
          have h_tr : berG11Transition p q (n - 1) 0 n 0 = 1 - p := by
            have hn' : n - 1 + 1 = n := by omega
            nth_rw 2 [← hn']; exact berG11Transition_idle_idle p q hn1
          rw [h_tr]
        · have hne : (a, (0 : ℕ)) ≠ (n - 1, 0) := fun h ↦ ha (congrArg Prod.fst h)
          have ha' : n ≠ a + 1 := by omega
          have hn1 : n ≠ 1 := by omega
          simp [hne, berG11Transition, hab, ha', hn1]
      · have hne1 : (a, b) ≠ (n - 1, 0) := fun h ↦ hb0 (congrArg Prod.snd h)
        simp only [hne1, ↓reduceIte, zero_add]
        by_cases hb : b = n - 1
        · subst hb; have hna : n ≤ a := by omega
          simp only [hna, and_self, ↓reduceIte]; have hm1 : 0 < n - 1 := by omega
          have h_tr : berG11Transition p q a (n - 1) n 0 = condServiceCompProb q (n - 1) := by
            have hn' : n - 1 + 1 = n := by omega
            nth_rw 2 [← hn']; exact berG11Transition_comp_zero p q hm1 hab
          rw [h_tr]
        · have hnot2 : ¬(n ≤ a ∧ b = n - 1) := fun h ↦ hb h.2
          have hb' : n ≠ b + 1 := fun h ↦ hb (by omega)
          simp [hnot2, berG11Transition, hab, hb0, hb']
    · rw [hπ0 a b (Nat.not_lt.mp hab), zero_mul]
      have hne1 : (a, b) ≠ (n - 1, 0) := fun h ↦ by
        have := congrArg Prod.fst h; have := congrArg Prod.snd h; omega
      have hnot2 : ¬(n ≤ a ∧ b = n - 1) := by omega
      simp [hne1, hnot2]
  rw [hf_eq]
  have hf₁ : HasSum f₁ (π (n - 1) 0 * (1 - p)) := hasSum_ite_eq (n - 1, 0) _
  have hginj : Function.Injective g := fun k₁ k₂ hk ↦ by
    have : n + k₁ = n + k₂ := congrArg Prod.fst hk; omega
  have hf₂ : HasSum f₂ ((∑' k : ℕ, π (n + k) (n - 1)) * condServiceCompProb q (n - 1)) := by
    rw [← hginj.hasSum_iff]
    · have hfg : (f₂ ∘ g) =
          fun k : ℕ ↦ π (n + k) (n - 1) * condServiceCompProb q (n - 1) := by
        ext k; dsimp [f₂, g]; simp [Nat.le_add_right n k]
      rw [hfg]; exact hsum.hasSum.mul_right (condServiceCompProb q (n - 1))
    · intro ⟨a, b⟩ hmem; dsimp [f₂]
      have hnot : ¬(n ≤ a ∧ b = n - 1) := by
        rintro ⟨hna, rfl⟩; exact hmem ⟨a - n, Prod.ext (Nat.add_sub_of_le hna) rfl⟩
      simp [hnot]
  exact hf₁.add hf₂

theorem tsum_mul_berG11Transition_zero (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    (hπ0 : ∀ a b : ℕ, a ≤ b → π a b = 0)
    {n : ℕ} (hn : 2 ≤ n) (hsum : Summable (fun k : ℕ ↦ π (n + k) (n - 1))) :
    (∑' s : ℕ × ℕ, π s.1 s.2 * berG11Transition p q s.1 s.2 n 0) =
      π (n - 1) 0 * (1 - p) +
        (∑' k : ℕ, π (n + k) (n - 1)) * condServiceCompProb q (n - 1) :=
  (hasSum_mul_berG11Transition_zero p q π hπ0 hn hsum).tsum_eq

/-- Incoming transition sum at state $(1, 0)$: predecessors are all idle states $(k, 0)$ ($k \ge 1$)
via an arriving packet that completes service in a single time slot. -/
theorem hasSum_mul_berG11Transition_one_zero (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    (hπ0 : ∀ a b : ℕ, a ≤ b → π a b = 0) (hsum : Summable (fun k : ℕ ↦ π (k + 1) 0)) :
    HasSum (fun s : ℕ × ℕ ↦ π s.1 s.2 * berG11Transition p q s.1 s.2 1 0)
      ((∑' k : ℕ, π (k + 1) 0) * (p * q 1)) := by
  let g : ℕ → ℕ × ℕ := fun k ↦ (k + 1, 0)
  have hginj : Function.Injective g := fun k₁ k₂ hk ↦ by
    have : k₁ + 1 = k₂ + 1 := congrArg Prod.fst hk; omega
  rw [← hginj.hasSum_iff]
  · have hfg : ((fun s : ℕ × ℕ ↦ π s.1 s.2 * berG11Transition p q s.1 s.2 1 0) ∘ g) =
        fun k : ℕ ↦ π (k + 1) 0 * (p * q 1) := by
      ext k; dsimp [g]; rw [berG11Transition_idle_one_zero p q (Nat.le_add_left 1 k)]
    rw [hfg]; exact hsum.hasSum.mul_right (p * q 1)
  · intro ⟨a, b⟩ hmem
    by_cases hab : b < a
    · by_cases hb0 : b = 0
      · subst hb0; exfalso; exact hmem ⟨a - 1, Prod.ext (Nat.sub_add_cancel hab) rfl⟩
      · have h_tr : berG11Transition p q a b 1 0 = 0 := by
          unfold berG11Transition; split_ifs <;> (try rfl) <;> omega
        rw [h_tr, mul_zero]
    · rw [hπ0 a b (Nat.not_lt.mp hab), zero_mul]

theorem tsum_mul_berG11Transition_one_zero (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    (hπ0 : ∀ a b : ℕ, a ≤ b → π a b = 0) (hsum : Summable (fun k : ℕ ↦ π (k + 1) 0)) :
    (∑' s : ℕ × ℕ, π s.1 s.2 * berG11Transition p q s.1 s.2 1 0) =
      (∑' k : ℕ, π (k + 1) 0) * (p * q 1) :=
  (hasSum_mul_berG11Transition_one_zero p q π hπ0 hsum).tsum_eq

/-- Predicate asserting that $\pi : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ vanishes outside the
valid age-state space $\{(n, m) : n > m \ge 0\}$ and satisfies the global stationary balance
relation $\pi_{(i, j)} = \sum_{(n, m)} \pi_{(n, m)} P_{(n, m), (i, j)}$ for all $i > j \ge 0$
under `berG11Transition`. -/
def IsStationaryDistribution (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ) : Prop :=
  (∀ n m : ℕ, n ≤ m → π n m = 0) ∧
    ∀ i j : ℕ, j < i → π i j = ∑' s : ℕ × ℕ, π s.1 s.2 * berG11Transition p q s.1 s.2 i j

theorem IsStationaryDistribution_def (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ) :
    IsStationaryDistribution p q π =
      ((∀ n m : ℕ, n ≤ m → π n m = 0) ∧
        ∀ i j : ℕ, j < i →
          π i j = ∑' s : ℕ × ℕ, π s.1 s.2 * berG11Transition p q s.1 s.2 i j) := by rfl

@[simp, grind =]
theorem isStationaryDistribution_iff (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ) :
    IsStationaryDistribution p q π ↔
      (∀ n m : ℕ, n ≤ m → π n m = 0) ∧
        ∀ i j : ℕ, j < i →
          π i j = ∑' s : ℕ × ℕ, π s.1 s.2 * berG11Transition p q s.1 s.2 i j := Iff.rfl

/-- First stationary equation (Theorem 1, Equation (5), line 1): for $n > m \ge 2$,
$\pi_{(n, m)} = \pi_{(n - 1, m - 1)} \Pr\{B > m - 1 \mid B > m - 2\}$. -/
theorem stationary_eq_succ_succ {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    π n m = π (n - 1) (m - 1) * condServiceContProb q (m - 1) := by
  rw [hπ.2 n m hmn, tsum_mul_berG11Transition_succ_succ p q π hm hmn]

/-- Second stationary equation (Theorem 1, Equation (5), line 2): for $n \ge 2$,
$\pi_{(n, 1)} = \pi_{(n - 1, 0)} p \Pr\{B > 1\}$. -/
theorem stationary_eq_one {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) {n : ℕ} (hn : 2 ≤ n) :
    π n 1 = π (n - 1) 0 * (p * serviceTail q 1) := by
  rw [hπ.2 n 1 hn, tsum_mul_berG11Transition_one p q π hn]

/-- Third stationary equation (Theorem 1, Equation (5), line 3): for $n \ge 2$,
$\pi_{(n, 0)} = \pi_{(n - 1, 0)} (1 - p) +
\left(\sum_{k = n}^{\infty} \pi_{(k, n - 1)}\right) \Pr\{B = n - 1 \mid B > n - 2\}$. -/
theorem stationary_eq_zero {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) {n : ℕ} (hn : 2 ≤ n)
    (hsum : Summable (fun k : ℕ ↦ π (n + k) (n - 1))) :
    π n 0 = π (n - 1) 0 * (1 - p) +
      (∑' k : ℕ, π (n + k) (n - 1)) * condServiceCompProb q (n - 1) := by
  have h0n : 0 < n := by omega
  rw [hπ.2 n 0 h0n, tsum_mul_berG11Transition_zero p q π hπ.1 hn hsum]

/-- Fourth stationary equation (Theorem 1, Equation (5), line 4):
$\pi_{(1, 0)} = \left(\sum_{k = 1}^{\infty} \pi_{(k, 0)}\right) p \Pr\{B = 1\}$. -/
theorem stationary_eq_one_zero {p : ℝ} {q : ℕ → ℝ} {π : ℕ → ℕ → ℝ}
    (hπ : IsStationaryDistribution p q π) (hsum : Summable (fun k : ℕ ↦ π (k + 1) 0)) :
    π 1 0 = (∑' k : ℕ, π (k + 1) 0) * (p * q 1) := by
  rw [hπ.2 1 0 Nat.zero_lt_one, tsum_mul_berG11Transition_one_zero p q π hπ.1 hsum]

/-- Theorem 1 (Equation (5)): complete characterization of the stationary equations for the
literal Equations (2)–(4) chain. -/
theorem isStationaryDistribution_iff_balance_equations (p : ℝ) (q : ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    (hsum_idle : Summable (fun k : ℕ ↦ π (k + 1) 0))
    (hsum_comp : ∀ n : ℕ, 2 ≤ n → Summable (fun k : ℕ ↦ π (n + k) (n - 1))) :
    IsStationaryDistribution p q π ↔
      (∀ n m : ℕ, n ≤ m → π n m = 0) ∧
      (∀ n m : ℕ, 2 ≤ m → m < n →
        π n m = π (n - 1) (m - 1) * condServiceContProb q (m - 1)) ∧
      (∀ n : ℕ, 2 ≤ n → π n 1 = π (n - 1) 0 * (p * serviceTail q 1)) ∧
      (∀ n : ℕ, 2 ≤ n → π n 0 = π (n - 1) 0 * (1 - p) +
        (∑' k : ℕ, π (n + k) (n - 1)) * condServiceCompProb q (n - 1)) ∧
      (π 1 0 = (∑' k : ℕ, π (k + 1) 0) * (p * q 1)) := by
  constructor
  · intro hπ
    exact ⟨hπ.1, fun _ _ hm hmn ↦ stationary_eq_succ_succ hπ hm hmn,
      fun _ hn ↦ stationary_eq_one hπ hn, fun n hn ↦ stationary_eq_zero hπ hn (hsum_comp n hn),
      stationary_eq_one_zero hπ hsum_idle⟩
  · rintro ⟨hπ0, h1, h2, h3, h4⟩
    refine ⟨hπ0, fun n m hmn ↦ ?_⟩
    rcases m with _ | _ | m'
    · rcases n with _ | _ | n'
      · omega
      · rw [h4, tsum_mul_berG11Transition_one_zero p q π hπ0 hsum_idle]
      · have hn2 : 2 ≤ n' + 2 := by omega
        rw [h3 (n' + 2) hn2, tsum_mul_berG11Transition_zero p q π hπ0 hn2 (hsum_comp (n' + 2) hn2)]
    · have hn2 : 2 ≤ n := by omega
      rw [h2 n hn2, tsum_mul_berG11Transition_one p q π hn2]
    · have hm2 : 2 ≤ m' + 2 := by omega
      rw [h1 n (m' + 2) hm2 hmn, tsum_mul_berG11Transition_succ_succ p q π hm2 hmn]

/-! ## Section III-A: Closed-Form Stationary Solution and AoI Distribution Definitions -/

/-- Auxiliary sequence $F(p, n)$ appearing in Theorem 2 (Equation (9)): $F(p, 0) = 0$,
$F(p, 1) = 1$, and
$F(p, n) = (1 - p)^{n - 1} + \frac{1 - q_1}{q_1} \sum_{j = 0}^{n - 2} (1 - p)^j q_{n - 1 - j}$
for $n \ge 2$. -/
noncomputable def berG11AuxF (p : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => (1 - p) ^ (n + 1) +
      ((1 - q 1) / q 1) * ∑ j ∈ Finset.range (n + 1), (1 - p) ^ j * q (n + 1 - j)

@[simp, grind =]
theorem berG11AuxF_zero (p : ℝ) (q : ℕ → ℝ) : berG11AuxF p q 0 = 0 := by rfl

@[simp, grind =]
theorem berG11AuxF_one (p : ℝ) (q : ℕ → ℝ) : berG11AuxF p q 1 = 1 := by rfl

@[simp, grind =]
theorem berG11AuxF_add_two (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    berG11AuxF p q (n + 2) = (1 - p) ^ (n + 1) +
      ((1 - q 1) / q 1) * ∑ j ∈ Finset.range (n + 1), (1 - p) ^ j * q (n + 1 - j) := by rfl

theorem berG11AuxF_of_two_le (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    berG11AuxF p q n = (1 - p) ^ (n - 1) +
      ((1 - q 1) / q 1) * ∑ j ∈ Finset.range (n - 1), (1 - p) ^ j * q (n - 1 - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

theorem berG11AuxF_of_one_le (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berG11AuxF p q n = (1 - p) ^ (n - 1) +
      ((1 - q 1) / q 1) * ∑ j ∈ Finset.range (n - 1), (1 - p) ^ j * q (n - 1 - j) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · exact berG11AuxF_of_two_le p q hgt

/-- Normalization denominator $1 + p (1 - q_1) \sum_{m = 1}^{\infty} \sum_{l = m}^{\infty} q_l$
in Theorem 2 (Equations (7)–(8)). -/
noncomputable def berG11NormDenom (p : ℝ) (q : ℕ → ℝ) : ℝ :=
  1 + p * (1 - q 1) * ∑' m : ℕ, serviceTail q m

theorem berG11NormDenom_def (p : ℝ) (q : ℕ → ℝ) :
    berG11NormDenom p q = 1 + p * (1 - q 1) * ∑' m : ℕ, serviceTail q m := by rfl

/-- Closed-form stationary age-state probability $\pi_{(n, m)}$ from Theorem 2 (Equations (7)–(8)).
-/
noncomputable def berG11Stationary (p : ℝ) (q : ℕ → ℝ) (n m : ℕ) : ℝ :=
  if m < n then
    if m = 0 then (p * q 1 * berG11AuxF p q n) / berG11NormDenom p q
    else (p ^ 2 * q 1 * (1 - q 1) * berG11AuxF p q (n - m) * serviceTail q (m - 1)) /
      berG11NormDenom p q
  else 0

theorem berG11Stationary_def (p : ℝ) (q : ℕ → ℝ) (n m : ℕ) :
    berG11Stationary p q n m =
      if m < n then
        if m = 0 then (p * q 1 * berG11AuxF p q n) / berG11NormDenom p q
        else (p ^ 2 * q 1 * (1 - q 1) * berG11AuxF p q (n - m) * serviceTail q (m - 1)) /
          berG11NormDenom p q
      else 0 := by rfl

@[simp, grind =]
theorem berG11Stationary_zero_of_one_le (p : ℝ) (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berG11Stationary p q n 0 = (p * q 1 * berG11AuxF p q n) / berG11NormDenom p q := by
  have hn0 : 0 < n := hn; simp [berG11Stationary, hn0]

@[simp, grind =]
theorem berG11Stationary_of_pos_of_lt (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    berG11Stationary p q n m =
      (p ^ 2 * q 1 * (1 - q 1) * berG11AuxF p q (n - m) * serviceTail q (m - 1)) /
        berG11NormDenom p q := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm; simp [berG11Stationary, hmn, hm0]

@[simp, grind =]
theorem berG11Stationary_eq_zero_of_le (p : ℝ) (q : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    berG11Stationary p q n m = 0 := by
  have hnot : ¬m < n := Nat.not_lt.mpr hnm; simp [berG11Stationary, hnot]

/-- Stationary marginal Age of Information distribution
$\Pr\{\Delta = n\} = \sum_{m = 0}^{n - 1} \pi_{(n, m)}$ (Equation (6), Corollary 1). -/
noncomputable def berG11AoIPMF (p : ℝ) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, berG11Stationary p q n m

theorem berG11AoIPMF_def (p : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    berG11AoIPMF p q n = ∑ m ∈ Finset.range n, berG11Stationary p q n m := by rfl

@[simp, grind =]
theorem berG11AoIPMF_zero (p : ℝ) (q : ℕ → ℝ) : berG11AoIPMF p q 0 = 0 := by simp [berG11AoIPMF]

/-- Stationary cumulative Age of Information distribution function
$\Pr\{\Delta \le k\} = \sum_{n = 1}^{k} \Pr\{\Delta = n\}$ (Corollary 1). -/
noncomputable def berG11AoICDF (p : ℝ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 k, berG11AoIPMF p q n

theorem berG11AoICDF_def (p : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    berG11AoICDF p q k = ∑ n ∈ Finset.Icc 1 k, berG11AoIPMF p q n := by rfl

@[simp, grind =]
theorem berG11AoICDF_zero (p : ℝ) (q : ℕ → ℝ) : berG11AoICDF p q 0 = 0 := by simp [berG11AoICDF]

end Papers.arxiv_2109_00246
