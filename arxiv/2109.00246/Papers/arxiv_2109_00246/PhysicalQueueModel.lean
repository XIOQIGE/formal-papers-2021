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

public import Papers.arxiv_2109_00246.TrueBerG11Process

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Three-Component Physical `Ber/G/1/1` Queue Model, Figure 2 Trace, and `M/M/1/1` Error Bound

This module augments the two-dimensional age-state Markov process of `TrueBerG11Process.lean` with
the explicit remaining-service component for Jixiang Zhang and Yinfei Xu, *On Age of Information for
Discrete Time Status Updating System With Ber/G/1/1 Queues* (`arXiv:2109.00246v1`). Under standard
Lean axioms, it constructs:

- `PhysicalQueueState`: the three-component physical state $(n, m, r)$ recording destination AoI
  $n \ge 1$, in-system packet age $m < n$, and remaining service slots $r$ ($m = 0 \iff r = 0$).
- `physicalQueueTransition`, `physicalQueuePMF`, `physicalQueueKernel`, `physicalQueueProcessLaw`:
  one-step Markov transitions and path law on `PhysicalQueueState` requiring zero tail-positivity
  assumptions on the service distribution $q$.
- `physicalQueueStationary`, `physicalQueueStationaryPMF_bind`,
  `hasSum_physicalQueueStationary_remService`: closed-form stationary distribution on
  `PhysicalQueueState`, direct one-step invariance without conditional tail division, and exact
  marginalization over `remService` to `trueBerG11Stationary`.
- `physicalQueueSampleStep`, `physicalQueueSamplePath`, `fig2SamplePath_trace`: deterministic
  sample-path recursion reproducing the Figure 2 state trajectory.
- `mm11ContinuousMeanAoI_sub_scaled_berGeo11MeanAoIFormula`,
  `scaled_berGeo11MeanAoIFormula_lt_mm11ContinuousMeanAoI`,
  `mm11ContinuousMeanAoI_sub_scaled_lt_two_mul`, `berGeo11AoIPMF_benchmark_one_lt_two`:
  quantitative continuous-time $\mathrm{M/M/1/1}$ discretization error bounds and Section IV
  peak-PMF comparison.
-/

public section

namespace Papers.arxiv_2109_00246

open Filter Topology BigOperators
open scoped ProbabilityTheory

/-! ## Part 1: Three-Component Physical `Ber/G/1/1` State Space -/

/-- Three-component physical `Ber/G/1/1` state $(n, m, r)$ recording destination AoI `aoi` ($n$),
in-system packet age `packetAge` ($m < n$), and remaining service slots `remService` ($r$), with
idle server characterized by $m = 0 \iff r = 0$. -/
@[ext]
structure PhysicalQueueState where
  /-- Destination Age of Information $n \ge 1$. -/
  aoi : ℕ
  /-- Age $m$ of the packet currently in service ($m = 0$ when idle). -/
  packetAge : ℕ
  /-- Remaining service slots $r$ of the packet in service ($r = 0$ when idle). -/
  remService : ℕ
  /-- Invariant $m < n$. -/
  packetAge_lt_aoi : packetAge < aoi
  /-- Server idleness invariant $m = 0 \iff r = 0$. -/
  idle_iff : packetAge = 0 ↔ remService = 0
  deriving DecidableEq

/-- Projection of a three-component `PhysicalQueueState` $(n, m, r)$ onto its two-dimensional
`AgeState` $(n, m)$. -/
def PhysicalQueueState.toAgeState (s : PhysicalQueueState) : AgeState :=
  ⟨s.aoi, s.packetAge, s.packetAge_lt_aoi⟩

theorem PhysicalQueueState.toAgeState_def (s : PhysicalQueueState) :
    s.toAgeState = ⟨s.aoi, s.packetAge, s.packetAge_lt_aoi⟩ := by rfl

@[simp, grind =]
theorem PhysicalQueueState.toAgeState_aoi (s : PhysicalQueueState) :
    s.toAgeState.aoi = s.aoi := by rfl

@[simp, grind =]
theorem PhysicalQueueState.toAgeState_packetAge (s : PhysicalQueueState) :
    s.toAgeState.packetAge = s.packetAge := by rfl

theorem PhysicalQueueState.one_le_aoi (s : PhysicalQueueState) : 1 ≤ s.aoi := by
  have h := s.packetAge_lt_aoi; omega

/-- Total service time $m + r$ of the packet currently in service ($0$ when idle). -/
def PhysicalQueueState.totalService (s : PhysicalQueueState) : ℕ :=
  s.packetAge + s.remService

theorem PhysicalQueueState.totalService_def (s : PhysicalQueueState) :
    s.totalService = s.packetAge + s.remService := by rfl

/-- Coordinate embedding of `PhysicalQueueState` into $\mathbb{N} \times \mathbb{N} \times
\mathbb{N}$. -/
def PhysicalQueueState.toProd3 (s : PhysicalQueueState) : ℕ × ℕ × ℕ :=
  (s.aoi, s.packetAge, s.remService)

theorem PhysicalQueueState.toProd3_def (s : PhysicalQueueState) :
    s.toProd3 = (s.aoi, s.packetAge, s.remService) := by rfl

theorem PhysicalQueueState.toProd3_injective : Function.Injective PhysicalQueueState.toProd3 := by
  intro s₁ s₂ h
  exact PhysicalQueueState.ext (congrArg Prod.fst h)
    (congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) h) (congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.2) h)

instance instCountablePhysicalQueueState : Countable PhysicalQueueState :=
  PhysicalQueueState.toProd3_injective.countable

/-- Discrete measurable space structure on `PhysicalQueueState`. -/
instance instMeasurableSpacePhysicalQueueState : MeasurableSpace PhysicalQueueState := ⊤

instance instDiscreteMeasurableSpacePhysicalQueueState :
    DiscreteMeasurableSpace PhysicalQueueState := ⟨fun _ ↦ trivial⟩

/-! ## Part 2: Physical Queue Transition Kernel and Markov Process Law -/

/-- One-step transition probability $P^{\mathrm{3D}}_{s, t}$ on `PhysicalQueueState` with
Bernoulli arrival probability $p$ and service-time PMF $q$. -/
noncomputable def physicalQueueTransition (p : ℝ) (q : ℕ → ℝ) (s t : PhysicalQueueState) : ℝ :=
  if s.packetAge = 0 then
    if t.aoi = s.aoi + 1 ∧ t.packetAge = 0 ∧ t.remService = 0 then 1 - p
    else if t.aoi = 1 ∧ t.packetAge = 0 ∧ t.remService = 0 then p * q 1
    else if t.aoi = s.aoi + 1 ∧ t.packetAge = 1 ∧ 1 ≤ t.remService then p * q (1 + t.remService)
    else 0
  else
    if s.remService = 1 then
      if t.aoi = s.packetAge + 1 ∧ t.packetAge = 0 ∧ t.remService = 0 then 1 else 0
    else
      if t.aoi = s.aoi + 1 ∧ t.packetAge = s.packetAge + 1 ∧
          t.remService = s.remService - 1 then 1
      else 0

theorem physicalQueueTransition_def (p : ℝ) (q : ℕ → ℝ) (s t : PhysicalQueueState) :
    physicalQueueTransition p q s t =
      if s.packetAge = 0 then
        if t.aoi = s.aoi + 1 ∧ t.packetAge = 0 ∧ t.remService = 0 then 1 - p
        else if t.aoi = 1 ∧ t.packetAge = 0 ∧ t.remService = 0 then p * q 1
        else if t.aoi = s.aoi + 1 ∧ t.packetAge = 1 ∧ 1 ≤ t.remService then
          p * q (1 + t.remService)
        else 0
      else
        if s.remService = 1 then
          if t.aoi = s.packetAge + 1 ∧ t.packetAge = 0 ∧ t.remService = 0 then 1 else 0
        else
          if t.aoi = s.aoi + 1 ∧ t.packetAge = s.packetAge + 1 ∧
              t.remService = s.remService - 1 then 1
          else 0 := by rfl

/-- Idle-server no-arrival transition $(n, 0, 0) \to (n + 1, 0, 0)$ with probability $1 - p$. -/
@[simp, grind =]
theorem physicalQueueTransition_idle_idle (p : ℝ) (q : ℕ → ℝ) (s : PhysicalQueueState)
    (hs : s.packetAge = 0) :
    physicalQueueTransition p q s ⟨s.aoi + 1, 0, 0, Nat.zero_lt_succ s.aoi, Iff.rfl⟩ = 1 - p := by
  simp [physicalQueueTransition_def, hs]

/-- Idle-server single-slot service transition $(n, 0, 0) \to (1, 0, 0)$ with probability $p q_1$.
-/
@[simp, grind =]
theorem physicalQueueTransition_idle_one_zero (p : ℝ) (q : ℕ → ℝ) (s : PhysicalQueueState)
    (hs : s.packetAge = 0) :
    physicalQueueTransition p q s ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩ = p * q 1 := by
  have h1 := s.one_le_aoi; simp [physicalQueueTransition_def, hs, show s.aoi ≠ 0 by omega]

/-- Idle-server multi-slot arrival transition $(n, 0, 0) \to (n + 1, 1, r)$ ($r \ge 1$) with
probability $p q_{1 + r}$. -/
@[simp, grind =]
theorem physicalQueueTransition_idle_busy (p : ℝ) (q : ℕ → ℝ) (s : PhysicalQueueState)
    (hs : s.packetAge = 0) {r : ℕ} (hr : 1 ≤ r) :
    physicalQueueTransition p q s
      ⟨s.aoi + 1, 1, r, by have := s.one_le_aoi; omega, by omega⟩ = p * q (1 + r) := by
  simp [physicalQueueTransition_def, hs, hr]

/-- Busy-server service completion $(n, m, 1) \to (m + 1, 0, 0)$ with probability $1$. -/
@[simp, grind =]
theorem physicalQueueTransition_busy_comp (p : ℝ) (q : ℕ → ℝ) (s : PhysicalQueueState)
    (hs : s.packetAge ≠ 0) (hr : s.remService = 1) :
    physicalQueueTransition p q s ⟨s.packetAge + 1, 0, 0, Nat.zero_lt_succ s.packetAge, Iff.rfl⟩ =
      1 := by
  simp [physicalQueueTransition_def, hs, hr]

/-- Busy-server service continuation $(n, m, r) \to (n + 1, m + 1, r - 1)$ ($r \ge 2$) with
probability $1$. -/
@[simp, grind =]
theorem physicalQueueTransition_busy_cont (p : ℝ) (q : ℕ → ℝ) (s : PhysicalQueueState)
    (hs : s.packetAge ≠ 0) (hr : 2 ≤ s.remService) :
    physicalQueueTransition p q s
      ⟨s.aoi + 1, s.packetAge + 1, s.remService - 1,
        by have := s.packetAge_lt_aoi; omega, by omega⟩ = 1 := by
  simp [physicalQueueTransition_def, hs, show s.remService ≠ 1 by omega]

theorem physicalQueueTransition_nonneg {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (s t : PhysicalQueueState) :
    0 ≤ physicalQueueTransition p q s t := by
  rw [physicalQueueTransition_def]
  split_ifs
  · linarith
  · exact mul_nonneg hp0 (hq 1 le_rfl)
  · exact mul_nonneg hp0 (hq (1 + t.remService) (by omega))
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl

/-- Outgoing transition probabilities from any `PhysicalQueueState` sum to $1$ for every
service-time PMF $q$ without any tail-positivity assumption. -/
theorem hasSum_physicalQueueTransition {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (s : PhysicalQueueState) :
    HasSum (physicalQueueTransition p q s) 1 := by
  by_cases hs0 : s.packetAge = 0
  · let t₀ : PhysicalQueueState := ⟨s.aoi + 1, 0, 0, Nat.zero_lt_succ s.aoi, Iff.rfl⟩
    let t₁ : PhysicalQueueState := ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩
    let ι : ℕ → PhysicalQueueState :=
      fun k ↦ ⟨s.aoi + 1, 1, k + 1, by have := s.one_le_aoi; omega, by omega⟩
    have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ by
      have : k₁ + 1 = k₂ + 1 := congrArg PhysicalQueueState.remService h; omega
    let f₀ : PhysicalQueueState → ℝ := fun t ↦ if t = t₀ then 1 - p else 0
    let f₁ : PhysicalQueueState → ℝ := fun t ↦ if t = t₁ then p * q 1 else 0
    let f₂ : PhysicalQueueState → ℝ := fun t ↦
      if t.aoi = s.aoi + 1 ∧ t.packetAge = 1 ∧ 1 ≤ t.remService then
        p * q (1 + t.remService)
      else 0
    have hsplit : physicalQueueTransition p q s = fun t ↦ f₀ t + f₁ t + f₂ t := by
      ext t; have h1 := s.one_le_aoi; dsimp [f₀, f₁, f₂]
      rw [physicalQueueTransition_def]; simp only [hs0, ↓reduceIte]
      by_cases ht₀ : t = t₀
      · subst ht₀; simp [t₀, t₁, show s.aoi ≠ 0 by omega]
      · have hnot₀ : ¬(t.aoi = s.aoi + 1 ∧ t.packetAge = 0 ∧ t.remService = 0) := by
          rintro ⟨ha, hp, hr⟩; exact ht₀ (PhysicalQueueState.ext ha hp hr)
        simp only [ht₀, hnot₀, ↓reduceIte, zero_add]
        by_cases ht₁ : t = t₁
        · subst ht₁; simp [t₁]
        · have hnot₁ : ¬(t.aoi = 1 ∧ t.packetAge = 0 ∧ t.remService = 0) := by
            rintro ⟨ha, hp, hr⟩; exact ht₁ (PhysicalQueueState.ext ha hp hr)
          simp [ht₁, hnot₁]
    have hq_succ : HasSum (fun k : ℕ ↦ q (k + 1)) 1 :=
      hq1 ▸ ((summable_nat_add_iff 1).mpr hq_sum).hasSum
    have hq_tail : HasSum (fun k : ℕ ↦ q (k + 2)) (1 - q 1) := by
      rw [← hasSum_nat_add_iff' 1] at hq_succ
      simpa only [Finset.sum_range_one, Nat.zero_add] using hq_succ
    have hf₂ : HasSum f₂ (p * (1 - q 1)) := by
      rw [← hι_inj.hasSum_iff]
      · have hcomp : (f₂ ∘ ι) = fun k : ℕ ↦ p * q (k + 2) := by
          ext k; dsimp [f₂, ι]; simp only [Nat.le_add_left, and_self, ↓reduceIte]; congr 2; omega
        rw [hcomp]; exact hq_tail.mul_left p
      · intro t hmem; dsimp [f₂]
        have hnot : ¬(t.aoi = s.aoi + 1 ∧ t.packetAge = 1 ∧ 1 ≤ t.remService) := by
          rintro ⟨ha, hp, hr⟩
          exact hmem ⟨t.remService - 1, PhysicalQueueState.ext (by dsimp [ι]; omega)
            (by dsimp [ι]; omega) (by dsimp [ι]; omega)⟩
        simp [hnot]
    have hval : (1 - p) + p * q 1 + p * (1 - q 1) = 1 := by ring
    rw [hsplit, ← hval]; exact ((hasSum_ite_eq t₀ (1 - p)).add (hasSum_ite_eq t₁ (p * q 1))).add hf₂
  · by_cases hr1 : s.remService = 1
    · let t₀ : PhysicalQueueState := ⟨s.packetAge + 1, 0, 0, Nat.zero_lt_succ s.packetAge, Iff.rfl⟩
      have heq : physicalQueueTransition p q s = fun t ↦ if t = t₀ then 1 else 0 := by
        ext t; rw [physicalQueueTransition_def]; simp only [hs0, hr1, ↓reduceIte]
        by_cases ht : t = t₀
        · subst ht; simp [t₀]
        · have hnot : ¬(t.aoi = s.packetAge + 1 ∧ t.packetAge = 0 ∧ t.remService = 0) := by
            rintro ⟨ha, hp, hr⟩; exact ht (PhysicalQueueState.ext ha hp hr)
          simp [ht, hnot]
      rw [heq]; exact hasSum_ite_eq t₀ 1
    · have hr2 : 2 ≤ s.remService := by
        have hr0 : s.remService ≠ 0 := fun h ↦ hs0 (s.idle_iff.mpr h)
        omega
      let t₀ : PhysicalQueueState :=
        ⟨s.aoi + 1, s.packetAge + 1, s.remService - 1,
          by have := s.packetAge_lt_aoi; omega, by omega⟩
      have heq : physicalQueueTransition p q s = fun t ↦ if t = t₀ then 1 else 0 := by
        ext t; rw [physicalQueueTransition_def]; simp only [hs0, hr1, ↓reduceIte]
        by_cases ht : t = t₀
        · subst ht; simp [t₀]
        · have hnot : ¬(t.aoi = s.aoi + 1 ∧ t.packetAge = s.packetAge + 1 ∧
              t.remService = s.remService - 1) := by
            rintro ⟨ha, hp, hr⟩; exact ht (PhysicalQueueState.ext ha hp hr)
          simp [ht, hnot]
      rw [heq]; exact hasSum_ite_eq t₀ 1

section PhysicalQueueKernel

variable (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)

/-- One-step transition `PMF` on `PhysicalQueueState` (zero tail-positivity assumptions). -/
noncomputable def physicalQueuePMF (s : PhysicalQueueState) : PMF PhysicalQueueState :=
  pmfOfReal (physicalQueueTransition p q s)
    (physicalQueueTransition_nonneg hp0 hp1 hq_nonneg s)
    (hasSum_physicalQueueTransition hq_sum hq1 s)

@[simp, grind =]
theorem physicalQueuePMF_apply (s t : PhysicalQueueState) :
    physicalQueuePMF p q hp0 hp1 hq_nonneg hq_sum hq1 s t =
      ENNReal.ofReal (physicalQueueTransition p q s t) :=
  pmfOfReal_apply _ _ _ t

/-- Markov transition kernel on `PhysicalQueueState` via `ProbabilityTheory.Kernel.ofPMF`. -/
noncomputable def physicalQueueKernel :
    ProbabilityTheory.Kernel PhysicalQueueState PhysicalQueueState :=
  ProbabilityTheory.Kernel.ofPMF (physicalQueuePMF p q hp0 hp1 hq_nonneg hq_sum hq1)

theorem physicalQueueKernel_def :
    physicalQueueKernel p q hp0 hp1 hq_nonneg hq_sum hq1 =
      ProbabilityTheory.Kernel.ofPMF (physicalQueuePMF p q hp0 hp1 hq_nonneg hq_sum hq1) := by rfl

instance instIsMarkovKernelPhysicalQueueKernel :
    ProbabilityTheory.IsMarkovKernel (physicalQueueKernel p q hp0 hp1 hq_nonneg hq_sum hq1) := by
  rw [physicalQueueKernel_def]; infer_instance

/-- Path law of the three-component physical discrete-time `Ber/G/1/1` Markov process. -/
noncomputable def physicalQueueProcessLaw (ν : MeasureTheory.Measure PhysicalQueueState) :
    MeasureTheory.Measure (ℕ → PhysicalQueueState) :=
  TauCeti.Probability.markovChainLaw ν (physicalQueueKernel p q hp0 hp1 hq_nonneg hq_sum hq1)

theorem physicalQueueProcessLaw_def (ν : MeasureTheory.Measure PhysicalQueueState) :
    physicalQueueProcessLaw p q hp0 hp1 hq_nonneg hq_sum hq1 ν =
      TauCeti.Probability.markovChainLaw ν
        (physicalQueueKernel p q hp0 hp1 hq_nonneg hq_sum hq1) := by rfl

end PhysicalQueueKernel

/-! ## Part 3: Three-Component Stationary Distribution and Marginalization -/

/-- Closed-form stationary distribution $\pi^{\mathrm{3D}}_{(n, m, r)}$ on `PhysicalQueueState`.
-/
noncomputable def physicalQueueStationary (p : ℝ) (q : ℕ → ℝ) (s : PhysicalQueueState) : ℝ :=
  if s.packetAge = 0 then (p * trueBerG11Conv p q s.aoi) / trueBerG11NormDenom p q
  else
    (p ^ 2 * trueBerG11Conv p q (s.aoi - s.packetAge) * q (s.packetAge + s.remService)) /
      trueBerG11NormDenom p q

theorem physicalQueueStationary_def (p : ℝ) (q : ℕ → ℝ) (s : PhysicalQueueState) :
    physicalQueueStationary p q s =
      if s.packetAge = 0 then (p * trueBerG11Conv p q s.aoi) / trueBerG11NormDenom p q
      else
        (p ^ 2 * trueBerG11Conv p q (s.aoi - s.packetAge) * q (s.packetAge + s.remService)) /
          trueBerG11NormDenom p q := by rfl

@[simp, grind =]
theorem physicalQueueStationary_of_packetAge_eq_zero (p : ℝ) (q : ℕ → ℝ) (s : PhysicalQueueState)
    (hs : s.packetAge = 0) :
    physicalQueueStationary p q s = (p * trueBerG11Conv p q s.aoi) / trueBerG11NormDenom p q := by
  simp [physicalQueueStationary_def, hs]

@[simp, grind =]
theorem physicalQueueStationary_of_packetAge_ne_zero (p : ℝ) (q : ℕ → ℝ) (s : PhysicalQueueState)
    (hs : s.packetAge ≠ 0) :
    physicalQueueStationary p q s =
      (p ^ 2 * trueBerG11Conv p q (s.aoi - s.packetAge) * q (s.packetAge + s.remService)) /
        trueBerG11NormDenom p q := by
  simp [physicalQueueStationary_def, hs]

theorem physicalQueueStationary_nonneg {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (s : PhysicalQueueState) :
    0 ≤ physicalQueueStationary p q s := by
  have hD := trueBerG11NormDenom_pos hp0 hq_nonneg
  rw [physicalQueueStationary_def]; split_ifs
  · exact div_nonneg (mul_nonneg hp0 (trueBerG11Conv_nonneg hp1 hq_nonneg s.aoi)) (le_of_lt hD)
  · exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg p)
      (trueBerG11Conv_nonneg hp1 hq_nonneg (s.aoi - s.packetAge)))
      (hq_nonneg (s.packetAge + s.remService) (by omega))) (le_of_lt hD)

/-- Summing `physicalQueueStationary p q` over the `remService` fiber above `x : AgeState`
recovers `trueBerG11Stationary p q x.aoi x.packetAge`. -/
theorem hasSum_physicalQueueStationary_remService {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (x : AgeState) :
    HasSum (fun s : {s : PhysicalQueueState // s.toAgeState = x} ↦
      physicalQueueStationary p q s.1) (trueBerG11Stationary p q x.aoi x.packetAge) := by
  by_cases hx0 : x.packetAge = 0
  · let s₀ : {s : PhysicalQueueState // s.toAgeState = x} :=
      ⟨⟨x.aoi, 0, 0, hx0 ▸ x.packetAge_lt_aoi, Iff.rfl⟩, AgeState.ext rfl hx0.symm⟩
    have huniq : ∀ s : {s : PhysicalQueueState // s.toAgeState = x}, s ≠ s₀ →
        physicalQueueStationary p q s.1 = 0 := by
      intro s hne; exfalso; apply hne; apply Subtype.ext; apply PhysicalQueueState.ext
      · exact congrArg AgeState.aoi s.2
      · exact (congrArg AgeState.packetAge s.2).trans hx0
      · exact s.1.idle_iff.mp ((congrArg AgeState.packetAge s.2).trans hx0)
    have hval : physicalQueueStationary p q s₀.1 = trueBerG11Stationary p q x.aoi x.packetAge := by
      rw [physicalQueueStationary_of_packetAge_eq_zero p q s₀.1 rfl, hx0,
        trueBerG11Stationary_zero_of_one_le p q x.one_le_aoi]
    rw [← hval]; exact hasSum_single s₀ huniq
  · let ι : ℕ → {s : PhysicalQueueState // s.toAgeState = x} :=
      fun k ↦ ⟨⟨x.aoi, x.packetAge, k + 1, x.packetAge_lt_aoi, by omega⟩, rfl⟩
    have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ by
      have : k₁ + 1 = k₂ + 1 := congrArg (fun s ↦ s.1.remService) h; omega
    have hι_surj : Function.Surjective ι := by
      intro ⟨s, hs⟩
      have ha : s.aoi = x.aoi := congrArg AgeState.aoi hs
      have hp : s.packetAge = x.packetAge := congrArg AgeState.packetAge hs
      have hr0 : s.remService ≠ 0 := fun h ↦ hx0 (hp ▸ s.idle_iff.mpr h)
      refine ⟨s.remService - 1, Subtype.ext ?_⟩
      apply PhysicalQueueState.ext <;> dsimp [ι] <;> omega
    rw [← (Equiv.ofBijective ι ⟨hι_inj, hι_surj⟩).hasSum_iff]
    have htail : HasSum (fun k : ℕ ↦ q (x.packetAge + 1 + k)) (serviceTail q x.packetAge) := by
      have hsh : (fun k : ℕ ↦ q (x.packetAge + 1 + k)) = fun k : ℕ ↦ q (k + (x.packetAge + 1)) :=
        funext fun _ ↦ by ring_nf
      rw [hsh, serviceTail_def]
      have hsum' : Summable (fun k : ℕ ↦ q (k + (x.packetAge + 1))) :=
        (summable_nat_add_iff (x.packetAge + 1)).mpr hq_sum
      have htsum : (∑' k : ℕ, q (k + (x.packetAge + 1))) = ∑' k : ℕ, q (x.packetAge + 1 + k) :=
        tsum_congr fun _ ↦ by ring_nf
      rw [← htsum]; exact hsum'.hasSum
    have hmul := htail.mul_left
      ((p ^ 2 * trueBerG11Conv p q (x.aoi - x.packetAge)) / trueBerG11NormDenom p q)
    have hfun : ((fun s : {s : PhysicalQueueState // s.toAgeState = x} ↦
          physicalQueueStationary p q s.1) ∘ Equiv.ofBijective ι ⟨hι_inj, hι_surj⟩) =
        fun k : ℕ ↦ ((p ^ 2 * trueBerG11Conv p q (x.aoi - x.packetAge)) /
          trueBerG11NormDenom p q) * q (x.packetAge + 1 + k) := by
      ext k; dsimp [Equiv.ofBijective, ι]
      rw [physicalQueueStationary_of_packetAge_ne_zero p q _ hx0,
        show x.packetAge + (k + 1) = x.packetAge + 1 + k by omega]; ring
    rw [hfun, trueBerG11Stationary_of_pos_of_lt p q (Nat.pos_of_ne_zero hx0) x.packetAge_lt_aoi]
    have hval : ((p ^ 2 * trueBerG11Conv p q (x.aoi - x.packetAge)) / trueBerG11NormDenom p q) *
        serviceTail q x.packetAge =
        (p ^ 2 * trueBerG11Conv p q (x.aoi - x.packetAge) * serviceTail q x.packetAge) /
          trueBerG11NormDenom p q := by ring
    rwa [hval] at hmul

/-- Marginalization identity over `remService`:
$\sum_{s : s.\mathrm{toAgeState} = x} \pi^{\mathrm{3D}}_s = \pi^{\mathrm{phys}}_{x}$. -/
theorem tsum_physicalQueueStationary_remService {p : ℝ} {q : ℕ → ℝ} (hq_sum : Summable q)
    (x : AgeState) :
    (∑' s : {s : PhysicalQueueState // s.toAgeState = x}, physicalQueueStationary p q s.1) =
      trueBerG11Stationary p q x.aoi x.packetAge :=
  (hasSum_physicalQueueStationary_remService hq_sum x).tsum_eq

/-- Total probability normalization of `physicalQueueStationary p q` over `PhysicalQueueState`. -/
theorem physicalQueueStationary_hasSum_one {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    HasSum (physicalQueueStationary p q) 1 := by
  have hbase := hasSum_trueBerG11Stationary_ageState hp0 hp1 hq_nonneg hq_sum hq1 htail_sum
  have hfib : ∀ x : AgeState, HasSum (fun s : {s : PhysicalQueueState // s.toAgeState = x} ↦
      physicalQueueStationary p q s.1) (trueBerG11Stationary p q x.aoi x.packetAge) :=
    hasSum_physicalQueueStationary_remService hq_sum
  have htsum_eq :
      (fun x : AgeState ↦ ∑' s : {s : PhysicalQueueState // s.toAgeState = x},
        physicalQueueStationary p q s.1) =
      fun x : AgeState ↦ trueBerG11Stationary p q x.aoi x.packetAge :=
    funext fun x ↦ (hfib x).tsum_eq
  let φ : (Σ x : AgeState, {s : PhysicalQueueState // s.toAgeState = x}) → PhysicalQueueState :=
    fun y ↦ y.2.1
  have hφ_inj : Function.Injective φ := by
    intro ⟨x₁, s₁, hs₁⟩ ⟨x₂, s₂, hs₂⟩ h
    dsimp [φ] at h; subst h; cases hs₁; cases hs₂; rfl
  have hφ_surj : Function.Surjective φ := fun s ↦ ⟨⟨s.toAgeState, s, rfl⟩, rfl⟩
  let g : (Σ x : AgeState, {s : PhysicalQueueState // s.toAgeState = x}) → ℝ :=
    fun y ↦ physicalQueueStationary p q (φ y)
  have hg_sum : Summable g := (summable_sigma_of_nonneg (fun y ↦
    physicalQueueStationary_nonneg (le_of_lt hp0) hp1 hq_nonneg (φ y))).mpr
      ⟨fun x ↦ (hfib x).summable, by rw [htsum_eq]; exact hbase.summable⟩
  have hg_has : HasSum g 1 := by
    have hsig := hg_sum.hasSum.sigma hfib; rw [hbase.unique hsig]; exact hg_sum.hasSum
  exact (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).hasSum_iff.mp hg_has

private theorem hasSum_physicalQueueStationary_mul_one_zero {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    {t : PhysicalQueueState} (ht0 : t.packetAge = 0) (ha1 : t.aoi = 1) :
    HasSum (fun s : PhysicalQueueState ↦
      physicalQueueStationary p q s * physicalQueueTransition p q s t)
      (physicalQueueStationary p q t) := by
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have htr0 : t.remService = 0 := t.idle_iff.mp ht0
  let ι : ℕ → PhysicalQueueState := fun k ↦ ⟨k + 1, 0, 0, Nat.zero_lt_succ k, Iff.rfl⟩
  have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ by
    have : k₁ + 1 = k₂ + 1 := congrArg PhysicalQueueState.aoi h; omega
  rw [← hι_inj.hasSum_iff]
  · have hcomp : ((fun s : PhysicalQueueState ↦
        physicalQueueStationary p q s * physicalQueueTransition p q s t) ∘ ι) =
        fun k : ℕ ↦ ((p * (p * q 1)) / trueBerG11NormDenom p q) *
          trueBerG11Conv p q (k + 1) := by
      ext k; dsimp [ι]
      have ht_eq : t = ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩ := PhysicalQueueState.ext ha1 ht0 htr0
      rw [ht_eq, physicalQueueStationary_of_packetAge_eq_zero p q _ rfl,
        physicalQueueTransition_idle_one_zero p q _ rfl]; ring
    have hmul := (hasSum_trueBerG11Conv hp0 hp1 hq_sum hq1).mul_left
      ((p * (p * q 1)) / trueBerG11NormDenom p q)
    rw [hcomp, physicalQueueStationary_of_packetAge_eq_zero p q t ht0, ha1, trueBerG11Conv_one]
    have hval : ((p * (p * q 1)) / trueBerG11NormDenom p q) * (1 / p) =
        (p * q 1) / trueBerG11NormDenom p q := by field_simp
    rwa [hval] at hmul
  · intro s hmem; by_cases hs0 : s.packetAge = 0
    · exfalso; refine hmem ⟨s.aoi - 1, PhysicalQueueState.ext ?_ hs0.symm
        (s.idle_iff.mp hs0).symm⟩
      have := s.one_le_aoi; dsimp [ι]; omega
    · have htr : physicalQueueTransition p q s t = 0 := by
        rw [physicalQueueTransition_def]; simp [hs0, ht0, ha1]
      simp [htr]

private theorem hasSum_physicalQueueStationary_mul_zero {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    {t : PhysicalQueueState} (ht0 : t.packetAge = 0) (ha2 : 2 ≤ t.aoi) :
    HasSum (fun s : PhysicalQueueState ↦
      physicalQueueStationary p q s * physicalQueueTransition p q s t)
      (physicalQueueStationary p q t) := by
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have htr0 : t.remService = 0 := t.idle_iff.mp ht0
  let s₀ : PhysicalQueueState := ⟨t.aoi - 1, 0, 0, by omega, Iff.rfl⟩
  let ι : ℕ → PhysicalQueueState := fun k ↦ ⟨t.aoi + k, t.aoi - 1, 1, by omega, by omega⟩
  have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ by
    have : t.aoi + k₁ = t.aoi + k₂ := congrArg PhysicalQueueState.aoi h; omega
  let f₁ : PhysicalQueueState → ℝ := fun s ↦
    if s = s₀ then ((p * trueBerG11Conv p q (t.aoi - 1)) / trueBerG11NormDenom p q) * (1 - p)
    else 0
  let f₂ : PhysicalQueueState → ℝ := fun s ↦
    if s.packetAge = t.aoi - 1 ∧ s.remService = 1 then physicalQueueStationary p q s else 0
  have hsplit : (fun s : PhysicalQueueState ↦
      physicalQueueStationary p q s * physicalQueueTransition p q s t) =
      fun s ↦ f₁ s + f₂ s := by
    ext s; dsimp [f₁, f₂]
    by_cases hs0 : s.packetAge = 0
    · simp only [show ¬(s.packetAge = t.aoi - 1 ∧ s.remService = 1) by omega, ↓reduceIte, add_zero]
      by_cases hseq : s = s₀
      · subst hseq; simp only [↓reduceIte]
        have ht_eq : t = ⟨s₀.aoi + 1, 0, 0, Nat.zero_lt_succ _, Iff.rfl⟩ :=
          PhysicalQueueState.ext (by dsimp [s₀]; omega) ht0 htr0
        conv_lhs => rw [ht_eq, physicalQueueStationary_of_packetAge_eq_zero p q s₀ rfl,
          physicalQueueTransition_idle_idle p q s₀ rfl]
      · have ha_ne : s.aoi ≠ t.aoi - 1 := fun h ↦
          hseq (PhysicalQueueState.ext h hs0 (s.idle_iff.mp hs0))
        have htr : physicalQueueTransition p q s t = 0 := by
          rw [physicalQueueTransition_def]; simp [hs0, ht0, show t.aoi ≠ s.aoi + 1 by omega,
            show t.aoi ≠ 1 by omega]
        simp [hseq, htr]
    · have hne₀ : s ≠ s₀ := fun h ↦ hs0 (congrArg PhysicalQueueState.packetAge h)
      simp only [hne₀, ↓reduceIte, zero_add]
      by_cases hmatch : s.packetAge = t.aoi - 1 ∧ s.remService = 1
      · rcases hmatch with ⟨hpa, hrs⟩
        simp only [hpa, hrs, and_self, ↓reduceIte]
        have haoi : t.aoi = s.packetAge + 1 := by omega
        have ht_eq : t = ⟨s.packetAge + 1, 0, 0, Nat.zero_lt_succ _, Iff.rfl⟩ :=
          PhysicalQueueState.ext haoi ht0 htr0
        conv_lhs => rw [ht_eq, physicalQueueTransition_busy_comp p q s hs0 hrs, mul_one]
      · have htr : physicalQueueTransition p q s t = 0 := by
          rw [physicalQueueTransition_def]; simp only [hs0, ht0, ↓reduceIte]
          by_cases hr1 : s.remService = 1
          · simp only [hr1, ↓reduceIte, ite_eq_right_iff]
            intro haoi; exact False.elim (hmatch ⟨by omega, hr1⟩)
          · simp [hr1]
        simp [hmatch, htr]
  have hf₂ : HasSum f₂ ((p * q t.aoi) / trueBerG11NormDenom p q) := by
    rw [← hι_inj.hasSum_iff]
    · have hcomp : (f₂ ∘ ι) = fun k : ℕ ↦
          ((p ^ 2 * q t.aoi) / trueBerG11NormDenom p q) * trueBerG11Conv p q (k + 1) := by
        ext k; dsimp [f₂, ι]; simp only [and_self, ↓reduceIte]
        rw [physicalQueueStationary_of_packetAge_ne_zero p q _ (by dsimp [ι]; omega),
          show t.aoi + k - (t.aoi - 1) = k + 1 by omega,
          show t.aoi - 1 + 1 = t.aoi by omega]; ring
      have hmul := (hasSum_trueBerG11Conv hp0 hp1 hq_sum hq1).mul_left
        ((p ^ 2 * q t.aoi) / trueBerG11NormDenom p q)
      rw [hcomp]
      have hval : ((p ^ 2 * q t.aoi) / trueBerG11NormDenom p q) * (1 / p) =
          (p * q t.aoi) / trueBerG11NormDenom p q := by field_simp
      rwa [hval] at hmul
    · intro s hmem; dsimp [f₂]
      have hnot : ¬(s.packetAge = t.aoi - 1 ∧ s.remService = 1) := by
        rintro ⟨hp, hr⟩; have ha := s.packetAge_lt_aoi
        exact hmem ⟨s.aoi - t.aoi, PhysicalQueueState.ext (by dsimp [ι]; omega)
          (by dsimp [ι]; omega) (by dsimp [ι]; omega)⟩
      simp [hnot]
  have hrec : trueBerG11Conv p q t.aoi =
      (1 - p) * trueBerG11Conv p q (t.aoi - 1) + q t.aoi := by
    have h := trueBerG11Conv_succ p q (t.aoi - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t.aoi)] at h
  have hval : ((p * trueBerG11Conv p q (t.aoi - 1)) / trueBerG11NormDenom p q) * (1 - p) +
      (p * q t.aoi) / trueBerG11NormDenom p q = physicalQueueStationary p q t := by
    rw [physicalQueueStationary_of_packetAge_eq_zero p q t ht0, hrec]; ring
  rw [hsplit, ← hval]; exact (hasSum_ite_eq s₀ _).add hf₂

private theorem hasSum_physicalQueueStationary_mul_one {p : ℝ} {q : ℕ → ℝ}
    {t : PhysicalQueueState} (ht1 : t.packetAge = 1) :
    HasSum (fun s : PhysicalQueueState ↦
      physicalQueueStationary p q s * physicalQueueTransition p q s t)
      (physicalQueueStationary p q t) := by
  have htr1 : 1 ≤ t.remService := by
    have hr0 : t.remService ≠ 0 := fun h ↦ by have := t.idle_iff.mpr h; omega
    omega
  have ha2 : 2 ≤ t.aoi := by have := t.packetAge_lt_aoi; omega
  let s₀ : PhysicalQueueState := ⟨t.aoi - 1, 0, 0, by omega, Iff.rfl⟩
  have huniq : ∀ s : PhysicalQueueState, s ≠ s₀ →
      physicalQueueStationary p q s * physicalQueueTransition p q s t = 0 := by
    intro s hne; have htr : physicalQueueTransition p q s t = 0 := by
      rw [physicalQueueTransition_def]; by_cases hs0 : s.packetAge = 0
      · have ha_ne : s.aoi ≠ t.aoi - 1 := fun h ↦
          hne (PhysicalQueueState.ext h hs0 (s.idle_iff.mp hs0))
        simp [hs0, ht1, show t.aoi ≠ s.aoi + 1 by omega]
      · simp [hs0, ht1]
    rw [htr, mul_zero]
  have hval : physicalQueueStationary p q s₀ * physicalQueueTransition p q s₀ t =
      physicalQueueStationary p q t := by
    have ht_eq : t = ⟨s₀.aoi + 1, 1, t.remService, by dsimp [s₀]; omega, by omega⟩ :=
      PhysicalQueueState.ext (by dsimp [s₀]; omega) ht1 rfl
    rw [ht_eq, physicalQueueStationary_of_packetAge_eq_zero p q s₀ rfl,
      physicalQueueTransition_idle_busy p q s₀ rfl htr1,
      physicalQueueStationary_of_packetAge_ne_zero p q _ one_ne_zero]
    dsimp [s₀]; ring
  rw [← hval]; exact hasSum_single s₀ huniq

private theorem hasSum_physicalQueueStationary_mul_succ_succ {p : ℝ} {q : ℕ → ℝ}
    {t : PhysicalQueueState} (ht2 : 2 ≤ t.packetAge) :
    HasSum (fun s : PhysicalQueueState ↦
      physicalQueueStationary p q s * physicalQueueTransition p q s t)
      (physicalQueueStationary p q t) := by
  have htr1 : 1 ≤ t.remService := by
    have hr0 : t.remService ≠ 0 := fun h ↦ by have := t.idle_iff.mpr h; omega
    omega
  have hlt := t.packetAge_lt_aoi
  let s₀ : PhysicalQueueState :=
    ⟨t.aoi - 1, t.packetAge - 1, t.remService + 1, by omega, by omega⟩
  have huniq : ∀ s : PhysicalQueueState, s ≠ s₀ →
      physicalQueueStationary p q s * physicalQueueTransition p q s t = 0 := by
    intro s hne; have htr : physicalQueueTransition p q s t = 0 := by
      rw [physicalQueueTransition_def]; by_cases hs0 : s.packetAge = 0
      · simp [hs0, show t.packetAge ≠ 0 by omega, show t.packetAge ≠ 1 by omega]
      · simp only [hs0, ↓reduceIte]
        by_cases hr1 : s.remService = 1
        · simp [hr1, show t.packetAge ≠ 0 by omega]
        · simp only [hr1, ↓reduceIte]
          split_ifs with hmatch
          · exfalso; rcases hmatch with ⟨ha, hp, hr⟩
            apply hne; apply PhysicalQueueState.ext <;> dsimp [s₀] <;> omega
          · rfl
    rw [htr, mul_zero]
  have hval : physicalQueueStationary p q s₀ * physicalQueueTransition p q s₀ t =
      physicalQueueStationary p q t := by
    have ht_eq : t = ⟨s₀.aoi + 1, s₀.packetAge + 1, s₀.remService - 1,
        by dsimp [s₀]; omega, by dsimp [s₀]; omega⟩ :=
      PhysicalQueueState.ext (by dsimp [s₀]; omega) (by dsimp [s₀]; omega) rfl
    rw [ht_eq,
      physicalQueueTransition_busy_cont p q s₀ (by dsimp [s₀]; omega) (by dsimp [s₀]; omega),
      mul_one, physicalQueueStationary_of_packetAge_ne_zero p q s₀ (by dsimp [s₀]; omega),
      physicalQueueStationary_of_packetAge_ne_zero p q _ (by dsimp [s₀]; omega)]
    dsimp [s₀]; congr 1; congr 1
    · congr 2; omega
    · congr 1; omega
  rw [← hval]; exact hasSum_single s₀ huniq

private theorem hasSum_physicalQueueStationary_mul_transition {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hq_sum : Summable q) (hq1 : (∑' k : ℕ, q (k + 1)) = 1)
    (t : PhysicalQueueState) :
    HasSum (fun s : PhysicalQueueState ↦
      physicalQueueStationary p q s * physicalQueueTransition p q s t)
      (physicalQueueStationary p q t) := by
  rcases (by omega : t.packetAge = 0 ∨ t.packetAge = 1 ∨ 2 ≤ t.packetAge) with ht0 | ht1 | ht2
  · rcases eq_or_lt_of_le t.one_le_aoi with ha1 | ha2
    · exact hasSum_physicalQueueStationary_mul_one_zero hp0 hp1 hq_sum hq1 ht0 ha1.symm
    · exact hasSum_physicalQueueStationary_mul_zero hp0 hp1 hq_sum hq1 ht0 ha2
  · exact hasSum_physicalQueueStationary_mul_one ht1
  · exact hasSum_physicalQueueStationary_mul_succ_succ ht2

section PhysicalQueueStationary

variable (p : ℝ) (q : ℕ → ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
  (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))

/-- Stationary probability mass function on `PhysicalQueueState`. -/
noncomputable def physicalQueueStationaryPMF : PMF PhysicalQueueState :=
  pmfOfReal (physicalQueueStationary p q)
    (physicalQueueStationary_nonneg (le_of_lt hp0) hp1 hq_nonneg)
    (physicalQueueStationary_hasSum_one hp0 hp1 hq_nonneg hq_sum hq1 htail_sum)

@[simp, grind =]
theorem physicalQueueStationaryPMF_apply (s : PhysicalQueueState) :
    physicalQueueStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum s =
      ENNReal.ofReal (physicalQueueStationary p q s) :=
  pmfOfReal_apply _ _ _ s

/-- Direct one-step stationarity of `physicalQueueStationaryPMF` under `physicalQueuePMF`, proved
without conditional service-tail division. -/
theorem physicalQueueStationaryPMF_bind :
    (physicalQueueStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).bind
        (physicalQueuePMF p q (le_of_lt hp0) hp1 hq_nonneg hq_sum hq1) =
      physicalQueueStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum := by
  ext t; simp only [PMF.bind_apply, physicalQueueStationaryPMF_apply, physicalQueuePMF_apply]
  have hhas := hasSum_physicalQueueStationary_mul_transition hp0 hp1 hq_sum hq1 t
  have hterm : ∀ s : PhysicalQueueState,
      ENNReal.ofReal (physicalQueueStationary p q s) *
        ENNReal.ofReal (physicalQueueTransition p q s t) =
      ENNReal.ofReal (physicalQueueStationary p q s * physicalQueueTransition p q s t) :=
    fun s ↦
      (ENNReal.ofReal_mul (physicalQueueStationary_nonneg (le_of_lt hp0) hp1 hq_nonneg s)).symm
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun s ↦ mul_nonneg (physicalQueueStationary_nonneg (le_of_lt hp0) hp1 hq_nonneg s)
      (physicalQueueTransition_nonneg (le_of_lt hp0) hp1 hq_nonneg s t))
    hhas.summable, hhas.tsum_eq]

/-- Marginalizing `physicalQueueStationaryPMF` along `PhysicalQueueState.toAgeState` yields
`trueBerG11StationaryPMF`. -/
theorem physicalQueueStationaryPMF_map_toAgeState :
    (physicalQueueStationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum).map
        PhysicalQueueState.toAgeState =
      trueBerG11StationaryPMF p q hp0 hp1 hq_nonneg hq_sum hq1 htail_sum := by
  ext x; rw [PMF.map_apply, trueBerG11StationaryPMF_apply]
  rw [← Subtype.val_injective.tsum_eq (fun s hs ↦ by
      have hx : x = s.toAgeState := by by_contra h; simp [h] at hs
      exact ⟨⟨s, hx.symm⟩, rfl⟩)]
  have hfib := hasSum_physicalQueueStationary_remService (p := p) hq_sum x
  have hsum_enn :
      (∑' s : {s : PhysicalQueueState // s.toAgeState = x},
        ENNReal.ofReal (physicalQueueStationary p q s.1)) =
      ENNReal.ofReal (trueBerG11Stationary p q x.aoi x.packetAge) := by
    have h1 :
        ENNReal.ofReal (∑' s : {s : PhysicalQueueState // s.toAgeState = x},
          physicalQueueStationary p q s.1) =
        ∑' s : {s : PhysicalQueueState // s.toAgeState = x},
          ENNReal.ofReal (physicalQueueStationary p q s.1) :=
      ENNReal.ofReal_tsum_of_nonneg
        (fun s ↦ physicalQueueStationary_nonneg (le_of_lt hp0) hp1 hq_nonneg s.1)
        hfib.summable
    exact h1.symm.trans (congrArg ENNReal.ofReal hfib.tsum_eq)
  refine (tsum_congr fun s ↦ ?_).trans hsum_enn
  simp [s.2]

end PhysicalQueueStationary

/-! ## Part 4: Deterministic Sample-Path Recursion and Figure 2 Trace -/

/-- One-slot deterministic state transition of the physical `Ber/G/1/1` queue given arrival
indicator `arr : Bool` and arriving packet service requirement `srv : ℕ` (clamped at $1$). -/
def physicalQueueSampleStep (s : PhysicalQueueState) (arr : Bool) (srv : ℕ) :
    PhysicalQueueState :=
  match s, arr, srv with
  | ⟨n, 0, _, _, _⟩, false, _ => ⟨n + 1, 0, 0, Nat.zero_lt_succ n, Iff.rfl⟩
  | ⟨_, 0, _, _, _⟩, true, 0 => ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩
  | ⟨_, 0, _, _, _⟩, true, 1 => ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩
  | ⟨n, 0, _, hlt, _⟩, true, r + 2 =>
    ⟨n + 1, 1, r + 1, Nat.succ_lt_succ hlt, by simp⟩
  | ⟨_, _ + 1, 0, _, hidle⟩, _, _ =>
    False.elim (Nat.succ_ne_zero _ (hidle.mpr rfl))
  | ⟨_, m + 1, 1, _, _⟩, _, _ => ⟨m + 2, 0, 0, Nat.zero_lt_succ (m + 1), Iff.rfl⟩
  | ⟨n, m + 1, r + 2, hlt, _⟩, _, _ =>
    ⟨n + 1, m + 2, r + 1, Nat.succ_lt_succ hlt, by simp⟩

theorem physicalQueueSampleStep_def (s : PhysicalQueueState) (arr : Bool) (srv : ℕ) :
    physicalQueueSampleStep s arr srv =
      match s, arr, srv with
      | ⟨n, 0, _, _, _⟩, false, _ => ⟨n + 1, 0, 0, Nat.zero_lt_succ n, Iff.rfl⟩
      | ⟨_, 0, _, _, _⟩, true, 0 => ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩
      | ⟨_, 0, _, _, _⟩, true, 1 => ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩
      | ⟨n, 0, _, hlt, _⟩, true, r + 2 =>
        ⟨n + 1, 1, r + 1, Nat.succ_lt_succ hlt, by simp⟩
      | ⟨_, _ + 1, 0, _, hidle⟩, _, _ =>
        False.elim (Nat.succ_ne_zero _ (hidle.mpr rfl))
      | ⟨_, m + 1, 1, _, _⟩, _, _ => ⟨m + 2, 0, 0, Nat.zero_lt_succ (m + 1), Iff.rfl⟩
      | ⟨n, m + 1, r + 2, hlt, _⟩, _, _ =>
        ⟨n + 1, m + 2, r + 1, Nat.succ_lt_succ hlt, by simp⟩ := by rfl

/-- Sample path generated recursively from initial state `s₀` by `physicalQueueSampleStep`. -/
def physicalQueueSamplePath (s₀ : PhysicalQueueState) (arr : ℕ → Bool) (srv : ℕ → ℕ) :
    ℕ → PhysicalQueueState
  | 0 => s₀
  | k + 1 => physicalQueueSampleStep (physicalQueueSamplePath s₀ arr srv k) (arr k) (srv k)

@[simp, grind =]
theorem physicalQueueSamplePath_zero (s₀ : PhysicalQueueState) (arr : ℕ → Bool) (srv : ℕ → ℕ) :
    physicalQueueSamplePath s₀ arr srv 0 = s₀ := by rfl

@[simp, grind =]
theorem physicalQueueSamplePath_succ (s₀ : PhysicalQueueState) (arr : ℕ → Bool) (srv : ℕ → ℕ)
    (k : ℕ) :
    physicalQueueSamplePath s₀ arr srv (k + 1) =
      physicalQueueSampleStep (physicalQueueSamplePath s₀ arr srv k) (arr k) (srv k) := by rfl

private theorem physicalQueueSampleStep_step (n m r : ℕ) (hlt : m < n)
    (hidle : m = 0 ↔ r = 0) (arr : Bool) (srv : ℕ) :
    physicalQueueSampleStep ⟨n, m, r, hlt, hidle⟩ arr srv =
      match m, r, arr, srv with
      | 0, _, false, _ => ⟨n + 1, 0, 0, Nat.zero_lt_succ n, Iff.rfl⟩
      | 0, _, true, 0 => ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩
      | 0, _, true, 1 => ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩
      | 0, _, true, k + 2 => ⟨n + 1, 1, k + 1, Nat.succ_lt_succ hlt, by simp⟩
      | _, 0, _, _ => ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩
      | m' + 1, 1, _, _ => ⟨m' + 2, 0, 0, Nat.zero_lt_succ (m' + 1), Iff.rfl⟩
      | m' + 1, k + 2, _, _ => ⟨n + 1, m' + 2, k + 1, Nat.succ_lt_succ hlt, by simp⟩ := by
  rcases m with _ | m'
  · cases arr <;> rcases srv with _ | _ | k <;> rfl
  · rcases r with _ | _ | k
    · exact absurd (hidle.mpr rfl) (Nat.succ_ne_zero _)
    · rfl
    · rfl

/-- Exact verification of the Figure 2 sample-path trajectory starting from $\Delta_0 = 1$
(`(1, 0, 0)`) with arrivals at $t_1 = 1$ ($B^{(1)} = 2$), $t_2 = 5$ ($B^{(2)} = 1$), and
$t_3 = 9$ ($B^{(3)} = 3$), passing through $(n_t, m_t, r_t) = (6, 2, 1)$ at $t = 11$ and
completing service to $(3, 0, 0)$ at $t_3' = 12$. -/
theorem fig2SamplePath_trace :
    let s₀ : PhysicalQueueState := ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩
    let arr : ℕ → Bool := fun k ↦ k = 1 || k = 5 || k = 9
    let srv : ℕ → ℕ := fun k ↦ if k = 1 then 2 else if k = 5 then 1 else if k = 9 then 3 else 0
    let path := physicalQueueSamplePath s₀ arr srv
    (path 1).toProd3 = (2, 0, 0) ∧
    (path 3).toProd3 = (2, 0, 0) ∧
    (path 5).toProd3 = (4, 0, 0) ∧
    (path 6).toProd3 = (1, 0, 0) ∧
    (path 8).toProd3 = (3, 0, 0) ∧
    (path 9).toProd3 = (4, 0, 0) ∧
    (path 11).toProd3 = (6, 2, 1) ∧
    (path 12).toProd3 = (3, 0, 0) := by
  intro s₀ arr srv path
  dsimp only [path]
  have h1 : physicalQueueSamplePath s₀ arr srv 1 = ⟨2, 0, 0, Nat.zero_lt_succ 1, Iff.rfl⟩ := by
    rw [physicalQueueSamplePath_succ, physicalQueueSamplePath_zero]
    simp only [s₀, arr, srv, physicalQueueSampleStep_step]; rfl
  have h2 : physicalQueueSamplePath s₀ arr srv 2 = ⟨3, 1, 1, by omega, by omega⟩ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, physicalQueueSamplePath_succ, h1]
    simp only [arr, srv, physicalQueueSampleStep_step]; rfl
  have h3 : physicalQueueSamplePath s₀ arr srv 3 = ⟨2, 0, 0, Nat.zero_lt_succ 1, Iff.rfl⟩ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, physicalQueueSamplePath_succ, h2]
    simp only [arr, srv, physicalQueueSampleStep_step]
  have h4 : physicalQueueSamplePath s₀ arr srv 4 = ⟨3, 0, 0, Nat.zero_lt_succ 2, Iff.rfl⟩ := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, physicalQueueSamplePath_succ, h3]
    simp only [arr, srv, physicalQueueSampleStep_step]; rfl
  have h5 : physicalQueueSamplePath s₀ arr srv 5 = ⟨4, 0, 0, Nat.zero_lt_succ 3, Iff.rfl⟩ := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, physicalQueueSamplePath_succ, h4]
    simp only [arr, srv, physicalQueueSampleStep_step]; rfl
  have h6 : physicalQueueSamplePath s₀ arr srv 6 = ⟨1, 0, 0, Nat.zero_lt_one, Iff.rfl⟩ := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, physicalQueueSamplePath_succ, h5]
    simp only [arr, srv, physicalQueueSampleStep_step]; rfl
  have h7 : physicalQueueSamplePath s₀ arr srv 7 = ⟨2, 0, 0, Nat.zero_lt_succ 1, Iff.rfl⟩ := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, physicalQueueSamplePath_succ, h6]
    simp only [arr, srv, physicalQueueSampleStep_step]; rfl
  have h8 : physicalQueueSamplePath s₀ arr srv 8 = ⟨3, 0, 0, Nat.zero_lt_succ 2, Iff.rfl⟩ := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, physicalQueueSamplePath_succ, h7]
    simp only [arr, srv, physicalQueueSampleStep_step]; rfl
  have h9 : physicalQueueSamplePath s₀ arr srv 9 = ⟨4, 0, 0, Nat.zero_lt_succ 3, Iff.rfl⟩ := by
    rw [show (9 : ℕ) = 8 + 1 from rfl, physicalQueueSamplePath_succ, h8]
    simp only [arr, srv, physicalQueueSampleStep_step]; rfl
  have h10 : physicalQueueSamplePath s₀ arr srv 10 = ⟨5, 1, 2, by omega, by omega⟩ := by
    rw [show (10 : ℕ) = 9 + 1 from rfl, physicalQueueSamplePath_succ, h9]
    simp only [arr, srv, physicalQueueSampleStep_step]; rfl
  have h11 : physicalQueueSamplePath s₀ arr srv 11 = ⟨6, 2, 1, by omega, by omega⟩ := by
    rw [show (11 : ℕ) = 10 + 1 from rfl, physicalQueueSamplePath_succ, h10]
    simp only [arr, srv, physicalQueueSampleStep_step]
  have h12 : physicalQueueSamplePath s₀ arr srv 12 = ⟨3, 0, 0, Nat.zero_lt_succ 2, Iff.rfl⟩ := by
    rw [show (12 : ℕ) = 11 + 1 from rfl, physicalQueueSamplePath_succ, h11]
    simp only [arr, srv, physicalQueueSampleStep_step]
  simp only [h1, h3, h5, h6, h8, h9, h11, h12, PhysicalQueueState.toProd3, and_self]

/-! ## Part 5: Quantitative Continuous-Time `M/M/1/1` Error Bound and Peak Comparison -/

/-- Exact discretization remainder between continuous-time $\mathrm{M/M/1/1}$ mean AoI and
$\delta$-scaled discrete-time $\mathrm{Ber/Geo/1/1}$ mean AoI at $p = \lambda \delta$,
$\gamma = \mu \delta$. -/
theorem mm11ContinuousMeanAoI_sub_scaled_berGeo11MeanAoIFormula {lam mu δ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hδ : 0 < δ) (hmuδ : mu * δ < 1) :
    mm11ContinuousMeanAoI lam mu - δ * berGeo11MeanAoIFormula (lam * δ) (mu * δ) =
      δ * (1 + (lam / mu) / ((1 + lam / mu) * (1 + (1 - mu * δ) * (lam / mu)))) := by
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  have hmu0 : mu ≠ 0 := ne_of_gt hmu
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have h1m0 : 0 < 1 - mu * δ := sub_pos.mpr hmuδ
  have hρ0 : 0 < lam / mu := div_pos hlam hmu
  have h1m : 1 - mu * δ ≠ 0 := ne_of_gt h1m0
  have hden1 : 1 + lam / mu ≠ 0 := by positivity
  have hden2 : 1 / (1 - mu * δ) + lam / mu ≠ 0 := by positivity
  have hden3 : 1 + (1 - mu * δ) * (lam / mu) ≠ 0 := by positivity
  rw [mm11ContinuousMeanAoI_def, berGeo11MeanAoIFormula_def]
  have hratio : lam * δ / (mu * δ) = lam / mu := by field_simp
  rw [hratio]; field_simp; ring

/-- For every step size $\delta \in (0, 1 / \mu)$, the $\delta$-scaled discrete
$\mathrm{Ber/Geo/1/1}$ mean AoI strictly underestimates the continuous-time $\mathrm{M/M/1/1}$
mean AoI. -/
theorem scaled_berGeo11MeanAoIFormula_lt_mm11ContinuousMeanAoI {lam mu δ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hδ : 0 < δ) (hmuδ : mu * δ < 1) :
    δ * berGeo11MeanAoIFormula (lam * δ) (mu * δ) < mm11ContinuousMeanAoI lam mu := by
  have hdiff := mm11ContinuousMeanAoI_sub_scaled_berGeo11MeanAoIFormula hlam hmu hδ hmuδ
  have h1m : 0 < 1 - mu * δ := sub_pos.mpr hmuδ
  have hρ : 0 < lam / mu := div_pos hlam hmu
  have hpos : 0 < δ * (1 + (lam / mu) / ((1 + lam / mu) * (1 + (1 - mu * δ) * (lam / mu)))) := by
    positivity
  linarith

/-- Uniform $2 \delta$ continuous-time discretization error bound:
$\overline{\Delta}_{\mathrm{M/M/1/1}}(\lambda, \mu) -
\delta \, \overline{\Delta}^{(d)}_{\mathrm{Ber/Geo/1/1}}(\lambda \delta, \mu \delta) < 2 \delta$
for all $\lambda, \mu > 0$ and $0 < \delta < 1 / \mu$. -/
theorem mm11ContinuousMeanAoI_sub_scaled_lt_two_mul {lam mu δ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hδ : 0 < δ) (hmuδ : mu * δ < 1) :
    mm11ContinuousMeanAoI lam mu - δ * berGeo11MeanAoIFormula (lam * δ) (mu * δ) < 2 * δ := by
  rw [mm11ContinuousMeanAoI_sub_scaled_berGeo11MeanAoIFormula hlam hmu hδ hmuδ]
  have h1m : 0 < 1 - mu * δ := sub_pos.mpr hmuδ
  have hρ : 0 < lam / mu := div_pos hlam hmu
  have hden_pos : 0 < (1 + lam / mu) * (1 + (1 - mu * δ) * (lam / mu)) := by positivity
  have hden_gt : lam / mu < (1 + lam / mu) * (1 + (1 - mu * δ) * (lam / mu)) := by
    nlinarith [mul_pos h1m hρ]
  have hfrac_lt : (lam / mu) / ((1 + lam / mu) * (1 + (1 - mu * δ) * (lam / mu))) < 1 :=
    (div_lt_one hden_pos).mpr hden_gt
  nlinarith

/-- Section IV peak-PMF comparison at fixed traffic intensity $\rho_d = 0.5$: faster service
($\gamma = 0.15, p = 0.075$) yields strictly higher probability mass at AoI $= 1$ than
($\gamma = 0.1, p = 0.05$). -/
theorem berGeo11AoIPMF_benchmark_one_lt_two :
    berGeo11AoIPMF (1 / 20) (1 / 10) 1 < berGeo11AoIPMF (3 / 40) (3 / 20) 1 := by
  rw [berGeo11AoIPMF_benchmark_one_at_one, berGeo11AoIPMF_benchmark_two_at_one]; norm_num

end Papers.arxiv_2109_00246
