module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saswata Paul, Stacy Patterson, Carlos
   Varela, "Formal Guarantees of Timely Progress for Distributed Knowledge Propagation",
   arXiv:2110.12587, https://arxiv.org/abs/2110.12587, DOI: https://doi.org/10.4204/EPTCS.348.5.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import PaperLib.Probability.Queueing.DistributionalLittle
public import PaperLib.Probability.Queueing.LittlesLaw
public import TauCeti.Probability.Distributions.AtomMixture
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Little's Theorem and M/M/1 Message Processing Delay Model

Formalization of Section 3.2 (``, Eq.~\ref{e13}–Eq.~\ref{e22}, lines 607–672)
of Saswata Paul, Stacy Patterson, and Carlos Varela, *Formal Guarantees of Timely Progress for
Distributed Knowledge Propagation* (`arXiv:2110.12587`, DOI `10.4204/EPTCS.348.5`):

1. **Poisson arrival count property (`main.tex`, line 622)**: from i.i.d. exponential interarrival
   times of rate $\lambda_a > 0$, the number of message arrivals in $[0, \tau]$ follows
   $\mathrm{Poisson}(\lambda_a \tau)$.
2. **Little's Theorem (Eq.~\ref{e13}–Eq.~\ref{e18})**: formalizes the empirical arrival rate
   $\lambda_t = \alpha(t) / t$ (Eq.~\ref{e14}), empirical mean processing delay
   $T_t = \sum_{i=1}^{\alpha(t)} T(i) / \alpha(t)$ (Eq.~\ref{e15}), time-average occupancy
   $N_t = \frac{1}{t} \int_0^t N(\tau)\,d\tau$ (Eq.~\ref{e16}), the empty-boundary graphical
   identity (Eq.~\ref{e17}) together with a concrete non-emptying counterexample illustrating why
   the exact finite-horizon equality requires an emptying horizon, the finite-horizon identity
   $N_t = \lambda_t T_t$ (Eq.~\ref{e18}), the direct limit proof of $N_q = \lambda_a T_p$, and
   unconditional Stidham sample-path and distributional proofs of Little's Theorem (Eq.~\ref{e13}).
3. **M/M/1 steady-state queue length, mean delay, and exponential sojourn law
   (Eq.~\ref{e20}–Eq.~\ref{e22})**: proves the M/M/1 balance equations and uniqueness of the
   geometric steady-state distribution $p_n = (1 - \lambda_a / \mu_s)(\lambda_a / \mu_s)^n$,
   establishes $N_q = \lambda_a / (\mu_s - \lambda_a)$ (Eq.~\ref{e20}, proving the paper's Athena
   conjecture unconditionally under standard Lean axioms), deduces
   $T_p = 1 / (\mu_s - \lambda_a)$ (Eq.~\ref{e21}), verifies $\lambda_{P_m} = \mu_s - \lambda_a$
   (Eq.~\ref{e22}), defines the stationary Pollaczek–Khinchine waiting-time law `mm1WaitingLaw`,
   proves that the stationary M/M/1 sojourn time $W + S$ has law `expMeasure (muS - lamA)`, and
   proves that `mm1WaitingLaw` is invariant under the M/M/1 Lindley recursion
   $W' = \max(0, W + S - A)$.

## Main definitions

- `Papers.arxiv_2110_12587.avgArrivalRate`, `Papers.arxiv_2110_12587.avgProcessingDelay`,
  `Papers.arxiv_2110_12587.avgQueueOccupancy`: finite-horizon Little's Law observables
  (Eq.~\ref{e14}–Eq.~\ref{e16}).
- `Papers.arxiv_2110_12587.mm1QueueLengthPMF`: steady-state geometric occupancy probabilities
  $p_n = (1 - \lambda_a / \mu_s)(\lambda_a / \mu_s)^n$ of a stable M/M/1 queue.
- `Papers.arxiv_2110_12587.mm1WaitingLaw`, `Papers.arxiv_2110_12587.mm1SojournLaw`:
  stationary waiting-time and total processing-delay (sojourn-time) laws of an M/M/1 queue.

## Main results

- `Papers.arxiv_2110_12587.mm1_arrival_count_hasLaw_poissonMeasure`: Poisson arrival count law.
- `Papers.arxiv_2110_12587.fifo_graphical_identity_of_empty_boundary`,
  `Papers.arxiv_2110_12587.fifo_graphical_identity_fails_when_nonempty`: Eq.~\ref{e17}.
- `Papers.arxiv_2110_12587.finite_horizon_littles_identity`: Eq.~\ref{e18}.
- `Papers.arxiv_2110_12587.littles_theorem_of_limits`,
  `Papers.arxiv_2110_12587.littles_theorem_sample_path`,
  `Papers.arxiv_2110_12587.littles_theorem_distributional`: Eq.~\ref{e13}.
- `Papers.arxiv_2110_12587.mm1_mean_queue_length_hasSum`,
  `Papers.arxiv_2110_12587.mm1_stationary_queue_length_integral`: Eq.~\ref{e20}.
- `Papers.arxiv_2110_12587.mm1_mean_sojourn_of_little_and_queue_length`,
  `Papers.arxiv_2110_12587.mm1_stationary_sojourn_mean_eq`: Eq.~\ref{e21}.
- `Papers.arxiv_2110_12587.mm1_sojourn_rate_of_exp_and_mean`,
  `Papers.arxiv_2110_12587.mm1_stationary_sojourn_hasLaw_expMeasure`,
  `Papers.arxiv_2110_12587.mm1WaitingLaw_lindley_invariant`: Eq.~\ref{e22} and M/M/1
  stationarity.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2110_12587

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Poisson Arrival Counts from Exponential Interarrival Times -/

section PoissonArrivals

/-- **M/M/1 Poisson arrival count property (`main.tex`, Section 3.2, line 622)**: if message
interarrival times `T : ℕ → Ω → ℝ≥0` are i.i.d. exponential with positive rate `lamA`, then the
number of arrivals `renewalCountNat T τ` in `[0, τ]` follows `poissonMeasure (lamA * τ)`. -/
theorem mm1_arrival_count_hasLaw_poissonMeasure {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {lamA : ℝ≥0} {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (lamA : ℝ)) P) (τ : ℝ≥0) :
    HasLaw (renewalCountNat T τ) (poissonMeasure (lamA * τ)) P :=
  hasLaw_renewalCountNat_poissonMeasure hindep hlaw τ

/-- Exact Poisson PMF for the number of message arrivals in an interval of length `τ`. -/
theorem mm1_arrival_count_prob_eq {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {lamA : ℝ≥0} {T : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (lamA : ℝ)) P) (τ : ℝ≥0) (n : ℕ) :
    P.real {ω | renewalCountNat T τ ω = n} =
      Real.exp (-((lamA : ℝ) * (τ : ℝ))) * ((lamA : ℝ) * (τ : ℝ)) ^ n / (n.factorial : ℝ) :=
  measureReal_renewalCountNat_eq_of_expMeasure hindep hlaw τ n

end PoissonArrivals

/-! ### 2. Little's Theorem (Eq.~\ref{e13}–Eq.~\ref{e18}) -/

section LittlesTheorem

/-- **Eq.~\ref{e14} (`main.tex`, lines 636–638)**: average arrival rate $\lambda_t = \alpha(t) / t$
over the interval $[0, t]$, referencing `ProbabilityTheory.empiricalArrivalRate`. -/
abbrev avgArrivalRate {ι : Type u} (s : Finset ι) (t : ℝ) : ℝ :=
  empiricalArrivalRate s t

/-- **Eq.~\ref{e15} (`main.tex`, lines 640–642)**: average processing delay
$T_t = \sum_{i=1}^{\alpha(t)} T(i) / \alpha(t)$ of messages arriving in $[0, t]$, referencing
`ProbabilityTheory.meanResponseTime`. -/
abbrev avgProcessingDelay {ι : Type u} (s : Finset ι) (arr dep : ι → ℝ) : ℝ :=
  meanResponseTime s arr dep

/-- Equivalence between `avgProcessingDelay` and the term-by-term sum form of Eq.~\ref{e15}. -/
theorem avgProcessingDelay_eq_sum_div {ι : Type u} (s : Finset ι) (arr dep : ι → ℝ) :
    avgProcessingDelay s arr dep = ∑ i ∈ s, (dep i - arr i) / (s.card : ℝ) := by
  rw [avgProcessingDelay, meanResponseTime_def, one_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_inv_mul]

/-- **Eq.~\ref{e16} (`main.tex`, lines 644–646)**: time-average number of messages in the system
$N_t = \frac{1}{t} \int_0^t N(\tau)\,d\tau$, referencing `ProbabilityTheory.timeAvgQueueLength`. -/
abbrev avgQueueOccupancy {ι : Type u} (s : Finset ι) (arr dep : ι → ℝ) (t : ℝ) : ℝ :=
  timeAvgQueueLength s arr dep t

/-- **Eq.~\ref{e17} (`main.tex`, lines 648–650) at an emptying horizon**: when every message in `s`
arrives and departs within `[0, t]` (`0 ≤ arr i ≤ dep i ≤ t`), the time-average occupancy integral
equals the normalized sum of individual sojourn times:
$$\frac{1}{t} \int_0^t N(\tau)\,d\tau = \frac{1}{t} \sum_{i \in s} (d_i - a_i).$$ -/
theorem fifo_graphical_identity_of_empty_boundary {ι : Type u} (s : Finset ι) (arr dep : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hmem : ∀ i ∈ s, 0 ≤ arr i ∧ arr i ≤ dep i ∧ dep i ≤ t) :
    (1 / t) * ∫ τ in (0 : ℝ)..t, windowQueueLength s arr dep τ =
      (1 / t) * ∑ i ∈ s, (dep i - arr i) := by
  rw [integral_windowQueueLength_eq_sum s arr dep ht]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨h0, hle, hdep⟩ := hmem i hi
  exact sojournInWindow_eq_sub h0 hle hdep

/-- **General finite-horizon boundary identity for Eq.~\ref{e17}**: when all messages in `s`
arrive in `[0, t]` (`0 ≤ arr i ≤ t`, `arr i ≤ dep i`) but may still be in service at time `t`,
the time-average occupancy equals `(1 / t) * ∑ i ∈ s, (dep i - arr i)` minus the remaining
post-horizon sojourn `(1 / t) * ∑ i ∈ s, max 0 (dep i - t)`. -/
theorem fifo_graphical_identity_general_boundary {ι : Type u} (s : Finset ι) (arr dep : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hmem : ∀ i ∈ s, 0 ≤ arr i ∧ arr i ≤ t ∧ arr i ≤ dep i) :
    (1 / t) * ∫ τ in (0 : ℝ)..t, windowQueueLength s arr dep τ =
      (1 / t) * ∑ i ∈ s, (dep i - arr i) -
        (1 / t) * ∑ i ∈ s, max 0 (dep i - t) := by
  rw [integral_windowQueueLength_eq_sum s arr dep ht, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨h0, haT, hab⟩ := hmem i hi
  exact sojournInWindow_eq_sub_of_le_left h0 haT hab

/-- **Counterexample showing Eq.~\ref{e17} requires an emptying horizon (`main.tex`, line 649)**:
with two FIFO messages arriving at times `0` and `1 / 2` and departing at times `2` and `3`
respectively (satisfying `0 ≤ arr 0 ≤ arr 1`, `dep 0 ≤ dep 1`, `arr i ≤ dep i`), at horizon
`t = 1` (while both messages are still in the system), the time-average occupancy integral is
`3 / 2`, strictly less than the normalized sojourn sum `9 / 2`. -/
theorem fifo_graphical_identity_fails_when_nonempty :
    let s : Finset (Fin 2) := Finset.univ
    let arr : Fin 2 → ℝ := ![0, 1 / 2]
    let dep : Fin 2 → ℝ := ![2, 3]
    (∀ i, 0 ≤ arr i ∧ arr i ≤ 1 ∧ arr i ≤ dep i) ∧
      arr 0 ≤ arr 1 ∧ dep 0 ≤ dep 1 ∧
      (1 / (1 : ℝ)) * ∫ τ in (0 : ℝ)..1, windowQueueLength s arr dep τ = 3 / 2 ∧
      (1 / (1 : ℝ)) * ∑ i ∈ s, (dep i - arr i) = 9 / 2 ∧
      (1 / (1 : ℝ)) * ∫ τ in (0 : ℝ)..1, windowQueueLength s arr dep τ ≠
        (1 / (1 : ℝ)) * ∑ i ∈ s, (dep i - arr i) := by
  intro s arr dep
  have hmem : ∀ i : Fin 2, 0 ≤ arr i ∧ arr i ≤ 1 ∧ arr i ≤ dep i := by
    intro i
    fin_cases i <;> norm_num [arr, dep]
  have h1 : (1 / (1 : ℝ)) * ∫ τ in (0 : ℝ)..1, windowQueueLength s arr dep τ = 3 / 2 := by
    rw [integral_windowQueueLength_eq_sum s arr dep zero_le_one]
    simp only [s, Fin.sum_univ_two, arr, dep, Matrix.cons_val_zero, Matrix.cons_val_one,
      sojournInWindow_def]
    norm_num
  have h2 : (1 / (1 : ℝ)) * ∑ i ∈ s, (dep i - arr i) = 9 / 2 := by
    simp only [s, Fin.sum_univ_two, arr, dep, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hmem, by norm_num [arr], by norm_num [dep], h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- **Eq.~\ref{e18} (`main.tex`, lines 651–654)**: at an emptying horizon `t > 0` with at least
one arrival (`s.Nonempty`), $N_t = \lambda_t T_t$. -/
theorem finite_horizon_littles_identity {ι : Type u} (s : Finset ι) (arr dep : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (hs : s.Nonempty)
    (hmem : ∀ i ∈ s, 0 ≤ arr i ∧ arr i ≤ dep i ∧ dep i ≤ t) :
    avgQueueOccupancy s arr dep t = avgArrivalRate s t * avgProcessingDelay s arr dep :=
  timeAvgQueueLength_eq_empiricalArrivalRate_mul_meanResponseTime s arr dep ht hs hmem

/-- **Eq.~\ref{e13} via limit of Eq.~\ref{e18} (`main.tex`, line 655)**: if `N_t = λ_t * T_t`
eventually and the limits `N_t → N_q`, `λ_t → λ_a`, and `T_t → T_p` exist as `t → ∞`, then
$N_q = \lambda_a T_p$. -/
theorem littles_theorem_of_limits {N_t lam_t T_t : ℝ → ℝ} {Nq lamA Tp : ℝ}
    (heq : ∀ᶠ t in atTop, N_t t = lam_t t * T_t t)
    (hN : Tendsto N_t atTop (𝓝 Nq))
    (hlam : Tendsto lam_t atTop (𝓝 lamA))
    (hT : Tendsto T_t atTop (𝓝 Tp)) :
    Nq = lamA * Tp :=
  tendsto_nhds_unique hN ((hlam.mul hT).congr' (heq.mono fun _ h ↦ h.symm))

/-- **Eq.~\ref{e13} unconditionally via Stidham's sample-path Little's Theorem**: without assuming
exact empty boundaries at every horizon `t`, if a queueing sample path with finite initial
customers `(s₀, arr₀, dep₀)` and monotone divergent nonnegative arrivals `arr` (`arr n ≤ dep n`)
has limiting arrival rate `lamA`, limiting mean processing delay `Tp`, and limiting time-average
occupancy `Nq`, then $N_q = \lambda_a T_p$. -/
theorem littles_theorem_sample_path {ι₀ : Type u} (s₀ : Finset ι₀) (arr₀ dep₀ : ι₀ → ℝ)
    (arr dep : ℕ → ℝ) (htd₀ : ∀ j ∈ s₀, arr₀ j ≤ dep₀ j) (harr_mono : Monotone arr)
    (harr_nonneg : ∀ n, 0 ≤ arr n) (harr_top : Tendsto arr atTop atTop)
    (htd : ∀ n, arr n ≤ dep n) {Nq lamA Tp : ℝ}
    (hlam : Tendsto (fun t ↦ (arrivalCount arr t : ℝ) / t) atTop (𝓝 lamA))
    (hT : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (dep k - arr k))
      atTop (𝓝 Tp))
    (hN : Tendsto (timeAvgPathQueueLength s₀ arr₀ dep₀ arr dep) atTop (𝓝 Nq)) :
    Nq = lamA * Tp := by
  have hst := (tendsto_timeAvgPathQueueLength_eq_mul s₀ arr₀ dep₀ arr dep htd₀ harr_mono
    harr_nonneg harr_top htd hlam hT).congr fun t ↦
      (timeAvgPathQueueLength_def s₀ arr₀ dep₀ arr dep t).symm
  exact tendsto_nhds_unique hN hst

/-- **Eq.~\ref{e13} in stationary expectation (distributional Little's Law)**: in any stationary
Poisson-arrival FIFO queue (`IsPoissonFIFOQueue`), the mean queue occupancy equals the arrival
rate times the mean sojourn time: $\mathbb{E}[X] = \lambda_a \mathbb{E}[T]$. -/
theorem littles_theorem_distributional {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {lamA : ℝ≥0} {E : ℕ → Ω → ℝ≥0}
    {T : Ω → ℝ≥0} {D : Ω → ℕ} {P : Measure Ω} {X : Ω' → ℕ} {P' : Measure Ω'}
    (hQ : IsPoissonFIFOQueue lamA E T D P X P') :
    ∫ ω', (X ω' : ℝ) ∂P' = (lamA : ℝ) * ∫ ω, (T ω : ℝ) ∂P :=
  hQ.integral_stationary_eq_rate_mul_integral_sojourn

end LittlesTheorem

/-! ### 3. M/M/1 Steady-State Queue Length, Mean Delay, and Rate (Eq.~\ref{e20}–\ref{e22}) -/

section MM1SteadyState

/-- Steady-state probability $p_n = (1 - \lambda_a / \mu_s)(\lambda_a / \mu_s)^n$ of finding `n`
messages in a stable single-server M/M/1 queue (`0 ≤ lamA < muS`). -/
def mm1QueueLengthPMF (lamA muS : ℝ) (n : ℕ) : ℝ :=
  (1 - lamA / muS) * (lamA / muS) ^ n

/-- Detailed-balance equations of the M/M/1 birth-and-death chain:
$\lambda_a p_n = \mu_s p_{n+1}$ for all $n \in \mathbb{N}$ whenever $\mu_s \ne 0$. -/
theorem mm1QueueLengthPMF_balance {lamA muS : ℝ} (hmu : muS ≠ 0) (n : ℕ) :
    lamA * mm1QueueLengthPMF lamA muS n = muS * mm1QueueLengthPMF lamA muS (n + 1) := by
  simp only [mm1QueueLengthPMF, pow_succ]
  field_simp [hmu]

/-- Normalization of the M/M/1 steady-state queue-length distribution for `0 ≤ lamA < muS`:
$\sum_{n=0}^{\infty} p_n = 1$. -/
theorem hasSum_mm1QueueLengthPMF {lamA muS : ℝ} (hlam : 0 ≤ lamA) (hmu : lamA < muS) :
    HasSum (mm1QueueLengthPMF lamA muS) 1 := by
  have hmu_pos : 0 < muS := lt_of_le_of_lt hlam hmu
  have hrho_nonneg : 0 ≤ lamA / muS := div_nonneg hlam hmu_pos.le
  have hrho_lt : lamA / muS < 1 := (div_lt_one hmu_pos).mpr hmu
  have hgeom : HasSum (fun n : ℕ ↦ (lamA / muS) ^ n) (1 - lamA / muS)⁻¹ :=
    hasSum_geometric_of_lt_one hrho_nonneg hrho_lt
  have hne : 1 - lamA / muS ≠ 0 := sub_ne_zero.mpr hrho_lt.ne'
  have hmul := hgeom.mul_left (1 - lamA / muS)
  rw [mul_inv_cancel₀ hne] at hmul
  exact hmul

/-- Uniqueness of the normalized M/M/1 stationary distribution: any solution `p : ℕ → ℝ` to the
detailed-balance equations $\lambda_a p_n = \mu_s p_{n+1}$ summing to `1` (`0 ≤ lamA < muS`)
equals `mm1QueueLengthPMF lamA muS`. -/
theorem mm1QueueLengthPMF_unique {lamA muS : ℝ} (hlam : 0 ≤ lamA) (hmu : lamA < muS)
    {p : ℕ → ℝ} (hbal : ∀ n, lamA * p n = muS * p (n + 1)) (hsum : HasSum p 1) :
    p = mm1QueueLengthPMF lamA muS := by
  have hmu_pos : 0 < muS := lt_of_le_of_lt hlam hmu
  have hrec : ∀ n, p n = p 0 * (lamA / muS) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hbal n
      have hstep : p (n + 1) = (lamA / muS) * p n := by
        field_simp [hmu_pos.ne']
        linarith
      rw [hstep, ih, pow_succ]
      ring
  have hrho_nonneg : 0 ≤ lamA / muS := div_nonneg hlam hmu_pos.le
  have hrho_lt : lamA / muS < 1 := (div_lt_one hmu_pos).mpr hmu
  have hgeom : HasSum (fun n : ℕ ↦ p 0 * (lamA / muS) ^ n) (p 0 * (1 - lamA / muS)⁻¹) :=
    (hasSum_geometric_of_lt_one hrho_nonneg hrho_lt).mul_left (p 0)
  have hp_eq : p = fun n : ℕ ↦ p 0 * (lamA / muS) ^ n := funext hrec
  rw [hp_eq] at hsum
  have hval : p 0 * (1 - lamA / muS)⁻¹ = 1 := hgeom.unique hsum
  have hne : 1 - lamA / muS ≠ 0 := sub_ne_zero.mpr hrho_lt.ne'
  have hp0 : p 0 = 1 - lamA / muS := by
    calc p 0 = (p 0 * (1 - lamA / muS)⁻¹) * (1 - lamA / muS) := by field_simp [hne]
      _ = 1 * (1 - lamA / muS) := by rw [hval]
      _ = 1 - lamA / muS := one_mul _
  ext n
  rw [hrec n, hp0, mm1QueueLengthPMF]

/-- Identification of `mm1QueueLengthPMF` with `ProbabilityTheory.geometricMeasure` via
`mm1IdleProb` for `0 < lamA < muS`. -/
theorem mm1QueueLengthPMF_eq_geometricMeasure {lamA muS : ℝ≥0} (hlam : 0 < lamA)
    (hmu : lamA < muS) (n : ℕ) :
    mm1QueueLengthPMF (lamA : ℝ) (muS : ℝ) n =
      (geometricMeasure (mm1IdleProb lamA muS hmu.le)).real {n} := by
  have hp0 : mm1IdleProb lamA muS hmu.le ≠ 0 := fun hp ↦ by
    have hmu' : (0 : ℝ) < (muS : ℝ) := by exact_mod_cast hlam.trans hmu
    have hlt' : (lamA : ℝ) < (muS : ℝ) := by exact_mod_cast hmu
    have hp' : ((mm1IdleProb lamA muS hmu.le : unitInterval) : ℝ) = 0 := by rw [hp]; rfl
    rw [coe_mm1IdleProb] at hp'
    linarith [(div_lt_one hmu').mpr hlt']
  rw [geometricMeasure_real_singleton hp0 n, coe_mm1IdleProb, sub_sub_cancel, mm1QueueLengthPMF,
    mul_comm]

/-- **Eq.~\ref{e20} (`main.tex`, lines 660–662) directly from the M/M/1 steady-state PMF**: for
`0 ≤ lamA < muS`, the mean number of messages in the M/M/1 system satisfies
$$\sum_{n=0}^{\infty} n \cdot p_n = \frac{\lambda_a}{\mu_s - \lambda_a}.$$ -/
theorem mm1_mean_queue_length_hasSum {lamA muS : ℝ} (hlam : 0 ≤ lamA) (hmu : lamA < muS) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * mm1QueueLengthPMF lamA muS n) (lamA / (muS - lamA)) := by
  have hmu_pos : 0 < muS := lt_of_le_of_lt hlam hmu
  have hsub_pos : 0 < muS - lamA := sub_pos.mpr hmu
  have hrho_nonneg : 0 ≤ lamA / muS := div_nonneg hlam hmu_pos.le
  have hrho_lt : lamA / muS < 1 := (div_lt_one hmu_pos).mpr hmu
  have hnorm : ‖lamA / muS‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hrho_nonneg]
    exact hrho_lt
  have hmul_geom := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hscaled := hmul_geom.mul_left (1 - lamA / muS)
  have hval : (1 - lamA / muS) * ((lamA / muS) / (1 - lamA / muS) ^ 2) = lamA / (muS - lamA) := by
    have h1 : 1 - lamA / muS ≠ 0 := sub_ne_zero.mpr hrho_lt.ne'
    field_simp [hmu_pos.ne', hsub_pos.ne', h1]
  rw [hval] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  simp only [mm1QueueLengthPMF]
  ring

/-- `tsum` form of **Eq.~\ref{e20}**:
$N_q = \sum_{n=0}^\infty n p_n = \lambda_a / (\mu_s - \lambda_a)$. -/
theorem mm1_mean_queue_length_tsum {lamA muS : ℝ} (hlam : 0 ≤ lamA) (hmu : lamA < muS) :
    ∑' n : ℕ, (n : ℝ) * mm1QueueLengthPMF lamA muS n = lamA / (muS - lamA) :=
  (mm1_mean_queue_length_hasSum hlam hmu).tsum_eq

/-- **Eq.~\ref{e20} in measure-theoretic expectation (`main.tex`, lines 660–662)**: under the
stationary geometric queue-length distribution `geometricMeasure (mm1IdleProb lamA muS hmu.le)`
of the M/M/1 queue (`0 < lamA < muS`), the expected number of messages in the system is
$N_q = \lambda_a / (\mu_s - \lambda_a)$. -/
theorem mm1_stationary_queue_length_integral {lamA muS : ℝ≥0} (hlam : 0 < lamA)
    (hmu : lamA < muS) :
    ∫ k : ℕ, (k : ℝ) ∂geometricMeasure (mm1IdleProb lamA muS hmu.le) =
      (lamA : ℝ) / ((muS : ℝ) - (lamA : ℝ)) :=
  mm1_integral_stationary_eq hlam hmu

/-- Clamped idle weight $1 - \lambda_a / \mu_s \in [0, 1]$ for an M/M/1 queue. -/
def mm1IdleWeight (lamA muS : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 - lamA / muS)

private lemma coe_mm1IdleWeight {lamA muS : ℝ} (hlam : 0 ≤ lamA) (hmu : lamA < muS) :
    (mm1IdleWeight lamA muS : ℝ) = 1 - lamA / muS := by
  have hmu_pos : 0 < muS := lt_of_le_of_lt hlam hmu
  have hmem : 1 - lamA / muS ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hmu_pos).mpr hmu.le),
      sub_le_self 1 (div_nonneg hlam hmu_pos.le)⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

/-- Pollaczek–Khinchine stationary waiting-time law of a single-server M/M/1 queue: for
`0 ≤ lamA < muS`, the atom mixture placing mass `1 - lamA / muS` at `0` and mass `lamA / muS` on
`expMeasure (muS - lamA)`, and `0` otherwise. -/
def mm1WaitingLaw (lamA muS : ℝ) : Measure ℝ :=
  if 0 ≤ lamA ∧ lamA < muS then
    (expMeasure (muS - lamA)).atomMixture 0 (mm1IdleWeight lamA muS)
  else 0

/-- For `0 ≤ lamA < muS`, `mm1WaitingLaw lamA muS` is a probability measure. -/
theorem isProbabilityMeasure_mm1WaitingLaw {lamA muS : ℝ} (hlam : 0 ≤ lamA) (hmu : lamA < muS) :
    IsProbabilityMeasure (mm1WaitingLaw lamA muS) := by
  have _ : IsProbabilityMeasure (expMeasure (muS - lamA)) :=
    isProbabilityMeasure_expMeasure (sub_pos.mpr hmu)
  rw [mm1WaitingLaw, ite_eq_left ⟨hlam, hmu⟩]
  infer_instance

/-- Closed-form CDF of `mm1WaitingLaw lamA muS` for `0 ≤ lamA < muS`. -/
theorem cdf_mm1WaitingLaw {lamA muS : ℝ} (hlam : 0 ≤ lamA) (hmu : lamA < muS) (t : ℝ) :
    cdf (mm1WaitingLaw lamA muS) t =
      if 0 ≤ t then 1 - (lamA / muS) * Real.exp (-((muS - lamA) * t)) else 0 := by
  have hsub : 0 < muS - lamA := sub_pos.mpr hmu
  have _ : IsProbabilityMeasure (expMeasure (muS - lamA)) := isProbabilityMeasure_expMeasure hsub
  rw [mm1WaitingLaw, ite_eq_left ⟨hlam, hmu⟩, Measure.cdf_atomMixture,
    coe_mm1IdleWeight hlam hmu, cdf_expMeasure_eq hsub]
  split_ifs <;> ring

/-- Stationary total processing-delay (sojourn-time) law of a single-server FIFO M/M/1 queue:
pushforward of `(mm1WaitingLaw lamA muS).prod (expMeasure muS)` under `(w, s) ↦ w + s` when
`0 ≤ lamA < muS`, and `0` otherwise. -/
def mm1SojournLaw (lamA muS : ℝ) : Measure ℝ :=
  if 0 ≤ lamA ∧ lamA < muS then
    ((mm1WaitingLaw lamA muS).prod (expMeasure muS)).map fun p ↦ p.1 + p.2
  else 0

private lemma complex_sub_I_mul_ne_zero {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    (r : ℂ) - Complex.I * t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.zero_re] at hre
  exact hr hre

/-- **Exponential M/M/1 sojourn-time theorem (`main.tex`, line 613 and Eq.~\ref{e22})**: in the
subcritical regime `0 ≤ lamA < muS`, the stationary total processing-delay law
`mm1SojournLaw lamA muS` equals `expMeasure (muS - lamA)`. -/
theorem mm1SojournLaw_eq_expMeasure {lamA muS : ℝ} (hlam : 0 ≤ lamA) (hmu : lamA < muS) :
    mm1SojournLaw lamA muS = expMeasure (muS - lamA) := by
  have hmu_pos : 0 < muS := lt_of_le_of_lt hlam hmu
  have hsub : 0 < muS - lamA := sub_pos.mpr hmu
  have _ : IsProbabilityMeasure (mm1WaitingLaw lamA muS) :=
    isProbabilityMeasure_mm1WaitingLaw hlam hmu
  have _ : IsProbabilityMeasure (expMeasure muS) := isProbabilityMeasure_expMeasure hmu_pos
  have _ : IsProbabilityMeasure (expMeasure (muS - lamA)) := isProbabilityMeasure_expMeasure hsub
  have _ : IsProbabilityMeasure
      (((mm1WaitingLaw lamA muS).prod (expMeasure muS)).map fun p ↦ p.1 + p.2) := inferInstance
  rw [mm1SojournLaw, ite_eq_left ⟨hlam, hmu⟩]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, mm1WaitingLaw, ite_eq_left ⟨hlam, hmu⟩,
    Measure.charFun_atomMixture, coe_mm1IdleWeight hlam hmu, charFun_expMeasure hsub t,
    charFun_expMeasure hmu_pos t]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have hmu_ne : (muS : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu_pos.ne'
  have hd1 : ((muS - lamA : ℝ) : ℂ) - Complex.I * t ≠ 0 :=
    complex_sub_I_mul_ne_zero hsub.ne' t
  have hd2 : (muS : ℂ) - Complex.I * t ≠ 0 :=
    complex_sub_I_mul_ne_zero hmu_pos.ne' t
  push_cast at hd1 ⊢
  field_simp [hmu_ne, hd1, hd2]
  ring

/-- **Unconditional exponential sojourn-time law for random variables (`main.tex`, line 613 and
Eq.~\ref{e22})**: if waiting time `W` has law `mm1WaitingLaw lamA muS`, service time `S` has law
`expMeasure muS`, and `W` and `S` are independent (`0 ≤ lamA < muS`), then the total processing
delay $T_{P_m} = W + S$ is exponentially distributed with rate $\lambda_{P_m} = \mu_s - \lambda_a$.
-/
theorem mm1_stationary_sojourn_hasLaw_expMeasure {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {lamA muS : ℝ} {W S : Ω → ℝ} (hWS : IndepFun W S P)
    (hW : HasLaw W (mm1WaitingLaw lamA muS) P) (hS : HasLaw S (expMeasure muS) P)
    (hlam : 0 ≤ lamA) (hmu : lamA < muS) :
    HasLaw (fun ω ↦ W ω + S ω) (expMeasure (muS - lamA)) P := by
  have hmap : HasLaw (fun p : ℝ × ℝ ↦ p.1 + p.2)
      (((mm1WaitingLaw lamA muS).prod (expMeasure muS)).map fun p ↦ p.1 + p.2)
      ((mm1WaitingLaw lamA muS).prod (expMeasure muS)) :=
    hasLaw_map (measurable_fst.add measurable_snd).aemeasurable
  have hadd : HasLaw (fun ω ↦ W ω + S ω)
      (((mm1WaitingLaw lamA muS).prod (expMeasure muS)).map fun p ↦ p.1 + p.2) P :=
    hmap.fun_comp (hWS.hasLaw_prod hW hS)
  have heq : ((mm1WaitingLaw lamA muS).prod (expMeasure muS)).map (fun p ↦ p.1 + p.2) =
      expMeasure (muS - lamA) := by
    rw [← mm1SojournLaw_eq_expMeasure hlam hmu, mm1SojournLaw, ite_eq_left ⟨hlam, hmu⟩]
  rwa [heq] at hadd

/-- **Pollaczek–Khinchine Lindley invariance**: if `T ~ expMeasure (muS - lamA)` (the stationary
sojourn time $W + S$) and interarrival time `A ~ expMeasure lamA` are independent with
`0 < lamA < muS`, then the next customer's waiting time `W' = max 0 (T - A)` has the exact
stationary waiting-time law `mm1WaitingLaw lamA muS`. -/
theorem mm1WaitingLaw_lindley_invariant {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lamA muS : ℝ} {T A : Ω → ℝ}
    (hlam : 0 < lamA) (hmu : lamA < muS)
    (hTA : IndepFun T A P) (hT : HasLaw T (expMeasure (muS - lamA)) P)
    (hA : HasLaw A (expMeasure lamA) P) :
    HasLaw (fun ω ↦ max 0 (T ω - A ω)) (mm1WaitingLaw lamA muS) P := by
  have hmu_pos : 0 < muS := hlam.trans hmu
  have hsub : 0 < muS - lamA := sub_pos.mpr hmu
  have _ : IsProbabilityMeasure (expMeasure (muS - lamA)) := isProbabilityMeasure_expMeasure hsub
  have _ : IsProbabilityMeasure (expMeasure lamA) := isProbabilityMeasure_expMeasure hlam
  have _ : IsProbabilityMeasure (mm1WaitingLaw lamA muS) :=
    isProbabilityMeasure_mm1WaitingLaw hlam.le hmu
  have hpair : HasLaw (fun ω ↦ (T ω, A ω))
      ((expMeasure (muS - lamA)).prod (expMeasure lamA)) P := hTA.hasLaw_prod hT hA
  have hmeas_max : Measurable (fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)) :=
    measurable_const.max (measurable_fst.sub measurable_snd)
  have hlaw_map : HasLaw (fun ω ↦ max 0 (T ω - A ω))
      (((expMeasure (muS - lamA)).prod (expMeasure lamA)).map fun p ↦ max 0 (p.1 - p.2)) P :=
    (hasLaw_map hmeas_max.aemeasurable).fun_comp hpair
  suffices hμ :
      ((expMeasure (muS - lamA)).prod (expMeasure lamA)).map (fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)) =
        mm1WaitingLaw lamA muS by
    rwa [hμ] at hlaw_map
  have _ : IsProbabilityMeasure
      (((expMeasure (muS - lamA)).prod (expMeasure lamA)).map
        fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)) := inferInstance
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, map_measureReal_apply hmeas_max measurableSet_Iic, cdf_mm1WaitingLaw hlam.le hmu]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    have hpre : (fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)) ⁻¹' Iic x =
        {p : ℝ × ℝ | p.1 ≤ p.2 + x} := by
      ext ⟨t, a⟩
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, max_le_iff]
      exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hx, by linarith⟩⟩
    have hset_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 + x} :=
      measurableSet_le measurable_fst (measurable_snd.add measurable_const)
    rw [hpre, measureReal_def, Measure.prod_apply_symm hset_meas]
    have hslice (a : ℝ) :
        (expMeasure (muS - lamA)) ((fun t : ℝ ↦ (t, a)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2 + x}) =
          ENNReal.ofReal (cdf (expMeasure (muS - lamA)) (a + x)) := by
      have hset : ((fun t : ℝ ↦ (t, a)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2 + x}) = Iic (a + x) := rfl
      rw [hset, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hslice]
    have hcdf_int : Integrable (fun a ↦ cdf (expMeasure (muS - lamA)) (a + x))
        (expMeasure lamA) := by
      have hm : Measurable (fun a ↦ cdf (expMeasure (muS - lamA)) (a + x)) :=
        (monotone_cdf _).measurable.comp (measurable_id.add measurable_const)
      refine (integrable_const (1 : ℝ)).mono hm.aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _), Real.norm_eq_abs, abs_one]
      exact cdf_le_one _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hcdf_int (ae_of_all _ fun a ↦ cdf_nonneg _ _),
      ENNReal.toReal_ofReal (integral_nonneg fun a ↦ cdf_nonneg _ _),
      integral_expMeasure_eq_integral_Ioi hlam]
    have hcongr : EqOn
        (fun a : ℝ ↦ (lamA * Real.exp (-(lamA * a))) • cdf (expMeasure (muS - lamA)) (a + x))
        (fun a : ℝ ↦ lamA * Real.exp (-lamA * a) -
          (lamA * Real.exp (-((muS - lamA) * x))) * Real.exp (-muS * a)) (Ioi 0) := by
      intro a ha
      dsimp only
      have ha0 : 0 ≤ a := ha.le
      rw [smul_eq_mul, cdf_expMeasure_eq hsub, ite_eq_left (add_nonneg ha0 hx)]
      have hexp : Real.exp (-(lamA * a)) * Real.exp (-((muS - lamA) * (a + x))) =
          Real.exp (-((muS - lamA) * x)) * Real.exp (-muS * a) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hexp1 : Real.exp (-(lamA * a)) = Real.exp (-lamA * a) := by rw [neg_mul]
      calc lamA * Real.exp (-(lamA * a)) * (1 - Real.exp (-((muS - lamA) * (a + x))))
          = lamA * Real.exp (-(lamA * a)) -
              lamA * (Real.exp (-(lamA * a)) * Real.exp (-((muS - lamA) * (a + x)))) := by ring
        _ = lamA * Real.exp (-lamA * a) -
              (lamA * Real.exp (-((muS - lamA) * x))) * Real.exp (-muS * a) := by
            rw [hexp, hexp1]; ring
    have hint1 : IntegrableOn (fun a : ℝ ↦ lamA * Real.exp (-lamA * a)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul lamA
    have hint2 : IntegrableOn
        (fun a : ℝ ↦ (lamA * Real.exp (-((muS - lamA) * x))) * Real.exp (-muS * a)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hmu_pos) 0).const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul]
    have hi1 : ∫ a in Ioi (0 : ℝ), Real.exp (-lamA * a) = lamA⁻¹ := by
      have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
      simpa only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] using h
    have hi2 : ∫ a in Ioi (0 : ℝ), Real.exp (-muS * a) = muS⁻¹ := by
      have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hmu_pos) 0
      simpa only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] using h
    rw [hi1, hi2, mul_inv_cancel₀ hlam.ne']
    ring
  · rw [ite_eq_right hx]
    have hempty : (fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)) ⁻¹' Iic x = ∅ := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hx) (le_max_left 0 _)
    rw [hempty, measureReal_empty]

/-- **Eq.~\ref{e21} (`main.tex`, lines 663–666) from Eq.~\ref{e13} and Eq.~\ref{e20}**: combining
Little's Theorem $N_q = \lambda_a T_p$ with $N_q = \lambda_a / (\mu_s - \lambda_a)$ for
$\lambda_a \ne 0$ yields the mean processing delay $T_p = 1 / (\mu_s - \lambda_a)$. -/
theorem mm1_mean_sojourn_of_little_and_queue_length {Nq lamA muS Tp : ℝ}
    (hlam : lamA ≠ 0) (hLittle : Nq = lamA * Tp) (hNq : Nq = lamA / (muS - lamA)) :
    Tp = 1 / (muS - lamA) := by
  have heq : lamA * Tp = lamA * (1 / (muS - lamA)) := by
    rw [← hLittle, hNq, mul_one_div]
  exact mul_left_cancel₀ hlam heq

/-- **Eq.~\ref{e21} directly from the stationary M/M/1 sojourn-time law**: for
`0 ≤ lamA < muS`, the mean stationary sojourn time under `mm1SojournLaw lamA muS` equals
$1 / (\mu_s - \lambda_a)$. -/
theorem mm1_stationary_sojourn_mean_eq {lamA muS : ℝ} (hlam : 0 ≤ lamA) (hmu : lamA < muS) :
    ∫ x, x ∂mm1SojournLaw lamA muS = 1 / (muS - lamA) := by
  rw [mm1SojournLaw_eq_expMeasure hlam hmu, integral_id_expMeasure (sub_pos.mpr hmu), one_div]

/-- For any exponentially distributed random variable `X` with positive rate `r`, the rate equals
the reciprocal of the expected value: $r = 1 / \mathbb{E}[X]$ (`main.tex`, footnote 3, line 667). -/
private lemma exp_rate_eq_inv_mean {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {r : ℝ}
    {X : Ω → ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) :
    r = 1 / (∫ ω, X ω ∂P) := by
  rw [hX.integral_eq, integral_id_expMeasure hr, one_div, inv_inv]

/-- **Eq.~\ref{e22} (`main.tex`, lines 667–670)**: if the processing delay $T_{P_m}$ is
exponentially distributed with rate $\lambda_{P_m} > 0$, has mean $\mathbb{E}[T_{P_m}] = T_p$,
and $T_p = 1 / (\mu_s - \lambda_a)$, then
$$\lambda_{P_m} = \frac{1}{\mathbb{E}[T_{P_m}]} = \frac{1}{T_p} = \mu_s - \lambda_a.$$ -/
theorem mm1_sojourn_rate_of_exp_and_mean {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {lamPm Tp lamA muS : ℝ} {TPm : Ω → ℝ}
    (hlamPm : 0 < lamPm) (hExp : HasLaw TPm (expMeasure lamPm) P)
    (hMean : ∫ ω, TPm ω ∂P = Tp) (hTp : Tp = 1 / (muS - lamA)) :
    lamPm = 1 / (∫ ω, TPm ω ∂P) ∧ lamPm = 1 / Tp ∧ lamPm = muS - lamA := by
  have h1 : lamPm = 1 / (∫ ω, TPm ω ∂P) := exp_rate_eq_inv_mean hlamPm hExp
  have h2 : lamPm = 1 / Tp := hMean ▸ h1
  have h3 : lamPm = muS - lamA := by rw [h2, hTp, one_div_one_div]
  exact ⟨h1, h2, h3⟩

end MM1SteadyState

end Papers.arxiv_2110_12587

end
