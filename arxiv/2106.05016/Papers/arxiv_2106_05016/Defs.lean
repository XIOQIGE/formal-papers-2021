module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh-Hieu Tran, Symeon Chatzinotas, Björn
   Ottersten, "Satellite- and Cache-assisted UAV: A Joint Cache Placement, Resource Allocation,
   and Trajectory Optimization for 6G Aerial Networks", arXiv:2106.05016 (v1),
   https://arxiv.org/abs/2106.05016. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Zipf.Finite

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# System Model, Problem Formulation, and Expected Access Rate Lower Bound

This module formalizes Section II ("System Model and Problem Formulation") of
Dinh-Hieu Tran, Symeon Chatzinotas, and Björn Ottersten, *"Satellite- and Cache-assisted UAV:
A Joint Cache Placement, Resource Allocation, and Trajectory Optimization for 6G Aerial
Networks"*, arXiv:2106.05016 (v1), including a measure-theoretic proof of Lemma 1 in Lean with
standard axioms.

## Main declarations

### Section II-A: Caching Model
* `EuclideanPlane`: horizontal Cartesian coordinate plane $\mathbb{R}^2$
  (`EuclideanSpace ℝ (Fin 2)`).
* `zipfNormalizer`: the finite Zipf normalizing sum $\sum_{i=1}^F i^{-\varrho}$, wrapping
  `TauCeti.Probability.finiteZipfNormalizer`.
* `zipfProb`: the Zipf content request probability
  $P_{k,f} = f^{-\varrho} / \sum_{i=1}^F i^{-\varrho}$ for 0-indexed file $f \in \mathrm{Fin}\, F$
  (corresponding to 1-indexed rank $f + 1 \in \{1, \dots, F\}$).
* `sum_zipfProb_eq_one`: the probabilities `zipfProb F ϱ f` sum to $1$ over `Fin F` when $0 < F$.
* `zipfProb_antitone`, `zipfProb_strictAnti`: popularity decreases with content rank for
  $\varrho \ge 0$ (strictly for $\varrho > 0$).
* `IsBinaryCachePlacement`, `IsRelaxedCachePlacement`, `IsCacheCapacityFeasible`: binary cache
  placement $\eta_f \in \{0, 1\}$, continuous relaxation $\eta_f \in [0, 1]$, and storage capacity
  constraint $\sum_{f=1}^F \eta_f \le S$.

### Section II-B: Channel Model & Lemma 1
* `maxSlotDist`, `IsTrajectoryFeasible`: per-slot travel bound $\delta_d = V_{\max} \delta_t$,
  step displacement constraint $\|\mathbf{q}_n - \mathbf{q}_{n-1}\| \le \delta_d$, and boundary
  conditions $\mathbf{q}_0 = \mathbf{q}_{\mathrm{I}}$, $\mathbf{q}_N = \mathbf{q}_{\mathrm{F}}$.
* `uavGuSqDist`, `uavGuDist`, `convexOn_uavGuSqDist`, `concaveOn_rpow_two_div`: squared and
  Euclidean 3D distance $d_{2k}^n = \sqrt{H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2}$ between the
  UAV at altitude $H_u$ and ground user $k$, convexity in $\mathbf{q}_n$, and concavity of
  $\nu \mapsto \nu^{2/\alpha}$ on $[0, \infty)$ for $\alpha \ge 2$.
* `backhaulChannelCoeff`, `satelliteOrbitalVelocity`: LoS satellite-to-UAV channel coefficient
  $h_{1k}^n = \beta_0 (d_{1k}^n)^{-\alpha}$ and circular orbital speed
  $v_s = \sqrt{G M / (R_e + H_s)}$.
* `largeScaleFading`, `ricianSmallScaleFading`, `accessChannelCoeff`, `receivedSignal`:
  UAV-to-GU large-scale path loss $\beta_{2k}^n$, Rician small-scale fading $\tilde{h}_{2k}^n$,
  composite access channel coefficient $h_{2k}^n$, and baseband received signal $y_{ik}^n$.
* `backhaulSnr`, `backhaulPathLossSnr`, `accessSnr`, `backhaulRate`, `accessRate`:
  instantaneous signal-to-noise ratios $\Gamma_{1k}^n, \Gamma_{2k}^n$ and Shannon rates
  $r_{1k}^n, r_{2k}^n$.
* `expSnrRateParam`, `expectedAccessRate`, `expectedLogSnr`, `accessRateLowerBound`:
  rate parameter $\lambda_Z = \zeta_{1k} / (p_{2k}^n \beta_0)$ of the exponentially distributed
  access SNR $Z = \Gamma_{2k}^n$, expected access rate
  $\mathbb{E}[r_{2k}^n] = b_{2k}^n B_{2k} \int \log_2(1 + z)\, d\mathrm{Exp}(\lambda_Z)$,
  logarithmic expectation $\mathbb{E}_Z[\ln Z]$, and analytical lower bound $\bar{r}_{2k}^n$.
* `logTwoOneAddExp`, `convexOn_logTwoOneAddExp`, `jensen_logTwoOneAddExp_expMeasure`:
  convexity of $u \mapsto \log_2(1 + e^u)$ on $\mathbb{R}$ and Jensen's inequality against
  `ProbabilityTheory.expMeasure`.
* `expectedLogSnr_eq`, `exp_expectedLogSnr_expSnrRateParam`: closed-form logarithmic moment
  $\mathbb{E}_Z[\ln Z] = -E - \ln \lambda_Z$ via `TauCeti.Probability.integral_log_expMeasure`.
* `accessRateLowerBound_le_expectedAccessRate`: **Lemma 1**, proving
  $\bar{r}_{2k}^n \le \mathbb{E}[r_{2k}^n]$.

### Section II-B & II-C: Bandwidth, Power, Throughput & Problem $\mathcal{P}_1$
* `IsBandwidthAllocationFeasible`, `IsPowerAllocationFeasible`: access-link bandwidth and power
  budget constraints.
* `slotWindowSum`, `userThroughput`, `minUserThroughput`: cumulative per-user throughput
  $\Upsilon_{2k}$ over cached ($n \ge n_{1k}$) and uncached ($n \ge n_{2k} + 1$) delivery windows,
  and worst-case user throughput $\min_{k \in \mathcal{K}} \Upsilon_{2k}$.
* `IsBackhaulDelivered`, `P1DecisionVars`, `IsP1Feasible`: satellite-to-UAV backhaul delivery
  requirement and joint feasibility predicate for the mixed-integer non-linear program
  $\mathcal{P}_1$.

## Source correspondence

* Eq. (1) ($P_{k,f}$ and normalization):
  `zipfNormalizer`, `zipfProb`, `sum_zipfProb_eq_one`
* Eq. (2) ($\sum_{f \in \mathcal{F}} \eta_f \le S$):
  `IsCacheCapacityFeasible`
* Eq. (3) ($\|\mathbf{q}_n - \mathbf{q}_{n-1}\| \le \delta_d = V_{\max}\delta_t$):
  `maxSlotDist`, `IsTrajectoryFeasible`
* Eq. (4) ($\mathbf{q}_0 = \mathbf{q}_{\mathrm{I}}, \mathbf{q}_N = \mathbf{q}_{\mathrm{F}}$):
  `IsTrajectoryFeasible`
* Eq. (5) ($d_{2k}^n = \sqrt{H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2}$):
  `uavGuSqDist`, `uavGuDist`, `convexOn_uavGuSqDist`
* Section II-B ($h_{1k}^n = \beta_0 (d_{1k}^n)^{-\alpha}$):
  `backhaulChannelCoeff`
* Eq. (6) ($v_s = \sqrt{GM/(R_e + H_s)}$):
  `satelliteOrbitalVelocity`
* Eq. (7) ($h_{2k}^n = \sqrt{\beta_{2k}^n}\tilde{h}_{2k}^n$):
  `accessChannelCoeff`
* Eq. (8) ($\beta_{2k}^n = \beta_0 / (H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2}$):
  `largeScaleFading`, `largeScaleFading_eq_mul_rpow_uavGuDist`
* Eq. (9) (Rician small-scale fading $\tilde{h}_{2k}^n$):
  `ricianSmallScaleFading`, `ricianPowerWeights_sum_eq_one`
* Eq. (10) ($y_{ik}^n = \sqrt{p_{ik}^n} h_{ik}^n x_{ik}^n + n_0$):
  `receivedSignal`
* Eq. (11) ($r_{1k}^n = B_{1k} \log_2(1 + \Gamma_{1k}^n)$):
  `backhaulSnr`, `backhaulPathLossSnr`, `backhaulRate`
* Eq. (12) ($r_{2k}^n = b_{2k}^n B_{2k} \log_2(1 + \Gamma_{2k}^n)$):
  `accessSnr`, `accessRate`
* Eq. (13) ($\mathbb{E}[r_{2k}^n]$):
  `expSnrRateParam`, `expectedAccessRate`
* Lemma 1, Eq. (14) ($\bar{r}_{2k}^n \le \mathbb{E}[r_{2k}^n]$):
  `accessRateLowerBound`, `accessRateLowerBound_le_expectedAccessRate`
* Eq. (15) (Jensen's inequality for $\log_2(1 + e^u)$):
  `logTwoOneAddExp`, `convexOn_logTwoOneAddExp`, `jensen_logTwoOneAddExp_expMeasure`
* Eq. (16) ($\mathbb{E}_Z[\ln Z] = -\ln \lambda_Z - E$):
  `expectedLogSnr`, `expectedLogSnr_eq`, `exp_expectedLogSnr_expSnrRateParam`
* Eqs. (17)–(18) (bandwidth allocation constraints):
  `IsBandwidthAllocationFeasible`
* Eq. (19) (cumulative user throughput $\Upsilon_{2k}$):
  `slotWindowSum`, `userThroughput`
* Problem $\mathcal{P}_1$, Eqs. (20a)–(20i):
  `minUserThroughput`, `IsBackhaulDelivered`, `P1DecisionVars`, `IsP1Feasible`
-/

public section

open MeasureTheory ProbabilityTheory Set Real

namespace Papers.arxiv_2106_05016

/-! ### Section II-A: Horizontal Coordinate Plane and Zipf Caching Model -/

/-- The horizontal Cartesian coordinate plane $\mathbb{R}^2$ used for UAV and ground user
locations. -/
abbrev EuclideanPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- The finite Zipf normalizing sum $\sum_{i=1}^F i^{-\varrho}$ over a catalog of $F$ contents with
skewness parameter $\varrho$. -/
noncomputable def zipfNormalizer (F : ℕ) (ϱ : ℝ) : ℝ :=
  TauCeti.Probability.finiteZipfNormalizer F ϱ

/-- Unfolding lemma expressing `zipfNormalizer` as the explicit sum over `Finset.Icc 1 F`. -/
theorem zipfNormalizer_def (F : ℕ) (ϱ : ℝ) :
    zipfNormalizer F ϱ = ∑ i ∈ Finset.Icc 1 F, (i : ℝ) ^ (-ϱ) := by
  exact TauCeti.Probability.finiteZipfNormalizer_def F ϱ

/-- The Zipf normalizer is strictly positive whenever the catalog has at least one content. -/
theorem zipfNormalizer_pos {F : ℕ} (hF : 0 < F) (ϱ : ℝ) : 0 < zipfNormalizer F ϱ :=
  TauCeti.Probability.finiteZipfNormalizer_pos hF ϱ

/-- The Zipf normalizer is always nonnegative. -/
theorem zipfNormalizer_nonneg (F : ℕ) (ϱ : ℝ) : 0 ≤ zipfNormalizer F ϱ :=
  TauCeti.Probability.finiteZipfNormalizer_nonneg F ϱ

/-- The Zipf request probability $P_{k,f} = (f + 1)^{-\varrho} / \sum_{i=1}^F i^{-\varrho}$ for
0-indexed content $f \in \mathrm{Fin}\, F$ (corresponding to 1-indexed rank $f + 1$). -/
noncomputable def zipfProb (F : ℕ) (ϱ : ℝ) (f : Fin F) : ℝ :=
  ((f.val + 1 : ℕ) : ℝ) ^ (-ϱ) / zipfNormalizer F ϱ

/-- Unfolding lemma for `zipfProb`. -/
theorem zipfProb_def (F : ℕ) (ϱ : ℝ) (f : Fin F) :
    zipfProb F ϱ f = ((f.val + 1 : ℕ) : ℝ) ^ (-ϱ) / zipfNormalizer F ϱ := by
  rfl

/-- `zipfProb F ϱ f` agrees with the real singleton mass of `TauCeti.Probability.finiteZipfMeasure`
at the 1-indexed content rank `f.val + 1`. -/
theorem zipfProb_eq_finiteZipfMeasure_real {F : ℕ} (ϱ : ℝ) (f : Fin F) :
    zipfProb F ϱ f = (TauCeti.Probability.finiteZipfMeasure F ϱ).real {f.val + 1} := by
  have hmem : f.val + 1 ∈ Finset.Icc 1 F :=
    Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 f.val, Nat.succ_le_of_lt f.isLt⟩
  rw [TauCeti.Probability.finiteZipfMeasure_real_singleton, ite_eq_left hmem, zipfProb_def,
    zipfNormalizer]

/-- Every Zipf request probability in a catalog of size $F$ is strictly positive. -/
theorem zipfProb_pos {F : ℕ} (ϱ : ℝ) (f : Fin F) : 0 < zipfProb F ϱ f := by
  have hF : 0 < F := Nat.zero_lt_of_lt f.isLt
  have hrank : (0 : ℝ) < ((f.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos f.val
  exact div_pos (Real.rpow_pos_of_pos hrank (-ϱ)) (zipfNormalizer_pos hF ϱ)

/-- Every Zipf request probability is nonnegative. -/
theorem zipfProb_nonneg {F : ℕ} (ϱ : ℝ) (f : Fin F) : 0 ≤ zipfProb F ϱ f :=
  (zipfProb_pos ϱ f).le

/-- The sum of the unnormalized Zipf weights over `Fin F` equals `zipfNormalizer F ϱ`. -/
theorem sum_zipfWeight_eq_zipfNormalizer (F : ℕ) (ϱ : ℝ) :
    (∑ f : Fin F, ((f.val + 1 : ℕ) : ℝ) ^ (-ϱ)) = zipfNormalizer F ϱ := by
  rw [zipfNormalizer_def]
  refine Finset.sum_bij (fun (f : Fin F) _ ↦ f.val + 1) ?_ ?_ ?_ ?_
  · intro f _
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 f.val, Nat.succ_le_of_lt f.isLt⟩
  · intro f₁ _ f₂ _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiF⟩
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hi1⟩
  · intro f _
    rfl

/-- The Zipf content request probabilities sum to $1$ across all $F > 0$ contents. -/
theorem sum_zipfProb_eq_one {F : ℕ} (hF : 0 < F) (ϱ : ℝ) :
    ∑ f : Fin F, zipfProb F ϱ f = 1 := by
  simp only [zipfProb_def, ← Finset.sum_div, sum_zipfWeight_eq_zipfNormalizer]
  exact div_self (zipfNormalizer_pos hF ϱ).ne'

/-- For a nonnegative skewness exponent $\varrho \ge 0$, `zipfProb F ϱ` is antitone in the content
index: higher-ranked (smaller-index) files have larger or equal request probability. -/
theorem zipfProb_antitone {F : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ) : Antitone (zipfProb F ϱ) := by
  intro f₁ f₂ hf
  rw [zipfProb_def, zipfProb_def]
  refine div_le_div_of_nonneg_right ?_ (zipfNormalizer_nonneg F ϱ)
  have h1 : (0 : ℝ) < ((f₁.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos f₁.val
  have h12 : ((f₁.val + 1 : ℕ) : ℝ) ≤ ((f₂.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Fin.le_def.mp hf) 1
  exact Real.rpow_le_rpow_of_nonpos h1 h12 (neg_nonpos.mpr hϱ)

/-- For a strictly positive skewness exponent $\varrho > 0$, `zipfProb F ϱ` is strictly antitone
in the content index. -/
theorem zipfProb_strictAnti {F : ℕ} {ϱ : ℝ} (hϱ : 0 < ϱ) : StrictAnti (zipfProb F ϱ) := by
  intro f₁ f₂ hf
  have hF : 0 < F := Nat.zero_lt_of_lt f₂.isLt
  rw [zipfProb_def, zipfProb_def]
  refine div_lt_div_of_pos_right ?_ (zipfNormalizer_pos hF ϱ)
  have h1 : (0 : ℝ) < ((f₁.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos f₁.val
  have h12 : ((f₁.val + 1 : ℕ) : ℝ) < ((f₂.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right (Fin.lt_def.mp hf) 1
  exact Real.rpow_lt_rpow_of_neg h1 h12 (neg_lt_zero.mpr hϱ)

/-- Binary cache placement constraint: each content $f$ has indicator $\eta_f \in \{0, 1\}$. -/
def IsBinaryCachePlacement {F : ℕ} (η : Fin F → ℝ) : Prop :=
  ∀ f : Fin F, η f = 0 ∨ η f = 1

/-- Unfolding equivalence for `IsBinaryCachePlacement`. -/
@[simp]
theorem isBinaryCachePlacement_iff {F : ℕ} {η : Fin F → ℝ} :
    IsBinaryCachePlacement η ↔ ∀ f : Fin F, η f = 0 ∨ η f = 1 :=
  Iff.rfl

/-- Continuously relaxed cache placement constraint: each content $f$ has $\eta_f \in [0, 1]$. -/
def IsRelaxedCachePlacement {F : ℕ} (η : Fin F → ℝ) : Prop :=
  ∀ f : Fin F, 0 ≤ η f ∧ η f ≤ 1

/-- Unfolding equivalence for `IsRelaxedCachePlacement`. -/
@[simp]
theorem isRelaxedCachePlacement_iff {F : ℕ} {η : Fin F → ℝ} :
    IsRelaxedCachePlacement η ↔ ∀ f : Fin F, 0 ≤ η f ∧ η f ≤ 1 :=
  Iff.rfl

/-- Every binary cache placement vector satisfies the relaxed cache placement constraint. -/
theorem IsBinaryCachePlacement.isRelaxedCachePlacement {F : ℕ} {η : Fin F → ℝ}
    (hη : IsBinaryCachePlacement η) : IsRelaxedCachePlacement η := by
  intro f
  rcases hη f with h0 | h1
  · rw [h0]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]
    exact ⟨zero_le_one, le_rfl⟩

/-- UAV cache storage capacity constraint $\sum_{f \in \mathcal{F}} \eta_f \le S$. -/
def IsCacheCapacityFeasible {F : ℕ} (S : ℝ) (η : Fin F → ℝ) : Prop :=
  ∑ f : Fin F, η f ≤ S

/-- Unfolding equivalence for `IsCacheCapacityFeasible`. -/
@[simp]
theorem isCacheCapacityFeasible_iff {F : ℕ} {S : ℝ} {η : Fin F → ℝ} :
    IsCacheCapacityFeasible S η ↔ ∑ f : Fin F, η f ≤ S :=
  Iff.rfl

/-! ### Section II-B: UAV Trajectory, 3D Distance, and Channel Model -/

/-- Maximum horizontal distance $\delta_d = V_{\max} \delta_t$ that the UAV can travel within a
single time slot of duration $\delta_t$ at maximum speed $V_{\max}$. -/
def maxSlotDist (V_max δ_t : ℝ) : ℝ :=
  V_max * δ_t

/-- Unfolding lemma for `maxSlotDist`. -/
@[simp]
theorem maxSlotDist_def (V_max δ_t : ℝ) : maxSlotDist V_max δ_t = V_max * δ_t := by
  rfl

/-- The maximum per-slot distance is nonnegative whenever the maximum speed and slot duration are
nonnegative. -/
theorem maxSlotDist_nonneg {V_max δ_t : ℝ} (hV : 0 ≤ V_max) (hδ : 0 ≤ δ_t) :
    0 ≤ maxSlotDist V_max δ_t :=
  mul_nonneg hV hδ

/-- UAV trajectory feasibility over $N$ time slots (indexed by $0, \dots, N$): each step
displacement satisfies $\|\mathbf{q}_{n+1} - \mathbf{q}_n\| \le \delta_d$, the initial position is
$\mathbf{q}_0 = \mathbf{q}_{\mathrm{I}}$, and the final position is
$\mathbf{q}_N = \mathbf{q}_{\mathrm{F}}$. -/
def IsTrajectoryFeasible {N : ℕ} (q_I q_F : EuclideanPlane) (δ_d : ℝ)
    (q : Fin (N + 1) → EuclideanPlane) : Prop :=
  (∀ n : Fin N, ‖q n.succ - q n.castSucc‖ ≤ δ_d) ∧ q 0 = q_I ∧ q (Fin.last N) = q_F

/-- Unfolding equivalence for `IsTrajectoryFeasible`. -/
@[simp]
theorem isTrajectoryFeasible_iff {N : ℕ} {q_I q_F : EuclideanPlane} {δ_d : ℝ}
    {q : Fin (N + 1) → EuclideanPlane} :
    IsTrajectoryFeasible q_I q_F δ_d q ↔
      (∀ n : Fin N, ‖q n.succ - q n.castSucc‖ ≤ δ_d) ∧ q 0 = q_I ∧ q (Fin.last N) = q_F :=
  Iff.rfl

/-- Squared 3D Euclidean distance $H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2$ between the UAV at
altitude $H_u$ and horizontal location $\mathbf{q}_n$ and ground user $k$ at $\mathbf{w}_k$. -/
noncomputable def uavGuSqDist (H_u : ℝ) (q_n w_k : EuclideanPlane) : ℝ :=
  H_u ^ 2 + ‖q_n - w_k‖ ^ 2

/-- Unfolding lemma for `uavGuSqDist`. -/
theorem uavGuSqDist_def (H_u : ℝ) (q_n w_k : EuclideanPlane) :
    uavGuSqDist H_u q_n w_k = H_u ^ 2 + ‖q_n - w_k‖ ^ 2 := by
  rfl

/-- The squared UAV-to-GU distance is always nonnegative. -/
theorem uavGuSqDist_nonneg (H_u : ℝ) (q_n w_k : EuclideanPlane) :
    0 ≤ uavGuSqDist H_u q_n w_k :=
  add_nonneg (sq_nonneg H_u) (sq_nonneg ‖q_n - w_k‖)

/-- The squared UAV-to-GU distance is strictly positive whenever the UAV altitude $H_u$ is
nonzero. -/
theorem uavGuSqDist_pos {H_u : ℝ} (hH : H_u ≠ 0) (q_n w_k : EuclideanPlane) :
    0 < uavGuSqDist H_u q_n w_k :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hH) (sq_nonneg ‖q_n - w_k‖)

/-- The squared altitude $H_u^2$ is at most `uavGuSqDist H_u q_n w_k`. -/
theorem sq_altitude_le_uavGuSqDist (H_u : ℝ) (q_n w_k : EuclideanPlane) :
    H_u ^ 2 ≤ uavGuSqDist H_u q_n w_k :=
  le_add_of_nonneg_right (sq_nonneg ‖q_n - w_k‖)

/-- The squared horizontal distance $\|\mathbf{q}_n - \mathbf{w}_k\|^2$ is at most
`uavGuSqDist H_u q_n w_k`. -/
theorem sq_horiz_le_uavGuSqDist (H_u : ℝ) (q_n w_k : EuclideanPlane) :
    ‖q_n - w_k‖ ^ 2 ≤ uavGuSqDist H_u q_n w_k :=
  le_add_of_nonneg_left (sq_nonneg H_u)

/-- For fixed UAV altitude $H_u$ and ground user location $\mathbf{w}_k$, the squared 3D distance
$\mathbf{q}_n \mapsto H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2$ is convex on $\mathbb{R}^2$. -/
theorem convexOn_uavGuSqDist (H_u : ℝ) (w_k : EuclideanPlane) :
    ConvexOn ℝ Set.univ (fun q_n : EuclideanPlane ↦ uavGuSqDist H_u q_n w_k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsub : a • x + b • y - w_k = a • (x - w_k) + b • (y - w_k) := by
    calc a • x + b • y - w_k = a • x + b • y - (a + b) • w_k := by rw [hab, one_smul]
      _ = a • (x - w_k) + b • (y - w_k) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖a • x + b • y - w_k‖ ≤ a * ‖x - w_k‖ + b * ‖y - w_k‖ := by
    rw [hsub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h0 : 0 ≤ a * ‖x - w_k‖ + b * ‖y - w_k‖ :=
    add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _))
  have hsq : ‖a • x + b • y - w_k‖ ^ 2 ≤ (a * ‖x - w_k‖ + b * ‖y - w_k‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a • x + b • y - w_k), h0]) hnorm
  have hquad : (a * ‖x - w_k‖ + b * ‖y - w_k‖) ^ 2 ≤ a * ‖x - w_k‖ ^ 2 + b * ‖y - w_k‖ ^ 2 := by
    obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
    have hnn : 0 ≤ (1 - b) * b * (‖x - w_k‖ - ‖y - w_k‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith [show (1 - b) * ‖x - w_k‖ ^ 2 + b * ‖y - w_k‖ ^ 2 -
        ((1 - b) * ‖x - w_k‖ + b * ‖y - w_k‖) ^ 2 =
        (1 - b) * b * (‖x - w_k‖ - ‖y - w_k‖) ^ 2 by ring]
  have hH : H_u ^ 2 = a * H_u ^ 2 + b * H_u ^ 2 := by
    calc H_u ^ 2 = (a + b) * H_u ^ 2 := by rw [hab, one_mul]
      _ = a * H_u ^ 2 + b * H_u ^ 2 := by ring
  simp only [uavGuSqDist_def, smul_eq_mul]
  linarith [hsq.trans hquad]

/-- For $\alpha \ge 2$, $\nu \mapsto \nu^{2/\alpha}$ is concave on $[0, \infty)$. -/
theorem concaveOn_rpow_two_div {α : ℝ} (hα : 2 ≤ α) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun ν : ℝ ↦ ν ^ (2 / α)) :=
  Real.concaveOn_rpow (div_nonneg zero_le_two (by linarith)) ((div_le_one (by linarith)).mpr hα)

/-- Euclidean 3D distance $d_{2k}^n = \sqrt{H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2}$ between the
UAV and ground user $k$. -/
noncomputable def uavGuDist (H_u : ℝ) (q_n w_k : EuclideanPlane) : ℝ :=
  Real.sqrt (uavGuSqDist H_u q_n w_k)

/-- Unfolding lemma for `uavGuDist`. -/
theorem uavGuDist_def (H_u : ℝ) (q_n w_k : EuclideanPlane) :
    uavGuDist H_u q_n w_k = Real.sqrt (H_u ^ 2 + ‖q_n - w_k‖ ^ 2) := by
  rfl

/-- The UAV-to-GU Euclidean distance is nonnegative. -/
theorem uavGuDist_nonneg (H_u : ℝ) (q_n w_k : EuclideanPlane) :
    0 ≤ uavGuDist H_u q_n w_k :=
  Real.sqrt_nonneg _

/-- The UAV-to-GU Euclidean distance is strictly positive whenever $H_u \ne 0$. -/
theorem uavGuDist_pos {H_u : ℝ} (hH : H_u ≠ 0) (q_n w_k : EuclideanPlane) :
    0 < uavGuDist H_u q_n w_k :=
  Real.sqrt_pos_of_pos (uavGuSqDist_pos hH q_n w_k)

/-- Squaring `uavGuDist` recovers `uavGuSqDist`. -/
@[simp]
theorem sq_uavGuDist (H_u : ℝ) (q_n w_k : EuclideanPlane) :
    uavGuDist H_u q_n w_k ^ 2 = uavGuSqDist H_u q_n w_k :=
  Real.sq_sqrt (uavGuSqDist_nonneg H_u q_n w_k)

/-- The 3D UAV-to-GU distance is bounded below by the absolute UAV altitude $|H_u|$. -/
theorem abs_altitude_le_uavGuDist (H_u : ℝ) (q_n w_k : EuclideanPlane) :
    |H_u| ≤ uavGuDist H_u q_n w_k := by
  rw [← Real.sqrt_sq_eq_abs, uavGuDist]
  exact Real.sqrt_le_sqrt (sq_altitude_le_uavGuSqDist H_u q_n w_k)

/-- The 3D UAV-to-GU distance is bounded below by the horizontal distance
$\|\mathbf{q}_n - \mathbf{w}_k\|$. -/
theorem norm_sub_le_uavGuDist (H_u : ℝ) (q_n w_k : EuclideanPlane) :
    ‖q_n - w_k‖ ≤ uavGuDist H_u q_n w_k := by
  rw [← Real.sqrt_sq (norm_nonneg (q_n - w_k)), uavGuDist]
  exact Real.sqrt_le_sqrt (sq_horiz_le_uavGuSqDist H_u q_n w_k)

/-- Line-of-sight satellite-to-UAV backhaul channel coefficient
$h_{1k}^n = \beta_0 (d_{1k}^n)^{-\alpha}$. -/
noncomputable def backhaulChannelCoeff (β₀ d_1k α : ℝ) : ℝ :=
  β₀ * d_1k ^ (-α)

/-- Unfolding lemma for `backhaulChannelCoeff`. -/
theorem backhaulChannelCoeff_def (β₀ d_1k α : ℝ) :
    backhaulChannelCoeff β₀ d_1k α = β₀ * d_1k ^ (-α) := by
  rfl

/-- The backhaul channel coefficient is strictly positive for positive reference gain $\beta_0$ and
distance $d_{1k}$. -/
theorem backhaulChannelCoeff_pos {β₀ d_1k : ℝ} (hβ : 0 < β₀) (hd : 0 < d_1k) (α : ℝ) :
    0 < backhaulChannelCoeff β₀ d_1k α :=
  mul_pos hβ (Real.rpow_pos_of_pos hd (-α))

/-- Circular orbital velocity $v_s = \sqrt{G M / (R_e + H_s)}$ of the LEO satellite at altitude
$H_s$ above Earth radius $R_e$. -/
noncomputable def satelliteOrbitalVelocity (G M R_e H_s : ℝ) : ℝ :=
  Real.sqrt (G * M / (R_e + H_s))

/-- Unfolding lemma for `satelliteOrbitalVelocity`. -/
theorem satelliteOrbitalVelocity_def (G M R_e H_s : ℝ) :
    satelliteOrbitalVelocity G M R_e H_s = Real.sqrt (G * M / (R_e + H_s)) := by
  rfl

/-- The satellite orbital velocity is strictly positive for positive gravitational parameter
$G, M > 0$ and orbital radius $R_e + H_s > 0$. -/
theorem satelliteOrbitalVelocity_pos {G M R_e H_s : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hR : 0 < R_e + H_s) : 0 < satelliteOrbitalVelocity G M R_e H_s :=
  Real.sqrt_pos_of_pos (div_pos (mul_pos hG hM) hR)

/-- Squaring `satelliteOrbitalVelocity` recovers $G M / (R_e + H_s)$ when the parameters are
nonnegative. -/
theorem sq_satelliteOrbitalVelocity {G M R_e H_s : ℝ} (hGM : 0 ≤ G * M) (hR : 0 ≤ R_e + H_s) :
    satelliteOrbitalVelocity G M R_e H_s ^ 2 = G * M / (R_e + H_s) :=
  Real.sq_sqrt (div_nonneg hGM hR)

/-- Large-scale fading power gain
$\beta_{2k}^n = \beta_0 / (H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha / 2}$ on the
UAV-to-GU access link. -/
noncomputable def largeScaleFading (β₀ H_u α : ℝ) (q_n w_k : EuclideanPlane) : ℝ :=
  β₀ / (uavGuSqDist H_u q_n w_k) ^ (α / 2)

/-- Unfolding lemma for `largeScaleFading`. -/
theorem largeScaleFading_def (β₀ H_u α : ℝ) (q_n w_k : EuclideanPlane) :
    largeScaleFading β₀ H_u α q_n w_k = β₀ / (uavGuSqDist H_u q_n w_k) ^ (α / 2) := by
  rfl

/-- The large-scale fading gain is strictly positive for $\beta_0 > 0$ and $H_u \ne 0$. -/
theorem largeScaleFading_pos {β₀ H_u : ℝ} (hβ : 0 < β₀) (hH : H_u ≠ 0) (α : ℝ)
    (q_n w_k : EuclideanPlane) : 0 < largeScaleFading β₀ H_u α q_n w_k :=
  div_pos hβ (Real.rpow_pos_of_pos (uavGuSqDist_pos hH q_n w_k) (α / 2))

/-- Algebraic identity equating the two forms of large-scale fading:
$\beta_0 / (H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2} =
\beta_0 (d_{2k}^n)^{-\alpha}$. -/
theorem largeScaleFading_eq_mul_rpow_uavGuDist (β₀ : ℝ) {H_u : ℝ} (hH : H_u ≠ 0) (α : ℝ)
    (q_n w_k : EuclideanPlane) :
    largeScaleFading β₀ H_u α q_n w_k = β₀ * (uavGuDist H_u q_n w_k) ^ (-α) := by
  have hsq : 0 < uavGuSqDist H_u q_n w_k := uavGuSqDist_pos hH q_n w_k
  rw [largeScaleFading_def, uavGuDist, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hsq.le, show (1 / 2 : ℝ) * -α = -(α / 2) by ring,
    Real.rpow_neg hsq.le, div_eq_mul_inv]

/-- Rician small-scale fading channel coefficient
$\tilde{h}_{2k}^n = \sqrt{K / (1 + K)}\,\bar{h}_{2k}^n + \sqrt{1 / (1 + K)}\,\hat{h}_{2k}^n$
combining line-of-sight component $\bar{h}_{2k}^n$ and Rayleigh non-line-of-sight component
$\hat{h}_{2k}^n$ with Rician factor $K \ge 0$. -/
noncomputable def ricianSmallScaleFading (K : ℝ) (h_bar h_hat : ℂ) : ℂ :=
  (Real.sqrt (K / (1 + K)) : ℂ) * h_bar + (Real.sqrt (1 / (1 + K)) : ℂ) * h_hat

/-- Unfolding lemma for `ricianSmallScaleFading`. -/
theorem ricianSmallScaleFading_def (K : ℝ) (h_bar h_hat : ℂ) :
    ricianSmallScaleFading K h_bar h_hat =
      (Real.sqrt (K / (1 + K)) : ℂ) * h_bar + (Real.sqrt (1 / (1 + K)) : ℂ) * h_hat := by
  rfl

/-- The Rician LoS and NLoS power weights $K / (1 + K)$ and $1 / (1 + K)$ sum to $1$ whenever
$1 + K \ne 0$ (in particular for $K \ge 0$). -/
theorem ricianPowerWeights_sum_eq_one {K : ℝ} (hK : 0 ≤ K) :
    K / (1 + K) + 1 / (1 + K) = 1 := by
  have hpos : 0 < 1 + K := by linarith
  rw [← add_div, add_comm K 1, div_self hpos.ne']

/-- The sum of the squares of the Rician amplitude weights equals $1$ for $K \ge 0$, ensuring unit
mean power $\mathbb{E}[|\tilde{h}_{2k}^n|^2] = 1$ for uncorrelated unit-power components. -/
theorem ricianAmplitudeWeights_sq_sum_eq_one {K : ℝ} (hK : 0 ≤ K) :
    Real.sqrt (K / (1 + K)) ^ 2 + Real.sqrt (1 / (1 + K)) ^ 2 = 1 := by
  have hpos : 0 ≤ 1 + K := by linarith
  rw [Real.sq_sqrt (div_nonneg hK hpos), Real.sq_sqrt (div_nonneg zero_le_one hpos)]
  exact ricianPowerWeights_sum_eq_one hK

/-- Composite UAV-to-GU access channel coefficient
$h_{2k}^n = \sqrt{\beta_{2k}^n}\,\tilde{h}_{2k}^n$. -/
noncomputable def accessChannelCoeff (β_2k : ℝ) (h_tilde : ℂ) : ℂ :=
  (Real.sqrt β_2k : ℂ) * h_tilde

/-- Unfolding lemma for `accessChannelCoeff`. -/
theorem accessChannelCoeff_def (β_2k : ℝ) (h_tilde : ℂ) :
    accessChannelCoeff β_2k h_tilde = (Real.sqrt β_2k : ℂ) * h_tilde := by
  rfl

/-- Baseband received signal $y_{ik}^n = \sqrt{p_{ik}^n}\,h_{ik}^n x_{ik}^n + n_0$ on link
$i \in \{1, 2\}$. -/
noncomputable def receivedSignal (p_ik : ℝ) (h_ik x_ik n_0 : ℂ) : ℂ :=
  (Real.sqrt p_ik : ℂ) * h_ik * x_ik + n_0

/-- Unfolding lemma for `receivedSignal`. -/
theorem receivedSignal_def (p_ik : ℝ) (h_ik x_ik n_0 : ℂ) :
    receivedSignal p_ik h_ik x_ik n_0 = (Real.sqrt p_ik : ℂ) * h_ik * x_ik + n_0 := by
  rfl

/-- Satellite-to-UAV backhaul signal-to-noise ratio
$\Gamma_{1k}^n = p_{1k}^n |h_{1k}^n|^2 / \sigma^2$. -/
noncomputable def backhaulSnr (p_1k h_1k σ_sq : ℝ) : ℝ :=
  p_1k * h_1k ^ 2 / σ_sq

/-- Unfolding lemma for `backhaulSnr`. -/
theorem backhaulSnr_def (p_1k h_1k σ_sq : ℝ) :
    backhaulSnr p_1k h_1k σ_sq = p_1k * h_1k ^ 2 / σ_sq := by
  rfl

/-- Backhaul SNR form $p_{1k}^n \beta_0 / ((d_{1k}^n)^\alpha \sigma^2)$ used in the backhaul
delivery constraint of problem $\mathcal{P}_1$. -/
noncomputable def backhaulPathLossSnr (p_1k β₀ d_1k α σ_sq : ℝ) : ℝ :=
  p_1k * β₀ / (d_1k ^ α * σ_sq)

/-- Unfolding lemma for `backhaulPathLossSnr`. -/
theorem backhaulPathLossSnr_def (p_1k β₀ d_1k α σ_sq : ℝ) :
    backhaulPathLossSnr p_1k β₀ d_1k α σ_sq = p_1k * β₀ / (d_1k ^ α * σ_sq) := by
  rfl

/-- `backhaulPathLossSnr` is nonnegative under nonnegative power and positive channel/noise
parameters. -/
theorem backhaulPathLossSnr_nonneg {p_1k β₀ d_1k α σ_sq : ℝ} (hp : 0 ≤ p_1k) (hβ : 0 ≤ β₀)
    (hd : 0 < d_1k) (hσ : 0 < σ_sq) : 0 ≤ backhaulPathLossSnr p_1k β₀ d_1k α σ_sq :=
  div_nonneg (mul_nonneg hp hβ) (mul_pos (Real.rpow_pos_of_pos hd α) hσ).le

/-- Instantaneous UAV-to-GU access signal-to-noise ratio
$\Gamma_{2k}^n = p_{2k}^n |\tilde{h}_{2k}^n|^2 \beta_0 /
((H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2} \sigma^2)$,
parameterized by the small-scale fading power $g = |\tilde{h}_{2k}^n|^2$. -/
noncomputable def accessSnr (p_2k h_tilde_sq β₀ H_u α σ_sq : ℝ) (q_n w_k : EuclideanPlane) : ℝ :=
  p_2k * h_tilde_sq * β₀ / ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq)

/-- Unfolding lemma for `accessSnr`. -/
theorem accessSnr_def (p_2k h_tilde_sq β₀ H_u α σ_sq : ℝ) (q_n w_k : EuclideanPlane) :
    accessSnr p_2k h_tilde_sq β₀ H_u α σ_sq q_n w_k =
      p_2k * h_tilde_sq * β₀ / ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq) := by
  rfl

/-- `accessSnr` factors as the large-scale fading gain times
$p_{2k}^n |\tilde{h}_{2k}^n|^2 / \sigma^2$. -/
theorem accessSnr_eq_largeScaleFading_mul (p_2k h_tilde_sq β₀ H_u α σ_sq : ℝ)
    (q_n w_k : EuclideanPlane) :
    accessSnr p_2k h_tilde_sq β₀ H_u α σ_sq q_n w_k =
      largeScaleFading β₀ H_u α q_n w_k * (p_2k * h_tilde_sq / σ_sq) := by
  rw [accessSnr_def, largeScaleFading_def]
  ring

/-- Achievable backhaul data rate $r_{1k}^n = B_{1k} \log_2(1 + \Gamma_{1k}^n)$ (in bps). -/
noncomputable def backhaulRate (B_1k Γ_1k : ℝ) : ℝ :=
  B_1k * Real.logb 2 (1 + Γ_1k)

/-- Unfolding lemma for `backhaulRate`. -/
theorem backhaulRate_def (B_1k Γ_1k : ℝ) :
    backhaulRate B_1k Γ_1k = B_1k * Real.logb 2 (1 + Γ_1k) := by
  rfl

/-- The backhaul rate is nonnegative when the bandwidth and SNR are nonnegative. -/
theorem backhaulRate_nonneg {B_1k Γ_1k : ℝ} (hB : 0 ≤ B_1k) (hΓ : 0 ≤ Γ_1k) :
    0 ≤ backhaulRate B_1k Γ_1k :=
  mul_nonneg hB (Real.logb_nonneg one_lt_two (by linarith))

/-- Achievable access-link data rate $r_{2k}^n = b_{2k}^n B_{2k} \log_2(1 + \Gamma_{2k}^n)$
(in bps). -/
noncomputable def accessRate (b_2k B_2k Γ_2k : ℝ) : ℝ :=
  b_2k * B_2k * Real.logb 2 (1 + Γ_2k)

/-- Unfolding lemma for `accessRate`. -/
theorem accessRate_def (b_2k B_2k Γ_2k : ℝ) :
    accessRate b_2k B_2k Γ_2k = b_2k * B_2k * Real.logb 2 (1 + Γ_2k) := by
  rfl

/-- The access rate is nonnegative when the bandwidth fraction, total bandwidth, and SNR are
nonnegative. -/
theorem accessRate_nonneg {b_2k B_2k Γ_2k : ℝ} (hb : 0 ≤ b_2k) (hB : 0 ≤ B_2k) (hΓ : 0 ≤ Γ_2k) :
    0 ≤ accessRate b_2k B_2k Γ_2k :=
  mul_nonneg (mul_nonneg hb hB) (Real.logb_nonneg one_lt_two (by linarith))

/-! ### Expected Access Rate and Lemma 1 (Jensen Lower Bound via Exponential Measure) -/

/-- Rate parameter $\lambda_Z = \zeta_{1k} / (p_{2k}^n \beta_0) =
(H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2} \sigma^2 / (p_{2k}^n \beta_0)$ of the
exponentially distributed access SNR random variable $Z = \Gamma_{2k}^n$. -/
noncomputable def expSnrRateParam (p_2k β₀ H_u α σ_sq : ℝ) (q_n w_k : EuclideanPlane) : ℝ :=
  (uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq / (p_2k * β₀)

/-- Unfolding lemma for `expSnrRateParam`. -/
theorem expSnrRateParam_def (p_2k β₀ H_u α σ_sq : ℝ) (q_n w_k : EuclideanPlane) :
    expSnrRateParam p_2k β₀ H_u α σ_sq q_n w_k =
      (uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq / (p_2k * β₀) := by
  rfl

/-- The exponential SNR rate parameter $\lambda_Z$ is strictly positive when transmit power
$p_{2k} > 0$, reference gain $\beta_0 > 0$, altitude $H_u > 0$, and noise variance
$\sigma^2 > 0$. -/
theorem expSnrRateParam_pos {p_2k β₀ H_u α σ_sq : ℝ} (hp : 0 < p_2k) (hβ : 0 < β₀)
    (hH : 0 < H_u) (hσ : 0 < σ_sq) (q_n w_k : EuclideanPlane) :
    0 < expSnrRateParam p_2k β₀ H_u α σ_sq q_n w_k :=
  div_pos
    (mul_pos (Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' q_n w_k) (α / 2)) hσ)
    (mul_pos hp hβ)

/-- Expected access-link achievable rate
$\mathbb{E}[r_{2k}^n] = b_{2k}^n B_{2k} \int \log_2(1 + z)\, d\mathrm{Exp}(\lambda_Z)$
under the exponential distribution `ProbabilityTheory.expMeasure lam_Z` of the access SNR. -/
noncomputable def expectedAccessRate (b_2k B_2k lam_Z : ℝ) : ℝ :=
  b_2k * B_2k * ∫ z : ℝ, Real.logb 2 (1 + z) ∂ProbabilityTheory.expMeasure lam_Z

/-- Unfolding lemma for `expectedAccessRate`. -/
theorem expectedAccessRate_def (b_2k B_2k lam_Z : ℝ) :
    expectedAccessRate b_2k B_2k lam_Z =
      b_2k * B_2k * ∫ z : ℝ, Real.logb 2 (1 + z) ∂ProbabilityTheory.expMeasure lam_Z := by
  rfl

/-- Expected natural logarithm $\mathbb{E}_Z[\ln Z] = \int \ln z\, d\mathrm{Exp}(\lambda_Z)$ of an
exponentially distributed SNR with rate parameter $\lambda_Z$. -/
noncomputable def expectedLogSnr (lam_Z : ℝ) : ℝ :=
  ∫ z : ℝ, Real.log z ∂ProbabilityTheory.expMeasure lam_Z

/-- Unfolding lemma for `expectedLogSnr`. -/
theorem expectedLogSnr_def (lam_Z : ℝ) :
    expectedLogSnr lam_Z = ∫ z : ℝ, Real.log z ∂ProbabilityTheory.expMeasure lam_Z := by
  rfl

/-- Analytical lower bound $\bar{r}_{2k}^n$ on the expected access rate:
$\bar{r}_{2k}^n = b_{2k}^n B_{2k} \log_2\left(1 + \frac{e^{-E} p_{2k}^n \beta_0}
{(H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2} \sigma^2}\right)$,
where $E$ is the Euler–Mascheroni constant `Real.eulerMascheroniConstant`. -/
noncomputable def accessRateLowerBound (b_2k B_2k p_2k β₀ H_u α σ_sq : ℝ)
    (q_n w_k : EuclideanPlane) : ℝ :=
  b_2k * B_2k *
    Real.logb 2
      (1 + Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ /
        ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq))

/-- Unfolding lemma for `accessRateLowerBound`. -/
theorem accessRateLowerBound_def (b_2k B_2k p_2k β₀ H_u α σ_sq : ℝ)
    (q_n w_k : EuclideanPlane) :
    accessRateLowerBound b_2k B_2k p_2k β₀ H_u α σ_sq q_n w_k =
      b_2k * B_2k *
        Real.logb 2
          (1 + Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ /
            ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq)) := by
  rfl

/-- The analytical access-rate lower bound $\bar{r}_{2k}^n$ is nonnegative whenever bandwidths and
transmit power are nonnegative and channel/noise parameters are positive. -/
theorem accessRateLowerBound_nonneg {b_2k B_2k p_2k β₀ H_u α σ_sq : ℝ}
    {q_n w_k : EuclideanPlane} (hb : 0 ≤ b_2k) (hB : 0 ≤ B_2k) (hp : 0 ≤ p_2k) (hβ : 0 < β₀)
    (hH : 0 < H_u) (hσ : 0 < σ_sq) :
    0 ≤ accessRateLowerBound b_2k B_2k p_2k β₀ H_u α σ_sq q_n w_k := by
  rw [accessRateLowerBound_def]
  have hnum : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hp) hβ.le
  have hden : 0 < (uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq :=
    mul_pos (Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' q_n w_k) (α / 2)) hσ
  have hdiv : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ /
      ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq) := div_nonneg hnum hden.le
  exact mul_nonneg (mul_nonneg hb hB) (Real.logb_nonneg one_lt_two (by linarith))

/-- The auxiliary function $u \mapsto \log_2(1 + e^u)$ appearing in the Jensen inequality step of
the expected access rate lower bound. -/
noncomputable def logTwoOneAddExp (u : ℝ) : ℝ :=
  Real.logb 2 (1 + Real.exp u)

/-- Unfolding lemma for `logTwoOneAddExp`. -/
theorem logTwoOneAddExp_def (u : ℝ) : logTwoOneAddExp u = Real.logb 2 (1 + Real.exp u) := by
  rfl

/-- Continuity of `logTwoOneAddExp`. -/
theorem continuous_logTwoOneAddExp : Continuous logTwoOneAddExp := by
  unfold logTwoOneAddExp Real.logb
  have hne : ∀ u : ℝ, 1 + Real.exp u ≠ 0 := fun u ↦ by linarith [Real.exp_pos u]
  exact ((Continuous.log (continuous_const.add Real.continuous_exp) hne).div_const _)

private theorem hasDerivAt_log_one_add_exp (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp x))
      (Real.exp u / (1 + Real.exp u)) u := by
  have hpos : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (0 + Real.exp u) u :=
    (hasDerivAt_const u (1 : ℝ)).add (Real.hasDerivAt_exp u)
  rw [zero_add] at h1
  exact h1.log hpos.ne'

private theorem convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.log (1 + Real.exp u)) := by
  apply Monotone.convexOn_univ_of_deriv
  · exact fun u ↦ (hasDerivAt_log_one_add_exp u).differentiableAt
  · intro u v huv
    rw [(hasDerivAt_log_one_add_exp u).deriv, (hasDerivAt_log_one_add_exp v).deriv]
    have hu : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]
    have hv : 0 < 1 + Real.exp v := by linarith [Real.exp_pos v]
    rw [div_le_div_iff₀ hu hv]
    nlinarith [Real.exp_le_exp.mpr huv]

/-- The function $u \mapsto \log_2(1 + e^u)$ is convex on $\mathbb{R}$. -/
theorem convexOn_logTwoOneAddExp : ConvexOn ℝ Set.univ logTwoOneAddExp := by
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg one_le_two)
  have hsmul := convexOn_log_one_add_exp.smul hlog2
  refine hsmul.congr fun u _ ↦ ?_
  simp only [logTwoOneAddExp_def, Real.logb, smul_eq_mul, div_eq_inv_mul]

/-- The function $z \mapsto \log_2(1 + z)$ is integrable with respect to the exponential measure
`ProbabilityTheory.expMeasure lam_Z` for every $\lambda_Z > 0$. -/
theorem integrable_logb_one_add_expMeasure {lam_Z : ℝ} (hlam : 0 < lam_Z) :
    Integrable (fun z : ℝ ↦ Real.logb 2 (1 + z)) (ProbabilityTheory.expMeasure lam_Z) := by
  have hlin : Integrable (fun z : ℝ ↦ z / Real.log 2) (ProbabilityTheory.expMeasure lam_Z) := by
    simpa only [pow_one] using
      (TauCeti.Probability.integrable_pow_expMeasure hlam 1).div_const (Real.log 2)
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ Real.logb 2 (1 + z))
      (ProbabilityTheory.expMeasure lam_Z) := by
    unfold Real.logb
    exact (((measurable_const.add measurable_id).log).div_const
      (Real.log 2)).aestronglyMeasurable
  refine hlin.mono' hmeas ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam_Z] with z hz
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1z : 0 < 1 + z := by linarith
  have hnonneg : 0 ≤ Real.logb 2 (1 + z) := Real.logb_nonneg one_lt_two (by linarith)
  rw [Real.norm_of_nonneg hnonneg, Real.logb, div_le_div_iff_of_pos_right hlog2]
  linarith [Real.log_le_sub_one_of_pos h1z]

/-- **Jensen's inequality for the exponential SNR distribution**:
$\log_2(1 + \exp(\mathbb{E}_Z[\ln Z])) \le \mathbb{E}_Z[\log_2(1 + Z)]$ for
$Z \sim \mathrm{Exp}(\lambda_Z)$ with $\lambda_Z > 0$. -/
theorem jensen_logTwoOneAddExp_expMeasure {lam_Z : ℝ} (hlam : 0 < lam_Z) :
    logTwoOneAddExp (expectedLogSnr lam_Z) ≤
      ∫ z : ℝ, Real.logb 2 (1 + z) ∂ProbabilityTheory.expMeasure lam_Z := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam_Z) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have hae : (fun z : ℝ ↦ logTwoOneAddExp (Real.log z)) =ᵐ[ProbabilityTheory.expMeasure lam_Z]
      fun z : ℝ ↦ Real.logb 2 (1 + z) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam_Z] with z hz
    simp only [logTwoOneAddExp_def, Real.exp_log hz]
  have hcomp_int : Integrable (logTwoOneAddExp ∘ Real.log) (ProbabilityTheory.expMeasure lam_Z) :=
    (integrable_logb_one_add_expMeasure hlam).congr hae.symm
  have hjensen := convexOn_logTwoOneAddExp.map_integral_le
    continuous_logTwoOneAddExp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _)
    (TauCeti.Probability.integrable_log_expMeasure hlam)
    hcomp_int
  rwa [← expectedLogSnr_def, integral_congr_ae hae] at hjensen

/-- Closed-form logarithmic expectation of an exponential random variable with rate $\lambda_Z > 0$:
$\mathbb{E}_Z[\ln Z] = -E - \ln \lambda_Z$, where $E$ is the Euler–Mascheroni constant. -/
theorem expectedLogSnr_eq {lam_Z : ℝ} (hlam : 0 < lam_Z) :
    expectedLogSnr lam_Z = -Real.eulerMascheroniConstant - Real.log lam_Z :=
  TauCeti.Probability.integral_log_expMeasure hlam

/-- Exponentiating $\mathbb{E}_Z[\ln Z]$ for rate parameter
$\lambda_Z = \zeta_{1k} / (p_{2k}^n \beta_0)$ yields
$e^{-E} p_{2k}^n \beta_0 / ((H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2} \sigma^2)$. -/
theorem exp_expectedLogSnr_expSnrRateParam {p_2k β₀ H_u α σ_sq : ℝ}
    {q_n w_k : EuclideanPlane} (hp : 0 < p_2k) (hβ : 0 < β₀) (hH : 0 < H_u) (hσ : 0 < σ_sq) :
    Real.exp (expectedLogSnr (expSnrRateParam p_2k β₀ H_u α σ_sq q_n w_k)) =
      Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ /
        ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq) := by
  have hlam : 0 < expSnrRateParam p_2k β₀ H_u α σ_sq q_n w_k :=
    expSnrRateParam_pos hp hβ hH hσ q_n w_k
  rw [expectedLogSnr_eq hlam, sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log _),
    Real.exp_log hlam, expSnrRateParam_def, inv_div]
  ring

/-- **Expected access rate analytical lower bound**: for an exponentially distributed access SNR
with rate parameter $\lambda_Z = (H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2} \sigma^2 /
(p_{2k}^n \beta_0)$, the closed-form rate $\bar{r}_{2k}^n$ is a lower bound on the expected
achievable access rate $\mathbb{E}[r_{2k}^n]$. -/
theorem accessRateLowerBound_le_expectedAccessRate {b_2k B_2k p_2k β₀ H_u α σ_sq : ℝ}
    {q_n w_k : EuclideanPlane} (hb : 0 ≤ b_2k) (hB : 0 ≤ B_2k) (hp : 0 < p_2k) (hβ : 0 < β₀)
    (hH : 0 < H_u) (hσ : 0 < σ_sq) :
    accessRateLowerBound b_2k B_2k p_2k β₀ H_u α σ_sq q_n w_k ≤
      expectedAccessRate b_2k B_2k (expSnrRateParam p_2k β₀ H_u α σ_sq q_n w_k) := by
  have hlam : 0 < expSnrRateParam p_2k β₀ H_u α σ_sq q_n w_k :=
    expSnrRateParam_pos hp hβ hH hσ q_n w_k
  have hj := jensen_logTwoOneAddExp_expMeasure hlam
  rw [logTwoOneAddExp_def, exp_expectedLogSnr_expSnrRateParam hp hβ hH hσ] at hj
  rw [accessRateLowerBound_def, expectedAccessRate_def]
  exact mul_le_mul_of_nonneg_left hj (mul_nonneg hb hB)

/-! ### Section II-B & II-C: Resource Allocation, Throughput, and Problem $\mathcal{P}_1$ -/

/-- Access-link bandwidth allocation feasibility across $N$ time slots and $K$ ground users:
$\sum_{k \in \mathcal{K}} b_{2k}^n \le 1$ and $0 \le b_{2k}^n \le 1$ for all $n, k$. -/
def IsBandwidthAllocationFeasible {N K : ℕ} (b : Fin N → Fin K → ℝ) : Prop :=
  (∀ n : Fin N, ∑ k : Fin K, b n k ≤ 1) ∧ (∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k ∧ b n k ≤ 1)

/-- Unfolding equivalence for `IsBandwidthAllocationFeasible`. -/
@[simp]
theorem isBandwidthAllocationFeasible_iff {N K : ℕ} {b : Fin N → Fin K → ℝ} :
    IsBandwidthAllocationFeasible b ↔
      (∀ n : Fin N, ∑ k : Fin K, b n k ≤ 1) ∧
        (∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k ∧ b n k ≤ 1) :=
  Iff.rfl

/-- UAV access-link transmit power allocation feasibility across $N$ time slots and $K$ ground
users: $p_{2k}^n \ge 0$ for all $n, k$ and $\sum_{k \in \mathcal{K}} p_{2k}^n \le P_u^{\max}$ for
all $n$. -/
def IsPowerAllocationFeasible {N K : ℕ} (P_max : ℝ) (p : Fin N → Fin K → ℝ) : Prop :=
  (∀ n : Fin N, ∀ k : Fin K, 0 ≤ p n k) ∧ (∀ n : Fin N, ∑ k : Fin K, p n k ≤ P_max)

/-- Unfolding equivalence for `IsPowerAllocationFeasible`. -/
@[simp]
theorem isPowerAllocationFeasible_iff {N K : ℕ} {P_max : ℝ} {p : Fin N → Fin K → ℝ} :
    IsPowerAllocationFeasible P_max p ↔
      (∀ n : Fin N, ∀ k : Fin K, 0 ≤ p n k) ∧ (∀ n : Fin N, ∑ k : Fin K, p n k ≤ P_max) :=
  Iff.rfl

/-- Under feasible UAV power allocation, the total transmit power in every slot $n$ is
nonnegative: $0 \le \sum_{k \in \mathcal{K}} p_{2k}^n$. -/
theorem IsPowerAllocationFeasible.sum_nonneg {N K : ℕ} {P_max : ℝ} {p : Fin N → Fin K → ℝ}
    (hp : IsPowerAllocationFeasible P_max p) (n : Fin N) : 0 ≤ ∑ k : Fin K, p n k :=
  Finset.sum_nonneg fun k _ ↦ hp.1 n k

/-- Sum of a per-slot rate sequence $r : \mathrm{Fin}\, N \to \mathbb{R}$ over all time slots from
starting index $n_{\mathrm{start}}$ through the end of the flight horizon. -/
noncomputable def slotWindowSum {N : ℕ} (n_start : ℕ) (r : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, if n_start ≤ n.val then r n else 0

/-- Unfolding lemma for `slotWindowSum`. -/
theorem slotWindowSum_def {N : ℕ} (n_start : ℕ) (r : Fin N → ℝ) :
    slotWindowSum n_start r = ∑ n : Fin N, if n_start ≤ n.val then r n else 0 := by
  rfl

/-- When `n_start = 0`, `slotWindowSum 0 r` sums over all time slots `Fin N`. -/
@[simp]
theorem slotWindowSum_zero {N : ℕ} (r : Fin N → ℝ) :
    slotWindowSum 0 r = ∑ n : Fin N, r n := by
  simp [slotWindowSum_def]

/-- `slotWindowSum` is nonnegative whenever every slot value $r_n$ is nonnegative. -/
theorem slotWindowSum_nonneg {N : ℕ} (n_start : ℕ) {r : Fin N → ℝ} (hr : ∀ n : Fin N, 0 ≤ r n) :
    0 ≤ slotWindowSum n_start r := by
  apply Finset.sum_nonneg
  intro n _
  split_ifs
  · exact hr n
  · exact le_rfl

/-- `slotWindowSum` is monotone in the per-slot rate sequence $r$. -/
theorem slotWindowSum_mono {N : ℕ} (n_start : ℕ) {r₁ r₂ : Fin N → ℝ}
    (hr : ∀ n : Fin N, r₁ n ≤ r₂ n) : slotWindowSum n_start r₁ ≤ slotWindowSum n_start r₂ := by
  apply Finset.sum_le_sum
  intro n _
  split_ifs
  · exact hr n
  · exact le_rfl

/-- For nonnegative slot rates, starting delivery at an earlier slot index yields at least as much
cumulative rate as starting at a later slot index. -/
theorem slotWindowSum_antitone_start {N : ℕ} {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {r : Fin N → ℝ}
    (hr : ∀ n : Fin N, 0 ≤ r n) : slotWindowSum n₂ r ≤ slotWindowSum n₁ r := by
  apply Finset.sum_le_sum
  intro n _
  by_cases h2 : n₂ ≤ n.val
  · have h1 : n₁ ≤ n.val := le_trans hn h2
    rw [ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right h2]
    split_ifs
    · exact hr n
    · exact le_rfl

/-- Achievable cumulative throughput (in bits) of ground user $k$ over the flight horizon $T$:
$\Upsilon_{2k} = \delta_t P_{k,f}\left[\eta_f \sum_{n=n_{1k}}^N \bar{r}_{2k}^n +
(1 - \eta_f) \sum_{n=n_{2k}+1}^N \bar{r}_{2k}^n\right]$. -/
noncomputable def userThroughput {N : ℕ} (δ_t P_kf η_f : ℝ) (n_1k n_2k : ℕ)
    (r_bar : Fin N → ℝ) : ℝ :=
  δ_t * P_kf * (η_f * slotWindowSum n_1k r_bar + (1 - η_f) * slotWindowSum (n_2k + 1) r_bar)

/-- Unfolding lemma for `userThroughput`. -/
theorem userThroughput_def {N : ℕ} (δ_t P_kf η_f : ℝ) (n_1k n_2k : ℕ) (r_bar : Fin N → ℝ) :
    userThroughput δ_t P_kf η_f n_1k n_2k r_bar =
      δ_t * P_kf *
        (η_f * slotWindowSum n_1k r_bar + (1 - η_f) * slotWindowSum (n_2k + 1) r_bar) := by
  rfl

/-- When content $f$ is cached at the UAV ($\eta_f = 1$), user $k$'s throughput reduces to direct
delivery from slot $n_{1k}$ onward. -/
@[simp]
theorem userThroughput_of_cached {N : ℕ} (δ_t P_kf : ℝ) (n_1k n_2k : ℕ) (r_bar : Fin N → ℝ) :
    userThroughput δ_t P_kf 1 n_1k n_2k r_bar = δ_t * P_kf * slotWindowSum n_1k r_bar := by
  simp [userThroughput_def]

/-- When content $f$ is not cached at the UAV ($\eta_f = 0$), user $k$'s throughput reduces to
decode-and-forward delivery after backhaul completion at slot $n_{2k} + 1$. -/
@[simp]
theorem userThroughput_of_uncached {N : ℕ} (δ_t P_kf : ℝ) (n_1k n_2k : ℕ) (r_bar : Fin N → ℝ) :
    userThroughput δ_t P_kf 0 n_1k n_2k r_bar = δ_t * P_kf * slotWindowSum (n_2k + 1) r_bar := by
  simp [userThroughput_def]

/-- User throughput is nonnegative for nonnegative slot duration $\delta_t \ge 0$, request
probability $P_{k,f} \ge 0$, relaxed cache variable $\eta_f \in [0, 1]$, and nonnegative per-slot
rates. -/
theorem userThroughput_nonneg {N : ℕ} {δ_t P_kf η_f : ℝ} (hδ : 0 ≤ δ_t) (hP : 0 ≤ P_kf)
    (hη0 : 0 ≤ η_f) (hη1 : η_f ≤ 1) (n_1k n_2k : ℕ) {r_bar : Fin N → ℝ}
    (hr : ∀ n : Fin N, 0 ≤ r_bar n) :
    0 ≤ userThroughput δ_t P_kf η_f n_1k n_2k r_bar := by
  rw [userThroughput_def]
  refine mul_nonneg (mul_nonneg hδ hP) (add_nonneg ?_ ?_)
  · exact mul_nonneg hη0 (slotWindowSum_nonneg n_1k hr)
  · exact mul_nonneg (sub_nonneg.mpr hη1) (slotWindowSum_nonneg (n_2k + 1) hr)

/-- User throughput is monotone with respect to pointwise bounds on the per-slot rate sequence when
$\delta_t \ge 0$, $P_{k,f} \ge 0$, and $\eta_f \in [0, 1]$. -/
theorem userThroughput_mono_rate {N : ℕ} {δ_t P_kf η_f : ℝ} (hδ : 0 ≤ δ_t) (hP : 0 ≤ P_kf)
    (hη0 : 0 ≤ η_f) (hη1 : η_f ≤ 1) (n_1k n_2k : ℕ) {r₁ r₂ : Fin N → ℝ}
    (hr : ∀ n : Fin N, r₁ n ≤ r₂ n) :
    userThroughput δ_t P_kf η_f n_1k n_2k r₁ ≤ userThroughput δ_t P_kf η_f n_1k n_2k r₂ := by
  rw [userThroughput_def, userThroughput_def]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg hδ hP)
  · exact mul_le_mul_of_nonneg_left (slotWindowSum_mono n_1k hr) hη0
  · exact mul_le_mul_of_nonneg_left (slotWindowSum_mono (n_2k + 1) hr) (sub_nonneg.mpr hη1)

/-- Worst-case (minimum) achievable throughput $\min_{k \in \mathcal{K}} \Upsilon_{2k}$ across a
nonempty set of $K$ ground users, forming the max-min fairness objective of problem
$\mathcal{P}_1$. -/
noncomputable def minUserThroughput {K : ℕ} [NeZero K] (Υ : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty Υ

/-- Unfolding lemma for `minUserThroughput`. -/
theorem minUserThroughput_def {K : ℕ} [NeZero K] (Υ : Fin K → ℝ) :
    minUserThroughput Υ = Finset.univ.inf' Finset.univ_nonempty Υ := by
  rfl

/-- The minimum user throughput is at most every individual user's throughput $\Upsilon_{2k}$. -/
theorem minUserThroughput_le {K : ℕ} [NeZero K] (Υ : Fin K → ℝ) (k : Fin K) :
    minUserThroughput Υ ≤ Υ k :=
  Finset.inf'_le Υ (Finset.mem_univ k)

/-- A threshold $\chi$ is at most `minUserThroughput Υ` if and only if $\chi \le \Upsilon_{2k}$ for
every ground user $k \in \mathcal{K}$. -/
@[simp]
theorem le_minUserThroughput_iff {K : ℕ} [NeZero K] {Υ : Fin K → ℝ} {χ : ℝ} :
    χ ≤ minUserThroughput Υ ↔ ∀ k : Fin K, χ ≤ Υ k := by
  rw [minUserThroughput_def, Finset.le_inf'_iff]
  simp

/-- Satellite-to-UAV backhaul delivery constraint for ground user $k$ requesting content $f$:
$\delta_t \sum_{n=n_{1k}}^{n_{2k}} B_{1k} \log_2\left(1 + \frac{p_{1k}^n \beta_0}
{(d_{1k}^n)^\alpha \sigma^2}\right) \ge (1 - \eta_f) Q$. -/
def IsBackhaulDelivered {N : ℕ} (δ_t B_1k β₀ α σ_sq Q η_f : ℝ) (n_1k n_2k : ℕ)
    (p_1k d_1k : Fin N → ℝ) : Prop :=
  (1 - η_f) * Q ≤
    δ_t * ∑ n : Fin N,
      if n_1k ≤ n.val ∧ n.val ≤ n_2k then
        backhaulRate B_1k (backhaulPathLossSnr (p_1k n) β₀ (d_1k n) α σ_sq)
      else 0

/-- Unfolding equivalence for `IsBackhaulDelivered`. -/
@[simp]
theorem isBackhaulDelivered_iff {N : ℕ} {δ_t B_1k β₀ α σ_sq Q η_f : ℝ} {n_1k n_2k : ℕ}
    {p_1k d_1k : Fin N → ℝ} :
    IsBackhaulDelivered δ_t B_1k β₀ α σ_sq Q η_f n_1k n_2k p_1k d_1k ↔
      (1 - η_f) * Q ≤
        δ_t * ∑ n : Fin N,
          if n_1k ≤ n.val ∧ n.val ≤ n_2k then
            backhaulRate B_1k (backhaulPathLossSnr (p_1k n) β₀ (d_1k n) α σ_sq)
          else 0 :=
  Iff.rfl

/-- When content $f$ is cached at the UAV ($\eta_f = 1$), the backhaul delivery requirement
$(1 - \eta_f) Q = 0$ holds automatically whenever the slot duration, bandwidth, transmit powers,
and channel parameters are nonnegative/positive. -/
theorem isBackhaulDelivered_of_cached {N : ℕ} {δ_t B_1k β₀ α σ_sq Q : ℝ} (hδ : 0 ≤ δ_t)
    (hB : 0 ≤ B_1k) (hβ : 0 ≤ β₀) (hσ : 0 < σ_sq) (n_1k n_2k : ℕ) {p_1k d_1k : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 ≤ p_1k n) (hd : ∀ n : Fin N, 0 < d_1k n) :
    IsBackhaulDelivered δ_t B_1k β₀ α σ_sq Q 1 n_1k n_2k p_1k d_1k := by
  rw [isBackhaulDelivered_iff, sub_self, zero_mul]
  refine mul_nonneg hδ (Finset.sum_nonneg fun n _ ↦ ?_)
  split_ifs
  · exact backhaulRate_nonneg hB (backhaulPathLossSnr_nonneg (hp n) hβ (hd n) hσ)
  · exact le_rfl

/-- Decision variables $(\mathbf{q}, \mathbf{b}, \mathbf{p}, \boldsymbol{\eta})$ of the joint
trajectory, bandwidth allocation, transmit power allocation, and cache placement optimization
problem $\mathcal{P}_1$. -/
@[ext]
structure P1DecisionVars (N K F : ℕ) where
  /-- UAV horizontal trajectory $\mathbf{q}_n \in \mathbb{R}^2$ across $N + 1$ time-slot endpoints
  $n \in \{0, \dots, N\}$. -/
  q : Fin (N + 1) → EuclideanPlane
  /-- Access-link bandwidth allocation fractions $b_{2k}^n$ for slot $n \in \mathcal{N}$ and ground
  user $k \in \mathcal{K}$. -/
  b : Fin N → Fin K → ℝ
  /-- UAV access-link transmit powers $p_{2k}^n$ for slot $n \in \mathcal{N}$ and ground user
  $k \in \mathcal{K}$. -/
  p : Fin N → Fin K → ℝ
  /-- Cache placement vector $\eta_f$ for content $f \in \mathcal{F}$. -/
  η : Fin F → ℝ

/-- Joint feasibility predicate for problem $\mathcal{P}_1$, combining the backhaul delivery
constraint, binary cache placement, cache storage capacity, bandwidth allocation, UAV trajectory,
and UAV transmit power budget constraints. -/
def IsP1Feasible {N K F : ℕ} (δ_t B_1k β₀ α σ_sq Q S δ_d P_max : ℝ) (q_I q_F : EuclideanPlane)
    (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ) (p_1 d_1 : Fin N → Fin K → ℝ)
    (v : P1DecisionVars N K F) : Prop :=
  (∀ k : Fin K,
    IsBackhaulDelivered δ_t B_1k β₀ α σ_sq Q (v.η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ p_1 n k) (fun n ↦ d_1 n k)) ∧
  IsBinaryCachePlacement v.η ∧
  IsCacheCapacityFeasible S v.η ∧
  IsBandwidthAllocationFeasible v.b ∧
  IsTrajectoryFeasible q_I q_F δ_d v.q ∧
  IsPowerAllocationFeasible P_max v.p

/-- Unfolding equivalence for `IsP1Feasible`. -/
theorem isP1Feasible_iff {N K F : ℕ} {δ_t B_1k β₀ α σ_sq Q S δ_d P_max : ℝ}
    {q_I q_F : EuclideanPlane} {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ}
    {p_1 d_1 : Fin N → Fin K → ℝ} {v : P1DecisionVars N K F} :
    IsP1Feasible δ_t B_1k β₀ α σ_sq Q S δ_d P_max q_I q_F req n_1k n_2k p_1 d_1 v ↔
      (∀ k : Fin K,
        IsBackhaulDelivered δ_t B_1k β₀ α σ_sq Q (v.η (req k)) (n_1k k) (n_2k k)
          (fun n ↦ p_1 n k) (fun n ↦ d_1 n k)) ∧
      IsBinaryCachePlacement v.η ∧
      IsCacheCapacityFeasible S v.η ∧
      IsBandwidthAllocationFeasible v.b ∧
      IsTrajectoryFeasible q_I q_F δ_d v.q ∧
      IsPowerAllocationFeasible P_max v.p :=
  Iff.rfl

/-- Projection extracting the relaxed cache placement property $\eta_f \in [0, 1]$ from a feasible
solution of problem $\mathcal{P}_1$. -/
theorem IsP1Feasible.isRelaxedCachePlacement {N K F : ℕ}
    {δ_t B_1k β₀ α σ_sq Q S δ_d P_max : ℝ} {q_I q_F : EuclideanPlane}
    {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ} {p_1 d_1 : Fin N → Fin K → ℝ}
    {v : P1DecisionVars N K F}
    (hv : IsP1Feasible δ_t B_1k β₀ α σ_sq Q S δ_d P_max q_I q_F req n_1k n_2k p_1 d_1 v) :
    IsRelaxedCachePlacement v.η :=
  hv.2.1.isRelaxedCachePlacement

end Papers.arxiv_2106_05016
