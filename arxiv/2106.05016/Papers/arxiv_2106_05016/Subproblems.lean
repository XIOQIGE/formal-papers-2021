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

public import Papers.arxiv_2106_05016.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tractable Reformulation and Alternating Optimization Subproblems for $\mathcal{P}_1$

This module formalizes Section III-A through Section III-D of Dinh-Hieu Tran, Symeon Chatzinotas,
and Björn Ottersten, *"Satellite- and Cache-assisted UAV: A Joint Cache Placement, Resource
Allocation, and Trajectory Optimization for 6G Aerial Networks"*, arXiv:2106.05016 (v1), including
complete proofs of Lemma 2, Lemma 3, and Remarks 1–3 under standard Lean axioms.

## Main declarations

### Section III-A: Tractable Formulation for $\mathcal{P}_1$
* `avgBackhaulRate`, `backhaulTransmissionTime`, `backhaulCompletionSlot`: average satellite-to-UAV
  data rate $\bar{r}_{1k}$, transmission time $t_{1k} = (1 - \eta_f) Q / \bar{r}_{1k}$, completion
  slot $n_{2k} = n_{1k} + \lceil t_{1k} / \delta_t \rceil$, and delivery lower bound
  `backhaulBits_ge_demand_of_completionSlot`.
* `IsEpigraphThroughputFeasible`, `IsP1EpigraphFeasible`: epigraph maximization reformulation
  $\mathcal{P}_{1.1}$ with auxiliary variable $\chi \le \Upsilon_{2k}$ and equivalence with
  $\min_{k \in \mathcal{K}} \Upsilon_{2k}$.

### Section III-B: Subproblem 1 — Cache Placement Optimization
* `IsAvgBackhaulDelivered`, `IsCacheSubproblemBinaryFeasible`, `IsCacheSubproblemRelaxedFeasible`:
  average-rate backhaul delivery constraint and feasibility predicates for
  $\mathcal{P}_1^{\boldsymbol{\eta}}$ and its relaxation $\mathcal{P}_{1.1}^{\boldsymbol{\eta}}$.
* `cachePenalty`, `convexOn_cachePenalty`, `isBinaryCachePlacement_iff_sum_cachePenalty_eq_zero`:
  binary penalty $\mathbb{P}(\eta_f) = \eta_f(\eta_f - 1)$, convexity, nonpositivity on $[0, 1]$,
  and vanishing characterization of binary placements (**Remarks 1 & 2**).
* `cachePenaltyDeriv`, `hasDerivAt_cachePenalty`, `cachePenaltyTaylor`,
  `cachePenaltyTaylor_eq_linear`, `cachePenaltyTaylor_le_mul_cachePenalty`,
  `cachePenalizedObjective`, `cacheLinearizedObjective`, `cacheCatalogPenalizedObjective`,
  `cacheCatalogLinearizedObjective`: first-order Taylor penalty surrogate
  $\widehat{\mathbb{P}}(\eta_f)$ and objectives of $\mathcal{P}_{1.2}^{\boldsymbol{\eta}}$ and
  $\mathcal{P}_{1.3}^{\boldsymbol{\eta}}$.

### Section III-C: Subproblem 2 — UAV Bandwidth and Transmit Power Optimization & Lemma 2
* `phiPower`, `accessRateLowerBound_eq_mul_phiPower`, `concaveOn_phiPower`, `zetaBarPower`,
  `zetaBarPower_eq_userThroughput`, `zetaBarPower_le_userThroughput`: spectral efficiency factor
  $\Phi_{\mathbf{p}}^n$, concavity in $p_{2k}^n \ge 0$, and slack-substituted throughput
  $\bar{\zeta}_{\mathbf{b}, \mathbf{p}}^n$.
* `bilinear_eq_quarter_sq_sub_sq`, `quarter_sq_add_ge_taylor`, `thetaBilinearSurrogate`,
  `thetaBilinearSurrogate_le_mul`, `zetaHatPower`, `zetaHatPower_le_zetaBarPower`: **Lemma 2**,
  proving $\Theta_{\mathbf{b}, \mathbf{p}}^n \le b_{2k}^n \bar{\Phi}_{\mathbf{p}}^n$ and
  $\widehat{\zeta}_{\mathbf{b}, \mathbf{p}}^n \le \bar{\zeta}_{\mathbf{b}, \mathbf{p}}^n$.
* `zetaHatPower_le_userThroughput`, `IsPowerSubproblemOriginalFeasible`,
  `IsPowerSubproblemConvexFeasible`: **Remark 3**, proving feasibility preservation from
  $\mathcal{P}_{1.1}^{\mathbf{b}, \mathbf{p}}$ to $\mathcal{P}_1^{\mathbf{b}, \mathbf{p}}$.

### Section III-D: Subproblem 3 — UAV Trajectory Optimization & Lemma 3
* `psiParam`, `phiTraj`, `phiBarTraj`, `rpow_uavGuSqDist_le_of_le_rpow`, `phiBarTraj_le_phiTraj`:
  SNR parameter $\psi = e^{-E} p_{2k}^n \beta_0 / \sigma^2$, trajectory spectral efficiency
  $\Phi_{\mathbf{q}}^n$, and slack bound $\bar{\Phi}_{\mathbf{q}}^n \le \Phi_{\mathbf{q}}^n$.
* `phiBarTrajDeriv`, `hasDerivAt_phiBarTraj`, `monotoneOn_phiBarTrajDeriv`, `convexOn_phiBarTraj`,
  `phiHatTraj`, `phiHatTraj_le_phiBarTraj`: **Lemma 3**, proving convexity of
  $\nu \mapsto \log_2(1 + \psi / \nu)$ on $(0, \infty)$ and
  $\hat{\Phi}_{\mathbf{q}}^n \le \bar{\Phi}_{\mathbf{q}}^n$.
* `zetaBarTraj`, `zetaHatTraj`, `zetaBarTrajUnweighted`, `zetaHatTrajUnweighted`,
  `zetaHatTraj_le_zetaBarTraj`, `zetaHatTrajUnweighted_le_zetaBarTrajUnweighted`,
  `zetaHatTraj_le_userThroughput`, `IsTrajSubproblemOriginalFeasible`,
  `IsTrajSubproblemSlackFeasible`, `IsTrajSubproblemConvexFeasible`: trajectory cumulative
  throughput surrogates and feasibility preservation across
  $\mathcal{P}_{1.2}^{\mathbf{q}} \to \mathcal{P}_{1.1}^{\mathbf{q}} \to
  \mathcal{P}_1^{\mathbf{q}}$.

## Source correspondence

* Eq. (21) ($t_{1k} = (1 - \eta_f) Q / \bar{r}_{1k}$ and $\bar{r}_{1k}$):
  `avgBackhaulRate`, `backhaulTransmissionTime`
* Eq. (22) ($n_{2k} = n_{1k} + \lceil t_{1k} / \delta_t \rceil$):
  `backhaulCompletionSlot`, `backhaulCompletionSlot_ge_start`,
  `backhaulBits_ge_demand_of_completionSlot`
* Problem $\mathcal{P}_{1.1}$, Eqs. (23a)–(23c):
  `IsEpigraphThroughputFeasible`, `isEpigraphThroughputFeasible_iff_le_minUserThroughput`,
  `IsP1EpigraphFeasible`
* Problem $\mathcal{P}_1^{\boldsymbol{\eta}}$, Eqs. (24a)–(24e), and
  $\mathcal{P}_{1.1}^{\boldsymbol{\eta}}$, Eqs. (25a)–(25c):
  `IsAvgBackhaulDelivered`, `IsCacheSubproblemBinaryFeasible`, `IsCacheSubproblemRelaxedFeasible`,
  `IsCacheSubproblemBinaryFeasible.isCacheSubproblemRelaxedFeasible`
* Problem $\mathcal{P}_{1.2}^{\boldsymbol{\eta}}$, Eqs. (26a)–(26b), Eq. (27),
  Problem $\mathcal{P}_{1.3}^{\boldsymbol{\eta}}$, Eqs. (30a)–(30b), Remarks 1 & 2:
  `cachePenalty`, `convexOn_cachePenalty`, `isBinaryCachePlacement_iff_sum_cachePenalty_eq_zero`,
  `cachePenaltyDeriv`, `hasDerivAt_cachePenalty`, `cachePenaltyTaylor`,
  `cachePenaltyTaylor_eq_linear`, `cachePenaltyTaylor_le_mul_cachePenalty`,
  `cachePenalizedObjective`, `cacheLinearizedObjective`, `cacheCatalogPenalizedObjective`,
  `cacheCatalogLinearizedObjective`,
  `IsCacheSubproblemRelaxedFeasible.isCacheSubproblemBinaryFeasible_of_binary`,
  `exists_cacheSubproblemRelaxedFeasible_not_binary`
* Problem $\mathcal{P}_1^{\mathbf{b}, \mathbf{p}}$, Eqs. (31a)–(31g), Eqs. (34)–(38), Lemma 2,
  Problem $\mathcal{P}_{1.1}^{\mathbf{b}, \mathbf{p}}$, Eqs. (39a)–(39d), Remark 3:
  `phiPower`, `concaveOn_phiPower`, `zetaBarPower`, `bilinear_eq_quarter_sq_sub_sq`,
  `quarter_sq_add_ge_taylor`, `thetaBilinearSurrogate`, `concaveOn_thetaBilinearSurrogate`,
  `thetaBilinearSurrogate_le_mul`, `zetaHatPower`, `zetaHatPower_le_zetaBarPower`,
  `zetaHatPower_le_userThroughput`, `IsPowerSubproblemOriginalFeasible`,
  `IsPowerSubproblemConvexFeasible`,
  `IsPowerSubproblemConvexFeasible.isPowerSubproblemOriginalFeasible`
* Problem $\mathcal{P}_1^{\mathbf{q}}$, Eqs. (40a)–(40f), $\mathcal{P}_{1.1}^{\mathbf{q}}$,
  Eqs. (44a)–(44d), Lemma 3, Eq. (47), Problem $\mathcal{P}_{1.2}^{\mathbf{q}}$, Eqs. (50a)–(50c):
  `psiParam`, `phiTraj`, `phiBarTraj`, `rpow_uavGuSqDist_le_of_le_rpow`, `phiBarTraj_le_phiTraj`,
  `phiBarTrajDeriv`, `hasDerivAt_phiBarTraj`, `convexOn_phiBarTraj`, `phiHatTraj`,
  `phiHatTraj_le_phiBarTraj`, `zetaBarTraj`, `zetaHatTraj`, `zetaBarTrajUnweighted`,
  `zetaHatTrajUnweighted`, `zetaHatTraj_le_zetaBarTraj`,
  `zetaHatTrajUnweighted_le_zetaBarTrajUnweighted`, `zetaHatTraj_le_userThroughput`,
  `IsTrajSubproblemOriginalFeasible`, `IsTrajSubproblemSlackFeasible`,
  `IsTrajSubproblemConvexFeasible`, `convexOn_trajSlackResidual`, `convex_trajSlackSet`,
  `IsTrajSubproblemConvexFeasible.isTrajSubproblemOriginalFeasible`
-/

public section

open Set Real

namespace Papers.arxiv_2106_05016

/-! ### Section III-A: Tractable Formulation for $\mathcal{P}_1$ -/

/-- Average satellite-to-UAV backhaul data transmission rate
$\bar{r}_{1k} = \left(\sum_{n \in \mathcal{N}} r_{1k}^n\right) / N$ across the $N$ time slots. -/
noncomputable def avgBackhaulRate {N : ℕ} (r_1k : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, r_1k n) / (N : ℝ)

/-- Unfolding lemma for `avgBackhaulRate`. -/
theorem avgBackhaulRate_def {N : ℕ} (r_1k : Fin N → ℝ) :
    avgBackhaulRate r_1k = (∑ n : Fin N, r_1k n) / (N : ℝ) := by rfl

/-- The average backhaul rate is nonnegative when all per-slot backhaul rates are nonnegative. -/
theorem avgBackhaulRate_nonneg {N : ℕ} {r_1k : Fin N → ℝ} (hr : ∀ n : Fin N, 0 ≤ r_1k n) :
    0 ≤ avgBackhaulRate r_1k :=
  div_nonneg (Finset.sum_nonneg fun n _ ↦ hr n) (Nat.cast_nonneg N)

/-- The average backhaul rate is strictly positive over $N > 0$ slots when all per-slot backhaul
rates are strictly positive. -/
theorem avgBackhaulRate_pos {N : ℕ} (hN : 0 < N) {r_1k : Fin N → ℝ}
    (hr : ∀ n : Fin N, 0 < r_1k n) : 0 < avgBackhaulRate r_1k := by
  let _ : NeZero N := ⟨hN.ne'⟩
  exact div_pos (Finset.sum_pos (fun n _ ↦ hr n) Finset.univ_nonempty) (Nat.cast_pos.mpr hN)

/-- Total backhaul transmission time $t_{1k} = (1 - \eta_f) Q / \bar{r}_{1k}$ required to transmit
content $f$ of size $Q$ from the satellite to the UAV at average backhaul rate $\bar{r}_{1k}$. -/
noncomputable def backhaulTransmissionTime (η_f Q r_bar_1k : ℝ) : ℝ :=
  (1 - η_f) * Q / r_bar_1k

/-- Unfolding lemma for `backhaulTransmissionTime`. -/
theorem backhaulTransmissionTime_def (η_f Q r_bar_1k : ℝ) :
    backhaulTransmissionTime η_f Q r_bar_1k = (1 - η_f) * Q / r_bar_1k := by rfl

/-- When content $f$ is cached at the UAV ($\eta_f = 1$), the backhaul transmission time is zero. -/
@[simp]
theorem backhaulTransmissionTime_of_cached (Q r_bar_1k : ℝ) :
    backhaulTransmissionTime 1 Q r_bar_1k = 0 := by simp [backhaulTransmissionTime_def]

/-- When content $f$ is not cached ($\eta_f = 0$), the backhaul transmission time is
$Q / \bar{r}_{1k}$. -/
@[simp]
theorem backhaulTransmissionTime_of_uncached (Q r_bar_1k : ℝ) :
    backhaulTransmissionTime 0 Q r_bar_1k = Q / r_bar_1k := by simp [backhaulTransmissionTime_def]

/-- The backhaul transmission time is nonnegative for $\eta_f \le 1$, $Q \ge 0$, and
$\bar{r}_{1k} > 0$. -/
theorem backhaulTransmissionTime_nonneg {η_f Q r_bar_1k : ℝ} (hη : η_f ≤ 1) (hQ : 0 ≤ Q)
    (hr : 0 < r_bar_1k) : 0 ≤ backhaulTransmissionTime η_f Q r_bar_1k :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hη) hQ) hr.le

/-- Integer time-slot index $n_{2k} = n_{1k} + \lceil t_{1k} / \delta_t \rceil$ at which the
satellite-to-UAV backhaul transmission finishes. -/
noncomputable def backhaulCompletionSlot (n_1k : ℕ) (t_1k δ_t : ℝ) : ℤ :=
  (n_1k : ℤ) + ⌈t_1k / δ_t⌉

/-- Unfolding lemma for `backhaulCompletionSlot`. -/
theorem backhaulCompletionSlot_def (n_1k : ℕ) (t_1k δ_t : ℝ) :
    backhaulCompletionSlot n_1k t_1k δ_t = (n_1k : ℤ) + ⌈t_1k / δ_t⌉ := by rfl

/-- When the backhaul transmission time is zero, the completion slot equals $n_{1k}$. -/
@[simp]
theorem backhaulCompletionSlot_of_zero_time (n_1k : ℕ) (δ_t : ℝ) :
    backhaulCompletionSlot n_1k 0 δ_t = (n_1k : ℤ) := by simp [backhaulCompletionSlot_def]

/-- For $t_{1k} \ge 0$ and $\delta_t > 0$, the backhaul completion slot is at least $n_{1k}$. -/
theorem backhaulCompletionSlot_ge_start (n_1k : ℕ) {t_1k δ_t : ℝ} (ht : 0 ≤ t_1k)
    (hδ : 0 < δ_t) : (n_1k : ℤ) ≤ backhaulCompletionSlot n_1k t_1k δ_t := by
  rw [backhaulCompletionSlot_def]
  have hceil : (0 : ℤ) ≤ ⌈t_1k / δ_t⌉ := Int.ceil_nonneg (div_nonneg ht hδ.le)
  omega

/-- Allocating $\lceil t_{1k} / \delta_t \rceil$ time slots of duration $\delta_t > 0$ at average
backhaul rate $\bar{r}_{1k} > 0$ delivers at least $(1 - \eta_f) Q$ bits. -/
theorem backhaulBits_ge_demand_of_completionSlot {η_f Q r_bar_1k δ_t : ℝ} (hδ : 0 < δ_t)
    (hr : 0 < r_bar_1k) :
    (1 - η_f) * Q ≤
      δ_t * (⌈backhaulTransmissionTime η_f Q r_bar_1k / δ_t⌉ : ℝ) * r_bar_1k := by
  have hceil : backhaulTransmissionTime η_f Q r_bar_1k / δ_t ≤
      (⌈backhaulTransmissionTime η_f Q r_bar_1k / δ_t⌉ : ℝ) := Int.le_ceil _
  have h1 : δ_t * (backhaulTransmissionTime η_f Q r_bar_1k / δ_t) * r_bar_1k ≤
      δ_t * (⌈backhaulTransmissionTime η_f Q r_bar_1k / δ_t⌉ : ℝ) * r_bar_1k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil hδ.le) hr.le
  have h2 : δ_t * (backhaulTransmissionTime η_f Q r_bar_1k / δ_t) * r_bar_1k = (1 - η_f) * Q := by
    rw [backhaulTransmissionTime_def, mul_div_cancel₀ _ hδ.ne', div_mul_cancel₀ _ hr.ne']
  linarith

/-- Epigraph throughput constraint $\Upsilon_{2k} \ge \chi$ for all ground users
$k \in \mathcal{K}$. -/
def IsEpigraphThroughputFeasible {K : ℕ} (Υ : Fin K → ℝ) (χ : ℝ) : Prop :=
  ∀ k : Fin K, χ ≤ Υ k

/-- Unfolding equivalence for `IsEpigraphThroughputFeasible`. -/
@[simp]
theorem isEpigraphThroughputFeasible_iff {K : ℕ} {Υ : Fin K → ℝ} {χ : ℝ} :
    IsEpigraphThroughputFeasible Υ χ ↔ ∀ k : Fin K, χ ≤ Υ k := by rfl

/-- $\chi$ satisfies the epigraph throughput constraint if and only if
$\chi \le \min_{k \in \mathcal{K}} \Upsilon_{2k}$. -/
theorem isEpigraphThroughputFeasible_iff_le_minUserThroughput {K : ℕ} [NeZero K]
    {Υ : Fin K → ℝ} {χ : ℝ} :
    IsEpigraphThroughputFeasible Υ χ ↔ χ ≤ minUserThroughput Υ := by
  rw [isEpigraphThroughputFeasible_iff, le_minUserThroughput_iff]

/-- The worst-case user throughput `minUserThroughput Υ` satisfies the epigraph constraint. -/
theorem isEpigraphThroughputFeasible_minUserThroughput {K : ℕ} [NeZero K] (Υ : Fin K → ℝ) :
    IsEpigraphThroughputFeasible Υ (minUserThroughput Υ) :=
  isEpigraphThroughputFeasible_iff_le_minUserThroughput.mpr le_rfl

/-- Joint feasibility predicate for the epigraph reformulation $\mathcal{P}_{1.1}$. -/
def IsP1EpigraphFeasible {N K F : ℕ} (δ_t B_1k β₀ α σ_sq Q S δ_d P_max : ℝ)
    (q_I q_F : EuclideanPlane) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (p_1 d_1 : Fin N → Fin K → ℝ) (Υ : Fin K → ℝ) (v : P1DecisionVars N K F) (χ : ℝ) : Prop :=
  IsEpigraphThroughputFeasible Υ χ ∧
    IsP1Feasible δ_t B_1k β₀ α σ_sq Q S δ_d P_max q_I q_F req n_1k n_2k p_1 d_1 v

/-- Unfolding equivalence for `IsP1EpigraphFeasible`. -/
theorem isP1EpigraphFeasible_iff {N K F : ℕ} {δ_t B_1k β₀ α σ_sq Q S δ_d P_max : ℝ}
    {q_I q_F : EuclideanPlane} {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ}
    {p_1 d_1 : Fin N → Fin K → ℝ} {Υ : Fin K → ℝ} {v : P1DecisionVars N K F} {χ : ℝ} :
    IsP1EpigraphFeasible δ_t B_1k β₀ α σ_sq Q S δ_d P_max q_I q_F req n_1k n_2k p_1 d_1 Υ v χ ↔
      IsEpigraphThroughputFeasible Υ χ ∧
        IsP1Feasible δ_t B_1k β₀ α σ_sq Q S δ_d P_max q_I q_F req n_1k n_2k p_1 d_1 v := by rfl

/-- Equivalence between the epigraph problem $\mathcal{P}_{1.1}$ and the max-min problem
$\mathcal{P}_1$. -/
theorem isP1EpigraphFeasible_iff_le_minUserThroughput {N K F : ℕ} [NeZero K]
    {δ_t B_1k β₀ α σ_sq Q S δ_d P_max : ℝ} {q_I q_F : EuclideanPlane}
    {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ} {p_1 d_1 : Fin N → Fin K → ℝ}
    {Υ : Fin K → ℝ} {v : P1DecisionVars N K F} {χ : ℝ} :
    IsP1EpigraphFeasible δ_t B_1k β₀ α σ_sq Q S δ_d P_max q_I q_F req n_1k n_2k p_1 d_1 Υ v χ ↔
      χ ≤ minUserThroughput Υ ∧
        IsP1Feasible δ_t B_1k β₀ α σ_sq Q S δ_d P_max q_I q_F req n_1k n_2k p_1 d_1 v := by
  rw [isP1EpigraphFeasible_iff, isEpigraphThroughputFeasible_iff_le_minUserThroughput]

/-! ### Section III-B: Subproblem 1 — Cache Placement Optimization -/

/-- Average-rate satellite-to-UAV backhaul delivery constraint
$\delta_t \sum_{n=n_{1k}}^{n_{2k}} \bar{r}_{1k} \ge (1 - \eta_f) Q$. -/
def IsAvgBackhaulDelivered {N : ℕ} (δ_t r_bar_1k Q η_f : ℝ) (n_1k n_2k : ℕ) : Prop :=
  (1 - η_f) * Q ≤ δ_t * ∑ n : Fin N, if n_1k ≤ n.val ∧ n.val ≤ n_2k then r_bar_1k else 0

/-- Unfolding equivalence for `IsAvgBackhaulDelivered`. -/
@[simp]
theorem isAvgBackhaulDelivered_iff {N : ℕ} {δ_t r_bar_1k Q η_f : ℝ} {n_1k n_2k : ℕ} :
    IsAvgBackhaulDelivered (N := N) δ_t r_bar_1k Q η_f n_1k n_2k ↔
      (1 - η_f) * Q ≤
        δ_t * ∑ n : Fin N, if n_1k ≤ n.val ∧ n.val ≤ n_2k then r_bar_1k else 0 := by rfl

/-- When content $f$ is cached ($\eta_f = 1$), the average-rate backhaul constraint holds
automatically for $\delta_t \ge 0$ and $\bar{r}_{1k} \ge 0$. -/
theorem isAvgBackhaulDelivered_of_cached {N : ℕ} {δ_t r_bar_1k Q : ℝ} (hδ : 0 ≤ δ_t)
    (hr : 0 ≤ r_bar_1k) (n_1k n_2k : ℕ) :
    IsAvgBackhaulDelivered (N := N) δ_t r_bar_1k Q 1 n_1k n_2k := by
  rw [isAvgBackhaulDelivered_iff, sub_self, zero_mul]
  refine mul_nonneg hδ (Finset.sum_nonneg fun n _ ↦ ?_)
  split_ifs
  · exact hr
  · exact le_rfl

/-- Feasibility predicate for the binary cache placement subproblem
$\mathcal{P}_1^{\boldsymbol{\eta}}$. -/
def IsCacheSubproblemBinaryFeasible {N K F : ℕ} (δ_t Q S : ℝ) (r_bar_1 : Fin K → ℝ)
    (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ) (Υ : (Fin F → ℝ) → Fin K → ℝ)
    (η : Fin F → ℝ) (χ : ℝ) : Prop :=
  (∀ k : Fin K,
    IsAvgBackhaulDelivered (N := N) δ_t (r_bar_1 k) Q (η (req k)) (n_1k k) (n_2k k)) ∧
  IsEpigraphThroughputFeasible (Υ η) χ ∧
  IsBinaryCachePlacement η ∧
  IsCacheCapacityFeasible S η

/-- Unfolding equivalence for `IsCacheSubproblemBinaryFeasible`. -/
theorem isCacheSubproblemBinaryFeasible_iff {N K F : ℕ} {δ_t Q S : ℝ} {r_bar_1 : Fin K → ℝ}
    {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ} {Υ : (Fin F → ℝ) → Fin K → ℝ}
    {η : Fin F → ℝ} {χ : ℝ} :
    IsCacheSubproblemBinaryFeasible (N := N) δ_t Q S r_bar_1 req n_1k n_2k Υ η χ ↔
      (∀ k : Fin K,
        IsAvgBackhaulDelivered (N := N) δ_t (r_bar_1 k) Q (η (req k)) (n_1k k) (n_2k k)) ∧
      IsEpigraphThroughputFeasible (Υ η) χ ∧
      IsBinaryCachePlacement η ∧
      IsCacheCapacityFeasible S η := by rfl

/-- Feasibility predicate for the continuously relaxed cache placement subproblems
$\mathcal{P}_{1.1}^{\boldsymbol{\eta}}$, $\mathcal{P}_{1.2}^{\boldsymbol{\eta}}$, and
$\mathcal{P}_{1.3}^{\boldsymbol{\eta}}$. -/
def IsCacheSubproblemRelaxedFeasible {N K F : ℕ} (δ_t Q S : ℝ) (r_bar_1 : Fin K → ℝ)
    (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ) (Υ : (Fin F → ℝ) → Fin K → ℝ)
    (η : Fin F → ℝ) (χ : ℝ) : Prop :=
  IsRelaxedCachePlacement η ∧
  (∀ k : Fin K,
    IsAvgBackhaulDelivered (N := N) δ_t (r_bar_1 k) Q (η (req k)) (n_1k k) (n_2k k)) ∧
  IsEpigraphThroughputFeasible (Υ η) χ ∧
  IsCacheCapacityFeasible S η

/-- Unfolding equivalence for `IsCacheSubproblemRelaxedFeasible`. -/
theorem isCacheSubproblemRelaxedFeasible_iff {N K F : ℕ} {δ_t Q S : ℝ} {r_bar_1 : Fin K → ℝ}
    {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ} {Υ : (Fin F → ℝ) → Fin K → ℝ}
    {η : Fin F → ℝ} {χ : ℝ} :
    IsCacheSubproblemRelaxedFeasible (N := N) δ_t Q S r_bar_1 req n_1k n_2k Υ η χ ↔
      IsRelaxedCachePlacement η ∧
      (∀ k : Fin K,
        IsAvgBackhaulDelivered (N := N) δ_t (r_bar_1 k) Q (η (req k)) (n_1k k) (n_2k k)) ∧
      IsEpigraphThroughputFeasible (Υ η) χ ∧
      IsCacheCapacityFeasible S η := by rfl

/-- Every feasible solution of the binary cache placement subproblem
$\mathcal{P}_1^{\boldsymbol{\eta}}$ is feasible for the continuous relaxation
$\mathcal{P}_{1.1}^{\boldsymbol{\eta}}$. -/
theorem IsCacheSubproblemBinaryFeasible.isCacheSubproblemRelaxedFeasible {N K F : ℕ}
    {δ_t Q S : ℝ} {r_bar_1 : Fin K → ℝ} {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ}
    {Υ : (Fin F → ℝ) → Fin K → ℝ} {η : Fin F → ℝ} {χ : ℝ}
    (h : IsCacheSubproblemBinaryFeasible (N := N) δ_t Q S r_bar_1 req n_1k n_2k Υ η χ) :
    IsCacheSubproblemRelaxedFeasible (N := N) δ_t Q S r_bar_1 req n_1k n_2k Υ η χ :=
  ⟨h.2.2.1.isRelaxedCachePlacement, h.1, h.2.1, h.2.2.2⟩

/-- Whenever a feasible solution $(\boldsymbol{\eta}, \chi)$ of the relaxed cache placement
subproblem converges to binary values $\eta_f \in \{0, 1\}$, the relaxation is tight and
$(\boldsymbol{\eta}, \chi)$ is feasible for the original binary subproblem
$\mathcal{P}_1^{\boldsymbol{\eta}}$. -/
theorem IsCacheSubproblemRelaxedFeasible.isCacheSubproblemBinaryFeasible_of_binary {N K F : ℕ}
    {δ_t Q S : ℝ} {r_bar_1 : Fin K → ℝ} {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ}
    {Υ : (Fin F → ℝ) → Fin K → ℝ} {η : Fin F → ℝ} {χ : ℝ}
    (h : IsCacheSubproblemRelaxedFeasible (N := N) δ_t Q S r_bar_1 req n_1k n_2k Υ η χ)
    (hbin : IsBinaryCachePlacement η) :
    IsCacheSubproblemBinaryFeasible (N := N) δ_t Q S r_bar_1 req n_1k n_2k Υ η χ :=
  ⟨h.2.1, h.2.2.1, hbin, h.2.2.2⟩

/-- Counterexample showing that without the binary convergence condition $\eta_f \in \{0, 1\}$ of
Remark 1, a feasible point of the continuous relaxation $\mathcal{P}_{1.3}^{\boldsymbol{\eta}}$
need not be feasible for the binary cache placement subproblem
$\mathcal{P}_1^{\boldsymbol{\eta}}$ (Remark 2, `SatUAVCache_Arxiv.tex`, line 478): for
$N = 1$, $K = 1$, $F = 2$, $S = 1 < F$, $\delta_t = 1/2$, $Q = 40$, $\bar{r}_{1,0} = 40$, the
fractional cache allocation $\eta = (1/2, 0)$ satisfies `IsCacheSubproblemRelaxedFeasible` with
$\chi = 0$ but violates `IsCacheSubproblemBinaryFeasible`. -/
theorem exists_cacheSubproblemRelaxedFeasible_not_binary :
    ∃ η : Fin 2 → ℝ,
      IsCacheSubproblemRelaxedFeasible (N := 1) (1 / 2) 40 1 (fun _ : Fin 1 ↦ 40)
        (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)
        (fun _ _ ↦ 0) η 0 ∧
      ¬ IsCacheSubproblemBinaryFeasible (N := 1) (1 / 2) 40 1 (fun _ : Fin 1 ↦ 40)
        (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)
        (fun _ _ ↦ 0) η 0 := by
  let η : Fin 2 → ℝ := fun f ↦ if f = 0 then 1 / 2 else 0
  refine ⟨η, ?_, ?_⟩
  · refine ⟨?_, fun _ ↦ ?_, fun _ ↦ le_rfl, ?_⟩
    · rw [isRelaxedCachePlacement_iff]
      intro f
      fin_cases f
      · simp [η]
        norm_num
      · simp [η]
    · rw [isAvgBackhaulDelivered_iff]
      simp [η]
      norm_num
    · rw [isCacheCapacityFeasible_iff, Fin.sum_univ_two]
      simp [η]
      norm_num
  · intro hbin
    have h01 := isBinaryCachePlacement_iff.mp hbin.2.2.1 0
    rcases h01 with h0 | h1
    · simp [η] at h0
    · simp [η] at h1

/-- Convex quadratic binary-enforcement penalty function $\mathbb{P}(\eta_f) = \eta_f (\eta_f - 1)$
penalizing non-binary cache placement values in $(0, 1)$. -/
def cachePenalty (η_f : ℝ) : ℝ := η_f * (η_f - 1)

/-- Unfolding lemma for `cachePenalty`. -/
theorem cachePenalty_def (η_f : ℝ) : cachePenalty η_f = η_f * (η_f - 1) := by rfl

/-- The binary penalty function vanishes at $\eta_f = 0$. -/
@[simp]
theorem cachePenalty_zero : cachePenalty 0 = 0 := by simp [cachePenalty_def]

/-- The binary penalty function vanishes at $\eta_f = 1$. -/
@[simp]
theorem cachePenalty_one : cachePenalty 1 = 0 := by simp [cachePenalty_def]

/-- On the relaxed interval $\eta_f \in [0, 1]$, $\mathbb{P}(\eta_f) \le 0$. -/
theorem cachePenalty_nonpos_of_mem_Icc {η_f : ℝ} (h0 : 0 ≤ η_f) (h1 : η_f ≤ 1) :
    cachePenalty η_f ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr h1)

/-- On the open interval $\eta_f \in (0, 1)$, $\mathbb{P}(\eta_f) < 0$. -/
theorem cachePenalty_neg_of_mem_Ioo {η_f : ℝ} (h0 : 0 < η_f) (h1 : η_f < 1) :
    cachePenalty η_f < 0 :=
  mul_neg_of_pos_of_neg h0 (sub_neg.mpr h1)

/-- $\mathbb{P}(\eta_f) = 0$ if and only if $\eta_f \in \{0, 1\}$. -/
theorem cachePenalty_eq_zero_iff {η_f : ℝ} :
    cachePenalty η_f = 0 ↔ η_f = 0 ∨ η_f = 1 := by
  rw [cachePenalty_def, mul_eq_zero, sub_eq_zero]

/-- For a relaxed cache placement vector $\boldsymbol{\eta} \in [0, 1]^F$, the total penalty sum
$\sum_{f \in \mathcal{F}} \mathbb{P}(\eta_f)$ is nonpositive. -/
theorem sum_cachePenalty_nonpos {F : ℕ} {η : Fin F → ℝ} (hη : IsRelaxedCachePlacement η) :
    ∑ f : Fin F, cachePenalty (η f) ≤ 0 := by
  have hη' := isRelaxedCachePlacement_iff.mp hη
  exact Finset.sum_nonpos fun f _ ↦ cachePenalty_nonpos_of_mem_Icc (hη' f).1 (hη' f).2

/-- A relaxed cache placement vector $\boldsymbol{\eta} \in [0, 1]^F$ is binary if and only if its
total penalty vanishes: $\sum_{f \in \mathcal{F}} \mathbb{P}(\eta_f) = 0$. -/
theorem isBinaryCachePlacement_iff_sum_cachePenalty_eq_zero {F : ℕ} {η : Fin F → ℝ}
    (hη : IsRelaxedCachePlacement η) :
    IsBinaryCachePlacement η ↔ ∑ f : Fin F, cachePenalty (η f) = 0 := by
  have hη' := isRelaxedCachePlacement_iff.mp hη
  rw [isBinaryCachePlacement_iff]
  constructor
  · intro hbin
    exact Finset.sum_eq_zero fun f _ ↦ cachePenalty_eq_zero_iff.mpr (hbin f)
  · intro hsum f
    have hneg_sum : ∑ i : Fin F, -cachePenalty (η i) = 0 := by
      rw [Finset.sum_neg_distrib, hsum, neg_zero]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin F)), 0 ≤ -cachePenalty (η i) := fun i _ ↦
      neg_nonneg.mpr (cachePenalty_nonpos_of_mem_Icc (hη' i).1 (hη' i).2)
    have hf0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hneg_sum f (Finset.mem_univ f)
    exact cachePenalty_eq_zero_iff.mp (neg_eq_zero.mp hf0)

/-- Derivative $\nabla \mathbb{P}(\eta_f^{(j)}) = 2 \eta_f^{(j)} - 1$ of `cachePenalty`. -/
def cachePenaltyDeriv (η_fj : ℝ) : ℝ := 2 * η_fj - 1

/-- Unfolding lemma for `cachePenaltyDeriv`. -/
theorem cachePenaltyDeriv_def (η_fj : ℝ) : cachePenaltyDeriv η_fj = 2 * η_fj - 1 := by rfl

/-- `cachePenalty` has derivative `cachePenaltyDeriv η_fj` at $\eta_f^{(j)} \in \mathbb{R}$. -/
theorem hasDerivAt_cachePenalty (η_fj : ℝ) :
    HasDerivAt cachePenalty (cachePenaltyDeriv η_fj) η_fj := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 η_fj := hasDerivAt_id η_fj
  have h2 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 η_fj := h1.sub_const 1
  have h3 : HasDerivAt (fun x : ℝ ↦ x * (x - 1)) (1 * (η_fj - 1) + η_fj * 1) η_fj := h1.mul h2
  change HasDerivAt (fun x : ℝ ↦ x * (x - 1)) (cachePenaltyDeriv η_fj) η_fj
  convert h3 using 1
  rw [cachePenaltyDeriv_def]
  ring

/-- The derivative `cachePenaltyDeriv` is monotone on $\mathbb{R}$. -/
theorem monotone_cachePenaltyDeriv : Monotone cachePenaltyDeriv := by
  intro x y hxy
  rw [cachePenaltyDeriv_def, cachePenaltyDeriv_def]
  linarith

/-- The binary cache penalty function $\mathbb{P}(\eta_f) = \eta_f(\eta_f - 1)$ is convex on
$\mathbb{R}$. -/
theorem convexOn_cachePenalty : ConvexOn ℝ Set.univ cachePenalty := by
  apply Monotone.convexOn_univ_of_deriv
  · exact fun x ↦ (hasDerivAt_cachePenalty x).differentiableAt
  · intro x y hxy
    rw [(hasDerivAt_cachePenalty x).deriv, (hasDerivAt_cachePenalty y).deriv]
    exact monotone_cachePenaltyDeriv hxy

/-- Scaled first-order Taylor expansion
$\widehat{\mathbb{P}}(\eta_f) = \kappa \left(\mathbb{P}(\eta_f^{(j)}) +
\nabla \mathbb{P}(\eta_f^{(j)}) (\eta_f - \eta_f^{(j)})\right)$ of $\kappa \mathbb{P}(\eta_f)$. -/
def cachePenaltyTaylor (κ η_fj η_f : ℝ) : ℝ :=
  κ * (cachePenalty η_fj + cachePenaltyDeriv η_fj * (η_f - η_fj))

/-- Unfolding lemma for `cachePenaltyTaylor`. -/
theorem cachePenaltyTaylor_def (κ η_fj η_f : ℝ) :
    cachePenaltyTaylor κ η_fj η_f =
      κ * (cachePenalty η_fj + cachePenaltyDeriv η_fj * (η_f - η_fj)) := by rfl

/-- Simplified linear form of the first-order Taylor penalty approximation:
$\widehat{\mathbb{P}}(\eta_f) = \kappa \left(\eta_f (2 \eta_f^{(j)} - 1) -
(\eta_f^{(j)})^2\right)$. -/
theorem cachePenaltyTaylor_eq_linear (κ η_fj η_f : ℝ) :
    cachePenaltyTaylor κ η_fj η_f = κ * (η_f * (2 * η_fj - 1) - η_fj ^ 2) := by
  rw [cachePenaltyTaylor_def, cachePenalty_def, cachePenaltyDeriv_def]
  ring

/-- Exact quadratic remainder identity:
$\kappa \mathbb{P}(\eta_f) - \widehat{\mathbb{P}}(\eta_f) = \kappa (\eta_f - \eta_f^{(j)})^2$. -/
theorem mul_cachePenalty_sub_cachePenaltyTaylor (κ η_fj η_f : ℝ) :
    κ * cachePenalty η_f - cachePenaltyTaylor κ η_fj η_f = κ * (η_f - η_fj) ^ 2 := by
  rw [cachePenaltyTaylor_def, cachePenalty_def, cachePenalty_def, cachePenaltyDeriv_def]
  ring

/-- For $\kappa \ge 0$, $\widehat{\mathbb{P}}(\eta_f)$ is a global lower bound on
$\kappa \mathbb{P}(\eta_f)$. -/
theorem cachePenaltyTaylor_le_mul_cachePenalty {κ : ℝ} (hκ : 0 ≤ κ) (η_fj η_f : ℝ) :
    cachePenaltyTaylor κ η_fj η_f ≤ κ * cachePenalty η_f := by
  have h := mul_cachePenalty_sub_cachePenaltyTaylor κ η_fj η_f
  have hsq : 0 ≤ κ * (η_f - η_fj) ^ 2 := mul_nonneg hκ (sq_nonneg _)
  linarith

/-- $\widehat{\mathbb{P}}(\eta_f)$ is tight at $\eta_f = \eta_f^{(j)}$. -/
@[simp]
theorem cachePenaltyTaylor_self (κ η_fj : ℝ) :
    cachePenaltyTaylor κ η_fj η_fj = κ * cachePenalty η_fj := by simp [cachePenaltyTaylor_def]

/-- Penalized objective $\chi + \kappa \mathbb{P}(\eta_f)$ of subproblem
$\mathcal{P}_{1.2}^{\boldsymbol{\eta}}$. -/
def cachePenalizedObjective (κ η_f χ : ℝ) : ℝ := χ + κ * cachePenalty η_f

/-- Unfolding lemma for `cachePenalizedObjective`. -/
theorem cachePenalizedObjective_def (κ η_f χ : ℝ) :
    cachePenalizedObjective κ η_f χ = χ + κ * cachePenalty η_f := by rfl

/-- Linearized objective $\chi + \widehat{\mathbb{P}}(\eta_f)$ of subproblem
$\mathcal{P}_{1.3}^{\boldsymbol{\eta}}$. -/
def cacheLinearizedObjective (κ η_fj η_f χ : ℝ) : ℝ := χ + cachePenaltyTaylor κ η_fj η_f

/-- Unfolding lemma for `cacheLinearizedObjective`. -/
theorem cacheLinearizedObjective_def (κ η_fj η_f χ : ℝ) :
    cacheLinearizedObjective κ η_fj η_f χ = χ + cachePenaltyTaylor κ η_fj η_f := by rfl

/-- For $\kappa \ge 0$, the linearized objective of $\mathcal{P}_{1.3}^{\boldsymbol{\eta}}$ is a
global lower bound on the penalized objective of $\mathcal{P}_{1.2}^{\boldsymbol{\eta}}$. -/
theorem cacheLinearizedObjective_le_cachePenalizedObjective {κ : ℝ} (hκ : 0 ≤ κ)
    (η_fj η_f χ : ℝ) :
    cacheLinearizedObjective κ η_fj η_f χ ≤ cachePenalizedObjective κ η_f χ := by
  rw [cacheLinearizedObjective_def, cachePenalizedObjective_def]
  linarith [cachePenaltyTaylor_le_mul_cachePenalty hκ η_fj η_f]

/-- The linearized objective of $\mathcal{P}_{1.3}^{\boldsymbol{\eta}}$ agrees with the penalized
objective of $\mathcal{P}_{1.2}^{\boldsymbol{\eta}}$ at $\eta_f = \eta_f^{(j)}$. -/
@[simp]
theorem cacheLinearizedObjective_self (κ η_fj χ : ℝ) :
    cacheLinearizedObjective κ η_fj η_fj χ = cachePenalizedObjective κ η_fj χ := by
  simp [cacheLinearizedObjective_def, cachePenalizedObjective_def]

/-- Catalog-summed penalized objective
$\chi + \sum_{f \in \mathcal{F}} \kappa \mathbb{P}(\eta_f)$ across all $F$ contents. -/
def cacheCatalogPenalizedObjective {F : ℕ} (κ : ℝ) (η : Fin F → ℝ) (χ : ℝ) : ℝ :=
  χ + ∑ f : Fin F, κ * cachePenalty (η f)

/-- Unfolding lemma for `cacheCatalogPenalizedObjective`. -/
theorem cacheCatalogPenalizedObjective_def {F : ℕ} (κ : ℝ) (η : Fin F → ℝ) (χ : ℝ) :
    cacheCatalogPenalizedObjective κ η χ = χ + ∑ f : Fin F, κ * cachePenalty (η f) := by rfl

/-- Catalog-summed linearized objective
$\chi + \sum_{f \in \mathcal{F}} \widehat{\mathbb{P}}(\eta_f)$ across all $F$ contents. -/
def cacheCatalogLinearizedObjective {F : ℕ} (κ : ℝ) (η_j η : Fin F → ℝ) (χ : ℝ) : ℝ :=
  χ + ∑ f : Fin F, cachePenaltyTaylor κ (η_j f) (η f)

/-- Unfolding lemma for `cacheCatalogLinearizedObjective`. -/
theorem cacheCatalogLinearizedObjective_def {F : ℕ} (κ : ℝ) (η_j η : Fin F → ℝ) (χ : ℝ) :
    cacheCatalogLinearizedObjective κ η_j η χ =
      χ + ∑ f : Fin F, cachePenaltyTaylor κ (η_j f) (η f) := by rfl

/-- For $\kappa \ge 0$, the catalog-summed linearized objective is a global lower bound on the
catalog-summed penalized objective. -/
theorem cacheCatalogLinearizedObjective_le_cacheCatalogPenalizedObjective {F : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (η_j η : Fin F → ℝ) (χ : ℝ) :
    cacheCatalogLinearizedObjective κ η_j η χ ≤ cacheCatalogPenalizedObjective κ η χ := by
  rw [cacheCatalogLinearizedObjective_def, cacheCatalogPenalizedObjective_def]
  have hsum :
      ∑ f : Fin F, cachePenaltyTaylor κ (η_j f) (η f) ≤ ∑ f : Fin F, κ * cachePenalty (η f) :=
    Finset.sum_le_sum fun f _ ↦ cachePenaltyTaylor_le_mul_cachePenalty hκ (η_j f) (η f)
  linarith

/-- The catalog-summed linearized objective is tight at
$\boldsymbol{\eta} = \boldsymbol{\eta}^{(j)}$. -/
@[simp]
theorem cacheCatalogLinearizedObjective_self {F : ℕ} (κ : ℝ) (η_j : Fin F → ℝ) (χ : ℝ) :
    cacheCatalogLinearizedObjective κ η_j η_j χ = cacheCatalogPenalizedObjective κ η_j χ := by
  simp [cacheCatalogLinearizedObjective_def, cacheCatalogPenalizedObjective_def]

/-- On the relaxed domain $\boldsymbol{\eta} \in [0, 1]^F$ with $\kappa \ge 0$, the penalized
objective never exceeds $\chi$. -/
theorem cacheCatalogPenalizedObjective_le_chi {F : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {η : Fin F → ℝ}
    (hη : IsRelaxedCachePlacement η) (χ : ℝ) :
    cacheCatalogPenalizedObjective κ η χ ≤ χ := by
  rw [cacheCatalogPenalizedObjective_def, ← Finset.mul_sum]
  have hpen : κ * ∑ f : Fin F, cachePenalty (η f) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hκ (sum_cachePenalty_nonpos hη)
  linarith

/-- For $\kappa > 0$, a relaxed cache placement vector $\boldsymbol{\eta} \in [0, 1]^F$ achieves
zero penalty gap if and only if $\boldsymbol{\eta}$ is binary. -/
theorem cacheCatalogPenalizedObjective_eq_chi_iff_binary {F : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {η : Fin F → ℝ} (hη : IsRelaxedCachePlacement η) (χ : ℝ) :
    cacheCatalogPenalizedObjective κ η χ = χ ↔ IsBinaryCachePlacement η := by
  rw [cacheCatalogPenalizedObjective_def, ← Finset.mul_sum, add_eq_left,
    mul_eq_zero_iff_left hκ.ne', isBinaryCachePlacement_iff_sum_cachePenalty_eq_zero hη]

/-! ### Section III-C: Subproblem 2 — UAV Bandwidth and Transmit Power Optimization & Lemma 2 -/

/-- Per-slot spectral efficiency factor
$\Phi_{\mathbf{p}}^n = \log_2\left(1 + \frac{e^{-E} p_{2k}^n \beta_0}
{(H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2} \sigma^2}\right)$
in subproblem $\mathcal{P}_1^{\mathbf{b}, \mathbf{p}}$. -/
noncomputable def phiPower (p_2k β₀ H_u α σ_sq : ℝ) (q_n w_k : EuclideanPlane) : ℝ :=
  Real.logb 2
    (1 + Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ /
      ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq))

/-- Unfolding lemma for `phiPower`. -/
theorem phiPower_def (p_2k β₀ H_u α σ_sq : ℝ) (q_n w_k : EuclideanPlane) :
    phiPower p_2k β₀ H_u α σ_sq q_n w_k =
      Real.logb 2
        (1 + Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ /
          ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq)) := by rfl

/-- The analytical access-rate lower bound $\bar{r}_{2k}^n$ factors as
$b_{2k}^n B_{2k} \Phi_{\mathbf{p}}^n$. -/
theorem accessRateLowerBound_eq_mul_phiPower (b_2k B_2k p_2k β₀ H_u α σ_sq : ℝ)
    (q_n w_k : EuclideanPlane) :
    accessRateLowerBound b_2k B_2k p_2k β₀ H_u α σ_sq q_n w_k =
      b_2k * B_2k * phiPower p_2k β₀ H_u α σ_sq q_n w_k := by
  rw [accessRateLowerBound_def, phiPower_def]

/-- `phiPower` is nonnegative whenever transmit power and reference gain are nonnegative and
altitude and noise variance are strictly positive. -/
theorem phiPower_nonneg {p_2k β₀ H_u α σ_sq : ℝ} {q_n w_k : EuclideanPlane} (hp : 0 ≤ p_2k)
    (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hσ : 0 < σ_sq) :
    0 ≤ phiPower p_2k β₀ H_u α σ_sq q_n w_k := by
  rw [phiPower_def]
  have hnum : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hp) hβ
  have hden : 0 < (uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq :=
    mul_pos (Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' q_n w_k) (α / 2)) hσ
  have hdiv : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ /
      ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq) := div_nonneg hnum hden.le
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- `phiPower` is monotone increasing in the UAV transmit power $p_{2k} \ge 0$. -/
theorem phiPower_mono_power {p₁ p₂ β₀ H_u α σ_sq : ℝ} {q_n w_k : EuclideanPlane}
    (hp1 : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hσ : 0 < σ_sq) :
    phiPower p₁ β₀ H_u α σ_sq q_n w_k ≤ phiPower p₂ β₀ H_u α σ_sq q_n w_k := by
  rw [phiPower_def, phiPower_def]
  have hden : 0 < (uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq :=
    mul_pos (Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' q_n w_k) (α / 2)) hσ
  have hnum1 : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) * p₁ * β₀ :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hp1) hβ
  have hnum_le :
      Real.exp (-Real.eulerMascheroniConstant) * p₁ * β₀ ≤
        Real.exp (-Real.eulerMascheroniConstant) * p₂ * β₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le) hβ
  have hdiv1 : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) * p₁ * β₀ /
      ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq) := div_nonneg hnum1 hden.le
  have hdiv_le :
      Real.exp (-Real.eulerMascheroniConstant) * p₁ * β₀ /
          ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq) ≤
        Real.exp (-Real.eulerMascheroniConstant) * p₂ * β₀ /
          ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq) :=
    div_le_div_of_nonneg_right hnum_le hden.le
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

private theorem hasDerivAt_neg_logb_one_add_mul {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) :
    HasDerivAt (-(fun x : ℝ ↦ Real.logb 2 (1 + c * x)))
      (-c / ((1 + c * p) * Real.log 2)) p := by
  have hpos : 0 < 1 + c * p := by nlinarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + c * x) (0 + c * 1) p :=
    (hasDerivAt_const p (1 : ℝ)).add ((hasDerivAt_id p).const_mul c)
  have hlogb : HasDerivAt (fun x : ℝ ↦ Real.logb 2 (1 + c * x))
      (((0 + c * 1) / (1 + c * p)) / Real.log 2) p := by
    unfold Real.logb
    exact (hlin.log hpos.ne').div_const (Real.log 2)
  have hneg := hlogb.neg
  have heq : -(((0 + c * 1) / (1 + c * p)) / Real.log 2) = -c / ((1 + c * p) * Real.log 2) := by
    rw [div_div]
    ring
  rwa [heq] at hneg

private theorem concaveOn_logb_one_add_mul {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ici 0) (fun p : ℝ ↦ Real.logb 2 (1 + c * p)) := by
  rw [← neg_convexOn_iff]
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0)
  · exact fun p hp ↦ (hasDerivAt_neg_logb_one_add_mul hc hp).continuousAt.continuousWithinAt
  · intro p hp
    have hp0 : 0 ≤ p := le_of_lt (by simpa [interior_Ici] using hp)
    exact (hasDerivAt_neg_logb_one_add_mul hc hp0).differentiableAt.differentiableWithinAt
  · intro p₁ hp₁ p₂ hp₂ hp12
    have hp10 : 0 ≤ p₁ := le_of_lt (by simpa [interior_Ici] using hp₁)
    have hp20 : 0 ≤ p₂ := le_of_lt (by simpa [interior_Ici] using hp₂)
    rw [(hasDerivAt_neg_logb_one_add_mul hc hp10).deriv,
      (hasDerivAt_neg_logb_one_add_mul hc hp20).deriv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hd1 : 0 < (1 + c * p₁) * Real.log 2 := mul_pos (by nlinarith) hlog2
    have hd_le : (1 + c * p₁) * Real.log 2 ≤ (1 + c * p₂) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) hlog2.le
    have hdiv : c / ((1 + c * p₂) * Real.log 2) ≤ c / ((1 + c * p₁) * Real.log 2) :=
      div_le_div_of_nonneg_left hc hd1 hd_le
    linarith [neg_div ((1 + c * p₁) * Real.log 2) c, neg_div ((1 + c * p₂) * Real.log 2) c]

/-- The spectral efficiency function $p_{2k} \mapsto \Phi_{\mathbf{p}}^n(p_{2k})$ is concave on
$[0, \infty)$, ensuring convexity of the slack constraint
$\Phi_{\mathbf{p}}^n \ge \bar{\Phi}_{\mathbf{p}}^n$ in subproblem
$\mathcal{P}_{1.1}^{\mathbf{b}, \mathbf{p}}$. -/
theorem concaveOn_phiPower {β₀ H_u α σ_sq : ℝ} {q_n w_k : EuclideanPlane} (hβ : 0 ≤ β₀)
    (hH : 0 < H_u) (hσ : 0 < σ_sq) :
    ConcaveOn ℝ (Set.Ici 0) (fun p_2k ↦ phiPower p_2k β₀ H_u α σ_sq q_n w_k) := by
  let c := Real.exp (-Real.eulerMascheroniConstant) * β₀ /
    ((uavGuSqDist H_u q_n w_k) ^ (α / 2) * σ_sq)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (Real.exp_pos _).le hβ)
    (mul_pos (Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' q_n w_k) (α / 2)) hσ).le
  have hfun : (fun p_2k ↦ phiPower p_2k β₀ H_u α σ_sq q_n w_k) =
      (fun p_2k ↦ Real.logb 2 (1 + c * p_2k)) := by
    ext p_2k
    rw [phiPower_def]
    congr 2
    dsimp [c]
    ring
  rw [hfun]
  exact concaveOn_logb_one_add_mul hc

/-- Pulling a constant scalar factor out of `slotWindowSum` on the left. -/
theorem slotWindowSum_const_mul {N : ℕ} (n_start : ℕ) (c : ℝ) (r : Fin N → ℝ) :
    slotWindowSum n_start (fun n ↦ c * r n) = c * slotWindowSum n_start r := by
  rw [slotWindowSum_def, slotWindowSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> ring

/-- Pulling a constant scalar factor out of `slotWindowSum` on the right. -/
theorem slotWindowSum_mul_const {N : ℕ} (n_start : ℕ) (r : Fin N → ℝ) (c : ℝ) :
    slotWindowSum n_start (fun n ↦ r n * c) = slotWindowSum n_start r * c := by
  rw [slotWindowSum_def, slotWindowSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> ring

/-- Slack-substituted cumulative throughput expression
$\bar{\zeta}_{\mathbf{b}, \mathbf{p}}^n = \delta_t P_{k,f} B_{2k}
\left[\eta_f \sum_{n=n_{1k}}^N b_{2k}^n \bar{\Phi}_{\mathbf{p}}^n +
(1 - \eta_f) \sum_{n=n_{2k}+1}^N b_{2k}^n \bar{\Phi}_{\mathbf{p}}^n\right]$. -/
noncomputable def zetaBarPower {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_k φ_bar : Fin N → ℝ) : ℝ :=
  δ_t * P_kf * B_2k *
    (η_f * slotWindowSum n_1k (fun n ↦ b_k n * φ_bar n) +
      (1 - η_f) * slotWindowSum (n_2k + 1) (fun n ↦ b_k n * φ_bar n))

/-- Unfolding lemma for `zetaBarPower`. -/
theorem zetaBarPower_def {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_k φ_bar : Fin N → ℝ) :
    zetaBarPower δ_t P_kf B_2k η_f n_1k n_2k b_k φ_bar =
      δ_t * P_kf * B_2k *
        (η_f * slotWindowSum n_1k (fun n ↦ b_k n * φ_bar n) +
          (1 - η_f) * slotWindowSum (n_2k + 1) (fun n ↦ b_k n * φ_bar n)) := by rfl

/-- `zetaBarPower` coincides with `userThroughput` evaluated on
$n \mapsto b_{2k}^n B_{2k} \bar{\Phi}_{\mathbf{p}}^n$. -/
theorem zetaBarPower_eq_userThroughput {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_k φ_bar : Fin N → ℝ) :
    zetaBarPower δ_t P_kf B_2k η_f n_1k n_2k b_k φ_bar =
      userThroughput δ_t P_kf η_f n_1k n_2k (fun n ↦ b_k n * B_2k * φ_bar n) := by
  have h1 : slotWindowSum n_1k (fun n ↦ b_k n * B_2k * φ_bar n) =
      B_2k * slotWindowSum n_1k (fun n ↦ b_k n * φ_bar n) := by
    rw [← slotWindowSum_const_mul]
    exact congrArg (slotWindowSum n_1k) (funext fun n ↦ by ring)
  have h2 : slotWindowSum (n_2k + 1) (fun n ↦ b_k n * B_2k * φ_bar n) =
      B_2k * slotWindowSum (n_2k + 1) (fun n ↦ b_k n * φ_bar n) := by
    rw [← slotWindowSum_const_mul]
    exact congrArg (slotWindowSum (n_2k + 1)) (funext fun n ↦ by ring)
  rw [zetaBarPower_def, userThroughput_def, h1, h2]
  ring

/-- When $\bar{\Phi}_{\mathbf{p}}^n \le \Phi_{\mathbf{p}}^n$ for all $n$,
$\bar{\zeta}_{\mathbf{b}, \mathbf{p}}^n$ is a lower bound on the user throughput
$\Upsilon_{2k}$. -/
theorem zetaBarPower_le_userThroughput {N : ℕ} {δ_t P_kf B_2k η_f β₀ H_u α σ_sq : ℝ}
    (hδ : 0 ≤ δ_t) (hP : 0 ≤ P_kf) (hB : 0 ≤ B_2k) (hη0 : 0 ≤ η_f) (hη1 : η_f ≤ 1)
    (n_1k n_2k : ℕ) {b_k p_k φ_bar : Fin N → ℝ} {q_n : Fin N → EuclideanPlane}
    {w_k : EuclideanPlane} (hb : ∀ n : Fin N, 0 ≤ b_k n)
    (hφ : ∀ n : Fin N, φ_bar n ≤ phiPower (p_k n) β₀ H_u α σ_sq (q_n n) w_k) :
    zetaBarPower δ_t P_kf B_2k η_f n_1k n_2k b_k φ_bar ≤
      userThroughput δ_t P_kf η_f n_1k n_2k
        (fun n ↦ accessRateLowerBound (b_k n) B_2k (p_k n) β₀ H_u α σ_sq (q_n n) w_k) := by
  rw [zetaBarPower_eq_userThroughput]
  refine userThroughput_mono_rate hδ hP hη0 hη1 n_1k n_2k fun n ↦ ?_
  rw [accessRateLowerBound_eq_mul_phiPower]
  exact mul_le_mul_of_nonneg_left (hφ n) (mul_nonneg (hb n) hB)

/-- Difference-of-squares polarization identity:
$b \bar{\Phi} = \frac{1}{4}\left((b + \bar{\Phi})^2 - (b - \bar{\Phi})^2\right)$. -/
theorem bilinear_eq_quarter_sq_sub_sq (b φ : ℝ) :
    b * φ = ((b + φ) ^ 2 - (b - φ) ^ 2) / 4 := by ring

/-- First-order Taylor lower bound for $\frac{1}{4}(b + \bar{\Phi})^2$ around
$(b^{(j)}, \bar{\Phi}^{(j)})$. -/
theorem quarter_sq_add_ge_taylor (b_j φ_j b φ : ℝ) :
    (b_j + φ_j) ^ 2 / 4 + (b_j + φ_j) / 2 * (b - b_j + φ - φ_j) ≤ (b + φ) ^ 2 / 4 := by
  have h : (b + φ) ^ 2 / 4 - ((b_j + φ_j) ^ 2 / 4 + (b_j + φ_j) / 2 * (b - b_j + φ - φ_j)) =
      (b - b_j + (φ - φ_j)) ^ 2 / 4 := by ring
  have hsq : 0 ≤ (b - b_j + (φ - φ_j)) ^ 2 / 4 := div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Concave quadratic surrogate $\Theta_{\mathbf{b}, \mathbf{p}}^n$ lower-bounding the bilinear
product $b_{2k}^n \bar{\Phi}_{\mathbf{p}}^n$. -/
noncomputable def thetaBilinearSurrogate (b_j φ_j b φ : ℝ) : ℝ :=
  (b_j + φ_j) ^ 2 / 4 + (b_j + φ_j) / 2 * (b - b_j + φ - φ_j) - (b - φ) ^ 2 / 4

/-- Unfolding lemma for `thetaBilinearSurrogate`. -/
theorem thetaBilinearSurrogate_def (b_j φ_j b φ : ℝ) :
    thetaBilinearSurrogate b_j φ_j b φ =
      (b_j + φ_j) ^ 2 / 4 + (b_j + φ_j) / 2 * (b - b_j + φ - φ_j) - (b - φ) ^ 2 / 4 := by rfl

/-- Exact quadratic remainder identity:
$b \bar{\Phi} - \Theta_{\mathbf{b}, \mathbf{p}}^n =
\frac{1}{4}\left((b - b^{(j)}) + (\bar{\Phi} - \bar{\Phi}^{(j)})\right)^2$. -/
theorem mul_sub_thetaBilinearSurrogate (b_j φ_j b φ : ℝ) :
    b * φ - thetaBilinearSurrogate b_j φ_j b φ = (b - b_j + (φ - φ_j)) ^ 2 / 4 := by
  rw [thetaBilinearSurrogate_def]
  ring

/-- The surrogate $\Theta_{\mathbf{b}, \mathbf{p}}^n$ is a global lower bound on
$b_{2k}^n \bar{\Phi}_{\mathbf{p}}^n$. -/
theorem thetaBilinearSurrogate_le_mul (b_j φ_j b φ : ℝ) :
    thetaBilinearSurrogate b_j φ_j b φ ≤ b * φ := by
  have h := mul_sub_thetaBilinearSurrogate b_j φ_j b φ
  have hsq : 0 ≤ (b - b_j + (φ - φ_j)) ^ 2 / 4 := div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- The surrogate $\Theta_{\mathbf{b}, \mathbf{p}}^n$ is tight at
$(b, \bar{\Phi}) = (b^{(j)}, \bar{\Phi}^{(j)})$. -/
@[simp]
theorem thetaBilinearSurrogate_self (b_j φ_j : ℝ) :
    thetaBilinearSurrogate b_j φ_j b_j φ_j = b_j * φ_j := by
  rw [thetaBilinearSurrogate_def]
  ring

/-- Joint concavity of the bilinear surrogate
$(b, \bar{\Phi}) \mapsto \Theta_{\mathbf{b}, \mathbf{p}}^n(b, \bar{\Phi})$ on $\mathbb{R}^2$. -/
theorem concaveOn_thetaBilinearSurrogate (b_j φ_j : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ × ℝ ↦ thetaBilinearSurrogate b_j φ_j x.1 x.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  have hsq : 0 ≤ (1 - b) * b * (x.1 - x.2 - (y.1 - y.2)) ^ 2 / 4 :=
    div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (by norm_num)
  simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    thetaBilinearSurrogate_def]
  linarith [show
    ((b_j + φ_j) ^ 2 / 4 +
        (b_j + φ_j) / 2 * ((1 - b) * x.1 + b * y.1 - b_j + ((1 - b) * x.2 + b * y.2) - φ_j) -
        ((1 - b) * x.1 + b * y.1 - ((1 - b) * x.2 + b * y.2)) ^ 2 / 4) -
      ((1 - b) * ((b_j + φ_j) ^ 2 / 4 + (b_j + φ_j) / 2 * (x.1 - b_j + x.2 - φ_j) -
          (x.1 - x.2) ^ 2 / 4) +
        b * ((b_j + φ_j) ^ 2 / 4 + (b_j + φ_j) / 2 * (y.1 - b_j + y.2 - φ_j) -
          (y.1 - y.2) ^ 2 / 4)) =
      (1 - b) * b * (x.1 - x.2 - (y.1 - y.2)) ^ 2 / 4 by ring]

/-- Convexified cumulative throughput lower bound
$\widehat{\zeta}_{\mathbf{b}, \mathbf{p}}^n = \delta_t P_{k,f} B_{2k}
\left[\eta_f \sum_{n=n_{1k}}^N \Theta_{\mathbf{b}, \mathbf{p}}^n +
(1 - \eta_f) \sum_{n=n_{2k}+1}^N \Theta_{\mathbf{b}, \mathbf{p}}^n\right]$. -/
noncomputable def zetaHatPower {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_j φ_j b φ_bar : Fin N → ℝ) : ℝ :=
  δ_t * P_kf * B_2k *
    (η_f * slotWindowSum n_1k
        (fun n ↦ thetaBilinearSurrogate (b_j n) (φ_j n) (b n) (φ_bar n)) +
      (1 - η_f) * slotWindowSum (n_2k + 1)
        (fun n ↦ thetaBilinearSurrogate (b_j n) (φ_j n) (b n) (φ_bar n)))

/-- Unfolding lemma for `zetaHatPower`. -/
theorem zetaHatPower_def {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_j φ_j b φ_bar : Fin N → ℝ) :
    zetaHatPower δ_t P_kf B_2k η_f n_1k n_2k b_j φ_j b φ_bar =
      δ_t * P_kf * B_2k *
        (η_f * slotWindowSum n_1k
            (fun n ↦ thetaBilinearSurrogate (b_j n) (φ_j n) (b n) (φ_bar n)) +
          (1 - η_f) * slotWindowSum (n_2k + 1)
            (fun n ↦ thetaBilinearSurrogate (b_j n) (φ_j n) (b n) (φ_bar n))) := by rfl

/-- **Throughput lower bound for the bandwidth and transmit power subproblem**: for any reference
point $(b_{2k}^{n,j}, \bar{\Phi}_{\mathbf{p}}^{n,j})$ and nonnegative system weights
$\delta_t, P_{k,f}, B_{2k} \ge 0$ with $\eta_f \in [0, 1]$,
$\widehat{\zeta}_{\mathbf{b}, \mathbf{p}}^n \le \bar{\zeta}_{\mathbf{b}, \mathbf{p}}^n$. -/
theorem zetaHatPower_le_zetaBarPower {N : ℕ} {δ_t P_kf B_2k η_f : ℝ} (hδ : 0 ≤ δ_t)
    (hP : 0 ≤ P_kf) (hB : 0 ≤ B_2k) (hη0 : 0 ≤ η_f) (hη1 : η_f ≤ 1) (n_1k n_2k : ℕ)
    (b_j φ_j b φ_bar : Fin N → ℝ) :
    zetaHatPower δ_t P_kf B_2k η_f n_1k n_2k b_j φ_j b φ_bar ≤
      zetaBarPower δ_t P_kf B_2k η_f n_1k n_2k b φ_bar := by
  rw [zetaHatPower_def, zetaBarPower_def]
  have hθ : ∀ n : Fin N, thetaBilinearSurrogate (b_j n) (φ_j n) (b n) (φ_bar n) ≤ b n * φ_bar n :=
    fun n ↦ thetaBilinearSurrogate_le_mul (b_j n) (φ_j n) (b n) (φ_bar n)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg (mul_nonneg hδ hP) hB)
  · exact mul_le_mul_of_nonneg_left (slotWindowSum_mono n_1k hθ) hη0
  · exact mul_le_mul_of_nonneg_left (slotWindowSum_mono (n_2k + 1) hθ) (sub_nonneg.mpr hη1)

/-- $\widehat{\zeta}_{\mathbf{b}, \mathbf{p}}^n$ is tight at
$(b, \bar{\Phi}) = (b^{(j)}, \bar{\Phi}^{(j)})$. -/
@[simp]
theorem zetaHatPower_self {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_j φ_j : Fin N → ℝ) :
    zetaHatPower δ_t P_kf B_2k η_f n_1k n_2k b_j φ_j b_j φ_j =
      zetaBarPower δ_t P_kf B_2k η_f n_1k n_2k b_j φ_j := by
  simp [zetaHatPower_def, zetaBarPower_def]

/-- Combining the bilinear surrogate bound with $\bar{\Phi}_{\mathbf{p}}^n \le \Phi_{\mathbf{p}}^n$
shows that $\widehat{\zeta}_{\mathbf{b}, \mathbf{p}}^n$ is a lower bound on the user throughput
$\Upsilon_{2k}$. -/
theorem zetaHatPower_le_userThroughput {N : ℕ} {δ_t P_kf B_2k η_f β₀ H_u α σ_sq : ℝ}
    (hδ : 0 ≤ δ_t) (hP : 0 ≤ P_kf) (hB : 0 ≤ B_2k) (hη0 : 0 ≤ η_f) (hη1 : η_f ≤ 1)
    (n_1k n_2k : ℕ) (b_j φ_j : Fin N → ℝ) {b_k p_k φ_bar : Fin N → ℝ}
    {q_n : Fin N → EuclideanPlane} {w_k : EuclideanPlane} (hb : ∀ n : Fin N, 0 ≤ b_k n)
    (hφ : ∀ n : Fin N, φ_bar n ≤ phiPower (p_k n) β₀ H_u α σ_sq (q_n n) w_k) :
    zetaHatPower δ_t P_kf B_2k η_f n_1k n_2k b_j φ_j b_k φ_bar ≤
      userThroughput δ_t P_kf η_f n_1k n_2k
        (fun n ↦ accessRateLowerBound (b_k n) B_2k (p_k n) β₀ H_u α σ_sq (q_n n) w_k) :=
  (zetaHatPower_le_zetaBarPower hδ hP hB hη0 hη1 n_1k n_2k b_j φ_j b_k φ_bar).trans
    (zetaBarPower_le_userThroughput hδ hP hB hη0 hη1 n_1k n_2k hb hφ)

/-- Feasibility predicate for the original bandwidth and transmit power subproblem
$\mathcal{P}_1^{\mathbf{b}, \mathbf{p}}$. -/
def IsPowerSubproblemOriginalFeasible {N K F : ℕ} (δ_t B_2k β₀ H_u α σ_sq Q S P_max : ℝ)
    (P_kf : Fin K → ℝ) (r_bar_1 : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (q_n : Fin N → EuclideanPlane) (w : Fin K → EuclideanPlane) (η : Fin F → ℝ)
    (b p : Fin N → Fin K → ℝ) (χ : ℝ) : Prop :=
  (∀ k : Fin K,
    χ ≤ userThroughput δ_t (P_kf k) (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ accessRateLowerBound (b n k) B_2k (p n k) β₀ H_u α σ_sq (q_n n) (w k))) ∧
  (∀ k : Fin K,
    IsAvgBackhaulDelivered (N := N) δ_t (r_bar_1 k) Q (η (req k)) (n_1k k) (n_2k k)) ∧
  IsCacheCapacityFeasible S η ∧
  IsBandwidthAllocationFeasible b ∧
  IsPowerAllocationFeasible P_max p

/-- Feasibility predicate for the convexified bandwidth and transmit power subproblem
$\mathcal{P}_{1.1}^{\mathbf{b}, \mathbf{p}}$. -/
def IsPowerSubproblemConvexFeasible {N K F : ℕ} (δ_t B_2k β₀ H_u α σ_sq Q S P_max : ℝ)
    (P_kf : Fin K → ℝ) (r_bar_1 : Fin K → ℝ) (req : Fin K → Fin F) (n_1k n_2k : Fin K → ℕ)
    (q_n : Fin N → EuclideanPlane) (w : Fin K → EuclideanPlane) (η : Fin F → ℝ)
    (b_j φ_j b p φ_bar : Fin N → Fin K → ℝ) (χ : ℝ) : Prop :=
  (∀ k : Fin K,
    χ ≤ zetaHatPower δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ b_j n k) (fun n ↦ φ_j n k) (fun n ↦ b n k) (fun n ↦ φ_bar n k)) ∧
  (∀ n : Fin N, ∀ k : Fin K,
    φ_bar n k ≤ phiPower (p n k) β₀ H_u α σ_sq (q_n n) (w k)) ∧
  (∀ k : Fin K,
    IsAvgBackhaulDelivered (N := N) δ_t (r_bar_1 k) Q (η (req k)) (n_1k k) (n_2k k)) ∧
  IsCacheCapacityFeasible S η ∧
  IsBandwidthAllocationFeasible b ∧
  IsPowerAllocationFeasible P_max p

/-- Every feasible solution $(\mathbf{b}, \mathbf{p}, \bar{\boldsymbol{\Phi}}, \chi)$ of
$\mathcal{P}_{1.1}^{\mathbf{b}, \mathbf{p}}$ projects to a feasible solution
$(\mathbf{b}, \mathbf{p}, \chi)$ of $\mathcal{P}_1^{\mathbf{b}, \mathbf{p}}$. -/
theorem IsPowerSubproblemConvexFeasible.isPowerSubproblemOriginalFeasible {N K F : ℕ}
    {δ_t B_2k β₀ H_u α σ_sq Q S P_max : ℝ} {P_kf : Fin K → ℝ} {r_bar_1 : Fin K → ℝ}
    {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ} {q_n : Fin N → EuclideanPlane}
    {w : Fin K → EuclideanPlane} {η : Fin F → ℝ}
    {b_j φ_j b p φ_bar : Fin N → Fin K → ℝ} {χ : ℝ}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hP : ∀ k : Fin K, 0 ≤ P_kf k)
    (hη : IsRelaxedCachePlacement η)
    (h : IsPowerSubproblemConvexFeasible δ_t B_2k β₀ H_u α σ_sq Q S P_max P_kf r_bar_1 req
      n_1k n_2k q_n w η b_j φ_j b p φ_bar χ) :
    IsPowerSubproblemOriginalFeasible δ_t B_2k β₀ H_u α σ_sq Q S P_max P_kf r_bar_1 req
      n_1k n_2k q_n w η b p χ := by
  have hη' := isRelaxedCachePlacement_iff.mp hη
  have hb' := isBandwidthAllocationFeasible_iff.mp h.2.2.2.2.1
  refine ⟨fun k ↦ (h.1 k).trans ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  exact zetaHatPower_le_userThroughput hδ (hP k) hB (hη' (req k)).1 (hη' (req k)).2
    (n_1k k) (n_2k k) (fun n ↦ b_j n k) (fun n ↦ φ_j n k)
    (fun n ↦ (hb'.2 n k).1) (fun n ↦ h.2.1 n k)

/-! ### Section III-D: Subproblem 3 — UAV Trajectory Optimization & Lemma 3 -/

/-- Effective SNR numerator parameter $\psi = e^{-E} p_{2k}^n \beta_0 / \sigma^2$ in the UAV
trajectory optimization subproblem $\mathcal{P}_1^{\mathbf{q}}$. -/
noncomputable def psiParam (p_2k β₀ σ_sq : ℝ) : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ / σ_sq

/-- Unfolding lemma for `psiParam`. -/
theorem psiParam_def (p_2k β₀ σ_sq : ℝ) :
    psiParam p_2k β₀ σ_sq =
      Real.exp (-Real.eulerMascheroniConstant) * p_2k * β₀ / σ_sq := by rfl

/-- `psiParam` is nonnegative for $p_{2k}, \beta_0 \ge 0$ and $\sigma^2 > 0$. -/
theorem psiParam_nonneg {p_2k β₀ σ_sq : ℝ} (hp : 0 ≤ p_2k) (hβ : 0 ≤ β₀) (hσ : 0 < σ_sq) :
    0 ≤ psiParam p_2k β₀ σ_sq :=
  div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hp) hβ) hσ.le

/-- `psiParam` is strictly positive for $p_{2k}, \beta_0, \sigma^2 > 0$. -/
theorem psiParam_pos {p_2k β₀ σ_sq : ℝ} (hp : 0 < p_2k) (hβ : 0 < β₀) (hσ : 0 < σ_sq) :
    0 < psiParam p_2k β₀ σ_sq :=
  div_pos (mul_pos (mul_pos (Real.exp_pos _) hp) hβ) hσ

/-- Per-slot spectral efficiency factor
$\Phi_{\mathbf{q}}^n = \log_2\left(1 + \frac{\psi}
{(H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2}}\right)$ in subproblem
$\mathcal{P}_1^{\mathbf{q}}$. -/
noncomputable def phiTraj (ψ H_u α : ℝ) (q_n w_k : EuclideanPlane) : ℝ :=
  Real.logb 2 (1 + ψ / (uavGuSqDist H_u q_n w_k) ^ (α / 2))

/-- Unfolding lemma for `phiTraj`. -/
theorem phiTraj_def (ψ H_u α : ℝ) (q_n w_k : EuclideanPlane) :
    phiTraj ψ H_u α q_n w_k = Real.logb 2 (1 + ψ / (uavGuSqDist H_u q_n w_k) ^ (α / 2)) := by rfl

/-- Evaluating `phiTraj` at $\psi = e^{-E} p_{2k}^n \beta_0 / \sigma^2$ recovers `phiPower`. -/
theorem phiTraj_eq_phiPower (p_2k β₀ H_u α σ_sq : ℝ) (q_n w_k : EuclideanPlane) :
    phiTraj (psiParam p_2k β₀ σ_sq) H_u α q_n w_k =
      phiPower p_2k β₀ H_u α σ_sq q_n w_k := by
  rw [phiTraj_def, phiPower_def, psiParam_def]
  congr 2
  ring

/-- The analytical access-rate lower bound $\bar{r}_{2k}^n$ factors as
$b_{2k}^n B_{2k} \Phi_{\mathbf{q}}^n$. -/
theorem accessRateLowerBound_eq_mul_phiTraj (b_2k B_2k p_2k β₀ H_u α σ_sq : ℝ)
    (q_n w_k : EuclideanPlane) :
    accessRateLowerBound b_2k B_2k p_2k β₀ H_u α σ_sq q_n w_k =
      b_2k * B_2k * phiTraj (psiParam p_2k β₀ σ_sq) H_u α q_n w_k := by
  rw [accessRateLowerBound_eq_mul_phiPower, phiTraj_eq_phiPower]

/-- Slack-variable spectral efficiency function
$\bar{\Phi}_{\mathbf{q}}^n(\nu) = \log_2(1 + \psi / \nu)$ in subproblem
$\mathcal{P}_{1.1}^{\mathbf{q}}$. -/
noncomputable def phiBarTraj (ψ ν : ℝ) : ℝ := Real.logb 2 (1 + ψ / ν)

/-- Unfolding lemma for `phiBarTraj`. -/
theorem phiBarTraj_def (ψ ν : ℝ) : phiBarTraj ψ ν = Real.logb 2 (1 + ψ / ν) := by rfl

/-- Evaluating `phiBarTraj` at $\nu = (H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2}$
recovers `phiTraj`. -/
@[simp]
theorem phiBarTraj_rpow_uavGuSqDist (ψ H_u α : ℝ) (q_n w_k : EuclideanPlane) :
    phiBarTraj ψ ((uavGuSqDist H_u q_n w_k) ^ (α / 2)) = phiTraj ψ H_u α q_n w_k := by rfl

/-- `phiBarTraj` is nonnegative for $\psi \ge 0$ and $\nu > 0$. -/
theorem phiBarTraj_nonneg {ψ ν : ℝ} (hψ : 0 ≤ ψ) (hν : 0 < ν) : 0 ≤ phiBarTraj ψ ν := by
  rw [phiBarTraj_def]
  have hdiv : 0 ≤ ψ / ν := div_nonneg hψ hν.le
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- For $\psi \ge 0$, `phiBarTraj ψ` is antitone on $(0, \infty)$. -/
theorem phiBarTraj_antitoneOn {ψ : ℝ} (hψ : 0 ≤ ψ) : AntitoneOn (phiBarTraj ψ) (Set.Ioi 0) := by
  intro ν₁ hν₁ ν₂ hν₂ h12
  rw [phiBarTraj_def, phiBarTraj_def]
  have hdiv2 : 0 ≤ ψ / ν₂ := div_nonneg hψ (Set.mem_Ioi.mp hν₂).le
  have hdiv : ψ / ν₂ ≤ ψ / ν₁ := div_le_div_of_nonneg_left hψ hν₁ h12
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

/-- Under $H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2 \le (\nu_{2k}^n)^{2/\alpha}$ with $\alpha > 0$
and $\nu_{2k}^n \ge 0$, raising both sides to the power $\alpha / 2$ yields
$(H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2)^{\alpha/2} \le \nu_{2k}^n$. -/
theorem rpow_uavGuSqDist_le_of_le_rpow {H_u α ν : ℝ} {q_n w_k : EuclideanPlane} (hH : 0 < H_u)
    (hα : 0 < α) (hν : 0 ≤ ν) (hslack : uavGuSqDist H_u q_n w_k ≤ ν ^ (2 / α)) :
    (uavGuSqDist H_u q_n w_k) ^ (α / 2) ≤ ν := by
  have hsq : 0 ≤ uavGuSqDist H_u q_n w_k := (uavGuSqDist_pos hH.ne' q_n w_k).le
  have h1 : (uavGuSqDist H_u q_n w_k) ^ (α / 2) ≤ (ν ^ (2 / α)) ^ (α / 2) :=
    Real.rpow_le_rpow hsq hslack (div_pos hα zero_lt_two).le
  have h2 : (ν ^ (2 / α)) ^ (α / 2) = ν := by
    rw [← Real.rpow_mul hν, div_mul_div_cancel₀ hα.ne', div_self two_ne_zero, Real.rpow_one]
  rwa [h2] at h1

/-- When $H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2 \le (\nu_{2k}^n)^{2/\alpha}$ holds for
$\psi \ge 0$, $H_u > 0$, $\alpha > 0$, and $\nu_{2k}^n > 0$,
$\bar{\Phi}_{\mathbf{q}}^n \le \Phi_{\mathbf{q}}^n$. -/
theorem phiBarTraj_le_phiTraj {ψ H_u α ν : ℝ} {q_n w_k : EuclideanPlane} (hψ : 0 ≤ ψ)
    (hH : 0 < H_u) (hα : 0 < α) (hν : 0 < ν)
    (hslack : uavGuSqDist H_u q_n w_k ≤ ν ^ (2 / α)) :
    phiBarTraj ψ ν ≤ phiTraj ψ H_u α q_n w_k := by
  rw [← phiBarTraj_rpow_uavGuSqDist]
  have hd_pos : 0 < (uavGuSqDist H_u q_n w_k) ^ (α / 2) :=
    Real.rpow_pos_of_pos (uavGuSqDist_pos hH.ne' q_n w_k) (α / 2)
  exact phiBarTraj_antitoneOn hψ hd_pos hν
    (rpow_uavGuSqDist_le_of_le_rpow hH hα hν.le hslack)

/-- First derivative
$\nabla \bar{\Phi}_{\mathbf{q}}^n(\nu_{2k}^{n,j}) =
-\frac{\psi}{\nu_{2k}^{n,j} (\nu_{2k}^{n,j} + \psi) \ln 2}$ of `phiBarTraj`. -/
noncomputable def phiBarTrajDeriv (ψ ν_j : ℝ) : ℝ :=
  -ψ / (ν_j * (ν_j + ψ) * Real.log 2)

/-- Unfolding lemma for `phiBarTrajDeriv`. -/
theorem phiBarTrajDeriv_def (ψ ν_j : ℝ) :
    phiBarTrajDeriv ψ ν_j = -ψ / (ν_j * (ν_j + ψ) * Real.log 2) := by rfl

/-- For $\psi \ge 0$ and $x > 0$, $\nu \mapsto \bar{\Phi}_{\mathbf{q}}^n(\nu)$ has derivative
`phiBarTrajDeriv ψ x` at $x$. -/
theorem hasDerivAt_phiBarTraj {ψ x : ℝ} (hψ : 0 ≤ ψ) (hx : 0 < x) :
    HasDerivAt (phiBarTraj ψ) (phiBarTrajDeriv ψ x) x := by
  have hxψ : 0 < x + ψ := by linarith
  have h1pos : 0 < 1 + ψ / x := by
    have : 0 ≤ ψ / x := div_nonneg hψ hx.le
    linarith
  have hdiv : HasDerivAt (fun y : ℝ ↦ ψ / y) (ψ * -(x ^ 2)⁻¹) x := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul ψ
  have hadd : HasDerivAt (fun y : ℝ ↦ 1 + ψ / y) (0 + ψ * -(x ^ 2)⁻¹) x :=
    (hasDerivAt_const x (1 : ℝ)).add hdiv
  have hlogb :
      HasDerivAt (phiBarTraj ψ) (((0 + ψ * -(x ^ 2)⁻¹) / (1 + ψ / x)) / Real.log 2) x := by
    unfold phiBarTraj Real.logb
    exact (hadd.log h1pos.ne').div_const (Real.log 2)
  convert hlogb using 1
  rw [phiBarTrajDeriv_def]
  have hx_ne : x ≠ 0 := hx.ne'
  have hxψ_ne : x + ψ ≠ 0 := hxψ.ne'
  have h1_ne : 1 + ψ / x ≠ 0 := h1pos.ne'
  field_simp
  ring

/-- For $\psi \ge 0$, the derivative `phiBarTrajDeriv ψ` is monotone increasing on $(0, \infty)$. -/
theorem monotoneOn_phiBarTrajDeriv {ψ : ℝ} (hψ : 0 ≤ ψ) :
    MonotoneOn (phiBarTrajDeriv ψ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdx : 0 < x * (x + ψ) * Real.log 2 := mul_pos (mul_pos hx0 (by linarith)) hlog2
  have hd_le : x * (x + ψ) * Real.log 2 ≤ y * (y + ψ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hxy (by linarith) (by linarith) hy0.le) hlog2.le
  have hdiv : ψ / (y * (y + ψ) * Real.log 2) ≤ ψ / (x * (x + ψ) * Real.log 2) :=
    div_le_div_of_nonneg_left hψ hdx hd_le
  rw [phiBarTrajDeriv_def, phiBarTrajDeriv_def, neg_div, neg_div]
  exact neg_le_neg hdiv

/-- For $\psi \ge 0$, $\nu \mapsto \bar{\Phi}_{\mathbf{q}}^n(\nu) = \log_2(1 + \psi/\nu)$ is convex
on $(0, \infty)$. -/
theorem convexOn_phiBarTraj {ψ : ℝ} (hψ : 0 ≤ ψ) :
    ConvexOn ℝ (Set.Ioi 0) (phiBarTraj ψ) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
  · exact fun x hx ↦ (hasDerivAt_phiBarTraj hψ hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa [interior_Ioi] using hx
    exact (hasDerivAt_phiBarTraj hψ hx0).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx0 : 0 < x := by simpa [interior_Ioi] using hx
    have hy0 : 0 < y := by simpa [interior_Ioi] using hy
    rw [(hasDerivAt_phiBarTraj hψ hx0).deriv, (hasDerivAt_phiBarTraj hψ hy0).deriv]
    exact monotoneOn_phiBarTrajDeriv hψ hx0 hy0 hxy

/-- First-order Taylor surrogate
$\hat{\Phi}_{\mathbf{q}}^n = \log_2\left(1 + \frac{\psi}{\nu_{2k}^{n,j}}\right) -
\frac{\psi (\nu_{2k}^n - \nu_{2k}^{n,j})}{\nu_{2k}^{n,j} (\nu_{2k}^{n,j} + \psi) \ln 2}$
lower-bounding $\bar{\Phi}_{\mathbf{q}}^n(\nu_{2k}^n)$ around $\nu_{2k}^{n,j}$. -/
noncomputable def phiHatTraj (ψ ν_j ν : ℝ) : ℝ :=
  phiBarTraj ψ ν_j + phiBarTrajDeriv ψ ν_j * (ν - ν_j)

/-- Unfolding lemma for `phiHatTraj` in terms of `phiBarTraj` and `phiBarTrajDeriv`. -/
theorem phiHatTraj_def (ψ ν_j ν : ℝ) :
    phiHatTraj ψ ν_j ν = phiBarTraj ψ ν_j + phiBarTrajDeriv ψ ν_j * (ν - ν_j) := by rfl

/-- Explicit algebraic form of `phiHatTraj` matching the negative-fraction formula. -/
theorem phiHatTraj_eq_sub (ψ ν_j ν : ℝ) :
    phiHatTraj ψ ν_j ν =
      phiBarTraj ψ ν_j - ψ * (ν - ν_j) / (ν_j * (ν_j + ψ) * Real.log 2) := by
  rw [phiHatTraj_def, phiBarTrajDeriv_def]
  ring

/-- $\hat{\Phi}_{\mathbf{q}}^n$ is tight at the reference point $\nu = \nu_{2k}^{n,j}$. -/
@[simp]
theorem phiHatTraj_self (ψ ν_j : ℝ) :
    phiHatTraj ψ ν_j ν_j = phiBarTraj ψ ν_j := by simp [phiHatTraj_def]

/-- **First-order Taylor lower bound for trajectory spectral efficiency**: for any $\psi \ge 0$,
reference iterate $\nu_{2k}^{n,j} > 0$, and $\nu_{2k}^n > 0$,
$\hat{\Phi}_{\mathbf{q}}^n \le \bar{\Phi}_{\mathbf{q}}^n$. -/
theorem phiHatTraj_le_phiBarTraj {ψ ν_j ν : ℝ} (hψ : 0 ≤ ψ) (hνj : 0 < ν_j) (hν : 0 < ν) :
    phiHatTraj ψ ν_j ν ≤ phiBarTraj ψ ν := by
  rw [phiHatTraj_def]
  rcases lt_trichotomy ν_j ν with hlt | rfl | hgt
  · have hcont : ContinuousOn (phiBarTraj ψ) (Set.Icc ν_j ν) := fun x hx ↦
      (hasDerivAt_phiBarTraj hψ (lt_of_lt_of_le hνj hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ν_j ν, HasDerivAt (phiBarTraj ψ) (phiBarTrajDeriv ψ x) x :=
      fun x hx ↦ hasDerivAt_phiBarTraj hψ (lt_trans hνj hx.1)
    rcases exists_hasDerivAt_eq_slope (phiBarTraj ψ) (phiBarTrajDeriv ψ) hlt hcont hderiv with
      ⟨c, hc, hslope⟩
    have hmono := monotoneOn_phiBarTrajDeriv hψ hνj (lt_trans hνj hc.1) hc.1.le
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hmono
    linarith
  · simp
  · have hcont : ContinuousOn (phiBarTraj ψ) (Set.Icc ν ν_j) := fun x hx ↦
      (hasDerivAt_phiBarTraj hψ (lt_of_lt_of_le hν hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ν ν_j, HasDerivAt (phiBarTraj ψ) (phiBarTrajDeriv ψ x) x :=
      fun x hx ↦ hasDerivAt_phiBarTraj hψ (lt_trans hν hx.1)
    rcases exists_hasDerivAt_eq_slope (phiBarTraj ψ) (phiBarTrajDeriv ψ) hgt hcont hderiv with
      ⟨c, hc, hslope⟩
    have hmono := monotoneOn_phiBarTrajDeriv hψ (lt_trans hν hc.1) hνj hc.2.le
    rw [hslope, div_le_iff₀ (sub_pos.mpr hgt)] at hmono
    linarith

/-- Combining the first-order Taylor lower bound with
$H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2 \le (\nu_{2k}^n)^{2/\alpha}$ yields
$\hat{\Phi}_{\mathbf{q}}^n \le \Phi_{\mathbf{q}}^n$. -/
theorem phiHatTraj_le_phiTraj {ψ H_u α ν_j ν : ℝ} {q_n w_k : EuclideanPlane} (hψ : 0 ≤ ψ)
    (hH : 0 < H_u) (hα : 0 < α) (hνj : 0 < ν_j) (hν : 0 < ν)
    (hslack : uavGuSqDist H_u q_n w_k ≤ ν ^ (2 / α)) :
    phiHatTraj ψ ν_j ν ≤ phiTraj ψ H_u α q_n w_k :=
  (phiHatTraj_le_phiBarTraj hψ hνj hν).trans (phiBarTraj_le_phiTraj hψ hH hα hν hslack)

/-- Slack-variable cumulative throughput lower bound
$\bar{\zeta}_{\mathbf{q}}^n = \delta_t P_{k,f} B_{2k}
\left[\eta_f \sum_{n=n_{1k}}^N b_{2k}^n \bar{\Phi}_{\mathbf{q}}^n +
(1 - \eta_f) \sum_{n=n_{2k}+1}^N b_{2k}^n \bar{\Phi}_{\mathbf{q}}^n\right]$
in subproblem $\mathcal{P}_{1.1}^{\mathbf{q}}$. -/
noncomputable def zetaBarTraj {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_k ψ ν : Fin N → ℝ) : ℝ :=
  δ_t * P_kf * B_2k *
    (η_f * slotWindowSum n_1k (fun n ↦ b_k n * phiBarTraj (ψ n) (ν n)) +
      (1 - η_f) * slotWindowSum (n_2k + 1) (fun n ↦ b_k n * phiBarTraj (ψ n) (ν n)))

/-- Unfolding lemma for `zetaBarTraj`. -/
theorem zetaBarTraj_def {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_k ψ ν : Fin N → ℝ) :
    zetaBarTraj δ_t P_kf B_2k η_f n_1k n_2k b_k ψ ν =
      δ_t * P_kf * B_2k *
        (η_f * slotWindowSum n_1k (fun n ↦ b_k n * phiBarTraj (ψ n) (ν n)) +
          (1 - η_f) * slotWindowSum (n_2k + 1) (fun n ↦ b_k n * phiBarTraj (ψ n) (ν n))) := by
  rfl

/-- Linearized cumulative throughput lower bound
$\hat{\zeta}_{\mathbf{q}}^n = \delta_t P_{k,f} B_{2k}
\left[\eta_f \sum_{n=n_{1k}}^N b_{2k}^n \hat{\Phi}_{\mathbf{q}}^n +
(1 - \eta_f) \sum_{n=n_{2k}+1}^N b_{2k}^n \hat{\Phi}_{\mathbf{q}}^n\right]$
in subproblem $\mathcal{P}_{1.2}^{\mathbf{q}}$. -/
noncomputable def zetaHatTraj {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_k ψ ν_j ν : Fin N → ℝ) : ℝ :=
  δ_t * P_kf * B_2k *
    (η_f * slotWindowSum n_1k (fun n ↦ b_k n * phiHatTraj (ψ n) (ν_j n) (ν n)) +
      (1 - η_f) * slotWindowSum (n_2k + 1) (fun n ↦ b_k n * phiHatTraj (ψ n) (ν_j n) (ν n)))

/-- Unfolding lemma for `zetaHatTraj`. -/
theorem zetaHatTraj_def {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_k ψ ν_j ν : Fin N → ℝ) :
    zetaHatTraj δ_t P_kf B_2k η_f n_1k n_2k b_k ψ ν_j ν =
      δ_t * P_kf * B_2k *
        (η_f * slotWindowSum n_1k (fun n ↦ b_k n * phiHatTraj (ψ n) (ν_j n) (ν n)) +
          (1 - η_f) * slotWindowSum (n_2k + 1)
            (fun n ↦ b_k n * phiHatTraj (ψ n) (ν_j n) (ν n))) := by rfl

/-- Unweighted slack-variable trajectory throughput sum
$\delta_t P_{k,f} B_{2k} \left[\eta_f \sum_{n=n_{1k}}^N \bar{\Phi}_{\mathbf{q}}^n +
(1 - \eta_f) \sum_{n=n_{2k}+1}^N \bar{\Phi}_{\mathbf{q}}^n\right]$. -/
noncomputable def zetaBarTrajUnweighted {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (ψ ν : Fin N → ℝ) : ℝ :=
  δ_t * P_kf * B_2k *
    (η_f * slotWindowSum n_1k (fun n ↦ phiBarTraj (ψ n) (ν n)) +
      (1 - η_f) * slotWindowSum (n_2k + 1) (fun n ↦ phiBarTraj (ψ n) (ν n)))

/-- Unfolding lemma for `zetaBarTrajUnweighted`. -/
theorem zetaBarTrajUnweighted_def {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (ψ ν : Fin N → ℝ) :
    zetaBarTrajUnweighted δ_t P_kf B_2k η_f n_1k n_2k ψ ν =
      δ_t * P_kf * B_2k *
        (η_f * slotWindowSum n_1k (fun n ↦ phiBarTraj (ψ n) (ν n)) +
          (1 - η_f) * slotWindowSum (n_2k + 1) (fun n ↦ phiBarTraj (ψ n) (ν n))) := by rfl

/-- Unweighted linearized trajectory throughput lower bound
$\delta_t P_{k,f} B_{2k} \left[\eta_f \sum_{n=n_{1k}}^N \hat{\Phi}_{\mathbf{q}}^n +
(1 - \eta_f) \sum_{n=n_{2k}+1}^N \hat{\Phi}_{\mathbf{q}}^n\right]$. -/
noncomputable def zetaHatTrajUnweighted {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (ψ ν_j ν : Fin N → ℝ) : ℝ :=
  δ_t * P_kf * B_2k *
    (η_f * slotWindowSum n_1k (fun n ↦ phiHatTraj (ψ n) (ν_j n) (ν n)) +
      (1 - η_f) * slotWindowSum (n_2k + 1) (fun n ↦ phiHatTraj (ψ n) (ν_j n) (ν n)))

/-- Unfolding lemma for `zetaHatTrajUnweighted`. -/
theorem zetaHatTrajUnweighted_def {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (ψ ν_j ν : Fin N → ℝ) :
    zetaHatTrajUnweighted δ_t P_kf B_2k η_f n_1k n_2k ψ ν_j ν =
      δ_t * P_kf * B_2k *
        (η_f * slotWindowSum n_1k (fun n ↦ phiHatTraj (ψ n) (ν_j n) (ν n)) +
          (1 - η_f) * slotWindowSum (n_2k + 1) (fun n ↦ phiHatTraj (ψ n) (ν_j n) (ν n))) := by rfl

/-- The linearized trajectory throughput $\hat{\zeta}_{\mathbf{q}}^n$ is a lower bound on
$\bar{\zeta}_{\mathbf{q}}^n$. -/
theorem zetaHatTraj_le_zetaBarTraj {N : ℕ} {δ_t P_kf B_2k η_f : ℝ} (hδ : 0 ≤ δ_t)
    (hP : 0 ≤ P_kf) (hB : 0 ≤ B_2k) (hη0 : 0 ≤ η_f) (hη1 : η_f ≤ 1) (n_1k n_2k : ℕ)
    {b_k ψ ν_j ν : Fin N → ℝ} (hb : ∀ n : Fin N, 0 ≤ b_k n) (hψ : ∀ n : Fin N, 0 ≤ ψ n)
    (hνj : ∀ n : Fin N, 0 < ν_j n) (hν : ∀ n : Fin N, 0 < ν n) :
    zetaHatTraj δ_t P_kf B_2k η_f n_1k n_2k b_k ψ ν_j ν ≤
      zetaBarTraj δ_t P_kf B_2k η_f n_1k n_2k b_k ψ ν := by
  rw [zetaHatTraj_def, zetaBarTraj_def]
  have hslot : ∀ n : Fin N,
      b_k n * phiHatTraj (ψ n) (ν_j n) (ν n) ≤ b_k n * phiBarTraj (ψ n) (ν n) := fun n ↦
    mul_le_mul_of_nonneg_left (phiHatTraj_le_phiBarTraj (hψ n) (hνj n) (hν n)) (hb n)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg (mul_nonneg hδ hP) hB)
  · exact mul_le_mul_of_nonneg_left (slotWindowSum_mono n_1k hslot) hη0
  · exact mul_le_mul_of_nonneg_left (slotWindowSum_mono (n_2k + 1) hslot) (sub_nonneg.mpr hη1)

/-- The unweighted linearized trajectory throughput sum is a lower bound on the unweighted
slack-variable trajectory throughput sum. -/
theorem zetaHatTrajUnweighted_le_zetaBarTrajUnweighted {N : ℕ} {δ_t P_kf B_2k η_f : ℝ}
    (hδ : 0 ≤ δ_t) (hP : 0 ≤ P_kf) (hB : 0 ≤ B_2k) (hη0 : 0 ≤ η_f) (hη1 : η_f ≤ 1)
    (n_1k n_2k : ℕ) {ψ ν_j ν : Fin N → ℝ} (hψ : ∀ n : Fin N, 0 ≤ ψ n)
    (hνj : ∀ n : Fin N, 0 < ν_j n) (hν : ∀ n : Fin N, 0 < ν n) :
    zetaHatTrajUnweighted δ_t P_kf B_2k η_f n_1k n_2k ψ ν_j ν ≤
      zetaBarTrajUnweighted δ_t P_kf B_2k η_f n_1k n_2k ψ ν := by
  rw [zetaHatTrajUnweighted_def, zetaBarTrajUnweighted_def]
  have hslot : ∀ n : Fin N, phiHatTraj (ψ n) (ν_j n) (ν n) ≤ phiBarTraj (ψ n) (ν n) := fun n ↦
    phiHatTraj_le_phiBarTraj (hψ n) (hνj n) (hν n)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg (mul_nonneg hδ hP) hB)
  · exact mul_le_mul_of_nonneg_left (slotWindowSum_mono n_1k hslot) hη0
  · exact mul_le_mul_of_nonneg_left (slotWindowSum_mono (n_2k + 1) hslot) (sub_nonneg.mpr hη1)

/-- `zetaHatTraj` is tight at $\boldsymbol{\nu} = \boldsymbol{\nu}^{(j)}$. -/
@[simp]
theorem zetaHatTraj_self {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (b_k ψ ν_j : Fin N → ℝ) :
    zetaHatTraj δ_t P_kf B_2k η_f n_1k n_2k b_k ψ ν_j ν_j =
      zetaBarTraj δ_t P_kf B_2k η_f n_1k n_2k b_k ψ ν_j := by
  simp [zetaHatTraj_def, zetaBarTraj_def]

/-- `zetaHatTrajUnweighted` is tight at $\boldsymbol{\nu} = \boldsymbol{\nu}^{(j)}$. -/
@[simp]
theorem zetaHatTrajUnweighted_self {N : ℕ} (δ_t P_kf B_2k η_f : ℝ) (n_1k n_2k : ℕ)
    (ψ ν_j : Fin N → ℝ) :
    zetaHatTrajUnweighted δ_t P_kf B_2k η_f n_1k n_2k ψ ν_j ν_j =
      zetaBarTrajUnweighted δ_t P_kf B_2k η_f n_1k n_2k ψ ν_j := by
  simp [zetaHatTrajUnweighted_def, zetaBarTrajUnweighted_def]

/-- Under $H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2 \le (\nu_{2k}^n)^{2/\alpha}$, `zetaBarTraj` is
a lower bound on the user throughput $\Upsilon_{2k}$. -/
theorem zetaBarTraj_le_userThroughput {N : ℕ} {δ_t P_kf B_2k η_f β₀ H_u α σ_sq : ℝ}
    (hδ : 0 ≤ δ_t) (hP : 0 ≤ P_kf) (hB : 0 ≤ B_2k) (hη0 : 0 ≤ η_f) (hη1 : η_f ≤ 1)
    (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hα : 0 < α) (hσ : 0 < σ_sq) (n_1k n_2k : ℕ)
    {b_k p_k ν : Fin N → ℝ} {q_n : Fin N → EuclideanPlane} {w_k : EuclideanPlane}
    (hb : ∀ n : Fin N, 0 ≤ b_k n) (hp : ∀ n : Fin N, 0 ≤ p_k n)
    (hν : ∀ n : Fin N, 0 < ν n)
    (hslack : ∀ n : Fin N, uavGuSqDist H_u (q_n n) w_k ≤ (ν n) ^ (2 / α)) :
    zetaBarTraj δ_t P_kf B_2k η_f n_1k n_2k b_k (fun n ↦ psiParam (p_k n) β₀ σ_sq) ν ≤
      userThroughput δ_t P_kf η_f n_1k n_2k
        (fun n ↦ accessRateLowerBound (b_k n) B_2k (p_k n) β₀ H_u α σ_sq (q_n n) w_k) := by
  have heq :
      zetaBarTraj δ_t P_kf B_2k η_f n_1k n_2k b_k (fun n ↦ psiParam (p_k n) β₀ σ_sq) ν =
        zetaBarPower δ_t P_kf B_2k η_f n_1k n_2k b_k
          (fun n ↦ phiBarTraj (psiParam (p_k n) β₀ σ_sq) (ν n)) := by
    rw [zetaBarTraj_def, zetaBarPower_def]
  rw [heq]
  refine zetaBarPower_le_userThroughput hδ hP hB hη0 hη1 n_1k n_2k hb fun n ↦ ?_
  rw [← phiTraj_eq_phiPower]
  exact phiBarTraj_le_phiTraj (psiParam_nonneg (hp n) hβ hσ) hH hα (hν n) (hslack n)

/-- Under $H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2 \le (\nu_{2k}^n)^{2/\alpha}$, the linearized
surrogate `zetaHatTraj` is a lower bound on the user throughput $\Upsilon_{2k}$. -/
theorem zetaHatTraj_le_userThroughput {N : ℕ} {δ_t P_kf B_2k η_f β₀ H_u α σ_sq : ℝ}
    (hδ : 0 ≤ δ_t) (hP : 0 ≤ P_kf) (hB : 0 ≤ B_2k) (hη0 : 0 ≤ η_f) (hη1 : η_f ≤ 1)
    (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hα : 0 < α) (hσ : 0 < σ_sq) (n_1k n_2k : ℕ)
    {b_k p_k ν_j ν : Fin N → ℝ} {q_n : Fin N → EuclideanPlane} {w_k : EuclideanPlane}
    (hb : ∀ n : Fin N, 0 ≤ b_k n) (hp : ∀ n : Fin N, 0 ≤ p_k n)
    (hνj : ∀ n : Fin N, 0 < ν_j n) (hν : ∀ n : Fin N, 0 < ν n)
    (hslack : ∀ n : Fin N, uavGuSqDist H_u (q_n n) w_k ≤ (ν n) ^ (2 / α)) :
    zetaHatTraj δ_t P_kf B_2k η_f n_1k n_2k b_k (fun n ↦ psiParam (p_k n) β₀ σ_sq) ν_j ν ≤
      userThroughput δ_t P_kf η_f n_1k n_2k
        (fun n ↦ accessRateLowerBound (b_k n) B_2k (p_k n) β₀ H_u α σ_sq (q_n n) w_k) :=
  (zetaHatTraj_le_zetaBarTraj hδ hP hB hη0 hη1 n_1k n_2k hb
    (fun n ↦ psiParam_nonneg (hp n) hβ hσ) hνj hν).trans
    (zetaBarTraj_le_userThroughput hδ hP hB hη0 hη1 hβ hH hα hσ n_1k n_2k hb hp hν hslack)

/-- Feasibility predicate for the original UAV trajectory optimization subproblem
$\mathcal{P}_1^{\mathbf{q}}$. -/
def IsTrajSubproblemOriginalFeasible {N K F : ℕ} (δ_t B_2k β₀ H_u α σ_sq Q S δ_d : ℝ)
    (q_I q_F : EuclideanPlane) (P_kf : Fin K → ℝ) (r_bar_1 : Fin K → ℝ) (req : Fin K → Fin F)
    (n_1k n_2k : Fin K → ℕ) (w : Fin K → EuclideanPlane) (b p : Fin N → Fin K → ℝ)
    (η : Fin F → ℝ) (q : Fin (N + 1) → EuclideanPlane) (χ : ℝ) : Prop :=
  (∀ k : Fin K,
    χ ≤ userThroughput δ_t (P_kf k) (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ accessRateLowerBound (b n k) B_2k (p n k) β₀ H_u α σ_sq (q n.succ) (w k))) ∧
  (∀ k : Fin K,
    IsAvgBackhaulDelivered (N := N) δ_t (r_bar_1 k) Q (η (req k)) (n_1k k) (n_2k k)) ∧
  IsCacheCapacityFeasible S η ∧
  IsTrajectoryFeasible q_I q_F δ_d q

/-- Feasibility predicate for the slack-variable trajectory subproblem
$\mathcal{P}_{1.1}^{\mathbf{q}}$. -/
def IsTrajSubproblemSlackFeasible {N K F : ℕ} (δ_t B_2k β₀ H_u α σ_sq Q S δ_d : ℝ)
    (q_I q_F : EuclideanPlane) (P_kf : Fin K → ℝ) (r_bar_1 : Fin K → ℝ) (req : Fin K → Fin F)
    (n_1k n_2k : Fin K → ℕ) (w : Fin K → EuclideanPlane) (b p : Fin N → Fin K → ℝ)
    (η : Fin F → ℝ) (q : Fin (N + 1) → EuclideanPlane) (ν : Fin N → Fin K → ℝ) (χ : ℝ) : Prop :=
  (∀ n : Fin N, ∀ k : Fin K, uavGuSqDist H_u (q n.succ) (w k) ≤ (ν n k) ^ (2 / α)) ∧
  (∀ k : Fin K,
    χ ≤ zetaBarTraj δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ b n k) (fun n ↦ psiParam (p n k) β₀ σ_sq) (fun n ↦ ν n k)) ∧
  (∀ k : Fin K,
    IsAvgBackhaulDelivered (N := N) δ_t (r_bar_1 k) Q (η (req k)) (n_1k k) (n_2k k)) ∧
  IsCacheCapacityFeasible S η ∧
  IsTrajectoryFeasible q_I q_F δ_d q

/-- Feasibility predicate for the convexified trajectory optimization subproblem
$\mathcal{P}_{1.2}^{\mathbf{q}}$. -/
def IsTrajSubproblemConvexFeasible {N K F : ℕ} (δ_t B_2k β₀ H_u α σ_sq Q S δ_d : ℝ)
    (q_I q_F : EuclideanPlane) (P_kf : Fin K → ℝ) (r_bar_1 : Fin K → ℝ) (req : Fin K → Fin F)
    (n_1k n_2k : Fin K → ℕ) (w : Fin K → EuclideanPlane) (b p : Fin N → Fin K → ℝ)
    (η : Fin F → ℝ) (ν_j : Fin N → Fin K → ℝ) (q : Fin (N + 1) → EuclideanPlane)
    (ν : Fin N → Fin K → ℝ) (χ : ℝ) : Prop :=
  (∀ n : Fin N, ∀ k : Fin K, uavGuSqDist H_u (q n.succ) (w k) ≤ (ν n k) ^ (2 / α)) ∧
  (∀ k : Fin K,
    χ ≤ zetaHatTraj δ_t (P_kf k) B_2k (η (req k)) (n_1k k) (n_2k k)
      (fun n ↦ b n k) (fun n ↦ psiParam (p n k) β₀ σ_sq) (fun n ↦ ν_j n k) (fun n ↦ ν n k)) ∧
  (∀ k : Fin K,
    IsAvgBackhaulDelivered (N := N) δ_t (r_bar_1 k) Q (η (req k)) (n_1k k) (n_2k k)) ∧
  IsCacheCapacityFeasible S η ∧
  IsTrajectoryFeasible q_I q_F δ_d q

/-- Every feasible solution $(\mathbf{q}, \boldsymbol{\nu}, \chi)$ of
$\mathcal{P}_{1.2}^{\mathbf{q}}$ is feasible for $\mathcal{P}_{1.1}^{\mathbf{q}}$. -/
theorem IsTrajSubproblemConvexFeasible.isTrajSubproblemSlackFeasible {N K F : ℕ}
    {δ_t B_2k β₀ H_u α σ_sq Q S δ_d : ℝ} {q_I q_F : EuclideanPlane} {P_kf : Fin K → ℝ}
    {r_bar_1 : Fin K → ℝ} {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ}
    {w : Fin K → EuclideanPlane} {b p : Fin N → Fin K → ℝ} {η : Fin F → ℝ}
    {ν_j : Fin N → Fin K → ℝ} {q : Fin (N + 1) → EuclideanPlane} {ν : Fin N → Fin K → ℝ}
    {χ : ℝ} (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hβ : 0 ≤ β₀) (hσ : 0 < σ_sq)
    (hP : ∀ k : Fin K, 0 ≤ P_kf k) (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k)
    (hp : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ p n k) (hη : IsRelaxedCachePlacement η)
    (hνj : ∀ n : Fin N, ∀ k : Fin K, 0 < ν_j n k) (hν : ∀ n : Fin N, ∀ k : Fin K, 0 < ν n k)
    (h : IsTrajSubproblemConvexFeasible δ_t B_2k β₀ H_u α σ_sq Q S δ_d q_I q_F P_kf r_bar_1 req
      n_1k n_2k w b p η ν_j q ν χ) :
    IsTrajSubproblemSlackFeasible δ_t B_2k β₀ H_u α σ_sq Q S δ_d q_I q_F P_kf r_bar_1 req
      n_1k n_2k w b p η q ν χ := by
  have hη' := isRelaxedCachePlacement_iff.mp hη
  refine ⟨h.1, fun k ↦ (h.2.1 k).trans ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  exact zetaHatTraj_le_zetaBarTraj hδ (hP k) hB (hη' (req k)).1 (hη' (req k)).2
    (n_1k k) (n_2k k) (fun n ↦ hb n k) (fun n ↦ psiParam_nonneg (hp n k) hβ hσ)
    (fun n ↦ hνj n k) (fun n ↦ hν n k)

/-- Every feasible solution $(\mathbf{q}, \boldsymbol{\nu}, \chi)$ of
$\mathcal{P}_{1.1}^{\mathbf{q}}$ projects to a feasible solution $(\mathbf{q}, \chi)$ of
$\mathcal{P}_1^{\mathbf{q}}$. -/
theorem IsTrajSubproblemSlackFeasible.isTrajSubproblemOriginalFeasible {N K F : ℕ}
    {δ_t B_2k β₀ H_u α σ_sq Q S δ_d : ℝ} {q_I q_F : EuclideanPlane} {P_kf : Fin K → ℝ}
    {r_bar_1 : Fin K → ℝ} {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ}
    {w : Fin K → EuclideanPlane} {b p : Fin N → Fin K → ℝ} {η : Fin F → ℝ}
    {q : Fin (N + 1) → EuclideanPlane} {ν : Fin N → Fin K → ℝ} {χ : ℝ}
    (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hα : 0 < α) (hσ : 0 < σ_sq)
    (hP : ∀ k : Fin K, 0 ≤ P_kf k) (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k)
    (hp : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ p n k) (hη : IsRelaxedCachePlacement η)
    (hν : ∀ n : Fin N, ∀ k : Fin K, 0 < ν n k)
    (h : IsTrajSubproblemSlackFeasible δ_t B_2k β₀ H_u α σ_sq Q S δ_d q_I q_F P_kf r_bar_1 req
      n_1k n_2k w b p η q ν χ) :
    IsTrajSubproblemOriginalFeasible δ_t B_2k β₀ H_u α σ_sq Q S δ_d q_I q_F P_kf r_bar_1 req
      n_1k n_2k w b p η q χ := by
  have hη' := isRelaxedCachePlacement_iff.mp hη
  refine ⟨fun k ↦ (h.2.1 k).trans ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  exact zetaBarTraj_le_userThroughput hδ (hP k) hB (hη' (req k)).1 (hη' (req k)).2 hβ hH hα hσ
    (n_1k k) (n_2k k) (fun n ↦ hb n k) (fun n ↦ hp n k) (fun n ↦ hν n k) (fun n ↦ h.1 n k)

/-- Every feasible solution $(\mathbf{q}, \boldsymbol{\nu}, \chi)$ of
$\mathcal{P}_{1.2}^{\mathbf{q}}$ projects to a feasible solution $(\mathbf{q}, \chi)$ of
$\mathcal{P}_1^{\mathbf{q}}$. -/
theorem IsTrajSubproblemConvexFeasible.isTrajSubproblemOriginalFeasible {N K F : ℕ}
    {δ_t B_2k β₀ H_u α σ_sq Q S δ_d : ℝ} {q_I q_F : EuclideanPlane} {P_kf : Fin K → ℝ}
    {r_bar_1 : Fin K → ℝ} {req : Fin K → Fin F} {n_1k n_2k : Fin K → ℕ}
    {w : Fin K → EuclideanPlane} {b p : Fin N → Fin K → ℝ} {η : Fin F → ℝ}
    {ν_j : Fin N → Fin K → ℝ} {q : Fin (N + 1) → EuclideanPlane} {ν : Fin N → Fin K → ℝ}
    {χ : ℝ} (hδ : 0 ≤ δ_t) (hB : 0 ≤ B_2k) (hβ : 0 ≤ β₀) (hH : 0 < H_u) (hα : 0 < α)
    (hσ : 0 < σ_sq) (hP : ∀ k : Fin K, 0 ≤ P_kf k) (hb : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ b n k)
    (hp : ∀ n : Fin N, ∀ k : Fin K, 0 ≤ p n k) (hη : IsRelaxedCachePlacement η)
    (hνj : ∀ n : Fin N, ∀ k : Fin K, 0 < ν_j n k) (hν : ∀ n : Fin N, ∀ k : Fin K, 0 < ν n k)
    (h : IsTrajSubproblemConvexFeasible δ_t B_2k β₀ H_u α σ_sq Q S δ_d q_I q_F P_kf r_bar_1 req
      n_1k n_2k w b p η ν_j q ν χ) :
    IsTrajSubproblemOriginalFeasible δ_t B_2k β₀ H_u α σ_sq Q S δ_d q_I q_F P_kf r_bar_1 req
      n_1k n_2k w b p η q χ :=
  (h.isTrajSubproblemSlackFeasible hδ hB hβ hσ hP hb hp hη hνj hν).isTrajSubproblemOriginalFeasible
    hδ hB hβ hH hα hσ hP hb hp hη hν

/-- For $\alpha \ge 2$, the trajectory slack residual
$(\mathbf{q}_n, \nu) \mapsto H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2 - \nu^{2/\alpha}$
is convex on $\mathbb{R}^2 \times [0, \infty)$. -/
theorem convexOn_trajSlackResidual (H_u : ℝ) {α : ℝ} (w_k : EuclideanPlane) (hα : 2 ≤ α) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ici (0 : ℝ))
      (fun x : EuclideanPlane × ℝ ↦ uavGuSqDist H_u x.1 w_k - x.2 ^ (2 / α)) := by
  refine ⟨convex_univ.prod (convex_Ici 0), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hq := (convexOn_uavGuSqDist H_u w_k).2 (Set.mem_univ x.1) (Set.mem_univ y.1) ha hb hab
  have hν := (concaveOn_rpow_two_div hα).2 hx.2 hy.2 ha hb hab
  simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hq hν ⊢
  linarith

/-- For $\alpha \ge 2$, the trajectory slack constraint set
$\{(\mathbf{q}_n, \nu) \mid \nu \ge 0,\ H_u^2 + \|\mathbf{q}_n - \mathbf{w}_k\|^2 \le
\nu^{2/\alpha}\}$ is convex. -/
theorem convex_trajSlackSet (H_u : ℝ) {α : ℝ} (w_k : EuclideanPlane) (hα : 2 ≤ α) :
    Convex ℝ {x : EuclideanPlane × ℝ | 0 ≤ x.2 ∧ uavGuSqDist H_u x.1 w_k ≤ x.2 ^ (2 / α)} := by
  intro x hx y hy a b ha hb hab
  have hres := (convexOn_trajSlackResidual H_u w_k hα).2 ⟨trivial, hx.1⟩ ⟨trivial, hy.1⟩ ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
  have h1 : a * (uavGuSqDist H_u x.1 w_k - x.2 ^ (2 / α)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hx.2)
  have h2 : b * (uavGuSqDist H_u y.1 w_k - y.2 ^ (2 / α)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hy.2)
  simp only [smul_eq_mul] at hres ⊢
  linarith

end Papers.arxiv_2106_05016
