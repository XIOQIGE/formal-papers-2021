module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abanoub M. Girgis, Jihong Park, Mehdi
   Bennis, Mérouane Debbah, "Predictive Control and Communication Co-Design via Two-Way Gaussian
   Process Regression and AoI-Aware Scheduling", arXiv:2101.11647 (v1),
   https://arxiv.org/abs/2101.11647. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2101_11647.ChannelEstimation

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Stochastic Lyapunov Drift-Plus-Penalty Optimization and Joint Power-Scheduling Decomposition

Formalizes Section IV (lines 429–519) of `arXiv:2101.11647v1` under
standard Lean axioms on canonical `Mathlib` probability, convexity, and matrix carriers.

## Source correspondence (`IEEE_TCOM_V2_JH.tex`, `arXiv:2101.11647v1`)
- Eqs. (31a)–(31b), Problem P3 Eqs. (32a)–(32e), Eqs. (33a)–(33b) (lines 433–455):
  `virtualQueueStep`, `virtualQueueSeq`, `aoiQueueStep`, `powerQueueStep`, `IsPathwiseRateStable`,
  `linkStabilityQueueStep`, `coupledStabilityQueueStep`, `IsMeanRateStable`, rate-stability
  constraint theorems, `strictConcaveOn_logCost`, `cesaroMean_logCost_le`, `IsP3AuxFeasible`,
  `isP3AuxFeasible_const_of_tendsto`, `convex_cost_cesaroMean_ge`,
  `p3_logCost_strict_gap_counterexample`.
- Eqs. (34)–(35), Problem P4 Eq. (36) (lines 456–468): `virtualQueueStep_sq_le`,
  `linkQueueLyapunov`, `twoLinkQueueLyapunov`, `twoLinkDriftBoundConst`,
  `linkDriftPlusPenalty_le`, `twoLinkDriftPlusPenalty_le`, `condDriftPlusPenalty_le_ae`.
- Subproblems P4.1–P4.2, Eqs. (37)–(40) (lines 470–487):
  `auxSubproblemObj`, `paperAuxSol`, `paperAuxAoISol`, `paperAuxPowerSol`, `endpointAuxMin`,
  counterexamples, `endpointAuxMin_le_auxSubproblemObj`, `auxSubproblemObj_le_paperAuxSol`.
- Subproblems P4.3–P4.5, Eqs. (41)–(45) (lines 488–519):
  `p43Obj`, `p43JointObj`, `p44Obj`, `p45Obj`, `p43Obj_eq_p44Obj`, `optimalTxPower`,
  `p44Obj_optimalTxPower_le`, `paperActiveSchedule`, `exactOptimalSchedule`,
  `p43Obj_joint_global_min`, `p45_positive_weight_idle_counterexample`.

## Source formulation notes
1. **Concave sign orientation** (Subproblems P4.1–P4.2, Eqs. (37)–(40)):
   Since $\log(1+\gamma)$ is strictly concave on $(-1, \infty)$, stationary points maximize
   $V\omega\log(1+\gamma) - Q\gamma$ (`paperAuxAoISol_not_isMinOn_counterexample`,
   `paperAuxPowerSol_not_isMinOn_counterexample`); minimization occurs at an endpoint
   (`endpointAuxMin_le_auxSubproblemObj`), while `paperAuxSol` uniquely maximizes it
   (`auxSubproblemObj_le_paperAuxSol`).
2. **Idle-link regime and tie-breaking** (Eq. (45)): Under $\sum_i \alpha^l_i \le 1$,
   positive power-queue weights can favor idle links (`p45_positive_weight_idle_counterexample`).
   With `≤` tie-breaking, `paperActiveSchedule` is optimal on active or nonpositive-weight regimes
   (`p45Obj_paperActiveSchedule_le`), and `exactOptimalSchedule` is unconditionally optimal.
3. **Auxiliary-variable Jensen orientation** (Problem P3, Eq. (32)): Convex nondecreasing costs
   obey $g(\bar{z}) \le \overline{g(\gamma)}$ (`convex_cost_cesaroMean_ge`); oscillating
   auxiliaries undercut `logCost` (`p3_logCost_strict_gap_counterexample`), while constants embed
   (`isP3AuxFeasible_const_of_tendsto`).
-/

public section
namespace Papers.arxiv_2101_11647
open Filter Finset Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

/-! ### Section IV: Virtual Queue Dynamics, Rate Stability, and Concave Cost Bridge -/
section VirtualQueues
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- One-step Lindley virtual queue update $Q^+ = \max(Q - s, 0) + a$. -/
@[expose]
def virtualQueueStep (Q service arrival : ℝ) : ℝ := max (Q - service) 0 + arrival
/-- Definitional formula for `virtualQueueStep`. -/
theorem virtualQueueStep_def (Q s a : ℝ) : virtualQueueStep Q s a = max (Q - s) 0 + a := rfl
/-- Sequential $1$-indexed virtual queue trajectory $Q_k$ started at $Q_0$. -/
@[expose]
def virtualQueueSeq (Q₀ : ℝ) (s a : ℕ → ℝ) : ℕ → ℝ
  | 0 => Q₀ | k + 1 => virtualQueueStep (virtualQueueSeq Q₀ s a k) (s (k + 1)) (a (k + 1))
/-- Initial value of `virtualQueueSeq` at index $0$. -/
@[simp, grind =] lemma virtualQueueSeq_zero (Q₀ : ℝ) (s a : ℕ → ℝ) :
    virtualQueueSeq Q₀ s a 0 = Q₀ := rfl
/-- One-step recurrence of `virtualQueueSeq` at index $k + 1$. -/
@[simp, grind =] lemma virtualQueueSeq_succ (Q₀ : ℝ) (s a : ℕ → ℝ) (k : ℕ) :
    virtualQueueSeq Q₀ s a (k + 1) =
      virtualQueueStep (virtualQueueSeq Q₀ s a k) (s (k + 1)) (a (k + 1)) := rfl
/-- Single-step AoI virtual queue update $Q^\beta_+ = \max(Q^\beta - \gamma^\beta, 0) + \beta$. -/
@[expose]
def aoiQueueStep (Q γβ β : ℝ) : ℝ := virtualQueueStep Q γβ β
/-- Single-step power virtual queue update $Q^P_+ = \max(Q^P - \gamma^P, 0) + \hat{P}$. -/
@[expose]
def powerQueueStep (Q γP Phat : ℝ) : ℝ := virtualQueueStep Q γP Phat
/-- Single-step per-link stability queue update with arrival $\mathcal{G}_{\mathrm{lb}}(m)$. -/
@[expose]
def linkStabilityQueueStep (Q α m : ℝ) : ℝ := virtualQueueStep Q α (clampUnit m)
/-- Single-step coupled UL-DL stability queue update with service $\alpha^u \alpha^d$. -/
@[expose]
def coupledStabilityQueueStep (Q αu αd m : ℝ) : ℝ := virtualQueueStep Q (αu * αd) (clampUnit m)
/-- Nonnegativity of `virtualQueueStep` whenever the arrival is nonnegative. -/
theorem virtualQueueStep_nonneg (Q s : ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ virtualQueueStep Q s a :=
  add_nonneg (le_max_right _ 0) ha
/-- Nonnegativity preservation along `virtualQueueSeq` for $Q_0 \ge 0$ and $a_k \ge 0$. -/
theorem virtualQueueSeq_nonneg {Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀) (s : ℕ → ℝ) {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a (k + 1)) : ∀ k, 0 ≤ virtualQueueSeq Q₀ s a k
  | 0 => hQ₀ | k + 1 => virtualQueueStep_nonneg _ _ (ha k)
/-- One-step queue increment lower bound $a - s \le Q^+ - Q$. -/
theorem sub_le_virtualQueueStep_sub (Q s a : ℝ) : a - s ≤ virtualQueueStep Q s a - Q := by
  rw [virtualQueueStep_def]; linarith [le_max_left (Q - s) 0]
private lemma sum_sub_le_virtualQueueSeq_sub (Q₀ : ℝ) (s a : ℕ → ℝ) :
    ∀ K, ∑ k ∈ Finset.range K, (a (k + 1) - s (k + 1)) ≤ virtualQueueSeq Q₀ s a K - Q₀
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, virtualQueueSeq_succ]
    linarith [sum_sub_le_virtualQueueSeq_sub Q₀ s a K,
      sub_le_virtualQueueStep_sub (virtualQueueSeq Q₀ s a K) (s (K + 1)) (a (K + 1))]
/-- Finite-horizon Cesàro telescoping inequality bounding arrival minus service means. -/
theorem cesaroMean_sub_le_virtualQueueSeq_div (Q₀ : ℝ) (s a : ℕ → ℝ) (K : ℕ) :
    cesaroMean a K - cesaroMean s K ≤ (virtualQueueSeq Q₀ s a K - Q₀) / (K : ℝ) := by
  rw [cesaroMean_def, cesaroMean_def, ← mul_sub, ← Finset.sum_sub_distrib, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sum_sub_le_virtualQueueSeq_sub Q₀ s a K)
    (inv_nonneg.mpr (Nat.cast_nonneg K))
/-- Pathwise rate stability $\lim_{K \to \infty} Q_K / K = 0$ of a queue trajectory. -/
@[expose]
def IsPathwiseRateStable (Q : ℕ → ℝ) : Prop := Tendsto (fun K : ℕ ↦ Q K / (K : ℝ)) atTop (𝓝 0)
/-- Stochastic mean-rate stability $\lim_{K \to \infty} \mathbb{E}[Q_K] / K = 0$ under $\mu$. -/
@[expose]
def IsMeanRateStable (μ : Measure Ω) (Q : ℕ → Ω → ℝ) : Prop :=
  Tendsto (fun K : ℕ ↦ (∫ ω, Q K ω ∂μ) / (K : ℝ)) atTop (𝓝 0)
private lemma cesaroLimsup_le_of_sub_le_tendsto_zero {u v e : ℕ → ℝ}
    (hle : ∀ K, 1 ≤ K → cesaroMean u K - cesaroMean v K ≤ e K) (he : Tendsto e atTop (𝓝 0)) :
    cesaroLimsup u ≤ cesaroLimsup v := by
  rw [cesaroLimsup_def, Filter.limsup_le_iff]; intro y hy; induction y using EReal.rec with
  | bot => exact absurd hy not_lt_bot
  | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  | coe c =>
    obtain ⟨m, hvm, hmc⟩ : ∃ m : ℝ, cesaroLimsup v < (m : EReal) ∧ m < c := by
      generalize hx : cesaroLimsup v = x at hy; induction x using EReal.rec with
      | bot => exact ⟨c - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact absurd hy (not_lt_of_ge le_top)
      | coe r => have hrc := EReal.coe_lt_coe_iff.mp hy
                 exact ⟨(r + c) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    have hv := ((Filter.limsup_le_iff (f := atTop)
      (u := fun K ↦ (cesaroMean v K : EReal))).mp le_rfl) _ hvm
    exact ((eventually_ge_atTop 1).and (hv.and
      (he.eventually (gt_mem_nhds (sub_pos.mpr hmc))))).mono fun K ⟨hK, hvK, heK⟩ ↦
        EReal.coe_lt_coe_iff.mpr (by linarith [hle K hK, EReal.coe_lt_coe_iff.mp hvK])
private lemma tendsto_sub_const_div_natCast {f : ℕ → ℝ} (c : ℝ)
    (hf : Tendsto (fun K : ℕ ↦ f K / (K : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦ (f K - c) / (K : ℝ)) atTop (𝓝 0) := by
  simpa [sub_div] using hf.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
/-- Pathwise rate stability of `virtualQueueSeq` implies $\bar{a} \le \bar{s}$ in `EReal`. -/
theorem cesaroLimsup_le_of_isPathwiseRateStable {Q₀ : ℝ} {s a : ℕ → ℝ}
    (hstab : IsPathwiseRateStable (virtualQueueSeq Q₀ s a)) : cesaroLimsup a ≤ cesaroLimsup s :=
  cesaroLimsup_le_of_sub_le_tendsto_zero (fun K _ ↦
    cesaroMean_sub_le_virtualQueueSeq_div Q₀ s a K) (tendsto_sub_const_div_natCast Q₀ hstab)
/-- Pathwise rate stability implies $\bar{a} \le \bar{s}$ in $\mathbb{R}$ on bounded sequences. -/
theorem cesaroLimsupReal_le_of_isPathwiseRateStable {Q₀ a₁ b₁ a₂ b₂ : ℝ} {s a : ℕ → ℝ}
    (ha_lo : ∀ k, a₁ ≤ a (k + 1)) (ha_hi : ∀ k, a (k + 1) ≤ b₁) (hs_lo : ∀ k, a₂ ≤ s (k + 1))
    (hs_hi : ∀ k, s (k + 1) ≤ b₂) (hstab : IsPathwiseRateStable (virtualQueueSeq Q₀ s a)) :
    cesaroLimsupReal a ≤ cesaroLimsupReal s := by
  rw [← EReal.coe_le_coe_iff, coe_cesaroLimsupReal_eq_cesaroLimsup ha_lo ha_hi,
    coe_cesaroLimsupReal_eq_cesaroLimsup hs_lo hs_hi]
  exact cesaroLimsup_le_of_isPathwiseRateStable hstab
private lemma integrable_virtualQueueSeq {Q₀ : Ω → ℝ} {s a : ℕ → Ω → ℝ} (hQ₀ : Integrable Q₀ μ)
    (hs : ∀ k, Integrable (s (k + 1)) μ) (ha : ∀ k, Integrable (a (k + 1)) μ) :
    ∀ K, Integrable (fun ω ↦ virtualQueueSeq (Q₀ ω) (s · ω) (a · ω) K) μ
  | 0 => hQ₀ | K + 1 => by
    simp only [virtualQueueSeq_succ, virtualQueueStep_def]
    exact (((integrable_virtualQueueSeq hQ₀ hs ha K).sub (hs K)).sup
      (integrable_zero _ _ μ)).add (ha K)
/-- Stochastic mean-rate stability implies expected Cesàro arrival-to-service dominance. -/
theorem cesaroLimsup_expectation_le_of_isMeanRateStable {Q₀ : Ω → ℝ} {s a : ℕ → Ω → ℝ}
    (hQ₀ : Integrable Q₀ μ) (hs : ∀ k, Integrable (s (k + 1)) μ)
    (ha : ∀ k, Integrable (a (k + 1)) μ)
    (hstab : IsMeanRateStable μ (fun k ω ↦ virtualQueueSeq (Q₀ ω) (s · ω) (a · ω) k)) :
    cesaroLimsup (fun k ↦ ∫ ω, a k ω ∂μ) ≤ cesaroLimsup (fun k ↦ ∫ ω, s k ω ∂μ) := by
  refine cesaroLimsup_le_of_sub_le_tendsto_zero (fun K _ ↦ ?_)
    (tendsto_sub_const_div_natCast (∫ ω, Q₀ ω ∂μ) hstab)
  have hQK := integrable_virtualQueueSeq hQ₀ hs ha K
  have hint := integral_mono (integrable_finsetSum _ fun k _ ↦ (ha k).sub (hs k)) (hQK.sub hQ₀)
    fun ω ↦ sum_sub_le_virtualQueueSeq_sub (Q₀ ω) (s · ω) (a · ω) K
  rw [integral_finsetSum _ (fun k _ ↦ (ha k).sub (hs k)), integral_sub' hQK hQ₀,
    Finset.sum_congr rfl (fun k _ ↦ integral_sub' (ha k) (hs k))] at hint
  rw [cesaroMean_def, cesaroMean_def, ← mul_sub, ← Finset.sum_sub_distrib, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (Nat.cast_nonneg K))
/-- Mean-rate stability of the AoI virtual queue enforces $\bar{\beta} \le \bar{\gamma}^\beta$. -/
theorem aoiQueue_meanRateStable_constraint {Q₀ : Ω → ℝ} {γβ β : ℕ → Ω → ℝ} (hQ₀ : Integrable Q₀ μ)
    (hγ : ∀ k, Integrable (γβ (k + 1)) μ) (hβ : ∀ k, Integrable (β (k + 1)) μ)
    (hstab : IsMeanRateStable μ (fun k ω ↦ virtualQueueSeq (Q₀ ω) (γβ · ω) (β · ω) k)) :
    cesaroLimsup (fun k ↦ ∫ ω, β k ω ∂μ) ≤ cesaroLimsup (fun k ↦ ∫ ω, γβ k ω ∂μ) :=
  cesaroLimsup_expectation_le_of_isMeanRateStable hQ₀ hγ hβ hstab
/-- Mean-rate stability of the power virtual queue enforces $\bar{\hat{P}} \le \bar{\gamma}^P$. -/
theorem powerQueue_meanRateStable_constraint {Q₀ : Ω → ℝ} {γP P : ℕ → Ω → ℝ}
    (hQ₀ : Integrable Q₀ μ) (hγ : ∀ k, Integrable (γP (k + 1)) μ)
    (hP : ∀ k, Integrable (P (k + 1)) μ)
    (hstab : IsMeanRateStable μ (fun k ω ↦ virtualQueueSeq (Q₀ ω) (γP · ω) (P · ω) k)) :
    cesaroLimsup (fun k ↦ ∫ ω, P k ω ∂μ) ≤ cesaroLimsup (fun k ↦ ∫ ω, γP k ω ∂μ) :=
  cesaroLimsup_expectation_le_of_isMeanRateStable hQ₀ hγ hP hstab
/-- Mean-rate stability of the per-link stability queue enforces expected constraint dominance. -/
theorem linkStabilityQueue_meanRateStable_constraint {Q₀ : Ω → ℝ} {α m : ℕ → Ω → ℝ}
    (hQ₀ : Integrable Q₀ μ) (hα : ∀ k, Integrable (α (k + 1)) μ)
    (hm : ∀ k, Integrable (fun ω ↦ clampUnit (m (k + 1) ω)) μ) (hstab : IsMeanRateStable μ
      (fun k ω ↦ virtualQueueSeq (Q₀ ω) (α · ω) (fun n ↦ clampUnit (m n ω)) k)) :
    cesaroLimsup (fun k ↦ ∫ ω, clampUnit (m k ω) ∂μ) ≤ cesaroLimsup (fun k ↦ ∫ ω, α k ω ∂μ) :=
  cesaroLimsup_expectation_le_of_isMeanRateStable hQ₀ hα hm hstab
/-- Mean-rate stability of the coupled stability queue enforces expected product dominance. -/
theorem coupledStabilityQueue_meanRateStable_constraint {Q₀ : Ω → ℝ} {αu αd m : ℕ → Ω → ℝ}
    (hQ₀ : Integrable Q₀ μ) (hα : ∀ k, Integrable (fun ω ↦ αu (k + 1) ω * αd (k + 1) ω) μ)
    (hm : ∀ k, Integrable (fun ω ↦ clampUnit (m (k + 1) ω)) μ) (hstab : IsMeanRateStable μ
      (fun k ω ↦ virtualQueueSeq (Q₀ ω) (fun n ↦ αu n ω * αd n ω) (fun n ↦ clampUnit (m n ω)) k)) :
    cesaroLimsup (fun k ↦ ∫ ω, clampUnit (m k ω) ∂μ) ≤
      cesaroLimsup (fun k ↦ ∫ ω, αu k ω * αd k ω ∂μ) :=
  cesaroLimsup_expectation_le_of_isMeanRateStable hQ₀ hα hm hstab
private lemma strictConcaveOn_logCost_Ioi : StrictConcaveOn ℝ (Set.Ioi (-1)) logCost := by
  refine ⟨convex_Ioi (-1), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩; simp only [Set.mem_Ioi] at hx hy
  have hlin : 1 + (a • x + b • y) = a • (1 + x) + b • (1 + y) := by
    simp only [smul_eq_mul]; linarith
  simpa only [logCost_def, hlin] using strictConcaveOn_log_Ioi.2 (by simp; linarith)
    (by simp; linarith) (fun h ↦ hxy (by linarith)) ha hb hab
/-- Strict concavity of `logCost` on $[0, \infty)$. -/
theorem strictConcaveOn_logCost : StrictConcaveOn ℝ (Set.Ici 0) logCost :=
  strictConcaveOn_logCost_Ioi.subset (fun _ hx ↦ by simp at *; linarith) (convex_Ici 0)
/-- Finite-horizon Jensen inequality for `logCost` on nonnegative sequences for $K \ge 1$. -/
theorem cesaroMean_logCost_le {z : ℕ → ℝ} (hz : ∀ k, 0 ≤ z (k + 1)) {K : ℕ} (hK : 1 ≤ K) :
    cesaroMean (fun k ↦ logCost (z k)) K ≤ logCost (cesaroMean z K) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa only [cesaroMean_def, smul_eq_mul, ← Finset.mul_sum] using
    strictConcaveOn_logCost.concaveOn.le_map_sum (t := Finset.range K) (w := fun _ ↦ (K : ℝ)⁻¹)
      (p := fun k ↦ z (k + 1)) (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg K))
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hKne]) (fun k _ ↦ hz k)
/-- Equality in the `logCost` Cesàro Jensen bridge for constant trajectories ($K \ge 1$). -/
theorem cesaroMean_logCost_const (c : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    cesaroMean (fun _ ↦ logCost c) K = logCost (cesaroMean (fun _ ↦ c) K) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [cesaroMean_def, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hKne]
/-- Auxiliary-variable feasibility predicate: long-term Cesàro dominance and slotwise bounds. -/
@[expose]
def IsP3AuxFeasible {m : Type*} (Bmax Pmax : ℝ) (β Phat γβ γP : m → ℕ → ℝ) : Prop :=
  (∀ i, cesaroLimsup (β i) ≤ cesaroLimsup (γβ i)) ∧
    (∀ i, cesaroLimsup (Phat i) ≤ cesaroLimsup (γP i)) ∧
    (∀ i k, 1 ≤ γβ i (k + 1) ∧ γβ i (k + 1) ≤ Bmax) ∧
    ∀ i k, 0 ≤ γP i (k + 1) ∧ γP i (k + 1) ≤ Pmax
@[simp, grind =] lemma isP3AuxFeasible_iff {m : Type*} {Bmax Pmax : ℝ}
    {β Phat γβ γP : m → ℕ → ℝ} : IsP3AuxFeasible Bmax Pmax β Phat γβ γP ↔
      (∀ i, cesaroLimsup (β i) ≤ cesaroLimsup (γβ i)) ∧
        (∀ i, cesaroLimsup (Phat i) ≤ cesaroLimsup (γP i)) ∧
        (∀ i k, 1 ≤ γβ i (k + 1) ∧ γβ i (k + 1) ≤ Bmax) ∧
        ∀ i k, 0 ≤ γP i (k + 1) ∧ γP i (k + 1) ≤ Pmax := Iff.rfl
private lemma tendsto_cesaroMean_mod_two (a b : ℝ) :
    Tendsto (cesaroMean (fun k ↦ if k % 2 = 0 then a else b)) atTop (𝓝 ((a + b) / 2)) := by
  set u : ℕ → ℝ := fun k ↦ if k % 2 = 0 then a else b
  have hsum (K : ℕ) : ∑ k ∈ range K, u (k + 1) =
      (K : ℝ) * ((a + b) / 2) + if K % 2 = 0 then 0 else (b - a) / 2 := by
    induction K with | zero => simp | succ K ih =>
      rw [sum_range_succ, ih]; rcases Nat.mod_two_eq_zero_or_one K with hm | hm <;>
        [simp [u, hm, show (K + 1) % 2 = 1 by omega];
         simp [u, hm, show (K + 1) % 2 = 0 by omega]] <;> ring
  rw [tendsto_iff_norm_sub_tendsto_zero]; refine squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) (eventually_ge_atTop 1 |>.mono fun K hK ↦ ?_)
    ((tendsto_const_nhds (x := |b - a| / 2)).div_atTop tendsto_natCast_atTop_atTop)
  rw [cesaroMean_def, hsum K, show (K : ℝ)⁻¹ * ((K : ℝ) * ((a + b) / 2) +
      if K % 2 = 0 then 0 else (b - a) / 2) - (a + b) / 2 = (if K % 2 = 0 then 0 else
    (b - a) / 2) / (K : ℝ) by field_simp [(Nat.cast_pos (α := ℝ).mpr hK).ne']; ring]
  split_ifs; exacts [by rw [zero_div, norm_zero]; positivity, by simp [Real.norm_eq_abs]]
private lemma cesaroLimsup_eq_of_tendsto {z c} (h : Tendsto (cesaroMean z) atTop (𝓝 c)) :
    cesaroLimsup z = (c : EReal) ∧ cesaroLimsupReal z = c :=
  ⟨(continuous_coe_real_ereal.continuousAt.tendsto.comp h).limsup_eq, h.limsup_eq⟩
private lemma cesaroLimsup_const (c : ℝ) :
    cesaroLimsup (fun _ ↦ c) = (c : EReal) ∧ cesaroLimsupReal (fun _ ↦ c) = c :=
  cesaroLimsup_eq_of_tendsto (by simpa [add_halves] using tendsto_cesaroMean_mod_two c c)
/-- Constant-auxiliary embedding for bounded trajectories with convergent Cesàro means. -/
theorem isP3AuxFeasible_const_of_tendsto {m : Type*} [Fintype m] (ωβ ωP : ℝ) {Bmax Pmax : ℝ}
    {β Phat : m → ℕ → ℝ} {βBar PBar : m → ℝ} (hβ : ∀ i k, 1 ≤ β i (k + 1) ∧ β i (k + 1) ≤ Bmax)
    (hP : ∀ i k, 0 ≤ Phat i (k + 1) ∧ Phat i (k + 1) ≤ Pmax)
    (hβ_lim : ∀ i, Tendsto (cesaroMean (β i)) atTop (𝓝 (βBar i)))
    (hP_lim : ∀ i, Tendsto (cesaroMean (Phat i)) atTop (𝓝 (PBar i))) :
    let γβ : m → ℕ → ℝ := fun i _ ↦ βBar i; let γP : m → ℕ → ℝ := fun i _ ↦ PBar i
    IsP3AuxFeasible Bmax Pmax β Phat γβ γP ∧
      cesaroLimsupReal (fun k ↦ linkCommCost ωβ ωP (γβ · k) (γP · k)) =
        linkCommCost ωβ ωP βBar PBar := by
  have hbnd {z a b c} (hz : ∀ k, a ≤ z (k + 1) ∧ z (k + 1) ≤ b)
      (h : Tendsto (cesaroMean z) atTop (𝓝 c)) : a ≤ c ∧ c ≤ b := by
    have hm := eventually_ge_atTop 1 |>.mono fun _ ↦ cesaroMean_mem_Icc (hz · |>.1) (hz · |>.2)
    exact ⟨ge_of_tendsto h (hm.mono fun _ hk ↦ hk.1), le_of_tendsto h (hm.mono fun _ hk ↦ hk.2)⟩
  let cl := @cesaroLimsup_eq_of_tendsto
  exact ⟨⟨fun i ↦ by rw [(cl (hβ_lim i)).1, (cesaroLimsup_const (βBar i)).1],
    fun i ↦ by rw [(cl (hP_lim i)).1, (cesaroLimsup_const (PBar i)).1],
    fun i _ ↦ hbnd (hβ i) (hβ_lim i), fun i _ ↦ hbnd (hP i) (hP_lim i)⟩,
    (cesaroLimsup_const (linkCommCost ωβ ωP βBar PBar)).2⟩
/-- Convex-cost finite-horizon lower bound for convex nondecreasing $g$ on $[0, \infty)$. -/
theorem convex_cost_cesaroMean_ge {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    (hg_mono : MonotoneOn g (Set.Ici 0)) {z γ : ℕ → ℝ} (hz : ∀ k, 0 ≤ z (k + 1))
    (hγ : ∀ k, 0 ≤ γ (k + 1)) {K : ℕ} (hK : 1 ≤ K) (hle : cesaroMean z K ≤ cesaroMean γ K) :
    g (cesaroMean z K) ≤ cesaroMean (fun k ↦ g (γ k)) K := by
  have hz0 : 0 ≤ cesaroMean z K := mul_nonneg (by positivity) (sum_nonneg fun k _ ↦ hz k)
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (hg_mono hz0 (hz0.trans hle) hle).trans ?_; simpa only [cesaroMean_def, smul_eq_mul,
    ← mul_sum] using hg_conv.map_sum_le (t := range K) (w := fun _ ↦ (K : ℝ)⁻¹)
      (p := fun k ↦ γ (k + 1)) (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg K))
      (by simp [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hKne]) (fun k _ ↦ hγ k)
/-- Strict-gap counterexample: oscillating $\gamma^\beta \in \{1, 3\}$ undercuts $\log 3$. -/
theorem p3_logCost_strict_gap_counterexample :
    let β : Unit → ℕ → ℝ := fun _ _ ↦ 2; let Phat : Unit → ℕ → ℝ := fun _ _ ↦ 0
    let γβ : Unit → ℕ → ℝ := fun _ k ↦ if k % 2 = 0 then 3 else 1
    let γP : Unit → ℕ → ℝ := fun _ _ ↦ 0
    IsP3AuxFeasible 3 1 β Phat γβ γP ∧
      cesaroLimsupReal (fun k ↦ linkCommCost 1 1 (γβ · k) (γP · k)) <
        linkCommCost 1 1 (fun i ↦ cesaroLimsupReal (β i))
          (fun i ↦ cesaroLimsupReal (Phat i)) := by
  intro β Phat γβ γP; have hβ := cesaroLimsup_const 2; have h0 := cesaroLimsup_const 0
  have hγβ := cesaroLimsup_eq_of_tendsto (tendsto_cesaroMean_mod_two 3 1)
  have h8 := Real.log_mul two_ne_zero (by norm_num : (4 : ℝ) ≠ 0); have h9 := Real.log_pow 3 2
  refine ⟨⟨fun _ ↦ by rw [hβ.1, hγβ.1]; norm_num, fun _ ↦ by rw [h0.1],
    fun _ _ ↦ by dsimp [γβ]; split_ifs <;> norm_num, fun _ _ ↦ by norm_num [γP]⟩, ?_⟩
  rw [show (fun k ↦ linkCommCost 1 1 (γβ · k) (γP · k)) =
      fun k ↦ if k % 2 = 0 then Real.log 4 else Real.log 2 from funext fun k ↦ by
    simp only [linkCommCost_def, γβ, γP, logCost_def]; split_ifs <;> simp <;> norm_num,
    (cesaroLimsup_eq_of_tendsto (tendsto_cesaroMean_mod_two (Real.log 4) (Real.log 2))).2]
  simp only [linkCommCost_def, β, Phat, hβ.2, h0.2, logCost_def]; norm_num at h8 h9 ⊢
  linarith [Real.log_lt_log (by norm_num) (by norm_num : (8 : ℝ) < 9)]
end VirtualQueues

/-! ### Section IV: Quadratic Lyapunov Function and Conditional Drift-Plus-Penalty Bound -/
section LyapunovDrift
variable {m : Type*} [Fintype m]
/-- Non-expansive virtual-queue square inequality for $a, b, c \ge 0$. -/
theorem virtualQueueStep_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    virtualQueueStep a b c ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * (b - c) := by
  rw [virtualQueueStep_def]; by_cases hab : a - b ≤ 0
  · rw [max_eq_right hab]; nlinarith [sq_nonneg (a - b), mul_nonneg ha hc]
  · rw [max_eq_left (le_of_not_ge hab)]; nlinarith [mul_nonneg hb hc]
/-- Per-link quadratic virtual-queue Lyapunov function. -/
@[expose]
noncomputable def linkQueueLyapunov (Qβ QP QCl QC : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (Qβ i ^ 2 + QP i ^ 2 + QC i ^ 2 + QCl i ^ 2)
/-- Combined two-link (UL + DL + shared coupled queue) quadratic Lyapunov function. -/
@[expose]
noncomputable def twoLinkQueueLyapunov (Qβu Qβd QPu QPd QCu QCd QC : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i,
    (Qβu i ^ 2 + Qβd i ^ 2 + QPu i ^ 2 + QPd i ^ 2 + QCu i ^ 2 + QCd i ^ 2 + QC i ^ 2)
/-- Explicit second-moment constant $B = M (B_{\max}^2 + P_{\max}^2 + 2)$ for per-link drift. -/
@[expose]
def linkDriftBoundConst (M : ℕ) (Bmax Pmax : ℝ) : ℝ := (M : ℝ) * (Bmax ^ 2 + Pmax ^ 2 + 2)
/-- Per-slot drift-plus-penalty upper-bound objective for a link paired with the coupled queue. -/
@[expose]
noncomputable def p4LinkObj (V ωβ ωP : ℝ) (Qβ QP QCl QC γβ β γP Phat αl αu αd ml mc : m → ℝ) :
    ℝ := ∑ i, ((V * ωβ * logCost (γβ i) - Qβ i * γβ i) + (V * ωP * logCost (γP i) - QP i * γP i) +
      Qβ i * β i + QP i * Phat i - QCl i * (αl i - clampUnit (ml i)) -
      QC i * (αu i * αd i - clampUnit (mc i)))
private lemma half_virtualQueueStep_drift_le {a b c M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbM : b ≤ M)
    (hc : 0 ≤ c) (hcM : c ≤ M) :
    (1 / 2 : ℝ) * (virtualQueueStep a b c ^ 2 - a ^ 2) ≤ M ^ 2 - a * (b - c) := by
  linarith [virtualQueueStep_sq_le ha hb hc, sq_le_sq' (by linarith) hbM,
    sq_le_sq' (by linarith) hcM]
/-- Pathwise one-step drift-plus-penalty bound for `linkQueueLyapunov`. -/
theorem linkDriftPlusPenalty_le (V ωβ ωP Bmax Pmax : ℝ)
    {Qβ QP QCl QC γβ β γP Phat αl αu αd ml mc : m → ℝ}
    (hQβ : ∀ i, 0 ≤ Qβ i) (hQP : ∀ i, 0 ≤ QP i) (hQCl : ∀ i, 0 ≤ QCl i) (hQC : ∀ i, 0 ≤ QC i)
    (hγβ : ∀ i, 1 ≤ γβ i ∧ γβ i ≤ Bmax) (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ Bmax)
    (hγP : ∀ i, 0 ≤ γP i ∧ γP i ≤ Pmax) (hPhat : ∀ i, 0 ≤ Phat i ∧ Phat i ≤ Pmax)
    (hαl : ∀ i, 0 ≤ αl i ∧ αl i ≤ 1) (hαu : ∀ i, 0 ≤ αu i ∧ αu i ≤ 1)
    (hαd : ∀ i, 0 ≤ αd i ∧ αd i ≤ 1) :
    linkQueueLyapunov (fun i ↦ aoiQueueStep (Qβ i) (γβ i) (β i))
        (fun i ↦ powerQueueStep (QP i) (γP i) (Phat i))
        (fun i ↦ linkStabilityQueueStep (QCl i) (αl i) (ml i))
        (fun i ↦ coupledStabilityQueueStep (QC i) (αu i) (αd i) (mc i)) -
      linkQueueLyapunov Qβ QP QCl QC + V * linkCommCost ωβ ωP γβ γP ≤
      linkDriftBoundConst (Fintype.card m) Bmax Pmax +
        p4LinkObj V ωβ ωP Qβ QP QCl QC γβ β γP Phat αl αu αd ml mc := by
  rw [show linkDriftBoundConst (Fintype.card m) Bmax Pmax = ∑ _i : m, (Bmax ^ 2 + Pmax ^ 2 + 2) by
    simp [linkDriftBoundConst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring]
  simp only [linkQueueLyapunov, linkCommCost_def, p4LinkObj, mul_add, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, aoiQueueStep, powerQueueStep,
    linkStabilityQueueStep, coupledStabilityQueueStep]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := half_virtualQueueStep_drift_le (hQβ i) (by linarith [(hγβ i).1]) (hγβ i).2
    (hβ i).1 (hβ i).2
  have h2 := half_virtualQueueStep_drift_le (hQP i) (hγP i).1 (hγP i).2 (hPhat i).1 (hPhat i).2
  have h3 := half_virtualQueueStep_drift_le (hQCl i) (hαl i).1 (hαl i).2
    (clampUnit_nonneg (ml i)) (clampUnit_le_one (ml i))
  linarith [half_virtualQueueStep_drift_le (hQC i) (mul_nonneg (hαu i).1 (hαd i).1)
    (by nlinarith [(hαu i).1, (hαu i).2, (hαd i).1, (hαd i).2]) (clampUnit_nonneg (mc i))
    (clampUnit_le_one (mc i))]
/-- Second-moment constant $M (B_{\max,u}^2 + B_{\max,d}^2 + P_{\max,u}^2 + P_{\max,d}^2 + 3)$. -/
@[expose]
def twoLinkDriftBoundConst (M : ℕ) (BmaxU BmaxD PmaxU PmaxD : ℝ) : ℝ :=
  (M : ℝ) * (BmaxU ^ 2 + BmaxD ^ 2 + PmaxU ^ 2 + PmaxD ^ 2 + 3)
/-- Definitional formula for `twoLinkDriftBoundConst`. -/
theorem twoLinkDriftBoundConst_def (M : ℕ) (a b c d : ℝ) :
    twoLinkDriftBoundConst M a b c d = (M : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 3) := rfl
/-- Conditional Lyapunov drift-plus-penalty given sub-$\sigma$-algebra $\mathcal{F}$. -/
@[expose]
noncomputable def condDriftPlusPenalty {Ω : Type*} (ℱ : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) (V ωβ ωP : ℝ) (Qβ QP QCl QC Qβ' QP' QCl' QC' γβ γP : Ω → m → ℝ) : Ω → ℝ :=
  μ[fun ω ↦ linkQueueLyapunov (Qβ' ω) (QP' ω) (QCl' ω) (QC' ω) -
    linkQueueLyapunov (Qβ ω) (QP ω) (QCl ω) (QC ω) + V * linkCommCost ωβ ωP (γβ ω) (γP ω) | ℱ]
private lemma integrable_queue_step {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ] {q b c : Ω → ℝ} {C : ℝ}
    (hq_m : StronglyMeasurable[ℱ] q) (hq_sq : Integrable (fun ω ↦ q ω ^ 2) μ)
    (hb_m : AEStronglyMeasurable b μ) (hc_m : AEStronglyMeasurable c μ) (hq0 : ∀ ω, 0 ≤ q ω)
    (hb : ∀ ω, 0 ≤ b ω ∧ b ω ≤ C) (hc : ∀ ω, 0 ≤ c ω ∧ c ω ≤ C) :
    Integrable (fun ω ↦ virtualQueueStep (q ω) (b ω) (c ω) ^ 2) μ ∧
      Integrable (fun ω ↦ q ω * b ω) μ ∧ Integrable (fun ω ↦ q ω * c ω) μ ∧
      Integrable (fun ω ↦ q ω * (b ω - c ω)) μ := by
  have hq_ae : AEStronglyMeasurable q μ := (hq_m.mono hℱ).aestronglyMeasurable
  have hq1 : Integrable q μ := (hq_sq.add (integrable_const 1)).mono' hq_ae <|
    Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_abs (q ω), sq_nonneg (|q ω| - 1)]
  have hm := (((hq_ae.sub hb_m).sup (aestronglyMeasurable_const (b := (0 : ℝ)))).add hc_m).pow 2
  have hmul : ∀ {z : Ω → ℝ}, AEStronglyMeasurable z μ → (∀ ω, 0 ≤ z ω ∧ z ω ≤ C) →
      Integrable (fun ω ↦ q ω * z ω) μ := fun hz hzb ↦
    (hq1.norm.const_mul C).mono' (hq1.aestronglyMeasurable.mul hz) <| Eventually.of_forall
      fun ω ↦ by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hzb ω).1, mul_comm]
                 exact mul_le_mul_of_nonneg_right (hzb ω).2 (abs_nonneg (q ω))
  refine ⟨((hq_sq.const_mul 2).add (integrable_const (2 * C ^ 2))).mono' hm
    (Eventually.of_forall fun ω ↦ ?_), hmul hb_m hb, hmul hc_m hc,
    ((hmul hb_m hb).sub (hmul hc_m hc)).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)⟩
  have hub : virtualQueueStep (q ω) (b ω) (c ω) ≤ q ω + C := by
    rw [virtualQueueStep_def]; exact add_le_add (max_le (by linarith [(hb ω).1]) (hq0 ω)) (hc ω).2
  have hstep0 : 0 ≤ virtualQueueStep (q ω) (b ω) (c ω) :=
    virtualQueueStep_nonneg (q ω) (b ω) (hc ω).1
  simp only [Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (virtualQueueStep (q ω) (b ω) (c ω)))]
  nlinarith [sq_le_sq' (by linarith) hub, sq_nonneg (q ω - C)]
private lemma integrable_logCost_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {z : Ω → ℝ} (hz : AEStronglyMeasurable z μ) {C : ℝ}
    (hzb : ∀ ω, 0 ≤ z ω ∧ z ω ≤ C) : Integrable (fun ω ↦ logCost (z ω)) μ :=
  (integrable_const (logCost C)).mono'
    (aemeasurable_const.add hz.aemeasurable).log.aestronglyMeasurable <| Eventually.of_forall
      fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (logCost_nonneg (hzb ω).1)]
                 exact logCost_le_logCost (by linarith [(hzb ω).1]) (hzb ω).2
/-- Almost-everywhere conditional drift-plus-penalty upper bound with respect to any
sub-$\sigma$-algebra $\mathcal{F} \le m_\Omega$ under which current queues are measurable. -/
theorem condDriftPlusPenalty_le_ae {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ] (V ωβ ωP Bmax Pmax : ℝ)
    {Qβ QP QCl QC γβ β γP Phat αl αu αd ml mc : Ω → m → ℝ}
    (hQβ_m : ∀ i, StronglyMeasurable[ℱ] (Qβ · i)) (hQP_m : ∀ i, StronglyMeasurable[ℱ] (QP · i))
    (hQCl_m : ∀ i, StronglyMeasurable[ℱ] (QCl · i)) (hQC_m : ∀ i, StronglyMeasurable[ℱ] (QC · i))
    (hQβ_sq : ∀ i, Integrable (fun ω ↦ Qβ ω i ^ 2) μ)
    (hQP_sq : ∀ i, Integrable (fun ω ↦ QP ω i ^ 2) μ)
    (hQCl_sq : ∀ i, Integrable (fun ω ↦ QCl ω i ^ 2) μ)
    (hQC_sq : ∀ i, Integrable (fun ω ↦ QC ω i ^ 2) μ)
    (hγβ_m : ∀ i, AEStronglyMeasurable (γβ · i) μ) (hβ_m : ∀ i, AEStronglyMeasurable (β · i) μ)
    (hγP_m : ∀ i, AEStronglyMeasurable (γP · i) μ)
    (hPhat_m : ∀ i, AEStronglyMeasurable (Phat · i) μ)
    (hαl_m : ∀ i, AEStronglyMeasurable (αl · i) μ) (hαu_m : ∀ i, AEStronglyMeasurable (αu · i) μ)
    (hαd_m : ∀ i, AEStronglyMeasurable (αd · i) μ)
    (hml_m : ∀ i, AEStronglyMeasurable (fun ω ↦ clampUnit (ml ω i)) μ)
    (hmc_m : ∀ i, AEStronglyMeasurable (fun ω ↦ clampUnit (mc ω i)) μ)
    (hQβ : ∀ ω i, 0 ≤ Qβ ω i) (hQP : ∀ ω i, 0 ≤ QP ω i) (hQCl : ∀ ω i, 0 ≤ QCl ω i)
    (hQC : ∀ ω i, 0 ≤ QC ω i) (hγβ : ∀ ω i, 1 ≤ γβ ω i ∧ γβ ω i ≤ Bmax)
    (hβ : ∀ ω i, 0 ≤ β ω i ∧ β ω i ≤ Bmax) (hγP : ∀ ω i, 0 ≤ γP ω i ∧ γP ω i ≤ Pmax)
    (hPhat : ∀ ω i, 0 ≤ Phat ω i ∧ Phat ω i ≤ Pmax) (hαl : ∀ ω i, 0 ≤ αl ω i ∧ αl ω i ≤ 1)
    (hαu : ∀ ω i, 0 ≤ αu ω i ∧ αu ω i ≤ 1) (hαd : ∀ ω i, 0 ≤ αd ω i ∧ αd ω i ≤ 1) :
    condDriftPlusPenalty ℱ μ V ωβ ωP Qβ QP QCl QC
        (fun ω i ↦ aoiQueueStep (Qβ ω i) (γβ ω i) (β ω i))
        (fun ω i ↦ powerQueueStep (QP ω i) (γP ω i) (Phat ω i))
        (fun ω i ↦ linkStabilityQueueStep (QCl ω i) (αl ω i) (ml ω i))
        (fun ω i ↦ coupledStabilityQueueStep (QC ω i) (αu ω i) (αd ω i) (mc ω i)) γβ γP ≤ᵐ[μ]
      (fun _ ↦ linkDriftBoundConst (Fintype.card m) Bmax Pmax) +
        μ[fun ω ↦ p4LinkObj V ωβ ωP (Qβ ω) (QP ω) (QCl ω) (QC ω) (γβ ω) (β ω)
          (γP ω) (Phat ω) (αl ω) (αu ω) (αd ω) (ml ω) (mc ω) | ℱ] := by
  have h1 := fun i ↦ integrable_queue_step hℱ (hQβ_m i) (hQβ_sq i) (hγβ_m i) (hβ_m i) (hQβ · i)
    (fun ω ↦ ⟨by linarith [(hγβ ω i).1], (hγβ ω i).2⟩) (hβ · i)
  have h2 := fun i ↦ integrable_queue_step hℱ (hQP_m i) (hQP_sq i) (hγP_m i) (hPhat_m i)
    (hQP · i) (hγP · i) (hPhat · i)
  have h3 := fun i ↦ integrable_queue_step hℱ (hQCl_m i) (hQCl_sq i) (hαl_m i) (hml_m i)
    (hQCl · i) (hαl · i) (fun ω ↦ ⟨clampUnit_nonneg (ml ω i), clampUnit_le_one (ml ω i)⟩)
  have h4 := fun i ↦ integrable_queue_step hℱ (hQC_m i) (hQC_sq i)
    ((hαu_m i).mul (hαd_m i) : AEStronglyMeasurable (fun ω ↦ αu ω i * αd ω i) μ) (hmc_m i)
    (hQC · i) (fun ω ↦ ⟨mul_nonneg (hαu ω i).1 (hαd ω i).1,
      by dsimp; nlinarith [(hαu ω i).1, (hαu ω i).2, (hαd ω i).1, (hαd ω i).2]⟩)
    (fun ω ↦ ⟨clampUnit_nonneg (mc ω i), clampUnit_le_one (mc ω i)⟩)
  have hlogβ := fun i ↦ integrable_logCost_of_bdd (hγβ_m i)
    fun ω ↦ ⟨by linarith [(hγβ ω i).1], (hγβ ω i).2⟩
  have hlogP := fun i ↦ integrable_logCost_of_bdd (hγP_m i) (hγP · i)
  have hint_p4 : Integrable (fun ω ↦ p4LinkObj V ωβ ωP (Qβ ω) (QP ω) (QCl ω) (QC ω)
      (γβ ω) (β ω) (γP ω) (Phat ω) (αl ω) (αu ω) (αd ω) (ml ω) (mc ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ ((((((hlogβ i).const_mul (V * ωβ)).sub (h1 i).2.1).add
      (((hlogP i).const_mul (V * ωP)).sub (h2 i).2.1)).add (h1 i).2.2.1).add (h2 i).2.2.1).sub
      (h3 i).2.2.2 |>.sub (h4 i).2.2.2
  refine (condExp_mono (m := ℱ) ?_ ((integrable_const _).add hint_p4)
    (Eventually.of_forall fun ω ↦ linkDriftPlusPenalty_le V ωβ ωP Bmax Pmax (hQβ ω) (hQP ω)
      (hQCl ω) (hQC ω) (hγβ ω) (hβ ω) (hγP ω) (hPhat ω) (hαl ω) (hαu ω) (hαd ω))).trans_eq
    ((condExp_add (integrable_const _) hint_p4 ℱ).trans
      (EventuallyEq.add (EventuallyEq.of_eq (condExp_const hℱ _)) EventuallyEq.rfl))
  simp only [linkQueueLyapunov, linkCommCost_def, aoiQueueStep, powerQueueStep,
    linkStabilityQueueStep, coupledStabilityQueueStep]
  exact (((integrable_finsetSum _ fun i _ ↦ (((h1 i).1.add (h2 i).1).add (h4 i).1).add
    (h3 i).1).const_mul _).sub ((integrable_finsetSum _ fun i _ ↦
      (((hQβ_sq i).add (hQP_sq i)).add (hQC_sq i)).add (hQCl_sq i)).const_mul _)).add
    ((((integrable_finsetSum _ fun i _ ↦ hlogβ i).const_mul ωβ).add
      ((integrable_finsetSum _ fun i _ ↦ hlogP i).const_mul ωP)).const_mul V)
end LyapunovDrift

/-! ### Section IV-A: Auxiliary Variable Subproblems, Counterexamples, and Sharp Repairs -/
section AuxiliarySubproblems
/-- Per-system auxiliary objective $V \omega \log(1 + \gamma) - Q \gamma$. -/
@[expose]
noncomputable def auxSubproblemObj (V ω Q γ : ℝ) : ℝ := V * ω * logCost γ - Q * γ
/-- Stationary-point projection $\min(\max((V \omega - Q) / Q, \mathrm{lo}), \mathrm{hi})$. -/
@[expose]
noncomputable def paperAuxSol (V ω Q lo hi : ℝ) : ℝ := min (max ((V * ω - Q) / Q) lo) hi
/-- Closed-form AoI auxiliary formula on $[1, B_{\max}]$. -/
@[expose]
noncomputable def paperAuxAoISol (V ωβ Qβ Bmax : ℝ) : ℝ := paperAuxSol V ωβ Qβ 1 Bmax
/-- Closed-form transmit-power auxiliary formula on $[0, P_{\max}]$. -/
@[expose]
noncomputable def paperAuxPowerSol (V ωP QP Pmax : ℝ) : ℝ := paperAuxSol V ωP QP 0 Pmax
/-- Feasibility `paperAuxSol V ω Q lo hi ∈ [lo, hi]` whenever $\mathrm{lo} \le \mathrm{hi}$. -/
theorem paperAuxSol_mem_Icc {lo hi : ℝ} (hlh : lo ≤ hi) (V ω Q : ℝ) :
    paperAuxSol V ω Q lo hi ∈ Set.Icc lo hi := ⟨le_min (le_max_right _ lo) hlh, min_le_right _ hi⟩
/-- Positive AoI instance ($V = 1000, \omega_\beta = 1, Q^\beta = 400, B_{\max} = 90$) where
`paperAuxAoISol` equals $3/2 \in [1, 90]$ and exceeds the objective value at $\gamma = 1$. -/
theorem paperAuxAoISol_not_isMinOn_counterexample :
    paperAuxAoISol 1000 1 400 90 ∈ Set.Icc (1 : ℝ) 90 ∧
      auxSubproblemObj 1000 1 400 1 < auxSubproblemObj 1000 1 400 (paperAuxAoISol 1000 1 400 90) ∧
      ¬ IsMinOn (auxSubproblemObj 1000 1 400) (Set.Icc 1 90) (paperAuxAoISol 1000 1 400 90) := by
  have hs : paperAuxAoISol 1000 1 400 90 = 3 / 2 := by norm_num [paperAuxAoISol, paperAuxSol]
  have hlb := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have heq : Real.log (5 / 2) - Real.log 2 = Real.log (5 / 4) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hlt : auxSubproblemObj 1000 1 400 1 < auxSubproblemObj 1000 1 400 (3 / 2) := by
    dsimp [auxSubproblemObj]; rw [logCost_def, logCost_def]; norm_num at hlb ⊢; linarith
  exact ⟨hs.symm ▸ by norm_num, hs.symm ▸ hlt, fun hm ↦ (hs.symm ▸ hlt).not_ge (hm (by norm_num))⟩
/-- Positive power instance ($V = 1000, \omega_P = 1, Q^P = 400, P_{\max} = 100$) where
`paperAuxPowerSol` equals $3/2 \in [0, 100]$ and exceeds the objective value at $\gamma = 0$. -/
theorem paperAuxPowerSol_not_isMinOn_counterexample :
    paperAuxPowerSol 1000 1 400 100 ∈ Set.Icc (0 : ℝ) 100 ∧
      auxSubproblemObj 1000 1 400 0 <
        auxSubproblemObj 1000 1 400 (paperAuxPowerSol 1000 1 400 100) ∧
      ¬ IsMinOn (auxSubproblemObj 1000 1 400) (Set.Icc 0 100)
          (paperAuxPowerSol 1000 1 400 100) := by
  have hs : paperAuxPowerSol 1000 1 400 100 = 3 / 2 := by norm_num [paperAuxPowerSol, paperAuxSol]
  have hlb := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hlt : auxSubproblemObj 1000 1 400 0 < auxSubproblemObj 1000 1 400 (3 / 2) := by
    dsimp [auxSubproblemObj]; rw [logCost_zero, logCost_def]; norm_num at hlb ⊢; linarith
  exact ⟨hs.symm ▸ by norm_num, hs.symm ▸ hlt, fun hm ↦ (hs.symm ▸ hlt).not_ge (hm (by norm_num))⟩
/-- Endpoint selector minimizing the concave objective `auxSubproblemObj` on $[a, b]$. -/
@[expose]
noncomputable def endpointAuxMin (V ω Q lo hi : ℝ) : ℝ :=
  if auxSubproblemObj V ω Q lo ≤ auxSubproblemObj V ω Q hi then lo else hi
/-- Feasibility `endpointAuxMin V ω Q lo hi ∈ [lo, hi]` whenever $\mathrm{lo} \le \mathrm{hi}$. -/
theorem endpointAuxMin_mem_Icc {lo hi : ℝ} (hlh : lo ≤ hi) (V ω Q : ℝ) :
    endpointAuxMin V ω Q lo hi ∈ Set.Icc lo hi := by
  unfold endpointAuxMin; split_ifs <;> simp [hlh]
/-- Boundary minimization of `auxSubproblemObj` over $[\mathrm{lo}, \mathrm{hi}]$. -/
theorem endpointAuxMin_le_auxSubproblemObj {V ω Q lo hi γ : ℝ} (hV : 0 ≤ V) (hω : 0 ≤ ω)
    (hlo : -1 < lo) (hlh : lo ≤ hi) (hγ : γ ∈ Set.Icc lo hi) :
    auxSubproblemObj V ω Q (endpointAuxMin V ω Q lo hi) ≤ auxSubproblemObj V ω Q γ := by
  have hconc : ConcaveOn ℝ (Set.Ioi (-1)) (auxSubproblemObj V ω Q) := ⟨convex_Ioi (-1),
    fun x hx y hy a b ha hb hab ↦ by
      have hm := mul_le_mul_of_nonneg_left
        (strictConcaveOn_logCost_Ioi.concaveOn.2 hx hy ha hb hab) (mul_nonneg hV hω)
      dsimp [auxSubproblemObj]; simp only [smul_eq_mul] at hm ⊢; linarith⟩
  have hmin := hconc.min_le_of_mem_Icc (Set.mem_Ioi.mpr hlo) (Set.mem_Ioi.mpr (by linarith)) hγ
  unfold endpointAuxMin
  split_ifs with h; exacts [(min_eq_left h) ▸ hmin, (min_eq_right (le_of_not_ge h)) ▸ hmin]
/-- Global maximization of `auxSubproblemObj` by `paperAuxSol` on $[\mathrm{lo}, \mathrm{hi}]$. -/
theorem auxSubproblemObj_le_paperAuxSol {V ω Q lo hi γ : ℝ} (hV : 0 < V) (hω : 0 < ω)
    (hQ : 0 < Q) (hlo : -1 < lo) (hlh : lo ≤ hi) (hγ : γ ∈ Set.Icc lo hi) :
    auxSubproblemObj V ω Q γ ≤ auxSubproblemObj V ω Q (paperAuxSol V ω Q lo hi) ∧
      (γ ≠ paperAuxSol V ω Q lo hi →
        auxSubproblemObj V ω Q γ < auxSubproblemObj V ω Q (paperAuxSol V ω Q lo hi)) := by
  set y := paperAuxSol V ω Q lo hi; set s := (V * ω - Q) / Q
  have h1γ : 0 < 1 + γ := by linarith [hγ.1]
  have h1y : 0 < 1 + y := by linarith [(paperAuxSol_mem_Icc hlh V ω Q).1]
  have hdp : 0 < (1 + γ) / (1 + y) := div_pos h1γ h1y
  have hratio : (1 + γ) / (1 + y) - 1 = (γ - y) / (1 + y) := by field_simp [h1y.ne']; ring
  have hprod : (s - y) * (γ - y) ≤ 0 := by
    dsimp only [y, paperAuxSol, s]; rcases le_total ((V * ω - Q) / Q) lo with hsl | hsl
    · rw [max_eq_right hsl, min_eq_left hlh]; nlinarith [hγ.1]
    · rcases le_total ((V * ω - Q) / Q) hi with hsh | hsh
      · rw [max_eq_left hsl, min_eq_left hsh, sub_self, zero_mul]
      · rw [max_eq_left hsl, min_eq_right hsh]; nlinarith [hγ.2]
  have hlin : V * ω * ((γ - y) / (1 + y)) - Q * (γ - y) ≤ 0 := by
    have hs_id : V * ω = Q * (1 + s) := by dsimp only [s]; field_simp [hQ.ne']; ring
    have := mul_nonpos_of_nonneg_of_nonpos (div_pos hQ h1y).le hprod
    linarith [show V * ω * ((γ - y) / (1 + y)) - Q * (γ - y) =
      Q / (1 + y) * ((s - y) * (γ - y)) by rw [hs_id]; field_simp [h1y.ne']; ring]
  have hdiff : auxSubproblemObj V ω Q γ - auxSubproblemObj V ω Q y =
      V * ω * Real.log ((1 + γ) / (1 + y)) - Q * (γ - y) := by
    dsimp [auxSubproblemObj]; rw [logCost_def, logCost_def]
    linarith [congrArg (V * ω * ·) (Real.log_div h1γ.ne' h1y.ne')]
  have hle_log := mul_le_mul_of_nonneg_left
    (hratio ▸ Real.log_le_sub_one_of_pos hdp) (mul_pos hV hω).le
  refine ⟨by linarith, fun hne ↦ ?_⟩
  have hne1 : (1 + γ) / (1 + y) ≠ 1 := fun h ↦
    hne (by linarith [(div_eq_one_iff_eq h1y.ne').mp h])
  linarith [mul_lt_mul_of_pos_left (hratio ▸ Real.log_lt_sub_one_of_pos hdp hne1) (mul_pos hV hω)]
end AuxiliarySubproblems

/-! ### Section IV-B: Joint Transmit Power and UL-DL Scheduling Subproblems -/
section PowerAndScheduling
/-- Uplink constant scheduling offset $-Q^{\beta^u} \beta^u_{\mathrm{prev}} - Q^{C^u}$. -/
@[expose]
def qS1 (Qβu βuPrev QCu : ℝ) : ℝ := -Qβu * βuPrev - QCu
/-- Downlink constant scheduling offset $-Q^{\beta^d} \beta^d_{\mathrm{prev}} - Q^{C^d}$. -/
@[expose]
def qC1 (Qβd βdPrev QCd : ℝ) : ℝ := -Qβd * βdPrev - QCd
/-- Schedule-independent baseline constant $\mathcal{Q}^{l_1}$ in the decomposed objective. -/
@[expose]
def ql1 (Qβu Qβd QCu QCd QC βuPrev βdPrev mu md mc : ℝ) : ℝ :=
  QCu * clampUnit mu + QCd * clampUnit md + QC * clampUnit mc + Qβu * (1 + βuPrev) +
    Qβd * (1 + βdPrev)
/-- Uplink scheduling weight $\mathbb{Q}^1 = \mathcal{Q}^{S_1} + Q^{P^u} P^{u^*}$. -/
@[expose]
def qWeight1 (qS1v QPu PuStar : ℝ) : ℝ := qS1v + QPu * PuStar
/-- Downlink scheduling weight $\mathbb{Q}^2 = \mathcal{Q}^{C_1} + Q^{P^d} P^{d^*}$. -/
@[expose]
def qWeight2 (qC1v QPd PdStar : ℝ) : ℝ := qC1v + QPd * PdStar
/-- Coupled UL-DL co-scheduling weight $\mathbb{Q}^3 = -Q^C$. -/
@[expose]
def qWeight3 (QC : ℝ) : ℝ := -QC
/-- Indicator schedule vector activating exclusively control system $j \in \mathcal{M}$. -/
@[expose]
def unitSchedule {m : Type*} [DecidableEq m] (j : m) : m → ℝ := fun i ↦ if i = j then 1 else 0
section SingleLinkPower
variable {ι : Type*} [Fintype ι]
/-- Threshold-based optimal transmit power on $[0, P_{\max}]$. -/
@[expose]
noncomputable def optimalTxPower (QP snrTh N₀ : ℝ) (H : Matrix ι ι ℝ) (Pmax : ℝ) : ℝ :=
  if 0 ≤ QP then snrTh * N₀ / ‖H‖ ^ 2 else Pmax
/-- Feasibility and SNR-reliability of `optimalTxPower`. -/
theorem optimalTxPower_feasible (QP : ℝ) {snrTh N₀ Pmax : ℝ} {H : Matrix ι ι ℝ}
    (hsnr : 0 ≤ snrTh) (hN₀ : 0 < N₀) (hH : 0 < ‖H‖ ^ 2) (hfeas : snrTh * N₀ / ‖H‖ ^ 2 ≤ Pmax) :
    0 ≤ optimalTxPower QP snrTh N₀ H Pmax ∧ optimalTxPower QP snrTh N₀ H Pmax ≤ Pmax ∧
      snrTh ≤ channelSNR (optimalTxPower QP snrTh N₀ H Pmax) H N₀ := by
  have hlo0 : 0 ≤ snrTh * N₀ / ‖H‖ ^ 2 := div_nonneg (mul_nonneg hsnr hN₀.le) hH.le
  rw [snrTh_le_channelSNR_iff hN₀ hH]; unfold optimalTxPower
  split_ifs; exacts [⟨hlo0, hfeas, le_rfl⟩, ⟨hlo0.trans hfeas, le_rfl, hfeas⟩]
private lemma mul_optimalTxPower_le (QP : ℝ) {snrTh N₀ Pmax P : ℝ} {H : Matrix ι ι ℝ}
    (hlo : snrTh * N₀ / ‖H‖ ^ 2 ≤ P) (hhi : P ≤ Pmax) :
    QP * optimalTxPower QP snrTh N₀ H Pmax ≤ QP * P := by
  unfold optimalTxPower; split_ifs with hQP
  exacts [mul_le_mul_of_nonneg_left hlo hQP, mul_le_mul_of_nonpos_left hhi (le_of_not_ge hQP)]
end SingleLinkPower
section FiniteSystems
variable {m : Type*} [Fintype m]
/-- Two-link per-slot joint power and scheduling objective summed over all control systems. -/
@[expose]
noncomputable def p43Obj (Qβu Qβd QPu QPd QCu QCd QC βu βd Phatu Phatd αu αd mu md mc : m → ℝ) :
    ℝ := ∑ i, (Qβu i * βu i + Qβd i * βd i + QPu i * Phatu i + QPd i * Phatd i -
      QCu i * (αu i - clampUnit (mu i)) - QCd i * (αd i - clampUnit (md i)) -
      QC i * (αu i * αd i - clampUnit (mc i)))
/-- Pathwise one-step drift-plus-penalty bound for `twoLinkQueueLyapunov` into `p43Obj`. -/
theorem twoLinkDriftPlusPenalty_le (V ωβu ωPu ωβd ωPd BmaxU BmaxD PmaxU PmaxD : ℝ)
    {Qβu Qβd QPu QPd QCu QCd QC γβu βu γβd βd γPu Phatu γPd Phatd αu αd mu md mc : m → ℝ}
    (hQβu : ∀ i, 0 ≤ Qβu i) (hQβd : ∀ i, 0 ≤ Qβd i) (hQPu : ∀ i, 0 ≤ QPu i)
    (hQPd : ∀ i, 0 ≤ QPd i) (hQCu : ∀ i, 0 ≤ QCu i) (hQCd : ∀ i, 0 ≤ QCd i) (hQC : ∀ i, 0 ≤ QC i)
    (hγβu : ∀ i, 1 ≤ γβu i ∧ γβu i ≤ BmaxU) (hβu : ∀ i, 0 ≤ βu i ∧ βu i ≤ BmaxU)
    (hγβd : ∀ i, 1 ≤ γβd i ∧ γβd i ≤ BmaxD) (hβd : ∀ i, 0 ≤ βd i ∧ βd i ≤ BmaxD)
    (hγPu : ∀ i, 0 ≤ γPu i ∧ γPu i ≤ PmaxU) (hPhatu : ∀ i, 0 ≤ Phatu i ∧ Phatu i ≤ PmaxU)
    (hγPd : ∀ i, 0 ≤ γPd i ∧ γPd i ≤ PmaxD) (hPhatd : ∀ i, 0 ≤ Phatd i ∧ Phatd i ≤ PmaxD)
    (hαu : ∀ i, 0 ≤ αu i ∧ αu i ≤ 1) (hαd : ∀ i, 0 ≤ αd i ∧ αd i ≤ 1) :
    twoLinkQueueLyapunov (fun i ↦ aoiQueueStep (Qβu i) (γβu i) (βu i))
      (fun i ↦ aoiQueueStep (Qβd i) (γβd i) (βd i))
      (fun i ↦ powerQueueStep (QPu i) (γPu i) (Phatu i))
      (fun i ↦ powerQueueStep (QPd i) (γPd i) (Phatd i))
      (fun i ↦ linkStabilityQueueStep (QCu i) (αu i) (mu i))
      (fun i ↦ linkStabilityQueueStep (QCd i) (αd i) (md i))
      (fun i ↦ coupledStabilityQueueStep (QC i) (αu i) (αd i) (mc i)) -
      twoLinkQueueLyapunov Qβu Qβd QPu QPd QCu QCd QC +
      V * (linkCommCost ωβu ωPu γβu γPu + linkCommCost ωβd ωPd γβd γPd) ≤
      twoLinkDriftBoundConst (Fintype.card m) BmaxU BmaxD PmaxU PmaxD +
        (∑ i, (auxSubproblemObj V ωβu (Qβu i) (γβu i) + auxSubproblemObj V ωβd (Qβd i) (γβd i) +
          auxSubproblemObj V ωPu (QPu i) (γPu i) + auxSubproblemObj V ωPd (QPd i) (γPd i))) +
        p43Obj Qβu Qβd QPu QPd QCu QCd QC βu βd Phatu Phatd αu αd mu md mc := by
  rw [show twoLinkDriftBoundConst (Fintype.card m) BmaxU BmaxD PmaxU PmaxD = ∑ _i : m,
      (BmaxU ^ 2 + BmaxD ^ 2 + PmaxU ^ 2 + PmaxD ^ 2 + 3) by
    simp [twoLinkDriftBoundConst_def, sum_const, card_univ, nsmul_eq_mul]; ring]
  simp only [twoLinkQueueLyapunov, linkCommCost_def, auxSubproblemObj, p43Obj, mul_add, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib, aoiQueueStep, powerQueueStep, linkStabilityQueueStep,
    coupledStabilityQueueStep]; refine sum_le_sum fun i _ ↦ ?_
  let hd := @half_virtualQueueStep_drift_le; linarith [hd (hQβu i) (by linarith [(hγβu i).1])
      (hγβu i).2 (hβu i).1 (hβu i).2, hd (hQβd i) (by linarith [(hγβd i).1]) (hγβd i).2 (hβd i).1
      (hβd i).2, hd (hQPu i) (hγPu i).1 (hγPu i).2 (hPhatu i).1 (hPhatu i).2, hd (hQPd i)
      (hγPd i).1 (hγPd i).2 (hPhatd i).1 (hPhatd i).2, hd (hQCu i) (hαu i).1 (hαu i).2
      (clampUnit_nonneg (mu i)) (clampUnit_le_one (mu i)), hd (hQCd i) (hαd i).1 (hαd i).2
      (clampUnit_nonneg (md i)) (clampUnit_le_one (md i)), hd (hQC i) (mul_nonneg (hαu i).1
      (hαd i).1) (by nlinarith [(hαu i).1, (hαu i).2, (hαd i).1, (hαd i).2])
      (clampUnit_nonneg (mc i)) (clampUnit_le_one (mc i))]
/-- Channel-coupled evaluation of `p43Obj` at $(\alpha^u, \alpha^d, P^u, P^d)$. -/
@[expose]
noncomputable def p43JointObj {d p : Type*} [Fintype d] [Fintype p]
    (Qβu Qβd QPu QPd QCu QCd QC βuPrev βdPrev mu md mc : m → ℝ)
    (Hu : m → Matrix d d ℝ) (Hd : m → Matrix p p ℝ) (N₀ snrThU snrThD : ℝ)
    (αu αd Pu Pd : m → ℝ) : ℝ :=
  p43Obj Qβu Qβd QPu QPd QCu QCd QC
    (fun i ↦ aoiStep (txIndicator (αu i) (channelSNR (Pu i) (Hu i) N₀) snrThU) (βuPrev i))
    (fun i ↦ aoiStep (txIndicator (αd i) (channelSNR (Pd i) (Hd i) N₀) snrThD) (βdPrev i))
    (fun i ↦ scheduledPower (αu i) (Pu i)) (fun i ↦ scheduledPower (αd i) (Pd i)) αu αd mu md mc
/-- Decomposed power-allocation objective in terms of $\mathcal{Q}^{S_1}, \mathcal{Q}^{C_1}$. -/
@[expose]
def p44Obj (qS1v qC1v ql1v QPu QPd QC αu αd Pu Pd : m → ℝ) : ℝ :=
  ∑ i, (αu i * (qS1v i + QPu i * Pu i) + αd i * (qC1v i + QPd i * Pd i) -
    αu i * αd i * QC i + ql1v i)
/-- Scheduling assignment objective with weights $\mathbb{Q}^1, \mathbb{Q}^2, \mathbb{Q}^3$. -/
@[expose]
def p45Obj (Q1 Q2 Q3 ql1v αu αd : m → ℝ) : ℝ :=
  ∑ i, (αu i * Q1 i + αd i * Q2 i + αu i * αd i * Q3 i + ql1v i)
/-- Identity relating `p45Obj` to `p44Obj` under `qWeight1`, `qWeight2`, and `qWeight3`. -/
theorem p45Obj_eq_p44Obj (qS1v qC1v ql1v QPu QPd QC αu αd Pu Pd : m → ℝ) :
    p45Obj (fun i ↦ qWeight1 (qS1v i) (QPu i) (Pu i)) (fun i ↦ qWeight2 (qC1v i) (QPd i) (Pd i))
        (fun i ↦ qWeight3 (QC i)) ql1v αu αd = p44Obj qS1v qC1v ql1v QPu QPd QC αu αd Pu Pd := by
  simp only [p45Obj, p44Obj, qWeight1, qWeight2, qWeight3]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private def IsFeasPair (Q1 Q2 Q3 ql1v : m → ℝ) (c : (m → ℝ) × (m → ℝ)) (v : ℝ) : Prop :=
  IsBinarySchedule c.1 ∧ IsAtMostOneScheduled c.1 ∧ IsBinarySchedule c.2 ∧
    IsAtMostOneScheduled c.2 ∧ p45Obj Q1 Q2 Q3 ql1v c.1 c.2 = v + ∑ i, ql1v i
private lemma isFeasPair_ite {Q1 Q2 Q3 ql1v : m → ℝ} {a b : (m → ℝ) × (m → ℝ)} {va vb : ℝ}
    (ha : IsFeasPair Q1 Q2 Q3 ql1v a va) (hb : IsFeasPair Q1 Q2 Q3 ql1v b vb) :
    IsFeasPair Q1 Q2 Q3 ql1v (if va ≤ vb then a else b) (min va vb) := by
  split_ifs with h; exacts [(min_eq_left h).symm ▸ ha, (min_eq_right (le_of_not_ge h)).symm ▸ hb]
/-- Algebraic equivalence between `p43JointObj` and `p44Obj` on SNR-reliable binary schedules. -/
theorem p43Obj_eq_p44Obj {d p : Type*} [Fintype d] [Fintype p]
    {Qβu Qβd QPu QPd QCu QCd QC βuPrev βdPrev mu md mc αu αd Pu Pd : m → ℝ}
    {Hu : m → Matrix d d ℝ} {Hd : m → Matrix p p ℝ} {N₀ snrThU snrThD : ℝ}
    (hbinU : IsBinarySchedule αu) (hbinD : IsBinarySchedule αd)
    (hsnrU : ∀ i, snrThU ≤ channelSNR (Pu i) (Hu i) N₀)
    (hsnrD : ∀ i, snrThD ≤ channelSNR (Pd i) (Hd i) N₀) :
    p43JointObj Qβu Qβd QPu QPd QCu QCd QC βuPrev βdPrev mu md mc Hu Hd N₀ snrThU snrThD αu αd
        Pu Pd = p44Obj (fun i ↦ qS1 (Qβu i) (βuPrev i) (QCu i))
        (fun i ↦ qC1 (Qβd i) (βdPrev i) (QCd i)) (fun i ↦ ql1 (Qβu i) (Qβd i) (QCu i) (QCd i)
          (QC i) (βuPrev i) (βdPrev i) (mu i) (md i) (mc i)) QPu QPd QC αu αd Pu Pd := by
  simp only [p43JointObj, p43Obj, p44Obj]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [txIndicator_channelSNR_eq_of_ge (αu i) (Pu i) (Hu i) (hsnrU i),
    txIndicator_channelSNR_eq_of_ge (αd i) (Pd i) (Hd i) (hsnrD i),
    aoiStep_eq_one_add_sub_mul (hbinU i) (βuPrev i),
    aoiStep_eq_one_add_sub_mul (hbinD i) (βdPrev i)]
  simp only [scheduledPower_apply, qS1, qC1, ql1]; ring
/-- Uniform global optimality of `optimalTxPower` for `p44Obj` on nonnegative schedules. -/
theorem p44Obj_optimalTxPower_le {d p : Type*} [Fintype d] [Fintype p]
    (qS1v qC1v ql1v QPu QPd QC : m → ℝ) {αu αd Pu Pd : m → ℝ}
    {Hu : m → Matrix d d ℝ} {Hd : m → Matrix p p ℝ} {snrThU snrThD N₀ PmaxU PmaxD : ℝ}
    (hαu : ∀ i, 0 ≤ αu i) (hαd : ∀ i, 0 ≤ αd i)
    (hPu_lo : ∀ i, snrThU * N₀ / ‖Hu i‖ ^ 2 ≤ Pu i) (hPu_hi : ∀ i, Pu i ≤ PmaxU)
    (hPd_lo : ∀ i, snrThD * N₀ / ‖Hd i‖ ^ 2 ≤ Pd i) (hPd_hi : ∀ i, Pd i ≤ PmaxD) :
    p44Obj qS1v qC1v ql1v QPu QPd QC αu αd
        (fun i ↦ optimalTxPower (QPu i) snrThU N₀ (Hu i) PmaxU)
        (fun i ↦ optimalTxPower (QPd i) snrThD N₀ (Hd i) PmaxD) ≤
      p44Obj qS1v qC1v ql1v QPu QPd QC αu αd Pu Pd := by
  simp only [p44Obj]; refine Finset.sum_le_sum fun i _ ↦ ?_
  linarith [mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_optimalTxPower_le (QPu i) (hPu_lo i) (hPu_hi i)) (qS1v i)) (hαu i),
    mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_optimalTxPower_le (QPd i) (hPd_lo i) (hPd_hi i)) (qC1v i)) (hαd i)]
end FiniteSystems
/-- Canonical minimizer of a real weight vector over a nonempty finite index type. -/
@[expose]
noncomputable def argminIndex {m : Type*} [Fintype m] [Nonempty m] (f : m → ℝ) : m :=
  (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose
/-- Optimality property `f (argminIndex f) ≤ f i` for every index `i : m`. -/
theorem argminIndex_le {m : Type*} [Fintype m] [Nonempty m] (f : m → ℝ) (i : m) :
    f (argminIndex f) ≤ f i :=
  (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)
section DecidableSystems
variable {m : Type*} [Fintype m] [DecidableEq m]
private lemma unitSchedule_props (j : m) :
    IsBinarySchedule (0 : m → ℝ) ∧ IsAtMostOneScheduled (0 : m → ℝ) ∧
      IsBinarySchedule (unitSchedule j) ∧ ∑ i, unitSchedule j i = 1 ∧
      IsAtMostOneScheduled (unitSchedule j) :=
  ⟨fun _ ↦ Or.inl rfl, by simp,
    fun _ ↦ by unfold unitSchedule; split_ifs <;> simp,
    by simp [unitSchedule], by simp [unitSchedule]⟩
private lemma eq_zero_or_eq_unitSchedule {α : m → ℝ} (hbin : IsBinarySchedule α)
    (hsum : IsAtMostOneScheduled α) : α = 0 ∨ ∃ j : m, α = unitSchedule j := by
  have hnn : ∀ i, 0 ≤ α i := fun i ↦ by rcases hbin i with h | h <;> linarith
  by_cases hex : ∃ j, α j = 1
  · rcases hex with ⟨j, hj⟩; refine Or.inr ⟨j, funext fun i ↦ ?_⟩; unfold unitSchedule
    split_ifs with hij
    · exact hij ▸ hj
    · refine (hbin i).resolve_right fun hi1 ↦ ?_
      have hpair := Finset.sum_le_univ_sum_of_nonneg (s := ({i, j} : Finset m)) hnn
      rw [Finset.sum_pair hij, hi1, hj] at hpair; linarith [isAtMostOneScheduled_iff.mp hsum]
  · exact Or.inl (funext fun i ↦ (hbin i).resolve_right fun hi1 ↦ hex ⟨i, hi1⟩)
private lemma eq_unitSchedule_of_sum_eq_one {α : m → ℝ} (hbin : IsBinarySchedule α)
    (hsum : ∑ i, α i = 1) : ∃ j : m, α = unitSchedule j :=
  (eq_zero_or_eq_unitSchedule hbin (isAtMostOneScheduled_iff.mpr hsum.le)).resolve_left
    fun h0 ↦ by simp [h0] at hsum
private lemma p45Obj_eval (Q1 Q2 Q3 ql1v : m → ℝ) :
    p45Obj Q1 Q2 Q3 ql1v 0 0 = ∑ i, ql1v i ∧
      (∀ j, p45Obj Q1 Q2 Q3 ql1v (unitSchedule j) 0 = Q1 j + ∑ i, ql1v i) ∧
      (∀ j, p45Obj Q1 Q2 Q3 ql1v 0 (unitSchedule j) = Q2 j + ∑ i, ql1v i) ∧
      (∀ j₁ j₂, p45Obj Q1 Q2 Q3 ql1v (unitSchedule j₁) (unitSchedule j₂) =
        Q1 j₁ + Q2 j₂ + (if j₁ = j₂ then Q3 j₁ else 0) + ∑ i, ql1v i) := by
  refine ⟨by simp [p45Obj], fun j ↦ by simp [p45Obj, Finset.sum_add_distrib, unitSchedule],
    fun j ↦ by simp [p45Obj, Finset.sum_add_distrib, unitSchedule], fun j₁ j₂ ↦ ?_⟩
  by_cases h12 : j₁ = j₂
  · subst h12; simp [p45Obj, Finset.sum_add_distrib, unitSchedule, add_assoc]
  · simp [p45Obj, Finset.sum_add_distrib, unitSchedule, h12, Ne.symm h12, add_assoc]
end DecidableSystems
section ActiveAndExactScheduling
variable {m : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
/-- Active UL-DL schedule selection comparing decoupled minimizers $(j_1, j_2)$ against the
coupled minimizer $j_3$ of $\mathbb{Q}^1 + \mathbb{Q}^2 + \mathbb{Q}^3$. -/
@[expose]
noncomputable def paperActiveSchedule (Q1 Q2 Q3 : m → ℝ) : (m → ℝ) × (m → ℝ) :=
  let j₁ := argminIndex Q1; let j₂ := argminIndex Q2
  let j₃ := argminIndex (fun i ↦ Q1 i + Q2 i + Q3 i)
  if Q1 j₁ + Q2 j₂ < Q1 j₃ + Q2 j₃ + Q3 j₃ then (unitSchedule j₁, unitSchedule j₂)
  else (unitSchedule j₃, unitSchedule j₃)
/-- Definitional formula for `paperActiveSchedule`. -/
theorem paperActiveSchedule_def (Q1 Q2 Q3 : m → ℝ) :
    paperActiveSchedule Q1 Q2 Q3 =
      let j₁ := argminIndex Q1; let j₂ := argminIndex Q2
      let j₃ := argminIndex (fun i ↦ Q1 i + Q2 i + Q3 i)
      if Q1 j₁ + Q2 j₂ < Q1 j₃ + Q2 j₃ + Q3 j₃ then (unitSchedule j₁, unitSchedule j₂)
      else (unitSchedule j₃, unitSchedule j₃) := rfl
private lemma paperActiveSchedule_val (Q1 Q2 : m → ℝ) {Q3 : m → ℝ} (ql1v : m → ℝ)
    (hQ3 : ∀ i, Q3 i ≤ 0) :
    let j₁ := argminIndex Q1; let j₂ := argminIndex Q2
    let j₃ := argminIndex (fun i ↦ Q1 i + Q2 i + Q3 i); let act := paperActiveSchedule Q1 Q2 Q3
    (Q1 j₁ + Q2 j₂ < Q1 j₃ + Q2 j₃ + Q3 j₃ → j₁ ≠ j₂) ∧
    IsBinarySchedule act.1 ∧ IsBinarySchedule act.2 ∧ ∑ i, act.1 i = 1 ∧ ∑ i, act.2 i = 1 ∧
    p45Obj Q1 Q2 Q3 ql1v act.1 act.2 =
      min (Q1 j₁ + Q2 j₂) (Q1 j₃ + Q2 j₃ + Q3 j₃) + ∑ i, ql1v i ∧
    ∀ i₁ i₂, p45Obj Q1 Q2 Q3 ql1v act.1 act.2 ≤
      p45Obj Q1 Q2 Q3 ql1v (unitSchedule i₁) (unitSchedule i₂) := by
  intro j₁ j₂ j₃ act
  have hne : Q1 j₁ + Q2 j₂ < Q1 j₃ + Q2 j₃ + Q3 j₃ → j₁ ≠ j₂ := fun hlt heq ↦ by
    linarith [argminIndex_le (fun i ↦ Q1 i + Q2 i + Q3 i) j₁, hQ3 j₁, congrArg Q2 heq]
  have hval : p45Obj Q1 Q2 Q3 ql1v act.1 act.2 =
      min (Q1 j₁ + Q2 j₂) (Q1 j₃ + Q2 j₃ + Q3 j₃) + ∑ i, ql1v i := by
    dsimp only [act, paperActiveSchedule]; split_ifs with hlt
    · have h12 : argminIndex Q1 ≠ argminIndex Q2 := hne hlt
      rw [(p45Obj_eval Q1 Q2 Q3 ql1v).2.2.2, min_eq_left hlt.le]; simp [h12]
    · rw [(p45Obj_eval Q1 Q2 Q3 ql1v).2.2.2, min_eq_right (le_of_not_gt hlt)]; simp
  have hf : IsBinarySchedule act.1 ∧ IsBinarySchedule act.2 ∧
      ∑ i, act.1 i = 1 ∧ ∑ i, act.2 i = 1 := by
    dsimp only [act, paperActiveSchedule]; split_ifs <;>
      exact ⟨(unitSchedule_props _).2.2.1, (unitSchedule_props _).2.2.1,
        (unitSchedule_props _).2.2.2.1, (unitSchedule_props _).2.2.2.1⟩
  refine ⟨hne, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hval, fun i₁ i₂ ↦ ?_⟩
  rw [hval, (p45Obj_eval Q1 Q2 Q3 ql1v).2.2.2 i₁ i₂]; split_ifs with heq
  · subst heq; linarith [argminIndex_le (fun i ↦ Q1 i + Q2 i + Q3 i) i₁,
      min_le_right (Q1 j₁ + Q2 j₂) (Q1 j₃ + Q2 j₃ + Q3 j₃)]
  · linarith [argminIndex_le Q1 i₁, argminIndex_le Q2 i₂,
      min_le_left (Q1 j₁ + Q2 j₂) (Q1 j₃ + Q2 j₃ + Q3 j₃)]
/-- Optimality of `paperActiveSchedule` when $\mathbb{Q}^3_i \le 0$: distinctness $j_1 \ne j_2$ in
the decoupled branch, optimality over active schedules, and global optimality when
$\mathbb{Q}^1_{j_1}, \mathbb{Q}^2_{j_2} \le 0$. -/
theorem p45Obj_paperActiveSchedule_le (Q1 Q2 : m → ℝ) {Q3 : m → ℝ} (ql1v : m → ℝ)
    (hQ3 : ∀ i, Q3 i ≤ 0) :
    let j₁ := argminIndex Q1; let j₂ := argminIndex Q2
    let j₃ := argminIndex (fun i ↦ Q1 i + Q2 i + Q3 i); let act := paperActiveSchedule Q1 Q2 Q3
    (Q1 j₁ + Q2 j₂ < Q1 j₃ + Q2 j₃ + Q3 j₃ → j₁ ≠ j₂) ∧
    IsBinarySchedule act.1 ∧ IsBinarySchedule act.2 ∧ ∑ i, act.1 i = 1 ∧ ∑ i, act.2 i = 1 ∧
    (∀ αu αd, IsBinarySchedule αu → IsBinarySchedule αd → ∑ i, αu i = 1 → ∑ i, αd i = 1 →
      p45Obj Q1 Q2 Q3 ql1v act.1 act.2 ≤ p45Obj Q1 Q2 Q3 ql1v αu αd) ∧
    (Q1 j₁ ≤ 0 → Q2 j₂ ≤ 0 → ∀ αu αd, IsBinarySchedule αu → IsAtMostOneScheduled αu →
      IsBinarySchedule αd → IsAtMostOneScheduled αd →
      p45Obj Q1 Q2 Q3 ql1v act.1 act.2 ≤ p45Obj Q1 Q2 Q3 ql1v αu αd) := by
  intro j₁ j₂ j₃ act; obtain ⟨hne, hbu0, hbd0, hsu0, hsd0, hval, hact_opt⟩ :=
    paperActiveSchedule_val Q1 Q2 ql1v hQ3
  refine ⟨hne, hbu0, hbd0, hsu0, hsd0, fun αu αd hbu hbd hsu hsd ↦ ?_,
    fun hQ1 hQ2 αu αd hbu hsu hbd hsd ↦ ?_⟩
  · rcases eq_unitSchedule_of_sum_eq_one hbu hsu with ⟨i₁, rfl⟩
    rcases eq_unitSchedule_of_sum_eq_one hbd hsd with ⟨i₂, rfl⟩; exact hact_opt i₁ i₂
  · have hm := min_le_left (Q1 j₁ + Q2 j₂) (Q1 j₃ + Q2 j₃ + Q3 j₃)
    rcases eq_zero_or_eq_unitSchedule hbu hsu with rfl | ⟨i₁, rfl⟩ <;>
      rcases eq_zero_or_eq_unitSchedule hbd hsd with rfl | ⟨i₂, rfl⟩
    · rw [hval, (p45Obj_eval Q1 Q2 Q3 ql1v).1]; linarith
    · rw [hval, (p45Obj_eval Q1 Q2 Q3 ql1v).2.2.1 i₂]; linarith [argminIndex_le Q2 i₂]
    · rw [hval, (p45Obj_eval Q1 Q2 Q3 ql1v).2.1 i₁]; linarith [argminIndex_le Q1 i₁]
    · exact hact_opt i₁ i₂
/-- Exact unconditional $O(M)$ 5-regime global schedule solver comparing `paperActiveSchedule`
against UL-only, DL-only, and all-idle schedules. -/
@[expose]
noncomputable def exactOptimalSchedule (Q1 Q2 Q3 : m → ℝ) : (m → ℝ) × (m → ℝ) :=
  let j₁ := argminIndex Q1; let j₂ := argminIndex Q2
  let j₃ := argminIndex (fun i ↦ Q1 i + Q2 i + Q3 i)
  let vA := min (Q1 j₁ + Q2 j₂) (Q1 j₃ + Q2 j₃ + Q3 j₃); let v₁ := min (Q1 j₁) 0
  let c₁ := if Q1 j₁ ≤ 0 then (unitSchedule j₁, (0 : m → ℝ)) else (0, 0)
  let v₂ := min (Q2 j₂) v₁; let c₂ := if Q2 j₂ ≤ v₁ then ((0 : m → ℝ), unitSchedule j₂) else c₁
  if vA ≤ v₂ then paperActiveSchedule Q1 Q2 Q3 else c₂
/-- Definitional formula for `exactOptimalSchedule`. -/
theorem exactOptimalSchedule_def (Q1 Q2 Q3 : m → ℝ) :
    exactOptimalSchedule Q1 Q2 Q3 =
      let j₁ := argminIndex Q1; let j₂ := argminIndex Q2
      let j₃ := argminIndex (fun i ↦ Q1 i + Q2 i + Q3 i)
      let vA := min (Q1 j₁ + Q2 j₂) (Q1 j₃ + Q2 j₃ + Q3 j₃); let v₁ := min (Q1 j₁) 0
      let c₁ := if Q1 j₁ ≤ 0 then (unitSchedule j₁, (0 : m → ℝ)) else (0, 0)
      let v₂ := min (Q2 j₂) v₁; let c₂ := if Q2 j₂ ≤ v₁ then ((0 : m → ℝ), unitSchedule j₂) else c₁
      if vA ≤ v₂ then paperActiveSchedule Q1 Q2 Q3 else c₂ := rfl
/-- Global optimality of `exactOptimalSchedule` for `p45Obj` when $\mathbb{Q}^3_i \le 0$. -/
theorem p45Obj_exactOptimalSchedule_le (Q1 Q2 : m → ℝ) {Q3 : m → ℝ} (ql1v : m → ℝ)
    (hQ3 : ∀ i, Q3 i ≤ 0) :
    let opt := exactOptimalSchedule Q1 Q2 Q3
    IsBinarySchedule opt.1 ∧ IsAtMostOneScheduled opt.1 ∧ IsBinarySchedule opt.2 ∧
      IsAtMostOneScheduled opt.2 ∧ ∀ αu αd, IsBinarySchedule αu → IsAtMostOneScheduled αu →
      IsBinarySchedule αd → IsAtMostOneScheduled αd →
      p45Obj Q1 Q2 Q3 ql1v opt.1 opt.2 ≤ p45Obj Q1 Q2 Q3 ql1v αu αd := by
  intro opt; set j₁ := argminIndex Q1; set j₂ := argminIndex Q2
  set j₃ := argminIndex (fun i ↦ Q1 i + Q2 i + Q3 i)
  set vA := min (Q1 j₁ + Q2 j₂) (Q1 j₃ + Q2 j₃ + Q3 j₃)
  set vOpt := min vA (min (Q2 j₂) (min (Q1 j₁) 0))
  obtain ⟨_, hbuA, hbdA, hsuA, hsdA, hvalA, hact_opt⟩ := paperActiveSchedule_val Q1 Q2 ql1v hQ3
  have hev := p45Obj_eval Q1 Q2 Q3 ql1v; have hu := unitSchedule_props j₁
  have hd := unitSchedule_props j₂
  have hopt : IsFeasPair Q1 Q2 Q3 ql1v opt vOpt :=
    isFeasPair_ite ⟨hbuA, isAtMostOneScheduled_iff.mpr hsuA.le, hbdA,
      isAtMostOneScheduled_iff.mpr hsdA.le, hvalA⟩
      (isFeasPair_ite ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.2, hev.2.2.1 j₂⟩
        (isFeasPair_ite ⟨hu.2.2.1, hu.2.2.2.2, hu.1, hu.2.1, hev.2.1 j₁⟩
          ⟨hu.1, hu.2.1, hu.1, hu.2.1, by rw [hev.1, zero_add]⟩))
  refine ⟨hopt.1, hopt.2.1, hopt.2.2.1, hopt.2.2.2.1, fun αu αd hbu hsu hbd hsd ↦ ?_⟩
  rw [hopt.2.2.2.2]; have hr : vOpt ≤ min (Q2 j₂) (min (Q1 j₁) 0) := min_le_right _ _
  have hrr : min (Q2 j₂) (min (Q1 j₁) 0) ≤ min (Q1 j₁) 0 := min_le_right _ _
  have hv0 := hr.trans (hrr.trans (min_le_right _ _))
  have hv1 := hr.trans (hrr.trans (min_le_left _ _))
  have hv2 := hr.trans (min_le_left _ _); have hvA : vOpt ≤ vA := min_le_left _ _
  rcases eq_zero_or_eq_unitSchedule hbu hsu with rfl | ⟨i₁, rfl⟩ <;>
    rcases eq_zero_or_eq_unitSchedule hbd hsd with rfl | ⟨i₂, rfl⟩
  · rw [hev.1]; linarith
  · rw [hev.2.2.1 i₂]; linarith [argminIndex_le Q2 i₂]
  · rw [hev.2.1 i₁]; linarith [argminIndex_le Q1 i₁]
  · linarith [hvalA, hact_opt i₁ i₂]
/-- Exact joint global optimality of `(exactOptimalSchedule, optimalTxPower)` for `p43JointObj`
over all feasible schedules and SNR-reliable transmit powers whenever $Q^C_i \ge 0$. -/
theorem p43Obj_joint_global_min {d p : Type*} [Fintype d] [Fintype p]
    {Qβu Qβd QPu QPd QCu QCd QC βuPrev βdPrev mu md mc : m → ℝ}
    {Hu : m → Matrix d d ℝ} {Hd : m → Matrix p p ℝ} {snrThU snrThD N₀ PmaxU PmaxD : ℝ}
    (hsnrU0 : 0 ≤ snrThU) (hsnrD0 : 0 ≤ snrThD) (hN₀ : 0 < N₀)
    (hHu : ∀ i, 0 < ‖Hu i‖ ^ 2) (hHd : ∀ i, 0 < ‖Hd i‖ ^ 2)
    (hfeasU : ∀ i, snrThU * N₀ / ‖Hu i‖ ^ 2 ≤ PmaxU)
    (hfeasD : ∀ i, snrThD * N₀ / ‖Hd i‖ ^ 2 ≤ PmaxD) (hQC : ∀ i, 0 ≤ QC i) :
    let PuStar := fun i ↦ optimalTxPower (QPu i) snrThU N₀ (Hu i) PmaxU
    let PdStar := fun i ↦ optimalTxPower (QPd i) snrThD N₀ (Hd i) PmaxD
    let Q1Star := fun i ↦ qWeight1 (qS1 (Qβu i) (βuPrev i) (QCu i)) (QPu i) (PuStar i)
    let Q2Star := fun i ↦ qWeight2 (qC1 (Qβd i) (βdPrev i) (QCd i)) (QPd i) (PdStar i)
    let αStar := exactOptimalSchedule Q1Star Q2Star (fun i ↦ qWeight3 (QC i))
    IsBinarySchedule αStar.1 ∧ IsAtMostOneScheduled αStar.1 ∧ IsBinarySchedule αStar.2 ∧
      IsAtMostOneScheduled αStar.2 ∧
      (∀ i, 0 ≤ PuStar i ∧ PuStar i ≤ PmaxU ∧ snrThU ≤ channelSNR (PuStar i) (Hu i) N₀) ∧
      (∀ i, 0 ≤ PdStar i ∧ PdStar i ≤ PmaxD ∧ snrThD ≤ channelSNR (PdStar i) (Hd i) N₀) ∧
      ∀ αu αd Pu Pd : m → ℝ, IsBinarySchedule αu → IsAtMostOneScheduled αu →
        IsBinarySchedule αd → IsAtMostOneScheduled αd →
        (∀ i, Pu i ≤ PmaxU ∧ snrThU ≤ channelSNR (Pu i) (Hu i) N₀) →
        (∀ i, Pd i ≤ PmaxD ∧ snrThD ≤ channelSNR (Pd i) (Hd i) N₀) →
        p43JointObj Qβu Qβd QPu QPd QCu QCd QC βuPrev βdPrev mu md mc Hu Hd N₀ snrThU snrThD
            αStar.1 αStar.2 PuStar PdStar ≤
          p43JointObj Qβu Qβd QPu QPd QCu QCd QC βuPrev βdPrev mu md mc Hu Hd N₀ snrThU snrThD
            αu αd Pu Pd := by
  intro PuStar PdStar Q1Star Q2Star αStar; set ql1v := fun i ↦
    ql1 (Qβu i) (Qβd i) (QCu i) (QCd i) (QC i) (βuPrev i) (βdPrev i) (mu i) (md i) (mc i)
  have hPuF := fun i ↦ optimalTxPower_feasible (QPu i) hsnrU0 hN₀ (hHu i) (hfeasU i)
  have hPdF := fun i ↦ optimalTxPower_feasible (QPd i) hsnrD0 hN₀ (hHd i) (hfeasD i)
  have hsched := p45Obj_exactOptimalSchedule_le Q1Star Q2Star ql1v
    (Q3 := fun i ↦ qWeight3 (QC i)) fun i ↦ by simp [qWeight3, hQC i]
  refine ⟨hsched.1, hsched.2.1, hsched.2.2.1, hsched.2.2.2.1, hPuF, hPdF,
    fun αu αd Pu Pd hbu hsu hbd hsd hPu hPd ↦ ?_⟩
  rw [p43Obj_eq_p44Obj hsched.1 hsched.2.2.1 (fun i ↦ (hPuF i).2.2) (fun i ↦ (hPdF i).2.2),
    p43Obj_eq_p44Obj hbu hbd (fun i ↦ (hPu i).2) (fun i ↦ (hPd i).2), ← p45Obj_eq_p44Obj]
  refine (hsched.2.2.2.2 αu αd hbu hsu hbd hsd).trans ?_; rw [p45Obj_eq_p44Obj]
  exact p44Obj_optimalTxPower_le _ _ _ QPu QPd QC
    (fun i ↦ by rcases hbu i with h | h <;> linarith)
    (fun i ↦ by rcases hbd i with h | h <;> linarith)
    (fun i ↦ (snrTh_le_channelSNR_iff hN₀ (hHu i)).mp (hPu i).2) (fun i ↦ (hPu i).1)
    (fun i ↦ (snrTh_le_channelSNR_iff hN₀ (hHd i)).mp (hPd i).2) (fun i ↦ (hPd i).1)
end ActiveAndExactScheduling
/-- Positive-weight scheduling instance on `Fin 2` with strictly positive queues
($\mathbb{Q}^1_i = \mathbb{Q}^2_i = 8 > 0, \mathbb{Q}^3_i = -1 < 0$) where the feasible all-idle
schedule $(0, 0)$ achieves strictly smaller `p45Obj` than every active binary schedule. -/
theorem p45_positive_weight_idle_counterexample :
    let Q1 : Fin 2 → ℝ := fun _ ↦ qWeight1 (qS1 1 1 1) 10 1
    let Q2 : Fin 2 → ℝ := fun _ ↦ qWeight2 (qC1 1 1 1) 10 1
    let Q3 : Fin 2 → ℝ := fun _ ↦ qWeight3 1
    let ql1v : Fin 2 → ℝ := fun _ ↦ ql1 1 1 1 1 1 1 1 (1 / 2) (1 / 2) (1 / 2)
    IsBinarySchedule (0 : Fin 2 → ℝ) ∧ IsAtMostOneScheduled (0 : Fin 2 → ℝ) ∧
      p45Obj Q1 Q2 Q3 ql1v 0 0 <
        p45Obj Q1 Q2 Q3 ql1v (paperActiveSchedule Q1 Q2 Q3).1 (paperActiveSchedule Q1 Q2 Q3).2 ∧
      ∀ αu αd : Fin 2 → ℝ, IsBinarySchedule αu → IsBinarySchedule αd → ∑ i, αu i = 1 →
        ∑ i, αd i = 1 → p45Obj Q1 Q2 Q3 ql1v 0 0 < p45Obj Q1 Q2 Q3 ql1v αu αd := by
  intro Q1 Q2 Q3 ql1v
  have hall : ∀ αu αd : Fin 2 → ℝ, IsBinarySchedule αu → IsBinarySchedule αd → ∑ i, αu i = 1 →
      ∑ i, αd i = 1 → p45Obj Q1 Q2 Q3 ql1v 0 0 < p45Obj Q1 Q2 Q3 ql1v αu αd := by
    intro αu αd hbu hbd hsu hsd; rcases eq_unitSchedule_of_sum_eq_one hbu hsu with ⟨i₁, rfl⟩
    rcases eq_unitSchedule_of_sum_eq_one hbd hsd with ⟨i₂, rfl⟩
    rw [(p45Obj_eval Q1 Q2 Q3 ql1v).1, (p45Obj_eval Q1 Q2 Q3 ql1v).2.2.2 i₁ i₂]
    by_cases h12 : i₁ = i₂ <;> simp [h12, Q1, Q2, Q3, qWeight1, qWeight2, qWeight3, qS1, qC1] <;>
      norm_num
  have hact := p45Obj_paperActiveSchedule_le Q1 Q2 (Q3 := Q3) ql1v
    fun _ ↦ by norm_num [Q3, qWeight3]
  exact ⟨(unitSchedule_props (0 : Fin 2)).1, (unitSchedule_props (0 : Fin 2)).2.1,
    hall _ _ hact.2.1 hact.2.2.1 hact.2.2.2.1 hact.2.2.2.2.1, hall⟩
end PowerAndScheduling

end Papers.arxiv_2101_11647
