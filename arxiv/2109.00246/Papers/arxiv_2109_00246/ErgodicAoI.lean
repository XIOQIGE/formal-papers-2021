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
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Recurrence

import TauCeti.Probability.Kernel.Invariance

/-!
# Harris Ergodicity and Almost-Sure Sample-Path AoI Convergence for `Ber/G/1/1` Queues

This module establishes the ergodic and sample-path convergence bridge connecting Section II
(Definition 1, Equation (1), empirical AoI frequencies, and limiting time-average AoI) to Section
III (`Ber/G/1/1` and `Ber/Geo/1/1` discrete-time processes) of Jixiang Zhang and Yinfei Xu,
*On Age of Information for Discrete Time Status Updating System With Ber/G/1/1 Queues*
(`arXiv:2109.00246v1`).

## Main declarations

- `baseReachableState`, `trueBerG11ReachableKernel_invariant`,
  `trueBerG11ReachableKernel_reaches_base`, `trueBerG11ReachableKernel_base_reaches`,
  `instIsIrreducible_trueBerG11ReachableKernel`, `trueBerG11ReachableKernel_isPositiveRecurrent`,
  `trueBerG11ReachableKernel_isRecurrent`, `trueBerG11ReachableKernel_isHarrisRecurrent`,
  `trueBerG11ReachableProcessLaw_ergodic`: irreducibility, positive recurrence, Harris recurrence,
  and shift ergodicity of the physical $\mathrm{Ber/G/1/1}$ Markov chain on `ReachableAgeState q`.
- `ae_hasAsymptoticAoIDistribution_trueBerG11`, `integrable_aoi_trueBerG11ReachableStationary`,
  `integral_aoi_trueBerG11ReachableStationary`, `ae_hasLimitingTimeAverageAoI_trueBerG11`,
  `ae_limitingTimeAverageAoI_eq_trueBerG11`: almost-sure empirical AoI frequency convergence and
  almost-sure limiting time-average AoI convergence to `stationaryMeanAoI (trueBerG11AoIPMF p q)`
  from any initial probability distribution.
- `berGeo11ReachableKernel_isHarrisRecurrent`, `ae_hasAsymptoticAoIDistribution_berGeo11`,
  `ae_hasLimitingTimeAverageAoI_berGeo11_of_le_one`, `ae_hasLimitingTimeAverageAoI_berGeo11`,
  `ae_limitingTimeAverageAoI_eq_berGeo11`, `ae_hasLimitingTimeAverageAoI_berGeo11_at_one`,
  `ae_hasLimitingTimeAverageAoI_berGeo11_ageState`: specialization to $\mathrm{Ber/Geo/1/1}$
  (Corollary 3 = Definition 1 sample-path convergence for every initial law, including $\gamma =
  1$).
-/

public section

namespace Papers.arxiv_2109_00246

open Filter Topology BigOperators
open scoped ProbabilityTheory

/-! ## Part 1: Irreducibility, Harris Recurrence, and Shift Ergodicity of `Ber/G/1/1` -/

/-- Canonical base idle state $(1, 0)$ in `ReachableAgeState q`. -/
def baseReachableState (q : ℕ → ℝ) : ReachableAgeState q :=
  ⟨⟨1, 0, Nat.zero_lt_one⟩, Or.inl rfl⟩

theorem baseReachableState_def (q : ℕ → ℝ) :
    baseReachableState q = ⟨⟨1, 0, Nat.zero_lt_one⟩, Or.inl rfl⟩ := by rfl

@[simp, grind =]
theorem baseReachableState_aoi (q : ℕ → ℝ) : (baseReachableState q).state.aoi = 1 := by
  rw [baseReachableState_def]

@[simp, grind =]
theorem baseReachableState_packetAge (q : ℕ → ℝ) :
    (baseReachableState q).state.packetAge = 0 := by
  rw [baseReachableState_def]

private theorem serviceTail_antitone_local {q : ℕ → ℝ} (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k)
    (hq_sum : Summable q) : Antitone (serviceTail q) :=
  antitone_nat_of_succ_le fun m ↦ by
    rw [serviceTail_eq_add hq_sum m]; linarith [hq_nonneg (m + 1) (Nat.le_add_left 1 m)]

private theorem reachable_reaches_of_transition_pos {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {s t : ReachableAgeState q}
    (htr : 0 < trueBerG11Transition p q s.state.aoi s.state.packetAge t.state.aoi t.state.packetAge)
      :
    (trueBerG11ReachableKernel p q hp0 hp1 hq_nonneg hq_sum hq1).Reaches s t := by
  refine ProbabilityTheory.Kernel.reaches_of_pos ?_
  rw [trueBerG11ReachableKernel_def, ProbabilityTheory.Kernel.ofPMF_apply_singleton,
    trueBerG11ReachablePMF_apply]
  exact ENNReal.ofReal_pos.mpr htr

private theorem idle_reaches_base {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {s : ReachableAgeState q} (hs0 : s.state.packetAge = 0) :
    (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1).Reaches s
      (baseReachableState q) := by
  refine reachable_reaches_of_transition_pos (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1 ?_
  rw [hs0, baseReachableState_aoi, baseReachableState_packetAge,
    trueBerG11Transition_idle_one_zero p q s.state.one_le_aoi]
  exact mul_pos hp0 hq1_pos

private theorem reachable_reaches_busy_walk {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) {a b r : ℕ} (hb : 0 < b) (hba : b < a)
    (htail_r : 0 < serviceTail q (b + r)) (s₀ s₁ : ReachableAgeState q)
    (hs₀ : s₀.state = ⟨a, b, hba⟩) (hs₁ : s₁.state = ⟨a + r, b + r, by omega⟩) :
    (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1).Reaches
      s₀ s₁ := by
  have htail_pos : ∀ j : ℕ, j ≤ r → 0 < serviceTail q (b + j) := fun j hjr ↦
    lt_of_lt_of_le htail_r (serviceTail_antitone_local hq_nonneg hq_sum (Nat.add_le_add_left hjr b))
  have hwalk : ∀ j : ℕ, j ≤ r →
      ∃ hr : b + j = 0 ∨ serviceTail q (b + j) ≠ 0,
        (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1).Reaches
          s₀ ⟨⟨a + j, b + j, by omega⟩, hr⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨Or.inr (ne_of_gt (htail_pos 0 (Nat.zero_le r))), ?_⟩
      have heq : (⟨⟨a + 0, b + 0, by omega⟩,
          Or.inr (ne_of_gt (htail_pos 0 (Nat.zero_le r)))⟩ : ReachableAgeState q) = s₀ := by
        apply ReachableAgeState.ext; rw [hs₀]; exact AgeState.ext (Nat.add_zero a) (Nat.add_zero b)
      rw [heq]; exact ProbabilityTheory.Kernel.Reaches.refl s₀
    | succ j ih =>
      intro hjr
      obtain ⟨hrj, hreach_j⟩ := ih (Nat.le_of_succ_le hjr)
      refine ⟨Or.inr (ne_of_gt (htail_pos (j + 1) hjr)), hreach_j.trans ?_⟩
      refine reachable_reaches_of_transition_pos (le_of_lt hp0) (le_of_lt hp1)
        hq_nonneg hq_sum hq1 ?_
      dsimp only
      rw [show a + (j + 1) = (a + j) + 1 by omega, show b + (j + 1) = (b + j) + 1 by omega,
        trueBerG11Transition_succ_succ p q (by omega) (by omega),
        condServiceContProb_def, Nat.add_sub_cancel]
      exact div_pos (htail_pos (j + 1) hjr) (htail_pos j (Nat.le_of_succ_le hjr))
  obtain ⟨hrr, hreach_r⟩ := hwalk r le_rfl
  have hs₁_eq : (⟨⟨a + r, b + r, by omega⟩, hrr⟩ : ReachableAgeState q) = s₁ := by
    apply ReachableAgeState.ext; rw [hs₁]
  rwa [hs₁_eq] at hreach_r

/-- Stationarity of `(trueBerG11ReachableStationaryPMF ...).toMeasure` under
`trueBerG11ReachableKernel`. -/
theorem trueBerG11ReachableKernel_invariant {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1).Invariant
      (trueBerG11ReachableStationaryPMF p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1
        htail_sum).toMeasure := by
  rw [trueBerG11ReachableKernel_def, ProbabilityTheory.Kernel.invariant_ofPMF_toMeasure_iff]
  intro y
  have hbind := DFunLike.congr_fun
    (trueBerG11ReachableStationaryPMF_bind p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1
      htail_sum) y
  simpa only [PMF.bind_apply] using hbind

/-- Every state in `ReachableAgeState q` reaches `baseReachableState q` in finitely many steps. -/
theorem trueBerG11ReachableKernel_reaches_base {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (x : ReachableAgeState q) :
    (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1).Reaches x
      (baseReachableState q) := by
  by_cases hm0 : x.state.packetAge = 0
  · exact idle_reaches_base hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 hm0
  · have hm_pos : 0 < x.state.packetAge := Nat.pos_of_ne_zero hm0
    have htail_ne : serviceTail q x.state.packetAge ≠ 0 := x.reachable.resolve_left hm0
    have hex_k : ∃ k : ℕ, q (x.state.packetAge + 1 + k) ≠ 0 := by
      rw [serviceTail_def] at htail_ne
      by_contra hall; push Not at hall; exact htail_ne ((tsum_congr hall).trans tsum_zero)
    obtain ⟨k, hk_ne⟩ := hex_k
    have hk_pos : 0 < q (x.state.packetAge + 1 + k) :=
      lt_of_le_of_ne (hq_nonneg _ (by omega)) (Ne.symm hk_ne)
    have htail_k_pos : 0 < serviceTail q (x.state.packetAge + k) := by
      have hsumm : Summable (fun r : ℕ ↦ q (x.state.packetAge + k + 1 + r)) := by
        have hsh : (fun r : ℕ ↦ q (x.state.packetAge + k + 1 + r)) =
            fun r : ℕ ↦ q (r + (x.state.packetAge + k + 1)) := funext fun _ ↦ by ring_nf
        rw [hsh]; exact (summable_nat_add_iff (x.state.packetAge + k + 1)).mpr hq_sum
      have hle := hsumm.le_tsum 0 (fun r _ ↦ hq_nonneg _ (by omega))
      rw [serviceTail_def]
      have h0 : q (x.state.packetAge + k + 1 + 0) = q (x.state.packetAge + 1 + k) := by
        congr 1; omega
      linarith
    let s_k : ReachableAgeState q :=
      ⟨⟨x.state.aoi + k, x.state.packetAge + k, by have := x.state.packetAge_lt_aoi; omega⟩,
        Or.inr (ne_of_gt htail_k_pos)⟩
    let sIdle : ReachableAgeState q :=
      ⟨⟨x.state.packetAge + k + 1, 0, Nat.zero_lt_succ _⟩, Or.inl rfl⟩
    have hreach_k := reachable_reaches_busy_walk hp0 hp1 hq_nonneg hq_sum hq1 hm_pos
      x.state.packetAge_lt_aoi htail_k_pos x s_k (AgeState.ext rfl rfl) rfl
    have hcomp :
        (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1).Reaches
          s_k sIdle := by
      refine reachable_reaches_of_transition_pos (le_of_lt hp0) (le_of_lt hp1)
        hq_nonneg hq_sum hq1 ?_
      dsimp only [s_k, sIdle]
      rw [trueBerG11Transition_comp_zero p q (Nat.add_pos_left hm_pos k)
          (Nat.add_lt_add_right x.state.packetAge_lt_aoi k),
        condServiceCompProb_def, Nat.add_sub_cancel,
        show q (x.state.packetAge + k + 1) = q (x.state.packetAge + 1 + k) by congr 1; omega]
      exact div_pos hk_pos htail_k_pos
    exact (hreach_k.trans hcomp).trans
      (idle_reaches_base hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 rfl)

/-- `baseReachableState q` reaches every state in `ReachableAgeState q` in finitely many steps. -/
theorem trueBerG11ReachableKernel_base_reaches {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (y : ReachableAgeState q) :
    (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1).Reaches
      (baseReachableState q) y := by
  let d : ℕ := y.state.aoi - y.state.packetAge
  have hd_pos : 1 ≤ d := by have := y.state.packetAge_lt_aoi; omega
  have hidle_walk : ∀ r : ℕ,
      (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1).Reaches
        (baseReachableState q) ⟨⟨1 + r, 0, by omega⟩, Or.inl rfl⟩ := by
    intro r
    induction r with
    | zero =>
      have h0 : (⟨⟨1 + 0, 0, by omega⟩, Or.inl rfl⟩ : ReachableAgeState q) =
          baseReachableState q := by apply ReachableAgeState.ext; exact AgeState.ext rfl rfl
      rw [h0]; exact ProbabilityTheory.Kernel.Reaches.refl _
    | succ r ih =>
      refine ih.trans (reachable_reaches_of_transition_pos (le_of_lt hp0) (le_of_lt hp1)
        hq_nonneg hq_sum hq1 ?_)
      dsimp only
      rw [show 1 + (r + 1) = (1 + r) + 1 by omega,
        trueBerG11Transition_idle_idle p q (Nat.le_add_right 1 r)]
      exact sub_pos.mpr hp1
  have hbase_sd := hidle_walk (d - 1)
  by_cases hm0 : y.state.packetAge = 0
  · have hyeq : (⟨⟨1 + (d - 1), 0, by omega⟩, Or.inl rfl⟩ : ReachableAgeState q) = y := by
      apply ReachableAgeState.ext; exact AgeState.ext (by dsimp [d]; omega) hm0.symm
    rwa [hyeq] at hbase_sd
  · have hm_pos : 0 < y.state.packetAge := Nat.pos_of_ne_zero hm0
    have htail_y : 0 < serviceTail q y.state.packetAge :=
      lt_of_le_of_ne (serviceTail_nonneg hq_nonneg _) (Ne.symm (y.reachable.resolve_left hm0))
    have htail_1 : 0 < serviceTail q 1 :=
      lt_of_lt_of_le htail_y (serviceTail_antitone_local hq_nonneg hq_sum hm_pos)
    let b₁ : ReachableAgeState q := ⟨⟨d + 1, 1, by omega⟩, Or.inr (ne_of_gt htail_1)⟩
    have hstep1 :
        (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1).Reaches
          ⟨⟨1 + (d - 1), 0, by omega⟩, Or.inl rfl⟩ b₁ := by
      refine reachable_reaches_of_transition_pos (le_of_lt hp0) (le_of_lt hp1)
        hq_nonneg hq_sum hq1 ?_
      dsimp only [b₁]
      rw [Nat.add_sub_of_le hd_pos, trueBerG11Transition_idle_busy p q hd_pos]
      exact mul_pos hp0 htail_1
    have htail_r : 0 < serviceTail q (1 + (y.state.packetAge - 1)) := by
      rwa [Nat.add_sub_of_le hm_pos]
    have hbusy := reachable_reaches_busy_walk hp0 hp1 hq_nonneg hq_sum hq1 Nat.zero_lt_one
      (by omega : 1 < d + 1) htail_r b₁ y rfl
      (AgeState.ext (by dsimp [d]; have := y.state.packetAge_lt_aoi; omega)
        (Nat.add_sub_of_le hm_pos).symm)
    exact hbase_sd.trans (hstep1.trans hbusy)

/-- Counting-measure irreducibility of `trueBerG11ReachableKernel` when $0 < p < 1$ and $q_1 > 0$.
-/
theorem instIsIrreducible_trueBerG11ReachableKernel {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) :
    ProbabilityTheory.Kernel.IsIrreducible MeasureTheory.Measure.count
      (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1) := by
  rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  exact (trueBerG11ReachableKernel_reaches_base hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 x).trans
    (trueBerG11ReachableKernel_base_reaches hp0 hp1 hq_nonneg hq_sum hq1 y)

/-- Positive recurrence of every state under `trueBerG11ReachableKernel`. -/
theorem trueBerG11ReachableKernel_isPositiveRecurrent {p : ℝ} {q : ℕ →
    ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (x : ReachableAgeState q) :
    (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum
      hq1).IsPositiveRecurrent x := by
  have := instIsIrreducible_trueBerG11ReachableKernel hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
  exact (trueBerG11ReachableKernel_invariant hp0 hp1 hq_nonneg hq_sum hq1
    htail_sum).isPositiveRecurrent_of_isIrreducible x

/-- Pointwise recurrence of every state under `trueBerG11ReachableKernel`. -/
theorem trueBerG11ReachableKernel_isRecurrent {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (x : ReachableAgeState q) :
    (trueBerG11ReachableKernel p q (le_of_lt hp0)
      (le_of_lt hp1) hq_nonneg hq_sum hq1).IsRecurrent x :=
  (trueBerG11ReachableKernel_isPositiveRecurrent hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum
    x).isRecurrent

/-- Global Harris recurrence of `trueBerG11ReachableKernel` with respect to its stationary
probability measure. -/
theorem trueBerG11ReachableKernel_isHarrisRecurrent {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum
      hq1).IsHarrisRecurrent
      (trueBerG11ReachableStationaryPMF p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1
        htail_sum).toMeasure := by
  rw [ProbabilityTheory.Kernel.isHarrisRecurrent_iff]
  intro x A _ hπA
  obtain ⟨y, hyA⟩ := MeasureTheory.nonempty_of_measure_ne_zero hπA.ne'
  have := instIsIrreducible_trueBerG11ReachableKernel hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
  have hrec := trueBerG11ReachableKernel_isRecurrent hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
    htail_sum (baseReachableState q)
  have hae_y : ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac x)
      (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1),
      {n | ω n = y}.Infinite :=
    (hrec.ae_forall_infinite_setOf_eq (MeasureTheory.Measure.dirac x)).mono fun _ hω ↦ hω y
  have hmeas_y : MeasurableSet
      {ω : ℕ → ReachableAgeState q | {n | ω n = y}.Infinite} :=
    TauCeti.Probability.measurableSet_setOf_infinite_setOf_eq
      (fun n ↦ measurable_pi_apply n) (measurableSet_singleton y)
  have hone_y : TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac x)
      (trueBerG11ReachableKernel p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1)
      {ω : ℕ → ReachableAgeState q | {n | ω n = y}.Infinite} = 1 :=
    (MeasureTheory.prob_compl_eq_zero_iff hmeas_y).mp (MeasureTheory.ae_iff.mp hae_y)
  refine le_antisymm MeasureTheory.prob_le_one
    (hone_y.symm.trans_le (MeasureTheory.measure_mono ?_))
  intro ω hω
  rw [Set.mem_ofPred_eq, Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn1, hn2⟩ := (hω.sdiff (Finset.finite_toSet (Finset.range N))).nonempty
  exact ⟨n, Nat.not_lt.mp (by simpa using hn2), hn1 ▸ hyA⟩

/-- Shift ergodicity of the stationary physical $\mathrm{Ber/G/1/1}$ path law on
`ReachableAgeState q`. -/
theorem trueBerG11ReachableProcessLaw_ergodic {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    Ergodic (TauCeti.Probability.shift (ReachableAgeState q))
      (trueBerG11ReachableProcessLaw p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum hq1
        (trueBerG11ReachableStationaryPMF p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1
          htail_sum).toMeasure) := by
  rw [trueBerG11ReachableProcessLaw_def]
  exact (trueBerG11ReachableKernel_isHarrisRecurrent hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
    htail_sum).ergodic_shift_markovChainLaw
      (trueBerG11ReachableKernel_invariant hp0 hp1 hq_nonneg hq_sum hq1 htail_sum)

/-! ## Part 2: Almost-Sure Empirical AoI Frequencies and Time-Average AoI for `Ber/G/1/1` -/

private theorem trueBerG11ReachableStationary_map_aoi {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m)) :
    (trueBerG11ReachableStationaryPMF p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1
        htail_sum).toMeasure.map (fun s : ReachableAgeState q ↦ s.state.aoi) =
      (trueBerG11AoIDist p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
  let proj : ReachableAgeState q → ℕ := fun s ↦ s.state.aoi
  have h0 := trueBerG11ReachableProcessLaw_map_eval_stationary p q hp0 (le_of_lt hp1)
    hq_nonneg hq_sum hq1 htail_sum 0
  have haoi0 := trueBerG11ReachableProcessLaw_map_aoi_stationary p q hp0 (le_of_lt hp1)
    hq_nonneg hq_sum hq1 htail_sum 0
  have hcomp : (fun ω : ℕ → ReachableAgeState q ↦ (ω 0).state.aoi) =
      proj ∘ (fun ω : ℕ → ReachableAgeState q ↦ ω 0) := rfl
  rw [hcomp, ← MeasureTheory.Measure.map_map (measurable_of_countable proj)
    (measurable_pi_apply 0), h0] at haoi0
  exact haoi0

private theorem sum_range_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (g : ℕ → α) (T : ℕ) :
    (∑ k ∈ Finset.range T, g (k + 1)) = ∑ k ∈ Finset.Icc 1 T, g k := by
  have hmap : Finset.Icc 1 T = (Finset.range T).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, hT⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨r, hr, hrk⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hmap, Finset.sum_map]
  rfl

/-- Almost-sure convergence of empirical AoI relative frequencies to `trueBerG11AoIPMF p q` from
any initial probability measure on `ReachableAgeState q`. -/
theorem ae_hasAsymptoticAoIDistribution_trueBerG11 {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (μ : MeasureTheory.Measure (ReachableAgeState q)) [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(trueBerG11ReachableProcessLaw p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum
        hq1 μ),
      HasAsymptoticAoIDistribution (fun k ↦ (ω k).state.aoi) (trueBerG11AoIPMF p q) := by
  simp_rw [hasAsymptoticAoIDistribution_iff]
  rw [MeasureTheory.ae_all_iff]
  intro n
  by_cases hn : 1 ≤ n
  · let S_n : Set (ReachableAgeState q) := {s | s.state.aoi = n}
    have hS_meas : MeasurableSet S_n := S_n.to_countable.measurableSet
    let π := (trueBerG11ReachableStationaryPMF p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1
      htail_sum).toMeasure
    have hf_int : MeasureTheory.Integrable (S_n.indicator (fun _ ↦ (1 : ℝ))) π :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator hS_meas
    have hf_integral : ∫ s, S_n.indicator (fun _ ↦ (1 : ℝ)) s ∂π = trueBerG11AoIPMF p q n := by
      rw [MeasureTheory.integral_indicator hS_meas, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
      rw [show S_n = (fun s : ReachableAgeState q ↦ s.state.aoi) ⁻¹' {n} from rfl,
        ← MeasureTheory.Measure.map_apply
          (measurable_of_countable (fun s : ReachableAgeState q ↦ s.state.aoi))
          (measurableSet_singleton n),
        trueBerG11ReachableStationary_map_aoi hp0 hp1 hq_nonneg hq_sum hq1 htail_sum,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
        trueBerG11AoIDist_apply,
        ENNReal.toReal_ofReal (trueBerG11AoIPMF_nonneg (le_of_lt hp0) (le_of_lt hp1) hq_nonneg n)]
    have hces := (trueBerG11ReachableKernel_isHarrisRecurrent hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
      htail_sum).ae_tendsto_cesaro_succ
        (trueBerG11ReachableKernel_invariant hp0 hp1 hq_nonneg hq_sum hq1 htail_sum) hf_int μ
    rw [hf_integral, ← trueBerG11ReachableProcessLaw_def] at hces
    refine hces.mono fun ω hω _ ↦ hω.congr fun T ↦ ?_
    rw [empiricalAoIFreq_def, div_eq_inv_mul, aoiVisitCount_def]
    congr 1
    have hfilt : ((Finset.Icc 1 T).filter (fun k ↦ (ω k).state.aoi = n)).card =
        ((Finset.range T).filter (fun k ↦ (ω (k + 1)).state.aoi = n)).card := by
      have hmap : Finset.Icc 1 T = (Finset.range T).map ⟨(· + 1), add_left_injective 1⟩ := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, hT⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨r, hr, hrk⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hmap, Finset.filter_map, Finset.card_map]; rfl
    have hsum_ite : (∑ k ∈ Finset.range T, S_n.indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1))) =
        ∑ k ∈ Finset.range T, if (ω (k + 1)).state.aoi = n then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by by_cases hk : (ω (k + 1)).state.aoi = n <;> simp [S_n, hk]
    rw [hfilt, hsum_ite, Finset.sum_boole]
  · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hn h)

private theorem aoi_nat_integrable_and_integral {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (haoi_sum : Summable (fun n : ℕ ↦ (n : ℝ) * trueBerG11AoIPMF p q n)) :
    MeasureTheory.Integrable (fun n : ℕ ↦ (n : ℝ))
      (trueBerG11AoIDist p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1 htail_sum).toMeasure ∧
    ∫ n : ℕ, (n : ℝ)
      ∂(trueBerG11AoIDist p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1 htail_sum).toMeasure =
        stationaryMeanAoI (trueBerG11AoIPMF p q) := by
  have hint : MeasureTheory.Integrable (fun n : ℕ ↦ (n : ℝ))
      (trueBerG11AoIDist p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1 htail_sum).toMeasure := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.HasFiniteIntegral, MeasureTheory.lintegral_countable']
    have hterm : ∀ n : ℕ, ‖(n : ℝ)‖ₑ *
        (trueBerG11AoIDist p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1 htail_sum).toMeasure {n} =
          ENNReal.ofReal ((n : ℝ) * trueBerG11AoIPMF p q n) := fun n ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n), trueBerG11AoIDist_apply,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg n),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (Nat.cast_nonneg n)
      (trueBerG11AoIPMF_nonneg (le_of_lt hp0) (le_of_lt hp1) hq_nonneg n)) haoi_sum]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.integral_countable hint, stationaryMeanAoI_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n), trueBerG11AoIDist_apply,
    ENNReal.toReal_ofReal (trueBerG11AoIPMF_nonneg (le_of_lt hp0) (le_of_lt hp1) hq_nonneg n),
    smul_eq_mul, mul_comm]

/-- Integrability of the state AoI observable under the stationary distribution on
`ReachableAgeState q` whenever the stationary mean AoI series converges. -/
theorem integrable_aoi_trueBerG11ReachableStationary {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (haoi_sum : Summable (fun n : ℕ ↦ (n : ℝ) * trueBerG11AoIPMF p q n)) :
    MeasureTheory.Integrable (fun s : ReachableAgeState q ↦ (s.state.aoi : ℝ))
      (trueBerG11ReachableStationaryPMF p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1
        htail_sum).toMeasure := by
  let proj : ReachableAgeState q → ℕ := fun s ↦ s.state.aoi
  rw [show (fun s : ReachableAgeState q ↦ (s.state.aoi : ℝ)) =
      (fun n : ℕ ↦ (n : ℝ)) ∘ proj from rfl,
    ← MeasureTheory.integrable_map_measure
      (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable
      (measurable_of_countable proj).aemeasurable,
    trueBerG11ReachableStationary_map_aoi hp0 hp1 hq_nonneg hq_sum hq1 htail_sum]
  exact (aoi_nat_integrable_and_integral hp0 hp1 hq_nonneg hq_sum hq1 htail_sum haoi_sum).1

/-- Stationary expectation of the state AoI observable equals `stationaryMeanAoI`. -/
theorem integral_aoi_trueBerG11ReachableStationary {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (haoi_sum : Summable (fun n : ℕ ↦ (n : ℝ) * trueBerG11AoIPMF p q n)) :
    ∫ s : ReachableAgeState q, (s.state.aoi : ℝ)
      ∂(trueBerG11ReachableStationaryPMF p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1
        htail_sum).toMeasure = stationaryMeanAoI (trueBerG11AoIPMF p q) := by
  let proj : ReachableAgeState q → ℕ := fun s ↦ s.state.aoi
  change ∫ s : ReachableAgeState q, ((fun n : ℕ ↦ (n : ℝ)) (proj s))
    ∂(trueBerG11ReachableStationaryPMF p q hp0 (le_of_lt hp1) hq_nonneg hq_sum hq1
      htail_sum).toMeasure = stationaryMeanAoI (trueBerG11AoIPMF p q)
  rw [← MeasureTheory.integral_map (measurable_of_countable proj).aemeasurable
      (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable,
    trueBerG11ReachableStationary_map_aoi hp0 hp1 hq_nonneg hq_sum hq1 htail_sum]
  exact (aoi_nat_integrable_and_integral hp0 hp1 hq_nonneg hq_sum hq1 htail_sum haoi_sum).2

/-- Almost-sure convergence of the limiting time-average AoI to `stationaryMeanAoI` for the
physical $\mathrm{Ber/G/1/1}$ queue from any initial probability distribution. -/
theorem ae_hasLimitingTimeAverageAoI_trueBerG11 {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (haoi_sum : Summable (fun n : ℕ ↦ (n : ℝ) * trueBerG11AoIPMF p q n))
    (μ : MeasureTheory.Measure (ReachableAgeState q)) [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(trueBerG11ReachableProcessLaw p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum
        hq1 μ),
      HasLimitingTimeAverageAoI (fun k ↦ (ω k).state.aoi)
        (stationaryMeanAoI (trueBerG11AoIPMF p q)) := by
  have hces := (trueBerG11ReachableKernel_isHarrisRecurrent hp0 hp1 hq1_pos hq_nonneg hq_sum hq1
    htail_sum).ae_tendsto_cesaro_succ
      (trueBerG11ReachableKernel_invariant hp0 hp1 hq_nonneg hq_sum hq1 htail_sum)
      (integrable_aoi_trueBerG11ReachableStationary hp0 hp1 hq_nonneg hq_sum hq1 htail_sum
        haoi_sum) μ
  rw [integral_aoi_trueBerG11ReachableStationary hp0 hp1 hq_nonneg hq_sum hq1 htail_sum haoi_sum,
    ← trueBerG11ReachableProcessLaw_def] at hces
  refine hces.mono fun ω hω ↦ ?_
  rw [hasLimitingTimeAverageAoI_iff]
  refine hω.congr fun T ↦ ?_
  rw [finiteHorizonAverageAoI_def, sum_range_succ_eq_sum_Icc (fun k ↦ ((ω k).state.aoi : ℝ)) T]

/-- Almost-sure identity `limitingTimeAverageAoI = stationaryMeanAoI` for the physical
$\mathrm{Ber/G/1/1}$ queue from any initial probability distribution. -/
theorem ae_limitingTimeAverageAoI_eq_trueBerG11 {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1_pos : 0 < q 1) (hq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ q k) (hq_sum : Summable q)
    (hq1 : (∑' k : ℕ, q (k + 1)) = 1) (htail_sum : Summable (fun m : ℕ ↦ serviceTail q m))
    (haoi_sum : Summable (fun n : ℕ ↦ (n : ℝ) * trueBerG11AoIPMF p q n))
    (μ : MeasureTheory.Measure (ReachableAgeState q)) [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(trueBerG11ReachableProcessLaw p q (le_of_lt hp0) (le_of_lt hp1) hq_nonneg hq_sum
        hq1 μ),
      limitingTimeAverageAoI (fun k ↦ (ω k).state.aoi) =
        stationaryMeanAoI (trueBerG11AoIPMF p q) :=
  (ae_hasLimitingTimeAverageAoI_trueBerG11 hp0 hp1 hq1_pos hq_nonneg hq_sum hq1 htail_sum
    haoi_sum μ).mono fun _ h ↦ h.limitingTimeAverageAoI_eq

/-! ## Part 3: Specialization to `Ber/Geo/1/1` (Including $\gamma = 1$ and Full `AgeState`) -/

/-- Global Harris recurrence of the physical $\mathrm{Ber/Geo/1/1}$ transition kernel for all
$0 < p < \gamma \le 1$. -/
theorem berGeo11ReachableKernel_isHarrisRecurrent {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) :
    (trueBerG11ReachableKernel p (geoServiceProb γ) (le_of_lt hp0)
      (le_of_lt (lt_of_lt_of_le hpg hγ1))
      (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) hγ1 k)
      (summable_geoServiceProb (lt_trans hp0 hpg) hγ1)
      (tsum_geoServiceProb_shift (lt_trans hp0 hpg) hγ1)).IsHarrisRecurrent
      (trueBerG11ReachableStationaryPMF p (geoServiceProb γ) hp0
        (le_of_lt (lt_of_lt_of_le hpg hγ1))
        (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) hγ1 k)
        (summable_geoServiceProb (lt_trans hp0 hpg) hγ1)
        (tsum_geoServiceProb_shift (lt_trans hp0 hpg) hγ1)
        (summable_serviceTail_geoServiceProb (lt_trans hp0 hpg) hγ1)).toMeasure :=
  trueBerG11ReachableKernel_isHarrisRecurrent hp0 (lt_of_lt_of_le hpg hγ1)
    (by rw [geoServiceProb_one]; exact lt_trans hp0 hpg)
    (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) hγ1 k)
    (summable_geoServiceProb (lt_trans hp0 hpg) hγ1)
    (tsum_geoServiceProb_shift (lt_trans hp0 hpg) hγ1)
    (summable_serviceTail_geoServiceProb (lt_trans hp0 hpg) hγ1)

/-- Almost-sure convergence of empirical AoI relative frequencies to `berGeo11AoIPMF p γ` from
any initial probability measure on `ReachableAgeState (geoServiceProb γ)` for
$0 < p < \gamma \le 1$. -/
theorem ae_hasAsymptoticAoIDistribution_berGeo11 {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) (μ : MeasureTheory.Measure (ReachableAgeState (geoServiceProb γ)))
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(trueBerG11ReachableProcessLaw p (geoServiceProb γ) (le_of_lt hp0)
        (le_of_lt (lt_of_lt_of_le hpg hγ1))
        (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) hγ1 k)
        (summable_geoServiceProb (lt_trans hp0 hpg) hγ1)
        (tsum_geoServiceProb_shift (lt_trans hp0 hpg) hγ1) μ),
      HasAsymptoticAoIDistribution (fun k ↦ (ω k).state.aoi) (berGeo11AoIPMF p γ) := by
  have hae := ae_hasAsymptoticAoIDistribution_trueBerG11 hp0 (lt_of_lt_of_le hpg hγ1)
    (by rw [geoServiceProb_one]; exact lt_trans hp0 hpg)
    (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) hγ1 k)
    (summable_geoServiceProb (lt_trans hp0 hpg) hγ1)
    (tsum_geoServiceProb_shift (lt_trans hp0 hpg) hγ1)
    (summable_serviceTail_geoServiceProb (lt_trans hp0 hpg) hγ1) μ
  rwa [show trueBerG11AoIPMF p (geoServiceProb γ) = berGeo11AoIPMF p γ from
    funext (trueBerG11AoIPMF_geoServiceProb_eq hp0 hpg hγ1)] at hae

/-- Almost-sure convergence of the limiting time-average AoI to
`stationaryMeanAoI (berGeo11AoIPMF p γ)` for $0 < p < \gamma \le 1$ (including $\gamma = 1$). -/
theorem ae_hasLimitingTimeAverageAoI_berGeo11_of_le_one {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1 : γ ≤ 1) (μ : MeasureTheory.Measure (ReachableAgeState (geoServiceProb γ)))
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(trueBerG11ReachableProcessLaw p (geoServiceProb γ) (le_of_lt hp0)
        (le_of_lt (lt_of_lt_of_le hpg hγ1))
        (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) hγ1 k)
        (summable_geoServiceProb (lt_trans hp0 hpg) hγ1)
        (tsum_geoServiceProb_shift (lt_trans hp0 hpg) hγ1) μ),
      HasLimitingTimeAverageAoI (fun k ↦ (ω k).state.aoi)
        (stationaryMeanAoI (berGeo11AoIPMF p γ)) := by
  have hfun : trueBerG11AoIPMF p (geoServiceProb γ) = berGeo11AoIPMF p γ :=
    funext (trueBerG11AoIPMF_geoServiceProb_eq hp0 hpg hγ1)
  have hae := ae_hasLimitingTimeAverageAoI_trueBerG11 hp0 (lt_of_lt_of_le hpg hγ1)
    (by rw [geoServiceProb_one]; exact lt_trans hp0 hpg)
    (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) hγ1 k)
    (summable_geoServiceProb (lt_trans hp0 hpg) hγ1)
    (tsum_geoServiceProb_shift (lt_trans hp0 hpg) hγ1)
    (summable_serviceTail_geoServiceProb (lt_trans hp0 hpg) hγ1)
    (by rw [hfun]; exact (hasSum_mul_berGeo11AoIPMF hp0 hpg hγ1).summable) μ
  rwa [hfun] at hae

/-- Almost-sure sample-path convergence of the limiting time-average discrete AoI to the closed
form `berGeo11MeanAoIFormula p γ` from any initial probability law for $0 < p < \gamma < 1$. -/
theorem ae_hasLimitingTimeAverageAoI_berGeo11 {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1_lt : γ < 1) (μ : MeasureTheory.Measure (ReachableAgeState (geoServiceProb γ)))
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(trueBerG11ReachableProcessLaw p (geoServiceProb γ) (le_of_lt hp0)
        (le_of_lt (lt_trans hpg hγ1_lt))
        (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) (le_of_lt hγ1_lt) k)
        (summable_geoServiceProb (lt_trans hp0 hpg) (le_of_lt hγ1_lt))
        (tsum_geoServiceProb_shift (lt_trans hp0 hpg) (le_of_lt hγ1_lt)) μ),
      HasLimitingTimeAverageAoI (fun k ↦ (ω k).state.aoi) (berGeo11MeanAoIFormula p γ) := by
  have hae := ae_hasLimitingTimeAverageAoI_berGeo11_of_le_one hp0 hpg (le_of_lt hγ1_lt) μ
  rwa [stationaryMeanAoI_berGeo11AoIPMF hp0 hpg hγ1_lt] at hae

/-- Almost-sure sample-path identity `limitingTimeAverageAoI = berGeo11MeanAoIFormula p γ` from
any initial probability law for $0 < p < \gamma < 1$. -/
theorem ae_limitingTimeAverageAoI_eq_berGeo11 {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1_lt : γ < 1) (μ : MeasureTheory.Measure (ReachableAgeState (geoServiceProb γ)))
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(trueBerG11ReachableProcessLaw p (geoServiceProb γ) (le_of_lt hp0)
        (le_of_lt (lt_trans hpg hγ1_lt))
        (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) (le_of_lt hγ1_lt) k)
        (summable_geoServiceProb (lt_trans hp0 hpg) (le_of_lt hγ1_lt))
        (tsum_geoServiceProb_shift (lt_trans hp0 hpg) (le_of_lt hγ1_lt)) μ),
      limitingTimeAverageAoI (fun k ↦ (ω k).state.aoi) = berGeo11MeanAoIFormula p γ :=
  (ae_hasLimitingTimeAverageAoI_berGeo11 hp0 hpg hγ1_lt μ).mono
    fun _ h ↦ h.limitingTimeAverageAoI_eq

/-- Almost-sure sample-path convergence of the limiting time-average discrete AoI to $1 / p$ at
the deterministic-service boundary $\gamma = 1$ ($0 < p < 1$) from any initial probability law. -/
theorem ae_hasLimitingTimeAverageAoI_berGeo11_at_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (μ : MeasureTheory.Measure (ReachableAgeState (geoServiceProb 1)))
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(trueBerG11ReachableProcessLaw p (geoServiceProb 1) (le_of_lt hp0) (le_of_lt hp1)
        (fun k _ ↦ geoServiceProb_nonneg zero_le_one le_rfl k)
        (summable_geoServiceProb zero_lt_one le_rfl)
        (tsum_geoServiceProb_shift zero_lt_one le_rfl) μ),
      HasLimitingTimeAverageAoI (fun k ↦ (ω k).state.aoi) (1 / p) := by
  have hae := ae_hasLimitingTimeAverageAoI_berGeo11_of_le_one hp0 hp1 le_rfl μ
  rwa [stationaryMeanAoI_berGeo11AoIPMF_at_one hp0 hp1] at hae

private theorem measurableSet_hasLimitingTimeAverageAoI {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (proj : α → ℕ) (Δ : ℝ) :
    MeasurableSet {ω : ℕ → α | HasLimitingTimeAverageAoI (fun k ↦ proj (ω k)) Δ} := by
  have hm (T : ℕ) : Measurable fun ω : ℕ → α ↦
      finiteHorizonAverageAoI (fun k ↦ proj (ω k)) T := by
    simp_rw [finiteHorizonAverageAoI_def]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      measurable_from_nat.comp ((measurable_of_countable proj).comp (measurable_pi_apply k)))
  have heq : {ω : ℕ → α | HasLimitingTimeAverageAoI (fun k ↦ proj (ω k)) Δ} =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ T ≥ M,
        {ω : ℕ → α | |finiteHorizonAverageAoI (fun j ↦ proj (ω j)) T - Δ| < ((k : ℝ) + 1)⁻¹} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hasLimitingTimeAverageAoI_iff, Metric.tendsto_atTop,
      Real.dist_eq, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun h k ↦ h ((k + 1 : ℝ)⁻¹) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹; obtain ⟨M, hM⟩ := h k
    exact ⟨M, fun T hT ↦ (hM T hT).trans (by rw [inv_lt_comm₀ (by positivity) hε]; linarith)⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun T ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt
      (continuous_abs.measurable.comp ((hm T).sub measurable_const)) measurable_const

/-- Almost-sure sample-path convergence of the limiting time-average discrete AoI on the full
state space `AgeState` for $0 < p < \gamma < 1$ from any initial probability measure. -/
theorem ae_hasLimitingTimeAverageAoI_berGeo11_ageState {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ)
    (hγ1_lt : γ < 1) (ν : MeasureTheory.Measure AgeState)
    [MeasureTheory.IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(trueBerG11ProcessLaw p (geoServiceProb γ) (le_of_lt hp0)
        (le_of_lt (lt_trans hpg hγ1_lt))
        (fun k _ ↦ geoServiceProb_nonneg (le_of_lt (lt_trans hp0 hpg)) (le_of_lt hγ1_lt) k)
        (summable_geoServiceProb (lt_trans hp0 hpg) (le_of_lt hγ1_lt))
        (tsum_geoServiceProb_shift (lt_trans hp0 hpg) (le_of_lt hγ1_lt))
        (fun m _ ↦ by
          rw [serviceTail_geoServiceProb (lt_trans hp0 hpg) (le_of_lt hγ1_lt)]
          exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hγ1_lt))) ν),
      HasLimitingTimeAverageAoI (fun k ↦ (ω k).aoi) (berGeo11MeanAoIFormula p γ) := by
  have hγ0 : 0 < γ := lt_trans hp0 hpg
  have hγ1 : γ ≤ 1 := le_of_lt hγ1_lt
  have htail : ∀ m : ℕ, 1 ≤ m → serviceTail (geoServiceProb γ) m ≠ 0 := fun m _ ↦ by
    rw [serviceTail_geoServiceProb hγ0 hγ1]; exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hγ1_lt))
  let toReach : AgeState → ReachableAgeState (geoServiceProb γ) := fun s ↦
    ⟨s, if hs0 : s.packetAge = 0 then Or.inl hs0
      else Or.inr (htail s.packetAge (Nat.one_le_iff_ne_zero.mpr hs0))⟩
  let P_age := trueBerG11ProcessLaw p (geoServiceProb γ) (le_of_lt hp0)
    (le_of_lt (lt_trans hpg hγ1_lt)) (fun k _ ↦ geoServiceProb_nonneg (le_of_lt hγ0) hγ1 k)
    (summable_geoServiceProb hγ0 hγ1) (tsum_geoServiceProb_shift hγ0 hγ1) htail ν
  let κ_age := trueBerG11Kernel p (geoServiceProb γ) (le_of_lt hp0)
    (le_of_lt (lt_trans hpg hγ1_lt)) (fun k _ ↦ geoServiceProb_nonneg (le_of_lt hγ0) hγ1 k)
    (summable_geoServiceProb hγ0 hγ1) (tsum_geoServiceProb_shift hγ0 hγ1) htail
  let κ_reach := trueBerG11ReachableKernel p (geoServiceProb γ) (le_of_lt hp0)
    (le_of_lt (lt_trans hpg hγ1_lt)) (fun k _ ↦ geoServiceProb_nonneg (le_of_lt hγ0) hγ1 k)
    (summable_geoServiceProb hγ0 hγ1) (tsum_geoServiceProb_shift hγ0 hγ1)
  have htoReach_meas : Measurable toReach := measurable_of_countable toReach
  have h_isProb : MeasureTheory.IsProbabilityMeasure (ν.map toReach) := ⟨by
    rw [MeasureTheory.Measure.map_apply htoReach_meas MeasurableSet.univ,
      Set.preimage_univ, MeasureTheory.measure_univ]⟩
  have hpath_meas : Measurable (fun ω : ℕ → AgeState ↦ fun n ↦ toReach (ω n)) :=
    measurable_pi_iff.2 fun n ↦ htoReach_meas.comp (measurable_pi_apply n)
  have hlaw : ProbabilityTheory.HasLaw (fun ω n ↦ toReach (ω n))
      (TauCeti.Probability.markovChainLaw (ν.map toReach) κ_reach) P_age := by
    refine (TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (X := fun (n : ℕ) (ω : ℕ → AgeState) ↦ toReach (ω n)) (ν.map toReach) κ_reach
      (fun n ↦ (htoReach_meas.comp
        (measurable_pi_apply (X := fun _ : ℕ ↦ AgeState) n)).aemeasurable)).mpr fun n w ↦ ?_
    have hpre_map : TauCeti.Probability.prefixLaw P_age (fun k ω ↦ toReach (ω k)) (n + 1) =
        (TauCeti.Probability.prefixLaw P_age (fun k ω ↦ ω k) (n + 1)).map
          (fun u (i : Fin (n + 1)) ↦ toReach (u i)) := by
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.prefixLaw_def,
        TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
        MeasureTheory.Measure.map_map (measurable_of_countable _)
          (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)]
      rfl
    have hpre_set : (fun u (i : Fin (n + 1)) ↦ toReach (u i)) ⁻¹' {w} =
        {fun i : Fin (n + 1) ↦ (w i).state} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      exact ⟨fun h i ↦ congrArg ReachableAgeState.state (h i),
        fun h i ↦ ReachableAgeState.ext (h i)⟩
    rw [hpre_map, MeasureTheory.Measure.map_apply
      (measurable_of_countable _) (measurableSet_singleton w), hpre_set]
    dsimp only [P_age]
    rw [trueBerG11ProcessLaw_def,
      MeasureTheory.Measure.markovChainLaw_prefixLaw_singleton ν κ_age n
        (fun i : Fin (n + 1) ↦ (w i).state),
      MeasureTheory.Measure.map_apply htoReach_meas (measurableSet_singleton (w 0)),
      show toReach ⁻¹' {w 0} = {(w 0).state} from by
        ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ congrArg ReachableAgeState.state h, fun h ↦ ReachableAgeState.ext h⟩]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [κ_age, κ_reach, trueBerG11Kernel_def, trueBerG11ReachableKernel_def]
  have hae_reach := ae_hasLimitingTimeAverageAoI_berGeo11 hp0 hpg hγ1_lt (ν.map toReach)
  rw [trueBerG11ReachableProcessLaw_def, ← hlaw.map_eq,
    MeasureTheory.ae_map_iff hpath_meas.aemeasurable
      (measurableSet_hasLimitingTimeAverageAoI (fun r : ReachableAgeState (geoServiceProb γ) ↦
        r.state.aoi) (berGeo11MeanAoIFormula p γ))] at hae_reach
  exact hae_reach

end Papers.arxiv_2109_00246
