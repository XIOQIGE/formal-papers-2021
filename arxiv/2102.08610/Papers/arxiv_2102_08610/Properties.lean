module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niangjun Chen, Christian Kurniawan, Yorie
   Nakahira, Lijun Chen, Steven H. Low, "Smoothed Least-Laxity-First Algorithm for EV Charging",
   arXiv:2102.08610 (v1), https://arxiv.org/abs/2102.08610, DOI:
   https://doi.org/10.1109/TSG.2021.3138615. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_08610.ValleyFilling
public import «Papers».arxiv_2102_08610.Algorithm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fairness, Minimum-Laxity Optimality, Online Impossibility, and Non-Oscillation of sLLF

This module formalizes the fairness and minimum-laxity optimality properties of the smoothed
least-laxity-first (`sLLF`) algorithm, the impossibility of a universally feasible online
charging algorithm, and the two-vehicle comparison against least-laxity-first (`LLF`) oscillation
under standard Lean axioms, following Section II of Niangjun Chen, Christian Kurniawan, Yorie
Nakahira, Lijun Chen, and Steven H. Low, *Smoothed Least-Laxity-First Algorithm for EV Charging*
(`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».Instance.fairness_maxMin`,
  `Papers.«arxiv-2102.08610».Instance.fairness_weightedProportional`,
  `Papers.«arxiv-2102.08610».Instance.corollary_fairness`,
  `Papers.«arxiv-2102.08610».sLLF_maxMin_fair`,
  `Papers.«arxiv-2102.08610».sLLF_weightedProportional_fair`: one-step max-min and weighted
  proportional fairness for next-step laxities.
* `Papers.«arxiv-2102.08610».Instance.sLLF_maximizes_min_laxity`,
  `Papers.«arxiv-2102.08610».sLLF_maximizes_min_laxity_run`: maximization of the minimum
  next-step laxity among all step-feasible schedules.
* `Papers.«arxiv-2102.08610».not_exists_universally_feasible_onlineAlgorithm`: no causal online
  algorithm is feasible on every offline-feasible instance.
* `Papers.«arxiv-2102.08610».footnoteOscillationInstance`,
  `Papers.«arxiv-2102.08610».sLLF_run_footnoteOscillationInstance`,
  `Papers.«arxiv-2102.08610».sLLF_isFeasibleOn_footnoteOscillationInstance`,
  `Papers.«arxiv-2102.08610».llfOscillationComparison`,
  `Papers.«arxiv-2102.08610».corollary_fairness_nonvacuous_witness`: two-EV comparison contrasting
  `sLLF` smooth laxity equalization with `LLF` oscillation, and joint non-vacuity witness for
  Corollary 2 fairness and minimum-laxity optimality.

## Source correspondence

* `\label{corollary:fairness}`, `\label{eq:rate constraintop_fair}`, `\label{eq:minmax_fair}`:
  `Instance.fairness_maxMin`, `Instance.fairness_weightedProportional`,
  `Instance.corollary_fairness`, `sLLF_maxMin_fair`, `sLLF_weightedProportional_fair`.
* Minimum-laxity remark (`\label{eq:online_laxity}`): `Instance.sLLF_maximizes_min_laxity`,
  `sLLF_maximizes_min_laxity_run`.
* Non-existence of universally feasible online algorithms (Section II-B):
  `not_exists_universally_feasible_onlineAlgorithm`.
* Footnote `\label{FN:LLF_ossi}`: `footnoteOscillationInstance`,
  `sLLF_run_footnoteOscillationInstance`, `sLLF_isFeasibleOn_footnoteOscillationInstance`,
  `llfOscillationComparison`.

## Formalization notes

* In `\label{corollary:fairness}` (`\label{eq:rate constraintop_fair}`), the weighted proportional
  fairness statement omits the positive-laxity assumption $0 < \ell_i(t+1)$ required by the
  $\log(\ell_i(t+1))$ derivation and violated when `sLLF` produces negative next-step laxities
  (`erratum_cor2_weighted_fairness_requires_pos_laxity` in `Errata.lean` and
  `README.md#formalization-notes`). Both
  `Instance.fairness_weightedProportional` and `sLLF_weightedProportional_fair` include the explicit
  hypothesis $0 < \ell_i(t+1)$.
-/

public section

namespace Papers.arxiv_2102_08610

namespace Instance

section Fairness

variable {V : Type*} [Fintype V]

/-- For an active EV receiving strictly positive threshold rate, its one-step-ahead laxity is
bounded above by the threshold $L(t)$. -/
private theorem nextLaxityOfStep_le_threshold_of_pos (I : Instance V) (remE : V → ℝ) {t : ℕ}
    {i : V} (hi : i ∈ I.activeEVs t) (hrem : 0 ≤ remE i)
    (hpos : 0 < I.thresholdRate remE t (I.sLLFThreshold remE t) i) :
    I.nextLaxityOfStep remE t
        (I.thresholdRate remE t (I.sLLFThreshold remE t)) i ≤
      I.sLLFThreshold remE t := by
  have hact := mem_activeEVs_iff.mp hi
  rw [I.thresholdRate_of_active remE _ hact, I.stepCap_of_nonneg hrem] at hpos
  have hraw : I.thresholdRate remE t (I.sLLFThreshold remE t) i ≤
      I.rBar i * (I.sLLFThreshold remE t - I.laxityOfRem remE t i + 1) := by
    rw [I.thresholdRate_of_active remE _ hact, I.stepCap_of_nonneg hrem]
    exact clampRate_le_self_of_pos hpos
  have hdiv : I.thresholdRate remE t (I.sLLFThreshold remE t) i / I.rBar i ≤
      I.sLLFThreshold remE t - I.laxityOfRem remE t i + 1 :=
    (div_le_iff₀ (I.rBar_pos i)).mpr (by linarith)
  rw [I.nextLaxityOfStep_of_lt_d remE _ hact.2]
  linarith

/-- For an active EV charged strictly below its cap $\min(\bar{r}_i, e_i(t))$, its one-step-ahead
laxity is bounded below by the threshold $L(t)$. -/
private theorem threshold_le_nextLaxityOfStep_of_lt_cap (I : Instance V) (remE : V → ℝ) {t : ℕ}
    {i : V} (hi : i ∈ I.activeEVs t) (hrem : 0 ≤ remE i)
    (hlt : I.thresholdRate remE t (I.sLLFThreshold remE t) i < min (I.rBar i) (remE i)) :
    I.sLLFThreshold remE t ≤
      I.nextLaxityOfStep remE t
        (I.thresholdRate remE t (I.sLLFThreshold remE t)) i := by
  have hact := mem_activeEVs_iff.mp hi
  rw [I.thresholdRate_of_active remE _ hact, I.stepCap_of_nonneg hrem] at hlt
  have hraw : I.rBar i * (I.sLLFThreshold remE t - I.laxityOfRem remE t i + 1) ≤
      I.thresholdRate remE t (I.sLLFThreshold remE t) i := by
    rw [I.thresholdRate_of_active remE _ hact, I.stepCap_of_nonneg hrem]
    exact le_clampRate_of_lt_cap hlt
  have hdiv : I.sLLFThreshold remE t - I.laxityOfRem remE t i + 1 ≤
      I.thresholdRate remE t (I.sLLFThreshold remE t) i / I.rBar i :=
    (le_div_iff₀ (I.rBar_pos i)).mpr (by linarith)
  rw [I.nextLaxityOfStep_of_lt_d remE _ hact.2]
  linarith

/-- Active-EV sum of the canonical threshold rates equals
$\min(P(t), \sum_{i \in \mathscr{V}_t} \min(\bar{r}_i, e_i(t)))$. -/
private theorem sum_activeEVs_thresholdRate_eq_min (I : Instance V) (remE : V → ℝ) (t : ℕ)
    (hrem : ∀ i ∈ I.activeEVs t, 0 ≤ remE i) :
    ∑ i ∈ I.activeEVs t, I.thresholdRate remE t (I.sLLFThreshold remE t) i =
      min (I.P t) (∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i)) := by
  rw [← I.thresholdSum_def remE t (I.sLLFThreshold remE t), I.sLLFThreshold_spec remE t,
    I.targetPower_def]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ I.stepCap_of_nonneg (hrem i hi)

/-- Active-EV sum bound extracted from `IsOnlineStepFeasible`. -/
private theorem sum_activeEVs_le_of_isOnlineStepFeasible {I : Instance V} {remE : V → ℝ} {t : ℕ}
    {rHat : V → ℝ} (hhat : I.IsOnlineStepFeasible remE t rHat) :
    ∑ i ∈ I.activeEVs t, rHat i ≤ I.P t := by
  rw [isOnlineStepFeasible_iff] at hhat
  have hsum : ∑ i ∈ I.activeEVs t, rHat i = ∑ i : V, rHat i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [mem_activeEVs_iff] at hi
    exact hhat.2.1 i hi
  rw [hsum]
  exact hhat.2.2

/-- One-step max-min fairness of the `sLLF` threshold rates: if an alternative step-feasible rate
vector `rHat` strictly increases the next-step laxity of some active EV `i`, then some active EV
`j` has strictly smaller next-step laxity than under `rStar`, and at most `i`'s `rStar`-laxity. -/
theorem fairness_maxMin (I : Instance V) (remE : V → ℝ) (t : ℕ)
    (hrem : ∀ i ∈ I.activeEVs t, 0 ≤ remE i)
    (rHat : V → ℝ) (hhat : I.IsOnlineStepFeasible remE t rHat) :
    let rStar := I.thresholdRate remE t (I.sLLFThreshold remE t)
    ∀ i ∈ I.activeEVs t,
      I.nextLaxityOfStep remE t rStar i < I.nextLaxityOfStep remE t rHat i →
      ∃ j ∈ I.activeEVs t,
        I.nextLaxityOfStep remE t rHat j ≤ I.nextLaxityOfStep remE t rStar i ∧
        I.nextLaxityOfStep remE t rHat j < I.nextLaxityOfStep remE t rStar j := by
  intro rStar i hi hlax_lt
  have hact_i := mem_activeEVs_iff.mp hi
  have hhat' := (isOnlineStepFeasible_iff.mp hhat).1
  have hbi := hhat' i hact_i.1 hact_i.2
  have hrate_lt : rStar i < rHat i := by
    rw [I.nextLaxityOfStep_of_lt_d remE rStar hact_i.2,
      I.nextLaxityOfStep_of_lt_d remE rHat hact_i.2] at hlax_lt
    exact (div_lt_div_iff_of_pos_right (I.rBar_pos i)).mp (by linarith)
  have hlt_cap : rStar i < min (I.rBar i) (remE i) :=
    lt_of_lt_of_le hrate_lt (le_min hbi.2.1 hbi.2.2)
  have hL_le_i : I.sLLFThreshold remE t ≤ I.nextLaxityOfStep remE t rStar i :=
    I.threshold_le_nextLaxityOfStep_of_lt_cap remE hi (hrem i hi) hlt_cap
  have hsum_P : ∑ k ∈ I.activeEVs t, rStar k = I.P t := by
    have hsum_min := I.sum_activeEVs_thresholdRate_eq_min remE t hrem
    by_cases hover : I.P t ≤ ∑ k ∈ I.activeEVs t, min (I.rBar k) (remE k)
    · rw [hsum_min, min_eq_left hover]
    · exfalso
      have hsum_eq : ∑ k ∈ I.activeEVs t, rStar k =
          ∑ k ∈ I.activeEVs t, min (I.rBar k) (remE k) := by
        rw [hsum_min, min_eq_right (not_le.mp hover).le]
      have hpoint : ∀ k ∈ I.activeEVs t, rStar k ≤ min (I.rBar k) (remE k) := by
        intro k hk
        rw [← I.stepCap_of_nonneg (hrem k hk)]
        exact I.thresholdRate_le_stepCap remE t _ k
      have heq_i := (Finset.sum_eq_sum_iff_of_le hpoint).mp hsum_eq i hi
      linarith
  have hsum_hat : ∑ k ∈ I.activeEVs t, rHat k ≤ ∑ k ∈ I.activeEVs t, rStar k := by
    rw [hsum_P]
    exact sum_activeEVs_le_of_isOnlineStepFeasible hhat
  have hj_ex : ∃ j ∈ I.activeEVs t, rHat j < rStar j := by
    by_contra hnone
    push Not at hnone
    have hsum_lt : ∑ k ∈ I.activeEVs t, rStar k < ∑ k ∈ I.activeEVs t, rHat k :=
      Finset.sum_lt_sum hnone ⟨i, hi, hrate_lt⟩
    linarith
  rcases hj_ex with ⟨j, hj, hrj_lt⟩
  have hact_j := mem_activeEVs_iff.mp hj
  have hbj := hhat' j hact_j.1 hact_j.2
  have hrj_pos : 0 < rStar j := lt_of_le_of_lt hbj.1 hrj_lt
  have hj_le_L : I.nextLaxityOfStep remE t rStar j ≤ I.sLLFThreshold remE t :=
    I.nextLaxityOfStep_le_threshold_of_pos remE hj (hrem j hj) hrj_pos
  have hj_lax_lt : I.nextLaxityOfStep remE t rHat j < I.nextLaxityOfStep remE t rStar j := by
    rw [I.nextLaxityOfStep_of_lt_d remE rHat hact_j.2,
      I.nextLaxityOfStep_of_lt_d remE rStar hact_j.2]
    have hdiv : rHat j / I.rBar j < rStar j / I.rBar j :=
      div_lt_div_of_pos_right hrj_lt (I.rBar_pos j)
    linarith
  exact ⟨j, hj, le_trans hj_lax_lt.le (le_trans hj_le_L hL_le_i), hj_lax_lt⟩

/-- One-step weighted proportional fairness of the `sLLF` threshold rates when all active EVs have
strictly positive next-step laxity under `rStar`. -/
theorem fairness_weightedProportional (I : Instance V) (remE : V → ℝ) (t : ℕ)
    (hrem : ∀ i ∈ I.activeEVs t, 0 ≤ remE i)
    (rHat : V → ℝ) (hhat : I.IsOnlineStepFeasible remE t rHat)
    (hpos : ∀ i ∈ I.activeEVs t,
      0 < I.nextLaxityOfStep remE t
        (I.thresholdRate remE t (I.sLLFThreshold remE t)) i) :
    let rStar := I.thresholdRate remE t (I.sLLFThreshold remE t)
    ∑ i ∈ I.activeEVs t, I.rBar i *
      ((I.nextLaxityOfStep remE t rHat i - I.nextLaxityOfStep remE t rStar i) /
        I.nextLaxityOfStep remE t rStar i) ≤ 0 := by
  intro rStar
  let L := I.sLLFThreshold remE t
  have hterm_eq : ∀ i ∈ I.activeEVs t,
      I.rBar i *
          ((I.nextLaxityOfStep remE t rHat i - I.nextLaxityOfStep remE t rStar i) /
            I.nextLaxityOfStep remE t rStar i) =
        (rHat i - rStar i) / I.nextLaxityOfStep remE t rStar i := by
    intro i hi
    have hdi := (mem_activeEVs_iff.mp hi).2
    rw [I.nextLaxityOfStep_of_lt_d remE rHat hdi, I.nextLaxityOfStep_of_lt_d remE rStar hdi]
    have hdiff : (I.laxityOfRem remE t i - 1 + rHat i / I.rBar i) -
        (I.laxityOfRem remE t i - 1 + rStar i / I.rBar i) =
        (rHat i - rStar i) / I.rBar i := by ring
    rw [hdiff]
    field_simp [I.rBar_ne_zero i]
  rw [Finset.sum_congr rfl hterm_eq]
  have hsum_min := I.sum_activeEVs_thresholdRate_eq_min remE t hrem
  have hhat' := (isOnlineStepFeasible_iff.mp hhat).1
  by_cases hover : I.P t < ∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i)
  · have hsum_rStar : ∑ i ∈ I.activeEVs t, rStar i = I.P t := by
      rw [hsum_min, min_eq_left hover.le]
    have hsum_rHat : ∑ i ∈ I.activeEVs t, rHat i ≤ I.P t :=
      sum_activeEVs_le_of_isOnlineStepFeasible hhat
    by_cases hP0 : I.P t = 0
    · have hr0 : ∀ i ∈ I.activeEVs t, rStar i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ I.thresholdRate_nonneg remE t L k)).mp
          (by rw [hsum_rStar, hP0])
      have hnn : ∀ k ∈ I.activeEVs t, 0 ≤ rHat k := fun k hk ↦
        (hhat' k (mem_activeEVs_iff.mp hk).1 (mem_activeEVs_iff.mp hk).2).1
      have hh0 : ∀ i ∈ I.activeEVs t, rHat i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
          (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
      exact (Finset.sum_eq_zero fun i hi ↦ by rw [hh0 i hi, hr0 i hi, sub_self, zero_div]).le
    · have hP_pos : 0 < I.P t := lt_of_le_of_ne (I.P_nonneg t) (Ne.symm hP0)
      have hk_ex : ∃ k ∈ I.activeEVs t, 0 < rStar k := by
        by_contra hnone
        push Not at hnone
        have hsum_nonpos : ∑ k ∈ I.activeEVs t, rStar k ≤ 0 := Finset.sum_nonpos hnone
        linarith
      rcases hk_ex with ⟨k₀, hk₀, hrk₀_pos⟩
      have hL_pos : 0 < L :=
        lt_of_lt_of_le (hpos k₀ hk₀)
          (I.nextLaxityOfStep_le_threshold_of_pos remE hk₀ (hrem k₀ hk₀) hrk₀_pos)
      have hterm_le : ∀ i ∈ I.activeEVs t,
          (rHat i - rStar i) / I.nextLaxityOfStep remE t rStar i ≤
            (rHat i - rStar i) / L := by
        intro i hi
        have hli_pos : 0 < I.nextLaxityOfStep remE t rStar i := hpos i hi
        by_cases hle : rHat i ≤ rStar i
        · by_cases hr0 : rStar i = 0
          · have hbi := hhat' i (mem_activeEVs_iff.mp hi).1 (mem_activeEVs_iff.mp hi).2
            have hrHat0 : rHat i = 0 := le_antisymm (hr0 ▸ hle) hbi.1
            rw [hr0, hrHat0, sub_self, zero_div, zero_div]
          · have hr_pos : 0 < rStar i :=
              lt_of_le_of_ne (I.thresholdRate_nonneg remE t L i) (Ne.symm hr0)
            have hli_le_L : I.nextLaxityOfStep remE t rStar i ≤ L :=
              I.nextLaxityOfStep_le_threshold_of_pos remE hi (hrem i hi) hr_pos
            have hinv : L⁻¹ ≤ (I.nextLaxityOfStep remE t rStar i)⁻¹ :=
              inv_anti₀ hli_pos hli_le_L
            have hneg_le : -(rHat i - rStar i) / L ≤
                -(rHat i - rStar i) / I.nextLaxityOfStep remE t rStar i := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left hinv (by linarith)
            linarith [neg_div L (rHat i - rStar i),
              neg_div (I.nextLaxityOfStep remE t rStar i) (rHat i - rStar i)]
        · have hlt : rStar i < rHat i := not_le.mp hle
          have hbi := hhat' i (mem_activeEVs_iff.mp hi).1 (mem_activeEVs_iff.mp hi).2
          have hlt_cap : rStar i < min (I.rBar i) (remE i) :=
            lt_of_lt_of_le hlt (le_min hbi.2.1 hbi.2.2)
          have hL_le : L ≤ I.nextLaxityOfStep remE t rStar i :=
            I.threshold_le_nextLaxityOfStep_of_lt_cap remE hi (hrem i hi) hlt_cap
          exact div_le_div_of_nonneg_left (by linarith) hL_pos hL_le
      have hsum_le : ∑ i ∈ I.activeEVs t,
            (rHat i - rStar i) / I.nextLaxityOfStep remE t rStar i ≤
          (∑ i ∈ I.activeEVs t, (rHat i - rStar i)) / L := by
        calc
          ∑ i ∈ I.activeEVs t, (rHat i - rStar i) / I.nextLaxityOfStep remE t rStar i
            ≤ ∑ i ∈ I.activeEVs t, (rHat i - rStar i) / L := Finset.sum_le_sum hterm_le
          _ = (∑ i ∈ I.activeEVs t, (rHat i - rStar i)) / L := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
      have hnum_nonpos : ∑ i ∈ I.activeEVs t, (rHat i - rStar i) ≤ 0 := by
        rw [Finset.sum_sub_distrib]
        linarith
      exact le_trans hsum_le (div_nonpos_of_nonpos_of_nonneg hnum_nonpos hL_pos.le)
  · have hleP : ∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i) ≤ I.P t := not_lt.mp hover
    have hsum_eq : ∑ i ∈ I.activeEVs t, rStar i =
        ∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i) := by
      rw [hsum_min, min_eq_right hleP]
    have hpoint : ∀ i ∈ I.activeEVs t, rStar i ≤ min (I.rBar i) (remE i) := by
      intro i hi
      rw [← I.stepCap_of_nonneg (hrem i hi)]
      exact I.thresholdRate_le_stepCap remE t L i
    have hrStar_cap : ∀ i ∈ I.activeEVs t, rStar i = min (I.rBar i) (remE i) :=
      fun i hi ↦ (Finset.sum_eq_sum_iff_of_le hpoint).mp hsum_eq i hi
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hbi := hhat' i (mem_activeEVs_iff.mp hi).1 (mem_activeEVs_iff.mp hi).2
    have hr_le : rHat i ≤ rStar i := by
      rw [hrStar_cap i hi]
      exact le_min hbi.2.1 hbi.2.2
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hpos i hi).le

/-- Corollary 2 (one-step fairness): the `sLLF` threshold rate vector is both max-min fair and
(when next-step laxities are positive) weighted proportionally fair among active EVs. -/
theorem corollary_fairness (I : Instance V) (remE : V → ℝ) (t : ℕ)
    (hrem : ∀ i ∈ I.activeEVs t, 0 ≤ remE i)
    (rHat : V → ℝ) (hhat : I.IsOnlineStepFeasible remE t rHat) :
    let rStar := I.thresholdRate remE t (I.sLLFThreshold remE t)
    (∀ i ∈ I.activeEVs t,
      I.nextLaxityOfStep remE t rStar i < I.nextLaxityOfStep remE t rHat i →
      ∃ j ∈ I.activeEVs t,
        I.nextLaxityOfStep remE t rHat j ≤ I.nextLaxityOfStep remE t rStar i ∧
        I.nextLaxityOfStep remE t rHat j < I.nextLaxityOfStep remE t rStar j) ∧
    ((∀ i ∈ I.activeEVs t, 0 < I.nextLaxityOfStep remE t rStar i) →
      ∑ i ∈ I.activeEVs t, I.rBar i *
        ((I.nextLaxityOfStep remE t rHat i - I.nextLaxityOfStep remE t rStar i) /
          I.nextLaxityOfStep remE t rStar i) ≤ 0) :=
  ⟨I.fairness_maxMin remE t hrem rHat hhat,
    fun hpos ↦ I.fairness_weightedProportional remE t hrem rHat hhat hpos⟩

/-- The `sLLF` threshold rate vector maximizes the minimum next-step laxity among all
step-feasible rate vectors. -/
theorem sLLF_maximizes_min_laxity (I : Instance V) (remE : V → ℝ) (t : ℕ)
    (hne : (I.activeEVs t).Nonempty) (hrem : ∀ i ∈ I.activeEVs t, 0 ≤ remE i)
    (rHat : V → ℝ) (hhat : I.IsOnlineStepFeasible remE t rHat) :
    let rStar := I.thresholdRate remE t (I.sLLFThreshold remE t)
    (I.activeEVs t).inf' hne (I.nextLaxityOfStep remE t rHat) ≤
      (I.activeEVs t).inf' hne (I.nextLaxityOfStep remE t rStar) := by
  intro rStar
  rcases Finset.exists_mem_eq_inf' hne (I.nextLaxityOfStep remE t rStar) with ⟨i, hi, hmin⟩
  rw [hmin]
  by_cases hlt : I.nextLaxityOfStep remE t rStar i < I.nextLaxityOfStep remE t rHat i
  · rcases I.fairness_maxMin remE t hrem rHat hhat i hi hlt with ⟨j, hj, hjle, _⟩
    exact le_trans (Finset.inf'_le (I.nextLaxityOfStep remE t rHat) hj) hjle
  · exact le_trans (Finset.inf'_le (I.nextLaxityOfStep remE t rHat) hi) (not_lt.mp hlt)

end Fairness

end Instance

section TrajectoryFairness

variable {V : Type*} [Fintype V]

private theorem nextLaxityOfStep_sLLF_eq (I : Instance V) (t : ℕ) (k : V) :
    I.nextLaxityOfStep (fun m ↦ I.remEnergy (sLLF.run I) m t) t
        (I.thresholdRate (fun m ↦ I.remEnergy (sLLF.run I) m t) t
          (I.sLLFThreshold (fun m ↦ I.remEnergy (sLLF.run I) m t) t)) k =
      I.laxity (sLLF.run I) k (t + 1) := by
  have hrun : (fun m ↦ sLLF.run I m t) =
      I.thresholdRate (fun m ↦ I.remEnergy (sLLF.run I) m t) t
        (I.sLLFThreshold (fun m ↦ I.remEnergy (sLLF.run I) m t) t) := by
    ext m
    rw [sLLF_run_eq_thresholdRate, Instance.sLLFRunThreshold_def]
  rw [← hrun, I.nextLaxityOfStep_eq_laxity_succ]

/-- Trajectory specialization of `Instance.fairness_maxMin` along `sLLF.run I`. -/
theorem sLLF_maxMin_fair (I : Instance V) (t : ℕ) (rHat : V → ℝ)
    (hhat : I.IsOnlineStepFeasible (fun k ↦ I.remEnergy (sLLF.run I) k t) t rHat)
    {i : V} (hi : i ∈ I.activeEVs t)
    (hlt : I.laxity (sLLF.run I) i (t + 1) <
      I.nextLaxityOfStep (fun k ↦ I.remEnergy (sLLF.run I) k t) t rHat i) :
    ∃ j ∈ I.activeEVs t,
      I.nextLaxityOfStep (fun k ↦ I.remEnergy (sLLF.run I) k t) t rHat j ≤
        I.laxity (sLLF.run I) i (t + 1) ∧
      I.nextLaxityOfStep (fun k ↦ I.remEnergy (sLLF.run I) k t) t rHat j <
        I.laxity (sLLF.run I) j (t + 1) := by
  have hlax := fun k ↦ nextLaxityOfStep_sLLF_eq I t k
  have hres := I.fairness_maxMin (fun k ↦ I.remEnergy (sLLF.run I) k t) t
    (fun k _ ↦ remEnergy_sLLF_nonneg I k t) rHat hhat i hi (by simpa only [hlax i] using hlt)
  simpa only [hlax] using hres

/-- Trajectory specialization of `Instance.fairness_weightedProportional` along `sLLF.run I`. -/
theorem sLLF_weightedProportional_fair (I : Instance V) (t : ℕ) (rHat : V → ℝ)
    (hhat : I.IsOnlineStepFeasible (fun k ↦ I.remEnergy (sLLF.run I) k t) t rHat)
    (hpos : ∀ i ∈ I.activeEVs t, 0 < I.laxity (sLLF.run I) i (t + 1)) :
    ∑ i ∈ I.activeEVs t, I.rBar i *
      ((I.nextLaxityOfStep (fun k ↦ I.remEnergy (sLLF.run I) k t) t rHat i -
          I.laxity (sLLF.run I) i (t + 1)) /
        I.laxity (sLLF.run I) i (t + 1)) ≤ 0 := by
  have hlax := fun k ↦ nextLaxityOfStep_sLLF_eq I t k
  have hres := I.fairness_weightedProportional (fun k ↦ I.remEnergy (sLLF.run I) k t) t
    (fun k _ ↦ remEnergy_sLLF_nonneg I k t) rHat hhat
    (fun i hi ↦ by simpa only [hlax i] using hpos i hi)
  simpa only [hlax] using hres

/-- Trajectory specialization of `Instance.sLLF_maximizes_min_laxity` along `sLLF.run I`. -/
theorem sLLF_maximizes_min_laxity_run (I : Instance V) (t : ℕ)
    (hne : (I.activeEVs t).Nonempty) (rHat : V → ℝ)
    (hhat : I.IsOnlineStepFeasible (fun k ↦ I.remEnergy (sLLF.run I) k t) t rHat) :
    (I.activeEVs t).inf' hne
        (I.nextLaxityOfStep (fun k ↦ I.remEnergy (sLLF.run I) k t) t rHat) ≤
      (I.activeEVs t).inf' hne (fun i ↦ I.laxity (sLLF.run I) i (t + 1)) := by
  have hres := I.sLLF_maximizes_min_laxity (fun k ↦ I.remEnergy (sLLF.run I) k t) t hne
    (fun k _ ↦ remEnergy_sLLF_nonneg I k t) rHat hhat
  have hlax_fun :
      I.nextLaxityOfStep (fun k ↦ I.remEnergy (sLLF.run I) k t) t
          (I.thresholdRate (fun k ↦ I.remEnergy (sLLF.run I) k t) t
            (I.sLLFThreshold (fun k ↦ I.remEnergy (sLLF.run I) k t) t)) =
        fun i ↦ I.laxity (sLLF.run I) i (t + 1) :=
    funext (nextLaxityOfStep_sLLF_eq I t)
  simpa only [hlax_fun] using hres

end TrajectoryFairness

section Impossibility

/-- First counterexample instance for online impossibility: EV 2 arrives at `t = 1` with tight
deadline `d 2 = 2`, forcing EV 0 to receive its entire unit demand at `t = 0`. -/
private def impossibilityInst1 : Instance (Fin 3) where
  T := 4
  a := ![0, 0, 1]
  d := ![2, 4, 2]
  e := ![1, 2, 1]
  rBar := ![1, 1, 1]
  P := fun _ ↦ 1
  rBarMin := 1
  rBarMax := 1
  PMin := 0
  PMax := 2
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le _ := by norm_num
  le_PMax _ := by norm_num

/-- Second counterexample instance sharing identical prefix information at `t = 0`: power jumps
to `2` at `t = 1` and drops to `0` thereafter, forcing EV 1 to charge `1` at `t = 0`. -/
private def impossibilityInst2 : Instance (Fin 3) where
  T := 4
  a := ![0, 0, 1]
  d := ![2, 4, 2]
  e := ![1, 2, 0]
  rBar := ![1, 1, 1]
  P := fun t ↦ if t = 0 then 1 else if t = 1 then 2 else 0
  rBarMin := 1
  rBarMax := 1
  PMin := 0
  PMax := 2
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le t := by split_ifs <;> norm_num
  le_PMax t := by split_ifs <;> norm_num

private theorem impossibilityInst1_offlineFeasible : impossibilityInst1.IsOfflineFeasible := by
  let r : Fin 3 → ℕ → ℝ := fun i t ↦
    match i with
    | ⟨0, _⟩ => if t = 0 then 1 else 0
    | ⟨1, _⟩ => if t = 2 ∨ t = 3 then 1 else 0
    | ⟨2, _⟩ => if t = 1 then 1 else 0
  rw [Instance.isOfflineFeasible_iff]
  refine ⟨r, Instance.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Instance.rateConstrained_iff]
    refine ⟨fun i t hai hdi ↦ ?_, fun i t hna ↦ ?_⟩
    · fin_cases i <;> dsimp [r, impossibilityInst1] at hai hdi ⊢ <;> split_ifs <;> norm_num
    · fin_cases i <;> dsimp [r, impossibilityInst1] at hna ⊢ <;>
        split_ifs <;> first | rfl | omega
  · rw [Instance.powerConstrained_iff]
    intro t ht
    rw [Instance.mem_timeHorizon_iff] at ht
    dsimp [impossibilityInst1] at ht ⊢
    rw [Fin.sum_univ_three]
    dsimp [r]
    interval_cases t <;> norm_num
  · rw [Instance.energyConstrained_iff]
    intro i
    rw [Instance.timeHorizon_def]
    dsimp [impossibilityInst1]
    have hIic : Finset.Iic 4 = {0, 1, 2, 3, 4} := by decide
    rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases i <;> dsimp [r] <;> norm_num

private theorem impossibilityInst2_offlineFeasible : impossibilityInst2.IsOfflineFeasible := by
  let r : Fin 3 → ℕ → ℝ := fun i t ↦
    match i with
    | ⟨0, _⟩ => if t = 1 then 1 else 0
    | ⟨1, _⟩ => if t = 0 ∨ t = 1 then 1 else 0
    | ⟨2, _⟩ => 0
  rw [Instance.isOfflineFeasible_iff]
  refine ⟨r, Instance.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Instance.rateConstrained_iff]
    refine ⟨fun i t hai hdi ↦ ?_, fun i t hna ↦ ?_⟩
    · fin_cases i <;> dsimp [r, impossibilityInst2] at hai hdi ⊢ <;>
        (try split_ifs) <;> norm_num
    · fin_cases i
      · dsimp [r, impossibilityInst2] at hna ⊢; split_ifs <;> first | rfl | omega
      · dsimp [r, impossibilityInst2] at hna ⊢; split_ifs <;> first | rfl | omega
      · rfl
  · rw [Instance.powerConstrained_iff]
    intro t ht
    rw [Instance.mem_timeHorizon_iff] at ht
    dsimp [impossibilityInst2] at ht ⊢
    rw [Fin.sum_univ_three]
    dsimp [r]
    interval_cases t <;> norm_num
  · rw [Instance.energyConstrained_iff]
    intro i
    rw [Instance.timeHorizon_def]
    dsimp [impossibilityInst2]
    have hIic : Finset.Iic 4 = {0, 1, 2, 3, 4} := by decide
    rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases i <;> dsimp [r] <;> norm_num

/-- No causal online charging algorithm can be feasible on every offline-feasible EV charging
instance. -/
theorem not_exists_universally_feasible_onlineAlgorithm :
    ¬ ∃ A : OnlineAlgorithm (Fin 3),
      ∀ I : Instance (Fin 3), I.IsOfflineFeasible → A.IsFeasibleOn I := by
  rintro ⟨A, hA⟩
  have hf1 : impossibilityInst1.IsFeasibleSchedule (A.run impossibilityInst1) :=
    OnlineAlgorithm.isFeasibleOn_iff.mp (hA impossibilityInst1 impossibilityInst1_offlineFeasible)
  have hf2 : impossibilityInst2.IsFeasibleSchedule (A.run impossibilityInst2) :=
    OnlineAlgorithm.isFeasibleOn_iff.mp (hA impossibilityInst2 impossibilityInst2_offlineFeasible)
  have hagree : A.run impossibilityInst1 0 0 = A.run impossibilityInst2 0 0 := by
    refine A.run_eq_of_agree_upto ?_ ?_ ?_ 0 le_rfl 0
    · intro τ hτ
      obtain rfl := Nat.le_zero.mp hτ
      simp [impossibilityInst1, impossibilityInst2]
    · intro i τ _
      fin_cases i <;> simp [impossibilityInst1, impossibilityInst2]
    · intro i hi
      fin_cases i
      · simp [impossibilityInst1, impossibilityInst2]
      · simp [impossibilityInst1, impossibilityInst2]
      · exfalso
        dsimp [impossibilityInst1] at hi
        omega
  -- On impossibilityInst1, EV 2 forces r 0 1 = 0, so r 0 0 = 1.
  have hr1_eq : A.run impossibilityInst1 0 0 = 1 := by
    have hrc := hf1.rateConstrained
    have hpc := hf1.powerConstrained
    have hec := hf1.energyConstrained
    rw [Instance.powerConstrained_iff] at hpc
    rw [Instance.energyConstrained_iff] at hec
    have he2 : A.run impossibilityInst1 2 1 = 1 := by
      have hsum := hec 2
      rw [impossibilityInst1.sum_timeHorizon_eq_sum_Ico hrc 2] at hsum
      have hico : Finset.Ico (impossibilityInst1.a 2) (impossibilityInst1.d 2) = {1} := by decide
      rw [hico, Finset.sum_singleton] at hsum
      simpa [impossibilityInst1] using hsum
    have hp1 : ∑ i : Fin 3, A.run impossibilityInst1 i 1 ≤ 1 :=
      hpc 1 (Instance.mem_timeHorizon_iff.mpr (by decide))
    rw [Fin.sum_univ_three] at hp1
    have h01 : A.run impossibilityInst1 0 1 = 0 :=
      by linarith [impossibilityInst1.rate_nonneg hrc 0 1, impossibilityInst1.rate_nonneg hrc 1 1]
    have he0 := hec 0
    rw [impossibilityInst1.sum_timeHorizon_eq_sum_Ico hrc 0] at he0
    have hico0 : Finset.Ico (impossibilityInst1.a 0) (impossibilityInst1.d 0) = {0, 1} := by
      decide
    rw [hico0, Finset.sum_pair (by decide)] at he0
    have he0' : A.run impossibilityInst1 0 0 + A.run impossibilityInst1 0 1 = 1 := by
      simpa [impossibilityInst1] using he0
    linarith
  -- On impossibilityInst2, P t = 0 for t ≥ 2 forces EV 1 to charge 1 at t = 0, so r 0 0 = 0.
  have hr2_eq : A.run impossibilityInst2 0 0 = 0 := by
    have hrc := hf2.rateConstrained
    have hpc := hf2.powerConstrained
    have hec := hf2.energyConstrained
    rw [Instance.powerConstrained_iff] at hpc
    rw [Instance.energyConstrained_iff] at hec
    have hzero : ∀ t, 2 ≤ t → t ≤ 4 → A.run impossibilityInst2 1 t = 0 := by
      intro t ht2 ht4
      have hp := hpc t (Instance.mem_timeHorizon_iff.mpr ht4)
      have hp0 : impossibilityInst2.P t = 0 := by
        dsimp [impossibilityInst2]
        split_ifs <;> first | omega | rfl
      rw [Fin.sum_univ_three, hp0] at hp
      linarith [impossibilityInst2.rate_nonneg hrc 0 t,
        impossibilityInst2.rate_nonneg hrc 1 t, impossibilityInst2.rate_nonneg hrc 2 t]
    have he1 := hec 1
    have he1_eq : impossibilityInst2.e 1 = 2 := by simp [impossibilityInst2]
    have hhor : impossibilityInst2.timeHorizon = {0, 1, 2, 3, 4} := by
      rw [Instance.timeHorizon_def]
      change Finset.Iic 4 = {0, 1, 2, 3, 4}
      decide
    rw [hhor, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      he1_eq] at he1
    have hr12 := hzero 2 (by decide) (by decide)
    have hr13 := hzero 3 (by decide) (by decide)
    have hr14 := hzero 4 (by decide) (by decide)
    have hle10 : A.run impossibilityInst2 1 0 ≤ 1 := by
      simpa [impossibilityInst2] using impossibilityInst2.rate_le_rBar hrc 1 0
    have hle11 : A.run impossibilityInst2 1 1 ≤ 1 := by
      simpa [impossibilityInst2] using impossibilityInst2.rate_le_rBar hrc 1 1
    have hr10 : A.run impossibilityInst2 1 0 = 1 := by linarith
    have hp0 : ∑ i : Fin 3, A.run impossibilityInst2 i 0 ≤ 1 := by
      simpa [impossibilityInst2] using hpc 0 impossibilityInst2.zero_mem_timeHorizon
    rw [Fin.sum_univ_three] at hp0
    linarith [impossibilityInst2.rate_nonneg hrc 0 0, impossibilityInst2.rate_nonneg hrc 2 0]
  linarith

end Impossibility

section FootnoteOscillation

/-- Two-EV instance from footnote `\label{FN:LLF_ossi}`: $T = 2$, $a = (0, 0)$, $d = (2, 2)$,
$e = (3/4, 5/4)$, $\bar{r} = (1, 1)$, and $P(t) = 1$, giving initial laxities $\ell_0(0) = 1.25$
and $\ell_1(0) = 0.75$. -/
noncomputable def footnoteOscillationInstance : Instance (Fin 2) where
  T := 2
  a := ![0, 0]
  d := ![2, 2]
  e := ![3 / 4, 5 / 4]
  rBar := ![1, 1]
  P := fun _ ↦ 1
  rBarMin := 1
  rBarMax := 1
  PMin := 1
  PMax := 1
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le _ := by norm_num
  le_PMax _ := by norm_num

@[simp]
theorem footnoteOscillationInstance_T : footnoteOscillationInstance.T = 2 := by rfl

@[simp]
theorem footnoteOscillationInstance_a (i : Fin 2) :
    footnoteOscillationInstance.a i = 0 := by
  fin_cases i <;> rfl

@[simp]
theorem footnoteOscillationInstance_d (i : Fin 2) :
    footnoteOscillationInstance.d i = 2 := by
  fin_cases i <;> rfl

@[simp]
theorem footnoteOscillationInstance_rBar (i : Fin 2) :
    footnoteOscillationInstance.rBar i = 1 := by
  fin_cases i <;> rfl

@[simp]
theorem footnoteOscillationInstance_P (t : ℕ) :
    footnoteOscillationInstance.P t = 1 := by rfl

theorem footnoteOscillationInstance_e_zero : footnoteOscillationInstance.e 0 = 3 / 4 := by rfl

theorem footnoteOscillationInstance_e_one : footnoteOscillationInstance.e 1 = 5 / 4 := by rfl

/-- Initial laxities on `footnoteOscillationInstance` are $\ell_0(0) = 5/4 = 1.25$ and
$\ell_1(0) = 3/4 = 0.75$ under every schedule. -/
theorem footnoteOscillationInstance_laxity_zero (r : Fin 2 → ℕ → ℝ) :
    footnoteOscillationInstance.laxity r 0 0 = 5 / 4 ∧
    footnoteOscillationInstance.laxity r 1 0 = 3 / 4 := by
  simp only [Instance.laxity_eq, Instance.remEnergy_zero, footnoteOscillationInstance_d,
    footnoteOscillationInstance_rBar]
  norm_num [footnoteOscillationInstance_e_zero, footnoteOscillationInstance_e_one]

/-- Exact `sLLF.run` charging rates and laxities on `footnoteOscillationInstance`:
at $t = 0$, $r_0(0) = 1/4, r_1(0) = 3/4$ equalizing laxities $\ell_0(1) = \ell_1(1) = 1/2$;
at $t = 1$, $r_0(1) = 1/2, r_1(1) = 1/2$; and $0$ for $t \ge 2$. -/
theorem sLLF_run_footnoteOscillationInstance :
    let I := footnoteOscillationInstance
    sLLF.run I 0 0 = 1 / 4 ∧ sLLF.run I 1 0 = 3 / 4 ∧
    sLLF.run I 0 1 = 1 / 2 ∧ sLLF.run I 1 1 = 1 / 2 ∧
    (∀ i, ∀ t, 2 ≤ t → sLLF.run I i t = 0) ∧
    I.laxity (sLLF.run I) 0 1 = 1 / 2 ∧
    I.laxity (sLLF.run I) 1 1 = 1 / 2 := by
  intro I
  have hact0 : I.activeEVs 0 = Finset.univ := by ext i; simp [I, Instance.mem_activeEVs_iff]
  have hact1 : I.activeEVs 1 = Finset.univ := by ext i; simp [I, Instance.mem_activeEVs_iff]
  let rem0 : Fin 2 → ℝ := fun i ↦ I.remEnergy (sLLF.run I) i 0
  have hrem0_0 : rem0 0 = 3 / 4 := by
    dsimp [rem0]; rw [I.remEnergy_zero]; exact footnoteOscillationInstance_e_zero
  have hrem0_1 : rem0 1 = 5 / 4 := by
    dsimp [rem0]; rw [I.remEnergy_zero]; exact footnoteOscillationInstance_e_one
  have hcap0_0 : I.stepCap rem0 0 = 3 / 4 := by
    rw [I.stepCap_of_nonneg (by linarith [hrem0_0]), footnoteOscillationInstance_rBar, hrem0_0]
    norm_num
  have hcap0_1 : I.stepCap rem0 1 = 1 := by
    rw [I.stepCap_of_nonneg (by linarith [hrem0_1]), footnoteOscillationInstance_rBar, hrem0_1]
    norm_num
  have hr0_0 : I.thresholdRate rem0 0 (1 / 2) 0 = 1 / 4 := by
    rw [I.thresholdRate_of_active rem0 (1 / 2) (by simp [I]), hcap0_0,
      Instance.laxityOfRem_apply, footnoteOscillationInstance_d,
      footnoteOscillationInstance_rBar, hrem0_0, clampRate_def]
    norm_num
  have hr0_1 : I.thresholdRate rem0 0 (1 / 2) 1 = 3 / 4 := by
    rw [I.thresholdRate_of_active rem0 (1 / 2) (by simp [I]), hcap0_1,
      Instance.laxityOfRem_apply, footnoteOscillationInstance_d,
      footnoteOscillationInstance_rBar, hrem0_1, clampRate_def]
    norm_num
  have hsum0 : I.thresholdSum rem0 0 (I.sLLFRunThreshold 0) =
      I.thresholdSum rem0 0 (1 / 2) := by
    rw [Instance.sLLFRunThreshold_def, I.sLLFThreshold_spec rem0 0, I.targetPower_def,
      I.thresholdSum_def, hact0, Fin.sum_univ_two, Fin.sum_univ_two,
      hcap0_0, hcap0_1, hr0_0, hr0_1, footnoteOscillationInstance_P]
    norm_num
  have hr00 : sLLF.run I 0 0 = 1 / 4 := by
    rw [sLLF_run_eq_thresholdRate, I.thresholdRate_unique rem0 0 hsum0 0, hr0_0]
  have hr10 : sLLF.run I 1 0 = 3 / 4 := by
    rw [sLLF_run_eq_thresholdRate, I.thresholdRate_unique rem0 0 hsum0 1, hr0_1]
  have hlax10 : I.laxity (sLLF.run I) 0 1 = 1 / 2 := by
    rw [I.laxity_succ_of_lt_d (sLLF.run I) 0 (by simp [I]),
      (footnoteOscillationInstance_laxity_zero (sLLF.run I)).1, hr00,
      footnoteOscillationInstance_rBar]
    norm_num
  have hlax11 : I.laxity (sLLF.run I) 1 1 = 1 / 2 := by
    rw [I.laxity_succ_of_lt_d (sLLF.run I) 1 (by simp [I]),
      (footnoteOscillationInstance_laxity_zero (sLLF.run I)).2, hr10,
      footnoteOscillationInstance_rBar]
    norm_num
  let rem1 : Fin 2 → ℝ := fun i ↦ I.remEnergy (sLLF.run I) i 1
  have hrem1_0 : rem1 0 = 1 / 2 := by
    dsimp [rem1]
    rw [I.remEnergy_succ, I.remEnergy_zero, footnoteOscillationInstance_e_zero, hr00]
    norm_num
  have hrem1_1 : rem1 1 = 1 / 2 := by
    dsimp [rem1]
    rw [I.remEnergy_succ, I.remEnergy_zero, footnoteOscillationInstance_e_one, hr10]
    norm_num
  have hcap1_0 : I.stepCap rem1 0 = 1 / 2 := by
    rw [I.stepCap_of_nonneg (by linarith [hrem1_0]), footnoteOscillationInstance_rBar, hrem1_0]
    norm_num
  have hcap1_1 : I.stepCap rem1 1 = 1 / 2 := by
    rw [I.stepCap_of_nonneg (by linarith [hrem1_1]), footnoteOscillationInstance_rBar, hrem1_1]
    norm_num
  have hr1_0 : I.thresholdRate rem1 1 0 0 = 1 / 2 := by
    rw [I.thresholdRate_of_active rem1 0 (by simp [I]), hcap1_0,
      ← I.laxity_def (sLLF.run I) 0 1, hlax10, footnoteOscillationInstance_rBar, clampRate_def]
    norm_num
  have hr1_1 : I.thresholdRate rem1 1 0 1 = 1 / 2 := by
    rw [I.thresholdRate_of_active rem1 0 (by simp [I]), hcap1_1,
      ← I.laxity_def (sLLF.run I) 1 1, hlax11, footnoteOscillationInstance_rBar, clampRate_def]
    norm_num
  have hsum1 : I.thresholdSum rem1 1 (I.sLLFRunThreshold 1) = I.thresholdSum rem1 1 0 := by
    rw [Instance.sLLFRunThreshold_def, I.sLLFThreshold_spec rem1 1, I.targetPower_def,
      I.thresholdSum_def, hact1, Fin.sum_univ_two, Fin.sum_univ_two,
      hcap1_0, hcap1_1, hr1_0, hr1_1, footnoteOscillationInstance_P]
    norm_num
  have hr01 : sLLF.run I 0 1 = 1 / 2 := by
    rw [sLLF_run_eq_thresholdRate, I.thresholdRate_unique rem1 1 hsum1 0, hr1_0]
  have hr11 : sLLF.run I 1 1 = 1 / 2 := by
    rw [sLLF_run_eq_thresholdRate, I.thresholdRate_unique rem1 1 hsum1 1, hr1_1]
  have hr_ge2 : ∀ i, ∀ t, 2 ≤ t → sLLF.run I i t = 0 := by
    intro i t ht
    refine sLLF_run_of_not_mem_activeEVs I ?_
    rw [Instance.mem_activeEVs_iff, footnoteOscillationInstance_d]
    omega
  exact ⟨hr00, hr10, hr01, hr11, hr_ge2, hlax10, hlax11⟩

/-- `sLLF` is feasible on `footnoteOscillationInstance`. -/
theorem sLLF_isFeasibleOn_footnoteOscillationInstance :
    sLLF.IsFeasibleOn footnoteOscillationInstance := by
  rcases sLLF_run_footnoteOscillationInstance with ⟨hr00, hr10, hr01, hr11, hrge2, _, _⟩
  rw [OnlineAlgorithm.isFeasibleOn_iff, Instance.isFeasibleSchedule_iff]
  refine ⟨sLLF_rateConstrained _, sLLF_powerConstrained _, ?_⟩
  rw [Instance.energyConstrained_iff]
  intro i
  have hIic : footnoteOscillationInstance.timeHorizon = {0, 1, 2} := by
    rw [Instance.timeHorizon_def, footnoteOscillationInstance_T]
    decide
  rw [hIic]
  have hsum : ∀ f : ℕ → ℝ, ∑ t ∈ ({0, 1, 2} : Finset ℕ), f t = f 0 + f 1 + f 2 := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum]
  fin_cases i
  · dsimp
    rw [hr00, hr01, hrge2 0 2 le_rfl, footnoteOscillationInstance_e_zero]
    norm_num
  · dsimp
    rw [hr10, hr11, hrge2 1 2 le_rfl, footnoteOscillationInstance_e_one]
    norm_num

/-- Alternating charging trajectory `(0, 1), (1, 0), 0, ...` illustrating LLF oscillation from
footnote `\label{FN:LLF_ossi}`. -/
def llfOscillationTrajectory (i : Fin 2) (t : ℕ) : ℝ :=
  if t = 0 then (if i = 1 then 1 else 0)
  else if t = 1 then (if i = 0 then 1 else 0)
  else 0

theorem llfOscillationTrajectory_def (i : Fin 2) (t : ℕ) :
    llfOscillationTrajectory i t =
      if t = 0 then (if i = 1 then 1 else 0)
      else if t = 1 then (if i = 0 then 1 else 0)
      else 0 := by rfl

/-- Comparison on `footnoteOscillationInstance`: the alternating LLF schedule `(0, 1), (1, 0)`
switches between `0` and `1`, fails monotonicity, reverses the relative laxity order, and is
infeasible (`ℓ₁(2) = -1/4 < 0`), whereas `sLLF` keeps positive rates `(1/4, 3/4), (1/2, 1/2)`,
equalizes laxities at `t = 1`, and is feasible. -/
theorem llfOscillationComparison :
    let I := footnoteOscillationInstance
    (llfOscillationTrajectory 0 0 = 0 ∧ llfOscillationTrajectory 1 0 = 1 ∧
      llfOscillationTrajectory 0 1 = 1 ∧ llfOscillationTrajectory 1 1 = 0) ∧
    (¬ Monotone (llfOscillationTrajectory 0) ∧ ¬ Antitone (llfOscillationTrajectory 0) ∧
      ¬ Monotone (llfOscillationTrajectory 1)) ∧
    (I.laxity llfOscillationTrajectory 1 0 < I.laxity llfOscillationTrajectory 0 0 ∧
      I.laxity llfOscillationTrajectory 0 1 < I.laxity llfOscillationTrajectory 1 1) ∧
    ¬ I.IsFeasibleSchedule llfOscillationTrajectory ∧
    (sLLF.run I 0 0 = 1 / 4 ∧ sLLF.run I 1 0 = 3 / 4 ∧
      sLLF.run I 0 1 = 1 / 2 ∧ sLLF.run I 1 1 = 1 / 2 ∧
      (∀ i, ∀ t < 2, 0 < sLLF.run I i t) ∧
      I.laxity (sLLF.run I) 0 1 = I.laxity (sLLF.run I) 1 1 ∧
      sLLF.IsFeasibleOn I) := by
  intro I
  have hvals : llfOscillationTrajectory 0 0 = 0 ∧ llfOscillationTrajectory 1 0 = 1 ∧
      llfOscillationTrajectory 0 1 = 1 ∧ llfOscillationTrajectory 1 1 = 0 := by
    simp [llfOscillationTrajectory_def]
  have hval02 : llfOscillationTrajectory 0 2 = 0 := by
    simp [llfOscillationTrajectory_def]
  have hnonmono : ¬ Monotone (llfOscillationTrajectory 0) ∧
      ¬ Antitone (llfOscillationTrajectory 0) ∧ ¬ Monotone (llfOscillationTrajectory 1) := by
    refine ⟨fun hm ↦ ?_, fun ha ↦ ?_, fun hm ↦ ?_⟩
    · have := hm (show (1 : ℕ) ≤ 2 by decide)
      linarith [hvals.2.2.1, hval02]
    · have := ha (show (0 : ℕ) ≤ 1 by decide)
      linarith [hvals.1, hvals.2.2.1]
    · have := hm (show (0 : ℕ) ≤ 1 by decide)
      linarith [hvals.2.1, hvals.2.2.2]
  have hlax0 := footnoteOscillationInstance_laxity_zero llfOscillationTrajectory
  have hlax00 : I.laxity llfOscillationTrajectory 0 0 = 5 / 4 := hlax0.1
  have hlax01 : I.laxity llfOscillationTrajectory 1 0 = 3 / 4 := hlax0.2
  have hlax10 : I.laxity llfOscillationTrajectory 0 1 = 1 / 4 := by
    rw [I.laxity_succ_of_lt_d llfOscillationTrajectory 0 (by simp [I]), hlax00, hvals.1,
      footnoteOscillationInstance_rBar]
    norm_num
  have hlax11 : I.laxity llfOscillationTrajectory 1 1 = 3 / 4 := by
    rw [I.laxity_succ_of_lt_d llfOscillationTrajectory 1 (by simp [I]), hlax01, hvals.2.1,
      footnoteOscillationInstance_rBar]
    norm_num
  have hflip : I.laxity llfOscillationTrajectory 1 0 < I.laxity llfOscillationTrajectory 0 0 ∧
      I.laxity llfOscillationTrajectory 0 1 < I.laxity llfOscillationTrajectory 1 1 :=
    ⟨by linarith, by linarith⟩
  have hinfeas : ¬ I.IsFeasibleSchedule llfOscillationTrajectory := by
    intro hf
    have hnn := I.laxity_nonneg_of_isFeasibleSchedule hf 1 2
    have hl2 : I.laxity llfOscillationTrajectory 1 2 = -1 / 4 := by
      rw [I.laxity_succ_of_lt_d llfOscillationTrajectory 1 (by simp [I]), hlax11, hvals.2.2.2,
        footnoteOscillationInstance_rBar]
      norm_num
    linarith
  rcases sLLF_run_footnoteOscillationInstance with ⟨hr00, hr10, hr01, hr11, _, hsl10, hsl11⟩
  have hsllf_pos : ∀ i, ∀ t < 2, 0 < sLLF.run I i t := by
    intro i t ht
    fin_cases i <;> dsimp <;> interval_cases t <;> linarith [hr00, hr10, hr01, hr11]
  exact ⟨hvals, hnonmono, hflip, hinfeas, hr00, hr10, hr01, hr11, hsllf_pos,
    by rw [hsl10, hsl11], sLLF_isFeasibleOn_footnoteOscillationInstance⟩

/-- Non-vacuity witness for Corollary 2 (`corollary_fairness`, `sLLF_weightedProportional_fair`)
and `sLLF_maximizes_min_laxity_run` on the 2-EV instance `footnoteOscillationInstance` at $t = 0$,
where both active EVs attain strictly positive next-step laxity $1/2$ under `sLLF`. -/
theorem corollary_fairness_nonvacuous_witness :
    let I := footnoteOscillationInstance
    let rem0 : Fin 2 → ℝ := fun k ↦ I.remEnergy (sLLF.run I) k 0
    let rHat : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    I.IsOfflineFeasible ∧
    (I.activeEVs 0).Nonempty ∧
    (∀ i ∈ I.activeEVs 0, 0 < I.laxity (sLLF.run I) i 1) ∧
    I.IsOnlineStepFeasible rem0 0 rHat ∧
    (∑ i ∈ I.activeEVs 0, I.rBar i *
      ((I.nextLaxityOfStep rem0 0 rHat i - I.laxity (sLLF.run I) i 1) /
        I.laxity (sLLF.run I) i 1)) ≤ 0 ∧
    (I.activeEVs 0).inf' ⟨0, by simp [I]⟩ (I.nextLaxityOfStep rem0 0 rHat) ≤
      (I.activeEVs 0).inf' ⟨0, by simp [I]⟩ (fun i ↦ I.laxity (sLLF.run I) i 1) := by
  intro I rem0 rHat
  have hFeas : I.IsOfflineFeasible :=
    Instance.isOfflineFeasible_iff.mpr
      ⟨sLLF.run I,
        OnlineAlgorithm.isFeasibleOn_iff.mp sLLF_isFeasibleOn_footnoteOscillationInstance⟩
  have hne : (I.activeEVs 0).Nonempty := ⟨0, by simp [I]⟩
  rcases sLLF_run_footnoteOscillationInstance with ⟨_, _, _, _, _, hl0, hl1⟩
  have hpos : ∀ i ∈ I.activeEVs 0, 0 < I.laxity (sLLF.run I) i 1 := by
    intro i _
    fin_cases i
    · change 0 < I.laxity (sLLF.run I) 0 1; linarith
    · change 0 < I.laxity (sLLF.run I) 1 1; linarith
  have hhat : I.IsOnlineStepFeasible rem0 0 rHat := by
    rw [Instance.isOnlineStepFeasible_iff]
    refine ⟨fun i _ _ ↦ ?_, fun i hna ↦ ?_, ?_⟩
    · fin_cases i
      · dsimp [rem0, rHat]
        rw [I.remEnergy_zero, footnoteOscillationInstance_e_zero, footnoteOscillationInstance_rBar]
        norm_num
      · dsimp [rem0, rHat]
        rw [I.remEnergy_zero, footnoteOscillationInstance_e_one, footnoteOscillationInstance_rBar]
        norm_num
    · exfalso
      exact hna ⟨by simp [I], by simp [I]⟩
    · rw [Fin.sum_univ_two]
      dsimp [rHat]
      simp [I]
  exact ⟨hFeas, hne, hpos, hhat,
    sLLF_weightedProportional_fair I 0 rHat hhat hpos,
    sLLF_maximizes_min_laxity_run I 0 hne rHat hhat⟩

end FootnoteOscillation

end Papers.arxiv_2102_08610
