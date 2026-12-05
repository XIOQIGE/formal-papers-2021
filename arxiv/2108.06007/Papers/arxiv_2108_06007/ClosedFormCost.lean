module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.AverageThreshold
public import Papers.arxiv_2108_06007.ErgodicAverages

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Closed-Form Average Costs and Two-Thresholds Optimality (Theorems 1–2)

Formalization of Section V Theorems 1–2 (`\label{thm:closed}`, Eqs. (26)–(28))
and Appendix K of `AgeVSenergy.tex`
(`arXiv:2108.06007v1`) under standard Lean axioms:

- **Closed-form average costs (Theorem 1, Eqs. (26)–(27))**:
  `closedFormAoIR`, `closedFormEnergy`, `closedFormWeightedCost`,
  `tsum_stationaryPMF_aoiR_add_half`, `tsum_stationaryPMF_stageEnergy_of_sub_le`,
  `hasAvgAoIR_thresholdPolicy`,
  `hasAvgEnergy_thresholdPolicy` (under the sharp diagonal condition `tp.θSub j ≤ j` for
  `1 ≤ j < tp.θR`), `hasAvgCost_thresholdPolicy`, and specializations for `twoThresholdPolicy`.
- **Source erratum witness & discounted diagonal bound**: `discThresholdPolicy_sub_le_self` and
  `erratum_thmClosed_energy_counterexample` (disproving Eq. (27) and `AgeVSenergy.tex:488` when
  `j < tp.θSub j`).
- **Two-thresholds optimal stationary policy (Theorem 2, Eq. (28))**:
  `exists_twoThreshold_optimal_avgPolicy` and `twoThreshold_minimizes_closedFormWeightedCost`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section V
`\label{sec:solve}`, lines 476–502, and Appendix K `\label{proof:closed}`, lines 984–1006).

## Formalization Notes

Theorem 1 and `AgeVSenergy.tex:488` require the additional condition
`∀ j, 1 ≤ j → j < θ_r → θ(j) ≤ j`, since recurrent diagonal states `(j, j)` take action `1`
(energy `E_t > 0`) instead of `0` whenever `j < θ(j)`. Both `discThresholdPolicy` and
`twoThresholdPolicy` satisfy `θ(j) ≤ j`, so Proposition 3 and Theorem 2 remain valid.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory

/-! ### Closed-Form Average AoIR and Energy (Theorem 1, Eqs. (26)–(27)) -/

/-- Closed-form continuous-time average AoIR `\bar{\Delta}` under threshold parameters `(θ_t, θ_r)`
(Eq. (26)), incorporating the `+ 1 / 2` trapezoid offset over slot-start
`HasAvgAoIR`. -/
noncomputable def closedFormAoIR (p : ℝ) (θT θR : ℕ) : ℝ :=
  (θT : ℝ) / 2 +
    (θR : ℝ) * ((θR : ℝ) - (θT : ℝ)) * (1 - p ^ θT) /
      (2 * ((θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT)) +
    1 / (1 - p)

theorem closedFormAoIR_def (p : ℝ) (θT θR : ℕ) :
    closedFormAoIR p θT θR =
      (θT : ℝ) / 2 +
        (θR : ℝ) * ((θR : ℝ) - (θT : ℝ)) * (1 - p ^ θT) /
          (2 * ((θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT)) +
        1 / (1 - p) := by
  unfold closedFormAoIR; rfl

/-- Closed-form average energy consumption `\bar{E}` under threshold parameters `(θ_t, θ_r)`
with `θ(j) ≤ j` for `1 ≤ j < θ_r` (Eq. (27)). -/
noncomputable def closedFormEnergy (params : StatusUpdateParams) (θT θR : ℕ) : ℝ :=
  ((1 - params.p ^ θT) / (1 - params.p) * params.eT + params.eS) /
    ((θR : ℝ) * (1 - params.p ^ θT) + (θT : ℝ) * params.p ^ θT)

theorem closedFormEnergy_def (params : StatusUpdateParams) (θT θR : ℕ) :
    closedFormEnergy params θT θR =
      ((1 - params.p ^ θT) / (1 - params.p) * params.eT + params.eS) /
        ((θR : ℝ) * (1 - params.p ^ θT) + (θT : ℝ) * params.p ^ θT) := by
  unfold closedFormEnergy; rfl

/-- Closed-form continuous-time weighted sum cost `F(θ_t, θ_r) = \bar{\Delta} + ω \bar{E}`
(line 512 of `AgeVSenergy.tex`; equals slot-start `HasAvgCost` plus `1 / 2`). -/
noncomputable def closedFormWeightedCost (params : StatusUpdateParams) (θT θR : ℕ) : ℝ :=
  closedFormAoIR params.p θT θR + params.ω * closedFormEnergy params θT θR

theorem closedFormWeightedCost_def (params : StatusUpdateParams) (θT θR : ℕ) :
    closedFormWeightedCost params θT θR =
      closedFormAoIR params.p θT θR + params.ω * closedFormEnergy params θT θR := by
  unfold closedFormWeightedCost; rfl

private lemma sum_range_succ_nat_mul_two (k : ℕ) :
    2 * ∑ n ∈ Finset.range k, ((n : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_shift_mul_two (a m : ℕ) :
    2 * ∑ n ∈ Finset.range m, ((a : ℝ) + 1 + (n : ℝ)) =
      (m : ℝ) * (2 * (a : ℝ) + (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_succ_mul_pow (p : ℝ) (k : ℕ) :
    (1 - p) ^ 2 * ∑ n ∈ Finset.range k, ((n : ℝ) + 1) * p ^ (n + 1) =
      p - ((k : ℝ) + 1) * p ^ (k + 1) + (k : ℝ) * p ^ (k + 2) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [pow_add, pow_one]; push_cast; ring

private lemma tsum_succ_mul_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∑' n : ℕ, ((n : ℝ) + 1) * p ^ n = 1 / (1 - p) ^ 2 := by
  have hnorm : ‖p‖ < 1 := by rwa [Real.norm_of_nonneg hp0]
  have hlin : Summable (fun n : ℕ ↦ (n : ℝ) * p ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hgeom := summable_geometric_of_lt_one hp0 hp1
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * p ^ n) := by
    simpa only [add_mul, one_mul] using hlin.add hgeom
  set S := ∑' n : ℕ, ((n : ℝ) + 1) * p ^ n
  have htail : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * p ^ (n + 1) =
      p * S + p * ∑' n : ℕ, p ^ n := by
    rw [show (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1) * p ^ (n + 1)) =
        fun n : ℕ ↦ p * (((n : ℝ) + 1) * p ^ n) + p * p ^ n from funext fun n ↦ by
      push_cast; rw [pow_succ']; ring,
      Summable.tsum_add (hsum.mul_left p) (hgeom.mul_left p), tsum_mul_left, tsum_mul_left]
  have hS : S = 1 + p * S + p * (1 - p)⁻¹ := by
    calc S = 1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * p ^ (n + 1) := by
          have := hsum.tsum_eq_zero_add
          simpa only [Nat.cast_zero, zero_add, pow_zero, mul_one] using this
      _ = 1 + (p * S + p * ∑' n : ℕ, p ^ n) := by rw [htail]
      _ = 1 + p * S + p * (1 - p)⁻¹ := by rw [tsum_geometric_of_lt_one hp0 hp1]; ring
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hmul : (1 - p) * S = 1 + p * (1 - p)⁻¹ := by linarith
  rw [eq_div_iff (pow_ne_zero 2 hne)]
  calc S * (1 - p) ^ 2 = ((1 - p) * S) * (1 - p) := by ring
    _ = (1 + p * (1 - p)⁻¹) * (1 - p) := by rw [hmul]
    _ = 1 := by field_simp; ring

/-- Evaluation of `∑' x, π(x) * x.aoiR + 1 / 2` to Eq. (26). -/
theorem tsum_stationaryPMF_aoiR_add_half (params : StatusUpdateParams) {θT θR : ℕ}
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) :
    (∑' x : AoIState, (stationaryPMF params θT θR hT hTR x).toReal * (x.aoiR : ℝ)) + 1 / 2 =
      closedFormAoIR params.p θT θR := by
  have hp0 := params.hp0; have hp1 := params.hp1
  set p := params.p
  set D := (θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT
  have hD : D ≠ 0 := (stationaryDenom_pos hp0 hp1 hT hTR).ne'
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  rw [tsum_stationaryPMF_toReal_mul]
  simp_rw [recurrentStateAt_aoiR]
  have hsum := summable_stationaryWeight_succ_mul_linear hp0 hp1 hTR 1 0
  simp_rw [one_mul, add_zero] at hsum
  rw [← hsum.sum_add_tsum_nat_add θR, ← Finset.sum_range_add_sum_Ico _ hTR]
  have hs1 : (∑ n ∈ Finset.range θT, stationaryWeight p θT θR (n + 1) * ((n + 1 : ℕ) : ℝ)) =
      ((θT : ℝ) * ((θT : ℝ) + 1) / 2 -
        (p - ((θT : ℝ) + 1) * p ^ (θT + 1) + (θT : ℝ) * p ^ (θT + 2)) / (1 - p) ^ 2) / D := by
    have hrew : ∀ n ∈ Finset.range θT,
        stationaryWeight p θT θR (n + 1) * ((n + 1 : ℕ) : ℝ) =
        (((n : ℝ) + 1) - ((n : ℝ) + 1) * p ^ (n + 1)) / D := fun n hn ↦ by
      rw [stationaryWeight_of_le_θT (Nat.succ_pos n) (Finset.mem_range.mp hn)]
      push_cast; rw [pow_succ']; dsimp only [D]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, Finset.sum_sub_distrib]
    have ha : (∑ n ∈ Finset.range θT, ((n : ℝ) + 1)) = (θT : ℝ) * ((θT : ℝ) + 1) / 2 := by
      linarith [sum_range_succ_nat_mul_two θT]
    have hb : (∑ n ∈ Finset.range θT, ((n : ℝ) + 1) * p ^ (n + 1)) =
        (p - ((θT : ℝ) + 1) * p ^ (θT + 1) + (θT : ℝ) * p ^ (θT + 2)) / (1 - p) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 h1p), mul_comm]; exact sum_range_succ_mul_pow p θT
    rw [ha, hb]
  have hs2 : (∑ n ∈ Finset.Ico θT θR, stationaryWeight p θT θR (n + 1) * ((n + 1 : ℕ) : ℝ)) =
      ((θR : ℝ) - (θT : ℝ)) * ((θR : ℝ) + (θT : ℝ) + 1) * (1 - p ^ θT) / (2 * D) := by
    have hrew : ∀ n ∈ Finset.Ico θT θR,
        stationaryWeight p θT θR (n + 1) * ((n + 1 : ℕ) : ℝ) =
        ((n : ℝ) + 1) * ((1 - p ^ θT) / D) := fun n hn ↦ by
      rw [stationaryWeight_of_gt_θT_le_θR (by rw [Finset.mem_Ico] at hn; omega)
        (Finset.mem_Ico.mp hn).2]
      push_cast; dsimp only [D]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, Finset.sum_Ico_eq_sum_range]
    have hsum_lin : (∑ n ∈ Finset.range (θR - θT), (((θT + n : ℕ) : ℝ) + 1)) =
        ((θR : ℝ) - (θT : ℝ)) * ((θR : ℝ) + (θT : ℝ) + 1) / 2 := by
      have hcast : ∀ n : ℕ, (((θT + n : ℕ) : ℝ) + 1) = (θT : ℝ) + 1 + (n : ℝ) := fun n ↦ by
        push_cast; ring
      simp_rw [hcast]
      have hsub : ((θR - θT : ℕ) : ℝ) = (θR : ℝ) - (θT : ℝ) := Nat.cast_sub hTR
      have h2 := sum_range_shift_mul_two θT (θR - θT)
      rw [hsub] at h2; linarith
    rw [hsum_lin]; ring
  have htail : (∑' n : ℕ, stationaryWeight p θT θR (n + θR + 1) * ((n + θR + 1 : ℕ) : ℝ)) =
      (p * (1 - p ^ θT) / D) * (1 / (1 - p) ^ 2 + (θR : ℝ) / (1 - p)) := by
    have hnorm : ‖p‖ < 1 := by rwa [Real.norm_of_nonneg hp0.le]
    have hsum1 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * p ^ n) := by
      have hlin : Summable (fun n : ℕ ↦ (n : ℝ) * p ^ n) := by
        simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
      simpa only [add_mul, one_mul] using hlin.add (summable_geometric_of_lt_one hp0.le hp1)
    have hsum2 := (summable_geometric_of_lt_one hp0.le hp1).mul_left (θR : ℝ)
    rw [show (fun n : ℕ ↦ stationaryWeight p θT θR (n + θR + 1) * ((n + θR + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ (p * (1 - p ^ θT) / D) * (((n : ℝ) + 1) * p ^ n + (θR : ℝ) * p ^ n) from
      funext fun n ↦ by
        rw [stationaryWeight_of_gt_θR hTR (by omega), show n + θR + 1 - θR = n + 1 by omega,
          pow_succ']; push_cast; ring,
      tsum_mul_left, Summable.tsum_add hsum1 hsum2, tsum_mul_left,
      tsum_succ_mul_pow hp0.le hp1, tsum_geometric_of_lt_one hp0.le hp1]
    field_simp
  rw [hs1, hs2, htail, closedFormAoIR_def]
  have hp1_eq : p ^ (θT + 1) = p ^ θT * p := pow_succ p θT
  have hp2_eq : p ^ (θT + 2) = p ^ θT * p ^ 2 := by rw [pow_add]
  change ((θT : ℝ) * ((θT : ℝ) + 1) / 2 -
      (p - ((θT : ℝ) + 1) * p ^ (θT + 1) + (θT : ℝ) * p ^ (θT + 2)) / (1 - p) ^ 2) / D +
    ((θR : ℝ) - (θT : ℝ)) * ((θR : ℝ) + (θT : ℝ) + 1) * (1 - p ^ θT) / (2 * D) +
    (p * (1 - p ^ θT) / D) * (1 / (1 - p) ^ 2 + (θR : ℝ) / (1 - p)) + 1 / 2 =
    (θT : ℝ) / 2 + (θR : ℝ) * ((θR : ℝ) - (θT : ℝ)) * (1 - p ^ θT) / (2 * D) + 1 / (1 - p)
  rw [hp1_eq, hp2_eq]; field_simp; ring

private lemma dvd_iff_pred_mod_add_one_ge {θT n : ℕ} (hT : 1 ≤ θT) (hn : 1 ≤ n) :
    θT ≤ (n - 1) % θT + 1 ↔ θT ∣ n := by
  constructor
  · intro h
    have hlt := Nat.mod_lt (n - 1) hT
    have heq : (n - 1) % θT = θT - 1 := by omega
    have hdiv := Nat.div_add_mod (n - 1) θT
    rw [Nat.mul_comm θT ((n - 1) / θT)] at hdiv
    refine ⟨(n - 1) / θT + 1, ?_⟩
    rw [mul_comm, add_mul, one_mul]; omega
  · rintro ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk; omega
      · exact Nat.one_le_iff_ne_zero.mpr hk0
    have hksub : (k - 1) * θT + θT = k * θT := by
      cases k with | zero => omega | succ m => simp [Nat.succ_mul]
    have hsub : n - 1 = (θT - 1) + (k - 1) * θT := by rw [hk, Nat.mul_comm, ← hksub]; omega
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- Evaluation of `∑' x, π(x) * stageEnergy params (tp.toPolicy x)` to Eq. (27), under the sharp
diagonal condition
`∀ j, 1 ≤ j → j < tp.θR → tp.θSub j ≤ j`. -/
theorem tsum_stationaryPMF_stageEnergy_of_sub_le (params : StatusUpdateParams)
    (tp : ThresholdPolicy) (hsub : ∀ j, 1 ≤ j → j < tp.θR → tp.θSub j ≤ j) :
    (∑' x : AoIState,
      (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal *
        stageEnergy params (tp.toPolicy x)) =
      closedFormEnergy params tp.θT tp.θR := by
  have hp0 := params.hp0; have hp1 := params.hp1
  have hT := tp.one_le_θT; have hTR := tp.θT_le_θR
  set p := params.p; set D := (tp.θR : ℝ) * (1 - p ^ tp.θT) + (tp.θT : ℝ) * p ^ tp.θT
  have hD : D ≠ 0 := (stationaryDenom_pos hp0 hp1 hT hTR).ne'
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have h1pT : 1 - p ^ tp.θT ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hp0.le hp1 (by omega)).ne'
  rw [tsum_stationaryPMF_toReal_mul]
  let X : ℕ → AoIState := fun n ↦ recurrentStateAt tp.θT tp.θR hT hTR (n + 1) (Nat.succ_pos n)
  have hsum : Summable (fun n : ℕ ↦
      stationaryWeight p tp.θT tp.θR (n + 1) * stageEnergy params (tp.toPolicy (X n))) := by
    refine Summable.of_norm_bounded
      ((summable_stationaryWeight_succ hp0 hp1 hTR).mul_right (params.eS + params.eT)) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (stationaryWeight_nonneg hp0 hp1 hT hTR (n + 1)),
      abs_of_nonneg (stageEnergy_nonneg params (tp.toPolicy (X n)))]
    exact mul_le_mul_of_nonneg_left (stageEnergy_le params (tp.toPolicy (X n)))
      (stationaryWeight_nonneg hp0 hp1 hT hTR (n + 1))
  rw [← hsum.sum_add_tsum_nat_add (tp.θR - 1)]
  have hpref : (∑ n ∈ Finset.range (tp.θR - 1),
      stationaryWeight p tp.θT tp.θR (n + 1) * stageEnergy params (tp.toPolicy (X n))) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnR : n + 1 < tp.θR := by rw [Finset.mem_range] at hn; omega
    have hxaR : (X n).aoiR < tp.θR := by simp [X, hnR]
    have hxaT : (X n).aoiT = n + 1 :=
      recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (Nat.succ_pos n) hnR.le
    have hle : tp.θSub (X n).aoiR ≤ (X n).aoiT := by
      simp only [X, recurrentStateAt_aoiR] at hxaT ⊢
      rw [hxaT]; exact hsub (n + 1) (Nat.succ_pos n) hnR
    rw [tp.toPolicy_sleep_of_lt hxaR hle, stageEnergy_sleep, mul_zero]
  have htail : (fun q : ℕ ↦ stationaryWeight p tp.θT tp.θR (q + (tp.θR - 1) + 1) *
      stageEnergy params (tp.toPolicy (X (q + (tp.θR - 1))))) =
      fun q : ℕ ↦ (p ^ q * ((1 - p ^ tp.θT) / D) * params.eT) +
        (if tp.θT ∣ q then p ^ q * ((1 - p ^ tp.θT) / D) * params.eS else 0) := by
    ext q
    have hqR : q + (tp.θR - 1) + 1 = tp.θR + q := by omega
    have hw : stationaryWeight p tp.θT tp.θR (q + (tp.θR - 1) + 1) =
        p ^ q * ((1 - p ^ tp.θT) / D) := by
      rw [hqR]
      rcases eq_or_ne q 0 with rfl | hq0
      · simp only [add_zero, pow_zero, one_mul]
        rcases eq_or_lt_of_le hTR with heq | hlt
        · rw [stationaryWeight_of_le_θT (heq ▸ hT) heq.symm.le,
            show p ^ tp.θR = p ^ tp.θT by rw [heq]]
        · rw [stationaryWeight_of_gt_θT_le_θR hlt le_rfl]
      · rw [stationaryWeight_of_gt_θR hTR (by omega), show tp.θR + q - tp.θR = q by omega]
    have hRge : tp.θR ≤ (X (q + (tp.θR - 1))).aoiR := by simp [X]; omega
    have hen : stageEnergy params (tp.toPolicy (X (q + (tp.θR - 1)))) =
        params.eT + if tp.θT ∣ q then params.eS else 0 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · have hTge : tp.θT ≤ (X (0 + (tp.θR - 1))).aoiT := by
          simp only [zero_add, X, recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega)
            (by omega : tp.θR - 1 + 1 ≤ tp.θR)]; omega
        rw [tp.toPolicy_senseTransmit_of_ge hRge hTge, stageEnergy_senseTransmit]
        simp [dvd_zero]; ring
      · have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
        have haoiT : (X (q + (tp.θR - 1))).aoiT = (q - 1) % tp.θT + 1 := by
          dsimp only [X]
          rw [recurrentStateAt_aoiT_of_gt tp.θT tp.θR hT hTR _
            (by omega : tp.θR < q + (tp.θR - 1) + 1)]
          rw [show q + (tp.θR - 1) + 1 - tp.θR - 1 = q - 1 by omega]
        by_cases hdvd : tp.θT ∣ q
        · have hTge : tp.θT ≤ (X (q + (tp.θR - 1))).aoiT := by
            rw [haoiT]; exact (dvd_iff_pred_mod_add_one_ge hT hqpos).mpr hdvd
          rw [tp.toPolicy_senseTransmit_of_ge hRge hTge, stageEnergy_senseTransmit]
          simp [hdvd]; ring
        · have hTlt : (X (q + (tp.θR - 1))).aoiT < tp.θT := by
            rw [haoiT]
            exact lt_of_not_ge (fun h ↦ hdvd ((dvd_iff_pred_mod_add_one_ge hT hqpos).mp h))
          rw [tp.toPolicy_retransmit_of_ge hRge hTlt, stageEnergy_retransmit]
          simp [hdvd]
    rw [hw, hen]; split_ifs <;> ring
  have hsum_eT : Summable (fun q : ℕ ↦ p ^ q * ((1 - p ^ tp.θT) / D) * params.eT) :=
    ((summable_geometric_of_lt_one hp0.le hp1).mul_right _).mul_right _
  have hsum_eS : Summable (fun q : ℕ ↦
      if tp.θT ∣ q then p ^ q * ((1 - p ^ tp.θT) / D) * params.eS else 0) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hp0.le hp1).mul_right
      (((1 - p ^ tp.θT) / D) * params.eS)) fun q ↦ ?_
    have hpi : 0 ≤ (1 - p ^ tp.θT) / D :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ hp0.le hp1.le))
        (stationaryDenom_pos hp0 hp1 hT hTR).le
    rw [Real.norm_eq_abs]; split_ifs
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp0.le q) hpi) params.heS)]; ring_nf
      exact le_rfl
    · rw [abs_zero]; exact mul_nonneg (pow_nonneg hp0.le q) (mul_nonneg hpi params.heS)
  have htsum_eS : (∑' q : ℕ, if tp.θT ∣ q then p ^ q * ((1 - p ^ tp.θT) / D) * params.eS else 0) =
      ((1 - p ^ tp.θT) / D) * params.eS / (1 - p ^ tp.θT) := by
    let g : ℕ → ℕ := fun m ↦ m * tp.θT
    have hg_inj : Function.Injective g := fun m₁ m₂ hm ↦ Nat.eq_of_mul_eq_mul_right hT hm
    have hsupp : Function.support (fun q : ℕ ↦
        if tp.θT ∣ q then p ^ q * ((1 - p ^ tp.θT) / D) * params.eS else 0) ⊆ Set.range g := by
      intro q hq; rw [Function.mem_support] at hq; split_ifs at hq with hdvd
      · obtain ⟨m, hm⟩ := hdvd; exact ⟨m, by simp [g, hm, mul_comm]⟩
      · exact False.elim (hq rfl)
    rw [← Function.Injective.tsum_eq hg_inj hsupp, show (fun m : ℕ ↦
        if tp.θT ∣ g m then p ^ g m * ((1 - p ^ tp.θT) / D) * params.eS else 0) =
        fun m : ℕ ↦ (p ^ tp.θT) ^ m * (((1 - p ^ tp.θT) / D) * params.eS) from funext fun m ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, by simp [g, mul_comm]⟩ h]
      simp [g, mul_comm m tp.θT, pow_mul, mul_assoc],
      tsum_mul_right, tsum_geometric_of_lt_one (pow_nonneg hp0.le tp.θT)
        (pow_lt_one₀ hp0.le hp1 (by omega))]
    ring
  rw [hpref, zero_add, htail, Summable.tsum_add hsum_eT hsum_eS,
    show (fun q : ℕ ↦ p ^ q * ((1 - p ^ tp.θT) / D) * params.eT) =
      fun q ↦ p ^ q * (((1 - p ^ tp.θT) / D) * params.eT) from funext fun _ ↦ by ring,
    tsum_mul_right, tsum_geometric_of_lt_one hp0.le hp1, htsum_eS, closedFormEnergy_def]
  change ((1 - p)⁻¹ * (((1 - p ^ tp.θT) / D) * params.eT)) +
      ((1 - p ^ tp.θT) / D) * params.eS / (1 - p ^ tp.θT) =
    ((1 - p ^ tp.θT) / (1 - p) * params.eT + params.eS) / D
  field_simp

/-- Theorem 1 (`\label{thm:closed}`, Eq. (26)): infinite-horizon average slot-start AoIR under any
`ThresholdPolicy` equals `closedFormAoIR params.p tp.θT tp.θR - 1 / 2` (so continuous-time
average AoIR equals `closedFormAoIR`). -/
theorem hasAvgAoIR_thresholdPolicy (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (x₀ : AoIState) :
    HasAvgAoIR params.p params.hp0.le params.hp1.le tp.toPolicy.toMarkov x₀
      (closedFormAoIR params.p tp.θT tp.θR - 1 / 2) := by
  have h := hasAvgAoIR_thresholdPolicy_tsum params tp x₀
  rwa [show (∑' x : AoIState,
      (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal * (x.aoiR : ℝ)) =
      closedFormAoIR params.p tp.θT tp.θR - 1 / 2 from by
    linarith [tsum_stationaryPMF_aoiR_add_half params tp.one_le_θT tp.θT_le_θR]] at h

/-- Theorem 1 (`\label{thm:closed}`, Eq. (27), repaired with `tp.θSub j ≤ j` for `1 ≤ j < tp.θR`):
infinite-horizon average stage energy under `tp` equals `closedFormEnergy params tp.θT tp.θR`. -/
theorem hasAvgEnergy_thresholdPolicy (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (hsub : ∀ j, 1 ≤ j → j < tp.θR → tp.θSub j ≤ j) (x₀ : AoIState) :
    HasAvgEnergy params tp.toPolicy.toMarkov x₀ (closedFormEnergy params tp.θT tp.θR) := by
  have h := hasAvgEnergy_thresholdPolicy_tsum params tp x₀
  rwa [tsum_stationaryPMF_stageEnergy_of_sub_le params tp hsub] at h

/-- Theorem 1: infinite-horizon average weighted cost under `tp` (when
`tp.θSub j ≤ j` for `1 ≤ j < tp.θR`) equals `closedFormWeightedCost params tp.θT tp.θR - 1 / 2`. -/
theorem hasAvgCost_thresholdPolicy (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (hsub : ∀ j, 1 ≤ j → j < tp.θR → tp.θSub j ≤ j) (x₀ : AoIState) :
    HasAvgCost params tp.toPolicy.toMarkov x₀
      (closedFormWeightedCost params tp.θT tp.θR - 1 / 2) := by
  have hc := hasAvgCost_of_hasAvgAoIR_of_hasAvgEnergy params
    (hasAvgAoIR_thresholdPolicy params tp x₀) (hasAvgEnergy_thresholdPolicy params tp hsub x₀)
  rwa [show closedFormAoIR params.p tp.θT tp.θR - 1 / 2 +
      params.ω * closedFormEnergy params tp.θT tp.θR =
      closedFormWeightedCost params tp.θT tp.θR - 1 / 2 by
    rw [closedFormWeightedCost_def]; ring] at hc

/-- Specialized Eq. (26) for `twoThresholdPolicy θT θR`. -/
theorem hasAvgAoIR_twoThresholdPolicy (params : StatusUpdateParams) (θT θR : ℕ)
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) (x₀ : AoIState) :
    HasAvgAoIR params.p params.hp0.le params.hp1.le
      (twoThresholdPolicy θT θR hT hTR).toPolicy.toMarkov x₀
      (closedFormAoIR params.p θT θR - 1 / 2) :=
  hasAvgAoIR_thresholdPolicy params (twoThresholdPolicy θT θR hT hTR) x₀

/-- Specialized Eq. (27) for `twoThresholdPolicy θT θR` (satisfies `θSub j = 1 ≤ j`
automatically). -/
theorem hasAvgEnergy_twoThresholdPolicy (params : StatusUpdateParams) (θT θR : ℕ)
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) (x₀ : AoIState) :
    HasAvgEnergy params (twoThresholdPolicy θT θR hT hTR).toPolicy.toMarkov x₀
      (closedFormEnergy params θT θR) :=
  hasAvgEnergy_thresholdPolicy params (twoThresholdPolicy θT θR hT hTR)
    (fun _ hj _ ↦ hj) x₀

/-- Specialized closed-form average weighted cost for `twoThresholdPolicy θT θR`. -/
theorem hasAvgCost_twoThresholdPolicy (params : StatusUpdateParams) (θT θR : ℕ)
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) (x₀ : AoIState) :
    HasAvgCost params (twoThresholdPolicy θT θR hT hTR).toPolicy.toMarkov x₀
      (closedFormWeightedCost params θT θR - 1 / 2) :=
  hasAvgCost_thresholdPolicy params (twoThresholdPolicy θT θR hT hTR)
    (fun _ hj _ ↦ hj) x₀

/-! ### Source Erratum Counterexample and Discounted Diagonal Bound -/

/-- The discounted threshold policy `discThresholdPolicy` satisfies the diagonal bound
`θSub j ≤ j` for `1 ≤ j < θR` (since retransmission is never optimal on `(j, j)`). -/
theorem discThresholdPolicy_sub_le_self (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjR : j < (discThresholdPolicy params hα0 hα1).θR) :
    (discThresholdPolicy params hα0 hα1).θSub j ≤ j := by
  rw [discThresholdPolicy_θR] at hjR
  rw [discThresholdPolicy_θSub]
  have hpol := optDiscPolicy3Ext_threshold_of_lt_jAlpha params hα0 hα1 j hj1 hjR j hj1
  have hne := optDiscPolicy3Ext_ne_retransmit_of_ge params hα0 hα1 j j (Or.inr le_rfl)
  by_contra hlt
  have hj_lt : j < subThresholdAlpha params α j := Nat.lt_of_not_ge hlt
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_lt h] at hpol
  exact hne hpol

/-- Disproof of Theorem 1 Eq. and `AgeVSenergy.tex:488` without the
hypothesis `θ(j) ≤ j`: with `p = 1/2, E_s = 1, E_t = 1, ω = 1, θ_t = 2, θ_r = 2, θ(1) = 2`,
all hypotheses of Eq. (25) hold, yet the true infinite-horizon average energy exceeds
`closedFormEnergy` by `π₁ · E_t = 1 / 4`. -/
theorem erratum_thmClosed_energy_counterexample :
    let params : StatusUpdateParams :=
      ⟨1 / 2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let tp : ThresholdPolicy :=
      ⟨2, 2, fun _ ↦ 2, by omega, le_rfl, fun _ _ _ ↦ by omega,
        fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl⟩
    HasAvgEnergy params tp.toPolicy.toMarkov AoIState.init
      (closedFormEnergy params tp.θT tp.θR + 1 / 4) ∧
    ¬ HasAvgEnergy params tp.toPolicy.toMarkov AoIState.init
      (closedFormEnergy params tp.θT tp.θR) := by
  intro params tp
  have htsum := hasAvgEnergy_thresholdPolicy_tsum params tp AoIState.init
  let two := twoThresholdPolicy tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
  have htwo_sum := tsum_stationaryPMF_stageEnergy_of_sub_le params two (fun _ hj _ ↦ hj)
  have hdiff_fn : ∀ x : AoIState,
      (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal *
        stageEnergy params (tp.toPolicy x) =
      (stationaryPMF params two.θT two.θR two.one_le_θT two.θT_le_θR x).toReal *
        stageEnergy params (two.toPolicy x) +
      (if x = AoIState.init then (1 / 4 : ℝ) else 0) := fun x ↦ by
    have hπ_eq : stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x =
        stationaryPMF params two.θT two.θR two.one_le_θT two.θT_le_θR x := rfl
    by_cases hx : x = AoIState.init
    · subst hx
      have hRlt : AoIState.init.aoiR < tp.θR := by simp [tp]
      have hTlt : AoIState.init.aoiT < tp.θSub AoIState.init.aoiR := by simp [tp]
      have hpol1 : tp.toPolicy AoIState.init = .retransmit :=
        tp.toPolicy_retransmit_of_lt hRlt hTlt
      have hpol2 : two.toPolicy AoIState.init = .sleep :=
        twoThresholdPolicy_toPolicy_sleep tp.θT tp.θR tp.one_le_θT tp.θT_le_θR hRlt
      have hmem : AoIState.init ∈ recurrentStates tp.θT tp.θR := by
        rw [mem_recurrentStates_iff]; exact Or.inl ⟨by simp [tp], rfl⟩
      classical
      have hπ1 : (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
          AoIState.init).toReal = 1 / 4 := by
        rw [stationaryPMF_toReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
          AoIState.init_aoiR, stationaryWeight_of_le_θT le_rfl (by simp [tp])]
        norm_num [params, tp]
      rw [← hπ_eq, hpol1, hpol2, stageEnergy_retransmit, stageEnergy_sleep, hπ1]
      norm_num [params]
    · have hne : x.aoiR ≠ 1 := fun h1 ↦ hx (by
        have hT1 := x.one_le_aoiT; have hTR := x.aoiT_le_aoiR
        ext <;> [simp only [AoIState.init_aoiT]; simp only [AoIState.init_aoiR]] <;> omega)
      have hRge : tp.θR ≤ x.aoiR := by have := x.one_le_aoiR; simp only [tp]; omega
      have hpol_eq : tp.toPolicy x = two.toPolicy x := by
        by_cases hT : x.aoiT < tp.θT
        · rw [tp.toPolicy_retransmit_of_ge hRge hT,
            twoThresholdPolicy_toPolicy_retransmit tp.θT tp.θR tp.one_le_θT tp.θT_le_θR hRge hT]
        · rw [tp.toPolicy_senseTransmit_of_ge hRge (not_lt.mp hT),
            twoThresholdPolicy_toPolicy_senseTransmit tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
              hRge (not_lt.mp hT)]
      simp [hx, ← hπ_eq, hpol_eq]
  have hsum_two : Summable (fun x : AoIState ↦
      (stationaryPMF params two.θT two.θR two.one_le_θT two.θT_le_θR x).toReal *
        stageEnergy params (two.toPolicy x)) :=
    summable_stationaryPMF_mul_linear params two (A := 0) (B := params.eS + params.eT) fun x ↦ by
      rw [zero_mul, zero_add, abs_of_nonneg (stageEnergy_nonneg params _)]
      exact stageEnergy_le params _
  have hval : (∑' x : AoIState,
      (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal *
        stageEnergy params (tp.toPolicy x)) = closedFormEnergy params tp.θT tp.θR + 1 / 4 := by
    rw [tsum_congr hdiff_fn, Summable.tsum_add hsum_two (hasSum_ite_eq AoIState.init _).summable,
      tsum_ite_eq, htwo_sum]; rfl
  rw [hval] at htsum
  refine ⟨htsum, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique htsum hbad
  linarith

/-! ### Theorem 2: Two-Thresholds Optimal Stationary Policy (`\label{thm:two}`, Eq. (28)) -/

/-- Theorem 2 (`\label{thm:two}`, Eq. (28)): there exists an optimal two-thresholds stationary
policy `twoThresholdPolicy θT θR` achieving optimal average cost `closedFormWeightedCost - 1/2`
across all Markov policies. -/
theorem exists_twoThreshold_optimal_avgPolicy (params : StatusUpdateParams) :
    ∃ (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR) (gStar : ℝ),
      gStar = closedFormWeightedCost params θT θR - 1 / 2 ∧
      (∀ x₀ : AoIState,
        HasAvgCost params (twoThresholdPolicy θT θR hT hTR).toPolicy.toMarkov x₀ gStar) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState),
        avgCostLimsup params (twoThresholdPolicy θT θR hT hTR).toPolicy.toMarkov x₀ ≤
          avgCostLimsup params π x₀) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState) {c : ℝ},
        HasAvgCost params π x₀ c → gStar ≤ c) := by
  obtain ⟨tp, gStar, havg, hopt_lim, hopt_has⟩ := exists_threshold_optimal_avgPolicy params
  set two := twoThresholdPolicy tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
  set gTwo := closedFormWeightedCost params tp.θT tp.θR - 1 / 2
  have havg_two : ∀ x₀ : AoIState, HasAvgCost params two.toPolicy.toMarkov x₀ gTwo :=
    hasAvgCost_twoThresholdPolicy params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
  have hle_energy :
      (∑' x : AoIState,
        (stationaryPMF params two.θT two.θR two.one_le_θT two.θT_le_θR x).toReal *
          stageEnergy params (two.toPolicy x)) ≤
      (∑' x : AoIState,
        (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal *
          stageEnergy params (tp.toPolicy x)) := by
    have hs1 : Summable (fun x : AoIState ↦
        (stationaryPMF params two.θT two.θR two.one_le_θT two.θT_le_θR x).toReal *
          stageEnergy params (two.toPolicy x)) :=
      summable_stationaryPMF_mul_linear params two (A := 0) (B := params.eS + params.eT) fun x ↦ by
        rw [zero_mul, zero_add, abs_of_nonneg (stageEnergy_nonneg params _)]
        exact stageEnergy_le params _
    have hs2 : Summable (fun x : AoIState ↦
        (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal *
          stageEnergy params (tp.toPolicy x)) :=
      summable_stationaryPMF_mul_linear params tp (A := 0) (B := params.eS + params.eT) fun x ↦ by
        rw [zero_mul, zero_add, abs_of_nonneg (stageEnergy_nonneg params _)]
        exact stageEnergy_le params _
    refine Summable.tsum_le_tsum (fun x ↦ ?_) hs1 hs2
    have hπ_eq : stationaryPMF params two.θT two.θR two.one_le_θT two.θT_le_θR x =
        stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x := rfl
    rw [hπ_eq]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hR : x.aoiR < tp.θR
    · rw [twoThresholdPolicy_toPolicy_sleep tp.θT tp.θR tp.one_le_θT tp.θT_le_θR hR,
        stageEnergy_sleep]
      exact stageEnergy_nonneg params _
    · have hgeR := not_lt.mp hR
      by_cases hT : x.aoiT < tp.θT
      · rw [twoThresholdPolicy_toPolicy_retransmit tp.θT tp.θR tp.one_le_θT tp.θT_le_θR hgeR hT,
          tp.toPolicy_retransmit_of_ge hgeR hT]
      · have hgeT := not_lt.mp hT
        rw [twoThresholdPolicy_toPolicy_senseTransmit tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
            hgeR hgeT,
          tp.toPolicy_senseTransmit_of_ge hgeR hgeT]
  have hg_tp_val :
      (∑' x : AoIState,
        (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal * (x.aoiR : ℝ)) +
      params.ω * ∑' x : AoIState,
        (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal *
          stageEnergy params (tp.toPolicy x) = gStar :=
    tendsto_nhds_unique (hasAvgCost_thresholdPolicy_tsum params tp AoIState.init)
      (havg AoIState.init)
  have hg_two_val :
      (∑' x : AoIState,
        (stationaryPMF params two.θT two.θR two.one_le_θT two.θT_le_θR x).toReal * (x.aoiR : ℝ)) +
      params.ω * ∑' x : AoIState,
        (stationaryPMF params two.θT two.θR two.one_le_θT two.θT_le_θR x).toReal *
          stageEnergy params (two.toPolicy x) = gTwo :=
    tendsto_nhds_unique (hasAvgCost_thresholdPolicy_tsum params two AoIState.init)
      (havg_two AoIState.init)
  have htwo_le_tp : gTwo ≤ gStar := by
    have haoi_eq :
        (∑' x : AoIState,
          (stationaryPMF params two.θT two.θR two.one_le_θT two.θT_le_θR x).toReal *
            (x.aoiR : ℝ)) =
        ∑' x : AoIState,
          (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal *
            (x.aoiR : ℝ) := rfl
    nlinarith [params.hω]
  have htp_le_two : gStar ≤ gTwo :=
    hopt_has two.toPolicy.toMarkov AoIState.init (havg_two AoIState.init)
  have heq_g : gTwo = gStar := le_antisymm htwo_le_tp htp_le_two
  refine ⟨tp.θT, tp.θR, tp.one_le_θT, tp.θT_le_θR, gTwo, rfl, havg_two, fun π x₀ ↦ ?_,
    fun π x₀ c hc ↦ heq_g ▸ hopt_has π x₀ hc⟩
  rw [avgCostLimsup_eq_ofReal_of_hasAvgCost params (havg_two x₀), heq_g,
    ← avgCostLimsup_eq_ofReal_of_hasAvgCost params (havg x₀)]
  exact hopt_lim π x₀

/-- Every average-cost optimal two-thresholds policy minimizes `closedFormWeightedCost` over all
admissible pairs `(θT', θR')` with `1 ≤ θT' ≤ θR'`. -/
theorem twoThreshold_minimizes_closedFormWeightedCost (params : StatusUpdateParams)
    {θT θR : ℕ} (_hT : 1 ≤ θT) (_hTR : θT ≤ θR)
    (hopt : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost params π AoIState.init c → closedFormWeightedCost params θT θR - 1 / 2 ≤ c)
    {θT' θR' : ℕ} (hT' : 1 ≤ θT') (hTR' : θT' ≤ θR') :
    closedFormWeightedCost params θT θR ≤ closedFormWeightedCost params θT' θR' := by
  have hle := hopt (twoThresholdPolicy θT' θR' hT' hTR').toPolicy.toMarkov
    (hasAvgCost_twoThresholdPolicy params θT' θR' hT' hTR' AoIState.init)
  linarith

end Papers.arxiv_2108_06007
