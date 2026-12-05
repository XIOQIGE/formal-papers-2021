module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.RGASupermartingale

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Azuma

/-!
# Dynamic Concentration for the Random Greedy Algorithm

Azuma--Hoeffding tail bounds for the shifted line-availability supermartingales
`shiftedUpperProc` and `shiftedLowerProc`, the union-bound proof of Proposition
``, the relative $n^{-2/5}$ total-availability error estimate,
and the asymptotic probability limit for the random greedy toroidal $n$-queens algorithm of Luria
and Simkin (`arXiv:2105.11431v2`, Section 3).

## Source correspondence

* `torus.tex`:
  - Section `` (`torus.tex:245-251,253,259-264,297,334-349`):
    - Theorem `` (`thm_azuma`, variable-step version; constant-step corollary
      `supermartingale_measureReal_sub_ge_le_exp_const`).
    - Proposition `` (`IsConcentratedRGATraj`,
      `prop_dynamic_concentration`, `tendsto_prob_isConcentratedRGATraj`).
    - Azuma--Hoeffding tail estimates (`prob_shiftedUpperProc_sub_ge_le`,
      `prob_shiftedLowerProc_sub_ge_le`).
  - Section 5 (`torus.tex:612`): relative total-availability estimate
    $|\mathcal{A}(t)| = (1 \pm n^{-0.4}) n^2 p(t)^4$ (`card_rgaAvail_sub_le_rpow_neg_two_fifths`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

open MeasureTheory Filter
open scoped BigOperators Topology

/-! ### Concentration Event and Deterministic Consequences -/

/-- A trajectory $\omega$ of Algorithm 1 is concentrated if it is valid, every unoccupied line
tracks its expected availability $s(t) = n p(t)^3$ within $\varepsilon(t)$, the
total number of available positions tracks $n^2 p(t)^4$ within
$n p(t) \varepsilon(t)$, the algorithm never aborts, and the terminal board has
$T$ queens. -/
def IsConcentratedRGATraj {n T : ℕ} (ω : RGATraj n T) : Prop :=
  IsValidRGATraj ω ∧
    (∀ t ≤ T, ∀ ℓ : Line n, ¬rgaLineOccupied ω t ℓ →
      |(rgaLineAvail ω t ℓ : ℝ) - expectedLineAvail n t| ≤ rgaEps n t) ∧
    (∀ t ≤ T, |((rgaAvail ω t).card : ℝ) - (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4| ≤
      (n : ℝ) * rgaProbFrac n t * rgaEps n t) ∧
    (∀ s : Fin T, (ω s).isSome) ∧
    (rgaBoard ω T).card = T

/-- Definitional unfolding of `IsConcentratedRGATraj`. -/
theorem isConcentratedRGATraj_def {n T : ℕ} (ω : RGATraj n T) :
    IsConcentratedRGATraj ω ↔
      IsValidRGATraj ω ∧
        (∀ t ≤ T, ∀ ℓ : Line n, ¬rgaLineOccupied ω t ℓ →
          |(rgaLineAvail ω t ℓ : ℝ) - expectedLineAvail n t| ≤ rgaEps n t) ∧
        (∀ t ≤ T, |((rgaAvail ω t).card : ℝ) - (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4| ≤
          (n : ℝ) * rgaProbFrac n t * rgaEps n t) ∧
        (∀ s : Fin T, (ω s).isSome) ∧
        (rgaBoard ω T).card = T := Iff.rfl

/-- Any valid trajectory with stopping time $\tau > T$ satisfies `IsConcentratedRGATraj` in the
large-$n$ regime. -/
theorem isConcentratedRGATraj_of_lt_rgaStopTime {n T : ℕ} (hn : IsLargeRGAN n)
    (hT : T ≤ rgaHorizon n) {ω : RGATraj n T} (hω : IsValidRGATraj ω)
    (hstop : T < rgaStopTime ω) : IsConcentratedRGATraj ω := by
  have hn1 : 1 ≤ n := by have := ((isLargeRGAN_def n).mp hn).1; omega
  have hline : ∀ t ≤ T, ∀ ℓ : Line n, ¬rgaLineOccupied ω t ℓ →
      |(rgaLineAvail ω t ℓ : ℝ) - expectedLineAvail n t| ≤ rgaEps n t :=
    fun t ht ℓ hunocc => by
    have hnotbad := (lt_rgaStopTime_iff le_rfl).mp hstop t ht
    by_contra hgt
    exact hnotbad ((rgaBadAt_def ω t).mpr ⟨ℓ, hunocc, not_le.mp hgt⟩)
  have havail : ∀ t ≤ T, |((rgaAvail ω t).card : ℝ) - (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4| ≤
      (n : ℝ) * rgaProbFrac n t * rgaEps n t := fun t ht =>
    abs_card_rgaAvail_sub_le hn hT hω ht (lt_of_le_of_lt ht hstop)
  have hno_abort : ∀ s : Fin T, (ω s).isSome := fun s => by
    have hs_le_T : s.val ≤ T := s.isLt.le
    have hs_le_H : s.val ≤ rgaHorizon n := le_trans hs_le_T hT
    have hp_pos := rgaProbFrac_pos_of_le_horizon hn1 hs_le_H
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hexp_pos : 0 < expectedLineAvail n s.val := by rw [expectedLineAvail_def]; positivity
    have heps_le : rgaEps n s.val ≤ expectedLineAvail n s.val / 10000 := by
      have := (div_le_iff₀ hexp_pos).mp (eps_div_expected_le hn hs_le_H); linarith
    have hband := havail s.val hs_le_T
    rw [abs_le] at hband
    have hnp_eps : (n : ℝ) * rgaProbFrac n s.val * rgaEps n s.val ≤
        ((n : ℝ) ^ 2 * (rgaProbFrac n s.val) ^ 4) / 10000 :=
      (mul_le_mul_of_nonneg_left heps_le (by positivity)).trans_eq
        (by rw [expectedLineAvail_def]; ring)
    have hcard_pos : 0 < ((rgaAvail ω s.val).card : ℝ) := by
      have hpos : 0 < (n : ℝ) ^ 2 * (rgaProbFrac n s.val) ^ 4 := by positivity
      linarith
    have hne : (rgaAvail ω s.val).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hcard_pos)
    rcases (isValidRGATraj_def ω).mp hω s with ⟨_, _, _, hsome⟩ | ⟨hAe, _⟩
    · simp [hsome]
    · exact absurd hAe hne.ne_empty
  have hcard : (rgaBoard ω T).card = T :=
    card_rgaBoard_of_nonAbort hω le_rfl (fun s _ => hno_abort s)
  exact (isConcentratedRGATraj_def ω).mpr ⟨hω, hline, havail, hno_abort, hcard⟩

/-- Relative $n^{-2/5}$ total-availability error estimate: along any concentrated trajectory up
to $T \le \mathrm{rgaHorizon}(n)$, $||\mathcal{A}(t)| - n^2 p(t)^4| \le n^{-2/5} n^2 p(t)^4$. -/
theorem card_rgaAvail_sub_le_rpow_neg_two_fifths {n T : ℕ} (hn : 1 ≤ n) (hT : T ≤ rgaHorizon n)
    {ω : RGATraj n T} (hω : IsConcentratedRGATraj ω) {t : ℕ} (ht : t ≤ T) :
    |((rgaAvail ω t).card : ℝ) - (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4| ≤
      (n : ℝ) ^ (-(2 : ℝ) / 5) * (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_le_H : t ≤ rgaHorizon n := le_trans ht hT
  have hp_pos := rgaProbFrac_pos_of_le_horizon hn ht_le_H
  have hband := ((isConcentratedRGATraj_def ω).mp hω).2.2.1 t ht
  have hpow : (n : ℝ) ^ ((51 : ℝ) / 100) / (n : ℝ) = (n : ℝ) ^ (-(49 : ℝ) / 100) := by
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hn_pos]; norm_num
  have hp53_lb : (n : ℝ) ^ (-(53 * rgaAlpha)) ≤ (rgaProbFrac n t) ^ 53 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _)
      (rgaProbFrac_ge_of_le_horizon hn ht_le_H) 53
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at h
    rwa [show (-rgaAlpha) * ((53 : ℕ) : ℝ) = -(53 * rgaAlpha) by push_cast; ring] at h
  have hp53_inv : ((rgaProbFrac n t) ^ 53)⁻¹ ≤ (n : ℝ) ^ (53 * rgaAlpha) :=
    (inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hp53_lb).trans_eq
      (by rw [← Real.rpow_neg hn_pos.le, neg_neg])
  have hrat : rgaEps n t / ((n : ℝ) * (rgaProbFrac n t) ^ 3) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    calc rgaEps n t / ((n : ℝ) * (rgaProbFrac n t) ^ 3)
        = (n : ℝ) ^ (-(49 : ℝ) / 100) * ((rgaProbFrac n t) ^ 53)⁻¹ := by
          rw [rgaEps_def, ← hpow]; field_simp
      _ ≤ (n : ℝ) ^ (-(49 : ℝ) / 100) * (n : ℝ) ^ (53 * rgaAlpha) :=
          mul_le_mul_of_nonneg_left hp53_inv (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (53 * rgaAlpha - (49 : ℝ) / 100) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
      _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
            (by rw [rgaAlpha_def]; norm_num)
  have hmul : (n : ℝ) * rgaProbFrac n t * rgaEps n t ≤
      (n : ℝ) ^ (-(2 : ℝ) / 5) * (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4 := by
    calc (n : ℝ) * rgaProbFrac n t * rgaEps n t
        = (rgaEps n t / ((n : ℝ) * (rgaProbFrac n t) ^ 3)) *
            ((n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4) := by field_simp
      _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) * ((n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4) :=
          mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = (n : ℝ) ^ (-(2 : ℝ) / 5) * (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4 := by ring
  exact hband.trans hmul

/-! ### Azuma--Hoeffding Tail Bounds for the Shifted Processes -/

private theorem exp_azuma_exponent_le {n T t : ℕ} (hn : 1 ≤ n) (hT : T ≤ rgaHorizon n)
    (ht1 : 1 ≤ t) (htT : t ≤ T) :
    Real.exp (-(rgaEps n t / 2) ^ 2 / (2 * (t : ℝ) * 8 ^ 2)) ≤
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have ht_le_H : t ≤ rgaHorizon n := le_trans htT hT
  have ht_le_n : (t : ℝ) ≤ n := by exact_mod_cast le_trans ht_le_H (rgaHorizon_le n)
  have hp_pos := rgaProbFrac_pos_of_le_horizon hn ht_le_H
  have hp50 : (1 : ℝ) ≤ ((rgaProbFrac n t) ^ 50)⁻¹ :=
    (one_le_inv₀ (pow_pos hp_pos 50)).mpr (pow_le_one₀ hp_pos.le (rgaProbFrac_le_one n t))
  have heps_ge : (n : ℝ) ^ ((51 : ℝ) / 100) ≤ rgaEps n t := by
    rw [rgaEps_def]
    exact (mul_one _).symm.le.trans
      (mul_le_mul_of_nonneg_left hp50 (Real.rpow_nonneg hn_pos.le _))
  have hsq : (n : ℝ) ^ ((51 : ℝ) / 50) ≤ (rgaEps n t) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) heps_ge 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at h1
    rwa [show ((51 : ℝ) / 100) * ((2 : ℕ) : ℝ) = (51 : ℝ) / 50 by norm_num] at h1
  have hdiv :
      (n : ℝ) ^ ((1 : ℝ) / 50) / 512 ≤ (rgaEps n t / 2) ^ 2 / (2 * (t : ℝ) * 8 ^ 2) := by
    have hpow : (n : ℝ) ^ ((51 : ℝ) / 50) / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 50) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]; norm_num
    calc (n : ℝ) ^ ((1 : ℝ) / 50) / 512
        = ((n : ℝ) ^ ((51 : ℝ) / 50) / (n : ℝ)) / 512 := by rw [hpow]
      _ = (n : ℝ) ^ ((51 : ℝ) / 50) / (512 * (n : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ ((51 : ℝ) / 50) / (512 * (t : ℝ)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (by positivity) (by linarith)
      _ ≤ (rgaEps n t) ^ 2 / (512 * (t : ℝ)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = (rgaEps n t / 2) ^ 2 / (2 * (t : ℝ) * 8 ^ 2) := by ring
  exact Real.exp_le_exp.mpr (by rw [neg_div, neg_div]; exact neg_le_neg hdiv)

/-- Azuma--Hoeffding tail bound for discrete-time supermartingales with step bounds `a k`
(Theorem ``, Wormald 1995 Lemma 1, `torus.tex:259-264`). -/
theorem thm_azuma {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) (a : ℕ → ℝ) (n : ℕ) (ha : ∀ k < n, 0 ≤ a k)
    (hbound : ∀ k < n, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ a k) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ M n ω - M 0 ω} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range n, (a k) ^ 2)) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  let V : ℝ := ∑ k ∈ Finset.range n, (a k) ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun k _ => sq_nonneg (a k)
  rcases hV_nonneg.eq_or_lt with hV_zero | hV_pos
  · have ha0 : ∀ k < n, a k = 0 := fun k hk => by
      have hsum : ∑ j ∈ Finset.range n, (a j) ^ 2 = 0 := hV_zero.symm
      have hsq : (a k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (a j)).mp hsum k
          (Finset.mem_range.mpr hk)
      exact sq_eq_zero_iff.mp hsq
    have hae0 : ∀ k ≤ n, ∀ᵐ ω ∂μ, M k ω = M 0 ω := by
      intro k hk
      induction k with
      | zero => exact ae_of_all _ fun _ => rfl
      | succ k ih =>
        have hk_lt : k < n := Nat.lt_of_succ_le hk
        filter_upwards [ih hk_lt.le, hbound k hk_lt] with ω h1 h2
        rw [ha0 k hk_lt] at h2
        have hsub : M (k + 1) ω - M k ω = 0 := abs_nonpos_iff.mp h2
        linarith
    have hbad : ∀ᵐ ω ∂μ, ¬(ε ≤ M n ω - M 0 ω) :=
      (hae0 n le_rfl).mono fun ω h => by rw [h, sub_self]; linarith
    have hnull : μ {ω | ε ≤ M n ω - M 0 ω} = 0 :=
      measure_mono_null (fun ω (h : ε ≤ M n ω - M 0 ω) => not_not.mpr h) (ae_iff.mp hbad)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  let lam : ℝ := ε / V
  have hlam : 0 < lam := by positivity
  have hdiff_bound : ∀ k ≤ n, ∀ᵐ ω ∂μ, |M k ω - M 0 ω| ≤ ∑ j ∈ Finset.range k, a j := by
    intro k hk
    induction k with
    | zero => exact ae_of_all _ fun ω => by simp
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      filter_upwards [ih hk_lt.le, hbound k hk_lt] with ω h1 h2
      calc |M (k + 1) ω - M 0 ω|
          = |(M (k + 1) ω - M k ω) + (M k ω - M 0 ω)| := by ring_nf
        _ ≤ |M (k + 1) ω - M k ω| + |M k ω - M 0 ω| := abs_add_le _ _
        _ ≤ a k + ∑ j ∈ Finset.range k, a j := add_le_add h2 h1
        _ = ∑ j ∈ Finset.range (k + 1), a j := by rw [Finset.sum_range_succ, add_comm]
  have hint_exp : ∀ k ≤ n, Integrable (fun ω => Real.exp (lam * (M k ω - M 0 ω))) μ := by
    intro k hk
    have hsm : StronglyMeasurable[ℱ k] (fun ω => M k ω - M 0 ω) :=
      (hM.stronglyAdapted k).sub ((hM.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le k)))
    refine ProbabilityTheory.integrable_exp_mul_of_mem_Icc
      (hsm.mono (ℱ.le k)).measurable.aemeasurable
      ((hdiff_bound k hk).mono fun ω hω => abs_le.mp hω)
  have hmgf_bound : ∀ k ≤ n,
      ∫ ω, Real.exp (lam * (M k ω - M 0 ω)) ∂μ ≤
        Real.exp ((∑ j ∈ Finset.range k, (a j) ^ 2) * lam ^ 2 / 2) := by
    intro k hk
    induction k with
    | zero =>
      simp only [sub_self, mul_zero, Real.exp_zero, integral_const, smul_eq_mul, probReal_univ,
        mul_one, Finset.range_zero, Finset.sum_empty, zero_mul, zero_div, le_refl]
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let E : Ω → ℝ := fun ω => Real.exp (lam * (M k ω - M 0 ω))
      have hE_sm : StronglyMeasurable[ℱ k] E :=
        Real.continuous_exp.comp_stronglyMeasurable
          (((hM.stronglyAdapted k).sub
            ((hM.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le k)))).const_mul lam)
      have hE_int : Integrable E μ := hint_exp k hk_lt.le
      rcases (ha k hk_lt).eq_or_lt with hak_zero | hak_pos
      · have hae_eq : (fun ω => Real.exp (lam * (M (k + 1) ω - M 0 ω))) =ᵐ[μ] E := by
          filter_upwards [hbound k hk_lt] with ω hω
          rw [← hak_zero] at hω
          have hsub : M (k + 1) ω - M k ω = 0 := abs_nonpos_iff.mp hω
          have harg : M (k + 1) ω - M 0 ω = M k ω - M 0 ω := by linarith
          dsimp [E]
          rw [harg]
        calc ∫ ω, Real.exp (lam * (M (k + 1) ω - M 0 ω)) ∂μ
            = ∫ ω, E ω ∂μ := integral_congr_ae hae_eq
          _ ≤ Real.exp ((∑ j ∈ Finset.range k, (a j) ^ 2) * lam ^ 2 / 2) := ih hk_lt.le
          _ = Real.exp ((∑ j ∈ Finset.range (k + 1), (a j) ^ 2) * lam ^ 2 / 2) := by
            rw [Finset.sum_range_succ, ← hak_zero]
            congr 1
            ring
      · let c : ℝ := a k
        have hc_pos : 0 < c := hak_pos
        let D : Ω → ℝ := fun ω => M (k + 1) ω - M k ω
        let α : ℝ := Real.exp (c ^ 2 * lam ^ 2 / 2)
        let κ : ℝ := (Real.exp (lam * c) - Real.exp (-lam * c)) / (2 * c)
        have hκ : 0 ≤ κ := div_nonneg
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by positivity)
        have hchord : (Real.exp (lam * c) + Real.exp (-lam * c)) / 2 ≤ α := by
          have hch := TauCeti.Probability.chord_le_exp (a := -c) (b := c)
            (by linarith) hc_pos.le (by linarith) lam
          have hc_ne : c ≠ 0 := hc_pos.ne'
          calc (Real.exp (lam * c) + Real.exp (-lam * c)) / 2
              = (c * Real.exp (lam * -c) - -c * Real.exp (lam * c)) / (c - -c) := by
                field_simp; ring
            _ ≤ _ := hch
            _ = α := by
                rw [sub_neg_eq_add, Real.nnNorm_of_nonneg (by linarith : 0 ≤ c + c)]
                push_cast
                congr 1
                ring
        have hexp_D : ∀ᵐ ω ∂μ, Real.exp (lam * D ω) ≤ α + κ * D ω := by
          filter_upwards [hbound k hk_lt] with ω hω
          have hD : -c ≤ D ω ∧ D ω ≤ c := abs_le.mp hω
          let θ₁ : ℝ := (c - D ω) / (2 * c)
          let θ₂ : ℝ := (c + D ω) / (2 * c)
          have hc_ne : c ≠ 0 := hc_pos.ne'
          have hθ₁ : 0 ≤ θ₁ := div_nonneg (by linarith) (by positivity : 0 ≤ 2 * c)
          have hθ₂ : 0 ≤ θ₂ := div_nonneg (by linarith) (by positivity : 0 ≤ 2 * c)
          have hθ_sum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; field_simp; ring
          have hconv := convexOn_exp.2
            (Set.mem_univ (-lam * c)) (Set.mem_univ (lam * c)) hθ₁ hθ₂ hθ_sum
          simp only [smul_eq_mul] at hconv
          have harg : θ₁ * (-lam * c) + θ₂ * (lam * c) = lam * D ω := by
            dsimp [θ₁, θ₂]; field_simp; ring
          have hrhs : θ₁ * Real.exp (-lam * c) + θ₂ * Real.exp (lam * c) =
              (Real.exp (lam * c) + Real.exp (-lam * c)) / 2 + κ * D ω := by
            dsimp [θ₁, θ₂, κ]; field_simp; ring
          rw [harg, hrhs] at hconv
          exact hconv.trans (add_le_add hchord le_rfl)
        have hD_int : Integrable D μ := (hM.integrable (k + 1)).sub (hM.integrable k)
        have hED_int : Integrable (fun ω => E ω * D ω) μ := by
          refine hD_int.bdd_mul (c := Real.exp (lam * ∑ j ∈ Finset.range k, a j))
            (hE_sm.mono (ℱ.le k)).aestronglyMeasurable ?_
          filter_upwards [hdiff_bound k hk_lt.le] with ω hω
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left (abs_le.mp hω).2 hlam.le
        have hcond_D : μ[D | ℱ k] ≤ᵐ[μ] 0 := by
          have hself : μ[M k | ℱ k] = M k :=
            condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyAdapted k) (hM.integrable k)
          filter_upwards [condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k),
            hM.condExp_ae_le (Nat.le_succ k)] with ω hsub hle
          dsimp only [Pi.sub_apply] at hsub
          rw [hself] at hsub
          change μ[M (k + 1) - M k | ℱ k] ω ≤ 0
          rw [hsub]
          exact sub_nonpos.mpr hle
        have hED_le : ∫ ω, E ω * D ω ∂μ ≤ 0 := by
          have hpull : μ[E * D | ℱ k] =ᵐ[μ] E * μ[D | ℱ k] :=
            condExp_mul_of_stronglyMeasurable_left hE_sm hED_int hD_int
          calc ∫ ω, E ω * D ω ∂μ
              = ∫ ω, (μ[E * D | ℱ k]) ω ∂μ := (integral_condExp (ℱ.le k)).symm
            _ = ∫ ω, (E * μ[D | ℱ k]) ω ∂μ := integral_congr_ae hpull
            _ ≤ 0 := by
                refine integral_nonpos_of_ae ?_
                filter_upwards [hcond_D] with ω hω
                exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hω
        have hpoint : (fun ω => Real.exp (lam * (M (k + 1) ω - M 0 ω))) ≤ᵐ[μ]
            fun ω => α * E ω + κ * (E ω * D ω) := by
          filter_upwards [hexp_D] with ω hω
          have hadd : lam * (M (k + 1) ω - M 0 ω) = lam * (M k ω - M 0 ω) + lam * D ω := by
            dsimp [D]; ring
          rw [hadd, Real.exp_add]
          calc E ω * Real.exp (lam * D ω)
              ≤ E ω * (α + κ * D ω) := mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
            _ = α * E ω + κ * (E ω * D ω) := by ring
        calc ∫ ω, Real.exp (lam * (M (k + 1) ω - M 0 ω)) ∂μ
            ≤ ∫ ω, (α * E ω + κ * (E ω * D ω)) ∂μ :=
              integral_mono_ae (hint_exp (k + 1) hk)
                ((hE_int.const_mul α).add (hED_int.const_mul κ)) hpoint
          _ = α * ∫ ω, E ω ∂μ + κ * ∫ ω, E ω * D ω ∂μ := by
              rw [integral_add (hE_int.const_mul α) (hED_int.const_mul κ),
                integral_const_mul, integral_const_mul]
          _ ≤ α * Real.exp ((∑ j ∈ Finset.range k, (a j) ^ 2) * lam ^ 2 / 2) + κ * 0 :=
              add_le_add (mul_le_mul_of_nonneg_left (ih hk_lt.le) (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_left hED_le hκ)
          _ = Real.exp ((∑ j ∈ Finset.range (k + 1), (a j) ^ 2) * lam ^ 2 / 2) := by
              rw [mul_zero, add_zero, ← Real.exp_add, Finset.sum_range_succ]
              dsimp [α, c]
              congr 1
              ring
  have hset : {ω | ε ≤ M n ω - M 0 ω} =
      {ω | Real.exp (lam * ε) ≤ Real.exp (lam * (M n ω - M 0 ω))} := by
    ext ω
    change (ε ≤ M n ω - M 0 ω) ↔ Real.exp (lam * ε) ≤ Real.exp (lam * (M n ω - M 0 ω))
    rw [Real.exp_le_exp]
    exact ⟨fun h => mul_le_mul_of_nonneg_left h hlam.le, fun h => le_of_mul_le_mul_left h hlam⟩
  have hmarkov : Real.exp (lam * ε) *
      μ.real {ω | Real.exp (lam * ε) ≤ Real.exp (lam * (M n ω - M 0 ω))} ≤
      ∫ ω, Real.exp (lam * (M n ω - M 0 ω)) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (hint_exp n le_rfl) _
  calc μ.real {ω | ε ≤ M n ω - M 0 ω}
      ≤ (Real.exp (lam * ε))⁻¹ * ∫ ω, Real.exp (lam * (M n ω - M 0 ω)) ∂μ := by
        rw [hset, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
        exact hmarkov
    _ ≤ Real.exp (-(lam * ε)) * Real.exp (V * lam ^ 2 / 2) := by
        rw [← Real.exp_neg]
        exact mul_le_mul_of_nonneg_left (hmgf_bound n le_rfl) (Real.exp_pos _).le
    _ = Real.exp (-ε ^ 2 / (2 * V)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [lam]
        have hV_ne : V ≠ 0 := hV_pos.ne'
        field_simp
        ring

/-- Constant-step Azuma--Hoeffding tail bound for discrete-time supermartingales
(Theorem ``, Wormald 1995 Lemma 1, `torus.tex:259-264`, specialized to uniform
step bound `c`). -/
theorem supermartingale_measureReal_sub_ge_le_exp_const {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (hbound : ∀ k < n, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ M n ω - M 0 ω} ≤ Real.exp (-ε ^ 2 / (2 * (n : ℝ) * c ^ 2)) := by
  refine (thm_azuma hM (fun _ => c) n (fun _ _ => hc) hbound hε).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]

/-- Azuma--Hoeffding tail bound for `shiftedUpperProc` at step `t`. -/
theorem prob_shiftedUpperProc_sub_ge_le {n T t : ℕ} (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n)
    (ht1 : 1 ≤ t) (htT : t ≤ T) (ℓ : Line n) :
    (rgaMeasure n T).real
        {ω | rgaEps n t / 2 ≤ shiftedUpperProc ℓ t ω - shiftedUpperProc ℓ 0 ω} ≤
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512) := by
  have hn1 : 1 ≤ n := by have := ((isLargeRGAN_def n).mp hn).1; omega
  have hbound : ∀ k < t, ∀ᵐ ω ∂(rgaMeasure n T),
      |shiftedUpperProc ℓ (k + 1) ω - shiftedUpperProc ℓ k ω| ≤ 8 := fun k _ =>
    ae_of_all _ fun ω => abs_shiftedUpperProc_sub_le hn hT ℓ k ω
  have hε : 0 ≤ rgaEps n t / 2 :=
    div_nonneg (rgaEps_pos_of_le_horizon hn1 (le_trans htT hT)).le (by norm_num)
  exact (supermartingale_measureReal_sub_ge_le_exp_const (supermartingale_shiftedUpperProc hn hT ℓ)
    (by norm_num : (0 : ℝ) ≤ 8) t hbound hε).trans (exp_azuma_exponent_le hn1 hT ht1 htT)

/-- Azuma--Hoeffding tail bound for `shiftedLowerProc` at step `t`. -/
theorem prob_shiftedLowerProc_sub_ge_le {n T t : ℕ} (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n)
    (ht1 : 1 ≤ t) (htT : t ≤ T) (ℓ : Line n) :
    (rgaMeasure n T).real
        {ω | rgaEps n t / 2 ≤ shiftedLowerProc ℓ t ω - shiftedLowerProc ℓ 0 ω} ≤
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512) := by
  have hn1 : 1 ≤ n := by have := ((isLargeRGAN_def n).mp hn).1; omega
  have hbound : ∀ k < t, ∀ᵐ ω ∂(rgaMeasure n T),
      |shiftedLowerProc ℓ (k + 1) ω - shiftedLowerProc ℓ k ω| ≤ 8 := fun k _ =>
    ae_of_all _ fun ω => abs_shiftedLowerProc_sub_le hn hT ℓ k ω
  have hε : 0 ≤ rgaEps n t / 2 :=
    div_nonneg (rgaEps_pos_of_le_horizon hn1 (le_trans htT hT)).le (by norm_num)
  exact (supermartingale_measureReal_sub_ge_le_exp_const (supermartingale_shiftedLowerProc hn hT ℓ)
    (by norm_num : (0 : ℝ) ≤ 8) t hbound hε).trans (exp_azuma_exponent_le hn1 hT ht1 htT)

/-! ### Union Bound and Dynamic Concentration -/

private theorem rgaBadAt_rgaStopTime_of_le {n T : ℕ} {ω : RGATraj n T}
    (hstop : rgaStopTime ω ≤ T) : rgaBadAt ω (rgaStopTime ω) := by
  have hlt_all : ∀ s < rgaStopTime ω, ¬rgaBadAt ω s :=
    (le_rgaStopTime_iff hstop).mp le_rfl
  have hnot_le : ¬(∀ s ≤ rgaStopTime ω, ¬rgaBadAt ω s) := by
    rw [← lt_rgaStopTime_iff hstop]; exact lt_irrefl _
  push Not at hnot_le
  obtain ⟨s, hs_le, hs_bad⟩ := hnot_le
  have hs_eq : s = rgaStopTime ω :=
    le_antisymm hs_le (not_lt.mp fun hlt => hlt_all s hlt hs_bad)
  exact hs_eq ▸ hs_bad

/-- Quantitative union bound for failure of dynamic concentration in the large-$n$ regime. -/
theorem prob_not_isConcentratedRGATraj_le_of_large {n T : ℕ} (hn : IsLargeRGAN n)
    (hT : T ≤ rgaHorizon n) :
    (rgaMeasure n T).real {ω | ¬IsConcentratedRGATraj ω} ≤
      8 * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512) := by
  have hn1 : 1 ≤ n := by have := ((isLargeRGAN_def n).mp hn).1; omega
  let badEvt : Line n → ℕ → Set (RGATraj n T) := fun ℓ t =>
    {ω | rgaEps n t / 2 ≤ shiftedUpperProc ℓ t ω - shiftedUpperProc ℓ 0 ω} ∪
      {ω | rgaEps n t / 2 ≤ shiftedLowerProc ℓ t ω - shiftedLowerProc ℓ 0 ω}
  have hsub : {ω : RGATraj n T | ¬IsConcentratedRGATraj ω} ⊆
      {ω | ¬IsValidRGATraj ω} ∪
        ⋃ ℓ : Line n, ⋃ t ∈ Finset.Icc 1 T, badEvt ℓ t := by
    intro ω hnot
    by_cases hω : IsValidRGATraj ω
    · right
      have hstop : rgaStopTime ω ≤ T := not_lt.mp fun hgt =>
        hnot (isConcentratedRGATraj_of_lt_rgaStopTime hn hT hω hgt)
      set t := rgaStopTime ω
      have ht1 : 1 ≤ t := one_le_rgaStopTime hn1 ω
      obtain ⟨ℓ, hunocc, hgt⟩ := (rgaBadAt_def ω t).mp (rgaBadAt_rgaStopTime_of_le hstop)
      have htℓ : t ≤ rgaLineStopTime ω ℓ :=
        (le_rgaLineStopTime_iff hstop).mpr ⟨le_rfl, hunocc⟩
      have heps0_pos : 0 < rgaEps n 0 := rgaEps_pos_of_le_horizon hn1 (Nat.zero_le _)
      refine Set.mem_iUnion.mpr ⟨ℓ, Set.mem_iUnion₂.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, hstop⟩, ?_⟩⟩
      rcases lt_abs.mp hgt with hpos | hneg
      · left
        rw [Set.mem_ofPred_eq, shiftedUpperProc_eq_of_le ℓ htℓ, shiftedUpperProc_zero]
        linarith
      · right
        rw [Set.mem_ofPred_eq, shiftedLowerProc_eq_of_le ℓ htℓ, shiftedLowerProc_zero]
        linarith
    · exact Or.inl hω
  have hnull : (rgaMeasure n T).real {ω | ¬IsValidRGATraj ω} = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_isValidRGATraj n T), ENNReal.toReal_zero]
  have hcard_line : (Fintype.card (Line n) : ℝ) = 4 * (n : ℝ) := by
    simp only [Fintype.card_prod, card_lineKind, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have hcard_Icc : ((Finset.Icc 1 T).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast le_trans hT (rgaHorizon_le n)
  have hbad_le : ∀ ℓ : Line n, ∀ t ∈ Finset.Icc 1 T,
      (rgaMeasure n T).real (badEvt ℓ t) ≤
        2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512) := fun ℓ t ht => by
    have ht1 := (Finset.mem_Icc.mp ht).1
    have htT := (Finset.mem_Icc.mp ht).2
    have hu := prob_shiftedUpperProc_sub_ge_le hn hT ht1 htT ℓ
    have hl := prob_shiftedLowerProc_sub_ge_le hn hT ht1 htT ℓ
    exact (measureReal_union_le _ _).trans (by linarith)
  calc (rgaMeasure n T).real {ω | ¬IsConcentratedRGATraj ω}
      ≤ (rgaMeasure n T).real
          ({ω | ¬IsValidRGATraj ω} ∪ ⋃ ℓ : Line n, ⋃ t ∈ Finset.Icc 1 T, badEvt ℓ t) :=
        measureReal_mono hsub
    _ ≤ (rgaMeasure n T).real {ω | ¬IsValidRGATraj ω} +
          (rgaMeasure n T).real (⋃ ℓ : Line n, ⋃ t ∈ Finset.Icc 1 T, badEvt ℓ t) :=
        measureReal_union_le _ _
    _ = (rgaMeasure n T).real (⋃ ℓ : Line n, ⋃ t ∈ Finset.Icc 1 T, badEvt ℓ t) := by
        rw [hnull, zero_add]
    _ ≤ ∑ ℓ : Line n, (rgaMeasure n T).real (⋃ t ∈ Finset.Icc 1 T, badEvt ℓ t) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ ℓ : Line n, ∑ t ∈ Finset.Icc 1 T, (rgaMeasure n T).real (badEvt ℓ t) :=
        Finset.sum_le_sum fun ℓ _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ℓ : Line n, ∑ _t ∈ Finset.Icc 1 T,
          (2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512)) :=
        Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun t ht => hbad_le ℓ t ht
    _ = (4 * (n : ℝ)) * ((Finset.Icc 1 T).card : ℝ) *
          (2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_line]; ring
    _ ≤ (4 * (n : ℝ)) * (n : ℝ) * (2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512)) := by
        have hexp_nn : 0 ≤ 2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512) := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_Icc (by positivity)) hexp_nn
    _ = 8 * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512) := by ring

private theorem eventually_poly_exp_le_exp_rpow :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      8 * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512) ≤
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100))) := by
  let y : ℕ → ℝ := fun n => (n : ℝ) ^ ((1 : ℝ) / 50) / 1024
  have hy_top : Tendsto y atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 1024)
  have h100 : Tendsto (fun n : ℕ => (y n) ^ 100 * Real.exp (-y n)) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100).comp hy_top
  have hc_pos : (0 : ℝ) < (8 * (1024 : ℝ) ^ 100)⁻¹ := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp h100).2 _ hc_pos)
  have hx_top : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hx_top.eventually_ge_atTop (1024 : ℝ))
  refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h1 := le_of_lt (hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  have h2 := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hn2_eq : (n : ℝ) ^ 2 = (1024 : ℝ) ^ 100 * (y n) ^ 100 := by
    dsimp [y]
    rw [div_pow, mul_div_cancel₀ _ (by positivity : (1024 : ℝ) ^ 100 ≠ 0)]
    conv_rhs =>
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        show ((1 : ℝ) / 50) * ((100 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hprod_le : 8 * (n : ℝ) ^ 2 * Real.exp (-y n) ≤ 1 := by
    rw [hn2_eq, show 8 * ((1024 : ℝ) ^ 100 * (y n) ^ 100) * Real.exp (-y n) =
      (8 * (1024 : ℝ) ^ 100) * ((y n) ^ 100 * Real.exp (-y n)) by ring]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity : (8 * (1024 : ℝ) ^ 100 : ℝ) ≠ 0))
  have hx2_eq : (n : ℝ) ^ ((1 : ℝ) / 50) = ((n : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1; norm_num
  have hyn_ge : (n : ℝ) ^ ((1 : ℝ) / 100) ≤ y n := by
    dsimp [y]; rw [hx2_eq, le_div_iff₀ (by norm_num : (0 : ℝ) < 1024), sq]
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn_pos.le _)
  have hexp_split : Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512) ≤
      Real.exp (-y n) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [y] at hyn_ge ⊢; linarith)
  calc 8 * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 50)) / 512)
      ≤ 8 * (n : ℝ) ^ 2 * (Real.exp (-y n) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100)))) :=
        mul_le_mul_of_nonneg_left hexp_split (by positivity)
    _ = (8 * (n : ℝ) ^ 2 * Real.exp (-y n)) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100))) := by ring
    _ ≤ 1 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100))) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.exp_nonneg _)
    _ = Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100))) := one_mul _

/-- Dynamic concentration for Algorithm 1: for all sufficiently large $n$, running to horizon
$T = \lfloor (1 - n^{-\alpha}) n \rfloor$ satisfies `IsConcentratedRGATraj` with failure
probability at most $\exp(-n^{1/100})$. -/
theorem prop_dynamic_concentration :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (rgaMeasure n (rgaHorizon n)).real {ω | ¬IsConcentratedRGATraj ω} ≤
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100))) := by
  obtain ⟨N₁, hN₁⟩ := eventually_isLargeRGAN
  obtain ⟨N₂, hN₂⟩ := eventually_poly_exp_le_exp_rpow
  exact ⟨max N₁ N₂, fun n hn =>
    (prob_not_isConcentratedRGATraj_le_of_large
      (hN₁ n (le_trans (le_max_left _ _) hn)) le_rfl).trans
      (hN₂ n (le_trans (le_max_right _ _) hn))⟩

/-- Asymptotic w.h.p. dynamic concentration: the probability that Algorithm 1 produces a
concentrated trajectory tends to $1$ as $n \to \infty$. -/
theorem tendsto_prob_isConcentratedRGATraj :
    Tendsto (fun n => (rgaMeasure n (rgaHorizon n)).real {ω | IsConcentratedRGATraj ω})
      atTop (nhds 1) := by
  obtain ⟨N₀, hN₀⟩ := prop_dynamic_concentration
  have hexp_zero :
      Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100)))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop)
  have hlower :
      Tendsto (fun n : ℕ => 1 - Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100)))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hexp_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀] with n hn
    have _ := discreteMeasurableSpace_rgaTraj n (rgaHorizon n)
    have hcompl : (rgaMeasure n (rgaHorizon n)).real {ω | ¬IsConcentratedRGATraj ω} =
        1 - (rgaMeasure n (rgaHorizon n)).real {ω | IsConcentratedRGATraj ω} := by
      simpa [Set.compl_ofPred] using
        probReal_compl_eq_one_sub (μ := rgaMeasure n (rgaHorizon n))
          (s := {ω | IsConcentratedRGATraj ω}) MeasurableSet.of_discrete
    linarith [hN₀ n hn]
  · exact Eventually.of_forall fun n =>
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])

end Papers.arxiv_2105_11431
