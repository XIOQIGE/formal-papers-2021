module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.StationaryDistribution
public import Papers.arxiv_2108_06007.TabooPotential

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cesàro Ergodic Convergence under Threshold Policies

Formalization of the Cesàro ergodic theorem `tendsto_cesaro_of_thresholdPolicy` for any
linearly bounded observable under a `ThresholdPolicy` from any initial state `x₀`, and its
specializations `hasAvgAoIR_thresholdPolicy_tsum`, `hasAvgEnergy_thresholdPolicy_tsum`, and
`hasAvgCost_thresholdPolicy_tsum`, under standard Lean axioms.

## Main declarations

- `tendsto_cesaro_of_thresholdPolicy`
- `hasAvgAoIR_thresholdPolicy_tsum`
- `hasAvgEnergy_thresholdPolicy_tsum`
- `hasAvgCost_thresholdPolicy_tsum`

## Source correspondence

Supports Theorem 1 (`\label{thm:closed}`, Appendix K `\label{proof:closed}`) of
`AgeVSenergy.tex` (`arXiv:2108.06007v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma summable_pmf_toReal {α : Type*} (q : PMF α) :
    Summable (fun x : α ↦ (q x).toReal) :=
  ENNReal.summable_toReal (q.tsum_coe ▸ ENNReal.one_ne_top)

private lemma tsum_pmf_toReal {α : Type*} (q : PMF α) : ∑' x : α, (q x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq q.apply_ne_top, q.tsum_coe, ENNReal.toReal_one]

private lemma abs_tsum_mul_le {α : Type*} {w g b : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hg : ∀ x, |g x| ≤ b x) (hsg : Summable (fun x ↦ w x * g x))
    (hsb : Summable (fun x ↦ w x * b x)) :
    |∑' x, w x * g x| ≤ ∑' x, w x * b x :=
  (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsg.norm).trans
    (Summable.tsum_le_tsum (fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_left (hg x) (hw x)) hsg.norm hsb)

private lemma summable_stateDistAt_mul {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {π : MarkovPolicy} {x₀ : AoIState} {k : ℕ} (g : AoIState → ℝ) :
    Summable (fun x : AoIState ↦ (stateDistAt p hp0 hp1 π x₀ k x).toReal * g x) :=
  summable_of_aoiR_gt_eq_zero (N := x₀.aoiR + k) fun x hx ↦ by
    have : stateDistAt p hp0 hp1 π x₀ k x = 0 := by
      by_contra hne; exact absurd (stateDistAt_support_aoiR_le hne) (not_le.mpr hx)
    simp [this]

private lemma uniform_aoiR_moment_bound (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (x₀ : AoIState) :
    ∃ M : ℝ, ∀ K : ℕ,
      (∑' y : AoIState,
        (stateDistAt params.p params.hp0.le params.hp1.le
          tp.toPolicy.toMarkov x₀ K y).toReal * (y.aoiR : ℝ)) ≤ M := by
  have hp0 := params.hp0.le; have hp1 := params.hp1.le; have h1p := sub_nonneg.mpr hp1
  have hdrift : ∀ x : AoIState,
      (∑' y : AoIState,
        (transitionPMF params.p hp0 hp1 x (tp.toPolicy x) y).toReal * (y.aoiR : ℝ)) ≤
        params.p * (x.aoiR : ℝ) + ((tp.θR : ℝ) + 1) := fun x ↦ by
    rw [tsum_transitionPMF_toReal_mul]
    by_cases hR : x.aoiR < tp.θR
    · have h1 : ((x.ofNextSlotAges (tp.toPolicy x).sense (tp.toPolicy x).transmit true).aoiR : ℝ) ≤
          (tp.θR : ℝ) := by exact_mod_cast (x.ofNextSlotAges_aoiR_le _ _ true).trans hR
      have h2 : ((x.ofNextSlotAges (tp.toPolicy x).sense (tp.toPolicy x).transmit false).aoiR : ℝ) ≤
          (tp.θR : ℝ) := by exact_mod_cast (x.ofNextSlotAges_aoiR_le _ _ false).trans hR
      nlinarith [mul_nonneg hp0 (Nat.cast_nonneg (α := ℝ) x.aoiR)]
    · have hgeR := not_lt.mp hR
      by_cases hT : x.aoiT < tp.θT
      · rw [tp.toPolicy_retransmit_of_ge hgeR hT]
        simp only [StatusUpdateAction.sense_retransmit, StatusUpdateAction.transmit_retransmit,
          AoIState.ofNextSlotAges_retransmit_succ, AoIState.ofNextSlotAges_retransmit_fail,
          AoIState.stepRetransmitSucc_aoiR, AoIState.stepSleep_aoiR]
        have hTR : ((x.aoiT + 1 : ℕ) : ℝ) ≤ (tp.θR : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hT).trans tp.θT_le_θR
        have h1 : (1 - params.p) * ((x.aoiT : ℝ) + 1) ≤ (tp.θR : ℝ) := by
          calc (1 - params.p) * ((x.aoiT : ℝ) + 1)
              ≤ 1 * (tp.θR : ℝ) := mul_le_mul (by linarith) (by push_cast at hTR; exact hTR)
                (by positivity) zero_le_one
            _ = tp.θR := one_mul _
        push_cast; linarith
      · rw [tp.toPolicy_senseTransmit_of_ge hgeR (not_lt.mp hT)]
        simp only [StatusUpdateAction.sense_senseTransmit,
          StatusUpdateAction.transmit_senseTransmit, AoIState.ofNextSlotAges_senseTransmit_succ,
          AoIState.ofNextSlotAges_senseTransmit_fail, AoIState.init_aoiR,
          AoIState.stepSenseOnly_aoiR, Nat.cast_one, Nat.cast_add]
        linarith [Nat.cast_nonneg (α := ℝ) tp.θR]
  set M := max (x₀.aoiR : ℝ) (((tp.θR : ℝ) + 1) / (1 - params.p))
  refine ⟨M, fun K ↦ ?_⟩
  set d := stateDistAt params.p hp0 hp1 tp.toPolicy.toMarkov x₀
  induction K with
  | zero =>
    rw [show (fun y : AoIState ↦ (d 0 y).toReal * (y.aoiR : ℝ)) =
        fun y ↦ if y = x₀ then (x₀.aoiR : ℝ) else 0 from funext fun y ↦ by
      simp only [d, stateDistAt_zero, PMF.pure_apply]; split_ifs with h <;> simp [h],
      tsum_ite_eq]; exact le_max_left _ _
  | succ k ih =>
    have hnext : (∑' y : AoIState, (d (k + 1) y).toReal * (y.aoiR : ℝ)) =
        ∑' x : AoIState, (d k x).toReal * ∑' y : AoIState,
          (transitionPMF params.p hp0 hp1 x (tp.toPolicy x) y).toReal * (y.aoiR : ℝ) := by
      change (∑' y : AoIState,
        ((stateDistAt params.p hp0 hp1 tp.toPolicy.toMarkov x₀ (k + 1)) y).toReal *
        (y.aoiR : ℝ)) = _
      rw [stateDistAt_succ, tsum_pmfBind_toReal_mul_of_bdd (d k)
        (fun x ↦ (tp.toPolicy.toMarkov k x).bind (transitionPMF params.p hp0 hp1 x))
        (fun y ↦ (y.aoiR : ℝ)) (M := ((x₀.aoiR + k + 1 : ℕ) : ℝ)) fun a b ha hb ↦ ?_]
      · exact tsum_congr fun x ↦ by rw [DeterministicPolicy.toMarkov_apply, PMF.pure_bind]
      · rw [DeterministicPolicy.toMarkov_apply, PMF.pure_bind] at hb
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (transitionPMF_support_aoiR_le hb).trans
          (Nat.add_le_add_right (stateDistAt_support_aoiR_le ha) 1)
    have hrew : (fun x : AoIState ↦
        (d k x).toReal * (params.p * (x.aoiR : ℝ) + ((tp.θR : ℝ) + 1))) =
        fun x ↦ params.p * ((d k x).toReal * (x.aoiR : ℝ)) +
          (d k x).toReal * ((tp.θR : ℝ) + 1) := funext fun x ↦ by ring
    have hsumR : Summable (fun x : AoIState ↦
        (d k x).toReal * (params.p * (x.aoiR : ℝ) + ((tp.θR : ℝ) + 1))) := by
      rw [hrew]; exact ((summable_stateDistAt_mul _).mul_left _).add (summable_stateDistAt_mul _)
    have hle : (∑' y : AoIState, (d (k + 1) y).toReal * (y.aoiR : ℝ)) ≤
        params.p * (∑' x : AoIState, (d k x).toReal * (x.aoiR : ℝ)) + ((tp.θR : ℝ) + 1) := by
      rw [hnext]
      calc ∑' x : AoIState, (d k x).toReal * ∑' y : AoIState,
            (transitionPMF params.p hp0 hp1 x (tp.toPolicy x) y).toReal * (y.aoiR : ℝ)
          ≤ ∑' x : AoIState, (d k x).toReal * (params.p * (x.aoiR : ℝ) + ((tp.θR : ℝ) + 1)) :=
              Summable.tsum_le_tsum
                (fun x ↦ mul_le_mul_of_nonneg_left (hdrift x) ENNReal.toReal_nonneg)
                (summable_stateDistAt_mul _) hsumR
        _ = params.p * (∑' x : AoIState, (d k x).toReal * (x.aoiR : ℝ)) + ((tp.θR : ℝ) + 1) := by
              rw [hrew, Summable.tsum_add ((summable_stateDistAt_mul _).mul_left _)
                (summable_stateDistAt_mul _), tsum_mul_left, tsum_mul_right,
                tsum_pmf_toReal, one_mul]
    have hM : ((tp.θR : ℝ) + 1) ≤ (1 - params.p) * M :=
      (div_le_iff₀' (sub_pos.mpr params.hp1)).mp (le_max_right _ _)
    nlinarith

private lemma tsum_pmf_sub_const (q : PMF AoIState) {f : AoIState → ℝ}
    (hf : Summable (fun x : AoIState ↦ (q x).toReal * f x)) (c : ℝ) :
    (∑' x : AoIState, (q x).toReal * (f x - c)) = (∑' x : AoIState, (q x).toReal * f x) - c := by
  rw [show (fun x : AoIState ↦ (q x).toReal * (f x - c)) =
      fun x ↦ (q x).toReal * f x - (q x).toReal * c from funext fun x ↦ by ring,
    Summable.tsum_sub hf ((summable_pmf_toReal q).mul_right c),
    tsum_mul_right, tsum_pmf_toReal, one_mul]

/-- Cesàro ergodic convergence under any `ThresholdPolicy` and linearly bounded observable `f`. -/
theorem tendsto_cesaro_of_thresholdPolicy (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (x₀ : AoIState) {f : AoIState → ℝ} {C₁ C₂ : ℝ}
    (hf : ∀ x : AoIState, |f x| ≤ C₁ * (x.aoiR : ℝ) + C₂) :
    Filter.Tendsto
      (fun K : ℕ ↦
        (∑ k ∈ Finset.range K,
          ∑' x : AoIState,
            (stateDistAt params.p params.hp0.le params.hp1.le
              tp.toPolicy.toMarkov x₀ k x).toReal * f x) / (K : ℝ))
      Filter.atTop
      (nhds (∑' x : AoIState,
        (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal * f x)) := by
  set π := stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
  let P : AoIState → AoIState → ℝ := fun a b ↦
    (transitionPMF params.p params.hp0.le params.hp1.le a (tp.toPolicy a) b).toReal
  set h₁ := poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy (fun _ ↦ 1)
  set h_f := poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy f
  have h₁_pos : 0 < h₁ AoIState.init := by
    have hsum := (poissonPotential_linear_bound params tp
      (f := fun _ ↦ (1 : ℝ)) (C₁ := 0) (C₂ := 1) (fun _ ↦ by norm_num)).1 AoIState.init
    have hle := hsum.le_tsum 0 fun n _ ↦
      tsum_nonneg fun y ↦ mul_nonneg (tabooIter_nonneg _ _ _ _ n _ y) zero_le_one
    have h0 : (∑' y : AoIState, tabooIter params.p params.hp0.le params.hp1.le
        tp.toPolicy 0 AoIState.init y * 1) = 1 := by
      rw [show (fun y ↦ tabooIter params.p params.hp0.le params.hp1.le
          tp.toPolicy 0 AoIState.init y * 1) =
          fun y ↦ if y = AoIState.init then 1 else 0 from funext fun y ↦ by
            rw [tabooIter_zero]; split_ifs <;> simp, tsum_ite_eq]
    rw [show h₁ AoIState.init = ∑' n, ∑' y, tabooIter params.p params.hp0.le params.hp1.le
      tp.toPolicy n AoIState.init y * 1 from poissonPotential_apply _ _ _ _ _ _]; linarith
  set c := h_f AoIState.init / h₁ AoIState.init
  set h : AoIState → ℝ := fun x ↦ h_f x - c * h₁ x
  have hP_sum : ∀ (x : AoIState) (g : AoIState → ℝ), Summable (fun y : AoIState ↦ P x y * g y) :=
    fun x g ↦ summable_of_aoiR_gt_eq_zero (N := x.aoiR + 1) fun y hy ↦ by
      have h0 : transitionPMF params.p params.hp0.le params.hp1.le x (tp.toPolicy x) y = 0 := by
        by_contra hne; exact absurd (transitionPMF_support_aoiR_le hne) (not_le.mpr hy)
      simp [P, h0]
  have hpoisson : ∀ x : AoIState, f x - c = h x - ∑' y : AoIState, P x y * h y := fun x ↦ by
    have hf_bell := poissonPotential_bellman params tp hf x
    have h1_bell := poissonPotential_bellman params tp
      (f := fun _ ↦ (1 : ℝ)) (C₁ := 0) (C₂ := 1) (fun _ ↦ by norm_num) x
    rw [show (fun y : AoIState ↦ P x y * h y) =
        fun y ↦ P x y * h_f y - c * (P x y * h₁ y) from funext fun y ↦ by simp only [h]; ring,
      Summable.tsum_sub (hP_sum x h_f) ((hP_sum x h₁).mul_left c), tsum_mul_left, hf_bell, h1_bell]
    simp only [h, c]; field_simp; ring
  obtain ⟨_, A₁, B₁, hA₁, hB₁, hbnd₁⟩ := poissonPotential_linear_bound params tp
    (f := fun _ ↦ (1 : ℝ)) (C₁ := 0) (C₂ := 1) (fun _ ↦ by norm_num)
  obtain ⟨_, Af, Bf, hAf, hBf, hbndf⟩ := poissonPotential_linear_bound params tp hf
  set A := Af + |c| * A₁; set B := Bf + |c| * B₁
  have hA : 0 ≤ A := add_nonneg hAf (mul_nonneg (abs_nonneg c) hA₁)
  have hB : 0 ≤ B := add_nonneg hBf (mul_nonneg (abs_nonneg c) hB₁)
  have hbnd_h : ∀ x : AoIState, |h x| ≤ A * (x.aoiR : ℝ) + B := fun x ↦ by
    have hsub : |h x| ≤ |h_f x| + |c| * |h₁ x| := by
      simpa [abs_mul] using abs_sub (h_f x) (c * h₁ x)
    have hmul := mul_le_mul_of_nonneg_left (hbnd₁ x) (abs_nonneg c)
    have heq : A * (x.aoiR : ℝ) + B =
        Af * (x.aoiR : ℝ) + Bf + |c| * (A₁ * (x.aoiR : ℝ) + B₁) := by simp only [A, B]; ring
    linarith [hsub, hbndf x, hmul, heq]
  have hc_eq : c = ∑' x : AoIState, (π x).toReal * f x := by
    have hsum_h := summable_stationaryPMF_mul_linear params tp hbnd_h
    have hsum_Ph : Summable (fun x : AoIState ↦ (π x).toReal * ∑' y : AoIState, P x y * h y) := by
      refine summable_stationaryPMF_mul_linear params tp (A := A) (B := A + B) fun x ↦ ?_
      rw [tsum_transitionPMF_toReal_mul]
      have ha1 : ((x.ofNextSlotAges (tp.toPolicy x).sense (tp.toPolicy x).transmit true).aoiR : ℝ) ≤
          (x.aoiR : ℝ) + 1 := by exact_mod_cast x.ofNextSlotAges_aoiR_le _ _ true
      have ha2 : ((x.ofNextSlotAges (tp.toPolicy x).sense
          (tp.toPolicy x).transmit false).aoiR : ℝ) ≤ (x.aoiR : ℝ) + 1 := by
        exact_mod_cast x.ofNextSlotAges_aoiR_le _ _ false
      have hb1 := (hbnd_h _).trans (add_le_add (mul_le_mul_of_nonneg_left ha1 hA) le_rfl)
      have hb2 := (hbnd_h _).trans (add_le_add (mul_le_mul_of_nonneg_left ha2 hA) le_rfl)
      have hp0 := params.hp0.le; have h1p := sub_nonneg.mpr params.hp1.le
      calc |(1 - params.p) * h (x.ofNextSlotAges (tp.toPolicy x).sense
              (tp.toPolicy x).transmit true) +
            params.p * h (x.ofNextSlotAges (tp.toPolicy x).sense
              (tp.toPolicy x).transmit false)|
          ≤ (1 - params.p) * |h (x.ofNextSlotAges (tp.toPolicy x).sense
              (tp.toPolicy x).transmit true)| +
            params.p * |h (x.ofNextSlotAges (tp.toPolicy x).sense
              (tp.toPolicy x).transmit false)| :=
            (abs_add_le _ _).trans_eq
              (by rw [abs_mul, abs_mul, abs_of_nonneg h1p, abs_of_nonneg hp0])
        _ ≤ (1 - params.p) * (A * ((x.aoiR : ℝ) + 1) + B) +
              params.p * (A * ((x.aoiR : ℝ) + 1) + B) := by nlinarith
        _ = A * (x.aoiR : ℝ) + (A + B) := by ring
    have hinv_h : (∑' x : AoIState, (π x).toReal * ∑' y : AoIState, P x y * h y) =
        ∑' y : AoIState, (π y).toReal * h y := by
      have hdom_prod : Summable (fun q : AoIState × AoIState ↦
          (π q.1).toReal * P q.1 q.2 * (A * ((q.1.aoiR : ℝ) + 1) + B)) := by
        rw [summable_prod_of_nonneg (fun q ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg) (by positivity))]
        refine ⟨fun x ↦ ?_, ?_⟩
        · rw [show (fun y : AoIState ↦ (π x).toReal * P x y * (A * ((x.aoiR : ℝ) + 1) + B)) =
              fun y ↦ P x y * ((π x).toReal * (A * ((x.aoiR : ℝ) + 1) + B)) from
            funext fun y ↦ by ring]; exact (summable_pmf_toReal _).mul_right _
        · rw [show (fun x : AoIState ↦
              ∑' y : AoIState, (π x).toReal * P x y * (A * ((x.aoiR : ℝ) + 1) + B)) =
              fun x ↦ (π x).toReal * (A * ((x.aoiR : ℝ) + 1) + B) from funext fun x ↦ by
            rw [show (fun y : AoIState ↦ (π x).toReal * P x y * (A * ((x.aoiR : ℝ) + 1) + B)) =
                fun y ↦ P x y * ((π x).toReal * (A * ((x.aoiR : ℝ) + 1) + B)) from
              funext fun y ↦ by ring, tsum_mul_right,
              show ∑' y : AoIState, P x y = 1 from tsum_pmf_toReal _, one_mul]]
          exact summable_stationaryPMF_mul_linear params tp (A := A) (B := A + B) fun x ↦ by
            rw [abs_of_nonneg (by positivity)]; linarith
      have hbind_eq := tsum_pmfBind_toReal_mul π
        (fun x ↦ transitionPMF params.p params.hp0.le params.hp1.le x (tp.toPolicy x)) h hdom_prod
        fun x y ↦ by
          by_cases hP0 : transitionPMF params.p params.hp0.le params.hp1.le x (tp.toPolicy x) y = 0
          · simp [P, hP0]
          · have haoi : (y.aoiR : ℝ) ≤ (x.aoiR : ℝ) + 1 := by
              exact_mod_cast transitionPMF_support_aoiR_le hP0
            exact mul_le_mul_of_nonneg_left ((hbnd_h y).trans (by nlinarith))
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [stationaryPMF_bind_eq params tp] at hbind_eq; exact hbind_eq.symm
    have hzero_diff : (∑' x : AoIState, (π x).toReal * (f x - c)) = 0 := by
      rw [show (fun x : AoIState ↦ (π x).toReal * (f x - c)) =
          fun x ↦ (π x).toReal * h x - (π x).toReal * ∑' y : AoIState, P x y * h y from
        funext fun x ↦ by rw [hpoisson x]; ring,
        Summable.tsum_sub hsum_h hsum_Ph, hinv_h, sub_self]
    rw [tsum_pmf_sub_const π (summable_stationaryPMF_mul_linear params tp hf) c] at hzero_diff
    linarith
  rw [← hc_eq]
  set d := stateDistAt params.p params.hp0.le params.hp1.le tp.toPolicy.toMarkov x₀
  have hstep_exp : ∀ k : ℕ, (∑' x : AoIState, (d k x).toReal * f x) - c =
      (∑' x : AoIState, (d k x).toReal * h x) - (∑' x : AoIState, (d (k + 1) x).toReal * h x) := by
    intro k
    have hnext : (∑' x : AoIState, (d (k + 1) x).toReal * h x) =
        ∑' x : AoIState, (d k x).toReal * ∑' y : AoIState, P x y * h y := by
      change (∑' x : AoIState, ((stateDistAt params.p params.hp0.le params.hp1.le
        tp.toPolicy.toMarkov x₀ (k + 1)) x).toReal * h x) = _
      rw [stateDistAt_succ, tsum_pmfBind_toReal_mul_of_bdd (d k) _ h
        (M := A * ((x₀.aoiR + k + 1 : ℕ) : ℝ) + B) fun a b ha hb ↦ ?_]
      · exact tsum_congr fun x ↦ by rw [DeterministicPolicy.toMarkov_apply, PMF.pure_bind]
      · rw [DeterministicPolicy.toMarkov_apply, PMF.pure_bind] at hb
        have hcast : (b.aoiR : ℝ) ≤ ((x₀.aoiR + k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (transitionPMF_support_aoiR_le hb).trans
            (Nat.add_le_add_right (stateDistAt_support_aoiR_le ha) 1)
        exact (hbnd_h b).trans (by nlinarith)
    rw [hnext, ← Summable.tsum_sub (summable_stateDistAt_mul h) (summable_stateDistAt_mul _),
      ← tsum_pmf_sub_const (d k) (summable_stateDistAt_mul f) c]
    exact tsum_congr fun x ↦ by rw [hpoisson x]; ring
  obtain ⟨M, hM⟩ := uniform_aoiR_moment_bound params tp x₀
  have hbound : ∀ K : ℕ, 1 ≤ K →
      ‖(∑ k ∈ Finset.range K, ∑' x : AoIState, (d k x).toReal * f x) / (K : ℝ) - c‖ ≤
        (|h x₀| + (A * M + B)) / (K : ℝ) := fun K hK ↦ by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hd0 : (∑' x : AoIState, (d 0 x).toReal * h x) = h x₀ := by
      rw [show (fun x : AoIState ↦ (d 0 x).toReal * h x) =
          fun x ↦ if x = x₀ then h x₀ else 0 from funext fun x ↦ by
            simp only [d, stateDistAt_zero, PMF.pure_apply]; split_ifs with hx <;> simp [hx],
        tsum_ite_eq]
    have hdK_bnd : |∑' x : AoIState, (d K x).toReal * h x| ≤ A * M + B := by
      have h1 := abs_tsum_mul_le (w := fun x ↦ (d K x).toReal) (g := h)
        (b := fun x ↦ A * (x.aoiR : ℝ) + B)
        (fun _ ↦ ENNReal.toReal_nonneg) hbnd_h
        (summable_stateDistAt_mul h) (summable_stateDistAt_mul _)
      have h2 : (∑' x : AoIState, (d K x).toReal * (A * (x.aoiR : ℝ) + B)) =
          A * (∑' x : AoIState, (d K x).toReal * (x.aoiR : ℝ)) + B := by
        rw [show (fun x : AoIState ↦ (d K x).toReal * (A * (x.aoiR : ℝ) + B)) =
            fun x ↦ A * ((d K x).toReal * (x.aoiR : ℝ)) + (d K x).toReal * B from
          funext fun x ↦ by ring, Summable.tsum_add ((summable_stateDistAt_mul _).mul_left A)
          (summable_stateDistAt_mul _), tsum_mul_left, tsum_mul_right, tsum_pmf_toReal, one_mul]
      linarith [mul_le_mul_of_nonneg_left (hM K) hA]
    have hdiff_eq : (∑ k ∈ Finset.range K, ∑' x : AoIState, (d k x).toReal * f x) / (K : ℝ) - c =
        (h x₀ - ∑' x : AoIState, (d K x).toReal * h x) / (K : ℝ) := by
      have h1 : (∑ k ∈ Finset.range K, ∑' x : AoIState, (d k x).toReal * f x) - (K : ℝ) * c =
          h x₀ - ∑' x : AoIState, (d K x).toReal * h x := by
        rw [show (∑ k ∈ Finset.range K, ∑' x : AoIState, (d k x).toReal * f x) - (K : ℝ) * c =
            ∑ k ∈ Finset.range K, ((∑' x : AoIState, (d k x).toReal * f x) - c) by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
        simp_rw [hstep_exp]; rw [Finset.sum_range_sub', hd0]
      rw [show (∑ k ∈ Finset.range K, ∑' x : AoIState, (d k x).toReal * f x) / (K : ℝ) - c =
          ((∑ k ∈ Finset.range K, ∑' x : AoIState, (d k x).toReal * f x) - (K : ℝ) * c) / (K : ℝ)
        from by field_simp [hKpos.ne'], h1]
    rw [hdiff_eq, Real.norm_eq_abs, abs_div, abs_of_pos hKpos]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl hdK_bnd)) hKpos.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Infinite-horizon average slot-start AoIR under any `ThresholdPolicy` exists and equals the
stationary expectation under `stationaryPMF` (independent of `tp.θSub` and `x₀`). -/
theorem hasAvgAoIR_thresholdPolicy_tsum (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (x₀ : AoIState) :
    HasAvgAoIR params.p params.hp0.le params.hp1.le tp.toPolicy.toMarkov x₀
      (∑' x : AoIState,
        (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal * (x.aoiR : ℝ)) :=
  tendsto_cesaro_of_thresholdPolicy params tp x₀
    (f := fun x : AoIState ↦ (x.aoiR : ℝ)) (C₁ := 1) (C₂ := 0) (fun x ↦ by simp)

/-- Infinite-horizon average stage energy consumption under any `ThresholdPolicy` exists and
equals the stationary expectation under `stationaryPMF` (independent of `x₀`). -/
theorem hasAvgEnergy_thresholdPolicy_tsum (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (x₀ : AoIState) :
    HasAvgEnergy params tp.toPolicy.toMarkov x₀
      (∑' x : AoIState,
        (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal *
          stageEnergy params (tp.toPolicy x)) := by
  have hrew : finiteHorizonAvgEnergy params tp.toPolicy.toMarkov x₀ =
      fun K : ℕ ↦ (∑ k ∈ Finset.range K, ∑' x : AoIState,
        (stateDistAt params.p params.hp0.le params.hp1.le
          tp.toPolicy.toMarkov x₀ k x).toReal * stageEnergy params (tp.toPolicy x)) / (K : ℝ) := by
    ext K
    have hfh : finiteHorizonAvgEnergy params tp.toPolicy.toMarkov x₀ K =
        (∑ k ∈ Finset.range K, stageExpectedEnergy params tp.toPolicy.toMarkov x₀ k) / K := rfl
    rw [hfh]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [stageExpectedEnergy_def]
    refine tsum_congr fun x ↦ ?_
    congr 1
    simp_rw [DeterministicPolicy.toMarkov_apply]
    rw [show (fun u : StatusUpdateAction ↦
        (PMF.pure (tp.toPolicy x) u).toReal * stageEnergy params u) =
        fun u : StatusUpdateAction ↦
          if u = tp.toPolicy x then stageEnergy params (tp.toPolicy x) else 0 from funext fun u ↦ by
            rw [PMF.pure_apply]; split_ifs with h <;> simp [h], tsum_ite_eq]
  change Filter.Tendsto (finiteHorizonAvgEnergy params tp.toPolicy.toMarkov x₀)
    Filter.atTop (nhds _)
  rw [hrew]
  refine tendsto_cesaro_of_thresholdPolicy params tp x₀
    (f := fun x : AoIState ↦ stageEnergy params (tp.toPolicy x))
    (C₁ := 0) (C₂ := params.eS + params.eT) fun x ↦ ?_
  rw [zero_mul, zero_add, abs_of_nonneg (stageEnergy_nonneg params (tp.toPolicy x))]
  exact stageEnergy_le params (tp.toPolicy x)

/-- Infinite-horizon average weighted cost under any `ThresholdPolicy` exists and equals the
weighted stationary expectation under `stationaryPMF`. -/
theorem hasAvgCost_thresholdPolicy_tsum (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (x₀ : AoIState) :
    HasAvgCost params tp.toPolicy.toMarkov x₀
      ((∑' x : AoIState,
        (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal * (x.aoiR : ℝ)) +
        params.ω * ∑' x : AoIState,
          (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal *
            stageEnergy params (tp.toPolicy x)) :=
  hasAvgCost_of_hasAvgAoIR_of_hasAvgEnergy params
    (hasAvgAoIR_thresholdPolicy_tsum params tp x₀)
    (hasAvgEnergy_thresholdPolicy_tsum params tp x₀)

end Papers.arxiv_2108_06007
