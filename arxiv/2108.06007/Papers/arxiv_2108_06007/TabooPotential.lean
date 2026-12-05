module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.MarkovChainAnalysis

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Taboo Transition Kernel and Poisson Potential

Formalization of the taboo transition kernel avoiding `AoIState.init = (1, 1)`, geometric hitting
decay, and Poisson/fundamental-matrix potential `poissonPotential` (linear growth bound and
Poisson-Bellman identity) under any `ThresholdPolicy`, under standard Lean axioms.

## Main declarations

- **Taboo transition kernel and iterates**: `tabooStep`, `tabooStep_def`, `tabooStep_apply`,
  `tabooIter`, `tabooIter_zero`, `tabooIter_succ`, `tabooIter_nonneg`, `tabooStep_nonneg`,
  `summable_tabooStep_mul`.
- **Poisson potential and Poisson equation**: `poissonPotential`, `poissonPotential_def`,
  `poissonPotential_apply`, `poissonPotential_linear_bound`, `poissonPotential_bellman`.

## Source correspondence

Supports the stationary/Cesàro ergodic theorem for Section V (`\label{thm:closed}`,
Appendix K `\label{proof:closed}`) of `AgeVSenergy.tex`
(`arXiv:2108.06007v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Taboo Transition Kernel Avoiding `AoIState.init` -/

/-- One-step taboo transition kernel avoiding `AoIState.init = (1, 1)`. -/
noncomputable def tabooStep (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (x y : AoIState) : ℝ :=
  if y = AoIState.init then 0 else (transitionPMF p hp0 hp1 x (μ x) y).toReal

theorem tabooStep_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : DeterministicPolicy) :
    tabooStep p hp0 hp1 μ =
      fun x y ↦ if y = AoIState.init then 0 else (transitionPMF p hp0 hp1 x (μ x) y).toReal := by
  unfold tabooStep; rfl

@[simp]
theorem tabooStep_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (x y : AoIState) :
    tabooStep p hp0 hp1 μ x y =
      if y = AoIState.init then 0 else (transitionPMF p hp0 hp1 x (μ x) y).toReal := by
  rw [tabooStep_def]

/-- `n`-step taboo transition weight avoiding `AoIState.init = (1, 1)`. -/
noncomputable def tabooIter (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) : ℕ → AoIState → AoIState → ℝ
  | 0, x, y => if y = x then 1 else 0
  | n + 1, x, y => ∑' z : AoIState, tabooIter p hp0 hp1 μ n x z * tabooStep p hp0 hp1 μ z y

@[simp]
theorem tabooIter_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (x y : AoIState) :
    tabooIter p hp0 hp1 μ 0 x y = if y = x then 1 else 0 := by
  unfold tabooIter; rfl

theorem tabooIter_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (n : ℕ) (x y : AoIState) :
    tabooIter p hp0 hp1 μ (n + 1) x y =
      ∑' z : AoIState, tabooIter p hp0 hp1 μ n x z * tabooStep p hp0 hp1 μ z y := by
  rw [tabooIter]

theorem tabooStep_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (x y : AoIState) : 0 ≤ tabooStep p hp0 hp1 μ x y := by
  rw [tabooStep_apply]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

private lemma tabooStep_support_aoiR {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {μ : DeterministicPolicy} {x y : AoIState} (h : tabooStep p hp0 hp1 μ x y ≠ 0) :
    y.aoiR ≤ x.aoiR + 1 := by
  rw [tabooStep_apply] at h; split_ifs at h with hy
  · exact absurd rfl h
  · exact transitionPMF_support_aoiR_le fun h0 ↦ h (by rw [h0]; simp)

theorem tabooIter_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (n : ℕ) (x y : AoIState) : 0 ≤ tabooIter p hp0 hp1 μ n x y := by
  induction n generalizing y with
  | zero => rw [tabooIter_zero]; split_ifs <;> norm_num
  | succ m ih =>
    rw [tabooIter_succ]; exact tsum_nonneg fun z ↦ mul_nonneg (ih z) (tabooStep_nonneg _ _ _ _ z y)

private lemma tabooIter_support_aoiR {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {μ : DeterministicPolicy} {n : ℕ} {x y : AoIState}
    (h : tabooIter p hp0 hp1 μ n x y ≠ 0) : y.aoiR ≤ x.aoiR + n := by
  induction n generalizing y with
  | zero =>
    rw [tabooIter_zero] at h; split_ifs at h with hyx
    · subst hyx; exact le_rfl
    · exact absurd rfl h
  | succ m ih =>
    rw [tabooIter_succ] at h
    have hex : ∃ z : AoIState, tabooIter p hp0 hp1 μ m x z * tabooStep p hp0 hp1 μ z y ≠ 0 := by
      by_contra hn; push Not at hn; exact h (by rw [tsum_congr fun z ↦ hn z, tsum_zero])
    obtain ⟨z, hz⟩ := hex; rw [mul_ne_zero_iff] at hz
    have := ih hz.1; have := tabooStep_support_aoiR hz.2; omega

private lemma summable_tabooIter_mul (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (n : ℕ) (x : AoIState) (g : AoIState → ℝ) :
    Summable (fun y : AoIState ↦ tabooIter p hp0 hp1 μ n x y * g y) :=
  summable_of_aoiR_gt_eq_zero (N := x.aoiR + n) fun y hy ↦ by
    have : tabooIter p hp0 hp1 μ n x y = 0 := by
      by_contra hne; exact absurd (tabooIter_support_aoiR hne) (not_le.mpr hy)
    rw [this, zero_mul]

private lemma summable_pmf_toReal {α : Type*} (q : PMF α) :
    Summable (fun x : α ↦ (q x).toReal) :=
  ENNReal.summable_toReal (q.tsum_coe ▸ ENNReal.one_ne_top)

private lemma tsum_pmf_toReal {α : Type*} (q : PMF α) : ∑' x : α, (q x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq q.apply_ne_top, q.tsum_coe, ENNReal.toReal_one]

theorem summable_tabooStep_mul (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (x : AoIState) (g : AoIState → ℝ) :
    Summable (fun y : AoIState ↦ tabooStep p hp0 hp1 μ x y * g y) :=
  summable_of_aoiR_gt_eq_zero (N := x.aoiR + 1) fun y hy ↦ by
    have : tabooStep p hp0 hp1 μ x y = 0 := by
      by_contra hne; exact absurd (tabooStep_support_aoiR hne) (not_le.mpr hy)
    rw [this, zero_mul]

private lemma tsum_tabooStep_le_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (x : AoIState) :
    (∑' y : AoIState, tabooStep p hp0 hp1 μ x y) ≤ 1 :=
  (Summable.tsum_le_tsum (fun y ↦ by
      rw [tabooStep_apply]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (by simpa only [mul_one] using summable_tabooStep_mul p hp0 hp1 μ x (fun _ ↦ 1))
    (summable_pmf_toReal _)).trans_eq (tsum_pmf_toReal _)

private lemma tabooIter_succ_left (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (n : ℕ) (x y : AoIState) :
    tabooIter p hp0 hp1 μ (n + 1) x y =
      ∑' z : AoIState, tabooStep p hp0 hp1 μ x z * tabooIter p hp0 hp1 μ n z y := by
  induction n generalizing x y with
  | zero =>
    rw [tabooIter_succ,
      show (fun z : AoIState ↦ tabooIter p hp0 hp1 μ 0 x z * tabooStep p hp0 hp1 μ z y) =
        fun z : AoIState ↦ if z = x then tabooStep p hp0 hp1 μ x y else 0 from funext fun z ↦ by
          rw [tabooIter_zero]; split_ifs with h <;> simp [h],
      show (fun z : AoIState ↦ tabooStep p hp0 hp1 μ x z * tabooIter p hp0 hp1 μ 0 z y) =
        fun z : AoIState ↦ if z = y then tabooStep p hp0 hp1 μ x y else 0 from funext fun z ↦ by
          rw [tabooIter_zero]; by_cases h : z = y
          · subst h; simp
          · simp [h, Ne.symm h],
      tsum_ite_eq, tsum_ite_eq]
  | succ m ih =>
    rw [tabooIter_succ]; simp_rw [ih _ _]
    rw [tsum_congr fun z ↦ (tsum_mul_right).symm,
      tsum_comm_of_aoiR_le (N₁ := x.aoiR + m + 1) (N₂ := x.aoiR + 1) fun z w h ↦ ?_]
    · exact tsum_congr fun w ↦ by
        simp_rw [mul_assoc]; rw [tsum_mul_left, ← tabooIter_succ]; congr 1; exact ih w y
    · simp only [ne_eq, mul_eq_zero, not_or] at h
      have := tabooStep_support_aoiR h.1.1; have := tabooIter_support_aoiR h.1.2; omega

/-! ### Geometric Taboo-Mass Contraction -/

private noncomputable def tabooMass (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (n : ℕ) (x : AoIState) : ℝ :=
  ∑' y : AoIState, tabooIter p hp0 hp1 μ n x y

private lemma tabooMass_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (n : ℕ) (x : AoIState) :
    tabooMass p hp0 hp1 μ (n + 1) x =
      ∑' z : AoIState, tabooStep p hp0 hp1 μ x z * tabooMass p hp0 hp1 μ n z := by
  rw [tabooMass]; conv_lhs => arg 1; ext y; rw [tabooIter_succ_left]
  rw [tsum_comm_of_aoiR_le (N₁ := x.aoiR + 1 + n) (N₂ := x.aoiR + 1) fun y z h ↦ ?_]
  · simp_rw [tsum_mul_left]; rfl
  · simp only [ne_eq, mul_eq_zero, not_or] at h
    have := tabooStep_support_aoiR h.1; have := tabooIter_support_aoiR h.2; omega

private lemma tabooMass_le_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (n : ℕ) (x : AoIState) : tabooMass p hp0 hp1 μ n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp [tabooMass]
  | succ m ih =>
    rw [tabooMass_succ]
    refine (Summable.tsum_le_tsum (fun z ↦ mul_le_mul_of_nonneg_left (ih z)
      (tabooStep_nonneg p hp0 hp1 μ x z)) (summable_tabooStep_mul p hp0 hp1 μ x _)
      (by simpa only [mul_one] using summable_tabooStep_mul p hp0 hp1 μ x (fun _ ↦ 1))).trans ?_
    simpa only [mul_one] using tsum_tabooStep_le_one p hp0 hp1 μ x

private lemma tabooMass_antitone (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : DeterministicPolicy)
    (x : AoIState) : Antitone (fun n : ℕ ↦ tabooMass p hp0 hp1 μ n x) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [tabooMass, tabooMass]; simp_rw [tabooIter_succ]
  rw [tsum_comm_of_aoiR_le (N₁ := x.aoiR + n + 1) (N₂ := x.aoiR + n) fun y z h ↦ ?_]
  · simp_rw [tsum_mul_left]
    simpa only [mul_one] using Summable.tsum_le_tsum (fun z ↦ mul_le_mul_of_nonneg_left
      (tsum_tabooStep_le_one p hp0 hp1 μ z) (tabooIter_nonneg p hp0 hp1 μ n x z))
      (summable_tabooIter_mul p hp0 hp1 μ n x _)
      (summable_tabooIter_mul p hp0 hp1 μ n x (fun _ ↦ 1))
  · simp only [ne_eq, mul_eq_zero, not_or] at h
    have := tabooIter_support_aoiR h.1; have := tabooStep_support_aoiR h.2; omega

private lemma tabooMass_add_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (m n : ℕ) (x : AoIState) {B : ℝ}
    (hB : ∀ z : AoIState, tabooMass p hp0 hp1 μ n z ≤ B) :
    tabooMass p hp0 hp1 μ (m + n) x ≤ tabooMass p hp0 hp1 μ m x * B := by
  induction m generalizing x with
  | zero =>
    rw [zero_add, show tabooMass p hp0 hp1 μ 0 x = 1 by simp [tabooMass], one_mul]; exact hB x
  | succ k ih =>
    rw [Nat.succ_add, tabooMass_succ, tabooMass_succ, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun z ↦ by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ih z) (tabooStep_nonneg p hp0 hp1 μ x z))
      (summable_tabooStep_mul p hp0 hp1 μ x (fun z ↦ tabooMass p hp0 hp1 μ (k + n) z))
      ((summable_tabooStep_mul p hp0 hp1 μ x (fun z ↦ tabooMass p hp0 hp1 μ k z)).mul_right B)

private lemma tabooStep_stepSleep_ge (params : StatusUpdateParams) (tp : ThresholdPolicy)
    {x : AoIState} (hx : ¬ (tp.θR ≤ x.aoiR ∧ tp.θT ≤ x.aoiT)) :
    params.p ≤ tabooStep params.p params.hp0.le params.hp1.le tp.toPolicy x x.stepSleep := by
  have hxR1 := x.one_le_aoiR
  have hne : x.stepSleep ≠ AoIState.init := fun h ↦ by
    have := congrArg AoIState.aoiR h; simp at this; omega
  rw [tabooStep_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  by_cases hR : x.aoiR < tp.θR
  · by_cases hTsub : x.aoiT < tp.θSub x.aoiR
    · rw [tp.toPolicy_retransmit_of_lt hR hTsub, transitionPMF_apply_retransmit]
      have : 0 ≤ if x.stepSleep = x.stepRetransmitSucc then 1 - params.p else 0 := by
        split_ifs <;> linarith [params.hp1]
      simp only [↓reduceIte]; linarith
    · rw [tp.toPolicy_sleep_of_lt hR (not_lt.mp hTsub), transitionPMF_apply_sleep]
      simp [params.hp1.le]
  · rw [tp.toPolicy_retransmit_of_ge (not_lt.mp hR) (by omega), transitionPMF_apply_retransmit]
    have : 0 ≤ if x.stepSleep = x.stepRetransmitSucc then 1 - params.p else 0 := by
      split_ifs <;> linarith [params.hp1]
    simp only [↓reduceIte]; linarith

private lemma tabooMass_wait_le (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (k : ℕ) (x : AoIState) (hk : max (tp.θR - x.aoiR) (tp.θT - x.aoiT) = k) :
    tabooMass params.p params.hp0.le params.hp1.le tp.toPolicy (k + 1) x ≤
      1 - (1 - params.p) * params.p ^ k := by
  induction k generalizing x with
  | zero =>
    have hcond : tp.θR ≤ x.aoiR ∧ tp.θT ≤ x.aoiT := by omega
    have hxR1 := x.one_le_aoiR
    have hne : x.stepSenseOnly ≠ AoIState.init := fun h ↦ by
      have := congrArg AoIState.aoiR h; simp at this; omega
    rw [zero_add, tabooMass_succ, show (fun z : AoIState ↦
        tabooStep params.p params.hp0.le params.hp1.le tp.toPolicy x z *
          tabooMass params.p params.hp0.le params.hp1.le tp.toPolicy 0 z) =
        fun z : AoIState ↦ if z = x.stepSenseOnly then params.p else 0 from funext fun z ↦ by
      rw [show tabooMass params.p params.hp0.le params.hp1.le tp.toPolicy 0 z = 1 by
        simp [tabooMass], mul_one, tabooStep_apply,
        tp.toPolicy_senseTransmit_of_ge hcond.1 hcond.2, transitionPMF_apply_senseTransmit]
      by_cases hy1 : z = AoIState.init <;> by_cases hy2 : z = x.stepSenseOnly <;> simp_all,
      tsum_ite_eq]; simp
  | succ m ih =>
    have hnot : ¬ (tp.θR ≤ x.aoiR ∧ tp.θT ≤ x.aoiT) := by omega
    have ih' := ih x.stepSleep
      (by simp only [AoIState.stepSleep_aoiR, AoIState.stepSleep_aoiT]; omega)
    let Q := tabooStep params.p params.hp0.le params.hp1.le tp.toPolicy
    let S := tabooMass params.p params.hp0.le params.hp1.le tp.toPolicy (m + 1)
    have hsumQ : Summable (fun z : AoIState ↦ Q x z) := by
      simpa only [mul_one] using summable_tabooStep_mul _ _ _ _ x (fun _ ↦ 1)
    have hsub : Q x x.stepSleep * (1 - S x.stepSleep) ≤
        (∑' z : AoIState, Q x z) - ∑' z : AoIState, Q x z * S z := by
      have hterm := (summable_tabooStep_mul params.p params.hp0.le params.hp1.le tp.toPolicy x
        (fun z ↦ 1 - S z)).le_tsum x.stepSleep fun z _ ↦ mul_nonneg
          (tabooStep_nonneg _ _ _ _ x z) (sub_nonneg.mpr (tabooMass_le_one _ _ _ _ _ z))
      rwa [show (fun z : AoIState ↦ Q x z * (1 - S z)) = fun z ↦ Q x z - Q x z * S z from
          funext fun z ↦ by ring,
        Summable.tsum_sub hsumQ (summable_tabooStep_mul _ _ _ _ x S)] at hterm
    have hprod : (1 - params.p) * params.p ^ (m + 1) ≤ Q x x.stepSleep * (1 - S x.stepSleep) := by
      rw [show (1 - params.p) * params.p ^ (m + 1) = params.p * ((1 - params.p) * params.p ^ m)
        from by rw [pow_succ']; ring]
      exact mul_le_mul (tabooStep_stepSleep_ge params tp hnot) (by linarith)
        (mul_nonneg (sub_nonneg.mpr params.hp1.le) (pow_nonneg params.hp0.le m))
        (tabooStep_nonneg _ _ _ _ x x.stepSleep)
    rw [tabooMass_succ]; change ∑' z : AoIState, Q x z * S z ≤ _
    linarith [tsum_tabooStep_le_one params.p params.hp0.le params.hp1.le tp.toPolicy x]

private noncomputable def tabooRho (params : StatusUpdateParams) (tp : ThresholdPolicy) : ℝ :=
  1 - (1 - params.p) * params.p ^ tp.θR

private lemma tabooRho_nonneg (params : StatusUpdateParams) (tp : ThresholdPolicy) :
    0 ≤ tabooRho params tp := by
  have := mul_le_of_le_one_right (sub_nonneg.mpr params.hp1.le)
    (pow_le_one₀ params.hp0.le params.hp1.le (n := tp.θR))
  linarith [params.hp0, show tabooRho params tp = 1 - (1 - params.p) * params.p ^ tp.θR from rfl]

private lemma tabooRho_lt_one (params : StatusUpdateParams) (tp : ThresholdPolicy) :
    tabooRho params tp < 1 := by
  have : 0 < (1 - params.p) * params.p ^ tp.θR :=
    mul_pos (sub_pos.mpr params.hp1) (pow_pos params.hp0 _)
  linarith [show tabooRho params tp = 1 - (1 - params.p) * params.p ^ tp.θR from rfl]

private lemma tabooMass_le_geom_div (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (n : ℕ) (x : AoIState) :
    tabooMass params.p params.hp0.le params.hp1.le tp.toPolicy n x ≤
      (tabooRho params tp) ^ (n / tp.θR) := by
  set N := tp.θR; set ρ := tabooRho params tp
  have hhor : ∀ z : AoIState,
      tabooMass params.p params.hp0.le params.hp1.le tp.toPolicy N z ≤ ρ := fun z ↦ by
    have := tp.one_le_θT; have := tp.θT_le_θR; have := z.one_le_aoiT; have := z.one_le_aoiR
    set k := max (tp.θR - z.aoiR) (tp.θT - z.aoiT)
    have h1 := tabooMass_antitone params.p params.hp0.le params.hp1.le tp.toPolicy z
      (by omega : k + 1 ≤ N)
    have h2 := tabooMass_wait_le params tp k z rfl
    have hpow := pow_le_pow_of_le_one params.hp0.le params.hp1.le (show k ≤ N by omega)
    have hmul := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr params.hp1.le)
    linarith [show ρ = 1 - (1 - params.p) * params.p ^ N from rfl]
  have hq : ∀ q : ℕ, ∀ z : AoIState,
      tabooMass params.p params.hp0.le params.hp1.le tp.toPolicy (q * N) z ≤ ρ ^ q := by
    intro q; induction q with
    | zero => intro z; rw [zero_mul, pow_zero]; exact tabooMass_le_one _ _ _ _ _ _
    | succ m ih =>
      intro z; rw [add_mul, one_mul, pow_succ]
      exact (tabooMass_add_le params.p params.hp0.le params.hp1.le tp.toPolicy
        (m * N) N z hhor).trans (mul_le_mul_of_nonneg_right (ih z) (tabooRho_nonneg params tp))
  exact (tabooMass_antitone params.p params.hp0.le params.hp1.le tp.toPolicy x
    (Nat.div_mul_le_self n N)).trans (hq (n / N) x)

/-! ### Poisson Potential, Linear Growth Bound, and Poisson-Bellman Identity -/

/-- Taboo potential (fundamental-matrix potential) `h_f(x) = ∑_{n=0}^∞ ∑_y {}_0 P^n(x, y) f(y)`
associated with hitting `AoIState.init = (1, 1)`. -/
noncomputable def poissonPotential (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (f : AoIState → ℝ) (x : AoIState) : ℝ :=
  ∑' n : ℕ, ∑' y : AoIState, tabooIter p hp0 hp1 μ n x y * f y

theorem poissonPotential_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (f : AoIState → ℝ) (x : AoIState) :
    poissonPotential p hp0 hp1 μ f x =
      ∑' n : ℕ, ∑' y : AoIState, tabooIter p hp0 hp1 μ n x y * f y := by
  unfold poissonPotential; rfl

@[simp]
theorem poissonPotential_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (f : AoIState → ℝ) (x : AoIState) :
    poissonPotential p hp0 hp1 μ f x =
      ∑' n : ℕ, ∑' y : AoIState, tabooIter p hp0 hp1 μ n x y * f y := by
  rw [poissonPotential_def]

private def divModEquiv (N : ℕ) (hN : 0 < N) : ℕ × Fin N ≃ ℕ where
  toFun p := p.1 * N + p.2
  invFun n := (n / N, ⟨n % N, Nat.mod_lt n hN⟩)
  left_inv p := Prod.ext (by
    dsimp only; rw [mul_comm p.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt p.2.isLt, add_zero])
    (Fin.ext (by simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]))
  right_inv n := Nat.div_add_mod' n N

private lemma summable_succ_mul_geom_div (N : ℕ) (hN : 0 < N) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ρ ^ (n / N)) := by
  rw [← (divModEquiv N hN).summable_iff]
  change Summable (fun p : ℕ × Fin N ↦ (((p.1 * N + p.2 : ℕ) : ℝ) + 1) * ρ ^ ((p.1 * N + p.2) / N))
  rw [show (fun p : ℕ × Fin N ↦ (((p.1 * N + p.2 : ℕ) : ℝ) + 1) * ρ ^ ((p.1 * N + p.2) / N)) =
      fun p : ℕ × Fin N ↦ (((p.1 * N + p.2 : ℕ) : ℝ) + 1) * ρ ^ p.1 from funext fun p ↦ by
    rw [mul_comm p.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt p.2.isLt, add_zero]]
  have hmaj : Summable (fun p : ℕ × Fin N ↦ ((N : ℝ) * (((p.1 : ℝ) + 1) * ρ ^ p.1))) := by
    rw [summable_prod_of_nonneg (fun p ↦ by positivity)]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
    have h1 : Summable (fun q : ℕ ↦ ((q : ℝ) + 1) * ρ ^ q) := by
      simpa only [pow_one, add_mul, one_mul] using
        (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).add
          (summable_geometric_of_lt_one hρ0 hρ1)
    simpa [tsum_fintype, Finset.card_fin] using (h1.mul_left (N : ℝ)).mul_left (N : ℝ)
  refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_) hmaj
  rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 _)
  have hnat : p.1 * N + p.2 + 1 ≤ N * (p.1 + 1) := by
    have := p.2.isLt; rw [mul_comm N (p.1 + 1), add_mul, one_mul]; omega
  exact_mod_cast hnat

private lemma abs_tsum_mul_le {α : Type*} {w g b : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hg : ∀ x, |g x| ≤ b x) (hsg : Summable (fun x ↦ w x * g x))
    (hsb : Summable (fun x ↦ w x * b x)) :
    |∑' x, w x * g x| ≤ ∑' x, w x * b x :=
  (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsg.norm).trans
    (Summable.tsum_le_tsum (fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_left (hg x) (hw x)) hsg.norm hsb)

/-- Summability and linear growth bound in `x.aoiR` for `poissonPotential`. -/
theorem poissonPotential_linear_bound (params : StatusUpdateParams) (tp : ThresholdPolicy)
    {f : AoIState → ℝ} {C₁ C₂ : ℝ} (hf : ∀ x : AoIState, |f x| ≤ C₁ * (x.aoiR : ℝ) + C₂) :
    (∀ x : AoIState, Summable (fun n : ℕ ↦
      ∑' y : AoIState, tabooIter params.p params.hp0.le params.hp1.le tp.toPolicy n x y * f y)) ∧
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : AoIState,
      |poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy f x| ≤
        A * (x.aoiR : ℝ) + B := by
  set C₁' := max 0 C₁; set C₂' := max 0 C₂
  have hC₁ : 0 ≤ C₁' := le_max_left _ _; have hC₂ : 0 ≤ C₂' := le_max_left _ _
  have hf' : ∀ x : AoIState, |f x| ≤ C₁' * (x.aoiR : ℝ) + C₂' := fun x ↦ by
    have := mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) C₁) (Nat.cast_nonneg (α := ℝ) x.aoiR)
    linarith [hf x, le_max_right (0 : ℝ) C₂]
  set N := tp.θR; have hN : 0 < N := tp.one_le_θT.trans tp.θT_le_θR
  set ρ := tabooRho params tp
  have hρ0 := tabooRho_nonneg params tp; have hρ1 := tabooRho_lt_one params tp
  have hsum_base := summable_succ_mul_geom_div N hN hρ0 hρ1
  have hsum_geom : Summable (fun n : ℕ ↦ ρ ^ (n / N)) :=
    Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hρ0 _) (fun n ↦
      le_mul_of_one_le_left (pow_nonneg hρ0 _) (by linarith [Nat.cast_nonneg (α := ℝ) n])) hsum_base
  have hsum_lin : Summable (fun n : ℕ ↦ (C₁' * (n : ℝ) + C₂') * ρ ^ (n / N)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 _)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]) (hsum_base.mul_left (C₁' + C₂'))
  have hterm : ∀ x n, |∑' y : AoIState,
      tabooIter params.p params.hp0.le params.hp1.le tp.toPolicy n x y * f y| ≤
      (C₁' * (x.aoiR : ℝ)) * ρ ^ (n / N) + (C₁' * (n : ℝ) + C₂') * ρ ^ (n / N) := fun x n ↦ by
    have h1 := abs_tsum_mul_le
      (w := fun y ↦ tabooIter params.p params.hp0.le params.hp1.le tp.toPolicy n x y)
      (g := f) (b := fun y ↦ C₁' * (y.aoiR : ℝ) + C₂')
      (tabooIter_nonneg _ _ _ _ n x) (fun y ↦ hf' y)
      (summable_tabooIter_mul _ _ _ _ n x f) (summable_tabooIter_mul _ _ _ _ n x _)
    have h2 : (∑' y : AoIState, tabooIter params.p params.hp0.le params.hp1.le tp.toPolicy n x y *
        (C₁' * (y.aoiR : ℝ) + C₂')) ≤
        (C₁' * ((x.aoiR : ℝ) + (n : ℝ)) + C₂') * ρ ^ (n / N) := by
      refine (Summable.tsum_le_tsum (fun y ↦ ?_)
        (summable_tabooIter_mul params.p params.hp0.le params.hp1.le tp.toPolicy n x _)
        (summable_tabooIter_mul params.p params.hp0.le params.hp1.le tp.toPolicy n x fun _ ↦
          C₁' * ((x.aoiR : ℝ) + (n : ℝ)) + C₂')).trans ?_
      · by_cases hy : tabooIter params.p params.hp0.le params.hp1.le tp.toPolicy n x y = 0
        · simp [hy]
        · have haoi : (y.aoiR : ℝ) ≤ (x.aoiR : ℝ) + (n : ℝ) := by
            exact_mod_cast tabooIter_support_aoiR hy
          exact mul_le_mul_of_nonneg_left (by nlinarith) (tabooIter_nonneg _ _ _ _ n x y)
      · rw [tsum_mul_right, mul_comm (C₁' * _ + C₂')]
        exact mul_le_mul_of_nonneg_right (tabooMass_le_geom_div params tp n x) (by positivity)
    linarith
  have hsummable : ∀ x : AoIState, Summable (fun n : ℕ ↦
      ∑' y : AoIState, tabooIter params.p params.hp0.le params.hp1.le tp.toPolicy n x y * f y) :=
    fun x ↦ Summable.of_norm_bounded ((hsum_geom.mul_left (C₁' * (x.aoiR : ℝ))).add hsum_lin)
      fun n ↦ by simpa only [Real.norm_eq_abs] using hterm x n
  refine ⟨hsummable, C₁' * ∑' n : ℕ, ρ ^ (n / N),
    ∑' n : ℕ, (C₁' * (n : ℝ) + C₂') * ρ ^ (n / N),
    mul_nonneg hC₁ (tsum_nonneg fun n ↦ pow_nonneg hρ0 _),
    tsum_nonneg fun n ↦ mul_nonneg (by positivity) (pow_nonneg hρ0 _), fun x ↦ ?_⟩
  rw [poissonPotential_apply]
  refine ((Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm (hsummable x).norm).trans
    (Summable.tsum_le_tsum (fun n ↦ by simpa only [Real.norm_eq_abs] using hterm x n)
      (hsummable x).norm ((hsum_geom.mul_left (C₁' * (x.aoiR : ℝ))).add hsum_lin))).trans_eq ?_
  rw [Summable.tsum_add (hsum_geom.mul_left _) hsum_lin, tsum_mul_left]; ring

/-- Poisson-Bellman identity satisfied by `poissonPotential` for hitting `AoIState.init`. -/
theorem poissonPotential_bellman (params : StatusUpdateParams) (tp : ThresholdPolicy)
    {f : AoIState → ℝ} {C₁ C₂ : ℝ} (hf : ∀ x : AoIState, |f x| ≤ C₁ * (x.aoiR : ℝ) + C₂)
    (x : AoIState) :
    (∑' y : AoIState,
      (transitionPMF params.p params.hp0.le params.hp1.le x (tp.toPolicy x) y).toReal *
        poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy f y) =
      (transitionPMF params.p params.hp0.le params.hp1.le x
        (tp.toPolicy x) AoIState.init).toReal *
        poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy f AoIState.init +
      poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy f x - f x := by
  have hsum := (poissonPotential_linear_bound params tp hf).1
  let P : AoIState → AoIState → ℝ := fun a b ↦
    (transitionPMF params.p params.hp0.le params.hp1.le a (tp.toPolicy a) b).toReal
  let a : AoIState → ℕ → ℝ := fun z n ↦
    ∑' w : AoIState, tabooIter params.p params.hp0.le params.hp1.le tp.toPolicy n z w * f w
  have hstep_n : ∀ n : ℕ, (∑' y : AoIState, P x y * a y n) =
      P x AoIState.init * a AoIState.init n + a x (n + 1) := fun n ↦ by
    rw [tsum_congr (fun y ↦ show P x y * a y n =
        (if y = AoIState.init then P x AoIState.init * a AoIState.init n else 0) +
        tabooStep params.p params.hp0.le params.hp1.le tp.toPolicy x y * a y n by
          by_cases hy : y = AoIState.init <;> simp [P, hy]),
      Summable.tsum_add (hasSum_ite_eq AoIState.init _).summable
        (summable_tabooStep_mul _ _ _ _ x _),
      tsum_ite_eq]; congr 1
    rw [tsum_congr fun y ↦ (tsum_mul_left).symm,
      tsum_comm_of_aoiR_le (N₁ := x.aoiR + 1) (N₂ := x.aoiR + 1 + n) fun y w h ↦ ?_]
    · exact tsum_congr fun w ↦ by
        simp_rw [← mul_assoc]; rw [tsum_mul_right, tabooIter_succ_left]
    · simp only [ne_eq, mul_eq_zero, not_or] at h
      have := tabooStep_support_aoiR h.1; have := tabooIter_support_aoiR h.2.1; omega
  have ha0 : a x 0 = f x := by
    simp only [a, show (fun w : AoIState ↦
        tabooIter params.p params.hp0.le params.hp1.le tp.toPolicy 0 x w * f w) =
        fun w : AoIState ↦ if w = x then f x else 0 from funext fun w ↦ by
          rw [tabooIter_zero]; split_ifs with h <;> simp [h], tsum_ite_eq]
  calc ∑' y : AoIState,
        P x y * poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy f y
      = (1 - params.p) * (∑' n : ℕ, a (x.ofNextSlotAges (tp.toPolicy x).sense
          (tp.toPolicy x).transmit true) n) +
        params.p * (∑' n : ℕ, a (x.ofNextSlotAges (tp.toPolicy x).sense
          (tp.toPolicy x).transmit false) n) := by rw [tsum_transitionPMF_toReal_mul]; rfl
    _ = ∑' n : ℕ, (P x AoIState.init * a AoIState.init n + a x (n + 1)) := by
          rw [← tsum_mul_left, ← tsum_mul_left,
            ← Summable.tsum_add ((hsum _).mul_left _) ((hsum _).mul_left _)]
          exact tsum_congr fun n ↦ by
            rw [← tsum_transitionPMF_toReal_mul params.p params.hp0.le params.hp1.le x
              (tp.toPolicy x) (fun y ↦ a y n), hstep_n n]
    _ = P x AoIState.init * poissonPotential params.p params.hp0.le params.hp1.le
          tp.toPolicy f AoIState.init +
        poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy f x - f x := by
        rw [Summable.tsum_add ((hsum AoIState.init).mul_left _)
          ((summable_nat_add_iff 1).mpr (hsum x)), tsum_mul_left]
        have h0add := (hsum x).tsum_eq_zero_add
        change poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy f x =
          a x 0 + ∑' n : ℕ, a x (n + 1) at h0add
        rw [ha0] at h0add
        change P x AoIState.init *
            poissonPotential params.p params.hp0.le params.hp1.le tp.toPolicy f AoIState.init +
          ∑' n : ℕ, a x (n + 1) = _
        linarith

end Papers.arxiv_2108_06007
