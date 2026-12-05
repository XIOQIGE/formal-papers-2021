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
public import «Papers».arxiv_2102_08610.Properties
public import «Papers».arxiv_2102_08610.PowerAugmentation
public import «Papers».arxiv_2102_08610.PowerRateAugmentation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Source Discrepancies

This module formalizes compiling, genuine-carrier counterexamples under standard Lean axioms for
all mathematical errata identified in Niangjun Chen, Christian Kurniawan, Yorie Nakahira, Lijun
Chen, and Steven H. Low, *Smoothed Least-Laxity-First Algorithm for EV Charging*
(`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».erratum_laxity_update_sign`
* `Papers.«arxiv-2102.08610».prop1CounterInst`, `Papers.«arxiv-2102.08610».overchargeAlg`,
  `Papers.«arxiv-2102.08610».erratum_prop1_reverse_requires_stepFeasible`
* `Papers.«arxiv-2102.08610».kktCounterInst`, `Papers.«arxiv-2102.08610».kktTestFun`,
  `Papers.«arxiv-2102.08610».erratum_kkt_dual_sign`,
  `Papers.«arxiv-2102.08610».erratum_kkt_dual_sign_exp`
* `Papers.«arxiv-2102.08610».lemma1CounterInst`,
  `Papers.«arxiv-2102.08610».erratum_lemma1_requires_arrival_bound`
* `Papers.«arxiv-2102.08610».cor2CounterInst`,
  `Papers.«arxiv-2102.08610».erratum_cor2_weighted_fairness_requires_pos_laxity`
* `Papers.«arxiv-2102.08610».thm1LargeNCounterInst`,
  `Papers.«arxiv-2102.08610».thm1NonIntGapInst`,
  `Papers.«arxiv-2102.08610».erratum_thm1_large_N_and_heterogeneous`
* `Papers.«arxiv-2102.08610».thm2NegEpsCounterInst`,
  `Papers.«arxiv-2102.08610».thm2ZeroPMinCounterInst`,
  `Papers.«arxiv-2102.08610».erratum_thm2_requires_PMin_pos_and_eps_nonneg`

## Source correspondence

* Display after `\label{definition:laxity}` (`main.tex:599`): `erratum_laxity_update_sign`.
* `\label{proposition:feasibility condition}` (`main.tex:613-621`):
  `erratum_prop1_reverse_requires_stepFeasible`.
* `\label{eq:kkt4}` (`main.tex:667`): `erratum_kkt_dual_sign`, `erratum_kkt_dual_sign_exp`.
* `\label{lemma:flip_conditions}`, `\label{eq:flip_cases}` (`main.tex:758-779`):
  `erratum_lemma1_requires_arrival_bound`.
* `\label{corollary:fairness}`, `\label{eq:rate constraintop_fair}` (`main.tex:886-889`):
  `erratum_cor2_weighted_fairness_requires_pos_laxity`.
* `\label{thm:power_aug_LLF}`, `\label{corollary:power_aug_LLF}`, `\label{eq:D_bound1_2}`,
  `\label{eq:Dbound_2}`, Binet floor (`main.tex:964-992, 1424, 1432, 1464-1467`):
  `erratum_thm1_large_N_and_heterogeneous`.
* `\label{thm:achievable_rate}` (`main.tex:1026-1034`):
  `erratum_thm2_requires_PMin_pos_and_eps_nonneg`.

## Formalization notes

All items in this module document verified discrepancies in `arXiv:2102.08610v1`.
-/

public section

namespace Papers.arxiv_2102_08610

section Helpers

private noncomputable def mkFin1Const (T d0 : ℕ) (e0 r0 P0 : ℝ) (hd0 : 0 < d0) (hdT : d0 ≤ T)
    (he0 : 0 ≤ e0) (hr : 0 < r0) (hP : 0 ≤ P0) : Instance (Fin 1) where
  T := T; a := ![0]; d := ![d0]; e := ![e0]; rBar := fun _ ↦ r0; P := fun _ ↦ P0
  rBarMin := r0; rBarMax := r0; PMin := P0; PMax := P0
  a_lt_d i := by obtain rfl := Fin.eq_zero i; exact hd0
  d_le_T i := by obtain rfl := Fin.eq_zero i; exact hdT
  e_nonneg i := by obtain rfl := Fin.eq_zero i; exact he0
  rBarMin_pos := hr; rBarMin_le _ := le_rfl; le_rBarMax _ := le_rfl
  PMin_nonneg := hP; PMin_le _ := le_rfl; le_PMax _ := le_rfl

private noncomputable def mkFin2Const (T a0 a1 d0 d1 : ℕ) (e0 e1 r0 P0 : ℝ)
    (ha0 : a0 < d0) (ha1 : a1 < d1) (hd0 : d0 ≤ T) (hd1 : d1 ≤ T)
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (hr : 0 < r0) (hP : 0 ≤ P0) : Instance (Fin 2) where
  T := T; a := ![a0, a1]; d := ![d0, d1]; e := ![e0, e1]; rBar := fun _ ↦ r0; P := fun _ ↦ P0
  rBarMin := r0; rBarMax := r0; PMin := P0; PMax := P0
  a_lt_d i := by fin_cases i <;> assumption
  d_le_T i := by fin_cases i <;> assumption
  e_nonneg i := by fin_cases i <;> assumption
  rBarMin_pos := hr; rBarMin_le _ := le_rfl; le_rBarMax _ := le_rfl
  PMin_nonneg := hP; PMin_le _ := le_rfl; le_PMax _ := le_rfl

private theorem fin1_unit_offlineFeasible (I : Instance (Fin 1)) (ha : I.a 0 = 0)
    (hd : 1 ≤ I.d 0) (he : I.e 0 = 1) (hr : 1 ≤ I.rBar 0) (hP : 1 ≤ I.P 0) :
    I.IsOfflineFeasible := by
  let rOpt : Fin 1 → ℕ → ℝ := fun _ t ↦ if t = 0 then 1 else 0
  rw [Instance.isOfflineFeasible_iff]
  refine ⟨rOpt, Instance.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Instance.rateConstrained_iff]; refine ⟨fun i t _ _ ↦ ?_, fun i t hna ↦ ?_⟩
    · obtain rfl := Fin.eq_zero i; dsimp [rOpt]
      split_ifs <;> constructor <;> linarith [I.rBar_nonneg 0]
    · obtain rfl := Fin.eq_zero i; dsimp [rOpt]
      split_ifs with ht <;> [exact absurd ⟨ha.le, hd⟩ (ht ▸ hna); rfl]
  · rw [Instance.powerConstrained_iff]; intro t _
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; dsimp [rOpt]
    split_ifs with ht <;> [exact ht ▸ hP; exact I.P_nonneg t]
  · rw [Instance.energyConstrained_iff]; intro i; obtain rfl := Fin.eq_zero i
    rw [Finset.sum_eq_single 0
      (fun _ _ ht0 ↦ by dsimp [rOpt]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ht0)
      (fun h0 ↦ absurd I.zero_mem_timeHorizon h0)]
    dsimp [rOpt]; simp [he]

private theorem fin2_singleSlot_offlineFeasible (I : Instance (Fin 2)) (t₀ t₁ : ℕ)
    (hne : t₀ ≠ t₁) (ht₀ : I.a 0 ≤ t₀ ∧ t₀ < I.d 0) (ht₁ : I.a 1 ≤ t₁ ∧ t₁ < I.d 1)
    (he₀ : I.e 0 = 1) (he₁ : I.e 1 = 1) (hr₀ : 1 ≤ I.rBar 0) (hr₁ : 1 ≤ I.rBar 1)
    (hP₀ : 1 ≤ I.P t₀) (hP₁ : 1 ≤ I.P t₁) :
    I.IsOfflineFeasible := by
  let rOpt : Fin 2 → ℕ → ℝ := fun i t ↦
    match i with | ⟨0, _⟩ => if t = t₀ then 1 else 0 | ⟨1, _⟩ => if t = t₁ then 1 else 0
  rw [Instance.isOfflineFeasible_iff]
  refine ⟨rOpt, Instance.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Instance.rateConstrained_iff]; refine ⟨fun i t _ _ ↦ ?_, fun i t hna ↦ ?_⟩
    · fin_cases i <;> dsimp [rOpt] <;> split_ifs <;> constructor <;> linarith
    · fin_cases i <;> dsimp [rOpt] <;> split_ifs with ht <;>
        first | rfl | exact absurd ht₀ (ht ▸ hna) | exact absurd ht₁ (ht ▸ hna)
  · rw [Instance.powerConstrained_iff]; intro t _; rw [Fin.sum_univ_two]; dsimp [rOpt]
    by_cases h0 : t = t₀ <;> by_cases h1 : t = t₁
    · exact absurd (h0 ▸ h1) hne
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1), add_zero]; exact h0 ▸ hP₀
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), zero_add]; exact h1 ▸ hP₁
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1), add_zero]; exact I.P_nonneg t
  · rw [Instance.energyConstrained_iff]; intro i; fin_cases i
    · rw [Finset.sum_eq_single t₀
        (fun _ _ ht ↦ by dsimp [rOpt]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ht)
        (fun hn ↦ absurd (I.mem_timeHorizon_iff.mpr (le_trans ht₀.2.le (I.d_le_T 0))) hn)]
      dsimp [rOpt]; simp [he₀]
    · rw [Finset.sum_eq_single t₁
        (fun _ _ ht ↦ by dsimp [rOpt]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ht)
        (fun hn ↦ absurd (I.mem_timeHorizon_iff.mpr (le_trans ht₁.2.le (I.d_le_T 1))) hn)]
      dsimp [rOpt]; simp [he₁]

private theorem eval_sLLF_active {V : Type*} [Fintype V] (I : Instance V) {t : ℕ}
    (L : ℝ) (rExp : V → ℝ)
    (hr : ∀ i ∈ I.activeEVs t,
      I.thresholdRate (fun j ↦ I.remEnergy (sLLF.run I) j t) t L i = rExp i)
    (hsum : ∑ i ∈ I.activeEVs t, rExp i =
      min (I.P t) (∑ i ∈ I.activeEVs t,
        min (I.rBar i) (I.remEnergy (sLLF.run I) i t)))
    {i : V} (hi : i ∈ I.activeEVs t) :
    sLLF.run I i t = rExp i := by
  let rem : V → ℝ := fun j ↦ I.remEnergy (sLLF.run I) j t
  have hsum_eq : I.thresholdSum rem t (I.sLLFRunThreshold t) = I.thresholdSum rem t L := by
    rw [Instance.sLLFRunThreshold_def, I.sLLFThreshold_spec rem t, I.targetPower_def,
      I.thresholdSum_def, Finset.sum_congr rfl fun j hj ↦ hr j hj, hsum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ I.stepCap_of_nonneg (remEnergy_sLLF_nonneg I j t)
  rw [sLLF_run_eq_thresholdRate, I.thresholdRate_unique rem t hsum_eq i, hr i hi]

end Helpers

section LaxitySignErratum

/-- Concrete 1-EV problem instance used to disprove the printed sign in the one-step laxity
update formula: $T = 2$, $a = (0)$, $d = (2)$, $e = (2)$, $\bar{r} = (1)$, $P \equiv 1$. -/
noncomputable def laxitySignCounterInst : Instance (Fin 1) :=
  mkFin1Const 2 2 2 1 1 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- Feasible constant unit-rate charging schedule on `laxitySignCounterInst` during $[0, 2)$. -/
def laxitySignCounterSchedule : Fin 1 → ℕ → ℝ :=
  fun _ t ↦ if t < 2 then 1 else 0

/-- Disproof of the negative sign in the one-step laxity update display: on the feasible
1-EV schedule `laxitySignCounterSchedule`, $\ell_0(1) = 0 \ne -2 = \ell_0(0) - 1 - r_0(0) /
\bar{r}_0$, whereas $\ell_0(1) = \ell_0(0) - 1 + r_0(0) / \bar{r}_0$. -/
theorem erratum_laxity_update_sign :
    let I := laxitySignCounterInst
    let r := laxitySignCounterSchedule
    I.IsFeasibleSchedule r ∧
    (0 : ℕ) < I.d 0 ∧
    I.laxity r 0 1 = 0 ∧
    I.laxity r 0 0 - 1 - r 0 0 / I.rBar 0 = -2 ∧
    I.laxity r 0 1 ≠ I.laxity r 0 0 - 1 - r 0 0 / I.rBar 0 ∧
    I.laxity r 0 1 = I.laxity r 0 0 - 1 + r 0 0 / I.rBar 0 := by
  intro I r
  have hrc : I.RateConstrained r := by
    rw [Instance.rateConstrained_iff]; refine ⟨fun i t _ _ ↦ ?_, fun i t hna ↦ ?_⟩
    · obtain rfl := Fin.eq_zero i
      dsimp [I, laxitySignCounterInst, mkFin1Const, r, laxitySignCounterSchedule]
      split_ifs <;> norm_num
    · obtain rfl := Fin.eq_zero i
      dsimp [I, laxitySignCounterInst, mkFin1Const, r, laxitySignCounterSchedule] at hna ⊢
      split_ifs <;> first | rfl | omega
  have hpc : I.PowerConstrained r := by
    rw [Instance.powerConstrained_iff]; intro t _
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp [I, laxitySignCounterInst, mkFin1Const, r, laxitySignCounterSchedule]
    split_ifs <;> norm_num
  have hec : I.EnergyConstrained r := by
    rw [Instance.energyConstrained_iff]; intro i; obtain rfl := Fin.eq_zero i
    rw [Instance.timeHorizon_def]
    dsimp [I, laxitySignCounterInst, mkFin1Const, r, laxitySignCounterSchedule]
    rw [show Finset.Iic 2 = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num
  have hlax0 : I.laxity r 0 0 = 0 := by
    rw [Instance.laxity_eq, Instance.remEnergy_zero]
    dsimp [I, laxitySignCounterInst, mkFin1Const]; norm_num
  have hlax1 : I.laxity r 0 1 = 0 := by
    rw [I.laxity_succ_of_lt_d r 0 (by decide), hlax0]
    dsimp [I, laxitySignCounterInst, mkFin1Const, r, laxitySignCounterSchedule]; norm_num
  have hprinted : I.laxity r 0 0 - 1 - r 0 0 / I.rBar 0 = -2 := by
    rw [hlax0]; dsimp [I, laxitySignCounterInst, mkFin1Const, r, laxitySignCounterSchedule]
    norm_num
  exact ⟨Instance.isFeasibleSchedule_iff.mpr ⟨hrc, hpc, hec⟩, by decide, hlax1, hprinted,
    by rw [hlax1, hprinted]; norm_num, by
      rw [hlax1, hlax0]
      dsimp [I, laxitySignCounterInst, mkFin1Const, r, laxitySignCounterSchedule]; norm_num⟩

end LaxitySignErratum

section Prop1Counterexample

/-- Concrete 1-EV offline-feasible problem instance with $T = 1$, $a = (0)$, $d = (1)$, $e = (1)$,
$\bar{r} = (2)$, and $P \equiv 2$, witnessing that non-negative laxities do not imply feasibility
without per-step remaining-demand bounds. -/
noncomputable def prop1CounterInst : Instance (Fin 1) :=
  mkFin1Const 1 1 1 2 2 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- Causal online algorithm that charges every active EV at rate `2` and inactive EVs at `0`,
ignoring remaining energy demand $e_i(t)$. -/
def overchargeAlg : OnlineAlgorithm (Fin 1) where
  step I _ t i := if I.a i ≤ t ∧ t < I.d i then 2 else 0
  causal I₁ I₂ _ _ t _ ha hEV := by
    ext i; by_cases hai₁ : I₁.a i ≤ t
    · have hai₂ : I₂.a i ≤ t := (ha i).mp hai₁
      rcases hEV i hai₁ with ⟨_, hd_eq, _, _, _⟩; simp only [hai₁, hai₂, true_and, hd_eq]
    · have hai₂ : ¬ I₂.a i ≤ t := fun h ↦ hai₁ ((ha i).mpr h)
      simp only [hai₁, hai₂, false_and, ↓reduceIte]

/-- Disproof of the unguarded reverse feasibility implication: `overchargeAlg` on the
offline-feasible instance `prop1CounterInst` satisfies the rate and power constraints and yields
non-negative laxity and extended laxity at every time in the horizon, yet is infeasible. -/
theorem erratum_prop1_reverse_requires_stepFeasible :
    let I := prop1CounterInst
    let r := overchargeAlg.run I
    I.IsOfflineFeasible ∧
    I.RateConstrained r ∧
    I.PowerConstrained r ∧
    (∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.laxity r i t) ∧
    (∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.extLaxity r i t) ∧
    ¬ overchargeAlg.IsFeasibleOn I := by
  intro I r
  have hoff : I.IsOfflineFeasible := by
    refine fin1_unit_offlineFeasible I rfl (by decide) rfl ?_ ?_ <;>
      (dsimp [I, prop1CounterInst, mkFin1Const]; norm_num)
  have hr_eq : ∀ t, r 0 t = if t = 0 then 2 else 0 := by
    intro t; dsimp [r]; rw [OnlineAlgorithm.run_apply]
    change (if (0 : ℕ) ≤ t ∧ t < 1 then (2 : ℝ) else 0) = if t = 0 then 2 else 0
    split_ifs <;> first | rfl | omega
  have hrc : I.RateConstrained r := by
    rw [Instance.rateConstrained_iff]; refine ⟨fun i t _ _ ↦ ?_, fun i t hna ↦ ?_⟩
    · obtain rfl := Fin.eq_zero i; rw [hr_eq t]
      dsimp [I, prop1CounterInst, mkFin1Const]; split_ifs <;> norm_num
    · obtain rfl := Fin.eq_zero i; rw [hr_eq t]
      change ¬ ((0 : ℕ) ≤ t ∧ t < 1) at hna; split_ifs <;> first | rfl | omega
  have hpc : I.PowerConstrained r := by
    rw [Instance.powerConstrained_iff]; intro t _
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hr_eq t]
    dsimp [I, prop1CounterInst, mkFin1Const]; split_ifs <;> norm_num
  have hlax0 : I.laxity r 0 0 = 1 / 2 := by
    rw [Instance.laxity_eq, Instance.remEnergy_zero]
    dsimp [I, prop1CounterInst, mkFin1Const]; norm_num
  have hlax1 : I.laxity r 0 1 = 1 / 2 := by
    rw [I.laxity_succ_of_lt_d r 0 (by decide), hlax0, hr_eq 0]
    dsimp [I, prop1CounterInst, mkFin1Const]; norm_num
  have hlax_nn : ∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.laxity r i t := by
    intro i t ht; obtain rfl := Fin.eq_zero i
    rw [Instance.mem_timeHorizon_iff] at ht; dsimp [I, prop1CounterInst, mkFin1Const] at ht
    interval_cases t <;> [rw [hlax0]; rw [hlax1]] <;> norm_num
  have hext_nn : ∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.extLaxity r i t := by
    intro i t ht; obtain rfl := Fin.eq_zero i
    rw [I.extLaxity_of_a_le r 0
      (by dsimp [I, prop1CounterInst, mkFin1Const]; exact Nat.zero_le t)]
    exact WithTop.coe_le_coe.mpr (hlax_nn 0 t ht)
  have hnfeas : ¬ overchargeAlg.IsFeasibleOn I := by
    intro hf
    have hec := (Instance.energyConstrained_iff.mp
      (Instance.isFeasibleSchedule_iff.mp (OnlineAlgorithm.isFeasibleOn_iff.mp hf)).2.2) 0
    have hhor : I.timeHorizon = {0, 1} := by
      rw [Instance.timeHorizon_def]; have hT : I.T = 1 := rfl; rw [hT]; decide
    rw [hhor, Finset.sum_insert (by decide), Finset.sum_singleton,
      show I.e 0 = 1 from rfl] at hec
    change r 0 0 + r 0 1 = 1 at hec; rw [hr_eq 0, hr_eq 1] at hec; norm_num at hec
  exact ⟨hoff, hrc, hpc, hlax_nn, hext_nn, hnfeas⟩

end Prop1Counterexample

section KKTDualSignErratum

/-- Concrete 2-EV offline-feasible problem instance with $T = 3$, $a = (0, 0)$, $d = (3, 1)$,
$e = (1, 1)$, $\bar{r} = (1, 1)$, and $P \equiv 1$, witnessing unsatisfiability of the printed KKT
stationarity signs. -/
noncomputable def kktCounterInst : Instance (Fin 2) :=
  mkFin2Const 3 0 0 3 1 1 1 1 1 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Strictly concave, strictly increasing, twice continuously differentiable test objective
$x \mapsto -\exp(-x)$ used to instantiate the KKT sign counterexample. -/
noncomputable def kktTestFun (x : ℝ) : ℝ :=
  -Real.exp (-x)

/-- Disproof of the printed KKT stationarity multiplier signs: on `kktCounterInst` at $t = 0$
with remaining energy $(1, 1)$, the threshold rate vector satisfies $r^*_0 = 0$, $r^*_1 = 1$,
and next-step laxities $(1, 0)$, which satisfy the corrected `OnlineStepKKT` conditions while
admitting no dual multipliers $(\underline{\lambda}, \bar{\lambda}, v)$ for the printed signs
for any strictly concave, strictly increasing $C^2$ function $f$. -/
theorem erratum_kkt_dual_sign (f : ℝ → ℝ) (hconc : StrictConcaveOn ℝ Set.univ f)
    (hmono : StrictMono f) (hC2 : ContDiff ℝ 2 f) :
    let I := kktCounterInst
    let remE : Fin 2 → ℝ := fun _ ↦ 1
    let rStar := I.thresholdRate remE 0 (I.sLLFThreshold remE 0)
    I.IsOfflineFeasible ∧
    rStar 0 = 0 ∧ rStar 1 = 1 ∧
    I.nextLaxityOfStep remE 0 rStar 0 = 1 ∧ I.nextLaxityOfStep remE 0 rStar 1 = 0 ∧
    (∃ lamLo lamHi : Fin 2 → ℝ, ∃ mu : ℝ, I.OnlineStepKKT remE 0 f rStar lamLo lamHi mu) ∧
    ¬ ∃ (lamLo lamHi : Fin 2 → ℝ) (v : ℝ),
        (∀ i ∈ I.activeEVs 0, 0 ≤ lamLo i ∧ 0 ≤ lamHi i) ∧
        (∀ i ∈ I.activeEVs 0,
          lamLo i * rStar i = 0 ∧
          lamHi i * (rStar i - min (remE i) (I.rBar i)) = 0) ∧
        (∀ i ∈ I.activeEVs 0,
          deriv f (I.nextLaxityOfStep remE 0 rStar i) + lamHi i - lamLo i + v = 0) := by
  intro I remE rStar
  have hoff : I.IsOfflineFeasible := by
    refine fin2_singleSlot_offlineFeasible I 1 0 (by decide) ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ <;>
      (dsimp [I, kktCounterInst, mkFin2Const]; first | decide | norm_num)
  have hact : I.activeEVs 0 = Finset.univ := by
    ext i; fin_cases i <;> simp [I, kktCounterInst, mkFin2Const]
  have hcap (i : Fin 2) : I.stepCap remE i = 1 := by
    rw [I.stepCap_of_nonneg (by norm_num)]
    fin_cases i <;> dsimp [I, kktCounterInst, mkFin2Const, remE] <;> norm_num
  have hr0 (i : Fin 2) : I.thresholdRate remE 0 0 i = ![0, 1] i := by
    rw [I.thresholdRate_of_active remE 0 (by fin_cases i <;>
        simp [I, kktCounterInst, mkFin2Const]),
      hcap i, Instance.laxityOfRem_apply, clampRate_def]
    fin_cases i <;> dsimp [I, kktCounterInst, mkFin2Const, remE] <;> norm_num
  have hsum : I.thresholdSum remE 0 (I.sLLFThreshold remE 0) = I.thresholdSum remE 0 0 := by
    rw [I.sLLFThreshold_spec, I.targetPower_def, I.thresholdSum_def, hact,
      Fin.sum_univ_two, Fin.sum_univ_two, hcap 0, hcap 1, hr0 0, hr0 1]
    dsimp [I, kktCounterInst, mkFin2Const]; norm_num
  have hrStar0 : rStar 0 = 0 := by
    dsimp [rStar]; rw [I.thresholdRate_unique remE 0 hsum 0, hr0 0]; rfl
  have hrStar1 : rStar 1 = 1 := by
    dsimp [rStar]; rw [I.thresholdRate_unique remE 0 hsum 1, hr0 1]; rfl
  have hlax0 : I.nextLaxityOfStep remE 0 rStar 0 = 1 := by
    rw [I.nextLaxityOfStep_of_lt_d remE rStar (by decide), Instance.laxityOfRem_apply, hrStar0]
    dsimp [I, kktCounterInst, mkFin2Const, remE]; norm_num
  have hlax1 : I.nextLaxityOfStep remE 0 rStar 1 = 0 := by
    rw [I.nextLaxityOfStep_of_lt_d remE rStar (by decide), Instance.laxityOfRem_apply, hrStar1]
    dsimp [I, kktCounterInst, mkFin2Const, remE]; norm_num
  have hkkt : ∃ lamLo lamHi : Fin 2 → ℝ, ∃ mu : ℝ,
      I.OnlineStepKKT remE 0 f rStar lamLo lamHi mu :=
    (I.proposition_valley_filling remE 0 f (fun _ _ ↦ by norm_num) hconc hmono hC2).2.2.2.1
  have hno : ¬ ∃ (lamLo lamHi : Fin 2 → ℝ) (v : ℝ),
      (∀ i ∈ I.activeEVs 0, 0 ≤ lamLo i ∧ 0 ≤ lamHi i) ∧
      (∀ i ∈ I.activeEVs 0,
        lamLo i * rStar i = 0 ∧
        lamHi i * (rStar i - min (remE i) (I.rBar i)) = 0) ∧
      (∀ i ∈ I.activeEVs 0,
        deriv f (I.nextLaxityOfStep remE 0 rStar i) + lamHi i - lamLo i + v = 0) := by
    rintro ⟨lamLo, lamHi, v, hnn, hcs, hstat⟩
    have h0 : (0 : Fin 2) ∈ I.activeEVs 0 := hact ▸ Finset.mem_univ 0
    have h1 : (1 : Fin 2) ∈ I.activeEVs 0 := hact ▸ Finset.mem_univ 1
    have hhi0 : lamHi 0 = 0 := by
      have h := (hcs 0 h0).2
      rw [show rStar 0 - min (remE 0) (I.rBar 0) = -1 by
        rw [hrStar0]; dsimp [I, kktCounterInst, mkFin2Const, remE]; norm_num] at h
      linarith
    have hlo1 : lamLo 1 = 0 := by
      have h := (hcs 1 h1).1; rw [hrStar1, mul_one] at h; exact h
    have hs0 := hstat 0 h0; have hs1 := hstat 1 h1
    rw [hlax0, hhi0] at hs0; rw [hlax1, hlo1] at hs1
    have hanti : deriv f 1 < deriv f 0 :=
      (hconc.strictAntiOn_deriv fun z _ ↦ hC2.differentiable (by norm_num) z)
        (Set.mem_univ 0) (Set.mem_univ 1) (by norm_num)
    linarith [(hnn 0 h0).1, (hnn 1 h1).2]
  exact ⟨hoff, hrStar0, hrStar1, hlax0, hlax1, hkkt, hno⟩

/-- Concrete instantiation of `erratum_kkt_dual_sign` with $f(x) = -\exp(-x)$, verifying strict
concavity, strict monotonicity, and $C^2$ smoothness. -/
theorem erratum_kkt_dual_sign_exp :
    StrictConcaveOn ℝ Set.univ kktTestFun ∧
    StrictMono kktTestFun ∧
    ContDiff ℝ 2 kktTestFun ∧
    (let I := kktCounterInst
    let remE : Fin 2 → ℝ := fun _ ↦ 1
    let rStar := I.thresholdRate remE 0 (I.sLLFThreshold remE 0)
    ¬ ∃ (lamLo lamHi : Fin 2 → ℝ) (v : ℝ),
        (∀ i ∈ I.activeEVs 0, 0 ≤ lamLo i ∧ 0 ≤ lamHi i) ∧
        (∀ i ∈ I.activeEVs 0,
          lamLo i * rStar i = 0 ∧
          lamHi i * (rStar i - min (remE i) (I.rBar i)) = 0) ∧
        (∀ i ∈ I.activeEVs 0,
          deriv kktTestFun (I.nextLaxityOfStep remE 0 rStar i) +
            lamHi i - lamLo i + v = 0)) := by
  have hconc : StrictConcaveOn ℝ Set.univ kktTestFun := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
      (fun h ↦ hxy (neg_inj.mp h)) ha hb hab
    simp only [kktTestFun, smul_eq_mul] at hexp ⊢
    rw [show a * -x + b * -y = -(a * x + b * y) by ring] at hexp; linarith
  have hmono : StrictMono kktTestFun := fun _ _ hxy ↦
    neg_lt_neg (Real.exp_strictMono (neg_lt_neg hxy))
  have hC2 : ContDiff ℝ 2 kktTestFun := (Real.contDiff_exp.comp contDiff_neg).neg
  exact ⟨hconc, hmono, hC2, (erratum_kkt_dual_sign kktTestFun hconc hmono hC2).2.2.2.2.2.2⟩

end KKTDualSignErratum

section Lemma1Counterexample

/-- Concrete 2-EV offline-feasible problem instance with $T = 3$, $a = (0, 1)$, $d = (2, 3)$,
$e = (1/2, 3/2)$, $\bar{r} = (1, 1)$, and $P \equiv 1$, witnessing that unarrived EVs can flip
relative laxity order without satisfying the arrival-restricted persistence cases. -/
noncomputable def lemma1CounterInst : Instance (Fin 2) :=
  mkFin2Const 3 0 1 2 3 (1 / 2) (3 / 2) 1 1 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Disproof of the arrival-unrestricted laxity-flip lemma: on `lemma1CounterInst`, EV `0` arrives
at $0$ and EV `1` arrives at $1$, yielding $\ell_0(0) \le \ell_1(0)$ and $\ell_1(1) < \ell_0(1)$
(for both real and extended laxity) while both printed flip disjuncts fail at $t = 0$. -/
theorem erratum_lemma1_requires_arrival_bound :
    let I := lemma1CounterInst
    let r := sLLF.run I
    I.IsOfflineFeasible ∧ r 0 0 = 1 / 2 ∧ r 1 0 = 0 ∧
    I.laxity r 0 0 ≤ I.laxity r 1 0 ∧ I.extLaxity r 0 0 ≤ I.extLaxity r 1 0 ∧
    I.laxity r 1 1 < I.laxity r 0 1 ∧ I.extLaxity r 1 1 < I.extLaxity r 0 1 ∧
    ¬ ((I.d 0 ≤ 0 ∧ r 0 0 = 0) ∨
      (0 < I.d 0 ∧ 0 < I.d 1 ∧ I.remEnergy r 1 (0 + 1) = 0 ∧ r 0 0 ≠ 0)) := by
  intro I r
  have hoff : I.IsOfflineFeasible := by
    let rOpt : Fin 2 → ℕ → ℝ := fun i t ↦ match i with
      | ⟨0, _⟩ => if t = 0 then 1 / 2 else 0
      | ⟨1, _⟩ => if t = 1 then 1 else if t = 2 then 1 / 2 else 0
    rw [Instance.isOfflineFeasible_iff]
    refine ⟨rOpt, Instance.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Instance.rateConstrained_iff]; refine ⟨fun i t hai hdi ↦ ?_, fun i t hna ↦ ?_⟩
      · fin_cases i <;> dsimp [I, lemma1CounterInst, mkFin2Const, rOpt] at hai hdi ⊢ <;>
          (repeat' split_ifs) <;> norm_num
      · fin_cases i <;> dsimp [I, lemma1CounterInst, mkFin2Const, rOpt] at hna ⊢ <;>
          (repeat' split_ifs) <;> first | rfl | omega
    · rw [Instance.powerConstrained_iff]; intro t _; rw [Fin.sum_univ_two]
      dsimp [I, lemma1CounterInst, mkFin2Const, rOpt]
      (repeat' split_ifs) <;> first | (exfalso; omega) | norm_num
    · rw [Instance.energyConstrained_iff]; intro i; rw [Instance.timeHorizon_def]
      dsimp [I, lemma1CounterInst, mkFin2Const]
      rw [show Finset.Iic 3 = {0, 1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      fin_cases i <;> dsimp [rOpt] <;> norm_num
  have hact0 : I.activeEVs 0 = {0} := by
    ext i; fin_cases i <;> simp [I, lemma1CounterInst, mkFin2Const]
  have hr00 : r 0 0 = 1 / 2 := by
    refine eval_sLLF_active I 1 (fun _ ↦ 1 / 2) ?_ ?_ (by rw [hact0]; decide)
    · intro i hi; obtain rfl : i = 0 := by rw [hact0, Finset.mem_singleton] at hi; exact hi
      rw [I.thresholdRate_of_active _ 1 (by simp [I, lemma1CounterInst, mkFin2Const]),
        I.stepCap_of_nonneg (remEnergy_sLLF_nonneg I 0 0), Instance.laxityOfRem_apply,
        I.remEnergy_zero, clampRate_def]
      dsimp [I, lemma1CounterInst, mkFin2Const]; norm_num
    · rw [hact0, Finset.sum_singleton, Finset.sum_singleton, I.remEnergy_zero]
      dsimp [I, lemma1CounterInst, mkFin2Const]; norm_num
  have hr10 : r 1 0 = 0 :=
    show sLLF.run I 1 0 = 0 from sLLF_run_of_not_mem_activeEVs I (by rw [hact0]; decide)
  have hlax00 : I.laxity r 0 0 = 3 / 2 := by
    rw [Instance.laxity_eq, Instance.remEnergy_zero]
    dsimp [I, lemma1CounterInst, mkFin2Const]; norm_num
  have hlax10 : I.laxity r 1 0 = 3 / 2 := by
    rw [Instance.laxity_eq, Instance.remEnergy_zero]
    dsimp [I, lemma1CounterInst, mkFin2Const]; norm_num
  have hle_ext : I.extLaxity r 0 0 ≤ I.extLaxity r 1 0 := by
    rw [I.extLaxity_of_a_le r 0 (by dsimp [I, lemma1CounterInst, mkFin2Const]; decide),
      I.extLaxity_of_lt_a r 1 (by dsimp [I, lemma1CounterInst, mkFin2Const]; decide)]
    exact le_top
  have hlax01 : I.laxity r 0 1 = 1 := by
    rw [I.laxity_succ_of_lt_d r 0 (by dsimp [I, lemma1CounterInst, mkFin2Const]; decide),
      hlax00, hr00]
    dsimp [I, lemma1CounterInst, mkFin2Const]; norm_num
  have hlax11 : I.laxity r 1 1 = 1 / 2 := by
    rw [I.laxity_succ_of_lt_d r 1 (by dsimp [I, lemma1CounterInst, mkFin2Const]; decide),
      hlax10, hr10]
    dsimp [I, lemma1CounterInst, mkFin2Const]; norm_num
  have hlt_real : I.laxity r 1 1 < I.laxity r 0 1 := by linarith
  have hlt_ext : I.extLaxity r 1 1 < I.extLaxity r 0 1 := by
    rw [I.extLaxity_of_a_le r 1 (by dsimp [I, lemma1CounterInst, mkFin2Const]; decide),
      I.extLaxity_of_a_le r 0 (by dsimp [I, lemma1CounterInst, mkFin2Const]; decide)]
    exact WithTop.coe_lt_coe.mpr hlt_real
  have hno : ¬ ((I.d 0 ≤ 0 ∧ r 0 0 = 0) ∨
      (0 < I.d 0 ∧ 0 < I.d 1 ∧ I.remEnergy r 1 (0 + 1) = 0 ∧ r 0 0 ≠ 0)) := by
    rintro (⟨hd0, _⟩ | ⟨_, _, hrem, _⟩)
    · dsimp [I, lemma1CounterInst, mkFin2Const] at hd0; omega
    · rw [I.remEnergy_succ, I.remEnergy_zero, hr10] at hrem
      dsimp [I, lemma1CounterInst, mkFin2Const] at hrem; norm_num at hrem
  exact ⟨hoff, hr00, hr10, by linarith, hle_ext, hlt_real, hlt_ext, hno⟩

end Lemma1Counterexample

section Cor2Counterexample

/-- Concrete 3-EV offline-feasible problem instance with $T = 3$, $a = (0, 0, 2)$,
$d = (2, 3, 3)$, $e = (1, 2, 1)$, $\bar{r} = (1, 1, 1)$, and $P(t) = 2$ at $t = 1$ and $1$
otherwise, witnessing that weighted proportional fairness fails when active EVs have negative
next-step laxities. -/
noncomputable def cor2CounterInst : Instance (Fin 3) where
  T := 3; a := ![0, 0, 2]; d := ![2, 3, 3]; e := ![1, 2, 1]; rBar := ![1, 1, 1]
  P := fun t ↦ if t = 1 then 2 else 1
  rBarMin := 1; rBarMax := 1; PMin := 1; PMax := 2
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le t := by split_ifs <;> norm_num
  le_PMax t := by split_ifs <;> norm_num

/-- Disproof of unguarded weighted proportional fairness: on the offline-feasible instance
`cor2CounterInst`, `sLLF` induces negative non-zero next-step laxities $\ell_1(3) = \ell_2(3) =
-1/4$ at $t = 2$, and the feasible step $\hat{r} = 0$ yields weighted proportional fairness sum
$4 > 0$. -/
theorem erratum_cor2_weighted_fairness_requires_pos_laxity :
    let I := cor2CounterInst
    let r := sLLF.run I
    let rem2 : Fin 3 → ℝ := fun i ↦ I.remEnergy r i 2
    let rHat : Fin 3 → ℝ := fun _ ↦ 0
    I.IsOfflineFeasible ∧
    r 0 0 = 1 / 2 ∧ r 1 0 = 1 / 2 ∧ r 2 0 = 0 ∧
    r 0 1 = 1 / 2 ∧ r 1 1 = 1 ∧ r 2 1 = 0 ∧
    I.activeEVs 2 = {1, 2} ∧
    rem2 1 = 1 / 2 ∧ rem2 2 = 1 ∧
    r 1 2 = 1 / 4 ∧ r 2 2 = 3 / 4 ∧
    I.laxity r 1 3 = -1 / 4 ∧ I.laxity r 2 3 = -1 / 4 ∧
    (∀ i ∈ I.activeEVs 2, I.laxity r i 3 ≠ 0) ∧
    I.IsOnlineStepFeasible rem2 2 rHat ∧
    (∑ i ∈ I.activeEVs 2, I.rBar i *
      ((I.nextLaxityOfStep rem2 2 rHat i - I.laxity r i 3) / I.laxity r i 3)) = 4 ∧
    0 < ∑ i ∈ I.activeEVs 2, I.rBar i *
      ((I.nextLaxityOfStep rem2 2 rHat i - I.laxity r i 3) / I.laxity r i 3) := by
  intro I r rem2 rHat
  have hoff : I.IsOfflineFeasible := by
    let rOpt : Fin 3 → ℕ → ℝ := fun i t ↦ match i with
      | ⟨0, _⟩ => if t = 1 then 1 else 0
      | ⟨1, _⟩ => if t = 0 ∨ t = 1 then 1 else 0
      | ⟨2, _⟩ => if t = 2 then 1 else 0
    rw [Instance.isOfflineFeasible_iff]
    refine ⟨rOpt, Instance.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Instance.rateConstrained_iff]; refine ⟨fun i t hai hdi ↦ ?_, fun i t hna ↦ ?_⟩
      · fin_cases i <;> dsimp [I, cor2CounterInst, rOpt] at hai hdi ⊢ <;> split_ifs <;> norm_num
      · fin_cases i <;> dsimp [I, cor2CounterInst, rOpt] at hna ⊢ <;>
          split_ifs <;> first | rfl | omega
    · rw [Instance.powerConstrained_iff]; intro t ht; rw [Instance.mem_timeHorizon_iff] at ht
      dsimp [I, cor2CounterInst] at ht ⊢; rw [Fin.sum_univ_three]; dsimp [rOpt]
      interval_cases t <;> norm_num
    · rw [Instance.energyConstrained_iff]; intro i; rw [Instance.timeHorizon_def]
      dsimp [I, cor2CounterInst]; rw [show Finset.Iic 3 = {0, 1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      fin_cases i <;> dsimp [rOpt] <;> norm_num
  have hd0 : I.d 0 = 2 := rfl; have hd1 : I.d 1 = 3 := rfl; have hd2 : I.d 2 = 3 := rfl
  have he0 : I.e 0 = 1 := rfl; have he1 : I.e 1 = 2 := rfl; have he2 : I.e 2 = 1 := rfl
  have hrB : ∀ i, I.rBar i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hact0 : I.activeEVs 0 = {0, 1} := by ext i; fin_cases i <;> simp [I, cor2CounterInst]
  have hstep0 : ∀ i ∈ I.activeEVs 0, r i 0 = (1 / 2 : ℝ) := by
    refine fun i hi ↦ eval_sLLF_active I (1 / 2) (fun _ ↦ 1 / 2) (fun j hj ↦ ?_) ?_ hi
    · rw [hact0, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;>
        (rw [I.thresholdRate_of_active _ (1 / 2) (by simp [I, cor2CounterInst]),
          I.stepCap_of_nonneg (remEnergy_sLLF_nonneg I _ 0), Instance.laxityOfRem_apply,
          I.remEnergy_zero, clampRate_def])
      · rw [hd0, he0, hrB 0]; norm_num
      · rw [hd1, he1, hrB 1]; norm_num
    · rw [hact0, Finset.sum_pair (by decide), Finset.sum_pair (by decide), I.remEnergy_zero,
        I.remEnergy_zero, he0, he1, hrB 0, hrB 1]; simp [I, cor2CounterInst]; norm_num
  have hr00 : r 0 0 = 1 / 2 := hstep0 0 (by rw [hact0]; decide)
  have hr10 : r 1 0 = 1 / 2 := hstep0 1 (by rw [hact0]; decide)
  have hr20 : r 2 0 = 0 :=
    show sLLF.run I 2 0 = 0 from sLLF_run_of_not_mem_activeEVs I (by rw [hact0]; decide)
  have hact1 : I.activeEVs 1 = {0, 1} := by ext i; fin_cases i <;> simp [I, cor2CounterInst]
  have hrem1_0 : I.remEnergy (sLLF.run I) 0 1 = 1 / 2 := by
    rw [I.remEnergy_succ, I.remEnergy_zero, he0]; change 1 - r 0 0 = 1 / 2; rw [hr00]; norm_num
  have hrem1_1 : I.remEnergy (sLLF.run I) 1 1 = 3 / 2 := by
    rw [I.remEnergy_succ, I.remEnergy_zero, he1]; change 2 - r 1 0 = 3 / 2; rw [hr10]; norm_num
  have hstep1 : ∀ i ∈ I.activeEVs 1, r i 1 = ![1 / 2, 1, 0] i := by
    refine fun i hi ↦ eval_sLLF_active I 1 ![1 / 2, 1, 0] (fun j hj ↦ ?_) ?_ hi
    · rw [hact1, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;>
        (rw [I.thresholdRate_of_active _ 1 (by simp [I, cor2CounterInst]),
          I.stepCap_of_nonneg (remEnergy_sLLF_nonneg I _ 1), Instance.laxityOfRem_apply,
          clampRate_def])
      · rw [hrem1_0, hd0, hrB 0]; norm_num
      · rw [hrem1_1, hd1, hrB 1]; norm_num
    · rw [hact1, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        hrem1_0, hrem1_1, hrB 0, hrB 1]; simp [I, cor2CounterInst]; norm_num
  have hr01 : r 0 1 = 1 / 2 := hstep1 0 (by rw [hact1]; decide)
  have hr11 : r 1 1 = 1 := hstep1 1 (by rw [hact1]; decide)
  have hr21 : r 2 1 = 0 :=
    show sLLF.run I 2 1 = 0 from sLLF_run_of_not_mem_activeEVs I (by rw [hact1]; decide)
  have hact2 : I.activeEVs 2 = {1, 2} := by ext i; fin_cases i <;> simp [I, cor2CounterInst]
  have hrem2_1 : I.remEnergy (sLLF.run I) 1 2 = 1 / 2 := by
    rw [I.remEnergy_succ, hrem1_1]; change 3 / 2 - r 1 1 = 1 / 2; rw [hr11]; norm_num
  have hrem2_2 : I.remEnergy (sLLF.run I) 2 2 = 1 := by
    rw [I.remEnergy_succ, I.remEnergy_succ, I.remEnergy_zero, he2]
    change 1 - r 2 0 - r 2 1 = 1; rw [hr20, hr21]; norm_num
  have hstep2 : ∀ i ∈ I.activeEVs 2, r i 2 = ![0, 1 / 4, 3 / 4] i := by
    refine fun i hi ↦ eval_sLLF_active I (-1 / 4) ![0, 1 / 4, 3 / 4] (fun j hj ↦ ?_) ?_ hi
    · rw [hact2, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;>
        (rw [I.thresholdRate_of_active _ (-1 / 4) (by simp [I, cor2CounterInst]),
          I.stepCap_of_nonneg (remEnergy_sLLF_nonneg I _ 2), Instance.laxityOfRem_apply,
          clampRate_def])
      · rw [hrem2_1, hd1, hrB 1]; norm_num
      · rw [hrem2_2, hd2, hrB 2]; norm_num
    · rw [hact2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        hrem2_1, hrem2_2, hrB 1, hrB 2]; simp [I, cor2CounterInst]; norm_num
  have hr12 : r 1 2 = 1 / 4 := hstep2 1 (by rw [hact2]; decide)
  have hr22 : r 2 2 = 3 / 4 := hstep2 2 (by rw [hact2]; decide)
  have hlax3_1 : I.laxity r 1 3 = -1 / 4 := by
    rw [I.laxity_of_d_le r 1 (by dsimp [I, cor2CounterInst]; decide), I.remEnergy_succ,
      show I.remEnergy r 1 2 = 1 / 2 from hrem2_1, hr12, hrB 1]; norm_num
  have hlax3_2 : I.laxity r 2 3 = -1 / 4 := by
    rw [I.laxity_of_d_le r 2 (by dsimp [I, cor2CounterInst]; decide), I.remEnergy_succ,
      show I.remEnergy r 2 2 = 1 from hrem2_2, hr22, hrB 2]; norm_num
  have hne0 : ∀ i ∈ I.activeEVs 2, I.laxity r i 3 ≠ 0 := by
    intro i hi; rw [hact2, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> [rw [hlax3_1]; rw [hlax3_2]] <;> norm_num
  have hhat : I.IsOnlineStepFeasible rem2 2 rHat := by
    rw [Instance.isOnlineStepFeasible_iff]
    refine ⟨fun i hai hdi ↦ ?_, fun _ _ ↦ rfl, by dsimp [I, cor2CounterInst, rHat]; norm_num⟩
    fin_cases i <;> dsimp [I, cor2CounterInst, rHat] at hai hdi ⊢ <;> first
      | omega | norm_num [show rem2 1 = 1 / 2 from hrem2_1, show rem2 2 = 1 from hrem2_2]
  have hnext1 : I.nextLaxityOfStep rem2 2 rHat 1 = -1 / 2 := by
    rw [I.nextLaxityOfStep_of_lt_d rem2 rHat (by dsimp [I, cor2CounterInst]; decide),
      Instance.laxityOfRem_apply, show rem2 1 = 1 / 2 from hrem2_1, hd1, hrB 1]
    dsimp [rHat]; norm_num
  have hnext2 : I.nextLaxityOfStep rem2 2 rHat 2 = -1 := by
    rw [I.nextLaxityOfStep_of_lt_d rem2 rHat (by dsimp [I, cor2CounterInst]; decide),
      Instance.laxityOfRem_apply, show rem2 2 = 1 from hrem2_2, hd2, hrB 2]
    dsimp [rHat]; norm_num
  have hsum_eq : (∑ i ∈ I.activeEVs 2, I.rBar i *
      ((I.nextLaxityOfStep rem2 2 rHat i - I.laxity r i 3) / I.laxity r i 3)) = 4 := by
    rw [hact2, Finset.sum_pair (by decide), hnext1, hnext2, hlax3_1, hlax3_2, hrB 1, hrB 2]
    norm_num
  exact ⟨hoff, hr00, hr10, hr20, hr01, hr11, hr21, hact2, hrem2_1, hrem2_2, hr12, hr22,
    hlax3_1, hlax3_2, hne0, hhat, hsum_eq, by linarith⟩

end Cor2Counterexample

section Thm1Counterexamples

/-- Concrete 2-EV offline-feasible problem instance with $T = 22$, $a = (0, 21)$, $d = (1, 22)$,
$e = (1, 1)$, $\bar{r} = (1, 1)$, and $P \equiv 1$, showing that the power-augmentation formula
gives $\epsilon < 0$ at $N = 20$ and fails to be power feasible. -/
noncomputable def thm1LargeNCounterInst : Instance (Fin 2) :=
  mkFin2Const 22 0 21 1 22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete 2-EV offline-feasible problem instance with $T = 12$, $a = (0, 11)$, $d = (1, 12)$,
$e = (1, 1)$, $\bar{r} = (2, 2)$, and $P \equiv 3$, witnessing the non-integer arrival-spacing
gap $12 < 15 = (P_{\max} / \bar{r}_{\min}) N$ for $N = 10$. -/
noncomputable def thm1NonIntGapInst : Instance (Fin 2) :=
  mkFin2Const 12 0 11 1 12 1 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem thm1Epsilon_1_20_1_1_neg : thm1Epsilon 1 20 1 1 < 0 := by
  rw [thm1Epsilon_def]
  have harg_pos : 0 < Real.sqrt 5 * 1 / (20 * 1) + 1 / 2 := by positivity
  have h400 : (20 : ℝ) < 9 * Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20),
      show (9 * Real.sqrt 5 : ℝ) = Real.sqrt (81 * 5) by
        rw [Real.sqrt_mul (by norm_num), show (81 : ℝ) = 9 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_phi : Real.goldenRatio ^ (-1 : ℝ) = (Real.sqrt 5 - 1) / 2 := by
    rw [Real.rpow_neg_one, Real.goldenRatio, inv_div]; symm
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    exact (eq_div_iff (by positivity)).mpr (by
      linarith [show (Real.sqrt 5 - 1) * (1 + Real.sqrt 5) = Real.sqrt 5 ^ 2 - 1 by ring])
  have hlog : Real.logb Real.goldenRatio (Real.sqrt 5 * 1 / (20 * 1) + 1 / 2) < -1 :=
    (Real.logb_lt_iff_lt_rpow Real.one_lt_goldenRatio harg_pos).mpr (by rw [hinv_phi]; linarith)
  linarith

private theorem thm1_floor_gap_aux :
    4 ≤ 1 + thm1Epsilon 3 2 1 1 ∧ 1 + thm1Epsilon 3 2 1 1 < 5 := by
  rw [thm1Epsilon_def]
  have hsqrt5_gt : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have harg_pos : 0 < Real.sqrt 5 * 3 / (2 * 1) + 1 / 2 := by positivity
  have hphi2 : Real.goldenRatio ^ (2 : ℝ) = (3 + Real.sqrt 5) / 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.goldenRatio_sq,
      Real.goldenRatio]; ring
  have hphi3 : Real.goldenRatio ^ (3 : ℝ) = 2 + Real.sqrt 5 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ,
      Real.goldenRatio_sq, Real.goldenRatio]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); ring_nf; rw [hsq]; ring
  have hlog_lo : 2 < Real.logb Real.goldenRatio (Real.sqrt 5 * 3 / (2 * 1) + 1 / 2) :=
    (Real.lt_logb_iff_rpow_lt Real.one_lt_goldenRatio harg_pos).mpr (by rw [hphi2]; linarith)
  have hlog_hi : Real.logb Real.goldenRatio (Real.sqrt 5 * 3 / (2 * 1) + 1 / 2) < 3 :=
    (Real.logb_lt_iff_lt_rpow Real.one_lt_goldenRatio harg_pos).mpr (by rw [hphi3]; linarith)
  constructor <;> linarith

/-- Disproof of the unguarded power-augmentation theorem, Corollary 3, and the Appendix B
heterogeneous, non-integer, and floor-rounding steps. -/
theorem erratum_thm1_large_N_and_heterogeneous :
    let I := thm1LargeNCounterInst
    let ε := thm1Epsilon 1 20 1 1
    let J := thm1NonIntGapInst
    I.IsOfflineFeasible ∧
    (∀ i, I.e i ≤ (1 : ℝ)) ∧
    (∀ i j : Fin 2, i ≠ j → (20 : ℝ) < |(I.a i : ℝ) - (I.a j : ℝ)|) ∧
    (1 : ℝ) / I.PMax ≤ 20 ∧
    0 < 1 + ε ∧
    ε < 0 ∧
    ¬ sLLF.IsPowerFeasibleOn I ε
      (one_add_thm1Epsilon_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)).le ∧
    (∀ (m : ℕ) (PMax rBarMin rBarMax : ℝ),
      0 < m → 0 < PMax → 0 < rBarMin → rBarMin < rBarMax →
      (m : ℝ) * PMax / rBarMax - ((m : ℝ) - 1) * PMax / rBarMin < PMax / rBarMin) ∧
    ((4 : ℝ) * 1 / 2 - (4 - 1 : ℝ) * 1 / 1 = -1 ∧ (-1 : ℝ) < 1 / 1) ∧
    (J.IsOfflineFeasible ∧
      (∀ i, 0 ≤ J.a i ∧ J.a i < 12) ∧
      (∀ i j : Fin 2, i ≠ j → (10 : ℝ) < |(J.a i : ℝ) - (J.a j : ℝ)|) ∧
      (Finset.Ico 0 12).card = 12 ∧
      ((Finset.Ico 0 12).card : ℝ) < (J.PMax / J.rBarMin) * 10) ∧
    (4 ≤ 1 + thm1Epsilon 3 2 1 1 ∧ 1 + thm1Epsilon 3 2 1 1 < 5 ∧
      (Nat.fib 2 : ℝ) < 3 / (2 * 1)) := by
  intro I ε J
  have hI_off : I.IsOfflineFeasible := by
    refine fin2_singleSlot_offlineFeasible I 0 21 (by decide) ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ <;>
      (dsimp [I, thm1LargeNCounterInst, mkFin2Const]; first | decide | norm_num)
  have he_le : ∀ i, I.e i ≤ (1 : ℝ) := fun i ↦ by
    fin_cases i <;> dsimp [I, thm1LargeNCounterInst, mkFin2Const] <;> norm_num
  have hsep : ∀ i j : Fin 2, i ≠ j → (20 : ℝ) < |(I.a i : ℝ) - (I.a j : ℝ)| := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      dsimp [I, thm1LargeNCounterInst, mkFin2Const] at hij ⊢ <;>
      first | exact absurd rfl hij | norm_num
  have hpos : 0 < 1 + ε :=
    one_add_thm1Epsilon_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnfeas : ¬ sLLF.IsPowerFeasibleOn I ε hpos.le := by
    intro hf; let K := I.powerAugmented ε hpos.le
    have hsched :=
      OnlineAlgorithm.isFeasibleOn_iff.mp (OnlineAlgorithm.isPowerFeasibleOn_iff.mp hf)
    have hpc :=
      (Instance.powerConstrained_iff.mp hsched.powerConstrained) 0 K.zero_mem_timeHorizon
    have hec := (Instance.energyConstrained_iff.mp hsched.energyConstrained) 0
    rw [K.sum_timeHorizon_eq_sum_Ico hsched.rateConstrained 0,
      show Finset.Ico (K.a 0) (K.d 0) = {0} by
        rw [I.powerAugmented_a, I.powerAugmented_d]; decide,
      Finset.sum_singleton] at hec
    have hr_le : sLLF.run K 0 0 ≤ ∑ i : Fin 2, sLLF.run K i 0 := by
      rw [Fin.sum_univ_two]; linarith [K.rate_nonneg hsched.rateConstrained 1 0]
    have hKP : K.P 0 = 1 + ε := by
      rw [I.powerAugmented_P]; dsimp [I, thm1LargeNCounterInst, mkFin2Const]; ring
    have hKe : K.e 0 = 1 := by
      rw [I.powerAugmented_e]; dsimp [I, thm1LargeNCounterInst, mkFin2Const]
    linarith [thm1Epsilon_1_20_1_1_neg]
  have hhet : ∀ (m : ℕ) (PMax rBarMin rBarMax : ℝ),
      0 < m → 0 < PMax → 0 < rBarMin → rBarMin < rBarMax →
      (m : ℝ) * PMax / rBarMax - ((m : ℝ) - 1) * PMax / rBarMin < PMax / rBarMin := by
    intro m PMax rBarMin rBarMax hm hPMax hrMin hlt
    have hdiv : (m : ℝ) * PMax / rBarMax < (m : ℝ) * PMax / rBarMin :=
      div_lt_div_of_pos_left (mul_pos (Nat.cast_pos.mpr hm) hPMax) hrMin hlt
    linarith [show ((m : ℝ) - 1) * PMax / rBarMin + PMax / rBarMin =
      (m : ℝ) * PMax / rBarMin by ring]
  have hJ_off : J.IsOfflineFeasible := by
    refine fin2_singleSlot_offlineFeasible J 0 11 (by decide) ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ <;>
      (dsimp [J, thm1NonIntGapInst, mkFin2Const]; first | decide | norm_num)
  have hJ_sep : ∀ i j : Fin 2, i ≠ j → (10 : ℝ) < |(J.a i : ℝ) - (J.a j : ℝ)| := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      dsimp [J, thm1NonIntGapInst, mkFin2Const] at hij ⊢ <;>
      first | exact absurd rfl hij | norm_num
  have hJ_card : (Finset.Ico 0 12).card = 12 := by decide
  have hJ_lt : ((Finset.Ico 0 12).card : ℝ) < (J.PMax / J.rBarMin) * 10 := by
    rw [hJ_card]; dsimp [J, thm1NonIntGapInst, mkFin2Const]; norm_num
  exact ⟨hI_off, he_le, hsep, by dsimp [I, thm1LargeNCounterInst, mkFin2Const]; norm_num, hpos,
    thm1Epsilon_1_20_1_1_neg, hnfeas, hhet, by constructor <;> norm_num,
    ⟨hJ_off, fun i ↦ by fin_cases i <;> dsimp [J, thm1NonIntGapInst, mkFin2Const] <;> decide,
      hJ_sep, hJ_card, hJ_lt⟩,
    ⟨thm1_floor_gap_aux.1, thm1_floor_gap_aux.2, by norm_num⟩⟩

end Thm1Counterexamples

section Thm2Counterexamples

/-- Concrete 1-EV offline-feasible problem instance with $T = 1$, $a = (0)$, $d = (1)$, $e = (1)$,
$\bar{r} = (3/2)$, and $P \equiv 1$, yielding negative Theorem 2 ratio $\epsilon = -1/2$ and
failing power+rate feasibility. -/
noncomputable def thm2NegEpsCounterInst : Instance (Fin 1) :=
  mkFin1Const 1 1 1 (3 / 2) 1 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete 1-EV offline-feasible problem instance with $T = 1$, $a = (0)$, $d = (1)$,
$e = (1)$, $\bar{r} = (1)$, and $P(0) = 1$, $P(1) = 0$ ($P_{\min} = 0$), illustrating zero
station power inside $[a_0, d_0]$. -/
noncomputable def thm2ZeroPMinCounterInst : Instance (Fin 1) where
  T := 1; a := ![0]; d := ![1]; e := ![1]; rBar := ![1]; P := fun t ↦ if t = 0 then 1 else 0
  rBarMin := 1; rBarMax := 1; PMin := 0; PMax := 1
  a_lt_d i := by obtain rfl := Fin.eq_zero i; decide
  d_le_T i := by obtain rfl := Fin.eq_zero i; decide
  e_nonneg i := by obtain rfl := Fin.eq_zero i; norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by obtain rfl := Fin.eq_zero i; norm_num
  le_rBarMax i := by obtain rfl := Fin.eq_zero i; norm_num
  PMin_nonneg := by norm_num
  PMin_le t := by split_ifs <;> norm_num
  le_PMax t := by split_ifs <;> norm_num

private theorem thm2NegEpsCounterInst_eps_eq : thm2Epsilon thm2NegEpsCounterInst = -1 / 2 := by
  have ha := Finset.left_mem_Icc.mpr (thm2NegEpsCounterInst.a_lt_d 0).le
  have hsup : (Finset.Icc (thm2NegEpsCounterInst.a 0) (thm2NegEpsCounterInst.d 0)).sup'
      ⟨thm2NegEpsCounterInst.a 0, ha⟩ thm2NegEpsCounterInst.P = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun t _ ↦ thm2NegEpsCounterInst.le_PMax t)
      (Finset.le_sup' thm2NegEpsCounterInst.P ha)
  have hinf : (Finset.Icc (thm2NegEpsCounterInst.a 0) (thm2NegEpsCounterInst.d 0)).inf'
      ⟨thm2NegEpsCounterInst.a 0, ha⟩ thm2NegEpsCounterInst.P = 1 :=
    le_antisymm (Finset.inf'_le thm2NegEpsCounterInst.P ha)
      (Finset.le_inf' _ _ fun t _ ↦ thm2NegEpsCounterInst.PMin_le t)
  have hterm : thm2EVTerm thm2NegEpsCounterInst 0 = -1 / 2 := by
    rw [thm2EVTerm_def, hsup, hinf]; dsimp [thm2NegEpsCounterInst, mkFin1Const]; norm_num
  rw [thm2Epsilon_def]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
    (hterm ▸ Finset.le_sup' (thm2EVTerm thm2NegEpsCounterInst) (Finset.mem_univ 0))
  obtain rfl := Fin.eq_zero i; linarith [hterm]

/-- Positivity of $1 + \epsilon$ on `thm2NegEpsCounterInst`, where $\epsilon = -1/2$. -/
theorem thm2NegEpsCounterInst_one_add_eps_pos :
    0 < 1 + thm2Epsilon thm2NegEpsCounterInst := by
  rw [thm2NegEpsCounterInst_eps_eq]; norm_num

/-- Disproof of unguarded power-rate achievability: on `thm2NegEpsCounterInst`, $\epsilon = -1/2$
satisfies $1 + \epsilon = 1/2 > 0$ yet fails power+rate feasibility; on `thm2ZeroPMinCounterInst`,
station power vanishes at time $1 \in [a_0, d_0]$. -/
theorem erratum_thm2_requires_PMin_pos_and_eps_nonneg :
    let I₁ := thm2NegEpsCounterInst
    let ε₁ := thm2Epsilon I₁
    let I₂ := thm2ZeroPMinCounterInst
    I₁.IsOfflineFeasible ∧ ε₁ = -1 / 2 ∧ 0 < 1 + ε₁ ∧
    ¬ sLLF.IsPowerRateFeasibleOn I₁ ε₁ thm2NegEpsCounterInst_one_add_eps_pos ∧
    I₂.IsOfflineFeasible ∧ I₂.PMin = 0 ∧
    1 ∈ Finset.Icc (I₂.a 0) (I₂.d 0) ∧ I₂.P 1 = 0 := by
  intro I₁ ε₁ I₂
  have hoff1 : I₁.IsOfflineFeasible := by
    refine fin1_unit_offlineFeasible I₁ rfl (by decide) rfl ?_ ?_ <;>
      (dsimp [I₁, thm2NegEpsCounterInst, mkFin1Const]; norm_num)
  have heps1 : ε₁ = -1 / 2 := thm2NegEpsCounterInst_eps_eq
  have hnfeas1 : ¬ sLLF.IsPowerRateFeasibleOn I₁ ε₁ thm2NegEpsCounterInst_one_add_eps_pos := by
    intro hf; let J := I₁.powerRateAugmented ε₁ thm2NegEpsCounterInst_one_add_eps_pos
    have hsched := OnlineAlgorithm.isFeasibleOn_iff.mp
      (OnlineAlgorithm.isPowerRateFeasibleOn_iff.mp hf)
    have hpc := (Instance.powerConstrained_iff.mp hsched.powerConstrained)
      0 J.zero_mem_timeHorizon
    have hec := (Instance.energyConstrained_iff.mp hsched.energyConstrained) 0
    rw [J.sum_timeHorizon_eq_sum_Ico hsched.rateConstrained 0,
      show Finset.Ico (J.a 0) (J.d 0) = {0} by
        rw [I₁.powerRateAugmented_a, I₁.powerRateAugmented_d]; decide,
      Finset.sum_singleton] at hec
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      I₁.powerRateAugmented_P, show I₁.P 0 = 1 from rfl, mul_one] at hpc
    have he0 : J.e 0 = 1 := by rw [I₁.powerRateAugmented_e]; rfl
    change ε₁ = -1 / 2 at heps1; linarith
  have hoff2 : I₂.IsOfflineFeasible := by
    refine fin1_unit_offlineFeasible I₂ rfl (by decide) rfl ?_ ?_ <;>
      (dsimp [I₂, thm2ZeroPMinCounterInst]; norm_num)
  exact ⟨hoff1, heps1, thm2NegEpsCounterInst_one_add_eps_pos, hnfeas1, hoff2, rfl,
    by dsimp [I₂, thm2ZeroPMinCounterInst]; decide, by simp [I₂, thm2ZeroPMinCounterInst]⟩

end Thm2Counterexamples

end Papers.arxiv_2102_08610
