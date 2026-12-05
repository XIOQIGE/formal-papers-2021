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

public import «Papers».arxiv_2102_08610.PowerAugmentation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Augmentation Theorems, Corollary 3, and Numerical Bounds

This module completes the formalization of Section III-A-1 and Appendix B under standard Lean
axioms, proving Theorem 1 (`thm:power_aug_LLF`), Corollary 3 (`corollary:power_aug_LLF`), the
numerical upper bound $\log_\varphi(\sqrt{5} + 1/2) + 1 \in (3.091639882, 3.091639883)$, and
jointly satisfiable non-vacuity witnesses, following Niangjun Chen, Christian Kurniawan, Yorie
Nakahira, Lijun Chen, and Steven H. Low, *Smoothed Least-Laxity-First Algorithm for EV Charging*
(`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».thm_power_aug_LLF_of_PMax_le_rBarMin`: feasibility when
  $P_{\max} \le \bar{r}_{\min}$.
* `Papers.«arxiv-2102.08610».thm_power_aug_LLF_of_homogeneous`: homogeneous Theorem 1 bound
  (`rBarMin = rBarMax`) without requiring $P_{\max}$ to be a multiple of $\bar{r}$.
* `Papers.«arxiv-2102.08610».thm_power_aug_LLF`: general heterogeneous Theorem 1 power
  augmentation theorem with the `⌊PMax / rBarMax⌋₊` count factor.
* `Papers.«arxiv-2102.08610».thm1EpsilonFloorSafe`, `Papers.«arxiv-2102.08610».thm1EpsilonHet`,
  `Papers.«arxiv-2102.08610».thm_power_aug_LLF_homogeneous_closedForm`,
  `Papers.«arxiv-2102.08610».thm_power_aug_LLF_heterogeneous_closedForm`: closed-form floor-safe
  homogeneous and general heterogeneous Theorem 1 repairs requiring no auxiliary integer stage or
  Fibonacci hypothesis.
* `Papers.«arxiv-2102.08610».corollary_power_aug_bound`,
  `Papers.«arxiv-2102.08610».corollary_power_aug_LLF`,
  `Papers.«arxiv-2102.08610».corollary_power_aug_LLF_tight`,
  `Papers.«arxiv-2102.08610».corollary_power_aug_LLF_const`: Corollary 3 constant-power bound,
  tight case $N = X / P$, and unbounded-$N$ constant-augmentation form.
* `Papers.«arxiv-2102.08610».thm1WitnessInstance`,
  `Papers.«arxiv-2102.08610».thm1_nonvacuous_witness`,
  `Papers.«arxiv-2102.08610».corollary3WitnessInstance`,
  `Papers.«arxiv-2102.08610».corollary3_nonvacuous_witness`: non-vacuity witnesses for Theorem 1
  and Corollary 3.

## Source correspondence

* `\label{thm:power_aug_LLF}`, `\label{eq:D_bound1}`, `\label{eq:D_bound1_2}`,
  `\label{eq:Dbound_2}`, `\label{eq:XN_ineq}`: `thm_power_aug_LLF_of_PMax_le_rBarMin`,
  `thm_power_aug_LLF_of_homogeneous`, `thm_power_aug_LLF`,
  `thm_power_aug_LLF_homogeneous_closedForm`, `thm_power_aug_LLF_heterogeneous_closedForm`.
* `\label{corollary:power_aug_LLF}`: `corollary_power_aug_bound`, `corollary_power_aug_LLF`,
  `corollary_power_aug_LLF_tight`, `corollary_power_aug_LLF_const`.

## Formalization notes

* In `\label{thm:power_aug_LLF}`, `\label{corollary:power_aug_LLF}`, and Appendix B, large
  inter-arrival separations $N$ can make $\epsilon < 0$ (requiring $2 \le m$ or $3 \le m \le (1 +
  \epsilon) P_{\min}/P_{\max}$ in Theorem 1 and $N \le 2 X / P$ in Corollary 3), the heterogeneous
  subtraction `\label{eq:D_bound1_2}` fails whenever $\bar{r}_{\min} < \bar{r}_{\max}$, non-integer
  ratios in `\label{eq:Dbound_2}` require floor bounds, floor truncation $m = \lfloor n \rfloor$ can
  drop below the continuous Binet threshold unless guarded by the discrete Fibonacci hypothesis
  (`thm_power_aug_LLF`), and Corollary 3 prints $\log_\varphi(\sqrt{5} + 1/2) + 1 \approx
  3.091639884$ whereas the exact value lies in $(3.091639882, 3.091639883)$
  (`corollary_power_aug_bound`, `erratum_thm1_large_N_and_heterogeneous` in `Errata.lean`, and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2102_08610

section SmallPMax

/-- When $P_{\max} \le \bar{r}_{\min}$ and $2 \le m \le (1 + \epsilon) P_{\min} / P_{\max}$,
`sLLF` is $\epsilon$-power feasible on any offline-feasible instance. -/
theorem thm_power_aug_LLF_of_PMax_le_rBarMin {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) (ε : ℝ) (hε : 0 ≤ 1 + ε) (hPMax : 0 < I.PMax)
    (hr : I.PMax ≤ I.rBarMin) (m : ℕ) (hm2 : 2 ≤ m)
    (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax) :
    sLLF.IsPowerFeasibleOn I ε hε := by
  by_contra hn
  rw [OnlineAlgorithm.isPowerFeasibleOn_iff] at hn
  exact not_infeasible_of_PMax_le_rBarMin hI hε hPMax hr hm2 hm_le hn

end SmallPMax

section PowerAugmentationProofs

private theorem energySupplied_subtype_filter_eq {W : Type*}
    (Vtilde : Finset W) (p : W → Prop) [DecidablePred p]
    (r : W → ℕ → ℝ) (t₁ t₂ : ℕ) :
    energySupplied (fun (x : { x : W // x ∈ Vtilde }) τ ↦ r x.1 τ)
        (Finset.univ.filter (fun x : { x : W // x ∈ Vtilde } ↦ p x.1)) t₁ t₂ =
      energySupplied r (Vtilde.filter p) t₁ t₂ := by
  rw [energySupplied_def, energySupplied_def]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem earliestNegTime_setup {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} (hI : I.IsOfflineFeasible) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε)) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let Jtilde := J.restrict (J.infeasVtilde tMinus)
    1 ≤ tMinus ∧ (1 + ε) * I.PMin < thm1CapSum Jtilde (tMinus - 1) :=
  ⟨Instance.one_le_earliestNegTime hI (I.powerAugmented_d ε hε) (I.powerAugmented_e ε hε)
    (fun _ ↦ by rw [I.powerAugmented_rBar]) hn,
   thm1CapSum_gt_at_pred_earliestNegTime hI hε hn⟩

private theorem pred_tk_rBar_lt_remE {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} (hI : I.IsOfflineFeasible) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε)) {k : ℕ}
    (hk_le : (k : ℝ) * I.PMax ≤ (1 + ε) * I.PMin)
    (htk_pos : 1 ≤ thm1ThresholdTime ((I.powerAugmented ε hε).restrict
      ((I.powerAugmented ε hε).infeasVtilde ((I.powerAugmented ε hε).earliestNegTime hn)))
      ((I.powerAugmented ε hε).earliestNegTime hn) I.PMax k) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let Jtilde := J.restrict (J.infeasVtilde tMinus)
    let t := thm1ThresholdTime Jtilde tMinus I.PMax
    ∀ x : { x : V // x ∈ J.infeasVtilde tMinus },
      x ∈ Jtilde.activeEVs (t k - 1) → 0 < Jtilde.remEnergy (sLLF.run Jtilde) x (t k) →
      I.rBarMin ≤ min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t k - 1)) := by
  intro J tMinus Jtilde t x hx_act hpos
  rcases earliestNegTime_setup hI hε hn with ⟨ht1, hgt_pred⟩
  have hpred_lt := thm1CapSum_pred_lt_of_one_le Jtilde ht1 (le_trans hk_le hgt_pred.le) htk_pos
  have hP_pred : (k : ℝ) * I.PMax ≤ Jtilde.P (t k - 1) := by
    rw [J.restrict_P, I.powerAugmented_P]
    exact le_trans hk_le (mul_le_mul_of_nonneg_left (I.PMin_le (t k - 1)) hε)
  have hsum_lt_P : ∑ y : { y : V // y ∈ J.infeasVtilde tMinus },
      sLLF.run Jtilde y (t k - 1) < Jtilde.P (t k - 1) := by
    rw [sum_univ_sLLF_run, ← thm1CapSum_def]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hpred_lt hP_pred)
  have hfull := sLLF_run_eq_min_of_sum_lt_P Jtilde hsum_lt_P hx_act
  have hrBar_lt : Jtilde.rBar x < Jtilde.remEnergy (sLLF.run Jtilde) x (t k - 1) := by
    by_contra hle_r
    rw [min_eq_right (not_lt.mp hle_r)] at hfull
    have h1 := Jtilde.remEnergy_succ (sLLF.run Jtilde) x (t k - 1)
    rw [Nat.sub_add_cancel htk_pos, hfull, sub_self] at h1
    linarith
  rw [min_eq_left hrBar_lt.le, J.restrict_rBar, I.powerAugmented_rBar]
  exact I.rBarMin_le x.1

private theorem pred_t1_rBar_lt_remE {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar)
    {ε : ℝ} (hε : 0 ≤ 1 + ε) (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε))
    (h_one_le : I.PMax ≤ (1 + ε) * I.PMin) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let Jtilde := J.restrict (J.infeasVtilde tMinus)
    let t := thm1ThresholdTime Jtilde tMinus I.PMax
    ∀ x : { x : V // x ∈ J.infeasVtilde tMinus },
      I.a x.1 < t 1 → 0 < Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) →
      x ∈ Jtilde.activeEVs (t 1 - 1) ∧
        I.rBarMin ≤ min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1)) := by
  intro J tMinus Jtilde t x hax hpos
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  rcases earliestNegTime_setup hI hε hn with ⟨ht1, hgt_pred⟩
  have hcap_one : ((1 : ℕ) : ℝ) * I.PMax ≤ thm1CapSum Jtilde (tMinus - 1) := by
    simpa using le_trans h_one_le hgt_pred.le
  have ht1_lt : t 1 < tMinus := thm1ThresholdTime_lt Jtilde ht1 hcap_one
  have hdx : t 1 - 1 < Jtilde.d x := by
    by_contra hdle
    have hdle' : J.d x.1 ≤ t 1 - 1 := by rw [J.restrict_d] at hdle; exact not_lt.mp hdle
    rcases Instance.mem_infeasVtilde_iff.mp x.2 with ⟨hxA, hxF | hxS1⟩
    · have hlax := J.laxity_nonneg_of_lt_earliestNegTime hn (by omega : t 1 - 1 < tMinus) x.1
      rw [J.laxity_of_d_le (sLLF.run J) x.1 hdle'] at hlax
      have hrem_J0 : J.remEnergy (sLLF.run J) x.1 (t 1 - 1) = 0 := by
        have h1 : J.remEnergy (sLLF.run J) x.1 (t 1 - 1) / J.rBar x.1 ≤ 0 := neg_nonneg.mp hlax
        have h2 : 0 ≤ J.remEnergy (sLLF.run J) x.1 (t 1 - 1) / J.rBar x.1 :=
          div_nonneg (remEnergy_sLLF_nonneg J x.1 (t 1 - 1)) (J.rBar_nonneg x.1)
        exact (div_eq_zero_iff.mp (le_antisymm h1 h2)).resolve_right (J.rBar_ne_zero x.1)
      have hanti := J.remEnergy_anti (sLLF_rateConstrained J) x.1 (by omega : t 1 - 1 ≤ t 1)
      have heq := remEnergy_restrict_eq_of_mem_F J ht1_lt.le
        (Instance.mem_infeasF_iff.mpr ⟨hxA, hxF⟩)
      change Jtilde.remEnergy (sLLF.run Jtilde) ⟨x.1, _⟩ (t 1) =
        J.remEnergy (sLLF.run J) x.1 (t 1) at heq
      linarith [remEnergy_sLLF_nonneg J x.1 (t 1)]
    · have hrem_t0 := remEnergy_restrict_eq_zero_of_mem_S1 J
        (Instance.mem_infeasS1_iff.mpr ⟨hxA, hxS1⟩)
      have hdt : Jtilde.d x ≤ tMinus := by rw [J.restrict_d]; exact hxS1.2
      have hdt1 : Jtilde.d x ≤ t 1 := by rw [J.restrict_d]; exact le_trans hdle' (Nat.sub_le _ _)
      have heq : Jtilde.remEnergy (sLLF.run Jtilde) x tMinus =
          Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) := by
        rw [Jtilde.remEnergy_eq_of_d_le (sLLF_rateConstrained Jtilde) hdt,
          Jtilde.remEnergy_eq_of_d_le (sLLF_rateConstrained Jtilde) hdt1]
      change Jtilde.remEnergy (sLLF.run Jtilde) ⟨x.1, _⟩ tMinus = 0 at hrem_t0
      linarith
  have hx_act : x ∈ Jtilde.activeEVs (t 1 - 1) := by
    rw [Instance.mem_activeEVs_iff, J.restrict_a, I.powerAugmented_a]; exact ⟨by omega, hdx⟩
  have ht_one := one_le_thm1ThresholdTime_one hrStar hε hn h_one_le
  exact ⟨hx_act, pred_tk_rBar_lt_remE hI hε hn (by simpa using h_one_le) ht_one x hx_act hpos⟩

private theorem S_card_and_hatT_two_bound {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} (hI : I.IsOfflineFeasible) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε)) (hPMax : 0 < I.PMax)
    {m : ℕ} (hm2 : 2 ≤ m) (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax)
    {X : ℝ} (hDemand : ∀ i, I.e i ≤ X) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let hatT := thm1IntervalHatT
      (thm1ThresholdTime (J.restrict (J.infeasVtilde tMinus)) tMinus I.PMax) tMinus
    ∃ S : Finset { x : V // x ∈ J.infeasVtilde tMinus },
      (S.card : ℝ) * I.rBarMin < I.PMax ∧
      1 ≤ S.card ∧
      I.PMax * ((hatT 2).card : ℝ) < (S.card : ℝ) * X := by
  classical
  intro J tMinus hatT
  let Jtilde := J.restrict (J.infeasVtilde tMinus)
  let t := thm1ThresholdTime Jtilde tMinus I.PMax
  let T := thm1IntervalT t
  rcases Instance.isOfflineFeasible_iff.mp hI with ⟨rStar, hrStar⟩
  rcases earliestNegTime_setup hI hε hn with ⟨ht1, hgt_pred⟩
  have hm_mul : (m : ℝ) * I.PMax ≤ (1 + ε) * I.PMin := (le_div_iff₀ hPMax).mp hm_le
  have h_one_le : I.PMax ≤ (1 + ε) * I.PMin :=
    le_trans (le_mul_of_one_le_left hPMax.le (by exact_mod_cast (by omega : 1 ≤ m))) hm_mul
  have ht_one := one_le_thm1ThresholdTime_one hrStar hε hn h_one_le
  have hpred_lt : thm1CapSum Jtilde (t 1 - 1) < I.PMax := by
    simpa using thm1CapSum_pred_lt_of_one_le Jtilde ht1
      (by simpa using le_trans h_one_le hgt_pred.le) ht_one
  have hdelta := (lemma_TandD hrStar hε hn hPMax hm_le).1 1 le_rfl hm2
  let A_T1 := (J.infeasVtilde tMinus).filter (fun x ↦ I.a x ∈ T 1)
  let A_T1_tilde :=
    Finset.univ.filter (fun x : { x : V // x ∈ J.infeasVtilde tMinus } ↦ I.a x.1 ∈ T 1)
  let S := A_T1_tilde.filter (fun x ↦ 0 < Jtilde.remEnergy (sLLF.run Jtilde) x (t 1))
  have hS_prop : ∀ x ∈ S, x ∈ Jtilde.activeEVs (t 1 - 1) ∧
      I.rBarMin ≤ min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx2 := (Finset.mem_filter.mp hx.1).2
    dsimp only [T] at hx2; rw [thm1IntervalT_def, Finset.mem_Ico] at hx2
    exact pred_t1_rBar_lt_remE hrStar hε hn h_one_le x hx2.2 hx.2
  have hS_card_lt : (S.card : ℝ) * I.rBarMin < I.PMax := by
    have h1 : (S.card : ℝ) * I.rBarMin ≤
        ∑ x ∈ S, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x hx ↦ (hS_prop x hx).2
    have h2 : ∑ x ∈ S, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1)) ≤
        thm1CapSum Jtilde (t 1 - 1) := by
      rw [thm1CapSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ (hS_prop x hx).1) fun y _ _ ↦
        le_min (Jtilde.rBar_nonneg y) (remEnergy_sLLF_nonneg Jtilde y (t 1 - 1))
    linarith
  have hdiff_bound : energySupplied rStar A_T1 0 (t 1 - 1) -
      energySupplied (sLLF.run Jtilde) A_T1_tilde 0 (t 1 - 1) ≤ (S.card : ℝ) * X := by
    have h_bij : energySupplied rStar A_T1 0 (t 1 - 1) =
        energySupplied (fun x τ ↦ rStar x.1 τ) A_T1_tilde 0 (t 1 - 1) :=
      (energySupplied_subtype_filter_eq (J.infeasVtilde tMinus) (fun x ↦ I.a x ∈ T 1) rStar 0
        (t 1 - 1)).symm
    rw [h_bij, energySupplied_def, energySupplied_def, ← Finset.sum_sub_distrib]
    have hrange : Finset.Icc 0 (t 1 - 1) = Finset.range (t 1) := by
      rw [← Nat.range_succ_eq_Icc_zero (t 1 - 1), Nat.sub_add_cancel ht_one]
    have hterm : ∀ x ∈ A_T1_tilde,
        ((∑ τ ∈ Finset.Icc 0 (t 1 - 1), rStar x.1 τ) -
          ∑ τ ∈ Finset.Icc 0 (t 1 - 1), sLLF.run Jtilde x τ) ≤ if x ∈ S then X else 0 := by
      intro x hx
      have hS_eq : (∑ τ ∈ Finset.Icc 0 (t 1 - 1), rStar x.1 τ) =
          I.e x.1 - I.remEnergy rStar x.1 (t 1) := by rw [hrange, I.remEnergy_def]; ring
      have hT_eq : (∑ τ ∈ Finset.Icc 0 (t 1 - 1), sLLF.run Jtilde x τ) =
          I.e x.1 - Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) := by
        rw [hrange, Jtilde.remEnergy_def, J.restrict_e, I.powerAugmented_e]; ring
      rw [hS_eq, hT_eq]
      split_ifs with hxS
      · have h1 := I.remEnergy_nonneg_of_isFeasibleSchedule hrStar x.1 (t 1)
        have hanti := Jtilde.remEnergy_anti (sLLF_rateConstrained Jtilde) x (Nat.zero_le (t 1))
        rw [Jtilde.remEnergy_zero, J.restrict_e, I.powerAugmented_e] at hanti
        linarith [hDemand x.1]
      · have hnp : ¬ (0 < Jtilde.remEnergy (sLLF.run Jtilde) x (t 1)) :=
          fun hp ↦ hxS (Finset.mem_filter.mpr ⟨hx, hp⟩)
        have h0 : Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) = 0 :=
          le_antisymm (not_lt.mp hnp) (remEnergy_sLLF_nonneg Jtilde x (t 1))
        rw [h0, sub_zero]
        linarith [I.remEnergy_nonneg_of_isFeasibleSchedule hrStar x.1 (t 1)]
    have hsum_ite : (∑ x ∈ A_T1_tilde, if x ∈ S then X else 0) = (S.card : ℝ) * X := by
      rw [← Finset.sum_filter, show A_T1_tilde.filter (fun x ↦ x ∈ S) = S from by ext; simp [S],
        Finset.sum_const, nsmul_eq_mul]
    exact le_trans (Finset.sum_le_sum hterm) hsum_ite.le
  have hhat_lt : I.PMax * ((hatT 2).card : ℝ) < (S.card : ℝ) * X := by
    dsimp only [hatT, t, Jtilde, tMinus, J] at hdelta ⊢; linarith
  have hS_pos : 1 ≤ S.card := by
    by_contra h0
    have hS0 : S.card = 0 := by omega
    have hnonneg : 0 ≤ I.PMax * ((hatT 2).card : ℝ) := by positivity
    rw [hS0] at hhat_lt; norm_num at hhat_lt; linarith
  exact ⟨S, hS_card_lt, hS_pos, hhat_lt⟩

private theorem in_arrivals_cap_and_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} (hI : I.IsOfflineFeasible) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε)) (hPMax : 0 < I.PMax)
    {m : ℕ} (hm2 : 2 ≤ m) (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax)
    {N : ℝ} (hSep : ∀ i j, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let hatT := thm1IntervalHatT
      (thm1ThresholdTime (J.restrict (J.infeasVtilde tMinus)) tMinus I.PMax) tMinus
    ∃ U_before U_in : Finset { x : V // x ∈ J.infeasVtilde tMinus },
      (m : ℝ) * I.PMax ≤ ((U_before.card + U_in.card : ℕ) : ℝ) * I.rBarMax ∧
      (U_before.card : ℝ) * I.rBarMin < ((m - 1 : ℕ) : ℝ) * I.PMax ∧
      I.PMax / I.rBarMax < (U_in.card : ℝ) ∧
      ((U_in.card : ℝ) - 1) * N + 1 ≤ ((hatT (m - 1)).card : ℝ) ∧
      U_in.Nonempty := by
  classical
  intro J tMinus hatT
  let Jtilde := J.restrict (J.infeasVtilde tMinus)
  let t := thm1ThresholdTime Jtilde tMinus I.PMax
  rcases Instance.isOfflineFeasible_iff.mp hI with ⟨rStar, hrStar⟩
  rcases earliestNegTime_setup hI hε hn with ⟨ht1, hgt_pred⟩
  have hm_mul : (m : ℝ) * I.PMax ≤ (1 + ε) * I.PMin := (le_div_iff₀ hPMax).mp hm_le
  have h_one_le : I.PMax ≤ (1 + ε) * I.PMin :=
    le_trans (le_mul_of_one_le_left hPMax.le (by exact_mod_cast (by omega : 1 ≤ m))) hm_mul
  have ht_one := one_le_thm1ThresholdTime_one hrStar hε hn h_one_le
  have ht_pred_one : 1 ≤ t (m - 1) :=
    le_trans ht_one (thm1ThresholdTime_mono Jtilde ht1 hPMax.le (by omega))
  have ht_mono : t (m - 1) ≤ t m := thm1ThresholdTime_mono Jtilde ht1 hPMax.le (Nat.sub_le m 1)
  have hcap_m := le_trans hm_mul hgt_pred.le
  have htm_lt := thm1ThresholdTime_lt Jtilde ht1 hcap_m
  have hcap_tm := thm1ThresholdTime_spec Jtilde ht1 hcap_m (t m)
    (Finset.mem_Ico.mpr ⟨le_rfl, htm_lt⟩)
  have hm1_mul : ((m - 1 : ℕ) : ℝ) * I.PMax ≤ (1 + ε) * I.PMin :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) hPMax.le) hm_mul
  have hpred_lt :=
    thm1CapSum_pred_lt_of_one_le Jtilde ht1 (le_trans hm1_mul hgt_pred.le) ht_pred_one
  let U_all := (Jtilde.activeEVs (t m)).filter
    (fun x ↦ 0 < Jtilde.remEnergy (sLLF.run Jtilde) x (t m))
  let U_before := U_all.filter (fun x ↦ I.a x.1 < t (m - 1))
  let U_in := U_all.filter (fun x ↦ t (m - 1) ≤ I.a x.1)
  have hdisj : Disjoint U_before U_in := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; omega
  have hunion : U_before ∪ U_in = U_all := by
    ext x; simp only [U_before, U_in, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ (lt_or_ge (I.a x.1) (t (m - 1))).imp (fun hlt ↦ ⟨h, hlt⟩) (fun hge ↦ ⟨h, hge⟩)⟩
  have hcard_eq : U_all.card = U_before.card + U_in.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hrBar_le : ∀ x : { x : V // x ∈ J.infeasVtilde tMinus }, Jtilde.rBar x ≤ I.rBarMax := by
    intro x; rw [J.restrict_rBar, I.powerAugmented_rBar]; exact I.le_rBarMax x.1
  have hcap_tm_eq : thm1CapSum Jtilde (t m) =
      ∑ x ∈ U_all, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t m)) := by
    rw [thm1CapSum_def]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnx ↦ ?_
    rw [Finset.mem_filter, not_and] at hnx
    rw [le_antisymm (not_lt.mp (hnx hx)) (remEnergy_sLLF_nonneg Jtilde x (t m)),
      min_eq_right (Jtilde.rBar_nonneg x)]
  have hset_le : ∀ S : Finset { x : V // x ∈ J.infeasVtilde tMinus },
      ∑ x ∈ S, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t m)) ≤
        (S.card : ℝ) * I.rBarMax := fun S ↦ by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ ↦ le_trans (min_le_left _ _) (hrBar_le x)
  have hUb_act : U_before ⊆ Jtilde.activeEVs (t (m - 1) - 1) := fun x hx ↦ by
    have hact := Instance.mem_activeEVs_iff.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    rw [J.restrict_a, J.restrict_d, I.powerAugmented_a] at hact
    have hax : I.a x.1 < t (m - 1) := (Finset.mem_filter.mp hx).2
    rw [Instance.mem_activeEVs_iff, J.restrict_a, J.restrict_d, I.powerAugmented_a]
    exact ⟨by omega, by omega⟩
  have hbefore_cap : ∑ x ∈ U_before,
        min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t (m - 1) - 1)) ≤
      thm1CapSum Jtilde (t (m - 1) - 1) := by
    rw [thm1CapSum_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hUb_act fun y _ _ ↦
      le_min (Jtilde.rBar_nonneg y) (remEnergy_sLLF_nonneg Jtilde y (t (m - 1) - 1))
  have hUb_bound : (U_before.card : ℝ) * I.rBarMin < ((m - 1 : ℕ) : ℝ) * I.PMax := by
    have h1 : (U_before.card : ℝ) * I.rBarMin ≤ ∑ x ∈ U_before,
        min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t (m - 1) - 1)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hpos_tm := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hpos_m1 := lt_of_lt_of_le hpos_tm
        (Jtilde.remEnergy_anti (sLLF_rateConstrained Jtilde) x ht_mono)
      exact pred_tk_rBar_lt_remE hI hε hn hm1_mul ht_pred_one x (hUb_act hx) hpos_m1
    linarith
  have hsum_before_lt :
      ∑ x ∈ U_before, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t m)) <
        ((m - 1 : ℕ) : ℝ) * I.PMax := by
    have hle1 : ∑ x ∈ U_before, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t m)) ≤
        ∑ x ∈ U_before,
          min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t (m - 1) - 1)) :=
      Finset.sum_le_sum fun x _ ↦
        min_le_min_left _ (Jtilde.remEnergy_anti (sLLF_rateConstrained Jtilde) x (by omega))
    linarith
  have hsplit_tm : thm1CapSum Jtilde (t m) =
      (∑ x ∈ U_before, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t m))) +
      (∑ x ∈ U_in, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t m))) := by
    rw [hcap_tm_eq, ← hunion, Finset.sum_union hdisj]
  have hm_cast : (m : ℝ) * I.PMax = ((m - 1 : ℕ) : ℝ) * I.PMax + I.PMax := by
    have h2 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
    rw [← h2]; ring
  have hPMax_lt_Uin : I.PMax < (U_in.card : ℝ) * I.rBarMax := by
    have := hset_le U_in; linarith
  have hUin_ne : U_in.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty] at hPMax_lt_Uin; norm_num at hPMax_lt_Uin; linarith
  have hrBarMax_pos : 0 < I.rBarMax := by
    rcases hUin_ne with ⟨x₀, _⟩; exact lt_of_lt_of_le (I.rBar_pos x₀.1) (I.le_rBarMax x₀.1)
  let B := U_in.image Subtype.val
  have hB_bounds : ∀ y ∈ B, t (m - 1) ≤ I.a y ∧ I.a y < tMinus := by
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx_act := Instance.mem_activeEVs_iff.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    rw [J.restrict_a, I.powerAugmented_a] at hx_act
    exact ⟨(Finset.mem_filter.mp hx).2, lt_of_le_of_lt hx_act.1 htm_lt⟩
  have harr := card_arrivals_lower_bound I N (hUin_ne.image Subtype.val) hB_bounds
    fun i _ j _ hij ↦ hSep i j hij
  rw [Finset.card_image_of_injective U_in Subtype.val_injective,
    ← thm1IntervalHatT_def t tMinus (m - 1)] at harr
  refine ⟨U_before, U_in, ?_, hUb_bound, (div_lt_iff₀ hrBarMax_pos).mpr hPMax_lt_Uin, harr,
    hUin_ne⟩
  rw [hcap_tm_eq] at hcap_tm
  rw [← hcard_eq]
  exact le_trans hcap_tm (hset_le U_all)

end PowerAugmentationProofs

section Theorem1

private theorem thm_power_aug_LLF_of_homogeneous_eps {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) {X N ε : ℝ} (hN : 0 < N) (hPMax : 0 < I.PMax)
    (hrHom : I.rBarMin = I.rBarMax)
    (hDemand : ∀ i, I.e i ≤ X) (hSep : ∀ i j, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|)
    {m : ℕ} (hm3 : 3 ≤ m) (hε : 0 ≤ 1 + ε)
    (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax)
    (hfib : X / (N * I.PMax) ≤ (Nat.fib (m - 2) : ℝ)) :
    sLLF.IsPowerFeasibleOn I ε hε := by
  classical
  by_contra hn
  rw [OnlineAlgorithm.isPowerFeasibleOn_iff] at hn
  rcases Instance.isOfflineFeasible_iff.mp hI with ⟨rStar, hrStar⟩
  rcases S_card_and_hatT_two_bound hI hε hn hPMax (by omega) hm_le hDemand with
    ⟨S, hS_card, hS_pos, hhat2⟩
  rcases in_arrivals_cap_and_bounds hI hε hn hPMax (by omega) hm_le hSep with
    ⟨U_before, U_in, hUall, hUb, _, harr, _⟩
  have hsum_rBar : ((U_before.card : ℝ) + (S.card : ℝ)) * I.rBarMin <
      ((U_before.card + U_in.card : ℕ) : ℝ) * I.rBarMin := by
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
    have hlt1 : ((U_before.card : ℝ) + (S.card : ℝ)) * I.rBarMin < (m : ℝ) * I.PMax := by
      rw [← hm1]; linarith
    rw [hrHom] at hlt1 ⊢; exact lt_of_lt_of_le hlt1 hUall
  have hS_le_pred : (S.card : ℝ) ≤ (U_in.card : ℝ) - 1 := by
    have h1 := lt_of_mul_lt_mul_right hsum_rBar I.rBarMin_pos.le; push_cast at h1
    have h2 : (S.card : ℝ) + 1 ≤ (U_in.card : ℝ) := by
      exact_mod_cast (Nat.cast_lt.mp (by linarith : (S.card : ℝ) < U_in.card) :
        S.card + 1 ≤ U_in.card)
    linarith
  have hfib_le := fib_mul_hatT_le_hatT_two hrStar hε hn hPMax hm3 hm_le
  have hfib_pos : (0 : ℝ) < (Nat.fib (m - 2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
  have hmul_lt : I.PMax * ((Nat.fib (m - 2) : ℝ) * ((S.card : ℝ) * N + 1)) < (S.card : ℝ) * X :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_trans (mul_le_mul_of_nonneg_left (le_trans (by nlinarith) harr) hfib_pos.le) hfib_le)
      hPMax.le) hhat2
  have hstrict : (S.card : ℝ) * (N * I.PMax) * (Nat.fib (m - 2) : ℝ) < (S.card : ℝ) * X := by
    have hpos_add : 0 < I.PMax * (Nat.fib (m - 2) : ℝ) := mul_pos hPMax hfib_pos
    nlinarith
  have hfib_lt : (Nat.fib (m - 2) : ℝ) < X / (N * I.PMax) :=
    (lt_div_iff₀ (mul_pos hN hPMax)).mpr (lt_of_mul_lt_mul_left (by linarith) hS_pos_r.le)
  linarith

private theorem thm_power_aug_LLF_of_het_eps {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) {X N ε : ℝ} (hX : 0 < X) (hN : 0 < N)
    (hPMax : 0 < I.PMax)
    (hDemand : ∀ i, I.e i ≤ X) (hSep : ∀ i j, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|)
    {m : ℕ} (hm3 : 3 ≤ m) (hε : 0 ≤ 1 + ε)
    (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax)
    (hfib : X / I.rBarMin ≤
      (Nat.fib (m - 2) : ℝ) * ((Nat.floor (I.PMax / I.rBarMax) : ℝ) * N + 1)) :
    sLLF.IsPowerFeasibleOn I ε hε := by
  classical
  by_contra hn
  rw [OnlineAlgorithm.isPowerFeasibleOn_iff] at hn
  rcases Instance.isOfflineFeasible_iff.mp hI with ⟨rStar, hrStar⟩
  rcases in_arrivals_cap_and_bounds hI hε hn hPMax (by omega) hm_le hSep with
    ⟨_, U_in, _, _, hUin_div, harr, hUin_nonempty⟩
  have hfloor_lt : Nat.floor (I.PMax / I.rBarMax) < U_in.card :=
    (Nat.floor_lt' hUin_nonempty.card_ne_zero).mpr hUin_div
  have hfloor_pred : (Nat.floor (I.PMax / I.rBarMax) : ℝ) ≤ (U_in.card : ℝ) - 1 := by
    have h2 : (Nat.floor (I.PMax / I.rBarMax) : ℝ) + 1 ≤ (U_in.card : ℝ) := by
      exact_mod_cast hfloor_lt
    linarith
  have hfib_le := fib_mul_hatT_le_hatT_two hrStar hε hn hPMax hm3 hm_le
  have hhat2 := hatT_two_lt_X_div_rBarMin hI hε hn hPMax (by omega) hm_le hX hDemand
  have hfib_pos : (0 : ℝ) < (Nat.fib (m - 2) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have h3 : (Nat.fib (m - 2) : ℝ) * ((Nat.floor (I.PMax / I.rBarMax) : ℝ) * N + 1) <
      X / I.rBarMin :=
    lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left (le_trans (by nlinarith) harr)
      hfib_pos.le) hfib_le) hhat2
  linarith

/-- **Theorem 1 (homogeneous peak rates)**: for homogeneous peak rates $\bar{r}_{\min} =
\bar{r}_{\max}$ (without assuming $P_{\max}$ is a multiple of $\bar{r}$), if
$e_i \le X$, $|a_i - a_j| > N$, $3 \le m \le (1 + \epsilon) P_{\min} / P_{\max}$, and
$X / (N P_{\max}) \le f_{m-2}$, then `sLLF` is $\epsilon$-power feasible for
$\epsilon = \text{thm1Epsilon } X\, N\, P_{\min}\, P_{\max}$. -/
theorem thm_power_aug_LLF_of_homogeneous {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) {X N : ℝ} (hX : 0 < X) (hN : 0 < N)
    (hPMin : 0 < I.PMin) (hPMax : 0 < I.PMax) (hrHom : I.rBarMin = I.rBarMax)
    (hDemand : ∀ i, I.e i ≤ X) (hSep : ∀ i j, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|)
    {m : ℕ} (hm3 : 3 ≤ m)
    (hm_le : (m : ℝ) ≤ (1 + thm1Epsilon X N I.PMin I.PMax) * I.PMin / I.PMax)
    (hfib : X / (N * I.PMax) ≤ (Nat.fib (m - 2) : ℝ))
    (hε : 0 ≤ 1 + thm1Epsilon X N I.PMin I.PMax :=
      (one_add_thm1Epsilon_pos hX hN hPMin hPMax).le) :
    sLLF.IsPowerFeasibleOn I (thm1Epsilon X N I.PMin I.PMax) hε :=
  thm_power_aug_LLF_of_homogeneous_eps I hI hN hPMax hrHom hDemand hSep hm3 hε hm_le hfib

/-- **Theorem 1** (`thm:power_aug_LLF`, general heterogeneous rates): if $e_i \le X$,
$|a_i - a_j| > N$, $3 \le m \le (1 + \epsilon) P_{\min} / P_{\max}$, and
$X / (N \bar{r}_{\min}) \le f_{m-2} \lfloor P_{\max} / \bar{r}_{\max} \rfloor$, then `sLLF` is
$\epsilon$-power feasible for $\epsilon = \text{thm1Epsilon } X\, N\, P_{\min}\, P_{\max}$. -/
theorem thm_power_aug_LLF {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) {X N : ℝ} (hX : 0 < X) (hN : 0 < N)
    (hPMin : 0 < I.PMin) (hPMax : 0 < I.PMax)
    (hDemand : ∀ i, I.e i ≤ X) (hSep : ∀ i j, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|)
    {m : ℕ} (hm3 : 3 ≤ m)
    (hm_le : (m : ℝ) ≤ (1 + thm1Epsilon X N I.PMin I.PMax) * I.PMin / I.PMax)
    (hfib : X / (N * I.rBarMin) ≤ (Nat.fib (m - 2) : ℝ) * (Nat.floor (I.PMax / I.rBarMax) : ℝ))
    (hε : 0 ≤ 1 + thm1Epsilon X N I.PMin I.PMax :=
      (one_add_thm1Epsilon_pos hX hN hPMin hPMax).le) :
    sLLF.IsPowerFeasibleOn I (thm1Epsilon X N I.PMin I.PMax) hε := by
  have hfib' : X / I.rBarMin ≤
      (Nat.fib (m - 2) : ℝ) * ((Nat.floor (I.PMax / I.rBarMax) : ℝ) * N + 1) := by
    have h1 : X / I.rBarMin ≤
        (Nat.fib (m - 2) : ℝ) * (Nat.floor (I.PMax / I.rBarMax) : ℝ) * N := by
      have hdiv : (X / I.rBarMin) / N ≤
          (Nat.fib (m - 2) : ℝ) * (Nat.floor (I.PMax / I.rBarMax) : ℝ) := by
        rwa [div_div, mul_comm I.rBarMin N]
      exact (div_le_iff₀ hN).mp hdiv
    have hfib_nn : (0 : ℝ) ≤ (Nat.fib (m - 2) : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact thm_power_aug_LLF_of_het_eps I hI hX hN hPMax hDemand hSep hm3 hε hm_le hfib'

/-- Floor-safe closed-form homogeneous power augmentation factor
$\frac{P_{\max}}{P_{\min}} \max(\log_\varphi(\frac{\sqrt{5} X}{N P_{\max}} + \frac{1}{2}) + 3,
3) - 1$, absorbing both the large-$N$ domain guard and the Binet floor step. -/
noncomputable def thm1EpsilonFloorSafe (X N PMin PMax : ℝ) : ℝ :=
  (PMax / PMin) *
    max (Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * PMax) + 1 / 2) + 3) 3 - 1

theorem thm1EpsilonFloorSafe_def (X N PMin PMax : ℝ) :
    thm1EpsilonFloorSafe X N PMin PMax =
      (PMax / PMin) *
        max (Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * PMax) + 1 / 2) + 3) 3 - 1 := by
  rfl

/-- Positivity of $1 + \text{thm1EpsilonFloorSafe}$. -/
theorem one_add_thm1EpsilonFloorSafe_pos {X N PMin PMax : ℝ} (hPMin : 0 < PMin) (hPMax : 0 < PMax) :
    0 < 1 + thm1EpsilonFloorSafe X N PMin PMax := by
  rw [thm1EpsilonFloorSafe_def]
  have h1 : (0 : ℝ) < (PMax / PMin) *
      max (Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * PMax) + 1 / 2) + 3) 3 :=
    mul_pos (div_pos hPMax hPMin) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  linarith

/-- Floor-safe closed-form heterogeneous power augmentation factor incorporating
$\bar{r}_{\min}$ and $\lfloor P_{\max} / \bar{r}_{\max} \rfloor N + 1$. -/
noncomputable def thm1EpsilonHet (X N PMin PMax rBarMin rBarMax : ℝ) : ℝ :=
  (PMax / PMin) *
    max (Real.logb Real.goldenRatio
      (Real.sqrt 5 * X / (rBarMin * ((Nat.floor (PMax / rBarMax) : ℝ) * N + 1)) + 1 / 2) + 3) 3 -
    1

theorem thm1EpsilonHet_def (X N PMin PMax rBarMin rBarMax : ℝ) :
    thm1EpsilonHet X N PMin PMax rBarMin rBarMax =
      (PMax / PMin) *
        max (Real.logb Real.goldenRatio
          (Real.sqrt 5 * X / (rBarMin * ((Nat.floor (PMax / rBarMax) : ℝ) * N + 1)) + 1 / 2) +
            3) 3 - 1 := by
  rfl

/-- Positivity of $1 + \text{thm1EpsilonHet}$. -/
theorem one_add_thm1EpsilonHet_pos {X N PMin PMax rBarMin rBarMax : ℝ}
    (hPMin : 0 < PMin) (hPMax : 0 < PMax) :
    0 < 1 + thm1EpsilonHet X N PMin PMax rBarMin rBarMax := by
  rw [thm1EpsilonHet_def]
  have h1 : (0 : ℝ) < (PMax / PMin) *
      max (Real.logb Real.goldenRatio
        (Real.sqrt 5 * X / (rBarMin * ((Nat.floor (PMax / rBarMax) : ℝ) * N + 1)) + 1 / 2) + 3)
        3 :=
    mul_pos (div_pos hPMax hPMin) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  linarith

private theorem floor_stage_binet_bound {R : ℝ} (hR : 0 < R) :
    let n : ℝ := max (Real.logb Real.goldenRatio (Real.sqrt 5 * R + 1 / 2) + 3) 3
    let m : ℕ := Nat.floor n
    3 ≤ m ∧ (m : ℝ) ≤ n ∧ R ≤ (Nat.fib (m - 2) : ℝ) := by
  intro n m
  have hn3 : (3 : ℝ) ≤ n := le_max_right _ _
  have hm3 : 3 ≤ m := (Nat.le_floor_iff (by linarith)).mpr hn3
  have hm_le : (m : ℝ) ≤ n := Nat.floor_le (by linarith)
  have hlt_m : n - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one n
    linarith
  have hlog_lt : Real.logb Real.goldenRatio (Real.sqrt 5 * R + 1 / 2) < ((m - 2 : ℕ) : ℝ) := by
    have hm2_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num
    have hlog_le_n : Real.logb Real.goldenRatio (Real.sqrt 5 * R + 1 / 2) + 3 ≤ n := le_max_left _ _
    linarith
  have hpow : Real.sqrt 5 * R + 1 / 2 < Real.goldenRatio ^ (m - 2) := by
    have hpos : 0 < Real.sqrt 5 * R + 1 / 2 := by positivity
    have h1 := (Real.logb_lt_iff_lt_rpow Real.one_lt_goldenRatio hpos).mp hlog_lt
    rwa [Real.rpow_natCast] at h1
  have hbin := binet_bound (k := m - 2) (by omega)
  have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hR_lt : R < (Nat.fib (m - 2) : ℝ) := by nlinarith
  exact ⟨hm3, hm_le, hR_lt.le⟩

/-- **Theorem 1 (closed-form homogeneous repair)**: for homogeneous peak rates
$\bar{r}_{\min} = \bar{r}_{\max}$ and any offline-feasible instance satisfying `(16)`
($e_i \le X$, $|a_i - a_j| > N$) with positive $X, N, P_{\min}, P_{\max}$, `sLLF` is
`thm1EpsilonFloorSafe X N I.PMin I.PMax`-power feasible with no auxiliary integer stage or
Fibonacci assumptions. -/
theorem thm_power_aug_LLF_homogeneous_closedForm {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) {X N : ℝ} (hX : 0 < X) (hN : 0 < N)
    (hPMin : 0 < I.PMin) (hPMax : 0 < I.PMax) (hrHom : I.rBarMin = I.rBarMax)
    (hDemand : ∀ i, I.e i ≤ X) (hSep : ∀ i j, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|)
    (hε : 0 ≤ 1 + thm1EpsilonFloorSafe X N I.PMin I.PMax :=
      (one_add_thm1EpsilonFloorSafe_pos hPMin hPMax).le) :
    sLLF.IsPowerFeasibleOn I (thm1EpsilonFloorSafe X N I.PMin I.PMax) hε := by
  have hR : 0 < X / (N * I.PMax) := div_pos hX (mul_pos hN hPMax)
  rcases floor_stage_binet_bound hR with ⟨hm3, hm_le_n, hfib⟩
  have hmul_eq : Real.sqrt 5 * (X / (N * I.PMax)) = Real.sqrt 5 * X / (N * I.PMax) := by ring
  have hm_le : ((Nat.floor (max (Real.logb Real.goldenRatio
      (Real.sqrt 5 * (X / (N * I.PMax)) + 1 / 2) + 3) 3) : ℕ) : ℝ) ≤
      (1 + thm1EpsilonFloorSafe X N I.PMin I.PMax) * I.PMin / I.PMax := by
    rw [thm1EpsilonFloorSafe_def, ← hmul_eq]
    have hsimp : (1 + ((I.PMax / I.PMin) *
        max (Real.logb Real.goldenRatio (Real.sqrt 5 * (X / (N * I.PMax)) + 1 / 2) + 3) 3 - 1)) *
        I.PMin / I.PMax =
        max (Real.logb Real.goldenRatio (Real.sqrt 5 * (X / (N * I.PMax)) + 1 / 2) + 3) 3 := by
      field_simp [hPMin.ne', hPMax.ne']; ring
    rw [hsimp]
    exact hm_le_n
  exact thm_power_aug_LLF_of_homogeneous_eps I hI hN hPMax hrHom hDemand hSep hm3 hε hm_le hfib

/-- **Theorem 1 (closed-form general heterogeneous repair)**: for arbitrary heterogeneous peak
rates $\bar{r}_{\min} \le \bar{r}_i \le \bar{r}_{\max}$ and any offline-feasible instance
satisfying `(16)` ($e_i \le X$, $|a_i - a_j| > N$) with positive $X, N, P_{\min}, P_{\max}$,
`sLLF` is `thm1EpsilonHet X N I.PMin I.PMax I.rBarMin I.rBarMax`-power feasible with no auxiliary
integer stage, Fibonacci, or $P_{\max} \ge \bar{r}_{\max}$ assumptions. -/
theorem thm_power_aug_LLF_heterogeneous_closedForm {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) {X N : ℝ} (hX : 0 < X) (hN : 0 < N)
    (hPMin : 0 < I.PMin) (hPMax : 0 < I.PMax)
    (hDemand : ∀ i, I.e i ≤ X) (hSep : ∀ i j, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|)
    (hε : 0 ≤ 1 + thm1EpsilonHet X N I.PMin I.PMax I.rBarMin I.rBarMax :=
      (one_add_thm1EpsilonHet_pos hPMin hPMax).le) :
    sLLF.IsPowerFeasibleOn I (thm1EpsilonHet X N I.PMin I.PMax I.rBarMin I.rBarMax) hε := by
  let denom : ℝ := (Nat.floor (I.PMax / I.rBarMax) : ℝ) * N + 1
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    have hnn : 0 ≤ (Nat.floor (I.PMax / I.rBarMax) : ℝ) * N :=
      mul_nonneg (Nat.cast_nonneg _) hN.le
    linarith
  have hR : 0 < X / (I.rBarMin * denom) := div_pos hX (mul_pos I.rBarMin_pos hdenom_pos)
  rcases floor_stage_binet_bound hR with ⟨hm3, hm_le_n, hfib⟩
  have hmul_eq : Real.sqrt 5 * (X / (I.rBarMin * denom)) =
      Real.sqrt 5 * X / (I.rBarMin * denom) := by ring
  have hm_le : ((Nat.floor (max (Real.logb Real.goldenRatio
      (Real.sqrt 5 * (X / (I.rBarMin * denom)) + 1 / 2) + 3) 3) : ℕ) : ℝ) ≤
      (1 + thm1EpsilonHet X N I.PMin I.PMax I.rBarMin I.rBarMax) * I.PMin / I.PMax := by
    rw [thm1EpsilonHet_def]
    change _ ≤ (1 + ((I.PMax / I.PMin) *
      max (Real.logb Real.goldenRatio (Real.sqrt 5 * X / (I.rBarMin * denom) + 1 / 2) + 3) 3 -
        1)) * I.PMin / I.PMax
    rw [← hmul_eq]
    have hsimp : (1 + ((I.PMax / I.PMin) *
        max (Real.logb Real.goldenRatio (Real.sqrt 5 * (X / (I.rBarMin * denom)) + 1 / 2) + 3) 3 -
          1)) * I.PMin / I.PMax =
        max (Real.logb Real.goldenRatio (Real.sqrt 5 * (X / (I.rBarMin * denom)) + 1 / 2) + 3) 3 :=
      by field_simp [hPMin.ne', hPMax.ne']; ring
    rw [hsimp]
    exact hm_le_n
  have hfib' : X / I.rBarMin ≤
      (Nat.fib (Nat.floor (max (Real.logb Real.goldenRatio
        (Real.sqrt 5 * (X / (I.rBarMin * denom)) + 1 / 2) + 3) 3) - 2) : ℝ) * denom := by
    have hdiv : (X / I.rBarMin) / denom ≤
        (Nat.fib (Nat.floor (max (Real.logb Real.goldenRatio
          (Real.sqrt 5 * (X / (I.rBarMin * denom)) + 1 / 2) + 3) 3) - 2) : ℝ) := by
      rwa [div_div]
    exact (div_le_iff₀ hdenom_pos).mp hdiv
  exact thm_power_aug_LLF_of_het_eps I hI hX hN hPMax hDemand hSep hm3 hε hm_le hfib'

end Theorem1

section Corollary3AndBounds

private theorem log_inv_one_sub_bounds {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤
      Real.log (1 / (1 - x)) ∧
    Real.log (1 / (1 - x)) ≤
      (∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_le] at h
  rw [one_div, Real.log_inv]
  exact ⟨by linarith, by linarith⟩

private theorem log_mul_inv_one_sub_bounds {q r B : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hB : |1 - r / q| ≤ B) (hB_lt : B < 1 / 2) :
    Real.log r + (1 - r / q) - 2 * B ^ 2 ≤ Real.log q ∧
      Real.log q ≤ Real.log r + (1 - r / q) + 2 * B ^ 2 := by
  have hbounds := log_inv_one_sub_bounds (lt_of_le_of_lt hB (by linarith)) 1
  rw [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one, one_div, Real.log_inv,
    show (1 + 1 : ℕ) = 2 from rfl, sq_abs] at hbounds
  have hlog_eq : Real.log q = Real.log r - Real.log (1 - (1 - r / q)) := by
    rw [show 1 - (1 - r / q) = r / q by ring, Real.log_div hr.ne' hq.ne']; ring
  have herr_le : (1 - r / q) ^ 2 / (1 - |1 - r / q|) ≤ 2 * B ^ 2 := by
    have hsq : (1 - r / q) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (1 - r / q)]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    calc (1 - r / q) ^ 2 / (1 - |1 - r / q|)
        ≤ B ^ 2 / (1 - |1 - r / q|) := div_le_div_of_nonneg_right hsq (by linarith)
      _ ≤ B ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg B) (by norm_num) (by linarith)
      _ = 2 * B ^ 2 := by ring
  rw [hlog_eq]; exact ⟨by linarith [hbounds.1, herr_le], by linarith [hbounds.2, herr_le]⟩

private theorem lt_log_of_approx {x c loB : ℝ} (lo r B : ℝ) (hlo : 0 < lo) (hx : lo < x)
    (hr : 0 < r) (hc : c ≤ Real.log r) (hB : |1 - r / lo| ≤ B) (hB_lt : B < 1 / 2)
    (hnum : loB < c + (1 - r / lo) - 2 * B ^ 2) : loB < Real.log x :=
  have h1 := (log_mul_inv_one_sub_bounds hlo hr hB hB_lt).1
  have h2 := sub_le_sub (add_le_add hc (le_refl (1 - r / lo))) (le_refl (2 * B ^ 2))
  lt_trans hnum (lt_of_le_of_lt (le_trans h2 h1) (Real.log_lt_log hlo hx))

private theorem log_lt_of_approx {x c hiB : ℝ} (hi r B : ℝ) (hx0 : 0 < x) (hx : x < hi)
    (hr : 0 < r) (hc : Real.log r ≤ c) (hB : |1 - r / hi| ≤ B) (hB_lt : B < 1 / 2)
    (hnum : c + (1 - r / hi) + 2 * B ^ 2 < hiB) : Real.log x < hiB :=
  have h1 := (log_mul_inv_one_sub_bounds (lt_trans hx0 hx) hr hB hB_lt).2
  have h2 := add_le_add (add_le_add hc (le_refl (1 - r / hi))) (le_refl (2 * B ^ 2))
  lt_of_lt_of_le (Real.log_lt_log hx0 hx) (le_trans (le_trans h1 h2) hnum.le)

/-- Numerical bracket for the Corollary 3 constant:
$3.091639882 < \log_\varphi(\sqrt{5} + 1/2) + 1 < 3.091639883$. -/
theorem corollary_power_aug_bound :
    3.091639882 < Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1 ∧
      Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1 < 3.091639883 := by
  let sLo : ℝ := 2236067977499 / 10 ^ 12
  let sHi : ℝ := 2236067977500 / 10 ^ 12
  have hsLo_lt : sLo < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ sLo)]
    exact Real.sqrt_lt_sqrt (by positivity) (by dsimp [sLo]; norm_num)
  have hsHi_gt : Real.sqrt 5 < sHi := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ sHi)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by dsimp [sHi]; norm_num)
  have hphi2 : Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
    rw [Real.goldenRatio_sq, Real.goldenRatio]; ring
  have hy_pos : 0 < (5 * Real.sqrt 5 - 7) / 4 := by
    have : (2 : ℝ) < sLo := by dsimp [sLo]; norm_num
    linarith
  have hprod_eq : Real.sqrt 5 + 1 / 2 = Real.goldenRatio ^ 2 * ((5 * Real.sqrt 5 - 7) / 4) := by
    rw [hphi2]; have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (-5 / 8 : ℝ) * hsq5
  have hlog_phi_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog_rewrite : Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1 =
      3 + Real.log ((5 * Real.sqrt 5 - 7) / 4) / Real.log Real.goldenRatio := by
    rw [← Real.log_div_log, hprod_eq, Real.log_mul (pow_ne_zero 2 Real.goldenRatio_pos.ne')
      hy_pos.ne', Real.log_pow]
    field_simp [hlog_phi_pos.ne']; ring
  have h9 := log_inv_one_sub_bounds (x := (1 : ℝ) / 9) (by norm_num) 13
  have h101 := log_inv_one_sub_bounds (x := (1 : ℝ) / 101) (by norm_num) 6
  have h7720 := log_inv_one_sub_bounds (x := (1 : ℝ) / 7720) (by norm_num) 2
  have h24 := log_inv_one_sub_bounds (x := (1 : ℝ) / 24) (by norm_num) 9
  have h651 := log_inv_one_sub_bounds (x := (1 : ℝ) / 651) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at h9 h101 h7720 h24 h651
  let rPhi : ℝ := (9 / 8) ^ 4 * (101 / 100) * (7720 / 7719)
  have hrPhi_log : Real.log rPhi =
      4 * Real.log (9 / 8) + Real.log (101 / 100) + Real.log (7720 / 7719) := by
    dsimp [rPhi]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  let rY : ℝ := (24 / 23) * (651 / 650)
  have hrY_log : Real.log rY = Real.log (24 / 23) + Real.log (651 / 650) := by
    dsimp [rY]; rw [Real.log_mul (by norm_num) (by norm_num)]
  have hrPhi_lo : (4812120155445 : ℝ) / 10 ^ 13 ≤ Real.log rPhi := by
    rw [hrPhi_log]
    exact le_trans (by norm_num)
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h9.1 (by norm_num)) h101.1) h7720.1)
  have hrPhi_hi : Real.log rPhi ≤ (4812120155494 : ℝ) / 10 ^ 13 := by
    rw [hrPhi_log]
    exact le_trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h9.2 (by norm_num)) h101.2) h7720.2)
      (by norm_num)
  have hrY_lo : (4409689373765 : ℝ) / 10 ^ 14 ≤ Real.log rY := by
    rw [hrY_log]; exact le_trans (by norm_num) (add_le_add h24.1 h651.1)
  have hrY_hi : Real.log rY ≤ (4409689373771 : ℝ) / 10 ^ 14 := by
    rw [hrY_log]; exact le_trans (add_le_add h24.2 h651.2) (by norm_num)
  let phiLo : ℝ := (1 + sLo) / 2; let phiHi : ℝ := (1 + sHi) / 2
  let yLo : ℝ := (5 * sLo - 7) / 4; let yHi : ℝ := (5 * sHi - 7) / 4
  have hlogPhi_lo : 0.481211825054 < Real.log Real.goldenRatio :=
    lt_log_of_approx phiLo rPhi (1 / 10 ^ 6) (by dsimp [phiLo, sLo]; norm_num)
      (by dsimp [phiLo]; rw [Real.goldenRatio]; nlinarith)
      (by dsimp [rPhi]; norm_num) hrPhi_lo
      (by dsimp [rPhi, phiLo, sLo]; norm_num) (by norm_num)
      (by dsimp [rPhi, phiLo, sLo]; norm_num)
  have hlogPhi_hi : Real.log Real.goldenRatio < 0.481211825064 :=
    log_lt_of_approx phiHi rPhi (1 / 10 ^ 6) Real.goldenRatio_pos
      (by dsimp [phiHi]; rw [Real.goldenRatio]; nlinarith)
      (by dsimp [rPhi]; norm_num) hrPhi_hi
      (by dsimp [rPhi, phiHi, sHi]; norm_num) (by norm_num)
      (by dsimp [rPhi, phiHi, sHi]; norm_num)
  have hlogY_lo : 0.044098194900 < Real.log ((5 * Real.sqrt 5 - 7) / 4) :=
    lt_log_of_approx yLo rY (2 / 10 ^ 6) (by dsimp [yLo, sLo]; norm_num)
      (by dsimp [yLo]; nlinarith) (by dsimp [rY]; norm_num) hrY_lo
      (by dsimp [rY, yLo, sLo]; norm_num) (by norm_num)
      (by dsimp [rY, yLo, sLo]; norm_num)
  have hlogY_hi : Real.log ((5 * Real.sqrt 5 - 7) / 4) < 0.044098194920 :=
    log_lt_of_approx yHi rY (2 / 10 ^ 6) hy_pos (by dsimp [yHi]; nlinarith)
      (by dsimp [rY]; norm_num) hrY_hi
      (by dsimp [rY, yHi, sHi]; norm_num) (by norm_num)
      (by dsimp [rY, yHi, sHi]; norm_num)
  rw [hlog_rewrite]
  constructor
  · have hdiv : (0.044098194900 : ℝ) / 0.481211825064 <
        Real.log ((5 * Real.sqrt 5 - 7) / 4) / Real.log Real.goldenRatio := by
      rw [div_lt_div_iff₀ (by norm_num) hlog_phi_pos]; nlinarith only [hlogY_lo, hlogPhi_hi]
    linarith only [hdiv, (by norm_num : (3.091639882 : ℝ) < 3 + 0.044098194900 / 0.481211825064)]
  · have hdiv : Real.log ((5 * Real.sqrt 5 - 7) / 4) / Real.log Real.goldenRatio <
        (0.044098194920 : ℝ) / 0.481211825054 := by
      rw [div_lt_div_iff₀ hlog_phi_pos (by norm_num)]; nlinarith only [hlogY_hi, hlogPhi_lo]
    linarith only [hdiv, (by norm_num : (3 : ℝ) + 0.044098194920 / 0.481211825054 < 3.091639883)]

/-- **Corollary 3** (`corollary:power_aug_LLF`): for a constant power limit $P(t) = P$,
homogeneous peak rates $\bar{r}_{\min} = \bar{r}_{\max}$, $e_i \le X$, $|a_i - a_j| > N$, and
$X / P \le N \le 2 X / P$, `sLLF` is $\epsilon$-power feasible with
$\epsilon \le \log_\varphi(\sqrt{5} + 1/2) + 1 < 3.091639883$. -/
theorem corollary_power_aug_LLF {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) {P X N : ℝ}
    (hPMin : I.PMin = P) (hPMax : I.PMax = P) (hP : 0 < P) (hX : 0 < X)
    (hN_lo : X / P ≤ N) (hN_hi : N ≤ 2 * X / P) (hrHom : I.rBarMin = I.rBarMax)
    (hDemand : ∀ i, I.e i ≤ X) (hSep : ∀ i j, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|)
    (hε : 0 ≤ 1 + thm1Epsilon X N P P :=
      (one_add_thm1Epsilon_pos hX (lt_of_lt_of_le (div_pos hX hP) hN_lo) hP hP).le) :
    sLLF.IsPowerFeasibleOn I (thm1Epsilon X N P P) hε ∧
      thm1Epsilon X N P P ≤ Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1 ∧
      thm1Epsilon X N P P < 3.091639883 := by
  have hN : 0 < N := lt_of_lt_of_le (div_pos hX hP) hN_lo
  have hNP_pos : 0 < N * P := mul_pos hN hP
  have hratio_lo : 1 / 2 ≤ X / (N * P) := by
    rw [le_div_iff₀ hNP_pos]; linarith [(le_div_iff₀ hP).mp hN_hi]
  have hratio_hi : X / (N * P) ≤ 1 := by
    rw [div_le_one hNP_pos]; exact (div_le_iff₀ hP).mp hN_lo
  have harg_ge_phi : Real.goldenRatio ≤ Real.sqrt 5 * X / (N * P) + 1 / 2 := by
    have h1 : Real.goldenRatio = Real.sqrt 5 * (1 / 2) + 1 / 2 := by rw [Real.goldenRatio]; ring
    linarith [mul_le_mul_of_nonneg_left hratio_lo (Real.sqrt_nonneg 5),
      show Real.sqrt 5 * X / (N * P) = Real.sqrt 5 * (X / (N * P)) by ring]
  have hlog_ge_1 : 1 ≤ Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * P) + 1 / 2) := by
    rw [Real.le_logb_iff_rpow_le Real.one_lt_goldenRatio (by positivity), Real.rpow_one]
    exact harg_ge_phi
  have hm_le : ((3 : ℕ) : ℝ) ≤ (1 + thm1Epsilon X N I.PMin I.PMax) * I.PMin / I.PMax := by
    rw [hPMin, hPMax, thm1Epsilon_def, div_self hP.ne', one_mul]
    have h1 : (1 + (Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * P) + 1 / 2) + 2 - 1)) *
        P / P = Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * P) + 1 / 2) + 2 := by
      field_simp [hP.ne']; ring
    rw [h1]; norm_num; linarith
  have hfib : X / (N * I.PMax) ≤ (Nat.fib (3 - 2) : ℝ) := by
    rw [hPMax]; simpa [Nat.fib_one] using hratio_hi
  have hfeas : sLLF.IsPowerFeasibleOn I (thm1Epsilon X N P P) hε := by
    simpa only [hPMin, hPMax] using
      thm_power_aug_LLF_of_homogeneous I hI hX hN (hPMin ▸ hP) (hPMax ▸ hP) hrHom hDemand hSep
        (m := 3) le_rfl hm_le hfib
  have hlog_le : Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * P) + 1 / 2) ≤
      Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) := by
    refine Real.logb_le_logb_of_le (b := Real.goldenRatio) Real.one_lt_goldenRatio
      (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_left hratio_hi (Real.sqrt_nonneg 5),
      show Real.sqrt 5 * X / (N * P) = Real.sqrt 5 * (X / (N * P)) by ring]
  have heps_le : thm1Epsilon X N P P ≤ Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1 := by
    rw [thm1Epsilon_def, div_self hP.ne', one_mul]; linarith
  exact ⟨hfeas, heps_le, lt_of_le_of_lt heps_le corollary_power_aug_bound.2⟩

/-- Tight Corollary 3 specialization at $N = X / P$, where
$\epsilon = \log_\varphi(\sqrt{5} + 1/2) + 1 < 3.091639883$ and $m = 4$. -/
theorem corollary_power_aug_LLF_tight {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) {P X : ℝ}
    (hPMin : I.PMin = P) (hPMax : I.PMax = P) (hP : 0 < P) (hX : 0 < X)
    (hrHom : I.rBarMin = I.rBarMax) (hDemand : ∀ i, I.e i ≤ X)
    (hSep : ∀ i j, i ≠ j → X / P < |(I.a i : ℝ) - (I.a j : ℝ)|)
    (hε : 0 ≤ 1 + thm1Epsilon X (X / P) P P :=
      (one_add_thm1Epsilon_pos hX (div_pos hX hP) hP hP).le) :
    sLLF.IsPowerFeasibleOn I (thm1Epsilon X (X / P) P P) hε ∧
      thm1Epsilon X (X / P) P P = Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1 ∧
      thm1Epsilon X (X / P) P P < 3.091639883 := by
  have hN : 0 < X / P := div_pos hX hP
  have hdiv_eq : X / ((X / P) * P) = 1 := by field_simp [hP.ne', hX.ne']
  have heps_eq : thm1Epsilon X (X / P) P P =
      Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1 := by
    rw [thm1Epsilon_def, div_self hP.ne', one_mul,
      show Real.sqrt 5 * X / (X / P * P) = Real.sqrt 5 by field_simp [hP.ne', hX.ne']]; ring
  have hm_le : ((4 : ℕ) : ℝ) ≤
      (1 + thm1Epsilon X (X / P) I.PMin I.PMax) * I.PMin / I.PMax := by
    rw [hPMin, hPMax, heps_eq,
      show (1 + (Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1)) * P / P =
        Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 2 by field_simp [hP.ne']; ring]
    norm_num; linarith [corollary_power_aug_bound.1]
  have hfib : X / ((X / P) * I.PMax) ≤ (Nat.fib (4 - 2) : ℝ) := by
    rw [hPMax, hdiv_eq]; norm_num [Nat.fib_two]
  have hfeas : sLLF.IsPowerFeasibleOn I (thm1Epsilon X (X / P) P P) hε := by
    simpa only [hPMin, hPMax] using
      thm_power_aug_LLF_of_homogeneous I hI hX hN (hPMin ▸ hP) (hPMax ▸ hP) hrHom hDemand hSep
        (m := 4) (by decide) hm_le hfib
  exact ⟨hfeas, heps_eq, heps_eq ▸ corollary_power_aug_bound.2⟩

/-- Constant-augmentation form of **Corollary 3** (`corollary:power_aug_LLF`): for a constant
power limit $P(t) = P$, homogeneous peak rates $\bar{r}_{\min} = \bar{r}_{\max}$, $e_i \le X$,
$|a_i - a_j| > N$, and **any** $N \ge X / P$ (with no upper bound on $N$), the Corollary 3
ratio satisfies $\epsilon = \text{thm1Epsilon } X\, N\, P\, P \le \log_\varphi(\sqrt{5} + 1/2) + 1
< 3.091639883$ and `sLLF` is $(\log_\varphi(\sqrt{5} + 1/2) + 1)$-power feasible on `I`. -/
theorem corollary_power_aug_LLF_const {V : Type*} [Fintype V] (I : Instance V)
    (hI : I.IsOfflineFeasible) {P X N : ℝ}
    (hPMin : I.PMin = P) (hPMax : I.PMax = P) (hP : 0 < P) (hX : 0 < X)
    (hN_lo : X / P ≤ N) (hrHom : I.rBarMin = I.rBarMax)
    (hDemand : ∀ i, I.e i ≤ X) (hSep : ∀ i j, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|)
    (hε : 0 ≤ 1 + (Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1) := by
      linarith [corollary_power_aug_bound.1]) :
    sLLF.IsPowerFeasibleOn I (Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1) hε ∧
      thm1Epsilon X N P P ≤ Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1 ∧
      thm1Epsilon X N P P < 3.091639883 := by
  have hN : 0 < N := lt_of_lt_of_le (div_pos hX hP) hN_lo
  have hSep' : ∀ i j, i ≠ j → X / P < |(I.a i : ℝ) - (I.a j : ℝ)| :=
    fun i j hij ↦ lt_of_le_of_lt hN_lo (hSep i j hij)
  have hTight :=
    corollary_power_aug_LLF_tight I hI hPMin hPMax hP hX hrHom hDemand hSep'
  have hcongr : ∀ {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ 1 + ε₁) (h₂ : 0 ≤ 1 + ε₂),
      ε₁ = ε₂ → sLLF.IsPowerFeasibleOn I ε₁ h₁ → sLLF.IsPowerFeasibleOn I ε₂ h₂ := by
    rintro ε₁ _ h₁ h₂ rfl h; exact h
  have hfeas : sLLF.IsPowerFeasibleOn I (Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1) hε :=
    hcongr _ hε hTight.2.1 hTight.1
  have hratio_hi : X / (N * P) ≤ 1 := by
    rw [div_le_one (mul_pos hN hP)]; exact (div_le_iff₀ hP).mp hN_lo
  have hlog_le : Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * P) + 1 / 2) ≤
      Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) := by
    refine Real.logb_le_logb_of_le (b := Real.goldenRatio) Real.one_lt_goldenRatio
      (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_left hratio_hi (Real.sqrt_nonneg 5),
      show Real.sqrt 5 * X / (N * P) = Real.sqrt 5 * (X / (N * P)) by ring]
  have heps_le : thm1Epsilon X N P P ≤ Real.logb Real.goldenRatio (Real.sqrt 5 + 1 / 2) + 1 := by
    rw [thm1Epsilon_def, div_self hP.ne', one_mul]; linarith
  exact ⟨hfeas, heps_le, lt_of_le_of_lt heps_le corollary_power_aug_bound.2⟩

end Corollary3AndBounds

section NonVacuity

/-- Concrete 2-EV heterogeneous witness instance for Theorem 1 with $T = 4$, $a = (0, 2)$,
$d = (2, 4)$, $e = (3/2, 3/2)$, $\bar{r} = (1, 3/2)$, and $P = (2, 2, 3, 3, 3)$. -/
noncomputable def thm1WitnessInstance : Instance (Fin 2) where
  T := 4; a := ![0, 2]; d := ![2, 4]; e := ![3 / 2, 3 / 2]; rBar := ![1, 3 / 2]
  P t := if t < 2 then 2 else 3
  rBarMin := 1; rBarMax := 3 / 2; PMin := 2; PMax := 3
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le t := by split_ifs <;> norm_num
  le_PMax t := by split_ifs <;> norm_num

@[simp] theorem thm1WitnessInstance_T : thm1WitnessInstance.T = 4 := by rfl
@[simp] theorem thm1WitnessInstance_a (i : Fin 2) :
    thm1WitnessInstance.a i = if i.1 = 0 then 0 else 2 := by fin_cases i <;> rfl
@[simp] theorem thm1WitnessInstance_d (i : Fin 2) :
    thm1WitnessInstance.d i = if i.1 = 0 then 2 else 4 := by fin_cases i <;> rfl
@[simp] theorem thm1WitnessInstance_e (i : Fin 2) :
    thm1WitnessInstance.e i = 3 / 2 := by fin_cases i <;> rfl
@[simp] theorem thm1WitnessInstance_rBar (i : Fin 2) :
    thm1WitnessInstance.rBar i = if i.1 = 0 then 1 else 3 / 2 := by fin_cases i <;> rfl
@[simp] theorem thm1WitnessInstance_P (t : ℕ) :
    thm1WitnessInstance.P t = if t < 2 then 2 else 3 := by rfl
@[simp] theorem thm1WitnessInstance_rBarMin : thm1WitnessInstance.rBarMin = 1 := by rfl
@[simp] theorem thm1WitnessInstance_rBarMax : thm1WitnessInstance.rBarMax = 3 / 2 := by rfl
@[simp] theorem thm1WitnessInstance_PMin : thm1WitnessInstance.PMin = 2 := by rfl
@[simp] theorem thm1WitnessInstance_PMax : thm1WitnessInstance.PMax = 3 := by rfl

private theorem fin2_Iic4_sum (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Iic 4, f t = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h : Finset.Iic 4 = {0, 1, 2, 3, 4} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Non-vacuity witness for Theorem 1: `thm1WitnessInstance` satisfies all hypotheses of
`thm_power_aug_LLF` jointly with $X = 3/2$, $N = 1$, $m = 3$, strict heterogeneities
$\bar{r}_{\min} < \bar{r}_{\max} < P_{\max}$ and $P_{\min} < P_{\max}$, and `sLLF` power
feasibility. -/
theorem thm1_nonvacuous_witness :
    let I := thm1WitnessInstance
    let ε := thm1Epsilon (3 / 2) 1 I.PMin I.PMax
    I.IsOfflineFeasible ∧ I.rBarMin < I.rBarMax ∧ I.rBarMax < I.PMax ∧
      I.PMin < I.PMax ∧ (3 : ℝ) ≤ (1 + ε) * I.PMin / I.PMax ∧
      (3 / 2 : ℝ) / (1 * I.rBarMin) ≤
        (Nat.fib (3 - 2) : ℝ) * (Nat.floor (I.PMax / I.rBarMax) : ℝ) ∧
      sLLF.IsPowerFeasibleOn I ε (one_add_thm1Epsilon_pos (by norm_num) (by norm_num)
        (by simp [I]) (by simp [I])).le := by
  intro I ε
  have hFeas : I.IsOfflineFeasible := by
    let r : Fin 2 → ℕ → ℝ := fun i t ↦ match i with
      | ⟨0, _⟩ => if t = 0 then 1 else if t = 1 then 1 / 2 else 0
      | ⟨1, _⟩ => if t = 2 then 3 / 2 else 0
    rw [Instance.isOfflineFeasible_iff]
    refine ⟨r, Instance.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Instance.rateConstrained_iff]
      refine ⟨fun i t hai hdi ↦ ?_, fun i t hna ↦ ?_⟩
      · fin_cases i <;> simp [I] at hai hdi ⊢ <;> dsimp [r] <;> split_ifs <;> norm_num
      · fin_cases i <;> simp [I] at hna <;> dsimp [r] <;> split_ifs <;> first | rfl | omega
    · rw [Instance.powerConstrained_iff]
      intro t ht; rw [Instance.mem_timeHorizon_iff] at ht
      simp only [I, thm1WitnessInstance_T, thm1WitnessInstance_P] at ht ⊢
      rw [Fin.sum_univ_two]; dsimp [r]; interval_cases t <;> norm_num
    · rw [Instance.energyConstrained_iff]; intro i
      rw [Instance.timeHorizon_def]; simp only [I, thm1WitnessInstance_T, thm1WitnessInstance_e]
      rw [fin2_Iic4_sum]; fin_cases i <;> dsimp [r] <;> norm_num
  have hm_le : ((3 : ℕ) : ℝ) ≤ (1 + ε) * I.PMin / I.PMax := by
    have harg : Real.sqrt 5 * (3 / 2) / (1 * 3) + 1 / 2 = Real.goldenRatio := by
      rw [Real.goldenRatio]; ring
    dsimp [ε]
    rw [thm1Epsilon_def, thm1WitnessInstance_PMin, thm1WitnessInstance_PMax, harg,
      Real.logb_self_eq_one Real.one_lt_goldenRatio]
    norm_num
  have hfib : (3 / 2 : ℝ) / (1 * I.rBarMin) ≤
      (Nat.fib (3 - 2) : ℝ) * (Nat.floor (I.PMax / I.rBarMax) : ℝ) := by
    simp only [I, thm1WitnessInstance_rBarMin, thm1WitnessInstance_rBarMax,
      thm1WitnessInstance_PMax]
    norm_num [Nat.fib_one]
  have hSep : ∀ i j, i ≠ j → (1 : ℝ) < |(I.a i : ℝ) - (I.a j : ℝ)| := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [I]
  exact ⟨hFeas, by simp [I]; norm_num, by simp [I], by simp [I]; norm_num, hm_le, hfib,
    thm_power_aug_LLF I hFeas (by norm_num) (by norm_num) (by simp [I]) (by simp [I])
      (fun i ↦ by simp [I]) hSep (m := 3) le_rfl hm_le hfib⟩

/-- Concrete 2-EV homogeneous constant-power witness instance for Corollary 3 with $T = 4$,
$a = (0, 2)$, $d = (2, 4)$, $e = (2, 2)$, $\bar{r} = (1, 1)$, and $P(t) = 2$. -/
noncomputable def corollary3WitnessInstance : Instance (Fin 2) where
  T := 4; a := ![0, 2]; d := ![2, 4]; e := ![2, 2]; rBar := ![1, 1]; P := fun _ ↦ 2
  rBarMin := 1; rBarMax := 1; PMin := 2; PMax := 2
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le _ := by norm_num
  le_PMax _ := by norm_num

@[simp] theorem corollary3WitnessInstance_T : corollary3WitnessInstance.T = 4 := by rfl
@[simp] theorem corollary3WitnessInstance_a (i : Fin 2) :
    corollary3WitnessInstance.a i = if i.1 = 0 then 0 else 2 := by fin_cases i <;> rfl
@[simp] theorem corollary3WitnessInstance_d (i : Fin 2) :
    corollary3WitnessInstance.d i = if i.1 = 0 then 2 else 4 := by fin_cases i <;> rfl
@[simp] theorem corollary3WitnessInstance_e (i : Fin 2) :
    corollary3WitnessInstance.e i = 2 := by fin_cases i <;> rfl
@[simp] theorem corollary3WitnessInstance_rBar (i : Fin 2) :
    corollary3WitnessInstance.rBar i = 1 := by fin_cases i <;> rfl
@[simp] theorem corollary3WitnessInstance_P (t : ℕ) :
    corollary3WitnessInstance.P t = 2 := by rfl
@[simp] theorem corollary3WitnessInstance_rBarMin :
    corollary3WitnessInstance.rBarMin = 1 := by rfl
@[simp] theorem corollary3WitnessInstance_rBarMax :
    corollary3WitnessInstance.rBarMax = 1 := by rfl
@[simp] theorem corollary3WitnessInstance_PMin : corollary3WitnessInstance.PMin = 2 := by rfl
@[simp] theorem corollary3WitnessInstance_PMax : corollary3WitnessInstance.PMax = 2 := by rfl

/-- Non-vacuity witness for Corollary 3: `corollary3WitnessInstance` satisfies all hypotheses of
`corollary_power_aug_LLF` jointly with $P = 2$, $X = 2$, $N = 1$, yielding `sLLF` power
feasibility and $\epsilon < 3.091639883$. -/
theorem corollary3_nonvacuous_witness :
    let I := corollary3WitnessInstance
    let ε := thm1Epsilon 2 1 2 2
    I.IsOfflineFeasible ∧ (∀ t, I.P t = 2) ∧ I.rBarMin = I.rBarMax ∧
      sLLF.IsPowerFeasibleOn I ε (one_add_thm1Epsilon_pos (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).le ∧
      ε < 3.091639883 := by
  intro I ε
  have hFeas : I.IsOfflineFeasible := by
    let r : Fin 2 → ℕ → ℝ := fun i t ↦ match i with
      | ⟨0, _⟩ => if t = 0 ∨ t = 1 then 1 else 0
      | ⟨1, _⟩ => if t = 2 ∨ t = 3 then 1 else 0
    rw [Instance.isOfflineFeasible_iff]
    refine ⟨r, Instance.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Instance.rateConstrained_iff]
      refine ⟨fun i t hai hdi ↦ ?_, fun i t hna ↦ ?_⟩
      · fin_cases i <;> simp [I] at hai hdi ⊢ <;> dsimp [r] <;> split_ifs <;> norm_num
      · fin_cases i <;> simp [I] at hna <;> dsimp [r] <;> split_ifs <;> first | rfl | omega
    · rw [Instance.powerConstrained_iff]
      intro t ht; rw [Instance.mem_timeHorizon_iff] at ht
      simp only [I, corollary3WitnessInstance_T, corollary3WitnessInstance_P] at ht ⊢
      rw [Fin.sum_univ_two]; dsimp [r]; interval_cases t <;> norm_num
    · rw [Instance.energyConstrained_iff]; intro i
      rw [Instance.timeHorizon_def]
      simp only [I, corollary3WitnessInstance_T, corollary3WitnessInstance_e]
      rw [fin2_Iic4_sum]; fin_cases i <;> dsimp [r] <;> norm_num
  have hConst : ∀ t, I.P t = 2 := fun _ ↦ rfl
  have hDemand : ∀ i, I.e i ≤ 2 := fun i ↦ by simp [I]
  have hSep : ∀ i j, i ≠ j → (1 : ℝ) < |(I.a i : ℝ) - (I.a j : ℝ)| := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [I]
  have hcor := corollary_power_aug_LLF I hFeas (P := 2) (X := 2) (N := 1)
    rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl hDemand hSep
  exact ⟨hFeas, hConst, rfl, hcor.1, hcor.2.2⟩

end NonVacuity

end Papers.arxiv_2102_08610
