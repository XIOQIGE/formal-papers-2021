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

public import «Papers».arxiv_2102_08610.Infeasibility
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Augmentation Thresholds, Lemma 3, and Fibonacci Bounds (Appendix B)

This module formalizes the power augmentation parameter $\epsilon$, the Binet inequality, the
active-capacity threshold times $t_k$, Appendix B Lemma 3 (`lemma:TandD`), the initial-interval
deficit bound $|\hat{T}_2| < X / \bar{r}_{\min}$, the Fibonacci suffix-interval inequalities, and
the arrival-spacing lower bound under standard Lean axioms, following Section III-A-1 and Appendix B
of Niangjun Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen, and Steven H. Low, *Smoothed
Least-Laxity-First Algorithm for EV Charging* (`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».thm1Epsilon`,
  `Papers.«arxiv-2102.08610».one_add_thm1Epsilon_pos`: Theorem 1 power augmentation factor
  $\epsilon$ and positivity of $1 + \epsilon$.
* `Papers.«arxiv-2102.08610».binet_bound`: Binet upper bound $\varphi^k < \sqrt{5} f_k + 1/2$.
* `Papers.«arxiv-2102.08610».thm1CapSum`,
  `Papers.«arxiv-2102.08610».thm1ThresholdTime`,
  `Papers.«arxiv-2102.08610».thm1IntervalT`,
  `Papers.«arxiv-2102.08610».thm1IntervalHatT`: active capacity sum, threshold times $t_k$, and
  partition intervals $T_i = [t_{i-1}, t_i)$ and $\hat{T}_i = [t_i, t_-)$.
* `Papers.«arxiv-2102.08610».lemma_TandD`: Appendix B Lemma 3 (`lemma:TandD`), energy deficit and
  interval length comparison $|T_i| > |\hat{T}_{i+1}|$.
* `Papers.«arxiv-2102.08610».not_infeasible_of_PMax_le_rBarMin`,
  `Papers.«arxiv-2102.08610».hatT_two_lt_X_div_rBarMin`,
  `Papers.«arxiv-2102.08610».fib_mul_hatT_le_hatT_two`,
  `Papers.«arxiv-2102.08610».fib_mul_hatT_lt_hatT_two`,
  `Papers.«arxiv-2102.08610».card_arrivals_lower_bound`: Appendix B Fibonacci recursion,
  $|\hat{T}_2| < X / \bar{r}_{\min}$, and arrival-spacing bounds used by `thm_power_aug_LLF`.

## Source correspondence

* `\label{thm:power_aug_LLF}` (parameter $\epsilon$): `thm1Epsilon`,
  `one_add_thm1Epsilon_pos`.
* `\label{eq:t_i_define}`: `thm1CapSum`, `thm1ThresholdTime`, `thm1IntervalT`,
  `thm1IntervalHatT`, `thm1ThresholdTime_lt`, `thm1ThresholdTime_spec`, `thm1ThresholdTime_mono`.
* `\label{lemma:TandD}`, `\label{eq:delta_5}`, `\label{eq:TandD}`, `\label{eq:delta_1}`,
  `\label{eq:delta_2}`: `lemma_TandD`.
* `\label{eq:D_bound1}`, `\label{eq:Dbound_2}`, `\label{eq:XN_ineq}`:
  `hatT_two_lt_X_div_rBarMin`, `fib_mul_hatT_le_hatT_two`, `fib_mul_hatT_lt_hatT_two`,
  `card_arrivals_lower_bound`.

## Formalization notes

* In Appendix B (`\label{eq:n_def}`–`\label{eq:XN_ineq}`), the Fibonacci bound
  $|\hat{T}_2| > f_{m-2} |\hat{T}_{m-1}|$ is an equality for $m = 3$ and holds strictly for
  $m \ge 4$ (`fib_mul_hatT_le_hatT_two` vs `fib_mul_hatT_lt_hatT_two`); for heterogeneous
  $\bar{r}_{\min} < \bar{r}_{\max}$, `\label{eq:D_bound1_2}` can also fail without an extra
  integer-count separation assumption (formalized in `PowerAugmentationTheorems.lean`,
  `Errata.lean`, and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2102_08610

section EpsilonAndBinet

/-- Power augmentation factor
$\epsilon = \frac{P_{\max}}{P_{\min}}(\log_\varphi(\frac{\sqrt{5} X}{N P_{\max}} + \frac{1}{2}) +
2) - 1$ from Theorem 1. -/
noncomputable def thm1Epsilon (X N PMin PMax : ℝ) : ℝ :=
  (PMax / PMin) * (Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * PMax) + 1 / 2) + 2) - 1

theorem thm1Epsilon_def (X N PMin PMax : ℝ) :
    thm1Epsilon X N PMin PMax =
      (PMax / PMin) *
        (Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * PMax) + 1 / 2) + 2) - 1 := by
  rfl

private theorem goldenRatio_pow_neg_two_lt_half : Real.goldenRatio ^ (-2 : ℝ) < 1 / 2 := by
  have hsq5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi2 : Real.goldenRatio ^ (2 : ℝ) = (3 + Real.sqrt 5) / 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.goldenRatio_sq,
      Real.goldenRatio]
    ring
  rw [Real.rpow_neg Real.goldenRatio_pos.le, hphi2, inv_div]
  exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)

/-- For positive parameters `X`, `N`, `PMin`, and `PMax`, `0 < 1 + thm1Epsilon X N PMin PMax`. -/
theorem one_add_thm1Epsilon_pos {X N PMin PMax : ℝ} (hX : 0 < X) (hN : 0 < N)
    (hPMin : 0 < PMin) (hPMax : 0 < PMax) :
    0 < 1 + thm1Epsilon X N PMin PMax := by
  rw [thm1Epsilon_def]
  have harg : Real.goldenRatio ^ (-2 : ℝ) < Real.sqrt 5 * X / (N * PMax) + 1 / 2 := by
    have hpos_term : 0 < Real.sqrt 5 * X / (N * PMax) := by positivity
    linarith [goldenRatio_pow_neg_two_lt_half]
  have hlog : -2 < Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * PMax) + 1 / 2) := by
    have hpos_arg : 0 < Real.sqrt 5 * X / (N * PMax) + 1 / 2 := by positivity
    exact (Real.lt_logb_iff_rpow_lt Real.one_lt_goldenRatio hpos_arg).mpr harg
  have hfac : 0 < PMax / PMin := div_pos hPMax hPMin
  have hsum : 0 < Real.logb Real.goldenRatio (Real.sqrt 5 * X / (N * PMax) + 1 / 2) + 2 := by
    linarith
  linarith [mul_pos hfac hsum]

/-- Binet upper bound: for every `1 ≤ k`, $\varphi^k < \sqrt{5}\, f_k + 1/2$. -/
theorem binet_bound {k : ℕ} (hk : 1 ≤ k) :
    Real.goldenRatio ^ k < Real.sqrt 5 * (Nat.fib k : ℝ) + 1 / 2 := by
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hbinet : Real.sqrt 5 * (Nat.fib k : ℝ) = Real.goldenRatio ^ k - Real.goldenConj ^ k := by
    rw [Real.coe_fib_eq]
    field_simp [hsqrt5_pos.ne']
  have hconj : Real.goldenConj ^ k < 1 / 2 := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [pow_one]
      linarith [Real.goldenConj_neg]
    · have hsq5 : (2 : ℝ) < Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsq : Real.goldenConj ^ 2 < 1 / 2 := by
        rw [Real.goldenConj_sq, Real.goldenConj]
        linarith
      have habs_le : |Real.goldenConj| ≤ 1 := by
        rw [abs_le]
        exact ⟨Real.neg_one_lt_goldenConj.le, le_trans Real.goldenConj_neg.le zero_le_one⟩
      have hpow_le : |Real.goldenConj| ^ k ≤ |Real.goldenConj| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg _) habs_le hk2
      have hfinal : Real.goldenConj ^ k ≤ Real.goldenConj ^ 2 := by
        calc
          Real.goldenConj ^ k ≤ |Real.goldenConj ^ k| := le_abs_self _
          _ = |Real.goldenConj| ^ k := abs_pow _ _
          _ ≤ |Real.goldenConj| ^ 2 := hpow_le
          _ = Real.goldenConj ^ 2 := sq_abs _
      linarith
  linarith

end EpsilonAndBinet

section ThresholdTimes

/-- Active capacity sum $\sum_{j \in V_\tau} \min(\bar{r}_j, e_j(\tau))$ along `sLLF.run J`. -/
noncomputable def thm1CapSum {W : Type*} [Fintype W] (J : Instance W) (τ : ℕ) : ℝ :=
  ∑ j ∈ J.activeEVs τ, min (J.rBar j) (J.remEnergy (sLLF.run J) j τ)

theorem thm1CapSum_def {W : Type*} [Fintype W] (J : Instance W) (τ : ℕ) :
    thm1CapSum J τ = ∑ j ∈ J.activeEVs τ, min (J.rBar j) (J.remEnergy (sLLF.run J) j τ) := by
  rfl

theorem thm1CapSum_nonneg {W : Type*} [Fintype W] (J : Instance W) (τ : ℕ) :
    0 ≤ thm1CapSum J τ := by
  rw [thm1CapSum_def]
  exact Finset.sum_nonneg fun j _ ↦ le_min (J.rBar_nonneg j) (remEnergy_sLLF_nonneg J j τ)

theorem sum_activeEVs_sLLF_run_eq_min_thm1CapSum {W : Type*} [Fintype W] (J : Instance W)
    (τ : ℕ) :
    ∑ i ∈ J.activeEVs τ, sLLF.run J i τ = min (J.P τ) (thm1CapSum J τ) :=
  sum_activeEVs_sLLF_run J τ

private theorem sLLF_run_eq_min_of_sum_le_P {W : Type*} [Fintype W] (J : Instance W) {τ : ℕ}
    (hle : thm1CapSum J τ ≤ J.P τ) {i : W} (hi : i ∈ J.activeEVs τ) :
    sLLF.run J i τ = min (J.rBar i) (J.remEnergy (sLLF.run J) i τ) := by
  have hsum_eq : ∑ j ∈ J.activeEVs τ, sLLF.run J j τ = thm1CapSum J τ := by
    rw [sum_activeEVs_sLLF_run_eq_min_thm1CapSum, min_eq_right hle]
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ sLLF_rate_le_min J j τ)).mp hsum_eq i hi

/-- Earliest time $t < t_-$ after which the active capacity sum stays at least $k P_{\max}$ on
$[t, t_-)$ (defaulting to $t_- - 1$ if empty). -/
noncomputable def thm1ThresholdTime {W : Type*} [Fintype W] (J : Instance W)
    (tMinus : ℕ) (PMax : ℝ) (k : ℕ) : ℕ :=
  @dite _ (∃ t, t < tMinus ∧ ∀ τ ∈ Finset.Ico t tMinus, (k : ℝ) * PMax ≤ thm1CapSum J τ)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ tMinus - 1)

/-- Partition interval $T_i = [t_{i-1}, t_i)$. -/
def thm1IntervalT (t : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  Finset.Ico (t (i - 1)) (t i)

theorem thm1IntervalT_def (t : ℕ → ℕ) (i : ℕ) :
    thm1IntervalT t i = Finset.Ico (t (i - 1)) (t i) := by
  rfl

/-- Suffix interval $\hat{T}_i = [t_i, t_-)$. -/
def thm1IntervalHatT (t : ℕ → ℕ) (tMinus i : ℕ) : Finset ℕ :=
  Finset.Ico (t i) tMinus

theorem thm1IntervalHatT_def (t : ℕ → ℕ) (tMinus i : ℕ) :
    thm1IntervalHatT t tMinus i = Finset.Ico (t i) tMinus := by
  rfl

/-- At time $t_- - 1$, the active capacity sum on the restricted sub-instance $\tilde{\mathscr{I}}$
strictly exceeds $(1 + \epsilon) P_{\min}$. -/
theorem thm1CapSum_gt_at_pred_earliestNegTime {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} (hI : I.IsOfflineFeasible) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε)) :
    (1 + ε) * I.PMin <
      thm1CapSum ((I.powerAugmented ε hε).restrict
        ((I.powerAugmented ε hε).infeasVtilde ((I.powerAugmented ε hε).earliestNegTime hn)))
        ((I.powerAugmented ε hε).earliestNegTime hn - 1) := by
  let J := I.powerAugmented ε hε
  let tMinus := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde tMinus)
  change (1 + ε) * I.PMin < thm1CapSum Jtilde (tMinus - 1)
  have ht1 : 1 ≤ tMinus :=
    Instance.one_le_earliestNegTime hI (I.powerAugmented_d ε hε) (I.powerAugmented_e ε hε)
      (fun i ↦ by rw [I.powerAugmented_rBar]) hn
  have hpred_lt : tMinus - 1 < tMinus := by omega
  have hpred_succ : tMinus - 1 + 1 = tMinus := by omega
  by_contra hle
  have hle' : thm1CapSum Jtilde (tMinus - 1) ≤ (1 + ε) * I.PMin := not_lt.mp hle
  have hP_le : (1 + ε) * I.PMin ≤ Jtilde.P (tMinus - 1) := by
    rw [J.restrict_P, I.powerAugmented_P]
    exact mul_le_mul_of_nonneg_left (I.PMin_le (tMinus - 1)) hε
  have hcap_le_P : thm1CapSum Jtilde (tMinus - 1) ≤ Jtilde.P (tMinus - 1) :=
    le_trans hle' hP_le
  rcases Instance.infeasF_nonempty (I := I) (J := J) hI (I.powerAugmented_a ε hε)
      (I.powerAugmented_d ε hε) (I.powerAugmented_e ε hε)
      (fun i ↦ by rw [I.powerAugmented_rBar]) hn with ⟨j, hjF⟩
  let jtilde : { x : V // x ∈ J.infeasVtilde tMinus } :=
    ⟨j, J.infeasF_subset_infeasVtilde tMinus hjF⟩
  have haj : J.a j < tMinus :=
    Instance.a_lt_of_mem_infeasF (I := I) (J := J) hI (I.powerAugmented_a ε hε)
      (I.powerAugmented_d ε hε) (I.powerAugmented_e ε hε)
      (fun i ↦ by rw [I.powerAugmented_rBar]) hjF
  have hdj : tMinus - 1 < J.d j := by
    by_contra hdle
    have hdle' : J.d j ≤ tMinus - 1 := not_lt.mp hdle
    have hlax_pred : 0 ≤ J.laxity (sLLF.run J) j (tMinus - 1) :=
      J.laxity_nonneg_of_lt_earliestNegTime hn hpred_lt j
    rw [J.laxity_of_d_le (sLLF.run J) j hdle'] at hlax_pred
    have hrem_nonpos : J.remEnergy (sLLF.run J) j (tMinus - 1) / J.rBar j ≤ 0 :=
      neg_nonneg.mp hlax_pred
    have hrem_nonneg : 0 ≤ J.remEnergy (sLLF.run J) j (tMinus - 1) / J.rBar j :=
      div_nonneg (remEnergy_sLLF_nonneg J j (tMinus - 1)) (J.rBar_nonneg j)
    have hrem_pred0 : J.remEnergy (sLLF.run J) j (tMinus - 1) = 0 :=
      (div_eq_zero_iff.mp (le_antisymm hrem_nonpos hrem_nonneg)).resolve_right (J.rBar_ne_zero j)
    have hrem_t0 : J.remEnergy (sLLF.run J) j tMinus = 0 := by
      have h1 : J.remEnergy (sLLF.run J) j tMinus ≤ J.remEnergy (sLLF.run J) j (tMinus - 1) :=
        J.remEnergy_anti (sLLF_rateConstrained J) j hpred_lt.le
      linarith [remEnergy_sLLF_nonneg J j tMinus]
    have hlax_t0 : 0 ≤ J.laxity (sLLF.run J) j tMinus := by
      rw [J.laxity_eq, hrem_t0, zero_div, sub_zero]
      exact le_max_right _ _
    have hlax_lt : J.laxity (sLLF.run J) j tMinus < 0 :=
      (Instance.mem_infeasF_iff.mp hjF).2
    linarith
  have hj_act : jtilde ∈ Jtilde.activeEVs (tMinus - 1) := by
    rw [Instance.mem_activeEVs_iff, J.restrict_a, J.restrict_d]
    exact ⟨by dsimp [jtilde]; omega, hdj⟩
  have hfull := sLLF_run_eq_min_of_sum_le_P Jtilde hcap_le_P hj_act
  have hlax_neg : Jtilde.laxity (sLLF.run Jtilde) jtilde tMinus < 0 :=
    laxity_restrict_lt_zero_of_mem_F J hjF
  rcases min_cases (Jtilde.rBar jtilde)
      (Jtilde.remEnergy (sLLF.run Jtilde) jtilde (tMinus - 1)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hfull
    have hlax_succ : Jtilde.laxity (sLLF.run Jtilde) jtilde tMinus =
        Jtilde.laxity (sLLF.run Jtilde) jtilde (tMinus - 1) := by
      have h1 := Jtilde.laxity_succ_of_lt_d (sLLF.run Jtilde) jtilde
        (by rw [J.restrict_d]; exact hdj)
      rw [hpred_succ, hfull, div_self (Jtilde.rBar_ne_zero jtilde)] at h1
      linarith
    have hrem_eq : Jtilde.remEnergy (sLLF.run Jtilde) jtilde (tMinus - 1) =
        J.remEnergy (sLLF.run J) j (tMinus - 1) :=
      remEnergy_restrict_eq_of_mem_F J hpred_lt.le hjF
    have hlax_eq : Jtilde.laxity (sLLF.run Jtilde) jtilde (tMinus - 1) =
        J.laxity (sLLF.run J) j (tMinus - 1) := by
      rw [Jtilde.laxity_eq, J.laxity_eq, J.restrict_d, J.restrict_rBar, hrem_eq]
    have hlax_nonneg : 0 ≤ J.laxity (sLLF.run J) j (tMinus - 1) :=
      J.laxity_nonneg_of_lt_earliestNegTime hn hpred_lt j
    linarith
  · rw [hmin] at hfull
    have hrem_t0 : Jtilde.remEnergy (sLLF.run Jtilde) jtilde tMinus = 0 := by
      have h1 := Jtilde.remEnergy_succ (sLLF.run Jtilde) jtilde (tMinus - 1)
      rw [hpred_succ, hfull, sub_self] at h1
      exact h1
    have hlax_nonneg : 0 ≤ Jtilde.laxity (sLLF.run Jtilde) jtilde tMinus := by
      rw [Jtilde.laxity_eq, hrem_t0, zero_div, sub_zero]
      exact le_max_right _ _
    linarith

private theorem exists_thm1ThresholdTime {W : Type*} [Fintype W] (J : Instance W)
    {tMinus : ℕ} (ht1 : 1 ≤ tMinus) {PMax : ℝ} {k : ℕ}
    (hk : (k : ℝ) * PMax ≤ thm1CapSum J (tMinus - 1)) :
    ∃ t, t < tMinus ∧ ∀ τ ∈ Finset.Ico t tMinus, (k : ℝ) * PMax ≤ thm1CapSum J τ := by
  refine ⟨tMinus - 1, by omega, fun τ hτ ↦ ?_⟩
  rw [Finset.mem_Ico] at hτ
  have hτeq : τ = tMinus - 1 := by omega
  rwa [hτeq]

private theorem thm1ThresholdTime_eq_find {W : Type*} [Fintype W] (J : Instance W)
    {tMinus : ℕ} {PMax : ℝ} {k : ℕ}
    (hex : ∃ t, t < tMinus ∧ ∀ τ ∈ Finset.Ico t tMinus, (k : ℝ) * PMax ≤ thm1CapSum J τ) :
    thm1ThresholdTime J tMinus PMax k = @Nat.find _ (Classical.decPred _) hex := by
  rw [thm1ThresholdTime]
  split_ifs
  rfl

theorem thm1ThresholdTime_lt {W : Type*} [Fintype W] (J : Instance W)
    {tMinus : ℕ} (ht1 : 1 ≤ tMinus) {PMax : ℝ} {k : ℕ}
    (hk : (k : ℝ) * PMax ≤ thm1CapSum J (tMinus - 1)) :
    thm1ThresholdTime J tMinus PMax k < tMinus := by
  have hex := exists_thm1ThresholdTime J ht1 hk
  rw [thm1ThresholdTime_eq_find J hex]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).1

theorem thm1ThresholdTime_spec {W : Type*} [Fintype W] (J : Instance W)
    {tMinus : ℕ} (ht1 : 1 ≤ tMinus) {PMax : ℝ} {k : ℕ}
    (hk : (k : ℝ) * PMax ≤ thm1CapSum J (tMinus - 1)) :
    ∀ τ ∈ Finset.Ico (thm1ThresholdTime J tMinus PMax k) tMinus,
      (k : ℝ) * PMax ≤ thm1CapSum J τ := by
  have hex := exists_thm1ThresholdTime J ht1 hk
  rw [thm1ThresholdTime_eq_find J hex]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).2

theorem thm1ThresholdTime_zero {W : Type*} [Fintype W] (J : Instance W)
    {tMinus : ℕ} (ht1 : 1 ≤ tMinus) (PMax : ℝ) :
    thm1ThresholdTime J tMinus PMax 0 = 0 := by
  have hex : ∃ t, t < tMinus ∧ ∀ τ ∈ Finset.Ico t tMinus, (0 : ℕ) * PMax ≤ thm1CapSum J τ :=
    ⟨0, ht1, fun τ _ ↦ by simpa using thm1CapSum_nonneg J τ⟩
  rw [thm1ThresholdTime_eq_find J hex]
  exact Nat.le_zero.mp (@Nat.find_min' _ (Classical.decPred _) hex 0
    ⟨ht1, fun τ _ ↦ by simpa using thm1CapSum_nonneg J τ⟩)

theorem thm1ThresholdTime_mono {W : Type*} [Fintype W] (J : Instance W)
    {tMinus : ℕ} (ht1 : 1 ≤ tMinus) {PMax : ℝ} (hPMax : 0 ≤ PMax) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) :
    thm1ThresholdTime J tMinus PMax k₁ ≤ thm1ThresholdTime J tMinus PMax k₂ := by
  by_cases h₂ : ∃ t, t < tMinus ∧ ∀ τ ∈ Finset.Ico t tMinus, (k₂ : ℝ) * PMax ≤ thm1CapSum J τ
  · have h_le_k : (k₁ : ℝ) * PMax ≤ (k₂ : ℝ) * PMax :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hPMax
    have h₂_spec := @Nat.find_spec _ (Classical.decPred _) h₂
    have h₁_at : (@Nat.find _ (Classical.decPred _) h₂) < tMinus ∧
        ∀ τ ∈ Finset.Ico (@Nat.find _ (Classical.decPred _) h₂) tMinus,
          (k₁ : ℝ) * PMax ≤ thm1CapSum J τ :=
      ⟨h₂_spec.1, fun τ hτ ↦ le_trans h_le_k (h₂_spec.2 τ hτ)⟩
    have h₁ : ∃ t, t < tMinus ∧ ∀ τ ∈ Finset.Ico t tMinus, (k₁ : ℝ) * PMax ≤ thm1CapSum J τ :=
      ⟨_, h₁_at⟩
    rw [thm1ThresholdTime_eq_find J h₁, thm1ThresholdTime_eq_find J h₂]
    exact @Nat.find_min' _ (Classical.decPred _) h₁ _ h₁_at
  · have h₂_eq : thm1ThresholdTime J tMinus PMax k₂ = tMinus - 1 := by
      rw [thm1ThresholdTime]
      split_ifs
      rfl
    rw [h₂_eq]
    by_cases h₁ : ∃ t, t < tMinus ∧ ∀ τ ∈ Finset.Ico t tMinus, (k₁ : ℝ) * PMax ≤ thm1CapSum J τ
    · rw [thm1ThresholdTime_eq_find J h₁]
      have hlt := (@Nat.find_spec _ (Classical.decPred _) h₁).1
      omega
    · rw [thm1ThresholdTime]
      split_ifs
      exact le_rfl

theorem thm1CapSum_pred_lt_of_one_le {W : Type*} [Fintype W] (J : Instance W)
    {tMinus : ℕ} (ht1 : 1 ≤ tMinus) {PMax : ℝ} {k : ℕ}
    (hk : (k : ℝ) * PMax ≤ thm1CapSum J (tMinus - 1))
    (ht_pos : 1 ≤ thm1ThresholdTime J tMinus PMax k) :
    thm1CapSum J (thm1ThresholdTime J tMinus PMax k - 1) < (k : ℝ) * PMax := by
  have hex := exists_thm1ThresholdTime J ht1 hk
  have hdef := thm1ThresholdTime_eq_find J hex
  set tk := thm1ThresholdTime J tMinus PMax k
  have hlt_tMinus : tk < tMinus := thm1ThresholdTime_lt J ht1 hk
  have hspec := thm1ThresholdTime_spec J ht1 hk
  have hpred_lt : tk - 1 < @Nat.find _ (Classical.decPred _) hex := by
    rw [← hdef]
    omega
  have hnot : ¬ ((tk - 1 < tMinus) ∧
      ∀ τ ∈ Finset.Ico (tk - 1) tMinus, (k : ℝ) * PMax ≤ thm1CapSum J τ) :=
    @Nat.find_min _ (Classical.decPred _) hex _ hpred_lt
  by_contra hge
  have hge' : (k : ℝ) * PMax ≤ thm1CapSum J (tk - 1) := not_lt.mp hge
  apply hnot
  refine ⟨by omega, fun τ hτ ↦ ?_⟩
  rw [Finset.mem_Ico] at hτ
  rcases eq_or_lt_of_le hτ.1 with hτeq | hτgt
  · rwa [← hτeq]
  · exact hspec τ (Finset.mem_Ico.mpr ⟨by omega, hτ.2⟩)

theorem one_le_thm1ThresholdTime_one {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar)
    {ε : ℝ} (hε : 0 ≤ 1 + ε) (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε))
    (h_one_le : I.PMax ≤ (1 + ε) * I.PMin) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let Jtilde := J.restrict (J.infeasVtilde tMinus)
    1 ≤ thm1ThresholdTime Jtilde tMinus I.PMax 1 := by
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  let J := I.powerAugmented ε hε
  let tMinus := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde tMinus)
  change 1 ≤ thm1ThresholdTime Jtilde tMinus I.PMax 1
  have ht1 : 1 ≤ tMinus :=
    Instance.one_le_earliestNegTime hI (I.powerAugmented_d ε hε) (I.powerAugmented_e ε hε)
      (fun i ↦ by rw [I.powerAugmented_rBar]) hn
  have hcap_pred : ((1 : ℕ) : ℝ) * I.PMax ≤ thm1CapSum Jtilde (tMinus - 1) := by
    have hgt := thm1CapSum_gt_at_pred_earliestNegTime hI hε hn
    change (1 + ε) * I.PMin < thm1CapSum Jtilde (tMinus - 1) at hgt
    norm_num
    linarith
  by_contra hzero
  have ht_zero : thm1ThresholdTime Jtilde tMinus I.PMax 1 = 0 := by omega
  have hspec := thm1ThresholdTime_spec Jtilde ht1 hcap_pred
  rw [ht_zero] at hspec
  have hslot : ∀ τ ∈ Finset.Icc 0 (tMinus - 1),
      (∑ i : { x : V // x ∈ J.infeasVtilde tMinus }, rStar i.1 τ) ≤
        ∑ i : { x : V // x ∈ J.infeasVtilde tMinus }, sLLF.run Jtilde i τ := by
    intro τ hτ
    rw [Finset.mem_Icc] at hτ
    have hτ_ico : τ ∈ Finset.Ico 0 tMinus := Finset.mem_Ico.mpr ⟨hτ.1, by omega⟩
    have hcap_τ : I.PMax ≤ thm1CapSum Jtilde τ := by simpa using hspec τ hτ_ico
    have hP_τ : I.PMax ≤ Jtilde.P τ := by
      rw [J.restrict_P, I.powerAugmented_P]
      exact le_trans h_one_le (mul_le_mul_of_nonneg_left (I.PMin_le τ) hε)
    have hsum_T : I.PMax ≤ ∑ i : { x : V // x ∈ J.infeasVtilde tMinus }, sLLF.run Jtilde i τ := by
      rw [sum_univ_sLLF_run]
      exact le_min hP_τ hcap_τ
    have hsum_star : (∑ i : { x : V // x ∈ J.infeasVtilde tMinus }, rStar i.1 τ) ≤ I.PMax := by
      have hτT : τ ∈ I.timeHorizon := by
        rw [Instance.mem_timeHorizon_iff, ← I.powerAugmented_T ε hε]
        exact le_trans (by have := hτ.2; omega) (J.earliestNegTime_le_T hn)
      rw [Finset.univ_eq_attach, Finset.sum_attach (J.infeasVtilde tMinus) (fun x ↦ rStar x τ)]
      have hsub : ∑ x ∈ J.infeasVtilde tMinus, rStar x τ ≤ ∑ x : V, rStar x τ :=
        Finset.sum_le_univ_sum_of_nonneg (fun x ↦ I.rate_nonneg hrStar.rateConstrained x τ)
      have hp : ∑ x : V, rStar x τ ≤ I.P τ :=
        (I.powerConstrained_iff.mp hrStar.powerConstrained) τ hτT
      exact le_trans hsub (le_trans hp (I.le_PMax τ))
    exact le_trans hsum_star hsum_T
  have hsum_le :
      energySupplied (fun (i : { x : V // x ∈ J.infeasVtilde tMinus }) τ ↦ rStar i.1 τ)
          Finset.univ 0 (tMinus - 1) ≤
        energySupplied (sLLF.run Jtilde) Finset.univ 0 (tMinus - 1) := by
    rw [energySupplied_def, energySupplied_def, Finset.sum_comm,
      Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_le_sum hslot
  have hlt := energySupplied_Vtilde_restrict_lt (I.powerAugmented_a ε hε)
    (I.powerAugmented_d ε hε) (I.powerAugmented_e ε hε)
    (fun i ↦ by rw [I.powerAugmented_rBar]) hrStar hn
  change energySupplied (sLLF.run Jtilde) Finset.univ 0 (tMinus - 1) <
    energySupplied (fun (i : { x : V // x ∈ J.infeasVtilde tMinus }) τ ↦ rStar i.1 τ)
      Finset.univ 0 (tMinus - 1) at hlt
  linarith

end ThresholdTimes

section Lemma3AndBounds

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

private theorem thm1_setup_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar)
    {ε : ℝ} (hε : 0 ≤ 1 + ε) (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε))
    (hPMax : 0 < I.PMax) {m : ℕ} (hm1 : 1 ≤ m)
    (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let Jtilde := J.restrict (J.infeasVtilde tMinus)
    1 ≤ tMinus ∧
    (1 + ε) * I.PMin < thm1CapSum Jtilde (tMinus - 1) ∧
    (m : ℝ) * I.PMax ≤ (1 + ε) * I.PMin ∧
    I.PMax ≤ (1 + ε) * I.PMin ∧
    1 ≤ thm1ThresholdTime Jtilde tMinus I.PMax 1 := by
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  let J := I.powerAugmented ε hε
  let tMinus := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde tMinus)
  have ht1 : 1 ≤ tMinus :=
    Instance.one_le_earliestNegTime hI (I.powerAugmented_d ε hε) (I.powerAugmented_e ε hε)
      (fun x ↦ by rw [I.powerAugmented_rBar]) hn
  have hgt_pred : (1 + ε) * I.PMin < thm1CapSum Jtilde (tMinus - 1) :=
    thm1CapSum_gt_at_pred_earliestNegTime hI hε hn
  have hm_mul : (m : ℝ) * I.PMax ≤ (1 + ε) * I.PMin := (le_div_iff₀ hPMax).mp hm_le
  have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have h_one_le : I.PMax ≤ (1 + ε) * I.PMin :=
    le_trans (le_mul_of_one_le_left hPMax.le h1m) hm_mul
  exact ⟨ht1, hgt_pred, hm_mul, h_one_le, one_le_thm1ThresholdTime_one hrStar hε hn h_one_le⟩

private theorem sum_sdiff_prev_arrivals_le {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε)) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) {m i : ℕ} (hi1 : 1 ≤ i) (him : i + 1 ≤ m)
    (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax) (hPMax : 0 < I.PMax) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let Jtilde := J.restrict (J.infeasVtilde tMinus)
    let t := thm1ThresholdTime Jtilde tMinus I.PMax
    let Ahat := Finset.univ.filter (fun x : { x : V // x ∈ J.infeasVtilde tMinus } ↦
      t (i - 1) ≤ I.a x.1)
    (∀ τ, t i ≤ τ →
      (∑ x ∈ Finset.univ \ Ahat, sLLF.run Jtilde x τ) ≤ ((i - 1 : ℕ) : ℝ) * I.PMax) ∧
    (2 ≤ i → ∀ τ, t i ≤ τ →
      (∑ x ∈ Finset.univ \ Ahat, sLLF.run Jtilde x τ) < ((i - 1 : ℕ) : ℝ) * I.PMax) := by
  let J := I.powerAugmented ε hε
  let tMinus := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde tMinus)
  let t := thm1ThresholdTime Jtilde tMinus I.PMax
  let Ahat := Finset.univ.filter (fun x : { x : V // x ∈ J.infeasVtilde tMinus } ↦
    t (i - 1) ≤ I.a x.1)
  rcases thm1_setup_bounds hrStar hε hn hPMax (by omega) hm_le with
    ⟨ht1, hgt_pred, hm_mul, _, ht_one⟩
  have hprev_cap : (((i - 1 : ℕ) : ℝ) * I.PMax ≤ thm1CapSum Jtilde (tMinus - 1)) := by
    have hle_m : ((i - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i - 1 ≤ m)
    exact le_trans (mul_le_mul_of_nonneg_right hle_m hPMax.le) (le_trans hm_mul hgt_pred.le)
  have hbound : 2 ≤ i → ∀ τ, t i ≤ τ →
      (∑ x ∈ Finset.univ \ Ahat, sLLF.run Jtilde x τ) < ((i - 1 : ℕ) : ℝ) * I.PMax := by
    intro hi2 τ hτ
    have ht_prev_pos : 1 ≤ t (i - 1) :=
      le_trans ht_one (thm1ThresholdTime_mono Jtilde ht1 hPMax.le (by omega))
    have hlt_pred := thm1CapSum_pred_lt_of_one_le Jtilde ht1 hprev_cap ht_prev_pos
    have h_ti_mono : t (i - 1) ≤ t i := thm1ThresholdTime_mono Jtilde ht1 hPMax.le (by omega)
    let τ₀ := t (i - 1) - 1
    have hτ₀_le : τ₀ ≤ τ := by omega
    have hsplit : (∑ x ∈ Finset.univ \ Ahat, sLLF.run Jtilde x τ) =
        ∑ x ∈ (Finset.univ \ Ahat).filter (fun x ↦ x ∈ Jtilde.activeEVs τ),
          sLLF.run Jtilde x τ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnx ↦ ?_
      rw [Finset.mem_filter, not_and] at hnx
      exact sLLF_run_of_not_mem_activeEVs Jtilde (fun hact ↦ hnx hx hact)
    have hterm_le : ∀ x ∈ (Finset.univ \ Ahat).filter (fun x ↦ x ∈ Jtilde.activeEVs τ),
        sLLF.run Jtilde x τ ≤ min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x τ₀) :=
      fun x _ ↦ le_trans (sLLF_rate_le_min Jtilde x τ)
        (min_le_min_left _ (Jtilde.remEnergy_anti (sLLF_rateConstrained Jtilde) x hτ₀_le))
    have hsum_le' : (∑ x ∈ Finset.univ \ Ahat, sLLF.run Jtilde x τ) ≤ thm1CapSum Jtilde τ₀ := by
      rw [hsplit, thm1CapSum_def]
      refine le_trans (Finset.sum_le_sum hterm_le)
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ ↦
          le_min (Jtilde.rBar_nonneg x) (remEnergy_sLLF_nonneg Jtilde x τ₀))
      intro x hx
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter] at hx
      have hnot_ge : ¬ (t (i - 1) ≤ I.a x.1) := fun hge ↦ hx.1.2 ⟨Finset.mem_univ _, hge⟩
      have hact_τ := Instance.mem_activeEVs_iff.mp hx.2
      rw [J.restrict_a, J.restrict_d, I.powerAugmented_a, I.powerAugmented_d] at hact_τ
      rw [Instance.mem_activeEVs_iff, J.restrict_a, J.restrict_d,
        I.powerAugmented_a, I.powerAugmented_d]
      exact ⟨by omega, lt_of_le_of_lt hτ₀_le hact_τ.2⟩
    exact lt_of_le_of_lt hsum_le' hlt_pred
  refine ⟨fun τ hτ ↦ ?_, hbound⟩
  by_cases hi2 : 2 ≤ i
  · exact (hbound hi2 τ hτ).le
  · have hi_eq : i = 1 := by omega
    subst hi_eq
    have ht0 : thm1ThresholdTime Jtilde tMinus I.PMax 0 = 0 :=
      thm1ThresholdTime_zero Jtilde ht1 I.PMax
    dsimp only [Jtilde, tMinus, J] at ht0
    simp only [Nat.sub_self, ht0, Nat.zero_le, Finset.filter_true, Finset.sdiff_self,
      Finset.sum_empty]
    norm_num

/-- **Lemma 3** (`lemma:TandD`): For $1 \le i$ with $i + 1 \le m$, the energy deficit on $A_{T_i}$
over $[0, t_i - 1]$ exceeds $P_{\max} |\hat{T}_{i+1}|$ and $|\hat{T}_{i+1}| < |T_i|$. -/
theorem lemma_TandD {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar)
    {ε : ℝ} (hε : 0 ≤ 1 + ε) (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε))
    (hPMax : 0 < I.PMax) {m : ℕ}
    (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let Jtilde := J.restrict (J.infeasVtilde tMinus)
    let t := thm1ThresholdTime Jtilde tMinus I.PMax
    let T := thm1IntervalT t
    let hatT := thm1IntervalHatT t tMinus
    (∀ i, 1 ≤ i → i + 1 ≤ m →
      let A_Ti := (J.infeasVtilde tMinus).filter (fun x ↦ I.a x ∈ T i)
      let A_Ti_tilde :=
        Finset.univ.filter (fun x : { x : V // x ∈ J.infeasVtilde tMinus } ↦ I.a x.1 ∈ T i)
      I.PMax * ((hatT (i + 1)).card : ℝ) <
        energySupplied rStar A_Ti 0 (t i - 1) -
          energySupplied (sLLF.run Jtilde) A_Ti_tilde 0 (t i - 1)) ∧
    (∀ i, 1 ≤ i → i + 1 ≤ m → (hatT (i + 1)).card < (T i).card) := by
  classical
  by_cases hm2 : m < 2
  · refine ⟨fun i hi1 him ↦ absurd (by omega : 2 ≤ m) (not_le.mpr hm2),
      fun i hi1 him ↦ absurd (by omega : 2 ≤ m) (not_le.mpr hm2)⟩
  have hm_ge2 : 2 ≤ m := not_lt.mp hm2
  let J := I.powerAugmented ε hε
  let tMinus := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde tMinus)
  let t := thm1ThresholdTime Jtilde tMinus I.PMax
  let T := thm1IntervalT t
  let hatT := thm1IntervalHatT t tMinus
  rcases thm1_setup_bounds hrStar hε hn hPMax (by omega) hm_le with
    ⟨ht1, hgt_pred, hm_mul, _, ht_one⟩
  have hcap_ge : ∀ k ≤ m, ((k : ℝ) * I.PMax ≤ thm1CapSum Jtilde (tMinus - 1)) := fun k hk ↦
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hPMax.le)
      (le_trans hm_mul hgt_pred.le)
  have hdelta5 : ∀ i, 1 ≤ i → i + 1 ≤ m →
      let A_Ti := (J.infeasVtilde tMinus).filter (fun x ↦ I.a x ∈ T i)
      let A_Ti_tilde :=
        Finset.univ.filter (fun x : { x : V // x ∈ J.infeasVtilde tMinus } ↦ I.a x.1 ∈ T i)
      I.PMax * ((hatT (i + 1)).card : ℝ) <
        energySupplied rStar A_Ti 0 (t i - 1) -
          energySupplied (sLLF.run Jtilde) A_Ti_tilde 0 (t i - 1) := by
    intro i hi1 him A_Ti A_Ti_tilde
    let Ahat := Finset.univ.filter (fun x : { x : V // x ∈ J.infeasVtilde tMinus } ↦
      t (i - 1) ≤ I.a x.1)
    have hti_lt : t i < tMinus := thm1ThresholdTime_lt Jtilde ht1 (hcap_ge i (by omega))
    have hti1_lt : t (i + 1) < tMinus := thm1ThresholdTime_lt Jtilde ht1 (hcap_ge (i + 1) him)
    have hti_pos : 1 ≤ t i := le_trans ht_one (thm1ThresholdTime_mono Jtilde ht1 hPMax.le hi1)
    have hti_le_succ : t i ≤ t (i + 1) :=
      thm1ThresholdTime_mono Jtilde ht1 hPMax.le (Nat.le_succ i)
    have hprev := sum_sdiff_prev_arrivals_le hε hn hrStar hi1 him hm_le hPMax
    dsimp only at hprev
    have hstar_le : ∀ τ < tMinus, (∑ x ∈ Ahat, rStar x.1 τ) ≤ I.PMax := by
      intro τ hτ
      have hτT : τ ∈ I.timeHorizon := by
        rw [Instance.mem_timeHorizon_iff, ← I.powerAugmented_T ε hε]
        exact le_trans hτ.le (J.earliestNegTime_le_T hn)
      have hinj : ∀ x₁ ∈ Ahat, ∀ x₂ ∈ Ahat, x₁.1 = x₂.1 → x₁ = x₂ :=
        fun _ _ _ _ h ↦ Subtype.ext h
      rw [← Finset.sum_image (f := fun y ↦ rStar y τ) hinj]
      have hsub : ∑ y ∈ Ahat.image Subtype.val, rStar y τ ≤ ∑ y : V, rStar y τ :=
        Finset.sum_le_univ_sum_of_nonneg (fun y ↦ I.rate_nonneg hrStar.rateConstrained y τ)
      have hp : ∑ y : V, rStar y τ ≤ I.P τ :=
        (I.powerConstrained_iff.mp hrStar.powerConstrained) τ hτT
      exact le_trans hsub (le_trans hp (I.le_PMax τ))
    have hrun_ge : ∀ k ≤ m, ∀ τ ∈ Finset.Ico (t k) tMinus,
        (k : ℝ) * I.PMax ≤ ∑ x : { x : V // x ∈ J.infeasVtilde tMinus }, sLLF.run Jtilde x τ := by
      intro k hk τ hτ
      have hcap := thm1ThresholdTime_spec Jtilde ht1 (hcap_ge k hk) τ hτ
      have hP : (k : ℝ) * I.PMax ≤ Jtilde.P τ := by
        rw [J.restrict_P, I.powerAugmented_P]
        have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
        exact le_trans (mul_le_mul_of_nonneg_right hkm hPMax.le)
          (le_trans hm_mul (mul_le_mul_of_nonneg_left (I.PMin_le τ) hε))
      rw [sum_univ_sLLF_run]
      exact le_min hP hcap
    have hslot_Ti1 : ∀ τ ∈ T (i + 1),
        (∑ x ∈ Ahat, rStar x.1 τ) - (∑ x ∈ Ahat, sLLF.run Jtilde x τ) ≤ 0 := by
      intro τ hτ
      dsimp only [T] at hτ
      rw [thm1IntervalT_def, Finset.mem_Ico] at hτ
      simp only [Nat.add_sub_cancel] at hτ
      have hsum_all := hrun_ge i (by omega) τ (Finset.mem_Ico.mpr ⟨hτ.1, by omega⟩)
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ Ahat) (f := fun x ↦ sLLF.run Jtilde x τ)
      have hle_rem :
          (∑ x ∈ Finset.univ \ Ahat, sLLF.run Jtilde x τ) ≤ ((i - 1 : ℕ) : ℝ) * I.PMax :=
        hprev.1 τ hτ.1
      have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
        have : (i - 1 : ℕ) + 1 = i := by omega
        exact_mod_cast this
      have hi_mul : (i : ℝ) * I.PMax = ((i - 1 : ℕ) : ℝ) * I.PMax + I.PMax := by
        rw [← hcast]
        ring
      linarith [hstar_le τ (by omega)]
    have hslot_hat_ge : ∀ τ ∈ hatT (i + 1),
        I.PMax ≤ (∑ x ∈ Ahat, sLLF.run Jtilde x τ) - (∑ x ∈ Ahat, rStar x.1 τ) := by
      intro τ hτ
      dsimp only [hatT] at hτ
      rw [thm1IntervalHatT_def, Finset.mem_Ico] at hτ
      have hsum_all := hrun_ge (i + 1) him τ (Finset.mem_Ico.mpr hτ)
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ Ahat) (f := fun x ↦ sLLF.run Jtilde x τ)
      have hle_rem :
          (∑ x ∈ Finset.univ \ Ahat, sLLF.run Jtilde x τ) ≤ ((i - 1 : ℕ) : ℝ) * I.PMax :=
        hprev.1 τ (le_trans hti_le_succ hτ.1)
      have hcast : ((i - 1 : ℕ) : ℝ) + 2 = ((i + 1 : ℕ) : ℝ) := by
        have : (i - 1 : ℕ) + 2 = i + 1 := by omega
        exact_mod_cast this
      have hi_mul : ((i + 1 : ℕ) : ℝ) * I.PMax = ((i - 1 : ℕ) : ℝ) * I.PMax + 2 * I.PMax := by
        rw [← hcast]
        ring
      linarith [hstar_le τ hτ.2]
    have hslot_hat_gt : 2 ≤ i → ∀ τ ∈ hatT (i + 1),
        I.PMax < (∑ x ∈ Ahat, sLLF.run Jtilde x τ) - (∑ x ∈ Ahat, rStar x.1 τ) := by
      intro hi2 τ hτ
      dsimp only [hatT] at hτ
      rw [thm1IntervalHatT_def, Finset.mem_Ico] at hτ
      have hsum_all := hrun_ge (i + 1) him τ (Finset.mem_Ico.mpr hτ)
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ Ahat) (f := fun x ↦ sLLF.run Jtilde x τ)
      have hlt_rem :
          (∑ x ∈ Finset.univ \ Ahat, sLLF.run Jtilde x τ) < ((i - 1 : ℕ) : ℝ) * I.PMax :=
        hprev.2 hi2 τ (le_trans hti_le_succ hτ.1)
      have hcast : ((i - 1 : ℕ) : ℝ) + 2 = ((i + 1 : ℕ) : ℝ) := by
        have : (i - 1 : ℕ) + 2 = i + 1 := by omega
        exact_mod_cast this
      have hi_mul : ((i + 1 : ℕ) : ℝ) * I.PMax = ((i - 1 : ℕ) : ℝ) * I.PMax + 2 * I.PMax := by
        rw [← hcast]
        ring
      linarith [hstar_le τ hτ.2]
    have h_split_sum : ∀ f : ℕ → ℝ,
        ∑ τ ∈ Finset.Icc 0 (tMinus - 1), f τ =
          (∑ τ ∈ Finset.Icc 0 (t i - 1), f τ) +
            (∑ τ ∈ T (i + 1), f τ) + ∑ τ ∈ hatT (i + 1), f τ := by
      intro f
      have h1 : Disjoint (Finset.Icc 0 (t i - 1)) (T (i + 1)) := by
        rw [Finset.disjoint_left]
        intro τ hτ₁ hτ₂
        dsimp only [T] at hτ₂
        rw [thm1IntervalT_def, Finset.mem_Ico] at hτ₂
        simp only [Nat.add_sub_cancel] at hτ₂
        rw [Finset.mem_Icc] at hτ₁
        omega
      have h2 : Disjoint (Finset.Icc 0 (t i - 1) ∪ T (i + 1)) (hatT (i + 1)) := by
        rw [Finset.disjoint_left]
        intro τ hτ₁ hτ₂
        dsimp only [T, hatT] at hτ₁ hτ₂
        rw [thm1IntervalHatT_def, Finset.mem_Ico] at hτ₂
        rw [Finset.mem_union, Finset.mem_Icc, thm1IntervalT_def, Finset.mem_Ico] at hτ₁
        simp only [Nat.add_sub_cancel] at hτ₁
        omega
      have hunion : (Finset.Icc 0 (t i - 1) ∪ T (i + 1)) ∪ hatT (i + 1) =
          Finset.Icc 0 (tMinus - 1) := by
        ext τ
        dsimp only [T, hatT]
        rw [thm1IntervalT_def, thm1IntervalHatT_def]
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico, Nat.add_sub_cancel]
        constructor
        · rintro ((⟨h0, hle⟩ | ⟨hlo, hhi⟩) | ⟨hlo, hhi⟩) <;> omega
        · rintro ⟨h0, hle⟩
          by_cases h1 : τ < t i
          · exact Or.inl (Or.inl ⟨h0, by omega⟩)
          · by_cases h2 : τ < t (i + 1)
            · exact Or.inl (Or.inr ⟨by omega, h2⟩)
            · exact Or.inr ⟨by omega, by omega⟩
      rw [← hunion, Finset.sum_union h2, Finset.sum_union h1]
    let diff : ℕ → ℝ := fun τ ↦ (∑ x ∈ Ahat, rStar x.1 τ) - ∑ x ∈ Ahat, sLLF.run Jtilde x τ
    have hdiff_id : energySupplied (fun x τ ↦ rStar x.1 τ) Ahat 0 (tMinus - 1) -
        energySupplied (sLLF.run Jtilde) Ahat 0 (tMinus - 1) =
        ∑ τ ∈ Finset.Icc 0 (tMinus - 1), diff τ := by
      dsimp only [diff]
      rw [energySupplied_def, energySupplied_def, Finset.sum_comm,
        Finset.sum_comm (s := Ahat), Finset.sum_sub_distrib]
    have hdiff_pred : energySupplied (fun x τ ↦ rStar x.1 τ) Ahat 0 (t i - 1) -
        energySupplied (sLLF.run Jtilde) Ahat 0 (t i - 1) =
        ∑ τ ∈ Finset.Icc 0 (t i - 1), diff τ := by
      dsimp only [diff]
      rw [energySupplied_def, energySupplied_def, Finset.sum_comm,
        Finset.sum_comm (s := Ahat), Finset.sum_sub_distrib]
    have hTi1_nonpos : ∑ τ ∈ T (i + 1), diff τ ≤ 0 := Finset.sum_nonpos hslot_Ti1
    have hhat_ne : (hatT (i + 1)).Nonempty :=
      ⟨t (i + 1), Finset.mem_Ico.mpr ⟨le_rfl, hti1_lt⟩⟩
    have hconst : ∑ _τ ∈ hatT (i + 1), I.PMax = I.PMax * ((hatT (i + 1)).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hAhat_lt : I.PMax * ((hatT (i + 1)).card : ℝ) <
        ∑ τ ∈ Finset.Icc 0 (t i - 1), diff τ := by
      by_cases hi2 : 2 ≤ i
      · have h0_le : 0 ≤ ∑ τ ∈ Finset.Icc 0 (tMinus - 1), diff τ := by
          rw [← hdiff_id]
          exact sub_nonneg.mpr (energySupplied_subset_restrict_le (I.powerAugmented_d ε hε)
            (I.powerAugmented_e ε hε) (fun x ↦ by rw [I.powerAugmented_rBar]) hrStar hn Ahat)
        have hhat_gt : I.PMax * ((hatT (i + 1)).card : ℝ) < ∑ τ ∈ hatT (i + 1), (-diff τ) := by
          rw [← hconst]
          exact Finset.sum_lt_sum_of_nonempty hhat_ne fun τ hτ ↦ by
            dsimp only [diff]; linarith [hslot_hat_gt hi2 τ hτ]
        have hneg := Finset.sum_neg_distrib (s := hatT (i + 1)) (f := diff)
        rw [h_split_sum diff] at h0_le
        linarith
      · have hi_eq : i = 1 := by omega
        have hAhat_univ : Ahat = Finset.univ := by
          ext x
          have ht0 : t 0 = 0 := thm1ThresholdTime_zero Jtilde ht1 I.PMax
          simp [Ahat, hi_eq, ht0]
        have h0_lt : 0 < ∑ τ ∈ Finset.Icc 0 (tMinus - 1), diff τ := by
          rw [← hdiff_id, hAhat_univ]
          exact sub_pos.mpr (energySupplied_Vtilde_restrict_lt (I.powerAugmented_a ε hε)
            (I.powerAugmented_d ε hε) (I.powerAugmented_e ε hε)
            (fun x ↦ by rw [I.powerAugmented_rBar]) hrStar hn)
        have hhat_ge : I.PMax * ((hatT (i + 1)).card : ℝ) ≤ ∑ τ ∈ hatT (i + 1), (-diff τ) := by
          rw [← hconst]
          exact Finset.sum_le_sum fun τ hτ ↦ by dsimp only [diff]; linarith [hslot_hat_ge τ hτ]
        have hneg := Finset.sum_neg_distrib (s := hatT (i + 1)) (f := diff)
        rw [h_split_sum diff] at h0_lt
        linarith
    have hA_Ti_tilde_sub : A_Ti_tilde ⊆ Ahat := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      dsimp only [T] at hx
      rw [thm1IntervalT_def, Finset.mem_Ico] at hx
      exact ⟨Finset.mem_univ _, hx.2.1⟩
    have hzero_star : ∀ x ∈ Ahat, x ∉ A_Ti_tilde →
        ∑ τ ∈ Finset.Icc 0 (t i - 1), rStar x.1 τ = 0 := by
      intro x hx hnx
      have hge_a : t i ≤ I.a x.1 := by
        have hx_ge : t (i - 1) ≤ I.a x.1 := (Finset.mem_filter.mp hx).2
        have hnot_in : ¬ (I.a x.1 ∈ T i) :=
          fun hmem ↦ hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        dsimp only [T] at hnot_in
        rw [thm1IntervalT_def, Finset.mem_Ico] at hnot_in
        omega
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      rw [Finset.mem_Icc] at hτ
      exact I.rate_eq_zero_of_lt_a hrStar.rateConstrained (by omega)
    have hzero_run : ∀ x ∈ Ahat, x ∉ A_Ti_tilde →
        ∑ τ ∈ Finset.Icc 0 (t i - 1), sLLF.run Jtilde x τ = 0 := by
      intro x hx hnx
      have hge_a : t i ≤ I.a x.1 := by
        have hx_ge : t (i - 1) ≤ I.a x.1 := (Finset.mem_filter.mp hx).2
        have hnot_in : ¬ (I.a x.1 ∈ T i) :=
          fun hmem ↦ hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        dsimp only [T] at hnot_in
        rw [thm1IntervalT_def, Finset.mem_Ico] at hnot_in
        omega
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      rw [Finset.mem_Icc] at hτ
      exact Jtilde.rate_eq_zero_of_lt_a (sLLF_rateConstrained Jtilde)
        (by rw [J.restrict_a, I.powerAugmented_a]; omega)
    have h_eq_star : energySupplied (fun x τ ↦ rStar x.1 τ) Ahat 0 (t i - 1) =
        energySupplied rStar A_Ti 0 (t i - 1) := by
      rw [energySupplied_def, ← Finset.sum_subset hA_Ti_tilde_sub hzero_star,
        ← energySupplied_def]
      exact energySupplied_subtype_filter_eq (J.infeasVtilde tMinus) (fun x ↦ I.a x ∈ T i) rStar 0
        (t i - 1)
    have h_eq_run : energySupplied (sLLF.run Jtilde) Ahat 0 (t i - 1) =
        energySupplied (sLLF.run Jtilde) A_Ti_tilde 0 (t i - 1) := by
      rw [energySupplied_def, ← Finset.sum_subset hA_Ti_tilde_sub hzero_run, energySupplied_def]
    rw [← hdiff_pred, h_eq_star, h_eq_run] at hAhat_lt
    exact hAhat_lt
  refine ⟨hdelta5, fun i hi2 him ↦ ?_⟩
  have hlt_e := hdelta5 i (by omega) him
  let A_Ti := (J.infeasVtilde tMinus).filter (fun x ↦ I.a x ∈ T i)
  let A_Ti_tilde :=
    Finset.univ.filter (fun x : { x : V // x ∈ J.infeasVtilde tMinus } ↦ I.a x.1 ∈ T i)
  have hrun_nonneg : 0 ≤ energySupplied (sLLF.run Jtilde) A_Ti_tilde 0 (t i - 1) := by
    rw [energySupplied_def]
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun τ _ ↦
      Jtilde.rate_nonneg (sLLF_rateConstrained Jtilde) x τ
  have hti_lt : t i < tMinus := thm1ThresholdTime_lt Jtilde ht1 (hcap_ge i (by omega))
  have hti_pos : 1 ≤ t i := le_trans ht_one (thm1ThresholdTime_mono Jtilde ht1 hPMax.le (by omega))
  have hstar_Ti : energySupplied rStar A_Ti 0 (t i - 1) =
      ∑ τ ∈ T i, ∑ x ∈ A_Ti, rStar x τ := by
    rw [energySupplied_def, Finset.sum_comm]
    have hsub_T : T i ⊆ Finset.Icc 0 (t i - 1) := by
      intro τ hτ
      dsimp only [T] at hτ
      rw [thm1IntervalT_def, Finset.mem_Ico] at hτ
      rw [Finset.mem_Icc]
      omega
    symm
    refine Finset.sum_subset hsub_T fun τ hτ hnτ ↦ ?_
    rw [Finset.mem_Icc] at hτ
    dsimp only [T] at hnτ
    rw [thm1IntervalT_def, Finset.mem_Ico, not_and] at hnτ
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx_arr := (Finset.mem_filter.mp hx).2
    dsimp only [T] at hx_arr
    rw [thm1IntervalT_def, Finset.mem_Ico] at hx_arr
    have hlt_a : τ < I.a x := by
      by_cases hle : t (i - 1) ≤ τ
      · have hnot : ¬ (τ < t i) := hnτ hle
        omega
      · omega
    exact I.rate_eq_zero_of_lt_a hrStar.rateConstrained hlt_a
  have hstar_le_PMax : energySupplied rStar A_Ti 0 (t i - 1) ≤
      I.PMax * ((T i).card : ℝ) := by
    rw [hstar_Ti]
    have hslot : ∀ τ ∈ T i, ∑ x ∈ A_Ti, rStar x τ ≤ I.PMax := by
      intro τ hτ
      dsimp only [T] at hτ
      rw [thm1IntervalT_def, Finset.mem_Ico] at hτ
      have hτT : τ ∈ I.timeHorizon := by
        rw [Instance.mem_timeHorizon_iff, ← I.powerAugmented_T ε hε]
        exact le_trans (by omega) (J.earliestNegTime_le_T hn)
      have hsub : ∑ x ∈ A_Ti, rStar x τ ≤ ∑ x : V, rStar x τ :=
        Finset.sum_le_univ_sum_of_nonneg (fun x ↦ I.rate_nonneg hrStar.rateConstrained x τ)
      have hp : ∑ x : V, rStar x τ ≤ I.P τ :=
        (I.powerConstrained_iff.mp hrStar.powerConstrained) τ hτT
      exact le_trans hsub (le_trans hp (I.le_PMax τ))
    have hconst : ∑ _τ ∈ T i, I.PMax = I.PMax * ((T i).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hconst]
    exact Finset.sum_le_sum hslot
  have hmul_lt : I.PMax * ((hatT (i + 1)).card : ℝ) < I.PMax * ((T i).card : ℝ) := by linarith
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left hmul_lt hPMax.le)

private theorem activeEV_and_rBar_lt_at_pred_t1 {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} (hI : I.IsOfflineFeasible) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε))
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
  have ht1 : 1 ≤ tMinus :=
    Instance.one_le_earliestNegTime hI (I.powerAugmented_d ε hε) (I.powerAugmented_e ε hε)
      (fun y ↦ by rw [I.powerAugmented_rBar]) hn
  have hgt_pred : (1 + ε) * I.PMin < thm1CapSum Jtilde (tMinus - 1) :=
    thm1CapSum_gt_at_pred_earliestNegTime hI hε hn
  have hcap_one : ((1 : ℕ) : ℝ) * I.PMax ≤ thm1CapSum Jtilde (tMinus - 1) := by
    norm_num
    exact le_trans h_one_le hgt_pred.le
  have ht1_lt : t 1 < tMinus := thm1ThresholdTime_lt Jtilde ht1 hcap_one
  have hr_ge : I.rBarMin ≤ J.rBar x.1 := by
    rw [I.powerAugmented_rBar]
    exact I.rBarMin_le x.1
  have hxV : x.1 ∈ J.infeasVtilde tMinus := x.2
  have hdx : t 1 - 1 < Jtilde.d x := by
    by_contra hdle
    have hdle' : J.d x.1 ≤ t 1 - 1 := by
      rw [J.restrict_d] at hdle
      exact not_lt.mp hdle
    rcases Instance.mem_infeasVtilde_iff.mp hxV with ⟨hxA, hxF | hxS1⟩
    · have hxF' : x.1 ∈ J.infeasF tMinus := Instance.mem_infeasF_iff.mpr ⟨hxA, hxF⟩
      have hlax_pred : 0 ≤ J.laxity (sLLF.run J) x.1 (t 1 - 1) :=
        J.laxity_nonneg_of_lt_earliestNegTime hn (by omega) x.1
      rw [J.laxity_of_d_le (sLLF.run J) x.1 hdle'] at hlax_pred
      have hrem_J0 : J.remEnergy (sLLF.run J) x.1 (t 1 - 1) = 0 := by
        have h1 : J.remEnergy (sLLF.run J) x.1 (t 1 - 1) / J.rBar x.1 ≤ 0 :=
          neg_nonneg.mp hlax_pred
        have h2 : 0 ≤ J.remEnergy (sLLF.run J) x.1 (t 1 - 1) / J.rBar x.1 :=
          div_nonneg (remEnergy_sLLF_nonneg J x.1 (t 1 - 1)) (J.rBar_nonneg x.1)
        exact (div_eq_zero_iff.mp (le_antisymm h1 h2)).resolve_right (J.rBar_ne_zero x.1)
      have hrem_J1 : J.remEnergy (sLLF.run J) x.1 (t 1) = 0 := by
        have h1 := J.remEnergy_anti (sLLF_rateConstrained J) x.1 (by omega : t 1 - 1 ≤ t 1)
        linarith [remEnergy_sLLF_nonneg J x.1 (t 1)]
      have hrem_eq := remEnergy_restrict_eq_of_mem_F J ht1_lt.le hxF'
      change Jtilde.remEnergy (sLLF.run Jtilde) ⟨x.1, _⟩ (t 1) =
        J.remEnergy (sLLF.run J) x.1 (t 1) at hrem_eq
      linarith
    · have hxS1' : x.1 ∈ J.infeasS1 tMinus := Instance.mem_infeasS1_iff.mpr ⟨hxA, hxS1⟩
      have hrem_t0 := remEnergy_restrict_eq_zero_of_mem_S1 J hxS1'
      have hdt : Jtilde.d x ≤ tMinus := by
        rw [J.restrict_d]
        exact hxS1.2
      have hdt1 : Jtilde.d x ≤ t 1 := by
        rw [J.restrict_d]
        exact le_trans hdle' (Nat.sub_le _ _)
      have hrem_eq : Jtilde.remEnergy (sLLF.run Jtilde) x tMinus =
          Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) := by
        rw [Jtilde.remEnergy_eq_of_d_le (sLLF_rateConstrained Jtilde) hdt,
          Jtilde.remEnergy_eq_of_d_le (sLLF_rateConstrained Jtilde) hdt1]
      change Jtilde.remEnergy (sLLF.run Jtilde) ⟨x.1, _⟩ tMinus = 0 at hrem_t0
      linarith
  have hx_act : x ∈ Jtilde.activeEVs (t 1 - 1) := by
    rw [Instance.mem_activeEVs_iff, J.restrict_a, I.powerAugmented_a]
    exact ⟨by omega, hdx⟩
  refine ⟨hx_act, ?_⟩
  rcases Instance.isOfflineFeasible_iff.mp hI with ⟨rStar, hrStar⟩
  have ht_one : 1 ≤ t 1 := one_le_thm1ThresholdTime_one hrStar hε hn h_one_le
  have hpred_lt : thm1CapSum Jtilde (t 1 - 1) < I.PMax := by
    simpa using thm1CapSum_pred_lt_of_one_le Jtilde ht1 hcap_one ht_one
  have hP_pred : I.PMax ≤ Jtilde.P (t 1 - 1) := by
    rw [J.restrict_P, I.powerAugmented_P]
    exact le_trans h_one_le (mul_le_mul_of_nonneg_left (I.PMin_le (t 1 - 1)) hε)
  have hsum_lt_P : ∑ y : { y : V // y ∈ J.infeasVtilde tMinus },
      sLLF.run Jtilde y (t 1 - 1) < Jtilde.P (t 1 - 1) := by
    rw [sum_univ_sLLF_run]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hpred_lt hP_pred)
  have hfull := sLLF_run_eq_min_of_sum_lt_P Jtilde hsum_lt_P hx_act
  have hrBar_lt : Jtilde.rBar x < Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1) := by
    by_contra hle_r
    have hmin_eq : min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1)) =
        Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1) := min_eq_right (not_lt.mp hle_r)
    rw [hmin_eq] at hfull
    have hsucc : t 1 - 1 + 1 = t 1 := by omega
    have hrem1 : Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) = 0 := by
      have h1 := Jtilde.remEnergy_succ (sLLF.run Jtilde) x (t 1 - 1)
      rw [hsucc, hfull, sub_self] at h1
      exact h1
    linarith
  rw [min_eq_left hrBar_lt.le, J.restrict_rBar]
  exact hr_ge

/-- When $P_{\max} \le \bar{r}_{\min}$ and $2 \le m$, `sLLF` cannot be infeasible on
`I.powerAugmented ε hε`. -/
theorem not_infeasible_of_PMax_le_rBarMin {V : Type*} [Fintype V]
    {I : Instance V} (hI : I.IsOfflineFeasible) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (hPMax : 0 < I.PMax) (hr : I.PMax ≤ I.rBarMin) {m : ℕ} (hm2 : 2 ≤ m)
    (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax)
    (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε)) : False := by
  classical
  rcases Instance.isOfflineFeasible_iff.mp hI with ⟨rStar, hrStar⟩
  let J := I.powerAugmented ε hε
  let tMinus := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde tMinus)
  let t := thm1ThresholdTime Jtilde tMinus I.PMax
  let T := thm1IntervalT t
  let hatT := thm1IntervalHatT t tMinus
  rcases thm1_setup_bounds hrStar hε hn hPMax (by omega) hm_le with
    ⟨ht1, hgt_pred, _, h_one_le, ht_one⟩
  have hcap_one : ((1 : ℕ) : ℝ) * I.PMax ≤ thm1CapSum Jtilde (tMinus - 1) := by
    norm_num
    exact le_trans h_one_le hgt_pred.le
  have hpred_lt : thm1CapSum Jtilde (t 1 - 1) < I.PMax := by
    simpa using thm1CapSum_pred_lt_of_one_le Jtilde ht1 hcap_one ht_one
  have hdelta := (lemma_TandD hrStar hε hn hPMax hm_le).1 1 le_rfl hm2
  let A_T1 := (J.infeasVtilde tMinus).filter (fun x ↦ I.a x ∈ T 1)
  let A_T1_tilde :=
    Finset.univ.filter (fun x : { x : V // x ∈ J.infeasVtilde tMinus } ↦ I.a x.1 ∈ T 1)
  have hrem_zero : ∀ x ∈ A_T1_tilde, Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) = 0 := by
    intro x hx
    by_contra hne0
    have hpos : 0 < Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) :=
      lt_of_le_of_ne (remEnergy_sLLF_nonneg Jtilde x (t 1)) (Ne.symm hne0)
    have hax : I.a x.1 < t 1 := by
      have hx2 := (Finset.mem_filter.mp hx).2
      dsimp only [T] at hx2
      rw [thm1IntervalT_def, Finset.mem_Ico] at hx2
      exact hx2.2
    have hact_cap := activeEV_and_rBar_lt_at_pred_t1 hI hε hn h_one_le x hax hpos
    have hcap_x_le : min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1)) ≤
        thm1CapSum Jtilde (t 1 - 1) := by
      rw [thm1CapSum_def]
      exact Finset.single_le_sum (fun y _ ↦ le_min (Jtilde.rBar_nonneg y)
        (remEnergy_sLLF_nonneg Jtilde y (t 1 - 1))) hact_cap.1
    linarith [hact_cap.2]
  have hdiff_le : energySupplied rStar A_T1 0 (t 1 - 1) -
      energySupplied (sLLF.run Jtilde) A_T1_tilde 0 (t 1 - 1) ≤ 0 := by
    have h_bij : energySupplied rStar A_T1 0 (t 1 - 1) =
        energySupplied (fun x τ ↦ rStar x.1 τ) A_T1_tilde 0 (t 1 - 1) :=
      (energySupplied_subtype_filter_eq (J.infeasVtilde tMinus) (fun x ↦ I.a x ∈ T 1) rStar 0
        (t 1 - 1)).symm
    rw [h_bij, energySupplied_def, energySupplied_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun x hx ↦ ?_
    have hrange : Finset.Icc 0 (t 1 - 1) = Finset.range (t 1) := by
      ext τ
      simp only [Finset.mem_Icc, Finset.mem_range]
      dsimp only [t, Jtilde, tMinus, J]
      omega
    have hS : (∑ τ ∈ Finset.Icc 0 (t 1 - 1), rStar x.1 τ) =
        I.e x.1 - I.remEnergy rStar x.1 (t 1) := by
      rw [hrange, I.remEnergy_def]
      ring
    have hT : (∑ τ ∈ Finset.Icc 0 (t 1 - 1), sLLF.run Jtilde x τ) =
        I.e x.1 - Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) := by
      rw [hrange, Jtilde.remEnergy_def, J.restrict_e, I.powerAugmented_e]
      ring
    rw [hS, hT, hrem_zero x hx, sub_zero]
    linarith [I.remEnergy_nonneg_of_isFeasibleSchedule hrStar x.1 (t 1)]
  have hnonneg : 0 ≤ I.PMax * ((hatT 2).card : ℝ) := by positivity
  linarith

/-- Equation `(29)` (`eq:D_bound1`): when $2 \le m$, $|\hat{T}_2| < X / \bar{r}_{\min}$. -/
theorem hatT_two_lt_X_div_rBarMin {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} (hI : I.IsOfflineFeasible) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε)) (hPMax : 0 < I.PMax)
    {m : ℕ} (hm2 : 2 ≤ m) (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax)
    {X : ℝ} (hX : 0 < X) (hDemand : ∀ i, I.e i ≤ X) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let Jtilde := J.restrict (J.infeasVtilde tMinus)
    let t := thm1ThresholdTime Jtilde tMinus I.PMax
    let hatT := thm1IntervalHatT t tMinus
    ((hatT 2).card : ℝ) < X / I.rBarMin := by
  classical
  intro J tMinus Jtilde t hatT
  let T := thm1IntervalT t
  rcases Instance.isOfflineFeasible_iff.mp hI with ⟨rStar, hrStar⟩
  rcases thm1_setup_bounds hrStar hε hn hPMax (by omega) hm_le with
    ⟨ht1, hgt_pred, _, h_one_le, ht_one⟩
  have hcap_one : ((1 : ℕ) : ℝ) * I.PMax ≤ thm1CapSum Jtilde (tMinus - 1) := by
    norm_num
    exact le_trans h_one_le hgt_pred.le
  have hpred_lt : thm1CapSum Jtilde (t 1 - 1) < I.PMax := by
    simpa using thm1CapSum_pred_lt_of_one_le Jtilde ht1 hcap_one ht_one
  have hdelta := (lemma_TandD hrStar hε hn hPMax hm_le).1 1 le_rfl hm2
  let A_T1 := (J.infeasVtilde tMinus).filter (fun x ↦ I.a x ∈ T 1)
  let A_T1_tilde :=
    Finset.univ.filter (fun x : { x : V // x ∈ J.infeasVtilde tMinus } ↦ I.a x.1 ∈ T 1)
  let S := A_T1_tilde.filter (fun x ↦ 0 < Jtilde.remEnergy (sLLF.run Jtilde) x (t 1))
  have hS_prop : ∀ x ∈ S, x ∈ Jtilde.activeEVs (t 1 - 1) ∧
      I.rBarMin ≤ min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hax : I.a x.1 < t 1 := by
      have hx2 := (Finset.mem_filter.mp hx.1).2
      dsimp only [T] at hx2
      rw [thm1IntervalT_def, Finset.mem_Ico] at hx2
      exact hx2.2
    exact activeEV_and_rBar_lt_at_pred_t1 hI hε hn h_one_le x hax hx.2
  have hS_sub : S ⊆ Jtilde.activeEVs (t 1 - 1) := fun x hx ↦ (hS_prop x hx).1
  have hS_card_lt : (S.card : ℝ) * I.rBarMin < I.PMax := by
    have hconst : ∑ _x ∈ S, I.rBarMin = (S.card : ℝ) * I.rBarMin := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (S.card : ℝ) * I.rBarMin ≤
        ∑ x ∈ S, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1)) := by
      rw [← hconst]
      exact Finset.sum_le_sum fun x hx ↦ (hS_prop x hx).2
    have h2 : ∑ x ∈ S, min (Jtilde.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) x (t 1 - 1)) ≤
        thm1CapSum Jtilde (t 1 - 1) := by
      rw [thm1CapSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun y _ _ ↦
        le_min (Jtilde.rBar_nonneg y) (remEnergy_sLLF_nonneg Jtilde y (t 1 - 1))
    linarith
  have hdiff_bound : energySupplied rStar A_T1 0 (t 1 - 1) -
      energySupplied (sLLF.run Jtilde) A_T1_tilde 0 (t 1 - 1) ≤ (S.card : ℝ) * X := by
    have h_bij : energySupplied rStar A_T1 0 (t 1 - 1) =
        energySupplied (fun x τ ↦ rStar x.1 τ) A_T1_tilde 0 (t 1 - 1) :=
      (energySupplied_subtype_filter_eq (J.infeasVtilde tMinus) (fun x ↦ I.a x ∈ T 1) rStar 0
        (t 1 - 1)).symm
    rw [h_bij, energySupplied_def, energySupplied_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ x ∈ A_T1_tilde,
        ((∑ τ ∈ Finset.Icc 0 (t 1 - 1), rStar x.1 τ) -
          ∑ τ ∈ Finset.Icc 0 (t 1 - 1), sLLF.run Jtilde x τ) ≤
          if x ∈ S then X else 0 := by
      intro x hx
      have hrange : Finset.Icc 0 (t 1 - 1) = Finset.range (t 1) := by
        ext τ
        simp only [Finset.mem_Icc, Finset.mem_range]
        dsimp only [t, Jtilde, tMinus, J]
        omega
      have hS_eq : (∑ τ ∈ Finset.Icc 0 (t 1 - 1), rStar x.1 τ) =
          I.e x.1 - I.remEnergy rStar x.1 (t 1) := by
        rw [hrange, I.remEnergy_def]
        ring
      have hT_eq : (∑ τ ∈ Finset.Icc 0 (t 1 - 1), sLLF.run Jtilde x τ) =
          I.e x.1 - Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) := by
        rw [hrange, Jtilde.remEnergy_def, J.restrict_e, I.powerAugmented_e]
        ring
      rw [hS_eq, hT_eq]
      split_ifs with hxS
      · have h1 := I.remEnergy_nonneg_of_isFeasibleSchedule hrStar x.1 (t 1)
        have hrem_le : Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) ≤ I.e x.1 := by
          have hanti := Jtilde.remEnergy_anti (sLLF_rateConstrained Jtilde) x (Nat.zero_le (t 1))
          rw [Jtilde.remEnergy_zero, J.restrict_e, I.powerAugmented_e] at hanti
          exact hanti
        have h3 := hDemand x.1
        linarith
      · have hnot_pos : ¬ (0 < Jtilde.remEnergy (sLLF.run Jtilde) x (t 1)) :=
          fun hp ↦ hxS (Finset.mem_filter.mpr ⟨hx, hp⟩)
        have hrem0 : Jtilde.remEnergy (sLLF.run Jtilde) x (t 1) = 0 :=
          le_antisymm (not_lt.mp hnot_pos) (remEnergy_sLLF_nonneg Jtilde x (t 1))
        rw [hrem0, sub_zero]
        linarith [I.remEnergy_nonneg_of_isFeasibleSchedule hrStar x.1 (t 1)]
    have hsum_ite : (∑ x ∈ A_T1_tilde, if x ∈ S then X else 0) = (S.card : ℝ) * X := by
      rw [← Finset.sum_filter]
      have hflt : A_T1_tilde.filter (fun x ↦ x ∈ S) = S := by
        ext x
        simp [S]
      rw [hflt, Finset.sum_const, nsmul_eq_mul]
    exact le_trans (Finset.sum_le_sum hterm) hsum_ite.le
  have hSX_lt : (S.card : ℝ) * X < (I.PMax / I.rBarMin) * X :=
    mul_lt_mul_of_pos_right ((lt_div_iff₀ I.rBarMin_pos).mpr hS_card_lt) hX
  have hfinal : I.PMax * ((hatT 2).card : ℝ) < I.PMax * (X / I.rBarMin) := by
    have heq : (I.PMax / I.rBarMin) * X = I.PMax * (X / I.rBarMin) := by ring
    linarith
  exact lt_of_mul_lt_mul_left hfinal hPMax.le

private theorem hatT_eq_T_add_hatT {W : Type*} [Fintype W] (J : Instance W)
    {tMinus : ℕ} (ht1 : 1 ≤ tMinus) {PMax : ℝ} (hPMax : 0 ≤ PMax)
    {k : ℕ} (hk : ((k + 1 : ℕ) : ℝ) * PMax ≤ thm1CapSum J (tMinus - 1)) :
    let t := thm1ThresholdTime J tMinus PMax
    let T := thm1IntervalT t
    let hatT := thm1IntervalHatT t tMinus
    (hatT k).card = (T (k + 1)).card + (hatT (k + 1)).card := by
  intro t T hatT
  have hmono : t k ≤ t (k + 1) := thm1ThresholdTime_mono J ht1 hPMax (Nat.le_succ k)
  have hlt : t (k + 1) < tMinus := thm1ThresholdTime_lt J ht1 hk
  dsimp only [T, hatT]
  rw [thm1IntervalHatT_def, thm1IntervalT_def, thm1IntervalHatT_def,
    Nat.card_Ico, Nat.card_Ico, Nat.card_Ico]
  simp only [Nat.add_sub_cancel]
  dsimp only [t] at hmono hlt ⊢
  omega

private theorem fib_mul_hatT_step {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar)
    {ε : ℝ} (hε : 0 ≤ 1 + ε) (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε))
    (hPMax : 0 < I.PMax) {m : ℕ} (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax)
    {j : ℕ} (hj2 : 2 ≤ j) (hjm : j + 1 ≤ m) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let hatT := thm1IntervalHatT
      (thm1ThresholdTime (J.restrict (J.infeasVtilde tMinus)) tMinus I.PMax) tMinus
    (Nat.fib (j - 1) * (hatT j).card + Nat.fib (j - 2) * (hatT (j + 1)).card ≤ (hatT 2).card) ∧
    (3 ≤ j → Nat.fib (j - 1) * (hatT j).card + Nat.fib (j - 2) * (hatT (j + 1)).card <
      (hatT 2).card) := by
  intro J tMinus hatT
  let Jtilde := J.restrict (J.infeasVtilde tMinus)
  let t := thm1ThresholdTime Jtilde tMinus I.PMax
  rcases thm1_setup_bounds hrStar hε hn hPMax (by omega) hm_le with
    ⟨ht1, hgt_pred, hm_mul, _, _⟩
  have hcap_ge : ∀ k ≤ m, ((k : ℝ) * I.PMax ≤ thm1CapSum Jtilde (tMinus - 1)) := fun k hk ↦
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hPMax.le)
      (le_trans hm_mul hgt_pred.le)
  have htandd := (lemma_TandD hrStar hε hn hPMax hm_le).2
  induction j, hj2 using Nat.le_induction with
  | base =>
    refine ⟨?_, fun h3 ↦ by omega⟩
    simp only [Nat.sub_self, Nat.fib_zero, zero_mul, add_zero, Nat.reduceSub, Nat.fib_one,
      one_mul, le_rfl]
  | succ k hk2 ih =>
    have ih' := ih (by omega)
    have hsplit : (hatT k).card = (thm1IntervalT t (k + 1)).card + (hatT (k + 1)).card :=
      hatT_eq_T_add_hatT Jtilde ht1 hPMax.le (hcap_ge (k + 1) (by omega))
    have hTD : (hatT (k + 2)).card < (thm1IntervalT t (k + 1)).card :=
      htandd (k + 1) (by omega) hjm
    have hstep : (hatT (k + 1)).card + (hatT (k + 2)).card < (hatT k).card := by omega
    have hfib_eq : Nat.fib k = Nat.fib (k - 1) + Nat.fib (k - 2) := by
      have hk_eq : k = (k - 2) + 2 := by omega
      have hk1_eq : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [hk_eq, Nat.fib_add_two]
      rw [hk1_eq, add_comm]
    have hfib_pos : 0 < Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
    have hmul_lt : Nat.fib (k - 1) * ((hatT (k + 1)).card + (hatT (k + 2)).card) <
        Nat.fib (k - 1) * (hatT k).card := Nat.mul_lt_mul_of_pos_left hstep hfib_pos
    have hlt_main :
        Nat.fib k * (hatT (k + 1)).card + Nat.fib (k - 1) * (hatT (k + 2)).card <
          (hatT 2).card := by
      calc
        Nat.fib k * (hatT (k + 1)).card + Nat.fib (k - 1) * (hatT (k + 2)).card
          = (Nat.fib (k - 1) + Nat.fib (k - 2)) * (hatT (k + 1)).card +
              Nat.fib (k - 1) * (hatT (k + 2)).card := by rw [hfib_eq]
        _ = Nat.fib (k - 1) * ((hatT (k + 1)).card + (hatT (k + 2)).card) +
              Nat.fib (k - 2) * (hatT (k + 1)).card := by ring
        _ < Nat.fib (k - 1) * (hatT k).card + Nat.fib (k - 2) * (hatT (k + 1)).card :=
            Nat.add_lt_add_right hmul_lt _
        _ ≤ (hatT 2).card := ih'.1
    exact ⟨hlt_main.le, fun _ ↦ hlt_main⟩

/-- Fibonacci inequality on suffix intervals (`3 ≤ m`, non-strict):
$f_{m-2} |\hat{T}_{m-1}| \le |\hat{T}_2|$. -/
theorem fib_mul_hatT_le_hatT_two {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar)
    {ε : ℝ} (hε : 0 ≤ 1 + ε) (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε))
    (hPMax : 0 < I.PMax) {m : ℕ} (hm3 : 3 ≤ m)
    (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let hatT := thm1IntervalHatT
      (thm1ThresholdTime (J.restrict (J.infeasVtilde tMinus)) tMinus I.PMax) tMinus
    (Nat.fib (m - 2) : ℝ) * ((hatT (m - 1)).card : ℝ) ≤ ((hatT 2).card : ℝ) := by
  have hres := (fib_mul_hatT_step hrStar hε hn hPMax hm_le (j := m - 1) (by omega) (by omega)).1
  have hm_sub : m - 1 - 1 = m - 2 := by omega
  rw [hm_sub] at hres
  have h1 := le_trans (Nat.le_add_right _ _) hres
  dsimp only
  exact_mod_cast h1

/-- Strict Fibonacci inequality on suffix intervals (`4 ≤ m`):
$f_{m-2} |\hat{T}_{m-1}| < |\hat{T}_2|$. -/
theorem fib_mul_hatT_lt_hatT_two {V : Type*} [Fintype V] [DecidableEq V]
    {I : Instance V} {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar)
    {ε : ℝ} (hε : 0 ≤ 1 + ε) (hn : ¬ sLLF.IsFeasibleOn (I.powerAugmented ε hε))
    (hPMax : 0 < I.PMax) {m : ℕ} (hm4 : 4 ≤ m)
    (hm_le : (m : ℝ) ≤ (1 + ε) * I.PMin / I.PMax) :
    let J := I.powerAugmented ε hε
    let tMinus := J.earliestNegTime hn
    let hatT := thm1IntervalHatT
      (thm1ThresholdTime (J.restrict (J.infeasVtilde tMinus)) tMinus I.PMax) tMinus
    (Nat.fib (m - 2) : ℝ) * ((hatT (m - 1)).card : ℝ) < ((hatT 2).card : ℝ) := by
  have hres :=
    (fib_mul_hatT_step hrStar hε hn hPMax hm_le (j := m - 1) (by omega) (by omega)).2 (by omega)
  have hm_sub : m - 1 - 1 = m - 2 := by omega
  rw [hm_sub] at hres
  have h1 := lt_of_le_of_lt (Nat.le_add_right _ _) hres
  dsimp only
  exact_mod_cast h1

/-- Arrival-spacing lower bound: if a nonempty subset `B` of EVs arrives inside `[tLo, tMinus)`
with pairwise arrival separation strictly exceeding `N`, then `(|B| - 1) * N + 1 ≤ tMinus - tLo`.
-/
theorem card_arrivals_lower_bound {W : Type*} (I : Instance W) (N : ℝ)
    {tLo tMinus : ℕ} {B : Finset W} (hB_ne : B.Nonempty)
    (hB_bounds : ∀ i ∈ B, tLo ≤ I.a i ∧ I.a i < tMinus)
    (hB_sep : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|) :
    ((B.card : ℝ) - 1) * N + 1 ≤ ((Finset.Ico tLo tMinus).card : ℝ) := by
  classical
  have hmain : ∀ n (B : Finset W) (tLo : ℕ), B.card = n → B.Nonempty →
      (∀ i ∈ B, tLo ≤ I.a i ∧ I.a i < tMinus) →
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → N < |(I.a i : ℝ) - (I.a j : ℝ)|) →
      ((B.card : ℝ) - 1) * N + 1 ≤ ((Finset.Ico tLo tMinus).card : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B tLo hcard hne hbd hsep
      rcases Finset.exists_min_image B I.a hne with ⟨i₀, hi₀, hmin⟩
      let B' := B.erase i₀
      by_cases hB' : B'.Nonempty
      · rcases Finset.exists_min_image B' I.a hB' with ⟨i₁, hi₁, hmin'⟩
        have hi₁B : i₁ ∈ B := Finset.erase_subset i₀ B hi₁
        have hne_i : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁).1.symm
        have hle_a : I.a i₀ ≤ I.a i₁ := hmin i₁ hi₁B
        have hsep_pair : N < |(I.a i₀ : ℝ) - (I.a i₁ : ℝ)| := hsep i₀ hi₀ i₁ hi₁B hne_i
        have habs : |(I.a i₀ : ℝ) - (I.a i₁ : ℝ)| = (I.a i₁ : ℝ) - (I.a i₀ : ℝ) := by
          rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle_a))]
          ring
        have hcard_lt : B'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hi₀
        have hcard_add : B'.card + 1 = B.card := Finset.card_erase_add_one hi₀
        have hih := ih B'.card hcard_lt B' (I.a i₁) rfl hB'
          (fun j hj ↦ ⟨hmin' j hj, (hbd j (Finset.erase_subset i₀ B hj)).2⟩)
          (fun x hx y hy hxy ↦ hsep x (Finset.erase_subset i₀ B hx) y
            (Finset.erase_subset i₀ B hy) hxy)
        have hbd0 := hbd i₀ hi₀
        have hbd1 := hbd i₁ hi₁B
        have hico1 : ((Finset.Ico (I.a i₁) tMinus).card : ℝ) = (tMinus : ℝ) - (I.a i₁ : ℝ) := by
          rw [Nat.card_Ico, Nat.cast_sub hbd1.2.le]
        have hico0 : ((Finset.Ico tLo tMinus).card : ℝ) = (tMinus : ℝ) - (tLo : ℝ) := by
          rw [Nat.card_Ico, Nat.cast_sub (le_trans hbd0.1 hbd0.2.le)]
        have hcard_eq : (B.card : ℝ) - 1 = (B'.card : ℝ) := by
          have : (B.card : ℝ) = (B'.card : ℝ) + 1 := by exact_mod_cast hcard_add.symm
          linarith
        have hlo_le : (tLo : ℝ) ≤ (I.a i₀ : ℝ) := Nat.cast_le.mpr hbd0.1
        rw [hico1] at hih
        rw [hico0, hcard_eq]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hB'
        have hcard1 : B.card = 1 := by
          have := Finset.card_erase_add_one hi₀
          change B'.card + 1 = B.card at this
          rw [hB', Finset.card_empty] at this
          exact this.symm
        have hbd0 := hbd i₀ hi₀
        have hico : 1 ≤ tMinus - tLo := by omega
        rw [hcard1, Nat.card_Ico]
        norm_num
        exact_mod_cast hico
  exact hmain B.card B tLo rfl hB_ne hB_bounds hB_sep

end Lemma3AndBounds

end Papers.arxiv_2102_08610
