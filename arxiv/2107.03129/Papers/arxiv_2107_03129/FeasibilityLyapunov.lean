module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Natasa Krejic, Benedetta
   Morini, Simone Rebegoldi, "A stochastic first-order trust-region method with inexact
   restoration for finite-sum minimization", arXiv:2107.03129 (v3),
   https://arxiv.org/abs/2107.03129. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03129.Assumptions
public import Papers.arxiv_2107_03129.Trajectory

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# SIRTR Feasibility, Penalty Bounds, Index Partition, Lyapunov Decrease, and Radius Convergence

Feasibility preservation, penalty parameter positivity/monotonicity/lower bound, boundary
counterexample for `(3.21)` (``), index-set partition, actual-reduction
lower bounds, Lyapunov function sufficient decrease, and trust-region radius convergence for
`arXiv:2107.03129v3` (Bellavia, Krejić, Morini, Rebegoldi, 2022).

## Main declarations

* `Papers.arxiv_2107_03129.feas_bis`: global infeasibility contraction
  `h(\widetilde{N}_{k+1}) ≤ r h(N_k)`.
* `Papers.arxiv_2107_03129.theta_pos_and_le_theta0`,
  `Papers.arxiv_2107_03129.theta_lt_one`,
  `Papers.arxiv_2107_03129.thetaLow_le_theta`,
  `Papers.arxiv_2107_03129.thetaLow_h_one_le_theta`,
  `Papers.arxiv_2107_03129.thetaLow_eq_3_21_counterexample`: penalty sequence properties and
  counterexample to the literal fractional formula in `(3.21)` (``) without
  `min θ₀`.
* `Papers.arxiv_2107_03129.idxI1_disjoint_idxI2`,
  `Papers.arxiv_2107_03129.mem_idxI1_or_idxI2`,
  `Papers.arxiv_2107_03129.sample_card_lt_of_mem_idxI1`,
  `Papers.arxiv_2107_03129.sample_card_eq_N_of_mem_idxI2`,
  `Papers.arxiv_2107_03129.nTilde_eq_N_of_mem_idxI2`,
  `Papers.arxiv_2107_03129.trialSample_card_eq_N_of_mem_idxI2`: disjoint partition of
  iteration indices into `ℐ₁` and `ℐ₂` and associated sample-size characterizations.
* `Papers.arxiv_2107_03129.aredRed_ge_of_succ_idxI1`,
  `Papers.arxiv_2107_03129.aredRed_ge_of_succ_idxI2`: actual-reduction lower bounds on
  successful iterations.
* `Papers.arxiv_2107_03129.lyapunovShift_nonneg`,
  `Papers.arxiv_2107_03129.exists_lyapunov_shift`,
  `Papers.arxiv_2107_03129.lyapunovFun_ge_mul_h`,
  `Papers.arxiv_2107_03129.lyapunovFun_nonneg`,
  `Papers.arxiv_2107_03129.lyapunovFun_diff_eq`,
  `Papers.arxiv_2107_03129.lyapunovFun_succ_diff_le`,
  `Papers.arxiv_2107_03129.lyapunovFun_unsucc_diff_le`,
  `Papers.arxiv_2107_03129.lyapunovFun_diff_unsucc_le`,
  `Papers.arxiv_2107_03129.lyapunovFun_diff_succ_idxI1_le`,
  `Papers.arxiv_2107_03129.lyapunovFun_diff_succ_idxI2_le`: Lyapunov shift, nonnegativity,
  and one-step difference bounds.
* `Papers.arxiv_2107_03129.lyapunovMinWeight`, `Papers.arxiv_2107_03129.lyapunovWeight`,
  `Papers.arxiv_2107_03129.lyapunovSigma`, `Papers.arxiv_2107_03129.lyapunovSigma_pos`,
  `Papers.arxiv_2107_03129.lyapunov_decrease_of_weight`,
  `Papers.arxiv_2107_03129.exists_lyapunov_decrease`,
  `Papers.arxiv_2107_03129.literal_sigma_choice_neg`: admissible Lyapunov weights, positive
  decrease rate `σ`, sign remark on literal `(3.37)` (``), and sufficient
  decrease.
* `Papers.arxiv_2107_03129.summable_radius_sq`,
  `Papers.arxiv_2107_03129.radius_tendsto_zero`: square-summability and convergence to zero
  of the trust-region radius sequence `{δ_k}`.

## Source correspondence

From `SIRTR_arxiv_v3.tex` (`arXiv:2107.03129v3`):
* `Lemma 3.1` (``, `(3.18)` ``, `L494–500`): `feas_bis`.
* `Lemma 3.3` (``, `L543–594`), `(3.21)` (``, `L591`):
  `theta_pos_and_le_theta0`, `theta_lt_one`, `thetaLow_le_theta`, `thetaLow_h_one_le_theta`,
  `thetaLow_eq_3_21_counterexample`.
* `(3.22)`–`(3.23)` (``–``, `L601–609`) and `Lemma 3.4` (``,
  `(3.24)` ``, `(3.25)` ``, `L611–655`): index partition lemmas,
  `aredRed_ge_of_succ_idxI1`, `aredRed_ge_of_succ_idxI2`.
* `Definition 3.5` (``, `L668–675`), `(3.26)`–`(3.31)` (``–
  ``, `L660–704`), and `Lemma 3.6` (`(3.32)`–`(3.34)`
  ``, ``, ``, `L709–736`):
  `lyapunovShift_nonneg`, `exists_lyapunov_shift`, `lyapunovFun_ge_mul_h`, `lyapunovFun_nonneg`,
  `lyapunovFun_diff_eq`, `lyapunovFun_succ_diff_le`, `lyapunovFun_unsucc_diff_le`,
  `lyapunovFun_diff_unsucc_le`, `lyapunovFun_diff_succ_idxI1_le`,
  `lyapunovFun_diff_succ_idxI2_le`.
* `Theorem 3.7` (``, `(3.35)` ``, `(3.36)` ``,
  `(3.37)` ``, `L743–764`): `lyapunovMinWeight`, `lyapunovMinWeight_mem_Ioo`,
  `lyapunovWeight`, `lyapunovWeight_mem_Ioo`, `lyapunovWeight_mem_unit_Ioo`, `lyapunovSigma`,
  `lyapunovSigma_pos`, `lyapunov_decrease_of_weight`, `exists_lyapunov_decrease`,
  `literal_sigma_choice_neg`.
* `Theorem 3.8` (``, `L766–785`): `summable_radius_sq`,
  `radius_tendsto_zero`.

## Formalization notes

* `(3.21)` (`L591`, ``) omits `min θ₀` from the lower bound `\underline{θ}`;
  `thetaLow_eq_3_21_counterexample` constructs a genuine non-degenerate trajectory via
  `mkSIRTRTrajectory` where `θ_1 = θ₀` lies strictly below the fractional formula
  `(1 - η)(1 - r)\underline{h} / (2κ_φ + \overline{h})`.
* `(3.37)` (`L760`, ``) writes `σ = min {χ₁, χ₂, χ₃}` without negating the
  three strictly negative coefficients `χ₁, χ₂, χ₃` of `Lemma 3.6` (`L714–724`);
  `literal_sigma_choice_neg` records that `min χ₁ (min χ₂ χ₃) < 0` for every admissible `v`,
  while `lyapunovSigma` defines `σ = min (-χ₁) (min (-χ₂) (-χ₃)) > 0`.
-/

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2107_03129

public section

/-! ### Global feasibility contraction -/

section Feasibility

/-- Any current sample subset of cardinality `N` equals `Finset.univ`. -/
theorem sample_eq_univ_of_card_eq {E : Type*} {N : ℕ} {tr : SIRTRTrajectory E N} {k : ℕ}
    (hcard : (tr.sample k).card = N) :
    tr.sample k = Finset.univ :=
  Finset.eq_univ_of_card (tr.sample k) (by simpa using hcard)

/-- Any trial sample subset of cardinality `N` equals `Finset.univ`. -/
theorem trialSample_eq_univ_of_card_eq {E : Type*} {N : ℕ} {tr : SIRTRTrajectory E N} {k : ℕ}
    (hcard : (tr.trialSample k).card = N) :
    tr.trialSample k = Finset.univ :=
  Finset.eq_univ_of_card (tr.trialSample k) (by simpa using hcard)

/-- Global infeasibility contraction along every iteration of an SIRTR trajectory. -/
theorem feas_bis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    (htr : IsSIRTRTrajectory alg tr) :
    ∀ k : ℕ, alg.h (tr.nTilde k) ≤ alg.r * alg.h (tr.sample k).card := by
  intro k
  induction k with
  | zero => exact (htr.step1_succ (k := 0) trivial).2.2
  | succ k ih =>
    cases hs : tr.succ k
    · rw [htr.step1_unsucc hs, (htr.step5_unsucc hs).2.1]
      exact ih
    · exact (htr.step1_succ (k := k + 1) hs).2.2

end Feasibility

/-! ### Penalty parameter bounds and boundary counterexample -/

section PenaltyBounds

private lemma subsample_sub_linearModel_eq_of_card_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} (htr : IsSIRTRTrajectory alg tr) {k : ℕ}
    (hNk : (tr.sample k).card = N) :
    subsampleObj alg.φ (tr.sample k) (tr.x k) -
        linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
          (tr.grad k) (trStep (tr.radius k) (tr.grad k)) =
      tr.radius k * ‖tr.grad k‖ := by
  have hNt : (tr.trialSample k).card = N := htr.trialSample_card_eq_of_sample_card_eq hNk
  rw [sample_eq_univ_of_card_eq hNk, trialSample_eq_univ_of_card_eq hNt, linearModel_apply,
    inner_grad_trStep]
  ring

private lemma theta_succ_eq_of_sample_card_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr) {k : ℕ}
    (hNk : (tr.sample k).card = N) (hθk : 0 < tr.theta k) :
    tr.theta (k + 1) = tr.theta k := by
  have hnTN : tr.nTilde k = N := by
    have hle := htr.sample_card_le_nTilde k
    omega
  have hdiff : alg.h (tr.sample k).card - alg.h (tr.nTilde k) = 0 := by
    rw [hNk, hnTN, sub_self]
  have hrad : 0 ≤ tr.radius k * ‖tr.grad k‖ :=
    mul_nonneg (htr.radius_pos hw k).le (norm_nonneg _)
  have hmod : 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) -
      linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
        (tr.grad k) (trStep (tr.radius k) (tr.grad k)) := by
    rw [subsample_sub_linearModel_eq_of_card_eq htr hNk]
    exact hrad
  rw [htr.theta_succ k, nextTheta_def, hdiff]
  rw [ite_eq_left_iff.2]
  intro hneg
  exfalso
  apply hneg
  simp only [mul_zero, add_zero]
  exact mul_nonneg hθk.le hmod

private lemma nextTheta_denom_pos {η θ fNk mk hNk hNt : ℝ} (hη : η < 1) (hθ : 0 < θ)
    (hdiff : 0 < hNk - hNt)
    (hcond : ¬ (θ * (fNk - mk) + (1 - θ) * (hNk - hNt) ≥ η * (hNk - hNt))) :
    0 < mk - fNk + hNk - hNt ∧ (1 - η) * (hNk - hNt) < θ * (mk - fNk + hNk - hNt) := by
  have hlt : θ * (fNk - mk) + (1 - θ) * (hNk - hNt) < η * (hNk - hNt) := lt_of_not_ge hcond
  have h1 : θ * (fNk - mk - (hNk - hNt)) < (η - 1) * (hNk - hNt) := by linarith
  have hneg : θ * (fNk - mk - (hNk - hNt)) < 0 :=
    h1.trans (mul_neg_of_neg_of_pos (sub_neg.2 hη) hdiff)
  have hfac : fNk - mk - (hNk - hNt) < 0 :=
    (mul_neg_iff.1 hneg).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hθ.not_gt)
  exact ⟨by linarith, by linarith⟩

/-- Positivity, uniform upper bound `θ₀`, monotonicity, and predicted-reduction lower bound for
the penalty parameter sequence. -/
theorem theta_pos_and_le_theta0 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr) :
    ∀ k : ℕ, 0 < tr.theta k ∧ tr.theta k ≤ alg.θ₀ ∧ tr.theta (k + 1) ≤ tr.theta k ∧
      alg.η * (alg.h (tr.sample k).card - alg.h (tr.nTilde k)) ≤
        predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
          (tr.grad k) (tr.radius k) (tr.theta (k + 1)) := by
  have hbase : ∀ k : ℕ, 0 < tr.theta k ∧ tr.theta k ≤ alg.θ₀ := by
    intro k
    induction k with
    | zero =>
      rw [htr.theta_zero]
      exact ⟨hw.θ₀_pos, le_rfl⟩
    | succ k ih =>
      rcases ih with ⟨hθpos, hθle⟩
      rcases Nat.eq_or_lt_of_le (IsSIRTRTrajectory.sample_card_le tr k) with hNkN | hNklt
      · rw [theta_succ_eq_of_sample_card_eq hw htr hNkN hθpos]
        exact ⟨hθpos, hθle⟩
      · have hhpos : 0 < alg.h (tr.sample k).card :=
          hw.h_measure.pos_of_lt (htr.sample_card_pos hw k) hNklt
        have hfeas : alg.h (tr.nTilde k) ≤ alg.r * alg.h (tr.sample k).card := feas_bis htr k
        have hdiff_pos : 0 < alg.h (tr.sample k).card - alg.h (tr.nTilde k) := by
          have := mul_lt_of_lt_one_left hhpos hw.r_lt_one
          linarith
        rw [htr.theta_succ k, nextTheta_def]
        split_ifs with hcond
        · exact ⟨hθpos, hθle⟩
        · rcases nextTheta_denom_pos hw.η_lt_one hθpos hdiff_pos hcond with ⟨hden, hmul⟩
          have hnum : 0 < (1 - alg.η) * (alg.h (tr.sample k).card - alg.h (tr.nTilde k)) :=
            mul_pos (sub_pos.2 hw.η_lt_one) hdiff_pos
          exact ⟨div_pos hnum hden, le_trans (le_of_lt ((div_lt_iff₀ hden).2 hmul)) hθle⟩
  intro k
  rcases hbase k with ⟨hθpos, hθle⟩
  set fNk := subsampleObj alg.φ (tr.sample k) (tr.x k)
  set mk := linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
    (tr.grad k) (trStep (tr.radius k) (tr.grad k))
  set hNk := alg.h (tr.sample k).card
  set hNt := alg.h (tr.nTilde k)
  rcases Nat.eq_or_lt_of_le (IsSIRTRTrajectory.sample_card_le tr k) with hNkN | hNklt
  · have heq := theta_succ_eq_of_sample_card_eq hw htr hNkN hθpos
    have hnTN : tr.nTilde k = N := by
      have hle := htr.sample_card_le_nTilde k
      omega
    have hdiff : hNk - hNt = 0 := by simp [hNk, hNt, hNkN, hnTN]
    have hmod : 0 ≤ fNk - mk := by
      change 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) -
        linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
          (tr.grad k) (trStep (tr.radius k) (tr.grad k))
      rw [subsample_sub_linearModel_eq_of_card_eq htr hNkN]
      exact mul_nonneg (htr.radius_pos hw k).le (norm_nonneg _)
    refine ⟨hθpos, hθle, heq.le, ?_⟩
    rw [predRed_def, heq, hdiff, mul_zero, mul_zero, add_zero]
    exact mul_nonneg hθpos.le hmod
  · have hhpos : 0 < hNk := hw.h_measure.pos_of_lt (htr.sample_card_pos hw k) hNklt
    have hfeas : hNt ≤ alg.r * hNk := feas_bis htr k
    have hdiff_pos : 0 < hNk - hNt := by
      have := mul_lt_of_lt_one_left hhpos hw.r_lt_one
      linarith
    refine ⟨hθpos, hθle, ?_⟩
    rw [htr.theta_succ k, nextTheta_def, predRed_def]
    split_ifs with hcond
    · exact ⟨le_rfl, hcond⟩
    · rcases nextTheta_denom_pos hw.η_lt_one hθpos hdiff_pos hcond with ⟨hden, hmul⟩
      refine ⟨(div_le_iff₀ hden).2 hmul.le, ?_⟩
      set t1 := ((1 - alg.η) * (hNk - hNt)) / (mk - fNk + hNk - hNt)
      have ht1_mul : t1 * (mk - fNk + hNk - hNt) = (1 - alg.η) * (hNk - hNt) :=
        div_mul_cancel₀ _ hden.ne'
      linarith

/-- Every penalty parameter along an SIRTR trajectory is strictly less than `1`. -/
theorem theta_lt_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    tr.theta k < 1 :=
  lt_of_le_of_lt (theta_pos_and_le_theta0 hw htr k).2.1 hw.θ₀_lt_one

/-- Uniform positive lower bound `thetaLow ≤ tr.theta k` given any upper bound `hHigh` on `alg.h`
over `{1, ..., N}`. -/
theorem thetaLow_le_theta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {Ω : Set E} {fLow fUp hHigh : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh) :
    ∀ k : ℕ, thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp) ≤ tr.theta k := by
  intro k
  induction k with
  | zero =>
    rw [htr.theta_zero, thetaLow_def]
    exact min_le_left _ _
  | succ k ih =>
    have hθpos : 0 < tr.theta k := (theta_pos_and_le_theta0 hw htr k).1
    rcases Nat.eq_or_lt_of_le (IsSIRTRTrajectory.sample_card_le tr k) with hNkN | hNklt
    · rw [theta_succ_eq_of_sample_card_eq hw htr hNkN hθpos]
      exact ih
    · set fNk := subsampleObj alg.φ (tr.sample k) (tr.x k)
      set mk := linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
        (tr.grad k) (trStep (tr.radius k) (tr.grad k))
      set hNk := alg.h (tr.sample k).card
      set hNt := alg.h (tr.nTilde k)
      rw [htr.theta_succ k, nextTheta_def]
      split_ifs with hcond
      · exact ih
      · have hhLow_le : alg.hLow ≤ hNk := hw.hLow_le (htr.sample_card_pos hw k) hNklt
        have hfeas : hNt ≤ alg.r * hNk := feas_bis htr k
        have hdiff_ge : (1 - alg.r) * alg.hLow ≤ hNk - hNt := by
          have : (1 - alg.r) * alg.hLow ≤ (1 - alg.r) * hNk :=
            mul_le_mul_of_nonneg_left hhLow_le (sub_pos.2 hw.r_lt_one).le
          linarith
        have hdiff_pos : 0 < hNk - hNt :=
          lt_of_lt_of_le (mul_pos (sub_pos.2 hw.r_lt_one) hw.hLow_pos) hdiff_ge
        have hden_pos := (nextTheta_denom_pos hw.η_lt_one hθpos hdiff_pos hcond).1
        have hxΩ : tr.x k ∈ Ω := by
          have hb' := hb
          rw [hasSubsampledBounded_def] at hb'
          exact hb'.2 k
        have hft_abs := hb.abs_le_kappaPhi (htr.trialSample_nonempty k) hxΩ
        have hfk_abs := hb.abs_le_kappaPhi (htr.sample_nonempty hw k) hxΩ
        have hmk_le : mk ≤ subsampleObj alg.φ (tr.trialSample k) (tr.x k) := by
          simp only [mk, linearModel_apply, inner_grad_trStep]
          have hrad : 0 ≤ tr.radius k * ‖tr.grad k‖ :=
            mul_nonneg (htr.radius_pos hw k).le (norm_nonneg _)
          linarith
        have hmk_sub_le : mk - fNk ≤ 2 * kappaPhi fLow fUp := by
          linarith [(abs_le.1 hft_abs).2, (abs_le.1 hfk_abs).1]
        have hnT_bounds := htr.sample_card_le_nTilde k
        have hNt_nonneg : 0 ≤ hNt := hw.h_measure.nonneg
          (le_trans (htr.sample_card_pos hw k) hnT_bounds.1) hnT_bounds.2
        have hNk_le : hNk ≤ hHigh := hhHigh (tr.sample k).card
          (htr.sample_card_pos hw k) (IsSIRTRTrajectory.sample_card_le tr k)
        have hden_le : mk - fNk + hNk - hNt ≤ 2 * kappaPhi fLow fUp + hHigh := by linarith
        have hnum_le : (1 - alg.η) * (1 - alg.r) * alg.hLow ≤ (1 - alg.η) * (hNk - hNt) := by
          have := mul_le_mul_of_nonneg_left hdiff_ge (sub_pos.2 hw.η_lt_one).le
          linarith
        have hnum_pos : 0 < (1 - alg.η) * (1 - alg.r) * alg.hLow :=
          mul_pos (mul_pos (sub_pos.2 hw.η_lt_one) (sub_pos.2 hw.r_lt_one)) hw.hLow_pos
        have hbig_pos : 0 < 2 * kappaPhi fLow fUp + hHigh := lt_of_lt_of_le hden_pos hden_le
        have hfrac1 := div_le_div_of_nonneg_right hnum_le hbig_pos.le
        have hfrac2 := div_le_div_of_nonneg_left (le_trans hnum_pos.le hnum_le) hden_pos hden_le
        rw [thetaLow_def]
        exact le_trans (min_le_right _ _) (le_trans hfrac1 hfrac2)

/-- Specialization of `thetaLow_le_theta` using `hHigh = alg.h 1`. -/
theorem thetaLow_h_one_le_theta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {Ω : Set E} {fLow fUp : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp) :
    ∀ k : ℕ, thetaLow alg.θ₀ alg.η alg.r alg.hLow (alg.h 1) (kappaPhi fLow fUp) ≤
      tr.theta k :=
  thetaLow_le_theta hw htr hb (fun _ hM0 hMN ↦ hw.h_measure.le_h_one hM0 hMN)

/-- Counterexample showing that the literal fractional penalty lower bound without `min θ₀` fails
when `θ₀` starts below `(1 - η)(1 - r)\underline{h} / (2κ_φ + \overline{h})`, realized via
`mkSIRTRTrajectory` on the smooth finite-sum objective `φ_i(x) = arctan x` with strictly nonzero
gradients at every step. -/
theorem thetaLow_eq_3_21_counterexample :
    ∃ (alg : SIRTRAlgorithm ℝ 2) (tr : SIRTRTrajectory ℝ 2) (fLow fUp hHigh : ℝ),
      alg.WellPosed ∧
      IsSIRTRTrajectory alg tr ∧
      HasSubsampledBounded alg.φ tr.x Set.univ fLow fUp ∧
      HasComponentLipschitzGrad alg.φ (fun _ ↦ 1) ∧
      HasBoundedGradNorm tr 1 ∧
      (∀ k : ℕ, tr.grad k ≠ 0) ∧
      (∀ M, 0 < M → M ≤ 2 → alg.h M ≤ hHigh) ∧
      tr.theta 1 = alg.θ₀ ∧
      tr.theta 1 <
        (1 - alg.η) * (1 - alg.r) * alg.hLow / (2 * kappaPhi fLow fUp + hHigh) := by
  let alg : SIRTRAlgorithm ℝ 2 :=
    { φ := fun _ x ↦ Real.arctan x
      h := stdInfeas 2
      hLow := 1 / 2
      x₀ := 0
      sample₀ := Finset.univ
      θ₀ := 1 / 30
      Δ₀ := 1
      ΔMax := 2
      γ := 2
      r := 1 / 2
      η := 1 / 4
      μ := 1
      η₂ := 1 }
  have hm : IsInfeasibilityMeasure 2 alg.h := isInfeasibilityMeasure_stdInfeas (by norm_num)
  have hw : alg.WellPosed := by
    rw [SIRTRAlgorithm.wellPosed_def]
    refine ⟨hm, ⟨by norm_num, ?_⟩, Finset.univ_nonempty, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, by norm_num, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    intro M hM0 hM2
    have hM1 : M = 1 := by omega
    subst hM1
    simp [alg, stdInfeas_apply]
    norm_num
  have hsub : ∀ {I : Finset (Fin 2)}, I.Nonempty → ∀ y : ℝ,
      subsampleObj alg.φ I y = Real.arctan y := by
    intro I hI y
    rw [subsampleObj_apply]
    have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hI).ne'
    have hsum : ∑ i ∈ I, alg.φ i y = (I.card : ℝ) * Real.arctan y := by
      simp [alg, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ hcard]
  let tr : SIRTRTrajectory ℝ 2 :=
    mkSIRTRTrajectory alg (fun _ _ _ ↦ 2) (fun _ _ _ _ ↦ Finset.univ)
      (fun _ _ _ _ ↦ Finset.univ)
  have htr : IsSIRTRTrajectory alg tr := by
    refine isSIRTRTrajectory_mkSIRTRTrajectory alg hw _ ?_ _ ?_ ?_ _ ?_
    · intro _ _ I hI
      have hcard : I.card ≤ 2 := by simpa using Finset.card_le_univ I
      have hhI : 0 ≤ alg.h I.card := hm.nonneg (Finset.card_pos.2 hI) hcard
      refine ⟨hcard, le_rfl, ?_⟩
      rw [hm.h_N_eq_zero]
      exact mul_nonneg hw.r_pos.le hhI
    · intro _ _ _ _ _ _ _
      exact Finset.univ_nonempty
    · intro _ _ nT δ hnT1 hnT2 _
      have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
      rw [hcard, hm.h_N_eq_zero]
      have hhnT : 0 ≤ alg.h nT := hm.nonneg hnT1 hnT2
      have hμ : 0 ≤ alg.μ * δ ^ 2 := mul_nonneg hw.μ_pos.le (sq_nonneg _)
      linarith
    · intro _ _ _ _ _ _
      exact Finset.univ_nonempty
  have hb : HasSubsampledBounded alg.φ tr.x Set.univ (-2) 2 := by
    rw [hasSubsampledBounded_def]
    refine ⟨fun I hI y _ ↦ ?_, fun _ ↦ mem_univ _⟩
    rw [hsub hI y]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan y],
      by linarith [Real.arctan_lt_pi_div_two y]⟩
  have hgrad_arctan : ∀ x : ℝ, gradient Real.arctan x = (1 + x ^ 2)⁻¹ := fun x ↦ by
    rw [gradient_eq_deriv', (Real.hasDerivAt_arctan' x).deriv]
  have hLip : HasComponentLipschitzGrad alg.φ (fun _ ↦ 1) := by
    rw [hasComponentLipschitzGrad_iff]
    intro i
    have hphi : alg.φ i = Real.arctan := rfl
    rw [hphi, funext hgrad_arctan, TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ (Real.hasDerivAt_arctan' x).hasGradientAt'.hasFDerivAt,
      fun x y ↦ ?_⟩
    have hdx : 0 < 1 + x ^ 2 := by positivity
    have hdy : 0 < 1 + y ^ 2 := by positivity
    have hdiff : (1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹ =
        -(x - y) * (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
      field_simp [hdx.ne', hdy.ne']
      ring
    have hbound : |x + y| ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
      have h2x : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
      have h2y : 2 * |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
      have h1x : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
      have h1y : 1 ≤ 1 + y ^ 2 := by linarith [sq_nonneg y]
      have hmx : |x| ≤ (1 + x ^ 2) * (1 + y ^ 2) / 2 := by nlinarith
      have hmy : |y| ≤ (1 + x ^ 2) * (1 + y ^ 2) / 2 := by nlinarith
      exact (abs_add_le x y).trans (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_div, abs_mul, abs_neg,
      abs_of_pos (mul_pos hdx hdy), div_eq_mul_inv, mul_assoc, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (div_le_one_of_le₀ hbound (mul_pos hdx hdy).le)
  have hgrad_val : ∀ k : ℕ, tr.grad k = (1 + (tr.x k) ^ 2)⁻¹ := by
    intro k
    rw [htr.grad_eq k]
    have hfn : subsampleObj alg.φ (tr.gradSample k) = Real.arctan :=
      funext (hsub (htr.gradSample_nonempty k))
    rw [hfn, hgrad_arctan]
  have hgnorm : HasBoundedGradNorm tr 1 := by
    rw [hasBoundedGradNorm_def]
    refine ⟨zero_lt_one, fun k ↦ ?_⟩
    rw [hgrad_val k, Real.norm_eq_abs]
    have hden : 1 ≤ 1 + (tr.x k) ^ 2 := by linarith [sq_nonneg (tr.x k)]
    have hpos : 0 < (1 + (tr.x k) ^ 2)⁻¹ := by positivity
    rw [abs_of_pos hpos]
    exact inv_le_one_of_one_le₀ hden
  have hgne : ∀ k : ℕ, tr.grad k ≠ 0 := by
    intro k
    rw [hgrad_val k]
    positivity
  have hhHigh : ∀ M, 0 < M → M ≤ 2 → alg.h M ≤ (1 / 2 : ℝ) := by
    intro M hM0 hM2
    have hM12 : M = 1 ∨ M = 2 := by omega
    rcases hM12 with rfl | rfl
    · simp [alg, stdInfeas_apply]
      norm_num
    · simp [alg, stdInfeas_apply]
  have hθ1 : tr.theta 1 = alg.θ₀ := by
    have hN0 : (tr.sample 0).card = 2 := by
      rw [htr.sample_zero]
      simp [alg]
    have hθ0 : 0 < tr.theta 0 := by
      rw [htr.theta_zero]
      exact hw.θ₀_pos
    rw [theta_succ_eq_of_sample_card_eq hw htr hN0 hθ0, htr.theta_zero]
  refine ⟨alg, tr, -2, 2, 1 / 2, hw, htr, hb, hLip, hgnorm, hgne, hhHigh, hθ1, ?_⟩
  rw [hθ1]
  simp only [alg, kappaPhi_apply]
  norm_num

end PenaltyBounds

/-! ### Iteration index partition -/

section IndexPartition

/-- Index sets `ℐ₁` and `ℐ₂` are disjoint. -/
theorem idxI1_disjoint_idxI2 {E : Type*} {N : ℕ} (tr : SIRTRTrajectory E N) :
    Disjoint (idxI1 tr) (idxI2 tr) := by
  refine Set.disjoint_left.2 fun k hk1 hk2 ↦ ?_
  rw [mem_idxI1] at hk1
  rw [mem_idxI2] at hk2
  omega

/-- Every iteration index belongs to `ℐ₁` or `ℐ₂`. -/
theorem mem_idxI1_or_idxI2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    k ∈ idxI1 tr ∨ k ∈ idxI2 tr := by
  rcases lt_or_eq_of_le (htr.sample_card_le_nTilde k).1 with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr heq

/-- Every index in `ℐ₁` has strictly sub-full current sample size `N_k < N`. -/
theorem sample_card_lt_of_mem_idxI1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    (htr : IsSIRTRTrajectory alg tr) {k : ℕ} (hk : k ∈ idxI1 tr) :
    (tr.sample k).card < N := by
  have hle := (htr.sample_card_le_nTilde k).2
  rw [mem_idxI1] at hk
  omega

/-- Every index in `ℐ₂` has full current sample size `N_k = N`. -/
theorem sample_card_eq_N_of_mem_idxI2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr) {k : ℕ} (hk : k ∈ idxI2 tr) :
    (tr.sample k).card = N := by
  rw [mem_idxI2] at hk
  have hfeas := feas_bis htr k
  rw [← hk] at hfeas
  have hh_nonneg : 0 ≤ alg.h (tr.sample k).card :=
    hw.h_measure.nonneg (htr.sample_card_pos hw k) (IsSIRTRTrajectory.sample_card_le tr k)
  have hh_zero : alg.h (tr.sample k).card = 0 := by
    have hr := hw.r_lt_one
    nlinarith
  exact (hw.h_measure.eq_N_iff (htr.sample_card_pos hw k)
    (IsSIRTRTrajectory.sample_card_le tr k)).1 hh_zero

/-- Every index in `ℐ₂` has full restored sample size `\widetilde{N}_{k+1} = N`. -/
theorem nTilde_eq_N_of_mem_idxI2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr) {k : ℕ} (hk : k ∈ idxI2 tr) :
    tr.nTilde k = N := by
  have hNk := sample_card_eq_N_of_mem_idxI2 hw htr hk
  rw [mem_idxI2] at hk
  omega

/-- Every index in `ℐ₂` has full trial sample size `N_{k+1}^t = N`. -/
theorem trialSample_card_eq_N_of_mem_idxI2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    {k : ℕ} (hk : k ∈ idxI2 tr) :
    (tr.trialSample k).card = N :=
  htr.trialSample_card_eq_of_sample_card_eq (sample_card_eq_N_of_mem_idxI2 hw htr hk)

end IndexPartition

/-! ### Actual-reduction lower bounds on successful iterations -/

section ActualReduction

/-- Quadratic actual-reduction lower bound on successful iterations in `ℐ₁`. -/
theorem aredRed_ge_of_succ_idxI1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr) {k : ℕ}
    (hk : k ∈ idxI1 tr) (hs : tr.succ k = true) :
    (alg.η ^ 2 * (1 - alg.r) * alg.hLow / alg.ΔMax ^ 2) * (tr.radius k) ^ 2 ≤
      aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
        (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) := by
  have hsucc := ((htr.succ_iff k).1 hs).1
  have hpred := (theta_pos_and_le_theta0 hw htr k).2.2.2
  have hη_ared : alg.η ^ 2 * (alg.h (tr.sample k).card - alg.h (tr.nTilde k)) ≤
      aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
        (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hpred hw.η_pos.le
    nlinarith
  have hltN := sample_card_lt_of_mem_idxI1 htr hk
  have hhLow : alg.hLow ≤ alg.h (tr.sample k).card :=
    hw.hLow_le (htr.sample_card_pos hw k) hltN
  have hfeas := feas_bis htr k
  have hdiff_ge : (1 - alg.r) * alg.hLow ≤ alg.h (tr.sample k).card - alg.h (tr.nTilde k) := by
    have : (1 - alg.r) * alg.hLow ≤ (1 - alg.r) * alg.h (tr.sample k).card :=
      mul_le_mul_of_nonneg_left hhLow (sub_pos.2 hw.r_lt_one).le
    linarith
  have hc_pos : 0 < alg.η ^ 2 * (1 - alg.r) * alg.hLow :=
    mul_pos (mul_pos (sq_pos_of_pos hw.η_pos) (sub_pos.2 hw.r_lt_one)) hw.hLow_pos
  have hc_le : alg.η ^ 2 * (1 - alg.r) * alg.hLow ≤
      aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
        (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) := by
    have := mul_le_mul_of_nonneg_left hdiff_ge (sq_nonneg alg.η)
    linarith
  have hrad_sq : (tr.radius k) ^ 2 ≤ alg.ΔMax ^ 2 := by
    have hpos := (htr.radius_pos hw k).le
    have hle := htr.radius_le_ΔMax hw k
    nlinarith
  have hdiv_le : (tr.radius k) ^ 2 / alg.ΔMax ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hw.ΔMax_pos)).2 hrad_sq
  have hmain : (alg.η ^ 2 * (1 - alg.r) * alg.hLow / alg.ΔMax ^ 2) * (tr.radius k) ^ 2 ≤
      alg.η ^ 2 * (1 - alg.r) * alg.hLow := by
    have heq : (alg.η ^ 2 * (1 - alg.r) * alg.hLow / alg.ΔMax ^ 2) * (tr.radius k) ^ 2 =
        (alg.η ^ 2 * (1 - alg.r) * alg.hLow) * ((tr.radius k) ^ 2 / alg.ΔMax ^ 2) := by ring
    rw [heq]
    exact mul_le_of_le_one_right hc_pos.le hdiv_le
  exact hmain.trans hc_le

/-- Quadratic actual-reduction lower bound on successful iterations in `ℐ₂`. -/
theorem aredRed_ge_of_succ_idxI2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {Ω : Set E} {fLow fUp hHigh : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh) {k : ℕ}
    (hk : k ∈ idxI2 tr) (hs : tr.succ k = true) :
    alg.η * alg.η₂ * thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp) *
        (tr.radius k) ^ 2 ≤
      aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
        (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) := by
  have hNk := sample_card_eq_N_of_mem_idxI2 hw htr hk
  have hnT := nTilde_eq_N_of_mem_idxI2 hw htr hk
  have hsucc := (htr.succ_iff k).1 hs
  have hgrad : alg.η₂ * tr.radius k ≤ ‖tr.grad k‖ := hsucc.2
  have hmod := subsample_sub_linearModel_eq_of_card_eq htr hNk
  have hrad_pos := (htr.radius_pos hw k).le
  have hrad_grad : alg.η₂ * (tr.radius k) ^ 2 ≤
      subsampleObj alg.φ (tr.sample k) (tr.x k) -
        linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
          (tr.grad k) (trStep (tr.radius k) (tr.grad k)) := by
    rw [hmod]
    nlinarith
  have hθ_low := thetaLow_le_theta hw htr hb hhHigh (k + 1)
  have hθ1_pos : 0 < tr.theta (k + 1) := (theta_pos_and_le_theta0 hw htr (k + 1)).1
  have hdiff0 : alg.h (tr.sample k).card - alg.h (tr.nTilde k) = 0 := by rw [hNk, hnT, sub_self]
  have hpred : alg.η₂ * thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp) *
      (tr.radius k) ^ 2 ≤
      predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
        (tr.grad k) (tr.radius k) (tr.theta (k + 1)) := by
    rw [predRed_def, hdiff0, mul_zero, add_zero]
    have hmul1 : alg.η₂ * (tr.radius k) ^ 2 *
        thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp) ≤
        alg.η₂ * (tr.radius k) ^ 2 * tr.theta (k + 1) :=
      mul_le_mul_of_nonneg_left hθ_low (mul_nonneg hw.η₂_pos.le (sq_nonneg _))
    have hmul2 : tr.theta (k + 1) * (alg.η₂ * (tr.radius k) ^ 2) ≤
        tr.theta (k + 1) * (subsampleObj alg.φ (tr.sample k) (tr.x k) -
          linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
            (tr.grad k) (trStep (tr.radius k) (tr.grad k))) :=
      mul_le_mul_of_nonneg_left hrad_grad hθ1_pos.le
    linarith
  have hmulη := mul_le_mul_of_nonneg_left hpred hw.η_pos.le
  nlinarith [hsucc.1]

end ActualReduction

/-! ### Lyapunov function bounds and sufficient decrease -/

section Lyapunov

/-- Explicit lower-shift bound `f_{N_k}(y) - h(N_k) + (κ_φ + h(1)) ≥ 0` on `Ω`. -/
theorem lyapunovShift_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N} {Ω : Set E}
    {fLow fUp : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp) (k : ℕ) {y : E} (hy : y ∈ Ω) :
    0 ≤ subsampleObj alg.φ (tr.sample k) y - alg.h (tr.sample k).card +
      (kappaPhi fLow fUp + alg.h 1) := by
  have hfk : |subsampleObj alg.φ (tr.sample k) y| ≤ kappaPhi fLow fUp :=
    hb.abs_le_kappaPhi (htr.sample_nonempty hw k) hy
  have hh1 : alg.h (tr.sample k).card ≤ alg.h 1 :=
    hw.h_measure.le_h_one (htr.sample_card_pos hw k) (IsSIRTRTrajectory.sample_card_le tr k)
  linarith [(abs_le.1 hfk).1]

/-- Existence of a uniform Lyapunov shift constant `Sigma = κ_φ + h(1)`. -/
theorem exists_lyapunov_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N} {Ω : Set E}
    {fLow fUp : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp) :
    ∃ Sigma : ℝ, Sigma = kappaPhi fLow fUp + alg.h 1 ∧
      ∀ k : ℕ, ∀ y ∈ Ω,
        0 ≤ subsampleObj alg.φ (tr.sample k) y - alg.h (tr.sample k).card + Sigma :=
  ⟨kappaPhi fLow fUp + alg.h 1, rfl, fun k _ hy ↦ lyapunovShift_nonneg hw htr hb k hy⟩

/-- Lower bound `v * h(N_k) ≤ Φ_k` for `v ∈ (0, 1)` and any valid shift `Sigma`. -/
theorem lyapunovFun_ge_mul_h {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {v Sigma : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hSigma : 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma) :
    v * alg.h (tr.sample k).card ≤ lyapunovFun alg tr v Sigma k := by
  rw [lyapunovFun_def, meritFun_apply]
  have hθpos := (theta_pos_and_le_theta0 hw htr k).1
  have hSigma_mul : 0 ≤ v * tr.theta k *
      (subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma) :=
    mul_nonneg (mul_nonneg hv.1.le hθpos.le) hSigma
  have hrad : 0 ≤ (1 - v) * (tr.radius k) ^ 2 :=
    mul_nonneg (sub_pos.2 hv.2).le (sq_nonneg _)
  linarith

/-- Nonnegativity of the Lyapunov potential `Φ_k` along any trajectory. -/
theorem lyapunovFun_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {v Sigma : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hSigma : 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma) :
    0 ≤ lyapunovFun alg tr v Sigma k := by
  have hh : 0 ≤ alg.h (tr.sample k).card :=
    hw.h_measure.nonneg (htr.sample_card_pos hw k) (IsSIRTRTrajectory.sample_card_le tr k)
  exact (mul_nonneg hv.1.le hh).trans (lyapunovFun_ge_mul_h hw htr hv hSigma)

/-- Exact difference identity for `Φ_{k+1} - Φ_k`. -/
theorem lyapunovFun_diff_eq {E : Type*} {N : ℕ} (alg : SIRTRAlgorithm E N)
    (tr : SIRTRTrajectory E N) (v Sigma : ℝ) (k : ℕ) :
    lyapunovFun alg tr v Sigma (k + 1) - lyapunovFun alg tr v Sigma k =
      v * (tr.theta (k + 1) *
        (subsampleObj alg.φ (tr.sample (k + 1)) (tr.x (k + 1)) -
          subsampleObj alg.φ (tr.sample k) (tr.x k)) +
        (1 - tr.theta (k + 1)) * (alg.h (tr.sample (k + 1)).card - alg.h (tr.sample k).card)) +
      v * (tr.theta (k + 1) - tr.theta k) *
        (subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma) +
      (1 - v) * ((tr.radius (k + 1)) ^ 2 - (tr.radius k) ^ 2) := by
  simp only [lyapunovFun_def, meritFun_apply]
  ring

/-- Lyapunov difference upper bound on a successful iteration. -/
theorem lyapunovFun_succ_diff_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {v Sigma : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hSigma : 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma)
    (hs : tr.succ k = true) :
    lyapunovFun alg tr v Sigma (k + 1) - lyapunovFun alg tr v Sigma k ≤
      -v * aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
        (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) +
      (1 - v) * ((tr.radius (k + 1)) ^ 2 - (tr.radius k) ^ 2) := by
  have hstep := htr.step5_succ hs
  have hmono : tr.theta (k + 1) - tr.theta k ≤ 0 :=
    sub_nonpos.2 (theta_pos_and_le_theta0 hw htr k).2.2.1
  have hdrop : v * (tr.theta (k + 1) - tr.theta k) *
      (subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hv.1.le hmono) hSigma
  rw [lyapunovFun_diff_eq, hstep.1, hstep.2.1, aredRed_eq_expanded]
  linarith

/-- Lyapunov difference upper bound on an unsuccessful iteration. -/
theorem lyapunovFun_unsucc_diff_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {v Sigma : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hSigma : 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma)
    (hu : tr.succ k = false) :
    lyapunovFun alg tr v Sigma (k + 1) - lyapunovFun alg tr v Sigma k ≤
      (1 - v) * ((tr.radius (k + 1)) ^ 2 - (tr.radius k) ^ 2) := by
  have hstep := htr.step5_unsucc hu
  have hmono : tr.theta (k + 1) - tr.theta k ≤ 0 :=
    sub_nonpos.2 (theta_pos_and_le_theta0 hw htr k).2.2.1
  have hdrop : v * (tr.theta (k + 1) - tr.theta k) *
      (subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hv.1.le hmono) hSigma
  rw [lyapunovFun_diff_eq, hstep.1, hstep.2.1]
  simp only [sub_self, mul_zero, add_zero]
  linarith

/-- Lyapunov one-step decrease bound on unsuccessful iterations. -/
theorem lyapunovFun_diff_unsucc_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {v Sigma : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hSigma : 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma)
    (hu : tr.succ k = false) :
    lyapunovFun alg tr v Sigma (k + 1) - lyapunovFun alg tr v Sigma k ≤
      (1 - v) * ((1 - alg.γ ^ 2) / alg.γ ^ 2) * (tr.radius k) ^ 2 := by
  have hrad1 : tr.radius (k + 1) = tr.radius k / alg.γ := (htr.step5_unsucc hu).2.2
  have hdiff := lyapunovFun_unsucc_diff_le hw htr hv hSigma hu
  rw [hrad1] at hdiff
  have heq : (1 - v) * ((tr.radius k / alg.γ) ^ 2 - (tr.radius k) ^ 2) =
      (1 - v) * ((1 - alg.γ ^ 2) / alg.γ ^ 2) * (tr.radius k) ^ 2 := by
    have hγne : alg.γ ≠ 0 := hw.γ_pos.ne'
    field_simp [hγne]
  linarith

/-- Lyapunov one-step decrease bound on successful iterations in `ℐ₁`. -/
theorem lyapunovFun_diff_succ_idxI1_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {v Sigma : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hSigma : 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma)
    (hk : k ∈ idxI1 tr) (hs : tr.succ k = true) :
    lyapunovFun alg tr v Sigma (k + 1) - lyapunovFun alg tr v Sigma k ≤
      (-v * (alg.η ^ 2 * (1 - alg.r) * alg.hLow / alg.ΔMax ^ 2) +
        (1 - v) * (alg.γ ^ 2 - 1)) * (tr.radius k) ^ 2 := by
  have hrad1 : tr.radius (k + 1) ≤ alg.γ * tr.radius k := by
    rw [(htr.step5_succ hs).2.2, nextRadiusSucc_apply]
    exact min_le_left _ _
  have hsq : (tr.radius (k + 1)) ^ 2 ≤ (alg.γ * tr.radius k) ^ 2 := by
    have hnonneg := (htr.radius_pos hw (k + 1)).le
    nlinarith
  have hrad_term : (1 - v) * ((tr.radius (k + 1)) ^ 2 - (tr.radius k) ^ 2) ≤
      (1 - v) * (alg.γ ^ 2 - 1) * (tr.radius k) ^ 2 := by
    have hsub : (tr.radius (k + 1)) ^ 2 - (tr.radius k) ^ 2 ≤
        (alg.γ ^ 2 - 1) * (tr.radius k) ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hsub (sub_pos.2 hv.2).le
    linarith
  have hared := aredRed_ge_of_succ_idxI1 hw htr hk hs
  have hmulv := mul_le_mul_of_nonneg_left hared hv.1.le
  have hdiff := lyapunovFun_succ_diff_le hw htr hv hSigma hs
  linarith

/-- Lyapunov one-step decrease bound on successful iterations in `ℐ₂`. -/
theorem lyapunovFun_diff_succ_idxI2_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {Ω : Set E} {fLow fUp hHigh v Sigma : ℝ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh) (hv : v ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hSigma : 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) - alg.h (tr.sample k).card + Sigma)
    (hk : k ∈ idxI2 tr) (hs : tr.succ k = true) :
    lyapunovFun alg tr v Sigma (k + 1) - lyapunovFun alg tr v Sigma k ≤
      (-v * alg.η * alg.η₂ *
          thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp) +
        (1 - v) * (alg.γ ^ 2 - 1)) * (tr.radius k) ^ 2 := by
  have hrad1 : tr.radius (k + 1) ≤ alg.γ * tr.radius k := by
    rw [(htr.step5_succ hs).2.2, nextRadiusSucc_apply]
    exact min_le_left _ _
  have hsq : (tr.radius (k + 1)) ^ 2 ≤ (alg.γ * tr.radius k) ^ 2 := by
    have hnonneg := (htr.radius_pos hw (k + 1)).le
    nlinarith
  have hrad_term : (1 - v) * ((tr.radius (k + 1)) ^ 2 - (tr.radius k) ^ 2) ≤
      (1 - v) * (alg.γ ^ 2 - 1) * (tr.radius k) ^ 2 := by
    have hsub : (tr.radius (k + 1)) ^ 2 - (tr.radius k) ^ 2 ≤
        (alg.γ ^ 2 - 1) * (tr.radius k) ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hsub (sub_pos.2 hv.2).le
    linarith
  have hared := aredRed_ge_of_succ_idxI2 hw htr hb hhHigh hk hs
  have hmulv := mul_le_mul_of_nonneg_left hared hv.1.le
  have hdiff := lyapunovFun_succ_diff_le hw htr hv hSigma hs
  linarith

/-- Admissible lower threshold `v_min ∈ (0, 1)` on the Lyapunov weight `v`. -/
@[expose] noncomputable def lyapunovMinWeight (γ η η₂ r hLow ΔMax θLow : ℝ) : ℝ :=
  max ((γ ^ 2 - 1) * ΔMax ^ 2 / (η ^ 2 * (1 - r) * hLow + (γ ^ 2 - 1) * ΔMax ^ 2))
    ((γ ^ 2 - 1) / (η * η₂ * θLow + γ ^ 2 - 1))

theorem lyapunovMinWeight_def :
    lyapunovMinWeight = fun γ η η₂ r hLow ΔMax θLow ↦
      max ((γ ^ 2 - 1) * ΔMax ^ 2 / (η ^ 2 * (1 - r) * hLow + (γ ^ 2 - 1) * ΔMax ^ 2))
        ((γ ^ 2 - 1) / (η * η₂ * θLow + γ ^ 2 - 1)) := rfl

@[simp, grind =]
theorem lyapunovMinWeight_apply (γ η η₂ r hLow ΔMax θLow : ℝ) :
    lyapunovMinWeight γ η η₂ r hLow ΔMax θLow =
      max ((γ ^ 2 - 1) * ΔMax ^ 2 / (η ^ 2 * (1 - r) * hLow + (γ ^ 2 - 1) * ΔMax ^ 2))
        ((γ ^ 2 - 1) / (η * η₂ * θLow + γ ^ 2 - 1)) := rfl

/-- The admissible lower threshold `lyapunovMinWeight` lies strictly inside `(0, 1)`. -/
theorem lyapunovMinWeight_mem_Ioo {γ η η₂ r hLow ΔMax θLow : ℝ} (hγ : 1 < γ) (hη : 0 < η)
    (hη₂ : 0 < η₂) (hr : r < 1) (hhLow : 0 < hLow) (hΔ : 0 < ΔMax) (hθ : 0 < θLow) :
    lyapunovMinWeight γ η η₂ r hLow ΔMax θLow ∈ Set.Ioo (0 : ℝ) 1 := by
  have hγ2 : 0 < γ ^ 2 - 1 := by nlinarith
  have hnum1 : 0 < (γ ^ 2 - 1) * ΔMax ^ 2 := mul_pos hγ2 (sq_pos_of_pos hΔ)
  have hpos1 : 0 < η ^ 2 * (1 - r) * hLow :=
    mul_pos (mul_pos (sq_pos_of_pos hη) (sub_pos.2 hr)) hhLow
  have hden1 : 0 < η ^ 2 * (1 - r) * hLow + (γ ^ 2 - 1) * ΔMax ^ 2 := add_pos hpos1 hnum1
  have hpos2 : 0 < η * η₂ * θLow := mul_pos (mul_pos hη hη₂) hθ
  have hden2 : 0 < η * η₂ * θLow + γ ^ 2 - 1 := by linarith
  rw [lyapunovMinWeight_apply]
  refine ⟨lt_of_lt_of_le (div_pos hnum1 hden1) (le_max_left _ _), max_lt ?_ ?_⟩
  · exact (div_lt_one hden1).2 (by linarith)
  · exact (div_lt_one hden2).2 (by linarith)

/-- Explicit Lyapunov weight `v = (1 - α) * v_min + α` parameterized by `α ∈ (0, 1)`. -/
@[expose] noncomputable def lyapunovWeight (γ η η₂ r hLow ΔMax θLow α : ℝ) : ℝ :=
  (1 - α) * lyapunovMinWeight γ η η₂ r hLow ΔMax θLow + α

theorem lyapunovWeight_def :
    lyapunovWeight = fun γ η η₂ r hLow ΔMax θLow α ↦
      (1 - α) * lyapunovMinWeight γ η η₂ r hLow ΔMax θLow + α := rfl

@[simp, grind =]
theorem lyapunovWeight_apply (γ η η₂ r hLow ΔMax θLow α : ℝ) :
    lyapunovWeight γ η η₂ r hLow ΔMax θLow α =
      (1 - α) * lyapunovMinWeight γ η η₂ r hLow ΔMax θLow + α := rfl

/-- The explicit weight `lyapunovWeight` satisfies the open admissibility interval condition. -/
theorem lyapunovWeight_mem_Ioo {γ η η₂ r hLow ΔMax θLow α : ℝ} (hγ : 1 < γ) (hη : 0 < η)
    (hη₂ : 0 < η₂) (hr : r < 1) (hhLow : 0 < hLow) (hΔ : 0 < ΔMax) (hθ : 0 < θLow)
    (hα0 : 0 < α) (hα1 : α < 1) :
    lyapunovWeight γ η η₂ r hLow ΔMax θLow α ∈
      Set.Ioo (lyapunovMinWeight γ η η₂ r hLow ΔMax θLow) 1 := by
  have hm := (lyapunovMinWeight_mem_Ioo hγ hη hη₂ hr hhLow hΔ hθ).2
  rw [lyapunovWeight_apply]
  refine ⟨by nlinarith, by nlinarith⟩

/-- Any explicit weight `lyapunovWeight` lies in `(0, 1)`. -/
theorem lyapunovWeight_mem_unit_Ioo {γ η η₂ r hLow ΔMax θLow α : ℝ} (hγ : 1 < γ) (hη : 0 < η)
    (hη₂ : 0 < η₂) (hr : r < 1) (hhLow : 0 < hLow) (hΔ : 0 < ΔMax) (hθ : 0 < θLow)
    (hα0 : 0 < α) (hα1 : α < 1) :
    lyapunovWeight γ η η₂ r hLow ΔMax θLow α ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmin := lyapunovMinWeight_mem_Ioo hγ hη hη₂ hr hhLow hΔ hθ
  have hm := lyapunovWeight_mem_Ioo hγ hη hη₂ hr hhLow hΔ hθ hα0 hα1
  exact ⟨hmin.1.trans hm.1, hm.2⟩

/-- Sufficient-decrease rate constant `σ = min (-χ₁) (min (-χ₂) (-χ₃))` appearing in the
Lyapunov decrease inequality. -/
@[expose] noncomputable def lyapunovSigma (v γ η η₂ r hLow ΔMax θLow : ℝ) : ℝ :=
  min ((1 - v) * ((γ ^ 2 - 1) / γ ^ 2))
    (min (v * (η ^ 2 * (1 - r) * hLow / ΔMax ^ 2) - (1 - v) * (γ ^ 2 - 1))
      (v * η * η₂ * θLow - (1 - v) * (γ ^ 2 - 1)))

theorem lyapunovSigma_def :
    lyapunovSigma = fun v γ η η₂ r hLow ΔMax θLow ↦
      min ((1 - v) * ((γ ^ 2 - 1) / γ ^ 2))
        (min (v * (η ^ 2 * (1 - r) * hLow / ΔMax ^ 2) - (1 - v) * (γ ^ 2 - 1))
          (v * η * η₂ * θLow - (1 - v) * (γ ^ 2 - 1))) := rfl

@[simp, grind =]
theorem lyapunovSigma_apply (v γ η η₂ r hLow ΔMax θLow : ℝ) :
    lyapunovSigma v γ η η₂ r hLow ΔMax θLow =
      min ((1 - v) * ((γ ^ 2 - 1) / γ ^ 2))
        (min (v * (η ^ 2 * (1 - r) * hLow / ΔMax ^ 2) - (1 - v) * (γ ^ 2 - 1))
          (v * η * η₂ * θLow - (1 - v) * (γ ^ 2 - 1))) := rfl

/-- Positivity of the Lyapunov decrease rate `lyapunovSigma` for every admissible `v`. -/
theorem lyapunovSigma_pos {v γ η η₂ r hLow ΔMax θLow : ℝ} (hγ : 1 < γ) (hη : 0 < η)
    (hη₂ : 0 < η₂) (hr : r < 1) (hhLow : 0 < hLow) (hΔ : 0 < ΔMax) (hθ : 0 < θLow)
    (hv : v ∈ Set.Ioo (lyapunovMinWeight γ η η₂ r hLow ΔMax θLow) 1) :
    0 < lyapunovSigma v γ η η₂ r hLow ΔMax θLow := by
  have hγ2 : 0 < γ ^ 2 - 1 := by nlinarith
  have hΔ2 : 0 < ΔMax ^ 2 := sq_pos_of_pos hΔ
  have hpos1 : 0 < η ^ 2 * (1 - r) * hLow :=
    mul_pos (mul_pos (sq_pos_of_pos hη) (sub_pos.2 hr)) hhLow
  have hden1 : 0 < η ^ 2 * (1 - r) * hLow + (γ ^ 2 - 1) * ΔMax ^ 2 :=
    add_pos hpos1 (mul_pos hγ2 hΔ2)
  have hpos2 : 0 < η * η₂ * θLow := mul_pos (mul_pos hη hη₂) hθ
  have hden2 : 0 < η * η₂ * θLow + γ ^ 2 - 1 := by linarith
  have hv1 : (γ ^ 2 - 1) * ΔMax ^ 2 / (η ^ 2 * (1 - r) * hLow + (γ ^ 2 - 1) * ΔMax ^ 2) < v :=
    lt_of_le_of_lt (le_max_left _ _) hv.1
  have hv2 : (γ ^ 2 - 1) / (η * η₂ * θLow + γ ^ 2 - 1) < v :=
    lt_of_le_of_lt (le_max_right _ _) hv.1
  have h1 : 0 < (1 - v) * ((γ ^ 2 - 1) / γ ^ 2) :=
    mul_pos (sub_pos.2 hv.2) (div_pos hγ2 (sq_pos_of_pos (zero_lt_one.trans hγ)))
  have h2 : 0 < v * (η ^ 2 * (1 - r) * hLow / ΔMax ^ 2) - (1 - v) * (γ ^ 2 - 1) := by
    have hmul1 : (γ ^ 2 - 1) * ΔMax ^ 2 <
        v * (η ^ 2 * (1 - r) * hLow + (γ ^ 2 - 1) * ΔMax ^ 2) := (div_lt_iff₀ hden1).1 hv1
    have hmul2 : (1 - v) * (γ ^ 2 - 1) * ΔMax ^ 2 < v * (η ^ 2 * (1 - r) * hLow) := by linarith
    have hdiv : (1 - v) * (γ ^ 2 - 1) < v * (η ^ 2 * (1 - r) * hLow) / ΔMax ^ 2 :=
      (lt_div_iff₀ hΔ2).2 hmul2
    have heq : v * (η ^ 2 * (1 - r) * hLow) / ΔMax ^ 2 =
        v * (η ^ 2 * (1 - r) * hLow / ΔMax ^ 2) := by ring
    linarith
  have h3 : 0 < v * η * η₂ * θLow - (1 - v) * (γ ^ 2 - 1) := by
    have hmul := (div_lt_iff₀ hden2).1 hv2
    linarith
  rw [lyapunovSigma_apply]
  exact lt_min h1 (lt_min h2 h3)

/-- The literal expression `min χ₁ (min χ₂ χ₃)` without negating the three negative decrease
coefficients is strictly negative for every admissible weight `v`. -/
theorem literal_sigma_choice_neg {v γ η η₂ r hLow ΔMax θLow : ℝ} (hγ : 1 < γ) (hη : 0 < η)
    (hη₂ : 0 < η₂) (hr : r < 1) (hhLow : 0 < hLow) (hΔ : 0 < ΔMax) (hθ : 0 < θLow)
    (hv : v ∈ Set.Ioo (lyapunovMinWeight γ η η₂ r hLow ΔMax θLow) 1) :
    min ((1 - v) * ((1 - γ ^ 2) / γ ^ 2))
      (min (-v * (η ^ 2 * (1 - r) * hLow / ΔMax ^ 2) + (1 - v) * (γ ^ 2 - 1))
        (-v * η * η₂ * θLow + (1 - v) * (γ ^ 2 - 1))) < 0 := by
  have hpos := lyapunovSigma_pos hγ hη hη₂ hr hhLow hΔ hθ hv
  rw [lyapunovSigma_apply] at hpos
  have h1 : 0 < (1 - v) * ((γ ^ 2 - 1) / γ ^ 2) := (lt_min_iff.1 hpos).1
  refine (min_le_left _ _).trans_lt ?_
  have heq : (1 - v) * ((1 - γ ^ 2) / γ ^ 2) = -((1 - v) * ((γ ^ 2 - 1) / γ ^ 2)) := by ring
  linarith

/-- Uniform Lyapunov sufficient-decrease theorem for any admissible weight `v`. -/
theorem lyapunov_decrease_of_weight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {Ω : Set E} {fLow fUp hHigh v Sigma : ℝ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
    (hSigma : ∀ k : ℕ, 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) -
      alg.h (tr.sample k).card + Sigma)
    (hv : v ∈ Set.Ioo
      (lyapunovMinWeight alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
        (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)))
      1) :
    ∀ k : ℕ, lyapunovFun alg tr v Sigma (k + 1) - lyapunovFun alg tr v Sigma k ≤
      -lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
          (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)) *
        (tr.radius k) ^ 2 := by
  set θ_low := thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)
  set σ := lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax θ_low
  have hhHigh_pos : 0 < hHigh := lt_of_lt_of_le hw.h_measure.h_one_pos
    (hhHigh 1 zero_lt_one hw.h_measure.one_le)
  have hθ_low_pos : 0 < θ_low :=
    thetaLow_pos hw.θ₀_pos hw.η_lt_one hw.r_lt_one hw.hLow_pos hhHigh_pos (kappaPhi_nonneg _ _)
  have hmin := lyapunovMinWeight_mem_Ioo hw.one_lt_γ hw.η_pos hw.η₂_pos hw.r_lt_one hw.hLow_pos
    hw.ΔMax_pos hθ_low_pos
  have hv_unit : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmin.1.trans hv.1, hv.2⟩
  intro k
  have hσ_le1 : σ ≤ (1 - v) * ((alg.γ ^ 2 - 1) / alg.γ ^ 2) := by
    rw [show σ = lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax θ_low from rfl,
      lyapunovSigma_apply]
    exact min_le_left _ _
  have hσ_le2 : σ ≤ v * (alg.η ^ 2 * (1 - alg.r) * alg.hLow / alg.ΔMax ^ 2) -
      (1 - v) * (alg.γ ^ 2 - 1) := by
    rw [show σ = lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax θ_low from rfl,
      lyapunovSigma_apply]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hσ_le3 : σ ≤ v * alg.η * alg.η₂ * θ_low - (1 - v) * (alg.γ ^ 2 - 1) := by
    rw [show σ = lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax θ_low from rfl,
      lyapunovSigma_apply]
    exact (min_le_right _ _).trans (min_le_right _ _)
  cases hs : tr.succ k
  · have hdiff := lyapunovFun_diff_unsucc_le hw htr hv_unit (hSigma k) hs
    have hneg : (1 - v) * ((1 - alg.γ ^ 2) / alg.γ ^ 2) ≤ -σ := by
      have heq : (1 - v) * ((1 - alg.γ ^ 2) / alg.γ ^ 2) =
          -((1 - v) * ((alg.γ ^ 2 - 1) / alg.γ ^ 2)) := by ring
      linarith
    exact hdiff.trans (mul_le_mul_of_nonneg_right hneg (sq_nonneg _))
  · rcases mem_idxI1_or_idxI2 htr k with hk1 | hk2
    · have hdiff := lyapunovFun_diff_succ_idxI1_le hw htr hv_unit (hSigma k) hk1 hs
      have hneg : -v * (alg.η ^ 2 * (1 - alg.r) * alg.hLow / alg.ΔMax ^ 2) +
          (1 - v) * (alg.γ ^ 2 - 1) ≤ -σ := by
        linarith
      exact hdiff.trans (mul_le_mul_of_nonneg_right hneg (sq_nonneg _))
    · have hdiff := lyapunovFun_diff_succ_idxI2_le hw htr hb hhHigh hv_unit
        (hSigma k) hk2 hs
      have hneg : -v * alg.η * alg.η₂ * θ_low + (1 - v) * (alg.γ ^ 2 - 1) ≤ -σ := by
        linarith
      exact hdiff.trans (mul_le_mul_of_nonneg_right hneg (sq_nonneg _))

/-- Existence of a weight `v ∈ (0, 1)` and positive constant `σ > 0` yielding Lyapunov decrease
`Φ_{k+1} - Φ_k ≤ -σ δ_k^2` along all iterations. -/
theorem exists_lyapunov_decrease {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {Ω : Set E} {fLow fUp Sigma : ℝ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hSigma : ∀ k : ℕ, 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) -
      alg.h (tr.sample k).card + Sigma) :
    ∃ v ∈ Set.Ioo (0 : ℝ) 1, ∃ σ > (0 : ℝ),
      ∀ k : ℕ, lyapunovFun alg tr v Sigma (k + 1) - lyapunovFun alg tr v Sigma k ≤
        -σ * (tr.radius k) ^ 2 := by
  have hθ_pos : 0 < thetaLow alg.θ₀ alg.η alg.r alg.hLow (alg.h 1) (kappaPhi fLow fUp) :=
    thetaLow_pos hw.θ₀_pos hw.η_lt_one hw.r_lt_one hw.hLow_pos hw.h_measure.h_one_pos
      (kappaPhi_nonneg _ _)
  let v := lyapunovWeight alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
    (thetaLow alg.θ₀ alg.η alg.r alg.hLow (alg.h 1) (kappaPhi fLow fUp)) (1 / 2)
  have hv_mem := lyapunovWeight_mem_Ioo hw.one_lt_γ hw.η_pos hw.η₂_pos hw.r_lt_one hw.hLow_pos
    hw.ΔMax_pos hθ_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hv_unit := lyapunovWeight_mem_unit_Ioo hw.one_lt_γ hw.η_pos hw.η₂_pos hw.r_lt_one
    hw.hLow_pos hw.ΔMax_pos hθ_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let σ := lyapunovSigma v alg.γ alg.η alg.η₂ alg.r alg.hLow alg.ΔMax
    (thetaLow alg.θ₀ alg.η alg.r alg.hLow (alg.h 1) (kappaPhi fLow fUp))
  have hσ_pos : 0 < σ :=
    lyapunovSigma_pos hw.one_lt_γ hw.η_pos hw.η₂_pos hw.r_lt_one hw.hLow_pos hw.ΔMax_pos hθ_pos
      hv_mem
  have hh1 : ∀ M, 0 < M → M ≤ N → alg.h M ≤ alg.h 1 :=
    fun _ hM0 hMN ↦ hw.h_measure.le_h_one hM0 hMN
  exact ⟨v, hv_unit, σ, hσ_pos, lyapunov_decrease_of_weight hw htr hb hh1 hSigma hv_mem⟩

end Lyapunov

/-! ### Trust-region radius square-summability and convergence to zero -/

section RadiusConvergence

/-- Square-summability `∑_j δ_j^2 < ∞` of the trust-region radii along any SIRTR trajectory. -/
theorem summable_radius_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {Ω : Set E} {fLow fUp : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp) :
    Summable fun j : ℕ ↦ (tr.radius j) ^ 2 := by
  rcases exists_lyapunov_shift hw htr hb with ⟨Sigma, _, hSigma_all⟩
  have hSigma : ∀ k : ℕ, 0 ≤ subsampleObj alg.φ (tr.sample k) (tr.x k) -
      alg.h (tr.sample k).card + Sigma := by
    intro k
    have hb' := hb
    rw [hasSubsampledBounded_def] at hb'
    exact hSigma_all k (tr.x k) (hb'.2 k)
  rcases exists_lyapunov_decrease hw htr hb hSigma with ⟨v, hv, σ, hσ, hdec⟩
  have hsum_bound : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (tr.radius j) ^ 2 ≤ lyapunovFun alg tr v Sigma 0 / σ := by
    intro n
    have htele : ∑ j ∈ Finset.range n, (tr.radius j) ^ 2 * σ ≤
        lyapunovFun alg tr v Sigma 0 - lyapunovFun alg tr v Sigma n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep := hdec n
        linarith
    have hnonneg : 0 ≤ lyapunovFun alg tr v Sigma n :=
      lyapunovFun_nonneg hw htr hv (hSigma n)
    have hmul : σ * ∑ j ∈ Finset.range n, (tr.radius j) ^ 2 ≤ lyapunovFun alg tr v Sigma 0 := by
      have heq : σ * ∑ j ∈ Finset.range n, (tr.radius j) ^ 2 =
          ∑ j ∈ Finset.range n, (tr.radius j) ^ 2 * σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [heq]
      linarith
    exact (le_div_iff₀ hσ).2 (by linarith)
  exact summable_of_sum_range_le (fun j ↦ sq_nonneg (tr.radius j)) hsum_bound

/-- Convergence `δ_k → 0` as `k → ∞` along any SIRTR trajectory. -/
theorem radius_tendsto_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {Ω : Set E} {fLow fUp : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp) :
    Tendsto tr.radius atTop (𝓝 0) := by
  have hsummable := summable_radius_sq hw htr hb
  have htend_sq : Tendsto (fun j : ℕ ↦ (tr.radius j) ^ 2) atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero
  have htend_sqrt : Tendsto (fun j : ℕ ↦ Real.sqrt ((tr.radius j) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp htend_sq
  rw [Real.sqrt_zero] at htend_sqrt
  refine htend_sqrt.congr fun j ↦ ?_
  exact Real.sqrt_sq (htr.radius_pos hw j).le

end RadiusConvergence

end

end Papers.arxiv_2107_03129
