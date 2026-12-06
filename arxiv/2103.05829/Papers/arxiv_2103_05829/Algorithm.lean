module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, "Generalized
   Continuation Newton Methods and the Trust-Region Updating Strategy for the Underdetermined
   System", arXiv:2103.05829v2, https://arxiv.org/abs/2103.05829, DOI:
   https://doi.org/10.1007/s10915-021-01566-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05829.Basic

import Mathlib.Tactic.SplitIfs

/-!
# Iterative Trajectory Invariants, Step Majorants, and Transition Comparisons

Positivity of continuation time steps, Jacobian evaluation-history invariants, residual-norm
monotonicity, Ostrowski-type step-length majorants, trajectory agreement theorems among
`updjk1Iter`, `exactJacIter`, and `alg1LiteralIter`, and the structural divergence between
`alg1LiteralStep` and `updjk1NextJac` on rejected frozen steps for Xin-long Luo and Hang Xiao,
*Generalized Continuation Newton Methods and the Trust-Region Updating Strategy for the
Underdetermined System* (`arXiv:2103.05829v2`), under standard Lean axioms.

## Main declarations

* Positivity, Jacobian history, residual monotonicity, and step majorants for `updjk1Iter`:
  `Papers.arxiv_2103_05829.updjk1Iter_dt_pos`,
  `Papers.arxiv_2103_05829.updjk1Iter_exists_jac_eq`,
  `Papers.arxiv_2103_05829.norm_updjk1Step_x_le`,
  `Papers.arxiv_2103_05829.norm_updjk1Iter_x_antitone`,
  `Papers.arxiv_2103_05829.norm_updjk1Iter_x_le_init`,
  `Papers.arxiv_2103_05829.norm_updjk1Step_sub_le`.
* Positivity, residual monotonicity, and step majorants for `exactJacIter`:
  `Papers.arxiv_2103_05829.exactJacIter_dt_pos`,
  `Papers.arxiv_2103_05829.norm_exactJacStep_x_le`,
  `Papers.arxiv_2103_05829.norm_exactJacIter_x_antitone`,
  `Papers.arxiv_2103_05829.norm_exactJacIter_x_le_init`,
  `Papers.arxiv_2103_05829.norm_exactJacStep_sub_le`.
* Direction invariant, monotonicity, trajectory agreement, and rejected-frozen discrepancy for
  `alg1LiteralIter`:
  `Papers.arxiv_2103_05829.alg1LiteralIter_effDir_eq`,
  `Papers.arxiv_2103_05829.alg1LiteralIter_dt_pos`,
  `Papers.arxiv_2103_05829.norm_alg1LiteralIter_x_antitone`,
  `Papers.arxiv_2103_05829.alg1LiteralIter_eq_updjk1Iter_of_accepted_before`,
  `Papers.arxiv_2103_05829.alg1LiteralIter_x_eq_updjk1Iter_x_of_forall_accepted`,
  `Papers.arxiv_2103_05829.alg1LiteralStep_effJac_ne_updjk1_of_rejected_frozen`.

## Source correspondence

Sections 2.3--2.4 and Algorithm 1 of `ptctrunle_R1.tex` (`arXiv:2103.05829v2`, Eqs. (26)--(28),
`ptctrunle_R1.tex:570--723`): trajectory invariants, monotonicity of `‖F(x_k)‖`, and correspondence
between `alg1LiteralIter` and `updjk1Iter`. When a step using a frozen Jacobian `J_k ≠ J(x_k)` is
rejected (`ρ_k < η_a`), `updjk1NextJac` refreshes `J_{k+1} = J(x_k)` whereas `alg1LiteralStep`
sets `flag = false` and retains the stale Jacobian `J_k`; see
`alg1LiteralStep_effJac_ne_updjk1_of_rejected_frozen`.
-/

public section

namespace Papers.arxiv_2103_05829

/-! ### Trial-Step Acceptance Reduction and Step-Length Majorant -/

section StepMajorants

private lemma norm_trial_lt_of_effectiveTrustRatio_ge {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {dt etaA : ℝ}
    (hFx : F x ≠ 0) (hdt : 0 ≤ dt) (heta : 0 < etaA)
    (hrho : etaA ≤ effectiveTrustRatio F x dt J) :
    ‖F (x + gcnmStep dt J (F x))‖ < ‖F x‖ := by
  rw [effectiveTrustRatio_def] at hrho
  split_ifs at hrho with hinc
  · linarith
  · rw [trustRatio_def] at hrho
    have hpos_ratio : 0 < (‖F x‖ - ‖F (x + gcnmStep dt J (F x))‖) / ((dt / (1 + dt)) * ‖F x‖) :=
      lt_of_lt_of_le heta hrho
    have h1dt : 0 < 1 + dt := by linarith
    have hdt_ne : dt ≠ 0 := fun h0 ↦ by simp [h0] at hpos_ratio
    have hdt_pos : 0 < dt := lt_of_le_of_ne hdt (Ne.symm hdt_ne)
    have hden_pos : 0 < (dt / (1 + dt)) * ‖F x‖ :=
      mul_pos (div_pos hdt_pos h1dt) (norm_pos_iff.mpr hFx)
    have hmul := mul_pos hpos_ratio hden_pos
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith

private lemma norm_gcnmStep_le_inv_mul_norm_sub {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {dt etaA cσ : ℝ}
    (hFx : F x ≠ 0) (hdt : 0 < dt) (heta : 0 < etaA)
    (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J)
    (hrho : etaA ≤ effectiveTrustRatio F x dt J) :
    ‖gcnmStep dt J (F x)‖ ≤ (etaA * cσ)⁻¹ * (‖F x‖ - ‖F (x + gcnmStep dt J (F x))‖) := by
  rw [effectiveTrustRatio_eq_trustRatio F x hdt.le hc hσ, trustRatio_def] at hrho
  have h1dt : 0 < 1 + dt := by linarith
  have hden_pos : 0 < (dt / (1 + dt)) * ‖F x‖ :=
    mul_pos (div_pos hdt h1dt) (norm_pos_iff.mpr hFx)
  have hred : etaA * ((dt / (1 + dt)) * ‖F x‖) ≤ ‖F x‖ - ‖F (x + gcnmStep dt J (F x))‖ :=
    (le_div_iff₀ hden_pos).mp hrho
  have hstep : ‖gcnmStep dt J (F x)‖ ≤ cσ⁻¹ * ((dt / (1 + dt)) * ‖F x‖) := by
    refine (norm_gcnmStep_le hdt.le hc hσ (F x)).trans_eq ?_
    field_simp [hc.ne', h1dt.ne']
  have hden_le : (dt / (1 + dt)) * ‖F x‖ ≤ etaA⁻¹ * (‖F x‖ - ‖F (x + gcnmStep dt J (F x))‖) :=
    (le_inv_mul_iff₀ heta).mpr hred
  calc
    ‖gcnmStep dt J (F x)‖ ≤ cσ⁻¹ * ((dt / (1 + dt)) * ‖F x‖) := hstep
    _ ≤ cσ⁻¹ * (etaA⁻¹ * (‖F x‖ - ‖F (x + gcnmStep dt J (F x))‖)) :=
      mul_le_mul_of_nonneg_left hden_le (inv_nonneg.mpr hc.le)
    _ = (etaA * cσ)⁻¹ * (‖F x‖ - ‖F (x + gcnmStep dt J (F x))‖) := by
      rw [mul_inv_rev, mul_assoc]

/-! ### `Updjk1Iterate` Invariants -/

/-- Time steps remain strictly positive along every `updjk1Iter` trajectory. -/
theorem updjk1Iter_dt_pos {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 < (updjk1Iter F Jac th x0 k).dt := by
  induction k with
  | zero => simp [hth.dt0_pos]
  | succ k ih =>
    rw [updjk1Iter_succ, updjk1Step_def]
    dsimp only
    split_ifs <;> exact updateDt_pos hth ih _

/-- Every active Jacobian `(updjk1Iter F Jac th x0 k).jac` equals `Jac` evaluated at some earlier
or current iterate `l ≤ k`. -/
theorem updjk1Iter_exists_jac_eq {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∃ l ≤ k, (updjk1Iter F Jac th x0 k).jac = Jac (updjk1Iter F Jac th x0 l).x := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨l, hlk, hjac⟩ := ih
    by_cases h0 : F (updjk1Iter F Jac th x0 k).x = 0
    · refine ⟨l, hlk.trans (Nat.le_succ k), ?_⟩
      rw [updjk1Iter_succ, updjk1Step_def, ite_eq_left h0]
      exact hjac
    · by_cases hle : |1 - effectiveTrustRatio F (updjk1Iter F Jac th x0 k).x
          (updjk1Iter F Jac th x0 k).dt (updjk1Iter F Jac th x0 k).jac| ≤ th.eta1
      · refine ⟨l, hlk.trans (Nat.le_succ k), ?_⟩
        rw [updjk1Iter_succ, updjk1Step_def, ite_eq_right h0]
        dsimp only
        split_ifs
        · dsimp only; rw [updjk1NextJac_def, ite_eq_left hle, hjac]
        · dsimp only; rw [updjk1NextJac_def, ite_eq_left hle, hjac]
      · refine ⟨k + 1, le_rfl, ?_⟩
        rw [updjk1Iter_succ, updjk1Step_def, ite_eq_right h0]
        dsimp only
        split_ifs
        · dsimp only; rw [updjk1NextJac_def, ite_eq_right hle]
        · dsimp only; rw [updjk1NextJac_def, ite_eq_right hle]

/-- Residual norm non-increase across a single `updjk1Step`. -/
theorem norm_updjk1Step_x_le {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) {st : Updjk1Iterate m n} (hdt : 0 ≤ st.dt) :
    ‖F (updjk1Step F Jac th st).x‖ ≤ ‖F st.x‖ := by
  rw [updjk1Step_def]
  dsimp only
  split_ifs with h0 hacc
  · exact le_rfl
  · exact (norm_trial_lt_of_effectiveTrustRatio_ge h0 hdt hth.etaA_pos hacc).le
  · exact le_rfl

/-- Residual norm sequence `k ↦ ‖F (updjk1Iter F Jac th x0 k).x‖` is antitone. -/
theorem norm_updjk1Iter_x_antitone {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k ↦ ‖F (updjk1Iter F Jac th x0 k).x‖) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [updjk1Iter_succ]
    exact norm_updjk1Step_x_le F Jac hth (updjk1Iter_dt_pos F Jac hth x0 k).le

/-- Every iterate satisfies `‖F (updjk1Iter F Jac th x0 k).x‖ ≤ ‖F x0‖`. -/
theorem norm_updjk1Iter_x_le_init {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖F (updjk1Iter F Jac th x0 k).x‖ ≤ ‖F x0‖ := by
  simpa using norm_updjk1Iter_x_antitone F Jac hth x0 (Nat.zero_le k)

/-- Step-length majorant across a single `updjk1Step`, bounding
`‖(updjk1Step F Jac th st).x - st.x‖` by
`(th.etaA * cσ)⁻¹ * (‖F st.x‖ - ‖F (updjk1Step F Jac th st).x‖)`. -/
theorem norm_updjk1Step_sub_le {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) {st : Updjk1Iterate m n}
    (hdt : 0 < st.dt) {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue st.jac) :
    ‖(updjk1Step F Jac th st).x - st.x‖ ≤
      (th.etaA * cσ)⁻¹ * (‖F st.x‖ - ‖F (updjk1Step F Jac th st).x‖) := by
  rw [updjk1Step_def]
  dsimp only
  split_ifs with h0 hacc
  · simp
  · dsimp only
    rw [add_sub_cancel_left]
    exact norm_gcnmStep_le_inv_mul_norm_sub h0 hdt hth.etaA_pos hc hσ hacc
  · simp

/-! ### `ExactJacobianIterate` Invariants -/

/-- Time steps remain strictly positive along every `exactJacIter` trajectory. -/
theorem exactJacIter_dt_pos {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 < (exactJacIter F Jac th x0 k).dt := by
  induction k with
  | zero => simp [hth.dt0_pos]
  | succ k ih =>
    rw [exactJacIter_succ, exactJacStep_def]
    dsimp only
    split_ifs <;> exact updateDt_pos hth ih _

/-- Residual norm non-increase across a single `exactJacStep`. -/
theorem norm_exactJacStep_x_le {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) {st : ExactJacobianIterate m n}
    (hdt : 0 ≤ st.dt) :
    ‖F (exactJacStep F Jac th st).x‖ ≤ ‖F st.x‖ := by
  rw [exactJacStep_def]
  dsimp only
  split_ifs with h0 hacc
  · exact le_rfl
  · exact (norm_trial_lt_of_effectiveTrustRatio_ge h0 hdt hth.etaA_pos hacc).le
  · exact le_rfl

/-- Residual norm sequence `k ↦ ‖F (exactJacIter F Jac th x0 k).x‖` is antitone. -/
theorem norm_exactJacIter_x_antitone {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k ↦ ‖F (exactJacIter F Jac th x0 k).x‖) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [exactJacIter_succ]
    exact norm_exactJacStep_x_le F Jac hth (exactJacIter_dt_pos F Jac hth x0 k).le

/-- Every iterate satisfies `‖F (exactJacIter F Jac th x0 k).x‖ ≤ ‖F x0‖`. -/
theorem norm_exactJacIter_x_le_init {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖F (exactJacIter F Jac th x0 k).x‖ ≤ ‖F x0‖ := by
  simpa using norm_exactJacIter_x_antitone F Jac hth x0 (Nat.zero_le k)

/-- Step-length majorant across a single `exactJacStep`, bounding
`‖(exactJacStep F Jac th st).x - st.x‖` by
`(th.etaA * cσ)⁻¹ * (‖F st.x‖ - ‖F (exactJacStep F Jac th st).x‖)`. -/
theorem norm_exactJacStep_sub_le {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) {st : ExactJacobianIterate m n}
    (hdt : 0 < st.dt) {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue (Jac st.x)) :
    ‖(exactJacStep F Jac th st).x - st.x‖ ≤
      (th.etaA * cσ)⁻¹ * (‖F st.x‖ - ‖F (exactJacStep F Jac th st).x‖) := by
  rw [exactJacStep_def]
  dsimp only
  split_ifs with h0 hacc
  · simp
  · dsimp only
    rw [add_sub_cancel_left]
    exact norm_gcnmStep_le_inv_mul_norm_sub h0 hdt hth.etaA_pos hc hσ hacc
  · simp

/-! ### `Alg1LiteralIterate` Invariants, Agreement, and Rejected-Frozen Discrepancy -/

private noncomputable def alg1TrialRho {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Alg1LiteralIterate m n) : ℝ :=
  let s := (st.dt / (1 + st.dt)) • alg1LiteralEffDir F Jac th st
  if ‖F st.x‖ < ‖F st.x + alg1LiteralEffJac Jac th st s‖ then -1
  else (‖F st.x‖ - ‖F (st.x + s)‖) / ((st.dt / (1 + st.dt)) * ‖F st.x‖)

private lemma alg1LiteralStep_cases {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Alg1LiteralIterate m n) :
    (st.flag = true ∧ F st.x = 0 ∧ alg1LiteralStep F Jac th st = st) ∨
    (¬(st.flag = true ∧ F st.x = 0) ∧ th.etaA ≤ alg1TrialRho F Jac th st ∧
      alg1LiteralStep F Jac th st =
        { x := st.x + (st.dt / (1 + st.dt)) • alg1LiteralEffDir F Jac th st
          jac := alg1LiteralEffJac Jac th st
          newtonDir := alg1LiteralEffDir F Jac th st
          dt := updateDt th st.dt (alg1TrialRho F Jac th st)
          rho := alg1TrialRho F Jac th st
          flag := true }) ∨
    (¬(st.flag = true ∧ F st.x = 0) ∧ alg1TrialRho F Jac th st < th.etaA ∧
      alg1LiteralStep F Jac th st =
        { x := st.x
          jac := alg1LiteralEffJac Jac th st
          newtonDir := alg1LiteralEffDir F Jac th st
          dt := updateDt th st.dt (alg1TrialRho F Jac th st)
          rho := alg1TrialRho F Jac th st
          flag := false }) := by
  by_cases hstop : st.flag = true ∧ F st.x = 0
  · exact Or.inl ⟨hstop.1, hstop.2, by rw [alg1LiteralStep_def, ite_eq_left hstop]⟩
  · rw [alg1LiteralStep_def, ite_eq_right hstop]
    dsimp only
    by_cases hacc : th.etaA ≤ alg1TrialRho F Jac th st
    · exact Or.inr (Or.inl ⟨hstop, hacc, ite_eq_left hacc⟩)
    · exact Or.inr (Or.inr ⟨hstop, lt_of_not_ge hacc, ite_eq_right hacc⟩)

/-- At every step `k` along `alg1LiteralIter`, `alg1LiteralEffDir` equals
`newtonStep (alg1LiteralEffJac ...) (F x_k)`. -/
theorem alg1LiteralIter_effDir_eq {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alg1LiteralEffDir F Jac th (alg1LiteralIter F Jac th x0 k) =
      newtonStep (alg1LiteralEffJac Jac th (alg1LiteralIter F Jac th x0 k))
        (F (alg1LiteralIter F Jac th x0 k).x) := by
  induction k with
  | zero => simp [alg1LiteralEffDir_def]
  | succ k ih =>
    rw [alg1LiteralIter_succ]
    let st := alg1LiteralIter F Jac th x0 k
    rcases alg1LiteralStep_cases F Jac th st with ⟨hflag, _, hst⟩ | ⟨_, _, hst⟩ | ⟨_, _, hst⟩
    · rw [hst, alg1LiteralEffDir_def, ite_eq_left hflag]
    · rw [hst, alg1LiteralEffDir_def, ite_eq_left rfl]
    · rw [hst, alg1LiteralEffDir_def, ite_eq_right (by simp)]
      have hj : alg1LiteralEffJac Jac th
          { x := st.x, jac := alg1LiteralEffJac Jac th st,
            newtonDir := alg1LiteralEffDir F Jac th st,
            dt := updateDt th st.dt (alg1TrialRho F Jac th st),
            rho := alg1TrialRho F Jac th st, flag := false } =
          alg1LiteralEffJac Jac th st := by
        rw [alg1LiteralEffJac_def, ite_eq_right (by simp)]
      rw [hj]
      exact ih

/-- Time steps remain strictly positive along every `alg1LiteralIter` trajectory. -/
theorem alg1LiteralIter_dt_pos {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 < (alg1LiteralIter F Jac th x0 k).dt := by
  induction k with
  | zero => simp [hth.dt0_pos]
  | succ k ih =>
    rw [alg1LiteralIter_succ]
    rcases alg1LiteralStep_cases F Jac th (alg1LiteralIter F Jac th x0 k) with
      ⟨_, _, hst⟩ | ⟨_, _, hst⟩ | ⟨_, _, hst⟩
    · rw [hst]; exact ih
    · rw [hst]; exact updateDt_pos hth ih _
    · rw [hst]; exact updateDt_pos hth ih _

/-- Residual norm non-increase across a single `alg1LiteralStep`. -/
theorem norm_alg1LiteralStep_x_le {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) {st : Alg1LiteralIterate m n}
    (hdt : 0 ≤ st.dt) :
    ‖F (alg1LiteralStep F Jac th st).x‖ ≤ ‖F st.x‖ := by
  rcases alg1LiteralStep_cases F Jac th st with ⟨_, _, hst⟩ | ⟨_, hacc, hst⟩ | ⟨_, _, hst⟩
  · rw [hst]
  · rw [hst]
    dsimp only
    by_cases h0 : F st.x = 0
    · exfalso
      have hrho_le : alg1TrialRho F Jac th st ≤ 0 := by
        dsimp [alg1TrialRho]
        split_ifs
        · norm_num
        · simp [h0]
      linarith [hth.etaA_pos, hrho_le, hacc]
    · have hpos_ratio : 0 < (‖F st.x‖ - ‖F (st.x + (st.dt / (1 + st.dt)) •
          alg1LiteralEffDir F Jac th st)‖) / ((st.dt / (1 + st.dt)) * ‖F st.x‖) := by
        dsimp [alg1TrialRho] at hacc
        split_ifs at hacc
        · linarith [hth.etaA_pos]
        · exact lt_of_lt_of_le hth.etaA_pos hacc
      have h1dt : 0 < 1 + st.dt := by linarith
      have hdt_ne : st.dt ≠ 0 := fun hz ↦ by simp [hz] at hpos_ratio
      have hdt_pos : 0 < st.dt := lt_of_le_of_ne hdt (Ne.symm hdt_ne)
      have hden_pos : 0 < (st.dt / (1 + st.dt)) * ‖F st.x‖ :=
        mul_pos (div_pos hdt_pos h1dt) (norm_pos_iff.mpr h0)
      have hmul := mul_pos hpos_ratio hden_pos
      rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
      linarith
  · rw [hst]

/-- Residual norm sequence `k ↦ ‖F (alg1LiteralIter F Jac th x0 k).x‖` is antitone. -/
theorem norm_alg1LiteralIter_x_antitone {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k ↦ ‖F (alg1LiteralIter F Jac th x0 k).x‖) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [alg1LiteralIter_succ]
    exact norm_alg1LiteralStep_x_le F Jac hth (alg1LiteralIter_dt_pos F Jac hth x0 k).le

/-- Whenever all steps `j < k` have `F (updjk1Iter ... j).x ≠ 0` and are accepted,
`alg1LiteralIter` and `updjk1Iter` agree on `x`, `dt`, `rho`, `flag = true`, and effective
Jacobian. -/
theorem alg1LiteralIter_eq_updjk1Iter_of_accepted_before {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hne : ∀ j < k, F (updjk1Iter F Jac th x0 j).x ≠ 0)
    (hacc : ∀ j < k, (updjk1Iter F Jac th x0 (j + 1)).accepted = true) :
    (alg1LiteralIter F Jac th x0 k).x = (updjk1Iter F Jac th x0 k).x ∧
    (alg1LiteralIter F Jac th x0 k).dt = (updjk1Iter F Jac th x0 k).dt ∧
    (alg1LiteralIter F Jac th x0 k).rho = (updjk1Iter F Jac th x0 k).rho ∧
    (alg1LiteralIter F Jac th x0 k).flag = true ∧
    alg1LiteralEffJac Jac th (alg1LiteralIter F Jac th x0 k) =
      (updjk1Iter F Jac th x0 k).jac := by
  induction k with
  | zero =>
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    rw [alg1LiteralIter_zero, updjk1Iter_zero, alg1LiteralEffJac_def, alg1LiteralInit_flag,
      alg1LiteralInit_rho, alg1LiteralInit_x, alg1LiteralInit_jac, updjk1Init_jac]
    have hnot : ¬(true = true ∧ th.eta1 < |(1 : ℝ) - 1|) := by
      simp [not_lt.mpr hth.eta1_pos.le]
    exact ite_eq_right hnot
  | succ k ih =>
    obtain ⟨hx, hdt, hrho, hflag, hjac⟩ := ih
      (fun j hj ↦ hne j (hj.trans (Nat.lt_succ_self k)))
      (fun j hj ↦ hacc j (hj.trans (Nat.lt_succ_self k)))
    have h0 : F (updjk1Iter F Jac th x0 k).x ≠ 0 := hne k (Nat.lt_succ_self k)
    have h0' : F (alg1LiteralIter F Jac th x0 k).x ≠ 0 := by rwa [hx]
    have hacck := hacc k (Nat.lt_succ_self k)
    rw [updjk1Iter_succ, updjk1Step_def, ite_eq_right h0] at hacck
    dsimp only at hacck
    have hge : th.etaA ≤ effectiveTrustRatio F (updjk1Iter F Jac th x0 k).x
        (updjk1Iter F Jac th x0 k).dt (updjk1Iter F Jac th x0 k).jac := by
      by_contra hnot_ge
      rw [ite_eq_right hnot_ge] at hacck
      simp at hacck
    have hdir_eq : ((alg1LiteralIter F Jac th x0 k).dt /
        (1 + (alg1LiteralIter F Jac th x0 k).dt)) •
        alg1LiteralEffDir F Jac th (alg1LiteralIter F Jac th x0 k) =
        gcnmStep (updjk1Iter F Jac th x0 k).dt (updjk1Iter F Jac th x0 k).jac
          (F (updjk1Iter F Jac th x0 k).x) := by
      rw [alg1LiteralIter_effDir_eq, hjac, hx, hdt, gcnmStep_def]
    have hrho_eq :
        (if ‖F (alg1LiteralIter F Jac th x0 k).x‖ <
            ‖F (alg1LiteralIter F Jac th x0 k).x +
              alg1LiteralEffJac Jac th (alg1LiteralIter F Jac th x0 k)
                (((alg1LiteralIter F Jac th x0 k).dt /
                  (1 + (alg1LiteralIter F Jac th x0 k).dt)) •
                  alg1LiteralEffDir F Jac th (alg1LiteralIter F Jac th x0 k))‖ then -1
          else (‖F (alg1LiteralIter F Jac th x0 k).x‖ -
              ‖F ((alg1LiteralIter F Jac th x0 k).x +
                ((alg1LiteralIter F Jac th x0 k).dt /
                  (1 + (alg1LiteralIter F Jac th x0 k).dt)) •
                  alg1LiteralEffDir F Jac th (alg1LiteralIter F Jac th x0 k))‖) /
            (((alg1LiteralIter F Jac th x0 k).dt /
              (1 + (alg1LiteralIter F Jac th x0 k).dt)) *
              ‖F (alg1LiteralIter F Jac th x0 k).x‖)) =
        effectiveTrustRatio F (updjk1Iter F Jac th x0 k).x
          (updjk1Iter F Jac th x0 k).dt (updjk1Iter F Jac th x0 k).jac := by
      rw [hdir_eq, hjac, hx, hdt, effectiveTrustRatio_def, trustRatio_def]
    have hnot_stop : ¬((alg1LiteralIter F Jac th x0 k).flag = true ∧
        F (alg1LiteralIter F Jac th x0 k).x = 0) := fun ⟨_, hz⟩ ↦ h0' hz
    rw [alg1LiteralIter_succ, updjk1Iter_succ, alg1LiteralStep_def, updjk1Step_def,
      ite_eq_right hnot_stop, ite_eq_right h0]
    dsimp only
    rw [hrho_eq, hdir_eq, hx, hdt, hjac, ite_eq_left hge, ite_eq_left hge]
    dsimp only
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [alg1LiteralEffJac_def, updjk1NextJac_def]
    dsimp only
    by_cases hle : |1 - effectiveTrustRatio F (updjk1Iter F Jac th x0 k).x
        (updjk1Iter F Jac th x0 k).dt (updjk1Iter F Jac th x0 k).jac| ≤ th.eta1
    · rw [ite_eq_left hle, ite_eq_right (fun ⟨_, hlt⟩ ↦ (not_lt.mpr hle) hlt)]
    · rw [ite_eq_right hle, ite_eq_left ⟨rfl, lt_of_not_ge hle⟩]

/-- If every nonzero-residual step of `updjk1Iter` is accepted, then `alg1LiteralIter` and
`updjk1Iter` generate the exact same iterate sequence `x_k` for all `k : ℕ`. -/
theorem alg1LiteralIter_x_eq_updjk1Iter_x_of_forall_accepted {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) (x0 : EuclideanSpace ℝ (Fin n))
    (hacc : ∀ j, F (updjk1Iter F Jac th x0 j).x ≠ 0 →
      (updjk1Iter F Jac th x0 (j + 1)).accepted = true) (k : ℕ) :
    (alg1LiteralIter F Jac th x0 k).x = (updjk1Iter F Jac th x0 k).x := by
  by_cases hne : ∀ j < k, F (updjk1Iter F Jac th x0 j).x ≠ 0
  · exact (alg1LiteralIter_eq_updjk1Iter_of_accepted_before F Jac hth x0 k hne
      (fun j hj ↦ hacc j (hne j hj))).1
  · push Not at hne
    classical
    let j0 := Nat.find hne
    have hj0_lt : j0 < k := (Nat.find_spec hne).1
    have hj0_zero : F (updjk1Iter F Jac th x0 j0).x = 0 := (Nat.find_spec hne).2
    have hbefore : ∀ j < j0, F (updjk1Iter F Jac th x0 j).x ≠ 0 :=
      fun j hj h0 ↦ Nat.find_min hne hj ⟨hj.trans hj0_lt, h0⟩
    have heq_j0 := alg1LiteralIter_eq_updjk1Iter_of_accepted_before F Jac hth x0 j0 hbefore
      (fun j hj ↦ hacc j (hbefore j hj))
    have hu_const : ∀ t, (updjk1Iter F Jac th x0 (j0 + t)).x =
        (updjk1Iter F Jac th x0 j0).x := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        have ht0 : F (updjk1Iter F Jac th x0 (j0 + t)).x = 0 := by rwa [ih]
        rw [Nat.add_succ, updjk1Iter_succ, updjk1Step_def, ite_eq_left ht0]
        exact ih
    have ha_const : ∀ t, alg1LiteralIter F Jac th x0 (j0 + t) =
        alg1LiteralIter F Jac th x0 j0 := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Nat.add_succ, alg1LiteralIter_succ, ih, alg1LiteralStep_def,
          ite_eq_left ⟨heq_j0.2.2.2.1, by rw [heq_j0.1, hj0_zero]⟩]
    have hk : k = j0 + (k - j0) := (Nat.add_sub_cancel' hj0_lt.le).symm
    rw [hk, ha_const, hu_const, heq_j0.1]

/-- Structural divergence on a rejected frozen step: when `alg1LiteralStep` rejects at a nonzero
residual (`flag` becomes `false`) while the active effective Jacobian was frozen
(`alg1LiteralEffJac Jac th st ≠ Jac st.x`), `updjk1NextJac` refreshes to `Jac st.x` whereas
`alg1LiteralStep` retains the stale Jacobian `alg1LiteralEffJac Jac th st ≠ Jac st.x`. -/
theorem alg1LiteralStep_effJac_ne_updjk1_of_rejected_frozen {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {th : TrustRegionThresholds} (hth : th.Admissible) {st : Alg1LiteralIterate m n}
    (h0 : F st.x ≠ 0) (hrej : (alg1LiteralStep F Jac th st).flag = false)
    (hfrozen : alg1LiteralEffJac Jac th st ≠ Jac st.x) :
    let st' := alg1LiteralStep F Jac th st
    th.eta1 < |1 - st'.rho| ∧
    updjk1NextJac Jac th (alg1LiteralEffJac Jac th st) st'.x st'.rho = Jac st.x ∧
    alg1LiteralEffJac Jac th st' = alg1LiteralEffJac Jac th st ∧
    alg1LiteralEffJac Jac th st' ≠
      updjk1NextJac Jac th (alg1LiteralEffJac Jac th st) st'.x st'.rho := by
  have hnot_stop : ¬(st.flag = true ∧ F st.x = 0) := fun ⟨_, hz⟩ ↦ h0 hz
  rw [alg1LiteralStep_def, ite_eq_right hnot_stop] at hrej ⊢
  dsimp only at hrej ⊢
  set rhoNew := if ‖F st.x‖ < ‖F st.x + alg1LiteralEffJac Jac th st
      ((st.dt / (1 + st.dt)) • alg1LiteralEffDir F Jac th st)‖ then (-1 : ℝ)
    else (‖F st.x‖ - ‖F (st.x + (st.dt / (1 + st.dt)) •
      alg1LiteralEffDir F Jac th st)‖) / ((st.dt / (1 + st.dt)) * ‖F st.x‖)
  by_cases hge : th.etaA ≤ rhoNew
  · rw [ite_eq_left hge] at hrej
    simp at hrej
  · rw [ite_eq_right hge]
    have hrho_lt := lt_of_not_ge hge
    have hgt : th.eta1 < |1 - rhoNew| := by
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      linarith [hth.etaA_add_eta1_lt_one, hrho_lt]
    have hupd : updjk1NextJac Jac th (alg1LiteralEffJac Jac th st) st.x rhoNew = Jac st.x := by
      rw [updjk1NextJac_def, ite_eq_right (not_le.mpr hgt)]
    have heff : alg1LiteralEffJac Jac th
        { x := st.x
          jac := alg1LiteralEffJac Jac th st
          newtonDir := alg1LiteralEffDir F Jac th st
          dt := updateDt th st.dt rhoNew
          rho := rhoNew
          flag := false } = alg1LiteralEffJac Jac th st := by
      rw [alg1LiteralEffJac_def, ite_eq_right (by simp)]
    refine ⟨hgt, hupd, heff, ?_⟩
    rw [heff, hupd]
    exact hfrozen

end StepMajorants

end Papers.arxiv_2103_05829
