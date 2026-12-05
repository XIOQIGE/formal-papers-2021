module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Asadi, Sarah Nurre Pinkley, "A
   Monotone Approximate Dynamic Programming Approach for the Stochastic Scheduling, Allocation,
   and Inventory Replenishment Problem: Applications to Drone and Electric Vehicle Battery Swap
   Stations", arXiv:2105.07026, https://arxiv.org/abs/2105.07026, DOI:
   https://doi.org/10.1287/trsc.2021.1108. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07026.MetricsAndInit

import Mathlib.Tactic.Positivity

/-!
# End-to-End MADP-RB Regression Initialization Pipeline (Section 6.2, Algorithm 1 Lines 1–6)

Formalization of Algorithm 1 lines 1–6 (`\label{alg:Amin}`,
`TS_Manuscript.tex:664–748`) of Asadi and Nurre Pinkley (`arXiv:2105.07026v1`):
- Combined training sample index `madpRbTrainIndex` with `Fintype` instance
  `instFintypeMadpRbTrainIndex`;
- Combined OLS design matrix `madpRbDesignMatrix`, backward-induction target vector
  `madpRbTargetVec`, fitted regression coefficients `madpRbCoeffs`, and station initialization
  `BatterySwapStation.madpRbInit` with monotonicity preservation (`madpRbInit_monotone`);
- Concrete 3-iteration full-rank witness (`madpRb_fullRank_witness`) and non-degenerate positive
  parameter / two-point demand witness with strictly positive estimated state slopes
  (`madpRb_nondegenerate_coeffs_witness`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2105_07026

/-! ### 3. End-to-End MADP-RB Regression Initialization Pipeline (Algorithm 1 Lines 1–6) -/

/-- Combined training sample index set across Algorithm 1 lines 2–5:
tuples `(iter, t, s1, s2)` ranging over `iter ∈ {0, ..., maxIterations}`, decision epochs
`t < (subSt iter).horizon`, and states `(s1, s2)` of the `iter`-th small SAIRP instance. -/
def madpRbTrainIndex {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) : Type :=
  (iter : Fin (maxIterations + 1)) × Fin (subSt iter).horizon ×
    Fin ((subSt iter).batteries + 1) × Fin ((subSt iter).gridSteps + 2)

instance instFintypeMadpRbTrainIndex {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) :
    Fintype (madpRbTrainIndex subSt) :=
  inferInstanceAs (Fintype ((iter : Fin (maxIterations + 1)) × Fin (subSt iter).horizon ×
    Fin ((subSt iter).batteries + 1) × Fin ((subSt iter).gridSteps + 2)))

/-- Combined OLS design matrix assembled from all training samples in Algorithm 1 lines 2–5. -/
def madpRbDesignMatrix {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) :
    Matrix (madpRbTrainIndex subSt) (Fin 5) ℝ :=
  Matrix.of fun idx j ↦
    regFeatureVec (subSt idx.1).batteries idx.2.1.1 (idx.2.2.1, idx.2.2.2) (subSt idx.1).capVal j

lemma madpRbDesignMatrix_def {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) :
    madpRbDesignMatrix subSt = Matrix.of fun idx j ↦
      regFeatureVec (subSt idx.1).batteries idx.2.1.1 (idx.2.2.1, idx.2.2.2)
        (subSt idx.1).capVal j := rfl

/-- Combined target vector of exact backward-induction optimal values $u^{\mathrm{iter}}_t(s_t)$
across Algorithm 1 lines 2–5 (`\label{alg:Amin}` line 4). -/
def madpRbTargetVec {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) :
    madpRbTrainIndex subSt → ℝ :=
  fun idx ↦ (subSt idx.1).optValue idx.2.1.1 (idx.2.2.1, idx.2.2.2)

lemma madpRbTargetVec_def {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) (idx : madpRbTrainIndex subSt) :
    madpRbTargetVec subSt idx = (subSt idx.1).optValue idx.2.1.1 (idx.2.2.1, idx.2.2.2) := rfl

/-- Ordinary least squares regression coefficients $\hat{h}$ fitted to `madpRbDesignMatrix subSt`
and `madpRbTargetVec subSt` (`\label{alg:Amin}` line 6). -/
def madpRbCoeffs {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) : Fin 5 → ℝ :=
  regOlsCoeffs (madpRbDesignMatrix subSt) (madpRbTargetVec subSt)

lemma madpRbCoeffs_def {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) :
    madpRbCoeffs subSt = regOlsCoeffs (madpRbDesignMatrix subSt) (madpRbTargetVec subSt) := rfl

namespace BatterySwapStation

/-- End-to-end MADP-RB regression-based initial value function $\overline{V}^0_t(s_t)$ for target
station `st`, fitted from small-instance BI solves `subSt` (`\label{alg:Amin}` lines 1–6). -/
def madpRbInit (st : BatterySwapStation) {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) :
    ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ :=
  st.regInitValue (madpRbCoeffs subSt)

lemma madpRbInit_def (st : BatterySwapStation) {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation) :
    st.madpRbInit subSt = st.regInitValue (madpRbCoeffs subSt) := rfl

/-- Monotonicity of `st.madpRbInit subSt t` on $S^1 \times S^2$ whenever the fitted state slopes
`madpRbCoeffs subSt 2` and `madpRbCoeffs subSt 3` are nonnegative. -/
theorem madpRbInit_monotone (st : BatterySwapStation) {maxIterations : ℕ}
    (subSt : Fin (maxIterations + 1) → BatterySwapStation)
    (hh2 : 0 ≤ madpRbCoeffs subSt 2) (hh3 : 0 ≤ madpRbCoeffs subSt 3) (t : ℕ) :
    Monotone (st.madpRbInit subSt t) :=
  st.regInitValue_monotone hh2 hh3 t

end BatterySwapStation

private lemma madpRbDesignMatrix_fullRank_of (subSt : Fin (2 + 1) → BatterySwapStation)
    (hbat0 : (subSt 0).batteries = 2) (hbat1 : (subSt 1).batteries = 3)
    (hhor : ∀ i : Fin 3, 2 ≤ (subSt i).horizon)
    (hcap0 : ∀ i : Fin 3, (subSt i).capVal 0 = 0)
    (hcap1 : ∀ h : 1 < (subSt 0).gridSteps + 2, (subSt 0).capVal ⟨1, h⟩ = 4 / 5) :
    IsUnit (ProbabilityTheory.gramMatrix (madpRbDesignMatrix subSt)).det := by
  rw [ProbabilityTheory.isUnit_det_gramMatrix_iff_injective]
  intro u v huv
  let idx₀ : madpRbTrainIndex subSt :=
    ⟨0, ⟨0, by have := hhor 0; omega⟩, 0, 0⟩
  let idx₁ : madpRbTrainIndex subSt :=
    ⟨1, ⟨0, by have := hhor 1; omega⟩, 0, 0⟩
  let idx₂ : madpRbTrainIndex subSt :=
    ⟨0, ⟨0, by have := hhor 0; omega⟩, ⟨1, by omega⟩, 0⟩
  let idx₃ : madpRbTrainIndex subSt :=
    ⟨0, ⟨0, by have := hhor 0; omega⟩, 0, ⟨1, by have := (subSt 0).gridSteps_pos; omega⟩⟩
  let idx₄ : madpRbTrainIndex subSt :=
    ⟨0, ⟨1, by have := hhor 0; omega⟩, 0, 0⟩
  have h0 := congrFun huv idx₀
  have h1 := congrFun huv idx₁
  have h2 := congrFun huv idx₂
  have h3 := congrFun huv idx₃
  have h4 := congrFun huv idx₄
  simp only [madpRbDesignMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    regFeatureVec_def, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  dsimp only [idx₀, idx₁, idx₂, idx₃, idx₄] at h0 h1 h2 h3 h4
  simp only [hbat0, hbat1, hcap0, hcap1] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  ext j
  fin_cases j <;> dsimp <;> linarith

/-- Concrete 3-iteration small-SAIRP full-rank witness (`maxIterations = 2`, $M \in \{2, 3, 4\}$,
horizon $2$, `TS_Manuscript.tex:665, 726`): the combined regression design matrix
`madpRbDesignMatrix subSt` has injective `mulVec` and hence invertible Gram determinant
`IsUnit (ProbabilityTheory.gramMatrix (madpRbDesignMatrix subSt)).det`. -/
theorem madpRb_fullRank_witness :
    let subSt : Fin (2 + 1) → BatterySwapStation := fun iter ↦
      { batteries := iter.1 + 2
        batteries_pos := by omega
        plugins := 2
        horizon := 2
        horizon_pos := by decide
        threshold := 4 / 5
        threshold_pos := by norm_num
        threshold_lt_one := by norm_num
        gridSteps := 1
        gridSteps_pos := by decide
        eps := 1 / 5
        eps_pos := by norm_num
        grid_end := by norm_num
        degradation := 1 / 50
        degradation_nonneg := by norm_num
        degradation_le_one := by norm_num
        beta := 1
        beta_nonneg := by norm_num
        chargeCost := fun _ ↦ 0
        chargeCost_nonneg := fun _ ↦ le_rfl
        dischargeRev := fun _ ↦ 0
        dischargeRev_nonneg := fun _ ↦ le_rfl
        dischargeRev_le_beta := fun _ ↦ by norm_num
        replaceCost := fun _ ↦ 0
        replaceCost_nonneg := fun _ ↦ le_rfl
        demand := fun _ ↦ PMF.pure 0 }
    IsUnit (ProbabilityTheory.gramMatrix (madpRbDesignMatrix subSt)).det := by
  intro subSt
  refine madpRbDesignMatrix_fullRank_of subSt rfl rfl (fun _ ↦ le_rfl)
    (fun i ↦ (subSt i).capVal_zero) fun h ↦ ?_
  rw [BatterySwapStation.capVal_def]
  norm_num [subSt]

private def twoPointDemand01 : PMF ℕ :=
  (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ENNReal))
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])).map Fin.val

private lemma twoPointDemand01_zero : twoPointDemand01 0 = 1 / 2 := by
  rw [twoPointDemand01, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  simp [one_div]

private lemma twoPointDemand01_one : twoPointDemand01 1 = 1 / 2 := by
  rw [twoPointDemand01, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  simp [one_div]

private def madpRbNondegenStation (M : ℕ) (hM : 0 < M) : BatterySwapStation where
  batteries := M
  batteries_pos := hM
  plugins := 1
  horizon := 2
  horizon_pos := by decide
  threshold := 4 / 5
  threshold_pos := by norm_num
  threshold_lt_one := by norm_num
  gridSteps := 1
  gridSteps_pos := by decide
  eps := 1 / 5
  eps_pos := by norm_num
  grid_end := by norm_num
  degradation := 1 / 50
  degradation_nonneg := by norm_num
  degradation_le_one := by norm_num
  beta := 10
  beta_nonneg := by norm_num
  chargeCost := fun _ ↦ 100
  chargeCost_nonneg := fun _ ↦ by norm_num
  dischargeRev := fun _ ↦ 1
  dischargeRev_nonneg := fun _ ↦ by norm_num
  dischargeRev_le_beta := fun _ ↦ by norm_num
  replaceCost := fun _ ↦ 100
  replaceCost_nonneg := fun _ ↦ by norm_num
  demand := fun _ ↦ twoPointDemand01

private lemma madpRbNondegen_capVal (M : ℕ) (hM : 0 < M)
    (s2 : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) :
    (madpRbNondegenStation M hM).capVal s2 =
      if s2 = 0 then 0 else if s2 = 1 then 4 / 5 else 1 := by
  rcases s2 with ⟨_ | _ | _ | k, hk⟩
  · have hz : (⟨0, hk⟩ : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) = 0 := rfl
    rw [hz, BatterySwapStation.capVal_zero]
    simp
  · have heq1 : (⟨1, hk⟩ : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) = 1 := rfl
    rw [BatterySwapStation.capVal_def]
    simp only [heq1, Fin.one_eq_zero_iff, ↓reduceIte]
    norm_num [madpRbNondegenStation]
  · have hne0 : (⟨2, hk⟩ : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨2, hk⟩ : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; dsimp [madpRbNondegenStation] at this; omega
    rw [BatterySwapStation.capVal_def]
    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)]
    norm_num [madpRbNondegenStation]
  · exact absurd hk (by dsimp [madpRbNondegenStation]; omega)

private lemma madpRbNondegen_swapRate (M : ℕ) (hM : 0 < M)
    (s2 : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) :
    (madpRbNondegenStation M hM).swapRate s2 =
      if s2 = 0 then 0 else if s2 = 1 then 10 else 20 := by
  rcases s2 with ⟨_ | _ | _ | k, hk⟩
  · have hz : (⟨0, hk⟩ : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) = 0 := rfl
    rw [hz, BatterySwapStation.swapRate_absorbing]
    simp
  · have heq1 : (⟨1, hk⟩ : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) = 1 := rfl
    rw [BatterySwapStation.swapRate_def, madpRbNondegen_capVal]
    simp only [heq1, Fin.one_eq_zero_iff, ↓reduceIte]
    norm_num [madpRbNondegenStation]
  · have hne0 : (⟨2, hk⟩ : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨2, hk⟩ : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; dsimp [madpRbNondegenStation] at this; omega
    rw [BatterySwapStation.swapRate_def, madpRbNondegen_capVal]
    simp only [hne0, hne1, ↓reduceIte]
    norm_num [madpRbNondegenStation]
  · exact absurd hk (by dsimp [madpRbNondegenStation]; omega)

private lemma madpRbNondegen_nextCap_zero (M : ℕ) (hM : 0 < M)
    (s2 : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) :
    (madpRbNondegenStation M hM).nextCap s2 (0, 0) = s2 := by
  let st := madpRbNondegenStation M hM
  change st.nextCap s2 (0, 0) = s2
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hraw : ∀ x : Fin (st.gridSteps + 2), st.rawNextCap x (0, 0) = st.capVal x := fun x ↦ by
    rw [BatterySwapStation.rawNextCap_eq_simplified]
    simp only [posAction_zero, negAction_zero, Nat.cast_zero, add_zero, mul_zero, sub_zero]
    change st.capVal x * (M : ℝ) / (M : ℝ) = st.capVal x
    field_simp [hM0]
  rcases s2 with ⟨_ | _ | _ | k, hk⟩
  · have hz : (⟨0, hk⟩ : Fin (st.gridSteps + 2)) = 0 := rfl
    rw [hz]
    exact st.nextCap_absorbing (0, 0)
  · have heq1 : (⟨1, hk⟩ : Fin (st.gridSteps + 2)) = 1 := rfl
    have hidx : st.roundGridIndex (st.rawNextCap ⟨1, hk⟩ (0, 0)) = 0 := by
      rw [hraw, madpRbNondegen_capVal, BatterySwapStation.roundGridIndex_def, round_eq]
      have hval : (((if (⟨1, hk⟩ : Fin (st.gridSteps + 2)) = 0 then (0 : ℝ) else
          if (⟨1, hk⟩ : Fin (st.gridSteps + 2)) = 1 then 4 / 5 else 1) - st.threshold) /
          st.eps + 1 / 2) = 1 / 2 := by
        simp only [heq1, Fin.one_eq_zero_iff, ↓reduceIte]
        norm_num [st, madpRbNondegenStation]
      rw [hval]
      exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [heq1] at hidx ⊢
    rw [BatterySwapStation.nextCap_def]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp))]
    simp only [hidx]
    ext
    dsimp [st, madpRbNondegenStation]
    decide
  · have hne0 : (⟨2, hk⟩ : Fin (st.gridSteps + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨2, hk⟩ : Fin (st.gridSteps + 2)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; dsimp [st, madpRbNondegenStation] at this; omega
    have hidx : st.roundGridIndex (st.rawNextCap ⟨2, hk⟩ (0, 0)) = 1 := by
      rw [hraw, madpRbNondegen_capVal, BatterySwapStation.roundGridIndex_def, round_eq]
      have hval : (((if (⟨2, hk⟩ : Fin (st.gridSteps + 2)) = 0 then (0 : ℝ) else
          if (⟨2, hk⟩ : Fin (st.gridSteps + 2)) = 1 then 4 / 5 else 1) - st.threshold) /
          st.eps + 1 / 2) = 3 / 2 := by
        simp only [hne0, hne1, ↓reduceIte]
        norm_num [st, madpRbNondegenStation]
      rw [hval]
      exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [BatterySwapStation.nextCap_def]
    simp only [hne0, ↓reduceIte, hidx]
    ext
    dsimp [st, madpRbNondegenStation]
    decide
  · exact absurd hk (by dsimp [st, madpRbNondegenStation]; omega)

private lemma madpRbNondegen_nextCap_neg_le {M : ℕ} (hM : 0 < M)
    (s2 : Fin ((madpRbNondegenStation M hM).gridSteps + 2)) (a1 : ℤ) :
    (madpRbNondegenStation M hM).nextCap s2 (a1, 0) ≤ s2 := by
  let st := madpRbNondegenStation M hM
  change st.nextCap s2 (a1, 0) ≤ s2
  by_cases hs2 : s2 = 0
  · subst hs2
    exact le_of_eq (st.nextCap_absorbing (a1, 0))
  · have hraw : st.rawNextCap s2 (a1, 0) ≤ st.rawNextCap s2 (0, 0) := by
      rw [BatterySwapStation.rawNextCap_eq_simplified,
        BatterySwapStation.rawNextCap_eq_simplified]
      have hMpos : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
      have hdeg : 0 ≤ st.degradation * ((posAction a1 : ℝ) + (negAction a1 : ℝ)) := by
        have hnn : 0 ≤ (posAction a1 : ℝ) + (negAction a1 : ℝ) := by positivity
        exact mul_nonneg st.degradation_nonneg hnn
      simp only [Nat.cast_zero, sub_zero, posAction_zero, negAction_zero, add_zero, mul_zero]
      exact div_le_div_of_nonneg_right (by linarith) hMpos.le
    have hidx : st.roundGridIndex (st.rawNextCap s2 (a1, 0)) ≤
        st.roundGridIndex (st.rawNextCap s2 (0, 0)) := st.roundGridIndex_mono hraw
    have hle : st.nextCap s2 (a1, 0) ≤ st.nextCap s2 (0, 0) := by
      rw [BatterySwapStation.nextCap_def, BatterySwapStation.nextCap_def]
      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hs2)]
      split_ifs with h1 h2
      · exact Fin.mk_le_mk.mpr (Nat.succ_le_succ (min_le_min_right _ (by omega)))
      · omega
      · exact Fin.zero_le _
      · exact le_rfl
    exact hle.trans_eq (madpRbNondegen_nextCap_zero M hM s2)

private lemma madpRbNondegen_sum_cappedDemand_toReal (M : ℕ) (hM : 0 < M) (t : ℕ) :
    ∑ d : Fin ((madpRbNondegenStation M hM).batteries + 1),
      ((madpRbNondegenStation M hM).cappedDemand t d).toReal = 1 := by
  let st := madpRbNondegenStation M hM
  change ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal = 1
  have hsum : ∑ d : Fin (st.batteries + 1), st.cappedDemand t d = 1 := by
    simpa [tsum_fintype] using (st.cappedDemand t).tsum_coe
  have htoReal : (∑ d : Fin (st.batteries + 1), st.cappedDemand t d).toReal =
      ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal :=
    ENNReal.toReal_sum fun d _ ↦ (st.cappedDemand t).apply_ne_top d
  rw [← htoReal, hsum, ENNReal.toReal_one]

private lemma transitionMap_eq (st : BatterySwapStation)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) (d : Fin (st.batteries + 1)) :
    st.transitionMap s a d = (st.nextCharge s a d.1, st.nextCap s.2 a) := rfl

private lemma optValue_eq (st : BatterySwapStation) (t : ℕ) :
    st.optValue t =
      ProbabilityTheory.fhOptValue (fun _ s ↦ st.feasActions s)
        (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward
        st.terminalReward st.horizon t := rfl

private lemma madpRbNondegen_actionVal_terminal_le (M : ℕ) (hM : 0 < M) (hM4 : M ≤ 4) (t : ℕ)
    (s : Fin ((madpRbNondegenStation M hM).batteries + 1) ×
      Fin ((madpRbNondegenStation M hM).gridSteps + 2)) :
    (∀ a ∈ (madpRbNondegenStation M hM).feasActions s,
        ProbabilityTheory.fhActionVal (madpRbNondegenStation M hM).transitionPMF
          (madpRbNondegenStation M hM).expectedReward t
          (madpRbNondegenStation M hM).terminalReward s a ≤
        (madpRbNondegenStation M hM).terminalReward s) ∧
      ProbabilityTheory.fhActionVal (madpRbNondegenStation M hM).transitionPMF
          (madpRbNondegenStation M hM).expectedReward t
          (madpRbNondegenStation M hM).terminalReward s (0, 0) =
        (madpRbNondegenStation M hM).terminalReward s := by
  let st := madpRbNondegenStation M hM
  change (∀ a ∈ st.feasActions s,
      ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t st.terminalReward s a ≤
        st.terminalReward s) ∧
      ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t st.terminalReward s
        (0, 0) = st.terminalReward s
  have hval : ∀ a : ℤ × ℕ,
      ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t st.terminalReward s a =
        ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal *
          (st.realizedReward t s a d.1 + st.terminalReward (st.transitionMap s a d)) := fun a ↦
    ProbabilityTheory.fhActionVal_disturbance_eq st.cappedDemand (fun _ ↦ st.transitionMap)
      (fun k s' a' d' ↦ st.realizedReward k s' a' d'.1) t st.terminalReward s a
  have hsum1 : ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal = 1 :=
    madpRbNondegen_sum_cappedDemand_toReal M hM t
  rcases s with ⟨s1, s2⟩
  by_cases hs2 : s2 = 0
  · subst hs2
    have h0 : ∀ a : ℤ × ℕ, ∀ d : Fin (st.batteries + 1),
        st.realizedReward t (s1, 0) a d.1 + st.terminalReward (st.transitionMap (s1, 0) a d) =
        st.terminalReward (s1, 0) := fun a d ↦ by
      rw [transitionMap_eq, st.nextCharge_absorbing, st.nextCap_absorbing,
        st.realizedReward_absorbing, st.terminalReward_absorbing, add_zero]
    refine ⟨fun a _ ↦ ?_, ?_⟩
    · rw [hval a]; simp_rw [h0 a, ← Finset.sum_mul, hsum1, one_mul]; exact le_rfl
    · rw [hval (0, 0)]; simp_rw [h0 (0, 0), ← Finset.sum_mul, hsum1, one_mul]
  · have hterm_eq : st.terminalReward (s1, s2) = st.swapRate s2 * (s1.1 : ℝ) := by
      rw [BatterySwapStation.terminalReward_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hs2
    have hzero : ∀ d : Fin (st.batteries + 1),
        st.realizedReward t (s1, s2) (0, 0) d.1 +
          st.terminalReward (st.transitionMap (s1, s2) (0, 0) d) =
        st.terminalReward (s1, s2) := fun d ↦ by
      have hfeas0 : ((0 : ℤ), (0 : ℕ)) ∈ st.feasActions (s1, s2) :=
        st.zero_mem_feasActions (s1, s2)
      have hnc : (st.nextCharge (s1, s2) (0, 0) d.1).1 = s1.1 - min d.1 s1.1 := by
        simpa using st.nextCharge_val_of_feas hs2 hfeas0 d.1
      have hcap : st.nextCap s2 (0, 0) = s2 := madpRbNondegen_nextCap_zero M hM s2
      have hle : min d.1 s1.1 ≤ s1.1 := min_le_right _ _
      rw [transitionMap_eq, BatterySwapStation.realizedReward_def,
        BatterySwapStation.terminalReward_def, hterm_eq]
      simp only [hs2, ↓reduceIte, hcap, posAction_zero, negAction_zero, Nat.cast_zero,
        Nat.sub_zero, mul_zero, sub_zero, add_zero, hnc, Nat.cast_sub hle]
      ring
    have hpt : ∀ a ∈ st.feasActions (s1, s2), ∀ d : Fin (st.batteries + 1),
        st.realizedReward t (s1, s2) a d.1 +
          st.terminalReward (st.transitionMap (s1, s2) a d) ≤
        st.terminalReward (s1, s2) := by
      intro a ha d
      rcases a with ⟨a1, a2⟩
      obtain ⟨_, ha1m, ha1p2, hp_le, hm_le⟩ := st.mem_feasActions_bounds ha
      dsimp only at ha1m ha1p2 hp_le hm_le
      have hplugins : st.plugins = 1 := rfl
      have hMbat : st.batteries = M := rfl
      have hbeta : st.beta = 10 := rfl
      have hcc : st.chargeCost t = 100 := rfl
      have hdr : st.dischargeRev t = 1 := rfl
      have hrc : st.replaceCost t = 100 := rfl
      have hterm_le : ∀ (s1' : Fin (st.batteries + 1)) (s2' : Fin (st.gridSteps + 2)) (r : ℝ),
          st.swapRate s2' ≤ r → st.terminalReward (s1', s2') ≤ r * (s1'.1 : ℝ) :=
        fun s1' s2' r hr ↦ by
          rw [BatterySwapStation.terminalReward_def]
          split_ifs
          · exact mul_nonneg ((st.swapRate_nonneg s2').trans hr) (Nat.cast_nonneg _)
          · exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
      have hnc : (st.nextCharge (s1, s2) (a1, a2) d.1).1 =
          s1.1 + a2 + posAction a1 - negAction a1 - min d.1 (s1.1 - negAction a1) :=
        st.nextCharge_val_of_feas hs2 ha d.1
      have hle_sw : min d.1 (s1.1 - negAction a1) ≤ s1.1 + a2 + posAction a1 - negAction a1 := by
        have := min_le_right d.1 (s1.1 - negAction a1); omega
      by_cases hact : 1 ≤ a2 ∨ 1 ≤ posAction a1
      · have hsr2 : st.swapRate (st.nextCap s2 (a1, a2)) ≤ 20 := by
          have := st.swapRate_le_two_beta (st.nextCap s2 (a1, a2)); linarith
        have ht_le := hterm_le (st.nextCharge (s1, s2) (a1, a2) d.1)
          (st.nextCap s2 (a1, a2)) 20 hsr2
        have hsr1 : st.swapRate s2 ≤ 20 := by have := st.swapRate_le_two_beta s2; linarith
        have hrew_le : st.realizedReward t (s1, s2) (a1, a2) d.1 ≤
            20 * ((min d.1 (s1.1 - negAction a1) : ℕ) : ℝ) -
              100 * (posAction a1 : ℝ) + (negAction a1 : ℝ) - 100 * (a2 : ℝ) := by
          rw [BatterySwapStation.realizedReward_def]
          simp only [hs2, ↓reduceIte, hcc, hdr, hrc]
          have hsw_nn : (0 : ℝ) ≤ (min d.1 (s1.1 - negAction a1) : ℕ) := Nat.cast_nonneg _
          nlinarith
        have hsum_cast : ((s1.1 + a2 + posAction a1 - negAction a1 -
            min d.1 (s1.1 - negAction a1) : ℕ) : ℝ) =
            (s1.1 : ℝ) + (a2 : ℝ) + (posAction a1 : ℝ) - (negAction a1 : ℝ) -
              ((min d.1 (s1.1 - negAction a1) : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle_sw, Nat.cast_sub (by omega)]; push_cast; ring
        have hbound : (s1.1 : ℝ) + (a2 : ℝ) + (posAction a1 : ℝ) ≤ 4 := by
          exact_mod_cast (by omega : s1.1 + a2 + posAction a1 ≤ 4)
        have hact_r : (1 : ℝ) ≤ (posAction a1 : ℝ) + (a2 : ℝ) := by
          rcases hact with h | h <;> exact_mod_cast (by omega : 1 ≤ posAction a1 + a2)
        have hm_r : (negAction a1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : negAction a1 ≤ 1)
        have hnn_term : 0 ≤ st.terminalReward (s1, s2) := st.terminalReward_nonneg (s1, s2)
        rw [transitionMap_eq]
        rw [hnc, hsum_cast] at ht_le
        linarith
      · have ha2_0 : a2 = 0 := by omega
        have hap_0 : posAction a1 = 0 := by omega
        subst ha2_0
        by_cases ha1_0 : a1 = 0
        · subst ha1_0; exact le_of_eq (hzero d)
        · have ha1_neg : a1 < 0 := by
            by_contra hge
            have hge0 : 0 ≤ a1 := not_lt.mp hge
            rw [posAction_of_nonneg hge0] at hap_0; omega
          have ham_1 : negAction a1 = 1 := by
            rw [negAction_of_neg ha1_neg] at hm_le ⊢; omega
          have hsr_le : st.swapRate (st.nextCap s2 (a1, 0)) ≤ st.swapRate s2 :=
            st.swapRate_mono (madpRbNondegen_nextCap_neg_le hM s2 a1)
          have hsr_ge10 : 10 ≤ st.swapRate s2 := by
            have := st.beta_le_swapRate hs2; linarith
          have ht_le := hterm_le (st.nextCharge (s1, s2) (a1, 0) d.1)
            (st.nextCap s2 (a1, 0)) (st.swapRate s2) hsr_le
          have hcast1 : ((s1.1 + 0 + posAction a1 - negAction a1 -
              min d.1 (s1.1 - negAction a1) : ℕ) : ℝ) =
              (s1.1 : ℝ) - 1 - ((min d.1 (s1.1 - 1) : ℕ) : ℝ) := by
            rw [hap_0, ham_1] at hle_sw ⊢
            rw [Nat.cast_sub hle_sw, Nat.cast_sub (by omega)]; push_cast; ring
          rw [transitionMap_eq]
          rw [hnc, hcast1] at ht_le
          rw [BatterySwapStation.realizedReward_def, hterm_eq]
          simp only [hs2, ↓reduceIte, hap_0, ham_1, hcc, hdr, hrc, Nat.cast_zero, Nat.cast_one,
            mul_zero, sub_zero, mul_one]
          linarith [ht_le]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rw [hval a]
      calc
        ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal *
            (st.realizedReward t (s1, s2) a d.1 +
              st.terminalReward (st.transitionMap (s1, s2) a d))
          ≤ ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal *
              st.terminalReward (s1, s2) :=
            Finset.sum_le_sum fun d _ ↦
              mul_le_mul_of_nonneg_left (hpt a ha d) ENNReal.toReal_nonneg
        _ = st.terminalReward (s1, s2) := by rw [← Finset.sum_mul, hsum1, one_mul]
    · rw [hval (0, 0)]
      simp_rw [hzero, ← Finset.sum_mul, hsum1, one_mul]

private lemma madpRbNondegen_optValue_eq_terminal (M : ℕ) (hM : 0 < M) (hM4 : M ≤ 4) (t : ℕ)
    (s : Fin ((madpRbNondegenStation M hM).batteries + 1) ×
      Fin ((madpRbNondegenStation M hM).gridSteps + 2)) :
    (madpRbNondegenStation M hM).optValue t s = (madpRbNondegenStation M hM).terminalReward s := by
  let st := madpRbNondegenStation M hM
  change st.optValue t s = st.terminalReward s
  have hbell : ∀ k s',
      ProbabilityTheory.fhOptBellmanOp (fun _ u ↦ st.feasActions u)
          (fun _ u ↦ st.feasActions_nonempty u) st.transitionPMF st.expectedReward k
          st.terminalReward s' = st.terminalReward s' := fun k s' ↦ by
    obtain ⟨hle, heq⟩ := madpRbNondegen_actionVal_terminal_le M hM hM4 k s'
    refine le_antisymm ?_ ?_
    · rw [ProbabilityTheory.fhOptBellmanOp_apply]
      exact Finset.sup'_le (st.feasActions_nonempty s') _ hle
    · calc
        st.terminalReward s'
          = ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward k
              st.terminalReward s' (0, 0) := heq.symm
        _ ≤ ProbabilityTheory.fhOptBellmanOp (fun _ u ↦ st.feasActions u)
              (fun _ u ↦ st.feasActions_nonempty u) st.transitionPMF st.expectedReward k
              st.terminalReward s' :=
          ProbabilityTheory.fhActionVal_le_fhOptBellmanOp _ _ _ _ k _ s'
            (st.zero_mem_feasActions s')
  have hhor : st.horizon = 2 := rfl
  have hstep : ∀ k < 2, (∀ s', st.optValue (k + 1) s' = st.terminalReward s') →
      ∀ s', st.optValue k s' = st.terminalReward s' := fun k hk hnext s' ↦ by
    rw [optValue_eq, ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ (by rw [hhor]; exact hk)]
    have hfun : ProbabilityTheory.fhOptValue (fun _ u ↦ st.feasActions u)
        (fun _ u ↦ st.feasActions_nonempty u) st.transitionPMF st.expectedReward
        st.terminalReward st.horizon (k + 1) = st.terminalReward := funext hnext
    rw [hfun, hbell k s']
  have h2 : ∀ s', st.optValue 2 s' = st.terminalReward s' := fun s' ↦ by
    rw [optValue_eq, ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ hhor.le]
  have h1 : ∀ s', st.optValue 1 s' = st.terminalReward s' := hstep 1 (by decide) h2
  have h0 : ∀ s', st.optValue 0 s' = st.terminalReward s' := hstep 0 (by decide) h1
  rcases lt_or_ge t 2 with hlt | hge
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | rfl
    · obtain rfl : t = 0 := Nat.lt_one_iff.mp hlt1
      exact h0 s
    · exact h1 s
  · rw [optValue_eq, ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ (hhor.symm ▸ hge)]

/-- Non-degenerate 3-iteration small-SAIRP regression witness (`maxIterations = 2`,
$M \in \{2, 3, 4\}$, horizon $2$, strictly positive capacities/costs/revenues and two-point demand
on $\{0, 1\}$): the combined design matrix has invertible Gram matrix and strictly positive
estimated state slopes `0 < madpRbCoeffs subSt 2` and `0 < madpRbCoeffs subSt 3`. -/
theorem madpRb_nondegenerate_coeffs_witness :
    ∃ subSt : Fin 3 → BatterySwapStation,
      (∀ iter, 0 < (subSt iter).plugins ∧
        0 < (subSt iter).degradation ∧ (subSt iter).degradation < 1 ∧
        0 < (subSt iter).beta ∧
        ∀ t, 0 < (subSt iter).chargeCost t ∧ 0 < (subSt iter).dischargeRev t ∧
          (subSt iter).dischargeRev t ≤ (subSt iter).beta ∧ 0 < (subSt iter).replaceCost t ∧
          (subSt iter).demand t 0 = 1 / 2 ∧ (subSt iter).demand t 1 = 1 / 2) ∧
      IsUnit (ProbabilityTheory.gramMatrix (madpRbDesignMatrix subSt)).det ∧
      madpRbCoeffs subSt = ![-475 / 28, 0, 10, 2375 / 84, 0] ∧
      0 < madpRbCoeffs subSt 2 ∧
      0 < madpRbCoeffs subSt 3 := by
  let subSt : Fin (2 + 1) → BatterySwapStation :=
    fun iter ↦ madpRbNondegenStation (iter.1 + 2) (by omega)
  have hrow : ∀ (idx : madpRbTrainIndex subSt) (j : Fin 5),
      madpRbDesignMatrix subSt idx j =
        regFeatureVec (idx.1.1 + 2) idx.2.1.1 (idx.2.2.1, idx.2.2.2)
          (subSt idx.1).capVal j := fun _ _ ↦ rfl
  have hunit : IsUnit (ProbabilityTheory.gramMatrix (madpRbDesignMatrix subSt)).det := by
    refine madpRbDesignMatrix_fullRank_of subSt rfl rfl (fun _ ↦ le_rfl)
      (fun i ↦ (subSt i).capVal_zero) fun h ↦ ?_
    have heq1 : (⟨1, h⟩ : Fin ((subSt 0).gridSteps + 2)) = 1 := rfl
    rw [heq1, madpRbNondegen_capVal]
    simp
  let h : Fin 5 → ℝ := ![-475 / 28, 0, 10, 2375 / 84, 0]
  have heq : madpRbCoeffs subSt = h := by
    symm
    rw [madpRbCoeffs_def, regOlsCoeffs_def,
      ← ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit,
      ProbabilityTheory.isMinOn_olsObjective_iff_normalEq]
    ext j
    rw [ProbabilityTheory.gramMatrix_def, ← Matrix.mulVec_mulVec]
    change ((madpRbDesignMatrix subSt)ᵀ *ᵥ (madpRbDesignMatrix subSt *ᵥ h)) j =
      ((madpRbDesignMatrix subSt)ᵀ *ᵥ madpRbTargetVec subSt) j
    rw [← sub_eq_zero]
    have hL : ((madpRbDesignMatrix subSt)ᵀ *ᵥ (madpRbDesignMatrix subSt *ᵥ h)) j =
        ∑ idx : madpRbTrainIndex subSt,
          madpRbDesignMatrix subSt idx j * (madpRbDesignMatrix subSt *ᵥ h) idx := by
      simp [Matrix.mulVec, dotProduct]
    have hR : ((madpRbDesignMatrix subSt)ᵀ *ᵥ madpRbTargetVec subSt) j =
        ∑ idx : madpRbTrainIndex subSt,
          madpRbDesignMatrix subSt idx j * madpRbTargetVec subSt idx := by
      simp [Matrix.mulVec, dotProduct]
    rw [hL, hR, ← Finset.sum_sub_distrib]
    have hterm : ∀ idx : madpRbTrainIndex subSt,
        madpRbDesignMatrix subSt idx j * (madpRbDesignMatrix subSt *ᵥ h) idx -
          madpRbDesignMatrix subSt idx j * madpRbTargetVec subSt idx =
        regFeatureVec (idx.1.1 + 2) idx.2.1.1 (idx.2.2.1, idx.2.2.2)
            (subSt idx.1).capVal j *
          (-475 / 28 + 10 * (idx.2.2.1.1 : ℝ) +
            (2375 / 84) * (subSt idx.1).capVal idx.2.2.2 -
            (subSt idx.1).swapRate idx.2.2.2 * (idx.2.2.1.1 : ℝ)) := fun idx ↦ by
      have hopt : (subSt idx.1).optValue idx.2.1.1 (idx.2.2.1, idx.2.2.2) =
          (subSt idx.1).terminalReward (idx.2.2.1, idx.2.2.2) :=
        madpRbNondegen_optValue_eq_terminal (idx.1.1 + 2) (by omega) (by omega)
          idx.2.1.1 (idx.2.2.1, idx.2.2.2)
      have htr : (subSt idx.1).terminalReward (idx.2.2.1, idx.2.2.2) =
          (subSt idx.1).swapRate idx.2.2.2 * (idx.2.2.1.1 : ℝ) := by
        rw [BatterySwapStation.terminalReward_def]
        split_ifs with h0
        · rw [h0, (subSt idx.1).swapRate_absorbing, zero_mul]
        · rfl
      have hmv : (madpRbDesignMatrix subSt *ᵥ h) idx =
          -475 / 28 + 10 * (idx.2.2.1.1 : ℝ) +
            (2375 / 84) * (subSt idx.1).capVal idx.2.2.2 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hrow, regFeatureVec_def,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h]
        ring
      rw [madpRbTargetVec_def, hopt, htr, hmv, hrow]
      ring
    rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx]
    change ∑ idx : (iter : Fin (2 + 1)) × Fin 2 × Fin (iter.1 + 3) × Fin 3, _ = 0
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    have hinner0 : ∀ (iter : Fin (2 + 1)) (t : Fin 2) (s1 : Fin (iter.1 + 3)),
        ∑ s2 : Fin 3,
          (-475 / 28 + 10 * (s1.1 : ℝ) + (2375 / 84) * (subSt iter).capVal s2 -
            (subSt iter).swapRate s2 * (s1.1 : ℝ)) = 0 := fun iter t s1 ↦ by
      rw [Fin.sum_univ_three]
      dsimp only [subSt]
      simp only [BatterySwapStation.swapRate_def, BatterySwapStation.capVal_def,
        madpRbNondegenStation]
      norm_num [Fin.ext_iff]
      ring
    have hinner3 : ∀ (iter : Fin (2 + 1)) (t : Fin 2) (s1 : Fin (iter.1 + 3)),
        ∑ s2 : Fin 3, (subSt iter).capVal s2 *
          (-475 / 28 + 10 * (s1.1 : ℝ) + (2375 / 84) * (subSt iter).capVal s2 -
            (subSt iter).swapRate s2 * (s1.1 : ℝ)) = 95 / 6 - 10 * (s1.1 : ℝ) :=
      fun iter t s1 ↦ by
        rw [Fin.sum_univ_three]
        dsimp only [subSt]
        simp only [BatterySwapStation.swapRate_def, BatterySwapStation.capVal_def,
          madpRbNondegenStation]
        norm_num [Fin.ext_iff]
        ring
    have hcol : ∀ w : (iter : Fin (2 + 1)) → Fin 2 → Fin (iter.1 + 3) → ℝ,
        ∑ iter : Fin (2 + 1), ∑ t : Fin 2, ∑ s1 : Fin (iter.1 + 3), ∑ s2 : Fin 3,
          w iter t s1 * (-475 / 28 + 10 * (s1.1 : ℝ) + (2375 / 84) * (subSt iter).capVal s2 -
            (subSt iter).swapRate s2 * (s1.1 : ℝ)) = 0 := fun w ↦
      Finset.sum_eq_zero fun iter _ ↦ Finset.sum_eq_zero fun t _ ↦
        Finset.sum_eq_zero fun s1 _ ↦ by rw [← Finset.mul_sum, hinner0 iter t s1, mul_zero]
    fin_cases j
    · simpa [regFeatureVec_def] using hcol fun _ _ _ ↦ 1
    · simpa [regFeatureVec_def] using hcol fun iter _ _ ↦ ((iter.1 + 2 : ℕ) : ℝ)
    · simpa [regFeatureVec_def] using hcol fun _ _ s1 ↦ (s1.1 : ℝ)
    · change ∑ iter : Fin (2 + 1), ∑ t : Fin 2, ∑ s1 : Fin (iter.1 + 3), ∑ s2 : Fin 3,
          (subSt iter).capVal s2 *
            (-475 / 28 + 10 * (s1.1 : ℝ) + (2375 / 84) * (subSt iter).capVal s2 -
              (subSt iter).swapRate s2 * (s1.1 : ℝ)) = 0
      rw [Finset.sum_congr rfl fun iter _ ↦ Finset.sum_congr rfl fun t _ ↦
        Finset.sum_congr rfl fun s1 _ ↦ hinner3 iter t s1]
      change ∑ iter : Fin 3, ∑ _ : Fin 2, ∑ s1 : Fin (iter.1 + 3),
          (95 / 6 - 10 * (s1.1 : ℝ)) = 0
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceAdd, Fin.sum_univ_four, Fin.sum_univ_five]
      norm_num
    · simpa [regFeatureVec_def] using hcol fun _ t _ ↦ (t.1 : ℝ)
  refine ⟨subSt, ?_, hunit, heq, ?_, ?_⟩
  · intro iter
    refine ⟨?_, ?_, ?_, ?_, fun t ↦ ⟨?_, ?_, ?_, ?_, twoPointDemand01_zero, twoPointDemand01_one⟩⟩
    all_goals norm_num [subSt, madpRbNondegenStation]
  · rw [heq]; norm_num [h]
  · rw [heq]; norm_num [h]

end Papers.arxiv_2105_07026

end
end
