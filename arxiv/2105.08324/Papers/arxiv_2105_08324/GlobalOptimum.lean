module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q.
   S. Quek, "Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network",
   arXiv:2105.08324 (v1), https://arxiv.org/abs/2105.08324. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08324.PowerAllocation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 1, Global Power Allocation Optimality, Unimodality, and Comparative Statics

This module formalizes Lemma 1 (boundary saturation across all uncertainty sets and the
chance-constrained problem (5)), exact two-regime global optimality, uniqueness under `gdB > 0`,
unimodality of the 1D `pd`-profile, and monotone comparative statics for Wu, Liu, Yang, and Quek,
*"Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network"*
(arXiv:2105.08324v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08324.IsOptimalPowerPair`,
  `Papers.arxiv_2105_08324.lemma1_robust`, `Papers.arxiv_2105_08324.lemma1_nonRobust`,
  `Papers.arxiv_2105_08324.lemma1_polytope`, `Papers.arxiv_2105_08324.lemma1_ellipsoid`,
  `Papers.arxiv_2105_08324.lemma1_box`, `Papers.arxiv_2105_08324.lemma1_wgik`,
  `Papers.arxiv_2105_08324.lemma1_chance`: Lemma 1 across all optimization formulations.
* `Papers.arxiv_2105_08324.regimeOnePdSet`, `Papers.arxiv_2105_08324.optPd`,
  `Papers.arxiv_2105_08324.optPc`, `Papers.arxiv_2105_08324.optRate`,
  `Papers.arxiv_2105_08324.profilePc`, `Papers.arxiv_2105_08324.profileRate`: exact two-regime
  optimal power pair and 1D throughput profile.
* `Papers.arxiv_2105_08324.isOptimalPowerPair_optPair`,
  `Papers.arxiv_2105_08324.optPair_unique`: global optimality and uniqueness.
* `Papers.arxiv_2105_08324.profileRate_monoOn_Icc_optPd`,
  `Papers.arxiv_2105_08324.profileRate_antiOn_optPd_Icc`: unimodality on `[0, optPd]` and
  `[optPd, pdMax]`.
* `Papers.arxiv_2105_08324.optPower_comparative_statics`,
  `Papers.arxiv_2105_08324.symmetric_comparative_statics`,
  `Papers.arxiv_2105_08324.quantileSvc_comparative_statics_eps`: monotone comparative statics for
  nested uncertainty sets, symmetric geometries, non-robust baseline, and Quantile-SVC `ε`.
-/

public section

namespace Papers.arxiv_2105_08324

open MeasureTheory Set Finset
open scoped InnerProductSpace ENNReal NNReal

/-! ### 1. Lemma 1 Across All Uncertainty Models and Chance Feasibility -/

section Lemma1

/-- Optimality predicate for power allocation pair `(pc*, pd*)` maximizing `cellularRate` over a
feasibility predicate `F`. -/
def IsOptimalPowerPair (prm : D2DNetworkParams) (F : ℝ → ℝ → Prop) (pcStar pdStar : ℝ) : Prop :=
  F pcStar pdStar ∧
    ∀ pc pd, F pc pd →
      cellularRate prm.B prm.σ2 prm.gc prm.gdB pc pd ≤
        cellularRate prm.B prm.σ2 prm.gc prm.gdB pcStar pdStar

/-- Definitional unfolding of `IsOptimalPowerPair`. -/
theorem isOptimalPowerPair_def (prm : D2DNetworkParams) (F : ℝ → ℝ → Prop) (pcStar pdStar : ℝ) :
    IsOptimalPowerPair prm F pcStar pdStar =
      (F pcStar pdStar ∧
        ∀ pc pd, F pc pd →
          cellularRate prm.B prm.σ2 prm.gc prm.gdB pc pd ≤
            cellularRate prm.B prm.σ2 prm.gc prm.gdB pcStar pdStar) := by rfl

/-- Characterization of `IsOptimalPowerPair`. -/
@[simp, grind =]
theorem isOptimalPowerPair_iff {prm : D2DNetworkParams} {F : ℝ → ℝ → Prop}
    {pcStar pdStar : ℝ} :
    IsOptimalPowerPair prm F pcStar pdStar ↔
      F pcStar pdStar ∧
        ∀ pc pd, F pc pd →
          cellularRate prm.B prm.σ2 prm.gc prm.gdB pc pd ≤
            cellularRate prm.B prm.σ2 prm.gc prm.gdB pcStar pdStar := by rfl

/-- **Lemma 1** (general boundary-optimality schema): any optimal pair `(pc*, pd*)` under a
cone-scalable feasibility predicate `F` must saturate at least one transmit power budget
(`pc* = prm.pcMax ∨ pd* = prm.pdMax`). -/
theorem isOptimalPowerPair_boundary_of_scale {prm : D2DNetworkParams} {F : ℝ → ℝ → Prop}
    (hprm : IsValidParams prm) (hpc_pos : ∀ pc pd, F pc pd → 0 < pc)
    (hpd_nn : ∀ pc pd, F pc pd → 0 ≤ pd) (hpc_le : ∀ pc pd, F pc pd → pc ≤ prm.pcMax)
    (hpd_le : ∀ pc pd, F pc pd → pd ≤ prm.pdMax)
    (hscale : ∀ pc pd α, F pc pd → 1 ≤ α → α * pc ≤ prm.pcMax → α * pd ≤ prm.pdMax →
      F (α * pc) (α * pd))
    {pcStar pdStar : ℝ} (hopt : IsOptimalPowerPair prm F pcStar pdStar) :
    pcStar = prm.pcMax ∨ pdStar = prm.pdMax := by
  by_contra hnot
  push Not at hnot
  have hpc_lt : pcStar < prm.pcMax := lt_of_le_of_ne (hpc_le _ _ hopt.1) hnot.1
  have hpd_lt : pdStar < prm.pdMax := lt_of_le_of_ne (hpd_le _ _ hopt.1) hnot.2
  have hpc0 : 0 < pcStar := hpc_pos _ _ hopt.1
  have hpd0 : 0 ≤ pdStar := hpd_nn _ _ hopt.1
  let α : ℝ := if 0 < pdStar then min (prm.pcMax / pcStar) (prm.pdMax / pdStar)
    else prm.pcMax / pcStar
  have hα_gt : 1 < α := by
    by_cases hpd_pos : 0 < pdStar
    · simp only [α, hpd_pos, ↓reduceIte, lt_min_iff, one_lt_div hpc0, one_lt_div hpd_pos]
      exact ⟨hpc_lt, hpd_lt⟩
    · simp only [α, hpd_pos, ↓reduceIte, one_lt_div hpc0]
      exact hpc_lt
  have hα_pc : α * pcStar ≤ prm.pcMax := by
    by_cases hpd_pos : 0 < pdStar
    · simp only [α, hpd_pos, ↓reduceIte]
      calc min (prm.pcMax / pcStar) (prm.pdMax / pdStar) * pcStar
          ≤ (prm.pcMax / pcStar) * pcStar :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hpc0.le
        _ = prm.pcMax := div_mul_cancel₀ _ hpc0.ne'
    · simp only [α, hpd_pos, ↓reduceIte]
      exact (div_mul_cancel₀ _ hpc0.ne').le
  have hα_pd : α * pdStar ≤ prm.pdMax := by
    by_cases hpd_pos : 0 < pdStar
    · simp only [α, hpd_pos, ↓reduceIte]
      calc min (prm.pcMax / pcStar) (prm.pdMax / pdStar) * pdStar
          ≤ (prm.pdMax / pdStar) * pdStar :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hpd0
        _ = prm.pdMax := div_mul_cancel₀ _ hpd_pos.ne'
    · have hpdz : pdStar = 0 := le_antisymm (not_lt.mp hpd_pos) hpd0
      rw [hpdz, mul_zero]; exact hprm.pdMax_pos.le
  have hfeas' := hscale pcStar pdStar α hopt.1 hα_gt.le hα_pc hα_pd
  have hstrict := cellularRate_strictMono_scale hprm.B_pos hprm.σ2_pos hprm.gc_pos
    hprm.gdB_nonneg hα_gt hpc0 hpd0
  linarith [hopt.2 (α * pcStar) (α * pdStar) hfeas']

/-- **Lemma 1** for `RobustAllocationFeasible G prm` (Problem (6) and general robust
counterpart). -/
theorem lemma1_robust {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) {pcStar pdStar : ℝ}
    (hopt : IsOptimalPowerPair prm (RobustAllocationFeasible G prm) pcStar pdStar) :
    pcStar = prm.pcMax ∨ pdStar = prm.pdMax :=
  isOptimalPowerPair_boundary_of_scale hprm (fun _ _ h ↦ h.pc_pos hprm)
    (fun _ _ h ↦ (robustAllocationFeasible_iff.mp h).2.2.2.2.1)
    (fun _ _ h ↦ (robustAllocationFeasible_iff.mp h).2.2.2.1)
    (fun _ _ h ↦ (robustAllocationFeasible_iff.mp h).2.2.2.2.2)
    (fun _ _ _ h hα hpc hpd ↦ h.smul_of_one_le hprm hα hpc hpd) hopt

/-- **Lemma 1** for `NonRobustAllocationFeasible` (`G = {gBar}`). -/
theorem lemma1_nonRobust {gBar : EuclideanSpace ℝ (Fin 2)} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) {pcStar pdStar : ℝ}
    (hopt : IsOptimalPowerPair prm (NonRobustAllocationFeasible gBar prm) pcStar pdStar) :
    pcStar = prm.pcMax ∨ pdStar = prm.pdMax := by
  have hopt' : IsOptimalPowerPair prm (RobustAllocationFeasible {gBar} prm) pcStar pdStar := by
    simpa only [IsOptimalPowerPair, nonRobustAllocationFeasible_iff] using hopt
  exact lemma1_robust hprm hopt'

private lemma pc_pos_of_sinr_le {prm : D2DNetworkParams} (hprm : IsValidParams prm)
    {pc pd : ℝ} (hpc0 : 0 ≤ pc) (hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd) :
    0 < pc := by
  by_contra hle
  have h0 : pc = 0 := le_antisymm (not_lt.mp hle) hpc0
  rw [h0, cellularSinr_zero_pc] at hc
  linarith [hprm.γcMin_pos]

private lemma cellularSinr_le_scale {prm : D2DNetworkParams} (hprm : IsValidParams prm)
    {pc pd α : ℝ} (hpc0 : 0 ≤ pc) (hpd0 : 0 ≤ pd) (hα : 1 ≤ α)
    (hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd) :
    prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB (α * pc) (α * pd) := by
  rcases hα.eq_or_lt with rfl | hlt
  · simpa using hc
  · exact hc.trans (cellularSinr_lt_scale hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg hlt
      (pc_pos_of_sinr_le hprm hpc0 hc) hpd0).le

/-- **Lemma 1** for the Polytope dual problem (29)/(15). -/
theorem lemma1_polytope {gBar : EuclideanSpace ℝ (Fin 2)} {Γ : ℝ} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) {pcStar pdStar : ℝ}
    (hopt : IsOptimalPowerPair prm (PolytopeAllocationFeasible gBar Γ prm) pcStar pdStar) :
    pcStar = prm.pcMax ∨ pdStar = prm.pdMax := by
  refine isOptimalPowerPair_boundary_of_scale hprm
    (fun _ _ h ↦
      let h' := polytopeAllocationFeasible_iff.mp h; pc_pos_of_sinr_le hprm h'.2.2.1 h'.1)
    (fun _ _ h ↦ (polytopeAllocationFeasible_iff.mp h).2.2.2.2.1)
    (fun _ _ h ↦ (polytopeAllocationFeasible_iff.mp h).2.2.2.1)
    (fun _ _ h ↦ (polytopeAllocationFeasible_iff.mp h).2.2.2.2.2) ?_ hopt
  intro pc pd α h hα hpcM hpdM
  rcases polytopeAllocationFeasible_iff.mp h with ⟨hc, ⟨x, hx⟩, hpc0, _, hpd0, _⟩
  refine polytopeAllocationFeasible_iff.mpr
    ⟨cellularSinr_le_scale hprm hpc0 hpd0 hα hc, ⟨α • x, ?_⟩,
      mul_nonneg (zero_le_one.trans hα) hpc0, hpcM, mul_nonneg (zero_le_one.trans hα) hpd0, hpdM⟩
  rw [powerVec_smul]
  exact hx.smul hα hprm.γdMin_pos.le

/-- **Lemma 1** for the Ellipsoidal SOC problem (29)/(22). -/
theorem lemma1_ellipsoid {gBar : EuclideanSpace ℝ (Fin 2)} {Λ : ℝ} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) {pcStar pdStar : ℝ}
    (hopt : IsOptimalPowerPair prm (EllipsoidAllocationFeasible gBar Λ prm) pcStar pdStar) :
    pcStar = prm.pcMax ∨ pdStar = prm.pdMax := by
  refine isOptimalPowerPair_boundary_of_scale hprm
    (fun _ _ h ↦
      let h' := ellipsoidAllocationFeasible_iff.mp h; pc_pos_of_sinr_le hprm h'.2.2.1 h'.1)
    (fun _ _ h ↦ (ellipsoidAllocationFeasible_iff.mp h).2.2.2.2.1)
    (fun _ _ h ↦ (ellipsoidAllocationFeasible_iff.mp h).2.2.2.1)
    (fun _ _ h ↦ (ellipsoidAllocationFeasible_iff.mp h).2.2.2.2.2) ?_ hopt
  intro pc pd α h hα hpcM hpdM
  rcases ellipsoidAllocationFeasible_iff.mp h with ⟨hc, he, hpc0, _, hpd0, _⟩
  refine ellipsoidAllocationFeasible_iff.mpr
    ⟨cellularSinr_le_scale hprm hpc0 hpd0 hα hc, ?_,
      mul_nonneg (zero_le_one.trans hα) hpc0, hpcM, mul_nonneg (zero_le_one.trans hα) hpd0, hpdM⟩
  rw [powerVec_smul]
  exact he.smul hα hprm.γdMin_pos.le

/-- **Lemma 1** for the Box dual problem (29)/(28). -/
theorem lemma1_box {gBar : EuclideanSpace ℝ (Fin 2)} {Ψ : ℝ} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) {pcStar pdStar : ℝ}
    (hopt : IsOptimalPowerPair prm (BoxAllocationFeasible gBar Ψ prm) pcStar pdStar) :
    pcStar = prm.pcMax ∨ pdStar = prm.pdMax := by
  refine isOptimalPowerPair_boundary_of_scale hprm
    (fun _ _ h ↦ let h' := boxAllocationFeasible_iff.mp h; pc_pos_of_sinr_le hprm h'.2.2.1 h'.1)
    (fun _ _ h ↦ (boxAllocationFeasible_iff.mp h).2.2.2.2.1)
    (fun _ _ h ↦ (boxAllocationFeasible_iff.mp h).2.2.2.1)
    (fun _ _ h ↦ (boxAllocationFeasible_iff.mp h).2.2.2.2.2) ?_ hopt
  intro pc pd α h hα hpcM hpdM
  rcases boxAllocationFeasible_iff.mp h with ⟨hc, ⟨y, hy⟩, hpc0, _, hpd0, _⟩
  refine boxAllocationFeasible_iff.mpr
    ⟨cellularSinr_le_scale hprm hpc0 hpd0 hα hc, ⟨α • y, ?_⟩,
      mul_nonneg (zero_le_one.trans hα) hpc0, hpcM, mul_nonneg (zero_le_one.trans hα) hpd0, hpdM⟩
  rw [powerVec_smul]
  exact hy.smul hα hprm.γdMin_pos.le

/-- **Lemma 1** for the WGIK SVC / Quantile-SVC dual problem (Problems (51) and (57)). -/
theorem lemma1_wgik {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {lam : Fin N → ℝ} {ϱ : ℝ} {prm : D2DNetworkParams} (hprm : IsValidParams prm)
    {pcStar pdStar : ℝ}
    (hopt : IsOptimalPowerPair prm (WGIKAllocationFeasible Q ξ lam ϱ prm) pcStar pdStar) :
    pcStar = prm.pcMax ∨ pdStar = prm.pdMax := by
  refine isOptimalPowerPair_boundary_of_scale hprm
    (fun _ _ h ↦ let h' := wgikAllocationFeasible_iff.mp h; pc_pos_of_sinr_le hprm h'.2.2.1 h'.1)
    (fun _ _ h ↦ (wgikAllocationFeasible_iff.mp h).2.2.2.2.1)
    (fun _ _ h ↦ (wgikAllocationFeasible_iff.mp h).2.2.2.1)
    (fun _ _ h ↦ (wgikAllocationFeasible_iff.mp h).2.2.2.2.2) ?_ hopt
  intro pc pd α h hα hpcM hpdM
  rcases wgikAllocationFeasible_iff.mp h with ⟨hc, ⟨κ, φ, ω, hw⟩, hpc0, _, hpd0, _⟩
  refine wgikAllocationFeasible_iff.mpr
    ⟨cellularSinr_le_scale hprm hpc0 hpd0 hα hc, ⟨α * κ, α • φ, α • ω, ?_⟩,
      mul_nonneg (zero_le_one.trans hα) hpc0, hpcM, mul_nonneg (zero_le_one.trans hα) hpd0, hpdM⟩
  rw [powerVec_smul]
  exact hw.smul_of_one_le hα hprm.γdMin_pos.le

/-- **Lemma 1** directly for the original chance-constrained Problem (5) when channel gains are
almost surely nonnegative. -/
theorem lemma1_chance {P : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure P]
    {prm : D2DNetworkParams} (hprm : IsValidParams prm)
    (hae : ∀ᵐ g ∂P, 0 ≤ g 0 ∧ 0 ≤ g 1) {pcStar pdStar : ℝ}
    (hopt : IsOptimalPowerPair prm (ChanceAllocationFeasible P prm) pcStar pdStar) :
    pcStar = prm.pcMax ∨ pdStar = prm.pdMax := by
  refine isOptimalPowerPair_boundary_of_scale hprm (fun _ _ h ↦ h.pc_pos hprm)
    (fun _ _ h ↦ (chanceAllocationFeasible_iff.mp h).2.2.2.2.1)
    (fun _ _ h ↦ (chanceAllocationFeasible_iff.mp h).2.2.2.1)
    (fun _ _ h ↦ (chanceAllocationFeasible_iff.mp h).2.2.2.2.2) ?_ hopt
  intro pc pd α h hα hpcM hpdM
  rcases chanceAllocationFeasible_iff.mp h with ⟨hc, hp, hpc0, _, hpd0, _⟩
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have h_ae : {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} ≤ᵐ[P]
      {g | prm.γdMin ≤ d2dSinr prm.σ2 (α * pc) (α * pd) g} := by
    filter_upwards [hae] with g hg_nn hg
    exact hg.trans (d2dSinr_le_scale hprm.σ2_pos hpc0 hpd0 hα hg_nn.1 hg_nn.2)
  have hm_real : P.real {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} ≤
      P.real {g | prm.γdMin ≤ d2dSinr prm.σ2 (α * pc) (α * pd) g} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae h_ae)
  exact chanceAllocationFeasible_iff.mpr ⟨cellularSinr_le_scale hprm hpc0 hpd0 hα hc,
    hp.trans hm_real, mul_nonneg hα0 hpc0, hpcM, mul_nonneg hα0 hpd0, hpdM⟩

end Lemma1

/-! ### 2. Exact Global Optimum, Uniqueness, Unimodality, and Comparative Statics -/

section GlobalOptimum

/-- Set of D2D powers `pd ∈ [0, pdMax]` at which the maximum cellular power `pcMax` is
D2D-feasible (`regimeOnePdSet G prm`). -/
def regimeOnePdSet (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) : Set ℝ :=
  {pd ∈ Set.Icc 0 prm.pdMax | prm.pcMax ≤ d2dMaxPc G prm pd}

/-- Definitional unfolding of `regimeOnePdSet`. -/
theorem regimeOnePdSet_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) :
    regimeOnePdSet G prm = {pd ∈ Set.Icc 0 prm.pdMax | prm.pcMax ≤ d2dMaxPc G prm pd} := by
  rfl

/-- Membership characterization for `regimeOnePdSet`. -/
@[simp, grind =]
theorem mem_regimeOnePdSet_iff {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    {pd : ℝ} :
    pd ∈ regimeOnePdSet G prm ↔ pd ∈ Set.Icc 0 prm.pdMax ∧ prm.pcMax ≤ d2dMaxPc G prm pd := by
  rfl

/-- Closed-characterization: `prm.pcMax ≤ d2dMaxPc G prm pd ↔ prm.pcMax ∈ d2dPcSet G prm pd` under
positivity and `0 ≤ g 1` on `G`. -/
theorem pcMax_le_d2dMaxPc_iff {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg1 : ∀ g ∈ G, 0 ≤ g 1) (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (pd : ℝ) :
    prm.pcMax ≤ d2dMaxPc G prm pd ↔ prm.pcMax ∈ d2dPcSet G prm pd := by
  have hbdd := bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos hg_pos pd
  constructor
  · intro hle
    have hpos : 0 < d2dMaxPc G prm pd := hprm.pcMax_pos.trans_le hle
    have hne : (d2dPcSet G prm pd).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [d2dMaxPc_eq_zero_of_empty hempty] at hpos
      exact lt_irrefl 0 hpos
    exact mem_d2dPcSet_of_le hprm.σ2_pos hprm.γdMin_pos.le hg1 hprm.pcMax_pos.le hle
      (d2dMaxPc_mem hne hbdd)
  · intro hmem
    rw [d2dMaxPc_def]
    exact le_csSup hbdd hmem

/-- Closedness of `regimeOnePdSet G prm` under `IsValidParams`, `0 ≤ g 1` on `G`, and
`∃ g₀ ∈ G, 0 < g₀ 1`. -/
theorem isClosed_regimeOnePdSet {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg1 : ∀ g ∈ G, 0 ≤ g 1) (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) :
    IsClosed (regimeOnePdSet G prm) := by
  have heq : regimeOnePdSet G prm = Set.Icc 0 prm.pdMax ∩
      ⋂ g ∈ G, {pd : ℝ | prm.γdMin ≤ (pd * g 0 - prm.pcMax * prm.γdMin * g 1) / prm.σ2} := by
    ext pd
    simp only [regimeOnePdSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      pcMax_le_d2dMaxPc_iff hprm hg1 hg_pos pd, mem_d2dPcSet_iff, inner_powerVec_eq,
      hprm.pcMax_pos.le, true_and]
  rw [heq]
  refine isClosed_Icc.inter (isClosed_biInter fun g _ ↦ isClosed_le continuous_const ?_)
  exact (((continuous_id.mul continuous_const).sub continuous_const).div_const _)

/-- Optimal D2D transmit power `optPd G prm`. -/
noncomputable def optPd (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) : ℝ := by
  classical
  exact if (regimeOnePdSet G prm).Nonempty then sInf (regimeOnePdSet G prm) else prm.pdMax

/-- Value of `optPd` in Regime 1 (`(regimeOnePdSet G prm).Nonempty`). -/
theorem optPd_of_nonempty {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hne : (regimeOnePdSet G prm).Nonempty) :
    optPd G prm = sInf (regimeOnePdSet G prm) := by
  rw [optPd]
  split_ifs
  rfl

/-- Value of `optPd` in Regime 2 (`¬ (regimeOnePdSet G prm).Nonempty`). -/
theorem optPd_of_not_nonempty {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hne : ¬ (regimeOnePdSet G prm).Nonempty) :
    optPd G prm = prm.pdMax := by
  rw [optPd]
  split_ifs
  rfl

/-- Optimal CUE transmit power `optPc G prm`. -/
noncomputable def optPc (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) : ℝ :=
  min prm.pcMax (d2dMaxPc G prm (optPd G prm))

/-- Definitional unfolding of `optPc`. -/
theorem optPc_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) :
    optPc G prm = min prm.pcMax (d2dMaxPc G prm (optPd G prm)) := by rfl

/-- 1D cellular power profile `profilePc G prm pd = min prm.pcMax (d2dMaxPc G prm pd)`. -/
noncomputable def profilePc (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pd : ℝ) : ℝ :=
  min prm.pcMax (d2dMaxPc G prm pd)

/-- Definitional unfolding of `profilePc`. -/
theorem profilePc_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) (pd : ℝ) :
    profilePc G prm pd = min prm.pcMax (d2dMaxPc G prm pd) := by rfl

/-- 1D cellular throughput profile `profileRate G prm pd`. -/
noncomputable def profileRate (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pd : ℝ) : ℝ :=
  cellularRate prm.B prm.σ2 prm.gc prm.gdB (profilePc G prm pd) pd

/-- Definitional unfolding of `profileRate`. -/
theorem profileRate_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) (pd : ℝ) :
    profileRate G prm pd =
      cellularRate prm.B prm.σ2 prm.gc prm.gdB (profilePc G prm pd) pd := by rfl

/-- Optimal cellular throughput `optRate G prm = cellularRate ... (optPc G prm) (optPd G prm)`. -/
noncomputable def optRate (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) : ℝ :=
  cellularRate prm.B prm.σ2 prm.gc prm.gdB (optPc G prm) (optPd G prm)

/-- Budget membership `0 ≤ optPd G prm ≤ prm.pdMax`. -/
theorem optPd_mem_Icc {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg1 : ∀ g ∈ G, 0 ≤ g 1) (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) :
    optPd G prm ∈ Set.Icc 0 prm.pdMax := by
  by_cases hne : (regimeOnePdSet G prm).Nonempty
  · rw [optPd_of_nonempty hne]
    exact ((isClosed_regimeOnePdSet hprm hg1 hg_pos).csInf_mem hne
      ⟨0, fun _ hx ↦ hx.1.1⟩).1
  · rw [optPd_of_not_nonempty hne]
    exact ⟨hprm.pdMax_pos.le, le_rfl⟩

/-- `optPc` equals `prm.pcMax` in Regime 1 (`(regimeOnePdSet G prm).Nonempty`). -/
theorem optPc_eq_pcMax_of_regimeOne {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg1 : ∀ g ∈ G, 0 ≤ g 1) (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hne : (regimeOnePdSet G prm).Nonempty) :
    optPc G prm = prm.pcMax := by
  have hmem := (isClosed_regimeOnePdSet hprm hg1 hg_pos).csInf_mem hne ⟨0, fun _ hx ↦ hx.1.1⟩
  have hpd : optPd G prm ∈ regimeOnePdSet G prm := by
    rw [optPd_of_nonempty hne]; exact hmem
  exact min_eq_left hpd.2

/-- In Regime 2 (`regimeOnePdSet G prm = ∅`), `optPd = prm.pdMax` and `optPc < prm.pcMax`. -/
theorem optPc_lt_pcMax_of_regimeTwo {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hempty : ¬ (regimeOnePdSet G prm).Nonempty) :
    optPd G prm = prm.pdMax ∧ optPc G prm = d2dMaxPc G prm prm.pdMax ∧
      optPc G prm < prm.pcMax := by
  have hpd : optPd G prm = prm.pdMax := optPd_of_not_nonempty hempty
  have hnot : ¬ prm.pcMax ≤ d2dMaxPc G prm prm.pdMax := fun hle ↦
    hempty ⟨prm.pdMax, ⟨hprm.pdMax_pos.le, le_rfl⟩, hle⟩
  have hlt : d2dMaxPc G prm prm.pdMax < prm.pcMax := lt_of_not_ge hnot
  refine ⟨hpd, ?_, ?_⟩
  · simp [optPc, hpd, min_eq_right hlt.le]
  · simp [optPc, hpd, min_eq_right hlt.le, hlt]

private lemma pd_pos_of_d2d {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    {pc pd : ℝ} (hpc0 : 0 ≤ pc) (hpd0 : 0 ≤ pd)
    (hd : ∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) : 0 < pd := by
  rcases hpd0.eq_or_lt with rfl | hpos
  · exfalso
    obtain ⟨g₀, hg₀, hg₀_pos⟩ := hg_pos
    have h := hd g₀ hg₀
    rw [inner_powerVec_eq, zero_mul, zero_sub, le_div_iff₀ hprm.σ2_pos] at h
    have hnn : 0 ≤ pc * prm.γdMin * g₀ 1 :=
      mul_nonneg (mul_nonneg hpc0 hprm.γdMin_pos.le) hg₀_pos.le
    nlinarith [hprm.γdMin_pos, hprm.σ2_pos]
  · exact hpos

private lemma optPd_le_scale_of_lt {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg0 : ∀ g ∈ G, 0 ≤ g 0) (hg1 : ∀ g ∈ G, 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) (hreg : (regimeOnePdSet G prm).Nonempty)
    {pc pd : ℝ} (hpc : 0 < pc) (hpc_lt : pc < prm.pcMax) (hpd0 : 0 ≤ pd)
    (hd : ∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) :
    optPd G prm ≤ (prm.pcMax / pc) * pd := by
  have hmem_pd : optPd G prm ∈ regimeOnePdSet G prm := by
    rw [optPd_of_nonempty hreg]
    exact (isClosed_regimeOnePdSet hprm hg1 hg_pos).csInf_mem hreg ⟨0, fun _ hx ↦ hx.1.1⟩
  have hpd_Icc := optPd_mem_Icc hprm hg1 hg_pos
  let α : ℝ := prm.pcMax / pc
  have hα : 1 < α := (one_lt_div hpc).mpr hpc_lt
  have hα0 : 0 ≤ α := zero_le_one.trans hα.le
  have hpc_sc : α * pc = prm.pcMax := div_mul_cancel₀ _ hpc.ne'
  have hpd_d2d : prm.pcMax ∈ d2dPcSet G prm (α * pd) := by
    refine mem_d2dPcSet_iff.mpr ⟨hprm.pcMax_pos.le, fun g hg ↦ ?_⟩
    rw [← hpc_sc, powerVec_smul, real_inner_smul_left]
    calc prm.γdMin = 1 * prm.γdMin := (one_mul _).symm
      _ ≤ α * prm.γdMin := mul_le_mul_of_nonneg_right hα.le hprm.γdMin_pos.le
      _ ≤ α * ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ :=
          mul_le_mul_of_nonneg_left (hd g hg) hα0
  have hmem_cap : min (α * pd) prm.pdMax ∈ regimeOnePdSet G prm := by
    refine ⟨⟨le_min (mul_nonneg hα0 hpd0) hprm.pdMax_pos.le, min_le_right _ _⟩, ?_⟩
    by_cases hcap : α * pd ≤ prm.pdMax
    · rw [min_eq_left hcap]; exact (pcMax_le_d2dMaxPc_iff hprm hg1 hg_pos _).mpr hpd_d2d
    · rw [min_eq_right (not_le.mp hcap).le]
      exact le_trans hmem_pd.2
        (monotone_d2dMaxPc hprm.σ2_pos hprm.γdMin_pos hg0 hg_pos hpd_Icc.2)
  rw [optPd_of_nonempty hreg]
  exact (csInf_le ⟨0, fun _ hx ↦ (mem_regimeOnePdSet_iff.mp hx).1.1⟩ hmem_cap).trans
    (min_le_left _ _)

private lemma mem_regimeOne_of_lt_optPd_false {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hg1 : ∀ g ∈ G, 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) {pc pd : ℝ} (hpc_le : pc ≤ prm.pcMax)
    (hpd0 : 0 ≤ pd) (hpd_le : pd ≤ prm.pdMax)
    (hd : ∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ)
    (hlt : pd < optPd G prm) : pc < prm.pcMax := by
  by_contra hge
  have hpc_eq : pc = prm.pcMax := le_antisymm hpc_le (not_lt.mp hge)
  have hmem : pd ∈ regimeOnePdSet G prm :=
    ⟨⟨hpd0, hpd_le⟩,
      (pcMax_le_d2dMaxPc_iff hprm hg1 hg_pos pd).mpr
        (mem_d2dPcSet_iff.mpr ⟨hprm.pcMax_pos.le, hpc_eq ▸ hd⟩)⟩
  by_cases hreg : (regimeOnePdSet G prm).Nonempty
  · have hinf : optPd G prm ≤ pd := by
      rw [optPd_of_nonempty hreg]
      exact csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ hmem
    linarith
  · exact hreg ⟨pd, hmem⟩

/-- Global optimality of `(optPc G prm, optPd G prm)` for `RobustAllocationFeasible G prm`. -/
theorem isOptimalPowerPair_optPair {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd) :
    IsOptimalPowerPair prm (RobustAllocationFeasible G prm) (optPc G prm) (optPd G prm) := by
  have hg0 : ∀ g ∈ G, 0 ≤ g 0 := fun g hg ↦ (hg_nn g hg).1
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have hpd_Icc := optPd_mem_Icc hprm hg1 hg_pos
  by_cases hreg : (regimeOnePdSet G prm).Nonempty
  · have hmem_pd : optPd G prm ∈ regimeOnePdSet G prm := by
      rw [optPd_of_nonempty hreg]
      exact (isClosed_regimeOnePdSet hprm hg1 hg_pos).csInf_mem hreg ⟨0, fun _ hx ↦ hx.1.1⟩
    have hpc_eq : optPc G prm = prm.pcMax := optPc_eq_pcMax_of_regimeOne hprm hg1 hg_pos hreg
    have hpc_d2d : prm.pcMax ∈ d2dPcSet G prm (optPd G prm) :=
      (pcMax_le_d2dMaxPc_iff hprm hg1 hg_pos (optPd G prm)).mp hmem_pd.2
    obtain ⟨pc₀, pd₀, hf₀_raw⟩ := hfeas
    have hf₀ := robustAllocationFeasible_iff.mp hf₀_raw
    have hcompare : ∀ pc pd, RobustAllocationFeasible G prm pc pd →
        cellularRate prm.B prm.σ2 prm.gc prm.gdB pc pd ≤
          cellularRate prm.B prm.σ2 prm.gc prm.gdB prm.pcMax (optPd G prm) := by
      intro pc pd hf_raw
      have hpc_pos : 0 < pc := hf_raw.pc_pos hprm
      have hf := robustAllocationFeasible_iff.mp hf_raw
      by_cases hle : optPd G prm ≤ pd
      · have hr1 := cellularRate_antitone_pd hprm.B_pos.le hprm.σ2_pos hprm.gc_pos.le
          hprm.gdB_nonneg hprm.pcMax_pos.le hpd_Icc.1 hle
        have hpc_mono : cellularRate prm.B prm.σ2 prm.gc prm.gdB pc pd ≤
            cellularRate prm.B prm.σ2 prm.gc prm.gdB prm.pcMax pd := by
          rcases hf.2.2.2.1.eq_or_lt with heq | hlt
          · rw [heq]
          · exact (cellularRate_strictMono_pc hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
              hf.2.2.2.2.1 hf.2.2.1 hlt).le
        exact hpc_mono.trans hr1
      · have hpd_lt : pd < optPd G prm := lt_of_not_ge hle
        have hpc_lt := mem_regimeOne_of_lt_optPd_false hprm hg1 hg_pos hf.2.2.2.1 hf.2.2.2.2.1
          hf.2.2.2.2.2 hf.2.1 hpd_lt
        have hpd_ge := optPd_le_scale_of_lt hprm hg0 hg1 hg_pos hreg hpc_pos hpc_lt
          hf.2.2.2.2.1 hf.2.1
        have h1 := (cellularRate_strictMono_scale hprm.B_pos hprm.σ2_pos hprm.gc_pos
          hprm.gdB_nonneg ((one_lt_div hpc_pos).mpr hpc_lt) hpc_pos hf.2.2.2.2.1).le
        have h2 := cellularRate_antitone_pd hprm.B_pos.le hprm.σ2_pos hprm.gc_pos.le
          hprm.gdB_nonneg hprm.pcMax_pos.le hpd_Icc.1 hpd_ge
        rw [div_mul_cancel₀ _ hpc_pos.ne'] at h1
        exact h1.trans h2
    have hrate0 := hcompare pc₀ pd₀ hf₀_raw
    have hc_opt : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB prm.pcMax (optPd G prm) := by
      rw [cellularRate_def, cellularRate_def] at hrate0
      have hs0 := cellularSinr_nonneg hprm.σ2_pos hprm.gc_pos.le hprm.gdB_nonneg
        hf₀.2.2.1 hf₀.2.2.2.2.1
      have hs1 := cellularSinr_nonneg hprm.σ2_pos hprm.gc_pos.le hprm.gdB_nonneg
        hprm.pcMax_pos.le hpd_Icc.1
      have hdiv := (mul_le_mul_iff_right₀ hprm.B_pos).mp hrate0
      have hsle : cellularSinr prm.σ2 prm.gc prm.gdB pc₀ pd₀ ≤
          cellularSinr prm.σ2 prm.gc prm.gdB prm.pcMax (optPd G prm) := by
        by_contra hlt
        push Not at hlt
        have hlog := Real.logb_lt_logb one_lt_two (by linarith) (by linarith :
          1 + cellularSinr prm.σ2 prm.gc prm.gdB prm.pcMax (optPd G prm) <
            1 + cellularSinr prm.σ2 prm.gc prm.gdB pc₀ pd₀)
        linarith
      exact hf₀.1.trans hsle
    rw [hpc_eq]
    exact ⟨robustAllocationFeasible_iff.mpr
      ⟨hc_opt, (mem_d2dPcSet_iff.mp hpc_d2d).2, hprm.pcMax_pos.le, le_rfl,
        hpd_Icc.1, hpd_Icc.2⟩, hcompare⟩
  · obtain ⟨hpd_eq, hpc_eq, hpc_lt⟩ := optPc_lt_pcMax_of_regimeTwo hprm hreg
    obtain ⟨pc₀, pd₀, hf₀_raw⟩ := hfeas
    have hf₀ := robustAllocationFeasible_iff.mp hf₀_raw
    have hpd₀_pos := pd_pos_of_d2d hprm hg_pos hf₀.2.2.1 hf₀.2.2.2.2.1 hf₀.2.1
    have hne_d : (d2dPcSet G prm prm.pdMax).Nonempty := by
      have hα : 1 ≤ prm.pdMax / pd₀ := (one_le_div hpd₀_pos).mpr hf₀.2.2.2.2.2
      refine ⟨(prm.pdMax / pd₀) * pc₀, mem_d2dPcSet_iff.mpr
        ⟨mul_nonneg (zero_le_one.trans hα) hf₀.2.2.1, fun g hg ↦ ?_⟩⟩
      have hsc : (prm.pdMax / pd₀) * pd₀ = prm.pdMax := div_mul_cancel₀ _ hpd₀_pos.ne'
      have hpv := powerVec_smul prm.σ2 prm.γdMin pc₀ pd₀ (prm.pdMax / pd₀)
      rw [hsc] at hpv
      rw [hpv, real_inner_smul_left]
      calc prm.γdMin = 1 * prm.γdMin := (one_mul _).symm
        _ ≤ (prm.pdMax / pd₀) * prm.γdMin := mul_le_mul_of_nonneg_right hα hprm.γdMin_pos.le
        _ ≤ (prm.pdMax / pd₀) * ⟪powerVec prm.σ2 prm.γdMin pc₀ pd₀, g⟫_ℝ :=
            mul_le_mul_of_nonneg_left (hf₀.2.1 g hg) (zero_le_one.trans hα)
    have hbdd_max := bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos hg_pos prm.pdMax
    have hmax_mem := mem_d2dPcSet_iff.mp (d2dMaxPc_mem hne_d hbdd_max)
    have hcompare : ∀ pc pd, RobustAllocationFeasible G prm pc pd →
        cellularRate prm.B prm.σ2 prm.gc prm.gdB pc pd ≤
          cellularRate prm.B prm.σ2 prm.gc prm.gdB (d2dMaxPc G prm prm.pdMax) prm.pdMax := by
      intro pc pd hf_raw
      have hpc_pos := hf_raw.pc_pos hprm
      have hf := robustAllocationFeasible_iff.mp hf_raw
      have hpd_pos := pd_pos_of_d2d hprm hg_pos hf.2.2.1 hf.2.2.2.2.1 hf.2.1
      let α : ℝ := prm.pdMax / pd
      have hα : 1 ≤ α := (one_le_div hpd_pos).mpr hf.2.2.2.2.2
      have hpd_sc : α * pd = prm.pdMax := div_mul_cancel₀ _ hpd_pos.ne'
      have hpc_sc_mem : α * pc ∈ d2dPcSet G prm prm.pdMax := by
        refine mem_d2dPcSet_iff.mpr ⟨mul_nonneg (zero_le_one.trans hα) hf.2.2.1, fun g hg ↦ ?_⟩
        have hpv := powerVec_smul prm.σ2 prm.γdMin pc pd α
        rw [hpd_sc] at hpv
        rw [hpv, real_inner_smul_left]
        calc prm.γdMin = 1 * prm.γdMin := (one_mul _).symm
          _ ≤ α * prm.γdMin := mul_le_mul_of_nonneg_right hα hprm.γdMin_pos.le
          _ ≤ α * ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ :=
              mul_le_mul_of_nonneg_left (hf.2.1 g hg) (zero_le_one.trans hα)
      have hpc_le_max : α * pc ≤ d2dMaxPc G prm prm.pdMax := by
        rw [d2dMaxPc_def]; exact le_csSup hbdd_max hpc_sc_mem
      have h1 : cellularRate prm.B prm.σ2 prm.gc prm.gdB pc pd ≤
          cellularRate prm.B prm.σ2 prm.gc prm.gdB (α * pc) prm.pdMax := by
        rw [← hpd_sc]
        rcases hα.eq_or_lt with heq | hlt
        · rw [← heq, one_mul, one_mul]
        · exact (cellularRate_strictMono_scale hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
            hlt hpc_pos hpd_pos.le).le
      have h2 : cellularRate prm.B prm.σ2 prm.gc prm.gdB (α * pc) prm.pdMax ≤
          cellularRate prm.B prm.σ2 prm.gc prm.gdB (d2dMaxPc G prm prm.pdMax) prm.pdMax := by
        rcases hpc_le_max.eq_or_lt with heq | hlt
        · rw [heq]
        · exact (cellularRate_strictMono_pc hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
            hprm.pdMax_pos.le (mul_nonneg (zero_le_one.trans hα) hf.2.2.1) hlt).le
      exact h1.trans h2
    have hrate0 := hcompare pc₀ pd₀ hf₀_raw
    have hc_opt : prm.γcMin ≤
        cellularSinr prm.σ2 prm.gc prm.gdB (d2dMaxPc G prm prm.pdMax) prm.pdMax := by
      rw [cellularRate_def, cellularRate_def] at hrate0
      have hs0 := cellularSinr_nonneg hprm.σ2_pos hprm.gc_pos.le hprm.gdB_nonneg
        hf₀.2.2.1 hf₀.2.2.2.2.1
      have hs1 := cellularSinr_nonneg hprm.σ2_pos hprm.gc_pos.le hprm.gdB_nonneg
        hmax_mem.1 hprm.pdMax_pos.le
      have hdiv := (mul_le_mul_iff_right₀ hprm.B_pos).mp hrate0
      have hsle : cellularSinr prm.σ2 prm.gc prm.gdB pc₀ pd₀ ≤
          cellularSinr prm.σ2 prm.gc prm.gdB (d2dMaxPc G prm prm.pdMax) prm.pdMax := by
        by_contra hlt
        push Not at hlt
        have hlog := Real.logb_lt_logb one_lt_two (by linarith) (by linarith :
          1 + cellularSinr prm.σ2 prm.gc prm.gdB (d2dMaxPc G prm prm.pdMax) prm.pdMax <
            1 + cellularSinr prm.σ2 prm.gc prm.gdB pc₀ pd₀)
        linarith
      exact hf₀.1.trans hsle
    rw [hpc_eq, hpd_eq]
    have hpc_le_max : d2dMaxPc G prm prm.pdMax ≤ prm.pcMax := by
      rw [← hpc_eq]; exact hpc_lt.le
    exact ⟨robustAllocationFeasible_iff.mpr
      ⟨hc_opt, hmax_mem.2, hmax_mem.1, hpc_le_max, hprm.pdMax_pos.le, le_rfl⟩, hcompare⟩

/-- Optimal throughput equals the rate achieved at `(optPc G prm, optPd G prm)`. -/
theorem optRate_eq_cellularRate (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) :
    optRate G prm =
      cellularRate prm.B prm.σ2 prm.gc prm.gdB (optPc G prm) (optPd G prm) := by rfl

/-- Uniqueness of the global optimizer `(optPc G prm, optPd G prm)` when `0 < prm.gdB`. -/
theorem optPair_unique {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hgdB : 0 < prm.gdB) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd) {pc' pd' : ℝ}
    (hopt' : IsOptimalPowerPair prm (RobustAllocationFeasible G prm) pc' pd') :
    pc' = optPc G prm ∧ pd' = optPd G prm := by
  have hg0 : ∀ g ∈ G, 0 ≤ g 0 := fun g hg ↦ (hg_nn g hg).1
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have hopt := isOptimalPowerPair_optPair hprm hg_nn hg_pos hfeas
  have hrate_eq : cellularRate prm.B prm.σ2 prm.gc prm.gdB pc' pd' =
      cellularRate prm.B prm.σ2 prm.gc prm.gdB (optPc G prm) (optPd G prm) :=
    le_antisymm (hopt.2 pc' pd' hopt'.1) (hopt'.2 (optPc G prm) (optPd G prm) hopt.1)
  have hpd_Icc := optPd_mem_Icc hprm hg1 hg_pos
  have hpc'_pos := hopt'.1.pc_pos hprm
  have hf' := robustAllocationFeasible_iff.mp hopt'.1
  by_cases hreg : (regimeOnePdSet G prm).Nonempty
  · have hpc_eq := optPc_eq_pcMax_of_regimeOne hprm hg1 hg_pos hreg
    have hpd_eq : pd' = optPd G prm := by
      rcases lt_trichotomy pd' (optPd G prm) with hlt | heq | hgt
      · exfalso
        have hpc_lt := mem_regimeOne_of_lt_optPd_false hprm hg1 hg_pos hf'.2.2.2.1
          hf'.2.2.2.2.1 hf'.2.2.2.2.2 hf'.2.1 hlt
        have hpd_ge := optPd_le_scale_of_lt hprm hg0 hg1 hg_pos hreg hpc'_pos hpc_lt
          hf'.2.2.2.2.1 hf'.2.1
        have h1 := cellularRate_strictMono_scale hprm.B_pos hprm.σ2_pos hprm.gc_pos
          hprm.gdB_nonneg ((one_lt_div hpc'_pos).mpr hpc_lt) hpc'_pos hf'.2.2.2.2.1
        have h2 := cellularRate_antitone_pd hprm.B_pos.le hprm.σ2_pos hprm.gc_pos.le
          hprm.gdB_nonneg hprm.pcMax_pos.le hpd_Icc.1 hpd_ge
        rw [div_mul_cancel₀ _ hpc'_pos.ne', ← hpc_eq] at h1
        rw [← hpc_eq] at h2
        linarith
      · exact heq
      · exfalso
        have h1 : cellularRate prm.B prm.σ2 prm.gc prm.gdB pc' pd' ≤
            cellularRate prm.B prm.σ2 prm.gc prm.gdB prm.pcMax pd' := by
          rcases hf'.2.2.2.1.eq_or_lt with heq | hlt
          · rw [heq]
          · exact (cellularRate_strictMono_pc hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
              hf'.2.2.2.2.1 hf'.2.2.1 hlt).le
        have h2 := cellularRate_strictAnti_pd hprm.B_pos hprm.σ2_pos hprm.gc_pos hgdB
          hprm.pcMax_pos hpd_Icc.1 hgt
        rw [hpc_eq] at hrate_eq
        linarith
    have hpc_eq' : pc' = optPc G prm := by
      rw [hpc_eq]
      rcases hf'.2.2.2.1.eq_or_lt with heq | hlt
      · exact heq
      · exfalso
        have hst := cellularRate_strictMono_pc hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
          hf'.2.2.2.2.1 hf'.2.2.1 hlt
        rw [← hpd_eq, hpc_eq] at hrate_eq
        linarith
    exact ⟨hpc_eq', hpd_eq⟩
  · obtain ⟨hpd_eq, hpc_eq, _⟩ := optPc_lt_pcMax_of_regimeTwo hprm hreg
    have hpd_eq' : pd' = prm.pdMax := by
      rcases hf'.2.2.2.2.2.eq_or_lt with heq | hlt
      · exact heq
      · exfalso
        have hpd_pos := pd_pos_of_d2d hprm hg_pos hf'.2.2.1 hf'.2.2.2.2.1 hf'.2.1
        let α : ℝ := prm.pdMax / pd'
        have hα : 1 < α := (one_lt_div hpd_pos).mpr hlt
        have hα0 : 0 ≤ α := zero_le_one.trans hα.le
        have hpd_sc : α * pd' = prm.pdMax := div_mul_cancel₀ _ hpd_pos.ne'
        have hbdd := bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos hg_pos prm.pdMax
        have hmem : α * pc' ∈ d2dPcSet G prm prm.pdMax := by
          refine mem_d2dPcSet_iff.mpr ⟨mul_nonneg hα0 hf'.2.2.1, fun g hg ↦ ?_⟩
          have hpv := powerVec_smul prm.σ2 prm.γdMin pc' pd' α
          rw [hpd_sc] at hpv
          rw [hpv, real_inner_smul_left]
          calc prm.γdMin = 1 * prm.γdMin := (one_mul _).symm
            _ ≤ α * prm.γdMin := mul_le_mul_of_nonneg_right hα.le hprm.γdMin_pos.le
            _ ≤ α * ⟪powerVec prm.σ2 prm.γdMin pc' pd', g⟫_ℝ :=
                mul_le_mul_of_nonneg_left (hf'.2.1 g hg) hα0
        have hle : α * pc' ≤ d2dMaxPc G prm prm.pdMax := by
          rw [d2dMaxPc_def]; exact le_csSup hbdd hmem
        have h1 := cellularRate_strictMono_scale hprm.B_pos hprm.σ2_pos hprm.gc_pos
          hprm.gdB_nonneg hα hpc'_pos hpd_pos.le
        have h2 : cellularRate prm.B prm.σ2 prm.gc prm.gdB (α * pc') prm.pdMax ≤
            cellularRate prm.B prm.σ2 prm.gc prm.gdB (d2dMaxPc G prm prm.pdMax) prm.pdMax := by
          rcases hle.eq_or_lt with heq | hlt'
          · rw [heq]
          · exact (cellularRate_strictMono_pc hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
              hprm.pdMax_pos.le (mul_nonneg hα0 hf'.2.2.1) hlt').le
        rw [hpd_sc, ← hpd_eq] at h1
        rw [← hpc_eq, ← hpd_eq] at h2
        linarith
    have hbdd := bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos hg_pos prm.pdMax
    have hle : pc' ≤ d2dMaxPc G prm prm.pdMax := by
      rw [d2dMaxPc_def]
      exact le_csSup hbdd (mem_d2dPcSet_iff.mpr ⟨hf'.2.2.1, hpd_eq' ▸ hf'.2.1⟩)
    have hpc_eq' : pc' = optPc G prm := by
      rw [hpc_eq]
      rcases hle.eq_or_lt with heq | hlt
      · exact heq
      · exfalso
        have hst := cellularRate_strictMono_pc hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
          hprm.pdMax_pos.le hf'.2.2.1 hlt
        rw [hpd_eq', hpc_eq, hpd_eq] at hrate_eq
        linarith
    exact ⟨hpc_eq', hpd_eq'.trans hpd_eq.symm⟩

/-- Unimodality part 1: `profileRate G prm` is monotone on `[0, optPd G prm]`. -/
theorem profileRate_monoOn_Icc_optPd {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) :
    MonotoneOn (profileRate G prm) (Set.Icc 0 (optPd G prm)) := by
  have hg0 : ∀ g ∈ G, 0 ≤ g 0 := fun g hg ↦ (hg_nn g hg).1
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have hpd_Icc := optPd_mem_Icc hprm hg1 hg_pos
  intro pd₁ h1 pd₂ h2 hle
  have hbdd1 := bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos hg_pos pd₁
  have hbdd2 := bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos hg_pos pd₂
  by_cases hne1 : (d2dPcSet G prm pd₁).Nonempty
  · obtain ⟨pc₀, hpc₀⟩ := hne1
    rw [mem_d2dPcSet_iff] at hpc₀
    have hpos1 : 0 < pd₁ := pd_pos_of_d2d hprm hg_pos hpc₀.1 h1.1 hpc₀.2
    by_cases hzero : d2dMaxPc G prm pd₁ = 0
    · have hp1 : profilePc G prm pd₁ = 0 := by simp [profilePc, hzero, hprm.pcMax_pos.le]
      rw [profileRate, hp1, cellularRate_zero_pc]
      exact cellularRate_nonneg hprm.B_pos.le hprm.σ2_pos hprm.gc_pos.le hprm.gdB_nonneg
        (le_min hprm.pcMax_pos.le (d2dMaxPc_nonneg hbdd2)) h2.1
    · have hmax1_pos : 0 < d2dMaxPc G prm pd₁ :=
        lt_of_le_of_ne (d2dMaxPc_nonneg hbdd1) (Ne.symm hzero)
      by_cases hlt1 : pd₁ < optPd G prm
      · have hle_pc1 : d2dMaxPc G prm pd₁ ≤ prm.pcMax := by
          by_contra hgt
          have hmem : pd₁ ∈ regimeOnePdSet G prm :=
            ⟨⟨h1.1, h1.2.trans hpd_Icc.2⟩, (not_le.mp hgt).le⟩
          by_cases hreg : (regimeOnePdSet G prm).Nonempty
          · have hinf : optPd G prm ≤ pd₁ := by
              rw [optPd_of_nonempty hreg]
              exact csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ hmem
            linarith
          · exact hreg ⟨pd₁, hmem⟩
        have hp1_eq : profilePc G prm pd₁ = d2dMaxPc G prm pd₁ := min_eq_right hle_pc1
        let α : ℝ := pd₂ / pd₁
        have hα : 1 ≤ α := (one_le_div hpos1).mpr hle
        have hpd_sc : α * pd₁ = pd₂ := div_mul_cancel₀ _ hpos1.ne'
        have hsc_le : α * d2dMaxPc G prm pd₁ ≤ d2dMaxPc G prm pd₂ := by
          simpa [hpd_sc] using
            mul_d2dMaxPc_le hprm.σ2_pos hprm.γdMin_pos hg_pos (pd := pd₁) hα
        have hsc_pcMax : α * d2dMaxPc G prm pd₁ ≤ prm.pcMax := by
          by_contra hgt
          push Not at hgt
          let β : ℝ := prm.pcMax / d2dMaxPc G prm pd₁
          have hβ : 1 ≤ β := (one_le_div hmax1_pos).mpr hle_pc1
          have hβ_lt : β < α := (div_lt_iff₀ hmax1_pos).mpr hgt
          have hpd_β_lt : β * pd₁ < optPd G prm :=
            ((mul_lt_mul_of_pos_right hβ_lt hpos1).trans_eq hpd_sc).trans_le h2.2
          have hpd_β_mem : β * pd₁ ∈ regimeOnePdSet G prm := by
            refine ⟨⟨mul_nonneg (zero_le_one.trans hβ) h1.1,
              hpd_β_lt.le.trans hpd_Icc.2⟩, ?_⟩
            have hsc_β := mul_d2dMaxPc_le hprm.σ2_pos hprm.γdMin_pos hg_pos (pd := pd₁) hβ
            rwa [div_mul_cancel₀ _ hmax1_pos.ne'] at hsc_β
          by_cases hreg : (regimeOnePdSet G prm).Nonempty
          · have hinf : optPd G prm ≤ β * pd₁ := by
              rw [optPd_of_nonempty hreg]
              exact csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ hpd_β_mem
            linarith
          · exact hreg ⟨β * pd₁, hpd_β_mem⟩
        have hsc_prof : α * d2dMaxPc G prm pd₁ ≤ profilePc G prm pd₂ :=
          le_min hsc_pcMax hsc_le
        have h1 : profileRate G prm pd₁ ≤
            cellularRate prm.B prm.σ2 prm.gc prm.gdB (α * d2dMaxPc G prm pd₁) pd₂ := by
          rw [profileRate, hp1_eq, ← hpd_sc]
          rcases hα.eq_or_lt with heq | hlt
          · rw [← heq, one_mul, one_mul]
          · exact (cellularRate_strictMono_scale hprm.B_pos hprm.σ2_pos hprm.gc_pos
              hprm.gdB_nonneg hlt hmax1_pos hpos1.le).le
        have h2 : cellularRate prm.B prm.σ2 prm.gc prm.gdB (α * d2dMaxPc G prm pd₁) pd₂ ≤
            profileRate G prm pd₂ := by
          rw [profileRate]
          rcases hsc_prof.eq_or_lt with heq | hlt
          · rw [heq]
          · exact (cellularRate_strictMono_pc hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
              h2.1 (mul_nonneg (zero_le_one.trans hα) hmax1_pos.le) hlt).le
        exact h1.trans h2
      · have heq1 : pd₁ = optPd G prm := le_antisymm h1.2 (not_lt.mp hlt1)
        have heq2 : pd₂ = optPd G prm := le_antisymm h2.2 (heq1 ▸ hle)
        rw [heq1, heq2]
  · have hzero : d2dMaxPc G prm pd₁ = 0 :=
      d2dMaxPc_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne1)
    have hp1 : profilePc G prm pd₁ = 0 := by simp [profilePc, hzero, hprm.pcMax_pos.le]
    rw [profileRate, hp1, cellularRate_zero_pc]
    exact cellularRate_nonneg hprm.B_pos.le hprm.σ2_pos hprm.gc_pos.le hprm.gdB_nonneg
      (le_min hprm.pcMax_pos.le (d2dMaxPc_nonneg hbdd2)) h2.1

/-- Unimodality part 2: `profileRate G prm` is antitone on `[optPd G prm, prm.pdMax]`. -/
theorem profileRate_antiOn_optPd_Icc {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) :
    AntitoneOn (profileRate G prm) (Set.Icc (optPd G prm) prm.pdMax) := by
  have hg0 : ∀ g ∈ G, 0 ≤ g 0 := fun g hg ↦ (hg_nn g hg).1
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have hpd_Icc := optPd_mem_Icc hprm hg1 hg_pos
  intro pd₁ h1 pd₂ h2 hle
  by_cases hreg : (regimeOnePdSet G prm).Nonempty
  · have hmem_pd : optPd G prm ∈ regimeOnePdSet G prm := by
      rw [optPd_of_nonempty hreg]
      exact (isClosed_regimeOnePdSet hprm hg1 hg_pos).csInf_mem hreg ⟨0, fun _ hx ↦ hx.1.1⟩
    have hpc1 : profilePc G prm pd₁ = prm.pcMax := by
      exact min_eq_left (hmem_pd.2.trans (monotone_d2dMaxPc hprm.σ2_pos hprm.γdMin_pos hg0 hg_pos
        h1.1))
    have hpc2 : profilePc G prm pd₂ = prm.pcMax := by
      exact min_eq_left (hmem_pd.2.trans (monotone_d2dMaxPc hprm.σ2_pos hprm.γdMin_pos hg0 hg_pos
        (h1.1.trans hle)))
    rw [profileRate, profileRate, hpc1, hpc2]
    exact cellularRate_antitone_pd hprm.B_pos.le hprm.σ2_pos hprm.gc_pos.le hprm.gdB_nonneg
      hprm.pcMax_pos.le (hpd_Icc.1.trans h1.1) hle
  · have hopt_eq : optPd G prm = prm.pdMax := optPd_of_not_nonempty hreg
    have h1eq : pd₁ = prm.pdMax := le_antisymm h1.2 (hopt_eq ▸ h1.1)
    have h2eq : pd₂ = prm.pdMax := le_antisymm h2.2 (hopt_eq ▸ h2.1)
    rw [h1eq, h2eq]

/-- Monotone comparative statics under uncertainty set inclusion `G₂ ⊆ G₁`: shrinking the
uncertainty set lowers optimal D2D power, raises or preserves optimal CUE power, and increases or
preserves optimal cellular throughput. -/
theorem optPower_comparative_statics {G₁ G₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm)
    (hg_nn : ∀ g ∈ G₁, 0 ≤ g 0 ∧ 0 ≤ g 1) (hg₂_pos : ∃ g₀ ∈ G₂, 0 < g₀ 1)
    (hsub : G₂ ⊆ G₁) (hfeas₁ : ∃ pc pd, RobustAllocationFeasible G₁ prm pc pd) :
    optPd G₂ prm ≤ optPd G₁ prm ∧ optPc G₁ prm ≤ optPc G₂ prm ∧
      optRate G₁ prm ≤ optRate G₂ prm := by
  obtain ⟨g₀, hg₀, hg₀_pos⟩ := hg₂_pos
  have hg₁_pos : ∃ g ∈ G₁, 0 < g 1 := ⟨g₀, hsub hg₀, hg₀_pos⟩
  have hg₂_nn : ∀ g ∈ G₂, 0 ≤ g 0 ∧ 0 ≤ g 1 := fun g hg ↦ hg_nn g (hsub hg)
  have hg₁_1 : ∀ g ∈ G₁, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have hg₂_1 : ∀ g ∈ G₂, 0 ≤ g 1 := fun g hg ↦ (hg₂_nn g hg).2
  have hd_mono : ∀ pd, d2dMaxPc G₁ prm pd ≤ d2dMaxPc G₂ prm pd := fun pd ↦ by
    by_cases hne1 : (d2dPcSet G₁ prm pd).Nonempty
    · have hsub_pc : d2dPcSet G₁ prm pd ⊆ d2dPcSet G₂ prm pd := fun pc hpc ↦ by
        rw [mem_d2dPcSet_iff] at hpc ⊢
        exact ⟨hpc.1, fun g hg ↦ hpc.2 g (hsub hg)⟩
      rw [d2dMaxPc_def, d2dMaxPc_def]
      exact csSup_le_csSup
        (bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos ⟨g₀, hg₀, hg₀_pos⟩ pd)
        hne1 hsub_pc
    · have h0 : d2dMaxPc G₁ prm pd = 0 :=
        d2dMaxPc_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne1)
      rw [h0]
      exact d2dMaxPc_nonneg
        (bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos ⟨g₀, hg₀, hg₀_pos⟩ pd)
  have hsub_reg : regimeOnePdSet G₁ prm ⊆ regimeOnePdSet G₂ prm :=
    fun pd ⟨hIcc, hpc⟩ ↦ ⟨hIcc, hpc.trans (hd_mono pd)⟩
  have hpd_le : optPd G₂ prm ≤ optPd G₁ prm := by
    by_cases hreg1 : (regimeOnePdSet G₁ prm).Nonempty
    · have hreg2 : (regimeOnePdSet G₂ prm).Nonempty := hreg1.mono hsub_reg
      rw [optPd_of_nonempty hreg2, optPd_of_nonempty hreg1]
      exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1.1⟩ hreg1 hsub_reg
    · have h1_eq : optPd G₁ prm = prm.pdMax := optPd_of_not_nonempty hreg1
      rw [h1_eq]
      exact (optPd_mem_Icc hprm hg₂_1 ⟨g₀, hg₀, hg₀_pos⟩).2
  have hpc_le : optPc G₁ prm ≤ optPc G₂ prm := by
    by_cases hreg2 : (regimeOnePdSet G₂ prm).Nonempty
    · rw [optPc_eq_pcMax_of_regimeOne hprm hg₂_1 ⟨g₀, hg₀, hg₀_pos⟩ hreg2]
      exact min_le_left _ _
    · have hreg1 : ¬ (regimeOnePdSet G₁ prm).Nonempty := fun h1 ↦ hreg2 (h1.mono hsub_reg)
      obtain ⟨_, h1eq, _⟩ := optPc_lt_pcMax_of_regimeTwo hprm hreg1
      obtain ⟨_, h2eq, _⟩ := optPc_lt_pcMax_of_regimeTwo hprm hreg2
      rw [h1eq, h2eq]
      exact hd_mono prm.pdMax
  have hopt1 := isOptimalPowerPair_optPair hprm hg_nn hg₁_pos hfeas₁
  have hfeas₂ : ∃ pc pd, RobustAllocationFeasible G₂ prm pc pd :=
    let ⟨pc, pd, hf⟩ := hfeas₁; ⟨pc, pd, hf.mono_set hsub⟩
  have hopt2 := isOptimalPowerPair_optPair hprm hg₂_nn ⟨g₀, hg₀, hg₀_pos⟩ hfeas₂
  have hrate_le : optRate G₁ prm ≤ optRate G₂ prm := by
    rw [optRate_eq_cellularRate, optRate_eq_cellularRate]
    exact hopt2.2 (optPc G₁ prm) (optPd G₁ prm) (hopt1.1.mono_set hsub)
  exact ⟨hpd_le, hpc_le, hrate_le⟩

/-- Symmetric geometry hierarchy comparative statics (`polytope ⊆ ellipsoid ⊆ box`) and
non-robust baseline (`{gBar} ⊆ polytopeSet gBar r`). -/
theorem symmetric_comparative_statics {gBar : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hr : 0 ≤ r)
    (hbox_nn : ∀ g ∈ boxSet gBar r, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hgBar_pos : 0 < gBar 1)
    (hfeas_box : ∃ pc pd, RobustAllocationFeasible (boxSet gBar r) prm pc pd) :
    optPd {gBar} prm ≤ optPd (polytopeSet gBar r) prm ∧
      optPd (polytopeSet gBar r) prm ≤ optPd (ellipsoidSet gBar (r ^ 2)) prm ∧
      optPd (ellipsoidSet gBar (r ^ 2)) prm ≤ optPd (boxSet gBar r) prm ∧
      optRate (boxSet gBar r) prm ≤ optRate (ellipsoidSet gBar (r ^ 2)) prm ∧
      optRate (ellipsoidSet gBar (r ^ 2)) prm ≤ optRate (polytopeSet gBar r) prm ∧
      optRate (polytopeSet gBar r) prm ≤ optRate {gBar} prm := by
  have hgBar_box : gBar ∈ boxSet gBar r := by simp [hr]
  have hgBar_poly : gBar ∈ polytopeSet gBar r := by simp [hr]
  have hsub_nr : ({gBar} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polytopeSet gBar r :=
    Set.singleton_subset_iff.mpr hgBar_poly
  have hsub_pe : polytopeSet gBar r ⊆ ellipsoidSet gBar (r ^ 2) :=
    polytopeSet_subset_ellipsoidSet_sq gBar r
  have hsub_eb : ellipsoidSet gBar (r ^ 2) ⊆ boxSet gBar r :=
    ellipsoidSet_sq_subset_boxSet gBar hr
  have hfeas_ell : ∃ pc pd, RobustAllocationFeasible (ellipsoidSet gBar (r ^ 2)) prm pc pd :=
    let ⟨pc, pd, hf⟩ := hfeas_box; ⟨pc, pd, hf.mono_set hsub_eb⟩
  have hfeas_poly : ∃ pc pd, RobustAllocationFeasible (polytopeSet gBar r) prm pc pd :=
    let ⟨pc, pd, hf⟩ := hfeas_ell; ⟨pc, pd, hf.mono_set hsub_pe⟩
  have hell_nn : ∀ g ∈ ellipsoidSet gBar (r ^ 2), 0 ≤ g 0 ∧ 0 ≤ g 1 :=
    fun g hg ↦ hbox_nn g (hsub_eb hg)
  have hpoly_nn : ∀ g ∈ polytopeSet gBar r, 0 ≤ g 0 ∧ 0 ≤ g 1 :=
    fun g hg ↦ hell_nn g (hsub_pe hg)
  have c_eb := optPower_comparative_statics hprm hbox_nn
    ⟨gBar, hsub_pe hgBar_poly, hgBar_pos⟩ hsub_eb hfeas_box
  have c_pe := optPower_comparative_statics hprm hell_nn ⟨gBar, hgBar_poly, hgBar_pos⟩
    hsub_pe hfeas_ell
  have c_nr := optPower_comparative_statics hprm hpoly_nn ⟨gBar, rfl, hgBar_pos⟩
    hsub_nr hfeas_poly
  exact ⟨c_nr.1, c_pe.1, c_eb.1, c_eb.2.2, c_pe.2.2, c_nr.2.2⟩

/-- Quantile-SVC monotonicity in outage tolerance `ε₁ ≤ ε₂`: larger outage probability shrinks the
WGIK polytope, lowering optimal D2D power and increasing optimal cellular rate (Figs. 9--10). -/
theorem quantileSvc_comparative_statics_eps {N : ℕ} (hN : 0 < N)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {ρ : H} {lam : Fin N → ℝ} (hρ : ρ = Optimization.svddDualCenter φ ξ lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hξ_inner : ∀ i j : Fin N, ⟪φ (ξ i), φ (ξ j)⟫_ℝ = d2dWgikKernel Ξ Q (ξ i) (ξ j))
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {l₁ l₂ : Fin N}
    (hl₁ : quantileSvcScore φ ρ (ξ l₁) = quantileSvcRadius hN φ ρ ξ ε₁)
    (hl₂ : quantileSvcScore φ ρ (ξ l₂) = quantileSvcRadius hN φ ρ ξ ε₂)
    {prm : D2DNetworkParams} (hprm : IsValidParams prm)
    (h1_nn : ∀ g ∈ wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l₁), 0 ≤ g 0 ∧ 0 ≤ g 1)
    (h2_pos : ∃ g₀ ∈ wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l₂), 0 < g₀ 1)
    (hfeas₁ : ∃ pc pd,
      RobustAllocationFeasible (wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l₁))
        prm pc pd) :
    optPd (wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l₂)) prm ≤
        optPd (wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l₁)) prm ∧
      optRate (wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l₁)) prm ≤
        optRate (wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l₂)) prm := by
  have hϱ := quantileSvc_wgikPolytopeRadius_mono_of_eps hN hρ hlam_nn hξ_inner hε hl₁ hl₂
  have hsub := wgikPolytopeSet_mono Q ξ lam hϱ
  have hcs := optPower_comparative_statics hprm h1_nn h2_pos hsub hfeas₁
  exact ⟨hcs.1, hcs.2.2⟩

end GlobalOptimum

end Papers.arxiv_2105_08324

end
