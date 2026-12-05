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

public import Papers.arxiv_2105_08324.SystemModel
public import Papers.arxiv_2105_08324.SymmetricRobust
public import Papers.arxiv_2105_08324.SoftSVC
public import Papers.arxiv_2105_08324.KernelRobust
public import Papers.arxiv_2105_08324.QuantileSVC

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Power Allocation Feasibility, Convexity, and Subproblem Structure

This module formalizes Section III-D, Section IV-B, and Section V-A power allocation feasibility,
dual equivalences, joint convexity, objective non-concavity, and fixed-`pd` subproblem structure
(Problems (6), (29), (30), (51), and (57)) of Wu, Liu, Yang, and Quek, *"Learning-Based Robust
Resource allocation for D2D Underlaying Cellular Network"* (arXiv:2105.08324v1), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08324.RobustAllocationFeasible`,
  `Papers.arxiv_2105_08324.NonRobustAllocationFeasible`,
  `Papers.arxiv_2105_08324.PolytopeAllocationFeasible`,
  `Papers.arxiv_2105_08324.EllipsoidAllocationFeasible`,
  `Papers.arxiv_2105_08324.BoxAllocationFeasible`,
  `Papers.arxiv_2105_08324.WGIKAllocationFeasible`: feasibility predicates for Problems (6), (29),
  (51), and (57), with exact dual equivalences and `ChanceAllocationFeasible` certificates.
* `Papers.arxiv_2105_08324.convex_robustAllocationFeasibleSet`,
  `Papers.arxiv_2105_08324.not_concaveOn_cellularRate`: joint convexity of all robust feasible
  sets and formal non-concavity of the joint Shannon rate objective (Section III-D).
* `Papers.arxiv_2105_08324.Subproblem30Feasible`,
  `Papers.arxiv_2105_08324.concaveOn_cellularRate_pc`,
  `Papers.arxiv_2105_08324.d2dMaxPc`, `Papers.arxiv_2105_08324.subproblemMaxPc`: fixed-`pd`
  subproblem (30), concavity in `pc`, attainment, and monotonicity of `d2dMaxPc`.
-/

public section

namespace Papers.arxiv_2105_08324

open MeasureTheory Set Finset
open scoped Matrix InnerProductSpace ENNReal NNReal

/-! ### 1. Power Allocation Feasibility Predicates and Dual Equivalences -/

section Feasibility

/-- Robust power allocation feasibility over an uncertainty set `G` (Problem (6)). -/
def RobustAllocationFeasible (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pc pd : ℝ) : Prop :=
  prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
    (∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) ∧
    0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax

/-- Definitional unfolding of `RobustAllocationFeasible`. -/
theorem robustAllocationFeasible_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pc pd : ℝ) :
    RobustAllocationFeasible G prm pc pd =
      (prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax) := by rfl

/-- Characterization of `RobustAllocationFeasible`. -/
@[simp, grind =]
theorem robustAllocationFeasible_iff {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} {pc pd : ℝ} :
    RobustAllocationFeasible G prm pc pd ↔
      prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax := by rfl

/-- Under valid parameters, any `RobustAllocationFeasible` cellular power is positive. -/
theorem RobustAllocationFeasible.pc_pos {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} {pc pd : ℝ} (hprm : IsValidParams prm)
    (h : RobustAllocationFeasible G prm pc pd) : 0 < pc := by
  by_contra hle
  have hpc : pc = 0 := le_antisymm (not_lt.mp hle) h.2.2.1
  have hc := h.1
  rw [hpc, cellularSinr_zero_pc] at hc
  linarith [hprm.γcMin_pos]

/-- Antitonicity of `RobustAllocationFeasible` with respect to uncertainty set inclusion. -/
theorem RobustAllocationFeasible.mono_set {G₁ G₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : G₂ ⊆ G₁) {prm : D2DNetworkParams} {pc pd : ℝ}
    (h : RobustAllocationFeasible G₁ prm pc pd) :
    RobustAllocationFeasible G₂ prm pc pd :=
  ⟨h.1, fun g hg ↦ h.2.1 g (hsub hg), h.2.2⟩

/-- Cone scaling preserves `RobustAllocationFeasible` whenever scaled powers remain in budget. -/
theorem RobustAllocationFeasible.smul_of_one_le {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} {pc pd α : ℝ} (hprm : IsValidParams prm)
    (h : RobustAllocationFeasible G prm pc pd) (hα : 1 ≤ α)
    (hpcMax : α * pc ≤ prm.pcMax) (hpdMax : α * pd ≤ prm.pdMax) :
    RobustAllocationFeasible G prm (α * pc) (α * pd) := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hpc0 : 0 ≤ α * pc := mul_nonneg hα0 h.2.2.1
  have hpd0 : 0 ≤ α * pd := mul_nonneg hα0 h.2.2.2.2.1
  have hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB (α * pc) (α * pd) := by
    rcases hα.eq_or_lt with rfl | hlt
    · simpa using h.1
    · exact h.1.trans (cellularSinr_lt_scale hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg hlt
        (h.pc_pos hprm) h.2.2.2.2.1).le
  refine ⟨hc, fun g hg ↦ ?_, hpc0, hpcMax, hpd0, hpdMax⟩
  rw [powerVec_smul, real_inner_smul_left]
  calc
    prm.γdMin = 1 * prm.γdMin := (one_mul _).symm
    _ ≤ α * prm.γdMin := mul_le_mul_of_nonneg_right hα hprm.γdMin_pos.le
    _ ≤ α * ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ :=
        mul_le_mul_of_nonneg_left (h.2.1 g hg) hα0

/-- Every `RobustAllocationFeasible` pair certifies `ChanceAllocationFeasible` under HPR
coverage and nonnegative interference gain `g 1 ≥ 0` on `G`. -/
theorem chanceAllocationFeasible_of_robust {P : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure P] {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    {pc pd : ℝ} (hσ : 0 < prm.σ2) (hP : 1 - prm.ε ≤ P.real G)
    (hg1 : ∀ g ∈ G, 0 ≤ g 1) (h : RobustAllocationFeasible G prm pc pd) :
    ChanceAllocationFeasible P prm pc pd :=
  chanceAllocationFeasible_of_hpr hσ hP h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 hg1 h.2.1

/-- Non-robust baseline feasibility using only the nominal channel vector `{gBar}`. -/
def NonRobustAllocationFeasible (gBar : EuclideanSpace ℝ (Fin 2)) (prm : D2DNetworkParams)
    (pc pd : ℝ) : Prop :=
  RobustAllocationFeasible {gBar} prm pc pd

/-- Definitional unfolding of `NonRobustAllocationFeasible`. -/
theorem nonRobustAllocationFeasible_def (gBar : EuclideanSpace ℝ (Fin 2)) (prm : D2DNetworkParams)
    (pc pd : ℝ) :
    NonRobustAllocationFeasible gBar prm pc pd = RobustAllocationFeasible {gBar} prm pc pd := by
  rfl

/-- Characterization of `NonRobustAllocationFeasible`. -/
@[simp, grind =]
theorem nonRobustAllocationFeasible_iff {gBar : EuclideanSpace ℝ (Fin 2)}
    {prm : D2DNetworkParams} {pc pd : ℝ} :
    NonRobustAllocationFeasible gBar prm pc pd ↔ RobustAllocationFeasible {gBar} prm pc pd := by
  rfl

/-- Polytope robust counterpart power allocation feasibility (Problem (29) with Eq. (15)). -/
def PolytopeAllocationFeasible (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) (prm : D2DNetworkParams)
    (pc pd : ℝ) : Prop :=
  prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
    (∃ x : Fin 4 → ℝ,
      PolytopeRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Γ prm.γdMin x) ∧
    0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax

/-- Definitional unfolding of `PolytopeAllocationFeasible`. -/
theorem polytopeAllocationFeasible_def (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ)
    (prm : D2DNetworkParams) (pc pd : ℝ) :
    PolytopeAllocationFeasible gBar Γ prm pc pd =
      (prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∃ x : Fin 4 → ℝ,
          PolytopeRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Γ prm.γdMin x) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax) := by rfl

/-- Characterization of `PolytopeAllocationFeasible`. -/
@[simp, grind =]
theorem polytopeAllocationFeasible_iff {gBar : EuclideanSpace ℝ (Fin 2)} {Γ : ℝ}
    {prm : D2DNetworkParams} {pc pd : ℝ} :
    PolytopeAllocationFeasible gBar Γ prm pc pd ↔
      prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∃ x : Fin 4 → ℝ,
          PolytopeRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Γ prm.γdMin x) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax := by rfl

/-- Ellipsoidal robust counterpart power allocation feasibility (Problem (29) with Eq. (22)). -/
def EllipsoidAllocationFeasible (gBar : EuclideanSpace ℝ (Fin 2)) (Λ : ℝ)
    (prm : D2DNetworkParams) (pc pd : ℝ) : Prop :=
  prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
    EllipsoidRobustConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd)
      (Real.sqrt Λ) prm.γdMin ∧
    0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax

/-- Definitional unfolding of `EllipsoidAllocationFeasible`. -/
theorem ellipsoidAllocationFeasible_def (gBar : EuclideanSpace ℝ (Fin 2)) (Λ : ℝ)
    (prm : D2DNetworkParams) (pc pd : ℝ) :
    EllipsoidAllocationFeasible gBar Λ prm pc pd =
      (prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        EllipsoidRobustConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd)
          (Real.sqrt Λ) prm.γdMin ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax) := by rfl

/-- Characterization of `EllipsoidAllocationFeasible`. -/
@[simp, grind =]
theorem ellipsoidAllocationFeasible_iff {gBar : EuclideanSpace ℝ (Fin 2)} {Λ : ℝ}
    {prm : D2DNetworkParams} {pc pd : ℝ} :
    EllipsoidAllocationFeasible gBar Λ prm pc pd ↔
      prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        EllipsoidRobustConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd)
          (Real.sqrt Λ) prm.γdMin ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax := by rfl

/-- Box robust counterpart power allocation feasibility (Problem (29) with Eq. (28)). -/
def BoxAllocationFeasible (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ) (prm : D2DNetworkParams)
    (pc pd : ℝ) : Prop :=
  prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
    (∃ y : Fin 4 → ℝ,
      BoxRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Ψ prm.γdMin y) ∧
    0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax

/-- Definitional unfolding of `BoxAllocationFeasible`. -/
theorem boxAllocationFeasible_def (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ)
    (prm : D2DNetworkParams) (pc pd : ℝ) :
    BoxAllocationFeasible gBar Ψ prm pc pd =
      (prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∃ y : Fin 4 → ℝ,
          BoxRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Ψ prm.γdMin y) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax) := by rfl

/-- Characterization of `BoxAllocationFeasible`. -/
@[simp, grind =]
theorem boxAllocationFeasible_iff {gBar : EuclideanSpace ℝ (Fin 2)} {Ψ : ℝ}
    {prm : D2DNetworkParams} {pc pd : ℝ} :
    BoxAllocationFeasible gBar Ψ prm pc pd ↔
      prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∃ y : Fin 4 → ℝ,
          BoxRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Ψ prm.γdMin y) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax := by rfl

/-- WGIK polytope robust counterpart power allocation feasibility (Problems (51) and (57)). -/
def WGIKAllocationFeasible {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ)
    (prm : D2DNetworkParams) (pc pd : ℝ) : Prop :=
  prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
    (∃ κ φ ω,
      WGIKRobustDualConstraint Q ξ lam ϱ (powerVec prm.σ2 prm.γdMin pc pd) prm.γdMin κ φ ω) ∧
    0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax

/-- Definitional unfolding of `WGIKAllocationFeasible`. -/
theorem wgikAllocationFeasible_def {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ)
    (prm : D2DNetworkParams) (pc pd : ℝ) :
    WGIKAllocationFeasible Q ξ lam ϱ prm pc pd =
      (prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∃ κ φ ω,
          WGIKRobustDualConstraint Q ξ lam ϱ (powerVec prm.σ2 prm.γdMin pc pd) prm.γdMin κ φ ω) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax) := by rfl

/-- Characterization of `WGIKAllocationFeasible`. -/
@[simp, grind =]
theorem wgikAllocationFeasible_iff {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {ϱ : ℝ}
    {prm : D2DNetworkParams} {pc pd : ℝ} :
    WGIKAllocationFeasible Q ξ lam ϱ prm pc pd ↔
      prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∃ κ φ ω,
          WGIKRobustDualConstraint Q ξ lam ϱ (powerVec prm.σ2 prm.γdMin pc pd) prm.γdMin κ φ ω) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax := by rfl

/-- Equivalence between `PolytopeAllocationFeasible` and `RobustAllocationFeasible` on
`polytopeSet gBar Γ` under physical D2D parameters. -/
theorem polytopeAllocationFeasible_iff_robust {gBar : EuclideanSpace ℝ (Fin 2)} {Γ : ℝ}
    {prm : D2DNetworkParams} {pc pd : ℝ} (hσ : 0 < prm.σ2) (hγd : 0 < prm.γdMin)
    (hΓ : 0 ≤ Γ) (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1) :
    PolytopeAllocationFeasible gBar Γ prm pc pd ↔
      RobustAllocationFeasible (polytopeSet gBar Γ) prm pc pd := by
  constructor
  · rintro ⟨hc, hx, hpc0, hpcM, hpd0, hpdM⟩
    have hp1 : powerVec prm.σ2 prm.γdMin pc pd 1 ≤ 0 := by
      rw [powerVec_one]; exact neg_nonpos.mpr (div_nonneg (mul_nonneg hpc0 hγd.le) hσ.le)
    exact ⟨hc, (exists_polytopeRobustDualConstraint_iff_exact_of_sign
      hΓ hg0 hg1 hγd hp1).mp hx, hpc0, hpcM, hpd0, hpdM⟩
  · rintro ⟨hc, hrob, hpc0, hpcM, hpd0, hpdM⟩
    have hp1 : powerVec prm.σ2 prm.γdMin pc pd 1 ≤ 0 := by
      rw [powerVec_one]; exact neg_nonpos.mpr (div_nonneg (mul_nonneg hpc0 hγd.le) hσ.le)
    exact ⟨hc, (exists_polytopeRobustDualConstraint_iff_exact_of_sign
      hΓ hg0 hg1 hγd hp1).mpr hrob, hpc0, hpcM, hpd0, hpdM⟩

/-- Equivalence between `EllipsoidAllocationFeasible` and `RobustAllocationFeasible` on
`ellipsoidSet gBar Λ` for `0 ≤ Λ`. -/
theorem ellipsoidAllocationFeasible_iff_robust {gBar : EuclideanSpace ℝ (Fin 2)} {Λ : ℝ}
    {prm : D2DNetworkParams} {pc pd : ℝ} (hΛ : 0 ≤ Λ) :
    EllipsoidAllocationFeasible gBar Λ prm pc pd ↔
      RobustAllocationFeasible (ellipsoidSet gBar Λ) prm pc pd := by
  simp only [EllipsoidAllocationFeasible, RobustAllocationFeasible,
    forall_mem_ellipsoidSet_iff_robustConstraint hΛ]

/-- Equivalence between `BoxAllocationFeasible` and `RobustAllocationFeasible` on
`boxSet gBar Ψ` under physical D2D parameters. -/
theorem boxAllocationFeasible_iff_robust {gBar : EuclideanSpace ℝ (Fin 2)} {Ψ : ℝ}
    {prm : D2DNetworkParams} {pc pd : ℝ} (hσ : 0 < prm.σ2) (hγd : 0 < prm.γdMin)
    (hΨ : 0 ≤ Ψ) (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1) :
    BoxAllocationFeasible gBar Ψ prm pc pd ↔
      RobustAllocationFeasible (boxSet gBar Ψ) prm pc pd := by
  constructor
  · rintro ⟨hc, hy, hpc0, hpcM, hpd0, hpdM⟩
    have hp1 : powerVec prm.σ2 prm.γdMin pc pd 1 ≤ 0 := by
      rw [powerVec_one]; exact neg_nonpos.mpr (div_nonneg (mul_nonneg hpc0 hγd.le) hσ.le)
    exact ⟨hc, (exists_boxRobustDualConstraint_iff_exact_of_sign
      hΨ hg0 hg1 hγd hp1).mp hy, hpc0, hpcM, hpd0, hpdM⟩
  · rintro ⟨hc, hrob, hpc0, hpcM, hpd0, hpdM⟩
    have hp1 : powerVec prm.σ2 prm.γdMin pc pd 1 ≤ 0 := by
      rw [powerVec_one]; exact neg_nonpos.mpr (div_nonneg (mul_nonneg hpc0 hγd.le) hσ.le)
    exact ⟨hc, (exists_boxRobustDualConstraint_iff_exact_of_sign
      hΨ hg0 hg1 hγd hp1).mpr hrob, hpc0, hpcM, hpd0, hpdM⟩

/-- Strong LP duality equivalence between `WGIKAllocationFeasible` and
`RobustAllocationFeasible` on `wgikPolytopeSet Q ξ lam ϱ`. -/
theorem wgikAllocationFeasible_iff_robust {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} {ϱ : ℝ}
    (hne : (wgikPolytopeSet Q ξ lam ϱ).Nonempty) {prm : D2DNetworkParams} {pc pd : ℝ} :
    WGIKAllocationFeasible Q ξ lam ϱ prm pc pd ↔
      RobustAllocationFeasible (wgikPolytopeSet Q ξ lam ϱ) prm pc pd := by
  simp only [WGIKAllocationFeasible, RobustAllocationFeasible,
    forall_mem_wgikPolytopeSet_iff_exists_dual hne]

/-- Quantile-SVC equivalence at `ϱ = wgikPolytopeRadius Q ξ lam lε` (Equation (57)). -/
theorem quantileSvc_wgikAllocationFeasible_iff_robust {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} (lε : Fin N)
    {prm : D2DNetworkParams} {pc pd : ℝ} :
    WGIKAllocationFeasible Q ξ lam (wgikPolytopeRadius Q ξ lam lε) prm pc pd ↔
      RobustAllocationFeasible
        (wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε)) prm pc pd :=
  wgikAllocationFeasible_iff_robust ⟨ξ lε, mem_wgikPolytopeSet_self Q ξ lam lε⟩

end Feasibility

/-! ### 2. Convexity of Feasible Sets and Non-Concavity of Joint Throughput -/

section ConvexityAndNonConcavity

private lemma cellularSinr_ge_iff_linear {σ2 gc gdB γcMin pc pd : ℝ} (hσ : 0 < σ2)
    (hgdB : 0 ≤ gdB) (hpd : 0 ≤ pd) :
    γcMin ≤ cellularSinr σ2 gc gdB pc pd ↔ γcMin * (σ2 + pd * gdB) ≤ pc * gc := by
  have hden : 0 < σ2 + pd * gdB := by positivity
  rw [cellularSinr_def, le_div_iff₀ hden]

private lemma powerVec_convex_comb (σ2 γdMin a b pc₁ pd₁ pc₂ pd₂ : ℝ) :
    powerVec σ2 γdMin (a * pc₁ + b * pc₂) (a * pd₁ + b * pd₂) =
      a • powerVec σ2 γdMin pc₁ pd₁ + b • powerVec σ2 γdMin pc₂ pd₂ := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change powerVec σ2 γdMin (a * pc₁ + b * pc₂) (a * pd₁ + b * pd₂) 0 =
      (a • powerVec σ2 γdMin pc₁ pd₁ + b • powerVec σ2 γdMin pc₂ pd₂) 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      powerVec_zero, powerVec_zero, powerVec_zero]
    ring
  · change powerVec σ2 γdMin (a * pc₁ + b * pc₂) (a * pd₁ + b * pd₂) 1 =
      (a • powerVec σ2 γdMin pc₁ pd₁ + b • powerVec σ2 γdMin pc₂ pd₂) 1
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      powerVec_one, powerVec_one, powerVec_one]
    ring

private lemma cellularSinr_bounds_convex_comb {prm : D2DNetworkParams} (hσ : 0 < prm.σ2)
    (hgdB : 0 ≤ prm.gdB) {p₁ p₂ : ℝ × ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hc1 : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB p₁.1 p₁.2)
    (hc2 : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB p₂.1 p₂.2)
    (hpc10 : 0 ≤ p₁.1) (hpc1M : p₁.1 ≤ prm.pcMax) (hpd10 : 0 ≤ p₁.2) (hpd1M : p₁.2 ≤ prm.pdMax)
    (hpc20 : 0 ≤ p₂.1) (hpc2M : p₂.1 ≤ prm.pcMax) (hpd20 : 0 ≤ p₂.2) (hpd2M : p₂.2 ≤ prm.pdMax) :
    prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) ∧
      0 ≤ a * p₁.1 + b * p₂.1 ∧ a * p₁.1 + b * p₂.1 ≤ prm.pcMax ∧
      0 ≤ a * p₁.2 + b * p₂.2 ∧ a * p₁.2 + b * p₂.2 ≤ prm.pdMax := by
  have hp1_lin := (cellularSinr_ge_iff_linear hσ hgdB hpd10).mp hc1
  have hp2_lin := (cellularSinr_ge_iff_linear hσ hgdB hpd20).mp hc2
  have hpd_comb : 0 ≤ a * p₁.2 + b * p₂.2 := by nlinarith
  refine ⟨(cellularSinr_ge_iff_linear hσ hgdB hpd_comb).mpr ?_,
    by nlinarith, by nlinarith, hpd_comb, by nlinarith⟩
  have hs : a * prm.γcMin * prm.σ2 + b * prm.γcMin * prm.σ2 = prm.γcMin * prm.σ2 := by
    calc a * prm.γcMin * prm.σ2 + b * prm.γcMin * prm.σ2 =
          (a + b) * (prm.γcMin * prm.σ2) := by ring
      _ = prm.γcMin * prm.σ2 := by rw [hab, one_mul]
  nlinarith

private lemma convex_powerAllocationSet_of {F : ℝ → ℝ → Prop} {prm : D2DNetworkParams}
    {D : EuclideanSpace ℝ (Fin 2) → Prop} (hσ : 0 < prm.σ2) (hgdB : 0 ≤ prm.gdB)
    (hF : ∀ pc pd, F pc pd ↔
      prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        D (powerVec prm.σ2 prm.γdMin pc pd) ∧
        0 ≤ pc ∧ pc ≤ prm.pcMax ∧ 0 ≤ pd ∧ pd ≤ prm.pdMax)
    (hD : Convex ℝ {v | D v}) :
    Convex ℝ {p : ℝ × ℝ | F p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, hF] at hp₁ hp₂
  rw [Set.mem_ofPred_eq, hF,
    show (a • p₁ + b • p₂).1 = a * p₁.1 + b * p₂.1 from rfl,
    show (a • p₁ + b • p₂).2 = a * p₁.2 + b * p₂.2 from rfl]
  have hcb := cellularSinr_bounds_convex_comb hσ hgdB ha hb hab hp₁.1 hp₂.1
    hp₁.2.2.1 hp₁.2.2.2.1 hp₁.2.2.2.2.1 hp₁.2.2.2.2.2
    hp₂.2.2.1 hp₂.2.2.2.1 hp₂.2.2.2.2.1 hp₂.2.2.2.2.2
  have hd := hD hp₁.2.1 hp₂.2.1 ha hb hab
  rw [Set.mem_ofPred_eq, ← powerVec_convex_comb] at hd
  exact ⟨hcb.1, hd, hcb.2⟩

private lemma convex_matrixDualSet (M : Matrix (Fin 4) (Fin 2) ℝ) (rhs : Fin 4 → ℝ) (c : ℝ) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin 2) |
      ∃ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) ∧ -(Mᵀ *ᵥ x) ≤ v.ofLp ∧ c ≤ -(rhs ⬝ᵥ x)} := by
  rintro v₁ ⟨x₁, hx10, hx1l, hx1c⟩ v₂ ⟨x₂, hx20, hx2l, hx2c⟩ a b ha hb hab
  refine ⟨a • x₁ + b • x₂, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx10 i, hx20 i]
  · have h1 := hx1l j
    have h2 := hx2l j
    have hv : (a • v₁ + b • v₂).ofLp j = a * v₁.ofLp j + b * v₂.ofLp j := rfl
    rw [hv, Pi.neg_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.neg_apply] at h1 h2
    nlinarith
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := by nlinarith

/-- Joint convexity of the robust power allocation feasible set in `ℝ × ℝ`. -/
theorem convex_robustAllocationFeasibleSet (G : Set (EuclideanSpace ℝ (Fin 2)))
    {prm : D2DNetworkParams} (hσ : 0 < prm.σ2) (hgdB : 0 ≤ prm.gdB) :
    Convex ℝ {p : ℝ × ℝ | RobustAllocationFeasible G prm p.1 p.2} := by
  refine convex_powerAllocationSet_of
    (D := fun v ↦ ∀ g ∈ G, prm.γdMin ≤ ⟪v, g⟫_ℝ)
    hσ hgdB (fun _ _ ↦ robustAllocationFeasible_iff) ?_
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab g hg
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hv₁ g hg) ha
  have h2 := mul_le_mul_of_nonneg_left (hv₂ g hg) hb
  calc prm.γdMin = a * prm.γdMin + b * prm.γdMin := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ⟪v₁, g⟫_ℝ + b * ⟪v₂, g⟫_ℝ := add_le_add h1 h2

/-- Joint convexity of the polytope dual feasible set in `ℝ × ℝ` (Problem (29)/(15)). -/
theorem convex_polytopeAllocationFeasibleSet (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ)
    {prm : D2DNetworkParams} (hσ : 0 < prm.σ2) (hgdB : 0 ≤ prm.gdB) :
    Convex ℝ {p : ℝ × ℝ | PolytopeAllocationFeasible gBar Γ prm p.1 p.2} := by
  refine convex_powerAllocationSet_of
    (D := fun v ↦ ∃ x : Fin 4 → ℝ, PolytopeRobustDualConstraint gBar v Γ prm.γdMin x)
    hσ hgdB (fun _ _ ↦ polytopeAllocationFeasible_iff) ?_
  simpa only [polytopeRobustDualConstraint_iff, polytopeDualObj_apply, neg_dotProduct] using
    convex_matrixDualSet polytopeMatrix
      ((fun _ ↦ Γ) + polytopeMatrix *ᵥ gBar.ofLp) prm.γdMin

/-- Joint convexity of the ellipsoidal SOC feasible set in `ℝ × ℝ` (Problem (29)/(22)). -/
theorem convex_ellipsoidAllocationFeasibleSet (gBar : EuclideanSpace ℝ (Fin 2)) (Λ : ℝ)
    {prm : D2DNetworkParams} (hσ : 0 < prm.σ2) (hgdB : 0 ≤ prm.gdB) :
    Convex ℝ {p : ℝ × ℝ | EllipsoidAllocationFeasible gBar Λ prm p.1 p.2} :=
  convex_powerAllocationSet_of hσ hgdB (fun _ _ ↦ ellipsoidAllocationFeasible_iff)
    (convex_ellipsoidRobustConstraint gBar (Real.sqrt_nonneg Λ) prm.γdMin)

/-- Joint convexity of the box dual feasible set in `ℝ × ℝ` (Problem (29)/(28)). -/
theorem convex_boxAllocationFeasibleSet (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ)
    {prm : D2DNetworkParams} (hσ : 0 < prm.σ2) (hgdB : 0 ≤ prm.gdB) :
    Convex ℝ {p : ℝ × ℝ | BoxAllocationFeasible gBar Ψ prm p.1 p.2} := by
  refine convex_powerAllocationSet_of
    (D := fun v ↦ ∃ y : Fin 4 → ℝ, BoxRobustDualConstraint gBar v Ψ prm.γdMin y)
    hσ hgdB (fun _ _ ↦ boxAllocationFeasible_iff) ?_
  simpa only [boxRobustDualConstraint_iff, boxDualObj_apply, neg_dotProduct] using
    convex_matrixDualSet boxMatrix
      ((fun _ ↦ Ψ) + boxMatrix *ᵥ gBar.ofLp) prm.γdMin

/-- Joint convexity of the WGIK LP dual feasible set in `ℝ × ℝ` (Problems (51) and (57)). -/
theorem convex_wgikAllocationFeasibleSet {N : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (ϱ : ℝ)
    {prm : D2DNetworkParams} (hσ : 0 < prm.σ2) (hgdB : 0 ≤ prm.gdB) :
    Convex ℝ {p : ℝ × ℝ | WGIKAllocationFeasible Q ξ lam ϱ prm p.1 p.2} := by
  refine convex_powerAllocationSet_of
    (D := fun v ↦ ∃ κ φ ω, WGIKRobustDualConstraint Q ξ lam ϱ v prm.γdMin κ φ ω)
    hσ hgdB (fun _ _ ↦ wgikAllocationFeasible_iff) ?_
  rintro v₁ ⟨κ₁, φ₁, ω₁, hw1⟩ v₂ ⟨κ₂, φ₂, ω₂, hw2⟩ a b ha hb hab
  rw [wgikRobustDualConstraint_iff] at hw1 hw2
  refine ⟨a * κ₁ + b * κ₂, a • φ₁ + b • φ₂, a • ω₁ + b • ω₂, ?_⟩
  rw [wgikRobustDualConstraint_iff]
  refine ⟨by nlinarith [hw1.1, hw2.1], fun i hi k ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hw1.2.1 i hi k).1, (hw2.2.1 i hi k).1],
      by nlinarith [(hw1.2.1 i hi k).2, (hw2.2.1 i hi k).2]⟩
  · have hsum :
        ∑ i ∈ svcSupportSet lam, Qᵀ *ᵥ ((a • ω₁ + b • ω₂) i - (a • φ₁ + b • φ₂) i) =
          a • ∑ i ∈ svcSupportSet lam, Qᵀ *ᵥ (ω₁ i - φ₁ i) +
            b • ∑ i ∈ svcSupportSet lam, Qᵀ *ᵥ (ω₂ i - φ₂ i) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiff : (a • ω₁ + b • ω₂) i - (a • φ₁ + b • φ₂) i =
          a • (ω₁ i - φ₁ i) + b • (ω₂ i - φ₂ i) := by
        ext k; simp; ring
      rw [hdiff, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hsum, hw1.2.2.1, hw2.2.2.1]
    rfl
  · ext k
    have hk1 := congrFun (hw1.2.2.2.1 i hi) k
    have hk2 := congrFun (hw2.2.2.2.1 i hi) k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at hk1 hk2 ⊢
    nlinarith
  · have hdot :
        ∑ i ∈ svcSupportSet lam,
            ((a • ω₁ + b • ω₂) i - (a • φ₁ + b • φ₂) i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp) =
          a * ∑ i ∈ svcSupportSet lam, (ω₁ i - φ₁ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp) +
            b * ∑ i ∈ svcSupportSet lam, (ω₂ i - φ₂ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiff : (a • ω₁ + b • ω₂) i - (a • φ₁ + b • φ₂) i =
          a • (ω₁ i - φ₁ i) + b • (ω₂ i - φ₂ i) := by
        ext k; simp; ring
      rw [hdiff, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [hdot]
    have h1 := mul_le_mul_of_nonneg_left hw1.2.2.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hw2.2.2.2.2 hb
    calc
      prm.γdMin = a * prm.γdMin + b * prm.γdMin := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (∑ i ∈ svcSupportSet lam, (ω₁ i - φ₁ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp) - ϱ * κ₁) +
          b * (∑ i ∈ svcSupportSet lam, (ω₂ i - φ₂ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp) - ϱ * κ₂) :=
          add_le_add h1 h2
      _ = a * ∑ i ∈ svcSupportSet lam, (ω₁ i - φ₁ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp) +
          b * ∑ i ∈ svcSupportSet lam, (ω₂ i - φ₂ i) ⬝ᵥ (Q *ᵥ (ξ i).ofLp) -
          ϱ * (a * κ₁ + b * κ₂) := by ring

/-- Section III-D non-concavity: for positive bandwidth, noise power, cellular gain, and
D2D-to-BS interference gain, `(pc, pd) ↦ cellularRate B σ2 gc gdB pc pd` is not jointly concave on
`[0, ∞) × [0, ∞)`. -/
theorem not_concaveOn_cellularRate {B σ2 gc gdB : ℝ} (hB : 0 < B) (hσ : 0 < σ2) (hgc : 0 < gc)
    (hgdB : 0 < gdB) :
    ¬ ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (fun p ↦ cellularRate B σ2 gc gdB p.1 p.2) := by
  intro hconc
  let p₁ : ℝ × ℝ := (σ2 / gc, 0)
  let p₂ : ℝ × ℝ := (σ2 / gc, 2 * σ2 / gdB)
  have hp₁ : p₁ ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    ⟨div_nonneg hσ.le hgc.le, le_rfl⟩
  have hp₂ : p₂ ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    ⟨div_nonneg hσ.le hgc.le, div_nonneg (by positivity) hgdB.le⟩
  have hmid := hconc.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hcomb : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) = (σ2 / gc, σ2 / gdB) := by
    ext <;> simp [p₁, p₂] <;> ring
  have hr₁ : cellularRate B σ2 gc gdB p₁.1 p₁.2 = B := by
    rw [cellularRate_def, cellularSinr_def]
    simp only [p₁, zero_mul, add_zero, div_mul_cancel₀ _ hgc.ne', div_self hσ.ne']
    have hlog : Real.logb 2 (1 + 1) = 1 := by norm_num
    rw [hlog, mul_one]
  have hr₂ : cellularRate B σ2 gc gdB p₂.1 p₂.2 = B * Real.logb 2 (4 / 3) := by
    rw [cellularRate_def, cellularSinr_def]
    simp only [p₂, div_mul_cancel₀ _ hgc.ne', div_mul_cancel₀ _ hgdB.ne']
    have hsinr : 1 + σ2 / (σ2 + 2 * σ2) = 4 / 3 := by field_simp [hσ.ne']; ring
    rw [hsinr]
  have hrm : cellularRate B σ2 gc gdB ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = B * Real.logb 2 (3 / 2) := by
    rw [hcomb, cellularRate_def, cellularSinr_def]
    simp only [div_mul_cancel₀ _ hgc.ne', div_mul_cancel₀ _ hgdB.ne']
    have hsinr : 1 + σ2 / (σ2 + σ2) = 3 / 2 := by field_simp [hσ.ne']; ring
    rw [hsinr]
  simp only [smul_eq_mul] at hmid
  rw [hr₁, hr₂, hrm] at hmid
  have hlog_ineq : 2 * Real.logb 2 (3 / 2) < 1 + Real.logb 2 (4 / 3) := by
    have h2 : (2 : ℝ) * Real.logb 2 (3 / 2) = Real.logb 2 (9 / 4) := by
      rw [show (2 : ℝ) * Real.logb 2 (3 / 2) = ((2 : ℕ) : ℝ) * Real.logb 2 (3 / 2) from rfl,
        ← Real.logb_pow]
      norm_num
    have h1 : 1 + Real.logb 2 (4 / 3) = Real.logb 2 (8 / 3) := by
      have hlog2 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      rw [hlog2, ← Real.logb_mul (by norm_num) (by norm_num)]
      norm_num
    rw [h2, h1]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  nlinarith

end ConvexityAndNonConcavity

/-! ### 3. Fixed-`pd` Subproblem (30) and D2D Feasible Upper Envelope -/

section FixedPdSubproblem

/-- Feasibility predicate for the fixed-`pd` subproblem (30), omitting `pc ≤ pcMax` so that
Algorithm 1 can detect when the unconstrained optimal cellular power exceeds `pcMax`. -/
def Subproblem30Feasible (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pd pc : ℝ) : Prop :=
  prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
    (∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) ∧
    0 ≤ pc

/-- Definitional unfolding of `Subproblem30Feasible`. -/
theorem subproblem30Feasible_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pd pc : ℝ) :
    Subproblem30Feasible G prm pd pc =
      (prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) ∧
        0 ≤ pc) := by rfl

/-- Characterization of `Subproblem30Feasible`. -/
@[simp, grind =]
theorem subproblem30Feasible_iff {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} {pd pc : ℝ} :
    Subproblem30Feasible G prm pd pc ↔
      prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd ∧
        (∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) ∧
        0 ≤ pc := by rfl

/-- Convexity of the fixed-`pd` subproblem (30) feasible set in `pc`. -/
theorem convex_subproblem30FeasibleSet (G : Set (EuclideanSpace ℝ (Fin 2)))
    {prm : D2DNetworkParams} (hσ : 0 < prm.σ2) (hgdB : 0 ≤ prm.gdB) {pd : ℝ} (hpd : 0 ≤ pd) :
    Convex ℝ {pc | Subproblem30Feasible G prm pd pc} := by
  intro pc₁ h1 pc₂ h2 a b ha hb hab
  rcases h1 with ⟨hc1, hd1, hpc1⟩
  rcases h2 with ⟨hc2, hd2, hpc2⟩
  have h1l := (cellularSinr_ge_iff_linear hσ hgdB hpd).mp hc1
  have h2l := (cellularSinr_ge_iff_linear hσ hgdB hpd).mp hc2
  rw [Set.mem_ofPred_eq, show (a • pc₁ + b • pc₂ : ℝ) = a * pc₁ + b * pc₂ from rfl]
  refine ⟨(cellularSinr_ge_iff_linear hσ hgdB hpd).mpr ?_, fun g hg ↦ ?_, by nlinarith⟩
  · have hs : a * (prm.γcMin * (prm.σ2 + pd * prm.gdB)) +
        b * (prm.γcMin * (prm.σ2 + pd * prm.gdB)) = prm.γcMin * (prm.σ2 + pd * prm.gdB) := by
      rw [← add_mul, hab, one_mul]
    nlinarith
  · change prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin (a * pc₁ + b * pc₂) pd, g⟫_ℝ
    have hpd_eq : a * pd + b * pd = pd := by rw [← add_mul, hab, one_mul]
    rw [← hpd_eq, powerVec_convex_comb _ _ _ _ _ _ _ _, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    calc prm.γdMin = a * prm.γdMin + b * prm.γdMin := by rw [← add_mul, hab, one_mul]
      _ ≤ a * ⟪powerVec prm.σ2 prm.γdMin pc₁ pd, g⟫_ℝ +
          b * ⟪powerVec prm.σ2 prm.γdMin pc₂ pd, g⟫_ℝ :=
          add_le_add (mul_le_mul_of_nonneg_left (hd1 g hg) ha)
            (mul_le_mul_of_nonneg_left (hd2 g hg) hb)

/-- Concavity of `pc ↦ cellularRate B σ2 gc gdB pc pd` on `[0, ∞)` for fixed `pd ≥ 0`. -/
theorem concaveOn_cellularRate_pc {B σ2 gc gdB pd : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ2) (hgc : 0 ≤ gc)
    (hgdB : 0 ≤ gdB) (hpd : 0 ≤ pd) :
    ConcaveOn ℝ (Set.Ici 0) (fun pc ↦ cellularRate B σ2 gc gdB pc pd) := by
  refine ⟨convex_Ici 0, fun pc₁ h1 pc₂ h2 a b ha hb hab ↦ ?_⟩
  have hden : 0 < σ2 + pd * gdB := by positivity
  set c : ℝ := gc / (σ2 + pd * gdB)
  have hc0 : 0 ≤ c := div_nonneg hgc hden.le
  have hx : 0 < 1 + c * pc₁ := by nlinarith [Set.mem_Ici.mp h1]
  have hy : 0 < 1 + c * pc₂ := by nlinarith [Set.mem_Ici.mp h2]
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hlin : a • (1 + c * pc₁) + b • (1 + c * pc₂) = 1 + c * (a * pc₁ + b * pc₂) := by
    simp only [smul_eq_mul]
    calc a * (1 + c * pc₁) + b * (1 + c * pc₂) =
          (a + b) + c * (a * pc₁ + b * pc₂) := by ring
      _ = 1 + c * (a * pc₁ + b * pc₂) := by rw [hab]
  rw [hlin] at hconc
  have hrate : ∀ pc : ℝ, cellularRate B σ2 gc gdB pc pd =
      (B / Real.log 2) * Real.log (1 + c * pc) := fun pc ↦ by
    rw [cellularRate_def, cellularSinr_def, Real.logb]
    have hdiv : pc * gc / (σ2 + pd * gdB) = c * pc := by dsimp [c]; ring
    rw [hdiv]; ring
  simp only [smul_eq_mul, hrate]
  have hfac : 0 ≤ B / Real.log 2 := div_nonneg hB (Real.log_pos one_lt_two).le
  calc a * ((B / Real.log 2) * Real.log (1 + c * pc₁)) +
        b * ((B / Real.log 2) * Real.log (1 + c * pc₂))
      = (B / Real.log 2) * (a * Real.log (1 + c * pc₁) + b * Real.log (1 + c * pc₂)) := by ring
    _ ≤ (B / Real.log 2) * Real.log (1 + c * (a * pc₁ + b * pc₂)) :=
        mul_le_mul_of_nonneg_left hconc hfac

/-- Set of nonnegative cellular powers `pc` satisfying the robust D2D constraint at fixed `pd`. -/
def d2dPcSet (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) (pd : ℝ) : Set ℝ :=
  {pc | 0 ≤ pc ∧ ∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ}

/-- Definitional unfolding of `d2dPcSet`. -/
theorem d2dPcSet_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) (pd : ℝ) :
    d2dPcSet G prm pd =
      {pc | 0 ≤ pc ∧ ∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ} := by rfl

/-- Membership characterization for `d2dPcSet`. -/
@[simp, grind =]
theorem mem_d2dPcSet_iff {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    {pd pc : ℝ} :
    pc ∈ d2dPcSet G prm pd ↔
      0 ≤ pc ∧ ∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ := by rfl

/-- Maximum D2D-feasible cellular power `d2dMaxPc G prm pd = sSup (d2dPcSet G prm pd)`. -/
noncomputable def d2dMaxPc (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pd : ℝ) : ℝ :=
  sSup (d2dPcSet G prm pd)

/-- Definitional unfolding of `d2dMaxPc`. -/
theorem d2dMaxPc_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) (pd : ℝ) :
    d2dMaxPc G prm pd = sSup (d2dPcSet G prm pd) := by rfl

/-- When `d2dPcSet G prm pd` is empty, `d2dMaxPc G prm pd = 0`. -/
theorem d2dMaxPc_eq_zero_of_empty {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    {pd : ℝ} (hempty : d2dPcSet G prm pd = ∅) : d2dMaxPc G prm pd = 0 := by
  rw [d2dMaxPc_def, hempty, Real.sSup_empty]

/-- Subproblem (30) optimal cellular power `sSup {pc | Subproblem30Feasible G prm pd pc}`. -/
noncomputable def subproblemMaxPc (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pd : ℝ) : ℝ :=
  sSup {pc | Subproblem30Feasible G prm pd pc}

/-- Definitional unfolding of `subproblemMaxPc`. -/
theorem subproblemMaxPc_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pd : ℝ) :
    subproblemMaxPc G prm pd = sSup {pc | Subproblem30Feasible G prm pd pc} := by rfl

/-- When `Subproblem30Feasible G prm pd` is empty, `subproblemMaxPc G prm pd = 0`. -/
theorem subproblemMaxPc_eq_zero_of_empty {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} {pd : ℝ} (hempty : {pc | Subproblem30Feasible G prm pd pc} = ∅) :
    subproblemMaxPc G prm pd = 0 := by
  rw [subproblemMaxPc_def, hempty, Real.sSup_empty]

/-- Closedness of `d2dPcSet G prm pd` for any `G`. -/
theorem isClosed_d2dPcSet (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (pd : ℝ) : IsClosed (d2dPcSet G prm pd) := by
  have heq : d2dPcSet G prm pd =
      Set.Ici 0 ∩ ⋂ g ∈ G, {pc : ℝ | prm.γdMin ≤ (pd * g 0 - pc * prm.γdMin * g 1) / prm.σ2} := by
    ext pc; simp only [mem_d2dPcSet_iff, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter,
      Set.mem_ofPred_eq, inner_powerVec_eq]
  rw [heq]
  refine isClosed_Ici.inter (isClosed_biInter fun g _ ↦ isClosed_le continuous_const ?_)
  exact ((continuous_const.sub
    ((continuous_id.mul continuous_const).mul continuous_const)).div_const _)

/-- Boundedness above of `d2dPcSet G prm pd` whenever `0 < prm.σ2`, `0 < prm.γdMin`, and some
`g₀ ∈ G` has positive interference gain `0 < g₀ 1`. -/
theorem bddAbove_d2dPcSet_of_exists_pos {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hσ : 0 < prm.σ2) (hγd : 0 < prm.γdMin)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) (pd : ℝ) :
    BddAbove (d2dPcSet G prm pd) := by
  obtain ⟨g₀, hg₀, hg₀_pos⟩ := hg_pos
  refine ⟨(pd * g₀ 0 - prm.γdMin * prm.σ2) / (prm.γdMin * g₀ 1), fun pc hpc ↦ ?_⟩
  have h := hpc.2 g₀ hg₀
  rw [inner_powerVec_eq, le_div_iff₀ hσ] at h
  rw [le_div_iff₀ (mul_pos hγd hg₀_pos)]
  linarith

/-- Nonnegativity of `d2dMaxPc G prm pd` when `BddAbove (d2dPcSet G prm pd)`. -/
theorem d2dMaxPc_nonneg {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    {pd : ℝ} (hbdd : BddAbove (d2dPcSet G prm pd)) :
    0 ≤ d2dMaxPc G prm pd := by
  by_cases hne : (d2dPcSet G prm pd).Nonempty
  · obtain ⟨pc, hpc⟩ := hne
    exact hpc.1.trans (le_csSup hbdd hpc)
  · rw [d2dMaxPc_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)]

/-- Downward closure of `d2dPcSet G prm pd` on `[0, ∞)` when `0 < prm.σ2`, `0 ≤ prm.γdMin`, and
`∀ g ∈ G, 0 ≤ g 1`. -/
theorem mem_d2dPcSet_of_le {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hσ : 0 < prm.σ2) (hγd : 0 ≤ prm.γdMin) (hg1 : ∀ g ∈ G, 0 ≤ g 1) {pd pc₁ pc₂ : ℝ}
    (hpc₁ : 0 ≤ pc₁) (hle : pc₁ ≤ pc₂) (h2 : pc₂ ∈ d2dPcSet G prm pd) :
    pc₁ ∈ d2dPcSet G prm pd := by
  refine ⟨hpc₁, fun g hg ↦ ?_⟩
  have h := h2.2 g hg
  rw [inner_powerVec_eq] at h ⊢
  have hmul : pc₁ * prm.γdMin * g 1 ≤ pc₂ * prm.γdMin * g 1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hγd) (hg1 g hg)
  exact h.trans (div_le_div_of_nonneg_right (by linarith) hσ.le)

/-- `d2dMaxPc G prm pd` belongs to `d2dPcSet G prm pd` whenever `d2dPcSet` is nonempty and bounded
above. -/
theorem d2dMaxPc_mem {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    {pd : ℝ} (hne : (d2dPcSet G prm pd).Nonempty) (hbdd : BddAbove (d2dPcSet G prm pd)) :
    d2dMaxPc G prm pd ∈ d2dPcSet G prm pd :=
  (isClosed_d2dPcSet G prm pd).csSup_mem hne hbdd

/-- `d2dMaxPc G prm` is globally monotone in `pd` when `0 < prm.σ2`, `0 < prm.γdMin`,
`∀ g ∈ G, 0 ≤ g 0`, and `∃ g₀ ∈ G, 0 < g₀ 1`. -/
theorem monotone_d2dMaxPc {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hσ : 0 < prm.σ2) (hγd : 0 < prm.γdMin) (hg0 : ∀ g ∈ G, 0 ≤ g 0)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) :
    Monotone (d2dMaxPc G prm) := by
  intro pd₁ pd₂ hpd
  by_cases hne1 : (d2dPcSet G prm pd₁).Nonempty
  · have hsub : d2dPcSet G prm pd₁ ⊆ d2dPcSet G prm pd₂ := fun pc hpc ↦ ⟨hpc.1, fun g hg ↦ by
      have h := hpc.2 g hg
      rw [inner_powerVec_eq] at h ⊢
      exact h.trans (div_le_div_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hpd (hg0 g hg)) _) hσ.le)⟩
    exact csSup_le_csSup (bddAbove_d2dPcSet_of_exists_pos hσ hγd hg_pos pd₂) hne1 hsub
  · have h1 : d2dMaxPc G prm pd₁ = 0 :=
      d2dMaxPc_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne1)
    rw [h1]
    exact d2dMaxPc_nonneg (bddAbove_d2dPcSet_of_exists_pos hσ hγd hg_pos pd₂)

/-- Cone scaling of `d2dMaxPc`: for `0 < pd` and `1 ≤ α`,
`α * d2dMaxPc G prm pd ≤ d2dMaxPc G prm (α * pd)`. -/
theorem mul_d2dMaxPc_le {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hσ : 0 < prm.σ2) (hγd : 0 < prm.γdMin) (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    {pd α : ℝ} (hα : 1 ≤ α) :
    α * d2dMaxPc G prm pd ≤ d2dMaxPc G prm (α * pd) := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  by_cases hne : (d2dPcSet G prm pd).Nonempty
  · have hbdd1 := bddAbove_d2dPcSet_of_exists_pos hσ hγd hg_pos pd
    have hbdd2 := bddAbove_d2dPcSet_of_exists_pos hσ hγd hg_pos (α * pd)
    have hmax := d2dMaxPc_mem hne hbdd1
    have hmem2 : α * d2dMaxPc G prm pd ∈ d2dPcSet G prm (α * pd) := by
      refine ⟨mul_nonneg hα0 hmax.1, fun g hg ↦ ?_⟩
      rw [powerVec_smul, real_inner_smul_left]
      calc prm.γdMin = 1 * prm.γdMin := (one_mul _).symm
        _ ≤ α * prm.γdMin := mul_le_mul_of_nonneg_right hα hγd.le
        _ ≤ α * ⟪powerVec prm.σ2 prm.γdMin (d2dMaxPc G prm pd) pd, g⟫_ℝ :=
            mul_le_mul_of_nonneg_left (hmax.2 g hg) hα0
    exact le_csSup hbdd2 hmem2
  · have h0 : d2dMaxPc G prm pd = 0 :=
      d2dMaxPc_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)
    rw [h0, mul_zero]
    exact d2dMaxPc_nonneg (bddAbove_d2dPcSet_of_exists_pos hσ hγd hg_pos (α * pd))

/-- Subproblem (30) optimality characterization: when feasible at `pd`, `subproblemMaxPc` equals
`d2dMaxPc`, attains the maximum of `cellularRate` over `Subproblem30Feasible`, and is the unique
maximizer. -/
theorem subproblemMaxPc_eq_d2dMaxPc_and_isMaxOn {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) {pd : ℝ} (hpd : 0 ≤ pd)
    (hne30 : {pc | Subproblem30Feasible G prm pd pc}.Nonempty) :
    subproblemMaxPc G prm pd = d2dMaxPc G prm pd ∧
      Subproblem30Feasible G prm pd (d2dMaxPc G prm pd) ∧
      IsMaxOn (fun pc ↦ cellularRate prm.B prm.σ2 prm.gc prm.gdB pc pd)
        {pc | Subproblem30Feasible G prm pd pc} (d2dMaxPc G prm pd) ∧
      (∀ pc', Subproblem30Feasible G prm pd pc' →
        cellularRate prm.B prm.σ2 prm.gc prm.gdB pc' pd =
          cellularRate prm.B prm.σ2 prm.gc prm.gdB (d2dMaxPc G prm pd) pd →
        pc' = d2dMaxPc G prm pd) := by
  have hbdd_d := bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos hg_pos pd
  have hsub_d : {pc | Subproblem30Feasible G prm pd pc} ⊆ d2dPcSet G prm pd :=
    fun _ hpc ↦ ⟨hpc.2.2, hpc.2.1⟩
  have hbdd30 : BddAbove {pc | Subproblem30Feasible G prm pd pc} := hbdd_d.mono hsub_d
  have ⟨pc₀, hpc₀⟩ := hne30
  have hne_d : (d2dPcSet G prm pd).Nonempty := ⟨pc₀, hsub_d hpc₀⟩
  have hmem_d : d2dMaxPc G prm pd ∈ d2dPcSet G prm pd := d2dMaxPc_mem hne_d hbdd_d
  have hle_max : pc₀ ≤ d2dMaxPc G prm pd := le_csSup hbdd_d (hsub_d hpc₀)
  have hc_max : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB (d2dMaxPc G prm pd) pd := by
    rcases hle_max.eq_or_lt with heq | hlt
    · rw [← heq]; exact hpc₀.1
    · exact hpc₀.1.trans (cellularSinr_strictMono_pc hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
        hpd hlt).le
  have hfeas_d : Subproblem30Feasible G prm pd (d2dMaxPc G prm pd) :=
    ⟨hc_max, hmem_d.2, hmem_d.1⟩
  have heq : subproblemMaxPc G prm pd = d2dMaxPc G prm pd :=
    le_antisymm (csSup_le hne30 fun pc hpc ↦ le_csSup hbdd_d (hsub_d hpc))
      (le_csSup hbdd30 hfeas_d)
  refine ⟨heq, hfeas_d, fun pc' hpc' ↦ ?_, fun pc' hpc' hrate ↦ ?_⟩
  · have hle : pc' ≤ d2dMaxPc G prm pd := le_csSup hbdd_d (hsub_d hpc')
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (cellularRate_strictMono_pc hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
        hpd hpc'.2.2 hlt).le
  · have hle : pc' ≤ d2dMaxPc G prm pd := le_csSup hbdd_d (hsub_d hpc')
    rcases hle.eq_or_lt with heq' | hlt
    · exact heq'
    · exfalso
      have hlt_r := cellularRate_strictMono_pc hprm.B_pos hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg
        hpd hpc'.2.2 hlt
      linarith

end FixedPdSubproblem

end Papers.arxiv_2105_08324

end
