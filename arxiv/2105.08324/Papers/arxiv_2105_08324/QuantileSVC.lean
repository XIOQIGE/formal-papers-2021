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
public import Papers.arxiv_2105_08324.SoftSVC
public import Papers.arxiv_2105_08324.KernelRobust

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantile-SVC Uncertainty Model and Robust Counterpart

This module formalizes the Quantile-SVC baseline in Section V-A (Equations (52)--(57)) of Wu,
Liu, Yang, and Quek, *"Learning-Based Robust Resource allocation for D2D Underlaying Cellular
Network"* (arXiv:2105.08324v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08324.IsHardSVCPrimalFeasible`,
  `Papers.arxiv_2105_08324.IsHardSVCDualFeasible`, `Papers.arxiv_2105_08324.IsHardSVCKKT`,
  `Papers.arxiv_2105_08324.exists_hard_svc_kkt`: hard-margin SVC primal/dual/KKT system and
  existence (Equations (52)--(54)).
* `Papers.arxiv_2105_08324.quantileSvcScore`, `Papers.arxiv_2105_08324.quantileSvcRadius`,
  `Papers.arxiv_2105_08324.quantileSvcRadius_anti_eps`,
  `Papers.arxiv_2105_08324.quantileSvcRadius_empirical_coverage_ge`: quantile-calibrated
  squared-distance score, antitonicity in `ε`, and empirical `(1 - ε)`-coverage (Equations
  (55)--(56)).
* `Papers.arxiv_2105_08324.hardSvc_dual_eps_invariant`,
  `Papers.arxiv_2105_08324.quantileSvc_uncertaintySet_eq_wgikPolytopeSet_of_kernel`,
  `Papers.arxiv_2105_08324.quantileSvc_wgikPolytopeRadius_mono_of_eps`,
  `Papers.arxiv_2105_08324.quantileSvc_robust_duality_iff`: outage-tolerance invariance of the
  hard-margin dual variables/support set and strong LP duality for the Quantile-SVC polytope
  counterpart (Equation (57)).
* `Papers.arxiv_2105_08324.exists_hard_svc_kkt_boundary_zero_multiplier`,
  `Papers.arxiv_2105_08324.exists_quantileSvc_unsquared_coverage_failure`: counterexamples to
  the reverse boundary KKT arrow and the literal unsquared quantile score in Equations (55)--(56).

## Formalization Notes

* Equations (54)--(56): the boundary KKT converse `‖φ(ξᵢ) - ρ‖² = R² → λᵢ > 0` can fail
  (`exists_hard_svc_kkt_boundary_zero_multiplier`); Equation (55) defines `t_svc` without squaring
  and Equation (56) omits `‖ · ‖²` around `φ(g) - ρ`, which breaks empirical coverage when distances
  exceed `1` (`exists_quantileSvc_unsquared_coverage_failure`).
-/

public section

namespace Papers.arxiv_2105_08324

open Matrix Set Finset
open scoped InnerProductSpace

section QuantileSVC

/-- Hard-margin Quantile-SVC dual feasibility predicate: `0 ≤ lam i` and `∑ i, lam i = 1`. -/
def IsHardSVCDualFeasible {N : ℕ} (lam : Fin N → ℝ) : Prop :=
  Optimization.IsHardSVDDDualFeasible lam

/-- Definitional unfolding of `IsHardSVCDualFeasible`. -/
theorem isHardSVCDualFeasible_def {N : ℕ} (lam : Fin N → ℝ) :
    IsHardSVCDualFeasible lam = Optimization.IsHardSVDDDualFeasible lam := by rfl

/-- Characterization of `IsHardSVCDualFeasible`. -/
@[simp, grind =]
theorem isHardSVCDualFeasible_iff {N : ℕ} {lam : Fin N → ℝ} :
    IsHardSVCDualFeasible lam ↔ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 := by
  rw [isHardSVCDualFeasible_def, Optimization.isHardSVDDDualFeasible_iff]

section QuantileNormed

variable {H : Type*} [NormedAddCommGroup H]

/-- Hard-margin Quantile-SVC primal feasibility: `‖φ (ξ i) - ρ‖ ^ 2 ≤ R2` for all `i`. -/
def IsHardSVCPrimalFeasible {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) : Prop :=
  Optimization.IsHardSVDDPrimalFeasible φ ξ R2 ρ

/-- Definitional unfolding of `IsHardSVCPrimalFeasible`. -/
theorem isHardSVCPrimalFeasible_def {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) :
    IsHardSVCPrimalFeasible φ ξ R2 ρ = Optimization.IsHardSVDDPrimalFeasible φ ξ R2 ρ := by rfl

/-- Characterization of `IsHardSVCPrimalFeasible`. -/
@[simp, grind =]
theorem isHardSVCPrimalFeasible_iff {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {R2 : ℝ} {ρ : H} :
    IsHardSVCPrimalFeasible φ ξ R2 ρ ↔ ∀ i, ‖φ (ξ i) - ρ‖ ^ 2 ≤ R2 := by
  rw [isHardSVCPrimalFeasible_def, Optimization.isHardSVDDPrimalFeasible_iff]

/-- Repaired Quantile-SVC squared distance score `‖φ g - ρ‖ ^ 2`. -/
def quantileSvcScore (φ : EuclideanSpace ℝ (Fin 2) → H) (ρ : H)
    (g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖φ g - ρ‖ ^ 2

/-- Definitional unfolding of `quantileSvcScore`. -/
theorem quantileSvcScore_def (φ : EuclideanSpace ℝ (Fin 2) → H) (ρ : H)
    (g : EuclideanSpace ℝ (Fin 2)) :
    quantileSvcScore φ ρ g = ‖φ g - ρ‖ ^ 2 := by rfl

/-- Evaluation of `quantileSvcScore`. -/
@[simp, grind =]
theorem quantileSvcScore_apply (φ : EuclideanSpace ℝ (Fin 2) → H) (ρ : H)
    (g : EuclideanSpace ℝ (Fin 2)) :
    quantileSvcScore φ ρ g = ‖φ g - ρ‖ ^ 2 := by rfl

/-- Nonnegativity of `quantileSvcScore`. -/
theorem quantileSvcScore_nonneg (φ : EuclideanSpace ℝ (Fin 2) → H) (ρ : H)
    (g : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ quantileSvcScore φ ρ g :=
  sq_nonneg _

/-- Calibrated `(1 - ε)`-quantile squared radius for Quantile-SVC. -/
noncomputable def quantileSvcRadius {N : ℕ} (hN : 0 < N) (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ρ : H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : ℝ :=
  empiricalQuantileRadius hN (quantileSvcScore φ ρ) ξ ε

/-- Definitional unfolding of `quantileSvcRadius`. -/
theorem quantileSvcRadius_def {N : ℕ} (hN : 0 < N) (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ρ : H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    quantileSvcRadius hN φ ρ ξ ε =
      empiricalQuantileRadius hN (quantileSvcScore φ ρ) ξ ε := by rfl

/-- Nonnegativity of `quantileSvcRadius`. -/
theorem quantileSvcRadius_nonneg {N : ℕ} (hN : 0 < N) (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ρ : H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    0 ≤ quantileSvcRadius hN φ ρ ξ ε :=
  empiricalQuantileRadius_nonneg hN (quantileSvcScore_nonneg φ ρ) ξ ε

/-- Antitonicity of `quantileSvcRadius` in the outage tolerance `ε`. -/
theorem quantileSvcRadius_anti_eps {N : ℕ} (hN : 0 < N) (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ρ : H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    quantileSvcRadius hN φ ρ ξ ε₂ ≤ quantileSvcRadius hN φ ρ ξ ε₁ :=
  empiricalQuantileRadius_anti_eps hN (quantileSvcScore φ ρ) ξ hε

/-- There exists a sample index `l_ε : Fin N` attaining `quantileSvcRadius`. -/
theorem exists_index_eq_quantileSvcRadius {N : ℕ} (hN : 0 < N)
    (φ : EuclideanSpace ℝ (Fin 2) → H) (ρ : H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) :
    ∃ lε : Fin N, quantileSvcScore φ ρ (ξ lε) = quantileSvcRadius hN φ ρ ξ ε :=
  empiricalQuantileRadius_mem_range hN (quantileSvcScore φ ρ) ξ ε

/-- Empirical `(1 - ε)` coverage of `svcUncertaintySet φ (quantileSvcRadius hN φ ρ ξ ε) ρ`. -/
theorem quantileSvcRadius_empirical_coverage_ge {N : ℕ} (hN : 0 < N)
    (φ : EuclideanSpace ℝ (Fin 2) → H) (ρ : H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤
      ((Finset.univ.filter fun i ↦
        ‖φ (ξ i) - ρ‖ ^ 2 ≤ quantileSvcRadius hN φ ρ ξ ε).card : ℝ) / (N : ℝ) := by
  have heq :
      (Finset.univ.filter fun i ↦
          ‖φ (ξ i) - ρ‖ ^ 2 ≤ quantileSvcRadius hN φ ρ ξ ε) =
        Finset.univ.filter fun i ↦
          quantileSvcScore φ ρ (ξ i) ≤ empiricalQuantileRadius hN (quantileSvcScore φ ρ) ξ ε := by
    ext i
    simp [quantileSvcScore_apply, quantileSvcRadius_def]
  rw [heq]
  exact empiricalQuantile_rate_ge hN (quantileSvcScore φ ρ) ξ hε

end QuantileNormed

section QuantileKKT

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Hard-margin Quantile-SVC KKT conditions. -/
def IsHardSVCKKT {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) (lam : Fin N → ℝ) : Prop :=
  Optimization.IsHardSVDDKKT φ ξ R2 ρ lam

/-- Definitional unfolding of `IsHardSVCKKT`. -/
theorem isHardSVCKKT_def {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) (lam : Fin N → ℝ) :
    IsHardSVCKKT φ ξ R2 ρ lam = Optimization.IsHardSVDDKKT φ ξ R2 ρ lam := by rfl

/-- Characterization of `IsHardSVCKKT`. -/
@[simp, grind =]
theorem isHardSVCKKT_iff {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {R2 : ℝ} {ρ : H} {lam : Fin N → ℝ} :
    IsHardSVCKKT φ ξ R2 ρ lam ↔
      IsHardSVCPrimalFeasible φ ξ R2 ρ ∧
        IsHardSVCDualFeasible lam ∧
        ρ = Optimization.svddDualCenter φ ξ lam ∧
        ∀ i, lam i * (R2 - ‖φ (ξ i) - ρ‖ ^ 2) = 0 := by
  rw [isHardSVCKKT_def, Optimization.isHardSVDDKKT_iff, isHardSVCPrimalFeasible_def,
    isHardSVCDualFeasible_def]

/-- At hard-margin KKT, strict interior points satisfy `lam i = 0`. -/
theorem IsHardSVCKKT.interior_eq_zero {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {R2 : ℝ} {ρ : H} {lam : Fin N → ℝ}
    (hkkt : IsHardSVCKKT φ ξ R2 ρ lam) {i : Fin N} (hlt : ‖φ (ξ i) - ρ‖ ^ 2 < R2) :
    lam i = 0 :=
  (mul_eq_zero.mp ((isHardSVCKKT_iff.mp hkkt).2.2.2 i)).resolve_right (sub_ne_zero.mpr hlt.ne')

/-- At hard-margin KKT, every support vector `i ∈ svcSupportSet lam` lies on
`‖φ (ξ i) - ρ‖ ^ 2 = R2`. -/
theorem IsHardSVCKKT.support_sq_norm_eq {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {R2 : ℝ} {ρ : H} {lam : Fin N → ℝ}
    (hkkt : IsHardSVCKKT φ ξ R2 ρ lam) {i : Fin N} (hi : i ∈ svcSupportSet lam) :
    ‖φ (ξ i) - ρ‖ ^ 2 = R2 := by
  have hdiff := (mul_eq_zero.mp ((isHardSVCKKT_iff.mp hkkt).2.2.2 i)).resolve_left
    (mem_svcSupportSet_iff.mp hi).ne'
  linarith

/-- At hard-margin KKT, the dual center `ρ` is supported on `svcSupportSet lam`. -/
theorem IsHardSVCKKT.center_eq_sum_supportSet {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {R2 : ℝ} {ρ : H} {lam : Fin N → ℝ}
    (hkkt : IsHardSVCKKT φ ξ R2 ρ lam) :
    ρ = ∑ i ∈ svcSupportSet lam, lam i • φ (ξ i) := by
  have hd : (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 :=
    isHardSVCDualFeasible_iff.mp (isHardSVCKKT_iff.mp hkkt).2.1
  rw [(isHardSVCKKT_iff.mp hkkt).2.2.1, Optimization.svddDualCenter_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  rw [mem_svcSupportSet_iff] at hi
  rw [le_antisymm (not_lt.mp hi) (hd.1 i), zero_smul]

end QuantileKKT

section QuantileInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence of a hard-margin Quantile-SVC KKT tuple whenever `0 < N`. -/
theorem exists_hard_svc_kkt {N : ℕ} (hN : 0 < N) (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ∃ (R2 : ℝ) (ρ : H) (lam : Fin N → ℝ), IsHardSVCKKT φ ξ R2 ρ lam := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact Optimization.exists_isHardSVDDKKT_of_nonempty φ ξ

/-- Outage-tolerance invariance of the hard-margin Quantile-SVC dual optimizer `(ρ, lam)` and
support set `svcSupportSet lam`: a single `ε`-independent KKT tuple simultaneously minimizes
`svcDualMinObj K` and supplies calibrated `(1 - ε)`-coverage with antitonic radii across all
tolerances `ε₁, ε₂ ≥ 0`. -/
theorem hardSvc_dual_eps_invariant {N : ℕ} (hN : 0 < N)
    (φ : EuclideanSpace ℝ (Fin 2) → H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : ∀ i j, K i j = ⟪φ (ξ i), φ (ξ j)⟫_ℝ) :
    ∃ (R2 : ℝ) (ρ : H) (lam : Fin N → ℝ),
      IsHardSVCKKT φ ξ R2 ρ lam ∧
      IsMinOn (svcDualMinObj K) {mu | IsHardSVCDualFeasible mu} lam ∧
      ∀ (ε₁ ε₂ : ℝ), 0 ≤ ε₁ → 0 ≤ ε₂ →
        (1 - ε₁ ≤ ((Finset.univ.filter fun i ↦
          ‖φ (ξ i) - ρ‖ ^ 2 ≤ quantileSvcRadius hN φ ρ ξ ε₁).card : ℝ) / N) ∧
        (1 - ε₂ ≤ ((Finset.univ.filter fun i ↦
          ‖φ (ξ i) - ρ‖ ^ 2 ≤ quantileSvcRadius hN φ ρ ξ ε₂).card : ℝ) / N) ∧
        (ε₁ ≤ ε₂ → quantileSvcRadius hN φ ρ ξ ε₂ ≤ quantileSvcRadius hN φ ρ ξ ε₁) := by
  obtain ⟨R2, ρ, lam, hkkt⟩ := exists_hard_svc_kkt hN φ ξ
  have hkkt' : Optimization.IsHardSVDDKKT φ ξ R2 ρ lam := isHardSVCKKT_def φ ξ R2 ρ lam ▸ hkkt
  have hmax := hkkt'.isMaxOn_svddDualObj hK
  refine ⟨R2, ρ, lam, hkkt, fun mu hmu ↦ ?_, fun ε₁ ε₂ hε₁ hε₂ ↦
    ⟨quantileSvcRadius_empirical_coverage_ge hN φ ρ ξ hε₁,
      quantileSvcRadius_empirical_coverage_ge hN φ ρ ξ hε₂,
      fun hle ↦ quantileSvcRadius_anti_eps hN φ ρ ξ hle⟩⟩
  have hle : Optimization.svddDualObj K mu ≤ Optimization.svddDualObj K lam :=
    hmax (Optimization.mem_hardSVDDDualFeasibleSet_iff.mpr
      ((isHardSVCDualFeasible_def mu) ▸ hmu))
  change svcDualMinObj K lam ≤ svcDualMinObj K mu
  rw [svcDualMinObj_eq_neg_svddDualObj, svcDualMinObj_eq_neg_svddDualObj]; linarith

private lemma svddDualCenter_eq_sum_supportSet {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) {ρ : H} {lam : Fin N → ℝ}
    (hρ : ρ = Optimization.svddDualCenter φ ξ lam) (hlam_nn : ∀ i, 0 ≤ lam i) :
    ρ = ∑ i ∈ svcSupportSet lam, lam i • φ (ξ i) := by
  rw [hρ, Optimization.svddDualCenter_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  rw [mem_svcSupportSet_iff] at hi
  rw [le_antisymm (not_lt.mp hi) (hlam_nn i), zero_smul]

/-- Under a WGIK feature realization of `ρ = svddDualCenter φ ξ lam`, the calibrated Quantile-SVC
sphere `svcUncertaintySet φ R2_q ρ` coincides with
`wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε)` at any sample index `lε` attaining
`R2_q`. -/
theorem quantileSvc_uncertaintySet_eq_wgikPolytopeSet_of_kernel {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {ρ : H} {lam : Fin N → ℝ} (hρ : ρ = Optimization.svddDualCenter φ ξ lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} (hg_diag : ‖φ g‖ ^ 2 = d2dWgikKernel Ξ Q g g)
    (hg_cross : ∀ i : Fin N, ⟪φ g, φ (ξ i)⟫_ℝ = d2dWgikKernel Ξ Q g (ξ i))
    (hξ_inner : ∀ i j : Fin N, ⟪φ (ξ i), φ (ξ j)⟫_ℝ = d2dWgikKernel Ξ Q (ξ i) (ξ j))
    {lε : Fin N} {R2_q : ℝ} (hR2 : R2_q = quantileSvcScore φ ρ (ξ lε)) :
    g ∈ svcUncertaintySet φ R2_q ρ ↔
      g ∈ wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε) := by
  have hρ_supp := svddDualCenter_eq_sum_supportSet φ ξ hρ hlam_nn
  have hgu := sq_norm_sub_dualCenter_eq_wgik hρ_supp hg_diag hg_cross
  have hlu := sq_norm_sub_dualCenter_eq_wgik hρ_supp
    ((real_inner_self_eq_norm_sq (φ (ξ lε))).symm.trans (hξ_inner lε lε)) (fun i ↦ hξ_inner lε i)
  rw [mem_svcUncertaintySet_iff, hR2, quantileSvcScore_apply, hgu, hlu,
    ← d2dWgikSet_eq_wgikPolytopeSet Ξ Q ξ lam lε, mem_d2dWgikSet_iff]
  constructor <;> intro h <;> linarith

/-- Monotonicity of the Quantile-SVC polytope radius in `ε`: larger `ε` shrinks
`wgikPolytopeRadius Q ξ lam lε` without changing `lam` or `svcSupportSet lam`. -/
theorem quantileSvc_wgikPolytopeRadius_mono_of_eps {N : ℕ} (hN : 0 < N)
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {ρ : H} {lam : Fin N → ℝ} (hρ : ρ = Optimization.svddDualCenter φ ξ lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hξ_inner : ∀ i j : Fin N, ⟪φ (ξ i), φ (ξ j)⟫_ℝ = d2dWgikKernel Ξ Q (ξ i) (ξ j))
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {l₁ l₂ : Fin N}
    (hl₁ : quantileSvcScore φ ρ (ξ l₁) = quantileSvcRadius hN φ ρ ξ ε₁)
    (hl₂ : quantileSvcScore φ ρ (ξ l₂) = quantileSvcRadius hN φ ρ ξ ε₂) :
    wgikPolytopeRadius Q ξ lam l₂ ≤ wgikPolytopeRadius Q ξ lam l₁ := by
  have hle : quantileSvcScore φ ρ (ξ l₂) ≤ quantileSvcScore φ ρ (ξ l₁) := by
    rw [hl₁, hl₂]; exact quantileSvcRadius_anti_eps hN φ ρ ξ hε
  have hρ_supp := svddDualCenter_eq_sum_supportSet φ ξ hρ hlam_nn
  have hsc : ∀ l, quantileSvcScore φ ρ (ξ l) =
      ∑ k : Fin 2, Ξ k - 2 * ∑ i ∈ svcSupportSet lam, lam i * d2dWgikKernel Ξ Q (ξ l) (ξ i) +
        ‖ρ‖ ^ 2 := fun l ↦
    (quantileSvcScore_apply φ ρ (ξ l)).trans (sq_norm_sub_dualCenter_eq_wgik hρ_supp
      ((real_inner_self_eq_norm_sq (φ (ξ l))).symm.trans (hξ_inner l l)) (fun i ↦ hξ_inner l i))
  have h1 := hsc l₁; have h2 := hsc l₂
  have hs1 := sum_mul_d2dWgikKernel_eq Ξ Q ξ lam (ξ l₁)
  have hs2 := sum_mul_d2dWgikKernel_eq Ξ Q ξ lam (ξ l₂)
  rw [wgikPolytopeRadius_apply, wgikPolytopeRadius_apply]; linarith

end QuantileInner

/-- Strong LP duality equivalence for the Quantile-SVC robust counterpart (Equation (57)). -/
theorem quantileSvc_robust_duality_iff {N : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : Fin N → ℝ} (lε : Fin N)
    (p : EuclideanSpace ℝ (Fin 2)) (γdMin : ℝ) :
    (∀ g ∈ wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε), γdMin ≤ ⟪p, g⟫_ℝ) ↔
      ∃ κ φ ω, WGIKRobustDualConstraint Q ξ lam (wgikPolytopeRadius Q ξ lam lε) p γdMin κ φ ω :=
  forall_mem_wgikPolytopeSet_iff_exists_dual ⟨ξ lε, mem_wgikPolytopeSet_self Q ξ lam lε⟩ p γdMin

/-- Counterexample refuting the reverse boundary arrow for hard-margin SVC: at KKT, a boundary
point can still have `lam i = 0`. -/
theorem exists_hard_svc_kkt_boundary_zero_multiplier :
    ∃ (ξ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ)
      (ρ : EuclideanSpace ℝ (Fin 2)) (lam : Fin 3 → ℝ),
      Function.Injective ξ ∧ 0 < R2 ∧ IsHardSVCKKT id ξ R2 ρ lam ∧
      ‖id (ξ 2) - ρ‖ ^ 2 = R2 ∧ lam 2 = 0 := by
  let ξ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[-1, 0], !₂[1, 0], !₂[0, 1]]
  let R2 : ℝ := 1
  let ρ : EuclideanSpace ℝ (Fin 2) := 0
  let lam : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  have hinj : Function.Injective ξ := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [ξ] at h0
  have hnorm : ∀ i : Fin 3, ‖id (ξ i) - ρ‖ ^ 2 = 1 := fun i ↦ by
    rw [id_eq, sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [ξ]
  have hρ : ρ = Optimization.svddDualCenter id ξ lam := by
    rw [Optimization.svddDualCenter_apply, Fin.sum_univ_three]
    ext k; fin_cases k <;> simp [ρ, ξ, lam]
  have hkkt : IsHardSVCKKT id ξ R2 ρ lam := by
    rw [isHardSVCKKT_iff, isHardSVCPrimalFeasible_iff, isHardSVCDualFeasible_iff]
    refine ⟨fun i ↦ (hnorm i).le, ⟨fun i ↦ ?_, ?_⟩, hρ, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [lam]
    · rw [Fin.sum_univ_three]; norm_num [lam]
    · rw [hnorm i]; ring
  exact ⟨ξ, R2, ρ, lam, hinj, by norm_num [R2], hkkt, hnorm 2, by simp [lam]⟩

/-- Counterexample refuting the literal unsquared quantile score in Equation (55): setting
`R2 = ‖φ (ξ l_ε) - ρ‖` instead of `‖φ (ξ l_ε) - ρ‖ ^ 2` leaves zero empirical coverage when sample
distances exceed `1`, even at a valid hard-margin KKT tuple. -/
theorem exists_quantileSvc_unsquared_coverage_failure :
    ∃ (ξ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (R2_hard ε : ℝ)
      (ρ : EuclideanSpace ℝ (Fin 2)) (lam : Fin 2 → ℝ),
      Function.Injective ξ ∧ 0 < ε ∧ ε < 1 ∧ IsHardSVCKKT id ξ R2_hard ρ lam ∧
      let R2_lit := empiricalQuantileRadius (by decide : 0 < 2) (fun g ↦ ‖id g - ρ‖) ξ ε
      ((Finset.univ.filter fun i ↦ ‖id (ξ i) - ρ‖ ^ 2 ≤ R2_lit).card : ℝ) / 2 < 1 - ε := by
  let ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[-2, 0], !₂[2, 0]]
  let ρ : EuclideanSpace ℝ (Fin 2) := 0
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ε : ℝ := 1 / 4
  have hinj : Function.Injective ξ := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [ξ] at h0
  have hnorm_sq : ∀ i : Fin 2, ‖id (ξ i) - ρ‖ ^ 2 = 4 := fun i ↦ by
    rw [id_eq, sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> (simp [ξ]; norm_num)
  have hnorm : ∀ i : Fin 2, ‖id (ξ i) - ρ‖ = 2 := fun i ↦ by
    have hsq := hnorm_sq i; nlinarith [norm_nonneg (id (ξ i) - ρ)]
  have hρ : ρ = Optimization.svddDualCenter id ξ lam := by
    rw [Optimization.svddDualCenter_apply, Fin.sum_univ_two]
    ext k; fin_cases k <;> simp [ρ, ξ, lam]
  have hkkt : IsHardSVCKKT id ξ 4 ρ lam := by
    rw [isHardSVCKKT_iff, isHardSVCPrimalFeasible_iff, isHardSVCDualFeasible_iff]
    refine ⟨fun i ↦ (hnorm_sq i).le, ⟨fun i ↦ ?_, ?_⟩, hρ, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [lam]
    · rw [Fin.sum_univ_two]; norm_num [lam]
    · rw [hnorm_sq i]; ring
  refine ⟨ξ, 4, ε, ρ, lam, hinj, by norm_num [ε], by norm_num [ε], hkkt, ?_⟩
  obtain ⟨i₀, hi₀⟩ := empiricalQuantileRadius_mem_range (by decide : 0 < 2)
    (fun g ↦ ‖id g - ρ‖) ξ ε
  have hlit_eq :
      empiricalQuantileRadius (by decide : 0 < 2) (fun g ↦ ‖id g - ρ‖) ξ ε = 2 := by
    dsimp only at hi₀; rw [← hi₀, hnorm i₀]
  have hfilter :
      (Finset.univ.filter fun i ↦
        ‖id (ξ i) - ρ‖ ^ 2 ≤
          empiricalQuantileRadius (by decide : 0 < 2) (fun g ↦ ‖id g - ρ‖) ξ ε) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      hlit_eq, hnorm_sq i]
    norm_num
  dsimp only
  rw [hfilter, Finset.card_empty]
  norm_num [ε]

end QuantileSVC

end Papers.arxiv_2105_08324

end
