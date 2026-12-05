module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, "Solving Large Scale Quadratic
   Constrained Basis Pursuit", arXiv:2104.02475, https://arxiv.org/abs/2104.02475. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_02475.Duality

import PaperLib.Analysis.Matrix.Cholesky

/-!
# Quadratic Constrained Basis Pursuit: Slater Qualification, Attainment, and KKT Conditions

Slater regularity, Fenchel–Rockafellar strong duality, primal and dual attainment, primal/dual
residuals, weak duality, KKT stopping criteria, and a concrete $m = 1 < d = 2$ optimality witness
for $\min_x \|x\|_1 \;\mathrm{s.t.}\; \|y - A x\|_2 \le \eta$.

## Main declarations

* `Papers.arxiv_2104_02475.HasSlaterCondition`,
  `Papers.arxiv_2104_02475.hasFenchelQualification_of_hasSlaterCondition`,
  `Papers.arxiv_2104_02475.qcbpPrimalVal_eq_qcbpDualVal_of_slater`,
  `Papers.arxiv_2104_02475.exists_isQCBPOptimal_of_nonempty`,
  `Papers.arxiv_2104_02475.exists_qcbpDualOptimal_of_slater`,
  `Papers.arxiv_2104_02475.exists_qcbpPrimalDualOptimal_of_slater`: Slater regularity and
  attainment.
* `Papers.arxiv_2104_02475.qcbpPrimalResidual`, `Papers.arxiv_2104_02475.qcbpDualResidual`,
  `Papers.arxiv_2104_02475.qcbpDualityGap`,
  `Papers.arxiv_2104_02475.qcbpDualityGap_nonneg_of_residuals_zero`,
  `Papers.arxiv_2104_02475.kkt_stopping_criterion_iff`,
  `Papers.arxiv_2104_02475.isQCBPOptimal_dualOptimal_iff_stopping_of_slater`,
  `Papers.arxiv_2104_02475.exists_kkt_stopping_witness_fin`: weak duality, KKT equivalence, and
  concrete witness.

## Source correspondence

Read against `qcbp_main.tex` (`arXiv:2104.02475v1`, Section 1,
lines 286–300): Slater's condition, and
`\label{Defn:StoppingCriterion}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2104_02475

open Filter Set Topology
open scoped Matrix InnerProductSpace

/-! ### 1. Slater Qualification, Strong Duality, and Attainment -/

section SlaterAndAttainment
variable {m d : ℕ}

private lemma fenchelConjugate_strongDual_toDual (f : EuclideanSpace ℝ (Fin m) → EReal)
    (v : EuclideanSpace ℝ (Fin m)) : TauCeti.fenchelConjugate TauCeti.strongDualPairing f
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v) =
      TauCeti.fenchelConjugate (innerₗ _) f v := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  exact iSup_congr fun z ↦ by rw [TauCeti.strongDualPairing_apply,
    InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm v]

private lemma fenchelConjugate_strongDual_neg_comp_toDual (A : Matrix (Fin m) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (v : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-(InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin m)) v).comp A.toEuclideanLin.toContinuousLinearMap) =
      TauCeti.fenchelConjugate (innerₗ _) f (-Aᵀ.toEuclideanLin v) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  exact iSup_congr fun x ↦ by rw [TauCeti.strongDualPairing_apply, neg_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    InnerProductSpace.toDual_apply_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
    innerₗ_apply_apply, inner_neg_right, real_inner_comm x]

private lemma fenchelConjugate_strongDual_pair_eq (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    -(TauCeti.fenchelConjugate TauCeti.strongDualPairing qcbpL1Obj (-(InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin m)) v).comp A.toEuclideanLin.toContinuousLinearMap) +
        TauCeti.fenchelConjugate TauCeti.strongDualPairing (qcbpBallIndicator y η)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v)) =
      -(TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v) +
        TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v) := by
  rw [fenchelConjugate_strongDual_toDual, fenchelConjugate_strongDual_neg_comp_toDual]

private lemma mem_subdifferential_strongDual_toDual_iff (f : EuclideanSpace ℝ (Fin m) → EReal)
    (z v : EuclideanSpace ℝ (Fin m)) : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v ∈
      TauCeti.subdifferential TauCeti.strongDualPairing f z ↔
      v ∈ TauCeti.subdifferential (innerₗ _) f z := by
  simp only [TauCeti.mem_subdifferential_iff, TauCeti.strongDualPairing_apply,
    InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm v]

private lemma mem_subdifferential_strongDual_neg_comp_toDual_iff (A : Matrix (Fin m) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin m)) : -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
      v).comp A.toEuclideanLin.toContinuousLinearMap ∈
      TauCeti.subdifferential TauCeti.strongDualPairing f x ↔
      -Aᵀ.toEuclideanLin v ∈ TauCeti.subdifferential (innerₗ _) f x := by
  simp only [TauCeti.mem_subdifferential_iff, TauCeti.strongDualPairing_apply, neg_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    InnerProductSpace.toDual_apply_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
    innerₗ_apply_apply, inner_neg_right, real_inner_comm _ (Aᵀ.toEuclideanLin v)]

/-- Slater's strict feasibility condition for QCBP: `∃ x₀, ‖y - A x₀‖ < η`. -/
def HasSlaterCondition (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (η : ℝ) : Prop := ∃ x₀, ‖y - A.toEuclideanLin x₀‖ < η

/-- Unfolding equivalence for `HasSlaterCondition`. -/
lemma hasSlaterCondition_def (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (η : ℝ) : HasSlaterCondition A y η ↔ ∃ x₀, ‖y - A.toEuclideanLin x₀‖ < η := Iff.rfl

/-- Rewriting equivalence for `HasSlaterCondition`. -/
@[simp, grind =] lemma hasSlaterCondition_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} :
    HasSlaterCondition A y η ↔ ∃ x₀, ‖y - A.toEuclideanLin x₀‖ < η := Iff.rfl

/-- Positivity of `η` under `HasSlaterCondition`. -/
lemma HasSlaterCondition.eta_pos {A : Matrix (Fin m) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {η : ℝ} (hsl : HasSlaterCondition A y η) : 0 < η :=
  let ⟨_, hx₀⟩ := hsl; lt_of_le_of_lt (norm_nonneg _) hx₀

/-- Nonempty primal feasibility under `HasSlaterCondition`. -/
lemma HasSlaterCondition.nonempty_qcbpFeasible {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hsl : HasSlaterCondition A y η) :
    (qcbpFeasible A y η).Nonempty :=
  let ⟨x₀, hx₀⟩ := hsl; ⟨x₀, hx₀.le⟩

/-- Slater's condition yields Rockafellar's qualification `TauCeti.HasFenchelQualification`
with `U = Metric.ball y η` and `M = 0`. -/
theorem hasFenchelQualification_of_hasSlaterCondition {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hsl : HasSlaterCondition A y η) :
    TauCeti.HasFenchelQualification qcbpL1Obj (qcbpBallIndicator y η)
      A.toEuclideanLin.toContinuousLinearMap := by
  obtain ⟨x₀, hx₀⟩ := hsl; rw [TauCeti.hasFenchelQualification_iff]
  refine ⟨qcbpL1Obj_ne_bot, fun z ↦ qcbpBallIndicator_ne_bot y z η,
    x₀, Metric.ball y η, 0, ?_, qcbpL1Obj_ne_top x₀, fun z hz ↦ ?_⟩
  · exact Metric.isOpen_ball.mem_nhds
      (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx₀)
  · rw [qcbpBallIndicator_of_mem (Metric.ball_subset_closedBall hz)]; rfl

/-- Strong duality under Slater's condition: `qcbpPrimalVal A y η = qcbpDualVal A y η`. -/
theorem qcbpPrimalVal_eq_qcbpDualVal_of_slater {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hsl : HasSlaterCondition A y η) :
    qcbpPrimalVal A y η = qcbpDualVal A y η := by
  rw [qcbpPrimalVal_eq_fenchelPrimalVal, qcbpDualVal_eq_fenchelDualVal A y hsl.eta_pos.le]
  exact TauCeti.fenchelPrimalVal_eq_fenchelDualVal convex_epigraph_qcbpL1Obj
    (convex_epigraph_qcbpBallIndicator y η) (hasFenchelQualification_of_hasSlaterCondition hsl)

/-- Primal attainment whenever `qcbpFeasible A y η` is nonempty. -/
theorem exists_isQCBPOptimal_of_nonempty {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hne : (qcbpFeasible A y η).Nonempty) :
    ∃ xStar, IsQCBPOptimal A y η xStar := by
  obtain ⟨x₀, hx₀⟩ := hne
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    qcbpFeasible A y η ∩ {x | EuclideanSpace.l1Norm x ≤ EuclideanSpace.l1Norm x₀}
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (EuclideanSpace.l1Norm x₀)).of_isClosed_subset ((isClosed_qcbpFeasible A y η).inter
    (isClosed_le EuclideanSpace.continuous_l1Norm continuous_const)) fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (EuclideanSpace.norm_le_l1Norm x).trans hx.2
  obtain ⟨xStar, hxStar_K, hxStar_min⟩ :=
    hK_cpt.exists_isMinOn ⟨x₀, hx₀, by simp⟩ EuclideanSpace.continuous_l1Norm.continuousOn
  refine ⟨xStar, hxStar_K.1, fun x hx ↦ ?_⟩
  by_cases hle : EuclideanSpace.l1Norm x ≤ EuclideanSpace.l1Norm x₀
  · exact hxStar_min ⟨hx, hle⟩
  · exact (hxStar_K.2).trans (lt_of_not_ge hle).le

/-- Dual attainment under Slater's condition. -/
theorem exists_qcbpDualOptimal_of_slater {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hsl : HasSlaterCondition A y η) :
    ∃ (vStar : EuclideanSpace ℝ (Fin m)) (μStar : EuclideanSpace ℝ (Fin d)),
      IsQCBPDualOptimal A y η vStar μStar ∧ qcbpPrimalVal A y η = qcbpDualVal A y η ∧
        qcbpDualVal A y η = -(TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) vStar +
          TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μStar) := by
  have hp_ne_bot : TauCeti.fenchelPrimalVal qcbpL1Obj (qcbpBallIndicator y η)
      A.toEuclideanLin.toContinuousLinearMap ≠ ⊥ := fun hbot ↦ by
    have h0 := qcbpPrimalVal_nonneg A y η
    rw [qcbpPrimalVal_eq_fenchelPrimalVal, hbot, le_bot_iff] at h0; exact absurd h0 (by decide)
  obtain ⟨yStar, hp_eq_d, hp_eq_val⟩ := TauCeti.exists_fenchelDual_attainment
    convex_epigraph_qcbpL1Obj (convex_epigraph_qcbpBallIndicator y η)
    (hasFenchelQualification_of_hasSlaterCondition hsl) hp_ne_bot
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)); let vStar := e.symm yStar
  have hval_eq : qcbpLagrangianDual A y η vStar = qcbpDualVal A y η := by
    rw [qcbpDualVal_eq_fenchelDualVal A y hsl.eta_pos.le, ← hp_eq_d, hp_eq_val,
      qcbpLagrangianDual_eq_neg_add_of_nonneg A y hsl.eta_pos.le vStar,
      ← fenchelConjugate_strongDual_toDual, ← fenchelConjugate_strongDual_neg_comp_toDual,
      e.apply_symm_apply yStar, add_comm]
  refine ⟨vStar, -Aᵀ.toEuclideanLin vStar,
    (isQCBPDualOptimal_iff_eq_qcbpDualVal_of_nonneg hsl.eta_pos.le).2 ⟨rfl, hval_eq⟩,
    qcbpPrimalVal_eq_qcbpDualVal_of_slater hsl, ?_⟩
  rw [← qcbpLagrangianDual_eq_neg_add_of_nonneg A y hsl.eta_pos.le vStar, hval_eq]

/-- Joint primal–dual attainment and zero duality gap under Slater's condition. -/
theorem exists_qcbpPrimalDualOptimal_of_slater {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hsl : HasSlaterCondition A y η) :
    ∃ (xStar : EuclideanSpace ℝ (Fin d)) (vStar : EuclideanSpace ℝ (Fin m))
      (μStar : EuclideanSpace ℝ (Fin d)),
      IsQCBPOptimal A y η xStar ∧ xStar ∈ qcbpFeasible A y η ∧
        IsQCBPDualOptimal A y η vStar μStar ∧ -Aᵀ.toEuclideanLin vStar = μStar ∧
        (EuclideanSpace.l1Norm xStar : EReal) =
          -(TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) vStar +
            TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μStar) := by
  obtain ⟨xStar, hxStar⟩ := exists_isQCBPOptimal_of_nonempty hsl.nonempty_qcbpFeasible
  obtain ⟨vStar, μStar, hdopt, hp_eq_d, hd_eq⟩ := exists_qcbpDualOptimal_of_slater hsl
  refine ⟨xStar, vStar, μStar, hxStar, hxStar.1, hdopt, hdopt.1, ?_⟩
  rw [← qcbpL1Obj_def xStar, ← hxStar.qcbpPrimalVal_eq, hp_eq_d, hd_eq]

end SlaterAndAttainment

/-! ### 2. Residuals, Weak Duality, and KKT Stopping Criteria -/

section KKTAndStopping
variable {m d : ℕ}

/-- Primal feasibility residual `r_p(x, z) = ‖A x - z‖`. -/
def qcbpPrimalResidual (A : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin m)) : ℝ := ‖A.toEuclideanLin x - z‖

/-- Unfolding definition for `qcbpPrimalResidual`. -/
lemma qcbpPrimalResidual_def (A : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin m)) : qcbpPrimalResidual A x z = ‖A.toEuclideanLin x - z‖ := rfl

/-- Nonnegativity of `qcbpPrimalResidual`. -/
lemma qcbpPrimalResidual_nonneg (A : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin m)) : 0 ≤ qcbpPrimalResidual A x z := norm_nonneg _

/-- Zero characterization of `qcbpPrimalResidual`. -/
@[simp, grind =] lemma qcbpPrimalResidual_eq_zero_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin m)} :
    qcbpPrimalResidual A x z = 0 ↔ A.toEuclideanLin x = z := by
  rw [qcbpPrimalResidual_def, norm_eq_zero, sub_eq_zero]

/-- Dual feasibility residual `r_d(v, μ) = ‖Aᵀ v + μ‖`. -/
def qcbpDualResidual (A : Matrix (Fin m) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin d)) : ℝ := ‖Aᵀ.toEuclideanLin v + μ‖

/-- Unfolding definition for `qcbpDualResidual`. -/
lemma qcbpDualResidual_def (A : Matrix (Fin m) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin d)) : qcbpDualResidual A v μ = ‖Aᵀ.toEuclideanLin v + μ‖ := rfl

/-- Nonnegativity of `qcbpDualResidual`. -/
lemma qcbpDualResidual_nonneg (A : Matrix (Fin m) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin d)) : 0 ≤ qcbpDualResidual A v μ := norm_nonneg _

/-- Zero characterization of `qcbpDualResidual`. -/
@[simp, grind =] lemma qcbpDualResidual_eq_zero_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin m)} {μ : EuclideanSpace ℝ (Fin d)} :
    qcbpDualResidual A v μ = 0 ↔ -Aᵀ.toEuclideanLin v = μ := by
  rw [qcbpDualResidual_def, norm_eq_zero, add_eq_zero_iff_neg_eq]

/-- Primal–dual duality gap `δ_g(x, z, v, μ) = g(x) + f(z) + f*(v) + g*(μ)`. -/
def qcbpDualityGap (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z v : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin d)) : EReal :=
  let _ := A
  qcbpL1Obj x + qcbpBallIndicator y η z +
    TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v +
    TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ

/-- Unfolding definition for `qcbpDualityGap`. -/
lemma qcbpDualityGap_def (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z v : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin d)) :
    qcbpDualityGap A y η x z v μ = qcbpL1Obj x + qcbpBallIndicator y η z +
      TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v +
      TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ := rfl

private lemma qcbpDualityGap_rearrange {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hη : 0 ≤ η) (x : EuclideanSpace ℝ (Fin d))
    (z v : EuclideanSpace ℝ (Fin m)) (μ : EuclideanSpace ℝ (Fin d)) :
    qcbpDualityGap A y η x z v μ = (qcbpL1Obj x + qcbpBallIndicator y η z) +
      (TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v +
        TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ) := by
  rw [qcbpDualityGap_def, fenchelConjugate_qcbpBallIndicator hη, fenchelConjugate_qcbpL1Obj,
    qcbpL1Obj_def]
  by_cases hz : z ∈ Metric.closedBall y η <;> by_cases hμ : μ ∈ qcbpInfBall
  · simp only [qcbpBallIndicator_of_mem hz, VariationalAnalysis.charIndicator_of_mem hμ, add_zero]
  · simp only [qcbpBallIndicator_of_mem hz, VariationalAnalysis.charIndicator_of_notMem hμ,
      add_zero, ← EReal.coe_add, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · simp only [qcbpBallIndicator_of_notMem hz, VariationalAnalysis.charIndicator_of_mem hμ,
      add_zero, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · simp only [qcbpBallIndicator_of_notMem hz, VariationalAnalysis.charIndicator_of_notMem hμ,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- Weak duality for residuals: whenever `0 ≤ η`, `r_p = 0`, and `r_d = 0`, `0 ≤ δ_g`. -/
theorem qcbpDualityGap_nonneg_of_residuals_zero {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hη : 0 ≤ η) {x : EuclideanSpace ℝ (Fin d)}
    {z v : EuclideanSpace ℝ (Fin m)} {μ : EuclideanSpace ℝ (Fin d)}
    (hrp : qcbpPrimalResidual A x z = 0) (hrd : qcbpDualResidual A v μ = 0) :
    0 ≤ qcbpDualityGap A y η x z v μ := by
  rw [qcbpPrimalResidual_eq_zero_iff] at hrp; rw [qcbpDualResidual_eq_zero_iff] at hrd
  subst hrp hrd; rw [qcbpDualityGap_rearrange hη]
  have hweak := TauCeti.neg_add_fenchelConjugate_le_add qcbpL1Obj_ne_bot
    (fun w ↦ qcbpBallIndicator_ne_bot y w η) (A := A.toEuclideanLin.toContinuousLinearMap) x
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v)
  rw [fenchelConjugate_strongDual_pair_eq,
    add_comm (TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v))] at hweak
  set P := qcbpL1Obj x + qcbpBallIndicator y η (A.toEuclideanLin x)
  set D := TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v +
    TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v)
  change -D ≤ P at hweak
  have hP_bot : P ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨qcbpL1Obj_ne_bot x, qcbpBallIndicator_ne_bot _ _ _⟩
  have hD_bot : D ≠ ⊥ := EReal.add_ne_bot_iff.2
    ⟨by rw [fenchelConjugate_qcbpBallIndicator hη]; exact EReal.coe_ne_bot _,
     by rw [fenchelConjugate_qcbpL1Obj]; exact VariationalAnalysis.charIndicator_ne_bot _ _⟩
  rcases eq_or_ne P ⊤ with hP | hP; · rw [hP, EReal.top_add_of_ne_bot hD_bot]; exact le_top
  rcases eq_or_ne D ⊤ with hD | hD; · rw [hD, EReal.add_top_of_ne_bot hP_bot]; exact le_top
  obtain ⟨rP, hrP⟩ : ∃ r : ℝ, P = r := ⟨P.toReal, (EReal.coe_toReal hP hP_bot).symm⟩
  obtain ⟨rD, hrD⟩ : ∃ r : ℝ, D = r := ⟨D.toReal, (EReal.coe_toReal hD hD_bot).symm⟩
  rw [hrP, hrD, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hweak
  rw [hrP, hrD, ← EReal.coe_add, EReal.coe_nonneg]; linarith

private lemma kkt_gap_zero_iff_duality_eq {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m)) :
    qcbpDualityGap A y η x (A.toEuclideanLin x) v (-Aᵀ.toEuclideanLin v) = 0 ↔
      qcbpBallIndicator y η (A.toEuclideanLin x) ≠ ⊤ ∧ qcbpL1Obj x +
        qcbpBallIndicator y η (A.toEuclideanLin x) =
          -(TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v) +
            TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v) := by
  rw [qcbpDualityGap_rearrange hη, fenchelConjugate_qcbpBallIndicator hη,
    fenchelConjugate_qcbpL1Obj, qcbpL1Obj_def]
  by_cases hx : A.toEuclideanLin x ∈ Metric.closedBall y η <;>
    by_cases hv : -Aᵀ.toEuclideanLin v ∈ qcbpInfBall
  · simp only [qcbpBallIndicator_of_mem hx, add_zero, zero_add,
      VariationalAnalysis.charIndicator_of_mem hv]
    rw [← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_zero, EReal.coe_eq_coe_iff]
    exact ⟨fun h ↦ ⟨EReal.coe_ne_top 0, by linarith⟩, fun h ↦ by linarith [h.2]⟩
  · simp only [qcbpBallIndicator_of_mem hx, add_zero,
      VariationalAnalysis.charIndicator_of_notMem hv,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.neg_top]
    exact ⟨fun h ↦ absurd h EReal.top_ne_zero, fun h ↦ absurd h.2 (EReal.coe_ne_bot _)⟩
  · simp only [qcbpBallIndicator_of_notMem hx, VariationalAnalysis.charIndicator_of_mem hv,
      add_zero, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact ⟨fun h ↦ absurd h EReal.top_ne_zero, fun h ↦ absurd rfl h.1⟩
  · simp only [qcbpBallIndicator_of_notMem hx, VariationalAnalysis.charIndicator_of_notMem hv,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact ⟨fun h ↦ absurd h EReal.top_ne_zero, fun h ↦ absurd rfl h.1⟩

/-- **Full KKT / stopping-criterion equivalence**: zero residuals and zero duality gap hold iff
`x` is primal optimal, primal/dual couplings hold, `(v, μ)` is dual optimal, and `μ ∈ ∂g(x)`,
`v ∈ ∂f(z)`. -/
theorem kkt_stopping_criterion_iff (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (μ : EuclideanSpace ℝ (Fin d)) :
    (qcbpPrimalResidual A x z = 0 ∧ qcbpDualResidual A v μ = 0 ∧
        qcbpDualityGap A y η x z v μ = 0) ↔
      IsQCBPOptimal A y η x ∧ A.toEuclideanLin x = z ∧ -Aᵀ.toEuclideanLin v = μ ∧
        IsQCBPDualOptimal A y η v μ ∧ μ ∈ TauCeti.subdifferential (innerₗ _) qcbpL1Obj x ∧
        v ∈ TauCeti.subdifferential (innerₗ _) (qcbpBallIndicator y η) z := by
  by_cases hη : 0 ≤ η
  · rw [qcbpPrimalResidual_eq_zero_iff, qcbpDualResidual_eq_zero_iff]; constructor
    · rintro ⟨rfl, rfl, hgap⟩
      obtain ⟨hfx_top, heq⟩ := (kkt_gap_zero_iff_duality_eq hη x v).1 hgap
      have hsub := (TauCeti.mem_subdifferential_and_mem_subdifferential_iff_fenchel_duality_eq
        (A := A.toEuclideanLin.toContinuousLinearMap) isProper_qcbpL1Obj
        (isProper_qcbpBallIndicator y hη) x
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v)).2
        ⟨qcbpL1Obj_ne_top x, hfx_top, by rw [fenchelConjugate_strongDual_pair_eq]; exact heq⟩
      have hfeas : x ∈ qcbpFeasible A y η := mem_qcbpFeasible_iff_mem_closedBall.2 <|
        by_contra fun hmem ↦ hfx_top (qcbpBallIndicator_of_notMem hmem)
      have hmin := TauCeti.isMinOn_of_mem_subdifferential_pair
        (A := A.toEuclideanLin.toContinuousLinearMap) isProper_qcbpL1Obj
        (isProper_qcbpBallIndicator y hη) hsub.1 hsub.2
      have hdopt : IsQCBPDualOptimal A y η v (-Aᵀ.toEuclideanLin v) := ⟨rfl, fun v' μ' hμ' ↦ by
        subst hμ'
        have hd := TauCeti.dual_le_of_mem_subdifferential_pair
          (A := A.toEuclideanLin.toContinuousLinearMap) isProper_qcbpL1Obj
          (isProper_qcbpBallIndicator y hη) hsub.1 hsub.2
          (zStar := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v')
        rw [fenchelConjugate_strongDual_pair_eq, fenchelConjugate_strongDual_pair_eq] at hd
        simpa only [add_comm (TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj _)] using hd⟩
      exact ⟨isQCBPOptimal_iff_feasible_and_isMinOn_univ.2 ⟨hfeas, by
        simpa only [LinearMap.coe_toContinuousLinearMap'] using hmin⟩, rfl, rfl, hdopt,
        (mem_subdifferential_strongDual_neg_comp_toDual_iff A qcbpL1Obj x v).1 hsub.1,
        (mem_subdifferential_strongDual_toDual_iff (qcbpBallIndicator y η)
          (A.toEuclideanLin x) v).1 hsub.2⟩
    · rintro ⟨_, rfl, rfl, _, hsub_g, hsub_f⟩; refine ⟨rfl, rfl, ?_⟩
      obtain ⟨_, hfx_top, heq⟩ :=
        (TauCeti.mem_subdifferential_and_mem_subdifferential_iff_fenchel_duality_eq
          (A := A.toEuclideanLin.toContinuousLinearMap) isProper_qcbpL1Obj
          (isProper_qcbpBallIndicator y hη) x
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v)).1
          ⟨(mem_subdifferential_strongDual_neg_comp_toDual_iff A qcbpL1Obj x v).2 hsub_g,
           (mem_subdifferential_strongDual_toDual_iff (qcbpBallIndicator y η)
             (A.toEuclideanLin x) v).2 hsub_f⟩
      rw [kkt_gap_zero_iff_duality_eq hη x v]
      exact ⟨hfx_top, by rw [← fenchelConjugate_strongDual_pair_eq]; exact heq⟩
  · have hnot_ball : ∀ w, w ∉ Metric.closedBall y η := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      exact not_lt_of_ge ((norm_nonneg (w - y)).trans hw) (lt_of_not_ge hη)
    have h_no_feas : ∀ x', x' ∉ qcbpFeasible A y η := fun x' hx' ↦
      hnot_ball (A.toEuclideanLin x') (mem_qcbpFeasible_iff_mem_closedBall.1 hx')
    have hgap_bot : qcbpDualityGap A y η x z v μ = ⊥ := by
      simp [qcbpDualityGap_def, qcbpBallIndicator_of_notMem (hnot_ball z),
        (TauCeti.fenchelConjugate_eq_bot_iff _).2 fun z' ↦
          qcbpBallIndicator_of_notMem (hnot_ball z')]
    simp [hgap_bot, h_no_feas]

/-- Under Slater's condition, primal–dual optimality together with `A x = z` is equivalent to
the stopping criterion `r_p = 0 ∧ r_d = 0 ∧ δ_g = 0`. -/
theorem isQCBPOptimal_dualOptimal_iff_stopping_of_slater
    {A : Matrix (Fin m) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin m)} {η : ℝ}
    (hsl : HasSlaterCondition A y η) (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin d)) :
    (IsQCBPOptimal A y η x ∧ A.toEuclideanLin x = z ∧ IsQCBPDualOptimal A y η v μ) ↔
      (qcbpPrimalResidual A x z = 0 ∧ qcbpDualResidual A v μ = 0 ∧
        qcbpDualityGap A y η x z v μ = 0) := by
  constructor
  · rintro ⟨hx, rfl, hd⟩; have hrd : -Aᵀ.toEuclideanLin v = μ := hd.1
    rw [qcbpPrimalResidual_eq_zero_iff, qcbpDualResidual_eq_zero_iff]; refine ⟨rfl, hrd, ?_⟩
    have hη : 0 ≤ η := hsl.eta_pos.le
    rw [← hrd, kkt_gap_zero_iff_duality_eq hη x v]
    refine ⟨?_, ?_⟩
    · rw [qcbpBallIndicator_of_mem (mem_qcbpFeasible_iff_mem_closedBall.1 hx.1)]
      exact EReal.coe_ne_top 0
    · have hd_eq := ((isQCBPDualOptimal_iff_eq_qcbpDualVal_of_nonneg hη).1 hd).2
      rw [qcbpLagrangianDual_eq_neg_add_of_nonneg A y hη v] at hd_eq
      rw [qcbpBallIndicator_of_mem (mem_qcbpFeasible_iff_mem_closedBall.1 hx.1), add_zero,
        ← hx.qcbpPrimalVal_eq, qcbpPrimalVal_eq_qcbpDualVal_of_slater hsl, ← hd_eq,
        add_comm (TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v))]
  · intro hstop; obtain ⟨hx, hxz, _, hd, _, _⟩ := (kkt_stopping_criterion_iff A y η x z v μ).1 hstop
    exact ⟨hx, hxz, hd⟩

/-- Concrete non-degenerate witness in dimensions `m = 1 < d = 2` satisfying Slater's condition,
primal and dual optimality, and zero stopping residuals `r_p = 0, r_d = 0, δ_g = 0`. -/
theorem exists_kkt_stopping_witness_fin :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (y z v : EuclideanSpace ℝ (Fin 1))
      (x μ : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      0 < η ∧ HasSlaterCondition A y η ∧ IsQCBPOptimal A y η x ∧
        IsQCBPDualOptimal A y η v μ ∧ qcbpPrimalResidual A x z = 0 ∧
        qcbpDualResidual A v μ = 0 ∧ qcbpDualityGap A y η x z v μ = 0 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  let η : ℝ := 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then (1 : ℝ) else 0)
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let z := A.toEuclideanLin x; let μ := -Aᵀ.toEuclideanLin v
  have hz_eq : z = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    ext i; fin_cases i; simp [z, A, x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hμ_eq : μ = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    ext i; fin_cases i <;> simp [μ, A, v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsl : HasSlaterCondition A y η := ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), by
    have hA11 : A.toEuclideanLin (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) = y := by
      ext i; fin_cases i; simp [A, y, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hA11, sub_self, norm_zero]; norm_num [η]⟩
  have hsub_g : μ ∈ TauCeti.subdifferential (innerₗ _) qcbpL1Obj x :=
    (mem_subdifferential_qcbpL1Obj_iff_coord x μ).2 ⟨fun i ↦ by rw [hμ_eq]; fin_cases i <;> simp,
      fun i ↦ by rw [hμ_eq]; fin_cases i <;> simp [x]⟩
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp only [v, Real.norm_eq_abs, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]; norm_num
  have hz_mem : z ∈ Metric.closedBall y η := by
    rw [Metric.mem_closedBall, dist_eq_norm, hz_eq, EuclideanSpace.norm_eq]; simp only [y,
      PiLp.sub_apply, Real.norm_eq_abs, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]; norm_num [η]
  have hgap : qcbpDualityGap A y η x z v μ = 0 := by
    rw [kkt_gap_zero_iff_duality_eq (by norm_num [η]) x v]
    refine ⟨?_, ?_⟩
    · rw [show A.toEuclideanLin x = z from rfl, qcbpBallIndicator_of_mem hz_mem]
      exact EReal.coe_ne_top 0
    · have hl1 : EuclideanSpace.l1Norm x = 1 := by
        simp [EuclideanSpace.l1Norm_def, x, Fin.sum_univ_two]
      have hyv : ⟪y, v⟫_ℝ = -2 := by rw [PiLp.inner_apply]; simp [y, v]
      rw [show A.toEuclideanLin x = z from rfl, qcbpBallIndicator_of_mem hz_mem, add_zero,
        qcbpL1Obj_def, hl1, fenchelConjugate_qcbpBallIndicator (by norm_num [η]),
        show -Aᵀ.toEuclideanLin v = μ from rfl, fenchelConjugate_qcbpL1Obj,
        VariationalAnalysis.charIndicator_of_mem ((mem_subdifferential_qcbpL1Obj_iff_coord x μ).1
          hsub_g).1, zero_add, hyv, hv_norm, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
      norm_num [η]
  obtain ⟨hx, _, _, hd, _, _⟩ := (kkt_stopping_criterion_iff A y η x z v μ).1
    ⟨qcbpPrimalResidual_eq_zero_iff.2 rfl, qcbpDualResidual_eq_zero_iff.2 rfl, hgap⟩
  exact ⟨A, y, z, v, x, μ, η, by norm_num [η], hsl, hx, hd,
    qcbpPrimalResidual_eq_zero_iff.2 rfl, qcbpDualResidual_eq_zero_iff.2 rfl, hgap⟩

end KKTAndStopping

end Papers.arxiv_2104_02475

end
