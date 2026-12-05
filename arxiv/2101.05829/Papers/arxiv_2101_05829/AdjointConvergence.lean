module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Pytlak, Damian Suski, "Numerical
   procedure for optimal control of hybrid systems with sliding modes, Part I",
   arXiv:2101.05829, https://arxiv.org/abs/2101.05829. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExt
public import Papers.arxiv_2101_05829.DiscreteAdjoint
public import Papers.arxiv_2101_05829.ForwardConvergence

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Adjoint Local and Global Convergence Analysis

Formalization of the discrete-adjoint convergence estimates from Section 5
(`sec_discrete_EqnsPI.tex`, lines 569–655) of Pytlak and Suski (`arXiv:2101.05829`), grounded in
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Four-component adjoint cutoff flow**: `adjointCutoffField` and exact backward trajectory
   agreement `flowOfLipschitz_adjointCutoffField_eq_exact`.
2. **Discrete adjoint local and global error**: `discrete_adjoint_local_and_global_error` and its
   3-stage Radau IIA/IA specialization `discrete_adjoint_radauIIA3_global_error` (`O(h_k h_m^4)`
   local step, `O(h_m^4)` global adjoint state, and `O(h_m^3)` Hager adjoint stages).
-/

public section

open scoped InnerProductSpace ContinuousLinearMap NNReal Topology

namespace Papers.arxiv_2101_05829

/-! ### 1. Linear Adjoint-Stage Contraction, Stability, and Compact Ball Bounds -/

section LinearStageHelpers

private noncomputable def linearStageStep {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) (A : Fin s → (E →L[ℝ] E)) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) (i : Fin s) : E :=
  y₀ + h • ∑ j : Fin s, T.matrix i j • A j (Y j)

private lemma contractingWith_linearStageStep {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) {A : Fin s → (E →L[ℝ] E)} {h M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ j : Fin s, ‖A j‖ ≤ M) (hh : |h| * T.rowSumNorm * M ≤ 1 / 2)
    (y₀ : E) :
    ContractingWith
      ⟨|h| * T.rowSumNorm * M,
        mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hM⟩
      (linearStageStep T A h y₀) := by
  have hθ0 : 0 ≤ |h| * T.rowSumNorm * M :=
    mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hM
  refine ⟨by exact_mod_cast hh.trans_lt (by norm_num), LipschitzWith.of_dist_le_mul fun Y W ↦ ?_⟩
  change dist (linearStageStep T A h y₀ Y) (linearStageStep T A h y₀ W) ≤
    (|h| * T.rowSumNorm * M) * dist Y W
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hθ0 (norm_nonneg _))).2 fun i ↦ ?_
  have hdiff : linearStageStep T A h y₀ Y i - linearStageStep T A h y₀ W i =
      h • ∑ j : Fin s, T.matrix i j • A j (Y j - W j) := by
    simp only [linearStageStep, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib,
      map_sub]
  rw [Pi.sub_apply, hdiff, norm_smul, Real.norm_eq_abs]
  calc |h| * ‖∑ j : Fin s, T.matrix i j • A j (Y j - W j)‖
      ≤ |h| * ∑ j : Fin s, |T.matrix i j| * ‖A j (Y j - W j)‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg h)
        exact Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |h| * ∑ j : Fin s, |T.matrix i j| * (M * ‖Y - W‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg h)
        exact mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm (A j) _).trans
            (mul_le_mul (hA j) (norm_le_pi_norm (Y - W) j) (norm_nonneg _) hM))
          (abs_nonneg _)
    _ = |h| * (∑ j : Fin s, |T.matrix i j|) * M * ‖Y - W‖ := by rw [← Finset.sum_mul]; ring
    _ ≤ |h| * T.rowSumNorm * M * ‖Y - W‖ := by
        have := T.sum_abs_matrix_le_rowSumNorm i
        gcongr

private lemma existsUnique_linearStageSolution {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ButcherTableau s) {A : Fin s → (E →L[ℝ] E)} {h M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ j : Fin s, ‖A j‖ ≤ M) (hh : |h| * T.rowSumNorm * M ≤ 1 / 2)
    (y₀ : E) :
    ∃! Y : Fin s → E, ∀ i : Fin s, Y i = y₀ + h • ∑ j : Fin s, T.matrix i j • A j (Y j) := by
  have hcontr := contractingWith_linearStageStep T hM hA hh y₀
  refine ⟨hcontr.fixedPoint (linearStageStep T A h y₀), fun i ↦ ?_, fun Y hY ↦ ?_⟩
  · exact (congrFun hcontr.fixedPoint_isFixedPt i).symm
  · exact hcontr.fixedPoint_unique (funext fun i ↦ (hY i).symm)

private lemma norm_linearStage_le {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) {A : Fin s → (E →L[ℝ] E)} {h M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ j : Fin s, ‖A j‖ ≤ M) (hh : |h| * T.rowSumNorm * M ≤ 1 / 2)
    {y₀ : E} {Y : Fin s → E}
    (hY : ∀ i : Fin s, Y i = y₀ + h • ∑ j : Fin s, T.matrix i j • A j (Y j)) :
    ‖Y‖ ≤ 2 * ‖y₀‖ := by
  have hcomp : ∀ i : Fin s, ‖Y i‖ ≤ ‖y₀‖ + (1 / 2) * ‖Y‖ := fun i ↦ by
    rw [hY i]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hsum : ‖∑ j : Fin s, T.matrix i j • A j (Y j)‖ ≤ T.rowSumNorm * (M * ‖Y‖) := by
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_smul, Real.norm_eq_abs]
      calc ∑ j : Fin s, |T.matrix i j| * ‖A j (Y j)‖
          ≤ ∑ j : Fin s, |T.matrix i j| * (M * ‖Y‖) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (ContinuousLinearMap.le_opNorm (A j) _).trans
              (mul_le_mul (hA j) (norm_le_pi_norm Y j) (norm_nonneg _) hM)
        _ = (∑ j : Fin s, |T.matrix i j|) * (M * ‖Y‖) := by rw [← Finset.sum_mul]
        _ ≤ T.rowSumNorm * (M * ‖Y‖) :=
            mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i) (by positivity)
    calc |h| * ‖∑ j : Fin s, T.matrix i j • A j (Y j)‖
        ≤ |h| * (T.rowSumNorm * (M * ‖Y‖)) := mul_le_mul_of_nonneg_left hsum (abs_nonneg h)
      _ = (|h| * T.rowSumNorm * M) * ‖Y‖ := by ring
      _ ≤ (1 / 2) * ‖Y‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  have hpi := (pi_norm_le_iff_of_nonneg (by positivity)).2 hcomp
  linarith

private lemma norm_linearStage_sub_le {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) {A₁ A₂ : Fin s → (E →L[ℝ] E)} {h M δA : ℝ}
    (hM : 0 ≤ M) (hδA0 : 0 ≤ δA) (hA₂ : ∀ j : Fin s, ‖A₂ j‖ ≤ M)
    (hh : |h| * T.rowSumNorm * M ≤ 1 / 2)
    (hδA : ∀ j : Fin s, ‖A₂ j - A₁ j‖ ≤ δA)
    {y₁ y₂ : E} {Y₁ Y₂ : Fin s → E}
    (hY₁ : ∀ i : Fin s, Y₁ i = y₁ + h • ∑ j : Fin s, T.matrix i j • A₁ j (Y₁ j))
    (hY₂ : ∀ i : Fin s, Y₂ i = y₂ + h • ∑ j : Fin s, T.matrix i j • A₂ j (Y₂ j)) :
    ‖Y₂ - Y₁‖ ≤ 2 * ‖y₂ - y₁‖ + 2 * |h| * T.rowSumNorm * δA * ‖Y₁‖ ∧
      ‖(y₂ + h • ∑ i : Fin s, T.weights i • A₂ i (Y₂ i)) -
          (y₁ + h • ∑ i : Fin s, T.weights i • A₁ i (Y₁ i))‖ ≤
        (1 + 2 * |h| * T.weightNorm * M) * ‖y₂ - y₁‖ +
          2 * |h| * T.weightNorm * δA * ‖Y₁‖ := by
  have hterm : ∀ j : Fin s,
      ‖A₂ j (Y₂ j) - A₁ j (Y₁ j)‖ ≤ M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖ := fun j ↦ by
    have heq : A₂ j (Y₂ j) - A₁ j (Y₁ j) = A₂ j (Y₂ j - Y₁ j) + (A₂ j - A₁ j) (Y₁ j) := by
      simp [sub_eq_add_neg, add_assoc]
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.le_opNorm (A₂ j) _).trans
        (mul_le_mul (hA₂ j) (norm_le_pi_norm (Y₂ - Y₁) j) (norm_nonneg _) hM)
    · exact (ContinuousLinearMap.le_opNorm (A₂ j - A₁ j) _).trans
        (mul_le_mul (hδA j) (norm_le_pi_norm Y₁ j) (norm_nonneg _) hδA0)
  have hcomp : ∀ i : Fin s,
      ‖(Y₂ - Y₁) i‖ ≤ ‖y₂ - y₁‖ + (1 / 2) * ‖Y₂ - Y₁‖ + |h| * T.rowSumNorm * δA * ‖Y₁‖ :=
    fun i ↦ by
      have heq : (Y₂ - Y₁) i =
          (y₂ - y₁) + h • ∑ j : Fin s, T.matrix i j • (A₂ j (Y₂ j) - A₁ j (Y₁ j)) := by
        rw [Pi.sub_apply, hY₂ i, hY₁ i, add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (smul_sub (T.matrix i j) (A₂ j (Y₂ j)) (A₁ j (Y₁ j))).symm
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      have hsum : ‖h • ∑ j : Fin s, T.matrix i j • (A₂ j (Y₂ j) - A₁ j (Y₁ j))‖ ≤
          (1 / 2) * ‖Y₂ - Y₁‖ + |h| * T.rowSumNorm * δA * ‖Y₁‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hsum1 : ‖∑ j : Fin s, T.matrix i j • (A₂ j (Y₂ j) - A₁ j (Y₁ j))‖ ≤
            T.rowSumNorm * (M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖) := by
          refine (norm_sum_le _ _).trans ?_
          simp_rw [norm_smul, Real.norm_eq_abs]
          calc ∑ j : Fin s, |T.matrix i j| * ‖A₂ j (Y₂ j) - A₁ j (Y₁ j)‖
              ≤ ∑ j : Fin s, |T.matrix i j| * (M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖) :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (abs_nonneg _)
            _ = (∑ j : Fin s, |T.matrix i j|) * (M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖) := by
                rw [← Finset.sum_mul]
            _ ≤ T.rowSumNorm * (M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖) :=
                mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i) (by positivity)
        calc |h| * ‖∑ j : Fin s, T.matrix i j • (A₂ j (Y₂ j) - A₁ j (Y₁ j))‖
            ≤ |h| * (T.rowSumNorm * (M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖)) :=
              mul_le_mul_of_nonneg_left hsum1 (abs_nonneg h)
          _ = (|h| * T.rowSumNorm * M) * ‖Y₂ - Y₁‖ + |h| * T.rowSumNorm * δA * ‖Y₁‖ := by ring
          _ ≤ (1 / 2) * ‖Y₂ - Y₁‖ + |h| * T.rowSumNorm * δA * ‖Y₁‖ := by gcongr
      linarith [hsum]
  have hrow := T.rowSumNorm_nonneg
  have hstg : ‖Y₂ - Y₁‖ ≤ 2 * ‖y₂ - y₁‖ + 2 * |h| * T.rowSumNorm * δA * ‖Y₁‖ := by
    have hpi := (pi_norm_le_iff_of_nonneg (by positivity)).2 hcomp
    linarith
  have hout_eq :
      (y₂ + h • ∑ i : Fin s, T.weights i • A₂ i (Y₂ i)) -
          (y₁ + h • ∑ i : Fin s, T.weights i • A₁ i (Y₁ i)) =
        (y₂ - y₁) + h • ∑ i : Fin s, T.weights i • (A₂ i (Y₂ i) - A₁ i (Y₁ i)) := by
    rw [add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (smul_sub (T.weights i) (A₂ i (Y₂ i)) (A₁ i (Y₁ i))).symm
  have hsum_in :
      ‖∑ i : Fin s, T.weights i • (A₂ i (Y₂ i) - A₁ i (Y₁ i))‖ ≤
        T.weightNorm * (M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_smul, Real.norm_eq_abs]
    calc ∑ i : Fin s, |T.weights i| * ‖A₂ i (Y₂ i) - A₁ i (Y₁ i)‖
        ≤ ∑ i : Fin s, |T.weights i| * (M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (abs_nonneg _)
      _ = T.weightNorm * (M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖) := by
          rw [← Finset.sum_mul, ButcherTableau.weightNorm_def]
  have hsum_out :
      ‖h • ∑ i : Fin s, T.weights i • (A₂ i (Y₂ i) - A₁ i (Y₁ i))‖ ≤
        |h| * T.weightNorm * (M * ‖Y₂ - Y₁‖ + δA * ‖Y₁‖) := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum_in (abs_nonneg h)
  have hout :
      ‖(y₂ + h • ∑ i : Fin s, T.weights i • A₂ i (Y₂ i)) -
          (y₁ + h • ∑ i : Fin s, T.weights i • A₁ i (Y₁ i))‖ ≤
        (1 + 2 * |h| * T.weightNorm * M) * ‖y₂ - y₁‖ + 2 * |h| * T.weightNorm * δA * ‖Y₁‖ := by
    rw [hout_eq]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl hsum_out).trans ?_)
    have hM2 : M * (2 * |h| * T.rowSumNorm) ≤ 1 := by linarith
    have hwn := T.weightNorm_nonneg
    have hm1 : |h| * T.weightNorm * (M * ‖Y₂ - Y₁‖) ≤
        |h| * T.weightNorm * (M * (2 * ‖y₂ - y₁‖ + 2 * |h| * T.rowSumNorm * δA * ‖Y₁‖)) := by
      gcongr
    have hm2 : |h| * T.weightNorm * (M * (2 * |h| * T.rowSumNorm * δA * ‖Y₁‖)) ≤
        |h| * T.weightNorm * (δA * ‖Y₁‖) := by
      calc |h| * T.weightNorm * (M * (2 * |h| * T.rowSumNorm * δA * ‖Y₁‖))
          = |h| * T.weightNorm * ((M * (2 * |h| * T.rowSumNorm)) * (δA * ‖Y₁‖)) := by ring
        _ ≤ |h| * T.weightNorm * (1 * (δA * ‖Y₁‖)) := by gcongr
        _ = |h| * T.weightNorm * (δA * ‖Y₁‖) := by rw [one_mul]
    linarith
  exact ⟨hstg, hout⟩

/-- Uniform norm bound on elements of `Metric.closedBall c R`. -/
theorem mem_closedBall_norm_le {E : Type*} [NormedAddCommGroup E]
    {c x : E} {R : ℝ} (hx : x ∈ Metric.closedBall c R) :
    ‖x‖ ≤ ‖c‖ + max R 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
    _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ max R 0 + ‖c‖ := add_le_add (hx.trans (le_max_left R 0)) le_rfl
    _ = ‖c‖ + max R 0 := add_comm _ _

/-- Uniform norm and `x`-Lipschitz bounds for a `ContDiff ℝ 1` operator family `g : E × U → W`
on `closedBall x₀ R_x × closedBall u₀ R_u`. -/
theorem exists_bound_and_lipschitz_on_ball {E U W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : E × U → W} (hg : ContDiff ℝ 1 g) (x₀ : E) (u₀ : U) (R_x R_u : ℝ) :
    ∃ M ≥ 0, ∃ L ≥ 0,
      (∀ x ∈ Metric.closedBall x₀ R_x, ∀ w ∈ Metric.closedBall u₀ R_u, ‖g (x, w)‖ ≤ M) ∧
      (∀ x y : E, x ∈ Metric.closedBall x₀ R_x → y ∈ Metric.closedBall x₀ R_x →
        ∀ w ∈ Metric.closedBall u₀ R_u, ‖g (x, w) - g (y, w)‖ ≤ L * ‖x - y‖) := by
  let S : Set (E × U) := (Metric.closedBall x₀ R_x) ×ˢ (Metric.closedBall u₀ R_u)
  have hS : IsCompact S := (isCompact_closedBall x₀ R_x).prod (isCompact_closedBall u₀ R_u)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hg.continuous.norm.continuousOn
  obtain ⟨L₀, hL₀⟩ := hS.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).norm.continuousOn
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  refine ⟨M, le_max_right _ _, L, le_max_right _ _, fun x hx w hw ↦ ?_, fun x y hx hy w hw ↦ ?_⟩
  · have h1 : ‖g (x, w)‖ ≤ M₀ := by
      simpa only [Real.norm_eq_abs, abs_norm] using hM₀ (x, w) ⟨hx, hw⟩
    exact h1.trans (le_max_left _ _)
  · have hdiff : ∀ z ∈ Metric.closedBall x₀ R_x,
        DifferentiableAt ℝ (fun z' ↦ g (z', w)) z := fun z _ ↦
      ((hg.differentiable one_ne_zero (z, w)).comp z
        (differentiableAt_id.prodMk (differentiableAt_const w)))
    have hfd : ∀ z ∈ Metric.closedBall x₀ R_x,
        ‖fderiv ℝ (fun z' ↦ g (z', w)) z‖ ≤ L := fun z hz ↦ by
      let inl : E →L[ℝ] E × U := ContinuousLinearMap.inl ℝ E U
      have heq : fderiv ℝ (fun z' ↦ g (z', w)) z =
          (fderiv ℝ g (z, w)).comp inl := by
        have hg' : HasFDerivAt (fun z' : E ↦ (z', w)) inl z :=
          (hasFDerivAt_id z).prodMk (hasFDerivAt_const w z)
        exact ((hg.differentiable one_ne_zero (z, w)).hasFDerivAt.comp z hg').fderiv
      rw [heq]
      have hinl : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        change ‖(v, (0 : U))‖ ≤ 1 * ‖v‖
        simp [Prod.norm_def]
      have hL1 : ‖fderiv ℝ g (z, w)‖ ≤ L₀ := by
        simpa only [Real.norm_eq_abs, abs_norm] using hL₀ (z, w) ⟨hz, hw⟩
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hinl).trans (hL1.trans (le_max_left _ _)))
    exact (convex_closedBall x₀ R_x).norm_image_sub_le_of_norm_fderiv_le hdiff hfd hy hx

end LinearStageHelpers

/-! ### 2. Smooth Four-Component Adjoint Cutoff Flow -/

section AdjointCutoffFlow

/-- Smooth compactly supported four-component cutoff extension of the coupled forward-adjoint
autonomous vector field `(s, y, λ, w) ↦ (1, 0, -f_x(Φ_x(s, y, w), w)† λ, 0)`. -/
noncomputable def adjointCutoffField {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ lam₀ : E) (u₀ : U) (R_x R_lam R_u : ℝ) (f : E → U → E)
    {K_fwd : NNReal} (hv_lip : LipschitzWith K_fwd (forwardCutoffField x₀ u₀ R_x R_u f))
    (z : ℝ × E × E × U) : ℝ × E × E × U :=
  let χ : ℝ := radiusBump (1 / 2 : ℝ) (1 / 2) z.1 * radiusBump x₀ R_x z.2.1 *
    radiusBump lam₀ R_lam z.2.2.1 * radiusBump u₀ R_u z.2.2.2
  let x_t : E := (TauCeti.flowOfLipschitz _ hv_lip z.1 (z.2.1, z.2.2.2)).1
  (χ, 0, -χ • (fderiv ℝ (fun x' ↦ f x' z.2.2.2) x_t).adjoint z.2.2.1, 0)

/-- Definitional unfolding of `adjointCutoffField`. -/
theorem adjointCutoffField_def {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ lam₀ : E) (u₀ : U) (R_x R_lam R_u : ℝ) (f : E → U → E)
    {K_fwd : NNReal} (hv_lip : LipschitzWith K_fwd (forwardCutoffField x₀ u₀ R_x R_u f)) :
    adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip = fun z : ℝ × E × E × U ↦
      let χ : ℝ := radiusBump (1 / 2 : ℝ) (1 / 2) z.1 * radiusBump x₀ R_x z.2.1 *
        radiusBump lam₀ R_lam z.2.2.1 * radiusBump u₀ R_u z.2.2.2;
      let x_t : E := (TauCeti.flowOfLipschitz _ hv_lip z.1 (z.2.1, z.2.2.2)).1;
      (χ, 0, -χ • (fderiv ℝ (fun x' ↦ f x' z.2.2.2) x_t).adjoint z.2.2.1, 0) := by rfl

/-- Evaluation formula for `adjointCutoffField`. -/
@[simp, grind =]
theorem adjointCutoffField_apply {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ lam₀ : E) (u₀ : U) (R_x R_lam R_u : ℝ) (f : E → U → E)
    {K_fwd : NNReal} (hv_lip : LipschitzWith K_fwd (forwardCutoffField x₀ u₀ R_x R_u f))
    (z : ℝ × E × E × U) :
    adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip z =
      let χ : ℝ := radiusBump (1 / 2 : ℝ) (1 / 2) z.1 * radiusBump x₀ R_x z.2.1 *
        radiusBump lam₀ R_lam z.2.2.1 * radiusBump u₀ R_u z.2.2.2;
      let x_t : E := (TauCeti.flowOfLipschitz _ hv_lip z.1 (z.2.1, z.2.2.2)).1;
      (χ, 0, -χ • (fderiv ℝ (fun x' ↦ f x' z.2.2.2) x_t).adjoint z.2.2.1, 0) := by rfl

/-- On `[0, 1] × closedBall x₀ (max R_x 0 + 1) × closedBall lam₀ (max R_lam 0 + 1) ×
closedBall u₀ (max R_u 0 + 1)`, `adjointCutoffField` equals the unattenuated vector field. -/
theorem adjointCutoffField_eq {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {x₀ lam₀ : E} {u₀ : U} {R_x R_lam R_u : ℝ} {f : E → U → E}
    {K_fwd : NNReal} (hv_lip : LipschitzWith K_fwd (forwardCutoffField x₀ u₀ R_x R_u f))
    {s : ℝ} {y lam : E} {w : U}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Metric.closedBall x₀ (max R_x 0 + 1))
    (hlam : lam ∈ Metric.closedBall lam₀ (max R_lam 0 + 1))
    (hw : w ∈ Metric.closedBall u₀ (max R_u 0 + 1)) :
    adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip (s, y, lam, w) =
      (1, 0, -(fderiv ℝ (fun x' ↦ f x' w)
        (TauCeti.flowOfLipschitz _ hv_lip s (y, w)).1).adjoint lam, 0) := by
  have hs_ball : s ∈ Metric.closedBall (1 / 2 : ℝ) (max (1 / 2 : ℝ) 0 + 1) := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    rw [max_eq_left (by norm_num)]
    constructor <;> linarith [hs.1, hs.2]
  have h1 : radiusBump (1 / 2 : ℝ) (1 / 2) s = 1 := radiusBump_eq_one hs_ball
  have h2 : radiusBump x₀ R_x y = 1 := radiusBump_eq_one hy
  have h3 : radiusBump lam₀ R_lam lam = 1 := radiusBump_eq_one hlam
  have h4 : radiusBump u₀ R_u w = 1 := radiusBump_eq_one hw
  rw [adjointCutoffField_apply]
  dsimp only
  rw [h1, h2, h3, h4]
  simp

/-- Smoothness of `adjointCutoffField` when `Function.uncurry f` is `ContDiff ℝ (m + 2)`. -/
theorem adjointCutoffField_contDiff {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ lam₀ : E) (u₀ : U) (R_x R_lam R_u : ℝ) {f : E → U → E} {m : ℕ}
    {K_fwd : NNReal} (hv_lip : LipschitzWith K_fwd (forwardCutoffField x₀ u₀ R_x R_u f))
    (hf_cd : ContDiff ℝ (m + 2) (Function.uncurry f)) :
    ContDiff ℝ (m + 1) (adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip) := by
  have hv_cd : ContDiff ℝ (m + 1) (forwardCutoffField x₀ u₀ R_x R_u f) :=
    forwardCutoffField_contDiff x₀ u₀ R_x R_u
      (hf_cd.of_le (by exact_mod_cast Nat.add_le_add_left (by omega : 1 ≤ 2) m))
  have hflow_cd : ContDiff ℝ (m + 1)
      (Function.uncurry (TauCeti.flowOfLipschitz _ hv_lip)) := by
    exact_mod_cast TauCeti.contDiff_flowOfLipschitz m _ hv_lip (by exact_mod_cast hv_cd)
  have harg_cd : ContDiff ℝ (m + 1)
      (fun z : ℝ × E × E × U ↦ (z.1, (z.2.1, z.2.2.2))) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hxt_cd : ContDiff ℝ (m + 1)
      (fun z : ℝ × E × E × U ↦
        (TauCeti.flowOfLipschitz _ hv_lip z.1 (z.2.1, z.2.2.2)).1) :=
    contDiff_fst.comp (hflow_cd.comp harg_cd)
  have hfx_cd : ContDiff ℝ (m + 1) (fun p : E × U ↦ fderiv ℝ (fun x ↦ f x p.2) p.1) :=
    contDiff_fderiv_x hf_cd
  have hadj_cd : ContDiff ℝ (m + 1)
      (fun z : ℝ × E × E × U ↦
        (fderiv ℝ (fun x' ↦ f x' z.2.2.2)
          (TauCeti.flowOfLipschitz _ hv_lip z.1 (z.2.1, z.2.2.2)).1).adjoint) :=
    (contDiff_adjoint_clm.of_le le_top).comp (hfx_cd.comp (hxt_cd.prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  have hlam_cd : ContDiff ℝ (m + 1) (fun z : ℝ × E × E × U ↦ z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hχ : ContDiff ℝ (m + 1)
      (fun z : ℝ × E × E × U ↦
        radiusBump (1 / 2 : ℝ) (1 / 2) z.1 * radiusBump x₀ R_x z.2.1 *
          radiusBump lam₀ R_lam z.2.2.1 * radiusBump u₀ R_u z.2.2.2) := by
    have h1 : ContDiff ℝ (m + 1 : ℕ∞) (fun z : ℝ × E × E × U ↦
        radiusBump (1 / 2 : ℝ) (1 / 2) z.1) :=
      (radiusBump_contDiff (1 / 2 : ℝ) (1 / 2)).comp contDiff_fst
    have h2 : ContDiff ℝ (m + 1 : ℕ∞) (fun z : ℝ × E × E × U ↦ radiusBump x₀ R_x z.2.1) :=
      (radiusBump_contDiff x₀ R_x).comp (contDiff_fst.comp contDiff_snd)
    have h3 : ContDiff ℝ (m + 1 : ℕ∞) (fun z : ℝ × E × E × U ↦ radiusBump lam₀ R_lam z.2.2.1) :=
      (radiusBump_contDiff lam₀ R_lam).comp hlam_cd
    have h4 : ContDiff ℝ (m + 1 : ℕ∞) (fun z : ℝ × E × E × U ↦ radiusBump u₀ R_u z.2.2.2) :=
      (radiusBump_contDiff u₀ R_u).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact_mod_cast ((h1.mul h2).mul h3).mul h4
  have h3rd : ContDiff ℝ (m + 1)
      (fun z : ℝ × E × E × U ↦
        -(radiusBump (1 / 2 : ℝ) (1 / 2) z.1 * radiusBump x₀ R_x z.2.1 *
          radiusBump lam₀ R_lam z.2.2.1 * radiusBump u₀ R_u z.2.2.2) •
          (fderiv ℝ (fun x' ↦ f x' z.2.2.2)
            (TauCeti.flowOfLipschitz _ hv_lip z.1 (z.2.1, z.2.2.2)).1).adjoint z.2.2.1) :=
    hχ.neg.smul (hadj_cd.clm_apply hlam_cd)
  exact hχ.prodMk (contDiff_const.prodMk (h3rd.prodMk contDiff_const))

/-- Compact support of `adjointCutoffField`. -/
theorem adjointCutoffField_hasCompactSupport {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ lam₀ : E) (u₀ : U) (R_x R_lam R_u : ℝ) (f : E → U → E)
    {K_fwd : NNReal} (hv_lip : LipschitzWith K_fwd (forwardCutoffField x₀ u₀ R_x R_u f)) :
    HasCompactSupport (adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip) := by
  have hS : IsCompact
      ((Metric.closedBall (1 / 2 : ℝ) (5 / 2)) ×ˢ
        ((Metric.closedBall x₀ (max R_x 0 + 2)) ×ˢ
          ((Metric.closedBall lam₀ (max R_lam 0 + 2)) ×ˢ
            (Metric.closedBall u₀ (max R_u 0 + 2))))) :=
    (isCompact_closedBall (1 / 2 : ℝ) (5 / 2)).prod
      ((isCompact_closedBall x₀ (max R_x 0 + 2)).prod
        ((isCompact_closedBall lam₀ (max R_lam 0 + 2)).prod
          (isCompact_closedBall u₀ (max R_u 0 + 2))))
  refine HasCompactSupport.intro hS fun z hz ↦ ?_
  simp only [Set.mem_prod, Metric.mem_closedBall, not_and_or, not_le] at hz
  have hχ0 : radiusBump (1 / 2 : ℝ) (1 / 2) z.1 * radiusBump x₀ R_x z.2.1 *
      radiusBump lam₀ R_lam z.2.2.1 * radiusBump u₀ R_u z.2.2.2 = 0 := by
    rcases hz with h1 | h2 | h3 | h4
    · have h1' : max (1 / 2 : ℝ) 0 + 2 ≤ dist z.1 (1 / 2) := by
        rw [max_eq_left (by norm_num)]; linarith
      rw [radiusBump_eq_zero h1', zero_mul, zero_mul, zero_mul]
    · rw [radiusBump_eq_zero h2.le, mul_zero, zero_mul, zero_mul]
    · rw [radiusBump_eq_zero h3.le, mul_zero, zero_mul]
    · rw [radiusBump_eq_zero h4.le, mul_zero]
  rw [adjointCutoffField_apply]
  dsimp only
  rw [hχ0, neg_zero, zero_smul]
  rfl

/-- Exact backward flow agreement for `adjointCutoffField` along an ODE/adjoint trajectory pair on
`[tk, tk1]` (`tk1 = tk + hk`, `0 < hk ≤ 1`) for `σ ∈ [-hk, 0]`. -/
theorem flowOfLipschitz_adjointCutoffField_eq_exact {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {x₀ lam₀ : E} {u₀ : U} {R_x R_lam R_u : ℝ} {f : E → U → E}
    {K_fwd K_adj : NNReal}
    (hv_lip : LipschitzWith K_fwd (forwardCutoffField x₀ u₀ R_x R_u f))
    (hg_lip : LipschitzWith K_adj (adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip))
    {tk tk1 hk : ℝ} (hhk_pos : 0 < hk) (hhk_one : hk ≤ 1) (htk : tk1 = tk + hk)
    {w : U} (hw : w ∈ Metric.closedBall u₀ R_u)
    {xExact lamExact : ℝ → E}
    (hx_mem : ∀ τ ∈ Set.Icc tk tk1, xExact τ ∈ Metric.closedBall x₀ R_x)
    (hx_ode : ∀ τ ∈ Set.Icc tk tk1,
      HasDerivWithinAt xExact (f (xExact τ) w) (Set.Icc tk tk1) τ)
    (hlam_mem : ∀ τ ∈ Set.Icc tk tk1, lamExact τ ∈ Metric.closedBall lam₀ R_lam)
    (hlam_ode : ∀ τ ∈ Set.Icc tk tk1,
      HasDerivWithinAt lamExact
        (-(fderiv ℝ (fun x ↦ f x w) (xExact τ)).adjoint (lamExact τ)) (Set.Icc tk tk1) τ)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (-hk) 0) :
    TauCeti.flowOfLipschitz _ hg_lip σ (hk, xExact tk, lamExact tk1, w) =
      (hk + σ, xExact tk, lamExact (tk1 + σ), w) := by
  let γ : ℝ → ℝ × E × E × U := fun s ↦ (hk + s, xExact tk, lamExact (tk1 + s), w)
  have hmaps : Set.MapsTo (fun s : ℝ ↦ tk1 + s) (Set.uIcc 0 (-hk)) (Set.Icc tk tk1) := by
    intro s hs
    rw [Set.uIcc_of_ge (by linarith)] at hs
    exact ⟨by linarith [htk, hs.1], by linarith [hs.2]⟩
  have hγ : IsIntegralCurveOn γ
      (fun _ z ↦ adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip z) (Set.uIcc 0 (-hk)) := by
    intro s hs
    have hs' : s ∈ Set.Icc (-hk) 0 := by rwa [Set.uIcc_of_ge (by linarith)] at hs
    have hts : tk1 + s ∈ Set.Icc tk tk1 := hmaps hs
    have hfl : (TauCeti.flowOfLipschitz _ hv_lip (hk + s) (xExact tk, w)).1 =
        xExact (tk1 + s) := by
      have hdiff : tk1 + s - tk = hk + s := by linarith [htk]
      rw [← hdiff]
      have hfl0 := flowOfLipschitz_forwardCutoffField_eq_exact hv_lip
        ⟨le_rfl, (htk ▸ le_of_lt (by linarith))⟩ hts
        (fun τ hτ ↦ Metric.closedBall_subset_closedBall
          (by linarith [le_max_left R_x 0]) (hx_mem τ hτ))
        (Metric.closedBall_subset_closedBall (by linarith [le_max_left R_u 0]) hw)
        hx_ode
      exact congrArg Prod.fst hfl0
    have hgeq : adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip (γ s) =
        (1, 0, -(fderiv ℝ (fun x' ↦ f x' w)
          (xExact (tk1 + s))).adjoint (lamExact (tk1 + s)), 0) := by
      have h1 : hk + s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith [hs'.2, hhk_one]⟩
      have h2 : xExact tk ∈ Metric.closedBall x₀ (max R_x 0 + 1) :=
        Metric.closedBall_subset_closedBall (by linarith [le_max_left R_x 0])
          (hx_mem tk ⟨le_rfl, (htk ▸ le_of_lt (by linarith))⟩)
      have h3 : lamExact (tk1 + s) ∈ Metric.closedBall lam₀ (max R_lam 0 + 1) :=
        Metric.closedBall_subset_closedBall (by linarith [le_max_left R_lam 0]) (hlam_mem _ hts)
      have h4 : w ∈ Metric.closedBall u₀ (max R_u 0 + 1) :=
        Metric.closedBall_subset_closedBall (by linarith [le_max_left R_u 0]) hw
      have htmp := adjointCutoffField_eq hv_lip h1 h2 h3 h4
      dsimp only [γ]
      rwa [hfl] at htmp
    dsimp only
    rw [hgeq]
    have hd1 : HasDerivWithinAt (fun u : ℝ ↦ hk + u) 1 (Set.uIcc 0 (-hk)) s :=
      ((hasDerivAt_id s).const_add hk).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun _ : ℝ ↦ xExact tk) 0 (Set.uIcc 0 (-hk)) s :=
      hasDerivWithinAt_const s _ _
    have hd3 : HasDerivWithinAt (fun u : ℝ ↦ lamExact (tk1 + u))
        (-(fderiv ℝ (fun x' ↦ f x' w) (xExact (tk1 + s))).adjoint (lamExact (tk1 + s)))
        (Set.uIcc 0 (-hk)) s := by
      have hadd : HasDerivWithinAt (fun u : ℝ ↦ tk1 + u) 1 (Set.uIcc 0 (-hk)) s :=
        ((hasDerivAt_id s).const_add tk1).hasDerivWithinAt
      have hs0 := (hlam_ode _ hts).scomp s hadd hmaps
      rwa [one_smul] at hs0
    have hd4 : HasDerivWithinAt (fun _ : ℝ ↦ w) 0 (Set.uIcc 0 (-hk)) s :=
      hasDerivWithinAt_const s _ _
    exact hd1.prodMk (hd2.prodMk (hd3.prodMk hd4))
  have hsub : Set.uIcc 0 σ ⊆ Set.uIcc 0 (-hk) := by
    rw [Set.uIcc_of_ge hσ.2, Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc hσ.1 le_rfl
  have hflow := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hg_lip hγ hsub
  simpa [γ] using hflow.symm

end AdjointCutoffFlow

/-! ### 3. Discrete Adjoint Local and Global Error Bounds -/

section AdjointGlobalError

private lemma backward_gronwall_bound {E : Type*} [NormedAddCommGroup E]
    {K p : ℕ} {t h : ℕ → ℝ} {y x : ℕ → E} {Λ_adj C_loc hm : ℝ}
    (hΛ : 0 ≤ Λ_adj) (hC : 0 ≤ C_loc) (hhm : 0 ≤ hm)
    (hh_pos : ∀ j < K, 0 < h j) (hh_le : ∀ j < K, h j ≤ hm)
    (ht_step : ∀ j < K, t (j + 1) = t j + h j)
    (hyK : y K = x K)
    (hstep : ∀ j < K,
      ‖y j - x j‖ ≤ (1 + h j * Λ_adj) * ‖y (j + 1) - x (j + 1)‖ + C_loc * h j * hm ^ p)
    {k : ℕ} (hk : k ≤ K) :
    ‖y k - x k‖ ≤ C_loc * Real.exp (Λ_adj * (t K - t 0)) * (t K - t 0) * hm ^ p := by
  have ht_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ K → t a ≤ t b := by
    intro a b hab hb
    induction b with
    | zero => cases Nat.le_zero.mp hab; exact le_rfl
    | succ r ihr =>
      rcases hab.eq_or_lt with rfl | hlt
      · exact le_rfl
      · rw [ht_step r (by omega)]; linarith [ihr (by omega) (by omega), hh_pos r (by omega)]
  let tRev : ℕ → ℝ := fun m ↦ -(t (K - m))
  let hRev : ℕ → ℝ := fun m ↦ h (K - 1 - m)
  let yRev : ℕ → E := fun m ↦ y (K - m)
  let xRev : ℕ → E := fun m ↦ x (K - m)
  let dRev : ℕ → ℝ := fun m ↦ C_loc * hRev m * hm ^ p
  have hmain := ButcherTableau.norm_grid_sub_le_of_local_error_zero_init
    (t := tRev) (h := hRev) (d := dRev) (y := yRev) (x := xRev) (K := K - k) (p := p)
    hΛ hC hhm
    (fun m hm' ↦ (hh_pos _ (by omega)).le)
    (fun m hm' ↦ hh_le _ (by omega))
    (fun m hm' ↦ by
      dsimp only [tRev, hRev]
      have hsub : K - (m + 1) = K - 1 - m := by omega
      have hidx : K - m = (K - 1 - m) + 1 := by omega
      rw [hsub, hidx, ht_step (K - 1 - m) (by omega)]
      ring)
    (fun m hm' ↦ mul_nonneg (mul_nonneg hC (hh_pos _ (by omega)).le) (pow_nonneg hhm p))
    (by simp [yRev, xRev, hyK])
    (fun m hm' ↦ by
      dsimp only [yRev, xRev, dRev, hRev]
      have hsub : K - (m + 1) = K - 1 - m := by omega
      have hidx : K - m = (K - 1 - m) + 1 := by omega
      rw [hsub, hidx]
      exact hstep (K - 1 - m) (by omega))
    (fun _ _ ↦ le_rfl)
  have hdiff : tRev (K - k) - tRev 0 = t K - t k := by
    simp only [tRev, Nat.sub_zero, show K - (K - k) = k by omega]
    ring
  have hy_eq : yRev (K - k) = y k := by simp [yRev, show K - (K - k) = k by omega]
  have hx_eq : xRev (K - k) = x k := by simp [xRev, show K - (K - k) = k by omega]
  rw [hy_eq, hx_eq, hdiff] at hmain
  have htk0 : t K - t k ≤ t K - t 0 := by linarith [ht_mono (Nat.zero_le k) hk]
  have htk_nn : 0 ≤ t K - t k := by linarith [ht_mono hk le_rfl]
  refine hmain.trans ?_
  have hexp : Real.exp (Λ_adj * (t K - t k)) ≤ Real.exp (Λ_adj * (t K - t 0)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htk0 hΛ)
  gcongr

private lemma adjoint_local_step_and_pert_error {s p pBar q : ℕ} {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (T : ButcherTableau s) (hCBar1 : T.adjointTableau.IsNodeConsistent)
    (hnodes : ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1)
    {f : E → U → E} {x₀ lam₀ : E} {u₀ : U} {R_x R_lam R_u M_fx L_fx C_s C_step B_lam : ℝ}
    {K_fwd K_adj : NNReal}
    (hv_lip : LipschitzWith K_fwd (forwardCutoffField x₀ u₀ R_x R_u f))
    (hg_lip : LipschitzWith K_adj (adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip))
    (hM_fx : 0 ≤ M_fx) (hL_fx : 0 ≤ L_fx) (hCs : 0 ≤ C_s) (hC_step_nn : 0 ≤ C_step)
    (hB_lam : 0 ≤ B_lam)
    (hfx_bd : ∀ x ∈ Metric.closedBall x₀ (max R_x 0 + C_s), ∀ w ∈ Metric.closedBall u₀ R_u,
      ‖fderiv ℝ (fun x' ↦ f x' w) x‖ ≤ M_fx)
    (hfx_lip : ∀ x y : E,
      x ∈ Metric.closedBall x₀ (max R_x 0 + C_s) →
      y ∈ Metric.closedBall x₀ (max R_x 0 + C_s) →
      ∀ w ∈ Metric.closedBall u₀ R_u,
      ‖fderiv ℝ (fun x' ↦ f x' w) x - fderiv ℝ (fun x' ↦ f x' w) y‖ ≤ L_fx * ‖x - y‖)
    (hC_step : ∀ z ∈ Metric.closedBall ((0 : ℝ), x₀, lam₀, u₀)
        (max 1 (max (max R_x 0) (max (max R_lam 0) (max R_u 0)))),
      ∀ h : ℝ, |h| ≤ 1 → |h| * T.adjointTableau.rowSumNorm * (K_adj : ℝ) ≤ 1 / 2 →
      ∀ Z : Fin s → ℝ × E × E × U,
      T.adjointTableau.IsStageSolution (adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip)
        h z Z →
      ‖T.adjointTableau.stageOut (adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip) h z Z -
        TauCeti.flowOfLipschitz _ hg_lip h z‖ ≤ C_step * |h| ^ (pBar + 1))
    {tk tk1 hk hm : ℝ} {uk : U} {xExact lamExact : ℝ → E}
    {xSk1 : Fin s → E} {lamGrid_k1 lamGrid_k : E} {lamStages_k Y_nom Y_p : Fin s → E}
    (hhm : 0 ≤ hm) (hhm_one : hm ≤ 1)
    (hhk_pos : 0 < hk) (hhk_hm : hk ≤ hm) (htk_step : tk1 = tk + hk)
    (hhk_fx : |hk| * T.adjointTableau.rowSumNorm * M_fx ≤ 1 / 2)
    (hhk_adj : |hk| * T.adjointTableau.rowSumNorm * (K_adj : ℝ) ≤ 1 / 2)
    (hhk_lam : 2 * |hk| * T.adjointTableau.rowSumNorm * M_fx * B_lam ≤ 1)
    (huk : uk ∈ Metric.closedBall u₀ R_u)
    (hx_sub : ∀ τ ∈ Set.Icc tk tk1, xExact τ ∈ Metric.closedBall x₀ R_x)
    (hx_ode : ∀ τ ∈ Set.Icc tk tk1,
      HasDerivWithinAt xExact (f (xExact τ) uk) (Set.Icc tk tk1) τ)
    (hlam_sub : ∀ τ ∈ Set.Icc tk tk1, lamExact τ ∈ Metric.closedBall lam₀ R_lam)
    (hlam_ode : ∀ τ ∈ Set.Icc tk tk1,
      HasDerivWithinAt lamExact
        (-(fderiv ℝ (fun x' ↦ f x' uk) (xExact τ)).adjoint (lamExact τ)) (Set.Icc tk tk1) τ)
    (hBlam_tk1 : ‖lamExact tk1‖ ≤ B_lam)
    (hx_stg : ∀ j : Fin s, ‖xSk1 j - xExact (tk + hk * T.nodes j)‖ ≤ C_s * hm ^ (min p (q + 1)))
    (hY_nom : ∀ i : Fin s, Y_nom i = lamExact tk1 + hk • ∑ j : Fin s,
      T.adjointTableau.matrix i j •
        (fderiv ℝ (fun x' ↦ f x' uk) (xExact (tk + hk * T.nodes j))).adjoint (Y_nom j))
    (hY_p : ∀ i : Fin s, Y_p i = lamExact tk1 + hk • ∑ j : Fin s,
      T.adjointTableau.matrix i j •
        (fderiv ℝ (fun x' ↦ f x' uk) (xSk1 j)).adjoint (Y_p j))
    (hlam_stg : ∀ i : Fin s, lamStages_k i = lamGrid_k1 + hk • ∑ j : Fin s,
      T.adjointTableau.matrix i j •
        (fderiv ℝ (fun x' ↦ f x' uk) (xSk1 j)).adjoint (lamStages_k j))
    (hlam_k : lamGrid_k = lamGrid_k1 + hk • ∑ i : Fin s,
      T.adjointTableau.weights i •
        (fderiv ℝ (fun x' ↦ f x' uk) (xSk1 i)).adjoint (lamStages_k i)) :
    let lamOut_p := lamExact tk1 + hk • ∑ i : Fin s,
      T.adjointTableau.weights i • (fderiv ℝ (fun x' ↦ f x' uk) (xSk1 i)).adjoint (Y_p i);
    let C_loc := C_step + 4 * T.adjointTableau.weightNorm * L_fx * C_s * B_lam;
    ‖lamOut_p - lamExact tk‖ ≤ C_loc * hk * hm ^ (min pBar (min p (q + 1))) ∧
      ‖lamGrid_k - lamExact tk‖ ≤
        (1 + hk * (2 * T.adjointTableau.weightNorm * M_fx)) * ‖lamGrid_k1 - lamExact tk1‖ +
          C_loc * hk * hm ^ (min pBar (min p (q + 1))) ∧
      ‖lamStages_k - Y_nom‖ ≤ 2 * ‖lamGrid_k1 - lamExact tk1‖ +
        (4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) * hm ^ (min p (q + 1) + 1) := by
  intro lamOut_p C_loc
  have hhk_one : hk ≤ 1 := hhk_hm.trans hhm_one
  have htk_le : tk ≤ tk1 := htk_step ▸ le_of_lt (by linarith)
  let fx_nom : Fin s → (E →L[ℝ] E) :=
    fun j ↦ (fderiv ℝ (fun x' ↦ f x' uk) (xExact (tk + hk * T.nodes j))).adjoint
  let fx_p : Fin s → (E →L[ℝ] E) :=
    fun j ↦ (fderiv ℝ (fun x' ↦ f x' uk) (xSk1 j)).adjoint
  have hnodes_mem : ∀ j : Fin s, tk + hk * T.nodes j ∈ Set.Icc tk tk1 := fun j ↦ by
    rw [htk_step]; have hj := hnodes j
    exact ⟨by nlinarith [hj.1, hhk_pos], by nlinarith [hj.2, hhk_pos]⟩
  have hx_nom_mem : ∀ j : Fin s,
      xExact (tk + hk * T.nodes j) ∈ Metric.closedBall x₀ (max R_x 0 + C_s) := fun j ↦
    Metric.closedBall_subset_closedBall (by linarith [le_max_left R_x 0]) (hx_sub _ (hnodes_mem j))
  have hx_p_mem : ∀ j : Fin s,
      xSk1 j ∈ Metric.closedBall x₀ (max R_x 0 + C_s) := fun j ↦ by
    have hst := hx_stg j
    have hpow : hm ^ (min p (q + 1)) ≤ 1 := pow_le_one₀ hhm hhm_one
    have h1 : ‖xSk1 j - xExact (tk + hk * T.nodes j)‖ ≤ C_s :=
      hst.trans (mul_le_of_le_one_right hCs hpow)
    have hx_ex := hx_sub _ (hnodes_mem j)
    rw [Metric.mem_closedBall, dist_eq_norm] at hx_ex ⊢
    calc ‖xSk1 j - x₀‖ = ‖(xSk1 j - xExact (tk + hk * T.nodes j)) +
          (xExact (tk + hk * T.nodes j) - x₀)‖ := by abel_nf
      _ ≤ ‖xSk1 j - xExact (tk + hk * T.nodes j)‖ + ‖xExact (tk + hk * T.nodes j) - x₀‖ :=
          norm_add_le _ _
      _ ≤ C_s + R_x := add_le_add h1 hx_ex
      _ ≤ max R_x 0 + C_s := by linarith [le_max_left R_x 0]
  have hfx_nom_bd : ∀ j : Fin s, ‖fx_nom j‖ ≤ M_fx := fun j ↦ by
    dsimp only [fx_nom]; rw [LinearIsometryEquiv.norm_map]; exact hfx_bd _ (hx_nom_mem j) uk huk
  have hfx_p_bd : ∀ j : Fin s, ‖fx_p j‖ ≤ M_fx := fun j ↦ by
    dsimp only [fx_p]; rw [LinearIsometryEquiv.norm_map]; exact hfx_bd _ (hx_p_mem j) uk huk
  have hY_nom_bd : ‖Y_nom‖ ≤ 2 * B_lam :=
    (norm_linearStage_le T.adjointTableau hM_fx hfx_nom_bd hhk_fx hY_nom).trans (by gcongr)
  have hY_nom_mem : ∀ j : Fin s, Y_nom j ∈ Metric.closedBall lam₀ (max R_lam 0 + 1) := fun j ↦ by
    have hdiff : Y_nom j - lamExact tk1 =
        hk • ∑ l : Fin s, T.adjointTableau.matrix j l • fx_nom l (Y_nom l) := by
      rw [hY_nom j, add_sub_cancel_left]
    have hsum : ‖∑ l : Fin s, T.adjointTableau.matrix j l • fx_nom l (Y_nom l)‖ ≤
        T.adjointTableau.rowSumNorm * (M_fx * ‖Y_nom‖) := by
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_smul, Real.norm_eq_abs]
      calc ∑ l : Fin s, |T.adjointTableau.matrix j l| * ‖fx_nom l (Y_nom l)‖
          ≤ ∑ l : Fin s, |T.adjointTableau.matrix j l| * (M_fx * ‖Y_nom‖) := by
            refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (ContinuousLinearMap.le_opNorm (fx_nom l) _).trans
              (mul_le_mul (hfx_nom_bd l) (norm_le_pi_norm Y_nom l) (norm_nonneg _) hM_fx)
        _ = (∑ l : Fin s, |T.adjointTableau.matrix j l|) * (M_fx * ‖Y_nom‖) := by
            rw [← Finset.sum_mul]
        _ ≤ T.adjointTableau.rowSumNorm * (M_fx * ‖Y_nom‖) :=
            mul_le_mul_of_nonneg_right (T.adjointTableau.sum_abs_matrix_le_rowSumNorm j)
              (by positivity)
    have hle1 : ‖Y_nom j - lamExact tk1‖ ≤ 1 := by
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      calc |hk| * ‖∑ l : Fin s, T.adjointTableau.matrix j l • fx_nom l (Y_nom l)‖
          ≤ |hk| * (T.adjointTableau.rowSumNorm * (M_fx * ‖Y_nom‖)) :=
            mul_le_mul_of_nonneg_left hsum (abs_nonneg hk)
        _ ≤ |hk| * (T.adjointTableau.rowSumNorm * (M_fx * (2 * B_lam))) := by
            have := T.adjointTableau.rowSumNorm_nonneg; gcongr
        _ = 2 * |hk| * T.adjointTableau.rowSumNorm * M_fx * B_lam := by ring
        _ ≤ 1 := hhk_lam
    have hlam1 := hlam_sub tk1 ⟨htk_le, le_rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hlam1 ⊢
    calc ‖Y_nom j - lam₀‖ = ‖(Y_nom j - lamExact tk1) + (lamExact tk1 - lam₀)‖ := by abel_nf
      _ ≤ ‖Y_nom j - lamExact tk1‖ + ‖lamExact tk1 - lam₀‖ := norm_add_le _ _
      _ ≤ 1 + R_lam := add_le_add hle1 hlam1
      _ ≤ max R_lam 0 + 1 := by linarith [le_max_left R_lam 0]
  let pt_nom : ℝ × E × E × U := (hk, xExact tk, lamExact tk1, uk)
  let Z : Fin s → ℝ × E × E × U :=
    fun j ↦ (hk + (-hk) * T.adjointTableau.nodes j, xExact tk, Y_nom j, uk)
  have hG_Z : ∀ j : Fin s,
      adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip (Z j) =
        (1, 0, -(fx_nom j (Y_nom j)), 0) := fun j ↦ by
    have htime : hk + (-hk) * T.adjointTableau.nodes j = hk * T.nodes j := by
      rw [ButcherTableau.adjointTableau_nodes_apply]; ring
    have hs_mem : hk + (-hk) * T.adjointTableau.nodes j ∈ Set.Icc (0 : ℝ) 1 := by
      rw [htime]
      have hj := hnodes j
      exact ⟨mul_nonneg hhk_pos.le hj.1, by nlinarith [hj.2, hhk_one]⟩
    have hx_tk_mem : xExact tk ∈ Metric.closedBall x₀ (max R_x 0 + 1) :=
      Metric.closedBall_subset_closedBall (by linarith [le_max_left R_x 0])
        (hx_sub tk ⟨le_rfl, htk_le⟩)
    have hu_mem : uk ∈ Metric.closedBall u₀ (max R_u 0 + 1) :=
      Metric.closedBall_subset_closedBall (by linarith [le_max_left R_u 0]) huk
    have heq := adjointCutoffField_eq hv_lip hs_mem hx_tk_mem (hY_nom_mem j) hu_mem
    have hfl : (TauCeti.flowOfLipschitz _ hv_lip (hk + (-hk) * T.adjointTableau.nodes j)
        (xExact tk, uk)).1 = xExact (tk + hk * T.nodes j) := by
      rw [htime]
      have hfl0 := congrArg Prod.fst (flowOfLipschitz_forwardCutoffField_eq_exact hv_lip
        ⟨le_rfl, htk_le⟩ (hnodes_mem j)
        (fun τ hτ ↦ Metric.closedBall_subset_closedBall
          (by linarith [le_max_left R_x 0]) (hx_sub τ hτ))
        hu_mem hx_ode)
      have hdiff : tk + hk * T.nodes j - tk = hk * T.nodes j := by ring
      dsimp only at hfl0
      rwa [hdiff] at hfl0
    dsimp only [Z, fx_nom]
    rwa [hfl] at heq
  have hZ_sol : T.adjointTableau.IsStageSolution
      (adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip) (-hk) pt_nom Z := by
    rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    have hnc := ButcherTableau.isNodeConsistent_iff.mp hCBar1 i
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sum, Prod.snd_sum, hG_Z]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Z, pt_nom, smul_eq_mul, mul_one]
      rw [← hnc]
    · simp [Z, pt_nom]
    · simp only [Z, pt_nom, smul_neg, Finset.sum_neg_distrib, neg_smul, neg_neg]
      exact (hY_nom i).symm
    · simp [Z, pt_nom]
  have hpt_mem : pt_nom ∈ Metric.closedBall ((0 : ℝ), x₀, lam₀, u₀)
      (max 1 (max (max R_x 0) (max (max R_lam 0) (max R_u 0)))) := by
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq,
      max_le_iff, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos hhk_pos]
      exact hhk_one.trans (le_max_left _ _)
    · have hxt := hx_sub tk ⟨le_rfl, htk_le⟩
      rw [Metric.mem_closedBall] at hxt
      exact hxt.trans ((le_max_left R_x 0).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · have hlt := hlam_sub tk1 ⟨htk_le, le_rfl⟩
      rw [Metric.mem_closedBall] at hlt
      exact hlt.trans ((le_max_left R_lam 0).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    · rw [Metric.mem_closedBall] at huk
      exact huk.trans ((le_max_left R_u 0).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hstep_bd := hC_step pt_nom hpt_mem (-hk) (by rwa [abs_neg, abs_of_pos hhk_pos])
    (by rwa [abs_neg]) Z hZ_sol
  have hflow_ex : TauCeti.flowOfLipschitz _ hg_lip (-hk) pt_nom =
      (0, xExact tk, lamExact tk, uk) := by
    have hfl := flowOfLipschitz_adjointCutoffField_eq_exact hv_lip hg_lip hhk_pos hhk_one
      htk_step huk hx_sub hx_ode hlam_sub hlam_ode ⟨le_rfl, by linarith⟩
    simpa [pt_nom, htk_step] using hfl
  let lamOut_nom : E := lamExact tk1 + hk • ∑ i : Fin s,
    T.adjointTableau.weights i • fx_nom i (Y_nom i)
  have hout_eq :
      (T.adjointTableau.stageOut
        (adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip) (-hk) pt_nom Z).2.2.1 =
        lamOut_nom := by
    rw [ButcherTableau.stageOut_apply]
    dsimp only [pt_nom, lamOut_nom]
    simp_rw [hG_Z]
    simp [Prod.snd_sum, Prod.fst_sum]
  have hnom_loc : ‖lamOut_nom - lamExact tk‖ ≤ C_step * hk * hm ^ pBar := by
    have h3 := ((norm_fst_le _).trans (norm_snd_le _)).trans (norm_snd_le _) |>.trans hstep_bd
    rw [Prod.snd_sub, Prod.snd_sub, Prod.fst_sub, hout_eq, hflow_ex] at h3
    simp only [abs_neg, abs_of_pos hhk_pos] at h3
    refine h3.trans ?_
    rw [pow_succ', ← mul_assoc]
    have hp : hk ^ pBar ≤ hm ^ pBar := pow_le_pow_left₀ hhk_pos.le hhk_hm pBar
    exact mul_le_mul_of_nonneg_left hp (mul_nonneg hC_step_nn hhk_pos.le)
  have hδA_bd : ∀ j : Fin s, ‖fx_p j - fx_nom j‖ ≤ L_fx * C_s * hm ^ (min p (q + 1)) := by
    intro j
    have heq : fx_p j - fx_nom j =
        (fderiv ℝ (fun x' ↦ f x' uk) (xSk1 j) -
          fderiv ℝ (fun x' ↦ f x' uk) (xExact (tk + hk * T.nodes j))).adjoint := by
      simp [fx_p, fx_nom, map_sub]
    rw [heq, LinearIsometryEquiv.norm_map]
    refine (hfx_lip _ _ (hx_p_mem j) (hx_nom_mem j) uk huk).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx_stg j) hL_fx
  have hδA0 : 0 ≤ L_fx * C_s * hm ^ (min p (q + 1)) := by positivity
  have hpert_loc := (norm_linearStage_sub_le T.adjointTableau hM_fx hδA0 hfx_p_bd hhk_fx
    hδA_bd hY_nom hY_p).2
  rw [sub_self, norm_zero, mul_zero, zero_add, abs_of_pos hhk_pos] at hpert_loc
  have hpert_loc' : ‖lamOut_p - lamOut_nom‖ ≤
      4 * T.adjointTableau.weightNorm * L_fx * C_s * B_lam * hk * hm ^ (min p (q + 1)) := by
    refine hpert_loc.trans ?_
    have hwn := T.adjointTableau.weightNorm_nonneg
    calc 2 * hk * T.adjointTableau.weightNorm * (L_fx * C_s * hm ^ min p (q + 1)) * ‖Y_nom‖
        ≤ 2 * hk * T.adjointTableau.weightNorm * (L_fx * C_s * hm ^ min p (q + 1)) *
            (2 * B_lam) := by gcongr
      _ = 4 * T.adjointTableau.weightNorm * L_fx * C_s * B_lam * hk * hm ^ min p (q + 1) := by
            ring
  have hp_min1 : hm ^ pBar ≤ hm ^ (min pBar (min p (q + 1))) :=
    pow_le_pow_of_le_one hhm hhm_one (min_le_left _ _)
  have hp_min2 : hm ^ (min p (q + 1)) ≤ hm ^ (min pBar (min p (q + 1))) :=
    pow_le_pow_of_le_one hhm hhm_one (min_le_right _ _)
  have hwn := T.adjointTableau.weightNorm_nonneg
  have hloc_p : ‖lamOut_p - lamExact tk‖ ≤
      C_loc * hk * hm ^ (min pBar (min p (q + 1))) := by
    calc ‖lamOut_p - lamExact tk‖
        ≤ ‖lamOut_p - lamOut_nom‖ + ‖lamOut_nom - lamExact tk‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 4 * T.adjointTableau.weightNorm * L_fx * C_s * B_lam * hk * hm ^ (min p (q + 1)) +
            C_step * hk * hm ^ pBar := add_le_add hpert_loc' hnom_loc
      _ ≤ 4 * T.adjointTableau.weightNorm * L_fx * C_s * B_lam * hk *
            hm ^ (min pBar (min p (q + 1))) +
            C_step * hk * hm ^ (min pBar (min p (q + 1))) := by gcongr
      _ = C_loc * hk * hm ^ (min pBar (min p (q + 1))) := by dsimp only [C_loc]; ring
  have hzero : ∀ j : Fin s, ‖fx_p j - fx_p j‖ ≤ (0 : ℝ) := fun j ↦ by simp
  have hpert_step := (norm_linearStage_sub_le T.adjointTableau hM_fx le_rfl hfx_p_bd hhk_fx
    hzero hY_p hlam_stg).2
  rw [← hlam_k] at hpert_step
  simp only [mul_zero, zero_mul, add_zero, abs_of_pos hhk_pos] at hpert_step
  have hgron : ‖lamGrid_k - lamExact tk‖ ≤
      (1 + hk * (2 * T.adjointTableau.weightNorm * M_fx)) * ‖lamGrid_k1 - lamExact tk1‖ +
        C_loc * hk * hm ^ (min pBar (min p (q + 1))) := by
    calc ‖lamGrid_k - lamExact tk‖
        ≤ ‖lamGrid_k - lamOut_p‖ + ‖lamOut_p - lamExact tk‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1 + 2 * hk * T.adjointTableau.weightNorm * M_fx) * ‖lamGrid_k1 - lamExact tk1‖ +
            C_loc * hk * hm ^ (min pBar (min p (q + 1))) := add_le_add hpert_step hloc_p
      _ = (1 + hk * (2 * T.adjointTableau.weightNorm * M_fx)) * ‖lamGrid_k1 - lamExact tk1‖ +
            C_loc * hk * hm ^ (min pBar (min p (q + 1))) := by ring
  have hpert_stg := (norm_linearStage_sub_le T.adjointTableau hM_fx hδA0 hfx_p_bd hhk_fx
    hδA_bd hY_nom hlam_stg).1
  have hstg_bd : ‖lamStages_k - Y_nom‖ ≤ 2 * ‖lamGrid_k1 - lamExact tk1‖ +
      (4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) * hm ^ (min p (q + 1) + 1) := by
    refine hpert_stg.trans ?_
    have hr := T.adjointTableau.rowSumNorm_nonneg
    rw [abs_of_pos hhk_pos]
    calc 2 * ‖lamGrid_k1 - lamExact tk1‖ +
          2 * hk * T.adjointTableau.rowSumNorm * (L_fx * C_s * hm ^ (min p (q + 1))) * ‖Y_nom‖
        ≤ 2 * ‖lamGrid_k1 - lamExact tk1‖ +
            2 * hm * T.adjointTableau.rowSumNorm *
              (L_fx * C_s * hm ^ (min p (q + 1))) * (2 * B_lam) := by gcongr
      _ = 2 * ‖lamGrid_k1 - lamExact tk1‖ +
            (4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) * hm ^ (min p (q + 1) + 1) := by
          rw [pow_succ']; ring
  exact ⟨hloc_p, hgron, hstg_bd⟩

private lemma adjoint_stage_step_error {s p pBar q qBar : ℕ} {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (T : ButcherTableau s) (hqBar : 1 ≤ qBar) (hCBar : T.adjointTableau.HasStageOrder qBar)
    (hnodes : ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1)
    {f : E → U → E} {x₀ lam₀ : E} {u₀ : U} {R_x R_lam R_u M_fx L_fx C_s C_lam B_lam M_dlam : ℝ}
    {K_fwd K_adj : NNReal}
    (hv_lip : LipschitzWith K_fwd (forwardCutoffField x₀ u₀ R_x R_u f))
    (hg_lip : LipschitzWith K_adj (adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip))
    (hH_lam_cd : ContDiff ℝ (qBar + 1)
      (fun pt : ℝ × (ℝ × E × E × U) ↦ (TauCeti.flowOfLipschitz _ hg_lip pt.1 pt.2).2.2.1))
    (hM_dlam : ∀ pt ∈ (Set.Icc (-1 : ℝ) 0) ×ˢ ((Set.Icc (0 : ℝ) 1) ×ˢ
        ((Metric.closedBall x₀ R_x) ×ˢ ((Metric.closedBall lam₀ R_lam) ×ˢ
          (Metric.closedBall u₀ R_u)))),
      ‖iteratedFDeriv ℝ (qBar + 1)
        (fun pt : ℝ × (ℝ × E × E × U) ↦ (TauCeti.flowOfLipschitz _ hg_lip pt.1 pt.2).2.2.1) pt‖ ≤
        M_dlam)
    (hM_fx : 0 ≤ M_fx) (hL_fx : 0 ≤ L_fx) (hCs : 0 ≤ C_s) (hC_lam : 0 ≤ C_lam) (hB_lam : 0 ≤ B_lam)
    (hfx_bd : ∀ x ∈ Metric.closedBall x₀ (max R_x 0 + C_s), ∀ w ∈ Metric.closedBall u₀ R_u,
      ‖fderiv ℝ (fun x' ↦ f x' w) x‖ ≤ M_fx)
    {tk tk1 hk hm : ℝ} {uk : U} {xExact lamExact : ℝ → E}
    {lamGrid_k1 : E} {lamStages_k Y_nom : Fin s → E}
    (hhm : 0 ≤ hm) (hhm_one : hm ≤ 1)
    (hhk_pos : 0 < hk) (hhk_hm : hk ≤ hm) (htk_step : tk1 = tk + hk)
    (hhk_fx : |hk| * T.adjointTableau.rowSumNorm * M_fx ≤ 1 / 2)
    (huk : uk ∈ Metric.closedBall u₀ R_u)
    (hx_sub : ∀ τ ∈ Set.Icc tk tk1, xExact τ ∈ Metric.closedBall x₀ R_x)
    (hx_ode : ∀ τ ∈ Set.Icc tk tk1,
      HasDerivWithinAt xExact (f (xExact τ) uk) (Set.Icc tk tk1) τ)
    (hlam_sub : ∀ τ ∈ Set.Icc tk tk1, lamExact τ ∈ Metric.closedBall lam₀ R_lam)
    (hlam_ode : ∀ τ ∈ Set.Icc tk tk1,
      HasDerivWithinAt lamExact
        (-(fderiv ℝ (fun x' ↦ f x' uk) (xExact τ)).adjoint (lamExact τ)) (Set.Icc tk tk1) τ)
    (hY_nom : ∀ i : Fin s, Y_nom i = lamExact tk1 + hk • ∑ j : Fin s,
      T.adjointTableau.matrix i j •
        (fderiv ℝ (fun x' ↦ f x' uk) (xExact (tk + hk * T.nodes j))).adjoint (Y_nom j))
    (hlam_gk1 : ‖lamGrid_k1 - lamExact tk1‖ ≤ C_lam * hm ^ (min pBar (min p (q + 1))))
    (hstg_diff : ‖lamStages_k - Y_nom‖ ≤ 2 * ‖lamGrid_k1 - lamExact tk1‖ +
      (4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) * hm ^ (min p (q + 1) + 1))
    (i : Fin s) :
    ‖lamStages_k i - lamExact (tk + hk * T.nodes i)‖ ≤
      (2 * (M_dlam * 1 ^ qBar *
          (1 / ((qBar + 1).factorial : ℝ) + T.adjointTableau.rowSumNorm / (qBar.factorial : ℝ))) +
        2 * C_lam + 4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) *
        hm ^ (min (qBar + 1) (min (min pBar (min p (q + 1))) (min p (q + 1) + 1))) := by
  let H_lam : ℝ × (ℝ × E × E × U) → E :=
    fun pt ↦ (TauCeti.flowOfLipschitz _ hg_lip pt.1 pt.2).2.2.1
  let C_locStage : ℝ :=
    2 * (M_dlam * 1 ^ qBar *
      (1 / ((qBar + 1).factorial : ℝ) + T.adjointTableau.rowSumNorm / (qBar.factorial : ℝ)))
  have hhk_one : hk ≤ 1 := hhk_hm.trans hhm_one
  have htk_le : tk ≤ tk1 := htk_step ▸ le_of_lt (by linarith)
  have hflow_sub : ∀ τ ∈ Set.Icc tk tk1,
      lamExact τ = H_lam (τ - tk1, (hk, xExact tk, lamExact tk1, uk)) := fun τ hτ ↦ by
    have hσ : τ - tk1 ∈ Set.Icc (-hk) 0 := by
      rw [htk_step] at hτ ⊢; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hfl := flowOfLipschitz_adjointCutoffField_eq_exact hv_lip hg_lip hhk_pos hhk_one
      htk_step huk hx_sub hx_ode hlam_sub hlam_ode hσ
    have hadd : tk1 + (τ - tk1) = τ := by ring
    simpa only [H_lam, hadd] using (congrArg (fun p ↦ p.2.2.1) hfl).symm
  have hM_sub : ∀ τ ∈ Set.Icc tk tk1,
      ‖iteratedFDeriv ℝ (qBar + 1) H_lam (τ - tk1, (hk, xExact tk, lamExact tk1, uk))‖ ≤ M_dlam :=
    fun τ hτ ↦ by
      refine hM_dlam _ ⟨⟨?_, ?_⟩, ⟨hhk_pos.le, hhk_one⟩,
        hx_sub tk ⟨le_rfl, htk_le⟩, hlam_sub tk1 ⟨htk_le, le_rfl⟩, huk⟩
      · change -1 ≤ τ - tk1; rw [htk_step]; linarith [hτ.1]
      · change τ - tk1 ≤ 0; linarith [hτ.2]
  have hderiv_bd := norm_iteratedDerivWithin_eq_comp_flow_le hH_lam_cd
    (by rw [htk_step]; linarith) tk1 (hk, xExact tk, lamExact tk1, uk) hflow_sub hM_sub
  have hnodesBar_mem : ∀ j : Fin s,
      tk1 + (-hk) * T.adjointTableau.nodes j ∈ Set.Icc tk tk1 := fun j ↦ by
    rw [ButcherTableau.adjointTableau_nodes_apply, htk_step]
    have hadd : tk + hk + (-hk) * (1 - T.nodes j) = tk + hk * T.nodes j := by ring
    rw [hadd]
    have hj := hnodes j
    exact ⟨by nlinarith [hj.1, hhk_pos], by nlinarith [hj.2, hhk_pos]⟩
  have hnodesBar_abs : ∀ j : Fin s, |T.adjointTableau.nodes j| ≤ 1 := fun j ↦ by
    rw [ButcherTableau.adjointTableau_nodes_apply, abs_of_nonneg (sub_nonneg.mpr (hnodes j).2)]
    linarith [(hnodes j).1]
  have hY_nom_nonauto : T.adjointTableau.IsStageSolutionNonauto
      (fun τ y ↦ -(fderiv ℝ (fun x ↦ f x uk) (xExact τ)).adjoint y)
      tk1 (-hk) (lamExact tk1) Y_nom := by
    rw [ButcherTableau.isStageSolutionNonauto_iff_forall]
    intro j
    have htm : ∀ l : Fin s,
        tk1 + (-hk) * T.adjointTableau.nodes l = tk + hk * T.nodes l := fun l ↦ by
      rw [htk_step, ButcherTableau.adjointTableau_nodes_apply]; ring
    simp only [htm, smul_neg, Finset.sum_neg_distrib, neg_smul, neg_neg]
    exact (hY_nom j).symm
  have hloc_stage := T.adjointTableau.norm_stage_sub_exact_le_of_hasStageOrder hqBar hCBar
    (by rw [htk_step]; linarith) ⟨htk_le, le_rfl⟩ hnodesBar_mem zero_le_one hnodesBar_abs
    hderiv_bd.1 hderiv_bd.2 (fun j ↦ hlam_ode _ (hnodesBar_mem j))
    (fun j y₁ y₂ ↦ by
      rw [neg_sub_neg, ← map_sub]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
      have h1 := hfx_bd (xExact (tk1 + (-hk) * T.adjointTableau.nodes j))
        (Metric.closedBall_subset_closedBall (by linarith [le_max_left R_x 0])
          (hx_sub _ (hnodesBar_mem j))) uk huk
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    hM_fx (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by rw [abs_neg]; exact hhk_fx) hY_nom_nonauto i
  have htime_i : tk1 + (-hk) * T.adjointTableau.nodes i = tk + hk * T.nodes i := by
    rw [htk_step, ButcherTableau.adjointTableau_nodes_apply]; ring
  rw [htime_i] at hloc_stage
  have hloc_stage' : ‖Y_nom i - lamExact (tk + hk * T.nodes i)‖ ≤ C_locStage * hm ^ (qBar + 1) := by
    refine hloc_stage.trans ?_
    have hcoeff : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [hcoeff, abs_neg, abs_of_pos hhk_pos]
    dsimp only [C_locStage]
    have hM_nn : 0 ≤ M_dlam := (norm_nonneg _).trans (hM_sub tk ⟨le_rfl, htk_le⟩)
    have hrow := T.adjointTableau.rowSumNorm_nonneg
    have h1 : 0 ≤ M_dlam * 1 ^ qBar *
        (1 / ((qBar + 1).factorial : ℝ) + T.adjointTableau.rowSumNorm / (qBar.factorial : ℝ)) := by
      positivity
    have hp : hk ^ (qBar + 1) ≤ hm ^ (qBar + 1) := pow_le_pow_left₀ hhk_pos.le hhk_hm (qBar + 1)
    calc 2 * (M_dlam * 1 ^ qBar *
          (1 / ((qBar + 1).factorial : ℝ) + T.adjointTableau.rowSumNorm / (qBar.factorial : ℝ)) *
            hk ^ (qBar + 1))
        = 2 * (M_dlam * 1 ^ qBar *
            (1 / ((qBar + 1).factorial : ℝ) + T.adjointTableau.rowSumNorm / (qBar.factorial : ℝ))) *
            hk ^ (qBar + 1) := by ring
      _ ≤ 2 * (M_dlam * 1 ^ qBar *
            (1 / ((qBar + 1).factorial : ℝ) + T.adjointTableau.rowSumNorm / (qBar.factorial : ℝ))) *
            hm ^ (qBar + 1) := by gcongr
  have hstg_i : ‖lamStages_k i - Y_nom i‖ ≤
      2 * C_lam * hm ^ (min pBar (min p (q + 1))) +
        (4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) * hm ^ (min p (q + 1) + 1) := by
    have hni := (norm_le_pi_norm (lamStages_k - Y_nom) i).trans hstg_diff
    rw [Pi.sub_apply] at hni
    have hgk1 := hlam_gk1
    linarith
  let exp_s : ℕ := min (qBar + 1) (min (min pBar (min p (q + 1))) (min p (q + 1) + 1))
  have hpow1 : hm ^ (qBar + 1) ≤ hm ^ exp_s :=
    pow_le_pow_of_le_one hhm hhm_one (min_le_left _ _)
  have hpow2 : hm ^ (min pBar (min p (q + 1))) ≤ hm ^ exp_s :=
    pow_le_pow_of_le_one hhm hhm_one ((min_le_right _ _).trans (min_le_left _ _))
  have hpow3 : hm ^ (min p (q + 1) + 1) ≤ hm ^ exp_s :=
    pow_le_pow_of_le_one hhm hhm_one ((min_le_right _ _).trans (min_le_right _ _))
  have hC_ls_nn : 0 ≤ C_locStage := by
    have hM_nn : 0 ≤ M_dlam := (norm_nonneg _).trans (hM_sub tk ⟨le_rfl, htk_le⟩)
    have hrow := T.adjointTableau.rowSumNorm_nonneg
    positivity
  have hr_nn := T.adjointTableau.rowSumNorm_nonneg
  calc ‖lamStages_k i - lamExact (tk + hk * T.nodes i)‖
      ≤ ‖lamStages_k i - Y_nom i‖ + ‖Y_nom i - lamExact (tk + hk * T.nodes i)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 * C_lam * hm ^ (min pBar (min p (q + 1))) +
          (4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) * hm ^ (min p (q + 1) + 1)) +
          C_locStage * hm ^ (qBar + 1) := add_le_add hstg_i hloc_stage'
    _ ≤ (2 * C_lam * hm ^ exp_s +
          (4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) * hm ^ exp_s) +
          C_locStage * hm ^ exp_s := by gcongr
    _ = (C_locStage + 2 * C_lam + 4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) *
          hm ^ exp_s := by dsimp only [C_locStage]; ring

/-- **Discrete adjoint local and global error (`sec_discrete_EqnsPI.tex:569-655`)**:
under `T.IsOrder p`, `T.HasStageOrder q` (`1 ≤ q`), `T.adjointTableau.IsOrder pBar`,
`T.adjointTableau.HasStageOrder qBar` (`1 ≤ qBar`), nodes in `[0, 1]`, nonzero weights, and
`ContDiff ℝ (max (max p q + 1) (max pBar qBar + 2)) (Function.uncurry f)`, there exist uniform
constants `C_loc, C_lam, C_stage ≥ 0` and `h₀ > 0` across every partition `0 < h k ≤ hm ≤ h₀`
such that:
1. one-step discrete adjoint local error is `O(h k * hm ^ min pBar (min p (q + 1)))`,
2. discrete adjoint grid error is `O(hm ^ min pBar (min p (q + 1)))`, and
3. Hager's adjoint stage variables satisfy
   `‖hagerStageAdj T (R k) (Λ (k + 1)).2 i - lamExact (t k + h k * T.nodes i)‖ ≤
     C_stage * hm ^ min (qBar + 1) (min (min pBar (min p (q + 1))) (min p (q + 1) + 1))`. -/
theorem discrete_adjoint_local_and_global_error {s : ℕ} {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (T : ButcherTableau s) {p q pBar qBar : ℕ} (hq : 1 ≤ q) (hqBar : 1 ≤ qBar)
    (hord : T.IsOrder p) (hC : T.HasStageOrder q)
    (hordBar : T.adjointTableau.IsOrder pBar) (hCBar : T.adjointTableau.HasStageOrder qBar)
    (hnodes : ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i : Fin s, T.weights i ≠ 0)
    {f : E → U → E}
    (hf_cd : ContDiff ℝ ((max (max p q + 1) (max pBar qBar + 2) : ℕ)) (Function.uncurry f))
    {x₀ lam₀ : E} {u₀ : U} {R_x R_lam R_u L_x : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ w ∈ Metric.closedBall u₀ R_u, ∀ x y : E, ‖f x w - f y w‖ ≤ L_x * ‖x - y‖)
    {t₀ t_f : ℝ} (ht₀f : t₀ ≤ t_f) :
    ∃ C_loc ≥ 0, ∃ C_lam ≥ 0, ∃ C_stage ≥ 0, ∃ h₀ > 0,
      ∀ {K : ℕ} (t h : ℕ → ℝ) (u : ℕ → U)
        (xGrid : ℕ → E) (xStages : ℕ → Fin s → E) (xExact lamExact : ℝ → E)
        (Λ R : ℕ → AugmentedVec s E) (hm : ℝ),
        0 ≤ hm → hm ≤ h₀ →
        t 0 = t₀ → t K = t_f →
        (∀ k < K, 0 < h k) → (∀ k < K, h k ≤ hm) → (∀ k < K, t (k + 1) = t k + h k) →
        (∀ k < K, u k ∈ Metric.closedBall u₀ R_u) →
        (∀ τ ∈ Set.Icc t₀ t_f, xExact τ ∈ Metric.closedBall x₀ R_x) →
        (∀ τ ∈ Set.Icc t₀ t_f, lamExact τ ∈ Metric.closedBall lam₀ R_lam) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt xExact (f (xExact τ) (u k)) (Set.Icc (t k) (t (k + 1))) τ) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt lamExact
            (-(fderiv ℝ (fun x ↦ f x (u k)) (xExact τ)).adjoint (lamExact τ))
            (Set.Icc (t k) (t (k + 1))) τ) →
        xGrid 0 = xExact t₀ →
        (∀ k < K, T.IsStageSolution (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (∀ k < K, xGrid (k + 1) =
          T.stageOut (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (Λ K).1 = 0 → (Λ K).2 = lamExact t_f →
        (∀ k < K, IsDiscreteAdjointPair T
          (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
          (h k) (Λ k) (R k) (Λ (k + 1))) →
        (∀ k < K, ∃! p_loc : (Fin s → E) × E,
          (∀ i : Fin s, p_loc.1 i = lamExact (t (k + 1)) + h k • ∑ j : Fin s,
            T.adjointTableau.matrix i j •
              (fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j)).adjoint (p_loc.1 j)) ∧
          p_loc.2 = lamExact (t (k + 1)) + h k • ∑ i : Fin s,
            T.adjointTableau.weights i •
              (fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) i)).adjoint (p_loc.1 i)) ∧
        (∀ k < K, ∀ (Λ_loc R_loc : AugmentedVec s E),
          IsDiscreteAdjointPair T
            (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
            (h k) Λ_loc R_loc (0, lamExact (t (k + 1))) →
          ‖Λ_loc.2 - lamExact (t k)‖ ≤ C_loc * h k * hm ^ (min pBar (min p (q + 1)))) ∧
        (∀ k ≤ K, ‖(Λ k).2 - lamExact (t k)‖ ≤ C_lam * hm ^ (min pBar (min p (q + 1)))) ∧
        (∀ k < K, ∀ i : Fin s,
          ‖hagerStageAdj T (R k) (Λ (k + 1)).2 i - lamExact (t k + h k * T.nodes i)‖ ≤
            C_stage * hm ^
              (min (qBar + 1) (min (min pBar (min p (q + 1))) (min p (q + 1) + 1)))) := by
  have hf_fwd_cd : ContDiff ℝ (max p q + 1) (Function.uncurry f) :=
    hf_cd.of_le (by exact_mod_cast le_max_left (max p q + 1) (max pBar qBar + 2))
  have hf_adj_cd : ContDiff ℝ (↑(max pBar qBar) + 2) (Function.uncurry f) :=
    hf_cd.of_le (by exact_mod_cast le_max_right (max p q + 1) (max pBar qBar + 2))
  obtain ⟨_, _, C_s, hCs_nn, h₀_fwd, hh₀_fwd, hfwd⟩ :=
    forward_state_and_stage_global_error T hq hord hC hnodes hf_fwd_cd hLx hf_lip ht₀f
  let v_fwd := forwardCutoffField x₀ u₀ R_x R_u f
  have hv_cd_1 : ContDiff ℝ 1 v_fwd := forwardCutoffField_contDiff x₀ u₀ R_x R_u
    (hf_adj_cd.of_le (by exact_mod_cast Nat.le_add_left 1 (max pBar qBar + 1)))
  obtain ⟨K_fwd, hv_lip⟩ :=
    hv_cd_1.lipschitzWith_of_hasCompactSupport
      (forwardCutoffField_hasCompactSupport x₀ u₀ R_x R_u f) one_ne_zero
  let v_adj := adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip
  have hv_adj_max : ContDiff ℝ (↑(max pBar qBar) + 1) v_adj := by
    exact_mod_cast adjointCutoffField_contDiff x₀ lam₀ u₀ R_x R_lam R_u hv_lip hf_adj_cd
  have hv_adj_pBar : ContDiff ℝ (pBar + 1) v_adj :=
    hv_adj_max.of_le (by exact_mod_cast Nat.add_le_add_right (le_max_left pBar qBar) 1)
  have hv_adj_qBar : ContDiff ℝ (qBar + 1) v_adj :=
    hv_adj_max.of_le (by exact_mod_cast Nat.add_le_add_right (le_max_right pBar qBar) 1)
  have hv_adj_1 : ContDiff ℝ 1 v_adj :=
    hv_adj_pBar.of_le (by exact_mod_cast Nat.le_add_left 1 pBar)
  obtain ⟨K_adj, hg_lip⟩ :=
    hv_adj_1.lipschitzWith_of_hasCompactSupport
      (adjointCutoffField_hasCompactSupport x₀ lam₀ u₀ R_x R_lam R_u f hv_lip) one_ne_zero
  have hfx_cd_1 : ContDiff ℝ 1 (fun p : E × U ↦ fderiv ℝ (fun x ↦ f x p.2) p.1) := by
    have h1 : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry f) :=
      hf_adj_cd.of_le (by exact_mod_cast (by omega : 1 + 1 ≤ max pBar qBar + 2))
    exact contDiff_fderiv_x h1
  obtain ⟨M_fx, hM_fx_nn, L_fx, hL_fx_nn, hfx_bd, hfx_lip⟩ :=
    exists_bound_and_lipschitz_on_ball hfx_cd_1 x₀ u₀ (max R_x 0 + C_s) R_u
  let B_lam : ℝ := ‖lam₀‖ + max R_lam 0
  have hB_lam_nn : 0 ≤ B_lam := by positivity
  let R_adj : ℝ := max 1 (max (max R_x 0) (max (max R_lam 0) (max R_u 0)))
  have hR_adj_nn : 0 ≤ R_adj := le_max_of_le_left zero_le_one
  obtain ⟨C_step, hC_step_nn, hC_step⟩ :=
    T.adjointTableau.exists_norm_stageOut_sub_flowOfLipschitz_le_of_isOrder hordBar
      (θ := (1 / 2 : ℝ)) hg_lip.norm_sub_le K_adj.coe_nonneg ⟨by norm_num, by norm_num⟩
      hg_lip hv_adj_pBar ((0 : ℝ), x₀, lam₀, u₀) hR_adj_nn zero_lt_one
  let H_lam : ℝ × (ℝ × E × E × U) → E :=
    fun pt ↦ (TauCeti.flowOfLipschitz v_adj hg_lip pt.1 pt.2).2.2.1
  have hH_lam_cd : ContDiff ℝ (qBar + 1) H_lam :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).comp
      (TauCeti.contDiff_flowOfLipschitz qBar v_adj hg_lip hv_adj_qBar)
  let S_lam_cpt : Set (ℝ × (ℝ × E × E × U)) :=
    (Set.Icc (-1 : ℝ) 0) ×ˢ ((Set.Icc (0 : ℝ) 1) ×ˢ
      ((Metric.closedBall x₀ R_x) ×ˢ ((Metric.closedBall lam₀ R_lam) ×ˢ
        (Metric.closedBall u₀ R_u))))
  have hS_lam_cpt : IsCompact S_lam_cpt :=
    isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall x₀ R_x).prod
      ((isCompact_closedBall lam₀ R_lam).prod (isCompact_closedBall u₀ R_u))))
  obtain ⟨M_dlam, hM_dlam_nn, hM_dlam⟩ :=
    exists_bound_iteratedFDeriv_on_compact hH_lam_cd hS_lam_cpt
  let h₁ : ℝ :=
    if T.adjointTableau.rowSumNorm * M_fx = 0 then 1
    else min 1 ((1 / 2) / (T.adjointTableau.rowSumNorm * M_fx))
  let h₂ : ℝ :=
    if T.adjointTableau.rowSumNorm * (K_adj : ℝ) = 0 then 1
    else min 1 ((1 / 2) / (T.adjointTableau.rowSumNorm * (K_adj : ℝ)))
  let h₃ : ℝ :=
    if 2 * T.adjointTableau.rowSumNorm * M_fx * B_lam = 0 then 1
    else 1 / (2 * T.adjointTableau.rowSumNorm * M_fx * B_lam)
  let h₀ : ℝ := min 1 (min h₀_fwd (min h₁ (min h₂ h₃)))
  have hh₁_pos : 0 < h₁ := by
    dsimp only [h₁]; split_ifs with h0
    · exact zero_lt_one
    · exact lt_min zero_lt_one (div_pos (by norm_num)
        (lt_of_le_of_ne (mul_nonneg T.adjointTableau.rowSumNorm_nonneg hM_fx_nn) (Ne.symm h0)))
  have hh₂_pos : 0 < h₂ := by
    dsimp only [h₂]; split_ifs with h0
    · exact zero_lt_one
    · exact lt_min zero_lt_one (div_pos (by norm_num)
        (lt_of_le_of_ne (mul_nonneg T.adjointTableau.rowSumNorm_nonneg K_adj.coe_nonneg)
          (Ne.symm h0)))
  have hh₃_pos : 0 < h₃ := by
    dsimp only [h₃]; split_ifs with h0
    · exact zero_lt_one
    · have := T.adjointTableau.rowSumNorm_nonneg
      exact div_pos zero_lt_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))
  have hh₀_pos : 0 < h₀ :=
    lt_min zero_lt_one (lt_min hh₀_fwd (lt_min hh₁_pos (lt_min hh₂_pos hh₃_pos)))
  let Λ_adj : ℝ := 2 * T.adjointTableau.weightNorm * M_fx
  have hΛ_adj_nn : 0 ≤ Λ_adj :=
    mul_nonneg (mul_nonneg zero_le_two T.adjointTableau.weightNorm_nonneg) hM_fx_nn
  let C_loc : ℝ := C_step + 4 * T.adjointTableau.weightNorm * L_fx * C_s * B_lam
  have hC_loc_nn : 0 ≤ C_loc := by
    have := T.adjointTableau.weightNorm_nonneg; positivity
  let C_lam : ℝ := C_loc * Real.exp (Λ_adj * (t_f - t₀)) * (t_f - t₀)
  have hC_lam_nn : 0 ≤ C_lam := by
    have : 0 ≤ t_f - t₀ := sub_nonneg.mpr ht₀f; positivity
  let C_locStage : ℝ :=
    2 * (M_dlam * 1 ^ qBar *
      (1 / ((qBar + 1).factorial : ℝ) + T.adjointTableau.rowSumNorm / (qBar.factorial : ℝ)))
  let C_stage : ℝ :=
    C_locStage + 2 * C_lam + 4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam
  have hC_stage_nn : 0 ≤ C_stage := by
    have := T.adjointTableau.rowSumNorm_nonneg; positivity
  refine ⟨C_loc, hC_loc_nn, C_lam, hC_lam_nn, C_stage, hC_stage_nn, h₀, hh₀_pos,
    fun {K} t h u xGrid xStages xExact lamExact Λ R hm hhm hhm_h₀ ht0 htK hh_pos hh_le
      ht_step hu_mem hx_mem hlam_mem hx_ode hlam_ode hx0 hxStages hxStep hΛK1 hΛK2 hAdjPair ↦ ?_⟩
  have hhm_one : hm ≤ 1 := hhm_h₀.trans (min_le_left _ _)
  have hhm_fwd : hm ≤ h₀_fwd := hhm_h₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hfwd_res := hfwd t h u xGrid xStages xExact hm hhm hhm_fwd ht0 htK hh_pos hh_le ht_step
    hu_mem hx_mem hx_ode hx0 hxStages hxStep
  have hsub_Icc : ∀ k < K, Set.Icc (t k) (t (k + 1)) ⊆ Set.Icc t₀ t_f := by
    have hmono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ K → t a ≤ t b := by
      intro a b hab hb'
      induction b with
      | zero => cases Nat.le_zero.mp hab; exact le_rfl
      | succ r ihr =>
        rcases hab.eq_or_lt with rfl | hlt
        · exact le_rfl
        · rw [ht_step r (by omega)]; linarith [ihr (by omega) (by omega), hh_pos r (by omega)]
    intro k hk τ hτ
    exact ⟨(ht0 ▸ hmono (Nat.zero_le k) hk.le).trans hτ.1,
      hτ.2.trans (htK ▸ hmono (Nat.succ_le_of_lt hk) le_rfl)⟩
  have hhk_fx : ∀ k < K, |h k| * T.adjointTableau.rowSumNorm * M_fx ≤ 1 / 2 := fun k hk ↦ by
    have hh1 : |h k| ≤ h₁ := by
      rw [abs_of_pos (hh_pos k hk)]
      exact (hh_le k hk).trans (hhm_h₀.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    dsimp only [h₁] at hh1; split_ifs at hh1 with h0
    · rw [mul_assoc, h0, mul_zero]; norm_num
    · have hp : 0 < T.adjointTableau.rowSumNorm * M_fx :=
        lt_of_le_of_ne (mul_nonneg T.adjointTableau.rowSumNorm_nonneg hM_fx_nn) (Ne.symm h0)
      rw [mul_assoc]; exact (le_div_iff₀ hp).mp (hh1.trans (min_le_right _ _))
  have hhk_adj : ∀ k < K, |h k| * T.adjointTableau.rowSumNorm * (K_adj : ℝ) ≤ 1 / 2 :=
    fun k hk ↦ by
      have hh2 : |h k| ≤ h₂ := by
        rw [abs_of_pos (hh_pos k hk)]
        exact (hh_le k hk).trans (hhm_h₀.trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      dsimp only [h₂] at hh2; split_ifs at hh2 with h0
      · rw [mul_assoc, h0, mul_zero]; norm_num
      · have hp : 0 < T.adjointTableau.rowSumNorm * (K_adj : ℝ) :=
          lt_of_le_of_ne (mul_nonneg T.adjointTableau.rowSumNorm_nonneg K_adj.coe_nonneg)
            (Ne.symm h0)
        rw [mul_assoc]; exact (le_div_iff₀ hp).mp (hh2.trans (min_le_right _ _))
  have hhk_lam : ∀ k < K, 2 * |h k| * T.adjointTableau.rowSumNorm * M_fx * B_lam ≤ 1 :=
    fun k hk ↦ by
      have hh3 : |h k| ≤ h₃ := by
        rw [abs_of_pos (hh_pos k hk)]
        exact (hh_le k hk).trans (hhm_h₀.trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      dsimp only [h₃] at hh3; split_ifs at hh3 with h0
      · calc 2 * |h k| * T.adjointTableau.rowSumNorm * M_fx * B_lam
            = |h k| * (2 * T.adjointTableau.rowSumNorm * M_fx * B_lam) := by ring
          _ = 0 := by rw [h0, mul_zero]
          _ ≤ 1 := zero_le_one
      · have := T.adjointTableau.rowSumNorm_nonneg
        have hp : 0 < 2 * T.adjointTableau.rowSumNorm * M_fx * B_lam :=
          lt_of_le_of_ne (by positivity) (Ne.symm h0)
        calc 2 * |h k| * T.adjointTableau.rowSumNorm * M_fx * B_lam
            = |h k| * (2 * T.adjointTableau.rowSumNorm * M_fx * B_lam) := by ring
          _ ≤ (1 / (2 * T.adjointTableau.rowSumNorm * M_fx * B_lam)) *
                (2 * T.adjointTableau.rowSumNorm * M_fx * B_lam) :=
              mul_le_mul_of_nonneg_right hh3 hp.le
          _ = 1 := one_div_mul_cancel hp.ne'
  have hfx_p_bd : ∀ k < K, ∀ j : Fin s,
      ‖(fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j)).adjoint‖ ≤ M_fx := fun k hk j ↦ by
    rw [LinearIsometryEquiv.norm_map]
    have hnodes_mem : t k + h k * T.nodes j ∈ Set.Icc (t k) (t (k + 1)) := by
      rw [ht_step k hk]; have hj := hnodes j
      exact ⟨by nlinarith [hj.1, hh_pos k hk], by nlinarith [hj.2, hh_pos k hk]⟩
    have hpow : hm ^ (min p (q + 1)) ≤ 1 := pow_le_one₀ hhm hhm_one
    have h1 : ‖xStages (k + 1) j - xExact (t k + h k * T.nodes j)‖ ≤ C_s :=
      (hfwd_res.2 k hk j).trans (mul_le_of_le_one_right hCs_nn hpow)
    have hx_ex := hx_mem _ (hsub_Icc k hk hnodes_mem)
    rw [Metric.mem_closedBall, dist_eq_norm] at hx_ex
    refine hfx_bd _ ?_ (u k) (hu_mem k hk)
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖xStages (k + 1) j - x₀‖
        = ‖(xStages (k + 1) j - xExact (t k + h k * T.nodes j)) +
            (xExact (t k + h k * T.nodes j) - x₀)‖ := by abel_nf
      _ ≤ ‖xStages (k + 1) j - xExact (t k + h k * T.nodes j)‖ +
            ‖xExact (t k + h k * T.nodes j) - x₀‖ := norm_add_le _ _
      _ ≤ C_s + R_x := add_le_add h1 hx_ex
      _ ≤ max R_x 0 + C_s := by linarith [le_max_left R_x 0]
  have hfx_nom_bd : ∀ k < K, ∀ j : Fin s,
      ‖(fderiv ℝ (fun x ↦ f x (u k)) (xExact (t k + h k * T.nodes j))).adjoint‖ ≤ M_fx :=
    fun k hk j ↦ by
      rw [LinearIsometryEquiv.norm_map]
      have hnodes_mem : t k + h k * T.nodes j ∈ Set.Icc (t k) (t (k + 1)) := by
        rw [ht_step k hk]; have hj := hnodes j
        exact ⟨by nlinarith [hj.1, hh_pos k hk], by nlinarith [hj.2, hh_pos k hk]⟩
      exact hfx_bd _ (Metric.closedBall_subset_closedBall (by linarith [le_max_left R_x 0])
        (hx_mem _ (hsub_Icc k hk hnodes_mem))) (u k) (hu_mem k hk)
  have hloc_ex : ∀ k < K, ∃! p_loc : (Fin s → E) × E,
      (∀ i : Fin s, p_loc.1 i = lamExact (t (k + 1)) + h k • ∑ j : Fin s,
        T.adjointTableau.matrix i j •
          (fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j)).adjoint (p_loc.1 j)) ∧
      p_loc.2 = lamExact (t (k + 1)) + h k • ∑ i : Fin s,
        T.adjointTableau.weights i •
          (fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) i)).adjoint (p_loc.1 i) := by
    intro k hk
    obtain ⟨Y_p, hYp, hYp_uniq⟩ := existsUnique_linearStageSolution T.adjointTableau hM_fx_nn
      (hfx_p_bd k hk) (hhk_fx k hk) (lamExact (t (k + 1)))
    refine ⟨(Y_p, lamExact (t (k + 1)) + h k • ∑ i : Fin s,
        T.adjointTableau.weights i •
          (fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) i)).adjoint (Y_p i)),
      ⟨hYp, rfl⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
    have hqY : q.1 = Y_p := hYp_uniq q.1 hq1
    exact Prod.ext hqY (hq2.trans (by rw [hqY]))
  have hnom_ex : ∀ k < K, ∃ Y_nom : Fin s → E, ∀ i : Fin s,
      Y_nom i = lamExact (t (k + 1)) + h k • ∑ j : Fin s,
        T.adjointTableau.matrix i j •
          (fderiv ℝ (fun x ↦ f x (u k)) (xExact (t k + h k * T.nodes j))).adjoint (Y_nom j) :=
    fun k hk ↦ (existsUnique_linearStageSolution T.adjointTableau hM_fx_nn (hfx_nom_bd k hk)
      (hhk_fx k hk) (lamExact (t (k + 1)))).exists
  have hCBar_nc : T.adjointTableau.IsNodeConsistent := hCBar.isNodeConsistent (by omega)
  have hzero_stage : ∀ k ≤ K, (Λ k).1 = 0 :=
    discreteAdjoint_stage_mul_eq_zero T _ h Λ R hAdjPair hΛK1
  have hstep_all : ∀ k < K, ∃ Y_nom : Fin s → E,
      (∀ i : Fin s, Y_nom i = lamExact (t (k + 1)) + h k • ∑ j : Fin s,
        T.adjointTableau.matrix i j •
          (fderiv ℝ (fun x ↦ f x (u k)) (xExact (t k + h k * T.nodes j))).adjoint (Y_nom j)) ∧
      (∀ (Λ_loc R_loc : AugmentedVec s E),
        IsDiscreteAdjointPair T
          (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
          (h k) Λ_loc R_loc (0, lamExact (t (k + 1))) →
        ‖Λ_loc.2 - lamExact (t k)‖ ≤ C_loc * h k * hm ^ (min pBar (min p (q + 1)))) ∧
      ‖(Λ k).2 - lamExact (t k)‖ ≤
        (1 + h k * Λ_adj) * ‖(Λ (k + 1)).2 - lamExact (t (k + 1))‖ +
          C_loc * h k * hm ^ (min pBar (min p (q + 1))) ∧
      ‖hagerStageAdj T (R k) (Λ (k + 1)).2 - Y_nom‖ ≤
        2 * ‖(Λ (k + 1)).2 - lamExact (t (k + 1))‖ +
          (4 * T.adjointTableau.rowSumNorm * L_fx * C_s * B_lam) * hm ^ (min p (q + 1) + 1) := by
    intro k hk
    obtain ⟨Y_nom, hY_nom⟩ := hnom_ex k hk
    obtain ⟨p_loc, ⟨hp1, hp2⟩, hp_uniq⟩ := hloc_ex k hk
    have hgrid := (discreteAdjointPair_iff_hagerAdjointRK T hb
      (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
      (h k) (Λ k) (R k) (Λ (k + 1)) (hzero_stage (k + 1) hk)).mp (hAdjPair k hk)
    have hBlam_k1 : ‖lamExact (t (k + 1))‖ ≤ B_lam :=
      mem_closedBall_norm_le (hlam_mem _
        (hsub_Icc k hk ⟨ht_step k hk ▸ le_add_of_nonneg_right (hh_pos k hk).le, le_rfl⟩))
    have hcomb := adjoint_local_step_and_pert_error T hCBar_nc hnodes hv_lip hg_lip
      hM_fx_nn hL_fx_nn hCs_nn hC_step_nn hB_lam_nn hfx_bd hfx_lip hC_step
      hhm hhm_one (hh_pos k hk) (hh_le k hk) (ht_step k hk)
      (hhk_fx k hk) (hhk_adj k hk) (hhk_lam k hk)
      (hu_mem k hk) (fun τ hτ ↦ hx_mem τ (hsub_Icc k hk hτ)) (hx_ode k hk)
      (fun τ hτ ↦ hlam_mem τ (hsub_Icc k hk hτ)) (hlam_ode k hk)
      hBlam_k1 (hfwd_res.2 k hk) hY_nom hp1 hgrid.2.2.2.1 hgrid.2.2.2.2
    refine ⟨Y_nom, hY_nom, fun Λ_loc R_loc hpair_loc ↦ ?_, hcomb.2.1, hcomb.2.2⟩
    have hloc_hager := (discreteAdjointPair_iff_hagerAdjointRK T hb
      (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
      (h k) Λ_loc R_loc (0, lamExact (t (k + 1))) rfl).mp hpair_loc
    have heq_p := congrArg Prod.snd
      (hp_uniq (hagerStageAdj T R_loc (lamExact (t (k + 1))), Λ_loc.2)
        ⟨hloc_hager.2.2.2.1, hloc_hager.2.2.2.2⟩)
    rw [heq_p, hp2]
    exact hcomb.1
  have hlam_global : ∀ k ≤ K,
      ‖(Λ k).2 - lamExact (t k)‖ ≤ C_lam * hm ^ (min pBar (min p (q + 1))) := fun k hk ↦ by
    have hgb := backward_gronwall_bound (y := fun m ↦ (Λ m).2) (x := fun m ↦ lamExact (t m))
      hΛ_adj_nn hC_loc_nn hhm hh_pos hh_le ht_step
      (by rw [hΛK2, htK])
      (fun j hj ↦ by obtain ⟨_, _, _, h3, _⟩ := hstep_all j hj; exact h3) hk
    simpa only [htK, ht0, C_lam] using hgb
  refine ⟨hloc_ex, fun k hk ↦ by obtain ⟨_, _, h2, _, _⟩ := hstep_all k hk; exact h2,
    hlam_global, fun k hk i ↦ ?_⟩
  obtain ⟨Y_nom, hY_nom, _, _, hstg_diff⟩ := hstep_all k hk
  exact adjoint_stage_step_error T hqBar hCBar hnodes hv_lip hg_lip hH_lam_cd hM_dlam
    hM_fx_nn hL_fx_nn hCs_nn hC_lam_nn hB_lam_nn hfx_bd
    hhm hhm_one (hh_pos k hk) (hh_le k hk) (ht_step k hk) (hhk_fx k hk)
    (hu_mem k hk) (fun τ hτ ↦ hx_mem τ (hsub_Icc k hk hτ)) (hx_ode k hk)
    (fun τ hτ ↦ hlam_mem τ (hsub_Icc k hk hτ)) (hlam_ode k hk) hY_nom
    (hlam_global (k + 1) (Nat.succ_le_of_lt hk)) hstg_diff i

/-- Specialization of `discrete_adjoint_local_and_global_error` to the 3-stage Radau IIA / IA
adjoint pair (`p = 5, q = 3, pBar = 5, qBar = 2`): local adjoint error `O(h_k h_m^4)`, global
adjoint state error `O(h_m^4)`, and global adjoint stage error `O(h_m^3)`
(`sec_discrete_EqnsPI.tex:633, 655`). -/
theorem discrete_adjoint_radauIIA3_global_error {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {f : E → U → E} (hf_cd : ContDiff ℝ 7 (Function.uncurry f))
    {x₀ lam₀ : E} {u₀ : U} {R_x R_lam R_u L_x : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ w ∈ Metric.closedBall u₀ R_u, ∀ x y : E, ‖f x w - f y w‖ ≤ L_x * ‖x - y‖)
    {t₀ t_f : ℝ} (ht₀f : t₀ ≤ t_f) :
    ∃ C_loc ≥ 0, ∃ C_lam ≥ 0, ∃ C_stage ≥ 0, ∃ h₀ > 0,
      ∀ {K : ℕ} (t h : ℕ → ℝ) (u : ℕ → U)
        (xGrid : ℕ → E) (xStages : ℕ → Fin 3 → E) (xExact lamExact : ℝ → E)
        (Λ R : ℕ → AugmentedVec 3 E) (hm : ℝ),
        0 ≤ hm → hm ≤ h₀ →
        t 0 = t₀ → t K = t_f →
        (∀ k < K, 0 < h k) → (∀ k < K, h k ≤ hm) → (∀ k < K, t (k + 1) = t k + h k) →
        (∀ k < K, u k ∈ Metric.closedBall u₀ R_u) →
        (∀ τ ∈ Set.Icc t₀ t_f, xExact τ ∈ Metric.closedBall x₀ R_x) →
        (∀ τ ∈ Set.Icc t₀ t_f, lamExact τ ∈ Metric.closedBall lam₀ R_lam) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt xExact (f (xExact τ) (u k)) (Set.Icc (t k) (t (k + 1))) τ) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt lamExact
            (-(fderiv ℝ (fun x ↦ f x (u k)) (xExact τ)).adjoint (lamExact τ))
            (Set.Icc (t k) (t (k + 1))) τ) →
        xGrid 0 = xExact t₀ →
        (∀ k < K, ButcherTableau.radauIIA3Tableau.IsStageSolution
          (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (∀ k < K, xGrid (k + 1) = ButcherTableau.radauIIA3Tableau.stageOut
          (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (Λ K).1 = 0 → (Λ K).2 = lamExact t_f →
        (∀ k < K, IsDiscreteAdjointPair ButcherTableau.radauIIA3Tableau
          (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
          (h k) (Λ k) (R k) (Λ (k + 1))) →
        (∀ k < K, ∀ (Λ_loc R_loc : AugmentedVec 3 E),
          IsDiscreteAdjointPair ButcherTableau.radauIIA3Tableau
            (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
            (h k) Λ_loc R_loc (0, lamExact (t (k + 1))) →
          ‖Λ_loc.2 - lamExact (t k)‖ ≤ C_loc * h k * hm ^ 4) ∧
        (∀ k ≤ K, ‖(Λ k).2 - lamExact (t k)‖ ≤ C_lam * hm ^ 4) ∧
        (∀ k < K, ∀ i : Fin 3,
          ‖hagerStageAdj ButcherTableau.radauIIA3Tableau (R k) (Λ (k + 1)).2 i -
            lamExact (t k + h k * ButcherTableau.radauIIA3Tableau.nodes i)‖ ≤
              C_stage * hm ^ 3) := by
  have hf7 : ContDiff ℝ ((max (max 5 3 + 1) (max 5 2 + 2) : ℕ)) (Function.uncurry f) := by
    norm_num; exact hf_cd
  have hordBar : ButcherTableau.radauIIA3Tableau.adjointTableau.IsOrder 5 := by
    rw [← ButcherTableau.radauIA3Tableau_def]; exact ButcherTableau.radauIA3Tableau_isOrder_five
  have hCBar : ButcherTableau.radauIIA3Tableau.adjointTableau.HasStageOrder 2 := by
    rw [← ButcherTableau.radauIA3Tableau_def]
    exact ButcherTableau.radauIA3Tableau_hasStageOrder_two
  obtain ⟨C_loc, hCl, C_lam, hClam, C_stage, hCs, h₀, hh₀, hmain⟩ :=
    discrete_adjoint_local_and_global_error ButcherTableau.radauIIA3Tableau
      (by omega : 1 ≤ 3) (by omega : 1 ≤ 2)
      ButcherTableau.radauIIA3Tableau_isOrder_five
      ButcherTableau.radauIIA3Tableau_hasStageOrder_three
      hordBar hCBar ButcherTableau.radauIIA3Tableau_nodes_mem_Icc
      (fun i ↦ (ButcherTableau.radauIIA3Tableau_weights_pos i).ne') hf7 hLx hf_lip ht₀f
  refine ⟨C_loc, hCl, C_lam, hClam, C_stage, hCs, h₀, hh₀,
    fun {K} t h u xGrid xStages xExact lamExact Λ R hm hhm hhm_h₀ ht0 htK hh_pos hh_le
      ht_step hu_mem hx_mem hlam_mem hx_ode hlam_ode hx0 hxStg hxOut hK1 hK2 hAdj ↦ ?_⟩
  have hres := hmain t h u xGrid xStages xExact lamExact Λ R hm hhm hhm_h₀ ht0 htK hh_pos hh_le
    ht_step hu_mem hx_mem hlam_mem hx_ode hlam_ode hx0 hxStg hxOut hK1 hK2 hAdj
  have hmin1 : min 5 (min 5 (3 + 1)) = 4 := by norm_num
  have hmin2 : min (2 + 1) (min (min 5 (min 5 (3 + 1))) (min 5 (3 + 1) + 1)) = 3 := by norm_num
  rw [hmin2, hmin1] at hres
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩

end AdjointGlobalError

end Papers.arxiv_2101_05829
