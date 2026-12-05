module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07479.PhaseTwoBase

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multiplier Step Counterexample and Repaired Subsequential Convergence for Phase Two of NPASA

Formalization of the Multiplier Step convergence analysis for Phase Two of the Nonlinear Polyhedral
Active Set Algorithm (NPASA) of Diffenderfer and Hager (arXiv:2107.07479v1), under standard Lean
axioms:

1. **Fixed-penalty four-cycle counterexample**: smooth compact nonlinear program `fourCycleNLP` on
   `[-1, 1]^2` whose unique Step 2a–2c trajectory with fixed `p_i = 2` and `γ = 1 / 64` cycles
   among `(1, 0), (0, 1), (-1, 0), (0, -1)`, all satisfying LICQ while admitting no `ν^*` with
   `min_{η ≥ 0} E_{m,1}(z^*, ν^*, η) = 0` (`not_multiplierStep_fixed_penalty_four_cycle`).
2. **Repaired subsequential multiplier-step convergence**: subsequential KKT multiplier stationarity
   under either linear `E_{m,1}` decrease (`NLProblem.multiplierStep_subseq_of_linear_decrease`) or
   bounded penalty with `z (i + 1) - z i → 0` (`NLProblem.multiplierStep_subseq_of_step_zero`),
   unified in `NLProblem.multiplierStep_subseq`.

## Main declarations

- `fourCycleNLP`, `not_multiplierStep_fixed_penalty_four_cycle`: smooth compact nonlinear program
  and period-4 trajectory disproving unconditional fixed-penalty convergence of Steps 2a–2c.
- `NLProblem.multiplierStep_subseq_of_linear_decrease`,
  `NLProblem.multiplierStep_subseq_of_step_zero`, `NLProblem.multiplierStep_subseq`: repaired
  subsequential KKT multiplier convergence theorems.

## Source correspondence

- `\label{alg:cms}`, `\label{subsec:multiplier-step-analysis}`, `\label{lem:mult-step}`:
  `fourCycleNLP`, `not_multiplierStep_fixed_penalty_four_cycle`,
  `NLProblem.multiplierStep_subseq_of_linear_decrease`,
  `NLProblem.multiplierStep_subseq_of_step_zero`, `NLProblem.multiplierStep_subseq`.

## Mathematical clarifications

- In `arXiv:2107.07479v1`, `\label{lem:mult-step}` states subsequential convergence of standalone
  Steps 2a–2c under LICQ without specifying either the linear `E_{m,1}` decrease guard in
  `\label{alg:cms}` or a step-regularization condition ensuring `z_{i+1} - z_i → 0`. In
  `not_multiplierStep_fixed_penalty_four_cycle`, `fourCycleNLP` on `Ω = [-1, 1]^2` (`p_i = 2`,
  `γ = 1 / 64`) cycles through four LICQ points admitting no stationary multiplier; both repaired
  regimes are proved in `NLProblem.multiplierStep_subseq`.
-/

public section

open Filter Matrix Metric Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### 1. Smooth Compact Four-Cycle Counterexample to Unconditional Fixed-Penalty Convergence -/

section FourCycleCounterexample

private def vec2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]
private def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
private def rot90 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := vec2 (-x 1) (x 0)
private def rotEta (η : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![η 3, η 0, η 1, η 2]
private def unrotEta (η : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![η 1, η 2, η 3, η 0]

private lemma rotEta_unrotEta (η : EuclideanSpace ℝ (Fin 4)) : rotEta (unrotEta η) = η := by
  ext j; fin_cases j <;> rfl

private lemma rot90_iter4 (x : EuclideanSpace ℝ (Fin 2)) : rot90^[4] x = x := by
  ext j; fin_cases j <;> simp [Function.iterate_succ_apply', rot90, vec2]

/-- Smooth nonlinear program on the compact box `Ω = [-1, 1]^2` (`n = 2, ℓ = 1, m = 4`) whose
Multiplier Step (Steps 2a–2c) with fixed penalty `p_i = 2` and regularization `γ = 1 / 64` executes
a strict period-4 cycle `(1, 0) → (0, 1) → (-1, 0) → (0, -1) → (1, 0)`. -/
def fourCycleNLP : NLProblem 2 1 4 where
  f x := -(3 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - (3 / 2 : ℝ) * (x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3)
  h x := WithLp.toLp 2 ![(1 / 8 : ℝ) * (x 0 ^ 2 - x 1 ^ 2) + (1 / 4 : ℝ) * (x 0 * x 1)]
  A := Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]
  b := WithLp.toLp 2 ![1, 1, 1, 1]

/-- Definitional unfolding of `fourCycleNLP`. -/
theorem fourCycleNLP_def :
    fourCycleNLP =
      { f := fun x ↦
          -(3 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - (3 / 2 : ℝ) * (x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3)
        h := fun x ↦
          WithLp.toLp 2 ![(1 / 8 : ℝ) * (x 0 ^ 2 - x 1 ^ 2) + (1 / 4 : ℝ) * (x 0 * x 1)]
        A := Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]
        b := WithLp.toLp 2 ![1, 1, 1, 1] } := by rfl

private lemma fourCycleNLP_r_apply (x : EuclideanSpace ℝ (Fin 2)) :
    fourCycleNLP.r x = WithLp.toLp 2 ![x 0 - 1, x 1 - 1, -x 0 - 1, -x 1 - 1] := by
  ext j; rw [NLProblem.r_apply]
  fin_cases j <;> simp [fourCycleNLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_fourCycleNLP_omega_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fourCycleNLP.omega ↔ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ -x 0 ≤ 1 ∧ -x 1 ≤ 1 := by
  rw [NLProblem.mem_omega_iff, fourCycleNLP_r_apply]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ j; fin_cases j <;> dsimp <;> linarith

private lemma contDiff_fourCycleNLP_f : ContDiff ℝ ⊤ fourCycleNLP.f := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : fourCycleNLP.f = fun x ↦
      -(3 / 8 : ℝ) * (c₀ x * c₀ x + c₁ x * c₁ x) -
        (3 / 2 : ℝ) * (c₀ x * c₀ x * c₀ x * c₁ x - c₀ x * (c₁ x * c₁ x * c₁ x)) :=
    funext fun x ↦ by dsimp [fourCycleNLP, c₀, c₁]; ring
  rw [heq]
  exact (contDiff_const.mul ((c₀.contDiff.mul c₀.contDiff).add
    (c₁.contDiff.mul c₁.contDiff))).sub (contDiff_const.mul
      ((((c₀.contDiff.mul c₀.contDiff).mul c₀.contDiff).mul c₁.contDiff).sub
        (c₀.contDiff.mul ((c₁.contDiff.mul c₁.contDiff).mul c₁.contDiff))))

private lemma contDiff_fourCycleNLP_h : ContDiff ℝ ⊤ fourCycleNLP.h := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : fourCycleNLP.h = fun x ↦
      ((1 / 8 : ℝ) * (c₀ x ^ 2 - c₁ x ^ 2) + (1 / 4 : ℝ) * (c₀ x * c₁ x)) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; fin_cases i; simp [fourCycleNLP, c₀, c₁]
  rw [heq]
  exact ((contDiff_const.mul ((c₀.contDiff.pow 2).sub
    (c₁.contDiff.pow 2))).add (contDiff_const.mul
      (c₀.contDiff.mul c₁.contDiff))).smul contDiff_const

private lemma isCompact_fourCycleNLP_omega : IsCompact fourCycleNLP.omega := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
    fourCycleNLP.isClosed_omega fun x hx ↦ ?_
  obtain ⟨h0, h1, h2, h3⟩ := (mem_fourCycleNLP_omega_iff x).mp hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith
  exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp hsq

private lemma gradient_fourCycleNLP_f (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ fourCycleNLP.f x =
      vec2 (-(3 / 4 : ℝ) * x 0 - (9 / 2 : ℝ) * x 0 ^ 2 * x 1 + (3 / 2 : ℝ) * x 1 ^ 3)
        (-(3 / 4 : ℝ) * x 1 - (3 / 2 : ℝ) * x 0 ^ 3 + (9 / 2 : ℝ) * x 0 * x 1 ^ 2) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfd₀ := c₀.hasFDerivAt (x := x); have hfd₁ := c₁.hasFDerivAt (x := x)
  have hfd := (((hfd₀.mul hfd₀).add (hfd₁.mul hfd₁)).const_mul (-(3 / 8 : ℝ))).sub
    ((((((hfd₀.mul hfd₀).mul hfd₀).mul hfd₁).sub
      (hfd₀.mul ((hfd₁.mul hfd₁).mul hfd₁))).const_mul (3 / 2 : ℝ)))
  have hfd_f : HasFDerivAt fourCycleNLP.f _ x :=
    hfd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [fourCycleNLP, c₀, c₁]; ring)
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hfd_f.congr_fderiv ?_)).gradient
  ext dx
  simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  dsimp [vec2, c₀, c₁]; ring

private lemma gradient_fourCycleNLP_hComp0 (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fourCycleNLP.hComp 0) x =
      vec2 ((1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1) (-(1 / 4 : ℝ) * x 1 + (1 / 4 : ℝ) * x 0) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfd₀ := c₀.hasFDerivAt (x := x); have hfd₁ := c₁.hasFDerivAt (x := x)
  have hfd := (((hfd₀.mul hfd₀).sub (hfd₁.mul hfd₁)).const_mul (1 / 8 : ℝ)).add
    ((hfd₀.mul hfd₁).const_mul (1 / 4 : ℝ))
  have hfd_h : HasFDerivAt (fourCycleNLP.hComp 0) _ x :=
    hfd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      rw [NLProblem.hComp_apply]; dsimp [fourCycleNLP, c₀, c₁]; ring)
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hfd_h.congr_fderiv ?_)).gradient
  ext dx
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  dsimp [vec2, c₀, c₁]; ring

private lemma fourCycleNLP_lagrangianGradX (x : EuclideanSpace ℝ (Fin 2))
    (ν : EuclideanSpace ℝ (Fin 1)) (η : EuclideanSpace ℝ (Fin 4)) :
    fourCycleNLP.lagrangianGradX x ν η =
      vec2
        ((-(3 / 4 : ℝ) * x 0 - (9 / 2 : ℝ) * x 0 ^ 2 * x 1 + (3 / 2 : ℝ) * x 1 ^ 3) +
          ν 0 * ((1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1) + (η 0 - η 2))
        ((-(3 / 4 : ℝ) * x 1 - (3 / 2 : ℝ) * x 0 ^ 3 + (9 / 2 : ℝ) * x 0 * x 1 ^ 2) +
          ν 0 * (-(1 / 4 : ℝ) * x 1 + (1 / 4 : ℝ) * x 0) + (η 1 - η 3)) := by
  rw [fourCycleNLP.lagrangianGradX_eq ν η
    (contDiff_fourCycleNLP_f.differentiable (by simp) x)
    (contDiff_fourCycleNLP_h.differentiable (by simp) x),
    NLProblem.jacobianHTranspose_def, Fin.sum_univ_one, gradient_fourCycleNLP_f,
    gradient_fourCycleNLP_hComp0]
  ext k; fin_cases k <;>
    simp [vec2, fourCycleNLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private lemma lagrangianGradX_rot90 (x : EuclideanSpace ℝ (Fin 2))
    (ν : EuclideanSpace ℝ (Fin 1)) (η : EuclideanSpace ℝ (Fin 4)) :
    fourCycleNLP.lagrangianGradX (rot90 x) (-ν) (rotEta η) =
      rot90 (fourCycleNLP.lagrangianGradX x ν η) := by
  rw [fourCycleNLP_lagrangianGradX, fourCycleNLP_lagrangianGradX]
  ext k; fin_cases k <;> simp [rot90, rotEta, vec2] <;> ring

private lemma norm_sq_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rot90, vec2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_sq_rotEta (η : EuclideanSpace ℝ (Fin 4)) : ‖rotEta η‖ ^ 2 = ‖η‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [rotEta, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma rotEta_mem_posOrthant_iff (η : EuclideanSpace ℝ (Fin 4)) :
    rotEta η ∈ posOrthant 4 ↔ η ∈ posOrthant 4 := by
  rw [mem_posOrthant_iff, mem_posOrthant_iff]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · fin_cases j
    · simpa [rotEta] using h 1
    · simpa [rotEta] using h 2
    · simpa [rotEta] using h 3
    · simpa [rotEta] using h 0
  · fin_cases j <;> simp [rotEta, h 0, h 1, h 2, h 3]

private lemma unrotEta_mem_posOrthant_iff (η : EuclideanSpace ℝ (Fin 4)) :
    unrotEta η ∈ posOrthant 4 ↔ η ∈ posOrthant 4 := by
  rw [← rotEta_mem_posOrthant_iff (unrotEta η), rotEta_unrotEta]

private lemma step2aObj_rot90 (z : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (ν : EuclideanSpace ℝ (Fin 1)) (η : EuclideanSpace ℝ (Fin 4)) :
    fourCycleNLP.step2aObj (rot90 z) γ (-ν, rotEta η) = fourCycleNLP.step2aObj z γ (ν, η) := by
  simp only [NLProblem.step2aObj_apply, NLProblem.errorMult0_def, lagrangianGradX_rot90,
    norm_sq_rot90, norm_neg, norm_sq_rotEta]
  have hin : ⟪rotEta η, fourCycleNLP.r (rot90 z)⟫_ℝ = ⟪η, fourCycleNLP.r z⟫_ℝ := by
    rw [fourCycleNLP_r_apply, fourCycleNLP_r_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_four, rotEta, rot90, vec2, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hin]

private lemma errorMult1_rot90 (z : EuclideanSpace ℝ (Fin 2))
    (ν : EuclideanSpace ℝ (Fin 1)) (η : EuclideanSpace ℝ (Fin 4)) :
    fourCycleNLP.errorMult1 (rot90 z) (-ν) (rotEta η) = fourCycleNLP.errorMult1 z ν η := by
  simp only [NLProblem.errorMult1_def, lagrangianGradX_rot90, norm_sq_rot90]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four,
    fourCycleNLP_r_apply, fourCycleNLP_r_apply]
  simp only [compMin_apply, PiLp.neg_apply, rotEta, rot90, vec2, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  ring

private lemma rot90_mem_omega_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rot90 x ∈ fourCycleNLP.omega ↔ x ∈ fourCycleNLP.omega := by
  rw [mem_fourCycleNLP_omega_iff, mem_fourCycleNLP_omega_iff]
  simp only [rot90, vec2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h1, by linarith, h3, by linarith⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h3, h0, by linarith, h2⟩⟩

private lemma rot90_mem_step2cConstraint_iff (z u : EuclideanSpace ℝ (Fin 2)) :
    rot90 u ∈ fourCycleNLP.step2cConstraint (rot90 z) ↔ u ∈ fourCycleNLP.step2cConstraint z := by
  rw [NLProblem.mem_step2cConstraint_iff, NLProblem.mem_step2cConstraint_iff, rot90_mem_omega_iff]
  refine and_congr_right fun _ ↦ ?_
  have hd1 := contDiff_fourCycleNLP_h.differentiable (by simp) (rot90 z)
  have hd2 := contDiff_fourCycleNLP_h.differentiable (by simp) z
  have h1 : fourCycleNLP.jacobianH (rot90 z) (rot90 u - rot90 z) = 0 ↔
      fourCycleNLP.jacobianH (rot90 z) (rot90 u - rot90 z) 0 = 0 :=
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext i; fin_cases i; dsimp; exact h⟩
  have h2 : fourCycleNLP.jacobianH z (u - z) = 0 ↔ fourCycleNLP.jacobianH z (u - z) 0 = 0 :=
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext i; fin_cases i; dsimp; exact h⟩
  rw [h1, h2, fourCycleNLP.jacobianH_apply hd1 _ 0, fourCycleNLP.jacobianH_apply hd2 _ 0,
    gradient_fourCycleNLP_hComp0, gradient_fourCycleNLP_hComp0,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, rot90, vec2, PiLp.sub_apply,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma penalizedLagrangian_rot90 (p : ℝ) (z u : EuclideanSpace ℝ (Fin 2))
    (ν : EuclideanSpace ℝ (Fin 1)) :
    fourCycleNLP.penalizedLagrangian p (rot90 z) (rot90 u) (-ν) =
      fourCycleNLP.penalizedLagrangian p z u ν := by
  have hf_eq : fourCycleNLP.f (rot90 u) = fourCycleNLP.f u := by
    simp only [fourCycleNLP, rot90, vec2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hh_eq : ∀ w, fourCycleNLP.h (rot90 w) = -fourCycleNLP.h w := fun w ↦ by
    ext i; fin_cases i; dsimp
    simp only [fourCycleNLP, rot90, vec2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  rw [NLProblem.penalizedLagrangian_def, NLProblem.penalizedLagrangian_def, hf_eq, hh_eq u,
    hh_eq z, inner_neg_left, inner_neg_right, neg_neg,
    show -fourCycleNLP.h u - -fourCycleNLP.h z = -(fourCycleNLP.h u - fourCycleNLP.h z) by abel,
    norm_neg]

private lemma hasLICQ_rot90 (z : EuclideanSpace ℝ (Fin 2))
    (hlicq : fourCycleNLP.HasLICQ z) : fourCycleNLP.HasLICQ (rot90 z) := by
  rw [fourCycleNLP.hasLICQ_iff_forall_eq_zero] at hlicq ⊢
  intro lam μ hsupp hsum
  have hsupp' : ∀ j, j ∉ fourCycleNLP.activeSet z → unrotEta μ j = 0 := by
    intro j hj
    have hact : ∀ k : Fin 4, fourCycleNLP.r (rot90 z) k = (rotEta (fourCycleNLP.r z)) k := by
      intro k; fin_cases k <;> simp [fourCycleNLP_r_apply, rotEta, rot90, vec2]
    fin_cases j
    · dsimp at hj ⊢; refine hsupp 1 fun h0 ↦ hj ?_
      rw [NLProblem.mem_activeSet_iff] at h0 ⊢; have hk := hact 1
      simp only [rotEta, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at hk
      linarith
    · dsimp at hj ⊢; refine hsupp 2 fun h0 ↦ hj ?_
      rw [NLProblem.mem_activeSet_iff] at h0 ⊢; have hk := hact 2
      simp only [rotEta, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at hk; linarith
    · dsimp at hj ⊢; refine hsupp 3 fun h0 ↦ hj ?_
      rw [NLProblem.mem_activeSet_iff] at h0 ⊢; have hk := hact 3
      simp only [rotEta, WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons] at hk; linarith
    · dsimp at hj ⊢; refine hsupp 0 fun h0 ↦ hj ?_
      rw [NLProblem.mem_activeSet_iff] at h0 ⊢; have hk := hact 0
      simp only [rotEta, WithLp.ofLp_toLp, Matrix.cons_val_zero] at hk; linarith
  have hsum' : fourCycleNLP.jacobianHTranspose z (-lam) +
      WithLp.toLp 2 (fourCycleNLP.Aᵀ *ᵥ (unrotEta μ).ofLp) = 0 := by
    have hrot_eq : rot90 (fourCycleNLP.jacobianHTranspose z (-lam) +
        WithLp.toLp 2 (fourCycleNLP.Aᵀ *ᵥ (unrotEta μ).ofLp)) =
        fourCycleNLP.jacobianHTranspose (rot90 z) lam +
          WithLp.toLp 2 (fourCycleNLP.Aᵀ *ᵥ μ.ofLp) := by
      simp only [NLProblem.jacobianHTranspose_def, Fin.sum_univ_one, gradient_fourCycleNLP_hComp0]
      ext k; fin_cases k <;>
        simp [rot90, unrotEta, vec2, fourCycleNLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
        ring
    rw [hsum] at hrot_eq; ext k; fin_cases k
    · dsimp; simpa [rot90, vec2] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hrot_eq
    · dsimp; have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hrot_eq
      dsimp [rot90, vec2] at h0; linarith
  obtain ⟨hlam0, hμ0⟩ := hlicq (-lam) (unrotEta μ) hsupp' hsum'
  refine ⟨neg_eq_zero.mp hlam0, ?_⟩
  rw [← rotEta_unrotEta μ, hμ0]; ext j; fin_cases j <;> rfl

private lemma base_hasLICQ : fourCycleNLP.HasLICQ (vec2 1 0) := by
  rw [fourCycleNLP.hasLICQ_iff_forall_eq_zero]
  intro lam μ hsupp hsum
  have hμ1 : μ 1 = 0 := hsupp 1 (by simp [NLProblem.mem_activeSet_iff, fourCycleNLP_r_apply, vec2])
  have hμ2 : μ 2 = 0 := hsupp 2 (by
    rw [NLProblem.mem_activeSet_iff, fourCycleNLP_r_apply]; dsimp [vec2]; norm_num)
  have hμ3 : μ 3 = 0 := hsupp 3 (by simp [NLProblem.mem_activeSet_iff, fourCycleNLP_r_apply, vec2])
  rw [NLProblem.jacobianHTranspose_def, Fin.sum_univ_one, gradient_fourCycleNLP_hComp0] at hsum
  have hc0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hsum
  have hc1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hsum
  simp only [vec2, fourCycleNLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.transpose_apply, Matrix.of_apply, hμ1, hμ2, hμ3] at hc0 hc1
  have hlam0 : lam 0 = 0 := by norm_num at hc1; linarith
  have hμ0 : μ 0 = 0 := by rw [hlam0] at hc0; norm_num at hc0; linarith
  refine ⟨by ext i; fin_cases i; dsimp; exact hlam0,
    by ext j; fin_cases j <;> dsimp <;> assumption⟩

private lemma base_errorMult1_ne_zero (νStar : EuclideanSpace ℝ (Fin 1))
    (ηStar : EuclideanSpace ℝ (Fin 4)) (hη : ηStar ∈ posOrthant 4) :
    fourCycleNLP.errorMult1 (vec2 1 0) νStar ηStar ≠ 0 := by
  intro herr0; rw [NLProblem.errorMult1_def] at herr0
  have hg_sq : ‖fourCycleNLP.lagrangianGradX (vec2 1 0) νStar ηStar‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖fourCycleNLP.lagrangianGradX (vec2 1 0) νStar ηStar‖,
      sq_nonneg ‖compMin (-fourCycleNLP.r (vec2 1 0)) ηStar‖]
  have hc_sq : ‖compMin (-fourCycleNLP.r (vec2 1 0)) ηStar‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖fourCycleNLP.lagrangianGradX (vec2 1 0) νStar ηStar‖,
      sq_nonneg ‖compMin (-fourCycleNLP.r (vec2 1 0)) ηStar‖]
  have hg0 : fourCycleNLP.lagrangianGradX (vec2 1 0) νStar ηStar = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hg_sq)
  have hc0 : compMin (-fourCycleNLP.r (vec2 1 0)) ηStar = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hc_sq)
  rw [compMin_eq_zero_iff] at hc0
  have hη1 : ηStar 1 = 0 := by simpa [fourCycleNLP_r_apply, vec2] using (hc0 1).2.2
  have hη2 : ηStar 2 = 0 := by
    have h := (hc0 2).2.2
    simp only [fourCycleNLP_r_apply, vec2, PiLp.neg_apply, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h; linarith
  have hη3 : ηStar 3 = 0 := by simpa [fourCycleNLP_r_apply, vec2] using (hc0 3).2.2
  rw [fourCycleNLP_lagrangianGradX] at hg0
  have hg_c0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hg0
  have hg_c1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hg0
  simp only [vec2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply,
    hη1, hη2, hη3] at hg_c0 hg_c1
  linarith [mem_posOrthant_iff.mp hη 0]

private lemma base_step2aSet_eq :
    fourCycleNLP.step2aSet (vec2 1 0) (1 / 64 : ℝ) = {(vec1 4, 0)} := by
  have hid : ∀ (ν : EuclideanSpace ℝ (Fin 1)) (η : EuclideanSpace ℝ (Fin 4)),
      fourCycleNLP.step2aObj (vec2 1 0) (1 / 64 : ℝ) (ν, η) -
        fourCycleNLP.step2aObj (vec2 1 0) (1 / 64 : ℝ) (vec1 4, 0) =
      (1 / 2 : ℝ) * η 0 + (3 / 2 : ℝ) * η 2 + 2 * η 3 +
        ((1 / 4 : ℝ) * (ν 0 - 4) + η 0 - η 2) ^ 2 +
        ((1 / 4 : ℝ) * (ν 0 - 4) + η 1 - η 3) ^ 2 +
        (1 / 64 : ℝ) * ((ν 0 - 4) ^ 2 + η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) := fun ν η ↦ by
    simp only [NLProblem.step2aObj_apply, NLProblem.errorMult0_def, fourCycleNLP_lagrangianGradX,
      fourCycleNLP_r_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_four,
      vec2, vec1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply, Real.norm_eq_abs,
      sq_abs]; ring
  ext ⟨ν, η⟩
  simp only [NLProblem.mem_step2aSet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hη_pos, hmin⟩
    have hle := hmin (vec1 4, 0) (zero_mem_posOrthant 4)
    have hdiff := hid ν η
    have h0 := mem_posOrthant_iff.mp hη_pos 0
    have h2 := mem_posOrthant_iff.mp hη_pos 2
    have h3 := mem_posOrthant_iff.mp hη_pos 3
    have hsum_sq : (ν 0 - 4) ^ 2 + η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ((1 / 4 : ℝ) * (ν 0 - 4) + η 0 - η 2),
        sq_nonneg ((1 / 4 : ℝ) * (ν 0 - 4) + η 1 - η 3)]
    have hsq0 : ∀ t : ℝ, t ^ 2 ≤ (ν 0 - 4) ^ 2 + η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2 →
        t = 0 := fun t ht ↦ sq_eq_zero_iff.mp (le_antisymm (ht.trans hsum_sq) (sq_nonneg t))
    have hν0 : ν 0 = 4 := by
      have h := hsq0 (ν 0 - 4) (by
        linarith [sq_nonneg (η 0), sq_nonneg (η 1), sq_nonneg (η 2), sq_nonneg (η 3)])
      linarith
    have hη0 := hsq0 (η 0) (by
      linarith [sq_nonneg (ν 0 - 4), sq_nonneg (η 1), sq_nonneg (η 2), sq_nonneg (η 3)])
    have hη1 := hsq0 (η 1) (by
      linarith [sq_nonneg (ν 0 - 4), sq_nonneg (η 0), sq_nonneg (η 2), sq_nonneg (η 3)])
    have hη2 := hsq0 (η 2) (by
      linarith [sq_nonneg (ν 0 - 4), sq_nonneg (η 0), sq_nonneg (η 1), sq_nonneg (η 3)])
    have hη3 := hsq0 (η 3) (by
      linarith [sq_nonneg (ν 0 - 4), sq_nonneg (η 0), sq_nonneg (η 1), sq_nonneg (η 2)])
    exact ⟨by ext i; fin_cases i; dsimp [vec1]; exact hν0,
      by ext j; fin_cases j <;> dsimp <;> assumption⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨zero_mem_posOrthant 4, fun ⟨ν', η'⟩ hη' ↦ ?_⟩
    have hdiff := hid ν' η'
    nlinarith [mem_posOrthant_iff.mp hη' 0, mem_posOrthant_iff.mp hη' 2,
      mem_posOrthant_iff.mp hη' 3, sq_nonneg ((1 / 4 : ℝ) * (ν' 0 - 4) + η' 0 - η' 2),
      sq_nonneg ((1 / 4 : ℝ) * (ν' 0 - 4) + η' 1 - η' 3), sq_nonneg (ν' 0 - 4),
      sq_nonneg (η' 0), sq_nonneg (η' 1), sq_nonneg (η' 2), sq_nonneg (η' 3)]

private lemma base_step2cSet_eq :
    fourCycleNLP.step2cSet (vec2 1 0) (vec1 4) 2 = {rot90 (vec2 1 0)} := by
  have hrot_mem : rot90 (vec2 1 0) ∈ fourCycleNLP.step2cConstraint (vec2 1 0) := by
    rw [NLProblem.mem_step2cConstraint_iff, mem_fourCycleNLP_omega_iff]
    refine ⟨by simp [rot90, vec2], ?_⟩
    ext i; fin_cases i; dsimp
    rw [fourCycleNLP.jacobianH_apply
      (contDiff_fourCycleNLP_h.differentiable (by simp) _) _ 0,
      gradient_fourCycleNLP_hComp0, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, rot90, vec2]
  have hparam : ∀ u ∈ fourCycleNLP.step2cConstraint (vec2 1 0),
      0 ≤ u 1 ∧ u 1 ≤ 1 ∧ u = vec2 (1 - u 1) (u 1) := by
    intro u hu_con
    obtain ⟨hu_om, hu_jac⟩ := (fourCycleNLP.mem_step2cConstraint_iff).mp hu_con
    obtain ⟨hu0, hu1, _, _⟩ := (mem_fourCycleNLP_omega_iff u).mp hu_om
    have hj0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hu_jac
    rw [fourCycleNLP.jacobianH_apply
      (contDiff_fourCycleNLP_h.differentiable (by simp) _) _ 0,
      gradient_fourCycleNLP_hComp0, EuclideanSpace.inner_eq_star_dotProduct] at hj0
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, vec2, PiLp.sub_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at hj0
    have hsum1 : u 0 = 1 - u 1 := by linarith
    refine ⟨by linarith, hu1, ?_⟩
    ext k; fin_cases k
    · simpa [vec2] using hsum1
    · simp [vec2]
  have hid : ∀ t : ℝ,
      fourCycleNLP.penalizedLagrangian 2 (vec2 1 0) (vec2 (1 - t) t) (vec1 4) -
        fourCycleNLP.penalizedLagrangian 2 (vec2 1 0) (rot90 (vec2 1 0)) (vec1 4) =
      ((1 - t) / 8) * ((7 - t ^ 3) + t + 23 * t ^ 2) := fun t ↦ by
    simp only [NLProblem.penalizedLagrangian_def, fourCycleNLP, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      rot90, vec2, vec1, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring
  ext u
  simp only [NLProblem.mem_step2cSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hu_con, hmin⟩
    obtain ⟨ht0, ht1, hu_eq⟩ := hparam u hu_con
    have hle := hmin (rot90 (vec2 1 0)) hrot_mem
    rw [hu_eq] at hle ⊢
    have hdiff := hid (u 1)
    have ht3_le : (u 1) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
    have hpos_fac : 6 ≤ (7 - (u 1) ^ 3) + u 1 + 23 * (u 1) ^ 2 := by
      nlinarith [sq_nonneg (u 1)]
    have ht_eq : u 1 = 1 := by nlinarith
    ext k; fin_cases k <;> simp [rot90, vec2, ht_eq]
  · rintro rfl
    refine ⟨hrot_mem, fun u' hu' ↦ ?_⟩
    obtain ⟨ht0, ht1, hu'_eq⟩ := hparam u' hu'
    rw [hu'_eq]
    have hdiff := hid (u' 1)
    have ht3_le : (u' 1) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (u' 1)]
    nlinarith [sq_nonneg (u' 1)]

/-- **Smooth compact four-cycle counterexample to unconditional fixed-penalty Multiplier Step
convergence**: for `P = fourCycleNLP` on the nonempty compact polyhedron `Ω = [-1, 1]^2` with
`f, h ∈ C^∞`, fixed penalty `p_i = 2 ≥ 1`, and regularization `γ = 1 / 64 ∈ (0, 1)`, there is an
infinite Multiplier Step trajectory `(z_i, ν_i, η_i, η'_i)` in which both Dual Step 2a and Primal
Step 2c have unique global minimizers at every iteration, yet every cluster point `z^*` of `(z_i)`
satisfies `P.HasLICQ z^*` while admitting **no** `(ν^*, η^*)` with `η^* ≥ 0` and
`P.errorMult1 z^* ν^* η^* = 0`. -/
theorem not_multiplierStep_fixed_penalty_four_cycle :
    fourCycleNLP.omega.Nonempty ∧
    IsCompact fourCycleNLP.omega ∧
    ContDiff ℝ ⊤ fourCycleNLP.f ∧
    ContDiff ℝ ⊤ fourCycleNLP.h ∧
    ∃ (γ : ℝ) (p : ℕ → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin 2))
      (ν : ℕ → EuclideanSpace ℝ (Fin 1)) (η η' : ℕ → EuclideanSpace ℝ (Fin 4)),
      0 < γ ∧ γ < 1 ∧ (∀ i, 1 ≤ p i) ∧
      (∀ i, z i ∈ fourCycleNLP.omega ∧
        fourCycleNLP.step2aSet (z i) γ = {(ν i, η i)} ∧
        η' i ∈ fourCycleNLP.step2bSet (z i) (ν i) ∧
        fourCycleNLP.step2cSet (z i) (ν i) (p i) = {z (i + 1)}) ∧
      (∀ zStar, MapClusterPt zStar atTop z →
        zStar ∈ fourCycleNLP.omega ∧
        fourCycleNLP.HasLICQ zStar ∧
        ∀ (νStar : EuclideanSpace ℝ (Fin 1)) (ηStar : EuclideanSpace ℝ (Fin 4)),
          ηStar ∈ posOrthant 4 → fourCycleNLP.errorMult1 zStar νStar ηStar ≠ 0) := by
  have hne : fourCycleNLP.omega.Nonempty :=
    ⟨vec2 1 0, (mem_fourCycleNLP_omega_iff _).mpr (by simp [vec2])⟩
  refine ⟨hne, isCompact_fourCycleNLP_omega, contDiff_fourCycleNLP_f, contDiff_fourCycleNLP_h, ?_⟩
  let z₀ := vec2 1 0
  let z (i : ℕ) : EuclideanSpace ℝ (Fin 2) := rot90^[i] z₀
  let ν (i : ℕ) : EuclideanSpace ℝ (Fin 1) := ((-1 : ℝ) ^ i) • vec1 4
  let η (_i : ℕ) : EuclideanSpace ℝ (Fin 4) := 0
  have h2b_ne : ∀ i, (fourCycleNLP.step2bSet (z i) (ν i)).Nonempty := fun i ↦
    fourCycleNLP.nonempty_step2bSet (z i) (ν i)
      (contDiff_fourCycleNLP_f.differentiable (by simp) _)
      (contDiff_fourCycleNLP_h.differentiable (by simp) _)
  let η' (i : ℕ) : EuclideanSpace ℝ (Fin 4) := (h2b_ne i).choose
  have hstep_props : ∀ i : ℕ,
      z i ∈ fourCycleNLP.omega ∧
      fourCycleNLP.HasLICQ (z i) ∧
      (∀ (νStar : EuclideanSpace ℝ (Fin 1)) (ηStar : EuclideanSpace ℝ (Fin 4)),
        ηStar ∈ posOrthant 4 → fourCycleNLP.errorMult1 (z i) νStar ηStar ≠ 0) ∧
      fourCycleNLP.step2aSet (z i) (1 / 64 : ℝ) = {(ν i, 0)} ∧
      fourCycleNLP.step2cSet (z i) (ν i) 2 = {z (i + 1)} := by
    intro i
    induction i with
    | zero =>
      have hz0 : z 0 ∈ fourCycleNLP.omega :=
        (mem_fourCycleNLP_omega_iff _).mpr (by simp [z, z₀, vec2])
      have hν0 : ν 0 = vec1 4 := by simp [ν]
      refine ⟨hz0, base_hasLICQ, base_errorMult1_ne_zero, ?_, ?_⟩
      · simpa [z, z₀, hν0] using base_step2aSet_eq
      · simpa [z, z₀, hν0, Function.iterate_succ_apply'] using base_step2cSet_eq
    | succ i ih =>
      obtain ⟨hz_om, hlicq_i, hno_kkt_i, h2a_i, h2c_i⟩ := ih
      have hz_succ : z (i + 1) = rot90 (z i) := Function.iterate_succ_apply' rot90 i z₀
      have hν_succ : ν (i + 1) = -ν i := by
        simp only [ν, pow_succ, mul_neg, mul_one, neg_smul]
      have hrot_bij : Function.Bijective rot90 :=
        ⟨fun a b hab ↦ by
           rw [← rot90_iter4 a, ← rot90_iter4 b]
           simp [Function.iterate_succ_apply', hab],
         fun b ↦ ⟨rot90^[3] b, by simpa [Function.iterate_succ_apply'] using rot90_iter4 b⟩⟩
      refine ⟨hz_succ ▸ (rot90_mem_omega_iff (z i)).mpr hz_om,
        hz_succ ▸ hasLICQ_rot90 (z i) hlicq_i, ?_, ?_, ?_⟩
      · intro νStar ηStar hηStar herr0
        rw [hz_succ] at herr0
        have heq_err := errorMult1_rot90 (z i) (-νStar) (unrotEta ηStar)
        rw [neg_neg, rotEta_unrotEta, herr0] at heq_err
        exact hno_kkt_i (-νStar) (unrotEta ηStar)
          ((unrotEta_mem_posOrthant_iff ηStar).mpr hηStar) heq_err.symm
      · ext ⟨νc, ηc⟩
        rw [hz_succ, hν_succ]
        have hmem_prev : (-νc, unrotEta ηc) ∈ fourCycleNLP.step2aSet (z i) (1 / 64 : ℝ) ↔
            (νc, ηc) ∈ fourCycleNLP.step2aSet (rot90 (z i)) (1 / 64 : ℝ) := by
          simp only [NLProblem.mem_step2aSet_iff, unrotEta_mem_posOrthant_iff]
          refine and_congr_right fun _ ↦ ⟨fun h ⟨ν', η'⟩ hη' ↦ ?_, fun h ⟨ν', η'⟩ hη' ↦ ?_⟩
          · have hm := h (-ν', unrotEta η') ((unrotEta_mem_posOrthant_iff η').mpr hη')
            have e1 := step2aObj_rot90 (z i) (1 / 64 : ℝ) (-νc) (unrotEta ηc)
            have e2 := step2aObj_rot90 (z i) (1 / 64 : ℝ) (-ν') (unrotEta η')
            rw [neg_neg, rotEta_unrotEta] at e1 e2
            linarith
          · have hm := h (-ν', rotEta η') ((rotEta_mem_posOrthant_iff η').mpr hη')
            have e1 := step2aObj_rot90 (z i) (1 / 64 : ℝ) (-νc) (unrotEta ηc)
            have e2 := step2aObj_rot90 (z i) (1 / 64 : ℝ) ν' η'
            rw [neg_neg, rotEta_unrotEta] at e1
            linarith
        rw [← hmem_prev, h2a_i]
        simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [← neg_neg νc, h1], ?_⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, neg_neg], by rw [h2]; ext j; fin_cases j <;> rfl⟩⟩
        rw [← rotEta_unrotEta ηc, h2]; ext j; fin_cases j <;> rfl
      · ext u
        obtain ⟨u₀, rfl⟩ := hrot_bij.2 u
        have hz_succ2 : z (i + 2) = rot90 (z (i + 1)) :=
          Function.iterate_succ_apply' rot90 (i + 1) z₀
        rw [hz_succ2, hz_succ, hν_succ]
        have hmem_prev : u₀ ∈ fourCycleNLP.step2cSet (z i) (ν i) 2 ↔
            rot90 u₀ ∈ fourCycleNLP.step2cSet (rot90 (z i)) (-ν i) 2 := by
          simp only [NLProblem.mem_step2cSet_iff, rot90_mem_step2cConstraint_iff]
          refine and_congr_right fun _ ↦ ⟨fun h u' hu' ↦ ?_, fun h u' hu' ↦ ?_⟩
          · obtain ⟨v', rfl⟩ := hrot_bij.2 u'
            rw [penalizedLagrangian_rot90, penalizedLagrangian_rot90]
            exact h v' ((rot90_mem_step2cConstraint_iff (z i) v').mp hu')
          · have hm := h (rot90 u') ((rot90_mem_step2cConstraint_iff (z i) u').mpr hu')
            rwa [penalizedLagrangian_rot90, penalizedLagrangian_rot90] at hm
        rw [← hmem_prev, h2c_i, Set.mem_singleton_iff, Set.mem_singleton_iff, ← hz_succ]
        exact ⟨fun h ↦ by rw [h], fun h ↦ hrot_bij.1 h⟩
  refine ⟨1 / 64, fun _ ↦ 2, z, ν, η, η', by norm_num, by norm_num, fun _ ↦ by norm_num,
    fun i ↦ ⟨(hstep_props i).1, (hstep_props i).2.2.2.1, (h2b_ne i).choose_spec,
      (hstep_props i).2.2.2.2⟩, fun zStar hcl ↦ ?_⟩
  let S₄ : Set (EuclideanSpace ℝ (Fin 2)) := {z 0, z 1, z 2, z 3}
  have hz_per : ∀ r q : ℕ, z (r + 4 * q) = z r := fun r q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep4 : z (r + 4 * q + 4) = z (r + 4 * q) := by
        dsimp only [z]
        rw [Nat.add_comm _ 4, Function.iterate_add_apply, rot90_iter4]
      simpa [Nat.mul_succ, Nat.add_assoc] using hstep4.trans ih
  have hz_mem_S₄ : ∀ i : ℕ, z i ∈ S₄ := fun i ↦ by
    have hdiv := (Nat.mod_add_div i 4).symm
    have heq : z i = z (i % 4) := by conv_lhs => rw [hdiv]; exact hz_per (i % 4) (i / 4)
    rw [heq]
    have hlt : i % 4 < 4 := Nat.mod_lt i (Nat.zero_lt_succ 3)
    rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h0 | h1 | h2 | h3
    · rw [h0]; exact Set.mem_insert _ _
    · rw [h1]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [h2]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [h3]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hS₄_closed : IsClosed S₄ :=
    (((Set.finite_singleton (z 3)).insert (z 2)).insert (z 1)).insert (z 0) |>.isClosed
  have hzStar_S₄ : zStar ∈ S₄ := by
    by_contra hnot
    have hfreq := (mapClusterPt_iff_frequently.mp hcl) S₄ᶜ (hS₄_closed.isOpen_compl.mem_nhds hnot)
    obtain ⟨i, hi⟩ := hfreq.exists
    exact hi (hz_mem_S₄ i)
  rcases hzStar_S₄ with rfl | rfl | rfl | rfl
  · exact ⟨(hstep_props 0).1, (hstep_props 0).2.1, (hstep_props 0).2.2.1⟩
  · exact ⟨(hstep_props 1).1, (hstep_props 1).2.1, (hstep_props 1).2.2.1⟩
  · exact ⟨(hstep_props 2).1, (hstep_props 2).2.1, (hstep_props 2).2.2.1⟩
  · exact ⟨(hstep_props 3).1, (hstep_props 3).2.1, (hstep_props 3).2.2.1⟩

end FourCycleCounterexample

namespace NLProblem

variable {n ℓ m : ℕ}

/-! ### 2. Repaired Subsequential Convergence of the Multiplier Step -/

private lemma tendsto_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_gradient_of_contDiffAt {k : ℕ} {g : EuclideanSpace ℝ (Fin k) → ℝ}
    {x : EuclideanSpace ℝ (Fin k)} (hg : ContDiffAt ℝ 1 g x) :
    ContinuousAt (∇ g) x := by
  have hfd : ContinuousAt (fderiv ℝ g) x := (hg.fderiv_right (m := 0) le_rfl).continuousAt
  have heq : ∇ g = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm ∘ fderiv ℝ g :=
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm.continuous.continuousAt.comp
    hfd

private lemma continuousAt_gradient_hComp_of_contDiffAt (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} (hh : ContDiffAt ℝ 1 P.h x) (i : Fin ℓ) :
    ContinuousAt (∇ (P.hComp i)) x :=
  continuousAt_gradient_of_contDiffAt (((P.contDiffAt_h_iff).1 hh) i)

/-- **Repaired Multiplier Step convergence under linear `E_{m,1}` decrease**: if `P.omega` is
compact, `f` and `h` are `C^1` on `P.omega`, `z i ∈ P.omega`, `η' i ∈ posOrthant m`, and
`E_{m,1}(z_{i+1}, ν_{i+1}, η'_{i+1}) ≤ δ E_{m,1}(z_i, ν_i, η'_i)` with `δ < 1`, then `z` has a
convergent subsequence `z (φ k) → zStar ∈ P.omega`, and whenever `P.HasLICQ zStar` holds there
exist `νStar` and `ηStar ∈ P.step2bSet zStar νStar` with `P.errorMult1 zStar νStar ηStar = 0`. -/
theorem multiplierStep_subseq_of_linear_decrease (P : NLProblem n ℓ m)
    (hcomp : IsCompact P.omega) (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {ν : ℕ → EuclideanSpace ℝ (Fin ℓ)}
    {η' : ℕ → EuclideanSpace ℝ (Fin m)} {δ : ℝ} (hz : ∀ i, z i ∈ P.omega)
    (hη' : ∀ i, η' i ∈ posOrthant m) (hδ_lt : δ < 1)
    (hdec : ∀ i, P.errorMult1 (z (i + 1)) (ν (i + 1)) (η' (i + 1)) ≤
      δ * P.errorMult1 (z i) (ν i) (η' i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ zStar ∈ P.omega, Tendsto (z ∘ φ) atTop (𝓝 zStar) ∧
      (P.HasLICQ zStar → ∃ νStar : EuclideanSpace ℝ (Fin ℓ),
        ∃ ηStar ∈ P.step2bSet zStar νStar, P.errorMult1 zStar νStar ηStar = 0) := by
  obtain ⟨zStar, hzStar, φ, hφ_mono, hz_conv⟩ := hcomp.tendsto_subseq hz
  refine ⟨φ, hφ_mono, zStar, hzStar, hz_conv, fun hlicq ↦ ?_⟩
  have hfDiff : ∀ i, DifferentiableAt ℝ P.f (z i) :=
    fun i ↦ (hf _ (hz i)).differentiableAt one_ne_zero
  have hhDiff : ∀ i, DifferentiableAt ℝ P.h (z i) :=
    fun i ↦ (hh _ (hz i)).differentiableAt one_ne_zero
  have hfStarDiff : DifferentiableAt ℝ P.f zStar := (hf zStar hzStar).differentiableAt one_ne_zero
  have hhStarDiff : DifferentiableAt ℝ P.h zStar := (hh zStar hzStar).differentiableAt one_ne_zero
  have hfGradCont : ContinuousAt (∇ P.f) zStar :=
    continuousAt_gradient_of_contDiffAt (hf zStar hzStar)
  have hhGradCont : ∀ i, ContinuousAt (∇ (P.hComp i)) zStar :=
    P.continuousAt_gradient_hComp_of_contDiffAt (hh zStar hzStar)
  let δPos : ℝ := max 0 δ
  have hδPos_nn : 0 ≤ δPos := le_max_left 0 δ
  have hδPos_lt : δPos < 1 := max_lt zero_lt_one hδ_lt
  have hdec' : ∀ i, P.errorMult1 (z i) (ν i) (η' i) ≤
      δPos ^ i * P.errorMult1 (z 0) (ν 0) (η' 0) := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      calc P.errorMult1 (z (i + 1)) (ν (i + 1)) (η' (i + 1))
          ≤ δ * P.errorMult1 (z i) (ν i) (η' i) := hdec i
        _ ≤ δPos * P.errorMult1 (z i) (ν i) (η' i) :=
            mul_le_mul_of_nonneg_right (le_max_right 0 δ) (P.errorMult1_nonneg _ _ _)
        _ ≤ δPos * (δPos ^ i * P.errorMult1 (z 0) (ν 0) (η' 0)) :=
            mul_le_mul_of_nonneg_left ih hδPos_nn
        _ = δPos ^ (i + 1) * P.errorMult1 (z 0) (ν 0) (η' 0) := by ring
  have herr_zero : Tendsto (fun i ↦ P.errorMult1 (z i) (ν i) (η' i)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i ↦ δPos ^ i * P.errorMult1 (z 0) (ν 0) (η' 0)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδPos_nn hδPos_lt).mul_const
        (P.errorMult1 (z 0) (ν 0) (η' 0))
    exact squeeze_zero (fun i ↦ P.errorMult1_nonneg _ _ _) hdec' hupper
  have herr_sub : Tendsto (fun k ↦ P.errorMult1 (z (φ k)) (ν (φ k)) (η' (φ k))) atTop (𝓝 0) :=
    herr_zero.comp hφ_mono.tendsto_atTop
  have hgrad_zero : Tendsto (fun k ↦ ‖P.lagrangianGradX (z (φ k)) (ν (φ k)) (η' (φ k))‖)
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖P.lagrangianGradX (z (φ k)) (ν (φ k)) (η' (φ k))‖ ^ 2)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ by
          rw [errorMult1_def]
          linarith [sq_nonneg ‖compMin (-P.r (z (φ k))) (η' (φ k))‖])
        herr_sub
    simpa using hsq.sqrt
  have hcomp_zero : Tendsto (fun k ↦ compMin (-P.r (z (φ k))) (η' (φ k))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖compMin (-P.r (z (φ k))) (η' (φ k))‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ by
          rw [errorMult1_def]
          linarith [sq_nonneg ‖P.lagrangianGradX (z (φ k)) (ν (φ k)) (η' (φ k))‖])
        herr_sub
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hsq.sqrt)
  classical
  have hinact_zero : ∀ j : Fin m, j ∉ P.activeSet zStar →
      Tendsto (fun k ↦ η' (φ k) j) atTop (𝓝 0) := fun j hj_not ↦ by
    have hr_neg : P.r zStar j < 0 :=
      lt_of_le_of_ne (P.mem_omega_iff.mp hzStar j) (P.mem_activeSet_iff.not.mp hj_not)
    have hpos : 0 < -P.r zStar j / 2 := by linarith
    have hr_cont : Continuous (fun x ↦ -P.r x j) := (P.contDiff_r_comp j (k := 0)).continuous.neg
    have hr_ev : ∀ᶠ k in atTop, -P.r zStar j / 2 < -P.r (z (φ k)) j :=
      ((hr_cont.tendsto zStar).comp hz_conv).eventually
        (lt_mem_nhds (by linarith : -P.r zStar j / 2 < -P.r zStar j))
    have hc_j : Tendsto (fun k ↦ min (-P.r (z (φ k)) j) (η' (φ k) j)) atTop (𝓝 0) := by
      have hcn : Tendsto (fun k ↦ ‖compMin (-P.r (z (φ k))) (η' (φ k))‖) atTop (𝓝 0) := by
        simpa using hcomp_zero.norm
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hcn
      simpa only [compMin_apply, PiLp.neg_apply] using
        PiLp.norm_apply_le (compMin (-P.r (z (φ k))) (η' (φ k))) j
    have hc_ev : ∀ᶠ k in atTop, min (-P.r (z (φ k)) j) (η' (φ k) j) < -P.r zStar j / 2 :=
      hc_j.eventually (gt_mem_nhds hpos)
    refine hc_j.congr' ?_
    filter_upwards [hr_ev, hc_ev] with k hk_r hk_c
    exact min_eq_right (le_of_not_gt fun hgt ↦ (lt_min hk_r (hk_r.trans hgt)).not_gt hk_c)
  let ηAct (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun j ↦ if j ∈ P.activeSet zStar then η' (φ k) j else 0)
  let ηInact (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun j ↦ if j ∈ P.activeSet zStar then 0 else η' (φ k) j)
  have hη_split : ∀ k, η' (φ k) = ηAct k + ηInact k := fun k ↦ by
    ext j; simp only [ηAct, ηInact, PiLp.add_apply]; split_ifs <;> simp
  have hηInact_zero : Tendsto ηInact atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖ηInact k‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun k ↦ ‖ηInact k‖ ^ 2) = fun k ↦ ∑ j : Fin m, ‖ηInact k j‖ ^ 2 :=
        funext fun k ↦ EuclideanSpace.norm_sq_eq (ηInact k)
      rw [heq, show (0 : ℝ) = ∑ _j : Fin m, 0 by simp]
      refine tendsto_sum_finset _ fun j _ ↦ ?_
      by_cases hj : j ∈ P.activeSet zStar
      · simp [ηInact, hj]
      · have h0 : Tendsto (fun k ↦ ‖ηInact k j‖ ^ 2) atTop (𝓝 (‖(0 : ℝ)‖ ^ 2)) := by
          simpa only [ηInact, hj, ite_false] using ((hinact_zero j hj).norm.pow 2)
        simpa using h0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hsq.sqrt)
  obtain ⟨M, hM_pos, U, hU_nhds, hcoerc⟩ := hlicq.exists_uniform_coercivity hhGradCont
  have hzU_ev : ∀ᶠ k in atTop, z (φ k) ∈ U := hz_conv.eventually hU_nhds
  have hgradF_conv : Tendsto (fun k ↦ ∇ P.f (z (φ k))) atTop (𝓝 (∇ P.f zStar)) :=
    hfGradCont.tendsto.comp hz_conv
  have hAT_inact_zero : Tendsto (fun k ↦ matrixCLM P.Aᵀ (ηInact k)) atTop (𝓝 0) := by
    have h := ((matrixCLM P.Aᵀ).continuous.tendsto 0).comp hηInact_zero
    rwa [map_zero] at h
  have hbdd_ev : ∀ᶠ k in atTop,
      ‖(ν (φ k), η' (φ k))‖ ≤ M * (‖∇ P.f zStar‖ + 1 + 1 + 1) + 1 := by
    have hf_ev : ∀ᶠ k in atTop, ‖∇ P.f (z (φ k))‖ < ‖∇ P.f zStar‖ + 1 :=
      hgradF_conv.norm.eventually (gt_mem_nhds (by linarith))
    have hg_ev : ∀ᶠ k in atTop, ‖P.lagrangianGradX (z (φ k)) (ν (φ k)) (η' (φ k))‖ < 1 :=
      hgrad_zero.eventually (gt_mem_nhds zero_lt_one)
    have hai_ev : ∀ᶠ k in atTop, ‖matrixCLM P.Aᵀ (ηInact k)‖ < 1 :=
      (by simpa using hAT_inact_zero.norm :
        Tendsto (fun k ↦ ‖matrixCLM P.Aᵀ (ηInact k)‖) atTop (𝓝 0)).eventually
        (gt_mem_nhds zero_lt_one)
    have hi_ev : ∀ᶠ k in atTop, ‖ηInact k‖ < 1 :=
      (by simpa using hηInact_zero.norm :
        Tendsto (fun k ↦ ‖ηInact k‖) atTop (𝓝 0)).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hzU_ev, hf_ev, hg_ev, hai_ev, hi_ev] with k hkU hkf hkg hkai hki
    have hsupp : ∀ j, j ∉ P.activeSet zStar → ηAct k j = 0 := fun j hj ↦ by simp [ηAct, hj]
    have hcoe := hcoerc (z (φ k)) hkU (ν (φ k)) (ηAct k) hsupp
    have hlag_eq : P.jacobianHTranspose (z (φ k)) (ν (φ k)) +
        WithLp.toLp 2 (P.Aᵀ *ᵥ (ηAct k).ofLp) =
        P.lagrangianGradX (z (φ k)) (ν (φ k)) (η' (φ k)) - ∇ P.f (z (φ k)) -
          matrixCLM P.Aᵀ (ηInact k) := by
      rw [P.lagrangianGradX_eq _ _ (hfDiff (φ k)) (hhDiff (φ k)), hη_split k, WithLp.ofLp_add,
        Matrix.mulVec_add, WithLp.toLp_add, matrixCLM_apply]; abel
    have hrhs_le : ‖P.jacobianHTranspose (z (φ k)) (ν (φ k)) +
        WithLp.toLp 2 (P.Aᵀ *ᵥ (ηAct k).ofLp)‖ ≤ ‖∇ P.f zStar‖ + 1 + 1 + 1 := by
      rw [hlag_eq]
      calc ‖P.lagrangianGradX (z (φ k)) (ν (φ k)) (η' (φ k)) - ∇ P.f (z (φ k)) -
            matrixCLM P.Aᵀ (ηInact k)‖
          ≤ ‖P.lagrangianGradX (z (φ k)) (ν (φ k)) (η' (φ k)) - ∇ P.f (z (φ k))‖ +
              ‖matrixCLM P.Aᵀ (ηInact k)‖ := norm_sub_le _ _
        _ ≤ ‖P.lagrangianGradX (z (φ k)) (ν (φ k)) (η' (φ k))‖ + ‖∇ P.f (z (φ k))‖ +
              ‖matrixCLM P.Aᵀ (ηInact k)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ‖∇ P.f zStar‖ + 1 + 1 + 1 := by linarith
    have hη_tri : ‖η' (φ k)‖ ≤ ‖ηAct k‖ + ‖ηInact k‖ := by
      rw [hη_split k]; exact norm_add_le _ _
    have hprod_norm : ‖(ν (φ k), η' (φ k))‖ ≤ ‖ν (φ k)‖ + ‖η' (φ k)‖ :=
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hbdd_ev
  let R := M * (‖∇ P.f zStar‖ + 1 + 1 + 1) + 1
  have hmem_ball : ∀ k : ℕ, (ν (φ (k + K₀)), η' (φ (k + K₀))) ∈ Metric.closedBall 0 R := by
    intro k; rw [Metric.mem_closedBall, dist_zero_right]; exact hK₀ (k + K₀) (Nat.le_add_left _ _)
  obtain ⟨⟨νStar, ηStar⟩, -, ψ, hψ_mono, hpair_conv⟩ :=
    (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) R).tendsto_subseq hmem_ball
  let idx (k : ℕ) : ℕ := φ (ψ k + K₀)
  have hidx_z : Tendsto (fun k ↦ z (idx k)) atTop (𝓝 zStar) :=
    hz_conv.comp ((hψ_mono.add_const K₀).tendsto_atTop)
  have hν_conv : Tendsto (fun k ↦ ν (idx k)) atTop (𝓝 νStar) :=
    (continuous_fst.tendsto _).comp hpair_conv
  have hη_conv : Tendsto (fun k ↦ η' (idx k)) atTop (𝓝 ηStar) :=
    (continuous_snd.tendsto _).comp hpair_conv
  have hηStar_pos : ηStar ∈ posOrthant m :=
    (isClosed_posOrthant m).mem_of_tendsto hη_conv (Eventually.of_forall fun k ↦ hη' (idx k))
  have hlag_conv : Tendsto (fun k ↦ P.lagrangianGradX (z (idx k)) (ν (idx k)) (η' (idx k)))
      atTop (𝓝 (P.lagrangianGradX zStar νStar ηStar)) := by
    have heq : (fun k ↦ P.lagrangianGradX (z (idx k)) (ν (idx k)) (η' (idx k))) =
        fun k ↦ ∇ P.f (z (idx k)) +
          (∑ i : Fin ℓ, ν (idx k) i • ∇ (P.hComp i) (z (idx k))) +
          matrixCLM P.Aᵀ (η' (idx k)) := funext fun k ↦ by
      rw [P.lagrangianGradX_eq _ _ (hfDiff (idx k)) (hhDiff (idx k)), jacobianHTranspose_def,
        matrixCLM_apply]
    rw [heq, P.lagrangianGradX_eq _ _ hfStarDiff hhStarDiff, jacobianHTranspose_def,
      ← matrixCLM_apply]
    refine ((hfGradCont.tendsto.comp hidx_z).add ?_).add
      (((matrixCLM P.Aᵀ).continuous.tendsto ηStar).comp hη_conv)
    refine tendsto_sum_finset _ fun i _ ↦ ?_
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto νStar).comp hν_conv).smul
      ((hhGradCont i).tendsto.comp hidx_z)
  have hcomp_conv : Tendsto (fun k ↦ compMin (-P.r (z (idx k))) (η' (idx k)))
      atTop (𝓝 (compMin (-P.r zStar) ηStar)) := by
    have hr_conv : Tendsto (fun k ↦ -P.r (z (idx k))) atTop (𝓝 (-P.r zStar)) :=
      ((P.contDiff_r (k := 0)).continuous.neg.tendsto zStar).comp hidx_z
    exact (continuous_compMin.tendsto (-P.r zStar, ηStar)).comp (hr_conv.prodMk_nhds hη_conv)
  have herr_conv : Tendsto (fun k ↦ P.errorMult1 (z (idx k)) (ν (idx k)) (η' (idx k)))
      atTop (𝓝 (P.errorMult1 zStar νStar ηStar)) := by
    simp only [errorMult1_def]
    exact (hlag_conv.norm.pow 2).add (hcomp_conv.norm.pow 2)
  have herr_lim_zero : P.errorMult1 zStar νStar ηStar = 0 :=
    tendsto_nhds_unique herr_conv (herr_sub.comp ((hψ_mono.add_const K₀).tendsto_atTop))
  refine ⟨νStar, ηStar, P.mem_step2bSet_iff.mpr ⟨hηStar_pos, fun η hη ↦ ?_⟩, herr_lim_zero⟩
  rw [herr_lim_zero]; exact P.errorMult1_nonneg zStar νStar η

/-- **Repaired Multiplier Step convergence under bounded penalty and vanishing primal step**:
if `P.omega` is compact, `f` and `h` are `C^1` on `P.omega`, `(ν i, η i) ∈ P.step2aSet (z i) γ`
(`0 < γ`), `z (i + 1) ∈ P.step2cSet (z i) (ν i) (p i)` with `0 ≤ p i ≤ Pmax`, and
`z (i + 1) - z i → 0`, then `z` has a convergent subsequence `z (φ k) → zStar ∈ P.omega`, and
whenever `P.HasLICQ zStar` holds there exist `νStar` and `ηStar ∈ P.step2bSet zStar νStar` with
`P.errorMult1 zStar νStar ηStar = 0`. -/
theorem multiplierStep_subseq_of_step_zero (P : NLProblem n ℓ m)
    (hcomp : IsCompact P.omega) (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {ν : ℕ → EuclideanSpace ℝ (Fin ℓ)}
    {η : ℕ → EuclideanSpace ℝ (Fin m)} {p : ℕ → ℝ} {γ Pmax : ℝ}
    (hz : ∀ i, z i ∈ P.omega) (hγ_pos : 0 < γ)
    (hp_bdd : ∀ i, 0 ≤ p i ∧ p i ≤ Pmax)
    (h2a : ∀ i, (ν i, η i) ∈ P.step2aSet (z i) γ)
    (h2c : ∀ i, z (i + 1) ∈ P.step2cSet (z i) (ν i) (p i))
    (hstep_zero : Tendsto (fun i ↦ z (i + 1) - z i) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ zStar ∈ P.omega,
      Tendsto (z ∘ φ) atTop (𝓝 zStar) ∧
      (P.HasLICQ zStar → ∃ νStar : EuclideanSpace ℝ (Fin ℓ),
        ∃ ηStar ∈ P.step2bSet zStar νStar, P.errorMult1 zStar νStar ηStar = 0) := by
  obtain ⟨zStar, hzStar, φ, hφ_mono, hz_conv⟩ := hcomp.tendsto_subseq hz
  refine ⟨φ, hφ_mono, zStar, hzStar, hz_conv, fun hlicq ↦ ?_⟩
  let zk (k : ℕ) := z (φ k)
  let uk (k : ℕ) := z (φ k + 1)
  have hfDiffZ : ∀ k, DifferentiableAt ℝ P.f (zk k) :=
    fun k ↦ (hf _ (hz (φ k))).differentiableAt one_ne_zero
  have hhDiffZ : ∀ k, DifferentiableAt ℝ P.h (zk k) :=
    fun k ↦ (hh _ (hz (φ k))).differentiableAt one_ne_zero
  have hfDiffU : ∀ k, DifferentiableAt ℝ P.f (uk k) :=
    fun k ↦ (hf _ (hz (φ k + 1))).differentiableAt one_ne_zero
  have hhDiffU : ∀ k, DifferentiableAt ℝ P.h (uk k) :=
    fun k ↦ (hh _ (hz (φ k + 1))).differentiableAt one_ne_zero
  have hfStarDiff : DifferentiableAt ℝ P.f zStar := (hf zStar hzStar).differentiableAt one_ne_zero
  have hhStarDiff : DifferentiableAt ℝ P.h zStar := (hh zStar hzStar).differentiableAt one_ne_zero
  have hhContStar : ContinuousAt P.h zStar := (hh zStar hzStar).continuousAt
  have hfGradCont : ContinuousAt (∇ P.f) zStar :=
    continuousAt_gradient_of_contDiffAt (hf zStar hzStar)
  have hhGradCont : ∀ i, ContinuousAt (∇ (P.hComp i)) zStar :=
    P.continuousAt_gradient_hComp_of_contDiffAt (hh zStar hzStar)
  have huk_conv : Tendsto uk atTop (𝓝 zStar) := by
    have h := hz_conv.add (hstep_zero.comp hφ_mono.tendsto_atTop)
    rw [add_zero] at h
    exact h.congr fun k ↦ by dsimp only [Function.comp_apply, uk]; abel
  obtain ⟨M, hM_pos, U, hU_nhds, hcoerc⟩ := hlicq.exists_uniform_coercivity hhGradCont
  have hzk_U : ∀ᶠ k in atTop, zk k ∈ U := hz_conv.eventually hU_nhds
  have huk_act : ∀ᶠ k in atTop, P.activeSet (uk k) ⊆ P.activeSet zStar :=
    huk_conv.eventually (P.eventually_activeSet_subset zStar)
  let Pk (k : ℕ) : NLProblem n ℓ m :=
    { f := fun y ↦ P.penalizedLagrangian (p (φ k)) (zk k) y (ν (φ k))
      h := fun y ↦ P.jacobianH (zk k) (y - zk k)
      A := P.A
      b := P.b }
  have hPk_grad_h : ∀ (k : ℕ) (i : Fin ℓ) (y : EuclideanSpace ℝ (Fin n)),
      ∇ ((Pk k).hComp i) y = ∇ (P.hComp i) (zk k) := fun k i y ↦ by
    have heq : (Pk k).hComp i = fun w ↦ innerSL ℝ (∇ (P.hComp i) (zk k)) (w - zk k) :=
      funext fun w ↦ P.jacobianH_apply (hhDiffZ k) (w - zk k) i
    rw [heq]
    have hfd : HasFDerivAt (fun w ↦ innerSL ℝ (∇ (P.hComp i) (zk k)) (w - zk k))
        (innerSL ℝ (∇ (P.hComp i) (zk k))) y :=
      ((innerSL ℝ (∇ (P.hComp i) (zk k))).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const (zk k))).congr_fderiv rfl
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hPk_jacT : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin ℓ)),
      (Pk k).jacobianHTranspose y lam = P.jacobianHTranspose (zk k) lam := fun k y lam ↦ by
    simp only [jacobianHTranspose_def, hPk_grad_h]
  have hPk_kkt_ev : ∀ᶠ k in atTop,
      ∃ (μHat : EuclideanSpace ℝ (Fin ℓ)) (ηHat : EuclideanSpace ℝ (Fin m)),
        (Pk k).IsKKT (uk k) μHat ηHat := by
    filter_upwards [hzk_U, huk_act] with k hkU hkAct
    have huk_2c := (P.mem_step2cSet_iff).mp (h2c (φ k))
    have huk_con := (P.mem_step2cConstraint_iff).mp huk_2c.1
    have hfeas : uk k ∈ (Pk k).feasibleSet := by
      rw [mem_feasibleSet_iff]
      exact ⟨huk_con.1, huk_con.2⟩
    have hmin : IsLocalMinOn (Pk k).f (Pk k).feasibleSet (uk k) := by
      refine IsMinOn.isLocalMinOn fun y hy ↦ huk_2c.2 y ?_
      rw [mem_feasibleSet_iff] at hy
      exact (P.mem_step2cConstraint_iff).mpr ⟨hy.1, hy.2⟩
    have hdiff_Pkf : DifferentiableAt ℝ (Pk k).f (uk k) :=
      (P.hasGradientAt_penalizedLagrangian (p (φ k)) (zk k) (ν (φ k))
        (hfDiffU k) (hhDiffU k)).differentiableAt
    have hcd_Pkh : ContDiffAt ℝ 1 (Pk k).h (uk k) :=
      ((fderiv ℝ P.h (zk k)).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    have hlicq_Pk : (Pk k).HasLICQ (uk k) := by
      rw [(Pk k).hasLICQ_iff_forall_eq_zero]
      intro lam μ hsupp hsum
      rw [hPk_jacT] at hsum
      have hsupp' : ∀ j, j ∉ P.activeSet zStar → μ j = 0 :=
        fun j hj ↦ hsupp j fun hmem ↦ hj (hkAct hmem)
      have h0 : ‖lam‖ + ‖μ‖ ≤ 0 := by
        have hc := hcoerc (zk k) hkU lam μ hsupp'
        change ‖lam‖ + ‖μ‖ ≤ M * ‖P.jacobianHTranspose (zk k) lam +
          WithLp.toLp 2 ((Pk k).Aᵀ *ᵥ μ.ofLp)‖ at hc
        rw [hsum, norm_zero, mul_zero] at hc
        exact hc
      exact ⟨norm_le_zero_iff.mp (by linarith [norm_nonneg μ]),
        norm_le_zero_iff.mp (by linarith [norm_nonneg lam])⟩
    exact (Pk k).exists_isKKT_of_isLocalMinOn_hasLICQ hfeas hmin hdiff_Pkf hcd_Pkh hlicq_Pk
  let αk (k : ℕ) : EuclideanSpace ℝ (Fin ℓ) :=
    ν (φ k) + (2 * p (φ k)) • (P.h (uk k) - P.h (zk k))
  have hν_bdd_ev : ∀ᶠ k in atTop, ‖ν (φ k)‖ ≤ Real.sqrt (γ⁻¹ * (‖∇ P.f zStar‖ + 1) ^ 2) := by
    have hf_ev : ∀ᶠ k in atTop, ‖∇ P.f (zk k)‖ ≤ ‖∇ P.f zStar‖ + 1 :=
      (hfGradCont.tendsto.comp hz_conv).norm.eventually (ge_mem_nhds (by linarith))
    filter_upwards [hf_ev] with k hkf
    have h2a_b := P.norm_nu_eta_sq_le_of_mem_step2aSet (hz (φ k)) hγ_pos (h2a (φ k))
      (hfDiffZ k) (hhDiffZ k)
    have hsq : ‖ν (φ k)‖ ^ 2 ≤ γ⁻¹ * (‖∇ P.f zStar‖ + 1) ^ 2 := by
      have h1 : ‖∇ P.f (zk k)‖ ^ 2 ≤ (‖∇ P.f zStar‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hkf 2
      have h2 : γ⁻¹ * ‖∇ P.f (zk k)‖ ^ 2 ≤ γ⁻¹ * (‖∇ P.f zStar‖ + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ_pos.le)
      linarith [sq_nonneg ‖η (φ k)‖]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hΔh_zero : Tendsto (fun k ↦ (2 * p (φ k)) • (P.h (uk k) - P.h (zk k))) atTop (𝓝 0) := by
    have hh_diff : Tendsto (fun k ↦ P.h (uk k) - P.h (zk k)) atTop (𝓝 0) := by
      simpa using (hhContStar.tendsto.comp huk_conv).sub (hhContStar.tendsto.comp hz_conv)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using hh_diff.norm.const_mul (2 * max 0 Pmax))
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two (hp_bdd (φ k)).1)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hp_bdd (φ k)).2.trans (le_max_right 0 Pmax)) zero_le_two)
      (norm_nonneg _)
  let Bα := Real.sqrt (γ⁻¹ * (‖∇ P.f zStar‖ + 1) ^ 2) + 1
  have hα_bdd_ev : ∀ᶠ k in atTop, ‖αk k‖ ≤ Bα := by
    have hΔ_ev : ∀ᶠ k in atTop, ‖(2 * p (φ k)) • (P.h (uk k) - P.h (zk k))‖ < 1 :=
      (by simpa using hΔh_zero.norm :
        Tendsto (fun k ↦ ‖(2 * p (φ k)) • (P.h (uk k) - P.h (zk k))‖) atTop (𝓝 0)).eventually
        (gt_mem_nhds zero_lt_one)
    filter_upwards [hν_bdd_ev, hΔ_ev] with k hν hΔ
    calc ‖αk k‖ ≤ ‖ν (φ k)‖ + ‖(2 * p (φ k)) • (P.h (uk k) - P.h (zk k))‖ := norm_add_le _ _
      _ ≤ Bα := by dsimp [Bα]; linarith
  have hjacT_bdd_ev : ∀ᶠ k in atTop,
      ‖∇ P.f (uk k) + P.jacobianHTranspose (uk k) (αk k)‖ ≤
        (‖∇ P.f zStar‖ + 1) + Bα * ∑ i : Fin ℓ, (‖∇ (P.hComp i) zStar‖ + 1) := by
    have hf_u : ∀ᶠ k in atTop, ‖∇ P.f (uk k)‖ ≤ ‖∇ P.f zStar‖ + 1 :=
      (hfGradCont.tendsto.comp huk_conv).norm.eventually (ge_mem_nhds (by linarith))
    have hh_u : ∀ᶠ k in atTop, ∀ i : Fin ℓ, ‖∇ (P.hComp i) (uk k)‖ ≤ ‖∇ (P.hComp i) zStar‖ + 1 :=
      Filter.eventually_all.mpr fun i ↦
        ((hhGradCont i).tendsto.comp huk_conv).norm.eventually (ge_mem_nhds (by linarith))
    filter_upwards [hf_u, hh_u, hα_bdd_ev] with k hfu hhu hα
    calc ‖∇ P.f (uk k) + P.jacobianHTranspose (uk k) (αk k)‖
        ≤ ‖∇ P.f (uk k)‖ + ‖P.jacobianHTranspose (uk k) (αk k)‖ := norm_add_le _ _
      _ ≤ (‖∇ P.f zStar‖ + 1) + ∑ i : Fin ℓ, ‖αk k i • ∇ (P.hComp i) (uk k)‖ :=
          add_le_add hfu (by rw [jacobianHTranspose_def]; exact norm_sum_le _ _)
      _ ≤ (‖∇ P.f zStar‖ + 1) + ∑ i : Fin ℓ, Bα * (‖∇ (P.hComp i) zStar‖ + 1) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          have hcoord : |αk k i| ≤ Bα :=
            (Real.norm_eq_abs (αk k i) ▸ PiLp.norm_apply_le (αk k) i).trans hα
          exact mul_le_mul hcoord (hhu i) (norm_nonneg _) (by dsimp [Bα]; positivity)
      _ = (‖∇ P.f zStar‖ + 1) + Bα * ∑ i : Fin ℓ, (‖∇ (P.hComp i) zStar‖ + 1) := by
          rw [← Finset.mul_sum]
  let Bg := (‖∇ P.f zStar‖ + 1) + Bα * ∑ i : Fin ℓ, (‖∇ (P.hComp i) zStar‖ + 1)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hPk_kkt_ev.and (hzk_U.and (huk_act.and (hα_bdd_ev.and hjacT_bdd_ev))))
  choose μSeq ηSeq hKKT_seq using fun k : ℕ ↦ (hK₀ (k + K₀) (Nat.le_add_left _ _)).1
  let R := Bα + M * Bg
  have htriple_bdd : ∀ k : ℕ,
      (αk (k + K₀), μSeq k, ηSeq k) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin ℓ) ×
          EuclideanSpace ℝ (Fin m)) R := by
    intro k
    obtain ⟨_, hkU, hkAct, hkα, hkg⟩ := hK₀ (k + K₀) (Nat.le_add_left _ _)
    obtain ⟨hgrad0, _, _, _, hcs⟩ := (Pk (k + K₀)).isKKT_iff _ _ _ |>.mp (hKKT_seq k)
    have hsupp : ∀ j, j ∉ P.activeSet zStar → ηSeq k j = 0 := fun j hj ↦ by
      have hne : P.r (uk (k + K₀)) j ≠ 0 :=
        fun hr0 ↦ hj (hkAct ((P.mem_activeSet_iff).mpr hr0))
      exact (mul_eq_zero.mp (hcs j)).resolve_left hne
    have hdiff_Pkf : DifferentiableAt ℝ (Pk (k + K₀)).f (uk (k + K₀)) :=
      (P.hasGradientAt_penalizedLagrangian (p (φ (k + K₀))) (zk (k + K₀)) (ν (φ (k + K₀)))
        (hfDiffU (k + K₀)) (hhDiffU (k + K₀))).differentiableAt
    have hdiff_Pkh : DifferentiableAt ℝ (Pk (k + K₀)).h (uk (k + K₀)) :=
      ((fderiv ℝ P.h (zk (k + K₀))).contDiff.comp
        (contDiff_id.sub contDiff_const)).differentiable one_ne_zero _
    rw [(Pk (k + K₀)).lagrangianGradX_eq _ _ hdiff_Pkf hdiff_Pkh, hPk_jacT,
      show ∇ (Pk (k + K₀)).f (uk (k + K₀)) =
        ∇ P.f (uk (k + K₀)) + P.jacobianHTranspose (uk (k + K₀)) (αk (k + K₀)) from
        P.gradient_penalizedLagrangian _ _ _ (hfDiffU (k + K₀)) (hhDiffU (k + K₀))] at hgrad0
    have hsum_eq : P.jacobianHTranspose (zk (k + K₀)) (μSeq k) +
        WithLp.toLp 2 (P.Aᵀ *ᵥ (ηSeq k).ofLp) =
        -(∇ P.f (uk (k + K₀)) + P.jacobianHTranspose (uk (k + K₀)) (αk (k + K₀))) :=
      eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hgrad0)
    have hcoe := hcoerc (zk (k + K₀)) hkU (μSeq k) (ηSeq k) hsupp
    rw [hsum_eq, norm_neg] at hcoe
    have h1 : ‖μSeq k‖ + ‖ηSeq k‖ ≤ M * Bg := hcoe.trans (mul_le_mul_of_nonneg_left hkg hM_pos.le)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hp1 : ‖(αk (k + K₀), μSeq k, ηSeq k)‖ ≤ ‖αk (k + K₀)‖ + ‖(μSeq k, ηSeq k)‖ :=
      max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    have hp2 : ‖(μSeq k, ηSeq k)‖ ≤ ‖μSeq k‖ + ‖ηSeq k‖ :=
      max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    exact hp1.trans ((add_le_add hkα (hp2.trans h1)).trans_eq rfl)
  obtain ⟨⟨αStar, μStar, ηStar⟩, -, ψ, hψ_mono, htr_conv⟩ :=
    (isCompact_closedBall _ R).tendsto_subseq htriple_bdd
  have hα_conv : Tendsto (fun k ↦ αk (ψ k + K₀)) atTop (𝓝 αStar) :=
    (continuous_fst.tendsto _).comp htr_conv
  have hμ_conv : Tendsto (fun k ↦ μSeq (ψ k)) atTop (𝓝 μStar) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp htr_conv
  have hη_conv : Tendsto (fun k ↦ ηSeq (ψ k)) atTop (𝓝 ηStar) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp htr_conv
  have hz_sub : Tendsto (fun k ↦ zk (ψ k + K₀)) atTop (𝓝 zStar) :=
    hz_conv.comp ((hψ_mono.add_const K₀).tendsto_atTop)
  have hu_sub : Tendsto (fun k ↦ uk (ψ k + K₀)) atTop (𝓝 zStar) :=
    huk_conv.comp ((hψ_mono.add_const K₀).tendsto_atTop)
  have hηStar_pos : ηStar ∈ posOrthant m :=
    (isClosed_posOrthant m).mem_of_tendsto hη_conv <| Eventually.of_forall fun k ↦
      mem_posOrthant_iff.mpr ((Pk (ψ k + K₀)).isKKT_iff _ _ _ |>.mp (hKKT_seq (ψ k))).2.2.2.1
  have hcs_lim : ∀ j : Fin m, P.r zStar j * ηStar j = 0 := fun j ↦ by
    have hlim : Tendsto (fun k ↦ P.r (uk (ψ k + K₀)) j * ηSeq (ψ k) j) atTop
        (𝓝 (P.r zStar j * ηStar j)) :=
      (((P.contDiff_r_comp j (k := 0)).continuous.tendsto zStar).comp hu_sub).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto ηStar).comp hη_conv)
    have hzero : ∀ k, P.r (uk (ψ k + K₀)) j * ηSeq (ψ k) j = 0 := fun k ↦
      ((Pk (ψ k + K₀)).isKKT_iff _ _ _ |>.mp (hKKT_seq (ψ k))).2.2.2.2 j
    exact tendsto_nhds_unique hlim (by simpa only [hzero] using tendsto_const_nhds)
  have hgrad_lim : P.lagrangianGradX zStar (αStar + μStar) ηStar = 0 := by
    have hzero_seq : ∀ k, (∇ P.f (uk (ψ k + K₀)) +
        P.jacobianHTranspose (uk (ψ k + K₀)) (αk (ψ k + K₀))) +
        P.jacobianHTranspose (zk (ψ k + K₀)) (μSeq (ψ k)) +
        matrixCLM P.Aᵀ (ηSeq (ψ k)) = 0 := fun k ↦ by
      have hg0 := ((Pk (ψ k + K₀)).isKKT_iff _ _ _ |>.mp (hKKT_seq (ψ k))).1
      have hdiff_Pkf : DifferentiableAt ℝ (Pk (ψ k + K₀)).f (uk (ψ k + K₀)) :=
        (P.hasGradientAt_penalizedLagrangian _ _ _ (hfDiffU (ψ k + K₀))
          (hhDiffU (ψ k + K₀))).differentiableAt
      have hdiff_Pkh : DifferentiableAt ℝ (Pk (ψ k + K₀)).h (uk (ψ k + K₀)) :=
        ((fderiv ℝ P.h (zk (ψ k + K₀))).contDiff.comp
          (contDiff_id.sub contDiff_const)).differentiable one_ne_zero _
      rw [(Pk (ψ k + K₀)).lagrangianGradX_eq _ _ hdiff_Pkf hdiff_Pkh, hPk_jacT,
        P.gradient_penalizedLagrangian _ _ _ (hfDiffU (ψ k + K₀))
          (hhDiffU (ψ k + K₀)), ← matrixCLM_apply] at hg0
      exact hg0
    have hconv_lhs : Tendsto (fun k ↦ (∇ P.f (uk (ψ k + K₀)) +
        P.jacobianHTranspose (uk (ψ k + K₀)) (αk (ψ k + K₀))) +
        P.jacobianHTranspose (zk (ψ k + K₀)) (μSeq (ψ k)) +
        matrixCLM P.Aᵀ (ηSeq (ψ k))) atTop
        (𝓝 ((∇ P.f zStar + P.jacobianHTranspose zStar αStar) +
          P.jacobianHTranspose zStar μStar + matrixCLM P.Aᵀ ηStar)) := by
      have hj1 : Tendsto (fun k ↦ P.jacobianHTranspose (uk (ψ k + K₀)) (αk (ψ k + K₀))) atTop
          (𝓝 (P.jacobianHTranspose zStar αStar)) := by
        simp only [jacobianHTranspose_def]
        exact tendsto_sum_finset _ fun i _ ↦
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto αStar).comp hα_conv).smul
            ((hhGradCont i).tendsto.comp hu_sub)
      have hj2 : Tendsto (fun k ↦ P.jacobianHTranspose (zk (ψ k + K₀)) (μSeq (ψ k))) atTop
          (𝓝 (P.jacobianHTranspose zStar μStar)) := by
        simp only [jacobianHTranspose_def]
        exact tendsto_sum_finset _ fun i _ ↦
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto μStar).comp hμ_conv).smul
            ((hhGradCont i).tendsto.comp hz_sub)
      exact (((hfGradCont.tendsto.comp hu_sub |>.add hj1).add
        hj2).add (((matrixCLM P.Aᵀ).continuous.tendsto ηStar).comp hη_conv))
    have hlim0 := tendsto_nhds_unique hconv_lhs (by simpa only [hzero_seq] using tendsto_const_nhds)
    rw [P.lagrangianGradX_eq (αStar + μStar) ηStar hfStarDiff hhStarDiff,
      P.jacobianHTranspose_add, ← matrixCLM_apply, ← add_assoc]
    exact hlim0
  have hcomp0 : compMin (-P.r zStar) ηStar = 0 := by
    rw [compMin_eq_zero_iff]
    exact fun j ↦ ⟨neg_nonneg.mpr (P.mem_omega_iff.mp hzStar j),
      mem_posOrthant_iff.mp hηStar_pos j,
      by rw [PiLp.neg_apply, neg_mul, hcs_lim j, neg_zero]⟩
  have herr0 : P.errorMult1 zStar (αStar + μStar) ηStar = 0 := by
    rw [errorMult1_def, hgrad_lim, hcomp0]; simp
  refine ⟨αStar + μStar, ηStar, P.mem_step2bSet_iff.mpr ⟨hηStar_pos, fun η' hη' ↦ ?_⟩, herr0⟩
  rw [herr0]; exact P.errorMult1_nonneg _ _ _

/-- **Master repaired subsequential convergence theorem for the Multiplier Step**: under compactness
of `P.omega` and `C^1` smoothness of `f` and `h` on `P.omega`, if either the linear `E_{m,1}`
decrease guard of the Local Step algorithm holds or the penalty sequence is bounded with vanishing
primal step `z (i + 1) - z i → 0`, then `z` admits a convergent subsequence `z (φ k) → zStar ∈
P.omega`, and whenever `P.HasLICQ zStar` holds there exist `νStar` and `ηStar ∈ P.step2bSet zStar
νStar` with `P.errorMult1 zStar νStar ηStar = 0`. -/
theorem multiplierStep_subseq (P : NLProblem n ℓ m)
    (hcomp : IsCompact P.omega) (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {ν : ℕ → EuclideanSpace ℝ (Fin ℓ)}
    {η η' : ℕ → EuclideanSpace ℝ (Fin m)} {p : ℕ → ℝ} {γ : ℝ}
    (hz : ∀ i, z i ∈ P.omega) (hη' : ∀ i, η' i ∈ posOrthant m)
    (hregime : (∃ δ < 1, ∀ i,
        P.errorMult1 (z (i + 1)) (ν (i + 1)) (η' (i + 1)) ≤ δ * P.errorMult1 (z i) (ν i) (η' i)) ∨
      (0 < γ ∧ (∃ Pmax, ∀ i, 0 ≤ p i ∧ p i ≤ Pmax) ∧
        (∀ i, (ν i, η i) ∈ P.step2aSet (z i) γ) ∧
        (∀ i, z (i + 1) ∈ P.step2cSet (z i) (ν i) (p i)) ∧
        Tendsto (fun i ↦ z (i + 1) - z i) atTop (𝓝 0))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ zStar ∈ P.omega,
      Tendsto (z ∘ φ) atTop (𝓝 zStar) ∧
      (P.HasLICQ zStar → ∃ νStar : EuclideanSpace ℝ (Fin ℓ),
        ∃ ηStar ∈ P.step2bSet zStar νStar, P.errorMult1 zStar νStar ηStar = 0) := by
  rcases hregime with ⟨δ, hδ, hdec⟩ | ⟨hγ, ⟨Pmax, hp⟩, h2a, h2c, hstep0⟩
  · exact P.multiplierStep_subseq_of_linear_decrease hcomp hf hh hz hη' hδ hdec
  · exact P.multiplierStep_subseq_of_step_zero hcomp hf hh hz hγ hp h2a h2c hstep0

end NLProblem

end Papers.arxiv_2107_07479
