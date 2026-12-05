module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. G. Birgin, J. M. Martínez, "Accelerated
   derivative-free nonlinear least-squares applied to the estimation of Manning coefficients",
   arXiv:2104.02823, https://arxiv.org/abs/2104.02823, DOI:
   https://doi.org/10.1007/s10589-021-00344-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02823.DimensionReduction
public import Papers.arxiv_2104_02823.GeneralFramework
public import Papers.arxiv_2104_02823.SecantAcceleration

/-!
# Practical Nonlinear Least-Squares Algorithm and Global Convergence

This module formalizes the practical derivative-free nonlinear least-squares algorithm (combining
reduced-space trial steps, constrained linear fallback subproblems with target-value Armijo
backtracking, and trial-augmented sequential secant acceleration) and its global convergence theory
from Section 3 of E. G. Birgin and J. M. Martínez, *Accelerated derivative-free nonlinear
least-squares applied to the estimation of Manning coefficients* (`arXiv:2104.02823v1`), proved
under
standard Lean axioms.

## Main declarations

- **Practical nonlinear least-squares step and trajectory predicates**:
  - `Papers.arxiv_2104_02823.IsAlg31ReductionAccepted`,
    `Papers.arxiv_2104_02823.isAlg31ReductionAccepted_def`,
    `Papers.arxiv_2104_02823.isAlg31ReductionAccepted_iff`,
    `Papers.arxiv_2104_02823.isAlg31ReductionAccepted_iff_le`.
  - `Papers.arxiv_2104_02823.IsAlg31Step`, `Papers.arxiv_2104_02823.isAlg31Step_def`,
    `Papers.arxiv_2104_02823.isAlg31Step_iff`,
    `Papers.arxiv_2104_02823.IsAlg31Step.stepsize_pos`,
    `Papers.arxiv_2104_02823.IsAlg31Step.stepsize_le_one`,
    `Papers.arxiv_2104_02823.IsAlg31Step.seminorm_v_eq_one`,
    `Papers.arxiv_2104_02823.IsAlg31Step.isTargetArmijoDescent_trial`,
    `Papers.arxiv_2104_02823.IsAlg31Step.fallback_of_lt_one`.
  - `Papers.arxiv_2104_02823.IsAlg31Run`, `Papers.arxiv_2104_02823.isAlg31Run_def`,
    `Papers.arxiv_2104_02823.isAlg31Run_iff`,
    `Papers.arxiv_2104_02823.IsAlg31Run.step_le_add_eta`,
    `Papers.arxiv_2104_02823.IsAlg31Run.le_init_add_tsum`.
- **Integration with dimension reduction and sequential secant acceleration**:
  - `Papers.arxiv_2104_02823.nonlinearLeastSquaresObj_accelNextIter_le`,
    `Papers.arxiv_2104_02823.accelNextIter_congr_le`,
    `Papers.arxiv_2104_02823.alg31_wellDefined`,
    `Papers.arxiv_2104_02823.exists_isAlg31Run_of_reduction_accel`,
    `Papers.arxiv_2104_02823.exists_isAlg31Run_affine_accel`,
    `Papers.arxiv_2104_02823.exists_isAlg31Run_spline_accel`.
- **Global convergence theory for the practical nonlinear least-squares algorithm**:
  - `Papers.arxiv_2104_02823.alg31_summable_stepsize_sq_mul_sub`,
    `Papers.arxiv_2104_02823.alg31_tendsto_stepsize_sq_mul_sub_zero`,
    `Papers.arxiv_2104_02823.alg31_tendsto_stepsize_zero_or_subseq_tendsto`,
    `Papers.arxiv_2104_02823.alg31_stepsize_dichotomy`.
  - `Papers.arxiv_2104_02823.alg31_eventually_isAlg21Step_of_boundedAway`,
    `Papers.arxiv_2104_02823.alg31_exists_clusterPt_and_inner_gradient_nonneg`,
    `Papers.arxiv_2104_02823.alg31_inner_gradient_nonneg_of_norm_le`,
    `Papers.arxiv_2104_02823.alg31_gradient_eq_zero_of_boundedAway`,
    `Papers.arxiv_2104_02823.alg31_adjoint_fderiv_eq_zero_of_boundedAway`,
    `Papers.arxiv_2104_02823.alg31_global_convergence`,
    `Papers.arxiv_2104_02823.alg31_global_convergence_of_contDiff`.

## Source correspondence

Anchored to `bmsesem.tex` (`arXiv:2104.02823v1`, Section 3
``, lines 584–652):
- Practical algorithm (`Algorithm \ref{algo}.1`, ``, ``,
  ``, ``, lines 584–644):
  `Papers.arxiv_2104_02823.IsAlg31ReductionAccepted`, `Papers.arxiv_2104_02823.IsAlg31Step`,
  `Papers.arxiv_2104_02823.IsAlg31Run`,
  `Papers.arxiv_2104_02823.nonlinearLeastSquaresObj_accelNextIter_le`,
  `Papers.arxiv_2104_02823.exists_isAlg31Run_affine_accel`,
  `Papers.arxiv_2104_02823.exists_isAlg31Run_spline_accel`.
- Transfer of ``, ``, ``, ``, and
  `` to `Algorithm \ref{algo}.1` (lines 645–647):
  `Papers.arxiv_2104_02823.alg31_wellDefined`,
  `Papers.arxiv_2104_02823.alg31_summable_stepsize_sq_mul_sub`,
  `Papers.arxiv_2104_02823.alg31_tendsto_stepsize_sq_mul_sub_zero`,
  `Papers.arxiv_2104_02823.alg31_tendsto_stepsize_zero_or_subseq_tendsto`,
  `Papers.arxiv_2104_02823.alg31_stepsize_dichotomy`,
  `Papers.arxiv_2104_02823.alg31_eventually_isAlg21Step_of_boundedAway`,
  `Papers.arxiv_2104_02823.alg31_exists_clusterPt_and_inner_gradient_nonneg`,
  `Papers.arxiv_2104_02823.alg31_inner_gradient_nonneg_of_norm_le`,
  `Papers.arxiv_2104_02823.alg31_gradient_eq_zero_of_boundedAway`,
  `Papers.arxiv_2104_02823.alg31_adjoint_fderiv_eq_zero_of_boundedAway`,
  `Papers.arxiv_2104_02823.alg31_global_convergence`,
  `Papers.arxiv_2104_02823.alg31_global_convergence_of_contDiff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2104_02823

/-! ### Practical nonlinear least-squares algorithm: reduction acceptance, steps, and runs -/

section Algorithm31

variable {n m : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {fTarget Δ γ ηk : ℝ} {η : ℕ → ℝ}

/-- Acceptance condition for a reduced-space candidate `xRedTrial` relative to the current iterate
`x`: `xRedTrial ≠ x` and unit-stepsize (`α = 1`) target-value sufficient decrease holds for
`nonlinearLeastSquaresObj F`. -/
def IsAlg31ReductionAccepted (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (fTarget γ ηk : ℝ) (x xRedTrial : EuclideanSpace ℝ (Fin n)) : Prop :=
  xRedTrial ≠ x ∧ IsTargetArmijoDescent (nonlinearLeastSquaresObj F) fTarget γ ηk x xRedTrial 1

theorem isAlg31ReductionAccepted_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (fTarget γ ηk : ℝ) (x xRedTrial : EuclideanSpace ℝ (Fin n)) :
    IsAlg31ReductionAccepted F fTarget γ ηk x xRedTrial =
      (xRedTrial ≠ x ∧
        IsTargetArmijoDescent (nonlinearLeastSquaresObj F) fTarget γ ηk x xRedTrial 1) := by
  rw [IsAlg31ReductionAccepted]

@[simp, grind =]
theorem isAlg31ReductionAccepted_iff {x xRedTrial : EuclideanSpace ℝ (Fin n)} :
    IsAlg31ReductionAccepted F fTarget γ ηk x xRedTrial ↔
      xRedTrial ≠ x ∧
        IsTargetArmijoDescent (nonlinearLeastSquaresObj F) fTarget γ ηk x xRedTrial 1 := by
  rw [IsAlg31ReductionAccepted]

/-- Explicit inequality form of `IsAlg31ReductionAccepted` with `1 ^ 2` simplified to `1`. -/
theorem isAlg31ReductionAccepted_iff_le {x xRedTrial : EuclideanSpace ℝ (Fin n)} :
    IsAlg31ReductionAccepted F fTarget γ ηk x xRedTrial ↔
      xRedTrial ≠ x ∧
        nonlinearLeastSquaresObj F xRedTrial ≤
          nonlinearLeastSquaresObj F x + ηk - γ * (nonlinearLeastSquaresObj F x - fTarget) := by
  rw [isAlg31ReductionAccepted_iff, isTargetArmijoDescent_iff, one_pow, mul_one]

/-- One active iteration of the practical nonlinear least-squares algorithm from `x` with
`fTarget < nonlinearLeastSquaresObj F x`: either the reduced-space candidate `xRedTrial` is
accepted with `d = xRedTrial - x`, `α = 1`, `v = (p d)⁻¹ • d`, and `xTrial = xRedTrial`, or it is
rejected and a `p`-unit vector `v`, unconstrained trust-region direction `d`, and dyadic
backtracking step size `α` produce `xTrial = x + α • d`, followed in both branches by an
acceleration update `xNext` satisfying
`nonlinearLeastSquaresObj F xNext ≤ nonlinearLeastSquaresObj F xTrial`. -/
def IsAlg31Step (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (fTarget Δ γ ηk : ℝ) (x xRedTrial v d : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (xTrial xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  fTarget < nonlinearLeastSquaresObj F x ∧
    ((IsAlg31ReductionAccepted F fTarget γ ηk x xRedTrial ∧
        d = xRedTrial - x ∧ α = 1 ∧ v = (p d)⁻¹ • d ∧ xTrial = xRedTrial) ∨
      (¬ IsAlg31ReductionAccepted F fTarget γ ηk x xRedTrial ∧
        p v = 1 ∧ IsSubproblemDirection p Set.univ Δ x v d ∧
        IsBacktrackingStep (nonlinearLeastSquaresObj F) fTarget γ ηk x d α ∧
        xTrial = x + α • d)) ∧
    nonlinearLeastSquaresObj F xNext ≤ nonlinearLeastSquaresObj F xTrial

theorem isAlg31Step_def (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (fTarget Δ γ ηk : ℝ) (x xRedTrial v d : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (xTrial xNext : EuclideanSpace ℝ (Fin n)) :
    IsAlg31Step p F fTarget Δ γ ηk x xRedTrial v d α xTrial xNext =
      (fTarget < nonlinearLeastSquaresObj F x ∧
        ((IsAlg31ReductionAccepted F fTarget γ ηk x xRedTrial ∧
            d = xRedTrial - x ∧ α = 1 ∧ v = (p d)⁻¹ • d ∧ xTrial = xRedTrial) ∨
          (¬ IsAlg31ReductionAccepted F fTarget γ ηk x xRedTrial ∧
            p v = 1 ∧ IsSubproblemDirection p Set.univ Δ x v d ∧
            IsBacktrackingStep (nonlinearLeastSquaresObj F) fTarget γ ηk x d α ∧
            xTrial = x + α • d)) ∧
        nonlinearLeastSquaresObj F xNext ≤ nonlinearLeastSquaresObj F xTrial) := by
  rw [IsAlg31Step]

@[simp, grind =]
theorem isAlg31Step_iff {x xRedTrial v d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {xTrial xNext : EuclideanSpace ℝ (Fin n)} :
    IsAlg31Step p F fTarget Δ γ ηk x xRedTrial v d α xTrial xNext ↔
      fTarget < nonlinearLeastSquaresObj F x ∧
        ((IsAlg31ReductionAccepted F fTarget γ ηk x xRedTrial ∧
            d = xRedTrial - x ∧ α = 1 ∧ v = (p d)⁻¹ • d ∧ xTrial = xRedTrial) ∨
          (¬ IsAlg31ReductionAccepted F fTarget γ ηk x xRedTrial ∧
            p v = 1 ∧ IsSubproblemDirection p Set.univ Δ x v d ∧
            IsBacktrackingStep (nonlinearLeastSquaresObj F) fTarget γ ηk x d α ∧
            xTrial = x + α • d)) ∧
        nonlinearLeastSquaresObj F xNext ≤ nonlinearLeastSquaresObj F xTrial := by
  rw [IsAlg31Step]

/-- Every active step of `IsAlg31Step` produces a strictly positive step size `0 < α`. -/
theorem IsAlg31Step.stepsize_pos {x xRedTrial v d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {xTrial xNext : EuclideanSpace ℝ (Fin n)}
    (h : IsAlg31Step p F fTarget Δ γ ηk x xRedTrial v d α xTrial xNext) :
    0 < α := by
  rcases (isAlg31Step_iff.mp h).2.1 with ⟨-, -, rfl, -, -⟩ | ⟨-, -, -, hbt, -⟩
  · exact zero_lt_one
  · exact hbt.pos

/-- Every active step of `IsAlg31Step` produces a step size `α ≤ 1`. -/
theorem IsAlg31Step.stepsize_le_one {x xRedTrial v d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {xTrial xNext : EuclideanSpace ℝ (Fin n)}
    (h : IsAlg31Step p F fTarget Δ γ ηk x xRedTrial v d α xTrial xNext) :
    α ≤ 1 := by
  rcases (isAlg31Step_iff.mp h).2.1 with ⟨-, -, rfl, -, -⟩ | ⟨-, -, -, hbt, -⟩
  · exact le_rfl
  · exact hbt.le_one

/-- When `p` is positive-definite, `p v = 1` holds in both the reduction-accepted branch (where
`xRedTrial ≠ x` ensures `d ≠ 0`) and the backtracking fallback branch of `IsAlg31Step`. -/
theorem IsAlg31Step.seminorm_v_eq_one {x xRedTrial v d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {xTrial xNext : EuclideanSpace ℝ (Fin n)}
    (h : IsAlg31Step p F fTarget Δ γ ηk x xRedTrial v d α xTrial xNext)
    (hp : ∀ z, p z = 0 → z = 0) :
    p v = 1 := by
  rcases (isAlg31Step_iff.mp h).2.1 with ⟨hacc, rfl, -, rfl, -⟩ | ⟨-, hv, -, -, -⟩
  · have hd_ne : xRedTrial - x ≠ 0 := sub_ne_zero.mpr (isAlg31ReductionAccepted_iff.mp hacc).1
    have hpd_pos : 0 < p (xRedTrial - x) :=
      lt_of_le_of_ne (apply_nonneg p _) (fun hz ↦ hd_ne (hp _ hz.symm))
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpd_pos.le),
      inv_mul_cancel₀ hpd_pos.ne']
  · exact hv

/-- Both branches of `IsAlg31Step` satisfy `IsTargetArmijoDescent` at `xTrial` with step size
`α`. -/
theorem IsAlg31Step.isTargetArmijoDescent_trial
    {x xRedTrial v d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {xTrial xNext : EuclideanSpace ℝ (Fin n)}
    (h : IsAlg31Step p F fTarget Δ γ ηk x xRedTrial v d α xTrial xNext) :
    IsTargetArmijoDescent (nonlinearLeastSquaresObj F) fTarget γ ηk x xTrial α := by
  rcases (isAlg31Step_iff.mp h).2.1 with ⟨hacc, -, rfl, -, rfl⟩ | ⟨-, -, -, hbt, rfl⟩
  · exact (isAlg31ReductionAccepted_iff.mp hacc).2
  · exact hbt.isTargetArmijoDescent

/-- Whenever `α < 1`, the reduction step could not have been accepted (since acceptance sets
`α = 1`), so the step necessarily executes the fallback subproblem/backtracking branch and
satisfies `IsAlg21Step` on `Set.univ`. -/
theorem IsAlg31Step.fallback_of_lt_one {x xRedTrial v d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {xTrial xNext : EuclideanSpace ℝ (Fin n)}
    (h : IsAlg31Step p F fTarget Δ γ ηk x xRedTrial v d α xTrial xNext) (hα : α < 1) :
    IsAlg21Step p Set.univ (nonlinearLeastSquaresObj F) fTarget Δ γ ηk x v d α xNext := by
  rcases isAlg31Step_iff.mp h with ⟨hgt, hbranch, hnext⟩
  rcases hbranch with ⟨-, -, rfl, -, -⟩ | ⟨-, hv, hd, hbt, rfl⟩
  · exact absurd hα (lt_irrefl 1)
  · exact isAlg21Step_iff.mpr ⟨mem_univ x, hgt, hv, hd, hbt, mem_univ xNext, hnext⟩

/-- Infinite execution trace `(x, xRed, v, d, α, xTrial)` of the practical nonlinear least-squares
algorithm with trust-region radius `Δ > 0`, Armijo parameter `γ ∈ (0, 1)`, positive summable
nonmonotone tolerance sequence `η`, active `IsAlg31Step` transitions whenever
`fTarget < nonlinearLeastSquaresObj F (x k)`, and stationary termination `x (k + 1) = x k` whenever
`nonlinearLeastSquaresObj F (x k) ≤ fTarget`. -/
def IsAlg31Run (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (fTarget Δ γ : ℝ) (η : ℕ → ℝ)
    (x xRed v d : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (xTrial : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < Δ ∧ γ ∈ Set.Ioo 0 1 ∧ (∀ k, 0 < η k) ∧ Summable η ∧
    ∀ k, (fTarget < nonlinearLeastSquaresObj F (x k) →
        IsAlg31Step p F fTarget Δ γ (η k) (x k) (xRed k) (v k) (d k) (α k)
          (xTrial k) (x (k + 1))) ∧
      (nonlinearLeastSquaresObj F (x k) ≤ fTarget → x (k + 1) = x k)

theorem isAlg31Run_def (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (fTarget Δ γ : ℝ) (η : ℕ → ℝ)
    (x xRed v d : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (xTrial : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial =
      (0 < Δ ∧ γ ∈ Set.Ioo 0 1 ∧ (∀ k, 0 < η k) ∧ Summable η ∧
        ∀ k, (fTarget < nonlinearLeastSquaresObj F (x k) →
            IsAlg31Step p F fTarget Δ γ (η k) (x k) (xRed k) (v k) (d k) (α k)
              (xTrial k) (x (k + 1))) ∧
          (nonlinearLeastSquaresObj F (x k) ≤ fTarget → x (k + 1) = x k)) := by
  rw [IsAlg31Run]

@[simp, grind =]
theorem isAlg31Run_iff {x xRed v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    {xTrial : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial ↔
      0 < Δ ∧ γ ∈ Set.Ioo 0 1 ∧ (∀ k, 0 < η k) ∧ Summable η ∧
        ∀ k, (fTarget < nonlinearLeastSquaresObj F (x k) →
            IsAlg31Step p F fTarget Δ γ (η k) (x k) (xRed k) (v k) (d k) (α k)
              (xTrial k) (x (k + 1))) ∧
          (nonlinearLeastSquaresObj F (x k) ≤ fTarget → x (k + 1) = x k) := by
  rw [IsAlg31Run]

/-- At every iteration of `IsAlg31Run`, `nonlinearLeastSquaresObj F` increases by at most `η k`. -/
theorem IsAlg31Run.step_le_add_eta {x xRed v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    {xTrial : ℕ → EuclideanSpace ℝ (Fin n)}
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial) (k : ℕ) :
    nonlinearLeastSquaresObj F (x (k + 1)) ≤ nonlinearLeastSquaresObj F (x k) + η k := by
  have hRun' := isAlg31Run_iff.mp hRun
  rcases lt_or_ge fTarget (nonlinearLeastSquaresObj F (x k)) with hlt | hle
  · have hstep := (hRun'.2.2.2.2 k).1 hlt
    have hdesc := isTargetArmijoDescent_iff.mp hstep.isTargetArmijoDescent_trial
    have hnext := (isAlg31Step_iff.mp hstep).2.2
    have hpen : 0 ≤ γ * (α k) ^ 2 * (nonlinearLeastSquaresObj F (x k) - fTarget) :=
      mul_nonneg (mul_nonneg hRun'.2.1.1.le (sq_nonneg _)) (sub_nonneg.mpr hlt.le)
    linarith
  · rw [(hRun'.2.2.2.2 k).2 hle]
    linarith [hRun'.2.2.1 k]

private lemma le_init_add_sum_range_of_alg31Run
    {x xRed v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    {xTrial : ℕ → EuclideanSpace ℝ (Fin n)}
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial) (k : ℕ) :
    nonlinearLeastSquaresObj F (x k) ≤
      nonlinearLeastSquaresObj F (x 0) + ∑ i ∈ Finset.range k, η i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; linarith [hRun.step_le_add_eta k]

/-- Every iterate of `IsAlg31Run` belongs to the relaxed initial sublevel set
`nonlinearLeastSquaresObj F (x k) ≤ nonlinearLeastSquaresObj F (x 0) + ∑' i, η i`. -/
theorem IsAlg31Run.le_init_add_tsum {x xRed v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    {xTrial : ℕ → EuclideanSpace ℝ (Fin n)}
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial) (k : ℕ) :
    nonlinearLeastSquaresObj F (x k) ≤ nonlinearLeastSquaresObj F (x 0) + ∑' i, η i := by
  have hRun' := isAlg31Run_iff.mp hRun
  have hsum : ∑ i ∈ Finset.range k, η i ≤ ∑' i, η i :=
    hRun'.2.2.2.1.sum_le_tsum (Finset.range k) fun i _ ↦ (hRun'.2.2.1 i).le
  linarith [le_init_add_sum_range_of_alg31Run hRun k]

/-! ### Component integration: sequential secant acceleration and dimension-reduction runs -/

/-- The trial-augmented sequential secant acceleration update `accelNextIter` unconditionally
satisfies the least-squares descent requirement
`nonlinearLeastSquaresObj F (accelNextIter F x xTrial k kOld) ≤ nonlinearLeastSquaresObj F xTrial`.
-/
theorem nonlinearLeastSquaresObj_accelNextIter_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) :
    nonlinearLeastSquaresObj F (accelNextIter F x xTrial k kOld) ≤
      nonlinearLeastSquaresObj F xTrial := by
  rw [nonlinearLeastSquaresObj_apply, nonlinearLeastSquaresObj_apply]
  exact half_norm_sq_accelNextIter_le F x xTrial k kOld

/-- Causality congruence for `accelNextIter`: when `0 < k → kOld ≤ k`, the accelerated update
`accelNextIter F x xTrial k kOld` depends on the trajectory `x` only through its prefix
`x 0, ..., x k`. -/
theorem accelNextIter_congr_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin n)} (xTrial : EuclideanSpace ℝ (Fin n))
    {k kOld : ℕ} (hkOld : 0 < k → kOld ≤ k) (hprefix : ∀ j ≤ k, x₁ j = x₂ j) :
    accelNextIter F x₁ xTrial k kOld = accelNextIter F x₂ xTrial k kOld := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [accelNextIter_zero, accelNextIter_zero]
  · have hle : kOld ≤ k := hkOld hk_pos
    have hstep : accelSecantStepVecs x₁ xTrial k kOld = accelSecantStepVecs x₂ xTrial k kOld := by
      ext r : 1; rw [accelSecantStepVecs_apply, accelSecantStepVecs_apply]; split_ifs with hlt
      · rw [hprefix _ (Nat.succ_le_of_lt hlt), hprefix _ hlt.le]
      · rw [hprefix k le_rfl]
    have hres : accelResidualDiffVecs F x₁ xTrial k kOld =
        accelResidualDiffVecs F x₂ xTrial k kOld := by
      ext r : 1
      have hr_le : kOld + r.val ≤ k := by have := r.isLt; omega
      rw [accelResidualDiffVecs_apply, accelResidualDiffVecs_apply, hstep, hprefix _ hr_le]
    have hcand : accelCandidate F x₁ xTrial k kOld = accelCandidate F x₂ xTrial k kOld := by
      rw [accelCandidate_def, accelCandidate_def, accelSecantMap_def, accelSecantMap_def,
        accelResidualMap_def, accelResidualMap_def, hstep, hres, hprefix k le_rfl]
    rw [accelNextIter_def, accelNextIter_def, hcand]

/-- Single-iteration well-definedness of the practical nonlinear least-squares algorithm with
`accelNextIter`: in positive dimension, for any positive-definite seminorm `p`, continuous
objective `nonlinearLeastSquaresObj F`, `0 < Δ`, `0 < ηk`, active iterate `x k` with
`fTarget < nonlinearLeastSquaresObj F (x k)`, reduction candidate `xRedTrial`, and lookback index
`kOld`, there exist `v`, `d`, `α`, and `xTrial` satisfying `IsAlg31Step` with
`xNext = accelNextIter F x xTrial k kOld`. -/
theorem alg31_wellDefined (hn : 0 < n) (hp : ∀ z, p z = 0 → z = 0)
    (hf : Continuous (nonlinearLeastSquaresObj F)) (hΔ : 0 < Δ) (γ : ℝ) (hηk : 0 < ηk)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k kOld : ℕ)
    (hgt : fTarget < nonlinearLeastSquaresObj F (x k))
    (xRedTrial : EuclideanSpace ℝ (Fin n)) :
    ∃ v d : EuclideanSpace ℝ (Fin n), ∃ α : ℝ, ∃ xTrial : EuclideanSpace ℝ (Fin n),
      IsAlg31Step p F fTarget Δ γ ηk (x k) xRedTrial v d α xTrial
        (accelNextIter F x xTrial k kOld) := by
  classical
  by_cases hacc : IsAlg31ReductionAccepted F fTarget γ ηk (x k) xRedTrial
  · let d := xRedTrial - x k
    exact ⟨(p d)⁻¹ • d, d, 1, xRedTrial,
      isAlg31Step_iff.mpr ⟨hgt, Or.inl ⟨hacc, rfl, rfl, rfl, rfl⟩,
        nonlinearLeastSquaresObj_accelNextIter_le F x xRedTrial k kOld⟩⟩
  · obtain ⟨v, hv⟩ := exists_seminorm_eq_one hn p hp
    obtain ⟨d, hd⟩ := exists_isSubproblemDirection hp isClosed_univ hΔ.le (mem_univ (x k)) v
    obtain ⟨α, hα⟩ := exists_isBacktrackingStep hf fTarget γ hηk (x k) d
    exact ⟨v, d, α, x k + α • d,
      isAlg31Step_iff.mpr ⟨hgt, Or.inr ⟨hacc, hv, hd, hα, rfl⟩,
        nonlinearLeastSquaresObj_accelNextIter_le F x (x k + α • d) k kOld⟩⟩

/-- Canonical trajectory construction for the practical nonlinear least-squares algorithm when
`nonlinearLeastSquaresObj F` is continuous, driven by any state-dependent reduction rule `R`,
fallback unit-direction rule `V`, and causal lookback schedule `kOld` (`0 < k → kOld k ≤ k`) using
`accelNextIter` at every active transition. -/
theorem exists_isAlg31Run_of_reduction_accel (hp : ∀ z, p z = 0 → z = 0)
    (hf : Continuous (nonlinearLeastSquaresObj F)) (hΔ : 0 < Δ) (hγ : γ ∈ Set.Ioo 0 1)
    (hEtaPos : ∀ k, 0 < η k) (hEtaSum : Summable η)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (R : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hV : ∀ k z, fTarget < nonlinearLeastSquaresObj F z → p (V k z) = 1)
    (kOld : ℕ → ℕ) (hkOld : ∀ k, 0 < k → kOld k ≤ k) :
    ∃ x xRed v d : ℕ → EuclideanSpace ℝ (Fin n),
      ∃ α : ℕ → ℝ, ∃ xTrial : ℕ → EuclideanSpace ℝ (Fin n),
        x 0 = x₀ ∧
        (∀ k, xRed k = R k (x k)) ∧
        (∀ k, fTarget < nonlinearLeastSquaresObj F (x k) →
          ¬ IsAlg31ReductionAccepted F fTarget γ (η k) (x k) (xRed k) →
          v k = V k (x k)) ∧
        (∀ k, fTarget < nonlinearLeastSquaresObj F (x k) →
          x (k + 1) = accelNextIter F x (xTrial k) k (kOld k)) ∧
        IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial := by
  classical
  let f := nonlinearLeastSquaresObj F
  let trialOf : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun k z ↦
    if IsAlg31ReductionAccepted F fTarget γ (η k) z (R k z) then R k z
    else
      let dk := subproblemDirection p Set.univ Δ z (V k z)
      z + backtrackingStepsize f fTarget γ (η k) z dk • dk
  let extPrefix : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) →
      ℕ → EuclideanSpace ℝ (Fin n) :=
    fun {k} h j ↦ if hj : j ≤ k then h ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  let stepPrefix : ∀ (k : ℕ), (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) →
      Fin (k + 2) → EuclideanSpace ℝ (Fin n) :=
    fun k h ↦
      let xk := h (Fin.last k)
      let nextPt :=
        if fTarget < f xk then accelNextIter F (extPrefix h) (trialOf k xk) k (kOld k) else xk
      Fin.lastCases nextPt h
  let hist : ∀ k : ℕ, Fin (k + 1) → EuclideanSpace ℝ (Fin n) :=
    Nat.rec (fun _ ↦ x₀) stepPrefix
  have hhist_castSucc : ∀ (k : ℕ) (i : Fin (k + 1)),
      hist (k + 1) i.castSucc = hist k i := fun k i ↦ by
    change stepPrefix k (hist k) i.castSucc = hist k i
    simp [stepPrefix]
  have hhist_prefix : ∀ {m j : ℕ} (hj : j ≤ m),
      hist m ⟨j, Nat.lt_succ_of_le hj⟩ = hist j (Fin.last j) := by
    intro m
    induction m with
    | zero => intro j hj; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; rfl
    | succ m ih =>
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rfl
        · have hjm : j ≤ m := Nat.le_of_lt_succ hlt
          have hidx : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 2)) =
              (⟨j, Nat.lt_succ_of_le hjm⟩ : Fin (m + 1)).castSucc := rfl
          rw [hidx, hhist_castSucc m, ih hjm]
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ hist k (Fin.last k)
  let xRed : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ R k (x k)
  let xTrial : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ trialOf k (x k)
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    if IsAlg31ReductionAccepted F fTarget γ (η k) (x k) (xRed k) then xRed k - x k
    else subproblemDirection p Set.univ Δ (x k) (V k (x k))
  let α : ℕ → ℝ := fun k ↦
    if IsAlg31ReductionAccepted F fTarget γ (η k) (x k) (xRed k) then 1
    else backtrackingStepsize f fTarget γ (η k) (x k) (d k)
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    if IsAlg31ReductionAccepted F fTarget γ (η k) (x k) (xRed k) then (p (d k))⁻¹ • d k
    else V k (x k)
  have hext_eq : ∀ k : ℕ, ∀ j ≤ k, extPrefix (hist k) j = x j := fun k j hj ↦ by
    simp only [extPrefix, hj, ↓reduceDIte, x]
    exact hhist_prefix hj
  have hx_succ : ∀ k : ℕ,
      x (k + 1) =
        if fTarget < f (x k) then accelNextIter F x (xTrial k) k (kOld k) else x k := by
    intro k
    have hraw : x (k + 1) =
        if fTarget < f (x k) then accelNextIter F (extPrefix (hist k)) (xTrial k) k (kOld k)
        else x k := by
      change stepPrefix k (hist k) (Fin.last (k + 1)) = _
      simp [stepPrefix, x, xTrial]
    rw [hraw]
    split_ifs with hlt
    · exact accelNextIter_congr_le F (xTrial k) (hkOld k) (hext_eq k)
    · rfl
  refine ⟨x, xRed, v, d, α, xTrial, rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro k _ hrej
    dsimp only [v]
    exact ite_eq_right hrej
  · intro k hlt
    rw [hx_succ k, ite_eq_left hlt]
  · refine isAlg31Run_iff.mpr ⟨hΔ, hγ, hEtaPos, hEtaSum, fun k ↦ ⟨?_, ?_⟩⟩
    · intro hlt
      have hx_next : x (k + 1) = accelNextIter F x (xTrial k) k (kOld k) := by
        rw [hx_succ k, ite_eq_left hlt]
      rw [hx_next]
      refine isAlg31Step_iff.mpr ⟨hlt, ?_,
        nonlinearLeastSquaresObj_accelNextIter_le F x (xTrial k) k (kOld k)⟩
      by_cases hacc : IsAlg31ReductionAccepted F fTarget γ (η k) (x k) (xRed k)
      · have hd_eq : d k = xRed k - x k := by dsimp only [d]; exact ite_eq_left hacc
        have hα_eq : α k = 1 := by dsimp only [α]; exact ite_eq_left hacc
        have hv_eq : v k = (p (d k))⁻¹ • d k := by dsimp only [v]; exact ite_eq_left hacc
        have hxt_eq : xTrial k = xRed k := by
          dsimp only [xTrial, trialOf, xRed]; exact ite_eq_left hacc
        exact Or.inl ⟨hacc, hd_eq, hα_eq, hv_eq, hxt_eq⟩
      · have hd_eq : d k = subproblemDirection p Set.univ Δ (x k) (V k (x k)) := by
          dsimp only [d]; exact ite_eq_right hacc
        have hα_eq : α k = backtrackingStepsize f fTarget γ (η k) (x k) (d k) := by
          dsimp only [α]; exact ite_eq_right hacc
        have hv_eq : v k = V k (x k) := by dsimp only [v]; exact ite_eq_right hacc
        have hxt_eq : xTrial k = x k + α k • d k := by
          dsimp only [xTrial, trialOf]
          rw [ite_eq_right hacc, ← hd_eq, ← hα_eq]
        refine Or.inr ⟨hacc, ?_, ?_, ?_, hxt_eq⟩
        · rw [hv_eq]; exact hV k (x k) hlt
        · rw [hv_eq, hd_eq]
          exact isSubproblemDirection_subproblemDirection hp isClosed_univ hΔ.le
            (mem_univ (x k)) (V k (x k))
        · rw [hα_eq]
          exact isBacktrackingStep_backtrackingStepsize hf fTarget γ (hEtaPos k) (x k) (d k)
    · intro hle
      rw [hx_succ k, ite_eq_right (not_lt.mpr hle)]

/-- Existence of a full infinite execution of the practical nonlinear least-squares algorithm for
continuous `nonlinearLeastSquaresObj F`, combining the affine-subspace reduction
`affineReductionMap` and trial-augmented sequential secant acceleration `accelNextIter` for any
matrix/reduced-step schedule and causal `kOld` schedule. -/
theorem exists_isAlg31Run_affine_accel {nRed : ℕ} (hn : 0 < n)
    (hp : ∀ z, p z = 0 → z = 0) (hf : Continuous (nonlinearLeastSquaresObj F))
    (hΔ : 0 < Δ) (hγ : γ ∈ Set.Ioo 0 1) (hEtaPos : ∀ k, 0 < η k) (hEtaSum : Summable η)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin nRed) ℝ)
    (dRed : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nRed))
    (kOld : ℕ → ℕ) (hkOld : ∀ k, 0 < k → kOld k ≤ k) :
    ∃ x xRed v d : ℕ → EuclideanSpace ℝ (Fin n),
      ∃ α : ℕ → ℝ, ∃ xTrial : ℕ → EuclideanSpace ℝ (Fin n),
        x 0 = x₀ ∧
        (∀ k, xRed k = affineReductionMap (x k) (M k) (dRed k (x k))) ∧
        (∀ k, fTarget < nonlinearLeastSquaresObj F (x k) →
          x (k + 1) = accelNextIter F x (xTrial k) k (kOld k)) ∧
        IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial := by
  obtain ⟨v₀, hv₀⟩ := exists_seminorm_eq_one hn p hp
  obtain ⟨x, xRed, v, d, α, xTrial, hx₀, hxRed, -, hxNext, hRun⟩ :=
    exists_isAlg31Run_of_reduction_accel hp hf hΔ hγ hEtaPos hEtaSum x₀
      (fun k z ↦ affineReductionMap z (M k) (dRed k z))
      (fun _ _ ↦ v₀) (fun _ _ _ ↦ hv₀) kOld hkOld
  exact ⟨x, xRed, v, d, α, xTrial, hx₀, hxRed, hxNext, hRun⟩

/-- Existence of a full infinite execution of the practical nonlinear least-squares algorithm for
continuous `nonlinearLeastSquaresObj F`, combining the variable-node piecewise-linear spline
reduction `splineReductionMap` and trial-augmented sequential secant acceleration `accelNextIter`
for any bounded spline-node/value schedule and causal `kOld` schedule. -/
theorem exists_isAlg31Run_spline_accel {κ : ℕ} (hn : 0 < n)
    (hp : ∀ z, p z = 0 → z = 0) (hf : Continuous (nonlinearLeastSquaresObj F))
    (hΔ : 0 < Δ) (hγ : γ ∈ Set.Ioo 0 1) (hEtaPos : ∀ k, 0 < η k) (hEtaSum : Summable η)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (vRed : ℕ → EuclideanSpace ℝ (Fin n) → Fin (κ + 2) → ℝ)
    (pRed : ℕ → EuclideanSpace ℝ (Fin n) → Fin κ → ℝ)
    (hpRed : ∀ k z j, pRed k z j ∈ Set.Icc 0 1)
    (kOld : ℕ → ℕ) (hkOld : ∀ k, 0 < k → kOld k ≤ k) :
    ∃ x xRed v d : ℕ → EuclideanSpace ℝ (Fin n),
      ∃ α : ℕ → ℝ, ∃ xTrial : ℕ → EuclideanSpace ℝ (Fin n),
        x 0 = x₀ ∧
        (∀ k, xRed k =
          splineReductionMap (x k) (vRed k (x k)) (pRed k (x k)) (hpRed k (x k))) ∧
        (∀ k, fTarget < nonlinearLeastSquaresObj F (x k) →
          x (k + 1) = accelNextIter F x (xTrial k) k (kOld k)) ∧
        IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial := by
  obtain ⟨v₀, hv₀⟩ := exists_seminorm_eq_one hn p hp
  obtain ⟨x, xRed, v, d, α, xTrial, hx₀, hxRed, -, hxNext, hRun⟩ :=
    exists_isAlg31Run_of_reduction_accel hp hf hΔ hγ hEtaPos hEtaSum x₀
      (fun k z ↦ splineReductionMap z (vRed k z) (pRed k z) (hpRed k z))
      (fun _ _ ↦ v₀) (fun _ _ _ ↦ hv₀) kOld hkOld
  exact ⟨x, xRed, v, d, α, xTrial, hx₀, hxRed, hxNext, hRun⟩

end Algorithm31

/-! ### Global convergence theory for the practical nonlinear least-squares algorithm -/

section GlobalConvergenceAlg31

variable {n m : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {fTarget Δ γ : ℝ} {η : ℕ → ℝ}
  {x xRed v d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
  {xTrial : ℕ → EuclideanSpace ℝ (Fin n)}

/-- Along any infinite active run of `IsAlg31Run` satisfying
`∀ k, fTarget < nonlinearLeastSquaresObj F (x k)`, the sequence
`(α k) ^ 2 * (nonlinearLeastSquaresObj F (x k) - fTarget)` is summable. -/
theorem alg31_summable_stepsize_sq_mul_sub
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hgt : ∀ k : ℕ, fTarget < nonlinearLeastSquaresObj F (x k)) :
    Summable (fun k ↦ (α k) ^ 2 * (nonlinearLeastSquaresObj F (x k) - fTarget)) := by
  let f := nonlinearLeastSquaresObj F
  have hRun' := isAlg31Run_iff.mp hRun
  have hγ_pos : 0 < γ := hRun'.2.1.1
  have hnonneg : ∀ k, 0 ≤ (α k) ^ 2 * (f (x k) - fTarget) := fun k ↦
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hgt k).le)
  have hstep_bound : ∀ k,
      γ * ((α k) ^ 2 * (f (x k) - fTarget)) ≤ (f (x k) - f (x (k + 1))) + η k := by
    intro k
    have hstep := (hRun'.2.2.2.2 k).1 (hgt k)
    have hdesc := isTargetArmijoDescent_iff.mp hstep.isTargetArmijoDescent_trial
    have hnext := (isAlg31Step_iff.mp hstep).2.2
    linarith
  refine summable_of_sum_range_le hnonneg (c := ((f (x 0) - fTarget) + ∑' i, η i) / γ) fun N ↦ ?_
  rw [le_div_iff₀ hγ_pos, mul_comm, Finset.mul_sum]
  have htele : ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) = f (x 0) - f (x N) := by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_le :
      ∑ k ∈ Finset.range N, γ * ((α k) ^ 2 * (f (x k) - fTarget)) ≤
        (f (x 0) - f (x N)) + ∑ k ∈ Finset.range N, η k := by
    calc
      ∑ k ∈ Finset.range N, γ * ((α k) ^ 2 * (f (x k) - fTarget)) ≤
          ∑ k ∈ Finset.range N, ((f (x k) - f (x (k + 1))) + η k) :=
        Finset.sum_le_sum fun k _ ↦ hstep_bound k
      _ = ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) + ∑ k ∈ Finset.range N, η k :=
        Finset.sum_add_distrib
      _ = (f (x 0) - f (x N)) + ∑ k ∈ Finset.range N, η k := by rw [htele]
  have hfxN : f (x 0) - f (x N) ≤ f (x 0) - fTarget := sub_le_sub_left (hgt N).le _
  have heta : ∑ k ∈ Finset.range N, η k ≤ ∑' i, η i :=
    hRun'.2.2.2.1.sum_le_tsum (Finset.range N) fun i _ ↦ (hRun'.2.2.1 i).le
  linarith

/-- Along any infinite active run of `IsAlg31Run` satisfying
`∀ k, fTarget < nonlinearLeastSquaresObj F (x k)`, the sequence
`(α k) ^ 2 * (nonlinearLeastSquaresObj F (x k) - fTarget)` tends to `0`. -/
theorem alg31_tendsto_stepsize_sq_mul_sub_zero
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hgt : ∀ k : ℕ, fTarget < nonlinearLeastSquaresObj F (x k)) :
    Tendsto (fun k ↦ (α k) ^ 2 * (nonlinearLeastSquaresObj F (x k) - fTarget)) atTop (𝓝 0) :=
  (alg31_summable_stepsize_sq_mul_sub hRun hgt).tendsto_atTop_zero

/-- Along any infinite active run of `IsAlg31Run` satisfying
`∀ k, fTarget < nonlinearLeastSquaresObj F (x k)`, either `α k → 0` or there exists an infinite
index set `K₁ ⊆ ℕ` along which `nonlinearLeastSquaresObj F (x k) → fTarget`. -/
theorem alg31_tendsto_stepsize_zero_or_subseq_tendsto
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hgt : ∀ k : ℕ, fTarget < nonlinearLeastSquaresObj F (x k)) :
    Tendsto α atTop (𝓝 0) ∨
      ∃ K₁ : Set ℕ, K₁.Infinite ∧
        Tendsto (fun k ↦ nonlinearLeastSquaresObj F (x k)) (atTop ⊓ 𝓟 K₁) (𝓝 fTarget) := by
  by_cases hα0 : Tendsto α atTop (𝓝 0)
  · exact Or.inl hα0
  · refine Or.inr ?_
    have hRun' := isAlg31Run_iff.mp hRun
    have hα_pos : ∀ k, 0 < α k := fun k ↦ ((hRun'.2.2.2.2 k).1 (hgt k)).stepsize_pos
    rw [Metric.tendsto_atTop] at hα0
    push Not at hα0
    obtain ⟨ε₀, hε₀_pos, hfreq_ex⟩ := hα0
    let K₁ : Set ℕ := {k : ℕ | ε₀ ≤ α k}
    have hK₁_freq : ∃ᶠ k in atTop, k ∈ K₁ := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨k, hkN, hkdist⟩ := hfreq_ex N
      refine ⟨k, hkN, ?_⟩
      rwa [Real.dist_0_eq_abs, abs_of_pos (hα_pos k)] at hkdist
    refine ⟨K₁, Nat.frequently_atTop_iff_infinite.mp hK₁_freq, ?_⟩
    have hprod : Tendsto
        (fun k ↦ ((α k) ^ 2 * (nonlinearLeastSquaresObj F (x k) - fTarget)) / ε₀ ^ 2)
        (atTop ⊓ 𝓟 K₁) (𝓝 0) := by
      rw [← zero_div (ε₀ ^ 2)]
      exact ((alg31_tendsto_stepsize_sq_mul_sub_zero hRun hgt).mono_left inf_le_left).div_const
        (ε₀ ^ 2)
    have hsub0 : Tendsto (fun k ↦ nonlinearLeastSquaresObj F (x k) - fTarget)
        (atTop ⊓ 𝓟 K₁) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
        (Eventually.of_forall fun k ↦ sub_nonneg.mpr (hgt k).le) ?_
      filter_upwards [mem_inf_of_right (mem_principal_self K₁)] with k hk
      have hsq_pos : 0 < ε₀ ^ 2 := sq_pos_of_pos hε₀_pos
      have hsq_le : ε₀ ^ 2 ≤ (α k) ^ 2 := (sq_le_sq₀ hε₀_pos.le (hα_pos k).le).mpr hk
      rw [le_div_iff₀ hsq_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hsq_le (sub_nonneg.mpr (hgt k).le)
    have hlim := hsub0.add_const fTarget
    rw [zero_add] at hlim
    exact Tendsto.congr (fun _ ↦ sub_add_cancel _ _) hlim

/-- Combined asymptotic step-size limit and dichotomy for active runs of `IsAlg31Run` satisfying
`∀ k, fTarget < nonlinearLeastSquaresObj F (x k)`. -/
theorem alg31_stepsize_dichotomy
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hgt : ∀ k : ℕ, fTarget < nonlinearLeastSquaresObj F (x k)) :
    Tendsto (fun k ↦ (α k) ^ 2 * (nonlinearLeastSquaresObj F (x k) - fTarget)) atTop (𝓝 0) ∧
      (Tendsto α atTop (𝓝 0) ∨
        ∃ K₁ : Set ℕ, K₁.Infinite ∧
          Tendsto (fun k ↦ nonlinearLeastSquaresObj F (x k)) (atTop ⊓ 𝓟 K₁) (𝓝 fTarget)) :=
  ⟨alg31_tendsto_stepsize_sq_mul_sub_zero hRun hgt,
    alg31_tendsto_stepsize_zero_or_subseq_tendsto hRun hgt⟩

private lemma neBot_atTop_inf_principal_of_infinite_alg31 {K : Set ℕ} (hK : K.Infinite) :
    (atTop ⊓ 𝓟 K).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hS
  obtain ⟨k, hkK, hkN⟩ := hK.exists_gt N
  exact ⟨k, hN k hkN.le, hkK⟩

/-- When `nonlinearLeastSquaresObj F (x k) - fTarget` is uniformly bounded away from zero along an
`IsAlg31Run`, the step sizes satisfy `α k → 0`, hence eventually `α k < 1`, so there exists `k₀`
such that every step `k ≥ k₀` rejects the unit-step reduction candidate and executes a genuine
`IsAlg21Step` on `Set.univ`. -/
theorem alg31_eventually_isAlg21Step_of_boundedAway
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hAway : ∃ c > 0, ∀ k, c ≤ nonlinearLeastSquaresObj F (x k) - fTarget) :
    Tendsto α atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, α k < 1) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        IsAlg21Step p Set.univ (nonlinearLeastSquaresObj F) fTarget Δ γ (η k)
          (x k) (v k) (d k) (α k) (x (k + 1)) := by
  have hRun' := isAlg31Run_iff.mp hRun
  obtain ⟨c, hc_pos, hc⟩ := hAway
  have hgt : ∀ k, fTarget < nonlinearLeastSquaresObj F (x k) := fun k ↦ by linarith [hc k]
  have hα0 : Tendsto α atTop (𝓝 0) := by
    rcases alg31_tendsto_stepsize_zero_or_subseq_tendsto hRun hgt with h0 | ⟨K₁, hK₁_inf, hlim⟩
    · exact h0
    · exfalso
      have hne : (atTop ⊓ 𝓟 K₁).NeBot := neBot_atTop_inf_principal_of_infinite_alg31 hK₁_inf
      have hsub0 :
          Tendsto (fun k ↦ nonlinearLeastSquaresObj F (x k) - fTarget) (atTop ⊓ 𝓟 K₁) (𝓝 0) := by
        rw [← sub_self fTarget]
        exact hlim.sub_const fTarget
      linarith [ge_of_tendsto' hsub0 hc]
  have hev_lt : ∀ᶠ k in atTop, α k < 1 := hα0.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev_lt
  refine ⟨hα0, hev_lt, k₀, fun k hk ↦ ?_⟩
  exact ((hRun'.2.2.2.2 k).1 (hgt k)).fallback_of_lt_one (hk₀ k hk)

private lemma shifted_isAlg21Run_of_boundedAway
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hAway : ∃ c > 0, ∀ k, c ≤ nonlinearLeastSquaresObj F (x k) - fTarget) :
    ∃ k₀ : ℕ,
      IsAlg21Run p Set.univ (nonlinearLeastSquaresObj F) fTarget Δ γ
        (fun j ↦ η (k₀ + j)) (fun j ↦ x (k₀ + j)) (fun j ↦ v (k₀ + j))
        (fun j ↦ d (k₀ + j)) (fun j ↦ α (k₀ + j)) := by
  have hRun' := isAlg31Run_iff.mp hRun
  obtain ⟨-, -, k₀, hk₀⟩ := alg31_eventually_isAlg21Step_of_boundedAway hRun hAway
  obtain ⟨c, hc_pos, hc⟩ := hAway
  have hsum_shift : Summable (fun j ↦ η (k₀ + j)) := by
    have heq : (fun j ↦ η (k₀ + j)) = fun j ↦ η (j + k₀) :=
      funext fun _ ↦ congrArg η (Nat.add_comm _ _)
    rw [heq]
    exact (summable_nat_add_iff k₀).mpr hRun'.2.2.2.1
  refine ⟨k₀, isAlg21Run_iff.mpr
    ⟨hRun'.1, hRun'.2.1, fun j ↦ hRun'.2.2.1 (k₀ + j), hsum_shift, mem_univ _,
      fun j ↦ ⟨fun _ ↦ ?_, fun hle ↦ by linarith [hc (k₀ + j)]⟩⟩⟩
  have hstep := hk₀ (k₀ + j) (Nat.le_add_right k₀ j)
  rwa [Nat.add_assoc] at hstep

private lemma map_add_atTop_inf_principal_preimage (k₀ : ℕ) (K₁ : Set ℕ) :
    Filter.map (fun j ↦ k₀ + j) (atTop ⊓ 𝓟 ((fun j ↦ k₀ + j) ⁻¹' K₁)) =
      atTop ⊓ 𝓟 K₁ := by
  refine Filter.ext fun S ↦ ?_
  simp only [Filter.mem_map, Filter.mem_inf_principal, Filter.mem_atTop_sets, Set.mem_preimage]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨k₀ + N, fun k hk hkK₁ ↦ ?_⟩
    have hsub : k₀ + (k - k₀) = k := Nat.add_sub_of_le (by omega)
    have hmem : k₀ + (k - k₀) ∈ S := hN (k - k₀) (by omega) (by rwa [hsub])
    rwa [hsub] at hmem
  · rintro ⟨N, hN⟩
    exact ⟨N, fun j hj hkK₁ ↦ hN (k₀ + j) (by omega) hkK₁⟩

private lemma infinite_preimage_add (k₀ : ℕ) {K₁ : Set ℕ} (hK₁ : K₁.Infinite) :
    ((fun j ↦ k₀ + j) ⁻¹' K₁).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨k, hkK₁, hk_gt⟩ := hK₁.exists_gt (k₀ + N)
  refine ⟨k - k₀, ?_, by omega⟩
  change k₀ + (k - k₀) ∈ K₁
  rwa [Nat.add_sub_of_le (by omega : k₀ ≤ k)]

/-- When `nonlinearLeastSquaresObj F` is `C^1` and `nonlinearLeastSquaresObj F (x k) - fTarget` is
uniformly bounded away from zero along an `IsAlg31Run`, along any infinite index set `K₁` with
`x k → xStar`, the direction sequence `d` admits at least one cluster point along `K₁` and every
such cluster point `dBar` satisfies `0 ≤ ⟪∇ (nonlinearLeastSquaresObj F) xStar, dBar⟫_ℝ`. -/
theorem alg31_exists_clusterPt_and_inner_gradient_nonneg
    (hp : ∀ z, p z = 0 → z = 0) (hf : ContDiff ℝ 1 (nonlinearLeastSquaresObj F))
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hAway : ∃ c > 0, ∀ k, c ≤ nonlinearLeastSquaresObj F (x k) - fTarget)
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : Tendsto x (atTop ⊓ 𝓟 K₁) (𝓝 xStar)) :
    (∃ dBar, MapClusterPt dBar (atTop ⊓ 𝓟 K₁) d) ∧
      ∀ dBar, MapClusterPt dBar (atTop ⊓ 𝓟 K₁) d →
        0 ≤ ⟪∇ (nonlinearLeastSquaresObj F) xStar, dBar⟫_ℝ := by
  obtain ⟨k₀, hRun21⟩ := shifted_isAlg21Run_of_boundedAway hRun hAway
  obtain ⟨c, hc_pos, hc⟩ := hAway
  let K₁' : Set ℕ := (fun j ↦ k₀ + j) ⁻¹' K₁
  have hmap : Filter.map (fun j ↦ k₀ + j) (atTop ⊓ 𝓟 K₁') = atTop ⊓ 𝓟 K₁ :=
    map_add_atTop_inf_principal_preimage k₀ K₁
  have hxStar' : Tendsto (fun j ↦ x (k₀ + j)) (atTop ⊓ 𝓟 K₁') (𝓝 xStar) := by
    change Tendsto (x ∘ fun j ↦ k₀ + j) (atTop ⊓ 𝓟 K₁') (𝓝 xStar)
    rwa [← Filter.tendsto_map'_iff, hmap]
  have hcl_iff : ∀ dBar,
      MapClusterPt dBar (atTop ⊓ 𝓟 K₁') (fun j ↦ d (k₀ + j)) ↔
        MapClusterPt dBar (atTop ⊓ 𝓟 K₁) d := by
    intro dBar
    have hcomp : (fun j ↦ d (k₀ + j)) = d ∘ fun j ↦ k₀ + j := rfl
    rw [MapClusterPt, MapClusterPt, hcomp, ← Filter.map_map, hmap]
  obtain ⟨⟨dBar₀, hdBar₀⟩, hnonneg⟩ :=
    alg21_exists_clusterPt_and_inner_gradient_nonneg hp isClosed_univ convex_univ isOpen_univ
      (subset_univ _) hf.contDiffOn hRun21
      ⟨c, hc_pos, fun j ↦ hc (k₀ + j)⟩ (infinite_preimage_add k₀ hK₁) hxStar'
  exact ⟨⟨dBar₀, (hcl_iff dBar₀).mp hdBar₀⟩,
    fun dBar hdBar ↦ hnonneg dBar ((hcl_iff dBar).mpr hdBar)⟩

/-- When `nonlinearLeastSquaresObj F` is `C^1`, `nonlinearLeastSquaresObj F (x k) - fTarget` is
uniformly bounded away from zero along an `IsAlg31Run`, and along an infinite index set `K₁` with
`x k → xStar` the directions `v k` asymptotically align with
`(p (∇ (nonlinearLeastSquaresObj F) (x k)))⁻¹ • ∇ (nonlinearLeastSquaresObj F) (x k)`, every `d'`
with `p d' ≤ Δ` satisfies `0 ≤ ⟪∇ (nonlinearLeastSquaresObj F) xStar, d'⟫_ℝ`. -/
theorem alg31_inner_gradient_nonneg_of_norm_le
    (hp : ∀ z, p z = 0 → z = 0) (hf : ContDiff ℝ 1 (nonlinearLeastSquaresObj F))
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hAway : ∃ c > 0, ∀ k, c ≤ nonlinearLeastSquaresObj F (x k) - fTarget)
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : Tendsto x (atTop ⊓ 𝓟 K₁) (𝓝 xStar))
    (hv : Tendsto
      (fun k ↦ p (v k -
        (p (∇ (nonlinearLeastSquaresObj F) (x k)))⁻¹ • ∇ (nonlinearLeastSquaresObj F) (x k)))
      (atTop ⊓ 𝓟 K₁) (𝓝 0)) :
    ∀ d' : EuclideanSpace ℝ (Fin n), p d' ≤ Δ →
      0 ≤ ⟪∇ (nonlinearLeastSquaresObj F) xStar, d'⟫_ℝ := by
  obtain ⟨k₀, hRun21⟩ := shifted_isAlg21Run_of_boundedAway hRun hAway
  obtain ⟨c, hc_pos, hc⟩ := hAway
  let K₁' : Set ℕ := (fun j ↦ k₀ + j) ⁻¹' K₁
  have hmap : Filter.map (fun j ↦ k₀ + j) (atTop ⊓ 𝓟 K₁') = atTop ⊓ 𝓟 K₁ :=
    map_add_atTop_inf_principal_preimage k₀ K₁
  have hxStar' : Tendsto (fun j ↦ x (k₀ + j)) (atTop ⊓ 𝓟 K₁') (𝓝 xStar) := by
    change Tendsto (x ∘ fun j ↦ k₀ + j) (atTop ⊓ 𝓟 K₁') (𝓝 xStar)
    rwa [← Filter.tendsto_map'_iff, hmap]
  have hv' : Tendsto
      (fun j ↦ p (v (k₀ + j) -
        (p (∇ (nonlinearLeastSquaresObj F) (x (k₀ + j))))⁻¹ •
          ∇ (nonlinearLeastSquaresObj F) (x (k₀ + j))))
      (atTop ⊓ 𝓟 K₁') (𝓝 0) := by
    change Tendsto
      ((fun k ↦ p (v k -
        (p (∇ (nonlinearLeastSquaresObj F) (x k)))⁻¹ • ∇ (nonlinearLeastSquaresObj F) (x k))) ∘
        fun j ↦ k₀ + j) (atTop ⊓ 𝓟 K₁') (𝓝 0)
    rwa [← Filter.tendsto_map'_iff, hmap]
  intro d' hd'
  exact alg21_inner_gradient_nonneg_of_norm_le hp isClosed_univ convex_univ isOpen_univ
    (subset_univ _) hf.contDiffOn hRun21
    ⟨c, hc_pos, fun j ↦ hc (k₀ + j)⟩ (infinite_preimage_add k₀ hK₁) hxStar' hv'
    d' hd' (mem_univ _)

/-- Under the hypotheses of `alg31_inner_gradient_nonneg_of_norm_le` (for a `C^1` objective
`nonlinearLeastSquaresObj F`), the unconstrained least-squares gradient
`∇ (nonlinearLeastSquaresObj F) xStar` vanishes. -/
theorem alg31_gradient_eq_zero_of_boundedAway
    (hp : ∀ z, p z = 0 → z = 0) (hf : ContDiff ℝ 1 (nonlinearLeastSquaresObj F))
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hAway : ∃ c > 0, ∀ k, c ≤ nonlinearLeastSquaresObj F (x k) - fTarget)
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : Tendsto x (atTop ⊓ 𝓟 K₁) (𝓝 xStar))
    (hv : Tendsto
      (fun k ↦ p (v k -
        (p (∇ (nonlinearLeastSquaresObj F) (x k)))⁻¹ • ∇ (nonlinearLeastSquaresObj F) (x k)))
      (atTop ⊓ 𝓟 K₁) (𝓝 0)) :
    ∇ (nonlinearLeastSquaresObj F) xStar = 0 := by
  have hloc := alg31_inner_gradient_nonneg_of_norm_le hp hf hRun hAway hK₁ hxStar hv
  have hΔ_pos : 0 < Δ := (isAlg31Run_iff.mp hRun).1
  let g := ∇ (nonlinearLeastSquaresObj F) xStar
  let t : ℝ := (1 + p (-g) / Δ)⁻¹
  have hden_pos : 0 < 1 + p (-g) / Δ :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (div_nonneg (apply_nonneg p _) hΔ_pos.le))
  have ht_pos : 0 < t := inv_pos.mpr hden_pos
  have htd_norm : p (t • (-g)) ≤ Δ := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg ht_pos.le]
    have heq : Δ * (1 + p (-g) / Δ) = Δ + p (-g) := by field_simp [hΔ_pos.ne']
    exact (inv_mul_le_iff₀ hden_pos).mpr (by linarith)
  have hscaled : 0 ≤ ⟪g, t • (-g)⟫_ℝ := hloc (t • (-g)) htd_norm
  rw [real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, mul_neg] at hscaled
  have hnorm_le : ‖g‖ ^ 2 ≤ 0 := by
    have hzero : t * ‖g‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    rcases mul_eq_zero.mp hzero with ht0 | hsq0
    · exact absurd ht0 ht_pos.ne'
    · exact hsq0.le
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _)))

/-- When the residual map `F` itself is `C^1`, `alg31_gradient_eq_zero_of_boundedAway` implies that
both the least-squares gradient `∇ (nonlinearLeastSquaresObj F) xStar` and the adjoint residual
`(fderiv ℝ F xStar).toLinearMap.adjoint (F xStar)` vanish. -/
theorem alg31_adjoint_fderiv_eq_zero_of_boundedAway
    (hp : ∀ z, p z = 0 → z = 0) (hF : ContDiff ℝ 1 F)
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hAway : ∃ c > 0, ∀ k, c ≤ nonlinearLeastSquaresObj F (x k) - fTarget)
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : Tendsto x (atTop ⊓ 𝓟 K₁) (𝓝 xStar))
    (hv : Tendsto
      (fun k ↦ p (v k -
        (p (∇ (nonlinearLeastSquaresObj F) (x k)))⁻¹ • ∇ (nonlinearLeastSquaresObj F) (x k)))
      (atTop ⊓ 𝓟 K₁) (𝓝 0)) :
    ∇ (nonlinearLeastSquaresObj F) xStar = 0 ∧
      (fderiv ℝ F xStar).toLinearMap.adjoint (F xStar) = 0 := by
  have hg0 := alg31_gradient_eq_zero_of_boundedAway hp
    (contDiff_nonlinearLeastSquaresObj hF) hRun hAway hK₁ hxStar hv
  have hadj : ∇ (nonlinearLeastSquaresObj F) xStar =
      (fderiv ℝ F xStar).toLinearMap.adjoint (F xStar) :=
    gradient_nonlinearLeastSquaresObj (hF.differentiable one_ne_zero xStar)
  exact ⟨hg0, hadj ▸ hg0⟩

/-- Global convergence of the practical nonlinear least-squares algorithm: if
`nonlinearLeastSquaresObj F` is `C^1`, the relaxed initial sublevel set
`{z | nonlinearLeastSquaresObj F z ≤ nonlinearLeastSquaresObj F (x 0) + ∑' k, η k}` is bounded, and
along an infinite index set `K₁` the unit directions `v k` asymptotically align with the
`p`-normalized gradients of `nonlinearLeastSquaresObj F`, then for every tolerance `ε > 0`, either
some iterate achieves `nonlinearLeastSquaresObj F (x k) ≤ fTarget + ε` or `{x k}` admits a cluster
point `xStar` satisfying `(∀ d', 0 ≤ ⟪∇ (nonlinearLeastSquaresObj F) xStar, d'⟫_ℝ)` and
`∇ (nonlinearLeastSquaresObj F) xStar = 0`. -/
theorem alg31_global_convergence
    (hp : ∀ z, p z = 0 → z = 0) (hf : ContDiff ℝ 1 (nonlinearLeastSquaresObj F))
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hBounded : Bornology.IsBounded
      {z | nonlinearLeastSquaresObj F z ≤ nonlinearLeastSquaresObj F (x 0) + ∑' k, η k})
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite)
    (hv : Tendsto
      (fun k ↦ p (v k -
        (p (∇ (nonlinearLeastSquaresObj F) (x k)))⁻¹ • ∇ (nonlinearLeastSquaresObj F) (x k)))
      (atTop ⊓ 𝓟 K₁) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ, nonlinearLeastSquaresObj F (x k) ≤ fTarget + ε) ∨
      ∃ xStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xStar atTop x ∧
        (∀ d' : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪∇ (nonlinearLeastSquaresObj F) xStar, d'⟫_ℝ) ∧
        ∇ (nonlinearLeastSquaresObj F) xStar = 0 := by
  by_cases hex : ∃ k : ℕ, nonlinearLeastSquaresObj F (x k) ≤ fTarget + ε
  · exact Or.inl hex
  · refine Or.inr ?_
    push Not at hex
    have hAway : ∃ c > 0, ∀ k, c ≤ nonlinearLeastSquaresObj F (x k) - fTarget :=
      ⟨ε, hε, fun k ↦ by linarith [hex k]⟩
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      closure {z | nonlinearLeastSquaresObj F z ≤ nonlinearLeastSquaresObj F (x 0) + ∑' k, η k}
    have hx_in_S : ∀ k, x k ∈ S := fun k ↦ subset_closure (hRun.le_init_add_tsum k)
    have hF₁_ne : (atTop ⊓ 𝓟 K₁).NeBot := neBot_atTop_inf_principal_of_infinite_alg31 hK₁
    obtain ⟨xStar, -, hxStar_cl⟩ :=
      hBounded.isCompact_closure.exists_clusterPt
        (tendsto_principal.mpr (Eventually.of_forall hx_in_S) :
          Tendsto x (atTop ⊓ 𝓟 K₁) (𝓟 S))
    obtain ⟨K₂, hK₂_sub, hK₂_inf, hxStar_lim⟩ :=
      mapClusterPt_atTop_inf_principal_iff_exists_infinite_tendsto.mp hxStar_cl
    have hg0 :=
      alg31_gradient_eq_zero_of_boundedAway hp hf hRun hAway hK₂_inf hxStar_lim
        (hv.mono_left (inf_le_inf_left _ (principal_mono.mpr hK₂_sub)))
    refine ⟨xStar, MapClusterPt.mono hxStar_cl inf_le_left, fun d' ↦ ?_, hg0⟩
    simp [hg0]

/-- Global convergence of the practical nonlinear least-squares algorithm for a `C^1` residual map
`F`: under boundedness of the relaxed initial sublevel set and asymptotic gradient alignment along
an infinite index set `K₁`, for every `ε > 0` either some iterate achieves
`nonlinearLeastSquaresObj F (x k) ≤ fTarget + ε` or `{x k}` admits a cluster point `xStar` where
both `∇ (nonlinearLeastSquaresObj F) xStar = 0` and
`(fderiv ℝ F xStar).toLinearMap.adjoint (F xStar) = 0`. -/
theorem alg31_global_convergence_of_contDiff
    (hp : ∀ z, p z = 0 → z = 0) (hF : ContDiff ℝ 1 F)
    (hRun : IsAlg31Run p F fTarget Δ γ η x xRed v d α xTrial)
    (hBounded : Bornology.IsBounded
      {z | nonlinearLeastSquaresObj F z ≤ nonlinearLeastSquaresObj F (x 0) + ∑' k, η k})
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite)
    (hv : Tendsto
      (fun k ↦ p (v k -
        (p (∇ (nonlinearLeastSquaresObj F) (x k)))⁻¹ • ∇ (nonlinearLeastSquaresObj F) (x k)))
      (atTop ⊓ 𝓟 K₁) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ, nonlinearLeastSquaresObj F (x k) ≤ fTarget + ε) ∨
      ∃ xStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xStar atTop x ∧
        (∀ d' : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪∇ (nonlinearLeastSquaresObj F) xStar, d'⟫_ℝ) ∧
        ∇ (nonlinearLeastSquaresObj F) xStar = 0 ∧
        (fderiv ℝ F xStar).toLinearMap.adjoint (F xStar) = 0 := by
  rcases alg31_global_convergence hp (contDiff_nonlinearLeastSquaresObj hF)
      hRun hBounded hK₁ hv hε with htol | ⟨xStar, hcl, hdir, hg0⟩
  · exact Or.inl htol
  · have hadj : ∇ (nonlinearLeastSquaresObj F) xStar =
        (fderiv ℝ F xStar).toLinearMap.adjoint (F xStar) :=
      gradient_nonlinearLeastSquaresObj (hF.differentiable one_ne_zero xStar)
    exact Or.inr ⟨xStar, hcl, hdir, hg0, hadj ▸ hg0⟩

end GlobalConvergenceAlg31

end Papers.arxiv_2104_02823

end
