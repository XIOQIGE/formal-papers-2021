module

/- Source paper attribution (adapted work):
   Adapted from: Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger,
   "Physics-informed Neural Networks-based Model Predictive Control for Multi-link
   Manipulators", arXiv:2109.10793 (v1), https://arxiv.org/abs/2109.10793.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2109_10793.Discretization
public import Papers.arxiv_2109_10793.PhysicsInformedSurrogate

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Nonlinear Model Predictive Control, Adjoint-Free PINN Gradients, and Suboptimality Bounds

Moving-horizon nonlinear model predictive control (NMPC), physics-informed neural network (PINN)
receding-horizon closed-loop control, adjoint-free forward sensitivity derivatives, surrogate
objective perturbation bounds, and joint multi-link manipulator non-vacuity from Sections 1, 3.1,
3.3, and 4 of Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger, *Physics-informed
Neural Networks-based Model Predictive Control for Multi-link Manipulators* (`arXiv:2109.10793v1`):

1. **Quadratic stage cost & angle-only specialization**: `quadraticStageCost`, equivalence with
   `weightedQuadForm`, positive-definite zero criterion, smoothness, `quadraticStageCostFDeriv`,
   `lipschitzOnWith_quadraticStageCost_closedBall`, and 4-state / 2-control diagonal specialization
   (`section4Q`, `section4R`) isolating joint-angle tracking errors from angular velocities.
2. **Moving-horizon NMPC & closed-loop PINN-NMPC**: finite-horizon rollout `horizonRollout`
   (bridged to `Dynamics.stateRollout` and `zohStep`), objective `mpcHorizonCost`, compact
   feasible set `mpcFeasibleControls`, Weierstrass existence (`IsOptimalMpcSequence`,
   `exists_isOptimalMpcSequence`, `exists_isOptimalMpcSequence_univ`), receding-horizon dynamics
   (`closedLoopMpcStep`, `closedLoopMpcTrajectory`), and smooth PINN predictor `pinnStep`.
3. **Adjoint-free forward sensitivity & exact gradient**: recursion `rolloutSensitivity` (splitting
   into state/control partials), operator `rolloutSensitivityCLM`, derivatives
   `hasFDerivAt_horizonRollout` and `hasFDerivAt_quadraticMpcHorizonCost`, and $C^\infty$ smoothness
   and exact gradients for `pinnStep`.
4. **Surrogate perturbation & non-vacuity**: bounded-domain (`LipschitzOnWith`) and global
   (`LipschitzWith`) bounds (`norm_horizonRollout_sub_le_on`, `norm_horizonRollout_sub_le`,
   `abs_mpcHorizonCost_sub_le_on`, `abs_mpcHorizonCost_sub_le`,
   `mpcHorizonCost_nominal_of_surrogate_isMinOn_le_on`,
   `mpcHorizonCost_nominal_of_surrogate_isMinOn_le`,
   `abs_mpcHorizonCost_pinnStep_sub_zohStep_le_on`, `abs_mpcHorizonCost_pinnStep_sub_zohStep_le`),
   quadratic specializations (`abs_mpcHorizonCost_quadratic_sub_le_on`,
   `mpcHorizonCost_nominal_quadratic_of_surrogate_isMinOn_le_on`,
   `abs_mpcHorizonCost_quadratic_pinnStep_sub_zohStep_le_on`), and PowerCube non-vacuity
   (`section4_powerCube_pinn_mpc_nonvacuity`).

## Main declarations

- `quadGradCLM`, `quadraticStageCost`, `quadraticStageCostFDeriv`, `hasFDerivAt_quadraticStageCost`,
  `lipschitzOnWith_quadraticStageCost_closedBall`, `quadraticStageCost_section4`,
  `lipschitzOnWith_quadraticStageCost_section4_stateBox`, `horizonRollout`,
  `caratheodory_zoh_horizonRollout`, `mpcHorizonCost`, `mpcFeasibleControls`,
  `IsOptimalMpcSequence`, `exists_isOptimalMpcSequence`, `closedLoopMpcStep`,
  `closedLoopMpcTrajectory`, `pinnStep`, `contDiff_pinnStep`, `rolloutSensitivity`,
  `rolloutSensitivityCLM`, `hasFDerivAt_horizonRollout`, `hasFDerivAt_quadraticMpcHorizonCost`,
  `hasFDerivAt_pinnQuadraticMpcHorizonCost`, `norm_horizonRollout_sub_le_on`,
  `abs_mpcHorizonCost_sub_le_on`, `mpcHorizonCost_nominal_of_surrogate_isMinOn_le_on`,
  `abs_mpcHorizonCost_pinnStep_sub_zohStep_le_on`, `abs_mpcHorizonCost_quadratic_sub_le_on`,
  `mpcHorizonCost_nominal_quadratic_of_surrogate_isMinOn_le_on`,
  `abs_mpcHorizonCost_quadratic_pinnStep_sub_zohStep_le_on`,
  `section4_powerCube_pinn_mpc_nonvacuity`.

## Source correspondence (`NicKFU21.tex`, `arXiv:2109.10793v1`)

- Section 1 (l. 191), Section 3.1 (*Nonlinear Model Predictive Control*, Eq. (5)–(6), ll. 273–305),
  Section 3.3 (*PINN-based MPC*, ll. 364–371): `quadraticStageCost`, `horizonRollout`,
  `mpcHorizonCost`, `mpcFeasibleControls`, `IsOptimalMpcSequence`, `exists_isOptimalMpcSequence`,
  `closedLoopMpcStep`, `closedLoopMpcTrajectory`, `pinnStep`, `rolloutSensitivity`,
  `hasFDerivAt_horizonRollout`, `hasFDerivAt_quadraticMpcHorizonCost`.
- Section 4.2 (l. 418) & Section 4.3 (*PINN in closed-loop*, ll. 420–485):
  `quadraticStageCost_section4`, `quadraticStageCost_section4_eq_of_manipPos_eq`,
  `contDiff_pinnQuadraticMpcHorizonCost`, `hasFDerivAt_pinnQuadraticMpcHorizonCost`,
  `abs_mpcHorizonCost_sub_le_on`, `mpcHorizonCost_nominal_of_surrogate_isMinOn_le_on`,
  `abs_mpcHorizonCost_pinnStep_sub_zohStep_le_on`, `abs_mpcHorizonCost_quadratic_sub_le_on`,
  `section4_powerCube_pinn_mpc_nonvacuity`.

## Formalization Notes

- Constrained NMPC existence requires explicit nonemptiness of `mpcFeasibleControls` alongside
  compactness of `U_set` and closedness of `X` (`exists_isOptimalMpcSequence`, discharged
  for `X = Set.univ` in `exists_isOptimalMpcSequence_univ` and
  `section4_powerCube_pinn_mpc_nonvacuity`).
- Because the quadratic stage cost (5) is locally Lipschitz on bounded state domains (such as
  `Metric.closedBall 0 Rx` and `section4StateBox`) rather than globally Lipschitz on unbounded
  $\mathbb{R}^n$, the supplementary perturbation bounds are stated in `LipschitzOnWith` form
  (`*_le_on`) and instantiated for `quadraticStageCost` (`abs_mpcHorizonCost_quadratic_sub_le_on`,
  `mpcHorizonCost_nominal_quadratic_of_surrogate_isMinOn_le_on`,
  `abs_mpcHorizonCost_quadratic_pinnStep_sub_zohStep_le_on`), alongside `X = Set.univ` versions.
-/

public section

open Filter Function MeasureTheory Set PaperLib
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2109_10793

/-! ### Section 1: Quadratic Stage Cost, Fréchet Derivative, and Section 4.3 Specialization -/

section QuadraticStageCost

private lemma weightedQuadForm_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedQuadForm M v = ∑ i : Fin d, ∑ j : Fin d, M i j * v.ofLp i * v.ofLp j := by
  rw [weightedQuadForm_def]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma contDiff_weightedQuadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (weightedQuadForm M) := by
  rw [funext (weightedQuadForm_eq_sum M)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := i))).mul
      (contDiff_piLp_apply (p := 2) (i := j))

/-- Continuous linear functional `dv ↦ 2 vᵀ M dv` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def quadGradCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i : Fin d, (2 * ∑ k : Fin d, v.ofLp k * M k i) • EuclideanSpace.proj (𝕜 := ℝ) i

theorem quadGradCLM_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    quadGradCLM M v =
      ∑ i : Fin d, (2 * ∑ k : Fin d, v.ofLp k * M k i) • EuclideanSpace.proj (𝕜 := ℝ) i := rfl

@[simp, grind =]
theorem quadGradCLM_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v dv : EuclideanSpace ℝ (Fin d)) :
    quadGradCLM M v dv = 2 * dotProduct v.ofLp (M.mulVec dv.ofLp) := by
  have hp : ∀ i : Fin d, EuclideanSpace.proj (𝕜 := ℝ) i dv = dv.ofLp i := fun _ ↦ rfl
  rw [quadGradCLM_def, sum_apply]
  simp only [smul_apply, hp, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasFDerivAt_weightedQuadForm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (weightedQuadForm M) (quadGradCLM M v) v := by
  have hp : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      EuclideanSpace.proj (𝕜 := ℝ) i y = y.ofLp i := fun _ _ ↦ rfl
  have hfun : weightedQuadForm M = fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, ∑ j : Fin d,
        (M i j * EuclideanSpace.proj (𝕜 := ℝ) i y) * EuclideanSpace.proj (𝕜 := ℝ) j y := by
    funext y; rw [weightedQuadForm_eq_sum]; rfl
  rw [hfun]
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, ∑ j : Fin d,
      (M i j * EuclideanSpace.proj (𝕜 := ℝ) i y) * EuclideanSpace.proj (𝕜 := ℝ) j y)
      (∑ i : Fin d, ∑ j : Fin d,
        ((M i j * v.ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) i +
          (M i j * v.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) j)) v := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hi : HasFDerivAt (fun y ↦ M i j * EuclideanSpace.proj (𝕜 := ℝ) i y)
        (M i j • EuclideanSpace.proj (𝕜 := ℝ) i) v :=
      (M i j • EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)
    convert hi.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := v)) using 1
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [add_apply, smul_apply, hp, smul_eq_mul]; ring
  convert hsum using 1
  refine ContinuousLinearMap.ext fun dv ↦ ?_
  rw [quadGradCLM_apply]
  simp only [sum_apply, add_apply, smul_apply, hp, smul_eq_mul, Finset.sum_add_distrib]
  have hswap : (∑ x : Fin d, ∑ y : Fin d, M x y * v.ofLp y * dv.ofLp x) =
      ∑ i : Fin d, ∑ j : Fin d, M i j * v.ofLp i * dv.ofLp j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hM.apply j i]
  have hrhs : dotProduct v.ofLp (M.mulVec dv.ofLp) =
      ∑ i : Fin d, ∑ j : Fin d, M i j * v.ofLp i * dv.ofLp j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap, hrhs]; ring

variable {n m : ℕ}

section StageCostDefs

variable (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)

/-- Quadratic tracking stage cost `ℓ(xRef, x, u) = ‖xRef - x‖_Q² + ‖u‖_R²`. When `Q` and `R` are
positive semidefinite, this equals `(xRef - x)ᵀ Q (xRef - x) + uᵀ R u` (`Real.sqrt` inside
`weightedSeminorm` totalizes negative values of `weightedQuadForm` to `0` outside the PSD cone). -/
@[expose] noncomputable def quadraticStageCost (xRef x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  weightedSeminorm Q (xRef - x) ^ 2 + weightedSeminorm R u ^ 2

theorem quadraticStageCost_def (xRef x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    quadraticStageCost Q R xRef x u =
      weightedSeminorm Q (xRef - x) ^ 2 + weightedSeminorm R u ^ 2 := rfl

/-- Nonnegativity `0 ≤ quadraticStageCost Q R xRef x u` for all matrices `Q` and `R`. -/
theorem quadraticStageCost_nonneg (xRef x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : 0 ≤ quadraticStageCost Q R xRef x u := by
  rw [quadraticStageCost_def]; positivity

@[simp, grind =]
theorem quadraticStageCost_self_zero (xRef : EuclideanSpace ℝ (Fin n)) :
    quadraticStageCost Q R xRef xRef 0 = 0 := by simp [quadraticStageCost_def]

/-- Joint continuity of `(xRef, x, u) ↦ quadraticStageCost Q R xRef x u`. -/
theorem continuous_quadraticStageCost :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        quadraticStageCost Q R p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ quadraticStageCost Q R p.1 p.2.1 p.2.2) =
      fun p ↦ Real.sqrt (weightedQuadForm Q (p.1 - p.2.1)) ^ 2 +
        Real.sqrt (weightedQuadForm R p.2.2) ^ 2 := by
    funext p; rw [quadraticStageCost_def, weightedSeminorm_def, weightedSeminorm_def]
  rw [hfun]
  have hQc := (contDiff_weightedQuadForm Q).continuous.comp
    (continuous_fst.sub (continuous_fst.comp (X := EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) continuous_snd))
  have hRc := (contDiff_weightedQuadForm R).continuous.comp
    (continuous_snd.comp (X := EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) continuous_snd)
  exact ((Real.continuous_sqrt.comp hQc).pow 2).add ((Real.continuous_sqrt.comp hRc).pow 2)

/-- Bundled continuous linear map `(dx, du) ↦ 2 (x - xRef)ᵀ Q dx + 2 uᵀ R du` representing the
Fréchet derivative of `(x, u) ↦ quadraticStageCost Q R xRef x u` for symmetric `Q` and `R`. -/
@[expose] noncomputable def quadraticStageCostFDeriv (xRef x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
  (quadGradCLM Q (x - xRef)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) +
  (quadGradCLM R u).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))

theorem quadraticStageCostFDeriv_def (xRef x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    quadraticStageCostFDeriv Q R xRef x u =
      (quadGradCLM Q (x - xRef)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) +
      (quadGradCLM R u).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) := rfl

@[simp, grind =]
theorem quadraticStageCostFDeriv_apply (xRef x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    quadraticStageCostFDeriv Q R xRef x u d =
      2 * dotProduct (x - xRef).ofLp (Q.mulVec d.1.ofLp) +
        2 * dotProduct u.ofLp (R.mulVec d.2.ofLp) := by
  simp [quadraticStageCostFDeriv_def]

end StageCostDefs

section StageCostPosSemidef

variable {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}

/-- When `Q` and `R` are positive semidefinite, `quadraticStageCost Q R xRef x u` equals
`weightedQuadForm Q (xRef - x) + weightedQuadForm R u`. -/
theorem quadraticStageCost_eq_weightedQuadForm (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (xRef x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    quadraticStageCost Q R xRef x u = weightedQuadForm Q (xRef - x) + weightedQuadForm R u := by
  rw [quadraticStageCost_def, sq_weightedSeminorm hQ, sq_weightedSeminorm hR]

/-- For PSD `Q` and PD `R`, `quadraticStageCost Q R xRef x u = 0 ↔ Q *ᵥ (xRef - x) = 0 ∧ u = 0`. -/
theorem quadraticStageCost_eq_zero_iff_mulVec (hQ : Q.PosSemidef) (hR : R.PosDef)
    (xRef x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    quadraticStageCost Q R xRef x u = 0 ↔ Q.mulVec (xRef - x).ofLp = 0 ∧ u = 0 := by
  rw [quadraticStageCost_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, weightedSeminorm_eq_zero_iff_mulVec_eq_zero hQ,
    weightedSeminorm_eq_zero_iff hR]

/-- When `Q` and `R` are strictly positive definite, `quadraticStageCost Q R xRef x u = 0` iff
`x = xRef ∧ u = 0`. -/
theorem quadraticStageCost_eq_zero_iff (hQ : Q.PosDef) (hR : R.PosDef)
    (xRef x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    quadraticStageCost Q R xRef x u = 0 ↔ x = xRef ∧ u = 0 := by
  rw [quadraticStageCost_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, weightedSeminorm_eq_zero_iff hQ,
    weightedSeminorm_eq_zero_iff hR, sub_eq_zero, eq_comm (a := xRef)]

/-- Joint `C^∞` smoothness of `(x, u) ↦ quadraticStageCost Q R xRef x u` for PSD `Q` and `R`. -/
theorem contDiff_quadraticStageCost (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (xRef : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      quadraticStageCost Q R xRef p.1 p.2) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      quadraticStageCost Q R xRef p.1 p.2) =
      fun p ↦ weightedQuadForm Q (xRef - p.1) + weightedQuadForm R p.2 :=
    funext fun p ↦ quadraticStageCost_eq_weightedQuadForm hQ hR xRef p.1 p.2
  rw [hfun]
  exact ((contDiff_weightedQuadForm Q).comp (contDiff_const.sub contDiff_fst)).add
    ((contDiff_weightedQuadForm R).comp contDiff_snd)

/-- **Exact Fréchet derivative of `quadraticStageCost`**: when `Q` and `R` are positive
semidefinite, `(x, u) ↦ quadraticStageCost Q R xRef x u` has Fréchet derivative
`quadraticStageCostFDeriv Q R xRef x u` at `(x, u)`. -/
theorem hasFDerivAt_quadraticStageCost (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (xRef x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      quadraticStageCost Q R xRef p.1 p.2) (quadraticStageCostFDeriv Q R xRef x u) (x, u) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      quadraticStageCost Q R xRef p.1 p.2) =
      fun p ↦ weightedQuadForm Q (p.1 - xRef) + weightedQuadForm R p.2 := by
    funext p
    rw [quadraticStageCost_eq_weightedQuadForm hQ hR,
      show xRef - p.1 = -(p.1 - xRef) by abel, weightedQuadForm_neg]
  rw [hfun, quadraticStageCostFDeriv_def]
  have hdQ := hasFDerivAt_weightedQuadForm (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)
    (x - xRef)
  have hdR := hasFDerivAt_weightedQuadForm (Matrix.isHermitian_iff_isSymm.mp hR.isHermitian) u
  have hin : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ p.1 - xRef)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) (x, u) := by
    simpa using ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m))).hasFDerivAt (x := (x, u))).sub_const xRef
  have h1 : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        weightedQuadForm Q (p.1 - xRef))
      ((quadGradCLM Q (x - xRef)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))))
      (x, u) := by exact hdQ.comp (x, u) hin
  have h2 : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ weightedQuadForm R p.2)
      ((quadGradCLM R u).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))))
      (x, u) := by
    change HasFDerivAt (weightedQuadForm R ∘
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) _ (x, u)
    exact hdR.comp (x, u) ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m))).hasFDerivAt (x := (x, u)))
  exact h1.add h2

/-- Pointwise directional evaluation of `fderiv` of `quadraticStageCost Q R xRef` at `(x, u)`. -/
theorem fderiv_quadraticStageCost_apply (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (xRef x dx : EuclideanSpace ℝ (Fin n)) (u du : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      quadraticStageCost Q R xRef p.1 p.2) (x, u) (dx, du) =
      2 * dotProduct (x - xRef).ofLp (Q.mulVec dx.ofLp) +
        2 * dotProduct u.ofLp (R.mulVec du.ofLp) := by
  rw [(hasFDerivAt_quadraticStageCost hQ hR xRef x u).fderiv, quadraticStageCostFDeriv_apply]

private lemma weightedQuadForm_sub_eq_symm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsSymm) (a b : EuclideanSpace ℝ (Fin d)) :
    weightedQuadForm Q a - weightedQuadForm Q b =
      dotProduct (a + b).ofLp (Q.mulVec (a - b).ofLp) := by
  rw [weightedQuadForm_def, weightedQuadForm_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub]
  have hsym : dotProduct b.ofLp (Q.mulVec a.ofLp) = dotProduct a.ofLp (Q.mulVec b.ofLp) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hQ.eq]
  have h1 : dotProduct (a.ofLp + b.ofLp) (Q.mulVec (a.ofLp - b.ofLp)) =
      dotProduct a.ofLp (Q.mulVec a.ofLp) - dotProduct a.ofLp (Q.mulVec b.ofLp) +
        dotProduct b.ofLp (Q.mulVec a.ofLp) - dotProduct b.ofLp (Q.mulVec b.ofLp) := by
    simp only [Matrix.mulVec_sub, add_dotProduct, dotProduct_sub]; ring
  linarith

private lemma abs_dotProduct_mulVec_le {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |dotProduct u.ofLp (Q.mulVec v.ofLp)| ≤
      (∑ i : Fin d, ∑ j : Fin d, |Q i j|) * ‖u‖ * ‖v‖ := by
  have hsum : dotProduct u.ofLp (Q.mulVec v.ofLp) =
      ∑ i : Fin d, ∑ j : Fin d, Q i j * u.ofLp i * v.ofLp j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have hterm : ∑ i : Fin d, ∑ j : Fin d, |Q i j * u.ofLp i * v.ofLp j| ≤
      ∑ i : Fin d, ∑ j : Fin d, |Q i j| * ‖u‖ * ‖v‖ := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_mul]
    have hu := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le u i)
    have hv := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v j)
    gcongr
  exact hterm.trans_eq (by simp_rw [← Finset.sum_mul])

/-- **Local Lipschitz continuity of the quadratic stage cost on closed balls**: for `Q.PosSemidef`
and `0 ≤ Rx`, `x ↦ quadraticStageCost Q R xRef x u` is `LipschitzOnWith` on `Metric.closedBall 0
Rx` with explicit constant `2 * (‖xRef‖ + Rx) * ∑ i, ∑ j, |Q i j|`. -/
theorem lipschitzOnWith_quadraticStageCost_closedBall
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (xRef : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) {Rx : ℝ} (hRx : 0 ≤ Rx) :
    LipschitzOnWith
      ⟨2 * (‖xRef‖ + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|), by positivity⟩
      (fun x ↦ quadraticStageCost Q R xRef x u) (Metric.closedBall 0 Rx) := by
  intro x hx y hy
  rw [edist_dist, edist_dist]
  have hQ_pos : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |Q i j| := by positivity
  have hx_norm : ‖x‖ ≤ Rx := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_norm : ‖y‖ ≤ Rx := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hdiff : quadraticStageCost Q R xRef x u - quadraticStageCost Q R xRef y u =
      dotProduct (2 • xRef - (x + y)).ofLp (Q.mulVec (y - x).ofLp) := by
    rw [quadraticStageCost_eq_weightedQuadForm hQ hR,
      quadraticStageCost_eq_weightedQuadForm hQ hR]
    have hsub : weightedQuadForm Q (xRef - x) + weightedQuadForm R u -
        (weightedQuadForm Q (xRef - y) + weightedQuadForm R u) =
        weightedQuadForm Q (xRef - x) - weightedQuadForm Q (xRef - y) := by ring
    rw [hsub, weightedQuadForm_sub_eq_symm hQ.isHermitian.isSymm,
      show (xRef - x) + (xRef - y) = 2 • xRef - (x + y) by rw [two_smul]; abel,
      show (xRef - x) - (xRef - y) = y - x by abel]
  have hsum_norm : ‖2 • xRef - (x + y)‖ ≤ 2 * (‖xRef‖ + Rx) := by
    have h2 : ‖2 • xRef‖ ≤ 2 * ‖xRef‖ := by
      rw [two_smul]; exact (norm_add_le xRef xRef).trans_eq (by ring)
    linarith [norm_sub_le (2 • xRef) (x + y), norm_add_le x y]
  have hdist : dist (quadraticStageCost Q R xRef x u) (quadraticStageCost Q R xRef y u) ≤
      2 * (‖xRef‖ + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|) * dist x y := by
    rw [Real.dist_eq, dist_eq_norm, hdiff]
    calc |dotProduct (2 • xRef - (x + y)).ofLp (Q.mulVec (y - x).ofLp)|
      _ ≤ (∑ i : Fin n, ∑ j : Fin n, |Q i j|) * ‖2 • xRef - (x + y)‖ * ‖y - x‖ :=
          abs_dotProduct_mulVec_le Q _ _
      _ ≤ (∑ i : Fin n, ∑ j : Fin n, |Q i j|) * (2 * (‖xRef‖ + Rx)) * ‖x - y‖ := by
          rw [norm_sub_rev x y]; gcongr
      _ = 2 * (‖xRef‖ + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|) * ‖x - y‖ := by ring
  refine (ENNReal.ofReal_le_ofReal hdist).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 1
  exact ENNReal.ofReal_coe_nnreal (p := ⟨2 * (‖xRef‖ + Rx) * ∑ i, ∑ j, |Q i j|, by positivity⟩)

end StageCostPosSemidef

end QuadraticStageCost

section Section4StageCost

private lemma manipPos_ofLp_zero (x : EuclideanSpace ℝ (Fin 4)) :
    (manipPos x).ofLp 0 = x.ofLp 0 := rfl
private lemma manipPos_ofLp_one (x : EuclideanSpace ℝ (Fin 4)) :
    (manipPos x).ofLp 1 = x.ofLp 1 := rfl

/-- **Section 4.3 angle-only stage-cost formula**: for `section4Q = diag(1, 1, 0, 0)` and
`section4R = diag(10⁻⁶, 10⁻⁶)`, `quadraticStageCost` penalizes only `(xRef₀ - x₀)² + (xRef₁ - x₁)²`
plus `10⁻⁶ (u₀² + u₁²)`. -/
theorem quadraticStageCost_section4 (xRef x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    quadraticStageCost section4Q section4R xRef x u =
      (xRef.ofLp 0 - x.ofLp 0) ^ 2 + (xRef.ofLp 1 - x.ofLp 1) ^ 2 +
        (1 / 1000000) * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by
  rw [quadraticStageCost_eq_weightedQuadForm posSemidef_section4Q posSemidef_section4R,
    weightedQuadForm_def, weightedQuadForm_def, dotProduct_section4Q_mulVec,
    dotProduct_section4R_mulVec]; rfl

/-- Norm decomposition of `quadraticStageCost section4Q section4R` via `manipPos : ℝ⁴ → ℝ²`. -/
theorem quadraticStageCost_section4_eq_norm_manipPos (xRef x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    quadraticStageCost section4Q section4R xRef x u =
      ‖manipPos xRef - manipPos x‖ ^ 2 + (1 / 1000000) * ‖u‖ ^ 2 := by
  rw [quadraticStageCost_section4, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, manipPos_ofLp_zero, manipPos_ofLp_one]

/-- **Angular-velocity invariance of Section 4.3 stage cost**: `quadraticStageCost section4Q
section4R xRef x u` depends on `xRef` and `x` solely through `manipPos xRef` and `manipPos x`. -/
theorem quadraticStageCost_section4_eq_of_manipPos_eq {xRef₁ xRef₂ x₁ x₂ : EuclideanSpace ℝ (Fin 4)}
    (u : EuclideanSpace ℝ (Fin 2)) (hxRef : manipPos xRef₁ = manipPos xRef₂)
    (hx : manipPos x₁ = manipPos x₂) :
    quadraticStageCost section4Q section4R xRef₁ x₁ u =
      quadraticStageCost section4Q section4R xRef₂ x₂ u := by
  rw [quadraticStageCost_section4_eq_norm_manipPos, quadraticStageCost_section4_eq_norm_manipPos,
    hxRef, hx]

/-- Zero-cost characterization for `section4Q` and `section4R`: the stage cost vanishes iff
`manipPos x = manipPos xRef` and `u = 0`, with no constraint on `manipVel x`. -/
theorem quadraticStageCost_section4_eq_zero_iff (xRef x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    quadraticStageCost section4Q section4R xRef x u = 0 ↔ manipPos x = manipPos xRef ∧ u = 0 := by
  rw [quadraticStageCost_section4_eq_norm_manipPos]
  have h1 : 0 ≤ ‖manipPos xRef - manipPos x‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 / 1000000 : ℝ) * ‖u‖ ^ 2 := by positivity
  have hc : (1 / 1000000 : ℝ) ≠ 0 := by norm_num
  rw [add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero]
  simp only [hc, false_or, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm (a := manipPos xRef)]

/-- The compact Section 4 state box `section4StateBox = [-π, π]² × [-2.5, 2.5]²` is contained in
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 7`. -/
theorem section4StateBox_subset_closedBall :
    section4StateBox ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 7 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hbd : ∀ (i : Fin 4) (b : ℝ), |x.ofLp i| ≤ b → x.ofLp i ^ 2 ≤ b ^ 2 := fun i b hb ↦ by
    nlinarith [sq_abs (x.ofLp i), abs_nonneg (x.ofLp i)]
  have hlo : section4StateLo 0 = -Real.pi ∧ section4StateLo 1 = -Real.pi ∧
      section4StateLo 2 = -5 / 2 ∧ section4StateLo 3 = -5 / 2 := ⟨rfl, rfl, rfl, rfl⟩
  have hhi : section4StateHi 0 = Real.pi ∧ section4StateHi 1 = Real.pi ∧
      section4StateHi 2 = 5 / 2 ∧ section4StateHi 3 = 5 / 2 := ⟨rfl, rfl, rfl, rfl⟩
  have hsq : ‖x‖ ^ 2 ≤ (7 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    linarith [hbd 0 4 (abs_le.mpr ⟨by linarith [(hx 0).1, hlo.1, hpi],
        by linarith [(hx 0).2, hhi.1, hpi]⟩),
      hbd 1 4 (abs_le.mpr ⟨by linarith [(hx 1).1, hlo.2.1, hpi],
        by linarith [(hx 1).2, hhi.2.1, hpi]⟩),
      hbd 2 (5 / 2) (abs_le.mpr ⟨by linarith [(hx 2).1, hlo.2.2.1],
        by linarith [(hx 2).2, hhi.2.2.1]⟩),
      hbd 3 (5 / 2) (abs_le.mpr ⟨by linarith [(hx 3).1, hlo.2.2.2],
        by linarith [(hx 3).2, hhi.2.2.2]⟩)]
  exact le_of_sq_le_sq hsq (by norm_num)

private lemma sum_abs_section4Q : (∑ i : Fin 4, ∑ j : Fin 4, |section4Q i j|) = 2 := by
  rw [section4Q_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, Matrix.diagonal_apply]
  norm_num

/-- **Local Lipschitz continuity of the Section 4.3 stage cost on `section4StateBox`**: on
`section4StateBox`, `x ↦ quadraticStageCost section4Q section4R xRef x u` is `LipschitzOnWith`
with constant `4 * (‖xRef‖ + 7)`. -/
theorem lipschitzOnWith_quadraticStageCost_section4_stateBox
    (xRef : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    LipschitzOnWith ⟨4 * (‖xRef‖ + 7), by positivity⟩
      (fun x ↦ quadraticStageCost section4Q section4R xRef x u) section4StateBox := by
  have hball := (lipschitzOnWith_quadraticStageCost_closedBall
    posSemidef_section4Q posSemidef_section4R xRef u (by norm_num : (0 : ℝ) ≤ 7)).mono
    section4StateBox_subset_closedBall
  refine hball.weaken (Subtype.coe_le_coe.mp ?_)
  change 2 * (‖xRef‖ + 7) * (∑ i : Fin 4, ∑ j : Fin 4, |section4Q i j|) ≤ 4 * (‖xRef‖ + 7)
  rw [sum_abs_section4Q]; linarith

end Section4StageCost

/-! ### Section 2: Moving-Horizon Discrete-Time Optimal Control & Closed-Loop PINN-NMPC -/

section HorizonRollout

variable {E U : Type*}

/-- Finite-horizon discrete-time prediction rollout `j ↦ x_{ρ+j}` (`j : Fin (H + 1)`) starting at
`x_ρ : E` under horizon control sequence `uHor : Fin H → U` and transition map `Φ : E → U → E`. -/
@[expose]
def horizonRollout (Φ : E → U → E) (x_ρ : E) {H : ℕ} (uHor : Fin H → U) (j : Fin (H + 1)) : E :=
  Fin.induction x_ρ (fun i xi ↦ Φ xi (uHor i)) j

theorem horizonRollout_def (Φ : E → U → E) (x_ρ : E) {H : ℕ} (uHor : Fin H → U)
    (j : Fin (H + 1)) :
    horizonRollout Φ x_ρ uHor j = Fin.induction x_ρ (fun i xi ↦ Φ xi (uHor i)) j := rfl

@[simp, grind =]
theorem horizonRollout_zero (Φ : E → U → E) (x_ρ : E) {H : ℕ} (uHor : Fin H → U) :
    horizonRollout Φ x_ρ uHor 0 = x_ρ := rfl

@[simp, grind =]
theorem horizonRollout_succ (Φ : E → U → E) (x_ρ : E) {H : ℕ} (uHor : Fin H → U) (j : Fin H) :
    horizonRollout Φ x_ρ uHor j.succ = Φ (horizonRollout Φ x_ρ uHor j.castSucc) (uHor j) := by
  rw [horizonRollout_def, Fin.induction_succ, ← horizonRollout_def]

/-- Equilibrium invariance of `horizonRollout` under `Φ x_ρ u_eq = x_ρ`. -/
theorem horizonRollout_const_of_fixed {Φ : E → U → E} {x_ρ : E} {u_eq : U}
    (hfix : Φ x_ρ u_eq = x_ρ) {H : ℕ} (j : Fin (H + 1)) :
    horizonRollout Φ x_ρ (fun _ : Fin H ↦ u_eq) j = x_ρ := by
  induction j using Fin.induction with
  | zero => rfl
  | succ _ ih => rw [horizonRollout_succ, ih, hfix]

/-- Bridge between `horizonRollout` and `Dynamics.stateRollout` for any `uSeq` agreeing on
`Fin H`. -/
theorem horizonRollout_eq_stateRollout (Φ : E → U → E) (x_ρ : E) {H : ℕ} (uHor : Fin H → U)
    (uSeq : ℕ → U) (hu : ∀ i : Fin H, uSeq i.1 = uHor i) (j : Fin (H + 1)) :
    horizonRollout Φ x_ρ uHor j = Dynamics.stateRollout (fun _ ↦ Φ) x_ρ uSeq j.1 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [horizonRollout_succ, ih, Fin.val_succ, Dynamics.stateRollout_succ, Fin.val_castSucc, hu i]

/-- Continuity of `uHor ↦ horizonRollout Φ x_ρ uHor j` when `Function.uncurry Φ` is continuous. -/
theorem continuous_horizonRollout [TopologicalSpace E] [TopologicalSpace U] {Φ : E → U → E}
    (hΦ : Continuous (Function.uncurry Φ)) (x_ρ : E) {H : ℕ} (j : Fin (H + 1)) :
    Continuous (fun uHor : Fin H → U ↦ horizonRollout Φ x_ρ uHor j) := by
  induction j using Fin.induction with
  | zero => simpa only [horizonRollout_zero] using continuous_const
  | succ i ih =>
    have hfun : (fun uHor : Fin H → U ↦ horizonRollout Φ x_ρ uHor i.succ) =
        fun uHor ↦ Function.uncurry Φ (horizonRollout Φ x_ρ uHor i.castSucc, uHor i) :=
      funext fun uHor ↦ horizonRollout_succ Φ x_ρ uHor i
    rw [hfun]; exact hΦ.comp (ih.prodMk (continuous_apply i))

end HorizonRollout

/-- **Exact continuous-to-horizon ZOH bridge**: along any Carathéodory solution `x` driven by
`zohControl t_ρ τ uSeq` (`0 < τ`) over `[t_ρ, timeGrid t_ρ τ H]`, the sampled states at
`timeGrid t_ρ τ j.1` equal `horizonRollout (zohStep f τ) x_ρ (fun i : Fin H ↦ uSeq i.1) j`. -/
theorem caratheodory_zoh_horizonRollout {n m H : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin m)} {t_ρ τ : ℝ} {x_ρ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hτ : 0 < τ)
    (hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, ∀ v ∈ Metric.closedBall 0 R,
      LipschitzOnWith K (fun y ↦ f y v) (Metric.closedBall 0 R))
    (hx : IsCaratheodorySolutionOn f (zohControl t_ρ τ uSeq) t_ρ (timeGrid t_ρ τ H) x_ρ x)
    (j : Fin (H + 1)) :
    x (timeGrid t_ρ τ j.1) = horizonRollout (zohStep f τ) x_ρ (fun i : Fin H ↦ uSeq i.1) j := by
  rw [caratheodory_zoh_grid_eq_stateRollout hτ (Nat.le_of_lt_succ j.2) hLip hx,
    horizonRollout_eq_stateRollout (zohStep f τ) x_ρ _ uSeq (fun _ ↦ rfl) j]

section MpcProblem

variable {E U : Type*}

/-- Moving-horizon discrete-time objective `J_ρ(x_ρ, uHor) = ∑_{j=0}^{H-1} ℓ(xRef_{ρ+j}, x_j, u_j)`
evaluated along `horizonRollout Φ x_ρ uHor`. -/
@[expose] def mpcHorizonCost (ℓ : E → E → U → ℝ) (Φ : E → U → E) (xRef : ℕ → E) (ρ H : ℕ) (x_ρ : E)
    (uHor : Fin H → U) : ℝ :=
  ∑ j : Fin H, ℓ (xRef (ρ + j.1)) (horizonRollout Φ x_ρ uHor j.castSucc) (uHor j)

theorem mpcHorizonCost_def (ℓ : E → E → U → ℝ) (Φ : E → U → E) (xRef : ℕ → E) (ρ H : ℕ)
    (x_ρ : E) (uHor : Fin H → U) :
    mpcHorizonCost ℓ Φ xRef ρ H x_ρ uHor =
      ∑ j : Fin H, ℓ (xRef (ρ + j.1)) (horizonRollout Φ x_ρ uHor j.castSucc) (uHor j) := rfl

@[simp, grind =]
theorem mpcHorizonCost_zero_horizon (ℓ : E → E → U → ℝ) (Φ : E → U → E) (xRef : ℕ → E) (ρ : ℕ)
    (x_ρ : E) (uHor : Fin 0 → U) : mpcHorizonCost ℓ Φ xRef ρ 0 x_ρ uHor = 0 := by
  simp [mpcHorizonCost_def]

/-- Nonnegativity of `mpcHorizonCost` whenever `ℓ` is pointwise nonnegative. -/
theorem mpcHorizonCost_nonneg {ℓ : E → E → U → ℝ} (hℓ : ∀ r x u, 0 ≤ ℓ r x u) (Φ : E → U → E)
    (xRef : ℕ → E) (ρ H : ℕ) (x_ρ : E) (uHor : Fin H → U) :
    0 ≤ mpcHorizonCost ℓ Φ xRef ρ H x_ρ uHor :=
  Finset.sum_nonneg fun _ _ ↦ hℓ _ _ _

/-- Equivalence between `mpcHorizonCost` and `∑ k ∈ Finset.Ico ρ (ρ + H), ℓ (xRef k) (xSeq k)
(uSeq k)` along any trajectory satisfying `xSeq (k + 1) = Φ (xSeq k) (uSeq k)` on `[ρ, ρ + H)`. -/
theorem mpcHorizonCost_eq_sum_Ico (ℓ : E → E → U → ℝ) (Φ : E → U → E) (xRef : ℕ → E) (ρ H : ℕ)
    (x_ρ : E) (uHor : Fin H → U) (xSeq : ℕ → E) (uSeq : ℕ → U) (hx₀ : xSeq ρ = x_ρ)
    (hu : ∀ j : Fin H, uSeq (ρ + j.1) = uHor j)
    (hstep : ∀ k ∈ Finset.Ico ρ (ρ + H), xSeq (k + 1) = Φ (xSeq k) (uSeq k)) :
    mpcHorizonCost ℓ Φ xRef ρ H x_ρ uHor =
      ∑ k ∈ Finset.Ico ρ (ρ + H), ℓ (xRef k) (xSeq k) (uSeq k) := by
  have hx_eq : ∀ j : Fin (H + 1), xSeq (ρ + j.1) = horizonRollout Φ x_ρ uHor j := fun j ↦ by
    induction j using Fin.induction with
    | zero => simpa using hx₀
    | succ i ih =>
      rw [horizonRollout_succ, ← ih, ← hu i, Fin.val_succ, Fin.val_castSucc, ← Nat.add_assoc]
      exact hstep (ρ + i.1) (Finset.mem_Ico.mpr ⟨Nat.le_add_right ρ i.1, by omega⟩)
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mpcHorizonCost_def,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ℓ (xRef (ρ + j)) (xSeq (ρ + j)) (uSeq (ρ + j))) H]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hx_eq j.castSucc, Fin.val_castSucc, hu j]

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {g : ι → α → ℝ} (hg : ∀ i, Continuous (g i)) : Continuous (fun a ↦ ∑ i : ι, g i a) := by
  classical
  refine Finset.univ.induction_on (motive := fun s ↦ Continuous (fun a ↦ ∑ i ∈ s, g i a))
    continuous_const fun i s hi ih ↦ ?_
  have hadd : (fun a ↦ ∑ j ∈ insert i s, g j a) = fun a ↦ g i a + ∑ j ∈ s, g j a :=
    funext fun _ ↦ Finset.sum_insert hi
  rw [hadd]; exact (hg i).fun_add ih

/-- Continuity of `mpcHorizonCost ℓ Φ xRef ρ H x_ρ` when `ℓ` and `Φ` are jointly continuous. -/
theorem continuous_mpcHorizonCost [TopologicalSpace E] [TopologicalSpace U] {ℓ : E → E → U → ℝ}
    {Φ : E → U → E} (hℓ : Continuous (fun p : E × E × U ↦ ℓ p.1 p.2.1 p.2.2))
    (hΦ : Continuous (Function.uncurry Φ)) (xRef : ℕ → E) (ρ H : ℕ) (x_ρ : E) :
    Continuous (mpcHorizonCost ℓ Φ xRef ρ H x_ρ) :=
  continuous_sum_univ fun j ↦ hℓ.comp (continuous_const.prodMk
    ((continuous_horizonRollout hΦ x_ρ j.castSucc).prodMk (continuous_apply j)))

/-- Set of feasible horizon control sequences `uHor : Fin H → U` satisfying `uHor j ∈ U_set`
(`j < H`) and `horizonRollout Φ x_ρ uHor j ∈ X` (`j ≤ H`). -/
@[expose] def mpcFeasibleControls (Φ : E → U → E) (X : Set E) (U_set : Set U) (H : ℕ) (x_ρ : E) :
    Set (Fin H → U) :=
  {uHor | (∀ j : Fin H, uHor j ∈ U_set) ∧ ∀ j : Fin (H + 1), horizonRollout Φ x_ρ uHor j ∈ X}

theorem mpcFeasibleControls_def (Φ : E → U → E) (X : Set E) (U_set : Set U) (H : ℕ) (x_ρ : E) :
    mpcFeasibleControls Φ X U_set H x_ρ =
      {uHor | (∀ j : Fin H, uHor j ∈ U_set) ∧
        ∀ j : Fin (H + 1), horizonRollout Φ x_ρ uHor j ∈ X} := rfl

@[grind =]
theorem mem_mpcFeasibleControls_iff {Φ : E → U → E} {X : Set E} {U_set : Set U} {H : ℕ} {x_ρ : E}
    {uHor : Fin H → U} :
    uHor ∈ mpcFeasibleControls Φ X U_set H x_ρ ↔
      (∀ j : Fin H, uHor j ∈ U_set) ∧ ∀ j : Fin (H + 1), horizonRollout Φ x_ρ uHor j ∈ X := Iff.rfl

/-- Without state constraints (`X = Set.univ`), `mpcFeasibleControls` equals `Set.univ.pi`. -/
theorem mpcFeasibleControls_univ_state (Φ : E → U → E) (U_set : Set U) (H : ℕ) (x_ρ : E) :
    mpcFeasibleControls Φ Set.univ U_set H x_ρ = Set.univ.pi (fun _ : Fin H ↦ U_set) := by
  ext uHor; simp [mem_mpcFeasibleControls_iff]

/-- **Compactness of the NMPC feasible control set**: if `Function.uncurry Φ` is continuous,
`U_set` is compact, and `X` is closed, then `mpcFeasibleControls Φ X U_set H x_ρ` is compact. -/
theorem isCompact_mpcFeasibleControls [TopologicalSpace E] [TopologicalSpace U] {Φ : E → U → E}
    {X : Set E} {U_set : Set U} (hΦ : Continuous (Function.uncurry Φ)) (hU : IsCompact U_set)
    (hX : IsClosed X) (H : ℕ) (x_ρ : E) : IsCompact (mpcFeasibleControls Φ X U_set H x_ρ) := by
  have heq : mpcFeasibleControls Φ X U_set H x_ρ = (Set.univ.pi fun _ : Fin H ↦ U_set) ∩
      ⋂ j : Fin (H + 1), (fun uHor : Fin H → U ↦ horizonRollout Φ x_ρ uHor j) ⁻¹' X := by
    ext uHor; simp [mem_mpcFeasibleControls_iff]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ hU).inter_right
    (isClosed_iInter fun j ↦ hX.preimage (continuous_horizonRollout hΦ x_ρ j))

/-- **Equilibrium viability**: if `x_ρ ∈ X`, `u_eq ∈ U_set`, and `Φ x_ρ u_eq = x_ρ`, then
`fun _ ↦ u_eq` belongs to `mpcFeasibleControls Φ X U_set H x_ρ`. -/
theorem const_mem_mpcFeasibleControls_of_fixed {Φ : E → U → E} {X : Set E} {U_set : Set U}
    {x_ρ : E} {u_eq : U} (hx : x_ρ ∈ X) (hu : u_eq ∈ U_set) (hfix : Φ x_ρ u_eq = x_ρ) (H : ℕ) :
    (fun _ : Fin H ↦ u_eq) ∈ mpcFeasibleControls Φ X U_set H x_ρ :=
  ⟨fun _ ↦ hu, fun j ↦ (horizonRollout_const_of_fixed hfix j).symm ▸ hx⟩

/-- Optimality predicate for the moving-horizon discrete-time optimal control problem at step `ρ`:
`uOpt` belongs to `mpcFeasibleControls Φ X U_set H x_ρ` and minimizes `mpcHorizonCost`. -/
@[expose] def IsOptimalMpcSequence (ℓ : E → E → U → ℝ) (Φ : E → U → E) (X : Set E) (U_set : Set U)
    (xRef : ℕ → E) (ρ H : ℕ) (x_ρ : E) (uOpt : Fin H → U) : Prop :=
  uOpt ∈ mpcFeasibleControls Φ X U_set H x_ρ ∧
    IsMinOn (mpcHorizonCost ℓ Φ xRef ρ H x_ρ) (mpcFeasibleControls Φ X U_set H x_ρ) uOpt

theorem isOptimalMpcSequence_def (ℓ : E → E → U → ℝ) (Φ : E → U → E) (X : Set E) (U_set : Set U)
    (xRef : ℕ → E) (ρ H : ℕ) (x_ρ : E) (uOpt : Fin H → U) :
    IsOptimalMpcSequence ℓ Φ X U_set xRef ρ H x_ρ uOpt =
      (uOpt ∈ mpcFeasibleControls Φ X U_set H x_ρ ∧
        IsMinOn (mpcHorizonCost ℓ Φ xRef ρ H x_ρ)
          (mpcFeasibleControls Φ X U_set H x_ρ) uOpt) := rfl

@[grind =]
theorem isOptimalMpcSequence_iff {ℓ : E → E → U → ℝ} {Φ : E → U → E} {X : Set E} {U_set : Set U}
    {xRef : ℕ → E} {ρ H : ℕ} {x_ρ : E} {uOpt : Fin H → U} :
    IsOptimalMpcSequence ℓ Φ X U_set xRef ρ H x_ρ uOpt ↔
      uOpt ∈ mpcFeasibleControls Φ X U_set H x_ρ ∧
        IsMinOn (mpcHorizonCost ℓ Φ xRef ρ H x_ρ)
          (mpcFeasibleControls Φ X U_set H x_ρ) uOpt := Iff.rfl

/-- Every optimal MPC sequence achieves cost at most that of any feasible competitor. -/
theorem IsOptimalMpcSequence.cost_le {ℓ : E → E → U → ℝ} {Φ : E → U → E} {X : Set E}
    {U_set : Set U} {xRef : ℕ → E} {ρ H : ℕ} {x_ρ : E} {uOpt uHor : Fin H → U}
    (hOpt : IsOptimalMpcSequence ℓ Φ X U_set xRef ρ H x_ρ uOpt)
    (hu : uHor ∈ mpcFeasibleControls Φ X U_set H x_ρ) :
    mpcHorizonCost ℓ Φ xRef ρ H x_ρ uOpt ≤ mpcHorizonCost ℓ Φ xRef ρ H x_ρ uHor := hOpt.2 hu

/-- **Weierstrass existence theorem for constrained NMPC**: if `ℓ` and `Φ` are continuous, `U_set`
is compact, `X` is closed, and `mpcFeasibleControls Φ X U_set H x_ρ` is nonempty, then an optimal
horizon control sequence `uOpt` exists. -/
theorem exists_isOptimalMpcSequence [TopologicalSpace E] [TopologicalSpace U] {ℓ : E → E → U → ℝ}
    {Φ : E → U → E} {X : Set E} {U_set : Set U}
    (hℓ : Continuous (fun p : E × E × U ↦ ℓ p.1 p.2.1 p.2.2))
    (hΦ : Continuous (Function.uncurry Φ)) (hU : IsCompact U_set) (hX : IsClosed X)
    (xRef : ℕ → E) (ρ H : ℕ) {x_ρ : E} (hFeas : (mpcFeasibleControls Φ X U_set H x_ρ).Nonempty) :
    ∃ uOpt : Fin H → U, IsOptimalMpcSequence ℓ Φ X U_set xRef ρ H x_ρ uOpt :=
  (isCompact_mpcFeasibleControls hΦ hU hX H x_ρ).exists_isMinOn hFeas
    (continuous_mpcHorizonCost hℓ hΦ xRef ρ H x_ρ).continuousOn

/-- **Unconditional NMPC existence without state constraints**: when `X = Set.univ` and `U_set` is
compact and nonempty, an optimal horizon control sequence `uOpt` exists from every `x_ρ`. -/
theorem exists_isOptimalMpcSequence_univ [TopologicalSpace E] [TopologicalSpace U]
    {ℓ : E → E → U → ℝ} {Φ : E → U → E} {U_set : Set U}
    (hℓ : Continuous (fun p : E × E × U ↦ ℓ p.1 p.2.1 p.2.2))
    (hΦ : Continuous (Function.uncurry Φ)) (hU : IsCompact U_set) (hU_ne : U_set.Nonempty)
    (xRef : ℕ → E) (ρ H : ℕ) (x_ρ : E) :
    ∃ uOpt : Fin H → U, IsOptimalMpcSequence ℓ Φ Set.univ U_set xRef ρ H x_ρ uOpt := by
  obtain ⟨u₀, hu₀⟩ := hU_ne
  exact exists_isOptimalMpcSequence hℓ hΦ hU isClosed_univ xRef ρ H
    ⟨fun _ ↦ u₀, fun _ ↦ hu₀, fun _ ↦ Set.mem_univ _⟩

end MpcProblem

section ClosedLoop

variable {E U : Type*}

/-- Single receding-horizon closed-loop NMPC transition applying the first control action `π ρ x 0`
of the `(H + 1)`-step horizon policy `π` to the plant transition map `Φ_plant`. -/
@[expose]
def closedLoopMpcStep (Φ_plant : E → U → E) {H : ℕ} (π : ℕ → E → (Fin (H + 1) → U)) (ρ : ℕ)
    (x : E) : E := Φ_plant x (π ρ x 0)

theorem closedLoopMpcStep_def (Φ_plant : E → U → E) {H : ℕ} (π : ℕ → E → (Fin (H + 1) → U))
    (ρ : ℕ) (x : E) : closedLoopMpcStep Φ_plant π ρ x = Φ_plant x (π ρ x 0) := rfl

/-- Closed-loop receding-horizon NMPC state trajectory `ρ ↦ x_ρ` starting at `x₀`. -/
@[expose] def closedLoopMpcTrajectory (Φ_plant : E → U → E) {H : ℕ} (π : ℕ → E → (Fin (H + 1) → U))
    (x₀ : E) : ℕ → E :=
  Dynamics.stateRollout (fun ρ x _ ↦ closedLoopMpcStep Φ_plant π ρ x) x₀ (fun _ ↦ ())

theorem closedLoopMpcTrajectory_def (Φ_plant : E → U → E) {H : ℕ} (π : ℕ → E → (Fin (H + 1) → U))
    (x₀ : E) :
    closedLoopMpcTrajectory Φ_plant π x₀ =
      Dynamics.stateRollout (fun ρ x _ ↦ closedLoopMpcStep Φ_plant π ρ x) x₀ (fun _ ↦ ()) := rfl

@[simp, grind =]
theorem closedLoopMpcTrajectory_zero (Φ_plant : E → U → E) {H : ℕ} (π : ℕ → E → (Fin (H + 1) → U))
    (x₀ : E) : closedLoopMpcTrajectory Φ_plant π x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem closedLoopMpcTrajectory_succ (Φ_plant : E → U → E) {H : ℕ} (π : ℕ → E → (Fin (H + 1) → U))
    (x₀ : E) (ρ : ℕ) :
    closedLoopMpcTrajectory Φ_plant π x₀ (ρ + 1) =
      Φ_plant (closedLoopMpcTrajectory Φ_plant π x₀ ρ)
        (π ρ (closedLoopMpcTrajectory Φ_plant π x₀ ρ) 0) := rfl

/-- **Recursive closed-loop constraint satisfaction**: when `Φ_plant = Φ`, `x₀ ∈ X`, and `π ρ x`
returns an optimal `(H + 1)`-step sequence whenever `x ∈ X`, the closed-loop trajectory stays in
`X` and applies admissible controls in `U_set` at every step `ρ`. -/
theorem closedLoopMpcTrajectory_mem_of_isOptimalMpcSequence {ℓ : E → E → U → ℝ} {Φ : E → U → E}
    {X : Set E} {U_set : Set U} {xRef : ℕ → E} {H : ℕ} {π : ℕ → E → (Fin (H + 1) → U)} {x₀ : E}
    (hx₀ : x₀ ∈ X)
    (hπ : ∀ ρ x, x ∈ X → IsOptimalMpcSequence ℓ Φ X U_set xRef ρ (H + 1) x (π ρ x)) (ρ : ℕ) :
    closedLoopMpcTrajectory Φ π x₀ ρ ∈ X ∧
      π ρ (closedLoopMpcTrajectory Φ π x₀ ρ) 0 ∈ U_set := by
  have hx : ∀ k, closedLoopMpcTrajectory Φ π x₀ k ∈ X := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      have hsucc := (hπ k _ ih).1.2 (0 : Fin (H + 1)).succ
      rw [horizonRollout_succ] at hsucc; simpa using hsucc
  exact ⟨hx ρ, (hπ ρ _ (hx ρ)).1.1 0⟩

end ClosedLoop

section PinnStep

variable {n m : ℕ} (c₀ : NeuralNetwork.ANNChain (1 + n + m) n) (τ : ℝ)

/-- PINN surrogate discrete-time one-step predictor `pinnStep c₀ τ ω x u = tanhPinnFlow c₀ τ x u ω`
replacing numerical ODE integration inside the NMPC prediction loop. -/
@[expose] noncomputable def pinnStep (ω : EuclideanSpace ℝ (Fin c₀.paramCount))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  tanhPinnFlow c₀ τ x u ω

theorem pinnStep_def (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : pinnStep c₀ τ ω x u = tanhPinnFlow c₀ τ x u ω := rfl

@[simp, grind =]
theorem pinnStep_zero_weights (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    pinnStep c₀ τ 0 x u = 0 := by rw [pinnStep_def, tanhPinnFlow_zero_weights]

/-- Agreement of `horizonRollout (pinnStep c₀ τ ω)` with `selfLoopRollout (tanhPinnFlow c₀)`. -/
theorem horizonRollout_pinnStep_eq_selfLoopRollout {H : ℕ}
    (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) (x_ρ : EuclideanSpace ℝ (Fin n))
    (uSeq : ℕ → EuclideanSpace ℝ (Fin m)) (j : Fin (H + 1)) :
    horizonRollout (pinnStep c₀ τ ω) x_ρ (fun i : Fin H ↦ uSeq i.1) j =
      selfLoopRollout (tanhPinnFlow c₀) τ ω x_ρ uSeq j.1 := by
  rw [selfLoopRollout_def]
  exact horizonRollout_eq_stateRollout (pinnStep c₀ τ ω) x_ρ _ uSeq (fun _ ↦ rfl) j

/-- Unconditional joint `C^∞` smoothness of `(x, u) ↦ pinnStep c₀ τ ω x u` for every `τ` and `ω`. -/
theorem contDiff_pinnStep (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    ContDiff ℝ ⊤ (Function.uncurry (pinnStep c₀ τ ω)) := by
  have hfun : Function.uncurry (pinnStep c₀ τ ω) =
      fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ tanhPinnFlow c₀ τ q.1 q.2 ω :=
    funext fun _ ↦ rfl
  rw [hfun]
  exact (contDiff_tanhPinnFlow c₀).comp
    (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))

end PinnStep

/-! ### Section 3: Adjoint-Free Forward Sensitivity & Exact Gradient of PINN-Based NMPC -/

section ForwardSensitivity

variable {n m : ℕ}

section RolloutSensitivityDefs

variable (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (x_ρ : EuclideanSpace ℝ (Fin n)) {H : ℕ}

/-- Adjoint-free forward-mode sensitivity recursion `S_j = D(horizonRollout Φ x_ρ · j)(uHor)(δu)`
along `horizonRollout`, initialized at `S_0 = 0` and propagated in a single forward pass via
`S_{j+1} = D(uncurry Φ)(x_j, u_j)(S_j, δu_j)`. -/
@[expose] noncomputable def rolloutSensitivity (uHor δu : Fin H → EuclideanSpace ℝ (Fin m))
    (j : Fin (H + 1)) : EuclideanSpace ℝ (Fin n) :=
  Fin.induction 0 (fun i Si ↦
    fderiv ℝ (Function.uncurry Φ) (horizonRollout Φ x_ρ uHor i.castSucc, uHor i) (Si, δu i)) j

theorem rolloutSensitivity_def (uHor δu : Fin H → EuclideanSpace ℝ (Fin m)) (j : Fin (H + 1)) :
    rolloutSensitivity Φ x_ρ uHor δu j = Fin.induction 0 (fun i Si ↦
      fderiv ℝ (Function.uncurry Φ) (horizonRollout Φ x_ρ uHor i.castSucc, uHor i) (Si, δu i)) j :=
  rfl

@[simp, grind =]
theorem rolloutSensitivity_zero (uHor δu : Fin H → EuclideanSpace ℝ (Fin m)) :
    rolloutSensitivity Φ x_ρ uHor δu 0 = 0 := rfl

@[simp, grind =]
theorem rolloutSensitivity_succ (uHor δu : Fin H → EuclideanSpace ℝ (Fin m)) (j : Fin H) :
    rolloutSensitivity Φ x_ρ uHor δu j.succ =
      fderiv ℝ (Function.uncurry Φ) (horizonRollout Φ x_ρ uHor j.castSucc, uHor j)
        (rolloutSensitivity Φ x_ρ uHor δu j.castSucc, δu j) := by
  rw [rolloutSensitivity_def, Fin.induction_succ, ← rolloutSensitivity_def]

/-- Bundled continuous linear operator sending `δu` to `rolloutSensitivity Φ x_ρ uHor δu j`. -/
@[expose] noncomputable def rolloutSensitivityCLM (uHor : Fin H → EuclideanSpace ℝ (Fin m))
    (j : Fin (H + 1)) : (Fin H → EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Fin.induction 0 (fun i Li ↦ (fderiv ℝ (Function.uncurry Φ)
    (horizonRollout Φ x_ρ uHor i.castSucc, uHor i)).comp (Li.prod (ContinuousLinearMap.proj i))) j

theorem rolloutSensitivityCLM_def (uHor : Fin H → EuclideanSpace ℝ (Fin m)) (j : Fin (H + 1)) :
    rolloutSensitivityCLM Φ x_ρ uHor j = Fin.induction 0 (fun i Li ↦ (fderiv ℝ (Function.uncurry Φ)
      (horizonRollout Φ x_ρ uHor i.castSucc, uHor i)).comp
        (Li.prod (ContinuousLinearMap.proj i))) j := rfl

@[simp, grind =]
theorem rolloutSensitivityCLM_apply (uHor δu : Fin H → EuclideanSpace ℝ (Fin m))
    (j : Fin (H + 1)) :
    rolloutSensitivityCLM Φ x_ρ uHor j δu = rolloutSensitivity Φ x_ρ uHor δu j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ _ ih =>
    rw [rolloutSensitivityCLM_def, Fin.induction_succ, ← rolloutSensitivityCLM_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, ih, rolloutSensitivity_succ]

end RolloutSensitivityDefs

section RolloutSensitivityCalc

variable {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}

/-- **Partial-derivative decomposition of forward sensitivity**: when `Function.uncurry Φ` is
differentiable at `(x_j, u_j)`, `rolloutSensitivity` splits into `(∂_x Φ)(x_j, u_j) S_j +
(∂_u Φ)(x_j, u_j) δu_j`. -/
theorem rolloutSensitivity_succ_eq_partials (x_ρ : EuclideanSpace ℝ (Fin n)) {H : ℕ}
    (uHor δu : Fin H → EuclideanSpace ℝ (Fin m)) (j : Fin H)
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (horizonRollout Φ x_ρ uHor j.castSucc, uHor j)) :
    rolloutSensitivity Φ x_ρ uHor δu j.succ =
      fderiv ℝ (fun x ↦ Φ x (uHor j)) (horizonRollout Φ x_ρ uHor j.castSucc)
        (rolloutSensitivity Φ x_ρ uHor δu j.castSucc) +
      fderiv ℝ (fun u ↦ Φ (horizonRollout Φ x_ρ uHor j.castSucc) u) (uHor j) (δu j) := by
  set xj := horizonRollout Φ x_ρ uHor j.castSucc
  set Sj := rolloutSensitivity Φ x_ρ uHor δu j.castSucc
  have hx : HasFDerivAt (fun x ↦ Φ x (uHor j)) ((fderiv ℝ (Function.uncurry Φ) (xj, uHor j)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))) xj := by
    change HasFDerivAt (Function.uncurry Φ ∘ fun x ↦ (x, uHor j)) _ xj
    exact hΦ.hasFDerivAt.comp xj ((hasFDerivAt_id xj).prodMk (hasFDerivAt_const (uHor j) xj))
  have hu : HasFDerivAt (fun u ↦ Φ xj u) ((fderiv ℝ (Function.uncurry Φ) (xj, uHor j)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))))
      (uHor j) := by
    change HasFDerivAt (Function.uncurry Φ ∘ fun u ↦ (xj, u)) _ (uHor j)
    exact hΦ.hasFDerivAt.comp (uHor j)
      ((hasFDerivAt_const xj (uHor j)).prodMk (hasFDerivAt_id (uHor j)))
  rw [rolloutSensitivity_succ, hx.fderiv, hu.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    ← map_add]
  congr 1; ext <;> simp [Sj]

/-- **Exact Fréchet derivative of `horizonRollout`**: if `Function.uncurry Φ` is differentiable,
then `u' ↦ horizonRollout Φ x_ρ u' j` has Fréchet derivative `rolloutSensitivityCLM Φ x_ρ uHor j`
at `uHor`. -/
theorem hasFDerivAt_horizonRollout (hΦ : Differentiable ℝ (Function.uncurry Φ))
    (x_ρ : EuclideanSpace ℝ (Fin n)) {H : ℕ} (uHor : Fin H → EuclideanSpace ℝ (Fin m))
    (j : Fin (H + 1)) :
    HasFDerivAt (fun u' ↦ horizonRollout Φ x_ρ u' j)
      (rolloutSensitivityCLM Φ x_ρ uHor j) uHor := by
  induction j using Fin.induction with
  | zero =>
    simpa only [horizonRollout_zero, rolloutSensitivityCLM_def, Fin.induction_zero] using
      hasFDerivAt_const x_ρ uHor
  | succ i ih =>
    have hfun : (fun u' : Fin H → EuclideanSpace ℝ (Fin m) ↦ horizonRollout Φ x_ρ u' i.succ) =
        Function.uncurry Φ ∘ fun u' ↦ (horizonRollout Φ x_ρ u' i.castSucc, u' i) :=
      funext fun u' ↦ horizonRollout_succ Φ x_ρ u' i
    have hproj : HasFDerivAt (fun u' : Fin H → EuclideanSpace ℝ (Fin m) ↦ u' i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H ↦ EuclideanSpace ℝ (Fin m)) i)
        uHor :=
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin H ↦ EuclideanSpace ℝ (Fin m)) i).hasFDerivAt (x := uHor)
    rw [hfun, rolloutSensitivityCLM_def, Fin.induction_succ, ← rolloutSensitivityCLM_def]
    exact (hΦ (horizonRollout Φ x_ρ uHor i.castSucc, uHor i)).hasFDerivAt.comp uHor
      (ih.prodMk hproj)

/-- Pointwise evaluation of `fderiv` of `u' ↦ horizonRollout Φ x_ρ u' j` at `uHor` along `δu`. -/
theorem fderiv_horizonRollout_apply (hΦ : Differentiable ℝ (Function.uncurry Φ))
    (x_ρ : EuclideanSpace ℝ (Fin n)) {H : ℕ} (uHor δu : Fin H → EuclideanSpace ℝ (Fin m))
    (j : Fin (H + 1)) :
    fderiv ℝ (fun u' ↦ horizonRollout Φ x_ρ u' j) uHor δu =
      rolloutSensitivity Φ x_ρ uHor δu j := by
  rw [(hasFDerivAt_horizonRollout hΦ x_ρ uHor j).fderiv, rolloutSensitivityCLM_apply]

/-- Higher-order smoothness propagation along `horizonRollout`. -/
theorem contDiff_horizonRollout {k : WithTop ℕ∞} (hΦ : ContDiff ℝ k (Function.uncurry Φ))
    (x_ρ : EuclideanSpace ℝ (Fin n)) {H : ℕ} (j : Fin (H + 1)) :
    ContDiff ℝ k (fun uHor : Fin H → EuclideanSpace ℝ (Fin m) ↦ horizonRollout Φ x_ρ uHor j) := by
  induction j using Fin.induction with
  | zero => simpa only [horizonRollout_zero] using contDiff_const
  | succ i ih =>
    have hfun : (fun uHor : Fin H → EuclideanSpace ℝ (Fin m) ↦ horizonRollout Φ x_ρ uHor i.succ) =
        fun uHor ↦ Function.uncurry Φ (horizonRollout Φ x_ρ uHor i.castSucc, uHor i) :=
      funext fun uHor ↦ horizonRollout_succ Φ x_ρ uHor i
    rw [hfun]
    exact hΦ.comp (ih.prodMk (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin H ↦ EuclideanSpace ℝ (Fin m)) i).contDiff)

/-- Smoothness of `mpcHorizonCost ℓ Φ xRef ρ H x_ρ` whenever each `ℓ (xRef (ρ + j))` and
`Function.uncurry Φ` are `ContDiff ℝ k`. -/
theorem contDiff_mpcHorizonCost {k : WithTop ℕ∞}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xRef : ℕ → EuclideanSpace ℝ (Fin n)} {ρ H : ℕ}
    (hℓ : ∀ j : Fin H, ContDiff ℝ k
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ℓ (xRef (ρ + j.1)) p.1 p.2))
    (hΦ : ContDiff ℝ k (Function.uncurry Φ)) (x_ρ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (mpcHorizonCost ℓ Φ xRef ρ H x_ρ) :=
  ContDiff.sum fun j _ ↦ (hℓ j).comp ((contDiff_horizonRollout hΦ x_ρ j.castSucc).prodMk
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H ↦ EuclideanSpace ℝ (Fin m)) j).contDiff)

end RolloutSensitivityCalc

/-- Bundled continuous linear functional representing the exact Fréchet derivative of
`mpcHorizonCost (quadraticStageCost Q R) Φ xRef ρ H x_ρ` at `uHor`. -/
@[expose] noncomputable def quadraticMpcCostFDeriv (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xRef : ℕ → EuclideanSpace ℝ (Fin n)) (ρ H : ℕ) (x_ρ : EuclideanSpace ℝ (Fin n))
    (uHor : Fin H → EuclideanSpace ℝ (Fin m)) :
    (Fin H → EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
  ∑ j : Fin H, (quadraticStageCostFDeriv Q R (xRef (ρ + j.1))
    (horizonRollout Φ x_ρ uHor j.castSucc) (uHor j)).comp
      ((rolloutSensitivityCLM Φ x_ρ uHor j.castSucc).prod (ContinuousLinearMap.proj j))

theorem quadraticMpcCostFDeriv_def (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xRef : ℕ → EuclideanSpace ℝ (Fin n)) (ρ H : ℕ) (x_ρ : EuclideanSpace ℝ (Fin n))
    (uHor : Fin H → EuclideanSpace ℝ (Fin m)) :
    quadraticMpcCostFDeriv Q R Φ xRef ρ H x_ρ uHor =
      ∑ j : Fin H, (quadraticStageCostFDeriv Q R (xRef (ρ + j.1))
        (horizonRollout Φ x_ρ uHor j.castSucc) (uHor j)).comp
          ((rolloutSensitivityCLM Φ x_ρ uHor j.castSucc).prod (ContinuousLinearMap.proj j)) := rfl

@[simp, grind =]
theorem quadraticMpcCostFDeriv_apply (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xRef : ℕ → EuclideanSpace ℝ (Fin n)) (ρ H : ℕ) (x_ρ : EuclideanSpace ℝ (Fin n))
    (uHor δu : Fin H → EuclideanSpace ℝ (Fin m)) :
    quadraticMpcCostFDeriv Q R Φ xRef ρ H x_ρ uHor δu =
      ∑ j : Fin H,
        (2 * dotProduct (horizonRollout Φ x_ρ uHor j.castSucc - xRef (ρ + j.1)).ofLp
            (Q.mulVec (rolloutSensitivity Φ x_ρ uHor δu j.castSucc).ofLp) +
          2 * dotProduct (uHor j).ofLp (R.mulVec (δu j).ofLp)) := by
  simp [quadraticMpcCostFDeriv_def]

section QuadraticMpcCalculus

variable {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}

/-- **Adjoint-free exact Fréchet derivative of the quadratic NMPC horizon cost**: when `Q` and `R`
are positive semidefinite and `Function.uncurry Φ` is differentiable,
`mpcHorizonCost (quadraticStageCost Q R) Φ xRef ρ H x_ρ` has Fréchet derivative
`quadraticMpcCostFDeriv Q R Φ xRef ρ H x_ρ uHor` at `uHor`. -/
theorem hasFDerivAt_quadraticMpcHorizonCost
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hΦ : Differentiable ℝ (Function.uncurry Φ))
    (xRef : ℕ → EuclideanSpace ℝ (Fin n)) (ρ H : ℕ) (x_ρ : EuclideanSpace ℝ (Fin n))
    (uHor : Fin H → EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (mpcHorizonCost (quadraticStageCost Q R) Φ xRef ρ H x_ρ)
      (quadraticMpcCostFDeriv Q R Φ xRef ρ H x_ρ uHor) uHor := by
  rw [quadraticMpcCostFDeriv_def]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hproj : HasFDerivAt (fun u' : Fin H → EuclideanSpace ℝ (Fin m) ↦ u' j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H ↦ EuclideanSpace ℝ (Fin m)) j)
      uHor :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin H ↦ EuclideanSpace ℝ (Fin m)) j).hasFDerivAt (x := uHor)
  exact (hasFDerivAt_quadraticStageCost hQ hR (xRef (ρ + j.1))
    (horizonRollout Φ x_ρ uHor j.castSucc) (uHor j)).comp uHor
    ((hasFDerivAt_horizonRollout hΦ x_ρ uHor j.castSucc).prodMk hproj)

/-- Pointwise directional evaluation of `fderiv` of the quadratic NMPC horizon cost at `uHor`. -/
theorem fderiv_quadraticMpcHorizonCost_apply
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hΦ : Differentiable ℝ (Function.uncurry Φ))
    (xRef : ℕ → EuclideanSpace ℝ (Fin n)) (ρ H : ℕ) (x_ρ : EuclideanSpace ℝ (Fin n))
    (uHor δu : Fin H → EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (mpcHorizonCost (quadraticStageCost Q R) Φ xRef ρ H x_ρ) uHor δu =
      ∑ j : Fin H,
        (2 * dotProduct (horizonRollout Φ x_ρ uHor j.castSucc - xRef (ρ + j.1)).ofLp
            (Q.mulVec (rolloutSensitivity Φ x_ρ uHor δu j.castSucc).ofLp) +
          2 * dotProduct (uHor j).ofLp (R.mulVec (δu j).ofLp)) := by
  rw [(hasFDerivAt_quadraticMpcHorizonCost hQ hR hΦ xRef ρ H x_ρ uHor).fderiv,
    quadraticMpcCostFDeriv_apply]

/-- `ContDiff ℝ ⊤` smoothness of the quadratic NMPC horizon cost for PSD `Q, R` and smooth `Φ`. -/
theorem contDiff_quadraticMpcHorizonCost
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hΦ : ContDiff ℝ ⊤ (Function.uncurry Φ))
    (xRef : ℕ → EuclideanSpace ℝ (Fin n)) (ρ H : ℕ) (x_ρ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (mpcHorizonCost (quadraticStageCost Q R) Φ xRef ρ H x_ρ) :=
  contDiff_mpcHorizonCost (fun j ↦ contDiff_quadraticStageCost hQ hR (xRef (ρ + j.1))) hΦ x_ρ

/-- **Unconditional `C^∞` smoothness of the PINN-based quadratic NMPC objective** for any PSD
`Q, R`, network `c₀`, sampling period `τ`, and weight vector `ω`. -/
theorem contDiff_pinnQuadraticMpcHorizonCost (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (c₀ : NeuralNetwork.ANNChain (1 + n + m) n) (τ : ℝ)
    (ω : EuclideanSpace ℝ (Fin c₀.paramCount))
    (xRef : ℕ → EuclideanSpace ℝ (Fin n)) (ρ H : ℕ) (x_ρ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (mpcHorizonCost (quadraticStageCost Q R) (pinnStep c₀ τ ω) xRef ρ H x_ρ) :=
  contDiff_quadraticMpcHorizonCost hQ hR (contDiff_pinnStep c₀ τ ω) xRef ρ H x_ρ

/-- **Exact adjoint-free forward-sensitivity Fréchet derivative of PINN-based NMPC** for every
weight vector `ω`. -/
theorem hasFDerivAt_pinnQuadraticMpcHorizonCost (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (c₀ : NeuralNetwork.ANNChain (1 + n + m) n) (τ : ℝ)
    (ω : EuclideanSpace ℝ (Fin c₀.paramCount)) (xRef : ℕ → EuclideanSpace ℝ (Fin n)) (ρ H : ℕ)
    (x_ρ : EuclideanSpace ℝ (Fin n)) (uHor : Fin H → EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (mpcHorizonCost (quadraticStageCost Q R) (pinnStep c₀ τ ω) xRef ρ H x_ρ)
      (quadraticMpcCostFDeriv Q R (pinnStep c₀ τ ω) xRef ρ H x_ρ uHor) uHor :=
  hasFDerivAt_quadraticMpcHorizonCost hQ hR
    ((contDiff_pinnStep c₀ τ ω).differentiable (by simp)) xRef ρ H x_ρ uHor

end QuadraticMpcCalculus

end ForwardSensitivity

/-! ### Section 4: Surrogate-vs-Nominal NMPC Objective Perturbation & Suboptimality Guarantee -/

section SurrogatePerturbation

section AbstractPerturbation

variable {E U : Type*} [SeminormedAddCommGroup E]

/-- **Bounded-domain finite-horizon discrete Grönwall rollout perturbation**: if `Φ (·, uHor j)`
is `L`-Lipschitz on `X` in state, both the surrogate and nominal rollouts stay inside `X` at all
step inputs `j.castSucc`, and `Φ_hat` incurs one-step error at most `ε` along its rollout, then at
step `j` the state discrepancy is bounded by `ε * ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i`. -/
theorem norm_horizonRollout_sub_le_on {Φ_hat Φ : E → U → E} {X : Set E} {x_ρ : E} {H : ℕ}
    {uHor : Fin H → U} {L : ℝ≥0} {ε : ℝ}
    (hLip : ∀ j : Fin H, LipschitzOnWith L (fun x ↦ Φ x (uHor j)) X)
    (hxHat : ∀ j : Fin H, horizonRollout Φ_hat x_ρ uHor j.castSucc ∈ X)
    (hxNom : ∀ j : Fin H, horizonRollout Φ x_ρ uHor j.castSucc ∈ X)
    (herr : ∀ j : Fin H, ‖Φ_hat (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
      Φ (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j)‖ ≤ ε) (j : Fin (H + 1)) :
    ‖horizonRollout Φ_hat x_ρ uHor j - horizonRollout Φ x_ρ uHor j‖ ≤
      ε * ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i := by
  induction j using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [horizonRollout_succ, horizonRollout_succ, Fin.val_succ]
    set xHat := horizonRollout Φ_hat x_ρ uHor k.castSucc
    set xNom := horizonRollout Φ x_ρ uHor k.castSucc
    have hstep : ‖Φ_hat xHat (uHor k) - Φ xHat (uHor k)‖ ≤ ε := herr k
    have hprop : ‖Φ xHat (uHor k) - Φ xNom (uHor k)‖ ≤ (L : ℝ) * ‖xHat - xNom‖ := by
      simpa [dist_eq_norm] using (hLip k).dist_le_mul xHat (hxHat k) xNom (hxNom k)
    have htri := norm_sub_le_norm_sub_add_norm_sub (Φ_hat xHat (uHor k)) (Φ xHat (uHor k))
      (Φ xNom (uHor k))
    have hmul : (L : ℝ) * ‖xHat - xNom‖ ≤
        (L : ℝ) * (ε * ∑ i ∈ Finset.range k.1, (L : ℝ) ^ i) := by
      simpa [Fin.val_castSucc] using mul_le_mul_of_nonneg_left ih L.coe_nonneg
    have hsum : ε + (L : ℝ) * (ε * ∑ i ∈ Finset.range k.1, (L : ℝ) ^ i) =
        ε * ∑ i ∈ Finset.range (k.1 + 1), (L : ℝ) ^ i := by
      rw [Finset.sum_range_succ', pow_zero]; simp_rw [pow_succ']
      rw [← Finset.mul_sum]; ring
    linarith

/-- **Finite-horizon discrete Grönwall rollout perturbation** (global `X = Set.univ` special
case): if `Φ (·, uHor j)` is globally `L`-Lipschitz in state and `Φ_hat` incurs one-step error at
most `ε` along its rollout, then at step `j` the state discrepancy is bounded by
`ε * ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i`. -/
theorem norm_horizonRollout_sub_le {Φ_hat Φ : E → U → E} {x_ρ : E} {H : ℕ} {uHor : Fin H → U}
    {L : ℝ≥0} {ε : ℝ} (hLip : ∀ j : Fin H, LipschitzWith L (fun x ↦ Φ x (uHor j)))
    (herr : ∀ j : Fin H, ‖Φ_hat (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
      Φ (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j)‖ ≤ ε) (j : Fin (H + 1)) :
    ‖horizonRollout Φ_hat x_ρ uHor j - horizonRollout Φ x_ρ uHor j‖ ≤
      ε * ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i :=
  norm_horizonRollout_sub_le_on (X := Set.univ)
    (fun j ↦ (hLip j).lipschitzOnWith) (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) herr j

/-- **Bounded-domain surrogate-vs-nominal NMPC objective perturbation bound**: if `Φ (·, uHor j)`
is `L`-Lipschitz on `X` in state, `ℓ (xRef (ρ + j), ·, uHor j)` is `C_ℓ`-Lipschitz on `X` in
state, both rollouts remain in `X`, and `Φ_hat` has one-step prediction error at most `ε` along its
rollout, then the moving-horizon cost discrepancy is at most
`(C_ℓ : ℝ) * ε * ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i`. -/
theorem abs_mpcHorizonCost_sub_le_on {ℓ : E → E → U → ℝ} {Φ_hat Φ : E → U → E} {X : Set E}
    {xRef : ℕ → E} {ρ H : ℕ} {x_ρ : E} {uHor : Fin H → U} {L C_ℓ : ℝ≥0} {ε : ℝ}
    (hLip : ∀ j : Fin H, LipschitzOnWith L (fun x ↦ Φ x (uHor j)) X)
    (hCℓ : ∀ j : Fin H, LipschitzOnWith C_ℓ (fun x ↦ ℓ (xRef (ρ + j.1)) x (uHor j)) X)
    (hxHat : ∀ j : Fin H, horizonRollout Φ_hat x_ρ uHor j.castSucc ∈ X)
    (hxNom : ∀ j : Fin H, horizonRollout Φ x_ρ uHor j.castSucc ∈ X)
    (herr : ∀ j : Fin H, ‖Φ_hat (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
      Φ (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j)‖ ≤ ε) :
    |mpcHorizonCost ℓ Φ_hat xRef ρ H x_ρ uHor - mpcHorizonCost ℓ Φ xRef ρ H x_ρ uHor| ≤
      (C_ℓ : ℝ) * ε * ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i := by
  rw [mpcHorizonCost_def, mpcHorizonCost_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : Fin H,
      |ℓ (xRef (ρ + j.1)) (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
          ℓ (xRef (ρ + j.1)) (horizonRollout Φ x_ρ uHor j.castSucc) (uHor j)| ≤
        (C_ℓ : ℝ) * (ε * ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i) := fun j ↦ by
    have hstage : |ℓ (xRef (ρ + j.1)) (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
        ℓ (xRef (ρ + j.1)) (horizonRollout Φ x_ρ uHor j.castSucc) (uHor j)| ≤
        (C_ℓ : ℝ) * ‖horizonRollout Φ_hat x_ρ uHor j.castSucc -
          horizonRollout Φ x_ρ uHor j.castSucc‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using (hCℓ j).dist_le_mul _ (hxHat j) _ (hxNom j)
    have hroll : ‖horizonRollout Φ_hat x_ρ uHor j.castSucc -
        horizonRollout Φ x_ρ uHor j.castSucc‖ ≤ ε * ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i := by
      simpa [Fin.val_castSucc] using
        norm_horizonRollout_sub_le_on hLip hxHat hxNom herr j.castSucc
    exact hstage.trans (mul_le_mul_of_nonneg_left hroll C_ℓ.coe_nonneg)
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]

/-- Global `X = Set.univ` special case of `abs_mpcHorizonCost_sub_le_on`. -/
theorem abs_mpcHorizonCost_sub_le {ℓ : E → E → U → ℝ} {Φ_hat Φ : E → U → E} {xRef : ℕ → E}
    {ρ H : ℕ} {x_ρ : E} {uHor : Fin H → U} {L C_ℓ : ℝ≥0} {ε : ℝ}
    (hLip : ∀ j : Fin H, LipschitzWith L (fun x ↦ Φ x (uHor j)))
    (hCℓ : ∀ j : Fin H, LipschitzWith C_ℓ (fun x ↦ ℓ (xRef (ρ + j.1)) x (uHor j)))
    (herr : ∀ j : Fin H, ‖Φ_hat (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
      Φ (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j)‖ ≤ ε) :
    |mpcHorizonCost ℓ Φ_hat xRef ρ H x_ρ uHor - mpcHorizonCost ℓ Φ xRef ρ H x_ρ uHor| ≤
      (C_ℓ : ℝ) * ε * ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i :=
  abs_mpcHorizonCost_sub_le_on (X := Set.univ)
    (fun j ↦ (hLip j).lipschitzOnWith) (fun j ↦ (hCℓ j).lipschitzOnWith)
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) herr

/-- **Bounded-domain NMPC surrogate-minimization suboptimality guarantee**: if `uHatOpt ∈ F`
minimizes `mpcHorizonCost ℓ Φ_hat xRef ρ H x_ρ` over `F`, `uStar ∈ F`, both rollouts stay in `X`,
and `Φ`, `ℓ` are `LipschitzOnWith` on `X`, then the nominal cost excess is at most
`2 * (C_ℓ : ℝ) * ε * ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i`. -/
theorem mpcHorizonCost_nominal_of_surrogate_isMinOn_le_on {ℓ : E → E → U → ℝ}
    {Φ_hat Φ : E → U → E} {X : Set E} {xRef : ℕ → E} {ρ H : ℕ} {x_ρ : E} {F : Set (Fin H → U)}
    {uHatOpt uStar : Fin H → U} {L C_ℓ : ℝ≥0} {ε : ℝ} (huHat : uHatOpt ∈ F)
    (hMin : IsMinOn (mpcHorizonCost ℓ Φ_hat xRef ρ H x_ρ) F uHatOpt) (huStar : uStar ∈ F)
    (hLip : ∀ uHor ∈ F, ∀ j : Fin H, LipschitzOnWith L (fun x ↦ Φ x (uHor j)) X)
    (hCℓ : ∀ uHor ∈ F, ∀ j : Fin H,
      LipschitzOnWith C_ℓ (fun x ↦ ℓ (xRef (ρ + j.1)) x (uHor j)) X)
    (hxHat : ∀ uHor ∈ F, ∀ j : Fin H, horizonRollout Φ_hat x_ρ uHor j.castSucc ∈ X)
    (hxNom : ∀ uHor ∈ F, ∀ j : Fin H, horizonRollout Φ x_ρ uHor j.castSucc ∈ X)
    (herr : ∀ uHor ∈ F, ∀ j : Fin H, ‖Φ_hat (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
      Φ (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j)‖ ≤ ε) :
    mpcHorizonCost ℓ Φ xRef ρ H x_ρ uHatOpt ≤ mpcHorizonCost ℓ Φ xRef ρ H x_ρ uStar +
      2 * (C_ℓ : ℝ) * ε * ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i := by
  have h1 := abs_sub_le_iff.mp (abs_mpcHorizonCost_sub_le_on (hLip uHatOpt huHat)
    (hCℓ uHatOpt huHat) (hxHat uHatOpt huHat) (hxNom uHatOpt huHat) (herr uHatOpt huHat))
  have h2 := abs_sub_le_iff.mp (abs_mpcHorizonCost_sub_le_on (hLip uStar huStar)
    (hCℓ uStar huStar) (hxHat uStar huStar) (hxNom uStar huStar) (herr uStar huStar))
  have hmin : mpcHorizonCost ℓ Φ_hat xRef ρ H x_ρ uHatOpt ≤
      mpcHorizonCost ℓ Φ_hat xRef ρ H x_ρ uStar := hMin huStar
  linarith [h1.2, h2.1]

/-- Global `X = Set.univ` special case of `mpcHorizonCost_nominal_of_surrogate_isMinOn_le_on`. -/
theorem mpcHorizonCost_nominal_of_surrogate_isMinOn_le {ℓ : E → E → U → ℝ} {Φ_hat Φ : E → U → E}
    {xRef : ℕ → E} {ρ H : ℕ} {x_ρ : E} {F : Set (Fin H → U)} {uHatOpt uStar : Fin H → U}
    {L C_ℓ : ℝ≥0} {ε : ℝ} (huHat : uHatOpt ∈ F)
    (hMin : IsMinOn (mpcHorizonCost ℓ Φ_hat xRef ρ H x_ρ) F uHatOpt) (huStar : uStar ∈ F)
    (hLip : ∀ uHor ∈ F, ∀ j : Fin H, LipschitzWith L (fun x ↦ Φ x (uHor j)))
    (hCℓ : ∀ uHor ∈ F, ∀ j : Fin H, LipschitzWith C_ℓ (fun x ↦ ℓ (xRef (ρ + j.1)) x (uHor j)))
    (herr : ∀ uHor ∈ F, ∀ j : Fin H, ‖Φ_hat (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
      Φ (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j)‖ ≤ ε) :
    mpcHorizonCost ℓ Φ xRef ρ H x_ρ uHatOpt ≤ mpcHorizonCost ℓ Φ xRef ρ H x_ρ uStar +
      2 * (C_ℓ : ℝ) * ε * ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i :=
  mpcHorizonCost_nominal_of_surrogate_isMinOn_le_on (X := Set.univ) huHat hMin huStar
    (fun u hu j ↦ (hLip u hu j).lipschitzOnWith) (fun u hu j ↦ (hCℓ u hu j).lipschitzOnWith)
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _) herr

end AbstractPerturbation

/-- **Bounded-domain PINN residual to ZOH NMPC objective perturbation**: for `0 ≤ τ`, `K`-Lipschitz
`f`, and `C_ℓ`-Lipschitz `ℓ` on `X` containing both rollouts, bounds the PINN-vs-ZOH NMPC objective
discrepancy in terms of initial mismatch `δ₀` and physics residual `ε_phys` on `[0, τ]`. -/
theorem abs_mpcHorizonCost_pinnStep_sub_zohStep_le_on {n m ρ H : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (c₀ : NeuralNetwork.ANNChain (1 + n + m) n)
    {ω : EuclideanSpace ℝ (Fin c₀.paramCount)} {xRef : ℕ → EuclideanSpace ℝ (Fin n)}
    {x_ρ : EuclideanSpace ℝ (Fin n)} {uHor : Fin H → EuclideanSpace ℝ (Fin m)}
    {K C_ℓ : ℝ≥0} {τ δ₀ ε_phys : ℝ} (hτ : 0 ≤ τ)
    (hf : ∀ u, LipschitzWith K (fun x ↦ f x u))
    (hCℓ : ∀ j : Fin H, LipschitzOnWith C_ℓ (fun x ↦ ℓ (xRef (ρ + j.1)) x (uHor j)) X)
    (hxHat : ∀ j : Fin H, horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc ∈ X)
    (hxNom : ∀ j : Fin H, horizonRollout (zohStep f τ) x_ρ uHor j.castSucc ∈ X)
    (hinit : ∀ j : Fin H,
      ‖tanhPinnFlow c₀ 0 (horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc) (uHor j) ω -
        horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc‖ ≤ δ₀)
    (hres : ∀ j : Fin H, ∀ s ∈ Set.Icc 0 τ,
      ‖pinnResidual f (tanhPinnFlow c₀) s
        (horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc) (uHor j) ω‖ ≤ ε_phys) :
    |mpcHorizonCost ℓ (pinnStep c₀ τ ω) xRef ρ H x_ρ uHor -
        mpcHorizonCost ℓ (zohStep f τ) xRef ρ H x_ρ uHor| ≤
      (C_ℓ : ℝ) * (δ₀ * Real.exp ((K : ℝ) * τ) + ε_phys * gronwallEnvelope (K : ℝ) τ) *
        ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (Real.exp ((K : ℝ) * τ)) ^ i := by
  let L : ℝ≥0 := (Real.exp ((K : ℝ) * |τ|)).toNNReal
  have hL_coe : (L : ℝ) = Real.exp ((K : ℝ) * τ) := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, abs_of_nonneg hτ]
  have hLocLip : ∀ R ≥ 0, ∃ M : ℝ≥0, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      LipschitzOnWith M (fun x ↦ f x v) (Metric.closedBall 0 R) :=
    fun _ _ ↦ ⟨K, fun v _ ↦ (hf v).lipschitzOnWith⟩
  have hLip_zoh : ∀ j : Fin H,
      LipschitzOnWith L (fun x ↦ zohStep f τ x (uHor j)) X := fun j ↦ by
    rw [funext (zohStep_eq_flowOfLipschitz hτ hLocLip (hf (uHor j)))]
    exact (TauCeti.lipschitzWith_flowOfLipschitz (hf (uHor j)) τ).lipschitzOnWith
  have herr : ∀ j : Fin H,
      ‖pinnStep c₀ τ ω (horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc) (uHor j) -
        zohStep f τ (horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc) (uHor j)‖ ≤
        δ₀ * Real.exp ((K : ℝ) * τ) + ε_phys * gronwallEnvelope (K : ℝ) τ := fun j ↦ by
    rw [pinnStep_def, zohStep_eq_flowOfLipschitz hτ hLocLip (hf (uHor j))]
    exact norm_tanhPinnFlow_sub_flowOfLipschitz_le c₀ (hf (uHor j)) (hinit j) (hres j)
      τ ⟨hτ, le_rfl⟩
  simpa only [hL_coe] using abs_mpcHorizonCost_sub_le_on hLip_zoh hCℓ hxHat hxNom herr

/-- Global `X = Set.univ` special case of `abs_mpcHorizonCost_pinnStep_sub_zohStep_le_on`. -/
theorem abs_mpcHorizonCost_pinnStep_sub_zohStep_le {n m ρ H : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (c₀ : NeuralNetwork.ANNChain (1 + n + m) n) {ω : EuclideanSpace ℝ (Fin c₀.paramCount)}
    {xRef : ℕ → EuclideanSpace ℝ (Fin n)} {x_ρ : EuclideanSpace ℝ (Fin n)}
    {uHor : Fin H → EuclideanSpace ℝ (Fin m)} {K C_ℓ : ℝ≥0} {τ δ₀ ε_phys : ℝ}
    (hτ : 0 ≤ τ) (hf : ∀ u, LipschitzWith K (fun x ↦ f x u))
    (hCℓ : ∀ j : Fin H, LipschitzWith C_ℓ (fun x ↦ ℓ (xRef (ρ + j.1)) x (uHor j)))
    (hinit : ∀ j : Fin H,
      ‖tanhPinnFlow c₀ 0 (horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc) (uHor j) ω -
        horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc‖ ≤ δ₀)
    (hres : ∀ j : Fin H, ∀ s ∈ Set.Icc 0 τ,
      ‖pinnResidual f (tanhPinnFlow c₀) s
        (horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc) (uHor j) ω‖ ≤ ε_phys) :
    |mpcHorizonCost ℓ (pinnStep c₀ τ ω) xRef ρ H x_ρ uHor -
        mpcHorizonCost ℓ (zohStep f τ) xRef ρ H x_ρ uHor| ≤
      (C_ℓ : ℝ) * (δ₀ * Real.exp ((K : ℝ) * τ) + ε_phys * gronwallEnvelope (K : ℝ) τ) *
        ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (Real.exp ((K : ℝ) * τ)) ^ i :=
  abs_mpcHorizonCost_pinnStep_sub_zohStep_le_on (X := Set.univ) c₀ hτ hf
    (fun j ↦ (hCℓ j).lipschitzOnWith) (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
    hinit hres

section QuadraticPerturbation

private lemma lipschitzOnWith_quadraticStageCost_of_ref_bound {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) {xRef : EuclideanSpace ℝ (Fin n)}
    (u : EuclideanSpace ℝ (Fin m)) {Rx Mref : ℝ} (hRx : 0 ≤ Rx) (hRef : ‖xRef‖ ≤ Mref) :
    LipschitzOnWith ⟨2 * (Mref + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|),
        by have := (norm_nonneg xRef).trans hRef; positivity⟩
      (fun x ↦ quadraticStageCost Q R xRef x u) (Metric.closedBall 0 Rx) := by
  have hQ_pos : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |Q i j| := by positivity
  refine (lipschitzOnWith_quadraticStageCost_closedBall hQ hR xRef u hRx).weaken
    (Subtype.coe_le_coe.mp ?_)
  change 2 * (‖xRef‖ + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|) ≤
    2 * (Mref + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|)
  gcongr

/-- **Quadratic stage-cost surrogate-vs-nominal NMPC perturbation bound**: applies directly to the
paper's quadratic stage cost (5) (`quadraticStageCost Q R`) on any closed ball
`Metric.closedBall 0 Rx` containing both rollouts. -/
theorem abs_mpcHorizonCost_quadratic_sub_le_on {n m ρ H : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Φ_hat Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {xRef : ℕ → EuclideanSpace ℝ (Fin n)} {x_ρ : EuclideanSpace ℝ (Fin n)}
    {uHor : Fin H → EuclideanSpace ℝ (Fin m)} {L : ℝ≥0} {Rx Mref ε : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hRx : 0 ≤ Rx)
    (hRef : ∀ j : Fin H, ‖xRef (ρ + j.1)‖ ≤ Mref)
    (hLip : ∀ j : Fin H, LipschitzOnWith L (fun x ↦ Φ x (uHor j)) (Metric.closedBall 0 Rx))
    (hxHat : ∀ j : Fin H, horizonRollout Φ_hat x_ρ uHor j.castSucc ∈ Metric.closedBall 0 Rx)
    (hxNom : ∀ j : Fin H, horizonRollout Φ x_ρ uHor j.castSucc ∈ Metric.closedBall 0 Rx)
    (herr : ∀ j : Fin H, ‖Φ_hat (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
      Φ (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j)‖ ≤ ε) :
    |mpcHorizonCost (quadraticStageCost Q R) Φ_hat xRef ρ H x_ρ uHor -
        mpcHorizonCost (quadraticStageCost Q R) Φ xRef ρ H x_ρ uHor| ≤
      (2 * (Mref + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|)) * ε *
        ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i := by
  by_cases hH : H = 0
  · subst hH; simp
  · have hpos : 0 ≤ 2 * (Mref + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|) := by
      have := (norm_nonneg _).trans (hRef ⟨0, Nat.pos_of_ne_zero hH⟩); positivity
    have h := abs_mpcHorizonCost_sub_le_on (C_ℓ := ⟨_, hpos⟩) hLip
      (fun j ↦ lipschitzOnWith_quadraticStageCost_of_ref_bound hQ hR (uHor j) hRx (hRef j))
      hxHat hxNom herr
    exact h

/-- **Quadratic stage-cost NMPC surrogate-minimization suboptimality guarantee**: applies directly
to `quadraticStageCost Q R` when all feasible surrogate and nominal rollouts remain inside
`Metric.closedBall 0 Rx`. -/
theorem mpcHorizonCost_nominal_quadratic_of_surrogate_isMinOn_le_on {n m ρ H : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Φ_hat Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {xRef : ℕ → EuclideanSpace ℝ (Fin n)} {x_ρ : EuclideanSpace ℝ (Fin n)}
    {F : Set (Fin H → EuclideanSpace ℝ (Fin m))}
    {uHatOpt uStar : Fin H → EuclideanSpace ℝ (Fin m)} {L : ℝ≥0} {Rx Mref ε : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hRx : 0 ≤ Rx)
    (hRef : ∀ j : Fin H, ‖xRef (ρ + j.1)‖ ≤ Mref) (huHat : uHatOpt ∈ F)
    (hMin : IsMinOn (mpcHorizonCost (quadraticStageCost Q R) Φ_hat xRef ρ H x_ρ) F uHatOpt)
    (huStar : uStar ∈ F)
    (hLip : ∀ uHor ∈ F, ∀ j : Fin H,
      LipschitzOnWith L (fun x ↦ Φ x (uHor j)) (Metric.closedBall 0 Rx))
    (hxHat : ∀ uHor ∈ F, ∀ j : Fin H,
      horizonRollout Φ_hat x_ρ uHor j.castSucc ∈ Metric.closedBall 0 Rx)
    (hxNom : ∀ uHor ∈ F, ∀ j : Fin H,
      horizonRollout Φ x_ρ uHor j.castSucc ∈ Metric.closedBall 0 Rx)
    (herr : ∀ uHor ∈ F, ∀ j : Fin H, ‖Φ_hat (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j) -
      Φ (horizonRollout Φ_hat x_ρ uHor j.castSucc) (uHor j)‖ ≤ ε) :
    mpcHorizonCost (quadraticStageCost Q R) Φ xRef ρ H x_ρ uHatOpt ≤
      mpcHorizonCost (quadraticStageCost Q R) Φ xRef ρ H x_ρ uStar +
        2 * (2 * (Mref + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|)) * ε *
          ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (L : ℝ) ^ i := by
  by_cases hH : H = 0
  · subst hH; simp
  · have hpos : 0 ≤ 2 * (Mref + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|) := by
      have := (norm_nonneg _).trans (hRef ⟨0, Nat.pos_of_ne_zero hH⟩); positivity
    have h := mpcHorizonCost_nominal_of_surrogate_isMinOn_le_on (C_ℓ := ⟨_, hpos⟩)
      huHat hMin huStar hLip
      (fun uHor _ j ↦ lipschitzOnWith_quadraticStageCost_of_ref_bound hQ hR (uHor j) hRx (hRef j))
      hxHat hxNom herr
    exact h

/-- **End-to-end PINN residual to ZOH NMPC objective perturbation for quadratic stage cost (5)**:
bounds the objective discrepancy for `quadraticStageCost Q R` whenever both the PINN and ZOH
rollouts remain in `Metric.closedBall 0 Rx`. -/
theorem abs_mpcHorizonCost_quadratic_pinnStep_sub_zohStep_le_on {n m ρ H : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (c₀ : NeuralNetwork.ANNChain (1 + n + m) n) {ω : EuclideanSpace ℝ (Fin c₀.paramCount)}
    {xRef : ℕ → EuclideanSpace ℝ (Fin n)} {x_ρ : EuclideanSpace ℝ (Fin n)}
    {uHor : Fin H → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0} {Rx Mref τ δ₀ ε_phys : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hRx : 0 ≤ Rx)
    (hRef : ∀ j : Fin H, ‖xRef (ρ + j.1)‖ ≤ Mref) (hτ : 0 ≤ τ)
    (hf : ∀ u, LipschitzWith K (fun x ↦ f x u))
    (hxHat : ∀ j : Fin H,
      horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc ∈ Metric.closedBall 0 Rx)
    (hxNom : ∀ j : Fin H,
      horizonRollout (zohStep f τ) x_ρ uHor j.castSucc ∈ Metric.closedBall 0 Rx)
    (hinit : ∀ j : Fin H,
      ‖tanhPinnFlow c₀ 0 (horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc) (uHor j) ω -
        horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc‖ ≤ δ₀)
    (hres : ∀ j : Fin H, ∀ s ∈ Set.Icc 0 τ,
      ‖pinnResidual f (tanhPinnFlow c₀) s
        (horizonRollout (pinnStep c₀ τ ω) x_ρ uHor j.castSucc) (uHor j) ω‖ ≤ ε_phys) :
    |mpcHorizonCost (quadraticStageCost Q R) (pinnStep c₀ τ ω) xRef ρ H x_ρ uHor -
        mpcHorizonCost (quadraticStageCost Q R) (zohStep f τ) xRef ρ H x_ρ uHor| ≤
      (2 * (Mref + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|)) *
        (δ₀ * Real.exp ((K : ℝ) * τ) + ε_phys * gronwallEnvelope (K : ℝ) τ) *
        ∑ j : Fin H, ∑ i ∈ Finset.range j.1, (Real.exp ((K : ℝ) * τ)) ^ i := by
  by_cases hH : H = 0
  · subst hH; simp
  · have hpos : 0 ≤ 2 * (Mref + Rx) * (∑ i : Fin n, ∑ j : Fin n, |Q i j|) := by
      have := (norm_nonneg _).trans (hRef ⟨0, Nat.pos_of_ne_zero hH⟩); positivity
    have h := abs_mpcHorizonCost_pinnStep_sub_zohStep_le_on (X := Metric.closedBall 0 Rx)
      (C_ℓ := ⟨_, hpos⟩) c₀ hτ hf
      (fun j ↦ lipschitzOnWith_quadraticStageCost_of_ref_bound hQ hR (uHor j) hRx (hRef j))
      hxHat hxNom hinit hres
    exact h

end QuadraticPerturbation

end SurrogatePerturbation

/-! ### Section 5: Joint Intended-Domain Non-Vacuity for PowerCube Manipulator PINN-NMPC -/

section NonVacuity

/-- Non-trivial nonlinear centrifugal/Coriolis coupling in `powerCubeManipulator`: at joint
configuration `q = [0, π/2]ᵀ` and joint velocity `dq = [1, 0]ᵀ`, `coriolisForces q dq ≠ 0`. -/
theorem exists_powerCubeManipulator_coriolisForces_ne_zero :
    ∃ q dq : EuclideanSpace ℝ (Fin 2), powerCubeManipulator.coriolisForces q dq ≠ 0 := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.pi / 2]
  let dq : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨q, dq, fun h0 ↦ ?_⟩
  have h1 : (powerCubeManipulator.coriolisForces q dq).ofLp 1 =
      Real.sin (Real.pi / 2) * (1 : ℝ) ^ 2 := rfl
  have hzero := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
  rw [h1, Real.sin_pi_div_two] at hzero; norm_num at hzero

/-- **Joint intended-domain non-vacuity theorem for the PowerCube serial robot PINN-NMPC setup**:
verifies nonsingularity, uniform positive definiteness (`det M(q) ≥ 1`), and non-vanishing Coriolis
coupling of `powerCubeManipulator`; `20,000`-point Latin Hypercube collocation stratification inside
`section4SamplingBox` (`section4EvalBox ⊂ section4SamplingBox`); exact 4-layer, `9,092`-parameter
architecture of `section4PinnTemplate`; and nonemptiness of `mpcFeasibleControls`, constrained
optimal sequence existence, `C^∞` differentiability of `mpcHorizonCost`, and exact equilibrium
agreement with `zohStep powerCubeManipulator.vectorField mpcSamplingPeriod`. -/
theorem section4_powerCube_pinn_mpc_nonvacuity (xRef : ℕ → EuclideanSpace ℝ (Fin 4)) (ρ : ℕ) :
    (powerCubeManipulator.IsNonsingular ∧
      (∀ q, (powerCubeManipulator.massMatrix q).PosDef ∧
        1 ≤ (powerCubeManipulator.massMatrix q).det) ∧
      ∃ q dq, powerCubeManipulator.coriolisForces q dq ≠ 0) ∧
    (section4NumPhys = 20000 ∧
      IsLatinHypercubeSample section4SamplingLo section4SamplingHi section4CollocationSample ∧
      (∀ i, section4CollocationSample i ∈ section4SamplingBox) ∧
      section4EvalBox ⊂ section4SamplingBox) ∧
    (section4PinnTemplate.length = 4 ∧ section4PinnTemplate.paramCount = 9092) ∧
    (section4HorizonWidth = 5 ∧ mpcSamplingPeriod = 1 / 5 ∧
      pinnStep (n := 4) (m := 2) section4PinnTemplate mpcSamplingPeriod 0 0 0 =
        zohStep powerCubeManipulator.vectorField mpcSamplingPeriod 0 0 ∧
      (mpcFeasibleControls (pinnStep (n := 4) (m := 2) section4PinnTemplate mpcSamplingPeriod 0)
        section4StateBox section4ControlBox section4HorizonWidth 0).Nonempty ∧
      (∃ uOpt, IsOptimalMpcSequence (quadraticStageCost section4Q section4R)
        (pinnStep (n := 4) (m := 2) section4PinnTemplate mpcSamplingPeriod 0)
        section4StateBox section4ControlBox xRef ρ section4HorizonWidth 0 uOpt) ∧
      Differentiable ℝ (mpcHorizonCost (quadraticStageCost section4Q section4R)
        (pinnStep (n := 4) (m := 2) section4PinnTemplate mpcSamplingPeriod 0)
        xRef ρ section4HorizonWidth 0)) := by
  let Φ₀ := pinnStep (n := 4) (m := 2) section4PinnTemplate mpcSamplingPeriod 0
  have hFeas : (mpcFeasibleControls Φ₀ section4StateBox section4ControlBox
      section4HorizonWidth 0).Nonempty :=
    ⟨fun _ ↦ 0, const_mem_mpcFeasibleControls_of_fixed zero_mem_section4StateBox
      zero_mem_section4ControlBox
      (pinnStep_zero_weights (n := 4) (m := 2) section4PinnTemplate mpcSamplingPeriod 0 0)
      section4HorizonWidth⟩
  have hEqStep : Φ₀ 0 0 = zohStep powerCubeManipulator.vectorField mpcSamplingPeriod 0 0 := by
    dsimp only [Φ₀]; rw [pinnStep_def, zohStep_def]
    exact tanhPinnFlow_section4_zero_eq_elapsedFlow_powerCubeManipulator mpcSamplingPeriod
      mpcSamplingPeriod ⟨mpcSamplingPeriod_pos.le, le_rfl⟩
  refine ⟨⟨isNonsingular_powerCubeManipulator,
      fun q ↦ ⟨posDef_powerCubeManipulator_massMatrix q,
        one_le_det_powerCubeManipulator_massMatrix q⟩,
      exists_powerCubeManipulator_coriolisForces_ne_zero⟩,
    ⟨rfl, isLatinHypercubeSample_section4CollocationSample,
      mem_section4SamplingBox_collocationSample, section4EvalBox_ssubset_section4SamplingBox⟩,
    ⟨length_section4PinnTemplate, paramCount_section4PinnTemplate⟩,
    ⟨rfl, mpcSamplingPeriod_def, hEqStep, hFeas,
      exists_isOptimalMpcSequence (continuous_quadraticStageCost section4Q section4R)
        (contDiff_pinnStep (n := 4) (m := 2) section4PinnTemplate mpcSamplingPeriod 0).continuous
        isCompact_section4ControlBox isClosed_section4StateBox xRef ρ section4HorizonWidth hFeas,
      (contDiff_pinnQuadraticMpcHorizonCost posSemidef_section4Q posSemidef_section4R
        (n := 4) (m := 2) section4PinnTemplate mpcSamplingPeriod 0
        xRef ρ section4HorizonWidth 0).differentiable (by simp)⟩⟩

end NonVacuity

end Papers.arxiv_2109_10793
