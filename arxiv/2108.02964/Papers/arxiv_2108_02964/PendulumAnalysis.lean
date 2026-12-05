module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Domenici, Cinzia Bernardeschi, "A
   Logic Theory Pattern for Linearized Control Systems", arXiv:2108.02964 (v1),
   https://arxiv.org/abs/2108.02964, DOI: https://doi.org/10.4204/EPTCS.338.7. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02964.Linearization
public import Papers.arxiv_2108_02964.PendulumConsistency
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rigid Pendulum Linearization, Parameter Analysis, and Stability (`arXiv:2108.02964v1`)

Linearization spectra at both equilibria `P₁ = (0, 0)` and `P₂ = (π, 0)`, parameter regime analysis
(`lem4`) with physical counterexamples and sharp repaired equivalences, linearized system
`x' = JP1 x` equivalence, overdamped closed-form non-oscillation and barrier vs. underdamped Sturm
oscillation dichotomy, nonlinear local asymptotic stability of `P₁`, nonlinear Lyapunov saddle
instability of `P₂`, and concrete Earth pendulum non-vacuity witnesses from Domenici and
Bernardeschi, *A Logic Theory Pattern for Linearized Control Systems* (`arXiv:2108.02964v1`,
EPTCS 338, 2021, Sections 4.3–4.4 and 5).

## Main declarations

* **Linearization spectra at `P₁` and `P₂`**: `jacobianMatrix_pendulumField_eqPoint1`, `trJP1_eq`,
  `trJP1_neg`, `detJP1_eq`, `detJP1_pos`, `discrJP1_eq`, `discrJP1_eq_dampedDiscriminant`,
  `charpolJP1_lam1JP1`, `charpolJP1_lam2JP1`, `lam1JP1_re_neg`, `lam2JP1_re_neg`,
  `jacobianMatrix_pendulumField_eqPoint2`, `trJP2_eq`, `trJP2_neg`, `detJP2_eq`, `detJP2_neg`,
  `discrJP2_eq`, `discrJP2_pos`, `charpolJP2_lam1JP2`, `charpolJP2_lam2JP2`,
  `lam1JP2_im_zero_and_re_neg`, `lam2JP2_im_zero_and_re_pos`.
* **Parameter analysis (`lem4`, Erratum 2)**: `lem4_forward_counterexample`,
  `lem4_backward_counterexample`, `lem4_corrected_iff`, `lem4_corrected_normalized_iff`,
  `lem4_corrected_sqrt_iff`, `lem4_unit_naturalFreq_iff`, `lem4_quad_naturalFreq_iff`.
* **Linearized system and oscillation dichotomy**: `hasDerivAt_linearizedPendulumP1_iff`,
  `overdamped_linearized_pendulum_closed_form`, `overdamped_linearized_pendulum_at_most_one_zero`,
  `criticallyDamped_linearized_pendulum_closed_form`,
  `nonoscillating_linearized_pendulum_at_most_one_zero`,
  `overdamped_linearized_pendulum_pos_barrier`, `underdamped_linearized_pendulum_exists_zero`.
* **Nonlinear stability, saddle instability, and benchmark non-vacuity**:
  `isLocallyAsymptoticallyStable_pendulumField_eqPoint1`,
  `isLyapunovStable_pendulumField_eqPoint1`,
  `not_isLyapunovStable_pendulumField_eqPoint2`,
  `not_isLocallyAsymptoticallyStable_pendulumField_eqPoint2`,
  `earthUnderdampedPendulum_nonvacuity`, `earthOverdampedPendulum_nonvacuity`.

## Source correspondence

- `f-ide2021pp.tex`:
  - Section 4 (``, lines 173–188): linearized system `x' = J x`.
  - Section 4.3 (``, lines 353–392): `JP1`, `trJP1`, `detJP1`, `charpolJP1`,
    `discrJP1`, `lam1`, `lam2`.
  - Section 4.4 (``, lines 397–412): `lem4` non-oscillation parameter criterion at `P₁`
    and instability of `P₂`.
  - Section 5 (``, lines 456–478): linearization and stability analysis at every
    equilibrium point.

## Formalization Notes

See `README.md#formalization-notes` (Item 2) for the counterexamples
`lem4_forward_counterexample` and `lem4_backward_counterexample` and the repaired equivalences
`lem4_corrected_iff`..`lem4_quad_naturalFreq_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_02964

open Filter Matrix Metric Set Topology

/-! ### 1. Linearization Spectra at `P₁ = (0, 0)` and `P₂ = (π, 0)` -/

/-- The canonical Jacobian matrix of `pendulumField sys` at `P₁ = (0, 0)` equals `jacobianP1 sys`
(Section 4.3, ``, lines 358–362). -/
theorem jacobianMatrix_pendulumField_eqPoint1 (sys : RigidPendulum) :
    jacobianMatrix (pendulumField sys) eqPoint1 = jacobianP1 sys := by
  rw [jacobianMatrix_pendulumField, jacobianP1_def]

/-- Trace `trJP1 sys = -(b / I)` of the Jacobian at `P₁` (Section 4.3, ``, line 364). -/
@[simp, grind =]
theorem trJP1_eq (sys : RigidPendulum) : trJP1 sys = -(sys.b / sys.rotInertia) := by
  rw [trJP1_def, trace_fin2_eq, jacobianP1_zero_zero, jacobianP1_one_one, zero_add]

/-- The trace `trJP1 sys` is strictly negative for all physical pendulum parameters (Section 4.4,
``, lines 397–412). -/
theorem trJP1_neg (sys : RigidPendulum) : trJP1 sys < 0 := by
  rw [trJP1_eq]
  exact neg_lt_zero.mpr (div_pos sys.hb sys.rotInertia_pos)

/-- Determinant `detJP1 sys = g / R` of the Jacobian at `P₁` (Section 4.3, ``,
line 366). -/
@[simp, grind =]
theorem detJP1_eq (sys : RigidPendulum) : detJP1 sys = sys.g / sys.R := by
  rw [detJP1_def, det_fin2_eq, jacobianP1_zero_zero, jacobianP1_zero_one, jacobianP1_one_zero,
    jacobianP1_one_one]
  ring

/-- The determinant `detJP1 sys` is strictly positive for all physical pendulum parameters. -/
theorem detJP1_pos (sys : RigidPendulum) : 0 < detJP1 sys := by
  rw [detJP1_eq]
  exact div_pos sys.hg sys.hR

/-- Explicit formula `discrJP1 sys = (b / I) ^ 2 - 4 * (g / R)` for the characteristic discriminant
at `P₁` (Section 4.3, ``, line 377). -/
@[simp, grind =]
theorem discrJP1_eq (sys : RigidPendulum) :
    discrJP1 sys = (sys.b / sys.rotInertia) ^ 2 - 4 * (sys.g / sys.R) := by
  rw [discrJP1_def, charDiscr_def, ← trJP1_def, ← detJP1_def, trJP1_eq, detJP1_eq, neg_sq]

/-- `discrJP1 sys` coincides with `ODE.dampedDiscriminant sys.dampingRatio sys.naturalFreqSq`. -/
theorem discrJP1_eq_dampedDiscriminant (sys : RigidPendulum) :
    discrJP1 sys = ODE.dampedDiscriminant sys.dampingRatio sys.naturalFreqSq := by
  rw [discrJP1_eq, ODE.dampedDiscriminant_apply, RigidPendulum.dampingRatio_def,
    RigidPendulum.naturalFreqSq_def]

/-- The first eigenvalue `lam1JP1 sys` is a root of `charpolJP1 sys` (Section 4.3, ``,
lines 374–383). -/
@[simp, grind =]
theorem charpolJP1_lam1JP1 (sys : RigidPendulum) : charpolJP1 sys (lam1JP1 sys) = 0 := by
  rw [charpolJP1_def, lam1JP1_def]
  exact charPolyEval_eigenval1 (jacobianP1 sys)

/-- The second eigenvalue `lam2JP1 sys` is a root of `charpolJP1 sys` (Section 4.3, ``,
lines 374–387). -/
@[simp, grind =]
theorem charpolJP1_lam2JP1 (sys : RigidPendulum) : charpolJP1 sys (lam2JP1 sys) = 0 := by
  rw [charpolJP1_def, lam2JP1_def]
  exact charPolyEval_eigenval2 (jacobianP1 sys)

/-- The first eigenvalue `lam1JP1 sys` at `P₁ = (0, 0)` has strictly negative real part for all
physical pendulum parameters (Section 4.4, ``, lines 397–412). -/
theorem lam1JP1_re_neg (sys : RigidPendulum) : (lam1JP1 sys).re < 0 := by
  rw [lam1JP1_def]
  exact ((eigenvals_re_neg_iff_trace_neg_and_det_pos (jacobianP1 sys)).mpr
    ⟨by rw [← trJP1_def]; exact trJP1_neg sys, by rw [← detJP1_def]; exact detJP1_pos sys⟩).1

/-- The second eigenvalue `lam2JP1 sys` at `P₁ = (0, 0)` has strictly negative real part for all
physical pendulum parameters (Section 4.4, ``, lines 397–412). -/
theorem lam2JP1_re_neg (sys : RigidPendulum) : (lam2JP1 sys).re < 0 := by
  rw [lam2JP1_def]
  exact ((eigenvals_re_neg_iff_trace_neg_and_det_pos (jacobianP1 sys)).mpr
    ⟨by rw [← trJP1_def]; exact trJP1_neg sys, by rw [← detJP1_def]; exact detJP1_pos sys⟩).2

/-- The canonical Jacobian matrix of `pendulumField sys` at `P₂ = (π, 0)` equals `jacobianP2 sys`
(Section 4.4, ``, lines 411–412, and Section 5, ``, lines 456–465). -/
theorem jacobianMatrix_pendulumField_eqPoint2 (sys : RigidPendulum) :
    jacobianMatrix (pendulumField sys) eqPoint2 = jacobianP2 sys := by
  rw [jacobianMatrix_pendulumField, jacobianP2_def]

/-- Trace `trJP2 sys = -(b / I)` of the Jacobian at `P₂` (Section 5, ``,
lines 458–460). -/
@[simp, grind =]
theorem trJP2_eq (sys : RigidPendulum) : trJP2 sys = -(sys.b / sys.rotInertia) := by
  rw [trJP2_def, trace_fin2_eq, jacobianP2_zero_zero, jacobianP2_one_one, zero_add]

/-- The trace `trJP2 sys` is strictly negative for all physical pendulum parameters. -/
theorem trJP2_neg (sys : RigidPendulum) : trJP2 sys < 0 := by
  rw [trJP2_eq]
  exact neg_lt_zero.mpr (div_pos sys.hb sys.rotInertia_pos)

/-- Determinant `detJP2 sys = -(g / R)` of the Jacobian at `P₂` (Section 4.4, ``,
lines 411–412, and Section 5, ``, lines 458–460). -/
@[simp, grind =]
theorem detJP2_eq (sys : RigidPendulum) : detJP2 sys = -(sys.g / sys.R) := by
  rw [detJP2_def, det_fin2_eq, jacobianP2_zero_zero, jacobianP2_zero_one, jacobianP2_one_zero,
    jacobianP2_one_one]
  ring

/-- The determinant `detJP2 sys` is strictly negative for all physical pendulum parameters. -/
theorem detJP2_neg (sys : RigidPendulum) : detJP2 sys < 0 := by
  rw [detJP2_eq]
  exact neg_lt_zero.mpr (div_pos sys.hg sys.hR)

/-- Explicit formula `discrJP2 sys = (b / I) ^ 2 + 4 * (g / R)` for the characteristic discriminant
at `P₂` (Section 5, ``, lines 462–464). -/
@[simp, grind =]
theorem discrJP2_eq (sys : RigidPendulum) :
    discrJP2 sys = (sys.b / sys.rotInertia) ^ 2 + 4 * (sys.g / sys.R) := by
  rw [discrJP2_def, charDiscr_def, ← trJP2_def, ← detJP2_def, trJP2_eq, detJP2_eq]
  ring

/-- The discriminant `discrJP2 sys` at `P₂` is strictly positive for all physical pendulum
parameters. -/
theorem discrJP2_pos (sys : RigidPendulum) : 0 < discrJP2 sys := by
  rw [discrJP2_def]
  exact (eigenval1_re_neg_and_eigenval2_re_pos_of_det_neg
    (by rw [← detJP2_def]; exact detJP2_neg sys)).1

/-- The first eigenvalue `lam1JP2 sys` is a root of `charpolJP2 sys` (Section 5, ``,
lines 461–465). -/
@[simp, grind =]
theorem charpolJP2_lam1JP2 (sys : RigidPendulum) : charpolJP2 sys (lam1JP2 sys) = 0 := by
  rw [charpolJP2_def, lam1JP2_def]
  exact charPolyEval_eigenval1 (jacobianP2 sys)

/-- The second eigenvalue `lam2JP2 sys` is a root of `charpolJP2 sys` (Section 5, ``,
lines 461–465). -/
@[simp, grind =]
theorem charpolJP2_lam2JP2 (sys : RigidPendulum) : charpolJP2 sys (lam2JP2 sys) = 0 := by
  rw [charpolJP2_def, lam2JP2_def]
  exact charPolyEval_eigenval2 (jacobianP2 sys)

/-- At the inverted equilibrium `P₂ = (π, 0)`, the first eigenvalue `lam1JP2 sys` is real and
strictly negative (Section 4.4, ``, lines 411–412). -/
theorem lam1JP2_im_zero_and_re_neg (sys : RigidPendulum) :
    (lam1JP2 sys).im = 0 ∧ (lam1JP2 sys).re < 0 := by
  rw [lam1JP2_def]
  have h := eigenval1_re_neg_and_eigenval2_re_pos_of_det_neg
    (by rw [← detJP2_def]; exact detJP2_neg sys)
  exact ⟨h.2.1, h.2.2.2.1⟩

/-- At the inverted equilibrium `P₂ = (π, 0)`, the second eigenvalue `lam2JP2 sys` is real and
strictly positive, witnessing saddle instability (Section 4.4, ``, lines 411–412). -/
theorem lam2JP2_im_zero_and_re_pos (sys : RigidPendulum) :
    (lam2JP2 sys).im = 0 ∧ 0 < (lam2JP2 sys).re := by
  rw [lam2JP2_def]
  have h := eigenval1_re_neg_and_eigenval2_re_pos_of_det_neg
    (by rw [← detJP2_def]; exact detJP2_neg sys)
  exact ⟨h.2.2.1, h.2.2.2.2⟩

/-! ### 2. Parameter Analysis (`lem4`, Erratum 2) -/

/-- Counterexample to the forward implication of the literal formula `b / I > 4 ↔ discrJP1 > 0` in
`lem4` (Section 4.4, ``, lines 398–406; see `README.md#formalization-notes`, Item 2):
`lem4ForwardCounterexample` satisfies `4 < b / I = 5`, yet `discrJP1 = -14.24 < 0`. -/
theorem lem4_forward_counterexample :
    (4 < lem4ForwardCounterexample.b / lem4ForwardCounterexample.rotInertia ∧
      discrJP1 lem4ForwardCounterexample < 0) ∧
      ¬ (4 < lem4ForwardCounterexample.b / lem4ForwardCounterexample.rotInertia ↔
          0 < discrJP1 lem4ForwardCounterexample) ∧
      ¬ (∀ K : ℝ,
          (K = lem4ForwardCounterexample.b / lem4ForwardCounterexample.rotInertia ∧ 4 < K) ↔
            0 < discrJP1 lem4ForwardCounterexample) := by
  have h1 : 4 < lem4ForwardCounterexample.b / lem4ForwardCounterexample.rotInertia := by
    simp
    norm_num
  have h2 : discrJP1 lem4ForwardCounterexample < 0 := by
    rw [discrJP1_eq]
    simp
    norm_num
  exact ⟨⟨h1, h2⟩, fun hiff ↦ not_lt_of_gt h2 (hiff.mp h1),
    fun hall ↦ not_lt_of_gt h2 ((hall _).mp ⟨rfl, h1⟩)⟩

/-- Counterexample to the reverse implication of the literal formula `b / I > 4 ↔ discrJP1 > 0` in
`lem4` (Section 4.4, ``, lines 398–406; see `README.md#formalization-notes`, Item 2):
`lem4BackwardCounterexample` satisfies `b / I = 3 ≤ 4`, yet `discrJP1 = 5.076 > 0`. -/
theorem lem4_backward_counterexample :
    (lem4BackwardCounterexample.b / lem4BackwardCounterexample.rotInertia ≤ 4 ∧
      0 < discrJP1 lem4BackwardCounterexample) ∧
      ¬ (4 < lem4BackwardCounterexample.b / lem4BackwardCounterexample.rotInertia ↔
          0 < discrJP1 lem4BackwardCounterexample) ∧
      ¬ (∀ K : ℝ,
          (K = lem4BackwardCounterexample.b / lem4BackwardCounterexample.rotInertia ∧ 4 < K) ↔
            0 < discrJP1 lem4BackwardCounterexample) := by
  have h1 : lem4BackwardCounterexample.b / lem4BackwardCounterexample.rotInertia ≤ 4 := by
    simp
    norm_num
  have h2 : 0 < discrJP1 lem4BackwardCounterexample := by
    rw [discrJP1_eq]
    simp
    norm_num
  exact ⟨⟨h1, h2⟩, fun hiff ↦ not_lt_of_ge h1 (hiff.mpr h2),
    fun hall ↦ not_lt_of_ge h1 ((hall _).mpr h2).2⟩

/-- Repaired exact parameter criterion for `lem4` (Section 4.4, ``, lines 398–406):
`0 < discrJP1 sys` holds if and only if `4 * (g / R) < (b / I) ^ 2`. -/
theorem lem4_corrected_iff (sys : RigidPendulum) :
    0 < discrJP1 sys ↔ 4 * (sys.g / sys.R) < (sys.b / sys.rotInertia) ^ 2 := by
  rw [discrJP1_eq, sub_pos]

/-- Normalized ratio form of the repaired `lem4` criterion:
`0 < discrJP1 sys ↔ 4 < (b / I) ^ 2 / (g / R)`. -/
theorem lem4_corrected_normalized_iff (sys : RigidPendulum) :
    0 < discrJP1 sys ↔ 4 < (sys.b / sys.rotInertia) ^ 2 / (sys.g / sys.R) := by
  rw [lem4_corrected_iff, lt_div_iff₀ (div_pos sys.hg sys.hR)]

/-- Positive square-root form of the repaired `lem4` criterion:
`0 < discrJP1 sys ↔ 2 * √(g / R) < b / I`. -/
theorem lem4_corrected_sqrt_iff (sys : RigidPendulum) :
    0 < discrJP1 sys ↔ 2 * Real.sqrt (sys.g / sys.R) < sys.b / sys.rotInertia := by
  rw [lem4_corrected_iff]
  have hL_nonneg : 0 ≤ 2 * Real.sqrt (sys.g / sys.R) :=
    mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hR_nonneg : 0 ≤ sys.b / sys.rotInertia := (div_pos sys.hb sys.rotInertia_pos).le
  have hsq : (2 * Real.sqrt (sys.g / sys.R)) ^ 2 = 4 * (sys.g / sys.R) := by
    rw [mul_pow, Real.sq_sqrt (div_pos sys.hg sys.hR).le]
    norm_num
  rw [← hsq]
  exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 hR_nonneg h,
         fun h ↦ pow_lt_pow_left₀ h hL_nonneg two_ne_zero⟩

/-- Unit natural-frequency specialization (`g = R`, so `g / R = 1`) of `lem4_corrected_iff`:
`0 < discrJP1 sys ↔ 4 < (b / I) ^ 2`. -/
theorem lem4_unit_naturalFreq_iff {sys : RigidPendulum} (hunit : sys.g = sys.R) :
    0 < discrJP1 sys ↔ 4 < (sys.b / sys.rotInertia) ^ 2 := by
  rw [lem4_corrected_iff, hunit, div_self sys.hR.ne', mul_one]

/-- Exact frequency regime (`g = 4 * R`, so `g / R = 4`) under which the literal threshold
`4 < b / I` coincides with `0 < discrJP1 sys`. -/
theorem lem4_quad_naturalFreq_iff {sys : RigidPendulum} (hquad : sys.g = 4 * sys.R) :
    0 < discrJP1 sys ↔ 4 < sys.b / sys.rotInertia := by
  rw [lem4_corrected_sqrt_iff, hquad, mul_div_cancel_right₀ (4 : ℝ) sys.hR.ne']
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt4]
  norm_num

/-! ### 3. Linearized System `x' = JP1 x` and Oscillation Dichotomy at `P₁` -/

/-- Exact equivalence between the linearized first-order system
`x'(t) = planarMatrixCLM (jacobianP1 sys) (x(t))` (`\dot{\mathbf{x}} = \mathbf{J}(\mathrm{P}_1)
\mathbf{x}`, Section 4, ``, lines 173–188) and the scalar second-order linearized
pendulum ODE `θ'' + (b / I) θ' + (g / R) θ = 0`. -/
theorem hasDerivAt_linearizedPendulumP1_iff (sys : RigidPendulum)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (∀ t : ℝ, HasDerivAt x (planarMatrixCLM (jacobianP1 sys) (x t)) t) ↔
      Differentiable ℝ (fun t ↦ x t 0) ∧
        Differentiable ℝ (deriv (fun t ↦ x t 0)) ∧
        (∀ t : ℝ, x t 1 = deriv (fun s ↦ x s 0) t) ∧
        (∀ t : ℝ,
          deriv (deriv (fun s ↦ x s 0)) t + (sys.b / sys.rotInertia) * deriv (fun s ↦ x s 0) t +
            (sys.g / sys.R) * x t 0 = 0) := by
  constructor
  · intro hx
    have h0 : ∀ t : ℝ, HasDerivAt (fun s ↦ x s 0) (x t 1) t := fun t ↦ by
      have h : HasDerivAt (fun s ↦ x s 0) (planarMatrixCLM (jacobianP1 sys) (x t) 0) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hx t)
      have hv : planarMatrixCLM (jacobianP1 sys) (x t) 0 = x t 1 := by simp
      rwa [hv] at h
    have hd0 : ∀ t : ℝ, deriv (fun s ↦ x s 0) t = x t 1 := fun t ↦ (h0 t).deriv
    have hfun : deriv (fun s ↦ x s 0) = fun t ↦ x t 1 := funext hd0
    have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ x s 1)
        (-(sys.g / sys.R) * x t 0 + -(sys.b / sys.rotInertia) * x t 1) t := fun t ↦ by
      have h : HasDerivAt (fun s ↦ x s 1) (planarMatrixCLM (jacobianP1 sys) (x t) 1) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hx t)
      have hv : planarMatrixCLM (jacobianP1 sys) (x t) 1 =
          -(sys.g / sys.R) * x t 0 + -(sys.b / sys.rotInertia) * x t 1 := by
        rw [planarMatrixCLM_apply_one, jacobianP1_one_zero, jacobianP1_one_one]
      rwa [hv] at h
    refine ⟨fun t ↦ (h0 t).differentiableAt,
      by rw [hfun]; exact fun t ↦ (h1 t).differentiableAt,
      fun t ↦ (hd0 t).symm, fun t ↦ ?_⟩
    have hd1 : deriv (deriv (fun s ↦ x s 0)) t =
        -(sys.g / sys.R) * x t 0 + -(sys.b / sys.rotInertia) * x t 1 := by
      rw [hfun]
      exact (h1 t).deriv
    rw [hd1, hd0 t]
    ring
  · rintro ⟨hdiff0, hdiff1, hx1, hode⟩ t
    have hx_eq : x = fun s ↦ (x s 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (deriv (fun r ↦ x r 0) s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext s i
      fin_cases i
      · simp
      · simp [hx1 s]
    have hrhs : planarMatrixCLM (jacobianP1 sys) (x t) =
        (deriv (fun s ↦ x s 0) t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (deriv (deriv (fun s ↦ x s 0)) t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i
      · change planarMatrixCLM (jacobianP1 sys) (x t) 0 = _
        simp [hx1 t]
      · change planarMatrixCLM (jacobianP1 sys) (x t) 1 =
            ((deriv (fun s ↦ x s 0) t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (deriv (deriv (fun s ↦ x s 0)) t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1
        rw [planarMatrixCLM_apply_one, jacobianP1_one_zero, jacobianP1_one_one, hx1 t]
        have h_rhs : ((deriv (fun s ↦ x s 0) t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (deriv (deriv (fun s ↦ x s 0)) t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 =
            deriv (deriv (fun s ↦ x s 0)) t := by simp
        rw [h_rhs]
        linarith [hode t]
    have h_curve : HasDerivAt (fun s ↦ (x s 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (deriv (fun r ↦ x r 0) s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        ((deriv (fun s ↦ x s 0) t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (deriv (deriv (fun s ↦ x s 0)) t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t :=
      ((hdiff0 t).hasDerivAt.smul_const _).add ((hdiff1 t).hasDerivAt.smul_const _)
    rwa [← hx_eq, ← hrhs] at h_curve

/-- **Closed-form solution of the overdamped linearized pendulum (`0 < discrJP1 sys`)** (Section
4.4, ``, lines 398–401): when `0 < discrJP1 sys`, every global solution `θ` of the
linearized pendulum ODE `θ'' + (b / I) θ' + (g / R) θ = 0` on `ℝ` is a linear combination
`C₁ * exp (r₁ * t) + C₂ * exp (r₂ * t)` of the two distinct real exponential modes
`r₁ = (lam2JP1 sys).re` and `r₂ = (lam1JP1 sys).re`. -/
theorem overdamped_linearized_pendulum_closed_form {sys : RigidPendulum} {θ : ℝ → ℝ}
    (hdisc : 0 < discrJP1 sys) (hθ : Differentiable ℝ θ) (hθ' : Differentiable ℝ (deriv θ))
    (hode : ∀ t : ℝ,
      deriv (deriv θ) t + (sys.b / sys.rotInertia) * deriv θ t + (sys.g / sys.R) * θ t = 0) :
    ∃ C₁ C₂ : ℝ, ∀ t : ℝ,
      θ t = C₁ * Real.exp ((lam2JP1 sys).re * t) + C₂ * Real.exp ((lam1JP1 sys).re * t) := by
  let r₁ : ℝ := (lam2JP1 sys).re
  let r₂ : ℝ := (lam1JP1 sys).re
  have hdisc' : 0 < charDiscr (jacobianP1 sys) := by rwa [← discrJP1_def]
  have hne : r₁ - r₂ ≠ 0 := by
    have hlt : r₂ < r₁ := by
      simpa [r₁, r₂, lam1JP1_def, lam2JP1_def] using eigenval1_re_lt_eigenval2_re_of_pos hdisc'
    linarith
  have hsum : r₁ + r₂ = -(sys.b / sys.rotInertia) := by
    have h := congrArg Complex.re (eigenval1_add_eigenval2 (jacobianP1 sys))
    simp only [Complex.add_re, Complex.ofReal_re, ← trJP1_def, trJP1_eq] at h
    simpa [r₁, r₂, lam1JP1_def, lam2JP1_def, add_comm] using h
  have hprod : r₁ * r₂ = sys.g / sys.R := by
    have h := congrArg Complex.re (eigenval1_mul_eigenval2 (jacobianP1 sys))
    have him1 : (eigenval1 (jacobianP1 sys)).im = 0 := eigenval1_im_of_nonneg hdisc'.le
    have him2 : (eigenval2 (jacobianP1 sys)).im = 0 := eigenval2_im_of_nonneg hdisc'.le
    simp only [Complex.mul_re, him1, him2, mul_zero, sub_zero, Complex.ofReal_re, ← detJP1_def,
      detJP1_eq] at h
    simpa [r₁, r₂, lam1JP1_def, lam2JP1_def, mul_comm] using h
  let w : ℝ → ℝ := fun t ↦ Real.exp (-r₁ * t) * (deriv θ t - r₂ * θ t)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w 0 t := fun t ↦ by
    have h_exp : HasDerivAt (fun s ↦ Real.exp (-r₁ * s)) (Real.exp (-r₁ * t) * (-r₁)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r₁)).exp
    have h_lin : HasDerivAt (fun s ↦ deriv θ s - r₂ * θ s) (deriv (deriv θ) t - r₂ * deriv θ t) t :=
      (hθ' t).hasDerivAt.sub ((hθ t).hasDerivAt.const_mul r₂)
    have h_mul := h_exp.mul h_lin
    have h_zero : Real.exp (-r₁ * t) * (-r₁) * (deriv θ t - r₂ * θ t) +
        Real.exp (-r₁ * t) * (deriv (deriv θ) t - r₂ * deriv θ t) = 0 := by
      have hfactor : Real.exp (-r₁ * t) * (-r₁) * (deriv θ t - r₂ * θ t) +
          Real.exp (-r₁ * t) * (deriv (deriv θ) t - r₂ * deriv θ t) =
          Real.exp (-r₁ * t) *
            (deriv (deriv θ) t - (r₁ + r₂) * deriv θ t + (r₁ * r₂) * θ t) := by ring
      rw [hfactor, hsum, hprod]
      have h0 : deriv (deriv θ) t - -(sys.b / sys.rotInertia) * deriv θ t +
          (sys.g / sys.R) * θ t = 0 := by linarith [hode t]
      rw [h0, mul_zero]
    rwa [h_zero] at h_mul
  have hw_const : ∀ t : ℝ, w t = w 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) t 0
  let A : ℝ := w 0
  let C₁ : ℝ := A / (r₁ - r₂)
  let u : ℝ → ℝ := fun t ↦ Real.exp (-r₂ * t) * θ t - C₁ * Real.exp ((r₁ - r₂) * t)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u 0 t := fun t ↦ by
    have h_e2 : HasDerivAt (fun s ↦ Real.exp (-r₂ * s)) (Real.exp (-r₂ * t) * (-r₂)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r₂)).exp
    have h_term1 := h_e2.mul (hθ t).hasDerivAt
    have h_e12 : HasDerivAt (fun s ↦ Real.exp ((r₁ - r₂) * s))
        (Real.exp ((r₁ - r₂) * t) * (r₁ - r₂)) t := by
      simpa using ((hasDerivAt_id t).const_mul (r₁ - r₂)).exp
    have h_term2 := h_e12.const_mul C₁
    have h_sub := h_term1.sub h_term2
    have hw_t : deriv θ t - r₂ * θ t = A * Real.exp (r₁ * t) := by
      have hwt := hw_const t
      dsimp only [w, A] at hwt ⊢
      calc
        deriv θ t - r₂ * θ t
            = Real.exp (r₁ * t) * (Real.exp (-r₁ * t) * (deriv θ t - r₂ * θ t)) := by
              rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
        _ = Real.exp (r₁ * t) * w 0 := by rw [hwt]
        _ = w 0 * Real.exp (r₁ * t) := mul_comm _ _
    have h_zero : Real.exp (-r₂ * t) * (-r₂) * θ t + Real.exp (-r₂ * t) * deriv θ t -
        C₁ * (Real.exp ((r₁ - r₂) * t) * (r₁ - r₂)) = 0 := by
      have h1 : Real.exp (-r₂ * t) * (-r₂) * θ t + Real.exp (-r₂ * t) * deriv θ t =
          Real.exp (-r₂ * t) * (deriv θ t - r₂ * θ t) := by ring
      have h2 : C₁ * (Real.exp ((r₁ - r₂) * t) * (r₁ - r₂)) =
          A * Real.exp ((r₁ - r₂) * t) := by
        dsimp only [C₁]
        field_simp [hne]
      rw [h1, hw_t, h2]
      have hexp : Real.exp (-r₂ * t) * (A * Real.exp (r₁ * t)) =
          A * Real.exp ((r₁ - r₂) * t) := by
        calc
          Real.exp (-r₂ * t) * (A * Real.exp (r₁ * t))
              = A * (Real.exp (-r₂ * t) * Real.exp (r₁ * t)) := by ring
          _ = A * Real.exp (-r₂ * t + r₁ * t) := by rw [Real.exp_add]
          _ = A * Real.exp ((r₁ - r₂) * t) := by congr 2; ring
      rw [hexp, sub_self]
    rwa [h_zero] at h_sub
  have hu_const : ∀ t : ℝ, u t = u 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hu_deriv s).differentiableAt)
      (fun s ↦ (hu_deriv s).deriv) t 0
  refine ⟨C₁, u 0, fun t ↦ ?_⟩
  have hut := hu_const t
  dsimp only [u] at hut
  have hsol : Real.exp (-r₂ * t) * θ t = C₁ * Real.exp ((r₁ - r₂) * t) + u 0 := by linarith
  calc
    θ t = Real.exp (r₂ * t) * (Real.exp (-r₂ * t) * θ t) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ = Real.exp (r₂ * t) * (C₁ * Real.exp ((r₁ - r₂) * t) + u 0) := by rw [hsol]
    _ = C₁ * (Real.exp (r₂ * t) * Real.exp ((r₁ - r₂) * t)) + u 0 * Real.exp (r₂ * t) := by ring
    _ = C₁ * Real.exp (r₁ * t) + u 0 * Real.exp (r₂ * t) := by
          rw [← Real.exp_add]
          have hadd : r₂ * t + (r₁ - r₂) * t = r₁ * t := by ring
          rw [hadd]

/-- **Unconditional overdamped non-oscillation theorem at `P₁` (`0 < discrJP1 sys`)** (Section 4.4,
``, lines 398–401): in the positive-discriminant regime `0 < discrJP1 sys`, every
nontrivial global solution of the linearized pendulum equation
`θ'' + (b / I) θ' + (g / R) θ = 0` has **at most one zero** on `ℝ` (any solution vanishing at two
distinct times `t₁ ≠ t₂` is identically zero). -/
theorem overdamped_linearized_pendulum_at_most_one_zero {sys : RigidPendulum} {θ : ℝ → ℝ}
    {t₁ t₂ : ℝ} (hdisc : 0 < discrJP1 sys) (hθ : Differentiable ℝ θ)
    (hθ' : Differentiable ℝ (deriv θ))
    (hode : ∀ t : ℝ,
      deriv (deriv θ) t + (sys.b / sys.rotInertia) * deriv θ t + (sys.g / sys.R) * θ t = 0)
    (ht₁ : θ t₁ = 0) (ht₂ : θ t₂ = 0) (hne : t₁ ≠ t₂) : ∀ t : ℝ, θ t = 0 := by
  obtain ⟨C₁, C₂, hform⟩ := overdamped_linearized_pendulum_closed_form hdisc hθ hθ' hode
  let r₁ : ℝ := (lam2JP1 sys).re
  let r₂ : ℝ := (lam1JP1 sys).re
  have hdisc' : 0 < charDiscr (jacobianP1 sys) := by rwa [← discrJP1_def]
  have hr_lt : r₂ < r₁ := by
    simpa [r₁, r₂, lam1JP1_def, lam2JP1_def] using eigenval1_re_lt_eigenval2_re_of_pos hdisc'
  have h1 : C₁ * Real.exp (r₁ * t₁) + C₂ * Real.exp (r₂ * t₁) = 0 := by
    rw [← hform t₁, ht₁]
  have h2 : C₁ * Real.exp (r₁ * t₂) + C₂ * Real.exp (r₂ * t₂) = 0 := by
    rw [← hform t₂, ht₂]
  have hC1_mul : C₁ * (Real.exp ((r₁ - r₂) * t₁) - Real.exp ((r₁ - r₂) * t₂)) = 0 := by
    have hscale : ∀ t, C₁ * Real.exp (r₁ * t) + C₂ * Real.exp (r₂ * t) = 0 →
        C₁ * Real.exp ((r₁ - r₂) * t) + C₂ = 0 := fun t ht ↦ by
      have h := congrArg (fun x ↦ x * Real.exp (-r₂ * t)) ht
      rw [zero_mul, add_mul] at h
      have he1 : C₁ * Real.exp (r₁ * t) * Real.exp (-r₂ * t) = C₁ * Real.exp ((r₁ - r₂) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have he2 : C₂ * Real.exp (r₂ * t) * Real.exp (-r₂ * t) = C₂ := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      rwa [he1, he2] at h
    linarith [hscale t₁ h1, hscale t₂ h2]
  have hexp_ne : Real.exp ((r₁ - r₂) * t₁) - Real.exp ((r₁ - r₂) * t₂) ≠ 0 := by
    intro heq
    have hmul : (r₁ - r₂) * t₁ = (r₁ - r₂) * t₂ := Real.exp_injective (sub_eq_zero.mp heq)
    exact hne (mul_left_cancel₀ (by linarith) hmul)
  have hC1 : C₁ = 0 := (mul_eq_zero.mp hC1_mul).resolve_right hexp_ne
  have hC2 : C₂ = 0 := by
    rw [hC1, zero_mul, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Real.exp_ne_zero _)
  intro t
  rw [hform t, hC1, hC2, zero_mul, zero_mul, add_zero]

/-- **Closed-form solution of the critically damped linearized pendulum (`discrJP1 sys = 0`)**:
when `discrJP1 sys = 0`, every global solution `θ` of `θ'' + (b / I) θ' + (g / R) θ = 0` on `ℝ`
has the exact form `(C₁ + C₂ * t) * exp (r * t)` where `r = (lam1JP1 sys).re = -(b / (2 * I))`. -/
theorem criticallyDamped_linearized_pendulum_closed_form {sys : RigidPendulum} {θ : ℝ → ℝ}
    (hdisc : discrJP1 sys = 0) (hθ : Differentiable ℝ θ) (hθ' : Differentiable ℝ (deriv θ))
    (hode : ∀ t : ℝ,
      deriv (deriv θ) t + (sys.b / sys.rotInertia) * deriv θ t + (sys.g / sys.R) * θ t = 0) :
    ∃ C₁ C₂ : ℝ, ∀ t : ℝ, θ t = (C₁ + C₂ * t) * Real.exp ((lam1JP1 sys).re * t) := by
  let r : ℝ := (lam1JP1 sys).re
  have hdisc' : charDiscr (jacobianP1 sys) = 0 := by rwa [← discrJP1_def]
  have hr_eq : r = -(sys.b / sys.rotInertia) / 2 := by
    have h := eigenval1_of_charDiscr_eq_zero hdisc'
    have hre := congrArg Complex.re h
    simp only [Complex.div_ofNat_re, Complex.ofReal_re, ← trJP1_def, trJP1_eq] at hre
    simpa [r, lam1JP1_def] using hre
  have hgR_eq : sys.g / sys.R = r ^ 2 := by
    rw [discrJP1_eq] at hdisc
    rw [hr_eq]
    linarith
  let u : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * θ t
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (Real.exp (-r * t) * (deriv θ t - r * θ t)) t := fun t ↦ by
    have h_e : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r)).exp
    have h_m := h_e.mul (hθ t).hasDerivAt
    have h_eq : Real.exp (-r * t) * (-r) * θ t + Real.exp (-r * t) * deriv θ t =
        Real.exp (-r * t) * (deriv θ t - r * θ t) := by ring
    rwa [h_eq] at h_m
  let w : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * (deriv θ t - r * θ t)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w 0 t := fun t ↦ by
    have h_e : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r)).exp
    have h_lin : HasDerivAt (fun s ↦ deriv θ s - r * θ s) (deriv (deriv θ) t - r * deriv θ t) t :=
      (hθ' t).hasDerivAt.sub ((hθ t).hasDerivAt.const_mul r)
    have h_m := h_e.mul h_lin
    have h_zero : Real.exp (-r * t) * (-r) * (deriv θ t - r * θ t) +
        Real.exp (-r * t) * (deriv (deriv θ) t - r * deriv θ t) = 0 := by
      have hfac : Real.exp (-r * t) * (-r) * (deriv θ t - r * θ t) +
          Real.exp (-r * t) * (deriv (deriv θ) t - r * deriv θ t) =
          Real.exp (-r * t) *
            (deriv (deriv θ) t - 2 * r * deriv θ t + r ^ 2 * θ t) := by ring
      rw [hfac, ← hgR_eq]
      have hmul : -2 * r * deriv θ t = (sys.b / sys.rotInertia) * deriv θ t := by
        rw [hr_eq]; ring
      have h0 : deriv (deriv θ) t - 2 * r * deriv θ t + (sys.g / sys.R) * θ t = 0 := by
        linarith [hode t, hmul]
      rw [h0, mul_zero]
    rwa [h_zero] at h_m
  have hw_const : ∀ t : ℝ, w t = w 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) t 0
  let v : ℝ → ℝ := fun t ↦ u t - w 0 * t
  have hv_deriv : ∀ t : ℝ, HasDerivAt v 0 t := fun t ↦ by
    have h1 : HasDerivAt u (w 0) t := by rw [← hw_const t]; exact hu_deriv t
    have h2 : HasDerivAt (fun s ↦ w 0 * s) (w 0) t := by
      simpa using (hasDerivAt_id t).const_mul (w 0)
    have hsub := h1.fun_sub h2
    rwa [sub_self] at hsub
  have hv_const : ∀ t : ℝ, v t = v 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hv_deriv s).differentiableAt)
      (fun s ↦ (hv_deriv s).deriv) t 0
  refine ⟨v 0, w 0, fun t ↦ ?_⟩
  have hvt := hv_const t
  dsimp only [v, u] at hvt
  have hsol : Real.exp (-r * t) * θ t = v 0 + w 0 * t := by linarith
  calc
    θ t = Real.exp (r * t) * (Real.exp (-r * t) * θ t) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ = Real.exp (r * t) * (v 0 + w 0 * t) := by rw [hsol]
    _ = (v 0 + w 0 * t) * Real.exp (r * t) := mul_comm _ _

/-- **Unified non-oscillation theorem at `P₁` (`0 ≤ discrJP1 sys`)** (Section 4.4, ``,
lines 398–401): in both the overdamped (`0 < discrJP1 sys`) and critically damped
(`discrJP1 sys = 0`) regimes, every nontrivial global solution of
`θ'' + (b / I) θ' + (g / R) θ = 0` on `ℝ` has at most one zero. -/
theorem nonoscillating_linearized_pendulum_at_most_one_zero {sys : RigidPendulum} {θ : ℝ → ℝ}
    {t₁ t₂ : ℝ} (hdisc : 0 ≤ discrJP1 sys) (hθ : Differentiable ℝ θ)
    (hθ' : Differentiable ℝ (deriv θ))
    (hode : ∀ t : ℝ,
      deriv (deriv θ) t + (sys.b / sys.rotInertia) * deriv θ t + (sys.g / sys.R) * θ t = 0)
    (ht₁ : θ t₁ = 0) (ht₂ : θ t₂ = 0) (hne : t₁ ≠ t₂) : ∀ t : ℝ, θ t = 0 := by
  rcases eq_or_lt_of_le hdisc with hzero | hpos
  · obtain ⟨C₁, C₂, hform⟩ :=
      criticallyDamped_linearized_pendulum_closed_form hzero.symm hθ hθ' hode
    have h1 : C₁ + C₂ * t₁ = 0 := by
      have h := hform t₁
      rw [ht₁] at h
      exact (mul_eq_zero.mp h.symm).resolve_right (Real.exp_ne_zero _)
    have h2 : C₁ + C₂ * t₂ = 0 := by
      have h := hform t₂
      rw [ht₂] at h
      exact (mul_eq_zero.mp h.symm).resolve_right (Real.exp_ne_zero _)
    have hC2_mul : C₂ * (t₁ - t₂) = 0 := by linarith
    have hC2 : C₂ = 0 := (mul_eq_zero.mp hC2_mul).resolve_right (sub_ne_zero.mpr hne)
    have hC1 : C₁ = 0 := by rw [hC2, zero_mul, add_zero] at h1; exact h1
    intro t
    rw [hform t, hC1, hC2]
    ring
  · exact overdamped_linearized_pendulum_at_most_one_zero hpos hθ hθ' hode ht₁ ht₂ hne

/-- **Overdamped / critically damped non-oscillation barrier at `P₁` (`0 ≤ discrJP1 sys`)**
(Section 4.4, ``, lines 398–401): every solution `θ` of the linearized pendulum equation
`θ'' + (b / I) * θ' + (g / R) * θ = 0` on `[t₀, ∞)` entering in the dominant invariant cone
`θ(t₀) > 0` and `r₁ * θ(t₀) ≤ θ'(t₀)` remains strictly positive for all `t ≥ t₀` without
oscillating across equilibrium. -/
theorem overdamped_linearized_pendulum_pos_barrier {sys : RigidPendulum} {t₀ : ℝ}
    {θ θ' θ'' : ℝ → ℝ} (hdisc : 0 ≤ discrJP1 sys)
    (hθ : ∀ t ∈ Ici t₀, HasDerivWithinAt θ (θ' t) (Ici t₀) t)
    (hθ' : ∀ t ∈ Ici t₀, HasDerivWithinAt θ' (θ'' t) (Ici t₀) t)
    (hode : ∀ t ∈ Ici t₀,
      θ'' t + (sys.b / sys.rotInertia) * θ' t + (sys.g / sys.R) * θ t = 0)
    (hθ₀ : 0 < θ t₀)
    (hcone₀ : ODE.dampedRoot1 sys.dampingRatio sys.naturalFreqSq * θ t₀ ≤ θ' t₀) :
    ∀ t ∈ Ici t₀,
      0 < θ t ∧
        θ t₀ * Real.exp (ODE.dampedRoot1 sys.dampingRatio sys.naturalFreqSq * (t - t₀)) ≤ θ t := by
  have hm : 4 * sys.naturalFreqSq ≤ sys.dampingRatio ^ 2 := by
    rw [RigidPendulum.naturalFreqSq_def, RigidPendulum.dampingRatio_def]
    rw [discrJP1_eq] at hdisc
    linarith
  have hbar := ODE.pos_of_overdamped_barrier_dampedRoot1 hm hθ hθ' hθ₀ hcone₀
    (fun t ht _ ↦ by
      rw [RigidPendulum.dampingRatio_def, RigidPendulum.naturalFreqSq_def, hode t ht])
  intro t ht
  have h1 := (hbar t ht).1
  exact ⟨lt_of_lt_of_le (mul_pos hθ₀ (Real.exp_pos _)) h1, h1⟩

/-- **Underdamped Sturm oscillation theorem at `P₁` (`discrJP1 sys < 0`)** (Section 4.4,
``, lines 398–406): in the complex-eigenvalue regime `discrJP1 sys < 0`, every solution
`θ` of the linearized pendulum equation `θ'' + (b / I) * θ' + (g / R) * θ = 0` on any closed
interval `[a, b]` longer than one half-period `π / (√(-discrJP1 sys) / 2)` has an interior zero
in `(a, b)`. -/
theorem underdamped_linearized_pendulum_exists_zero {sys : RigidPendulum} {a b : ℝ}
    {θ θ' : ℝ → ℝ} (hdisc : discrJP1 sys < 0)
    (hlen : Real.pi / (Real.sqrt (-discrJP1 sys) / 2) < b - a)
    (hθ : ∀ t ∈ Icc a b, HasDerivWithinAt θ (θ' t) (Icc a b) t)
    (hθ' : ∀ t ∈ Icc a b,
      HasDerivWithinAt θ' (-((sys.b / sys.rotInertia) * θ' t + (sys.g / sys.R) * θ t))
        (Icc a b) t) :
    ∃ t ∈ Ioo a b, θ t = 0 := by
  have hm : (sys.b / sys.rotInertia) ^ 2 < 4 * (sys.g / sys.R) := by
    rw [discrJP1_eq] at hdisc
    linarith
  have hneg : -discrJP1 sys = 4 * (sys.g / sys.R) - (sys.b / sys.rotInertia) ^ 2 := by
    rw [discrJP1_eq]
    ring
  rw [hneg] at hlen
  exact ODE.exists_zero_of_underdamped_dampedSecondOrder
    (q := fun _ ↦ sys.g / sys.R) hm hlen (fun _ _ ↦ le_rfl) hθ hθ'

/-! ### 4. Nonlinear Equilibrium Stability, Saddle Instability, and Benchmark Non-Vacuity -/

private lemma contDiff_pendulumField (sys : RigidPendulum) :
    ContDiff ℝ 1 (pendulumField sys) := by
  have h_eq : pendulumField sys =
      fun p : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.proj (1 : Fin 2) p) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-(sys.g / sys.R) * Real.sin (EuclideanSpace.proj (0 : Fin 2) p) -
            (sys.b / sys.rotInertia) * EuclideanSpace.proj (1 : Fin 2) p) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext p i
    fin_cases i <;> simp
  rw [h_eq]
  have hp0 : ContDiff ℝ 1 ⇑(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ 1 ⇑(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.proj (1 : Fin 2) p) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    hp1.smul contDiff_const
  have h2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (-(sys.g / sys.R) * Real.sin (EuclideanSpace.proj (0 : Fin 2) p) -
        (sys.b / sys.rotInertia) * EuclideanSpace.proj (1 : Fin 2) p) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    ((contDiff_const.mul (Real.contDiff_sin.comp hp0)).sub (contDiff_const.mul hp1)).smul
      contDiff_const
  exact h1.add h2

/-- **Nonlinear local asymptotic stability of the lower equilibrium `P₁ = (0, 0)`** (Section 4.4,
``, lines 397–412): for all physical pendulum parameters `sys : RigidPendulum`, the
equilibrium `eqPoint1` of the nonlinear vector field `pendulumField sys` is locally asymptotically
stable. -/
theorem isLocallyAsymptoticallyStable_pendulumField_eqPoint1 (sys : RigidPendulum) :
    ODE.IsLocallyAsymptoticallyStable (pendulumField sys) eqPoint1 := by
  have hderiv : HasFDerivAt (pendulumField sys) (planarMatrixCLM (jacobianP1 sys)) eqPoint1 := by
    rw [← jacobianMatrix_pendulumField_eqPoint1]
    exact hasFDerivAt_pendulumField sys eqPoint1
  exact isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_hurwitz
    (isEquilibriumPoint_eqPoint1 sys) hderiv
    (by rw [← trJP1_def]; exact trJP1_neg sys)
    (by rw [← detJP1_def]; exact detJP1_pos sys)

/-- **Nonlinear Lyapunov stability of the lower equilibrium `P₁ = (0, 0)`** (Section 4.4,
``, lines 397–412). -/
theorem isLyapunovStable_pendulumField_eqPoint1 (sys : RigidPendulum) :
    ODE.IsLyapunovStable (pendulumField sys) eqPoint1 :=
  (isLocallyAsymptoticallyStable_pendulumField_eqPoint1 sys).1

/-- **Nonlinear Lyapunov saddle instability of the upper equilibrium `P₂ = (π, 0)`** (Section 4.4,
``, lines 411–412): for all physical pendulum parameters `sys : RigidPendulum`, the
inverted equilibrium `eqPoint2` of the nonlinear vector field `pendulumField sys` is not Lyapunov
stable. -/
theorem not_isLyapunovStable_pendulumField_eqPoint2 (sys : RigidPendulum) :
    ¬ ODE.IsLyapunovStable (pendulumField sys) eqPoint2 := by
  have hderiv : HasFDerivAt (pendulumField sys) (planarMatrixCLM (jacobianP2 sys)) eqPoint2 := by
    rw [← jacobianMatrix_pendulumField_eqPoint2]
    exact hasFDerivAt_pendulumField sys eqPoint2
  exact not_isLyapunovStable_euclideanFin2_of_contDiffAt_det_neg
    (isEquilibriumPoint_eqPoint2 sys) (contDiff_pendulumField sys).contDiffAt hderiv
    (by rw [← detJP2_def]; exact detJP2_neg sys)

/-- **Nonlinear local asymptotic instability of the upper equilibrium `P₂ = (π, 0)`** (Section 4.4,
``, lines 411–412). -/
theorem not_isLocallyAsymptoticallyStable_pendulumField_eqPoint2 (sys : RigidPendulum) :
    ¬ ODE.IsLocallyAsymptoticallyStable (pendulumField sys) eqPoint2 :=
  fun h ↦ not_isLyapunovStable_pendulumField_eqPoint2 sys h.1

/-- Joint intended-domain non-vacuity verification for the benchmark underdamped physical pendulum
`earthUnderdampedPendulum` (`M = 1`, `R = 1`, `b = 1`, `g = 9.81`): the discriminant at `P₁` is
strictly negative, the eigenvalues at `P₁` are a non-real complex-conjugate pair in the open left
half-plane, `P₁` is nonlinearly locally asymptotically stable, and `P₂` is nonlinearly Lyapunov
unstable. -/
theorem earthUnderdampedPendulum_nonvacuity :
    discrJP1 earthUnderdampedPendulum < 0 ∧
      (lam1JP1 earthUnderdampedPendulum).im < 0 ∧
      0 < (lam2JP1 earthUnderdampedPendulum).im ∧
      ODE.IsLocallyAsymptoticallyStable (pendulumField earthUnderdampedPendulum) eqPoint1 ∧
      ¬ ODE.IsLyapunovStable (pendulumField earthUnderdampedPendulum) eqPoint2 := by
  have hdisc : discrJP1 earthUnderdampedPendulum < 0 := by
    rw [discrJP1_eq]
    simp
    norm_num
  have hdisc' : charDiscr (jacobianP1 earthUnderdampedPendulum) < 0 := by
    rwa [← discrJP1_def]
  exact ⟨hdisc,
    by rw [lam1JP1_def]; exact eigenval1_im_neg_of_neg hdisc',
    by rw [lam2JP1_def]; exact eigenval2_im_pos_of_neg hdisc',
    isLocallyAsymptoticallyStable_pendulumField_eqPoint1 earthUnderdampedPendulum,
    not_isLyapunovStable_pendulumField_eqPoint2 earthUnderdampedPendulum⟩

/-- Joint intended-domain non-vacuity verification for the benchmark overdamped physical pendulum
`earthOverdampedPendulum` (`M = 1`, `R = 1`, `b = 7`, `g = 9.81`): the discriminant at `P₁` is
strictly positive, both eigenvalues at `P₁` are real and strictly negative, `P₁` is nonlinearly
locally asymptotically stable, and `P₂` is nonlinearly Lyapunov unstable. -/
theorem earthOverdampedPendulum_nonvacuity :
    0 < discrJP1 earthOverdampedPendulum ∧
      (lam1JP1 earthOverdampedPendulum).im = 0 ∧
      (lam2JP1 earthOverdampedPendulum).im = 0 ∧
      ODE.IsLocallyAsymptoticallyStable (pendulumField earthOverdampedPendulum) eqPoint1 ∧
      ¬ ODE.IsLyapunovStable (pendulumField earthOverdampedPendulum) eqPoint2 := by
  have hdisc : 0 < discrJP1 earthOverdampedPendulum := by
    rw [discrJP1_eq]
    simp
    norm_num
  have hdisc' : 0 < charDiscr (jacobianP1 earthOverdampedPendulum) := by
    rwa [← discrJP1_def]
  exact ⟨hdisc,
    by rw [lam1JP1_def]; exact eigenval1_im_of_nonneg hdisc'.le,
    by rw [lam2JP1_def]; exact eigenval2_im_of_nonneg hdisc'.le,
    isLocallyAsymptoticallyStable_pendulumField_eqPoint1 earthOverdampedPendulum,
    not_isLyapunovStable_pendulumField_eqPoint2 earthOverdampedPendulum⟩

end Papers.arxiv_2108_02964

end
