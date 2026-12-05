module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß, "Local
   Convergence of Adaptive Gradient Descent Optimizers", arXiv:2102.09804 (v1),
   https://arxiv.org/abs/2102.09804. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09804.AdamConvergence
public import Papers.arxiv_2102_09804.Section4Optimizers

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section V Objective Witnesses, Threshold Discrepancy, and Joint Non-Vacuity

Concrete non-vacuity and numerical-experiment witnesses from Section V of Bock and Weiß
(`arXiv:2102.09804v1`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Section V.A quadratic (`quadTenObj`, L1170-1197)**:
   `quadTenObj w = (w 0)^2 / 2 + 10` is `C^∞`, strictly convex on `ℝ^1`, minimized at `0` with
   Hessian `1` (`PosDef`, eigenvalue `1`). For `α = 1/100`, `β₁ = 9/10`, `SatisfiesAdamBound` holds
   iff `1 / 3800 < ε`, exposing the flipped `<` print typo at L1184 (`ε = 10^-8` and
   `ε = 2.62936 · 10^-4` fail the bound, while `ε = 10^-2`, `β₂ = 0.99` witnesses Corollaries III.4,
   III.5, III.6, and upstream `Optimization.adamFeedback`).
2. **Section V.B nonconvex quartic (`quarticObj`, Exp 1 & 2, L1209)**:
   `quarticObj w = (w 0)^4 + (w 0)^3` is `C^∞`, nonconvex on `ℝ^1`, globally minimized at
   `quarticMinPt = -(3 / 4)` with Hessian `9 / 4` (`PosDef`, eigenvalue `9 / 4`). Experiment 1
   parameters `α = 1/1000, ε = 1/1000, β₁ = 1/2, β₂ = 1/10` witness Theorems III.2–III.3,
   Corollaries III.4–III.6, `Optimization.adamFeedback`, and Section IV optimizers.
3. **Section V.B two-dimensional objective (`twoDimExpObj`, Exp 3, L1209) and joint non-vacuity**:
   `twoDimExpObj (w₀, w₁) = (w₀ + 2)^2 (w₁ + 1)^2 + (w₀ + 2)^2 + 0.1 (w₁ + 1)^2` is `C^∞`,
   non-quadratic, globally minimized at `(-2, -1)` with Hessian `diag(2, 1/5)` (`PosDef`,
   eigenvalues `{2, 1/5}`, `sup' = 2`), jointly inhabiting Theorem II.1, Lemma B.3,
   Theorems III.2–III.3, Corollaries III.4–III.6, `Optimization.adamFeedback`, and Section IV
   (`sgdStep`, `rmsPropStep`, `adaDeltaStep`, and the `adaGradStep` non-attractivity obstruction).

## Main declarations

- **Section V.A**: `quadTenObj`, `strictConvexOn_quadTenObj`, `hessianMatrix_quadTenObj_zero`,
  `posDef_hessianMatrix_quadTenObj_zero`, `satisfiesAdamBound_quadTenObj_iff`,
  `not_satisfiesAdamBound_quadTenObj_eps_1e_8`, `not_satisfiesAdamBound_quadTenObj_eps_near`,
  `quadTenObj_converges_witness`.
- **Section V.B Exp 1–2**: `quarticObj`, `quarticMinPt`, `isMinOn_quarticObj`,
  `not_convexOn_quarticObj`, `hessianMatrix_quarticObj_minPt`, `satisfiesAdamBound_quarticObj_iff`,
  `quarticObj_converges_exp1_witness`.
- **Section V.B Exp 3 & joint non-vacuity**: `twoDimExpObj`, `twoDimMinPt`,
  `isMinOn_twoDimExpObj`, `hessianMatrix_twoDimExpObj_minPt`,
  `eigenvalues_hessianMatrix_twoDimExpObj_minPt_mem`,
  `sup'_eigenvalues_hessianMatrix_twoDimExpObj_minPt`, `twoDimExpObj_joint_nonvacuity`.

## Source correspondence

Formalized from `arXiv:2102.09804v1`
(`Local_Convergence_of_Adaptive_Gradient_Descent_Optimizers.tex`):
- Section V.A (L1170-1197): `quadTenObj`, `satisfiesAdamBound_quadTenObj_iff`,
  `quadTenObj_converges_witness`.
- Section V.B (L1209, L1245-1290): `quarticObj`, `quarticObj_converges_exp1_witness`,
  `twoDimExpObj`, `twoDimExpObj_joint_nonvacuity`.

## Formalization Notes

- **L1184 threshold inequality**: for `f(w) = w^2 / 2 + 10`, `α = 0.01`, `β₁ = 0.9`, the paper
  prints `ε < 2.63158 · 10^-4`, reversing the inequality; `satisfiesAdamBound_quadTenObj_iff`
  proves the exact condition `1 / 3800 < ε` (`≈ 2.63158 · 10^-4`).
-/

public section

open Filter
open scoped Gradient Topology Matrix

namespace Papers.arxiv_2102_09804

/-! ### Private calculus helpers -/

section PrivateHelpers

private lemma gradient_eq_of_hasFDerivAt_sum {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w g : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hfd : HasFDerivAt f L w)
    (hL : ∀ v : EuclideanSpace ℝ (Fin n), L v = ∑ i : Fin n, g i * v i) :
    ∇ f w = g := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, hfd.fderiv]
  ext v
  simp [hL, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private noncomputable def coordCLM {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    coordCLM i v = v i :=
  rfl

private lemma hasFDerivAt_euclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u : E → EuclideanSpace ℝ (Fin n)} {L : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x₀ : E}
    (h : ∀ i : Fin n, HasFDerivAt (fun x ↦ u x i) ((coordCLM i).comp L) x₀) :
    HasFDerivAt u L x₀ := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hpi : HasFDerivAt (fun x i ↦ u x i) (e.toContinuousLinearMap.comp L) x₀ :=
    hasFDerivAt_pi'.mpr fun i ↦ (h i).congr_fderiv (by ext dx; rfl)
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp x₀ hpi
  have hu : e.symm.toContinuousLinearMap ∘ (fun x i ↦ u x i) = u := by ext x i; rfl
  have hL : e.symm.toContinuousLinearMap.comp (e.toContinuousLinearMap.comp L) = L := by
    ext dx i; simp [e]
  rw [hu, hL] at hcomp
  exact hcomp

private lemma hasFDerivAt_mul_vanishing_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {a' : E →L[ℝ] ℝ} {x₀ : E} (ha : HasFDerivAt a a' x₀) (ha0 : a x₀ = 0)
    (hb : DifferentiableAt ℝ b x₀) :
    HasFDerivAt (fun x ↦ a x * b x) (b x₀ • a') x₀ := by
  have hmul := ha.mul hb.hasFDerivAt
  rw [ha0, zero_smul, zero_add] at hmul
  exact hmul

private lemma exp_adam_bounds :
    0 < (1 / 1000 : ℝ) ∧ 0 < (1 / 1000 : ℝ) ∧ 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      0 ≤ (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end PrivateHelpers

/-! ### Part 1: Section V.A Objective `quadTenObj` and L1184 Threshold Discrepancy -/

section SectionVA

/-- Section V.A one-dimensional quadratic objective `w ↦ (w 0)^2 / 2 + 10` (L1170). -/
noncomputable def quadTenObj (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (w 0) ^ 2 / 2 + 10

theorem quadTenObj_def (w : EuclideanSpace ℝ (Fin 1)) :
    quadTenObj w = (w 0) ^ 2 / 2 + 10 := by rfl

@[simp, grind =]
theorem quadTenObj_apply (w : EuclideanSpace ℝ (Fin 1)) :
    quadTenObj w = (w 0) ^ 2 / 2 + 10 := by rfl

private lemma quadTenObj_eq_mul_norm_sq :
    quadTenObj = fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 / 2 * ‖w‖ ^ 2 + 10 := by
  ext w
  rw [quadTenObj_apply, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]
  ring

/-- `quadTenObj` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_quadTenObj : ContDiff ℝ ⊤ quadTenObj := by
  rw [show quadTenObj = fun w : EuclideanSpace ℝ (Fin 1) ↦ (w 0) ^ 2 / 2 + 10 from
    funext quadTenObj_def]
  exact (((contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))).pow 2).div_const 2).add contDiff_const

/-- The gradient of `quadTenObj` at `w` is `w`. -/
@[simp, grind =]
theorem gradient_quadTenObj (w : EuclideanSpace ℝ (Fin 1)) :
    ∇ quadTenObj w = w := by
  rw [quadTenObj_eq_mul_norm_sq]
  simpa using TauCeti.gradient_mul_norm_sq_add 1 10 w

/-- `0` is a global minimizer of `quadTenObj` on `ℝ^1`. -/
theorem isMinOn_quadTenObj_zero : IsMinOn quadTenObj Set.univ 0 := by
  intro w _
  simp only [quadTenObj_apply, PiLp.zero_apply]
  norm_num
  positivity

/-- `0` is a local minimizer of `quadTenObj`. -/
theorem isLocalMin_quadTenObj_zero : IsLocalMin quadTenObj 0 :=
  Filter.Eventually.of_forall fun w ↦ isMinOn_quadTenObj_zero (Set.mem_univ w)

/-- `quadTenObj` is strictly convex on `ℝ^1`. -/
theorem strictConvexOn_quadTenObj : StrictConvexOn ℝ Set.univ quadTenObj := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hx0 : x 0 ≠ y 0 := fun h ↦ hxy (by ext i; fin_cases i; exact h)
  have hpos : 0 < a * b * (x 0 - y 0) ^ 2 / 2 := by
    have hsq : 0 < (x 0 - y 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx0)
    positivity
  have hb_eq : b = 1 - a := by linarith
  have hid :
      a * ((x 0) ^ 2 / 2 + 10) + b * ((y 0) ^ 2 / 2 + 10) -
          ((a * x 0 + b * y 0) ^ 2 / 2 + 10) =
        a * b * (x 0 - y 0) ^ 2 / 2 := by
    rw [hb_eq]; ring
  simp only [quadTenObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- The Hessian matrix of `quadTenObj` at `0` is the `1 × 1` identity matrix `1`. -/
theorem hessianMatrix_quadTenObj_zero : hessianMatrix quadTenObj 0 = 1 := by
  have hgrad : ∇ quadTenObj = id := funext gradient_quadTenObj
  have hHessOp : TauCeti.hessianOperator quadTenObj 0 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [← TauCeti.fderiv_gradient, hgrad]
    exact fderiv_id
  ext i j
  fin_cases i; fin_cases j
  simp [hessianMatrix_apply, hHessOp, EuclideanSpace.single]

/-- The Hessian matrix of `quadTenObj` at `0` is positive definite. -/
theorem posDef_hessianMatrix_quadTenObj_zero : (hessianMatrix quadTenObj 0).PosDef := by
  rw [hessianMatrix_quadTenObj_zero, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_one, star_trivial]
  exact mul_self_pos.mpr hx0

/-- The unique eigenvalue of `hessianMatrix quadTenObj 0` is `1`. -/
theorem eigenvalues_hessianMatrix_quadTenObj_zero (i : Fin 1) :
    posDef_hessianMatrix_quadTenObj_zero.isHermitian.eigenvalues i = 1 := by
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have h1 := posDef_hessianMatrix_quadTenObj_zero.isHermitian.det_eq_prod_eigenvalues
  simp only [Fin.prod_univ_one, RCLike.ofReal_real_eq_id, id_eq] at h1
  rw [← h1, hessianMatrix_quadTenObj_zero, Matrix.det_one]

/-- Exact threshold characterization at Section V.A hyperparameters `α = 1/100`, `β₁ = 9/10`
(for `0 < ε`): `SatisfiesAdamBound` holds iff `1 / 3800 < ε` (`≈ 2.63158 · 10^-4`), correcting
the reversed `<` print typo at L1184. -/
theorem satisfiesAdamBound_quadTenObj_iff {ε : ℝ} (hε : 0 < ε) :
    SatisfiesAdamBound (1 / 100) ε (9 / 10) (hessianMatrix quadTenObj 0)
        posDef_hessianMatrix_quadTenObj_zero.isHermitian ↔
      1 / 3800 < ε := by
  rw [satisfiesAdamBound_iff]
  constructor
  · intro h
    have h0 := h 0
    rw [eigenvalues_hessianMatrix_quadTenObj_zero 0] at h0
    have h1 : (1 / 100 / ε) * 1 * (1 - 9 / 10) = 1 / (1000 * ε) := by ring
    rw [h1, div_lt_iff₀ (mul_pos (by norm_num) hε)] at h0
    linarith
  · intro h i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [eigenvalues_hessianMatrix_quadTenObj_zero 0]
    have h1 : (1 / 100 / ε) * 1 * (1 - 9 / 10) = 1 / (1000 * ε) := by ring
    rw [h1, div_lt_iff₀ (mul_pos (by norm_num) hε)]
    linarith

/-- At `ε = 10^-8` (L1177), `SatisfiesAdamBound` fails for `quadTenObj`. -/
theorem not_satisfiesAdamBound_quadTenObj_eps_1e_8 :
    ¬ SatisfiesAdamBound (1 / 100) (1 / 10 ^ 8) (9 / 10) (hessianMatrix quadTenObj 0)
      posDef_hessianMatrix_quadTenObj_zero.isHermitian := by
  rw [satisfiesAdamBound_quadTenObj_iff (by norm_num)]
  norm_num

/-- At `ε = 2.62936 · 10^-4` (L1184), `SatisfiesAdamBound` fails for `quadTenObj`. -/
theorem not_satisfiesAdamBound_quadTenObj_eps_near :
    ¬ SatisfiesAdamBound (1 / 100) (262936 / 10 ^ 9) (9 / 10) (hessianMatrix quadTenObj 0)
      posDef_hessianMatrix_quadTenObj_zero.isHermitian := by
  rw [satisfiesAdamBound_quadTenObj_iff (by norm_num)]
  norm_num

/-- Section V.A convergence witness (`α = 1/100`, `ε = 1/100`, `β₁ = 9/10`, `β₂ = 99/100`) for
`quadTenObj`, jointly inhabiting Corollary III.4, Corollary III.5, Corollary III.6, and upstream
`Optimization.adamFeedback`. -/
theorem quadTenObj_converges_witness :
    let α : ℝ := 1 / 100
    let ε : ℝ := 1 / 100
    let β₁ : ℝ := 9 / 10
    let β₂ : ℝ := 99 / 100
    let cfg : Optimization.AdamParams :=
      { lr := α, beta1 := β₁, beta2 := β₂, eps := ε }
    Dynamics.IsNonautoLocallyExpStablePt (adamSystem α ε β₁ β₂ quadTenObj) (threeBlock 0 0 0) ∧
      (∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ w₀ : EuclideanSpace ℝ (Fin 1), ‖w₀ - 0‖ < δ →
          (∀ t : ℕ, ‖adamInitOrbit α ε β₁ β₂ quadTenObj w₀ t - threeBlock 0 0 0‖ ≤
            K * c ^ t * ‖w₀ - 0‖) ∧
          Tendsto (fun t : ℕ ↦ adamInitOrbit α ε β₁ β₂ quadTenObj w₀ t)
            atTop (𝓝 (threeBlock 0 0 0)) ∧
          Tendsto (fun t : ℕ ↦ block3 (adamInitOrbit α ε β₁ β₂ quadTenObj w₀ t))
            atTop (𝓝 0)) ∧
      ((∀ w : EuclideanSpace ℝ (Fin 1), w ≠ 0 → quadTenObj 0 < quadTenObj w) ∧
        Dynamics.IsLocallyExpStablePt (origAdamAutonomous α ε β₁ β₂ quadTenObj)
          (threeBlock 0 0 0)) ∧
      ((∀ w : EuclideanSpace ℝ (Fin 1), w ≠ 0 → quadTenObj 0 < quadTenObj w) ∧
        Dynamics.IsNonautoLocallyExpStablePt (origAdamSystem α ε β₁ β₂ quadTenObj)
          (threeBlock 0 0 0)) ∧
      (∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ w₀ : EuclideanSpace ℝ (Fin 1), ‖w₀ - 0‖ < δ →
          (∀ t : ℕ,
            ‖(WithLp.toLp 2 (Optimization.adamFeedback cfg
                (fun w ↦ (∇ quadTenObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params :
                EuclideanSpace ℝ (Fin 1)) - 0‖ ≤ K * c ^ t * ‖w₀ - 0‖) ∧
          Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
              (fun w ↦ (∇ quadTenObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params)
            atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1)).ofLp) ∧
          Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
              (fun w ↦ (∇ quadTenObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).firstMoment)
            atTop (𝓝 0) ∧
          Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
              (fun w ↦ (∇ quadTenObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).secondMoment)
            atTop (𝓝 0)) := by
  intro α ε β₁ β₂ cfg
  obtain ⟨hα, hε, hβ₁0, hβ₁1, hβ₂0, hβ₂1⟩ :
      0 < α ∧ 0 < ε ∧ 0 ≤ β₁ ∧ β₁ < 1 ∧ 0 ≤ β₂ ∧ β₂ < 1 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hf2 : ContDiffAt ℝ 2 quadTenObj 0 := contDiff_quadTenObj.contDiffAt.of_le (by norm_num)
  have hcrit : ∇ quadTenObj 0 = 0 := by simp
  have hH := posDef_hessianMatrix_quadTenObj_zero
  have hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix quadTenObj 0) hH.isHermitian :=
    (satisfiesAdamBound_quadTenObj_iff hε).mpr (by norm_num)
  have hcfg : cfg.IsAdmissible := by rw [Optimization.AdamParams.isAdmissible_iff]; norm_num
  exact ⟨isNonautoLocallyExpStablePt_adamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hbound,
    tendsto_adamInitOrbit_of_near hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hbound,
    isLocallyExpStablePt_origAdamAutonomous_of_strictConvexOn hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1
      strictConvexOn_quadTenObj isMinOn_quadTenObj_zero hf2 hH hbound,
    isNonautoLocallyExpStablePt_origAdamSystem_of_strictConvexOn hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1
      strictConvexOn_quadTenObj isMinOn_quadTenObj_zero hf2 hH hbound,
    tendsto_adamFeedback_of_near hcfg hf2 hcrit hH hbound⟩

end SectionVA

/-! ### Part 2: Section V.B Experiments 1 & 2 Nonconvex Quartic `quarticObj` -/

section SectionVBQuartic

/-- Section V.B Experiments 1 and 2 nonconvex quartic `w ↦ (w 0)^4 + (w 0)^3` (L1209). -/
noncomputable def quarticObj (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (w 0) ^ 4 + (w 0) ^ 3

theorem quarticObj_def (w : EuclideanSpace ℝ (Fin 1)) :
    quarticObj w = (w 0) ^ 4 + (w 0) ^ 3 := by rfl

@[simp, grind =]
theorem quarticObj_apply (w : EuclideanSpace ℝ (Fin 1)) :
    quarticObj w = (w 0) ^ 4 + (w 0) ^ 3 := by rfl

/-- Unique global minimizer `w_* = -(3 / 4)` of `quarticObj`. -/
noncomputable def quarticMinPt : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-(3 / 4 : ℝ)]

theorem quarticMinPt_def :
    quarticMinPt = WithLp.toLp 2 ![-(3 / 4 : ℝ)] := by rfl

@[simp, grind =]
theorem quarticMinPt_apply (i : Fin 1) : quarticMinPt i = -(3 / 4 : ℝ) := by
  fin_cases i
  rfl

/-- `quarticObj` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_quarticObj : ContDiff ℝ ⊤ quarticObj := by
  rw [show quarticObj = fun w : EuclideanSpace ℝ (Fin 1) ↦ (w 0) ^ 4 + (w 0) ^ 3 from
    funext quarticObj_def]
  have hp : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) :=
    contDiff_piLp_apply (p := 2)
  exact (hp.pow 4).add (hp.pow 3)

/-- `quarticMinPt` is a global minimizer of `quarticObj` on `ℝ^1`. -/
theorem isMinOn_quarticObj : IsMinOn quarticObj Set.univ quarticMinPt := by
  intro w _
  change quarticObj quarticMinPt ≤ quarticObj w
  have hid : quarticObj w - quarticObj quarticMinPt =
      (w 0 + 3 / 4) ^ 2 * ((w 0 - 1 / 4) ^ 2 + 1 / 8) := by
    simp only [quarticObj_apply, quarticMinPt_apply]
    ring
  have hnn : 0 ≤ (w 0 + 3 / 4) ^ 2 * ((w 0 - 1 / 4) ^ 2 + 1 / 8) := by positivity
  linarith

/-- `quarticMinPt` is a local minimizer of `quarticObj`. -/
theorem isLocalMin_quarticObj : IsLocalMin quarticObj quarticMinPt :=
  Filter.Eventually.of_forall fun w ↦ isMinOn_quarticObj (Set.mem_univ w)

/-- `quarticObj` is not convex on `ℝ^1`. -/
theorem not_convexOn_quarticObj : ¬ ConvexOn ℝ Set.univ quarticObj := by
  intro hconv
  let w₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(1 / 2 : ℝ)]
  let w₂ : EuclideanSpace ℝ (Fin 1) := 0
  have hle := hconv.2 (Set.mem_univ w₁) (Set.mem_univ w₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [quarticObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply, w₁, w₂, Matrix.cons_val_fin_one] at hle
  norm_num at hle

/-- Exact gradient of `quarticObj` at `w`: `(4 (w 0)^3 + 3 (w 0)^2) e₀`. -/
@[simp, grind =]
theorem gradient_quarticObj (w : EuclideanSpace ℝ (Fin 1)) :
    ∇ quarticObj w = WithLp.toLp 2 ![4 * (w 0) ^ 3 + 3 * (w 0) ^ 2] := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 4 + t ^ 3)
      (4 * (w 0) ^ 3 + 3 * (w 0) ^ 2) (w 0) :=
    ((hasDerivAt_pow 4 (w 0)).add (hasDerivAt_pow 3 (w 0))).congr_deriv (by norm_num)
  have hfd : HasFDerivAt quarticObj
      ((4 * (w 0) ^ 3 + 3 * (w 0) ^ 2) • coordCLM 0) w := by
    have hcomp := hd.comp_hasFDerivAt w (coordCLM (n := 1) 0).hasFDerivAt
    exact hcomp.congr_fderiv (by ext v; simp [coordCLM_apply])
  refine gradient_eq_of_hasFDerivAt_sum hfd fun v ↦ ?_
  simp [coordCLM_apply]

/-- `quarticMinPt` is a critical point of `quarticObj`. -/
theorem gradient_quarticObj_minPt : ∇ quarticObj quarticMinPt = 0 := by
  rw [gradient_quarticObj]
  ext i
  fin_cases i
  simp
  norm_num

/-- The Hessian matrix of `quarticObj` at `quarticMinPt` is `diag(9 / 4)`. -/
theorem hessianMatrix_quarticObj_minPt :
    hessianMatrix quarticObj quarticMinPt = Matrix.diagonal fun _ : Fin 1 ↦ (9 / 4 : ℝ) := by
  let H : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (9 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hd : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 + 3 * t ^ 2) (9 / 4 : ℝ) (quarticMinPt 0) := by
    have h1 := ((hasDerivAt_pow 3 (quarticMinPt 0)).const_mul 4).add
      ((hasDerivAt_pow 2 (quarticMinPt 0)).const_mul 3)
    convert h1 using 1
    simp
    norm_num
  have hcomp := hd.comp_hasFDerivAt quarticMinPt (coordCLM (n := 1) 0).hasFDerivAt
  have hgrad_fd : HasFDerivAt (∇ quarticObj) H quarticMinPt := by
    have hvec : HasFDerivAt (∇ quarticObj)
        (((9 / 4 : ℝ) • coordCLM (n := 1) 0).smulRight (WithLp.toLp 2 ![(1 : ℝ)]))
        quarticMinPt :=
      (hcomp.smul_const (WithLp.toLp 2 ![(1 : ℝ)])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by
          ext i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          simp [coordCLM_apply])
    refine hvec.congr_fderiv ?_
    ext v i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp [H, coordCLM_apply]
  have hHessOp : TauCeti.hessianOperator quarticObj quarticMinPt = H := by
    rw [← TauCeti.fderiv_gradient, hgrad_fd.fderiv]
  ext i j
  fin_cases i; fin_cases j
  simp [hessianMatrix_apply, hHessOp, H, EuclideanSpace.single]

/-- The Hessian matrix of `quarticObj` at `quarticMinPt` is positive definite. -/
theorem posDef_hessianMatrix_quarticObj_minPt :
    (hessianMatrix quarticObj quarticMinPt).PosDef := by
  rw [hessianMatrix_quarticObj_minPt, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_diagonal _, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec_diagonal]
  rw [show x 0 * ((9 / 4 : ℝ) * x 0) = (9 / 4 : ℝ) * (x 0) ^ 2 by ring]
  exact mul_pos (by norm_num) (sq_pos_iff.mpr hx0)

/-- The unique eigenvalue of `hessianMatrix quarticObj quarticMinPt` is `9 / 4`. -/
theorem eigenvalues_hessianMatrix_quarticObj_minPt (i : Fin 1) :
    posDef_hessianMatrix_quarticObj_minPt.isHermitian.eigenvalues i = 9 / 4 := by
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have h1 := posDef_hessianMatrix_quarticObj_minPt.isHermitian.det_eq_prod_eigenvalues
  simp only [Fin.prod_univ_one, RCLike.ofReal_real_eq_id, id_eq] at h1
  rw [← h1, hessianMatrix_quarticObj_minPt, Matrix.det_diagonal, Fin.prod_univ_one]

/-- Exact characterization of `SatisfiesAdamBound` at `(quarticObj, quarticMinPt)`. -/
theorem satisfiesAdamBound_quarticObj_iff (α ε β₁ : ℝ) :
    SatisfiesAdamBound α ε β₁ (hessianMatrix quarticObj quarticMinPt)
        posDef_hessianMatrix_quarticObj_minPt.isHermitian ↔
      (α / ε) * (9 / 4) * (1 - β₁) < 2 * β₁ + 2 := by
  rw [satisfiesAdamBound_iff]
  constructor
  · intro h
    simpa [eigenvalues_hessianMatrix_quarticObj_minPt 0] using h 0
  · intro h i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rwa [eigenvalues_hessianMatrix_quarticObj_minPt 0]

/-- Section V.B Experiment 1 witness (`α = 1/1000`, `ε = 1/1000`, `β₁ = 1/2`, `β₂ = 1/10`) on the
nonconvex objective `quarticObj` at `quarticMinPt`, where `(α/ε)(9/4)(1 - β₁) = 9/8 < 3`. Also
witnesses `sgdStep`, `rmsPropStep` (with `ε_rms = 1/100` from Exp 2 / Appendix), `adaDeltaStep`,
and `adaGradStep` non-attractivity. -/
theorem quarticObj_converges_exp1_witness :
    let α : ℝ := 1 / 1000
    let ε : ℝ := 1 / 1000
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 10
    let cfg : Optimization.AdamParams :=
      { lr := α, beta1 := β₁, beta2 := β₂, eps := ε }
    Dynamics.IsDiscreteAttractingPt (adamAutonomous α ε β₁ β₂ quarticObj)
        (threeBlock 0 0 quarticMinPt) ∧
      Dynamics.IsNonautoLocallyExpStablePt (adamSystem α ε β₁ β₂ quarticObj)
        (threeBlock 0 0 quarticMinPt) ∧
      (∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ w₀ : EuclideanSpace ℝ (Fin 1), ‖w₀ - quarticMinPt‖ < δ →
          (∀ t : ℕ, ‖adamInitOrbit α ε β₁ β₂ quarticObj w₀ t - threeBlock 0 0 quarticMinPt‖ ≤
            K * c ^ t * ‖w₀ - quarticMinPt‖) ∧
          Tendsto (fun t : ℕ ↦ adamInitOrbit α ε β₁ β₂ quarticObj w₀ t)
            atTop (𝓝 (threeBlock 0 0 quarticMinPt)) ∧
          Tendsto (fun t : ℕ ↦ block3 (adamInitOrbit α ε β₁ β₂ quarticObj w₀ t))
            atTop (𝓝 quarticMinPt)) ∧
      Dynamics.IsLocallyExpStablePt (origAdamAutonomous α ε β₁ β₂ quarticObj)
        (threeBlock 0 0 quarticMinPt) ∧
      Dynamics.IsNonautoLocallyExpStablePt (origAdamSystem α ε β₁ β₂ quarticObj)
        (threeBlock 0 0 quarticMinPt) ∧
      (∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ w₀ : EuclideanSpace ℝ (Fin 1), ‖w₀ - quarticMinPt‖ < δ →
          (∀ t : ℕ,
            ‖(WithLp.toLp 2 (Optimization.adamFeedback cfg
                (fun w ↦ (∇ quarticObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params :
                EuclideanSpace ℝ (Fin 1)) - quarticMinPt‖ ≤
              K * c ^ t * ‖w₀ - quarticMinPt‖) ∧
          Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
              (fun w ↦ (∇ quarticObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params)
            atTop (𝓝 quarticMinPt.ofLp) ∧
          Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
              (fun w ↦ (∇ quarticObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).firstMoment)
            atTop (𝓝 0) ∧
          Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
              (fun w ↦ (∇ quarticObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).secondMoment)
            atTop (𝓝 0)) ∧
      Dynamics.IsLocallyExpStablePt (sgdStep α quarticObj) quarticMinPt ∧
      Dynamics.IsLocallyExpStablePt (rmsPropStep α (1 / 100) β₂ quarticObj)
        (twoBlock 0 quarticMinPt) ∧
      Dynamics.IsLocallyExpStablePt (adaDeltaStep α ε β₂ quarticObj)
        (threeBlock 0 0 quarticMinPt) ∧
      ¬ Dynamics.IsLocallyAttractivePt (adaGradStep α ε quarticObj)
        (twoBlock 0 quarticMinPt) := by
  intro α ε β₁ β₂ cfg
  obtain ⟨hα, hε, hβ₁0, hβ₁1, hβ₂0, hβ₂1⟩ := exp_adam_bounds
  have hf2 : ContDiffAt ℝ 2 quarticObj quarticMinPt :=
    contDiff_quarticObj.contDiffAt.of_le (by norm_num)
  have hcrit := gradient_quarticObj_minPt
  have hmin := isLocalMin_quarticObj
  have hH := posDef_hessianMatrix_quarticObj_minPt
  have hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix quarticObj quarticMinPt)
      hH.isHermitian := (satisfiesAdamBound_quarticObj_iff α ε β₁).mpr (by norm_num)
  have hcfg : cfg.IsAdmissible := by rw [Optimization.AdamParams.isAdmissible_iff]; norm_num
  have hsup_gd : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α := by
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
    rw [eigenvalues_hessianMatrix_quarticObj_minPt i]; norm_num
  have hsup_rms : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues <
      2 * (1 / 100 : ℝ) / α := by
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
    rw [eigenvalues_hessianMatrix_quarticObj_minPt i]; norm_num
  exact ⟨isDiscreteAttractingPt_adamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hbound,
    isNonautoLocallyExpStablePt_adamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hbound,
    tendsto_adamInitOrbit_of_near hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hbound,
    isLocallyExpStablePt_origAdamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hbound,
    isNonautoLocallyExpStablePt_origAdamSystem hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hbound,
    tendsto_adamFeedback_of_near hcfg hf2 hcrit hH hbound,
    isLocallyExpStablePt_sgdStep_of_isLocalMin_of_sup' hα hf2 hmin hH hsup_gd,
    isLocallyExpStablePt_rmsPropStep_of_isLocalMin_of_sup' hα (by norm_num) hβ₂0 hβ₂1
      hf2 hmin hH hsup_rms,
    isLocallyExpStablePt_adaDeltaStep_of_isLocalMin_of_sup' hε.ne' hα hβ₂0 hβ₂1
      hf2 hmin hH hsup_gd,
    not_isLocallyAttractivePt_adaGradStep_zero α ε hcrit⟩

end SectionVBQuartic

/-! ### Part 3: Section V.B Experiment 3 (`n = 2`) and Joint Non-Vacuity Theorem -/

section SectionVBTwoDim

/-- Section V.B Experiment 3 two-dimensional non-quadratic objective
`(w₀, w₁) ↦ (w₀ + 2)^2 (w₁ + 1)^2 + (w₀ + 2)^2 + 0.1 (w₁ + 1)^2` (L1209). -/
noncomputable def twoDimExpObj (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (w 0 + 2) ^ 2 * (w 1 + 1) ^ 2 + (w 0 + 2) ^ 2 + (1 / 10 : ℝ) * (w 1 + 1) ^ 2

theorem twoDimExpObj_def (w : EuclideanSpace ℝ (Fin 2)) :
    twoDimExpObj w =
      (w 0 + 2) ^ 2 * (w 1 + 1) ^ 2 + (w 0 + 2) ^ 2 + (1 / 10 : ℝ) * (w 1 + 1) ^ 2 := by
  rfl

@[simp, grind =]
theorem twoDimExpObj_apply (w : EuclideanSpace ℝ (Fin 2)) :
    twoDimExpObj w =
      (w 0 + 2) ^ 2 * (w 1 + 1) ^ 2 + (w 0 + 2) ^ 2 + (1 / 10 : ℝ) * (w 1 + 1) ^ 2 := by
  rfl

/-- Unique global minimizer `w_* = (-2, -1)` of `twoDimExpObj`. -/
noncomputable def twoDimMinPt : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(2 : ℝ), -(1 : ℝ)]

theorem twoDimMinPt_def :
    twoDimMinPt = WithLp.toLp 2 ![-(2 : ℝ), -(1 : ℝ)] := by rfl

@[simp, grind =]
theorem twoDimMinPt_zero : twoDimMinPt 0 = -2 := by rfl

@[simp, grind =]
theorem twoDimMinPt_one : twoDimMinPt 1 = -1 := by rfl

/-- `twoDimExpObj` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_twoDimExpObj : ContDiff ℝ ⊤ twoDimExpObj := by
  rw [show twoDimExpObj = fun w : EuclideanSpace ℝ (Fin 2) ↦
      (w 0 + 2) ^ 2 * (w 1 + 1) ^ 2 + (w 0 + 2) ^ 2 + (1 / 10 : ℝ) * (w 1 + 1) ^ 2 from
    funext twoDimExpObj_def]
  have h0 : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 + 2) :=
    (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).add contDiff_const
  have h1 : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 + 1) :=
    (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).add contDiff_const
  exact (((h0.pow 2).mul (h1.pow 2)).add (h0.pow 2)).add (contDiff_const.mul (h1.pow 2))

/-- `twoDimMinPt` is a global minimizer of `twoDimExpObj` on `ℝ^2`. -/
theorem isMinOn_twoDimExpObj : IsMinOn twoDimExpObj Set.univ twoDimMinPt := by
  intro w _
  change twoDimExpObj twoDimMinPt ≤ twoDimExpObj w
  have h0 : twoDimExpObj twoDimMinPt = 0 := by simp [twoDimExpObj_apply]
  rw [h0, twoDimExpObj_apply]
  positivity

/-- `twoDimMinPt` is a local minimizer of `twoDimExpObj`. -/
theorem isLocalMin_twoDimExpObj : IsLocalMin twoDimExpObj twoDimMinPt :=
  Filter.Eventually.of_forall fun w ↦ isMinOn_twoDimExpObj (Set.mem_univ w)

/-- Exact gradient of `twoDimExpObj` at `w`. -/
@[simp, grind =]
theorem gradient_twoDimExpObj (w : EuclideanSpace ℝ (Fin 2)) :
    ∇ twoDimExpObj w =
      WithLp.toLp 2
        ![2 * (w 0 + 2) * ((w 1 + 1) ^ 2 + 1),
          (w 1 + 1) * (2 * (w 0 + 2) ^ 2 + 1 / 5)] := by
  have hp0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 + 2)
      (coordCLM (n := 2) 0) w :=
    (coordCLM (n := 2) 0).hasFDerivAt.add_const 2
  have hp1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 + 1)
      (coordCLM (n := 2) 1) w :=
    (coordCLM (n := 2) 1).hasFDerivAt.add_const 1
  have hsq0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 + 2) ^ 2)
      ((2 * (w 0 + 2)) • coordCLM (n := 2) 0) w := by
    have hd := (hasDerivAt_pow 2 (w 0 + 2)).comp_hasFDerivAt w hp0
    exact hd.congr_fderiv (by ext v; simp [coordCLM_apply])
  have hsq1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 1 + 1) ^ 2)
      ((2 * (w 1 + 1)) • coordCLM (n := 2) 1) w := by
    have hd := (hasDerivAt_pow 2 (w 1 + 1)).comp_hasFDerivAt w hp1
    exact hd.congr_fderiv (by ext v; simp [coordCLM_apply])
  have hfd := ((hsq0.mul hsq1).add hsq0).add (hsq1.const_mul (1 / 10 : ℝ))
  refine gradient_eq_of_hasFDerivAt_sum hfd fun v ↦ ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_apply, smul_apply, smul_eq_mul, coordCLM_apply]
  ring

/-- `twoDimMinPt` is a critical point of `twoDimExpObj`. -/
theorem gradient_twoDimExpObj_minPt : ∇ twoDimExpObj twoDimMinPt = 0 := by
  rw [gradient_twoDimExpObj]
  ext i
  fin_cases i <;> simp

/-- The Hessian matrix of `twoDimExpObj` at `twoDimMinPt` is `diag(2, 1 / 5)`. -/
theorem hessianMatrix_twoDimExpObj_minPt :
    hessianMatrix twoDimExpObj twoDimMinPt = Matrix.diagonal ![2, 1 / 5] := by
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![2 * v 0, (1 / 5 : ℝ) * v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have ha0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * (w 0 + 2))
      ((2 : ℝ) • coordCLM (n := 2) 0) twoDimMinPt :=
    ((coordCLM (n := 2) 0).hasFDerivAt.add_const 2).const_mul 2
  have hb0 : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1 + 1) ^ 2 + 1) twoDimMinPt :=
    (((coordCLM (n := 2) 1).differentiableAt.add_const 1).pow 2).add_const 1
  have hm0 := hasFDerivAt_mul_vanishing_left ha0 (by simp) hb0
  have ha1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 + 1)
      (coordCLM (n := 2) 1) twoDimMinPt :=
    (coordCLM (n := 2) 1).hasFDerivAt.add_const 1
  have hb1 : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * (w 0 + 2) ^ 2 + 1 / 5) twoDimMinPt :=
    ((((coordCLM (n := 2) 0).differentiableAt.add_const 2).pow 2).const_mul 2).add_const
      (1 / 5)
  have hm1 := hasFDerivAt_mul_vanishing_left ha1 (by simp) hb1
  have hgrad_fd : HasFDerivAt (∇ twoDimExpObj) H twoDimMinPt := by
    refine hasFDerivAt_euclidean fun i ↦ ?_
    by_cases hi : i = 0
    · subst hi
      have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ ∇ twoDimExpObj w 0) =
          fun w ↦ 2 * (w 0 + 2) * ((w 1 + 1) ^ 2 + 1) := by
        ext w; simp
      rw [hfun]
      exact hm0.congr_fderiv (by ext v; simp [H, coordCLM_apply])
    · have hi1 : i = 1 := Fin.eq_one_of_ne_zero i hi
      subst hi1
      have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ ∇ twoDimExpObj w 1) =
          fun w ↦ (w 1 + 1) * (2 * (w 0 + 2) ^ 2 + 1 / 5) := by
        ext w; simp
      rw [hfun]
      exact hm1.congr_fderiv (by ext v; simp [H, coordCLM_apply])
  have hHessOp : TauCeti.hessianOperator twoDimExpObj twoDimMinPt = H := by
    rw [← TauCeti.fderiv_gradient, hgrad_fd.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hessianMatrix_apply, hHessOp, H, EuclideanSpace.single]

/-- The Hessian matrix of `twoDimExpObj` at `twoDimMinPt` is positive definite. -/
theorem posDef_hessianMatrix_twoDimExpObj_minPt :
    (hessianMatrix twoDimExpObj twoDimMinPt).PosDef := by
  rw [hessianMatrix_twoDimExpObj_minPt, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_diagonal _, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    rw [not_or, not_ne_iff, not_ne_iff] at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hne with h0 | h1
  · have hpos : 0 < (x 0) ^ 2 := sq_pos_iff.mpr h0
    nlinarith [sq_nonneg (x 1)]
  · have hpos : 0 < (x 1) ^ 2 := sq_pos_iff.mpr h1
    nlinarith [sq_nonneg (x 0)]

/-- Every eigenvalue of `hessianMatrix twoDimExpObj twoDimMinPt` equals `2` or `1 / 5`. -/
theorem eigenvalues_hessianMatrix_twoDimExpObj_minPt_mem (i : Fin 2) :
    posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian.eigenvalues i = 2 ∨
      posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian.eigenvalues i = 1 / 5 := by
  let hH := posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian
  let v : Fin 2 → ℝ := (hH.eigenvectorBasis i).ofLp
  have hv_norm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v ≠ 0 := by
    intro h0
    have hvec : hH.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
    rw [hvec, norm_zero] at hv_norm
    norm_num at hv_norm
  have hv_mul : hessianMatrix twoDimExpObj twoDimMinPt *ᵥ v = hH.eigenvalues i • v := by
    simpa [v] using hH.mulVec_eigenvectorBasis i
  have h0 : 2 * v 0 = hH.eigenvalues i * v 0 := by
    have := congrFun hv_mul 0
    simpa [hessianMatrix_twoDimExpObj_minPt, Matrix.mulVec_diagonal] using this
  have h1 : (1 / 5 : ℝ) * v 1 = hH.eigenvalues i * v 1 := by
    have := congrFun hv_mul 1
    simpa [hessianMatrix_twoDimExpObj_minPt, Matrix.mulVec_diagonal] using this
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h0' ↦ hv_ne (funext fun j ↦ by fin_cases j <;> [exact hv0; exact h0'])
    exact Or.inr ((mul_right_cancel₀ hv1 h1).symm)
  · exact Or.inl ((mul_right_cancel₀ hv0 h0).symm)

/-- The maximum eigenvalue of `hessianMatrix twoDimExpObj twoDimMinPt` is `2`. -/
theorem sup'_eigenvalues_hessianMatrix_twoDimExpObj_minPt :
    Finset.univ.sup' Finset.univ_nonempty
        posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian.eigenvalues =
      2 := by
  let μ := posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian.eigenvalues
  have hle2 : ∀ i : Fin 2, μ i ≤ 2 := fun i ↦ by
    rcases eigenvalues_hessianMatrix_twoDimExpObj_minPt_mem i with h | h <;> linarith
  have hdet := posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian.det_eq_prod_eigenvalues
  simp only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id_eq] at hdet
  have hdet_mat : (hessianMatrix twoDimExpObj twoDimMinPt).det = 2 * (1 / 5 : ℝ) := by
    rw [hessianMatrix_twoDimExpObj_minPt, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  rw [hdet_mat] at hdet
  have h2_mem : μ 0 = 2 ∨ μ 1 = 2 := by
    rcases eigenvalues_hessianMatrix_twoDimExpObj_minPt_mem 0 with h0 | h0
    · exact Or.inl h0
    · rcases eigenvalues_hessianMatrix_twoDimExpObj_minPt_mem 1 with h1 | h1
      · exact Or.inr h1
      · exfalso
        have hmul : μ 0 * μ 1 = 2 * (1 / 5 : ℝ) := hdet.symm
        dsimp only [μ] at hmul
        rw [h0, h1] at hmul
        norm_num at hmul
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hle2 i) ?_
  rcases h2_mem with h0 | h1
  · exact h0.symm.trans_le (Finset.le_sup' μ (Finset.mem_univ 0))
  · exact h1.symm.trans_le (Finset.le_sup' μ (Finset.mem_univ 1))

/-- **Joint Non-Vacuity Theorem (Section V.B Experiment 3, `n = 2`)**: on the non-quadratic
objective `twoDimExpObj` at `twoDimMinPt = (-2, -1)`, with `α = 1/1000`, `ε = 1/1000`, `β₁ = 1/2`,
`β₂ = 1/10` (and Section IV parameters `α_gd = 1/10`, `α_rms = 1/100`, `ε_rms = 1/10`,
`α_ad = 1/10`), all hypotheses and conclusions of Theorem II.1, Lemma B.3, Theorems III.2–III.3,
Corollaries III.4–III.6, upstream `Optimization.adamFeedback`, and Section IV (`sgdStep`,
`rmsPropStep`, `adaDeltaStep`, and `adaGradStep` nonhyperbolicity / non-attractivity) are jointly
satisfied. -/
theorem twoDimExpObj_joint_nonvacuity :
    let α : ℝ := 1 / 1000
    let ε : ℝ := 1 / 1000
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 10
    let α_gd : ℝ := 1 / 10
    let α_rms : ℝ := 1 / 100
    let ε_rms : ℝ := 1 / 10
    let α_ad : ℝ := 1 / 10
    let cfg : Optimization.AdamParams :=
      { lr := α, beta1 := β₁, beta2 := β₂, eps := ε }
    Dynamics.IsDiscreteAttractingPt (adamAutonomous α ε β₁ β₂ twoDimExpObj)
        (threeBlock 0 0 twoDimMinPt) ∧
      spectralRadius ℂ
        ((adamEqJacobianMatrix α ε β₁ β₂
          (hessianMatrix twoDimExpObj twoDimMinPt)).map Complex.ofRealHom) < 1 ∧
      (∀ z : ℂ,
        z ∈ Dynamics.complexifiedSpectrum
            (fderiv ℝ (adamAutonomous α ε β₁ β₂ twoDimExpObj)
              (threeBlock 0 0 twoDimMinPt)).toLinearMap ↔
          z = (1 / 10 : ℂ) ∨
            z ^ 2 - (1 / 2 : ℂ) * z + (1 / 2 : ℂ) = 0 ∨
            z ^ 2 - (7 / 5 : ℂ) * z + (1 / 2 : ℂ) = 0) ∧
      Dynamics.IsNonautoLocallyExpStablePt (adamSystem α ε β₁ β₂ twoDimExpObj)
        (threeBlock 0 0 twoDimMinPt) ∧
      (∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ w₀ : EuclideanSpace ℝ (Fin 2), ‖w₀ - twoDimMinPt‖ < δ →
          (∀ t : ℕ, ‖adamInitOrbit α ε β₁ β₂ twoDimExpObj w₀ t - threeBlock 0 0 twoDimMinPt‖ ≤
            K * c ^ t * ‖w₀ - twoDimMinPt‖) ∧
          Tendsto (fun t : ℕ ↦ adamInitOrbit α ε β₁ β₂ twoDimExpObj w₀ t)
            atTop (𝓝 (threeBlock 0 0 twoDimMinPt)) ∧
          Tendsto (fun t : ℕ ↦ block3 (adamInitOrbit α ε β₁ β₂ twoDimExpObj w₀ t))
            atTop (𝓝 twoDimMinPt)) ∧
      Dynamics.IsLocallyExpStablePt (origAdamAutonomous α ε β₁ β₂ twoDimExpObj)
        (threeBlock 0 0 twoDimMinPt) ∧
      (∃ δ > 0, ∀ x₀, ‖x₀ - threeBlock 0 0 twoDimMinPt‖ < δ →
        Tendsto (fun t : ℕ ↦ (origAdamAutonomous α ε β₁ β₂ twoDimExpObj)^[t] x₀)
          atTop (𝓝 (threeBlock 0 0 twoDimMinPt))) ∧
      Dynamics.IsNonautoLocallyExpStablePt (origAdamSystem α ε β₁ β₂ twoDimExpObj)
        (threeBlock 0 0 twoDimMinPt) ∧
      (∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ w₀ : EuclideanSpace ℝ (Fin 2), ‖w₀ - twoDimMinPt‖ < δ →
          (∀ t : ℕ, ‖origAdamInitOrbit α ε β₁ β₂ twoDimExpObj w₀ t -
              threeBlock 0 0 twoDimMinPt‖ ≤ K * c ^ t * ‖w₀ - twoDimMinPt‖) ∧
          Tendsto (fun t : ℕ ↦ origAdamInitOrbit α ε β₁ β₂ twoDimExpObj w₀ t)
            atTop (𝓝 (threeBlock 0 0 twoDimMinPt)) ∧
          Tendsto (fun t : ℕ ↦ block3 (origAdamInitOrbit α ε β₁ β₂ twoDimExpObj w₀ t))
            atTop (𝓝 twoDimMinPt)) ∧
      (∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ w₀ : EuclideanSpace ℝ (Fin 2), ‖w₀ - twoDimMinPt‖ < δ →
          (∀ t : ℕ,
            ‖(WithLp.toLp 2 (Optimization.adamFeedback cfg
                (fun w ↦ (∇ twoDimExpObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params :
                EuclideanSpace ℝ (Fin 2)) - twoDimMinPt‖ ≤
              K * c ^ t * ‖w₀ - twoDimMinPt‖) ∧
          Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
              (fun w ↦ (∇ twoDimExpObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).params)
            atTop (𝓝 twoDimMinPt.ofLp) ∧
          Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
              (fun w ↦ (∇ twoDimExpObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).firstMoment)
            atTop (𝓝 0) ∧
          Tendsto (fun t : ℕ ↦ (Optimization.adamFeedback cfg
              (fun w ↦ (∇ twoDimExpObj (WithLp.toLp 2 w)).ofLp) t w₀.ofLp).secondMoment)
            atTop (𝓝 0)) ∧
      Dynamics.IsLocallyExpStablePt (sgdStep α_gd twoDimExpObj) twoDimMinPt ∧
      Dynamics.IsLocallyExpStablePt (rmsPropStep α_rms ε_rms β₂ twoDimExpObj)
        (twoBlock 0 twoDimMinPt) ∧
      Dynamics.IsLocallyExpStablePt (adaDeltaStep α_ad ε β₂ twoDimExpObj)
        (threeBlock 0 0 twoDimMinPt) ∧
      Dynamics.IsDiscreteNonhyperbolicPt (adaGradStep α_gd ε twoDimExpObj)
        (twoBlock 0 twoDimMinPt) ∧
      ¬ Dynamics.IsLocallyAttractivePt (adaGradStep α_gd ε twoDimExpObj)
        (twoBlock 0 twoDimMinPt) ∧
      (Dynamics.IsLocallyExpStablePt (adamAutonomous α ε β₁ β₂ twoDimExpObj)
          (threeBlock 0 0 twoDimMinPt) ∧
        Dynamics.IsAsymptoticallyStablePt (adamAutonomous α ε β₁ β₂ twoDimExpObj)
          (threeBlock 0 0 twoDimMinPt)) ∧
      (∃ r > 0, ∃ C > 0, ∀ w ∈ Metric.ball twoDimMinPt r,
        C * ‖w - twoDimMinPt‖ ≤ ‖∇ twoDimExpObj w‖) := by
  intro α ε β₁ β₂ α_gd α_rms ε_rms α_ad cfg
  obtain ⟨hα, hε, hβ₁0, hβ₁1, hβ₂0, hβ₂1⟩ := exp_adam_bounds
  have hf2 : ContDiffAt ℝ 2 twoDimExpObj twoDimMinPt :=
    contDiff_twoDimExpObj.contDiffAt.of_le (by norm_num)
  have hcrit := gradient_twoDimExpObj_minPt
  have hmin := isLocalMin_twoDimExpObj
  have hH := posDef_hessianMatrix_twoDimExpObj_minPt
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues = 2 :=
    sup'_eigenvalues_hessianMatrix_twoDimExpObj_minPt
  have hsup_adam :
      (α / ε) * (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
        (1 - β₁) < 2 * β₁ + 2 := by
    rw [hsup_eq]; norm_num
  have hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix twoDimExpObj twoDimMinPt)
      hH.isHermitian := (satisfiesAdamBound_iff_sup' hH.isHermitian hα hε hβ₁1).mpr hsup_adam
  have hcfg : cfg.IsAdmissible := by rw [Optimization.AdamParams.isAdmissible_iff]; norm_num
  have hsup_cfg :
      (cfg.lr / cfg.eps) *
        (Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues) *
        (1 - cfg.beta1) < 2 * cfg.beta1 + 2 := by
    rw [hsup_eq]; norm_num
  have hsup_gd :
      Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α_gd := by
    rw [hsup_eq]; norm_num
  have hsup_rms :
      Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 * ε_rms / α_rms := by
    rw [hsup_eq]; norm_num
  have hsup_ad :
      Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α_ad := by
    rw [hsup_eq]; norm_num
  have hatt := isDiscreteAttractingPt_adamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hbound
  have hC1 := contDiffAt_adamAutonomous_zero_zero α ε β₁ β₂ hf2 hcrit hε.ne'
  have hspec : ∀ z : ℂ,
      z ∈ Dynamics.complexifiedSpectrum
          (fderiv ℝ (adamAutonomous α ε β₁ β₂ twoDimExpObj)
            (threeBlock 0 0 twoDimMinPt)).toLinearMap ↔
        z = (1 / 10 : ℂ) ∨
          z ^ 2 - (1 / 2 : ℂ) * z + (1 / 2 : ℂ) = 0 ∨
          z ^ 2 - (7 / 5 : ℂ) * z + (1 / 2 : ℂ) = 0 := fun z ↦ by
    rw [complexifiedSpectrum_adamAutonomous_zero_zero_of_pos α ε β₁ β₂ hf2 hcrit hε z]
    have hdet := (isHermitian_hessianMatrix hf2).det_eq_prod_eigenvalues
    simp only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id_eq] at hdet
    have hdet_mat : (hessianMatrix twoDimExpObj twoDimMinPt).det = 2 * (1 / 5 : ℝ) := by
      rw [hessianMatrix_twoDimExpObj_minPt, Matrix.det_diagonal, Fin.prod_univ_two]
      simp
    rw [hdet_mat] at hdet
    have heig : ((isHermitian_hessianMatrix hf2).eigenvalues 0 = 2 ∧
          (isHermitian_hessianMatrix hf2).eigenvalues 1 = 1 / 5) ∨
        ((isHermitian_hessianMatrix hf2).eigenvalues 0 = 1 / 5 ∧
          (isHermitian_hessianMatrix hf2).eigenvalues 1 = 2) := by
      rcases eigenvalues_hessianMatrix_twoDimExpObj_minPt_mem 0 with h0 | h0 <;>
        rcases eigenvalues_hessianMatrix_twoDimExpObj_minPt_mem 1 with h1 | h1
      · have hmul : posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian.eigenvalues 0 *
            posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian.eigenvalues 1 =
            2 * (1 / 5 : ℝ) := hdet.symm
        rw [h0, h1] at hmul; norm_num at hmul
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · have hmul : posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian.eigenvalues 0 *
            posDef_hessianMatrix_twoDimExpObj_minPt.isHermitian.eigenvalues 1 =
            2 * (1 / 5 : ℝ) := hdet.symm
        rw [h0, h1] at hmul; norm_num at hmul
    have hquad2 : ((β₁ + 1 - (α * 2 / ε) * (1 - β₁) : ℝ) : ℂ) = 1 / 2 := by
      dsimp [α, ε, β₁]; push_cast; norm_num
    have hquad5 : ((β₁ + 1 - (α * (1 / 5) / ε) * (1 - β₁) : ℝ) : ℂ) = 7 / 5 := by
      dsimp [α, ε, β₁]; push_cast; norm_num
    have hβ1c : (β₁ : ℂ) = 1 / 2 := by dsimp [β₁]; push_cast; norm_num
    have hβ2c : (β₂ : ℂ) = 1 / 10 := by dsimp [β₂]; push_cast; norm_num
    constructor
    · rintro (⟨_, rfl⟩ | ⟨i, hi⟩)
      · exact Or.inl hβ2c
      · by_cases hi0 : i = 0
        · subst hi0
          rcases heig with ⟨h0, _⟩ | ⟨h0, _⟩
          · rw [h0, hquad2, hβ1c] at hi; exact Or.inr (Or.inl hi)
          · rw [h0, hquad5, hβ1c] at hi; exact Or.inr (Or.inr hi)
        · have hi1 : i = 1 := Fin.eq_one_of_ne_zero i hi0
          subst hi1
          rcases heig with ⟨_, h1⟩ | ⟨_, h1⟩
          · rw [h1, hquad5, hβ1c] at hi; exact Or.inr (Or.inr hi)
          · rw [h1, hquad2, hβ1c] at hi; exact Or.inr (Or.inl hi)
    · rintro (rfl | hq2 | hq5)
      · exact Or.inl ⟨by decide, hβ2c.symm⟩
      · rcases heig with ⟨h0, _⟩ | ⟨_, h1⟩
        · exact Or.inr ⟨0, by rw [h0, hquad2, hβ1c]; exact hq2⟩
        · exact Or.inr ⟨1, by rw [h1, hquad2, hβ1c]; exact hq2⟩
      · rcases heig with ⟨_, h1⟩ | ⟨h0, _⟩
        · exact Or.inr ⟨1, by rw [h1, hquad5, hβ1c]; exact hq5⟩
        · exact Or.inr ⟨0, by rw [h0, hquad5, hβ1c]; exact hq5⟩
  exact ⟨hatt,
    spectralRadius_adamEqJacobian_lt_one hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hH hbound,
    hspec,
    isNonautoLocallyExpStablePt_adamSystem_of_isLocalMin_of_sup' hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hf2 hmin hH hsup_adam,
    tendsto_adamInitOrbit_of_near_of_sup' hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hsup_adam,
    isLocallyExpStablePt_origAdamAutonomous_of_sup' hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hf2 hcrit hH hsup_adam,
    tendsto_origAdamAutonomous_of_near hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hbound,
    isNonautoLocallyExpStablePt_origAdamSystem_of_sup' hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hf2 hcrit hH hsup_adam,
    tendsto_origAdamInitOrbit_of_near_of_sup' hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf2 hcrit hH hsup_adam,
    tendsto_adamFeedback_of_near_of_isLocalMin_of_sup' hcfg hf2 hmin hH hsup_cfg,
    isLocallyExpStablePt_sgdStep_of_isLocalMin_of_sup' (by norm_num) hf2 hmin hH hsup_gd,
    isLocallyExpStablePt_rmsPropStep_of_isLocalMin_of_sup' (by norm_num) (by norm_num) hβ₂0 hβ₂1
      hf2 hmin hH hsup_rms,
    isLocallyExpStablePt_adaDeltaStep_of_isLocalMin_of_sup' hε.ne' (by norm_num) hβ₂0 hβ₂1
      hf2 hmin hH hsup_ad,
    isDiscreteNonhyperbolicPt_adaGradStep_zero α_gd ε hf2 hcrit hε.ne',
    not_isLocallyAttractivePt_adaGradStep_zero α_gd ε hcrit,
    linearized_stability_attracting hatt hC1,
    gradient_lower_bound_near_nondegenerate_of_posDef hf2 hcrit hH⟩

end SectionVBTwoDim

end Papers.arxiv_2102_09804
