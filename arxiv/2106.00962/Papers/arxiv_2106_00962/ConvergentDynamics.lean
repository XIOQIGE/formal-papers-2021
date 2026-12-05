module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Convergent dynamics of
   optimal nonlinear damping control", arXiv:2106.00962 (v1), https://arxiv.org/abs/2106.00962.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00962.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef

/-!
# Convergent Dynamics of Non-Autonomous Nonlinear Systems (`arXiv:2106.00962v1`, Section 2.1)

Core formalization of Section 2.1 ("Convergent dynamics") of Michael Ruderman,
*Convergent dynamics of optimal nonlinear damping control* (`arXiv:2106.00962v1`), scoped inside
`namespace Papers.arxiv_2106_00962` under standard Lean axioms (`Automatica2021_mr_v1.tex`,
lines 134–235):

* **Eq. (1) & Mathlib bridges**: `IsIntegralCurve`/`IsIntegralCurveOn` equivalences and restriction.
* **Def. 1**: GAS norm decay and
  `not_forall_init_boundedNonautGlobalSolution_negId`, refuting global boundedness from arbitrary
  initial conditions (lines 155–157) for $\dot{x} = -x$.
* **Rmks. 1–2 & Eq. (3)**: uniqueness, asymptotic coalescence, strict pairwise contraction, and
  exponential convergence from pairwise contraction plus a bounded global solution.
* **Eq. (2) & Thm. 1 core**: `demidovichMatrix` / `demidovichQuadraticForm` calculus, segment
  monotonicity, Rayleigh bounds, pairwise contraction, local uniqueness on `Ico t₀ b` without global
  Lipschitz assumptions, ultimate boundedness on `Icc t₀ b` and `[t₀, ∞)`, and Krasovskii's theorem.
-/

public section

open Filter Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2106_00962

variable {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}

/-! ### 1. Solutions and Mathlib `IsIntegralCurve` bridges (Equation (1)) -/

/-- Equivalence between Mathlib's `IsIntegralCurve` and `IsNonautGlobalSolution`. -/
theorem isIntegralCurve_iff_isNonautGlobalSolution {x : ℝ → (Fin n → ℝ)} :
    IsIntegralCurve x (fun t y ↦ f y t) ↔ IsNonautGlobalSolution f x :=
  isNonautGlobalSolution_iff.symm

/-- Every forward solution on `[t₀, ∞)` is a Mathlib integral curve on `Ici t₀`. -/
theorem IsNonautForwardSolution.isIntegralCurveOn {t₀ : ℝ} {x : ℝ → (Fin n → ℝ)}
    (hx : IsNonautForwardSolution f t₀ x) : IsIntegralCurveOn x (fun t y ↦ f y t) (Ici t₀) :=
  fun t ht ↦ (isNonautForwardSolution_iff.mp hx t ht).hasDerivWithinAt

/-- Forward solutions on `[t₀, ∞)` are integral curves on `Ici t₀` differentiable at `t₀`. -/
theorem isNonautForwardSolution_iff_isIntegralCurveOn {t₀ : ℝ} {x : ℝ → (Fin n → ℝ)} :
    IsNonautForwardSolution f t₀ x ↔
      IsIntegralCurveOn x (fun t y ↦ f y t) (Ici t₀) ∧ HasDerivAt x (f (x t₀) t₀) t₀ := by
  refine ⟨fun hx ↦ ⟨hx.isIntegralCurveOn, isNonautForwardSolution_iff.mp hx t₀ le_rfl⟩, ?_⟩
  rintro ⟨hcurv, ht₀⟩
  rw [isNonautForwardSolution_iff]
  exact fun t ht ↦ ht.eq_or_lt.elim (fun h ↦ h ▸ ht₀) fun hlt ↦
    (hcurv t ht).hasDerivAt (Ici_mem_nhds hlt)

/-- Every global solution on `ℝ` restricts to a forward solution on `[t₀, ∞)`. -/
theorem IsNonautGlobalSolution.isNonautForwardSolution {x : ℝ → (Fin n → ℝ)}
    (hx : IsNonautGlobalSolution f x) (t₀ : ℝ) : IsNonautForwardSolution f t₀ x :=
  isNonautForwardSolution_iff.mpr fun t _ ↦ isNonautGlobalSolution_iff.mp hx t

/-- Monotonicity of `IsNonautForwardSolution` in the initial time `t₀ ≤ t₁`. -/
theorem IsNonautForwardSolution.mono {t₀ t₁ : ℝ} {x : ℝ → (Fin n → ℝ)}
    (hx : IsNonautForwardSolution f t₀ x) (h : t₀ ≤ t₁) : IsNonautForwardSolution f t₁ x :=
  isNonautForwardSolution_iff.mpr fun t ht ↦ isNonautForwardSolution_iff.mp hx t (h.trans ht)

/-! ### 2. Limit solutions and convergent systems (Definition 1) -/

/-- Norm decay `‖x t - x_bar t‖ → 0` as `t → +∞` when `x_bar` is globally asymptotically stable. -/
theorem tendsto_norm_sub_zero_of_isGloballyAsymptoticallyStableNonautSolution
    {x_bar : ℝ → (Fin n → ℝ)} (hgas : IsGloballyAsymptoticallyStableNonautSolution f x_bar)
    {t₀ : ℝ} {x : ℝ → (Fin n → ℝ)} (hx : IsNonautForwardSolution f t₀ x) :
    Tendsto (fun t ↦ ‖x t - x_bar t‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    ((isGloballyAsymptoticallyStableNonautSolution_iff.mp hgas).2 t₀ x hx)

/-! ### 3. Uniformly convergent systems and asymptotic coalescence (Remark 1) -/

/-- Every uniformly convergent system is a convergent system. -/
theorem isConvergentSystem_of_isUniformlyConvergentSystem (h : IsUniformlyConvergentSystem f) :
    IsConvergentSystem f := by
  rcases isUniformlyConvergentSystem_iff.mp h with ⟨x_bar, hx_bar, _⟩
  exact isConvergentSystem_iff.mpr ⟨x_bar, hx_bar⟩

/-- In a uniformly convergent system, any two bounded global solutions on `(-∞, ∞)` coincide. -/
theorem eq_of_isBoundedNonautGlobalSolution_of_isUniformlyConvergentSystem
    (h : IsUniformlyConvergentSystem f) {x₁ x₂ : ℝ → (Fin n → ℝ)}
    (hx₁ : IsBoundedNonautGlobalSolution f x₁) (hx₂ : IsBoundedNonautGlobalSolution f x₂) :
    x₁ = x₂ := by
  rcases isUniformlyConvergentSystem_iff.mp h with ⟨x_bar, _, huniq⟩
  rw [huniq x₁ hx₁, huniq x₂ hx₂]

/-- Uniqueness of the Demidovich limit solution in a uniformly convergent system (Remark 1). -/
theorem eq_of_isDemidovichLimitSolution_of_isUniformlyConvergentSystem
    (h : IsUniformlyConvergentSystem f) {x₁ x₂ : ℝ → (Fin n → ℝ)}
    (hx₁ : IsDemidovichLimitSolution f x₁) (hx₂ : IsDemidovichLimitSolution f x₂) :
    x₁ = x₂ :=
  eq_of_isBoundedNonautGlobalSolution_of_isUniformlyConvergentSystem h
    (isDemidovichLimitSolution_iff.mp hx₁).1 (isDemidovichLimitSolution_iff.mp hx₂).1

/-- Asymptotic coalescence of any bounded global solution with a Demidovich limit solution. -/
theorem tendsto_sub_zero_of_isDemidovichLimitSolution {x_bar x_tilde : ℝ → (Fin n → ℝ)}
    (hx_bar : IsDemidovichLimitSolution f x_bar)
    (hx_tilde : IsBoundedNonautGlobalSolution f x_tilde) :
    Tendsto (fun t ↦ x_tilde t - x_bar t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ x_bar t - x_tilde t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t ↦ x_tilde t - x_bar t) atTop (𝓝 0) :=
    (isGloballyAsymptoticallyStableNonautSolution_iff.mp
      (isDemidovichLimitSolution_iff.mp hx_bar).2).2 0 x_tilde
      ((isBoundedNonautGlobalSolution_iff.mp hx_tilde).1.isNonautForwardSolution 0)
  exact ⟨h1, by simpa only [neg_sub, neg_zero] using h1.neg⟩

/-- Norm coalescence of any bounded global solution with a Demidovich limit solution (Remark 1). -/
theorem tendsto_norm_sub_zero_of_isDemidovichLimitSolution {x_bar x_tilde : ℝ → (Fin n → ℝ)}
    (hx_bar : IsDemidovichLimitSolution f x_bar)
    (hx_tilde : IsBoundedNonautGlobalSolution f x_tilde) :
    Tendsto (fun t ↦ ‖x_tilde t - x_bar t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖x_bar t - x_tilde t‖) atTop (𝓝 0) := by
  have h := tendsto_sub_zero_of_isDemidovichLimitSolution hx_bar hx_tilde
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mp h.1, tendsto_zero_iff_norm_tendsto_zero.mp h.2⟩

/-- For any two Demidovich limit solutions `x_bar` and `x_tilde`, `‖x_bar t - x_tilde t‖ → 0`. -/
theorem tendsto_norm_sub_zero_of_isDemidovichLimitSolutions {x_bar x_tilde : ℝ → (Fin n → ℝ)}
    (hx_bar : IsDemidovichLimitSolution f x_bar) (hx_tilde : IsDemidovichLimitSolution f x_tilde) :
    Tendsto (fun t ↦ ‖x_bar t - x_tilde t‖) atTop (𝓝 0) :=
  (tendsto_norm_sub_zero_of_isDemidovichLimitSolution hx_bar
    (isDemidovichLimitSolution_iff.mp hx_tilde).1).2

/-! ### 4. Exponential convergence and pairwise exponential contraction (Remark 2, Eq. (3)) -/

section ExponentialConvergence

variable {α β : ℝ}

/-- Global exponential stability implies global asymptotic stability. -/
theorem isGloballyAsymptoticallyStable_of_isGloballyExponentiallyStable
    {x_bar : ℝ → (Fin n → ℝ)} (hges : IsGloballyExponentiallyStableNonautSolution f x_bar) :
    IsGloballyAsymptoticallyStableNonautSolution f x_bar := by
  rcases isGloballyExponentiallyStableNonautSolution_iff.mp hges with ⟨_, α, hα, β, hβ, hbound⟩
  rw [isGloballyAsymptoticallyStableNonautSolution_iff]
  refine ⟨fun ε hε ↦ ⟨ε / α, div_pos hε hα, fun t₀ x hx hinit t ht ↦ ?_⟩, fun t₀ x hx ↦ ?_⟩
  · have hexp_le : Real.exp (-β * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    have h2 : α * Real.exp (-β * (t - t₀)) * ‖x t₀ - x_bar t₀‖ ≤ α * ‖x t₀ - x_bar t₀‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le hα.le) (norm_nonneg _)
    have h3 : α * ‖x t₀ - x_bar t₀‖ < ε := by
      simpa [mul_div_cancel₀ ε hα.ne'] using mul_lt_mul_of_pos_left hinit hα
    exact lt_of_le_of_lt ((hbound t₀ x hx t ht).trans h2) h3
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlin : Tendsto (fun t : ℝ ↦ -β * (t - t₀)) atTop atBot :=
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) tendsto_id).comp
        (tendsto_id.atTop_add tendsto_const_nhds)
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop t₀).mono fun t ht ↦ hbound t₀ x hx t ht)
      (by simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul α).mul_const ‖x t₀ - x_bar t₀‖)

/-- Every exponentially convergent system is uniformly convergent. -/
theorem isUniformlyConvergentSystem_of_isExponentiallyConvergentSystem
    (h : IsExponentiallyConvergentSystem f) : IsUniformlyConvergentSystem f :=
  (isExponentiallyConvergentSystem_iff.mp h).1

/-- Every exponentially convergent system is convergent. -/
theorem isConvergentSystem_of_isExponentiallyConvergentSystem
    (h : IsExponentiallyConvergentSystem f) : IsConvergentSystem f :=
  isConvergentSystem_of_isUniformlyConvergentSystem
    (isUniformlyConvergentSystem_of_isExponentiallyConvergentSystem h)

/-- Strict pairwise exponential contraction with strictly smaller decay rate `β' < β` (Eq. (3)). -/
theorem norm_sub_lt_exp_of_hasPairwiseExponentialContraction {β' t₀ t : ℝ}
    (hcontr : HasPairwiseExponentialContraction f α β) (hβ' : β' < β)
    {x₁ x₂ : ℝ → (Fin n → ℝ)} (hx₁ : IsNonautForwardSolution f t₀ x₁)
    (hx₂ : IsNonautForwardSolution f t₀ x₂) (hne : x₁ t₀ ≠ x₂ t₀) (ht : t₀ < t) :
    ‖x₁ t - x₂ t‖ < α * Real.exp (-β' * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ := by
  rcases hasPairwiseExponentialContraction_iff.mp hcontr with ⟨hα, _, hbound⟩
  have hexp_lt : Real.exp (-β * (t - t₀)) < Real.exp (-β' * (t - t₀)) :=
    Real.exp_lt_exp.mpr (by nlinarith [sub_pos.mpr ht])
  exact lt_of_le_of_lt (hbound t₀ x₁ x₂ hx₁ hx₂ t ht.le)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_lt hα)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

/-- Strict pairwise exponential contraction with enlarged prefactor `α' > α` (Equation (3)). -/
theorem norm_sub_lt_exp_of_lt_alpha_of_hasPairwiseExponentialContraction {α' t₀ t : ℝ}
    (hcontr : HasPairwiseExponentialContraction f α β) (hα' : α < α')
    {x₁ x₂ : ℝ → (Fin n → ℝ)} (hx₁ : IsNonautForwardSolution f t₀ x₁)
    (hx₂ : IsNonautForwardSolution f t₀ x₂) (hne : x₁ t₀ ≠ x₂ t₀) (ht : t₀ ≤ t) :
    ‖x₁ t - x₂ t‖ < α' * Real.exp (-β * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ := by
  rcases hasPairwiseExponentialContraction_iff.mp hcontr with ⟨_, _, hbound⟩
  exact lt_of_le_of_lt (hbound t₀ x₁ x₂ hx₁ hx₂ t ht)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hα' (Real.exp_pos _))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

/-- **Literal strict pairwise exponential contraction (Equation (3))**:
choosing `α' = 2 * α` gives uniform constants `α', β' > 0` for all `t > t₀` and `x₁ t₀ ≠ x₂ t₀`. -/
theorem strict_pairwise_exponential_contraction_of_hasPairwiseExponentialContraction
    (hcontr : HasPairwiseExponentialContraction f α β) :
    ∃ α' > 0, ∃ β' > 0, ∀ (t₀ : ℝ) (x₁ x₂ : ℝ → (Fin n → ℝ)),
      IsNonautForwardSolution f t₀ x₁ → IsNonautForwardSolution f t₀ x₂ →
        x₁ t₀ ≠ x₂ t₀ → ∀ t > t₀,
          ‖x₁ t - x₂ t‖ < α' * Real.exp (-β' * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ := by
  rcases hasPairwiseExponentialContraction_iff.mp hcontr with ⟨hα, hβ, _⟩
  exact ⟨2 * α, by linarith, β, hβ, fun _ _ _ hx₁ hx₂ hne _ ht ↦
    norm_sub_lt_exp_of_lt_alpha_of_hasPairwiseExponentialContraction hcontr
      (by linarith) hx₁ hx₂ hne ht.le⟩

/-- Uniqueness of bounded global solutions under pairwise exponential contraction. -/
theorem eq_of_isBoundedNonautGlobalSolution_of_hasPairwiseExponentialContraction
    (hcontr : HasPairwiseExponentialContraction f α β) {x₁ x₂ : ℝ → (Fin n → ℝ)}
    (hx₁ : IsBoundedNonautGlobalSolution f x₁) (hx₂ : IsBoundedNonautGlobalSolution f x₂) :
    x₁ = x₂ := by
  rcases hasPairwiseExponentialContraction_iff.mp hcontr with ⟨hα, hβ, hbound⟩
  rcases isBoundedNonautGlobalSolution_iff.mp hx₁ with ⟨hx₁_sol, M₁, _, hM₁⟩
  rcases isBoundedNonautGlobalSolution_iff.mp hx₂ with ⟨hx₂_sol, M₂, _, hM₂⟩
  ext t i
  suffices hzero : x₁ t = x₂ t by rw [hzero]
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have h_le_exp : ∀ u ≥ (0 : ℝ), ‖x₁ t - x₂ t‖ ≤ α * (M₁ + M₂) * Real.exp (-β * u) := fun u hu ↦ by
    have hstep := hbound (t - u) x₁ x₂ (hx₁_sol.isNonautForwardSolution (t - u))
      (hx₂_sol.isNonautForwardSolution (t - u)) t (by linarith)
    rw [show t - (t - u) = u by ring] at hstep
    have hmul := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hM₁ (t - u)) (hM₂ (t - u))))
      (mul_nonneg hα.le (Real.exp_pos (-β * u)).le)
    linarith
  have htend : Tendsto (fun u : ℝ ↦ α * (M₁ + M₂) * Real.exp (-β * u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) tendsto_id)).const_mul (α * (M₁ + M₂))
  exact ge_of_tendsto htend ((eventually_ge_atTop (0 : ℝ)).mono h_le_exp)

/-- Pairwise exponential contraction plus a bounded global solution implies exponential, uniform,
and Demidovich convergence. -/
theorem isExponentiallyConvergentSystem_of_hasPairwiseExponentialContraction
    (hcontr : HasPairwiseExponentialContraction f α β) {x_bar : ℝ → (Fin n → ℝ)}
    (hx_bar : IsBoundedNonautGlobalSolution f x_bar) :
    IsDemidovichLimitSolution f x_bar ∧
      IsGloballyExponentiallyStableNonautSolution f x_bar ∧
      IsExponentiallyConvergentSystem f ∧
      IsUniformlyConvergentSystem f ∧
      IsConvergentSystem f := by
  rcases hasPairwiseExponentialContraction_iff.mp hcontr with ⟨hα, hβ, hbound⟩
  have hx_sol := (isBoundedNonautGlobalSolution_iff.mp hx_bar).1
  have hges : IsGloballyExponentiallyStableNonautSolution f x_bar :=
    isGloballyExponentiallyStableNonautSolution_iff.mpr ⟨hx_sol, α, hα, β, hβ, fun t₀ x hx t ht ↦
      hbound t₀ x x_bar hx (hx_sol.isNonautForwardSolution t₀) t ht⟩
  have hlim : IsDemidovichLimitSolution f x_bar := isDemidovichLimitSolution_iff.mpr
    ⟨hx_bar, isGloballyAsymptoticallyStable_of_isGloballyExponentiallyStable hges⟩
  have hunif : IsUniformlyConvergentSystem f := isUniformlyConvergentSystem_iff.mpr ⟨x_bar, hlim,
    fun _ hxt ↦ eq_of_isBoundedNonautGlobalSolution_of_hasPairwiseExponentialContraction hcontr
      hxt hx_bar⟩
  exact ⟨hlim, hges, isExponentiallyConvergentSystem_iff.mpr ⟨hunif, x_bar, hlim, hges⟩,
    hunif, isConvergentSystem_iff.mpr ⟨x_bar, hlim⟩⟩

end ExponentialConvergence

/-! ### 5. Demidovich's symmetrized Jacobian matrix, local uniqueness, and Krasovskii's theorem -/

section DemidovichMatrix

variable {P : Matrix (Fin n) (Fin n) ℝ} {Jf : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}

/-- If `P` is symmetric, then Demidovich's matrix `demidovichMatrix P Jf` is symmetric. -/
theorem demidovichMatrix_isSymm (hP : P.IsSymm) (J : Matrix (Fin n) (Fin n) ℝ) :
    (demidovichMatrix P J).IsSymm := by
  rw [Matrix.IsSymm, demidovichMatrix_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, add_comm]

private lemma dotProduct_mulVec_symm (hP : P.IsSymm) (u v : Fin n → ℝ) :
    u ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ u := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]

/-- For symmetric `P`, `v ⬝ᵥ demidovichMatrix P J *ᵥ v = v ⬝ᵥ P *ᵥ (J *ᵥ v)`. -/
theorem dotProduct_demidovichMatrix_mulVec (hP : P.IsSymm) (J : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : v ⬝ᵥ demidovichMatrix P J *ᵥ v = v ⬝ᵥ P *ᵥ (J *ᵥ v) := by
  rw [demidovichMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec,
    dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have htr : v ⬝ᵥ Jᵀ *ᵥ (P *ᵥ v) = v ⬝ᵥ P *ᵥ (J *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_mulVec_symm hP]
  rw [htr]; ring

/-- `demidovichQuadraticForm P` vanishes at `0`. -/
theorem demidovichQuadraticForm_zero (P : Matrix (Fin n) (Fin n) ℝ) :
    demidovichQuadraticForm P 0 = 0 := by simp [demidovichQuadraticForm_apply]

/-- `demidovichQuadraticForm P` is even (`V_P(-v) = V_P(v)`). -/
theorem demidovichQuadraticForm_neg (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    demidovichQuadraticForm P (-v) = demidovichQuadraticForm P v := by
  simp [demidovichQuadraticForm_apply, Matrix.mulVec_neg]

/-- `demidovichQuadraticForm P` is homogeneous of degree `2`. -/
theorem demidovichQuadraticForm_smul (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : Fin n → ℝ) :
    demidovichQuadraticForm P (c • v) = c ^ 2 * demidovichQuadraticForm P v := by
  simp only [demidovichQuadraticForm_apply, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]; ring

/-- Nonnegativity of `demidovichQuadraticForm P` for positive-definite `P`. -/
theorem demidovichQuadraticForm_nonneg_of_posDef (hP : P.PosDef) (v : Fin n → ℝ) :
    0 ≤ demidovichQuadraticForm P v :=
  (em (v = 0)).elim (fun h ↦ by simp [h]) fun hv ↦
    le_of_lt (by simpa [demidovichQuadraticForm_apply] using hP.re_dotProduct_pos hv)

/-- Cauchy--Young inequality for the `P`-bilinear pairing of a positive-definite matrix `P`. -/
theorem two_mul_dotProduct_mulVec_le_of_posDef (hP : P.PosDef) {a : ℝ} (ha : 0 < a)
    (v w : Fin n → ℝ) :
    2 * (v ⬝ᵥ P *ᵥ w) ≤ a * demidovichQuadraticForm P v + a⁻¹ * demidovichQuadraticForm P w := by
  have hP_symm : P.IsSymm := hP.isHermitian
  have hnonneg := demidovichQuadraticForm_nonneg_of_posDef hP (a • v - w)
  have hexpand : demidovichQuadraticForm P (a • v - w) =
      a ^ 2 * demidovichQuadraticForm P v - 2 * a * (v ⬝ᵥ P *ᵥ w) +
        demidovichQuadraticForm P w := by
    simp only [demidovichQuadraticForm_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_symm hP_symm w v]; ring
  rw [hexpand] at hnonneg
  have hdiv : 2 * (v ⬝ᵥ P *ᵥ w) ≤
      (a ^ 2 * demidovichQuadraticForm P v + demidovichQuadraticForm P w) / a :=
    (le_div_iff₀ ha).mpr (by linarith)
  exact hdiv.trans_eq (by field_simp [ha.ne'])

private lemma hasDerivAt_dotProduct_mulVec_right (P : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    {z : ℝ → (Fin n → ℝ)} {z' : Fin n → ℝ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ u ⬝ᵥ P *ᵥ z s) (u ⬝ᵥ P *ᵥ z') t := by
  simp only [dotProduct, Matrix.mulVec]
  exact HasDerivAt.fun_sum fun i _ ↦
    (HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hz j).const_mul (P i j)).const_mul (u i)

private lemma continuous_demidovichQuadraticForm (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (demidovichQuadraticForm P) := by
  rw [funext (demidovichQuadraticForm_def P)]; fun_prop

/-- Directional/within derivative of `demidovichQuadraticForm P (z u)` for symmetric `P`. -/
theorem hasDerivWithinAt_demidovichQuadraticForm (hP : P.IsSymm) {z : ℝ → (Fin n → ℝ)}
    {z' : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun u ↦ demidovichQuadraticForm P (z u)) (2 * (z t ⬝ᵥ P *ᵥ z')) s t := by
  have h1 : HasDerivWithinAt (fun u ↦ ∑ i : Fin n, z u i * (P *ᵥ z u) i)
      (∑ i : Fin n, (z' i * (P *ᵥ z t) i + z t i * (P *ᵥ z') i)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hasDerivWithinAt_pi.mp hz i).mul <| by
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivWithinAt.fun_sum fun j _ ↦ (hasDerivWithinAt_pi.mp hz j).const_mul (P i j)
  refine (h1.congr (fun _ _ ↦ by simp only [demidovichQuadraticForm_apply, dotProduct])
    (by simp only [demidovichQuadraticForm_apply, dotProduct])).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  change z' ⬝ᵥ P *ᵥ z t + z t ⬝ᵥ P *ᵥ z' = 2 * (z t ⬝ᵥ P *ᵥ z')
  rw [dotProduct_mulVec_symm hP z' (z t)]; ring

/-- Time derivative of `demidovichQuadraticForm P (z s)` for symmetric `P`. -/
theorem hasDerivAt_demidovichQuadraticForm (hP : P.IsSymm) {z : ℝ → (Fin n → ℝ)}
    {z' : Fin n → ℝ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ demidovichQuadraticForm P (z s)) (2 * (z t ⬝ᵥ P *ᵥ z')) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_demidovichQuadraticForm hP hz.hasDerivWithinAt)

/-- **Segment mean-value monotonicity inequality**: uniform upper bound on
`demidovichMatrix P (Jf x t)` yields `(x₁ - x₂) ⬝ᵥ P *ᵥ (f x₁ t - f x₂ t) ≤ -c * ‖x₁ - x₂‖ ^ 2`. -/
theorem dotProduct_mulVec_sub_le_of_demidovichMatrix_le (hP : P.IsSymm) {t c : ℝ}
    (hf : ∀ x : Fin n → ℝ,
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : ∀ x v : Fin n → ℝ, v ⬝ᵥ demidovichMatrix P (Jf x t) *ᵥ v ≤ -c * ‖v‖ ^ 2)
    (x₁ x₂ : Fin n → ℝ) :
    (x₁ - x₂) ⬝ᵥ P *ᵥ (f x₁ t - f x₂ t) ≤ -c * ‖x₁ - x₂‖ ^ 2 := by
  let v := x₁ - x₂
  let γ : ℝ → (Fin n → ℝ) := fun r ↦ x₂ + r • v
  let φ : ℝ → ℝ := fun r ↦ (v ⬝ᵥ P *ᵥ f (γ r) t) + c * ‖v‖ ^ 2 * r
  have hγ : ∀ r : ℝ, HasDerivAt γ v r := fun r ↦ hasDerivAt_pi.mpr fun i ↦ by
    simpa [γ] using ((hasDerivAt_id r).mul_const (v i)).const_add (x₂ i)
  have hφ : ∀ r : ℝ, HasDerivAt φ ((v ⬝ᵥ demidovichMatrix P (Jf (γ r) t) *ᵥ v) + c * ‖v‖ ^ 2) r :=
    fun r ↦ by
      have hf_r : HasDerivAt (fun s ↦ f (γ s) t) (Jf (γ r) t *ᵥ v) r :=
        (hf (γ r)).comp_hasDerivAt r (hγ r)
      have h1 := hasDerivAt_dotProduct_mulVec_right P v hf_r
      rw [← dotProduct_demidovichMatrix_mulVec hP] at h1
      exact h1.add (by simpa using (hasDerivAt_id r).const_mul (c * ‖v‖ ^ 2))
  have h10 : φ 1 ≤ φ 0 := antitone_of_deriv_nonpos (fun r ↦ (hφ r).differentiableAt)
    (fun r ↦ by rw [(hφ r).deriv]; linarith [hJ (γ r) v]) zero_le_one
  dsimp only [φ] at h10
  rw [show γ 1 = x₁ by simp [γ, v], show γ 0 = x₂ by simp [γ], mul_one, mul_zero, add_zero] at h10
  have hsub : (x₁ - x₂) ⬝ᵥ P *ᵥ (f x₁ t - f x₂ t) = (v ⬝ᵥ P *ᵥ f x₁ t) - (v ⬝ᵥ P *ᵥ f x₂ t) := by
    simp only [v, Matrix.mulVec_sub, dotProduct_sub]
  linarith

/-- Positive-definite Rayleigh coercivity and upper bounds on `Fin n → ℝ`. -/
theorem exists_pos_rayleigh_bounds_of_posDef [NeZero n] (hP : P.PosDef) :
    ∃ c₁ > 0, ∃ c₂ ≥ c₁, ∀ v : Fin n → ℝ,
      c₁ * ‖v‖ ^ 2 ≤ demidovichQuadraticForm P v ∧ demidovichQuadraticForm P v ≤ c₂ * ‖v‖ ^ 2 := by
  let S : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
  have hu₀ : ‖(fun _ : Fin n ↦ (1 : ℝ))‖ = 1 := by
    rw [Pi.norm_def]; simpa using congrArg ((↑) : ℝ≥0 → ℝ)
      (Finset.sup_const (Finset.univ_nonempty_iff.mpr ⟨⟨0, NeZero.pos n⟩⟩) (1 : ℝ≥0))
  have hS_ne : S.Nonempty := ⟨fun _ ↦ 1, by simp [S, hu₀]⟩
  have hQ_cont : ContinuousOn (demidovichQuadraticForm P) S :=
    (continuous_demidovichQuadraticForm P).continuousOn
  obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hS_ne hQ_cont
  obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMaxOn hS_ne hQ_cont
  refine ⟨demidovichQuadraticForm P u_min,
    by simpa [demidovichQuadraticForm_apply] using
      hP.re_dotProduct_pos (fun h ↦ by simp [h] at hu_min_mem),
    demidovichQuadraticForm P u_max, hu_min hu_max_mem, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu_mem : ‖v‖⁻¹ • v ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hmin_u : demidovichQuadraticForm P u_min ≤ (‖v‖⁻¹) ^ 2 * demidovichQuadraticForm P v := by
      simpa only [demidovichQuadraticForm_smul] using show demidovichQuadraticForm P u_min ≤
        demidovichQuadraticForm P (‖v‖⁻¹ • v) from hu_min hu_mem
    have hmax_u : (‖v‖⁻¹) ^ 2 * demidovichQuadraticForm P v ≤ demidovichQuadraticForm P u_max := by
      simpa only [demidovichQuadraticForm_smul] using show demidovichQuadraticForm P (‖v‖⁻¹ • v) ≤
        demidovichQuadraticForm P u_max from hu_max hu_mem
    have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    have hcancel : (‖v‖⁻¹) ^ 2 * demidovichQuadraticForm P v * ‖v‖ ^ 2 =
        demidovichQuadraticForm P v := by
      rw [mul_right_comm, inv_pow, inv_mul_cancel₀ hsq_pos.ne', one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hmin_u hsq_pos.le],
      by linarith [mul_le_mul_of_nonneg_right hmax_u hsq_pos.le]⟩

/-- **Demidovich pairwise exponential contraction theorem** (Theorem 1 core). -/
theorem hasPairwiseExponentialContraction_of_demidovich [NeZero n] (hP : P.PosDef)
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) :
    ∃ α > 0, ∃ β > 0, HasPairwiseExponentialContraction f α β := by
  have hP_symm : P.IsSymm := hP.isHermitian
  obtain ⟨c₁, hc₁, c₂, hc₁₂, hray⟩ := exists_pos_rayleigh_bounds_of_posDef hP
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  rcases isUniformlyNegDefDemidovich_iff.mp hJ with ⟨c, hc, hJ_bound⟩
  have hα : 0 < Real.sqrt (c₂ / c₁) := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  have hβ : 0 < c / c₂ := div_pos hc hc₂
  refine ⟨_, hα, _, hβ, hasPairwiseExponentialContraction_iff.mpr ⟨hα, hβ,
    fun t₀ x₁ x₂ hx₁ hx₂ t ht ↦ ?_⟩⟩
  have hVd : ∀ s ∈ Ici t₀, HasDerivAt (fun u ↦ demidovichQuadraticForm P (x₁ u - x₂ u))
      (2 * ((x₁ s - x₂ s) ⬝ᵥ P *ᵥ (f (x₁ s) s - f (x₂ s) s))) s := fun s hs ↦
    hasDerivAt_demidovichQuadraticForm hP_symm
      ((isNonautForwardSolution_iff.mp hx₁ s hs).sub (isNonautForwardSolution_iff.mp hx₂ s hs))
  have hdec : ∀ s ∈ Ici t₀,
      2 * ((x₁ s - x₂ s) ⬝ᵥ P *ᵥ (f (x₁ s) s - f (x₂ s) s)) ≤ -(2 * c) * ‖x₁ s - x₂ s‖ ^ 2 :=
    fun s _ ↦ by
      linarith [dotProduct_mulVec_sub_le_of_demidovichMatrix_le hP_symm
        (fun x ↦ hf x s) (fun x v ↦ hJ_bound x s v) (x₁ s) (x₂ s)]
  have hbound := (ODE.quadraticLyapunov_exp_decay hc₁ hc₂ (by positivity : 0 ≤ 2 * c)
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt) (fun s hs ↦ (hVd s hs).hasDerivWithinAt)
    (fun s _ ↦ (hray (x₁ s - x₂ s)).1) (fun s _ ↦ (hray (x₁ s - x₂ s)).2) hdec ht).2
  rw [show -(2 * c / (2 * c₂)) = -(c / c₂) by field_simp [hc₂.ne']] at hbound
  linarith

/-- **Local forward uniqueness under Demidovich's Jacobian condition** (no global Lipschitz). -/
theorem eqOn_Ico_of_hasDerivAt_demidovich (hP : P.PosDef)
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) {t₀ b : ℝ} {x₁ x₂ : ℝ → (Fin n → ℝ)}
    (hx₁ : ∀ s ∈ Ico t₀ b, HasDerivAt x₁ (f (x₁ s) s) s)
    (hx₂ : ∀ s ∈ Ico t₀ b, HasDerivAt x₂ (f (x₂ s) s) s) (hinit : x₁ t₀ = x₂ t₀) :
    EqOn x₁ x₂ (Ico t₀ b) := by
  have hP_symm : P.IsSymm := hP.isHermitian
  rcases isUniformlyNegDefDemidovich_iff.mp hJ with ⟨c, hc, hJ_bound⟩
  intro t ht
  have hVd : ∀ s ∈ Icc t₀ t, HasDerivAt (fun u ↦ demidovichQuadraticForm P (x₁ u - x₂ u))
      (2 * ((x₁ s - x₂ s) ⬝ᵥ P *ᵥ (f (x₁ s) s - f (x₂ s) s))) s := fun s hs ↦
    hasDerivAt_demidovichQuadraticForm hP_symm
      ((hx₁ s ⟨hs.1, hs.2.trans_lt ht.2⟩).sub (hx₂ s ⟨hs.1, hs.2.trans_lt ht.2⟩))
  have hdecay := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s _ ↦ by
      have hseg := dotProduct_mulVec_sub_le_of_demidovichMatrix_le hP_symm
        (fun x ↦ hf x s) (fun x v ↦ hJ_bound x s v) (x₁ s) (x₂ s)
      nlinarith [sq_nonneg ‖x₁ s - x₂ s‖]) (lam := 0) ⟨ht.1, le_rfl⟩
  rw [hinit, sub_self, demidovichQuadraticForm_zero, zero_mul] at hdecay
  by_contra hne
  have hpos : 0 < demidovichQuadraticForm P (x₁ t - x₂ t) := by
    rw [demidovichQuadraticForm_apply]; exact hP.re_dotProduct_pos (sub_ne_zero.mpr hne)
  linarith

/-- **Local compact-interval ultimate boundedness under bounded origin drift** (`|f(0, t)| ≤ B`). -/
theorem demidovichQuadraticForm_le_max_on_Icc_of_norm_zero_le [NeZero n] (hP : P.PosDef) {B : ℝ}
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) (hf0 : ∀ t : ℝ, ‖f 0 t‖ ≤ B) :
    ∃ R ≥ 0, ∀ (t₀ b : ℝ) (x : ℝ → (Fin n → ℝ)),
      ContinuousOn x (Icc t₀ b) →
      (∀ s ∈ Ico t₀ b, HasDerivWithinAt x (f (x s) s) (Ici s) s) →
      ∀ t ∈ Icc t₀ b,
        demidovichQuadraticForm P (x t) ≤ max (demidovichQuadraticForm P (x t₀)) R := by
  have hP_symm : P.IsSymm := hP.isHermitian
  obtain ⟨c₁, hc₁, c₂, hc₁₂, hray⟩ := exists_pos_rayleigh_bounds_of_posDef hP
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  rcases isUniformlyNegDefDemidovich_iff.mp hJ with ⟨c, hc, hJ_bound⟩
  let μ : ℝ := c / c₂
  have hμ : 0 < μ := div_pos hc hc₂
  let K : ℝ := (c₂ / c) * (c₂ * B ^ 2)
  let R : ℝ := K / μ
  refine ⟨R, div_nonneg (by positivity) hμ.le, fun t₀ b x hx_cont hx_deriv t ht ↦ ?_⟩
  have hle : ∀ s ∈ Ico t₀ b,
      2 * (x s ⬝ᵥ P *ᵥ f (x s) s) ≤ -μ * (demidovichQuadraticForm P (x s) - R) := fun s _ ↦ by
    have hsplit : 2 * (x s ⬝ᵥ P *ᵥ f (x s) s) =
        2 * (x s ⬝ᵥ P *ᵥ (f (x s) s - f 0 s)) + 2 * (x s ⬝ᵥ P *ᵥ f 0 s) := by
      simp only [Matrix.mulVec_sub, dotProduct_sub]; ring
    have hseg := dotProduct_mulVec_sub_le_of_demidovichMatrix_le hP_symm
      (fun y ↦ hf y s) (fun y v ↦ hJ_bound y s v) (x s) 0
    rw [sub_zero] at hseg
    have hup_x : demidovichQuadraticForm P (x s) / c₂ ≤ ‖x s‖ ^ 2 :=
      (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact (hray (x s)).2)
    have hterm1 : 2 * (x s ⬝ᵥ P *ᵥ (f (x s) s - f 0 s)) ≤
        -(2 * μ) * demidovichQuadraticForm P (x s) := by
      have h1 := mul_le_mul_of_nonpos_left hup_x (show -2 * c ≤ 0 by linarith)
      have h2 : -2 * c * (demidovichQuadraticForm P (x s) / c₂) =
          -(2 * μ) * demidovichQuadraticForm P (x s) := by dsimp [μ]; ring
      linarith
    have hf0_quad : demidovichQuadraticForm P (f 0 s) ≤ c₂ * B ^ 2 :=
      (hray (f 0 s)).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hf0 s) 2) hc₂.le)
    have hyoung := two_mul_dotProduct_mulVec_le_of_posDef hP hμ (x s) (f 0 s)
    rw [show μ⁻¹ = c₂ / c from inv_div c c₂] at hyoung
    have hmul : (c₂ / c) * demidovichQuadraticForm P (f 0 s) ≤ K := by dsimp only [K]; gcongr
    have hRmul : -μ * (demidovichQuadraticForm P (x s) - R) =
        -μ * demidovichQuadraticForm P (x s) + K := by dsimp only [R]; field_simp [hμ.ne']; ring
    linarith
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ demidovichQuadraticForm P (x s) - R)
    (((continuous_demidovichQuadraticForm P).comp_continuousOn hx_cont).sub continuousOn_const)
    (fun s hs ↦ (hasDerivWithinAt_demidovichQuadraticForm hP_symm (hx_deriv s hs)).sub_const R)
    hle ht
  rw [← neg_mul] at hbound
  have hexp_le : Real.exp (-μ * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht.1])
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (demidovichQuadraticForm P (x t₀)) R)
    (Real.exp_pos (-μ * (t - t₀))).le
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (demidovichQuadraticForm P (x t₀)) R)
    (sub_nonneg.mpr hexp_le)
  linarith

/-- **Demidovich ultimate boundedness on `[t₀, ∞)` under bounded origin drift**. -/
theorem demidovichQuadraticForm_le_max_of_norm_zero_le [NeZero n] (hP : P.PosDef) {B : ℝ}
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) (hf0 : ∀ t : ℝ, ‖f 0 t‖ ≤ B) :
    ∃ R ≥ 0, ∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
      IsNonautForwardSolution f t₀ x →
        ∀ t ≥ t₀, demidovichQuadraticForm P (x t) ≤ max (demidovichQuadraticForm P (x t₀)) R := by
  obtain ⟨R, hR, hIcc⟩ := demidovichQuadraticForm_le_max_on_Icc_of_norm_zero_le hP hf hJ hf0
  refine ⟨R, hR, fun t₀ x hx t ht ↦ hIcc t₀ t x
    (fun s hs ↦ (isNonautForwardSolution_iff.mp hx s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (isNonautForwardSolution_iff.mp hx s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩⟩

/-- **Krasovskii's global exponential stability theorem** ($f(0, t) \equiv 0$, Theorem 1). -/
theorem krasovskii_isExponentiallyConvergentSystem [NeZero n] (hP : P.PosDef)
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) (hf0 : ∀ t : ℝ, f 0 t = 0) :
    IsDemidovichLimitSolution f 0 ∧ IsGloballyExponentiallyStableNonautSolution f 0 ∧
      IsExponentiallyConvergentSystem f ∧ IsUniformlyConvergentSystem f ∧
      IsConvergentSystem f := by
  obtain ⟨_, _, _, _, hcontr⟩ := hasPairwiseExponentialContraction_of_demidovich hP hf hJ
  exact isExponentiallyConvergentSystem_of_hasPairwiseExponentialContraction hcontr
    (isBoundedNonautGlobalSolution_iff.mpr ⟨isNonautGlobalSolution_iff.mpr fun t ↦ by
      rw [Pi.zero_apply, hf0 t]; exact hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const t (0 : ℝ),
      0, le_rfl, fun _ ↦ by simp⟩)

/-- **Demidovich's Theorem 1 given a global solution bounded on `(-∞, 0]`**. -/
theorem isExponentiallyConvergentSystem_of_demidovich_of_exists_globalSolution [NeZero n]
    (hP : P.PosDef) {B : ℝ}
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) (hf0 : ∀ t : ℝ, ‖f 0 t‖ ≤ B)
    {x_bar : ℝ → (Fin n → ℝ)} (hx_bar : IsNonautGlobalSolution f x_bar)
    (hbound_neg : ∃ M₀ ≥ 0, ∀ t ≤ 0, ‖x_bar t‖ ≤ M₀) :
    IsBoundedNonautGlobalSolution f x_bar ∧ IsDemidovichLimitSolution f x_bar ∧
      IsGloballyExponentiallyStableNonautSolution f x_bar ∧
      IsExponentiallyConvergentSystem f ∧ IsUniformlyConvergentSystem f ∧
      IsConvergentSystem f := by
  obtain ⟨c₁, hc₁, _, _, hray⟩ := exists_pos_rayleigh_bounds_of_posDef hP
  obtain ⟨R, _, hult⟩ := demidovichQuadraticForm_le_max_of_norm_zero_le hP hf hJ hf0
  obtain ⟨_, _, _, _, hcontr⟩ := hasPairwiseExponentialContraction_of_demidovich hP hf hJ
  rcases hbound_neg with ⟨M₀, hM₀, hle_neg⟩
  let M_pos : ℝ := Real.sqrt (max (demidovichQuadraticForm P (x_bar 0)) R / c₁)
  have hx_bounded : IsBoundedNonautGlobalSolution f x_bar :=
    isBoundedNonautGlobalSolution_iff.mpr ⟨hx_bar, max M₀ M_pos, hM₀.trans (le_max_left _ _),
      fun t ↦ (le_total t 0).elim (fun ht ↦ (hle_neg t ht).trans (le_max_left _ _)) fun ht ↦ by
        have hsq : ‖x_bar t‖ ^ 2 ≤ max (demidovichQuadraticForm P (x_bar 0)) R / c₁ :=
          (le_div_iff₀ hc₁).mpr (by
            rw [mul_comm]
            exact (hray (x_bar t)).1.trans (hult 0 x_bar (hx_bar.isNonautForwardSolution 0) t ht))
        exact ((Real.sqrt_sq (norm_nonneg (x_bar t))).symm.trans_le
          (Real.sqrt_le_sqrt hsq)).trans (le_max_right _ _)⟩
  exact ⟨hx_bounded,
    isExponentiallyConvergentSystem_of_hasPairwiseExponentialContraction hcontr hx_bounded⟩

/-- **Counterexample to the literal initial-condition wording of Definition 1 (`\label{def:1}`,
lines 155–157)**: $\dot{x} = -x$ on `Fin n → ℝ` (`[NeZero n]`) is exponentially and uniformly
convergent with unique limit solution `0`, yet no trajectory with `x t₀ = x₀ ≠ 0` is bounded on
`(-∞, ∞)`. -/
theorem not_forall_init_boundedNonautGlobalSolution_negId [NeZero n] :
    let f : (Fin n → ℝ) → ℝ → (Fin n → ℝ) := fun x _ ↦ -x
    IsExponentiallyConvergentSystem f ∧ IsUniformlyConvergentSystem f ∧
      IsDemidovichLimitSolution f 0 ∧
      (∀ (t₀ : ℝ) {x₀ : Fin n → ℝ}, x₀ ≠ 0 →
        ¬ ∃ x : ℝ → (Fin n → ℝ), IsBoundedNonautGlobalSolution f x ∧ x t₀ = x₀) ∧
      ¬ (∀ (t₀ : ℝ) (x₀ : Fin n → ℝ),
          ∃ x : ℝ → (Fin n → ℝ), IsBoundedNonautGlobalSolution f x ∧ x t₀ = x₀) := by
  intro f
  have hf_fderiv : ∀ (x : Fin n → ℝ) (t : ℝ), HasFDerivAt (fun y ↦ f y t)
      (Matrix.mulVecLin (-(1 : Matrix (Fin n) (Fin n) ℝ))).toContinuousLinearMap x := fun x _ ↦ by
    rw [show (Matrix.mulVecLin (-(1 : Matrix (Fin n) (Fin n) ℝ))).toContinuousLinearMap =
      -(ContinuousLinearMap.id ℝ (Fin n → ℝ)) by ext v i; simp]
    exact (hasFDerivAt_id x).neg
  have hJ : IsUniformlyNegDefDemidovich (1 : Matrix (Fin n) (Fin n) ℝ)
      (fun _ _ ↦ -(1 : Matrix (Fin n) (Fin n) ℝ)) := by
    refine isUniformlyNegDefDemidovich_iff.mpr ⟨1, zero_lt_one, fun _ _ v ↦ ?_⟩
    rw [show demidovichMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (-1) = -1 by
      ext i j; simp [demidovichMatrix_apply]; ring,
      Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
    have hsq : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
      rw [dotProduct, ← Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))]
      refine pow_le_pow_left₀ (norm_nonneg v)
        ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_) 2
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ v j * v j)
        (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))
    linarith
  have hkras := krasovskii_isExponentiallyConvergentSystem Matrix.PosDef.one hf_fderiv hJ
    (fun _ ↦ neg_zero)
  have hno : ∀ (t₀ : ℝ) {x₀ : Fin n → ℝ}, x₀ ≠ 0 →
      ¬ ∃ x : ℝ → (Fin n → ℝ), IsBoundedNonautGlobalSolution f x ∧ x t₀ = x₀ :=
    fun t₀ x₀ hx₀ ⟨x, hx_bdd, hx_init⟩ ↦ hx₀ <| by
      have hx_eq := eq_of_isBoundedNonautGlobalSolution_of_isUniformlyConvergentSystem
        hkras.2.2.2.1 hx_bdd (isDemidovichLimitSolution_iff.mp hkras.1).1
      simpa [hx_eq] using hx_init.symm
  exact ⟨hkras.2.2.1, hkras.2.2.2.1, hkras.1, hno, fun hall ↦
    hno 0 (fun h ↦ by simpa using congrFun h ⟨0, NeZero.pos n⟩) (hall 0 (fun _ ↦ 1))⟩

end DemidovichMatrix

end Papers.arxiv_2106_00962
