module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.Examples
public import Papers.arxiv_2108_07356.DistanceTracking
public import Papers.arxiv_2108_07356.ValueTracking
public import Papers.arxiv_2108_07356.NormSubgaussianCond

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Concrete Stochastic Optimization Models and Joint Non-Vacuity (`arxiv-2108.07356`)

Formalizes the concrete stochastic optimization model verifications (online least-squares, sparse
least-squares on the `ℓ₁` ball, and time-varying `ℓ₂²`-regularized logistic regression) and the
non-degenerate stochastic joint-inhabitation witness from Joshua Cutler, Dmitriy Drusvyatskiy, and
Zaid Harchaoui, *Stochastic Optimization under Distributional Drift* (`arXiv:2108.07356`, JMLR
24(147):1–56, 2023), proved under standard Lean axioms.

## Main declarations

* `isSmoothStronglyConvex_leastSquaresObj`, `norm_leastSquaresGrad_sub_le`: online least-squares
  strong convexity, smoothness, gradient drift, and sample-gradient noise bounds.
* `l1BallIndicator`, `inGamma0_l1BallIndicator`, `sparseWalkProb_spec`: constrained sparse
  least-squares `ℓ₁`-ball regularizer and two-branch random-walk squared-drift identity.
* `logisticSigmoid`, `logisticRegObj`, `logisticRegGrad`, `logisticDesignCLM`,
  `isSmoothStronglyConvex_logisticRegObj_opNorm`, `isSmoothStronglyConvex_logisticRegObj`,
  `norm_logisticRegGrad_sub_le_of_single_flip`, `logisticReg_minimizer_drift_le_of_single_flip`,
  `logisticSampleGrad`, `logisticSampleGrad_variance_le`,
  `logisticSampleGrad_variance_le_two_mul_max_sq`: time-varying `ℓ₂²`-regularized logistic
  regression regularity (under both operator-norm and row-sum smoothness constants), single-flip
  gradient and minimizer drift, and uniform random-summand sample-gradient variance bounds.
* `exists_nondegenerate_joint_model`, `exists_nondegenerate_joint_model_schedules`: joint
  inhabitation of the stochastic decision-dependent framework, second-moment and conditional
  sub-Gaussian assumptions, low drift-to-noise regimes, and constant-step / schedule-parametric
  PSG, averaged-PSG, and restarted-epoch recursions on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):
- Section 7.1 (`sec:exp`, lines 1444–1456): `isSmoothStronglyConvex_leastSquaresObj`,
  `norm_leastSquaresGrad_sub_le`.
- Section 7.2 (`sec:exp`, lines 1475–1486): `l1BallIndicator`, `inGamma0_l1BallIndicator`,
  `sparseWalkProb_spec`.
- Section 7.3 (`sec:exp`, lines 1504–1520): `logisticSigmoid`, `logisticRegObj`,
  `logisticRegGrad`, `logisticDesignCLM`, `isSmoothStronglyConvex_logisticRegObj_opNorm`,
  `isSmoothStronglyConvex_logisticRegObj`, `norm_logisticRegGrad_sub_le_of_single_flip`,
  `logisticReg_minimizer_drift_le_of_single_flip`, `logisticSampleGrad`,
  `logisticSampleGrad_variance_le`, `logisticSampleGrad_variance_le_two_mul_max_sq`.
- Sections 2–6 joint assumption verification: `exists_nondegenerate_joint_model`,
  `exists_nondegenerate_joint_model_schedules`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_07356

open MeasureTheory ProbabilityTheory Filter Set
open VariationalAnalysis (InGamma0 charIndicator)
open scoped Topology ENNReal NNReal InnerProductSpace

/-! ### Section 7: Concrete Mathematical Problem Formulations (`sec:exp`) -/

section ConcreteModels

/-- If `A : H →L[ℝ] E` has singular-value bounds `μ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2` with
`0 < μ, L`, then `fun x ↦ Optimization.leastSquaresObj A (A xStar) x + c` satisfies
`IsSmoothStronglyConvex μ L` with gradient `TauCeti.leastSquaresGrad A (A xStar)`. -/
theorem isSmoothStronglyConvex_leastSquaresObj {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : H →L[ℝ] E} {μ L : ℝ} (hμ_pos : 0 < μ) (hL_pos : 0 < L)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2) (hL : ∀ v : H, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2)
    (xStar : H) (c : ℝ) :
    IsSmoothStronglyConvex μ L (fun x ↦ Optimization.leastSquaresObj A (A xStar) x + c)
      (TauCeti.leastSquaresGrad A (A xStar)) := by
  rw [isSmoothStronglyConvex_iff]
  refine ⟨hμ_pos, hL_pos, strongConvexOn_half_norm_clm_sq_add A (A xStar) c hμ, ?_⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL_pos.le, hasFDerivAt_leastSquaresObj A (A xStar) c, fun u v ↦ ?_⟩
  have hsub : TauCeti.leastSquaresGrad A (A xStar) u - TauCeti.leastSquaresGrad A (A xStar) v =
      A.adjoint (A (u - v)) := by
    simp only [TauCeti.leastSquaresGrad_apply, ← map_sub]; congr 2; abel
  rw [hsub]
  exact norm_adjoint_comp_self_le hL_pos.le hL (u - v)

/-- Online least-squares gradient drift and sample-gradient noise bounds:
`‖TauCeti.leastSquaresGrad A (A xStar₁) x - TauCeti.leastSquaresGrad A (A xStar₂) x‖ ≤`
`L * ‖xStar₁ - xStar₂‖`, and for observation `y = A xStar₁ + ε` with sample gradient
`g = A.adjoint (A x - y)`, the gradient noise `z = TauCeti.leastSquaresGrad A (A xStar₁) x - g`
satisfies `‖z‖ ^ 2 ≤ L * ‖ε‖ ^ 2`. -/
theorem norm_leastSquaresGrad_sub_le {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : H →L[ℝ] E} {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ v : H, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2)
    (xStar₁ xStar₂ x : H) (ε : E) :
    ‖TauCeti.leastSquaresGrad A (A xStar₁) x - TauCeti.leastSquaresGrad A (A xStar₂) x‖ ≤
        L * ‖xStar₁ - xStar₂‖ ∧
      ‖TauCeti.leastSquaresGrad A (A xStar₁) x - A.adjoint (A x - (A xStar₁ + ε))‖ ^ 2 ≤
        L * ‖ε‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hsub : TauCeti.leastSquaresGrad A (A xStar₁) x -
        TauCeti.leastSquaresGrad A (A xStar₂) x = -(A.adjoint (A (xStar₁ - xStar₂))) := by
      simp only [TauCeti.leastSquaresGrad_apply, ← map_sub, ← map_neg]; congr 2; abel
    rw [hsub, norm_neg]
    exact norm_adjoint_comp_self_le hL0 hL (xStar₁ - xStar₂)
  · have hnoise : TauCeti.leastSquaresGrad A (A xStar₁) x - A.adjoint (A x - (A xStar₁ + ε)) =
        A.adjoint ε := by simp only [TauCeti.leastSquaresGrad_apply, map_sub, map_add]; abel
    rw [hnoise]
    exact norm_adjoint_sq_le_of_norm_sq_le hL0 hL ε

/-- Extended-real convex indicator of the closed `ℓ₁`-ball `B₁ = {x | ∑ j, |x j| ≤ 1}` in
`EuclideanSpace ℝ (Fin d)`. -/
def l1BallIndicator (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  if ∑ j : Fin d, |x j| ≤ 1 then 0 else ⊤

/-- Unfolding identity for `l1BallIndicator`. -/
theorem l1BallIndicator_def (d : ℕ) :
    l1BallIndicator d = fun x ↦ if ∑ j : Fin d, |x j| ≤ 1 then 0 else ⊤ := by rfl

/-- Evaluation formula for `l1BallIndicator`. -/
@[simp, grind =]
theorem l1BallIndicator_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    l1BallIndicator d x = if ∑ j : Fin d, |x j| ≤ 1 then 0 else ⊤ := by rfl

/-- The `ℓ₁`-ball indicator `l1BallIndicator d` satisfies `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_l1BallIndicator (d : ℕ) : InGamma0 (l1BallIndicator d) := by
  have heq : l1BallIndicator d =
      charIndicator {x : EuclideanSpace ℝ (Fin d) | ∑ j : Fin d, |x j| ≤ 1} := by
    ext x; by_cases h : ∑ j : Fin d, |x j| ≤ 1 <;> simp [h]
  rw [heq]
  refine VariationalAnalysis.inGamma0_charIndicator_iff.2 ⟨⟨0, by simp⟩, ?_, ?_⟩
  · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, |x j|) := by fun_prop
    exact isClosed_Iic.preimage hcont
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    calc ∑ j : Fin d, |(a • x + b • y) j|
        ≤ ∑ j : Fin d, (a * |x j| + b * |y j|) := Finset.sum_le_sum fun j _ ↦ by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact (abs_add_le _ _).trans
            (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ = a * (∑ j : Fin d, |x j|) + b * (∑ j : Fin d, |y j|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith

/-- Sparse random-walk drift identity: for `Δ ∈ Set.Ioc 0 (Real.sqrt 2)` and
`p = (4 - 2 * Δ ^ 2) / (4 - Δ ^ 2)`, `p ∈ [0, 1)` and the two-branch expected squared step
satisfies `p * (Δ / Real.sqrt 2) ^ 2 + (1 - p) * 2 = Δ ^ 2`. -/
theorem sparseWalkProb_spec {Δ : ℝ} (hΔ : Δ ∈ Set.Ioc 0 (Real.sqrt 2)) :
    let p := (4 - 2 * Δ ^ 2) / (4 - Δ ^ 2)
    0 ≤ p ∧ p < 1 ∧ p * (Δ / Real.sqrt 2) ^ 2 + (1 - p) * 2 = Δ ^ 2 := by
  intro p
  have hΔ_pos : 0 < Δ := hΔ.1
  have hΔ_sq : Δ ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ hΔ_pos.le hΔ.2 2).trans_eq (Real.sq_sqrt (by positivity))
  have hΔ_sq_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
  have hden : 0 < 4 - Δ ^ 2 := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).2 (by linarith), ?_⟩
  rw [div_pow, Real.sq_sqrt (by positivity)]
  simp only [p]; field_simp [hden.ne']; ring

/-- Logistic sigmoid `σ(s) = exp s / (1 + exp s)`. -/
def logisticSigmoid (s : ℝ) : ℝ :=
  Real.exp s / (1 + Real.exp s)

/-- Unfolding identity for `logisticSigmoid`. -/
theorem logisticSigmoid_def : logisticSigmoid = fun s ↦ Real.exp s / (1 + Real.exp s) := by rfl

/-- Evaluation formula for `logisticSigmoid`. -/
@[simp, grind =]
theorem logisticSigmoid_apply (s : ℝ) : logisticSigmoid s = Real.exp s / (1 + Real.exp s) := by rfl

/-- `ℓ₂²`-regularized empirical logistic regression objective
`(1 / n) * ∑ i, (log (1 + exp ⟪a i, x⟫) - b i * ⟪a i, x⟫) + (μ / 2) * ‖x‖ ^ 2`. -/
def logisticRegObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) (x : H) : ℝ :=
  (1 / (n : ℝ)) * (∑ i : Fin n, (Real.log (1 + Real.exp ⟪a i, x⟫_ℝ) - b i * ⟪a i, x⟫_ℝ)) +
    (μ / 2) * ‖x‖ ^ 2

/-- Unfolding identity for `logisticRegObj`. -/
theorem logisticRegObj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) :
    logisticRegObj n a b μ = fun x ↦
      (1 / (n : ℝ)) * (∑ i : Fin n, (Real.log (1 + Real.exp ⟪a i, x⟫_ℝ) - b i * ⟪a i, x⟫_ℝ)) +
        (μ / 2) * ‖x‖ ^ 2 := by rfl

/-- Evaluation formula for `logisticRegObj`. -/
@[simp, grind =]
theorem logisticRegObj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) (x : H) :
    logisticRegObj n a b μ x =
      (1 / (n : ℝ)) * (∑ i : Fin n, (Real.log (1 + Real.exp ⟪a i, x⟫_ℝ) - b i * ⟪a i, x⟫_ℝ)) +
        (μ / 2) * ‖x‖ ^ 2 := by rfl

/-- Gradient `(1 / n) • ∑ i, (logisticSigmoid ⟪a i, x⟫ - b i) • a i + μ • x` of
`logisticRegObj`. -/
def logisticRegGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) (x : H) : H :=
  (1 / (n : ℝ)) • (∑ i : Fin n, (logisticSigmoid ⟪a i, x⟫_ℝ - b i) • a i) + μ • x

/-- Unfolding identity for `logisticRegGrad`. -/
theorem logisticRegGrad_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) :
    logisticRegGrad n a b μ = fun x ↦
      (1 / (n : ℝ)) • (∑ i : Fin n, (logisticSigmoid ⟪a i, x⟫_ℝ - b i) • a i) + μ • x := by rfl

/-- Evaluation formula for `logisticRegGrad`. -/
@[simp, grind =]
theorem logisticRegGrad_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) (x : H) :
    logisticRegGrad n a b μ x =
      (1 / (n : ℝ)) • (∑ i : Fin n, (logisticSigmoid ⟪a i, x⟫_ℝ - b i) • a i) + μ • x := by rfl

/-- Continuous linear design operator `A : H →L[ℝ] EuclideanSpace ℝ (Fin n)` with rows `a i`,
mapping `x` to the vector `i ↦ ⟪a i, x⟫_ℝ`. -/
def logisticDesignCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (a : Fin n → H) : H →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ innerSL ℝ (a i))

/-- Unfolding identity for `logisticDesignCLM`. -/
theorem logisticDesignCLM_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (a : Fin n → H) :
    logisticDesignCLM a =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin n ↦ innerSL ℝ (a i)) := by rfl

/-- Coordinate evaluation formula for `logisticDesignCLM`. -/
@[simp, grind =]
theorem logisticDesignCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (a : Fin n → H) (x : H) (i : Fin n) :
    logisticDesignCLM a x i = ⟪a i, x⟫_ℝ := by rfl

private theorem hasDerivAt_log_one_add_exp (s : ℝ) :
    HasDerivAt (fun t ↦ Real.log (1 + Real.exp t)) (logisticSigmoid s) s := by
  have hpos : 0 < 1 + Real.exp s := by positivity
  simpa [logisticSigmoid_apply] using ((Real.hasDerivAt_exp s).const_add (1 : ℝ)).log hpos.ne'

private theorem hasDerivAt_logisticSigmoid (s : ℝ) :
    HasDerivAt logisticSigmoid (Real.exp s / (1 + Real.exp s) ^ 2) s := by
  have hpos : 0 < 1 + Real.exp s := by positivity
  rw [logisticSigmoid_def]
  exact ((Real.hasDerivAt_exp s).div ((Real.hasDerivAt_exp s).const_add (1 : ℝ))
    hpos.ne').congr_deriv (by field_simp [hpos.ne']; ring)

private theorem logisticSigmoid_mem_Ioo (s : ℝ) : logisticSigmoid s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [logisticSigmoid_apply]
  have hexp : 0 < Real.exp s := Real.exp_pos s
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

private theorem abs_logisticSigmoid_sub_le (s t : ℝ) :
    |logisticSigmoid s - logisticSigmoid t| ≤ (1 / 4 : ℝ) * |s - t| := by
  have hderiv_le : ∀ u : ℝ, ‖Real.exp u / (1 + Real.exp u) ^ 2‖ ≤ (1 / 4 : ℝ) := fun u ↦ by
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (1 - Real.exp u)]
  simpa [Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hasDerivAt_logisticSigmoid u).hasDerivWithinAt)
      (fun u _ ↦ hderiv_le u) (mem_univ t) (mem_univ s))

private theorem monotone_logisticSigmoid : Monotone logisticSigmoid := by
  intro s t hst
  rw [logisticSigmoid_apply, logisticSigmoid_apply, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_le_exp.2 hst]

private theorem log_one_add_exp_subgradient (s t : ℝ) :
    Real.log (1 + Real.exp s) + logisticSigmoid s * (t - s) ≤ Real.log (1 + Real.exp t) := by
  rcases le_total s t with hst | hts
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ Real.log (1 + Real.exp u))
        logisticSigmoid hlt
        (fun u _ ↦ (hasDerivAt_log_one_add_exp u).continuousAt.continuousWithinAt)
        (fun u _ ↦ hasDerivAt_log_one_add_exp u)
      have hpos : 0 < t - s := sub_pos.2 hlt
      rw [eq_div_iff hpos.ne'] at hEq
      linarith [mul_le_mul_of_nonneg_right (monotone_logisticSigmoid hc.1.le) hpos.le]
  · rcases eq_or_lt_of_le hts with rfl | hlt
    · simp
    · obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ Real.log (1 + Real.exp u))
        logisticSigmoid hlt
        (fun u _ ↦ (hasDerivAt_log_one_add_exp u).continuousAt.continuousWithinAt)
        (fun u _ ↦ hasDerivAt_log_one_add_exp u)
      have hpos : 0 < s - t := sub_pos.2 hlt
      rw [eq_div_iff hpos.ne'] at hEq
      nlinarith [monotone_logisticSigmoid hc.2.le]

private theorem strongConvexOn_logisticRegObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n : ℕ) (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) :
    StrongConvexOn Set.univ μ (logisticRegObj n a b μ) := by
  set g₀ : H → ℝ := fun x ↦
    (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (1 + Real.exp ⟪a i, x⟫_ℝ) - b i * ⟪a i, x⟫_ℝ)
  have hg₀_conv : ConvexOn ℝ Set.univ g₀ := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
    simp only [g₀, smul_eq_mul]
    have hterm : ∀ i : Fin n,
        Real.log (1 + Real.exp ⟪a i, p • x + q • y⟫_ℝ) - b i * ⟪a i, p • x + q • y⟫_ℝ ≤
          p * (Real.log (1 + Real.exp ⟪a i, x⟫_ℝ) - b i * ⟪a i, x⟫_ℝ) +
            q * (Real.log (1 + Real.exp ⟪a i, y⟫_ℝ) - b i * ⟪a i, y⟫_ℝ) := fun i ↦ by
      set sx := ⟪a i, x⟫_ℝ; set sy := ⟪a i, y⟫_ℝ
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hsubx := mul_le_mul_of_nonneg_left (log_one_add_exp_subgradient (p * sx + q * sy) sx) hp
      have hsuby := mul_le_mul_of_nonneg_left (log_one_add_exp_subgradient (p * sx + q * sy) sy) hq
      have hsum_zero : p * (sx - (p * sx + q * sy)) + q * (sy - (p * sx + q * sy)) = 0 := by
        linear_combination -(p * sx + q * sy) * hpq
      have hcomb : (p + q) * Real.log (1 + Real.exp (p * sx + q * sy)) +
          logisticSigmoid (p * sx + q * sy) *
            (p * (sx - (p * sx + q * sy)) + q * (sy - (p * sx + q * sy))) ≤
          p * Real.log (1 + Real.exp sx) + q * Real.log (1 + Real.exp sy) := by linarith
      rw [hpq, one_mul, hsum_zero, mul_zero, add_zero] at hcomb
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (n : ℝ))]
  have hreg_sc : StrongConvexOn Set.univ μ (fun x : H ↦ (μ / 2) * ‖x‖ ^ 2) :=
    TauCeti.strongConvexOn_half_mul_norm_sq μ
  rw [strongConvexOn_iff_convex] at hreg_sc ⊢
  have hadd := hg₀_conv.add hreg_sc
  refine ⟨hadd.1, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  have hstep := hadd.2 hx hy hp hq hpq
  simp only [Pi.add_apply, g₀, logisticRegObj_apply, smul_eq_mul] at hstep ⊢
  linarith

private theorem hasFDerivAt_logisticRegObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n : ℕ) (a : Fin n → H) (b : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (x : H) :
    HasFDerivAt (logisticRegObj n a b μ) (innerSL ℝ (logisticRegGrad n a b μ x)) x := by
  have hsum_deriv : HasFDerivAt
      (fun z : H ↦ ∑ i : Fin n, (Real.log (1 + Real.exp ⟪a i, z⟫_ℝ) - b i * ⟪a i, z⟫_ℝ))
      (∑ i : Fin n, (logisticSigmoid ⟪a i, x⟫_ℝ - b i) • innerSL ℝ (a i)) x := by
    have hfn : (fun z : H ↦ ∑ i : Fin n,
        (Real.log (1 + Real.exp ⟪a i, z⟫_ℝ) - b i * ⟪a i, z⟫_ℝ)) =
        ∑ i ∈ Finset.univ, fun z : H ↦
          Real.log (1 + Real.exp ⟪a i, z⟫_ℝ) - b i * ⟪a i, z⟫_ℝ := by ext z; simp
    rw [hfn]
    refine HasFDerivAt.sum fun i _ ↦ ?_
    have hin : HasFDerivAt (fun z : H ↦ ⟪a i, z⟫_ℝ) (innerSL ℝ (a i)) x :=
      (innerSL ℝ (a i)).hasFDerivAt
    have hlog : HasFDerivAt (fun z : H ↦ Real.log (1 + Real.exp ⟪a i, z⟫_ℝ))
        (logisticSigmoid ⟪a i, x⟫_ℝ • innerSL ℝ (a i)) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_log_one_add_exp ⟪a i, x⟫_ℝ).comp_hasFDerivAt x hin
    exact (hlog.sub (hin.const_mul (b i))).congr_fderiv (by ext v; simp [sub_mul])
  have hscaled := hsum_deriv.const_mul (1 / (n : ℝ))
  have hquad := (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := H) hμ).hasFDerivAt x
  rw [logisticRegObj_def]
  exact (hscaled.add hquad).congr_fderiv (by ext v; simp [logisticRegGrad_apply, Finset.mul_sum])

/-- Operator-norm smoothness and strong convexity for `ℓ₂²`-regularized logistic regression: for
`n ≥ 1` and `μ > 0`, `logisticRegObj n a b μ` satisfies `IsSmoothStronglyConvex μ L` with
`L = (1 / (4 * n)) * ‖logisticDesignCLM a‖ ^ 2 + μ` and gradient `logisticRegGrad n a b μ`. -/
theorem isSmoothStronglyConvex_logisticRegObj_opNorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) (a : Fin n → H) (b : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    IsSmoothStronglyConvex μ ((1 / (4 * (n : ℝ))) * ‖logisticDesignCLM a‖ ^ 2 + μ)
      (logisticRegObj n a b μ) (logisticRegGrad n a b μ) := by
  set L := (1 / (4 * (n : ℝ))) * ‖logisticDesignCLM a‖ ^ 2 + μ
  have hL_pos : 0 < L := add_pos_of_nonneg_of_pos (by positivity) hμ
  rw [isSmoothStronglyConvex_iff]
  refine ⟨hμ, hL_pos, strongConvexOn_logisticRegObj n a b μ, ?_⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL_pos.le, hasFDerivAt_logisticRegObj n a b hμ.le, fun x y ↦ ?_⟩
  set S : H := ∑ i : Fin n, (logisticSigmoid ⟪a i, x⟫_ℝ - logisticSigmoid ⟪a i, y⟫_ℝ) • a i
  have hdiff : logisticRegGrad n a b μ x - logisticRegGrad n a b μ y =
      (1 / (n : ℝ)) • S + μ • (x - y) := by
    rw [logisticRegGrad_apply, logisticRegGrad_apply, add_sub_add_comm, ← smul_sub, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, sub_sub_sub_cancel_right]
  rw [hdiff]
  have hdesign_sqrt : ∀ v : H,
      Real.sqrt (∑ i : Fin n, |⟪a i, v⟫_ℝ| ^ 2) ≤ ‖logisticDesignCLM a‖ * ‖v‖ := fun v ↦ by
    have hsq_eq : ∑ i : Fin n, |⟪a i, v⟫_ℝ| ^ 2 = ‖logisticDesignCLM a v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [logisticDesignCLM_apply, Real.norm_eq_abs]
    rw [hsq_eq, Real.sqrt_sq (norm_nonneg _)]
    exact (logisticDesignCLM a).le_opNorm v
  have hsum_norm : ‖S‖ ≤ (1 / 4 : ℝ) * ‖logisticDesignCLM a‖ ^ 2 * ‖x - y‖ := by
    by_cases hS0 : S = 0
    · rw [hS0, norm_zero]; positivity
    · have hS_pos : 0 < ‖S‖ := norm_pos_iff.2 hS0
      have hsq : ‖S‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖logisticDesignCLM a‖ ^ 2 * ‖x - y‖) * ‖S‖ := by
        calc ‖S‖ ^ 2 = ⟪S, S⟫_ℝ := (real_inner_self_eq_norm_sq S).symm
          _ = ∑ i : Fin n,
              (logisticSigmoid ⟪a i, x⟫_ℝ - logisticSigmoid ⟪a i, y⟫_ℝ) * ⟪a i, S⟫_ℝ := by
              simp only [S, sum_inner, inner_smul_left, RCLike.conj_to_real]
          _ ≤ ∑ i : Fin n, ((1 / 4 : ℝ) * (|⟪a i, x - y⟫_ℝ| * |⟪a i, S⟫_ℝ|)) :=
              Finset.sum_le_sum fun i _ ↦ by
                have hle_abs := le_abs_self
                  ((logisticSigmoid ⟪a i, x⟫_ℝ - logisticSigmoid ⟪a i, y⟫_ℝ) * ⟪a i, S⟫_ℝ)
                rw [abs_mul] at hle_abs
                have hsig := abs_logisticSigmoid_sub_le ⟪a i, x⟫_ℝ ⟪a i, y⟫_ℝ
                rw [← inner_sub_right] at hsig
                exact hle_abs.trans ((mul_le_mul_of_nonneg_right hsig (abs_nonneg _)).trans_eq
                  (by ring))
          _ = (1 / 4 : ℝ) * ∑ i : Fin n, |⟪a i, x - y⟫_ℝ| * |⟪a i, S⟫_ℝ| := by
              rw [← Finset.mul_sum]
          _ ≤ (1 / 4 : ℝ) * (Real.sqrt (∑ i : Fin n, |⟪a i, x - y⟫_ℝ| ^ 2) *
                Real.sqrt (∑ i : Fin n, |⟪a i, S⟫_ℝ| ^ 2)) :=
              mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
          _ ≤ (1 / 4 : ℝ) * ((‖logisticDesignCLM a‖ * ‖x - y‖) *
                (‖logisticDesignCLM a‖ * ‖S‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hdesign_sqrt (x - y)) (hdesign_sqrt S)
                  (Real.sqrt_nonneg _) (by positivity)) (by positivity)
          _ = ((1 / 4 : ℝ) * ‖logisticDesignCLM a‖ ^ 2 * ‖x - y‖) * ‖S‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hS_pos
  calc ‖(1 / (n : ℝ)) • S + μ • (x - y)‖
      ≤ ‖(1 / (n : ℝ)) • S‖ + ‖μ • (x - y)‖ := norm_add_le _ _
    _ ≤ (1 / (n : ℝ)) * ((1 / 4 : ℝ) * ‖logisticDesignCLM a‖ ^ 2 * ‖x - y‖) +
        μ * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)),
          Real.norm_of_nonneg hμ.le]
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_norm (by positivity)) le_rfl
    _ = L * ‖x - y‖ := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        simp only [L]; field_simp [hn_ne]

/-- Row-sum smoothness and strong convexity for `ℓ₂²`-regularized logistic regression: for `n ≥ 1`
and `μ > 0`, `logisticRegObj n a b μ` satisfies `IsSmoothStronglyConvex μ L` with
`L = (1 / (4 * n)) * ∑ i, ‖a i‖ ^ 2 + μ` and gradient `logisticRegGrad n a b μ`. -/
theorem isSmoothStronglyConvex_logisticRegObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) (a : Fin n → H) (b : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    IsSmoothStronglyConvex μ ((1 / (4 * (n : ℝ))) * (∑ i : Fin n, ‖a i‖ ^ 2) + μ)
      (logisticRegObj n a b μ) (logisticRegGrad n a b μ) := by
  have hop := isSmoothStronglyConvex_logisticRegObj_opNorm hn a b hμ
  have hsum_nn : 0 ≤ ∑ i : Fin n, ‖a i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop_le : ‖logisticDesignCLM a‖ ^ 2 ≤ ∑ i : Fin n, ‖a i‖ ^ 2 := by
    have hnorm_le : ‖logisticDesignCLM a‖ ≤ Real.sqrt (∑ i : Fin n, ‖a i‖ ^ 2) :=
      (logisticDesignCLM a).opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ by
        rw [← Real.sqrt_sq (norm_nonneg (logisticDesignCLM a v)),
          ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hsum_nn]
        refine Real.sqrt_le_sqrt ?_
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [logisticDesignCLM_apply, Real.norm_eq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (a i) v) 2
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (Real.sq_sqrt hsum_nn)
  have hL_le : (1 / (4 * (n : ℝ))) * ‖logisticDesignCLM a‖ ^ 2 + μ ≤
      (1 / (4 * (n : ℝ))) * (∑ i : Fin n, ‖a i‖ ^ 2) + μ :=
    add_le_add_left (mul_le_mul_of_nonneg_left hop_le (by positivity)) μ
  rw [isSmoothStronglyConvex_iff] at hop ⊢
  rcases hop with ⟨hμ, hL0, hsc, hgrad⟩
  rw [TauCeti.hasLipschitzGrad_iff] at hgrad ⊢
  exact ⟨hμ, hL0.trans_le hL_le, hsc, (hL0.trans_le hL_le).le, hgrad.2.1, fun x y ↦
    (hgrad.2.2 x y).trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))⟩

/-- Single-coordinate label flip gradient drift: if `b₁` and `b₂` differ only at coordinate `i₀`
with `b₁ i₀ - b₂ i₀ ∈ {-1, 1}`, then
`‖logisticRegGrad n a b₁ μ x - logisticRegGrad n a b₂ μ x‖ ≤ (1 / n) * ‖a i₀‖`. -/
theorem norm_logisticRegGrad_sub_le_of_single_flip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (a : Fin n → H) {b₁ b₂ : Fin n → ℝ} (μ : ℝ)
    {i₀ : Fin n} (hflip : b₁ i₀ - b₂ i₀ ∈ ({-1, 1} : Set ℝ))
    (hother : ∀ i : Fin n, i ≠ i₀ → b₁ i = b₂ i) (x : H) :
    ‖logisticRegGrad n a b₁ μ x - logisticRegGrad n a b₂ μ x‖ ≤ (1 / (n : ℝ)) * ‖a i₀‖ := by
  have hdiff : logisticRegGrad n a b₁ μ x - logisticRegGrad n a b₂ μ x =
      ((1 / (n : ℝ)) * (b₂ i₀ - b₁ i₀)) • a i₀ := by
    rw [logisticRegGrad_apply, logisticRegGrad_apply, add_sub_add_right_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib]
    have hsum : (∑ i : Fin n, ((logisticSigmoid ⟪a i, x⟫_ℝ - b₁ i) • a i -
        (logisticSigmoid ⟪a i, x⟫_ℝ - b₂ i) • a i)) = (b₂ i₀ - b₁ i₀) • a i₀ := by
      rw [Finset.sum_eq_single i₀]
      · rw [← sub_smul]; congr 1; ring
      · intro i _ hi; rw [hother i hi, sub_self]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    rw [hsum, smul_smul]
  have habs : |b₂ i₀ - b₁ i₀| = 1 := by
    rw [abs_sub_comm]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hflip
    rcases hflip with h | h <;> rw [h] <;> norm_num
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, habs, mul_one,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]

/-- Single-coordinate label flip minimizer drift: if `n ≥ 1`, `μ > 0`, and `b₁, b₂` differ only at
coordinate `i₀` with `b₁ i₀ - b₂ i₀ ∈ {-1, 1}`, then the unregularized minimizers satisfy
`μ * ‖compMinimizer (logisticRegObj n a b₁ μ) 0 - compMinimizer (logisticRegObj n a b₂ μ) 0‖ ≤`
`(1 / n) * ‖a i₀‖`. -/
theorem logisticReg_minimizer_drift_le_of_single_flip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (hn : 0 < n) (a : Fin n → H)
    {b₁ b₂ : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ) {i₀ : Fin n}
    (hflip : b₁ i₀ - b₂ i₀ ∈ ({-1, 1} : Set ℝ))
    (hother : ∀ i : Fin n, i ≠ i₀ → b₁ i = b₂ i) :
    μ * ‖compMinimizer (logisticRegObj n a b₁ μ) 0 -
        compMinimizer (logisticRegObj n a b₂ μ) 0‖ ≤ (1 / (n : ℝ)) * ‖a i₀‖ := by
  have hr0 : InGamma0 (0 : H → EReal) := by
    rw [← VariationalAnalysis.charIndicator_univ]
    exact VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨⟨0, trivial⟩, isClosed_univ, convex_univ⟩
  exact (mul_norm_compMinimizer_sub_le (isSmoothStronglyConvex_logisticRegObj hn a b₁ hμ)
    (isSmoothStronglyConvex_logisticRegObj hn a b₂ hμ) hr0).trans
    (norm_logisticRegGrad_sub_le_of_single_flip a μ hflip hother _)

/-- Random-summand sample gradient `(logisticSigmoid ⟪a k, x⟫_ℝ - b k) • a k + μ • x` for
`ℓ₂²`-regularized logistic regression. -/
def logisticSampleGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) (k : Fin n) (x : H) : H :=
  (logisticSigmoid ⟪a k, x⟫_ℝ - b k) • a k + μ • x

/-- Unfolding identity for `logisticSampleGrad`. -/
theorem logisticSampleGrad_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) (k : Fin n) :
    logisticSampleGrad a b μ k =
      fun x ↦ (logisticSigmoid ⟪a k, x⟫_ℝ - b k) • a k + μ • x := by rfl

/-- Evaluation formula for `logisticSampleGrad`. -/
@[simp, grind =]
theorem logisticSampleGrad_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (a : Fin n → H) (b : Fin n → ℝ) (μ : ℝ) (k : Fin n) (x : H) :
    logisticSampleGrad a b μ k x = (logisticSigmoid ⟪a k, x⟫_ℝ - b k) • a k + μ • x := by rfl

/-- Uniform random-summand sample gradient unbiasedness and variance bound for `b i ∈ [0, 1]`. -/
theorem logisticSampleGrad_variance_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 0 < n) (a : Fin n → H) {b : Fin n → ℝ}
    (hb : ∀ i : Fin n, b i ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) (x : H) :
    (1 / (n : ℝ)) • (∑ k : Fin n, logisticSampleGrad a b μ k x) = logisticRegGrad n a b μ x ∧
      (1 / (n : ℝ)) * (∑ k : Fin n,
          ‖logisticRegGrad n a b μ x - logisticSampleGrad a b μ k x‖ ^ 2) ≤
        (1 / (n : ℝ) ^ 2) *
          (((n : ℝ) - 2) * (∑ i : Fin n, ‖a i‖ ^ 2) +
            ∑ i : Fin n, ∑ j : Fin n, ‖a i‖ * ‖a j‖) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  refine ⟨?_, ?_⟩
  · simp only [logisticSampleGrad_apply, logisticRegGrad_apply, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hn_pos.ne', one_smul]
  · set u : Fin n → H := fun i ↦ (logisticSigmoid ⟪a i, x⟫_ℝ - b i) • a i
    set uBar : H := (1 / (n : ℝ)) • ∑ i : Fin n, u i
    have hu_norm : ∀ i : Fin n, ‖u i‖ ≤ ‖a i‖ := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      have hsig := logisticSigmoid_mem_Ioo ⟪a i, x⟫_ℝ
      have hbi := hb i
      have habs : |logisticSigmoid ⟪a i, x⟫_ℝ - b i| ≤ 1 :=
        abs_le.2 ⟨by linarith [hsig.1, hbi.2], by linarith [hsig.2, hbi.1]⟩
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg _)).trans_eq (one_mul _)
    have hdiff : ∀ k : Fin n,
        logisticRegGrad n a b μ x - logisticSampleGrad a b μ k x = uBar - u k := fun k ↦ by
      simp only [logisticRegGrad_apply, logisticSampleGrad_apply, uBar, u]; abel
    simp_rw [hdiff]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
    · subst hn1
      have hzero : uBar - u 0 = 0 := by simp [uBar]
      simp only [Fin.sum_univ_one, hzero, norm_zero, Nat.cast_one]
      ring_nf; exact le_rfl
    · have hvar : ∑ k : Fin n, ‖uBar - u k‖ ^ 2 =
          (∑ k : Fin n, ‖u k‖ ^ 2) - (1 / (n : ℝ)) * ‖∑ i : Fin n, u i‖ ^ 2 := by
        have hexp : ∀ k : Fin n, ‖uBar - u k‖ ^ 2 =
            ‖uBar‖ ^ 2 - 2 * ⟪uBar, u k⟫_ℝ + ‖u k‖ ^ 2 := fun k ↦ norm_sub_sq_real uBar (u k)
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
        have huBar_sq : ‖uBar‖ ^ 2 = (1 / (n : ℝ)) ^ 2 * ‖∑ i : Fin n, u i‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        have huBar_in : ⟪uBar, ∑ i : Fin n, u i⟫_ℝ = (1 / (n : ℝ)) * ‖∑ i : Fin n, u i‖ ^ 2 := by
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        rw [huBar_sq, huBar_in]; field_simp [hn_pos.ne']; ring
      have hnorm_sum_ge : 2 * (∑ i : Fin n, ‖u i‖ ^ 2) -
          (∑ i : Fin n, ∑ j : Fin n, ‖u i‖ * ‖u j‖) ≤ ‖∑ i : Fin n, u i‖ ^ 2 := by
        have hsq : ‖∑ i : Fin n, u i‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ⟪u i, u j⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
        rw [hsq]
        have hpt : ∀ i j : Fin n,
            (if i = j then 2 * ‖u i‖ ^ 2 else 0) - ‖u i‖ * ‖u j‖ ≤ ⟪u i, u j⟫_ℝ := fun i j ↦ by
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, real_inner_self_eq_norm_sq, sq]; linarith
          · simp only [hij, ↓reduceIte, zero_sub]
            linarith [(abs_le.1 (abs_real_inner_le_norm (u i) (u j))).1]
        calc 2 * (∑ i : Fin n, ‖u i‖ ^ 2) - ∑ i : Fin n, ∑ j : Fin n, ‖u i‖ * ‖u j‖
            = ∑ i : Fin n, ∑ j : Fin n,
                ((if i = j then 2 * ‖u i‖ ^ 2 else 0) - ‖u i‖ * ‖u j‖) := by
              have hsplit : ∀ i : Fin n,
                  (∑ j : Fin n, ((if i = j then 2 * ‖u i‖ ^ 2 else 0) - ‖u i‖ * ‖u j‖)) =
                  2 * ‖u i‖ ^ 2 - ∑ j : Fin n, ‖u i‖ * ‖u j‖ := fun i ↦ by
                rw [Finset.sum_sub_distrib, Finset.sum_ite_eq,
                  ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
              simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪u i, u j⟫_ℝ :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      have hn2_nonneg : 0 ≤ (n : ℝ) - 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hsum_u_le : ∑ i : Fin n, ‖u i‖ ^ 2 ≤ ∑ i : Fin n, ‖a i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hu_norm i) 2
      have hprod_u_le : ∑ i : Fin n, ∑ j : Fin n, ‖u i‖ * ‖u j‖ ≤
          ∑ i : Fin n, ∑ j : Fin n, ‖a i‖ * ‖a j‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hu_norm i) (hu_norm j) (norm_nonneg _) (norm_nonneg _)
      calc (1 / (n : ℝ)) * ∑ k : Fin n, ‖uBar - u k‖ ^ 2
          = (1 / (n : ℝ)) * ((∑ k : Fin n, ‖u k‖ ^ 2) -
              (1 / (n : ℝ)) * ‖∑ i : Fin n, u i‖ ^ 2) := by rw [hvar]
        _ ≤ (1 / (n : ℝ)) * ((∑ k : Fin n, ‖u k‖ ^ 2) -
              (1 / (n : ℝ)) * (2 * (∑ i : Fin n, ‖u i‖ ^ 2) -
                ∑ i : Fin n, ∑ j : Fin n, ‖u i‖ * ‖u j‖)) := by gcongr
        _ = (1 / (n : ℝ) ^ 2) *
              (((n : ℝ) - 2) * (∑ i : Fin n, ‖u i‖ ^ 2) +
                ∑ i : Fin n, ∑ j : Fin n, ‖u i‖ * ‖u j‖) := by field_simp [hn_pos.ne']; ring
        _ ≤ (1 / (n : ℝ) ^ 2) *
              (((n : ℝ) - 2) * (∑ i : Fin n, ‖a i‖ ^ 2) +
                ∑ i : Fin n, ∑ j : Fin n, ‖a i‖ * ‖a j‖) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hsum_u_le hn2_nonneg) hprod_u_le) (by positivity)

/-- Upper bound `σ² ≤ 2 * max_i ‖a i‖²` on the logistic sample-gradient variance expression for
`n ≥ 1`. -/
theorem logisticSampleGrad_variance_le_two_mul_max_sq {H : Type*} [SeminormedAddCommGroup H]
    {n : ℕ} (hn : 0 < n) (a : Fin n → H) :
    (1 / (n : ℝ) ^ 2) *
        (((n : ℝ) - 2) * (∑ i : Fin n, ‖a i‖ ^ 2) +
          ∑ i : Fin n, ∑ j : Fin n, ‖a i‖ * ‖a j‖) ≤
      2 * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖a i‖ ^ 2) := by
  set M := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖a i‖ ^ 2)
  have hle_M : ∀ i : Fin n, ‖a i‖ ^ 2 ≤ M := fun i ↦
    Finset.le_sup' (f := fun k : Fin n ↦ ‖a k‖ ^ 2) (Finset.mem_univ i)
  have hM_nn : 0 ≤ M := (sq_nonneg _).trans (hle_M ⟨0, hn⟩)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
  · subst hn1
    have hlhs : (1 / ((1 : ℕ) : ℝ) ^ 2) *
        ((((1 : ℕ) : ℝ) - 2) * (∑ i : Fin 1, ‖a i‖ ^ 2) +
          ∑ i : Fin 1, ∑ j : Fin 1, ‖a i‖ * ‖a j‖) = 0 := by
      simp only [Fin.sum_univ_one, Nat.cast_one]; ring
    rw [hlhs]; positivity
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    have hn2_nn : 0 ≤ (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hsum_sq : ∑ i : Fin n, ‖a i‖ ^ 2 ≤ (n : ℝ) * M :=
      (Finset.sum_le_sum fun i _ ↦ hle_M i).trans_eq (by simp)
    have hprod : ∑ i : Fin n, ∑ j : Fin n, ‖a i‖ * ‖a j‖ ≤ (n : ℝ) ^ 2 * M := by
      calc ∑ i : Fin n, ∑ j : Fin n, ‖a i‖ * ‖a j‖
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, M := Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (‖a i‖ - ‖a j‖), hle_M i, hle_M j]
        _ = (n : ℝ) ^ 2 * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hnum : ((n : ℝ) - 2) * (∑ i : Fin n, ‖a i‖ ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, ‖a i‖ * ‖a j‖ ≤ 2 * (n : ℝ) ^ 2 * M := by
      nlinarith [mul_le_mul_of_nonneg_left hsum_sq hn2_nn]
    calc (1 / (n : ℝ) ^ 2) *
          (((n : ℝ) - 2) * (∑ i : Fin n, ‖a i‖ ^ 2) + ∑ i : Fin n, ∑ j : Fin n, ‖a i‖ * ‖a j‖)
        ≤ (1 / (n : ℝ) ^ 2) * (2 * (n : ℝ) ^ 2 * M) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 2 * M := by field_simp [hn_pos.ne']

end ConcreteModels

/-! ### Joint Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section JointNonVacuity

private def coinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

private instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coinMeasure :=
  ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩

private def coinSpaceMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ coinMeasure

private instance instIsProbabilityMeasureCoinSpace : IsProbabilityMeasure coinSpaceMeasure := by
  rw [coinSpaceMeasure]; infer_instance

@[instance_reducible]
private def coordSigma (i : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance

private def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq t := ⨆ i ∈ {k : ℕ | k < t}, coordSigma i
  mono' _ _ hij := biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hij
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private def witnessTarget (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (((t % 2 : ℕ) : ℝ) * (1 / 100 : ℝ)) • EuclideanSpace.single 1 (1 : ℝ)

private def witnessObj (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * ‖u - ((1 / 4 : ℝ) • x + (3 / 4 : ℝ) • witnessTarget t)‖ ^ 2

private def witnessGrad (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (4 : ℝ) • u - x - (3 : ℝ) • witnessTarget t

private def witnessNoise (t : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  (if ω t then (1 : ℝ) else -1) • EuclideanSpace.single ⟨t % 2, Nat.mod_lt t two_pos⟩ (1 : ℝ)

private def witnessIter : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | t + 1, ω =>
      TauCeti.proximalMap (0 : EuclideanSpace ℝ (Fin 2) → EReal) (Real.toNNReal (1 / 8 : ℝ))
        (witnessIter t ω -
          (1 / 8 : ℝ) • (witnessGrad t (witnessIter t ω) (witnessIter t ω) - witnessNoise t ω))

private def witnessSampleGrad (t : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  witnessGrad t (witnessIter t ω) (witnessIter t ω) - witnessNoise t ω

private def witnessAvgIter : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, ω => witnessIter 0 ω
  | t + 1, ω =>
      (1 - (2 : ℝ) * (1 / 8 : ℝ) / (2 - (4 : ℝ) * (1 / 8 : ℝ))) • witnessAvgIter t ω +
        ((2 : ℝ) * (1 / 8 : ℝ) / (2 - (4 : ℝ) * (1 / 8 : ℝ))) • witnessIter (t + 1) ω

private theorem norm_euclideanSingle_one (j : Fin 2) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]

private theorem norm_witnessNoise (t : ℕ) (ω : ℕ → Bool) : ‖witnessNoise t ω‖ = 1 := by
  rw [witnessNoise, norm_smul, norm_euclideanSingle_one, mul_one, Real.norm_eq_abs]
  cases ω t <;> norm_num

private theorem norm_witnessTarget_sub_succ (t : ℕ) :
    ‖witnessTarget t - witnessTarget (t + 1)‖ = 1 / 100 := by
  have hsub : witnessTarget t - witnessTarget (t + 1) =
      ((((t % 2 : ℕ) : ℝ) - (((t + 1) % 2 : ℕ) : ℝ)) * (1 / 100 : ℝ)) •
        EuclideanSpace.single 1 (1 : ℝ) := by simp only [witnessTarget, ← sub_smul]; congr 1; ring
  rw [hsub, norm_smul, norm_euclideanSingle_one, mul_one, Real.norm_eq_abs]
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · rw [h0, show (t + 1) % 2 = 1 by omega]; norm_num
  · rw [h1, show (t + 1) % 2 = 0 by omega]; norm_num

private theorem norm_witnessTarget_sub_le (i t : ℕ) :
    ‖witnessTarget i - witnessTarget t‖ ≤ 1 / 100 := by
  have hsub : witnessTarget i - witnessTarget t =
      ((((i % 2 : ℕ) : ℝ) - ((t % 2 : ℕ) : ℝ)) * (1 / 100 : ℝ)) •
        EuclideanSpace.single 1 (1 : ℝ) := by simp only [witnessTarget, ← sub_smul]; congr 1; ring
  rw [hsub, norm_smul, norm_euclideanSingle_one, mul_one, Real.norm_eq_abs]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> rw [hi, ht] <;> norm_num

private theorem inGamma0_zero_fin2 :
    InGamma0 (0 : EuclideanSpace ℝ (Fin 2) → EReal) := by
  rw [← VariationalAnalysis.charIndicator_univ]
  exact VariationalAnalysis.inGamma0_charIndicator_iff.2
    ⟨⟨0, trivial⟩, isClosed_univ, convex_univ⟩

private theorem isSmoothStronglyConvex_witnessObj (t : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    IsSmoothStronglyConvex 4 4 (witnessObj t y) (witnessGrad t y) := by
  let A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let c : EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • y + (3 / 4 : ℝ) • witnessTarget t
  have hA₂_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖A₂ v‖ ^ 2 = 4 * ‖v‖ ^ 2 := fun v ↦ by
    simp only [A₂, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs]; norm_num; ring
  have hobj_eq : witnessObj t y = fun u ↦ Optimization.leastSquaresObj A₂ (A₂ c) u + 0 := by
    ext u
    simp only [witnessObj, Optimization.leastSquaresObj_apply, add_zero]
    rw [← map_sub, hA₂_norm]; ring
  have hgrad_eq : witnessGrad t y = TauCeti.leastSquaresGrad A₂ (A₂ c) := by
    ext u j
    have hadj : A₂.adjoint = A₂ := ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]; simp [A₂, inner_smul_left, inner_smul_right]
    rw [TauCeti.leastSquaresGrad_apply, hadj]
    simp [witnessGrad, A₂, c]; ring
  rw [hobj_eq, hgrad_eq]
  exact isSmoothStronglyConvex_leastSquaresObj (by norm_num) (by norm_num)
    (fun v ↦ (hA₂_norm v).ge) (fun v ↦ (hA₂_norm v).le) c 0

private theorem norm_witnessGrad_sub_decision_le (t : ℕ) (x' y u : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessGrad t x' u - witnessGrad t y u‖ ≤ 1 * ‖x' - y‖ := by
  rw [show witnessGrad t x' u - witnessGrad t y u = -(x' - y) by simp only [witnessGrad]; abel,
    norm_neg, one_mul]

private theorem witnessTarget_eq_eqPoint (t : ℕ) :
    witnessTarget t = eqPoint (witnessObj t) 0 := by
  have hfix : eqMap (witnessObj t) 0 (witnessTarget t) = witnessTarget t := by
    rw [eqMap_def]; symm
    refine eq_compMinimizer_of_isMin (isSmoothStronglyConvex_witnessObj t (witnessTarget t))
      inGamma0_zero_fin2 fun z ↦ ?_
    have hc : (1 / 4 : ℝ) • witnessTarget t + (3 / 4 : ℝ) • witnessTarget t =
        witnessTarget t := by rw [← add_smul]; norm_num
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
    simp only [Pi.zero_apply, add_zero, EReal.coe_le_coe_iff, witnessObj, hc, sub_self, norm_zero]
    norm_num
  exact (eqPoint_spec (isSmoothStronglyConvex_witnessObj t) inGamma0_zero_fin2
    zero_le_one (by norm_num) (norm_witnessGrad_sub_decision_le t)).2.1 (witnessTarget t) hfix

private theorem stronglyMeasurable_coordSigma_witnessNoise (t : ℕ) :
    StronglyMeasurable[coordSigma t] (witnessNoise t) := by
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single ⟨t % 2, Nat.mod_lt t two_pos⟩ (1 : ℝ)
  have heq : witnessNoise t = fun ω : ℕ → Bool ↦ if ω t = true then v else -v := by
    ext ω j; simp only [witnessNoise, v]; cases ω t <;> simp
  rw [heq]
  exact StronglyMeasurable.ite ⟨{true}, MeasurableSet.singleton true, rfl⟩
    stronglyMeasurable_const stronglyMeasurable_const

private theorem stronglyMeasurable_witnessNoise (t : ℕ) : StronglyMeasurable (witnessNoise t) :=
  (stronglyMeasurable_coordSigma_witnessNoise t).mono (measurable_pi_apply t).comap_le

private theorem integrable_witnessNoise (t : ℕ) : Integrable (witnessNoise t) coinSpaceMeasure :=
  Integrable.of_bound (stronglyMeasurable_witnessNoise t).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ (norm_witnessNoise t ω).le)

private theorem integral_witnessNoise_eq_zero (t : ℕ) :
    ∫ ω, witnessNoise t ω ∂coinSpaceMeasure = 0 := by
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single ⟨t % 2, Nat.mod_lt t two_pos⟩ (1 : ℝ)
  have hmeas_b : ∀ b : Bool, MeasurableSet {ω : ℕ → Bool | ω t = b} := fun b ↦ by
    change MeasurableSet ((fun ω : ℕ → Bool ↦ ω t) ⁻¹' {b})
    exact measurable_pi_apply t (MeasurableSet.singleton b)
  have hprob_b : ∀ b : Bool, coinSpaceMeasure {ω : ℕ → Bool | ω t = b} = coinMeasure {b} :=
    fun b ↦ by
      have heval : coinSpaceMeasure.map (fun ω ↦ ω t) = coinMeasure :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ coinMeasure) t
      change coinSpaceMeasure ((fun ω : ℕ → Bool ↦ ω t) ⁻¹' {b}) = coinMeasure {b}
      rw [← Measure.map_apply (measurable_pi_apply t) (MeasurableSet.singleton b), heval]
  have hsplit : witnessNoise t = fun ω ↦
      ({ω' : ℕ → Bool | ω' t = true}.indicator (fun _ ↦ v) ω) -
        ({ω' : ℕ → Bool | ω' t = false}.indicator (fun _ ↦ v) ω) := by
    ext ω; simp only [witnessNoise, v, Set.indicator, Set.mem_ofPred_eq]; cases ω t <;> simp
  rw [hsplit, integral_sub ((integrable_const v).indicator (hmeas_b true))
    ((integrable_const v).indicator (hmeas_b false)),
    integral_indicator (hmeas_b true), integral_indicator (hmeas_b false),
    integral_const, integral_const, Measure.real_def, Measure.real_def,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, hprob_b true, hprob_b false]
  have hcoin_eq : coinMeasure {true} = coinMeasure {false} := by simp [coinMeasure]
  rw [hcoin_eq, sub_self]

private theorem indep_coordSigma_coinFiltration (t : ℕ) :
    Indep (coordSigma t) (coinFiltration t) coinSpaceMeasure := by
  have hiIndepFun : iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) coinSpaceMeasure := by
    rw [coinSpaceMeasure]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ coinMeasure) (X := fun _ b ↦ b)
      (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({t} : Set ℕ) {k : ℕ | k < t} := by simp [Set.disjoint_singleton_left]
  have hind : Indep (⨆ i ∈ ({t} : Set ℕ), coordSigma i)
      (⨆ i ∈ {k : ℕ | k < t}, coordSigma i) coinSpaceMeasure :=
    indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hiIndepFun.iIndep hdisj
  change Indep (coordSigma t) (⨆ i ∈ {k : ℕ | k < t}, coordSigma i) coinSpaceMeasure
  simpa only [iSup_singleton] using hind

private theorem condExp_witnessNoise_ae_eq_zero (t : ℕ) :
    coinSpaceMeasure[witnessNoise t | coinFiltration t] =ᵐ[coinSpaceMeasure] 0 := by
  have : IsFiniteMeasure (coinSpaceMeasure.trim (coinFiltration.le t)) :=
    isFiniteMeasure_trim (coinFiltration.le t)
  have hce := condExp_indep_eq (measurable_pi_apply t).comap_le (coinFiltration.le t)
    (stronglyMeasurable_coordSigma_witnessNoise t) (indep_coordSigma_coinFiltration t)
  rwa [integral_witnessNoise_eq_zero t] at hce

private theorem stronglyMeasurable_witnessIter (t : ℕ) :
    StronglyMeasurable[coinFiltration t] (witnessIter t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
      have ih' : StronglyMeasurable[coinFiltration (t + 1)] (witnessIter t) :=
        ih.mono (coinFiltration.mono (Nat.le_succ t))
      have hz' : StronglyMeasurable[coinFiltration (t + 1)] (witnessNoise t) :=
        (stronglyMeasurable_coordSigma_witnessNoise t).mono
          (le_biSup coordSigma (Nat.lt_succ_self t))
      have hgrad_sm : StronglyMeasurable[coinFiltration (t + 1)]
          (fun ω ↦ witnessGrad t (witnessIter t ω) (witnessIter t ω)) :=
        ((ih'.const_smul (4 : ℝ)).sub ih').sub stronglyMeasurable_const
      have hstep_sm : StronglyMeasurable[coinFiltration (t + 1)]
          (fun ω ↦ witnessIter t ω - (1 / 8 : ℝ) •
            (witnessGrad t (witnessIter t ω) (witnessIter t ω) - witnessNoise t ω)) :=
        ih'.sub ((hgrad_sm.sub hz').const_smul (1 / 8 : ℝ))
      have hr0 := inGamma0_zero_fin2
      exact (TauCeti.lipschitzWith_proximalMap (isProper_of_inGamma0 hr0) hr0.convex_epigraph
        hr0.lowerSemicontinuous (by norm_num)).continuous.comp_stronglyMeasurable hstep_sm

private theorem norm_witnessGrad_sub_time_le (i t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessGrad i x u - witnessGrad t x u‖ ≤ 3 / 100 := by
  have hsub : witnessGrad i x u - witnessGrad t x u =
      (3 : ℝ) • (witnessTarget t - witnessTarget i) := by simp only [witnessGrad, smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    norm_sub_rev (witnessTarget t) (witnessTarget i)]
  linarith [norm_witnessTarget_sub_le i t]

private theorem isGradDriftBdd_witnessGrad (i t : ℕ) : IsGradDriftBdd witnessGrad i t :=
  ⟨3 / 100, by rintro _ ⟨⟨x, u⟩, rfl⟩; exact norm_witnessGrad_sub_time_le i t x u⟩

private theorem gradDrift_witnessGrad_le (i t : ℕ) : gradDrift witnessGrad i t ≤ 3 / 100 := by
  rw [gradDrift_def]; exact ciSup_le fun ⟨x, u⟩ ↦ norm_witnessGrad_sub_time_le i t x u

/-- Joint non-vacuity theorem: there exists a stochastic decision-dependent optimization system on
`EuclideanSpace ℝ (Fin 2)` with `0 < γ < μ / 2`, unit-norm Rademacher gradient noise `z_t` exciting
both coordinates, strictly positive equilibrium drift at every step, and parameters in both low
drift-to-noise regimes simultaneously satisfying `IsStochasticFramework`,
`HasBoundedSecondMoments`, `HasSubgaussianDriftNoise`, `HasFuncGapSecondMoments`,
`HasFuncGapSubgaussian`, `IsLowDriftToNoiseDist`, `IsLowDriftToNoiseGap`, `IsPSGRun`, and
`IsAvgPSGRun`. -/
theorem exists_nondegenerate_joint_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ)
      (f : Ω → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : Ω → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2))
      (r₀ : EuclideanSpace ℝ (Fin 2) → EReal)
      (x g xhat xBar z : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (μ L γ ΔBar σ η : ℝ),
      0 < γ ∧ γ < μ / 2 ∧ 0 < η ∧ η ≤ 1 / (2 * L) ∧
      (∀ t ω, ‖z t ω‖ = 1) ∧
      (∀ t ω, ‖xBar t ω - xBar (t + 1) ω‖ = 1 / 100) ∧
      InGamma0 r₀ ∧
      (∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) ∧
      (∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖) ∧
      (∀ t ω, xBar t ω = eqPoint (f ω t) r₀) ∧
      (∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω) ∧
      (∀ ω, IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω)) ∧
      (∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η)
        (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω)) ∧
      IsStochasticFramework P ℱ x xBar z ∧
      HasBoundedSecondMoments P xBar z ΔBar σ ∧
      HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ ∧
      HasFuncGapSecondMoments P gradf z xBar (μ - 2 * γ) ΔBar σ ∧
      HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ ∧
      IsLowDriftToNoiseDist (μ - γ) L ΔBar σ ∧
      IsLowDriftToNoiseGap (μ - 2 * γ) L ΔBar σ := by
  let mΩ : MeasurableSpace (ℕ → Bool) := inferInstance
  have hfilt0 : coinFiltration 0 = ⊥ := by simp [coinFiltration]
  have hmd : IsMartingaleDifference witnessNoise coinFiltration coinSpaceMeasure := by
    rw [isMartingaleDifference_iff]
    exact ⟨fun t ↦ (stronglyMeasurable_coordSigma_witnessNoise t).mono
      (le_biSup coordSigma (Nat.lt_succ_self t)),
      integrable_witnessNoise, condExp_witnessNoise_ae_eq_zero⟩
  have hsf : IsStochasticFramework coinSpaceMeasure coinFiltration witnessIter
      (fun t _ ↦ witnessTarget t) witnessNoise :=
    ⟨hfilt0, stronglyMeasurable_witnessIter, fun _ ↦ stronglyMeasurable_const, hmd⟩
  have hz_norm_meas : ∀ t : ℕ, Measurable (fun ω ↦ ‖witnessNoise t ω‖) := fun t ↦
    (stronglyMeasurable_witnessNoise t).norm.measurable
  have hsubg : HasSubgaussianDriftNoise coinSpaceMeasure coinFiltration
      (fun t _ ↦ witnessTarget t) witnessNoise (3 / 200) 2 := by
    rw [hasSubgaussianDriftNoise_iff]
    refine ⟨by norm_num, by norm_num, fun t s hs0 _ ↦ ?_, fun t τ hτ ↦ ?_⟩
    · exact condExp_exp_sq_le_of_norm_le (coinFiltration.le t) aemeasurable_const
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [norm_witnessTarget_sub_succ t]; norm_num) hs0
    · exact condExp_indicator_norm_le_of_norm_le (coinFiltration.le t) (hz_norm_meas t) two_pos
        (Filter.Eventually.of_forall fun ω ↦ by rw [norm_witnessNoise t ω]; norm_num) hτ
  have hmom : HasBoundedSecondMoments coinSpaceMeasure (fun t _ ↦ witnessTarget t)
      witnessNoise (3 / 200) 2 :=
    hsubg.hasBoundedSecondMoments hz_norm_meas
  have hfut_eq : ∀ i t : ℕ,
      futSigma mΩ coinFiltration (fun k _ ↦ witnessTarget k) i t = coinFiltration i := by
    intro i t; rw [futSigma_def, sup_eq_left]
    exact (@measurable_const _ _ _ (coinFiltration i) (witnessTarget t)).comap_le
  have hfg_subg : HasFuncGapSubgaussian coinSpaceMeasure coinFiltration
      (fun _ t ↦ witnessGrad t) witnessNoise (fun t _ ↦ witnessTarget t)
      (4 - 2 * 1) (3 / 200) 2 := by
    rw [hasFuncGapSubgaussian_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun _ i t _ ↦ isGradDriftBdd_witnessGrad i t,
      fun i t hit s hs0 _ ↦ ?_, fun i t _ ↦ ?_⟩
    · refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      have hti : (1 : ℝ) ≤ (t : ℝ) - (i : ℝ) := by
        have hle : ((i + 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hit)
        push_cast at hle; linarith
      have hG : gradDrift witnessGrad i t ≤
          ((4 : ℝ) - 2 * 1) * (3 / 200) * ((t : ℝ) - (i : ℝ)) := by
        calc gradDrift witnessGrad i t ≤ 3 / 100 := gradDrift_witnessGrad_le i t
          _ ≤ (3 / 100 : ℝ) * ((t : ℝ) - (i : ℝ)) := by nlinarith
          _ = ((4 : ℝ) - 2 * 1) * (3 / 200) * ((t : ℝ) - (i : ℝ)) := by ring
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (gradDrift_nonneg _ i t) hG 2) hs0)
    · rw [hfut_eq i t]
      exact ⟨integrable_witnessNoise i, condExp_witnessNoise_ae_eq_zero i, fun τ hτ ↦
        condExp_indicator_norm_le_of_norm_le (coinFiltration.le i) (hz_norm_meas i) two_pos
          (Filter.Eventually.of_forall fun ω ↦ by rw [norm_witnessNoise i ω]; norm_num) hτ⟩
  have hfg_mom : HasFuncGapSecondMoments coinSpaceMeasure (fun _ t ↦ witnessGrad t)
      witnessNoise (fun t _ ↦ witnessTarget t) (4 - 2 * 1) (3 / 200) 2 :=
    hfg_subg.hasFuncGapSecondMoments (fun _ t y ↦ isSmoothStronglyConvex_witnessObj t y)
      inGamma0_zero_fin2 zero_le_one (by norm_num)
      (fun _ t x' y u ↦ norm_witnessGrad_sub_decision_le t x' y u)
      (fun t _ ↦ witnessTarget_eq_eqPoint t) hsf
  have hpsg : ∀ ω, IsPSGRun (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) → EReal))
      (fun _ ↦ (1 / 8 : ℝ)) (fun t ↦ witnessSampleGrad t ω) (fun t ↦ witnessIter t ω) :=
    fun _ ↦ isPSGRun_iff.2 fun _ ↦ ⟨by norm_num, rfl⟩
  have havg : ∀ ω, IsAvgPSGRun ((4 : ℝ) - 2 * 1) 4
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) → EReal)) (fun _ ↦ (1 / 8 : ℝ))
      (fun t ↦ witnessSampleGrad t ω) (fun t ↦ witnessIter t ω) (fun t ↦ witnessAvgIter t ω) := by
    intro ω; rw [isAvgPSGRun_iff]
    refine ⟨hpsg ω, rfl, fun t ↦ ?_⟩
    simp only [witnessAvgIter]; norm_num
  have hlow_dist : IsLowDriftToNoiseDist ((4 : ℝ) - 1) 4 (3 / 200) 2 := by
    rw [isLowDriftToNoiseDist_iff, Real.lt_sqrt (by norm_num)]; norm_num
  have hlow_gap : IsLowDriftToNoiseGap ((4 : ℝ) - 2 * 1) 4 (3 / 200) 2 := by
    rw [isLowDriftToNoiseGap_iff, Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨ℕ → Bool, mΩ, coinSpaceMeasure, inferInstance, coinFiltration,
    fun _ t ↦ witnessObj t, fun _ t ↦ witnessGrad t, 0, witnessIter, witnessSampleGrad,
    witnessAvgIter, fun t _ ↦ witnessTarget t, witnessNoise, 4, 4, 1, 3 / 200, 2, 1 / 8,
    by norm_num, by norm_num, by norm_num, by norm_num,
    norm_witnessNoise, fun t _ ↦ norm_witnessTarget_sub_succ t,
    inGamma0_zero_fin2, fun _ t y ↦ isSmoothStronglyConvex_witnessObj t y,
    fun _ t x' y u ↦ norm_witnessGrad_sub_decision_le t x' y u,
    fun t _ ↦ witnessTarget_eq_eqPoint t,
    fun t ω ↦ by simp only [witnessSampleGrad]; abel,
    hpsg, havg, hsf, hmom, hsubg, hfg_mom, hfg_subg, hlow_dist, hlow_gap⟩

private def witnessEpochIter (η : ℝ) (t₀ : ℕ)
    (xInit : (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, ω => xInit ω
  | s + 1, ω =>
      TauCeti.proximalMap (0 : EuclideanSpace ℝ (Fin 2) → EReal) (Real.toNNReal η)
        (witnessEpochIter η t₀ xInit s ω -
          η • (witnessGrad (t₀ + s) (witnessEpochIter η t₀ xInit s ω)
            (witnessEpochIter η t₀ xInit s ω) - witnessNoise (t₀ + s) ω))

private def witnessEpochGrad (η : ℝ) (t₀ : ℕ)
    (xInit : (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)) (s : ℕ) (ω : ℕ → Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  witnessGrad (t₀ + s) (witnessEpochIter η t₀ xInit s ω) (witnessEpochIter η t₀ xInit s ω) -
    witnessNoise (t₀ + s) ω

private def witnessEpochAvg (μHat μ η : ℝ) (t₀ : ℕ)
    (xInit : (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, ω => witnessEpochIter η t₀ xInit 0 ω
  | s + 1, ω =>
      (1 - μHat * η / (2 - μ * η)) • witnessEpochAvg μHat μ η t₀ xInit s ω +
        (μHat * η / (2 - μ * η)) • witnessEpochIter η t₀ xInit (s + 1) ω

private theorem stronglyMeasurable_witnessEpochIter {η : ℝ} (hη : 0 < η) (t₀ : ℕ)
    {xInit : (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)}
    (hxInit : StronglyMeasurable[coinFiltration t₀] xInit) (s : ℕ) :
    StronglyMeasurable[coinFiltration (t₀ + s)] (witnessEpochIter η t₀ xInit s) := by
  induction s with
  | zero => exact hxInit
  | succ s ih =>
      have ih' : StronglyMeasurable[coinFiltration (t₀ + s + 1)]
          (witnessEpochIter η t₀ xInit s) := ih.mono (coinFiltration.mono (Nat.le_succ _))
      have hz' : StronglyMeasurable[coinFiltration (t₀ + s + 1)] (witnessNoise (t₀ + s)) :=
        (stronglyMeasurable_coordSigma_witnessNoise (t₀ + s)).mono
          (le_biSup coordSigma (Nat.lt_succ_self (t₀ + s)))
      have hgrad_sm : StronglyMeasurable[coinFiltration (t₀ + s + 1)]
          (fun ω ↦ witnessGrad (t₀ + s) (witnessEpochIter η t₀ xInit s ω)
            (witnessEpochIter η t₀ xInit s ω)) :=
        ((ih'.const_smul (4 : ℝ)).sub ih').sub stronglyMeasurable_const
      have hstep_sm : StronglyMeasurable[coinFiltration (t₀ + s + 1)]
          (fun ω ↦ witnessEpochIter η t₀ xInit s ω -
            η • (witnessGrad (t₀ + s) (witnessEpochIter η t₀ xInit s ω)
              (witnessEpochIter η t₀ xInit s ω) - witnessNoise (t₀ + s) ω)) :=
        ih'.sub ((hgrad_sm.sub hz').const_smul η)
      have hr0 := inGamma0_zero_fin2
      exact (TauCeti.lipschitzWith_proximalMap (isProper_of_inGamma0 hr0) hr0.convex_epigraph
        hr0.lowerSemicontinuous (Real.toNNReal_pos.2 hη)).continuous.comp_stronglyMeasurable
        hstep_sm

private theorem stronglyMeasurable_witnessEpochAvg (μHat μ : ℝ) {η : ℝ} (hη : 0 < η) (t₀ : ℕ)
    {xInit : (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)}
    (hxInit : StronglyMeasurable[coinFiltration t₀] xInit) (s : ℕ) :
    StronglyMeasurable[coinFiltration (t₀ + s)] (witnessEpochAvg μHat μ η t₀ xInit s) := by
  induction s with
  | zero => exact stronglyMeasurable_witnessEpochIter hη t₀ hxInit 0
  | succ s ih =>
      have ih' := ih.mono (coinFiltration.mono (Nat.le_succ (t₀ + s)))
      have hiter := stronglyMeasurable_witnessEpochIter hη t₀ hxInit (s + 1)
      exact (ih'.const_smul (1 - μHat * η / (2 - μ * η))).add
        (hiter.const_smul (μHat * η / (2 - μ * η)))

private def witnessSchedIter (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => x₀
  | t + 1, ω =>
      TauCeti.proximalMap (0 : EuclideanSpace ℝ (Fin 2) → EReal) (Real.toNNReal (η t))
        (witnessSchedIter η x₀ t ω - η t • (witnessGrad t (witnessSchedIter η x₀ t ω)
          (witnessSchedIter η x₀ t ω) - witnessNoise t ω))

private def witnessSchedGrad (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  witnessGrad t (witnessSchedIter η x₀ t ω) (witnessSchedIter η x₀ t ω) - witnessNoise t ω

private theorem stronglyMeasurable_witnessSchedIter {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    StronglyMeasurable[coinFiltration t] (witnessSchedIter η x₀ t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
      have ih' := ih.mono (coinFiltration.mono (Nat.le_succ t))
      have hz' : StronglyMeasurable[coinFiltration (t + 1)] (witnessNoise t) :=
        (stronglyMeasurable_coordSigma_witnessNoise t).mono
          (le_biSup coordSigma (Nat.lt_succ_self t))
      have hgrad_sm : StronglyMeasurable[coinFiltration (t + 1)]
          (fun ω ↦ witnessGrad t (witnessSchedIter η x₀ t ω) (witnessSchedIter η x₀ t ω)) :=
        ((ih'.const_smul (4 : ℝ)).sub ih').sub stronglyMeasurable_const
      have hstep_sm : StronglyMeasurable[coinFiltration (t + 1)]
          (fun ω ↦ witnessSchedIter η x₀ t ω - η t • (witnessGrad t
            (witnessSchedIter η x₀ t ω) (witnessSchedIter η x₀ t ω) - witnessNoise t ω)) :=
        ih'.sub ((hgrad_sm.sub hz').const_smul (η t))
      have hr0 := inGamma0_zero_fin2
      exact (TauCeti.lipschitzWith_proximalMap (isProper_of_inGamma0 hr0) hr0.convex_epigraph
        hr0.lowerSemicontinuous (Real.toNNReal_pos.2 (hη t))).continuous.comp_stronglyMeasurable
        hstep_sm

private def witnessRestartX (μHat μ : ℝ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => x₀
  | k + 1, ω => witnessEpochAvg μHat μ (ηEp k) (∑ j ∈ Finset.range k, TEp j)
      (witnessRestartX μHat μ ηEp TEp x₀ k) (TEp k) ω

private theorem stronglyMeasurable_witnessRestartX (μHat μ : ℝ) {ηEp : ℕ → ℝ}
    (hηEp : ∀ k, 0 < ηEp k) (TEp : ℕ → ℕ) (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    StronglyMeasurable[coinFiltration (∑ j ∈ Finset.range k, TEp j)]
      (witnessRestartX μHat μ ηEp TEp x₀ k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
      rw [Finset.sum_range_succ]
      exact stronglyMeasurable_witnessEpochAvg μHat μ (hηEp k) _ ih (TEp k)

private theorem aemeasurable_witnessGap {t m : ℕ}
    {u : (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)}
    (hu : StronglyMeasurable[coinFiltration m] u) :
    AEMeasurable (fun ω ↦ TauCeti.compositeObj (witnessObj t (witnessTarget t))
        (0 : EuclideanSpace ℝ (Fin 2) → EReal) (u ω) -
      compMinVal (witnessObj t (witnessTarget t))
        (0 : EuclideanSpace ℝ (Fin 2) → EReal)) coinSpaceMeasure := by
  have hfn : (fun ω ↦ TauCeti.compositeObj (witnessObj t (witnessTarget t))
        (0 : EuclideanSpace ℝ (Fin 2) → EReal) (u ω) -
      compMinVal (witnessObj t (witnessTarget t))
        (0 : EuclideanSpace ℝ (Fin 2) → EReal)) =
      fun ω ↦ witnessObj t (witnessTarget t) (u ω) -
        compMinVal (witnessObj t (witnessTarget t)) (0 : EuclideanSpace ℝ (Fin 2) → EReal) := by
    ext ω; simp only [TauCeti.compositeObj_def, Pi.zero_apply, EReal.toReal_zero, add_zero]
  rw [hfn]
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦
      witnessObj t (witnessTarget t) v -
        compMinVal (witnessObj t (witnessTarget t)) (0 : EuclideanSpace ℝ (Fin 2) → EReal)) := by
    dsimp only [witnessObj]; fun_prop
  exact (hcont.measurable.comp (hu.mono (coinFiltration.le m)).measurable).aemeasurable

/-- Schedule-parametric joint non-vacuity theorem: provides a concrete decision-dependent model on
`EuclideanSpace ℝ (Fin 2)` with `0 < γ < μ / 2`, non-zero initial tracking distance `1` and gap `2`,
both low drift-to-noise regimes, and valid adapted PSG, averaged-PSG, and restarted-epoch
trajectories for every positive learning-rate schedule. -/
theorem exists_nondegenerate_joint_model_schedules :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ)
      (f : Ω → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : Ω → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2))
      (r₀ : EuclideanSpace ℝ (Fin 2) → EReal)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 2)) (xBar z : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (μ L γ ΔBar σ : ℝ),
      0 < γ ∧ γ < μ / 2 ∧ 0 < μ ∧ μ ≤ L ∧ 0 < ΔBar ∧ 0 < σ ∧
      (∀ t ω, ‖z t ω‖ = 1) ∧
      (∀ t ω, ‖xBar t ω - xBar (t + 1) ω‖ = 1 / 100) ∧
      ℱ 0 = ⊥ ∧ StronglyMeasurable[ℱ 0] x₀ ∧ StronglyMeasurable[ℱ 0] (xBar 0) ∧
      (∀ ω, r₀ (x₀ ω) ≠ ⊤) ∧
      (∀ ω, ‖x₀ ω - xBar 0 ω‖ ^ 2 = 1) ∧
      (∀ ω, TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x₀ ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀ = 2) ∧
      InGamma0 r₀ ∧
      (∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) ∧
      (∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖) ∧
      (∀ t ω, xBar t ω = eqPoint (f ω t) r₀) ∧
      (∀ t, StronglyMeasurable[ℱ t] (xBar t)) ∧
      HasBoundedSecondMoments P xBar z ΔBar σ ∧
      HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ ∧
      HasFuncGapSecondMoments P gradf z xBar (μ - 2 * γ) ΔBar σ ∧
      HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ ∧
      IsLowDriftToNoiseDist (μ - γ) L ΔBar σ ∧
      IsLowDriftToNoiseGap (μ - 2 * γ) L ΔBar σ ∧
      (∀ η : ℕ → ℝ, (∀ t, 0 < η t) →
        ∃ x g : ℕ → Ω → EuclideanSpace ℝ (Fin 2),
          (∀ ω, x 0 ω = x₀ ω) ∧
          (∀ ω, IsPSGRun (fun _ ↦ r₀) η (fun t ↦ g t ω) (fun t ↦ x t ω)) ∧
          IsStochasticFramework P ℱ x xBar z ∧
          (∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)) ∧
      (∀ ηc : ℝ, 0 < ηc →
        ∃ x g xhat : ℕ → Ω → EuclideanSpace ℝ (Fin 2),
          (∀ ω, x 0 ω = x₀ ω) ∧
          (∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ ηc)
            (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω)) ∧
          IsStochasticFramework P ℱ x xBar z ∧
          (∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω) ∧
          Integrable (fun ω ↦ TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
            compMinVal (f ω 0 (xBar 0 ω)) r₀) P ∧
          (∀ t, AEMeasurable (fun ω ↦ TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
            compMinVal (f ω t (xBar t ω)) r₀) P) ∧
          (∀ t, AEMeasurable (fun ω ↦ TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
            compMinVal (f ω t (xBar t ω)) r₀) P)) ∧
      (∀ (K : ℕ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ), (∀ k, 0 < ηEp k) →
        ∃ (gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2))
          (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
          (∀ ω, X 0 ω = x₀ ω) ∧
          (∀ ω k, k < K →
            IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ ηEp k)
              (fun s ↦ gEpoch k s ω) (fun s ↦ xEpoch k s ω) (fun s ↦ xhatEpoch k s ω) ∧
            xEpoch k 0 ω = X k ω ∧ X (k + 1) ω = xhatEpoch k (TEp k) ω) ∧
          (∀ k < K, ∀ s ≤ TEp k,
            StronglyMeasurable[ℱ ((∑ j ∈ Finset.range k, TEp j) + s)] (xEpoch k s)) ∧
          (∀ k < K, ∀ s < TEp k, ∀ ω,
            z ((∑ j ∈ Finset.range k, TEp j) + s) ω =
              gradf ω ((∑ j ∈ Finset.range k, TEp j) + s) (xEpoch k s ω) (xEpoch k s ω) -
                gEpoch k s ω) ∧
          (∀ k ≤ K, AEMeasurable (fun ω ↦
            TauCeti.compositeObj (f ω (∑ j ∈ Finset.range k, TEp j)
              (xBar (∑ j ∈ Finset.range k, TEp j) ω)) r₀ (X k ω) -
            compMinVal (f ω (∑ j ∈ Finset.range k, TEp j)
              (xBar (∑ j ∈ Finset.range k, TEp j) ω)) r₀) P) ∧
          (∀ k < K, AEMeasurable (fun ω ↦
            TauCeti.compositeObj (f ω (∑ j ∈ Finset.range (k + 1), TEp j)
              (xBar (∑ j ∈ Finset.range (k + 1), TEp j) ω)) r₀ (X k ω) -
            compMinVal (f ω (∑ j ∈ Finset.range (k + 1), TEp j)
              (xBar (∑ j ∈ Finset.range (k + 1), TEp j) ω)) r₀) P)) := by
  let mΩ : MeasurableSpace (ℕ → Bool) := inferInstance
  let x₀Val : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hx0_target0 : witnessTarget 0 = 0 := by simp [witnessTarget]
  have hfilt0 : coinFiltration 0 = ⊥ := by simp [coinFiltration]
  have hmd : IsMartingaleDifference witnessNoise coinFiltration coinSpaceMeasure := by
    rw [isMartingaleDifference_iff]
    exact ⟨fun t ↦ (stronglyMeasurable_coordSigma_witnessNoise t).mono
      (le_biSup coordSigma (Nat.lt_succ_self t)),
      integrable_witnessNoise, condExp_witnessNoise_ae_eq_zero⟩
  have hz_norm_meas : ∀ t : ℕ, Measurable (fun ω ↦ ‖witnessNoise t ω‖) := fun t ↦
    (stronglyMeasurable_witnessNoise t).norm.measurable
  have hsubg : HasSubgaussianDriftNoise coinSpaceMeasure coinFiltration
      (fun t _ ↦ witnessTarget t) witnessNoise (3 / 200) 2 := by
    rw [hasSubgaussianDriftNoise_iff]
    refine ⟨by norm_num, by norm_num, fun t s hs0 _ ↦ ?_, fun t τ hτ ↦ ?_⟩
    · exact condExp_exp_sq_le_of_norm_le (coinFiltration.le t) aemeasurable_const
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [norm_witnessTarget_sub_succ t]; norm_num) hs0
    · exact condExp_indicator_norm_le_of_norm_le (coinFiltration.le t) (hz_norm_meas t) two_pos
        (Filter.Eventually.of_forall fun ω ↦ by rw [norm_witnessNoise t ω]; norm_num) hτ
  have hmom : HasBoundedSecondMoments coinSpaceMeasure (fun t _ ↦ witnessTarget t)
      witnessNoise (3 / 200) 2 :=
    hsubg.hasBoundedSecondMoments hz_norm_meas
  have hfut_eq : ∀ i t : ℕ,
      futSigma mΩ coinFiltration (fun k _ ↦ witnessTarget k) i t = coinFiltration i := by
    intro i t; rw [futSigma_def, sup_eq_left]
    exact (@measurable_const _ _ _ (coinFiltration i) (witnessTarget t)).comap_le
  have hfg_subg : HasFuncGapSubgaussian coinSpaceMeasure coinFiltration
      (fun _ t ↦ witnessGrad t) witnessNoise (fun t _ ↦ witnessTarget t)
      (4 - 2 * 1) (3 / 200) 2 := by
    rw [hasFuncGapSubgaussian_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun _ i t _ ↦ isGradDriftBdd_witnessGrad i t,
      fun i t hit s hs0 _ ↦ ?_, fun i t _ ↦ ?_⟩
    · refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      have hti : (1 : ℝ) ≤ (t : ℝ) - (i : ℝ) := by
        have hle : ((i + 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hit)
        push_cast at hle; linarith
      have hG : gradDrift witnessGrad i t ≤
          ((4 : ℝ) - 2 * 1) * (3 / 200) * ((t : ℝ) - (i : ℝ)) := by
        calc gradDrift witnessGrad i t ≤ 3 / 100 := gradDrift_witnessGrad_le i t
          _ ≤ (3 / 100 : ℝ) * ((t : ℝ) - (i : ℝ)) := by nlinarith
          _ = ((4 : ℝ) - 2 * 1) * (3 / 200) * ((t : ℝ) - (i : ℝ)) := by ring
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (gradDrift_nonneg _ i t) hG 2) hs0)
    · rw [hfut_eq i t]
      exact ⟨integrable_witnessNoise i, condExp_witnessNoise_ae_eq_zero i, fun τ hτ ↦
        condExp_indicator_norm_le_of_norm_le (coinFiltration.le i) (hz_norm_meas i) two_pos
          (Filter.Eventually.of_forall fun ω ↦ by rw [norm_witnessNoise i ω]; norm_num) hτ⟩
  have hfg_mom : HasFuncGapSecondMoments coinSpaceMeasure (fun _ t ↦ witnessGrad t)
      witnessNoise (fun t _ ↦ witnessTarget t) (4 - 2 * 1) (3 / 200) 2 :=
    hfg_subg.hasFuncGapSecondMoments (fun _ t y ↦ isSmoothStronglyConvex_witnessObj t y)
      inGamma0_zero_fin2 zero_le_one (by norm_num)
      (fun _ t x' y u ↦ norm_witnessGrad_sub_decision_le t x' y u)
      (fun t _ ↦ witnessTarget_eq_eqPoint t)
      ⟨hfilt0, fun t ↦ (stronglyMeasurable_const :
          StronglyMeasurable[coinFiltration t] fun _ ↦ x₀Val),
        fun _ ↦ stronglyMeasurable_const, hmd⟩
  have hlow_dist : IsLowDriftToNoiseDist ((4 : ℝ) - 1) 4 (3 / 200) 2 := by
    rw [isLowDriftToNoiseDist_iff, Real.lt_sqrt (by norm_num)]; norm_num
  have hlow_gap : IsLowDriftToNoiseGap ((4 : ℝ) - 2 * 1) 4 (3 / 200) 2 := by
    rw [isLowDriftToNoiseGap_iff, Real.lt_sqrt (by norm_num)]; norm_num
  have hmin0 : compMinVal (witnessObj 0 (witnessTarget 0))
      (0 : EuclideanSpace ℝ (Fin 2) → EReal) = 0 := by
    have hcomp0 : compMinimizer (witnessObj 0 (witnessTarget 0))
        (0 : EuclideanSpace ℝ (Fin 2) → EReal) = witnessTarget 0 := by
      rw [witnessTarget_eq_eqPoint 0]
      exact (eqPoint_eq_compMinimizer (isSmoothStronglyConvex_witnessObj 0)
        inGamma0_zero_fin2 zero_le_one (by norm_num)
        (norm_witnessGrad_sub_decision_le 0)).symm
    rw [compMinVal_def, hcomp0, TauCeti.compositeObj_def]
    simp [witnessObj, hx0_target0]
  have hgap0_val : TauCeti.compositeObj (witnessObj 0 (witnessTarget 0))
      (0 : EuclideanSpace ℝ (Fin 2) → EReal) x₀Val -
      compMinVal (witnessObj 0 (witnessTarget 0)) (0 : EuclideanSpace ℝ (Fin 2) → EReal) = 2 := by
    rw [hmin0, sub_zero, TauCeti.compositeObj_def]
    simp [witnessObj, hx0_target0, x₀Val]
  refine ⟨ℕ → Bool, mΩ, coinSpaceMeasure, inferInstance, coinFiltration,
    fun _ t ↦ witnessObj t, fun _ t ↦ witnessGrad t, 0, fun _ ↦ x₀Val,
    fun t _ ↦ witnessTarget t, witnessNoise, 4, 4, 1, 3 / 200, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    norm_witnessNoise, fun t _ ↦ norm_witnessTarget_sub_succ t, hfilt0, stronglyMeasurable_const,
    stronglyMeasurable_const, fun _ ↦ by simp,
    fun _ ↦ by simp [hx0_target0, x₀Val],
    fun _ ↦ hgap0_val, inGamma0_zero_fin2,
    fun _ t y ↦ isSmoothStronglyConvex_witnessObj t y,
    fun _ t x' y u ↦ norm_witnessGrad_sub_decision_le t x' y u,
    fun t _ ↦ witnessTarget_eq_eqPoint t, fun _ ↦ stronglyMeasurable_const,
    hmom, hsubg, hfg_mom, hfg_subg, hlow_dist, hlow_gap, ?_, ?_, ?_⟩
  · intro η hη
    refine ⟨witnessSchedIter η x₀Val, witnessSchedGrad η x₀Val, fun _ ↦ rfl,
      fun _ ↦ isPSGRun_iff.2 fun t ↦ ⟨hη t, rfl⟩,
      ⟨hfilt0, stronglyMeasurable_witnessSchedIter hη x₀Val,
        fun _ ↦ stronglyMeasurable_const, hmd⟩,
      fun t ω ↦ by simp only [witnessSchedGrad]; abel⟩
  · intro ηc hηc
    refine ⟨witnessEpochIter ηc 0 (fun _ ↦ x₀Val), witnessEpochGrad ηc 0 (fun _ ↦ x₀Val),
      witnessEpochAvg ((4 : ℝ) - 2 * 1) 4 ηc 0 (fun _ ↦ x₀Val),
      fun _ ↦ rfl,
      fun _ ↦ isAvgPSGRun_iff.2 ⟨isPSGRun_iff.2 fun _ ↦ ⟨hηc, rfl⟩, rfl, fun _ ↦ rfl⟩,
      ⟨hfilt0, fun t ↦ by
          have h := stronglyMeasurable_witnessEpochIter hηc 0
            (stronglyMeasurable_const : StronglyMeasurable[coinFiltration 0] fun _ ↦ x₀Val) t
          rw [Nat.zero_add] at h
          exact h,
        fun _ ↦ stronglyMeasurable_const, hmd⟩,
      fun t ω ↦ by simp only [witnessEpochGrad, Nat.zero_add]; abel,
      integrable_const (2 : ℝ) |>.congr (Filter.Eventually.of_forall fun _ ↦ hgap0_val.symm),
      fun t ↦ aemeasurable_witnessGap (m := 0) stronglyMeasurable_const,
      fun t ↦ aemeasurable_witnessGap (m := 0 + t)
        (stronglyMeasurable_witnessEpochAvg _ _ hηc 0 stronglyMeasurable_const t)⟩
  · intro K ηEp TEp hηEp
    let X := witnessRestartX ((4 : ℝ) - 2 * 1) 4 ηEp TEp x₀Val
    let xEpoch := fun k ↦ witnessEpochIter (ηEp k) (∑ j ∈ Finset.range k, TEp j) (X k)
    let gEpoch := fun k ↦ witnessEpochGrad (ηEp k) (∑ j ∈ Finset.range k, TEp j) (X k)
    let xhatEpoch := fun k ↦
      witnessEpochAvg ((4 : ℝ) - 2 * 1) 4 (ηEp k) (∑ j ∈ Finset.range k, TEp j) (X k)
    refine ⟨gEpoch, xEpoch, xhatEpoch, X, fun _ ↦ rfl, fun ω k _ ↦
      ⟨isAvgPSGRun_iff.2 ⟨isPSGRun_iff.2 fun _ ↦ ⟨hηEp k, rfl⟩, rfl, fun _ ↦ rfl⟩, rfl, rfl⟩,
      fun k _ s _ ↦ stronglyMeasurable_witnessEpochIter (hηEp k) _
        (stronglyMeasurable_witnessRestartX _ _ hηEp TEp x₀Val k) s,
      fun k _ s _ ω ↦ by simp only [gEpoch, witnessEpochGrad]; abel,
      fun k _ ↦ aemeasurable_witnessGap (stronglyMeasurable_witnessRestartX _ _ hηEp TEp x₀Val k),
      fun k _ ↦
        aemeasurable_witnessGap (stronglyMeasurable_witnessRestartX _ _ hηEp TEp x₀Val k)⟩

end JointNonVacuity

end Papers.arxiv_2108_07356
