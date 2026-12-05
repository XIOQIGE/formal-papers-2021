module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Lekang, Andrew Lamperski,
   "Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic
   Adaptive Control", arXiv:2109.12198, https://arxiv.org/abs/2109.12198. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2109_12198.ReflectedSDE

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Explicit 1D Ornstein–Uhlenbeck RSDE Solution, Second Moment, and Generator

Constructs the canonical `H = ℝ` Brownian motion witness from `gluedWienerProcess` and
`stdWienerInfinitePi`, bridges `IsStdHilbertBrownianMotion` and `ProbabilityTheory.IsBrownianReal`,
connects Doob's pathwise Ornstein–Uhlenbeck process `ProbabilityTheory.ornsteinUhlenbeckPathwise`
(at `(γ, μ, σ) = (1, 0, 1)`) to `IsReflectedSDESolution` on `Set.univ`, and evaluates the second
moment and Foster–Lyapunov generator limit using `PaperLib.Probability.Diffusion.*`.

## Main declarations

* `Papers.arxiv_2109_12198.isStdHilbertBrownianMotion_of_isBrownianReal`,
  `Papers.arxiv_2109_12198.isStdHilbertBrownianMotion_gluedWienerProcess`,
  `Papers.arxiv_2109_12198.isBrownianReal_of_isStdHilbertBrownianMotion`
* `Papers.arxiv_2109_12198.ae_eq_ornsteinUhlenbeckPathwise_of_isReflectedSDESolution`,
  `Papers.arxiv_2109_12198.isReflectedSDESolution_ornsteinUhlenbeckPathwise`
* `Papers.arxiv_2109_12198.integral_ornsteinUhlenbeckPathwise_sq`,
  `Papers.arxiv_2109_12198.tendsto_ou_generator`

## Source correspondence

* `general.tex`, Section 3.A–3.D (`\label{diffX}`, lines 21–70, 124–133): explicit 1D
  Ornstein–Uhlenbeck RSDE
  solution on `𝒳 = Set.univ` via `ProbabilityTheory.ornsteinUhlenbeckPathwise` and generator
  evaluation.

## Formalization Notes

Supports the counterexample analysis of Theorem `\label{thm:genContraction}` Part 2
(`general.tex:124–133`, `arXiv:2109.12198v1`); all declarations hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12198

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Canonical 1D Brownian motion witness and RSDE bridge -/

section BrownianWitness

private lemma real_inner_eq_mul (u v : ℝ) : ⟪u, v⟫_ℝ = u * v := mul_comm v u

/-- Any standard real Brownian motion `IsBrownianReal W P` satisfies
`IsStdHilbertBrownianMotion W P` with Hilbert space `H = ℝ`. -/
theorem isStdHilbertBrownianMotion_of_isBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : ProbabilityTheory.IsBrownianReal W P) :
    IsStdHilbertBrownianMotion W P where
  isProb := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  aemeas := hB.toIsPreBrownianReal.aemeasurable
  init_zero := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  cont := hB.cont
  proj_isBrownian u hu := by
    have habs : |u| = 1 := by simpa [Real.norm_eq_abs] using hu
    rcases abs_eq zero_le_one |>.mp habs with rfl | rfl
    · simpa [real_inner_eq_mul] using hB
    · convert hB.neg using 1
      ext t ω; simp
  indep_incr := hB.toIsPreBrownianReal.hasIndepIncrements
  cov_eq s t u v := by
    simp only [real_inner_eq_mul]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hB.toIsPreBrownianReal.covariance_eval s t]
    push_cast; ring

/-- Canonical `H = ℝ` witness of `IsStdHilbertBrownianMotion` given by
`ProbabilityTheory.gluedWienerProcess` on `ProbabilityTheory.stdWienerInfinitePi`. -/
theorem isStdHilbertBrownianMotion_gluedWienerProcess :
    IsStdHilbertBrownianMotion ProbabilityTheory.gluedWienerProcess
      ProbabilityTheory.stdWienerInfinitePi :=
  isStdHilbertBrownianMotion_of_isBrownianReal ProbabilityTheory.isBrownianReal_gluedWienerProcess

/-- Any `IsStdHilbertBrownianMotion W P` on `H = ℝ` is a `ProbabilityTheory.IsBrownianReal W P`. -/
theorem isBrownianReal_of_isStdHilbertBrownianMotion {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsStdHilbertBrownianMotion W P) :
    ProbabilityTheory.IsBrownianReal W P := by
  simpa [real_inner_eq_mul] using hW.proj_isBrownian 1 (by norm_num)

end BrownianWitness

/-! ### 2. Pathwise Ornstein–Uhlenbeck RSDE uniqueness and solvability -/

section OUUniquenessAndRSDE

/-- Pathwise uniqueness on `Set.univ`: any `IsReflectedSDESolution` for the linear drift `x ↦ -x`,
identity diffusion, and a.s. initial value `x₀` agrees a.s. with
`ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W`. -/
theorem ae_eq_ornsteinUhlenbeckPathwise_of_isReflectedSDESolution {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {x₀ : ℝ}
    (hW : IsStdHilbertBrownianMotion W P)
    (hX : IsReflectedSDESolution Set.univ (fun x : ℝ ↦ -x)
      (ContinuousLinearEquiv.refl ℝ ℝ) W P X)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = x₀) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t ω := by
  filter_upwards [sde_integral_of_univ hX, hX.cont, hW.cont, hW.init_zero, hX0]
    with ω hsde hXc hWc hW0 h0
  have hY_eq : ∀ t : ℝ≥0, X t ω =
      x₀ - 1 * (∫ s in (0 : ℝ)..(t : ℝ), (X s.toNNReal ω - 0)) + 1 * (W t ω - W 0 ω) := by
    intro t
    have hsde_t := hsde t
    simp only [ContinuousLinearEquiv.refl_apply, h0] at hsde_t
    simp only [sub_zero, one_mul, hW0]
    rw [hsde_t, intervalIntegral.integral_neg, sub_eq_add_neg]
  exact fun t ↦ congrFun
    (ProbabilityTheory.eq_ornsteinUhlenbeckPathwise_of_integral_eq 1 0 1 x₀ hWc hXc hY_eq) t

/-- For any `IsStdHilbertBrownianMotion W P` on `ℝ` and initial value `x₀ : ℝ`,
`ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W` is an `IsReflectedSDESolution` on
`Set.univ` with drift `x ↦ -x` and identity diffusion. -/
theorem isReflectedSDESolution_ornsteinUhlenbeckPathwise {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsStdHilbertBrownianMotion W P) (x₀ : ℝ) :
    IsReflectedSDESolution Set.univ (fun x : ℝ ↦ -x) (ContinuousLinearEquiv.refl ℝ ℝ)
      W P (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W) where
  mem_domain := Eventually.of_forall fun _ _ ↦ Set.mem_univ _
  aemeas t :=
    ((isBrownianReal_of_isStdHilbertBrownianMotion hW).memLp_ornsteinUhlenbeckPathwise
      1 0 1 x₀ t).aestronglyMeasurable.aemeasurable
  cont := hW.cont.mono fun _ hWc ↦
    ProbabilityTheory.continuous_ornsteinUhlenbeckPathwise 1 0 1 x₀ hWc
  drift_integrable := hW.cont.mono fun _ hWc t ↦
    ((ProbabilityTheory.continuous_ornsteinUhlenbeckPathwise 1 0 1 x₀ hWc).comp
      continuous_real_toNNReal).neg.intervalIntegrable 0 (t : ℝ)
  exists_reflection := by
    refine ⟨fun _ ↦ 0, fun _ _ ↦ 0, Eventually.of_forall fun _ _ ↦ by simp,
      Eventually.of_forall fun _ _ ↦ ?_, Eventually.of_forall fun _ _ ↦ Or.inl norm_zero,
      Eventually.of_forall fun _ _ ↦ integrableOn_zero, ?_⟩
    · rw [normalCone_univ_eq_singleton_zero]; rfl
    · filter_upwards [hW.init_zero, hW.cont] with ω h0 hWc t
      simp only [ContinuousLinearEquiv.refl_apply, integral_zero, sub_zero,
        ProbabilityTheory.ornsteinUhlenbeckPathwise_zero]
      have h := ProbabilityTheory.ornsteinUhlenbeckPathwise_eq_integral 1 0 1 x₀ hWc t
      simp only [one_mul, sub_zero, h0] at h
      rw [h, intervalIntegral.integral_neg, sub_eq_add_neg]

end OUUniquenessAndRSDE

/-! ### 3. Second moment and Foster–Lyapunov generator limit -/

section OUMomentsAndGenerator

/-- Second moment of `ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t`:
`E[(X_t)²] = e^{-2t} x₀² + (1 - e^{-2t}) / 2`. -/
theorem integral_ornsteinUhlenbeckPathwise_sq {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : ProbabilityTheory.IsBrownianReal W P)
    (x₀ : ℝ) (t : ℝ≥0) :
    ∫ ω, (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t ω) ^ 2 ∂P =
      Real.exp (-2 * (t : ℝ)) * x₀ ^ 2 + (1 - Real.exp (-2 * (t : ℝ))) / 2 := by
  have hprob : IsProbabilityMeasure P :=
    hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hL2 := hB.memLp_ornsteinUhlenbeckPathwise 1 0 1 x₀ t
  have hvar_sub := variance_eq_sub hL2
  have hmean : ∫ ω, ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t ω ∂P =
      Real.exp (-(t : ℝ)) * x₀ := by
    rw [hB.integral_ornsteinUhlenbeckPathwise, ProbabilityTheory.ornsteinUhlenbeckMean_apply]
    simp
  have hvar : Var[ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t; P] =
      (1 - Real.exp (-2 * (t : ℝ))) / 2 := by
    rw [hB.variance_ornsteinUhlenbeckPathwise one_pos,
      ProbabilityTheory.coe_ornsteinUhlenbeckVar one_pos t.coe_nonneg 1]
    simp only [one_pow, mul_one]; ring
  have hsq_exp : (Real.exp (-(t : ℝ)) * x₀) ^ 2 = Real.exp (-2 * (t : ℝ)) * x₀ ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hsq : ∫ ω, (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t ω) ^ 2 ∂P =
      (∫ ω, ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t ω ∂P) ^ 2 +
        Var[ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t; P] := by
    change P[(ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t) ^ 2] =
      P[ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t] ^ 2 +
        Var[ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x₀ W t; P]
    linarith [hvar_sub]
  rw [hsq, hmean, hvar, hsq_exp]

/-- Exact Foster–Lyapunov generator evaluation for the 1D Ornstein–Uhlenbeck RSDE solution on
`Set.univ`: for `V(y) = K y² + 1`, `C = K + 2`, `λ = 2`, `(𝒜 V)(x) = C - λ V(x)`. -/
theorem tendsto_ou_generator {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hW : IsStdHilbertBrownianMotion W P)
    (hX : IsReflectedSDESolution Set.univ (fun x : ℝ ↦ -x)
      (ContinuousLinearEquiv.refl ℝ ℝ) W P X)
    (K x : ℝ) (hX0 : ∀ᵐ ω ∂P, X 0 ω = x) :
    IsGeneratorAt P X (fun y ↦ K * y ^ 2 + 1) x ((K + 2) - 2 * (K * x ^ 2 + 1)) := by
  have hprob : IsProbabilityMeasure P := hW.isProb
  have hB : ProbabilityTheory.IsBrownianReal W P := isBrownianReal_of_isStdHilbertBrownianMotion hW
  have hae := ae_eq_ornsteinUhlenbeckPathwise_of_isReflectedSDESolution hW hX hX0
  have heval : ∀ t : ℝ≥0, ∫ ω, (K * (X t ω) ^ 2 + 1) ∂P =
      K * (Real.exp (-2 * (t : ℝ)) * x ^ 2 + (1 - Real.exp (-2 * (t : ℝ))) / 2) + 1 := by
    intro t
    have hcongr : (fun ω ↦ K * (X t ω) ^ 2 + 1) =ᵐ[P]
        (fun ω ↦ K * (ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 1 x W t ω) ^ 2 + 1) :=
      hae.mono fun ω hω ↦ by dsimp only; rw [hω t]
    have hL2 := hB.memLp_ornsteinUhlenbeckPathwise 1 0 1 x t
    rw [integral_congr_ae hcongr,
      integral_add (hL2.integrable_sq.const_mul K) (integrable_const 1),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_ornsteinUhlenbeckPathwise_sq hB x t]
  have hderiv : HasDerivAt (fun h : ℝ ↦ Real.exp (-2 * h)) (-2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).exp
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (-2 * h) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (-2)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hy ↦ ne_of_gt (Set.mem_Ioi.mp hy))
    simpa [smul_eq_mul] using h0
  have hlim : Tendsto (fun h : ℝ ↦ (K * x ^ 2 - K / 2) * (h⁻¹ * (Real.exp (-2 * h) - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((K + 2) - 2 * (K * x ^ 2 + 1))) :=
    (show (K * x ^ 2 - K / 2) * (-2) = (K + 2) - 2 * (K * x ^ 2 + 1) by ring) ▸
      hslope.const_mul (K * x ^ 2 - K / 2)
  rw [IsGeneratorAt_def]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [heval h.toNNReal, Real.coe_toNNReal h (le_of_lt hh)]
  ring

end OUMomentsAndGenerator

end Papers.arxiv_2109_12198
