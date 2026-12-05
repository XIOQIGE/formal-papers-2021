module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hubregtsen, Frederik Wilde, Shozab
   Qasim, Jens Eisert, "Single-component gradient rules for variational quantum algorithms",
   arXiv:2106.01388, https://arxiv.org/abs/2106.01388, DOI:
   https://doi.org/10.1088/2058-9565/ac6824. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01388.TrigStructure
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Parameter Shift Rule and Finite-Difference Corollaries

This module formalizes Section 1 of Thomas Hubregtsen, Frederik Wilde, Shozab Qasim, and
Jens Eisert, *"Single-component gradient rules for variational quantum algorithms"*
(`arXiv:2106.01388`, `main.tex:150-278`):

- **Theorem 1** (`generalizedPSR_eq_deriv_sub_secondDeriv`,
  `main.tex:150-157`): exact relation expressing `g_gPSR(θ, γ₁, γ₂)` as a linear combination of
  `f'(θ)` and `f''(θ)`.
- **Corollary 1.1** (`main.tex:194-222`): recovering `f'(θ)` via `centeredPSR`, `f''(θ)` via
  `2r g_gPSR(θ, π / (2r), 0)`, the higher-order derivative recurrence
  `f^{(n + 2)}(θ) = -4r² f^{(n)}(θ)` (`n ≥ 1`), and explicit gPSR formulas for every derivative
  order `n ≥ 1` (see `README.md` `## Formalization Notes` for the pre-factor and recurrence
  discrepancies at `main.tex:205, 212`).
- **Corollary 1.2** (`main.tex:225-253`): equivalence of gPSR (`γ₁ = γ₂ = h`) with centered
  finite differences `g_cFD`, exact bias, and exact variance (both on general probability spaces
  and on Born-rule independent one-shot quantum measurements).
- **Corollary 1.3** (`main.tex:255-278`): equivalence of gPSR (`(0, h)` and `(h, 0)`) with
  backward and forward finite differences `g_bFD`, `g_fFD`, exact biases, and exact variances
  (see `README.md` `## Formalization Notes` for the `r`-factor, variance denominator `h²` vs.
  `4h²`, and forward-FD second-derivative sign discrepancies at `main.tex:263, 271, 274, 277`).
-/

public section

open scoped ProbabilityTheory
open MeasureTheory

namespace Papers.arxiv_2106_01388

/-! ### 1. Theorem 1: Deriving Rules from the Generalized Parameter Shift Rule -/

/-- Theorem 1 (`\label{eq:gpsr_equality_1}`, `main.tex:150-157`): for every `f ∈ ℱ_r` and shifts
`γ₁, γ₂ ∈ ℝ`,
`g_gPSR(θ, γ₁, γ₂) = ((sin(2rγ₁) + sin(2rγ₂)) / 2) f'(θ) - ((cos(2rγ₁) - cos(2rγ₂)) / (4r)) f''(θ)`.
-/
theorem generalizedPSR_eq_deriv_sub_secondDeriv {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ γ₁ γ₂ : ℝ) :
    generalizedPSR r f θ γ₁ γ₂ =
      (Real.sin (2 * r * γ₁) + Real.sin (2 * r * γ₂)) / 2 * deriv f θ -
        (Real.cos (2 * r * γ₁) - Real.cos (2 * r * γ₂)) / (4 * r) * iteratedDeriv 2 f θ := by
  have hr : r ≠ 0 := r_ne_zero_of_mem_rGateExpectationValues hf
  rcases exists_trig_coeffs_of_mem_rGateExpectationValues hf with ⟨c₀, c₁, c₂, hfeq⟩
  have hfun : f = fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x) :=
    funext hfeq
  rw [hfun, deriv_trig, iteratedDeriv_two_trig, generalizedPSR_eq_mul_sub]
  have h1 : 2 * r * (θ + γ₁) = 2 * r * θ + 2 * r * γ₁ := by ring
  have h2 : 2 * r * (θ - γ₂) = 2 * r * θ - 2 * r * γ₂ := by ring
  rw [h1, h2, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  field_simp [hr]
  ring

/-! ### 2. Corollary 1.1: First, Second, and Higher-Order Derivatives from gPSR -/

/-- Corollary 1.1 (`main.tex:201`): first derivative from symmetric gPSR shifts
`γ₁ = γ₂ = γ` whenever `sin(2rγ) ≠ 0`. -/
theorem deriv_eq_generalizedPSR_div_sin {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ γ : ℝ) (hsin : Real.sin (2 * r * γ) ≠ 0) :
    deriv f θ = generalizedPSR r f θ γ γ / Real.sin (2 * r * γ) := by
  have h := generalizedPSR_eq_deriv_sub_secondDeriv hf θ γ γ
  have hsimp : generalizedPSR r f θ γ γ = Real.sin (2 * r * γ) * deriv f θ := by
    rw [h]
    ring
  rw [hsimp, mul_div_cancel_left₀ _ hsin]

/-- The centered parameter shift rule (`main.tex:132-133`) is exact for every `f ∈ ℱ_r` and every
shift `γ` with `sin(2rγ) ≠ 0`. -/
theorem centeredPSR_eq_deriv {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ γ : ℝ) (hsin : Real.sin (2 * r * γ) ≠ 0) :
    centeredPSR r f θ γ = deriv f θ := by
  rw [centeredPSR_eq_generalizedPSR_div_sin, ← deriv_eq_generalizedPSR_div_sin hf θ γ hsin]

/-- Corollary 1.1 (repaired `main.tex:205`): exact second derivative via gPSR with shifts
`γ₁ = π / (2r)` and `γ₂ = 0`: `f''(θ) = 2r g_gPSR(θ, π / (2r), 0)`. -/
theorem iteratedDeriv_two_eq_two_mul_r_mul_generalizedPSR {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ : ℝ) :
    iteratedDeriv 2 f θ = 2 * r * generalizedPSR r f θ (Real.pi / (2 * r)) 0 := by
  have hr : r ≠ 0 := r_ne_zero_of_mem_rGateExpectationValues hf
  have h := generalizedPSR_eq_deriv_sub_secondDeriv hf θ (Real.pi / (2 * r)) 0
  have harg : 2 * r * (Real.pi / (2 * r)) = Real.pi := by
    field_simp [hr]
  rw [harg, Real.sin_pi, Real.cos_pi, mul_zero, Real.sin_zero, Real.cos_zero] at h
  rw [h]
  field_simp [hr]
  ring

/-- Corollary 1.1 (repaired `main.tex:212`): higher-order derivative recurrence for every `f ∈ ℱ_r`
and every `n ≥ 1`: `f^{(n + 2)}(θ) = -4r² f^{(n)}(θ)`. -/
theorem iteratedDeriv_add_two_eq_neg_four_r_sq_mul {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    iteratedDeriv (n + 2) f θ = -(4 * r ^ 2) * iteratedDeriv n f θ := by
  rcases exists_trig_coeffs_of_mem_rGateExpectationValues hf with ⟨c₀, c₁, c₂, hfeq⟩
  have hfun : f = fun x ↦ c₀ + c₁ * Real.cos (2 * r * x) + c₂ * Real.sin (2 * r * x) :=
    funext hfeq
  rw [hfun]
  exact iteratedDeriv_add_two_trig c₀ c₁ c₂ r hn θ

/-- Corollary 1.1 (`main.tex:194-196`): every odd-order derivative `f^{(2k + 1)}(θ)` is expressed
directly by gPSR with a known prefactor. -/
theorem iteratedDeriv_odd_eq_generalizedPSR {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (k : ℕ) (θ γ : ℝ)
    (hsin : Real.sin (2 * r * γ) ≠ 0) :
    iteratedDeriv (2 * k + 1) f θ =
      (-(4 * r ^ 2)) ^ k / Real.sin (2 * r * γ) * generalizedPSR r f θ γ γ := by
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, iteratedDeriv_one, pow_zero]
    rw [deriv_eq_generalizedPSR_div_sin hf θ γ hsin]
    ring
  | succ k ih =>
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hidx, iteratedDeriv_add_two_eq_neg_four_r_sq_mul hf (by omega), ih, pow_succ]
    ring

/-- Corollary 1.1 (`main.tex:194-196`): every positive even-order derivative `f^{(2k + 2)}(θ)` is
expressed directly by gPSR with shifts `(π / (2r), 0)` and a known prefactor. -/
theorem iteratedDeriv_even_eq_generalizedPSR {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (k : ℕ) (θ : ℝ) :
    iteratedDeriv (2 * k + 2) f θ =
      (-(4 * r ^ 2)) ^ k * (2 * r) * generalizedPSR r f θ (Real.pi / (2 * r)) 0 := by
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, pow_zero, one_mul]
    exact iteratedDeriv_two_eq_two_mul_r_mul_generalizedPSR hf θ
  | succ k ih =>
    have hidx : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
    rw [hidx, iteratedDeriv_add_two_eq_neg_four_r_sq_mul hf (by omega), ih, pow_succ]
    ring

/-! ### 3. General Independent-Estimator Expectation and Variance Helpers -/

private lemma variance_sub_div_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : MemLp X₁ 2 μ) (hX₂ : MemLp X₂ 2 μ)
    (hind : X₁ ⟂ᵢ[μ] X₂) (c : ℝ) :
    Var[fun ω ↦ (X₁ ω - X₂ ω) / c; μ] = (Var[X₁; μ] + Var[X₂; μ]) / c ^ 2 := by
  have hfun : (fun ω ↦ (X₁ ω - X₂ ω) / c) = fun ω ↦ c⁻¹ * (X₁ ω + (-X₂ ω)) := by
    funext ω
    ring
  rw [hfun, ProbabilityTheory.variance_const_mul]
  have hind_neg : X₁ ⟂ᵢ[μ] (fun ω ↦ -X₂ ω) := hind.comp measurable_id measurable_neg
  have hX₂_neg : MemLp (fun ω ↦ -X₂ ω) 2 μ := hX₂.neg
  rw [hind_neg.variance_fun_add hX₁ hX₂_neg, ProbabilityTheory.variance_fun_neg]
  ring

private lemma integral_sub_div_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ μ) (hX₂ : Integrable X₂ μ) (c : ℝ) :
    ∫ ω, (X₁ ω - X₂ ω) / c ∂μ = ((∫ ω, X₁ ω ∂μ) - (∫ ω, X₂ ω ∂μ)) / c := by
  have hfun : (fun ω ↦ (X₁ ω - X₂ ω) / c) = fun ω ↦ c⁻¹ * (X₁ ω - X₂ ω) := by
    funext ω
    ring
  rw [hfun, integral_const_mul, integral_sub hX₁ hX₂]
  ring

private lemma integral_prod_fst_eigenvalues {q : ℕ} (ψ : Cslib.Quantum.Qubits q) (hψ : ‖ψ‖ = 1)
    {G A : QubitOp q} (hG : G.IsHermitian) (hA : A.IsHermitian) (θ₁ θ₂ : ℝ) :
    ∫ p : (Fin q → Bool) × (Fin q → Bool), hA.eigenvalues p.1
      ∂((oneShotMeasure ψ hψ hG hA θ₁).prod (oneShotMeasure ψ hψ hG hA θ₂)) =
      expectationValue ψ G A θ₁ := by
  have hint : Integrable (fun p : (Fin q → Bool) × (Fin q → Bool) ↦ hA.eigenvalues p.1)
      ((oneShotMeasure ψ hψ hG hA θ₁).prod (oneShotMeasure ψ hψ hG hA θ₂)) :=
    Integrable.of_finite
  rw [MeasureTheory.integral_prod _ hint]
  simp only [integral_const, probReal_univ, one_smul]
  exact integral_oneShotMeasure_eigenvalues ψ hψ hG hA θ₁

private lemma integral_prod_snd_eigenvalues {q : ℕ} (ψ : Cslib.Quantum.Qubits q) (hψ : ‖ψ‖ = 1)
    {G A : QubitOp q} (hG : G.IsHermitian) (hA : A.IsHermitian) (θ₁ θ₂ : ℝ) :
    ∫ p : (Fin q → Bool) × (Fin q → Bool), hA.eigenvalues p.2
      ∂((oneShotMeasure ψ hψ hG hA θ₁).prod (oneShotMeasure ψ hψ hG hA θ₂)) =
      expectationValue ψ G A θ₂ := by
  have hint : Integrable (fun p : (Fin q → Bool) × (Fin q → Bool) ↦ hA.eigenvalues p.2)
      ((oneShotMeasure ψ hψ hG hA θ₁).prod (oneShotMeasure ψ hψ hG hA θ₂)) :=
    Integrable.of_finite
  rw [MeasureTheory.integral_prod _ hint]
  simp only [integral_const, probReal_univ, one_smul]
  exact integral_oneShotMeasure_eigenvalues ψ hψ hG hA θ₂

private lemma oneShot_prod_expectation_and_variance {q : ℕ} (ψ : Cslib.Quantum.Qubits q)
    (hψ : ‖ψ‖ = 1) {G A : QubitOp q} (hG : G.IsHermitian) (hA : A.IsHermitian)
    (θ₁ θ₂ c : ℝ) :
    let μ := (oneShotMeasure ψ hψ hG hA θ₁).prod (oneShotMeasure ψ hψ hG hA θ₂)
    let gHat : (Fin q → Bool) × (Fin q → Bool) → ℝ :=
      fun p ↦ (hA.eigenvalues p.1 - hA.eigenvalues p.2) / c
    (∫ p, gHat p ∂μ = (expectationValue ψ G A θ₁ - expectationValue ψ G A θ₂) / c) ∧
      (Var[gHat; μ] =
        (oneShotVariance ψ hψ hG hA θ₁ + oneShotVariance ψ hψ hG hA θ₂) / c ^ 2) := by
  intro μ gHat
  have hX₁_mem : MemLp (fun p : (Fin q → Bool) × (Fin q → Bool) ↦ hA.eigenvalues p.1) 2 μ :=
    MemLp.of_discrete
  have hX₂_mem : MemLp (fun p : (Fin q → Bool) × (Fin q → Bool) ↦ hA.eigenvalues p.2) 2 μ :=
    MemLp.of_discrete
  have hind : (fun p : (Fin q → Bool) × (Fin q → Bool) ↦ hA.eigenvalues p.1) ⟂ᵢ[μ]
      (fun p ↦ hA.eigenvalues p.2) :=
    ProbabilityTheory.indepFun_prod (measurable_of_finite _) (measurable_of_finite _)
  have hv1 : Var[fun p : (Fin q → Bool) × (Fin q → Bool) ↦ hA.eigenvalues p.1; μ] =
      oneShotVariance ψ hψ hG hA θ₁ := by
    rw [oneShotVariance_eq_variance]
    exact (MeasureTheory.measurePreserving_fst (μ := oneShotMeasure ψ hψ hG hA θ₁)
      (ν := oneShotMeasure ψ hψ hG hA θ₂)).variance_fun_comp
      (measurable_of_finite hA.eigenvalues).aemeasurable
  have hv2 : Var[fun p : (Fin q → Bool) × (Fin q → Bool) ↦ hA.eigenvalues p.2; μ] =
      oneShotVariance ψ hψ hG hA θ₂ := by
    rw [oneShotVariance_eq_variance]
    exact (MeasureTheory.measurePreserving_snd (μ := oneShotMeasure ψ hψ hG hA θ₁)
      (ν := oneShotMeasure ψ hψ hG hA θ₂)).variance_fun_comp
      (measurable_of_finite hA.eigenvalues).aemeasurable
  refine ⟨?_, ?_⟩
  · rw [integral_sub_div_const Integrable.of_finite Integrable.of_finite c,
      integral_prod_fst_eigenvalues, integral_prod_snd_eigenvalues]
  · rw [variance_sub_div_const hX₁_mem hX₂_mem hind c, hv1, hv2]

/-! ### 4. Corollary 1.2: Centered Finite Differences from gPSR -/

/-- Corollary 1.2 (`main.tex:232-233`): gPSR with `γ₁ = γ₂ = h` equals `2rh g_cFD(θ, h)`. -/
theorem generalizedPSR_eq_centeredFiniteDiff (r : ℝ) (f : ℝ → ℝ) (θ h : ℝ) (hh : h ≠ 0) :
    generalizedPSR r f θ h h = 2 * r * h * centeredFiniteDiff f θ h := by
  rw [generalizedPSR_eq_mul_sub, centeredFiniteDiff_eq_div]
  field_simp [hh]

/-- Corollary 1.2 (`main.tex:238-243`): exact bias of the centered finite difference rule for
every `f ∈ ℱ_r` and `h ≠ 0`. -/
theorem centeredFiniteDiff_bias {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ h : ℝ) (hh : h ≠ 0) :
    centeredFiniteDiff f θ h - deriv f θ =
      (Real.sin (2 * r * h) / (2 * r * h) - 1) * deriv f θ := by
  have hr : r ≠ 0 := r_ne_zero_of_mem_rGateExpectationValues hf
  have hrel := generalizedPSR_eq_centeredFiniteDiff r f θ h hh
  have hgpsr := generalizedPSR_eq_deriv_sub_secondDeriv hf θ h h
  have h2rh : 2 * r * h ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hr) hh
  have hEq : 2 * r * h * centeredFiniteDiff f θ h = Real.sin (2 * r * h) * deriv f θ := by
    rw [← hrel, hgpsr]
    ring
  have hcfd : centeredFiniteDiff f θ h = Real.sin (2 * r * h) / (2 * r * h) * deriv f θ := by
    calc
      centeredFiniteDiff f θ h = (2 * r * h * centeredFiniteDiff f θ h) / (2 * r * h) := by
        field_simp [h2rh]
      _ = Real.sin (2 * r * h) / (2 * r * h) * deriv f θ := by
        rw [hEq]
        ring
  rw [hcfd]
  ring

/-- Corollary 1.2 (`main.tex:238-244`): exact bias of any unbiased stochastic centered
finite-difference estimator `(X₊ - X₋) / (2h)`. -/
theorem centeredFiniteDiff_estimator_bias {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ h : ℝ) (hh : h ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ μ) (hX₂ : Integrable X₂ μ)
    (hE₁ : ∫ ω, X₁ ω ∂μ = f (θ + h)) (hE₂ : ∫ ω, X₂ ω ∂μ = f (θ - h)) :
    (∫ ω, (X₁ ω - X₂ ω) / (2 * h) ∂μ) - deriv f θ =
      (Real.sin (2 * r * h) / (2 * r * h) - 1) * deriv f θ := by
  rw [integral_sub_div_const hX₁ hX₂ (2 * h), hE₁, hE₂, ← centeredFiniteDiff_eq_div]
  exact centeredFiniteDiff_bias hf θ h hh

/-- Corollary 1.2 (`\label{eq:cFD-variance}`, `main.tex:248-249`): exact variance of an
independent centered finite-difference estimator `(X₊ - X₋) / (2h)`. -/
theorem centeredFiniteDiff_estimator_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : MemLp X₁ 2 μ) (hX₂ : MemLp X₂ 2 μ)
    (hind : X₁ ⟂ᵢ[μ] X₂) (h : ℝ) :
    Var[fun ω ↦ (X₁ ω - X₂ ω) / (2 * h); μ] = (Var[X₁; μ] + Var[X₂; μ]) / (4 * h ^ 2) := by
  rw [variance_sub_div_const hX₁ hX₂ hind (2 * h)]
  ring

/-- Corollary 1.2 specialized to two independent Born-rule one-shot quantum measurements of `A` at
`θ + h` and `θ - h`: exact bias and exact variance in terms of `oneShotVariance` (`σ₁²`). -/
theorem centeredFiniteDiff_oneShot_bias_and_variance {q : ℕ} (ψ : Cslib.Quantum.Qubits q)
    (hψ : ‖ψ‖ = 1) {G A : QubitOp q} {r : ℝ} (hG : IsRGate G r) (hA : A.IsHermitian)
    (θ h : ℝ) (hh : h ≠ 0) :
    let μ := (oneShotMeasure ψ hψ hG.isHermitian hA (θ + h)).prod
      (oneShotMeasure ψ hψ hG.isHermitian hA (θ - h))
    let gHat : (Fin q → Bool) × (Fin q → Bool) → ℝ :=
      fun p ↦ (hA.eigenvalues p.1 - hA.eigenvalues p.2) / (2 * h)
    ((∫ p, gHat p ∂μ) - deriv (expectationValue ψ G A) θ =
        (Real.sin (2 * r * h) / (2 * r * h) - 1) * deriv (expectationValue ψ G A) θ) ∧
      (Var[gHat; μ] =
        (oneShotVariance ψ hψ hG.isHermitian hA (θ + h) +
          oneShotVariance ψ hψ hG.isHermitian hA (θ - h)) / (4 * h ^ 2)) := by
  obtain ⟨hE, hV⟩ := oneShot_prod_expectation_and_variance ψ hψ hG.isHermitian hA (θ + h)
    (θ - h) (2 * h)
  have hf : expectationValue ψ G A ∈ rGateExpectationValues q r :=
    mem_rGateExpectationValues_iff.mpr ⟨ψ, G, A, hψ, hG, hA, fun _ ↦ rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hE, ← centeredFiniteDiff_eq_div]
    exact centeredFiniteDiff_bias hf θ h hh
  · rw [hV]
    ring

/-! ### 5. Corollary 1.3: Backward and Forward Finite Differences from gPSR -/

/-- Corollary 1.3 (repaired `main.tex:262-263`): gPSR with `γ₁ = 0, γ₂ = h` equals
`r h g_bFD(θ, h)`. -/
theorem generalizedPSR_zero_left_eq_backwardFiniteDiff (r : ℝ) (f : ℝ → ℝ) (θ h : ℝ)
    (hh : h ≠ 0) :
    generalizedPSR r f θ 0 h = r * h * backwardFiniteDiff f θ h := by
  rw [generalizedPSR_eq_mul_sub, backwardFiniteDiff_eq_div, add_zero]
  field_simp [hh]

/-- Corollary 1.3 (repaired `main.tex:271`): exact bias of the backward finite difference rule for
every `f ∈ ℱ_r` and `h ≠ 0`. -/
theorem backwardFiniteDiff_bias {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ h : ℝ) (hh : h ≠ 0) :
    backwardFiniteDiff f θ h - deriv f θ =
      (Real.sin (2 * r * h) / (2 * r * h) - 1) * deriv f θ +
        (Real.cos (2 * r * h) - 1) / (4 * r ^ 2 * h) * iteratedDeriv 2 f θ := by
  have hr : r ≠ 0 := r_ne_zero_of_mem_rGateExpectationValues hf
  have hrel := generalizedPSR_zero_left_eq_backwardFiniteDiff r f θ h hh
  have hgpsr := generalizedPSR_eq_deriv_sub_secondDeriv hf θ 0 h
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_add] at hgpsr
  have hEq : r * h * backwardFiniteDiff f θ h =
      Real.sin (2 * r * h) / 2 * deriv f θ -
        (1 - Real.cos (2 * r * h)) / (4 * r) * iteratedDeriv 2 f θ := by
    rw [← hrel, hgpsr]
  have hrh : r * h ≠ 0 := mul_ne_zero hr hh
  have hbfd : backwardFiniteDiff f θ h =
      (Real.sin (2 * r * h) / 2 * deriv f θ -
        (1 - Real.cos (2 * r * h)) / (4 * r) * iteratedDeriv 2 f θ) / (r * h) := by
    calc
      backwardFiniteDiff f θ h = (r * h * backwardFiniteDiff f θ h) / (r * h) := by
        field_simp [hrh]
      _ = _ := by rw [hEq]
  rw [hbfd]
  field_simp [hr, hh]
  ring

/-- Corollary 1.3 (repaired `main.tex:264-271`): exact bias of any unbiased stochastic backward
finite-difference estimator `(X₀ - X₋) / h`. -/
theorem backwardFiniteDiff_estimator_bias {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ h : ℝ) (hh : h ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ μ) (hX₂ : Integrable X₂ μ)
    (hE₁ : ∫ ω, X₁ ω ∂μ = f θ) (hE₂ : ∫ ω, X₂ ω ∂μ = f (θ - h)) :
    (∫ ω, (X₁ ω - X₂ ω) / h ∂μ) - deriv f θ =
      (Real.sin (2 * r * h) / (2 * r * h) - 1) * deriv f θ +
        (Real.cos (2 * r * h) - 1) / (4 * r ^ 2 * h) * iteratedDeriv 2 f θ := by
  rw [integral_sub_div_const hX₁ hX₂ h, hE₁, hE₂, ← backwardFiniteDiff_eq_div]
  exact backwardFiniteDiff_bias hf θ h hh

/-- Corollary 1.3 (repaired `main.tex:273-274`): exact variance of an independent backward (or
forward) finite-difference estimator `(X₁ - X₂) / h` is `(Var[X₁] + Var[X₂]) / h²`. -/
theorem oneSidedFiniteDiff_estimator_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : MemLp X₁ 2 μ) (hX₂ : MemLp X₂ 2 μ)
    (hind : X₁ ⟂ᵢ[μ] X₂) (h : ℝ) :
    Var[fun ω ↦ (X₁ ω - X₂ ω) / h; μ] = (Var[X₁; μ] + Var[X₂; μ]) / h ^ 2 :=
  variance_sub_div_const hX₁ hX₂ hind h

/-- Corollary 1.3 (backward FD) specialized to two independent Born-rule one-shot quantum
measurements of `A` at `θ` and `θ - h`. -/
theorem backwardFiniteDiff_oneShot_bias_and_variance {q : ℕ} (ψ : Cslib.Quantum.Qubits q)
    (hψ : ‖ψ‖ = 1) {G A : QubitOp q} {r : ℝ} (hG : IsRGate G r) (hA : A.IsHermitian)
    (θ h : ℝ) (hh : h ≠ 0) :
    let μ := (oneShotMeasure ψ hψ hG.isHermitian hA θ).prod
      (oneShotMeasure ψ hψ hG.isHermitian hA (θ - h))
    let gHat : (Fin q → Bool) × (Fin q → Bool) → ℝ :=
      fun p ↦ (hA.eigenvalues p.1 - hA.eigenvalues p.2) / h
    ((∫ p, gHat p ∂μ) - deriv (expectationValue ψ G A) θ =
        (Real.sin (2 * r * h) / (2 * r * h) - 1) * deriv (expectationValue ψ G A) θ +
          (Real.cos (2 * r * h) - 1) / (4 * r ^ 2 * h) *
            iteratedDeriv 2 (expectationValue ψ G A) θ) ∧
      (Var[gHat; μ] =
        (oneShotVariance ψ hψ hG.isHermitian hA θ +
          oneShotVariance ψ hψ hG.isHermitian hA (θ - h)) / h ^ 2) := by
  obtain ⟨hE, hV⟩ := oneShot_prod_expectation_and_variance ψ hψ hG.isHermitian hA θ (θ - h) h
  have hf : expectationValue ψ G A ∈ rGateExpectationValues q r :=
    mem_rGateExpectationValues_iff.mpr ⟨ψ, G, A, hψ, hG, hA, fun _ ↦ rfl⟩
  refine ⟨?_, hV⟩
  rw [hE, ← backwardFiniteDiff_eq_div]
  exact backwardFiniteDiff_bias hf θ h hh

/-- Corollary 1.3 (forward FD, `main.tex:277`): gPSR with `γ₁ = h, γ₂ = 0` equals
`r h g_fFD(θ, h)`. -/
theorem generalizedPSR_zero_right_eq_forwardFiniteDiff (r : ℝ) (f : ℝ → ℝ) (θ h : ℝ)
    (hh : h ≠ 0) :
    generalizedPSR r f θ h 0 = r * h * forwardFiniteDiff f θ h := by
  rw [generalizedPSR_eq_mul_sub, forwardFiniteDiff_eq_div, sub_zero]
  field_simp [hh]

/-- Corollary 1.3 (repaired `main.tex:277`): exact bias of the forward finite difference rule for
every `f ∈ ℱ_r` and `h ≠ 0` (opposite sign on the `f''(θ)` term relative to backward FD). -/
theorem forwardFiniteDiff_bias {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ h : ℝ) (hh : h ≠ 0) :
    forwardFiniteDiff f θ h - deriv f θ =
      (Real.sin (2 * r * h) / (2 * r * h) - 1) * deriv f θ -
        (Real.cos (2 * r * h) - 1) / (4 * r ^ 2 * h) * iteratedDeriv 2 f θ := by
  have hr : r ≠ 0 := r_ne_zero_of_mem_rGateExpectationValues hf
  have hrel := generalizedPSR_zero_right_eq_forwardFiniteDiff r f θ h hh
  have hgpsr := generalizedPSR_eq_deriv_sub_secondDeriv hf θ h 0
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, add_zero] at hgpsr
  have hEq : r * h * forwardFiniteDiff f θ h =
      Real.sin (2 * r * h) / 2 * deriv f θ -
        (Real.cos (2 * r * h) - 1) / (4 * r) * iteratedDeriv 2 f θ := by
    rw [← hrel, hgpsr]
  have hrh : r * h ≠ 0 := mul_ne_zero hr hh
  have hffd : forwardFiniteDiff f θ h =
      (Real.sin (2 * r * h) / 2 * deriv f θ -
        (Real.cos (2 * r * h) - 1) / (4 * r) * iteratedDeriv 2 f θ) / (r * h) := by
    calc
      forwardFiniteDiff f θ h = (r * h * forwardFiniteDiff f θ h) / (r * h) := by
        field_simp [hrh]
      _ = _ := by rw [hEq]
  rw [hffd]
  field_simp [hr, hh]
  ring

/-- Corollary 1.3 (repaired `main.tex:277`): exact bias of any unbiased stochastic forward
finite-difference estimator `(X₊ - X₀) / h`. -/
theorem forwardFiniteDiff_estimator_bias {q : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ rGateExpectationValues q r) (θ h : ℝ) (hh : h ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ μ) (hX₂ : Integrable X₂ μ)
    (hE₁ : ∫ ω, X₁ ω ∂μ = f (θ + h)) (hE₂ : ∫ ω, X₂ ω ∂μ = f θ) :
    (∫ ω, (X₁ ω - X₂ ω) / h ∂μ) - deriv f θ =
      (Real.sin (2 * r * h) / (2 * r * h) - 1) * deriv f θ -
        (Real.cos (2 * r * h) - 1) / (4 * r ^ 2 * h) * iteratedDeriv 2 f θ := by
  rw [integral_sub_div_const hX₁ hX₂ h, hE₁, hE₂, ← forwardFiniteDiff_eq_div]
  exact forwardFiniteDiff_bias hf θ h hh

/-- Corollary 1.3 (forward FD) specialized to two independent Born-rule one-shot quantum
measurements of `A` at `θ + h` and `θ`. -/
theorem forwardFiniteDiff_oneShot_bias_and_variance {q : ℕ} (ψ : Cslib.Quantum.Qubits q)
    (hψ : ‖ψ‖ = 1) {G A : QubitOp q} {r : ℝ} (hG : IsRGate G r) (hA : A.IsHermitian)
    (θ h : ℝ) (hh : h ≠ 0) :
    let μ := (oneShotMeasure ψ hψ hG.isHermitian hA (θ + h)).prod
      (oneShotMeasure ψ hψ hG.isHermitian hA θ)
    let gHat : (Fin q → Bool) × (Fin q → Bool) → ℝ :=
      fun p ↦ (hA.eigenvalues p.1 - hA.eigenvalues p.2) / h
    ((∫ p, gHat p ∂μ) - deriv (expectationValue ψ G A) θ =
        (Real.sin (2 * r * h) / (2 * r * h) - 1) * deriv (expectationValue ψ G A) θ -
          (Real.cos (2 * r * h) - 1) / (4 * r ^ 2 * h) *
            iteratedDeriv 2 (expectationValue ψ G A) θ) ∧
      (Var[gHat; μ] =
        (oneShotVariance ψ hψ hG.isHermitian hA (θ + h) +
          oneShotVariance ψ hψ hG.isHermitian hA θ) / h ^ 2) := by
  obtain ⟨hE, hV⟩ := oneShot_prod_expectation_and_variance ψ hψ hG.isHermitian hA (θ + h) θ h
  have hf : expectationValue ψ G A ∈ rGateExpectationValues q r :=
    mem_rGateExpectationValues_iff.mpr ⟨ψ, G, A, hψ, hG, hA, fun _ ↦ rfl⟩
  refine ⟨?_, hV⟩
  rw [hE, ← forwardFiniteDiff_eq_div]
  exact forwardFiniteDiff_bias hf θ h hh

end Papers.arxiv_2106_01388
