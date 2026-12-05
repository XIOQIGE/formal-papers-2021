module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00800.Defs
public import Papers.arxiv_2110_00800.NonConvexScore
public import Papers.arxiv_2110_00800.NonConvexRate
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping

/-!
# Biased Markovian Non-Convex Stochastic Approximation Convergence Rate (Corollary 1)

Finite-time non-convex convergence analysis (§3 lines 455–491 and Appendix B `\label{app:noncvx}`,
lines 753–760) of Qiang Li and Hoi-To Wai, *"State Dependent Performative Prediction with
Stochastic Approximation"* (`arXiv:2110.00800v1`):

1. **Finite-time step-weighted stationary-point bound (`\label{app:noncvx}`, `main.tex:755-757`)**:
   - `nonconvex_markov_sa_weighted_bound`: self-contained proof of the explicit
     `O((1 + ∑ γ_k^2) / ∑ γ_k + c₀)` bound for small step sizes below
     `nonconvexStepCap L_V L_hat L_PH`.
2. **Corollary 1**:
   - `cor_nonconvex_inv_sqrt_rate_prod`: `O(log K / √K + c₀)` convergence rate for
     `γ_k = α / √k` on the product randomized-stopping measure.
   - `cor_nonconvex_inv_sqrt_rate_stopping`: corresponding `O(log K / √K + c₀)` bound for any
     independent discrete random stopping index `κ_rv : Ω → Fin K`.

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_00800.nonconvex_markov_sa_weighted_bound`.
- `Papers.arxiv_2110_00800.cor_nonconvex_inv_sqrt_rate_prod`.
- `Papers.arxiv_2110_00800.cor_nonconvex_inv_sqrt_rate_stopping`.

## Source correspondence

- `main.tex`:
  - Lines 482–491: `cor_nonconvex_inv_sqrt_rate_prod`,
    `cor_nonconvex_inv_sqrt_rate_stopping`.
  - Lines 753–760: `nonconvex_markov_sa_weighted_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

section NonConvexMarkovSA

private theorem sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, f k = ∑ i ∈ Finset.range K, f (i + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

/-- **Finite-time step-weighted stationary-point bound** (`\label{app:noncvx}`, `main.tex:755-757`,
self-contained proof of Karimi et al., COLT 2019, Theorem 2): under Assumptions 2', 3', 4, 5,
bounded Poisson solution, `\label{eq:biased}`/`\label{eq:a1}`, and `\label{eq:a2}`, for any
positive non-increasing step sizes `γ` below `nonconvexStepCap L_V L_hat L_PH` with adjacent ratio
`γ k ≤ C_ratio * γ (k + 1)`, the randomized stopping gradient norm squared satisfies both the exact
product-measure expectation identity and the explicit `O((1 + ∑ γ_k^2) / ∑ γ_k + c₀)` bound for
all `K ≥ 1`. -/
theorem nonconvex_markov_sa_weighted_bound {Ω E Z : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {mZ : MeasurableSpace Z} {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    {ℱ : Filtration ℕ mΩ} {D : E → Measure Z} {P : Kernel (E × Z) Z} [IsMarkovKernel P]
    {V : E → ℝ} {gradV : E → E} {gradL hatGradL : E → Z → E} {γ : ℕ → ℝ}
    {θ : ℕ → Ω → E} {z : ℕ → Ω → Z} {L_V V_min σ L_PH L_hat c₀ C_ratio : ℝ}
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hV : TauCeti.HasLipschitzGrad L_V V gradV) (hV_min : ∀ x : E, V_min ≤ V x)
    (hnoise : IsUniformlyBoundedGradNoise σ D gradL)
    (hpoiss : IsPoissonSolution D P gradL hatGradL)
    (hsmoothP : IsSmoothPoissonKernel L_PH P hatGradL)
    (hbddP : HasUniformlyBoundedPoisson L_hat P hatGradL)
    (hdrift : IsBiasedDrift gradV (meanFieldGrad D gradL) c₀)
    (hgradB : HasGradBiasUpperBound gradV (meanFieldGrad D gradL) c₀)
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω‖ ^ 2) P_Ω)
    (hγ_pos : ∀ k ≥ 1, 0 < γ k) (hγ_anti : ∀ k ≥ 1, γ (k + 1) ≤ γ k)
    (hγ_cap : γ 1 ≤ nonconvexStepCap L_V L_hat L_PH)
    (hC_ratio : 0 ≤ C_ratio) (hγ_ratio : ∀ k ≥ 1, γ k ≤ C_ratio * γ (k + 1))
    {K : ℕ} (hK : 1 ≤ K) :
    let hτ_nn : ∀ i < K, 0 ≤ γ (i + 1) := fun i _ ↦ (hγ_pos (i + 1) (by omega)).le
    let hτ_sum : 0 < ∑ i ∈ Finset.range K, γ (i + 1) :=
      Finset.sum_pos (fun i _ ↦ hγ_pos (i + 1) (by omega)) ⟨0, Finset.mem_range.mpr hK⟩
    let μ_w := ProbabilityTheory.stepWeightedMeasure (fun i ↦ γ (i + 1)) K hτ_nn hτ_sum
    let C_num := C_ratio * max (8 * (max 0 ((∫ ω, V (θ 0 ω) ∂P_Ω) - V_min) +
        48 * L_hat ^ 2 * γ 1))
      (16 * (L_V * σ ^ 2 + L_V * L_hat * (1 / 2 + σ) + L_PH * σ ^ 2))
    ∫ p, ‖gradV (θ (p.2.1 + 1) p.1)‖ ^ 2 ∂(P_Ω.prod μ_w) =
      (∑ k ∈ Finset.Icc 1 K, γ k * ∫ ω, ‖gradV (θ k ω)‖ ^ 2 ∂P_Ω) /
        (∑ k ∈ Finset.Icc 1 K, γ k) ∧
    (∑ k ∈ Finset.Icc 1 K, γ k * ∫ ω, ‖gradV (θ k ω)‖ ^ 2 ∂P_Ω) /
        (∑ k ∈ Finset.Icc 1 K, γ k) ≤
      C_num * (1 + ∑ k ∈ Finset.Icc 1 K, γ k ^ 2) / (∑ k ∈ Finset.Icc 1 K, γ k) +
        (40 * C_ratio) * c₀ := by
  intro hτ_nn hτ_sum μ_w C_num
  have hLhat : 0 ≤ L_hat := (hasUniformlyBoundedPoisson_iff.mp hbddP).1
  have hLPH : 0 ≤ L_PH := (isSmoothPoissonKernel_iff.mp hsmoothP).1
  have hσ : 0 ≤ σ := (isUniformlyBoundedGradNoise_iff.mp hnoise).1
  have hc₀ : 0 ≤ c₀ := (isBiasedDrift_iff.mp hdrift).1
  have hint := fun m ↦ (sa_integrable_and_martingale hSA hV hnoise hpoiss hbddP hdrift hθ0 m).1
  have hprod_eq : ∫ p, ‖gradV (θ (p.2.1 + 1) p.1)‖ ^ 2 ∂(P_Ω.prod μ_w) =
      (∑ k ∈ Finset.Icc 1 K, γ k * ∫ ω, ‖gradV (θ k ω)‖ ^ 2 ∂P_Ω) /
        (∑ k ∈ Finset.Icc 1 K, γ k) := by
    rw [ProbabilityTheory.integral_prod_stepWeightedMeasure
        (V := fun i ω ↦ ‖gradV (θ (i + 1) ω)‖ ^ 2) hτ_nn hτ_sum (fun i _ ↦ hint (i + 1)),
      ← sum_Icc_one_eq_sum_range (fun k ↦ γ k * ∫ ω, ‖gradV (θ k ω)‖ ^ 2 ∂P_Ω) K,
      ← sum_Icc_one_eq_sum_range γ K]
  refine ⟨hprod_eq, ?_⟩
  have hγ_nn : ∀ k ≥ 1, 0 ≤ γ k := fun k hk ↦ (hγ_pos k hk).le
  let Q := L_V + L_V * L_hat / 2 + 2 * L_PH
  have hmst : ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω ≤
      8 * ((∫ ω, V (θ 0 ω) ∂P_Ω) - V_min + 48 * L_hat ^ 2 * γ 1 +
          ∑ m ∈ Finset.range (K + 1),
            4 * max 0 (Q * γ (m + 1) ^ 2 - (1 / 8) * γ (m + 1)) *
              ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω) +
        8 * (L_V * σ ^ 2 + L_V * L_hat * (1 / 2 + σ) + L_PH * σ ^ 2) *
          (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) +
        8 * (7 / 4 + 5 * Q * γ 1) * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) :=
    master_weighted_gradV_sum_le hSA hV hV_min hnoise hpoiss hsmoothP hbddP hdrift
      hgradB hθ0 hγ_nn hγ_anti K
  have hQ_nn : 0 ≤ Q := by positivity [hV.nonneg]
  have hQγ1 : Q * γ 1 ≤ 1 / 8 := by
    have hcap := hγ_cap
    rw [nonconvexStepCap_apply] at hcap
    have hden : 0 < 8 * Q + 1 := by positivity
    calc Q * γ 1 ≤ Q * (8 * Q + 1)⁻¹ := mul_le_mul_of_nonneg_left hcap hQ_nn
      _ = Q / (8 * Q + 1) := div_eq_mul_inv _ _ |>.symm
      _ ≤ 1 / 8 := by rw [div_le_div_iff₀ hden (by positivity)]; linarith
  have hex_zero : ∀ m : ℕ, max 0 (Q * γ (m + 1) ^ 2 - (1 / 8) * γ (m + 1)) = 0 := fun m ↦ by
    apply max_eq_left
    have hle : γ (m + 1) ≤ γ 1 := antitone_ge_one hγ_anti le_rfl (by omega)
    have hγm : 0 ≤ γ (m + 1) := hγ_nn (m + 1) (by omega)
    have hQm : Q * γ (m + 1) ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hle hQ_nn).trans hQγ1
    nlinarith only [hQm, hγm]
  simp only [hex_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hmst
  have hlhs_shift : ∑ k ∈ Finset.Icc 1 K, γ k * ∫ ω, ‖gradV (θ k ω)‖ ^ 2 ∂P_Ω ≤
      C_ratio * ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω := by
    rw [sum_Icc_one_eq_sum_range (fun k ↦ γ k * ∫ ω, ‖gradV (θ k ω)‖ ^ 2 ∂P_Ω) K]
    have h1 : ∑ i ∈ Finset.range K, γ (i + 1) * ∫ ω, ‖gradV (θ (i + 1) ω)‖ ^ 2 ∂P_Ω ≤
        C_ratio * ∑ i ∈ Finset.range K, γ (i + 2) * ∫ ω, ‖gradV (θ (i + 1) ω)‖ ^ 2 ∂P_Ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hγ_ratio (i + 1) (by omega))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have h2 : ∑ i ∈ Finset.range K, γ (i + 2) * ∫ ω, ‖gradV (θ (i + 1) ω)‖ ^ 2 ∂P_Ω ≤
        ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω := by
      rw [Finset.sum_range_succ' (fun m ↦ γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω) K]
      have h0 : 0 ≤ γ 1 * ∫ ω, ‖gradV (θ 0 ω)‖ ^ 2 ∂P_Ω :=
        mul_nonneg (hγ_nn 1 le_rfl) (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_ratio)
  have hsum_γ_le : ∑ m ∈ Finset.range (K + 1), γ (m + 1) ≤ 2 * ∑ k ∈ Finset.Icc 1 K, γ k := by
    rw [sum_Icc_one_eq_sum_range γ K, Finset.sum_range_succ]
    have hlast : γ (K + 1) ≤ ∑ i ∈ Finset.range K, γ (i + 1) := by
      have h1 : γ (K + 1) ≤ γ K := hγ_anti K hK
      have h2 : γ K ≤ ∑ i ∈ Finset.range K, γ (i + 1) := by
        have hm : K - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
        have := Finset.single_le_sum (fun i _ ↦ hγ_nn (i + 1) (by omega)) hm
        simpa [Nat.sub_add_cancel hK] using this
      exact h1.trans h2
    linarith
  have hsum_γ2_le : ∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 ≤
      2 * ∑ k ∈ Finset.Icc 1 K, γ k ^ 2 := by
    rw [sum_Icc_one_eq_sum_range (fun k ↦ γ k ^ 2) K, Finset.sum_range_succ]
    have hlast : γ (K + 1) ^ 2 ≤ ∑ i ∈ Finset.range K, γ (i + 1) ^ 2 := by
      have h1 : γ (K + 1) ^ 2 ≤ γ K ^ 2 :=
        pow_le_pow_left₀ (hγ_nn (K + 1) (by omega)) (hγ_anti K hK) 2
      have hm : K - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      have h2 := Finset.single_le_sum (f := fun i ↦ γ (i + 1) ^ 2)
        (fun i _ ↦ sq_nonneg _) hm
      rw [Nat.sub_add_cancel hK] at h2
      exact h1.trans h2
    linarith
  have hbias_coeff : 8 * (7 / 4 + 5 * Q * γ 1) ≤ 20 := by linarith
  have hden_pos : 0 < ∑ k ∈ Finset.Icc 1 K, γ k := by
    rwa [sum_Icc_one_eq_sum_range γ K]
  rw [div_le_iff₀ hden_pos]
  have hdiv_cancel :
      (C_num * (1 + ∑ k ∈ Finset.Icc 1 K, γ k ^ 2) / ∑ k ∈ Finset.Icc 1 K, γ k +
        40 * C_ratio * c₀) * ∑ k ∈ Finset.Icc 1 K, γ k =
      C_num * (1 + ∑ k ∈ Finset.Icc 1 K, γ k ^ 2) +
        40 * C_ratio * c₀ * ∑ k ∈ Finset.Icc 1 K, γ k := by
    rw [add_mul, div_mul_cancel₀ _ hden_pos.ne']
  rw [hdiv_cancel]
  let A₀ := 8 * (max 0 ((∫ ω, V (θ 0 ω) ∂P_Ω) - V_min) + 48 * L_hat ^ 2 * γ 1)
  let A_sq := 16 * (L_V * σ ^ 2 + L_V * L_hat * (1 / 2 + σ) + L_PH * σ ^ 2)
  have hA_sq_nn : 0 ≤ A_sq := by positivity [hV.nonneg]
  have hnum_step : ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω ≤
      A₀ + A_sq * (∑ k ∈ Finset.Icc 1 K, γ k ^ 2) +
        40 * c₀ * (∑ k ∈ Finset.Icc 1 K, γ k) := by
    have hV_le : (∫ ω, V (θ 0 ω) ∂P_Ω) - V_min ≤ max 0 ((∫ ω, V (θ 0 ω) ∂P_Ω) - V_min) :=
      le_max_right _ _
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (K + 1), γ (m + 1) :=
      Finset.sum_nonneg fun m _ ↦ hγ_nn (m + 1) (by omega)
    have hb1 : 8 * (7 / 4 + 5 * Q * γ 1) * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) ≤
        20 * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbias_coeff hc₀) hsum_nn
    have hb2 : 20 * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) ≤
        40 * c₀ * (∑ k ∈ Finset.Icc 1 K, γ k) := by
      calc 20 * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1))
          ≤ 20 * c₀ * (2 * ∑ k ∈ Finset.Icc 1 K, γ k) :=
              mul_le_mul_of_nonneg_left hsum_γ_le (by positivity)
        _ = 40 * c₀ * (∑ k ∈ Finset.Icc 1 K, γ k) := by ring
    have hCsq_nn : 0 ≤ L_V * σ ^ 2 + L_V * L_hat * (1 / 2 + σ) + L_PH * σ ^ 2 := by
      positivity [hV.nonneg]
    have hsq2 : 8 * (L_V * σ ^ 2 + L_V * L_hat * (1 / 2 + σ) + L_PH * σ ^ 2) *
        (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) ≤
        A_sq * (∑ k ∈ Finset.Icc 1 K, γ k ^ 2) := by
      dsimp [A_sq]; nlinarith only [hsum_γ2_le, hCsq_nn]
    dsimp [A₀]
    linarith only [hmst, hV_le, hb1, hb2, hsq2]
  have hmax1 : C_ratio * A₀ ≤ C_num :=
    mul_le_mul_of_nonneg_left (le_max_left A₀ A_sq) hC_ratio
  have hmax2 : C_ratio * A_sq ≤ C_num :=
    mul_le_mul_of_nonneg_left (le_max_right A₀ A_sq) hC_ratio
  have hsq_sum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, γ k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm := mul_le_mul_of_nonneg_left hnum_step hC_ratio
  nlinarith only [hlhs_shift, hm, hmax1, hmax2, hC_ratio, hc₀, hden_pos, hsq_sum_nn]

/-- **Corollary 1 (product-measure form)** (`\label{cor:ncvx}`, `main.tex:482-488`): under
Assumptions 2', 3', 4, 5, bounded Poisson solution, `\label{eq:biased}`/`\label{eq:a1}`, and
`\label{eq:a2}`, with diminishing step sizes `γ k = α / Real.sqrt k` (`0 < α`), there exists
`M > 0` (independent of `K`) such that for all `K ≥ 1`, the step-weighted stationary-point error
is bounded by `M * ((1 + Real.log K) / Real.sqrt K + c₀)`, and for all `K ≥ 2` by
`(3 * M) * (Real.log K / Real.sqrt K + c₀)`. -/
theorem cor_nonconvex_inv_sqrt_rate_prod {Ω E Z : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {mZ : MeasurableSpace Z} {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    {ℱ : Filtration ℕ mΩ} {D : E → Measure Z} {P : Kernel (E × Z) Z} [IsMarkovKernel P]
    {V : E → ℝ} {gradV : E → E} {gradL hatGradL : E → Z → E}
    {θ : ℕ → Ω → E} {z : ℕ → Ω → Z} {L_V V_min σ L_PH L_hat c₀ α : ℝ}
    (hα : 0 < α)
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL (fun k : ℕ ↦ α / Real.sqrt k) θ z)
    (hV : TauCeti.HasLipschitzGrad L_V V gradV) (hV_min : ∀ x : E, V_min ≤ V x)
    (hnoise : IsUniformlyBoundedGradNoise σ D gradL)
    (hpoiss : IsPoissonSolution D P gradL hatGradL)
    (hsmoothP : IsSmoothPoissonKernel L_PH P hatGradL)
    (hbddP : HasUniformlyBoundedPoisson L_hat P hatGradL)
    (hdrift : IsBiasedDrift gradV (meanFieldGrad D gradL) c₀)
    (hgradB : HasGradBiasUpperBound gradV (meanFieldGrad D gradL) c₀)
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω‖ ^ 2) P_Ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ (K : ℕ) (hK : 1 ≤ K),
      let γ : ℕ → ℝ := fun k ↦ α / Real.sqrt k
      let hτ_nn : ∀ i < K, 0 ≤ γ (i + 1) := fun _ _ ↦ div_nonneg hα.le (Real.sqrt_nonneg _)
      let hτ_sum : 0 < ∑ i ∈ Finset.range K, γ (i + 1) :=
        Finset.sum_pos (fun i _ ↦ div_pos hα (Real.sqrt_pos.mpr (by positivity)))
          ⟨0, Finset.mem_range.mpr hK⟩
      let μ_w := ProbabilityTheory.stepWeightedMeasure (fun i ↦ γ (i + 1)) K hτ_nn hτ_sum
      ∫ p, ‖gradV (θ (p.2.1 + 1) p.1)‖ ^ 2 ∂(P_Ω.prod μ_w) ≤
        M * ((1 + Real.log K) / Real.sqrt K + c₀) ∧
      (2 ≤ K → ∫ p, ‖gradV (θ (p.2.1 + 1) p.1)‖ ^ 2 ∂(P_Ω.prod μ_w) ≤
        (3 * M) * (Real.log K / Real.sqrt K + c₀)) := by
  have hLhat : 0 ≤ L_hat := (hasUniformlyBoundedPoisson_iff.mp hbddP).1
  have hLPH : 0 ≤ L_PH := (isSmoothPoissonKernel_iff.mp hsmoothP).1
  have hσ : 0 ≤ σ := (isUniformlyBoundedGradNoise_iff.mp hnoise).1
  have hc₀ : 0 ≤ c₀ := (isBiasedDrift_iff.mp hdrift).1
  let γ : ℕ → ℝ := fun k ↦ α / Real.sqrt k
  let Q := L_V + L_V * L_hat / 2 + 2 * L_PH
  have hQ_nn : 0 ≤ Q := by positivity [hV.nonneg]
  let M₀ : ℕ := Nat.ceil ((8 * Q * α) ^ 2)
  let excess : ℕ → ℝ := fun m ↦ max 0 (Q * γ (m + 1) ^ 2 - (1 / 8) * γ (m + 1))
  let C_init : ℝ := ∑ m ∈ Finset.range M₀, 4 * excess m * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω
  let C_sq : ℝ := L_V * σ ^ 2 + L_V * L_hat * (1 / 2 + σ) + L_PH * σ ^ 2
  let C_const : ℝ :=
    8 * (max 0 ((∫ ω, V (θ 0 ω) ∂P_Ω) - V_min) + 48 * L_hat ^ 2 * α + C_init)
  let M : ℝ := 2 * max 1 (max ((C_const + 16 * C_sq * α ^ 2) / α)
    (16 * (7 / 4 + 5 * Q * α)))
  refine ⟨M, by positivity, fun K hK ↦ ?_⟩
  intro γ' hτ_nn hτ_sum μ_w
  have hγ_pos : ∀ k ≥ 1, 0 < γ k := fun k hk ↦
    div_pos hα (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hγ_nn : ∀ k ≥ 1, 0 ≤ γ k := fun k hk ↦ (hγ_pos k hk).le
  have hγ_anti : ∀ k ≥ 1, γ (k + 1) ≤ γ k := fun k hk ↦ by
    dsimp [γ]
    refine div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) ?_
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
  have hγ_ratio : ∀ k ≥ 1, γ k ≤ 2 * γ (k + 1) := fun k hk ↦ by
    dsimp [γ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hsq_le : Real.sqrt (k + 1 : ℕ) ≤ 2 * Real.sqrt k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      push_cast; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
    rw [show 2 * (α / Real.sqrt (k + 1 : ℕ)) = (2 * α) / Real.sqrt (k + 1 : ℕ) by ring]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hk_pos) (Real.sqrt_pos.mpr hk1_pos)]
    nlinarith
  have hmst : ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω ≤
      8 * ((∫ ω, V (θ 0 ω) ∂P_Ω) - V_min + 48 * L_hat ^ 2 * γ 1 +
          ∑ m ∈ Finset.range (K + 1), 4 * excess m * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω) +
        8 * C_sq * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) +
        8 * (7 / 4 + 5 * Q * γ 1) * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) :=
    master_weighted_gradV_sum_le hSA hV hV_min hnoise hpoiss hsmoothP hbddP hdrift
      hgradB hθ0 hγ_nn hγ_anti K
  have hex_ge : ∀ m ≥ M₀, excess m = 0 := fun m hm ↦ by
    apply max_eq_left
    have hm_le : (8 * Q * α) ^ 2 ≤ (m + 1 : ℝ) := by
      have h1 : (8 * Q * α) ^ 2 ≤ M₀ := Nat.le_ceil _
      have h2 : (M₀ : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hm.trans (Nat.le_succ m))
      exact h1.trans h2
    have hsq_le : 8 * Q * α ≤ Real.sqrt (m + 1 : ℕ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * Q * α)]
      exact Real.sqrt_le_sqrt (by push_cast; exact hm_le)
    have hQm : Q * γ (m + 1) ≤ 1 / 8 := by
      dsimp [γ]
      have hsp : 0 < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      rw [← mul_div_assoc, div_le_div_iff₀ hsp (by positivity)]
      linarith
    have hγm : 0 ≤ γ (m + 1) := hγ_nn (m + 1) (by omega)
    nlinarith only [hQm, hγm]
  have hex_sum_le : ∑ m ∈ Finset.range (K + 1),
      4 * excess m * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω ≤ C_init := by
    by_cases hKM : K + 1 ≤ M₀
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKM) fun m _ _ ↦ ?_
      exact mul_nonneg (mul_nonneg (by positivity) (le_max_left _ _))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    · push Not at hKM
      rw [← Finset.sum_range_add_sum_Ico _ hKM.le]
      have htail : ∑ m ∈ Finset.Ico M₀ (K + 1),
          4 * excess m * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by rw [hex_ge m (Finset.mem_Ico.mp hm).1]; ring
      rw [htail, add_zero]
  have hint := fun m ↦ (sa_integrable_and_martingale hSA hV hnoise hpoiss hbddP hdrift hθ0 m).1
  have hprod_eq : ∫ p, ‖gradV (θ (p.2.1 + 1) p.1)‖ ^ 2 ∂(P_Ω.prod μ_w) =
      (∑ i ∈ Finset.range K, γ (i + 1) * ∫ ω, ‖gradV (θ (i + 1) ω)‖ ^ 2 ∂P_Ω) /
        (∑ i ∈ Finset.range K, γ (i + 1)) :=
    ProbabilityTheory.integral_prod_stepWeightedMeasure
      (V := fun i ω ↦ ‖gradV (θ (i + 1) ω)‖ ^ 2) hτ_nn hτ_sum (fun i _ ↦ hint (i + 1))
  have hlhs_le : ∑ i ∈ Finset.range K, γ (i + 1) * ∫ ω, ‖gradV (θ (i + 1) ω)‖ ^ 2 ∂P_Ω ≤
      2 * ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω := by
    have h1 : ∑ i ∈ Finset.range K, γ (i + 1) * ∫ ω, ‖gradV (θ (i + 1) ω)‖ ^ 2 ∂P_Ω ≤
        2 * ∑ i ∈ Finset.range K, γ (i + 2) * ∫ ω, ‖gradV (θ (i + 1) ω)‖ ^ 2 ∂P_Ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hγ_ratio (i + 1) (by omega))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have h2 : ∑ i ∈ Finset.range K, γ (i + 2) * ∫ ω, ‖gradV (θ (i + 1) ω)‖ ^ 2 ∂P_Ω ≤
        ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω := by
      rw [Finset.sum_range_succ' (fun m ↦ γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω) K]
      have h0 : 0 ≤ γ 1 * ∫ ω, ‖gradV (θ 0 ω)‖ ^ 2 ∂P_Ω :=
        mul_nonneg (hγ_nn 1 le_rfl) (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith
    linarith
  have hden_ge : α * Real.sqrt K ≤ ∑ i ∈ Finset.range K, γ (i + 1) := by
    have h1 := mul_le_mul_of_nonneg_left (ProbabilityTheory.sqrt_le_sum_inv_sqrt_succ K) hα.le
    rw [Finset.mul_sum] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp [γ]; push_cast; ring
  have hsq_sum_le : ∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 ≤
      2 * α ^ 2 * (1 + Real.log K) := by
    rw [Finset.sum_range_succ]
    have hlast : γ (K + 1) ^ 2 ≤ ∑ i ∈ Finset.range K, γ (i + 1) ^ 2 := by
      have h1 : γ (K + 1) ^ 2 ≤ γ K ^ 2 :=
        pow_le_pow_left₀ (hγ_nn (K + 1) (by omega)) (hγ_anti K hK) 2
      have hm : K - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      have h2 := Finset.single_le_sum (f := fun i ↦ γ (i + 1) ^ 2) (fun _ _ ↦ sq_nonneg _) hm
      rw [Nat.sub_add_cancel hK] at h2
      exact h1.trans h2
    have hsum_inv : ∑ i ∈ Finset.range K, γ (i + 1) ^ 2 =
        α ^ 2 * ∑ i ∈ Finset.range K, ((i : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [γ]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hlog := mul_le_mul_of_nonneg_left (ProbabilityTheory.sum_inv_succ_le_one_add_log hK)
      (sq_nonneg α)
    linarith
  have hsum_γ_le :
      ∑ m ∈ Finset.range (K + 1), γ (m + 1) ≤ 2 * ∑ i ∈ Finset.range K, γ (i + 1) := by
    rw [Finset.sum_range_succ]
    have h1 : γ (K + 1) ≤ γ K := hγ_anti K hK
    have hm : K - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have h2 := Finset.single_le_sum (fun i _ ↦ hγ_nn (i + 1) (by omega)) hm
    have h3 : γ (K + 1) ≤ ∑ i ∈ Finset.range K, γ (i + 1) := by
      rw [Nat.sub_add_cancel hK] at h2
      exact h1.trans h2
    linarith
  have hγ1_eq : γ 1 = α := by dsimp [γ]; simp
  have hCsq_nn : 0 ≤ C_sq := by dsimp [C_sq]; positivity [hV.nonneg]
  have hCinit_nn : 0 ≤ C_init := Finset.sum_nonneg fun m _ ↦
    mul_nonneg (mul_nonneg (by positivity) (le_max_left _ _))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hCconst_nn : 0 ≤ C_const := by dsimp [C_const]; positivity
  have hlog_nn : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  have hnum_all : ∑ i ∈ Finset.range K, γ (i + 1) * ∫ ω, ‖gradV (θ (i + 1) ω)‖ ^ 2 ∂P_Ω ≤
      2 * (C_const + 16 * C_sq * α ^ 2) * (1 + Real.log K) +
        32 * (7 / 4 + 5 * Q * α) * c₀ * (∑ i ∈ Finset.range K, γ (i + 1)) := by
    have hV_le : (∫ ω, V (θ 0 ω) ∂P_Ω) - V_min ≤ max 0 ((∫ ω, V (θ 0 ω) ∂P_Ω) - V_min) :=
      le_max_right _ _
    have h1 : C_const ≤ C_const * (1 + Real.log K) := by nlinarith only [hCconst_nn, hlog_nn]
    have hsq_term : 8 * C_sq * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) ≤
        16 * C_sq * α ^ 2 * (1 + Real.log K) := by
      calc 8 * C_sq * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2)
          ≤ 8 * C_sq * (2 * α ^ 2 * (1 + Real.log K)) :=
              mul_le_mul_of_nonneg_left hsq_sum_le (by positivity)
        _ = 16 * C_sq * α ^ 2 * (1 + Real.log K) := by ring
    have hbias_term : 8 * (7 / 4 + 5 * Q * α) * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) ≤
        16 * (7 / 4 + 5 * Q * α) * c₀ * (∑ i ∈ Finset.range K, γ (i + 1)) := by
      have hcoeff : 0 ≤ 8 * (7 / 4 + 5 * Q * α) * c₀ := by positivity
      calc 8 * (7 / 4 + 5 * Q * α) * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1))
          ≤ 8 * (7 / 4 + 5 * Q * α) * c₀ * (2 * ∑ i ∈ Finset.range K, γ (i + 1)) :=
              mul_le_mul_of_nonneg_left hsum_γ_le hcoeff
        _ = 16 * (7 / 4 + 5 * Q * α) * c₀ * (∑ i ∈ Finset.range K, γ (i + 1)) := by ring
    rw [hγ1_eq] at hmst
    dsimp [C_const] at h1 ⊢
    linarith only [hmst, hlhs_le, hex_sum_le, hsq_term, hbias_term, hV_le, h1]
  have hsqrt_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hmain : ∫ p, ‖gradV (θ (p.2.1 + 1) p.1)‖ ^ 2 ∂(P_Ω.prod μ_w) ≤
      M * ((1 + Real.log K) / Real.sqrt K + c₀) := by
    rw [hprod_eq, div_le_iff₀ hτ_sum]
    have hM1 : 2 * ((C_const + 16 * C_sq * α ^ 2) / α) ≤ M :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right 1 _)) (by positivity)
    have hM2 : 32 * (7 / 4 + 5 * Q * α) ≤ M := by
      have := (le_max_right ((C_const + 16 * C_sq * α ^ 2) / α)
        (16 * (7 / 4 + 5 * Q * α))).trans (le_max_right 1 _)
      linarith
    have ht1 : 2 * (C_const + 16 * C_sq * α ^ 2) * (1 + Real.log K) ≤
        M * ((1 + Real.log K) / Real.sqrt K) * (∑ i ∈ Finset.range K, γ (i + 1)) := by
      have ha : 2 * (C_const + 16 * C_sq * α ^ 2) * (1 + Real.log K) =
          (2 * ((C_const + 16 * C_sq * α ^ 2) / α)) * ((1 + Real.log K) / Real.sqrt K) *
            (α * Real.sqrt K) := by
        field_simp [hα.ne', hsqrt_pos.ne']
      rw [ha]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hM1 (by positivity)) hden_ge
        (by positivity) (by positivity)
    have ht2 : 32 * (7 / 4 + 5 * Q * α) * c₀ * (∑ i ∈ Finset.range K, γ (i + 1)) ≤
        M * c₀ * (∑ i ∈ Finset.range K, γ (i + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 hc₀) hτ_sum.le
    linarith only [hnum_all, ht1, ht2]
  refine ⟨hmain, fun hK2 ↦ hmain.trans ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log K := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 2)
    have h2 : Real.log 2 ≤ Real.log K :=
      Real.log_le_log (by positivity) (by exact_mod_cast hK2)
    linarith
  have h1log : (1 + Real.log K) / Real.sqrt K ≤ 3 * (Real.log K / Real.sqrt K) := by
    rw [show 3 * (Real.log K / Real.sqrt K) = (3 * Real.log K) / Real.sqrt K by ring]
    exact div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
  have hM_pos : 0 ≤ M := by positivity
  nlinarith only [h1log, hc₀, hM_pos]

/-- **Corollary 1 (independent random stopping index form)** (`\label{cor:ncvx}`,
`main.tex:482-488`): for a Borel Hilbert space `E`, diminishing step sizes
`γ k = α / Real.sqrt k` (`0 < α`), and any discrete random stopping index `κ_rv : Ω → Fin K`
drawn independently of the SA iterates with `P_Ω {ω | κ_rv ω = i} = γ_{i+1} / ∑_{j=1}^K γ_j`,
`𝔼[‖gradV(θ_{κ_rv + 1})‖^2]` achieves the `O(log K / √K + c₀)` rate. -/
theorem cor_nonconvex_inv_sqrt_rate_stopping {Ω E Z : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {mZ : MeasurableSpace Z} {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    {ℱ : Filtration ℕ mΩ} {D : E → Measure Z} {P : Kernel (E × Z) Z} [IsMarkovKernel P]
    {V : E → ℝ} {gradV : E → E} {gradL hatGradL : E → Z → E}
    {θ : ℕ → Ω → E} {z : ℕ → Ω → Z} {L_V V_min σ L_PH L_hat c₀ α : ℝ}
    (hα : 0 < α)
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL (fun k : ℕ ↦ α / Real.sqrt k) θ z)
    (hV : TauCeti.HasLipschitzGrad L_V V gradV) (hV_min : ∀ x : E, V_min ≤ V x)
    (hnoise : IsUniformlyBoundedGradNoise σ D gradL)
    (hpoiss : IsPoissonSolution D P gradL hatGradL)
    (hsmoothP : IsSmoothPoissonKernel L_PH P hatGradL)
    (hbddP : HasUniformlyBoundedPoisson L_hat P hatGradL)
    (hdrift : IsBiasedDrift gradV (meanFieldGrad D gradL) c₀)
    (hgradB : HasGradBiasUpperBound gradV (meanFieldGrad D gradL) c₀)
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω‖ ^ 2) P_Ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ (K : ℕ) (hK : 1 ≤ K) (κ_rv : Ω → Fin K),
      let γ : ℕ → ℝ := fun k ↦ α / Real.sqrt k
      let hτ_nn : ∀ i < K, 0 ≤ γ (i + 1) := fun _ _ ↦ div_nonneg hα.le (Real.sqrt_nonneg _)
      let hτ_sum : 0 < ∑ i ∈ Finset.range K, γ (i + 1) :=
        Finset.sum_pos (fun i _ ↦ div_pos hα (Real.sqrt_pos.mpr (by positivity)))
          ⟨0, Finset.mem_range.mpr hK⟩
      let μ_w := ProbabilityTheory.stepWeightedMeasure (fun i ↦ γ (i + 1)) K hτ_nn hτ_sum
      Measurable κ_rv →
      (∀ i : Fin K, P_Ω {ω | κ_rv ω = i} =
        ENNReal.ofReal (γ (i.1 + 1) / ∑ j ∈ Finset.range K, γ (j + 1))) →
      (∀ i : Fin K, IndepFun κ_rv (θ (i.1 + 1)) P_Ω) →
      ∫ ω, ‖gradV (θ ((κ_rv ω).1 + 1) ω)‖ ^ 2 ∂P_Ω =
        ∫ p, ‖gradV (θ (p.2.1 + 1) p.1)‖ ^ 2 ∂(P_Ω.prod μ_w) ∧
      ∫ ω, ‖gradV (θ ((κ_rv ω).1 + 1) ω)‖ ^ 2 ∂P_Ω ≤
        M * ((1 + Real.log K) / Real.sqrt K + c₀) ∧
      (2 ≤ K → ∫ ω, ‖gradV (θ ((κ_rv ω).1 + 1) ω)‖ ^ 2 ∂P_Ω ≤
        (3 * M) * (Real.log K / Real.sqrt K + c₀)) := by
  obtain ⟨M, hM_pos, hprod⟩ := cor_nonconvex_inv_sqrt_rate_prod hα hSA hV hV_min hnoise hpoiss
    hsmoothP hbddP hdrift hgradB hθ0
  refine ⟨M, hM_pos, fun K hK κ_rv ↦ ?_⟩
  intro γ hτ_nn hτ_sum μ_w hκ_m hκ_law hκ_ind
  have hint := fun m ↦ (sa_integrable_and_martingale hSA hV hnoise hpoiss hbddP hdrift hθ0 m).1
  have hg_m : Measurable (fun x : E ↦ ‖gradV x‖ ^ 2) :=
    (hV.continuous_grad.norm.pow 2).measurable
  have hind_V : ∀ i : Fin K, IndepFun κ_rv (fun ω ↦ ‖gradV (θ (i.1 + 1) ω)‖ ^ 2) P_Ω :=
    fun i ↦ (hκ_ind i).comp measurable_id hg_m
  have heq : ∫ ω, ‖gradV (θ ((κ_rv ω).1 + 1) ω)‖ ^ 2 ∂P_Ω =
      ∫ p, ‖gradV (θ (p.2.1 + 1) p.1)‖ ^ 2 ∂(P_Ω.prod μ_w) := by
    rw [ProbabilityTheory.integral_stopping_eq_weighted_avg
        (V := fun i ω ↦ ‖gradV (θ (i + 1) ω)‖ ^ 2)
        (p := fun i ↦ γ (i + 1) / ∑ j ∈ Finset.range K, γ (j + 1))
        hκ_m (fun i hi ↦ div_nonneg (hτ_nn i hi) hτ_sum.le) hκ_law (fun i _ ↦ hint (i + 1))
        hind_V,
      ProbabilityTheory.integral_prod_stepWeightedMeasure
        (V := fun i ω ↦ ‖gradV (θ (i + 1) ω)‖ ^ 2) hτ_nn hτ_sum (fun i _ ↦ hint (i + 1)),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨hb1, hb2⟩ := hprod K hK
  exact ⟨heq, heq ▸ hb1, fun hK2 ↦ heq ▸ hb2 hK2⟩

end NonConvexMarkovSA

end Papers.arxiv_2110_00800
end
