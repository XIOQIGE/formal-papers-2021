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
public import Papers.arxiv_2110_00800.StepSize

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# One-Step Progress, Iterated MSE Expansion, and Poisson Decomposition (Lemmas 1–2)

Core stochastic-approximation error bounds for Qiang Li and Hoi-To Wai, *"State Dependent
Performative Prediction with Stochastic Approximation"* (`arXiv:2110.00800v1`):

1. **Lemma 1 (`lemma_one_step_square`)**:
   pointwise one-step squared-distance recursion for the state-dependent SA update.
2. **Moment integrability and iterated MSE expansion**
   (`integrable_sq_dist_of_isControlledMarkovSA`, `integrable_dist_of_isControlledMarkovSA`,
   `iterated_mse_expansion`): inductive square-integrability of iterates and
   unrolling of the expected squared-distance recursion.
3. **Lemma 2 (`lemma_poisson_decomp`) and combined Poisson MSE inequality
   (`poisson_mse_ineq`)**: Benveniste five-term Poisson-equation decomposition
   of the Markovian bias sum and combination with Lemma 4 (`sum_sq_mul_prodFactor_le`).

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_00800.lemma_one_step_square`
- `Papers.arxiv_2110_00800.integrable_sq_dist_of_isControlledMarkovSA`
- `Papers.arxiv_2110_00800.integrable_dist_of_isControlledMarkovSA`
- `Papers.arxiv_2110_00800.iterated_mse_expansion`
- `Papers.arxiv_2110_00800.lemma_poisson_decomp`
- `Papers.arxiv_2110_00800.poisson_mse_ineq`

## Source correspondence

- `main.tex`:
  - Lines 500–508, 834–872:
    `lemma_one_step_square`.
  - Lines 515–520: `iterated_mse_expansion`.
  - Lines 523–536, 909–1088:
    `lemma_poisson_decomp`.
  - Lines 544–556: `poisson_mse_ineq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators InnerProductSpace

/-! ### 1. Elementary algebraic, summation, and measurability helpers -/

private theorem norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem abs_inner_linear_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x v : E} {L_hat : ℝ} (hLh : 0 ≤ L_hat) (hv : ‖v‖ ≤ L_hat * (1 + ‖x‖)) :
    |⟪x, v⟫_ℝ| ≤ L_hat * (1 / 2 + (3 / 2) * ‖x‖ ^ 2) := by
  have h1 := (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg x))
  have hy := mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (‖x‖ - 1)] : ‖x‖ * (1 + ‖x‖) ≤ 1 / 2 + (3 / 2) * ‖x‖ ^ 2) hLh
  linarith

private theorem sum_range_eq_sum_Icc_one (k : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range k, f (s + 1) = ∑ s ∈ Finset.Icc 1 k, f s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_comm]

private theorem sum_Icc_two_eq_sum_Icc_one_pred {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 2 k, f s = ∑ s ∈ Finset.Icc 1 (k - 1), f (s + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk; simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 2 (m + 1 + 1) = insert (m + 2) (Finset.Icc 2 (m + 1)) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]

private theorem sum_Icc_one_split_first {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 k, f s = f 1 + ∑ s ∈ Finset.Icc 2 k, f s := by
  rw [show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]

private theorem sum_Icc_one_split_last {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 k, f s = (∑ s ∈ Finset.Icc 1 (k - 1), f s) + f k := by
  rw [show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), add_comm]

private theorem sum_range_prodFactor_succ (γ : ℕ → ℝ) (a : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (1 - γ (n + 1) * a) * (∑ s ∈ Finset.range n, prodFactor γ a (s + 2) n * f s) + f n =
      ∑ s ∈ Finset.range (n + 1), prodFactor γ a (s + 2) (n + 1) * f s := by
  rw [Finset.sum_range_succ, prodFactor_of_lt γ a (by omega), one_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hlt : s < n := Finset.mem_range.mp hs
  rw [← mul_assoc, prodFactor_succ_right γ a (by omega : s + 2 ≤ n + 1)]

private theorem decoupledGrad_ps_eq_zero {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {μ L : ℝ} {D : E → Measure Z} {ℓ : E → Z → ℝ} {gradL : E → Z → E} {θ_ps : E}
    [IsProbabilityMeasure (D θ_ps)]
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hps : IsPerformativeStable D ℓ θ_ps)
    (hintℓ : ∀ θ' : E, Integrable (ℓ θ') (D θ_ps))
    (hintg : ∀ θ' : E, Integrable (gradL θ') (D θ_ps)) :
    decoupledGrad D gradL θ_ps θ_ps = 0 := by
  have hstrong' := (isStronglyConvexLoss_iff).mp hstrong
  have hsc : StrongConvexOn Set.univ μ (fun θ' ↦ decoupledRisk D ℓ θ' θ_ps) := by
    simpa only [decoupledRisk_apply] using
      strongConvexOn_integral convex_univ hstrong'.2.2 (fun y _ ↦ hintℓ y)
  have hsm := hasLipschitzGrad_decoupledRisk ((isJointLipschitzGrad_iff).mp hlip).1
    (hlip.hasLipschitzGrad hstrong) hintℓ hintg
  exact decoupledGrad_eq_zero_of_isPerformativeStable hstrong'.1.le hsc (hsm.hasFDerivAt θ_ps) hps

private theorem continuous_decoupledGrad_diag {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {L ε : ℝ} {D : E → Measure Z} {gradL : E → Z → E} [∀ θ', IsProbabilityMeasure (D θ')]
    (hlip : IsJointLipschitzGrad L gradL) (hsens : IsEpsilonSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hintg : ∀ θ' θ'', Integrable (gradL θ') (D θ'')) :
    Continuous (fun θ : E ↦ decoupledGrad D gradL θ θ) := by
  have hL_nn : 0 ≤ L := ((isJointLipschitzGrad_iff).mp hlip).1
  refine Metric.continuous_iff.mpr fun θ₁ δ hδ ↦ ?_
  let K : ℝ := L + L * |ε| + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨δ / K, div_pos hδ hK_pos, fun θ₂ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hleft := norm_decoupledGrad_sub_left_le (hlip.norm_sub_left_le θ₂ θ₁)
    (hintg θ₂ θ₂) (hintg θ₁ θ₂)
  have hright := norm_decoupledGrad_sub_right_le hsens hL_nn (hlip.norm_sub_right_le θ₁) hd
    (hintg θ₁ θ₂) (hintg θ₁ θ₁)
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (decoupledGrad D gradL θ₂ θ₂) (decoupledGrad D gradL θ₁ θ₂) (decoupledGrad D gradL θ₁ θ₁)
  have hle_K : (L + L * ε) * ‖θ₂ - θ₁‖ ≤ K * ‖θ₂ - θ₁‖ :=
    mul_le_mul_of_nonneg_right
      (by dsimp only [K]; linarith [mul_le_mul_of_nonneg_left (le_abs_self ε) hL_nn])
      (norm_nonneg _)
  have hmul_lt : K * ‖θ₂ - θ₁‖ < δ := by
    have := mul_lt_mul_of_pos_left hdist hK_pos; rwa [mul_div_cancel₀ δ hK_pos.ne'] at this
  linarith

private theorem abs_step_prod_diff_le {μ_t L C₂ C₃ L_hat : ℝ} {γ : ℕ → ℝ}
    (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ)
    (hμ : 0 < μ_t) (hLh : 0 < L_hat) (hC3 : 0 ≤ C₃)
    {s k : ℕ} (hs : 2 ≤ s) (hsk : s ≤ k) :
    |γ s * prodFactor γ μ_t (s + 1) k - γ (s - 1) * prodFactor γ μ_t s k| ≤
      (1 + μ_t) * varsigma (γ 1) μ_t * γ s ^ 2 * prodFactor γ μ_t (s + 1) k := by
  set ς : ℝ := varsigma (γ 1) μ_t
  have hς_ge1 : 1 ≤ ς := one_le_varsigma (hγ.pos 1).le hμ.le
  have hgs_pos : 0 < γ s := hγ.pos s
  have hanti : γ s ≤ γ (s - 1) := hγ.antitone (by omega)
  have hG_nn : 0 ≤ prodFactor γ μ_t (s + 1) k :=
    prodFactor_nonneg fun i hi ↦ hγ.mul_effMu_le_one hLh hC3
      (by have := (Finset.mem_Icc.mp hi).1; omega)
  rw [show γ s * prodFactor γ μ_t (s + 1) k - γ (s - 1) * prodFactor γ μ_t s k =
      (γ s - γ (s - 1) + γ s * γ (s - 1) * μ_t) * prodFactor γ μ_t (s + 1) k by
        rw [prodFactor_succ_left γ μ_t hsk]; ring,
    abs_mul, abs_of_nonneg hG_nn]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) hG_nn
  have hrat : γ (s - 1) ≤ (1 + γ s * μ_t / 4) * γ s :=
    (div_le_iff₀ hgs_pos).mp (hγ.ratio_le s (by omega))
  have hprod_le : γ s * γ (s - 1) * μ_t ≤ μ_t * ς * γ s ^ 2 := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hγ.prev_le_varsigma_mul hμ.le (k := s) (by omega)) hgs_pos.le)
      hμ.le
    linarith
  have hprod_nn : 0 ≤ γ s * γ (s - 1) * μ_t := by have := (hγ.pos (s - 1)).le; positivity
  have hς_sq_nn : 0 ≤ ς * γ s ^ 2 := by positivity
  constructor <;> nlinarith

private theorem benveniste_five_term_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 1 ≤ k) (c : ℕ → ℝ) (u H Q R : ℕ → E) :
    (∑ s ∈ Finset.Icc 1 k, c s * ⟪-u s, H s - Q s⟫_ℝ) -
      (-∑ s ∈ Finset.Icc 2 k, c s * ⟪u s, H s - R s⟫_ℝ) =
      (∑ s ∈ Finset.Icc 2 k,
        (-(c s * ⟪u s, R s - Q (s - 1)⟫_ℝ) - c s * ⟪u s - u (s - 1), Q (s - 1)⟫_ℝ -
         (c s - c (s - 1)) * ⟪u (s - 1), Q (s - 1)⟫_ℝ)) +
      (-c 1 * ⟪u 1, H 1⟫_ℝ + c k * ⟪u k, Q k⟫_ℝ) := by
  have hsum4 :
      (∑ s ∈ Finset.Icc 2 k, c s * ⟪u s, H s - R s⟫_ℝ) -
        (∑ s ∈ Finset.Icc 2 k,
          (-(c s * ⟪u s, R s - Q (s - 1)⟫_ℝ) - c s * ⟪u s - u (s - 1), Q (s - 1)⟫_ℝ -
           (c s - c (s - 1)) * ⟪u (s - 1), Q (s - 1)⟫_ℝ)) =
      (∑ s ∈ Finset.Icc 2 k, c s * ⟪u s, H s⟫_ℝ) -
        (∑ s ∈ Finset.Icc 2 k, c (s - 1) * ⟪u (s - 1), Q (s - 1)⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [inner_sub_right, inner_sub_right, inner_sub_left]; ring
  have hshift : ∑ s ∈ Finset.Icc 2 k, c (s - 1) * ⟪u (s - 1), Q (s - 1)⟫_ℝ =
      ∑ s ∈ Finset.Icc 1 (k - 1), c s * ⟪u s, Q s⟫_ℝ := by
    rw [sum_Icc_two_eq_sum_Icc_one_pred hk]; exact Finset.sum_congr rfl fun s _ ↦ by simp
  have hH_full := (sum_Icc_one_split_first hk (fun s ↦ c s * ⟪u s, H s⟫_ℝ)).symm
  have hQ_full := (sum_Icc_one_split_last hk (fun s ↦ c s * ⟪u s, Q s⟫_ℝ)).symm
  have hlhs : ∑ s ∈ Finset.Icc 1 k, c s * ⟪-u s, H s - Q s⟫_ℝ =
      -((∑ s ∈ Finset.Icc 1 k, c s * ⟪u s, H s⟫_ℝ) -
        (∑ s ∈ Finset.Icc 1 k, c s * ⟪u s, Q s⟫_ℝ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [inner_neg_left, inner_sub_right]; ring
  rw [hlhs]; linarith

private theorem integrable_inner_dist_mul_linear {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P_Ω : Measure Ω} [IsFiniteMeasure P_Ω]
    {u v : Ω → E} {a : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu_sm : StronglyMeasurable u) (hv_sm : StronglyMeasurable v)
    (ha_int : Integrable (fun ω ↦ a ω ^ 2) P_Ω)
    (hu_bd : ∀ ω, ‖u ω‖ ≤ a ω) (hv_bd : ∀ ω, ‖v ω‖ ≤ C * (1 + a ω)) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P_Ω := by
  have hdom : Integrable (fun ω ↦ C * (1 + 2 * a ω ^ 2)) P_Ω :=
    ((integrable_const (1 : ℝ)).add (ha_int.const_mul 2)).const_mul C
  refine hdom.mono' (hu_sm.inner hv_sm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have ha_nn : 0 ≤ a ω := (norm_nonneg _).trans (hu_bd ω)
  have h1 := (abs_real_inner_le_norm (u ω) (v ω)).trans
    (mul_le_mul (hu_bd ω) (hv_bd ω) (norm_nonneg _) ha_nn)
  nlinarith [sq_nonneg (a ω - 1)]

private theorem poisson_const_signs {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {L σ L_PH L_bar L_hat μ_t : ℝ} {D : E → Measure Z} {P : Kernel (E × Z) Z}
    {gradL hatGradL : E → Z → E} {θ_ps : E} {γ : ℕ → ℝ}
    (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps)
    (hsmooth : IsSmoothPoissonKernel L_PH P hatGradL)
    (hLhat : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps)
    (hLbar : σ + L ≤ L_bar) (hμ_t : 0 < μ_t) (hγ1 : 0 ≤ γ 1) :
    0 ≤ L_bar ∧ 0 ≤ L_PH ∧ 0 < L_hat ∧ 0 ≤ varsigma (γ 1) μ_t ∧
      0 ≤ constC1 (varsigma (γ 1) μ_t) L_PH L_bar L_hat μ_t ∧
      0 ≤ constC3 (varsigma (γ 1) μ_t) L_PH L_bar L_hat μ_t := by
  have hL : 0 ≤ L := ((isJointLipschitzGrad_iff).mp hlip).1
  have hσ : 0 ≤ σ := ((isLocallyBoundedGradNoise_iff).mp hnoise).1
  have hLb : 0 ≤ L_bar := by linarith
  have hLph : 0 ≤ L_PH := ((isSmoothPoissonKernel_iff).mp hsmooth).1
  have hLh : 0 < L_hat := ((hasLocallyBoundedPoisson_iff).mp hLhat).1
  have hς : 0 ≤ varsigma (γ 1) μ_t := (one_le_varsigma hγ1 hμ_t.le).trans' zero_le_one
  exact ⟨hLb, hLph, hLh, hς, by rw [constC1_apply]; positivity,
    by rw [constC3_apply, constC1_apply]; positivity⟩

private theorem integral_const_add_mul {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω}
    [IsProbabilityMeasure P_Ω] {f : Ω → ℝ} (hf : Integrable f P_Ω) (a b : ℝ) :
    ∫ ω, (a + b * f ω) ∂P_Ω = a + b * ∫ ω, f ω ∂P_Ω := by
  rw [integral_add (integrable_const a) (hf.const_mul b), integral_const, probReal_univ,
    one_smul, integral_const_mul]

/-! ### 2. Lemma 1: One-step squared-distance recursion -/

/-- **Lemma 1** (`\label{lem:square}`, `main.tex:500-508`,
App. C.1 lines 834–872): one-step squared-error progress of the state-dependent stochastic
approximation iterate `θ (k + 1) ω = saStep gradL (γ (k + 1)) (θ k ω) (z (k + 1) ω)`. -/
theorem lemma_one_step_square {Ω E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {μ L σ ε : ℝ} {D : E → Measure Z} {ℓ : E → Z → ℝ} {gradL : E → Z → E} {θ_ps : E}
    {γ : ℕ → ℝ} {θ : ℕ → Ω → E} {z : ℕ → Ω → Z} [∀ θ', IsProbabilityMeasure (D θ')]
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps) (hsens : IsEpsilonSensitive D ε)
    (hps : IsPerformativeStable D ℓ θ_ps)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hintℓ : ∀ θ' θ'', Integrable (ℓ θ') (D θ''))
    (hintg : ∀ θ' θ'', Integrable (gradL θ') (D θ''))
    {k : ℕ} (hγ_nn : 0 ≤ γ (k + 1)) {ω : Ω}
    (hθ_step : θ (k + 1) ω = saStep gradL (γ (k + 1)) (θ k ω) (z (k + 1) ω)) :
    ‖θ (k + 1) ω - θ_ps‖ ^ 2 ≤
      (1 - 2 * γ (k + 1) * effMu μ L ε + 2 * L ^ 2 * γ (k + 1) ^ 2) * ‖θ k ω - θ_ps‖ ^ 2 +
        2 * σ ^ 2 * γ (k + 1) ^ 2 -
        2 * γ (k + 1) *
          ⟪θ k ω - θ_ps, gradL (θ k ω) (z (k + 1) ω) -
            decoupledGrad D gradL (θ k ω) (θ k ω)⟫_ℝ := by
  have hzero := decoupledGrad_ps_eq_zero hstrong hlip hps
    (fun y ↦ hintℓ y θ_ps) (fun y ↦ hintg y θ_ps)
  have hstrong' := (isStronglyConvexLoss_iff).mp hstrong
  set x : E := θ k ω; set zk : Z := z (k + 1) ω; set g : E := gradL x zk
  set f_xx : E := decoupledGrad D gradL x x; set f_xps : E := decoupledGrad D gradL x θ_ps
  set f_ps : E := decoupledGrad D gradL θ_ps θ_ps
  have hexpand : ‖θ (k + 1) ω - θ_ps‖ ^ 2 =
      ‖x - θ_ps‖ ^ 2 - 2 * γ (k + 1) * ⟪x - θ_ps, g⟫_ℝ + γ (k + 1) ^ 2 * ‖g‖ ^ 2 := by
    rw [show θ (k + 1) ω - θ_ps = (x - θ_ps) - γ (k + 1) • g by
        rw [hθ_step, saStep_apply]; abel,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hB2_split : ⟪x - θ_ps, g⟫_ℝ =
      ⟪x - θ_ps, g - f_xx⟫_ℝ + ⟪x - θ_ps, f_xx - f_xps⟫_ℝ + ⟪x - θ_ps, f_xps - f_ps⟫_ℝ := by
    conv_lhs => rw [show g = (g - f_xx) + (f_xx - f_xps) + (f_xps - f_ps) by rw [hzero]; abel]
    rw [inner_add_right, inner_add_right]
  have hmon : μ * ‖x - θ_ps‖ ^ 2 ≤ ⟪x - θ_ps, f_xps - f_ps⟫_ℝ := by
    rw [real_inner_comm]
    exact strong_monotone_decoupledGrad hstrong'.2.2 hstrong'.2.1 (hintg x θ_ps) (hintg θ_ps θ_ps)
  have hshift_inner : -(L * ε * ‖x - θ_ps‖ ^ 2) ≤ ⟪x - θ_ps, f_xx - f_xps⟫_ℝ := by
    have hshift := norm_decoupledGrad_sub_right_le hsens ((isJointLipschitzGrad_iff).mp hlip).1
      (hlip.norm_sub_right_le x) hd (hintg x x) (hintg x θ_ps)
    have hmul : ‖x - θ_ps‖ * ‖f_xx - f_xps‖ ≤ L * ε * ‖x - θ_ps‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hshift (norm_nonneg (x - θ_ps))]
    linarith [neg_le_of_abs_le ((abs_real_inner_le_norm (x - θ_ps) (f_xx - f_xps)).trans hmul)]
  have hB2_lower :
      ⟪x - θ_ps, g - f_xx⟫_ℝ + effMu μ L ε * ‖x - θ_ps‖ ^ 2 ≤ ⟪x - θ_ps, g⟫_ℝ := by
    rw [effMu_apply, hB2_split]; linarith
  have hB3_upper : ‖g‖ ^ 2 ≤ 2 * L ^ 2 * ‖x - θ_ps‖ ^ 2 + 2 * σ ^ 2 := by
    have h1sq : ‖g - gradL θ_ps zk‖ ^ 2 ≤ L ^ 2 * ‖x - θ_ps‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hlip.norm_sub_left_le x θ_ps zk) 2]
    have h2sq : ‖gradL θ_ps zk - f_ps‖ ^ 2 ≤ σ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [f_ps] using ((isLocallyBoundedGradNoise_iff).mp hnoise).2 θ_ps zk) 2
    have hsq := norm_add_sq_le_two (g - gradL θ_ps zk) (gradL θ_ps zk - f_ps)
    rw [show (g - gradL θ_ps zk) + (gradL θ_ps zk - f_ps) = g by rw [hzero]; abel] at hsq
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hB2_lower (by positivity : 0 ≤ 2 * γ (k + 1))
  have hmul3 := mul_le_mul_of_nonneg_left hB3_upper (sq_nonneg (γ (k + 1)))
  linarith

/-! ### 3. Iterate integrability and iterated MSE expansion -/

section ControlledMarkov

variable {Ω E Z : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [MeasurableSpace Z] [PseudoMetricSpace Z]
  {P_Ω : Measure Ω} {ℱ : Filtration ℕ mΩ} {P : Kernel (E × Z) Z}
  {μ L σ ε : ℝ} {D : E → Measure Z} {ℓ : E → Z → ℝ} {gradL : E → Z → E} {θ_ps : E}
  {γ : ℕ → ℝ} {θ : ℕ → Ω → E} {z : ℕ → Ω → Z}

/-- Inductive square-integrability of controlled Markov SA iterates `‖θ k ω - θ_ps‖ ^ 2`
from square-integrability of `θ 0` and linear growth of `gradL`. -/
theorem integrable_sq_dist_of_isControlledMarkovSA [IsFiniteMeasure P_Ω]
    [IsProbabilityMeasure (D θ_ps)]
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps) (hps : IsPerformativeStable D ℓ θ_ps)
    (hintℓ : ∀ θ' : E, Integrable (ℓ θ') (D θ_ps))
    (hintg : ∀ θ' : E, Integrable (gradL θ') (D θ_ps))
    (hint0 : Integrable (fun ω ↦ ‖θ 0 ω - θ_ps‖ ^ 2) P_Ω) :
    ∀ k : ℕ, Integrable (fun ω ↦ ‖θ k ω - θ_ps‖ ^ 2) P_Ω := fun k ↦ by
  induction k with
  | zero => exact hint0
  | succ k ih =>
    have hsm : StronglyMeasurable (fun ω ↦ ‖θ (k + 1) ω - θ_ps‖ ^ 2) :=
      (((hSA.stronglyMeasurable_theta (k + 1)).mono (ℱ.le (k + 1))).sub
        stronglyMeasurable_const).norm.pow 2
    set c : ℝ := 4 * γ (k + 1) ^ 2 * (σ + L) ^ 2
    have hdom : Integrable (fun ω ↦ c + (2 + c) * ‖θ k ω - θ_ps‖ ^ 2) P_Ω :=
      (integrable_const c).add (ih.const_mul (2 + c))
    refine hdom.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hstep := norm_add_sq_le_two (θ k ω - θ_ps)
      (-(γ (k + 1) • gradL (θ k ω) (z (k + 1) ω)))
    rw [show (θ k ω - θ_ps) + -(γ (k + 1) • gradL (θ k ω) (z (k + 1) ω)) =
        θ (k + 1) ω - θ_ps by rw [hSA.theta_succ k ω, saStep_apply]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hstep
    have hgrad := norm_gradL_le_linear_growth hstrong hlip hnoise hps hintℓ hintg le_rfl
      (θ k ω) (z (k + 1) ω)
    have hgrad_sq : ‖gradL (θ k ω) (z (k + 1) ω)‖ ^ 2 ≤
        2 * (σ + L) ^ 2 * (1 + ‖θ k ω - θ_ps‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
      nlinarith [sq_nonneg (1 - ‖θ k ω - θ_ps‖), sq_nonneg (σ + L)]
    linarith [mul_le_mul_of_nonneg_left hgrad_sq (by positivity : 0 ≤ 2 * γ (k + 1) ^ 2)]

/-- First-moment integrability of controlled Markov SA iterate distances `‖θ k ω - θ_ps‖`. -/
theorem integrable_dist_of_isControlledMarkovSA [IsFiniteMeasure P_Ω]
    [IsProbabilityMeasure (D θ_ps)]
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps) (hps : IsPerformativeStable D ℓ θ_ps)
    (hintℓ : ∀ θ' : E, Integrable (ℓ θ') (D θ_ps))
    (hintg : ∀ θ' : E, Integrable (gradL θ') (D θ_ps))
    (hint0 : Integrable (fun ω ↦ ‖θ 0 ω - θ_ps‖ ^ 2) P_Ω) :
    ∀ k : ℕ, Integrable (fun ω ↦ ‖θ k ω - θ_ps‖) P_Ω := fun k ↦ by
  have hsq := integrable_sq_dist_of_isControlledMarkovSA hSA hstrong hlip hnoise hps
    hintℓ hintg hint0 k
  have hdom : Integrable (fun ω ↦ 1 + ‖θ k ω - θ_ps‖ ^ 2) P_Ω :=
    (integrable_const (1 : ℝ)).add hsq
  refine hdom.mono' ((((hSA.stronglyMeasurable_theta k).mono (ℱ.le k)).sub
    stronglyMeasurable_const).norm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [sq_nonneg (‖θ k ω - θ_ps‖ - 1)]

private theorem integrable_inner_grad_bias [IsFiniteMeasure P_Ω]
    [∀ θ', IsProbabilityMeasure (D θ')]
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps) (hsens : IsEpsilonSensitive D ε)
    (hps : IsPerformativeStable D ℓ θ_ps)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hintℓ : ∀ θ' θ'', Integrable (ℓ θ') (D θ''))
    (hintg : ∀ θ' θ'', Integrable (gradL θ') (D θ''))
    (hint0 : Integrable (fun ω ↦ ‖θ 0 ω - θ_ps‖ ^ 2) P_Ω) {s : ℕ} (hγ_ne : γ (s + 1) ≠ 0) :
    Integrable (fun ω ↦ ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
      decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ) P_Ω := by
  have hL_nn : 0 ≤ L := ((isJointLipschitzGrad_iff).mp hlip).1
  have hσ_nn : 0 ≤ σ := ((isLocallyBoundedGradNoise_iff).mp hnoise).1
  have hzero := decoupledGrad_ps_eq_zero hstrong hlip hps
    (fun y ↦ hintℓ y θ_ps) (fun y ↦ hintg y θ_ps)
  have hθs_sm : StronglyMeasurable (θ s) := (hSA.stronglyMeasurable_theta s).mono (ℱ.le s)
  have hgrad_sm : StronglyMeasurable (fun ω ↦ gradL (θ s ω) (z (s + 1) ω)) := by
    rw [show (fun ω ↦ gradL (θ s ω) (z (s + 1) ω)) =
        fun ω ↦ (γ (s + 1))⁻¹ • (θ s ω - θ (s + 1) ω) by
      ext ω
      have hstep := hSA.theta_succ s ω; rw [saStep_apply] at hstep
      rw [show θ s ω - θ (s + 1) ω = γ (s + 1) • gradL (θ s ω) (z (s + 1) ω) by
        rw [hstep, sub_sub_cancel], inv_smul_smul₀ hγ_ne]]
    exact (hθs_sm.sub ((hSA.stronglyMeasurable_theta (s + 1)).mono (ℱ.le (s + 1)))).const_smul _
  have hsq_int := integrable_sq_dist_of_isControlledMarkovSA hSA hstrong hlip hnoise hps
    (fun y ↦ hintℓ y θ_ps) (fun y ↦ hintg y θ_ps) hint0 s
  let K : ℝ := σ + L + L + L * |ε|
  refine integrable_inner_dist_mul_linear (by positivity : 0 ≤ K)
    (stronglyMeasurable_const.sub hθs_sm)
    (hgrad_sm.sub ((continuous_decoupledGrad_diag hlip hsens hd hintg).comp_stronglyMeasurable
      hθs_sm)) hsq_int (fun ω ↦ by rw [norm_sub_rev]) (fun ω ↦ ?_)
  have h1 := norm_gradL_le_linear_growth hstrong hlip hnoise hps (fun y ↦ hintℓ y θ_ps)
    (fun y ↦ hintg y θ_ps) le_rfl (θ s ω) (z (s + 1) ω)
  have hleft := norm_decoupledGrad_sub_left_le (hlip.norm_sub_left_le (θ s ω) θ_ps)
    (hintg (θ s ω) (θ s ω)) (hintg θ_ps (θ s ω))
  have hright := norm_decoupledGrad_sub_right_le hsens hL_nn (hlip.norm_sub_right_le θ_ps) hd
    (hintg θ_ps (θ s ω)) (hintg θ_ps θ_ps)
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (decoupledGrad D gradL (θ s ω) (θ s ω)) (decoupledGrad D gradL θ_ps (θ s ω))
    (decoupledGrad D gradL θ_ps θ_ps)
  simp only [hzero, sub_zero] at htri hright
  have hε : L * ε ≤ L * |ε| := mul_le_mul_of_nonneg_left (le_abs_self ε) hL_nn
  have hsub := norm_sub_le (gradL (θ s ω) (z (s + 1) ω))
    (decoupledGrad D gradL (θ s ω) (θ s ω))
  have hLL_nn : 0 ≤ L + L * |ε| := by positivity
  dsimp only [K]; nlinarith [norm_nonneg (θ s ω - θ_ps)]

/-- **Iterated MSE expansion** (`\label{eq:inter}`, `main.tex:515-520`): under the one-step
contraction cap `2 * L ^ 2 * γ s ≤ effMu μ L ε`, `0 ≤ γ s`, and `γ s * effMu μ L ε ≤ 1` for
`1 ≤ s ≤ k`, taking expectations in Lemma 1 and unrolling the recursion yields the finite-horizon
MSE expansion. -/
theorem iterated_mse_expansion [IsProbabilityMeasure P_Ω] [∀ θ', IsProbabilityMeasure (D θ')]
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps) (hsens : IsEpsilonSensitive D ε)
    (hps : IsPerformativeStable D ℓ θ_ps)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hintℓ : ∀ θ' θ'', Integrable (ℓ θ') (D θ''))
    (hintg : ∀ θ' θ'', Integrable (gradL θ') (D θ''))
    (hint0 : Integrable (fun ω ↦ ‖θ 0 ω - θ_ps‖ ^ 2) P_Ω)
    {k : ℕ} (hγ_nn : ∀ s : ℕ, 1 ≤ s → s ≤ k → 0 ≤ γ s)
    (hγ_smooth : ∀ s : ℕ, 1 ≤ s → s ≤ k → 2 * L ^ 2 * γ s ≤ effMu μ L ε)
    (hγ_le1 : ∀ s : ℕ, 1 ≤ s → s ≤ k → γ s * effMu μ L ε ≤ 1) :
    ∫ ω, ‖θ k ω - θ_ps‖ ^ 2 ∂P_Ω ≤
      prodFactor γ (effMu μ L ε) 1 k * ∫ ω, ‖θ 0 ω - θ_ps‖ ^ 2 ∂P_Ω +
        2 * σ ^ 2 * ∑ s ∈ Finset.range k,
          prodFactor γ (effMu μ L ε) (s + 2) k * γ (s + 1) ^ 2 +
        2 * ∑ s ∈ Finset.range k,
          prodFactor γ (effMu μ L ε) (s + 2) k * γ (s + 1) *
            ∫ ω, ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
              decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ ∂P_Ω := by
  set μ_t : ℝ := effMu μ L ε
  have hint_sq := integrable_sq_dist_of_isControlledMarkovSA hSA hstrong hlip hnoise hps
    (fun y ↦ hintℓ y θ_ps) (fun y ↦ hintg y θ_ps) hint0
  have hone_step : ∀ s : ℕ, s < k →
      ∫ ω, ‖θ (s + 1) ω - θ_ps‖ ^ 2 ∂P_Ω ≤
        (1 - γ (s + 1) * μ_t) * ∫ ω, ‖θ s ω - θ_ps‖ ^ 2 ∂P_Ω + 2 * σ ^ 2 * γ (s + 1) ^ 2 +
          2 * γ (s + 1) * ∫ ω, ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
            decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ ∂P_Ω := fun s hs ↦ by
    have hgnn : 0 ≤ γ (s + 1) := hγ_nn (s + 1) (by omega) (by omega)
    have hgsmooth : 2 * L ^ 2 * γ (s + 1) ≤ μ_t := hγ_smooth (s + 1) (by omega) (by omega)
    by_cases hγ0 : γ (s + 1) = 0
    · have hθ_eq : ∀ ω, θ (s + 1) ω = θ s ω := fun ω ↦ by
        rw [hSA.theta_succ s ω, saStep_apply, hγ0, zero_smul, sub_zero]
      simp [hθ_eq, hγ0]
    · have h1i : Integrable (fun ω ↦ (1 - γ (s + 1) * μ_t) * ‖θ s ω - θ_ps‖ ^ 2) P_Ω :=
        (hint_sq s).const_mul _
      have h2i : Integrable (fun _ : Ω ↦ 2 * σ ^ 2 * γ (s + 1) ^ 2) P_Ω := integrable_const _
      have h12i : Integrable (fun ω ↦
          (1 - γ (s + 1) * μ_t) * ‖θ s ω - θ_ps‖ ^ 2 + 2 * σ ^ 2 * γ (s + 1) ^ 2) P_Ω :=
        h1i.add h2i
      have h3i : Integrable (fun ω ↦ 2 * γ (s + 1) *
          ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
            decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ) P_Ω :=
        (integrable_inner_grad_bias hSA hstrong hlip hnoise hsens hps hd
          hintℓ hintg hint0 hγ0).const_mul _
      have hmono : ∫ ω, ‖θ (s + 1) ω - θ_ps‖ ^ 2 ∂P_Ω ≤
          ∫ ω, ((1 - γ (s + 1) * μ_t) * ‖θ s ω - θ_ps‖ ^ 2 + 2 * σ ^ 2 * γ (s + 1) ^ 2 +
            2 * γ (s + 1) * ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
              decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ) ∂P_Ω :=
        integral_mono (hint_sq (s + 1)) (h12i.add h3i) fun ω ↦ by
          have h1 := lemma_one_step_square hstrong hlip hnoise hsens hps hd hintℓ hintg hgnn
            (hSA.theta_succ s ω)
          have hneg : ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
              decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ =
              -⟪θ s ω - θ_ps, gradL (θ s ω) (z (s + 1) ω) -
                decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ := by rw [← inner_neg_left, neg_sub]
          have hcoeff : 1 - 2 * γ (s + 1) * μ_t + 2 * L ^ 2 * γ (s + 1) ^ 2 ≤
              1 - γ (s + 1) * μ_t := by
            linarith [mul_le_mul_of_nonneg_left hgsmooth hgnn]
          have hmul_sq := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖θ s ω - θ_ps‖)
          rw [hneg]; linarith
      rwa [integral_add h12i h3i, integral_add h1i h2i, integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_const_mul] at hmono
  suffices hgen : ∀ n : ℕ, n ≤ k →
      ∫ ω, ‖θ n ω - θ_ps‖ ^ 2 ∂P_Ω ≤
        prodFactor γ μ_t 1 n * ∫ ω, ‖θ 0 ω - θ_ps‖ ^ 2 ∂P_Ω +
          2 * σ ^ 2 * ∑ s ∈ Finset.range n, prodFactor γ μ_t (s + 2) n * γ (s + 1) ^ 2 +
          2 * ∑ s ∈ Finset.range n, prodFactor γ μ_t (s + 2) n * γ (s + 1) *
            ∫ ω, ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
              decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ ∂P_Ω from hgen k le_rfl
  intro n hn
  induction n with
  | zero => rw [prodFactor_of_lt γ μ_t (by omega)]; simp
  | succ n ih =>
    have hstep := hone_step n (by omega)
    have hmul := mul_le_mul_of_nonneg_left (ih (by omega))
      (sub_nonneg.mpr (hγ_le1 (n + 1) (by omega) hn))
    have hG1 := (prodFactor_succ_right γ μ_t (by omega : 1 ≤ n + 1)).symm
    have hsum1 := sum_range_prodFactor_succ γ μ_t n (fun s ↦ γ (s + 1) ^ 2)
    have hsum2 := sum_range_prodFactor_succ γ μ_t n (fun s ↦ γ (s + 1) *
      ∫ ω, ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
        decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ ∂P_Ω)
    simp_rw [← mul_assoc] at hsum2
    rw [← hG1, ← hsum1, ← hsum2]; linarith

/-! ### 4. Lemma 2: Benveniste Poisson decomposition -/

omit [CompleteSpace E] [PseudoMetricSpace Z] in
private theorem stronglyMeasurable_poissonExpect [IsMarkovKernel P]
    {hatGradL : E → Z → E} (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hhat_sm : StronglyMeasurable (Function.uncurry hatGradL)) (m n : ℕ) :
    StronglyMeasurable
      (fun ω ↦ kernelExpect (sliceKernel P (θ m ω)) (hatGradL (θ m ω)) (z n ω)) := by
  have h1 : StronglyMeasurable (fun q : E × Z ↦ ∫ z', hatGradL q.1 z' ∂(P q)) :=
    (hhat_sm.comp_measurable
      (measurable_fst.fst.prodMk measurable_snd)).integral_kernel_prod_right'
  simpa [kernelExpect_def, sliceKernel_apply, Function.comp_def] using
    h1.comp_measurable (((hSA.measurable_theta m).mono (ℱ.le m) le_rfl).prodMk
      ((hSA.measurable_z n).mono (ℱ.le n) le_rfl))

private theorem poisson_pointwise_bound [IsProbabilityMeasure (D θ_ps)]
    {L_PH L_bar L_hat : ℝ} {hatGradL : E → Z → E}
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps)
    (hsmooth : IsSmoothPoissonKernel L_PH P hatGradL) (hps : IsPerformativeStable D ℓ θ_ps)
    (hLhat : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps)
    (hLbar : σ + L ≤ L_bar) (hμ_t : 0 < effMu μ L ε)
    (hγ : IsAdmissibleStepSize (effMu μ L ε) L
      (constC2 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar)
      (constC3 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar L_hat (effMu μ L ε)) L_hat γ)
    (hintℓ : ∀ θ' : E, Integrable (ℓ θ') (D θ_ps))
    (hintg : ∀ θ' : E, Integrable (gradL θ') (D θ_ps)) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    let μ_t := effMu μ L ε; let ς := varsigma (γ 1) μ_t
    let c := fun s : ℕ ↦ γ s * prodFactor γ μ_t (s + 1) k
    let u := fun s : ℕ ↦ θ (s - 1) ω - θ_ps
    let H := fun s : ℕ ↦ hatGradL (θ (s - 1) ω) (z s ω)
    let Q := fun s : ℕ ↦
      kernelExpect (sliceKernel P (θ (s - 1) ω)) (hatGradL (θ (s - 1) ω)) (z s ω)
    let R := fun s : ℕ ↦
      kernelExpect (sliceKernel P (θ (s - 1) ω)) (hatGradL (θ (s - 1) ω)) (z (s - 1) ω)
    2 * ((∑ s ∈ Finset.Icc 1 k, c s * ⟪-u s, H s - Q s⟫_ℝ) -
        (-∑ s ∈ Finset.Icc 2 k, c s * ⟪u s, H s - R s⟫_ℝ)) ≤
      (∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
        (constC1 ς L_PH L_bar L_hat μ_t + constC2 ς L_PH L_bar * ‖θ (s - 1) ω - θ_ps‖ ^ 2 +
          constC3 ς L_PH L_bar L_hat μ_t * ‖θ (s - 2) ω - θ_ps‖ ^ 2)) +
      γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * ‖θ 0 ω - θ_ps‖ ^ 2)) +
      γ k * L_hat * (1 + 3 * ‖θ (k - 1) ω - θ_ps‖ ^ 2) := by
  dsimp only
  set μ_t : ℝ := effMu μ L ε; set ς : ℝ := varsigma (γ 1) μ_t
  set c : ℕ → ℝ := fun s ↦ γ s * prodFactor γ μ_t (s + 1) k
  set u : ℕ → E := fun s ↦ θ (s - 1) ω - θ_ps
  set H : ℕ → E := fun s ↦ hatGradL (θ (s - 1) ω) (z s ω)
  set Q : ℕ → E := fun s ↦
    kernelExpect (sliceKernel P (θ (s - 1) ω)) (hatGradL (θ (s - 1) ω)) (z s ω)
  set R : ℕ → E := fun s ↦
    kernelExpect (sliceKernel P (θ (s - 1) ω)) (hatGradL (θ (s - 1) ω)) (z (s - 1) ω)
  obtain ⟨hLbar_nn, hL_PH_nn, hLh_pos, hς_nn, _, hC3_nn⟩ :=
    poisson_const_signs hlip hnoise hsmooth hLhat hLbar hμ_t (hγ.pos 1).le
  have hsmooth_lip := ((isSmoothPoissonKernel_iff).mp hsmooth).2
  have hG_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ prodFactor γ μ_t m k := fun m hm ↦
    prodFactor_nonneg fun i hi ↦ hγ.mul_effMu_le_one hLh_pos hC3_nn
      (by have := (Finset.mem_Icc.mp hi).1; omega)
  have hc_nn : ∀ s : ℕ, 0 ≤ c s := fun s ↦ mul_nonneg (hγ.pos s).le (hG_nn (s + 1) (by omega))
  rw [benveniste_five_term_identity hk c u H Q R]
  have hsum_bd :
      2 * (∑ s ∈ Finset.Icc 2 k,
        (-(c s * ⟪u s, R s - Q (s - 1)⟫_ℝ) - c s * ⟪u s - u (s - 1), Q (s - 1)⟫_ℝ -
         (c s - c (s - 1)) * ⟪u (s - 1), Q (s - 1)⟫_ℝ)) ≤
        ∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
          (constC1 ς L_PH L_bar L_hat μ_t + constC2 ς L_PH L_bar * ‖θ (s - 1) ω - θ_ps‖ ^ 2 +
            constC3 ς L_PH L_bar L_hat μ_t * ‖θ (s - 2) ω - θ_ps‖ ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1; have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
    have hsub2 : s - 1 - 1 = s - 2 := by omega
    have hgs_pos : 0 < γ s := hγ.pos s; have hg_prev_pos : 0 < γ (s - 1) := hγ.pos (s - 1)
    have hG_s : 0 ≤ prodFactor γ μ_t (s + 1) k := hG_nn (s + 1) (by omega)
    have hgg : c s * γ (s - 1) ≤ ς * (γ s ^ 2 * prodFactor γ μ_t (s + 1) k) := by
      have h1 := mul_le_mul_of_nonneg_left
        (hγ.prev_le_varsigma_mul hμ_t.le (k := s) (by omega)) hgs_pos.le
      have := mul_le_mul_of_nonneg_right h1 hG_s; dsimp only [c]; linarith
    set a : ℝ := ‖θ (s - 1) ω - θ_ps‖; set b : ℝ := ‖θ (s - 2) ω - θ_ps‖
    have hstep_norm : ‖θ (s - 1) ω - θ (s - 2) ω‖ ≤ γ (s - 1) * L_bar * (1 + b) := by
      have hsucc := hSA.theta_succ (s - 2) ω
      rw [show s - 2 + 1 = s - 1 by omega, saStep_apply] at hsucc
      rw [show θ (s - 1) ω - θ (s - 2) ω = -(γ (s - 1) • gradL (θ (s - 2) ω) (z (s - 1) ω)) by
          rw [hsucc]; abel, norm_neg, norm_smul, Real.norm_of_nonneg hg_prev_pos.le]
      linarith [mul_le_mul_of_nonneg_left (norm_gradL_le_linear_growth hstrong hlip hnoise hps
        hintℓ hintg hLbar (θ (s - 2) ω) (z (s - 1) ω)) hg_prev_pos.le]
    have hQ_bd : ‖Q (s - 1)‖ ≤ L_hat * (1 + b) := by
      simpa [Q, hsub2, b] using hLhat.norm_kernelExpect_le (θ (s - 2) ω) (z (s - 1) ω)
    have ht2 : -(c s * ⟪u s, R s - Q (s - 1)⟫_ℝ) ≤
        ς * L_PH * L_bar * (γ s ^ 2 * prodFactor γ μ_t (s + 1) k) *
          (1 / 2 + (1 / 2) * b ^ 2 + a ^ 2) := by
      have hcs := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (abs_real_inner_le_norm (u s) (R s - Q (s - 1)))) (hc_nn s)
      have hlip_p : ‖R s - Q (s - 1)‖ ≤ L_PH * ‖θ (s - 1) ω - θ (s - 2) ω‖ := by
        simpa [R, Q, hsub2] using hsmooth_lip (θ (s - 1) ω) (θ (s - 2) ω) (z (s - 1) ω)
      have h1 : c s * (a * ‖R s - Q (s - 1)‖) ≤
          (c s * γ (s - 1)) * (L_PH * L_bar) * (a * (1 + b)) := by
        linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hlip_p.trans (mul_le_mul_of_nonneg_left hstep_norm hL_PH_nn))
          (norm_nonneg (θ (s - 1) ω - θ_ps))) (hc_nn s)]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hgg (by positivity : 0 ≤ L_PH * L_bar))
        (by nlinarith [sq_nonneg (a - 1), sq_nonneg (a - b)] :
          a * (1 + b) ≤ 1 / 2 + (1 / 2) * b ^ 2 + a ^ 2) (by positivity) (by positivity)
      dsimp only [u] at hcs; linarith
    have ht3 : -(c s * ⟪u s - u (s - 1), Q (s - 1)⟫_ℝ) ≤
        2 * ς * L_bar * L_hat * (γ s ^ 2 * prodFactor γ μ_t (s + 1) k) * (1 + b ^ 2) := by
      rw [show u s - u (s - 1) = θ (s - 1) ω - θ (s - 2) ω by dsimp only [u]; rw [hsub2]; abel]
      have hcs := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (abs_real_inner_le_norm (θ (s - 1) ω - θ (s - 2) ω) (Q (s - 1))))
        (hc_nn s)
      have h1 : c s * (‖θ (s - 1) ω - θ (s - 2) ω‖ * ‖Q (s - 1)‖) ≤
          (c s * γ (s - 1)) * (L_bar * L_hat) * (1 + b) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left
          (mul_le_mul hstep_norm hQ_bd (norm_nonneg _) (by positivity)) (hc_nn s)]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hgg (by positivity : 0 ≤ L_bar * L_hat))
        (by nlinarith [sq_nonneg (1 - b)] : (1 + b) ^ 2 ≤ 2 * (1 + b ^ 2))
        (sq_nonneg _) (by positivity)
      linarith
    have ht4 : -((c s - c (s - 1)) * ⟪u (s - 1), Q (s - 1)⟫_ℝ) ≤
        (1 + μ_t) * ς * L_hat * (γ s ^ 2 * prodFactor γ μ_t (s + 1) k) *
          (1 / 2 + (3 / 2) * b ^ 2) := by
      have hdiff_c : |c s - c (s - 1)| ≤
          (1 + μ_t) * ς * γ s ^ 2 * prodFactor γ μ_t (s + 1) k := by
        have hidx : s - 1 + 1 = s := by omega
        simpa only [c, hidx] using abs_step_prod_diff_le hγ hμ_t hLh_pos hC3_nn hs2 hsk
      have hinner : |⟪u (s - 1), Q (s - 1)⟫_ℝ| ≤ L_hat * (1 / 2 + (3 / 2) * b ^ 2) := by
        simpa [u, hsub2, b] using abs_inner_linear_le hLh_pos.le
          (show ‖Q (s - 1)‖ ≤ L_hat * (1 + ‖u (s - 1)‖) by simpa [u, hsub2, b] using hQ_bd)
      have hcs : -((c s - c (s - 1)) * ⟪u (s - 1), Q (s - 1)⟫_ℝ) ≤
          |c s - c (s - 1)| * |⟪u (s - 1), Q (s - 1)⟫_ℝ| := by
        rw [← abs_mul, ← abs_neg]; exact le_abs_self _
      linarith [mul_le_mul hdiff_c hinner (abs_nonneg _) (by positivity)]
    have hcomb :
        2 * (ς * L_PH * L_bar * (γ s ^ 2 * prodFactor γ μ_t (s + 1) k) *
              (1 / 2 + (1 / 2) * b ^ 2 + a ^ 2) +
            2 * ς * L_bar * L_hat * (γ s ^ 2 * prodFactor γ μ_t (s + 1) k) * (1 + b ^ 2) +
            (1 + μ_t) * ς * L_hat * (γ s ^ 2 * prodFactor γ μ_t (s + 1) k) *
              (1 / 2 + (3 / 2) * b ^ 2)) =
          γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
            (constC1 ς L_PH L_bar L_hat μ_t + constC2 ς L_PH L_bar * a ^ 2 +
              constC3 ς L_PH L_bar L_hat μ_t * b ^ 2) := by
      rw [constC3_apply, constC2_apply, constC1_apply]; ring
    linarith
  have hA5_bd : 2 * (-c 1 * ⟪u 1, H 1⟫_ℝ + c k * ⟪u k, Q k⟫_ℝ) ≤
      γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * ‖θ 0 ω - θ_ps‖ ^ 2)) +
        γ k * L_hat * (1 + 3 * ‖θ (k - 1) ω - θ_ps‖ ^ 2) := by
    have hck : c k = γ k := by dsimp only [c]; rw [prodFactor_of_lt γ μ_t (by omega), mul_one]
    have h1 := mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (abs_inner_linear_le hLh_pos.le
        (hLhat.norm_hatGradL_le (θ 0 ω) (z 1 ω)))) (hc_nn 1)
    have h2 := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_inner_linear_le hLh_pos.le
        (hLhat.norm_kernelExpect_le (θ (k - 1) ω) (z k ω)))) (hγ.pos k).le
    rw [hck]; dsimp only [u, H, Q, c] at h1 h2 ⊢; linarith
  linarith

/-- **Lemma 2** (`\label{lem:poisson}`, `main.tex:523-536`, App. C.2 lines 909–1088):
Benveniste five-term Poisson-equation decomposition bounding the accumulated Markovian gradient
bias sum in terms of iterate mean squared errors `Δ m = ∫ ω, ‖θ m ω - θ_ps‖ ^ 2 ∂P_Ω`. -/
theorem lemma_poisson_decomp [IsProbabilityMeasure P_Ω] [IsMarkovKernel P]
    {L_PH L_bar L_hat : ℝ} {hatGradL : E → Z → E} [IsProbabilityMeasure (D θ_ps)]
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps)
    (hpois : IsPoissonSolution D P gradL hatGradL)
    (hsmooth : IsSmoothPoissonKernel L_PH P hatGradL) (hps : IsPerformativeStable D ℓ θ_ps)
    (hLhat : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps)
    (hLbar : σ + L ≤ L_bar) (hμ_t : 0 < effMu μ L ε)
    (hγ : IsAdmissibleStepSize (effMu μ L ε) L
      (constC2 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar)
      (constC3 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar L_hat (effMu μ L ε)) L_hat γ)
    (hintℓ : ∀ θ' : E, Integrable (ℓ θ') (D θ_ps))
    (hintg : ∀ θ' : E, Integrable (gradL θ') (D θ_ps))
    (hint0 : Integrable (fun ω ↦ ‖θ 0 ω - θ_ps‖ ^ 2) P_Ω) {k : ℕ} (hk : 1 ≤ k) :
    let μ_t := effMu μ L ε; let ς := varsigma (γ 1) μ_t
    let C₁ := constC1 ς L_PH L_bar L_hat μ_t; let C₂ := constC2 ς L_PH L_bar
    let C₃ := constC3 ς L_PH L_bar L_hat μ_t
    let Δ := fun m : ℕ ↦ ∫ ω, ‖θ m ω - θ_ps‖ ^ 2 ∂P_Ω
    2 * ∑ s ∈ Finset.range k, prodFactor γ μ_t (s + 2) k * γ (s + 1) *
        ∫ ω, ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
          decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ ∂P_Ω ≤
      (∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
        (C₁ + C₂ * Δ (s - 1) + C₃ * Δ (s - 2))) +
      γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * Δ 0) + γ 1 * C₁) +
      γ k * L_hat * (1 + 3 * Δ (k - 1)) := by
  dsimp only
  set μ_t : ℝ := effMu μ L ε; set ς : ℝ := varsigma (γ 1) μ_t
  set C₁ : ℝ := constC1 ς L_PH L_bar L_hat μ_t; set C₂ : ℝ := constC2 ς L_PH L_bar
  set C₃ : ℝ := constC3 ς L_PH L_bar L_hat μ_t
  set Δ : ℕ → ℝ := fun m ↦ ∫ ω, ‖θ m ω - θ_ps‖ ^ 2 ∂P_Ω
  set PH : E → Z → E := fun θ' z' ↦ kernelExpect (sliceKernel P θ') (hatGradL θ') z'
  have hpois' := (isPoissonSolution_iff).mp hpois
  obtain ⟨_, _, hLh_pos, _, hC1_nn, hC3_nn⟩ :=
    poisson_const_signs hlip hnoise hsmooth hLhat hLbar hμ_t (hγ.pos 1).le
  have hint_sq := integrable_sq_dist_of_isControlledMarkovSA hSA hstrong hlip hnoise hps
    hintℓ hintg hint0
  have hint_dist := integrable_dist_of_isControlledMarkovSA hSA hstrong hlip hnoise hps
    hintℓ hintg hint0
  have hθ_sm : ∀ m : ℕ, StronglyMeasurable (θ m) := fun m ↦
    (hSA.stronglyMeasurable_theta m).mono (ℱ.le m)
  have hhat_sm : ∀ m n : ℕ, StronglyMeasurable (fun ω ↦ hatGradL (θ m ω) (z n ω)) := fun m n ↦
    hpois'.1.comp_measurable (((hSA.measurable_theta m).mono (ℱ.le m) le_rfl).prodMk
      ((hSA.measurable_z n).mono (ℱ.le n) le_rfl))
  have hPH_sm : ∀ m n : ℕ, StronglyMeasurable (fun ω ↦ PH (θ m ω) (z n ω)) :=
    stronglyMeasurable_poissonExpect hSA hpois'.1
  let c : ℕ → ℝ := fun s ↦ γ s * prodFactor γ μ_t (s + 1) k
  let u : ℕ → Ω → E := fun s ω ↦ θ (s - 1) ω - θ_ps
  let H : ℕ → Ω → E := fun s ω ↦ hatGradL (θ (s - 1) ω) (z s ω)
  let Q : ℕ → Ω → E := fun s ω ↦ PH (θ (s - 1) ω) (z s ω)
  let R : ℕ → Ω → E := fun s ω ↦ PH (θ (s - 1) ω) (z (s - 1) ω)
  have hlhs_reindex :
      ∑ s ∈ Finset.range k, prodFactor γ μ_t (s + 2) k * γ (s + 1) *
          ∫ ω, ⟪θ_ps - θ s ω, gradL (θ s ω) (z (s + 1) ω) -
            decoupledGrad D gradL (θ s ω) (θ s ω)⟫_ℝ ∂P_Ω =
        ∑ s ∈ Finset.Icc 1 k, c s * ∫ ω, ⟪-u s ω, H s ω - Q s ω⟫_ℝ ∂P_Ω := by
    rw [← sum_range_eq_sum_Icc_one k (fun s ↦ c s * ∫ ω, ⟪-u s ω, H s ω - Q s ω⟫_ℝ ∂P_Ω)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show prodFactor γ μ_t (s + 2) k * γ (s + 1) = c (s + 1) by dsimp only [c]; ring]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
    rw [show θ_ps - θ s ω = -u (s + 1) ω by simp [u],
      show gradL (θ s ω) (z (s + 1) ω) - decoupledGrad D gradL (θ s ω) (θ s ω) =
        H (s + 1) ω - Q (s + 1) ω by simpa [H, Q, PH] using hpois'.2 (θ s ω) (z (s + 1) ω)]
  have hS_term_int : ∀ s ∈ Finset.Icc 1 k,
      Integrable (fun ω ↦ c s * ⟪-u s ω, H s ω - Q s ω⟫_ℝ) P_Ω := fun s _ ↦
    (integrable_inner_dist_mul_linear (by positivity : 0 ≤ 2 * L_hat)
      ((hθ_sm (s - 1)).sub stronglyMeasurable_const).neg
      ((hhat_sm (s - 1) s).sub (hPH_sm (s - 1) s)) (hint_sq (s - 1))
      (fun ω ↦ by dsimp only [Pi.neg_apply, Pi.sub_apply]; rw [norm_neg])
      (fun ω ↦ by
        dsimp only [Pi.sub_apply]
        have htri := norm_sub_le (hatGradL (θ (s - 1) ω) (z s ω)) (PH (θ (s - 1) ω) (z s ω))
        dsimp only [PH] at htri ⊢
        linarith [hLhat.norm_hatGradL_le (θ (s - 1) ω) (z s ω),
          hLhat.norm_kernelExpect_le (θ (s - 1) ω) (z s ω)])).const_mul (c s)
  have hA1_term_int : ∀ s ∈ Finset.Icc 2 k,
      Integrable (fun ω ↦ c s * ⟪u s ω, H s ω - R s ω⟫_ℝ) P_Ω := fun s _ ↦
    (integrable_inner_dist_mul_linear (by positivity : 0 ≤ 2 * L_hat)
      ((hθ_sm (s - 1)).sub stronglyMeasurable_const)
      ((hhat_sm (s - 1) s).sub (hPH_sm (s - 1) (s - 1))) (hint_sq (s - 1)) (fun _ ↦ le_rfl)
      (fun ω ↦ by
        dsimp only [Pi.sub_apply]
        have htri := norm_sub_le (hatGradL (θ (s - 1) ω) (z s ω)) (PH (θ (s - 1) ω) (z (s - 1) ω))
        dsimp only [PH] at htri ⊢
        linarith [hLhat.norm_hatGradL_le (θ (s - 1) ω) (z s ω),
          hLhat.norm_kernelExpect_le (θ (s - 1) ω) (z (s - 1) ω)])).const_mul (c s)
  let S : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.Icc 1 k, c s * ⟪-u s ω, H s ω - Q s ω⟫_ℝ
  let A1 : Ω → ℝ := fun ω ↦ -∑ s ∈ Finset.Icc 2 k, c s * ⟪u s ω, H s ω - R s ω⟫_ℝ
  have hS_int : Integrable S P_Ω := integrable_finsetSum _ hS_term_int
  have hA1_int : Integrable A1 P_Ω := (integrable_finsetSum _ hA1_term_int).neg
  have hE_A1 : ∫ ω, A1 ω ∂P_Ω = 0 := by
    dsimp only [A1]; rw [integral_neg, integral_finsetSum _ hA1_term_int,
      Finset.sum_eq_zero fun s hs ↦ ?_, neg_zero]
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [integral_const_mul]; set m : ℕ := s - 1; have hm1 : m + 1 = s := by omega
    have hmart := hSA.integral_inner_poisson_diff_eq_zero m
      (u := fun ω ↦ θ m ω - θ_ps) ((hSA.stronglyMeasurable_theta m).sub stronglyMeasurable_const)
      (H := hatGradL) hpois'.1 (B := fun ω ↦ L_hat * (1 + ‖θ m ω - θ_ps‖))
      (fun ω ↦ by positivity) (fun ω z' ↦ hLhat.norm_hatGradL_le (θ m ω) z')
      (by
        rw [show (fun ω ↦ 2 * ‖θ m ω - θ_ps‖ * (L_hat * (1 + ‖θ m ω - θ_ps‖))) =
            fun ω ↦ (2 * L_hat) * ‖θ m ω - θ_ps‖ + (2 * L_hat) * ‖θ m ω - θ_ps‖ ^ 2 by
          ext ω; ring]
        exact ((hint_dist m).const_mul _).add ((hint_sq m).const_mul _))
    rw [show (fun ω ↦ ⟪u s ω, H s ω - R s ω⟫_ℝ) =
        fun ω ↦ ⟪θ m ω - θ_ps, hatGradL (θ m ω) (z (m + 1) ω) -
          kernelExpect (sliceKernel P (θ m ω)) (hatGradL (θ m ω)) (z m ω)⟫_ℝ by
      ext ω; dsimp only [u, H, R, PH, m]; rw [hm1], hmart, mul_zero]
  let Rsum : Ω → ℝ := fun ω ↦
    ∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
      (C₁ + C₂ * ‖θ (s - 1) ω - θ_ps‖ ^ 2 + C₃ * ‖θ (s - 2) ω - θ_ps‖ ^ 2)
  let R1 : Ω → ℝ := fun ω ↦ γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * ‖θ 0 ω - θ_ps‖ ^ 2))
  let Rk : Ω → ℝ := fun ω ↦ γ k * L_hat * (1 + 3 * ‖θ (k - 1) ω - θ_ps‖ ^ 2)
  have hRsum_term_int : ∀ s ∈ Finset.Icc 2 k,
      Integrable (fun ω ↦ γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
        (C₁ + C₂ * ‖θ (s - 1) ω - θ_ps‖ ^ 2 + C₃ * ‖θ (s - 2) ω - θ_ps‖ ^ 2)) P_Ω :=
    fun s _ ↦ (((integrable_const C₁).add ((hint_sq (s - 1)).const_mul C₂)).add
      ((hint_sq (s - 2)).const_mul C₃)).const_mul _
  have hRsum_int : Integrable Rsum P_Ω := integrable_finsetSum _ hRsum_term_int
  have hR1_int : Integrable R1 P_Ω :=
    (((integrable_const (1 : ℝ)).add ((hint_sq 0).const_mul 3)).const_mul L_hat).const_mul _
  have hRk_int : Integrable Rk P_Ω :=
    ((integrable_const (1 : ℝ)).add ((hint_sq (k - 1)).const_mul 3)).const_mul _
  have hint_mono : ∫ ω, 2 * (S ω - A1 ω) ∂P_Ω ≤ ∫ ω, (Rsum ω + R1 ω + Rk ω) ∂P_Ω :=
    integral_mono ((hS_int.sub hA1_int).const_mul 2)
      ((hRsum_int.add hR1_int).add hRk_int) fun ω ↦
        poisson_pointwise_bound hSA hstrong hlip hnoise hsmooth hps hLhat hLbar hμ_t hγ
          hintℓ hintg hk ω
  have hlhs_eval : ∫ ω, 2 * (S ω - A1 ω) ∂P_Ω =
      2 * ∑ s ∈ Finset.Icc 1 k, c s * ∫ ω, ⟪-u s ω, H s ω - Q s ω⟫_ℝ ∂P_Ω := by
    rw [integral_const_mul, integral_sub hS_int hA1_int, hE_A1, sub_zero]
    congr 1; dsimp only [S]; rw [integral_finsetSum _ hS_term_int]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  have hrhs_eval : ∫ ω, (Rsum ω + R1 ω + Rk ω) ∂P_Ω =
      (∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
        (C₁ + C₂ * Δ (s - 1) + C₃ * Δ (s - 2))) +
      γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * Δ 0)) +
      γ k * L_hat * (1 + 3 * Δ (k - 1)) := by
    have hR12 : Integrable (fun ω ↦ Rsum ω + R1 ω) P_Ω := hRsum_int.add hR1_int
    rw [integral_add hR12 hRk_int, integral_add hRsum_int hR1_int]
    have hE_sum : ∫ ω, Rsum ω ∂P_Ω =
        ∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
          (C₁ + C₂ * Δ (s - 1) + C₃ * Δ (s - 2)) := by
      dsimp only [Rsum]; rw [integral_finsetSum _ hRsum_term_int]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hi12 : Integrable (fun ω ↦ C₁ + C₂ * ‖θ (s - 1) ω - θ_ps‖ ^ 2) P_Ω :=
        (integrable_const C₁).add ((hint_sq (s - 1)).const_mul C₂)
      rw [integral_const_mul, integral_add hi12 ((hint_sq (s - 2)).const_mul C₃),
        integral_const_add_mul (hint_sq (s - 1)), integral_const_mul]
    have hE_R1 : ∫ ω, R1 ω ∂P_Ω = γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * Δ 0)) := by
      dsimp only [R1]; rw [integral_const_mul, integral_const_mul,
        integral_const_add_mul (hint_sq 0)]
    have hE_Rk : ∫ ω, Rk ω ∂P_Ω = γ k * L_hat * (1 + 3 * Δ (k - 1)) := by
      dsimp only [Rk]; rw [integral_const_mul, integral_const_add_mul (hint_sq (k - 1))]
    rw [hE_sum, hE_R1, hE_Rk]
  have hG2_nn : 0 ≤ prodFactor γ μ_t 2 k :=
    prodFactor_nonneg fun i hi ↦ hγ.mul_effMu_le_one hLh_pos hC3_nn
      (by have := (Finset.mem_Icc.mp hi).1; omega)
  have hextra_nn : 0 ≤ γ 1 * prodFactor γ μ_t 2 k * (γ 1 * C₁) := by
    have := (hγ.pos 1).le; positivity
  rw [hlhs_reindex, ← hlhs_eval]
  linarith [hint_mono.trans_eq hrhs_eval]

/-! ### 5. Combined Poisson MSE inequality -/

/-- **Combined Poisson MSE inequality** (`\label{eq:lem5}`, `main.tex:551-556`): substituting
Lemma 2 (`lemma_poisson_decomp`) into the iterated MSE expansion (`iterated_mse_expansion`) and
applying Lemma 4 (`sum_sq_mul_prodFactor_le`) yields the closed-form delay inequality driving
Lemma 3 and Theorem 1. -/
theorem poisson_mse_ineq [IsProbabilityMeasure P_Ω] [IsMarkovKernel P]
    {L_PH L_bar L_hat : ℝ} {hatGradL : E → Z → E} [∀ θ', IsProbabilityMeasure (D θ')]
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hstrong : IsStronglyConvexLoss μ ℓ gradL) (hlip : IsJointLipschitzGrad L gradL)
    (hnoise : IsLocallyBoundedGradNoise σ D gradL θ_ps)
    (hpois : IsPoissonSolution D P gradL hatGradL)
    (hsmooth : IsSmoothPoissonKernel L_PH P hatGradL)
    (hsens : IsEpsilonSensitive D ε) (hps : IsPerformativeStable D ℓ θ_ps)
    (hLhat : HasLocallyBoundedPoisson L_hat P hatGradL θ_ps)
    (hLbar : σ + L ≤ L_bar) (hμ_t : 0 < effMu μ L ε)
    (hγ : IsAdmissibleStepSize (effMu μ L ε) L
      (constC2 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar)
      (constC3 (varsigma (γ 1) (effMu μ L ε)) L_PH L_bar L_hat (effMu μ L ε)) L_hat γ)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hintℓ : ∀ θ' θ'', Integrable (ℓ θ') (D θ''))
    (hintg : ∀ θ' θ'', Integrable (gradL θ') (D θ''))
    (hint0 : Integrable (fun ω ↦ ‖θ 0 ω - θ_ps‖ ^ 2) P_Ω) {k : ℕ} (hk : 1 ≤ k) :
    let μ_t := effMu μ L ε; let ς := varsigma (γ 1) μ_t
    let C₁ := constC1 ς L_PH L_bar L_hat μ_t; let C₂ := constC2 ς L_PH L_bar
    let C₃ := constC3 ς L_PH L_bar L_hat μ_t
    let Δ := fun m : ℕ ↦ ∫ ω, ‖θ m ω - θ_ps‖ ^ 2 ∂P_Ω
    Δ k ≤ prodFactor γ μ_t 1 k * Δ 0 +
      ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) * γ k +
      (∑ s ∈ Finset.Icc 1 (k - 1), γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) k *
        (C₂ * Δ s + C₃ * Δ (s - 1))) +
      γ 1 * prodFactor γ μ_t 2 k * (L_hat * (1 + 3 * Δ 0) + γ 1 * (2 * σ ^ 2 + C₁)) +
      3 * γ k * L_hat * Δ (k - 1) := by
  dsimp only
  set μ_t : ℝ := effMu μ L ε; set ς : ℝ := varsigma (γ 1) μ_t
  set C₁ : ℝ := constC1 ς L_PH L_bar L_hat μ_t; set C₂ : ℝ := constC2 ς L_PH L_bar
  set C₃ : ℝ := constC3 ς L_PH L_bar L_hat μ_t
  set Δ : ℕ → ℝ := fun m ↦ ∫ ω, ‖θ m ω - θ_ps‖ ^ 2 ∂P_Ω
  obtain ⟨_, _, hLh_pos, _, hC1_nn, hC3_nn⟩ :=
    poisson_const_signs hlip hnoise hsmooth hLhat hLbar hμ_t (hγ.pos 1).le
  have hiter := iterated_mse_expansion hSA hstrong hlip hnoise hsens hps hd hintℓ hintg hint0
    (k := k) (fun s _ _ ↦ (hγ.pos s).le) (fun s hs _ ↦ hγ.le_smooth s hs)
    (fun s hs _ ↦ hγ.mul_effMu_le_one hLh_pos hC3_nn hs)
  have hpois_bd := lemma_poisson_decomp hSA hstrong hlip hnoise hpois hsmooth hps hLhat hLbar
    hμ_t hγ (fun y ↦ hintℓ y θ_ps) (fun y ↦ hintg y θ_ps) hint0 hk
  have hsig_split :
      2 * σ ^ 2 * ∑ s ∈ Finset.range k, prodFactor γ μ_t (s + 2) k * γ (s + 1) ^ 2 =
        2 * σ ^ 2 * (γ 1 ^ 2 * prodFactor γ μ_t 2 k) +
          2 * σ ^ 2 * ∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k := by
    rw [show ∑ s ∈ Finset.range k, prodFactor γ μ_t (s + 2) k * γ (s + 1) ^ 2 =
        ∑ s ∈ Finset.Icc 1 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k by
      rw [← sum_range_eq_sum_Icc_one k (fun s ↦ γ s ^ 2 * prodFactor γ μ_t (s + 1) k)]
      exact Finset.sum_congr rfl fun s _ ↦ by ring,
      sum_Icc_one_split_first hk, mul_add]
  have hsum_split :
      ∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
          (C₁ + C₂ * Δ (s - 1) + C₃ * Δ (s - 2)) =
        C₁ * (∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k) +
          ∑ s ∈ Finset.Icc 1 (k - 1), γ (s + 1) ^ 2 * prodFactor γ μ_t (s + 2) k *
            (C₂ * Δ s + C₃ * Δ (s - 1)) := by
    rw [show ∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
          (C₁ + C₂ * Δ (s - 1) + C₃ * Δ (s - 2)) =
        C₁ * (∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k) +
          ∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k *
            (C₂ * Δ (s - 1) + C₃ * Δ (s - 2)) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring]
    congr 1; rw [sum_Icc_two_eq_sum_Icc_one_pred hk]
    exact Finset.sum_congr rfl fun s _ ↦ by
      have hsub : s + 1 - 2 = s - 1 := by omega
      simp only [Nat.add_sub_cancel, hsub]
  have hIcc2_le_Icc1 :
      ∑ s ∈ Finset.Icc 2 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k ≤
        ∑ s ∈ Finset.Icc 1 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k := by
    rw [sum_Icc_one_split_first hk]
    have hG2 := prodFactor_nonneg (γ := γ) (a := μ_t) (m := 2) (n := k) fun i hi ↦
      hγ.mul_effMu_le_one hLh_pos hC3_nn (by have := (Finset.mem_Icc.mp hi).1; omega)
    linarith [show 0 ≤ γ 1 ^ 2 * prodFactor γ μ_t 2 k by positivity]
  have hlem4 :
      ∑ s ∈ Finset.Icc 1 k, γ s ^ 2 * prodFactor γ μ_t (s + 1) k ≤ (2 / μ_t) * γ k := by
    refine sum_sq_mul_prodFactor_le hμ_t (fun j _ ↦ hγ.pos j)
      (fun _ _ _ hij ↦ hγ.antitone hij) ?_ ?_ hk
    · rw [le_div_iff₀ hμ_t]; linarith [hγ.mul_effMu_le_one hLh_pos hC3_nn le_rfl]
    · intro ℓ hℓ; have hrat := hγ.ratio_le ℓ (by omega); have := hγ.pos ℓ; nlinarith
  have hconst_le := mul_le_mul_of_nonneg_left (hIcc2_le_Icc1.trans hlem4)
    (by positivity : 0 ≤ 2 * σ ^ 2 + C₁)
  linarith

end ControlledMarkov

end Papers.arxiv_2110_00800
end
