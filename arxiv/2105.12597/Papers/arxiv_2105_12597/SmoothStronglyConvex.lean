module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Li, Mohamad Assaad, "Distributed
   Zeroth-Order Stochastic Optimization in Time-varying Networks", arXiv:2105.12597 (v1),
   https://arxiv.org/abs/2105.12597. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2105_12597.Estimator
public import Papers.arxiv_2105_12597.Mixing

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Distributed Zeroth-Order Stochastic Optimization: Smooth Strongly Convex Convergence

Convergence rate analysis in the smooth strongly convex regime for Wenjie Li and Mohamad Assaad,
*Distributed Zeroth-Order Stochastic Optimization in Time-varying Networks* (`arXiv:2105.12597v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_12597.avgSmoothness`, `Papers.arxiv_2105_12597.strongLambda1`,
  `Papers.arxiv_2105_12597.strongLambda2`, `Papers.arxiv_2105_12597.strongLambda3`,
  `Papers.arxiv_2105_12597.strongPsi`, `Papers.arxiv_2105_12597.strongPsiStar`,
  `Papers.arxiv_2105_12597.iterDivergence`
* `Papers.arxiv_2105_12597.expected_globalCost_timeNodeAvg_sub_le_sum_iterDivergence`
* `Papers.arxiv_2105_12597.iterDivergence_succ_le_strong`,
  `Papers.arxiv_2105_12597.iterDivergence_le_strongPsi`

## Source correspondence

* Section IV.A–B & Appendices C–E (`arxiv_siam.tex`, lines 474–557 and 903–1110):
  `\label{eq:error_divergence}`, `\label{lem:rate_strong}`.
-/

public section
noncomputable section

open Finset Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_12597

/-! ### 1. Constants and Average Iterate Divergence -/

/-- Average smoothness constant `L = N⁻¹ * ∑ i, L_i` (`arxiv_siam.tex`, line 299). -/
def avgSmoothness {N : ℕ} (L : Fin N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, L i

theorem avgSmoothness_def {N : ℕ} (L : Fin N → ℝ) :
    avgSmoothness L = (N : ℝ)⁻¹ * ∑ i : Fin N, L i := by rfl

/-- Constant `λ_I = √(N * M ^ 3) * V ^ 2 * L` (`arxiv_siam.tex`, line 497). -/
def strongLambda1 (N M : ℕ) (V L_avg : ℝ) : ℝ :=
  Real.sqrt ((N : ℝ) * (M : ℝ) ^ 3) * V ^ 2 * L_avg

theorem strongLambda1_def (N M : ℕ) (V L_avg : ℝ) :
    strongLambda1 N M V L_avg = Real.sqrt ((N : ℝ) * (M : ℝ) ^ 3) * V ^ 2 * L_avg := by rfl

/-- Constant `λ_II` governing consensus-smoothness coupling (`arxiv_siam.tex`, line 498). -/
def strongLambda2 (N τ M : ℕ) (a V C L_avg : ℝ) : ℝ :=
  2 * L_avg * Real.sqrt ((N : ℝ) * (M : ℝ)) * V * C * ((2 : ℝ) ^ ((7 : ℝ) / 4) +
    (N : ℝ) * nedicRho N τ a * ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2)))

theorem strongLambda2_def (N τ M : ℕ) (a V C L_avg : ℝ) :
    strongLambda2 N τ M a V C L_avg = 2 * L_avg * Real.sqrt ((N : ℝ) * (M : ℝ)) * V * C *
      ((2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
        ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) := by rfl

/-- Constant `λ_III` governing disagreement and query variance (`arxiv_siam.tex`, line 499). -/
def strongLambda3 (N τ M : ℕ) (a V C : ℝ) : ℝ :=
  2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (((2 : ℝ) ^ ((7 : ℝ) / 4) +
    (N : ℝ) * nedicRho N τ a * ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) ^ 2 +
      1)

theorem strongLambda3_def (N τ M : ℕ) (a V C : ℝ) :
    strongLambda3 N τ M a V C = 2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 *
      (((2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
        ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) ^ 2 + 1) := by rfl

/-- Inductive rate constant `Ψ` for general step-size scales `α₀, β₀` with `t₀ = ⌈2 * μ * α₀⌉₊`
(`arxiv_siam.tex`, line 554). -/
def strongPsi (N τ M : ℕ) (a V C L_avg R μ α₀ β₀ : ℝ) : ℝ :=
  let t₀ : ℕ := ⌈2 * μ * α₀⌉₊
  max (4 * (N : ℝ) * R ^ 2 * (t₀ : ℝ) ^ ((1 : ℝ) / 2) /
      (strongLambda1 N M V L_avg +
        strongLambda2 N τ M a V C L_avg * (α₀ / β₀ ^ 2) * (t₀ : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2)
    (((α₀ * β₀ + Real.sqrt (α₀ ^ 2 * β₀ ^ 2 + 2 * (4 * μ * α₀ - 3) *
        (strongLambda3 N τ M a V C * α₀ ^ 2 / (strongLambda1 N M V L_avg ^ 2 * β₀ ^ 2)))) /
      (4 * μ * α₀ - 3)) ^ 2)

theorem strongPsi_def (N τ M : ℕ) (a V C L_avg R μ α₀ β₀ : ℝ) :
    strongPsi N τ M a V C L_avg R μ α₀ β₀ =
      let t₀ : ℕ := ⌈2 * μ * α₀⌉₊
      max (4 * (N : ℝ) * R ^ 2 * (t₀ : ℝ) ^ ((1 : ℝ) / 2) /
          (strongLambda1 N M V L_avg +
            strongLambda2 N τ M a V C L_avg * (α₀ / β₀ ^ 2) * (t₀ : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2)
        (((α₀ * β₀ + Real.sqrt (α₀ ^ 2 * β₀ ^ 2 + 2 * (4 * μ * α₀ - 3) *
            (strongLambda3 N τ M a V C * α₀ ^ 2 / (strongLambda1 N M V L_avg ^ 2 * β₀ ^ 2)))) /
          (4 * μ * α₀ - 3)) ^ 2) := by rfl

/-- Optimized rate constant `Ψ*` under tuned step-size scales (`arxiv_siam.tex`, line 500). -/
def strongPsiStar (N τ M : ℕ) (a V C L_avg R μ : ℝ) : ℝ :=
  max (4 * Real.sqrt 6 * (N : ℝ) * R ^ 2 *
      (strongLambda1 N M V L_avg + strongLambda1 N M V L_avg * strongLambda2 N τ M a V C L_avg /
        (6 * μ * Real.sqrt (strongLambda3 N τ M a V C))) ^ (-2 : ℝ))
    (Real.sqrt (6 * strongLambda3 N τ M a V C) / (strongLambda1 N M V L_avg * μ ^ 2))

theorem strongPsiStar_def (N τ M : ℕ) (a V C L_avg R μ : ℝ) :
    strongPsiStar N τ M a V C L_avg R μ =
      max (4 * Real.sqrt 6 * (N : ℝ) * R ^ 2 * (strongLambda1 N M V L_avg +
          strongLambda1 N M V L_avg * strongLambda2 N τ M a V C L_avg /
            (6 * μ * Real.sqrt (strongLambda3 N τ M a V C))) ^ (-2 : ℝ))
        (Real.sqrt (6 * strongLambda3 N τ M a V C) / (strongLambda1 N M V L_avg * μ ^ 2)) := by
  rfl

/-- Expected squared node-to-minimizer divergence `d_t = ∫ ω, ∑ i, ‖θ_i(t) - θ*‖^2 ∂μP`
(`arxiv_siam.tex`, line 519). -/
def iterDivergence {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)) (θ_star : EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    ℝ :=
  ∫ ω, ∑ i : Fin N, ‖θ t ω i - θ_star‖ ^ 2 ∂μP

theorem iterDivergence_def {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)) (θ_star : EuclideanSpace ℝ (Fin M)) :
    iterDivergence μP θ θ_star = fun t ↦ ∫ ω, ∑ i : Fin N, ‖θ t ω i - θ_star‖ ^ 2 ∂μP := by rfl

@[simp, grind =]
theorem iterDivergence_apply {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)) (θ_star : EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    iterDivergence μP θ θ_star t = ∫ ω, ∑ i : Fin N, ‖θ t ω i - θ_star‖ ^ 2 ∂μP := by rfl

/-! ### 2. Optimization Error Reduction to Average Divergence -/

private lemma convexOn_of_strongConvexOn {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))} {μ : ℝ}
    {g : EuclideanSpace ℝ (Fin M) → ℝ} (hμ : 0 ≤ μ) (hg : StrongConvexOn K μ g) :
    ConvexOn ℝ K g := by
  have hsub := strongConvexOn_iff_convex.mp hg
  refine ⟨hsub.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hc := hsub.2 hx hy ha hb hab; simp only [smul_eq_mul] at hc ⊢
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    rw [show (a * ‖x‖ + b * ‖y‖) ^ 2 =
      (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - a * b * (‖x‖ - ‖y‖) ^ 2 by ring, hab, one_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  nlinarith [mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2)
    (div_nonneg hμ zero_le_two)]

private lemma strongConvexOn_sub_ge_inner_add_sq {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))}
    {μ : ℝ} {g : EuclideanSpace ℝ (Fin M) → ℝ} (hg : StrongConvexOn K μ g)
    (hdiff : ∀ z ∈ K, DifferentiableAt ℝ g z) {x y : EuclideanSpace ℝ (Fin M)}
    (hx : x ∈ K) (hy : y ∈ K) :
    ⟪gradient g x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ g y - g x := by
  have hφ := strongConvexOn_iff_convex.mp hg
  let φ : EuclideanSpace ℝ (Fin M) → ℝ := fun z ↦ g z - (μ / 2) * ‖z‖ ^ 2
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hfg : HasFDerivAt g (InnerProductSpace.toDual ℝ _ (gradient g x))
      (x + (0 : ℝ) • (y - x)) := by simpa using (hdiff x hx).hasGradientAt.hasFDerivAt
  have hdg : HasDerivAt (fun s : ℝ ↦ g (x + s • (y - x))) ⟪gradient g x, y - x⟫ 0 := by
    simpa [Function.comp_def] using hfg.comp_hasDerivAt 0 hγ
  have hq : HasDerivAt (fun s : ℝ ↦ (μ / 2) * ‖x + s • (y - x)‖ ^ 2) (μ * ⟪x, y - x⟫) 0 := by
    have hq' : HasDerivAt (fun s : ℝ ↦ (μ / 2) *
        (‖x‖ ^ 2 + 2 * s * ⟪x, y - x⟫ + s ^ 2 * ‖y - x‖ ^ 2))
        ((μ / 2) * (0 + 2 * 1 * ⟪x, y - x⟫ + (2 : ℕ) * (0 : ℝ) ^ 1 * ‖y - x‖ ^ 2)) 0 :=
      (((hasDerivAt_const 0 (‖x‖ ^ 2)).add
        (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ⟪x, y - x⟫)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖y - x‖ ^ 2))).const_mul (μ / 2)
    have heq : (fun s : ℝ ↦ (μ / 2) * ‖x + s • (y - x)‖ ^ 2) = fun s ↦ (μ / 2) *
        (‖x‖ ^ 2 + 2 * s * ⟪x, y - x⟫ + s ^ 2 * ‖y - x‖ ^ 2) := funext fun s ↦ by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [heq]; convert hq' using 1; ring
  have hle : ∀ᶠ s : ℝ in 𝓝[>] 0, slope (fun s : ℝ ↦ φ (x + s • (y - x))) 0 s ≤ φ y - φ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hc := hφ.2 hx hy (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    rw [show (1 - s) • x + s • y = x + s • (y - x) by rw [sub_smul, one_smul, smul_sub]; abel] at hc
    simp only [φ, slope_def_field, zero_smul, add_zero, sub_zero, smul_eq_mul] at hc ⊢
    exact (div_le_iff₀ hs.1).mpr (by linarith)
  have hlim := le_of_tendsto (hdg.sub hq).tendsto_slope_zero_right (hle.mono fun s hs ↦ by
    simpa [φ, slope_def_field, Pi.sub_apply, div_eq_inv_mul] using hs)
  have hy_norm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    simpa [add_sub_cancel] using norm_add_sq_real x (y - x)
  rw [hy_norm] at hlim; linarith

private lemma strongConvexOn_gradient_monotone {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))}
    {μ : ℝ} {g : EuclideanSpace ℝ (Fin M) → ℝ} (hg : StrongConvexOn K μ g)
    (hdiff : ∀ z ∈ K, DifferentiableAt ℝ g z) {x y : EuclideanSpace ℝ (Fin M)}
    (hx : x ∈ K) (hy : y ∈ K) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, gradient g x - gradient g y⟫ := by
  have h1 := strongConvexOn_sub_ge_inner_add_sq hg hdiff hx hy
  have h2 := strongConvexOn_sub_ge_inner_add_sq hg hdiff hy hx
  rw [norm_sub_rev y x] at h1
  have hinner : ⟪x - y, gradient g x - gradient g y⟫ =
      -⟪gradient g x, y - x⟫ - ⟪gradient g y, x - y⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      real_inner_comm x (gradient g x), real_inner_comm y (gradient g x),
      real_inner_comm x (gradient g y), real_inner_comm y (gradient g y)]; ring
  linarith

private lemma globalCost_sub_le_half_avgSmoothness_sq {N M : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin M))} (hN : 1 ≤ N) (hK : Convex ℝ K) {V β₀ : ℝ}
    (hV : 0 < V) (hβ₀ : 0 < β₀) {f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ} {L : Fin N → ℝ}
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (f i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (f i) x - gradient (f i) y‖ ≤ L i * ‖x - y‖)
    {θ_star y : EuclideanSpace ℝ (Fin M)} (hθ_star : θ_star ∈ erodedSet K V β₀)
    (hmin : IsMinOn (globalCost f) K θ_star) (hy : y ∈ K) :
    globalCost f y - globalCost f θ_star ≤ (avgSmoothness L / 2) * ‖y - θ_star‖ ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hθK : θ_star ∈ K := erodedSet_subset K V β₀ hθ_star
  have hg0 := gradient_eq_zero_of_isMinOn_of_mem_erodedSet hV hβ₀ hθ_star hmin
    (differentiableAt_globalCost fun i ↦ hf_diff i θ_star hθK)
  rw [gradient_globalCost (fun i ↦ hf_diff i θ_star hθK)] at hg0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (le_abs_self _).trans (abs_sub_linear_le_half_smooth hK (hf_diff i) (hf_smooth i) hθK hy)
  rw [Finset.sum_sub_distrib, ← sum_inner, (smul_eq_zero.mp hg0).resolve_left (inv_ne_zero hN_ne),
    inner_zero_left, sub_zero, ← Finset.sum_mul, ← Finset.sum_div] at hsum
  rw [globalCost_apply, globalCost_apply, avgSmoothness_def, ← mul_sub, ← Finset.sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-- Reduction of expected global optimization error `𝔼[f(θ̄^(T)) - f(θ*)]` to the temporal average
of `iterDivergence` (`arxiv_siam.tex`, lines 514, 903–919). -/
theorem expected_globalCost_timeNodeAvg_sub_le_sum_iterDivergence {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μP : Measure Ω} [IsProbabilityMeasure μP] (hN : 1 ≤ N) {T : ℕ}
    (hT : 1 ≤ T) {K : Set (EuclideanSpace ℝ (Fin M))} {V β₀ R μ : ℝ} (hV : 0 < V) (hβ₀ : 0 < β₀)
    (hμ : 0 ≤ μ) {f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ} {L : Fin N → ℝ}
    (hf_strong : StrongConvexOn K μ (globalCost f))
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (f i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (f i) x - gradient (f i) y‖ ≤ L i * ‖x - y‖)
    {θ_star : EuclideanSpace ℝ (Fin M)} (hθ_star : θ_star ∈ erodedSet K V β₀)
    (hmin : IsMinOn (globalCost f) K θ_star) {θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)}
    (hθ_meas : ∀ t ∈ Finset.Icc (1 : ℕ) T, ∀ i : Fin N, Measurable (fun ω ↦ θ t ω i))
    (hθ_mem : ∀ t ∈ Finset.Icc (1 : ℕ) T, ∀ (ω : Ω) (i : Fin N), θ t ω i ∈ K)
    (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R) :
    ∫ ω, (globalCost f (timeNodeAvg θ T ω) - globalCost f θ_star) ∂μP ≤
      (avgSmoothness L / (2 * (N : ℝ) * (T : ℝ))) *
        ∑ t ∈ Finset.Icc (1 : ℕ) T, iterDivergence μP θ θ_star t := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconv := convexOn_of_strongConvexOn hμ hf_strong
  have hK := hconv.1; have hθK := erodedSet_subset K V β₀ hθ_star
  have hp_le : ∀ ω : Ω, globalCost f (timeNodeAvg θ T ω) - globalCost f θ_star ≤
      (avgSmoothness L / (2 * (N : ℝ) * (T : ℝ))) *
        ∑ t ∈ Finset.Icc (1 : ℕ) T, ∑ i : Fin N, ‖θ t ω i - θ_star‖ ^ 2 := fun ω ↦ by
    have hjensen : globalCost f (timeNodeAvg θ T ω) ≤
        ∑ t ∈ Finset.Icc (1 : ℕ) T, (T : ℝ)⁻¹ * globalCost f (nodeAvg θ t ω) := by
      rw [timeNodeAvg_eq_avg_nodeAvg, Finset.smul_sum]
      exact hconv.map_sum_le (fun _ _ ↦ by positivity)
        (by simp [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, hT_ne])
        (fun t ht ↦ nodeAvg_mem_convex hN hK (hθ_mem t ht ω))
    have hsub_eq : (∑ t ∈ Finset.Icc (1 : ℕ) T, (T : ℝ)⁻¹ * globalCost f (nodeAvg θ t ω)) -
        globalCost f θ_star = (T : ℝ)⁻¹ *
          ∑ t ∈ Finset.Icc (1 : ℕ) T, (globalCost f (nodeAvg θ t ω) - globalCost f θ_star) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show T + 1 - 1 = T by omega, nsmul_eq_mul]; field_simp [hT_ne]
    have hstep : ∀ t ∈ Finset.Icc (1 : ℕ) T, globalCost f (nodeAvg θ t ω) - globalCost f θ_star ≤
        (avgSmoothness L / (2 * (N : ℝ))) * ∑ i : Fin N, ‖θ t ω i - θ_star‖ ^ 2 := fun t ht ↦ by
      have hbar_K := nodeAvg_mem_convex hN hK (hθ_mem t ht ω)
      have h1 := globalCost_sub_le_half_avgSmoothness_sq hN hK hV hβ₀ hf_diff hf_smooth hθ_star
        hmin hbar_K
      rcases le_or_gt 0 (avgSmoothness L) with hL_nn | hL_neg
      · exact h1.trans ((mul_le_mul_of_nonneg_left (norm_nodeAvg_sub_sq_le hN θ t ω θ_star)
          (div_nonneg hL_nn zero_le_two)).trans_eq (by ring))
      · have hzero : ∀ z ∈ K, z = θ_star := fun z hz ↦ by
          by_contra hne
          have hpos : 0 < ‖z - θ_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
          have hdz := globalCost_sub_le_half_avgSmoothness_sq hN hK hV hβ₀ hf_diff hf_smooth
            hθ_star hmin hz
          have hneg : (avgSmoothness L / 2) * ‖z - θ_star‖ ^ 2 < 0 :=
            mul_neg_of_neg_of_pos (by linarith) hpos
          have hminz : globalCost f θ_star ≤ globalCost f z := isMinOn_iff.mp hmin z hz
          linarith [hminz, hdz, hneg]
        have hi_eq : ∀ i : Fin N, θ t ω i = θ_star := fun i ↦ hzero _ (hθ_mem t ht ω i)
        rw [hzero _ hbar_K, sub_self]
        simp [hi_eq]
    exact (by linarith : globalCost f (timeNodeAvg θ T ω) - globalCost f θ_star ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℕ) T, (globalCost f (nodeAvg θ t ω) - globalCost f θ_star))
      |>.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by positivity)).trans_eq
        (by rw [← Finset.mul_sum]; ring))
  have hcont : ContinuousOn (globalCost f) K := fun x hx ↦
    (differentiableAt_globalCost fun i ↦ hf_diff i x hx).continuousAt.continuousWithinAt
  have havg_meas : Measurable (timeNodeAvg θ T) := by
    rw [show timeNodeAvg θ T = fun ω ↦
        ((N : ℝ) * (T : ℝ))⁻¹ • ∑ t ∈ Finset.Icc (1 : ℕ) T, ∑ i : Fin N, θ t ω i from
      funext (timeNodeAvg_apply θ T)]
    exact (Finset.measurable_sum (Finset.Icc (1 : ℕ) T) fun t ht ↦
      Finset.measurable_sum Finset.univ fun i _ ↦ hθ_meas t ht i).const_smul
        (((N : ℝ) * (T : ℝ))⁻¹)
  have havg_mem : ∀ ω : Ω, timeNodeAvg θ T ω ∈ K := fun ω ↦
    timeNodeAvg_mem_convex hN hT hK fun t ht i ↦ hθ_mem t ht ω i
  let B : ℝ := (|avgSmoothness L| / 2) * (2 * R) ^ 2
  have hint_lhs : Integrable (fun ω ↦ globalCost f (timeNodeAvg θ T ω) - globalCost f θ_star) μP :=
    Integrable.of_bound (((continuousOn_iff_continuous_domRestrict.mp hcont).measurable.comp
      (havg_meas.subtype_mk (h := havg_mem))).sub measurable_const).aestronglyMeasurable B
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have hub := globalCost_sub_le_half_avgSmoothness_sq hN hK hV hβ₀ hf_diff hf_smooth hθ_star
          hmin (havg_mem ω)
        have hdist : ‖timeNodeAvg θ T ω - θ_star‖ ≤ 2 * R :=
          (norm_sub_le _ _).trans (by linarith [hK_bdd _ (havg_mem ω), hK_bdd _ hθK])
        exact ⟨by linarith [sub_nonneg.mpr (hmin (havg_mem ω)), (show 0 ≤ B by positivity)],
          hub.trans ((mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_abs_self _) zero_le_two) (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
                (by positivity)))⟩)
  have hint_t : ∀ t ∈ Finset.Icc (1 : ℕ) T,
      Integrable (fun ω ↦ ∑ i : Fin N, ‖θ t ω i - θ_star‖ ^ 2) μP := fun t ht ↦
    integrable_finsetSum Finset.univ fun i _ ↦ Integrable.of_bound
      ((((hθ_meas t ht i).sub measurable_const).norm).pow_const 2).aestronglyMeasurable
      ((2 * R) ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hK_bdd _ (hθ_mem t ht ω i), hK_bdd _ hθK])) 2)
  refine (integral_mono hint_lhs ((integrable_finsetSum _ hint_t).const_mul _) hp_le).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ hint_t]; rfl

/-! ### 3. One-Step Divergence Recurrence -/

private lemma isClosed_perturbationBox (M : ℕ) (V : ℝ) : IsClosed (perturbationBox M V) := by
  rw [show perturbationBox M V = ⋂ m : Fin M, (EuclideanSpace.proj m) ⁻¹' Icc (-V) V by ext v; simp]
  exact isClosed_iInter fun m ↦ isClosed_Icc.preimage (EuclideanSpace.proj m).continuous

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {S : Ω → ℝ} {B : ℝ} (hS_meas : Measurable S)
    (hS_nn : ∀ ω, 0 ≤ S ω) (hS_bdd : ∀ ω, S ω ≤ B) :
    ∫ ω, Real.sqrt (S ω) ∂μP ≤ Real.sqrt (∫ ω, S ω ∂μP) := by
  have hlp : MemLp (fun ω ↦ Real.sqrt (S ω)) 2 μP :=
    MemLp.of_bound hS_meas.sqrt.aestronglyMeasurable (Real.sqrt B) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hS_bdd ω))
  have hsq : (∫ ω, Real.sqrt (S ω) ∂μP) ^ 2 ≤ ∫ ω, S ω ∂μP := by
    have hv := NonsmoothOptimization.integral_norm_sub_mean_sq_eq hlp
    have hnn := integral_nonneg (μ := μP) fun ω ↦
      sq_nonneg ‖Real.sqrt (S ω) - ∫ ω', Real.sqrt (S ω') ∂μP‖
    simp_rw [Real.norm_eq_abs, sq_abs] at hnn
    simp_rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hS_nn _)] at hv
    linarith [hv, hnn]
  exact (Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt hsq)

section ProblemContext
variable {N τ M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μP : Measure Ω} {a V C R μ α₀ β₀ : ℝ} {A : ℕ → Matrix (Fin N) (Fin N) ℝ}
  {K : Set (EuclideanSpace ℝ (Fin M))} {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
  {μξ : Fin N → Measure Ξ} {L : Fin N → ℝ} {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)}
  {ξ : Fin N → ℕ → Ω → Ξ} {θ_star : EuclideanSpace ℝ (Fin M)} {α β : ℕ → ℝ}

private lemma one_le_V_of_cov [IsProbabilityMeasure μP] (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hν_box : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V)
    (hν_cov : ∀ (i : Fin N) (s : ℕ), 1 ≤ s →
      ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0) :
    1 ≤ V := by
  let i₀ : Fin N := ⟨0, by omega⟩; let m₀ : Fin M := ⟨0, by omega⟩
  obtain ⟨ω₀, hω₀⟩ := (hν_box i₀ 1 le_rfl).exists
  have hV_nn : 0 ≤ V := by have hm := (mem_perturbationBox_iff.mp hω₀) m₀; linarith [hm.1, hm.2]
  let μν := μP.map (ν i₀ 1)
  have : IsProbabilityMeasure μν :=
    (Measure.isProbabilityMeasure_map_iff (hν_meas i₀ 1).aemeasurable).mpr inferInstance
  have hsq_le : ∀ᵐ v ∂μν, v m₀ * v m₀ ≤ V ^ 2 :=
    ((ae_map_iff (hν_meas i₀ 1).aemeasurable (isClosed_perturbationBox M V).measurableSet).mpr
      (hν_box i₀ 1 le_rfl)).mono fun v hv ↦ by
      have hm := (mem_perturbationBox_iff.mp hv) m₀; nlinarith [hm.1, hm.2]
  have h1 := integral_mono_ae (Integrable.of_bound (((EuclideanSpace.proj m₀).continuous.mul
    (EuclideanSpace.proj m₀).continuous).aestronglyMeasurable) (V ^ 2) (hsq_le.mono fun v hv ↦ by
      rw [Pi.mul_apply, Real.norm_of_nonneg (mul_self_nonneg _)]; exact hv))
    (integrable_const (V ^ 2)) hsq_le
  have hc := hν_cov i₀ 1 le_rfl m₀ m₀
  simp only [↓reduceIte] at hc
  simp only [integral_const, probReal_univ, one_smul] at h1
  change ∫ v, v m₀ * v m₀ ∂μν ≤ V ^ 2 at h1
  rw [hc] at h1; nlinarith

private lemma derived_pos_bounds [IsProbabilityMeasure μP] (hN : 2 ≤ N) (hM : 1 ≤ M) (ha : 0 < a)
    (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_conv : Convex ℝ K)
    (hF_bdd : ∀ (i : Fin N), ∀ θ ∈ K, ∀ z : Ξ, |F i θ z| ≤ C)
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s))
    (hξ_law : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → μP.map (ξ i s) = μξ i)
    (hν_box : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V)
    (hν_cov : ∀ (i : Fin N) (s : ℕ), 1 ≤ s →
      ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0)
    (hμ : 0 < μ) (hβ₀ : 0 < β₀)
    (hf_strong : StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)))
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
        L i * ‖x - y‖)
    (hθ_star : θ_star ∈ erodedSet K V β₀)
    (hmin : IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star) :
    1 ≤ V ∧ 0 < C ∧ (∀ i : Fin N, 0 ≤ L i) ∧ μ ≤ avgSmoothness L ∧
      μ * V ^ 2 / 4 ≤ C / β₀ ^ 2 ∧ (∀ x ∈ K, ‖x - θ_star‖ ^ 2 ≤ 4 * C / μ) ∧
      10 < (2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
        ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2)) := by
  have hV1 : 1 ≤ V := one_le_V_of_cov (by omega) hM hν_meas hν_box hν_cov
  have hV_pos : 0 < V := by linarith
  let f := expectedLocalCost F μξ
  have hf_bdd : ∀ x ∈ K, |globalCost f x| ≤ C := fun x hx ↦ by
    have hfi : ∀ i : Fin N, |f i x| ≤ C := fun i ↦ by
      have hμξ_prob : IsProbabilityMeasure (μξ i) := (hξ_law i 1 le_rfl) ▸
        (Measure.isProbabilityMeasure_map_iff (hξ_meas i 1).aemeasurable).mpr inferInstance
      have hb := norm_integral_le_of_norm_le_const (f := fun z ↦ F i x z) (μ := μξ i)
        (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hF_bdd i x hx z)
      rw [Real.norm_eq_abs, probReal_univ, mul_one] at hb
      simpa [f, expectedLocalCost_apply] using hb
    rw [globalCost_apply, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hfi i)) (by positivity)).trans_eq
      (by
        simp [Finset.sum_const, nsmul_eq_mul,
          show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)])
  have hθK : θ_star ∈ K := erodedSet_subset K V β₀ hθ_star
  have hdist_sq : ∀ x ∈ K, ‖x - θ_star‖ ^ 2 ≤ 4 * C / μ := fun x hx ↦ by
    have hgi := inner_gradient_sub_nonneg_of_isMinOn hK_conv hθK hx hmin
      (differentiableAt_globalCost fun i ↦ hf_diff i θ_star hθK)
    have hsc := strongConvexOn_sub_ge_inner_add_sq hf_strong
      (fun z hz ↦ differentiableAt_globalCost fun i ↦ hf_diff i z hz) hθK hx
    rw [le_div_iff₀ hμ]; nlinarith [(abs_le.mp (hf_bdd x hx)).2, (abs_le.mp (hf_bdd θ_star hθK)).1]
  let m₀ : Fin M := ⟨0, by omega⟩; let e₀ : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single m₀ V
  have he₀ : e₀ ∈ perturbationBox M V := by
    rw [mem_perturbationBox_iff]; intro m; by_cases hm : m = m₀ <;>
      simp [e₀, hm, hV_pos.le, neg_nonpos.mpr hV_pos.le]
  have hy₀ : θ_star + β₀ • e₀ ∈ K := add_smul_mem_of_mem_erodedSet hθ_star he₀
  have hnorm_y₀ : ‖(θ_star + β₀ • e₀) - θ_star‖ = β₀ * V := by
    rw [add_sub_cancel_left, norm_smul, PiLp.norm_single, Real.norm_of_nonneg hβ₀.le,
      Real.norm_of_nonneg hV_pos.le]
  have hCβ : μ * V ^ 2 / 4 ≤ C / β₀ ^ 2 := by
    have hsq := (le_div_iff₀ hμ).mp (hnorm_y₀ ▸ hdist_sq (θ_star + β₀ • e₀) hy₀)
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hβ₀)]; nlinarith
  have hC_pos : 0 < C :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hβ₀)).mp (lt_of_lt_of_le (by positivity) hCβ)
  have hL_nn : ∀ i : Fin N, 0 ≤ L i := fun i ↦ nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hnorm_y₀ ▸ hf_smooth i _ hy₀ θ_star hθK)) (mul_pos hβ₀ hV_pos)
  have hμ_le_L : μ ≤ avgSmoothness L := by
    have hgi := inner_gradient_sub_nonneg_of_isMinOn hK_conv hθK hy₀ hmin
      (differentiableAt_globalCost fun i ↦ hf_diff i θ_star hθK)
    have hsc := strongConvexOn_sub_ge_inner_add_sq hf_strong
      (fun z hz ↦ differentiableAt_globalCost fun i ↦ hf_diff i z hz) hθK hy₀
    have hub := globalCost_sub_le_half_avgSmoothness_sq (by omega) hK_conv hV_pos hβ₀
      hf_diff hf_smooth hθ_star hmin hy₀
    rw [hnorm_y₀] at hsc hub; nlinarith [sq_pos_of_pos (mul_pos hβ₀ hV_pos)]
  have hτ := hA_conn.one_le
  have ha1 : a < 1 := (a_le_half_of_isPeriodicStronglyConnected hN hA_ds hA_diag
    hA_lb hA_conn).trans_lt (by norm_num)
  have haB_lt : a ^ ((N - 1) * τ) < 1 := pow_lt_one₀ ha.le ha1 (Nat.mul_pos (by omega) hτ).ne'
  have hρ2 : 2 < nedicRho N τ a := by
    rw [nedicRho_def, lt_div_iff₀ (sub_pos.mpr haB_lt)]; linarith [pow_pos ha ((N - 1) * τ)]
  have hη_pos := nedicEta_pos hN hτ ha ha1; have hη_lt := nedicEta_lt_one hN hτ ha ha1
  have hfrac : 5 / 2 < (10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [mul_lt_mul_of_pos_left hη_pos (sub_pos.mpr hη_lt)]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNρ : 4 < (N : ℝ) * nedicRho N τ a := by nlinarith
  have hprod : 10 < (N : ℝ) * nedicRho N τ a *
      ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2)) := by nlinarith
  have hKnet : 10 < (2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
      ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2)) :=
    lt_add_of_pos_of_lt (Real.rpow_pos_of_pos two_pos ((7 : ℝ) / 4)) hprod
  exact ⟨hV1, hC_pos, hL_nn, hμ_le_L, hCβ, hdist_sq, hKnet⟩

private lemma dzoscoBoxIter_traj_props [IsProbabilityMeasure μP] (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V β₀)
    (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R) (hF_meas : ∀ i : Fin N, Measurable (Function.uncurry (F i)))
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s)) (hβ₀ : 0 < β₀)
    (hθ_star : θ_star ∈ erodedSet K V β₀)
    (hβ : ∀ s, 1 ≤ s → β s = β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4)) :
    let θ := dzoscoBoxIter K V A F α β ν ξ
    let d := iterDivergence μP θ θ_star
    (β 1 = β₀ ∧ ∀ s, 1 ≤ s → 0 < β s ∧ β s ≤ β₀) ∧
    (∀ s, 1 ≤ s → ∀ (ω : Ω) (i : Fin N), θ s ω i ∈ erodedSet K V (β s) ∧ θ s ω i ∈ K) ∧
    (∀ s (i : Fin N), Measurable (fun ω ↦ θ s ω i)) ∧
    (∀ s, Integrable (fun ω ↦ ∑ i : Fin N, ‖θ s ω i - θ_star‖ ^ 2) μP) ∧
    (∀ s, 1 ≤ s → d s ≤ 4 * (N : ℝ) * R ^ 2) ∧
    (∀ B : ℝ, (∀ x ∈ K, ‖x - θ_star‖ ^ 2 ≤ B) → ∀ s, 1 ≤ s → d s ≤ (N : ℝ) * B) := by
  intro θ d
  have hβ1 : β 1 = β₀ := by rw [hβ 1 le_rfl]; simp
  have hβ_bounds : ∀ s, 1 ≤ s → 0 < β s ∧ β s ≤ β₀ := fun s hs ↦ by
    rw [hβ s hs]; exact ⟨mul_pos hβ₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) _),
      mul_le_of_le_one_right hβ₀.le (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast hs) (by norm_num))⟩
  have hβ_anti : ∀ s, 1 ≤ s → 0 ≤ β (s + 1) ∧ β (s + 1) ≤ β s := fun s hs ↦
    ⟨(hβ_bounds (s + 1) (by omega)).1.le, by
      rw [hβ (s + 1) (by omega), hβ s hs]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hs)
        (by exact_mod_cast Nat.le_succ s) (by norm_num)) hβ₀.le⟩
  have hθ_er : ∀ s, 1 ≤ s → ∀ (ω : Ω) (i : Fin N), θ s ω i ∈ erodedSet K V (β s) :=
    fun s hs ω i ↦ (dzoscoBoxIter_mem_and_query_mem hK_closed hK_conv (hβ1 ▸ h0) hβ_anti
      A F α ν ξ hs ω i).1
  have hθ_K : ∀ s, 1 ≤ s → ∀ (ω : Ω) (i : Fin N), θ s ω i ∈ K :=
    fun s hs ω i ↦ erodedSet_subset K V (β s) (hθ_er s hs ω i)
  have hθK : θ_star ∈ K := erodedSet_subset K V β₀ hθ_star
  have hθ_m : ∀ s (i : Fin N), Measurable (fun ω ↦ θ s ω i) := fun s i ↦ by
    dsimp only [θ]; rw [dzoscoBoxIter_def]
    exact measurable_dzoscoIter _ A hF_meas α β (fun j r _ _ ↦ hν_meas j r)
      (fun j r _ _ ↦ hξ_meas j r) i
  have hint : ∀ s, Integrable (fun ω ↦ ∑ i : Fin N, ‖θ s ω i - θ_star‖ ^ 2) μP := fun s ↦
    integrable_finsetSum Finset.univ fun i _ ↦ Integrable.of_bound
      ((((hθ_m s i).sub measurable_const).norm).pow_const 2).aestronglyMeasurable ((2 * R) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hs_bdd : ‖θ s ω i - θ_star‖ ≤ 2 * R := by
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · dsimp only [θ]; rw [dzoscoBoxIter_def, dzoscoIter_zero, zero_sub, norm_neg]
            linarith [norm_nonneg θ_star, hK_bdd θ_star hθK]
          · exact (norm_sub_le _ _).trans (by linarith [hK_bdd _ (hθ_K s hs_pos ω i), hK_bdd _ hθK])
        exact pow_le_pow_left₀ (norm_nonneg _) hs_bdd 2)
  have hd_gen : ∀ B : ℝ, (∀ x ∈ K, ‖x - θ_star‖ ^ 2 ≤ B) → ∀ s, 1 ≤ s → d s ≤ (N : ℝ) * B :=
    fun B hB s hs ↦ by
      dsimp only [d]; rw [iterDivergence_apply]
      refine (integral_mono (hint s) (integrable_const ((N : ℝ) * B)) fun ω ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      exact (Finset.sum_le_sum (g := fun _ ↦ B) fun i _ ↦ hB _ (hθ_K s hs ω i)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
  have hd_4NR : ∀ s, 1 ≤ s → d s ≤ 4 * (N : ℝ) * R ^ 2 := fun s hs ↦
    (hd_gen ((2 * R) ^ 2) (fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (by linarith [hK_bdd x hx, hK_bdd θ_star hθK])) 2) s hs).trans_eq
      (by ring)
  exact ⟨⟨hβ1, hβ_bounds⟩, fun s hs ω i ↦ ⟨hθ_er s hs ω i, hθ_K s hs ω i⟩, hθ_m, hint, hd_4NR,
    hd_gen⟩

private lemma one_step_pointwise_le {f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ}
    (hN : 2 ≤ N) (hK_conv : Convex ℝ K) (_hμ : 0 < μ) (hL_nn : ∀ i, 0 ≤ L i)
    (hf_strong : StrongConvexOn K μ (globalCost f))
    (hf_diff : ∀ i, ∀ z ∈ K, DifferentiableAt ℝ (f i) z)
    (hf_smooth : ∀ i, ∀ x ∈ K, ∀ y ∈ K, ‖gradient (f i) x - gradient (f i) y‖ ≤ L i * ‖x - y‖)
    (hθK : θ_star ∈ K) (hmin : IsMinOn (globalCost f) K θ_star)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {K_next : Set (EuclideanSpace ℝ (Fin M))} (hθ_next : θ_star ∈ K_next)
    {α_t β_t δ_t : ℝ} (hα_pos : 0 < α_t) (hβ_pos : 0 < β_t) (hcoef : 0 ≤ 1 - 2 * μ * α_t)
    (_hV_nn : 0 ≤ V) {θ_cur g_hat ce : Fin N → EuclideanSpace ℝ (Fin M)} (hcur_K : ∀ i, θ_cur i ∈ K)
    (hdis : ∀ i, ‖θ_cur i - (N : ℝ)⁻¹ • ∑ j, θ_cur j‖ ≤ δ_t)
    (hg_bdd : ∀ i, ‖g_hat i‖ ≤ (C / β_t) * (Real.sqrt M * V))
    (hbias : ∀ i, ‖ce i - gradient (f i) (θ_cur i)‖ ≤
      (1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * L i * β_t) :
    let θbar := (N : ℝ)⁻¹ • ∑ j : Fin N, θ_cur j
    ∑ i : Fin N, ‖Optimization.metricProj K_next (∑ j, W i j • θ_cur j - α_t • g_hat i) -
        θ_star‖ ^ 2 ≤
      (1 - 2 * μ * α_t) * (∑ i : Fin N, ‖θ_cur i - θ_star‖ ^ 2) +
        Real.sqrt N * avgSmoothness L * α_t *
          ((M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β_t + 2 * δ_t) *
          Real.sqrt (∑ i : Fin N, ‖θ_cur i - θ_star‖ ^ 2) +
        (2 * (N : ℝ) * δ_t ^ 2 + 2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (α_t ^ 2 / β_t ^ 2)) -
        2 * α_t * ∑ i : Fin N, ⟪θbar - θ_star, g_hat i - ce i⟫ := by
  intro θbar
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hθbar_K : θbar ∈ K := by
    dsimp only [θbar]; rw [Finset.smul_sum]
    exact hK_conv.sum_mem (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hN_ne]) fun i _ ↦ hcur_K i
  let avg : Fin N → EuclideanSpace ℝ (Fin M) := fun i ↦ ∑ j : Fin N, W i j • θ_cur j
  have hproj : ∀ i : Fin N,
      ‖Optimization.metricProj K_next (avg i - α_t • g_hat i) - θ_star‖ ^ 2 ≤
        ‖(θbar - θ_star) + (avg i - θbar - α_t • g_hat i)‖ ^ 2 := fun i ↦ by
    have hlip := (Optimization.lipschitzWith_one_metricProj K_next).dist_le_mul
      (avg i - α_t • g_hat i) θ_star
    rw [Optimization.metricProj_eq_self hθ_next, NNReal.coe_one, one_mul, dist_eq_norm,
      dist_eq_norm, show avg i - α_t • g_hat i - θ_star =
        (θbar - θ_star) + (avg i - θbar - α_t • g_hat i) by abel] at hlip
    exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hexp : ∑ i : Fin N, ‖(θbar - θ_star) + (avg i - θbar - α_t • g_hat i)‖ ^ 2 =
      (N : ℝ) * ‖θbar - θ_star‖ ^ 2 + ∑ i : Fin N, ‖avg i - θbar - α_t • g_hat i‖ ^ 2 -
        2 * α_t * ∑ i : Fin N, ⟪θbar - θ_star, g_hat i⟫ := by
    have h1 : ∀ i : Fin N, ‖(θbar - θ_star) + (avg i - θbar - α_t • g_hat i)‖ ^ 2 =
        ‖θbar - θ_star‖ ^ 2 + ‖avg i - θbar - α_t • g_hat i‖ ^ 2 -
          2 * α_t * ⟪θbar - θ_star, g_hat i⟫ + 2 * ⟪θbar - θ_star, avg i - θbar⟫ := fun i ↦ by
      rw [norm_add_sq_real, inner_sub_right, real_inner_smul_right]; ring
    have hcons : ∑ i : Fin N, ⟪θbar - θ_star, avg i - θbar⟫ = 0 := by
      rw [← inner_sum, Finset.sum_sub_distrib, show ∑ i : Fin N, avg i = ∑ j, θ_cur j by
        dsimp only [avg]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul],
        show ∑ _i : Fin N, θbar = ∑ j, θ_cur j by
          dsimp only [θbar]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_ne, one_smul],
        sub_self, inner_zero_right]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcons, mul_zero]
    ring
  have hsq_step : ∑ i : Fin N, ‖avg i - θbar - α_t • g_hat i‖ ^ 2 ≤
      2 * (N : ℝ) * δ_t ^ 2 + 2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (α_t ^ 2 / β_t ^ 2) := by
    have hpt : ∀ i : Fin N, ‖avg i - θbar - α_t • g_hat i‖ ^ 2 ≤
        2 * δ_t ^ 2 + 2 * (M : ℝ) * V ^ 2 * C ^ 2 * (α_t ^ 2 / β_t ^ 2) := fun i ↦ by
      have havg_le : ‖avg i - θbar‖ ≤ δ_t := by
        rw [show avg i - θbar = ∑ j : Fin N, W i j • (θ_cur j - θbar) by
          dsimp only [avg]; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
            sum_row_of_mem_doublyStochastic hW i, one_smul]]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hW i, one_mul]))
        rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hW)]
        exact mul_le_mul_of_nonneg_left (hdis j) (nonneg_of_mem_doublyStochastic hW)
      have hg_sq : ‖α_t • g_hat i‖ ^ 2 ≤ (M : ℝ) * V ^ 2 * C ^ 2 * (α_t ^ 2 / β_t ^ 2) := by
        have h3 : ‖α_t • g_hat i‖ ≤ α_t * ((C / β_t) * (Real.sqrt M * V)) := by
          rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
          exact mul_le_mul_of_nonneg_left (hg_bdd i) hα_pos.le
        exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (by
          rw [show (α_t * (C / β_t * (Real.sqrt M * V))) ^ 2 =
            Real.sqrt M ^ 2 * V ^ 2 * C ^ 2 * (α_t ^ 2 / β_t ^ 2) by ring,
            Real.sq_sqrt (Nat.cast_nonneg M)])
      have hsum_step : ‖avg i - θbar - α_t • g_hat i‖ ^ 2 ≤
          2 * ‖avg i - θbar‖ ^ 2 + 2 * ‖α_t • g_hat i‖ ^ 2 := by
        have hsub_sq := norm_sub_sq_real (avg i - θbar) (α_t • g_hat i)
        have hadd_sq := norm_add_sq_real (avg i - θbar) (α_t • g_hat i)
        linarith [sq_nonneg ‖avg i - θbar + α_t • g_hat i‖]
      have havg_sq : ‖avg i - θbar‖ ^ 2 ≤ δ_t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) havg_le 2
      linarith [hsum_step, havg_sq, hg_sq]
    exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hinner_lb : (N : ℝ) * μ * ‖θbar - θ_star‖ ^ 2 -
      (N : ℝ) * avgSmoothness L * ((1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β_t + δ_t) *
        ‖θbar - θ_star‖ + ∑ i : Fin N, ⟪θbar - θ_star, g_hat i - ce i⟫ ≤
      ∑ i : Fin N, ⟪θbar - θ_star, g_hat i⟫ := by
    have hsum_d := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ by
      have hvec : g_hat i = gradient (f i) θbar + (gradient (f i) (θ_cur i) - gradient (f i) θbar) +
          (ce i - gradient (f i) (θ_cur i)) + (g_hat i - ce i) := by abel
      have hid : ⟪θbar - θ_star, g_hat i⟫ = ⟪θbar - θ_star, gradient (f i) θbar⟫ +
          ⟪θbar - θ_star, gradient (f i) (θ_cur i) - gradient (f i) θbar⟫ +
          ⟪θbar - θ_star, ce i - gradient (f i) (θ_cur i)⟫ +
          ⟪θbar - θ_star, g_hat i - ce i⟫ := by
        conv_lhs => rw [hvec]
        rw [inner_add_right, inner_add_right, inner_add_right]
      have h1_cs := neg_le_of_abs_le (abs_real_inner_le_norm (θbar - θ_star)
        (gradient (f i) (θ_cur i) - gradient (f i) θbar))
      have h2_cs := neg_le_of_abs_le (abs_real_inner_le_norm (θbar - θ_star)
        (ce i - gradient (f i) (θ_cur i)))
      have hsm_le : ‖gradient (f i) (θ_cur i) - gradient (f i) θbar‖ ≤ L i * δ_t :=
        (hf_smooth i _ (hcur_K i) _ hθbar_K).trans (mul_le_mul_of_nonneg_left (hdis i) (hL_nn i))
      have hbd1 : -(‖θbar - θ_star‖ * (L i * δ_t)) ≤
          ⟪θbar - θ_star, gradient (f i) (θ_cur i) - gradient (f i) θbar⟫ :=
        (neg_le_neg (mul_le_mul_of_nonneg_left hsm_le (norm_nonneg _))).trans h1_cs
      have hbd2 : -(‖θbar - θ_star‖ * ((1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * L i * β_t)) ≤
          ⟪θbar - θ_star, ce i - gradient (f i) (θ_cur i)⟫ :=
        (neg_le_neg (mul_le_mul_of_nonneg_left (hbias i) (norm_nonneg _))).trans h2_cs
      have hrhs : ⟪θbar - θ_star, gradient (f i) θbar⟫ -
          ‖θbar - θ_star‖ * (L i * δ_t + (1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * L i * β_t) +
          ⟪θbar - θ_star, g_hat i - ce i⟫ ≤ ⟪θbar - θ_star, g_hat i⟫ := by
        linarith [hid, hbd1, hbd2]
      exact hrhs
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_d
    rw [← inner_sum, show ∑ i : Fin N, gradient (f i) θbar =
        (N : ℝ) • gradient (globalCost f) θbar by
      rw [gradient_globalCost (fun i ↦ hf_diff i θbar hθbar_K), smul_smul,
        mul_inv_cancel₀ hN_ne, one_smul], real_inner_smul_right,
      show ∑ i : Fin N, (L i * δ_t + (1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * L i * β_t) =
        (N : ℝ) * avgSmoothness L * ((1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β_t + δ_t) by
        rw [avgSmoothness_def, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring] at hsum_d
    have hm1 := strongConvexOn_gradient_monotone hf_strong
      (fun z hz ↦ differentiableAt_globalCost fun i ↦ hf_diff i z hz) hθbar_K hθK
    have hm2 := inner_gradient_sub_nonneg_of_isMinOn hK_conv hθK hθbar_K hmin
      (differentiableAt_globalCost fun i ↦ hf_diff i θ_star hθK)
    rw [real_inner_comm] at hm2; rw [inner_sub_right] at hm1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hm_N : (N : ℝ) * μ * ‖θbar - θ_star‖ ^ 2 ≤
        (N : ℝ) * ⟪θbar - θ_star, gradient (globalCost f) θbar⟫ :=
      (mul_assoc (N : ℝ) μ _).symm ▸ mul_le_mul_of_nonneg_left (by linarith [hm1, hm2]) hN_pos.le
    rw [← inner_sum] at hsum_d ⊢
    have hcomm : ‖θbar - θ_star‖ *
          ((N : ℝ) * avgSmoothness L * ((1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β_t + δ_t)) =
        (N : ℝ) * avgSmoothness L * ((1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β_t + δ_t) *
          ‖θbar - θ_star‖ := by ring
    linarith [hsum_d, hm_N, hcomm]
  have hbar_sq : (N : ℝ) * ‖θbar - θ_star‖ ^ 2 ≤ ∑ i : Fin N, ‖θ_cur i - θ_star‖ ^ 2 :=
    (le_inv_mul_iff₀ (Nat.cast_pos.mpr (by omega))).mp
      (by simpa [θbar, nodeAvg_apply] using
        norm_nodeAvg_sub_sq_le (by omega) (fun _ _ ↦ θ_cur) 0 () θ_star)
  have hbar_norm : Real.sqrt N * ‖θbar - θ_star‖ ≤
      Real.sqrt (∑ i : Fin N, ‖θ_cur i - θ_star‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (θbar - θ_star)), ← Real.sqrt_mul (Nat.cast_nonneg N)]
    exact Real.sqrt_le_sqrt hbar_sq
  have hL_avg_nn : 0 ≤ avgSmoothness L := by
    rw [avgSmoothness_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hL_nn i)
  have hδ_nn : 0 ≤ δ_t := (norm_nonneg _).trans (hdis ⟨0, by omega⟩)
  have hlin : 2 * α_t * ((N : ℝ) * avgSmoothness L *
      ((1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β_t + δ_t) * ‖θbar - θ_star‖) ≤
      Real.sqrt N * avgSmoothness L * α_t * ((M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β_t + 2 * δ_t) *
        Real.sqrt (∑ i : Fin N, ‖θ_cur i - θ_star‖ ^ 2) := by
    have hN_eq : (N : ℝ) = Real.sqrt N * Real.sqrt N :=
      (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
    have hprod_eq : 2 * α_t * ((N : ℝ) * avgSmoothness L *
          ((1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β_t + δ_t) * ‖θbar - θ_star‖) =
        (Real.sqrt N * avgSmoothness L * α_t *
          ((M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β_t + 2 * δ_t)) * (Real.sqrt N * ‖θbar - θ_star‖) := by
      conv_lhs => rw [hN_eq]
      ring
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left hbar_norm (by positivity)
  have hsum_p := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hproj i).trans_eq hexp
  nlinarith [mul_le_mul_of_nonneg_left hbar_sq hcoef]

/-- One-step recurrence for the expected squared divergence `d_{t+1}` of `dzoscoBoxIter` for all
`t ≥ 1` (`arxiv_siam.tex`, lines 524–535, 920–1027). -/
theorem iterDivergence_succ_le_strong [IsProbabilityMeasure μP] (hN : 2 ≤ N) (ha : 0 < a)
    (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V β₀)
    (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R) (hF_meas : ∀ i : Fin N, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (i : Fin N), ∀ θ ∈ K, ∀ z : Ξ, |F i θ z| ≤ C)
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s))
    (hind_step : iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP)
    (hind_νξ : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → IndepFun (ν i s) (ξ i s) μP)
    (hξ_law : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → μP.map (ξ i s) = μξ i)
    (hν_box : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V)
    (hν_mean : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∫ v, v ∂(μP.map (ν i s)) = 0)
    (hν_cov : ∀ (i : Fin N) (s : ℕ), 1 ≤ s →
      ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0)
    (hμ : 0 < μ) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hf_strong : StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)))
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
        L i * ‖x - y‖)
    (hθ_star : θ_star ∈ erodedSet K V β₀)
    (hmin : IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star)
    (hα : ∀ s, 1 ≤ s → α s = α₀ * (s : ℝ) ^ (-1 : ℝ))
    (hβ : ∀ s, 1 ≤ s → β s = β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4)) {t : ℕ} (ht : 1 ≤ t) :
    let θ := dzoscoBoxIter K V A F α β ν ξ
    let d := iterDivergence μP θ θ_star
    d (t + 1) ≤ (1 - 2 * μ * α t) * d t +
      (strongLambda1 N M V (avgSmoothness L) +
        strongLambda2 N τ M a V C (avgSmoothness L) * (α t / β t ^ 2)) *
        α t * β t * Real.sqrt (d t) +
      strongLambda3 N τ M a V C * (α t ^ 2 / β t ^ 2) := by
  intro θ d
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hd0 : ∀ s : ℕ, d s = 0 := fun s ↦ by
      dsimp only [d]; rw [iterDivergence_apply]; simp [Subsingleton.elim (θ s _ _) θ_star]
    rw [hd0 t, hd0 (t + 1), strongLambda1_def, strongLambda2_def, strongLambda3_def]; simp
  obtain ⟨hV1, hC_pos, hL_nn, hμ_le_L, hCβ, hdist_sq, hKnet⟩ := derived_pos_bounds hN hM ha hA_ds
    hA_diag hA_lb hA_conn hK_conv hF_bdd hν_meas hξ_meas hξ_law hν_box hν_cov hμ hβ₀ hf_strong
    hf_diff hf_smooth hθ_star hmin
  obtain ⟨⟨hβ1, hβ_bds⟩, hθ_erK, hθ_m, hint_S, _, hd_gen⟩ := dzoscoBoxIter_traj_props (μP := μP)
    (α := α) (A := A) (F := F) (ν := ν) (ξ := ξ) hK_closed hK_conv h0 hK_bdd hF_meas hν_meas
    hξ_meas hβ₀ hθ_star hβ
  have hV_pos : 0 < V := by linarith
  have hL_avg_pos : 0 < avgSmoothness L := hμ.trans_le hμ_le_L
  have hβ_pos : 0 < β t := (hβ_bds t ht).1
  have hα_pos : 0 < α t := by
    rw [hα t ht]; exact mul_pos hα₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _)
  have hθK : θ_star ∈ K := erodedSet_subset K V β₀ hθ_star
  have hR_nn : 0 ≤ R := (norm_nonneg θ_star).trans (hK_bdd θ_star hθK)
  by_cases hcoef : 0 ≤ 1 - 2 * μ * α t
  · have hm_le : iterHistorySigma ν ξ t ≤ mΩ :=
      iterHistorySigma_le (fun j s _ _ ↦ hν_meas j s) (fun j s _ _ ↦ hξ_meas j s)
    let g_hat : Fin N → Ω → EuclideanSpace ℝ (Fin M) := fun i ω ↦
      singlePointGradEst (F i) (β t) (θ t ω i) (ν i t ω) (ξ i t ω)
    let ce : Fin N → Ω → EuclideanSpace ℝ (Fin M) := fun i ↦ μP[g_hat i | iterHistorySigma ν ξ t]
    let e : Fin N → Ω → EuclideanSpace ℝ (Fin M) := fun i ω ↦ g_hat i ω - ce i ω
    let θbar : Ω → EuclideanSpace ℝ (Fin M) := nodeAvg θ t
    have hθ_star_t1 : θ_star ∈ erodedSet K V (β (t + 1)) := erodedSet_antitone_beta
      (hβ_bds (t + 1) (by omega)).1.le (hβ_bds (t + 1) (by omega)).2 hθ_star
    have hν_ae_all : ∀ᵐ ω ∂μP, ∀ j : Fin N, ∀ s ∈ Finset.Icc 1 t,
        ν j s ω ∈ perturbationBox M V := by
      rw [ae_all_iff]; intro j
      exact (ae_ball_iff (Finset.Icc 1 t).countable_toSet).mpr fun s hs ↦
        hν_box j s (Finset.mem_Icc.mp hs).1
    have hX_m : ∀ i : Fin N, Measurable[iterHistorySigma ν ξ t] (fun ω ↦ θ t ω i) := fun i ↦ by
      dsimp only [θ]; rw [dzoscoBoxIter_def]
      exact measurable_dzoscoIter_iterHistorySigma _ A hF_meas α β ν ξ t i
    have hind_m : ∀ i : Fin N, Indep (MeasurableSpace.comap (fun ω ↦ (ν i t ω, ξ i t ω))
        inferInstance) (iterHistorySigma ν ξ t) μP := fun i ↦
      indep_step_iterHistorySigma_of_iIndepFun hind_step
        (fun j s ↦ ⟨hν_meas j s, hξ_meas j s⟩) i t
    have hν_bdd_i : ∀ i : Fin N, ∀ᵐ ω ∂μP, ‖ν i t ω‖ ≤ Real.sqrt M * V := fun i ↦
      (hν_box i t ht).mono fun _ hω ↦ norm_le_sqrt_mul_of_mem_perturbationBox hV_pos.le hω
    have hF_ae_i : ∀ i : Fin N, ∀ᵐ ω ∂μP, |F i (θ t ω i + β t • ν i t ω) (ξ i t ω)| ≤ C :=
      fun i ↦ (hν_box i t ht).mono fun ω hω ↦
        hF_bdd i _ (add_smul_mem_of_mem_erodedSet (hθ_erK t ht ω i).1 hω) _
    have hbias_ae : ∀ᵐ ω ∂μP, ∀ i : Fin N,
        ‖ce i ω - gradient (expectedLocalCost F μξ i) (θ t ω i)‖ ≤
          (1 / 2) * (M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * L i * β t := by
      rw [ae_all_iff]; intro i
      have hν_map_box : ∀ᵐ v ∂(μP.map (ν i t)), v ∈ perturbationBox M V :=
        (ae_map_iff (hν_meas i t).aemeasurable
          (isClosed_perturbationBox M V).measurableSet).mpr (hν_box i t ht)
      exact (condExp_singlePointGradEst_sub_gradient_norm_le hm_le (hF_meas i) (hL_nn i) hβ_pos
        (hX_m i) (hν_meas i t) (hξ_meas i t) (hind_m i) (hind_νξ i t ht) (hν_mean i t ht)
        (hν_cov i t ht) (hν_bdd_i i) (hF_ae_i i) hK_conv
        (fun z _ ↦ by rw [hξ_law i t ht, expectedLocalCost_apply]) (hf_diff i) (hf_smooth i)
        (Eventually.of_forall fun ω ↦ ⟨(hθ_erK t ht ω i).2, hν_map_box.mono fun v hv ↦
          add_smul_mem_of_mem_erodedSet (hθ_erK t ht ω i).1 hv⟩)).mono fun _ hω ↦ hω.2.2
    let δ_t := disagreementBoundVanishing N τ M a (3 / 4) V C α β t
    have h1η_ne : 1 - nedicEta N τ a ≠ 0 := (sub_pos.mpr (nedicEta_lt_one hN hA_conn.one_le ha
      ((a_le_half_of_isPeriodicStronglyConnected hN hA_ds hA_diag hA_lb hA_conn).trans_lt
        (by norm_num)))).ne'
    have hnet_id : (7 / 4 : ℝ) / (1 - nedicEta N τ a) + (3 / 4) / (1 - nedicEta N τ a) ^ 2 =
        (10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2) := by
      field_simp [h1η_ne]; ring
    let C_lin := (strongLambda1 N M V (avgSmoothness L) +
      strongLambda2 N τ M a V C (avgSmoothness L) * (α t / β t ^ 2)) * α t * β t
    let C_const := strongLambda3 N τ M a V C * (α t ^ 2 / β t ^ 2)
    have hClin_eq : Real.sqrt N * avgSmoothness L * α t *
        ((M : ℝ) ^ ((3 : ℝ) / 2) * V ^ 2 * β t + 2 * δ_t) = C_lin := by
      have hM3 : Real.sqrt ((N : ℝ) * (M : ℝ) ^ 3) = Real.sqrt N * (M : ℝ) ^ ((3 : ℝ) / 2) := by
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        rw [Real.sqrt_mul (Nat.cast_nonneg N)]
        congr 1
        calc Real.sqrt ((M : ℝ) ^ (3 : ℕ))
            = ((M : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
          _ = ((M : ℝ) ^ ((3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_natCast]
          _ = (M : ℝ) ^ (((3 : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by rw [Real.rpow_mul hM_nn]
          _ = (M : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
      dsimp only [C_lin, δ_t]; rw [strongLambda1_def, hM3, disagreementBoundVanishing_apply,
        strongLambda2_def, Real.sqrt_mul (Nat.cast_nonneg N), show (1 : ℝ) + 3 / 4 = 7 / 4 by
          norm_num, hnet_id]
      field_simp [hβ_pos.ne']
    have hCconst_eq : 2 * (N : ℝ) * δ_t ^ 2 +
        2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (α t ^ 2 / β t ^ 2) = C_const := by
      dsimp only [C_const, δ_t]; rw [disagreementBoundVanishing_apply, strongLambda3_def,
        show (1 : ℝ) + 3 / 4 = 7 / 4 by norm_num, hnet_id]
      calc 2 * (N : ℝ) * (((2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
            ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) *
            Real.sqrt M * V * C * (α t / β t)) ^ 2 +
            2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (α t ^ 2 / β t ^ 2)
          = 2 * (N : ℝ) * (Real.sqrt M ^ 2) * V ^ 2 * C ^ 2 *
              ((2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
                ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) ^ 2 *
              (α t ^ 2 / β t ^ 2) +
            2 * (N : ℝ) * (M : ℝ) * V ^ 2 * C ^ 2 * (α t ^ 2 / β t ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg M)]; ring
    let S : Ω → ℝ := fun ω ↦ ∑ i : Fin N, ‖θ t ω i - θ_star‖ ^ 2
    have hβ' : ∀ s, 1 ≤ s → β s = β₀ * (s : ℝ) ^ (-((1 : ℝ) / 4)) := fun s hs ↦ by
      rw [hβ s hs]; norm_num
    have hp_ae : ∀ᵐ ω ∂μP, ∑ i : Fin N, ‖θ (t + 1) ω i - θ_star‖ ^ 2 ≤
        (1 - 2 * μ * α t) * S ω + C_lin * Real.sqrt (S ω) + C_const -
          2 * α t * ∑ i : Fin N, ⟪θbar ω - θ_star, e i ω⟫ := by
      filter_upwards [hν_ae_all, hbias_ae] with ω hνω hbiasω
      have hdis : ∀ i : Fin N, ‖θ t ω i - (N : ℝ)⁻¹ • ∑ j, θ t ω j‖ ≤ δ_t := fun i ↦ by
        rw [← nodeAvg_apply]
        exact norm_dzoscoBoxIter_sub_nodeAvg_le_vanishing (c₁ := 1) (c₂ := (1 : ℝ) / 4) hN ha
          hA_ds hA_diag hA_lb hA_conn hK_closed hK_conv hV_pos.le hC_pos.le (hβ1 ▸ h0) hF_bdd
          hα₀.le hβ₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα hβ' ht
          (fun j s hs ↦ hνω j s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
            (Finset.mem_Icc.mp hs).2.trans (Nat.sub_le t 1)⟩)) i
      have hg_bdd_ω : ∀ i : Fin N, ‖g_hat i ω‖ ≤ (C / β t) * (Real.sqrt M * V) := fun i ↦ by
        have hν_it := hνω i t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)
        exact (norm_singlePointGradEst_le hβ_pos
          (hF_bdd i _ (add_smul_mem_of_mem_erodedSet (hθ_erK t ht ω i).1 hν_it) _)).trans
          (mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_of_mem_perturbationBox hV_pos.le hν_it)
            (div_nonneg hC_pos.le hβ_pos.le))
      have hp := one_step_pointwise_le hN hK_conv hμ hL_nn hf_strong hf_diff hf_smooth hθK hmin
        (hA_ds t) hθ_star_t1 hα_pos hβ_pos hcoef hV_pos.le (fun i ↦ (hθ_erK t ht ω i).2) hdis
        hg_bdd_ω hbiasω
      have hstep_eq : ∀ i : Fin N, θ (t + 1) ω i = Optimization.metricProj
          (erodedSet K V (β (t + 1))) (∑ j, A t i j • θ t ω j - α t • g_hat i ω) := fun i ↦ by
        dsimp only [θ, g_hat]; rw [dzoscoBoxIter_def,
          dzoscoIter_succ_of_one_le _ A F α β ν ξ ht ω i, ← dzoscoBoxIter_def]
      have hstep_congr : ∑ i : Fin N, ‖Optimization.metricProj (erodedSet K V (β (t + 1)))
          (∑ j, A t i j • θ t ω j - α t • g_hat i ω) - θ_star‖ ^ 2 =
          ∑ i : Fin N, ‖θ (t + 1) ω i - θ_star‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hstep_eq i]
      dsimp only [θ] at hstep_congr hp
      change ∑ i : Fin N, ‖Optimization.metricProj (erodedSet K V (β (t + 1)))
          (∑ j, A t i j • dzoscoBoxIter K V A F α β ν ξ t ω j - α t • g_hat i ω) -
          θ_star‖ ^ 2 ≤ _ at hp
      rw [hstep_congr] at hp
      rw [hClin_eq, hCconst_eq, ← nodeAvg_apply] at hp
      exact hp
    have hY_sm : StronglyMeasurable[iterHistorySigma ν ξ t] (fun ω ↦ θbar ω - θ_star) := by
      let _ : MeasurableSpace Ω := iterHistorySigma ν ξ t
      have hsm : StronglyMeasurable[iterHistorySigma ν ξ t] θbar := by
        dsimp only [θbar, θ]; rw [dzoscoBoxIter_def]
        exact stronglyMeasurable_nodeAvg_iterHistorySigma _ A hF_meas α β ν ξ t
      exact hsm.sub stronglyMeasurable_const
    have hY_bdd : ∀ᵐ ω ∂μP, ‖θbar ω - θ_star‖ ≤ 2 * R := Eventually.of_forall fun ω ↦
      (norm_sub_le _ _).trans (by
        linarith [hK_bdd _ (nodeAvg_mem_convex (by omega) hK_conv fun i ↦ (hθ_erK t ht ω i).2),
          hK_bdd _ hθK])
    have horth : ∀ i : Fin N, ∫ ω, ⟪θbar ω - θ_star, e i ω⟫ ∂μP = 0 := fun i ↦
      (integral_inner_sub_condExp_comap_singlePointGradEst_eq_zero hm_le (hF_meas i) hβ_pos
        (hX_m i) (hν_meas i t) (hξ_meas i t) (hind_m i) (hind_νξ i t ht)
        (hν_bdd_i i) (hF_ae_i i) hY_sm hY_bdd).2.1
    have hint_e : ∀ i : Fin N, Integrable (fun ω ↦ ⟪θbar ω - θ_star, e i ω⟫) μP := fun i ↦ by
      have hg_m : Measurable (g_hat i) := by
        dsimp only [g_hat]; simp_rw [singlePointGradEst_def]
        exact (((hF_meas i).comp (((hθ_m t i).add
          ((hν_meas i t).const_smul (β t))).prodMk (hξ_meas i t))).div_const (β t)).smul
          (hν_meas i t)
      let Bg := (C / β t) * (Real.sqrt M * V)
      have hg_bdd : ∀ᵐ ω ∂μP, ‖g_hat i ω‖ ≤ Bg := (hν_box i t ht).mono fun ω hω ↦
        (norm_singlePointGradEst_le hβ_pos
          (hF_bdd i _ (add_smul_mem_of_mem_erodedSet (hθ_erK t ht ω i).1 hω) _)).trans
          (mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_of_mem_perturbationBox hV_pos.le hω)
            (div_nonneg hC_pos.le hβ_pos.le))
      refine Integrable.of_bound ((hY_sm.mono hm_le).inner
        (hg_m.stronglyMeasurable.sub (stronglyMeasurable_condExp.mono hm_le))).aestronglyMeasurable
        (2 * R * (2 * Bg)) ?_
      filter_upwards [hY_bdd, hg_bdd,
        ae_bdd_norm_condExp_of_ae_bdd_norm (m := iterHistorySigma ν ξ t) hg_bdd] with ω hYω hgω hceω
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hYω ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity))
    have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun i _ ↦
      (((hθ_m t i).sub measurable_const).norm).pow_const 2
    have hS_bdd : ∀ ω, S ω ≤ (N : ℝ) * (2 * R) ^ 2 := fun ω ↦
      (Finset.sum_le_sum (g := fun _ ↦ (2 * R) ^ 2) fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [hK_bdd _ (hθ_erK t ht ω i).2, hK_bdd _ hθK]))
        2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have hint_1 : Integrable (fun ω ↦ (1 - 2 * μ * α t) * S ω) μP := (hint_S t).const_mul _
    have hint_2 : Integrable (fun ω ↦ C_lin * Real.sqrt (S ω)) μP :=
      (Integrable.of_bound hS_meas.sqrt.aestronglyMeasurable (Real.sqrt ((N : ℝ) * (2 * R) ^ 2))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (hS_bdd ω))).const_mul _
    have hint_12 := hint_1.add hint_2
    have hint_part1 := hint_12.add (integrable_const C_const)
    have hint_part2 := (integrable_finsetSum Finset.univ fun i _ ↦ hint_e i).const_mul (2 * α t)
    have hint_ineq := integral_mono_ae (hint_S (t + 1)) (hint_part1.sub hint_part2) hp_ae
    have hsub_eq : ∫ ω, (((1 - 2 * μ * α t) * S ω + C_lin * Real.sqrt (S ω) + C_const) -
          2 * α t * ∑ i : Fin N, ⟪θbar ω - θ_star, e i ω⟫) ∂μP =
        (1 - 2 * μ * α t) * ∫ ω, S ω ∂μP + C_lin * ∫ ω, Real.sqrt (S ω) ∂μP + C_const := by
      have hsplit : ∫ ω, (((1 - 2 * μ * α t) * S ω + C_lin * Real.sqrt (S ω) + C_const) -
            2 * α t * ∑ i : Fin N, ⟪θbar ω - θ_star, e i ω⟫) ∂μP =
          ∫ ω, ((1 - 2 * μ * α t) * S ω + C_lin * Real.sqrt (S ω) + C_const) ∂μP -
            ∫ ω, (2 * α t * ∑ i : Fin N, ⟪θbar ω - θ_star, e i ω⟫) ∂μP :=
        integral_sub hint_part1 hint_part2
      have hpart1_eq : ∫ ω, ((1 - 2 * μ * α t) * S ω + C_lin * Real.sqrt (S ω) + C_const) ∂μP =
          (1 - 2 * μ * α t) * ∫ ω, S ω ∂μP + C_lin * ∫ ω, Real.sqrt (S ω) ∂μP + C_const := by
        calc ∫ ω, ((1 - 2 * μ * α t) * S ω + C_lin * Real.sqrt (S ω) + C_const) ∂μP
            = ∫ ω, ((1 - 2 * μ * α t) * S ω + C_lin * Real.sqrt (S ω)) ∂μP +
                ∫ _ω, C_const ∂μP := integral_add hint_12 (integrable_const C_const)
          _ = (∫ ω, (1 - 2 * μ * α t) * S ω ∂μP + ∫ ω, C_lin * Real.sqrt (S ω) ∂μP) +
                C_const := by
              rw [integral_add hint_1 hint_2, integral_const, probReal_univ, one_smul]
          _ = _ := by rw [integral_const_mul, integral_const_mul]
      have hpart2_eq : ∫ ω, (2 * α t * ∑ i : Fin N, ⟪θbar ω - θ_star, e i ω⟫) ∂μP = 0 := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_e i,
          Finset.sum_eq_zero fun i _ ↦ horth i, mul_zero]
      linarith [hsplit, hpart1_eq, hpart2_eq]
    change ∫ ω, ∑ i : Fin N, ‖θ (t + 1) ω i - θ_star‖ ^ 2 ∂μP ≤
        ∫ ω, (((1 - 2 * μ * α t) * S ω + C_lin * Real.sqrt (S ω) + C_const) -
          2 * α t * ∑ i : Fin N, ⟪θbar ω - θ_star, e i ω⟫) ∂μP at hint_ineq
    rw [hsub_eq] at hint_ineq
    have hClin_nn : 0 ≤ C_lin := by
      dsimp only [C_lin]
      have h1 : 0 ≤ strongLambda1 N M V (avgSmoothness L) := by rw [strongLambda1_def]; positivity
      have h2 : 0 ≤ strongLambda2 N τ M a V C (avgSmoothness L) := by
        rw [strongLambda2_def]; exact mul_nonneg (by positivity) (by linarith)
      positivity
    have hsqrt_int := integral_sqrt_le_sqrt_integral (μP := μP)
      (B := (N : ℝ) * (2 * R) ^ 2) hS_meas
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS_bdd
    dsimp only [d, S] at hint_ineq hsqrt_int ⊢; rw [iterDivergence_apply, iterDivergence_apply]
    linarith [mul_le_mul_of_nonneg_left hsqrt_int hClin_nn]
  · push Not at hcoef
    have hd_bdd : ∀ s, 1 ≤ s → d s ≤ 4 * (N : ℝ) * C / μ := fun s hs ↦
      (hd_gen (4 * C / μ) hdist_sq s hs).trans_eq (by ring)
    have hlhs_le : d (t + 1) - (1 - 2 * μ * α t) * d t ≤ 8 * (N : ℝ) * C * α t :=
      (by nlinarith [hd_bdd t ht, hd_bdd (t + 1) (by omega)] :
        d (t + 1) - (1 - 2 * μ * α t) * d t ≤
          (4 * (N : ℝ) * C / μ) + (2 * μ * α t - 1) * (4 * (N : ℝ) * C / μ)).trans_eq
        (by field_simp [hμ.ne']; ring)
    have hmid_nn : 0 ≤ (strongLambda1 N M V (avgSmoothness L) +
        strongLambda2 N τ M a V C (avgSmoothness L) * (α t / β t ^ 2)) *
        α t * β t * Real.sqrt (d t) := by
      have h1 : 0 ≤ strongLambda1 N M V (avgSmoothness L) := by rw [strongLambda1_def]; positivity
      have h2 : 0 ≤ strongLambda2 N τ M a V C (avgSmoothness L) := by
        rw [strongLambda2_def]; exact mul_nonneg (by positivity) (by linarith)
      positivity
    have hCβt : μ / 4 ≤ V ^ 2 * C / β t ^ 2 := by
      have h1 : C / β₀ ^ 2 ≤ C / β t ^ 2 := div_le_div_of_nonneg_left hC_pos.le
        (sq_pos_of_pos hβ_pos) (pow_le_pow_left₀ hβ_pos.le (hβ_bds t ht).2 2)
      have hV2 : 1 ≤ V ^ 2 := by nlinarith
      calc μ / 4 ≤ μ * V ^ 2 / 4 := by nlinarith
        _ ≤ C / β t ^ 2 := hCβ.trans h1
        _ ≤ V ^ 2 * (C / β t ^ 2) := le_mul_of_one_le_left (by positivity) hV2
        _ = V ^ 2 * C / β t ^ 2 := by ring
    have hl3_lb : 8 * (N : ℝ) * C * α t ≤ strongLambda3 N τ M a V C * (α t ^ 2 / β t ^ 2) := by
      rw [strongLambda3_def]
      have hKsq : 101 ≤ ((2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
          ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) ^ 2 + 1 := by nlinarith
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have hprod : C * (μ / 4) * α t ^ 2 ≤ (M : ℝ) * V ^ 2 * C ^ 2 * (α t ^ 2 / β t ^ 2) := by
        calc C * (μ / 4) * α t ^ 2 ≤ C * (V ^ 2 * C / β t ^ 2) * α t ^ 2 := by gcongr
          _ = 1 * (V ^ 2 * C ^ 2 * (α t ^ 2 / β t ^ 2)) := by ring
          _ ≤ (M : ℝ) * V ^ 2 * C ^ 2 * (α t ^ 2 / β t ^ 2) := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_right hM1 (by positivity)
      have hstep1 : 2 * (N : ℝ) * (C * (μ / 4) * α t ^ 2) * 101 ≤
          2 * (N : ℝ) * ((M : ℝ) * V ^ 2 * C ^ 2 * (α t ^ 2 / β t ^ 2)) *
            (((2 : ℝ) ^ ((7 : ℝ) / 4) + (N : ℝ) * nedicRho N τ a *
              ((10 - 7 * nedicEta N τ a) / (4 * (1 - nedicEta N τ a) ^ 2))) ^ 2 + 1) := by gcongr
      have hNCα : 0 ≤ (N : ℝ) * C * α t := by positivity
      exact (by nlinarith : 8 * (N : ℝ) * C * α t ≤
        2 * (N : ℝ) * (C * (μ / 4) * α t ^ 2) * 101).trans (hstep1.trans_eq (by ring))
    linarith

/-! ### 4. Inductive Divergence Bound and Step-Size Constant Optimization -/

private lemma rpow_step_ratio_le {t : ℕ} (ht : 1 ≤ t) {l1 c : ℝ} (hl1 : 0 < l1) (hc : 0 ≤ c) :
    (t : ℝ) - ((l1 + c * ((t + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) /
        (l1 + c * (t : ℝ) ^ (-(1 : ℝ) / 2))) ^ 2 *
        ((t + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) * (t : ℝ) ^ ((3 : ℝ) / 2) ≤
      1 / 2 + (c * (t : ℝ) ^ (-(1 : ℝ) / 2)) / (l1 + c * (t : ℝ) ^ (-(1 : ℝ) / 2)) := by
  let u := Real.sqrt t; let v := Real.sqrt ((t + 1 : ℕ) : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ t)
  have hu_sq : u ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
  have hv_sq : v ^ 2 = (t : ℝ) + 1 := by
    dsimp only [v]; rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
  rw [show (t : ℝ) ^ (-(1 : ℝ) / 2) = u⁻¹ by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg t),
        ← Real.sqrt_eq_rpow],
    show ((t + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = v⁻¹ by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
        ← Real.sqrt_eq_rpow],
    show (t : ℝ) ^ ((3 : ℝ) / 2) = u ^ 3 by
      rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul (Nat.cast_nonneg t),
        Real.rpow_natCast, ← Real.sqrt_eq_rpow], ← hu_sq]
  have hinv_le : v⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos huv
  have hgap : (u⁻¹ - v⁻¹) * u ^ 3 ≤ 1 / 2 := by
    rw [show (u⁻¹ - v⁻¹) * u ^ 3 = (v - u) * u ^ 2 / v by field_simp [hu_pos.ne', hv_pos.ne'],
      div_le_div_iff₀ hv_pos two_pos]
    have hvu : (v - u) * (2 * u) ≤ 1 := by nlinarith [show (v - u) * (v + u) = 1 by nlinarith]
    nlinarith
  let Q₀ := l1 + c * u⁻¹; have hQ₀ : 0 < Q₀ := by positivity
  let δ := c * (u⁻¹ - v⁻¹) / Q₀
  have hsq_ge : 1 - 2 * δ ≤ ((l1 + c * v⁻¹) / Q₀) ^ 2 := by
    rw [show (l1 + c * v⁻¹) / Q₀ = 1 - δ by dsimp only [Q₀, δ]; field_simp [hQ₀.ne']; ring]
    nlinarith [sq_nonneg δ]
  have hstep1 : u ^ 2 - ((l1 + c * v⁻¹) / Q₀) ^ 2 * v⁻¹ * u ^ 3 ≤
      (u⁻¹ - v⁻¹) * u ^ 3 + 2 * (c * v⁻¹ / Q₀) * ((u⁻¹ - v⁻¹) * u ^ 3) := by
    have hlin := mul_le_mul_of_nonneg_right hsq_ge (by positivity : 0 ≤ v⁻¹ * u ^ 3)
    have hid : u ^ 2 - (1 - 2 * δ) * (v⁻¹ * u ^ 3) =
        (u⁻¹ - v⁻¹) * u ^ 3 + 2 * (c * v⁻¹ / Q₀) * ((u⁻¹ - v⁻¹) * u ^ 3) := by
      dsimp only [δ]; field_simp [hu_pos.ne', hv_pos.ne', hQ₀.ne']; ring
    linarith
  have hcv_le : c * v⁻¹ / Q₀ ≤ c * u⁻¹ / Q₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hc) hQ₀.le
  nlinarith [show 0 ≤ c * v⁻¹ / Q₀ by positivity]

private lemma step_bound_of_rpow_recurrence {s : ℕ} (hs1 : 1 ≤ s) {l1 l2 l3 c Ψ_val d_s d_next : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 ≤ l2) (hc : 0 ≤ c) (hΨ : 0 < Ψ_val)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (h2μα : 2 * μ * α₀ ≤ (s : ℝ))
    (hαs : α s = α₀ * (s : ℝ) ^ (-1 : ℝ)) (hβs : β s = β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4))
    (hrec : d_next ≤ (1 - 2 * μ * α s) * d_s +
      (l1 + l2 * (α s / β s ^ 2)) * α s * β s * Real.sqrt d_s + l3 * (α s ^ 2 / β s ^ 2))
    (hih : d_s ≤ Ψ_val * (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (s : ℝ) ^ (-(1 : ℝ) / 2))
    (hgap : (1 / 2 + (c * (s : ℝ) ^ (-(1 : ℝ) / 2)) / (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) -
        2 * μ * α₀) * Ψ_val +
      ((l1 + l2 * (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2)) /
        (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2))) * α₀ * β₀ * Real.sqrt Ψ_val +
      (l3 * (α₀ ^ 2 / β₀ ^ 2)) / (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 ≤ 0) :
    d_next ≤ Ψ_val * (l1 + c * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
      ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  let Q : ℕ → ℝ := fun r ↦ l1 + c * (r : ℝ) ^ (-(1 : ℝ) / 2)
  have hQs : 0 < Q s := add_pos_of_pos_of_nonneg hl1 (by positivity)
  have hcoef : 0 ≤ 1 - 2 * μ * α s := by
    rw [hαs, Real.rpow_neg_one, show 2 * μ * (α₀ * (s : ℝ)⁻¹) = (2 * μ * α₀) / (s : ℝ) by ring]
    linarith [(div_le_one hs_pos).mpr h2μα]
  have hsqrt : Real.sqrt d_s ≤ Real.sqrt Ψ_val * Q s * (s : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hsq_eq : (Real.sqrt Ψ_val * Q s * (s : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 =
        Ψ_val * (Q s) ^ 2 * (s : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hΨ.le, ← Real.rpow_natCast ((s : ℝ) ^ _) 2,
        ← Real.rpow_mul hs_pos.le]; norm_num
    exact (Real.sqrt_le_sqrt (hih.trans_eq hsq_eq.symm)).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hQs.le) (by positivity)))
  have hαβ_ratio : α s / β s ^ 2 = (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [hαs, hβs, mul_pow, mul_div_mul_comm, ← Real.rpow_natCast ((s : ℝ) ^ _) 2,
      ← Real.rpow_mul hs_pos.le, ← Real.rpow_sub hs_pos]; norm_num
  have hαβ_prod : α s * β s * (s : ℝ) ^ (-(1 : ℝ) / 4) = α₀ * β₀ * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [hαs, hβs, show α₀ * (s : ℝ) ^ (-1 : ℝ) * (β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4)) *
      (s : ℝ) ^ (-(1 : ℝ) / 4) = α₀ * β₀ *
        ((s : ℝ) ^ (-1 : ℝ) * (s : ℝ) ^ (-(1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4)) by ring,
      ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]; norm_num
  have hα2β2 : α s ^ 2 / β s ^ 2 = (α₀ ^ 2 / β₀ ^ 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [hαs, hβs, mul_pow, mul_pow, mul_div_mul_comm,
      ← Real.rpow_natCast ((s : ℝ) ^ (-1 : ℝ)) 2,
      ← Real.rpow_natCast ((s : ℝ) ^ (-(1 : ℝ) / 4)) 2,
      ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hs_pos.le, ← Real.rpow_sub hs_pos]; norm_num
  let P := l1 + l2 * (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2)
  have hP_pos : 0 < P := add_pos_of_pos_of_nonneg hl1 (by positivity)
  have hd_step : d_next ≤ (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * (Ψ_val * (Q s) ^ 2 *
        (s : ℝ) ^ (-(1 : ℝ) / 2)) + P * Q s * α₀ * β₀ * Real.sqrt Ψ_val *
        (s : ℝ) ^ (-(3 : ℝ) / 2) + l3 * (α₀ ^ 2 / β₀ ^ 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hih hcoef
    have hmid_c : 0 ≤ P * α s * β s := by rw [hαs, hβs]; positivity
    have h2 := mul_le_mul_of_nonneg_left hsqrt hmid_c
    rw [hαs, Real.rpow_neg_one, ← mul_assoc (2 * μ)] at h1
    have hrec' : d_next ≤ (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * d_s +
        (P * α s * β s) * Real.sqrt d_s + l3 * (α₀ ^ 2 / β₀ ^ 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [hαβ_ratio] at hrec; rw [hα2β2, ← mul_assoc l3] at hrec
      simpa [P, hαs, Real.rpow_neg_one, mul_assoc] using hrec
    have h2_eq : (P * α s * β s) * (Real.sqrt Ψ_val * Q s * (s : ℝ) ^ (-(1 : ℝ) / 4)) =
        P * Q s * α₀ * β₀ * Real.sqrt Ψ_val * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
      linear_combination P * Q s * Real.sqrt Ψ_val * hαβ_prod
    have hih_eq : (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * (Ψ_val * (l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
        (s : ℝ) ^ (-(1 : ℝ) / 2)) =
        (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * (Ψ_val * Q s ^ 2 * (s : ℝ) ^ (-(1 : ℝ) / 2)) := rfl
    linarith [h1, h2, hrec', h2_eq, hih_eq]
  have hs_nh : (s : ℝ) ^ (-(1 : ℝ) / 2) = (s : ℝ) * (s : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hs_pos.le (by norm_num)]; norm_num
  have hs_32 : (s : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hs_pos]; norm_num
  let W := (Q s) ^ 2 * (s : ℝ) ^ (-(3 : ℝ) / 2)
  have hW_pos : 0 < W := mul_pos (sq_pos_of_pos hQs) (Real.rpow_pos_of_pos hs_pos _)
  have hdiff_id : (1 - 2 * μ * α₀ * (s : ℝ)⁻¹) * (Ψ_val * (Q s) ^ 2 * (s : ℝ) ^ (-(1 : ℝ) / 2)) +
      P * Q s * α₀ * β₀ * Real.sqrt Ψ_val * (s : ℝ) ^ (-(3 : ℝ) / 2) +
      l3 * (α₀ ^ 2 / β₀ ^ 2) * (s : ℝ) ^ (-(3 : ℝ) / 2) -
      Ψ_val * (Q (s + 1)) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) =
      (((s : ℝ) - (Q (s + 1) / Q s) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
          (s : ℝ) ^ ((3 : ℝ) / 2) - 2 * μ * α₀) * Ψ_val +
        (P / Q s) * α₀ * β₀ * Real.sqrt Ψ_val + (l3 * (α₀ ^ 2 / β₀ ^ 2)) / (Q s) ^ 2) * W := by
    dsimp only [W]; rw [hs_nh]
    have hcancel : (Q (s + 1) / Q s) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
        (s : ℝ) ^ ((3 : ℝ) / 2) * Ψ_val * ((Q s) ^ 2 * (s : ℝ) ^ (-(3 : ℝ) / 2)) =
        Ψ_val * (Q (s + 1)) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc (Q (s + 1) / Q s) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
            (s : ℝ) ^ ((3 : ℝ) / 2) * Ψ_val * ((Q s) ^ 2 * (s : ℝ) ^ (-(3 : ℝ) / 2))
          = ((Q (s + 1) / Q s) ^ 2 * (Q s) ^ 2) * Ψ_val *
              ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
              ((s : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
        _ = _ := by rw [hs_32, mul_one, div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hQs).ne']; ring
    rw [← hcancel]; field_simp [hs_pos.ne', hQs.ne']; ring
  have hrr := mul_le_mul_of_nonneg_right (rpow_step_ratio_le hs1 hl1 hc) hΨ.le
  have hbr_le : ((s : ℝ) - (Q (s + 1) / Q s) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
        (s : ℝ) ^ ((3 : ℝ) / 2) - 2 * μ * α₀) * Ψ_val +
      (P / Q s) * α₀ * β₀ * Real.sqrt Ψ_val + (l3 * (α₀ ^ 2 / β₀ ^ 2)) / (Q s) ^ 2 ≤ 0 := by
    dsimp only [Q, P] at hrr ⊢; linarith [hrr, hgap]
  have hprod_np := mul_nonpos_of_nonpos_of_nonneg hbr_le hW_pos.le
  change d_next ≤ Ψ_val * Q (s + 1) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)
  linarith [hd_step, hdiff_id, hprod_np]

/-- Non-asymptotic `O(t^{-1/2})` bound on `iterDivergence` for all `t ≥ 1` under `3 / (4 * μ) < α₀`
(`arxiv_siam.tex`, lines 544–556, 1028–1110). -/
theorem iterDivergence_le_strongPsi [IsProbabilityMeasure μP] (hN : 2 ≤ N) (ha : 0 < a)
    (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V β₀)
    (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R) (hF_meas : ∀ i : Fin N, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (i : Fin N), ∀ θ ∈ K, ∀ z : Ξ, |F i θ z| ≤ C)
    (hν_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ν i s))
    (hξ_meas : ∀ (i : Fin N) (s : ℕ), Measurable (ξ i s))
    (hind_step : iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP)
    (hind_νξ : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → IndepFun (ν i s) (ξ i s) μP)
    (hξ_law : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → μP.map (ξ i s) = μξ i)
    (hν_box : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V)
    (hν_mean : ∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∫ v, v ∂(μP.map (ν i s)) = 0)
    (hν_cov : ∀ (i : Fin N) (s : ℕ), 1 ≤ s →
      ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0)
    (hμ : 0 < μ) (hα₀ : 3 / (4 * μ) < α₀) (hβ₀ : 0 < β₀)
    (hf_strong : StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)))
    (hf_diff : ∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z)
    (hf_smooth : ∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
        L i * ‖x - y‖)
    (hθ_star : θ_star ∈ erodedSet K V β₀)
    (hmin : IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star)
    (hα : ∀ s, 1 ≤ s → α s = α₀ * (s : ℝ) ^ (-1 : ℝ))
    (hβ : ∀ s, 1 ≤ s → β s = β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4)) {t : ℕ} (ht : 1 ≤ t) :
    let L_avg := avgSmoothness L
    iterDivergence μP (dzoscoBoxIter K V A F α β ν ξ) θ_star t ≤
      strongPsi N τ M a V C L_avg R μ α₀ β₀ *
        (strongLambda1 N M V L_avg +
          strongLambda2 N τ M a V C L_avg * (α₀ / β₀ ^ 2) * (t : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
        (t : ℝ) ^ (-(1 : ℝ) / 2) := by
  intro L_avg
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [iterDivergence_apply]; simp only [Subsingleton.elim (dzoscoBoxIter _ _ _ _ _ _ _ _ _ _ _)
      θ_star, sub_self, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, integral_zero]
    exact mul_nonneg (mul_nonneg ((sq_nonneg _).trans
        (by rw [strongPsi_def]; exact le_max_right _ _))
      (sq_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg t) _)
  have hα₀_pos : 0 < α₀ := lt_trans (by positivity) hα₀
  have h4μα : 0 < 4 * μ * α₀ - 3 := by
    have := (div_lt_iff₀ (by positivity : 0 < 4 * μ)).mp hα₀; linarith
  obtain ⟨hV1, hC_pos, _, hμ_le_L, _, _, hKnet⟩ := derived_pos_bounds hN hM ha hA_ds hA_diag hA_lb
    hA_conn hK_conv hF_bdd hν_meas hξ_meas hξ_law hν_box hν_cov hμ hβ₀ hf_strong hf_diff hf_smooth
    hθ_star hmin
  obtain ⟨_, _, _, _, hd_4NR, _⟩ := dzoscoBoxIter_traj_props (μP := μP) (α := α) (A := A) (F := F)
    (ν := ν) (ξ := ξ) hK_closed hK_conv h0 hK_bdd hF_meas hν_meas hξ_meas hβ₀ hθ_star hβ
  have hL_pos : 0 < L_avg := hμ.trans_le hμ_le_L
  let l1 := strongLambda1 N M V L_avg; let l2 := strongLambda2 N τ M a V C L_avg
  let l3 := strongLambda3 N τ M a V C; let Ψ := strongPsi N τ M a V C L_avg R μ α₀ β₀
  have hl1_pos : 0 < l1 := by
    dsimp only [l1]; rw [strongLambda1_def]
    have : (0 : ℝ) < (N : ℝ) * (M : ℝ) ^ 3 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (Nat.cast_pos.mpr hM) 3)
    have : 0 < V := by linarith
    positivity
  have hl2_nn : 0 ≤ l2 := by
    dsimp only [l2]; rw [strongLambda2_def]
    have : 0 ≤ V := by linarith
    exact mul_nonneg (by positivity) (by linarith)
  have hl3_pos : 0 < l3 := by
    dsimp only [l3]; rw [strongLambda3_def]
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have : 0 < V := by linarith
    exact mul_pos (by positivity) (by nlinarith)
  let t₀ : ℕ := ⌈2 * μ * α₀⌉₊
  have ht₀_pos : 1 ≤ t₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by nlinarith)).ne'
  let c := l2 * (α₀ / β₀ ^ 2)
  let Q : ℕ → ℝ := fun s ↦ l1 + c * (s : ℝ) ^ (-(1 : ℝ) / 2)
  have hQ_pos : ∀ s, 1 ≤ s → 0 < Q s := fun s _ ↦ add_pos_of_pos_of_nonneg hl1_pos (by positivity)
  have hΨ_pos : 0 < Ψ := by
    dsimp only [Ψ]; rw [strongPsi_def]
    exact lt_max_of_lt_right (sq_pos_of_pos (div_pos (by positivity) h4μα))
  have hbase : ∀ s, 1 ≤ s → s ≤ t₀ →
      iterDivergence μP (dzoscoBoxIter K V A F α β ν ξ) θ_star s ≤
        Ψ * (Q s) ^ 2 * (s : ℝ) ^ (-(1 : ℝ) / 2) := fun s hs hst₀ ↦ by
    have hrpow_le : (t₀ : ℝ) ^ (-(1 : ℝ) / 2) ≤ (s : ℝ) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hs) (by exact_mod_cast hst₀) (by norm_num)
    have hQ_le : Q t₀ ≤ Q s :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    have hΨ_ge : 4 * (N : ℝ) * R ^ 2 * (t₀ : ℝ) ^ ((1 : ℝ) / 2) / (Q t₀) ^ 2 ≤ Ψ := by
      dsimp only [Ψ, Q, c, l1, l2, t₀]; rw [strongPsi_def]; exact le_max_left _ _
    have ht₀_mul : (t₀ : ℝ) ^ ((1 : ℝ) / 2) * (t₀ : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr ht₀_pos)]; norm_num
    have hmul := (div_le_iff₀ (sq_pos_of_pos (hQ_pos t₀ ht₀_pos))).mp hΨ_ge
    have h4NR : 4 * (N : ℝ) * R ^ 2 ≤ Ψ * (Q t₀) ^ 2 * (t₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc 4 * (N : ℝ) * R ^ 2
          = 4 * (N : ℝ) * R ^ 2 * ((t₀ : ℝ) ^ ((1 : ℝ) / 2) * (t₀ : ℝ) ^ (-(1 : ℝ) / 2)) := by
            rw [ht₀_mul, mul_one]
        _ = (4 * (N : ℝ) * R ^ 2 * (t₀ : ℝ) ^ ((1 : ℝ) / 2)) * (t₀ : ℝ) ^ (-(1 : ℝ) / 2) := by
            ring
        _ ≤ (Ψ * (Q t₀) ^ 2) * (t₀ : ℝ) ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (Nat.cast_nonneg t₀) _)
    exact (hd_4NR s hs).trans (h4NR.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hQ_pos t₀ ht₀_pos).le hQ_le 2) hΨ_pos.le)
      hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg t₀) _) (by positivity)))
  have hquad : (3 / 2 - 2 * μ * α₀) * Ψ + α₀ * β₀ * Real.sqrt Ψ +
      l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2) ≤ 0 := by
    let C_q := l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2)
    let r₀ := (α₀ * β₀ + Real.sqrt (α₀ ^ 2 * β₀ ^ 2 + 2 * (4 * μ * α₀ - 3) * C_q)) /
      (4 * μ * α₀ - 3)
    have hr₀_pos : 0 < r₀ := div_pos (by positivity) h4μα
    have hr₀_le : r₀ ≤ Real.sqrt Ψ := (Real.sqrt_sq hr₀_pos.le).symm.trans_le
      (Real.sqrt_le_sqrt (by
        dsimp only [Ψ, r₀, C_q, l1, l3]; rw [strongPsi_def]; exact le_max_right _ _))
    have h1 : (4 * μ * α₀ - 3) * r₀ - α₀ * β₀ =
        Real.sqrt (α₀ ^ 2 * β₀ ^ 2 + 2 * (4 * μ * α₀ - 3) * C_q) := by
      dsimp only [r₀]; field_simp [h4μα.ne']; ring
    have hsq : ((4 * μ * α₀ - 3) * r₀ - α₀ * β₀) ^ 2 =
        α₀ ^ 2 * β₀ ^ 2 + 2 * (4 * μ * α₀ - 3) * C_q := by rw [h1, Real.sq_sqrt (by positivity)]
    have hroot : (4 * μ * α₀ - 3) * r₀ ^ 2 - 2 * α₀ * β₀ * r₀ - 2 * C_q = 0 :=
      (mul_eq_zero.mp (show (4 * μ * α₀ - 3) *
        ((4 * μ * α₀ - 3) * r₀ ^ 2 - 2 * α₀ * β₀ * r₀ - 2 * C_q) = 0 by linarith)).resolve_left
        h4μα.ne'
    have hfac : (4 * μ * α₀ - 3) * (Real.sqrt Ψ) ^ 2 - 2 * α₀ * β₀ * Real.sqrt Ψ - 2 * C_q =
        (Real.sqrt Ψ - r₀) * ((4 * μ * α₀ - 3) * (Real.sqrt Ψ + r₀) - 2 * α₀ * β₀) := by
      have hsub : (4 * μ * α₀ - 3) * (Real.sqrt Ψ) ^ 2 - 2 * α₀ * β₀ * Real.sqrt Ψ - 2 * C_q -
          ((4 * μ * α₀ - 3) * r₀ ^ 2 - 2 * α₀ * β₀ * r₀ - 2 * C_q) =
          (Real.sqrt Ψ - r₀) * ((4 * μ * α₀ - 3) * (Real.sqrt Ψ + r₀) - 2 * α₀ * β₀) := by ring
      linarith [hroot, hsub]
    have hge0 : 0 ≤ (4 * μ * α₀ - 3) * Ψ - 2 * α₀ * β₀ * Real.sqrt Ψ - 2 * C_q := by
      have hΨ_sq : Ψ = (Real.sqrt Ψ) ^ 2 := (Real.sq_sqrt hΨ_pos.le).symm
      calc (4 * μ * α₀ - 3) * Ψ - 2 * α₀ * β₀ * Real.sqrt Ψ - 2 * C_q
          = (4 * μ * α₀ - 3) * (Real.sqrt Ψ) ^ 2 - 2 * α₀ * β₀ * Real.sqrt Ψ - 2 * C_q := by
            nth_rw 1 [hΨ_sq]
        _ = (Real.sqrt Ψ - r₀) * ((4 * μ * α₀ - 3) * (Real.sqrt Ψ + r₀) - 2 * α₀ * β₀) := hfac
        _ ≥ 0 := mul_nonneg (sub_nonneg.mpr hr₀_le) (by nlinarith [h1 ▸ Real.sqrt_nonneg _])
    dsimp only [C_q] at hge0; linarith
  rcases le_or_gt t t₀ with htt₀ | htt₀
  · exact hbase t ht htt₀
  · have hge : t₀ ≤ t := htt₀.le
    clear ht htt₀
    induction t, hge using Nat.le_induction with
    | base => exact hbase t₀ ht₀_pos le_rfl
    | succ s hs ih =>
      have hs1 : 1 ≤ s := ht₀_pos.trans hs
      have hrec := iterDivergence_succ_le_strong hN ha hA_ds hA_diag hA_lb hA_conn hK_closed
        hK_conv h0 hK_bdd hF_meas hF_bdd hν_meas hξ_meas hind_step hind_νξ hξ_law hν_box hν_mean
        hν_cov hμ hα₀_pos hβ₀ hf_strong hf_diff hf_smooth hθ_star hmin hα hβ hs1
      refine step_bound_of_rpow_recurrence hs1 hl1_pos hl2_nn (by positivity) hΨ_pos hα₀_pos hβ₀
        ((Nat.le_ceil (2 * μ * α₀)).trans (by exact_mod_cast hs)) (hα s hs1) (hβ s hs1) hrec ih ?_
      have hfrac1 : (c * (s : ℝ) ^ (-(1 : ℝ) / 2)) / Q s ≤ 1 :=
        (div_le_one (hQ_pos s hs1)).mpr (by dsimp only [Q]; linarith)
      have hPsi_le : (1 / 2 + (c * (s : ℝ) ^ (-(1 : ℝ) / 2)) / Q s - 2 * μ * α₀) * Ψ ≤
          (3 / 2 - 2 * μ * α₀) * Ψ :=
        mul_le_mul_of_nonneg_right (by linarith [hfrac1]) hΨ_pos.le
      have hl3_le : (l3 * (α₀ ^ 2 / β₀ ^ 2)) / (Q s) ^ 2 ≤ l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2) := by
        rw [show l3 * (α₀ ^ 2 / β₀ ^ 2) / (Q s) ^ 2 = (l3 * α₀ ^ 2 / β₀ ^ 2) / (Q s) ^ 2 by ring,
          show l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2) = (l3 * α₀ ^ 2 / β₀ ^ 2) / l1 ^ 2 by ring]
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hl1_pos)
          (pow_le_pow_left₀ hl1_pos.le (le_add_of_nonneg_right (by positivity)) 2)
      rw [show (l1 + l2 * (α₀ / β₀ ^ 2) * (s : ℝ) ^ (-(1 : ℝ) / 2)) / Q s = 1 from
        div_self (hQ_pos s hs1).ne', one_mul]
      have hsub1 : (1 / 2 + (c * (s : ℝ) ^ (-(1 : ℝ) / 2)) / Q s - 2 * μ * α₀) * Ψ +
          α₀ * β₀ * Real.sqrt Ψ + (l3 * (α₀ ^ 2 / β₀ ^ 2)) / Q s ^ 2 ≤
          (3 / 2 - 2 * μ * α₀) * Ψ + α₀ * β₀ * Real.sqrt Ψ + l3 * α₀ ^ 2 / (l1 ^ 2 * β₀ ^ 2) :=
        add_le_add (add_le_add hPsi_le le_rfl) hl3_le
      exact hsub1.trans hquad

end ProblemContext

end Papers.arxiv_2105_12597
