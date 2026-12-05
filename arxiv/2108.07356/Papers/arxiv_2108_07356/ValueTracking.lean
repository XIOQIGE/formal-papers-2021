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

public import Papers.arxiv_2108_07356.Averaging
public import Papers.arxiv_2108_07356.DistanceTracking

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Equilibrium Value Tracking in Expectation (`arxiv-2108.07356`)

Pointwise equilibrium one-step improvement for static regularizers, averaged-iterate progress,
expected function-gap tracking bounds, and asymptotic value-tracking error dichotomy for
Joshua Cutler, Dmitriy Drusvyatskiy, and Zaid Harchaoui, *Stochastic Optimization under
Distributional Drift* (`arXiv:2108.07356`, JMLR 24(147):1–56, 2023).

## Main declarations

* `eq_one_step_improvement_static_reg` (`lem:avgrecdec`), `avg_iterate_progress` (`gapbound`),
  `initial_func_gap_le` (`initialgapbound0`), `exp_neg_mul_sq_le` (`ineq:expquad`),
  `five_mul_exp_neg_mul_sq_le`.
* `integrable_xBar_drift_sq`, `memLp_two_xBar_of_meas`, `rhoHat_props`,
  `expected_func_gap_memLp_at`, `expected_func_gap_memLp`, `expected_func_gap`
  (`cor2` & `thm:exp_gap_dec`): finite-time and `Filter.limsup` expected function-gap bounds.
* `asympGapObj`, `optStepSizeGap`, `asympGapError`, `IsLowDriftToNoiseGap`: asymptotic error
  and low/high drift-to-noise dichotomy (`thm:exp_gap`, `thm:exp_gap_dec`).

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Sections 4.1 & 5.3 (`thm:exp_gap`, `thm:exp_gap_dec` & asymptotic error): `expected_func_gap`,
  `asympGapObj`, `optStepSizeGap`, `asympGapError`, `IsLowDriftToNoiseGap`.
* Section 6.3 (`lem:avgrecdec`, `gapbound`, `cor2`, `initialgapbound0`, `ineq:expquad`):
  `eq_one_step_improvement_static_reg`, `avg_iterate_progress`, `initial_func_gap_le`,
  `exp_neg_mul_sq_le`, `expected_func_gap_memLp`, `expected_func_gap`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Pointwise One-Step Improvement, Averaged Progress, and Initial Gap Bounds -/

section PointwiseValueTracking

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Equilibrium one-step improvement for static regularizer (`lem:avgrecdec`)**: when
`r_t ≡ r₀`, `η i < 1 / L`, `0 ≤ γ < μ`, `IsGradDriftBdd gradf i t`, and `0 < α`, the iterates of
`IsPSGRun (fun _ ↦ r₀) η g x` satisfy the decoupled comparison bound at target time `t`. -/
theorem eq_one_step_improvement_static_reg {μ L γ α : ℝ}
    {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H} {r₀ : H → EReal} {η : ℕ → ℝ} {g x z : ℕ → H}
    (hrun : IsPSGRun (fun _ ↦ r₀) η g x) {i t : ℕ}
    (hf : ∀ k y, IsSmoothStronglyConvex μ L (f k y) (gradf k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hγ : ∀ k x' y u, ‖gradf k x' u - gradf k y u‖ ≤ γ * ‖x' - y‖)
    (hη : η i < 1 / L) (hz : z i = gradf i (x i) (x i) - g i) (hbdd : IsGradDriftBdd gradf i t)
    (hα : 0 < α) :
    let μBar := μ - γ; let xBar := eqPoint (f t) r₀
    2 * η i * (TauCeti.compositeObj (f t xBar) r₀ (x (i + 1)) - compMinVal (f t xBar) r₀) ≤
      (1 - μBar * η i) * ‖x i - xBar‖ ^ 2 - (1 - (γ + α) * η i) * ‖x (i + 1) - xBar‖ ^ 2 +
        2 * η i * ⟪z i, x i - xBar⟫_ℝ + (η i ^ 2 / (1 - L * η i)) * ‖z i‖ ^ 2 +
        (η i / α) * gradDrift gradf i t ^ 2 := by
  intro μBar xBar; have hη_pos := hrun.pos_step i
  have hxBar_eq : xBar = compMinimizer (f t xBar) r₀ :=
    eqPoint_eq_compMinimizer (hf t) hr hγ0 hγμ (hγ t)
  have hxBar_dom : r₀ xBar ≠ ⊤ := by
    rw [hxBar_eq]; exact regularizer_compMinimizer_ne_top (hf t xBar) hr
  have h1 := hrun.one_step_improvement (hf i (x i)) hr hη hz hxBar_dom
  have hgap := (abs_le.1 (by
    have h := abs_sub_sub_sub_le_gradDrift
      (fun k y u ↦ (hf k y).hasLipschitzGrad.hasFDerivAt u) hγ hbdd (x i) xBar (x (i + 1)) xBar
    rwa [abs_sub_comm] at h)).2
  have hy1 : 2 * γ * ‖x i - xBar‖ * ‖x (i + 1) - xBar‖ ≤
      γ * ‖x i - xBar‖ ^ 2 + γ * ‖x (i + 1) - xBar‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x i - xBar‖ - ‖x (i + 1) - xBar‖), hγ0]
  have hy2 : 2 * gradDrift gradf i t * ‖x (i + 1) - xBar‖ ≤
      α * ‖x (i + 1) - xBar‖ ^ 2 + (1 / α) * gradDrift gradf i t ^ 2 := by
    have hsq : 0 ≤ (α * ‖x (i + 1) - xBar‖ - gradDrift gradf i t) ^ 2 / α := by positivity
    have heq : (α * ‖x (i + 1) - xBar‖ - gradDrift gradf i t) ^ 2 / α = α * ‖x (i + 1) - xBar‖ ^ 2
        + (1 / α) * gradDrift gradf i t ^ 2 - 2 * gradDrift gradf i t * ‖x (i + 1) - xBar‖ := by
      field_simp [hα.ne']; ring
    linarith
  have hgap_le : 2 * ((TauCeti.compositeObj (f t xBar) r₀ (x (i + 1)) -
        TauCeti.compositeObj (f t xBar) r₀ xBar) - (TauCeti.compositeObj (f i (x i)) r₀
        (x (i + 1)) - TauCeti.compositeObj (f i (x i)) r₀ xBar)) ≤ γ * ‖x i - xBar‖ ^ 2 +
      (γ + α) * ‖x (i + 1) - xBar‖ ^ 2 + (1 / α) * gradDrift gradf i t ^ 2 := by
    simp only [TauCeti.compositeObj_def]; linarith
  rw [← show TauCeti.compositeObj (f t xBar) r₀ xBar = compMinVal (f t xBar) r₀ by
    rw [compMinVal_def, ← hxBar_eq]]
  linarith [h1, mul_le_mul_of_nonneg_left hgap_le hη_pos.le,
    show (1 - μ * η i) * ‖x i - xBar‖ ^ 2 + η i * (γ * ‖x i - xBar‖ ^ 2) =
      (1 - μBar * η i) * ‖x i - xBar‖ ^ 2 by simp only [μBar]; ring,
    show -‖x (i + 1) - xBar‖ ^ 2 + η i * ((γ + α) * ‖x (i + 1) - xBar‖ ^ 2) =
      -(1 - (γ + α) * η i) * ‖x (i + 1) - xBar‖ ^ 2 by ring,
    show η i * ((1 / α) * gradDrift gradf i t ^ 2) = (η i / α) * gradDrift gradf i t ^ 2 by ring]

omit [CompleteSpace H] in
/-- For a static regularizer `r₀` with `r₀ (x 0) ≠ ⊤`, `0 ≤ γ < μ / 2`, `0 < μ ≤ L`, and
`η ≤ 1 / (2 * L)`, every averaged iterate `xhat t` along `IsAvgPSGRun` lies in `{u | r₀ u ≠ ⊤}`. -/
theorem IsAvgPSGRun.r_xhat_ne_top [CompleteSpace H] [Nontrivial H]
    {μ L γ η : ℝ} {f : H → ℝ} {gradf : H → H} {r₀ : H → EReal} {g x xhat : ℕ → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2) (hη : η ≤ 1 / (2 * L))
    (hrun : IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η) g x xhat)
    (hx0 : r₀ (x 0) ≠ ⊤) (t : ℕ) : r₀ (xhat t) ≠ ⊤ := by
  have hL := hf.pos_L; have hμ := hf.pos_mu; have hμL := hf.mu_le_L
  have hη_pos := hrun.isPSGRun.pos_step 0
  have hLη : L * η ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hη hL.le).trans_eq (by field_simp [hL.ne'])
  have hρ_le : (μ - 2 * γ) * η / (2 - μ * η) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
  induction t with
  | zero => rwa [hrun.xhat_zero]
  | succ t ih =>
      rw [hrun.xhat_succ t]
      exact TauCeti.convex_setOf_ne_top hr.convex_epigraph ih (hrun.isPSGRun.r_succ_ne_top hr)
        (sub_nonneg.2 hρ_le)
        (div_nonneg (mul_nonneg (by linarith) hη_pos.le) (by nlinarith)) (by ring)

private lemma avg_iterate_progress_lt [Nontrivial H] {μ L γ η : ℝ}
    {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H} {r₀ : H → EReal} {g x xhat z : ℕ → H} {t : ℕ}
    (hrun : IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η) g x xhat)
    (hf : ∀ k y, IsSmoothStronglyConvex μ L (f k y) (gradf k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2) (hγlip : ∀ k x' y u, ‖gradf k x' u - gradf k y u‖ ≤ γ * ‖x' - y‖)
    (hx0 : r₀ (x 0) ≠ ⊤) (hη : η ≤ 1 / (2 * L)) (hz : ∀ i < t, z i = gradf i (x i) (x i) - g i)
    (hbdd : ∀ i < t, IsGradDriftBdd gradf i t) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η); let xBar := eqPoint (f t) r₀
    TauCeti.compositeObj (f t xBar) r₀ (xhat t) - compMinVal (f t xBar) r₀ ≤
      (1 - ρHat) ^ t * (TauCeti.compositeObj (f t xBar) r₀ (x 0) - compMinVal (f t xBar) r₀ +
          (μHat / 4) * ‖x 0 - xBar‖ ^ 2) +
        ρHat * ∑ i ∈ Finset.range t, ⟪z i, x i - xBar⟫_ℝ * (1 - ρHat) ^ (t - 1 - i) +
        ρHat * η * ∑ i ∈ Finset.range t, ‖z i‖ ^ 2 * (1 - ρHat) ^ (t - 1 - i) +
        (ρHat / μHat) *
          ∑ i ∈ Finset.range t, gradDrift gradf i t ^ 2 * (1 - ρHat) ^ (t - 1 - i) := by
  intro μHat ρHat xBar
  have hμ := (hf 0 0).pos_mu; have hL := (hf 0 0).pos_L; have hμL := (hf 0 0).mu_le_L
  have hγμ : γ < μ := by linarith
  have hμHat_pos : 0 < μHat := by dsimp only [μHat]; linarith
  have hη_pos := hrun.isPSGRun.pos_step 0
  have hLη : L * η ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hη hL.le).trans_eq (by field_simp [hL.ne'])
  have hη_lt : η < 1 / L := hη.trans_lt (by rw [one_div_lt_one_div (by positivity) hL]; linarith)
  have hμη : μ * η ≤ 1 / 2 := by nlinarith
  let c₁ : ℝ := (μ - γ) / 2; let c₂ : ℝ := -μ / 4; let ρ₀ : ℝ := 2 * η
  let h : H → ℝ := fun u ↦ TauCeti.compositeObj (f t xBar) r₀ u - compMinVal (f t xBar) r₀
  let V : ℕ → ℝ := fun i ↦ ‖x i - xBar‖ ^ 2
  let ω : ℕ → ℝ := fun i ↦ 2 * η * ⟪z (i - 1), x (i - 1) - xBar⟫_ℝ + 2 * η ^ 2 * ‖z (i - 1)‖ ^ 2 +
    (2 * η / μHat) * gradDrift gradf (i - 1) t ^ 2
  have hrec : ∀ i ∈ Finset.Icc 1 t,
      ρ₀ * h (x i) ≤ (1 - c₁ * ρ₀) * V (i - 1) - (1 + c₂ * ρ₀) * V i + ω i := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hi).1
    have hstep := eq_one_step_improvement_static_reg hrun.isPSGRun hf hr hγ0 hγμ hγlip hη_lt
      (hz j (Finset.mem_Icc.1 hi).2) (hbdd j (Finset.mem_Icc.1 hi).2) (by positivity : 0 < μHat / 2)
    have hinv : η ^ 2 / (1 - L * η) ≤ 2 * η ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - L * η)]; nlinarith [sq_nonneg η]
    have hnl := mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖z j‖)
    simp only [h, V, ω, c₁, c₂, ρ₀, μHat, Nat.add_sub_cancel] at hstep ⊢
    rw [show η / ((μ - 2 * γ) / 2) = 2 * η / (μ - 2 * γ) by field_simp] at hstep
    linarith [hstep, hnl, show 1 - (μ - γ) / 2 * (2 * η) = 1 - (μ - γ) * η by ring,
      show 1 + -μ / 4 * (2 * η) = 1 - (γ + (μ - 2 * γ) / 2) * η by ring]
  have havg := averaging_lemma_const
    ((TauCeti.convexOn_compositeObj (hf t xBar).convexOn hr.convex_epigraph hr.ne_bot).add_const _)
    (by dsimp only [c₁, c₂, μHat] at *; linarith) (by dsimp only [ρ₀]; positivity)
    (by rw [show 1 - c₁ * ρ₀ = 1 - (μ - γ) * η by dsimp only [c₁, ρ₀]; ring]; nlinarith)
    (by rw [show 1 + c₂ * ρ₀ = 1 - μ * η / 2 by dsimp only [c₂, ρ₀]; ring]; linarith)
    (fun i _ ↦ by cases i with | zero => exact hx0 | succ j => exact hrun.isPSGRun.r_succ_ne_top hr)
    hrec
  have hden2 : 2 - μ * η ≠ 0 := by linarith
  have h1c : 1 + c₂ * ρ₀ = (2 - μ * η) / 2 := by dsimp only [c₂, ρ₀]; ring
  simp only [Pi.add_apply, ← sub_eq_add_neg] at havg
  rw [show ((c₁ + c₂) * ρ₀) / (1 + c₂ * ρ₀) = ρHat by rw [h1c, show (c₁ + c₂) * ρ₀ = μHat * η / 2
    by dsimp only [c₁, c₂, ρ₀, μHat]; ring, div_div_div_cancel_right₀ two_ne_zero],
    ← avgIterate_eq_of_isAvgPSGRun hrun t,
    show c₁ + c₂ = μHat / 4 by dsimp only [c₁, c₂, μHat]; ring] at havg
  have hmul := mul_le_mul_of_nonneg_left (show h (xhat t) / (μHat / 4) ≤ (1 - ρHat) ^ t *
      (h (x 0) / (μHat / 4) + V 0) + (1 + c₂ * ρ₀)⁻¹ * ∑ i ∈ Finset.range t,
        (1 - ρHat) ^ (t - 1 - i) * ω (i + 1) by
    dsimp only [h, V] at havg ⊢; linarith [havg, sq_nonneg ‖x t - xBar‖])
    (by positivity : 0 ≤ μHat / 4)
  have hrhs2 : (μHat / 4) * ((1 + c₂ * ρ₀)⁻¹ * ∑ i ∈ Finset.range t, (1 - ρHat) ^ (t - 1 - i) *
      ω (i + 1)) = ρHat * ∑ i ∈ Finset.range t, ⟪z i, x i - xBar⟫_ℝ * (1 - ρHat) ^ (t - 1 - i) +
      ρHat * η * ∑ i ∈ Finset.range t, ‖z i‖ ^ 2 * (1 - ρHat) ^ (t - 1 - i) +
      (ρHat / μHat) * ∑ i ∈ Finset.range t, gradDrift gradf i t ^ 2 * (1 - ρHat) ^ (t - 1 - i) := by
    rw [← mul_assoc, show (μHat / 4) * (1 + c₂ * ρ₀)⁻¹ = ρHat / (2 * η) by
      rw [h1c, inv_div]; dsimp only [ρHat]; field_simp [hη_pos.ne', hden2]; ring, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [ω, Nat.add_sub_cancel]; field_simp [hη_pos.ne', hμHat_pos.ne']
  rw [mul_div_cancel₀ _ (by positivity), mul_add, mul_left_comm, mul_add,
    mul_div_cancel₀ _ (by positivity), hrhs2] at hmul; linarith [hmul]

/-- **Progress along the average iterate (`gapbound`)**: for shared regularizer `r₀`,
`0 ≤ γ < μ / 2`, and constant step size `η ≤ 1 / (2 * L)`, setting `μHat = μ - 2 * γ` and
`ρHat = μHat * η / (2 - μ * η)`, the averaged iterates `xhat` satisfy Proposition 2. -/
theorem avg_iterate_progress [Nontrivial H] {μ L γ η : ℝ}
    {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H} {r₀ : H → EReal} {g x xhat z : ℕ → H}
    (hrun : IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η) g x xhat)
    (hf : ∀ k y, IsSmoothStronglyConvex μ L (f k y) (gradf k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2) (hγlip : ∀ k x' y u, ‖gradf k x' u - gradf k y u‖ ≤ γ * ‖x' - y‖)
    (hx0 : r₀ (x 0) ≠ ⊤) (hη : η ≤ 1 / (2 * L)) (hz : ∀ i, z i = gradf i (x i) (x i) - g i)
    {t : ℕ} (hbdd : ∀ i < t, IsGradDriftBdd gradf i t) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η); let xBar := eqPoint (f t) r₀
    TauCeti.compositeObj (f t xBar) r₀ (xhat t) - compMinVal (f t xBar) r₀ ≤
      (1 - ρHat) ^ t * (TauCeti.compositeObj (f t xBar) r₀ (x 0) - compMinVal (f t xBar) r₀ +
          (μHat / 4) * ‖x 0 - xBar‖ ^ 2) +
        ρHat * ∑ i ∈ Finset.range t, ⟪z i, x i - xBar⟫_ℝ * (1 - ρHat) ^ (t - 1 - i) +
        ρHat * η * ∑ i ∈ Finset.range t, ‖z i‖ ^ 2 * (1 - ρHat) ^ (t - 1 - i) +
        (ρHat / μHat) *
          ∑ i ∈ Finset.range t, gradDrift gradf i t ^ 2 * (1 - ρHat) ^ (t - 1 - i) :=
  avg_iterate_progress_lt hrun hf hr hγ0 hγ hγlip hx0 hη (fun i _ ↦ hz i) hbdd

/-- **Initial function-gap comparison (`initialgapbound0`)**: for static regularizer `r₀`,
`0 ≤ γ < μ / 2`, `r₀ x₀ ≠ ⊤`, and `IsGradDriftBdd gradf 0 t`,
`ψ_t(x₀) - ψ_t⋆ + (μHat / 4) ‖x₀ - xBar_t‖^2 ≤ 3 (ψ_0(x₀) - ψ_0⋆) + (5 / (μ - γ)) Ḡ_{0,t}^2`. -/
theorem initial_func_gap_le {μ L γ : ℝ} {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H}
    {r₀ : H → EReal} (hf : ∀ k y, IsSmoothStronglyConvex μ L (f k y) (gradf k y))
    (hr : InGamma0 r₀) (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ k x' y u, ‖gradf k x' u - gradf k y u‖ ≤ γ * ‖x' - y‖)
    {x₀ : H} (hx₀ : r₀ x₀ ≠ ⊤) {t : ℕ} (hbdd : IsGradDriftBdd gradf 0 t) :
    let μBar := μ - γ; let μHat := μ - 2 * γ
    let xBar₀ := eqPoint (f 0) r₀; let xBar_t := eqPoint (f t) r₀
    TauCeti.compositeObj (f t xBar_t) r₀ x₀ - compMinVal (f t xBar_t) r₀ +
        (μHat / 4) * ‖x₀ - xBar_t‖ ^ 2 ≤
      3 * (TauCeti.compositeObj (f 0 xBar₀) r₀ x₀ - compMinVal (f 0 xBar₀) r₀) +
        (5 / μBar) * gradDrift gradf 0 t ^ 2 := by
  intro μBar μHat xBar₀ xBar_t
  have hμ := (hf 0 0).pos_mu; have hγμ : γ < μ := by linarith
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hxBar₀_eq : xBar₀ = compMinimizer (f 0 xBar₀) r₀ :=
    eqPoint_eq_compMinimizer (hf 0) hr hγ0 hγμ (hγlip 0)
  have hxBar_t_eq : xBar_t = compMinimizer (f t xBar_t) r₀ :=
    eqPoint_eq_compMinimizer (hf t) hr hγ0 hγμ (hγlip t)
  have hxBar_t_dom : r₀ xBar_t ≠ ⊤ := by
    rw [hxBar_t_eq]; exact regularizer_compMinimizer_ne_top (hf t xBar_t) hr
  have hmin0 := compMinVal_le_compositeObj (hf 0 xBar₀) hr hxBar_t_dom
  have hgrowth0 := half_mul_norm_sub_compMinimizer_sq_le (hf 0 xBar₀) hr hx₀
  rw [← hxBar₀_eq] at hgrowth0
  have hstab : ‖xBar₀ - xBar_t‖ ≤ gradDrift gradf 0 t / μBar := (le_div_iff₀ hμBar_pos).2
    (by simpa only [mul_comm] using mul_norm_eqPoint_sub_le_gradDrift hf hr hγ0 hγμ hγlip hbdd)
  have htri : ‖x₀ - xBar_t‖ ≤ ‖x₀ - xBar₀‖ + gradDrift gradf 0 t / μBar :=
    (norm_sub_le_norm_sub_add_norm_sub x₀ xBar₀ xBar_t).trans (add_le_add le_rfl hstab)
  have hgap := (abs_le.1 (by
    have h := abs_sub_sub_sub_le_gradDrift (fun k y u ↦ (hf k y).hasLipschitzGrad.hasFDerivAt u)
      hγlip ((isGradDriftBdd_comm gradf 0 t).1 hbdd) xBar_t xBar₀ x₀ xBar_t
    rwa [gradDrift_comm, norm_sub_rev xBar_t xBar₀] at h)).2
  have hgap_val : (TauCeti.compositeObj (f t xBar_t) r₀ x₀ - compMinVal (f t xBar_t) r₀) -
      (TauCeti.compositeObj (f 0 xBar₀) r₀ x₀ - compMinVal (f 0 xBar₀) r₀) ≤
      (gradDrift gradf 0 t + γ * ‖xBar₀ - xBar_t‖) * ‖x₀ - xBar_t‖ := by
    rw [← show TauCeti.compositeObj (f t xBar_t) r₀ xBar_t = compMinVal (f t xBar_t) r₀ by
      rw [compMinVal_def, ← hxBar_t_eq]]
    simp only [TauCeti.compositeObj_def] at hmin0 ⊢; linarith
  have hlin_g : gradDrift gradf 0 t + γ * ‖xBar₀ - xBar_t‖ ≤ (μ / μBar) * gradDrift gradf 0 t := by
    have heq : gradDrift gradf 0 t + γ * (gradDrift gradf 0 t / μBar) =
        (μ / μBar) * gradDrift gradf 0 t := by dsimp only [μBar]; field_simp [hμBar_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hstab hγ0]
  have hprod_g := mul_le_mul hlin_g htri (norm_nonneg _)
    (mul_nonneg (div_nonneg hμ.le hμBar_pos.le) (gradDrift_nonneg gradf 0 t))
  have hquad := mul_le_mul (by dsimp only [μHat]; linarith : μHat / 4 ≤ μ / 4)
    (pow_le_pow_left₀ (norm_nonneg _) htri 2) (sq_nonneg _) (by positivity)
  have hyc : (3 * μ / 2) * ‖x₀ - xBar₀‖ * (gradDrift gradf 0 t / μBar) ≤
      (3 * μ / 4) * ‖x₀ - xBar₀‖ ^ 2 + (3 * μ / 4) * (gradDrift gradf 0 t / μBar) ^ 2 := by
    nlinarith [sq_nonneg (‖x₀ - xBar₀‖ - gradDrift gradf 0 t / μBar), hμ]
  have h5 : 2 * μ * (gradDrift gradf 0 t / μBar) ^ 2 ≤ (5 / μBar) * gradDrift gradf 0 t ^ 2 := by
    have hm : 2 * μ / μBar ≤ 5 := (div_le_iff₀ hμBar_pos).2 (by dsimp only [μBar]; linarith)
    have hd := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ gradDrift gradf 0 t ^ 2 / μBar)
    linarith [hd, show 2 * μ * (gradDrift gradf 0 t / μBar) ^ 2 =
      (2 * μ / μBar) * (gradDrift gradf 0 t ^ 2 / μBar) by field_simp [hμBar_pos.ne'],
      show 5 * (gradDrift gradf 0 t ^ 2 / μBar) = (5 / μBar) * gradDrift gradf 0 t ^ 2 by ring]
  linarith [hgap_val, hprod_g, hquad, hyc, hgrowth0, h5,
    show (μ / μBar) * gradDrift gradf 0 t * (‖x₀ - xBar₀‖ + gradDrift gradf 0 t / μBar) +
      (μ / 4) * (‖x₀ - xBar₀‖ + gradDrift gradf 0 t / μBar) ^ 2 = (μ / 4) * ‖x₀ - xBar₀‖ ^ 2 +
      (3 * μ / 2) * ‖x₀ - xBar₀‖ * (gradDrift gradf 0 t / μBar) +
      (5 * μ / 4) * (gradDrift gradf 0 t / μBar) ^ 2 by field_simp [hμBar_pos.ne']; ring]

/-- Exponential-quadratic estimate (`ineq:expquad`): for `0 < μHat`, `0 < η`, and `0 ≤ t`,
`exp (-μHat * η * t / 2) * μHat * t^2 ≤ 16 / (μHat * η^2)`. -/
theorem exp_neg_mul_sq_le {μHat η t : ℝ} (hμHat : 0 < μHat) (hη : 0 < η) (ht : 0 ≤ t) :
    Real.exp (-μHat * η * t / 2) * μHat * t ^ 2 ≤ 16 / (μHat * η ^ 2) := by
  let u : ℝ := μHat * η * t / 4
  have hu_sq : u ^ 2 ≤ Real.exp (μHat * η * t / 2) := by
    simpa only [← Real.exp_nat_mul, show (2 : ℕ) * u = μHat * η * t / 2 by dsimp only [u]; ring]
      using pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u) 2
  have hm := mul_le_mul_of_nonneg_left hu_sq (Real.exp_pos (-μHat * η * t / 2)).le
  rw [← Real.exp_add, show -μHat * η * t / 2 + μHat * η * t / 2 = 0 by ring, Real.exp_zero] at hm
  exact ((div_le_div_of_nonneg_right hm (by positivity : 0 ≤ μHat * η ^ 2 / 16)).trans_eq'
    (by dsimp only [u]; field_simp [hμHat.ne', hη.ne']; ring)).trans_eq (by ring)

/-- Sharper exponential-quadratic estimate (`5 * exp (-μHat * η * t / 2) * μHat * t^2 ≤
13 / (μHat * η^2)`) used in the step-decay epoch analysis. -/
theorem five_mul_exp_neg_mul_sq_le {μHat η t : ℝ} (hμHat : 0 < μHat) (hη : 0 < η) (ht : 0 ≤ t) :
    5 * Real.exp (-μHat * η * t / 2) * μHat * t ^ 2 ≤ 13 / (μHat * η ^ 2) := by
  set u : ℝ := μHat * η * t / 4
  have hu_le : u ≤ Real.exp u / Real.exp 1 := by
    rw [← Real.exp_sub]; linarith [Real.add_one_le_exp (u - 1)]
  have hu_sq : u ^ 2 ≤ Real.exp (μHat * η * t / 2) / Real.exp 2 :=
    (pow_le_pow_left₀ (by positivity) hu_le 2).trans_eq <| by
      rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; dsimp only [u]; ring_nf
  have hm := mul_le_mul_of_nonneg_left hu_sq (Real.exp_pos (-μHat * η * t / 2)).le
  rw [mul_div_assoc', ← Real.exp_add, show -μHat * η * t / 2 + μHat * η * t / 2 = 0 by ring,
    Real.exp_zero] at hm
  have he2 : (7.29 : ℝ) ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num)
      (lt_trans (by norm_num) Real.exp_one_gt_d9 : (2.7 : ℝ) < Real.exp 1).le 2
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at h; linarith
  have hfin : 80 / (Real.exp 2 * (μHat * η ^ 2)) ≤ 13 / (μHat * η ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos (Real.exp_pos 2) (by positivity)) (by positivity)]
    nlinarith [mul_pos hμHat (sq_pos_of_pos hη)]
  exact ((div_le_div_of_nonneg_right hm (by positivity : 0 ≤ μHat * η ^ 2 / 80)).trans_eq'
    (by dsimp only [u]; field_simp [hμHat.ne', hη.ne']; ring)).trans ((by ring :
      (1 / Real.exp 2) / (μHat * η ^ 2 / 80) = 80 / (Real.exp 2 * (μHat * η ^ 2))).le.trans hfin)

end PointwiseValueTracking

/-! ### Expected Function Gap (`cor2` & `thm:exp_gap_dec`) -/

section ExpectedValueTracking

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma sum_range_one_sub_pow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (t : ℕ) :
    ∑ i ∈ Finset.range t, (1 - r) ^ (t - 1 - i) ≤ 1 / r := by
  rw [Finset.sum_range_reflect (fun k ↦ (1 - r) ^ k) t]
  have hid : ∀ n : ℕ, r * (∑ k ∈ Finset.range n, (1 - r) ^ k) + (1 - r) ^ n = 1 := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, pow_succ']; linarith
  exact (le_div_iff₀' hr0).2 (by linarith [hid t, pow_nonneg (sub_nonneg.2 hr1) t])

private lemma sum_range_sub_sq_mul_one_sub_pow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (t : ℕ) :
    ∑ i ∈ Finset.range t, ((t : ℝ) - (i : ℝ)) ^ 2 * (1 - r) ^ (t - 1 - i) ≤ (2 - r) / r ^ 3 := by
  have hcongr : ∑ i ∈ Finset.range t, ((t : ℝ) - (i : ℝ)) ^ 2 * (1 - r) ^ (t - 1 - i) =
      ∑ i ∈ Finset.range t, (((t - 1 - i : ℕ) : ℝ) + 1) ^ 2 * (1 - r) ^ (t - 1 - i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hR : ((t - 1 - i : ℕ) : ℝ) + 1 + (i : ℝ) = (t : ℝ) := by
        exact_mod_cast (by have := Finset.mem_range.1 hi; omega : t - 1 - i + 1 + i = t)
      rw [show ((t - 1 - i : ℕ) : ℝ) + 1 = (t : ℝ) - (i : ℝ) by linarith]
  rw [hcongr, Finset.sum_range_reflect (fun k ↦ ((k : ℝ) + 1) ^ 2 * (1 - r) ^ k) t]
  have hid : ∀ n : ℕ, r ^ 3 * (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 * (1 - r) ^ k) +
      (1 - r) ^ n * (2 - r + 2 * r * (n : ℝ) + r ^ 2 * (n : ℝ) ^ 2) = 2 - r := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ (1 - r), mul_add]
      linarith [show r ^ 3 * (((n : ℝ) + 1) ^ 2 * (1 - r) ^ n) + (1 - r) ^ n * (1 - r) * (2 - r +
        2 * r * ((n : ℝ) + 1) + r ^ 2 * ((n : ℝ) + 1) ^ 2) = (1 - r) ^ n * (2 - r +
        2 * r * (n : ℝ) + r ^ 2 * (n : ℝ) ^ 2) by ring]
  have h2r : 0 ≤ 2 - r := by linarith
  have htail : 0 ≤ (1 - r) ^ t * (2 - r + 2 * r * (t : ℝ) + r ^ 2 * (t : ℝ) ^ 2) :=
    mul_nonneg (pow_nonneg (sub_nonneg.2 hr1) t) (by positivity)
  exact (le_div_iff₀' (pow_pos hr0 3)).2 (by linarith [hid t])

/-- Second-moment bound `𝔼[‖xBar_t - xBar_{t+1}‖^2] ≤ ΔBar^2` from quadratic gradient-drift
control for a static regularizer `r₀`. -/
theorem integrable_xBar_drift_sq {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {μ L γ μHat ΔBar : ℝ} {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r₀ : H → EReal} {xBar : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hμHat_pos : 0 < μHat) (hμHat : μHat ≤ μ - γ) (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀)
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hbdd : ∀ ω i t, i < t → IsGradDriftBdd (gradf ω) i t)
    (hdrift : ∀ i t, i < t → Integrable (fun ω ↦ gradDrift (gradf ω) i t ^ 2) P ∧
      ∫ ω, gradDrift (gradf ω) i t ^ 2 ∂P ≤ (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2) (t : ℕ) :
    Integrable (fun ω ↦ ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) P ∧
      ∫ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ∂P ≤ ΔBar ^ 2 := by
  rcases hdrift t (t + 1) t.lt_succ_self with ⟨hG_int, hG_bd⟩
  have hpt : ∀ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ≤
      gradDrift (gradf ω) t (t + 1) ^ 2 / μHat ^ 2 := fun ω ↦ by
    have h1 := mul_norm_eqPoint_sub_le_gradDrift (hf ω) hr hγ0 hγμ (hγ ω)
      (hbdd ω t (t + 1) t.lt_succ_self)
    rw [← hxBar t ω, ← hxBar (t + 1) ω] at h1
    have hm : μHat * ‖xBar t ω - xBar (t + 1) ω‖ ≤ gradDrift (gradf ω) t (t + 1) := by
      simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hμHat (norm_nonneg _)).trans h1
    simpa only [div_pow] using pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' hμHat_pos).2 hm) 2
  have hint : Integrable (fun ω ↦ ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) P :=
    (hG_int.div_const (μHat ^ 2)).mono' ((((hxBar_meas t).mono (ℱ.le t)).sub
      ((hxBar_meas (t + 1)).mono (ℱ.le (t + 1)))).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hmono : ∫ ω, ‖xBar t ω - xBar (t + 1) ω‖ ^ 2 ∂P ≤
      (∫ ω, gradDrift (gradf ω) t (t + 1) ^ 2 ∂P) / μHat ^ 2 := by
    rw [← integral_div]; exact integral_mono hint (hG_int.div_const _) hpt
  exact ⟨hint, (hmono.trans (div_le_div_of_nonneg_right hG_bd (sq_nonneg _))).trans_eq
    (by push_cast; field_simp [hμHat_pos.ne']; ring)⟩

private lemma hasBoundedSecondMoments_of_hasFuncGap {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {μ L γ μHat ΔBar σ : ℝ} {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r₀ : H → EReal} {xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hμHat : μHat ≤ μ - γ) (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀)
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (h : HasFuncGapSecondMoments P gradf z xBar μHat ΔBar σ) :
    HasBoundedSecondMoments P xBar z ΔBar σ :=
  ⟨h.2.1, h.2.2.1, fun t ↦ by
    have h0 := integrable_xBar_drift_sq hf hr hγ0 hγμ hγ h.1 hμHat hxBar hxBar_meas h.2.2.2.1
      (fun i s his ↦ ⟨(h.2.2.2.2.2 i s his).1, (h.2.2.2.2.2 i s his).2.1⟩) t
    exact ⟨h0.1, h0.2, (h.2.2.2.2.1 t).1, (h.2.2.2.2.1 t).2⟩⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Inductive `L²(P)` propagation for an adapted sequence `xBar` with integrable one-step squared
increments. -/
theorem memLp_two_xBar_of_meas {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {xBar : ℕ → Ω → H}
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hdrift : ∀ t, Integrable (fun ω ↦ ‖xBar t ω - xBar (t + 1) ω‖ ^ 2) P)
    (hxBar0 : MemLp (xBar 0) 2 P) (t : ℕ) : MemLp (xBar t) 2 P := by
  induction t with | zero => exact hxBar0 | succ t ih =>
    rw [show xBar (t + 1) = fun ω ↦ xBar t ω - (xBar t ω - xBar (t + 1) ω) by ext ω; abel]
    exact ih.sub ((memLp_two_iff_integrable_sq_norm ((((hxBar_meas t).mono (ℱ.le t)).sub
      ((hxBar_meas (t + 1)).mono (ℱ.le (t + 1)))).aestronglyMeasurable)).2 (hdrift t))

private lemma memLp_two_sub_eqPoint_of_memLp {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {μ L γ ΔBar σ : ℝ} {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r₀ : H → EReal} {η : ℕ → ℝ} {x g xBar z : ℕ → Ω → H} {T : ℕ}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀)
    (hrun : ∀ ω, IsPSGRun (fun _ ↦ r₀) η (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hx_meas : ∀ t ≤ T, StronglyMeasurable[ℱ t] (x t))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t)) (hz_md : IsMartingaleDifference z ℱ P)
    (hx0_L2 : MemLp (x 0) 2 P) (hxBar0_L2 : MemLp (xBar 0) 2 P)
    (hz_eq : ∀ t < T, ∀ ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xBar z ΔBar σ) :
    ∀ t ≤ T, MemLp (fun ω ↦ x t ω - xBar t ω) 2 P := by
  intro t ht; induction t with | zero => exact hx0_L2.sub hxBar0_L2 | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have hmeas : AEStronglyMeasurable (fun ω ↦ x (t + 1) ω - xBar (t + 1) ω) P :=
      (((hx_meas (t + 1) ht).mono (ℱ.le (t + 1))).sub
        ((hxBar_meas (t + 1)).mono (ℱ.le (t + 1)))).aestronglyMeasurable
    have hz_L2 : MemLp (z t) 2 P := (memLp_two_iff_integrable_sq_norm
      (((hz_md.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).aestronglyMeasurable)).2
      (hmom.integrable_noise_sq t)
    have hdrift_L2 : MemLp (fun ω ↦ xBar t ω - xBar (t + 1) ω) 2 P :=
      (memLp_two_iff_integrable_sq_norm ((((hxBar_meas t).mono (ℱ.le t)).sub
        ((hxBar_meas (t + 1)).mono (ℱ.le (t + 1)))).aestronglyMeasurable)).2
        (hmom.integrable_drift_sq t)
    set c := 1 + η t * (γ + L)
    have hbd : ∀ ω, ‖x (t + 1) ω - xBar (t + 1) ω‖ ≤
        c * ‖x t ω - xBar t ω‖ + η t * ‖z t ω‖ + ‖xBar t ω - xBar (t + 1) ω‖ := fun ω ↦ by
      have hη_pos := (hrun ω).pos_step t; have hτ_pos := Real.toNNReal_pos.2 hη_pos
      have hxBar_eq : xBar t ω = compMinimizer (f ω t (xBar t ω)) r₀ := by
        simpa only [hxBar t ω] using eqPoint_eq_compMinimizer (hf ω t) hr hγ0 hγμ (hγ ω t)
      have hsubdiff := neg_grad_compMinimizer_mem_subdifferential (hf ω t (xBar t ω)) hr
      rw [← hxBar_eq] at hsubdiff
      have hxBar_prox : xBar t ω = TauCeti.proximalMap r₀ (Real.toNNReal (η t))
          (xBar t ω - η t • gradf ω t (xBar t ω) (xBar t ω)) := by
        rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_of_inGamma0 hr)
          hr.convex_epigraph hr.lowerSemicontinuous hτ_pos,
          TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_of_inGamma0 hr)
          hr.convex_epigraph hτ_pos, Real.coe_toNNReal (η t) hη_pos.le]
        rwa [show (η t)⁻¹ • ((xBar t ω - η t • gradf ω t (xBar t ω) (xBar t ω)) - xBar t ω) =
          -gradf ω t (xBar t ω) (xBar t ω) by
          rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul]]
      have hprox := (TauCeti.lipschitzWith_proximalMap (isProper_of_inGamma0 hr) hr.convex_epigraph
        hr.lowerSemicontinuous hτ_pos).norm_sub_le (x t ω - η t • g t ω)
        (xBar t ω - η t • gradf ω t (xBar t ω) (xBar t ω))
      rw [NNReal.coe_one, one_mul, ← (hrun ω).eq_proximalMap t, ← hxBar_prox, show
        (x t ω - η t • g t ω) - (xBar t ω - η t • gradf ω t (xBar t ω) (xBar t ω)) =
          (x t ω - xBar t ω) - η t • (gradf ω t (x t ω) (x t ω) - gradf ω t (xBar t ω) (x t ω)) -
          η t • (gradf ω t (xBar t ω) (x t ω) - gradf ω t (xBar t ω) (xBar t ω)) + η t • z t ω by
          rw [hz_eq t ht_lt ω]; simp only [smul_sub]; abel] at hprox
      have h1 := hprox.trans ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
      simp only [norm_smul, Real.norm_of_nonneg hη_pos.le] at h1
      have htri : ‖x (t + 1) ω - xBar t ω‖ ≤ ‖x t ω - xBar t ω‖ + η t * (γ * ‖x t ω - xBar t ω‖)
          + η t * (L * ‖x t ω - xBar t ω‖) + η t * ‖z t ω‖ :=
        by nlinarith [h1, hγ ω t (x t ω) (xBar t ω) (x t ω),
          (hf ω t (xBar t ω)).hasLipschitzGrad.lipschitz (x t ω) (xBar t ω), hη_pos]
      linarith [htri, norm_sub_le_norm_sub_add_norm_sub (x (t + 1) ω) (xBar t ω) (xBar (t + 1) ω),
        show c * ‖x t ω - xBar t ω‖ = ‖x t ω - xBar t ω‖ + η t * (γ * ‖x t ω - xBar t ω‖) +
          η t * (L * ‖x t ω - xBar t ω‖) by simp only [c]; ring]
    exact ((((ih ht_lt.le).norm.const_mul c).add (hz_L2.norm.const_mul (η t))).add
      hdrift_L2.norm).mono' hmeas (Eventually.of_forall hbd)

/-- Range and lower-bound properties of the averaging weight `ρHat = μHat * η / (2 - μ * η)`
for `0 < μ ≤ L`, `0 < μHat ≤ μ`, and `0 < η ≤ 1 / (2 * L)`. -/
theorem rhoHat_props {μ L μHat η : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hμHat : 0 < μHat) (hμHat_le : μHat ≤ μ) (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L)) :
    let ρHat := μHat * η / (2 - μ * η)
    0 < 2 - μ * η ∧ 0 < ρHat ∧ ρHat < 1 ∧ 0 ≤ 1 - ρHat ∧ μHat * η / 2 ≤ ρHat := by
  intro ρHat
  have hLη : L * η ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hη hL.le).trans_eq (by field_simp [hL.ne'])
  have hμη : μ * η ≤ 1 / 2 := by nlinarith
  have hden : 0 < 2 - μ * η := by linarith
  have hρ1 : ρHat < 1 := (div_lt_one hden).2 (by nlinarith)
  refine ⟨hden, div_pos (mul_pos hμHat hη_pos) hden, hρ1, sub_nonneg.2 hρ1.le, ?_⟩
  rw [div_le_div_iff₀ two_pos hden]; nlinarith [mul_pos hμHat hη_pos, mul_nonneg hμ.le hη_pos.le]

private lemma tendsto_one_sub_pow_mul_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Tendsto (fun t : ℕ ↦ (1 - r) ^ t * (t : ℝ) ^ 2) atTop (𝓝 0) := by
  have h0 : ∀ᶠ t : ℕ in atTop,
      (0 : ℝ) ≤ (1 - r) ^ t * (t : ℝ) ^ 2 ∧ (1 - r) ^ t * (t : ℝ) ^ 2 ≤ (27 / r ^ 3) / (t : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have h1r : (1 - r) ^ t ≤ Real.exp (-r * (t : ℝ)) := by
      simpa only [← Real.exp_nat_mul, mul_comm (t : ℝ) (-r)] using pow_le_pow_left₀
        (sub_nonneg.2 hr1) (by linarith [Real.add_one_le_exp (-r)] : 1 - r ≤ Real.exp (-r)) t
    let w : ℝ := r * (t : ℝ) / 3
    have hwc : w ^ 3 ≤ Real.exp (r * (t : ℝ)) := by
      simpa only [← Real.exp_nat_mul, show (3 : ℕ) * w = r * (t : ℝ) by dsimp only [w]; ring] using
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp w] : w ≤ Real.exp w) 3
    have hmul := mul_le_mul_of_nonneg_left hwc (Real.exp_pos (-r * (t : ℝ))).le
    rw [← Real.exp_add, show -r * (t : ℝ) + r * (t : ℝ) = 0 by ring, Real.exp_zero] at hmul
    refine ⟨by positivity, (mul_le_mul_of_nonneg_right h1r (sq_nonneg _)).trans
      (((mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (27 / r ^ 3) / (t : ℝ))).trans_eq
      (one_mul _)).trans_eq' (by dsimp only [w]; field_simp [hr0.ne', ht_pos.ne']; ring))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (h0.mono fun _ h ↦ h.1) (h0.mono fun _ h ↦ h.2)

/-- Expected function-gap tracking at a fixed horizon `t` without assuming `ℱ 0 = ⊥`, assuming
only `x 0, xBar 0 ∈ L²(P)` (`cor2` at horizon `t`). -/
theorem expected_func_gap_memLp_at [Nontrivial H] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal} {x g xhat xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀) (hrun : ∀ ω, IsAvgPSGRun (μ - 2 * γ) μ
      (fun _ ↦ r₀) (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (t : ℕ) (hx_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (x s))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t)) (hz_md : IsMartingaleDifference z ℱ P)
    (hx0_L2 : MemLp (x 0) 2 P) (hxBar0_L2 : MemLp (xBar 0) 2 P)
    (hz_eq : ∀ s < t, ∀ ω, z s ω = gradf ω s (x s ω) (x s ω) - g s ω)
    (hgap : HasFuncGapSecondMoments P gradf z xBar (μ - 2 * γ) ΔBar σ)
    (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L))
    (hInt0 : Integrable (fun ω ↦
      TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀) P)
    (hMeas_x0 : AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) - compMinVal (f ω t (xBar t ω)) r₀) P)
    (hMeas_xhat : AEMeasurable (fun ω ↦ TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
      compMinVal (f ω t (xBar t ω)) r₀) P) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    Integrable (fun ω ↦ TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
      compMinVal (f ω t (xBar t ω)) r₀) P ∧
    Integrable (fun ω ↦ TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
      compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) P ∧
    (∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) ∂P ≤
      (1 - ρHat) ^ t * ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
        compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) ∂P +
        η * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2)) ∧
    (∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
        compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) ∂P ≤
      3 * ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P + 5 * μHat * ΔBar ^ 2 * (t : ℝ) ^ 2) ∧
    (∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) ∂P ≤
      3 * (1 - ρHat) ^ t * ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P + η * σ ^ 2 + 88 * ΔBar ^ 2 / (μHat * η ^ 2)) := by
  intro μHat ρHat; rcases hgap with ⟨hμHat_pos, hΔ_pos, hσ_pos, hbdd, hnoise, hdrift⟩
  by_cases hΩ : IsEmpty Ω
  · have hP0 : P = 0 := Measure.eq_zero_of_isEmpty P
    refine ⟨by rw [hP0]; exact integrable_zero_measure, by rw [hP0]; exact integrable_zero_measure,
      ?_, ?_, ?_⟩ <;> simp only [integral_of_isEmpty, mul_zero, zero_add] <;> positivity
  · obtain ⟨ω₀⟩ := not_isEmpty_iff.1 hΩ
    have hμ := (hf ω₀ 0 0).pos_mu; have hL := (hf ω₀ 0 0).pos_L; have hγμ : γ < μ := by linarith
    obtain ⟨hden_pos, hρHat_pos, hρHat_lt1, h1ρ_nn, hρ_ge⟩ :=
      rhoHat_props hμ hL (hf ω₀ 0 0).mu_le_L hμHat_pos (by linarith) hη_pos hη
    have hmom := hasBoundedSecondMoments_of_hasFuncGap hf hr hγ0 hγμ hγlip
      (by linarith : μ - 2 * γ ≤ μ - γ) hxBar hxBar_meas
      ⟨hμHat_pos, hΔ_pos, hσ_pos, hbdd, hnoise, hdrift⟩
    have hsub_L2 := memLp_two_sub_eqPoint_of_memLp hf hr hγ0 hγμ hγlip hxBar
      (fun ω ↦ (hrun ω).isPSGRun) hx_meas hxBar_meas hz_md hx0_L2 hxBar0_L2 hz_eq hmom
    have hxBar_L2 := memLp_two_xBar_of_meas hxBar_meas hmom.integrable_drift_sq hxBar0_L2
    have hx_L2 : ∀ k ≤ t, MemLp (x k) 2 P := fun k hk ↦ by
      rw [show x k = fun ω ↦ (x k ω - xBar k ω) + xBar k ω by ext ω; abel]
      exact (hsub_L2 k hk).add (hxBar_L2 k)
    let g0 : Ω → ℝ := fun ω ↦
      TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀
    let gT0 : Ω → ℝ := fun ω ↦
      TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) - compMinVal (f ω t (xBar t ω)) r₀
    let gThat : Ω → ℝ := fun ω ↦
      TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) - compMinVal (f ω t (xBar t ω)) r₀
    let gInit : Ω → ℝ := fun ω ↦ gT0 ω + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2
    have ⟨hG0t_int, hG0t_bd⟩ : Integrable (fun ω ↦ gradDrift (gradf ω) 0 t ^ 2) P ∧
        ∫ ω, gradDrift (gradf ω) 0 t ^ 2 ∂P ≤ (μHat * ΔBar * (t : ℝ)) ^ 2 := by
      rcases eq_or_ne t 0 with rfl | h; · simp [gradDrift_self]
      · exact ⟨(hdrift 0 t (Nat.pos_of_ne_zero h)).1, by
          simpa only [Nat.cast_zero, sub_zero] using (hdrift 0 t (Nat.pos_of_ne_zero h)).2.1⟩
    have hinit_pt : ∀ ω, gInit ω ≤ 3 * g0 ω + (5 / (μ - γ)) * gradDrift (gradf ω) 0 t ^ 2 :=
      fun ω ↦ by
      have hb : IsGradDriftBdd (gradf ω) 0 t := by
        rcases eq_or_ne t 0 with rfl | h; · exact isGradDriftBdd_self _ 0
        · exact hbdd ω 0 t (Nat.pos_of_ne_zero h)
      simpa only [gInit, gT0, g0, ← hxBar 0 ω, ← hxBar t ω] using
        initial_func_gap_le (hf ω) hr hγ0 hγ (hγlip ω) (hx0_dom ω) hb
    have hrhs_init := (hInt0.const_mul 3).add (hG0t_int.const_mul (5 / (μ - γ)))
    have hinit_sum_int : Integrable gInit P := hrhs_init.mono' (hMeas_x0.aestronglyMeasurable.add
      (((hx0_L2.sub (hxBar_L2 t)).integrable_norm_pow (by norm_num)).const_mul
        (μHat / 4)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 (compMinVal_le_compositeObj
        (hf ω t (xBar t ω)) hr (hx0_dom ω))) (by positivity))]; exact hinit_pt ω)
    have hbound_b : ∫ ω, gInit ω ∂P ≤ 3 * ∫ ω, g0 ω ∂P + 5 * μHat * ΔBar ^ 2 * (t : ℝ) ^ 2 := by
      have hmono := integral_mono hinit_sum_int hrhs_init hinit_pt
      simp only [Pi.add_apply] at hmono
      rw [integral_add (hInt0.const_mul 3) (hG0t_int.const_mul _), integral_const_mul,
        integral_const_mul] at hmono
      have hμBar_pos : 0 < μ - γ := sub_pos.2 hγμ
      have h5 : (5 / (μ - γ)) * ∫ ω, gradDrift (gradf ω) 0 t ^ 2 ∂P ≤
          5 * μHat * ΔBar ^ 2 * (t : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left hG0t_bd (by positivity)).trans <| by
          rw [show (5 / (μ - γ)) * (μHat * ΔBar * (t : ℝ)) ^ 2 =
            (μHat / (μ - γ)) * (5 * μHat * ΔBar ^ 2 * (t : ℝ) ^ 2) by field_simp [hμBar_pos.ne']]
          exact (mul_le_mul_of_nonneg_right ((div_le_one hμBar_pos).2
            (by dsimp only [μHat]; linarith)) (by positivity)).trans_eq (one_mul _)
      linarith only [hmono, h5]
    have hz_L2 : ∀ i, MemLp (z i) 2 P := fun i ↦ (memLp_two_iff_integrable_sq_norm
      (((hz_md.stronglyMeasurable_succ i).mono (ℱ.le (i + 1))).aestronglyMeasurable)).2 (hnoise i).1
    have hcross_int : ∀ i < t, Integrable (fun ω ↦ ⟪z i ω, x i ω - xBar t ω⟫_ℝ) P := fun i hit ↦
      ((hz_md.integrable_inner_right (hz_L2 i) (hx_L2 i hit.le)).sub
        (hdrift i t hit).2.2.1).congr (Eventually.of_forall fun ω ↦ (inner_sub_right _ _ _).symm)
    let crossSum : Ω → ℝ := fun ω ↦
      ρHat * ∑ i ∈ Finset.range t, ⟪z i ω, x i ω - xBar t ω⟫_ℝ * (1 - ρHat) ^ (t - 1 - i)
    let noiseSum : Ω → ℝ := fun ω ↦
      ρHat * η * ∑ i ∈ Finset.range t, ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (t - 1 - i)
    let driftSum : Ω → ℝ := fun ω ↦ (ρHat / μHat) *
      ∑ i ∈ Finset.range t, gradDrift (gradf ω) i t ^ 2 * (1 - ρHat) ^ (t - 1 - i)
    let initTerm : Ω → ℝ := fun ω ↦ (1 - ρHat) ^ t * gInit ω
    let rhsFun : Ω → ℝ := fun ω ↦ initTerm ω + crossSum ω + noiseSum ω + driftSum ω
    have hi_int : Integrable initTerm P := hinit_sum_int.const_mul _
    have hc_int : Integrable crossSum P := (integrable_finsetSum _ fun i hi ↦
      (hcross_int i (Finset.mem_range.1 hi)).mul_const _).const_mul _
    have hn_int : Integrable noiseSum P := (integrable_finsetSum _ fun i hi ↦
      (hnoise i).1.mul_const _).const_mul _
    have hd_int : Integrable driftSum P := (integrable_finsetSum _ fun i hi ↦
      (hdrift i t (Finset.mem_range.1 hi)).1.mul_const _).const_mul _
    have h12 : Integrable (fun ω ↦ initTerm ω + crossSum ω) P := hi_int.add hc_int
    have h123 : Integrable (fun ω ↦ initTerm ω + crossSum ω + noiseSum ω) P := h12.add hn_int
    have hrhs_int : Integrable rhsFun P := h123.add hd_int
    have hpt_prog : ∀ ω, gThat ω ≤ rhsFun ω := fun ω ↦ by
      simpa only [gThat, gInit, gT0, ← hxBar t ω, rhsFun, initTerm, crossSum, noiseSum,
        driftSum] using avg_iterate_progress_lt (hrun ω) (hf ω) hr hγ0 hγ (hγlip ω) (hx0_dom ω) hη
        (fun i hi ↦ hz_eq i hi ω) (fun i hi ↦ hbdd ω i t hi)
    have hxhat_int : Integrable gThat P := hrhs_int.mono' hMeas_xhat.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.2 (compMinVal_le_compositeObj (hf ω t (xBar t ω)) hr
          ((hrun ω).r_xhat_ne_top (hf ω t (xBar t ω)) hr hγ0 hγ hη (hx0_dom ω) t)))]
        exact hpt_prog ω)
    have hcross0 : ∫ ω, crossSum ω ∂P = 0 := by
      simp only [crossSum]; rw [integral_const_mul, integral_finsetSum _ fun i hi ↦
        (hcross_int i (Finset.mem_range.1 hi)).mul_const _, Finset.sum_eq_zero fun i hi ↦ by
        have hit := Finset.mem_range.1 hi
        rw [integral_mul_const, show ∫ ω, ⟪z i ω, x i ω - xBar t ω⟫_ℝ ∂P = 0 by
          simp_rw [inner_sub_right]
          rw [integral_sub (hz_md.integrable_inner_right (hz_L2 i) (hx_L2 i hit.le))
            (hdrift i t hit).2.2.1, hz_md.integral_inner_right_eq_zero (hx_meas i hit.le)
            (hz_L2 i) (hx_L2 i hit.le), (hdrift i t hit).2.2.2, sub_zero], zero_mul], mul_zero]
    have hnoise_le : ∫ ω, noiseSum ω ∂P ≤ η * σ ^ 2 := by
      simp only [noiseSum]; rw [integral_const_mul,
        integral_finsetSum _ fun i hi ↦ (hnoise i).1.mul_const _]
      have hsum : ∑ i ∈ Finset.range t, ∫ ω, ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (t - 1 - i) ∂P ≤
          σ ^ 2 * ∑ i ∈ Finset.range t, (1 - ρHat) ^ (t - 1 - i) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (hnoise i).2 (pow_nonneg h1ρ_nn _)
      exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
        (sum_range_one_sub_pow_le hρHat_pos hρHat_lt1.le t) (sq_nonneg σ)))
        (mul_nonneg hρHat_pos.le hη_pos.le)).trans_eq (by field_simp [hρHat_pos.ne'])
    have hdrift_le : ∫ ω, driftSum ω ∂P ≤ 8 * ΔBar ^ 2 / (μHat * η ^ 2) := by
      have hsum : ∑ i ∈ Finset.range t,
            ∫ ω, gradDrift (gradf ω) i t ^ 2 * (1 - ρHat) ^ (t - 1 - i) ∂P ≤
          (μHat * ΔBar) ^ 2 *
            ∑ i ∈ Finset.range t, ((t : ℝ) - (i : ℝ)) ^ 2 * (1 - ρHat) ^ (t - 1 - i) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [integral_mul_const]
        linarith only [mul_le_mul_of_nonneg_right (hdrift i t (Finset.mem_range.1 hi)).2.1
          (pow_nonneg h1ρ_nn (t - 1 - i)), show (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2 =
          (μHat * ΔBar) ^ 2 * ((t : ℝ) - (i : ℝ)) ^ 2 by ring]
      have h8 : (2 - ρHat) * (2 - μ * η) ^ 2 ≤ 8 := by
        have h2 : (2 - μ * η) ^ 2 ≤ 4 := by nlinarith [hden_pos, mul_nonneg hμ.le hη_pos.le]
        nlinarith [show 2 - ρHat ≤ 2 by linarith [hρHat_pos], h2]
      have hdrift_eq : ∫ ω, driftSum ω ∂P = (ρHat / μHat) * ∑ i ∈ Finset.range t,
          ∫ ω, gradDrift (gradf ω) i t ^ 2 * (1 - ρHat) ^ (t - 1 - i) ∂P := by
        simp only [driftSum]; rw [integral_const_mul,
          integral_finsetSum _ fun i hi ↦ (hdrift i t (Finset.mem_range.1 hi)).1.mul_const _]
      have hprod : (ρHat / μHat) * ((μHat * ΔBar) ^ 2 * ((2 - ρHat) / ρHat ^ 3)) =
          (2 - ρHat) * (2 - μ * η) ^ 2 * (ΔBar ^ 2 / (μHat * η ^ 2)) := by
        dsimp only [ρHat]; field_simp [hμHat_pos.ne', hη_pos.ne', hden_pos.ne']
      exact hdrift_eq.le.trans <| ((mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
        (sum_range_sub_sq_mul_one_sub_pow_le hρHat_pos hρHat_lt1.le t) (sq_nonneg _)))
        (div_nonneg hρHat_pos.le hμHat_pos.le)).trans_eq hprod).trans
        ((mul_le_mul_of_nonneg_right h8 (by positivity)).trans_eq (by ring))
    have hbound_a : ∫ ω, gThat ω ∂P ≤ (1 - ρHat) ^ t * ∫ ω, gInit ω ∂P +
          η * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) := by
      have hsplit : ∫ ω, rhsFun ω ∂P = (1 - ρHat) ^ t * ∫ ω, gInit ω ∂P +
          ∫ ω, crossSum ω ∂P + ∫ ω, noiseSum ω ∂P + ∫ ω, driftSum ω ∂P := by
        simp only [rhsFun]
        rw [integral_add h123 hd_int, integral_add h12 hn_int, integral_add hi_int hc_int]
        simp only [initTerm, integral_const_mul]
      linarith only [integral_mono hxhat_int hrhs_int hpt_prog, hsplit, hcross0, hnoise_le,
        hdrift_le]
    have hbound_c : ∫ ω, gThat ω ∂P ≤
        3 * (1 - ρHat) ^ t * ∫ ω, g0 ω ∂P + η * σ ^ 2 + 88 * ΔBar ^ 2 / (μHat * η ^ 2) := by
      have h1ρ_exp : (1 - ρHat) ^ t ≤ Real.exp (-μHat * η * (t : ℝ) / 2) := by
        have h1 : 1 - ρHat ≤ Real.exp (-μHat * η / 2) := by
          dsimp only [ρHat, μHat] at *; linarith [hρ_ge, Real.add_one_le_exp (-(μ - 2 * γ) * η / 2)]
        simpa only [← Real.exp_nat_mul, show (t : ℝ) * (-μHat * η / 2) =
          -μHat * η * (t : ℝ) / 2 by ring] using pow_le_pow_left₀ h1ρ_nn h1 t
      have hquad : (1 - ρHat) ^ t * (5 * μHat * ΔBar ^ 2 * (t : ℝ) ^ 2) ≤
          80 * ΔBar ^ 2 / (μHat * η ^ 2) :=
        (mul_le_mul_of_nonneg_right h1ρ_exp (by positivity)).trans ((mul_le_mul_of_nonneg_left
          (exp_neg_mul_sq_le hμHat_pos hη_pos (Nat.cast_nonneg t))
          (by positivity : 0 ≤ 5 * ΔBar ^ 2)).trans_eq' (by ring) |>.trans_eq (by ring))
      have hm_ab := mul_le_mul_of_nonneg_left hbound_b (pow_nonneg h1ρ_nn t)
      rw [mul_add, ← mul_assoc, mul_comm ((1 - ρHat) ^ t) 3] at hm_ab
      linarith only [hbound_a, hm_ab, hquad, show 80 * ΔBar ^ 2 / (μHat * η ^ 2) +
        8 * ΔBar ^ 2 / (μHat * η ^ 2) = 88 * ΔBar ^ 2 / (μHat * η ^ 2) by ring]
    exact ⟨hxhat_int, hinit_sum_int, hbound_a, hbound_b, hbound_c⟩

/-- Expected function-gap tracking across all times `t` (including the `Filter.limsup` asymptotic
bound) without assuming `ℱ 0 = ⊥`, assuming `x 0, xBar 0 ∈ L²(P)` (`cor2`). -/
theorem expected_func_gap_memLp [Nontrivial H] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal} {x g xhat xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀) (hrun : ∀ ω, IsAvgPSGRun (μ - 2 * γ) μ
      (fun _ ↦ r₀) (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t)) (hz_md : IsMartingaleDifference z ℱ P)
    (hx0_L2 : MemLp (x 0) 2 P) (hxBar0_L2 : MemLp (xBar 0) 2 P)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hgap : HasFuncGapSecondMoments P gradf z xBar (μ - 2 * γ) ΔBar σ)
    (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L))
    (hInt0 : Integrable (fun ω ↦
      TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀) P)
    (hMeas_x0 : ∀ t, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) - compMinVal (f ω t (xBar t ω)) r₀) P)
    (hMeas_xhat : ∀ t, AEMeasurable (fun ω ↦ TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
      compMinVal (f ω t (xBar t ω)) r₀) P) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) ∂P ≤
      (1 - ρHat) ^ t * ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
        compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) ∂P +
        η * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2)) ∧
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
        compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) ∂P ≤
      3 * ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P + 5 * μHat * ΔBar ^ 2 * (t : ℝ) ^ 2) ∧
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) ∂P ≤
      3 * (1 - ρHat) ^ t * ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P + η * σ ^ 2 + 88 * ΔBar ^ 2 / (μHat * η ^ 2)) ∧
    Filter.limsup (fun t ↦ ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) ∂P) atTop ≤
      η * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) := by
  intro μHat ρHat
  have hall : ∀ t, _ := fun t ↦ expected_func_gap_memLp_at hf hr hγ0 hγ hγlip hxBar hrun hx0_dom t
    (fun s _ ↦ hx_meas s) hxBar_meas hz_md hx0_L2 hxBar0_L2 (fun s _ ω ↦ hz_eq s ω)
    hgap hη_pos hη hInt0 (hMeas_x0 t) (hMeas_xhat t)
  refine ⟨fun t ↦ (hall t).2.2.1, fun t ↦ (hall t).2.2.2.1, fun t ↦ (hall t).2.2.2.2, ?_⟩
  by_cases hΩ : IsEmpty Ω
  · rw [show (fun t ↦ ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
      compMinVal (f ω t (xBar t ω)) r₀) ∂P) = fun _ ↦ 0 by ext t; exact integral_of_isEmpty,
      limsup_const]; have := hgap.1; have := hgap.2.1; have := hgap.2.2.1; positivity
  · obtain ⟨ω₀⟩ := not_isEmpty_iff.1 hΩ
    obtain ⟨_, hρ_pos, hρ_lt1, h1ρ_nn, _⟩ := rhoHat_props (hf ω₀ 0 0).pos_mu (hf ω₀ 0 0).pos_L
      (hf ω₀ 0 0).mu_le_L hgap.1 (by linarith) hη_pos hη
    let D₀ : ℝ := ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
      compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P
    let C : ℝ := η * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2)
    let u : ℕ → ℝ := fun t ↦ ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
      compMinVal (f ω t (xBar t ω)) r₀) ∂P
    let v : ℕ → ℝ := fun t ↦ (1 - ρHat) ^ t * (3 * D₀ + 5 * μHat * ΔBar ^ 2 * (t : ℝ) ^ 2) + C
    have hu_le : ∀ t, u t ≤ v t := fun t ↦ (hall t).2.2.1.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hall t).2.2.2.1 (pow_nonneg h1ρ_nn t)) le_rfl) le_rfl |>.trans_eq
      (by ring))
    have hv_tends : Tendsto v atTop (𝓝 C) := by
      rw [show v = fun (t : ℕ) ↦ 3 * D₀ * (1 - ρHat) ^ t +
          5 * μHat * ΔBar ^ 2 * ((1 - ρHat) ^ t * (t : ℝ) ^ 2) + C by ext t; simp only [v]; ring]
      simpa only [mul_zero, add_zero, zero_add] using
        (((tendsto_const_nhds (x := 3 * D₀)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one h1ρ_nn
          (sub_lt_self 1 hρ_pos))).add ((tendsto_const_nhds (x := 5 * μHat * ΔBar ^ 2)).mul
          (tendsto_one_sub_pow_mul_sq hρ_pos hρ_lt1.le))).add tendsto_const_nhds
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_le atTop (x := 0)
      fun t ↦ integral_nonneg fun ω ↦ sub_nonneg.2 (compMinVal_le_compositeObj (hf ω t (xBar t ω))
        hr ((hrun ω).r_xhat_ne_top (hf ω t (xBar t ω)) hr hγ0 hγ hη (hx0_dom ω) t))
    exact (Filter.limsup_le_limsup (Eventually.of_forall hu_le) hcobdd
      hv_tends.isBoundedUnder_le).trans_eq hv_tends.limsup_eq

/-- **Expected function gap (`cor2` & `thm:exp_gap_dec`)**: under `IsStochasticFramework`
(`ℱ 0 = ⊥`), `HasFuncGapSecondMoments`, static regularizer `r₀`, `0 ≤ γ < μ / 2`, and
`0 < η ≤ 1 / (2 * L)`, both finite-time bounds and the asymptotic `Filter.limsup` bound hold. -/
theorem expected_func_gap [Nontrivial H] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal} {x g xhat xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀) (hrun : ∀ ω, IsAvgPSGRun (μ - 2 * γ) μ
      (fun _ ↦ r₀) (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hgap : HasFuncGapSecondMoments P gradf z xBar (μ - 2 * γ) ΔBar σ)
    (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L))
    (hInt0 : Integrable (fun ω ↦
      TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀) P)
    (hMeas_x0 : ∀ t, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) - compMinVal (f ω t (xBar t ω)) r₀) P)
    (hMeas_xhat : ∀ t, AEMeasurable (fun ω ↦ TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
      compMinVal (f ω t (xBar t ω)) r₀) P) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) ∂P ≤
      (1 - ρHat) ^ t * ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
        compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) ∂P +
        η * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2)) ∧
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
        compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) ∂P ≤
      3 * ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P + 5 * μHat * ΔBar ^ 2 * (t : ℝ) ^ 2) ∧
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) ∂P ≤
      3 * (1 - ρHat) ^ t * ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P + η * σ ^ 2 + 88 * ΔBar ^ 2 / (μHat * η ^ 2)) ∧
    Filter.limsup (fun t ↦ ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) ∂P) atTop ≤
      η * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) := by
  have hx0_bot := hsf.stronglyMeasurable_x 0; have hxBar0_bot := hsf.stronglyMeasurable_xBar 0
  rw [hsf.filtration_zero] at hx0_bot hxBar0_bot
  obtain ⟨c₁, hc₁⟩ := stronglyMeasurable_bot_iff.1 hx0_bot
  obtain ⟨c₂, hc₂⟩ := stronglyMeasurable_bot_iff.1 hxBar0_bot
  exact expected_func_gap_memLp hf hr hγ0 hγ hγlip hxBar hrun hx0_dom
    hsf.stronglyMeasurable_x hsf.stronglyMeasurable_xBar hsf.isMartingaleDifference
    (by rw [hc₁]; exact memLp_const c₁) (by rw [hc₂]; exact memLp_const c₂)
    hz_eq hgap hη_pos hη hInt0 hMeas_x0 hMeas_xhat

end ExpectedValueTracking

/-! ### Asymptotic Value-Tracking Error, Optimal Step Size, and Dichotomy -/

section AsymptoticGapDichotomy

/-- Asymptotic constant-step function-gap tracking objective `η * σ^2 + ΔBar^2 / (μHat * η^2)`. -/
def asympGapObj (μHat ΔBar σ η : ℝ) : ℝ := η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2)

/-- Unfolding identity for `asympGapObj`. -/
theorem asympGapObj_def (μHat ΔBar σ η : ℝ) :
    asympGapObj μHat ΔBar σ η = η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2) := rfl

/-- Relationship to `asympDistObj`: `asympGapObj = μHat * asympDistObj` for `μHat ≠ 0`. -/
theorem asympGapObj_eq_mul_asympDistObj {μHat : ℝ} (hμHat : μHat ≠ 0) (ΔBar σ η : ℝ) :
    asympGapObj μHat ΔBar σ η = μHat * asympDistObj μHat ΔBar σ η := by
  rw [asympGapObj_def, asympDistObj_def]; field_simp [hμHat]

/-- Nonnegativity of `asympGapObj` when `0 ≤ μHat` and `0 ≤ η`. -/
theorem asympGapObj_nonneg {μHat ΔBar σ η : ℝ} (hμHat : 0 ≤ μHat) (hη : 0 ≤ η) :
    0 ≤ asympGapObj μHat ΔBar σ η := by rw [asympGapObj_def]; positivity

/-- Optimal constant step size `min (1 / (2 * L)) ((2 * ΔBar^2 / (μHat * σ^2))^(1/3))`. -/
def optStepSizeGap (μHat L ΔBar σ : ℝ) : ℝ :=
  min (1 / (2 * L)) ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3))

/-- Unfolding identity for `optStepSizeGap`. -/
theorem optStepSizeGap_def (μHat L ΔBar σ : ℝ) : optStepSizeGap μHat L ΔBar σ =
    min (1 / (2 * L)) ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) := rfl

/-- Positivity of `optStepSizeGap` when `0 < μHat, L, ΔBar, σ`. -/
theorem optStepSizeGap_pos {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) : 0 < optStepSizeGap μHat L ΔBar σ :=
  optStepSizeDist_pos hμHat hL hΔ hσ

/-- `optStepSizeGap μHat L ΔBar σ ≤ 1 / (2 * L)`. -/
theorem optStepSizeGap_le_inv_two_mul (μHat L ΔBar σ : ℝ) :
    optStepSizeGap μHat L ΔBar σ ≤ 1 / (2 * L) := min_le_left _ _

/-- `optStepSizeGap` lies in `Set.Ioc 0 (1 / (2 * L))`. -/
theorem optStepSizeGap_mem_Ioc {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) : optStepSizeGap μHat L ΔBar σ ∈ Set.Ioc 0 (1 / (2 * L)) :=
  optStepSizeDist_mem_Ioc hμHat hL hΔ hσ

/-- Minimal asymptotic value-tracking error over `(0, 1 / (2 * L)]`. -/
def asympGapError (μHat L ΔBar σ : ℝ) : ℝ :=
  asympGapObj μHat ΔBar σ (optStepSizeGap μHat L ΔBar σ)

/-- Unfolding identity for `asympGapError`. -/
theorem asympGapError_def (μHat L ΔBar σ : ℝ) :
    asympGapError μHat L ΔBar σ = asympGapObj μHat ΔBar σ (optStepSizeGap μHat L ΔBar σ) := rfl

/-- Relationship to `asympDistError`: `asympGapError = μHat * asympDistError` for `μHat ≠ 0`. -/
theorem asympGapError_eq_mul_asympDistError {μHat : ℝ} (hμHat : μHat ≠ 0) (L ΔBar σ : ℝ) :
    asympGapError μHat L ΔBar σ = μHat * asympDistError μHat L ΔBar σ :=
  asympGapObj_eq_mul_asympDistObj hμHat ΔBar σ _

/-- Optimality of `optStepSizeGap` for minimizing `asympGapObj` over `Set.Ioc 0 (1 / (2 * L))`. -/
theorem asympGapError_le_asympGapObj {μHat L ΔBar σ η : ℝ} (hμHat : 0 < μHat)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hη : η ∈ Set.Ioc 0 (1 / (2 * L))) :
    asympGapError μHat L ΔBar σ ≤ asympGapObj μHat ΔBar σ η := by
  rw [asympGapError_eq_mul_asympDistError hμHat.ne', asympGapObj_eq_mul_asympDistObj hμHat.ne']
  exact mul_le_mul_of_nonneg_left (asympDistError_le_asympDistObj hμHat hΔ hσ hη) hμHat.le

/-- Low drift-to-noise regime condition `ΔBar / σ < √(μHat / (16 * L^3))`. -/
def IsLowDriftToNoiseGap (μHat L ΔBar σ : ℝ) : Prop :=
  ΔBar / σ < Real.sqrt (μHat / (16 * L ^ 3))

/-- Unfolding identity for `IsLowDriftToNoiseGap`. -/
theorem isLowDriftToNoiseGap_def (μHat L ΔBar σ : ℝ) :
    IsLowDriftToNoiseGap μHat L ΔBar σ = (ΔBar / σ < Real.sqrt (μHat / (16 * L ^ 3))) := rfl

/-- Logical characterization of `IsLowDriftToNoiseGap`. -/
@[simp, grind =] theorem isLowDriftToNoiseGap_iff {μHat L ΔBar σ : ℝ} :
    IsLowDriftToNoiseGap μHat L ΔBar σ ↔ ΔBar / σ < Real.sqrt (μHat / (16 * L ^ 3)) := Iff.rfl

/-- Equivalent cube-root step-size characterization of `IsLowDriftToNoiseGap`. -/
theorem isLowDriftToNoiseGap_iff_rpow_lt {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) : IsLowDriftToNoiseGap μHat L ΔBar σ ↔
      (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3) < 1 / (2 * L) :=
  isLowDriftToNoiseDist_iff_rpow_lt hμHat hL hΔ hσ

/-- In low drift-to-noise regime, `optStepSizeGap` equals `(2 * ΔBar^2 / (μHat * σ^2))^(1/3)`. -/
theorem optStepSizeGap_of_isLowDriftToNoiseGap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    optStepSizeGap μHat L ΔBar σ = (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3) :=
  optStepSizeDist_of_isLowDriftToNoiseDist hμHat hL hΔ hσ hlow

/-- In the low drift-to-noise regime, `optStepSizeGap < 1 / (2 * L)`. -/
theorem optStepSizeGap_lt_of_isLowDriftToNoiseGap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat)
    (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    optStepSizeGap μHat L ΔBar σ < 1 / (2 * L) :=
  optStepSizeDist_lt_of_isLowDriftToNoiseDist hμHat hL hΔ hσ hlow

/-- Exact evaluation of `asympGapObj` at `(2 * ΔBar^2 / (μHat * σ^2))^(1/3)`. -/
theorem asympGapObj_at_opt_eq {μHat ΔBar σ : ℝ} (hμHat : 0 < μHat) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    let ηStar := (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    asympGapObj μHat ΔBar σ ηStar = (27 / 4 : ℝ) ^ ((1 : ℝ) / 3) * GHat := by
  intro ηStar GHat
  rw [asympGapObj_eq_mul_asympDistObj hμHat.ne', (asympDistObj_at_opt_eq hμHat hΔ hσ).1]; ring

/-- Exact low-drift-to-noise scaling of `asympGapError`. -/
theorem asympGapError_of_isLowDriftToNoiseGap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    asympGapError μHat L ΔBar σ =
      (27 / 4 : ℝ) ^ ((1 : ℝ) / 3) * (μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)) := by
  rw [asympGapError_eq_mul_asympDistError hμHat.ne',
    asympDistError_of_isLowDriftToNoiseDist hμHat hL hΔ hσ hlow]; ring

/-- Two-sided scaling bounds in the low drift-to-noise regime: `GHat ≤ asympGapError ≤ 2 * GHat`. -/
theorem asympGapError_bounds_of_isLowDriftToNoiseGap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat)
    (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    GHat ≤ asympGapError μHat L ΔBar σ ∧ asympGapError μHat L ΔBar σ ≤ 2 * GHat := by
  intro GHat; have h := asympDistError_bounds_of_isLowDriftToNoiseDist hμHat hL hΔ hσ hlow
  dsimp only at h; rw [asympGapError_eq_mul_asympDistError hμHat.ne']
  exact ⟨mul_le_mul_of_nonneg_left h.1 hμHat.le,
    (mul_le_mul_of_nonneg_left h.2 hμHat.le).trans_eq (by ring)⟩

/-- In the high drift-to-noise regime, `optStepSizeGap` saturates at `1 / (2 * L)`. -/
theorem optStepSizeGap_of_not_isLowDriftToNoiseGap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat)
    (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hhigh : ¬ IsLowDriftToNoiseGap μHat L ΔBar σ) :
    optStepSizeGap μHat L ΔBar σ = 1 / (2 * L) :=
  optStepSizeDist_of_not_isLowDriftToNoiseDist hμHat hL hΔ hσ hhigh

/-- High drift-to-noise expression and two-sided scaling of `asympGapError`. -/
theorem asympGapError_of_not_isLowDriftToNoiseGap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat)
    (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hhigh : ¬ IsLowDriftToNoiseGap μHat L ΔBar σ) :
    asympGapError μHat L ΔBar σ = σ ^ 2 / (2 * L) + 4 * (L * ΔBar) ^ 2 / μHat ∧
      (1 / 2 : ℝ) * (σ ^ 2 / L + (L * ΔBar) ^ 2 / μHat) ≤ asympGapError μHat L ΔBar σ ∧
      asympGapError μHat L ΔBar σ ≤ 4 * (σ ^ 2 / L + (L * ΔBar) ^ 2 / μHat) := by
  have heq : asympGapError μHat L ΔBar σ = σ ^ 2 / (2 * L) + 4 * (L * ΔBar) ^ 2 / μHat := by
    rw [asympGapError_eq_mul_asympDistError hμHat.ne',
      (asympDistError_of_not_isLowDriftToNoiseDist hμHat hL hΔ hσ hhigh).1]
    field_simp [hμHat.ne', hL.ne']
  have h1 : 0 ≤ σ ^ 2 / L := by positivity
  have h2 : 0 ≤ (L * ΔBar) ^ 2 / μHat := by positivity
  refine ⟨heq, ?_, ?_⟩ <;> rw [heq] <;>
    linarith [show σ ^ 2 / (2 * L) = (1 / 2 : ℝ) * (σ ^ 2 / L) by ring,
      show 4 * (L * ΔBar) ^ 2 / μHat = 4 * ((L * ΔBar) ^ 2 / μHat) by ring]

end AsymptoticGapDichotomy

end Papers.arxiv_2108_07356
