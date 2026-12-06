module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07600.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2102_07600.Continuation

/-!
# Orbital Asymptotic Stability for `ζ = 0`

Repaired weighted initial-data perturbation norm for `ζ = 0`, Theorem 4.2 (global existence
`T_+ = ⊤`, asymptotic shock speed `σ₁_inf`, and algebraic decay bounds in `(1 + t)^(-r)` on
`[0, ∞)`), a concrete non-vacuity witness with strictly positive perturbation `0 < B < ε`, and a
counterexample demonstrating that `ε₀` and `C` in Theorem 4.2 must depend on the decay rate
`r > 0`.

## Main declarations

- `Papers.arxiv_2102_07600.zeroZetaWeightPoint`,
  `Papers.arxiv_2102_07600.zeroZetaPerturbation`,
  `Papers.arxiv_2102_07600.zeroZetaWeightPoint_nonneg`,
  `Papers.arxiv_2102_07600.zeroZetaPerturbation_nonneg`,
  `Papers.arxiv_2102_07600.zeroZetaWeightPoint_le_perturbation`: weighted initial-data
  perturbation norm `B` on `[σ₀, ∞)` for `ζ = 0`.
- `Papers.arxiv_2102_07600.zeroZeta_asymptotic_stability`,
  `Papers.arxiv_2102_07600.zeroZeta_asymptotic_stability_sSup`: repaired Theorem 4.2
  establishing `T_+ = ⊤`, asymptotic shock speed `σ₁_inf > 1`, and the four decay and spatial
  weight estimates in pointwise and `sSup` forms for all `t ∈ [0, ∞)`.
- `Papers.arxiv_2102_07600.zeroZeta_asymptotic_stability_nonvacuous`: concrete witness with
  `ζ = 0` (`StringParams.exampleZeroZeta`), `χ₀'' ≠ 0`, and `0 < B < ε`.
- `Papers.arxiv_2102_07600.zeroZeta_quantifier_order_counterexample`: standard-axioms
  counterexample proving that `∃ ε₀ > 0, ∃ C > 0` cannot precede `∀ r > 0` in Theorem 4.2.

## Source correspondence

- Repaired Theorem 4.2 and d'Alembert/characteristic decay proof:
  `LongMotionSLStrings2.tex`, Section 4.2, Theorem 4.2
  (`t:asymptotic_stability`, `eq:pertubation_g0`, `eq:asymptotic`,
  `eq:sigmainfinity_bound`–`eq:chiss_estimate`).

## Formalization Notes

- In Theorem 4.2 (`t:asymptotic_stability`), the printed statement places `∃ ε₀ > 0, ∃ C > 0`
  before the choice of decay rate `r > 0`, whereas the proof requires `C` (and in general `ε₀`)
  to depend on `r > 0` (`zeroZeta_quantifier_order_counterexample`). The repaired statement also
  explicitly includes `BddAbove` for the supremum norm `B` on `[σ₀, ∞)`, states the
  inextensible-segment tension bound on `[0, σ(t))`, and evaluates `σ'(t)` via
  `derivWithin σ (Set.Ici 0) t` so the estimates hold uniformly at `t = 0` as well as `t > 0`.
-/

namespace Papers.arxiv_2102_07600

open Filter Set Topology

public section

/-! ### 1. Weighted Perturbation Definitions -/

/-- Pointwise weighted initial-data perturbation expression at `s ∈ [σ₀, ∞)` for `ζ = 0` and
decay exponent `r > 0`. -/
noncomputable def zeroZetaWeightPoint (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r s : ℝ) : ℝ :=
  |derivWithin χ₀ (Set.Ici σ₀) s - p.τ| +
    s ^ (r + 1) * |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) s| +
    |χ₁ s - σ₁ * (p.N₁ - p.τ)| +
    s ^ (r + 1) * |derivWithin χ₁ (Set.Ici σ₀) s|

/-- Unfolding lemma for `zeroZetaWeightPoint`. -/
theorem zeroZetaWeightPoint_def (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r s : ℝ) :
    zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r s =
      |derivWithin χ₀ (Set.Ici σ₀) s - p.τ| +
        s ^ (r + 1) * |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) s| +
        |χ₁ s - σ₁ * (p.N₁ - p.τ)| +
        s ^ (r + 1) * |derivWithin χ₁ (Set.Ici σ₀) s| := (rfl)

/-- Weighted initial-data perturbation norm `B` on `[σ₀, ∞)` for `ζ = 0`. -/
noncomputable def zeroZetaPerturbation (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r : ℝ) : ℝ :=
  sSup (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀)

/-- Unfolding lemma for `zeroZetaPerturbation`. -/
theorem zeroZetaPerturbation_def (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r : ℝ) :
    zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r =
      sSup (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) := (rfl)

/-- Nonnegativity of `zeroZetaWeightPoint` for `s ≥ 0`. -/
theorem zeroZetaWeightPoint_nonneg (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r s := by
  rw [zeroZetaWeightPoint_def]
  have hpow : 0 ≤ s ^ (r + 1) := Real.rpow_nonneg hs (r + 1)
  positivity

/-- Nonnegativity of `zeroZetaPerturbation` when `0 ≤ σ₀` and the image is bounded above. -/
theorem zeroZetaPerturbation_nonneg (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (σ₁ r : ℝ)
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀)) :
    0 ≤ zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r := by
  rw [zeroZetaPerturbation_def]
  have hmem : zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r σ₀ ∈
      zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀ :=
    Set.mem_image_of_mem _ Set.self_mem_Ici
  exact le_trans (zeroZetaWeightPoint_nonneg p χ₀ χ₁ σ₀ σ₁ r hσ₀) (le_csSup hBdd hmem)

/-- Pointwise domination by `zeroZetaPerturbation` for any `s ∈ [σ₀, ∞)`. -/
theorem zeroZetaWeightPoint_le_perturbation (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    {σ₀ : ℝ} (σ₁ r : ℝ)
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    {s : ℝ} (hs : s ∈ Set.Ici σ₀) :
    zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r s ≤ zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r :=
  le_csSup hBdd (Set.mem_image_of_mem _ hs)

/-! ### 2. Initial-Data Tail Estimates and Asymptotic Shock Speed -/

private theorem weight_components_le {p : StringParams} {χ₀ χ₁ : ℝ → ℝ}
    {σ₀ σ₁ r x : ℝ} (hσ₀ : 0 ≤ σ₀)
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hx : x ∈ Set.Ici σ₀) :
    |derivWithin χ₀ (Set.Ici σ₀) x - p.τ| ≤ zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ∧
      x ^ (r + 1) * |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) x| ≤
        zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ∧
      |χ₁ x - σ₁ * (p.N₁ - p.τ)| ≤ zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ∧
      x ^ (r + 1) * |derivWithin χ₁ (Set.Ici σ₀) x| ≤
        zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ∧
      x ^ (r + 1) * (|derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) x| +
        |derivWithin χ₁ (Set.Ici σ₀) x|) ≤ zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r := by
  have hpt := zeroZetaWeightPoint_le_perturbation p χ₀ χ₁ σ₁ r hBdd hx
  rw [zeroZetaWeightPoint_def] at hpt
  have hx0 : 0 ≤ x := le_trans hσ₀ hx
  have h1 : 0 ≤ |derivWithin χ₀ (Set.Ici σ₀) x - p.τ| := abs_nonneg _
  have h2 : 0 ≤ x ^ (r + 1) * |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) x| :=
    mul_nonneg (Real.rpow_nonneg hx0 _) (abs_nonneg _)
  have h3 : 0 ≤ |χ₁ x - σ₁ * (p.N₁ - p.τ)| := abs_nonneg _
  have h4 : 0 ≤ x ^ (r + 1) * |derivWithin χ₁ (Set.Ici σ₀) x| :=
    mul_nonneg (Real.rpow_nonneg hx0 _) (abs_nonneg _)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [mul_add]; linarith

private theorem integral_rpow_neg_one_sub_r {r s M : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsM : s ≤ M) :
    ∫ x in s..M, x ^ (-r - 1) = (s ^ (-r) - M ^ (-r)) / r := by
  let F : ℝ → ℝ := fun x ↦ -(x ^ (-r)) / r
  have hderiv : ∀ x ∈ Set.uIcc s M, HasDerivAt F (x ^ (-r - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hsM] at hx
    have hx_ne : x ≠ 0 := (lt_of_lt_of_le hs hx.1).ne'
    have hd := (Real.hasDerivAt_rpow_const (p := -r) (Or.inl hx_ne)).neg.div_const r
    exact hd.congr_deriv (by field_simp [hr.ne'])
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-r - 1)) (Set.uIcc s M) := by
    rw [Set.uIcc_of_le hsM]
    exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_of_lt_of_le hs hx.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  dsimp only [F] at hftc
  rw [hftc]; ring

private theorem halfLine_tail_diff_le_zeroZeta {g : ℝ → ℝ} {σ₀ r B s M : ℝ}
    (hσ₀ : 0 < σ₀) (hr : 0 < r) (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀))
    (hbound : ∀ x ∈ Set.Ici σ₀, x ^ (r + 1) * |derivWithin g (Set.Ici σ₀) x| ≤ B)
    (hs : σ₀ ≤ s) (hsM : s ≤ M) :
    |g M - g s| ≤ (B / r) * (s ^ (-r) - M ^ (-r)) := by
  let G : ℝ → ℝ := extendHalfLineC1 g σ₀
  have hG_c1 : ContDiff ℝ 1 G := contDiff_extendHalfLineC1 hg
  have hftc : G M - G s = ∫ x in s..M, deriv G x :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((hG_c1.differentiable one_ne_zero) x).hasDerivAt)
      ((hG_c1.continuous_deriv le_rfl).intervalIntegrable s M)).symm
  dsimp only [G] at hftc
  rw [extendHalfLineC1_of_ge g (le_trans hs hsM), extendHalfLineC1_of_ge g hs] at hftc
  have hnorm_le : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioc s M →
      ‖deriv G x‖ ≤ B * x ^ (-r - 1) := by
    filter_upwards with x hx
    have hx_ge : σ₀ ≤ x := le_trans hs hx.1.le
    have hx_pos : 0 < x := lt_of_lt_of_le hσ₀ hx_ge
    rw [Real.norm_eq_abs, deriv_extendHalfLineC1_of_ge hg hx_ge]
    have h2 : |derivWithin g (Set.Ici σ₀) x| ≤ B / x ^ (r + 1) :=
      (le_div_iff₀' (Real.rpow_pos_of_pos hx_pos (r + 1))).mpr (hbound x hx_ge)
    have hinv : (x ^ (r + 1))⁻¹ = x ^ (-r - 1) := by
      rw [← Real.rpow_neg hx_pos.le]; ring_nf
    simpa [div_eq_mul_inv, hinv] using h2
  have hcont_rhs : ContinuousOn (fun x : ℝ ↦ B * x ^ (-r - 1)) (Set.uIcc s M) := by
    rw [Set.uIcc_of_le hsM]
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
      Or.inl (lt_of_lt_of_le (lt_of_lt_of_le hσ₀ hs) hx.1).ne')
  have hnorm :=
    intervalIntegral.norm_integral_le_of_norm_le hsM hnorm_le hcont_rhs.intervalIntegrable
  rw [← hftc, Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_rpow_neg_one_sub_r hr (lt_of_lt_of_le hσ₀ hs) hsM] at hnorm
  have heq : B * ((s ^ (-r) - M ^ (-r)) / r) = (B / r) * (s ^ (-r) - M ^ (-r)) := by ring
  linarith [hnorm, heq]

private theorem halfLine_tail_limit_le {g : ℝ → ℝ} {σ₀ r B L s : ℝ}
    (hσ₀ : 0 < σ₀) (hr : 0 < r) (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀))
    (hbound : ∀ x ∈ Set.Ici σ₀, x ^ (r + 1) * |derivWithin g (Set.Ici σ₀) x| ≤ B)
    (hlim : Tendsto g atTop (nhds L)) (hs : σ₀ ≤ s) :
    |g s - L| ≤ (B / r) * s ^ (-r) := by
  have hrhs : Tendsto (fun M : ℝ ↦ (B / r) * (s ^ (-r) - M ^ (-r)))
      atTop (nhds ((B / r) * s ^ (-r))) := by
    simpa using (tendsto_const_nhds.sub (tendsto_rpow_neg_atTop hr)).const_mul (B / r)
  have hev : ∀ᶠ M in atTop, |g M - g s| ≤ (B / r) * (s ^ (-r) - M ^ (-r)) :=
    (eventually_ge_atTop s).mono fun _ hM ↦ halfLine_tail_diff_le_zeroZeta hσ₀ hr hg hbound hs hM
  have hle := le_of_tendsto_of_tendsto (hlim.sub_const _).abs hrhs hev
  rwa [abs_sub_comm] at hle

private theorem chi0_deriv_sub_tau_le {p : StringParams} {χ₀ χ₁ : ℝ → ℝ} {σ₀ σ₁ r : ℝ}
    (hσ₀ : 0 < σ₀) (hr : 0 < r) (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀))
    (hχ₀'_lim : Tendsto (derivWithin χ₀ (Set.Ici σ₀)) atTop (nhds p.τ))
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    {s : ℝ} (hs : σ₀ ≤ s) :
    |derivWithin χ₀ (Set.Ici σ₀) s - p.τ| ≤
      (zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / r) * s ^ (-r) :=
  halfLine_tail_limit_le hσ₀ hr (contDiffOn_derivWithin_Ici_of_two hχ₀)
    (fun _ hx ↦ (weight_components_le hσ₀.le hBdd hx).2.1) hχ₀'_lim hs

private theorem chi1_tendsto_limit {p : StringParams} {χ₀ χ₁ : ℝ → ℝ} {σ₀ σ₁ r : ℝ}
    (hσ₀ : 0 < σ₀) (hr : 0 < r) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀)) :
    ∃ χ₁_inf : ℝ, Tendsto χ₁ atTop (nhds χ₁_inf) := by
  let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB : 0 ≤ B := zeroZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hbound : ∀ x ∈ Set.Ici σ₀, x ^ (r + 1) * |derivWithin χ₁ (Set.Ici σ₀) x| ≤ B :=
    fun x hx ↦ (weight_components_le hσ₀.le hBdd hx).2.2.2.1
  have hcauchy : Cauchy (Filter.map χ₁ atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.atTop_neBot.map _, fun δ hδ ↦ ?_⟩
    have hlim_zero : Tendsto (fun x : ℝ ↦ (B / r) * x ^ (-r)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hr)
    obtain ⟨R, hR_ge, hR_lt⟩ :=
      ((eventually_ge_atTop σ₀).and (hlim_zero.eventually (Iio_mem_nhds hδ))).exists
    refine ⟨χ₁ '' Set.Ici R, Filter.image_mem_map (Filter.Ici_mem_atTop R), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨M, hM, rfl⟩
    rw [Real.dist_eq]
    have hdiff_le : ∀ {a b : ℝ}, R ≤ a → a ≤ b → |χ₁ b - χ₁ a| < δ := by
      intro a b ha hab
      have ha_σ₀ : σ₀ ≤ a := le_trans hR_ge ha
      have hb_pos : 0 < b := lt_of_lt_of_le (lt_of_lt_of_le hσ₀ ha_σ₀) hab
      have h1 := halfLine_tail_diff_le_zeroZeta hσ₀ hr hχ₁ hbound ha_σ₀ hab
      have hb_nn : 0 ≤ b ^ (-r) := Real.rpow_nonneg hb_pos.le (-r)
      have ha_le_R : a ^ (-r) ≤ R ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hσ₀ hR_ge) ha (neg_nonpos.mpr hr.le)
      have h2 : (B / r) * (a ^ (-r) - b ^ (-r)) ≤ (B / r) * R ^ (-r) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB hr.le)
      linarith
    rcases le_total s M with hle | hle
    · rw [abs_sub_comm]; exact hdiff_le hs hle
    · exact hdiff_le hM hle
  exact CompleteSpace.complete hcauchy

private theorem chi1_limit_bounds {p : StringParams} {χ₀ χ₁ : ℝ → ℝ} {σ₀ σ₁ r χ₁_inf : ℝ}
    (hσ₀ : 0 < σ₀) (hr : 0 < r) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hlim : Tendsto χ₁ atTop (nhds χ₁_inf)) :
    |χ₁_inf - σ₁ * (p.N₁ - p.τ)| ≤ zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ∧
      (∀ s ∈ Set.Ici σ₀, |χ₁ s - χ₁_inf| ≤
        (zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / r) * s ^ (-r)) ∧
      (∀ s ∈ Set.Ici σ₀, |χ₁ s - χ₁_inf| ≤
        2 * zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r) := by
  let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hχ₁_bd : ∀ s ∈ Set.Ici σ₀, |χ₁ s - σ₁ * (p.N₁ - p.τ)| ≤ B :=
    fun s hs ↦ (weight_components_le hσ₀.le hBdd hs).2.2.1
  have hlim_bd : |χ₁_inf - σ₁ * (p.N₁ - p.τ)| ≤ B :=
    le_of_tendsto (hlim.sub_const _).abs ((eventually_ge_atTop σ₀).mono fun s hs ↦ hχ₁_bd s hs)
  have htail : ∀ s ∈ Set.Ici σ₀, |χ₁ s - χ₁_inf| ≤ (B / r) * s ^ (-r) := fun s hs ↦
    halfLine_tail_limit_le hσ₀ hr hχ₁ (fun x hx ↦ (weight_components_le hσ₀.le hBdd hx).2.2.2.1)
      hlim hs
  have htwo : ∀ s ∈ Set.Ici σ₀, |χ₁ s - χ₁_inf| ≤ 2 * B := fun s hs ↦ by
    have htri := abs_sub_le (χ₁ s) (σ₁ * (p.N₁ - p.τ)) χ₁_inf
    rw [abs_sub_comm (σ₁ * (p.N₁ - p.τ)) χ₁_inf] at htri
    linarith [hχ₁_bd s hs]
  exact ⟨hlim_bd, htail, htwo⟩

private theorem asymp_speed_bounds (p : StringParams) {σ₀ σ₁ r ε : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) {χ₀ χ₁ : ℝ → ℝ}
    (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hB_lt : zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε)
    (hε₂ : ε ≤ ((σ₁ - 1) / 2) * (p.N₁ - p.τ)) :
    ∃ σ₁_inf : ℝ, 1 < σ₁_inf ∧ (σ₁ + 1) / 2 ≤ σ₁_inf ∧ σ₁_inf ≤ 2 * σ₁ ∧
      Tendsto χ₁ atTop (nhds (σ₁_inf * (p.N₁ - p.τ))) ∧
      |σ₁_inf / σ₁ - 1| ≤ (1 / (σ₁ * (p.N₁ - p.τ))) * ε := by
  have hN₁τ_pos : 0 < p.N₁ - p.τ := sub_pos.mpr p.hτ_lt_N₁
  obtain ⟨χ₁_inf, hχ₁_lim⟩ := chi1_tendsto_limit hσ₀ hr hχ₁ hBdd
  let σ₁_inf : ℝ := χ₁_inf / (p.N₁ - p.τ)
  have hχ₁_lim' : Tendsto χ₁ atTop (nhds (σ₁_inf * (p.N₁ - p.τ))) := by
    rwa [div_mul_cancel₀ χ₁_inf hN₁τ_pos.ne']
  obtain ⟨hinf_bd, _, _⟩ := chi1_limit_bounds hσ₀ hr hχ₁ hBdd hχ₁_lim'
  have hσ₁_diff_bd : |σ₁_inf - σ₁| ≤
      zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (p.N₁ - p.τ) := by
    have heq : σ₁_inf - σ₁ = (σ₁_inf * (p.N₁ - p.τ) - σ₁ * (p.N₁ - p.τ)) / (p.N₁ - p.τ) := by
      field_simp [hN₁τ_pos.ne']
    rw [heq, abs_div, abs_of_pos hN₁τ_pos]
    exact div_le_div_of_nonneg_right hinf_bd hN₁τ_pos.le
  have hσ₁_abs : |σ₁_inf - σ₁| ≤ (σ₁ - 1) / 2 :=
    le_trans hσ₁_diff_bd (le_trans (div_le_div_of_nonneg_right hB_lt.le hN₁τ_pos.le)
      ((div_le_iff₀ hN₁τ_pos).mpr hε₂))
  have hratio : |σ₁_inf / σ₁ - 1| ≤ (1 / (σ₁ * (p.N₁ - p.τ))) * ε := by
    have hσ₁_pos : 0 < σ₁ := by linarith
    rw [show σ₁_inf / σ₁ - 1 = (σ₁_inf - σ₁) / σ₁ by field_simp [hσ₁_pos.ne'], abs_div,
      abs_of_pos hσ₁_pos]
    have hdiv := div_le_div_of_nonneg_right
      (le_trans hσ₁_diff_bd (div_le_div_of_nonneg_right hB_lt.le hN₁τ_pos.le)) hσ₁_pos.le
    have hrhs : ε / (p.N₁ - p.τ) / σ₁ = (1 / (σ₁ * (p.N₁ - p.τ))) * ε := by
      field_simp [hN₁τ_pos.ne', hσ₁_pos.ne']
    rwa [hrhs] at hdiv
  exact ⟨σ₁_inf, by linarith [(abs_le.mp hσ₁_abs).1], by linarith [(abs_le.mp hσ₁_abs).1],
    by linarith [(abs_le.mp hσ₁_abs).2], hχ₁_lim', hratio⟩

/-! ### 3. Global `barChi` Bounds, `extensibleRegion` Reductions, and Global Stability -/

private theorem barChi_first_partials_bounds {p : StringParams} {χ₀ χ₁ : ℝ → ℝ}
    {σ₀ σ₁ r σ₁_inf : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 < r)
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hχ₀'_lim : Tendsto (derivWithin χ₀ (Set.Ici σ₀)) atTop (nhds p.τ))
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hχ₁_lim : Tendsto χ₁ atTop (nhds (σ₁_inf * (p.N₁ - p.τ))))
    {s t : ℝ} (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
    |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - p.τ| ≤ (2 * B / r) * (s - t) ^ (-r) ∧
      |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) - σ₁_inf * (p.N₁ - p.τ)| ≤
        (2 * B / r) * (s - t) ^ (-r) ∧
      |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - p.τ| ≤ 3 * B ∧
      |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) - σ₁_inf * (p.N₁ - p.τ)| ≤ 3 * B := by
  let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB : 0 ≤ B := zeroZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hplus : σ₀ ≤ s + t := by linarith
  have hpow_le : (s + t) ^ (-r) ≤ (s - t) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hσ₀ hst) (by linarith) (neg_nonpos.mpr hr.le)
  have hBr_nn : 0 ≤ B / r := div_nonneg hB hr.le
  obtain ⟨_, hχ₁_tail, hχ₁_two⟩ := chi1_limit_bounds hσ₀ hr hχ₁ hBdd hχ₁_lim
  have hχ₀_tail_plus := chi0_deriv_sub_tau_le hσ₀ hr hχ₀ hχ₀'_lim hBdd hplus
  have hχ₀_tail_minus := chi0_deriv_sub_tau_le hσ₀ hr hχ₀ hχ₀'_lim hBdd hst
  have hχ₀_bd : ∀ x ∈ Set.Ici σ₀, |derivWithin χ₀ (Set.Ici σ₀) x - p.τ| ≤ B :=
    fun x hx ↦ (weight_components_le hσ₀.le hBdd hx).1
  let d_plus := derivWithin χ₀ (Set.Ici σ₀) (s + t) - p.τ
  let d_minus := derivWithin χ₀ (Set.Ici σ₀) (s - t) - p.τ
  let v_plus := χ₁ (s + t) - σ₁_inf * (p.N₁ - p.τ)
  let v_minus := χ₁ (s - t) - σ₁_inf * (p.N₁ - p.τ)
  have hS_eq : fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - p.τ =
      (1 / 2 : ℝ) * (d_plus + d_minus + (v_plus - v_minus)) := by
    rw [fderiv_barChi_one_zero hχ₀ hχ₁ ht hst]; dsimp only [d_plus, d_minus, v_plus, v_minus]; ring
  have hT_eq : fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) - σ₁_inf * (p.N₁ - p.τ) =
      (1 / 2 : ℝ) * (d_plus - d_minus + (v_plus + v_minus)) := by
    rw [fderiv_barChi_zero_one hχ₀ hχ₁ ht hst]; dsimp only [d_plus, d_minus, v_plus, v_minus]; ring
  have hS_tri : |d_plus + d_minus + (v_plus - v_minus)| ≤
      |d_plus| + |d_minus| + (|v_plus| + |v_minus|) := by
    have h1 := abs_add_le (d_plus + d_minus) (v_plus - v_minus)
    have h2 := abs_add_le d_plus d_minus
    have h3 := abs_sub_le v_plus 0 v_minus
    simp only [sub_zero, zero_sub, abs_neg] at h3
    linarith
  have hT_tri : |d_plus - d_minus + (v_plus + v_minus)| ≤
      |d_plus| + |d_minus| + (|v_plus| + |v_minus|) := by
    have h1 := abs_add_le (d_plus - d_minus) (v_plus + v_minus)
    have h2 := abs_sub_le d_plus 0 d_minus
    simp only [sub_zero, zero_sub, abs_neg] at h2
    have h3 := abs_add_le v_plus v_minus
    linarith
  have hsum_tail : (1 / 2 : ℝ) * (|d_plus| + |d_minus| + (|v_plus| + |v_minus|)) ≤
      (2 * B / r) * (s - t) ^ (-r) := by
    have hd_plus_tail := le_trans hχ₀_tail_plus (mul_le_mul_of_nonneg_left hpow_le hBr_nn)
    have hv_plus_tail :=
      le_trans (hχ₁_tail (s + t) hplus) (mul_le_mul_of_nonneg_left hpow_le hBr_nn)
    have hv_minus_tail := hχ₁_tail (s - t) hst
    dsimp only [B] at hd_plus_tail hχ₀_tail_minus hv_plus_tail hv_minus_tail ⊢
    have h4 : |d_plus| + |d_minus| + (|v_plus| + |v_minus|) ≤
        4 * ((zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / r) * (s - t) ^ (-r)) := by linarith
    calc (1 / 2 : ℝ) * (|d_plus| + |d_minus| + (|v_plus| + |v_minus|))
        ≤ (1 / 2 : ℝ) * (4 * ((zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / r) * (s - t) ^ (-r))) := by
          linarith
      _ = (2 * zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / r) * (s - t) ^ (-r) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hS_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_trans (mul_le_mul_of_nonneg_left hS_tri (by norm_num)) hsum_tail
  · rw [hT_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_trans (mul_le_mul_of_nonneg_left hT_tri (by norm_num)) hsum_tail
  · rw [hS_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hχ₀_bd (s + t) hplus, hχ₀_bd (s - t) hst,
      hχ₁_two (s + t) hplus, hχ₁_two (s - t) hst]
  · rw [hT_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hχ₀_bd (s + t) hplus, hχ₀_bd (s - t) hst,
      hχ₁_two (s + t) hplus, hχ₁_two (s - t) hst]

private theorem barChi_second_partials_le {p : StringParams} {χ₀ χ₁ : ℝ → ℝ}
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 < r)
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    {s t : ℝ} (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    s ^ (r + 1) *
      (|fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0)| +
        |fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1)|) ≤
      zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (1 + s ^ (r + 1) * (s - t) ^ (-r - 1)) := by
  let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB : 0 ≤ B := zeroZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hs_pos : 0 < s := by linarith
  have hplus : σ₀ ≤ s + t := by linarith
  have hsum_bd : ∀ x ∈ Set.Ici σ₀,
      |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) x| +
        |derivWithin χ₁ (Set.Ici σ₀) x| ≤ B * x ^ (-r - 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hσ₀ hx
    have hdiv := (le_div_iff₀' (Real.rpow_pos_of_pos hx_pos (r + 1))).mpr
      (weight_components_le hσ₀.le hBdd hx).2.2.2.2
    have hinv : (x ^ (r + 1))⁻¹ = x ^ (-r - 1) := by
      rw [← Real.rpow_neg hx_pos.le]; ring_nf
    simpa [div_eq_mul_inv, hinv] using hdiv
  let u := derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) (s + t) +
    derivWithin χ₁ (Set.Ici σ₀) (s + t)
  let v := derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) (s - t) -
    derivWithin χ₁ (Set.Ici σ₀) (s - t)
  have htri_sum : |fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0)| +
      |fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1)| ≤ |u| + |v| := by
    rw [fderiv_fderiv_barChi_one_zero_one_zero hχ₀ hχ₁ ht hst,
      fderiv_fderiv_barChi_one_zero_zero_one hχ₀ hχ₁ ht hst]
    have h1 := abs_add_le ((1 / 2 : ℝ) * u) ((1 / 2 : ℝ) * v)
    have h2 := abs_sub_le ((1 / 2 : ℝ) * u) 0 ((1 / 2 : ℝ) * v)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
    linarith
  have hu_le : |u| ≤ B * (s + t) ^ (-r - 1) :=
    le_trans (abs_add_le _ _) (hsum_bd (s + t) hplus)
  have hv_le : |v| ≤ B * (s - t) ^ (-r - 1) := by
    have h1 := abs_sub_le (derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) (s - t)) 0
      (derivWithin χ₁ (Set.Ici σ₀) (s - t))
    simp only [sub_zero, zero_sub, abs_neg] at h1
    exact le_trans h1 (hsum_bd (s - t) hst)
  have hplus_le_s : (s + t) ^ (-r - 1) ≤ s ^ (-r - 1) :=
    Real.rpow_le_rpow_of_nonpos hs_pos (by linarith) (by linarith)
  have hs_mul_plus : s ^ (r + 1) * (B * (s + t) ^ (-r - 1)) ≤ B := by
    have h1 : s ^ (r + 1) * s ^ (-r - 1) = 1 := by
      rw [← Real.rpow_add hs_pos]; ring_nf; exact Real.rpow_zero s
    calc s ^ (r + 1) * (B * (s + t) ^ (-r - 1))
        ≤ s ^ (r + 1) * (B * s ^ (-r - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hplus_le_s hB)
            (Real.rpow_nonneg hs_pos.le _)
      _ = B * (s ^ (r + 1) * s ^ (-r - 1)) := by ring
      _ = B := by rw [h1, mul_one]
  have hs_mul_sum : s ^ (r + 1) * (|u| + |v|) ≤
      B * (1 + s ^ (r + 1) * (s - t) ^ (-r - 1)) := by
    have hs_nn : 0 ≤ s ^ (r + 1) := Real.rpow_nonneg hs_pos.le (r + 1)
    have h1 : s ^ (r + 1) * |u| ≤ B := le_trans (mul_le_mul_of_nonneg_left hu_le hs_nn) hs_mul_plus
    have h2 : s ^ (r + 1) * |v| ≤ B * (s ^ (r + 1) * (s - t) ^ (-r - 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hv_le hs_nn; linarith [hmul]
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left htri_sum (Real.rpow_nonneg hs_pos.le _)) hs_mul_sum

private theorem extensibleRegion_Ici_partials_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ : ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hico : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ ⊤ χ N σ)
    {s t : ℝ} (ht : 0 ≤ t) (hs : σ t ≤ s) :
    let E := extensibleRegion σ (Set.Ici (0 : ℝ))
    partialS E χ (s, t) = fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) ∧
      partialT E χ (s, t) = fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) ∧
      partialS E (partialS E χ) (s, t) =
        fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0) ∧
      partialT E (partialS E χ) (s, t) =
        fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1) := by
  let E := extensibleRegion σ (Set.Ici (0 : ℝ))
  let E' := extensibleRegion σ (Set.Icc 0 (t + 1))
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iio (t + 1)
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Iio
  have hstU : (s, t) ∈ U := ⟨trivial, Set.mem_Iio.mpr (lt_add_one t)⟩
  have hU_nhds : U ∈ 𝓝 (s, t) := hU_open.mem_nhds hstU
  have hloc : E ∩ U = E' ∩ U := by
    ext ⟨x, τ⟩
    simp only [Set.mem_inter_iff, mem_extensibleRegion, Set.mem_Ici, Set.mem_Icc,
      Set.mem_prod, Set.mem_univ, Set.mem_Iio, true_and, U, E, E']
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨⟨h1, h3.le⟩, h2⟩, h3⟩,
      fun ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  have hsol := hico.on_Icc (by linarith : 0 < t + 1) (WithTop.coe_lt_top (t + 1))
  have hqE' : (s, t) ∈ E' := mem_extensibleRegion.mpr ⟨⟨ht, by linarith⟩, hs⟩
  have hS_on : Set.EqOn (partialS E χ) (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (E ∩ U) := by
    intro q ⟨hqE, hqU⟩
    have hq_nhds : U ∈ 𝓝 q := hU_open.mem_nhds hqU
    have hq' : q ∈ E' := (hloc ▸ ⟨hqE, hqU⟩ : q ∈ E' ∩ U).1
    have hfd_eq : fderivWithin ℝ χ E q = fderivWithin ℝ χ E' q := by
      rw [← fderivWithin_inter hq_nhds, hloc, fderivWithin_inter hq_nhds]
    rw [partialS_def, hfd_eq, ← partialS_def, hsol.partialS_eq_barChi hq']
  have hS : partialS E χ (s, t) = fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) :=
    hS_on ⟨mem_extensibleRegion.mpr ⟨ht, hs⟩, hstU⟩
  have hT : partialT E χ (s, t) = fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) := by
    have hfd_eq : fderivWithin ℝ χ E (s, t) = fderivWithin ℝ χ E' (s, t) := by
      rw [← fderivWithin_inter hU_nhds, hloc, fderivWithin_inter hU_nhds]
    rw [partialT_def, hfd_eq, ← partialT_def, hsol.partialT_eq_barChi hqE']
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (barChi χ₀ χ₁ σ₀)) :=
    (contDiff_barChi hsol.contDiffOn_χ₀ hsol.contDiffOn_χ₁).fderiv_right (m := 1)
      one_add_one_eq_two.le
  have hpS_diff : Differentiable ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1).differentiable
      one_ne_zero
  have hS_fderiv : fderivWithin ℝ (partialS E χ) E (s, t) =
      fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) := by
    have hmem_inter : (s, t) ∈ E ∩ U := ⟨mem_extensibleRegion.mpr ⟨ht, hs⟩, hstU⟩
    rw [← fderivWithin_inter hU_nhds, fderivWithin_congr hS_on (hS_on hmem_inter), hloc,
      fderivWithin_inter hU_nhds, fderivWithin_subset (Set.subset_univ _)
        (hsol.uniqueDiffOn_extensible (s, t) hqE') (hpS_diff (s, t)).differentiableWithinAt,
      fderivWithin_univ]
  exact ⟨hS, hT, by rw [partialS_def, hS_fderiv], by rw [partialT_def, hS_fderiv]⟩

private theorem derivWithin_Ici_σ_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ : ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hico : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ ⊤ χ N σ) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin σ (Set.Ici 0) t =
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) /
        (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)) := by
  have hsol := hico.on_Icc (by linarith : 0 < t + 1) (WithTop.coe_lt_top (t + 1))
  have hset : Set.Ici (0 : ℝ) ∩ Set.Iic (t + 1) = Set.Icc (0 : ℝ) (t + 1) := by
    ext x; simp [Set.mem_Ici, Set.mem_Iic, Set.mem_Icc]
  rw [← derivWithin_inter (Iic_mem_nhds (lt_add_one t)), hset]
  exact hsol.σ_deriv_eq_barChi ⟨ht, by linarith⟩

private theorem N_inext_eq_top {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ : ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hico : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ ⊤ χ N σ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Set.Ico 0 (σ t)) :
    N (s, t) = fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0) +
      (derivWithin σ (Set.Ici 0) t) ^ 2 *
        (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)) := by
  have hsol := hico.on_Icc (by linarith : 0 < t + 1) (WithTop.coe_lt_top (t + 1))
  have hset : Set.Ici (0 : ℝ) ∩ Set.Iic (t + 1) = Set.Icc (0 : ℝ) (t + 1) := by
    ext x; simp [Set.mem_Ici, Set.mem_Iic, Set.mem_Icc]
  have hdw : derivWithin σ (Set.Icc 0 (t + 1)) t = derivWithin σ (Set.Ici 0) t := by
    rw [← hset, derivWithin_inter (Iic_mem_nhds (lt_add_one t))]
  have hq : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 (t + 1)) :=
    mem_extensibleRegion.mpr ⟨⟨ht, by linarith⟩, le_rfl⟩
  rw [hsol.hN_inext t ⟨ht, by linarith⟩ s hs, hsol.hN_eq (σ t, t) hq,
    hsol.partialS_eq_barChi hq, hdw]

private theorem σ_growth_bounds_of_deriv_bounds {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ : ℝ} {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hico : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ) {L U : ℝ}
    (hLU : ∀ τ : ℝ, 0 < τ → (τ : WithTop ℝ) < T → L ≤ deriv σ τ ∧ deriv σ τ ≤ U)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : (t : WithTop ℝ) < T) :
    σ₀ + L * t ≤ σ t ∧ σ t ≤ σ₀ + U * t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · obtain ⟨T', _, _, _, hsol⟩ := hico.exists_restrict le_rfl hico.pos
    simp [hsol.hσ_zero]
  · have hsol := hico.on_Icc ht_pos htT
    have hcont : ContinuousOn σ (Set.Icc 0 t) :=
      hsol.hσ_smooth.continuousOn.mono (Set.Icc_subset_Icc_right le_rfl)
    have hderiv : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt σ (deriv σ τ) τ := fun τ hτ ↦
      (hico.hasDerivAt_σ hτ.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hτ.2.le) htT)).congr_deriv
        (hico.deriv_σ_eq_barChi hτ.1
          (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hτ.2.le) htT)).symm
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope σ (deriv σ) ht_pos hcont hderiv
    have hbd := hLU c hc.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hc.2.le) htT)
    have hmul : σ t - σ 0 = deriv σ c * t := by
      rw [sub_zero] at hslope; exact (div_eq_iff ht_pos.ne').mp hslope.symm
    rw [hsol.hσ_zero] at hmul
    constructor <;> nlinarith

private theorem zeroZeta_char_bounds (p : StringParams) {σ₀ σ₁ r σ₁_inf ε : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r)
    (hσ₁_low : (σ₁ + 1) / 2 ≤ σ₁_inf) (hσ₁_high : σ₁_inf ≤ 2 * σ₁) (hσ₁_gt : 1 < σ₁_inf)
    {χ₀ χ₁ : ℝ → ℝ} (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀))
    (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hχ₀'_lim : Tendsto (derivWithin χ₀ (Set.Ici σ₀)) atTop (nhds p.τ))
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hχ₁_lim : Tendsto χ₁ atTop (nhds (σ₁_inf * (p.N₁ - p.τ))))
    (hB_lt : zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε)
    (hε₁ : ε ≤ min (p.τ - p.η) (p.N₁ - p.τ) / 6)
    (hε₃ : ε ≤ (p.N₁ - p.τ) * (σ₁ - 1) / (12 * (1 + 2 * σ₁) * (σ₁ + 1)))
    {s t : ℝ} (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    let u_s := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0)
    let u_t := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1)
    let v := u_t / (p.N₁ - u_s)
    p.η < u_s ∧ u_s < p.N₁ ∧ |v / σ₁_inf - 1| ≤ (σ₁ - 1) / (2 * (σ₁ + 1)) ∧
      1 + (σ₁ - 1) / 4 ≤ v ∧ v ≤ 4 * σ₁ ∧
      |v / σ₁_inf - 1| ≤ (2 * (1 + 2 * σ₁) / (p.N₁ - p.τ)) *
        (|u_t - σ₁_inf * (p.N₁ - p.τ)| + |u_s - p.τ|) := by
  have hτη_pos : 0 < p.τ - p.η := sub_pos.mpr p.hη_lt_τ
  have hN₁τ_pos : 0 < p.N₁ - p.τ := sub_pos.mpr p.hτ_lt_N₁
  obtain ⟨_, _, hS3B, hT3B⟩ :=
    barChi_first_partials_bounds hσ₀ hr hχ₀ hχ₁ hχ₀'_lim hBdd hχ₁_lim ht hst
  have hgap1 : min (p.τ - p.η) (p.N₁ - p.τ) ≤ p.τ - p.η := min_le_left _ _
  have hgap2 : min (p.τ - p.η) (p.N₁ - p.τ) ≤ p.N₁ - p.τ := min_le_right _ _
  set u_s := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0)
  set u_t := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1)
  set v := u_t / (p.N₁ - u_s)
  have hS_low : p.η < u_s := by linarith [(abs_le.mp hS3B).1]
  have hS_high : u_s < p.N₁ := by linarith [(abs_le.mp hS3B).2]
  have hden_low : (p.N₁ - p.τ) / 2 ≤ p.N₁ - u_s := by linarith [(abs_le.mp hS3B).2]
  have hden_pos : 0 < p.N₁ - u_s := sub_pos.mpr hS_high
  have hσ_inf_pos : 0 < σ₁_inf := by linarith
  have hv_ident : v / σ₁_inf - 1 =
      ((u_t - σ₁_inf * (p.N₁ - p.τ)) + σ₁_inf * (u_s - p.τ)) / (σ₁_inf * (p.N₁ - u_s)) := by
    dsimp only [v]; field_simp [hσ_inf_pos.ne', hden_pos.ne']; ring
  have hv_abs : |v / σ₁_inf - 1| ≤
      (2 / (p.N₁ - p.τ)) * (|u_t - σ₁_inf * (p.N₁ - p.τ)| + 2 * σ₁ * |u_s - p.τ|) := by
    rw [hv_ident, abs_div, abs_of_pos (mul_pos hσ_inf_pos hden_pos)]
    have hnum : |(u_t - σ₁_inf * (p.N₁ - p.τ)) + σ₁_inf * (u_s - p.τ)| ≤
        |u_t - σ₁_inf * (p.N₁ - p.τ)| + 2 * σ₁ * |u_s - p.τ| := by
      have htri := abs_add_le (u_t - σ₁_inf * (p.N₁ - p.τ)) (σ₁_inf * (u_s - p.τ))
      rw [abs_mul, abs_of_pos hσ_inf_pos] at htri
      linarith [mul_le_mul_of_nonneg_right hσ₁_high (abs_nonneg (u_s - p.τ))]
    have hden_ge : (p.N₁ - p.τ) / 2 ≤ σ₁_inf * (p.N₁ - u_s) :=
      le_trans hden_low (le_mul_of_one_le_left hden_pos.le hσ₁_gt.le)
    have hdiv := div_le_div₀ (by positivity) hnum (half_pos hN₁τ_pos) hden_ge
    rwa [div_div_eq_mul_div, mul_comm _ 2, mul_div_right_comm] at hdiv
  have hv_num_le : |u_t - σ₁_inf * (p.N₁ - p.τ)| + 2 * σ₁ * |u_s - p.τ| ≤
      (1 + 2 * σ₁) * (|u_t - σ₁_inf * (p.N₁ - p.τ)| + |u_s - p.τ|) := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 * σ₁ ≤ 1 + 2 * σ₁)
      (abs_nonneg (u_s - p.τ))
    have h2 := le_mul_of_one_le_left (abs_nonneg (u_t - σ₁_inf * (p.N₁ - p.τ)))
      (by linarith : 1 ≤ 1 + 2 * σ₁)
    linarith
  have hv_tight : |v / σ₁_inf - 1| ≤ (2 * (1 + 2 * σ₁) / (p.N₁ - p.τ)) *
      (|u_t - σ₁_inf * (p.N₁ - p.τ)| + |u_s - p.τ|) := by
    have hlin := le_trans hv_abs (mul_le_mul_of_nonneg_left hv_num_le (by positivity))
    linarith [show (2 / (p.N₁ - p.τ)) * ((1 + 2 * σ₁) * (|u_t - σ₁_inf * (p.N₁ - p.τ)| +
      |u_s - p.τ|)) = (2 * (1 + 2 * σ₁) / (p.N₁ - p.τ)) *
        (|u_t - σ₁_inf * (p.N₁ - p.τ)| + |u_s - p.τ|) by ring]
  have hv_eps : |v / σ₁_inf - 1| ≤ (σ₁ - 1) / (2 * (σ₁ + 1)) := by
    have hsum3 : |u_t - σ₁_inf * (p.N₁ - p.τ)| + 2 * σ₁ * |u_s - p.τ| ≤
        (1 + 2 * σ₁) * (3 * ε) := by
      have h2 := mul_le_mul_of_nonneg_left (by linarith : |u_s - p.τ| ≤ 3 * ε)
        (by linarith : 0 ≤ 2 * σ₁)
      linarith
    have hmul1 : (2 / (p.N₁ - p.τ)) * ((1 + 2 * σ₁) * (3 * ε)) ≤ (σ₁ - 1) / (2 * (σ₁ + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hε₃ (by linarith : 0 ≤ 6 * (1 + 2 * σ₁))
      have hcancel : 6 * (1 + 2 * σ₁) *
          ((p.N₁ - p.τ) * (σ₁ - 1) / (12 * (1 + 2 * σ₁) * (σ₁ + 1))) =
          (p.N₁ - p.τ) * ((σ₁ - 1) / (2 * (σ₁ + 1))) := by
        field_simp [(by linarith : 1 + 2 * σ₁ ≠ 0), (by linarith : σ₁ + 1 ≠ 0)]; ring
      have hdiv_le : (6 * (1 + 2 * σ₁) * ε) / (p.N₁ - p.τ) ≤ (σ₁ - 1) / (2 * (σ₁ + 1)) :=
        (div_le_iff₀ hN₁τ_pos).mpr (by linarith)
      rwa [show (2 / (p.N₁ - p.τ)) * ((1 + 2 * σ₁) * (3 * ε)) =
        (6 * (1 + 2 * σ₁) * ε) / (p.N₁ - p.τ) by ring]
    exact le_trans hv_abs (le_trans (mul_le_mul_of_nonneg_left hsum3 (by positivity)) hmul1)
  have hv_half : |v / σ₁_inf - 1| ≤ 1 / 2 :=
    le_trans hv_eps ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  have hv_low : 1 + (σ₁ - 1) / 4 ≤ v := by
    have hpos_r : 0 ≤ 1 - (σ₁ - 1) / (2 * (σ₁ + 1)) := by
      have hle : (σ₁ - 1) / (2 * (σ₁ + 1)) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    have hmul := mul_le_mul hσ₁_low
      (show 1 - (σ₁ - 1) / (2 * (σ₁ + 1)) ≤ v / σ₁_inf by linarith [(abs_le.mp hv_eps).1])
      hpos_r hσ_inf_pos.le
    have hl : ((σ₁ + 1) / 2) * (1 - (σ₁ - 1) / (2 * (σ₁ + 1))) = 1 + (σ₁ - 1) / 4 := by
      field_simp [(by linarith : σ₁ + 1 ≠ 0)]; ring
    have hr_eq : σ₁_inf * (v / σ₁_inf) = v := mul_div_cancel₀ v hσ_inf_pos.ne'
    linarith
  have hv_high : v ≤ 4 * σ₁ := by
    have h0 : 0 ≤ v / σ₁_inf := div_nonneg (by linarith) hσ_inf_pos.le
    have hmul := mul_le_mul hσ₁_high
      (show v / σ₁_inf ≤ 3 / 2 by linarith [(abs_le.mp hv_half).2]) h0 (by linarith : 0 ≤ 2 * σ₁)
    have hr_eq : σ₁_inf * (v / σ₁_inf) = v := mul_div_cancel₀ v hσ_inf_pos.ne'
    linarith
  exact ⟨hS_low, hS_high, hv_eps, hv_low, hv_high, hv_tight⟩

private theorem zeroZeta_global_of_char_bounds {p : StringParams} (hζ : p.ζ = 0)
    {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ α M_v : ℝ}
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀) (hα : 0 < α)
    {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hmax : IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ)
    (hchar : ∀ s t : ℝ, 0 ≤ t → σ₀ ≤ s - t →
      let u_s := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0)
      let u_t := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1)
      let v := u_t / (p.N₁ - u_s)
      p.η < u_s ∧ u_s < p.N₁ ∧ 1 + α ≤ v ∧ v ≤ M_v) :
    T_plus = ⊤ := by
  by_contra hne
  cases T_plus with
  | top => exact hne rfl
  | coe T_r =>
    have hico := hmax.isShockSolutionOnIco
    have hTr_pos : 0 < T_r := WithTop.coe_pos.mp hico.pos
    have hσ_deriv_bd : ∀ τ : ℝ, 0 < τ → (τ : WithTop ℝ) < (T_r : WithTop ℝ) →
        1 + α ≤ deriv σ τ ∧ deriv σ τ ≤ M_v := by
      intro τ hτ0 hτT
      have hb := hchar (σ τ) τ hτ0.le (hico.σ_sub_t_ge hτ0.le hτT)
      rw [hico.deriv_σ_eq_barChi hτ0 hτT]
      exact ⟨hb.2.2.1, hb.2.2.2⟩
    have hMv_nn : 0 ≤ M_v := by
      have hb := hchar σ₀ 0 le_rfl (by simp)
      linarith [hb.2.2.1, hb.2.2.2]
    have hbdd_σ : BddAbove (σ '' Set.Ico 0 T_r) := by
      refine ⟨σ₀ + M_v * T_r, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hgr := σ_growth_bounds_of_deriv_bounds hico hσ_deriv_bd ht.1
        (WithTop.coe_lt_coe.mpr ht.2)
      nlinarith [ht.2]
    have hT_lt_final : (T_r : WithTop ℝ) < p.finalTime := by
      rw [p.finalTime_of_ζ_eq_zero hζ]; exact WithTop.coe_lt_top T_r
    set σ_T : ℝ := sSup (σ '' Set.Ico 0 T_r)
    have hσ_T_ge : σ₀ + T_r ≤ σ_T := by
      have hlin : Tendsto (fun t : ℝ ↦ σ₀ + t) (𝓝[<] T_r) (𝓝 (σ₀ + T_r)) :=
        (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hlin (tendsto_σ_nhdsLT_sSup hico hbdd_σ) ?_
      filter_upwards [Ioo_mem_nhdsLT hTr_pos] with t ht
      linarith [hico.σ_sub_t_ge ht.1.le (WithTop.coe_lt_coe.mpr ht.2)]
    obtain ⟨T_bar, hT_bar_gt, χ', N', σ', hsol', _, _, _, _⟩ :=
      continuation_criterion_of_bddAbove hdata hT_lt_final hico hbdd_σ
        (fun s hs ↦ by
          have hb := hchar s T_r hTr_pos.le (by rw [Set.mem_Ici] at hs; linarith)
          exact ⟨hb.1, hb.2.1⟩)
        (by
          have hb := hchar σ_T T_r hTr_pos.le (by linarith)
          linarith [hb.2.2.1])
    have hle_max := hmax.le_of_isShockSolutionOnIco hsol'.toIco
    rw [WithTop.coe_le_coe] at hle_max
    linarith

private theorem zeroZeta_decay_at_time (p : StringParams) {σ₀ σ₁ r σ₁_inf : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) (hσ₁_gt : 1 < σ₁_inf)
    (hσ₁_high : σ₁_inf ≤ 2 * σ₁) {χ₀ χ₁ N₀ : ℝ → ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hχ₀'_lim : Tendsto (derivWithin χ₀ (Set.Ici σ₀)) atTop (nhds p.τ))
    (hBdd : BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hχ₁_lim : Tendsto χ₁ atTop (nhds (σ₁_inf * (p.N₁ - p.τ))))
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hico_top : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ ⊤ χ N σ)
    (hchar_front : ∀ s t : ℝ, 0 ≤ t → σ₀ ≤ s - t →
      let u_s := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0)
      let u_t := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1)
      let v := u_t / (p.N₁ - u_s)
      |v / σ₁_inf - 1| ≤ (σ₁ - 1) / (2 * (σ₁ + 1)) ∧
        1 + (σ₁ - 1) / 4 ≤ v ∧ v ≤ 4 * σ₁ ∧
        |v / σ₁_inf - 1| ≤ (2 * (1 + 2 * σ₁) / (p.N₁ - p.τ)) *
          (|u_t - σ₁_inf * (p.N₁ - p.τ)| + |u_s - p.τ|))
    {C : ℝ}
    (hC₁ : 1 + (((σ₁ - 1) / 4) / (4 * σ₁)) ^ (-r - 1) ≤ C)
    (hC₂ : 4 * (min σ₀ ((σ₁ - 1) / 4)) ^ (-r) / r ≤ C)
    (hC₃ : 8 * (1 + 2 * σ₁) * (min σ₀ ((σ₁ - 1) / 4)) ^ (-r) / (r * (p.N₁ - p.τ)) ≤ C)
    (hC₄ : (1 + (4 * σ₁) ^ 2) * (2 * (min σ₀ ((σ₁ - 1) / 4)) ^ (-r) / r) +
      12 * σ₁ ^ 2 * (p.N₁ - p.τ) *
        (8 * (1 + 2 * σ₁) * (min σ₀ ((σ₁ - 1) / 4)) ^ (-r) / (r * (p.N₁ - p.τ))) ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
    let E := extensibleRegion σ (Set.Ici (0 : ℝ))
    (∀ s ∈ Set.Ici (σ t),
      s ^ (r + 1) * (|partialS E (partialS E χ) (s, t)| +
        |partialT E (partialS E χ) (s, t)|) ≤ C * B) ∧
    (∀ s ∈ Set.Ici (σ t),
      |partialS E χ (s, t) - p.τ| +
        |partialT E χ (s, t) - σ₁_inf * (p.N₁ - p.τ)| ≤ C * B * (1 + t) ^ (-r)) ∧
    |derivWithin σ (Set.Ici 0) t / σ₁_inf - 1| ≤ C * B * (1 + t) ^ (-r) ∧
    (∀ s ∈ Set.Ico 0 (σ t),
      |N (s, t) * (p.τ + σ₁_inf ^ 2 * (p.N₁ - p.τ))⁻¹ - 1| ≤ C * B * (1 + t) ^ (-r)) := by
  let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  let α := (σ₁ - 1) / 4
  let m₀ := min σ₀ α
  let c := α / (4 * σ₁)
  have hB_nn : 0 ≤ B := zeroZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hN₁τ_pos : 0 < p.N₁ - p.τ := sub_pos.mpr p.hτ_lt_N₁
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hm₀_pos : 0 < m₀ := lt_min hσ₀ hα_pos
  have hc_pos : 0 < c := div_pos hα_pos (by linarith)
  have hc_lt_one : c < 1 := (div_lt_one (by linarith)).mpr (by dsimp only [α]; linarith)
  have hσ_deriv_top : ∀ τ : ℝ, 0 < τ → (τ : WithTop ℝ) < ⊤ →
      1 + α ≤ deriv σ τ ∧ deriv σ τ ≤ 4 * σ₁ := fun τ hτ0 hτT ↦ by
    have hb := hchar_front (σ τ) τ hτ0.le (hico_top.σ_sub_t_ge hτ0.le hτT)
    rw [hico_top.deriv_σ_eq_barChi hτ0 hτT]
    exact ⟨hb.2.1, hb.2.2.1⟩
  have hgr := σ_growth_bounds_of_deriv_bounds hico_top hσ_deriv_top ht (WithTop.coe_lt_top t)
  have hσ_sub_t : σ₀ + α * t ≤ σ t - t := by linarith [hgr.1]
  have hσ_sub_m₀ : m₀ * (1 + t) ≤ σ t - t := by
    have hm1 : m₀ ≤ σ₀ := min_le_left _ _
    have hm2 : m₀ ≤ α := min_le_right _ _
    nlinarith
  have hcσ : c * σ t ≤ σ t - t := by
    have hc1 : c ≤ 1 := hc_lt_one.le
    have hc2 : c * (4 * σ₁) = α := div_mul_cancel₀ α (by linarith)
    nlinarith [hgr.2]
  have hE_eq : ∀ s ∈ Set.Ici (σ t), _ := fun s hs ↦
    extensibleRegion_Ici_partials_eq_barChi hico_top ht hs
  have hst_front : σ₀ ≤ σ t - t := by linarith [hσ_sub_t, mul_nonneg hα_pos.le ht]
  obtain ⟨hS_bd_front, hT_bd_front, _, _⟩ :=
    barChi_first_partials_bounds hσ₀ hr hχ₀ hχ₁ hχ₀'_lim hBdd hχ₁_lim ht hst_front
  have hpow_nn : 0 ≤ (1 + t) ^ (-r) := Real.rpow_nonneg (by linarith) (-r)
  have hBr_nn : 0 ≤ 2 * B / r := by positivity
  have hpow_front : (σ t - t) ^ (-r) ≤ m₀ ^ (-r) * (1 + t) ^ (-r) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hm₀_pos (by linarith)) hσ_sub_m₀
      (neg_nonpos.mpr hr.le)
    rwa [Real.mul_rpow hm₀_pos.le (by linarith)] at h1
  have hS_front_decay : |fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0) - p.τ| ≤
      (2 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r) := by
    have h1 := le_trans hS_bd_front (mul_le_mul_of_nonneg_left hpow_front hBr_nn)
    linarith [show (2 * B / r) * (m₀ ^ (-r) * (1 + t) ^ (-r)) =
      (2 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r) by ring]
  have hT_front_decay : |fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) - σ₁_inf * (p.N₁ - p.τ)| ≤
      (2 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r) := by
    have h1 := le_trans hT_bd_front (mul_le_mul_of_nonneg_left hpow_front hBr_nn)
    linarith [show (2 * B / r) * (m₀ ^ (-r) * (1 + t) ^ (-r)) =
      (2 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r) by ring]
  have hb_front := hchar_front (σ t) t ht hst_front
  let C₃ := 8 * (1 + 2 * σ₁) * m₀ ^ (-r) / (r * (p.N₁ - p.τ))
  have hderiv_C₃ : |derivWithin σ (Set.Ici 0) t / σ₁_inf - 1| ≤ C₃ * B * (1 + t) ^ (-r) := by
    rw [derivWithin_Ici_σ_eq_barChi hico_top ht]
    have hcoeff_nn : 0 ≤ 2 * (1 + 2 * σ₁) / (p.N₁ - p.τ) := div_nonneg (by linarith) hN₁τ_pos.le
    have hsum_le : |fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) - σ₁_inf * (p.N₁ - p.τ)| +
        |fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0) - p.τ| ≤
        (4 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r) := by
      linarith [show (2 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r) +
        (2 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r) =
        (4 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r) by ring]
    have hmul := le_trans hb_front.2.2.2 (mul_le_mul_of_nonneg_left hsum_le hcoeff_nn)
    rwa [show (2 * (1 + 2 * σ₁) / (p.N₁ - p.τ)) * ((4 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r)) =
      C₃ * B * (1 + t) ^ (-r) by dsimp only [C₃]; field_simp [hN₁τ_pos.ne', hr.ne']; ring] at hmul
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : σ t ≤ s := hs
    have hst : σ₀ ≤ s - t := by linarith [hσ_sub_t, hs', mul_nonneg hα_pos.le ht]
    have hs_pos : 0 < s := by linarith
    have hcs : c * s ≤ s - t := by nlinarith [hs', hcσ, hc_lt_one.le]
    have hpow_ratio : s ^ (r + 1) * (s - t) ^ (-r - 1) ≤ c ^ (-r - 1) := by
      have hle_pow : (s - t) ^ (-r - 1) ≤ (c * s) ^ (-r - 1) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc_pos hs_pos) hcs (by linarith)
      rw [Real.mul_rpow hc_pos.le hs_pos.le] at hle_pow
      have hcancel : s ^ (r + 1) * s ^ (-r - 1) = 1 := by
        rw [← Real.rpow_add hs_pos]; ring_nf; exact Real.rpow_zero s
      have hmul := mul_le_mul_of_nonneg_left hle_pow (Real.rpow_nonneg hs_pos.le (r + 1))
      rwa [show s ^ (r + 1) * (c ^ (-r - 1) * s ^ (-r - 1)) =
        c ^ (-r - 1) * (s ^ (r + 1) * s ^ (-r - 1)) by ring, hcancel, mul_one] at hmul
    have hsec := barChi_second_partials_le hσ₀ hr hχ₀ hχ₁ hBdd ht hst
    rw [(hE_eq s hs).2.2.1, (hE_eq s hs).2.2.2]
    exact le_trans hsec (mul_comm B C ▸ mul_le_mul_of_nonneg_left (by linarith) hB_nn)
  · intro s hs
    have hs' : σ t ≤ s := hs
    have hst : σ₀ ≤ s - t := by linarith [hσ_sub_t, hs', mul_nonneg hα_pos.le ht]
    obtain ⟨hS_bd, hT_bd, _, _⟩ :=
      barChi_first_partials_bounds hσ₀ hr hχ₀ hχ₁ hχ₀'_lim hBdd hχ₁_lim ht hst
    have hpow_st : (s - t) ^ (-r) ≤ m₀ ^ (-r) * (1 + t) ^ (-r) := by
      have h1 : (s - t) ^ (-r) ≤ (m₀ * (1 + t)) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hm₀_pos (by linarith))
          (by linarith [hσ_sub_m₀, hs']) (neg_nonpos.mpr hr.le)
      rwa [Real.mul_rpow hm₀_pos.le (by linarith)] at h1
    have hC₂_ge : 4 * (B / r) * m₀ ^ (-r) ≤ C * B := by
      rw [show 4 * (B / r) * m₀ ^ (-r) = (4 * m₀ ^ (-r) / r) * B by ring]
      exact mul_le_mul_of_nonneg_right hC₂ hB_nn
    rw [(hE_eq s hs).1, (hE_eq s hs).2.1]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_st hBr_nn)
      (by norm_num : (0 : ℝ) ≤ 2)
    have hrhs := mul_le_mul_of_nonneg_right hC₂_ge hpow_nn
    linarith [show 2 * ((2 * B / r) * (m₀ ^ (-r) * (1 + t) ^ (-r))) =
      (4 * (B / r) * m₀ ^ (-r)) * (1 + t) ^ (-r) by ring]
  · exact le_trans hderiv_C₃
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃ hB_nn) hpow_nn)
  · intro s hs
    rw [N_inext_eq_top hico_top ht hs]
    set N_ext := fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)
    set σ' := derivWithin σ (Set.Ici 0) t
    set D_inf := p.τ + σ₁_inf ^ 2 * (p.N₁ - p.τ)
    have hD_inf_gt : 1 < D_inf := by
      have hmul := mul_lt_mul_of_pos_right (one_lt_pow₀ hσ₁_gt two_ne_zero) hN₁τ_pos
      dsimp only [D_inf]; linarith [p.hN₁_gt_one]
    have hD_inf_pos : 0 < D_inf := by linarith
    have hdiv_le : |((N_ext + σ' ^ 2 * (p.N₁ - N_ext)) * D_inf⁻¹ - 1)| ≤
        |(N_ext + σ' ^ 2 * (p.N₁ - N_ext)) - D_inf| := by
      rw [show (N_ext + σ' ^ 2 * (p.N₁ - N_ext)) * D_inf⁻¹ - 1 =
        ((N_ext + σ' ^ 2 * (p.N₁ - N_ext)) - D_inf) / D_inf by field_simp [hD_inf_pos.ne'],
        abs_div, abs_of_pos hD_inf_pos]
      exact div_le_self (abs_nonneg _) hD_inf_gt.le
    have hident : (N_ext + σ' ^ 2 * (p.N₁ - N_ext)) - D_inf =
        (N_ext - p.τ) * (1 - σ' ^ 2) + (σ' ^ 2 - σ₁_inf ^ 2) * (p.N₁ - p.τ) := by
      dsimp only [D_inf]; ring
    have hσ'_eq : σ' = fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) / (p.N₁ - N_ext) :=
      derivWithin_Ici_σ_eq_barChi hico_top ht
    have hσ'_bounds : 1 + α ≤ σ' ∧ σ' ≤ 4 * σ₁ := by
      rw [hσ'_eq]; exact ⟨hb_front.2.1, hb_front.2.2.1⟩
    have h1mσ_le : |1 - σ' ^ 2| ≤ 1 + (4 * σ₁) ^ 2 := by
      have hsq_nn : 0 ≤ σ' ^ 2 := sq_nonneg σ'
      have hsq_le : σ' ^ 2 ≤ (4 * σ₁) ^ 2 :=
        sq_le_sq' (by linarith [hσ'_bounds.1, hσ'_bounds.2, hα_pos]) hσ'_bounds.2
      rw [abs_le]; constructor <;> linarith
    have hσ'_ratio_le : |σ' / σ₁_inf - 1| ≤ 1 / 2 := by
      rw [hσ'_eq]
      exact le_trans hb_front.1 ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
    have hσ'_sum_le : |σ' / σ₁_inf + 1| ≤ 3 := by
      have hbd := abs_le.mp hσ'_ratio_le; rw [abs_le]; constructor <;> linarith
    have hsq_diff_le : |σ' ^ 2 - σ₁_inf ^ 2| ≤ 12 * σ₁ ^ 2 * |σ' / σ₁_inf - 1| := by
      have heq : σ' ^ 2 - σ₁_inf ^ 2 = σ₁_inf ^ 2 * (σ' / σ₁_inf - 1) * (σ' / σ₁_inf + 1) := by
        field_simp [hσ₁_gt.ne']; ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ₁_inf)]
      have hsq_inf : σ₁_inf ^ 2 ≤ 4 * σ₁ ^ 2 :=
        le_trans (sq_le_sq' (by linarith) hσ₁_high) (by ring_nf; rfl)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hsq_inf (abs_nonneg (σ' / σ₁_inf - 1)))
        hσ'_sum_le (abs_nonneg _) (by positivity)
      linarith [show 4 * σ₁ ^ 2 * |σ' / σ₁_inf - 1| * 3 = 12 * σ₁ ^ 2 * |σ' / σ₁_inf - 1| by ring]
    have hterm1 : |(N_ext - p.τ) * (1 - σ' ^ 2)| ≤
        (1 + (4 * σ₁) ^ 2) * (2 * m₀ ^ (-r) / r) * B * (1 + t) ^ (-r) := by
      rw [abs_mul]; linarith [mul_le_mul hS_front_decay h1mσ_le (abs_nonneg _) (by positivity)]
    have hterm2 : |(σ' ^ 2 - σ₁_inf ^ 2) * (p.N₁ - p.τ)| ≤
        12 * σ₁ ^ 2 * (p.N₁ - p.τ) * C₃ * B * (1 + t) ^ (-r) := by
      rw [abs_mul, abs_of_pos hN₁τ_pos]
      have h1 := le_trans hsq_diff_le (mul_le_mul_of_nonneg_left hderiv_C₃ (by positivity))
      linarith [mul_le_mul_of_nonneg_right h1 hN₁τ_pos.le]
    have htri : |(N_ext - p.τ) * (1 - σ' ^ 2) + (σ' ^ 2 - σ₁_inf ^ 2) * (p.N₁ - p.τ)| ≤
        C * B * (1 + t) ^ (-r) := by
      have h1 := abs_add_le ((N_ext - p.τ) * (1 - σ' ^ 2)) ((σ' ^ 2 - σ₁_inf ^ 2) * (p.N₁ - p.τ))
      have hC_ge := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₄ hB_nn) hpow_nn
      linarith
    rw [hident] at hdiv_le
    exact le_trans hdiv_le htri

/-! ### 4. Repaired Theorem 4.2 (`ζ = 0`) -/

/-- Theorem 4.2 (`t:asymptotic_stability`, `LongMotionSLStrings2.tex:1267-1290`), repaired orbital
asymptotic stability for `ζ = 0`: for any standing parameters `p` with `p.ζ = 0`, any
`(σ₀, σ₁) ∈ (0, ∞) × (1, ∞)`, and any decay rate `r > 0`, there exist `ε₀ > 0` and `C > 0`
(depending on `p, σ₀, σ₁, r`) such that for every `ε < ε₀` and every classical shock front initial
data `(χ₀, χ₁, N₀)` at shock front `σ₀` whose weighted perturbation
`B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r` is bounded above and satisfies `B < ε`, the unique
maximal classical shock solution `(T_+, χ, N, σ)` exists globally (`T_+ = ⊤`) and approaches a
piecewise-constant stretched motion with `σ₁_inf > 1`, `|σ₁_inf / σ₁ - 1| ≤ C * ε`, and sharp
`(1 + t)^(-r)` decay bounds for every `t ∈ [0, ∞)`. -/
theorem zeroZeta_asymptotic_stability (p : StringParams) (hζ : p.ζ = 0)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε < ε₀,
      ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
        IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ →
        BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) →
        zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε →
        ∀ {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ},
          IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ →
          T_plus = ⊤ ∧
            ∃ σ₁_inf : ℝ, 1 < σ₁_inf ∧
              |σ₁_inf / σ₁ - 1| ≤ C * ε ∧
              let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
              let E := extensibleRegion σ (Set.Ici (0 : ℝ))
              ∀ t ∈ Set.Ici (0 : ℝ),
                (∀ s ∈ Set.Ici (σ t),
                  s ^ (r + 1) * (|partialS E (partialS E χ) (s, t)| +
                    |partialT E (partialS E χ) (s, t)|) ≤ C * B) ∧
                (∀ s ∈ Set.Ici (σ t),
                  |partialS E χ (s, t) - p.τ| +
                    |partialT E χ (s, t) - σ₁_inf * (p.N₁ - p.τ)| ≤ C * B * (1 + t) ^ (-r)) ∧
                |derivWithin σ (Set.Ici 0) t / σ₁_inf - 1| ≤ C * B * (1 + t) ^ (-r) ∧
                (∀ s ∈ Set.Ico 0 (σ t),
                  |N (s, t) * (p.τ + σ₁_inf ^ 2 * (p.N₁ - p.τ))⁻¹ - 1| ≤
                    C * B * (1 + t) ^ (-r)) := by
  have hN₁τ_pos : 0 < p.N₁ - p.τ := sub_pos.mpr p.hτ_lt_N₁
  let ε₁_bd : ℝ := min (p.τ - p.η) (p.N₁ - p.τ) / 6
  let ε₂_bd : ℝ := ((σ₁ - 1) / 2) * (p.N₁ - p.τ)
  let ε₃_bd : ℝ := (p.N₁ - p.τ) * (σ₁ - 1) / (12 * (1 + 2 * σ₁) * (σ₁ + 1))
  have hε₁_pos : 0 < ε₁_bd := by
    dsimp only [ε₁_bd]
    have hgap : 0 < min (p.τ - p.η) (p.N₁ - p.τ) := lt_min (sub_pos.mpr p.hη_lt_τ) hN₁τ_pos
    positivity
  have hε₂_pos : 0 < ε₂_bd := mul_pos (by linarith) hN₁τ_pos
  have hε₃_pos : 0 < ε₃_bd := div_pos (mul_pos hN₁τ_pos (sub_pos.mpr hσ₁)) (by nlinarith)
  let ε₀ : ℝ := min ε₁_bd (min ε₂_bd ε₃_bd)
  let m₀ : ℝ := min σ₀ ((σ₁ - 1) / 4)
  let C₀ : ℝ := 1 / (σ₁ * (p.N₁ - p.τ))
  let C₁ : ℝ := 1 + (((σ₁ - 1) / 4) / (4 * σ₁)) ^ (-r - 1)
  let C₂ : ℝ := 4 * m₀ ^ (-r) / r
  let C₃ : ℝ := 8 * (1 + 2 * σ₁) * m₀ ^ (-r) / (r * (p.N₁ - p.τ))
  let C₄ : ℝ := (1 + (4 * σ₁) ^ 2) * (2 * m₀ ^ (-r) / r) + 12 * σ₁ ^ 2 * (p.N₁ - p.τ) * C₃
  let C : ℝ := max C₀ (max C₁ (max C₂ (max C₃ C₄)))
  have hC₀_pos : 0 < C₀ := div_pos one_pos (mul_pos (by linarith) hN₁τ_pos)
  refine ⟨ε₀, lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos),
    C, lt_of_lt_of_le hC₀_pos (le_max_left _ _), ?_⟩
  intro ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax
  have hε_pos : 0 < ε :=
    lt_of_le_of_lt (zeroZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd) hB_lt
  have hε_le₁ : ε ≤ ε₁_bd := le_trans hε.le (min_le_left _ _)
  have hε_le₂ : ε ≤ ε₂_bd := le_trans hε.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le₃ : ε ≤ ε₃_bd := le_trans hε.le (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨σ₁_inf, hσ₁_gt, hσ₁_low, hσ₁_high, hχ₁_lim, hratio₀⟩ :=
    asymp_speed_bounds p hσ₀ hσ₁ hr hdata.hχ₁_smooth hBdd hB_lt hε_le₂
  have hratio : |σ₁_inf / σ₁ - 1| ≤ C * ε :=
    le_trans hratio₀ (mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le)
  have hchar : ∀ s t : ℝ, 0 ≤ t → σ₀ ≤ s - t →
      let u_s := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0)
      let u_t := fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1)
      let v := u_t / (p.N₁ - u_s)
      p.η < u_s ∧ u_s < p.N₁ ∧ |v / σ₁_inf - 1| ≤ (σ₁ - 1) / (2 * (σ₁ + 1)) ∧
        1 + (σ₁ - 1) / 4 ≤ v ∧ v ≤ 4 * σ₁ ∧
        |v / σ₁_inf - 1| ≤ (2 * (1 + 2 * σ₁) / (p.N₁ - p.τ)) *
          (|u_t - σ₁_inf * (p.N₁ - p.τ)| + |u_s - p.τ|) := fun s t ht hst ↦
    zeroZeta_char_bounds p hσ₀ hσ₁ hr hσ₁_low hσ₁_high hσ₁_gt hdata.hχ₀_smooth
      hdata.hχ₁_smooth hdata.hχ₀'_lim hBdd hχ₁_lim hB_lt hε_le₁ hε_le₃ ht hst
  have hT_eq_top : T_plus = ⊤ :=
    zeroZeta_global_of_char_bounds hζ hdata (by linarith : 0 < (σ₁ - 1) / 4) hmax
      (fun s t ht hst ↦ let hb := hchar s t ht hst; ⟨hb.1, hb.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)
  have hico_top : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ ⊤ χ N σ :=
    hT_eq_top ▸ hmax.isShockSolutionOnIco
  have hC₁ : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₂ : C₂ ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC₃ : C₃ ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC₄ : C₄ ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨hT_eq_top, σ₁_inf, hσ₁_gt, hratio, ?_⟩
  dsimp only
  intro t ht
  exact zeroZeta_decay_at_time p hσ₀ hσ₁ hr hσ₁_gt hσ₁_high hdata.hχ₀_smooth hdata.hχ₁_smooth
    hdata.hχ₀'_lim hBdd hχ₁_lim hico_top (fun s t ht hst ↦ (hchar s t ht hst).2.2)
    hC₁ hC₂ hC₃ hC₄ (Set.mem_Ici.mp ht)

/-- `sSup`-form corollary of `zeroZeta_asymptotic_stability` (Theorem 4.2, `t:asymptotic_stability`,
`LongMotionSLStrings2.tex:1267-1290`), expressing the spatial and inextensible-segment estimates
via `sSup` together with `BddAbove` guards for each supremum. -/
theorem zeroZeta_asymptotic_stability_sSup (p : StringParams) (hζ : p.ζ = 0)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε < ε₀,
      ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
        IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ →
        BddAbove (zeroZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) →
        zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε →
        ∀ {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ},
          IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ →
          T_plus = ⊤ ∧
            ∃ σ₁_inf : ℝ, 1 < σ₁_inf ∧
              |σ₁_inf / σ₁ - 1| ≤ C * ε ∧
              let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
              let E := extensibleRegion σ (Set.Ici (0 : ℝ))
              ∀ t ∈ Set.Ici (0 : ℝ),
                (BddAbove ((fun s ↦ s ^ (r + 1) * (|partialS E (partialS E χ) (s, t)| +
                    |partialT E (partialS E χ) (s, t)|)) '' Set.Ici (σ t)) ∧
                  sSup ((fun s ↦ s ^ (r + 1) * (|partialS E (partialS E χ) (s, t)| +
                    |partialT E (partialS E χ) (s, t)|)) '' Set.Ici (σ t)) ≤ C * B) ∧
                (BddAbove ((fun s ↦ |partialS E χ (s, t) - p.τ| +
                    |partialT E χ (s, t) - σ₁_inf * (p.N₁ - p.τ)|) '' Set.Ici (σ t)) ∧
                  sSup ((fun s ↦ |partialS E χ (s, t) - p.τ| +
                    |partialT E χ (s, t) - σ₁_inf * (p.N₁ - p.τ)|) '' Set.Ici (σ t)) ≤
                      C * B * (1 + t) ^ (-r)) ∧
                |derivWithin σ (Set.Ici 0) t / σ₁_inf - 1| ≤ C * B * (1 + t) ^ (-r) ∧
                (BddAbove ((fun s ↦ |N (s, t) * (p.τ + σ₁_inf ^ 2 * (p.N₁ - p.τ))⁻¹ - 1|) ''
                    Set.Ico 0 (σ t)) ∧
                  sSup ((fun s ↦ |N (s, t) * (p.τ + σ₁_inf ^ 2 * (p.N₁ - p.τ))⁻¹ - 1|) ''
                    Set.Ico 0 (σ t)) ≤ C * B * (1 + t) ^ (-r)) := by
  obtain ⟨ε₀, hε₀, C, hC, hmain⟩ := zeroZeta_asymptotic_stability p hζ hσ₀ hσ₁ hr
  refine ⟨ε₀, hε₀, C, hC, fun ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax ↦ ?_⟩
  obtain ⟨hT_eq, σ₁_inf, hσ₁_inf, hratio, hbounds⟩ := hmain ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt hmax
  refine ⟨hT_eq, σ₁_inf, hσ₁_inf, hratio, ?_⟩
  dsimp only
  intro t ht
  rw [Set.mem_Ici] at ht
  obtain ⟨h1, h2, h3, h4⟩ := hbounds t ht
  have hsol := (hT_eq ▸ hmax.isShockSolutionOnIco).on_Icc (by linarith : 0 < t + 1)
    (WithTop.coe_lt_top (t + 1))
  have hσ_pos : 0 < σ t := lt_of_lt_of_le hσ₀ (hsol.hσ_ge t ⟨ht, by linarith⟩)
  have hne_Ici : (Set.Ici (σ t)).Nonempty := ⟨σ t, Set.self_mem_Ici⟩
  have hne_Ico : (Set.Ico (0 : ℝ) (σ t)).Nonempty := ⟨0, le_rfl, hσ_pos⟩
  let B := zeroZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  refine ⟨⟨⟨C * B, by rintro _ ⟨s, hs, rfl⟩; exact h1 s hs⟩,
      csSup_le (hne_Ici.image _) (by rintro _ ⟨s, hs, rfl⟩; exact h1 s hs)⟩,
    ⟨⟨C * B * (1 + t) ^ (-r), by rintro _ ⟨s, hs, rfl⟩; exact h2 s hs⟩,
      csSup_le (hne_Ici.image _) (by rintro _ ⟨s, hs, rfl⟩; exact h2 s hs)⟩, h3,
    ⟨⟨C * B * (1 + t) ^ (-r), by rintro _ ⟨s, hs, rfl⟩; exact h4 s hs⟩,
      csSup_le (hne_Ico.image _) (by rintro _ ⟨s, hs, rfl⟩; exact h4 s hs)⟩⟩

/-! ### 5. Non-Vacuity Witness and Quantifier-Order Counterexample -/

private theorem bdd_sSup_Ici_one (f : ℝ → ℝ) (M : ℝ)
    (hM : ∀ s ∈ Set.Ici (1 : ℝ), f s ≤ M) (hf1 : f 1 = M) :
    BddAbove (f '' Set.Ici 1) ∧ sSup (f '' Set.Ici 1) = M := by
  have hbdd : BddAbove (f '' Set.Ici 1) := ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s hs⟩
  exact ⟨hbdd, le_antisymm
    (csSup_le ⟨f 1, 1, Set.self_mem_Ici, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hM s hs))
    (hf1 ▸ le_csSup hbdd ⟨1, Set.self_mem_Ici, rfl⟩)⟩

private noncomputable def nvChi0 (δ s : ℝ) : ℝ :=
  if s ≤ 1 then 2 * s else 2 + (s - 1) + δ * (1 - 1 / s)

private noncomputable def nvN0 (δ s : ℝ) : ℝ :=
  if s < 1 then (1 + δ) + (2 / (1 - δ)) ^ 2 * (1 - δ) else 1 + δ / s ^ 2

private theorem nvChi0_eq_on {δ : ℝ} :
    Set.EqOn (nvChi0 δ) (fun s : ℝ ↦ 2 + (s - 1) + δ * (1 - 1 / s)) (Set.Ici 1) := fun s hs ↦ by
  rw [Set.mem_Ici] at hs; dsimp only [nvChi0]
  split_ifs with hle
  · have : s = 1 := le_antisymm hle hs; subst this; norm_num
  · rfl

private theorem nvChi0_derivWithin {δ s : ℝ} (hs : s ∈ Set.Ici (1 : ℝ)) :
    derivWithin (nvChi0 δ) (Set.Ici 1) s = 1 + δ / s ^ 2 := by
  have hs0 : s ≠ 0 := by rw [Set.mem_Ici] at hs; linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 + (x - 1)) 1 s := by
    simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).const_add (2 : ℝ)
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 - 1 / x) (1 / s ^ 2) s := by
    refine (((hasDerivAt_inv hs0).const_sub (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [one_div])).congr_deriv (by ring)
  have hd : HasDerivAt (fun x : ℝ ↦ 2 + (x - 1) + δ * (1 - 1 / x)) (1 + δ / s ^ 2) s :=
    (hlin.fun_add (hinv.const_mul δ)).congr_deriv (by ring)
  rw [derivWithin_congr nvChi0_eq_on (nvChi0_eq_on hs)]
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 s hs)

private theorem nvChi0_second_derivWithin {δ s : ℝ} (hs : s ∈ Set.Ici (1 : ℝ)) :
    derivWithin (derivWithin (nvChi0 δ) (Set.Ici 1)) (Set.Ici 1) s = -2 * δ / s ^ 3 := by
  have hs_pos : 0 < s := lt_of_lt_of_le one_pos (Set.mem_Ici.mp hs)
  have hcongr : Set.EqOn (derivWithin (nvChi0 δ) (Set.Ici 1))
      (fun x : ℝ ↦ 1 + δ * x ^ (-2 : ℝ)) (Set.Ici 1) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le one_pos (Set.mem_Ici.mp hx)
    dsimp only; rw [nvChi0_derivWithin hx, show x ^ (-2 : ℝ) = (x ^ 2)⁻¹ by
      rw [Real.rpow_neg hx_pos.le]; norm_num, div_eq_mul_inv]
  have hrp := ((Real.hasDerivAt_rpow_const (p := (-2 : ℝ))
    (Or.inl hs_pos.ne')).const_mul δ).const_add (1 : ℝ)
  have hexp : s ^ ((-2 : ℝ) - 1) = (s ^ 3)⁻¹ := by
    rw [show (-2 : ℝ) - 1 = -(3 : ℝ) by norm_num, Real.rpow_neg hs_pos.le]; norm_num
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + δ * x ^ (-2 : ℝ)) (-2 * δ / s ^ 3) s :=
    hrp.congr_deriv (by rw [hexp]; ring)
  rw [derivWithin_congr hcongr (hcongr hs)]
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 s hs)

/-- Non-vacuity check for `zeroZeta_asymptotic_stability`: concrete classical shock front initial
data for `StringParams.exampleZeroZeta` with `(σ₀, σ₁, r) = (1, 2, 1)`, nontrivial curvature
`χ₀''(1) ≠ 0`, and strictly positive weighted perturbation `0 < B < ε`, yielding a global maximal
solution `T_+ = ⊤` satisfying all four asymptotic decay estimates. -/
theorem zeroZeta_asymptotic_stability_nonvacuous :
    ∃ (χ₀ χ₁ N₀ : ℝ → ℝ) (ε C σ₁_inf : ℝ) (T_plus : WithTop ℝ)
      (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
      0 < ε ∧ 0 < C ∧
      IsShockFrontInitialData StringParams.exampleZeroZeta χ₀ χ₁ N₀ 1 ∧
      BddAbove (zeroZetaWeightPoint StringParams.exampleZeroZeta χ₀ χ₁ 1 2 1 '' Set.Ici 1) ∧
      0 < zeroZetaPerturbation StringParams.exampleZeroZeta χ₀ χ₁ 1 2 1 ∧
      zeroZetaPerturbation StringParams.exampleZeroZeta χ₀ χ₁ 1 2 1 < ε ∧
      derivWithin (derivWithin χ₀ (Set.Ici 1)) (Set.Ici 1) 1 ≠ 0 ∧
      IsMaximalShockSolution StringParams.exampleZeroZeta χ₀ χ₁ N₀ 1 T_plus χ N σ ∧
      T_plus = ⊤ ∧ 1 < σ₁_inf ∧
      |σ₁_inf / 2 - 1| ≤ C * ε ∧
      let B := zeroZetaPerturbation StringParams.exampleZeroZeta χ₀ χ₁ 1 2 1
      let E := extensibleRegion σ (Set.Ici (0 : ℝ))
      ∀ t ∈ Set.Ici (0 : ℝ),
        (∀ s ∈ Set.Ici (σ t),
          s ^ (1 + 1 : ℝ) * (|partialS E (partialS E χ) (s, t)| +
            |partialT E (partialS E χ) (s, t)|) ≤ C * B) ∧
        (∀ s ∈ Set.Ici (σ t),
          |partialS E χ (s, t) - StringParams.exampleZeroZeta.τ| +
            |partialT E χ (s, t) -
              σ₁_inf * (StringParams.exampleZeroZeta.N₁ -
                StringParams.exampleZeroZeta.τ)| ≤ C * B * (1 + t) ^ (-(1 : ℝ))) ∧
        |derivWithin σ (Set.Ici 0) t / σ₁_inf - 1| ≤ C * B * (1 + t) ^ (-(1 : ℝ)) ∧
        (∀ s ∈ Set.Ico 0 (σ t),
          |N (s, t) * (StringParams.exampleZeroZeta.τ +
            σ₁_inf ^ 2 * (StringParams.exampleZeroZeta.N₁ -
              StringParams.exampleZeroZeta.τ))⁻¹ - 1| ≤ C * B * (1 + t) ^ (-(1 : ℝ))) := by
  let p := StringParams.exampleZeroZeta
  obtain ⟨ε₀, hε₀, C, hC, hmain⟩ :=
    zeroZeta_asymptotic_stability p StringParams.exampleZeroZeta_ζ one_pos one_lt_two one_pos
  set ε : ℝ := min (ε₀ / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  have hε_le : ε ≤ 1 / 4 := min_le_right _ _
  set δ : ℝ := ε / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 32 := by dsimp only [δ]; linarith
  let χ₀ := nvChi0 δ
  let χ₁ := simpleInitialChi1 1 (fun _ ↦ 2)
  let N₀ := nvN0 δ
  have hχ₁_eq : Set.EqOn χ₁ (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ici 1) := fun s hs ↦ by
    dsimp only [χ₁]; rw [simpleInitialChi1_def]; simp [not_lt.mpr hs]
  have hN₀_eq : Set.EqOn N₀ (fun s : ℝ ↦ 1 + δ / s ^ 2) (Set.Ici 1) := fun s hs ↦ by
    dsimp only [N₀, nvN0]; simp [not_lt.mpr hs]
  have hspeed : initialShockSpeed p χ₀ χ₁ 1 = 2 / (1 - δ) := by
    rw [initialShockSpeed_def, nvChi0_derivWithin Set.self_mem_Ici, hχ₁_eq Set.self_mem_Ici]
    simp only [p, StringParams.exampleZeroZeta_N₁]; ring
  have hinv_c2 : ContDiffOn ℝ 2 (fun s : ℝ ↦ (1 : ℝ) / s) (Set.Ici 1) :=
    contDiffOn_const.div contDiffOn_id fun s hs ↦ by rw [Set.mem_Ici] at hs; linarith
  have hχ₀_c2 : ContDiffOn ℝ 2 χ₀ (Set.Ici 1) :=
    (((contDiff_const.add (contDiff_id.sub contDiff_const)).contDiffOn).add
      (contDiffOn_const.mul (contDiffOn_const.sub hinv_c2))).congr nvChi0_eq_on
  have hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ 1 := by
    have hinv2_c1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ δ / s ^ 2) (Set.Ici 1) :=
      contDiffOn_const.div (contDiffOn_id.pow 2) fun s hs ↦ by
        rw [Set.mem_Ici] at hs; exact pow_ne_zero 2 (by linarith)
    refine
      { hσ₀_pos := one_pos
        hχ₀_cont := by
          have hc1 : ContinuousOn χ₀ (Set.Icc 0 1) :=
            (continuousOn_const.mul continuousOn_id : ContinuousOn (fun s : ℝ ↦ 2 * s)
              (Set.Icc 0 1)).congr fun s hs ↦ by simp [χ₀, nvChi0, hs.2]
          rw [← Set.Icc_union_Ici_eq_Ici zero_le_one]
          exact hc1.union_of_isClosed hχ₀_c2.continuousOn isClosed_Icc isClosed_Ici
        hχ₀_smooth := hχ₀_c2
        hχ₁_smooth := contDiff_const.contDiffOn.congr hχ₁_eq
        hN₀_smooth := (contDiffOn_const.add hinv2_c1).congr hN₀_eq
        hN₀_eq := fun s hs ↦ by rw [hN₀_eq hs, nvChi0_derivWithin hs]
        hN₀_bounds := fun s hs ↦ by
          rw [hN₀_eq hs]; rw [Set.mem_Ici] at hs
          have hpos : 0 < δ / s ^ 2 := div_pos hδ_pos (sq_pos_of_pos (by linarith))
          have hle_δ : δ / s ^ 2 ≤ δ := div_le_self hδ_pos.le (one_le_pow₀ hs)
          simp only [p, StringParams.exampleZeroZeta_η, StringParams.exampleZeroZeta_N₁]
          constructor <;> linarith
        hχ₀'_lim := by
          have hlim : Tendsto (fun s : ℝ ↦ 1 + δ / s ^ 2) atTop (nhds 1) := by
            simpa using tendsto_const_nhds.add
              (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (α := ℝ) two_ne_zero))
          rw [StringParams.exampleZeroZeta_τ]
          exact hlim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦
            (nvChi0_derivWithin hs).symm)
        hχ₁'_lim := by
          have hd : ∀ s ∈ Set.Ici (1 : ℝ), derivWithin χ₁ (Set.Ici 1) s = 0 := fun s hs ↦ by
            rw [derivWithin_congr hχ₁_eq (hχ₁_eq hs)]
            exact (hasDerivWithinAt_const s (Set.Ici 1) (2 : ℝ)).derivWithin
              (uniqueDiffOn_Ici 1 s hs)
          rw [StringParams.exampleZeroZeta_ζ]
          exact tendsto_const_nhds.congr'
            ((eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦ (hd s hs).symm)
        hχ₀_at_σ₀ := by simp [χ₀, nvChi0, p]
        hσ₁_gt_one := by rw [hspeed, one_lt_div (by linarith)]; linarith
        hχ₀_inext := fun s hs ↦ by simp [χ₀, nvChi0, hs.2, p]
        hχ₁_inext := fun s hs ↦ by simp [χ₁, simpleInitialChi1_def, hs.2]
        hN₀_inext := fun s hs ↦ by
          rw [hspeed, hN₀_eq Set.self_mem_Ici]
          simp only [N₀, nvN0, hs.2, ↓reduceIte, p, StringParams.exampleZeroZeta_N₁]; ring }
  have hwt_val : ∀ s ∈ Set.Ici (1 : ℝ),
      zeroZetaWeightPoint p χ₀ χ₁ 1 2 1 s = δ / s ^ 2 + 2 * δ / s := fun s hs ↦ by
    rw [Set.mem_Ici] at hs
    have hs_pos : 0 < s := by linarith
    have hd1 : derivWithin χ₁ (Set.Ici 1) s = 0 := by
      rw [derivWithin_congr hχ₁_eq (hχ₁_eq hs)]
      exact (hasDerivWithinAt_const s (Set.Ici 1) (2 : ℝ)).derivWithin (uniqueDiffOn_Ici 1 s hs)
    rw [zeroZetaWeightPoint_def, nvChi0_derivWithin hs, nvChi0_second_derivWithin hs,
      hχ₁_eq hs, hd1]
    simp only [p, StringParams.exampleZeroZeta_τ, StringParams.exampleZeroZeta_N₁]
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (1 + δ / s ^ 2) - 1 = δ / s ^ 2 by ring,
      abs_of_pos (div_pos hδ_pos (sq_pos_of_pos hs_pos)),
      show -2 * δ / s ^ 3 = -(2 * δ / s ^ 3) by ring, abs_neg,
      abs_of_pos (div_pos (by linarith) (pow_pos hs_pos 3)),
      show (2 : ℝ) - 2 * (2 - 1) = 0 by norm_num, abs_zero]
    field_simp [hs_pos.ne']; ring
  obtain ⟨hBdd, hB_eq⟩ := bdd_sSup_Ici_one (zeroZetaWeightPoint p χ₀ χ₁ 1 2 1) (3 * δ)
    (fun s hs ↦ by
      rw [hwt_val s hs]; rw [Set.mem_Ici] at hs
      linarith [div_le_self hδ_pos.le (one_le_pow₀ hs : 1 ≤ s ^ 2),
        div_le_self (by linarith : 0 ≤ 2 * δ) hs])
    (by rw [hwt_val 1 Set.self_mem_Ici]; norm_num; ring)
  rw [← zeroZetaPerturbation_def] at hB_eq
  have hB_pos : 0 < zeroZetaPerturbation p χ₀ χ₁ 1 2 1 := by rw [hB_eq]; linarith
  have hB_lt : zeroZetaPerturbation p χ₀ χ₁ 1 2 1 < ε := by rw [hB_eq]; dsimp only [δ]; linarith
  have hcurv_ne : derivWithin (derivWithin χ₀ (Set.Ici 1)) (Set.Ici 1) 1 ≠ 0 := by
    rw [nvChi0_second_derivWithin Set.self_mem_Ici]; norm_num; exact hδ_pos.ne'
  obtain ⟨T_plus, _, _, χ, N, σ, hmax⟩ := maximal_shock_solution_exists hdata
  obtain ⟨hT_eq, σ₁_inf, hσ₁_inf, hratio, hbounds⟩ :=
    hmain ε hε_lt χ₀ χ₁ N₀ hdata hBdd hB_lt hmax
  exact ⟨χ₀, χ₁, N₀, ε, C, σ₁_inf, T_plus, χ, N, σ, hε_pos, hC, hdata, hBdd, hB_pos, hB_lt,
    hcurv_ne, hmax, hT_eq, hσ₁_inf, hratio, hbounds⟩

/-- Counterexample showing that in orbital asymptotic stability for `ζ = 0`, the constants
`ε₀ > 0` and `C > 0` cannot be chosen independently of the decay exponent `r > 0`: for every
`ε₀ > 0` and `C > 0`, there exist `ε ∈ (0, ε₀)`, `r > 0`, and classical shock front initial data
`(χ₀, χ₁, N₀)` with `B < ε` whose global maximal shock solution violates the weighted
second-derivative estimate at `t = 1, s = σ(1)`. -/
theorem zeroZeta_quantifier_order_counterexample :
    ¬ (∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε < ε₀,
        ∀ (r : ℝ), 0 < r →
          ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
            IsShockFrontInitialData StringParams.exampleZeroZeta χ₀ χ₁ N₀ 1 →
            BddAbove (zeroZetaWeightPoint StringParams.exampleZeroZeta χ₀ χ₁ 1 2 r ''
              Set.Ici 1) →
            zeroZetaPerturbation StringParams.exampleZeroZeta χ₀ χ₁ 1 2 r < ε →
            ∀ {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ},
              IsMaximalShockSolution StringParams.exampleZeroZeta χ₀ χ₁ N₀ 1 T_plus χ N σ →
              T_plus = ⊤ ∧
                ∃ σ₁_inf : ℝ, 1 < σ₁_inf ∧
                  |σ₁_inf / 2 - 1| ≤ C * ε ∧
                  let B := zeroZetaPerturbation StringParams.exampleZeroZeta χ₀ χ₁ 1 2 r
                  let E := extensibleRegion σ (Set.Ici (0 : ℝ))
                  ∀ t ∈ Set.Ici (0 : ℝ),
                    (∀ s ∈ Set.Ici (σ t),
                      s ^ (r + 1) * (|partialS E (partialS E χ) (s, t)| +
                        |partialT E (partialS E χ) (s, t)|) ≤ C * B) ∧
                    (∀ s ∈ Set.Ici (σ t),
                      |partialS E χ (s, t) - StringParams.exampleZeroZeta.τ| +
                        |partialT E χ (s, t) -
                          σ₁_inf * (StringParams.exampleZeroZeta.N₁ -
                            StringParams.exampleZeroZeta.τ)| ≤ C * B * (1 + t) ^ (-r)) ∧
                    |derivWithin σ (Set.Ici 0) t / σ₁_inf - 1| ≤ C * B * (1 + t) ^ (-r) ∧
                    (∀ s ∈ Set.Ico 0 (σ t),
                      |N (s, t) * (StringParams.exampleZeroZeta.τ +
                        σ₁_inf ^ 2 * (StringParams.exampleZeroZeta.N₁ -
                          StringParams.exampleZeroZeta.τ))⁻¹ - 1| ≤ C * B * (1 + t) ^ (-r))) := by
  rintro ⟨ε₀, hε₀, C, hC, hclaim⟩
  let p := StringParams.exampleZeroZeta
  have hpow_lim : Tendsto (fun n : ℕ ↦ (4 / 3 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N₀_nat, hN₀_ge, hN₀_gt⟩ :=
    ((eventually_ge_atTop 1).and (hpow_lim.eventually (eventually_gt_atTop (2 * C)))).exists
  set r : ℝ := (N₀_nat : ℝ)
  have hr_ge : 1 ≤ r := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num]; exact Nat.cast_le.mpr hN₀_ge
  have hr : 0 < r := by linarith
  have hgrowth : C < (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ (r + 1) := by
    rw [show r + 1 = ((N₀_nat + 1 : ℕ) : ℝ) by push_cast [r]; ring, Real.rpow_natCast]
    have hstep : (4 / 3 : ℝ) ^ N₀_nat ≤ (4 / 3 : ℝ) ^ (N₀_nat + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ N₀_nat)
    linarith
  obtain ⟨ε_r, hε_r, _, _, hrep⟩ :=
    zeroZeta_asymptotic_stability p StringParams.exampleZeroZeta_ζ one_pos one_lt_two hr
  set ε : ℝ := min (ε₀ / 2) (min (ε_r / 2) (1 / 8))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (lt_min (half_pos hε_r) (by norm_num))
  have hε_lt₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  have hε_lt_r : ε < ε_r :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hε_r)
  have hε_le : ε ≤ 1 / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
  set δ : ℝ := ε / (2 * (1 + r))
  have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
  have hδ_le : δ ≤ 1 / 32 := by
    linarith [div_le_div_of_nonneg_left hε_pos.le (by norm_num : (0 : ℝ) < 4)
      (by linarith : 4 ≤ 2 * (1 + r))]
  let χ₀ : ℝ → ℝ := simpleInitialChi0 p 1
  let χ₁_ext : ℝ → ℝ := fun s ↦ 2 + δ * s ^ (-r)
  let χ₁ : ℝ → ℝ := simpleInitialChi1 1 χ₁_ext
  let N₀ : ℝ → ℝ := simpleInitialN0 p 1 χ₁_ext
  have hχ₁_ext_c1 : ContDiffOn ℝ 1 χ₁_ext (Set.Ici 1) :=
    contDiffOn_const.add (contDiffOn_const.mul fun s hs ↦
      (Real.contDiffAt_rpow_const
        (Or.inl (lt_of_lt_of_le one_pos (Set.mem_Ici.mp hs)).ne')).contDiffWithinAt)
  have hχ₁_ext_deriv : ∀ s ∈ Set.Ici (1 : ℝ),
      derivWithin χ₁_ext (Set.Ici 1) s = -δ * r * s ^ (-r - 1) := fun s hs ↦ by
    have hs0 : s ≠ 0 := by rw [Set.mem_Ici] at hs; linarith
    have hd : HasDerivAt χ₁_ext (-δ * r * s ^ (-r - 1)) s :=
      (((Real.hasDerivAt_rpow_const (p := -r) (Or.inl hs0)).const_mul δ).const_add
        (2 : ℝ)).congr_deriv (by ring)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 s hs)
  have hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ 1 := by
    apply simpleInitialData_isShockFrontInitialData p one_pos hχ₁_ext_c1
    · have hpow : Tendsto (fun s : ℝ ↦ s ^ (-r - 1)) atTop (nhds 0) := by
        simpa [show -(r + 1) = -r - 1 by ring] using
          tendsto_rpow_neg_atTop (by linarith : 0 < r + 1)
      have hlim : Tendsto (fun s : ℝ ↦ -δ * r * s ^ (-r - 1)) atTop (nhds 0) := by
        simpa [mul_assoc] using (tendsto_const_nhds (x := -δ * r)).mul hpow
      rw [StringParams.exampleZeroZeta_ζ]
      exact hlim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦
        (hχ₁_ext_deriv s hs).symm)
    · dsimp only [χ₁_ext, p]
      simp only [StringParams.exampleZeroZeta_N₁, StringParams.exampleZeroZeta_τ, Real.one_rpow,
        mul_one]; linarith
  have hχ₀_eq : Set.EqOn χ₀ (fun s : ℝ ↦ s + 1) (Set.Ici 1) := fun s hs ↦ by
    rw [Set.mem_Ici] at hs; dsimp only [χ₀]; rw [simpleInitialChi0_def]
    split_ifs with hle
    · have : s = 1 := le_antisymm hle hs; subst this; simp [p]; ring
    · simp [p]; ring
  have hχ₀_d1 : ∀ s ∈ Set.Ici (1 : ℝ), derivWithin χ₀ (Set.Ici 1) s = 1 := fun s hs ↦ by
    rw [derivWithin_congr hχ₀_eq (hχ₀_eq hs)]
    exact (by simpa using (hasDerivWithinAt_id s (Set.Ici 1)).add_const (1 : ℝ) :
      HasDerivWithinAt (fun x : ℝ ↦ x + 1) 1 (Set.Ici 1) s).derivWithin (uniqueDiffOn_Ici 1 s hs)
  have hχ₀_d2 : ∀ s ∈ Set.Ici (1 : ℝ),
      derivWithin (derivWithin χ₀ (Set.Ici 1)) (Set.Ici 1) s = 0 := fun s hs ↦ by
    rw [derivWithin_congr (fun x hx ↦ hχ₀_d1 x hx) (hχ₀_d1 s hs)]
    exact (hasDerivWithinAt_const s (Set.Ici 1) (1 : ℝ)).derivWithin (uniqueDiffOn_Ici 1 s hs)
  have hχ₁_eq : Set.EqOn χ₁ χ₁_ext (Set.Ici 1) := fun s hs ↦ by
    dsimp only [χ₁]; rw [simpleInitialChi1_def]; simp [not_lt.mpr hs]
  have hχ₁_d : ∀ s ∈ Set.Ici (1 : ℝ),
      derivWithin χ₁ (Set.Ici 1) s = -δ * r * s ^ (-r - 1) := fun s hs ↦ by
    rw [derivWithin_congr hχ₁_eq (hχ₁_eq hs)]; exact hχ₁_ext_deriv s hs
  have hwt_val : ∀ s ∈ Set.Ici (1 : ℝ),
      zeroZetaWeightPoint p χ₀ χ₁ 1 2 r s = δ * s ^ (-r) + δ * r := fun s hs ↦ by
    rw [Set.mem_Ici] at hs
    have hs_pos : 0 < s := by linarith
    rw [zeroZetaWeightPoint_def, hχ₀_d1 s hs, hχ₀_d2 s hs, hχ₁_eq hs, hχ₁_d s hs]
    dsimp only [χ₁_ext, p]
    simp only [StringParams.exampleZeroZeta_τ, StringParams.exampleZeroZeta_N₁]
    have hcancel : s ^ (r + 1) * s ^ (-r - 1) = 1 := by
      rw [← Real.rpow_add hs_pos]; ring_nf; exact Real.rpow_zero s
    rw [sub_self, abs_zero, mul_zero, add_zero, zero_add,
      show (2 + δ * s ^ (-r)) - 2 * (2 - 1) = δ * s ^ (-r) by ring,
      abs_of_pos (mul_pos hδ_pos (Real.rpow_pos_of_pos hs_pos (-r))),
      show -δ * r * s ^ (-r - 1) = -(δ * r * s ^ (-r - 1)) by ring, abs_neg,
      abs_of_pos (mul_pos (mul_pos hδ_pos hr) (Real.rpow_pos_of_pos hs_pos (-r - 1)))]
    calc δ * s ^ (-r) + s ^ (r + 1) * (δ * r * s ^ (-r - 1))
        = δ * s ^ (-r) + δ * r * (s ^ (r + 1) * s ^ (-r - 1)) := by ring
      _ = δ * s ^ (-r) + δ * r := by rw [hcancel, mul_one]
  obtain ⟨hBdd, hB_δ⟩ := bdd_sSup_Ici_one (zeroZetaWeightPoint p χ₀ χ₁ 1 2 r) (δ * (1 + r))
    (fun s hs ↦ by
      rw [hwt_val s hs]; rw [Set.mem_Ici] at hs
      have hpow : s ^ (-r) ≤ 1 := by
        simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos one_pos hs (neg_nonpos.mpr hr.le)
      linarith [mul_le_mul_of_nonneg_left hpow hδ_pos.le])
    (by rw [hwt_val 1 Set.self_mem_Ici, Real.one_rpow]; ring)
  set B := zeroZetaPerturbation p χ₀ χ₁ 1 2 r
  have hB_eq : B = ε / 2 := by
    rw [show B = zeroZetaPerturbation p χ₀ χ₁ 1 2 r from rfl, zeroZetaPerturbation_def, hB_δ]
    dsimp only [δ]; field_simp [(by linarith : 1 + r ≠ 0)]
  have hB_lt : B < ε := by rw [hB_eq]; linarith
  obtain ⟨T_plus, _, _, χ, N, σ, hmax⟩ := maximal_shock_solution_exists hdata
  obtain ⟨hT_eq, _, _, _, _⟩ := hrep ε hε_lt_r χ₀ χ₁ N₀ hdata hBdd hB_lt hmax
  obtain ⟨_, σ₁_inf, _, _, hbounds⟩ := hclaim ε hε_lt₀ r hr χ₀ χ₁ N₀ hdata hBdd hB_lt hmax
  have hico_top : IsShockSolutionOnIco p χ₀ χ₁ N₀ 1 ⊤ χ N σ :=
    hT_eq ▸ hmax.isShockSolutionOnIco
  have hderiv_top_bd : ∀ τ : ℝ, 0 < τ → (τ : WithTop ℝ) < ⊤ →
      1 ≤ deriv σ τ ∧ deriv σ τ ≤ 3 := fun τ hτ0 hτT ↦ by
    have hst : 1 ≤ σ τ - τ := hico_top.σ_sub_t_ge hτ0.le hτT
    have hplus : 1 ≤ σ τ + τ := by linarith
    have hS : fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (1, 0) =
        1 + (δ / 2) * ((σ τ + τ) ^ (-r) - (σ τ - τ) ^ (-r)) := by
      rw [fderiv_barChi_one_zero hdata.hχ₀_smooth hdata.hχ₁_smooth hτ0.le hst,
        hχ₀_d1 (σ τ + τ) hplus, hχ₀_d1 (σ τ - τ) hst, hχ₁_eq hplus, hχ₁_eq hst]
      dsimp only [χ₁_ext]; ring
    have hT : fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (0, 1) =
        2 + (δ / 2) * ((σ τ + τ) ^ (-r) + (σ τ - τ) ^ (-r)) := by
      rw [fderiv_barChi_zero_one hdata.hχ₀_smooth hdata.hχ₁_smooth hτ0.le hst,
        hχ₀_d1 (σ τ + τ) hplus, hχ₀_d1 (σ τ - τ) hst, hχ₁_eq hplus, hχ₁_eq hst]
      dsimp only [χ₁_ext]; ring
    have hpow_le : (σ τ + τ) ^ (-r) ≤ (σ τ - τ) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hr.le)
    have hpow_le_one : (σ τ - τ) ^ (-r) ≤ 1 := by
      simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos one_pos hst (neg_nonpos.mpr hr.le)
    have hS_le_one : fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (1, 0) ≤ 1 := by
      rw [hS]; linarith [mul_nonpos_of_nonneg_of_nonpos (half_pos hδ_pos).le (by linarith :
        (σ τ + τ) ^ (-r) - (σ τ - τ) ^ (-r) ≤ 0)]
    have hT_le_three : fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (0, 1) ≤ 3 := by
      have hmul := mul_le_mul (by linarith : δ / 2 ≤ 1 / 2)
        (by linarith : (σ τ + τ) ^ (-r) + (σ τ - τ) ^ (-r) ≤ 2)
        (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
        (by norm_num)
      rw [hT]; linarith
    have hgt_one := hico_top.deriv_σ_gt_one hτ0 hτT
    rw [hico_top.deriv_σ_eq_barChi hτ0 hτT]
    refine ⟨by rw [← hico_top.deriv_σ_eq_barChi hτ0 hτT]; exact hgt_one.le, ?_⟩
    have hden : 1 ≤ p.N₁ - fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (1, 0) := by
      simp only [p, StringParams.exampleZeroZeta_N₁]; linarith
    have hnum_nn : 0 ≤ fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (0, 1) := by
      rw [hT]
      have hmul := mul_nonneg (half_pos hδ_pos).le
        (add_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ σ τ + τ) (-r))
          (Real.rpow_nonneg (by linarith : 0 ≤ σ τ - τ) (-r)))
      linarith
    exact le_trans (div_le_self hnum_nn hden) hT_le_three
  have hσ1_ge : 2 ≤ σ 1 := by linarith [hico_top.σ_sub_t_ge zero_le_one (WithTop.coe_lt_top 1)]
  have hσ1_le : σ 1 ≤ 4 := by
    linarith [(σ_growth_bounds_of_deriv_bounds hico_top hderiv_top_bd zero_le_one
      (WithTop.coe_lt_top 1)).2]
  set E := extensibleRegion σ (Set.Ici (0 : ℝ))
  have hE1 := (hbounds 1 (Set.mem_Ici.mpr zero_le_one)).1 (σ 1) Set.self_mem_Ici
  have hpart := extensibleRegion_Ici_partials_eq_barChi hico_top zero_le_one le_rfl
  set s := σ 1
  have hst1 : 1 ≤ s - 1 := by linarith
  have hplus1 : 1 ≤ s + 1 := by linarith
  have hss_eq : partialS E (partialS E χ) (s, 1) =
      (δ * r / 2) * ((s - 1) ^ (-r - 1) - (s + 1) ^ (-r - 1)) := by
    rw [hpart.2.2.1, fderiv_fderiv_barChi_one_zero_one_zero hdata.hχ₀_smooth hdata.hχ₁_smooth
      zero_le_one hst1, hχ₀_d2 (s + 1) hplus1, hχ₀_d2 (s - 1) hst1, hχ₁_d (s + 1) hplus1,
      hχ₁_d (s - 1) hst1]; ring
  have hst_eq : partialT E (partialS E χ) (s, 1) =
      -((δ * r / 2) * ((s - 1) ^ (-r - 1) + (s + 1) ^ (-r - 1))) := by
    rw [hpart.2.2.2, fderiv_fderiv_barChi_one_zero_zero_one hdata.hχ₀_smooth hdata.hχ₁_smooth
      zero_le_one hst1, hχ₀_d2 (s + 1) hplus1, hχ₀_d2 (s - 1) hst1, hχ₁_d (s + 1) hplus1,
      hχ₁_d (s - 1) hst1]; ring
  have hpow_mono : (s + 1) ^ (-r - 1) ≤ (s - 1) ^ (-r - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have habs_sum : |partialS E (partialS E χ) (s, 1)| + |partialT E (partialS E χ) (s, 1)| =
      δ * r * (s - 1) ^ (-r - 1) := by
    rw [hss_eq, hst_eq, abs_neg,
      abs_of_nonneg (mul_nonneg (by positivity) (by linarith)),
      abs_of_nonneg (mul_nonneg (by positivity)
        (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)))]
    ring
  have hpow_ratio : (4 / 3 : ℝ) ^ (r + 1) ≤ s ^ (r + 1) * (s - 1) ^ (-r - 1) := by
    have hratio_ge : 4 / 3 ≤ s / (s - 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hs1_pos : 0 < s - 1 := by linarith
    have hs_pos : 0 < s := by linarith
    have hinv : (s - 1) ^ (-r - 1) = ((s - 1) ^ (r + 1))⁻¹ := by
      rw [show -r - 1 = -(r + 1) by ring, Real.rpow_neg hs1_pos.le]
    have hle : (4 / 3 : ℝ) ^ (r + 1) ≤ (s / (s - 1)) ^ (r + 1) :=
      Real.rpow_le_rpow (by norm_num) hratio_ge (by linarith)
    rwa [Real.div_rpow hs_pos.le hs1_pos.le (r + 1), div_eq_mul_inv (s ^ (r + 1)), ← hinv] at hle
  have hB_pos : 0 < B := by rw [hB_eq]; linarith
  have hhalf_B : B / 2 ≤ δ * r := by
    have h1 : B = δ * (1 + r) := by
      rw [hB_eq]; dsimp only [δ]; field_simp [(by linarith : 1 + r ≠ 0)]
    linarith only [h1, mul_le_mul_of_nonneg_left hr_ge hδ_pos.le]
  have hstrict : C * B < (B / 2) * (4 / 3 : ℝ) ^ (r + 1) := by
    have hmul := mul_lt_mul_of_pos_right hgrowth hB_pos
    linarith only [hmul, show ((1 / 2 : ℝ) * (4 / 3 : ℝ) ^ (r + 1)) * B =
      (B / 2) * (4 / 3 : ℝ) ^ (r + 1) by ring]
  have hmul1 : (B / 2) * (4 / 3 : ℝ) ^ (r + 1) ≤ (δ * r) * (s ^ (r + 1) * (s - 1) ^ (-r - 1)) :=
    mul_le_mul hhalf_B hpow_ratio (by positivity) (by positivity)
  have heq : (δ * r) * (s ^ (r + 1) * (s - 1) ^ (-r - 1)) =
      s ^ (r + 1) * (δ * r * (s - 1) ^ (-r - 1)) := by ring
  rw [habs_sum] at hE1
  linarith only [hE1, hstrict, hmul1, heq]

end

end Papers.arxiv_2102_07600
