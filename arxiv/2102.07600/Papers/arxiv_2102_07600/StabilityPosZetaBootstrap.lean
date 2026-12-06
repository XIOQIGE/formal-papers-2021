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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbation Norms, Tail Estimates, and Bootstrap for `ζ > 0`

Repaired and printed weighted initial-data perturbation norms for `ζ > 0`, initial-data tail
estimates, d'Alembert wave-extension bounds for `barChi`, half-open derivative identifications,
the integrating-factor formula for the shock front `σ(t)`, and the closed bootstrap argument on
`[0, T]` (`T < T(ζ)`) underlying Theorem 4.3.

## Main declarations

- `Papers.arxiv_2102_07600.posZetaWeightPoint`,
  `Papers.arxiv_2102_07600.posZetaPerturbation`,
  `Papers.arxiv_2102_07600.printedPosZetaWeightPoint`: repaired and printed weighted
  initial-data perturbation norms for `ζ > 0`.
- `Papers.arxiv_2102_07600.exists_chi1_asymptotic_speed`,
  `Papers.arxiv_2102_07600.barChi_first_partials_sub_le`,
  `Papers.arxiv_2102_07600.barChi_second_partials_sub_le`,
  `Papers.arxiv_2102_07600.barChi_rel_errors_at`: initial-data tail estimates and `barChi`
  partial-derivative error estimates.
- `Papers.arxiv_2102_07600.posZeta_bootstrap_on_Icc`: continuity bootstrap closing the relative
  shock-speed and `(T(ζ) - t) * (σ(t) - t)` bounds on `[0, T]` for `T < T(ζ)`.

## Source correspondence

- Initial-data tail bounds, d'Alembert estimates, and bootstrap claim in the proof of Theorem 4.3:
  `LongMotionSLStrings2.tex`, Section 4.2, Theorem 4.3
  (`t:asymptotic_stability_poszeta`, `eq:data_pert`–`eq:chi_pert_Tzeta`).

## Formalization Notes

- See `Papers/arxiv_2102_07600/StabilityPosZeta.lean` and
  `Papers/arxiv_2102_07600/StabilityPosZetaErrata.lean` for repairs (a)–(d) to Theorem 4.3.
-/

namespace Papers.arxiv_2102_07600

open Filter Set Topology

public section

/-! ### 1. Weighted Perturbation Definitions -/

/-- Repaired pointwise weighted perturbation expression at `s ∈ [σ₀, ∞)` for `ζ > 0`, centering
`χ₁(s)` around `ζ (s - σ₀) + σ₁ (N₁ - τ)` and `χ₁'(s)` around `ζ`. -/
noncomputable def posZetaWeightPoint (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r s : ℝ) : ℝ :=
  |derivWithin χ₀ (Set.Ici σ₀) s - p.τ| +
    s ^ (r + 2) * |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) s| +
    |χ₁ s - (p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ))| +
    s ^ (r + 2) * |derivWithin χ₁ (Set.Ici σ₀) s - p.ζ|

/-- Unfolding lemma for `posZetaWeightPoint`. -/
theorem posZetaWeightPoint_def (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r s : ℝ) :
    posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r s =
      |derivWithin χ₀ (Set.Ici σ₀) s - p.τ| +
        s ^ (r + 2) * |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) s| +
        |χ₁ s - (p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ))| +
        s ^ (r + 2) * |derivWithin χ₁ (Set.Ici σ₀) s - p.ζ| := (rfl)

/-- Repaired weighted initial-data perturbation norm `B` on `[σ₀, ∞)` for `ζ > 0`
(Theorem 4.3, `t:asymptotic_stability_poszeta`, `LongMotionSLStrings2.tex:1392-1396`). -/
noncomputable def posZetaPerturbation (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r : ℝ) : ℝ :=
  sSup (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀)

/-- Unfolding lemma for `posZetaPerturbation`. -/
theorem posZetaPerturbation_def (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r : ℝ) :
    posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r =
      sSup (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) := (rfl)

/-- Uncentered pointwise weighted perturbation expression for `ζ > 0` omitting the linear
background velocity `ζ (s - σ₀)` and its derivative `ζ`. -/
noncomputable def printedPosZetaWeightPoint (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r s : ℝ) : ℝ :=
  |derivWithin χ₀ (Set.Ici σ₀) s - p.τ| +
    s ^ (r + 2) * |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) s| +
    |χ₁ s - σ₁ * (p.N₁ - p.τ)| +
    s ^ (r + 2) * |derivWithin χ₁ (Set.Ici σ₀) s|

/-- Unfolding lemma for `printedPosZetaWeightPoint`. -/
theorem printedPosZetaWeightPoint_def (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r s : ℝ) :
    printedPosZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r s =
      |derivWithin χ₀ (Set.Ici σ₀) s - p.τ| +
        s ^ (r + 2) * |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) s| +
        |χ₁ s - σ₁ * (p.N₁ - p.τ)| +
        s ^ (r + 2) * |derivWithin χ₁ (Set.Ici σ₀) s| := (rfl)

/-- Nonnegativity of `posZetaWeightPoint` for `s ≥ 0`. -/
theorem posZetaWeightPoint_nonneg (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    (σ₀ σ₁ r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r s := by
  rw [posZetaWeightPoint_def]
  have hpow : 0 ≤ s ^ (r + 2) := Real.rpow_nonneg hs (r + 2)
  positivity

/-- Nonnegativity of `posZetaPerturbation` when `0 ≤ σ₀` and the image is bounded above. -/
theorem posZetaPerturbation_nonneg (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (σ₁ r : ℝ)
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀)) :
    0 ≤ posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r := by
  rw [posZetaPerturbation_def]
  have hmem : posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r σ₀ ∈
      posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀ :=
    Set.mem_image_of_mem _ Set.self_mem_Ici
  exact le_trans (posZetaWeightPoint_nonneg p χ₀ χ₁ σ₀ σ₁ r hσ₀) (le_csSup hBdd hmem)

/-- Pointwise domination by `posZetaPerturbation` for any `s ∈ [σ₀, ∞)`. -/
theorem posZetaWeightPoint_le_perturbation (p : StringParams) (χ₀ χ₁ : ℝ → ℝ)
    {σ₀ : ℝ} (σ₁ r : ℝ)
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    {s : ℝ} (hs : s ∈ Set.Ici σ₀) :
    posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r s ≤ posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r :=
  le_csSup hBdd (Set.mem_image_of_mem _ hs)

/-! ### 2. Initial-Data Tail Estimates and `barChi` Bounds -/

private theorem pz_weight_components_le {p : StringParams} {χ₀ χ₁ : ℝ → ℝ}
    {σ₀ σ₁ r x : ℝ} (hσ₀ : 0 ≤ σ₀)
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hx : x ∈ Set.Ici σ₀) :
    x ^ (r + 2) * |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) x| ≤
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ∧
      |χ₁ x - (p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ))| ≤
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ∧
      x ^ (r + 2) * |derivWithin χ₁ (Set.Ici σ₀) x - p.ζ| ≤
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ∧
      x ^ (r + 2) * (|derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) x| +
          |derivWithin χ₁ (Set.Ici σ₀) x - p.ζ|) ≤ posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r := by
  have hpt := posZetaWeightPoint_le_perturbation p χ₀ χ₁ σ₁ r hBdd hx
  rw [posZetaWeightPoint_def] at hpt
  have hpow := Real.rpow_nonneg (le_trans hσ₀ hx) (r + 2)
  have h1 : 0 ≤ |derivWithin χ₀ (Set.Ici σ₀) x - p.τ| := abs_nonneg _
  have h2 := mul_nonneg hpow
    (abs_nonneg (derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) x))
  have h3 := abs_nonneg (χ₁ x - (p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ)))
  have h4 := mul_nonneg hpow (abs_nonneg (derivWithin χ₁ (Set.Ici σ₀) x - p.ζ))
  exact ⟨by linarith only [hpt, h1, h3, h4], by linarith only [hpt, h1, h2, h4],
    by linarith only [hpt, h1, h2, h3], by rw [mul_add]; linarith only [hpt, h1, h3]⟩

private theorem integral_rpow_neg_two_sub_r {r s M : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsM : s ≤ M) :
    ∫ x in s..M, x ^ (-r - 2) = (s ^ (-r - 1) - M ^ (-r - 1)) / (r + 1) := by
  have hderiv : ∀ x ∈ Set.uIcc s M,
      HasDerivAt (fun y : ℝ ↦ -(y ^ (-r - 1)) / (r + 1)) (x ^ (-r - 2)) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hsM] at hx
    refine ((Real.hasDerivAt_rpow_const (p := -r - 1)
      (Or.inl (lt_of_lt_of_le hs hx.1).ne')).neg.div_const (r + 1)).congr_deriv ?_
    rw [show (-r - 1) - 1 = -r - 2 by ring]; field_simp [(by linarith : r + 1 ≠ 0)]; ring
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-r - 2)) (Set.uIcc s M) := by
    rw [Set.uIcc_of_le hsM]
    exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_of_lt_of_le hs hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring

private theorem halfLine_tail_diff_le {g : ℝ → ℝ} {σ₀ r B s M : ℝ}
    (hσ₀ : 0 < σ₀) (hr : 0 < r) (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀))
    (hbound : ∀ x ∈ Set.Ici σ₀, x ^ (r + 2) * |derivWithin g (Set.Ici σ₀) x| ≤ B)
    (hs : σ₀ ≤ s) (hsM : s ≤ M) :
    |g M - g s| ≤ (B / (r + 1)) * (s ^ (-r - 1) - M ^ (-r - 1)) := by
  let G := extendHalfLineC1 g σ₀; have hG := contDiff_extendHalfLineC1 hg
  have hftc : G M - G s = ∫ x in s..M, deriv G x :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hG.differentiable one_ne_zero x).hasDerivAt)
      ((hG.continuous_deriv le_rfl).intervalIntegrable s M)).symm
  dsimp only [G] at hftc
  rw [extendHalfLineC1_of_ge g (hs.trans hsM), extendHalfLineC1_of_ge g hs] at hftc
  have hnorm_le : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioc s M →
      ‖deriv G x‖ ≤ B * x ^ (-r - 2) := by
    filter_upwards with x hx
    have hx_ge := hs.trans hx.1.le; have hx_pos := hσ₀.trans_le hx_ge
    rw [Real.norm_eq_abs, deriv_extendHalfLineC1_of_ge hg hx_ge]
    have hinv : (x ^ (r + 2))⁻¹ = x ^ (-r - 2) := by rw [← Real.rpow_neg hx_pos.le]; ring_nf
    simpa [div_eq_mul_inv, hinv] using
      (le_div_iff₀' (Real.rpow_pos_of_pos hx_pos (r + 2))).mpr (hbound x hx_ge)
  have hcont : ContinuousOn (fun x : ℝ ↦ B * x ^ (-r - 2)) (Set.uIcc s M) := by
    rw [Set.uIcc_of_le hsM]; exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
      Or.inl ((hσ₀.trans_le hs).trans_le hx.1).ne')
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hsM hnorm_le hcont.intervalIntegrable
  rw [← hftc, Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_rpow_neg_two_sub_r hr (hσ₀.trans_le hs) hsM] at hnorm
  linarith only [hnorm, show B * ((s ^ (-r - 1) - M ^ (-r - 1)) / (r + 1)) =
    (B / (r + 1)) * (s ^ (-r - 1) - M ^ (-r - 1)) by ring]

private theorem halfLine_tail_limit_le {g : ℝ → ℝ} {σ₀ r B L s : ℝ}
    (hσ₀ : 0 < σ₀) (hr : 0 < r) (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀))
    (hbound : ∀ x ∈ Set.Ici σ₀, x ^ (r + 2) * |derivWithin g (Set.Ici σ₀) x| ≤ B)
    (hlim : Tendsto g atTop (nhds L)) (hs : σ₀ ≤ s) :
    |g s - L| ≤ (B / (r + 1)) * s ^ (-r - 1) := by
  have hrhs_pow : Tendsto (fun M : ℝ ↦ M ^ (-r - 1)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith only [hr] : 0 < r + 1)).congr fun M ↦ by congr 1; ring
  have hev : ∀ᶠ M in atTop, |g M - g s| ≤ (B / (r + 1)) * (s ^ (-r - 1) - M ^ (-r - 1)) :=
    (eventually_ge_atTop s).mono fun _ hM ↦ halfLine_tail_diff_le hσ₀ hr hg hbound hs hM
  have hle := le_of_tendsto_of_tendsto (hlim.sub_const _).abs
    (by simpa using (tendsto_const_nhds.sub hrhs_pow).const_mul (B / (r + 1))) hev
  rwa [abs_sub_comm] at hle

private theorem chi0_deriv_sub_tau_le {p : StringParams} {χ₀ χ₁ : ℝ → ℝ} {σ₀ σ₁ r : ℝ}
    (hσ₀ : 0 < σ₀) (hr : 0 < r) (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀))
    (hχ₀'_lim : Tendsto (derivWithin χ₀ (Set.Ici σ₀)) atTop (nhds p.τ))
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    {s : ℝ} (hs : σ₀ ≤ s) :
    |derivWithin χ₀ (Set.Ici σ₀) s - p.τ| ≤
      (posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (r + 1)) * s ^ (-r - 1) :=
  halfLine_tail_limit_le hσ₀ hr (contDiffOn_derivWithin_Ici_of_two hχ₀)
    (fun _ hx ↦ (pz_weight_components_le hσ₀.le hBdd hx).1) hχ₀'_lim hs

/-- Existence of the asymptotic shock speed `σ₁_inf` and weighted `χ₁` tail estimate for `ζ > 0`. -/
theorem exists_chi1_asymptotic_speed {p : StringParams} {χ₀ χ₁ : ℝ → ℝ}
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 < r) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀)) :
    ∃ σ₁_inf : ℝ, |σ₁_inf - σ₁| ≤ posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (p.N₁ - p.τ) ∧
      ∀ s ∈ Set.Ici σ₀, |χ₁ s - (p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ))| ≤
        (posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (r + 1)) * s ^ (-r - 1) := by
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB := posZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  let h₁ : ℝ → ℝ := fun s ↦ χ₁ s - p.ζ * (s - σ₀)
  have hh₁_c1 : ContDiffOn ℝ 1 h₁ (Set.Ici σ₀) :=
    hχ₁.sub (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn
  have hh₁_deriv : ∀ x ∈ Set.Ici σ₀,
      derivWithin h₁ (Set.Ici σ₀) x = derivWithin χ₁ (Set.Ici σ₀) x - p.ζ := fun x hx ↦
    ((hχ₁.differentiableOn one_ne_zero x hx).hasDerivWithinAt.sub (by
      simpa using ((hasDerivWithinAt_id x (Set.Ici σ₀)).sub_const σ₀).const_mul p.ζ)).derivWithin
      (uniqueDiffOn_Ici σ₀ x hx)
  have hbound : ∀ x ∈ Set.Ici σ₀, x ^ (r + 2) * |derivWithin h₁ (Set.Ici σ₀) x| ≤ B :=
    fun x hx ↦ by rw [hh₁_deriv x hx]; exact (pz_weight_components_le hσ₀.le hBdd hx).2.2.1
  have hcauchy : Cauchy (Filter.map h₁ atTop) := by
    rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have hpow0 : Tendsto (fun R : ℝ ↦ (B / (r + 1)) * R ^ (-r - 1)) atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith only [hr] : 0 < r + 1)).congr fun R ↦ by
        congr 1; ring).const_mul (B / (r + 1))
    obtain ⟨R, hR_ge, hR_lt⟩ :=
      ((eventually_ge_atTop σ₀).and (hpow0.eventually (Iio_mem_nhds hε))).exists
    refine ⟨h₁ '' Set.Ici R, Filter.image_mem_map (Ici_mem_atTop R), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨M, hM, rfl⟩; rw [Real.dist_eq]
    have hdiff_lt : ∀ {a b : ℝ}, R ≤ a → a ≤ b → |h₁ b - h₁ a| < ε := fun {a b} ha hab ↦ by
      have ha_σ₀ := hR_ge.trans ha
      have hb_nn := Real.rpow_nonneg ((hσ₀.trans_le ha_σ₀).trans_le hab).le (-r - 1)
      have ha_le :=
        Real.rpow_le_rpow_of_nonpos (z := -r - 1) (hσ₀.trans_le hR_ge) ha (by linarith)
      exact lt_of_le_of_lt ((halfLine_tail_diff_le hσ₀ hr hh₁_c1 hbound ha_σ₀ hab).trans
        (mul_le_mul_of_nonneg_left ((sub_le_self _ hb_nn).trans ha_le)
          (div_nonneg hB (by linarith)))) hR_lt
    rcases le_total s M with hle | hle
    · rw [abs_sub_comm]; exact hdiff_lt hs hle
    · exact hdiff_lt hM hle
  obtain ⟨L₁, hL₁_raw⟩ := CompleteSpace.complete hcauchy
  have hL₁ : Tendsto h₁ atTop (nhds L₁) := hL₁_raw
  have hden : 0 < p.N₁ - p.τ := sub_pos.mpr p.hτ_lt_N₁; set σ₁_inf : ℝ := L₁ / (p.N₁ - p.τ)
  have hL₁_eq : σ₁_inf * (p.N₁ - p.τ) = L₁ := div_mul_cancel₀ L₁ hden.ne'
  refine ⟨σ₁_inf, ?_, fun s hs ↦ ?_⟩
  · have hev : ∀ᶠ s in atTop, |h₁ s - σ₁ * (p.N₁ - p.τ)| ≤ B :=
      (eventually_ge_atTop σ₀).mono fun s hs ↦ by
        have h2 := (pz_weight_components_le hσ₀.le hBdd hs).2.1
        rwa [show h₁ s - σ₁ * (p.N₁ - p.τ) =
          χ₁ s - (p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ)) by dsimp only [h₁]; ring]
    have hle := le_of_tendsto (Filter.Tendsto.abs (hL₁.sub_const _)) hev
    rw [← hL₁_eq, ← sub_mul, abs_mul, abs_of_pos hden] at hle; exact (le_div_iff₀ hden).mpr hle
  · have hle := halfLine_tail_limit_le hσ₀ hr hh₁_c1 hbound hL₁ hs
    rw [← hL₁_eq] at hle; simpa only [h₁, sub_sub] using hle

/-- Pointwise first-partial error bounds for `barChi` against the piecewise-constant reference
state. -/
theorem barChi_first_partials_sub_le {p : StringParams} {χ₀ χ₁ : ℝ → ℝ}
    {σ₀ σ₁ σ₁_inf r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 < r)
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hχ₀'_lim : Tendsto (derivWithin χ₀ (Set.Ici σ₀)) atTop (nhds p.τ))
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hχ₁_tail : ∀ x ∈ Set.Ici σ₀, |χ₁ x - (p.ζ * (x - σ₀) + σ₁_inf * (p.N₁ - p.τ))| ≤
      (posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (r + 1)) * x ^ (-r - 1))
    {s t : ℝ} (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
    |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - (p.ζ * t + p.τ)| ≤
        (2 * B / (r + 1)) * (s - t) ^ (-r - 1) ∧
      |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) - (p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ))| ≤
        (2 * B / (r + 1)) * (s - t) ^ (-r - 1) := by
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB := posZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hplus : σ₀ ≤ s + t := by linarith only [hst, ht]
  have hpow : (s + t) ^ (-r - 1) ≤ (s - t) ^ (-r - 1) := Real.rpow_le_rpow_of_nonpos
    (z := -r - 1) (hσ₀.trans_le hst) (by linarith only [ht]) (by linarith only [hr])
  have hB_nn : 0 ≤ B / (r + 1) := div_nonneg hB (by linarith only [hr])
  let dp := derivWithin χ₀ (Set.Ici σ₀) (s + t) - p.τ
  let dm := derivWithin χ₀ (Set.Ici σ₀) (s - t) - p.τ
  let vp := χ₁ (s + t) - (p.ζ * (s + t - σ₀) + σ₁_inf * (p.N₁ - p.τ))
  let vm := χ₁ (s - t) - (p.ζ * (s - t - σ₀) + σ₁_inf * (p.N₁ - p.τ))
  have hdp := (chi0_deriv_sub_tau_le hσ₀ hr hχ₀ hχ₀'_lim hBdd hplus).trans
    (mul_le_mul_of_nonneg_left hpow hB_nn)
  have hdm := chi0_deriv_sub_tau_le hσ₀ hr hχ₀ hχ₀'_lim hBdd hst
  have hvp := (hχ₁_tail (s + t) hplus).trans (mul_le_mul_of_nonneg_left hpow hB_nn)
  have hvm := hχ₁_tail (s - t) hst
  have hS_eq : fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - (p.ζ * t + p.τ) =
      (1 / 2 : ℝ) * (dp + dm + vp - vm) := by
    rw [fderiv_barChi_one_zero hχ₀ hχ₁ ht hst]; dsimp only [dp, dm, vp, vm]; ring
  have hT_eq : fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) -
      (p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ)) = (1 / 2 : ℝ) * (dp - dm + vp + vm) := by
    rw [fderiv_barChi_zero_one hχ₀ hχ₁ ht hst]; dsimp only [dp, dm, vp, vm]; ring
  have hmul_eq : (1 / 2 : ℝ) * (4 * ((B / (r + 1)) * (s - t) ^ (-r - 1))) =
      (2 * B / (r + 1)) * (s - t) ^ (-r - 1) := by ring
  refine ⟨?_, ?_⟩
  · rw [hS_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [abs_sub (dp + dm + vp) vm, abs_add_le (dp + dm) vp, abs_add_le dp dm,
      hdp, hdm, hvp, hvm, hmul_eq]
  · rw [hT_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [abs_add_le (dp - dm + vp) vm, abs_add_le (dp - dm) vp, abs_sub dp dm,
      hdp, hdm, hvp, hvm, hmul_eq]

/-- Weighted second-partial bounds for `barChi` on the characteristic domain when `ζ > 0`. -/
theorem barChi_second_partials_sub_le {p : StringParams} {χ₀ χ₁ : ℝ → ℝ}
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 < r)
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    {s t : ℝ} (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    s ^ (r + 2) *
        (|fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0)| +
         |fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1) - p.ζ|) ≤
      posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (1 + (s / (s - t)) ^ (r + 2)) := by
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hst_pos : 0 < s - t := hσ₀.trans_le hst; have hs_pos : 0 < s := by linarith
  let a1 := derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) (s + t)
  let a2 := derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) (s - t)
  let b1 := derivWithin χ₁ (Set.Ici σ₀) (s + t) - p.ζ
  let b2 := derivWithin χ₁ (Set.Ici σ₀) (s - t) - p.ζ
  have hss_eq : fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0) =
      (1 / 2 : ℝ) * (a1 + a2 + b1 - b2) := by
    rw [fderiv_fderiv_barChi_one_zero_one_zero hχ₀ hχ₁ ht hst]; dsimp only [a1, a2, b1, b2]; ring
  have hst_eq : fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1) - p.ζ =
      (1 / 2 : ℝ) * (a1 - a2 + b1 + b2) := by
    rw [fderiv_fderiv_barChi_one_zero_zero_one hχ₀ hχ₁ ht hst]; dsimp only [a1, a2, b1, b2]; ring
  have hcomb : |fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0)| +
      |fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1) - p.ζ| ≤
      (|a1| + |b1|) + (|a2| + |b2|) := by
    rw [hss_eq, hst_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [abs_sub (a1 + a2 + b1) b2, abs_add_le (a1 + a2) b1, abs_add_le a1 a2,
      abs_add_le (a1 - a2 + b1) b2, abs_add_le (a1 - a2) b1, abs_sub a1 a2]
  have hab1 : s ^ (r + 2) * (|a1| + |b1|) ≤ B :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs_pos.le (by linarith) (by linarith))
      (by positivity)).trans
      (pz_weight_components_le hσ₀.le hBdd (by linarith : σ₀ ≤ s + t)).2.2.2
  have hab2 : s ^ (r + 2) * (|a2| + |b2|) ≤ B * (s / (s - t)) ^ (r + 2) := by
    have hdiv := (le_div_iff₀' (Real.rpow_pos_of_pos hst_pos (r + 2))).mpr
      (pz_weight_components_le hσ₀.le hBdd hst).2.2.2
    have hmul := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hs_pos.le (r + 2))
    rw [Real.div_rpow hs_pos.le hst_pos.le (r + 2)]
    linarith only [hmul, show s ^ (r + 2) * (B / (s - t) ^ (r + 2)) =
      B * (s ^ (r + 2) / (s - t) ^ (r + 2)) by ring]
  exact (mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hs_pos.le _)).trans
    (by rw [mul_add]; linarith only [hab1, hab2])

/-! ### 2b. Half-Open `IsShockSolutionOnIco` Derivative Identifications -/

/-- On `[0, T_real)`, `derivWithin σ (Set.Ico 0 T_real) t` agrees with
`derivWithin σ (Set.Icc 0 T') t` for every `t < T' < T_real`. -/
theorem ico_derivWithin_σ_eq {σ : ℝ → ℝ} {T' T_real t : ℝ} (ht : t < T') (hT' : T' < T_real) :
    derivWithin σ (Set.Ico 0 T_real) t = derivWithin σ (Set.Icc 0 T') t := by
  have hloc : Set.Ico 0 T_real ∩ Set.Iio T' = Set.Icc 0 T' ∩ Set.Iio T' := by
    ext τ; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc, Set.mem_Iio]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, h3.le⟩, h3⟩, fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, h3.trans hT'⟩, h3⟩⟩
  rw [← derivWithin_inter (Iio_mem_nhds ht), hloc, derivWithin_inter (Iio_mem_nhds ht)]

/-- First and second partial derivatives of `χ` on the half-open extensible region
`extensibleRegion σ (Set.Ico 0 T_real)` coincide with those of `barChi χ₀ χ₁ σ₀` for every
`0 ≤ t < T_real` and `σ t ≤ s`. -/
theorem ico_extensibleRegion_partials_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ T_real : ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ (T_real : WithTop ℝ) χ N σ)
    {s t : ℝ} (ht0 : 0 ≤ t) (ht : t < T_real) (hs : σ t ≤ s) :
    let E := extensibleRegion σ (Set.Ico 0 T_real)
    partialS E χ (s, t) = fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) ∧
      partialT E χ (s, t) = fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) ∧
      partialS E (partialS E χ) (s, t) =
        fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0) ∧
      partialT E (partialS E χ) (s, t) =
        fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1) := by
  set T' : ℝ := (t + T_real) / 2
  have hT'0 : 0 < T' := by dsimp only [T']; linarith
  have ht_lt : t < T' := by dsimp only [T']; linarith
  have hT'_lt : T' < T_real := by dsimp only [T']; linarith
  let E := extensibleRegion σ (Set.Ico 0 T_real); let E' := extensibleRegion σ (Set.Icc 0 T')
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iio T'
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Iio
  have hU_nhds : U ∈ 𝓝 (s, t) := hU_open.mem_nhds ⟨trivial, ht_lt⟩
  have hloc : E ∩ U = E' ∩ U := by
    ext ⟨x, τ⟩; simp only [Set.mem_inter_iff, mem_extensibleRegion, Set.mem_Ico, Set.mem_Icc,
      Set.mem_prod, Set.mem_univ, Set.mem_Iio, true_and, U, E, E']
    exact ⟨fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ ↦ ⟨⟨⟨h1, h4.le⟩, h3⟩, h4⟩,
      fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ ↦ ⟨⟨⟨h1, h4.trans hT'_lt⟩, h3⟩, h4⟩⟩
  have hsol' := hsol.on_Icc hT'0 (WithTop.coe_lt_coe.mpr hT'_lt)
  have hqE' : (s, t) ∈ E' := mem_extensibleRegion.mpr ⟨⟨ht0, ht_lt.le⟩, hs⟩
  have hS_on : Set.EqOn (partialS E χ) (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (E ∩ U) := by
    intro q ⟨hqE, hqU⟩; have hq' : q ∈ E' := (hloc ▸ ⟨hqE, hqU⟩ : q ∈ E' ∩ U).1
    have hfd_eq : fderivWithin ℝ χ E q = fderivWithin ℝ χ E' q := by
      rw [← fderivWithin_inter (hU_open.mem_nhds hqU), hloc,
        fderivWithin_inter (hU_open.mem_nhds hqU)]
    rw [partialS_def, hfd_eq, ← partialS_def, hsol'.partialS_eq_barChi hq']
  have hT : partialT E χ (s, t) = fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) := by
    rw [partialT_def, ← fderivWithin_inter hU_nhds, hloc, fderivWithin_inter hU_nhds,
      ← partialT_def, hsol'.partialT_eq_barChi hqE']
  have hpS_diff : Differentiable ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      ((contDiff_barChi hsol'.contDiffOn_χ₀ hsol'.contDiffOn_χ₁).fderiv_right (m := 1)
        one_add_one_eq_two.le)).differentiable one_ne_zero
  have hmem : (s, t) ∈ E ∩ U := ⟨mem_extensibleRegion.mpr ⟨⟨ht0, ht⟩, hs⟩, trivial, ht_lt⟩
  have hS_fderiv : fderivWithin ℝ (partialS E χ) E (s, t) =
      fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) := by
    rw [← fderivWithin_inter hU_nhds, fderivWithin_congr hS_on (hS_on hmem), hloc,
      fderivWithin_inter hU_nhds, fderivWithin_subset (Set.subset_univ _)
        (hsol'.uniqueDiffOn_extensible (s, t) hqE') (hpS_diff (s, t)).differentiableWithinAt,
      fderivWithin_univ]
  exact ⟨hS_on hmem, hT, by rw [partialS_def, hS_fderiv], by rw [partialT_def, hS_fderiv]⟩

/-! ### 3. Bootstrap Argument and Repaired Theorem 4.3 (`posZeta_asymptotic_stability`) -/

/-- Rewrite `N₁ - (ζ t + τ) = ζ (T(ζ) - t)` when `ζ > 0`. -/
theorem sub_ζ_mul_add_τ_eq (p : StringParams) (hζ : 0 < p.ζ) (t : ℝ) :
    p.N₁ - (p.ζ * t + p.τ) = p.ζ * (p.blowupTime - t) := by
  rw [StringParams.blowupTime_def]; field_simp [hζ.ne']; ring

private theorem ratio_div_sub_one_le (a a₀ b b₀ : ℝ)
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (hb : b ≠ 0) (hb_half : |b / b₀ - 1| ≤ 1 / 2) :
    |(a / b) / (a₀ / b₀) - 1| ≤ 2 * (|a / a₀ - 1| + |b / b₀ - 1|) := by
  let u := a / a₀ - 1; let v := b / b₀ - 1
  have hv_ge : (1 / 2 : ℝ) ≤ 1 + v := by linarith only [(abs_le.mp hb_half).1]
  have hv_pos : (0 : ℝ) < 1 + v := by linarith only [hv_ge]
  have heq : (a / b) / (a₀ / b₀) - 1 = (u - v) / (1 + v) := by
    dsimp only [u, v]; rw [show 1 + (b / b₀ - 1) = b / b₀ by ring]
    field_simp [ha₀, hb₀, hb, div_ne_zero hb hb₀]; ring
  rw [heq, abs_div, abs_of_pos hv_pos]
  linarith only [(div_le_div_of_nonneg_right (abs_sub u v) hv_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hv_ge)]

/-- Convert `m₀ ≤ T * x` into the upper bound `x ^ (-r - 1) ≤ (m₀ ^ (1 + r))⁻¹ * T ^ (1 + r)`. -/
theorem inv_rpow_rel_le {x m₀ r T : ℝ} (hx : 0 < x) (hm₀ : 0 < m₀) (hT : 0 ≤ T)
    (hr : 0 < r) (hmul : m₀ ≤ T * x) :
    x ^ (-r - 1) ≤ (m₀ ^ (1 + r))⁻¹ * T ^ (1 + r) := by
  have hinv : x⁻¹ ≤ m₀⁻¹ * T := by
    rw [inv_eq_one_div, div_le_iff₀ hx, show (m₀⁻¹ * T) * x = m₀⁻¹ * (T * x) by ring]
    simpa [inv_mul_cancel₀ hm₀.ne'] using mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hm₀.le)
  have hp := Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hinv (by linarith only [hr] : 0 ≤ 1 + r)
  rwa [Real.mul_rpow (inv_nonneg.mpr hm₀.le) hT, Real.inv_rpow hx.le, Real.inv_rpow hm₀.le,
    ← Real.rpow_neg hx.le, show -(1 + r) = -r - 1 by ring] at hp

/-- Lower-bound constant `m₀` for `(T(ζ) - t) * (σ(t) - t)` in the `ζ > 0` bootstrap. -/
@[expose] noncomputable def pzM0 (p : StringParams) (σ₀ σ₁ : ℝ) : ℝ :=
  (1 / 2) * p.blowupTime * min σ₀ (p.blowupTime * ((σ₁ - 1) / 2))

/-- Initial shock-speed relative error constant `C₁` in the `ζ > 0` bootstrap. -/
@[expose] noncomputable def pzC1 (p : StringParams) (σ₀ r : ℝ) : ℝ :=
  4 / ((r + 1) * (p.N₁ - p.τ) * σ₀ ^ (r + 1) * p.blowupTime ^ r)

/-- Relative error constant `C₂` for `barChi` partial derivatives in the `ζ > 0` bootstrap. -/
@[expose] noncomputable def pzC2 (p : StringParams) (σ₀ σ₁ r : ℝ) : ℝ :=
  max (2 / ((r + 1) * (p.N₁ - p.τ) * pzM0 p σ₀ σ₁ ^ (1 + r)))
    (2 / ((r + 1) * p.ζ * pzM0 p σ₀ σ₁ ^ (1 + r)))

/-- Bootstrap constant `C₀` for the relative shock-speed perturbation `δ(t)`. -/
@[expose] noncomputable def pzC0 (p : StringParams) (σ₀ σ₁ r : ℝ) : ℝ :=
  max (pzC1 p σ₀ r) (2 * pzC2 p σ₀ σ₁ r * (p.blowupTime + 1))

/-- Positivity of `pzM0`. -/
theorem pzM0_pos {p : StringParams} (hζ : 0 < p.ζ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) : 0 < pzM0 p σ₀ σ₁ :=
  mul_pos (mul_pos (by norm_num) (p.blowupTime_pos hζ))
    (lt_min hσ₀ (mul_pos (p.blowupTime_pos hζ) (by linarith)))

/-- Positivity of `pzC2`. -/
theorem pzC2_pos {p : StringParams} (hζ : 0 < p.ζ) {σ₀ σ₁ r : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) : 0 < pzC2 p σ₀ σ₁ r := by
  have := sub_pos.mpr p.hτ_lt_N₁; have := pzM0_pos hζ hσ₀ hσ₁
  exact lt_of_lt_of_le (div_pos (by norm_num) (by positivity)) (le_max_left _ _)

/-- Positivity of `pzC0`. -/
theorem pzC0_pos {p : StringParams} (hζ : 0 < p.ζ) {σ₀ : ℝ} (σ₁ : ℝ) {r : ℝ}
    (hσ₀ : 0 < σ₀) (hr : 0 < r) : 0 < pzC0 p σ₀ σ₁ r := by
  have := sub_pos.mpr p.hτ_lt_N₁; have := p.blowupTime_pos hζ
  exact lt_of_lt_of_le (div_pos (by norm_num) (by positivity)) (le_max_left _ _)

/-- Relative first-partial error bounds for `barChi` under the bootstrap lower bound on `s - t`. -/
theorem barChi_rel_errors_at {p : StringParams} {χ₀ χ₁ : ℝ → ℝ}
    {σ₀ σ₁ σ₁_inf r s t : ℝ} (hζ : 0 < p.ζ) (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r)
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hχ₀'_lim : Tendsto (derivWithin χ₀ (Set.Ici σ₀)) atTop (nhds p.τ))
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hσ₁_inf_min : (σ₁ + 1) / 2 ≤ σ₁_inf)
    (hχ₁_tail : ∀ x ∈ Set.Ici σ₀, |χ₁ x - (p.ζ * (x - σ₀) + σ₁_inf * (p.N₁ - p.τ))| ≤
      (posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (r + 1)) * x ^ (-r - 1))
    (ht0 : 0 ≤ t) (ht_lt : t < p.blowupTime) (hst : σ₀ ≤ s - t)
    (hm₀_rel : pzM0 p σ₀ σ₁ ≤ (p.blowupTime - t) * (s - t)) :
    let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
    |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) / (p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ)) - 1| ≤
      pzC2 p σ₀ σ₁ r * B * (p.blowupTime - t) ^ (1 + r) ∧
    |(p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0)) / (p.N₁ - (p.ζ * t + p.τ)) - 1| ≤
      pzC2 p σ₀ σ₁ r * B * (p.blowupTime - t) ^ r ∧
    |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - (p.ζ * t + p.τ)| ≤
      (2 * B / (r + 1)) * ((pzM0 p σ₀ σ₁ ^ (1 + r))⁻¹ * (p.blowupTime - t) ^ (1 + r)) := by
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB := posZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hNτ := sub_pos.mpr p.hτ_lt_N₁; have hdt_pos := sub_pos.mpr ht_lt
  have hm₀ := pzM0_pos hζ hσ₀ hσ₁; have hm₀_pow := Real.rpow_pos_of_pos hm₀ (1 + r)
  have hpow_le := inv_rpow_rel_le (hσ₀.trans_le hst) hm₀ hdt_pos.le hr hm₀_rel
  obtain ⟨hS_raw, hT_raw⟩ :=
    barChi_first_partials_sub_le hσ₀ hr hχ₀ hχ₁ hχ₀'_lim hBdd hχ₁_tail ht0 hst
  have hS_err := hS_raw.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hT_err := hT_raw.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  refine ⟨?_, ?_, hS_err⟩
  · let a₀ := p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ)
    have ha₀_lb : p.N₁ - p.τ ≤ a₀ := by
      have : 0 ≤ p.ζ * (s - σ₀) := mul_nonneg hζ.le (by linarith only [hst, ht0])
      have : 1 ≤ σ₁_inf := by linarith only [hσ₁, hσ₁_inf_min]
      dsimp only [a₀]; nlinarith
    have ha₀_pos := hNτ.trans_le ha₀_lb; rw [div_sub_one ha₀_pos.ne', abs_div, abs_of_pos ha₀_pos]
    have hdiv := (div_le_div_of_nonneg_right hT_err ha₀_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hNτ ha₀_lb)
    rw [show ((2 * B / (r + 1)) *
        ((pzM0 p σ₀ σ₁ ^ (1 + r))⁻¹ * (p.blowupTime - t) ^ (1 + r))) / (p.N₁ - p.τ) =
      (2 / ((r + 1) * (p.N₁ - p.τ) * pzM0 p σ₀ σ₁ ^ (1 + r))) * B * (p.blowupTime - t) ^ (1 + r)
      by field_simp [(by linarith only [hr] : r + 1 ≠ 0), hNτ.ne', hm₀_pow.ne']] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hB) (Real.rpow_nonneg hdt_pos.le _))
  · let b₀ := p.N₁ - (p.ζ * t + p.τ)
    have hb₀_eq : b₀ = p.ζ * (p.blowupTime - t) := sub_ζ_mul_add_τ_eq p hζ t
    have hb₀_pos : 0 < b₀ := by rw [hb₀_eq]; exact mul_pos hζ hdt_pos
    rw [div_sub_one hb₀_pos.ne', show p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - b₀ =
      -(fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - (p.ζ * t + p.τ)) by dsimp only [b₀]; ring,
      abs_div, abs_neg, abs_of_pos hb₀_pos]
    have hdiv := div_le_div_of_nonneg_right hS_err hb₀_pos.le
    have hdt_split : (p.blowupTime - t) ^ (1 + r) = (p.blowupTime - t) * (p.blowupTime - t) ^ r :=
      by rw [Real.rpow_add hdt_pos, Real.rpow_one]
    rw [show ((2 * B / (r + 1)) *
        ((pzM0 p σ₀ σ₁ ^ (1 + r))⁻¹ * (p.blowupTime - t) ^ (1 + r))) / b₀ =
      (2 / ((r + 1) * p.ζ * pzM0 p σ₀ σ₁ ^ (1 + r))) * B * (p.blowupTime - t) ^ r by
      rw [hb₀_eq, hdt_split]
      field_simp [(by linarith only [hr] : r + 1 ≠ 0), hζ.ne', hm₀_pow.ne', hdt_pos.ne']] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) hB) (Real.rpow_nonneg hdt_pos.le _))

private theorem posZeta_initial_speed_delta_le {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ σ₁ σ₁_inf r : ℝ} (hζ : 0 < p.ζ) (hσ₀ : 0 < σ₀) (hr : 0 < r)
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀)
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀)) (hσ₁_inf : 1 < σ₁_inf)
    (hχ₁_tail : ∀ x ∈ Set.Ici σ₀, |χ₁ x - (p.ζ * (x - σ₀) + σ₁_inf * (p.N₁ - p.τ))| ≤
      (posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (r + 1)) * x ^ (-r - 1))
    (hB_small : posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ≤
      (1 / 2) * (r + 1) * (p.N₁ - p.τ) * σ₀ ^ (r + 1)) :
    |initialShockSpeed p χ₀ χ₁ σ₀ / σ₁_inf - 1| ≤
      pzC1 p σ₀ r * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * p.blowupTime ^ r := by
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB := posZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hNτ := sub_pos.mpr p.hτ_lt_N₁; have hσ₀_pow := Real.rpow_pos_of_pos hσ₀ (r + 1)
  have hTζ_pow := Real.rpow_pos_of_pos (p.blowupTime_pos hζ) r
  have hpow_inv : σ₀ ^ (-r - 1) = (σ₀ ^ (r + 1))⁻¹ := by rw [← Real.rpow_neg hσ₀.le]; ring_nf
  let a := χ₁ σ₀; let a₀ := σ₁_inf * (p.N₁ - p.τ)
  let b := p.N₁ - derivWithin χ₀ (Set.Ici σ₀) σ₀; let b₀ := p.N₁ - p.τ
  have ha₀_gt : b₀ < a₀ := by dsimp only [a₀, b₀]; nlinarith
  have ha₀_pos := hNτ.trans ha₀_gt
  have hb_pos : 0 < b := by
    have := (hdata.hN₀_bounds σ₀ Set.self_mem_Ici).2
    rw [hdata.hN₀_eq σ₀ Set.self_mem_Ici] at this; exact sub_pos.mpr this
  have hden_eq : ((B / (r + 1)) * (σ₀ ^ (r + 1))⁻¹) / b₀ =
      B / ((r + 1) * (p.N₁ - p.τ) * σ₀ ^ (r + 1)) := by
    dsimp only [b₀]; field_simp [(by linarith only [hr] : r + 1 ≠ 0), hNτ.ne', hσ₀_pow.ne']
  have ha_err : |a / a₀ - 1| ≤ B / ((r + 1) * (p.N₁ - p.τ) * σ₀ ^ (r + 1)) := by
    have hdiff : |a - a₀| ≤ (B / (r + 1)) * (σ₀ ^ (r + 1))⁻¹ := by
      simpa [a, a₀, hpow_inv] using hχ₁_tail σ₀ Set.self_mem_Ici
    rw [div_sub_one ha₀_pos.ne', abs_div, abs_of_pos ha₀_pos]
    exact ((div_le_div_of_nonneg_right hdiff ha₀_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hNτ ha₀_gt.le)).trans_eq hden_eq
  have hb_err : |b / b₀ - 1| ≤ B / ((r + 1) * (p.N₁ - p.τ) * σ₀ ^ (r + 1)) := by
    have hdiff : |derivWithin χ₀ (Set.Ici σ₀) σ₀ - p.τ| ≤ (B / (r + 1)) * (σ₀ ^ (r + 1))⁻¹ := by
      simpa [hpow_inv] using chi0_deriv_sub_tau_le hσ₀ hr hdata.hχ₀_smooth hdata.hχ₀'_lim hBdd
        le_rfl
    rw [div_sub_one hNτ.ne', show b - b₀ = -(derivWithin χ₀ (Set.Ici σ₀) σ₀ - p.τ) by
      dsimp only [b, b₀]; ring, abs_div, abs_neg, abs_of_pos hNτ]
    exact (div_le_div_of_nonneg_right hdiff hNτ.le).trans_eq hden_eq
  have hb_half : |b / b₀ - 1| ≤ 1 / 2 :=
    hb_err.trans (by rw [div_le_iff₀ (by positivity)]; linarith only [hB_small])
  have hratio := ratio_div_sub_one_le a a₀ b b₀ ha₀_pos.ne' hNτ.ne' hb_pos.ne' hb_half
  have hspeed_eq : initialShockSpeed p χ₀ χ₁ σ₀ / σ₁_inf = (a / b) / (a₀ / b₀) := by
    rw [initialShockSpeed_def]; dsimp only [a, b, a₀, b₀]
    field_simp [hNτ.ne', hσ₁_inf.ne', hb_pos.ne']
  have hcancel : pzC1 p σ₀ r * B * p.blowupTime ^ r = 2 * (B / ((r + 1) * (p.N₁ - p.τ) *
      σ₀ ^ (r + 1)) + B / ((r + 1) * (p.N₁ - p.τ) * σ₀ ^ (r + 1))) := by
    dsimp only [pzC1]
    field_simp [(by linarith only [hr] : r + 1 ≠ 0), hNτ.ne', hσ₀_pow.ne', hTζ_pow.ne']; ring
  rw [hspeed_eq, hcancel]; linarith only [hratio, ha_err, hb_err]

private theorem continuousOn_and_hasDerivAt_integral_Icc {φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hφ : ContinuousOn φ (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, φ u) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, φ u) (φ t) t := by
  let φ_ext : ℝ → ℝ := fun u ↦ φ (max 0 (min u T))
  have hφ_ext : Continuous φ_ext := hφ.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    fun u ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hφ_eq : ∀ t ∈ Set.Icc 0 T, ∫ u in (0 : ℝ)..t, φ u = ∫ u in (0 : ℝ)..t, φ_ext u :=
    fun t ht ↦ intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le ht.1] at hu
      simp only [φ_ext, min_eq_left (hu.2.trans ht.2), max_eq_right hu.1]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, φ_ext u) (φ_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_ext.intervalIntegrable 0 t)
      (hφ_ext.stronglyMeasurableAtFilter _ _) hφ_ext.continuousAt
  refine ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn.congr
    hφ_eq, fun t ht ↦ ?_⟩
  have hval : φ_ext t = φ t := by simp only [φ_ext, min_eq_left ht.2.le, max_eq_right ht.1.le]
  exact hval ▸ (hderiv t).congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
    fun x hx ↦ hφ_eq x (Set.Ioo_subset_Icc_self hx))

private theorem integral_inv_sub_eq_log {Tζ t : ℝ} (hTζ : 0 < Tζ) (ht0 : 0 ≤ t) (ht : t < Tζ) :
    ∫ u in (0 : ℝ)..t, (Tζ - u)⁻¹ = Real.log (Tζ / (Tζ - t)) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 t, HasDerivAt (fun x ↦ -Real.log (Tζ - x)) (Tζ - u)⁻¹ u :=
    fun u hu ↦ by
      rw [Set.uIcc_of_le ht0] at hu
      exact (((Real.hasDerivAt_log (by linarith only [hu.2, ht])).comp_const_sub
        Tζ u).neg).congr_deriv (by ring)
  have hcont : ContinuousOn (fun u : ℝ ↦ (Tζ - u)⁻¹) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht0]; exact continuousOn_inv₀.comp (continuousOn_const.sub continuousOn_id)
      fun u hu ↦ show Tζ - u ≠ 0 by linarith only [hu.2, ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    sub_zero, Real.log_div hTζ.ne' (sub_pos.mpr ht).ne']; ring

private theorem integral_sub_rpow_eq {Tζ r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t < Tζ) :
    ∫ u in (0 : ℝ)..t, (Tζ - u) ^ (r - 1) = (Tζ ^ r - (Tζ - t) ^ r) / r := by
  have hderiv : ∀ u ∈ Set.uIcc 0 t,
      HasDerivAt (fun x ↦ -((Tζ - x) ^ r) / r) ((Tζ - u) ^ (r - 1)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le ht0] at hu
    exact (((Real.hasDerivAt_rpow_const (p := r)
      (Or.inl (by linarith only [hu.2, ht]))).comp_const_sub Tζ u).neg.div_const r).congr_deriv
      (by field_simp [hr.ne'])
  have hcont : ContinuousOn (fun u : ℝ ↦ (Tζ - u) ^ (r - 1)) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht0]; exact (continuousOn_const.sub continuousOn_id).rpow_const
      fun u hu ↦ Or.inl (show Tζ - u ≠ 0 by linarith only [hu.2, ht])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, sub_zero]
  ring

private theorem eq_at_of_hasDerivAt_zero' {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  by_contra hne
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab hcont hd
  rcases div_eq_zero_iff.mp hs.symm with h | h
  · exact hne (sub_eq_zero.mp h)
  · exact (sub_pos.mpr hab).ne' h

/-- Asymptotic piecewise-constant extensible velocity `ζ (s - σ₀) + σ₁_inf (N₁ - τ)`. -/
@[expose] noncomputable def pzVelRef (p : StringParams) (σ₀ σ₁_inf s : ℝ) : ℝ :=
  p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ)

/-- Unfolding lemma for `pzVelRef`. -/
theorem pzVelRef_def (p : StringParams) (σ₀ σ₁_inf s : ℝ) :
    pzVelRef p σ₀ σ₁_inf s = p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ) := rfl

/-- Asymptotic tension gap `N₁ - (ζ t + τ)` ahead of the shock front. -/
@[expose] noncomputable def pzDenRef (p : StringParams) (t : ℝ) : ℝ := p.N₁ - (p.ζ * t + p.τ)

/-- Unfolding lemma for `pzDenRef`. -/
theorem pzDenRef_def (p : StringParams) (t : ℝ) :
    pzDenRef p t = p.N₁ - (p.ζ * t + p.τ) := rfl

/-- Relative shock-speed error `δ(t)` in the `ζ > 0` bootstrap. -/
@[expose] noncomputable def pzDelta (p : StringParams) (σ₀ σ₁_inf : ℝ) (σ : ℝ → ℝ)
    (S : Set ℝ) (t : ℝ) : ℝ :=
  derivWithin σ S t * (pzVelRef p σ₀ σ₁_inf (σ t) / pzDenRef p t)⁻¹ - 1

/-- Unfolding lemma for `pzDelta`. -/
theorem pzDelta_def (p : StringParams) (σ₀ σ₁_inf : ℝ) (σ : ℝ → ℝ) (S : Set ℝ) (t : ℝ) :
    pzDelta p σ₀ σ₁_inf σ S t =
      derivWithin σ S t * (pzVelRef p σ₀ σ₁_inf (σ t) / pzDenRef p t)⁻¹ - 1 := rfl

/-- Asymptotic inextensible-segment reference tension `ζ t + τ + pzVelRef^2 / pzDenRef`. -/
@[expose] noncomputable def pzNRef (p : StringParams) (σ₀ σ₁_inf s t : ℝ) : ℝ :=
  p.ζ * t + p.τ + pzVelRef p σ₀ σ₁_inf s ^ 2 / pzDenRef p t

/-- Unfolding lemma for `pzNRef`. -/
theorem pzNRef_def (p : StringParams) (σ₀ σ₁_inf s t : ℝ) :
    pzNRef p σ₀ σ₁_inf s t = p.ζ * t + p.τ + pzVelRef p σ₀ σ₁_inf s ^ 2 / pzDenRef p t := rfl

/-- Pointwise bootstrap bounds at time `t` for `ζ > 0`. -/
@[expose] def pzBootProp (p : StringParams) (χ₀ χ₁ : ℝ → ℝ) (σ₀ σ₁ σ₁_inf r : ℝ)
    (σ : ℝ → ℝ) (S : Set ℝ) (t : ℝ) : Prop :=
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  pzM0 p σ₀ σ₁ ≤ (p.blowupTime - t) * (σ t - t) ∧
  σ t ≤ σ₀ + (((3 * σ₁ - 1) / 2) * p.blowupTime / (p.blowupTime - t)) *
    (t + p.blowupTime * Real.exp 1) ∧
  |fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) / pzVelRef p σ₀ σ₁_inf (σ t) - 1| ≤
    pzC2 p σ₀ σ₁ r * B * (p.blowupTime - t) ^ (1 + r) ∧
  |(p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)) / pzDenRef p t - 1| ≤
    pzC2 p σ₀ σ₁ r * B * (p.blowupTime - t) ^ r ∧
  |pzDelta p σ₀ σ₁_inf σ S t| ≤ pzC0 p σ₀ σ₁ r * B * (p.blowupTime - t) ^ r

private theorem posZeta_sigma_explicit_of_delta {p : StringParams} {σ₀ : ℝ} (σ₁_inf : ℝ)
    {T : ℝ} {σ : ℝ → ℝ} (hζ : 0 < p.ζ) (hT : 0 < T) (hT_lt : T < p.blowupTime)
    (hσ : ContDiffOn ℝ 2 σ (Set.Icc 0 T)) (hσ_zero : σ 0 = σ₀)
    (hσ_ge : ∀ t ∈ Set.Icc 0 T, σ₀ ≤ σ t) (hσ₁_inf : 0 < σ₁_inf) :
    let δ := pzDelta p σ₀ σ₁_inf σ (Set.Icc 0 T)
    let g : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, δ u / (p.blowupTime - u)
    ContinuousOn δ (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
      σ t - σ₀ = (σ₁_inf * p.blowupTime / (p.blowupTime - t)) *
        (t + p.blowupTime * (Real.exp (g t) - 1)) := by
  intro δ g; have hNτ := sub_pos.mpr p.hτ_lt_N₁; have hTζ := p.blowupTime_pos hζ
  have hσ_c1 : ContDiffOn ℝ 1 (derivWithin σ (Set.Icc 0 T)) (Set.Icc 0 T) := by
    have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
    rw [h2] at hσ; exact ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)).mp hσ).2.2
  have hden_pos : ∀ u ∈ Set.Icc 0 T, 0 < p.blowupTime - u := fun _ hu ↦ by
    linarith only [hu.2, hT_lt]
  have hden_ζ_pos : ∀ u ∈ Set.Icc 0 T, 0 < pzDenRef p u := fun u hu ↦ by
    dsimp only [pzDenRef]; rw [sub_ζ_mul_add_τ_eq p hζ u]; exact mul_pos hζ (hden_pos u hu)
  have hnum_pos : ∀ u ∈ Set.Icc 0 T, 0 < pzVelRef p σ₀ σ₁_inf (σ u) := fun u hu ↦
    add_pos_of_nonneg_of_pos (mul_nonneg hζ.le (sub_nonneg.mpr (hσ_ge u hu))) (mul_pos hσ₁_inf hNτ)
  have hδ_cont : ContinuousOn δ (Set.Icc 0 T) :=
    (hσ_c1.continuousOn.mul ((((continuousOn_const.mul (hσ.continuousOn.sub continuousOn_const)).add
      continuousOn_const).div (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).add
        continuousOn_const)) fun t ht ↦ (hden_ζ_pos t ht).ne').inv₀
      fun t ht ↦ div_ne_zero (hnum_pos t ht).ne' (hden_ζ_pos t ht).ne')).sub continuousOn_const
  let φ : ℝ → ℝ := fun u ↦ (1 + δ u) / (p.blowupTime - u)
  let f : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, φ u
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := (continuousOn_const.add hδ_cont).div
    (continuousOn_const.sub continuousOn_id) fun u hu ↦ (hden_pos u hu).ne'
  obtain ⟨hf_cont, hf_deriv⟩ := continuousOn_and_hasDerivAt_integral_Icc hT.le hφ_cont
  let ψ : ℝ → ℝ := fun t ↦ (σ t - σ₀ + σ₁_inf * p.blowupTime) * Real.exp (-f t)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
    ((hσ.continuousOn.sub continuousOn_const).add continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn hf_cont.neg)
  have hψ_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt ψ 0 t := fun t ht ↦ by
    have ht_icc := Set.Ioo_subset_Icc_self ht; have hnhds := Icc_mem_nhds ht.1 ht.2
    have hσ_at := ((hσ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero t
      ht_icc).differentiableAt hnhds
    have hA : HasDerivAt (fun x ↦ σ x - σ₀ + σ₁_inf * p.blowupTime) (deriv σ t) t := by
      simpa using (hσ_at.hasDerivAt.sub_const σ₀).add_const (σ₁_inf * p.blowupTime)
    have hE : HasDerivAt (fun x ↦ Real.exp (-f x)) (-φ t * Real.exp (-f t)) t := by
      simpa [mul_comm] using (hf_deriv t ht).neg.exp
    refine (hA.mul hE).congr_deriv ?_
    have h1d : 1 + δ t = derivWithin σ (Set.Icc 0 T) t *
        (pzDenRef p t / pzVelRef p σ₀ σ₁_inf (σ t)) := by
      dsimp only [δ, pzDelta]; rw [inv_div]; ring
    have hnum_fac : pzVelRef p σ₀ σ₁_inf (σ t) = p.ζ * (σ t - σ₀ + p.blowupTime * σ₁_inf) := by
      dsimp only [pzVelRef]; rw [StringParams.blowupTime_def]; field_simp [hζ.ne']
    have hdt := hden_pos t ht_icc
    have hfac_ne : σ t - σ₀ + p.blowupTime * σ₁_inf ≠ 0 := by have := hσ_ge t ht_icc; positivity
    have hσ'_eq : deriv σ t = φ t * (σ t - σ₀ + σ₁_inf * p.blowupTime) := by
      dsimp only [φ]; dsimp only [pzDenRef] at h1d ⊢
      rw [h1d, derivWithin_of_mem_nhds hnhds, sub_ζ_mul_add_τ_eq p hζ t, hnum_fac]
      field_simp [hζ.ne', hdt.ne', hfac_ne]
    rw [hσ'_eq]; ring
  refine ⟨hδ_cont, fun t ht ↦ ?_⟩
  have hψ0 : ψ 0 = σ₁_inf * p.blowupTime := by simp [ψ, hσ_zero, f]
  have hψ_val : ψ t = σ₁_inf * p.blowupTime := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hψ0
    · exact (eq_at_of_hasDerivAt_zero' ht_pos (hψ_cont.mono (Set.Icc_subset_Icc_right ht.2))
        fun x hx ↦ hψ_deriv x ⟨hx.1, hx.2.trans_le ht.2⟩).trans hψ0
  have hf_split : f t = Real.log (p.blowupTime / (p.blowupTime - t)) + g t := by
    rw [show f t = ∫ u in (0 : ℝ)..t, (p.blowupTime - u)⁻¹ + δ u / (p.blowupTime - u) from
      intervalIntegral.integral_congr fun u _ ↦ by dsimp only [φ]; ring]
    have hc1 : ContinuousOn (fun u : ℝ ↦ (p.blowupTime - u)⁻¹) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]
      exact continuousOn_inv₀.comp (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ show p.blowupTime - u ≠ 0 by linarith only [hu.2, ht.2, hT_lt]
    have hc2 : ContinuousOn (fun u : ℝ ↦ δ u / (p.blowupTime - u)) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]; exact (hδ_cont.mono (Set.Icc_subset_Icc_right ht.2)).div
        (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ show p.blowupTime - u ≠ 0 by linarith only [hu.2, ht.2, hT_lt]
    rw [intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
      integral_inv_sub_eq_log hTζ ht.1 (ht.2.trans_lt hT_lt)]
  have hexp_f : Real.exp (f t) = (p.blowupTime / (p.blowupTime - t)) * Real.exp (g t) := by
    rw [hf_split, Real.exp_add, Real.exp_log (div_pos hTζ (hden_pos t ht))]
  have hmul_exp : σ t - σ₀ + σ₁_inf * p.blowupTime =
      σ₁_inf * p.blowupTime * ((p.blowupTime / (p.blowupTime - t)) * Real.exp (g t)) := by
    have he := congrArg (· * Real.exp (f t)) hψ_val; dsimp only [ψ] at he
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at he; rwa [← hexp_f]
  rw [show σ t - σ₀ = σ₁_inf * p.blowupTime *
    ((p.blowupTime / (p.blowupTime - t)) * Real.exp (g t) - 1) by linarith only [hmul_exp]]
  field_simp [(hden_pos t ht).ne']; ring

/-- Elementary bound `(T(ζ) - t) ^ (1 + r) ≤ T(ζ) * (T(ζ) - t) ^ r` for `t ∈ [0, T(ζ))`. -/
theorem pz_rpow_one_add {Tζ t r : ℝ} (ht0 : 0 ≤ t) (ht : t < Tζ) :
    (Tζ - t) ^ (1 + r) ≤ Tζ * (Tζ - t) ^ r := by
  have hdt := sub_pos.mpr ht; rw [Real.rpow_add hdt, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht0]) (Real.rpow_nonneg hdt.le r)

private theorem posZeta_bootstrap_implication {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ σ₁ σ₁_inf r T : ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (hζ : 0 < p.ζ) (hσ₀ : 0 < σ₀)
    (hσ₁ : 1 < σ₁) (hr : 0 < r) (hT : 0 < T) (hT_lt : T < p.blowupTime)
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀) (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hσ₁_inf_min : (σ₁ + 1) / 2 ≤ σ₁_inf) (hσ₁_inf_max : σ₁_inf ≤ (3 * σ₁ - 1) / 2)
    (hχ₁_tail : ∀ x ∈ Set.Ici σ₀, |χ₁ x - pzVelRef p σ₀ σ₁_inf x| ≤
      (posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (r + 1)) * x ^ (-r - 1))
    (hB_g : (2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r) * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ≤ 1)
    (hB_m₀ : ((3 * σ₁ - 1) / 2) * p.blowupTime ^ 2 *
      ((2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r) * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r) ≤
      pzM0 p σ₀ σ₁)
    (hB_half : pzC2 p σ₀ σ₁ r * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * p.blowupTime ^ r ≤ 1 / 2)
    (hboot : ∀ t ∈ Set.Icc 0 T, |pzDelta p σ₀ σ₁_inf σ (Set.Icc 0 T) t| ≤
      2 * pzC0 p σ₀ σ₁ r * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (p.blowupTime - t) ^ r) :
    ∀ t ∈ Set.Icc 0 T, pzBootProp p χ₀ χ₁ σ₀ σ₁ σ₁_inf r σ (Set.Icc 0 T) t := by
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB := posZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hNτ := sub_pos.mpr p.hτ_lt_N₁; have hTζ := p.blowupTime_pos hζ
  have hC₂ := pzC2_pos hζ hσ₀ hσ₁ hr
  have hσ₁_inf_pos : 0 < σ₁_inf := by linarith only [hσ₁, hσ₁_inf_min]
  obtain ⟨_, hσ_formula⟩ := posZeta_sigma_explicit_of_delta σ₁_inf hζ hT hT_lt hsol.hσ_smooth
    hsol.hσ_zero hsol.hσ_ge hσ₁_inf_pos
  let δ := pzDelta p σ₀ σ₁_inf σ (Set.Icc 0 T)
  let g : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, δ u / (p.blowupTime - u)
  have hg_bound : ∀ t ∈ Set.Icc 0 T, |g t| ≤ (2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r) * B := by
    intro t ht
    have hpt : ∀ u ∈ Set.Icc 0 t, ‖δ u / (p.blowupTime - u)‖ ≤
        (2 * pzC0 p σ₀ σ₁ r * B) * (p.blowupTime - u) ^ (r - 1) := fun u hu ↦ by
      have hdu : 0 < p.blowupTime - u := by linarith only [hu.2, ht.2, hT_lt]
      have hdiv := div_le_div_of_nonneg_right (hboot u ⟨hu.1, hu.2.trans ht.2⟩) hdu.le
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hdu]; rw [Real.rpow_sub hdu, Real.rpow_one] at *
      linarith only [hdiv, show 2 * pzC0 p σ₀ σ₁ r * B * (p.blowupTime - u) ^ r /
        (p.blowupTime - u) = (2 * pzC0 p σ₀ σ₁ r * B) *
        ((p.blowupTime - u) ^ r / (p.blowupTime - u)) by ring]
    have hcont : ContinuousOn
        (fun u : ℝ ↦ (2 * pzC0 p σ₀ σ₁ r * B) * (p.blowupTime - u) ^ (r - 1)) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]; exact continuousOn_const.mul ((continuousOn_const.sub
        continuousOn_id).rpow_const fun u hu ↦
          Or.inl (show p.blowupTime - u ≠ 0 by linarith only [hu.2, ht.2, hT_lt]))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.1
      (MeasureTheory.ae_of_all MeasureTheory.volume fun u hu ↦ hpt u ⟨hu.1.le, hu.2⟩)
      hcont.intervalIntegrable
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_sub_rpow_eq hr ht.1 (ht.2.trans_lt hT_lt)] at hnorm
    have hC₀_pos := pzC0_pos hζ σ₁ hσ₀ hr
    have hsub := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_self (p.blowupTime ^ r)
        (Real.rpow_nonneg (show 0 ≤ p.blowupTime - t by linarith only [ht.2, hT_lt]) r)) hr.le)
      (by positivity : 0 ≤ 2 * pzC0 p σ₀ σ₁ r * B)
    linarith only [hnorm, hsub, show (2 * pzC0 p σ₀ σ₁ r * B) * (p.blowupTime ^ r / r) =
      (2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r) * B by ring]
  intro t ht; have hdt_pos : 0 < p.blowupTime - t := by linarith only [ht.2, hT_lt]
  have hg_t := hg_bound t ht; have hfor := hσ_formula t ht
  have hm₀_rel : pzM0 p σ₀ σ₁ ≤ (p.blowupTime - t) * (σ t - t) := by
    have hmul : (p.blowupTime - t) * (σ t - σ₀) =
        σ₁_inf * p.blowupTime * (t + p.blowupTime * (Real.exp (g t) - 1)) := by
      have hfor' : σ t - σ₀ = (σ₁_inf * p.blowupTime / (p.blowupTime - t)) *
          (t + p.blowupTime * (Real.exp (g t) - 1)) := hfor
      rw [hfor']; field_simp [hdt_pos.ne']
    have heq_main : (p.blowupTime - t) * (σ t - t) = σ₀ * (p.blowupTime - t) +
        p.blowupTime * (σ₁_inf - 1) * t + t ^ 2 +
        σ₁_inf * p.blowupTime ^ 2 * (Real.exp (g t) - 1) := by
      rw [show (p.blowupTime - t) * (σ t - t) = σ₀ * (p.blowupTime - t) +
        (p.blowupTime - t) * (σ t - σ₀) - p.blowupTime * t + t ^ 2 by ring, hmul]; ring
    set κ := min σ₀ (p.blowupTime * ((σ₁ - 1) / 2))
    have h1 := mul_le_mul_of_nonneg_right (min_le_left _ _ : κ ≤ σ₀) hdt_pos.le
    have h2 := mul_le_mul_of_nonneg_right ((min_le_right _ _ : κ ≤ p.blowupTime *
      ((σ₁ - 1) / 2)).trans (mul_le_mul_of_nonneg_left
        (by linarith only [hσ₁_inf_min] : (σ₁ - 1) / 2 ≤ σ₁_inf - 1) hTζ.le)) ht.1
    have h2m : 2 * pzM0 p σ₀ σ₁ = κ * p.blowupTime := by dsimp only [pzM0, κ]; ring
    have hexp_lb : -((2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r) * B) ≤ Real.exp (g t) - 1 := by
      linarith only [Real.add_one_le_exp (g t), neg_abs_le (g t), hg_t]
    have h3 := mul_le_mul_of_nonneg_left hexp_lb
      (mul_nonneg hσ₁_inf_pos.le (sq_nonneg p.blowupTime))
    have hC₀_pos := pzC0_pos hζ σ₁ hσ₀ hr
    have h4 := mul_le_mul_of_nonneg_right hσ₁_inf_max
      (mul_nonneg (sq_nonneg p.blowupTime) (by positivity : 0 ≤ (2 * pzC0 p σ₀ σ₁ r *
        p.blowupTime ^ r / r) * B))
    linarith only [heq_main, h1, h2, h2m, h3, h4, hB_m₀, sq_nonneg t]
  have hσ_ub : σ t ≤ σ₀ + (((3 * σ₁ - 1) / 2) * p.blowupTime / (p.blowupTime - t)) *
      (t + p.blowupTime * Real.exp 1) := by
    have hnum_ub : t + p.blowupTime * (Real.exp (g t) - 1) ≤ t + p.blowupTime * Real.exp 1 := by
      have hex := Real.exp_le_exp.mpr ((le_abs_self _).trans (hg_t.trans hB_g))
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [hex, Real.exp_pos 1] :
        Real.exp (g t) - 1 ≤ Real.exp 1) hTζ.le]
    have hpos_sum : 0 ≤ t + p.blowupTime * (Real.exp (g t) - 1) :=
      nonneg_of_mul_nonneg_right (hfor ▸ sub_nonneg.mpr (hsol.hσ_ge t ht))
        (div_pos (mul_pos hσ₁_inf_pos hTζ) hdt_pos)
    have hmul := mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hσ₁_inf_max hTζ.le) hdt_pos.le)
      hnum_ub hpos_sum (div_nonneg (mul_nonneg (by linarith only [hσ₁]) hTζ.le) hdt_pos.le)
    linarith only [hfor, hmul]
  obtain ⟨hbarT_err, hbarS_err, _⟩ := barChi_rel_errors_at hζ hσ₀ hσ₁ hr hdata.hχ₀_smooth
    hdata.hχ₁_smooth hdata.hχ₀'_lim hBdd hσ₁_inf_min hχ₁_tail ht.1 (ht.2.trans_lt hT_lt)
    (hsol.σ_sub_t_ge ht) hm₀_rel
  have hδ_err : |δ t| ≤ pzC0 p σ₀ σ₁ r * B * (p.blowupTime - t) ^ r := by
    let a := fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1); let a₀ := pzVelRef p σ₀ σ₁_inf (σ t)
    let b := p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0); let b₀ := pzDenRef p t
    change |a / a₀ - 1| ≤ _ at hbarT_err; change |b / b₀ - 1| ≤ _ at hbarS_err
    have ha₀_pos : 0 < a₀ := add_pos_of_nonneg_of_pos
      (mul_nonneg hζ.le (sub_nonneg.mpr (hsol.hσ_ge t ht))) (mul_pos hσ₁_inf_pos hNτ)
    have hb₀_pos : 0 < b₀ := by
      dsimp only [b₀, pzDenRef]; rw [sub_ζ_mul_add_τ_eq p hζ t]; exact mul_pos hζ hdt_pos
    have hq_mem : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 T) :=
      mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
    have hb_pos : 0 < b := by
      have hlt := (hsol.hN_bounds (σ t, t) hq_mem).2
      rw [hsol.hN_eq (σ t, t) hq_mem, hsol.partialS_eq_barChi hq_mem] at hlt; exact sub_pos.mpr hlt
    have hdt_le := Real.rpow_le_rpow hdt_pos.le
      (by linarith only [ht.1] : p.blowupTime - t ≤ p.blowupTime) hr.le
    have hb_half : |b / b₀ - 1| ≤ 1 / 2 :=
      hbarS_err.trans ((mul_le_mul_of_nonneg_left hdt_le (mul_nonneg hC₂.le hB)).trans hB_half)
    have hratio := ratio_div_sub_one_le a a₀ b b₀ ha₀_pos.ne' hb₀_pos.ne' hb_pos.ne' hb_half
    have hδ_eq : δ t = (a / b) / (a₀ / b₀) - 1 := by
      have hs := hsol.σ_deriv_eq_barChi ht; change derivWithin σ (Set.Icc 0 T) t = a / b at hs
      change derivWithin σ (Set.Icc 0 T) t * (a₀ / b₀)⁻¹ - 1 = (a / b) / (a₀ / b₀) - 1
      rw [hs, div_eq_mul_inv (a / b)]
    have ha_le : |a / a₀ - 1| ≤ pzC2 p σ₀ σ₁ r * p.blowupTime * B * (p.blowupTime - t) ^ r := by
      have hmul := mul_le_mul_of_nonneg_left (pz_rpow_one_add (r := r) ht.1 (ht.2.trans_lt hT_lt))
        (mul_nonneg hC₂.le hB)
      linarith only [hbarT_err, hmul, show pzC2 p σ₀ σ₁ r * B * (p.blowupTime *
        (p.blowupTime - t) ^ r) = pzC2 p σ₀ σ₁ r * p.blowupTime * B * (p.blowupTime - t) ^ r by
        ring]
    have hC₀_ge : 2 * pzC2 p σ₀ σ₁ r * (p.blowupTime + 1) ≤ pzC0 p σ₀ σ₁ r := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_right hC₀_ge
      (mul_nonneg hB (Real.rpow_nonneg hdt_pos.le r))
    rw [hδ_eq]; linarith only [hratio, ha_le, hbarS_err, h1,
      show pzC0 p σ₀ σ₁ r * (B * (p.blowupTime - t) ^ r) =
        pzC0 p σ₀ σ₁ r * B * (p.blowupTime - t) ^ r by ring,
      show 2 * pzC2 p σ₀ σ₁ r * (p.blowupTime + 1) * (B * (p.blowupTime - t) ^ r) =
        2 * (pzC2 p σ₀ σ₁ r * p.blowupTime * B * (p.blowupTime - t) ^ r +
          pzC2 p σ₀ σ₁ r * B * (p.blowupTime - t) ^ r) by ring]
  exact ⟨hm₀_rel, hσ_ub, hbarT_err, hbarS_err, hδ_err⟩

/-- Continuity bootstrap establishing `pzBootProp` uniformly on `[0, T]` for `T < T(ζ)`. -/
theorem posZeta_bootstrap_on_Icc {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ σ₁ σ₁_inf r T : ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (hζ : 0 < p.ζ) (hσ₀ : 0 < σ₀)
    (hσ₁ : 1 < σ₁) (hr : 0 < r) (hT : 0 < T) (hT_lt : T < p.blowupTime)
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀) (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hσ₁_inf_min : (σ₁ + 1) / 2 ≤ σ₁_inf) (hσ₁_inf_max : σ₁_inf ≤ (3 * σ₁ - 1) / 2)
    (hχ₁_tail : ∀ x ∈ Set.Ici σ₀, |χ₁ x - pzVelRef p σ₀ σ₁_inf x| ≤
      (posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (r + 1)) * x ^ (-r - 1))
    (hB_small : posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ≤
      (1 / 2) * (r + 1) * (p.N₁ - p.τ) * σ₀ ^ (r + 1))
    (hB_g : (2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r) * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ≤ 1)
    (hB_m₀ : ((3 * σ₁ - 1) / 2) * p.blowupTime ^ 2 *
      ((2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r) * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r) ≤
      pzM0 p σ₀ σ₁)
    (hB_half : pzC2 p σ₀ σ₁ r * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * p.blowupTime ^ r ≤ 1 / 2) :
    ∀ t ∈ Set.Icc 0 T, pzBootProp p χ₀ χ₁ σ₀ σ₁ σ₁_inf r σ (Set.Icc 0 T) t := by
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB_nn := posZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hNτ := sub_pos.mpr p.hτ_lt_N₁; have hTζ_pow := Real.rpow_pos_of_pos (p.blowupTime_pos hζ) r
  have hC₀_pos := pzC0_pos hζ σ₁ hσ₀ hr
  have hσ₁_inf_gt : 1 < σ₁_inf := by linarith only [hσ₁, hσ₁_inf_min]
  let δ := pzDelta p σ₀ σ₁_inf σ (Set.Icc 0 T)
  have hδ0 : |δ 0| ≤ pzC0 p σ₀ σ₁ r * B * p.blowupTime ^ r := by
    have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hq0 : (σ₀, (0 : ℝ)) ∈ extensibleRegion σ (Set.Icc 0 T) :=
      mem_extensibleRegion.mpr ⟨h0, hsol.hσ_zero.le⟩
    have hS_eq : partialS (extensibleRegion σ (Set.Icc 0 T)) χ (σ₀, 0) =
        derivWithin χ₀ (Set.Ici σ₀) σ₀ := by
      rw [partialS_eq_derivWithin_Ici hq0 (hsol.hχ_smooth.differentiableOn two_ne_zero (σ₀, 0) hq0),
        hsol.hσ_zero]
      exact derivWithin_congr (fun s hs ↦ hsol.hinit_χ s hs) (hsol.hinit_χ σ₀ Set.self_mem_Ici)
    have hδ0_eq : δ 0 = initialShockSpeed p χ₀ χ₁ σ₀ / σ₁_inf - 1 := by
      dsimp only [δ, pzDelta, pzVelRef, pzDenRef]
      rw [hsol.σ_deriv_eq_barChi h0,
        ← hsol.partialT_eq_barChi (mem_extensibleRegion.mpr ⟨h0, le_rfl⟩),
        ← hsol.partialS_eq_barChi (mem_extensibleRegion.mpr ⟨h0, le_rfl⟩), hsol.hσ_zero, mul_zero,
        zero_add, sub_self, mul_zero, zero_add, hsol.hinit_χt σ₀ Set.self_mem_Ici, hS_eq,
        initialShockSpeed_def]; field_simp [hNτ.ne']
    rw [hδ0_eq]; exact (posZeta_initial_speed_delta_le hζ hσ₀ hr hdata hBdd hσ₁_inf_gt hχ₁_tail
      hB_small).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        hB_nn) hTζ_pow.le)
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · refine posZeta_bootstrap_implication hζ hσ₀ hσ₁ hr hT hT_lt hdata hsol hBdd hσ₁_inf_min
      hσ₁_inf_max hχ₁_tail hB_g hB_m₀ hB_half fun t ht ↦ ?_
    obtain ⟨hS0, hT0⟩ := barChi_first_partials_sub_le hσ₀ hr hdata.hχ₀_smooth hdata.hχ₁_smooth
      hdata.hχ₀'_lim hBdd hχ₁_tail ht.1 (hsol.σ_sub_t_ge ht)
    rw [show posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r = 0 from hB0.symm] at hS0 hT0
    simp only [mul_zero, zero_div, zero_mul] at hS0 hT0
    have hnum_ne : p.ζ * (σ t - σ₀) + σ₁_inf * (p.N₁ - p.τ) ≠ 0 := (add_pos_of_nonneg_of_pos
      (mul_nonneg hζ.le (sub_nonneg.mpr (hsol.hσ_ge t ht)))
      (mul_pos (by linarith only [hσ₁_inf_gt]) hNτ)).ne'
    have hden_ne : p.N₁ - (p.ζ * t + p.τ) ≠ 0 := by
      rw [sub_ζ_mul_add_τ_eq p hζ t]; exact (mul_pos hζ (by linarith only [ht.2, hT_lt])).ne'
    have hδt0 : δ t = 0 := by
      dsimp only [δ, pzDelta, pzVelRef, pzDenRef]
      rw [hsol.σ_deriv_eq_barChi ht, sub_eq_zero.mp (abs_nonpos_iff.mp hS0),
        sub_eq_zero.mp (abs_nonpos_iff.mp hT0), inv_div]; field_simp [hnum_ne, hden_ne]; ring
    change |δ t| ≤ _; rw [hδt0, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hB_nn)
      (Real.rpow_nonneg (by linarith only [ht.2, hT_lt]) r)
  · obtain ⟨hδ_cont, _⟩ := posZeta_sigma_explicit_of_delta σ₁_inf hζ hT hT_lt hsol.hσ_smooth
      hsol.hσ_zero hsol.hσ_ge (by linarith only [hσ₁_inf_gt])
    let S : Set ℝ := {t ∈ Set.Icc 0 T |
      ∀ u ∈ Set.Icc 0 t, |δ u| ≤ 2 * pzC0 p σ₀ σ₁ r * B * (p.blowupTime - u) ^ r}
    have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT.le⟩, fun u hu ↦ by
      have : u = 0 := le_antisymm hu.2 hu.1; subst this; simp only [sub_zero]
      linarith only [hδ0, mul_nonneg (mul_nonneg hC₀_pos.le hB_nn) hTζ_pow.le]⟩
    have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩; set t_star : ℝ := sSup S
    have ht_star_mem : t_star ∈ Set.Icc 0 T :=
      ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ ht ↦ ht.1.2⟩
    have hdiff_cont : ContinuousOn
        (fun v ↦ |δ v| - 2 * pzC0 p σ₀ σ₁ r * B * (p.blowupTime - v) ^ r) (Set.Icc 0 T) :=
      hδ_cont.abs.sub (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun v hv ↦ Or.inl (show p.blowupTime - v ≠ 0 by linarith only [hv.2, hT_lt])))
    have hle_on_star : ∀ u ∈ Set.Icc 0 t_star,
        |δ u| ≤ 2 * pzC0 p σ₀ σ₁ r * B * (p.blowupTime - u) ^ r := by
      intro u hu; rcases lt_or_eq_of_le hu.2 with hu_lt | rfl
      · obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hu_lt
        exact ht₁_mem.2 u ⟨hu.1, ht₁_gt.le⟩
      · rcases eq_or_lt_of_le ht_star_mem.1 with ht0 | ht_pos
        · rw [← ht0]; simp only [sub_zero]
          linarith only [hδ0, mul_nonneg (mul_nonneg hC₀_pos.le hB_nn) hTζ_pow.le]
        · have hIoo := Ioo_mem_nhdsLT ht_pos
          refine sub_nonpos.mp (le_of_tendsto
            ((hdiff_cont.continuousWithinAt ht_star_mem).tendsto.mono_left
              (nhdsWithin_le_of_mem (Filter.mem_of_superset hIoo fun v hv ↦
                ⟨hv.1.le, hv.2.le.trans ht_star_mem.2⟩))) ?_)
          filter_upwards [hIoo] with v hv
          obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hv.2
          exact sub_nonpos.mpr (ht₁_mem.2 v ⟨hv.1.le, ht₁_gt.le⟩)
    have hstrict_at_star : |δ t_star| < 2 * pzC0 p σ₀ σ₁ r * B * (p.blowupTime - t_star) ^ r := by
      rcases eq_or_lt_of_le ht_star_mem.1 with ht0 | ht_pos
      · rw [← ht0]; simp only [sub_zero]
        linarith only [hδ0, mul_pos (mul_pos hC₀_pos hB_pos) hTζ_pow]
      · have hCB_pos := mul_pos (mul_pos hC₀_pos hB_pos) (Real.rpow_pos_of_pos
          (by linarith only [ht_star_mem.2, hT_lt] : 0 < p.blowupTime - t_star) r)
        have hd_eq : ∀ u ∈ Set.Icc 0 t_star,
            derivWithin σ (Set.Icc 0 t_star) u = derivWithin σ (Set.Icc 0 T) u := fun u hu ↦
          derivWithin_subset (Set.Icc_subset_Icc_right ht_star_mem.2) (uniqueDiffOn_Icc ht_pos u hu)
            ((hsol.hσ_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
              one_ne_zero u ⟨hu.1, hu.2.trans ht_star_mem.2⟩)
        have h5 := (posZeta_bootstrap_implication hζ hσ₀ hσ₁ hr ht_pos
          (ht_star_mem.2.trans_lt hT_lt) hdata (hsol.mono ht_pos ht_star_mem.2) hBdd
          hσ₁_inf_min hσ₁_inf_max hχ₁_tail hB_g hB_m₀ hB_half
          (fun u hu ↦ by
            have := hle_on_star u hu; dsimp only [δ, pzDelta] at this ⊢; rwa [hd_eq u hu])
          t_star ⟨ht_pos.le, le_rfl⟩).2.2.2.2
        have h5' : |δ t_star| ≤ pzC0 p σ₀ σ₁ r * B * (p.blowupTime - t_star) ^ r := by
          dsimp only [δ, pzDelta] at h5 ⊢; rwa [hd_eq t_star ⟨ht_pos.le, le_rfl⟩] at h5
        linarith only [h5', hCB_pos]
    have ht_star_eq_T : t_star = T := by
      by_contra hne
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hdiff_cont.continuousWithinAt ht_star_mem).tendsto.eventually
          (Iio_mem_nhds (sub_neg.mpr hstrict_at_star)))
      set t₁ : ℝ := min T (t_star + η / 2)
      have ht₁_gt : t_star < t₁ :=
        lt_min (lt_of_le_of_ne ht_star_mem.2 hne) (by linarith only [hη_pos])
      have ht₁_icc : t₁ ∈ Set.Icc 0 T := ⟨ht_star_mem.1.trans ht₁_gt.le, min_le_left _ _⟩
      have ht₁_mem_S : t₁ ∈ S := ⟨ht₁_icc, fun u hu ↦ by
        rcases le_or_gt u t_star with hu_le | hu_gt
        · exact hle_on_star u ⟨hu.1, hu_le⟩
        · have hu_ball : u ∈ Metric.ball t_star η := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
            linarith only [min_le_right T (t_star + η / 2), hu.2, hη_pos]
          exact sub_nonpos.mp (hη_sub ⟨hu_ball, ⟨hu.1, hu.2.trans ht₁_icc.2⟩⟩).le⟩
      exact not_lt_of_ge (le_csSup hS_bdd ht₁_mem_S) ht₁_gt
    exact posZeta_bootstrap_implication hζ hσ₀ hσ₁ hr hT hT_lt hdata hsol hBdd hσ₁_inf_min
      hσ₁_inf_max hχ₁_tail hB_g hB_m₀ hB_half fun t ht ↦ hle_on_star t (ht_star_eq_T ▸ ht)

end

end Papers.arxiv_2102_07600
