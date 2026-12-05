module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.ExamplesPart2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Half-Line Semi-Wavefront Building Blocks for Non-Lipschitz Plateau Examples

This module formalizes the two half-line semi-wavefront sub-constructions (`exOtherNeg*` at `α = 0`
and `exOtherPos*` at `α = 1`) from Example 6.2 (``) in Section 6 of Diego Berti,
Andrea Corli, and Luisa Malaguti, *Diffusion-convection reaction equations with sign-changing
diffusivity and bistable reaction term* (`arXiv:2107.10530v1`), verified under standard Lean
axioms. The global pasted plateau wavefront (`exOtherGlobal*`) and non-plateau example
(``) live in `Papers/arxiv_2107_10530/ExamplesOtherGlobal.lean`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10530`.

* **First half-line sub-construction (`α = 0`, `D(φ) = -φ²`)**:
  `exOtherNegD`, `exOtherNegg`, `exOtherNegh`, `exOtherNegf`, `exOtherNegz`,
  `exOtherNeg_not_isSublinearAtGamma`, `exOtherNeg_z_solves_ode`, `exOtherNeg_div_integrable`,
  `exOtherNeg_exists_semiWavefrontFromOne`.
* **Second half-line sub-construction (`α = 1`, `D(φ) = (φ - 1)²`)**:
  `exOtherPosD`, `exOtherPosg`, `exOtherPosz`, `exOtherPosh`, `exOtherPosf`,
  `exOtherPos_z_solves_ode`, `exOtherPos_exists_semiWavefrontToZero`.

## Source correspondence

* `BCM3_21_07_21.tex` (`arXiv:2107.10530v1`):
  - Section 6 (``, L1797–1850, equations `(6.5)`–`(6.6)`):
    `exOtherNegD`..`exOtherPos_exists_semiWavefrontToZero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Shared Power-Growth, Signed-Power, and Logarithmic Divergence Helpers -/

section LocalHelpers

private lemma tendsto_rpow_neg_nhdsGT {q : ℝ} (hq : q < 0) :
    Tendsto (fun x : ℝ ↦ x ^ q) (𝓝[>] 0) atTop := by
  have hy : 0 < -q := neg_pos.mpr hq
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (-q)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((Real.continuousAt_rpow_const 0 (-q) (Or.inr hy.le)).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by rw [Real.zero_rpow hy.ne']))
      (eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ Real.rpow_pos_of_pos hx _)
  refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_neg hx.le, neg_neg]

private lemma abs_rpow_div_eq_signedRpow_div {σ x : ℝ} (hx : x ≠ 0) :
    |x| ^ ((σ + 1) / 2) / x = signedRpow σ x / |x| ^ ((σ + 1) / 2) := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hp : |x| ^ ((σ + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hax _).ne'
  rw [div_eq_div_iff hx hp]
  calc |x| ^ ((σ + 1) / 2) * |x| ^ ((σ + 1) / 2)
      = |x| ^ ((σ + 1) / 2 + (σ + 1) / 2) := (Real.rpow_add hax _ _).symm
    _ = |x| ^ ((σ - 1) + 2) := by congr 1; ring
    _ = |x| ^ (σ - 1) * |x| ^ (2 : ℝ) := Real.rpow_add hax _ _
    _ = |x| ^ (σ - 1) * x ^ 2 := by rw [Real.rpow_two, sq_abs]
    _ = signedRpow σ x * x := by rw [signedRpow_apply]; ring

private lemma abs_signedRpow {σ x : ℝ} (hσ : 0 < σ) :
    |signedRpow σ x| = |x| ^ σ := by
  rw [signedRpow_eq_ite hσ]
  rcases le_or_gt x 0 with hx | hx
  · simp only [hx, ↓reduceIte, abs_neg, abs_of_nonpos hx,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx) _)]
  · simp only [not_le.mpr hx, ↓reduceIte, abs_of_pos hx,
      abs_of_nonneg (Real.rpow_nonneg hx.le _)]

private lemma not_isSublinearAtGamma_of_lower {g : ℝ → ℝ} {γ c σ δ₀ : ℝ}
    (hc : 0 < c) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hδ₀ : 0 < δ₀)
    (hbd : ∀ φ ∈ Ioo (γ - δ₀) (γ + δ₀), c * |φ - γ| ^ σ ≤ |g φ|) :
    ¬ IsSublinearAtGamma g γ := by
  rintro ⟨L, hL, δ, hδ, hside⟩
  have htop := tendsto_rpow_neg_nhdsGT (show σ - 1 < 0 by linarith [hσ.2])
  obtain ⟨d, hd_big, ⟨hd_pos, hd_lt⟩⟩ := ((htop.eventually (eventually_gt_atTop (L / c))).and
    (Ioo_mem_nhdsGT (lt_min hδ₀ hδ))).exists
  have hd0 : d < δ₀ := hd_lt.trans_le (min_le_left _ _)
  have hd1 : d < δ := hd_lt.trans_le (min_le_right _ _)
  have hcd : L * d < c * d ^ σ := by
    have h1 : L < c * d ^ (σ - 1) := mul_comm (d ^ (σ - 1)) c ▸ (div_lt_iff₀ hc).mp hd_big
    calc L * d < c * d ^ (σ - 1) * d := mul_lt_mul_of_pos_right h1 hd_pos
      _ = c * (d ^ (σ - 1) * d ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = c * d ^ σ := by rw [← Real.rpow_add hd_pos]; congr 2; ring
  rcases hside with hLside | hRside
  · have hlo := hbd (γ - d) ⟨by linarith, by linarith⟩
    have hhi := hLside (γ - d) ⟨by linarith, by linarith⟩
    rw [show γ - d - γ = -d by ring, abs_neg, abs_of_pos hd_pos] at hlo hhi
    linarith
  · have hlo := hbd (γ + d) ⟨by linarith, by linarith⟩
    have hhi := hRside (γ + d) ⟨by linarith, by linarith⟩
    rw [show γ + d - γ = d by ring, abs_of_pos hd_pos] at hlo hhi
    linarith

private lemma integral_neg_inv_one_sub {m u : ℝ} (hmu : m ≤ u) (hu : u < 1) :
    ∫ s in m..u, -(1 / (1 - s)) = Real.log (1 - u) - Real.log (1 - m) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ Real.log (1 - s)) (fun s hs ↦ ?_) ?_
  · rw [uIcc_of_le hmu] at hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    exact (((hasDerivAt_id' s).const_sub 1).log hs1.ne').congr_deriv (by ring)
  · exact (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
      rw [uIcc_of_le hmu] at hs; dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hu]).neg
      |>.intervalIntegrable

private lemma tendsto_log_one_sub_atBot :
    Tendsto (fun u : ℝ ↦ Real.log (1 - u)) (𝓝[<] 1) atBot := by
  have hsub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
        |>.trans_eq (congrArg nhds (sub_self (1 : ℝ))))
      (eventually_of_mem self_mem_nhdsWithin fun u (hu : u < 1) ↦ sub_pos.mpr hu)
  exact Real.tendsto_log_nhdsGT_zero.comp hsub

private lemma strictAntiOn_if_le {f₁ f₂ : ℝ → ℝ} {a c : ℝ}
    (h1 : StrictAntiOn f₁ (Iic a)) (h2 : StrictAntiOn f₂ (Icc a c))
    (hmatch : f₁ a = f₂ a) :
    StrictAntiOn (fun ξ ↦ if ξ ≤ a then f₁ ξ else f₂ ξ) (Iic c) := by
  intro x hx y hy hxy
  by_cases hxa : x ≤ a
  · by_cases hya : y ≤ a
    · simp only [hxa, hya, ↓reduceIte]; exact h1 hxa hya hxy
    · simp only [hxa, hya, ↓reduceIte]
      have hax : x ≤ a := hxa
      have hay : a < y := not_le.mp hya
      calc f₂ y < f₂ a := h2 ⟨le_rfl, hay.le.trans hy⟩ ⟨hay.le, hy⟩ hay
        _ = f₁ a := hmatch.symm
        _ ≤ f₁ x := h1.antitoneOn hax le_rfl hax
  · have hay : ¬ y ≤ a := fun h ↦ hxa (hxy.le.trans h)
    simp only [hxa, hay, ↓reduceIte]
    exact h2 ⟨(not_le.mp hxa).le, hxy.le.trans hy⟩ ⟨(not_le.mp hay).le, hy⟩ hxy

end LocalHelpers

/-! ### 2. First Half-Line Sub-Construction for Plateaus (`α = 0`, `D(φ) = -φ²`) -/

section ExampleOtherNeg

/-- Negative diffusivity `D(φ) = -φ²` on `[0, 1]` with degeneracy at `α = 0`. -/
def exOtherNegD (φ : ℝ) : ℝ := -φ ^ 2

theorem exOtherNegD_def : exOtherNegD = fun φ ↦ -φ ^ 2 := by rfl

@[simp, grind =]
theorem exOtherNegD_apply (φ : ℝ) : exOtherNegD φ = -φ ^ 2 := by rfl

/-- Non-Lipschitz bistable reaction `g(φ) = ((σ + 1)/2) (φ - γ)|φ - γ|^(σ - 1) (1 - φ)²` on
`[0, 1]` for `σ, γ ∈ (0, 1)`. -/
def exOtherNegg (σ γ φ : ℝ) : ℝ :=
  (σ + 1) / 2 * signedRpow σ (φ - γ) * (1 - φ) ^ 2

theorem exOtherNegg_def (σ γ : ℝ) :
    exOtherNegg σ γ = fun φ ↦ (σ + 1) / 2 * signedRpow σ (φ - γ) * (1 - φ) ^ 2 := by rfl

@[simp, grind =]
theorem exOtherNegg_apply (σ γ φ : ℝ) :
    exOtherNegg σ γ φ = (σ + 1) / 2 * signedRpow σ (φ - γ) * (1 - φ) ^ 2 := by rfl

/-- Explicit formula matching `(σ + 1)/2 * (φ - γ) * |φ - γ|^(σ - 1) * (1 - φ)²`. -/
theorem exOtherNegg_eq_formula (σ γ φ : ℝ) :
    exOtherNegg σ γ φ = (σ + 1) / 2 * (φ - γ) * |φ - γ| ^ (σ - 1) * (1 - φ) ^ 2 := by
  simp only [exOtherNegg_apply, signedRpow_apply]; ring

/-- Convection derivative `h(φ) = (1 - 2φ) |φ - γ|^((σ + 1)/2)` for the `α = 0` plateau
sub-construction. -/
def exOtherNegh (σ γ φ : ℝ) : ℝ :=
  (1 - 2 * φ) * |φ - γ| ^ ((σ + 1) / 2)

theorem exOtherNegh_def (σ γ : ℝ) :
    exOtherNegh σ γ = fun φ ↦ (1 - 2 * φ) * |φ - γ| ^ ((σ + 1) / 2) := by rfl

@[simp, grind =]
theorem exOtherNegh_apply (σ γ φ : ℝ) :
    exOtherNegh σ γ φ = (1 - 2 * φ) * |φ - γ| ^ ((σ + 1) / 2) := by rfl

/-- Convection flux primitive `f(φ) = ∫₀^φ exOtherNegh σ γ s ds`. -/
def exOtherNegf (σ γ φ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..φ, exOtherNegh σ γ s

theorem exOtherNegf_def (σ γ : ℝ) :
    exOtherNegf σ γ = fun φ ↦ ∫ s in (0 : ℝ)..φ, exOtherNegh σ γ s := by rfl

@[simp, grind =]
theorem exOtherNegf_apply (σ γ φ : ℝ) :
    exOtherNegf σ γ φ = ∫ s in (0 : ℝ)..φ, exOtherNegh σ γ s := by rfl

/-- Reduced flux profile `z(φ) = φ |φ - γ|^((σ + 1)/2) (1 - φ)` vanishing at `0, γ, 1`. -/
def exOtherNegz (σ γ φ : ℝ) : ℝ :=
  φ * |φ - γ| ^ ((σ + 1) / 2) * (1 - φ)

theorem exOtherNegz_def (σ γ : ℝ) :
    exOtherNegz σ γ = fun φ ↦ φ * |φ - γ| ^ ((σ + 1) / 2) * (1 - φ) := by rfl

@[simp, grind =]
theorem exOtherNegz_apply (σ γ φ : ℝ) :
    exOtherNegz σ γ φ = φ * |φ - γ| ^ ((σ + 1) / 2) * (1 - φ) := by rfl

/-- Sublinearity at `γ` fails for `exOtherNegg σ γ` whenever `σ, γ ∈ (0, 1)`. -/
theorem exOtherNeg_not_isSublinearAtGamma {σ γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) : ¬ IsSublinearAtGamma (exOtherNegg σ γ) γ := by
  have hc : 0 < (σ + 1) / 2 * ((1 - γ) / 2) ^ 2 :=
    mul_pos (by linarith [hσ.1]) (pow_pos (by linarith [hγ.2]) 2)
  refine not_isSublinearAtGamma_of_lower hc hσ (show 0 < (1 - γ) / 2 by linarith [hγ.2])
    fun φ hφ ↦ ?_
  have h1φ : (1 - γ) / 2 ≤ 1 - φ := by linarith [hφ.2]
  have hsq : ((1 - γ) / 2) ^ 2 ≤ (1 - φ) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hγ.2]) h1φ 2
  rw [exOtherNegg_apply, abs_mul, abs_mul, abs_of_pos (by linarith [hσ.1] : 0 < (σ + 1) / 2),
    abs_signedRpow hσ.1, abs_of_nonneg (sq_nonneg (1 - φ))]
  calc (σ + 1) / 2 * ((1 - γ) / 2) ^ 2 * |φ - γ| ^ σ
      = (σ + 1) / 2 * |φ - γ| ^ σ * ((1 - γ) / 2) ^ 2 := by ring
    _ ≤ (σ + 1) / 2 * |φ - γ| ^ σ * (1 - φ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (by linarith [hσ.1]) (Real.rpow_nonneg (abs_nonneg _) _))

private lemma exOtherNegz_continuous {σ γ : ℝ} (hσ : 0 < σ) :
    Continuous (exOtherNegz σ γ) := by
  rw [exOtherNegz_def]
  exact (continuous_id.mul ((continuous_id.sub continuous_const).abs.rpow_const
    fun _ ↦ Or.inr (by linarith))).mul (continuous_const.sub continuous_id)

private lemma exOtherNegh_continuous {σ γ : ℝ} (hσ : 0 < σ) :
    Continuous (exOtherNegh σ γ) := by
  rw [exOtherNegh_def]
  exact (continuous_const.sub (continuous_const.mul continuous_id)).mul
    ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr (by linarith))

private lemma exOtherNegg_continuous {σ γ : ℝ} (hσ : 0 < σ) :
    Continuous (exOtherNegg σ γ) := by
  rw [exOtherNegg_def]
  exact (continuous_const.mul ((signedRpow_continuous hσ).comp
    (continuous_id.sub continuous_const))).mul ((continuous_const.sub continuous_id).pow 2)

private lemma exOtherNegz_hasDerivAt_raw {σ γ φ : ℝ} (hne : φ - γ ≠ 0) :
    HasDerivAt (exOtherNegz σ γ)
      ((1 - 2 * φ) * |φ - γ| ^ ((σ + 1) / 2) +
        φ * (1 - φ) * (((σ + 1) / 2) * |φ - γ| ^ ((σ + 1) / 2) / (φ - γ))) φ := by
  have heq : exOtherNegz σ γ = fun t ↦ (t * (1 - t)) * |t - γ| ^ ((σ + 1) / 2) := by
    ext t; simp only [exOtherNegz_apply]; ring
  rw [heq]
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * φ) φ :=
    ((hasDerivAt_id' φ).mul ((hasDerivAt_id' φ).const_sub 1)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ |t - γ| ^ ((σ + 1) / 2))
      (((σ + 1) / 2) * |φ - γ| ^ ((σ + 1) / 2) / (φ - γ)) φ :=
    (HasDerivAt.comp (h := fun t : ℝ ↦ t - γ) φ (abs_rpow_hasDerivAt (p := (σ + 1) / 2) hne)
      ((hasDerivAt_id' φ).sub_const γ)).congr_deriv (by ring)
  exact hd1.mul hd2

/-- On `(0, γ) ∪ (γ, 1)`, `exOtherNegz σ γ` is positive, solves `z' = h - D g / z`, vanishes at
`0, γ, 1`, and satisfies `z'(γ⁻) = -∞` and `z'(γ⁺) = +∞`. -/
theorem exOtherNeg_z_solves_ode {σ γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    (∀ φ ∈ Ioo (0 : ℝ) γ ∪ Ioo γ 1, 0 < exOtherNegz σ γ φ ∧
      HasDerivAt (exOtherNegz σ γ)
        (exOtherNegh σ γ φ - exOtherNegD φ * exOtherNegg σ γ φ / exOtherNegz σ γ φ) φ) ∧
    exOtherNegz σ γ 0 = 0 ∧ exOtherNegz σ γ γ = 0 ∧ exOtherNegz σ γ 1 = 0 ∧
    Tendsto (deriv (exOtherNegz σ γ)) (𝓝[<] γ) atBot ∧
    Tendsto (deriv (exOtherNegz σ γ)) (𝓝[>] γ) atTop := by
  let p := (σ + 1) / 2
  have hp_pos : 0 < p := by dsimp [p]; linarith [hσ.1]
  have hp_lt1 : p < 1 := by dsimp [p]; linarith [hσ.2]
  have hmain : ∀ φ ∈ Ioo (0 : ℝ) γ ∪ Ioo γ 1, 0 < exOtherNegz σ γ φ ∧
      HasDerivAt (exOtherNegz σ γ)
        (exOtherNegh σ γ φ - exOtherNegD φ * exOtherNegg σ γ φ / exOtherNegz σ γ φ) φ := by
    intro φ hφ
    have h01 : φ ∈ Ioo (0 : ℝ) 1 ∧ φ - γ ≠ 0 := by
      rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨h1, h2.trans hγ.2⟩, sub_ne_zero.mpr h2.ne⟩
      · exact ⟨⟨hγ.1.trans h1, h2⟩, sub_ne_zero.mpr h1.ne'⟩
    have hpos : 0 < exOtherNegz σ γ φ := by
      rw [exOtherNegz_apply]
      exact mul_pos (mul_pos h01.1.1 (Real.rpow_pos_of_pos (abs_pos.mpr h01.2) _))
        (sub_pos.mpr h01.1.2)
    refine ⟨hpos, (exOtherNegz_hasDerivAt_raw h01.2).congr_deriv ?_⟩
    have hφ0 : φ ≠ 0 := h01.1.1.ne'
    have h1φ0 : 1 - φ ≠ 0 := (sub_pos.mpr h01.1.2).ne'
    have hr0 : |φ - γ| ^ p ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr h01.2) _).ne'
    rw [show p * |φ - γ| ^ p / (φ - γ) = p * (|φ - γ| ^ p / (φ - γ)) from mul_div_assoc _ _ _,
      abs_rpow_div_eq_signedRpow_div h01.2]
    simp only [exOtherNegh_apply, exOtherNegD_apply, exOtherNegg_apply, exOtherNegz_apply]
    change (1 - 2 * φ) * |φ - γ| ^ p + φ * (1 - φ) * (p * (signedRpow σ (φ - γ) / |φ - γ| ^ p)) =
      (1 - 2 * φ) * |φ - γ| ^ p -
        -φ ^ 2 * (p * signedRpow σ (φ - γ) * (1 - φ) ^ 2) / (φ * |φ - γ| ^ p * (1 - φ))
    field_simp [hφ0, h1φ0, hr0]
    ring
  refine ⟨hmain, by simp [exOtherNegz_apply],
    by rw [exOtherNegz_apply, sub_self, abs_zero, Real.zero_rpow hp_pos.ne', mul_zero, zero_mul],
    by simp [exOtherNegz_apply], ?_, ?_⟩
  · -- Left limit `z'(γ⁻) = -∞`
    let cL := p * (γ / 2) * (1 - γ)
    have hcL : 0 < cL := mul_pos (mul_pos hp_pos (half_pos hγ.1)) (sub_pos.mpr hγ.2)
    have hsub : Tendsto (fun φ : ℝ ↦ γ - φ) (𝓝[<] γ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.sub continuous_id).tendsto γ).mono_left nhdsWithin_le_nhds
          |>.trans_eq (congrArg nhds (sub_self γ)))
        (eventually_of_mem self_mem_nhdsWithin fun φ (hφ : φ < γ) ↦ sub_pos.mpr hφ)
    have hdiv_top := (tendsto_rpow_neg_nhdsGT (show p - 1 < 0 by linarith)).comp hsub
    have hbd : ∀ᶠ φ in 𝓝[<] γ, deriv (exOtherNegz σ γ) φ ≤ 3 - cL * (γ - φ) ^ (p - 1) := by
      filter_upwards [Ioo_mem_nhdsLT (max_lt (half_lt_self hγ.1) (by linarith : γ - 1 < γ))]
        with φ ⟨hlo, hhi⟩
      have hlo1 : γ / 2 < φ := (le_max_left _ _).trans_lt hlo
      have hlo2 : γ - 1 < φ := (le_max_right _ _).trans_lt hlo
      have hd := (exOtherNegz_hasDerivAt_raw (σ := σ) (sub_ne_zero.mpr hhi.ne)).deriv
      rw [hd]
      have hd_pos : 0 < γ - φ := sub_pos.mpr hhi
      have habs : |φ - γ| = γ - φ := by rw [abs_of_neg (sub_neg.mpr hhi), neg_sub]
      rw [habs, show p * (γ - φ) ^ p / (φ - γ) = -(p * (γ - φ) ^ (p - 1)) by
        rw [show φ - γ = -(γ - φ) by ring, div_neg, mul_div_assoc,
          Real.rpow_sub hd_pos, Real.rpow_one]]
      have hterm1 : (1 - 2 * φ) * (γ - φ) ^ p ≤ 3 := by
        have hr_le1 : (γ - φ) ^ p ≤ 1 := Real.rpow_le_one hd_pos.le (by linarith) hp_pos.le
        have h12 : 1 - 2 * φ ≤ 3 := by linarith [hγ.1]
        by_cases hnn : 0 ≤ 1 - 2 * φ
        · calc (1 - 2 * φ) * (γ - φ) ^ p ≤ (1 - 2 * φ) * 1 :=
              mul_le_mul_of_nonneg_left hr_le1 hnn
            _ ≤ 3 := by linarith
        · have : (1 - 2 * φ) * (γ - φ) ^ p ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (not_le.mp hnn).le (Real.rpow_nonneg hd_pos.le _)
          linarith
      have hcoef : cL ≤ p * φ * (1 - φ) := by
        dsimp [cL]
        have : γ / 2 * (1 - γ) ≤ φ * (1 - φ) :=
          mul_le_mul hlo1.le (by linarith) (by linarith [hγ.2]) (by linarith [hγ.1])
        nlinarith
      have hrp : 0 ≤ (γ - φ) ^ (p - 1) := Real.rpow_nonneg hd_pos.le _
      have hmul : cL * (γ - φ) ^ (p - 1) ≤ p * φ * (1 - φ) * (γ - φ) ^ (p - 1) :=
        mul_le_mul_of_nonneg_right hcoef hrp
      change (1 - 2 * φ) * (γ - φ) ^ p + φ * (1 - φ) * -(p * (γ - φ) ^ (p - 1)) ≤ _
      linarith
    refine tendsto_atBot_mono' (𝓝[<] γ) hbd (tendsto_atBot.mpr fun M ↦ ?_)
    filter_upwards [hdiv_top.eventually (eventually_gt_atTop ((3 - M) / cL))] with φ hφ
    dsimp only [Function.comp_apply] at hφ
    linarith [(div_lt_iff₀ hcL).mp hφ]
  · -- Right limit `z'(γ⁺) = +∞`
    let cR := p * γ * ((1 - γ) / 2)
    have hcR : 0 < cR := mul_pos (mul_pos hp_pos hγ.1) (by linarith [hγ.2])
    have hsub : Tendsto (fun φ : ℝ ↦ φ - γ) (𝓝[>] γ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.sub continuous_const).tendsto γ).mono_left nhdsWithin_le_nhds
          |>.trans_eq (congrArg nhds (sub_self γ)))
        (eventually_of_mem self_mem_nhdsWithin fun φ (hφ : γ < φ) ↦ sub_pos.mpr hφ)
    have hdiv_top := (tendsto_rpow_neg_nhdsGT (show p - 1 < 0 by linarith)).comp hsub
    have hbd : ∀ᶠ φ in 𝓝[>] γ, -3 + cR * (φ - γ) ^ (p - 1) ≤ deriv (exOtherNegz σ γ) φ := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith [hγ.2] : γ < (1 + γ) / 2)
        (by linarith : γ < γ + 1))] with φ ⟨hlo, hhi⟩
      have hhi1 : φ < (1 + γ) / 2 := hhi.trans_le (min_le_left _ _)
      have hhi2 : φ < γ + 1 := hhi.trans_le (min_le_right _ _)
      have hd := (exOtherNegz_hasDerivAt_raw (σ := σ) (sub_ne_zero.mpr hlo.ne')).deriv
      rw [hd]
      have hd_pos : 0 < φ - γ := sub_pos.mpr hlo
      rw [abs_of_pos hd_pos, show p * (φ - γ) ^ p / (φ - γ) = p * (φ - γ) ^ (p - 1) by
        rw [mul_div_assoc, Real.rpow_sub hd_pos, Real.rpow_one]]
      have hterm1 : -3 ≤ (1 - 2 * φ) * (φ - γ) ^ p := by
        have hr_le1 : (φ - γ) ^ p ≤ 1 := Real.rpow_le_one hd_pos.le (by linarith) hp_pos.le
        by_cases hnn : 0 ≤ 1 - 2 * φ
        · have : 0 ≤ (1 - 2 * φ) * (φ - γ) ^ p :=
            mul_nonneg hnn (Real.rpow_nonneg hd_pos.le _)
          linarith
        · have hneg : 2 * φ - 1 ≤ 3 := by linarith [hγ.2]
          have := mul_le_mul_of_nonneg_left hr_le1 (show 0 ≤ 2 * φ - 1 by linarith)
          linarith
      have hcoef : cR ≤ p * φ * (1 - φ) := by
        dsimp [cR]
        have : γ * ((1 - γ) / 2) ≤ φ * (1 - φ) :=
          mul_le_mul hlo.le (by linarith) (by linarith [hγ.2]) (hγ.1.trans hlo).le
        nlinarith
      have hmul : cR * (φ - γ) ^ (p - 1) ≤ p * φ * (1 - φ) * (φ - γ) ^ (p - 1) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hd_pos.le _)
      change _ ≤ (1 - 2 * φ) * (φ - γ) ^ p + φ * (1 - φ) * (p * (φ - γ) ^ (p - 1))
      linarith
    refine tendsto_atTop_mono' (𝓝[>] γ) hbd (tendsto_atTop.mpr fun M ↦ ?_)
    filter_upwards [hdiv_top.eventually (eventually_gt_atTop ((M + 3) / cR))] with φ hφ
    dsimp only [Function.comp_apply] at hφ
    linarith [(div_lt_iff₀ hcR).mp hφ]

/-- Integrability of `D / z` at `0⁺`, `γ⁻`, and `γ⁺`, and divergence to `-∞` at `1⁻` (`ξ₁ = -∞`). -/
theorem exOtherNeg_div_integrable {σ γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ exOtherNegD s / exOtherNegz σ γ s) volume 0 γ ∧
    (∀ u ∈ Ico γ 1, IntervalIntegrable (fun s ↦ exOtherNegD s / exOtherNegz σ γ s) volume γ u) ∧
    Tendsto (fun u ↦ ∫ s in γ..u, exOtherNegD s / exOtherNegz σ γ s) (𝓝[<] 1) atBot := by
  let p := (σ + 1) / 2
  have hp_gt : -1 < -p := by dsimp [p]; linarith [hσ.2]
  have hp_ne : -p ≠ 0 := by dsimp [p]; linarith [hσ.1]
  have hp_pos_ne : p ≠ 0 := by dsimp [p]; linarith [hσ.1]
  have hint_L : IntervalIntegrable (fun s ↦ exOtherNegD s / exOtherNegz σ γ s) volume 0 γ := by
    have hc : ContinuousOn (fun s : ℝ ↦ -s / (1 - s)) (Icc 0 γ) :=
      (continuousOn_id.neg).div (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
        linarith [hs.2, hγ.2]
    refine intervalIntegrable_congr_Ioc hγ.1.le
      (intervalIntegrable_right_rpow_mul hγ.1.le hp_gt hc) fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [exOtherNegD_apply, exOtherNegz_apply, sub_self, abs_zero, Real.zero_rpow hp_ne,
        Real.zero_rpow hp_pos_ne, zero_mul, mul_zero, zero_mul, div_zero]
    · have hs0 : s ≠ 0 := hs.1.ne'
      have h1s : 1 - s ≠ 0 := by linarith [hlt, hγ.2]
      have hd : 0 < γ - s := sub_pos.mpr hlt
      simp only [exOtherNegD_apply, exOtherNegz_apply]
      rw [show |s - γ| = γ - s by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub],
        Real.rpow_neg hd.le]
      change ((γ - s) ^ p)⁻¹ * (-s / (1 - s)) = -s ^ 2 / (s * (γ - s) ^ p * (1 - s))
      have hr : (γ - s) ^ p ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
      field_simp [hs0, h1s, hr]
  have hint_R : ∀ u ∈ Ico γ 1,
      IntervalIntegrable (fun s ↦ exOtherNegD s / exOtherNegz σ γ s) volume γ u := fun u hu ↦ by
    have hc : ContinuousOn (fun s : ℝ ↦ -s / (1 - s)) (Icc γ u) :=
      (continuousOn_id.neg).div (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
        linarith [hs.2, hu.2]
    refine intervalIntegrable_congr_Ioc hu.1
      (intervalIntegrable_left_rpow_mul hu.1 hp_gt hc) fun s hs ↦ ?_
    have hs0 : s ≠ 0 := (hγ.1.trans hs.1).ne'
    have h1s : 1 - s ≠ 0 := by linarith [hs.2, hu.2]
    have hd : 0 < s - γ := sub_pos.mpr hs.1
    simp only [exOtherNegD_apply, exOtherNegz_apply, abs_of_pos hd, Real.rpow_neg hd.le]
    change ((s - γ) ^ p)⁻¹ * (-s / (1 - s)) = -s ^ 2 / (s * (s - γ) ^ p * (1 - s))
    have hr : (s - γ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
    field_simp [hs0, h1s, hr]
  refine ⟨hint_L, hint_R, ?_⟩
  let m := (1 + γ) / 2
  have hm : m ∈ Ioo γ 1 := ⟨by dsimp [m]; linarith [hγ.2], by dsimp [m]; linarith [hγ.2]⟩
  refine tendsto_integral_atBot_of_le (f := fun s ↦ γ * -(1 / (1 - s)))
    (F := fun u ↦ γ * Real.log (1 - u)) hm hint_R
    (fun u hu ↦ ((continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
      rw [uIcc_of_le hu.1] at hs; dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hu.2]).neg
      |>.const_mul γ).intervalIntegrable)
    (fun s hs ↦ ?_)
    (fun u hu ↦ by
      rw [intervalIntegral.integral_const_mul, integral_neg_inv_one_sub hu.1 hu.2]; ring)
    (tendsto_atBot.mpr fun M ↦ ?_)
  · have hs_gt : γ < s := hm.1.trans_le hs.1
    have hs0 : 0 < s := hγ.1.trans hs_gt
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hd : 0 < s - γ := sub_pos.mpr hs_gt
    have hr_pos : 0 < (s - γ) ^ p := Real.rpow_pos_of_pos hd _
    have hr_le1 : (s - γ) ^ p ≤ 1 :=
      Real.rpow_le_one hd.le (by linarith [hγ.1, hs.2]) (by dsimp [p]; linarith [hσ.1])
    simp only [exOtherNegD_apply, exOtherNegz_apply, abs_of_pos hd]
    change -s ^ 2 / (s * (s - γ) ^ p * (1 - s)) ≤ γ * -(1 / (1 - s))
    rw [show -s ^ 2 / (s * (s - γ) ^ p * (1 - s)) = -(s / ((s - γ) ^ p * (1 - s))) by
      field_simp [hs0.ne', hr_pos.ne', h1s.ne'],
      show γ * -(1 / (1 - s)) = -(γ / (1 - s)) by ring, neg_le_neg_iff,
      div_le_div_iff₀ h1s (mul_pos hr_pos h1s)]
    have : γ * ((s - γ) ^ p * (1 - s)) ≤ γ * (1 * (1 - s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le1 h1s.le) hγ.1.le
    nlinarith
  · filter_upwards [tendsto_log_one_sub_atBot.eventually (eventually_lt_atBot (M / γ))] with u hu
    linarith [(lt_div_iff₀ hγ.1).mp hu]

/-- Gluing the `(γ, 1)` and `(0, γ)` inverse branches produces a strict semi-wavefront `φ` from `1`
to `0` on `(-∞, ξ₀)` (`ξ₀ > 0`) with `φ 0 = γ`, `φ'(0) = 0`, `φ(ξ₀⁻) = 0`, and `φ'(ξ₀⁻) = -∞`. -/
theorem exOtherNeg_exists_semiWavefrontFromOne {σ γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ ξ₀ > 0, ∃ φ : ℝ → ℝ,
      IsSemiWavefrontFromOne (exOtherNegf σ γ) exOtherNegD (exOtherNegg σ γ) ξ₀ 0 φ ∧
      StrictAntiOn φ (Iio ξ₀) ∧ φ 0 = γ ∧ HasDerivAt φ 0 0 ∧
      Tendsto φ (𝓝[<] ξ₀) (𝓝 0) ∧ Tendsto (deriv φ) (𝓝[<] ξ₀) atBot := by
  let p := (σ + 1) / 2
  have hp_pos : 0 < p := by dsimp [p]; linarith [hσ.1]
  obtain ⟨hint_L, hint_R, hbot_R⟩ := exOtherNeg_div_integrable hσ hγ
  obtain ⟨hz_ode_all, hz0, hzγ, hz1, _, _⟩ := exOtherNeg_z_solves_ode hσ hγ
  obtain ⟨hf_flux_raw, hf_dw⟩ :=
    isConvectionFlux_of_integral (exOtherNegh_continuous hσ.1).continuousOn
  have hf_flux : IsConvectionFlux (exOtherNegf σ γ) := by rwa [exOtherNegf_def]
  have hD_cont : Continuous exOtherNegD := by rw [exOtherNegD_def]; exact (continuous_id.pow 2).neg
  have hg_cont : Continuous (exOtherNegg σ γ) := exOtherNegg_continuous hσ.1
  have hz_cont : Continuous (exOtherNegz σ γ) := exOtherNegz_continuous hσ.1
  let ker : ℝ → ℝ := fun s ↦ exOtherNegD s / exOtherNegz σ γ s
  have hker_c_R : ContinuousOn ker (Ioo γ 1) :=
    hD_cont.continuousOn.div hz_cont.continuousOn
      fun s hs ↦ (hz_ode_all s (Or.inr hs)).1.ne'
  have hker_neg_R : ∀ u ∈ Ioo γ 1, ker u < 0 := fun u hu ↦
    div_neg_of_neg_of_pos (by simp [exOtherNegD_apply, pow_pos (hγ.1.trans hu.1) 2])
      (hz_ode_all u (Or.inr hu)).1
  have hker_c_L : ContinuousOn ker (Ioo 0 γ) :=
    hD_cont.continuousOn.div hz_cont.continuousOn
      fun s hs ↦ (hz_ode_all s (Or.inl hs)).1.ne'
  have hker_neg_L : ∀ u ∈ Ioo 0 γ, ker u < 0 := fun u hu ↦
    div_neg_of_neg_of_pos (by simp [exOtherNegD_apply, pow_pos hu.1 2])
      (hz_ode_all u (Or.inl hu)).1
  obtain ⟨φ_R, hφR_cont, hφR_anti, hφR_santi, hφR_mem, hφR_ge0, hφR_bot, hφR_pts⟩ :=
    integral_inverse_on_Ico hγ.2 hint_R hker_c_R hker_neg_R hbot_R
  have hmL : γ / 2 ∈ Ioo (0 : ℝ) γ := ⟨half_pos hγ.1, half_lt_self hγ.1⟩
  obtain ⟨ψ_L, hGL_lt, hψL_cont, hψL_anti, hψL_santi, hψL_mem, hψL_le, hψL_ge, hψL_pts⟩ :=
    integral_inverse_on_Icc hγ.1 hmL hint_L hker_c_L hker_neg_L
  let GL_γ : ℝ := ∫ s in (γ / 2)..γ, ker s
  let GL_0 : ℝ := ∫ s in (γ / 2)..(0 : ℝ), ker s
  let ξ₀ : ℝ := GL_0 - GL_γ
  have hξ₀_pos : 0 < ξ₀ := sub_pos.mpr hGL_lt
  let φ : ℝ → ℝ := fun ξ ↦ if ξ ≤ 0 then φ_R ξ else ψ_L (ξ + GL_γ)
  have hφ_cont : Continuous φ := Continuous.if_le hφR_cont
    (hψL_cont.comp (continuous_id.add continuous_const)) continuous_id continuous_const
    fun x hx ↦ by subst hx; rw [hφR_ge0 0 le_rfl, zero_add, hψL_le GL_γ le_rfl]
  have hφ_santi_ic : StrictAntiOn φ (Iic ξ₀) := by
    refine strictAntiOn_if_le hφR_santi ?_ (by rw [hφR_ge0 0 le_rfl, zero_add, hψL_le GL_γ le_rfl])
    intro x hx y hy hxy
    exact hψL_santi ⟨by linarith [hx.1], by dsimp [ξ₀] at hx; linarith [hx.2]⟩
      ⟨by linarith [hy.1], by dsimp [ξ₀] at hy; linarith [hy.2]⟩ (by linarith)
  have hφ_santi : StrictAntiOn φ (Iio ξ₀) := hφ_santi_ic.mono Iio_subset_Iic_self
  have hφ_0 : φ 0 = γ := by simp [φ, hφR_ge0 0 le_rfl]
  have hφ_ξ0 : φ ξ₀ = 0 := by
    simp only [φ, not_le.mpr hξ₀_pos, ↓reduceIte]
    exact hψL_ge (ξ₀ + GL_γ) (by dsimp [ξ₀]; linarith)
  have hφ_mem : ∀ ξ < ξ₀, φ ξ ∈ Icc (0 : ℝ) 1 := fun ξ _ ↦ by
    dsimp [φ]; split_ifs
    · exact ⟨hγ.1.le.trans (hφR_mem ξ).1, (hφR_mem ξ).2.le⟩
    · exact ⟨(hψL_mem _).1, (hψL_mem _).2.trans hγ.2.le⟩
  have hφ_R_deriv : ∀ ξ < 0, φ ξ ∈ Ioo γ 1 ∧
      HasDerivAt φ (exOtherNegz σ γ (φ ξ) / exOtherNegD (φ ξ)) ξ := fun ξ hξ ↦ by
    have hev : φ =ᶠ[𝓝 ξ] φ_R :=
      eventually_of_mem (Iio_mem_nhds hξ) fun t (ht : t < 0) ↦ by simp [φ, ht.le]
    obtain ⟨hm, _, hd⟩ := hφR_pts ξ hξ
    rw [hev.eq_of_nhds]
    exact ⟨hm, (hd.congr_of_eventuallyEq hev).congr_deriv (one_div_div _ _)⟩
  have hφ_L_deriv : ∀ ξ ∈ Ioo 0 ξ₀, φ ξ ∈ Ioo 0 γ ∧
      HasDerivAt φ (exOtherNegz σ γ (φ ξ) / exOtherNegD (φ ξ)) ξ := fun ξ hξ ↦ by
    have hev : φ =ᶠ[𝓝 ξ] fun t ↦ ψ_L (t + GL_γ) :=
      eventually_of_mem (Ioi_mem_nhds hξ.1) fun t (ht : 0 < t) ↦ by simp [φ, not_le.mpr ht]
    have hmem_GL : ξ + GL_γ ∈ Ioo GL_γ GL_0 :=
      ⟨by linarith [hξ.1], by dsimp [ξ₀] at hξ; linarith [hξ.2]⟩
    obtain ⟨hm, _, hd⟩ := hψL_pts (ξ + GL_γ) hmem_GL
    rw [hev.eq_of_nhds]
    exact ⟨hm, (((hd.comp ξ ((hasDerivAt_id' ξ).add_const GL_γ)).congr_of_eventuallyEq
      hev).congr_deriv (by rw [mul_one, one_div_div]))⟩
  have hcls_R : IsClassicalTWOn (exOtherNegf σ γ) exOtherNegD (exOtherNegg σ γ) (Iio 0) 0 φ := by
    refine isClassicalTWOn_of_flux_hasDerivAt hf_flux hD_cont.continuousOn hg_cont.continuousOn
      isOpen_Iio (fun ξ hξ ↦ ⟨hγ.1.trans (hφ_R_deriv ξ hξ).1.1, (hφ_R_deriv ξ hξ).1.2⟩)
      (fun ξ hξ ↦ (hφ_R_deriv ξ hξ).2)
      ((hz_cont.continuousOn.comp hφ_cont.continuousOn (fun _ _ ↦ mem_univ _)).div
        (hD_cont.continuousOn.comp hφ_cont.continuousOn (fun _ _ ↦ mem_univ _))
        fun ξ hξ ↦ by
          have := hγ.1.trans (hφ_R_deriv ξ hξ).1.1
          simp [exOtherNegD_apply, this.ne'])
      fun ξ hξ ↦ ?_
    obtain ⟨hm, hd⟩ := hφ_R_deriv ξ hξ
    have hev : (fun t ↦ exOtherNegD (φ t) * (exOtherNegz σ γ (φ t) / exOtherNegD (φ t))) =ᶠ[𝓝 ξ]
        fun t ↦ exOtherNegz σ γ (φ t) :=
      eventually_of_mem (Iio_mem_nhds hξ) fun t ht ↦ mul_div_cancel₀ _ (by
        have := hγ.1.trans (hφ_R_deriv t ht).1.1; simp [exOtherNegD_apply, this.ne'])
    have hz_d := (hz_ode_all (φ ξ) (Or.inr hm)).2
    have hD_ne : exOtherNegD (φ ξ) ≠ 0 := by
      have := hγ.1.trans hm.1; simp [exOtherNegD_apply, this.ne']
    have hz_ne : exOtherNegz σ γ (φ ξ) ≠ 0 := (hz_ode_all (φ ξ) (Or.inr hm)).1.ne'
    refine ((hz_d.comp ξ hd).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [exOtherNegf_def, hf_dw (φ ξ) ⟨(hγ.1.trans hm.1).le, hm.2.le⟩]
    field_simp [hD_ne, hz_ne]; ring
  have hcls_L : IsClassicalTWOn (exOtherNegf σ γ) exOtherNegD (exOtherNegg σ γ)
      (Ioo 0 ξ₀) 0 φ := by
    refine isClassicalTWOn_of_flux_hasDerivAt hf_flux hD_cont.continuousOn hg_cont.continuousOn
      isOpen_Ioo (fun ξ hξ ↦ ⟨(hφ_L_deriv ξ hξ).1.1, (hφ_L_deriv ξ hξ).1.2.trans hγ.2⟩)
      (fun ξ hξ ↦ (hφ_L_deriv ξ hξ).2)
      ((hz_cont.continuousOn.comp hφ_cont.continuousOn (fun _ _ ↦ mem_univ _)).div
        (hD_cont.continuousOn.comp hφ_cont.continuousOn (fun _ _ ↦ mem_univ _))
        fun ξ hξ ↦ by simp [exOtherNegD_apply, (hφ_L_deriv ξ hξ).1.1.ne'])
      fun ξ hξ ↦ ?_
    obtain ⟨hm, hd⟩ := hφ_L_deriv ξ hξ
    have hev : (fun t ↦ exOtherNegD (φ t) * (exOtherNegz σ γ (φ t) / exOtherNegD (φ t))) =ᶠ[𝓝 ξ]
        fun t ↦ exOtherNegz σ γ (φ t) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun t ht ↦ mul_div_cancel₀ _
        (by simp [exOtherNegD_apply, (hφ_L_deriv t ht).1.1.ne'])
    have hz_d := (hz_ode_all (φ ξ) (Or.inl hm)).2
    have hD_ne : exOtherNegD (φ ξ) ≠ 0 := by simp [exOtherNegD_apply, hm.1.ne']
    have hz_ne : exOtherNegz σ γ (φ ξ) ≠ 0 := (hz_ode_all (φ ξ) (Or.inl hm)).1.ne'
    refine ((hz_d.comp ξ hd).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [exOtherNegf_def, hf_dw (φ ξ) ⟨hm.1.le, (hm.2.trans hγ.2).le⟩]
    field_simp [hD_ne, hz_ne]; ring
  have htw_mid : IsTravelingWave (exOtherNegf σ γ) exOtherNegD (exOtherNegg σ γ)
      (Ioo 0 0) 0 φ := by
    rw [Ioo_self]
    exact (isTravelingWave_const isOpen_empty 0 (right_mem_Icc.mpr zero_le_one)
      (by simp [exOtherNegg_apply])).congr_on fun _ h ↦ False.elim h
  have htw : IsTravelingWave (exOtherNegf σ γ) exOtherNegD (exOtherNegg σ γ) (Iio ξ₀) 0 φ :=
    isTravelingWave_Iio_three_pieces (𝒱 := fun ξ ↦ exOtherNegz σ γ (φ ξ))
      hf_flux.continuousOn hD_cont.continuousOn hg_cont.continuousOn le_rfl hξ₀_pos
      hφ_cont.continuousOn hφ_mem hcls_R.1 htw_mid hcls_L.1 (hz_cont.comp hφ_cont).continuousOn
      (fun ξ hξ ↦ by
        rw [(hφ_R_deriv ξ hξ).2.deriv, mul_div_cancel₀ _
          (by have := hγ.1.trans (hφ_R_deriv ξ hξ).1.1; simp [exOtherNegD_apply, this.ne'])])
      (fun _ h ↦ False.elim (lt_irrefl 0 (h.1.trans h.2)))
      (fun ξ hξ ↦ by
        rw [(hφ_L_deriv ξ hξ).2.deriv, mul_div_cancel₀ _
          (by simp [exOtherNegD_apply, (hφ_L_deriv ξ hξ).1.1.ne'])])
  have hd_zero : HasDerivAt φ 0 0 := by
    refine hasDerivAt_of_continuous_of_deriv_punctured (φ' := fun x ↦
        exOtherNegz σ γ (φ x) / exOtherNegD (φ x)) (a := -1) (b := ξ₀)
      (by norm_num) hξ₀_pos hφ_cont.continuousOn
      (fun x hx ↦ hx.elim (fun h ↦ (hφ_R_deriv x h.2).2) (fun h ↦ (hφ_L_deriv x h).2)) ?_
    have hc_at0 : ContinuousAt (fun x ↦ exOtherNegz σ γ (φ x) / exOtherNegD (φ x)) 0 :=
      (hz_cont.comp hφ_cont).continuousAt.div (hD_cont.comp hφ_cont).continuousAt
        (by change exOtherNegD (φ 0) ≠ 0; rw [hφ_0, exOtherNegD_apply]
            exact neg_ne_zero.mpr (pow_ne_zero 2 hγ.1.ne'))
    exact (hc_at0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg nhds (by rw [hφ_0, hzγ, zero_div]))
  have hφ_bot : Tendsto φ atBot (𝓝 1) :=
    hφR_bot.congr' (eventually_lt_atBot (0 : ℝ) |>.mono fun ξ hξ ↦ by simp [φ, hξ.le])
  have hφ_lim_ξ0 : Tendsto φ (𝓝[<] ξ₀) (𝓝 0) :=
    hφ_ξ0 ▸ (hφ_cont.tendsto ξ₀).mono_left nhdsWithin_le_nhds
  have hderiv_bot : Tendsto (deriv φ) (𝓝[<] ξ₀) atBot := by
    have hpos_near : ∀ᶠ ξ in 𝓝[<] ξ₀, 0 < φ ξ :=
      eventually_of_mem (Ioo_mem_nhdsLT hξ₀_pos) fun ξ hξ ↦ (hφ_L_deriv ξ hξ).1.1
    have hφ_gt0 : Tendsto φ (𝓝[<] ξ₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim_ξ0 hpos_near
    have hinv_top : Tendsto (fun ξ ↦ (φ ξ)⁻¹) (𝓝[<] ξ₀) atTop :=
      tendsto_inv_nhdsGT_zero.comp hφ_gt0
    let c₀ := (1 / 2) * (γ / 2) ^ p
    have hc0 : 0 < c₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos (half_pos hγ.1) _)
    have hbd : ∀ᶠ ξ in 𝓝[<] ξ₀, deriv φ ξ ≤ -c₀ * (φ ξ)⁻¹ := by
      have hsmall : ∀ᶠ ξ in 𝓝[<] ξ₀, φ ξ < min (1 / 2) (γ / 2) :=
        hφ_lim_ξ0.eventually (Iio_mem_nhds (lt_min (by norm_num) (half_pos hγ.1)))
      filter_upwards [Ioo_mem_nhdsLT hξ₀_pos, hsmall] with ξ hξ hlt
      obtain ⟨hm, hd⟩ := hφ_L_deriv ξ hξ
      rw [hd.deriv, exOtherNegz_apply, exOtherNegD_apply]
      have hlt1 : φ ξ < 1 / 2 := hlt.trans_le (min_le_left _ _)
      have hlt2 : φ ξ < γ / 2 := hlt.trans_le (min_le_right _ _)
      have habs : |φ ξ - γ| = γ - φ ξ := by rw [abs_of_neg (sub_neg.mpr hm.2), neg_sub]
      rw [habs, show φ ξ * (γ - φ ξ) ^ p * (1 - φ ξ) / -(φ ξ) ^ 2 =
          -((1 - φ ξ) * (γ - φ ξ) ^ p) * (φ ξ)⁻¹ by
        have := hm.1.ne'; field_simp [this]]
      have hr_ge : (γ / 2) ^ p ≤ (γ - φ ξ) ^ p :=
        Real.rpow_le_rpow (half_pos hγ.1).le (by linarith) hp_pos.le
      have hprod_ge : c₀ ≤ (1 - φ ξ) * (γ - φ ξ) ^ p := by
        dsimp [c₀]
        exact mul_le_mul (by linarith) hr_ge (Real.rpow_nonneg (half_pos hγ.1).le _) (by linarith)
      exact mul_le_mul_of_nonneg_right (neg_le_neg hprod_ge) (inv_nonneg.mpr hm.1.le)
    refine tendsto_atBot_mono' (𝓝[<] ξ₀) hbd (tendsto_atBot.mpr fun M ↦ ?_)
    filter_upwards [hinv_top.eventually (eventually_gt_atTop ((-M) / c₀))] with ξ hξ
    linarith [(div_lt_iff₀ hc0).mp hξ]
  have hnonconst : ∃ ξ₁ ∈ Iio ξ₀, ∃ ξ₂ ∈ Iio ξ₀, φ ξ₁ ≠ φ ξ₂ :=
    ⟨-1, show (-1 : ℝ) < ξ₀ by linarith, 0, hξ₀_pos,
      (hφ_santi (show (-1 : ℝ) < ξ₀ by linarith) hξ₀_pos (by norm_num)).ne'⟩
  exact ⟨ξ₀, hξ₀_pos, φ, ⟨htw, Or.inl hφ_santi.antitoneOn, hnonconst, hφ_bot⟩,
    hφ_santi, hφ_0, hd_zero, hφ_lim_ξ0, hderiv_bot⟩

end ExampleOtherNeg

/-! ### 3. Second Half-Line Sub-Construction for Plateaus (`α = 1`, `D(φ) = (φ - 1)²`) -/

section ExampleOtherPos

/-- Positive diffusivity `D(φ) = (φ - 1)²` on `[0, 1)` with degeneracy at `α = 1`. -/
def exOtherPosD (φ : ℝ) : ℝ := (φ - 1) ^ 2

theorem exOtherPosD_def : exOtherPosD = fun φ ↦ (φ - 1) ^ 2 := by rfl

@[simp, grind =]
theorem exOtherPosD_apply (φ : ℝ) : exOtherPosD φ = (φ - 1) ^ 2 := by rfl

/-- Reaction `g(φ) = -τ φ` for the `α = 1` semi-wavefront sub-construction. -/
def exOtherPosg (τ φ : ℝ) : ℝ := -τ * φ

theorem exOtherPosg_def (τ : ℝ) : exOtherPosg τ = fun φ ↦ -τ * φ := by rfl

@[simp, grind =]
theorem exOtherPosg_apply (τ φ : ℝ) : exOtherPosg τ φ = -τ * φ := by rfl

/-- Reduced flux profile `z(φ) = λ φ (φ - 1)` for `λ > 0`. -/
def exOtherPosz (lam φ : ℝ) : ℝ := lam * φ * (φ - 1)

theorem exOtherPosz_def (lam : ℝ) : exOtherPosz lam = fun φ ↦ lam * φ * (φ - 1) := by rfl

@[simp, grind =]
theorem exOtherPosz_apply (lam φ : ℝ) : exOtherPosz lam φ = lam * φ * (φ - 1) := by rfl

/-- Convection derivative `h(φ) = λ (2φ - 1) - τ (φ - 1) / λ` with `h(1) = λ`. -/
def exOtherPosh (τ lam φ : ℝ) : ℝ := lam * (2 * φ - 1) - τ * (φ - 1) / lam

theorem exOtherPosh_def (τ lam : ℝ) :
    exOtherPosh τ lam = fun φ ↦ lam * (2 * φ - 1) - τ * (φ - 1) / lam := by rfl

@[simp, grind =]
theorem exOtherPosh_apply (τ lam φ : ℝ) :
    exOtherPosh τ lam φ = lam * (2 * φ - 1) - τ * (φ - 1) / lam := by rfl

/-- Convection flux primitive `f(φ) = ∫₀^φ exOtherPosh τ lam s ds`. -/
def exOtherPosf (τ lam φ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..φ, exOtherPosh τ lam s

theorem exOtherPosf_def (τ lam : ℝ) :
    exOtherPosf τ lam = fun φ ↦ ∫ s in (0 : ℝ)..φ, exOtherPosh τ lam s := by rfl

@[simp, grind =]
theorem exOtherPosf_apply (τ lam φ : ℝ) :
    exOtherPosf τ lam φ = ∫ s in (0 : ℝ)..φ, exOtherPosh τ lam s := by rfl

/-- On `(0, 1)`, `exOtherPosz lam` is negative and solves `z' = h - D g / z`, with `h(1) = lam`. -/
theorem exOtherPos_z_solves_ode {τ lam : ℝ} (hlam : 0 < lam) :
    exOtherPosh τ lam 1 = lam ∧
    ∀ φ ∈ Ioo (0 : ℝ) 1, exOtherPosz lam φ < 0 ∧
      HasDerivAt (exOtherPosz lam)
        (exOtherPosh τ lam φ - exOtherPosD φ * exOtherPosg τ φ / exOtherPosz lam φ) φ := by
  refine ⟨by simp only [exOtherPosh_apply]; ring, fun φ hφ ↦ ⟨?_, ?_⟩⟩
  · rw [exOtherPosz_apply]
    exact mul_neg_of_pos_of_neg (mul_pos hlam hφ.1) (sub_neg.mpr hφ.2)
  · have hd : HasDerivAt (exOtherPosz lam) (lam * (2 * φ - 1)) φ := by
      rw [exOtherPosz_def]
      exact (((hasDerivAt_id' φ).const_mul lam).mul ((hasDerivAt_id' φ).sub_const 1)).congr_deriv
        (by ring)
    refine hd.congr_deriv ?_
    simp only [exOtherPosh_apply, exOtherPosD_apply, exOtherPosg_apply, exOtherPosz_apply]
    have hφ0 : φ ≠ 0 := hφ.1.ne'
    have h1φ0 : φ - 1 ≠ 0 := (sub_neg.mpr hφ.2).ne
    have hl0 : lam ≠ 0 := hlam.ne'
    field_simp [hφ0, h1φ0, hl0]
    ring

/-- Strict semi-wavefront `ψ` from `1` to `0` on `(ξ₁, ∞)` (`ξ₁ = (1/λ) ∫_{1/2}^1 (s - 1)/s < 0`)
solving `(1/λ) ∫_{1/2}^{ψ(ξ)} (s - 1)/s ds = ξ`, with `ψ(0) = 1/2`, `ψ(ξ₁⁺) = 1`, and
`ψ'(ξ₁⁺) = -∞`. -/
theorem exOtherPos_exists_semiWavefrontToZero {τ lam : ℝ} (_hτ : 0 < τ) (hlam : 0 < lam) :
    let ξ₁ : ℝ := (1 / lam) * ∫ s in (1 / 2 : ℝ)..1, (s - 1) / s
    ξ₁ < 0 ∧ ∃ ψ : ℝ → ℝ,
      IsSemiWavefrontToZero (exOtherPosf τ lam) exOtherPosD (exOtherPosg τ) ξ₁ 0 ψ ∧
      StrictAntiOn ψ (Ioi ξ₁) ∧ ψ 0 = 1 / 2 ∧
      (∀ ξ > ξ₁, (1 / lam) * ∫ s in (1 / 2 : ℝ)..(ψ ξ), (s - 1) / s = ξ) ∧
      Tendsto ψ (𝓝[>] ξ₁) (𝓝 1) ∧ Tendsto (deriv ψ) (𝓝[>] ξ₁) atBot := by
  intro ξ₁
  let ker₁ : ℝ → ℝ := fun t ↦ -(1 / lam) * t / (1 - t)
  have hker_c : ContinuousOn ker₁ (Ico 0 1) :=
    ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ by linarith [ht.2])
  have hker_int : ∀ u ∈ Ico (0 : ℝ) 1, IntervalIntegrable ker₁ volume 0 u := fun u hu ↦
    (hker_c.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Ico_right hu.2)).intervalIntegrable
  have hker_neg : ∀ u ∈ Ioo (0 : ℝ) 1, ker₁ u < 0 := fun u hu ↦ by
    dsimp [ker₁]
    rw [neg_mul, neg_div]
    exact neg_lt_zero.mpr (div_pos (mul_pos (one_div_pos.mpr hlam) hu.1) (sub_pos.mpr hu.2))
  have hbot : Tendsto (fun u ↦ ∫ s in (0 : ℝ)..u, ker₁ s) (𝓝[<] 1) atBot := by
    refine tendsto_integral_atBot_of_le (m := 1 / 2)
      (f := fun s ↦ (1 / (2 * lam)) * -(1 / (1 - s)))
      (F := fun u ↦ (1 / (2 * lam)) * Real.log (1 - u))
      ⟨by norm_num, by norm_num⟩ hker_int
      (fun u hu ↦ ((continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
        rw [uIcc_of_le hu.1] at hs; dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hu.2]).neg
        |>.const_mul _).intervalIntegrable)
      (fun s hs ↦ ?_)
      (fun u hu ↦ by
        rw [intervalIntegral.integral_const_mul, integral_neg_inv_one_sub hu.1 hu.2]; ring)
      (tendsto_atBot.mpr fun M ↦ ?_)
    · dsimp [ker₁]
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      rw [show -(1 / lam) * s / (1 - s) = -((s / lam) / (1 - s)) by ring,
        show 1 / (2 * lam) * -(1 / (1 - s)) = -((1 / (2 * lam)) / (1 - s)) by ring,
        neg_le_neg_iff]
      refine div_le_div_of_nonneg_right ?_ h1s.le
      rw [div_le_div_iff₀ (mul_pos zero_lt_two hlam) hlam]
      nlinarith [hs.1]
    · have hc0 : 0 < 1 / (2 * lam) := by positivity
      filter_upwards [tendsto_log_one_sub_atBot.eventually
        (eventually_lt_atBot (M / (1 / (2 * lam))))] with u hu
      linarith [(lt_div_iff₀ hc0).mp hu]
  obtain ⟨θ, hθ_cont, hθ_anti, hθ_santi, hθ_mem, hθ_ge0, hθ_bot, hθ_pts⟩ :=
    integral_inverse_on_Ico zero_lt_one hker_int (hker_c.mono Ioo_subset_Ico_self) hker_neg hbot
  have hξ1_eq : ξ₁ = ∫ t in (0 : ℝ)..(1 / 2), ker₁ t := by
    dsimp [ξ₁, ker₁]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ (s - 1) / s) (1 : ℝ) (a := 0) (b := 1 / 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hG_anti : StrictAntiOn (fun u ↦ ∫ t in (0 : ℝ)..u, ker₁ t) (Ico 0 1) := by
    have hGc : ContinuousOn (fun u ↦ ∫ t in (0 : ℝ)..u, ker₁ t) (Ico 0 1) := fun u₀ hu₀ ↦ by
      have hc := intervalIntegral.continuousOn_primitive_interval'
        (hker_int ((u₀ + 1) / 2) ⟨by linarith [hu₀.1, hu₀.2], by linarith [hu₀.2]⟩)
        (a := 0) (b₁ := 0) (b₂ := (u₀ + 1) / 2)
        (by rw [uIcc_of_le (by linarith [hu₀.1, hu₀.2])]
            exact ⟨le_rfl, by linarith [hu₀.1, hu₀.2]⟩)
      rw [uIcc_of_le (by linarith [hu₀.1, hu₀.2])] at hc
      exact (hc u₀ ⟨hu₀.1, by linarith [hu₀.2]⟩).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (inter_mem_nhdsWithin (Ico 0 1)
          (Iio_mem_nhds (by linarith [hu₀.2]))) fun x hx ↦ ⟨hx.1.1, hx.2.le⟩))
    exact strictAntiOn_of_deriv_neg (convex_Ico 0 1) hGc fun u hu ↦ by
      rw [interior_Ico] at hu
      have hd := intervalIntegral.integral_hasDerivAt_right (hker_int u (Ioo_subset_Ico_self hu))
        ((hker_c.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
        ((hker_c.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hu))
      rw [hd.deriv]; exact hker_neg u hu
  have hξ1_neg : ξ₁ < 0 := by
    rw [hξ1_eq]
    have hlt := hG_anti (a := (0 : ℝ)) ⟨le_rfl, zero_lt_one⟩
      (b := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ (by norm_num)
    simpa only [intervalIntegral.integral_same] using hlt
  let ψ : ℝ → ℝ := fun ξ ↦ 1 - θ (ξ₁ - ξ)
  have hψ_cont : Continuous ψ :=
    continuous_const.sub (hθ_cont.comp (continuous_const.sub continuous_id))
  have hψ_santi : StrictAntiOn ψ (Ioi ξ₁) := fun x hx y hy hxy ↦ by
    dsimp [ψ]
    have := hθ_santi (show ξ₁ - y ≤ 0 by linarith [hy.out]) (show ξ₁ - x ≤ 0 by linarith [hx.out])
      (by linarith)
    linarith
  have hψ_0 : ψ 0 = 1 / 2 := by
    dsimp [ψ]; rw [sub_zero]
    obtain ⟨hm, hGeq, _⟩ := hθ_pts ξ₁ hξ1_neg
    have hinj := hG_anti.injOn (Ioo_subset_Ico_self hm) ⟨by norm_num, by norm_num⟩
      (hGeq.trans hξ1_eq)
    linarith
  have hψ_ξ1 : ψ ξ₁ = 1 := by dsimp [ψ]; rw [sub_self, hθ_ge0 0 le_rfl, sub_zero]
  have hψ_pts : ∀ ξ > ξ₁, ψ ξ ∈ Ioo (0 : ℝ) 1 ∧
      HasDerivAt ψ (exOtherPosz lam (ψ ξ) / exOtherPosD (ψ ξ)) ξ ∧
      (1 / lam) * ∫ s in (1 / 2 : ℝ)..(ψ ξ), (s - 1) / s = ξ := fun ξ hξ ↦ by
    obtain ⟨hm, hGeq, hd⟩ := hθ_pts (ξ₁ - ξ) (by linarith)
    have hψ_oo : ψ ξ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [ψ]; linarith [hm.2], by dsimp [ψ]; linarith [hm.1]⟩
    have hd_ψ : HasDerivAt ψ (exOtherPosz lam (ψ ξ) / exOtherPosD (ψ ξ)) ξ := by
      refine (((hd.comp ξ ((hasDerivAt_id' ξ).const_sub ξ₁)).const_sub 1).congr_deriv ?_)
      dsimp only [ker₁, exOtherPosz, exOtherPosD]
      have h1 : θ (ξ₁ - ξ) ≠ 0 := hm.1.ne'
      have h2 : 1 - θ (ξ₁ - ξ) ≠ 0 := (sub_pos.mpr hm.2).ne'
      have h3 : ψ ξ - 1 = -θ (ξ₁ - ξ) := by dsimp [ψ]; ring
      have h4 : ψ ξ = 1 - θ (ξ₁ - ξ) := rfl
      rw [h3, h4]
      field_simp [h1, h2, hlam.ne']
    have hint_eq : (1 / lam) * ∫ s in (1 / 2 : ℝ)..(ψ ξ), (s - 1) / s = ξ := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ ↦ (s - 1) / s) (1 : ℝ) (a := θ (ξ₁ - ξ)) (b := 1 / 2)
      have h1sub : 1 - θ (ξ₁ - ξ) = ψ ξ := rfl
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h1sub] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      have hcongr : ∫ t in θ (ξ₁ - ξ)..(1 / 2), (1 / lam) * ((1 - t - 1) / (1 - t)) =
          ∫ t in θ (ξ₁ - ξ)..(1 / 2), ker₁ t :=
        intervalIntegral.integral_congr fun t _ ↦ by dsimp [ker₁]; ring
      rw [hcongr]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hker_int (θ (ξ₁ - ξ)) (Ioo_subset_Ico_self hm))
        ((hker_int _ (Ioo_subset_Ico_self hm)).symm.trans
          (hker_int (1 / 2) ⟨by norm_num, by norm_num⟩))
      linarith [hGeq, hξ1_eq]
    exact ⟨hψ_oo, hd_ψ, hint_eq⟩
  have hh_cont : Continuous (exOtherPosh τ lam) := by
    rw [exOtherPosh_def]
    exact (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).sub
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const lam)
  obtain ⟨hf_flux_raw, hf_dw⟩ := isConvectionFlux_of_integral hh_cont.continuousOn
  have hf_flux : IsConvectionFlux (exOtherPosf τ lam) := by rwa [exOtherPosf_def]
  have hD_cont : Continuous exOtherPosD := by
    rw [exOtherPosD_def]; exact (continuous_id.sub continuous_const).pow 2
  have hg_cont : Continuous (exOtherPosg τ) := by
    rw [exOtherPosg_def]; exact continuous_const.mul continuous_id
  have hz_cont : Continuous (exOtherPosz lam) := by
    rw [exOtherPosz_def]
    exact (continuous_const.mul continuous_id).mul (continuous_id.sub continuous_const)
  have hcls : IsClassicalTWOn (exOtherPosf τ lam) exOtherPosD (exOtherPosg τ) (Ioi ξ₁) 0 ψ :=
    isClassicalTWOn_of_z_branch hf_flux hD_cont.continuousOn hg_cont.continuousOn
      hz_cont.continuousOn isOpen_Ioi (fun ξ hξ ↦ (hψ_pts ξ hξ).1)
      (fun ξ hξ ↦ by simp [exOtherPosD_apply, (sub_neg.mpr (hψ_pts ξ hξ).1.2).ne])
      (fun ξ hξ ↦ ((exOtherPos_z_solves_ode (τ := τ) hlam).2 (ψ ξ) (hψ_pts ξ hξ).1).1.ne)
      (fun ξ hξ ↦ (hψ_pts ξ hξ).2.1)
      (fun u hu _ ↦ by
        rw [exOtherPosf_def, hf_dw u (Ioo_subset_Icc_self hu), sub_zero]
        exact ((exOtherPos_z_solves_ode (τ := τ) hlam).2 u hu).2)
  have hψ_top : Tendsto ψ atTop (𝓝 0) := by
    have hsub_bot : Tendsto (fun ξ : ℝ ↦ ξ₁ - ξ) atTop atBot :=
      tendsto_atBot.mpr fun M ↦ (eventually_gt_atTop (ξ₁ - M)).mono fun ξ hξ ↦ by linarith
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hθ_bot.comp hsub_bot)
    rwa [sub_self] at hlim
  have hψ_lim1 : Tendsto ψ (𝓝[>] ξ₁) (𝓝 1) :=
    hψ_ξ1 ▸ (hψ_cont.tendsto ξ₁).mono_left nhdsWithin_le_nhds
  have hderiv_bot : Tendsto (deriv ψ) (𝓝[>] ξ₁) atBot := by
    have hsub_gt0 : Tendsto (fun ξ ↦ 1 - ψ ξ) (𝓝[>] ξ₁) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hψ_lim1).trans_eq
          (congrArg nhds (sub_self (1 : ℝ))))
        (eventually_of_mem self_mem_nhdsWithin fun ξ (hξ : ξ₁ < ξ) ↦
          sub_pos.mpr (hψ_pts ξ hξ).1.2)
    have hinv_top : Tendsto (fun ξ ↦ (1 - ψ ξ)⁻¹) (𝓝[>] ξ₁) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub_gt0
    have hbd : ∀ᶠ ξ in 𝓝[>] ξ₁, deriv ψ ξ ≤ -(lam / 2) * (1 - ψ ξ)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin,
          hψ_lim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
        with ξ (hξ : ξ₁ < ξ) (hgt : 1 / 2 < ψ ξ)
      obtain ⟨hm, hd, _⟩ := hψ_pts ξ hξ
      rw [hd.deriv, exOtherPosz_apply, exOtherPosD_apply,
        show lam * ψ ξ * (ψ ξ - 1) / (ψ ξ - 1) ^ 2 = -(lam * ψ ξ) * (1 - ψ ξ)⁻¹ by
          have : ψ ξ - 1 ≠ 0 := (sub_neg.mpr hm.2).ne
          have : 1 - ψ ξ ≠ 0 := (sub_pos.mpr hm.2).ne'
          field_simp; ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr (sub_pos.mpr hm.2).le)
    refine tendsto_atBot_mono' (𝓝[>] ξ₁) hbd (tendsto_atBot.mpr fun M ↦ ?_)
    have hc0 : 0 < lam / 2 := half_pos hlam
    filter_upwards [hinv_top.eventually (eventually_gt_atTop ((-M) / (lam / 2)))] with ξ hξ
    linarith [(div_lt_iff₀ hc0).mp hξ]
  have hnonconst : ∃ a ∈ Ioi ξ₁, ∃ b ∈ Ioi ξ₁, ψ a ≠ ψ b :=
    ⟨0, show ξ₁ < 0 from hξ1_neg, 1, show ξ₁ < 1 by linarith,
      (hψ_santi (show ξ₁ < 0 from hξ1_neg) (show ξ₁ < 1 by linarith) zero_lt_one).ne'⟩
  exact ⟨hξ1_neg, ψ, ⟨hcls.1, Or.inl hψ_santi.antitoneOn, hnonconst, hψ_top⟩,
    hψ_santi, hψ_0, fun ξ hξ ↦ (hψ_pts ξ hξ).2.2, hψ_lim1, hderiv_bot⟩

end ExampleOtherPos

end Papers.arxiv_2107_10530

end
