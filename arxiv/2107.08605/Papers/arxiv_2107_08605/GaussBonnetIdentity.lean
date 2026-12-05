module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "The Singular Evolutoids
   Set and the Extended Evolutoids Front", arXiv:2107.08605, https://arxiv.org/abs/2107.08605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08605.Defs
public import Papers.arxiv_2107_08605.ExtendedFront
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauss–Bonnet Identity and Integral Equation for Extended Evolutoids Fronts

This module formalizes Theorem 4.6 (``, ``) and the
repaired Corollary 4.7 (``) of Michał Zwierzyński, *The Singular Evolutoids
Set and the Extended Evolutoids Front* (`arXiv:2107.08605`), proved under standard Lean axioms.

## Main declarations

- **Boundary geodesic curvature and null singular angles**:
  `frontGeodesicCurvature_mul_speed_sliceCurve_zero`,
  `frontGeodesicCurvature_mul_speed_sliceCurve_pi`,
  `integral_frontGeodesicCurvature_boundary_zero`,
  `integral_frontGeodesicCurvature_boundary_pi`, `nullSingularAngle_formula`,
  `tendsto_unitVelocity_eefSingCurve`, `tendsto_unitVelocity_sliceCurve_right`,
  `tendsto_unitVelocity_sliceCurve_left`, `arccos_inner_initialVectors_boundary_singular`.
- **Exact inner and outer FTC engine**: `integral_gaussCurvature_slice_alpha`,
  `singularPotential`, `hasDerivAt_singularPotential`, `singularPotential_periodic`,
  `singularPotential_periodic_half`, `integral_sliceAlpha_eq_integral_singularDensity`.
- **Genericity measure-zero locus**: `countable_radius_zero_or_peak_locus`,
  `ae_radius_ne_zero_and_A2_of_simple_zeros`.
- **Main theorems**: `integral_eef_hedgehog_equation_iterated`,
  `integral_eef_hedgehog_equation` (repaired Corollary 4.7), and
  `integral_gaussCurvature_eefMap_eq_neg_two_integral_singularCurvature` (Theorem 4.6).

## Source correspondence & errata

Corresponds to `Z_SES_and_EEF_2021.tex` Section 4, Theorem 4.6 (``,
``) and Corollary 4.7 (``). Because Lemma 4.4 in
`arXiv:2107.08605` has the opposite overall sign, substituting the repaired singular curvature
density into Theorem 4.6 yields `+2` rather than `-2` on the right-hand side of Corollary 4.7;
see `README.md#formalization-notes`.
-/

public section

open Filter Topology MeasureTheory Set
open scoped ContDiff Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2107_08605

/-! ### Private Algebraic, Measure-Theoretic, and Calculus Helpers -/

private lemma ext_fin2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma ext_fin3 {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma hasDerivAt_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : F} {t : ℝ} (h : HasDerivAt f a t) (hab : a = b) : HasDerivAt f b t :=
  hab ▸ h

private lemma contDiff_deriv_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := ContDiff.iterate_deriv 1 hf

private lemma isKHedgehog_one_le {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) : 1 ≤ m :=
  ((isKHedgehog_def m p).mp hp).1

private lemma isKHedgehog_contDiff {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    ContDiff ℝ ∞ p := ((isKHedgehog_def m p).mp hp).2.1

private lemma isKHedgehog_antiperiodic {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    ∀ θ : ℝ, p (θ + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * p θ :=
  ((isKHedgehog_def m p).mp hp).2.2

private lemma hedgehogPeriod_pos {m : ℕ} (hm : 1 ≤ m) : 0 < hedgehogPeriod m := by
  rw [hedgehogPeriod_def]
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  split_ifs <;> positivity

private lemma sign_mul_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma abs_div_self_eq_sign {x : ℝ} (hx : x ≠ 0) : |x| / x = Real.sign x := by
  rcases lt_or_gt_of_ne hx with h | h <;>
    [rw [abs_of_neg h, Real.sign_of_neg h]; rw [abs_of_pos h, Real.sign_of_pos h]] <;>
    field_simp [hx]

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · simp
  · rw [Real.sign_of_pos h]; norm_num

private lemma measurable_real_sign : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    ext r
    split_ifs with h1 h2
    · exact Real.sign_of_neg h1
    · exact Real.sign_of_pos h2
    · have hr : r = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      simp [hr]
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private lemma rpow_three_halves_eq_mul_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
  have h32 : (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) := by norm_num
  rw [h32, Real.rpow_add ha, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have hfun : (fun t ↦ f (t + T)) = f := funext hper
  have h1 : deriv (fun t ↦ f (t + T)) x = deriv f (x + T) := deriv_comp_add_const f T x
  rw [← h1, hfun]

private lemma antiperiodic_deriv {f : ℝ → ℝ} {c T : ℝ}
    (hf : ∀ θ : ℝ, f (θ + T) = c * f θ) : ∀ θ : ℝ, deriv f (θ + T) = c * deriv f θ := by
  intro θ
  have hfun : (fun t ↦ f (t + T)) = fun t ↦ c * f t := funext hf
  have h1 : deriv (fun t ↦ f (t + T)) θ = deriv f (θ + T) := deriv_comp_add_const f T θ
  rw [← h1, hfun, deriv_const_mul_field]

private lemma hedgehogRadius_antiperiodic {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    ∀ θ : ℝ, hedgehogRadius p (θ + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * hedgehogRadius p θ := by
  intro θ
  have hanti := isKHedgehog_antiperiodic hp
  have h1 := antiperiodic_deriv hanti
  have h2 := antiperiodic_deriv h1
  rw [hedgehogRadius_def, hedgehogRadius_def, hanti θ, h2 θ]; ring

private lemma hedgehogRadius_periodic {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    Function.Periodic (hedgehogRadius p) (hedgehogPeriod m) := by
  intro θ
  have h1 := periodic_deriv_of_periodic hp.periodic
  have h2 := periodic_deriv_of_periodic h1
  rw [hedgehogRadius_def, hedgehogRadius_def, hp.periodic θ, h2 θ]

private lemma toLp_fin2_eq_basis (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.basisFun (Fin 2) ℝ 0 + b • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  ext_fin2 (by simp [EuclideanSpace.basisFun_apply]) (by simp [EuclideanSpace.basisFun_apply])

private lemma hasDerivAt_toLp_fin2_local {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) t := by
  simp_rw [toLp_fin2_eq_basis]; exact (hf.smul_const _).add (hg.smul_const _)

private lemma toLp_fin3_eq_basis (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) =
      a • EuclideanSpace.basisFun (Fin 3) ℝ 0 + b • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        c • EuclideanSpace.basisFun (Fin 3) ℝ 2 :=
  ext_fin3 (by simp [EuclideanSpace.basisFun_apply])
    (by simp [EuclideanSpace.basisFun_apply]) (by simp [EuclideanSpace.basisFun_apply])

/-! ### Section 1: Boundary Geodesic Curvature and Null Singular Point Angles -/

/-- Along the boundary slice $\alpha = 0$, the geodesic curvature 1-form
$\hat\kappa_{g,0}\,\mathrm{d}\tau$ vanishes identically. -/
theorem frontGeodesicCurvature_mul_speed_sliceCurve_zero {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (θ : ℝ) :
    frontGeodesicCurvature (eefMap p) (eefNormal p) (sliceCurve 0) θ *
      ‖deriv (eefMap p ∘ sliceCurve 0) θ‖ = 0 := by
  by_cases hρ : hedgehogRadius p θ = 0
  · rw [norm_deriv_eefMap_sliceCurve hp 0 θ, hρ]; simp
  · rw [frontGeodesicCurvature_mul_speed_sliceCurve hp (by simpa using hρ)]; simp

/-- Along the boundary slice $\alpha = \pi$, the geodesic curvature 1-form
$\hat\kappa_{g,\pi}\,\mathrm{d}\tau$ vanishes identically. -/
theorem frontGeodesicCurvature_mul_speed_sliceCurve_pi {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (θ : ℝ) :
    frontGeodesicCurvature (eefMap p) (eefNormal p) (sliceCurve Real.pi) θ *
      ‖deriv (eefMap p ∘ sliceCurve Real.pi) θ‖ = 0 := by
  by_cases hρ : hedgehogRadius p θ = 0
  · rw [norm_deriv_eefMap_sliceCurve hp Real.pi θ, hρ]; simp
  · rw [frontGeodesicCurvature_mul_speed_sliceCurve hp (by simpa using hρ)]; simp

/-- The total geodesic curvature of the boundary component $\{0\} \times S^1$ over any subset
`S` (in particular $\partial M \cap M^+$ and $\partial M \cap M^-$) vanishes. -/
theorem integral_frontGeodesicCurvature_boundary_zero {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (S : Set ℝ) :
    ∫ θ in S,
      frontGeodesicCurvature (eefMap p) (eefNormal p) (sliceCurve 0) θ *
        ‖deriv (eefMap p ∘ sliceCurve 0) θ‖ = 0 := by
  simp [frontGeodesicCurvature_mul_speed_sliceCurve_zero hp]

/-- The total geodesic curvature of the boundary component $\{\pi\} \times S^1$ over any subset
`S` (in particular $\partial M \cap M^+$ and $\partial M \cap M^-$) vanishes. -/
theorem integral_frontGeodesicCurvature_boundary_pi {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (S : Set ℝ) :
    ∫ θ in S,
      frontGeodesicCurvature (eefMap p) (eefNormal p) (sliceCurve Real.pi) θ *
        ‖deriv (eefMap p ∘ sliceCurve Real.pi) θ‖ = 0 := by
  simp [frontGeodesicCurvature_mul_speed_sliceCurve_pi hp]

/-- At any boundary singular point where $\rho(\theta_0) = 0$, the explicit singular-angle formula
in the proof of Theorem 4.6 evaluates to $\pi / 2$ (hence $2\alpha_+(p) - \pi = 0$). -/
theorem nullSingularAngle_formula {p : ℝ → ℝ} {θ₀ : ℝ} (hρ0 : hedgehogRadius p θ₀ = 0) (s : ℝ) :
    Real.arccos
      (s * (hedgehogRadius p θ₀ * (hedgehogRadius p θ₀ ^ 2 - deriv (hedgehogRadius p) θ₀ ^ 2) /
        (Real.sqrt (1 + hedgehogRadius p θ₀ ^ 2) *
          (hedgehogRadius p θ₀ ^ 2 + deriv (hedgehogRadius p) θ₀ ^ 2)))) =
      Real.pi / 2 := by
  simp [hρ0, Real.arccos_zero]

private lemma tendsto_inv_sub_mul_of_hasDerivAt {f : ℝ → ℝ} {f' x₀ : ℝ}
    (hd : HasDerivAt f f' x₀) :
    Tendsto (fun x ↦ (x - x₀)⁻¹ * (f x - f x₀)) (𝓝[≠] x₀) (𝓝 f') :=
  hd.tendsto_slope.congr fun x ↦ by rw [slope_def_field, div_eq_inv_mul]

private lemma eventually_ne_zero_nhdsWithin_ne_of_hasDerivAt {f : ℝ → ℝ} {f' x₀ : ℝ}
    (hf0 : f x₀ = 0) (hd : HasDerivAt f f' x₀) (hf' : f' ≠ 0) :
    ∀ᶠ x in 𝓝[≠] x₀, f x ≠ 0 := by
  have hsl := tendsto_inv_sub_mul_of_hasDerivAt hd
  filter_upwards [hsl.eventually_ne hf', self_mem_nhdsWithin] with x hx _ hf_eq
  apply hx
  rw [hf_eq, hf0, sub_self, mul_zero]

private lemma eventually_sign_nhdsWithin_right {f : ℝ → ℝ} {f' x₀ : ℝ}
    (hf0 : f x₀ = 0) (hd : HasDerivAt f f' x₀) (hf' : f' ≠ 0) :
    ∀ᶠ x in 𝓝[>] x₀, Real.sign (f x) = Real.sign f' := by
  have hsl : Tendsto (fun x ↦ (x - x₀)⁻¹ * (f x - f x₀)) (𝓝[>] x₀) (𝓝 f') :=
    (tendsto_inv_sub_mul_of_hasDerivAt hd).mono_left (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx)
  rcases lt_or_gt_of_ne hf' with hlt | hgt
  · filter_upwards [hsl.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with x hx hgt_x
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt_x
    have hfx : f x < 0 := by
      have : (x - x₀)⁻¹ * f x < 0 := by simpa [hf0] using hx
      have hmul := mul_neg_of_pos_of_neg hpos this
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    rw [Real.sign_of_neg hfx, Real.sign_of_neg hlt]
  · filter_upwards [hsl.eventually (lt_mem_nhds hgt), self_mem_nhdsWithin] with x hx hgt_x
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt_x
    have hfx : 0 < f x := by
      have : 0 < (x - x₀)⁻¹ * f x := by simpa [hf0] using hx
      have hmul := mul_pos hpos this
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    rw [Real.sign_of_pos hfx, Real.sign_of_pos hgt]

private lemma eventually_sign_nhdsWithin_left {f : ℝ → ℝ} {f' x₀ : ℝ}
    (hf0 : f x₀ = 0) (hd : HasDerivAt f f' x₀) (hf' : f' ≠ 0) :
    ∀ᶠ x in 𝓝[<] x₀, Real.sign (f x) = -Real.sign f' := by
  have hsl : Tendsto (fun x ↦ (x - x₀)⁻¹ * (f x - f x₀)) (𝓝[<] x₀) (𝓝 f') :=
    (tendsto_inv_sub_mul_of_hasDerivAt hd).mono_left (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_lt hx)
  rcases lt_or_gt_of_ne hf' with hlt | hgt
  · filter_upwards [hsl.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with x hx hlt_x
    have hneg : x - x₀ < 0 := sub_neg.mpr hlt_x
    have hfx : 0 < f x := by
      have : (x - x₀)⁻¹ * f x < 0 := by simpa [hf0] using hx
      have hmul := mul_pos_of_neg_of_neg hneg this
      rwa [← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul] at hmul
    rw [Real.sign_of_pos hfx, Real.sign_of_neg hlt]; norm_num
  · filter_upwards [hsl.eventually (lt_mem_nhds hgt), self_mem_nhdsWithin] with x hx hlt_x
    have hneg : x - x₀ < 0 := sub_neg.mpr hlt_x
    have hfx : f x < 0 := by
      have : 0 < (x - x₀)⁻¹ * f x := by simpa [hf0] using hx
      have hmul := mul_neg_of_neg_of_pos hneg this
      rwa [← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul] at hmul
    rw [Real.sign_of_neg hfx, Real.sign_of_pos hgt]

private lemma deriv_eefMap_sliceCurve_eq {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (α θ : ℝ) :
    deriv (eefMap p ∘ sliceCurve α) θ = WaveFront.partialV (eefMap p) (sliceCurve α θ) := by
  have hdiff := (contDiff_eefMap hp).differentiable (by simp) (sliceCurve α θ)
  have hlin : HasDerivAt (sliceCurve α) (EuclideanSpace.single 1 1) θ := by
    rw [show sliceCurve α = fun t ↦ WithLp.toLp 2 ![α, t] from funext fun t ↦ sliceCurve_def α t]
    exact hasDerivAt_eq (hasDerivAt_toLp_fin2_local (hasDerivAt_const θ α) (hasDerivAt_id' θ))
      (ext_fin2 (by simp) (by simp))
  rw [WaveFront.partialV_def]
  exact (hdiff.hasFDerivAt.comp_hasDerivAt θ hlin).deriv

private lemma deriv_eefMap_eefSingCurve_eq {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hρ : hedgehogRadius p θ ≠ 0) :
    deriv (eefMap p ∘ eefSingCurve p) θ =
      deriv (eefSingAlpha p) θ • WaveFront.partialU (eefMap p) (eefSingCurve p θ) := by
  have hdiff := (contDiff_eefMap hp).differentiable (by simp) (eefSingCurve p θ)
  have hα : HasDerivAt (eefSingAlpha p) (deriv (eefSingAlpha p) θ) θ :=
    hasDerivAt_eq (hasDerivAt_eefSingAlpha hp hρ) (deriv_eefSingAlpha hp hρ).symm
  have hγ : HasDerivAt (eefSingCurve p) (WithLp.toLp 2 ![deriv (eefSingAlpha p) θ, 1]) θ := by
    rw [show eefSingCurve p = fun t ↦ WithLp.toLp 2 ![eefSingAlpha p t, t]
      from funext fun t ↦ eefSingCurve_def p t]
    exact hasDerivAt_toLp_fin2_local hα (hasDerivAt_id' θ)
  have hV0 : WaveFront.partialV (eefMap p) (eefSingCurve p θ) = 0 := by
    have hsing := eefSingCurve_isSingular hp hρ
    rw [WaveFront.partialV_def]
    exact (fderiv_eefMap_eq_zero_iff_of_singular hp hsing _).mpr (by simp)
  rw [(hdiff.hasFDerivAt.comp_hasDerivAt θ hγ).deriv, WaveFront.fderiv_eq_partialU_add_partialV,
    hV0, smul_zero, add_zero]
  rfl

/-- Along the singular curve approaching a simple zero $\theta_0$ of $\rho$, the normalized
velocity vector converges to $-E_0 = (-1, 0, 0)$. -/
theorem tendsto_unitVelocity_eefSingCurve {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ₀ : ℝ}
    (hρ0 : hedgehogRadius p θ₀ = 0) (hρ' : deriv (hedgehogRadius p) θ₀ ≠ 0) :
    Tendsto
      (fun θ ↦ ‖deriv (eefMap p ∘ eefSingCurve p) θ‖⁻¹ • deriv (eefMap p ∘ eefSingCurve p) θ)
      (𝓝[≠] θ₀) (𝓝 (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3))) := by
  have hρ_c := contDiff_hedgehogRadius hp
  have hρ'_c := contDiff_deriv_of_infty hρ_c
  have hρ''_c := contDiff_deriv_of_infty hρ'_c
  have hρ_ne : ∀ᶠ θ in 𝓝[≠] θ₀, hedgehogRadius p θ ≠ 0 :=
    eventually_ne_zero_nhdsWithin_ne_of_hasDerivAt hρ0
      (hρ_c.differentiable (by simp) θ₀).hasDerivAt hρ'
  have hnum_tend : Tendsto (fun θ ↦ hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
      deriv (hedgehogRadius p) θ ^ 2) (𝓝[≠] θ₀) (𝓝 (-(deriv (hedgehogRadius p) θ₀ ^ 2))) := by
    have hc : Continuous (fun θ ↦ hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
        deriv (hedgehogRadius p) θ ^ 2) :=
      (hρ_c.continuous.mul hρ''_c.continuous).sub (hρ'_c.continuous.pow 2)
    have ht : Tendsto (fun θ ↦ hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
        deriv (hedgehogRadius p) θ ^ 2) (𝓝[≠] θ₀)
        (𝓝 (hedgehogRadius p θ₀ * deriv (deriv (hedgehogRadius p)) θ₀ -
          deriv (hedgehogRadius p) θ₀ ^ 2)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [hρ0] using ht
  have hden_tend : Tendsto (fun θ ↦ hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2)
      (𝓝[≠] θ₀) (𝓝 (deriv (hedgehogRadius p) θ₀ ^ 2)) := by
    have hc : Continuous (fun θ ↦ hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) :=
      (hρ_c.continuous.pow 2).add (hρ'_c.continuous.pow 2)
    have ht : Tendsto (fun θ ↦ hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2)
        (𝓝[≠] θ₀) (𝓝 (hedgehogRadius p θ₀ ^ 2 + deriv (hedgehogRadius p) θ₀ ^ 2)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [hρ0] using ht
  have hα'_neg : ∀ᶠ θ in 𝓝[≠] θ₀, deriv (eefSingAlpha p) θ < 0 := by
    have hsq : 0 < deriv (hedgehogRadius p) θ₀ ^ 2 := sq_pos_of_ne_zero hρ'
    filter_upwards [hρ_ne, hnum_tend.eventually (gt_mem_nhds (neg_lt_zero.mpr hsq)),
      hden_tend.eventually (lt_mem_nhds hsq)] with θ hρ hnum hden
    rw [deriv_eefSingAlpha hp hρ]
    exact div_neg_of_neg_of_pos hnum hden
  have heq : (fun θ ↦ ‖deriv (eefMap p ∘ eefSingCurve p) θ‖⁻¹ •
      deriv (eefMap p ∘ eefSingCurve p) θ) =ᶠ[𝓝[≠] θ₀]
      fun θ ↦ (-(Real.sqrt (1 + hedgehogRadius p θ ^ 2))⁻¹) •
        WaveFront.partialU (eefMap p) (eefSingCurve p θ) := by
    filter_upwards [hρ_ne, hα'_neg] with θ hρ hneg
    rw [norm_deriv_eefMap_eefSingCurve hp hρ, deriv_eefMap_eefSingCurve_eq hp hρ, smul_smul]
    congr 1
    rw [deriv_eefSingAlpha hp hρ]
    set X := hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
      deriv (hedgehogRadius p) θ ^ 2
    set D := hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2
    have hD_pos : 0 < D := by have : 0 < hedgehogRadius p θ ^ 2 := sq_pos_of_ne_zero hρ; positivity
    have hX_neg : X < 0 := by
      have : X / D < 0 := by simpa [X, D, deriv_eefSingAlpha hp hρ] using hneg
      have hmul := mul_neg_of_neg_of_pos this hD_pos
      rwa [div_mul_cancel₀ _ hD_pos.ne'] at hmul
    have habs : |deriv (hedgehogRadius p) θ ^ 2 -
        hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ| = -X := by
      have hpos : 0 < -X := neg_pos.mpr hX_neg
      have : deriv (hedgehogRadius p) θ ^ 2 -
          hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ = -X := by dsimp [X]; ring
      rw [this, abs_of_pos hpos]
    rw [habs]
    have hs_pos : 0 < Real.sqrt (1 + hedgehogRadius p θ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hX_neg.ne, hD_pos.ne', hs_pos.ne']
  refine Tendsto.congr' heq.symm ?_
  have htarget : (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) =
      (-1 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (0 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        (0 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := toLp_fin3_eq_basis (-1) 0 0
  have hrewrite : (fun θ ↦ (-(Real.sqrt (1 + hedgehogRadius p θ ^ 2))⁻¹) •
      WaveFront.partialU (eefMap p) (eefSingCurve p θ)) =
      fun θ ↦ (-(Real.sqrt (1 + hedgehogRadius p θ ^ 2))⁻¹) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (-(Real.sqrt (1 + hedgehogRadius p θ ^ 2))⁻¹ * (hedgehogRadius p θ *
          (Real.cos (eefSingAlpha p θ) * hedgehogTangent (θ + eefSingAlpha p θ) 0 +
            Real.sin (eefSingAlpha p θ) * hedgehogNormal (θ + eefSingAlpha p θ) 0))) •
          EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        (-(Real.sqrt (1 + hedgehogRadius p θ ^ 2))⁻¹ * (hedgehogRadius p θ *
          (Real.cos (eefSingAlpha p θ) * hedgehogTangent (θ + eefSingAlpha p θ) 1 +
            Real.sin (eefSingAlpha p θ) * hedgehogNormal (θ + eefSingAlpha p θ) 1))) •
          EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    ext θ i
    rw [partialU_eefMap hp, eefSingCurve_def]
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hrewrite, htarget]
  have hs_tend : Tendsto (fun θ ↦ -(Real.sqrt (1 + hedgehogRadius p θ ^ 2))⁻¹)
      (𝓝[≠] θ₀) (𝓝 (-1 : ℝ)) := by
    have hc : Continuous (fun θ ↦ -(Real.sqrt (1 + hedgehogRadius p θ ^ 2))⁻¹) :=
      ((Real.continuous_sqrt.comp (continuous_const.add (hρ_c.continuous.pow 2))).inv₀
        (fun θ ↦ (Real.sqrt_pos.mpr
          (by positivity : (0 : ℝ) < 1 + hedgehogRadius p θ ^ 2)).ne')).neg
    have ht : Tendsto (fun θ ↦ -(Real.sqrt (1 + hedgehogRadius p θ ^ 2))⁻¹)
        (𝓝[≠] θ₀) (𝓝 (-(Real.sqrt (1 + hedgehogRadius p θ₀ ^ 2))⁻¹)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [hρ0] using ht
  have hρ_tend : Tendsto (hedgehogRadius p) (𝓝[≠] θ₀) (𝓝 0) := by
    have ht : Tendsto (hedgehogRadius p) (𝓝[≠] θ₀) (𝓝 (hedgehogRadius p θ₀)) :=
      hρ_c.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [hρ0] using ht
  have hbd0 : Tendsto (fun θ ↦ hedgehogRadius p θ *
      (Real.cos (eefSingAlpha p θ) * hedgehogTangent (θ + eefSingAlpha p θ) 0 +
        Real.sin (eefSingAlpha p θ) * hedgehogNormal (θ + eefSingAlpha p θ) 0))
      (𝓝[≠] θ₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun θ ↦ ?_) (by simpa using hρ_tend.norm.const_mul (2 : ℝ))
    rw [Real.norm_eq_abs, abs_mul]
    have hle : |Real.cos (eefSingAlpha p θ) * hedgehogTangent (θ + eefSingAlpha p θ) 0 +
        Real.sin (eefSingAlpha p θ) * hedgehogNormal (θ + eefSingAlpha p θ) 0| ≤ 2 := by
      simp only [hedgehogTangent_zero_coord, hedgehogNormal_zero_coord]
      calc |Real.cos (eefSingAlpha p θ) * -Real.sin (θ + eefSingAlpha p θ) +
              Real.sin (eefSingAlpha p θ) * -Real.cos (θ + eefSingAlpha p θ)|
          ≤ |Real.cos (eefSingAlpha p θ) * -Real.sin (θ + eefSingAlpha p θ)| +
              |Real.sin (eefSingAlpha p θ) * -Real.cos (θ + eefSingAlpha p θ)| := abs_add_le _ _
        _ = |Real.cos (eefSingAlpha p θ)| * |Real.sin (θ + eefSingAlpha p θ)| +
              |Real.sin (eefSingAlpha p θ)| * |Real.cos (θ + eefSingAlpha p θ)| := by
            simp [abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := by
            gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _;
              exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
        _ = 2 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hle (abs_nonneg (hedgehogRadius p θ))
    linarith
  have hbd1 : Tendsto (fun θ ↦ hedgehogRadius p θ *
      (Real.cos (eefSingAlpha p θ) * hedgehogTangent (θ + eefSingAlpha p θ) 1 +
        Real.sin (eefSingAlpha p θ) * hedgehogNormal (θ + eefSingAlpha p θ) 1))
      (𝓝[≠] θ₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun θ ↦ ?_) (by simpa using hρ_tend.norm.const_mul (2 : ℝ))
    rw [Real.norm_eq_abs, abs_mul]
    have hle : |Real.cos (eefSingAlpha p θ) * hedgehogTangent (θ + eefSingAlpha p θ) 1 +
        Real.sin (eefSingAlpha p θ) * hedgehogNormal (θ + eefSingAlpha p θ) 1| ≤ 2 := by
      simp only [hedgehogTangent_one_coord, hedgehogNormal_one_coord]
      calc |Real.cos (eefSingAlpha p θ) * Real.cos (θ + eefSingAlpha p θ) +
              Real.sin (eefSingAlpha p θ) * -Real.sin (θ + eefSingAlpha p θ)|
          ≤ |Real.cos (eefSingAlpha p θ) * Real.cos (θ + eefSingAlpha p θ)| +
              |Real.sin (eefSingAlpha p θ) * -Real.sin (θ + eefSingAlpha p θ)| := abs_add_le _ _
        _ = |Real.cos (eefSingAlpha p θ)| * |Real.cos (θ + eefSingAlpha p θ)| +
              |Real.sin (eefSingAlpha p θ)| * |Real.sin (θ + eefSingAlpha p θ)| := by
            simp [abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := by
            gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _;
              exact Real.abs_sin_le_one _; exact Real.abs_sin_le_one _]
        _ = 2 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hle (abs_nonneg (hedgehogRadius p θ))
    linarith
  have hc1 := hs_tend.mul hbd0
  have hc2 := hs_tend.mul hbd1
  rw [mul_zero] at hc1 hc2
  exact ((hs_tend.smul_const _).add (hc1.smul_const _)).add (hc2.smul_const _)

private lemma continuous_boundary_unitVec (c : ℝ) :
    Continuous (fun θ : ℝ ↦
      c • (WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 3))) := by
  simp_rw [toLp_fin3_eq_basis]
  have hc : Continuous (fun _ : ℝ ↦ c) := continuous_const
  have h0 : Continuous (fun _ : ℝ ↦ (0 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0) :=
    continuous_const
  exact hc.smul
    ((h0.add (Real.continuous_sin.neg.smul continuous_const)).add
      (Real.continuous_cos.smul continuous_const))

private lemma unitVelocity_sliceCurve_boundary {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {α θ : ℝ}
    (hα : α = 0 ∨ α = Real.pi) (hρ : hedgehogRadius p θ ≠ 0) :
    ‖deriv (eefMap p ∘ sliceCurve α) θ‖⁻¹ • deriv (eefMap p ∘ sliceCurve α) θ =
      Real.sign (hedgehogRadius p θ) •
        (WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 3)) := by
  rw [norm_deriv_eefMap_sliceCurve hp α θ, deriv_eefMap_sliceCurve_eq hp α θ, partialV_eefMap hp]
  rcases hα with rfl | rfl
  · ext i
    fin_cases i
    · simp
    · simp only [PiLp.smul_apply, smul_eq_mul, sliceCurve_zero_coord, sliceCurve_one_coord,
        Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero, hedgehogTangent_zero_coord]
      change |hedgehogRadius p θ|⁻¹ * (hedgehogRadius p θ * -Real.sin θ) =
        Real.sign (hedgehogRadius p θ) * -Real.sin θ
      rw [← abs_div_self_eq_sign hρ]; field_simp [hρ, abs_ne_zero.mpr hρ]; rw [sq_abs]
    · simp only [PiLp.smul_apply, smul_eq_mul, sliceCurve_zero_coord, sliceCurve_one_coord,
        Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero, hedgehogTangent_one_coord]
      change |hedgehogRadius p θ|⁻¹ * (hedgehogRadius p θ * Real.cos θ) =
        Real.sign (hedgehogRadius p θ) * Real.cos θ
      rw [← abs_div_self_eq_sign hρ]; field_simp [hρ, abs_ne_zero.mpr hρ]; rw [sq_abs]
  · ext i
    fin_cases i
    · simp
    · simp only [PiLp.smul_apply, smul_eq_mul, sliceCurve_zero_coord, sliceCurve_one_coord,
        Real.cos_pi, mul_neg_one, Real.sin_pi, mul_zero, add_zero, abs_neg,
        hedgehogTangent_zero_coord, Real.sin_add_pi, neg_neg]
      change |hedgehogRadius p θ|⁻¹ * (-hedgehogRadius p θ * Real.sin θ) =
        Real.sign (hedgehogRadius p θ) * -Real.sin θ
      rw [← abs_div_self_eq_sign hρ]; field_simp [hρ, abs_ne_zero.mpr hρ]; rw [sq_abs]
    · simp only [PiLp.smul_apply, smul_eq_mul, sliceCurve_zero_coord, sliceCurve_one_coord,
        Real.cos_pi, mul_neg_one, Real.sin_pi, mul_zero, add_zero, abs_neg,
        hedgehogTangent_one_coord, Real.cos_add_pi]
      change |hedgehogRadius p θ|⁻¹ * (-hedgehogRadius p θ * -Real.cos θ) =
        Real.sign (hedgehogRadius p θ) * Real.cos θ
      rw [← abs_div_self_eq_sign hρ]; field_simp [hρ, abs_ne_zero.mpr hρ]; rw [sq_abs]

/-- Along either boundary slice ($\alpha = 0$ or $\alpha = \pi$) approaching a simple zero
$\theta_0$ of $\rho$ from the right ($\theta \to \theta_0^+$), the normalized velocity converges to
$\mathrm{sgn}(\rho'(\theta_0)) \cdot (0, -\sin\theta_0, \cos\theta_0)$. -/
theorem tendsto_unitVelocity_sliceCurve_right {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {α θ₀ : ℝ}
    (hα : α = 0 ∨ α = Real.pi) (hρ0 : hedgehogRadius p θ₀ = 0)
    (hρ' : deriv (hedgehogRadius p) θ₀ ≠ 0) :
    Tendsto (fun θ ↦ ‖deriv (eefMap p ∘ sliceCurve α) θ‖⁻¹ • deriv (eefMap p ∘ sliceCurve α) θ)
      (𝓝[>] θ₀)
      (𝓝 (Real.sign (deriv (hedgehogRadius p) θ₀) •
        (WithLp.toLp 2 ![0, -Real.sin θ₀, Real.cos θ₀] : EuclideanSpace ℝ (Fin 3)))) := by
  have hd := ((contDiff_hedgehogRadius hp).differentiable (by simp) θ₀).hasDerivAt
  have hne : ∀ᶠ θ in 𝓝[>] θ₀, hedgehogRadius p θ ≠ 0 :=
    (eventually_ne_zero_nhdsWithin_ne_of_hasDerivAt hρ0 hd hρ').filter_mono
      (nhdsWithin_mono θ₀ fun _ hx ↦ ne_of_gt hx)
  have hsgn := eventually_sign_nhdsWithin_right hρ0 hd hρ'
  have heq : (fun θ ↦ ‖deriv (eefMap p ∘ sliceCurve α) θ‖⁻¹ • deriv (eefMap p ∘ sliceCurve α) θ)
      =ᶠ[𝓝[>] θ₀] fun θ ↦ Real.sign (deriv (hedgehogRadius p) θ₀) •
        (WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 3)) := by
    filter_upwards [hne, hsgn] with θ hρ hs
    rw [unitVelocity_sliceCurve_boundary hp hα hρ, hs]
  refine Tendsto.congr' heq.symm ?_
  exact (continuous_boundary_unitVec _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Along either boundary slice ($\alpha = 0$ or $\alpha = \pi$) approaching a simple zero
$\theta_0$ of $\rho$ from the left ($\theta \to \theta_0^-$), the normalized velocity converges to
$-\mathrm{sgn}(\rho'(\theta_0)) \cdot (0, -\sin\theta_0, \cos\theta_0)$. -/
theorem tendsto_unitVelocity_sliceCurve_left {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {α θ₀ : ℝ}
    (hα : α = 0 ∨ α = Real.pi) (hρ0 : hedgehogRadius p θ₀ = 0)
    (hρ' : deriv (hedgehogRadius p) θ₀ ≠ 0) :
    Tendsto (fun θ ↦ ‖deriv (eefMap p ∘ sliceCurve α) θ‖⁻¹ • deriv (eefMap p ∘ sliceCurve α) θ)
      (𝓝[<] θ₀)
      (𝓝 (-(Real.sign (deriv (hedgehogRadius p) θ₀)) •
        (WithLp.toLp 2 ![0, -Real.sin θ₀, Real.cos θ₀] : EuclideanSpace ℝ (Fin 3)))) := by
  have hd := ((contDiff_hedgehogRadius hp).differentiable (by simp) θ₀).hasDerivAt
  have hne : ∀ᶠ θ in 𝓝[<] θ₀, hedgehogRadius p θ ≠ 0 :=
    (eventually_ne_zero_nhdsWithin_ne_of_hasDerivAt hρ0 hd hρ').filter_mono
      (nhdsWithin_mono θ₀ fun _ hx ↦ ne_of_lt hx)
  have hsgn := eventually_sign_nhdsWithin_left hρ0 hd hρ'
  have heq : (fun θ ↦ ‖deriv (eefMap p ∘ sliceCurve α) θ‖⁻¹ • deriv (eefMap p ∘ sliceCurve α) θ)
      =ᶠ[𝓝[<] θ₀] fun θ ↦ -(Real.sign (deriv (hedgehogRadius p) θ₀)) •
        (WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 3)) := by
    filter_upwards [hne, hsgn] with θ hρ hs
    rw [unitVelocity_sliceCurve_boundary hp hα hρ, hs]
  refine Tendsto.congr' heq.symm ?_
  exact (continuous_boundary_unitVec _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- The initial vector of the singular curve ($\pm E_0$) and the initial vector of either boundary
ray ($\pm(0, -\sin\theta_0, \cos\theta_0)$) are orthogonal, so the angle between them is
$\arccos(0) = \pi / 2$. -/
theorem arccos_inner_initialVectors_boundary_singular (s₁ s₂ θ₀ : ℝ) :
    Real.arccos (inner ℝ
      (s₁ • (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3)))
      (s₂ • (WithLp.toLp 2 ![0, -Real.sin θ₀, Real.cos θ₀] : EuclideanSpace ℝ (Fin 3)))) =
      Real.pi / 2 := by
  have hinner : inner ℝ
      (s₁ • (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3)))
      (s₂ • (WithLp.toLp 2 ![0, -Real.sin θ₀, Real.cos θ₀] : EuclideanSpace ℝ (Fin 3))) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
  rw [hinner, Real.arccos_zero]

/-! ### Section 2: Exact Inner $\alpha$-Integral -/

private noncomputable def gaussCurvatureSliceAnti (r r₁ α : ℝ) : ℝ :=
  r * Real.sin α / Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2) +
    (r₁ / (1 + r ^ 2)) * Real.cos α / Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2)

private lemma hasDerivAt_gaussCurvatureSliceAnti (r r₁ α : ℝ) :
    HasDerivAt (gaussCurvatureSliceAnti r r₁)
      ((r * Real.cos α - r₁ * Real.sin α) /
        ((1 + r ^ 2 * Real.sin α ^ 2) * Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2))) α := by
  set u : ℝ → ℝ := fun t ↦ 1 + r ^ 2 * Real.sin t ^ 2
  have hu_pos : 0 < u α := by positivity
  have h1r_pos : 0 < 1 + r ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (u α) := Real.sqrt_pos.mpr hu_pos
  have hdu : HasDerivAt u (2 * r ^ 2 * Real.sin α * Real.cos α) α := by
    have h1 := ((Real.hasDerivAt_sin α).pow 2).const_mul (r ^ 2)
    exact hasDerivAt_eq (h1.const_add 1) (by ring)
  have hds : HasDerivAt (fun t ↦ Real.sqrt (u t))
      (r ^ 2 * Real.sin α * Real.cos α / Real.sqrt (u α)) α :=
    hasDerivAt_eq (hdu.sqrt hu_pos.ne') (by field_simp [hs_pos.ne'])
  have hd1 : HasDerivAt (fun t ↦ r * Real.sin t / Real.sqrt (u t))
      (r * Real.cos α / (u α * Real.sqrt (u α))) α := by
    have h := ((Real.hasDerivAt_sin α).const_mul r).div hds hs_pos.ne'
    refine hasDerivAt_eq h ?_
    have hsq : Real.sqrt (u α) ^ 2 = u α := Real.sq_sqrt hu_pos.le
    field_simp [hu_pos.ne', hs_pos.ne']
    rw [hsq]; dsimp [u]; ring
  have hd2 : HasDerivAt (fun t ↦ (r₁ / (1 + r ^ 2)) * Real.cos t / Real.sqrt (u t))
      (-(r₁ * Real.sin α) / (u α * Real.sqrt (u α))) α := by
    have h := ((Real.hasDerivAt_cos α).const_mul (r₁ / (1 + r ^ 2))).div hds hs_pos.ne'
    refine hasDerivAt_eq h ?_
    have hsq : Real.sqrt (u α) ^ 2 = u α := Real.sq_sqrt hu_pos.le
    have hsc := Real.sin_sq_add_cos_sq α
    field_simp [hu_pos.ne', hs_pos.ne', h1r_pos.ne']
    rw [hsq]; dsimp [u]
    calc r₁ * Real.sin α * (-(1 + r ^ 2 * Real.sin α ^ 2) - r ^ 2 * Real.cos α ^ 2) *
            (1 + r ^ 2 * Real.sin α ^ 2)
        = r₁ * Real.sin α * -(1 + r ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2)) *
            (1 + r ^ 2 * Real.sin α ^ 2) := by ring
      _ = -(r₁ * (1 + r ^ 2) * Real.sin α * (1 + r ^ 2 * Real.sin α ^ 2)) := by rw [hsc]; ring
  exact hasDerivAt_eq (hd1.add hd2) (by ring)

private lemma gaussCurvatureSliceAnti_zero_add_pi (r r₁ : ℝ) :
    gaussCurvatureSliceAnti r r₁ 0 + gaussCurvatureSliceAnti r r₁ Real.pi = 0 := by
  simp [gaussCurvatureSliceAnti]

private lemma continuous_gaussCurvatureSliceIntegrand_unsigned (r r₁ : ℝ) :
    Continuous (fun α ↦ (r * Real.cos α - r₁ * Real.sin α) /
      ((1 + r ^ 2 * Real.sin α ^ 2) * Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2))) := by
  have hu : Continuous (fun α : ℝ ↦ 1 + r ^ 2 * Real.sin α ^ 2) :=
    continuous_const.add (continuous_const.mul (Real.continuous_sin.pow 2))
  exact ((continuous_const.mul Real.continuous_cos).sub
      (continuous_const.mul Real.continuous_sin)).div
    (hu.mul (Real.continuous_sqrt.comp hu))
    (fun α ↦ mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma sign_linear_trig_lt {r r₁ α : ℝ} (hr : r ≠ 0) (h0 : 0 < α)
    (hα : α < Real.pi / 2 - Real.arctan (-(r₁ / r))) :
    Real.sign (r * Real.cos α + r₁ * Real.sin α) = Real.sign r := by
  set α₀ := Real.pi / 2 - Real.arctan (-(r₁ / r))
  have hα₀_lt_pi : α₀ < Real.pi := by
    dsimp [α₀]; linarith [Real.neg_pi_div_two_lt_arctan (-(r₁ / r))]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (hα.trans hα₀_lt_pi)
  have hlt : Real.tan (Real.pi / 2 - α₀) < Real.tan (Real.pi / 2 - α) := by
    apply Real.strictMonoOn_tan
    · dsimp [α₀]
      constructor <;> [linarith [Real.neg_pi_div_two_lt_arctan (-(r₁ / r))];
        linarith [Real.arctan_lt_pi_div_two (-(r₁ / r))]]
    · constructor <;> [linarith [hα.trans hα₀_lt_pi]; linarith]
    · linarith
  have htan0 : Real.tan (Real.pi / 2 - α₀) = -(r₁ / r) := by
    rw [show Real.pi / 2 - α₀ = Real.arctan (-(r₁ / r)) by dsimp [α₀]; ring, Real.tan_arctan]
  have htanα : Real.tan (Real.pi / 2 - α) = Real.cos α / Real.sin α := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [htan0, htanα] at hlt
  have hpos : 0 < Real.cos α + (r₁ / r) * Real.sin α := by
    have hmul := mul_lt_mul_of_pos_right hlt hsin_pos
    rw [div_mul_cancel₀ _ hsin_pos.ne'] at hmul
    linarith
  have hfac : r * Real.cos α + r₁ * Real.sin α = r * (Real.cos α + (r₁ / r) * Real.sin α) := by
    field_simp [hr]
  rw [hfac]
  rcases lt_or_gt_of_ne hr with h | h
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h hpos), Real.sign_of_neg h]
  · rw [Real.sign_of_pos (mul_pos h hpos), Real.sign_of_pos h]

private lemma sign_linear_trig_gt {r r₁ α : ℝ} (hr : r ≠ 0)
    (hα : Real.pi / 2 - Real.arctan (-(r₁ / r)) < α) (hpi : α < Real.pi) :
    Real.sign (r * Real.cos α + r₁ * Real.sin α) = -Real.sign r := by
  set α₀ := Real.pi / 2 - Real.arctan (-(r₁ / r))
  have hα₀_pos : 0 < α₀ := by
    dsimp [α₀]; linarith [Real.arctan_lt_pi_div_two (-(r₁ / r))]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (hα₀_pos.trans hα) hpi
  have hlt : Real.tan (Real.pi / 2 - α) < Real.tan (Real.pi / 2 - α₀) := by
    apply Real.strictMonoOn_tan
    · constructor <;> [linarith; linarith [hα₀_pos.trans hα]]
    · dsimp [α₀]
      constructor <;> [linarith [Real.neg_pi_div_two_lt_arctan (-(r₁ / r))];
        linarith [Real.arctan_lt_pi_div_two (-(r₁ / r))]]
    · linarith
  have htan0 : Real.tan (Real.pi / 2 - α₀) = -(r₁ / r) := by
    rw [show Real.pi / 2 - α₀ = Real.arctan (-(r₁ / r)) by dsimp [α₀]; ring, Real.tan_arctan]
  have htanα : Real.tan (Real.pi / 2 - α) = Real.cos α / Real.sin α := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [htan0, htanα] at hlt
  have hneg : Real.cos α + (r₁ / r) * Real.sin α < 0 := by
    have hmul := mul_lt_mul_of_pos_right hlt hsin_pos
    rw [div_mul_cancel₀ _ hsin_pos.ne'] at hmul
    linarith
  have hfac : r * Real.cos α + r₁ * Real.sin α = r * (Real.cos α + (r₁ / r) * Real.sin α) := by
    field_simp [hr]
  rw [hfac]
  rcases lt_or_gt_of_ne hr with h | h
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg h hneg), Real.sign_of_neg h]; norm_num
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg h hneg), Real.sign_of_pos h]

/-- Exact evaluation of the inner $\alpha$-integral of $K\,|\lambda|$ over $[0, \pi]$ for any
$(r, r_1) \neq (0, 0)$. -/
theorem integral_gaussCurvature_slice_alpha {r r₁ : ℝ} (hpos : 0 < r ^ 2 + r₁ ^ 2) :
    ∫ α in (0 : ℝ)..Real.pi,
      (r * Real.cos α - r₁ * Real.sin α) * Real.sign (r * Real.cos α + r₁ * Real.sin α) /
        ((1 + r ^ 2 * Real.sin α ^ 2) * Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2)) =
      2 * (r ^ 4 + r ^ 2 - r₁ ^ 2) /
        ((1 + r ^ 2) * Real.sqrt (r ^ 2 + r ^ 4 + r₁ ^ 2)) := by
  set F := gaussCurvatureSliceAnti r r₁
  set f' : ℝ → ℝ := fun α ↦ (r * Real.cos α - r₁ * Real.sin α) /
    ((1 + r ^ 2 * Real.sin α ^ 2) * Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2))
  have hf'_cont : Continuous f' := continuous_gaussCurvatureSliceIntegrand_unsigned r r₁
  have hF_deriv : ∀ α, HasDerivAt F (f' α) α := hasDerivAt_gaussCurvatureSliceAnti r r₁
  by_cases hr : r = 0
  · subst hr
    have hr₁ : r₁ ≠ 0 := by
      intro h; rw [h] at hpos; norm_num at hpos
    have hae : ∀ᵐ α ∂volume, α ∈ uIoc (0 : ℝ) Real.pi →
        ((0 * Real.cos α - r₁ * Real.sin α) * Real.sign (0 * Real.cos α + r₁ * Real.sin α) /
          ((1 + 0 ^ 2 * Real.sin α ^ 2) * Real.sqrt (1 + 0 ^ 2 * Real.sin α ^ 2))) =
        Real.sign r₁ * f' α := by
      have hne_pi : ∀ᵐ α ∂volume, α ≠ Real.pi := by
        rw [ae_iff]; simp
      filter_upwards [hne_pi] with α hα_ne hmem
      rw [uIoc_of_le Real.pi_pos.le] at hmem
      have hsin : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_of_le_of_ne hmem.2 hα_ne)
      have hsgn : Real.sign (0 * Real.cos α + r₁ * Real.sin α) = Real.sign r₁ := by
        rw [zero_mul, zero_add]
        rcases lt_or_gt_of_ne hr₁ with h | h
        · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h hsin), Real.sign_of_neg h]
        · rw [Real.sign_of_pos (mul_pos h hsin), Real.sign_of_pos h]
      rw [hsgn]; dsimp [f']; ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ ↦ hF_deriv α)
        (hf'_cont.intervalIntegrable _ _)]
    have hF_sub : F Real.pi - F 0 = -2 * r₁ := by
      simp [F, gaussCurvatureSliceAnti]; ring
    rw [hF_sub]
    have hsq : Real.sqrt (0 ^ 2 + 0 ^ 4 + r₁ ^ 2) = |r₁| := by
      simpa using Real.sqrt_sq_eq_abs r₁
    rw [hsq]
    have hmul : Real.sign r₁ * (-2 * r₁) = -2 * |r₁| := by
      calc Real.sign r₁ * (-2 * r₁) = -2 * (Real.sign r₁ * r₁) := by ring
        _ = -2 * |r₁| := by rw [sign_mul_eq_abs]
    rw [hmul]
    have habs_ne : |r₁| ≠ 0 := abs_ne_zero.mpr hr₁
    field_simp [habs_ne]; rw [sq_abs]; ring
  · set α₀ := Real.pi / 2 - Real.arctan (-(r₁ / r))
    have hα₀_pos : 0 < α₀ := by
      dsimp [α₀]; linarith [Real.arctan_lt_pi_div_two (-(r₁ / r))]
    have hα₀_lt : α₀ < Real.pi := by
      dsimp [α₀]; linarith [Real.neg_pi_div_two_lt_arctan (-(r₁ / r))]
    have hae1 : ∀ᵐ α ∂volume, α ∈ uIoc (0 : ℝ) α₀ →
        ((r * Real.cos α - r₁ * Real.sin α) * Real.sign (r * Real.cos α + r₁ * Real.sin α) /
          ((1 + r ^ 2 * Real.sin α ^ 2) * Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2))) =
        Real.sign r * f' α := by
      have hne : ∀ᵐ α ∂volume, α ≠ α₀ := by rw [ae_iff]; simp
      filter_upwards [hne] with α hα_ne hmem
      rw [uIoc_of_le hα₀_pos.le] at hmem
      rw [sign_linear_trig_lt hr hmem.1 (lt_of_le_of_ne hmem.2 hα_ne)]
      dsimp [f']; ring
    have hae2 : ∀ᵐ α ∂volume, α ∈ uIoc α₀ Real.pi →
        ((r * Real.cos α - r₁ * Real.sin α) * Real.sign (r * Real.cos α + r₁ * Real.sin α) /
          ((1 + r ^ 2 * Real.sin α ^ 2) * Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2))) =
        (-Real.sign r) * f' α := by
      have hne : ∀ᵐ α ∂volume, α ≠ Real.pi := by rw [ae_iff]; simp
      filter_upwards [hne] with α hα_ne hmem
      rw [uIoc_of_le hα₀_lt.le] at hmem
      rw [sign_linear_trig_gt hr hmem.1 (lt_of_le_of_ne hmem.2 hα_ne)]
      dsimp [f']; ring
    have hint1 : IntervalIntegrable
        (fun α ↦ (r * Real.cos α - r₁ * Real.sin α) *
          Real.sign (r * Real.cos α + r₁ * Real.sin α) /
          ((1 + r ^ 2 * Real.sin α ^ 2) * Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2)))
        volume 0 α₀ :=
      ((continuous_const.mul hf'_cont).intervalIntegrable 0 α₀).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hae1.mono fun _ h hm ↦ (h hm).symm))
    have hint2 : IntervalIntegrable
        (fun α ↦ (r * Real.cos α - r₁ * Real.sin α) *
          Real.sign (r * Real.cos α + r₁ * Real.sin α) /
          ((1 + r ^ 2 * Real.sin α ^ 2) * Real.sqrt (1 + r ^ 2 * Real.sin α ^ 2)))
        volume α₀ Real.pi :=
      ((continuous_const.mul hf'_cont).intervalIntegrable α₀ Real.pi).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hae2.mono fun _ h hm ↦ (h hm).symm))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ ↦ hF_deriv α)
        (hf'_cont.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ ↦ hF_deriv α)
        (hf'_cont.intervalIntegrable _ _)]
    have hsum : Real.sign r * (F α₀ - F 0) + -Real.sign r * (F Real.pi - F α₀) =
        2 * Real.sign r * F α₀ := by
      have h0pi : F 0 + F Real.pi = 0 := gaussCurvatureSliceAnti_zero_add_pi r r₁
      calc Real.sign r * (F α₀ - F 0) + -Real.sign r * (F Real.pi - F α₀)
          = Real.sign r * (2 * F α₀ - (F 0 + F Real.pi)) := by ring
        _ = 2 * Real.sign r * F α₀ := by rw [h0pi]; ring
    rw [hsum]
    set D := r ^ 2 + r₁ ^ 2
    set Q := r ^ 2 + r ^ 4 + r₁ ^ 2
    have hD_pos : 0 < D := hpos
    have hQ_pos : 0 < Q := by
      dsimp [Q, D] at *; linarith [pow_nonneg (sq_nonneg r) 2]
    have h1r_pos : 0 < 1 + r ^ 2 := by positivity
    have hsin0 : Real.sin α₀ = |r| / Real.sqrt D := by
      dsimp [α₀]
      rw [Real.sin_pi_div_two_sub, Real.cos_arctan,
        show 1 + (-(r₁ / r)) ^ 2 = D / r ^ 2 by dsimp [D]; field_simp [hr],
        Real.sqrt_div hD_pos.le, Real.sqrt_sq_eq_abs, one_div_div]
    have hcos0 : Real.cos α₀ = -(r₁ / r) * (|r| / Real.sqrt D) := by
      dsimp [α₀]
      rw [Real.cos_pi_div_two_sub, Real.sin_arctan,
        show 1 + (-(r₁ / r)) ^ 2 = D / r ^ 2 by dsimp [D]; field_simp [hr],
        Real.sqrt_div hD_pos.le, Real.sqrt_sq_eq_abs, div_div_eq_mul_div]; ring
    have hrad0 : Real.sqrt (1 + r ^ 2 * Real.sin α₀ ^ 2) = Real.sqrt Q / Real.sqrt D := by
      have h1 : 1 + r ^ 2 * Real.sin α₀ ^ 2 = Q / D := by
        rw [hsin0, div_pow, sq_abs, Real.sq_sqrt hD_pos.le]
        dsimp [Q, D]; field_simp [hD_pos.ne']; ring
      rw [h1, Real.sqrt_div hQ_pos.le]
    dsimp [F, gaussCurvatureSliceAnti]
    rw [hrad0, hsin0, hcos0, ← abs_div_self_eq_sign hr]
    field_simp [hr, hD_pos.ne', h1r_pos.ne', (Real.sqrt_pos.mpr hD_pos).ne',
      (Real.sqrt_pos.mpr hQ_pos).ne']
    rw [sq_abs]; ring

/-! ### Section 3: Exact Potential and Outer $\theta$-Fundamental Theorem of Calculus -/

/-- The exact periodic potential whose derivative equals the difference between the singular
curvature integrand and the inner $\alpha$-integral of the Gaussian curvature density:
$$G(\theta) = 4\arctan\!\left(\frac{\rho(\theta)\rho'(\theta)}
{\sqrt{\rho(\theta)^2 + \rho(\theta)^4 + \rho'(\theta)^2}}\right).$$ -/
noncomputable def singularPotential (p : ℝ → ℝ) (θ : ℝ) : ℝ :=
  4 * Real.arctan
    (hedgehogRadius p θ * deriv (hedgehogRadius p) θ /
      Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 + deriv (hedgehogRadius p) θ ^ 2))

/-- Definitional unfolding of `singularPotential`. -/
theorem singularPotential_def (p : ℝ → ℝ) (θ : ℝ) :
    singularPotential p θ =
      4 * Real.arctan
        (hedgehogRadius p θ * deriv (hedgehogRadius p) θ /
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) := by rfl

/-- Exact derivative identity $G'(\theta) = J(\theta) - I(\theta)$ wherever
$\rho(\theta)^2 + \rho'(\theta)^2 > 0$. -/
theorem hasDerivAt_singularPotential {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {θ : ℝ}
    (hpos : 0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) :
    HasDerivAt (singularPotential p)
      (2 * (hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
            hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
            2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
            2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
          ((1 + hedgehogRadius p θ ^ 2) *
            (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) *
            Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
              deriv (hedgehogRadius p) θ ^ 2)) -
        2 * (hedgehogRadius p θ ^ 4 + hedgehogRadius p θ ^ 2 - deriv (hedgehogRadius p) θ ^ 2) /
          ((1 + hedgehogRadius p θ ^ 2) *
            Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
              deriv (hedgehogRadius p) θ ^ 2))) θ := by
  have hρ_c := contDiff_hedgehogRadius hp
  have hρ'_c := contDiff_deriv_of_infty hρ_c
  set r := hedgehogRadius p θ
  set r₁ := deriv (hedgehogRadius p) θ
  set r₂ := deriv (deriv (hedgehogRadius p)) θ
  set D := r ^ 2 + r₁ ^ 2
  set Q := r ^ 2 + r ^ 4 + r₁ ^ 2
  have hD_pos : 0 < D := hpos
  have hQ_pos : 0 < Q := by dsimp [Q, D] at *; linarith [pow_nonneg (sq_nonneg r) 2]
  have h1r_pos : 0 < 1 + r ^ 2 := by positivity
  have hsQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
  have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ_pos.le
  have hdρ := (hρ_c.differentiable (by simp) θ).hasDerivAt
  have hdρ' := (hρ'_c.differentiable (by simp) θ).hasDerivAt
  have hdnum : HasDerivAt (fun t ↦ hedgehogRadius p t * deriv (hedgehogRadius p) t)
      (r₁ ^ 2 + r * r₂) θ := hasDerivAt_eq (hdρ.mul hdρ') (by dsimp [r, r₁, r₂]; ring)
  have hdQ : HasDerivAt (fun t ↦ hedgehogRadius p t ^ 2 + hedgehogRadius p t ^ 4 +
      deriv (hedgehogRadius p) t ^ 2)
      (2 * r₁ * (r + 2 * r ^ 3 + r₂)) θ := by
    have h1 := ((hdρ.pow 2).add (hdρ.pow 4)).add (hdρ'.pow 2)
    exact hasDerivAt_eq h1 (by dsimp [r, r₁, r₂]; ring)
  have hdsQ : HasDerivAt (fun t ↦ Real.sqrt (hedgehogRadius p t ^ 2 + hedgehogRadius p t ^ 4 +
      deriv (hedgehogRadius p) t ^ 2))
      (r₁ * (r + 2 * r ^ 3 + r₂) / Real.sqrt Q) θ := by
    refine hasDerivAt_eq (hdQ.sqrt hQ_pos.ne') ?_
    change 2 * r₁ * (r + 2 * r ^ 3 + r₂) / (2 * Real.sqrt Q) =
      r₁ * (r + 2 * r ^ 3 + r₂) / Real.sqrt Q
    field_simp [hsQ_pos.ne']
  have hdx : HasDerivAt
      (fun t ↦ hedgehogRadius p t * deriv (hedgehogRadius p) t /
        Real.sqrt (hedgehogRadius p t ^ 2 + hedgehogRadius p t ^ 4 +
          deriv (hedgehogRadius p) t ^ 2))
      ((r₁ ^ 4 - r ^ 4 * r₁ ^ 2 + r ^ 3 * r₂ + r ^ 5 * r₂) / (Q * Real.sqrt Q)) θ := by
    have h := hdnum.div hdsQ hsQ_pos.ne'
    refine hasDerivAt_eq h ?_
    change ((r₁ ^ 2 + r * r₂) * Real.sqrt Q -
        r * r₁ * (r₁ * (r + 2 * r ^ 3 + r₂) / Real.sqrt Q)) / Real.sqrt Q ^ 2 =
      (r₁ ^ 4 - r ^ 4 * r₁ ^ 2 + r ^ 3 * r₂ + r ^ 5 * r₂) / (Q * Real.sqrt Q)
    rw [hsq]
    field_simp [hQ_pos.ne', hsQ_pos.ne']
    rw [hsq]; dsimp [Q]; ring
  rw [show singularPotential p = fun t ↦ 4 * Real.arctan
      (hedgehogRadius p t * deriv (hedgehogRadius p) t /
        Real.sqrt (hedgehogRadius p t ^ 2 + hedgehogRadius p t ^ 4 +
          deriv (hedgehogRadius p) t ^ 2))
    from funext fun t ↦ singularPotential_def p t]
  have hdatan := ((Real.hasDerivAt_arctan _).comp θ hdx).const_mul 4
  refine hasDerivAt_eq hdatan ?_
  change 4 * (1 / (1 + (r * r₁ / Real.sqrt Q) ^ 2) *
      ((r₁ ^ 4 - r ^ 4 * r₁ ^ 2 + r ^ 3 * r₂ + r ^ 5 * r₂) / (Q * Real.sqrt Q))) =
    2 * (r ^ 6 + r₁ ^ 4 - r ^ 4 * (r₁ ^ 2 - 1) + 2 * r ^ 3 * r₂ + 2 * r ^ 5 * r₂) /
      ((1 + r ^ 2) * D * Real.sqrt Q) -
    2 * (r ^ 4 + r ^ 2 - r₁ ^ 2) / ((1 + r ^ 2) * Real.sqrt Q)
  have h1x : 1 + (r * r₁ / Real.sqrt Q) ^ 2 = (1 + r ^ 2) * D / Q := by
    rw [div_pow, hsq]; field_simp [hQ_pos.ne']; dsimp [D, Q]; ring
  rw [h1x]
  field_simp [hD_pos.ne', hQ_pos.ne', h1r_pos.ne', hsQ_pos.ne']
  dsimp [D]; ring

/-- For any `k`-hedgehog, `singularPotential p` is periodic with half-period $m\pi$. -/
theorem singularPotential_periodic_half {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    Function.Periodic (singularPotential p) ((m : ℝ) * Real.pi) := by
  intro θ
  have hρ := hedgehogRadius_antiperiodic hp
  have hρ' := antiperiodic_deriv hρ
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : ((-1 : ℝ) ^ m) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only [singularPotential_def, hρ θ, hρ' θ]
  congr 2
  calc ((-1 : ℝ) ^ m * hedgehogRadius p θ * ((-1 : ℝ) ^ m * deriv (hedgehogRadius p) θ)) /
        Real.sqrt (((-1 : ℝ) ^ m * hedgehogRadius p θ) ^ 2 +
          ((-1 : ℝ) ^ m * hedgehogRadius p θ) ^ 4 +
          ((-1 : ℝ) ^ m * deriv (hedgehogRadius p) θ) ^ 2)
      = (((-1 : ℝ) ^ m) ^ 2 * (hedgehogRadius p θ * deriv (hedgehogRadius p) θ)) /
          Real.sqrt (((-1 : ℝ) ^ m) ^ 2 * hedgehogRadius p θ ^ 2 +
            ((-1 : ℝ) ^ m) ^ 4 * hedgehogRadius p θ ^ 4 +
            ((-1 : ℝ) ^ m) ^ 2 * deriv (hedgehogRadius p) θ ^ 2) := by ring_nf
    _ = _ := by rw [hsq, h4]; ring_nf

/-- For any `k`-hedgehog, `singularPotential p` is periodic with period `hedgehogPeriod m`. -/
theorem singularPotential_periodic {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    Function.Periodic (singularPotential p) (hedgehogPeriod m) := by
  intro θ
  have hρ := hedgehogRadius_periodic hp
  have hρ' := periodic_deriv_of_periodic hρ
  simp only [singularPotential_def, hρ θ, hρ' θ]

/-- Fundamental Theorem of Calculus consequence of `hasDerivAt_singularPotential`: the period
integral of the inner $\alpha$-integral equals the period integral of the singular curvature
density. -/
theorem integral_sliceAlpha_eq_integral_singularDensity {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p)
    (hpos : ∀ θ : ℝ, 0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) :
    ∫ θ in (0 : ℝ)..(hedgehogPeriod m),
      2 * (hedgehogRadius p θ ^ 4 + hedgehogRadius p θ ^ 2 - deriv (hedgehogRadius p) θ ^ 2) /
        ((1 + hedgehogRadius p θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) =
    ∫ θ in (0 : ℝ)..(hedgehogPeriod m),
      2 * (hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
          hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
          2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
          2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
        ((1 + hedgehogRadius p θ ^ 2) *
          (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) := by
  have hp_sm := isKHedgehog_contDiff hp
  have hρ_c := contDiff_hedgehogRadius hp_sm
  have hρ'_c := contDiff_deriv_of_infty hρ_c
  have hρ''_c := contDiff_deriv_of_infty hρ'_c
  have hD_cont : Continuous (fun θ ↦ hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) :=
    (hρ_c.continuous.pow 2).add (hρ'_c.continuous.pow 2)
  have hQ_cont : Continuous (fun θ ↦ hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
      deriv (hedgehogRadius p) θ ^ 2) :=
    ((hρ_c.continuous.pow 2).add (hρ_c.continuous.pow 4)).add (hρ'_c.continuous.pow 2)
  have hQ_pos : ∀ θ, 0 < hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
      deriv (hedgehogRadius p) θ ^ 2 := fun θ ↦ by
    have := hpos θ; linarith [pow_nonneg (sq_nonneg (hedgehogRadius p θ)) 2]
  have h1r_cont : Continuous (fun θ ↦ 1 + hedgehogRadius p θ ^ 2) :=
    continuous_const.add (hρ_c.continuous.pow 2)
  have hI_cont : Continuous (fun θ ↦
      2 * (hedgehogRadius p θ ^ 4 + hedgehogRadius p θ ^ 2 - deriv (hedgehogRadius p) θ ^ 2) /
        ((1 + hedgehogRadius p θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2))) :=
    (continuous_const.mul (((hρ_c.continuous.pow 4).add (hρ_c.continuous.pow 2)).sub
      (hρ'_c.continuous.pow 2))).div
      (h1r_cont.mul (Real.continuous_sqrt.comp hQ_cont))
      (fun θ ↦ mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (hQ_pos θ)).ne')
  have hJ_cont : Continuous (fun θ ↦
      2 * (hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
          hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
          2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
          2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
        ((1 + hedgehogRadius p θ ^ 2) *
          (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2))) :=
    (continuous_const.mul
      ((((((hρ_c.continuous.pow 6).add (hρ'_c.continuous.pow 4)).sub
          ((hρ_c.continuous.pow 4).mul ((hρ'_c.continuous.pow 2).sub continuous_const))).add
        ((continuous_const.mul (hρ_c.continuous.pow 3)).mul hρ''_c.continuous)).add
        ((continuous_const.mul (hρ_c.continuous.pow 5)).mul hρ''_c.continuous)))).div
      ((h1r_cont.mul hD_cont).mul (Real.continuous_sqrt.comp hQ_cont))
      (fun θ ↦ mul_ne_zero (mul_ne_zero (by positivity) (hpos θ).ne')
        (Real.sqrt_pos.mpr (hQ_pos θ)).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := hedgehogPeriod m)
    (fun θ _ ↦ hasDerivAt_singularPotential hp_sm (hpos θ))
    ((hJ_cont.sub hI_cont).intervalIntegrable 0 (hedgehogPeriod m))
  have hper : singularPotential p (hedgehogPeriod m) = singularPotential p 0 := by
    simpa using singularPotential_periodic hp 0
  rw [hper, sub_self, intervalIntegral.integral_sub (hJ_cont.intervalIntegrable _ _)
    (hI_cont.intervalIntegrable _ _)] at hftc
  linarith

/-! ### Section 4: Countability and Measure-Zero Locus for Generic Hedgehogs -/

private lemma countable_of_isolated_zeros {S : Set ℝ}
    (hiso : ∀ x ∈ S, ∃ ε > 0, ∀ y ∈ S, |y - x| < ε → y = x) : S.Countable := by
  have hrat : ∀ x : S, ∃ q : ℚ, (x : ℝ) < (q : ℝ) ∧
      ∀ y ∈ S, y ≠ (x : ℝ) → ¬(y < (q : ℝ) ∧ (x : ℝ) ≤ y) := by
    rintro ⟨x, hx⟩
    obtain ⟨ε, hε, hball⟩ := hiso x hx
    obtain ⟨q, hxq, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    refine ⟨q, hxq, fun y hy hne ⟨hyq, hxy⟩ ↦ hne (hball y hy ?_)⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
  choose φ hφ_lt hφ_iso using hrat
  have hinj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
    · exact hφ_iso x y.1 y.2 (ne_of_gt hlt) ⟨hxy ▸ hφ_lt y, hlt.le⟩
    · exact hφ_iso y x.1 x.2 (ne_of_gt hgt) ⟨hxy.symm ▸ hφ_lt x, hgt.le⟩
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

private lemma isolated_zeros_of_deriv_ne_zero {f : ℝ → ℝ} {S : Set ℝ}
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x) (hzero : ∀ x ∈ S, f x = 0)
    (hderiv : ∀ x ∈ S, deriv f x ≠ 0) :
    ∀ x ∈ S, ∃ ε > 0, ∀ y ∈ S, |y - x| < ε → y = x := by
  intro x hx
  have hev := eventually_ne_zero_nhdsWithin_ne_of_hasDerivAt (hzero x hx)
    (hdiff x hx).hasDerivAt (hderiv x hx)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε, hε, fun y hy hdist ↦ ?_⟩
  by_contra hne
  exact hball (by simpa [Real.dist_eq] using hdist) hne (hzero y hy)

/-- For any smooth hedgehog whose signed radius of curvature $\rho$ has only simple zeros and
whose peak locus $\rho\rho'' - \rho'^2 = 0$ (off $\rho = 0$) is transverse, the set of points
where $\rho(\theta) = 0$ or $\rho'(\theta)^2 - \rho(\theta)\rho''(\theta) = 0$ is countable. -/
theorem countable_radius_zero_or_peak_locus {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hρ0 : ∀ θ : ℝ, hedgehogRadius p θ = 0 → deriv (hedgehogRadius p) θ ≠ 0)
    (hpeak : ∀ θ : ℝ, hedgehogRadius p θ ≠ 0 →
      hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ - deriv (hedgehogRadius p) θ ^ 2 = 0 →
      deriv (fun t ↦ hedgehogRadius p t * deriv (deriv (hedgehogRadius p)) t -
        deriv (hedgehogRadius p) t ^ 2) θ ≠ 0) :
    Set.Countable {θ : ℝ | hedgehogRadius p θ = 0 ∨
      deriv (hedgehogRadius p) θ ^ 2 -
        hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ = 0} := by
  have hρ_c := contDiff_hedgehogRadius hp
  have hρ'_c := contDiff_deriv_of_infty hρ_c
  have hρ''_c := contDiff_deriv_of_infty hρ'_c
  have hg_c : ContDiff ℝ ∞ (fun t ↦ hedgehogRadius p t * deriv (deriv (hedgehogRadius p)) t -
      deriv (hedgehogRadius p) t ^ 2) :=
    (hρ_c.mul hρ''_c).sub (hρ'_c.pow 2)
  set S₁ : Set ℝ := {θ | hedgehogRadius p θ = 0}
  set S₂ : Set ℝ := {θ | hedgehogRadius p θ ≠ 0 ∧
    hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ - deriv (hedgehogRadius p) θ ^ 2 = 0}
  have hS₁ : S₁.Countable := countable_of_isolated_zeros
    (isolated_zeros_of_deriv_ne_zero (fun θ _ ↦ hρ_c.differentiable (by simp) θ)
      (fun _ h ↦ h) (fun θ h ↦ hρ0 θ h))
  have hS₂ : S₂.Countable := countable_of_isolated_zeros
    (isolated_zeros_of_deriv_ne_zero (fun θ _ ↦ hg_c.differentiable (by simp) θ)
      (fun _ h ↦ h.2) (fun θ h ↦ hpeak θ h.1 h.2))
  refine (hS₁.union hS₂).mono fun θ hθ ↦ ?_
  by_cases h0 : hedgehogRadius p θ = 0
  · exact Or.inl h0
  · refine Or.inr ⟨h0, ?_⟩
    rcases hθ with h | h
    · exact absurd h h0
    · linarith

/-- Consequently, under the simple-zero and transverse-peak conditions (which hold for every
generic hedgehog), almost every $\theta$ in any subset $S \subseteq \mathbb{R}$ satisfies
$\rho(\theta) \neq 0$ and $\rho'(\theta)^2 - \rho(\theta)\rho''(\theta) \neq 0$. -/
theorem ae_radius_ne_zero_and_A2_of_simple_zeros {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hρ0 : ∀ θ : ℝ, hedgehogRadius p θ = 0 → deriv (hedgehogRadius p) θ ≠ 0)
    (hpeak : ∀ θ : ℝ, hedgehogRadius p θ ≠ 0 →
      hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ - deriv (hedgehogRadius p) θ ^ 2 = 0 →
      deriv (fun t ↦ hedgehogRadius p t * deriv (deriv (hedgehogRadius p)) t -
        deriv (hedgehogRadius p) t ^ 2) θ ≠ 0) (S : Set ℝ) :
    ∀ᵐ θ ∂volume.restrict S,
      hedgehogRadius p θ ≠ 0 ∧
        deriv (hedgehogRadius p) θ ^ 2 -
          hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ ≠ 0 := by
  have hzero : volume {θ : ℝ | hedgehogRadius p θ = 0 ∨
      deriv (hedgehogRadius p) θ ^ 2 -
        hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ = 0} = 0 :=
    (countable_radius_zero_or_peak_locus hp hρ0 hpeak).measure_zero volume
  refine ae_restrict_of_ae ?_
  rw [ae_iff, ← hzero]
  congr 1
  ext θ
  simp; tauto

/-! ### Section 5: Theorem 4.6 and Repaired Corollary 4.7 -/

/-- **Corollary 4.7 (repaired, iterated-integral form)** (``): for any
smooth `k`-hedgehog with $\rho^2 + \rho'^2 > 0$, the iterated integral of the unsigned Gaussian
curvature density equals $+2$ times the period integral of the singular curvature density. -/
theorem integral_eef_hedgehog_equation_iterated {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p)
    (hpos : ∀ θ : ℝ, 0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) :
    ∫ θ in (0 : ℝ)..(hedgehogPeriod m), ∫ α in (0 : ℝ)..Real.pi,
      ((hedgehogRadius p θ * Real.cos α - deriv (hedgehogRadius p) θ * Real.sin α) *
        Real.sign (hedgehogRadius p θ * Real.cos α + deriv (hedgehogRadius p) θ * Real.sin α)) /
        (1 + hedgehogRadius p θ ^ 2 * Real.sin α ^ 2) ^ ((3 : ℝ) / 2) =
    2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod m),
      (hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
        hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
        2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
        2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
      ((1 + hedgehogRadius p θ ^ 2) *
        (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) *
        Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
          deriv (hedgehogRadius p) θ ^ 2)) := by
  have hinner : ∀ θ : ℝ,
      ∫ α in (0 : ℝ)..Real.pi,
        ((hedgehogRadius p θ * Real.cos α - deriv (hedgehogRadius p) θ * Real.sin α) *
          Real.sign (hedgehogRadius p θ * Real.cos α +
            deriv (hedgehogRadius p) θ * Real.sin α)) /
          (1 + hedgehogRadius p θ ^ 2 * Real.sin α ^ 2) ^ ((3 : ℝ) / 2) =
      2 * (hedgehogRadius p θ ^ 4 + hedgehogRadius p θ ^ 2 - deriv (hedgehogRadius p) θ ^ 2) /
        ((1 + hedgehogRadius p θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) := by
    intro θ
    have hpow : ∀ α : ℝ, (1 + hedgehogRadius p θ ^ 2 * Real.sin α ^ 2) ^ ((3 : ℝ) / 2) =
        (1 + hedgehogRadius p θ ^ 2 * Real.sin α ^ 2) *
          Real.sqrt (1 + hedgehogRadius p θ ^ 2 * Real.sin α ^ 2) :=
      fun α ↦ rpow_three_halves_eq_mul_sqrt (by positivity)
    simp_rw [hpow]
    exact integral_gaussCurvature_slice_alpha (hpos θ)
  simp_rw [hinner]
  rw [integral_sliceAlpha_eq_integral_singularDensity hp hpos,
    ← intervalIntegral.integral_const_mul]
  congr 1; ext θ; ring

private lemma integrableOn_eefGaussDensity_swap {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        ((hedgehogRadius p q.1 * Real.cos q.2 - deriv (hedgehogRadius p) q.1 * Real.sin q.2) *
          Real.sign (hedgehogRadius p q.1 * Real.cos q.2 +
            deriv (hedgehogRadius p) q.1 * Real.sin q.2)) /
          (1 + hedgehogRadius p q.1 ^ 2 * Real.sin q.2 ^ 2) ^ ((3 : ℝ) / 2))
      (Icc (0 : ℝ) (hedgehogPeriod m) ×ˢ Icc (0 : ℝ) Real.pi) volume := by
  have hρ_c := contDiff_hedgehogRadius (isKHedgehog_contDiff hp)
  have hρ'_c := contDiff_deriv_of_infty hρ_c
  set K := Icc (0 : ℝ) (hedgehogPeriod m) ×ˢ Icc (0 : ℝ) Real.pi
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hnum_cont : Continuous (fun q : ℝ × ℝ ↦
      hedgehogRadius p q.1 * Real.cos q.2 - deriv (hedgehogRadius p) q.1 * Real.sin q.2) :=
    ((hρ_c.continuous.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).sub
      ((hρ'_c.continuous.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd))
  have hfac_cont : Continuous (fun q : ℝ × ℝ ↦
      hedgehogRadius p q.1 * Real.cos q.2 + deriv (hedgehogRadius p) q.1 * Real.sin q.2) :=
    ((hρ_c.continuous.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).add
      ((hρ'_c.continuous.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd))
  have hden_cont : Continuous (fun q : ℝ × ℝ ↦
      (1 + hedgehogRadius p q.1 ^ 2 * Real.sin q.2 ^ 2) ^ ((3 : ℝ) / 2)) :=
    (continuous_const.add (((hρ_c.continuous.comp continuous_fst).pow 2).mul
      ((Real.continuous_sin.comp continuous_snd).pow 2))).rpow_const
      (fun _ ↦ Or.inr (by norm_num))
  have hmeas : Measurable (fun q : ℝ × ℝ ↦
      ((hedgehogRadius p q.1 * Real.cos q.2 - deriv (hedgehogRadius p) q.1 * Real.sin q.2) *
        Real.sign (hedgehogRadius p q.1 * Real.cos q.2 +
          deriv (hedgehogRadius p) q.1 * Real.sin q.2)) /
        (1 + hedgehogRadius p q.1 ^ 2 * Real.sin q.2 ^ 2) ^ ((3 : ℝ) / 2)) :=
    (hnum_cont.measurable.mul (measurable_real_sign.comp hfac_cont.measurable)).div
      hden_cont.measurable
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hnum_cont.continuousOn
  have hfin : volume K < ⊤ := hK_compact.measure_lt_top
  refine Integrable.mono' (integrableOn_const hfin.ne (C := max C 0))
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
  rw [Real.norm_eq_abs, abs_div, abs_mul]
  have hden_ge : 1 ≤ (1 + hedgehogRadius p q.1 ^ 2 * Real.sin q.2 ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_mul_sqrt (by positivity)]
    have h1 : 1 ≤ 1 + hedgehogRadius p q.1 ^ 2 * Real.sin q.2 ^ 2 := by
      linarith [mul_nonneg (sq_nonneg (hedgehogRadius p q.1)) (sq_nonneg (Real.sin q.2))]
    have h2 : 1 ≤ Real.sqrt (1 + hedgehogRadius p q.1 ^ 2 * Real.sin q.2 ^ 2) :=
      Real.one_le_sqrt.mpr h1
    nlinarith
  have hden_pos : 0 < (1 + hedgehogRadius p q.1 ^ 2 * Real.sin q.2 ^ 2) ^ ((3 : ℝ) / 2) :=
    lt_of_lt_of_le zero_lt_one hden_ge
  rw [abs_of_pos hden_pos]
  calc |hedgehogRadius p q.1 * Real.cos q.2 - deriv (hedgehogRadius p) q.1 * Real.sin q.2| *
        |Real.sign (hedgehogRadius p q.1 * Real.cos q.2 +
          deriv (hedgehogRadius p) q.1 * Real.sin q.2)| /
        (1 + hedgehogRadius p q.1 ^ 2 * Real.sin q.2 ^ 2) ^ ((3 : ℝ) / 2)
      ≤ |hedgehogRadius p q.1 * Real.cos q.2 - deriv (hedgehogRadius p) q.1 * Real.sin q.2| * 1 /
          1 := by
        gcongr
        exact abs_sign_le_one _
    _ = ‖hedgehogRadius p q.1 * Real.cos q.2 - deriv (hedgehogRadius p) q.1 * Real.sin q.2‖ := by
        simp [Real.norm_eq_abs]
    _ ≤ C := hC q hq
    _ ≤ max C 0 := le_max_left C 0

/-- **Corollary 4.7 (repaired, 2D integral form)** (``): for any smooth
`k`-hedgehog with $\rho^2 + \rho'^2 > 0$,
$$\int_{[0,\pi]\times[0,2\tilde{k}\pi]}
\frac{(\rho(\theta)\cos\alpha - \rho'(\theta)\sin\alpha)\,
\mathrm{sgn}(\rho(\theta)\cos\alpha + \rho'(\theta)\sin\alpha)}
{(1 + \rho(\theta)^2\sin^2\alpha)^{3/2}}\,\mathrm{d}\alpha\,\mathrm{d}\theta
= 2\int_0^{2\tilde{k}\pi}
\frac{\rho^6 + \rho'^4 - \rho^4(\rho'^2 - 1) + 2\rho^3\rho'' + 2\rho^5\rho''}
{(1+\rho^2)(\rho^2+\rho'^2)\sqrt{\rho^2+\rho^4+\rho'^2}}\,\mathrm{d}\theta.$$ -/
theorem integral_eef_hedgehog_equation {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p)
    (hpos : ∀ θ : ℝ, 0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) :
    ∫ q in Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (hedgehogPeriod m),
      ((hedgehogRadius p q.2 * Real.cos q.1 - deriv (hedgehogRadius p) q.2 * Real.sin q.1) *
        Real.sign (hedgehogRadius p q.2 * Real.cos q.1 +
          deriv (hedgehogRadius p) q.2 * Real.sin q.1)) /
        (1 + hedgehogRadius p q.2 ^ 2 * Real.sin q.1 ^ 2) ^ ((3 : ℝ) / 2) =
    2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod m),
      (hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
        hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
        2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
        2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
      ((1 + hedgehogRadius p θ ^ 2) *
        (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) *
        Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
          deriv (hedgehogRadius p) θ ^ 2)) := by
  have hint := integrableOn_eefGaussDensity_swap hp
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at hint ⊢
  rw [← setIntegral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [setIntegral_prod _ hint]
  have hT_nonneg : 0 ≤ hedgehogPeriod m := (hedgehogPeriod_pos (isKHedgehog_one_le hp)).le
  simp_rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_of_le hT_nonneg]
  exact integral_eef_hedgehog_equation_iterated hp hpos

private noncomputable def fin2ProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))

private lemma measurePreserving_fin2ProdEquiv :
    MeasurePreserving fin2ProdEquiv volume volume :=
  (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))

private lemma fin2ProdEquiv_apply (q : EuclideanSpace ℝ (Fin 2)) :
    fin2ProdEquiv q = (q 0, q 1) := by rfl

private lemma fin2ProdEquiv_symm_apply (x : ℝ × ℝ) :
    fin2ProdEquiv.symm x = WithLp.toLp 2 ![x.1, x.2] := by
  ext i; fin_cases i <;> rfl

private lemma volume_singularLocus_prod_eq_zero {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p)
    (hpos : ∀ θ : ℝ, 0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) :
    volume {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (hedgehogPeriod m) ∧
      hedgehogRadius p q.2 * Real.cos q.1 +
        deriv (hedgehogRadius p) q.2 * Real.sin q.1 = 0} = 0 := by
  have hρ_c := contDiff_hedgehogRadius (isKHedgehog_contDiff hp)
  have hρ'_c := contDiff_deriv_of_infty hρ_c
  set Z : Set (ℝ × ℝ) := {q : ℝ × ℝ |
    q ∈ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (hedgehogPeriod m) ∧
    hedgehogRadius p q.2 * Real.cos q.1 + deriv (hedgehogRadius p) q.2 * Real.sin q.1 = 0}
  have hfac_cont : Continuous (fun q : ℝ × ℝ ↦
      hedgehogRadius p q.2 * Real.cos q.1 + deriv (hedgehogRadius p) q.2 * Real.sin q.1) :=
    ((hρ_c.continuous.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)).add
      ((hρ'_c.continuous.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst))
  have hZ_meas : MeasurableSet Z :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (hfac_cont.measurable (measurableSet_singleton 0))
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_apply_symm hZ_meas]
  have hfiber : ∀ θ : ℝ, volume ((fun α : ℝ ↦ (α, θ)) ⁻¹' Z) = 0 := by
    intro θ
    by_cases hρ : hedgehogRadius p θ = 0
    · have hρ' : deriv (hedgehogRadius p) θ ≠ 0 := by
        intro h0; have := hpos θ; rw [hρ, h0] at this; norm_num at this
      have hsub : ((fun α : ℝ ↦ (α, θ)) ⁻¹' Z) ⊆ ({0, Real.pi} : Set ℝ) := by
        intro α hα
        rcases hα with ⟨⟨hIcc, _⟩, hzero⟩
        rw [hρ, zero_mul, zero_add] at hzero
        have hsin0 : Real.sin α = 0 := (mul_eq_zero.mp hzero).resolve_left hρ'
        by_contra hmem
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hmem
        exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hIcc.1 (Ne.symm hmem.1))
          (lt_of_le_of_ne hIcc.2 hmem.2)).ne' hsin0
      exact measure_mono_null hsub
        (((Set.finite_singleton Real.pi).insert 0).countable.measure_zero volume)
    · set α₀ := Real.pi / 2 - Real.arctan (-(deriv (hedgehogRadius p) θ / hedgehogRadius p θ))
      have hsub : ((fun α : ℝ ↦ (α, θ)) ⁻¹' Z) ⊆ ({0, Real.pi, α₀} : Set ℝ) := by
        intro α hα
        rcases hα with ⟨⟨hIcc, _⟩, hzero⟩
        by_contra hmem
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hmem
        rcases hmem with ⟨h0, hpi, hα0⟩
        have h0lt : 0 < α := lt_of_le_of_ne hIcc.1 (Ne.symm h0)
        have hltpi : α < Real.pi := lt_of_le_of_ne hIcc.2 hpi
        rcases lt_or_gt_of_ne hα0 with hlt | hgt
        · have hs := sign_linear_trig_lt hρ h0lt hlt
          rw [hzero, Real.sign_zero] at hs
          rcases lt_or_gt_of_ne hρ with h | h <;>
            [rw [Real.sign_of_neg h] at hs; rw [Real.sign_of_pos h] at hs] <;> norm_num at hs
        · have hs := sign_linear_trig_gt hρ hgt hltpi
          rw [hzero, Real.sign_zero] at hs
          rcases lt_or_gt_of_ne hρ with h | h <;>
            [rw [Real.sign_of_neg h] at hs; rw [Real.sign_of_pos h] at hs] <;> norm_num at hs
      exact measure_mono_null hsub
        ((((Set.finite_singleton α₀).insert Real.pi).insert 0).countable.measure_zero volume)
  simp [hfiber]

/-- **Theorem 4.6** (``, ``): for any smooth
`k`-hedgehog with $\rho^2 + \rho'^2 > 0$ whose non-$A_2$ parameter values form a null set (which
holds automatically for every generic hedgehog by `ae_radius_ne_zero_and_A2_of_simple_zeros`),
$$\int_{M} K\,|\lambda|\,\mathrm{d}\alpha\,\mathrm{d}\theta =
-2\int_0^{2\tilde{k}\pi} \kappa_s(\theta)\,\|\hat\gamma'(\theta)\|\,\mathrm{d}\theta.$$ -/
theorem integral_gaussCurvature_eefMap_eq_neg_two_integral_singularCurvature
    {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p)
    (hpos : ∀ θ : ℝ, 0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2)
    (hae : ∀ᵐ θ ∂volume.restrict (Ioc 0 (hedgehogPeriod m)),
      hedgehogRadius p θ ≠ 0 ∧
        deriv (hedgehogRadius p) θ ^ 2 -
          hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ ≠ 0) :
    ∫ q in {q : EuclideanSpace ℝ (Fin 2) |
        q 0 ∈ Icc (0 : ℝ) Real.pi ∧ q 1 ∈ Icc (0 : ℝ) (hedgehogPeriod m)},
      ParametricSurface.gaussCurvature (eefMap p) q *
        |WaveFront.signedAreaDensity (eefMap p) (eefNormal p) q| =
    -2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod m),
      frontSingularCurvature (eefMap p) (eefNormal p) (eefSingCurve p) (eefNullField p) θ *
        ‖deriv (eefMap p ∘ eefSingCurve p) θ‖ := by
  have hp_sm := isKHedgehog_contDiff hp
  set K := Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (hedgehogPeriod m)
  have hpre : fin2ProdEquiv ⁻¹' K =
      {q : EuclideanSpace ℝ (Fin 2) |
        q 0 ∈ Icc (0 : ℝ) Real.pi ∧ q 1 ∈ Icc (0 : ℝ) (hedgehogPeriod m)} := by
    ext q; simp [K, fin2ProdEquiv_apply]; tauto
  have hmp_symm : MeasurePreserving fin2ProdEquiv.symm volume volume :=
    measurePreserving_fin2ProdEquiv.symm fin2ProdEquiv
  have hchange :
      ∫ q in {q : EuclideanSpace ℝ (Fin 2) |
          q 0 ∈ Icc (0 : ℝ) Real.pi ∧ q 1 ∈ Icc (0 : ℝ) (hedgehogPeriod m)},
        ParametricSurface.gaussCurvature (eefMap p) q *
          |WaveFront.signedAreaDensity (eefMap p) (eefNormal p) q| =
      ∫ x in K,
        ParametricSurface.gaussCurvature (eefMap p) (fin2ProdEquiv.symm x) *
          |WaveFront.signedAreaDensity (eefMap p) (eefNormal p) (fin2ProdEquiv.symm x)| := by
    rw [← hpre]
    have h := hmp_symm.setIntegral_preimage_emb fin2ProdEquiv.symm.measurableEmbedding
      (fun q ↦ ParametricSurface.gaussCurvature (eefMap p) q *
        |WaveFront.signedAreaDensity (eefMap p) (eefNormal p) q|) (fin2ProdEquiv ⁻¹' K)
    simpa [Set.preimage_preimage] using h.symm
  have hZ0 := volume_singularLocus_prod_eq_zero hp hpos
  have hae_K : ∀ᵐ x ∂volume.restrict K,
      hedgehogRadius p x.2 * Real.cos x.1 + deriv (hedgehogRadius p) x.2 * Real.sin x.1 ≠ 0 := by
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc), ae_iff, ← hZ0]
    congr 1
    ext x
    simp; tauto
  have hlhs : ∫ x in K,
        ParametricSurface.gaussCurvature (eefMap p) (fin2ProdEquiv.symm x) *
          |WaveFront.signedAreaDensity (eefMap p) (eefNormal p) (fin2ProdEquiv.symm x)| =
      ∫ x in K,
        ((hedgehogRadius p x.2 * Real.cos x.1 - deriv (hedgehogRadius p) x.2 * Real.sin x.1) *
          Real.sign (hedgehogRadius p x.2 * Real.cos x.1 +
            deriv (hedgehogRadius p) x.2 * Real.sin x.1)) /
          (1 + hedgehogRadius p x.2 ^ 2 * Real.sin x.1 ^ 2) ^ ((3 : ℝ) / 2) := by
    refine setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) ?_
    filter_upwards [(ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mp hae_K] with
      x hx hxK
    have hns := hx hxK
    have hq0 : fin2ProdEquiv.symm x 0 = x.1 := by rw [fin2ProdEquiv_symm_apply]; rfl
    have hq1 : fin2ProdEquiv.symm x 1 = x.2 := by rw [fin2ProdEquiv_symm_apply]; rfl
    have hlem := gaussCurvature_mul_abs_signedAreaDensity_eefMap hp_sm
      (q := fin2ProdEquiv.symm x) (by simpa [hq0, hq1] using hns)
    rw [hq0, hq1] at hlem
    rw [hlem, rpow_three_halves_eq_mul_sqrt (by positivity)]
  have hT_nonneg : 0 ≤ hedgehogPeriod m := (hedgehogPeriod_pos (isKHedgehog_one_le hp)).le
  have hrhs_ae : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (hedgehogPeriod m) →
      frontSingularCurvature (eefMap p) (eefNormal p) (eefSingCurve p) (eefNullField p) θ *
        ‖deriv (eefMap p ∘ eefSingCurve p) θ‖ =
      -(hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
          hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
          2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
          2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
        ((1 + hedgehogRadius p θ ^ 2) *
          (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) := by
    rw [uIoc_of_le hT_nonneg]
    rw [ae_restrict_iff' measurableSet_Ioc] at hae
    filter_upwards [hae] with θ hθ hmem
    exact frontSingularCurvature_mul_speed_eefSingCurve hp_sm (hθ hmem).1 (hθ hmem).2
  rw [hchange, hlhs, integral_eef_hedgehog_equation hp hpos,
    intervalIntegral.integral_congr_ae hrhs_ae, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1; ext θ; ring

/-- **Repaired Corollary 4.7 for a generic $k$-hedgehog.** Direct specialization of
`integral_eef_hedgehog_equation` to `IsGenericHedgehog m p`. -/
theorem integral_eef_hedgehog_equation_of_generic {m : ℕ} {p : ℝ → ℝ}
    (hgen : IsGenericHedgehog m p) :
    ∫ x in Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (hedgehogPeriod m),
        ((hedgehogRadius p x.2 * Real.cos x.1 - deriv (hedgehogRadius p) x.2 * Real.sin x.1) *
          Real.sign (hedgehogRadius p x.2 * Real.cos x.1 +
            deriv (hedgehogRadius p) x.2 * Real.sin x.1)) /
          (1 + hedgehogRadius p x.2 ^ 2 * Real.sin x.1 ^ 2) ^ ((3 : ℝ) / 2) =
      2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod m),
        (hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
          hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
          2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
          2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
        ((1 + hedgehogRadius p θ ^ 2) *
          (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) :=
  integral_eef_hedgehog_equation hgen.isKHedgehog hgen.radius_sq_add_deriv_sq_pos

/-- **Theorem 4.6 for a generic $k$-hedgehog.** Direct specialization of
`integral_gaussCurvature_eefMap_eq_neg_two_integral_singularCurvature` to
`IsGenericHedgehog m p`, discharging the almost-everywhere $A_2$ hypothesis automatically from
genericity. -/
theorem integral_gaussCurvature_eefMap_eq_neg_two_integral_singularCurvature_of_generic
    {m : ℕ} {p : ℝ → ℝ} (hgen : IsGenericHedgehog m p) :
    ∫ q in {q : EuclideanSpace ℝ (Fin 2) |
        q 0 ∈ Icc (0 : ℝ) Real.pi ∧ q 1 ∈ Icc (0 : ℝ) (hedgehogPeriod m)},
      ParametricSurface.gaussCurvature (eefMap p) q *
        |WaveFront.signedAreaDensity (eefMap p) (eefNormal p) q| =
    -2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod m),
      frontSingularCurvature (eefMap p) (eefNormal p) (eefSingCurve p) (eefNullField p) θ *
        ‖deriv (eefMap p ∘ eefSingCurve p) θ‖ := by
  have hp_sm := hgen.contDiff
  have hρ_sm : ContDiff ℝ ∞ (hedgehogRadius p) := contDiff_hedgehogRadius hp_sm
  have hpeak : ∀ θ : ℝ, hedgehogRadius p θ ≠ 0 →
      hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
        deriv (hedgehogRadius p) θ ^ 2 = 0 →
      deriv (fun t ↦ hedgehogRadius p t * deriv (deriv (hedgehogRadius p)) t -
        deriv (hedgehogRadius p) t ^ 2) θ ≠ 0 := by
    intro θ hρ hpk
    have hd0 : HasDerivAt (hedgehogRadius p) (deriv (hedgehogRadius p) θ) θ :=
      (hρ_sm.differentiable (by simp) θ).hasDerivAt
    have hd1 : HasDerivAt (deriv (hedgehogRadius p))
        (deriv (deriv (hedgehogRadius p)) θ) θ := by
      have hdiff := hρ_sm.differentiable_iteratedDeriv 1 (by simp) θ
      rw [iteratedDeriv_one] at hdiff
      exact hdiff.hasDerivAt
    have hd2 : HasDerivAt (deriv (deriv (hedgehogRadius p)))
        (iteratedDeriv 3 (hedgehogRadius p) θ) θ := by
      have hdiff :=
        hρ_sm.differentiable_iteratedDeriv 2 (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)) θ
      have h2 : iteratedDeriv 2 (hedgehogRadius p) = deriv (deriv (hedgehogRadius p)) := by
        ext t; simp [iteratedDeriv_succ]
      rw [h2] at hdiff
      have h3 : deriv (deriv (deriv (hedgehogRadius p))) θ =
          iteratedDeriv 3 (hedgehogRadius p) θ := by
        simp [iteratedDeriv_succ]
      rw [← h3]
      exact hdiff.hasDerivAt
    have hd_all : HasDerivAt (fun t ↦ hedgehogRadius p t * deriv (deriv (hedgehogRadius p)) t -
        deriv (hedgehogRadius p) t ^ 2)
        (hedgehogRadius p θ * iteratedDeriv 3 (hedgehogRadius p) θ -
          deriv (hedgehogRadius p) θ * deriv (deriv (hedgehogRadius p)) θ) θ := by
      convert (hd0.mul hd2).sub (hd1.pow 2) using 1
      ring
    rw [hd_all.deriv]
    exact hgen.simple_peak_zero hρ hpk
  exact integral_gaussCurvature_eefMap_eq_neg_two_integral_singularCurvature
    hgen.isKHedgehog hgen.radius_sq_add_deriv_sq_pos
    (ae_radius_ne_zero_and_A2_of_simple_zeros hp_sm (fun _ h0 ↦ hgen.simple_radius_zero h0)
      hpeak (Ioc 0 (hedgehogPeriod m)))

end Papers.arxiv_2107_08605
